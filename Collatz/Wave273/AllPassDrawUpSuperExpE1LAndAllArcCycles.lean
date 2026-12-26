import Collatz.Wave272.RepeatedFactorCyclesSuperlogSOLAndPeriodic3Adic

/-!
# Wave 273: Repaired All-Pass `(ln n) * g(n)` Maximal Draw-Up Law & Matching `1/(505*(C+1))`
# Paley–Zygmund Lower Bound, Super-Exponential `E_1(L)` Window Upgrade & Constant-Multiplier
# Divergence / Rational-Jump Pinning Barriers, and `K/(r+1)` All-Arc Pigeonhole, Binary `r_g`
# Injectivity, Deterministic `D_clip` Operator-Norm Kill, & 2-Step `3`-Adic Phase Contraction

This module formally verifies three independent pillars in Lean 4 with complete kernel-checked
proofs depending only on the standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Pillar 1 (`Pillar1AllPassMaximalDrawUp`)**:
   - Unconditional All-Pass `(ln n) * g(n)` Maximal Draw-Up Law directly on frozen `Collatz.iter`
     (natural density `1` for simultaneous entry `≤ f n` with all-pairs draw-up `≤ (ln n) * g n`),
     via reversed-martingale Doob (`revWord`), within-epoch all-pairs Doob, the `1/50` rational
     drift margin, and self-closing bucket induction (`C_lin = 24`);
   - Matching explicit `1 / (505 * (C + 1))` Paley–Zygmund lower bound directly on frozen
     `Collatz.iter` before dropping `≤ f n`, via finite-`Finset` `boxWords` second-moment
     clustering (`ρ_{1/2} < 19/20`, `1732800 < 1760929`) and a 15-line inverse-drift
     supermartingale (zero `MeasureTheory`, zero `tsum`).

2. **Pillar 2 (`Pillar2SuperExpE1LAndBarriers`)**:
   - Unconditional super-exponential window upgrade (`3 ≤ H ≤ 2^(M / 4)`) and global `[1, N]`
     polylogarithmic exceptional-horizon bound on `TV_R_E1L`, plus exact exponent-preserving
     `[1, N]` reduction and `O(log* N)` tower collapse;
   - Unconditional exponential divergence barrier `≥ 2 * c₀^p * (1 + c_step^p)^(E / 4)` for
     every constant `p > 0` on the constant-multiplier (`c_y ≡ 1`) `ALL-ODD` functional;
   - Exact 4-line Rational-Jump Pinning Lemma `b_* ≤ N_{y₂} < b_* + (y₂ - y₁) + 1`.

3. **Pillar 3 (`Pillar3AllArcCyclesAndSOL`)**:
   - 4-line `K / (r + 1)` All-Arc Global Pigeonhole Theorem (`g = (K - 1) / (r + 1) - 1`,
     zero continued fractions!) and immediate `r`-perturbation exponential cycle wall via
     `Wave272.theorem_universal_repeated_factor_cycle_wall`;
   - `100%` injectivity of `r_g(u) = 2^{-A_g(u)} Q_3(u) mod 3^g` on `{1, 2}^g` and exact
     `3`-adic valuation `v_3(r_g(v) - r_g(u)) = lcs(u, v)`;
   - 1-line deterministic Loewner sandwich `0 ⪯ E_clip(θ₀) ⪯ Ybar_+ I_W`, `Ybar_+ ≤ √((W + L)/8)`,
     and exact Euclidean operator-norm kill `‖D_clip(θ₀) v‖₂ ≤ √((W + L)/8) ‖v‖₂` for EVERY `θ₀`;
   - Exact 4-line pointwise 2-step `3`-adic phase-mismatch contraction
     `min_{ε ∈ {0, 1}} ∑ p_s · 4 sin²(π(3^s α + ε/2)) ≤ (2√δ₀ + √(2δ₁))² ≤ 6(δ₀ + δ₁)`.

**Honest scope note:** These results establish unconditional quantitative laws, obstructions,
and reductions for Collatz excursion draw-ups, `E_1(L)` equidistribution windows, near-Sturmian
cycles, and the `SOL` operator. They do **not** prove `Collatz.Conjecture`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave273

open scoped BigOperators Matrix
open Classical

private lemma prod_le_prod_real_w273 {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfs (le_trans hfa hga)

/-! ============================================================================================
## PILLAR 1 — FIRST-EVER KERNEL-VERIFIED SHARP ALL-PASS `(ln n) * g(n)` MAXIMAL DRAW-UP LAW
## & MATCHING `1 / (505 * (C + 1))` PALEY–ZYGMUND LOWER BOUND DIRECTLY ON FROZEN `Collatz.iter`
============================================================================================ -/

section Pillar1AllPassMaximalDrawUp

open Filter
open Collatz.Theory
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
open Collatz.Wave259.UnconditionalLinearL2AndSubPowerNatDensity
open Collatz.Wave260.TaoFullNaturalDensityOne
open Collatz.Wave261.QuasiPolyTaoRateAndSOLClippedTilt
open Collatz.Wave270

/-! ### Part 1A: Shared Finite-`Finset` Syracuse, `concatChron`, Reversed & All-Pairs Doob Helpers -/

private lemma chronSum_zero_w273 {k : ℕ} (w : Fin k → ℕ) : chronSum w 0 = 0 := by
  unfold chronSum; simp

private lemma chronMult_zero_w273 {k : ℕ} (w : Fin k → ℕ) : chronMult w 0 = 1 := by
  unfold chronMult; rw [chronSum_zero_w273]; simp

private lemma chronSum_snoc_succ_w273 {k : ℕ} (u : Fin k → ℕ) (a j : ℕ) (hj : j ≤ k) :
    chronSum (Fin.snoc u a) (j + 1) = (a + 1) + chronSum u j := by
  unfold chronSum
  rw [Fin.sum_univ_succ]
  congr 1
  · have h0 : (0 : Fin (j + 1)).val < k + 1 := by simp
    rw [dite_eq_left h0]
    have hlast : (⟨k + 1 - 1 - (0 : Fin (j + 1)).val, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp
    rw [hlast, Fin.snoc_last]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hr1 : r.succ.val < k + 1 := by simp; omega
    have hr2 : r.val < k := by omega
    rw [dite_eq_left hr1, dite_eq_left hr2]
    have hidx : (⟨k + 1 - 1 - r.succ.val, by omega⟩ : Fin (k + 1)) =
        Fin.castSucc (⟨k - 1 - r.val, by omega⟩ : Fin k) := by ext; simp; omega
    rw [hidx, Fin.snoc_castSucc]

private lemma chronMult_snoc_succ_w273 {k : ℕ} (u : Fin k → ℕ) (a j : ℕ) (hj : j ≤ k) :
    chronMult (Fin.snoc u a) (j + 1) = ((3 : ℝ) / (2 : ℝ) ^ (a + 1)) * chronMult u j := by
  unfold chronMult
  rw [chronSum_snoc_succ_w273 u a j hj, pow_succ', pow_add]
  ring

private lemma chronSum_syrWord_w273 (j k n : ℕ) (hj : j ≤ k) (hn : n % 2 = 1) :
    chronSum (syrWord k n) j = wordSum0 (syrWord j n) := by
  induction j generalizing k n with
  | zero => rw [chronSum_zero_w273]; unfold syrWord wordSum0; simp
  | succ j ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [syrWord]
    rw [chronSum_snoc_succ_w273 _ _ j (by omega), wordSum0_fin_snoc]
    rw [ih k' (syrStep n) (by omega) (syrStep_odd n)]; ring

private lemma chronSum_self_w273 {k : ℕ} (w : Fin k → ℕ) : chronSum w k = wordSum0 w := by
  induction k with
  | zero => rw [chronSum_zero_w273]; unfold wordSum0; simp
  | succ k ih =>
    have hw : w = Fin.snoc (Fin.init w) (w (Fin.last k)) := (Fin.snoc_init_self w).symm
    conv_lhs => rw [hw, chronSum_snoc_succ_w273 _ _ k le_rfl, ih]
    conv_rhs => rw [hw, wordSum0_fin_snoc]
    ring

private lemma wordSum0_ge_len_w273 {k : ℕ} (w : Fin k → ℕ) : k ≤ wordSum0 w := by
  unfold wordSum0
  calc k = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, (w i + 1) := Finset.sum_le_sum fun _ _ => by omega

private lemma two_pow_mul_wordNum3_le_w273 {k : ℕ} (w : Fin k → ℕ) :
    2 ^ k * wordNum3 w + 2 ^ (k + wordSum0 w) ≤ 3 ^ k * 2 ^ wordSum0 w := by
  induction k with
  | zero =>
    have hw : w = Fin.elim0 := funext fun i => i.elim0
    subst hw
    have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    rw [wordNum3_zero, h0]; norm_num
  | succ k ih =>
    have hw : w = Fin.snoc (Fin.init w) (w (Fin.last k)) := (Fin.snoc_init_self w).symm
    set u := Fin.init w
    set a := w (Fin.last k)
    have hih := ih u
    have hlen : k + 1 ≤ wordSum0 w := wordSum0_ge_len_w273 w
    have hS : wordSum0 w = wordSum0 u + (a + 1) := by rw [hw, wordSum0_fin_snoc]
    have hN : wordNum3 w = 2 ^ (a + 1) * wordNum3 u + 3 ^ k := by rw [hw, wordNum3_snoc]
    rw [hN, hS]
    have h1 : 2 ^ (k + 1) * (2 ^ (a + 1) * wordNum3 u) + 2 ^ (k + 1 + (wordSum0 u + (a + 1))) ≤
        2 * (3 ^ k * 2 ^ (wordSum0 u + (a + 1))) := by
      have hmul := Nat.mul_le_mul_left (2 * 2 ^ (a + 1)) hih
      calc 2 ^ (k + 1) * (2 ^ (a + 1) * wordNum3 u) + 2 ^ (k + 1 + (wordSum0 u + (a + 1)))
          = 2 * 2 ^ (a + 1) * (2 ^ k * wordNum3 u + 2 ^ (k + wordSum0 u)) := by
              rw [show k + 1 + (wordSum0 u + (a + 1)) = (a + 1) + 1 + (k + wordSum0 u) by omega,
                pow_succ', pow_add, pow_add, pow_one]; ring
        _ ≤ 2 * 2 ^ (a + 1) * (3 ^ k * 2 ^ wordSum0 u) := hmul
        _ = 2 * (3 ^ k * 2 ^ (wordSum0 u + (a + 1))) := by rw [pow_add]; ring
    have h2 : 2 ^ (k + 1) * 3 ^ k ≤ 3 ^ k * 2 ^ (wordSum0 u + (a + 1)) := by
      rw [mul_comm (2 ^ (k + 1))]
      exact Nat.mul_le_mul_left (3 ^ k) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4 : 3 ^ (k + 1) * 2 ^ (wordSum0 u + (a + 1)) =
        2 * (3 ^ k * 2 ^ (wordSum0 u + (a + 1))) + 3 ^ k * 2 ^ (wordSum0 u + (a + 1)) := by
      rw [pow_succ']; ring
    rw [mul_add, h4]; omega

private lemma wordNum3_div_two_pow_lt_w273 {k : ℕ} (w : Fin k → ℕ) :
    (wordNum3 w : ℝ) / (2 : ℝ) ^ wordSum0 w < (3 / 2 : ℝ) ^ k := by
  have hnat := two_pow_mul_wordNum3_le_w273 w
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + wordSum0 w) := by positivity
  have hR : (2 : ℝ) ^ k * (wordNum3 w : ℝ) + (2 : ℝ) ^ (k + wordSum0 w) ≤
      (3 : ℝ) ^ k * (2 : ℝ) ^ wordSum0 w := by exact_mod_cast hnat
  have hlt : (2 : ℝ) ^ k * (wordNum3 w : ℝ) < (3 : ℝ) ^ k * (2 : ℝ) ^ wordSum0 w := by linarith
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma collatz_iter_pos_w273 {n : ℕ} (hn : 1 ≤ n) : ∀ t : ℕ, 1 ≤ Collatz.iter t n := by
  intro t; induction t generalizing n with
  | zero => simpa [Collatz.iter] using hn
  | succ t ih =>
    rw [Collatz.iter]; apply ih; unfold Collatz.step
    by_cases hev : n % 2 = 0
    · rw [ite_eq_left hev]; omega
    · rw [ite_eq_right hev]; omega

private lemma collatz_iter_two_pow_mul_w273 (r u : ℕ) :
    Collatz.iter r (2 ^ r * u) = u := by
  induction r generalizing u with
  | zero => simp [Collatz.iter]
  | succ r ih =>
    rw [pow_succ, mul_right_comm, Collatz.iter, Collatz.step]
    have hev : (2 ^ r * u * 2) % 2 = 0 := by omega
    rw [ite_eq_left hev, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact ih u

private lemma collatz_iter_halves_eq_w273 (a u r : ℕ) (hr : r ≤ a) :
    Collatz.iter r (2 ^ a * u) = 2 ^ (a - r) * u := by
  have hsplit : 2 ^ a * u = 2 ^ r * (2 ^ (a - r) * u) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hr]
  rw [hsplit, collatz_iter_two_pow_mul_w273]

private lemma collatz_iter_halves_le_w273 (a u r : ℕ) (hr : r ≤ a) :
    Collatz.iter r (2 ^ a * u) ≤ 2 ^ a * u := by
  rw [collatz_iter_halves_eq_w273 a u r hr]
  exact Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le a r))

private lemma collatz_iter_le_of_syrIter_le_w273 {k n M : ℕ} (hn : n % 2 = 1)
    (hodd : ∀ j ≤ k, 3 * syrIter j n + 1 ≤ M) :
    ∀ s ≤ k + (syrPath k n).sum, Collatz.iter s n ≤ M := by
  induction k generalizing n with
  | zero =>
    intro s hs; simp only [syrPath, List.sum_nil, add_zero] at hs
    have hs0 : s = 0 := by omega
    subst hs0; have h0 := hodd 0 le_rfl; simp only [Collatz.iter, syrIter] at h0 ⊢; omega
  | succ k ih =>
    intro s hs; simp only [syrPath, List.sum_cons] at hs
    by_cases hs0 : s = 0
    · subst hs0; have h0 := hodd 0 (Nat.zero_le _); simp only [Collatz.iter, syrIter] at h0 ⊢; omega
    · by_cases hs_step : s ≤ 1 + syrExp n
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
        rw [Collatz.iter, Collatz.step, ite_eq_right (by omega : ¬ n % 2 = 0), ← syrStep_factor n]
        have hle := collatz_iter_halves_le_w273 (syrExp n) (syrStep n) r (by omega)
        have h0 := hodd 0 (Nat.zero_le _); simp only [syrIter] at h0
        exact hle.trans (by rw [syrStep_factor n]; exact h0)
      · have hs_rem : s = (syrExp n + 1) + (s - (syrExp n + 1)) := by omega
        rw [hs_rem, collatz_iter_add_w260, ← syrStep_eq_iter hn]
        refine ih (syrStep_odd n) (fun j hj => ?_) (s - (syrExp n + 1)) (by omega)
        simpa [syrIter] using hodd (j + 1) (by omega)

/-- Every unaccelerated `Collatz.iter u n` (`u ≤ k + S`) is bounded below by some odd `syrIter a n`. -/
private lemma collatz_iter_ge_syrIter_w273 {k n : ℕ} (hn : n % 2 = 1) :
    ∀ u ≤ k + (syrPath k n).sum, ∃ a ≤ k, syrIter a n ≤ Collatz.iter u n := by
  induction k generalizing n with
  | zero =>
    intro u hu; simp only [syrPath, List.sum_nil, add_zero] at hu
    have hu0 : u = 0 := by omega
    exact ⟨0, le_rfl, by subst hu0; simp [Collatz.iter, syrIter]⟩
  | succ k ih =>
    intro u hu; simp only [syrPath, List.sum_cons] at hu
    by_cases hu0 : u = 0
    · subst hu0; exact ⟨0, Nat.zero_le _, by simp [Collatz.iter, syrIter]⟩
    · by_cases hu_step : u ≤ 1 + syrExp n
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu0
        refine ⟨1, by omega, ?_⟩
        rw [Collatz.iter, Collatz.step, ite_eq_right (by omega : ¬ n % 2 = 0), ← syrStep_factor n,
          collatz_iter_halves_eq_w273 (syrExp n) (syrStep n) r (by omega)]
        simp only [syrIter]
        exact Nat.le_mul_of_pos_left (syrStep n) (by positivity)
      · have hu_rem : u = (syrExp n + 1) + (u - (syrExp n + 1)) := by omega
        obtain ⟨a, ha, hle⟩ := ih (syrStep_odd n) (u - (syrExp n + 1)) (by omega)
        refine ⟨a + 1, by omega, ?_⟩
        rw [hu_rem, collatz_iter_add_w260, ← syrStep_eq_iter hn]
        simpa [syrIter] using hle

/-- Unaccelerated all-pairs draw-up bound on `Collatz.iter` from odd Syracuse draw-up bounds. -/
private lemma collatz_iter_drawup_of_syrIter_w273 {k n : ℕ} {Λ : ℝ}
    (hn : n % 2 = 1) (hΛ : 1 ≤ Λ)
    (hodd : ∀ a b, a ≤ b → b ≤ k → (3 * syrIter b n + 1 : ℝ) ≤ Λ * (syrIter a n : ℝ)) :
    ∀ u s, u ≤ s → s ≤ k + (syrPath k n).sum →
      (Collatz.iter s n : ℝ) ≤ Λ * (Collatz.iter u n : ℝ) := by
  induction k generalizing n with
  | zero =>
    intro u s hus hs; simp only [syrPath, List.sum_nil, add_zero] at hs
    have hu0 : u = 0 := by omega
    have hs0 : s = 0 := by omega
    subst hu0; subst hs0; simp only [Collatz.iter]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  | succ k ih =>
    intro u s hus hs; simp only [syrPath, List.sum_cons] at hs
    by_cases hs_step : s ≤ 1 + syrExp n
    · by_cases hu0 : u = 0
      · subst hu0
        have h0 : (3 * syrIter 0 n + 1 : ℝ) ≤ Λ * (syrIter 0 n : ℝ) := hodd 0 0 le_rfl (Nat.zero_le _)
        simp only [syrIter] at h0
        have hs_le : Collatz.iter s n ≤ 3 * n + 1 := by
          by_cases hs0 : s = 0
          · subst hs0; simp [Collatz.iter]; omega
          · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
            rw [Collatz.iter, Collatz.step, ite_eq_right (by omega : ¬ n % 2 = 0), ← syrStep_factor n]
            exact (collatz_iter_halves_le_w273 (syrExp n) (syrStep n) r (by omega)).trans (by rw [syrStep_factor n])
        have hs_leR : (Collatz.iter s n : ℝ) ≤ (3 * n + 1 : ℝ) := by exact_mod_cast hs_le
        simp only [Collatz.iter]; linarith
      · obtain ⟨ru, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu0
        obtain ⟨rs, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
        rw [Collatz.iter, Collatz.step, ite_eq_right (by omega : ¬ n % 2 = 0),
          Collatz.iter, Collatz.step, ite_eq_right (by omega : ¬ n % 2 = 0), ← syrStep_factor n,
          collatz_iter_halves_eq_w273 (syrExp n) (syrStep n) rs (by omega),
          collatz_iter_halves_eq_w273 (syrExp n) (syrStep n) ru (by omega)]
        have hle : 2 ^ (syrExp n - rs) * syrStep n ≤ 2 ^ (syrExp n - ru) * syrStep n :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hleR : ((2 ^ (syrExp n - rs) * syrStep n : ℕ) : ℝ) ≤ ((2 ^ (syrExp n - ru) * syrStep n : ℕ) : ℝ) := by
          exact_mod_cast hle
        nlinarith [Nat.cast_nonneg (α := ℝ) (2 ^ (syrExp n - ru) * syrStep n)]
    · by_cases hu_ge : 1 + syrExp n ≤ u
      · have hu_rem : u = (syrExp n + 1) + (u - (syrExp n + 1)) := by omega
        have hs_rem : s = (syrExp n + 1) + (s - (syrExp n + 1)) := by omega
        rw [hu_rem, hs_rem, collatz_iter_add_w260 (syrExp n + 1), collatz_iter_add_w260 (syrExp n + 1), ← syrStep_eq_iter hn]
        refine ih (syrStep_odd n) (fun a b hab hbk => ?_) _ _ (by omega) (by omega)
        simpa [syrIter] using hodd (a + 1) (b + 1) (by omega) (by omega)
      · have hs_rem : s = (syrExp n + 1) + (s - (syrExp n + 1)) := by omega
        rw [hs_rem, collatz_iter_add_w260, ← syrStep_eq_iter hn]
        by_cases hu0 : u = 0
        · subst hu0; simp only [Collatz.iter]
          have hcap : ∀ j ≤ k, 3 * syrIter j (syrStep n) + 1 ≤ Nat.floor (Λ * (n : ℝ)) := fun j hj => by
            have h1 := hodd 0 (j + 1) (Nat.zero_le _) (by omega)
            simp only [syrIter] at h1
            exact Nat.le_floor (by push_cast; exact h1)
          have hstep := collatz_iter_le_of_syrIter_le_w273 (syrStep_odd n) hcap (s - (syrExp n + 1)) (by omega)
          exact (by exact_mod_cast hstep : _ ≤ (Nat.floor (Λ * (n : ℝ)) : ℝ)).trans (Nat.floor_le (by positivity))
        · obtain ⟨ru, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu0
          have hu_ge_syr1 : syrStep n ≤ Collatz.iter (ru + 1) n := by
            rw [Collatz.iter, Collatz.step, ite_eq_right (by omega : ¬ n % 2 = 0), ← syrStep_factor n,
              collatz_iter_halves_eq_w273 (syrExp n) (syrStep n) ru (by omega)]
            exact Nat.le_mul_of_pos_left (syrStep n) (by positivity)
          have hcap : ∀ j ≤ k, 3 * syrIter j (syrStep n) + 1 ≤ Nat.floor (Λ * (syrStep n : ℝ)) := fun j hj => by
            have h1 := hodd 1 (j + 1) (by omega) (by omega)
            simp only [syrIter] at h1
            exact Nat.le_floor (by push_cast; exact h1)
          have hstep := collatz_iter_le_of_syrIter_le_w273 (syrStep_odd n) hcap (s - (syrExp n + 1)) (by omega)
          have h1 : (Collatz.iter (s - (syrExp n + 1)) (syrStep n) : ℝ) ≤ Λ * (syrStep n : ℝ) :=
            (by exact_mod_cast hstep : _ ≤ (Nat.floor (Λ * (syrStep n : ℝ)) : ℝ)).trans (Nat.floor_le (by positivity))
          exact h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hu_ge_syr1) (by linarith))

private def boxWords_w273 (k A : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun _ : Fin k => Finset.range A)

private lemma boxWords_snoc_sum_w273 {k A : ℕ} (F : (Fin (k + 1) → ℕ) → ℝ) :
    ∑ w ∈ boxWords_w273 (k + 1) A, F w =
      ∑ a ∈ Finset.range A, ∑ u ∈ boxWords_w273 k A, F (Fin.snoc u a) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun w _ => (w (Fin.last k), Fin.init w)) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [boxWords_w273, Fintype.mem_piFinset, Finset.mem_range] at hw
    rw [Finset.mem_product, Finset.mem_range, boxWords_w273, Fintype.mem_piFinset]
    exact ⟨hw (Fin.last k), fun i => Finset.mem_range.mpr (hw i.castSucc)⟩
  · intro w₁ _ w₂ _ h
    have h1 : w₁ (Fin.last k) = w₂ (Fin.last k) := congrArg Prod.fst h
    have h2 : Fin.init w₁ = Fin.init w₂ := congrArg Prod.snd h
    rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂, h1, h2]
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, boxWords_w273, Fintype.mem_piFinset] at hp
    refine ⟨Fin.snoc p.2 p.1, ?_, Prod.ext (by simp) (by ext j; simp [Fin.init])⟩
    simp only [boxWords_w273, Fintype.mem_piFinset, Finset.mem_range]
    intro i; refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last]; exact hp.1
    · intro j; rw [Fin.snoc_castSucc]; exact Finset.mem_range.mp (hp.2 j)
  · intro w _; dsimp only; rw [Fin.snoc_init_self]

/-- Chronological concatenation of `v₁ : Fin a → ℕ` (first `a` steps) followed by `v₂ : Fin b → ℕ` (next `b` steps). -/
private def concatChron_w273 {a b : ℕ} (v₁ : Fin a → ℕ) (v₂ : Fin b → ℕ) : Fin (a + b) → ℕ :=
  fun i => if h : i.val < b then v₂ ⟨i.val, h⟩ else v₁ ⟨i.val - b, by omega⟩

private lemma wordSum0_concatChron_w273 {a b : ℕ} (v₁ : Fin a → ℕ) (v₂ : Fin b → ℕ) :
    wordSum0 (concatChron_w273 v₁ v₂) = wordSum0 v₁ + wordSum0 v₂ := by
  unfold wordSum0
  have heq : ∑ i : Fin (a + b), (concatChron_w273 v₁ v₂ i + 1) =
      ∑ i : Fin (b + a), (concatChron_w273 v₁ v₂ ⟨i.val, by omega⟩ + 1) :=
    Fintype.sum_equiv (finCongr (Nat.add_comm a b)) _ _ fun _ => rfl
  rw [heq, Fin.sum_univ_add]
  have h1 : ∑ i : Fin b, (concatChron_w273 v₁ v₂ ⟨(Fin.castAdd a i).val, by omega⟩ + 1) =
      ∑ i : Fin b, (v₂ i + 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [concatChron_w273]; rw [dite_eq_left (by simp : (Fin.castAdd a i).val < b)]; rfl
  have h2 : ∑ i : Fin a, (concatChron_w273 v₁ v₂ ⟨(Fin.natAdd b i).val, by omega⟩ + 1) =
      ∑ i : Fin a, (v₁ i + 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [concatChron_w273]; rw [dite_eq_right (by simp : ¬ (Fin.natAdd b i).val < b)]
    congr 1; congr 1; ext; simp
  rw [h1, h2, add_comm]

private lemma chronSum_concatChron_left_w273 {a b j : ℕ} (hj : j ≤ a) (v₁ : Fin a → ℕ) (v₂ : Fin b → ℕ) :
    chronSum (concatChron_w273 v₁ v₂) j = chronSum v₁ j := by
  unfold chronSum
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr1 : r.val < a + b := by omega
  have hr2 : r.val < a := by omega
  rw [dite_eq_left hr1, dite_eq_left hr2]
  dsimp only [concatChron_w273]
  rw [dite_eq_right (by omega : ¬ (a + b - 1 - r.val < b))]
  congr 1; congr 1; ext; dsimp; omega

private lemma chronSum_concatChron_right_w273 {a b j : ℕ} (hj : j ≤ b) (v₁ : Fin a → ℕ) (v₂ : Fin b → ℕ) :
    chronSum (concatChron_w273 v₁ v₂) (a + j) = chronSum v₁ a + chronSum v₂ j := by
  unfold chronSum
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hr1 : (Fin.castAdd j r).val < a + b := by simp; omega
    rw [dite_eq_left hr1, dite_eq_left r.isLt]
    dsimp only [concatChron_w273]
    rw [dite_eq_right (by simp; omega : ¬ (a + b - 1 - (Fin.castAdd j r).val < b))]
    congr 1; congr 1; ext; simp; omega
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hr1 : (Fin.natAdd a r).val < a + b := by simp; omega
    have hr2 : r.val < b := by omega
    rw [dite_eq_left hr1, dite_eq_left hr2]
    dsimp only [concatChron_w273]
    rw [dite_eq_left (by simp; omega : a + b - 1 - (Fin.natAdd a r).val < b)]
    congr 1; congr 1; ext; simp; omega

private lemma chronMult_concatChron_left_w273 {a b j : ℕ} (hj : j ≤ a) (v₁ : Fin a → ℕ) (v₂ : Fin b → ℕ) :
    chronMult (concatChron_w273 v₁ v₂) j = chronMult v₁ j := by
  unfold chronMult; rw [chronSum_concatChron_left_w273 hj]

private lemma chronMult_concatChron_right_w273 {a b j : ℕ} (hj : j ≤ b) (v₁ : Fin a → ℕ) (v₂ : Fin b → ℕ) :
    chronMult (concatChron_w273 v₁ v₂) (a + j) = chronMult v₁ a * chronMult v₂ j := by
  unfold chronMult; rw [chronSum_concatChron_right_w273 hj, pow_add, pow_add]; ring

private lemma boxWords_split_sum_w273 {a b A : ℕ} (F : (Fin (a + b) → ℕ) → ℝ) :
    ∑ w ∈ boxWords_w273 (a + b) A, F w =
      ∑ v₁ ∈ boxWords_w273 a A, ∑ v₂ ∈ boxWords_w273 b A, F (concatChron_w273 v₁ v₂) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun w _ => (fun i : Fin a => w ⟨i.val + b, by omega⟩, fun j : Fin b => w ⟨j.val, by omega⟩))
    ?_ ?_ ?_ ?_
  · intro w hw
    simp only [boxWords_w273, Fintype.mem_piFinset, Finset.mem_range] at hw
    rw [Finset.mem_product, boxWords_w273, boxWords_w273, Fintype.mem_piFinset, Fintype.mem_piFinset]
    exact ⟨fun i => Finset.mem_range.mpr (hw _), fun j => Finset.mem_range.mpr (hw _)⟩
  · intro w₁ _ w₂ _ h
    have h1 : (fun i : Fin a => w₁ ⟨i.val + b, by omega⟩) = (fun i : Fin a => w₂ ⟨i.val + b, by omega⟩) :=
      congrArg Prod.fst h
    have h2 : (fun j : Fin b => w₁ ⟨j.val, by omega⟩) = (fun j : Fin b => w₂ ⟨j.val, by omega⟩) :=
      congrArg Prod.snd h
    ext i
    by_cases hi : i.val < b
    · exact congrFun h2 ⟨i.val, hi⟩
    · have := congrFun h1 ⟨i.val - b, by omega⟩
      have hidx : (⟨i.val - b + b, by omega⟩ : Fin (a + b)) = i := Fin.ext (by dsimp; omega)
      rwa [hidx] at this
  · intro p hp
    rw [Finset.mem_product, boxWords_w273, boxWords_w273, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
    refine ⟨concatChron_w273 p.1 p.2, ?_, Prod.ext ?_ ?_⟩
    · simp only [boxWords_w273, Fintype.mem_piFinset, Finset.mem_range, concatChron_w273]
      intro i; split_ifs with hi
      · exact Finset.mem_range.mp (hp.2 _)
      · exact Finset.mem_range.mp (hp.1 _)
    · ext i; dsimp only [concatChron_w273]; rw [dite_eq_right (by omega : ¬ i.val + b < b)]; simp
    · ext j; dsimp only [concatChron_w273]; rw [dite_eq_left j.isLt]
  · intro w _; dsimp only; congr 1; ext i; dsimp only [concatChron_w273]
    split_ifs with hi
    · rfl
    · congr 1; ext; dsimp; omega

private lemma boxWords_reidx_sum_w273 {m n A : ℕ} (h : m = n) (F : (Fin m → ℕ) → ℝ) :
    ∑ w ∈ boxWords_w273 m A, F w = ∑ w ∈ boxWords_w273 n A, F (fun i => w ⟨i.val, by omega⟩) := by
  subst h; rfl

private lemma wordSum0_reidx_w273 {m n : ℕ} (h : m = n) (w : Fin n → ℕ) :
    wordSum0 (fun i : Fin m => w ⟨i.val, by omega⟩) = wordSum0 w := by
  subst h; rfl

private lemma chronMult_reidx_w273 {m n j : ℕ} (h : m = n) (w : Fin n → ℕ) :
    chronMult (fun i : Fin m => w ⟨i.val, by omega⟩) j = chronMult w j := by
  subst h; rfl

private lemma sum_union_le_w273 {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_w273 {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_w273 hf).trans (add_le_add le_rfl ih)

private lemma rpow_one_third_ge_four_w273 {Λ : ℝ} (hΛ : 64 ≤ Λ) :
    (4 : ℝ) ≤ Λ ^ ((1 : ℝ) / 3) := by
  have hΛpos : 0 < Λ := by linarith
  have hpow : (4 : ℝ) ^ (3 : ℕ) ≤ (Λ ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (Λ ^ _), ← Real.rpow_mul hΛpos.le]; norm_num; linarith
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow

private lemma sum_boxWords_weight_w273 (k A : ℕ) :
    ∑ w ∈ boxWords_w273 k A, ((2 : ℝ) ^ wordSum0 w)⁻¹ = (1 - (2 : ℝ)⁻¹ ^ A) ^ k := by
  induction k with
  | zero =>
    have hbox : boxWords_w273 0 A = {Fin.elim0} := by
      ext w; simp only [boxWords_w273, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [hbox, Finset.sum_singleton]
    have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    rw [h0]; simp
  | succ k ih =>
    rw [boxWords_snoc_sum_w273]
    have hstep : ∀ a ∈ Finset.range A,
        ∑ u ∈ boxWords_w273 k A, ((2 : ℝ) ^ wordSum0 (Fin.snoc u a))⁻¹ =
          ((2 : ℝ) ^ (a + 1))⁻¹ * (1 - (2 : ℝ)⁻¹ ^ A) ^ k := fun a _ => by
      have hrew : ∀ u : Fin k → ℕ,
          ((2 : ℝ) ^ wordSum0 (Fin.snoc u a))⁻¹ = ((2 : ℝ) ^ (a + 1))⁻¹ * ((2 : ℝ) ^ wordSum0 u)⁻¹ := fun u => by
        rw [wordSum0_fin_snoc, pow_add, mul_inv, mul_comm]
      simp_rw [hrew, ← Finset.mul_sum, ih]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, pow_succ']
    congr 1
    have h1 : ∀ a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ a := fun a => by
      rw [pow_succ', mul_inv, inv_pow]; ring
    simp_rw [h1, ← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]; ring

private lemma sum_boxWords_weight_le_one_w273 (k A : ℕ) :
    ∑ w ∈ boxWords_w273 k A, ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤ 1 := by
  rw [sum_boxWords_weight_w273]
  have h0 : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ A := by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (n := A)]
  have h1 : 1 - (2 : ℝ)⁻¹ ^ A ≤ 1 := by linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ A by positivity]
  exact pow_le_one₀ h0 h1

private lemma sum_tilted_step_le_one_w273 (A : ℕ) :
    ∑ a ∈ Finset.range A, ((2 : ℝ) ^ (a + 1))⁻¹ * ((3 : ℝ) / (2 : ℝ) ^ (a + 1)) ≤ 1 := by
  have h1 : ∀ a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ * ((3 : ℝ) / (2 : ℝ) ^ (a + 1)) =
      (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ a := fun a => by
    rw [pow_succ', div_eq_mul_inv, ← mul_assoc, mul_comm _ (3 : ℝ), mul_assoc]
    have h4 : (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ = 1 / 4 := by norm_num
    have h4a : ((2 : ℝ) ^ a)⁻¹ * ((2 : ℝ) ^ a)⁻¹ = (1 / 4 : ℝ) ^ a := by
      rw [← mul_inv, ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num, one_div, inv_pow]
    rw [mul_inv (2 : ℝ) ((2 : ℝ) ^ a)]
    linear_combination 3 * (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ * h4a + 3 * (1 / 4 : ℝ) ^ a * h4
  simp_rw [h1, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
  have hsimp : (3 / 4 : ℝ) * (((1 / 4 : ℝ) ^ A - 1) / (1 / 4 - 1)) = 1 - (1 / 4 : ℝ) ^ A := by ring
  rw [hsimp]; linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ A by positivity]

private lemma finite_doob_syracuse_box_w273 (k A : ℕ) (c lam : ℝ) (hc : 0 < c) (hlam : 0 < lam) :
    ∑ w ∈ (boxWords_w273 k A).filter (fun w => ∃ j ≤ k, lam < c * chronMult w j),
      ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤ c / lam := by
  induction k generalizing c with
  | zero =>
    by_cases hhit : lam < c
    · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans ?_
      exact (sum_boxWords_weight_le_one_w273 0 A).trans ((one_le_div hlam).mpr hhit.le)
    · refine (Finset.sum_eq_zero fun w hw => False.elim ?_).le.trans (by positivity)
      obtain ⟨j, hj, hlt⟩ := (Finset.mem_filter.mp hw).2
      have hj0 : j = 0 := by omega
      subst hj0; rw [chronMult_zero_w273, mul_one] at hlt; exact hhit hlt
  | succ k ih =>
    by_cases hhit : lam < c
    · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans ?_
      exact (sum_boxWords_weight_le_one_w273 (k + 1) A).trans ((one_le_div hlam).mpr hhit.le)
    · push Not at hhit
      rw [Finset.sum_filter, boxWords_snoc_sum_w273]
      have hstep : ∀ a ∈ Finset.range A,
          ∑ u ∈ boxWords_w273 k A,
            (if ∃ j ≤ k + 1, lam < c * chronMult (Fin.snoc u a) j then
              ((2 : ℝ) ^ wordSum0 (Fin.snoc u a))⁻¹ else 0) ≤
          ((2 : ℝ) ^ (a + 1))⁻¹ * ((c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) / lam) := by
        intro a _
        have hiff : ∀ u : Fin k → ℕ,
            (∃ j ≤ k + 1, lam < c * chronMult (Fin.snoc u a) j) ↔
              (∃ j ≤ k, lam < (c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) * chronMult u j) := fun u => by
          constructor
          · rintro ⟨j, hj, hlt⟩; cases j with
            | zero => rw [chronMult_zero_w273, mul_one] at hlt; linarith
            | succ j => rw [chronMult_snoc_succ_w273 u a j (by omega), ← mul_assoc] at hlt; exact ⟨j, by omega, hlt⟩
          · rintro ⟨j, hj, hlt⟩; refine ⟨j + 1, by omega, ?_⟩
            rw [chronMult_snoc_succ_w273 u a j hj, ← mul_assoc]; exact hlt
        have hrew : ∀ u : Fin k → ℕ,
            (if ∃ j ≤ k + 1, lam < c * chronMult (Fin.snoc u a) j then
              ((2 : ℝ) ^ wordSum0 (Fin.snoc u a))⁻¹ else 0) =
            ((2 : ℝ) ^ (a + 1))⁻¹ *
              (if ∃ j ≤ k, lam < (c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) * chronMult u j then
                ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0) := fun u => by
          by_cases h : ∃ j ≤ k, lam < (c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) * chronMult u j
          · rw [ite_eq_left ((hiff u).mpr h), ite_eq_left h, wordSum0_fin_snoc, pow_add, mul_inv, mul_comm]
          · rw [ite_eq_right (mt (hiff u).mp h), ite_eq_right h, mul_zero]
        simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_filter]
        exact mul_le_mul_of_nonneg_left (ih (c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) (by positivity)) (by positivity)
      calc _ ≤ ∑ a ∈ Finset.range A, ((2 : ℝ) ^ (a + 1))⁻¹ * ((c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) / lam) :=
            Finset.sum_le_sum hstep
        _ = (c / lam) * ∑ a ∈ Finset.range A, ((2 : ℝ) ^ (a + 1))⁻¹ * ((3 : ℝ) / (2 : ℝ) ^ (a + 1)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        _ ≤ (c / lam) * 1 := mul_le_mul_of_nonneg_left (sum_tilted_step_le_one_w273 A) (by positivity)
        _ = c / lam := mul_one _

/-- Non-strict `≤` finite-`Finset` Doob maximal inequality on `boxWords_w273 k A`. -/
private lemma finite_doob_syracuse_box_le_w273 (k A : ℕ) (c lam : ℝ) (hc : 0 < c) (hlam : 0 < lam) :
    ∑ w ∈ (boxWords_w273 k A).filter (fun w => ∃ j ≤ k, lam ≤ c * chronMult w j),
      ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤ c / lam := by
  induction k generalizing c with
  | zero =>
    by_cases hhit : lam ≤ c
    · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans ?_
      exact (sum_boxWords_weight_le_one_w273 0 A).trans ((one_le_div hlam).mpr hhit)
    · refine (Finset.sum_eq_zero fun w hw => False.elim ?_).le.trans (by positivity)
      obtain ⟨j, hj, hle⟩ := (Finset.mem_filter.mp hw).2
      have hj0 : j = 0 := by omega
      subst hj0; rw [chronMult_zero_w273, mul_one] at hle; exact hhit hle
  | succ k ih =>
    by_cases hhit : lam ≤ c
    · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans ?_
      exact (sum_boxWords_weight_le_one_w273 (k + 1) A).trans ((one_le_div hlam).mpr hhit)
    · push Not at hhit
      rw [Finset.sum_filter, boxWords_snoc_sum_w273]
      have hstep : ∀ a ∈ Finset.range A,
          ∑ u ∈ boxWords_w273 k A,
            (if ∃ j ≤ k + 1, lam ≤ c * chronMult (Fin.snoc u a) j then
              ((2 : ℝ) ^ wordSum0 (Fin.snoc u a))⁻¹ else 0) ≤
          ((2 : ℝ) ^ (a + 1))⁻¹ * ((c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) / lam) := by
        intro a _
        have hiff : ∀ u : Fin k → ℕ,
            (∃ j ≤ k + 1, lam ≤ c * chronMult (Fin.snoc u a) j) ↔
              (∃ j ≤ k, lam ≤ (c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) * chronMult u j) := fun u => by
          constructor
          · rintro ⟨j, hj, hle⟩; cases j with
            | zero => rw [chronMult_zero_w273, mul_one] at hle; linarith
            | succ j => rw [chronMult_snoc_succ_w273 u a j (by omega), ← mul_assoc] at hle; exact ⟨j, by omega, hle⟩
          · rintro ⟨j, hj, hle⟩; refine ⟨j + 1, by omega, ?_⟩
            rw [chronMult_snoc_succ_w273 u a j hj, ← mul_assoc]; exact hle
        have hrew : ∀ u : Fin k → ℕ,
            (if ∃ j ≤ k + 1, lam ≤ c * chronMult (Fin.snoc u a) j then
              ((2 : ℝ) ^ wordSum0 (Fin.snoc u a))⁻¹ else 0) =
            ((2 : ℝ) ^ (a + 1))⁻¹ *
              (if ∃ j ≤ k, lam ≤ (c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) * chronMult u j then
                ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0) := fun u => by
          by_cases h : ∃ j ≤ k, lam ≤ (c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) * chronMult u j
          · rw [ite_eq_left ((hiff u).mpr h), ite_eq_left h, wordSum0_fin_snoc, pow_add, mul_inv, mul_comm]
          · rw [ite_eq_right (mt (hiff u).mp h), ite_eq_right h, mul_zero]
        simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_filter]
        exact mul_le_mul_of_nonneg_left (ih (c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) (by positivity)) (by positivity)
      calc _ ≤ ∑ a ∈ Finset.range A, ((2 : ℝ) ^ (a + 1))⁻¹ * ((c * ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) / lam) :=
            Finset.sum_le_sum hstep
        _ = (c / lam) * ∑ a ∈ Finset.range A, ((2 : ℝ) ^ (a + 1))⁻¹ * ((3 : ℝ) / (2 : ℝ) ^ (a + 1)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        _ ≤ (c / lam) * 1 := mul_le_mul_of_nonneg_left (sum_tilted_step_le_one_w273 A) (by positivity)
        _ = c / lam := mul_one _

private lemma finite_doob_syracuse_slices_w273 (k : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    ∑ S ∈ Finset.Icc k (3 * k),
      ∑ _w ∈ (sliceFinset k S).filter (fun w => ∃ j ≤ k, lam < chronMult w j),
        ((2 : ℝ) ^ S)⁻¹ ≤ 1 / lam := by
  have hdisj : Set.PairwiseDisjoint (Finset.Icc k (3 * k) : Set ℕ)
      (fun S => (sliceFinset k S).filter (fun w => ∃ j ≤ k, lam < chronMult w j)) := by
    intro S₁ _ S₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact hne ((mem_sliceFinset_iff.mp (Finset.mem_filter.mp hw1).1).symm.trans
      (mem_sliceFinset_iff.mp (Finset.mem_filter.mp hw2).1))
  have heq : ∑ S ∈ Finset.Icc k (3 * k),
        ∑ w ∈ (sliceFinset k S).filter (fun w => ∃ j ≤ k, lam < chronMult w j), ((2 : ℝ) ^ S)⁻¹ =
      ∑ w ∈ (Finset.Icc k (3 * k)).biUnion
        (fun S => (sliceFinset k S).filter (fun w => ∃ j ≤ k, lam < chronMult w j)),
        ((2 : ℝ) ^ wordSum0 w)⁻¹ := by
    rw [Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun w hw => by
      rw [mem_sliceFinset_iff.mp (Finset.mem_filter.mp hw).1]
  rw [heq]
  have hsub : (Finset.Icc k (3 * k)).biUnion
        (fun S => (sliceFinset k S).filter (fun w => ∃ j ≤ k, lam < chronMult w j)) ⊆
      (boxWords_w273 k (3 * k)).filter (fun w => ∃ j ≤ k, lam < 1 * chronMult w j) := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨S, hS, hwS⟩
    have hS_le : S ≤ 3 * k := (Finset.mem_Icc.mp hS).2
    have hw_sum : wordSum0 w = S := mem_sliceFinset_iff.mp (Finset.mem_filter.mp hwS).1
    refine Finset.mem_filter.mpr ⟨?_, by simpa only [one_mul] using (Finset.mem_filter.mp hwS).2⟩
    simp only [boxWords_w273, Fintype.mem_piFinset, Finset.mem_range]; intro i
    have hle : w i + 1 ≤ wordSum0 w := Finset.single_le_sum (f := fun j : Fin k => w j + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    (finite_doob_syracuse_box_w273 k (3 * k) 1 lam one_pos hlam)

/-- Time-reversal involution on length-`k` Syracuse words (Wave 272D Axis 3). -/
private def revWord_w273 {k : ℕ} (w : Fin k → ℕ) : Fin k → ℕ :=
  fun i => w ⟨k - 1 - i.val, by omega⟩

private lemma wordSum0_revWord_w273 {k : ℕ} (w : Fin k → ℕ) :
    wordSum0 (revWord_w273 w) = wordSum0 w := by
  unfold wordSum0 revWord_w273
  refine Finset.sum_bij (fun i _ => ⟨k - 1 - i.val, by omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro j _; exact ⟨⟨k - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

private lemma chronSum_revWord_add_w273 {k m : ℕ} (hm : m ≤ k) (w : Fin k → ℕ) :
    chronSum (revWord_w273 w) m + chronSum w (k - m) = chronSum w k := by
  rw [chronSum_self_w273]
  unfold chronSum revWord_w273 wordSum0
  have h1 : ∑ r : Fin m, (if h : r.val < k then w ⟨k - 1 - (k - 1 - r.val), by omega⟩ + 1 else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m), (w i + 1) := by
    refine Finset.sum_bij (fun r _ => ⟨r.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩
    · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi; exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro r _; rw [dite_eq_left (by omega : r.val < k)]; congr 1; congr 1; ext; dsimp; omega
  have h2 : ∑ r : Fin (k - m), (if h : r.val < k then w ⟨k - 1 - r.val, by omega⟩ + 1 else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.val < m), (w i + 1) := by
    refine Finset.sum_bij (fun r _ => ⟨k - 1 - r.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro r₁ _ r₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro i hi; have hge := (Finset.mem_filter.mp hi).2
      exact ⟨⟨k - 1 - i.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro r _; rw [dite_eq_left (by omega : r.val < k)]
  rw [h1, h2, Finset.sum_filter_add_sum_filter_not]

private lemma chronMult_revWord_eq_w273 {k m : ℕ} (hm : m ≤ k) (w : Fin k → ℕ) :
    chronMult w k / chronMult w (k - m) = chronMult (revWord_w273 w) m := by
  unfold chronMult
  have hsum := chronSum_revWord_add_w273 hm w
  rw [← hsum, pow_add, show (3 : ℝ) ^ k = (3 : ℝ) ^ m * (3 : ℝ) ^ (k - m) by rw [← pow_add, Nat.add_sub_cancel' hm]]
  field_simp [(by positivity : (2 : ℝ) ^ chronSum (revWord_w273 w) m ≠ 0),
    (by positivity : (2 : ℝ) ^ chronSum w (k - m) ≠ 0), (by positivity : (3 : ℝ) ^ (k - m) ≠ 0)]

/-- Reversed-martingale Doob inequality on slices `S ∈ [k, 3k]` via `revWord_w273` involution (5 lines!). -/
private lemma finite_doob_syracuse_reversed_slices_w273 (k : ℕ) (B : ℝ) (hB : 0 < B) :
    ∑ S ∈ Finset.Icc k (3 * k),
      ∑ _w ∈ (sliceFinset k S).filter (fun w => ∃ a ≤ k, B < chronMult w k / chronMult w a),
        ((2 : ℝ) ^ S)⁻¹ ≤ 1 / B := by
  have heq : ∀ S ∈ Finset.Icc k (3 * k),
      ∑ _w ∈ (sliceFinset k S).filter (fun w => ∃ a ≤ k, B < chronMult w k / chronMult w a), ((2 : ℝ) ^ S)⁻¹ =
      ∑ _w ∈ (sliceFinset k S).filter (fun w => ∃ m ≤ k, B < chronMult w m), ((2 : ℝ) ^ S)⁻¹ := by
    intro S _
    refine Finset.sum_bij (fun w _ => revWord_w273 w) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro w hw
      have ⟨hwS, ⟨a, ha, hlt⟩⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨mem_sliceFinset_iff.mpr ((wordSum0_revWord_w273 w).trans (mem_sliceFinset_iff.mp hwS)),
        k - a, by omega, ?_⟩
      rw [← chronMult_revWord_eq_w273 (by omega : k - a ≤ k) w, Nat.sub_sub_self ha]; exact hlt
    · intro w₁ _ w₂ _ h; ext i
      have := congrFun h ⟨k - 1 - i.val, by omega⟩
      dsimp only [revWord_w273] at this
      have hidx : (⟨k - 1 - (k - 1 - i.val), by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
      rwa [hidx] at this
    · intro v hv
      have ⟨hvS, ⟨m, hm, hlt⟩⟩ := Finset.mem_filter.mp hv
      have hinv : revWord_w273 (revWord_w273 v) = v := by
        ext i; dsimp only [revWord_w273]; congr 1; ext; dsimp; omega
      refine ⟨revWord_w273 v, Finset.mem_filter.mpr
        ⟨mem_sliceFinset_iff.mpr ((wordSum0_revWord_w273 v).trans (mem_sliceFinset_iff.mp hvS)),
          k - m, by omega, ?_⟩, hinv⟩
      rw [chronMult_revWord_eq_w273 hm (revWord_w273 v), hinv]; exact hlt
  rw [Finset.sum_congr rfl heq]
  exact finite_doob_syracuse_slices_w273 k B hB

/-- Within-epoch all-pairs Doob inequality on slices `S ∈ [k, 3k]`: `≤ k / lam` for `lam ≥ 1`. -/
private lemma finite_doob_syracuse_allpairs_slices_w273 (k : ℕ) (lam : ℝ) (hlam : 1 ≤ lam) :
    ∑ S ∈ Finset.Icc k (3 * k),
      ∑ _w ∈ (sliceFinset k S).filter (fun w => ∃ a b, a ≤ b ∧ b ≤ k ∧ lam < chronMult w b / chronMult w a),
        ((2 : ℝ) ^ S)⁻¹ ≤ (k : ℝ) / lam := by
  have hlam_pos : 0 < lam := by linarith
  have hdisj : Set.PairwiseDisjoint (Finset.Icc k (3 * k) : Set ℕ)
      (fun S => (sliceFinset k S).filter (fun w => ∃ a b, a ≤ b ∧ b ≤ k ∧ lam < chronMult w b / chronMult w a)) := by
    intro S₁ _ S₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact hne ((mem_sliceFinset_iff.mp (Finset.mem_filter.mp hw1).1).symm.trans
      (mem_sliceFinset_iff.mp (Finset.mem_filter.mp hw2).1))
  have heq : ∑ S ∈ Finset.Icc k (3 * k),
        ∑ _w ∈ (sliceFinset k S).filter (fun w => ∃ a b, a ≤ b ∧ b ≤ k ∧ lam < chronMult w b / chronMult w a), ((2 : ℝ) ^ S)⁻¹ =
      ∑ w ∈ (Finset.Icc k (3 * k)).biUnion
        (fun S => (sliceFinset k S).filter (fun w => ∃ a b, a ≤ b ∧ b ≤ k ∧ lam < chronMult w b / chronMult w a)),
        ((2 : ℝ) ^ wordSum0 w)⁻¹ := by
    rw [Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun w hw => by
      rw [mem_sliceFinset_iff.mp (Finset.mem_filter.mp hw).1]
  rw [heq]
  have hsub : (Finset.Icc k (3 * k)).biUnion
        (fun S => (sliceFinset k S).filter (fun w => ∃ a b, a ≤ b ∧ b ≤ k ∧ lam < chronMult w b / chronMult w a)) ⊆
      (Finset.range k).biUnion (fun a =>
        (boxWords_w273 k (3 * k)).filter (fun w => ∃ j ≤ k - a, lam < chronMult w (a + j) / chronMult w a)) := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨S, hS, hwS⟩
    have hS_le : S ≤ 3 * k := (Finset.mem_Icc.mp hS).2
    have hw_sum : wordSum0 w = S := mem_sliceFinset_iff.mp (Finset.mem_filter.mp hwS).1
    rcases (Finset.mem_filter.mp hwS).2 with ⟨a, b, hab, hbk, hlt⟩
    have ha_lt : a < k := by
      by_contra hge
      have ha_eq : a = k := by omega
      have hb_eq : b = k := by omega
      rw [ha_eq, hb_eq] at hlt
      have hpos : 0 < chronMult w k := by unfold chronMult; positivity
      rw [div_self hpos.ne'] at hlt; linarith
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr ha_lt, Finset.mem_filter.mpr ⟨?_, b - a, by omega, ?_⟩⟩
    · simp only [boxWords_w273, Fintype.mem_piFinset, Finset.mem_range]; intro i
      have hle : w i + 1 ≤ wordSum0 w := Finset.single_le_sum (f := fun j : Fin k => w j + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · rwa [Nat.add_sub_cancel' hab]
  have hunion : ∑ w ∈ (Finset.range k).biUnion (fun a =>
        (boxWords_w273 k (3 * k)).filter (fun w => ∃ j ≤ k - a, lam < chronMult w (a + j) / chronMult w a)),
        ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤
      ∑ a ∈ Finset.range k,
        ∑ w ∈ (boxWords_w273 k (3 * k)).filter (fun w => ∃ j ≤ k - a, lam < chronMult w (a + j) / chronMult w a),
          ((2 : ℝ) ^ wordSum0 w)⁻¹ :=
    sum_biUnion_le_w273 (fun _ => by positivity)
  have hterm : ∀ a ∈ Finset.range k,
      ∑ w ∈ (boxWords_w273 k (3 * k)).filter (fun w => ∃ j ≤ k - a, lam < chronMult w (a + j) / chronMult w a),
        ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤ 1 / lam := by
    intro a ha
    have ha_le : a ≤ k := le_of_lt (Finset.mem_range.mp ha)
    have hkeq : k = a + (k - a) := (Nat.add_sub_cancel' ha_le).symm
    have hreidx : ∑ w ∈ (boxWords_w273 k (3 * k)).filter (fun w => ∃ j ≤ k - a, lam < chronMult w (a + j) / chronMult w a),
          ((2 : ℝ) ^ wordSum0 w)⁻¹ =
        ∑ w ∈ boxWords_w273 (a + (k - a)) (3 * k),
          if ∃ j ≤ k - a, lam < chronMult w (a + j) / chronMult w a then ((2 : ℝ) ^ wordSum0 w)⁻¹ else 0 := by
      rw [Finset.sum_filter, boxWords_reidx_sum_w273 hkeq]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [wordSum0_reidx_w273 hkeq, chronMult_reidx_w273 hkeq]
    rw [hreidx, boxWords_split_sum_w273]
    have hsplit : ∀ v₁ ∈ boxWords_w273 a (3 * k),
        ∑ v₂ ∈ boxWords_w273 (k - a) (3 * k),
          (if ∃ j ≤ k - a, lam < chronMult (concatChron_w273 v₁ v₂) (a + j) / chronMult (concatChron_w273 v₁ v₂) a then
            ((2 : ℝ) ^ wordSum0 (concatChron_w273 v₁ v₂))⁻¹ else 0) =
        ((2 : ℝ) ^ wordSum0 v₁)⁻¹ *
          ∑ v₂ ∈ (boxWords_w273 (k - a) (3 * k)).filter (fun v₂ => ∃ j ≤ k - a, lam < 1 * chronMult v₂ j),
            ((2 : ℝ) ^ wordSum0 v₂)⁻¹ := by
      intro v₁ _
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      have hiff : (∃ j ≤ k - a, lam < chronMult (concatChron_w273 v₁ v₂) (a + j) / chronMult (concatChron_w273 v₁ v₂) a) ↔
          (∃ j ≤ k - a, lam < 1 * chronMult v₂ j) := by
        constructor <;> rintro ⟨j, hj, hlt⟩ <;> refine ⟨j, hj, ?_⟩
        · rw [chronMult_concatChron_right_w273 hj, chronMult_concatChron_left_w273 le_rfl,
            mul_div_cancel_left₀ _ (by unfold chronMult; positivity)] at hlt
          simpa only [one_mul] using hlt
        · rw [chronMult_concatChron_right_w273 hj, chronMult_concatChron_left_w273 le_rfl,
            mul_div_cancel_left₀ _ (by unfold chronMult; positivity)]
          simpa only [one_mul] using hlt
      by_cases h : ∃ j ≤ k - a, lam < 1 * chronMult v₂ j
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, wordSum0_concatChron_w273, pow_add, mul_inv]
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_mul]
    calc _ ≤ 1 * (1 / lam) := mul_le_mul (sum_boxWords_weight_le_one_w273 a (3 * k))
          (finite_doob_syracuse_box_w273 (k - a) (3 * k) 1 lam one_pos hlam_pos)
          (Finset.sum_nonneg fun _ _ => by positivity) zero_le_one
      _ = 1 / lam := one_mul _
  calc _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hunion
    _ ≤ ∑ _a ∈ Finset.range k, (1 / lam) := Finset.sum_le_sum hterm
    _ = (k : ℝ) / lam := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]

/-! ### Part 1B: Tight-Window Chernoff (`δ = 1 / 20`), CRT Upper Bound, & All-Pass Bucket Induction -/

private lemma exp_neg_le_quad_w273 {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_const.sub continuous_id).add ((continuous_pow 2).div_const 2)).sub
        (Real.continuous_exp.comp continuous_neg) |>.continuousOn
    · intro t _
      have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
        have ha : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
        have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        exact ha.add hb
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by simpa using (hasDerivAt_id' t).neg.exp
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · intro t _
      have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
        have ha : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
        have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        exact ha.add hb
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by simpa using (hasDerivAt_id' t).neg.exp
      have hg' : HasDerivAt g ((-1 + t) - (-Real.exp (-t))) t := h1.sub h2
      rw [hg'.deriv]; linarith [Real.add_one_le_exp (-t)]
  have hge := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  rw [hg0] at hge; dsimp [g] at hge; linarith

private lemma exp_le_cubic_small_w273 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 8) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 4 := by
  have h := Real.exp_bound (x := y) (n := 3) (by rw [abs_of_nonneg hy0]; linarith) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat, Nat.succ_eq_add_one, Nat.cast_add, abs_of_nonneg hy0] at h
  have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at h
  have hle : Real.exp y - (1 + y + y ^ 2 / 2) ≤ y ^ 3 * ((3 + 1) / (6 * 3)) := (le_abs_self _).trans h
  have hcoef : y ^ 3 * ((3 + 1 : ℝ) / (6 * 3)) ≤ y ^ 3 / 4 := by nlinarith [show 0 ≤ y ^ 3 by positivity]
  linarith

private lemma sum_boxWords_mgf_w273 (k A : ℕ) (r : ℝ) :
    ∑ w ∈ boxWords_w273 k A, r ^ wordSum0 w = (∑ a ∈ Finset.range A, r ^ (a + 1)) ^ k := by
  induction k with
  | zero =>
    have hbox : boxWords_w273 0 A = {Fin.elim0} := by
      ext w; simp only [boxWords_w273, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [hbox, Finset.sum_singleton]
    have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    rw [h0, pow_zero, pow_zero]
  | succ k ih =>
    rw [boxWords_snoc_sum_w273]
    have hstep : ∀ a ∈ Finset.range A,
        ∑ u ∈ boxWords_w273 k A, r ^ wordSum0 (Fin.snoc u a) =
          r ^ (a + 1) * (∑ b ∈ Finset.range A, r ^ (b + 1)) ^ k := fun a _ => by
      have hrew : ∀ u : Fin k → ℕ, r ^ wordSum0 (Fin.snoc u a) = r ^ (a + 1) * r ^ wordSum0 u := fun u => by
        rw [wordSum0_fin_snoc, pow_add, mul_comm]
      simp_rw [hrew, ← Finset.mul_sum, ih]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, pow_succ']

private lemma tight_window_geom_chernoff_w273 (k : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - ∑ S ∈ tightWindow k δ, sliceProb k S ≤ 2 * Real.exp (-(δ ^ 2 / 8) * (k : ℝ)) := by
  set x : ℝ := δ / 4
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 8 := by dsimp [x]; linarith
  have h2em_pos : 0 < 2 * Real.exp (-x) - 1 := by linarith [Real.add_one_le_exp (-x)]
  have hmgf_hi : Real.exp (-(2 + δ) * x) * (1 / (2 * Real.exp (-x) - 1)) ≤ Real.exp (-2 * x ^ 2) := by
    rw [mul_one_div, div_le_iff₀ h2em_pos]
    have hsum : Real.exp x + Real.exp (-x - 2 * x ^ 2) ≤ 2 := by
      have h1 := exp_le_cubic_small_w273 hx0.le hx1
      have h2 := exp_neg_le_quad_w273 (show 0 ≤ x + 2 * x ^ 2 by positivity)
      rw [show -(x + 2 * x ^ 2) = -x - 2 * x ^ 2 by ring] at h2
      have hpoly : 1 + x + x ^ 2 / 2 + x ^ 3 / 4 + (1 - (x + 2 * x ^ 2) + (x + 2 * x ^ 2) ^ 2 / 2) =
          2 - x ^ 2 * (1 - 9 / 4 * x - 2 * x ^ 2) := by ring
      have hprod : 0 ≤ x ^ 2 * (1 - 9 / 4 * x - 2 * x ^ 2) := mul_nonneg (sq_nonneg x) (by nlinarith)
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-x)).le
    rw [mul_add, ← Real.exp_add, ← Real.exp_add, show -x + x = 0 by ring, Real.exp_zero,
      show -x + (-x - 2 * x ^ 2) = -2 * x - 2 * x ^ 2 by ring] at hmul2
    have hmul3 := mul_le_mul_of_nonneg_left (show Real.exp (-2 * x - 2 * x ^ 2) ≤ 2 * Real.exp (-x) - 1 by linarith)
      (Real.exp_pos (-2 * x ^ 2)).le
    have hcomb : Real.exp (-2 * x ^ 2) * Real.exp (-2 * x - 2 * x ^ 2) = Real.exp (-(2 + δ) * x) := by
      rw [← Real.exp_add]; congr 1; dsimp [x]; ring
    rwa [hcomb] at hmul3
  have h2ep_pos : 0 < 2 * Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hmgf_lo : Real.exp ((2 - δ) * x) * (1 / (2 * Real.exp x - 1)) ≤ Real.exp (-2 * x ^ 2) := by
    rw [mul_one_div, div_le_iff₀ h2ep_pos]
    have hsum : Real.exp (-x) + Real.exp (x - 2 * x ^ 2) ≤ 2 := by
      have h1 := exp_neg_le_quad_w273 hx0.le
      have h2 := exp_le_cubic_small_w273 (show 0 ≤ x - 2 * x ^ 2 by nlinarith) (by nlinarith)
      have hpoly : 1 - x + x ^ 2 / 2 + (1 + (x - 2 * x ^ 2) + (x - 2 * x ^ 2) ^ 2 / 2 + (x - 2 * x ^ 2) ^ 3 / 4) =
          2 - x ^ 2 * (1 + 7 / 4 * x - 1 / 2 * x ^ 2 - 3 * x ^ 3 + 2 * x ^ 4) := by ring
      have hx2 : x ^ 2 ≤ 1 / 64 := by nlinarith
      have hx3 : x ^ 3 ≤ 1 / 512 := by nlinarith
      have hx4 : 0 ≤ x ^ 4 := by positivity
      have hprod : 0 ≤ x ^ 2 * (1 + 7 / 4 * x - 1 / 2 * x ^ 2 - 3 * x ^ 3 + 2 * x ^ 4) :=
        mul_nonneg (sq_nonneg x) (by linarith)
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hsum (Real.exp_pos x).le
    rw [mul_add, ← Real.exp_add, ← Real.exp_add, show x + -x = 0 by ring, Real.exp_zero,
      show x + (x - 2 * x ^ 2) = 2 * x - 2 * x ^ 2 by ring] at hmul2
    have hmul3 := mul_le_mul_of_nonneg_left (show Real.exp (2 * x - 2 * x ^ 2) ≤ 2 * Real.exp x - 1 by linarith)
      (Real.exp_pos (-2 * x ^ 2)).le
    have hcomb : Real.exp (-2 * x ^ 2) * Real.exp (2 * x - 2 * x ^ 2) = Real.exp ((2 - δ) * x) := by
      rw [← Real.exp_add]; congr 1; dsimp [x]; ring
    linarith
  have hbox_bd : ∀ A : ℕ, 3 * k + 1 ≤ A →
      (1 - (2 : ℝ)⁻¹ ^ A) ^ k - ∑ S ∈ tightWindow k δ, sliceProb k S ≤
        2 * Real.exp (-(δ ^ 2 / 8) * (k : ℝ)) := by
    intro A hA
    have htot := sum_boxWords_weight_w273 k A
    have hsplit := (Finset.sum_filter_add_sum_filter_not (boxWords_w273 k A)
      (fun w => wordSum0 w ∈ tightWindow k δ) (fun w => ((2 : ℝ) ^ wordSum0 w)⁻¹)).symm
    have hin_eq : ∑ w ∈ (boxWords_w273 k A).filter (fun w => wordSum0 w ∈ tightWindow k δ), ((2 : ℝ) ^ wordSum0 w)⁻¹ =
        ∑ S ∈ tightWindow k δ, sliceProb k S := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := wordSum0) (t := tightWindow k δ)
        (fun w hw => (Finset.mem_filter.mp hw).2)]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hS_lt : S < 3 * k + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hS).1
      have hflt : ((boxWords_w273 k A).filter (fun w => wordSum0 w ∈ tightWindow k δ)).filter (fun w => wordSum0 w = S) =
          sliceFinset k S := by
        ext w; simp only [Finset.mem_filter, mem_sliceFinset_iff]
        refine ⟨fun h => h.2, fun h => ⟨⟨?_, h ▸ hS⟩, h⟩⟩
        simp only [boxWords_w273, Fintype.mem_piFinset, Finset.mem_range]; intro i
        have hle : w i + 1 ≤ wordSum0 w := Finset.single_le_sum (f := fun j : Fin k => w j + 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      rw [hflt]; unfold sliceProb
      exact Finset.sum_congr rfl fun w hw => by rw [mem_sliceFinset_iff.mp hw]
    have hout_le : ∑ w ∈ (boxWords_w273 k A).filter (fun w => wordSum0 w ∉ tightWindow k δ), ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤
        (∑ w ∈ (boxWords_w273 k A).filter (fun w => (2 + δ) * (k : ℝ) < (wordSum0 w : ℝ)), ((2 : ℝ) ^ wordSum0 w)⁻¹) +
        (∑ w ∈ (boxWords_w273 k A).filter (fun w => (wordSum0 w : ℝ) < (2 - δ) * (k : ℝ)), ((2 : ℝ) ^ wordSum0 w)⁻¹) := by
      have hsub : (boxWords_w273 k A).filter (fun w => wordSum0 w ∉ tightWindow k δ) ⊆
          ((boxWords_w273 k A).filter (fun w => (2 + δ) * (k : ℝ) < (wordSum0 w : ℝ))) ∪
          ((boxWords_w273 k A).filter (fun w => (wordSum0 w : ℝ) < (2 - δ) * (k : ℝ))) := by
        intro w hw; simp only [Finset.mem_filter, Finset.mem_union] at hw ⊢
        rcases hw with ⟨hwB, hnot⟩
        by_cases hhi : (2 + δ) * (k : ℝ) < (wordSum0 w : ℝ)
        · exact Or.inl ⟨hwB, hhi⟩
        · push Not at hhi
          have hS_le : wordSum0 w < 3 * k + 1 := by
            have : (wordSum0 w : ℝ) < (3 * k + 1 : ℕ) := by push_cast; nlinarith
            exact_mod_cast this
          have hlo : (wordSum0 w : ℝ) < (2 - δ) * (k : ℝ) := by
            by_contra hge; push Not at hge
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hS_le, hge, hhi⟩)
          exact Or.inr ⟨hwB, hlo⟩
      calc _ ≤ ∑ w ∈ _ ∪ _, ((2 : ℝ) ^ wordSum0 w)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ _ := sum_union_le_w273 (fun _ => by positivity)
    have hhi_le : ∑ w ∈ (boxWords_w273 k A).filter (fun w => (2 + δ) * (k : ℝ) < (wordSum0 w : ℝ)),
          ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤ Real.exp (-(δ ^ 2 / 8) * (k : ℝ)) := by
      have hmk : ∑ w ∈ (boxWords_w273 k A).filter (fun w => (2 + δ) * (k : ℝ) < (wordSum0 w : ℝ)), ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤
          Real.exp (-(2 + δ) * x * (k : ℝ)) * ∑ w ∈ boxWords_w273 k A, (Real.exp x / 2) ^ wordSum0 w := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun w hw => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
        have hgt := (Finset.mem_filter.mp hw).2
        have hexp_ge1 : 1 ≤ Real.exp (-(2 + δ) * x * (k : ℝ)) * (Real.exp x) ^ wordSum0 w := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
        calc ((2 : ℝ) ^ wordSum0 w)⁻¹ = 1 * ((2 : ℝ) ^ wordSum0 w)⁻¹ := (one_mul _).symm
          _ ≤ (Real.exp (-(2 + δ) * x * (k : ℝ)) * (Real.exp x) ^ wordSum0 w) * ((2 : ℝ) ^ wordSum0 w)⁻¹ :=
              mul_le_mul_of_nonneg_right hexp_ge1 (by positivity)
          _ = Real.exp (-(2 + δ) * x * (k : ℝ)) * (Real.exp x / 2) ^ wordSum0 w := by rw [div_pow, div_eq_mul_inv]; ring
      rw [sum_boxWords_mgf_w273] at hmk
      have hr_lt1 : Real.exp x / 2 < 1 := by have := exp_le_cubic_small_w273 hx0.le hx1; nlinarith
      have hgeo : ∑ a ∈ Finset.range A, (Real.exp x / 2) ^ (a + 1) ≤ 1 / (2 * Real.exp (-x) - 1) := by
        have h1 : ∀ a : ℕ, (Real.exp x / 2) ^ (a + 1) = (Real.exp x / 2) * (Real.exp x / 2) ^ a := fun a => pow_succ' _ _
        simp_rw [h1, ← Finset.mul_sum, geom_sum_eq hr_lt1.ne]
        have hq : ((Real.exp x / 2) ^ A - 1) / (Real.exp x / 2 - 1) ≤ 1 / (1 - Real.exp x / 2) := by
          rw [show ((Real.exp x / 2) ^ A - 1) / (Real.exp x / 2 - 1) =
              (1 - (Real.exp x / 2) ^ A) / (1 - Real.exp x / 2) by rw [← neg_div_neg_eq, neg_sub, neg_sub]]
          exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (Real.exp x / 2) ^ A by positivity]) (by linarith)
        have heq : (Real.exp x / 2) * (1 / (1 - Real.exp x / 2)) = 1 / (2 * Real.exp (-x) - 1) := by
          have hex : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          rw [div_mul_div_comm, mul_one, div_eq_div_iff (by linarith) h2em_pos.ne']; linear_combination 2 * hex
        exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans heq.le
      calc _ ≤ Real.exp (-(2 + δ) * x * (k : ℝ)) * (1 / (2 * Real.exp (-x) - 1)) ^ k :=
            hmk.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hgeo k) (by positivity))
        _ = (Real.exp (-(2 + δ) * x) * (1 / (2 * Real.exp (-x) - 1))) ^ k := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        _ ≤ (Real.exp (-2 * x ^ 2)) ^ k := pow_le_pow_left₀ (by positivity) hmgf_hi k
        _ = Real.exp (-(δ ^ 2 / 8) * (k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; dsimp [x]; ring
    have hlo_le : ∑ w ∈ (boxWords_w273 k A).filter (fun w => (wordSum0 w : ℝ) < (2 - δ) * (k : ℝ)),
          ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤ Real.exp (-(δ ^ 2 / 8) * (k : ℝ)) := by
      have hmk : ∑ w ∈ (boxWords_w273 k A).filter (fun w => (wordSum0 w : ℝ) < (2 - δ) * (k : ℝ)), ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤
          Real.exp ((2 - δ) * x * (k : ℝ)) * ∑ w ∈ boxWords_w273 k A, (Real.exp (-x) / 2) ^ wordSum0 w := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun w hw => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
        have hlt := (Finset.mem_filter.mp hw).2
        have hexp_ge1 : 1 ≤ Real.exp ((2 - δ) * x * (k : ℝ)) * (Real.exp (-x)) ^ wordSum0 w := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
        calc ((2 : ℝ) ^ wordSum0 w)⁻¹ = 1 * ((2 : ℝ) ^ wordSum0 w)⁻¹ := (one_mul _).symm
          _ ≤ (Real.exp ((2 - δ) * x * (k : ℝ)) * (Real.exp (-x)) ^ wordSum0 w) * ((2 : ℝ) ^ wordSum0 w)⁻¹ :=
              mul_le_mul_of_nonneg_right hexp_ge1 (by positivity)
          _ = Real.exp ((2 - δ) * x * (k : ℝ)) * (Real.exp (-x) / 2) ^ wordSum0 w := by rw [div_pow, div_eq_mul_inv]; ring
      rw [sum_boxWords_mgf_w273] at hmk
      have hr_lt1 : Real.exp (-x) / 2 < 1 := by have := exp_neg_le_quad_w273 hx0.le; nlinarith
      have hgeo : ∑ a ∈ Finset.range A, (Real.exp (-x) / 2) ^ (a + 1) ≤ 1 / (2 * Real.exp x - 1) := by
        have h1 : ∀ a : ℕ, (Real.exp (-x) / 2) ^ (a + 1) = (Real.exp (-x) / 2) * (Real.exp (-x) / 2) ^ a := fun a => pow_succ' _ _
        simp_rw [h1, ← Finset.mul_sum, geom_sum_eq hr_lt1.ne]
        have hq : ((Real.exp (-x) / 2) ^ A - 1) / (Real.exp (-x) / 2 - 1) ≤ 1 / (1 - Real.exp (-x) / 2) := by
          rw [show ((Real.exp (-x) / 2) ^ A - 1) / (Real.exp (-x) / 2 - 1) =
              (1 - (Real.exp (-x) / 2) ^ A) / (1 - Real.exp (-x) / 2) by rw [← neg_div_neg_eq, neg_sub, neg_sub]]
          exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (Real.exp (-x) / 2) ^ A by positivity]) (by linarith)
        have heq : (Real.exp (-x) / 2) * (1 / (1 - Real.exp (-x) / 2)) = 1 / (2 * Real.exp x - 1) := by
          have hex : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          rw [div_mul_div_comm, mul_one, div_eq_div_iff (by linarith) h2ep_pos.ne']; linear_combination 2 * hex
        exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans heq.le
      calc _ ≤ Real.exp ((2 - δ) * x * (k : ℝ)) * (1 / (2 * Real.exp x - 1)) ^ k :=
            hmk.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hgeo k) (by positivity))
        _ = (Real.exp ((2 - δ) * x) * (1 / (2 * Real.exp x - 1))) ^ k := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        _ ≤ (Real.exp (-2 * x ^ 2)) ^ k := pow_le_pow_left₀ (by positivity) hmgf_lo k
        _ = Real.exp (-(δ ^ 2 / 8) * (k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; dsimp [x]; ring
    linarith
  have htend : Filter.Tendsto (fun A : ℕ => (1 - (2 : ℝ)⁻¹ ^ A) ^ k - ∑ S ∈ tightWindow k δ, sliceProb k S)
      Filter.atTop (nhds (1 - ∑ S ∈ tightWindow k δ, sliceProb k S)) := by
    have h0 : Filter.Tendsto (fun A : ℕ => (2 : ℝ)⁻¹ ^ A) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h1 : Filter.Tendsto (fun A : ℕ => 1 - (2 : ℝ)⁻¹ ^ A) Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.sub h0
    have hpow : Filter.Tendsto (fun A : ℕ => (1 - (2 : ℝ)⁻¹ ^ A) ^ k) Filter.atTop (nhds 1) := by simpa using h1.pow k
    exact hpow.sub tendsto_const_nhds
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨3 * k + 1, hbox_bd⟩)

private lemma card_word_total_le_w273 {k S m₀ : ℕ} (Z : ℝ)
    {w : Fin k → ℕ} (hw : w ∈ sliceFinset k S) (y : ZMod (3 ^ m₀)) :
    ((modelDomain Z m₀).filter (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y)).card ≤
      M_per Z m₀ / 2 ^ S + 1 := by
  have hwS : wordSum0 w = S := mem_sliceFinset_iff.mp hw
  set A_set := (modelDomain Z m₀).filter (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y)
  have h2S_pos : 0 < 2 ^ S := by positivity
  have h3m_pos : 0 < 3 ^ m₀ := by positivity
  have hmod_eq : ∀ n₁ ∈ A_set, ∀ n₂ ∈ A_set,
      ((n₁ - nStart Z) / 2) % (2 ^ S * 3 ^ m₀) = ((n₂ - nStart Z) / 2) % (2 ^ S * 3 ^ m₀) := by
    intro n₁ hn₁ n₂ hn₂
    simp only [A_set, Finset.mem_filter] at hn₁ hn₂
    unfold modelDomain at hn₁ hn₂
    rcases Finset.mem_image.mp hn₁.1 with ⟨j₁, _, hjn₁⟩
    rcases Finset.mem_image.mp hn₂.1 with ⟨j₂, _, hjn₂⟩
    have hj1_eq : (n₁ - nStart Z) / 2 = j₁ := by rw [← hjn₁]; omega
    have hj2_eq : (n₂ - nStart Z) / 2 = j₂ := by rw [← hjn₂]; omega
    rw [hj1_eq, hj2_eq]
    have h2pow1 := (odd_and_syrWord_eq_iff k w n₁).mp ⟨(mem_modelDomain_bounds (Finset.mem_image.mpr ⟨j₁, ‹_›, hjn₁⟩)).1, hn₁.2.1⟩
    have h2pow2 := (odd_and_syrWord_eq_iff k w n₂).mp ⟨(mem_modelDomain_bounds (Finset.mem_image.mpr ⟨j₂, ‹_›, hjn₂⟩)).1, hn₂.2.1⟩
    rw [hwS] at h2pow1 h2pow2
    have hmod2 : j₁ % 2 ^ S = j₂ % 2 ^ S := by
      have hdiff : (nStart Z + 2 * j₁) % 2 ^ (S + 1) = (nStart Z + 2 * j₂) % 2 ^ (S + 1) := by rw [hjn₁, hjn₂, h2pow1, h2pow2]
      have hdvd : (2 ^ (S + 1) : ℤ) ∣ ((nStart Z + 2 * j₁ : ℕ) : ℤ) - ((nStart Z + 2 * j₂ : ℕ) : ℤ) :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hdiff))
      have h2j : (2 ^ (S + 1) : ℤ) ∣ 2 * ((j₁ : ℤ) - (j₂ : ℤ)) := by convert hdvd using 1; push_cast; ring
      rw [pow_succ'] at h2j
      have h2S_dvd : (2 ^ S : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) := by rcases h2j with ⟨t, ht⟩; exact ⟨t, by linarith⟩
      exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h2S_dvd)
    have hmod3 : j₁ % 3 ^ m₀ = j₂ % 3 ^ m₀ := by
      have hz : ((nStart Z + 2 * j₁ : ℕ) : ZMod (3 ^ m₀)) = ((nStart Z + 2 * j₂ : ℕ) : ZMod (3 ^ m₀)) := by
        rw [hjn₁, hjn₂, hn₁.2.2, hn₂.2.2]
      push_cast at hz
      have h2z : (2 : ZMod (3 ^ m₀)) * (j₁ : ZMod (3 ^ m₀)) = (2 : ZMod (3 ^ m₀)) * (j₂ : ZMod (3 ^ m₀)) := add_left_cancel hz
      let u2 : (ZMod (3 ^ m₀))ˣ := ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 3).pow_right m₀)
      have hu2 : (u2 : ZMod (3 ^ m₀)) = 2 := ZMod.coe_unitOfCoprime 2 _
      rw [← hu2] at h2z
      have hjz : (j₁ : ZMod (3 ^ m₀)) = (j₂ : ZMod (3 ^ m₀)) := by
        simpa [← mul_assoc] using congrArg (fun z => (↑(u2⁻¹) : ZMod (3 ^ m₀)) * z) h2z
      simpa [ZMod.val_natCast] using congrArg ZMod.val hjz
    have hd2 : ((2 ^ S : ℕ) : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hmod2))
    have hd3 : ((3 ^ m₀ : ℕ) : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hmod3))
    have hcopZ : IsCoprime ((2 ^ S : ℕ) : ℤ) ((3 ^ m₀ : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((by decide : Nat.Coprime 2 3).pow S m₀)
    have hd23 : ((2 ^ S * 3 ^ m₀ : ℕ) : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) := by push_cast; exact hcopZ.mul_dvd hd2 hd3
    exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd23)
  have hcard_le : A_set.card ≤ (Finset.range (M_per Z m₀ / 2 ^ S + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun n => ((n - nStart Z) / 2) / (2 ^ S * 3 ^ m₀)) ?_ ?_
    · intro n hn
      have hdom := (Finset.mem_filter.mp hn).1
      unfold modelDomain at hdom
      rcases Finset.mem_image.mp hdom with ⟨j, hj, hjn⟩
      have hj_lt : j < M_per Z m₀ * 3 ^ m₀ := Finset.mem_range.mp hj
      have hj_eq : (n - nStart Z) / 2 = j := by rw [← hjn]; omega
      rw [Finset.mem_coe, Finset.mem_range]; dsimp only
      rw [hj_eq, Nat.div_lt_iff_lt_mul (Nat.mul_pos h2S_pos h3m_pos)]
      have h1 : M_per Z m₀ < (M_per Z m₀ / 2 ^ S + 1) * 2 ^ S := by
        have hda := Nat.div_add_mod (M_per Z m₀) (2 ^ S)
        have hml := Nat.mod_lt (M_per Z m₀) h2S_pos
        rw [add_mul, one_mul, mul_comm (M_per Z m₀ / 2 ^ S)]; omega
      calc j < M_per Z m₀ * 3 ^ m₀ := hj_lt
        _ ≤ (M_per Z m₀ / 2 ^ S + 1) * 2 ^ S * 3 ^ m₀ := Nat.mul_le_mul_right _ (le_of_lt h1)
        _ = (M_per Z m₀ / 2 ^ S + 1) * (2 ^ S * 3 ^ m₀) := by ring
    · intro n₁ hn₁ n₂ hn₂ hdiv; dsimp only at hdiv
      have hdom1 := (Finset.mem_filter.mp hn₁).1; have hdom2 := (Finset.mem_filter.mp hn₂).1
      unfold modelDomain at hdom1 hdom2
      rcases Finset.mem_image.mp hdom1 with ⟨j₁, _, hjn₁⟩
      rcases Finset.mem_image.mp hdom2 with ⟨j₂, _, hjn₂⟩
      have hme := hmod_eq n₁ hn₁ n₂ hn₂
      have h1 := Nat.div_add_mod ((n₁ - nStart Z) / 2) (2 ^ S * 3 ^ m₀)
      have h2 := Nat.div_add_mod ((n₂ - nStart Z) / 2) (2 ^ S * 3 ^ m₀)
      have hj_eq : (n₁ - nStart Z) / 2 = (n₂ - nStart Z) / 2 := by rw [← h1, ← h2, hdiv, hme]
      omega
  simpa only [Finset.card_range] using hcard_le

private lemma three_halves_pow_le_rpow_w273 {k : ℕ} :
    (3 / 2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((3 / 5 : ℝ) * (k : ℝ)) := by
  have h32 : (3 / 2 : ℝ) ^ 5 ≤ 2 ^ 3 := by norm_num
  have h1 : ((3 / 2 : ℝ) ^ k) ^ 5 ≤ ((2 : ℝ) ^ ((3 / 5 : ℝ) * (k : ℝ))) ^ 5 := by
    rw [← pow_mul, mul_comm k 5, pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (3 / 5 : ℝ) * (k : ℝ) * (5 : ℕ) = ((3 * k : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h32 k
  exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) h1

private lemma three_halves_pow_small_w273 {k : ℕ} {Z : ℝ} (hZ_pos : 0 < Z)
    (hL_ge : (100000 : ℝ) ≤ log2 Z) (hk_le : (k : ℝ) ≤ (9 / 20 : ℝ) * log2 Z) :
    3 * (3 / 2 : ℝ) ^ k + 1 ≤ Z / 4 := by
  have hZ_2L : (2 : ℝ) ^ log2 Z = Z := two_rpow_log2 hZ_pos
  have hsmall : (3 / 2 : ℝ) ^ k ≤ Z / 16 := by
    calc (3 / 2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((3 / 5 : ℝ) * (k : ℝ)) := three_halves_pow_le_rpow_w273
      _ ≤ (2 : ℝ) ^ (log2 Z - 4) := pow_le_rpow_two_of_le (by linarith)
      _ = Z / 16 := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num), hZ_2L, Real.rpow_neg (by norm_num)]; norm_num; ring
  have hZ_ge : (100 : ℝ) ≤ Z := by
    calc (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ log2 Z := pow_le_rpow_two_of_le (by linarith)
      _ = Z := hZ_2L
  linarith

private lemma exp_neg_lin_le_exp_neg_log_sq_w273 {α c L : ℝ} (hα : 0 < α) (hc : 0 < c) (hL : 1 ≤ L) :
    Real.exp (-α * L) ≤ Real.exp (64 * c ^ 2 / α) * Real.exp (-c * (Real.log L) ^ 2) := by
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hlog4 : Real.log L ≤ 4 * L ^ (1 / 4 : ℝ) := by
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L ^ (1 / 4 : ℝ) by positivity)
    rw [Real.log_rpow (by linarith)] at h4; linarith
  have hsq16 : (Real.log L) ^ 2 ≤ 16 * Real.sqrt L := by
    have h := pow_le_pow_left₀ (Real.log_nonneg hL) hlog4 2
    rw [mul_pow, ← Real.rpow_natCast (L ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by linarith),
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
    linarith
  have hsq0 : 0 ≤ (Real.sqrt (α * L) - 8 * c / Real.sqrt α) ^ 2 := sq_nonneg _
  have h1 : (Real.sqrt (α * L)) ^ 2 = α * L := Real.sq_sqrt (by positivity)
  have h2 : (8 * c / Real.sqrt α) ^ 2 = 64 * c ^ 2 / α := by rw [div_pow, mul_pow, Real.sq_sqrt hα.le]; ring
  have h3 : Real.sqrt (α * L) * (8 * c / Real.sqrt α) = 8 * c * Real.sqrt L := by
    rw [Real.sqrt_mul hα.le]; field_simp [(Real.sqrt_pos.mpr hα).ne']
  have hexp : (Real.sqrt (α * L) - 8 * c / Real.sqrt α) ^ 2 =
      (Real.sqrt (α * L)) ^ 2 - 2 * (Real.sqrt (α * L) * (8 * c / Real.sqrt α)) + (8 * c / Real.sqrt α) ^ 2 := by ring
  rw [h1, h2, h3] at hexp
  have ham : 16 * c * Real.sqrt L ≤ α * L + 64 * c ^ 2 / α := by linarith
  have hc_sq : c * (Real.log L) ^ 2 ≤ 16 * c * Real.sqrt L := by linarith [mul_le_mul_of_nonneg_left hsq16 hc.le]
  linarith

private lemma poly_mul_exp_neg_log_sq_le_w273 {c L : ℝ} (hc : 0 < c) (hL : 1 ≤ L) :
    L * Real.exp (-c * (Real.log L) ^ 2) ≤ Real.exp (1 / (2 * c)) * Real.exp (-(c / 2) * (Real.log L) ^ 2) := by
  have hL_eq : L = Real.exp (Real.log L) := (Real.exp_log (by linarith)).symm
  calc L * Real.exp (-c * (Real.log L) ^ 2)
      = Real.exp (Real.log L + -c * (Real.log L) ^ 2) := by
          conv_lhs => arg 1; rw [hL_eq]
          rw [← Real.exp_add]
    _ ≤ Real.exp (1 / (2 * c) + -(c / 2) * (Real.log L) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : 0 ≤ (Real.sqrt (c / 2) * Real.log L - 1 / (2 * Real.sqrt (c / 2))) ^ 2 := sq_nonneg _
        have h1 : (Real.sqrt (c / 2)) ^ 2 = c / 2 := Real.sq_sqrt (by positivity)
        have h2 : (1 / (2 * Real.sqrt (c / 2))) ^ 2 = 1 / (2 * c) := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        have h3 : Real.sqrt (c / 2) * Real.log L * (1 / (2 * Real.sqrt (c / 2))) = Real.log L / 2 := by
          field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < c / 2)).ne']
        have hexp : (Real.sqrt (c / 2) * Real.log L - 1 / (2 * Real.sqrt (c / 2))) ^ 2 =
            (Real.sqrt (c / 2)) ^ 2 * (Real.log L) ^ 2 -
              2 * (Real.sqrt (c / 2) * Real.log L * (1 / (2 * Real.sqrt (c / 2)))) +
              (1 / (2 * Real.sqrt (c / 2))) ^ 2 := by ring
        rw [h1, h2, h3] at hexp; linarith
    _ = Real.exp (1 / (2 * c)) * Real.exp (-(c / 2) * (Real.log L) ^ 2) := Real.exp_add _ _

private lemma sliceProb_nonneg_w273 (q B : ℕ) : 0 ≤ sliceProb q B := by
  unfold sliceProb; exact Finset.sum_nonneg fun _ _ => by positivity

/-- Single-pass ceiling `M_sp(Λ_all, Z)` switching at `Z_*^{all} = Λ_all^(2/3)` (Wave 272D Axis 3). -/
noncomputable def M_sp (Λ_all Z : ℝ) : ℝ :=
  if Z ≤ Λ_all ^ ((2 : ℝ) / 3) then Λ_all else Λ_all ^ ((2 : ℝ) / 3) * Z

private lemma M_sp_ge_two_mul_w273 {Λ_all Z : ℝ} (hΛ : 64 ≤ Λ_all) (hZ : 0 < Z) :
    2 * Z ≤ M_sp Λ_all Z := by
  have hΛpos : 0 < Λ_all := by linarith
  have hB4 : (4 : ℝ) ≤ Λ_all ^ ((1 : ℝ) / 3) := rpow_one_third_ge_four_w273 hΛ
  have hB2 : (16 : ℝ) ≤ Λ_all ^ ((2 : ℝ) / 3) := by
    have h : Λ_all ^ ((2 : ℝ) / 3) = (Λ_all ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hΛpos.le]; congr 1; norm_num
    rw [h]; nlinarith
  have hB3 : Λ_all ^ ((2 : ℝ) / 3) * Λ_all ^ ((1 : ℝ) / 3) = Λ_all := by
    rw [← Real.rpow_add hΛpos]; norm_num
  unfold M_sp; split_ifs with h
  · nlinarith
  · nlinarith

private lemma M_sp_mono_w273 {Λ_all Z₁ Z₂ : ℝ} (hΛ : 1 ≤ Λ_all) (hZ : Z₁ ≤ Z₂) :
    M_sp Λ_all Z₁ ≤ M_sp Λ_all Z₂ := by
  have hΛpos : 0 < Λ_all := by linarith
  have h13_le_23 : Λ_all ^ ((1 : ℝ) / 3) ≤ Λ_all ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le hΛ (by norm_num)
  have hB3 : Λ_all ^ ((2 : ℝ) / 3) * Λ_all ^ ((1 : ℝ) / 3) = Λ_all := by
    rw [← Real.rpow_add hΛpos]; norm_num
  unfold M_sp; split_ifs with h1 h2 h2
  · exact le_rfl
  · push Not at h2
    calc Λ_all = Λ_all ^ ((2 : ℝ) / 3) * Λ_all ^ ((1 : ℝ) / 3) := hB3.symm
      _ ≤ Λ_all ^ ((2 : ℝ) / 3) * Λ_all ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_left h13_le_23 (by positivity)
      _ ≤ Λ_all ^ ((2 : ℝ) / 3) * Z₂ := mul_le_mul_of_nonneg_left h2.le (by positivity)
  · linarith
  · exact mul_le_mul_of_nonneg_left hZ (by positivity)

/-- All-pass draw-up bad-orbit predicate directly on frozen `Collatz.iter`. -/
def B_all (g₀ : ℕ) (Λ_all Z : ℝ) (n : ℕ) : Prop :=
  n % 2 = 1 ∧ ¬ (∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧
    (∀ s ≤ t, (Collatz.iter s n : ℝ) ≤ M_sp Λ_all Z) ∧
    (∀ u s, u ≤ s → s ≤ t → (Collatz.iter s n : ℝ) ≤ Λ_all * (Collatz.iter u n : ℝ)))

private noncomputable def badProbAll (g₀ : ℕ) (Λ_all Z : ℝ) (m₀ : ℕ) (f : ZMod (3 ^ m₀) → ℝ) : ℝ :=
  ∑ n ∈ modelDomain Z m₀, if B_all g₀ Λ_all Z n then modelWeight Z m₀ f n else 0

private noncomputable def countBadAll (g₀ : ℕ) (Λ_all Z : ℝ) (M : ℕ) (x : ZMod (3 ^ M)) : ℕ :=
  ((modelDomain Z M).filter (fun n : ℕ => (n : ZMod (3 ^ M)) = x ∧ B_all g₀ Λ_all Z n)).card

private lemma countBadAll_le_M_per_w273 (g₀ : ℕ) (Λ_all Z : ℝ) (M : ℕ) (x : ZMod (3 ^ M)) :
    countBadAll g₀ Λ_all Z M x ≤ M_per Z M := by
  unfold countBadAll
  calc _ ≤ ((modelDomain Z M).filter (fun n : ℕ => (n : ZMod (3 ^ M)) = x)).card :=
        Finset.card_le_card fun n hn => by simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
    _ = M_per Z M := card_modelDomain_residue Z M x

private lemma badProbAll_nonneg_w273 {g₀ m₀ : ℕ} {Λ_all Z : ℝ} {f : ZMod (3 ^ m₀) → ℝ}
    (hf0 : ∀ y, 0 ≤ f y) : 0 ≤ badProbAll g₀ Λ_all Z m₀ f := by
  unfold badProbAll; refine Finset.sum_nonneg fun n _ => ?_
  split_ifs
  · unfold modelWeight; exact div_nonneg (hf0 _) (Nat.cast_nonneg _)
  · exact le_rfl

private lemma badProbAll_le_one_w273 {g₀ m₀ : ℕ} {Λ_all Z : ℝ} {f : ZMod (3 ^ m₀) → ℝ}
    (hM : 1 ≤ M_per Z m₀) (hf0 : ∀ y, 0 ≤ f y)
    (hfavg : ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1) :
    badProbAll g₀ Λ_all Z m₀ f ≤ 1 := by
  calc badProbAll g₀ Λ_all Z m₀ f ≤ ∑ n ∈ modelDomain Z m₀, modelWeight Z m₀ f n := by
        unfold badProbAll; refine Finset.sum_le_sum fun n _ => ?_
        split_ifs
        · exact le_rfl
        · unfold modelWeight; exact div_nonneg (hf0 _) (Nat.cast_nonneg _)
    _ = 1 := sum_modelWeight_eq_one hM hfavg

private lemma badProbAll_eq_zero_of_le_half_w273 {g₀ m₀ : ℕ} {Λ_all Z : ℝ} {f : ZMod (3 ^ m₀) → ℝ}
    (hΛ : 64 ≤ Λ_all) (hZ_pos : 0 < Z) (hZ : Z ≤ (g₀ : ℝ) / 2) :
    badProbAll g₀ Λ_all Z m₀ f = 0 := by
  unfold badProbAll
  refine Finset.sum_eq_zero fun n hn => ?_
  have ⟨_, _, hn_hi⟩ := mem_modelDomain_bounds hn
  have hZM := M_sp_ge_two_mul_w273 hΛ hZ_pos
  have hnotB : ¬ B_all g₀ Λ_all Z n := by
    intro hB; apply hB.2
    refine ⟨0, ?_, fun s hs => ?_, fun u s hus hs => ?_⟩
    · simp only [Collatz.iter]; exact_mod_cast (lt_of_lt_of_le hn_hi (by linarith) : (n : ℝ) < (g₀ : ℝ)).le
    · have hs0 : s = 0 := by omega
      subst hs0; simp only [Collatz.iter]; linarith
    · have hu0 : u = 0 := by omega
      have hs0 : s = 0 := by omega
      subst hu0; subst hs0; simp only [Collatz.iter]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact ite_eq_right hnotB

/-- All-pass safe words on slice `S`: single-pass Doob everywhere, plus reversed-martingale (`B = Λ^(1/3)`)
and within-epoch all-pairs (`Λ / 8`) Doob whenever `Z > Λ^(2/3)`. -/
private noncomputable def safeWordsAll (Λ_all Z : ℝ) (k S : ℕ) : Finset (Fin k → ℕ) :=
  (sliceFinset k S).filter (fun w =>
    (∀ j ≤ k, chronMult w j ≤ M_sp Λ_all Z / (8 * Z)) ∧
    (Λ_all ^ ((2 : ℝ) / 3) < Z →
      (∀ a ≤ k, chronMult w k / chronMult w a ≤ Λ_all ^ ((1 : ℝ) / 3)) ∧
      (∀ a b, a ≤ b → b ≤ k → chronMult w b / chronMult w a ≤ Λ_all / 8)))

/-- 1-epoch all-pass inheritance for `B_all` using the exact `1/50` zero-log rational drift margin
(Wave 272D Axis 3, Catch #3-B). -/
private lemma B_all_step_of_safe_w273 {g₀ k S m₀ : ℕ} {Λ_all Z : ℝ}
    (hΛ : 64 ≤ Λ_all) (hZ_pos : 0 < Z) (hL_ge : (100000 : ℝ) ≤ log2 Z)
    (hk_le : (k : ℝ) ≤ (9 / 20 : ℝ) * log2 Z)
    (hL'_lo : (79 / 100 : ℝ) * log2 Z ≤ log2 (((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z))
    (hZS_le_Z : ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z ≤ Z)
    {n : ℕ} (hn_dom : n ∈ modelDomain Z m₀)
    {w : Fin k → ℕ} (hw : w ∈ safeWordsAll Λ_all Z k S) (hnw : syrWord k n = w)
    (hB : B_all g₀ Λ_all Z n) :
    B_all g₀ Λ_all (((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z) (syrIter k n) := by
  set Z' : ℝ := ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
  have hZ'_pos : 0 < Z' := by dsimp [Z']; positivity
  have hΛpos : 0 < Λ_all := by linarith
  have ⟨hn_odd, hn_lo, hn_hi⟩ := mem_modelDomain_bounds hn_dom
  have hn_pos : 1 ≤ n := by omega
  have hw_slice : w ∈ sliceFinset k S := (Finset.mem_filter.mp hw).1
  have ⟨hw_sp, hw_hi⟩ := (Finset.mem_filter.mp hw).2
  have hwS : wordSum0 w = S := mem_sliceFinset_iff.mp hw_slice
  have hZM := M_sp_ge_two_mul_w273 hΛ hZ_pos
  have hB3 : Λ_all ^ ((2 : ℝ) / 3) * Λ_all ^ ((1 : ℝ) / 3) = Λ_all := by
    rw [← Real.rpow_add hΛpos]; norm_num
  refine ⟨syrIter_odd k n hn_odd, ?_⟩
  rintro ⟨t', ht'_low, ht'_sp, ht'_du⟩
  apply hB.2
  have hpath_sum : (syrPath k n).sum = S := by rw [← wordSum0_syrWord k n hn_odd, hnw, hwS]
  have hsyr_eq : ∀ j ≤ k, (syrIter j n : ℝ) = chronMult w j * (n : ℝ) +
      (wordNum3 (syrWord j n) : ℝ) / (2 : ℝ) ^ wordSum0 (syrWord j n) := by
    intro j hj
    have haff := syrAffine_syrWord j n hn_odd
    have hcs : wordSum0 (syrWord j n) = chronSum w j := by rw [← hnw]; exact (chronSum_syrWord_w273 j k n hj hn_odd).symm
    have h1 : (2 : ℝ) ^ wordSum0 (syrWord j n) * (syrIter j n : ℝ) =
        (3 : ℝ) ^ j * (n : ℝ) + (wordNum3 (syrWord j n) : ℝ) := by exact_mod_cast haff
    unfold chronMult; rw [← hcs]
    field_simp [(by positivity : (2 : ℝ) ^ wordSum0 (syrWord j n) ≠ 0)]; linarith
  have hsyr_ge : ∀ j ≤ k, chronMult w j * (n : ℝ) ≤ (syrIter j n : ℝ) := fun j hj => by
    rw [hsyr_eq j hj]; linarith [show (0 : ℝ) ≤ (wordNum3 (syrWord j n) : ℝ) / (2 : ℝ) ^ wordSum0 (syrWord j n) by positivity]
  have hsp_epoch : ∀ s ≤ k + S, (Collatz.iter s n : ℝ) ≤ M_sp Λ_all Z := by
    intro s hs
    have hodd_cap : ∀ j ≤ k, 3 * syrIter j n + 1 ≤ Nat.floor (M_sp Λ_all Z) := by
      intro j hj
      have hnum_lt := wordNum3_div_two_pow_lt_w273 (syrWord j n)
      have h32_le : (3 / 2 : ℝ) ^ j ≤ (3 / 2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hj
      have hdrift := three_halves_pow_small_w273 hZ_pos hL_ge hk_le
      have hcm := hw_sp j hj
      have hcm_nn : 0 ≤ chronMult w j := by unfold chronMult; positivity
      have hbound : (3 * syrIter j n + 1 : ℝ) ≤ M_sp Λ_all Z := by
        rw [hsyr_eq j hj]
        have hmul1 : chronMult w j * (n : ℝ) ≤ chronMult w j * (2 * Z) := mul_le_mul_of_nonneg_left hn_hi.le hcm_nn
        have hmul2 : chronMult w j * (2 * Z) ≤ (M_sp Λ_all Z / (8 * Z)) * (2 * Z) := mul_le_mul_of_nonneg_right hcm (by linarith)
        have hsimp : (M_sp Λ_all Z / (8 * Z)) * (2 * Z) = M_sp Λ_all Z / 4 := by field_simp [hZ_pos.ne']; ring
        linarith
      exact Nat.le_floor (by push_cast; exact hbound)
    have hstep := collatz_iter_le_of_syrIter_le_w273 hn_odd hodd_cap s (by omega)
    exact (by exact_mod_cast hstep : _ ≤ (Nat.floor (M_sp Λ_all Z) : ℝ)).trans (Nat.floor_le (by linarith))
  refine ⟨k + S + t', ?_, ?_, ?_⟩
  · rw [collatz_iter_add_w260, ← hpath_sum, ← syrIter_eq_iter k n hn_odd]; exact ht'_low
  · intro s hs
    by_cases hs_in : s ≤ k + S
    · exact hsp_epoch s hs_in
    · have hs_rem : s = (k + S) + (s - (k + S)) := by omega
      rw [hs_rem, collatz_iter_add_w260, ← hpath_sum, ← syrIter_eq_iter k n hn_odd, hpath_sum]
      exact (ht'_sp (s - (k + S)) (by omega)).trans (M_sp_mono_w273 (by linarith) hZS_le_Z)
  · intro u s hus hs
    by_cases hu_out : k + S < u
    · have hu_rem : u = (k + S) + (u - (k + S)) := by omega
      have hs_rem : s = (k + S) + (s - (k + S)) := by omega
      rw [hu_rem, hs_rem, collatz_iter_add_w260 (k + S), collatz_iter_add_w260 (k + S), ← hpath_sum, ← syrIter_eq_iter k n hn_odd, hpath_sum]
      exact ht'_du (u - (k + S)) (s - (k + S)) (by omega) (by omega)
    · push Not at hu_out
      by_cases hZ_small : Z ≤ Λ_all ^ ((2 : ℝ) / 3)
      · have hMsp_eq : M_sp Λ_all Z = Λ_all := ite_eq_left hZ_small
        have hs_le_Λ : (Collatz.iter s n : ℝ) ≤ Λ_all := by
          by_cases hs_in : s ≤ k + S
          · exact hMsp_eq ▸ hsp_epoch s hs_in
          · have hs_rem : s = (k + S) + (s - (k + S)) := by omega
            rw [hs_rem, collatz_iter_add_w260 (k + S), ← hpath_sum, ← syrIter_eq_iter k n hn_odd, hpath_sum]
            exact (ht'_sp (s - (k + S)) (by omega)).trans ((M_sp_mono_w273 (Λ_all := Λ_all) (by linarith) hZS_le_Z).trans hMsp_eq.le)
        have hu_ge1 : (1 : ℝ) ≤ (Collatz.iter u n : ℝ) := by exact_mod_cast collatz_iter_pos_w273 hn_pos u
        nlinarith
      · push Not at hZ_small
        obtain ⟨hw_rev, hw_allp⟩ := hw_hi hZ_small
        have hcm_k : chronMult w k * Z = Z' := by unfold chronMult; rw [chronSum_self_w273, hwS]
        have hrev_lo : ∀ a ≤ k, Z' / Λ_all ^ ((1 : ℝ) / 3) ≤ (syrIter a n : ℝ) := fun a ha => by
          have h1 := hw_rev a ha
          have hcm_a_pos : 0 < chronMult w a := by unfold chronMult; positivity
          have h2 : chronMult w k / Λ_all ^ ((1 : ℝ) / 3) ≤ chronMult w a := by
            rw [div_le_iff₀ (by positivity), mul_comm]; exact (div_le_iff₀ hcm_a_pos).mp h1
          calc Z' / Λ_all ^ ((1 : ℝ) / 3) = (chronMult w k / Λ_all ^ ((1 : ℝ) / 3)) * Z := by rw [← hcm_k]; ring
            _ ≤ chronMult w a * Z := mul_le_mul_of_nonneg_right h2 hZ_pos.le
            _ ≤ chronMult w a * (n : ℝ) := mul_le_mul_of_nonneg_left hn_lo hcm_a_pos.le
            _ ≤ (syrIter a n : ℝ) := hsyr_ge a ha
        by_cases hs_in : s ≤ k + S
        · -- Both `u ≤ s ≤ k + S`: use the `1/50` zero-log rational margin + `collatz_iter_drawup_of_syrIter_w273`!
          have hodd_du : ∀ a b, a ≤ b → b ≤ k → (3 * syrIter b n + 1 : ℝ) ≤ Λ_all * (syrIter a n : ℝ) := by
            intro a b hab hbk
            have hcm_a_pos : 0 < chronMult w a := by unfold chronMult; positivity
            have hrat : chronMult w b * (n : ℝ) ≤ (Λ_all / 8) * (syrIter a n : ℝ) := by
              have h1 := hw_allp a b hab hbk
              have h2 : chronMult w b ≤ (Λ_all / 8) * chronMult w a := (div_le_iff₀ hcm_a_pos).mp h1
              calc chronMult w b * (n : ℝ) ≤ ((Λ_all / 8) * chronMult w a) * (n : ℝ) :=
                    mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)
                _ = (Λ_all / 8) * (chronMult w a * (n : ℝ)) := by ring
                _ ≤ (Λ_all / 8) * (syrIter a n : ℝ) := mul_le_mul_of_nonneg_left (hsyr_ge a (by omega)) (by positivity)
            -- `1/50` zero-log rational margin: `3 * (3/2)^k + 1 ≤ Z' / Λ^(1/3) ≤ syrIter a n`!
            have hdrift_a : 3 * (3 / 2 : ℝ) ^ k + 1 ≤ (syrIter a n : ℝ) := by
              have hB_lt : Λ_all ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * log2 Z) := by
                have h1 : (Λ_all ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) ≤ ((2 : ℝ) ^ ((1 / 2 : ℝ) * log2 Z)) ^ (2 : ℕ) := by
                  rw [← Real.rpow_natCast (Λ_all ^ _), ← Real.rpow_mul hΛpos.le,
                    ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
                  have he1 : (1 : ℝ) / 3 * (2 : ℕ) = (2 : ℝ) / 3 := by push_cast; ring
                  have he2 : (1 / 2 : ℝ) * log2 Z * (2 : ℕ) = log2 Z := by push_cast; ring
                  rw [he1, he2, two_rpow_log2 hZ_pos]; exact hZ_small.le
                exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) h1
              have hZ'_ge : (2 : ℝ) ^ ((79 / 100 : ℝ) * log2 Z) ≤ Z' := by
                rw [← two_rpow_log2 hZ'_pos]; exact pow_le_rpow_two_of_le hL'_lo
              have hlo_29 : (2 : ℝ) ^ ((29 / 100 : ℝ) * log2 Z) ≤ Z' / Λ_all ^ ((1 : ℝ) / 3) := by
                rw [le_div_iff₀ (by positivity)]
                calc (2 : ℝ) ^ ((29 / 100 : ℝ) * log2 Z) * Λ_all ^ ((1 : ℝ) / 3)
                    ≤ (2 : ℝ) ^ ((29 / 100 : ℝ) * log2 Z) * (2 : ℝ) ^ ((1 / 2 : ℝ) * log2 Z) :=
                      mul_le_mul_of_nonneg_left hB_lt (by positivity)
                  _ = (2 : ℝ) ^ ((79 / 100 : ℝ) * log2 Z) := by
                      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
                  _ ≤ Z' := hZ'_ge
              have hhi_27 : (3 / 2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((27 / 100 : ℝ) * log2 Z) :=
                three_halves_pow_le_rpow_w273.trans (pow_le_rpow_two_of_le (by linarith))
              have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ((27 / 100 : ℝ) * log2 Z) :=
                (by norm_num : (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ)).le.trans (pow_le_rpow_two_of_le (by linarith))
              have h4_le : 4 * (2 : ℝ) ^ ((27 / 100 : ℝ) * log2 Z) ≤ (2 : ℝ) ^ ((29 / 100 : ℝ) * log2 Z) := by
                calc 4 * (2 : ℝ) ^ ((27 / 100 : ℝ) * log2 Z)
                    = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((27 / 100 : ℝ) * log2 Z) := by norm_num
                  _ = (2 : ℝ) ^ (2 + (27 / 100 : ℝ) * log2 Z) := (Real.rpow_add (by norm_num) _ _).symm
                  _ ≤ (2 : ℝ) ^ ((29 / 100 : ℝ) * log2 Z) := pow_le_rpow_two_of_le (by linarith)
              exact (by linarith : 3 * (3 / 2 : ℝ) ^ k + 1 ≤ 4 * (2 : ℝ) ^ ((27 / 100 : ℝ) * log2 Z)).trans
                (h4_le.trans (hlo_29.trans (hrev_lo a (by omega))))
            have hnum_lt := wordNum3_div_two_pow_lt_w273 (syrWord b n)
            have h32_le : (3 / 2 : ℝ) ^ b ≤ (3 / 2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hbk
            rw [hsyr_eq b hbk]
            have hnn_a : (0 : ℝ) ≤ (syrIter a n : ℝ) := Nat.cast_nonneg _
            nlinarith
          exact collatz_iter_drawup_of_syrIter_w273 hn_odd (by linarith) hodd_du u s hus (by omega)
        · -- Cross-epoch `u ≤ k + S < s`: use `M_sp Λ_all Z' ≤ Λ^(2/3) * Z'` (since `Z' ≥ Λ^(1/3)`!) + `collatz_iter_ge_syrIter_w273`!
          have hs_rem : s = (k + S) + (s - (k + S)) := by omega
          have hs_ub : (Collatz.iter s n : ℝ) ≤ M_sp Λ_all Z' := by
            rw [hs_rem, collatz_iter_add_w260, ← hpath_sum, ← syrIter_eq_iter k n hn_odd, hpath_sum]
            exact ht'_sp (s - (k + S)) (by omega)
          have hMsp_Z' : M_sp Λ_all Z' ≤ Λ_all ^ ((2 : ℝ) / 3) * Z' := by
            unfold M_sp; split_ifs with hZ's
            · -- Even when `Z' ≤ Λ^(2/3)`, `Z' ≥ Λ^(1/3)` holds because `79/100 * 2/3 = 79/150 > 1/3`!
              have hZ'_ge_B : Λ_all ^ ((1 : ℝ) / 3) ≤ Z' := by
                have hlogΛ : log2 (Λ_all ^ ((2 : ℝ) / 3)) < log2 Z := by
                  unfold log2; exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) hZ_small) (Real.log_pos (by norm_num))
                have hlogB : log2 (Λ_all ^ ((1 : ℝ) / 3)) ≤ log2 Z' := by
                  have h1 : log2 (Λ_all ^ ((1 : ℝ) / 3)) = (1 / 2 : ℝ) * log2 (Λ_all ^ ((2 : ℝ) / 3)) := by
                    unfold log2; rw [Real.log_rpow hΛpos, Real.log_rpow hΛpos]; ring
                  have hposΛ : 0 ≤ log2 (Λ_all ^ ((2 : ℝ) / 3)) := by
                    unfold log2; rw [Real.log_rpow hΛpos]
                    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (Real.log_pos (by norm_num)).le
                  linarith
                rw [← two_rpow_log2 (by positivity : 0 < Λ_all ^ ((1 : ℝ) / 3)), ← two_rpow_log2 hZ'_pos]
                exact pow_le_rpow_two_of_le hlogB
              calc Λ_all = Λ_all ^ ((2 : ℝ) / 3) * Λ_all ^ ((1 : ℝ) / 3) := hB3.symm
                _ ≤ Λ_all ^ ((2 : ℝ) / 3) * Z' := mul_le_mul_of_nonneg_left hZ'_ge_B (by positivity)
            · exact le_rfl
          obtain ⟨a, ha, ha_le⟩ := collatz_iter_ge_syrIter_w273 (k := k) hn_odd u (by omega)
          have hu_lb : Z' / Λ_all ^ ((1 : ℝ) / 3) ≤ (Collatz.iter u n : ℝ) :=
            (hrev_lo a ha).trans (by exact_mod_cast ha_le)
          calc (Collatz.iter s n : ℝ) ≤ Λ_all ^ ((2 : ℝ) / 3) * Z' := hs_ub.trans hMsp_Z'
            _ = (Λ_all ^ ((2 : ℝ) / 3) * Λ_all ^ ((1 : ℝ) / 3)) * (Z' / Λ_all ^ ((1 : ℝ) / 3)) := by
                field_simp [(by positivity : Λ_all ^ ((1 : ℝ) / 3) ≠ 0)]
            _ = Λ_all * (Z' / Λ_all ^ ((1 : ℝ) / 3)) := by rw [hB3]
            _ ≤ Λ_all * (Collatz.iter u n : ℝ) := mul_le_mul_of_nonneg_left hu_lb hΛpos.le

private lemma card_word_badAll_le_w273 {g₀ k S m₀ : ℕ} {Λ_all Z : ℝ}
    (hΛ : 64 ≤ Λ_all) (hZ_pos : 0 < Z) (hL_ge : (100000 : ℝ) ≤ log2 Z)
    (hk_le : (k : ℝ) ≤ (9 / 20 : ℝ) * log2 Z)
    (hL'_lo : (79 / 100 : ℝ) * log2 Z ≤ log2 (((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z))
    (hZS_le_Z : ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z ≤ Z)
    {w : Fin k → ℕ} (hw : w ∈ safeWordsAll Λ_all Z k S) (y : ZMod (3 ^ m₀)) :
    let Z' : ℝ := ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
    ((modelDomain Z m₀).filter
      (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n)).card ≤
      countBadAll g₀ Λ_all Z' (k + m₀) (pushRes k m₀ w y) + 2 := by
  intro Z'
  have hZ'0 : 0 ≤ Z' := by positivity
  have hwS : wordSum0 w = S := mem_sliceFinset_iff.mp (Finset.mem_filter.mp hw).1
  set A_set := (modelDomain Z m₀).filter
    (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n)
  set x : ZMod (3 ^ (k + m₀)) := pushRes k m₀ w y
  set B1 := (modelDomain Z' (k + m₀)).filter (fun m : ℕ => (m : ZMod (3 ^ (k + m₀))) = x ∧ B_all g₀ Λ_all Z' m)
  set B2 := (oddIco Z' \ modelDomain Z' (k + m₀)).filter (fun m : ℕ => (m : ZMod (3 ^ (k + m₀))) = x)
  set B3 := (Finset.Ico (Nat.ceil (2 * Z')) (Nat.ceil (2 * Z' + (3 : ℝ) ^ k))).filter
    (fun m : ℕ => m % 2 = 1 ∧ (m : ZMod (3 ^ (k + m₀))) = x)
  have hinj : Set.InjOn (syrIter k) (A_set : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, A_set, Finset.mem_filter] at hn₁ hn₂
    have ha1 := syrAffine_syrWord k n₁ hn₁.2.2.2.1
    have ha2 := syrAffine_syrWord k n₂ hn₂.2.2.2.1
    rw [hn₁.2.1, hwS] at ha1; rw [hn₂.2.1, hwS, ← heq] at ha2
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ k) (by omega)
  have hsub : A_set.image (syrIter k) ⊆ B1 ∪ (B2 ∪ B3) := by
    intro m hm; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    simp only [A_set, Finset.mem_filter] at hn
    obtain ⟨hn_dom, hnw, hny, hnbad⟩ := hn
    have ⟨hn_odd, hn_lo, hn_hi⟩ := mem_modelDomain_bounds hn_dom
    have hm_bad : B_all g₀ Λ_all Z' (syrIter k n) :=
      B_all_step_of_safe_w273 hΛ hZ_pos hL_ge hk_le hL'_lo hZS_le_Z hn_dom hw hnw hnbad
    have hm_res : (syrIter k n : ZMod (3 ^ (k + m₀))) = x := by
      rw [syrIter_zmod_eq_pushRes k m₀ n hn_odd, hnw, hny]
    have haff := syrAffine_syrWord k n hn_odd; rw [hnw, hwS] at haff
    have hm_real : (syrIter k n : ℝ) = ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (n : ℝ) + (wordNum3 w : ℝ) / (2 : ℝ) ^ S := by
      have h1 : (2 : ℝ) ^ S * (syrIter k n : ℝ) = (3 : ℝ) ^ k * (n : ℝ) + (wordNum3 w : ℝ) := by exact_mod_cast haff
      field_simp [(by positivity : (2 : ℝ) ^ S ≠ 0)]; linarith
    have hnum_lt : (wordNum3 w : ℝ) / (2 : ℝ) ^ S < (3 : ℝ) ^ k := by
      rw [div_lt_iff₀ (by positivity)]
      have hlt := wordNum3_lt_three_pow_mul_two_pow w; rw [hwS] at hlt; exact_mod_cast hlt
    have hm_ge : Nat.ceil Z' ≤ syrIter k n := Nat.ceil_le.mpr (by
      have h1 : Z' ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (n : ℝ) := mul_le_mul_of_nonneg_left hn_lo (by positivity)
      linarith [show (0 : ℝ) ≤ (wordNum3 w : ℝ) / (2 : ℝ) ^ S by positivity])
    have hm_lt_hi : syrIter k n < Nat.ceil (2 * Z' + (3 : ℝ) ^ k) := by
      have hlt_r : (syrIter k n : ℝ) < 2 * Z' + (3 : ℝ) ^ k := by
        have h1 : ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (n : ℝ) < 2 * Z' := by
          dsimp only [Z']; calc _ < ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (2 * Z) := mul_lt_mul_of_pos_left hn_hi (by positivity)
            _ = _ := by ring
        linarith
      exact_mod_cast lt_of_lt_of_le hlt_r (Nat.le_ceil _)
    simp only [Finset.mem_union]
    by_cases hm_in : syrIter k n < Nat.ceil (2 * Z')
    · have hm_ico : syrIter k n ∈ oddIco Z' := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_ge, hm_in⟩, hm_bad.1⟩
      by_cases hm_md : syrIter k n ∈ modelDomain Z' (k + m₀)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hm_md, hm_res, hm_bad⟩)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hm_ico, hm_md⟩, hm_res⟩))
    · push Not at hm_in
      exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_in, hm_lt_hi⟩, hm_bad.1, hm_res⟩))
  calc A_set.card = (A_set.image (syrIter k)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (B1 ∪ (B2 ∪ B3)).card := Finset.card_le_card hsub
    _ ≤ B1.card + (B2.card + B3.card) := (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ ≤ countBadAll g₀ Λ_all Z' (k + m₀) x + (1 + 1) :=
        Nat.add_le_add_left (Nat.add_le_add (card_oddIco_sdiff_modelDomain_residue_le_one Z' (k + m₀) x)
          (card_overhang_residue_le_one Z' hZ'0 k m₀ x)) _

private lemma one_epoch_single_S_all_le_w273
    {g₀ k m₀ m' S : ℕ} {Λ_all Z E_mix : ℝ}
    (hΛ : 64 ≤ Λ_all) (hZ_pos : 0 < Z) (hL_ge : (100000 : ℝ) ≤ log2 Z)
    (hk1 : 1 ≤ k) (hk_le : (k : ℝ) ≤ (9 / 20 : ℝ) * log2 Z) (hkS : k ≤ S) (hm'_le_k : m' ≤ k)
    (h3m0_div_Z : (3 : ℝ) ^ m₀ / Z ≤ (2 : ℝ) ^ (-(99 / 100 : ℝ) * log2 Z))
    (h2S3m0 : (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * log2 Z))
    (hL'_lo : (79 / 100 : ℝ) * log2 Z ≤ log2 (((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z))
    (hZS_le_Z : ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z ≤ Z)
    (h3km0 : (3 : ℝ) ^ (k + m₀) / (((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * log2 Z))
    {f : ZMod (3 ^ m₀) → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hfavg : ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1)
    (hMper_lo : Z / 4 ≤ ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ))
    (hMix : l1Norm (k + m₀) (P_unnorm k S m₀ (fun y => f y - 1)) +
        l1Norm k (fun x => hSliceUnnorm k S x - condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 hm'_le_k x)) ≤ E_mix) :
    let Z' : ℝ := ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
    (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S),
      if B_all g₀ Λ_all Z n then modelWeight Z m₀ f n else 0) ≤
    sliceProb k S * badProbAll g₀ Λ_all Z' m'
        (fun z => (sliceProb k S)⁻¹ * condExp3 hm'_le_k (hSliceUnnorm k S) z) +
      (∑ _w ∈ (sliceFinset k S) \ safeWordsAll Λ_all Z k S, ((2 : ℝ) ^ S)⁻¹) +
      (E_mix + 32 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * log2 Z)) := by
  intro Z'
  set L : ℝ := log2 Z
  have hZ_2L : (2 : ℝ) ^ L = Z := two_rpow_log2 hZ_pos
  have h2_005_gt : (1000 : ℝ) ≤ (2 : ℝ) ^ ((1 / 20 : ℝ) * L) := by
    calc (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
      _ = (2 : ℝ) ^ (10 : ℝ) := (Real.rpow_natCast 2 10).symm
      _ ≤ (2 : ℝ) ^ ((1 / 20 : ℝ) * L) := pow_le_rpow_two_of_le (by linarith only [hL_ge])
  have hZ_ge_1000 : (1000 : ℝ) ≤ Z := by
    calc (1000 : ℝ) ≤ (2 : ℝ) ^ ((1 / 20 : ℝ) * L) := h2_005_gt
      _ ≤ (2 : ℝ) ^ L := pow_le_rpow_two_of_le (by linarith only [hL_ge])
      _ = Z := hZ_2L
  have hodd_Z := oddIco_card_bounds (by linarith only [hZ_ge_1000] : (2 : ℝ) ≤ Z)
  have hZ'_pos : 0 < Z' := by dsimp only [Z']; positivity
  have hZ'_ge_1000 : (1000 : ℝ) ≤ Z' := by
    calc (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (log2 Z') := pow_le_rpow_two_of_le (by linarith only [hL_ge, hL'_lo])
      _ = Z' := two_rpow_log2 hZ'_pos
  have hodd_Z' := oddIco_card_bounds (by linarith only [hZ'_ge_1000] : (2 : ℝ) ≤ Z')
  have hε : (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) ≤ 1 / 1000 := by
    rw [show -(1 / 20 : ℝ) * L = -((1 / 20 : ℝ) * L) by ring, Real.rpow_neg (by norm_num),
        show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (by positivity) (by norm_num)]
    exact h2_005_gt
  have hε0 : 0 ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by positivity
  have h3km0_small : (3 : ℝ) ^ (k + m₀) ≤ Z' / 8 := by
    calc (3 : ℝ) ^ (k + m₀) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z' := (div_le_iff₀ hZ'_pos).mp h3km0
      _ ≤ (1 / 1000 : ℝ) * Z' := mul_le_mul_of_nonneg_right hε hZ'_pos.le
      _ ≤ Z' / 8 := by linarith only [hZ'_pos]
  set D_old : ℝ := ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)
  set D_new : ℝ := ((M_per Z' (k + m₀) * 3 ^ (k + m₀) : ℕ) : ℝ)
  set D_co : ℝ := ((M_per Z' m' * 3 ^ m' : ℕ) : ℝ)
  have hM'_lo : Z' / 4 ≤ D_new := by
    have hrem : (oddIco Z').card < M_per Z' (k + m₀) * 3 ^ (k + m₀) + 3 ^ (k + m₀) := by
      unfold M_per; have h := Nat.div_add_mod (oddIco Z').card (3 ^ (k + m₀))
      have hm := Nat.mod_lt (oddIco Z').card (by positivity : 0 < 3 ^ (k + m₀)); rw [mul_comm] at h; omega
    have hrem_r : ((oddIco Z').card : ℝ) ≤ D_new + (3 : ℝ) ^ (k + m₀) := by
      have : ((oddIco Z').card : ℝ) < D_new + (3 : ℝ) ^ (k + m₀) := by dsimp only [D_new]; exact_mod_cast hrem
      linarith only [this]
    linarith only [hodd_Z'.1, hrem_r, h3km0_small, hZ'_ge_1000]
  have hM'_pos : 1 ≤ M_per Z' (k + m₀) := by
    by_contra h0; have hM0 : M_per Z' (k + m₀) = 0 := by omega
    have hD0 : D_new = 0 := by dsimp only [D_new]; rw [hM0, zero_mul, Nat.cast_zero]
    linarith only [hM'_lo, hD0, hZ'_pos]
  have hM'_hi : D_new ≤ Z' / 2 + 2 := by
    have hle : D_new ≤ ((oddIco Z').card : ℝ) := by
      dsimp only [D_new]; unfold M_per; exact_mod_cast Nat.div_mul_le_self (oddIco Z').card (3 ^ (k + m₀))
    linarith only [hle, hodd_Z'.2]
  have hDold_pos : 0 < D_old := by linarith only [hMper_lo, hZ_pos]
  have hDnew_pos : 0 < D_new := by linarith only [hM'_lo, hZ'_pos]
  have hMper_pos : 1 ≤ M_per Z m₀ := by
    by_contra h0; have hM0 : M_per Z m₀ = 0 := by omega
    have hD0 : D_old = 0 := by dsimp only [D_old]; rw [hM0, zero_mul, Nat.cast_zero]
    linarith only [hMper_lo, hD0, hZ_pos]
  have hM_pos_r : (0 : ℝ) < (M_per Z m₀ : ℝ) := by exact_mod_cast (by omega : 0 < M_per Z m₀)
  have hratio_le : D_new / D_old ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
    have hrem_old : Z / 2 - 2 - (3 : ℝ) ^ m₀ ≤ D_old := by
      have hrem : (oddIco Z).card < M_per Z m₀ * 3 ^ m₀ + 3 ^ m₀ := by
        unfold M_per; have h := Nat.div_add_mod (oddIco Z).card (3 ^ m₀)
        have hm := Nat.mod_lt (oddIco Z).card (by positivity : 0 < 3 ^ m₀); rw [mul_comm] at h; omega
      have : ((oddIco Z).card : ℝ) ≤ D_old + (3 : ℝ) ^ m₀ := by
        have : ((oddIco Z).card : ℝ) < D_old + (3 : ℝ) ^ m₀ := by dsimp only [D_old]; exact_mod_cast hrem
        linarith only [this]
      linarith only [this, hodd_Z.1]
    have hDold_ge : (Z / 2) * (1 - 3 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) ≤ D_old := by
      have h3m : (3 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z :=
        ((div_le_iff₀ hZ_pos).mp h3m0_div_Z).trans
          (mul_le_mul_of_nonneg_right (pow_le_rpow_two_of_le (by linarith only [hL_ge])) hZ_pos.le)
      have h2z : (2 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z := by
        rw [← hZ_2L, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have : (4 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L + L) :=
          (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)).le.trans (pow_le_rpow_two_of_le (by linarith only [hL_ge]))
        linarith only [this]
      linarith only [hrem_old, h3m, h2z]
    have hDnew_le : D_new ≤ (Z' / 2) * (1 + (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
      have h2z' : (2 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z' := by
        have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z' := by
          rw [← two_rpow_log2 hZ'_pos, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          exact (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)).le.trans (pow_le_rpow_two_of_le (by linarith only [hL_ge, hL'_lo]))
        linarith only [h1]
      linarith only [hM'_hi, h2z']
    rw [div_le_iff₀ hDold_pos]
    have hZ'_eq : Z' / 2 = ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (Z / 2) := by dsimp only [Z']; ring
    calc D_new ≤ (Z' / 2) * (1 + (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := hDnew_le
      _ = ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * ((Z / 2) * (1 + (2 : ℝ) ^ (-(1 / 20 : ℝ) * L))) := by rw [hZ'_eq]; ring
      _ ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * ((1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) *
            ((Z / 2) * (1 - 3 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsc : 1 + (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) ≤
              (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) * (1 - 3 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by nlinarith only [hε, hε0]
          linarith only [mul_le_mul_of_nonneg_left hsc (by linarith only [hZ_pos] : 0 ≤ Z / 2)]
      _ ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * ((1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) * D_old) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDold_ge (by positivity)) (by positivity)
      _ = _ := by ring
  have hsum_f : ∑ y : ZMod (3 ^ m₀), f y = (3 : ℝ) ^ m₀ := by
    have := congrArg (fun t => (3 : ℝ) ^ m₀ * t) hfavg
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_one] at this
  have hfib : (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S),
        if B_all g₀ Λ_all Z n then modelWeight Z m₀ f n else 0) =
      ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
        (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n)).card : ℝ) *
          (f y / D_old) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := syrWord k) (t := sliceFinset k S)
      (fun n hn => mem_sliceFinset_iff.mpr (Finset.mem_filter.mp hn).2)]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => (n : ZMod (3 ^ m₀))) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter]
    have hflt : ((((modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S)).filter (fun n => syrWord k n = w)).filter
          (fun n : ℕ => (n : ZMod (3 ^ m₀)) = y)).filter (fun n => B_all g₀ Λ_all Z n) =
        (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n) := by
      ext n; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h3, h4, h5⟩,
        fun ⟨h1, h3, h4, h5⟩ => ⟨⟨⟨⟨h1, by rw [h3, mem_sliceFinset_iff.mp hw]⟩, h3⟩, h4⟩, h5⟩⟩
    rw [hflt]
    have hconst : ∑ n ∈ (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n),
          modelWeight Z m₀ f n =
        ∑ _n ∈ (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n),
          (f y / D_old) :=
      Finset.sum_congr rfl fun n hn => by unfold modelWeight; rw [(Finset.mem_filter.mp hn).2.2.1]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hsplit_safe :
      (∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
        (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n)).card : ℝ) *
          (f y / D_old)) =
      (∑ w ∈ safeWordsAll Λ_all Z k S, ∑ y : ZMod (3 ^ m₀),
        (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n)).card : ℝ) *
          (f y / D_old)) +
      (∑ w ∈ (sliceFinset k S) \ safeWordsAll Λ_all Z k S, ∑ y : ZMod (3 ^ m₀),
        (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n)).card : ℝ) *
          (f y / D_old)) := by
    have hsub_s : safeWordsAll Λ_all Z k S ⊆ sliceFinset k S := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hsub_s, add_comm]
  have hcard_le : ((sliceFinset k S).card : ℝ) ≤ (2 : ℝ) ^ S := by
    have h1 : sliceProb k S ≤ 1 := by have := sum_sliceProb_le_one k {S}; simpa using this
    unfold sliceProb at h1
    rwa [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)] at h1
  have hunsafe_le :
      (∑ w ∈ (sliceFinset k S) \ safeWordsAll Λ_all Z k S, ∑ y : ZMod (3 ^ m₀),
        (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n)).card : ℝ) *
          (f y / D_old)) ≤
      (∑ _w ∈ (sliceFinset k S) \ safeWordsAll Λ_all Z k S, ((2 : ℝ) ^ S)⁻¹) +
      4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
    have hw_bd : ∀ w ∈ (sliceFinset k S) \ safeWordsAll Λ_all Z k S,
        ∑ y : ZMod (3 ^ m₀),
          (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n)).card : ℝ) *
            (f y / D_old) ≤ ((2 : ℝ) ^ S)⁻¹ + (M_per Z m₀ : ℝ)⁻¹ := by
      intro w hw
      have hw_sl : w ∈ sliceFinset k S := (Finset.mem_sdiff.mp hw).1
      have hle_y : ∀ y : ZMod (3 ^ m₀),
          (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n)).card : ℝ) *
            (f y / D_old) ≤ ((M_per Z m₀ : ℝ) / (2 : ℝ) ^ S + 1) * (f y / D_old) := by
        intro y
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (hf0 y) hDold_pos.le)
        have hsub : (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n) ⊆
            (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y) :=
          fun n hn => by simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1, hn.2.2.1⟩
        have hc1 : ((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n)).card ≤
            M_per Z m₀ / 2 ^ S + 1 := (Finset.card_le_card hsub).trans (card_word_total_le_w273 Z hw_sl y)
        have hc2 : ((M_per Z m₀ / 2 ^ S : ℕ) : ℝ) ≤ (M_per Z m₀ : ℝ) / (2 : ℝ) ^ S := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self (M_per Z m₀) (2 ^ S)
        have hc1r : (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n)).card : ℝ) ≤
            ((M_per Z m₀ / 2 ^ S : ℕ) : ℝ) + 1 := by exact_mod_cast hc1
        linarith
      refine (Finset.sum_le_sum fun y _ => hle_y y).trans ?_
      rw [← Finset.mul_sum, ← Finset.sum_div, hsum_f]; dsimp only [D_old]; push_cast
      have hsimp : ((M_per Z m₀ : ℝ) / (2 : ℝ) ^ S + 1) * ((3 : ℝ) ^ m₀ / ((M_per Z m₀ : ℝ) * (3 : ℝ) ^ m₀)) =
          ((2 : ℝ) ^ S)⁻¹ + (M_per Z m₀ : ℝ)⁻¹ := by
        field_simp [hM_pos_r.ne', (by positivity : (3 : ℝ) ^ m₀ ≠ 0), (by positivity : (2 : ℝ) ^ S ≠ 0)]
      exact hsimp.le
    have hsum := Finset.sum_le_sum hw_bd
    rw [Finset.sum_add_distrib, Finset.sum_const (b := (M_per Z m₀ : ℝ)⁻¹), nsmul_eq_mul] at hsum
    have hcard_sub : (((sliceFinset k S) \ safeWordsAll Λ_all Z k S).card : ℝ) ≤ (2 : ℝ) ^ S :=
      (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset : _ ≤ ((sliceFinset k S).card : ℝ)).trans hcard_le
    have hMinv : (M_per Z m₀ : ℝ)⁻¹ ≤ 4 * (3 : ℝ) ^ m₀ / Z := by
      rw [inv_le_iff_one_le_mul₀ hM_pos_r, div_mul_eq_mul_div, le_div_iff₀ hZ_pos]
      have hMlo' : Z / 4 ≤ (M_per Z m₀ : ℝ) * (3 : ℝ) ^ m₀ := by
        have h1 : Z / 4 ≤ ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ) := hMper_lo
        push_cast at h1; exact h1
      linarith only [hMlo', show 4 * (3 : ℝ) ^ m₀ * (M_per Z m₀ : ℝ) = 4 * ((M_per Z m₀ : ℝ) * (3 : ℝ) ^ m₀) by ring]
    have herr : (((sliceFinset k S) \ safeWordsAll Λ_all Z k S).card : ℝ) * (M_per Z m₀ : ℝ)⁻¹ ≤
        4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
      calc _ ≤ (2 : ℝ) ^ S * (4 * (3 : ℝ) ^ m₀ / Z) := mul_le_mul hcard_sub hMinv (by positivity) (by positivity)
        _ = 4 * ((2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z) := by ring
        _ ≤ 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := mul_le_mul_of_nonneg_left h2S3m0 (by norm_num)
    linarith
  have hcrt_safe :
      (∑ w ∈ safeWordsAll Λ_all Z k S, ∑ y : ZMod (3 ^ m₀),
        (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n)).card : ℝ) *
          (f y / D_old)) ≤
      (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) *
        (∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new)) +
      8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
    have hle1 : (∑ w ∈ safeWordsAll Λ_all Z k S, ∑ y : ZMod (3 ^ m₀),
          (((modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y ∧ B_all g₀ Λ_all Z n)).card : ℝ) *
            (f y / D_old)) ≤
        ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
          ((countBadAll g₀ Λ_all Z' (k + m₀) (pushRes k m₀ w y) : ℝ) + 2) * (f y / D_old) := by
      refine (Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right ?_ (div_nonneg (hf0 y) hDold_pos.le)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun y _ => mul_nonneg (by positivity) (div_nonneg (hf0 y) hDold_pos.le))
      dsimp only [Z']
      exact_mod_cast card_word_badAll_le_w273 hΛ hZ_pos hL_ge hk_le hL'_lo hZS_le_Z hw y
    refine hle1.trans ?_
    have hsplit2 : ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
          ((countBadAll g₀ Λ_all Z' (k + m₀) (pushRes k m₀ w y) : ℝ) + 2) * (f y / D_old) =
        (∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
          (countBadAll g₀ Λ_all Z' (k + m₀) (pushRes k m₀ w y) : ℝ) * (f y / D_old)) +
        (∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀), 2 * (f y / D_old)) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hsplit2]; refine add_le_add ?_ ?_
    · have hrew : (∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
            (countBadAll g₀ Λ_all Z' (k + m₀) (pushRes k m₀ w y) : ℝ) * (f y / D_old)) =
          (D_new / D_old) * ((2 : ℝ) ^ S / (3 : ℝ) ^ k) *
            ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new) := by
        unfold P_unnorm
        have h1 : ∑ x : ZMod (3 ^ (k + m₀)),
              ((3 : ℝ) ^ k * ∑ w ∈ sliceFinset k S, ((2 : ℝ) ^ S)⁻¹ *
                ∑ y : ZMod (3 ^ m₀), if pushRes k m₀ w y = x then f y else 0) *
                ((countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new) =
            (3 : ℝ) ^ k * ((2 : ℝ) ^ S)⁻¹ *
              ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
                f y * ((countBadAll g₀ Λ_all Z' (k + m₀) (pushRes k m₀ w y) : ℝ) / D_new) := by
          have hin : ∀ x : ZMod (3 ^ (k + m₀)),
              ((3 : ℝ) ^ k * ∑ w ∈ sliceFinset k S, ((2 : ℝ) ^ S)⁻¹ *
                ∑ y : ZMod (3 ^ m₀), if pushRes k m₀ w y = x then f y else 0) *
                ((countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new) =
              (3 : ℝ) ^ k * ((2 : ℝ) ^ S)⁻¹ * ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
                if pushRes k m₀ w y = x then f y * ((countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new) else 0 := fun x => by
            rw [mul_assoc ((3 : ℝ) ^ k), Finset.sum_mul]
            have hw_in : ∀ w ∈ sliceFinset k S,
                (((2 : ℝ) ^ S)⁻¹ * ∑ y : ZMod (3 ^ m₀), if pushRes k m₀ w y = x then f y else 0) *
                  ((countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new) =
                ((2 : ℝ) ^ S)⁻¹ * ∑ y : ZMod (3 ^ m₀),
                  if pushRes k m₀ w y = x then f y * ((countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new) else 0 := fun w _ => by
              rw [mul_assoc, Finset.sum_mul]; congr 1
              exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
            rw [Finset.sum_congr rfl hw_in, ← Finset.mul_sum, ← mul_assoc]
          simp_rw [hin, ← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => by
            rw [Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _)]
        rw [h1]
        have hcancel : (D_new / D_old) * ((2 : ℝ) ^ S / (3 : ℝ) ^ k) * ((3 : ℝ) ^ k * ((2 : ℝ) ^ S)⁻¹) =
            D_new / D_old := by
          field_simp [(by positivity : (3 : ℝ) ^ k ≠ 0), (by positivity : (2 : ℝ) ^ S ≠ 0), hDold_pos.ne']
        rw [← mul_assoc, hcancel, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by field_simp [hDold_pos.ne', hDnew_pos.ne']
      rw [hrew]
      have hP_nn : 0 ≤ ∑ x : ZMod (3 ^ (k + m₀)),
          P_unnorm k S m₀ f x * ((countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new) :=
        Finset.sum_nonneg fun x _ => mul_nonneg (by
          unfold P_unnorm; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hf0 y; exact le_rfl]))) (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ hP_nn
      calc (D_new / D_old) * ((2 : ℝ) ^ S / (3 : ℝ) ^ k)
          ≤ ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) *
              ((2 : ℝ) ^ S / (3 : ℝ) ^ k) := mul_le_mul_of_nonneg_right hratio_le (by positivity)
        _ = 1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
            field_simp [(by positivity : (3 : ℝ) ^ k ≠ 0), (by positivity : (2 : ℝ) ^ S ≠ 0)]
    · have heq : ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀), 2 * (f y / D_old) =
          ((sliceFinset k S).card : ℝ) * (2 * (3 : ℝ) ^ m₀ / D_old) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_div, hsum_f, Finset.sum_const, nsmul_eq_mul]; ring
      rw [heq]
      calc ((sliceFinset k S).card : ℝ) * (2 * (3 : ℝ) ^ m₀ / D_old)
          ≤ (2 : ℝ) ^ S * (2 * (3 : ℝ) ^ m₀ / (Z / 4)) :=
            mul_le_mul hcard_le (div_le_div_of_nonneg_left (by positivity) (by linarith only [hZ_pos]) hMper_lo) (by positivity) (by positivity)
        _ = 8 * ((2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z) := by ring
        _ ≤ 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := mul_le_mul_of_nonneg_left h2S3m0 (by norm_num)
  let Q : ZMod (3 ^ (k + m₀)) → ℝ := fun x =>
    condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 (by omega : m' ≤ k + m₀) x)
  have hL1_PQ : l1Norm (k + m₀) (fun x => P_unnorm k S m₀ f x - Q x) ≤ E_mix := by
    have hPsub : ∀ x : ZMod (3 ^ (k + m₀)),
        P_unnorm k S m₀ f x - hSliceUnnorm k S (projHom 3 (by omega : k ≤ k + m₀) x) =
          P_unnorm k S m₀ (fun y => f y - 1) x := fun x => by
      have h1 := P_unnorm_add k S m₀ (fun y => f y - 1) (fun _ => 1) x
      have hf : (fun y => f y - 1 + 1) = f := funext fun y => by ring
      rw [hf, P_unnorm_one] at h1; linarith
    have hsplit_PQ : ∀ x : ZMod (3 ^ (k + m₀)),
        P_unnorm k S m₀ f x - Q x =
          P_unnorm k S m₀ (fun y => f y - 1) x +
          (hSliceUnnorm k S (projHom 3 (by omega : k ≤ k + m₀) x) -
            condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 hm'_le_k (projHom 3 (by omega : k ≤ k + m₀) x))) := fun x => by
      have hP1 := hPsub x; dsimp only [Q]; rw [projHom_comp_w, ← hP1]; ring
    rw [show (fun x => P_unnorm k S m₀ f x - Q x) = _ from funext hsplit_PQ]
    refine (l1Norm_add_le (k + m₀) _ _).trans ?_
    rw [l1Norm_pullback (by omega : k ≤ k + m₀)
      (fun z => hSliceUnnorm k S z - condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 hm'_le_k z))]
    exact hMix
  have hPQ_diff :
      (∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new)) -
      (∑ x : ZMod (3 ^ (k + m₀)), Q x * ((countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new)) ≤ E_mix := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ x : ZMod (3 ^ (k + m₀)), |P_unnorm k S m₀ f x - Q x| * (((3 : ℝ) ^ (k + m₀))⁻¹) := by
          refine Finset.sum_le_sum fun x _ => ?_; rw [← sub_mul]
          have hcb : (countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new ≤ ((3 : ℝ) ^ (k + m₀))⁻¹ := by
            rw [div_le_iff₀ hDnew_pos]
            have h1 : (countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) ≤ (M_per Z' (k + m₀) : ℝ) := by
              exact_mod_cast countBadAll_le_M_per_w273 g₀ Λ_all Z' (k + m₀) x
            dsimp only [D_new]; push_cast; rwa [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
          exact (le_abs_self _).trans (by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new)]
            exact mul_le_mul_of_nonneg_left hcb (abs_nonneg _))
      _ = l1Norm (k + m₀) (fun x => P_unnorm k S m₀ f x - Q x) := by unfold l1Norm; rw [← Finset.sum_mul, mul_comm]
      _ ≤ E_mix := hL1_PQ
  set g_S : ZMod (3 ^ m') → ℝ := fun z => (sliceProb k S)⁻¹ * condExp3 hm'_le_k (hSliceUnnorm k S) z
  have hsp_pos : 0 < sliceProb k S := sliceProb_pos_of_le hk1 hkS
  have hg_nonneg : ∀ z, 0 ≤ g_S z := fun z =>
    mul_nonneg (inv_nonneg.mpr hsp_pos.le) (condExp3_nonneg hm'_le_k (hSliceUnnorm_nonneg k S) z)
  have hg_avg : ((3 : ℝ) ^ m')⁻¹ * ∑ z : ZMod (3 ^ m'), g_S z = 1 := by
    dsimp only [g_S]
    rw [← Finset.mul_sum, mul_left_comm, avg_condExp3 hm'_le_k (hSliceUnnorm k S), avg_hSliceUnnorm]
    exact inv_mul_cancel₀ hsp_pos.ne'
  have hQ_eq : ∑ x : ZMod (3 ^ (k + m₀)), Q x * ((countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new) =
      sliceProb k S * (D_co / D_new) *
        ∑ n ∈ modelDomain Z' (k + m₀), if B_all g₀ Λ_all Z' n then modelWeight Z' m' g_S n else 0 := by
    have hQ_g : ∀ x : ZMod (3 ^ (k + m₀)),
        Q x = sliceProb k S * g_S (projHom 3 (by omega : m' ≤ k + m₀) x) := fun x => by
      dsimp only [Q, g_S]; rw [← mul_assoc, mul_inv_cancel₀ hsp_pos.ne', one_mul]
    have hfib' : (∑ n ∈ modelDomain Z' (k + m₀), if B_all g₀ Λ_all Z' n then modelWeight Z' m' g_S n else 0) =
        ∑ x : ZMod (3 ^ (k + m₀)),
          (countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) * (g_S (projHom 3 (by omega : m' ≤ k + m₀) x) / D_co) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => (n : ZMod (3 ^ (k + m₀))))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter]
      have hflt : ((modelDomain Z' (k + m₀)).filter (fun n : ℕ => (n : ZMod (3 ^ (k + m₀))) = x)).filter
            (fun n => B_all g₀ Λ_all Z' n) =
          (modelDomain Z' (k + m₀)).filter (fun n : ℕ => (n : ZMod (3 ^ (k + m₀))) = x ∧ B_all g₀ Λ_all Z' n) := by
        ext n; simp only [Finset.mem_filter]; tauto
      rw [hflt]
      have hconst : ∑ n ∈ (modelDomain Z' (k + m₀)).filter (fun n : ℕ => (n : ZMod (3 ^ (k + m₀))) = x ∧ B_all g₀ Λ_all Z' n),
            modelWeight Z' m' g_S n =
          ∑ _n ∈ (modelDomain Z' (k + m₀)).filter (fun n : ℕ => (n : ZMod (3 ^ (k + m₀))) = x ∧ B_all g₀ Λ_all Z' n),
            (g_S (projHom 3 (by omega : m' ≤ k + m₀) x) / D_co) :=
        Finset.sum_congr rfl fun n hn => by
          unfold modelWeight; rw [← (Finset.mem_filter.mp hn).2.1]; unfold projHom; rw [map_natCast]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [hfib', Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    have hDco_pos : 0 < D_co := by
      have hcard := Finset.card_le_card (modelDomain_subset_of_le (Z := Z') (by omega : m' ≤ k + m₀))
      rw [modelDomain_card, modelDomain_card] at hcard
      exact lt_of_lt_of_le hDnew_pos (by dsimp only [D_new, D_co]; exact_mod_cast hcard)
    rw [hQ_g x]; field_simp [hDnew_pos.ne', hDco_pos.ne']
  have hQ_le_bad :
      ∑ x : ZMod (3 ^ (k + m₀)), Q x * ((countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new) ≤
      sliceProb k S * badProbAll g₀ Λ_all Z' m' g_S + 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
    rw [hQ_eq]
    have hsub_dom : modelDomain Z' (k + m₀) ⊆ modelDomain Z' m' := modelDomain_subset_of_le (by omega)
    have hsum_mono : (∑ n ∈ modelDomain Z' (k + m₀), if B_all g₀ Λ_all Z' n then modelWeight Z' m' g_S n else 0) ≤
        badProbAll g₀ Λ_all Z' m' g_S := by
      unfold badProbAll
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_dom fun n _ _ => ?_
      split_ifs
      · unfold modelWeight; exact div_nonneg (hg_nonneg _) (Nat.cast_nonneg _)
      · exact le_rfl
    have hMco_pos : 1 ≤ M_per Z' m' := by
      have hcard := Finset.card_le_card hsub_dom; rw [modelDomain_card, modelDomain_card] at hcard
      by_contra h0; have : M_per Z' m' = 0 := by omega
      rw [this, zero_mul] at hcard
      have : 0 < M_per Z' (k + m₀) * 3 ^ (k + m₀) := Nat.mul_pos (by omega) (by positivity)
      omega
    have hbad_le1 : badProbAll g₀ Λ_all Z' m' g_S ≤ 1 := badProbAll_le_one_w273 hMco_pos hg_nonneg hg_avg
    have hsp_le1 : sliceProb k S ≤ 1 := by have := sum_sliceProb_le_one k {S}; simpa using this
    have hDco_diff : D_co - D_new ≤ (3 : ℝ) ^ (k + m₀) := by
      have hrem : (oddIco Z').card < M_per Z' (k + m₀) * 3 ^ (k + m₀) + 3 ^ (k + m₀) := by
        unfold M_per; have h := Nat.div_add_mod (oddIco Z').card (3 ^ (k + m₀))
        have hm := Nat.mod_lt (oddIco Z').card (by positivity : 0 < 3 ^ (k + m₀)); rw [mul_comm] at h; omega
      have h1 : D_co ≤ ((oddIco Z').card : ℝ) := by
        dsimp only [D_co]; unfold M_per; exact_mod_cast Nat.div_mul_le_self (oddIco Z').card (3 ^ m')
      have h2 : ((oddIco Z').card : ℝ) ≤ D_new + (3 : ℝ) ^ (k + m₀) := by
        have : ((oddIco Z').card : ℝ) < D_new + (3 : ℝ) ^ (k + m₀) := by dsimp only [D_new]; exact_mod_cast hrem
        linarith only [this]
      linarith only [h1, h2]
    have hratio_co : D_co / D_new ≤ 1 + 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
      rw [div_le_iff₀ hDnew_pos]
      have h1 : (3 : ℝ) ^ (k + m₀) ≤ 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * D_new := by
        calc (3 : ℝ) ^ (k + m₀) ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * Z' := (div_le_iff₀ hZ'_pos).mp h3km0
          _ = 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * (Z' / 4) := by ring
          _ ≤ 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) * D_new := mul_le_mul_of_nonneg_left hM'_lo (by positivity)
      linarith only [hDco_diff, h1]
    calc _ ≤ sliceProb k S * (D_co / D_new) * badProbAll g₀ Λ_all Z' m' g_S :=
            mul_le_mul_of_nonneg_left hsum_mono (by positivity)
      _ ≤ sliceProb k S * (1 + 4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) * badProbAll g₀ Λ_all Z' m' g_S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_co hsp_pos.le) (badProbAll_nonneg_w273 hg_nonneg)
      _ = sliceProb k S * badProbAll g₀ Λ_all Z' m' g_S +
            (sliceProb k S * badProbAll g₀ Λ_all Z' m' g_S) * (4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by ring
      _ ≤ sliceProb k S * badProbAll g₀ Λ_all Z' m' g_S + 1 * (4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
          exact (mul_le_mul hsp_le1 hbad_le1 (badProbAll_nonneg_w273 hg_nonneg) zero_le_one).trans (by norm_num)
      _ = _ := by ring
  have hP_sum_le : ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new) ≤ 1 := by
    have hP_sum_eq : ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x = (3 : ℝ) ^ (k + m₀) * sliceProb k S := by
      unfold P_unnorm sliceProb
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hin : ∀ w ∈ sliceFinset k S,
          ∑ x : ZMod (3 ^ (k + m₀)), ((2 : ℝ) ^ S)⁻¹ * ∑ y : ZMod (3 ^ m₀),
            (if pushRes k m₀ w y = x then f y else 0) = ((2 : ℝ) ^ S)⁻¹ * (3 : ℝ) ^ m₀ := fun w _ => by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hcol : ∀ y : ZMod (3 ^ m₀),
            (∑ x : ZMod (3 ^ (k + m₀)), if pushRes k m₀ w y = x then f y else 0) = f y := fun y => by
          rw [Finset.sum_ite_eq Finset.univ, ite_eq_left (Finset.mem_univ _)]
        simp_rw [hcol, hsum_f]
      rw [Finset.sum_congr rfl hin, ← Finset.sum_mul, pow_add]; ring
    have hsp_le1 : sliceProb k S ≤ 1 := by have := sum_sliceProb_le_one k {S}; simpa using this
    calc _ ≤ ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((3 : ℝ) ^ (k + m₀))⁻¹ := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (by
            unfold P_unnorm; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hf0 y; exact le_rfl])))
          rw [div_le_iff₀ hDnew_pos]
          have h1 : (countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) ≤ (M_per Z' (k + m₀) : ℝ) := by
            exact_mod_cast countBadAll_le_M_per_w273 g₀ Λ_all Z' (k + m₀) x
          dsimp only [D_new]; push_cast; rwa [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
      _ = sliceProb k S := by
          rw [← Finset.sum_mul, hP_sum_eq, mul_comm ((3 : ℝ) ^ (k + m₀)), mul_assoc,
              mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ 1 := hsp_le1
  have hP_nn : 0 ≤ ∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (by
      unfold P_unnorm; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hf0 y; exact le_rfl])))
      (by positivity)
  have h8 : (1 + 8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) *
        (∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new)) ≤
      (∑ x : ZMod (3 ^ (k + m₀)), P_unnorm k S m₀ f x * ((countBadAll g₀ Λ_all Z' (k + m₀) x : ℝ) / D_new)) +
      8 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by nlinarith only [hP_sum_le, hP_nn, hε0]
  linarith only [hfib, hsplit_safe, hunsafe_le, hcrt_safe, h8, hPQ_diff, hQ_le_bad, hε0]

private lemma badProbAll_notG_le_w273 {g₀ k m₀ : ℕ} {Λ_all Z : ℝ}
    (hZ_pos : 0 < Z) (hMper_pos : 1 ≤ M_per Z m₀)
    (hMper_lo : Z / 4 ≤ ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ))
    {f : ZMod (3 ^ m₀) → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hfavg : ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1) :
    let G_k : Finset ℕ := tightWindow k (1 / 20)
    (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∉ G_k),
      if B_all g₀ Λ_all Z n then modelWeight Z m₀ f n else 0) ≤
    2 * Real.exp (-((1 / 20 : ℝ) ^ 2 / 8) * (k : ℝ)) + ∑ S ∈ G_k, (4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z) := by
  intro G_k
  have hdrop : (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∉ G_k),
        if B_all g₀ Λ_all Z n then modelWeight Z m₀ f n else 0) ≤
      ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∉ G_k), modelWeight Z m₀ f n :=
    Finset.sum_le_sum fun n _ => by
      split_ifs
      · exact le_rfl
      · unfold modelWeight; exact div_nonneg (hf0 _) (Nat.cast_nonneg _)
  have hcomp : ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∉ G_k), modelWeight Z m₀ f n =
      1 - ∑ S ∈ G_k, ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S), modelWeight Z m₀ f n := by
    have htot := sum_modelWeight_eq_one hMper_pos hfavg
    have hsp := Finset.sum_filter_add_sum_filter_not (modelDomain Z m₀)
      (fun n => wordSum0 (syrWord k n) ∈ G_k) (modelWeight Z m₀ f)
    have hfib : ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∈ G_k), modelWeight Z m₀ f n =
        ∑ S ∈ G_k, ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S), modelWeight Z m₀ f n := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => wordSum0 (syrWord k n))
        (fun n hn => (Finset.mem_filter.mp hn).2)]
      refine Finset.sum_congr rfl fun S hS => ?_
      congr 1; ext n; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3 ▸ hS⟩, h3⟩⟩
    linarith
  have hS_ge : ∀ S ∈ G_k,
      sliceProb k S - 4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z ≤
      ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S), modelWeight Z m₀ f n := by
    intro S _
    have hfib_w : ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S), modelWeight Z m₀ f n =
        ∑ w ∈ sliceFinset k S, ∑ y : ZMod (3 ^ m₀),
          (((modelDomain Z m₀).filter (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y)).card : ℝ) *
            (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := syrWord k) (t := sliceFinset k S)
        (fun n hn => mem_sliceFinset_iff.mpr (Finset.mem_filter.mp hn).2)]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ℕ => (n : ZMod (3 ^ m₀))) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hflt : (((modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S)).filter (fun n => syrWord k n = w)).filter
            (fun n : ℕ => (n : ZMod (3 ^ m₀)) = y) =
          (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y) := by
        ext n; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ => ⟨h1, h3, h4⟩,
          fun ⟨h1, h3, h4⟩ => ⟨⟨⟨h1, by rw [h3, mem_sliceFinset_iff.mp hw]⟩, h3⟩, h4⟩⟩
      rw [hflt]
      have hconst : ∑ n ∈ (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y),
            modelWeight Z m₀ f n =
          ∑ _n ∈ (modelDomain Z m₀).filter (fun n : ℕ => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y),
            (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) :=
        Finset.sum_congr rfl fun n hn => by unfold modelWeight; rw [(Finset.mem_filter.mp hn).2.2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hfib_w]
    have hsum_f : ∑ y : ZMod (3 ^ m₀), f y = (3 : ℝ) ^ m₀ := by
      have := congrArg (fun t => (3 : ℝ) ^ m₀ * t) hfavg
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_one] at this
    have hM_pos_r : (0 : ℝ) < (M_per Z m₀ : ℝ) := by exact_mod_cast (by omega : 0 < M_per Z m₀)
    have hlow_w : ∀ w ∈ sliceFinset k S,
        ((2 : ℝ) ^ S)⁻¹ - (M_per Z m₀ : ℝ)⁻¹ ≤
        ∑ y : ZMod (3 ^ m₀),
          (((modelDomain Z m₀).filter (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y)).card : ℝ) *
            (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) := by
      intro w hw
      have hdiv_ge : (M_per Z m₀ : ℝ) / (2 : ℝ) ^ S - 1 ≤ ((M_per Z m₀ / 2 ^ S : ℕ) : ℝ) := by
        have h1 : M_per Z m₀ < (M_per Z m₀ / 2 ^ S + 1) * 2 ^ S := by
          have hda := Nat.div_add_mod (M_per Z m₀) (2 ^ S)
          have hml := Nat.mod_lt (M_per Z m₀) (by positivity : 0 < 2 ^ S)
          rw [add_mul, one_mul, mul_comm (M_per Z m₀ / 2 ^ S)]; omega
        have h2 : (M_per Z m₀ : ℝ) ≤ (((M_per Z m₀ / 2 ^ S : ℕ) : ℝ) + 1) * (2 : ℝ) ^ S := by
          have : (M_per Z m₀ : ℝ) < (((M_per Z m₀ / 2 ^ S : ℕ) : ℝ) + 1) * (2 : ℝ) ^ S := by exact_mod_cast h1
          linarith
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
      have hle_sum : ∑ y : ZMod (3 ^ m₀),
            ((M_per Z m₀ : ℝ) / (2 : ℝ) ^ S - 1) * (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) ≤
          ∑ y : ZMod (3 ^ m₀),
            (((modelDomain Z m₀).filter (fun n => syrWord k n = w ∧ (n : ZMod (3 ^ m₀)) = y)).card : ℝ) *
              (f y / ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
          (hdiv_ge.trans (by exact_mod_cast card_word_total_ge Z hw y)) (div_nonneg (hf0 y) (Nat.cast_nonneg _))
      refine le_trans ?_ hle_sum
      rw [← Finset.mul_sum, ← Finset.sum_div, hsum_f]; push_cast
      have hsimp : ((M_per Z m₀ : ℝ) / (2 : ℝ) ^ S - 1) * ((3 : ℝ) ^ m₀ / ((M_per Z m₀ : ℝ) * (3 : ℝ) ^ m₀)) =
          ((2 : ℝ) ^ S)⁻¹ - (M_per Z m₀ : ℝ)⁻¹ := by
        field_simp [hM_pos_r.ne', (by positivity : (3 : ℝ) ^ m₀ ≠ 0), (by positivity : (2 : ℝ) ^ S ≠ 0)]
      exact hsimp.symm.le
    have hsum_w := Finset.sum_le_sum hlow_w
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul] at hsum_w
    have hcard_le : ((sliceFinset k S).card : ℝ) ≤ (2 : ℝ) ^ S := by
      have h1 : sliceProb k S ≤ 1 := by have := sum_sliceProb_le_one k {S}; simpa using this
      unfold sliceProb at h1
      rwa [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)] at h1
    have hMinv : (M_per Z m₀ : ℝ)⁻¹ ≤ 4 * (3 : ℝ) ^ m₀ / Z := by
      rw [inv_le_iff_one_le_mul₀ hM_pos_r, div_mul_eq_mul_div, le_div_iff₀ hZ_pos]
      have hMlo' : Z / 4 ≤ (M_per Z m₀ : ℝ) * (3 : ℝ) ^ m₀ := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hMper_lo
      linarith only [hMlo', show 4 * (3 : ℝ) ^ m₀ * (M_per Z m₀ : ℝ) = 4 * ((M_per Z m₀ : ℝ) * (3 : ℝ) ^ m₀) by ring]
    have herr : ((sliceFinset k S).card : ℝ) * (M_per Z m₀ : ℝ)⁻¹ ≤ 4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z := by
      calc _ ≤ (2 : ℝ) ^ S * (4 * (3 : ℝ) ^ m₀ / Z) := mul_le_mul hcard_le hMinv (by positivity) (by positivity)
        _ = 4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z := by ring
    have hsp_eq : sliceProb k S = ((sliceFinset k S).card : ℝ) * ((2 : ℝ) ^ S)⁻¹ := by
      unfold sliceProb; rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [hsum_w, herr, hsp_eq]
  have hsum_G := Finset.sum_le_sum hS_ge
  rw [Finset.sum_sub_distrib] at hsum_G
  have hch := tight_window_geom_chernoff_w273 k (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num)
  linarith

/-- Helper isolating the 3-term Doob tail sum over `S ∈ G_k` for `safeWordsAll`. -/
private lemma doob_allpass_tail_sum_w273 {k : ℕ} {G_k : Finset ℕ} {Λ_all Z L : ℝ}
    (hΛ : 64 ≤ Λ_all) (hZ_pos : 0 < Z) (hk_le : (k : ℝ) ≤ (9 / 20 : ℝ) * L)
    (hsub_G : G_k ⊆ Finset.Icc k (3 * k)) :
    ∑ S ∈ G_k, ∑ _w ∈ (sliceFinset k S) \ safeWordsAll Λ_all Z k S, ((2 : ℝ) ^ S)⁻¹ ≤
      if Z ≤ Λ_all ^ ((2 : ℝ) / 3) then 8 * Z / Λ_all
      else 3 / Λ_all ^ ((1 : ℝ) / 3) + (18 / 5 : ℝ) * L / Λ_all := by
  have hΛpos : 0 < Λ_all := by linarith
  by_cases hZs : Z ≤ Λ_all ^ ((2 : ℝ) / 3)
  · rw [ite_eq_left hZs]
    have hMsp : M_sp Λ_all Z = Λ_all := ite_eq_left hZs
    have hsub_w : ∀ S ∈ G_k, (sliceFinset k S) \ safeWordsAll Λ_all Z k S ⊆
        (sliceFinset k S).filter (fun w => ∃ j ≤ k, Λ_all / (8 * Z) < chronMult w j) := by
      intro S _ w hw
      have ⟨hwS, hnot⟩ := Finset.mem_sdiff.mp hw
      refine Finset.mem_filter.mpr ⟨hwS, ?_⟩
      by_contra hnone; push Not at hnone
      apply hnot; unfold safeWordsAll; rw [hMsp]
      exact Finset.mem_filter.mpr ⟨hwS, hnone, fun hgt => absurd hgt (not_lt.mpr hZs)⟩
    calc _ ≤ ∑ S ∈ Finset.Icc k (3 * k),
            ∑ _w ∈ (sliceFinset k S).filter (fun w => ∃ j ≤ k, Λ_all / (8 * Z) < chronMult w j), ((2 : ℝ) ^ S)⁻¹ :=
          (Finset.sum_le_sum fun S hS => Finset.sum_le_sum_of_subset_of_nonneg (hsub_w S hS) fun _ _ _ => by positivity).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_G fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      _ ≤ 1 / (Λ_all / (8 * Z)) := finite_doob_syracuse_slices_w273 k (Λ_all / (8 * Z)) (by positivity)
      _ = 8 * Z / Λ_all := by field_simp [hZ_pos.ne', hΛpos.ne']
  · rw [ite_eq_right hZs]
    push Not at hZs
    have hMsp : M_sp Λ_all Z / (8 * Z) = Λ_all ^ ((2 : ℝ) / 3) / 8 := by
      unfold M_sp; rw [ite_eq_right (not_le.mpr hZs)]; field_simp [hZ_pos.ne']
    have hsub_w : ∀ S ∈ G_k, (sliceFinset k S) \ safeWordsAll Λ_all Z k S ⊆
        ((sliceFinset k S).filter (fun w => ∃ j ≤ k, Λ_all ^ ((2 : ℝ) / 3) / 8 < chronMult w j)) ∪
        (((sliceFinset k S).filter (fun w => ∃ a ≤ k, Λ_all ^ ((1 : ℝ) / 3) < chronMult w k / chronMult w a)) ∪
         ((sliceFinset k S).filter (fun w => ∃ a b, a ≤ b ∧ b ≤ k ∧ Λ_all / 8 < chronMult w b / chronMult w a))) := by
      intro S _ w hw
      have ⟨hwS, hnot⟩ := Finset.mem_sdiff.mp hw
      by_contra hmem
      simp only [Finset.mem_union, Finset.mem_filter, not_or] at hmem
      apply hnot; unfold safeWordsAll; rw [hMsp]
      refine Finset.mem_filter.mpr ⟨hwS, ?_, fun _ => ⟨?_, ?_⟩⟩
      · intro j hj; by_contra hgt; exact hmem.1 ⟨hwS, j, hj, not_le.mp hgt⟩
      · intro a ha; by_contra hgt; exact hmem.2.1 ⟨hwS, a, ha, not_le.mp hgt⟩
      · intro a b hab hbk; by_contra hgt; exact hmem.2.2 ⟨hwS, a, b, hab, hbk, not_le.mp hgt⟩
    have h3sum : ∀ S ∈ G_k,
        ∑ _w ∈ (sliceFinset k S) \ safeWordsAll Λ_all Z k S, ((2 : ℝ) ^ S)⁻¹ ≤
        (∑ _w ∈ (sliceFinset k S).filter (fun w => ∃ j ≤ k, Λ_all ^ ((2 : ℝ) / 3) / 8 < chronMult w j), ((2 : ℝ) ^ S)⁻¹) +
        (∑ _w ∈ (sliceFinset k S).filter (fun w => ∃ a ≤ k, Λ_all ^ ((1 : ℝ) / 3) < chronMult w k / chronMult w a), ((2 : ℝ) ^ S)⁻¹) +
        (∑ _w ∈ (sliceFinset k S).filter (fun w => ∃ a b, a ≤ b ∧ b ≤ k ∧ Λ_all / 8 < chronMult w b / chronMult w a), ((2 : ℝ) ^ S)⁻¹) := by
      intro S hS
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (hsub_w S hS) (f := fun _ => ((2 : ℝ) ^ S)⁻¹) fun _ _ _ => by positivity
      have hu1 := sum_union_le_w273 (f := fun _ : Fin k → ℕ => ((2 : ℝ) ^ S)⁻¹) (fun _ => by positivity)
        (s₁ := (sliceFinset k S).filter (fun w => ∃ j ≤ k, Λ_all ^ ((2 : ℝ) / 3) / 8 < chronMult w j))
        (s₂ := ((sliceFinset k S).filter (fun w => ∃ a ≤ k, Λ_all ^ ((1 : ℝ) / 3) < chronMult w k / chronMult w a)) ∪
               ((sliceFinset k S).filter (fun w => ∃ a b, a ≤ b ∧ b ≤ k ∧ Λ_all / 8 < chronMult w b / chronMult w a)))
      have hu2 := sum_union_le_w273 (f := fun _ : Fin k → ℕ => ((2 : ℝ) ^ S)⁻¹) (fun _ => by positivity)
        (s₁ := (sliceFinset k S).filter (fun w => ∃ a ≤ k, Λ_all ^ ((1 : ℝ) / 3) < chronMult w k / chronMult w a))
        (s₂ := (sliceFinset k S).filter (fun w => ∃ a b, a ≤ b ∧ b ≤ k ∧ Λ_all / 8 < chronMult w b / chronMult w a))
      linarith only [hle, hu1, hu2]
    have htot3 := Finset.sum_le_sum h3sum
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at htot3
    have hd1 : ∑ S ∈ G_k, ∑ _w ∈ (sliceFinset k S).filter (fun w => ∃ j ≤ k, Λ_all ^ ((2 : ℝ) / 3) / 8 < chronMult w j), ((2 : ℝ) ^ S)⁻¹ ≤
        8 / Λ_all ^ ((2 : ℝ) / 3) := by
      calc _ ≤ ∑ S ∈ Finset.Icc k (3 * k), _ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_G fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
        _ ≤ 1 / (Λ_all ^ ((2 : ℝ) / 3) / 8) := finite_doob_syracuse_slices_w273 k _ (by positivity)
        _ = 8 / Λ_all ^ ((2 : ℝ) / 3) := by ring
    have hd2 : ∑ S ∈ G_k, ∑ _w ∈ (sliceFinset k S).filter (fun w => ∃ a ≤ k, Λ_all ^ ((1 : ℝ) / 3) < chronMult w k / chronMult w a), ((2 : ℝ) ^ S)⁻¹ ≤
        1 / Λ_all ^ ((1 : ℝ) / 3) := by
      calc _ ≤ ∑ S ∈ Finset.Icc k (3 * k), _ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_G fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
        _ ≤ 1 / Λ_all ^ ((1 : ℝ) / 3) := finite_doob_syracuse_reversed_slices_w273 k _ (by positivity)
    have hd3 : ∑ S ∈ G_k, ∑ _w ∈ (sliceFinset k S).filter (fun w => ∃ a b, a ≤ b ∧ b ≤ k ∧ Λ_all / 8 < chronMult w b / chronMult w a), ((2 : ℝ) ^ S)⁻¹ ≤
        (18 / 5 : ℝ) * L / Λ_all := by
      calc _ ≤ ∑ S ∈ Finset.Icc k (3 * k), _ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_G fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
        _ ≤ (k : ℝ) / (Λ_all / 8) := finite_doob_syracuse_allpairs_slices_w273 k (Λ_all / 8) (by linarith)
        _ = 8 * (k : ℝ) / Λ_all := by ring
        _ ≤ (18 / 5 : ℝ) * L / Λ_all := div_le_div_of_nonneg_right (by linarith) hΛpos.le
    have h8_le_2 : 8 / Λ_all ^ ((2 : ℝ) / 3) ≤ 2 / Λ_all ^ ((1 : ℝ) / 3) := by
      have hB4 : (4 : ℝ) ≤ Λ_all ^ ((1 : ℝ) / 3) := rpow_one_third_ge_four_w273 hΛ
      have hB2 : Λ_all ^ ((2 : ℝ) / 3) = Λ_all ^ ((1 : ℝ) / 3) * Λ_all ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hΛpos]; norm_num
      rw [hB2, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show 0 < Λ_all ^ ((1 : ℝ) / 3) by positivity]
    have hsum21 : 2 / Λ_all ^ ((1 : ℝ) / 3) + 1 / Λ_all ^ ((1 : ℝ) / 3) = 3 / Λ_all ^ ((1 : ℝ) / 3) := by ring
    linarith only [htot3, hd1, hd2, hd3, h8_le_2, hsum21]

/-- 1-epoch all-pass contraction with exact Doob costs: `8 Z / Λ` if `Z ≤ Λ^(2/3)`,
and `3 / Λ^(1/3) + (18 / 5) * log2 Z / Λ` if `Z > Λ^(2/3)`. -/
private lemma badProbAll_one_epoch_contraction_w273 :
    ∃ C_step c_step : ℝ, 0 < C_step ∧ 0 < c_step ∧
      ∀ (g₀ : ℕ) (Λ_all Z : ℝ), 64 ≤ Λ_all →
        0 < Z → (100000 : ℝ) ≤ log2 Z →
        ∀ (m₀ : ℕ), m₀ ^ 2 ≤ Nat.floor (log2 Z) →
        ∀ (f : ZMod (3 ^ m₀) → ℝ), (∀ y, 0 ≤ f y) →
          ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1 →
          let k : ℕ := Nat.floor ((9 / 20 : ℝ) * log2 Z)
          let G_k : Finset ℕ := tightWindow k (1 / 20)
          let Z_S : ℕ → ℝ := fun S => ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
          let m'_S : ℕ → ℕ := fun S => Nat.floor (Real.sqrt (log2 (Z_S S)))
          (∀ S ∈ G_k, (79 / 100 : ℝ) * log2 Z ≤ log2 (Z_S S) ∧ log2 (Z_S S) ≤ (85 / 100 : ℝ) * log2 Z ∧
            Z_S S ≤ Z / 2 ∧ (m'_S S) ^ 2 ≤ Nat.floor (log2 (Z_S S)) ∧ m'_S S ≤ k) ∧
          badProbAll g₀ Λ_all Z m₀ f ≤
            (∑ S ∈ G_k, sliceProb k S *
              (if h : m'_S S ≤ k then
                badProbAll g₀ Λ_all (Z_S S) (m'_S S)
                  (fun z => (sliceProb k S)⁻¹ * condExp3 h (hSliceUnnorm k S) z)
              else 0)) +
            (if Z ≤ Λ_all ^ ((2 : ℝ) / 3) then 8 * Z / Λ_all
             else 3 / Λ_all ^ ((1 : ℝ) / 3) + (18 / 5 : ℝ) * log2 Z / Λ_all) +
            C_step * Real.exp (-c_step * (Real.log (log2 Z)) ^ 2) := by
  obtain ⟨C3, c3, hC3, hc3, hT3⟩ := theorem_termB_coarsening_quasipoly_decay
  obtain ⟨C4, c4, hC4, hc4, hT4⟩ := theorem_termA_three_factor_quasipoly_decay
  set c_mix : ℝ := min c3 c4
  have hc_mix : 0 < c_mix := lt_min hc3 hc4
  set c_0 : ℝ := c_mix / 4
  have hc_0 : 0 < c_0 := by positivity
  set c_step : ℝ := c_0 / 2
  have hc_step : 0 < c_step := by positivity
  set α_1 : ℝ := (1 / 20 : ℝ) ^ 2 / 24
  have hα_1 : 0 < α_1 := by positivity
  set α_2 : ℝ := Real.log 2 / 20
  have hα_2 : 0 < α_2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  set C_err1 : ℝ := 2 * Real.exp (64 * c_step ^ 2 / α_1)
  set C_err2 : ℝ := 2 * (C3 + C4) * Real.exp (1 / (2 * c_0))
  set C_err3 : ℝ := 72 * Real.exp (64 * c_0 ^ 2 / α_2) * Real.exp (1 / (2 * c_0))
  set C_step : ℝ := C_err1 + C_err2 + C_err3
  have hC_step_pos : 0 < C_step := by positivity
  refine ⟨C_step, c_step, hC_step_pos, hc_step, fun g₀ Λ_all Z hΛ hZ_pos hL_ge m₀ hm₀ f hf0 hfavg => ?_⟩
  set L : ℝ := log2 Z
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : (1 : ℝ) ≤ L := by linarith
  set k : ℕ := Nat.floor ((9 / 20 : ℝ) * L)
  have hk_le : (k : ℝ) ≤ (9 / 20 : ℝ) * L := Nat.floor_le (by positivity)
  have hk_gt : (9 / 20 : ℝ) * L - 1 < (k : ℝ) := by have := Nat.lt_floor_add_one ((9 / 20 : ℝ) * L); linarith
  have hk_ge_L3 : L / 3 ≤ (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
  have hm₀_le_L : (m₀ : ℝ) ≤ (1 / 200 : ℝ) * L := by
    have h1 : (m₀ : ℝ) ^ 2 ≤ L := (by exact_mod_cast hm₀ : (m₀ : ℝ) ^ 2 ≤ (Nat.floor L : ℝ)).trans (Nat.floor_le hL_pos.le)
    have hsq : L ≤ ((1 / 200 : ℝ) * L) ^ 2 := by nlinarith only [hL_ge]
    calc (m₀ : ℝ) = Real.sqrt ((m₀ : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt h1
      _ ≤ Real.sqrt (((1 / 200 : ℝ) * L) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (1 / 200 : ℝ) * L := Real.sqrt_sq (by positivity)
  have hm₀_sq_le_4k : m₀ ^ 2 ≤ 4 * k := by
    have h1 : (m₀ : ℝ) ^ 2 ≤ 4 * (k : ℝ) := by
      have h2 : (m₀ : ℝ) ^ 2 ≤ (Nat.floor L : ℝ) := by exact_mod_cast hm₀
      linarith [h2.trans (Nat.floor_le hL_pos.le)]
    exact_mod_cast h1
  set G_k : Finset ℕ := tightWindow k (1 / 20)
  set Z_S : ℕ → ℝ := fun S => ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
  set m'_S : ℕ → ℕ := fun S => Nat.floor (Real.sqrt (log2 (Z_S S)))
  have h3m0_le : (3 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * L) :=
    (three_pow_le_rpow_two m₀).trans (pow_le_rpow_two_of_le (by linarith))
  have hZ_2L : (2 : ℝ) ^ L = Z := two_rpow_log2 hZ_pos
  have h3m0_div_Z : (3 : ℝ) ^ m₀ / Z ≤ (2 : ℝ) ^ (-(99 / 100 : ℝ) * L) := by
    rw [div_le_iff₀ hZ_pos, ← hZ_2L, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact h3m0_le.trans (le_of_eq (by congr 1; ring))
  have hZ_ge_1000 : (1000 : ℝ) ≤ Z := by
    calc (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ L := pow_le_rpow_two_of_le (by linarith)
      _ = Z := hZ_2L
  have hodd_Z := oddIco_card_bounds (by linarith : (2 : ℝ) ≤ Z)
  have hMper_lo : Z / 4 ≤ ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ) := by
    have hrem : (oddIco Z).card < M_per Z m₀ * 3 ^ m₀ + 3 ^ m₀ := by
      unfold M_per; have h := Nat.div_add_mod (oddIco Z).card (3 ^ m₀)
      have hm := Nat.mod_lt (oddIco Z).card (by positivity : 0 < 3 ^ m₀); rw [mul_comm] at h; omega
    have hrem_r : ((oddIco Z).card : ℝ) ≤ ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ) + (3 : ℝ) ^ m₀ := by
      have : ((oddIco Z).card : ℝ) < ((M_per Z m₀ * 3 ^ m₀ : ℕ) : ℝ) + (3 : ℝ) ^ m₀ := by exact_mod_cast hrem
      linarith
    have h3m0_small : (3 : ℝ) ^ m₀ ≤ Z / 8 := by
      calc (3 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * L) := h3m0_le
        _ ≤ Z / 8 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), ← hZ_2L]
            calc (2 : ℝ) ^ ((1 / 100 : ℝ) * L) * 8 = (2 : ℝ) ^ ((1 / 100 : ℝ) * L) * (2 : ℝ) ^ (3 : ℝ) := by norm_num
              _ = (2 : ℝ) ^ ((1 / 100 : ℝ) * L + 3) := (Real.rpow_add (by norm_num) _ _).symm
              _ ≤ (2 : ℝ) ^ L := pow_le_rpow_two_of_le (by linarith)
    linarith [hodd_Z.1]
  have hMper_pos : 1 ≤ M_per Z m₀ := by
    by_contra h0; have hM0 : M_per Z m₀ = 0 := by omega
    rw [hM0, zero_mul, Nat.cast_zero] at hMper_lo; linarith
  have hG_params : ∀ S ∈ G_k,
      (79 / 100 : ℝ) * L ≤ log2 (Z_S S) ∧ log2 (Z_S S) ≤ (85 / 100 : ℝ) * L ∧
      Z_S S ≤ Z / 2 ∧
      (m'_S S) ^ 2 ≤ Nat.floor (log2 (Z_S S)) ∧ m'_S S ≤ k ∧
      1 ≤ m'_S S ∧ k ≤ 4 * (m'_S S) ^ 2 ∧ S ≤ 3 * k ∧ k ≤ S ∧
      (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) ∧
      (3 : ℝ) ^ (k + m₀) / Z_S S ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
    intro S hS
    simp only [G_k, tightWindow, Finset.mem_filter, Finset.mem_range] at hS
    obtain ⟨hS_lt, hS_lo, hS_hi⟩ := hS
    have hSk : S ≤ 3 * k := by omega
    have hS_lo_r : (39 / 20 : ℝ) * (k : ℝ) ≤ (S : ℝ) := by nlinarith
    have hS_hi_r : (S : ℝ) ≤ (41 / 20 : ℝ) * (k : ℝ) := by nlinarith
    have hkS : k ≤ S := by exact_mod_cast (by linarith : (k : ℝ) ≤ (S : ℝ))
    have hZS_pos : 0 < Z_S S := by dsimp only [Z_S]; positivity
    have hlogZS : log2 (Z_S S) = (k : ℝ) * log2 3 - (S : ℝ) + L := by
      dsimp only [Z_S]
      rw [log2_mul (by positivity) hZ_pos, log2_div (by positivity) (by positivity), log2_pow, log2_two_pow]
    have h3b := log2_three_bounds
    have hL'_lo : (79 / 100 : ℝ) * L ≤ log2 (Z_S S) := by
      have h1 : (19 / 12 : ℝ) * (k : ℝ) ≤ (k : ℝ) * log2 3 := by
        rw [mul_comm (19 / 12 : ℝ)]; exact mul_le_mul_of_nonneg_left h3b.1.le (Nat.cast_nonneg k)
      linarith
    have hL'_hi : log2 (Z_S S) ≤ (85 / 100 : ℝ) * L := by
      have h1 : (k : ℝ) * log2 3 ≤ (8 / 5 : ℝ) * (k : ℝ) := by
        rw [mul_comm (8 / 5 : ℝ)]; exact mul_le_mul_of_nonneg_left h3b.2.le (Nat.cast_nonneg k)
      linarith
    have hZS_half : Z_S S ≤ Z / 2 := by
      rw [← two_rpow_log2 hZS_pos, ← hZ_2L]
      calc (2 : ℝ) ^ log2 (Z_S S) ≤ (2 : ℝ) ^ (L - 1) := pow_le_rpow_two_of_le (by linarith)
        _ = (2 : ℝ) ^ L / 2 := by rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg_one, div_eq_mul_inv]
    have hL'_pos : 0 < log2 (Z_S S) := by linarith
    have hm'_sq_le : (m'_S S) ^ 2 ≤ Nat.floor (log2 (Z_S S)) := by
      have h1 := Nat.floor_le (Real.sqrt_nonneg (log2 (Z_S S)))
      have h2 : ((m'_S S : ℝ)) ^ 2 ≤ log2 (Z_S S) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2).trans (Real.sq_sqrt hL'_pos.le).le
      exact Nat.le_floor (by exact_mod_cast h2)
    have hm'_ge_100 : 100 ≤ m'_S S := by
      have h1 : (100 : ℝ) ≤ Real.sqrt (log2 (Z_S S)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]; exact Real.sqrt_le_sqrt (by linarith)
      exact Nat.le_floor h1
    have hm'_le_k : m'_S S ≤ k := by
      have h1 := Nat.floor_le (Real.sqrt_nonneg (log2 (Z_S S)))
      have h2 : Real.sqrt (log2 (Z_S S)) ≤ (k : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg k)]; exact Real.sqrt_le_sqrt (by nlinarith only [hL'_hi, hk_ge_L3, hL_ge])
      exact_mod_cast h1.trans h2
    have hk_le_4m'2 : k ≤ 4 * (m'_S S) ^ 2 := by
      have h1 : Real.sqrt (log2 (Z_S S)) - 1 < (m'_S S : ℝ) := by have := Nat.lt_floor_add_one (Real.sqrt (log2 (Z_S S))); linarith
      have hsq_ge : (100 : ℝ) ≤ Real.sqrt (log2 (Z_S S)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]; exact Real.sqrt_le_sqrt (by linarith)
      have h2 : (1 / 2 : ℝ) * Real.sqrt (log2 (Z_S S)) ≤ (m'_S S : ℝ) := by linarith
      have h3 : (1 / 4 : ℝ) * log2 (Z_S S) ≤ ((m'_S S : ℝ)) ^ 2 := by
        calc (1 / 4 : ℝ) * log2 (Z_S S) = ((1 / 2 : ℝ) * Real.sqrt (log2 (Z_S S))) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hL'_pos.le]; ring
          _ ≤ ((m'_S S : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      exact_mod_cast (by linarith : (k : ℝ) ≤ 4 * ((m'_S S : ℝ)) ^ 2)
    have h2S3m0 : (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
      rw [div_le_iff₀ hZ_pos, ← hZ_2L, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      calc (2 : ℝ) ^ S * (3 : ℝ) ^ m₀
          ≤ (2 : ℝ) ^ (S : ℝ) * (2 : ℝ) ^ ((1 / 100 : ℝ) * L) := by
            rw [Real.rpow_natCast]; exact mul_le_mul_of_nonneg_left h3m0_le (by positivity)
        _ = (2 : ℝ) ^ ((S : ℝ) + (1 / 100 : ℝ) * L) := (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L + L) := pow_le_rpow_two_of_le (by linarith)
    have h3km0 : (3 : ℝ) ^ (k + m₀) / Z_S S ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
      rw [div_le_iff₀ hZS_pos, ← two_rpow_log2 hZS_pos, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      calc (3 : ℝ) ^ (k + m₀) = (3 : ℝ) ^ k * (3 : ℝ) ^ m₀ := pow_add 3 k m₀
        _ ≤ (2 : ℝ) ^ ((8 / 5 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ ((1 / 100 : ℝ) * L) :=
            mul_le_mul (three_pow_le_rpow_two k) h3m0_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ ((8 / 5 : ℝ) * (k : ℝ) + (1 / 100 : ℝ) * L) := (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ (-(1 / 20 : ℝ) * L + log2 (Z_S S)) := pow_le_rpow_two_of_le (by linarith)
    exact ⟨hL'_lo, hL'_hi, hZS_half, hm'_sq_le, hm'_le_k, by omega, hk_le_4m'2, hSk, hkS, h2S3m0, h3km0⟩
  refine ⟨fun S hS => let p := hG_params S hS; ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1⟩, ?_⟩
  have hpart_bad : badProbAll g₀ Λ_all Z m₀ f =
      (∑ S ∈ G_k, ∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S),
        if B_all g₀ Λ_all Z n then modelWeight Z m₀ f n else 0) +
      (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) ∉ G_k),
        if B_all g₀ Λ_all Z n then modelWeight Z m₀ f n else 0) := by
    unfold badProbAll
    rw [← Finset.sum_filter_add_sum_filter_not (modelDomain Z m₀) (fun n => wordSum0 (syrWord k n) ∈ G_k)]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => wordSum0 (syrWord k n))
      (fun n hn => (Finset.mem_filter.mp hn).2)]
    refine Finset.sum_congr rfl fun S hS => ?_
    congr 1; ext n; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3 ▸ hS⟩, h3⟩⟩
  have hnotG_le := badProbAll_notG_le_w273 (g₀ := g₀) (Λ_all := Λ_all) (k := k) hZ_pos hMper_pos hMper_lo hf0 hfavg
  have hlog_k_ge : (1 / 2 : ℝ) * Real.log L ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_le_log hL_pos (by nlinarith only [hk_ge_L3, hL_ge] : L ≤ (k : ℝ) ^ 2)
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hlog_k_sq : (1 / 4 : ℝ) * (Real.log L) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 := by
    linarith [pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.log_nonneg hL_ge1)) hlog_k_ge 2]
  have hS_upper : ∀ S ∈ G_k,
      (∑ n ∈ (modelDomain Z m₀).filter (fun n => wordSum0 (syrWord k n) = S),
        if B_all g₀ Λ_all Z n then modelWeight Z m₀ f n else 0) ≤
      sliceProb k S *
        (if h : m'_S S ≤ k then
          badProbAll g₀ Λ_all (Z_S S) (m'_S S)
            (fun z => (sliceProb k S)⁻¹ * condExp3 h (hSliceUnnorm k S) z)
        else 0) +
      (∑ _w ∈ (sliceFinset k S) \ safeWordsAll Λ_all Z k S, ((2 : ℝ) ^ S)⁻¹) +
      ((C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2) + 32 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by
    intro S hS
    obtain ⟨hL'_lo, _, hZS_half, _, hm'_le_k, hm'_1, hk_4m'2, hSk, hkS, h2S3m0, h3km0⟩ := hG_params S hS
    rw [dite_eq_left hm'_le_k]
    have hMix : l1Norm (k + m₀) (P_unnorm k S m₀ (fun y => f y - 1)) +
        l1Norm k (fun x => hSliceUnnorm k S x - condExp3 hm'_le_k (hSliceUnnorm k S) (projHom 3 hm'_le_k x)) ≤
        (C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2) := by
      have h3 := hT3 k (m'_S S) S hm'_le_k hm'_1 hk_4m'2 hSk
      have h4 := hT4 k m₀ S hk1 hm₀_sq_le_4k hSk f hf0 hfavg
      have he3 : Real.exp (-c3 * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c_0 * (Real.log L) ^ 2) :=
        Real.exp_le_exp.mpr (by have : c_mix ≤ c3 := min_le_left c3 c4; dsimp only [c_0]; nlinarith [sq_nonneg (Real.log (k : ℝ))])
      have he4 : Real.exp (-c4 * (Real.log (k : ℝ)) ^ 2) ≤ Real.exp (-c_0 * (Real.log L) ^ 2) :=
        Real.exp_le_exp.mpr (by have : c_mix ≤ c4 := min_le_right c3 c4; dsimp only [c_0]; nlinarith [sq_nonneg (Real.log (k : ℝ))])
      linarith [h3.trans (mul_le_mul_of_nonneg_left he3 hC3.le), h4.trans (mul_le_mul_of_nonneg_left he4 hC4.le)]
    exact one_epoch_single_S_all_le_w273 hΛ hZ_pos hL_ge hk1 hk_le hkS hm'_le_k
      h3m0_div_Z h2S3m0 hL'_lo (by linarith) h3km0 hf0 hfavg hMper_lo hMix
  have hsum_G_upper := Finset.sum_le_sum hS_upper
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_G_upper
  -- Bound the sum of unsafe word weights over `S ∈ G_k`!
  have hdoob_sum :
      ∑ S ∈ G_k, ∑ _w ∈ (sliceFinset k S) \ safeWordsAll Λ_all Z k S, ((2 : ℝ) ^ S)⁻¹ ≤
      if Z ≤ Λ_all ^ ((2 : ℝ) / 3) then 8 * Z / Λ_all
      else 3 / Λ_all ^ ((1 : ℝ) / 3) + (18 / 5 : ℝ) * L / Λ_all := by
    have hsub_G : G_k ⊆ Finset.Icc k (3 * k) := fun S hS => by
      have p := hG_params S hS; exact Finset.mem_Icc.mpr ⟨p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1⟩
    exact doob_allpass_tail_sum_w273 hΛ hZ_pos hk_le hsub_G
  have hGk_card : (G_k.card : ℝ) ≤ 2 * L := by
    have h1 : G_k.card ≤ 3 * k + 1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
    have h2 : (G_k.card : ℝ) ≤ 3 * (k : ℝ) + 1 := by exact_mod_cast h1
    linarith only [h2, hk_le, hL_ge]
  have htail_sum : ∑ S ∈ G_k, (4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z) ≤ 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by
    calc _ ≤ ∑ _S ∈ G_k, (4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := Finset.sum_le_sum fun S hS => by
            have h2 := (hG_params S hS).2.2.2.2.2.2.2.2.2.1
            linarith [show 4 * (2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z = 4 * ((2 : ℝ) ^ S * (3 : ℝ) ^ m₀ / Z) by ring]
      _ = (G_k.card : ℝ) * (4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * L) * (4 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := mul_le_mul_of_nonneg_right hGk_card (by positivity)
      _ = 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) := by ring
  have hch_err : 2 * Real.exp (-((1 / 20 : ℝ) ^ 2 / 8) * (k : ℝ)) ≤ C_err1 * Real.exp (-c_step * (Real.log L) ^ 2) := by
    have hpow : Real.exp (-((1 / 20 : ℝ) ^ 2 / 8) * (k : ℝ)) ≤ Real.exp (-α_1 * L) :=
      Real.exp_le_exp.mpr (by dsimp [α_1]; linarith only [hk_ge_L3])
    have h2 := exp_neg_lin_le_exp_neg_log_sq_w273 hα_1 hc_step hL_ge1
    dsimp only [C_err1]
    calc 2 * Real.exp (-((1 / 20 : ℝ) ^ 2 / 8) * (k : ℝ)) ≤ 2 * Real.exp (-α_1 * L) := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ 2 * (Real.exp (64 * c_step ^ 2 / α_1) * Real.exp (-c_step * (Real.log L) ^ 2)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = _ := by ring
  have herr2 : (G_k.card : ℝ) * ((C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2)) ≤ C_err2 * Real.exp (-c_step * (Real.log L) ^ 2) := by
    have hp := poly_mul_exp_neg_log_sq_le_w273 hc_0 hL_ge1
    dsimp only [C_err2, c_step]
    calc _ ≤ (2 * L) * ((C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2)) := mul_le_mul_of_nonneg_right hGk_card (by positivity)
      _ = 2 * (C3 + C4) * (L * Real.exp (-c_0 * (Real.log L) ^ 2)) := by ring
      _ ≤ 2 * (C3 + C4) * (Real.exp (1 / (2 * c_0)) * Real.exp (-(c_0 / 2) * (Real.log L) ^ 2)) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  have herr3 : (G_k.card : ℝ) * (32 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) + 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) ≤
      C_err3 * Real.exp (-c_step * (Real.log L) ^ 2) := by
    have h2e : (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) = Real.exp (-α_2 * L) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; dsimp only [α_2]; congr 1; ring
    have h1 := exp_neg_lin_le_exp_neg_log_sq_w273 hα_2 hc_0 hL_ge1
    have hp := poly_mul_exp_neg_log_sq_le_w273 hc_0 hL_ge1
    dsimp only [C_err3, c_step]
    calc _ ≤ (2 * L) * (32 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) + 8 * L * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L) :=
          add_le_add (mul_le_mul_of_nonneg_right hGk_card (by positivity)) le_rfl
      _ = 72 * L * Real.exp (-α_2 * L) := by rw [h2e]; ring
      _ ≤ 72 * L * (Real.exp (64 * c_0 ^ 2 / α_2) * Real.exp (-c_0 * (Real.log L) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 72 * Real.exp (64 * c_0 ^ 2 / α_2) * (L * Real.exp (-c_0 * (Real.log L) ^ 2)) := by ring
      _ ≤ 72 * Real.exp (64 * c_0 ^ 2 / α_2) * (Real.exp (1 / (2 * c_0)) * Real.exp (-(c_0 / 2) * (Real.log L) ^ 2)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  dsimp only [C_step]
  have hmul_dist : (G_k.card : ℝ) * ((C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2) + 32 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) =
      (G_k.card : ℝ) * ((C3 + C4) * Real.exp (-c_0 * (Real.log L) ^ 2)) +
      (G_k.card : ℝ) * (32 * (2 : ℝ) ^ (-(1 / 20 : ℝ) * L)) := by ring
  linarith only [hpart_bad, hsum_G_upper, hnotG_le, hdoob_sum, htail_sum, hch_err, herr2, herr3, hmul_dist]

/-- Self-closing bucket count `j_all(Λ_all, Z)` for `Z > Λ_all^(2/3)` (Wave 272D Axis 3, Catch #3-C). -/
private noncomputable def j_all_w273 (Λ_all Z : ℝ) : ℕ :=
  if Z ≤ Λ_all ^ ((2 : ℝ) / 3) then 0
  else Nat.floor (Real.log (log2 Z / log2 (Λ_all ^ ((2 : ℝ) / 3))) / Real.log (20 / 17 : ℝ)) + 1

/-- Self-closing all-pass bucket induction (`C_lin = 24`, exact closure `24 * (85/100) + 18/5 = 24`)! -/
private lemma badProbAll_bucket_induction_w273 :
    ∃ C_step c_step q : ℝ, 0 < C_step ∧ 0 < c_step ∧ 0 < q ∧ q < 1 ∧
      ∀ (g₀ : ℕ), 2 ≤ g₀ → (100000 : ℝ) ≤ log2 ((g₀ : ℝ) / 2) →
      ∀ (Λ_all : ℝ), 64 ≤ Λ_all →
      ∀ (r : ℕ) (Z : ℝ), 0 < Z → bucketIdx g₀ Z ≤ r →
      ∀ (m₀ : ℕ), m₀ ^ 2 ≤ Nat.floor (log2 Z) →
      ∀ (f : ZMod (3 ^ m₀) → ℝ), (∀ y, 0 ≤ f y) →
        ((3 : ℝ) ^ m₀)⁻¹ * ∑ y : ZMod (3 ^ m₀), f y = 1 →
        badProbAll g₀ Λ_all Z m₀ f ≤
          16 * min Z (Λ_all ^ ((2 : ℝ) / 3)) / Λ_all +
          3 * (j_all_w273 Λ_all Z : ℝ) / Λ_all ^ ((1 : ℝ) / 3) +
          24 * max 0 (log2 Z) / Λ_all +
          (C_step * Real.exp (-c_step * (Real.log (log2 ((g₀ : ℝ) / 2))) ^ 2)) *
            ∑ j ∈ Finset.range r, q ^ j := by
  obtain ⟨C_step, c_step, hC_step, hc_step, h1ep⟩ := badProbAll_one_epoch_contraction_w273
  set b : ℝ := Real.log (20 / 17 : ℝ)
  have hb_pos : 0 < b := Real.log_pos (by norm_num)
  set q : ℝ := Real.exp (-2 * c_step * b)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  refine ⟨C_step, c_step, q, hC_step, hc_step, hq0, hq1,
    fun g₀ hg₀ hL0_ge Λ_all hΛ r => ?_⟩
  have hΛpos : 0 < Λ_all := by linarith
  have hZstar_gt1 : 1 < Λ_all ^ ((2 : ℝ) / 3) := by
    calc (1 : ℝ) < (64 : ℝ) ^ ((2 : ℝ) / 3) := by
          have h : (1 : ℝ) ^ (3 : ℕ) < ((64 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
            rw [one_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          exact lt_of_pow_lt_pow_left₀ 3 (by positivity) h
      _ ≤ Λ_all ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by norm_num) hΛ (by norm_num)
  have hLZs_pos : 0 < log2 (Λ_all ^ ((2 : ℝ) / 3)) := by
    unfold log2; exact div_pos (Real.log_pos hZstar_gt1) (Real.log_pos (by norm_num))
  set L0 : ℝ := log2 ((g₀ : ℝ) / 2)
  have hg₀_pos : (0 : ℝ) < (g₀ : ℝ) / 2 := by
    have hgR : (2 : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast hg₀
    linarith
  have hL0_pos : 0 < L0 := by linarith
  have hlogL0_ge1 : (1 : ℝ) ≤ Real.log L0 := by
    have : Real.exp 1 ≤ L0 := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hL0_ge
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  induction r with
  | zero =>
    intro Z hZ_pos hbuck m₀ _ f _ _
    have hZ_le : Z ≤ (g₀ : ℝ) / 2 := by
      by_contra hgt; push Not at hgt
      unfold bucketIdx at hbuck; rw [ite_eq_right (not_le.mpr hgt)] at hbuck; omega
    rw [badProbAll_eq_zero_of_le_half_w273 hΛ hZ_pos hZ_le]
    have h1 : 0 ≤ 16 * min Z (Λ_all ^ ((2 : ℝ) / 3)) / Λ_all := div_nonneg (mul_nonneg (by norm_num) (le_min hZ_pos.le (by positivity))) hΛpos.le
    have h2 : 0 ≤ 3 * (j_all_w273 Λ_all Z : ℝ) / Λ_all ^ ((1 : ℝ) / 3) := by positivity
    have h3 : 0 ≤ 24 * max 0 (log2 Z) / Λ_all := div_nonneg (mul_nonneg (by norm_num) (le_max_left 0 _)) hΛpos.le
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]; linarith
  | succ r ih =>
    intro Z hZ_pos hbuck m₀ hm₀ f hf0 hfavg
    by_cases hle_r : bucketIdx g₀ Z ≤ r
    · have h1 := ih Z hZ_pos hle_r m₀ hm₀ f hf0 hfavg
      rw [Finset.sum_range_succ, mul_add]
      linarith [show 0 ≤ (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * q ^ r by positivity]
    · have hEq : bucketIdx g₀ Z = r + 1 := by omega
      have hZ_gt : (g₀ : ℝ) / 2 < Z := by
        by_contra hle; unfold bucketIdx at hEq; rw [ite_eq_left (not_lt.mp hle)] at hEq; omega
      have hLZ_gt : L0 < log2 Z := by
        unfold L0 log2; exact div_lt_div_of_pos_right (Real.log_lt_log hg₀_pos hZ_gt) (Real.log_pos (by norm_num))
      have hLZ_pos : 0 < log2 Z := by linarith
      have hLZ_ge_min : (100000 : ℝ) ≤ log2 Z := by linarith
      have hfl_eq : Nat.floor (Real.log (log2 Z / L0) / b) = r := by
        unfold bucketIdx at hEq; rw [ite_eq_right (not_le.mpr hZ_gt)] at hEq; dsimp only [L0, b]; omega
      have hr_le_log : (r : ℝ) ≤ Real.log (log2 Z / L0) / b := by
        rw [← hfl_eq]; exact Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hL0_pos).mpr hLZ_gt.le)) hb_pos.le)
      have hlogLZ_ge : Real.log L0 + (r : ℝ) * b ≤ Real.log (log2 Z) := by
        have h1 : (r : ℝ) * b ≤ Real.log (log2 Z / L0) := (le_div_iff₀ hb_pos).mp hr_le_log
        rw [Real.log_div hLZ_pos.ne' hL0_pos.ne'] at h1; linarith
      have hlogLZ_sq : (Real.log L0) ^ 2 + 2 * (r : ℝ) * b ≤ (Real.log (log2 Z)) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hlogLZ_ge 2
        have hcross : 2 * (r : ℝ) * b ≤ 2 * Real.log L0 * ((r : ℝ) * b) := by nlinarith [show 0 ≤ (r : ℝ) * b by positivity]
        nlinarith [sq_nonneg ((r : ℝ) * b)]
      have hstep_bd : C_step * Real.exp (-c_step * (Real.log (log2 Z)) ^ 2) ≤
          (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * q ^ r := by
        have hqr : q ^ r = Real.exp ((r : ℝ) * (-2 * c_step * b)) := by dsimp only [q]; rw [← Real.exp_nat_mul]
        rw [mul_assoc, hqr, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC_step.le
      obtain ⟨hGp, h1ep_ineq⟩ := h1ep g₀ Λ_all Z hΛ hZ_pos hLZ_ge_min m₀ hm₀ f hf0 hfavg
      set k : ℕ := Nat.floor ((9 / 20 : ℝ) * log2 Z)
      set G_k : Finset ℕ := tightWindow k (1 / 20)
      set Z_S : ℕ → ℝ := fun S => ((3 : ℝ) ^ k / (2 : ℝ) ^ S) * Z
      set m'_S : ℕ → ℕ := fun S => Nat.floor (Real.sqrt (log2 (Z_S S)))
      have hk1 : 1 ≤ k := Nat.le_floor (by linarith : (1 : ℝ) ≤ (9 / 20 : ℝ) * log2 Z)
      set target_child : ℝ :=
        (if Z ≤ Λ_all ^ ((2 : ℝ) / 3) then
          8 * Z / Λ_all + 24 * log2 Z / Λ_all
        else
          16 * (Λ_all ^ ((2 : ℝ) / 3)) / Λ_all +
          3 * ((j_all_w273 Λ_all Z - 1 : ℕ) : ℝ) / Λ_all ^ ((1 : ℝ) / 3) +
          (24 * (85 / 100 : ℝ)) * log2 Z / Λ_all) +
        (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * ∑ j ∈ Finset.range r, q ^ j
      have hS_ih : ∀ S ∈ G_k,
          sliceProb k S *
            (if h : m'_S S ≤ k then
              badProbAll g₀ Λ_all (Z_S S) (m'_S S)
                (fun z => (sliceProb k S)⁻¹ * condExp3 h (hSliceUnnorm k S) z)
            else 0) ≤
          sliceProb k S * target_child := by
        intro S hS
        obtain ⟨hL'_lo, hL'_hi, hZS_half, hm'_sq, hm'_le_k⟩ := hGp S hS
        rw [dite_eq_left hm'_le_k]
        refine mul_le_mul_of_nonneg_left ?_ (sliceProb_nonneg_w273 k S)
        have hS_lo := (Finset.mem_filter.mp hS).2.1
        have hS_ge_k : k ≤ S := by exact_mod_cast (by linarith : (k : ℝ) ≤ (S : ℝ))
        have hsp_pos : 0 < sliceProb k S := sliceProb_pos_of_le hk1 hS_ge_k
        have hg_nn : ∀ z, 0 ≤ (sliceProb k S)⁻¹ * condExp3 hm'_le_k (hSliceUnnorm k S) z := fun z =>
          mul_nonneg (inv_nonneg.mpr hsp_pos.le) (condExp3_nonneg hm'_le_k (hSliceUnnorm_nonneg k S) z)
        have hg_avg : ((3 : ℝ) ^ m'_S S)⁻¹ *
            ∑ z : ZMod (3 ^ m'_S S), (sliceProb k S)⁻¹ * condExp3 hm'_le_k (hSliceUnnorm k S) z = 1 := by
          rw [← Finset.mul_sum, mul_left_comm, avg_condExp3 hm'_le_k (hSliceUnnorm k S), avg_hSliceUnnorm]
          exact inv_mul_cancel₀ hsp_pos.ne'
        have hZS_pos : 0 < Z_S S := by dsimp only [Z_S]; positivity
        have hL'_pos : 0 < log2 (Z_S S) := by linarith
        have hbuck' : bucketIdx g₀ (Z_S S) ≤ r := by
          unfold bucketIdx; split_ifs with hle'
          · exact Nat.zero_le r
          · push Not at hle'
            have hL'_gt : L0 < log2 (Z_S S) := by
              unfold L0 log2; exact div_lt_div_of_pos_right (Real.log_lt_log hg₀_pos hle') (Real.log_pos (by norm_num))
            have hlog_dec : Real.log (log2 (Z_S S) / L0) / b + 1 ≤ Real.log (log2 Z / L0) / b := by
              have h1 : log2 (Z_S S) / L0 ≤ (17 / 20 : ℝ) * (log2 Z / L0) := by
                have := div_le_div_of_nonneg_right hL'_hi hL0_pos.le
                linarith [show (85 / 100 : ℝ) * log2 Z / L0 = (17 / 20 : ℝ) * (log2 Z / L0) by ring]
              have h2 := Real.log_le_log (div_pos hL'_pos hL0_pos) h1
              rw [Real.log_mul (by norm_num) (div_pos hLZ_pos hL0_pos).ne'] at h2
              have hinv : Real.log (17 / 20 : ℝ) = -b := by dsimp only [b]; rw [← Real.log_inv]; norm_num
              rw [hinv] at h2
              have h3 := div_le_div_of_nonneg_right (show Real.log (log2 (Z_S S) / L0) ≤ Real.log (log2 Z / L0) - b by linarith) hb_pos.le
              rw [sub_div, div_self hb_pos.ne'] at h3; linarith
            have hfl_lt := Nat.lt_floor_add_one (Real.log (log2 Z / L0) / b); rw [hfl_eq] at hfl_lt
            have hfl_lt_r : Nat.floor (Real.log (log2 (Z_S S) / L0) / b) < r := by
              have hle_f := Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hL0_pos).mpr hL'_gt.le)) hb_pos.le)
              exact_mod_cast (by linarith : (Nat.floor (Real.log (log2 (Z_S S) / L0) / b) : ℝ) < (r : ℝ))
            dsimp only [L0, b] at hfl_lt_r; omega
        have hih_call := ih (Z_S S) hZS_pos hbuck' (m'_S S) hm'_sq _ hg_nn hg_avg
        rw [max_eq_right hL'_pos.le] at hih_call
        dsimp only [target_child]
        by_cases hZZs : Z ≤ Λ_all ^ ((2 : ℝ) / 3)
        · rw [ite_eq_left hZZs]
          have hZ'Zs : Z_S S ≤ Λ_all ^ ((2 : ℝ) / 3) := by linarith
          have hj0 : j_all_w273 Λ_all (Z_S S) = 0 := by unfold j_all_w273; exact ite_eq_left hZ'Zs
          rw [min_eq_left hZ'Zs, hj0, Nat.cast_zero, mul_zero, zero_div, add_zero] at hih_call
          have h1 : 16 * Z_S S / Λ_all ≤ 8 * Z / Λ_all := div_le_div_of_nonneg_right (by linarith) hΛpos.le
          have h2 : 24 * log2 (Z_S S) / Λ_all ≤ 24 * log2 Z / Λ_all := div_le_div_of_nonneg_right (by linarith) hΛpos.le
          linarith
        · rw [ite_eq_right hZZs]
          have hmin_le : 16 * min (Z_S S) (Λ_all ^ ((2 : ℝ) / 3)) / Λ_all ≤ 16 * Λ_all ^ ((2 : ℝ) / 3) / Λ_all :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hΛpos.le
          have hlog_le : 24 * log2 (Z_S S) / Λ_all ≤ (24 * (85 / 100 : ℝ)) * log2 Z / Λ_all :=
            div_le_div_of_nonneg_right (by linarith) hΛpos.le
          have hj_le : j_all_w273 Λ_all (Z_S S) ≤ j_all_w273 Λ_all Z - 1 := by
            unfold j_all_w273; rw [ite_eq_right hZZs, Nat.add_sub_cancel]
            split_ifs with hZ's
            · exact Nat.zero_le _
            · push Not at hZ's
              have hL'_gt_s : log2 (Λ_all ^ ((2 : ℝ) / 3)) < log2 (Z_S S) := by
                unfold log2; exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) hZ's) (Real.log_pos (by norm_num))
              have hlog_dec : Real.log (log2 (Z_S S) / log2 (Λ_all ^ ((2 : ℝ) / 3))) / b + 1 ≤
                  Real.log (log2 Z / log2 (Λ_all ^ ((2 : ℝ) / 3))) / b := by
                have h1 : log2 (Z_S S) / log2 (Λ_all ^ ((2 : ℝ) / 3)) ≤ (17 / 20 : ℝ) * (log2 Z / log2 (Λ_all ^ ((2 : ℝ) / 3))) := by
                  have := div_le_div_of_nonneg_right hL'_hi hLZs_pos.le
                  linarith [show (85 / 100 : ℝ) * log2 Z / log2 (Λ_all ^ ((2 : ℝ) / 3)) =
                    (17 / 20 : ℝ) * (log2 Z / log2 (Λ_all ^ ((2 : ℝ) / 3))) by ring]
                have h2 := Real.log_le_log (div_pos hL'_pos hLZs_pos) h1
                rw [Real.log_mul (by norm_num) (div_pos hLZ_pos hLZs_pos).ne'] at h2
                have hinv : Real.log (17 / 20 : ℝ) = -b := by dsimp only [b]; rw [← Real.log_inv]; norm_num
                rw [hinv] at h2
                have h3 := div_le_div_of_nonneg_right (show Real.log (log2 (Z_S S) / log2 (Λ_all ^ ((2 : ℝ) / 3))) ≤
                    Real.log (log2 Z / log2 (Λ_all ^ ((2 : ℝ) / 3))) - b by linarith) hb_pos.le
                rw [sub_div, div_self hb_pos.ne'] at h3; linarith
              have h1 : (Nat.floor (Real.log (log2 (Z_S S) / log2 (Λ_all ^ ((2 : ℝ) / 3))) / b) : ℝ) + 1 ≤
                  Real.log (log2 Z / log2 (Λ_all ^ ((2 : ℝ) / 3))) / b := by
                have := Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hLZs_pos).mpr hL'_gt_s.le)) hb_pos.le)
                linarith
              exact Nat.le_floor (by push_cast; exact h1)
          have hj_term : 3 * (j_all_w273 Λ_all (Z_S S) : ℝ) / Λ_all ^ ((1 : ℝ) / 3) ≤
              3 * ((j_all_w273 Λ_all Z - 1 : ℕ) : ℝ) / Λ_all ^ ((1 : ℝ) / 3) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hj_le) (by norm_num)) (by positivity)
          linarith
      have ht_nn : 0 ≤ target_child := by
        dsimp only [target_child]
        have hq_nn : 0 ≤ (C_step * Real.exp (-c_step * (Real.log L0) ^ 2)) * ∑ j ∈ Finset.range r, q ^ j :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
        split_ifs
        · have h1 : 0 ≤ 8 * Z / Λ_all := by positivity
          have h2 : 0 ≤ 24 * log2 Z / Λ_all := by positivity
          linarith
        · have h1 : 0 ≤ 16 * Λ_all ^ ((2 : ℝ) / 3) / Λ_all := by positivity
          have h2 : 0 ≤ 3 * ((j_all_w273 Λ_all Z - 1 : ℕ) : ℝ) / Λ_all ^ ((1 : ℝ) / 3) := by positivity
          have h3 : 0 ≤ (24 * (85 / 100 : ℝ)) * log2 Z / Λ_all := by positivity
          linarith
      have hsum_G : (∑ S ∈ G_k, sliceProb k S *
            (if h : m'_S S ≤ k then
              badProbAll g₀ Λ_all (Z_S S) (m'_S S)
                (fun z => (sliceProb k S)⁻¹ * condExp3 h (hSliceUnnorm k S) z)
            else 0)) ≤ target_child := by
        calc _ ≤ ∑ S ∈ G_k, sliceProb k S * target_child := Finset.sum_le_sum hS_ih
          _ = (∑ S ∈ G_k, sliceProb k S) * target_child := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * target_child := mul_le_mul_of_nonneg_right (sum_sliceProb_le_one k G_k) ht_nn
          _ = target_child := one_mul _
      rw [max_eq_right hLZ_pos.le, Finset.sum_range_succ, mul_add]
      dsimp only [target_child, L0] at hsum_G hstep_bd ⊢
      by_cases hZZs : Z ≤ Λ_all ^ ((2 : ℝ) / 3)
      · rw [ite_eq_left hZZs] at hsum_G h1ep_ineq
        rw [min_eq_left hZZs]
        have hj0 : 0 ≤ 3 * (j_all_w273 Λ_all Z : ℝ) / Λ_all ^ ((1 : ℝ) / 3) := by positivity
        have h88 : 8 * Z / Λ_all + 8 * Z / Λ_all = 16 * Z / Λ_all := by ring
        linarith
      · rw [ite_eq_right hZZs] at hsum_G h1ep_ineq
        rw [min_eq_right (le_of_not_ge hZZs)]
        have hj_pos : 1 ≤ j_all_w273 Λ_all Z := by unfold j_all_w273; rw [ite_eq_right hZZs]; omega
        have hj_add : 3 * ((j_all_w273 Λ_all Z - 1 : ℕ) : ℝ) / Λ_all ^ ((1 : ℝ) / 3) + 3 / Λ_all ^ ((1 : ℝ) / 3) =
            3 * (j_all_w273 Λ_all Z : ℝ) / Λ_all ^ ((1 : ℝ) / 3) := by
          have h1 : ((j_all_w273 Λ_all Z - 1 : ℕ) : ℝ) + 1 = (j_all_w273 Λ_all Z : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hj_pos
          have hnum : 3 * ((j_all_w273 Λ_all Z - 1 : ℕ) : ℝ) + 3 = 3 * (j_all_w273 Λ_all Z : ℝ) := by linarith
          rw [← add_div, hnum]
        have hlin24 : (24 * (85 / 100 : ℝ)) * log2 Z / Λ_all + (18 / 5 : ℝ) * log2 Z / Λ_all =
            24 * log2 Z / Λ_all := by ring
        linarith

/-- **Pillar 1, Quantitative Dyadic All-Pass Theorem (`theorem_unconditional_all_pass_drawup_dyadic`).**
For ALL `X ≥ 1, g₀ ≥ 3, Λ_all ≥ 64`, the fraction of odd `n ∈ [X, 2X)` failing simultaneous entry
`Collatz.iter t n ≤ g₀` with all-pairs draw-up `∀ u ≤ s ≤ t, Collatz.iter s n ≤ Λ_all * Collatz.iter u n`
is at most `24 * log2 X / Λ_all + 24 * (log (log (X + 4)) + 1) / Λ_all^(1/3) + C₁ * exp(-c₁ * (log (log g₀))^2)`! -/
theorem theorem_unconditional_all_pass_drawup_dyadic :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
      ∀ (X g₀ : ℕ), 1 ≤ X → 3 ≤ g₀ → ∀ (Λ_all : ℝ), 64 ≤ Λ_all →
        (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧
          ¬ ∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧
            ∀ u s, u ≤ s → s ≤ t → (Collatz.iter s n : ℝ) ≤ Λ_all * (Collatz.iter u n : ℝ))).card : ℝ) /
        (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).card : ℝ) ≤
        24 * log2 (X : ℝ) / Λ_all +
        24 * (Real.log (Real.log ((X : ℝ) + 4)) + 1) / Λ_all ^ ((1 : ℝ) / 3) +
        C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by
  obtain ⟨C_step, c_step, q, hC_step, hc_step, hq0, hq1, hbuck⟩ := badProbAll_bucket_induction_w273
  set c₁ : ℝ := c_step / 4
  have hc₁ : 0 < c₁ := by positivity
  set M_sm : ℝ := Real.log ((100002 : ℝ) * Real.log 2)
  set C₁ : ℝ := max (Real.exp (c₁ * M_sm ^ 2)) (C_step / (1 - q))
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  refine ⟨C₁, c₁, hC₁, hc₁, fun X g₀ hX hg₀ Λ_all hΛ => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hΛpos : 0 < Λ_all := by linarith
  have hlog5_gt1 : (1 : ℝ) < Real.log ((X : ℝ) + 4) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 5 := Real.log_lt_log (Real.exp_pos _) (lt_trans Real.exp_one_lt_d9 (by norm_num))
      _ ≤ Real.log ((X : ℝ) + 4) := Real.log_le_log (by norm_num) (by linarith)
  have hloglogX4_nn : 0 ≤ Real.log (Real.log ((X : ℝ) + 4)) := Real.log_nonneg hlog5_gt1.le
  have hlogX_nn : 0 ≤ log2 (X : ℝ) := by unfold log2; exact div_nonneg (Real.log_nonneg hX_ge1) (Real.log_pos (by norm_num)).le
  have hlhs_le1 : (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧
        ¬ ∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧
          ∀ u s, u ≤ s → s ≤ t → (Collatz.iter s n : ℝ) ≤ Λ_all * (Collatz.iter u n : ℝ))).card : ℝ) /
      (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).card : ℝ) ≤ 1 := by
    have hsub : (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧
        ¬ ∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧
          ∀ u s, u ≤ s → s ≤ t → (Collatz.iter s n : ℝ) ≤ Λ_all * (Collatz.iter u n : ℝ)) ⊆
        (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1) := fun n hn => by
      simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
    by_cases h0 : ((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).card = 0
    · rw [h0, Nat.cast_zero, div_zero]; norm_num
    · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h0)]; exact_mod_cast Finset.card_le_card hsub
  have hg₀_ge2 : 2 ≤ g₀ := by omega
  have hlog3_gt1 : (1 : ℝ) < Real.log (3 : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
    rwa [Real.log_exp] at h
  have hlogg_gt1 : (1 : ℝ) < Real.log (g₀ : ℝ) :=
    lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (by exact_mod_cast hg₀))
  have hloglog_nn : 0 ≤ Real.log (Real.log (g₀ : ℝ)) := Real.log_nonneg hlogg_gt1.le
  by_cases hg_small : log2 ((g₀ : ℝ) / 2) < (100000 : ℝ)
  · have hlog_le : Real.log (g₀ : ℝ) ≤ (100002 : ℝ) * Real.log 2 := by
      have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : Real.log ((g₀ : ℝ) / 2) < (100000 : ℝ) * Real.log 2 := by unfold log2 at hg_small; exact (div_lt_iff₀ hl2_pos).mp hg_small
      rw [Real.log_div (by exact_mod_cast (by omega : g₀ ≠ 0) : (g₀ : ℝ) ≠ 0) (by norm_num)] at h1; linarith
    have hsq_le : (Real.log (Real.log (g₀ : ℝ))) ^ 2 ≤ M_sm ^ 2 :=
      pow_le_pow_left₀ hloglog_nn (Real.log_le_log (by linarith) hlog_le) 2
    have h1_le : 1 ≤ C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by
      calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
        _ ≤ Real.exp (c₁ * M_sm ^ 2 + -c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (c₁ * M_sm ^ 2) * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by rw [Real.exp_add]
        _ ≤ C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    have hnn1 : 0 ≤ 24 * log2 (X : ℝ) / Λ_all := by positivity
    have hnn2 : 0 ≤ 24 * (Real.log (Real.log ((X : ℝ) + 4)) + 1) / Λ_all ^ ((1 : ℝ) / 3) := by positivity
    linarith
  · push Not at hg_small
    have hodd_eq : oddIco (X : ℝ) = (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1) := by
      unfold oddIco; rw [Nat.ceil_natCast, show (2 : ℝ) * (X : ℝ) = ((2 * X : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
    have hdom_eq : modelDomain (X : ℝ) 0 = (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1) := by
      rw [modelDomain_zero_eq_oddIco, hodd_eq]
    have hsub_bad : (Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧
          ¬ ∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧
            ∀ u s, u ≤ s → s ≤ t → (Collatz.iter s n : ℝ) ≤ Λ_all * (Collatz.iter u n : ℝ)) ⊆
        ((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).filter (fun n => B_all g₀ Λ_all (X : ℝ) n) := by
      intro n hn; simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
      refine ⟨⟨hn.1, hn.2.1⟩, hn.2.1, fun hgood => hn.2.2 ?_⟩
      rcases hgood with ⟨t, ht_low, _, ht_du⟩; exact ⟨t, ht_low, ht_du⟩
    have hbad_le : (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1 ∧
          ¬ ∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧
            ∀ u s, u ≤ s → s ≤ t → (Collatz.iter s n : ℝ) ≤ Λ_all * (Collatz.iter u n : ℝ))).card : ℝ) /
        (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).card : ℝ) ≤
        badProbAll g₀ Λ_all (X : ℝ) 0 (fun _ => 1) := by
      have heq : (((((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).filter
            (fun n => B_all g₀ Λ_all (X : ℝ) n)).card : ℝ) /
          (((Finset.Ico X (2 * X)).filter (fun n => n % 2 = 1)).card : ℝ)) =
          badProbAll g₀ Λ_all (X : ℝ) 0 (fun _ => 1) := by
        unfold badProbAll modelWeight M_per; rw [hdom_eq, hodd_eq]
        simp only [pow_zero, Nat.div_one, mul_one, one_div]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [← heq]; exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_bad) (Nat.cast_nonneg _)
    have h1 := hbuck g₀ hg₀_ge2 hg_small Λ_all hΛ (bucketIdx g₀ (X : ℝ)) (X : ℝ) hX_pos le_rfl 0 (Nat.zero_le _)
      (fun _ => 1) (fun _ => by norm_num) (by simp)
    rw [max_eq_right hlogX_nn] at h1
    -- Catch #3-C: `16 * min X (Λ^(2/3)) / Λ + 3 * j_all(X) / Λ^(1/3) ≤ 24 * (log (log (X + 4)) + 1) / Λ^(1/3)`!
    have hB3 : Λ_all ^ ((2 : ℝ) / 3) * Λ_all ^ ((1 : ℝ) / 3) = Λ_all := by rw [← Real.rpow_add hΛpos]; norm_num
    have hmin_bd : 16 * min (X : ℝ) (Λ_all ^ ((2 : ℝ) / 3)) / Λ_all ≤ 16 / Λ_all ^ ((1 : ℝ) / 3) := by
      calc _ ≤ 16 * Λ_all ^ ((2 : ℝ) / 3) / Λ_all :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hΛpos.le
        _ = 16 * Λ_all ^ ((2 : ℝ) / 3) / (Λ_all ^ ((2 : ℝ) / 3) * Λ_all ^ ((1 : ℝ) / 3)) := by rw [hB3]
        _ = 16 / Λ_all ^ ((1 : ℝ) / 3) := by
            field_simp [(by positivity : Λ_all ^ ((2 : ℝ) / 3) ≠ 0), (by positivity : Λ_all ^ ((1 : ℝ) / 3) ≠ 0)]
    have hj_bd : 3 * (j_all_w273 Λ_all (X : ℝ) : ℝ) ≤ 20 * Real.log (Real.log ((X : ℝ) + 4)) + 3 := by
      unfold j_all_w273; split_ifs with hXs
      · simp; linarith
      · push Not at hXs
        have hlog2017 : (3 / 20 : ℝ) ≤ Real.log (20 / 17 : ℝ) := by
          have hexp : Real.exp (3 / 20 : ℝ) ≤ 20 / 17 := by
            have h := Real.exp_bound (x := (3 / 20 : ℝ)) (n := 3) (by norm_num) (by norm_num)
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
            simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
              Nat.factorial_two, Nat.cast_ofNat, Nat.succ_eq_add_one, Nat.cast_add, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 20)] at h
            have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
            rw [h3] at h
            have hle := (le_abs_self _).trans h
            linarith
          have h := Real.log_le_log (Real.exp_pos _) hexp; rwa [Real.log_exp] at h
        have hLZs_ge4 : (4 : ℝ) ≤ log2 (Λ_all ^ ((2 : ℝ) / 3)) := by
          unfold log2; rw [Real.log_rpow hΛpos]
          have h64 : (6 : ℝ) * Real.log 2 ≤ Real.log Λ_all := by
            have h := Real.log_le_log (by norm_num) hΛ
            rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow] at h; push_cast at h; exact h
          rw [le_div_iff₀ (Real.log_pos (by norm_num))]; linarith
        have hrat_le : log2 (X : ℝ) / log2 (Λ_all ^ ((2 : ℝ) / 3)) ≤ Real.log ((X : ℝ) + 4) := by
          have hl2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
          have hlogX_le : Real.log (X : ℝ) ≤ Real.log ((X : ℝ) + 4) := Real.log_le_log hX_pos (by linarith)
          have h1 : log2 (X : ℝ) / log2 (Λ_all ^ ((2 : ℝ) / 3)) ≤ log2 (X : ℝ) / 4 :=
            div_le_div_of_nonneg_left hlogX_nn (by norm_num) hLZs_ge4
          have h2 : log2 (X : ℝ) / 4 ≤ Real.log (X : ℝ) := by
            unfold log2; rw [div_div, div_le_iff₀ (by positivity)]
            nlinarith [Real.log_nonneg hX_ge1]
          linarith
        have hlog_rat : Real.log (log2 (X : ℝ) / log2 (Λ_all ^ ((2 : ℝ) / 3))) ≤ Real.log (Real.log ((X : ℝ) + 4)) := by
          have hLX_gt : log2 (Λ_all ^ ((2 : ℝ) / 3)) < log2 (X : ℝ) := by
            unfold log2; exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) hXs) (Real.log_pos (by norm_num))
          exact Real.log_le_log (div_pos (by linarith) (by linarith)) hrat_le
        have hfl_le : (Nat.floor (Real.log (log2 (X : ℝ) / log2 (Λ_all ^ ((2 : ℝ) / 3))) / Real.log (20 / 17 : ℝ)) : ℝ) ≤
            (20 / 3 : ℝ) * Real.log (Real.log ((X : ℝ) + 4)) := by
          have h1 : Real.log (log2 (X : ℝ) / log2 (Λ_all ^ ((2 : ℝ) / 3))) / Real.log (20 / 17 : ℝ) ≤
              Real.log (Real.log ((X : ℝ) + 4)) / (3 / 20 : ℝ) := by
            calc _ ≤ Real.log (Real.log ((X : ℝ) + 4)) / Real.log (20 / 17 : ℝ) :=
                  div_le_div_of_nonneg_right hlog_rat (by linarith)
              _ ≤ Real.log (Real.log ((X : ℝ) + 4)) / (3 / 20 : ℝ) :=
                  div_le_div_of_nonneg_left hloglogX4_nn (by norm_num) hlog2017
          have hnn : 0 ≤ Real.log (log2 (X : ℝ) / log2 (Λ_all ^ ((2 : ℝ) / 3))) / Real.log (20 / 17 : ℝ) := by
            have hLX_gt : log2 (Λ_all ^ ((2 : ℝ) / 3)) < log2 (X : ℝ) := by
              unfold log2; exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) hXs) (Real.log_pos (by norm_num))
            exact div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr hLX_gt.le)) (by linarith)
          exact (Nat.floor_le hnn).trans (h1.trans (by ring_nf; exact le_rfl))
        push_cast; linarith
    have hcomb_B : 16 * min (X : ℝ) (Λ_all ^ ((2 : ℝ) / 3)) / Λ_all +
        3 * (j_all_w273 Λ_all (X : ℝ) : ℝ) / Λ_all ^ ((1 : ℝ) / 3) ≤
        24 * (Real.log (Real.log ((X : ℝ) + 4)) + 1) / Λ_all ^ ((1 : ℝ) / 3) := by
      have h1 : 16 / Λ_all ^ ((1 : ℝ) / 3) + 3 * (j_all_w273 Λ_all (X : ℝ) : ℝ) / Λ_all ^ ((1 : ℝ) / 3) =
          (16 + 3 * (j_all_w273 Λ_all (X : ℝ) : ℝ)) / Λ_all ^ ((1 : ℝ) / 3) := by ring
      have h2 : 16 + 3 * (j_all_w273 Λ_all (X : ℝ) : ℝ) ≤ 24 * (Real.log (Real.log ((X : ℝ) + 4)) + 1) := by linarith
      calc _ ≤ 16 / Λ_all ^ ((1 : ℝ) / 3) + 3 * (j_all_w273 Λ_all (X : ℝ) : ℝ) / Λ_all ^ ((1 : ℝ) / 3) := add_le_add hmin_bd le_rfl
        _ = (16 + 3 * (j_all_w273 Λ_all (X : ℝ) : ℝ)) / Λ_all ^ ((1 : ℝ) / 3) := h1
        _ ≤ 24 * (Real.log (Real.log ((X : ℝ) + 4)) + 1) / Λ_all ^ ((1 : ℝ) / 3) := div_le_div_of_nonneg_right h2 (by positivity)
    have hgeom : ∑ j ∈ Finset.range (bucketIdx g₀ (X : ℝ)), q ^ j ≤ (1 - q)⁻¹ := by
      rw [geom_sum_eq hq1.ne, show (q ^ bucketIdx g₀ (X : ℝ) - 1) / (q - 1) = (1 - q ^ bucketIdx g₀ (X : ℝ)) / (1 - q) by
        rw [← neg_div_neg_eq, neg_sub, neg_sub], div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) (by linarith [show (0 : ℝ) ≤ q ^ bucketIdx g₀ (X : ℝ) by positivity])
    have hL0_ge : (1 / 2 : ℝ) * Real.log (g₀ : ℝ) ≤ log2 ((g₀ : ℝ) / 2) := by
      have hg_pos : (0 : ℝ) < (g₀ : ℝ) / 2 := by
        have hgR : (2 : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast hg₀_ge2
        linarith
      have hg_ge4 : (4 : ℝ) ≤ (g₀ : ℝ) := by
        have h2 : (2 : ℝ) ≤ (g₀ : ℝ) / 2 := by
          rw [← two_rpow_log2 hg_pos]; exact (by norm_num : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ)).le.trans (pow_le_rpow_two_of_le (by linarith))
        linarith
      have hsq : Real.sqrt (g₀ : ℝ) ≤ (g₀ : ℝ) / 2 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have hlog_half : (1 / 2 : ℝ) * Real.log (g₀ : ℝ) ≤ Real.log ((g₀ : ℝ) / 2) := by
        have h := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hsq; rw [Real.log_sqrt (by linarith)] at h; linarith
      have hl2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      unfold log2
      calc (1 / 2 : ℝ) * Real.log (g₀ : ℝ) ≤ Real.log ((g₀ : ℝ) / 2) := hlog_half
        _ = Real.log ((g₀ : ℝ) / 2) / 1 := (div_one _).symm
        _ ≤ Real.log ((g₀ : ℝ) / 2) / Real.log 2 := div_le_div_of_nonneg_left (by linarith) (Real.log_pos (by norm_num)) hl2_lt1.le
    have hlogg_ge4 : (4 : ℝ) ≤ Real.log (g₀ : ℝ) := by
      have h1 : (100000 : ℝ) * Real.log 2 ≤ Real.log ((g₀ : ℝ) / 2) := by
        unfold log2 at hg_small; exact (le_div_iff₀ (Real.log_pos (by norm_num))).mp hg_small
      rw [Real.log_div (by exact_mod_cast (by omega : g₀ ≠ 0) : (g₀ : ℝ) ≠ 0) (by norm_num)] at h1
      linarith [Real.log_two_gt_d9]
    have hlogL0_ge_half : (1 / 2 : ℝ) * Real.log (Real.log (g₀ : ℝ)) ≤ Real.log (log2 ((g₀ : ℝ) / 2)) := by
      have h1 : Real.sqrt (Real.log (g₀ : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (g₀ : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have h2 := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) (h1.trans hL0_ge)
      rw [Real.log_sqrt (by linarith)] at h2; linarith
    have hexp_le : Real.exp (-c_step * (Real.log (log2 ((g₀ : ℝ) / 2))) ^ 2) ≤
        Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq := pow_le_pow_left₀ (by positivity) hlogL0_ge_half 2
      dsimp only [c₁]; nlinarith
    have hterm_qp : (C_step * Real.exp (-c_step * (Real.log (log2 ((g₀ : ℝ) / 2))) ^ 2)) *
          ∑ j ∈ Finset.range (bucketIdx g₀ (X : ℝ)), q ^ j ≤
        C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by
      calc _ ≤ (C_step * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2)) * (1 - q)⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hC_step.le) hgeom
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = (C_step / (1 - q)) * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) := by ring
        _ ≤ C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    linarith

private lemma dyadic_to_prefix_cutoff_w273 (P : ℕ → Prop) [DecidablePred P] (W₀ : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ Z : ℕ,
      (∀ W : ℕ, W₀ ≤ W → W ≤ Z → (((Finset.Ico W (2 * W)).filter P).card : ℝ) ≤ δ * (W : ℝ)) →
      (((Finset.Icc 1 Z).filter P).card : ℝ) ≤ (W₀ : ℝ) + 2 * δ * (Z : ℝ) := by
  intro Z; induction Z using Nat.strong_induction_on with
  | ind Z ih =>
    intro hdy
    by_cases hZ0 : Z = 0
    · subst hZ0; simp only [show Finset.Icc 1 0 = ∅ by decide, Finset.filter_empty, Finset.card_empty,
        Nat.cast_zero, mul_zero, add_zero]; positivity
    by_cases hZlt : Z < W₀
    · have h1 : ((Finset.Icc 1 Z).filter P).card ≤ Z :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
      have h2 : (((Finset.Icc 1 Z).filter P).card : ℝ) ≤ (W₀ : ℝ) := by exact_mod_cast (le_trans h1 hZlt.le)
      linarith [show 0 ≤ 2 * δ * (Z : ℝ) by positivity]
    · set W : ℕ := Z / 2 + 1
      by_cases hW_ge : W₀ ≤ W
      · have hcov : (Finset.Icc 1 Z).filter P ⊆
            ((Finset.Icc 1 (W - 1)).filter P) ∪ ((Finset.Ico W (2 * W)).filter P) := by
          intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hn ⊢
          by_cases hlt : n < W
          · exact Or.inl ⟨⟨hn.1.1, by omega⟩, hn.2⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hn.2⟩
        have hcard : (((Finset.Icc 1 Z).filter P).card : ℝ) ≤
            (((Finset.Icc 1 (W - 1)).filter P).card : ℝ) + (((Finset.Ico W (2 * W)).filter P).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hih := ih (W - 1) (by omega) fun V hV1 hV2 => hdy V hV1 (by omega)
        have htop := hdy W hW_ge (by omega)
        have hsumW : 2 * ((W - 1 : ℕ) : ℝ) + (W : ℝ) ≤ 2 * (Z : ℝ) := by
          exact_mod_cast (show 2 * (W - 1) + W ≤ 2 * Z by omega)
        nlinarith
      · have hcov : (Finset.Icc 1 Z).filter P ⊆
            ((Finset.Icc 1 (W₀ - 1)).filter P) ∪ ((Finset.Ico W₀ (2 * W₀)).filter P) := by
          intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hn ⊢
          by_cases hlt : n < W₀
          · exact Or.inl ⟨⟨hn.1.1, by omega⟩, hn.2⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hn.2⟩
        have hcard : (((Finset.Icc 1 Z).filter P).card : ℝ) ≤
            (((Finset.Icc 1 (W₀ - 1)).filter P).card : ℝ) + (((Finset.Ico W₀ (2 * W₀)).filter P).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hlo : (((Finset.Icc 1 (W₀ - 1)).filter P).card : ℝ) ≤ (W₀ : ℝ) := by
          exact_mod_cast ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega) :
            ((Finset.Icc 1 (W₀ - 1)).filter P).card ≤ W₀)
        have hhi := hdy W₀ le_rfl (by omega)
        have hW0_le_Z : (W₀ : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (show W₀ ≤ Z by omega)
        nlinarith

private lemma tendsto_log2_nat_add_one_div_w273 :
    Filter.Tendsto (fun N : ℕ => ((Nat.log 2 N + 1 : ℕ) : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
  have hbd : ∀ N : ℕ, 2 ≤ N → ((Nat.log 2 N + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (2 * Real.sqrt (N : ℝ)) / (N : ℝ) := by
    intro N hN; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    have h2pow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hl : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      have h2 := Real.log_le_log (by positivity) h2pow; rw [Real.log_pow] at h2
      exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr h2
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (N : ℝ) / 2 by positivity)
    rw [Real.log_div (Real.sqrt_pos.mpr hNp).ne' (by norm_num), Real.log_sqrt (Nat.cast_nonneg N)] at h1
    have hl2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hl2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlogN_le : Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) - 2 + 2 * Real.log 2 := by linarith
    have hdiv2 := div_le_div_of_nonneg_right hlogN_le (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    have hsq2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
    have h12 : (Real.sqrt (N : ℝ) - 2 + 2 * Real.log 2) / Real.log 2 + 1 ≤ 2 * Real.sqrt (N : ℝ) := by
      rw [← le_sub_iff_add_le, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]; nlinarith
    push_cast; linarith
  have ht_sq : Filter.Tendsto (fun N : ℕ => (2 * Real.sqrt (N : ℝ)) / (N : ℝ)) Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop |>.const_mul 2 |>.trans (by simp))
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_eq_rpow, mul_div_assoc]; congr 1
    conv_rhs => rw [div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNp]
    congr 1; norm_num
  exact squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun _ _ => by positivity⟩)
    (Filter.eventually_atTop.mpr ⟨2, hbd⟩) ht_sq

private lemma prefix_all_bad_from_odd_w273 (Pbad : ℕ → Prop) [DecidablePred Pbad]
    (W₀ N : ℕ) {γ : ℝ} (_hγ : 0 < γ)
    (hodd_pref : ∀ Z : ℕ, Z ≤ N →
      (((Finset.Icc 1 Z).filter (fun m => m % 2 = 1 ∧ Pbad m)).card : ℝ) ≤ (W₀ : ℝ) + (γ / 8) * (Z : ℝ))
    (h2_shift : ∀ (e m : ℕ), 1 ≤ m → m % 2 = 1 → Pbad (2 ^ e * m) → Pbad m) :
    (((Finset.Icc 1 N).filter Pbad).card : ℝ) ≤
      (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) + (γ / 4) * (N : ℝ) := by
  let fib : ℕ → Finset ℕ := fun e =>
    ((Finset.Icc 1 (N / 2 ^ e)).filter (fun m => m % 2 = 1 ∧ Pbad m)).image (fun m => 2 ^ e * m)
  have hcov : (Finset.Icc 1 N).filter Pbad ⊆ (Finset.range (Nat.log 2 N + 1)).biUnion fib := by
    intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, hBn⟩
    set e : ℕ := n.factorization 2
    set m : ℕ := n / 2 ^ e
    have h2dvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
    have hm : 2 ^ e * m = n := Nat.mul_div_cancel' h2dvd
    have hm_odd : m % 2 = 1 := by
      have hndvd : ¬ 2 ∣ m := fun h2m => by
        have hpow : 2 ^ (e + 1) ∣ n := by rw [← hm, pow_succ]; rcases h2m with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩
        have hle : e + 1 ≤ n.factorization 2 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hpow
        dsimp only [e] at hle; omega
      omega
    have h2le : 2 ^ e ≤ N := le_trans (Nat.le_of_dvd (by omega) h2dvd) hnN
    have he_lt : e < Nat.log 2 N + 1 := Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) h2le)
    have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) h2dvd) (by positivity)
    have hm_le : m ≤ N / 2 ^ e := by rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]; exact hm.le.trans hnN
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_range.mpr he_lt, Finset.mem_image.mpr
      ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_odd,
        h2_shift e m hm_pos hm_odd (hm.symm ▸ hBn)⟩, hm⟩⟩
  have hcard_le : (((Finset.Icc 1 N).filter Pbad).card : ℝ) ≤
      ∑ e ∈ Finset.range (Nat.log 2 N + 1), ((fib e).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hfib_le : ∀ e ∈ Finset.range (Nat.log 2 N + 1),
      ((fib e).card : ℝ) ≤ (W₀ : ℝ) + (γ / 8) * (N : ℝ) * (2 : ℝ)⁻¹ ^ e := fun e _ => by
    have h1 : ((fib e).card : ℝ) ≤ (((Finset.Icc 1 (N / 2 ^ e)).filter (fun m => m % 2 = 1 ∧ Pbad m)).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    have h2 := hodd_pref (N / 2 ^ e) (Nat.div_le_self N (2 ^ e))
    have hdiv : ((N / 2 ^ e : ℕ) : ℝ) ≤ (N : ℝ) / ((2 ^ e : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self N (2 ^ e)
    calc ((fib e).card : ℝ) ≤ (W₀ : ℝ) + (γ / 8) * ((N / 2 ^ e : ℕ) : ℝ) := h1.trans h2
      _ ≤ (W₀ : ℝ) + (γ / 8) * ((N : ℝ) / ((2 ^ e : ℕ) : ℝ)) := by nlinarith
      _ = (W₀ : ℝ) + (γ / 8) * (N : ℝ) * (2 : ℝ)⁻¹ ^ e := by push_cast; rw [inv_pow, div_eq_mul_inv]; ring
  have hgeom : ∑ e ∈ Finset.range (Nat.log 2 N + 1), (2 : ℝ)⁻¹ ^ e ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
    have hrew : ((2 : ℝ)⁻¹ ^ (Nat.log 2 N + 1) - 1) / ((2 : ℝ)⁻¹ - 1) = 2 * (1 - (2 : ℝ)⁻¹ ^ (Nat.log 2 N + 1)) := by ring
    rw [hrew]; linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (Nat.log 2 N + 1) by positivity]
  calc (((Finset.Icc 1 N).filter Pbad).card : ℝ)
      ≤ ∑ e ∈ Finset.range (Nat.log 2 N + 1), ((W₀ : ℝ) + (γ / 8) * (N : ℝ) * (2 : ℝ)⁻¹ ^ e) :=
        hcard_le.trans (Finset.sum_le_sum hfib_le)
    _ = (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) +
          ((γ / 8) * (N : ℝ)) * ∑ e ∈ Finset.range (Nat.log 2 N + 1), (2 : ℝ)⁻¹ ^ e := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]; ring
    _ ≤ (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) + ((γ / 8) * (N : ℝ)) * 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ = (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) + (γ / 4) * (N : ℝ) := by ring

/-- **Pillar 1, Theorem 1 (`theorem_unconditional_all_pass_maximal_drawup`).**
FIRST-EVER KERNEL-VERIFIED SHARP ALL-PASS `(ln n) * g(n)` MAXIMAL DRAW-UP LAW directly on frozen
`Collatz.iter` (Wave 269C Thm 1B + Wave 270D Repairs + Wave 272D Axis 3):
For EVERY `f g : ℕ → ℝ` tending to `+∞`, the set of `n : ℕ` for which there exists `t : ℕ` with
`(Collatz.iter t n : ℝ) ≤ f n` AND `∀ u s, u ≤ s → s ≤ t → (Collatz.iter s n : ℝ) ≤ (Real.log n * g n) * (Collatz.iter u n : ℝ)`
has natural density `1`! -/
theorem theorem_unconditional_all_pass_maximal_drawup
    (f g : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n : ℕ =>
          ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ f n ∧
            ∀ u s, u ≤ s → s ≤ t →
              (Collatz.iter s n : ℝ) ≤ (Real.log (n : ℝ) * g n) * (Collatz.iter u n : ℝ))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hdy⟩ := theorem_unconditional_all_pass_drawup_dyadic
  rw [Metric.tendsto_atTop]
  intro γ hγ
  -- Pick `g₀ ≥ 3` with `C₁ * exp(-c₁ * (log (log g₀))^2) < γ / 96`.
  have hg0_ex : ∃ g₀ : ℕ, 3 ≤ g₀ ∧ C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) < γ / 96 := by
    have ht1 : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have ht2 : Filter.Tendsto (fun n : ℕ => C₁ * Real.exp (-c₁ * (Real.log (Real.log (n : ℝ))) ^ 2))
        Filter.atTop (nhds 0) := by
      have hneg := Filter.Tendsto.const_mul_atTop_of_neg (show -c₁ < 0 by linarith)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ht1)
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul C₁
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht2 (γ / 96) (by positivity)
    refine ⟨max 3 N, le_max_left _ _, ?_⟩
    have hn1 := hN (max 3 N) (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hn1
  obtain ⟨g₀, hg₀, hg₀_bd⟩ := hg0_ex
  set M_g : ℝ := max 2 (24 / (Real.log 2 * (γ / 96)) + 1)
  have hMg_ge2 : 2 ≤ M_g := le_max_left _ _
  have hMg_pos : 0 < M_g := by linarith
  have hMg_bd : 24 / (M_g * Real.log 2) < γ / 96 := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 24 / (Real.log 2 * (γ / 96)) < M_g := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [div_lt_iff₀ (by positivity)] at h1 ⊢
    linarith [show M_g * (Real.log 2 * (γ / 96)) = γ / 96 * (M_g * Real.log 2) by ring]
  -- Pick `W₀ ≥ 4` so for all `W ≥ W₀`: `64 ≤ M_g * log W` and `24 * (log (log (W + 4)) + 1) / (M_g * log W)^(1/3) < γ / 96`.
  have hW0_ex : ∃ W₀ : ℕ, 4 ≤ W₀ ∧ ∀ W : ℕ, W₀ ≤ W →
      64 ≤ M_g * Real.log (W : ℝ) ∧
      24 * (Real.log (Real.log ((W : ℝ) + 4)) + 1) / (M_g * Real.log (W : ℝ)) ^ ((1 : ℝ) / 3) < γ / 96 := by
    have ht_zero : Filter.Tendsto
        (fun W : ℕ => 24 * (Real.log (Real.log ((W : ℝ) + 4)) + 1) / (M_g * Real.log (W : ℝ)) ^ ((1 : ℝ) / 3))
        Filter.atTop (nhds 0) := by
      have ht_dom : Filter.Tendsto (fun W : ℕ => 360 * (Real.log (W : ℝ)) ^ (-(1 / 6 : ℝ))) Filter.atTop (nhds 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 360
      refine squeeze_zero' ?_ ?_ ht_dom
      · filter_upwards [Filter.eventually_ge_atTop 4] with W hW
        have hW4 : (5 : ℝ) ≤ (W : ℝ) + 4 := by exact_mod_cast (by omega : 5 ≤ W + 4)
        have h1 : (1 : ℝ) < Real.log ((W : ℝ) + 4) := lt_of_lt_of_le
          (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos _) (lt_trans Real.exp_one_lt_d9 (by norm_num)))
          (Real.log_le_log (by norm_num) hW4)
        have hll : 0 ≤ Real.log (Real.log ((W : ℝ) + 4)) := Real.log_nonneg h1.le
        have hlw : 0 < Real.log (W : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < W))
        positivity
      · filter_upwards [Filter.eventually_ge_atTop 4] with W hW
        set x : ℝ := Real.log (W : ℝ)
        have hx1 : (1 : ℝ) ≤ x := by
          have h := Real.log_le_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4)).le
          rw [Real.log_exp] at h
          exact h.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hW))
        have hx_pos : 0 < x := by linarith
        have hW4_le : (W : ℝ) + 4 ≤ (W : ℝ) ^ (2 : ℕ) := by
          have hWR : (4 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
          nlinarith
        have hlogW4 : Real.log ((W : ℝ) + 4) ≤ 2 * x := by
          have h := Real.log_le_log (by positivity) hW4_le; rw [Real.log_pow] at h; push_cast at h; exact h
        have hll_le : Real.log (Real.log ((W : ℝ) + 4)) ≤ 12 * x ^ ((1 : ℝ) / 6) := by
          have h1 : Real.log (Real.log ((W : ℝ) + 4)) ≤ Real.log (2 * x) :=
            Real.log_le_log (Real.log_pos (by linarith [show (4 : ℝ) ≤ (W : ℝ) by exact_mod_cast hW])) hlogW4
          have h2 : Real.log (2 * x) ≤ 6 * (2 * x) ^ ((1 : ℝ) / 6) := by
            have h := Real.log_le_sub_one_of_pos (show 0 < (2 * x) ^ ((1 : ℝ) / 6) by positivity)
            rw [Real.log_rpow (by positivity)] at h; linarith
          have h2pow : (2 * x) ^ ((1 : ℝ) / 6) ≤ 2 * x ^ ((1 : ℝ) / 6) := by
            rw [Real.mul_rpow (by norm_num) hx_pos.le]
            have h26 : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 := by
              calc (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
            exact mul_le_mul_of_nonneg_right h26 (by positivity)
          linarith
        have h1_le : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 6) := Real.one_le_rpow hx1 (by norm_num)
        have hden : x ^ ((1 : ℝ) / 3) ≤ (M_g * x) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow hx_pos.le (by nlinarith) (by norm_num)
        calc 24 * (Real.log (Real.log ((W : ℝ) + 4)) + 1) / (M_g * x) ^ ((1 : ℝ) / 3)
            ≤ 24 * (13 * x ^ ((1 : ℝ) / 6)) / x ^ ((1 : ℝ) / 3) :=
              div_le_div₀ (by positivity) (by linarith) (by positivity) hden
          _ = 312 * x ^ (-(1 / 6 : ℝ)) := by
              rw [mul_div_assoc, show -(1 / 6 : ℝ) = (1 : ℝ) / 6 - (1 : ℝ) / 3 by norm_num,
                Real.rpow_sub hx_pos]; ring
          _ ≤ 360 * x ^ (-(1 / 6 : ℝ)) := by nlinarith [show 0 ≤ x ^ (-(1 / 6 : ℝ)) by positivity]
    obtain ⟨W₁, hW₁⟩ := Metric.tendsto_atTop.mp ht_zero (γ / 96) (by positivity)
    obtain ⟨W₂, hW₂⟩ := Filter.eventually_atTop.mp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop (32 : ℝ)))
    refine ⟨max 4 (max W₁ W₂), le_max_left _ _, fun W hW => ?_⟩
    have hW4 : 4 ≤ W := le_trans (le_max_left _ _) hW
    have hW1' : W₁ ≤ W := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW
    have hW2' : W₂ ≤ W := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW
    have hlog32 : 32 ≤ Real.log (W : ℝ) := hW₂ W hW2'
    refine ⟨by nlinarith, ?_⟩
    have hd := hW₁ W hW1'
    have hW5 : (5 : ℝ) ≤ (W : ℝ) + 4 := by exact_mod_cast (by omega : 5 ≤ W + 4)
    have h1 : (1 : ℝ) < Real.log ((W : ℝ) + 4) := lt_of_lt_of_le
      (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos _) (lt_trans Real.exp_one_lt_d9 (by norm_num)))
      (Real.log_le_log (by norm_num) hW5)
    have hnn : 0 ≤ 24 * (Real.log (Real.log ((W : ℝ) + 4)) + 1) / (M_g * Real.log (W : ℝ)) ^ ((1 : ℝ) / 3) := by
      have : 0 ≤ Real.log (Real.log ((W : ℝ) + 4)) := Real.log_nonneg h1.le
      positivity
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
  obtain ⟨W₀, hW₀_4, hW₀_spec⟩ := hW0_ex
  obtain ⟨Nf, hNf⟩ := Filter.eventually_atTop.mp (hf.eventually (Filter.eventually_ge_atTop (g₀ : ℝ)))
  obtain ⟨Ng, hNg⟩ := Filter.eventually_atTop.mp (hg.eventually (Filter.eventually_ge_atTop M_g))
  set N_cut : ℕ := max 2 (max Nf Ng)
  -- Pick `N₁` so `(N_cut + W₀ * (log2 N + 1)) / N < γ / 2`.
  have hN1_ex : ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
      ((N_cut : ℝ) + (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) / (N : ℝ) < γ / 2 := by
    have ht : Filter.Tendsto (fun N : ℕ => ((N_cut : ℝ) + (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) / (N : ℝ))
        Filter.atTop (nhds 0) := by
      have hrew : (fun N : ℕ => ((N_cut : ℝ) + (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) / (N : ℝ)) =
          fun N : ℕ => (N_cut : ℝ) * (N : ℝ)⁻¹ + (W₀ : ℝ) * (((Nat.log 2 N + 1 : ℕ) : ℝ) / (N : ℝ)) := by ext N; ring
      rw [hrew]
      have h1 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (N_cut : ℝ)
      have h2 := tendsto_log2_nat_add_one_div_w273.const_mul (W₀ : ℝ)
      simpa using h1.add h2
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ht (γ / 2) (by positivity)
    refine ⟨max 1 N₁, le_max_left _ _, fun N hN => ?_⟩
    have h := hN₁ N (le_trans (le_max_right _ _) hN)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  obtain ⟨N₁, hN₁_1, hN₁_bd⟩ := hN1_ex
  refine ⟨N₁, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans hN₁_1 hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let Pbad : ℕ → Prop := fun n => ¬ ∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧
    ∀ u s, u ≤ s → s ≤ t → (Collatz.iter s n : ℝ) ≤ (M_g * Real.log (n : ℝ)) * (Collatz.iter u n : ℝ)
  have hdy_odd : ∀ W : ℕ, W₀ ≤ W →
      (((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1 ∧ Pbad n)).card : ℝ) ≤ (γ / 16) * (W : ℝ) := by
    intro W hW
    have ⟨hΛ64, hB_bd⟩ := hW₀_spec W hW
    have hW1 : 1 ≤ W := by omega
    have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
    have hdyW := hdy W g₀ hW1 hg₀ (M_g * Real.log (W : ℝ)) hΛ64
    have hsub : (Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1 ∧ Pbad n) ⊆
        (Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1 ∧
          ¬ ∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧
            ∀ u s, u ≤ s → s ≤ t → (Collatz.iter s n : ℝ) ≤ (M_g * Real.log (W : ℝ)) * (Collatz.iter u n : ℝ)) := by
      intro n hn; simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
      refine ⟨hn.1, hn.2.1, fun h => hn.2.2 ?_⟩
      rcases h with ⟨t, ht, hdu⟩
      refine ⟨t, ht, fun u s hus hs => (hdu u s hus hs).trans ?_⟩
      have hlog_le : Real.log (W : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hWpos (by exact_mod_cast hn.1.1)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hMg_pos.le) (Nat.cast_nonneg _)
    have hodd_le_W : (((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1)).card : ℝ) ≤ (W : ℝ) := by
      have h1 : ((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1)).card ≤ (Finset.Ico W (2 * W)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Ico] at h1; exact_mod_cast (by omega : _ ≤ W)
    have hlog2_eq : 24 * log2 (W : ℝ) / (M_g * Real.log (W : ℝ)) = 24 / (M_g * Real.log 2) := by
      have hlw : Real.log (W : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < W))).ne'
      unfold log2; field_simp [hlw, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', hMg_pos.ne']
    have hfrac_lt : 24 * log2 (W : ℝ) / (M_g * Real.log (W : ℝ)) +
        24 * (Real.log (Real.log ((W : ℝ) + 4)) + 1) / (M_g * Real.log (W : ℝ)) ^ ((1 : ℝ) / 3) +
        C₁ * Real.exp (-c₁ * (Real.log (Real.log (g₀ : ℝ))) ^ 2) < γ / 16 := by
      rw [hlog2_eq]; linarith
    by_cases h0 : ((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1)).card = 0
    · have hempty : ((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1 ∧ Pbad n)).card = 0 := by
        have hsub0 : (Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1 ∧ Pbad n) ⊆
            (Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1) := fun n hn => by
          simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
        exact Nat.eq_zero_of_le_zero (h0 ▸ Finset.card_le_card hsub0)
      rw [hempty, Nat.cast_zero]; positivity
    · have hpos_c : (0 : ℝ) < (((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1)).card : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      have hcard_sub : (((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1 ∧ Pbad n)).card : ℝ) ≤
          (((Finset.Ico W (2 * W)).filter (fun n => n % 2 = 1 ∧
            ¬ ∃ t : ℕ, Collatz.iter t n ≤ g₀ ∧
              ∀ u s, u ≤ s → s ≤ t → (Collatz.iter s n : ℝ) ≤ (M_g * Real.log (W : ℝ)) * (Collatz.iter u n : ℝ))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hdiv := (div_le_iff₀ hpos_c).mp ((div_le_div_of_nonneg_right hcard_sub hpos_c.le).trans (hdyW.trans hfrac_lt.le))
      exact hdiv.trans (mul_le_mul_of_nonneg_left hodd_le_W (by positivity))
  have hodd_pref : ∀ Z : ℕ, Z ≤ N →
      (((Finset.Icc 1 Z).filter (fun m => m % 2 = 1 ∧ Pbad m)).card : ℝ) ≤ (W₀ : ℝ) + (γ / 8) * (Z : ℝ) := fun Z _ => by
    have h1 := dyadic_to_prefix_cutoff_w273 (fun m => m % 2 = 1 ∧ Pbad m) W₀ (by positivity : 0 ≤ γ / 16) Z
      (fun W hW _ => hdy_odd W hW)
    linarith [show 2 * (γ / 16) * (Z : ℝ) = (γ / 8) * (Z : ℝ) by ring]
  have h2_shift : ∀ (e m : ℕ), 1 ≤ m → m % 2 = 1 → Pbad (2 ^ e * m) → Pbad m := by
    intro e m hm1 _ hbad
    by_cases hm_eq1 : m = 1
    · subst hm_eq1; intro h; rcases h with ⟨t, _, hdu⟩
      have h0 := hdu 0 0 le_rfl (Nat.zero_le t)
      simp only [Collatz.iter, Nat.cast_one, Real.log_one, mul_zero, zero_mul] at h0; linarith
    · intro hgood; apply hbad
      rcases hgood with ⟨t, ht_low, ht_du⟩
      have hΛ1 : (1 : ℝ) ≤ M_g * Real.log (m : ℝ) := by
        have hlm : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ m))
        have hl2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
        nlinarith
      have hlog_mono : M_g * Real.log (m : ℝ) ≤ M_g * Real.log ((2 ^ e * m : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (by omega : 0 < m))
          (by exact_mod_cast Nat.le_mul_of_pos_left m (by positivity : 0 < 2 ^ e))) hMg_pos.le
      refine ⟨e + t, ?_, ?_⟩
      · rw [collatz_iter_add_w260, collatz_iter_two_pow_mul_w273]; exact ht_low
      · intro u s hus hs
        by_cases hse : s ≤ e
        · rw [collatz_iter_halves_eq_w273 e m s hse, collatz_iter_halves_eq_w273 e m u (by omega)]
          have hle : ((2 ^ (e - s) * m : ℕ) : ℝ) ≤ ((2 ^ (e - u) * m : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num) (by omega))
          nlinarith [Nat.cast_nonneg (α := ℝ) (2 ^ (e - u) * m)]
        · by_cases hue : e ≤ u
          · have hu_rem : u = e + (u - e) := by omega
            have hs_rem : s = e + (s - e) := by omega
            rw [hu_rem, hs_rem, collatz_iter_add_w260, collatz_iter_add_w260, collatz_iter_two_pow_mul_w273]
            exact (ht_du (u - e) (s - e) (by omega) (by omega)).trans
              (mul_le_mul_of_nonneg_right hlog_mono (Nat.cast_nonneg _))
          · have hs_rem : s = e + (s - e) := by omega
            rw [hs_rem, collatz_iter_add_w260, collatz_iter_two_pow_mul_w273,
              collatz_iter_halves_eq_w273 e m u (by omega)]
            have hm_le_u : (m : ℝ) ≤ ((2 ^ (e - u) * m : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_mul_of_pos_left m (by positivity : 0 < 2 ^ (e - u))
            have h0 := ht_du 0 (s - e) (Nat.zero_le _) (by omega)
            simp only [Collatz.iter] at h0
            exact h0.trans (mul_le_mul hlog_mono hm_le_u (Nat.cast_nonneg m) (by linarith))
  have hPbad_card := prefix_all_bad_from_odd_w273 Pbad W₀ N hγ hodd_pref h2_shift
  let Target : ℕ → Prop := fun n => ∃ t : ℕ, (Collatz.iter t n : ℝ) ≤ f n ∧
    ∀ u s, u ≤ s → s ≤ t → (Collatz.iter s n : ℝ) ≤ (Real.log (n : ℝ) * g n) * (Collatz.iter u n : ℝ)
  have hcomp : ((Finset.Icc 1 N).filter Target).card + ((Finset.Icc 1 N).filter (fun n => ¬ Target n)).card = N := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N) (p := Target)
    rw [Nat.card_Icc] at h; omega
  have hcov_notT : (Finset.Icc 1 N).filter (fun n => ¬ Target n) ⊆
      (Finset.Ico 1 N_cut) ∪ ((Finset.Icc 1 N).filter Pbad) := by
    intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hn ⊢
    by_cases hlt : n < N_cut
    · exact Or.inl ⟨hn.1.1, hlt⟩
    · right; refine ⟨hn.1, fun h => hn.2 ?_⟩
      rcases h with ⟨t, ht, hdu⟩
      have hfn : (g₀ : ℝ) ≤ f n := hNf n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (not_lt.mp hlt))
      have hgn : M_g ≤ g n := hNg n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (not_lt.mp hlt))
      have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn.1.1)
      refine ⟨t, (by exact_mod_cast ht : (Collatz.iter t n : ℝ) ≤ (g₀ : ℝ)).trans hfn, fun u s hus hs => ?_⟩
      exact (hdu u s hus hs).trans (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _))
  have hnotT_card : (((Finset.Icc 1 N).filter (fun n => ¬ Target n)).card : ℝ) ≤
      (N_cut : ℝ) + (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) + (γ / 4) * (N : ℝ) := by
    have h1 : (((Finset.Icc 1 N).filter (fun n => ¬ Target n)).card : ℝ) ≤
        ((Finset.Ico 1 N_cut).card : ℝ) + (((Finset.Icc 1 N).filter Pbad).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov_notT).trans (Finset.card_union_le _ _)
    have hI : ((Finset.Ico 1 N_cut).card : ℝ) ≤ (N_cut : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast (by omega : N_cut - 1 ≤ N_cut)
    linarith
  have hdist : |(((Finset.Icc 1 N).filter Target).card : ℝ) / (N : ℝ) - 1| =
      (((Finset.Icc 1 N).filter (fun n => ¬ Target n)).card : ℝ) / (N : ℝ) := by
    have hcompR : (((Finset.Icc 1 N).filter Target).card : ℝ) + (((Finset.Icc 1 N).filter (fun n => ¬ Target n)).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hcomp
    have hrew : (((Finset.Icc 1 N).filter Target).card : ℝ) / (N : ℝ) - 1 =
        -((((Finset.Icc 1 N).filter (fun n => ¬ Target n)).card : ℝ) / (N : ℝ)) := by
      field_simp [hNpos.ne']; linarith
    rw [hrew, abs_neg, abs_of_nonneg (by positivity)]
  rw [Real.dist_eq, hdist]
  have hdiv := div_le_div_of_nonneg_right hnotT_card hNpos.le
  have hcut := hN₁_bd N hN
  have hrew2 : ((N_cut : ℝ) + (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) + (γ / 4) * (N : ℝ)) / (N : ℝ) =
      ((N_cut : ℝ) + (W₀ : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) / (N : ℝ) + γ / 4 := by
    field_simp [hNpos.ne']
  rw [hrew2] at hdiv; linarith

/-! ### Part 1C: Finite-`Finset` Paley–Zygmund `1 / (505 * (C + 1))` Lower Bound Directly on `Collatz.iter` -/

private noncomputable def invDriftY_w273 {k : ℕ} (w : Fin k → ℕ) (j : ℕ) : ℝ :=
  (5 / 4 : ℝ) ^ chronSum w j / (5 / 3 : ℝ) ^ j

private lemma invDriftY_zero_w273 {k : ℕ} (w : Fin k → ℕ) : invDriftY_w273 w 0 = 1 := by
  unfold invDriftY_w273; rw [chronSum_zero_w273]; simp

private lemma invDriftY_snoc_succ_w273 {k : ℕ} (u : Fin k → ℕ) (a j : ℕ) (hj : j ≤ k) :
    invDriftY_w273 (Fin.snoc u a) (j + 1) = ((5 / 4 : ℝ) ^ (a + 1) / (5 / 3 : ℝ)) * invDriftY_w273 u j := by
  unfold invDriftY_w273; rw [chronSum_snoc_succ_w273 u a j hj, pow_add, pow_succ']; ring

private lemma sum_invDrift_step_le_one_w273 (A : ℕ) :
    ∑ a ∈ Finset.range A, ((2 : ℝ) ^ (a + 1))⁻¹ * ((5 / 4 : ℝ) ^ (a + 1) / (5 / 3 : ℝ)) ≤ 1 := by
  have h1 : ∀ a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ * ((5 / 4 : ℝ) ^ (a + 1) / (5 / 3 : ℝ)) =
      (3 / 8 : ℝ) * (5 / 8 : ℝ) ^ a := fun a => by
    rw [pow_succ', pow_succ', mul_inv, show (2 : ℝ)⁻¹ * ((2 : ℝ) ^ a)⁻¹ * (5 / 4 * (5 / 4) ^ a / (5 / 3)) =
      (3 / 8 : ℝ) * (((2 : ℝ) ^ a)⁻¹ * (5 / 4 : ℝ) ^ a) by ring,
      ← inv_pow, ← mul_pow, show (2 : ℝ)⁻¹ * (5 / 4 : ℝ) = 5 / 8 by norm_num]
  simp_rw [h1, ← Finset.mul_sum, geom_sum_eq (by norm_num : (5 / 8 : ℝ) ≠ 1)]
  have hsimp : (3 / 8 : ℝ) * (((5 / 8 : ℝ) ^ A - 1) / (5 / 8 - 1)) = 1 - (5 / 8 : ℝ) ^ A := by ring
  rw [hsimp]; linarith [show (0 : ℝ) ≤ (5 / 8 : ℝ) ^ A by positivity]

/-- Finite-`Finset` Doob maximal inequality for the inverse-drift supermartingale `Y_j = (5/4)^{S_j} / (5/3)^j`. -/
private lemma finite_doob_invDrift_box_w273 (k A : ℕ) (c lam : ℝ) (hc : 0 < c) (hlam : 0 < lam) :
    ∑ w ∈ (boxWords_w273 k A).filter (fun w => ∃ j ≤ k, lam < c * invDriftY_w273 w j),
      ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤ c / lam := by
  induction k generalizing c with
  | zero =>
    by_cases hhit : lam < c
    · exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
        (sum_boxWords_weight_le_one_w273 0 A)).trans ((one_le_div hlam).mpr hhit.le)
    · refine (Finset.sum_eq_zero fun w hw => False.elim ?_).le.trans (by positivity)
      obtain ⟨j, hj, hlt⟩ := (Finset.mem_filter.mp hw).2
      have hj0 : j = 0 := by omega
      subst hj0; rw [invDriftY_zero_w273, mul_one] at hlt; exact hhit hlt
  | succ k ih =>
    by_cases hhit : lam < c
    · exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
        (sum_boxWords_weight_le_one_w273 (k + 1) A)).trans ((one_le_div hlam).mpr hhit.le)
    · push Not at hhit
      rw [Finset.sum_filter, boxWords_snoc_sum_w273]
      have hstep : ∀ a ∈ Finset.range A,
          ∑ u ∈ boxWords_w273 k A,
            (if ∃ j ≤ k + 1, lam < c * invDriftY_w273 (Fin.snoc u a) j then
              ((2 : ℝ) ^ wordSum0 (Fin.snoc u a))⁻¹ else 0) ≤
          ((2 : ℝ) ^ (a + 1))⁻¹ * ((c * ((5 / 4 : ℝ) ^ (a + 1) / (5 / 3 : ℝ))) / lam) := by
        intro a _
        have hiff : ∀ u : Fin k → ℕ,
            (∃ j ≤ k + 1, lam < c * invDriftY_w273 (Fin.snoc u a) j) ↔
              (∃ j ≤ k, lam < (c * ((5 / 4 : ℝ) ^ (a + 1) / (5 / 3 : ℝ))) * invDriftY_w273 u j) := fun u => by
          constructor
          · rintro ⟨j, hj, hlt⟩; cases j with
            | zero => rw [invDriftY_zero_w273, mul_one] at hlt; linarith
            | succ j => rw [invDriftY_snoc_succ_w273 u a j (by omega), ← mul_assoc] at hlt; exact ⟨j, by omega, hlt⟩
          · rintro ⟨j, hj, hlt⟩; refine ⟨j + 1, by omega, ?_⟩
            rw [invDriftY_snoc_succ_w273 u a j hj, ← mul_assoc]; exact hlt
        have hrew : ∀ u : Fin k → ℕ,
            (if ∃ j ≤ k + 1, lam < c * invDriftY_w273 (Fin.snoc u a) j then
              ((2 : ℝ) ^ wordSum0 (Fin.snoc u a))⁻¹ else 0) =
            ((2 : ℝ) ^ (a + 1))⁻¹ *
              (if ∃ j ≤ k, lam < (c * ((5 / 4 : ℝ) ^ (a + 1) / (5 / 3 : ℝ))) * invDriftY_w273 u j then
                ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0) := fun u => by
          by_cases h : ∃ j ≤ k, lam < (c * ((5 / 4 : ℝ) ^ (a + 1) / (5 / 3 : ℝ))) * invDriftY_w273 u j
          · rw [ite_eq_left ((hiff u).mpr h), ite_eq_left h, wordSum0_fin_snoc, pow_add, mul_inv, mul_comm]
          · rw [ite_eq_right (mt (hiff u).mp h), ite_eq_right h, mul_zero]
        simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_filter]
        exact mul_le_mul_of_nonneg_left (ih (c * ((5 / 4 : ℝ) ^ (a + 1) / (5 / 3 : ℝ))) (by positivity)) (by positivity)
      calc _ ≤ ∑ a ∈ Finset.range A, ((2 : ℝ) ^ (a + 1))⁻¹ * ((c * ((5 / 4 : ℝ) ^ (a + 1) / (5 / 3 : ℝ))) / lam) :=
            Finset.sum_le_sum hstep
        _ = (c / lam) * ∑ a ∈ Finset.range A, ((2 : ℝ) ^ (a + 1))⁻¹ * ((5 / 4 : ℝ) ^ (a + 1) / (5 / 3 : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        _ ≤ (c / lam) * 1 := mul_le_mul_of_nonneg_left (sum_invDrift_step_le_one_w273 A) (by positivity)
        _ = c / lam := mul_one _

/-- 3-line pure `norm_num` consequence of `∀ j ≤ k, invDriftY_w273 w j ≤ N^(1/100)`:
simultaneously forces `wordSum0 w ≤ ⌊(3/4) * log2 N⌋` AND `∀ j ≤ k, N^(-1/4) ≤ chronMult w j`! -/
private lemma invDrift_implies_bounds_w273 {N k : ℕ} (hN : 1024 ≤ N) (hk : (k : ℝ) ≤ (1 / 4 : ℝ) * log2 (N : ℝ))
    {w : Fin k → ℕ} (hY : ∀ j ≤ k, invDriftY_w273 w j ≤ (N : ℝ) ^ ((1 : ℝ) / 100)) :
    wordSum0 w ≤ Nat.floor ((3 / 4 : ℝ) * log2 (N : ℝ)) ∧
    ∀ j ≤ k, (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ chronMult w j := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have h2LN : (2 : ℝ) ^ log2 (N : ℝ) = (N : ℝ) := two_rpow_log2 hNpos
  have hL_ge10 : (10 : ℝ) ≤ log2 (N : ℝ) := by
    have h1 : (2 : ℝ) ^ (10 : ℕ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ^ 10 ≤ N by omega)
    have h2 := Real.log_le_log (by positivity) h1; rw [Real.log_pow] at h2; push_cast at h2
    unfold log2; exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr h2
  have h2_le_54 : (2 : ℝ) ^ (5 : ℕ) ≤ (5 / 4 : ℝ) ^ (16 : ℕ) := by norm_num
  have h53_le_2 : (5 / 3 : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
  have h53_div3 : (5 / 3 : ℝ) ^ (16 : ℕ) / (3 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
  -- From `invDriftY w j ≤ N^(1/100)`, deduce `((2 : ℝ) ^ chronSum w j)^5 ≤ ((5/3)^j)^16 * N^(16/100)`.
  have hpow5 : ∀ j ≤ k, ((2 : ℝ) ^ chronSum w j) ^ (5 : ℕ) ≤ ((5 / 3 : ℝ) ^ j) ^ (16 : ℕ) * (N : ℝ) ^ ((16 : ℝ) / 100) := by
    intro j hj
    have hYj := hY j hj
    unfold invDriftY_w273 at hYj
    have h1 : (5 / 4 : ℝ) ^ chronSum w j ≤ (5 / 3 : ℝ) ^ j * (N : ℝ) ^ ((1 : ℝ) / 100) := by
      rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hYj
    have h2 : ((2 : ℝ) ^ chronSum w j) ^ (5 : ℕ) ≤ ((5 / 4 : ℝ) ^ chronSum w j) ^ (16 : ℕ) := by
      calc ((2 : ℝ) ^ chronSum w j) ^ (5 : ℕ)
          = ((2 : ℝ) ^ (5 : ℕ)) ^ chronSum w j := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ ((5 / 4 : ℝ) ^ (16 : ℕ)) ^ chronSum w j := pow_le_pow_left₀ (by positivity) h2_le_54 (chronSum w j)
        _ = ((5 / 4 : ℝ) ^ chronSum w j) ^ (16 : ℕ) := by rw [← pow_mul, mul_comm, pow_mul]
    have h3 := pow_le_pow_left₀ (by positivity) h1 16
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le,
      show (1 : ℝ) / 100 * (16 : ℕ) = (16 : ℝ) / 100 by push_cast; ring] at h3
    exact h2.trans h3
  constructor
  · -- Part 1: `wordSum0 w ≤ ⌊(3/4) * log2 N⌋`.
    have hk5 := hpow5 k le_rfl
    rw [chronSum_self_w273] at hk5
    have h53_k : ((5 / 3 : ℝ) ^ k) ^ (16 : ℕ) ≤ (2 : ℝ) ^ ((12 : ℝ) * (k : ℝ)) := by
      calc ((5 / 3 : ℝ) ^ k) ^ (16 : ℕ) = (((5 / 3 : ℝ) ^ (4 : ℕ)) ^ (4 : ℕ)) ^ k := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ (((2 : ℝ) ^ (3 : ℕ)) ^ (4 : ℕ)) ^ k := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h53_le_2 4) k
        _ = (2 : ℝ) ^ (12 * k) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ = (2 : ℝ) ^ ((12 : ℝ) * (k : ℝ)) := by rw [← Real.rpow_natCast]; push_cast; rfl
    have hbound5 : (2 : ℝ) ^ ((5 : ℝ) * (wordSum0 w : ℝ)) ≤ (2 : ℝ) ^ ((79 / 25 : ℝ) * log2 (N : ℝ)) := by
      have hN16 : (N : ℝ) ^ ((16 : ℝ) / 100) = (2 : ℝ) ^ ((16 / 100 : ℝ) * log2 (N : ℝ)) := by
        conv_lhs => rw [← h2LN]
        rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      have hlhs : ((2 : ℝ) ^ wordSum0 w) ^ (5 : ℕ) = (2 : ℝ) ^ ((5 : ℝ) * (wordSum0 w : ℝ)) := by
        rw [← pow_mul, ← Real.rpow_natCast]; push_cast; congr 1; ring
      rw [← hlhs]
      calc _ ≤ (2 : ℝ) ^ ((12 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ ((16 / 100 : ℝ) * log2 (N : ℝ)) := by
              rw [← hN16]; exact hk5.trans (mul_le_mul_of_nonneg_right h53_k (by positivity))
        _ = (2 : ℝ) ^ ((12 : ℝ) * (k : ℝ) + (16 / 100 : ℝ) * log2 (N : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ ((79 / 25 : ℝ) * log2 (N : ℝ)) := pow_le_rpow_two_of_le (by linarith)
    have hle_exp : (5 : ℝ) * (wordSum0 w : ℝ) ≤ (79 / 25 : ℝ) * log2 (N : ℝ) := by
      have h := Real.log_le_log (by positivity) hbound5
      rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at h
      exact le_of_mul_le_mul_right h (Real.log_pos (by norm_num))
    exact Nat.le_floor (by linarith)
  · -- Part 2: `∀ j ≤ k, N^(-1/4) ≤ chronMult w j`.
    intro j hj
    have hj5 := hpow5 j hj
    have h3j : (2 : ℝ) ^ (chronSum w j * 5) / (3 : ℝ) ^ (j * 5) ≤ (N : ℝ) ^ ((5 / 4 : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : ((5 / 3 : ℝ) ^ j) ^ (16 : ℕ) / (3 : ℝ) ^ (j * 5) ≤ (2 : ℝ) ^ (4 * j) := by
        rw [← pow_mul, mul_comm j 16, pow_mul, mul_comm j 5, pow_mul, ← div_pow]
        exact (pow_le_pow_left₀ (by positivity) h53_div3 j).trans (by rw [← pow_mul])
      have h2 : ((5 / 3 : ℝ) ^ j) ^ (16 : ℕ) ≤ (2 : ℝ) ^ (4 * j) * (3 : ℝ) ^ (j * 5) :=
        (div_le_iff₀ (by positivity)).mp h1
      have h4j_le : (2 : ℝ) ^ (4 * j) ≤ (N : ℝ) := by
        rw [← h2LN, ← Real.rpow_natCast]
        have hjR : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
        exact pow_le_rpow_two_of_le (by push_cast; linarith)
      have hNpow : (N : ℝ) * (N : ℝ) ^ ((16 : ℝ) / 100) ≤ (N : ℝ) ^ ((5 : ℝ) / 4) := by
        rw [← Real.rpow_one_add' hNpos.le (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
      calc (2 : ℝ) ^ (chronSum w j * 5) = ((2 : ℝ) ^ chronSum w j) ^ (5 : ℕ) := by rw [← pow_mul]
        _ ≤ ((5 / 3 : ℝ) ^ j) ^ (16 : ℕ) * (N : ℝ) ^ ((16 : ℝ) / 100) := hj5
        _ ≤ ((2 : ℝ) ^ (4 * j) * (3 : ℝ) ^ (j * 5)) * (N : ℝ) ^ ((16 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ((2 : ℝ) ^ (4 * j) * (N : ℝ) ^ ((16 : ℝ) / 100)) * (3 : ℝ) ^ (j * 5) := by ring
        _ ≤ ((N : ℝ) * (N : ℝ) ^ ((16 : ℝ) / 100)) * (3 : ℝ) ^ (j * 5) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4j_le (by positivity)) (by positivity)
        _ ≤ (N : ℝ) ^ ((5 : ℝ) / 4) * (3 : ℝ) ^ (j * 5) := mul_le_mul_of_nonneg_right hNpow (by positivity)
    have hinv_le : ((chronMult w j)⁻¹) ^ (5 : ℕ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ (5 : ℕ) := by
      unfold chronMult
      rw [inv_div, div_pow, ← pow_mul, ← pow_mul, ← Real.rpow_natCast ((N : ℝ) ^ _),
        ← Real.rpow_mul hNpos.le, show (1 : ℝ) / 4 * (5 : ℕ) = (5 : ℝ) / 4 by push_cast; ring]
      exact h3j
    have hinv := le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) hinv_le
    rw [show -(1 / 4 : ℝ) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hNpos.le]
    exact (inv_le_comm₀ (by unfold chronMult; positivity) (by positivity)).mp hinv

/-- 2-line `norm_num` proof of `ρ_{1/2} = √3 / (2√2 - 1) < 19 / 20` (`1732800 < 1760929`, Wave 272D Catch #3-D)! -/
private lemma rho_half_step_le_19_20_w273 (A : ℕ) :
    ∑ a ∈ Finset.range A, ((2 : ℝ) ^ (a + 1))⁻¹ * Real.sqrt ((3 : ℝ) / (2 : ℝ) ^ (a + 1)) ≤ 19 / 20 := by
  set r : ℝ := 1 / (2 * Real.sqrt 2)
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by
    dsimp [r]; rw [div_lt_one (by positivity)]
    have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hstep : ∀ a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ * Real.sqrt ((3 : ℝ) / (2 : ℝ) ^ (a + 1)) =
      (Real.sqrt 3 / (2 * Real.sqrt 2)) * r ^ a := by
    intro a
    have h2 : Real.sqrt ((2 : ℝ) ^ (a + 1)) = Real.sqrt 2 * (Real.sqrt 2) ^ a := by
      induction a with
      | zero => simp
      | succ a ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]; ring
    rw [Real.sqrt_div (by norm_num), h2, pow_succ', mul_inv]
    have hpow : ((2 : ℝ) ^ a)⁻¹ * ((Real.sqrt 2) ^ a)⁻¹ = r ^ a := by
      rw [← mul_inv, ← mul_pow, ← inv_pow]; dsimp [r]; rw [one_div]
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm (2 : ℝ)⁻¹ ((2 : ℝ) ^ a)⁻¹, ← hpow]; ring
  simp_rw [hstep, ← Finset.mul_sum, geom_sum_eq hr_lt1.ne]
  have hsum_le : (r ^ A - 1) / (r - 1) ≤ 1 / (1 - r) := by
    rw [show (r ^ A - 1) / (r - 1) = (1 - r ^ A) / (1 - r) by rw [← neg_div_neg_eq, neg_sub, neg_sub]]
    exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ r ^ A by positivity]) (by linarith)
  have hgeo_eq : (Real.sqrt 3 / (2 * Real.sqrt 2)) * (1 / (1 - r)) = Real.sqrt 3 / (2 * Real.sqrt 2 - 1) := by
    dsimp only [r]
    have hne1 : (2 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    have hne2 : (2 * Real.sqrt 2 - 1 : ℝ) ≠ 0 := by
      have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    field_simp [hne1, hne2]
  have hrho_lt : Real.sqrt 3 / (2 * Real.sqrt 2 - 1) ≤ 19 / 20 := by
    have hden_pos : 0 < 2 * Real.sqrt 2 - 1 := by
      have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have h1 : 760 * Real.sqrt 3 < 1327 := by
      have hsq : (760 * Real.sqrt 3) ^ 2 < 1327 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have hsq2 : (20 * Real.sqrt 3 + 19) ^ 2 < (38 * Real.sqrt 2) ^ 2 := by
      have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  exact ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans hgeo_eq.le).trans hrho_lt

private lemma boxWords_sqrt_chronMult_le_w273 (d A : ℕ) :
    ∑ w ∈ boxWords_w273 d A, ((2 : ℝ) ^ wordSum0 w)⁻¹ * Real.sqrt (chronMult w d) ≤ (19 / 20 : ℝ) ^ d := by
  induction d with
  | zero =>
    have hbox : boxWords_w273 0 A = {Fin.elim0} := by
      ext w; simp only [boxWords_w273, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [hbox, Finset.sum_singleton, chronMult_zero_w273]
    have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    rw [h0]; simp
  | succ d ih =>
    rw [boxWords_snoc_sum_w273]
    have hstep : ∀ a ∈ Finset.range A,
        ∑ u ∈ boxWords_w273 d A, ((2 : ℝ) ^ wordSum0 (Fin.snoc u a))⁻¹ * Real.sqrt (chronMult (Fin.snoc u a) (d + 1)) =
          (((2 : ℝ) ^ (a + 1))⁻¹ * Real.sqrt ((3 : ℝ) / (2 : ℝ) ^ (a + 1))) *
          ∑ u ∈ boxWords_w273 d A, ((2 : ℝ) ^ wordSum0 u)⁻¹ * Real.sqrt (chronMult u d) := fun a _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [wordSum0_fin_snoc, pow_add, mul_inv, chronMult_snoc_succ_w273 u a d le_rfl,
        Real.sqrt_mul (by positivity)]; ring
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, pow_succ']
    exact mul_le_mul (rho_half_step_le_19_20_w273 A) ih
      (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)

/-! Local tilted-`Geom(3/4)` lower bound for `p_hit` on `boxWords_w273 m₀ A` (zero `MeasureTheory`). -/

private lemma qWeight_snoc_w273 {k : ℕ} (u : Fin k → ℕ) (a : ℕ) :
    qWeight (Fin.snoc u a) = ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * qWeight u := by
  unfold qWeight; rw [wordSum0_fin_snoc, pow_succ', pow_add]; ring

private lemma sum_qStep_eq_w273 (A : ℕ) :
    ∑ a ∈ Finset.range A, (3 : ℝ) / (4 : ℝ) ^ (a + 1) = 1 - (1 / 4 : ℝ) ^ A := by
  have h1 : ∀ a : ℕ, (3 : ℝ) / (4 : ℝ) ^ (a + 1) = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ a := fun a => by
    rw [pow_succ', one_div, inv_pow, div_eq_mul_inv, mul_inv]; ring
  simp_rw [h1, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]; ring

private lemma sum_qStep_mean_le_w273 (A : ℕ) :
    ∑ a ∈ Finset.range A, ((a + 1 : ℕ) : ℝ) * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) ≤ (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ A) := by
  have hid : ∀ n : ℕ, ∑ a ∈ Finset.range n, ((a + 1 : ℕ) : ℝ) * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) =
      4 / 3 - ((3 * (n : ℝ) + 4) / 3) * (1 / 4 : ℝ) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show (3 : ℝ) / (4 : ℝ) ^ (n + 1) = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n by
        rw [pow_succ', one_div, inv_pow, div_eq_mul_inv, mul_inv]; ring, pow_succ]; push_cast; ring
  rw [hid A]; linarith [show 0 ≤ (A : ℝ) * (1 / 4 : ℝ) ^ A by positivity]

private lemma sum_qStep_sq_le_w273 (A : ℕ) :
    ∑ a ∈ Finset.range A, ((a + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) ≤ 20 / 9 := by
  have hid : ∀ n : ℕ, ∑ a ∈ Finset.range n, ((a + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) =
      20 / 9 - ((9 * (n : ℝ) ^ 2 + 24 * (n : ℝ) + 20) / 9) * (1 / 4 : ℝ) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show (3 : ℝ) / (4 : ℝ) ^ (n + 1) = (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n by
        rw [pow_succ', one_div, inv_pow, div_eq_mul_inv, mul_inv]; ring, pow_succ]; push_cast; ring
  rw [hid A]; linarith [show 0 ≤ ((9 * (A : ℝ) ^ 2 + 24 * (A : ℝ) + 20) / 9) * (1 / 4 : ℝ) ^ A by positivity]

private lemma sum_boxWords_qWeight_w273 (k A : ℕ) :
    ∑ w ∈ boxWords_w273 k A, qWeight w = (1 - (1 / 4 : ℝ) ^ A) ^ k := by
  induction k with
  | zero =>
    have hbox : boxWords_w273 0 A = {Fin.elim0} := by
      ext w; simp only [boxWords_w273, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [hbox, Finset.sum_singleton]; unfold qWeight
    have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    rw [h0]; simp
  | succ k ih =>
    rw [boxWords_snoc_sum_w273]
    have hstep : ∀ a ∈ Finset.range A,
        ∑ u ∈ boxWords_w273 k A, qWeight (Fin.snoc u a) = ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (1 - (1 / 4 : ℝ) ^ A) ^ k := fun a _ => by
      simp_rw [qWeight_snoc_w273, ← Finset.mul_sum, ih]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, sum_qStep_eq_w273, pow_succ']

private lemma boxWords_chebyshev_qWeight_w273 (K A : ℕ) (hA : 1 ≤ A) :
    let Z : ℝ := 1 - (1 / 4 : ℝ) ^ A
    let μ : ℝ := (∑ a ∈ Finset.range A, ((a + 1 : ℕ) : ℝ) * ((3 : ℝ) / (4 : ℝ) ^ (a + 1))) / Z
    ∑ w ∈ boxWords_w273 K A, qWeight w * ((wordSum0 w : ℝ) - (K : ℝ) * μ) ^ 2 ≤ 4 * (K : ℝ) * Z ^ K := by
  intro Z μ
  have hZ_ge : (3 / 4 : ℝ) ≤ Z := by
    dsimp [Z]; linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hA]
  have hZ_pos : 0 < Z := by linarith
  have hsum_zero : ∀ k : ℕ, ∑ w ∈ boxWords_w273 k A, qWeight w * ((wordSum0 w : ℝ) - (k : ℝ) * μ) = 0 := by
    intro k; induction k with
    | zero =>
      have hbox : boxWords_w273 0 A = {Fin.elim0} := by
        ext w; simp only [boxWords_w273, Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
      rw [hbox, Finset.sum_singleton]; have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
      rw [h0]; simp
    | succ k ih =>
      rw [boxWords_snoc_sum_w273]
      have h1 : ∀ a ∈ Finset.range A,
          ∑ u ∈ boxWords_w273 k A, qWeight (Fin.snoc u a) * ((wordSum0 (Fin.snoc u a) : ℝ) - ((k + 1 : ℕ) : ℝ) * μ) =
            ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) * Z ^ k := fun a _ => by
        have hrew : ∀ u : Fin k → ℕ,
            qWeight (Fin.snoc u a) * ((wordSum0 (Fin.snoc u a) : ℝ) - ((k + 1 : ℕ) : ℝ) * μ) =
              ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (qWeight u * ((wordSum0 u : ℝ) - (k : ℝ) * μ)) +
              (((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ)) * qWeight u := fun u => by
          rw [qWeight_snoc_w273, wordSum0_fin_snoc]; push_cast; ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ih, sum_boxWords_qWeight_w273]; dsimp only [Z]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
      have hmean : ∑ a ∈ Finset.range A, ((a + 1 : ℕ) : ℝ) * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) = μ * Z :=
        (div_mul_cancel₀ _ hZ_pos.ne').symm
      have hμ0 : ∑ a ∈ Finset.range A, ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) = 0 := by
        have hsub : ∀ a : ℕ, ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) =
            ((a + 1 : ℕ) : ℝ) * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) - μ * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) := fun a => by ring
        simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_qStep_eq_w273, hmean]; dsimp only [Z]; ring
      rw [hμ0, zero_mul]
  have hvar1 : ∑ a ∈ Finset.range A, ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) ^ 2 ≤ 4 * Z := by
    have hsq_exp : ∑ a ∈ Finset.range A, ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) ^ 2 =
        (∑ a ∈ Finset.range A, ((a + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) / (4 : ℝ) ^ (a + 1))) - μ ^ 2 * Z := by
      have h1 : ∀ a : ℕ, ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) ^ 2 =
          ((a + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) -
          2 * μ * (((a + 1 : ℕ) : ℝ) * ((3 : ℝ) / (4 : ℝ) ^ (a + 1))) + μ ^ 2 * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) := fun a => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_qStep_eq_w273]
      have hmean : ∑ a ∈ Finset.range A, ((a + 1 : ℕ) : ℝ) * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) = μ * Z :=
        (div_mul_cancel₀ _ hZ_pos.ne').symm
      rw [hmean]; dsimp only [Z]; ring
    rw [hsq_exp]; nlinarith [sum_qStep_sq_le_w273 A, sq_nonneg μ]
  induction K with
  | zero =>
    have hbox : boxWords_w273 0 A = {Fin.elim0} := by
      ext w; simp only [boxWords_w273, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
    rw [hbox, Finset.sum_singleton]; have h0 : wordSum0 (Fin.elim0 : Fin 0 → ℕ) = 0 := by unfold wordSum0; simp
    rw [h0]; simp
  | succ k ih =>
    rw [boxWords_snoc_sum_w273]
    have h1 : ∀ a ∈ Finset.range A,
        ∑ u ∈ boxWords_w273 k A, qWeight (Fin.snoc u a) * ((wordSum0 (Fin.snoc u a) : ℝ) - ((k + 1 : ℕ) : ℝ) * μ) ^ 2 =
          ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (∑ u ∈ boxWords_w273 k A, qWeight u * ((wordSum0 u : ℝ) - (k : ℝ) * μ) ^ 2) +
          ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) ^ 2 * Z ^ k := fun a _ => by
      have hrew : ∀ u : Fin k → ℕ,
          qWeight (Fin.snoc u a) * ((wordSum0 (Fin.snoc u a) : ℝ) - ((k + 1 : ℕ) : ℝ) * μ) ^ 2 =
            ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (qWeight u * ((wordSum0 u : ℝ) - (k : ℝ) * μ) ^ 2) +
            (2 * ((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ)) * (qWeight u * ((wordSum0 u : ℝ) - (k : ℝ) * μ)) +
            (((3 : ℝ) / (4 : ℝ) ^ (a + 1)) * (((a + 1 : ℕ) : ℝ) - μ) ^ 2) * qWeight u := fun u => by
        rw [qWeight_snoc_w273, wordSum0_fin_snoc]; push_cast; ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero k, sum_boxWords_qWeight_w273]; dsimp only [Z]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_qStep_eq_w273]
    have hterm1 := mul_le_mul_of_nonneg_left ih hZ_pos.le
    have hterm2 := mul_le_mul_of_nonneg_right hvar1 (by positivity : 0 ≤ Z ^ k)
    rw [pow_succ', Nat.cast_add, Nat.cast_one]; dsimp only [Z] at hterm1 hterm2 ⊢; linarith

private lemma chronSum_chronSuffix_w273 {k j i : ℕ} (w : Fin k → ℕ) (hj : j ≤ k) (hi : i ≤ j) :
    chronSum (chronSuffix w j hj) i = chronSum w i := by
  unfold chronSum chronSuffix; refine Finset.sum_congr rfl fun r _ => ?_
  rw [dite_eq_left (by omega : r.val < j), dite_eq_left (by omega : r.val < k)]
  congr 1; congr 1; ext; dsimp; omega

private lemma chronMult_chronSuffix_w273 {k j i : ℕ} (w : Fin k → ℕ) (hj : j ≤ k) (hi : i ≤ j) :
    chronMult (chronSuffix w j hj) i = chronMult w i := by
  unfold chronMult; rw [chronSum_chronSuffix_w273 w hj hi]

private lemma chronSum_last_step_w273 {j : ℕ} (hj : 1 ≤ j) (u : Fin j → ℕ) :
    chronSum u j = chronSum u (j - 1) + (u ⟨0, by omega⟩ + 1) := by
  have hj_eq : j = (j - 1) + 1 := by omega
  conv_lhs => unfold chronSum
  have heq : ∑ r : Fin j, (if h : r.val < j then u ⟨j - 1 - r.val, by omega⟩ + 1 else 0) =
      ∑ r : Fin ((j - 1) + 1), (u ⟨(j - 1) - r.val, by omega⟩ + 1) :=
    Fintype.sum_equiv (finCongr hj_eq) _ _ fun r => by simp [r.isLt]
  rw [heq, Fin.sum_univ_castSucc]; congr 1
  · unfold chronSum; refine Finset.sum_congr rfl fun r _ => by rw [dite_eq_left (by omega : r.val < j)]; rfl
  · simp

/-- Exact hitting-probability lower & upper bounds on `boxWords_w273 m₀ A`! -/
private lemma boxWords_hit_prob_bounds_w273 {m₀ A : ℕ} {lam : ℝ}
    (hm₀ : 1 ≤ m₀) (hA : 1 ≤ A) (hlam : 1 < lam) (hmlam : 8 * log2 lam ≤ (m₀ : ℝ)) :
    let p_hit : ℝ := ∑ w ∈ (boxWords_w273 m₀ A).filter (fun w => ∃ j ≤ m₀, lam ≤ chronMult w j),
      ((2 : ℝ) ^ wordSum0 w)⁻¹
    (1 - (2 : ℝ)⁻¹ ^ A) ^ m₀ * (2 / (3 * lam)) * ((1 - (1 / 4 : ℝ) ^ A) ^ m₀ - 256 / (m₀ : ℝ)) ≤ p_hit ∧
    p_hit ≤ 1 / lam := by
  intro p_hit
  refine ⟨?_, ?_⟩
  · set Z : ℝ := 1 - (1 / 4 : ℝ) ^ A
    have hZ_ge : (3 / 4 : ℝ) ≤ Z := by dsimp [Z]; linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hA]
    have hZ_pos : 0 < Z := by linarith
    have hZ_le1 : Z ≤ 1 := by dsimp [Z]; linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ A by positivity]
    set μ : ℝ := (∑ a ∈ Finset.range A, ((a + 1 : ℕ) : ℝ) * ((3 : ℝ) / (4 : ℝ) ^ (a + 1))) / Z
    have hμ_le : μ ≤ 4 / 3 := by dsimp [μ]; rw [div_le_iff₀ hZ_pos]; exact sum_qStep_mean_le_w273 A
    -- Step 1: Total `qWeight` of hitting words ≥ `Z^m₀ - 256 / m₀`.
    have hhit_q : Z ^ m₀ - 256 / (m₀ : ℝ) ≤
        ∑ w ∈ (boxWords_w273 m₀ A).filter (fun w => ∃ j ≤ m₀, lam ≤ chronMult w j), qWeight w := by
      have hmiss_sub : (boxWords_w273 m₀ A).filter (fun w => ¬ ∃ j ≤ m₀, lam ≤ chronMult w j) ⊆
          (boxWords_w273 m₀ A).filter (fun w => (m₀ : ℝ) * μ + (m₀ : ℝ) / 8 < (wordSum0 w : ℝ)) := by
        intro w hw; simp only [Finset.mem_filter] at hw ⊢; refine ⟨hw.1, ?_⟩
        by_contra hle; push Not at hle; apply hw.2; refine ⟨m₀, le_rfl, ?_⟩
        unfold chronMult; rw [chronSum_self_w273]
        have h3b := log2_three_bounds.1
        have hS_le : (wordSum0 w : ℝ) ≤ (m₀ : ℝ) * log2 3 - log2 lam := by nlinarith
        have h2pow : (2 : ℝ) ^ wordSum0 w ≤ (3 : ℝ) ^ m₀ / lam := by
          have hlog_le : (wordSum0 w : ℝ) ≤ log2 ((3 : ℝ) ^ m₀ / lam) := by
            rw [log2_div (by positivity) (by linarith), log2_pow]; exact hS_le
          have hpow := pow_le_rpow_two_of_le hlog_le
          rwa [Real.rpow_natCast, two_rpow_log2 (by positivity)] at hpow
        exact (le_div_iff₀ (by positivity)).mpr (by
          have := mul_le_mul_of_nonneg_left h2pow (by linarith : 0 ≤ lam)
          rwa [mul_div_cancel₀ _ (by linarith : lam ≠ 0)] at this)
      have hcheb := boxWords_chebyshev_qWeight_w273 m₀ A hA
      have hmiss_bd : ∑ w ∈ (boxWords_w273 m₀ A).filter (fun w => ¬ ∃ j ≤ m₀, lam ≤ chronMult w j), qWeight w ≤
          256 / (m₀ : ℝ) := by
        have h1 : ((m₀ : ℝ) / 8) ^ 2 *
            ∑ w ∈ (boxWords_w273 m₀ A).filter (fun w => (m₀ : ℝ) * μ + (m₀ : ℝ) / 8 < (wordSum0 w : ℝ)), qWeight w ≤
            ∑ w ∈ boxWords_w273 m₀ A, qWeight w * ((wordSum0 w : ℝ) - (m₀ : ℝ) * μ) ^ 2 := by
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun w hw => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by unfold qWeight; positivity)
          have hsq : ((m₀ : ℝ) / 8) ^ 2 ≤ ((wordSum0 w : ℝ) - (m₀ : ℝ) * μ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith [(Finset.mem_filter.mp hw).2]) 2
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsq (by unfold qWeight; positivity)
        have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
        have h2 := (le_div_iff₀' (by positivity : 0 < ((m₀ : ℝ) / 8) ^ 2)).mpr (h1.trans hcheb)
        have h3 : (4 * (m₀ : ℝ) * Z ^ m₀) / ((m₀ : ℝ) / 8) ^ 2 = (256 / (m₀ : ℝ)) * Z ^ m₀ := by
          field_simp [hm0_pos.ne']; ring
        have hZk1 : Z ^ m₀ ≤ 1 := pow_le_one₀ hZ_pos.le hZ_le1
        calc _ ≤ ∑ w ∈ (boxWords_w273 m₀ A).filter (fun w => (m₀ : ℝ) * μ + (m₀ : ℝ) / 8 < (wordSum0 w : ℝ)), qWeight w :=
              Finset.sum_le_sum_of_subset_of_nonneg hmiss_sub fun _ _ _ => by unfold qWeight; positivity
          _ ≤ (256 / (m₀ : ℝ)) * Z ^ m₀ := h3 ▸ h2
          _ ≤ (256 / (m₀ : ℝ)) * 1 := mul_le_mul_of_nonneg_left hZk1 (by positivity)
          _ = 256 / (m₀ : ℝ) := mul_one _
      have htot := sum_boxWords_qWeight_w273 m₀ A
      have hsp := Finset.sum_filter_add_sum_filter_not (boxWords_w273 m₀ A) (fun w => ∃ j ≤ m₀, lam ≤ chronMult w j) qWeight
      linarith
    -- Step 2: Partition by minimal hitting time `τ w ∈ Icc 1 m₀` and apply `qWeight u ≤ (3 / 2) * lam * μ(u)`.
    let minHit : (j : ℕ) → Finset (Fin j → ℕ) := fun j =>
      (boxWords_w273 j A).filter (fun u => lam ≤ chronMult u j ∧ ∀ i < j, chronMult u i < lam)
    let τ : (Fin m₀ → ℕ) → ℕ := fun w => if h : ∃ j ≤ m₀, lam ≤ chronMult w j then Nat.find h else 0
    have hτ_mem : ∀ w ∈ (boxWords_w273 m₀ A).filter (fun w => ∃ j ≤ m₀, lam ≤ chronMult w j), τ w ∈ Finset.Icc 1 m₀ := by
      intro w hw; have hex := (Finset.mem_filter.mp hw).2
      have hsp := Nat.find_spec hex
      have hne0 : Nat.find hex ≠ 0 := fun h0 => by rw [h0, chronMult_zero_w273] at hsp; linarith
      rw [show τ w = Nat.find hex from dite_eq_left hex, Finset.mem_Icc]; omega
    have hq_le_min : (∑ w ∈ (boxWords_w273 m₀ A).filter (fun w => ∃ j ≤ m₀, lam ≤ chronMult w j), qWeight w) ≤
        ∑ j ∈ Finset.Icc 1 m₀, ∑ u ∈ minHit j, qWeight u := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := τ) (t := Finset.Icc 1 m₀) hτ_mem]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1; have hjK : j ≤ m₀ := (Finset.mem_Icc.mp hj).2
      have hmap_u : ∀ w ∈ ((boxWords_w273 m₀ A).filter (fun w => ∃ i ≤ m₀, lam ≤ chronMult w i)).filter (fun w => τ w = j),
          chronSuffix w j hjK ∈ minHit j := by
        intro w hw; have ⟨hwF, hτj⟩ := Finset.mem_filter.mp hw; have ⟨hwB, hex⟩ := Finset.mem_filter.mp hwF
        have hfind : Nat.find hex = j := by rw [← hτj]; exact (dite_eq_left hex).symm
        have hspec := Nat.find_spec hex; rw [hfind] at hspec
        refine Finset.mem_filter.mpr ⟨?_, by rw [chronMult_chronSuffix_w273 w hjK le_rfl]; exact hspec.2, fun i hi => ?_⟩
        · simp only [boxWords_w273, Fintype.mem_piFinset, Finset.mem_range] at hwB ⊢; intro r; exact hwB _
        · rw [chronMult_chronSuffix_w273 w hjK hi.le]; by_contra hge; push Not at hge
          exact Nat.find_min hex (show i < Nat.find hex by omega) ⟨by omega, hge⟩
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => chronSuffix w j hjK) (t := minHit j) hmap_u]
      refine Finset.sum_le_sum fun u _ => ?_
      set fibU := (((boxWords_w273 m₀ A).filter (fun w => ∃ i ≤ m₀, lam ≤ chronMult w i)).filter (fun w => τ w = j)).filter
        (fun w => chronSuffix w j hjK = u)
      let toPref : (Fin m₀ → ℕ) → (Fin (m₀ - j) → ℕ) := fun w r => w ⟨r.val, by omega⟩
      have hinj : Set.InjOn toPref (fibU : Set (Fin m₀ → ℕ)) := by
        intro w₁ hw1 w₂ hw2 hEq
        have hu1 := (Finset.mem_filter.mp hw1).2; have hu2 := (Finset.mem_filter.mp hw2).2
        ext r; by_cases hr : r.val < m₀ - j
        · exact congrFun hEq ⟨r.val, hr⟩
        · have h1 := congrFun hu1 ⟨r.val - (m₀ - j), by omega⟩
          have h2 := congrFun hu2 ⟨r.val - (m₀ - j), by omega⟩
          dsimp only [chronSuffix] at h1 h2
          have hidx : (⟨r.val - (m₀ - j) + (m₀ - j), by omega⟩ : Fin m₀) = r := Fin.ext (by dsimp; omega)
          rw [hidx] at h1 h2; exact h1.trans h2.symm
      have hmaps : Set.MapsTo toPref (fibU : Set (Fin m₀ → ℕ)) (boxWords_w273 (m₀ - j) A : Set (Fin (m₀ - j) → ℕ)) := by
        intro w hw; have hwB := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).1
        simp only [Finset.mem_coe, boxWords_w273, Fintype.mem_piFinset, Finset.mem_range] at hwB ⊢
        intro r; exact hwB _
      have hq_eq : ∀ w ∈ fibU, qWeight w = qWeight u * qWeight (toPref w) := fun w hw => by
        have hws : wordSum0 w = wordSum0 u + wordSum0 (toPref w) := by
          have hu_eq := (Finset.mem_filter.mp hw).2
          rw [← chronSum_self_w273, ← hu_eq, ← chronSum_self_w273, chronSum_chronSuffix_w273 w hjK le_rfl]
          have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m₀))
            (fun r : Fin m₀ => r.val < m₀ - j) (fun r => w r + 1)).symm
          have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin m₀ => r.val < m₀ - j), (w r + 1) = wordSum0 (toPref w) := by
            unfold wordSum0; refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
              (fun _ _ => rfl)
          have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin m₀ => ¬ r.val < m₀ - j), (w r + 1) = chronSum w j := by
            unfold chronSum; refine Finset.sum_bij (fun r hr => ⟨m₀ - 1 - r.val, by have := (Finset.mem_filter.mp hr).2; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun r₁ _ r₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              (fun i _ => ⟨⟨m₀ - 1 - i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
              (fun r hr => by rw [dite_eq_left (by have := (Finset.mem_filter.mp hr).2; omega)]; congr 1; congr 1; ext; dsimp; omega)
          rw [chronSum_self_w273]; dsimp only [wordSum0] at h1 ⊢; linarith
        have h3m : (3 : ℝ) ^ m₀ = (3 : ℝ) ^ j * (3 : ℝ) ^ (m₀ - j) := by
          rw [← pow_add, Nat.add_sub_cancel' hjK]
        unfold qWeight; rw [hws, pow_add, h3m]; ring
      have hfib_le : ∑ w ∈ fibU, qWeight w ≤ qWeight u * ∑ v ∈ boxWords_w273 (m₀ - j) A, qWeight v := by
        rw [Finset.sum_congr rfl hq_eq, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by unfold qWeight; positivity)
        have himg := Finset.sum_image (f := qWeight) hinj
        rw [← himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun w hw => hmaps hw)
          fun _ _ _ => by unfold qWeight; positivity
      have hZk : ∑ v ∈ boxWords_w273 (m₀ - j) A, qWeight v ≤ 1 := by
        rw [sum_boxWords_qWeight_w273]; exact pow_le_one₀ hZ_pos.le hZ_le1
      exact hfib_le.trans (mul_le_of_le_one_right (by unfold qWeight; positivity) hZk)
    -- Step 3: Lower bound `p_hit` by extending each `u ∈ minHit j` by `v ∈ boxWords_w273 (m₀ - j) A`!
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 m₀ : Set ℕ) (fun j =>
        (minHit j).biUnion (fun u => (boxWords_w273 (m₀ - j) A).image (fun v =>
          (fun i : Fin m₀ => concatChron_w273 u v ⟨i.val, by omega⟩)))) := by
      intro j₁ hj1 j₂ hj2 hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_biUnion.mp hw1 with ⟨u₁, hu1, hw1'⟩
      rcases Finset.mem_image.mp hw1' with ⟨v₁, _, rfl⟩
      rcases Finset.mem_biUnion.mp hw2 with ⟨u₂, hu2, hw2'⟩
      rcases Finset.mem_image.mp hw2' with ⟨v₂, _, hEq⟩
      have h1_ge : lam ≤ chronMult (fun i : Fin m₀ => concatChron_w273 u₁ v₁ ⟨i.val, by omega⟩) j₁ := by
        have hj1K := (Finset.mem_Icc.mp hj1).2
        rw [chronMult_reidx_w273 (Nat.add_sub_cancel' hj1K).symm, chronMult_concatChron_left_w273 le_rfl u₁ v₁]
        exact (Finset.mem_filter.mp hu1).2.1
      have h2_ge : lam ≤ chronMult (fun i : Fin m₀ => concatChron_w273 u₂ v₂ ⟨i.val, by omega⟩) j₂ := by
        have hj2K := (Finset.mem_Icc.mp hj2).2
        rw [chronMult_reidx_w273 (Nat.add_sub_cancel' hj2K).symm, chronMult_concatChron_left_w273 le_rfl u₂ v₂]
        exact (Finset.mem_filter.mp hu2).2.1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h2_lt : chronMult (fun i : Fin m₀ => concatChron_w273 u₂ v₂ ⟨i.val, by omega⟩) j₁ < lam := by
          have hj2K := (Finset.mem_Icc.mp hj2).2
          rw [chronMult_reidx_w273 (Nat.add_sub_cancel' hj2K).symm, chronMult_concatChron_left_w273 hlt.le u₂ v₂]
          exact (Finset.mem_filter.mp hu2).2.2 j₁ hlt
        rw [hEq] at h2_lt; linarith
      · have h1_lt : chronMult (fun i : Fin m₀ => concatChron_w273 u₁ v₁ ⟨i.val, by omega⟩) j₂ < lam := by
          have hj1K := (Finset.mem_Icc.mp hj1).2
          rw [chronMult_reidx_w273 (Nat.add_sub_cancel' hj1K).symm, chronMult_concatChron_left_w273 hgt.le u₁ v₁]
          exact (Finset.mem_filter.mp hu1).2.2 j₂ hgt
        rw [← hEq] at h1_lt; linarith
    have hsub_hit : (Finset.Icc 1 m₀).biUnion (fun j =>
        (minHit j).biUnion (fun u => (boxWords_w273 (m₀ - j) A).image (fun v =>
          (fun i : Fin m₀ => concatChron_w273 u v ⟨i.val, by omega⟩)))) ⊆
        (boxWords_w273 m₀ A).filter (fun w => ∃ j ≤ m₀, lam ≤ chronMult w j) := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨j, hj, hwj⟩
      rcases Finset.mem_biUnion.mp hwj with ⟨u, hu, hwu⟩
      rcases Finset.mem_image.mp hwu with ⟨v, hv, rfl⟩
      have hjK := (Finset.mem_Icc.mp hj).2
      have huB := (Finset.mem_filter.mp hu).1
      refine Finset.mem_filter.mpr ⟨?_, j, hjK, ?_⟩
      · simp only [boxWords_w273, Fintype.mem_piFinset, Finset.mem_range, concatChron_w273] at huB hv ⊢
        intro i; split_ifs with hi
        · exact hv _
        · exact huB _
      · rw [chronMult_reidx_w273 (Nat.add_sub_cancel' hjK).symm, chronMult_concatChron_left_w273 le_rfl u v]
        exact (Finset.mem_filter.mp hu).2.1
    have hWA_nn : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ A := by
      linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (n := A)]
    have hWA_le1 : 1 - (2 : ℝ)⁻¹ ^ A ≤ 1 := by linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ A by positivity]
    have hp_ge_sum : ∑ j ∈ Finset.Icc 1 m₀, ∑ u ∈ minHit j,
          ((1 - (2 : ℝ)⁻¹ ^ A) ^ m₀ * (2 / (3 * lam))) * qWeight u ≤ p_hit := by
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub_hit fun _ _ _ => by positivity)
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 := (Finset.mem_Icc.mp hj).1; have hjK := (Finset.mem_Icc.mp hj).2
      have hdisj_u : Set.PairwiseDisjoint (minHit j : Set (Fin j → ℕ)) (fun u =>
          (boxWords_w273 (m₀ - j) A).image (fun v => (fun i : Fin m₀ => concatChron_w273 u v ⟨i.val, by omega⟩))) := by
        intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro w hw1 hw2
        rcases Finset.mem_image.mp hw1 with ⟨v₁, _, rfl⟩
        rcases Finset.mem_image.mp hw2 with ⟨v₂, _, hEq⟩
        apply hne; ext r
        have h := congrFun hEq ⟨r.val + (m₀ - j), by omega⟩
        dsimp only [concatChron_w273] at h
        rw [dite_eq_right (by omega : ¬ r.val + (m₀ - j) < m₀ - j),
          dite_eq_right (by omega : ¬ r.val + (m₀ - j) < m₀ - j)] at h
        have hidx : (⟨r.val + (m₀ - j) - (m₀ - j), by omega⟩ : Fin j) = r := Fin.ext (by dsimp; omega)
        rw [hidx] at h; exact h.symm
      rw [Finset.sum_biUnion hdisj_u]
      refine Finset.sum_le_sum fun u hu => ?_
      have hinj_v : Set.InjOn (fun v : Fin (m₀ - j) → ℕ => (fun i : Fin m₀ => concatChron_w273 u v ⟨i.val, by omega⟩))
          (boxWords_w273 (m₀ - j) A : Set (Fin (m₀ - j) → ℕ)) := by
        intro v₁ _ v₂ _ hEq; ext r
        have h := congrFun hEq ⟨r.val, by omega⟩
        dsimp only [concatChron_w273] at h
        rw [dite_eq_left r.isLt, dite_eq_left r.isLt] at h; exact h
      rw [Finset.sum_image (f := fun w => ((2 : ℝ) ^ wordSum0 w)⁻¹) hinj_v]
      have hw_mul : ∀ v ∈ boxWords_w273 (m₀ - j) A,
          ((2 : ℝ) ^ wordSum0 (fun i : Fin m₀ => concatChron_w273 u v ⟨i.val, by omega⟩))⁻¹ =
          ((2 : ℝ) ^ wordSum0 u)⁻¹ * ((2 : ℝ) ^ wordSum0 v)⁻¹ := fun v _ => by
        have hws : wordSum0 (fun i : Fin m₀ => concatChron_w273 u v ⟨i.val, by omega⟩) = wordSum0 u + wordSum0 v := by
          rw [wordSum0_reidx_w273 (Nat.add_sub_cancel' hjK).symm, wordSum0_concatChron_w273 u v]
        rw [hws, pow_add, mul_inv]
      rw [Finset.sum_congr rfl hw_mul, ← Finset.mul_sum, sum_boxWords_weight_w273]
      -- Overshoot bound: `chronMult u j ≤ (3 / 2) * lam`, so `qWeight u ≤ (3 / 2) * lam * ((2 : ℝ)^wordSum0 u)⁻¹`!
      have hov : qWeight u ≤ (3 / 2 : ℝ) * lam * ((2 : ℝ) ^ wordSum0 u)⁻¹ := by
        have hlt_prev : chronMult u (j - 1) < lam := (Finset.mem_filter.mp hu).2.2 (j - 1) (by omega)
        have hcm_le : chronMult u j ≤ (3 / 2 : ℝ) * lam := by
          unfold chronMult at hlt_prev ⊢
          have h3j : (3 : ℝ) ^ j = (3 : ℝ) * (3 : ℝ) ^ (j - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hj1]
          rw [chronSum_last_step_w273 hj1 u, h3j, pow_add]
          have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (u ⟨0, by omega⟩ + 1) := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
              _ ≤ (2 : ℝ) ^ (u ⟨0, by omega⟩ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hstep_le : (3 : ℝ) / (2 : ℝ) ^ (u ⟨0, by omega⟩ + 1) ≤ 3 / 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2ge
          have hmul : (3 : ℝ) * (3 : ℝ) ^ (j - 1) / ((2 : ℝ) ^ chronSum u (j - 1) * (2 : ℝ) ^ (u ⟨0, by omega⟩ + 1)) =
              ((3 : ℝ) / (2 : ℝ) ^ (u ⟨0, by omega⟩ + 1)) * ((3 : ℝ) ^ (j - 1) / (2 : ℝ) ^ chronSum u (j - 1)) := by ring
          rw [hmul]
          exact (mul_le_mul_of_nonneg_right hstep_le (by positivity)).trans
            (mul_le_mul_of_nonneg_left hlt_prev.le (by norm_num))
        have hq_eq : qWeight u = chronMult u j * ((2 : ℝ) ^ wordSum0 u)⁻¹ := by
          unfold qWeight chronMult; rw [chronSum_self_w273, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
        rw [hq_eq]; exact mul_le_mul_of_nonneg_right hcm_le (by positivity)
      have hpow_ge : (1 - (2 : ℝ)⁻¹ ^ A) ^ m₀ ≤ (1 - (2 : ℝ)⁻¹ ^ A) ^ (m₀ - j) :=
        pow_le_pow_of_le_one hWA_nn hWA_le1 (Nat.sub_le m₀ j)
      have hinv_u : (2 / (3 * lam)) * qWeight u ≤ ((2 : ℝ) ^ wordSum0 u)⁻¹ := by
        have := mul_le_mul_of_nonneg_left hov (by positivity : 0 ≤ 2 / (3 * lam))
        have hcancel : (2 / (3 * lam)) * ((3 / 2 : ℝ) * lam * ((2 : ℝ) ^ wordSum0 u)⁻¹) = ((2 : ℝ) ^ wordSum0 u)⁻¹ := by
          field_simp [(by linarith : lam ≠ 0)]
        rwa [hcancel] at this
      calc ((1 - (2 : ℝ)⁻¹ ^ A) ^ m₀ * (2 / (3 * lam))) * qWeight u
          = ((2 / (3 * lam)) * qWeight u) * (1 - (2 : ℝ)⁻¹ ^ A) ^ m₀ := by ring
        _ ≤ ((2 : ℝ) ^ wordSum0 u)⁻¹ * (1 - (2 : ℝ)⁻¹ ^ A) ^ (m₀ - j) :=
            mul_le_mul hinv_u hpow_ge (by positivity) (by positivity)
    have hpull : ∑ j ∈ Finset.Icc 1 m₀, ∑ u ∈ minHit j,
          ((1 - (2 : ℝ)⁻¹ ^ A) ^ m₀ * (2 / (3 * lam))) * qWeight u =
        ((1 - (2 : ℝ)⁻¹ ^ A) ^ m₀ * (2 / (3 * lam))) * ∑ j ∈ Finset.Icc 1 m₀, ∑ u ∈ minHit j, qWeight u := by
      simp_rw [← Finset.mul_sum]
    rw [hpull] at hp_ge_sum
    exact (mul_le_mul_of_nonneg_left (hhit_q.trans hq_le_min) (by positivity)).trans hp_ge_sum
  · -- Upper bound `p_hit ≤ 1 / lam` via `≤`-Doob!
    have h := finite_doob_syracuse_box_le_w273 m₀ A 1 lam one_pos (by linarith)
    simpa only [one_mul] using h

/-- Count of integers in `[N_lo, N]` congruent to `r mod M` (`r < M, 1 ≤ M`) is `≥ (N - N_lo) / M`. -/
private lemma card_mod_Icc_ge_w273 {N_lo N M r : ℕ} (hM : 1 ≤ M) (hr : r < M) :
    (N - N_lo) / M ≤ ((Finset.Icc N_lo N).filter (fun n => n % M = r)).card := by
  set off : ℕ := (r + M - N_lo % M) % M
  have hoff_lt : off < M := Nat.mod_lt _ (by omega)
  let emb : ℕ → ℕ := fun q => N_lo + q * M + off
  have hinj : Set.InjOn emb (Finset.range ((N - N_lo) / M) : Set ℕ) := by
    intro q₁ _ q₂ _ h; dsimp only [emb] at h
    have : q₁ * M = q₂ * M := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) this
  have hsub : (Finset.range ((N - N_lo) / M)).image emb ⊆ (Finset.Icc N_lo N).filter (fun n => n % M = r) := by
    intro n hn; rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
    have hq_lt : q < (N - N_lo) / M := Finset.mem_range.mp hq
    have hqM : (q + 1) * M ≤ N - N_lo :=
      (Nat.mul_le_mul_right M hq_lt).trans (Nat.div_mul_le_self (N - N_lo) M)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [emb]; omega, by dsimp [emb]; rw [add_mul, one_mul] at hqM; omega⟩, ?_⟩
    dsimp only [emb]
    have h1 : (N_lo + q * M + off) % M = (N_lo % M + off) % M := by
      rw [Nat.add_mod, Nat.add_mod N_lo (q * M), Nat.mul_mod_left, add_zero, Nat.mod_mod,
        Nat.add_mod (N_lo % M) off, Nat.mod_mod, Nat.mod_mod]
    rw [h1]; dsimp only [off]
    rw [Nat.add_mod_mod, Nat.add_sub_cancel' (by have := Nat.mod_lt N_lo (by omega : 0 < M); omega),
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  calc (N - N_lo) / M = ((Finset.range ((N - N_lo) / M)).image emb).card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ _ := Finset.card_le_card hsub

private lemma syrIter_add_w273 (t j n : ℕ) : syrIter (t + j) n = syrIter j (syrIter t n) := by
  induction t generalizing n with
  | zero => simp [syrIter]
  | succ t ih => rw [Nat.succ_add, syrIter, syrIter]; exact ih (syrStep n)

private lemma syrPath_add_sum_w273 (t j n : ℕ) :
    (syrPath (t + j) n).sum = (syrPath t n).sum + (syrPath j (syrIter t n)).sum := by
  induction t generalizing n with
  | zero => simp [syrPath, syrIter]
  | succ t ih => rw [Nat.succ_add, syrPath, syrPath, List.sum_cons, List.sum_cons, ih (syrStep n), syrIter]; ring

private lemma bernoulli_sub_w273 {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]

/-- Core finite-`Finset` Paley–Zygmund first & second moment bounds on `boxWords_w273 (L_tr + m₀) A`
(zero `MeasureTheory`, zero `tsum`!). -/
private lemma boxWords_pz_moments_w273 {L_tr m₀ A : ℕ} {lam : ℝ}
    (_hL : 1 ≤ L_tr) (hm₀ : 1 ≤ m₀) (_hA : 1 ≤ A) (hlam : 1 < lam) :
    let k : ℕ := L_tr + m₀
    let Hit : ℕ → (Fin k → ℕ) → Prop := fun t w => ∃ j ≤ m₀, lam ≤ chronMult w (t + j) / chronMult w t
    let Z : (Fin k → ℕ) → ℝ := fun w => ∑ t ∈ Finset.range L_tr, if Hit t w then (1 : ℝ) else 0
    let p_hit : ℝ := ∑ u ∈ (boxWords_w273 m₀ A).filter (fun u => ∃ j ≤ m₀, lam ≤ chronMult u j),
      ((2 : ℝ) ^ wordSum0 u)⁻¹
    let W_A : ℝ := 1 - (2 : ℝ)⁻¹ ^ A
    (∑ w ∈ boxWords_w273 k A, ((2 : ℝ) ^ wordSum0 w)⁻¹ * Z w = (L_tr : ℝ) * W_A ^ L_tr * p_hit) ∧
    (∑ w ∈ boxWords_w273 k A, ((2 : ℝ) ^ wordSum0 w)⁻¹ * (Z w) ^ 2 ≤
      ((L_tr : ℝ) * p_hit) ^ 2 + (L_tr : ℝ) * p_hit +
      2 * (L_tr : ℝ) * ((m₀ : ℝ) * p_hit / lam + 19 * p_hit + 19 / lam)) := by
  intro k Hit Z p_hit W_A
  have hWA_nn : 0 ≤ W_A := by
    dsimp [W_A]; linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (n := A)]
  have hWA_le1 : W_A ≤ 1 := by dsimp [W_A]; linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ A by positivity]
  have hp_nn : 0 ≤ p_hit := Finset.sum_nonneg fun _ _ => by positivity
  -- Helper 1: exact marginal `∑_{w ∈ boxWords k A, Hit t w} μ(w) = W_A ^ L_tr * p_hit` for any `t < L_tr`!
  have hmarg : ∀ t < L_tr,
      ∑ w ∈ (boxWords_w273 k A).filter (Hit t), ((2 : ℝ) ^ wordSum0 w)⁻¹ = W_A ^ L_tr * p_hit := by
    intro t ht
    have hk_eq : k = t + (m₀ + (L_tr - t)) := by dsimp [k]; omega
    have hreidx : ∑ w ∈ (boxWords_w273 k A).filter (Hit t), ((2 : ℝ) ^ wordSum0 w)⁻¹ =
        ∑ w ∈ boxWords_w273 (t + (m₀ + (L_tr - t))) A,
          if ∃ j ≤ m₀, lam ≤ chronMult w (t + j) / chronMult w t then ((2 : ℝ) ^ wordSum0 w)⁻¹ else 0 := by
      rw [Finset.sum_filter, boxWords_reidx_sum_w273 hk_eq]
      refine Finset.sum_congr rfl fun w _ => ?_
      change (if ∃ j ≤ m₀, lam ≤ chronMult (fun i : Fin k => w ⟨i.val, by omega⟩) (t + j) /
            chronMult (fun i : Fin k => w ⟨i.val, by omega⟩) t
          then ((2 : ℝ) ^ wordSum0 (fun i : Fin k => w ⟨i.val, by omega⟩))⁻¹ else 0) = _
      simp only [wordSum0_reidx_w273 hk_eq, chronMult_reidx_w273 hk_eq]
    rw [hreidx, boxWords_split_sum_w273]
    have hinner1 : ∀ v₁ ∈ boxWords_w273 t A,
        ∑ v₂ ∈ boxWords_w273 (m₀ + (L_tr - t)) A,
          (if ∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 v₁ v₂) (t + j) / chronMult (concatChron_w273 v₁ v₂) t then
            ((2 : ℝ) ^ wordSum0 (concatChron_w273 v₁ v₂))⁻¹ else 0) =
        ((2 : ℝ) ^ wordSum0 v₁)⁻¹ * (W_A ^ (L_tr - t) * p_hit) := by
      intro v₁ _
      have hrew : ∀ v₂ ∈ boxWords_w273 (m₀ + (L_tr - t)) A,
          (if ∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 v₁ v₂) (t + j) / chronMult (concatChron_w273 v₁ v₂) t then
            ((2 : ℝ) ^ wordSum0 (concatChron_w273 v₁ v₂))⁻¹ else 0) =
          ((2 : ℝ) ^ wordSum0 v₁)⁻¹ *
            (if ∃ j ≤ m₀, lam ≤ chronMult v₂ j then ((2 : ℝ) ^ wordSum0 v₂)⁻¹ else 0) := fun v₂ _ => by
        have hiff : (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 v₁ v₂) (t + j) / chronMult (concatChron_w273 v₁ v₂) t) ↔
            (∃ j ≤ m₀, lam ≤ chronMult v₂ j) := by
          constructor <;> rintro ⟨j, hj, hle⟩ <;> refine ⟨j, hj, ?_⟩
          · rwa [chronMult_concatChron_right_w273 (by omega : j ≤ m₀ + (L_tr - t)),
              chronMult_concatChron_left_w273 le_rfl, mul_div_cancel_left₀ _ (by unfold chronMult; positivity)] at hle
          · rwa [chronMult_concatChron_right_w273 (by omega : j ≤ m₀ + (L_tr - t)),
              chronMult_concatChron_left_w273 le_rfl, mul_div_cancel_left₀ _ (by unfold chronMult; positivity)]
        by_cases h : ∃ j ≤ m₀, lam ≤ chronMult v₂ j
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, wordSum0_concatChron_w273, pow_add, mul_inv]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, boxWords_split_sum_w273]
      congr 1
      have hinner2 : ∀ u ∈ boxWords_w273 m₀ A,
          ∑ v₃ ∈ boxWords_w273 (L_tr - t) A,
            (if ∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 u v₃) j then
              ((2 : ℝ) ^ wordSum0 (concatChron_w273 u v₃))⁻¹ else 0) =
          W_A ^ (L_tr - t) * (if ∃ j ≤ m₀, lam ≤ chronMult u j then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0) := fun u _ => by
        have hrew2 : ∀ v₃ : Fin (L_tr - t) → ℕ,
            (if ∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 u v₃) j then
              ((2 : ℝ) ^ wordSum0 (concatChron_w273 u v₃))⁻¹ else 0) =
            ((2 : ℝ) ^ wordSum0 v₃)⁻¹ * (if ∃ j ≤ m₀, lam ≤ chronMult u j then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0) := fun v₃ => by
          have hiff2 : (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 u v₃) j) ↔ (∃ j ≤ m₀, lam ≤ chronMult u j) := by
            constructor <;> rintro ⟨j, hj, hle⟩ <;> refine ⟨j, hj, ?_⟩
            · rwa [chronMult_concatChron_left_w273 hj] at hle
            · rwa [chronMult_concatChron_left_w273 hj]
          by_cases h : ∃ j ≤ m₀, lam ≤ chronMult u j
          · rw [ite_eq_left (hiff2.mpr h), ite_eq_left h, wordSum0_concatChron_w273, pow_add, mul_inv, mul_comm]
          · rw [ite_eq_right (mt hiff2.mp h), ite_eq_right h, mul_zero]
        simp_rw [hrew2, ← Finset.sum_mul, sum_boxWords_weight_w273]; rfl
      rw [Finset.sum_congr rfl hinner2, ← Finset.mul_sum, ← Finset.sum_filter]
    rw [Finset.sum_congr rfl hinner1, ← Finset.sum_mul, sum_boxWords_weight_w273, ← mul_assoc, ← pow_add,
      Nat.add_sub_cancel' (le_of_lt ht)]
  -- Helper 2: disjoint pair `t₁ + m₀ ≤ t₂ < L_tr` has `μ(Hit t₁ ∩ Hit t₂) ≤ p_hit ^ 2`!
  have hdisj_pair : ∀ t₁ t₂ : ℕ, t₁ + m₀ ≤ t₂ → t₂ < L_tr →
      ∑ w ∈ (boxWords_w273 k A).filter (fun w => Hit t₁ w ∧ Hit t₂ w), ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤ p_hit ^ 2 := by
    intro t₁ t₂ hgap ht2
    set a := t₁ + m₀
    have hk_eq : k = a + (k - a) := by dsimp [a, k]; omega
    have hreidx : ∑ w ∈ (boxWords_w273 k A).filter (fun w => Hit t₁ w ∧ Hit t₂ w), ((2 : ℝ) ^ wordSum0 w)⁻¹ =
        ∑ w ∈ boxWords_w273 (a + (k - a)) A,
          if (∃ j ≤ m₀, lam ≤ chronMult w (t₁ + j) / chronMult w t₁) ∧
             (∃ j ≤ m₀, lam ≤ chronMult w (t₂ + j) / chronMult w t₂)
          then ((2 : ℝ) ^ wordSum0 w)⁻¹ else 0 := by
      rw [Finset.sum_filter, boxWords_reidx_sum_w273 hk_eq]
      refine Finset.sum_congr rfl fun w _ => ?_
      change (if (∃ j ≤ m₀, lam ≤ chronMult (fun i : Fin k => w ⟨i.val, by omega⟩) (t₁ + j) /
              chronMult (fun i : Fin k => w ⟨i.val, by omega⟩) t₁) ∧
            (∃ j ≤ m₀, lam ≤ chronMult (fun i : Fin k => w ⟨i.val, by omega⟩) (t₂ + j) /
              chronMult (fun i : Fin k => w ⟨i.val, by omega⟩) t₂)
          then ((2 : ℝ) ^ wordSum0 (fun i : Fin k => w ⟨i.val, by omega⟩))⁻¹ else 0) = _
      simp only [wordSum0_reidx_w273 hk_eq, chronMult_reidx_w273 hk_eq]
    rw [hreidx, boxWords_split_sum_w273]
    have hfac : ∀ v₁ ∈ boxWords_w273 a A,
        ∑ v₂ ∈ boxWords_w273 (k - a) A,
          (if (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 v₁ v₂) (t₁ + j) / chronMult (concatChron_w273 v₁ v₂) t₁) ∧
              (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 v₁ v₂) (t₂ + j) / chronMult (concatChron_w273 v₁ v₂) t₂)
          then ((2 : ℝ) ^ wordSum0 (concatChron_w273 v₁ v₂))⁻¹ else 0) =
        (if ∃ j ≤ m₀, lam ≤ chronMult v₁ (t₁ + j) / chronMult v₁ t₁ then ((2 : ℝ) ^ wordSum0 v₁)⁻¹ else 0) *
        (∑ v₂ ∈ (boxWords_w273 (k - a) A).filter (fun v₂ => ∃ j ≤ m₀, lam ≤ chronMult v₂ ((t₂ - a) + j) / chronMult v₂ (t₂ - a)),
          ((2 : ℝ) ^ wordSum0 v₂)⁻¹) := by
      intro v₁ _; rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      have hiff1 : (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 v₁ v₂) (t₁ + j) / chronMult (concatChron_w273 v₁ v₂) t₁) ↔
          (∃ j ≤ m₀, lam ≤ chronMult v₁ (t₁ + j) / chronMult v₁ t₁) := by
        constructor <;> rintro ⟨j, hj, hle⟩ <;> refine ⟨j, hj, ?_⟩
        · rwa [chronMult_concatChron_left_w273 (by dsimp [a]; omega), chronMult_concatChron_left_w273 (by dsimp [a]; omega)] at hle
        · rwa [chronMult_concatChron_left_w273 (by dsimp [a]; omega), chronMult_concatChron_left_w273 (by dsimp [a]; omega)]
      have hiff2 : (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 v₁ v₂) (t₂ + j) / chronMult (concatChron_w273 v₁ v₂) t₂) ↔
          (∃ j ≤ m₀, lam ≤ chronMult v₂ ((t₂ - a) + j) / chronMult v₂ (t₂ - a)) := by
        have hden : chronMult (concatChron_w273 v₁ v₂) t₂ = chronMult v₁ a * chronMult v₂ (t₂ - a) := by
          rw [← chronMult_concatChron_right_w273 (by dsimp [a, k]; omega), Nat.add_sub_cancel' hgap]
        constructor <;> rintro ⟨j, hj, hle⟩ <;> refine ⟨j, hj, ?_⟩
        · have hnum : chronMult (concatChron_w273 v₁ v₂) (t₂ + j) = chronMult v₁ a * chronMult v₂ ((t₂ - a) + j) := by
            rw [← chronMult_concatChron_right_w273 (by dsimp [a, k]; omega), show a + ((t₂ - a) + j) = t₂ + j by omega]
          rw [hnum, hden, mul_div_mul_left _ _ (by unfold chronMult; positivity)] at hle; exact hle
        · have hnum : chronMult (concatChron_w273 v₁ v₂) (t₂ + j) = chronMult v₁ a * chronMult v₂ ((t₂ - a) + j) := by
            rw [← chronMult_concatChron_right_w273 (by dsimp [a, k]; omega), show a + ((t₂ - a) + j) = t₂ + j by omega]
          rw [hnum, hden, mul_div_mul_left _ _ (by unfold chronMult; positivity)]; exact hle
      by_cases h1 : ∃ j ≤ m₀, lam ≤ chronMult v₁ (t₁ + j) / chronMult v₁ t₁
      · by_cases h2 : ∃ j ≤ m₀, lam ≤ chronMult v₂ ((t₂ - a) + j) / chronMult v₂ (t₂ - a)
        · rw [ite_eq_left ⟨hiff1.mpr h1, hiff2.mpr h2⟩, ite_eq_left h1, ite_eq_left h2, wordSum0_concatChron_w273, pow_add, mul_inv]
        · rw [ite_eq_right (fun h => h2 (hiff2.mp h.2)), ite_eq_right h2, mul_zero]
      · rw [ite_eq_right (fun h => h1 (hiff1.mp h.1)), ite_eq_right h1, zero_mul]
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, ← Finset.sum_filter]
    -- Each factor is a shifted copy of `p_hit` multiplied by `W_A^{...} ≤ 1`!
    have hfac1 : ∑ v₁ ∈ (boxWords_w273 a A).filter (fun v₁ => ∃ j ≤ m₀, lam ≤ chronMult v₁ (t₁ + j) / chronMult v₁ t₁),
          ((2 : ℝ) ^ wordSum0 v₁)⁻¹ ≤ p_hit := by
      rw [Finset.sum_filter]; dsimp only [a]; rw [boxWords_split_sum_w273]
      have hstep : ∀ u₁ ∈ boxWords_w273 t₁ A,
          ∑ u₂ ∈ boxWords_w273 m₀ A,
            (if ∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 u₁ u₂) (t₁ + j) / chronMult (concatChron_w273 u₁ u₂) t₁ then
              ((2 : ℝ) ^ wordSum0 (concatChron_w273 u₁ u₂))⁻¹ else 0) =
          ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * p_hit := fun u₁ _ => by
        dsimp only [p_hit]; rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₂ _ => ?_
        have hiff : (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 u₁ u₂) (t₁ + j) / chronMult (concatChron_w273 u₁ u₂) t₁) ↔
            (∃ j ≤ m₀, lam ≤ chronMult u₂ j) := by
          constructor <;> rintro ⟨j, hj, hle⟩ <;> refine ⟨j, hj, ?_⟩
          · rwa [chronMult_concatChron_right_w273 hj, chronMult_concatChron_left_w273 le_rfl,
              mul_div_cancel_left₀ _ (by unfold chronMult; positivity)] at hle
          · rwa [chronMult_concatChron_right_w273 hj, chronMult_concatChron_left_w273 le_rfl,
              mul_div_cancel_left₀ _ (by unfold chronMult; positivity)]
        by_cases h : ∃ j ≤ m₀, lam ≤ chronMult u₂ j
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, wordSum0_concatChron_w273, pow_add, mul_inv]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul]
      exact mul_le_of_le_one_left hp_nn (sum_boxWords_weight_le_one_w273 t₁ A)
    have hfac2 : ∑ v₂ ∈ (boxWords_w273 (k - a) A).filter (fun v₂ => ∃ j ≤ m₀, lam ≤ chronMult v₂ ((t₂ - a) + j) / chronMult v₂ (t₂ - a)),
          ((2 : ℝ) ^ wordSum0 v₂)⁻¹ ≤ p_hit := by
      set s := t₂ - a
      have hka : k - a = s + (m₀ + (k - a - s - m₀)) := by dsimp [s, a, k]; omega
      have hre : ∑ v₂ ∈ (boxWords_w273 (k - a) A).filter (fun v₂ => ∃ j ≤ m₀, lam ≤ chronMult v₂ (s + j) / chronMult v₂ s),
            ((2 : ℝ) ^ wordSum0 v₂)⁻¹ =
          ∑ v₂ ∈ boxWords_w273 (s + (m₀ + (k - a - s - m₀))) A,
            if ∃ j ≤ m₀, lam ≤ chronMult v₂ (s + j) / chronMult v₂ s then ((2 : ℝ) ^ wordSum0 v₂)⁻¹ else 0 := by
        rw [Finset.sum_filter, boxWords_reidx_sum_w273 hka]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        simp only [wordSum0_reidx_w273 hka, chronMult_reidx_w273 hka]
      rw [hre, boxWords_split_sum_w273]
      have hstep1 : ∀ u₁ ∈ boxWords_w273 s A,
          ∑ u₂ ∈ boxWords_w273 (m₀ + (k - a - s - m₀)) A,
            (if ∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 u₁ u₂) (s + j) / chronMult (concatChron_w273 u₁ u₂) s then
              ((2 : ℝ) ^ wordSum0 (concatChron_w273 u₁ u₂))⁻¹ else 0) ≤
          ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * p_hit := fun u₁ _ => by
        have hrew : ∀ u₂ ∈ boxWords_w273 (m₀ + (k - a - s - m₀)) A,
            (if ∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 u₁ u₂) (s + j) / chronMult (concatChron_w273 u₁ u₂) s then
              ((2 : ℝ) ^ wordSum0 (concatChron_w273 u₁ u₂))⁻¹ else 0) =
            ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * (if ∃ j ≤ m₀, lam ≤ chronMult u₂ j then ((2 : ℝ) ^ wordSum0 u₂)⁻¹ else 0) := fun u₂ _ => by
          have hiff : (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 u₁ u₂) (s + j) / chronMult (concatChron_w273 u₁ u₂) s) ↔
              (∃ j ≤ m₀, lam ≤ chronMult u₂ j) := by
            constructor <;> rintro ⟨j, hj, hle⟩ <;> refine ⟨j, hj, ?_⟩
            · rwa [chronMult_concatChron_right_w273 (by omega : j ≤ m₀ + (k - a - s - m₀)),
                chronMult_concatChron_left_w273 le_rfl, mul_div_cancel_left₀ _ (by unfold chronMult; positivity)] at hle
            · rwa [chronMult_concatChron_right_w273 (by omega : j ≤ m₀ + (k - a - s - m₀)),
                chronMult_concatChron_left_w273 le_rfl, mul_div_cancel_left₀ _ (by unfold chronMult; positivity)]
          by_cases h : ∃ j ≤ m₀, lam ≤ chronMult u₂ j
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, wordSum0_concatChron_w273, pow_add, mul_inv]
          · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, boxWords_split_sum_w273]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hstep2 : ∀ w₁ ∈ boxWords_w273 m₀ A,
            ∑ w₂ ∈ boxWords_w273 (k - a - s - m₀) A,
              (if ∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 w₁ w₂) j then ((2 : ℝ) ^ wordSum0 (concatChron_w273 w₁ w₂))⁻¹ else 0) ≤
            (if ∃ j ≤ m₀, lam ≤ chronMult w₁ j then ((2 : ℝ) ^ wordSum0 w₁)⁻¹ else 0) := fun w₁ _ => by
          have hrew2 : ∀ w₂ : Fin (k - a - s - m₀) → ℕ,
              (if ∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 w₁ w₂) j then ((2 : ℝ) ^ wordSum0 (concatChron_w273 w₁ w₂))⁻¹ else 0) =
              ((2 : ℝ) ^ wordSum0 w₂)⁻¹ * (if ∃ j ≤ m₀, lam ≤ chronMult w₁ j then ((2 : ℝ) ^ wordSum0 w₁)⁻¹ else 0) := fun w₂ => by
            have hiff2 : (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 w₁ w₂) j) ↔ (∃ j ≤ m₀, lam ≤ chronMult w₁ j) := by
              constructor <;> rintro ⟨j, hj, hle⟩ <;> refine ⟨j, hj, ?_⟩
              · rwa [chronMult_concatChron_left_w273 hj] at hle
              · rwa [chronMult_concatChron_left_w273 hj]
            by_cases h : ∃ j ≤ m₀, lam ≤ chronMult w₁ j
            · rw [ite_eq_left (hiff2.mpr h), ite_eq_left h, wordSum0_concatChron_w273, pow_add, mul_inv, mul_comm]
            · rw [ite_eq_right (mt hiff2.mp h), ite_eq_right h, mul_zero]
          simp_rw [hrew2, ← Finset.sum_mul]
          exact mul_le_of_le_one_left (by split_ifs <;> positivity) (sum_boxWords_weight_le_one_w273 _ A)
        exact (Finset.sum_le_sum hstep2).trans (by dsimp [p_hit]; rw [Finset.sum_filter])
      exact (Finset.sum_le_sum hstep1).trans (by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hp_nn (sum_boxWords_weight_le_one_w273 s A))
    rw [sq]; exact mul_le_mul hfac1 hfac2 (Finset.sum_nonneg fun _ _ => by positivity) hp_nn
  -- Helper 3: overlapping pair `1 ≤ d = t₂ - t₁ < m₀` has `μ(Hit t₁ ∩ Hit t₂) ≤ p_hit / lam + (19/20)^d * p_hit + (19/20)^d / lam`!
  have hoverlap_pair : ∀ t₁ d : ℕ, 1 ≤ d → d < m₀ → t₁ + d < L_tr →
      ∑ w ∈ (boxWords_w273 k A).filter (fun w => Hit t₁ w ∧ Hit (t₁ + d) w), ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤
        p_hit / lam + (19 / 20 : ℝ) ^ d * p_hit + (19 / 20 : ℝ) ^ d / lam := by
    intro t₁ d hd1 hdm ht1d
    have hk_eq : k = t₁ + ((d + m₀) + (L_tr - t₁ - d)) := by dsimp [k]; omega
    have hreidx : ∑ w ∈ (boxWords_w273 k A).filter (fun w => Hit t₁ w ∧ Hit (t₁ + d) w), ((2 : ℝ) ^ wordSum0 w)⁻¹ =
        ∑ w ∈ boxWords_w273 (t₁ + ((d + m₀) + (L_tr - t₁ - d))) A,
          if (∃ j ≤ m₀, lam ≤ chronMult w (t₁ + j) / chronMult w t₁) ∧
             (∃ j ≤ m₀, lam ≤ chronMult w (t₁ + d + j) / chronMult w (t₁ + d))
          then ((2 : ℝ) ^ wordSum0 w)⁻¹ else 0 := by
      rw [Finset.sum_filter, boxWords_reidx_sum_w273 hk_eq]
      refine Finset.sum_congr rfl fun w _ => ?_
      change (if (∃ j ≤ m₀, lam ≤ chronMult (fun i : Fin k => w ⟨i.val, by omega⟩) (t₁ + j) /
              chronMult (fun i : Fin k => w ⟨i.val, by omega⟩) t₁) ∧
            (∃ j ≤ m₀, lam ≤ chronMult (fun i : Fin k => w ⟨i.val, by omega⟩) (t₁ + d + j) /
              chronMult (fun i : Fin k => w ⟨i.val, by omega⟩) (t₁ + d))
          then ((2 : ℝ) ^ wordSum0 (fun i : Fin k => w ⟨i.val, by omega⟩))⁻¹ else 0) = _
      simp only [wordSum0_reidx_w273 hk_eq, chronMult_reidx_w273 hk_eq]
    rw [hreidx, boxWords_split_sum_w273]
    -- Strip outer blocks `t₁` and `L_tr - t₁ - d` (weights ≤ 1) down to `u ∈ boxWords_w273 (d + m₀) A`!
    have hstrip : ∑ v₁ ∈ boxWords_w273 t₁ A, ∑ v₂ ∈ boxWords_w273 ((d + m₀) + (L_tr - t₁ - d)) A,
          (if (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 v₁ v₂) (t₁ + j) / chronMult (concatChron_w273 v₁ v₂) t₁) ∧
              (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 v₁ v₂) (t₁ + d + j) / chronMult (concatChron_w273 v₁ v₂) (t₁ + d))
          then ((2 : ℝ) ^ wordSum0 (concatChron_w273 v₁ v₂))⁻¹ else 0) ≤
        ∑ u ∈ boxWords_w273 (d + m₀) A,
          if (∃ j ≤ m₀, lam ≤ chronMult u j) ∧ (∃ j ≤ m₀, lam ≤ chronMult u (d + j) / chronMult u d)
          then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0 := by
      have h1 : ∀ v₁ ∈ boxWords_w273 t₁ A,
          ∑ v₂ ∈ boxWords_w273 ((d + m₀) + (L_tr - t₁ - d)) A,
            (if (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 v₁ v₂) (t₁ + j) / chronMult (concatChron_w273 v₁ v₂) t₁) ∧
                (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 v₁ v₂) (t₁ + d + j) / chronMult (concatChron_w273 v₁ v₂) (t₁ + d))
            then ((2 : ℝ) ^ wordSum0 (concatChron_w273 v₁ v₂))⁻¹ else 0) ≤
          ((2 : ℝ) ^ wordSum0 v₁)⁻¹ * ∑ u ∈ boxWords_w273 (d + m₀) A,
            if (∃ j ≤ m₀, lam ≤ chronMult u j) ∧ (∃ j ≤ m₀, lam ≤ chronMult u (d + j) / chronMult u d)
            then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0 := fun v₁ _ => by
        rw [boxWords_split_sum_w273, Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        have hrew : ∀ v₃ : Fin (L_tr - t₁ - d) → ℕ,
            (if (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 v₁ (concatChron_w273 u v₃)) (t₁ + j) /
                  chronMult (concatChron_w273 v₁ (concatChron_w273 u v₃)) t₁) ∧
                (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 v₁ (concatChron_w273 u v₃)) (t₁ + d + j) /
                  chronMult (concatChron_w273 v₁ (concatChron_w273 u v₃)) (t₁ + d))
            then ((2 : ℝ) ^ wordSum0 (concatChron_w273 v₁ (concatChron_w273 u v₃)))⁻¹ else 0) =
            ((2 : ℝ) ^ wordSum0 v₃)⁻¹ * (((2 : ℝ) ^ wordSum0 v₁)⁻¹ *
              (if (∃ j ≤ m₀, lam ≤ chronMult u j) ∧ (∃ j ≤ m₀, lam ≤ chronMult u (d + j) / chronMult u d)
              then ((2 : ℝ) ^ wordSum0 u)⁻¹ else 0)) := fun v₃ => by
          have hiff : ((∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 v₁ (concatChron_w273 u v₃)) (t₁ + j) /
                  chronMult (concatChron_w273 v₁ (concatChron_w273 u v₃)) t₁) ∧
                (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 v₁ (concatChron_w273 u v₃)) (t₁ + d + j) /
                  chronMult (concatChron_w273 v₁ (concatChron_w273 u v₃)) (t₁ + d))) ↔
              ((∃ j ≤ m₀, lam ≤ chronMult u j) ∧ (∃ j ≤ m₀, lam ≤ chronMult u (d + j) / chronMult u d)) := by
            have ha1 : ∀ j ≤ m₀, chronMult (concatChron_w273 v₁ (concatChron_w273 u v₃)) (t₁ + j) /
                chronMult (concatChron_w273 v₁ (concatChron_w273 u v₃)) t₁ = chronMult u j := fun j hj => by
              rw [chronMult_concatChron_right_w273 (by omega : j ≤ (d + m₀) + (L_tr - t₁ - d)),
                chronMult_concatChron_left_w273 le_rfl, mul_div_cancel_left₀ _ (by unfold chronMult; positivity),
                chronMult_concatChron_left_w273 (by omega : j ≤ d + m₀)]
            have ha2 : ∀ j ≤ m₀, chronMult (concatChron_w273 v₁ (concatChron_w273 u v₃)) (t₁ + d + j) /
                chronMult (concatChron_w273 v₁ (concatChron_w273 u v₃)) (t₁ + d) = chronMult u (d + j) / chronMult u d := fun j hj => by
              rw [show t₁ + d + j = t₁ + (d + j) by omega,
                chronMult_concatChron_right_w273 (by omega : d + j ≤ (d + m₀) + (L_tr - t₁ - d)),
                chronMult_concatChron_right_w273 (by omega : d ≤ (d + m₀) + (L_tr - t₁ - d)),
                mul_div_mul_left _ _ (by unfold chronMult; positivity),
                chronMult_concatChron_left_w273 (by omega : d + j ≤ d + m₀),
                chronMult_concatChron_left_w273 (by omega : d ≤ d + m₀)]
            constructor
            · rintro ⟨⟨j₁, hj₁, h1⟩, ⟨j₂, hj₂, h2⟩⟩; rw [ha1 j₁ hj₁] at h1; rw [ha2 j₂ hj₂] at h2; exact ⟨⟨j₁, hj₁, h1⟩, ⟨j₂, hj₂, h2⟩⟩
            · rintro ⟨⟨j₁, hj₁, h1⟩, ⟨j₂, hj₂, h2⟩⟩; exact ⟨⟨j₁, hj₁, by rwa [ha1 j₁ hj₁]⟩, ⟨j₂, hj₂, by rwa [ha2 j₂ hj₂]⟩⟩
          by_cases h : (∃ j ≤ m₀, lam ≤ chronMult u j) ∧ (∃ j ≤ m₀, lam ≤ chronMult u (d + j) / chronMult u d)
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, wordSum0_concatChron_w273, wordSum0_concatChron_w273,
              pow_add, pow_add, mul_inv, mul_inv]; ring
          · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero, mul_zero]
        simp_rw [hrew, ← Finset.sum_mul]
        exact mul_le_of_le_one_left (by split_ifs <;> positivity) (sum_boxWords_weight_le_one_w273 _ A)
      exact (Finset.sum_le_sum h1).trans (by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (sum_boxWords_weight_le_one_w273 t₁ A))
    refine hstrip.trans ?_
    -- Split `u ∈ boxWords_w273 (d + m₀) A` into `u₁ ∈ boxWords_w273 d A` and `u₂ ∈ boxWords_w273 m₀ A`!
    rw [boxWords_split_sum_w273]
    have h3ev : ∀ u₁ ∈ boxWords_w273 d A,
        ∑ u₂ ∈ boxWords_w273 m₀ A,
          (if (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 u₁ u₂) j) ∧
              (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 u₁ u₂) (d + j) / chronMult (concatChron_w273 u₁ u₂) d)
          then ((2 : ℝ) ^ wordSum0 (concatChron_w273 u₁ u₂))⁻¹ else 0) ≤
        ((if ∃ j ≤ d, lam ≤ chronMult u₁ j then ((2 : ℝ) ^ wordSum0 u₁)⁻¹ else 0) * p_hit) +
        (((2 : ℝ) ^ wordSum0 u₁)⁻¹ * Real.sqrt (chronMult u₁ d) * p_hit) +
        (((2 : ℝ) ^ wordSum0 u₁)⁻¹ * Real.sqrt (chronMult u₁ d) / lam) := by
      intro u₁ _
      have hcm1_pos : 0 < chronMult u₁ d := by unfold chronMult; positivity
      -- Pointwise indicator split on `(u₁, u₂)` into Event 1 + Event 2 + Event 3!
      have hpt : ∀ u₂ ∈ boxWords_w273 m₀ A,
          (if (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 u₁ u₂) j) ∧
              (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 u₁ u₂) (d + j) / chronMult (concatChron_w273 u₁ u₂) d)
          then ((2 : ℝ) ^ wordSum0 (concatChron_w273 u₁ u₂))⁻¹ else 0) ≤
          (if (∃ j ≤ d, lam ≤ chronMult u₁ j) ∧ (∃ j ≤ m₀, lam ≤ chronMult u₂ j)
            then ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 u₂)⁻¹ else 0) +
          (if 1 ≤ chronMult u₁ d ∧ (∃ j ≤ m₀, lam ≤ chronMult u₂ j)
            then ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 u₂)⁻¹ else 0) +
          (if chronMult u₁ d < 1 ∧ (∃ r ≤ m₀, lam ≤ chronMult u₁ d * chronMult u₂ r)
            then ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 u₂)⁻¹ else 0) := by
        intro u₂ _
        by_cases hcond : (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 u₁ u₂) j) ∧
            (∃ j ≤ m₀, lam ≤ chronMult (concatChron_w273 u₁ u₂) (d + j) / chronMult (concatChron_w273 u₁ u₂) d)
        · rw [ite_eq_left hcond, wordSum0_concatChron_w273, pow_add, mul_inv]
          rcases hcond with ⟨⟨j₁, hj₁, hle1⟩, ⟨j₂, hj₂, hle2⟩⟩
          have hhit2 : ∃ j ≤ m₀, lam ≤ chronMult u₂ j := by
            refine ⟨j₂, hj₂, ?_⟩
            rwa [chronMult_concatChron_right_w273 hj₂, chronMult_concatChron_left_w273 le_rfl,
              mul_div_cancel_left₀ _ hcm1_pos.ne'] at hle2
          have hnn1 : 0 ≤ if (∃ j ≤ d, lam ≤ chronMult u₁ j) ∧ (∃ j ≤ m₀, lam ≤ chronMult u₂ j)
              then ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 u₂)⁻¹ else 0 := by split_ifs <;> positivity
          have hnn2 : 0 ≤ if 1 ≤ chronMult u₁ d ∧ (∃ j ≤ m₀, lam ≤ chronMult u₂ j)
              then ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 u₂)⁻¹ else 0 := by split_ifs <;> positivity
          have hnn3 : 0 ≤ if chronMult u₁ d < 1 ∧ (∃ r ≤ m₀, lam ≤ chronMult u₁ d * chronMult u₂ r)
              then ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 u₂)⁻¹ else 0 := by split_ifs <;> positivity
          by_cases hj1_le : j₁ ≤ d
          · have hev1 : (∃ j ≤ d, lam ≤ chronMult u₁ j) ∧ (∃ j ≤ m₀, lam ≤ chronMult u₂ j) :=
              ⟨⟨j₁, hj1_le, by rwa [chronMult_concatChron_left_w273 hj1_le] at hle1⟩, hhit2⟩
            rw [ite_eq_left hev1]; linarith
          · push Not at hj1_le
            by_cases hge1 : 1 ≤ chronMult u₁ d
            · rw [show (if 1 ≤ chronMult u₁ d ∧ (∃ j ≤ m₀, lam ≤ chronMult u₂ j)
                  then ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 u₂)⁻¹ else 0) =
                  ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 u₂)⁻¹ from ite_eq_left ⟨hge1, hhit2⟩]
              linarith
            · push Not at hge1
              have hev3 : chronMult u₁ d < 1 ∧ (∃ r ≤ m₀, lam ≤ chronMult u₁ d * chronMult u₂ r) := by
                refine ⟨hge1, j₁ - d, by omega, ?_⟩
                rw [show j₁ = d + (j₁ - d) by omega, chronMult_concatChron_right_w273 (by omega : j₁ - d ≤ m₀)] at hle1
                exact hle1
              simp only [hev3, and_self, ↓reduceIte]; linarith
        · rw [ite_eq_right hcond]
          have hnn1 : 0 ≤ if (∃ j ≤ d, lam ≤ chronMult u₁ j) ∧ (∃ j ≤ m₀, lam ≤ chronMult u₂ j)
              then ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 u₂)⁻¹ else 0 := by split_ifs <;> positivity
          have hnn2 : 0 ≤ if 1 ≤ chronMult u₁ d ∧ (∃ j ≤ m₀, lam ≤ chronMult u₂ j)
              then ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 u₂)⁻¹ else 0 := by split_ifs <;> positivity
          have hnn3 : 0 ≤ if chronMult u₁ d < 1 ∧ (∃ r ≤ m₀, lam ≤ chronMult u₁ d * chronMult u₂ r)
              then ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 u₂)⁻¹ else 0 := by split_ifs <;> positivity
          linarith
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      refine add_le_add (add_le_add ?_ ?_) ?_
      · -- Event 1 sum over `u₂`:
        by_cases h1 : ∃ j ≤ d, lam ≤ chronMult u₁ j
        · rw [ite_eq_left h1]; dsimp only [p_hit]; rw [Finset.sum_filter, Finset.mul_sum]
          exact le_of_eq (Finset.sum_congr rfl fun u₂ _ => by by_cases h2 : ∃ j ≤ m₀, lam ≤ chronMult u₂ j <;> simp [h1, h2])
        · rw [ite_eq_right h1, zero_mul]; exact le_of_eq (Finset.sum_eq_zero fun u₂ _ => by simp [h1])
      · -- Event 2 sum over `u₂`:
        by_cases hge1 : 1 ≤ chronMult u₁ d
        · have heq2 : ∑ u₂ ∈ boxWords_w273 m₀ A,
              (if 1 ≤ chronMult u₁ d ∧ (∃ j ≤ m₀, lam ≤ chronMult u₂ j)
              then ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 u₂)⁻¹ else 0) =
            ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * p_hit := by
            dsimp only [p_hit]; rw [Finset.sum_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun u₂ _ => by by_cases h2 : ∃ j ≤ m₀, lam ≤ chronMult u₂ j <;> simp [hge1, h2]
          rw [heq2]
          have hsq1 : 1 ≤ Real.sqrt (chronMult u₁ d) := Real.one_le_sqrt.mpr hge1
          have : ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * p_hit = ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * 1 * p_hit := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq1 (by positivity)) hp_nn
        · rw [Finset.sum_eq_zero fun u₂ _ => by simp [hge1]]; positivity
      · -- Event 3 sum over `u₂`: `≤`-Doob + `c < 1 → c ≤ √c`!
        by_cases hlt1 : chronMult u₁ d < 1
        · have heq3 : ∑ u₂ ∈ boxWords_w273 m₀ A,
              (if chronMult u₁ d < 1 ∧ (∃ r ≤ m₀, lam ≤ chronMult u₁ d * chronMult u₂ r)
              then ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * ((2 : ℝ) ^ wordSum0 u₂)⁻¹ else 0) =
            ((2 : ℝ) ^ wordSum0 u₁)⁻¹ *
              ∑ u₂ ∈ (boxWords_w273 m₀ A).filter (fun u₂ => ∃ r ≤ m₀, lam ≤ chronMult u₁ d * chronMult u₂ r),
                ((2 : ℝ) ^ wordSum0 u₂)⁻¹ := by
            rw [Finset.sum_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun u₂ _ => by by_cases h3 : ∃ r ≤ m₀, lam ≤ chronMult u₁ d * chronMult u₂ r <;> simp [hlt1, h3]
          rw [heq3]
          have hdoob := finite_doob_syracuse_box_le_w273 m₀ A (chronMult u₁ d) lam hcm1_pos (by linarith)
          have hcle : chronMult u₁ d ≤ Real.sqrt (chronMult u₁ d) := by
            have hsq : (chronMult u₁ d) ^ 2 ≤ chronMult u₁ d := by nlinarith
            calc chronMult u₁ d = Real.sqrt ((chronMult u₁ d) ^ 2) := (Real.sqrt_sq hcm1_pos.le).symm
              _ ≤ Real.sqrt (chronMult u₁ d) := Real.sqrt_le_sqrt hsq
          calc _ ≤ ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * (chronMult u₁ d / lam) := mul_le_mul_of_nonneg_left hdoob (by positivity)
            _ = ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * chronMult u₁ d / lam := by ring
            _ ≤ ((2 : ℝ) ^ wordSum0 u₁)⁻¹ * Real.sqrt (chronMult u₁ d) / lam :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcle (by positivity)) (by linarith)
        · rw [Finset.sum_eq_zero fun u₂ _ => by simp [hlt1]]; positivity
    refine (Finset.sum_le_sum h3ev).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div,
      ← Finset.sum_filter]
    have hdoob_d : ∑ u₁ ∈ (boxWords_w273 d A).filter (fun u₁ => ∃ j ≤ d, lam ≤ chronMult u₁ j),
          ((2 : ℝ) ^ wordSum0 u₁)⁻¹ ≤ 1 / lam := by
      simpa only [one_mul] using finite_doob_syracuse_box_le_w273 d A 1 lam one_pos (by linarith)
    have hsqrt_d := boxWords_sqrt_chronMult_le_w273 d A
    have ht1 : (∑ u₁ ∈ (boxWords_w273 d A).filter (fun u₁ => ∃ j ≤ d, lam ≤ chronMult u₁ j),
          ((2 : ℝ) ^ wordSum0 u₁)⁻¹) * p_hit ≤ p_hit / lam := by
      calc _ ≤ (1 / lam) * p_hit := mul_le_mul_of_nonneg_right hdoob_d hp_nn
        _ = p_hit / lam := by ring
    have ht2 := mul_le_mul_of_nonneg_right hsqrt_d hp_nn
    have ht3 := div_le_div_of_nonneg_right hsqrt_d (by linarith : 0 ≤ lam)
    linarith
  -- Assemble First Moment and Second Moment!
  constructor
  · have hswap : ∑ w ∈ boxWords_w273 k A, ((2 : ℝ) ^ wordSum0 w)⁻¹ * Z w =
        ∑ t ∈ Finset.range L_tr, ∑ w ∈ (boxWords_w273 k A).filter (Hit t), ((2 : ℝ) ^ wordSum0 w)⁻¹ := by
      dsimp only [Z]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
    rw [hswap, Finset.sum_congr rfl fun t ht => hmarg t (Finset.mem_range.mp ht),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  · have hswap2 : ∑ w ∈ boxWords_w273 k A, ((2 : ℝ) ^ wordSum0 w)⁻¹ * (Z w) ^ 2 =
        ∑ t₁ ∈ Finset.range L_tr, ∑ t₂ ∈ Finset.range L_tr,
          ∑ w ∈ (boxWords_w273 k A).filter (fun w => Hit t₁ w ∧ Hit t₂ w), ((2 : ℝ) ^ wordSum0 w)⁻¹ := by
      dsimp only [Z]
      have hexp : ∀ w ∈ boxWords_w273 k A, ((2 : ℝ) ^ wordSum0 w)⁻¹ * (∑ t ∈ Finset.range L_tr, if Hit t w then (1 : ℝ) else 0) ^ 2 =
          ∑ t₁ ∈ Finset.range L_tr, ∑ t₂ ∈ Finset.range L_tr,
            if Hit t₁ w ∧ Hit t₂ w then ((2 : ℝ) ^ wordSum0 w)⁻¹ else 0 := fun w _ => by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t₂ _ => by by_cases h1 : Hit t₁ w <;> by_cases h2 : Hit t₂ w <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t₂ _ => (Finset.sum_filter _ _).symm
    rw [hswap2]
    -- Bound each `(t₁, t₂)` pair by its regime indicator sum!
    have hpair_le : ∀ t₁ ∈ Finset.range L_tr, ∀ t₂ ∈ Finset.range L_tr,
        ∑ w ∈ (boxWords_w273 k A).filter (fun w => Hit t₁ w ∧ Hit t₂ w), ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤
        p_hit ^ 2 + (if t₁ = t₂ then p_hit else 0) +
        (if t₁ < t₂ ∧ t₂ < t₁ + m₀ then p_hit / lam + (19 / 20 : ℝ) ^ (t₂ - t₁) * p_hit + (19 / 20 : ℝ) ^ (t₂ - t₁) / lam else 0) +
        (if t₂ < t₁ ∧ t₁ < t₂ + m₀ then p_hit / lam + (19 / 20 : ℝ) ^ (t₁ - t₂) * p_hit + (19 / 20 : ℝ) ^ (t₁ - t₂) / lam else 0) := by
      intro t₁ ht1 t₂ ht2
      have ht1L := Finset.mem_range.mp ht1; have ht2L := Finset.mem_range.mp ht2
      have hnn1 : 0 ≤ p_hit ^ 2 := by positivity
      have hnn2 : 0 ≤ if t₁ = t₂ then p_hit else 0 := by split_ifs <;> positivity
      have hnn3 : 0 ≤ if t₁ < t₂ ∧ t₂ < t₁ + m₀ then p_hit / lam + (19 / 20 : ℝ) ^ (t₂ - t₁) * p_hit + (19 / 20 : ℝ) ^ (t₂ - t₁) / lam else 0 := by
        split_ifs <;> positivity
      have hnn4 : 0 ≤ if t₂ < t₁ ∧ t₁ < t₂ + m₀ then p_hit / lam + (19 / 20 : ℝ) ^ (t₁ - t₂) * p_hit + (19 / 20 : ℝ) ^ (t₁ - t₂) / lam else 0 := by
        split_ifs <;> positivity
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · by_cases hgap : t₁ + m₀ ≤ t₂
        · linarith [hdisj_pair t₁ t₂ hgap ht2L]
        · push Not at hgap
          have hov := hoverlap_pair t₁ (t₂ - t₁) (by omega) (by omega) (by omega)
          rw [Nat.add_sub_cancel' hlt.le] at hov
          have hcond : t₁ < t₂ ∧ t₂ < t₁ + m₀ := ⟨hlt, hgap⟩
          simp only [hcond, and_self, ↓reduceIte]; linarith
      · rw [ite_eq_left rfl]
        have hdiag : ∑ w ∈ (boxWords_w273 k A).filter (fun w => Hit t₁ w ∧ Hit t₁ w), ((2 : ℝ) ^ wordSum0 w)⁻¹ =
            W_A ^ L_tr * p_hit := by
          have heq : (boxWords_w273 k A).filter (fun w => Hit t₁ w ∧ Hit t₁ w) = (boxWords_w273 k A).filter (Hit t₁) := by
            ext w; simp only [Finset.mem_filter, and_self]
          rw [heq]; exact hmarg t₁ ht1L
        have hle_p : W_A ^ L_tr * p_hit ≤ p_hit := mul_le_of_le_one_left hp_nn (pow_le_one₀ hWA_nn hWA_le1)
        linarith
      · by_cases hgap : t₂ + m₀ ≤ t₁
        · have hsym : (boxWords_w273 k A).filter (fun w => Hit t₁ w ∧ Hit t₂ w) =
              (boxWords_w273 k A).filter (fun w => Hit t₂ w ∧ Hit t₁ w) := by ext w; simp only [Finset.mem_filter, and_comm]
          rw [hsym]; linarith [hdisj_pair t₂ t₁ hgap ht1L]
        · push Not at hgap
          have hsym : (boxWords_w273 k A).filter (fun w => Hit t₁ w ∧ Hit t₂ w) =
              (boxWords_w273 k A).filter (fun w => Hit t₂ w ∧ Hit t₁ w) := by ext w; simp only [Finset.mem_filter, and_comm]
          rw [hsym]
          have hov := hoverlap_pair t₂ (t₁ - t₂) (by omega) (by omega) (by omega)
          rw [Nat.add_sub_cancel' hgt.le] at hov
          have hcond : t₂ < t₁ ∧ t₁ < t₂ + m₀ := ⟨hgt, hgap⟩
          simp only [hcond, and_self, ↓reduceIte]; linarith
    have hsum_all := Finset.sum_le_sum fun t₁ ht1 => Finset.sum_le_sum fun t₂ ht2 => hpair_le t₁ ht1 t₂ ht2
    simp_rw [Finset.sum_add_distrib] at hsum_all
    have hs1 : ∑ _t₁ ∈ Finset.range L_tr, ∑ _t₂ ∈ Finset.range L_tr, p_hit ^ 2 = ((L_tr : ℝ) * p_hit) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hs2 : ∑ t₁ ∈ Finset.range L_tr, ∑ t₂ ∈ Finset.range L_tr, (if t₁ = t₂ then p_hit else 0) = (L_tr : ℝ) * p_hit := by
      have hin : ∀ t₁ ∈ Finset.range L_tr, ∑ t₂ ∈ Finset.range L_tr, (if t₁ = t₂ then p_hit else 0) = p_hit := fun t₁ ht1 => by
        rw [Finset.sum_ite_eq, ite_eq_left ht1]
      rw [Finset.sum_congr rfl hin, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hgeo19 : ∑ d ∈ Finset.Ico 1 m₀, (19 / 20 : ℝ) ^ d ≤ 19 := by
      have hsh : ∑ d ∈ Finset.Ico 1 m₀, (19 / 20 : ℝ) ^ d = (19 / 20 : ℝ) * ∑ r ∈ Finset.range (m₀ - 1), (19 / 20 : ℝ) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
        · intro d hd; rw [Finset.mem_range]; have := Finset.mem_Ico.mp hd; omega
        · intro d₁ h1 d₂ h2 heq; have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega
        · intro r hr; refine ⟨r + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩, by omega⟩
        · intro d hd; have hd1 := (Finset.mem_Ico.mp hd).1
          rw [← pow_succ', Nat.sub_add_cancel hd1]
      rw [hsh, geom_sum_eq (by norm_num : (19 / 20 : ℝ) ≠ 1)]
      have hrew : (19 / 20 : ℝ) * (((19 / 20 : ℝ) ^ (m₀ - 1) - 1) / (19 / 20 - 1)) = 19 * (1 - (19 / 20 : ℝ) ^ (m₀ - 1)) := by ring
      rw [hrew]; linarith [show 0 ≤ (19 / 20 : ℝ) ^ (m₀ - 1) by positivity]
    have hrow : ∀ t₁ ∈ Finset.range L_tr,
        ∑ t₂ ∈ Finset.range L_tr, (if t₁ < t₂ ∧ t₂ < t₁ + m₀ then
          p_hit / lam + (19 / 20 : ℝ) ^ (t₂ - t₁) * p_hit + (19 / 20 : ℝ) ^ (t₂ - t₁) / lam else 0) ≤
        (m₀ : ℝ) * p_hit / lam + 19 * p_hit + 19 / lam := by
      intro t₁ _
      rw [← Finset.sum_filter]
      have hsub : ((Finset.range L_tr).filter (fun t₂ => t₁ < t₂ ∧ t₂ < t₁ + m₀)).image (fun t₂ => t₂ - t₁) ⊆ Finset.Ico 1 m₀ := by
        intro d hd; rcases Finset.mem_image.mp hd with ⟨t₂, ht2, rfl⟩
        have := (Finset.mem_filter.mp ht2).2; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hinj : Set.InjOn (fun t₂ => t₂ - t₁) (((Finset.range L_tr).filter (fun t₂ => t₁ < t₂ ∧ t₂ < t₁ + m₀)) : Set ℕ) := by
        intro a ha b hb heq
        have ha1 := (Finset.mem_filter.mp ha).2.1; have hb1 := (Finset.mem_filter.mp hb).2.1
        dsimp only at heq; omega
      have hbij := (Finset.sum_image (f := fun d => p_hit / lam + (19 / 20 : ℝ) ^ d * p_hit + (19 / 20 : ℝ) ^ d / lam) hinj).symm
      rw [hbij]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        ← Finset.sum_mul, ← Finset.sum_div]
      have hm1_le : ((m₀ - 1 : ℕ) : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast Nat.sub_le m₀ 1
      have h1 : ((m₀ - 1 : ℕ) : ℝ) * (p_hit / lam) ≤ (m₀ : ℝ) * p_hit / lam := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hm1_le (by positivity)
      have h2 := mul_le_mul_of_nonneg_right hgeo19 hp_nn
      have h3 := div_le_div_of_nonneg_right hgeo19 (by linarith : 0 ≤ lam)
      linarith
    have hs3 : ∑ t₁ ∈ Finset.range L_tr, ∑ t₂ ∈ Finset.range L_tr,
          (if t₁ < t₂ ∧ t₂ < t₁ + m₀ then p_hit / lam + (19 / 20 : ℝ) ^ (t₂ - t₁) * p_hit + (19 / 20 : ℝ) ^ (t₂ - t₁) / lam else 0) ≤
        (L_tr : ℝ) * ((m₀ : ℝ) * p_hit / lam + 19 * p_hit + 19 / lam) := by
      exact (Finset.sum_le_sum hrow).trans (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hs4 : ∑ t₁ ∈ Finset.range L_tr, ∑ t₂ ∈ Finset.range L_tr,
          (if t₂ < t₁ ∧ t₁ < t₂ + m₀ then p_hit / lam + (19 / 20 : ℝ) ^ (t₁ - t₂) * p_hit + (19 / 20 : ℝ) ^ (t₁ - t₂) / lam else 0) ≤
        (L_tr : ℝ) * ((m₀ : ℝ) * p_hit / lam + 19 * p_hit + 19 / lam) := by
      rw [Finset.sum_comm]; exact hs3
    linarith

/-- **Pillar 1, Theorem 2 (`theorem_all_pass_drawup_paley_zygmund_lower_bound`).**
MATCHING EXPLICIT `1 / (505 * (C + 1))` PALEY–ZYGMUND LOWER BOUND DIRECTLY ON FROZEN `Collatz.iter`
(Wave 270D + Wave 272D Axis 3 — 100% Finite-`Finset` on `boxWords`, zero `MeasureTheory`, zero `tsum`!):
For EVERY `C ≥ 1`, EVERY `f : ℕ → ℝ` with `∀ᶠ n in Filter.atTop, f n ≤ n^(1/2)`, and EVERY `ε > 0`,
there exists `N₀ : ℕ` such that for all `N ≥ N₀`, the fraction of `n ∈ [1, N]` whose unaccelerated
Collatz orbit achieves draw-up `(C * Real.log n) * Collatz.iter u n < Collatz.iter s n` (`u ≤ s`)
BEFORE ever dropping `≤ f n` (`∀ r < s, f n < Collatz.iter r n`) is at least `1 / (505 * (C + 1)) - ε`! -/
theorem theorem_all_pass_drawup_paley_zygmund_lower_bound
    (C : ℝ) (hC : 1 ≤ C) (f : ℕ → ℝ)
    (hf : ∀ᶠ n : ℕ in Filter.atTop, f n ≤ (n : ℝ) ^ ((1 : ℝ) / 2))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (((Finset.Icc 1 N).filter (fun n : ℕ =>
        ∃ u s : ℕ, u ≤ s ∧
          (∀ r < s, f n < (Collatz.iter r n : ℝ)) ∧
          (C * Real.log (n : ℝ)) * (Collatz.iter u n : ℝ) < (Collatz.iter s n : ℝ))).card : ℝ) / (N : ℝ) ≥
        1 / (505 * (C + 1)) - ε := by
  obtain ⟨Nf, hNf⟩ := Filter.eventually_atTop.mp hf
  -- Gather all asymptotic thresholds into ONE single `N₀`!
  have hlog_m0 : ∀ᶠ N : ℕ in Filter.atTop,
      ((max 10000 (Nat.ceil (16 * log2 (C * Real.log (N : ℝ) / 3)) + 1) : ℕ) : ℝ) ≤
        (1 / 1000 : ℝ) * Real.log (N : ℝ) := by
    have hbig : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have ht_zero : Filter.Tendsto (fun x : ℝ => (10000 + 32 * Real.log (C * x) + 2) / x) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun x : ℝ => (10002 + 128) * x ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (10002 + 128 : ℝ)
      refine squeeze_zero' ?_ ?_ hsq
      · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
        have : 0 ≤ Real.log (C * x) := Real.log_nonneg (by nlinarith)
        positivity
      · filter_upwards [Filter.eventually_ge_atTop (max 1 (C ^ 2))] with x hx
        have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
        have hxpos : 0 < x := by linarith
        have hC2 : C ^ 2 ≤ x := le_trans (le_max_right _ _) hx
        have hCx : C * x ≤ x ^ (2 : ℕ) := by nlinarith
        have hlogCx : Real.log (C * x) ≤ 4 * Real.sqrt x := by
          have h1 := Real.log_le_log (by positivity) hCx; rw [Real.log_pow] at h1; push_cast at h1
          have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hxpos)
          rw [Real.log_sqrt hxpos.le] at h2; linarith
        have h1sx : (1 : ℝ) ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1
        have hnum : 10000 + 32 * Real.log (C * x) + 2 ≤ (10002 + 128) * Real.sqrt x := by linarith
        have heq : (10002 + 128 : ℝ) * Real.sqrt x / x = (10002 + 128 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hxpos]
          congr 2; norm_num
        rw [← heq]; exact div_le_div_of_nonneg_right hnum hxpos.le
    have hlt := (ht_zero.comp hbig).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000))
    filter_upwards [hlt, hbig.eventually (Filter.eventually_ge_atTop (max 10 (3 / C)))] with N hN hlogN
    have hlog10 : 10 ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlogN
    have hCx1 : 1 ≤ C * Real.log (N : ℝ) / 3 := by
      have h1 : 3 / C ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hlogN
      have := (div_le_iff₀ (by linarith : 0 < C)).mp h1; linarith
    have h16log : 16 * log2 (C * Real.log (N : ℝ) / 3) ≤ 32 * Real.log (C * Real.log (N : ℝ)) := by
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have hle_c : Real.log (C * Real.log (N : ℝ) / 3) ≤ Real.log (C * Real.log (N : ℝ)) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have hnn : 0 ≤ Real.log (C * Real.log (N : ℝ) / 3) := Real.log_nonneg hCx1
      unfold log2; rw [mul_div_assoc', div_le_iff₀ (Real.log_pos (by norm_num))]; nlinarith
    have hmax_le : ((max 10000 (Nat.ceil (16 * log2 (C * Real.log (N : ℝ) / 3)) + 1) : ℕ) : ℝ) ≤
        10000 + 32 * Real.log (C * Real.log (N : ℝ)) + 2 := by
      have hceil : (Nat.ceil (16 * log2 (C * Real.log (N : ℝ) / 3)) : ℝ) ≤
          16 * log2 (C * Real.log (N : ℝ) / 3) + 1 := (Nat.ceil_lt_add_one (by unfold log2; exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg hCx1) (Real.log_pos (by norm_num)).le))).le
      have hnat : max 10000 (Nat.ceil (16 * log2 (C * Real.log (N : ℝ) / 3)) + 1) ≤
          10000 + (Nat.ceil (16 * log2 (C * Real.log (N : ℝ) / 3)) + 1) := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      have hR : ((max 10000 (Nat.ceil (16 * log2 (C * Real.log (N : ℝ) / 3)) + 1) : ℕ) : ℝ) ≤
          10000 + ((Nat.ceil (16 * log2 (C * Real.log (N : ℝ) / 3)) : ℝ) + 1) := by exact_mod_cast hnat
      linarith
    have hdiv_lt : (10000 + 32 * Real.log (C * Real.log (N : ℝ)) + 2) / Real.log (N : ℝ) < 1 / 1000 := hN
    exact hmax_le.trans ((div_lt_iff₀ (by linarith)).mp hdiv_lt).le
  have hrpow_small : ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (-(1 / 100 : ℝ)) < min (1 / 1000 : ℝ) (ε / 4) ∧
      (N : ℝ) ^ (-(1 / 4 : ℝ)) < min (1 / 10000 : ℝ) (ε / 4) := by
    have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 1000) (by positivity : 0 < ε / 4)))
    have h2 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 10000) (by positivity : 0 < ε / 4)))
    exact h1.and h2
  have hlog_ge : ∀ᶠ N : ℕ in Filter.atTop, (1000 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop (1000 : ℝ))
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      max (100 * Nf + 1000) 100000 ≤ N ∧
      (1000 : ℝ) ≤ Real.log (N : ℝ) ∧
      ((max 10000 (Nat.ceil (16 * log2 (C * Real.log (N : ℝ) / 3)) + 1) : ℕ) : ℝ) ≤ (1 / 1000 : ℝ) * Real.log (N : ℝ) ∧
      (N : ℝ) ^ (-(1 / 100 : ℝ)) < min (1 / 1000 : ℝ) (ε / 4) ∧
      (N : ℝ) ^ (-(1 / 4 : ℝ)) < min (1 / 10000 : ℝ) (ε / 4) := by
    filter_upwards [Filter.eventually_ge_atTop (max (100 * Nf + 1000) 100000), hlog_ge, hlog_m0, hrpow_small]
      with N h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4.1, h4.2⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN_big, hlogN_ge, hm0_le_log, hN100_lt, hN4_lt⟩ := hN₀ N hN
  have hN1024 : 1024 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  set lam : ℝ := C * Real.log (N : ℝ) / 3
  have hlam_gt1 : 1 < lam := by dsimp only [lam]; nlinarith only [hC, hlogN_ge]
  set m₀ : ℕ := max 10000 (Nat.ceil (16 * log2 lam) + 1)
  have hm₀_ge : 10000 ≤ m₀ := le_max_left _ _
  have hm₀_lam : 8 * log2 lam ≤ (m₀ : ℝ) := by
    have h1 : 16 * log2 lam ≤ (Nat.ceil (16 * log2 lam) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (16 * log2 lam) ≤ m₀ := le_trans (Nat.le_succ _) (le_max_right _ _)
    have hlog_nn : 0 ≤ log2 lam := by unfold log2; exact div_nonneg (Real.log_nonneg hlam_gt1.le) (Real.log_pos (by norm_num)).le
    have h2R : (Nat.ceil (16 * log2 lam) : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast h2
    linarith only [h1, h2R, hlog_nn]
  set k : ℕ := Nat.floor ((1 / 4 : ℝ) * log2 (N : ℝ))
  set S_max : ℕ := Nat.floor ((3 / 4 : ℝ) * log2 (N : ℝ))
  have hl2_lo : (693 / 1000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < 694 / 1000 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2N_lo : (144 / 100 : ℝ) * Real.log (N : ℝ) ≤ log2 (N : ℝ) := by
    unfold log2; rw [le_div_iff₀ (Real.log_pos (by norm_num))]; nlinarith only [hl2_hi, hlogN_ge]
  have hk_le : (k : ℝ) ≤ (1 / 4 : ℝ) * log2 (N : ℝ) := Nat.floor_le (by unfold log2; positivity)
  have hk_gt : (1 / 4 : ℝ) * log2 (N : ℝ) - 1 < (k : ℝ) := by have := Nat.lt_floor_add_one ((1 / 4 : ℝ) * log2 (N : ℝ)); linarith only [this]
  have hk_ge_log : (359 / 1000 : ℝ) * Real.log (N : ℝ) ≤ (k : ℝ) := by linarith only [hlog2N_lo, hk_gt, hlogN_ge]
  have hSmax_ge1 : 1 ≤ S_max := Nat.le_floor (by linarith only [hlog2N_lo, hlogN_ge])
  have hm0_lt_k : m₀ < k := by exact_mod_cast (by linarith only [hm0_le_log, hk_ge_log, hlogN_ge] : (m₀ : ℝ) < (k : ℝ))
  set L_tr : ℕ := k - m₀
  have hL_ge1 : 1 ≤ L_tr := by omega
  have hL_ge_log : (35 / 100 : ℝ) * Real.log (N : ℝ) ≤ (L_tr : ℝ) := by
    have h1 : (L_tr : ℝ) = (k : ℝ) - (m₀ : ℝ) := Nat.cast_sub (le_of_lt hm0_lt_k)
    linarith only [h1, hk_ge_log, hm0_le_log, hlogN_ge]
  have hk_eq : k = L_tr + m₀ := (Nat.sub_add_cancel (le_of_lt hm0_lt_k)).symm
  -- Bernoulli bounds on `(1 - 2^{-S_max})^k` and `(1 - 4^{-S_max})^m₀`:
  have h2S_ge : (N : ℝ) ^ ((3 / 4 : ℝ)) / 2 ≤ (2 : ℝ) ^ S_max := by
    have h1 : (3 / 4 : ℝ) * log2 (N : ℝ) - 1 ≤ (S_max : ℝ) := by have := Nat.lt_floor_add_one ((3 / 4 : ℝ) * log2 (N : ℝ)); linarith only [this]
    have h2 := pow_le_rpow_two_of_le h1
    rw [Real.rpow_natCast, sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg_one, ← div_eq_mul_inv,
      mul_comm (3 / 4 : ℝ) (log2 (N : ℝ)), Real.rpow_mul (by norm_num), two_rpow_log2 hNpos] at h2
    exact h2
  have hk_le_N4 : (k : ℝ) ≤ 2 * (N : ℝ) ^ ((1 / 4 : ℝ)) := by
    have h1 : log2 (N : ℝ) ≤ 8 * (N : ℝ) ^ ((1 / 4 : ℝ)) := by
      have hl := Real.log_le_sub_one_of_pos (show 0 < (N : ℝ) ^ ((1 / 4 : ℝ)) by positivity)
      rw [Real.log_rpow hNpos] at hl
      unfold log2; rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith only [hl, hl2_lo, show (0 : ℝ) < (N : ℝ) ^ ((1 / 4 : ℝ)) by positivity]
    linarith only [hk_le, h1]
  have hWA_pow_k : (99 / 100 : ℝ) ≤ (1 - (2 : ℝ)⁻¹ ^ S_max) ^ k := by
    have hbern := bernoulli_sub_w273 (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ S_max)
      (pow_le_one₀ (by norm_num) (by norm_num)) k
    have hinv_le : (2 : ℝ)⁻¹ ^ S_max ≤ 2 * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [inv_pow, show -(3 / 4 : ℝ) = -((3 / 4 : ℝ)) by ring, Real.rpow_neg hNpos.le]
      have h1 := inv_anti₀ (by positivity : 0 < (N : ℝ) ^ ((3 / 4 : ℝ)) / 2) h2S_ge
      rw [inv_div, div_eq_mul_inv] at h1; exact h1
    have hprod : (k : ℝ) * (2 : ℝ)⁻¹ ^ S_max ≤ 4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      calc (k : ℝ) * (2 : ℝ)⁻¹ ^ S_max ≤ (2 * (N : ℝ) ^ ((1 / 4 : ℝ))) * (2 * (N : ℝ) ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul hk_le_N4 hinv_le (by positivity) (by positivity)
        _ = 4 * ((N : ℝ) ^ ((1 / 4 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by ring
        _ = 4 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hNpos]; congr 2; norm_num
        _ ≤ 4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)) (by norm_num)
    have hN4_sm : (N : ℝ) ^ (-(1 / 4 : ℝ)) < 1 / 10000 := lt_of_lt_of_le hN4_lt (min_le_left _ _)
    linarith only [hbern, hprod, hN4_sm]
  have hWA_nn : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ S_max := by linarith only [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num) (n := S_max)]
  have hWA_le1 : 1 - (2 : ℝ)⁻¹ ^ S_max ≤ 1 := by linarith only [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ S_max by positivity]
  have hWA_L : (99 / 100 : ℝ) ≤ (1 - (2 : ℝ)⁻¹ ^ S_max) ^ L_tr :=
    hWA_pow_k.trans (pow_le_pow_of_le_one hWA_nn hWA_le1 (Nat.sub_le k m₀))
  have hWA_m0 : (99 / 100 : ℝ) ≤ (1 - (2 : ℝ)⁻¹ ^ S_max) ^ m₀ :=
    hWA_pow_k.trans (pow_le_pow_of_le_one hWA_nn hWA_le1 (le_of_lt hm0_lt_k))
  have hZ4_m0 : (99 / 100 : ℝ) ≤ (1 - (1 / 4 : ℝ) ^ S_max) ^ m₀ := by
    have h14_le : (1 / 4 : ℝ) ^ S_max ≤ (2 : ℝ)⁻¹ ^ S_max := pow_le_pow_left₀ (by norm_num) (by norm_num) S_max
    exact hWA_m0.trans (pow_le_pow_left₀ hWA_nn (by linarith only [h14_le]) m₀)
  -- Apply `boxWords_hit_prob_bounds_w273` and `boxWords_pz_moments_w273`!
  set p_hit : ℝ := ∑ u ∈ (boxWords_w273 m₀ S_max).filter (fun u => ∃ j ≤ m₀, lam ≤ chronMult u j),
    ((2 : ℝ) ^ wordSum0 u)⁻¹
  obtain ⟨hp_lo, _hp_hi⟩ := boxWords_hit_prob_bounds_w273 (by omega : 1 ≤ m₀) hSmax_ge1 hlam_gt1 hm₀_lam
  have hp_ge : (3 / 5 : ℝ) / lam ≤ p_hit := by
    have hm_inv : 256 / (m₀ : ℝ) ≤ 256 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hm₀_ge)
    have hfac1 : (9 / 10 : ℝ) ≤ (1 - (2 : ℝ)⁻¹ ^ S_max) ^ m₀ * ((1 - (1 / 4 : ℝ) ^ S_max) ^ m₀ - 256 / (m₀ : ℝ)) := by
      nlinarith only [hWA_m0, hZ4_m0, hm_inv]
    have h1 := mul_le_mul_of_nonneg_right hfac1 (by positivity : 0 ≤ 2 / (3 * lam))
    have hrew1 : (1 - (2 : ℝ)⁻¹ ^ S_max) ^ m₀ * (2 / (3 * lam)) * ((1 - (1 / 4 : ℝ) ^ S_max) ^ m₀ - 256 / (m₀ : ℝ)) =
        ((1 - (2 : ℝ)⁻¹ ^ S_max) ^ m₀ * ((1 - (1 / 4 : ℝ) ^ S_max) ^ m₀ - 256 / (m₀ : ℝ))) * (2 / (3 * lam)) := by ring
    have hrew2 : (9 / 10 : ℝ) * (2 / (3 * lam)) = (3 / 5 : ℝ) / lam := by ring
    linarith only [hp_lo, h1, hrew1, hrew2]
  have hp_pos : 0 < p_hit := lt_of_lt_of_le (by positivity) hp_ge
  let Hit : ℕ → (Fin k → ℕ) → Prop := fun t w => ∃ j ≤ m₀, lam ≤ chronMult w (t + j) / chronMult w t
  let Z : (Fin k → ℕ) → ℝ := fun w => ∑ t ∈ Finset.range L_tr, if Hit t w then (1 : ℝ) else 0
  have hpz := boxWords_pz_moments_w273 (L_tr := L_tr) (m₀ := m₀) (A := S_max) hL_ge1 (by omega) hSmax_ge1 hlam_gt1
  have hEZ : ∑ w ∈ boxWords_w273 k S_max, ((2 : ℝ) ^ wordSum0 w)⁻¹ * Z w = (L_tr : ℝ) * (1 - (2 : ℝ)⁻¹ ^ S_max) ^ L_tr * p_hit := by
    rw [boxWords_reidx_sum_w273 hk_eq]
    have hcongr : ∑ w ∈ boxWords_w273 (L_tr + m₀) S_max,
        ((2 : ℝ) ^ wordSum0 (fun i : Fin k => w ⟨i.val, by omega⟩))⁻¹ * Z (fun i : Fin k => w ⟨i.val, by omega⟩) =
        ∑ w ∈ boxWords_w273 (L_tr + m₀) S_max,
          ((2 : ℝ) ^ wordSum0 w)⁻¹ * ∑ t ∈ Finset.range L_tr, if (∃ j ≤ m₀, lam ≤ chronMult w (t + j) / chronMult w t) then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [Z, Hit]; simp only [wordSum0_reidx_w273 hk_eq, chronMult_reidx_w273 hk_eq]
    rw [hcongr]; exact hpz.1
  have hEZ2 : ∑ w ∈ boxWords_w273 k S_max, ((2 : ℝ) ^ wordSum0 w)⁻¹ * (Z w) ^ 2 ≤
      ((L_tr : ℝ) * p_hit) ^ 2 + (L_tr : ℝ) * p_hit +
      2 * (L_tr : ℝ) * ((m₀ : ℝ) * p_hit / lam + 19 * p_hit + 19 / lam) := by
    rw [boxWords_reidx_sum_w273 hk_eq]
    have hcongr : ∑ w ∈ boxWords_w273 (L_tr + m₀) S_max,
        ((2 : ℝ) ^ wordSum0 (fun i : Fin k => w ⟨i.val, by omega⟩))⁻¹ * (Z (fun i : Fin k => w ⟨i.val, by omega⟩)) ^ 2 =
        ∑ w ∈ boxWords_w273 (L_tr + m₀) S_max,
          ((2 : ℝ) ^ wordSum0 w)⁻¹ * (∑ t ∈ Finset.range L_tr, if (∃ j ≤ m₀, lam ≤ chronMult w (t + j) / chronMult w t) then (1 : ℝ) else 0) ^ 2 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [Z, Hit]; simp only [wordSum0_reidx_w273 hk_eq, chronMult_reidx_w273 hk_eq]
    rw [hcongr]; exact hpz.2
  -- Paley–Zygmund lower bound `μ(S_hit) ≥ 1 / (168 * (C + 1))`!
  set S_hit := (boxWords_w273 k S_max).filter (fun w => ∃ t < L_tr, Hit t w)
  have hmu_hit : 1 / (168 * (C + 1)) ≤ ∑ w ∈ S_hit, ((2 : ℝ) ^ wordSum0 w)⁻¹ := by
    have hZ_zero : ∀ w ∈ boxWords_w273 k S_max, w ∉ S_hit → Z w = 0 := fun w hw hnot => by
      dsimp only [Z]; refine Finset.sum_eq_zero fun t ht => ?_
      rw [ite_eq_right]; intro hHit
      exact hnot (Finset.mem_filter.mpr ⟨hw, t, Finset.mem_range.mp ht, hHit⟩)
    have hEZ_sub : ∑ w ∈ S_hit, ((2 : ℝ) ^ wordSum0 w)⁻¹ * Z w = ∑ w ∈ boxWords_w273 k S_max, ((2 : ℝ) ^ wordSum0 w)⁻¹ * Z w := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot => by rw [hZ_zero w hw hnot, mul_zero]
    have hEZ2_sub : ∑ w ∈ S_hit, ((2 : ℝ) ^ wordSum0 w)⁻¹ * (Z w) ^ 2 = ∑ w ∈ boxWords_w273 k S_max, ((2 : ℝ) ^ wordSum0 w)⁻¹ * (Z w) ^ 2 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot => by rw [hZ_zero w hw hnot, zero_pow (by norm_num), mul_zero]
    -- Cauchy–Schwarz on `S_hit`: `(∑ μ(w) Z(w))^2 ≤ (∑ μ(w)) * (∑ μ(w) Z(w)^2)`!
    have hcs : (∑ w ∈ S_hit, ((2 : ℝ) ^ wordSum0 w)⁻¹ * Z w) ^ 2 ≤
        (∑ w ∈ S_hit, ((2 : ℝ) ^ wordSum0 w)⁻¹) * (∑ w ∈ S_hit, ((2 : ℝ) ^ wordSum0 w)⁻¹ * (Z w) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S_hit
        (fun w => Real.sqrt (((2 : ℝ) ^ wordSum0 w)⁻¹))
        (fun w => Real.sqrt (((2 : ℝ) ^ wordSum0 w)⁻¹) * Z w)
      have hL_eq : ∑ w ∈ S_hit, Real.sqrt (((2 : ℝ) ^ wordSum0 w)⁻¹) * (Real.sqrt (((2 : ℝ) ^ wordSum0 w)⁻¹) * Z w) =
          ∑ w ∈ S_hit, ((2 : ℝ) ^ wordSum0 w)⁻¹ * Z w :=
        Finset.sum_congr rfl fun w _ => by rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
      have hR1 : ∑ w ∈ S_hit, (Real.sqrt (((2 : ℝ) ^ wordSum0 w)⁻¹)) ^ 2 = ∑ w ∈ S_hit, ((2 : ℝ) ^ wordSum0 w)⁻¹ :=
        Finset.sum_congr rfl fun w _ => Real.sq_sqrt (by positivity)
      have hR2 : ∑ w ∈ S_hit, (Real.sqrt (((2 : ℝ) ^ wordSum0 w)⁻¹) * Z w) ^ 2 =
          ∑ w ∈ S_hit, ((2 : ℝ) ^ wordSum0 w)⁻¹ * (Z w) ^ 2 :=
        Finset.sum_congr rfl fun w _ => by rw [mul_pow, Real.sq_sqrt (by positivity)]
      rwa [hL_eq, hR1, hR2] at h
    rw [hEZ_sub, hEZ2_sub, hEZ] at hcs
    set M := (L_tr : ℝ) * p_hit
    have hM_ge : (63 / 100 : ℝ) / C ≤ M := by
      dsimp only [M]
      calc (63 / 100 : ℝ) / C = ((35 / 100 : ℝ) * Real.log (N : ℝ)) * ((3 / 5 : ℝ) / lam) := by
            dsimp [lam]; field_simp [(by linarith : C ≠ 0), (by linarith : Real.log (N : ℝ) ≠ 0)]; ring
        _ ≤ (L_tr : ℝ) * p_hit := mul_le_mul hL_ge_log hp_ge (by positivity) (by positivity)
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge
    have hEZ_ge : (99 / 100 : ℝ) * M ≤ (L_tr : ℝ) * (1 - (2 : ℝ)⁻¹ ^ S_max) ^ L_tr * p_hit := by
      have h := mul_le_mul_of_nonneg_right hWA_L hM_pos.le
      linarith [show (L_tr : ℝ) * (1 - (2 : ℝ)⁻¹ ^ S_max) ^ L_tr * p_hit = (1 - (2 : ℝ)⁻¹ ^ S_max) ^ L_tr * M by dsimp [M]; ring]
    have hEZ2_le : ∑ w ∈ boxWords_w273 k S_max, ((2 : ℝ) ^ wordSum0 w)⁻¹ * (Z w) ^ 2 ≤
        168 * (C + 1) * ((99 / 100 : ℝ) * M) ^ 2 := by
      have h1lam : 1 / lam ≤ (5 / 3 : ℝ) * p_hit := by
        have h := mul_le_mul_of_nonneg_left hp_ge (by norm_num : (0 : ℝ) ≤ 5 / 3)
        linarith only [h, show (5 / 3 : ℝ) * ((3 / 5 : ℝ) / lam) = 1 / lam by ring]
      have hm0_lam_le : (m₀ : ℝ) / lam ≤ 1 / 10 := by
        rw [div_le_iff₀ (by linarith only [hlam_gt1])]; dsimp only [lam]; nlinarith only [hm0_le_log, hC, hlogN_ge]
      have hlin : (m₀ : ℝ) * p_hit / lam + 19 * p_hit + 19 / lam ≤ 51 * p_hit := by
        have h1 : (m₀ : ℝ) * p_hit / lam ≤ (1 / 10 : ℝ) * p_hit := by
          rw [show (m₀ : ℝ) * p_hit / lam = ((m₀ : ℝ) / lam) * p_hit by ring]
          exact mul_le_mul_of_nonneg_right hm0_lam_le hp_pos.le
        have h2 : 19 / lam ≤ (95 / 3 : ℝ) * p_hit := by
          have h := mul_le_mul_of_nonneg_left h1lam (by norm_num : (0 : ℝ) ≤ 19)
          linarith only [h, show 19 * (1 / lam) = 19 / lam by ring]
        linarith only [h1, h2, hp_pos]
      have hEZ2_M : ∑ w ∈ boxWords_w273 k S_max, ((2 : ℝ) ^ wordSum0 w)⁻¹ * (Z w) ^ 2 ≤ M ^ 2 + 103 * M := by
        have h1 := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2 * (L_tr : ℝ))
        have h2 : 2 * (L_tr : ℝ) * (51 * p_hit) = 102 * M := by dsimp only [M]; ring
        linarith only [hEZ2, h1, h2]
      have h103_le : 103 * M ≤ (164 * C) * M ^ 2 := by
        have h1 : (63 / 100 : ℝ) ≤ C * M := by
          rw [mul_comm]; exact (div_le_iff₀ (by linarith only [hC] : 0 < C)).mp hM_ge
        nlinarith only [h1, hM_pos]
      nlinarith only [hEZ2_M, h103_le, sq_nonneg M, hC]
    have hEZ_sq : ((99 / 100 : ℝ) * M) ^ 2 ≤ ((L_tr : ℝ) * (1 - (2 : ℝ)⁻¹ ^ S_max) ^ L_tr * p_hit) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) hM_pos.le) hEZ_ge 2
    have hprod_le : ((99 / 100 : ℝ) * M) ^ 2 ≤
        (∑ w ∈ S_hit, ((2 : ℝ) ^ wordSum0 w)⁻¹) * (168 * (C + 1) * ((99 / 100 : ℝ) * M) ^ 2) :=
      hEZ_sq.trans (hcs.trans (mul_le_mul_of_nonneg_left hEZ2_le (Finset.sum_nonneg fun _ _ => by positivity)))
    rw [div_le_iff₀ (by linarith only [hC] : 0 < 168 * (C + 1))]
    have hpos_sq : 0 < ((99 / 100 : ℝ) * M) ^ 2 := pow_pos (mul_pos (by norm_num) hM_pos) 2
    nlinarith only [hprod_le, hpos_sq]
  -- Filter `S_hit` by the inverse-drift supermartingale bound `∀ j ≤ k, invDriftY_w273 w j ≤ N^(1/100)`!
  set GoodWords := S_hit.filter (fun w => ∀ j ≤ k, invDriftY_w273 w j ≤ (N : ℝ) ^ ((1 : ℝ) / 100))
  have hmu_good : 1 / (168 * (C + 1)) - (N : ℝ) ^ (-(1 / 100 : ℝ)) ≤
      ∑ w ∈ GoodWords, ((2 : ℝ) ^ wordSum0 w)⁻¹ := by
    have hsp := Finset.sum_filter_add_sum_filter_not S_hit
      (fun w => ∀ j ≤ k, invDriftY_w273 w j ≤ (N : ℝ) ^ ((1 : ℝ) / 100)) (fun w => ((2 : ℝ) ^ wordSum0 w)⁻¹)
    have hbad_sub : S_hit.filter (fun w => ¬ ∀ j ≤ k, invDriftY_w273 w j ≤ (N : ℝ) ^ ((1 : ℝ) / 100)) ⊆
        (boxWords_w273 k S_max).filter (fun w => ∃ j ≤ k, (N : ℝ) ^ ((1 : ℝ) / 100) < 1 * invDriftY_w273 w j) := by
      intro w hw
      obtain ⟨hw_hit, hnot⟩ := Finset.mem_filter.mp hw
      obtain ⟨hw_box, _⟩ := Finset.mem_filter.mp hw_hit
      push Not at hnot
      rcases hnot with ⟨j, hj, hlt⟩
      exact Finset.mem_filter.mpr ⟨hw_box, j, hj, by linarith only [hlt]⟩
    have hbad_le : ∑ w ∈ S_hit.filter (fun w => ¬ ∀ j ≤ k, invDriftY_w273 w j ≤ (N : ℝ) ^ ((1 : ℝ) / 100)),
          ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤ (N : ℝ) ^ (-(1 / 100 : ℝ)) := by
      calc _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hbad_sub fun _ _ _ => by positivity
        _ ≤ 1 / (N : ℝ) ^ ((1 : ℝ) / 100) := finite_doob_invDrift_box_w273 k S_max 1 _ one_pos (by positivity)
        _ = (N : ℝ) ^ (-(1 / 100 : ℝ)) := by rw [one_div, ← Real.rpow_neg hNpos.le]
    dsimp only [GoodWords]; linarith only [hsp, hbad_le, hmu_hit]
  -- 2-line cylinder-count bound: `GoodWords.card ≤ 2 ^ S_max ≤ N ^ (3 / 4)`!
  have hGood_card : (GoodWords.card : ℝ) ≤ (N : ℝ) ^ ((3 / 4 : ℝ)) := by
    have h1 : (GoodWords.card : ℝ) * ((2 : ℝ) ^ S_max)⁻¹ ≤ ∑ w ∈ GoodWords, ((2 : ℝ) ^ wordSum0 w)⁻¹ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun w hw => ?_
      have hws := (invDrift_implies_bounds_w273 hN1024 hk_le (Finset.mem_filter.mp hw).2).1
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hws)
    have h2 : ∑ w ∈ GoodWords, ((2 : ℝ) ^ wordSum0 w)⁻¹ ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _))
        fun _ _ _ => by positivity).trans (sum_boxWords_weight_le_one_w273 k S_max)
    have h3 : (GoodWords.card : ℝ) ≤ (2 : ℝ) ^ S_max := by
      have := mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity : 0 ≤ (2 : ℝ) ^ S_max)
      rwa [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, one_mul] at this
    have h4 : (2 : ℝ) ^ S_max ≤ (N : ℝ) ^ ((3 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast, ← two_rpow_log2 hNpos, ← Real.rpow_mul (by norm_num)]
      have hfl : (S_max : ℝ) ≤ (3 / 4 : ℝ) * log2 (N : ℝ) := Nat.floor_le (by unfold log2; positivity)
      exact pow_le_rpow_two_of_le (by linarith only [hfl])
    exact h3.trans h4
  -- Count odd `n ∈ [N_lo, N]` matching `GoodWords` via disjoint cylinders `syrWord k n = w`!
  set N_lo : ℕ := Nat.ceil ((N : ℝ) / 100)
  have hNlo_ge_Nf : Nf ≤ N_lo := by
    have h100 : 100 * Nf ≤ N := by omega
    have h100R : (Nf : ℝ) * 100 ≤ (N : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr h100; push_cast at h; linarith only [h]
    have h1 : (Nf : ℝ) ≤ (N : ℝ) / 100 := (le_div_iff₀ (by norm_num)).mpr h100R
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hNlo_le_N : N_lo ≤ N := by
    have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1000 ≤ N)
    have h1 : (N : ℝ) / 100 + 1 ≤ (N : ℝ) := by linarith only [h1000]
    exact_mod_cast (Nat.ceil_lt_add_one (by positivity)).le.trans h1
  have hNlo_ge_1 : 1 ≤ N_lo := by
    have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1000 ≤ N)
    have h1 : (1 : ℝ) ≤ (N : ℝ) / 100 := by linarith only [h1000]
    exact_mod_cast h1.trans (Nat.le_ceil _)
  let Target : ℕ → Prop := fun n =>
    ∃ u s : ℕ, u ≤ s ∧ (∀ r < s, f n < (Collatz.iter r n : ℝ)) ∧
      (C * Real.log (n : ℝ)) * (Collatz.iter u n : ℝ) < (Collatz.iter s n : ℝ)
  have hgood_implies_T : ∀ w ∈ GoodWords, ∀ n ∈ Finset.Icc N_lo N,
      n % 2 ^ (wordSum0 w + 1) = syrResidueMod2 k w → Target n := by
    intro w hw n hn hmod
    have ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
    have ⟨hn_odd, hnw⟩ := (odd_and_syrWord_eq_iff k w n).mpr hmod
    have ⟨hw_hit, hw_Y⟩ := Finset.mem_filter.mp hw
    obtain ⟨t, htL, j, hj, hrat⟩ := (Finset.mem_filter.mp hw_hit).2
    have hcm_lo := (invDrift_implies_bounds_w273 hN1024 hk_le hw_Y).2
    set u : ℕ := t + (syrPath t n).sum
    set s : ℕ := (t + j) + (syrPath (t + j) n).sum + 1
    have hus : u ≤ s := by dsimp [u, s]; rw [syrPath_add_sum_w273]; omega
    refine ⟨u, s, hus, ?_, ?_⟩
    · intro r hr
      have htj_le : t + j ≤ k := by omega
      have hr_le : r ≤ k + (syrPath k n).sum := by
        have hle_sum : (syrPath (t + j) n).sum ≤ (syrPath k n).sum := by
          have hk_split : k = (t + j) + (k - (t + j)) := by omega
          conv_rhs => rw [hk_split]
          rw [syrPath_add_sum_w273 (t + j) (k - (t + j)) n]; omega
        dsimp [s] at hr; omega
      obtain ⟨a, ha, ha_le⟩ := collatz_iter_ge_syrIter_w273 hn_odd r hr_le
      have haff := syrAffine_syrWord a n hn_odd
      have hcs : wordSum0 (syrWord a n) = chronSum w a := by rw [← hnw]; exact (chronSum_syrWord_w273 a k n ha hn_odd).symm
      have hsyr_ge : chronMult w a * (n : ℝ) ≤ (syrIter a n : ℝ) := by
        have h1 : (2 : ℝ) ^ wordSum0 (syrWord a n) * (syrIter a n : ℝ) =
            (3 : ℝ) ^ a * (n : ℝ) + (wordNum3 (syrWord a n) : ℝ) := by exact_mod_cast haff
        unfold chronMult; rw [← hcs, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) (wordNum3 (syrWord a n))]
      have hn_ge : (N : ℝ) / 100 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn_lo)
      have hfn_le : f n ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
        (hNf n (le_trans hNlo_ge_Nf hn_lo)).trans (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn_hi) (by norm_num))
      have hN_gt_100 : (100 : ℝ) < (N : ℝ) ^ ((1 / 4 : ℝ)) := by
        have hN4_sm : (N : ℝ) ^ (-(1 / 4 : ℝ)) < 1 / 10000 := lt_of_lt_of_le hN4_lt (min_le_left _ _)
        rw [show -(1 / 4 : ℝ) = -((1 / 4 : ℝ)) by ring, Real.rpow_neg hNpos.le] at hN4_sm
        have h1 := (inv_lt_comm₀ (by positivity) (by norm_num)).mp hN4_sm
        linarith [show (1 / 10000 : ℝ)⁻¹ = 10000 by norm_num]
      have hN34 : (N : ℝ) ^ ((1 : ℝ) / 2) < (N : ℝ) ^ (-(1 / 4 : ℝ)) * ((N : ℝ) / 100) := by
        have hmul : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 / 4 : ℝ)) := by
          rw [← Real.rpow_add_one hNpos.ne', ← Real.rpow_add hNpos]; congr 1; norm_num
        rw [mul_div_assoc', hmul]
        exact (lt_div_iff₀ (by norm_num)).mpr (by nlinarith only [hN_gt_100, show (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) by positivity])
      calc f n ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := hfn_le
        _ < (N : ℝ) ^ (-(1 / 4 : ℝ)) * ((N : ℝ) / 100) := hN34
        _ ≤ chronMult w a * (n : ℝ) := mul_le_mul (hcm_lo a ha) hn_ge (by positivity) (by unfold chronMult; positivity)
        _ ≤ (syrIter a n : ℝ) := hsyr_ge
        _ ≤ (Collatz.iter r n : ℝ) := by exact_mod_cast ha_le
    · -- Exact draw-up `(C * Real.log n) * Collatz.iter u n < Collatz.iter s n`!
      have hu_eq : Collatz.iter u n = syrIter t n := (syrIter_eq_iter t n hn_odd).symm
      have hs_eq : Collatz.iter s n = 3 * syrIter (t + j) n + 1 := by
        dsimp only [s]
        rw [collatz_iter_add_w260, ← syrIter_eq_iter (t + j) n hn_odd]
        simp only [Collatz.iter, Collatz.step, ite_eq_right (by have := syrIter_odd (t + j) n hn_odd; omega : ¬ syrIter (t + j) n % 2 = 0)]
      rw [hu_eq, hs_eq]
      have hsyr_step : lam * (syrIter t n : ℝ) ≤ (syrIter (t + j) n : ℝ) := by
        rw [syrIter_add_w273]
        have haff := syrAffine_syrWord j (syrIter t n) (syrIter_odd t n hn_odd)
        have hS_add : wordSum0 (syrWord j (syrIter t n)) + chronSum w t = chronSum w (t + j) := by
          rw [← hnw, chronSum_syrWord_w273 t k n (by omega) hn_odd, chronSum_syrWord_w273 (t + j) k n (by omega) hn_odd,
            wordSum0_syrWord j _ (syrIter_odd t n hn_odd), wordSum0_syrWord t n hn_odd, wordSum0_syrWord (t + j) n hn_odd,
            syrPath_add_sum_w273]; ring
        have hmult_eq : (3 : ℝ) ^ j / (2 : ℝ) ^ wordSum0 (syrWord j (syrIter t n)) = chronMult w (t + j) / chronMult w t := by
          unfold chronMult; rw [← hS_add, pow_add, pow_add]
          field_simp [(by positivity : (2 : ℝ) ^ wordSum0 (syrWord j (syrIter t n)) ≠ 0),
            (by positivity : (2 : ℝ) ^ chronSum w t ≠ 0), (by positivity : (3 : ℝ) ^ t ≠ 0)]
        have hge : ((3 : ℝ) ^ j / (2 : ℝ) ^ wordSum0 (syrWord j (syrIter t n))) * (syrIter t n : ℝ) ≤
            (syrIter j (syrIter t n) : ℝ) := by
          have h1 : (2 : ℝ) ^ wordSum0 (syrWord j (syrIter t n)) * (syrIter j (syrIter t n) : ℝ) =
              (3 : ℝ) ^ j * (syrIter t n : ℝ) + (wordNum3 (syrWord j (syrIter t n)) : ℝ) := by exact_mod_cast haff
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) (wordNum3 (syrWord j (syrIter t n)))]
        exact (mul_le_mul_of_nonneg_right (hmult_eq ▸ hrat) (Nat.cast_nonneg _)).trans hge
      have hlog_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn_hi)
      have hC_le : (C * Real.log (n : ℝ)) * (syrIter t n : ℝ) ≤ 3 * lam * (syrIter t n : ℝ) := by
        have h1 : C * Real.log (n : ℝ) ≤ 3 * lam := by dsimp only [lam]; nlinarith only [hC, hlog_le]
        exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      push_cast; linarith only [hsyr_step, hC_le]
  -- Disjoint union over `w ∈ GoodWords` gives the exact lower bound on `((Finset.Icc 1 N).filter Target).card`!
  have hdisj_cyl : Set.PairwiseDisjoint (GoodWords : Set (Fin k → ℕ))
      (fun w => (Finset.Icc N_lo N).filter (fun n => n % 2 ^ (wordSum0 w + 1) = syrResidueMod2 k w)) := by
    intro w₁ _ w₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro n hn1 hn2
    have h1 := ((odd_and_syrWord_eq_iff k w₁ n).mpr (Finset.mem_filter.mp hn1).2).2
    have h2 := ((odd_and_syrWord_eq_iff k w₂ n).mpr (Finset.mem_filter.mp hn2).2).2
    exact hne (h1.symm.trans h2)
  have hsub_T : GoodWords.biUnion (fun w => (Finset.Icc N_lo N).filter (fun n => n % 2 ^ (wordSum0 w + 1) = syrResidueMod2 k w)) ⊆
      (Finset.Icc 1 N).filter Target := by
    intro n hn; rcases Finset.mem_biUnion.mp hn with ⟨w, hw, hnw⟩
    have ⟨hnI, hmod⟩ := Finset.mem_filter.mp hnw
    have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hnI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hgood_implies_T w hw n hnI hmod⟩
  have hcard_ge : ∑ w ∈ GoodWords, (((N - N_lo : ℕ) : ℝ) / (2 : ℝ) ^ (wordSum0 w + 1) - 1) ≤
      (((Finset.Icc 1 N).filter Target).card : ℝ) := by
    have hnat_ge : ∑ w ∈ GoodWords, (N - N_lo) / 2 ^ (wordSum0 w + 1) ≤ ((Finset.Icc 1 N).filter Target).card := by
      calc _ ≤ ∑ w ∈ GoodWords, ((Finset.Icc N_lo N).filter (fun n => n % 2 ^ (wordSum0 w + 1) = syrResidueMod2 k w)).card :=
            Finset.sum_le_sum fun w _ => card_mod_Icc_ge_w273 (Nat.one_le_pow _ _ (by norm_num)) (syrResidueMod2_lt k w)
        _ = (GoodWords.biUnion (fun w => (Finset.Icc N_lo N).filter (fun n => n % 2 ^ (wordSum0 w + 1) = syrResidueMod2 k w))).card :=
            (Finset.card_biUnion hdisj_cyl).symm
        _ ≤ _ := Finset.card_le_card hsub_T
    have hnat_geR : ∑ w ∈ GoodWords, (((N - N_lo) / 2 ^ (wordSum0 w + 1) : ℕ) : ℝ) ≤
        (((Finset.Icc 1 N).filter Target).card : ℝ) := by
      exact_mod_cast hnat_ge
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) hnat_geR
    have hdiv : ((N - N_lo : ℕ) : ℝ) / (2 : ℝ) ^ (wordSum0 w + 1) - 1 ≤ (((N - N_lo) / 2 ^ (wordSum0 w + 1) : ℕ) : ℝ) := by
      have h1 : N - N_lo < ((N - N_lo) / 2 ^ (wordSum0 w + 1) + 1) * 2 ^ (wordSum0 w + 1) := by
        have hda := Nat.div_add_mod (N - N_lo) (2 ^ (wordSum0 w + 1))
        have hml := Nat.mod_lt (N - N_lo) (by positivity : 0 < 2 ^ (wordSum0 w + 1))
        rw [add_mul, one_mul, mul_comm ((N - N_lo) / _)]; omega
      have h2 : ((N - N_lo : ℕ) : ℝ) ≤ ((((N - N_lo) / 2 ^ (wordSum0 w + 1) : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (wordSum0 w + 1) := by
        exact_mod_cast h1.le
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; exact h2
    exact hdiv
  have hsum_eval : ∑ w ∈ GoodWords, (((N - N_lo : ℕ) : ℝ) / (2 : ℝ) ^ (wordSum0 w + 1) - 1) =
      (((N - N_lo : ℕ) : ℝ) / 2) * (∑ w ∈ GoodWords, ((2 : ℝ) ^ wordSum0 w)⁻¹) - (GoodWords.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun w _ => by rw [pow_succ', div_eq_mul_inv, mul_inv]; ring
  rw [hsum_eval] at hcard_ge
  have hNdiff_ge : (49 / 100 : ℝ) * (N : ℝ) ≤ ((N - N_lo : ℕ) : ℝ) / 2 := by
    have hceil : (N_lo : ℝ) ≤ (N : ℝ) / 100 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hsub : ((N - N_lo : ℕ) : ℝ) = (N : ℝ) - (N_lo : ℝ) := Nat.cast_sub hNlo_le_N
    have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1000 ≤ N)
    linarith
  have hrem_div : (GoodWords.card : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [div_le_iff₀ hNpos]
    calc (GoodWords.card : ℝ) ≤ (N : ℝ) ^ ((3 / 4 : ℝ)) := hGood_card
      _ = (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) := by rw [← Real.rpow_add_one hNpos.ne']; congr 1; norm_num
  have hmu_nonneg : 0 ≤ ∑ w ∈ GoodWords, ((2 : ℝ) ^ wordSum0 w)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
  have hmain_div : (49 / 100 : ℝ) * (1 / (168 * (C + 1)) - (N : ℝ) ^ (-(1 / 100 : ℝ))) - (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      (((Finset.Icc 1 N).filter Target).card : ℝ) / (N : ℝ) := by
    have h1 : (49 / 100 : ℝ) * (N : ℝ) * (∑ w ∈ GoodWords, ((2 : ℝ) ^ wordSum0 w)⁻¹) - (GoodWords.card : ℝ) ≤
        (((Finset.Icc 1 N).filter Target).card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hNdiff_ge hmu_nonneg
      linarith
    have h2 : (49 / 100 : ℝ) * (∑ w ∈ GoodWords, ((2 : ℝ) ^ wordSum0 w)⁻¹) - (GoodWords.card : ℝ) / (N : ℝ) ≤
        (((Finset.Icc 1 N).filter Target).card : ℝ) / (N : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right h1 hNpos.le
      rwa [sub_div, mul_right_comm, mul_div_cancel_right₀ _ hNpos.ne'] at hdiv
    have h3 := mul_le_mul_of_nonneg_left hmu_good (by norm_num : (0 : ℝ) ≤ 49 / 100)
    linarith
  have h49_gt : 1 / (505 * (C + 1)) ≤ (49 / 100 : ℝ) * (1 / (168 * (C + 1))) := by
    have hrew : (49 / 100 : ℝ) * (1 / (168 * (C + 1))) = 49 / (16800 * (C + 1)) := by
      field_simp [(by linarith only [hC] : C + 1 ≠ 0)]; ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hC]
  have heps1 : (N : ℝ) ^ (-(1 / 100 : ℝ)) < ε / 4 := lt_of_lt_of_le hN100_lt (min_le_right _ _)
  have heps2 : (N : ℝ) ^ (-(1 / 4 : ℝ)) < ε / 4 := lt_of_lt_of_le hN4_lt (min_le_right _ _)
  show 1 / (505 * (C + 1)) - ε ≤ _
  linarith only [hmain_div, h49_gt, heps1, heps2, hε]

end Pillar1AllPassMaximalDrawUp

/-! ============================================================================================
## PILLAR 2 — SUPER-EXPONENTIAL `H ≤ 2^(M / 4)` `E_1(L)` WINDOW UPGRADE,
## CONSTANT-MULTIPLIER `c_y == 1` EXPONENTIAL DIVERGENCE BARRIER, & RATIONAL-JUMP PINNING LEMMA
============================================================================================ -/

section Pillar2SuperExpE1LAndBarriers

open Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN
open Collatz.Wave269
open Collatz.Wave271

/-! ### Theorem 3: Super-Exponential `H ≤ 2^(M / 4)` Window Upgrade & `O(log* N)` Tower Reduction -/

/-- Super-exponential tower step `M ↦ M + 2^(M / 4)`. -/
def superExpTowerStep (M : ℕ) : ℕ := M + 2 ^ (M / 4)

/-- **Pillar 2, Theorem 3 (`theorem_superexp_window_polylog_E1L`).**
Conjunction of:
1. **Unconditional Super-Exponential Window & Global `[1, N]` Polylogarithmic Bound on `TV_R_E1L`**:
   For EVERY `R ≥ 1` and `0 < ε₀ < 1 / 2`, there exist `C₁, C₂ > 0` such that:
   - for EVERY `M : ℕ` and EVERY window width `3 ≤ H` (in particular EVERY super-exponential
     window `3 ≤ H ≤ 2 ^ (M / 4)`!),
     `(((Finset.Ico M (M + H)).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ) ≤ C₁ * (Real.log H) ^ C₂`;
   - and globally on `[1, N]` for every `N ≥ 3`,
     `(((Finset.Icc 1 N).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ) ≤ C₁ * (Real.log N) ^ C₂`.
2. **Exact Exponent-Preserving `[1, N]` Reduction (Zero `ln N` Loss!) & `O(log* N)` Tower Collapse**:
   For ANY `F : ℕ → ℝ`, `M₀ ≥ 40`, `C₁ > 0`, `C₂ ≥ 0`:
   - If `∀ M ≥ M₀, ∀ H, 3 ≤ H → H ≤ 2 ^ (M / 4) → #{L ∈ [M, M + H) : ε₀ < F L} ≤ C₁ * (Real.log H) ^ C₂`
     with `1 ≤ C₂`, then for every `N ≥ 3`,
     `#{L ∈ [1, N] : ε₀ < F L} ≤ (M₀ + 12 + C₁) * (Real.log N) ^ C₂` (exact same exponent `C₂`!);
   - If `C₂ = 0` (uniform `O(1)` bound `≤ C₁` on every `H ≤ 2 ^ (M / 4)`), then for every `k : ℕ`,
     `#{L ∈ [1, superExpTowerStep^[k] M₀] : ε₀ < F L} ≤ M₀ + k * C₁`! -/
theorem theorem_superexp_window_polylog_E1L :
    (∀ (R : ℕ) (ε₀ : ℝ), 1 ≤ R → 0 < ε₀ → ε₀ < 1 / 2 →
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
        (∀ (M H : ℕ), 3 ≤ H → H ≤ 2 ^ (M / 4) →
          (((Finset.Ico M (M + H)).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ) ≤
            C₁ * (Real.log (H : ℝ)) ^ C₂) ∧
        (∀ (N : ℕ), 3 ≤ N →
          (((Finset.Icc 1 N).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ) ≤
            C₁ * (Real.log (N : ℝ)) ^ C₂)) ∧
    (∀ (F : ℕ → ℝ) (ε₀ C₁ C₂ : ℝ) (M₀ : ℕ),
      40 ≤ M₀ → 0 < C₁ → 1 ≤ C₂ →
      (∀ (M H : ℕ), M₀ ≤ M → 3 ≤ H → H ≤ 2 ^ (M / 4) →
        (((Finset.Ico M (M + H)).filter (fun L => ε₀ < F L)).card : ℝ) ≤
          C₁ * (Real.log (H : ℝ)) ^ C₂) →
      ∀ (N : ℕ), 3 ≤ N →
        (((Finset.Icc 1 N).filter (fun L => ε₀ < F L)).card : ℝ) ≤
          ((M₀ : ℝ) + 12 + C₁) * (Real.log (N : ℝ)) ^ C₂) ∧
    (∀ (F : ℕ → ℝ) (ε₀ C₁ : ℝ) (M₀ : ℕ),
      12 ≤ M₀ → 0 < C₁ →
      (∀ (M H : ℕ), M₀ ≤ M → 3 ≤ H → H ≤ 2 ^ (M / 4) →
        (((Finset.Ico M (M + H)).filter (fun L => ε₀ < F L)).card : ℝ) ≤ C₁) →
      ∀ (k : ℕ),
        (((Finset.Icc 1 (superExpTowerStep^[k] M₀)).filter (fun L => ε₀ < F L)).card : ℝ) ≤
          (M₀ : ℝ) + (k : ℝ) * C₁) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Unconditional upgrade via dyadic covering from Wave271 Theorem 3!
    intro R ε₀ hR hε₀_pos hε₀_lt
    obtain ⟨C₁, C₂, hC₁, hC₂, hshort⟩ :=
      theorem_nine_fold_amgm_and_polylog_exceptional_horizons.2 R ε₀ hR hε₀_pos hε₀_lt
    set C₂' : ℝ := C₂ + 1
    set C₁' : ℝ := 4 + 3 * C₁ * (2 : ℝ) ^ C₂
    have hC₁'_pos : 0 < C₁' := by positivity
    have hC₂'_pos : 0 < C₂' := by positivity
    have hlog3_gt1 : ∀ H : ℕ, 3 ≤ H → (1 : ℝ) < Real.log (H : ℝ) := fun H hH => by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 3 := Real.log_lt_log (Real.exp_pos _) (lt_trans Real.exp_one_lt_d9 (by norm_num))
        _ ≤ Real.log (H : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hH)
    have hall : ∀ (M H : ℕ), 3 ≤ H →
        (((Finset.Ico M (M + H)).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ) ≤
          C₁' * (Real.log (H : ℝ)) ^ C₂' := by
      intro M H hH3
      have hlogH_gt1 : 1 < Real.log (H : ℝ) := hlog3_gt1 H hH3
      have hlogH_pos : 0 < Real.log (H : ℝ) := lt_trans zero_lt_one hlogH_gt1
      have hpow_ge1 : (1 : ℝ) ≤ (Real.log (H : ℝ)) ^ C₂' := Real.one_le_rpow hlogH_gt1.le hC₂'_pos.le
      by_cases hHM : H ≤ M
      · have h1 := hshort M H hH3 hHM
        have hpow_le : (Real.log (H : ℝ)) ^ C₂ ≤ (Real.log (H : ℝ)) ^ C₂' :=
          Real.rpow_le_rpow_of_exponent_le hlogH_gt1.le (by dsimp [C₂']; linarith)
        have hC_le : C₁ ≤ C₁' := by
          have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ C₂ := Real.one_le_rpow (by norm_num) hC₂.le
          dsimp [C₁']; nlinarith
        exact le_trans h1 (mul_le_mul hC_le hpow_le (by positivity) hC₁'_pos.le)
      · push Not at hHM
        -- Cover `[M, M + H)` by `[M, 3)` (≤ 3 elements) plus dyadic blocks `[2^j * M', 2^(j+1) * M')`
        -- where `M' = max M 3`, for `0 ≤ j < Nat.log 2 H + 1`!
        set M' : ℕ := max M 3
        have hM'3 : 3 ≤ M' := le_max_right _ _
        set K : ℕ := Nat.log 2 H + 1
        have h2K_gt : H < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) H
        have hcov : (Finset.Ico M (M + H)).filter (fun L => ε₀ < TV_R_E1L R L) ⊆
            (Finset.Ico M 3) ∪
            (Finset.range K).biUnion (fun j =>
              (Finset.Ico (2 ^ j * M') (2 ^ j * M' + 2 ^ j * M')).filter (fun L => ε₀ < TV_R_E1L R L)) := by
          intro L hL
          have ⟨hLI, hTV⟩ := Finset.mem_filter.mp hL
          have ⟨hML, hLMH⟩ := Finset.mem_Ico.mp hLI
          rw [Finset.mem_union]
          by_cases hL3 : L < 3
          · exact Or.inl (Finset.mem_Ico.mpr ⟨hML, hL3⟩)
          · right
            have hM'L : M' ≤ L := max_le hML (by omega)
            have hq_pos : 1 ≤ L / M' := Nat.div_pos hM'L (by omega)
            set j : ℕ := Nat.log 2 (L / M')
            have hj_lo : 2 ^ j ≤ L / M' := Nat.pow_log_le_self 2 (by omega)
            have hj_hi : L / M' < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (L / M')
            have hj_lt_K : j < K := by
              have hLM : L < 2 * H := by omega
              have hdiv_lt : L / M' < H := by
                rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
              have h2j_lt : 2 ^ j < 2 ^ K := lt_trans (lt_of_le_of_lt hj_lo hdiv_lt) h2K_gt
              exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2j_lt
            refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt_K,
              Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hTV⟩⟩
            · exact (Nat.le_div_iff_mul_le (by omega)).mp hj_lo
            · have h1 : L < 2 ^ (j + 1) * M' := (Nat.div_lt_iff_lt_mul (by omega)).mp hj_hi
              rw [pow_succ'] at h1; nlinarith
        have hcard_sum : (((Finset.Ico M (M + H)).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ) ≤
            3 + ∑ j ∈ Finset.range K,
              (((Finset.Ico (2 ^ j * M') (2 ^ j * M' + 2 ^ j * M')).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ) := by
          have h1 : ((Finset.Ico M (M + H)).filter (fun L => ε₀ < TV_R_E1L R L)).card ≤
              (Finset.Ico M 3).card +
              ∑ j ∈ Finset.range K,
                ((Finset.Ico (2 ^ j * M') (2 ^ j * M' + 2 ^ j * M')).filter (fun L => ε₀ < TV_R_E1L R L)).card :=
            (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_left Finset.card_biUnion_le _))
          have hI3 : (Finset.Ico M 3).card ≤ 3 := by rw [Nat.card_Ico]; omega
          have h2 : ((Finset.Ico M (M + H)).filter (fun L => ε₀ < TV_R_E1L R L)).card ≤
              3 + ∑ j ∈ Finset.range K,
                ((Finset.Ico (2 ^ j * M') (2 ^ j * M' + 2 ^ j * M')).filter (fun L => ε₀ < TV_R_E1L R L)).card :=
            le_trans h1 (Nat.add_le_add_right hI3 _)
          exact_mod_cast h2
        -- Wait: we only need blocks with `2^j * M' < 2 * H`? Wait: if `2^j * M' ≥ M + H`, the block
        -- doesn't intersect `[M, M + H)`, so intersect with `Finset.Ico M (M + H)` or simply bound
        -- `2^j * M' < 2^(K) * M' ≤ 2 * H * H`? Better: filter `j ∈ Finset.range K` by `2 ^ j * M' < M + H`!
        -- Even simpler: let `S_j := (Finset.range K).filter (fun j => 2 ^ j * M' < M + H)`!
        have hcov2 : (Finset.Ico M (M + H)).filter (fun L => ε₀ < TV_R_E1L R L) ⊆
            (Finset.Ico M 3) ∪
            ((Finset.range K).filter (fun j => 2 ^ j * M' < M + H)).biUnion (fun j =>
              (Finset.Ico (2 ^ j * M') (2 ^ j * M' + 2 ^ j * M')).filter (fun L => ε₀ < TV_R_E1L R L)) := by
          intro L hL
          have hmem := hcov hL
          rw [Finset.mem_union] at hmem ⊢
          rcases hmem with h1 | h2
          · exact Or.inl h1
          · right
            rcases Finset.mem_biUnion.mp h2 with ⟨j, hj, hLj⟩
            have hL_lt : L < M + H := (Finset.mem_Ico.mp (Finset.mem_filter.mp hL).1).2
            have h2j_le : 2 ^ j * M' ≤ L := (Finset.mem_Ico.mp (Finset.mem_filter.mp hLj).1).1
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, lt_of_le_of_lt h2j_le hL_lt⟩, hLj⟩
        have hcard_sum2 : (((Finset.Ico M (M + H)).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ) ≤
            3 + ∑ j ∈ (Finset.range K).filter (fun j => 2 ^ j * M' < M + H),
              (((Finset.Ico (2 ^ j * M') (2 ^ j * M' + 2 ^ j * M')).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ) := by
          have h1 := (Finset.card_le_card hcov2).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_left Finset.card_biUnion_le _))
          have hI3 : (Finset.Ico M 3).card ≤ 3 := by rw [Nat.card_Ico]; omega
          exact_mod_cast le_trans h1 (Nat.add_le_add_right hI3 _)
        have hterm : ∀ j ∈ (Finset.range K).filter (fun j => 2 ^ j * M' < M + H),
            (((Finset.Ico (2 ^ j * M') (2 ^ j * M' + 2 ^ j * M')).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ) ≤
              C₁ * (2 : ℝ) ^ C₂ * (Real.log (H : ℝ)) ^ C₂ := by
          intro j hj
          have hlt_MH : 2 ^ j * M' < M + H := (Finset.mem_filter.mp hj).2
          have hge3 : 3 ≤ 2 ^ j * M' := by
            have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
            nlinarith
          have h1 := hshort (2 ^ j * M') (2 ^ j * M') hge3 le_rfl
          have hlt_2H : ((2 ^ j * M' : ℕ) : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast (by omega : 2 ^ j * M' ≤ 2 * H)
          have hlog_le : Real.log ((2 ^ j * M' : ℕ) : ℝ) ≤ 2 * Real.log (H : ℝ) := by
            have h2 := Real.log_le_log (by positivity) hlt_2H
            rw [Real.log_mul (by norm_num) (by positivity)] at h2
            have hl2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
            linarith
          have hlog_pos : 0 ≤ Real.log ((2 ^ j * M' : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 ^ j * M'))
          have hpow := Real.rpow_le_rpow hlog_pos hlog_le hC₂.le
          rw [Real.mul_rpow (by norm_num) hlogH_pos.le] at hpow
          calc _ ≤ C₁ * (Real.log ((2 ^ j * M' : ℕ) : ℝ)) ^ C₂ := h1
            _ ≤ C₁ * ((2 : ℝ) ^ C₂ * (Real.log (H : ℝ)) ^ C₂) := mul_le_mul_of_nonneg_left hpow hC₁.le
            _ = C₁ * (2 : ℝ) ^ C₂ * (Real.log (H : ℝ)) ^ C₂ := by ring
        have hK_le : (K : ℝ) ≤ 3 * Real.log (H : ℝ) := by
          have hpow : (2 : ℝ) ^ Nat.log 2 H ≤ (H : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          have hlog := Real.log_le_log (by positivity) hpow
          rw [Real.log_pow] at hlog
          have hl2 := Real.log_two_gt_d9
          dsimp only [K]; push_cast; nlinarith
        have hcard_flt : (((Finset.range K).filter (fun j => 2 ^ j * M' < M + H)).card : ℝ) ≤ 3 * Real.log (H : ℝ) := by
          have h1 : ((Finset.range K).filter (fun j => 2 ^ j * M' < M + H)).card ≤ K :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
          exact (by exact_mod_cast h1 : _ ≤ (K : ℝ)).trans hK_le
        have hsum_le : ∑ j ∈ (Finset.range K).filter (fun j => 2 ^ j * M' < M + H),
              (((Finset.Ico (2 ^ j * M') (2 ^ j * M' + 2 ^ j * M')).filter (fun L => ε₀ < TV_R_E1L R L)).card : ℝ) ≤
            (3 * C₁ * (2 : ℝ) ^ C₂) * (Real.log (H : ℝ)) ^ C₂' := by
          calc _ ≤ ∑ _j ∈ (Finset.range K).filter (fun j => 2 ^ j * M' < M + H),
                (C₁ * (2 : ℝ) ^ C₂ * (Real.log (H : ℝ)) ^ C₂) := Finset.sum_le_sum hterm
            _ = (((Finset.range K).filter (fun j => 2 ^ j * M' < M + H)).card : ℝ) *
                  (C₁ * (2 : ℝ) ^ C₂ * (Real.log (H : ℝ)) ^ C₂) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (3 * Real.log (H : ℝ)) * (C₁ * (2 : ℝ) ^ C₂ * (Real.log (H : ℝ)) ^ C₂) :=
                mul_le_mul_of_nonneg_right hcard_flt (by positivity)
            _ = (3 * C₁ * (2 : ℝ) ^ C₂) * ((Real.log (H : ℝ)) ^ C₂ * (Real.log (H : ℝ)) ^ (1 : ℝ)) := by
                rw [Real.rpow_one]; ring
            _ = (3 * C₁ * (2 : ℝ) ^ C₂) * (Real.log (H : ℝ)) ^ C₂' := by
                rw [← Real.rpow_add hlogH_pos]
        dsimp only [C₁']
        have h3le : (3 : ℝ) ≤ 4 * (Real.log (H : ℝ)) ^ C₂' := by linarith
        linarith
    refine ⟨C₁', C₂', hC₁'_pos, hC₂'_pos, fun M H hH3 _ => hall M H hH3, fun N hN3 => ?_⟩
    have hsub : (Finset.Icc 1 N).filter (fun L => ε₀ < TV_R_E1L R L) ⊆
        (Finset.Ico 1 (1 + N)).filter (fun L => ε₀ < TV_R_E1L R L) := by
      intro L hL; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hL ⊢
      exact ⟨⟨hL.1.1, by omega⟩, hL.2⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hall 1 N hN3)
  · -- Part 2: Exact exponent-preserving `[1, N]` reduction from `3 ≤ H ≤ 2^(M / 4)`!
    intro F ε₀ C₁ C₂ M₀ hM₀ hC₁ hC₂ hwin N hN3
    set M_N : ℕ := max M₀ (4 * (Nat.log 2 N + 1))
    have hMN_ge : M₀ ≤ M_N := le_max_left _ _
    have hN_le_pow : N ≤ 2 ^ (M_N / 4) := by
      have h1 : Nat.log 2 N + 1 ≤ M_N / 4 := by
        have : 4 * (Nat.log 2 N + 1) ≤ M_N := le_max_right _ _
        omega
      have h2 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
      exact le_trans (le_of_lt h2) (Nat.pow_le_pow_right (by norm_num) h1)
    have hcov : (Finset.Icc 1 N).filter (fun L => ε₀ < F L) ⊆
        (Finset.Ico 1 M_N) ∪ ((Finset.Ico M_N (M_N + N)).filter (fun L => ε₀ < F L)) := by
      intro L hL
      have ⟨hLI, hF⟩ := Finset.mem_filter.mp hL
      have ⟨hL1, hLN⟩ := Finset.mem_Icc.mp hLI
      rw [Finset.mem_union]
      by_cases hlt : L < M_N
      · exact Or.inl (Finset.mem_Ico.mpr ⟨hL1, hlt⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hF⟩)
    have hcard : (((Finset.Icc 1 N).filter (fun L => ε₀ < F L)).card : ℝ) ≤
        (M_N : ℝ) + (((Finset.Ico M_N (M_N + N)).filter (fun L => ε₀ < F L)).card : ℝ) := by
      have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have hI : (Finset.Ico 1 M_N).card ≤ M_N := by rw [Nat.card_Ico]; omega
      exact_mod_cast le_trans h1 (Nat.add_le_add_right hI _)
    have hhi := hwin M_N N hMN_ge hN3 hN_le_pow
    have hlogN_gt1 : (1 : ℝ) < Real.log (N : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 3 := Real.log_lt_log (Real.exp_pos _) (lt_trans Real.exp_one_lt_d9 (by norm_num))
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
    have hlogN_le_pow : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ C₂ := by
      calc Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (Real.log (N : ℝ)) ^ C₂ := Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le hC₂
    have hMN_le : (M_N : ℝ) ≤ ((M₀ : ℝ) + 12) * (Real.log (N : ℝ)) ^ C₂ := by
      have h4log : (4 * (Nat.log 2 N + 1) : ℝ) ≤ 12 * Real.log (N : ℝ) := by
        have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hlog := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at hlog
        have hl2 := Real.log_two_gt_d9
        nlinarith
      have hMN_sum : (M_N : ℝ) ≤ (M₀ : ℝ) + 4 * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
        have : M_N ≤ M₀ + 4 * (Nat.log 2 N + 1) := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
        exact_mod_cast this
      push_cast at hMN_sum
      have h1 : (M₀ : ℝ) ≤ (M₀ : ℝ) * (Real.log (N : ℝ)) ^ C₂ :=
        le_mul_of_one_le_right (Nat.cast_nonneg M₀) (le_trans hlogN_gt1.le hlogN_le_pow)
      nlinarith
    linarith
  · -- Part 3: Exact `O(log* N)` tower collapse under `C₂ = 0`!
    intro F ε₀ C₁ M₀ hM₀ hC₁ hwin k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, add_zero]
      have h1 : ((Finset.Icc 1 M₀).filter (fun L => ε₀ < F L)).card ≤ M₀ := by
        calc _ ≤ (Finset.Icc 1 M₀).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = M₀ := by rw [Nat.card_Icc]; omega
      exact_mod_cast h1
    | succ k ih =>
      set M_k : ℕ := superExpTowerStep^[k] M₀
      have hMk_ge : M₀ ≤ M_k := by
        dsimp only [M_k]; clear ih
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Function.iterate_succ_apply']
          exact le_trans ihk (Nat.le_add_right _ _)
      have hstep_eq : superExpTowerStep^[k + 1] M₀ = M_k + 2 ^ (M_k / 4) := by
        rw [Function.iterate_succ_apply']; rfl
      rw [hstep_eq]
      have hcov : (Finset.Icc 1 (M_k + 2 ^ (M_k / 4))).filter (fun L => ε₀ < F L) ⊆
          ((Finset.Icc 1 M_k).filter (fun L => ε₀ < F L)) ∪
          ((Finset.Ico (M_k + 1) (M_k + 1 + 2 ^ (M_k / 4))).filter (fun L => ε₀ < F L)) := by
        intro L hL
        have ⟨hLI, hF⟩ := Finset.mem_filter.mp hL
        have ⟨hL1, hLhi⟩ := Finset.mem_Icc.mp hLI
        rw [Finset.mem_union]
        by_cases hle : L ≤ M_k
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hL1, hle⟩, hF⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hF⟩)
      have hcard : (((Finset.Icc 1 (M_k + 2 ^ (M_k / 4))).filter (fun L => ε₀ < F L)).card : ℝ) ≤
          (((Finset.Icc 1 M_k).filter (fun L => ε₀ < F L)).card : ℝ) +
          (((Finset.Ico (M_k + 1) (M_k + 1 + 2 ^ (M_k / 4))).filter (fun L => ε₀ < F L)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have hH3 : 3 ≤ 2 ^ (M_k / 4) := by
        have h3 : 3 ≤ M_k / 4 := by omega
        calc 3 ≤ 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (M_k / 4) := Nat.pow_le_pow_right (by norm_num) h3
      have hHle : 2 ^ (M_k / 4) ≤ 2 ^ ((M_k + 1) / 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hwin_k := hwin (M_k + 1) (2 ^ (M_k / 4)) (by omega) hH3 hHle
      push_cast; linarith

/-! ### Theorem 4: Constant-Multiplier `c_y == 1` Exponential Divergence Barrier (Wave 272B Theorem 1.1) -/

private lemma theta_p_q_brackets_w273 :
    (3 / 2 : ℝ) < θ_c ∧ θ_c < 8 / 5 ∧
    (5 / 8 : ℝ) < p_c ∧ p_c < 2 / 3 ∧
    (1 / 3 : ℝ) < q_c ∧ q_c < 3 / 8 ∧
    p_c * θ_c = 1 ∧ p_c + q_c = 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hth_lo : (3 / 2 : ℝ) < θ_c := by
    unfold θ_c; rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
    have h1 := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
  have hth_hi : θ_c < 8 / 5 := by
    unfold θ_c; rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
    have h1 := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
  have hpth : p_c * θ_c = 1 := by unfold p_c θ_c; field_simp [hlog2_pos.ne', hlog3_pos.ne']
  have hpq : p_c + q_c = 1 := by unfold q_c; ring
  exact ⟨hth_lo, hth_hi, by nlinarith, by nlinarith, by nlinarith, by nlinarith, hpth, hpq⟩

/-- Reversed `E`-bit ballot walk height `H(s) = x₀ + s - N_s(b) * θ_c`. -/
noncomputable def ballotHeight {B : ℕ} (x : ℝ) (b : Fin B → Bool) (s : ℕ) : ℝ :=
  x + (s : ℝ) - ((Finset.univ.filter (fun i : Fin B => i.val < s ∧ b i = true)).card : ℝ) * θ_c

/-- Ballot survival predicate `∀ s ≤ B, 0 < ballotHeight x b s`. -/
def ballotSurv {B : ℕ} (x : ℝ) (b : Fin B → Bool) : Prop :=
  ∀ s ≤ B, 0 < ballotHeight x b s

/-- Critical Bernoulli(`p_c`) probability weight of `b : Fin B → Bool`. -/
noncomputable def ballotBitProb {B : ℕ} (b : Fin B → Bool) : ℝ :=
  ∏ i : Fin B, if b i = true then p_c else q_c

/-- Unnormalized Doob `h`-transformed walk weight `doobWeight x b`. -/
noncomputable def doobWeight {B : ℕ} (x : ℝ) (b : Fin B → Bool) : ℝ :=
  if ballotSurv x b then ballotBitProb b * (ballotHeight x b B + 1) else 0

/-- Constant-multiplier (`c_y ≡ 1`) `ALL-ODD` functional `Y_E^{(1)}(z)` (Wave 272B Theorem 1.1). -/
noncomputable def YConstMult (E : ℕ) (x₀ : ℝ) (z : ZMod (2 ^ E)) : ℝ :=
  (1 / doobG E false false x₀) *
    ∑ b : Fin E → Bool,
      doobWeight x₀ b *
        ∏ y ∈ Finset.Icc 2 E,
          if h : y - 1 < E then
            if b ⟨y - 1, h⟩ = true then
              |Real.cos (Real.pi * (z.val : ℝ) / (2 ^ y : ℝ))|
            else 1
          else 1

private lemma doobG_false_par_eq_w273 (rem : ℕ) (par : Bool) (x : ℝ) :
    doobG rem false par x = doobG rem false false x := by
  induction rem generalizing par x with
  | zero => rfl
  | succ rem ih =>
    unfold doobG
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte, Bool.false_eq_true, false_and]
      rw [ih par (x + 1), ih (!par) (x + 1 - θ_c), ih (!false) (x + 1 - θ_c)]
    · simp only [hx, ↓reduceIte]

private lemma doobWeight_nonneg_w273 {B : ℕ} (x : ℝ) (b : Fin B → Bool) : 0 ≤ doobWeight x b := by
  obtain ⟨_, _, hp_lo, _, hq_lo, _, _, _⟩ := theta_p_q_brackets_w273
  unfold doobWeight; split_ifs with h
  · have hB := h B le_rfl
    have hp : 0 ≤ ballotBitProb b := Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
    exact mul_nonneg hp (by linarith)
  · exact le_rfl

private lemma doobG_zero_of_nonpos_w273 (rem : ℕ) (x : ℝ) (hx : x ≤ 0) :
    doobG rem false false x = 0 := by
  cases rem <;> simp [doobG, not_lt.mpr hx]

/-- Exact Doob `h`-transform zero-bit conditioning lower bound: forcing `b i = false` on any
subset `F ⊆ Fin B` preserves at least `q_c ^ F.card * doobG B false false x` of total Doob weight! -/
private lemma doobWeight_forced_false_lower_w273 (B : ℕ) :
    ∀ (x : ℝ) (F : Finset (Fin B)), 0 < x →
      q_c ^ F.card * doobG B false false x ≤
        ∑ b ∈ Finset.univ.filter (fun b : Fin B → Bool => ∀ i ∈ F, b i = false), doobWeight x b := by
  obtain ⟨_, _, hp_lo, _, hq_lo, _, _, _⟩ := theta_p_q_brackets_w273
  induction B with
  | zero =>
    intro x F hx
    have hF0 : F = ∅ := Finset.eq_empty_of_forall_notMem fun i _ => i.elim0
    subst hF0
    have huniv : (Finset.univ.filter (fun b : Fin 0 → Bool => ∀ i ∈ (∅ : Finset (Fin 0)), b i = false)) =
        {Fin.elim0} := by ext b; simp [funext_iff]
    rw [huniv, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul]
    have hsurv : ballotSurv x (Fin.elim0 : Fin 0 → Bool) := fun s hs => by
      have : s = 0 := by omega
      subst this; simpa [ballotHeight] using hx
    unfold doobG doobWeight ballotBitProb ballotHeight
    simp [hx, hsurv]
  | succ B ih =>
    intro x F hx
    have hsplit : ∀ G : (Fin (B + 1) → Bool) → ℝ,
        ∑ b : Fin (B + 1) → Bool, G b =
          (∑ b' : Fin B → Bool, G (Fin.cons false b')) +
          (∑ b' : Fin B → Bool, G (Fin.cons true b')) := by
      intro G
      have hη : ∀ b : Fin (B + 1) → Bool,
          Fin.cons (α := fun _ => Bool) (b 0) (fun i => b i.succ) = b := fun b => by
        ext i; cases i using Fin.cases <;> rfl
      let eCons : (Fin (B + 1) → Bool) ≃ Bool × (Fin B → Bool) :=
        { toFun := fun b => (b 0, fun i => b i.succ)
          invFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
          left_inv := hη
          right_inv := fun p => by ext <;> simp }
      rw [Fintype.sum_equiv eCons G (fun p => G (Fin.cons (α := fun _ => Bool) p.1 p.2))
        (fun b => congrArg G (hη b).symm), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    have hheight_cons : ∀ (bit : Bool) (b' : Fin B → Bool) (s : ℕ),
        ballotHeight x (Fin.cons (α := fun _ => Bool) bit b') (s + 1) =
          ballotHeight (x + 1 - if bit = true then θ_c else 0) b' s := by
      intro bit b' s; unfold ballotHeight
      have hcard : (Finset.univ.filter (fun i : Fin (B + 1) =>
            i.val < s + 1 ∧ Fin.cons (α := fun _ => Bool) bit b' i = true)).card =
          (if bit = true then 1 else 0) +
          (Finset.univ.filter (fun i : Fin B => i.val < s ∧ b' i = true)).card := by
        have h1 : (Finset.univ.filter (fun i : Fin (B + 1) =>
              i.val < s + 1 ∧ Fin.cons (α := fun _ => Bool) bit b' i = true)).card =
            ∑ i : Fin (B + 1), if i.val < s + 1 ∧ Fin.cons (α := fun _ => Bool) bit b' i = true then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
        have h2 : (Finset.univ.filter (fun i : Fin B => i.val < s ∧ b' i = true)).card =
            ∑ i : Fin B, if i.val < s ∧ b' i = true then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
        rw [h1, h2, Fin.sum_univ_succ]; simp
      rw [hcard]; push_cast; split_ifs <;> ring
    have hsurv_cons : ∀ (bit : Bool) (b' : Fin B → Bool),
        ballotSurv x (Fin.cons bit b') ↔
          (0 < x ∧ ballotSurv (x + 1 - if bit = true then θ_c else 0) b') := by
      intro bit b'; unfold ballotSurv; constructor
      · intro h; refine ⟨by simpa [ballotHeight] using h 0 (Nat.zero_le _), fun s hs => ?_⟩
        rw [← hheight_cons bit b' s]; exact h (s + 1) (by omega)
      · rintro ⟨hx', h'⟩ s hs
        cases s with
        | zero => simpa [ballotHeight] using hx'
        | succ s => rw [hheight_cons bit b' s]; exact h' s (by omega)
    have hW_cons : ∀ (bit : Bool) (b' : Fin B → Bool),
        doobWeight x (Fin.cons bit b') =
          (if bit = true then p_c else q_c) * doobWeight (x + 1 - if bit = true then θ_c else 0) b' := by
      intro bit b'; unfold doobWeight ballotBitProb
      rw [hsurv_cons bit b', hheight_cons bit b' B, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hx, true_and]
      split_ifs <;> ring
    set F' : Finset (Fin B) := Finset.univ.filter (fun i : Fin B => i.succ ∈ F)
    have hF_iff : ∀ (bit : Bool) (b' : Fin B → Bool),
        (∀ i ∈ F, Fin.cons (α := fun _ => Bool) bit b' i = false) ↔
          ((0 ∈ F → bit = false) ∧ ∀ j ∈ F', b' j = false) := by
      intro bit b'; constructor
      · intro h; refine ⟨fun h0 => by simpa using h 0 h0, fun j hj => by
          simpa using h j.succ (Finset.mem_filter.mp hj).2⟩
      · rintro ⟨h0, h1⟩ i hi
        cases i using Fin.cases with
        | zero => exact h0 hi
        | succ j => exact h1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    rw [Finset.sum_filter, hsplit]
    have hf_sum : ∑ b' : Fin B → Bool,
          (if ∀ i ∈ F, Fin.cons (α := fun _ => Bool) false b' i = false then doobWeight x (Fin.cons false b') else 0) =
        q_c * ∑ b' ∈ Finset.univ.filter (fun b' : Fin B → Bool => ∀ j ∈ F', b' j = false),
          doobWeight (x + 1) b' := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      have hiff := hF_iff false b'
      by_cases h' : ∀ j ∈ F', b' j = false
      · have hl : ∀ i ∈ F, Fin.cons (α := fun _ => Bool) false b' i = false := hiff.mpr ⟨fun _ => rfl, h'⟩
        rw [ite_eq_left hl, ite_eq_left h', hW_cons false b']
        simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      · have hl : ¬ ∀ i ∈ F, Fin.cons (α := fun _ => Bool) false b' i = false := fun h => h' (hiff.mp h).2
        rw [ite_eq_right hl, ite_eq_right h', mul_zero]
    rw [hf_sum]
    by_cases h0F : (0 : Fin (B + 1)) ∈ F
    · -- `0 ∈ F`: `F.card = F'.card + 1`, true branch vanishes, use Doob sandwich `x + 1 < doobG B (x + 1)` and `doobG (B + 1) x ≤ x + 1`!
      have hcard_eq : F.card = F'.card + 1 := by
        have hbij : (F.erase 0).card = F'.card := by
          refine Finset.card_bij (fun i hi => i.pred (Finset.mem_erase.mp hi).1) ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            simpa using (Finset.mem_erase.mp hi).2
          · intro i₁ h1 i₂ h2 heq
            have h := congrArg Fin.succ heq
            simpa using h
          · intro j hj; refine ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, (Finset.mem_filter.mp hj).2⟩, by simp⟩
        have := Finset.card_erase_add_one h0F
        omega
      have ht_zero : ∑ b' : Fin B → Bool,
            (if ∀ i ∈ F, Fin.cons (α := fun _ => Bool) true b' i = false then doobWeight x (Fin.cons true b') else 0) = 0 :=
        Finset.sum_eq_zero fun b' _ => by
          have hl : ¬ ∀ i ∈ F, Fin.cons (α := fun _ => Bool) true b' i = false := fun h => by
            have := ((hF_iff true b').mp h).1 h0F; cases this
          rw [ite_eq_right hl]
      rw [ht_zero, add_zero, hcard_eq, pow_succ']
      have hih := ih (x + 1) F' (by linarith)
      have hsand_hi := (theorem_doob_h_transform_ballot_sandwich.1 (B + 1) false false x hx).2
      have hsand_lo := (theorem_doob_h_transform_ballot_sandwich.1 B false false (x + 1) (by linarith)).1
      calc q_c * q_c ^ F'.card * doobG (B + 1) false false x
          ≤ q_c * q_c ^ F'.card * (x + 1) := mul_le_mul_of_nonneg_left hsand_hi (by positivity)
        _ ≤ q_c * q_c ^ F'.card * doobG B false false (x + 1) := mul_le_mul_of_nonneg_left hsand_lo.le (by positivity)
        _ = q_c * (q_c ^ F'.card * doobG B false false (x + 1)) := by ring
        _ ≤ q_c * ∑ b' ∈ Finset.univ.filter (fun b' : Fin B → Bool => ∀ j ∈ F', b' j = false),
              doobWeight (x + 1) b' := mul_le_mul_of_nonneg_left hih (by linarith)
    · -- `0 ∉ F`: `F.card = F'.card`, keep BOTH branches!
      have hcard_eq : F.card = F'.card := by
        refine Finset.card_bij (fun i hi => i.pred (fun h => h0F (h ▸ hi))) ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          simpa using hi
        · intro i₁ _ i₂ _ heq; have h := congrArg Fin.succ heq; simpa using h
        · intro j hj; exact ⟨j.succ, (Finset.mem_filter.mp hj).2, by simp⟩
      have ht_sum : ∑ b' : Fin B → Bool,
            (if ∀ i ∈ F, Fin.cons (α := fun _ => Bool) true b' i = false then doobWeight x (Fin.cons true b') else 0) =
          p_c * ∑ b' ∈ Finset.univ.filter (fun b' : Fin B → Bool => ∀ j ∈ F', b' j = false),
            doobWeight (x + 1 - θ_c) b' := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        have hiff := hF_iff true b'
        by_cases h' : ∀ j ∈ F', b' j = false
        · have hl : ∀ i ∈ F, Fin.cons (α := fun _ => Bool) true b' i = false := hiff.mpr ⟨fun h0 => absurd h0 h0F, h'⟩
          rw [ite_eq_left hl, ite_eq_left h', hW_cons true b']
          simp only [↓reduceIte]
        · have hl : ¬ ∀ i ∈ F, Fin.cons (α := fun _ => Bool) true b' i = false := fun h => h' (hiff.mp h).2
          rw [ite_eq_right hl, ite_eq_right h', mul_zero]
      rw [ht_sum, hcard_eq]
      have hih_f := ih (x + 1) F' (by linarith)
      have hih_t : q_c ^ F'.card * doobG B false false (x + 1 - θ_c) ≤
          ∑ b' ∈ Finset.univ.filter (fun b' : Fin B → Bool => ∀ j ∈ F', b' j = false),
            doobWeight (x + 1 - θ_c) b' := by
        by_cases hy : 0 < x + 1 - θ_c
        · exact ih (x + 1 - θ_c) F' hy
        · rw [doobG_zero_of_nonpos_w273 B _ (not_lt.mp hy), mul_zero]
          exact Finset.sum_nonneg fun b' _ => doobWeight_nonneg_w273 _ b'
      conv_lhs => unfold doobG
      rw [ite_eq_left hx]
      simp only [Bool.false_eq_true, false_and, ↓reduceIte, doobG_false_par_eq_w273]
      have h1 := mul_le_mul_of_nonneg_left hih_f (by linarith : 0 ≤ q_c)
      have h2 := mul_le_mul_of_nonneg_left hih_t (by linarith : 0 ≤ p_c)
      linarith

private lemma one_sub_sq_div_two_le_cos_w273 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht => Real.sin_le ht
  let g : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
    · intro t _
      have hd1 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
      have hd2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
        have h := ((hasDerivAt_pow 2 t).div_const 2).const_sub (1 : ℝ)
        convert h using 1; ring
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hd1 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
      have hd2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
        have h := ((hasDerivAt_pow 2 t).div_const 2).const_sub (1 : ℝ)
        convert h using 1; ring
      have hdg : HasDerivAt g (-Real.sin t - (-t)) t := hd1.sub hd2
      rw [hdg.deriv]; linarith [h1 t ht.le]
  have hge := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rw [hg0] at hge; dsimp [g] at hge; linarith

private lemma exp_neg_two_mul_le_one_sub_w273 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 1 + 2 * u + (2 * u) ^ 2 / 2 ≤ Real.exp (2 * u) := by
    have := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * u by linarith) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at this
    simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at this
    linarith
  have hprod : 1 ≤ Real.exp (2 * u) * (1 - u) := by
    have hpoly : 1 ≤ (1 + 2 * u + (2 * u) ^ 2 / 2) * (1 - u) := by nlinarith [sq_nonneg u]
    exact le_trans hpoly (mul_le_mul_of_nonneg_right h1 (by linarith))
  have hpos := Real.exp_pos (2 * u)
  rw [show -2 * u = -(2 * u) by ring, Real.exp_neg]
  have hinv := (inv_le_iff_one_le_mul₀' hpos).mpr hprod
  exact hinv

private lemma abs_cos_add_int_mul_pi_w273 (x : ℝ) (k : ℤ) :
    |Real.cos (x + (k : ℝ) * Real.pi)| = |Real.cos x| := by
  rw [Real.cos_add_int_mul_pi, abs_mul]
  have h1 : |(-1 : ℝ) ^ k| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
  rw [h1, one_mul]

/-- **Pillar 2, Theorem 4 (`theorem_constant_multiplier_exp_divergence_barrier`).**
Unconditional Exponential Divergence Barrier for the Constant-Multiplier (`c_y ≡ 1`) Model
(Wave 272B Theorem 1.1):
For EVERY `E ≥ 8`, EVERY `x₀ > 0`, and EVERY constant `p > 0`, letting `c₀ = 1 / 4` and
`c_step = q_c / 3 > 1 / 9`, the `p`-th moment of `YConstMult E x₀ z` over odd residues mod `2^E`
diverges EXPONENTIALLY in `E`:
`2 ^ E * ((1 / (2 ^ (E - 1) : ℝ)) * ∑ z ∈ oddResidues E, (YConstMult E x₀ z) ^ p) ≥ 2 * (1 / 4 : ℝ) ^ p * (1 + (q_c / 3 : ℝ) ^ p) ^ (E / 4)`!
Consequently, NO multiplier-blind odd-Haar inequality can prove `O_p(1)` or `poly(E)` freezing for
any constant `p > 0`. -/
theorem theorem_constant_multiplier_exp_divergence_barrier
    (E : ℕ) (hE : 8 ≤ E) (x₀ p : ℝ) (hx₀ : 0 < x₀) (hp : 0 < p) :
    2 * (1 / 4 : ℝ) ^ p * (1 + (q_c / 3 : ℝ) ^ p) ^ (E / 4) ≤
      (2 : ℝ) ^ E * ((1 / (2 ^ (E - 1) : ℝ)) *
        ∑ z ∈ (Finset.univ : Finset (ZMod (2 ^ E))).filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1),
          (YConstMult E x₀ z) ^ p) := by
  obtain ⟨_, _, _, _, hq_lo, _, _, _⟩ := theta_p_q_brackets_w273
  have : NeZero (2 ^ E) := ⟨by positivity⟩
  set L : ℕ := E / 4
  have hdoob_pos : 0 < doobG E false false x₀ :=
    lt_trans hx₀ (theorem_doob_h_transform_ballot_sandwich.1 E false false x₀ hx₀).1
  -- Define the `2^L` pairwise distinct odd residues `zOf S = 1 + ∑_{j ∈ S} 2^(4 j - 1) mod 2^E`
  -- for `S ⊆ Finset.Icc 1 L`.
  let zNat : Finset ℕ → ℕ := fun S => 1 + ∑ j ∈ S, 2 ^ (4 * j - 1)
  let zMod : Finset ℕ → ZMod (2 ^ E) := fun S => (zNat S : ZMod (2 ^ E))
  have hzNat_lt : ∀ S ∈ (Finset.Icc 1 L).powerset, zNat S < 2 ^ E := by
    intro S hS
    have hS_sub : S ⊆ Finset.Icc 1 L := Finset.mem_powerset.mp hS
    have hsum_le : ∑ j ∈ S, 2 ^ (4 * j - 1) ≤ ∑ k ∈ Finset.Ico 1 E, 2 ^ k := by
      have hinj : S.image (fun j => 4 * j - 1) ⊆ Finset.Ico 1 E := by
        intro m hm; rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
        have ⟨hj1, hjL⟩ := Finset.mem_Icc.mp (hS_sub hj)
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hsum_img : ∑ j ∈ S, 2 ^ (4 * j - 1) = ∑ m ∈ S.image (fun j => 4 * j - 1), 2 ^ m := by
        rw [Finset.sum_image]; intro a ha b hb heq
        have ha1 := (Finset.mem_Icc.mp (hS_sub ha)).1
        have hb1 := (Finset.mem_Icc.mp (hS_sub hb)).1
        dsimp only at heq; omega
      rw [hsum_img]
      exact Finset.sum_le_sum_of_subset hinj
    have hgeom : 1 + ∑ k ∈ Finset.Ico 1 E, 2 ^ k < 2 ^ E := by
      have hsplit : Finset.range E = insert 0 (Finset.Ico 1 E) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h1 : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
      have hsumE := h1 E
      rw [hsplit, Finset.sum_insert (by simp)] at hsumE
      omega
    dsimp only [zNat]; omega
  have hzNat_odd : ∀ S ∈ (Finset.Icc 1 L).powerset, zNat S % 2 = 1 := by
    intro S hS
    have hS_sub : S ⊆ Finset.Icc 1 L := Finset.mem_powerset.mp hS
    have hdvd : 2 ∣ ∑ j ∈ S, 2 ^ (4 * j - 1) := Finset.dvd_sum fun j hj => by
      have hj1 := (Finset.mem_Icc.mp (hS_sub hj)).1
      exact dvd_pow_self 2 (by omega)
    rcases hdvd with ⟨q, hq⟩; dsimp only [zNat]; omega
  -- Pairwise distinctness of `zMod` on `(Finset.Icc 1 L).powerset` via bit test (`Nat.testBit`)!
  have hzMod_inj : Set.InjOn zMod ((Finset.Icc 1 L).powerset : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    have h1 := hzNat_lt S₁ hS₁; have h2 := hzNat_lt S₂ hS₂
    have hval := congrArg ZMod.val hEq
    dsimp only [zMod] at hval
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    have hsum_eq : ∑ j ∈ S₁, 2 ^ (4 * j - 1) = ∑ j ∈ S₂, 2 ^ (4 * j - 1) := by
      dsimp only [zNat] at hval; omega
    -- Distinct subsets of `Icc 1 L` differ at their max element `m`, where `2^(4m-1) > ∑_{j<m} 2^(4j-1)`!
    by_contra hne
    have hsym_ne : (symmDiff S₁ S₂).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro he; exact hne (symmDiff_eq_bot.mp he)
    set m := (symmDiff S₁ S₂).max' hsym_ne
    have hm_mem := Finset.max'_mem (symmDiff S₁ S₂) hsym_ne
    have hm_le : ∀ j ∈ symmDiff S₁ S₂, j ≤ m := fun j hj => Finset.le_max' _ j hj
    have hm_ge1 : 1 ≤ m := by
      rcases Finset.mem_symmDiff.mp hm_mem with ⟨h, _⟩ | ⟨h, _⟩
      · exact (Finset.mem_Icc.mp (Finset.mem_powerset.mp hS₁ h)).1
      · exact (Finset.mem_Icc.mp (Finset.mem_powerset.mp hS₂ h)).1
    -- Split each sum into `> m` (identical!) and `≤ m`.
    have hgt_eq : S₁.filter (fun j => m < j) = S₂.filter (fun j => m < j) := by
      ext j; simp only [Finset.mem_filter]; constructor
      · rintro ⟨h1j, hmj⟩; refine ⟨?_, hmj⟩; by_contra h2j
        have := hm_le j (Finset.mem_symmDiff.mpr (Or.inl ⟨h1j, h2j⟩)); omega
      · rintro ⟨h2j, hmj⟩; refine ⟨?_, hmj⟩; by_contra h1j
        have := hm_le j (Finset.mem_symmDiff.mpr (Or.inr ⟨h2j, h1j⟩)); omega
    have hle_eq : ∑ j ∈ S₁.filter (fun j => ¬ m < j), 2 ^ (4 * j - 1) =
        ∑ j ∈ S₂.filter (fun j => ¬ m < j), 2 ^ (4 * j - 1) := by
      have hs1 := (Finset.sum_filter_add_sum_filter_not S₁ (fun j => m < j) (fun j => 2 ^ (4 * j - 1))).symm
      have hs2 := (Finset.sum_filter_add_sum_filter_not S₂ (fun j => m < j) (fun j => 2 ^ (4 * j - 1))).symm
      rw [hgt_eq] at hs1; omega
    have hsmall : ∀ (T : Finset ℕ), T ⊆ Finset.Icc 1 L → m ∉ T →
        ∑ j ∈ T.filter (fun j => ¬ m < j), 2 ^ (4 * j - 1) < 2 ^ (4 * m - 1) := by
      intro T hT hmT
      have hsub_img : (T.filter (fun j => ¬ m < j)).image (fun j => 4 * j - 1) ⊆ Finset.range (4 * m - 1) := by
        intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        have ⟨hjT, hjle⟩ := Finset.mem_filter.mp hj
        have hjne : j ≠ m := fun he => hmT (he ▸ hjT)
        have hj1 := (Finset.mem_Icc.mp (hT hjT)).1
        exact Finset.mem_range.mpr (by omega)
      have hsum_img : ∑ j ∈ T.filter (fun j => ¬ m < j), 2 ^ (4 * j - 1) =
          ∑ k ∈ (T.filter (fun j => ¬ m < j)).image (fun j => 4 * j - 1), 2 ^ k := by
        rw [Finset.sum_image]; intro a ha b hb heq
        have ha1 := (Finset.mem_Icc.mp (hT (Finset.mem_filter.mp ha).1)).1
        have hb1 := (Finset.mem_Icc.mp (hT (Finset.mem_filter.mp hb).1)).1
        dsimp only at heq; omega
      rw [hsum_img]
      have h1 : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
      have hle_rg := Finset.sum_le_sum_of_subset (f := fun k : ℕ => 2 ^ k) hsub_img
      have := h1 (4 * m - 1); omega
    rcases Finset.mem_symmDiff.mp hm_mem with ⟨h1m, h2m⟩ | ⟨h2m, h1m⟩
    · have hge : 2 ^ (4 * m - 1) ≤ ∑ j ∈ S₁.filter (fun j => ¬ m < j), 2 ^ (4 * j - 1) :=
        Finset.single_le_sum (f := fun j => 2 ^ (4 * j - 1)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨h1m, by omega⟩)
      have hlt := hsmall S₂ (Finset.mem_powerset.mp hS₂) h2m
      omega
    · have hge : 2 ^ (4 * m - 1) ≤ ∑ j ∈ S₂.filter (fun j => ¬ m < j), 2 ^ (4 * j - 1) :=
        Finset.single_le_sum (f := fun j => 2 ^ (4 * j - 1)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨h2m, by omega⟩)
      have hlt := hsmall S₁ (Finset.mem_powerset.mp hS₁) h1m
      omega
  -- Pointwise lower bound `YConstMult E x₀ (zMod S) ≥ (1 / 4) * (q_c / 3)^S.card`!
  have hY_lb : ∀ S ∈ (Finset.Icc 1 L).powerset,
      (1 / 4 : ℝ) * (q_c / 3 : ℝ) ^ S.card ≤ YConstMult E x₀ (zMod S) := by
    intro S hS
    have hS_sub : S ⊆ Finset.Icc 1 L := Finset.mem_powerset.mp hS
    have hz_val : (zMod S).val = zNat S := ZMod.val_natCast_of_lt (hzNat_lt S hS)
    -- Step A: Forced-false positions `F_S = {⟨4*j - 1, _⟩ | j ∈ S}` have `F_S.card = S.card`!
    let F_S : Finset (Fin E) := Finset.univ.filter (fun i : Fin E => ∃ j ∈ S, i.val = 4 * j - 1)
    have hFS_card : F_S.card = S.card := by
      refine Finset.card_bij (fun i _ => (i.val + 1) / 4) ?_ ?_ ?_
      · intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨j, hj, hij⟩
        have hj1 := (Finset.mem_Icc.mp (hS_sub hj)).1
        have : (i.val + 1) / 4 = j := by omega
        rwa [this]
      · intro i₁ h1 i₂ h2 heq
        rcases (Finset.mem_filter.mp h1).2 with ⟨j₁, hj₁, hi1⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨j₂, hj₂, hi2⟩
        have hj1' := (Finset.mem_Icc.mp (hS_sub hj₁)).1
        have hj2' := (Finset.mem_Icc.mp (hS_sub hj₂)).1
        exact Fin.ext (by omega)
      · intro j hj
        have ⟨hj1, hjL⟩ := Finset.mem_Icc.mp (hS_sub hj)
        refine ⟨⟨4 * j - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, rfl⟩, by dsimp; omega⟩
    -- Step B: Healing cosine product lower bound on all `y ∈ Icc 2 E` with `y ∉ 4 * S`:
    -- `∏_{y ∈ (Icc 2 E).filter (fun y => ∀ j ∈ S, y ≠ 4 * j)} |cos(π * zNat S / 2^y)| ≥ (1 / 4) * (1 / 3)^S.card`!
    set Y_good : Finset ℕ := (Finset.Icc 2 E).filter (fun y => ∀ j ∈ S, y ≠ 4 * j)
    have hheal_prod : (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ S.card ≤
        ∏ y ∈ Y_good, |Real.cos (Real.pi * (zNat S : ℝ) / (2 ^ y : ℝ))| := by
      -- For each `y ∈ Y_good`, classify by `S_lt y := S.filter (fun j => 4 * j < y)` (empty vs nonempty).
      have hcos_y : ∀ y ∈ Y_good,
          (if hne : (S.filter (fun j => 4 * j < y)).Nonempty then
            let r := y - 4 * (S.filter (fun j => 4 * j < y)).max' hne
            if r = 1 then (1 / 2 : ℝ) else Real.exp (-4 / (4 : ℝ) ^ r)
          else
            if y = 2 then (1 / 2 : ℝ) else Real.exp (-16 / (4 : ℝ) ^ y)) ≤
          |Real.cos (Real.pi * (zNat S : ℝ) / (2 ^ y : ℝ))| := by
        intro y hy
        have ⟨hyI, hy_ne⟩ := Finset.mem_filter.mp hy
        have ⟨hy2, hyE⟩ := Finset.mem_Icc.mp hyI
        -- Split `zNat S` into terms with `4 * j < y` and terms with `4 * j > y` (`2^y ∣ 2^(4j - 1)`!).
        have hsplit_z : (zNat S : ℝ) =
            (1 + (∑ j ∈ S.filter (fun j => 4 * j < y), 2 ^ (4 * j - 1) : ℕ) : ℝ) +
            ((∑ j ∈ S.filter (fun j => ¬ 4 * j < y), 2 ^ (4 * j - 1 - y) : ℕ) : ℝ) * (2 ^ y : ℝ) := by
          have hnat : zNat S = (1 + ∑ j ∈ S.filter (fun j => 4 * j < y), 2 ^ (4 * j - 1)) +
              (∑ j ∈ S.filter (fun j => ¬ 4 * j < y), 2 ^ (4 * j - 1 - y)) * 2 ^ y := by
            dsimp only [zNat]
            have h1 := (Finset.sum_filter_add_sum_filter_not S (fun j => 4 * j < y) (fun j => 2 ^ (4 * j - 1))).symm
            have h2 : ∑ j ∈ S.filter (fun j => ¬ 4 * j < y), 2 ^ (4 * j - 1) =
                (∑ j ∈ S.filter (fun j => ¬ 4 * j < y), 2 ^ (4 * j - 1 - y)) * 2 ^ y := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj => ?_
              have ⟨hjS, hge⟩ := Finset.mem_filter.mp hj
              have hne' := hy_ne j hjS
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            omega
          exact_mod_cast hnat
        set A_y : ℕ := 1 + ∑ j ∈ S.filter (fun j => 4 * j < y), 2 ^ (4 * j - 1)
        set Q_y : ℕ := ∑ j ∈ S.filter (fun j => ¬ 4 * j < y), 2 ^ (4 * j - 1 - y)
        have harg : Real.pi * (zNat S : ℝ) / (2 ^ y : ℝ) =
            Real.pi * (A_y : ℝ) / (2 ^ y : ℝ) + ((Q_y : ℤ) : ℝ) * Real.pi := by
          rw [hsplit_z]; dsimp only [A_y, Q_y]; push_cast
          field_simp [(by positivity : (2 ^ y : ℝ) ≠ 0)]
        rw [harg, abs_cos_add_int_mul_pi_w273]
        set θ : ℝ := Real.pi * (A_y : ℝ) / (2 ^ y : ℝ)
        have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
        by_cases hne : (S.filter (fun j => 4 * j < y)).Nonempty
        · rw [dite_eq_left hne]
          set jStar := (S.filter (fun j => 4 * j < y)).max' hne
          set r : ℕ := y - 4 * jStar
          have hjStar_mem := Finset.max'_mem (S.filter (fun j => 4 * j < y)) hne
          have hjStar_S : jStar ∈ S := (Finset.mem_filter.mp hjStar_mem).1
          have hjStar_lt : 4 * jStar < y := (Finset.mem_filter.mp hjStar_mem).2
          have hjStar_ge1 : 1 ≤ jStar := (Finset.mem_Icc.mp (hS_sub hjStar_S)).1
          have hr1 : 1 ≤ r := by omega
          -- Bound `A_y ≤ 1 + ∑_{i=1}^{jStar} 2^(4i-1) ≤ (143/120) * 2^(4*jStar - 1) * ...`
          -- Even cleaner: `15 * (A_y : ℝ) ≤ 17 * (2 : ℝ) ^ (4 * jStar - 1)`!
          have hAy_le : 15 * A_y ≤ 17 * 2 ^ (4 * jStar - 1) := by
            by_cases hj1_eq : jStar = 1
            · have hsub1 : S.filter (fun j => 4 * j < y) ⊆ {1} := fun j hj => by
                have hj1 := (Finset.mem_Icc.mp (hS_sub (Finset.mem_filter.mp hj).1)).1
                have hjle := Finset.le_max' (S.filter (fun j => 4 * j < y)) j hj
                rw [Finset.mem_singleton]; omega
              have hsum1 : ∑ j ∈ S.filter (fun j => 4 * j < y), 2 ^ (4 * j - 1) ≤ 8 := by
                calc _ ≤ ∑ j ∈ ({1} : Finset ℕ), 2 ^ (4 * j - 1) := Finset.sum_le_sum_of_subset hsub1
                  _ = 8 := by decide
              dsimp only [A_y]; rw [hj1_eq]; norm_num; omega
            · have hsum_le : 15 * ∑ j ∈ S.filter (fun j => 4 * j < y), 2 ^ (4 * j - 1) ≤
                  16 * 2 ^ (4 * jStar - 1) := by
                have hsub : S.filter (fun j => 4 * j < y) ⊆ Finset.Icc 1 jStar := fun j hj =>
                  Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS_sub (Finset.mem_filter.mp hj).1)).1,
                    Finset.le_max' _ j hj⟩
                have hle1 := Finset.sum_le_sum_of_subset (f := fun j : ℕ => 2 ^ (4 * j - 1)) hsub
                have hgeom : ∀ m : ℕ, 1 ≤ m → 15 * ∑ j ∈ Finset.Icc 1 m, 2 ^ (4 * j - 1) ≤ 16 * 2 ^ (4 * m - 1) := by
                  intro m hm; induction m with
                  | zero => omega
                  | succ m ihm =>
                    by_cases hm0 : m = 0
                    · subst hm0; decide
                    · have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                      rw [hI, Finset.sum_insert (by simp)]
                      have h1 := ihm (by omega)
                      have hpow : 2 ^ (4 * (m + 1) - 1) = 16 * 2 ^ (4 * m - 1) := by
                        rw [show 4 * (m + 1) - 1 = (4 * m - 1) + 4 by omega, pow_add]; ring
                      omega
                exact le_trans (Nat.mul_le_mul_left 15 hle1) (hgeom jStar hjStar_ge1)
              have h15_le : 15 ≤ 2 ^ (4 * jStar - 1) := by
                have : 7 ≤ 4 * jStar - 1 := by omega
                have h1 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) this
                norm_num at h1; omega
              dsimp only [A_y]; omega
          have hθ_ub : θ ≤ 2 / (2 : ℝ) ^ r := by
            dsimp only [θ]
            have hpow : (2 : ℝ) ^ y = (2 : ℝ) ^ (4 * jStar - 1) * (2 : ℝ) ^ (r + 1) := by
              rw [← pow_add]; congr 1; omega
            have hAyR : (A_y : ℝ) ≤ (17 / 15 : ℝ) * (2 : ℝ) ^ (4 * jStar - 1) := by
              have : 15 * (A_y : ℝ) ≤ 17 * (2 : ℝ) ^ (4 * jStar - 1) := by exact_mod_cast hAy_le
              linarith
            have hpi : Real.pi < 315 / 100 := lt_trans Real.pi_lt_d4 (by norm_num)
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (4 * jStar - 1) := by positivity
            have h2rpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
            have hpiA : Real.pi * (A_y : ℝ) ≤ 4 * (2 : ℝ) ^ (4 * jStar - 1) := by nlinarith
            rw [hpow, pow_succ']
            rw [div_le_div_iff₀ (by positivity) h2rpos]
            nlinarith
          have hcos_ge : 1 - θ ^ 2 / 2 ≤ |Real.cos θ| :=
            le_trans (one_sub_sq_div_two_le_cos_w273 hθ_nn) (le_abs_self _)
          by_cases hr_eq1 : r = 1
          · rw [ite_eq_left hr_eq1]
            rw [hr_eq1, pow_one] at hθ_ub
            have hsq : θ ^ 2 ≤ 1 := by nlinarith
            linarith
          · rw [ite_eq_right hr_eq1]
            have hr2 : 2 ≤ r := by omega
            have h4r_ge : (16 : ℝ) ≤ (4 : ℝ) ^ r := by
              calc (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) := by norm_num
                _ ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr2
            have hθ_sq : θ ^ 2 / 2 ≤ 2 / (4 : ℝ) ^ r := by
              have h1 : θ ^ 2 ≤ (2 / (2 : ℝ) ^ r) ^ 2 := pow_le_pow_left₀ hθ_nn hθ_ub 2
              have h2 : (2 / (2 : ℝ) ^ r) ^ 2 = 4 / (4 : ℝ) ^ r := by
                rw [div_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
              rw [h2] at h1
              have hdiv : θ ^ 2 / 2 ≤ (4 / (4 : ℝ) ^ r) / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
              linarith [show (4 / (4 : ℝ) ^ r) / 2 = 2 / (4 : ℝ) ^ r by ring]
            have hu_le : 2 / (4 : ℝ) ^ r ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            have hexp := exp_neg_two_mul_le_one_sub_w273 (by positivity) hu_le
            have hrew : -2 * (2 / (4 : ℝ) ^ r) = -4 / (4 : ℝ) ^ r := by ring
            rw [hrew] at hexp; linarith
        · rw [dite_eq_right hne]
          have hAy1 : A_y = 1 := by
            have hemp : S.filter (fun j => 4 * j < y) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
            dsimp only [A_y]; rw [hemp, Finset.sum_empty, add_zero]
          have hθ_ub : θ ≤ 4 / (2 : ℝ) ^ y := by
            dsimp only [θ]; rw [hAy1, Nat.cast_one, mul_one]
            exact div_le_div_of_nonneg_right Real.pi_lt_four.le (by positivity)
          have hcos_ge : 1 - θ ^ 2 / 2 ≤ |Real.cos θ| :=
            le_trans (one_sub_sq_div_two_le_cos_w273 hθ_nn) (le_abs_self _)
          by_cases hy_eq2 : y = 2
          · rw [ite_eq_left hy_eq2]
            have hθ_eq : θ = Real.pi / 4 := by dsimp [θ]; rw [hAy1, hy_eq2]; norm_num
            rw [hθ_eq, Real.cos_pi_div_four, abs_of_pos (by positivity)]
            have hsq : ((1 / 2 : ℝ)) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
              rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg 2]
          · rw [ite_eq_right hy_eq2]
            have hy3 : 3 ≤ y := by omega
            have h4y_ge : (64 : ℝ) ≤ (4 : ℝ) ^ y := by
              calc (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) := by norm_num
                _ ≤ (4 : ℝ) ^ y := pow_le_pow_right₀ (by norm_num) hy3
            have hθ_sq : θ ^ 2 / 2 ≤ 8 / (4 : ℝ) ^ y := by
              have h1 : θ ^ 2 ≤ (4 / (2 : ℝ) ^ y) ^ 2 := pow_le_pow_left₀ hθ_nn hθ_ub 2
              have h2 : (4 / (2 : ℝ) ^ y) ^ 2 = 16 / (4 : ℝ) ^ y := by
                rw [div_pow, ← pow_mul, mul_comm y 2, pow_mul]; norm_num
              rw [h2] at h1
              have hdiv : θ ^ 2 / 2 ≤ (16 / (4 : ℝ) ^ y) / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
              linarith [show (16 / (4 : ℝ) ^ y) / 2 = 8 / (4 : ℝ) ^ y by ring]
            have hu_le : 8 / (4 : ℝ) ^ y ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            have hexp := exp_neg_two_mul_le_one_sub_w273 (by positivity) hu_le
            have hrew : -2 * (8 / (4 : ℝ) ^ y) = -16 / (4 : ℝ) ^ y := by ring
            rw [hrew] at hexp; linarith
      -- Group `Y_good` into pre-first-defect `Y0` (product ≥ 1/4) and per-defect `Y_j` for `j ∈ S` (product ≥ 1/3)!
      let key : ℕ → ℕ := fun y =>
        if hne : (S.filter (fun j => 4 * j < y)).Nonempty then
          (S.filter (fun j => 4 * j < y)).max' hne
        else 0
      have hkey_maps : ∀ y ∈ Y_good, key y ∈ insert 0 S := by
        intro y _; dsimp only [key]
        split_ifs with hne
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
        · exact Finset.mem_insert_self 0 S
      have h0notS : (0 : ℕ) ∉ S := fun h0 => by have := (Finset.mem_Icc.mp (hS_sub h0)).1; omega
      have hprod_lb : ∏ y ∈ Y_good,
            (if hne : (S.filter (fun j => 4 * j < y)).Nonempty then
              let r := y - 4 * (S.filter (fun j => 4 * j < y)).max' hne
              if r = 1 then (1 / 2 : ℝ) else Real.exp (-4 / (4 : ℝ) ^ r)
            else
              if y = 2 then (1 / 2 : ℝ) else Real.exp (-16 / (4 : ℝ) ^ y)) ≤
          ∏ y ∈ Y_good, |Real.cos (Real.pi * (zNat S : ℝ) / (2 ^ y : ℝ))| :=
        prod_le_prod_real_w273 Y_good _ _ (fun y _ => by split_ifs <;> positivity) hcos_y
      rw [← Finset.prod_fiberwise_of_maps_to hkey_maps, Finset.prod_insert h0notS] at hprod_lb
      -- Bound fiber `0` (product ≥ 1/4) and each fiber `j ∈ S` (product ≥ 1/3)!
      have hfib0 : (1 / 4 : ℝ) ≤ ∏ y ∈ Y_good.filter (fun y => key y = 0),
          (if hne : (S.filter (fun j => 4 * j < y)).Nonempty then
            let r := y - 4 * (S.filter (fun j => 4 * j < y)).max' hne
            if r = 1 then (1 / 2 : ℝ) else Real.exp (-4 / (4 : ℝ) ^ r)
          else
            if y = 2 then (1 / 2 : ℝ) else Real.exp (-16 / (4 : ℝ) ^ y)) := by
        set T0 := Y_good.filter (fun y => key y = 0)
        have hval0 : ∀ y ∈ T0,
            (if hne : (S.filter (fun j => 4 * j < y)).Nonempty then
              let r := y - 4 * (S.filter (fun j => 4 * j < y)).max' hne
              if r = 1 then (1 / 2 : ℝ) else Real.exp (-4 / (4 : ℝ) ^ r)
            else
              if y = 2 then (1 / 2 : ℝ) else Real.exp (-16 / (4 : ℝ) ^ y)) =
            (if y = 2 then (1 / 2 : ℝ) else Real.exp (-16 / (4 : ℝ) ^ y)) := by
          intro y hy
          have hk0 : key y = 0 := (Finset.mem_filter.mp hy).2
          have hnot : ¬ (S.filter (fun j => 4 * j < y)).Nonempty := by
            intro hne
            have hm := Finset.max'_mem (S.filter (fun j => 4 * j < y)) hne
            have h1 := (Finset.mem_Icc.mp (hS_sub (Finset.mem_filter.mp hm).1)).1
            dsimp only [key] at hk0; rw [dite_eq_left hne] at hk0; omega
          exact dite_eq_right hnot
        rw [Finset.prod_congr rfl hval0]
        have hgeom_sum : ∑ y ∈ T0.erase 2, (16 : ℝ) / (4 : ℝ) ^ y ≤ 1 / 3 := by
          have hsub3 : T0.erase 2 ⊆ Finset.Icc 3 E := fun y hy => by
            have hyne := (Finset.mem_erase.mp hy).1
            have hyI := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).1).1
            have ⟨hy2, hyE⟩ := Finset.mem_Icc.mp hyI
            exact Finset.mem_Icc.mpr ⟨by omega, hyE⟩
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ => by positivity).trans ?_
          have hshift : ∑ y ∈ Finset.Icc 3 E, (16 : ℝ) / (4 : ℝ) ^ y =
              (1 / 4 : ℝ) * ∑ t ∈ Finset.range (E - 2), (1 / 4 : ℝ) ^ t := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun y _ => y - 3) ?_ ?_ ?_ ?_
            · intro y hy; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hy; omega
            · intro y₁ h1 y₂ h2 heq; have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
            · intro t ht; refine ⟨t + 3, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩
            · intro y hy
              have hy3 := (Finset.mem_Icc.mp hy).1
              have h4 : (4 : ℝ) ^ y = 64 * (4 : ℝ) ^ (y - 3) := by
                rw [show y = (y - 3) + 3 by omega, pow_add]; norm_num; ring
              rw [h4, one_div_pow]; field_simp [(by positivity : (4 : ℝ) ^ (y - 3) ≠ 0)]; ring
          rw [hshift, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
          have hrew : (1 / 4 : ℝ) * (((1 / 4 : ℝ) ^ (E - 2) - 1) / (1 / 4 - 1)) =
              (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (E - 2)) := by ring
          have hnn : 0 ≤ (1 / 4 : ℝ) ^ (E - 2) := by positivity
          rw [hrew]; linarith
        have hprod_ge : (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ)) ≤
            ∏ y ∈ T0, (if y = 2 then (1 / 2 : ℝ) else Real.exp (-16 / (4 : ℝ) ^ y)) := by
          have herase : ∏ y ∈ T0.erase 2, (if y = 2 then (1 / 2 : ℝ) else Real.exp (-16 / (4 : ℝ) ^ y)) =
              Real.exp (-∑ y ∈ T0.erase 2, (16 : ℝ) / (4 : ℝ) ^ y) := by
            have hcongr : ∏ y ∈ T0.erase 2, (if y = 2 then (1 / 2 : ℝ) else Real.exp (-16 / (4 : ℝ) ^ y)) =
                ∏ y ∈ T0.erase 2, Real.exp (-(16 / (4 : ℝ) ^ y)) :=
              Finset.prod_congr rfl fun y hy => by
                rw [ite_eq_right (Finset.mem_erase.mp hy).1]; congr 1; ring
            rw [hcongr, ← Real.exp_sum, Finset.sum_neg_distrib]
          by_cases h2 : 2 ∈ T0
          · rw [← Finset.mul_prod_erase _ _ h2, ite_eq_left rfl, herase]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
          · have heq : T0.erase 2 = T0 := Finset.erase_eq_of_notMem h2
            rw [← heq, herase]
            have h1 : Real.exp (-(1 / 3 : ℝ)) ≤ Real.exp (-∑ y ∈ T0.erase 2, (16 : ℝ) / (4 : ℝ) ^ y) :=
              Real.exp_le_exp.mpr (by linarith)
            linarith [Real.exp_pos (-(1 / 3 : ℝ))]
        have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 3 : ℝ)); linarith
        linarith
      have hfibj : ∀ j ∈ S, (1 / 3 : ℝ) ≤ ∏ y ∈ Y_good.filter (fun y => key y = j),
          (if hne : (S.filter (fun j => 4 * j < y)).Nonempty then
            let r := y - 4 * (S.filter (fun j => 4 * j < y)).max' hne
            if r = 1 then (1 / 2 : ℝ) else Real.exp (-4 / (4 : ℝ) ^ r)
          else
            if y = 2 then (1 / 2 : ℝ) else Real.exp (-16 / (4 : ℝ) ^ y)) := by
        intro j hj
        set Tj := Y_good.filter (fun y => key y = j)
        have hj1 := (Finset.mem_Icc.mp (hS_sub hj)).1
        have hvalj : ∀ y ∈ Tj,
            (if hne : (S.filter (fun j => 4 * j < y)).Nonempty then
              let r := y - 4 * (S.filter (fun j => 4 * j < y)).max' hne
              if r = 1 then (1 / 2 : ℝ) else Real.exp (-4 / (4 : ℝ) ^ r)
            else
              if y = 2 then (1 / 2 : ℝ) else Real.exp (-16 / (4 : ℝ) ^ y)) =
            (if y = 4 * j + 1 then (1 / 2 : ℝ) else Real.exp (-4 / (4 : ℝ) ^ (y - 4 * j))) := by
          intro y hy
          have hkj : key y = j := (Finset.mem_filter.mp hy).2
          have hne : (S.filter (fun i => 4 * i < y)).Nonempty := by
            by_contra hnot; dsimp only [key] at hkj; rw [dite_eq_right hnot] at hkj; omega
          rw [dite_eq_left hne]
          have hmax : (S.filter (fun i => 4 * i < y)).max' hne = j := by
            dsimp only [key] at hkj; rwa [dite_eq_left hne] at hkj
          have h4j_lt : 4 * j < y := by
            have := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2; rwa [hmax] at this
          rw [hmax]
          have hiff : y - 4 * j = 1 ↔ y = 4 * j + 1 := by omega
          by_cases h1 : y = 4 * j + 1
          · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1]
          · rw [ite_eq_right (mt hiff.mp h1), ite_eq_right h1]
        rw [Finset.prod_congr rfl hvalj]
        have hgeom_sum : ∑ y ∈ Tj.erase (4 * j + 1), (4 : ℝ) / (4 : ℝ) ^ (y - 4 * j) ≤ 1 / 3 := by
          have hshift : ∑ y ∈ Tj.erase (4 * j + 1), (4 : ℝ) / (4 : ℝ) ^ (y - 4 * j) =
              ∑ r ∈ (Tj.erase (4 * j + 1)).image (fun y => y - 4 * j), (4 : ℝ) / (4 : ℝ) ^ r := by
            rw [Finset.sum_image]; intro y₁ h1 y₂ h2 heq
            have hgt1 : 4 * j < y₁ := by
              have hkj := (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2
              by_contra hle; dsimp only [key] at hkj
              split_ifs at hkj with hne
              · have := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2; omega
              · omega
            have hgt2 : 4 * j < y₂ := by
              have hkj := (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).2
              by_contra hle; dsimp only [key] at hkj
              split_ifs at hkj with hne
              · have := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2; omega
              · omega
            dsimp only at heq; omega
          rw [hshift]
          have hsub : (Tj.erase (4 * j + 1)).image (fun y => y - 4 * j) ⊆ Finset.Icc 2 E := by
            intro r hr; rcases Finset.mem_image.mp hr with ⟨y, hy, rfl⟩
            have hyne := (Finset.mem_erase.mp hy).1
            have hyTj := (Finset.mem_erase.mp hy).2
            have hkj := (Finset.mem_filter.mp hyTj).2
            have hyE := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hyTj).1).1).2
            have hgt : 4 * j < y := by
              by_contra hle; dsimp only [key] at hkj
              split_ifs at hkj with hne
              · have := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2; omega
              · omega
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
          have hsh2 : ∑ r ∈ Finset.Icc 2 E, (4 : ℝ) / (4 : ℝ) ^ r =
              (1 / 4 : ℝ) * ∑ t ∈ Finset.range (E - 1), (1 / 4 : ℝ) ^ t := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun r _ => r - 2) ?_ ?_ ?_ ?_
            · intro r hr; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hr; omega
            · intro r₁ h1 r₂ h2 heq; have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
            · intro t ht; refine ⟨t + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩
            · intro r hr
              have hr2 := (Finset.mem_Icc.mp hr).1
              have h4 : (4 : ℝ) ^ r = 16 * (4 : ℝ) ^ (r - 2) := by
                rw [show r = (r - 2) + 2 by omega, pow_add]; norm_num; ring
              rw [h4, one_div_pow]; field_simp [(by positivity : (4 : ℝ) ^ (r - 2) ≠ 0)]; ring
          rw [hsh2, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
          have hrew : (1 / 4 : ℝ) * (((1 / 4 : ℝ) ^ (E - 1) - 1) / (1 / 4 - 1)) =
              (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (E - 1)) := by ring
          have hnn : 0 ≤ (1 / 4 : ℝ) ^ (E - 1) := by positivity
          rw [hrew]; linarith
        have hprod_ge : (1 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ)) ≤
            ∏ y ∈ Tj, (if y = 4 * j + 1 then (1 / 2 : ℝ) else Real.exp (-4 / (4 : ℝ) ^ (y - 4 * j))) := by
          have herase : ∏ y ∈ Tj.erase (4 * j + 1),
                (if y = 4 * j + 1 then (1 / 2 : ℝ) else Real.exp (-4 / (4 : ℝ) ^ (y - 4 * j))) =
              Real.exp (-∑ y ∈ Tj.erase (4 * j + 1), (4 : ℝ) / (4 : ℝ) ^ (y - 4 * j)) := by
            have hcongr : ∏ y ∈ Tj.erase (4 * j + 1),
                  (if y = 4 * j + 1 then (1 / 2 : ℝ) else Real.exp (-4 / (4 : ℝ) ^ (y - 4 * j))) =
                ∏ y ∈ Tj.erase (4 * j + 1), Real.exp (-(4 / (4 : ℝ) ^ (y - 4 * j))) :=
              Finset.prod_congr rfl fun y hy => by
                rw [ite_eq_right (Finset.mem_erase.mp hy).1]; congr 1; ring
            rw [hcongr, ← Real.exp_sum, Finset.sum_neg_distrib]
          by_cases h1 : 4 * j + 1 ∈ Tj
          · rw [← Finset.mul_prod_erase _ _ h1, ite_eq_left rfl, herase]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
          · have heq : Tj.erase (4 * j + 1) = Tj := Finset.erase_eq_of_notMem h1
            rw [← heq, herase]
            have h2 : Real.exp (-(1 / 3 : ℝ)) ≤ Real.exp (-∑ y ∈ Tj.erase (4 * j + 1), (4 : ℝ) / (4 : ℝ) ^ (y - 4 * j)) :=
              Real.exp_le_exp.mpr (by linarith)
            linarith [Real.exp_pos (-(1 / 3 : ℝ))]
        have hexp_23 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 3 : ℝ)); linarith
        linarith
      have hprodS : (1 / 3 : ℝ) ^ S.card ≤ ∏ j ∈ S, ∏ y ∈ Y_good.filter (fun y => key y = j),
          (if hne : (S.filter (fun j => 4 * j < y)).Nonempty then
            let r := y - 4 * (S.filter (fun j => 4 * j < y)).max' hne
            if r = 1 then (1 / 2 : ℝ) else Real.exp (-4 / (4 : ℝ) ^ r)
          else
            if y = 2 then (1 / 2 : ℝ) else Real.exp (-16 / (4 : ℝ) ^ y)) := by
        calc (1 / 3 : ℝ) ^ S.card = ∏ _j ∈ S, (1 / 3 : ℝ) := by rw [Finset.prod_const]
          _ ≤ _ := prod_le_prod_real_w273 S _ _ (fun _ _ => by norm_num) hfibj
      exact le_trans (mul_le_mul hfib0 hprodS (by positivity) (by positivity)) hprod_lb
    -- Step C: Combine Steps A & B inside `YConstMult E x₀ (zMod S)`!
    unfold YConstMult
    rw [hz_val]
    have hsum_sub :
        (∑ b ∈ Finset.univ.filter (fun b : Fin E → Bool => ∀ i ∈ F_S, b i = false),
          doobWeight x₀ b * ((1 / 4 : ℝ) * (1 / 3 : ℝ) ^ S.card)) ≤
        ∑ b : Fin E → Bool, doobWeight x₀ b *
          ∏ y ∈ Finset.Icc 2 E,
            if h : y - 1 < E then
              if b ⟨y - 1, h⟩ = true then
                |Real.cos (Real.pi * (zNat S : ℝ) / (2 ^ y : ℝ))|
              else 1
            else 1 := by
      refine (Finset.sum_le_sum fun b hb => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b _ _ =>
          mul_nonneg (doobWeight_nonneg_w273 x₀ b) (Finset.prod_nonneg fun y _ => by split_ifs <;> positivity))
      have hb_false := (Finset.mem_filter.mp hb).2
      refine mul_le_mul_of_nonneg_left (le_trans hheal_prod ?_) (doobWeight_nonneg_w273 x₀ b)
      -- On `b`, every `y = 4 * j` (`j ∈ S`) has `b ⟨y - 1, _⟩ = false`, so contributes `1`,
      -- and every `y ∈ Y_good` contributes either `|cos|` or `1 ≥ |cos|`!
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 2 E) (fun y => ∀ j ∈ S, y ≠ 4 * j)]
      have hbad_eq1 : ∏ y ∈ (Finset.Icc 2 E).filter (fun y => ¬ ∀ j ∈ S, y ≠ 4 * j),
          (if h : y - 1 < E then
            if b ⟨y - 1, h⟩ = true then
              |Real.cos (Real.pi * (zNat S : ℝ) / (2 ^ y : ℝ))|
            else 1
          else 1) = 1 := by
        refine Finset.prod_eq_one fun y hy => ?_
        have ⟨hyI, hnot⟩ := Finset.mem_filter.mp hy
        push Not at hnot
        rcases hnot with ⟨j, hjS, rfl⟩
        have ⟨hj1, hjL⟩ := Finset.mem_Icc.mp (hS_sub hjS)
        have hltE : 4 * j - 1 < E := by omega
        have hbf : b ⟨4 * j - 1, hltE⟩ = false :=
          hb_false ⟨4 * j - 1, hltE⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hjS, rfl⟩)
        rw [dite_eq_left hltE, ite_eq_right (by rw [hbf]; decide)]
      rw [hbad_eq1, mul_one]
      refine prod_le_prod_real_w273 Y_good _ _ (fun _ _ => abs_nonneg _) fun y _ => ?_
      split_ifs
      · exact le_rfl
      · exact Real.abs_cos_le_one _
      · exact Real.abs_cos_le_one _
    rw [← Finset.sum_mul] at hsum_sub
    have hdoob_lb := doobWeight_forced_false_lower_w273 E x₀ F_S hx₀
    rw [hFS_card] at hdoob_lb
    have h1 : (1 / doobG E false false x₀) *
          ((q_c ^ S.card * doobG E false false x₀) * ((1 / 4 : ℝ) * (1 / 3 : ℝ) ^ S.card)) ≤
        (1 / doobG E false false x₀) *
          ∑ b : Fin E → Bool, doobWeight x₀ b *
            ∏ y ∈ Finset.Icc 2 E,
              if h : y - 1 < E then
                if b ⟨y - 1, h⟩ = true then
                  |Real.cos (Real.pi * (zNat S : ℝ) / (2 ^ y : ℝ))|
                else 1
              else 1 :=
      mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hdoob_lb (by positivity)) hsum_sub) (by positivity)
    have hsimp : (1 / doobG E false false x₀) *
          ((q_c ^ S.card * doobG E false false x₀) * ((1 / 4 : ℝ) * (1 / 3 : ℝ) ^ S.card)) =
        (1 / 4 : ℝ) * (q_c / 3 : ℝ) ^ S.card := by
      rw [div_pow, div_pow, one_pow]; field_simp [hdoob_pos.ne']
    rwa [hsimp] at h1
  -- Sum over `S ∈ (Finset.Icc 1 L).powerset` and evaluate by the Binomial Theorem!
  have hY_nn : ∀ z : ZMod (2 ^ E), 0 ≤ YConstMult E x₀ z := fun z =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ =>
      mul_nonneg (doobWeight_nonneg_w273 x₀ b) (Finset.prod_nonneg fun y _ => by split_ifs <;> positivity))
  have himg_sub : (Finset.Icc 1 L).powerset.image zMod ⊆
      (Finset.univ : Finset (ZMod (2 ^ E))).filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1) := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨S, hS, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [zMod]; rw [ZMod.val_natCast_of_lt (hzNat_lt S hS)]; exact hzNat_odd S hS
  have hsum_ge : ∑ S ∈ (Finset.Icc 1 L).powerset, ((1 / 4 : ℝ) * (q_c / 3 : ℝ) ^ S.card) ^ p ≤
      ∑ z ∈ (Finset.univ : Finset (ZMod (2 ^ E))).filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1),
        (YConstMult E x₀ z) ^ p := by
    calc _ ≤ ∑ S ∈ (Finset.Icc 1 L).powerset, (YConstMult E x₀ (zMod S)) ^ p :=
          Finset.sum_le_sum fun S hS => Real.rpow_le_rpow (by positivity) (hY_lb S hS) hp.le
      _ = ∑ z ∈ (Finset.Icc 1 L).powerset.image zMod, (YConstMult E x₀ z) ^ p :=
          (Finset.sum_image (f := fun z => (YConstMult E x₀ z) ^ p) hzMod_inj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun z _ _ => Real.rpow_nonneg (hY_nn z) p
  -- Evaluate `∑_{S ⊆ Icc 1 L} ((1/4) * (q_c / 3)^S.card)^p = (1/4)^p * (1 + (q_c / 3)^p)^L`!
  have hbinom : ∑ S ∈ (Finset.Icc 1 L).powerset, ((1 / 4 : ℝ) * (q_c / 3 : ℝ) ^ S.card) ^ p =
      (1 / 4 : ℝ) ^ p * (1 + (q_c / 3 : ℝ) ^ p) ^ L := by
    have hrew : ∀ S ∈ (Finset.Icc 1 L).powerset,
        ((1 / 4 : ℝ) * (q_c / 3 : ℝ) ^ S.card) ^ p =
          (1 / 4 : ℝ) ^ p * ((q_c / 3 : ℝ) ^ p) ^ S.card := fun S _ => by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_comm (S.card : ℝ) p, Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    congr 1
    have hgen : ∀ (U : Finset ℕ) (t : ℝ), ∑ S ∈ U.powerset, t ^ S.card = (1 + t) ^ U.card := by
      intro U t; induction U using Finset.induction_on with
      | empty => simp
      | @insert a U ha ih =>
        rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem ha, pow_succ',
          Finset.sum_image]
        · have h1 : ∀ S ∈ U.powerset, t ^ (insert a S).card = t * t ^ S.card := fun S hS => by
            have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
            rw [Finset.card_insert_of_notMem haS, pow_succ']
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ih]; ring
        · intro S₁ h1 S₂ h2 heq
          have ha1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp h1 h)
          have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp h2 h)
          have := congrArg (fun T => Finset.erase T a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
        · rw [Finset.disjoint_left]; intro S hS hImg
          rcases Finset.mem_image.mp hImg with ⟨T, _, rfl⟩
          exact ha (Finset.mem_powerset.mp hS (Finset.mem_insert_self a T))
    rw [hgen, Nat.card_Icc]; simp
  have hpow2 : (2 : ℝ) ^ E * (1 / (2 ^ (E - 1) : ℝ)) = 2 := by
    have hE1 : (2 : ℝ) ^ E = 2 * (2 : ℝ) ^ (E - 1) := by
      conv_lhs => rw [show E = (E - 1) + 1 by omega, pow_succ']
    rw [hE1]; field_simp [(by positivity : (2 : ℝ) ^ (E - 1) ≠ 0)]
  rw [← mul_assoc, hpow2, mul_assoc, ← hbinom]
  exact mul_le_mul_of_nonneg_left hsum_ge (by norm_num)

/-! ### Theorem 5: Exact 4-Line Rational-Jump Pinning Lemma (Wave 272B Theorem 2.1(3)) -/

/-- **Pillar 2, Theorem 5 (`theorem_rational_jump_pinning_lemma`).**
Exact 4-Line Rational-Jump Pinning Lemma (Wave 272B Theorem 2.1(3)):
Whenever a binary walk with `1`-counts `k₁ ≤ k₂ ≤ k₁ + (y₂ - y₁)` (`y₁ ≤ y₂`) witnesses two
DISTINCT reduced `3`-adic rationals `q₁ = m₁ / 3^{b₁} ≠ q₂ = m₂ / 3^{b₂}` (`3 ∤ m₁, 3 ∤ m₂`)
with integer residues `r₁ = 3^{k₁} q₁`, `r₂ = 3^{k₂} q₂` satisfying `|r₁| < δ · 2^{y₁}`,
`|r₂| < δ · 2^{y₂}` (`0 < δ ≤ 1 / 64`) and `q₁ ≡ q₂ (mod 2^{y₁})` in `ℤ_2`
(i.e. `2^{y₁} ∣ 3^{b_*} (q₂ - q₁)` where `b_* = max b₁ b₂`), the upper count `k₂` is pinned to:
`max b₁ b₂ ≤ k₂ ∧ k₂ < max b₁ b₂ + (y₂ - y₁) + 1`! -/
theorem theorem_rational_jump_pinning_lemma
    (m₁ m₂ r₁ r₂ : ℤ) (b₁ b₂ k₁ k₂ y₁ y₂ : ℕ) (δ : ℝ)
    (hm₁ : ¬ (3 : ℤ) ∣ m₁) (hm₂ : ¬ (3 : ℤ) ∣ m₂)
    (hne : m₁ * (3 : ℤ) ^ b₂ ≠ m₂ * (3 : ℤ) ^ b₁)
    (hy : y₁ ≤ y₂) (hk₁₂ : k₁ ≤ k₂) (hk_step : k₂ ≤ k₁ + (y₂ - y₁))
    (hr₁ : r₁ * (3 : ℤ) ^ b₁ = m₁ * (3 : ℤ) ^ k₁)
    (hr₂ : r₂ * (3 : ℤ) ^ b₂ = m₂ * (3 : ℤ) ^ k₂)
    (hcong : (2 : ℤ) ^ y₁ ∣ (m₂ * (3 : ℤ) ^ (max b₁ b₂ - b₂) - m₁ * (3 : ℤ) ^ (max b₁ b₂ - b₁)))
    (hδ0 : 0 < δ) (hδ64 : δ ≤ 1 / 64)
    (hbd₁ : |(r₁ : ℝ)| < δ * (2 : ℝ) ^ y₁)
    (hbd₂ : |(r₂ : ℝ)| < δ * (2 : ℝ) ^ y₂) :
    max b₁ b₂ ≤ k₂ ∧ k₂ < max b₁ b₂ + (y₂ - y₁) + 1 := by
  -- Step 1: `b₁ ≤ k₁` and `b₂ ≤ k₂`, hence `b_* := max b₁ b₂ ≤ k₂`.
  have hble : ∀ (m r : ℤ) (b k : ℕ), ¬ (3 : ℤ) ∣ m → r * (3 : ℤ) ^ b = m * (3 : ℤ) ^ k → b ≤ k := by
    intro m r b k hm heq
    by_contra hlt; push Not at hlt
    have hpow : (3 : ℤ) ^ b = (3 : ℤ) ^ k * (3 : ℤ) ^ (b - k) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
    rw [hpow] at heq
    have hm_eq : m = r * (3 : ℤ) ^ (b - k) :=
      mul_right_cancel₀ (by positivity : (3 : ℤ) ^ k ≠ 0) (by linarith)
    have h3dvd : (3 : ℤ) ∣ (3 : ℤ) ^ (b - k) := dvd_pow_self (3 : ℤ) (by omega)
    exact hm (hm_eq ▸ dvd_mul_of_dvd_right h3dvd r)
  have hb₁_le : b₁ ≤ k₁ := hble m₁ r₁ b₁ k₁ hm₁ hr₁
  have hb₂_le : b₂ ≤ k₂ := hble m₂ r₂ b₂ k₂ hm₂ hr₂
  set b_star : ℕ := max b₁ b₂
  have hbstar_le : b_star ≤ k₂ := max_le (le_trans hb₁_le hk₁₂) hb₂_le
  -- Step 2: Nonzero integer difference `Δ := m₂ * 3^{b_* - b₂} - m₁ * 3^{b_* - b₁}` satisfies `2^{y₁} ≤ |Δ|`.
  set Δ : ℤ := m₂ * (3 : ℤ) ^ (b_star - b₂) - m₁ * (3 : ℤ) ^ (b_star - b₁)
  have hΔ_ne0 : Δ ≠ 0 := by
    intro h0
    have h1 : m₂ * (3 : ℤ) ^ (b_star - b₂) = m₁ * (3 : ℤ) ^ (b_star - b₁) := sub_eq_zero.mp h0
    have hmul := congrArg (· * (3 : ℤ) ^ (b₁ + b₂)) h1
    have hp1 : (3 : ℤ) ^ (b_star - b₂) * (3 : ℤ) ^ (b₁ + b₂) = (3 : ℤ) ^ b₁ * (3 : ℤ) ^ b_star := by
      rw [← pow_add, ← pow_add]; congr 1; dsimp [b_star]; omega
    have hp2 : (3 : ℤ) ^ (b_star - b₁) * (3 : ℤ) ^ (b₁ + b₂) = (3 : ℤ) ^ b₂ * (3 : ℤ) ^ b_star := by
      rw [← pow_add, ← pow_add]; congr 1; dsimp [b_star]; omega
    have h2 : (m₂ * (3 : ℤ) ^ b₁) * (3 : ℤ) ^ b_star = (m₁ * (3 : ℤ) ^ b₂) * (3 : ℤ) ^ b_star := by
      calc (m₂ * (3 : ℤ) ^ b₁) * (3 : ℤ) ^ b_star
          = m₂ * ((3 : ℤ) ^ b₁ * (3 : ℤ) ^ b_star) := by ring
        _ = m₂ * ((3 : ℤ) ^ (b_star - b₂) * (3 : ℤ) ^ (b₁ + b₂)) := by rw [← hp1]
        _ = (m₂ * (3 : ℤ) ^ (b_star - b₂)) * (3 : ℤ) ^ (b₁ + b₂) := by ring
        _ = (m₁ * (3 : ℤ) ^ (b_star - b₁)) * (3 : ℤ) ^ (b₁ + b₂) := hmul
        _ = m₁ * ((3 : ℤ) ^ (b_star - b₁) * (3 : ℤ) ^ (b₁ + b₂)) := by ring
        _ = m₁ * ((3 : ℤ) ^ b₂ * (3 : ℤ) ^ b_star) := by rw [hp2]
        _ = (m₁ * (3 : ℤ) ^ b₂) * (3 : ℤ) ^ b_star := by ring
    exact hne (mul_right_cancel₀ (by positivity : (3 : ℤ) ^ b_star ≠ 0) h2).symm
  have h2y1_le : (2 : ℝ) ^ y₁ ≤ |(Δ : ℝ)| := by
    have hdvd_nat : 2 ^ y₁ ∣ Δ.natAbs := Int.natCast_dvd.mp (by simpa using hcong)
    have hle_nat : 2 ^ y₁ ≤ Δ.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ_ne0) hdvd_nat
    have hcast : ((Δ.natAbs : ℕ) : ℝ) = |(Δ : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← hcast]; exact_mod_cast hle_nat
  -- Step 3: Exact identity `3^{k₂ - b_*} * Δ = r₂ - 3^{k₂ - k₁} * r₁`.
  have hid : (3 : ℤ) ^ (k₂ - b_star) * Δ = r₂ - (3 : ℤ) ^ (k₂ - k₁) * r₁ := by
    have hr1_val : r₁ = m₁ * (3 : ℤ) ^ (k₁ - b₁) := by
      apply mul_right_cancel₀ (by positivity : (3 : ℤ) ^ b₁ ≠ 0)
      rw [hr₁, mul_assoc, ← pow_add, Nat.sub_add_cancel hb₁_le]
    have hr2_val : r₂ = m₂ * (3 : ℤ) ^ (k₂ - b₂) := by
      apply mul_right_cancel₀ (by positivity : (3 : ℤ) ^ b₂ ≠ 0)
      rw [hr₂, mul_assoc, ← pow_add, Nat.sub_add_cancel hb₂_le]
    dsimp only [Δ]; rw [hr1_val, hr2_val, mul_sub]
    have hp1 : (3 : ℤ) ^ (k₂ - b_star) * (3 : ℤ) ^ (b_star - b₂) = (3 : ℤ) ^ (k₂ - b₂) := by
      rw [← pow_add]; congr 1; dsimp [b_star]; omega
    have hp2 : (3 : ℤ) ^ (k₂ - b_star) * (3 : ℤ) ^ (b_star - b₁) = (3 : ℤ) ^ (k₂ - k₁) * (3 : ℤ) ^ (k₁ - b₁) := by
      rw [← pow_add, ← pow_add]; congr 1; dsimp [b_star]; omega
    calc (3 : ℤ) ^ (k₂ - b_star) * (m₂ * (3 : ℤ) ^ (b_star - b₂)) -
          (3 : ℤ) ^ (k₂ - b_star) * (m₁ * (3 : ℤ) ^ (b_star - b₁))
        = m₂ * ((3 : ℤ) ^ (k₂ - b_star) * (3 : ℤ) ^ (b_star - b₂)) -
          m₁ * ((3 : ℤ) ^ (k₂ - b_star) * (3 : ℤ) ^ (b_star - b₁)) := by ring
      _ = m₂ * (3 : ℤ) ^ (k₂ - b₂) - m₁ * ((3 : ℤ) ^ (k₂ - k₁) * (3 : ℤ) ^ (k₁ - b₁)) := by rw [hp1, hp2]
      _ = _ := by ring
  -- Step 4: Triangle inequality and cancel `2^{y₁} > 0`!
  have h3pow_lt : (3 : ℝ) ^ (k₂ - b_star) < (3 : ℝ) ^ (y₂ - y₁ + 1) := by
    have hidR : (3 : ℝ) ^ (k₂ - b_star) * (Δ : ℝ) = (r₂ : ℝ) - (3 : ℝ) ^ (k₂ - k₁) * (r₁ : ℝ) := by
      exact_mod_cast hid
    have h1 : (3 : ℝ) ^ (k₂ - b_star) * (2 : ℝ) ^ y₁ ≤ (3 : ℝ) ^ (k₂ - b_star) * |(Δ : ℝ)| :=
      mul_le_mul_of_nonneg_left h2y1_le (by positivity)
    have h2 : (3 : ℝ) ^ (k₂ - b_star) * |(Δ : ℝ)| = |(r₂ : ℝ) - (3 : ℝ) ^ (k₂ - k₁) * (r₁ : ℝ)| := by
      rw [← abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (k₂ - b_star)), ← abs_mul, hidR]
    have h3 : |(r₂ : ℝ) - (3 : ℝ) ^ (k₂ - k₁) * (r₁ : ℝ)| ≤ |(r₂ : ℝ)| + (3 : ℝ) ^ (k₂ - k₁) * |(r₁ : ℝ)| := by
      calc |(r₂ : ℝ) - (3 : ℝ) ^ (k₂ - k₁) * (r₁ : ℝ)|
          = |(r₂ : ℝ) + -((3 : ℝ) ^ (k₂ - k₁) * (r₁ : ℝ))| := by ring_nf
        _ ≤ |(r₂ : ℝ)| + |-((3 : ℝ) ^ (k₂ - k₁) * (r₁ : ℝ))| := abs_add_le _ _
        _ = |(r₂ : ℝ)| + (3 : ℝ) ^ (k₂ - k₁) * |(r₁ : ℝ)| := by
            rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (k₂ - k₁))]
    have h4 : |(r₂ : ℝ)| + (3 : ℝ) ^ (k₂ - k₁) * |(r₁ : ℝ)| <
        δ * ((2 : ℝ) ^ (y₂ - y₁) + (3 : ℝ) ^ (y₂ - y₁)) * (2 : ℝ) ^ y₁ := by
      have h2y2 : (2 : ℝ) ^ y₂ = (2 : ℝ) ^ (y₂ - y₁) * (2 : ℝ) ^ y₁ := by
        rw [← pow_add, Nat.sub_add_cancel hy]
      have h3k : (3 : ℝ) ^ (k₂ - k₁) ≤ (3 : ℝ) ^ (y₂ - y₁) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hterm1 : |(r₂ : ℝ)| < δ * (2 : ℝ) ^ (y₂ - y₁) * (2 : ℝ) ^ y₁ := by rw [h2y2] at hbd₂; linarith
      have hterm2 : (3 : ℝ) ^ (k₂ - k₁) * |(r₁ : ℝ)| < (3 : ℝ) ^ (y₂ - y₁) * (δ * (2 : ℝ) ^ y₁) := by
        calc (3 : ℝ) ^ (k₂ - k₁) * |(r₁ : ℝ)|
            < (3 : ℝ) ^ (k₂ - k₁) * (δ * (2 : ℝ) ^ y₁) := mul_lt_mul_of_pos_left hbd₁ (by positivity)
          _ ≤ (3 : ℝ) ^ (y₂ - y₁) * (δ * (2 : ℝ) ^ y₁) := mul_le_mul_of_nonneg_right h3k (by positivity)
      linarith
    have hlt_mul : (3 : ℝ) ^ (k₂ - b_star) * (2 : ℝ) ^ y₁ <
        δ * ((2 : ℝ) ^ (y₂ - y₁) + (3 : ℝ) ^ (y₂ - y₁)) * (2 : ℝ) ^ y₁ := lt_of_le_of_lt (le_trans h1 (h2 ▸ h3)) h4
    have hlt := lt_of_mul_lt_mul_right hlt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ y₁)
    have h2le3 : (2 : ℝ) ^ (y₂ - y₁) ≤ (3 : ℝ) ^ (y₂ - y₁) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (y₂ - y₁) := by positivity
    rw [pow_succ]
    nlinarith
  have hlt_nat : k₂ - b_star < y₂ - y₁ + 1 := by
    by_contra hge; push Not at hge
    have : (3 : ℝ) ^ (y₂ - y₁ + 1) ≤ (3 : ℝ) ^ (k₂ - b_star) := pow_le_pow_right₀ (by norm_num) hge
    linarith
  exact ⟨hbstar_le, by omega⟩

end Pillar2SuperExpE1LAndBarriers

/-! ============================================================================================
## PILLAR 3 — 4-LINE `K / (r + 1)` ALL-ARC GLOBAL PIGEONHOLE BREAKTHROUGH,
## BINARY `r_g` INJECTIVITY & `v_3 = lcs`, 1-LINE DETERMINISTIC `D_clip` KILL ON `SOL`,
## & 4-LINE 2-STEP `3`-ADIC PHASE-MISMATCH CONTRACTION
============================================================================================ -/

section Pillar3AllArcCyclesAndSOL

open Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN
open Collatz.Wave270
open Collatz.Wave271
open Collatz.Wave272

/-! ### Theorem 6: 4-Line `K / (r + 1)` All-Arc Global Pigeonhole & Exponential Cycle Wall (Wave 272C Theorem 4) -/

private lemma prefSum_zero_w273 {K : ℕ} (w : Fin K → ℕ) : prefSum w 0 = 0 := by
  unfold prefSum; simp

private lemma prefSum_succ_w273 {K : ℕ} (w : Fin K → ℕ) (i : ℕ) (hi : i < K) :
    prefSum w (i + 1) = prefSum w i + w ⟨i, hi⟩ := by
  unfold prefSum
  have hsplit : Finset.univ.filter (fun j : Fin K => j.val < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin K => j.val < i)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm]

/-- Monotone `{0, 1}` step-function counting: `sturmWord K S` has `≤ g + 1` distinct cyclic
factors of length `g` (both coprime and non-coprime `(K, S)`, zero continued fractions!). -/
private lemma sturmWord_subwordComplexity_le_w273 (K S g : ℕ) (hK : 0 < K) :
    subwordComplexity hK (sturmWord K S) g ≤ g + 1 := by
  let baseFac : ℕ → (Fin g → ℕ) := fun r i =>
    ((r + (i.val + 1) * S) / K) - ((r + i.val * S) / K)
  have hfac_eq : ∀ s : Fin K, cyclicFactor hK (sturmWord K S) g s = baseFac ((s.val * S) % K) := by
    intro s; ext i
    unfold cyclicFactor sturmWord sturmPrefix baseFac; dsimp only
    have hstep : ∀ n : ℕ, ((n + 1) * S) / K - (n * S) / K =
        ((n % K + 1) * S) / K - ((n % K) * S) / K := by
      intro n
      have hq := Nat.div_add_mod n K
      have h1 : n * S = K * ((n / K) * S) + (n % K) * S := by nlinarith
      have h2 : (n + 1) * S = K * ((n / K) * S) + (n % K + 1) * S := by nlinarith
      rw [h1, h2, Nat.mul_add_div hK, Nat.mul_add_div hK]; omega
    rw [← hstep (s.val + i.val)]
    have hq := Nat.div_add_mod (s.val * S) K
    have h1 : (s.val + i.val) * S = K * ((s.val * S) / K) + ((s.val * S) % K + i.val * S) := by nlinarith
    have h2 : (s.val + i.val + 1) * S = K * ((s.val * S) / K) + ((s.val * S) % K + (i.val + 1) * S) := by nlinarith
    rw [h1, h2, Nat.mul_add_div hK, Nat.mul_add_div hK]; omega
  let prefVec : ℕ → (Fin g → ℕ) := fun r j => (r + (j.val + 1) * S) / K
  have hbase_from_vec : ∀ r₁ r₂ : ℕ, r₁ < K → r₂ < K → prefVec r₁ = prefVec r₂ → baseFac r₁ = baseFac r₂ := by
    intro r₁ r₂ hr1 hr2 hveq; ext i; dsimp only [baseFac]
    have hhi : (r₁ + (i.val + 1) * S) / K = (r₂ + (i.val + 1) * S) / K := congrFun hveq i
    have hlo : (r₁ + i.val * S) / K = (r₂ + i.val * S) / K := by
      cases hi0 : i.val with
      | zero => simp [Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2]
      | succ m => simpa [prefVec, hi0] using congrFun hveq ⟨m, by omega⟩
    rw [hhi, hlo]
  have hjump_card : ∀ n : ℕ, 1 ≤ n →
      ((Finset.range n).image prefVec).card ≤
        1 + ((Finset.range (n - 1)).filter (fun r => prefVec (r + 1) ≠ prefVec r)).card := by
    intro n hn; induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m =>
        have hih := ih (by omega)
        have hrew1 : Finset.range (m + 2) = insert (m + 1) (Finset.range (m + 1)) := Finset.range_add_one
        have hrew2 : Finset.range (m + 2 - 1) = insert m (Finset.range m) := by
          simpa using (Finset.range_add_one (n := m))
        rw [hrew1, Finset.image_insert, hrew2, Finset.filter_insert]
        by_cases hneq : prefVec (m + 1) ≠ prefVec m
        · rw [ite_eq_left hneq]
          have hcard_rhs : (insert m ((Finset.range m).filter (fun r => prefVec (r + 1) ≠ prefVec r))).card =
              ((Finset.range m).filter (fun r => prefVec (r + 1) ≠ prefVec r)).card + 1 :=
            Finset.card_insert_of_notMem (by simp)
          have h1 := Finset.card_insert_le (prefVec (m + 1)) ((Finset.range (m + 1)).image prefVec)
          rw [hcard_rhs]; simp only [Nat.add_sub_cancel] at hih; omega
        · push Not at hneq; rw [ite_eq_right (not_not.mpr hneq)]
          have hmem : prefVec (m + 1) ∈ (Finset.range (m + 1)).image prefVec := by
            rw [hneq]; exact Finset.mem_image_of_mem prefVec (Finset.mem_range.mpr (by omega))
          rw [Finset.insert_eq_of_mem hmem]; exact hih
  have hcoord_jump : ∀ j : Fin g,
      ((Finset.range (K - 1)).filter (fun r => prefVec (r + 1) j ≠ prefVec r j)).card ≤ 1 := by
    intro j; rw [Finset.card_le_one]
    intro r₁ hr₁ r₂ hr₂
    have ⟨hr1_lt, hne1⟩ := Finset.mem_filter.mp hr₁
    have ⟨hr2_lt, hne2⟩ := Finset.mem_filter.mp hr₂
    rw [Finset.mem_range] at hr1_lt hr2_lt
    have hchar : ∀ r < K - 1, prefVec (r + 1) j ≠ prefVec r j → (r + (j.val + 1) * S) % K = K - 1 := by
      intro r _ hne; dsimp only [prefVec] at hne
      have hdiv := Nat.div_add_mod (r + (j.val + 1) * S) K
      have hmod_lt := Nat.mod_lt (r + (j.val + 1) * S) hK
      by_contra hne_K1
      have hle : (r + (j.val + 1) * S) % K + 1 < K := by omega
      have hrew : r + 1 + (j.val + 1) * S =
          K * ((r + (j.val + 1) * S) / K) + ((r + (j.val + 1) * S) % K + 1) := by omega
      rw [hrew, Nat.mul_add_div hK, Nat.div_eq_of_lt hle, add_zero] at hne
      exact hne rfl
    have hmod_eq : (r₁ + (j.val + 1) * S) % K = (r₂ + (j.val + 1) * S) % K :=
      (hchar r₁ hr1_lt hne1).trans (hchar r₂ hr2_lt hne2).symm
    have hz : ((r₁ : ZMod K) + (((j.val + 1) * S : ℕ) : ZMod K)) =
        ((r₂ : ZMod K) + (((j.val + 1) * S : ℕ) : ZMod K)) := by
      have : (((r₁ + (j.val + 1) * S : ℕ) : ZMod K)) = (((r₂ + (j.val + 1) * S : ℕ) : ZMod K)) := by
        rw [ZMod.natCast_eq_natCast_iff']; exact hmod_eq
      simpa using this
    have hz' : (r₁ : ZMod K) = (r₂ : ZMod K) := add_right_cancel hz
    have hv := congrArg ZMod.val hz'
    have : NeZero K := ⟨by omega⟩
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; exact hv
  have htot_jumps : ((Finset.range (K - 1)).filter (fun r => prefVec (r + 1) ≠ prefVec r)).card ≤ g := by
    have hsub : (Finset.range (K - 1)).filter (fun r => prefVec (r + 1) ≠ prefVec r) ⊆
        Finset.univ.biUnion (fun j : Fin g =>
          (Finset.range (K - 1)).filter (fun r => prefVec (r + 1) j ≠ prefVec r j)) := by
      intro r hr; have ⟨hr_lt, hne⟩ := Finset.mem_filter.mp hr
      have ⟨j, hj⟩ : ∃ j : Fin g, prefVec (r + 1) j ≠ prefVec r j := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hr_lt, hj⟩⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ j : Fin g, ((Finset.range (K - 1)).filter (fun r => prefVec (r + 1) j ≠ prefVec r j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin g, 1 := Finset.sum_le_sum fun j _ => hcoord_jump j
      _ = g := by simp
  have hvec_card : ((Finset.range K).image prefVec).card ≤ g + 1 :=
    le_trans (hjump_card K hK) (by omega)
  have hsub_base : Finset.univ.image (cyclicFactor hK (sturmWord K S) g) ⊆ (Finset.range K).image baseFac := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨s, _, rfl⟩
    rw [hfac_eq s]; exact Finset.mem_image.mpr ⟨(s.val * S) % K, Finset.mem_range.mpr (Nat.mod_lt _ hK), rfl⟩
  have hbase_le_vec : ((Finset.range K).image baseFac).card ≤ ((Finset.range K).image prefVec).card := by
    let pick : (Fin g → ℕ) → (Fin g → ℕ) := fun v =>
      if h : ∃ r ∈ Finset.range K, prefVec r = v then baseFac (Classical.choose h) else fun _ => 0
    have hsub2 : (Finset.range K).image baseFac ⊆ ((Finset.range K).image prefVec).image pick := by
      intro u hu; rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
      refine Finset.mem_image.mpr ⟨prefVec r, Finset.mem_image_of_mem prefVec hr, ?_⟩
      have hex : ∃ r' ∈ Finset.range K, prefVec r' = prefVec r := ⟨r, hr, rfl⟩
      dsimp only [pick]; rw [dite_eq_left hex]
      have hch := Classical.choose_spec hex
      exact hbase_from_vec _ _ (Finset.mem_range.mp hch.1) (Finset.mem_range.mp hr) hch.2
    exact le_trans (Finset.card_le_card hsub2) Finset.card_image_le
  unfold subwordComplexity
  exact le_trans (Finset.card_le_card hsub_base) (le_trans hbase_le_vec hvec_card)

/-- **Pillar 3, Theorem 6 (`theorem_all_arc_global_pigeonhole_K_div_r_plus_1`).**
4-Line `K / (r + 1)` All-Arc Global Pigeonhole Breakthrough (Wave 272C Theorem 4, ZERO continued
fractions, `6×` sharper than `L / 6`!):
For EVERY `K, S, r : ℕ` (`2 ≤ K`, `2 * (r + 1) + 1 ≤ K`), EVERY word `w : Fin K → ℕ` with
`prefSum w K = S` and prefix perturbation `δ : Fin K → ℤ` of support size `m := #{j | δ j ≠ 0} ≤ r`
(in particular every word at cyclic prefix-sum `L_1`-distance `≤ r` from `sturmWord K S`),
setting `g := (K - 1) / (r + 1) - 1`:
1. There exist two distinct positions `s₁ ≠ s₂ : Fin K` with
   `cyclicFactor hK w g s₁ = cyclicFactor hK w g s₂` AND matching `sturmWord K S`!
2. If `w` generates ANY primitive positive `3x + 1` or `3x - 1` cycle (`1 ≤ w j`, `2^S ≠ 3^K`,
   `|2^S - 3^K| ∣ Q_carry 3 K w`), then immediately via `Wave272.theorem_universal_repeated_factor_cycle_wall`:
   `1 - Real.exp (-|S log 2 - K log 3|) < (K / 6) * 2^(wordOsc hK w) * 3^(-g)`! -/
theorem theorem_all_arc_global_pigeonhole_K_div_r_plus_1
    (K S r : ℕ) (hK2 : 2 ≤ K) (hKr : 2 * (r + 1) + 1 ≤ K)
    (w : Fin K → ℕ) (hS : prefSum w K = S)
    (δ : Fin K → ℤ)
    (hδ_ps : ∀ j : Fin K, (prefSum w j.val : ℤ) = (sturmPrefix K S j.val : ℤ) + δ j)
    (hsupp : (Finset.univ.filter (fun j : Fin K => δ j ≠ 0)).card ≤ r) :
    let hK : 0 < K := by omega
    let g : ℕ := (K - 1) / (r + 1) - 1
    (∃ s₁ s₂ : Fin K, s₁ ≠ s₂ ∧
      cyclicFactor hK w g s₁ = cyclicFactor hK w g s₂ ∧
      cyclicFactor hK w g s₁ = cyclicFactor hK (sturmWord K S) g s₁) ∧
    ((∀ j : Fin K, 1 ≤ w j) →
      (2 : ℤ) ^ S ≠ (3 : ℤ) ^ K →
      Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ∣ Q_carry 3 K w →
      (∀ h : ℕ, 1 ≤ h → h < K → rotWord h w ≠ w) →
      1 - Real.exp (-|(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|) <
        ((K : ℝ) / 6) * (2 : ℝ) ^ wordOsc hK w * (3 : ℝ) ^ (-(g : ℝ))) := by
  intro hK g
  have hq_ge2 : 2 ≤ (K - 1) / (r + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have hg1 : 1 ≤ g := by dsimp [g]; omega
  have hg1_leK : g + 1 ≤ K := by
    have hmul : (r + 1) * ((K - 1) / (r + 1)) ≤ K - 1 := Nat.mul_div_le (K - 1) (r + 1)
    have hle : (K - 1) / (r + 1) ≤ K - 1 := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hmul
    dsimp [g]; omega
  have hδ0 : δ ⟨0, hK⟩ = 0 := by
    have h0 := hδ_ps ⟨0, hK⟩
    simp [prefSum_zero_w273, sturmPrefix] at h0; exact h0.symm
  have hletter : ∀ m : Fin K,
      (w m : ℤ) = (sturmWord K S m : ℤ) + δ ⟨(m.val + 1) % K, Nat.mod_lt _ hK⟩ - δ m := by
    intro m
    have hps_m := hδ_ps m
    have hsucc := prefSum_succ_w273 w m.val m.isLt
    have hst_m : (sturmWord K S m : ℤ) = (sturmPrefix K S (m.val + 1) : ℤ) - (sturmPrefix K S m.val : ℤ) := by
      unfold sturmWord sturmPrefix
      have hle : m.val * S / K ≤ (m.val + 1) * S / K :=
        Nat.div_le_div_right (Nat.mul_le_mul_right S (by omega))
      rw [Nat.cast_sub hle]
    by_cases hlast : m.val + 1 < K
    · have hps_m1 := hδ_ps ⟨m.val + 1, hlast⟩
      have hmod : (⟨(m.val + 1) % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨m.val + 1, hlast⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlast)
      rw [hmod]
      have hsucc_z : (prefSum w (m.val + 1) : ℤ) = (prefSum w m.val : ℤ) + (w m : ℤ) := by exact_mod_cast hsucc
      linarith
    · have hKeq : m.val + 1 = K := by omega
      have hmod : (⟨(m.val + 1) % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨0, hK⟩ :=
        Fin.ext (by dsimp only; rw [hKeq, Nat.mod_self])
      rw [hmod, hδ0]
      have hstK : sturmPrefix K S K = S := by unfold sturmPrefix; exact Nat.mul_div_cancel_left S hK
      have hsucc_K : S = prefSum w m.val + w m := by
        rw [← hS]; have h1 := hsucc; rw [hKeq] at h1; exact h1
      have hsucc_z : (S : ℤ) = (prefSum w m.val : ℤ) + (w m : ℤ) := by exact_mod_cast hsucc_K
      rw [hKeq, hstK] at hst_m; linarith
  -- 4-line global clean-position union bound + Sturmian complexity Pigeonhole!
  set P : Finset (Fin K) := Finset.univ.filter (fun j : Fin K => δ j ≠ 0)
  set Good : Finset (Fin K) := Finset.univ.filter (fun s : Fin K =>
    ∀ i : Fin (g + 1), δ ⟨(s.val + i.val) % K, Nat.mod_lt _ hK⟩ = 0)
  have hbad_sub : Finset.univ \ Good ⊆
      P.biUnion (fun p => (Finset.univ : Finset (Fin (g + 1))).image
        (fun i => (⟨(p.val + K - i.val) % K, Nat.mod_lt _ hK⟩ : Fin K))) := by
    intro s hs
    have hnot : ¬ ∀ i : Fin (g + 1), δ ⟨(s.val + i.val) % K, Nat.mod_lt _ hK⟩ = 0 := by
      have h1 := (Finset.mem_sdiff.mp hs).2
      simpa [Good] using h1
    push Not at hnot
    rcases hnot with ⟨i, hi⟩
    set p : Fin K := ⟨(s.val + i.val) % K, Nat.mod_lt _ hK⟩
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Fin.ext ?_⟩⟩
    dsimp only [p]
    have hiK : i.val < K := lt_of_lt_of_le i.isLt hg1_leK
    have hsK : s.val < K := s.isLt
    by_cases hsum : s.val + i.val < K
    · rw [Nat.mod_eq_of_lt hsum, show s.val + i.val + K - i.val = s.val + K by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hsK]
    · have hmod : (s.val + i.val) % K = s.val + i.val - K := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : K ≤ s.val + i.val)]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show s.val + i.val - K + K - i.val = s.val by omega, Nat.mod_eq_of_lt hsK]
  have hbad_card : (Finset.univ \ Good).card ≤ r * (g + 1) := by
    calc (Finset.univ \ Good).card
        ≤ (P.biUnion (fun p => (Finset.univ : Finset (Fin (g + 1))).image
            (fun i => (⟨(p.val + K - i.val) % K, Nat.mod_lt _ hK⟩ : Fin K)))).card :=
          Finset.card_le_card hbad_sub
      _ ≤ ∑ _p ∈ P, ((Finset.univ : Finset (Fin (g + 1))).image
            (fun i => (⟨(_p.val + K - i.val) % K, Nat.mod_lt _ hK⟩ : Fin K))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, (g + 1) := Finset.sum_le_sum fun _ _ =>
          Finset.card_image_le.trans (by simp)
      _ = P.card * (g + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ r * (g + 1) := Nat.mul_le_mul_right _ hsupp
  have hGood_gt : g + 1 < Good.card := by
    have hsplit : Good.card + (Finset.univ \ Good).card = K := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Good)
      simpa [add_comm] using this
    have hmul : (r + 1) * (g + 1) ≤ K - 1 := by
      have : g + 1 = (K - 1) / (r + 1) := by dsimp [g]; omega
      rw [this]; exact Nat.mul_div_le (K - 1) (r + 1)
    have : (r + 1) * (g + 1) = r * (g + 1) + (g + 1) := by ring
    omega
  have hagree : ∀ s ∈ Good, cyclicFactor hK w g s = cyclicFactor hK (sturmWord K S) g s := by
    intro s hs; ext i
    have h0 := (Finset.mem_filter.mp hs).2
    unfold cyclicFactor
    have hl := hletter ⟨(s.val + i.val) % K, Nat.mod_lt _ hK⟩
    have hidx : ((s.val + i.val) % K + 1) % K = (s.val + (i.val + 1)) % K := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have hd1 : δ ⟨((s.val + i.val) % K + 1) % K, Nat.mod_lt _ hK⟩ = 0 := by
      have : (⟨((s.val + i.val) % K + 1) % K, Nat.mod_lt _ hK⟩ : Fin K) =
          ⟨(s.val + (i.val + 1)) % K, Nat.mod_lt _ hK⟩ := Fin.ext hidx
      rw [this]; exact h0 ⟨i.val + 1, by omega⟩
    have hd0 : δ ⟨(s.val + i.val) % K, Nat.mod_lt _ hK⟩ = 0 := h0 ⟨i.val, by omega⟩
    dsimp only at hl; rw [hd1, hd0] at hl
    exact_mod_cast (by linarith : (w ⟨(s.val + i.val) % K, Nat.mod_lt _ hK⟩ : ℤ) =
      (sturmWord K S ⟨(s.val + i.val) % K, Nat.mod_lt _ hK⟩ : ℤ))
  have hlt_img : (Finset.univ.image (cyclicFactor hK (sturmWord K S) g)).card < Good.card :=
    lt_of_le_of_lt (sturmWord_subwordComplexity_le_w273 K S g hK) hGood_gt
  obtain ⟨s₁, hs₁, s₂, hs₂, hne, hst_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_img
      (fun s _ => Finset.mem_image_of_mem _ (Finset.mem_univ s))
  have hrep : cyclicFactor hK w g s₁ = cyclicFactor hK w g s₂ := by
    rw [hagree s₁ hs₁, hagree s₂ hs₂, hst_eq]
  refine ⟨⟨s₁, s₂, hne, hrep, hagree s₁ hs₁⟩, ?_⟩
  intro hw_pos hne_pow hdvd hprim
  have hwall := theorem_universal_repeated_factor_cycle_wall K g hK2 (by omega) w hw_pos
    (by rwa [hS]) (by rwa [hS]) hprim s₁ s₂ hne hrep
  rwa [hS] at hwall

/-! ### Theorem 7: Binary `r_g` Injectivity & Exact `v_3(r_g(v) - r_g(u)) = lcs(u, v)` (Wave 272C Theorem 1) -/

/-- Normalized `3`-adic factor residue `r_g(u) = 2^{-A_g(u)} * Q_3(u) mod 3^g`. -/
noncomputable def rgResidue (g : ℕ) (u : Fin g → ℕ) : ZMod (3 ^ g) :=
  ((2 : ZMod (3 ^ g)) ^ (prefSum u g))⁻¹ * (Q_carry 3 g u : ZMod (3 ^ g))

/-- Longest common suffix length `lcs(u, v) ∈ [0, g]` of two length-`g` words `u, v : Fin g → ℕ`. -/
def lcsLen (g : ℕ) (u v : Fin g → ℕ) : ℕ :=
  ((Finset.range (g + 1)).filter (fun m =>
    ∃ _ : m ≤ g, ∀ i : Fin m, u ⟨g - 1 - i.val, by omega⟩ = v ⟨g - 1 - i.val, by omega⟩)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ g), Nat.zero_le g, fun i => i.elim0⟩⟩

private lemma le_lcsLen_iff_w273 (g m : ℕ) (hm : m ≤ g) (u v : Fin g → ℕ) :
    m ≤ lcsLen g u v ↔ ∀ i : Fin m, u ⟨g - 1 - i.val, by omega⟩ = v ⟨g - 1 - i.val, by omega⟩ := by
  constructor
  · intro hle i
    have hmem := Finset.max'_mem
      ((Finset.range (g + 1)).filter (fun k =>
        ∃ _ : k ≤ g, ∀ j : Fin k, u ⟨g - 1 - j.val, by omega⟩ = v ⟨g - 1 - j.val, by omega⟩))
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ g), Nat.zero_le g, fun j => j.elim0⟩⟩
    exact (Finset.mem_filter.mp hmem).2.2 ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  · intro hall
    exact Finset.le_max' _ m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm, hall⟩)

private lemma lcsLen_le_w273 (g : ℕ) (u v : Fin g → ℕ) : lcsLen g u v ≤ g := by
  have hmem := Finset.max'_mem
    ((Finset.range (g + 1)).filter (fun k =>
      ∃ _ : k ≤ g, ∀ j : Fin k, u ⟨g - 1 - j.val, by omega⟩ = v ⟨g - 1 - j.val, by omega⟩))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ g), Nat.zero_le g, fun j => j.elim0⟩⟩
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  unfold lcsLen; exact Nat.lt_succ_iff.mp hlt

private lemma lcsLen_succ_eq_w273 (g : ℕ) (u v : Fin (g + 1) → ℕ)
    (hlast : u (Fin.last g) = v (Fin.last g)) :
    lcsLen (g + 1) u v = lcsLen g (Fin.init u) (Fin.init v) + 1 := by
  have hle1 : lcsLen g (Fin.init u) (Fin.init v) + 1 ≤ lcsLen (g + 1) u v := by
    have hlg := lcsLen_le_w273 g (Fin.init u) (Fin.init v)
    rw [le_lcsLen_iff_w273 (g + 1) _ (by omega)]
    intro i
    by_cases hi0 : i.val = 0
    · have hidx : (⟨g + 1 - 1 - i.val, by omega⟩ : Fin (g + 1)) = Fin.last g := Fin.ext (by simp [hi0])
      rw [hidx]; exact hlast
    · have h := (le_lcsLen_iff_w273 g _ hlg (Fin.init u) (Fin.init v)).mp le_rfl ⟨i.val - 1, by omega⟩
      have h1 : (⟨g + 1 - 1 - i.val, by omega⟩ : Fin (g + 1)) =
          Fin.castSucc ⟨g - 1 - (i.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1]; exact h
  have hle2 : lcsLen (g + 1) u v ≤ lcsLen g (Fin.init u) (Fin.init v) + 1 := by
    have h1 := lcsLen_le_w273 (g + 1) u v
    by_cases h0 : lcsLen (g + 1) u v = 0
    · omega
    · have hsub : lcsLen (g + 1) u v - 1 ≤ lcsLen g (Fin.init u) (Fin.init v) := by
        rw [le_lcsLen_iff_w273 g _ (by omega)]
        intro i
        have h := (le_lcsLen_iff_w273 (g + 1) _ h1 u v).mp le_rfl ⟨i.val + 1, by omega⟩
        have hidx : (⟨g + 1 - 1 - (i.val + 1), by omega⟩ : Fin (g + 1)) =
            Fin.castSucc ⟨g - 1 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h; exact h
      omega
  omega

private lemma Q_carry_succ_init_w273 (g : ℕ) (u : Fin (g + 1) → ℕ) :
    Q_carry 3 (g + 1) u = 3 * Q_carry 3 g (Fin.init u) + 2 ^ prefSum (Fin.init u) g := by
  have hpref_init : ∀ j : Fin g, prefSum u j.val = prefSum (Fin.init u) j.val := by
    intro j; unfold prefSum
    refine Finset.sum_bij (fun i hi => ⟨i.val, lt_trans (Finset.mem_filter.mp hi).2 j.isLt⟩) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro i hi; exact ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, by ext; rfl⟩
    · intro i _; rfl
  have hpref_g : prefSum u g = prefSum (Fin.init u) g := by
    unfold prefSum
    refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro i hi; exact ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by ext; rfl⟩
    · intro i _; rfl
  unfold Q_carry
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_castSucc, hpref_init j,
      show g + 1 - 1 - j.val = (g - 1 - j.val) + 1 by omega, pow_succ']
    ring
  · simp [Fin.val_last, hpref_g]

private lemma rgResidue_step_eq_w273 (g : ℕ) (u : Fin (g + 1) → ℕ) :
    (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g) * rgResidue (g + 1) u =
      3 * (((2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init u) g)⁻¹ *
        (Q_carry 3 g (Fin.init u) : ZMod (3 ^ (g + 1)))) + 1 := by
  have hu2 : IsUnit (2 : ZMod (3 ^ (g + 1))) :=
    (ZMod.isUnit_iff_coprime 2 (3 ^ (g + 1))).mpr ((by decide : Nat.Coprime 2 3).pow_right (g + 1))
  have hpref_full : prefSum u (g + 1) = prefSum (Fin.init u) g + u (Fin.last g) := by
    rw [prefSum_succ_w273 u g (Nat.lt_succ_self g)]
    have hpref_g : prefSum u g = prefSum (Fin.init u) g := by
      unfold prefSum
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro i hi; exact ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by ext; rfl⟩
      · intro i _; rfl
    rw [hpref_g]; rfl
  unfold rgResidue
  rw [hpref_full, Q_carry_succ_init_w273]
  have hpow : (2 : ZMod (3 ^ (g + 1))) ^ (prefSum (Fin.init u) g + u (Fin.last g)) =
      (2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init u) g * (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g) :=
    pow_add _ _ _
  have hinv_mul : (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g) *
      ((2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init u) g * (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g))⁻¹ =
      ((2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init u) g)⁻¹ := by
    apply ((hu2.pow (prefSum (Fin.init u) g)).mul (hu2.pow (u (Fin.last g)))).mul_right_cancel
    calc _ = (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g) *
            (((2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init u) g * (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g))⁻¹ *
              ((2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init u) g * (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g))) := by ring
      _ = (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g) := by
            rw [ZMod.inv_mul_of_unit _ ((hu2.pow _).mul (hu2.pow _)), mul_one]
      _ = (((2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init u) g)⁻¹ *
            (2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init u) g) * (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g) := by
            rw [ZMod.inv_mul_of_unit _ (hu2.pow _), one_mul]
      _ = _ := by ring
  rw [hpow, ← mul_assoc ((2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g)), hinv_mul]
  push_cast
  rw [mul_add, ZMod.inv_mul_of_unit _ (hu2.pow _)]; ring

private lemma rgResidue_dvd_iff_le_lcs_w273 : ∀ (g m : ℕ), m ≤ g →
    ∀ (u v : Fin g → ℕ), (∀ i, u i = 1 ∨ u i = 2) → (∀ i, v i = 1 ∨ v i = 2) →
      ((3 : ℤ) ^ m ∣ ((rgResidue g v).val : ℤ) - ((rgResidue g u).val : ℤ) ↔ m ≤ lcsLen g u v) := by
  intro g; induction g with
  | zero =>
    intro m hm u v _ _
    have hm0 : m = 0 := by omega
    subst hm0; simp
  | succ g ih =>
    intro m hm u v hu hv
    cases m with
    | zero => simp
    | succ m =>
      have hu_init : ∀ i, Fin.init u i = 1 ∨ Fin.init u i = 2 := fun i => hu i.castSucc
      have hv_init : ∀ i, Fin.init v i = 1 ∨ Fin.init v i = 2 := fun i => hv i.castSucc
      have hcast_mod3 : ∀ (a : ℕ) (x : ZMod (3 ^ (g + 1))),
          (2 : ZMod 3) ^ a * ((x.val : ℕ) : ZMod 3) =
            ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero g)) (ZMod 3) ((2 : ZMod (3 ^ (g + 1))) ^ a * x) := by
        intro a x
        rw [map_mul, map_pow, map_ofNat, ← map_natCast (ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero g)) (ZMod 3)),
          ZMod.natCast_zmod_val]
      have hmod3_eq : ∀ (w : Fin (g + 1) → ℕ),
          (2 : ZMod 3) ^ w (Fin.last g) * ((rgResidue (g + 1) w).val : ZMod 3) = 1 := by
        intro w
        rw [hcast_mod3, rgResidue_step_eq_w273, map_add, map_mul, map_one]
        have h3zero : ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero g)) (ZMod 3) (3 : ZMod (3 ^ (g + 1))) = 0 := by
          have : (3 : ZMod (3 ^ (g + 1))) = ((3 : ℕ) : ZMod (3 ^ (g + 1))) := by simp
          rw [this, map_natCast]; decide
        rw [h3zero, zero_mul, zero_add]
      -- Step A: `3 ∣ rg v - rg u → u (last) = v (last)`!
      have h3_implies_last : (3 : ℤ) ∣ ((rgResidue (g + 1) v).val : ℤ) - ((rgResidue (g + 1) u).val : ℤ) →
          u (Fin.last g) = v (Fin.last g) := by
        intro hd3
        have hzeq : (((rgResidue (g + 1) v).val : ℕ) : ZMod 3) = (((rgResidue (g + 1) u).val : ℕ) : ZMod 3) := by
          have h0 : (((((rgResidue (g + 1) v).val : ℤ) - ((rgResidue (g + 1) u).val : ℤ)) : ℤ) : ZMod 3) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd3
          push_cast at h0; exact sub_eq_zero.mp h0
        have hu1 := hmod3_eq u; have hv1 := hmod3_eq v
        rw [hzeq] at hv1
        have h2eq : ((2 : ZMod 3) ^ u (Fin.last g) - (2 : ZMod 3) ^ v (Fin.last g)) *
            ((rgResidue (g + 1) u).val : ZMod 3) = 0 := by linear_combination hu1 - hv1
        have hrg_ne0 : ((rgResidue (g + 1) u).val : ZMod 3) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hu1; exact zero_ne_one hu1
        have hpow_eq : (2 : ZMod 3) ^ u (Fin.last g) = (2 : ZMod 3) ^ v (Fin.last g) := by
          rcases mul_eq_zero.mp h2eq with h | h
          · exact sub_eq_zero.mp h
          · exact absurd h hrg_ne0
        rcases hu (Fin.last g) with h1 | h1 <;> rcases hv (Fin.last g) with h2 | h2 <;>
          rw [h1, h2] at hpow_eq ⊢ <;> exact absurd hpow_eq (by decide)
      -- Step B: Given `u (last) = v (last)`, `3^(m+1) ∣ rg v - rg u ↔ 3^m ∣ rg (init v) - rg (init u)`.
      have hcast_rg_init : ∀ (w : Fin (g + 1) → ℕ),
          ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ g)) (ZMod (3 ^ g))
            (((2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init w) g)⁻¹ *
              (Q_carry 3 g (Fin.init w) : ZMod (3 ^ (g + 1)))) = rgResidue g (Fin.init w) := by
        intro w
        have hu2g : IsUnit (2 : ZMod (3 ^ g)) :=
          (ZMod.isUnit_iff_coprime 2 (3 ^ g)).mpr ((by decide : Nat.Coprime 2 3).pow_right g)
        have hu2g1 : IsUnit (2 : ZMod (3 ^ (g + 1))) :=
          (ZMod.isUnit_iff_coprime 2 (3 ^ (g + 1))).mpr ((by decide : Nat.Coprime 2 3).pow_right (g + 1))
        rw [map_mul, map_natCast]; unfold rgResidue; congr 1
        apply (hu2g.pow (prefSum (Fin.init w) g)).mul_left_cancel
        have h1 := congrArg (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ g)) (ZMod (3 ^ g)))
          (ZMod.mul_inv_of_unit _ (hu2g1.pow (prefSum (Fin.init w) g)))
        rw [map_mul, map_pow, map_ofNat, map_one] at h1
        rw [h1, ZMod.mul_inv_of_unit _ (hu2g.pow _)]
      have hstep_iff : u (Fin.last g) = v (Fin.last g) →
          ((3 : ℤ) ^ (m + 1) ∣ ((rgResidue (g + 1) v).val : ℤ) - ((rgResidue (g + 1) u).val : ℤ) ↔
            (3 : ℤ) ^ m ∣ ((rgResidue g (Fin.init v)).val : ℤ) - ((rgResidue g (Fin.init u)).val : ℤ)) := by
        intro hlast
        set a := u (Fin.last g)
        set Av : ZMod (3 ^ (g + 1)) := ((2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init v) g)⁻¹ *
          (Q_carry 3 g (Fin.init v) : ZMod (3 ^ (g + 1)))
        set Au : ZMod (3 ^ (g + 1)) := ((2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init u) g)⁻¹ *
          (Q_carry 3 g (Fin.init u) : ZMod (3 ^ (g + 1)))
        have hdiff_zmod : (2 : ZMod (3 ^ (g + 1))) ^ a * (rgResidue (g + 1) v - rgResidue (g + 1) u) =
            3 * (Av - Au) := by
          have hv_s := rgResidue_step_eq_w273 g v
          have hu_s := rgResidue_step_eq_w273 g u
          rw [← hlast] at hv_s
          linear_combination hv_s - hu_s
        -- Lift `hdiff_zmod` to `ℤ` mod `3^(g + 1)`!
        have hdiff_dvd_g1 : ((3 : ℤ) ^ (g + 1)) ∣
            ((2 : ℤ) ^ a * (((rgResidue (g + 1) v).val : ℤ) - ((rgResidue (g + 1) u).val : ℤ)) -
              3 * ((Av.val : ℤ) - (Au.val : ℤ))) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          push_cast; simp only [ZMod.natCast_zmod_val]; exact sub_eq_zero.mpr hdiff_zmod
        have hAv_mod : ((3 : ℤ) ^ g) ∣ ((Av.val : ℤ) - ((rgResidue g (Fin.init v)).val : ℤ)) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          push_cast; rw [ZMod.natCast_zmod_val]
          have h1 := hcast_rg_init v
          have h2 := map_natCast (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ g)) (ZMod (3 ^ g))) Av.val
          rw [ZMod.natCast_zmod_val] at h2
          rw [← h2]; dsimp [Av] at h1 ⊢; rw [h1, sub_self]
        have hAu_mod : ((3 : ℤ) ^ g) ∣ ((Au.val : ℤ) - ((rgResidue g (Fin.init u)).val : ℤ)) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          push_cast; rw [ZMod.natCast_zmod_val]
          have h1 := hcast_rg_init u
          have h2 := map_natCast (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ g)) (ZMod (3 ^ g))) Au.val
          rw [ZMod.natCast_zmod_val] at h2
          rw [← h2]; dsimp [Au] at h1 ⊢; rw [h1, sub_self]
        have hdiff_dvd_m1 : ((3 : ℤ) ^ (m + 1)) ∣
            ((2 : ℤ) ^ a * (((rgResidue (g + 1) v).val : ℤ) - ((rgResidue (g + 1) u).val : ℤ)) -
              3 * (((rgResidue g (Fin.init v)).val : ℤ) - ((rgResidue g (Fin.init u)).val : ℤ))) := by
          have h1 : ((3 : ℤ) ^ (m + 1)) ∣
              ((2 : ℤ) ^ a * (((rgResidue (g + 1) v).val : ℤ) - ((rgResidue (g + 1) u).val : ℤ)) -
                3 * ((Av.val : ℤ) - (Au.val : ℤ))) :=
            dvd_trans (pow_dvd_pow (3 : ℤ) hm) hdiff_dvd_g1
          have h2 : ((3 : ℤ) ^ (m + 1)) ∣
              3 * (((Av.val : ℤ) - ((rgResidue g (Fin.init v)).val : ℤ)) -
                ((Au.val : ℤ) - ((rgResidue g (Fin.init u)).val : ℤ))) := by
            rw [pow_succ']
            exact mul_dvd_mul_left 3 (dvd_trans (pow_dvd_pow (3 : ℤ) (by omega)) (dvd_sub hAv_mod hAu_mod))
          have hsum := dvd_add h1 h2
          convert hsum using 1; ring
        have hcop : IsCoprime ((3 : ℤ) ^ (m + 1)) ((2 : ℤ) ^ a) :=
          Nat.isCoprime_iff_coprime.mpr ((by decide : Nat.Coprime 3 2).pow (m + 1) a)
        constructor
        · intro hd
          have h1 : ((3 : ℤ) ^ (m + 1)) ∣ (2 : ℤ) ^ a * (((rgResidue (g + 1) v).val : ℤ) - ((rgResidue (g + 1) u).val : ℤ)) :=
            dvd_mul_of_dvd_right hd _
          have h2 := dvd_sub h1 hdiff_dvd_m1
          rw [sub_sub_cancel] at h2
          rw [pow_succ'] at h2
          rcases h2 with ⟨t, ht⟩
          exact ⟨t, mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by linarith)⟩
        · intro hd
          have h1 : ((3 : ℤ) ^ (m + 1)) ∣ 3 * (((rgResidue g (Fin.init v)).val : ℤ) - ((rgResidue g (Fin.init u)).val : ℤ)) := by
            rw [pow_succ']; exact mul_dvd_mul_left 3 hd
          have h2 := dvd_add hdiff_dvd_m1 h1
          rw [sub_add_cancel] at h2
          exact hcop.dvd_of_dvd_mul_left h2
      constructor
      · intro hd
        have hlast : u (Fin.last g) = v (Fin.last g) :=
          h3_implies_last (dvd_trans (dvd_pow_self (3 : ℤ) (Nat.succ_ne_zero m)) hd)
        rw [lcsLen_succ_eq_w273 g u v hlast]
        have hm_le := (ih m (by omega) (Fin.init u) (Fin.init v) hu_init hv_init).mp ((hstep_iff hlast).mp hd)
        omega
      · intro hle
        have hlast : u (Fin.last g) = v (Fin.last g) := by
          have h1 := (le_lcsLen_iff_w273 (g + 1) (m + 1) hm u v).mp hle ⟨0, Nat.zero_lt_succ m⟩
          simpa [Fin.last] using h1
        rw [lcsLen_succ_eq_w273 g u v hlast] at hle
        exact (hstep_iff hlast).mpr ((ih m (by omega) (Fin.init u) (Fin.init v) hu_init hv_init).mpr (by omega))

/-- **Pillar 3, Theorem 7 (`theorem_binary_rg_injectivity_and_exact_v3_lcs`).**
Exact Binary `r_g` Injectivity & `3`-Adic Valuation-Collapse Theorem (Wave 272C Theorem 1):
On the binary alphabet `{1, 2}^g`, `rgResidue g u = 2^{-A_g(u)} Q_3(u) mod 3^g` satisfies:
1. **`100%` Injectivity**: for all binary `u, v : Fin g → ℕ`, `rgResidue g u = rgResidue g v → u = v`.
2. **Exact `3`-Adic Valuation = Longest Common Suffix**: for EVERY distinct binary pair `u ≠ v`,
   `rgResidue g v ≠ rgResidue g u` AND
   `(((rgResidue g v).val : ℤ) - ((rgResidue g u).val : ℤ)).natAbs.factorization 3 = lcsLen g u v`! -/
theorem theorem_binary_rg_injectivity_and_exact_v3_lcs
    (g : ℕ) (u v : Fin g → ℕ)
    (hu : ∀ i : Fin g, u i = 1 ∨ u i = 2)
    (hv : ∀ i : Fin g, v i = 1 ∨ v i = 2) :
    (rgResidue g u = rgResidue g v → u = v) ∧
    (u ≠ v → rgResidue g v ≠ rgResidue g u ∧
      (((rgResidue g v).val : ℤ) - ((rgResidue g u).val : ℤ)).natAbs.factorization 3 = lcsLen g u v) := by
  have hinj : rgResidue g u = rgResidue g v → u = v := by
    intro heq
    have hdvd : (3 : ℤ) ^ g ∣ ((rgResidue g v).val : ℤ) - ((rgResidue g u).val : ℤ) := by
      rw [heq, sub_self]; exact dvd_zero _
    have hge : g ≤ lcsLen g u v := (rgResidue_dvd_iff_le_lcs_w273 g g le_rfl u v hu hv).mp hdvd
    have hall := (le_lcsLen_iff_w273 g g le_rfl u v).mp hge
    ext i
    have hi := hall ⟨g - 1 - i.val, by omega⟩
    have hidx : (⟨g - 1 - (g - 1 - i.val), by omega⟩ : Fin g) = i := Fin.ext (by dsimp; omega)
    rw [hidx] at hi; exact hi
  refine ⟨hinj, fun hne => ?_⟩
  have hrg_ne : rgResidue g v ≠ rgResidue g u := fun h => hne (hinj h.symm)
  refine ⟨hrg_ne, ?_⟩
  have hval_ne : ((rgResidue g v).val : ℤ) - ((rgResidue g u).val : ℤ) ≠ 0 := by
    intro h0; exact hrg_ne (ZMod.val_injective (3 ^ g) (by exact_mod_cast sub_eq_zero.mp h0))
  have hlcs_lt : lcsLen g u v < g := by
    have hle := lcsLen_le_w273 g u v
    by_contra hge; push Not at hge
    have hall := (le_lcsLen_iff_w273 g g le_rfl u v).mp (by omega)
    apply hne; ext i
    have hi := hall ⟨g - 1 - i.val, by omega⟩
    have hidx : (⟨g - 1 - (g - 1 - i.val), by omega⟩ : Fin g) = i := Fin.ext (by dsimp; omega)
    rw [hidx] at hi; exact hi
  have hd_lo : 3 ^ lcsLen g u v ∣ (((rgResidue g v).val : ℤ) - ((rgResidue g u).val : ℤ)).natAbs :=
    Int.natCast_dvd.mp (by simpa using (rgResidue_dvd_iff_le_lcs_w273 g (lcsLen g u v) (le_of_lt hlcs_lt) u v hu hv).mpr le_rfl)
  have hd_hi : ¬ (3 ^ (lcsLen g u v + 1) ∣ (((rgResidue g v).val : ℤ) - ((rgResidue g u).val : ℤ)).natAbs) := by
    intro hd
    have h1 := (rgResidue_dvd_iff_le_lcs_w273 g (lcsLen g u v + 1) (by omega) u v hu hv).mp
      (by simpa using Int.natCast_dvd.mpr hd)
    omega
  have hle_fac := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (Int.natAbs_ne_zero.mpr hval_ne)).mp hd_lo
  have hlt_fac : ¬ (lcsLen g u v + 1 ≤ (((rgResidue g v).val : ℤ) - ((rgResidue g u).val : ℤ)).natAbs.factorization 3) :=
    fun h => hd_hi ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (Int.natAbs_ne_zero.mpr hval_ne)).mpr h)
  omega

/-! ### Theorem 8: 1-Line Deterministic `D_clip` Operator-Norm Kill on `SOL` (Wave 272D Theorem 2A) -/

/-- Positive part `Y_+(φ) = max (solY S_max φ) 0`. -/
noncomputable def solYPos (S_max : ℕ) (φ : ℝ) : ℝ := max (solY S_max φ) 0

/-- Exact `Q`-grid mean of `Y_+`: `Ybar_+(S_max, Q) = (1 / Q) ∑_{q : Fin Q} Y_+(q / Q)`. -/
noncomputable def solYPosMean (S_max Q : ℕ) : ℝ :=
  (1 / (Q : ℝ)) * ∑ q : Fin Q, solYPos S_max ((q.val : ℝ) / (Q : ℝ))

private lemma cos_grid_sum_eq_zero_w273 (Q : ℕ) (hQ : 0 < Q) (m : ℤ) (hndvd : ¬ ((Q : ℤ) ∣ m)) :
    ∑ q : Fin Q, Real.cos (2 * Real.pi * (m : ℝ) * ((q.val : ℝ) / (Q : ℝ))) = 0 := by
  have heq : (∑ q : Fin Q, eTorusW270 ((m : ℝ) * ((q.val : ℝ) / (Q : ℝ)))).re =
      ∑ q : Fin Q, Real.cos (2 * Real.pi * (m : ℝ) * ((q.val : ℝ) / (Q : ℝ))) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold eTorusW270
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) * ((q.val : ℝ) / (Q : ℝ)) : ℝ) : ℂ) =
        ((2 * Real.pi * (m : ℝ) * ((q.val : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [← heq]
  set ζ : ℂ := eTorusW270 ((m : ℝ) / (Q : ℝ))
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1; dsimp [ζ, eTorusW270] at h1; rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hmul : (((m : ℝ) / (Q : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hpi_ne) Complex.I_ne_zero)
      linear_combination hk
    have hreal : (m : ℝ) / (Q : ℝ) = (k : ℝ) := by
      have h := congrArg Complex.re hmul; rwa [Complex.ofReal_re, Complex.intCast_re] at h
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    rw [div_eq_iff hQpos.ne'] at hreal
    exact hndvd ⟨k, by exact_mod_cast (by linarith : (m : ℝ) = (Q : ℝ) * (k : ℝ))⟩
  have hζ_pow : ζ ^ Q = 1 := by
    dsimp [ζ, eTorusW270]; rw [← Complex.exp_nat_mul]
    have hQc : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    have : (Q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) / (Q : ℝ) : ℝ) : ℂ)) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; field_simp [hQc]
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have hsum : ∑ q : Fin Q, eTorusW270 ((m : ℝ) * ((q.val : ℝ) / (Q : ℝ))) = ∑ q ∈ Finset.range Q, ζ ^ q := by
    rw [Fin.sum_univ_eq_sum_range (fun q : ℕ => eTorusW270 ((m : ℝ) * ((q : ℝ) / (Q : ℝ))))]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp [ζ, eTorusW270]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsum, geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div, Complex.zero_re]

/-- Exact `Q`-grid second-moment bound `solYPosMean S_max Q ≤ √(S_max / 8)` for all `Q > 2 * 3^S_max`. -/
private lemma solYPosMean_le_sqrt_w273 (S_max Q : ℕ) (hQ : 2 * 3 ^ S_max < Q) :
    0 ≤ solYPosMean S_max Q ∧ solYPosMean S_max Q ≤ Real.sqrt ((S_max : ℝ) / 8) := by
  have hQ_pos : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) hQ
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hnn : 0 ≤ solYPosMean S_max Q :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  refine ⟨hnn, ?_⟩
  -- Step 1: `∑_q solY S_max (q / Q) = 0`.
  have hmean0 : ∑ q : Fin Q, solY S_max ((q.val : ℝ) / (Q : ℝ)) = 0 := by
    unfold solY; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hs_lt : s < S_max := Finset.mem_range.mp hs
    have h3lt : 3 ^ s < Q := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (le_of_lt hs_lt)) (by omega)
    have hndvd : ¬ ((Q : ℤ) ∣ ((3 : ℤ) ^ s)) := by
      intro hd
      have h1 : Q ≤ 3 ^ s := Nat.le_of_dvd (by positivity) (Int.natCast_dvd_natCast.mp (by exact_mod_cast hd))
      omega
    simpa using cos_grid_sum_eq_zero_w273 Q hQ_pos ((3 : ℤ) ^ s) hndvd
  -- Step 2: `∑_q (solY S_max (q / Q))^2 = Q * S_max / 2`.
  have hL2 : (1 / (Q : ℝ)) * ∑ q : Fin Q, (solY S_max ((q.val : ℝ) / (Q : ℝ))) ^ 2 = (S_max : ℝ) / 2 := by
    have hexp : ∀ q : Fin Q, (solY S_max ((q.val : ℝ) / (Q : ℝ))) ^ 2 =
        ∑ s₁ ∈ Finset.range S_max, ∑ s₂ ∈ Finset.range S_max,
          (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * (((3 : ℤ) ^ s₁ + (3 : ℤ) ^ s₂ : ℤ) : ℝ) * ((q.val : ℝ) / (Q : ℝ))) +
            Real.cos (2 * Real.pi * (((3 : ℤ) ^ s₁ - (3 : ℤ) ^ s₂ : ℤ) : ℝ) * ((q.val : ℝ) / (Q : ℝ)))) := by
      intro q; unfold solY; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      have hprod : Real.cos (2 * Real.pi * (3 : ℝ) ^ s₁ * ((q.val : ℝ) / (Q : ℝ))) *
          Real.cos (2 * Real.pi * (3 : ℝ) ^ s₂ * ((q.val : ℝ) / (Q : ℝ))) =
          (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * (3 : ℝ) ^ s₁ * ((q.val : ℝ) / (Q : ℝ)) +
            2 * Real.pi * (3 : ℝ) ^ s₂ * ((q.val : ℝ) / (Q : ℝ))) +
          Real.cos (2 * Real.pi * (3 : ℝ) ^ s₁ * ((q.val : ℝ) / (Q : ℝ)) -
            2 * Real.pi * (3 : ℝ) ^ s₂ * ((q.val : ℝ) / (Q : ℝ)))) := by
        rw [Real.cos_add, Real.cos_sub]; ring
      have ha1 : 2 * Real.pi * (3 : ℝ) ^ s₁ * ((q.val : ℝ) / (Q : ℝ)) +
          2 * Real.pi * (3 : ℝ) ^ s₂ * ((q.val : ℝ) / (Q : ℝ)) =
          2 * Real.pi * (((3 : ℤ) ^ s₁ + (3 : ℤ) ^ s₂ : ℤ) : ℝ) * ((q.val : ℝ) / (Q : ℝ)) := by push_cast; ring
      have ha2 : 2 * Real.pi * (3 : ℝ) ^ s₁ * ((q.val : ℝ) / (Q : ℝ)) -
          2 * Real.pi * (3 : ℝ) ^ s₂ * ((q.val : ℝ) / (Q : ℝ)) =
          2 * Real.pi * (((3 : ℤ) ^ s₁ - (3 : ℤ) ^ s₂ : ℤ) : ℝ) * ((q.val : ℝ) / (Q : ℝ)) := by push_cast; ring
      rw [ha1, ha2] at hprod; linarith
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ s₁ ∈ Finset.range S_max,
        ∑ q : Fin Q, ∑ s₂ ∈ Finset.range S_max,
          (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * (((3 : ℤ) ^ s₁ + (3 : ℤ) ^ s₂ : ℤ) : ℝ) * ((q.val : ℝ) / (Q : ℝ))) +
            Real.cos (2 * Real.pi * (((3 : ℤ) ^ s₁ - (3 : ℤ) ^ s₂ : ℤ) : ℝ) * ((q.val : ℝ) / (Q : ℝ)))) =
        (Q : ℝ) / 2 := by
      intro s₁ hs₁; rw [Finset.sum_comm]
      have hs1_lt := Finset.mem_range.mp hs₁
      have hterm : ∀ s₂ ∈ Finset.range S_max,
          ∑ q : Fin Q, (1 / 2 : ℝ) *
            (Real.cos (2 * Real.pi * (((3 : ℤ) ^ s₁ + (3 : ℤ) ^ s₂ : ℤ) : ℝ) * ((q.val : ℝ) / (Q : ℝ))) +
             Real.cos (2 * Real.pi * (((3 : ℤ) ^ s₁ - (3 : ℤ) ^ s₂ : ℤ) : ℝ) * ((q.val : ℝ) / (Q : ℝ)))) =
          if s₂ = s₁ then (Q : ℝ) / 2 else 0 := by
        intro s₂ hs₂
        have hs2_lt := Finset.mem_range.mp hs₂
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        have hadd_ndvd : ¬ ((Q : ℤ) ∣ ((3 : ℤ) ^ s₁ + (3 : ℤ) ^ s₂)) := by
          intro hd
          have h1 : 3 ^ s₁ + 3 ^ s₂ < Q := by
            have ha := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) (le_of_lt hs1_lt)
            have hb := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) (le_of_lt hs2_lt)
            omega
          have h2 : Q ≤ 3 ^ s₁ + 3 ^ s₂ :=
            Nat.le_of_dvd (by positivity) (Int.natCast_dvd_natCast.mp (by exact_mod_cast hd))
          omega
        rw [cos_grid_sum_eq_zero_w273 Q hQ_pos _ hadd_ndvd, zero_add]
        by_cases heq : s₂ = s₁
        · subst heq; simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_mul, Real.cos_zero,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
        · rw [ite_eq_right heq]
          have hsub_ndvd : ¬ ((Q : ℤ) ∣ ((3 : ℤ) ^ s₁ - (3 : ℤ) ^ s₂)) := by
            intro hd
            have hne0 : ((3 : ℤ) ^ s₁ - (3 : ℤ) ^ s₂) ≠ 0 := by
              intro h0; exact heq ((Nat.pow_right_injective (by norm_num : 2 ≤ 3)) (by exact_mod_cast (sub_eq_zero.mp h0).symm))
            have habs_lt : ((3 : ℤ) ^ s₁ - (3 : ℤ) ^ s₂).natAbs < Q := by
              have ha := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) (le_of_lt hs1_lt)
              have hb := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) (le_of_lt hs2_lt)
              have hle_sum : ((3 : ℤ) ^ s₁ - (3 : ℤ) ^ s₂).natAbs ≤ 3 ^ s₁ + 3 ^ s₂ := by
                rcases le_total (3 ^ s₂) (3 ^ s₁) with h | h
                · have h1 : (3 : ℤ) ^ s₁ - (3 : ℤ) ^ s₂ = ((3 ^ s₁ - 3 ^ s₂ : ℕ) : ℤ) := by
                    rw [Nat.cast_sub h]; push_cast; rfl
                  rw [h1, Int.natAbs_natCast]
                  exact le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
                · have h1 : (3 : ℤ) ^ s₁ - (3 : ℤ) ^ s₂ = -((3 ^ s₂ - 3 ^ s₁ : ℕ) : ℤ) := by
                    rw [Nat.cast_sub h]; push_cast; ring
                  rw [h1, Int.natAbs_neg, Int.natAbs_natCast]
                  exact le_trans (Nat.sub_le _ _) (Nat.le_add_left _ _)
              omega
            have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) (Int.natCast_dvd.mp hd)
            omega
          rw [cos_grid_sum_eq_zero_w273 Q hQ_pos _ hsub_ndvd, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hs₁]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hQR_pos.ne']
  -- Step 3: `2 * solYPos = solY + |solY|`, so `solYPosMean = (1/2) * E[|Y|] ≤ (1/2) * √(E[Y^2]) = √(S_max / 8)`!
  have h2ypos : 2 * solYPosMean S_max Q = (1 / (Q : ℝ)) * ∑ q : Fin Q, |solY S_max ((q.val : ℝ) / (Q : ℝ))| := by
    unfold solYPosMean solYPos
    have hpt : ∀ x : ℝ, 2 * max x 0 = x + |x| := fun x => by
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    calc 2 * ((1 / (Q : ℝ)) * ∑ q : Fin Q, max (solY S_max ((q.val : ℝ) / (Q : ℝ))) 0)
        = (1 / (Q : ℝ)) * ∑ q : Fin Q, 2 * max (solY S_max ((q.val : ℝ) / (Q : ℝ))) 0 := by
          rw [← mul_assoc, mul_comm 2, mul_assoc, Finset.mul_sum]
      _ = (1 / (Q : ℝ)) * ∑ q : Fin Q, (solY S_max ((q.val : ℝ) / (Q : ℝ)) + |solY S_max ((q.val : ℝ) / (Q : ℝ))|) := by
          congr 1; exact Finset.sum_congr rfl fun q _ => hpt _
      _ = (1 / (Q : ℝ)) * ∑ q : Fin Q, |solY S_max ((q.val : ℝ) / (Q : ℝ))| := by
          rw [Finset.sum_add_distrib, hmean0, zero_add]
  have hcs : (∑ q : Fin Q, |solY S_max ((q.val : ℝ) / (Q : ℝ))|) ^ 2 ≤
      (Q : ℝ) * ∑ q : Fin Q, (solY S_max ((q.val : ℝ) / (Q : ℝ))) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin Q))
      (fun _ => (1 : ℝ)) (fun q => |solY S_max ((q.val : ℝ) / (Q : ℝ))|)
    simpa [sq_abs] using h
  have hsq_le : (solYPosMean S_max Q) ^ 2 ≤ (S_max : ℝ) / 8 := by
    have h1 : (2 * solYPosMean S_max Q) ^ 2 ≤ (S_max : ℝ) / 2 := by
      rw [h2ypos, mul_pow, one_div_pow, one_div, ← hL2]
      calc ((Q : ℝ) ^ 2)⁻¹ * (∑ q : Fin Q, |solY S_max ((q.val : ℝ) / (Q : ℝ))|) ^ 2
          ≤ ((Q : ℝ) ^ 2)⁻¹ * ((Q : ℝ) * ∑ q : Fin Q, (solY S_max ((q.val : ℝ) / (Q : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (1 / (Q : ℝ)) * ∑ q : Fin Q, (solY S_max ((q.val : ℝ) / (Q : ℝ))) ^ 2 := by
            field_simp [hQR_pos.ne']
    linarith
  calc solYPosMean S_max Q = Real.sqrt ((solYPosMean S_max Q) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((S_max : ℝ) / 8) := Real.sqrt_le_sqrt hsq_le

/-- Hermitian quadratic-form norm bound implies exact Euclidean operator-norm bound (10-line
parallelogram-law proof, zero spectral decomposition!). -/
private lemma hermitian_opnorm_of_quad_bound_w273 {W : ℕ} (H : Matrix (Fin W) (Fin W) ℂ)
    (hHerm : H.IsHermitian) {c : ℝ} (_hc : 0 ≤ c)
    (hquad : ∀ w : Fin W → ℂ, |(star w ⬝ᵥ (H *ᵥ w)).re| ≤ c * ∑ i : Fin W, Complex.normSq (w i)) :
    ∀ v : Fin W → ℂ, ∑ i : Fin W, Complex.normSq ((H *ᵥ v) i) ≤ c ^ 2 * ∑ i : Fin W, Complex.normSq (v i) := by
  intro v
  set u : Fin W → ℂ := H *ᵥ v
  set nv2 : ℝ := ∑ i : Fin W, Complex.normSq (v i)
  set nu2 : ℝ := ∑ i : Fin W, Complex.normSq (u i)
  have hnv2 : 0 ≤ nv2 := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hnu2 : 0 ≤ nu2 := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  by_cases hnu0 : nu2 = 0
  · rw [hnu0]; positivity
  · have hnu_pos : 0 < nu2 := lt_of_le_of_ne hnu2 (Ne.symm hnu0)
    have hnv_pos : 0 < nv2 := by
      by_contra h0
      have hnv0 : nv2 = 0 := le_antisymm (not_lt.mp h0) hnv2
      have hv0 : v = 0 := funext fun i => Complex.normSq_eq_zero.mp
        (le_antisymm (le_trans (Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)) hnv0.le)
          (Complex.normSq_nonneg _))
      have hu0 : u = 0 := by dsimp [u]; rw [hv0, Matrix.mulVec_zero]
      have : nu2 = 0 := by dsimp [nu2]; simp [hu0]
      exact hnu0 this
    set t : ℝ := Real.sqrt (nu2 / nv2)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hnu_pos hnv_pos)
    have ht2 : t ^ 2 * nv2 = nu2 := by
      dsimp only [t]; rw [Real.sq_sqrt (div_nonneg hnu2 hnv2)]; field_simp [hnv_pos.ne']
    let wp : Fin W → ℂ := fun i => (t : ℂ) * v i + u i
    let wm : Fin W → ℂ := fun i => (t : ℂ) * v i - u i
    -- Hermitian symmetry: `star v ⬝ᵥ (H *ᵥ u) = star u ⬝ᵥ u = nu2` and `star u ⬝ᵥ (H *ᵥ v) = nu2`!
    have hsym_vu : star v ⬝ᵥ (H *ᵥ u) = (nu2 : ℂ) := by
      have h1 : star v ⬝ᵥ (H *ᵥ u) = (star v ᵥ* H) ⬝ᵥ u := Matrix.dotProduct_mulVec (star v) H u
      have h2 : star v ᵥ* H = star (H *ᵥ v) := by
        ext j; simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun i _ => ?_
        have hij : star (H j i) = H i j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHerm.eq i) j
        rw [hij, mul_comm]
      rw [h1, h2]
      dsimp only [u, nu2, dotProduct]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
    have hsym_uv : star u ⬝ᵥ (H *ᵥ v) = (nu2 : ℂ) := by
      dsimp only [u, nu2, dotProduct]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
    have hdiff_q : (star wp ⬝ᵥ (H *ᵥ wp)).re - (star wm ⬝ᵥ (H *ᵥ wm)).re = 4 * t * nu2 := by
      have hHp : H *ᵥ wp = (t : ℂ) • (H *ᵥ v) + H *ᵥ u := by
        have hwp : wp = (t : ℂ) • v + u := rfl
        rw [hwp, Matrix.mulVec_add, Matrix.mulVec_smul]
      have hHm : H *ᵥ wm = (t : ℂ) • (H *ᵥ v) - H *ᵥ u := by
        have hwm : wm = (t : ℂ) • v - u := rfl
        rw [hwm, Matrix.mulVec_sub, Matrix.mulVec_smul]
      have hsp : star wp = (t : ℂ) • star v + star u := by
        ext i; simp [wp, Pi.star_apply]
      have hsm : star wm = (t : ℂ) • star v - star u := by
        ext i; simp [wm, Pi.star_apply]
      have hsub_C : star wp ⬝ᵥ (H *ᵥ wp) - star wm ⬝ᵥ (H *ᵥ wm) =
          2 * (t : ℂ) * (star v ⬝ᵥ (H *ᵥ u) + star u ⬝ᵥ (H *ᵥ v)) := by
        rw [hHp, hHm, hsp, hsm, add_dotProduct, dotProduct_add, dotProduct_add,
          sub_dotProduct, dotProduct_sub, dotProduct_sub,
          smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hsym_vu, hsym_uv] at hsub_C
      have hre := congrArg Complex.re hsub_C
      rw [Complex.sub_re] at hre
      rw [hre]; simp; ring
    have hpar : (∑ i : Fin W, Complex.normSq (wp i)) + (∑ i : Fin W, Complex.normSq (wm i)) =
        2 * t ^ 2 * nv2 + 2 * nu2 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ i : Fin W, Complex.normSq (wp i) + Complex.normSq (wm i) =
          2 * t ^ 2 * Complex.normSq (v i) + 2 * Complex.normSq (u i) := fun i => by
        dsimp [wp, wm]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have hq1 := hquad wp; have hq2 := hquad wm
    have hle1 : (star wp ⬝ᵥ (H *ᵥ wp)).re - (star wm ⬝ᵥ (H *ᵥ wm)).re ≤
        |(star wp ⬝ᵥ (H *ᵥ wp)).re| + |(star wm ⬝ᵥ (H *ᵥ wm)).re| := by
      linarith [le_abs_self (star wp ⬝ᵥ (H *ᵥ wp)).re, neg_le_abs (star wm ⬝ᵥ (H *ᵥ wm)).re]
    have h4t : 4 * t * nu2 ≤ 4 * c * nu2 := by
      calc 4 * t * nu2 = (star wp ⬝ᵥ (H *ᵥ wp)).re - (star wm ⬝ᵥ (H *ᵥ wm)).re := hdiff_q.symm
        _ ≤ |(star wp ⬝ᵥ (H *ᵥ wp)).re| + |(star wm ⬝ᵥ (H *ᵥ wm)).re| := hle1
        _ ≤ c * (∑ i : Fin W, Complex.normSq (wp i)) + c * (∑ i : Fin W, Complex.normSq (wm i)) :=
            add_le_add hq1 hq2
        _ = c * (2 * t ^ 2 * nv2 + 2 * nu2) := by rw [← mul_add, hpar]
        _ = 4 * c * nu2 := by rw [show c * (2 * t ^ 2 * nv2 + 2 * nu2) = c * (2 * (t ^ 2 * nv2) + 2 * nu2) by ring, ht2]; ring
    have ht_le_c : t ≤ c := by nlinarith
    have ht2_le : t ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le_c 2
    nlinarith

/-- **Pillar 3, Theorem 8 (`theorem_sol_deterministic_D_clip_opnorm_kill`).**
1-Line Deterministic Operator-Norm Kill of the Coherent Clipping Defect `D_clip(θ₀)` on `SOL`
(Wave 272D Theorem 2A):
Given ANY `W, L, Q : ℕ` (`2 * 3^(W + L) < Q`) and ANY Hermitian matrix-valued functions
`A, A_tilde : ℝ → Matrix (Fin W) (Fin W) ℂ` satisfying:
- Spectral truncation Loewner sandwich `0 ⪯ A_tilde φ ⪯ A φ`, and
- Exact `2^L`-fiber resolution of the identity `(1 / 2^L) ∑_{r : Fin (2^L)} A((θ₀ + r) / 2^L) = I_W`,
defining `Ybar := solYPosMean (W + L) Q`, the exact peak–bulk matrix operators:
- `C_full θ₀ := (1 / 2^L) ∑_r Y_+(θ_r) A_tilde(θ_r)`
- `E_clip θ₀ := (Ybar / 2^L) ∑_r (A(θ_r) - A_tilde(θ_r))`
- `C_bulk θ₀ := (1 / 2^L) ∑_r (Y_+(θ_r) - Ybar) A_tilde(θ_r)`
- `E_clip_bar := (1 / Q) ∑_q E_clip(q / Q)` and `D_clip θ₀ := -(E_clip θ₀ - E_clip_bar)`:
Then for **EVERY** `θ₀ : ℝ` and **EVERY** `v : Fin W → ℂ`:
1. Exact algebraic decomposition `C_full θ₀ = (Ybar : ℂ) • 1 - E_clip θ₀ + C_bulk θ₀`;
2. Exact deterministic Loewner sandwich `0 ≤ Re⟨v, E_clip θ₀ v⟩ ≤ Ybar · ‖v‖₂²`;
3. Exact `Ybar` ceiling `Ybar ≤ √((W + L) / 8)`;
4. Exact deterministic Euclidean operator-norm kill
   `∑ i, ‖(D_clip θ₀ *ᵥ v) i‖² ≤ ((W + L) / 8) * ∑ i, ‖v i‖²` (i.e. `‖D_clip(θ₀)‖_op ≤ √((W + L) / 8)`)! -/
theorem theorem_sol_deterministic_D_clip_opnorm_kill
    (W L Q : ℕ) (hQ : 2 * 3 ^ (W + L) < Q)
    (A A_tilde : ℝ → Matrix (Fin W) (Fin W) ℂ)
    (hA_herm : ∀ φ : ℝ, (A φ).IsHermitian)
    (hAt_herm : ∀ φ : ℝ, (A_tilde φ).IsHermitian)
    (hAt_lo : ∀ (φ : ℝ) (v : Fin W → ℂ), 0 ≤ (star v ⬝ᵥ (A_tilde φ *ᵥ v)).re)
    (hAt_hi : ∀ (φ : ℝ) (v : Fin W → ℂ), (star v ⬝ᵥ (A_tilde φ *ᵥ v)).re ≤ (star v ⬝ᵥ (A φ *ᵥ v)).re)
    (hres : ∀ θ₀ : ℝ, ((1 / (2 ^ L : ℝ) : ℝ) : ℂ) •
      ∑ r : Fin (2 ^ L), A ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) = 1) :
    let Ybar : ℝ := solYPosMean (W + L) Q
    let C_full : ℝ → Matrix (Fin W) (Fin W) ℂ := fun θ₀ =>
      ((1 / (2 ^ L : ℝ) : ℝ) : ℂ) • ∑ r : Fin (2 ^ L),
        ((solYPos (W + L) ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) : ℝ) : ℂ) •
          A_tilde ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ))
    let E_clip : ℝ → Matrix (Fin W) (Fin W) ℂ := fun θ₀ =>
      ((Ybar / (2 ^ L : ℝ) : ℝ) : ℂ) • ∑ r : Fin (2 ^ L),
        (A ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) - A_tilde ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)))
    let C_bulk : ℝ → Matrix (Fin W) (Fin W) ℂ := fun θ₀ =>
      ((1 / (2 ^ L : ℝ) : ℝ) : ℂ) • ∑ r : Fin (2 ^ L),
        (((solYPos (W + L) ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) - Ybar : ℝ) : ℝ) : ℂ) •
          A_tilde ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ))
    let E_clip_bar : Matrix (Fin W) (Fin W) ℂ :=
      ((1 / (Q : ℝ) : ℝ) : ℂ) • ∑ q : Fin Q, E_clip ((q.val : ℝ) / (Q : ℝ))
    let D_clip : ℝ → Matrix (Fin W) (Fin W) ℂ := fun θ₀ => -(E_clip θ₀ - E_clip_bar)
    Ybar ≤ Real.sqrt (((W + L : ℕ) : ℝ) / 8) ∧
    (∀ θ₀ : ℝ, C_full θ₀ = (Ybar : ℂ) • (1 : Matrix (Fin W) (Fin W) ℂ) - E_clip θ₀ + C_bulk θ₀) ∧
    (∀ (θ₀ : ℝ) (v : Fin W → ℂ),
      0 ≤ (star v ⬝ᵥ (E_clip θ₀ *ᵥ v)).re ∧
      (star v ⬝ᵥ (E_clip θ₀ *ᵥ v)).re ≤ Ybar * ∑ i : Fin W, Complex.normSq (v i)) ∧
    (∀ (θ₀ : ℝ) (v : Fin W → ℂ),
      ∑ i : Fin W, Complex.normSq ((D_clip θ₀ *ᵥ v) i) ≤
        (((W + L : ℕ) : ℝ) / 8) * ∑ i : Fin W, Complex.normSq (v i)) := by
  intro Ybar C_full E_clip C_bulk E_clip_bar D_clip
  have hQ_pos : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) hQ
  have ⟨hYbar_nn, hYbar_le⟩ := solYPosMean_le_sqrt_w273 (W + L) Q hQ
  -- 1. Exact algebraic decomposition!
  have hdecomp : ∀ θ₀ : ℝ, C_full θ₀ = (Ybar : ℂ) • (1 : Matrix (Fin W) (Fin W) ℂ) - E_clip θ₀ + C_bulk θ₀ := by
    intro θ₀
    have hY1 : (Ybar : ℂ) • (1 : Matrix (Fin W) (Fin W) ℂ) =
        ((Ybar / (2 ^ L : ℝ) : ℝ) : ℂ) • ∑ r : Fin (2 ^ L), A ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) := by
      rw [← hres θ₀, smul_smul]; congr 1; push_cast; ring
    rw [hY1]
    dsimp only [C_full, E_clip, C_bulk]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsub : ∑ r : Fin (2 ^ L),
          (A ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) i j -
            (A ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) i j - A_tilde ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) i j)) =
        ∑ r : Fin (2 ^ L), A_tilde ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) i j :=
      Finset.sum_congr rfl fun r _ => by ring
    rw [hsub]
    have hpull : ((Ybar / (2 ^ L : ℝ) : ℝ) : ℂ) * ∑ r : Fin (2 ^ L), A_tilde ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) i j =
        ((1 / (2 ^ L : ℝ) : ℝ) : ℂ) * ∑ r : Fin (2 ^ L), (Ybar : ℂ) * A_tilde ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) i j := by
      rw [← Finset.mul_sum, ← mul_assoc]; congr 1; push_cast; ring
    rw [hpull, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun r _ => ?_; push_cast; ring
  -- 2. Exact Loewner sandwich `0 ≤ Re⟨v, E_clip θ₀ v⟩ ≤ Ybar * ‖v‖²`!
  have hEclip_quad : ∀ (θ₀ : ℝ) (v : Fin W → ℂ),
      0 ≤ (star v ⬝ᵥ (E_clip θ₀ *ᵥ v)).re ∧
      (star v ⬝ᵥ (E_clip θ₀ *ᵥ v)).re ≤ Ybar * ∑ i : Fin W, Complex.normSq (v i) := by
    intro θ₀ v
    have hquad_eq : (star v ⬝ᵥ (E_clip θ₀ *ᵥ v)).re =
        (Ybar / (2 ^ L : ℝ)) * ∑ r : Fin (2 ^ L),
          ((star v ⬝ᵥ (A ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) *ᵥ v)).re -
           (star v ⬝ᵥ (A_tilde ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) *ᵥ v)).re) := by
      dsimp only [E_clip]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      have hsum_mv : (∑ r : Fin (2 ^ L), (A ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) -
            A_tilde ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)))) *ᵥ v =
          ∑ r : Fin (2 ^ L), (A ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) *ᵥ v -
            A_tilde ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) *ᵥ v) := by
        ext i; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.sub_apply,
          Finset.sum_apply, Pi.sub_apply]
        simp_rw [Finset.sum_mul, sub_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_sub_distrib _ _
      rw [hsum_mv, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [dotProduct_sub, Complex.sub_re]
    have hres_quad : (1 / (2 ^ L : ℝ)) * ∑ r : Fin (2 ^ L),
          (star v ⬝ᵥ (A ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) *ᵥ v)).re =
        ∑ i : Fin W, Complex.normSq (v i) := by
      have h1 := congrArg (fun M : Matrix (Fin W) (Fin W) ℂ => (star v ⬝ᵥ (M *ᵥ v)).re) (hres θ₀)
      rw [Matrix.one_mulVec] at h1
      have hrhs : (star v ⬝ᵥ v).re = ∑ i : Fin W, Complex.normSq (v i) := by
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
          Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrhs] at h1
      rw [← h1, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      have hsum_mv : (∑ r : Fin (2 ^ L), A ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ))) *ᵥ v =
          ∑ r : Fin (2 ^ L), A ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) *ᵥ v := by
        ext i; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply]
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      rw [hsum_mv, dotProduct_sum, Complex.re_sum]
    rw [hquad_eq]; constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ =>
        sub_nonneg.mpr (hAt_hi ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) v))
    · have hle : ∑ r : Fin (2 ^ L),
            ((star v ⬝ᵥ (A ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) *ᵥ v)).re -
             (star v ⬝ᵥ (A_tilde ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) *ᵥ v)).re) ≤
          ∑ r : Fin (2 ^ L), (star v ⬝ᵥ (A ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) *ᵥ v)).re :=
        Finset.sum_le_sum fun r _ => by linarith [hAt_lo ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) v]
      calc (Ybar / (2 ^ L : ℝ)) * _
          ≤ (Ybar / (2 ^ L : ℝ)) * ∑ r : Fin (2 ^ L),
              (star v ⬝ᵥ (A ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) *ᵥ v)).re :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = Ybar * ((1 / (2 ^ L : ℝ)) * ∑ r : Fin (2 ^ L),
              (star v ⬝ᵥ (A ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) *ᵥ v)).re) := by ring
        _ = Ybar * ∑ i : Fin W, Complex.normSq (v i) := by rw [hres_quad]
  -- 3. `D_clip θ₀` is Hermitian with `|Re⟨w, D_clip θ₀ w⟩| ≤ Ybar * ‖w‖²`, hence `‖D_clip v‖² ≤ ((W+L)/8) ‖v‖²`!
  have hEclip_herm : ∀ θ₀ : ℝ, (E_clip θ₀).IsHermitian := by
    intro θ₀; dsimp only [E_clip]
    have hsum_h : (∑ r : Fin (2 ^ L), (A ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)) -
        A_tilde ((θ₀ + (r.val : ℝ)) / (2 ^ L : ℝ)))).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun r _ => by
        rw [Matrix.conjTranspose_sub, (hA_herm _).eq, (hAt_herm _).eq]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hsum_h.eq]
  have hDclip_herm : ∀ θ₀ : ℝ, (D_clip θ₀).IsHermitian := by
    intro θ₀; dsimp only [D_clip, E_clip_bar]
    have hbar_h : (((1 / (Q : ℝ) : ℝ) : ℂ) • ∑ q : Fin Q, E_clip ((q.val : ℝ) / (Q : ℝ))).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_sum]
      congr 1; exact Finset.sum_congr rfl fun q _ => (hEclip_herm _).eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Matrix.conjTranspose_sub, (hEclip_herm θ₀).eq, hbar_h.eq]
  have hDclip_quad : ∀ (θ₀ : ℝ) (w : Fin W → ℂ),
      |(star w ⬝ᵥ (D_clip θ₀ *ᵥ w)).re| ≤ Ybar * ∑ i : Fin W, Complex.normSq (w i) := by
    intro θ₀ w
    have hbar_quad : 0 ≤ (star w ⬝ᵥ (E_clip_bar *ᵥ w)).re ∧
        (star w ⬝ᵥ (E_clip_bar *ᵥ w)).re ≤ Ybar * ∑ i : Fin W, Complex.normSq (w i) := by
      have heq_bar : (star w ⬝ᵥ (E_clip_bar *ᵥ w)).re =
          (1 / (Q : ℝ)) * ∑ q : Fin Q, (star w ⬝ᵥ (E_clip ((q.val : ℝ) / (Q : ℝ)) *ᵥ w)).re := by
        dsimp only [E_clip_bar]
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        congr 1
        have hsum_mv : (∑ q : Fin Q, E_clip ((q.val : ℝ) / (Q : ℝ))) *ᵥ w =
            ∑ q : Fin Q, E_clip ((q.val : ℝ) / (Q : ℝ)) *ᵥ w := by
          ext i; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply]
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
        rw [hsum_mv, dotProduct_sum, Complex.re_sum]
      rw [heq_bar]; constructor
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => (hEclip_quad _ w).1)
      · calc _ ≤ (1 / (Q : ℝ)) * ∑ _q : Fin Q, (Ybar * ∑ i : Fin W, Complex.normSq (w i)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => (hEclip_quad _ w).2) (by positivity)
          _ = Ybar * ∑ i : Fin W, Complex.normSq (w i) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                one_div_mul_cancel (by positivity : (Q : ℝ) ≠ 0), one_mul]
    have hD_re : (star w ⬝ᵥ (D_clip θ₀ *ᵥ w)).re =
        (star w ⬝ᵥ (E_clip_bar *ᵥ w)).re - (star w ⬝ᵥ (E_clip θ₀ *ᵥ w)).re := by
      dsimp only [D_clip]
      rw [Matrix.neg_mulVec, Matrix.sub_mulVec, dotProduct_neg, dotProduct_sub, Complex.neg_re, Complex.sub_re]
      ring
    rw [hD_re, abs_le]
    have h1 := hEclip_quad θ₀ w
    constructor <;> linarith [hbar_quad.1, hbar_quad.2, h1.1, h1.2]
  refine ⟨hYbar_le, hdecomp, hEclip_quad, fun θ₀ v => ?_⟩
  have hop := hermitian_opnorm_of_quad_bound_w273 (D_clip θ₀) (hDclip_herm θ₀) hYbar_nn (hDclip_quad θ₀) v
  have hY2_le : Ybar ^ 2 ≤ ((W + L : ℕ) : ℝ) / 8 := by
    calc Ybar ^ 2 ≤ (Real.sqrt (((W + L : ℕ) : ℝ) / 8)) ^ 2 := pow_le_pow_left₀ hYbar_nn hYbar_le 2
      _ = ((W + L : ℕ) : ℝ) / 8 := Real.sq_sqrt (by positivity)
  exact le_trans hop (mul_le_mul_of_nonneg_right hY2_le (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))

/-! ### Theorem 9: Exact 4-Line Pointwise 2-Step `3`-Adic Phase-Mismatch Contraction (Wave 272D Theorem 1B) -/

private lemma solVec_zero_coord_w273 (k : ℕ) (ψ : ℝ) :
    solVec k ψ ⟨0, Nat.zero_lt_succ k⟩ = (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ k := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    simp only [solVec, solStepU, Nat.zero_lt_succ, ↓reduceDIte, lt_self_iff_false, add_zero, pow_succ']
    congr 1; exact ih (2 * ψ)

private lemma solDensity_pos_w273 (k : ℕ) (ψ : ℝ) : 0 < solDensity k ψ := by
  unfold solDensity
  have h0_pos : 0 < Complex.normSq (solVec k ψ ⟨0, Nat.zero_lt_succ k⟩) := by
    rw [solVec_zero_coord_w273, map_pow, Complex.normSq_ofReal]
    have h2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [h2]; positivity
  exact lt_of_lt_of_le h0_pos
    (Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1))))

private lemma solVec_half_shift_w273 (k : ℕ) (ψ : ℝ) (b : ℕ) (hb : b = 0 ∨ b = 1) (s : Fin (k + 2)) :
    let σ : ℝ := if b = 0 then 1 else -1
    solVec (k + 1) ((ψ + (b : ℝ)) / 2) s =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if h : s.val < k + 1 then solVec k ψ ⟨s.val, h⟩ else 0) +
         (σ : ℂ) * (if h : 0 < s.val then
            eTorusW270 (-((3 : ℝ) ^ (s.val - 1)) * (ψ / 2)) * solVec k ψ ⟨s.val - 1, by omega⟩
          else 0)) := by
  intro σ
  have hadd1 : ∀ (m : ℕ) (φ : ℝ), solVec m (φ + 1) = solVec m φ := by
    intro m; induction m with
    | zero => intro φ; rfl
    | succ m ihm =>
      intro φ
      have hrec : solVec m (2 * (φ + 1)) = solVec m (2 * φ) := by
        rw [show 2 * (φ + 1) = (2 * φ + 1) + 1 by ring, ihm, ihm]
      rw [solVec, solVec, hrec]; ext j; dsimp only [solStepU]
      refine congrArg (((1 / Real.sqrt 2 : ℝ) : ℂ) * ·) (congrArg (_ + ·) ?_)
      by_cases h0 : 0 < j.val
      · simp only [h0, ↓reduceDIte]
        set k_int : ℤ := -(3 ^ (j.val - 1) : ℕ)
        have harg : -((3 : ℝ) ^ (j.val - 1)) * (φ + 1) =
            -((3 : ℝ) ^ (j.val - 1)) * φ + (k_int : ℝ) := by dsimp [k_int]; push_cast; ring
        rw [harg]
        unfold eTorusW270
        rw [show 2 * (Real.pi : ℂ) * Complex.I *
            ((-((3 : ℝ) ^ (j.val - 1)) * φ + (k_int : ℝ) : ℝ) : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * ((-((3 : ℝ) ^ (j.val - 1)) * φ : ℝ) : ℂ) +
            ((k_int : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      · simp [h0]
  rcases hb with rfl | rfl
  · simp only [Nat.cast_zero, add_zero, ↓reduceIte, Complex.ofReal_one, one_mul, σ, solVec, solStepU,
      show 2 * (ψ / 2) = ψ by ring]
  · simp only [Nat.cast_one, one_ne_zero, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, σ,
      solVec, solStepU, show 2 * ((ψ + 1) / 2) = ψ + 1 by ring, hadd1]
    congr 1
    by_cases h0 : 0 < s.val
    · simp only [h0, ↓reduceDIte]
      have hodd : Odd (3 ^ (s.val - 1)) := Odd.pow ⟨1, by norm_num⟩
      rcases hodd with ⟨m, hm⟩
      set m_int : ℤ := -(m : ℤ)
      have harg : -((3 : ℝ) ^ (s.val - 1)) * ((ψ + 1) / 2) =
          -((3 : ℝ) ^ (s.val - 1)) * (ψ / 2) + (-(1 / 2 : ℝ) + (m_int : ℝ)) := by
        have hmR : ((3 : ℝ) ^ (s.val - 1)) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
        rw [hmR]; dsimp [m_int]; push_cast; ring
      have he : eTorusW270 (-((3 : ℝ) ^ (s.val - 1)) * ((ψ + 1) / 2)) =
          -eTorusW270 (-((3 : ℝ) ^ (s.val - 1)) * (ψ / 2)) := by
        rw [harg]; unfold eTorusW270
        rw [show 2 * (Real.pi : ℂ) * Complex.I *
            ((-((3 : ℝ) ^ (s.val - 1)) * (ψ / 2) + (-(1 / 2 : ℝ) + (m_int : ℝ)) : ℝ) : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * ((-((3 : ℝ) ^ (s.val - 1)) * (ψ / 2) : ℝ) : ℂ) +
            (-((Real.pi : ℂ) * Complex.I) + ((m_int : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) by push_cast; ring,
          Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I,
          Complex.exp_int_mul_two_pi_mul_I]
        ring
      rw [he]; ring
    · simp [h0]

/-- Euclidean `L²` triangle inequality on `Fin N → ℂ` (5-line Cauchy–Schwarz proof). -/
private lemma l2_triangle_fin_complex_w273 {N : ℕ} (x y : Fin N → ℂ) :
    Real.sqrt (∑ i : Fin N, Complex.normSq (x i + y i)) ≤
      Real.sqrt (∑ i : Fin N, Complex.normSq (x i)) + Real.sqrt (∑ i : Fin N, Complex.normSq (y i)) := by
  set nx : ℝ := Real.sqrt (∑ i : Fin N, Complex.normSq (x i))
  set ny : ℝ := Real.sqrt (∑ i : Fin N, Complex.normSq (y i))
  have hnx : 0 ≤ nx := Real.sqrt_nonneg _
  have hny : 0 ≤ ny := Real.sqrt_nonneg _
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  have hnx2 : nx ^ 2 = ∑ i : Fin N, Complex.normSq (x i) :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  have hny2 : ny ^ 2 = ∑ i : Fin N, Complex.normSq (y i) :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  have hexp : ∑ i : Fin N, Complex.normSq (x i + y i) =
      (∑ i : Fin N, Complex.normSq (x i)) + (∑ i : Fin N, Complex.normSq (y i)) +
      2 * ∑ i : Fin N, (star (x i) * y i).re := by
    have hpt : ∀ i : Fin N, Complex.normSq (x i + y i) =
        Complex.normSq (x i) + Complex.normSq (y i) + 2 * (star (x i) * y i).re := fun i => by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs : ∑ i : Fin N, (star (x i) * y i).re ≤ nx * ny := by
    have h1 : ∑ i : Fin N, (star (x i) * y i).re ≤ ∑ i : Fin N, ‖x i‖ * ‖y i‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc (star (x i) * y i).re ≤ ‖star (x i) * y i‖ := Complex.re_le_norm _
        _ = ‖x i‖ * ‖y i‖ := by rw [norm_mul, Complex.star_def, Complex.norm_conj]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun i => ‖x i‖) (fun i => ‖y i‖)
    have hsq_x : ∑ i : Fin N, ‖x i‖ ^ 2 = nx ^ 2 := by
      rw [hnx2]; exact Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_norm_sq _).symm
    have hsq_y : ∑ i : Fin N, ‖y i‖ ^ 2 = ny ^ 2 := by
      rw [hny2]; exact Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_norm_sq _).symm
    rw [hsq_x, hsq_y] at h2
    have h3 : ∑ i : Fin N, ‖x i‖ * ‖y i‖ ≤ nx * ny := by
      have hnn : 0 ≤ ∑ i : Fin N, ‖x i‖ * ‖y i‖ := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsq_le : (∑ i : Fin N, ‖x i‖ * ‖y i‖) ^ 2 ≤ (nx * ny) ^ 2 := by rw [mul_pow]; exact h2
      nlinarith [mul_nonneg hnx hny]
    exact le_trans h1 h3
  rw [hexp, ← hnx2, ← hny2]; nlinarith

/-- **Pillar 3, Theorem 9 (`theorem_sol_two_step_3adic_phase_mismatch_contraction`).**
Exact 4-Line Pointwise 2-Step `3`-Adic Phase-Mismatch Contraction Inequality (Wave 272D Theorem 1B):
For EVERY `k : ℕ` and EVERY `ψ : ℝ`, letting:
- `p s := Complex.normSq (solVec k ψ s) / solDensity k ψ`,
- `r₀ := solDriftR k ψ`, `δ₀ := 1 - |r₀|`, `b_dom := if 0 ≤ r₀ then 0 else 1`,
- `ψ₁ := (ψ + b_dom) / 2`, `r₁ := solDriftR (k + 1) ψ₁`, `δ₁ := 1 - |r₁|`,
- `α := (ψ - b_dom) / 4`:
Then:
`min (∑ s, p s * 4 * sin²(π * 3^s * α)) (∑ s, p s * 4 * sin²(π * (3^s * α + 1 / 2))) ≤ (2 √δ₀ + √(2 δ₁))² ≤ 6 * (δ₀ + δ₁)`! -/
theorem theorem_sol_two_step_3adic_phase_mismatch_contraction (k : ℕ) (ψ : ℝ) :
    let p : Fin (k + 1) → ℝ := fun s => Complex.normSq (solVec k ψ s) / solDensity k ψ
    let r₀ : ℝ := solDriftR k ψ
    let δ₀ : ℝ := 1 - |r₀|
    let b_dom : ℕ := if 0 ≤ r₀ then 0 else 1
    let ψ₁ : ℝ := (ψ + (b_dom : ℝ)) / 2
    let r₁ : ℝ := solDriftR (k + 1) ψ₁
    let δ₁ : ℝ := 1 - |r₁|
    let α : ℝ := (ψ - (b_dom : ℝ)) / 4
    min
      (∑ s : Fin (k + 1), p s * (4 * (Real.sin (Real.pi * ((3 : ℝ) ^ s.val * α))) ^ 2))
      (∑ s : Fin (k + 1), p s * (4 * (Real.sin (Real.pi * ((3 : ℝ) ^ s.val * α + 1 / 2))) ^ 2)) ≤
      (2 * Real.sqrt δ₀ + Real.sqrt (2 * δ₁)) ^ 2 ∧
    (2 * Real.sqrt δ₀ + Real.sqrt (2 * δ₁)) ^ 2 ≤ 6 * (δ₀ + δ₁) := by
  intro p r₀ δ₀ b_dom ψ₁ r₁ δ₁ α
  have hf0_pos : 0 < solDensity k ψ := solDensity_pos_w273 k ψ
  have hf1_pos : 0 < solDensity (k + 1) ψ₁ := solDensity_pos_w273 (k + 1) ψ₁
  have hstep0 := (theorem_sol_binary_martingale_and_fourier_proj k).1 ψ
  have hstep1 := (theorem_sol_binary_martingale_and_fourier_proj (k + 1)).1 ψ₁
  have hr0_abs : |r₀| ≤ 1 := abs_le.mpr ⟨hstep0.2.2.1, hstep0.2.2.2.1⟩
  have hr1_abs : |r₁| ≤ 1 := abs_le.mpr ⟨hstep1.2.2.1, hstep1.2.2.2.1⟩
  have hδ0_nn : 0 ≤ δ₀ := sub_nonneg.mpr hr0_abs
  have hδ1_nn : 0 ≤ δ₁ := sub_nonneg.mpr hr1_abs
  -- Elementary Cauchy–Schwarz bound `(2 √δ₀ + √(2 δ₁))² ≤ 6 (δ₀ + δ₁)`:
  have hcs6 : (2 * Real.sqrt δ₀ + Real.sqrt (2 * δ₁)) ^ 2 ≤ 6 * (δ₀ + δ₁) := by
    have hsq : 0 ≤ (Real.sqrt (2 * δ₀) - 2 * Real.sqrt δ₁) ^ 2 := sq_nonneg _
    have h1 : (Real.sqrt (2 * δ₀)) ^ 2 = 2 * δ₀ := Real.sq_sqrt (by linarith)
    have h2 : (Real.sqrt δ₀) ^ 2 = δ₀ := Real.sq_sqrt hδ0_nn
    have h3 : (Real.sqrt δ₁) ^ 2 = δ₁ := Real.sq_sqrt hδ1_nn
    have h4 : (Real.sqrt (2 * δ₁)) ^ 2 = 2 * δ₁ := Real.sq_sqrt (by linarith)
    have hcross : Real.sqrt (2 * δ₀) * Real.sqrt δ₁ = Real.sqrt δ₀ * Real.sqrt (2 * δ₁) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]; ring
    nlinarith
  refine ⟨?_, hcs6⟩
  set σ₀ : ℝ := if 0 ≤ r₀ then 1 else -1
  set σ₁ : ℝ := if 0 ≤ r₁ then 1 else -1
  have hσ0_sq : σ₀ ^ 2 = 1 := by dsimp [σ₀]; split_ifs <;> norm_num
  have hσ1_sq : σ₁ ^ 2 = 1 := by dsimp [σ₁]; split_ifs <;> norm_num
  have hσ0_r0 : σ₀ * r₀ = |r₀| := by
    dsimp [σ₀]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  have hσ1_r1 : σ₁ * r₁ = |r₁| := by
    dsimp [σ₁]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  have hb_dom_mem : b_dom = 0 ∨ b_dom = 1 := by dsimp [b_dom]; split_ifs <;> simp
  have hσ0_b : σ₀ = if b_dom = 0 then 1 else -1 := by
    dsimp only [σ₀, b_dom]; by_cases h : 0 ≤ r₀ <;> simp [h]
  -- Exact dominant-child density `solDensity (k + 1) ψ₁ = solDensity k ψ * (1 + |r₀|) = solDensity k ψ * (2 - δ₀)`!
  set p_dom : ℝ := 1 - δ₀ / 2
  have hp_dom_ge : 1 / 2 ≤ p_dom := by dsimp [p_dom, δ₀]; linarith [abs_nonneg r₀]
  have hp_dom_pos : 0 < p_dom := by linarith
  have hf1_eq : solDensity (k + 1) ψ₁ = solDensity k ψ * (2 * p_dom) := by
    have h2p : 2 * p_dom = 1 + |r₀| := by dsimp [p_dom, δ₀]; ring
    rw [h2p]
    dsimp only [ψ₁, b_dom]
    by_cases h : 0 ≤ r₀
    · simp only [h, ↓reduceIte, Nat.cast_zero, add_zero]
      rw [hstep0.1, abs_of_nonneg h]
    · simp only [h, ↓reduceIte, Nat.cast_one]
      rw [hstep0.2.1, abs_of_neg (not_le.mp h)]; ring
  -- Embed normalized vectors in `Fin (k + 3) → ℂ`!
  let u0 : Fin (k + 2) → ℂ := fun s =>
    if h : s.val < k + 1 then ((1 / Real.sqrt (solDensity k ψ) : ℝ) : ℂ) * solVec k ψ ⟨s.val, h⟩ else 0
  let u1 : Fin (k + 2) → ℂ := fun s =>
    ((1 / Real.sqrt (solDensity (k + 1) ψ₁) : ℝ) : ℂ) * solVec (k + 1) ψ₁ s
  let pad : (Fin (k + 2) → ℂ) → (Fin (k + 3) → ℂ) := fun w s =>
    if h : s.val < k + 2 then w ⟨s.val, h⟩ else 0
  let sh : ℝ → (Fin (k + 2) → ℂ) → (Fin (k + 3) → ℂ) := fun φ w s =>
    if h : 0 < s.val then eTorusW270 (-((3 : ℝ) ^ (s.val - 1)) * φ) * w ⟨s.val - 1, by omega⟩ else 0
  have hnorm_eT : ∀ x : ℝ, Complex.normSq (eTorusW270 x) = 1 := fun x => by
    unfold eTorusW270
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hpad_norm : ∀ w : Fin (k + 2) → ℂ, ∑ s : Fin (k + 3), Complex.normSq (pad w s) = ∑ s : Fin (k + 2), Complex.normSq (w s) := by
    intro w; rw [Fin.sum_univ_castSucc]; simp [pad]
  have hsh_norm : ∀ (φ : ℝ) (w : Fin (k + 2) → ℂ),
      ∑ s : Fin (k + 3), Complex.normSq (sh φ w s) = ∑ s : Fin (k + 2), Complex.normSq (w s) := by
    intro φ w; rw [Fin.sum_univ_succ]; simp only [sh, Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
      map_zero, zero_add, Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, map_mul, hnorm_eT, one_mul]
  have hu0_norm : ∑ s : Fin (k + 2), Complex.normSq (u0 s) = 1 := by
    rw [Fin.sum_univ_castSucc]; simp only [u0, Fin.val_last, lt_self_iff_false, ↓reduceDIte, map_zero, add_zero,
      Fin.val_castSucc, Fin.is_lt, map_mul, Complex.normSq_ofReal]
    rw [← Finset.mul_sum]; unfold solDensity at hf0_pos ⊢
    have hsq : (1 / Real.sqrt (∑ s : Fin (k + 1), Complex.normSq (solVec k ψ s))) *
        (1 / Real.sqrt (∑ s : Fin (k + 1), Complex.normSq (solVec k ψ s))) =
        (∑ s : Fin (k + 1), Complex.normSq (solVec k ψ s))⁻¹ := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt hf0_pos.le, one_div]
    rw [hsq, inv_mul_cancel₀ hf0_pos.ne']
  have hu1_norm : ∑ s : Fin (k + 2), Complex.normSq (u1 s) = 1 := by
    simp only [u1, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
    unfold solDensity at hf1_pos ⊢
    have hsq : (1 / Real.sqrt (∑ s : Fin (k + 2), Complex.normSq (solVec (k + 1) ψ₁ s))) *
        (1 / Real.sqrt (∑ s : Fin (k + 2), Complex.normSq (solVec (k + 1) ψ₁ s))) =
        (∑ s : Fin (k + 2), Complex.normSq (solVec (k + 1) ψ₁ s))⁻¹ := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt hf1_pos.le, one_div]
    rw [hsq, inv_mul_cancel₀ hf1_pos.ne']
  -- Key relation: `pad u1 = (1 / (2 √p_dom)) • (pad u0 + σ₀ • sh (ψ / 2) u0)`!
  have hu1_rel : ∀ s : Fin (k + 3),
      pad u1 s = ((1 / (2 * Real.sqrt p_dom) : ℝ) : ℂ) * (pad u0 s + (σ₀ : ℂ) * sh (ψ / 2) u0 s) := by
    intro s
    have hfac_eq : (1 / Real.sqrt (solDensity (k + 1) ψ₁)) * (1 / Real.sqrt 2) =
        (1 / (2 * Real.sqrt p_dom)) * (1 / Real.sqrt (solDensity k ψ)) := by
      rw [hf1_eq, Real.sqrt_mul hf0_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne1 : Real.sqrt (solDensity k ψ) ≠ 0 := (Real.sqrt_pos.mpr hf0_pos).ne'
      have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hne3 : Real.sqrt p_dom ≠ 0 := (Real.sqrt_pos.mpr hp_dom_pos).ne'
      field_simp [hne1, hne2, hne3]; linarith
    by_cases hs : s.val < k + 2
    · simp only [pad, hs, ↓reduceDIte, u1]
      rw [solVec_half_shift_w273 k ψ b_dom hb_dom_mem ⟨s.val, hs⟩, ← hσ0_b, ← mul_assoc]
      have hfc : ((1 / Real.sqrt (solDensity (k + 1) ψ₁) : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
          ((1 / (2 * Real.sqrt p_dom) : ℝ) : ℂ) * ((1 / Real.sqrt (solDensity k ψ) : ℝ) : ℂ) := by
        exact_mod_cast hfac_eq
      rw [hfc, mul_assoc]; congr 1
      rw [mul_add]; congr 1
      · by_cases hs1 : s.val < k + 1
        · dsimp only [u0]; rw [dite_eq_left hs1, dite_eq_left hs1]
        · dsimp only [u0]; rw [dite_eq_right hs1, dite_eq_right hs1, mul_zero]
      · by_cases h0 : 0 < s.val
        · have hsub1 : s.val - 1 < k + 1 := by omega
          dsimp only [sh, u0]; rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left hsub1]; ring
        · dsimp only [sh]; rw [dite_eq_right h0, dite_eq_right h0, mul_zero, mul_zero]
    · have hs_eq : s.val = k + 2 := by omega
      simp only [pad, sh, u0, ↓reduceDIte, hs_eq, show 0 < k + 2 by omega,
        show k + 2 - 1 = k + 1 by omega, lt_self_iff_false, mul_zero, add_zero]
  -- Exact inner products: `Re⟨pad u0, sh (ψ / 2) u0⟩ = r₀` and `Re⟨pad u1, sh (ψ₁ / 2) u1⟩ = r₁`!
  have hre_inner : ∀ (m : ℕ) (φ : ℝ) (w : Fin (m + 1) → ℂ) (hm : solDensity m φ ≠ 0),
      (∀ s : Fin (m + 1), w s = ((1 / Real.sqrt (solDensity m φ) : ℝ) : ℂ) * solVec m φ s) →
      (∑ s : Fin m, (star (w ⟨s.val + 1, by omega⟩) *
        (eTorusW270 (-((3 : ℝ) ^ s.val) * (φ / 2)) * w ⟨s.val, by omega⟩)).re) = solDriftR m φ := by
    intro m φ w hm hw
    unfold solDriftR; rw [ite_eq_right hm]
    have hterm : ∀ s : Fin m,
        (star (w ⟨s.val + 1, by omega⟩) *
          (eTorusW270 (-((3 : ℝ) ^ s.val) * (φ / 2)) * w ⟨s.val, by omega⟩)).re =
        (1 / solDensity m φ) *
          (star (solVec m φ ⟨s.val + 1, by omega⟩) *
            (eTorusW270 (-((3 : ℝ) ^ s.val) * (φ / 2)) * solVec m φ ⟨s.val, by omega⟩)).re := by
      intro s; rw [hw ⟨s.val + 1, by omega⟩, hw ⟨s.val, by omega⟩]
      have hsc : star (((1 / Real.sqrt (solDensity m φ) : ℝ) : ℂ) * solVec m φ ⟨s.val + 1, by omega⟩) *
            (eTorusW270 (-((3 : ℝ) ^ s.val) * (φ / 2)) *
              (((1 / Real.sqrt (solDensity m φ) : ℝ) : ℂ) * solVec m φ ⟨s.val, by omega⟩)) =
          ((1 / solDensity m φ : ℝ) : ℂ) *
            (star (solVec m φ ⟨s.val + 1, by omega⟩) *
              (eTorusW270 (-((3 : ℝ) ^ s.val) * (φ / 2)) * solVec m φ ⟨s.val, by omega⟩)) := by
        have hst_r : star (((1 / Real.sqrt (solDensity m φ) : ℝ) : ℂ)) = ((1 / Real.sqrt (solDensity m φ) : ℝ) : ℂ) :=
          Complex.conj_ofReal _
        rw [star_mul', hst_r]
        have hsq : ((1 / Real.sqrt (solDensity m φ) : ℝ) : ℂ) * ((1 / Real.sqrt (solDensity m φ) : ℝ) : ℂ) =
            ((1 / solDensity m φ : ℝ) : ℂ) := by
          have hr : (1 / Real.sqrt (solDensity m φ)) * (1 / Real.sqrt (solDensity m φ)) = 1 / solDensity m φ := by
            rw [← sq, div_pow, one_pow, Real.sq_sqrt (solDensity_pos_w273 m φ).le]
          exact_mod_cast hr
        linear_combination (star (solVec m φ ⟨s.val + 1, by omega⟩) *
          (eTorusW270 (-((3 : ℝ) ^ s.val) * (φ / 2)) * solVec m φ ⟨s.val, by omega⟩)) * hsq
      rw [hsc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hterm, ← Finset.mul_sum]; ring
  have hinner0 : ∑ s : Fin (k + 3), (star (pad u0 s) * ((σ₀ : ℂ) * sh (ψ / 2) u0 s)).re = |r₀| := by
    rw [Fin.sum_univ_succ]
    have hz0 : (star (pad u0 0) * ((σ₀ : ℂ) * sh (ψ / 2) u0 0)).re = 0 := by
      dsimp only [sh]; rw [dite_eq_right (by simp : ¬ (0 < (0 : Fin (k + 3)).val))]; simp
    rw [hz0, zero_add, Fin.sum_univ_castSucc]
    have hlast1 : (star (pad u0 (Fin.last (k + 1)).succ) * ((σ₀ : ℂ) * sh (ψ / 2) u0 (Fin.last (k + 1)).succ)).re = 0 := by
      dsimp only [pad]; rw [dite_eq_right (by simp : ¬ ((Fin.last (k + 1)).succ.val < k + 2))]; simp
    rw [hlast1, add_zero, Fin.sum_univ_castSucc]
    have hlast2 : (star (pad u0 (Fin.last k).castSucc.succ) * ((σ₀ : ℂ) * sh (ψ / 2) u0 (Fin.last k).castSucc.succ)).re = 0 := by
      dsimp only [pad, u0]
      rw [dite_eq_left (by simp : (Fin.last k).castSucc.succ.val < k + 2),
        dite_eq_right (by simp : ¬ ((Fin.last k).castSucc.succ.val < k + 1))]; simp
    rw [hlast2, add_zero]
    have hpull : ∀ s : Fin k,
        (star (pad u0 s.castSucc.castSucc.succ) * ((σ₀ : ℂ) * sh (ψ / 2) u0 s.castSucc.castSucc.succ)).re =
        σ₀ * (star (((1 / Real.sqrt (solDensity k ψ) : ℝ) : ℂ) * solVec k ψ ⟨s.val + 1, by omega⟩) *
          (eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ / 2)) *
            (((1 / Real.sqrt (solDensity k ψ) : ℝ) : ℂ) * solVec k ψ ⟨s.val, by omega⟩))).re := by
      intro s
      have h1 : s.castSucc.castSucc.succ.val < k + 2 := by simp
      have h2 : s.castSucc.castSucc.succ.val < k + 1 := by simp
      have h3 : 0 < s.castSucc.castSucc.succ.val := by simp
      have h4 : s.castSucc.castSucc.succ.val - 1 < k + 1 := by simp
      dsimp only [pad, sh, u0]
      rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_left h4]
      have hidx1 : (⟨s.castSucc.castSucc.succ.val, h2⟩ : Fin (k + 1)) = ⟨s.val + 1, by omega⟩ := Fin.ext (by simp)
      have hidx2 : (⟨s.castSucc.castSucc.succ.val - 1, h4⟩ : Fin (k + 1)) = ⟨s.val, by omega⟩ := Fin.ext (by simp)
      have hval : s.castSucc.castSucc.succ.val - 1 = s.val := by simp
      rw [hidx1, hidx2, hval]
      rw [show star (((1 / Real.sqrt (solDensity k ψ) : ℝ) : ℂ) * solVec k ψ ⟨s.val + 1, by omega⟩) *
          ((σ₀ : ℂ) * (eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ / 2)) *
            (((1 / Real.sqrt (solDensity k ψ) : ℝ) : ℂ) * solVec k ψ ⟨s.val, by omega⟩))) =
          (σ₀ : ℂ) * (star (((1 / Real.sqrt (solDensity k ψ) : ℝ) : ℂ) * solVec k ψ ⟨s.val + 1, by omega⟩) *
            (eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ / 2)) *
              (((1 / Real.sqrt (solDensity k ψ) : ℝ) : ℂ) * solVec k ψ ⟨s.val, by omega⟩))) by ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hpull, ← Finset.mul_sum]
    rw [hre_inner k ψ (fun s => ((1 / Real.sqrt (solDensity k ψ) : ℝ) : ℂ) * solVec k ψ s) hf0_pos.ne' (fun _ => rfl)]
    exact hσ0_r0
  have hinner1 : ∑ s : Fin (k + 3), (star (pad u1 s) * ((σ₁ : ℂ) * sh (ψ₁ / 2) u1 s)).re = |r₁| := by
    rw [Fin.sum_univ_succ]
    have hz0 : (star (pad u1 0) * ((σ₁ : ℂ) * sh (ψ₁ / 2) u1 0)).re = 0 := by
      dsimp only [sh]; rw [dite_eq_right (by simp : ¬ (0 < (0 : Fin (k + 3)).val))]; simp
    rw [hz0, zero_add, Fin.sum_univ_castSucc]
    have hlast1 : (star (pad u1 (Fin.last (k + 1)).succ) * ((σ₁ : ℂ) * sh (ψ₁ / 2) u1 (Fin.last (k + 1)).succ)).re = 0 := by
      dsimp only [pad]; rw [dite_eq_right (by simp : ¬ ((Fin.last (k + 1)).succ.val < k + 2))]; simp
    rw [hlast1, add_zero]
    have hpull : ∀ s : Fin (k + 1),
        (star (pad u1 s.castSucc.succ) * ((σ₁ : ℂ) * sh (ψ₁ / 2) u1 s.castSucc.succ)).re =
        σ₁ * (star (u1 ⟨s.val + 1, by omega⟩) *
          (eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ₁ / 2)) * u1 ⟨s.val, by omega⟩)).re := by
      intro s
      have h1 : s.castSucc.succ.val < k + 2 := by simp; omega
      have h3 : 0 < s.castSucc.succ.val := by simp
      dsimp only [pad, sh]
      rw [dite_eq_left h1, dite_eq_left h3]
      have hidx1 : (⟨s.castSucc.succ.val, h1⟩ : Fin (k + 2)) = ⟨s.val + 1, by omega⟩ := Fin.ext (by simp)
      have hidx2 : (⟨s.castSucc.succ.val - 1, by omega⟩ : Fin (k + 2)) = ⟨s.val, by omega⟩ := Fin.ext (by simp)
      have hval : s.castSucc.succ.val - 1 = s.val := by simp
      rw [hidx1, hidx2, hval]
      rw [show star (u1 ⟨s.val + 1, by omega⟩) * ((σ₁ : ℂ) * (eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ₁ / 2)) * u1 ⟨s.val, by omega⟩)) =
          (σ₁ : ℂ) * (star (u1 ⟨s.val + 1, by omega⟩) * (eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ₁ / 2)) * u1 ⟨s.val, by omega⟩)) by ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hpull, ← Finset.mul_sum]
    rw [hre_inner (k + 1) ψ₁ u1 hf1_pos.ne' (fun _ => rfl)]
    exact hσ1_r1
  -- Compute the 3 `L²` distances!
  have hsub_sq : ∀ x y : Fin (k + 3) → ℂ,
      ∑ s : Fin (k + 3), Complex.normSq (x s - y s) =
      (∑ s : Fin (k + 3), Complex.normSq (x s)) + (∑ s : Fin (k + 3), Complex.normSq (y s)) -
      2 * ∑ s : Fin (k + 3), (star (x s) * y s).re := by
    intro x y
    have hpt : ∀ s : Fin (k + 3), Complex.normSq (x s - y s) =
        Complex.normSq (x s) + Complex.normSq (y s) - 2 * (star (x s) * y s).re := fun s => by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsym_re : ∀ a b : ℂ, (star a * b).re = (star b * a).re := fun a b => by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have h2_2sqrt : 2 - 2 * Real.sqrt p_dom ≤ δ₀ := by
    have hsq : p_dom ^ 2 ≤ p_dom := by nlinarith [show p_dom ≤ 1 by dsimp [p_dom]; linarith]
    have hle : p_dom ≤ Real.sqrt p_dom := by
      calc p_dom = Real.sqrt (p_dom ^ 2) := (Real.sqrt_sq hp_dom_pos.le).symm
        _ ≤ Real.sqrt p_dom := Real.sqrt_le_sqrt hsq
    dsimp [p_dom] at hle; linarith
  have hd_u1_u0 : ∑ s : Fin (k + 3), Complex.normSq (pad u1 s - pad u0 s) ≤ δ₀ := by
    rw [hsub_sq, hpad_norm, hpad_norm, hu1_norm, hu0_norm]
    have hdot : ∑ s : Fin (k + 3), (star (pad u1 s) * pad u0 s).re = Real.sqrt p_dom := by
      have hterm : ∀ s : Fin (k + 3), (star (pad u1 s) * pad u0 s).re =
          (1 / (2 * Real.sqrt p_dom)) * (Complex.normSq (pad u0 s) + (star (pad u0 s) * ((σ₀ : ℂ) * sh (ψ / 2) u0 s)).re) := by
        intro s
        have hst_r : star (((1 / (2 * Real.sqrt p_dom) : ℝ) : ℂ)) = ((1 / (2 * Real.sqrt p_dom) : ℝ) : ℂ) :=
          Complex.conj_ofReal _
        rw [hu1_rel s, star_mul', hst_r, mul_assoc,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        congr 1; rw [star_add, add_mul, Complex.add_re]
        congr 1
        · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; ring
        · exact hsym_re _ _
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, hpad_norm, hu0_norm, hinner0]
      have h1r : 1 + |r₀| = 2 * p_dom := by dsimp [p_dom, δ₀]; ring
      rw [h1r]; field_simp [(Real.sqrt_pos.mpr hp_dom_pos).ne']
      rw [Real.sq_sqrt hp_dom_pos.le]
    rw [hdot]; linarith [h2_2sqrt]
  have hd_s0_u1 : ∑ s : Fin (k + 3), Complex.normSq ((σ₀ : ℂ) * sh (ψ / 2) u0 s - pad u1 s) ≤ δ₀ := by
    rw [hsub_sq, hpad_norm, hu1_norm]
    have hnorm_s0 : ∑ s : Fin (k + 3), Complex.normSq ((σ₀ : ℂ) * sh (ψ / 2) u0 s) = 1 := by
      have hpt : ∀ s : Fin (k + 3), Complex.normSq ((σ₀ : ℂ) * sh (ψ / 2) u0 s) = Complex.normSq (sh (ψ / 2) u0 s) := by
        intro s; rw [map_mul, Complex.normSq_ofReal, ← sq, hσ0_sq, one_mul]
      simp_rw [hpt, hsh_norm, hu0_norm]
    have hdot : ∑ s : Fin (k + 3), (star ((σ₀ : ℂ) * sh (ψ / 2) u0 s) * pad u1 s).re = Real.sqrt p_dom := by
      have hterm : ∀ s : Fin (k + 3), (star ((σ₀ : ℂ) * sh (ψ / 2) u0 s) * pad u1 s).re =
          (1 / (2 * Real.sqrt p_dom)) * ((star (pad u0 s) * ((σ₀ : ℂ) * sh (ψ / 2) u0 s)).re + Complex.normSq (sh (ψ / 2) u0 s)) := by
        intro s; rw [hu1_rel s, mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        congr 1; rw [mul_add, Complex.add_re]
        congr 1
        · exact hsym_re _ _
        · have hst_s0 : star (σ₀ : ℂ) = (σ₀ : ℂ) := Complex.conj_ofReal _
          rw [star_mul', hst_s0]
          have h1' : ((σ₀ : ℂ) * star (sh (ψ / 2) u0 s)) * ((σ₀ : ℂ) * sh (ψ / 2) u0 s) =
              ((σ₀ ^ 2 : ℝ) : ℂ) * (star (sh (ψ / 2) u0 s) * sh (ψ / 2) u0 s) := by push_cast; ring
          rw [h1', hσ0_sq, Complex.ofReal_one, one_mul]
          simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, hsh_norm, hu0_norm, hinner0]
      have h1r : |r₀| + 1 = 2 * p_dom := by dsimp [p_dom, δ₀]; ring
      rw [h1r]; field_simp [(Real.sqrt_pos.mpr hp_dom_pos).ne']
      rw [Real.sq_sqrt hp_dom_pos.le]
    rw [hnorm_s0, hdot]; linarith [h2_2sqrt]
  have hd_u1_s1 : ∑ s : Fin (k + 3), Complex.normSq (pad u1 s - (σ₁ : ℂ) * sh (ψ₁ / 2) u1 s) = 2 * δ₁ := by
    rw [hsub_sq, hpad_norm, hu1_norm, hinner1]
    have hnorm_s1 : ∑ s : Fin (k + 3), Complex.normSq ((σ₁ : ℂ) * sh (ψ₁ / 2) u1 s) = 1 := by
      have hpt : ∀ s : Fin (k + 3), Complex.normSq ((σ₁ : ℂ) * sh (ψ₁ / 2) u1 s) = Complex.normSq (sh (ψ₁ / 2) u1 s) := by
        intro s; rw [map_mul, Complex.normSq_ofReal, ← sq, hσ1_sq, one_mul]
      simp_rw [hpt, hsh_norm, hu1_norm]
    rw [hnorm_s1]; dsimp [δ₁]; ring
  have hd_s1_diff : ∑ s : Fin (k + 3), Complex.normSq ((σ₁ : ℂ) * sh (ψ₁ / 2) u1 s - (σ₁ : ℂ) * sh (ψ₁ / 2) u0 s) ≤ δ₀ := by
    have hpt : ∀ s : Fin (k + 3),
        Complex.normSq ((σ₁ : ℂ) * sh (ψ₁ / 2) u1 s - (σ₁ : ℂ) * sh (ψ₁ / 2) u0 s) =
        Complex.normSq (sh (ψ₁ / 2) (fun i => u1 i - u0 i) s) := by
      intro s
      have h1 : (σ₁ : ℂ) * sh (ψ₁ / 2) u1 s - (σ₁ : ℂ) * sh (ψ₁ / 2) u0 s =
          (σ₁ : ℂ) * sh (ψ₁ / 2) (fun i => u1 i - u0 i) s := by
        dsimp only [sh]; split_ifs <;> ring
      rw [h1, map_mul, Complex.normSq_ofReal, ← sq, hσ1_sq, one_mul]
    simp_rw [hpt, hsh_norm]
    have hpad_diff : ∑ s : Fin (k + 2), Complex.normSq (u1 s - u0 s) =
        ∑ s : Fin (k + 3), Complex.normSq (pad u1 s - pad u0 s) := by
      symm; rw [Fin.sum_univ_castSucc]; simp [pad]
    rw [hpad_diff]; exact hd_u1_u0
  -- 3-term triangle inequality in `Fin (k + 3) → ℂ`!
  have htri_sq : ∑ s : Fin (k + 3), Complex.normSq ((σ₀ : ℂ) * sh (ψ / 2) u0 s - (σ₁ : ℂ) * sh (ψ₁ / 2) u0 s) ≤
      (2 * Real.sqrt δ₀ + Real.sqrt (2 * δ₁)) ^ 2 := by
    let vA : Fin (k + 3) → ℂ := fun s => (σ₀ : ℂ) * sh (ψ / 2) u0 s - pad u1 s
    let vB : Fin (k + 3) → ℂ := fun s => pad u1 s - (σ₁ : ℂ) * sh (ψ₁ / 2) u1 s
    let vC : Fin (k + 3) → ℂ := fun s => (σ₁ : ℂ) * sh (ψ₁ / 2) u1 s - (σ₁ : ℂ) * sh (ψ₁ / 2) u0 s
    have hsum_v : ∑ s : Fin (k + 3), Complex.normSq ((σ₀ : ℂ) * sh (ψ / 2) u0 s - (σ₁ : ℂ) * sh (ψ₁ / 2) u0 s) =
        ∑ s : Fin (k + 3), Complex.normSq ((vA s + vB s) + vC s) :=
      Finset.sum_congr rfl fun s _ => by congr 1; dsimp [vA, vB, vC]; ring
    rw [hsum_v]
    have h1 := l2_triangle_fin_complex_w273 (fun s => vA s + vB s) vC
    have h2 := l2_triangle_fin_complex_w273 vA vB
    have h3 : Real.sqrt (∑ s : Fin (k + 3), Complex.normSq ((vA s + vB s) + vC s)) ≤
        2 * Real.sqrt δ₀ + Real.sqrt (2 * δ₁) := by
      have ha : Real.sqrt (∑ s, Complex.normSq (vA s)) ≤ Real.sqrt δ₀ := Real.sqrt_le_sqrt hd_s0_u1
      have hb : Real.sqrt (∑ s, Complex.normSq (vB s)) = Real.sqrt (2 * δ₁) := by rw [hd_u1_s1]
      have hc : Real.sqrt (∑ s, Complex.normSq (vC s)) ≤ Real.sqrt δ₀ := Real.sqrt_le_sqrt hd_s1_diff
      linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)] at hsq
  -- Evaluate the exact LHS as either the `ε = 0` sum (if `σ₀ = σ₁`) or the `ε = 1` sum (if `σ₀ ≠ σ₁`)!
  have hlhs_eval : ∑ s : Fin (k + 3), Complex.normSq ((σ₀ : ℂ) * sh (ψ / 2) u0 s - (σ₁ : ℂ) * sh (ψ₁ / 2) u0 s) =
      if σ₀ = σ₁ then
        ∑ s : Fin (k + 1), p s * (4 * (Real.sin (Real.pi * ((3 : ℝ) ^ s.val * α))) ^ 2)
      else
        ∑ s : Fin (k + 1), p s * (4 * (Real.sin (Real.pi * ((3 : ℝ) ^ s.val * α + 1 / 2))) ^ 2) := by
    have hsplit_lhs : ∑ s : Fin (k + 3), Complex.normSq ((σ₀ : ℂ) * sh (ψ / 2) u0 s - (σ₁ : ℂ) * sh (ψ₁ / 2) u0 s) =
        ∑ s : Fin (k + 1), Complex.normSq ((σ₀ : ℂ) * sh (ψ / 2) u0 s.castSucc.succ - (σ₁ : ℂ) * sh (ψ₁ / 2) u0 s.castSucc.succ) := by
      rw [Fin.sum_univ_succ]
      have hz0 : Complex.normSq ((σ₀ : ℂ) * sh (ψ / 2) u0 0 - (σ₁ : ℂ) * sh (ψ₁ / 2) u0 0) = 0 := by
        dsimp only [sh]; rw [dite_eq_right (by simp : ¬ (0 < (0 : Fin (k + 3)).val))]; simp
      rw [hz0, zero_add, Fin.sum_univ_castSucc]
      have hlast : Complex.normSq ((σ₀ : ℂ) * sh (ψ / 2) u0 (Fin.last (k + 1)).succ -
          (σ₁ : ℂ) * sh (ψ₁ / 2) u0 (Fin.last (k + 1)).succ) = 0 := by
        dsimp only [sh, u0]
        rw [dite_eq_left (by simp : 0 < (Fin.last (k + 1)).succ.val),
          dite_eq_right (by simp : ¬ ((Fin.last (k + 1)).succ.val - 1 < k + 1))]; simp
      rw [hlast, add_zero]
    rw [hsplit_lhs]
    have hpt : ∀ s : Fin (k + 1),
        Complex.normSq ((σ₀ : ℂ) * sh (ψ / 2) u0 s.castSucc.succ - (σ₁ : ℂ) * sh (ψ₁ / 2) u0 s.castSucc.succ) =
        p s * (if σ₀ = σ₁ then 4 * (Real.sin (Real.pi * ((3 : ℝ) ^ s.val * α))) ^ 2
               else 4 * (Real.sin (Real.pi * ((3 : ℝ) ^ s.val * α + 1 / 2))) ^ 2) := by
      intro s
      simp only [sh, u0, Fin.val_succ, Fin.val_castSucc, Nat.succ_pos, Nat.add_sub_cancel, s.isLt, ↓reduceDIte]
      have hfactor : (σ₀ : ℂ) * (eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ / 2)) *
              (((1 / Real.sqrt (solDensity k ψ) : ℝ) : ℂ) * solVec k ψ s)) -
            (σ₁ : ℂ) * (eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ₁ / 2)) *
              (((1 / Real.sqrt (solDensity k ψ) : ℝ) : ℂ) * solVec k ψ s)) =
          ((σ₀ : ℂ) * eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ₁ / 2))) *
            (eTorusW270 (-((3 : ℝ) ^ s.val * α)) - ((σ₀ * σ₁ : ℝ) : ℂ)) *
            (((1 / Real.sqrt (solDensity k ψ) : ℝ) : ℂ) * solVec k ψ s) := by
        have hadd_e : eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ₁ / 2)) * eTorusW270 (-((3 : ℝ) ^ s.val * α)) =
            eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ / 2)) := by
          unfold eTorusW270; rw [← Complex.exp_add]; congr 1
          have ha : -((3 : ℝ) ^ s.val) * (ψ₁ / 2) + -((3 : ℝ) ^ s.val * α) = -((3 : ℝ) ^ s.val) * (ψ / 2) := by
            dsimp [ψ₁, α]; ring
          rw [← mul_add]; congr 1; exact_mod_cast ha
        have hσ0_c : (σ₀ : ℂ) * (σ₀ : ℂ) = 1 := by exact_mod_cast (by rw [← sq, hσ0_sq] : σ₀ * σ₀ = 1)
        set W : ℂ := ((1 / Real.sqrt (solDensity k ψ) : ℝ) : ℂ) * solVec k ψ s
        set E1 : ℂ := eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ₁ / 2))
        set Ea : ℂ := eTorusW270 (-((3 : ℝ) ^ s.val * α))
        calc (σ₀ : ℂ) * (eTorusW270 (-((3 : ℝ) ^ s.val) * (ψ / 2)) * W) - (σ₁ : ℂ) * (E1 * W)
            = ((σ₀ : ℂ) * (E1 * Ea) - (σ₁ : ℂ) * E1) * W := by rw [hadd_e]; ring
          _ = ((σ₀ : ℂ) * E1) * (Ea - ((σ₀ * σ₁ : ℝ) : ℂ)) * W := by
              push_cast
              linear_combination ((σ₁ : ℂ) * E1 * W) * hσ0_c
      rw [hfactor, map_mul, map_mul, map_mul, Complex.normSq_ofReal, ← sq, hσ0_sq, hnorm_eT, one_mul, one_mul]
      have hp_eq : Complex.normSq (((1 / Real.sqrt (solDensity k ψ) : ℝ) : ℂ) * solVec k ψ s) = p s := by
        rw [map_mul, Complex.normSq_ofReal, ← sq, div_pow, one_pow, Real.sq_sqrt hf0_pos.le]
        dsimp [p]; ring
      rw [hp_eq, mul_comm]
      congr 1
      set θ : ℝ := Real.pi * ((3 : ℝ) ^ s.val * α)
      have he_cs : eTorusW270 (-((3 : ℝ) ^ s.val * α)) = (Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I := by
        unfold eTorusW270
        rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-((3 : ℝ) ^ s.val * α) : ℝ) : ℂ) =
            ((-(2 * θ) : ℝ) : ℂ) * Complex.I by dsimp [θ]; push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [he_cs]
      by_cases heq : σ₀ = σ₁
      · rw [ite_eq_left heq, ← heq, ← sq, hσ0_sq, Complex.ofReal_one]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
        have hpy := Real.cos_sq_add_sin_sq (2 * θ)
        have h2c : Real.cos (2 * θ) = 1 - 2 * (Real.sin θ) ^ 2 := by
          have h1 := Real.cos_two_mul' θ
          have h2 := Real.cos_sq_add_sin_sq θ
          linarith only [h1, h2]
        nlinarith only [hpy, h2c]
      · rw [ite_eq_right heq]
        have hprod : σ₀ * σ₁ = -1 := by
          dsimp [σ₀, σ₁] at heq ⊢
          by_cases h0 : 0 ≤ r₀ <;> by_cases h1 : 0 ≤ r₁ <;> simp [h0, h1] at heq ⊢
        rw [hprod, Complex.ofReal_neg, Complex.ofReal_one]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im]
        have hpy := Real.cos_sq_add_sin_sq (2 * θ)
        have h2c : Real.cos (2 * θ) = 2 * (Real.cos θ) ^ 2 - 1 := Real.cos_two_mul θ
        have hshift : Real.sin (Real.pi * ((3 : ℝ) ^ s.val * α + 1 / 2)) = Real.cos θ := by
          rw [mul_add, mul_one_div, Real.sin_add_pi_div_two]
        rw [hshift]; nlinarith only [hpy, h2c]
    rw [Finset.sum_congr rfl fun s _ => hpt s]
    by_cases h : σ₀ = σ₁ <;> simp [h]
  rw [hlhs_eval] at htri_sq
  split_ifs at htri_sq
  · exact le_trans (min_le_left _ _) htri_sq
  · exact le_trans (min_le_right _ _) htri_sq

end Pillar3AllArcCyclesAndSOL

end Collatz.Wave273

#print axioms Collatz.Wave273.theorem_unconditional_all_pass_drawup_dyadic
#print axioms Collatz.Wave273.theorem_unconditional_all_pass_maximal_drawup
#print axioms Collatz.Wave273.theorem_all_pass_drawup_paley_zygmund_lower_bound
#print axioms Collatz.Wave273.theorem_superexp_window_polylog_E1L
#print axioms Collatz.Wave273.theorem_constant_multiplier_exp_divergence_barrier
#print axioms Collatz.Wave273.theorem_rational_jump_pinning_lemma
#print axioms Collatz.Wave273.theorem_all_arc_global_pigeonhole_K_div_r_plus_1
#print axioms Collatz.Wave273.theorem_binary_rg_injectivity_and_exact_v3_lcs
#print axioms Collatz.Wave273.theorem_sol_deterministic_D_clip_opnorm_kill
#print axioms Collatz.Wave273.theorem_sol_two_step_3adic_phase_mismatch_contraction
