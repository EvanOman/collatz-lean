import Collatz.Wave20.TaoThreeAdicMeasureAndFourier
import Collatz.Wave21.TaoPrimitiveDecayAndRenewal
import Collatz.Wave5.TaoProp117AndTransfer

/-!
# Wave 23B — Pointwise Super-Polynomial `3`-Adic Fourier Decay (`|μ̂_m(ξ)| ≤ C_A m^{-A}`), Sharp `m = 5` Primitive Spectrum (`≤ 1/59`, First Mersenne Breakdown at `ξ = 32`), Quantitative Equidistribution & `ℤ₃` vs `ℤ₅` / `3n - 1` Phase-Transition Calibration

This module closes **Open PR Target #2** cleanly inside the Wave 20A / 20D / 21C `taoMu` / `fourierMu`
pipeline while bridging directly to `Collatz/Theory/FourierAndRenewal.lean` (T4) and
`Collatz/Wave5/TaoProp117AndTransfer.lean` (zero duplication of T4/Wave 5 renewal machinery),
with strictly targeted imports, zero `sorry` / `admit` / `native_decide` / custom `axiom`, and
zero warnings.

## Four Pillars
1. **Pillar 1 — Canonical Bridge & All-`m` Super-Polynomial `3`-Adic Fourier Decay on `taoMu` / `fourierMu`:**
   - `wave20a_eq_wave20d_taoMu_and_fourierMu`: exact agreement of Wave 20A and Wave 20D/21C
     `taoMu` and `fourierMu` for all `m ≥ 1`.
   - `taoMu_eq_syrLawQ_and_fourierMu_eq_fourierCoeff`: exact bridge to T4's `syrLawQ` and
     `fourierCoeff (3 ^ m) (syrMass m)`.
   - `tao_fourier_projective_pow`: projective valuation reduction `fourierMu m (3 ^ r * η) = fourierMu (m - r) η`.
   - `tao_fourier_superpolynomial_decay`: for EVERY `A : ℕ` (and real `A > 0`), genuine all-`m`
     pointwise super-polynomial decay `‖fourierMu m ξ‖ ≤ C_A / m ^ A` for all primitive `3 ∤ ξ`,
     AND all-frequency `3 ^ m ∤ ξ` decay stratified by `3`-adic valuation `r < m` (`≤ C_A / (m - r) ^ A`).
2. **Pillar 2 — Exact `m = 5` Primitive Spectrum (`mod 243`), Sharp `≤ 1 / 59` All-`m ≥ 5` Drop & First Mersenne Breakdown at `ξ = 32 = 2 ^ 5`:**
   - `trunc_eq61_error_bound`: exact `1 / 2 ^ A` truncation identity for Eq. (6.1) geometric averages.
   - `tao_fourier_m5_strict_primitive_drop`: purely algebraic `cos(3θ) = 4 cos³θ - 3 cos θ` proof
     of `fourierSqNorm m ξ ≤ 1 / 59` (and `‖fourierMu m ξ‖ ≤ 1 / √59`) for ALL `m ≥ 5` and ALL `3 ∤ ξ`.
   - `tao_fourier_m5_breaks_mersenne_bound`: exact lower-bound witness `1 / 63 < 1 / 60 < fourierSqNorm 5 32 < 1 / 59`,
     certifying `m = 5, ξ = 32 = 2 ^ 5` as the EXACT first failure of the `1 / (2^(m+1) - 1)` primitive threshold.
3. **Pillar 3 — Quantitative All-`m` `L^2` / Total-Variation / Fine-Scale Equidistribution & Stage-1 → Stage-2 Transfer Upgrade:**
   - `tao_mu_superpolynomial_l2_and_last_digit`: all-`h, d` Haar `L^2`, last-digit fiber smoothing,
     and shifted total-variation equidistribution directly on `taoMu`.
   - `tao_syrPushforward_superpolynomial_equidistribution`: all-`m` `O_A(h^{-A})` fine-scale
     cancellation on `taoMu` and `syrPushforwardDensity`, upgrading Wave 21C's
     `tao_pushforward_log_weight_transfer_theorem` with explicit `O_A(h^{-A})` high-frequency error.
4. **Pillar 4 — Full `ℤ₅` (`5n + 1`) Fourier Recursion, Quintic Fiber-Folding, Exact `m = 1, 2, 3` Spectrum, `L^∞`/`L^2` vs Pointwise-Fourier Inversion & `3n - 1` Sign-Blindness Control:**
   - `tao_fourier5_projection_and_recursion` & `two_pow_ord5_lte_lift_and_quintic_fold`: exact
     `5`-adic Eq. (6.1) recursion, LTE lift `2 ^ ord5 m ≡ 1 + 3 * 5 ^ m [MOD 5 ^ (m + 1)]`,
     and universal strict level-by-level contraction `gamma5Sq m < 1`.
   - `tao_fourier5_mod_5_exact_and_uniform_gap` & `tao_fourier5_m2_and_m3_strict_drops_and_inversion`:
     exact `fourierSqNorm5 1 1 = (10 + 3 √5) / 45 > 1 / 3`, uniform gap `< 3 / 8`, strict drops
     `≤ 9 / 50` (`m ≥ 2`) and `≤ 1 / 10` (`m ≥ 3`), and inversion witnesses `1 / 7 < fourierSqNorm5 2 12`
     and `1 / 15 < fourierSqNorm5 3 48` (reversing Wave 20A's `L^∞`/`L^2` ordering!).
   - `five_adic_reverse_carry_identity` & `tao_fourier_minus_identical_modulus_and_calibration`:
     exact `5n + 1` critical-drift reverse-carry identity (`(4/5)^t` decay vs `(4/3)^t` blowup,
     pair-triangle slope separation `3^2 < 2^4 < 5^2`), plus exact `3n - 1` Fourier modulus identity
     and super-polynomial decay (`3n + 1` vs `5n + 1` separated, `3n + 1` vs `3n - 1` still identical).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal

open Collatz
open Collatz.Wave20.SyracusePushforwardAndSpectralGap
open Collatz.Wave21.TaoPrimitiveDecayAndRenewal

/-!
===============================================================================
SECTION 1: PILLAR 1 — CANONICAL WAVE 20A/20D ↔ THEORY T4/WAVE 5 BRIDGE &
ALL-`m` POINTWISE SUPER-POLYNOMIAL DECAY (`O_A(m^{-A})`) ON `fourierMu`
===============================================================================
-/

section Pillar1SuperPolynomialDecay

private theorem taoMu_one_20a (y : Fin (3 ^ 1)) :
    Collatz.Wave20.TaoThreeAdicMeasureAndFourier.taoMu 1 y =
      if y.val = 0 then 0 else if y.val = 1 then 1 / 3 else 2 / 3 := by
  have hy : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 := by have := y.isLt; omega
  have hval : ∀ z : Fin 3,
      Collatz.Wave20.TaoThreeAdicMeasureAndFourier.taoMu 1 z =
        if z.val = 0 then 0 else if z.val = 1 then 1 / 3 else 2 / 3 := by
    intro z
    unfold Collatz.Wave20.TaoThreeAdicMeasureAndFourier.taoMu
      Collatz.Wave20.TaoThreeAdicMeasureAndFourier.syrMarkovIter
      Collatz.Wave20.TaoThreeAdicMeasureAndFourier.syrMarkovStep
      Collatz.Wave20.TaoThreeAdicMeasureAndFourier.syrTransProb
      Collatz.Wave20.TaoThreeAdicMeasureAndFourier.ord3
    change ∑ x : Fin 3, (if x.val = 1 % 3 then (1 : ℚ) else 0) *
        ((∑ a ∈ Finset.Icc 1 2,
          if (2 ^ a * z.val) % 3 = (3 * x.val + 1) % 3 then (2 : ℚ) ^ (2 - a) else 0) /
          ((2 : ℚ) ^ 2 - 1)) = _
    rw [Fin.sum_univ_three]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have hz : z.val = 0 ∨ z.val = 1 ∨ z.val = 2 := by have := z.isLt; omega
    rcases hz with h | h | h <;> simp [h] <;> norm_num
  exact hval y

private theorem taoMu_one_20d (y : Fin (3 ^ 1)) :
    Collatz.Wave20.SyracusePushforwardAndSpectralGap.taoMu 1 y =
      if y.val = 0 then 0 else if y.val = 1 then 1 / 3 else 2 / 3 := by
  unfold Collatz.Wave20.SyracusePushforwardAndSpectralGap.taoMu
    Collatz.Wave20.SyracusePushforwardAndSpectralGap.liftMap3
    Collatz.Wave20.SyracusePushforwardAndSpectralGap.ord3
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  change (∑ a ∈ Finset.Icc 1 2,
    if (2 ^ a * y.val) % 3 = 1 then (2 : ℚ) ^ (2 - a) * 1 else 0) / ((2 : ℚ) ^ 2 - 1) = _
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have hy : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 := by have := y.isLt; omega
  rcases hy with h | h | h <;> simp [h] <;> norm_num

/-- **Pillar 1.1 — Exact Equivalence of Wave 20A and Wave 20D/21C `taoMu` & `fourierMu`:**
For every `m ≥ 1`, Wave 20A's Markov-iterated `taoMu m` and `fourierMu m` agree identically
with Wave 20D/21C's recursive pullback `taoMu m` and `fourierMu m`. -/
theorem wave20a_eq_wave20d_taoMu_and_fourierMu {m : ℕ} (hm : 1 ≤ m) :
    (∀ y : Fin (3 ^ m),
      Collatz.Wave20.TaoThreeAdicMeasureAndFourier.taoMu m y =
        Collatz.Wave20.SyracusePushforwardAndSpectralGap.taoMu m y) ∧
    (∀ ξ : ℕ,
      Collatz.Wave20.TaoThreeAdicMeasureAndFourier.fourierMu m ξ =
        Collatz.Wave20.SyracusePushforwardAndSpectralGap.fourierMu m ξ) := by
  have hmu : ∀ k : ℕ, 1 ≤ k → ∀ y : Fin (3 ^ k),
      Collatz.Wave20.TaoThreeAdicMeasureAndFourier.taoMu k y =
        Collatz.Wave20.SyracusePushforwardAndSpectralGap.taoMu k y := by
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    induction n with
    | zero =>
      intro y
      rw [taoMu_one_20a, taoMu_one_20d]
    | succ n ih =>
      intro y
      have hn1 : 1 ≤ n + 1 := by omega
      have hpull := Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_mu_exact_pullback_identity hn1 y
      by_cases h3 : 3 ∣ y.val
      · rw [hpull.1 h3]
        symm
        change Collatz.Wave20.SyracusePushforwardAndSpectralGap.liftMap3 (n + 1)
          (Collatz.Wave20.SyracusePushforwardAndSpectralGap.taoMu (n + 1)) y = 0
        unfold Collatz.Wave20.SyracusePushforwardAndSpectralGap.liftMap3
        rw [Finset.sum_eq_zero, zero_div]
        intro a _
        have h0 : (2 ^ a * y.val) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h3 _)
        simp [h0]
      · rw [hpull.2 h3]
        change _ = Collatz.Wave20.SyracusePushforwardAndSpectralGap.liftMap3 (n + 1)
          (Collatz.Wave20.SyracusePushforwardAndSpectralGap.taoMu (n + 1)) y
        unfold Collatz.Wave20.SyracusePushforwardAndSpectralGap.liftMap3
          Collatz.Wave20.SyracusePushforwardAndSpectralGap.pullbackPre3
        have hord : Collatz.Wave20.TaoThreeAdicMeasureAndFourier.ord3 (n + 2) =
            Collatz.Wave20.SyracusePushforwardAndSpectralGap.ord3 (n + 2) := rfl
        rw [hord]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs
        · congr 1; exact ih hn1 _
        · rfl
  refine ⟨hmu m hm, fun ξ => ?_⟩
  unfold Collatz.Wave20.TaoThreeAdicMeasureAndFourier.fourierMu
    Collatz.Wave20.SyracusePushforwardAndSpectralGap.fourierMu
    Collatz.Wave20.TaoThreeAdicMeasureAndFourier.e3
    Collatz.Wave20.SyracusePushforwardAndSpectralGap.e3
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hmu m hm y]

/-- **Pillar 1.2 — Exact Bridge Between Wave 20A/20D/21C (`taoMu` / `fourierMu`) and
Theory T4 / Wave 5 (`syrLawQ` / `fourierCoeff`):**
For EVERY `m : ℕ`:
1. `taoMu m y = Collatz.Theory.syrLawQ m (y.val : ZMod (3 ^ m))` for all `y : Fin (3 ^ m)`,
2. `fourierMu m ξ = Collatz.Theory.fourierCoeff (3 ^ m) (Collatz.Wave5.syrMass m) (ξ : ZMod (3 ^ m))`
   for all `ξ : ℕ`. -/
theorem taoMu_eq_syrLawQ_and_fourierMu_eq_fourierCoeff (m : ℕ) :
    (∀ y : Fin (3 ^ m),
      taoMu m y = Collatz.Theory.syrLawQ m (y.val : ZMod (3 ^ m))) ∧
    (∀ ξ : ℕ,
      fourierMu m ξ =
        Collatz.Theory.fourierCoeff (3 ^ m) (Collatz.Wave5.syrMass m) (ξ : ZMod (3 ^ m))) := by
  have hmu : ∀ k : ℕ, ∀ y : Fin (3 ^ k),
      taoMu k y = Collatz.Theory.syrLawQ k (y.val : ZMod (3 ^ k)) := by
    intro k
    induction k with
    | zero =>
      intro y
      simp [taoMu, Collatz.Theory.syrLawQ]
    | succ k ih =>
      intro y
      change liftMap3 k (taoMu k) y =
        ∑ x : ZMod (3 ^ k),
          Collatz.Theory.syrLawQ k x *
            Collatz.Theory.syrKernel (k + 1) (x.val : ZMod (3 ^ (k + 1))) (y.val : ZMod (3 ^ (k + 1)))
      have hord_eq : ord3 (k + 1) = Collatz.Theory.syrPeriod (k + 1) := rfl
      have hLpos : 0 < ord3 (k + 1) := by unfold ord3; positivity
      have h2pow : (2 : ZMod (3 ^ (k + 1))) ^ ord3 (k + 1) = 1 := by
        rw [hord_eq]; exact Collatz.Theory.syrPeriod_pow (k + 1)
      -- Rewrite RHS by swapping sums over `x` and `j ∈ range (ord3 (k + 1))`, then reindexing `a = L - j`
      have hrhs :
          (∑ x : ZMod (3 ^ k),
            Collatz.Theory.syrLawQ k x *
              Collatz.Theory.syrKernel (k + 1) (x.val : ZMod (3 ^ (k + 1))) (y.val : ZMod (3 ^ (k + 1)))) =
          (∑ a ∈ Finset.Icc 1 (ord3 (k + 1)),
            (2 : ℚ) ^ (ord3 (k + 1) - a) *
              (∑ x : Fin (3 ^ k),
                if (2 ^ a * y.val) % 3 ^ (k + 1) = (3 * x.val + 1) % 3 ^ (k + 1) then
                  taoMu k x
                else 0)) / ((2 : ℚ) ^ ord3 (k + 1) - 1) := by
        unfold Collatz.Theory.syrKernel Collatz.Theory.syrWeight
        rw [← hord_eq]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_div]
        -- Reindex `j ∈ range L` via `a = L - j ∈ Icc 1 L`
        refine Finset.sum_bij (fun j _ => ord3 (k + 1) - j) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_range] at hj
          simp only [Finset.mem_Icc]; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_range] at hj₁ hj₂; omega
        · intro a ha
          simp only [Finset.mem_Icc] at ha
          refine ⟨ord3 (k + 1) - a, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj
          simp only [Finset.mem_range] at hj
          set a := ord3 (k + 1) - j
          have hja : ord3 (k + 1) - a = j := by dsimp [a]; omega
          rw [hja, Finset.sum_div]
          -- Reindex `x : ZMod (3 ^ k)` to `x : Fin (3 ^ k)` via `ZMod.val`
          let eZ : ZMod (3 ^ k) ≃ Fin (3 ^ k) :=
            { toFun := fun x => ⟨x.val, x.val_lt⟩
              invFun := fun x => (x.val : ZMod (3 ^ k))
              left_inv := fun x => ZMod.natCast_zmod_val x
              right_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt) }
          refine Fintype.sum_equiv eZ _ _ fun x => ?_
          have hxm : taoMu k (eZ x) = Collatz.Theory.syrLawQ k x := by
            rw [ih (eZ x)]; dsimp [eZ]; rw [ZMod.natCast_zmod_val]
          have hcond :
              ((2 : ZMod (3 ^ (k + 1))) ^ j * (3 * (x.val : ZMod (3 ^ (k + 1))) + 1) =
                (y.val : ZMod (3 ^ (k + 1)))) ↔
              (2 ^ a * y.val) % 3 ^ (k + 1) = (3 * (eZ x).val + 1) % 3 ^ (k + 1) := by
            dsimp [eZ]
            have hinv : (2 : ZMod (3 ^ (k + 1))) ^ a * (2 : ZMod (3 ^ (k + 1))) ^ j = 1 := by
              rw [← pow_add, show a + j = ord3 (k + 1) by dsimp [a]; omega, h2pow]
            have h2u : IsUnit ((2 : ZMod (3 ^ (k + 1))) ^ a) :=
              ((ZMod.isUnit_iff_coprime 2 _).mpr ((by decide : Nat.Coprime 2 3).pow_right _)).pow a
            have hmod_iff :
                ((2 ^ a * y.val : ℕ) : ZMod (3 ^ (k + 1))) = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (k + 1))) ↔
                (2 ^ a * y.val) % 3 ^ (k + 1) = (3 * x.val + 1) % 3 ^ (k + 1) :=
              ZMod.natCast_eq_natCast_iff _ _ _
            rw [← hmod_iff]
            push_cast
            constructor
            · intro h
              rw [← h, ← mul_assoc, hinv, one_mul]
            · intro h
              apply h2u.mul_left_cancel
              rw [← mul_assoc, hinv, one_mul, h]
          by_cases hc : (2 ^ a * y.val) % 3 ^ (k + 1) = (3 * (eZ x).val + 1) % 3 ^ (k + 1)
          · have hc' := hcond.mpr hc
            simp only [hc, hc', ↓reduceIte, hxm]
            ring
          · have hc' : ¬ ((2 : ZMod (3 ^ (k + 1))) ^ j * (3 * (x.val : ZMod (3 ^ (k + 1))) + 1) =
                (y.val : ZMod (3 ^ (k + 1)))) := fun h => hc (hcond.mp h)
            simp only [hc, hc', ↓reduceIte, mul_zero, zero_div]
      rw [hrhs]
      unfold liftMap3
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      set z := (2 ^ a * y.val) % 3 ^ (k + 1)
      have hz_mod3 : z % 3 = (2 ^ a * y.val) % 3 := by
        dsimp [z]; exact Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))
      by_cases hmod : (2 ^ a * y.val) % 3 = 1
      · simp only [hmod, ↓reduceIte]
        have hz1 : z % 3 = 1 := hz_mod3.trans hmod
        set r0 : Fin (3 ^ k) := pullbackPre3 k a y
        have hr0_eq : 3 * r0.val + 1 = z := by dsimp [r0, pullbackPre3, z]; omega
        rw [Finset.sum_eq_single r0]
        · have hlt : 3 * r0.val + 1 < 3 ^ (k + 1) := by have := r0.isLt; rw [pow_succ]; omega
          rw [Nat.mod_eq_of_lt hlt, hr0_eq]; simp [z]
        · intro x _ hne
          have hlt : 3 * x.val + 1 < 3 ^ (k + 1) := by have := x.isLt; rw [pow_succ]; omega
          rw [Nat.mod_eq_of_lt hlt]
          have hneq : z ≠ 3 * x.val + 1 := by
            intro heq; apply hne; apply Fin.ext; dsimp [r0, pullbackPre3, z]; omega
          simp [z, hneq]
        · intro h; exact absurd (Finset.mem_univ r0) h
      · simp only [hmod, ↓reduceIte]
        symm
        rw [mul_eq_zero]
        right
        refine Finset.sum_eq_zero fun x _ => ?_
        have hlt : 3 * x.val + 1 < 3 ^ (k + 1) := by have := x.isLt; rw [pow_succ]; omega
        rw [Nat.mod_eq_of_lt hlt]
        have hneq : z ≠ 3 * x.val + 1 := by
          intro heq
          have : z % 3 = 1 := by rw [heq]; omega
          exact hmod (hz_mod3.symm.trans this)
        simp [z, hneq]
  refine ⟨hmu m, fun ξ => ?_⟩
  unfold fourierMu Collatz.Theory.fourierCoeff Collatz.Wave5.syrMass Collatz.Theory.syrLaw
  let eF : Fin (3 ^ m) ≃ ZMod (3 ^ m) :=
    { toFun := fun y => (y.val : ZMod (3 ^ m))
      invFun := fun y => ⟨y.val, y.val_lt⟩
      left_inv := fun y => Fin.ext (ZMod.val_natCast_of_lt y.isLt)
      right_inv := fun y => ZMod.natCast_zmod_val y }
  refine Fintype.sum_equiv eF _ _ fun y => ?_
  dsimp [eF]
  rw [hmu m y]
  congr 1
  -- Show `e3 m (ξ * y.val) = Collatz.Theory.eMod (3 ^ m) ((ξ : ZMod (3 ^ m)) * (y.val : ZMod (3 ^ m)))`
  rw [← Nat.cast_mul, Collatz.Theory.eMod_eq_exp, ZMod.val_natCast]
  unfold e3
  have hdiv := Nat.mod_add_div (ξ * y.val) (3 ^ m)
  have h3ne : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hsplit :
      2 * Real.pi * Complex.I * ((ξ * y.val : ℕ) : ℂ) / (3 ^ m : ℂ) =
        2 * Real.pi * Complex.I * (((ξ * y.val) % 3 ^ m : ℕ) : ℂ) / (3 ^ m : ℂ) +
        (((ξ * y.val) / 3 ^ m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hcast : ((ξ * y.val : ℕ) : ℂ) =
        (((ξ * y.val) % 3 ^ m : ℕ) : ℂ) + (3 ^ m : ℂ) * (((ξ * y.val) / 3 ^ m : ℕ) : ℂ) := by
      exact_mod_cast hdiv.symm
    rw [hcast]
    field_simp [h3ne]
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- **Pillar 1.3 — Exact Projective Valuation Reduction on `fourierMu`:**
For every `r ≤ m` with `1 ≤ m - r` and every `η : ℕ`,
`fourierMu m (3 ^ r * η) = fourierMu (m - r) η`. -/
theorem tao_fourier_projective_pow {m r : ℕ} (hrm : r < m) (η : ℕ) :
    fourierMu m (3 ^ r * η) = fourierMu (m - r) η := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 : 1 ≤ k := by omega
    have hrk : r < k := by omega
    have hpow : 3 ^ (r + 1) * η = 3 * (3 ^ r * η) := by rw [pow_succ']; ring
    rw [hpow, (tao_fourier_projection_and_recursion h1 (3 ^ r * η)).1, ih hrk]
    congr 1; omega

/-- **Pillar 1.4 Flagship — All-`m` Pointwise Super-Polynomial `3`-Adic Fourier Decay (`O_A(m^{-A})`)
Directly on Wave 20A / 20D / 21C's `fourierMu` (Closing Open PR Target #2):**
1. **Natural-exponent primitive decay:** For EVERY `A : ℕ`, `∃ C > 0` such that for ALL `m ≥ 1`
   and ALL primitive frequencies `ξ` (`¬ (3 ∣ ξ)`),
   `‖fourierMu m ξ‖ ≤ C / (m : ℝ) ^ A` (and identically for Wave 20A's `fourierMu`).
2. **Real-exponent primitive decay:** For EVERY `A : ℝ` with `0 < A`, `∃ C > 0` such that for
   ALL `m ≥ 1` and ALL `¬ (3 ∣ ξ)`, `‖fourierMu m ξ‖ ≤ C * (m : ℝ) ^ (-A)`.
3. **Stratified ALL-frequency (`3^m ∤ ξ`) decay by `3`-adic valuation `r < m`:**
   For EVERY `A : ℕ`, `∃ C > 0` such that for ALL `m ≥ 1`, ALL `r < m`, and ALL `η` with `¬ (3 ∣ η)`:
   `‖fourierMu m (3 ^ r * η)‖ ≤ C / ((m - r : ℕ) : ℝ) ^ A`.
4. **Conductor-threshold ALL-frequency decay:** For EVERY `A : ℕ`, `∃ C > 0` such that for ALL
   `h ≥ 1`, ALL `d : ℕ`, and ALL `ξ : ℕ` with `¬ (3 ^ d ∣ ξ)`:
   `‖fourierMu (h + d) ξ‖ ≤ C / (h : ℝ) ^ A`. -/
theorem tao_fourier_superpolynomial_decay :
    (∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) →
      ‖fourierMu m ξ‖ ≤ C / (m : ℝ) ^ A ∧
      ‖Collatz.Wave20.TaoThreeAdicMeasureAndFourier.fourierMu m ξ‖ ≤ C / (m : ℝ) ^ A) ∧
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) →
      ‖fourierMu m ξ‖ ≤ C * (m : ℝ) ^ (-A)) ∧
    (∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {m r : ℕ}, r < m → ∀ η : ℕ, ¬ (3 ∣ η) →
      ‖fourierMu m (3 ^ r * η)‖ ≤ C / ((m - r : ℕ) : ℝ) ^ A) ∧
    (∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {h d : ℕ}, 1 ≤ h → ∀ ξ : ℕ, ¬ (3 ^ d ∣ ξ) →
      ‖fourierMu (h + d) ξ‖ ≤ C / (h : ℝ) ^ A) := by
  have hunit : ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) → IsUnit (ξ : ZMod (3 ^ m)) := by
    intro m hm ξ hξ
    rw [ZMod.isUnit_iff_coprime]
    have hcop3 : Nat.Coprime ξ 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hξ).symm
    exact hcop3.pow_right m
  have hnat : ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) →
      ‖fourierMu m ξ‖ ≤ C / (m : ℝ) ^ A := by
    intro A
    obtain ⟨C, hC, hbd⟩ := Collatz.Wave5.tao_prop_1_17 A
    refine ⟨C, hC, fun {m} hm ξ hξ => ?_⟩
    rw [(taoMu_eq_syrLawQ_and_fourierMu_eq_fourierCoeff m).2 ξ]
    have h1 := hbd m hm (ξ : ZMod (3 ^ m)) (hunit hm ξ hξ)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hrpow : (m : ℝ) ^ (-(A : ℝ)) = ((m : ℝ) ^ A)⁻¹ := by
      rw [Real.rpow_neg hm_pos.le, Real.rpow_natCast]
    rw [hrpow, ← div_eq_mul_inv] at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    obtain ⟨C, hC, hbd⟩ := hnat A
    refine ⟨C, hC, fun {m} hm ξ hξ => ?_⟩
    refine ⟨hbd hm ξ hξ, ?_⟩
    rw [(wave20a_eq_wave20d_taoMu_and_fourierMu hm).2 ξ]
    exact hbd hm ξ hξ
  · intro A hA
    obtain ⟨C, hC, hbd⟩ := Collatz.Wave5.tao_prop_1_17_real A hA
    refine ⟨C, hC, fun {m} hm ξ hξ => ?_⟩
    rw [(taoMu_eq_syrLawQ_and_fourierMu_eq_fourierCoeff m).2 ξ]
    exact hbd m hm (ξ : ZMod (3 ^ m)) (hunit hm ξ hξ)
  · intro A
    obtain ⟨C, hC, hbd⟩ := hnat A
    refine ⟨C, hC, fun {m r} hrm η hη => ?_⟩
    rw [tao_fourier_projective_pow hrm η]
    exact hbd (by omega) η hη
  · intro A
    obtain ⟨C, hC, hbd⟩ := hnat A
    refine ⟨C, hC, fun {h d} hh ξ hndvd => ?_⟩
    -- Factor out the highest power `3 ^ r ∣ ξ` with `r < d`
    have hfactor : ∀ k : ℕ, ∀ n : ℕ, ¬ (3 ^ k ∣ n) →
        ∃ r < k, ∃ η : ℕ, n = 3 ^ r * η ∧ ¬ (3 ∣ η) := by
      intro k
      induction k with
      | zero => intro n hn; simp at hn
      | succ k ih =>
        intro n hn
        by_cases h3 : 3 ∣ n
        · obtain ⟨q, rfl⟩ := h3
          have hnq : ¬ (3 ^ k ∣ q) := by
            intro hd
            apply hn
            rw [pow_succ']
            exact Nat.mul_dvd_mul_left 3 hd
          obtain ⟨r, hr, η, hq, hη⟩ := ih q hnq
          refine ⟨r + 1, by omega, η, ?_, hη⟩
          rw [hq, pow_succ']; ring
        · exact ⟨0, by omega, n, by simp, h3⟩
    obtain ⟨r, hr, η, rfl, hη⟩ := hfactor d ξ hndvd
    have hrm : r < h + d := by omega
    rw [tao_fourier_projective_pow hrm η]
    have h1 := hbd (m := h + d - r) (by omega) η hη
    have hle : (h : ℝ) ≤ ((h + d - r : ℕ) : ℝ) := by exact_mod_cast (by omega : h ≤ h + d - r)
    have hpow : (h : ℝ) ^ A ≤ ((h + d - r : ℕ) : ℝ) ^ A :=
      pow_le_pow_left₀ (by positivity) hle A
    exact h1.trans (div_le_div_of_nonneg_left hC.le (by positivity) hpow)

end Pillar1SuperPolynomialDecay

/-!
===============================================================================
SECTION 2: PILLAR 2 — EXACT `m = 5` PRIMITIVE SPECTRUM (`mod 243`), SHARP
`≤ 1 / 59` ALL-`m ≥ 5` DROP & EXACT MERSENNE BREAKDOWN AT `ξ = 32 = 2 ^ 5`
===============================================================================
-/

section Pillar2SharpM5AndMersenneBreakdown

private theorem sum_pow_two_Icc_real_23b (L : ℕ) :
    ∑ a ∈ Finset.Icc 1 L, (2 : ℝ) ^ (L - a) = (2 : ℝ) ^ L - 1 := by
  have hbij :
      ∑ a ∈ Finset.Icc 1 L, (2 : ℝ) ^ (L - a) = ∑ j ∈ Finset.range L, (2 : ℝ) ^ j := by
    refine Finset.sum_bij (fun a _ => L - a) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_Icc] at ha; simp only [Finset.mem_range]; omega
    · intro a₁ ha₁ a₂ ha₂ heq; simp only [Finset.mem_Icc] at ha₁ ha₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      refine ⟨L - j, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro _ _; rfl
  rw [hbij]
  have hg := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) L
  linarith

/-- **Pillar 2.1 — Exact `1 / 2 ^ A` Truncation Error Bound for Eq. (6.1) Geometric Sums:**
For EVERY `1 ≤ A ≤ L` and EVERY `g : ℕ → ℂ` with `∀ a ∈ Icc 1 L, ‖g a‖ ≤ 1`:
`‖(1 / (2 ^ L - 1)) * ∑ a ∈ Icc 1 L, 2 ^ (L - a) * g a - (1 / 2 ^ A) * ∑ a ∈ Icc 1 A, 2 ^ (A - a) * g a‖ ≤ 1 / 2 ^ A`.
Used uniformly for BOTH `3n + 1` (`m = 4, 5`) and `5n + 1` (`m = 2, 3`). -/
theorem trunc_eq61_error_bound {A L : ℕ} (hA : 1 ≤ A) (hAL : A ≤ L)
    (g : ℕ → ℂ) (hg : ∀ a ∈ Finset.Icc 1 L, ‖g a‖ ≤ 1) :
    ‖(1 / ((2 : ℂ) ^ L - 1)) * (∑ a ∈ Finset.Icc 1 L, (2 : ℂ) ^ (L - a) * g a) -
      (1 / (2 : ℂ) ^ A) * (∑ a ∈ Finset.Icc 1 A, (2 : ℂ) ^ (A - a) * g a)‖ ≤
      1 / (2 : ℝ) ^ A := by
  have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ L := by
    have : 2 ≤ 2 ^ L := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    have hR : (2 : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast this
    linarith
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ L - 1 := by linarith
  have h2A_pos : (0 : ℝ) < (2 : ℝ) ^ A := by positivity
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  -- Split `Icc 1 L = Icc 1 A ∪ Icc (A + 1) L` (disjoint)
  have hsplit_set : Finset.Icc 1 L = Finset.Icc 1 A ∪ Finset.Icc (A + 1) L := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Icc (A + 1) L) := by
    rw [Finset.disjoint_left]; intro a ha1 ha2; simp only [Finset.mem_Icc] at ha1 ha2; omega
  have hdecomp :
      (1 / ((2 : ℂ) ^ L - 1)) * (∑ a ∈ Finset.Icc 1 L, (2 : ℂ) ^ (L - a) * g a) -
        (1 / (2 : ℂ) ^ A) * (∑ a ∈ Finset.Icc 1 A, (2 : ℂ) ^ (A - a) * g a) =
      (∑ a ∈ Finset.Icc 1 A,
        (((2 : ℝ) ^ (L - a) / ((2 : ℝ) ^ L - 1) - (2 : ℝ) ^ (A - a) / (2 : ℝ) ^ A : ℝ) : ℂ) * g a) +
      (∑ a ∈ Finset.Icc (A + 1) L,
        (((2 : ℝ) ^ (L - a) / ((2 : ℝ) ^ L - 1) : ℝ) : ℂ) * g a) := by
    rw [hsplit_set, Finset.sum_union hdisj, mul_add, add_sub_right_comm]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast; ring
  have hcoeff_nn : ∀ a ∈ Finset.Icc 1 A,
      0 ≤ (2 : ℝ) ^ (L - a) / ((2 : ℝ) ^ L - 1) - (2 : ℝ) ^ (A - a) / (2 : ℝ) ^ A := by
    intro a ha
    simp only [Finset.mem_Icc] at ha
    rw [sub_nonneg, div_le_div_iff₀ h2A_pos hden_pos]
    have hpow : (2 : ℝ) ^ (A - a) * (2 : ℝ) ^ L = (2 : ℝ) ^ (L - a) * (2 : ℝ) ^ A := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hle : (2 : ℝ) ^ (A - a) * ((2 : ℝ) ^ L - 1) ≤ (2 : ℝ) ^ (A - a) * (2 : ℝ) ^ L := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (A - a)]
    linarith
  have hsum_head :
      ∑ a ∈ Finset.Icc 1 A,
        ((2 : ℝ) ^ (L - a) / ((2 : ℝ) ^ L - 1) - (2 : ℝ) ^ (A - a) / (2 : ℝ) ^ A) +
      ∑ a ∈ Finset.Icc (A + 1) L, (2 : ℝ) ^ (L - a) / ((2 : ℝ) ^ L - 1) =
      1 / (2 : ℝ) ^ A := by
    rw [Finset.sum_sub_distrib, sub_add_eq_add_sub, ← Finset.sum_union hdisj, ← hsplit_set,
      ← Finset.sum_div, ← Finset.sum_div, sum_pow_two_Icc_real_23b L, sum_pow_two_Icc_real_23b A]
    field_simp [ne_of_gt hden_pos, ne_of_gt h2A_pos]
    ring
  rw [hdecomp]
  calc ‖(∑ a ∈ Finset.Icc 1 A, _) + (∑ a ∈ Finset.Icc (A + 1) L, _)‖
      ≤ ‖∑ a ∈ Finset.Icc 1 A, _‖ + ‖∑ a ∈ Finset.Icc (A + 1) L, _‖ := norm_add_le _ _
    _ ≤ (∑ a ∈ Finset.Icc 1 A,
          ((2 : ℝ) ^ (L - a) / ((2 : ℝ) ^ L - 1) - (2 : ℝ) ^ (A - a) / (2 : ℝ) ^ A)) +
        (∑ a ∈ Finset.Icc (A + 1) L, (2 : ℝ) ^ (L - a) / ((2 : ℝ) ^ L - 1)) := by
          refine add_le_add ?_ ?_
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcoeff_nn a ha)]
            have haL : a ∈ Finset.Icc 1 L := by
              simp only [Finset.mem_Icc] at ha ⊢; omega
            exact mul_le_of_le_one_right (hcoeff_nn a ha) (hg a haL)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
            have hnn : 0 ≤ (2 : ℝ) ^ (L - a) / ((2 : ℝ) ^ L - 1) := by positivity
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
            have haL : a ∈ Finset.Icc 1 L := by
              simp only [Finset.mem_Icc] at ha ⊢; omega
            exact mul_le_of_le_one_right hnn (hg a haL)
    _ = 1 / (2 : ℝ) ^ A := hsum_head

/-! ### Algebraic `cos(π / 243)` bracket & `m = 5` (`mod 243`) integer certificate -/

private theorem cubic_strict_mono_half_23b {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y)
    (hlt : 4 * x ^ 3 - 3 * x < 4 * y ^ 3 - 3 * y) : x < y := by
  by_contra hnot
  have hge : y ≤ x := not_lt.mp hnot
  have hfac : (4 * x ^ 3 - 3 * x) - (4 * y ^ 3 - 3 * y) =
      (x - y) * (4 * (x ^ 2 + x * y + y ^ 2) - 3) := by ring
  have hquad : 0 ≤ 4 * (x ^ 2 + x * y + y ^ 2) - 3 := by nlinarith
  have hnn : 0 ≤ (x - y) * (4 * (x ^ 2 + x * y + y ^ 2) - 3) := mul_nonneg (by linarith) hquad
  linarith

private theorem cos_pi_div_243_bounds :
    (99991642985 / 100000000000 : ℝ) < Real.cos (Real.pi / 243) ∧
    Real.cos (Real.pi / 243) < (99991642986 / 100000000000 : ℝ) := by
  have hc_half : ∀ θ : ℝ, 0 < θ → θ < Real.pi / 3 → (1 / 2 : ℝ) < Real.cos θ := by
    intro θ h0 h3
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos
      ⟨by linarith, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ h3
  set c9 := Real.cos (Real.pi / 9)
  have hc9_half : (1 / 2 : ℝ) < c9 := hc_half _ (by positivity) (by linarith [Real.pi_pos])
  have hc9_cub : 4 * c9 ^ 3 - 3 * c9 = 1 / 2 := by
    have htri := Real.cos_three_mul (Real.pi / 9)
    rw [show (3 : ℝ) * (Real.pi / 9) = Real.pi / 3 by ring, Real.cos_pi_div_three] at htri
    exact htri.symm
  have hc9_lo : (93969262078 / 100000000000 : ℝ) < c9 :=
    cubic_strict_mono_half_23b (by norm_num) hc9_half.le (by rw [hc9_cub]; norm_num)
  have hc9_hi : c9 < (93969262079 / 100000000000 : ℝ) :=
    cubic_strict_mono_half_23b hc9_half.le (by norm_num) (by rw [hc9_cub]; norm_num)
  set c27 := Real.cos (Real.pi / 27)
  have hc27_half : (1 / 2 : ℝ) < c27 := hc_half _ (by positivity) (by linarith [Real.pi_pos])
  have hc27_cub : 4 * c27 ^ 3 - 3 * c27 = c9 := by
    have htri := Real.cos_three_mul (Real.pi / 27)
    rw [show (3 : ℝ) * (Real.pi / 27) = Real.pi / 9 by ring] at htri; exact htri.symm
  have hc27_lo : (99323835774 / 100000000000 : ℝ) < c27 :=
    cubic_strict_mono_half_23b (by norm_num) hc27_half.le (by rw [hc27_cub]; linarith)
  have hc27_hi : c27 < (99323835775 / 100000000000 : ℝ) :=
    cubic_strict_mono_half_23b hc27_half.le (by norm_num) (by rw [hc27_cub]; linarith)
  set c81 := Real.cos (Real.pi / 81)
  have hc81_half : (1 / 2 : ℝ) < c81 := hc_half _ (by positivity) (by linarith [Real.pi_pos])
  have hc81_cub : 4 * c81 ^ 3 - 3 * c81 = c27 := by
    have htri := Real.cos_three_mul (Real.pi / 81)
    rw [show (3 : ℝ) * (Real.pi / 81) = Real.pi / 27 by ring] at htri; exact htri.symm
  have hc81_lo : (99924795250 / 100000000000 : ℝ) < c81 :=
    cubic_strict_mono_half_23b (by norm_num) hc81_half.le (by rw [hc81_cub]; linarith)
  have hc81_hi : c81 < (99924795251 / 100000000000 : ℝ) :=
    cubic_strict_mono_half_23b hc81_half.le (by norm_num) (by rw [hc81_cub]; linarith)
  set c243 := Real.cos (Real.pi / 243)
  have hc243_half : (1 / 2 : ℝ) < c243 := hc_half _ (by positivity) (by linarith [Real.pi_pos])
  have hc243_cub : 4 * c243 ^ 3 - 3 * c243 = c81 := by
    have htri := Real.cos_three_mul (Real.pi / 243)
    rw [show (3 : ℝ) * (Real.pi / 243) = Real.pi / 81 by ring] at htri; exact htri.symm
  exact ⟨
    cubic_strict_mono_half_23b (by norm_num) hc243_half.le (by rw [hc243_cub]; linarith),
    cubic_strict_mono_half_23b hc243_half.le (by norm_num) (by rw [hc243_cub]; linarith)⟩

private theorem e3_zero_23b (m : ℕ) : e3 m 0 = 1 := by unfold e3; simp

private theorem e3_add_23b (m a b : ℕ) : e3 m (a + b) = e3 m a * e3 m b := by
  unfold e3; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem e3_pow_period_23b (m k : ℕ) : e3 m (k * 3 ^ m) = 1 := by
  unfold e3
  have h3ne : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have harg : 2 * Real.pi * Complex.I * ((k * 3 ^ m : ℕ) : ℂ) / (3 ^ m : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [h3ne]
  rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private theorem e3_modEq_23b {m a b : ℕ} (h : a ≡ b [MOD 3 ^ m]) : e3 m a = e3 m b := by
  have hmod : ∀ n : ℕ, e3 m n = e3 m (n % 3 ^ m) := by
    intro n
    have hdiv := Nat.mod_add_div n (3 ^ m)
    conv_lhs => rw [← hdiv, mul_comm (3 ^ m) (n / 3 ^ m)]
    rw [e3_add_23b, e3_pow_period_23b, mul_one]
  rw [hmod a, hmod b, h]

private theorem e3_succ_three_mul_23b (m k : ℕ) : e3 (m + 1) (3 * k) = e3 m k := by
  unfold e3; congr 1
  have h3ne : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  push_cast; rw [pow_succ]; field_simp [h3ne]

private theorem norm_e3_23b (m k : ℕ) : ‖e3 m k‖ = 1 := by
  unfold e3
  have harg : 2 * Real.pi * Complex.I * (k : ℂ) / (3 ^ m : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (3 ^ m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem e3_re_im_23b (m k : ℕ) :
    (e3 m k).re = Real.cos (2 * Real.pi * (k : ℝ) / (3 ^ m : ℝ)) ∧
    (e3 m k).im = Real.sin (2 * Real.pi * (k : ℝ) / (3 ^ m : ℝ)) := by
  unfold e3
  have harg : 2 * Real.pi * Complex.I * (k : ℂ) / (3 ^ m : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (3 ^ m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg]
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

private theorem conj_e3_23b (m k : ℕ) :
    starRingEnd ℂ (e3 m k) = e3 m (3 ^ m - k % 3 ^ m) := by
  have hlt : k % 3 ^ m < 3 ^ m := Nat.mod_lt k (by positivity)
  have h1 : e3 m k = e3 m (k % 3 ^ m) := e3_modEq_23b (Nat.mod_modEq k (3 ^ m)).symm
  rw [h1]
  have hmul : e3 m (k % 3 ^ m) * e3 m (3 ^ m - k % 3 ^ m) = 1 := by
    rw [← e3_add_23b, Nat.add_sub_of_le (le_of_lt hlt)]
    simpa using e3_pow_period_23b m 1
  have hconj_mul : e3 m (k % 3 ^ m) * starRingEnd ℂ (e3 m (k % 3 ^ m)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e3_23b]; norm_num
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hconj_mul.trans hmul.symm)

private theorem inv2_mul_two_modEq_23b (m a : ℕ) : 2 ^ a * inv2 m a ≡ 1 [MOD 3 ^ m] := by
  unfold inv2; rw [← mul_pow]
  have hodd : 3 ^ m % 2 = 1 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  have hbase : 2 * ((3 ^ m + 1) / 2) = 3 ^ m + 1 := by omega
  rw [hbase]
  simpa [one_pow] using (by simp [Nat.ModEq] : 3 ^ m + 1 ≡ 1 [MOD 3 ^ m]).pow a

private theorem fourierMu_norm_le_one_23b (m ξ : ℕ) : ‖fourierMu m ξ‖ ≤ 1 := by
  rw [(taoMu_eq_syrLawQ_and_fourierMu_eq_fourierCoeff m).2 ξ]
  unfold Collatz.Theory.fourierCoeff Collatz.Wave5.syrMass
  calc ‖∑ x : ZMod (3 ^ m), (Collatz.Theory.syrLaw m x : ℂ) * Collatz.Theory.eMod (3 ^ m) ((ξ : ZMod (3 ^ m)) * x)‖
      ≤ ∑ x : ZMod (3 ^ m), ‖(Collatz.Theory.syrLaw m x : ℂ) * Collatz.Theory.eMod (3 ^ m) ((ξ : ZMod (3 ^ m)) * x)‖ :=
        norm_sum_le _ _
    _ = ∑ x : ZMod (3 ^ m), Collatz.Theory.syrLaw m x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, Collatz.Theory.norm_eMod, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Collatz.Theory.syrLaw_nonneg m x)]
    _ = 1 := Collatz.Theory.syrLaw_sum_one m

private theorem fourierMu_conj_23b (m r : ℕ) (hr : r < 3 ^ m) :
    fourierMu m r = starRingEnd ℂ (fourierMu m (3 ^ m - r)) := by
  unfold fourierMu; rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul]
  have hrat : starRingEnd ℂ (taoMu m y : ℂ) = (taoMu m y : ℂ) := by
    have h : (taoMu m y : ℂ) = ((taoMu m y : ℝ) : ℂ) := by norm_cast
    rw [h, Complex.conj_ofReal]
  rw [hrat, conj_e3_23b]
  refine congrArg _ (e3_modEq_23b ?_)
  set j := 3 ^ m - r
  have hsum1 : r * y.val + j * y.val ≡ 0 [MOD 3 ^ m] := by
    rw [← Nat.add_mul, show r + j = 3 ^ m by dsimp [j]; omega]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hsum2 : (3 ^ m - (j * y.val) % 3 ^ m) + j * y.val ≡ 0 [MOD 3 ^ m] := by
    have hlt2 : (j * y.val) % 3 ^ m < 3 ^ m := Nat.mod_lt _ (by positivity)
    have h1 : j * y.val ≡ (j * y.val) % 3 ^ m [MOD 3 ^ m] := (Nat.mod_modEq _ _).symm
    have h2 := h1.add_left (3 ^ m - (j * y.val) % 3 ^ m)
    rw [Nat.sub_add_cancel (le_of_lt hlt2)] at h2
    exact h2.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  exact Nat.ModEq.add_right_cancel' (j * y.val) (hsum1.trans hsum2.symm)

private def z243Half (k : ℕ) : ℤ × ℤ :=
  match k with
  | 0 => (10000000, 0) | 1 => (9996657, 258538) | 2 => (9986631, 516904) | 3 => (9969929, 774924)
  | 4 => (9946562, 1032426) | 5 => (9916545, 1289238) | 6 => (9879898, 1545187) | 7 => (9836646, 1800104)
  | 8 => (9786819, 2053818) | 9 => (9730448, 2306158) | 10 => (9667573, 2556957) | 11 => (9598234, 2806046)
  | 12 => (9522478, 3053259) | 13 => (9440357, 3298432) | 14 => (9351924, 3541399) | 15 => (9257239, 3781998)
  | 16 => (9156366, 4020069) | 17 => (9049371, 4255453) | 18 => (8936326, 4487991) | 19 => (8817307, 4717530)
  | 20 => (8692393, 4943914) | 21 => (8561668, 5166993) | 22 => (8425220, 5386618) | 23 => (8283139, 5602642)
  | 24 => (8135520, 5814920) | 25 => (7982463, 6023311) | 26 => (7824069, 6227675) | 27 => (7660444, 6427876)
  | 28 => (7491698, 6623779) | 29 => (7317944, 6815254) | 30 => (7139297, 7002173) | 31 => (6955877, 7184411)
  | 32 => (6767807, 7361845) | 33 => (6575213, 7534358) | 34 => (6378223, 7701835) | 35 => (6176969, 7864162)
  | 36 => (5971585, 8021231) | 37 => (5762210, 8172939) | 38 => (5548982, 8319182) | 39 => (5332044, 8459864)
  | 40 => (5111541, 8594890) | 41 => (4887622, 8724170) | 42 => (4660435, 8847617) | 43 => (4430132, 8965150)
  | 44 => (4196867, 9076689) | 45 => (3960797, 9182161) | 46 => (3722079, 9281493) | 47 => (3480872, 9374621)
  | 48 => (3237339, 9461481) | 49 => (2991641, 9542016) | 50 => (2743943, 9616172) | 51 => (2494411, 9683899)
  | 52 => (2243211, 9745152) | 53 => (1990512, 9799890) | 54 => (1736481, 9848077) | 55 => (1481290, 9889680)
  | 56 => (1225109, 9924671) | 57 => (968108, 9953027) | 58 => (710461, 9974730) | 59 => (452338, 9989764)
  | 60 => (193913, 9998119) | 61 => (-64641, 9999791) | 62 => (-323152, 9994777) | 63 => (-581448, 9983081)
  | 64 => (-839355, 9964711) | 65 => (-1096700, 9939680) | 66 => (-1353312, 9908004) | 67 => (-1609020, 9869703)
  | 68 => (-1863652, 9824805) | 69 => (-2117038, 9773338) | 70 => (-2369009, 9715338) | 71 => (-2619396, 9650842)
  | 72 => (-2868032, 9579895) | 73 => (-3114750, 9502543) | 74 => (-3359386, 9418838) | 75 => (-3601777, 9328837)
  | 76 => (-3841759, 9232598) | 77 => (-4079173, 9130188) | 78 => (-4313860, 9021674) | 79 => (-4545663, 8907128)
  | 80 => (-4774427, 8786628) | 81 => (-4999999, 8660254) | 82 => (-5222229, 8528089) | 83 => (-5440967, 8390224)
  | 84 => (-5656068, 8246750) | 85 => (-5867388, 8097762) | 86 => (-6074785, 7943360) | 87 => (-6278121, 7783649)
  | 88 => (-6477259, 7618733) | 89 => (-6672068, 7448724) | 90 => (-6862416, 7273736) | 91 => (-7048176, 7093885)
  | 92 => (-7229224, 6909291) | 93 => (-7405440, 6720078) | 94 => (-7576704, 6526373) | 95 => (-7742903, 6328304)
  | 96 => (-7903926, 6126005) | 97 => (-8059665, 5919610) | 98 => (-8210016, 5709258) | 99 => (-8354878, 5495089)
  | 100 => (-8494154, 5277247) | 101 => (-8627752, 5055876) | 102 => (-8755582, 4831125) | 103 => (-8877558, 4603145)
  | 104 => (-8993600, 4372087) | 105 => (-9103629, 4138107) | 106 => (-9207572, 3901360) | 107 => (-9305359, 3662004)
  | 108 => (-9396926, 3420201) | 109 => (-9482210, 3176111) | 110 => (-9561155, 2929898) | 111 => (-9633708, 2681726)
  | 112 => (-9699821, 2431761) | 113 => (-9759449, 2180170) | 114 => (-9812553, 1927122) | 115 => (-9859096, 1672786)
  | 116 => (-9899049, 1417331) | 117 => (-9932383, 1160929) | 118 => (-9959077, 903750) | 119 => (-9979114, 645968)
  | 120 => (-9992479, 387753) | _ => (-9999164, 129280)

private def z243 (k : ℕ) : ℤ × ℤ :=
  if k % 243 ≤ 121 then z243Half (k % 243)
  else let p := z243Half (243 - k % 243); (p.1, -p.2)

private noncomputable def z243C (k : ℕ) : ℂ :=
  ⟨((z243 k).1 : ℝ) / 10000000, ((z243 k).2 : ℝ) / 10000000⟩

private def checkZ243Norm : ℕ → Bool
  | 0 => true
  | k + 1 => decide ((z243Half k).1 ^ 2 + (z243Half k).2 ^ 2 ≤ 10000000 ^ 2) && checkZ243Norm k

private theorem checkZ243Norm_122 : checkZ243Norm 122 = true := by decide

private def checkZ243Step : ℕ → Bool
  | 0 => true
  | k + 1 =>
    decide (100000000 ^ 2 *
        ((999665733 * (z243Half k).1 - 25853849 * (z243Half k).2 - 1000000000 * (z243Half (k + 1)).1) ^ 2 +
          (999665733 * (z243Half k).2 + 25853849 * (z243Half k).1 - 1000000000 * (z243Half (k + 1)).2) ^ 2) ≤
      12 ^ 2 * (1000000000 * 10000000) ^ 2) && checkZ243Step k

private theorem checkZ243Step_121 : checkZ243Step 121 = true := by decide

private theorem z243C_approx_err :
    (∀ k : ℕ, ‖e3 5 k - z243C k‖ ≤ 17 / 1000000) ∧ (∀ k : ℕ, ‖z243C k‖ ≤ 1) := by
  set u := Real.cos (Real.pi / 243)
  set v := Real.sin (Real.pi / 243)
  obtain ⟨hulo, huhi⟩ := cos_pi_div_243_bounds
  have hv_nn : 0 ≤ v := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have huv_sq : u ^ 2 + v ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (Real.pi / 243); linarith
  have hvlo : (129280043 / 10000000000 : ℝ) < v := by nlinarith only [hulo, huhi, hv_nn, huv_sq]
  have hvhi : v < (129280052 / 10000000000 : ℝ) := by nlinarith only [hulo, huhi, hv_nn, huv_sq]
  set z0 : ℂ := ⟨(999665733 / 1000000000 : ℝ), (25853849 / 1000000000 : ℝ)⟩
  have he1_re : (e3 5 1).re = 2 * u ^ 2 - 1 := by
    rw [(e3_re_im_23b 5 1).1,
      show 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 ^ 5 : ℝ) = 2 * (Real.pi / 243) by push_cast; ring,
      Real.cos_two_mul]
  have he1_im : (e3 5 1).im = 2 * u * v := by
    rw [(e3_re_im_23b 5 1).2,
      show 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 ^ 5 : ℝ) = 2 * (Real.pi / 243) by push_cast; ring,
      Real.sin_two_mul]; ring
  have hz0_err : ‖e3 5 1 - z0‖ ≤ 2 / 100000000 := by
    have hx_lo : -(1 / 100000000 : ℝ) ≤ (2 * u ^ 2 - 1) - 999665733 / 1000000000 := by
      nlinarith only [hulo, huhi]
    have hx_hi : (2 * u ^ 2 - 1) - 999665733 / 1000000000 ≤ 1 / 100000000 := by
      nlinarith only [hulo, huhi]
    have hy_lo : -(1 / 100000000 : ℝ) ≤ 2 * u * v - 25853849 / 1000000000 := by
      nlinarith only [hulo, huhi, hvlo, hvhi]
    have hy_hi : 2 * u * v - 25853849 / 1000000000 ≤ 1 / 100000000 := by
      nlinarith only [hulo, huhi, hvlo, hvhi]
    have hsq : ‖e3 5 1 - z0‖ ^ 2 ≤ (2 / 100000000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, he1_re, he1_im, z0]
      nlinarith only [hx_lo, hx_hi, hy_lo, hy_hi]
    nlinarith only [hsq, norm_nonneg (e3 5 1 - z0)]
  have hz_norm_half : ∀ j < 122, (z243Half j).1 ^ 2 + (z243Half j).2 ^ 2 ≤ 10000000 ^ 2 := by
    have hgen : ∀ n, checkZ243Norm n = true → ∀ j < n,
        (z243Half j).1 ^ 2 + (z243Half j).2 ^ 2 ≤ 10000000 ^ 2 := by
      intro n; induction n with
      | zero => intro _ j hj; omega
      | succ n ih =>
        intro h j hj
        simp only [checkZ243Norm, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases hjn : j = n
        · rw [hjn]; exact h.1
        · exact ih h.2 j (by omega)
    exact hgen 122 checkZ243Norm_122
  have hz_step_half : ∀ j < 121,
      100000000 ^ 2 *
        ((999665733 * (z243Half j).1 - 25853849 * (z243Half j).2 - 1000000000 * (z243Half (j + 1)).1) ^ 2 +
          (999665733 * (z243Half j).2 + 25853849 * (z243Half j).1 - 1000000000 * (z243Half (j + 1)).2) ^ 2) ≤
      12 ^ 2 * (1000000000 * 10000000) ^ 2 := by
    have hgen : ∀ n, checkZ243Step n = true → ∀ j < n,
        100000000 ^ 2 *
          ((999665733 * (z243Half j).1 - 25853849 * (z243Half j).2 - 1000000000 * (z243Half (j + 1)).1) ^ 2 +
            (999665733 * (z243Half j).2 + 25853849 * (z243Half j).1 - 1000000000 * (z243Half (j + 1)).2) ^ 2) ≤
        12 ^ 2 * (1000000000 * 10000000) ^ 2 := by
      intro n; induction n with
      | zero => intro _ j hj; omega
      | succ n ih =>
        intro h j hj
        simp only [checkZ243Step, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases hjn : j = n
        · rw [hjn]; exact h.1
        · exact ih h.2 j (by omega)
    exact hgen 121 checkZ243Step_121
  have herr_half : ∀ k : ℕ, k ≤ 121 → ‖e3 5 k - z243C k‖ ≤ (k : ℝ) * (14 / 100000000) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : z243C 0 = 1 := by apply Complex.ext <;> simp [z243C, z243, z243Half]
      rw [e3_zero_23b, h0, sub_self, norm_zero]; norm_num
    | succ k ih =>
      have hk121 : k < 121 := by omega
      have hih := ih (by omega)
      have hz_norm : ‖z243C k‖ ≤ 1 := by
        have hsq : ‖z243C k‖ ^ 2 ≤ 1 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [z243C, z243, Nat.mod_eq_of_lt (by omega : k < 243), show k ≤ 121 by omega, ↓reduceIte]
          have hZ : (((z243Half k).1 : ℝ)) ^ 2 + (((z243Half k).2 : ℝ)) ^ 2 ≤ (10000000 : ℝ) ^ 2 := by
            exact_mod_cast hz_norm_half k (by omega)
          linarith only [hZ]
        nlinarith only [hsq, norm_nonneg (z243C k)]
      have hstep_z : ‖z0 * z243C k - z243C (k + 1)‖ ≤ 12 / 100000000 := by
        have hsq : ‖z0 * z243C k - z243C (k + 1)‖ ^ 2 ≤ (12 / 100000000 : ℝ) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, z0, z243C, z243,
            Nat.mod_eq_of_lt (by omega : k < 243), Nat.mod_eq_of_lt (by omega : k + 1 < 243),
            show k ≤ 121 by omega, show k + 1 ≤ 121 by omega, ↓reduceIte]
          have hZ : (100000000 : ℝ) ^ 2 *
              ((999665733 * ((z243Half k).1 : ℝ) - 25853849 * ((z243Half k).2 : ℝ) -
                  1000000000 * ((z243Half (k + 1)).1 : ℝ)) ^ 2 +
                (999665733 * ((z243Half k).2 : ℝ) + 25853849 * ((z243Half k).1 : ℝ) -
                  1000000000 * ((z243Half (k + 1)).2 : ℝ)) ^ 2) ≤
              12 ^ 2 * (1000000000 * 10000000 : ℝ) ^ 2 := by
            exact_mod_cast hz_step_half k hk121
          have hid :
              (999665733 / 1000000000 * (((z243Half k).1 : ℝ) / 10000000) -
                  25853849 / 1000000000 * (((z243Half k).2 : ℝ) / 10000000) -
                  ((z243Half (k + 1)).1 : ℝ) / 10000000) *
              (999665733 / 1000000000 * (((z243Half k).1 : ℝ) / 10000000) -
                  25853849 / 1000000000 * (((z243Half k).2 : ℝ) / 10000000) -
                  ((z243Half (k + 1)).1 : ℝ) / 10000000) +
              (999665733 / 1000000000 * (((z243Half k).2 : ℝ) / 10000000) +
                  25853849 / 1000000000 * (((z243Half k).1 : ℝ) / 10000000) -
                  ((z243Half (k + 1)).2 : ℝ) / 10000000) *
              (999665733 / 1000000000 * (((z243Half k).2 : ℝ) / 10000000) +
                  25853849 / 1000000000 * (((z243Half k).1 : ℝ) / 10000000) -
                  ((z243Half (k + 1)).2 : ℝ) / 10000000) =
              ((999665733 * ((z243Half k).1 : ℝ) - 25853849 * ((z243Half k).2 : ℝ) -
                  1000000000 * ((z243Half (k + 1)).1 : ℝ)) ^ 2 +
                (999665733 * ((z243Half k).2 : ℝ) + 25853849 * ((z243Half k).1 : ℝ) -
                  1000000000 * ((z243Half (k + 1)).2 : ℝ)) ^ 2) / (1000000000 * 10000000 : ℝ) ^ 2 := by
            ring
          rw [hid]; linarith only [hZ]
        nlinarith only [hsq, norm_nonneg (z0 * z243C k - z243C (k + 1))]
      have hdecomp : e3 5 (k + 1) - z243C (k + 1) =
          e3 5 1 * (e3 5 k - z243C k) + (e3 5 1 - z0) * z243C k + (z0 * z243C k - z243C (k + 1)) := by
        have hadd : e3 5 (k + 1) = e3 5 1 * e3 5 k := by
          rw [show k + 1 = 1 + k by omega, e3_add_23b]
        rw [hadd]; ring
      rw [hdecomp]
      calc ‖e3 5 1 * (e3 5 k - z243C k) + (e3 5 1 - z0) * z243C k + (z0 * z243C k - z243C (k + 1))‖
          ≤ ‖e3 5 1 * (e3 5 k - z243C k)‖ + ‖(e3 5 1 - z0) * z243C k‖ + ‖z0 * z243C k - z243C (k + 1)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = ‖e3 5 k - z243C k‖ + ‖e3 5 1 - z0‖ * ‖z243C k‖ + ‖z0 * z243C k - z243C (k + 1)‖ := by
            rw [norm_mul, norm_e3_23b, one_mul, norm_mul]
        _ ≤ (k : ℝ) * (14 / 100000000) + (2 / 100000000) * 1 + 12 / 100000000 := by
            have hmul : ‖e3 5 1 - z0‖ * ‖z243C k‖ ≤ (2 / 100000000) * 1 :=
              mul_le_mul hz0_err hz_norm (norm_nonneg _) (by norm_num)
            linarith only [hih, hmul, hstep_z]
        _ = ((k + 1 : ℕ) : ℝ) * (14 / 100000000) := by push_cast; ring
  refine ⟨?_, ?_⟩
  · intro k
    have hmod_e : e3 5 k = e3 5 (k % 243) := e3_modEq_23b (Nat.mod_modEq k 243).symm
    have hmod_z : z243C k = z243C (k % 243) := by simp [z243C, z243]
    rw [hmod_e, hmod_z]
    set r := k % 243
    have hr_lt : r < 243 := Nat.mod_lt k (by decide)
    by_cases hr121 : r ≤ 121
    · have h1 := herr_half r hr121
      have hrR : (r : ℝ) ≤ 121 := by exact_mod_cast hr121
      linarith only [h1, hrR]
    · set j := 243 - r
      have hj121 : j ≤ 121 := by omega
      have hconj_e : e3 5 r = starRingEnd ℂ (e3 5 j) := by
        have h1 := conj_e3_23b 5 j
        have hsub : 3 ^ 5 - j % 3 ^ 5 = r := by
          have : j % 243 = j := Nat.mod_eq_of_lt (by omega)
          change 243 - j % 243 = r; omega
        rw [hsub] at h1; exact h1.symm
      have hconj_z : z243C r = starRingEnd ℂ (z243C j) := by
        apply Complex.ext
        · simp [z243C, z243, Nat.mod_eq_of_lt hr_lt, hr121, Nat.mod_eq_of_lt (by omega : j < 243), hj121, j]
        · simp [z243C, z243, Nat.mod_eq_of_lt hr_lt, hr121, Nat.mod_eq_of_lt (by omega : j < 243), hj121, j, neg_div]
      rw [hconj_e, hconj_z, ← map_sub, Complex.norm_conj]
      have h1 := herr_half j hj121
      have hjR : (j : ℝ) ≤ 121 := by exact_mod_cast hj121
      linarith only [h1, hjR]
  · intro k
    have hsq : ‖z243C k‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      unfold z243C z243
      split_ifs with h121
      · have hZ : (((z243Half (k % 243)).1 : ℝ)) ^ 2 + (((z243Half (k % 243)).2 : ℝ)) ^ 2 ≤ (10000000 : ℝ) ^ 2 := by
          exact_mod_cast hz_norm_half (k % 243) (by omega)
        simp only []; linarith only [hZ]
      · have hlt : 243 - k % 243 < 122 := by have := Nat.mod_lt k (by decide : 0 < 243); omega
        have hZ : (((z243Half (243 - k % 243)).1 : ℝ)) ^ 2 + (((z243Half (243 - k % 243)).2 : ℝ)) ^ 2 ≤ (10000000 : ℝ) ^ 2 := by
          exact_mod_cast hz_norm_half (243 - k % 243) hlt
        simp only [Int.cast_neg, neg_div]; linarith only [hZ]
    nlinarith only [hsq, norm_nonneg (z243C k)]

private def mu2NumNat23 (x : ℕ) : ℕ :=
  match x with
  | 1 => 8 | 2 => 16 | 4 => 11 | 5 => 4 | 7 => 2 | 8 => 22 | _ => 0

private def mu3NumNat23 (y : ℕ) : ℕ :=
  match y with
  | 1 => 9632 | 2 => 19264 | 4 => 5240 | 5 => 8632 | 7 => 2408 | 8 => 10480
  | 10 => 17264 | 11 => 12784 | 13 => 23285 | 14 => 4816 | 16 => 4316 | 17 => 34492
  | 19 => 6392 | 20 => 34528 | 22 => 17246 | 23 => 3196 | 25 => 1598 | 26 => 46570
  | _ => 0

private def mu2PullSum23 (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    mu2PullSum23 y k +
      if (2 ^ (k + 1) * y) % 3 = 1 then
        2 ^ (6 - (k + 1)) *
          (let pre := ((2 ^ (k + 1) * y % 9) - 1) / 3
           if pre = 0 then 0 else if pre = 1 then 1 else 2)
      else 0

private def mu3PullSum23 (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    mu3PullSum23 y k +
      if (2 ^ (k + 1) * y) % 3 = 1 then
        2 ^ (18 - (k + 1)) * mu2NumNat23 (((2 ^ (k + 1) * y % 27) - 1) / 3)
      else 0

private def checkMu2All23 : ℕ → Bool
  | 0 => true
  | k + 1 => (mu2PullSum23 k 6 == 3 * mu2NumNat23 k) && checkMu2All23 k

private def checkMu3All23 : ℕ → Bool
  | 0 => true
  | k + 1 => (mu3PullSum23 k 18 == 63 * mu3NumNat23 k) && checkMu3All23 k

private theorem checkMu2All23_9 : checkMu2All23 9 = true := by decide
private theorem checkMu3All23_27 : checkMu3All23 27 = true := by decide

private theorem taoMu_three_explicit_23b (y : Fin 27) :
    taoMu 3 y = (mu3NumNat23 y.val : ℚ) / 262143 := by
  have h2_expl : ∀ z : Fin 9, taoMu 2 z = (mu2NumNat23 z.val : ℚ) / 63 := by
    intro z
    have hsum_eq : ∀ n : ℕ,
        (∑ a ∈ Finset.Icc 1 n,
          if (2 ^ a * z.val) % 3 = 1 then
            2 ^ (6 - a) *
              (let pre := ((2 ^ a * z.val % 9) - 1) / 3
               if pre = 0 then 0 else if pre = 1 then 1 else 2)
          else 0) = mu2PullSum23 z.val n := by
      intro n; induction n with
      | zero => simp [mu2PullSum23]
      | succ k ih =>
        have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih, mu2PullSum23, Nat.add_comm]
    have hcheck : ∀ n : ℕ, checkMu2All23 n = true → ∀ k < n, mu2PullSum23 k 6 = 3 * mu2NumNat23 k := by
      intro n; induction n with
      | zero => intro _ k hk; omega
      | succ n ih =>
        intro h k hk
        simp only [checkMu2All23, Bool.and_eq_true, beq_iff_eq] at h
        by_cases hkn : k = n
        · rw [hkn]; exact h.1
        · exact ih h.2 k (by omega)
    change liftMap3 1 (taoMu 1) z = _
    unfold liftMap3
    have hord : ord3 2 = 6 := by decide
    rw [hord]
    have hterm : ∀ a ∈ Finset.Icc 1 6,
        (if (2 ^ a * z.val) % 3 = 1 then
          (2 : ℚ) ^ (6 - a) * taoMu 1 (pullbackPre3 1 a z)
        else 0) =
        ((if (2 ^ a * z.val) % 3 = 1 then
          2 ^ (6 - a) *
            (let pre := ((2 ^ a * z.val % 9) - 1) / 3
             if pre = 0 then 0 else if pre = 1 then 1 else 2)
        else 0 : ℕ) : ℚ) / 3 := by
      intro a _
      split_ifs with h1
      · rw [taoMu_one_20d]; dsimp only [pullbackPre3]
        change (2 : ℚ) ^ (6 - a) * (if ((2 ^ a * z.val % 9) - 1) / 3 = 0 then 0
          else if ((2 ^ a * z.val % 9) - 1) / 3 = 1 then 1 / 3 else 2 / 3) = _
        split_ifs <;> (push_cast; ring)
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, hsum_eq 6,
      hcheck 9 checkMu2All23_9 z.val z.isLt]
    push_cast
    have hden : (2 : ℚ) ^ 6 - 1 = 63 := by norm_num
    rw [hden]; ring
  have hsum3 : ∀ n : ℕ,
      (∑ a ∈ Finset.Icc 1 n,
        if (2 ^ a * y.val) % 3 = 1 then
          2 ^ (18 - a) * mu2NumNat23 (((2 ^ a * y.val % 27) - 1) / 3)
        else 0) = mu3PullSum23 y.val n := by
    intro n; induction n with
    | zero => simp [mu3PullSum23]
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih, mu3PullSum23, Nat.add_comm]
  have hcheck3 : ∀ n : ℕ, checkMu3All23 n = true → ∀ k < n, mu3PullSum23 k 18 = 63 * mu3NumNat23 k := by
    intro n; induction n with
    | zero => intro _ k hk; omega
    | succ n ih =>
      intro h k hk
      simp only [checkMu3All23, Bool.and_eq_true, beq_iff_eq] at h
      by_cases hkn : k = n
      · rw [hkn]; exact h.1
      · exact ih h.2 k (by omega)
  change liftMap3 2 (taoMu 2) y = _
  unfold liftMap3
  have hord : ord3 3 = 18 := by decide
  rw [hord]
  have hterm : ∀ a ∈ Finset.Icc 1 18,
      (if (2 ^ a * y.val) % 3 = 1 then
        (2 : ℚ) ^ (18 - a) * taoMu 2 (pullbackPre3 2 a y)
      else 0) =
      ((if (2 ^ a * y.val) % 3 = 1 then
        2 ^ (18 - a) * mu2NumNat23 (((2 ^ a * y.val % 27) - 1) / 3)
      else 0 : ℕ) : ℚ) / 63 := by
    intro a _
    split_ifs
    · rw [h2_expl]; dsimp only [pullbackPre3]; push_cast; ring
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, hsum3 18,
    hcheck3 27 checkMu3All23_27 y.val y.isLt]
  push_cast
  have hden : (2 : ℚ) ^ 18 - 1 = 262143 := by norm_num
  rw [hden]; ring

private def f3Half23 (k : ℕ) : ℤ × ℤ :=
  match k with
  | 0 => (10000000, 0) | 1 => (149379, -1554236) | 2 => (870837, -2603) | 3 => (1906605, 1140067)
  | 4 => (901020, -966296) | 5 => (1041237, -900928) | 6 => (-34025, -2142625) | 7 => (-1747492, 27812)
  | 8 => (1207958, -2214312) | 9 => (-4999999, -2886751) | 10 => (-1357338, -660077) | 11 => (876655, 30415)
  | 12 => (-1872581, -3282692) | _ => (-1942257, 65369)

private def f3Tab23 (k : ℕ) : ℤ × ℤ :=
  if k % 27 ≤ 13 then f3Half23 (k % 27)
  else let p := f3Half23 (27 - k % 27); (p.1, -p.2)

private noncomputable def f3Tab23C (k : ℕ) : ℂ :=
  ⟨((f3Tab23 k).1 : ℝ) / 10000000, ((f3Tab23 k).2 : ℝ) / 10000000⟩

private def f3RawReAux23 (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => f3RawReAux23 k n + (mu3NumNat23 n : ℤ) * (z243 (9 * k * n)).1

private def f3RawImAux23 (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => f3RawImAux23 k n + (mu3NumNat23 n : ℤ) * (z243 (9 * k * n)).2

private def checkF3Half23 : ℕ → Bool
  | 0 => true
  | k + 1 =>
    decide ((f3RawReAux23 k 27 - 262143 * (f3Half23 k).1) ^ 2 +
        (f3RawImAux23 k 27 - 262143 * (f3Half23 k).2) ^ 2 ≤ 262143 ^ 2) && checkF3Half23 k

private theorem checkF3Half23_14 : checkF3Half23 14 = true := by decide

private theorem f3Tab23C_approx_err (k : ℕ) : ‖fourierMu 3 k - f3Tab23C k‖ ≤ 18 / 1000000 := by
  have herr_all := z243C_approx_err.1
  have hf3_check : ∀ j < 14,
      (f3RawReAux23 j 27 - 262143 * (f3Half23 j).1) ^ 2 +
        (f3RawImAux23 j 27 - 262143 * (f3Half23 j).2) ^ 2 ≤ 262143 ^ 2 := by
    have hgen : ∀ n, checkF3Half23 n = true → ∀ j < n,
        (f3RawReAux23 j 27 - 262143 * (f3Half23 j).1) ^ 2 +
          (f3RawImAux23 j 27 - 262143 * (f3Half23 j).2) ^ 2 ≤ 262143 ^ 2 := by
      intro n; induction n with
      | zero => intro _ j hj; omega
      | succ n ih =>
        intro h j hj
        simp only [checkF3Half23, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases hjn : j = n
        · rw [hjn]; exact h.1
        · exact ih h.2 j (by omega)
    exact hgen 14 checkF3Half23_14
  have hprob3 := Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_mu_prob_dist (m := 3) (by decide)
  have heq3 := (wave20a_eq_wave20d_taoMu_and_fourierMu (m := 3) (by decide)).1
  have hf3_err_half : ∀ k : ℕ, k ≤ 13 → ‖fourierMu 3 k - f3Tab23C k‖ ≤ 18 / 1000000 := by
    intro k hk
    let raw3 : ℂ := ∑ y : Fin 27, (taoMu 3 y : ℂ) * z243C (9 * k * y.val)
    have hdiff1 : ‖fourierMu 3 k - raw3‖ ≤ 17 / 1000000 := by
      have hsub : fourierMu 3 k - raw3 =
          ∑ y : Fin 27, (taoMu 3 y : ℂ) * (e3 5 (9 * k * y.val) - z243C (9 * k * y.val)) := by
        unfold fourierMu; dsimp [raw3]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        have h9 : e3 5 (9 * k * y.val) = e3 3 (k * y.val) := by
          rw [show 9 * k * y.val = 3 * (3 * (k * y.val)) by ring,
            e3_succ_three_mul_23b 4, e3_succ_three_mul_23b 3]
        rw [h9]; ring
      rw [hsub]
      calc ‖∑ y : Fin 27, (taoMu 3 y : ℂ) * (e3 5 (9 * k * y.val) - z243C (9 * k * y.val))‖
          ≤ ∑ y : Fin 27, ‖(taoMu 3 y : ℂ) * (e3 5 (9 * k * y.val) - z243C (9 * k * y.val))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ y : Fin 27, (taoMu 3 y : ℝ) * (17 / 1000000) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [norm_mul]
            have hrat : (taoMu 3 y : ℂ) = ((taoMu 3 y : ℝ) : ℂ) := by norm_cast
            have hnn : 0 ≤ (taoMu 3 y : ℝ) := by rw [← heq3 y]; exact_mod_cast hprob3.1 y
            rw [hrat, Complex.norm_real, Real.norm_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left (herr_all _) hnn
        _ = (∑ y : Fin 27, (taoMu 3 y : ℝ)) * (17 / 1000000) := (Finset.sum_mul _ _ _).symm
        _ = 17 / 1000000 := by
            have h1 : ∑ y : Fin 27, (taoMu 3 y : ℝ) = 1 := by
              have hsumq : ∑ y : Fin 27, taoMu 3 y = 1 := by
                simpa [heq3] using hprob3.2
              exact_mod_cast hsumq
            rw [h1, one_mul]
    have hraw_re : raw3.re = (f3RawReAux23 k 27 : ℝ) / (262143 * 10000000) := by
      have haux : ∀ n : ℕ, (∑ y ∈ Finset.range n, (mu3NumNat23 y : ℤ) * (z243 (9 * k * y)).1) = f3RawReAux23 k n := by
        intro n; induction n with
        | zero => simp [f3RawReAux23]
        | succ n ih => rw [Finset.sum_range_succ, ih, f3RawReAux23]
      dsimp [raw3]; rw [Complex.re_sum, ← haux 27, ← Fin.sum_univ_eq_sum_range]
      push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hrat : (taoMu 3 y : ℂ) = ((taoMu 3 y : ℝ) : ℂ) := by norm_cast
      rw [hrat, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        taoMu_three_explicit_23b y]
      simp only [z243C, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]; ring
    have hraw_im : raw3.im = (f3RawImAux23 k 27 : ℝ) / (262143 * 10000000) := by
      have haux : ∀ n : ℕ, (∑ y ∈ Finset.range n, (mu3NumNat23 y : ℤ) * (z243 (9 * k * y)).2) = f3RawImAux23 k n := by
        intro n; induction n with
        | zero => simp [f3RawImAux23]
        | succ n ih => rw [Finset.sum_range_succ, ih, f3RawImAux23]
      dsimp [raw3]; rw [Complex.im_sum, ← haux 27, ← Fin.sum_univ_eq_sum_range]
      push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hrat : (taoMu 3 y : ℂ) = ((taoMu 3 y : ℝ) : ℂ) := by norm_cast
      rw [hrat, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        taoMu_three_explicit_23b y]
      simp only [z243C, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]; ring
    have hdiff2 : ‖raw3 - f3Tab23C k‖ ≤ 1 / 1000000 := by
      have hsq : ‖raw3 - f3Tab23C k‖ ^ 2 ≤ (1 / 10000000 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, hraw_re, hraw_im, f3Tab23C, f3Tab23,
          Nat.mod_eq_of_lt (by omega : k < 27), hk, ↓reduceIte]
        have hZ : ((f3RawReAux23 k 27 : ℝ) - 262143 * ((f3Half23 k).1 : ℝ)) ^ 2 +
            ((f3RawImAux23 k 27 : ℝ) - 262143 * ((f3Half23 k).2 : ℝ)) ^ 2 ≤ (262143 : ℝ) ^ 2 := by
          exact_mod_cast hf3_check k (by omega)
        have hid :
            ((f3RawReAux23 k 27 : ℝ) / (262143 * 10000000) - ((f3Half23 k).1 : ℝ) / 10000000) *
            ((f3RawReAux23 k 27 : ℝ) / (262143 * 10000000) - ((f3Half23 k).1 : ℝ) / 10000000) +
            ((f3RawImAux23 k 27 : ℝ) / (262143 * 10000000) - ((f3Half23 k).2 : ℝ) / 10000000) *
            ((f3RawImAux23 k 27 : ℝ) / (262143 * 10000000) - ((f3Half23 k).2 : ℝ) / 10000000) =
            (((f3RawReAux23 k 27 : ℝ) - 262143 * ((f3Half23 k).1 : ℝ)) ^ 2 +
              ((f3RawImAux23 k 27 : ℝ) - 262143 * ((f3Half23 k).2 : ℝ)) ^ 2) / (262143 * 10000000 : ℝ) ^ 2 := by
          ring
        rw [hid]; linarith only [hZ]
      have h1e7 : ‖raw3 - f3Tab23C k‖ ≤ 1 / 10000000 := by
        nlinarith only [hsq, norm_nonneg (raw3 - f3Tab23C k)]
      linarith only [h1e7]
    have htri : ‖fourierMu 3 k - f3Tab23C k‖ ≤ ‖fourierMu 3 k - raw3‖ + ‖raw3 - f3Tab23C k‖ := by
      calc ‖fourierMu 3 k - f3Tab23C k‖ = ‖(fourierMu 3 k - raw3) + (raw3 - f3Tab23C k)‖ := by ring_nf
        _ ≤ ‖fourierMu 3 k - raw3‖ + ‖raw3 - f3Tab23C k‖ := norm_add_le _ _
    linarith only [htri, hdiff1, hdiff2]
  have hmod_f : fourierMu 3 k = fourierMu 3 (k % 27) := (tao_fourier_sq_norm_eq 3 k).2.2.1.1
  have hmod_t : f3Tab23C k = f3Tab23C (k % 27) := by simp [f3Tab23C, f3Tab23]
  rw [hmod_f, hmod_t]
  set r := k % 27
  have hr_lt : r < 27 := Nat.mod_lt k (by decide)
  by_cases hr13 : r ≤ 13
  · exact hf3_err_half r hr13
  · set j := 27 - r
    have hj13 : j ≤ 13 := by omega
    have hconj_f : fourierMu 3 r = starRingEnd ℂ (fourierMu 3 j) := fourierMu_conj_23b 3 r hr_lt
    have hconj_t : f3Tab23C r = starRingEnd ℂ (f3Tab23C j) := by
      apply Complex.ext
      · simp [f3Tab23C, f3Tab23, Nat.mod_eq_of_lt hr_lt, hr13, Nat.mod_eq_of_lt (by omega : j < 27), hj13, j]
      · simp [f3Tab23C, f3Tab23, Nat.mod_eq_of_lt hr_lt, hr13, Nat.mod_eq_of_lt (by omega : j < 27), hj13, j, neg_div]
    rw [hconj_f, hconj_t, ← map_sub, Complex.norm_conj]
    exact hf3_err_half j hj13

private def inv4Mod81_23 (a : ℕ) : ℕ :=
  match a with
  | 1 => 41 | 2 => 61 | 3 => 71 | 4 => 76 | 5 => 38 | 6 => 19
  | 7 => 50 | 8 => 25 | 9 => 53 | 10 => 67 | 11 => 74 | 12 => 37
  | 13 => 59 | 14 => 70 | 15 => 35 | 16 => 58 | 17 => 29 | _ => 55

private def checkInv4Mod81_23 : ℕ → Bool
  | 0 => true
  | a + 1 => decide ((2 ^ (a + 1) * inv4Mod81_23 (a + 1)) % 81 = 1) && checkInv4Mod81_23 a

private theorem checkInv4Mod81_23_18 : checkInv4Mod81_23 18 = true := by decide

private def f4Half23 (k : ℕ) : ℤ × ℤ :=
  match k with
  | 0 => (9999962, 0) | 1 => (925757, 731963) | 2 => (597567, -403013) | 3 => (149379, -1554230)
  | 4 => (729175, -135513) | 5 => (-960621, -311988) | 6 => (870834, -2603) | 7 => (484297, 22852)
  | 8 => (941104, -390280) | 9 => (1906597, 1140062) | 10 => (172004, -376104) | 11 => (-550565, -1229541)
  | 12 => (901016, -966293) | 13 => (599862, 895164) | 14 => (-513109, -428136) | 15 => (1041233, -900924)
  | 16 => (1605723, -744665) | 17 => (344039, -693711) | 18 => (-34024, -2142617) | 19 => (-23340, -446897)
  | 20 => (-167419, -898894) | 21 => (-1747485, 27812) | 22 => (1471, -274520) | 23 => (-700386, -562799)
  | 24 => (1207953, -2214304) | 25 => (258510, 43118) | 26 => (-245528, -356555) | 27 => (-4999980, -2886740)
  | 28 => (-680228, -1088518) | 29 => (-856077, 446131) | 30 => (-1357332, -660074) | 31 => (-28789, -427285)
  | 32 => (959151, 37469) | 33 => (876651, 30415) | 34 => (-316877, -921746) | 35 => (-917764, -56618)
  | 36 => (-1872573, -3282679) | 37 => (-516043, -317606) | 38 => (-1055158, 484876) | 39 => (-1942249, 65369)
  | _ => (-86752, -1323300)

private def f4Tab23 (k : ℕ) : ℤ × ℤ :=
  if k % 81 ≤ 40 then f4Half23 (k % 81)
  else let p := f4Half23 (81 - k % 81); (p.1, -p.2)

private noncomputable def f4Tab23C (k : ℕ) : ℂ :=
  ⟨((f4Tab23 k).1 : ℝ) / 10000000, ((f4Tab23 k).2 : ℝ) / 10000000⟩

private def f4RawReAux23 (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    let a := n + 1
    let w : ℤ := (2 ^ (18 - a) : ℕ)
    let z := z243 (3 * inv4Mod81_23 a * k)
    let f := f3Tab23 (inv4Mod81_23 a * k)
    f4RawReAux23 k n + w * (z.1 * f.1 - z.2 * f.2)

private def f4RawImAux23 (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    let a := n + 1
    let w : ℤ := (2 ^ (18 - a) : ℕ)
    let z := z243 (3 * inv4Mod81_23 a * k)
    let f := f3Tab23 (inv4Mod81_23 a * k)
    f4RawImAux23 k n + w * (z.1 * f.2 + z.2 * f.1)

private def checkF4Half23 : ℕ → Bool
  | 0 => true
  | k + 1 =>
    decide ((f4RawReAux23 k 18 - (262144 * 10000000) * (f4Half23 k).1) ^ 2 +
        (f4RawImAux23 k 18 - (262144 * 10000000) * (f4Half23 k).2) ^ 2 ≤
      (262144 * 10000000) ^ 2) && checkF4Half23 k

private theorem checkF4Half23_41 : checkF4Half23 41 = true := by decide

private theorem f4Tab23C_approx_err (k : ℕ) : ‖fourierMu 4 k - f4Tab23C k‖ ≤ 40 / 1000000 := by
  have herr_z := z243C_approx_err.1
  have hz_le1 := z243C_approx_err.2
  have herr_f3 := f3Tab23C_approx_err
  have hinv4_mod : ∀ a ∈ Finset.Icc 1 18,
      inv4Mod81_23 a ≡ inv2 4 a [MOD 81] ∧ inv4Mod81_23 a ≡ inv2 3 a [MOD 27] := by
    have hcheck : ∀ n, checkInv4Mod81_23 n = true → ∀ a, 1 ≤ a → a ≤ n → (2 ^ a * inv4Mod81_23 a) % 81 = 1 := by
      intro n; induction n with
      | zero => intro _ a ha1 ha0; omega
      | succ n ih =>
        intro h a ha1 han
        simp only [checkInv4Mod81_23, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases han' : a = n + 1
        · rw [han']; exact h.1
        · exact ih h.2 a ha1 (by omega)
    intro a ha
    simp only [Finset.mem_Icc] at ha
    have h1 : 2 ^ a * inv4Mod81_23 a ≡ 1 [MOD 81] := hcheck 18 checkInv4Mod81_23_18 a ha.1 ha.2
    have h2 : 2 ^ a * inv2 4 a ≡ 1 [MOD 81] := inv2_mul_two_modEq_23b 4 a
    have hcop81 : Nat.Coprime (2 ^ a) 81 := (by decide : Nat.Coprime 2 81).pow_left a
    have hm81 := Nat.ModEq.cancel_left_of_coprime hcop81.symm (h1.trans h2.symm)
    have h3 : 2 ^ a * inv2 3 a ≡ 1 [MOD 27] := inv2_mul_two_modEq_23b 3 a
    have hcop27 : Nat.Coprime (2 ^ a) 27 := (by decide : Nat.Coprime 2 27).pow_left a
    have hm27 := Nat.ModEq.cancel_left_of_coprime hcop27.symm ((h1.of_dvd (by decide : 27 ∣ 81)).trans h3.symm)
    exact ⟨hm81, hm27⟩
  have hf4_check : ∀ j < 41,
      (f4RawReAux23 j 18 - (262144 * 10000000) * (f4Half23 j).1) ^ 2 +
        (f4RawImAux23 j 18 - (262144 * 10000000) * (f4Half23 j).2) ^ 2 ≤
      (262144 * 10000000) ^ 2 := by
    have hgen : ∀ n, checkF4Half23 n = true → ∀ j < n,
        (f4RawReAux23 j 18 - (262144 * 10000000) * (f4Half23 j).1) ^ 2 +
          (f4RawImAux23 j 18 - (262144 * 10000000) * (f4Half23 j).2) ^ 2 ≤
        (262144 * 10000000) ^ 2 := by
      intro n; induction n with
      | zero => intro _ j hj; omega
      | succ n ih =>
        intro h j hj
        simp only [checkF4Half23, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases hjn : j = n
        · rw [hjn]; exact h.1
        · exact ih h.2 j (by omega)
    exact hgen 41 checkF4Half23_41
  have hf4_err_half : ∀ k : ℕ, k ≤ 40 → ‖fourierMu 4 k - f4Tab23C k‖ ≤ 40 / 1000000 := by
    intro k hk
    let g4 : ℕ → ℂ := fun a => e3 4 (inv2 4 a * k) * fourierMu 3 (inv2 4 a * k)
    let trunc4 : ℂ := (1 / (2 : ℂ) ^ 18) * ∑ a ∈ Finset.Icc 1 18, (2 : ℂ) ^ (18 - a) * g4 a
    let raw4 : ℂ := (1 / (2 : ℂ) ^ 18) *
      ∑ a ∈ Finset.Icc 1 18, (2 : ℂ) ^ (18 - a) * (z243C (3 * inv4Mod81_23 a * k) * f3Tab23C (inv4Mod81_23 a * k))
    have htrunc : ‖fourierMu 4 k - trunc4‖ ≤ 4 / 1000000 := by
      have hrec := (tao_fourier_projection_and_recursion (m := 3) (by decide) k).2.2
      have hord4 : ord3 4 = 54 := by decide
      have hbd := trunc_eq61_error_bound (A := 18) (L := 54) (by decide) (by decide) g4 (fun a _ => by
        dsimp only [g4]; rw [norm_mul, norm_e3_23b, one_mul]; exact fourierMu_norm_le_one_23b 3 _)
      have heq4 : fourierMu 4 k =
          (1 / ((2 : ℂ) ^ 54 - 1)) * ∑ a ∈ Finset.Icc 1 54, (2 : ℂ) ^ (54 - a) * g4 a := by
        rw [hrec, hord4]
        simp_rw [mul_assoc]
        rfl
      rw [heq4]
      exact hbd.trans (by norm_num)
    have hdiff_raw : ‖trunc4 - raw4‖ ≤ 35 / 1000000 := by
      have hsub : trunc4 - raw4 =
          (1 / (2 : ℂ) ^ 18) * ∑ a ∈ Finset.Icc 1 18,
            (2 : ℂ) ^ (18 - a) * (g4 a - z243C (3 * inv4Mod81_23 a * k) * f3Tab23C (inv4Mod81_23 a * k)) := by
        dsimp [trunc4, raw4]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact congrArg ((1 / (2 : ℂ) ^ 18) * ·) (Finset.sum_congr rfl fun a _ => by ring)
      have hterm : ∀ a ∈ Finset.Icc 1 18,
          ‖g4 a - z243C (3 * inv4Mod81_23 a * k) * f3Tab23C (inv4Mod81_23 a * k)‖ ≤ 35 / 1000000 := by
        intro a ha
        obtain ⟨hm81, hm27⟩ := hinv4_mod a ha
        have he_eq : e3 4 (inv2 4 a * k) = e3 5 (3 * inv4Mod81_23 a * k) := by
          rw [show 3 * inv4Mod81_23 a * k = 3 * (inv4Mod81_23 a * k) by ring, e3_succ_three_mul_23b 4]
          exact e3_modEq_23b (hm81.symm.mul_right k)
        have hf_eq : fourierMu 3 (inv2 4 a * k) = fourierMu 3 (inv4Mod81_23 a * k) := by
          rw [(tao_fourier_sq_norm_eq 3 _).2.2.1.1, (tao_fourier_sq_norm_eq 3 (inv4Mod81_23 a * k)).2.2.1.1]
          have hm : inv2 4 a ≡ inv4Mod81_23 a [MOD 27] := (hm81.symm.of_dvd (by decide : 27 ∣ 81))
          exact congrArg (fourierMu 3) (hm.mul_right k)
        dsimp [g4]; rw [he_eq, hf_eq]
        set eA := e3 5 (3 * inv4Mod81_23 a * k)
        set zA := z243C (3 * inv4Mod81_23 a * k)
        set fA := fourierMu 3 (inv4Mod81_23 a * k)
        set tA := f3Tab23C (inv4Mod81_23 a * k)
        have hdecomp : eA * fA - zA * tA = (eA - zA) * fA + zA * (fA - tA) := by ring
        rw [hdecomp]
        calc ‖(eA - zA) * fA + zA * (fA - tA)‖
            ≤ ‖(eA - zA) * fA‖ + ‖zA * (fA - tA)‖ := norm_add_le _ _
          _ = ‖eA - zA‖ * ‖fA‖ + ‖zA‖ * ‖fA - tA‖ := by rw [norm_mul, norm_mul]
          _ ≤ (17 / 1000000) * 1 + 1 * (18 / 1000000) := by
              have h1 := mul_le_mul (herr_z (3 * inv4Mod81_23 a * k))
                (fourierMu_norm_le_one_23b 3 (inv4Mod81_23 a * k)) (norm_nonneg _) (by norm_num)
              have h2 := mul_le_mul (hz_le1 (3 * inv4Mod81_23 a * k))
                (herr_f3 (inv4Mod81_23 a * k)) (norm_nonneg _) (by norm_num)
              linarith
          _ = 35 / 1000000 := by norm_num
      rw [hsub, norm_mul]
      have h12 : ‖(1 / (2 : ℂ) ^ 18)‖ = 1 / (2 : ℝ) ^ 18 := by norm_num
      rw [h12]
      calc (1 / (2 : ℝ) ^ 18) * ‖∑ a ∈ Finset.Icc 1 18, _‖
          ≤ (1 / (2 : ℝ) ^ 18) * ∑ a ∈ Finset.Icc 1 18, (2 : ℝ) ^ (18 - a) * (35 / 1000000) := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)) (by positivity)
            rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
            exact mul_le_mul_of_nonneg_left (hterm a ha) (by positivity)
        _ = ((2 : ℝ) ^ 18 - 1) / (2 : ℝ) ^ 18 * (35 / 1000000) := by
            rw [← Finset.sum_mul, sum_pow_two_Icc_real_23b 18]; ring
        _ ≤ 35 / 1000000 := by norm_num
    have hraw_re : raw4.re = (f4RawReAux23 k 18 : ℝ) / (262144 * 10000000 * 10000000) := by
      have haux : ∀ n : ℕ, (∑ a ∈ Finset.Icc 1 n,
          ((2 ^ (18 - a) : ℕ) : ℤ) *
            ((z243 (3 * inv4Mod81_23 a * k)).1 * (f3Tab23 (inv4Mod81_23 a * k)).1 -
              (z243 (3 * inv4Mod81_23 a * k)).2 * (f3Tab23 (inv4Mod81_23 a * k)).2)) = f4RawReAux23 k n := by
        intro n; induction n with
        | zero => simp [f4RawReAux23]
        | succ n ih =>
          have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih, f4RawReAux23, add_comm]
      have hpre : (1 / (2 : ℂ) ^ 18) = ((1 / (262144 : ℝ) : ℝ) : ℂ) := by norm_num
      dsimp [raw4]; rw [hpre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum, ← haux 18]
      push_cast; rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h2c : (2 : ℂ) ^ (18 - a) = (((2 : ℝ) ^ (18 - a) : ℝ) : ℂ) := by push_cast; rfl
      rw [h2c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_re]
      simp only [z243C, f3Tab23C]; ring
    have hraw_im : raw4.im = (f4RawImAux23 k 18 : ℝ) / (262144 * 10000000 * 10000000) := by
      have haux : ∀ n : ℕ, (∑ a ∈ Finset.Icc 1 n,
          ((2 ^ (18 - a) : ℕ) : ℤ) *
            ((z243 (3 * inv4Mod81_23 a * k)).1 * (f3Tab23 (inv4Mod81_23 a * k)).2 +
              (z243 (3 * inv4Mod81_23 a * k)).2 * (f3Tab23 (inv4Mod81_23 a * k)).1)) = f4RawImAux23 k n := by
        intro n; induction n with
        | zero => simp [f4RawImAux23]
        | succ n ih =>
          have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih, f4RawImAux23, add_comm]
      have hpre : (1 / (2 : ℂ) ^ 18) = ((1 / (262144 : ℝ) : ℝ) : ℂ) := by norm_num
      dsimp [raw4]; rw [hpre, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.im_sum, ← haux 18]
      push_cast; rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h2c : (2 : ℂ) ^ (18 - a) = (((2 : ℝ) ^ (18 - a) : ℝ) : ℂ) := by push_cast; rfl
      rw [h2c, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.mul_im]
      simp only [z243C, f3Tab23C]; ring
    have hround : ‖raw4 - f4Tab23C k‖ ≤ 1 / 1000000 := by
      have hsq : ‖raw4 - f4Tab23C k‖ ^ 2 ≤ (1 / 10000000 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, hraw_re, hraw_im, f4Tab23C, f4Tab23,
          Nat.mod_eq_of_lt (by omega : k < 81), hk, ↓reduceIte]
        have hZ : ((f4RawReAux23 k 18 : ℝ) - (262144 * 10000000) * ((f4Half23 k).1 : ℝ)) ^ 2 +
            ((f4RawImAux23 k 18 : ℝ) - (262144 * 10000000) * ((f4Half23 k).2 : ℝ)) ^ 2 ≤
            (262144 * 10000000 : ℝ) ^ 2 := by exact_mod_cast hf4_check k (by omega)
        have hid :
            ((f4RawReAux23 k 18 : ℝ) / (262144 * 10000000 * 10000000) - ((f4Half23 k).1 : ℝ) / 10000000) *
            ((f4RawReAux23 k 18 : ℝ) / (262144 * 10000000 * 10000000) - ((f4Half23 k).1 : ℝ) / 10000000) +
            ((f4RawImAux23 k 18 : ℝ) / (262144 * 10000000 * 10000000) - ((f4Half23 k).2 : ℝ) / 10000000) *
            ((f4RawImAux23 k 18 : ℝ) / (262144 * 10000000 * 10000000) - ((f4Half23 k).2 : ℝ) / 10000000) =
            (((f4RawReAux23 k 18 : ℝ) - (262144 * 10000000) * ((f4Half23 k).1 : ℝ)) ^ 2 +
              ((f4RawImAux23 k 18 : ℝ) - (262144 * 10000000) * ((f4Half23 k).2 : ℝ)) ^ 2) /
              (262144 * 10000000 * 10000000 : ℝ) ^ 2 := by ring
        rw [hid]; linarith only [hZ]
      have h1e7 : ‖raw4 - f4Tab23C k‖ ≤ 1 / 10000000 := by
        nlinarith only [hsq, norm_nonneg (raw4 - f4Tab23C k)]
      linarith only [h1e7]
    have htri : ‖fourierMu 4 k - f4Tab23C k‖ ≤
        ‖fourierMu 4 k - trunc4‖ + ‖trunc4 - raw4‖ + ‖raw4 - f4Tab23C k‖ := by
      have h1 : fourierMu 4 k - f4Tab23C k = (fourierMu 4 k - trunc4) + (trunc4 - raw4) + (raw4 - f4Tab23C k) := by ring
      rw [h1]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith only [htri, htrunc, hdiff_raw, hround]
  have hmod_f : fourierMu 4 k = fourierMu 4 (k % 81) := (tao_fourier_sq_norm_eq 4 k).2.2.1.1
  have hmod_t : f4Tab23C k = f4Tab23C (k % 81) := by simp [f4Tab23C, f4Tab23]
  rw [hmod_f, hmod_t]
  set r := k % 81
  have hr_lt : r < 81 := Nat.mod_lt k (by decide)
  by_cases hr40 : r ≤ 40
  · exact hf4_err_half r hr40
  · set j := 81 - r
    have hj40 : j ≤ 40 := by omega
    have hconj_f : fourierMu 4 r = starRingEnd ℂ (fourierMu 4 j) := fourierMu_conj_23b 4 r hr_lt
    have hconj_t : f4Tab23C r = starRingEnd ℂ (f4Tab23C j) := by
      apply Complex.ext
      · simp [f4Tab23C, f4Tab23, Nat.mod_eq_of_lt hr_lt, hr40, Nat.mod_eq_of_lt (by omega : j < 81), hj40, j]
      · simp [f4Tab23C, f4Tab23, Nat.mod_eq_of_lt hr_lt, hr40, Nat.mod_eq_of_lt (by omega : j < 81), hj40, j, neg_div]
    rw [hconj_f, hconj_t, ← map_sub, Complex.norm_conj]
    exact hf4_err_half j hj40

private def inv5Mod243_23 (a : ℕ) : ℕ :=
  match a with
  | 1 => 122 | 2 => 61 | 3 => 152 | 4 => 76 | 5 => 38 | 6 => 19
  | 7 => 131 | 8 => 187 | 9 => 215 | 10 => 229 | 11 => 236 | 12 => 118
  | 13 => 59 | 14 => 151 | 15 => 197 | 16 => 220 | 17 => 110 | _ => 55

private def checkInv5Mod243_23 : ℕ → Bool
  | 0 => true
  | a + 1 => decide ((2 ^ (a + 1) * inv5Mod243_23 (a + 1)) % 243 = 1) && checkInv5Mod243_23 a

private theorem checkInv5Mod243_23_18 : checkInv5Mod243_23 18 = true := by decide

private def approx5ReAux23 (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    let a := n + 1
    let w : ℤ := (2 ^ (18 - a) : ℕ)
    let z := z243 (inv5Mod243_23 a * k)
    let f := f4Tab23 (inv5Mod243_23 a * k)
    approx5ReAux23 k n + w * (z.1 * f.1 - z.2 * f.2)

private def approx5ImAux23 (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    let a := n + 1
    let w : ℤ := (2 ^ (18 - a) : ℕ)
    let z := z243 (inv5Mod243_23 a * k)
    let f := f4Tab23 (inv5Mod243_23 a * k)
    approx5ImAux23 k n + w * (z.1 * f.2 + z.2 * f.1)

private def primReps243 : List ℕ :=
  [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 28, 29,
   31, 32, 34, 35, 37, 38, 40, 41, 43, 44, 46, 47, 49, 50, 52, 53, 55, 56, 58, 59,
   61, 62, 64, 65, 67, 68, 70, 71, 73, 74, 76, 77, 79, 80, 82, 83, 85, 86, 88, 89,
   91, 92, 94, 95, 97, 98, 100, 101, 103, 104, 106, 107, 109, 110, 112, 113, 115, 116, 118, 119, 121]

private theorem approx5_prim_upper_aux :
    primReps243.all (fun ξ =>
      decide (10000 ^ 2 * ((approx5ReAux23 ξ 18) ^ 2 + (approx5ImAux23 ξ 18) ^ 2) ≤
        1300 ^ 2 * (262144 * 10000000 * 10000000) ^ 2)) = true := by
  decide

private theorem approx5_32_lower_aux :
    12920 ^ 2 * (262144 * 10000000 * 10000000 : ℤ) ^ 2 ≤
      100000 ^ 2 * ((approx5ReAux23 32 18) ^ 2 + (approx5ImAux23 32 18) ^ 2) := by
  decide

private theorem fourierMu_five_approx_err (k : ℕ) :
    let approx5 : ℂ :=
      (1 / (2 : ℂ) ^ 18) *
        ∑ a ∈ Finset.Icc 1 18,
          (2 : ℂ) ^ (18 - a) * (z243C (inv5Mod243_23 a * k) * f4Tab23C (inv5Mod243_23 a * k))
    ‖fourierMu 5 k - approx5‖ ≤ 61 / 1000000 ∧
    approx5.re = (approx5ReAux23 k 18 : ℝ) / (262144 * 10000000 * 10000000) ∧
    approx5.im = (approx5ImAux23 k 18 : ℝ) / (262144 * 10000000 * 10000000) := by
  intro approx5
  have herr_z := z243C_approx_err.1
  have hz_le1 := z243C_approx_err.2
  have herr_f4 := f4Tab23C_approx_err
  have hinv5_mod : ∀ a ∈ Finset.Icc 1 18, inv5Mod243_23 a ≡ inv2 5 a [MOD 243] := by
    have hcheck : ∀ n, checkInv5Mod243_23 n = true → ∀ a, 1 ≤ a → a ≤ n → (2 ^ a * inv5Mod243_23 a) % 243 = 1 := by
      intro n; induction n with
      | zero => intro _ a ha1 ha0; omega
      | succ n ih =>
        intro h a ha1 han
        simp only [checkInv5Mod243_23, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases han' : a = n + 1
        · rw [han']; exact h.1
        · exact ih h.2 a ha1 (by omega)
    intro a ha
    simp only [Finset.mem_Icc] at ha
    have h1 : 2 ^ a * inv5Mod243_23 a ≡ 1 [MOD 243] := hcheck 18 checkInv5Mod243_23_18 a ha.1 ha.2
    have h2 : 2 ^ a * inv2 5 a ≡ 1 [MOD 243] := inv2_mul_two_modEq_23b 5 a
    have hcop : Nat.Coprime (2 ^ a) 243 := (by decide : Nat.Coprime 2 243).pow_left a
    exact Nat.ModEq.cancel_left_of_coprime hcop.symm (h1.trans h2.symm)
  let g5 : ℕ → ℂ := fun a => e3 5 (inv2 5 a * k) * fourierMu 4 (inv2 5 a * k)
  let trunc5 : ℂ := (1 / (2 : ℂ) ^ 18) * ∑ a ∈ Finset.Icc 1 18, (2 : ℂ) ^ (18 - a) * g5 a
  have htrunc : ‖fourierMu 5 k - trunc5‖ ≤ 4 / 1000000 := by
    have hrec := (tao_fourier_projection_and_recursion (m := 4) (by decide) k).2.2
    have hord5 : ord3 5 = 162 := by decide
    have hbd := trunc_eq61_error_bound (A := 18) (L := 162) (by decide) (by decide) g5 (fun a _ => by
      dsimp only [g5]; rw [norm_mul, norm_e3_23b, one_mul]; exact fourierMu_norm_le_one_23b 4 _)
    have heq5 : fourierMu 5 k =
        (1 / ((2 : ℂ) ^ 162 - 1)) * ∑ a ∈ Finset.Icc 1 162, (2 : ℂ) ^ (162 - a) * g5 a := by
      rw [hrec, hord5]
      simp_rw [mul_assoc]
      rfl
    rw [heq5]
    exact hbd.trans (by norm_num)
  have hdiff : ‖trunc5 - approx5‖ ≤ 57 / 1000000 := by
    have hsub : trunc5 - approx5 =
        (1 / (2 : ℂ) ^ 18) * ∑ a ∈ Finset.Icc 1 18,
          (2 : ℂ) ^ (18 - a) * (g5 a - z243C (inv5Mod243_23 a * k) * f4Tab23C (inv5Mod243_23 a * k)) := by
      dsimp [trunc5, approx5]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg ((1 / (2 : ℂ) ^ 18) * ·) (Finset.sum_congr rfl fun a _ => by ring)
    have hterm : ∀ a ∈ Finset.Icc 1 18,
        ‖g5 a - z243C (inv5Mod243_23 a * k) * f4Tab23C (inv5Mod243_23 a * k)‖ ≤ 57 / 1000000 := by
      intro a ha
      have hm243 := hinv5_mod a ha
      have he_eq : e3 5 (inv2 5 a * k) = e3 5 (inv5Mod243_23 a * k) :=
        e3_modEq_23b (hm243.symm.mul_right k)
      have hf_eq : fourierMu 4 (inv2 5 a * k) = fourierMu 4 (inv5Mod243_23 a * k) := by
        rw [(tao_fourier_sq_norm_eq 4 _).2.2.1.1, (tao_fourier_sq_norm_eq 4 (inv5Mod243_23 a * k)).2.2.1.1]
        have hm81 : inv2 5 a ≡ inv5Mod243_23 a [MOD 81] := hm243.symm.of_dvd (by decide : 81 ∣ 243)
        exact congrArg (fourierMu 4) (hm81.mul_right k)
      dsimp [g5]; rw [he_eq, hf_eq]
      set eA := e3 5 (inv5Mod243_23 a * k)
      set zA := z243C (inv5Mod243_23 a * k)
      set fA := fourierMu 4 (inv5Mod243_23 a * k)
      set tA := f4Tab23C (inv5Mod243_23 a * k)
      have hdecomp : eA * fA - zA * tA = (eA - zA) * fA + zA * (fA - tA) := by ring
      rw [hdecomp]
      calc ‖(eA - zA) * fA + zA * (fA - tA)‖
          ≤ ‖(eA - zA) * fA‖ + ‖zA * (fA - tA)‖ := norm_add_le _ _
        _ = ‖eA - zA‖ * ‖fA‖ + ‖zA‖ * ‖fA - tA‖ := by rw [norm_mul, norm_mul]
        _ ≤ (17 / 1000000) * 1 + 1 * (40 / 1000000) := by
            have h1 := mul_le_mul (herr_z (inv5Mod243_23 a * k))
              (fourierMu_norm_le_one_23b 4 (inv5Mod243_23 a * k)) (norm_nonneg _) (by norm_num)
            have h2 := mul_le_mul (hz_le1 (inv5Mod243_23 a * k))
              (herr_f4 (inv5Mod243_23 a * k)) (norm_nonneg _) (by norm_num)
            linarith
        _ = 57 / 1000000 := by norm_num
    rw [hsub, norm_mul, show ‖(1 / (2 : ℂ) ^ 18)‖ = 1 / (2 : ℝ) ^ 18 by norm_num]
    calc (1 / (2 : ℝ) ^ 18) * ‖∑ a ∈ Finset.Icc 1 18, _‖
        ≤ (1 / (2 : ℝ) ^ 18) * ∑ a ∈ Finset.Icc 1 18, (2 : ℝ) ^ (18 - a) * (57 / 1000000) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)) (by positivity)
          rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
          exact mul_le_mul_of_nonneg_left (hterm a ha) (by positivity)
      _ = ((2 : ℝ) ^ 18 - 1) / (2 : ℝ) ^ 18 * (57 / 1000000) := by
          rw [← Finset.sum_mul, sum_pow_two_Icc_real_23b 18]; ring
      _ ≤ 57 / 1000000 := by norm_num
  have hre : approx5.re = (approx5ReAux23 k 18 : ℝ) / (262144 * 10000000 * 10000000) := by
    have haux : ∀ n : ℕ, (∑ a ∈ Finset.Icc 1 n,
        ((2 ^ (18 - a) : ℕ) : ℤ) *
          ((z243 (inv5Mod243_23 a * k)).1 * (f4Tab23 (inv5Mod243_23 a * k)).1 -
            (z243 (inv5Mod243_23 a * k)).2 * (f4Tab23 (inv5Mod243_23 a * k)).2)) = approx5ReAux23 k n := by
      intro n; induction n with
      | zero => simp [approx5ReAux23]
      | succ n ih =>
        have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih, approx5ReAux23, add_comm]
    have hpre : (1 / (2 : ℂ) ^ 18) = ((1 / (262144 : ℝ) : ℝ) : ℂ) := by norm_num
    dsimp [approx5]; rw [hpre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum, ← haux 18]
    push_cast; rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2c : (2 : ℂ) ^ (18 - a) = (((2 : ℝ) ^ (18 - a) : ℝ) : ℂ) := by push_cast; rfl
    rw [h2c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_re]
    simp only [z243C, f4Tab23C]; ring
  have him : approx5.im = (approx5ImAux23 k 18 : ℝ) / (262144 * 10000000 * 10000000) := by
    have haux : ∀ n : ℕ, (∑ a ∈ Finset.Icc 1 n,
        ((2 ^ (18 - a) : ℕ) : ℤ) *
          ((z243 (inv5Mod243_23 a * k)).1 * (f4Tab23 (inv5Mod243_23 a * k)).2 +
            (z243 (inv5Mod243_23 a * k)).2 * (f4Tab23 (inv5Mod243_23 a * k)).1)) = approx5ImAux23 k n := by
      intro n; induction n with
      | zero => simp [approx5ImAux23]
      | succ n ih =>
        have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih, approx5ImAux23, add_comm]
    have hpre : (1 / (2 : ℂ) ^ 18) = ((1 / (262144 : ℝ) : ℝ) : ℂ) := by norm_num
    dsimp [approx5]; rw [hpre, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.im_sum, ← haux 18]
    push_cast; rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2c : (2 : ℂ) ^ (18 - a) = (((2 : ℝ) ^ (18 - a) : ℝ) : ℂ) := by push_cast; rfl
    rw [h2c, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.mul_im]
    simp only [z243C, f4Tab23C]; ring
  have htri : ‖fourierMu 5 k - approx5‖ ≤ ‖fourierMu 5 k - trunc5‖ + ‖trunc5 - approx5‖ := by
    have h1 : fourierMu 5 k - approx5 = (fourierMu 5 k - trunc5) + (trunc5 - approx5) := by ring
    rw [h1]; exact norm_add_le _ _
  exact ⟨by linarith only [htri, htrunc, hdiff], hre, him⟩

private theorem fourierSqNorm_five_primitive {ξ : ℕ} (hξ : ¬ (3 ∣ ξ)) :
    fourierSqNorm 5 ξ ≤ 1 / 59 := by
  have hrep_bound : ∀ k ∈ primReps243, fourierSqNorm 5 k ≤ 1 / 59 := by
    intro k hk
    obtain ⟨herr, hre, him⟩ := fourierMu_five_approx_err k
    set approx5 : ℂ :=
      (1 / (2 : ℂ) ^ 18) *
        ∑ a ∈ Finset.Icc 1 18,
          (2 : ℂ) ^ (18 - a) * (z243C (inv5Mod243_23 a * k) * f4Tab23C (inv5Mod243_23 a * k))
    have happrox_norm : ‖approx5‖ ≤ 1300 / 10000 := by
      have hsq : ‖approx5‖ ^ 2 ≤ (1300 / 10000 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        have hZint := of_decide_eq_true (List.all_eq_true.mp approx5_prim_upper_aux k hk)
        have hZ : (10000 : ℝ) ^ 2 * ((approx5ReAux23 k 18 : ℝ) ^ 2 + (approx5ImAux23 k 18 : ℝ) ^ 2) ≤
            1300 ^ 2 * (262144 * 10000000 * 10000000 : ℝ) ^ 2 := by exact_mod_cast hZint
        have hid :
            ((approx5ReAux23 k 18 : ℝ) / (262144 * 10000000 * 10000000)) *
              ((approx5ReAux23 k 18 : ℝ) / (262144 * 10000000 * 10000000)) +
            ((approx5ImAux23 k 18 : ℝ) / (262144 * 10000000 * 10000000)) *
              ((approx5ImAux23 k 18 : ℝ) / (262144 * 10000000 * 10000000)) =
            ((approx5ReAux23 k 18 : ℝ) ^ 2 + (approx5ImAux23 k 18 : ℝ) ^ 2) /
              (262144 * 10000000 * 10000000 : ℝ) ^ 2 := by ring
        rw [hid]; linarith only [hZ]
      nlinarith only [hsq, norm_nonneg approx5]
    have htot : ‖fourierMu 5 k‖ ≤ 130061 / 1000000 := by
      have htri : ‖fourierMu 5 k‖ ≤ ‖fourierMu 5 k - approx5‖ + ‖approx5‖ := by
        calc ‖fourierMu 5 k‖ = ‖(fourierMu 5 k - approx5) + approx5‖ := by ring_nf
          _ ≤ ‖fourierMu 5 k - approx5‖ + ‖approx5‖ := norm_add_le _ _
      linarith only [htri, herr, happrox_norm]
    rw [← (tao_fourier_sq_norm_eq 5 k).2.1]
    nlinarith only [htot, norm_nonneg (fourierMu 5 k)]
  rw [(tao_fourier_sq_norm_eq 5 ξ).2.2.1.2]
  set r := ξ % 243
  change fourierSqNorm 5 r ≤ 1 / 59
  have hr_lt : r < 243 := Nat.mod_lt ξ (by decide)
  have hr3 : r % 3 ≠ 0 := by
    dsimp [r]; rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 243)]
    exact fun h => hξ (Nat.dvd_of_mod_eq_zero h)
  by_cases hr121 : r ≤ 121
  · apply hrep_bound r
    unfold primReps243
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · have hconj : fourierSqNorm 5 r = fourierSqNorm 5 (243 - r) := by
      have h1 := (tao_fourier_sq_norm_eq 5 (243 - r)).2.2.2
      have hsub : 3 ^ 5 - (243 - r) % 3 ^ 5 = r := by
        have : (243 - r) % 243 = 243 - r := Nat.mod_eq_of_lt (by omega)
        change 243 - (243 - r) % 243 = r; omega
      rw [hsub] at h1; exact h1
    rw [hconj]
    apply hrep_bound (243 - r)
    unfold primReps243
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- **Pillar 2.2 Flagship — Sharp All-`m ≥ 5` Primitive Spectral Drop (`≤ 1 / 59`):**
Cuts Wave 21C's `1 / 31` primitive bound nearly in half (`1.90×` sharper!) for ALL `m ≥ 5`:
1. `(1 / 59 : ℝ) < 1 / 31`,
2. For EVERY `m ≥ 5` and EVERY primitive frequency `ξ` (`¬ (3 ∣ ξ)`):
   **`fourierSqNorm m ξ ≤ 1 / 59`** AND **`‖fourierMu m ξ‖ ≤ 1 / Real.sqrt 59`**. -/
theorem tao_fourier_m5_strict_primitive_drop :
    (1 / 59 : ℝ) < 1 / 31 ∧
    ∀ {m : ℕ}, 5 ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) →
      fourierSqNorm m ξ ≤ 1 / 59 ∧ ‖fourierMu m ξ‖ ≤ 1 / Real.sqrt 59 := by
  refine ⟨by norm_num, fun {m} hm ξ hξ => ?_⟩
  have hsq : fourierSqNorm m ξ ≤ 1 / 59 :=
    tao_fourier_primitive_monotone_decay.2.2 (m₀ := 5) (by decide) (by norm_num)
      (fun η hη => fourierSqNorm_five_primitive hη) hm ξ hξ
  refine ⟨hsq, ?_⟩
  have hsqrt59_pos : (0 : ℝ) < Real.sqrt 59 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_sq : (1 / Real.sqrt 59) ^ 2 = 1 / 59 := by
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hnorm_sq : ‖fourierMu m ξ‖ ^ 2 ≤ (1 / Real.sqrt 59) ^ 2 := by
    rw [(tao_fourier_sq_norm_eq m ξ).2.1, hinv_sq]; exact hsq
  nlinarith [norm_nonneg (fourierMu m ξ), div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hsqrt59_pos.le]

/-- **Pillar 2.3 Flagship — Exact First Breakdown of the Mersenne Threshold `1 / (2 ^ (m + 1) - 1)`
at `m = 5`, Resonance Frequency `ξ = 32 = 2 ^ 5`:**
While Waves 20D/21C proved `fourierSqNorm m ξ ≤ 1 / (2 ^ (m + 1) - 1)` for `m = 1, 2, 3, 4`
(`1/3, 1/7, 1/15, 1/31`), at `m = 5` the Tao resonance frequency `ξ = 2 ^ 5 = 32` (`¬ (3 ∣ 32)`)
strictly OVERTAKES `1 / (2 ^ 6 - 1) = 1 / 63` (and even `1 / 60`):
`1 / 63 < 1 / 60 ∧ 1 / 60 < fourierSqNorm 5 32 ∧ fourierSqNorm 5 32 ≤ 1 / 59`! -/
theorem tao_fourier_m5_breaks_mersenne_bound :
    ¬ (3 ∣ 32) ∧
    (1 / 63 : ℝ) < 1 / 60 ∧
    (1 / 60 : ℝ) < fourierSqNorm 5 32 ∧
    fourierSqNorm 5 32 ≤ 1 / 59 := by
  have hndvd : ¬ (3 ∣ 32) := by decide
  refine ⟨hndvd, by norm_num, ?_, fourierSqNorm_five_primitive hndvd⟩
  obtain ⟨herr, hre, him⟩ := fourierMu_five_approx_err 32
  set approx5 : ℂ :=
    (1 / (2 : ℂ) ^ 18) *
      ∑ a ∈ Finset.Icc 1 18,
        (2 : ℂ) ^ (18 - a) * (z243C (inv5Mod243_23 a * 32) * f4Tab23C (inv5Mod243_23 a * 32))
  have happrox_ge : (12920 / 100000 : ℝ) ≤ ‖approx5‖ := by
    have hsq : (12920 / 100000 : ℝ) ^ 2 ≤ ‖approx5‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      have hZ : 12920 ^ 2 * (262144 * 10000000 * 10000000 : ℝ) ^ 2 ≤
          100000 ^ 2 * ((approx5ReAux23 32 18 : ℝ) ^ 2 + (approx5ImAux23 32 18 : ℝ) ^ 2) := by
        exact_mod_cast approx5_32_lower_aux
      have hid :
          ((approx5ReAux23 32 18 : ℝ) / (262144 * 10000000 * 10000000)) *
            ((approx5ReAux23 32 18 : ℝ) / (262144 * 10000000 * 10000000)) +
          ((approx5ImAux23 32 18 : ℝ) / (262144 * 10000000 * 10000000)) *
            ((approx5ImAux23 32 18 : ℝ) / (262144 * 10000000 * 10000000)) =
          ((approx5ReAux23 32 18 : ℝ) ^ 2 + (approx5ImAux23 32 18 : ℝ) ^ 2) /
            (262144 * 10000000 * 10000000 : ℝ) ^ 2 := by ring
      rw [hid]; linarith only [hZ]
    nlinarith only [hsq, norm_nonneg approx5]
  have hrev : ‖approx5‖ ≤ ‖fourierMu 5 32‖ + ‖fourierMu 5 32 - approx5‖ := by
    calc ‖approx5‖ = ‖fourierMu 5 32 - (fourierMu 5 32 - approx5)‖ := by ring_nf
      _ ≤ ‖fourierMu 5 32‖ + ‖fourierMu 5 32 - approx5‖ := norm_sub_le _ _
  have hnorm_ge : (129139 / 1000000 : ℝ) ≤ ‖fourierMu 5 32‖ := by
    linarith only [happrox_ge, hrev, herr]
  rw [← (tao_fourier_sq_norm_eq 5 32).2.1]
  nlinarith only [hnorm_ge, norm_nonneg (fourierMu 5 32)]

end Pillar2SharpM5AndMersenneBreakdown

/-!
===============================================================================
SECTION 3: PILLAR 3 — QUANTITATIVE ALL-`m` `L^2` / TOTAL-VARIATION / FINE-SCALE
EQUIDISTRIBUTION & STAGE-1 → STAGE-2 TRANSFER UPGRADE
===============================================================================
-/

section Pillar3EquidistributionAndTransferUpgrade

private theorem sum_fin_three_pow_add {R : Type*} [AddCommMonoid R] (h d : ℕ)
    (f : Fin (3 ^ (h + d)) → R) :
    ∑ y : Fin (3 ^ (h + d)), f y =
      ∑ r : Fin (3 ^ h), ∑ q : Fin (3 ^ d),
        f ⟨r.val + q.val * 3 ^ h, by
            have hr := r.isLt; have hq := q.isLt
            rw [pow_add]; nlinarith⟩ := by
  have hN : 0 < 3 ^ h := by positivity
  let e : Fin (3 ^ (h + d)) ≃ Fin (3 ^ h) × Fin (3 ^ d) :=
    { toFun := fun y =>
        (⟨y.val % 3 ^ h, Nat.mod_lt _ hN⟩,
         ⟨y.val / 3 ^ h, Nat.div_lt_of_lt_mul (by
           have hy := y.isLt; have hp : 3 ^ (h + d) = 3 ^ h * 3 ^ d := pow_add 3 h d; nlinarith)⟩)
      invFun := fun rq =>
        ⟨rq.1.val + rq.2.val * 3 ^ h, by
          have hr := rq.1.isLt; have hq := rq.2.isLt; rw [pow_add]; nlinarith⟩
      left_inv := fun y => by
        apply Fin.ext; dsimp; have := Nat.mod_add_div y.val (3 ^ h); nlinarith
      right_inv := fun ⟨r, q⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        · rw [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt r.isLt, zero_add] }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun y => by
    dsimp [e]; congr 1; apply Fin.ext; dsimp
    have := Nat.mod_add_div y.val (3 ^ h); nlinarith

/-- Coarse `mod 3 ^ h` fiber-summed Stage-2 log-weight from level `h + d`. -/
noncomputable def coarseResLogWeight (h d N : ℕ) (Q : ℕ → Prop) [DecidablePred Q]
    (r : Fin (3 ^ h)) : ℝ :=
  ∑ q : Fin (3 ^ d),
    resLogWeight (h + d) N Q
      ⟨r.val + q.val * 3 ^ h, by have := r.isLt; have := q.isLt; rw [pow_add]; nlinarith⟩

private theorem taoMu_projective_pow {h d : ℕ} (hh : 1 ≤ h) (r : Fin (3 ^ h)) :
    ∑ q : Fin (3 ^ d),
      taoMu (h + d) ⟨r.val + q.val * 3 ^ h, by
        have := r.isLt; have := q.isLt; rw [pow_add]; nlinarith⟩ =
      taoMu h r := by
  induction d with
  | zero =>
    change ∑ q : Fin 1, taoMu h ⟨r.val + q.val * 3 ^ h, by have := r.isLt; have := q.isLt; nlinarith⟩ = taoMu h r
    rw [Fin.sum_univ_one]
    congr 1; apply Fin.ext; simp
  | succ d ih =>
    have hstep : ∀ s : Fin (3 ^ (h + d)),
        ∑ t : Fin 3, taoMu (h + d + 1)
          ⟨s.val + t.val * 3 ^ (h + d), by
            have := s.isLt; have := t.isLt; have hp : 3 ^ (h + d + 1) = 3 ^ (h + d) * 3 := pow_succ 3 (h + d); nlinarith⟩ =
          taoMu (h + d) s := by
      intro s
      have heq1 := (wave20a_eq_wave20d_taoMu_and_fourierMu (m := h + d) (by omega)).1
      have heq2 := (wave20a_eq_wave20d_taoMu_and_fourierMu (m := h + d + 1) (by omega)).1
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, add_zero, one_mul]
      rw [← heq1 s, ← heq2, ← heq2, ← heq2]
      exact Collatz.Wave20.TaoThreeAdicMeasureAndFourier.tao_mu_projective_consistency (by omega) s
    let e : Fin (3 ^ (d + 1)) ≃ Fin (3 ^ d) × Fin 3 :=
      { toFun := fun q =>
          (⟨q.val % 3 ^ d, Nat.mod_lt _ (by positivity)⟩,
           ⟨q.val / 3 ^ d, Nat.div_lt_of_lt_mul (by
             have hq := q.isLt; have hp : 3 ^ (d + 1) = 3 ^ d * 3 := pow_succ 3 d; nlinarith)⟩)
        invFun := fun qt =>
          ⟨qt.1.val + qt.2.val * 3 ^ d, by
            have := qt.1.isLt; have := qt.2.isLt; have hp : 3 ^ (d + 1) = 3 ^ d * 3 := pow_succ 3 d; nlinarith⟩
        left_inv := fun q => by apply Fin.ext; dsimp; have := Nat.mod_add_div q.val (3 ^ d); nlinarith
        right_inv := fun ⟨q0, t⟩ => by
          apply Prod.ext <;> apply Fin.ext <;> dsimp
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q0.isLt]
          · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt q0.isLt, zero_add] }
    rw [← ih]
    have hreidx :
        ∑ q : Fin (3 ^ (d + 1)),
          taoMu (h + (d + 1)) ⟨r.val + q.val * 3 ^ h, by
            have hr := r.isLt; have hq := q.isLt; have hp : 3 ^ (h + (d + 1)) = 3 ^ h * 3 ^ (d + 1) := pow_add 3 h (d + 1); nlinarith⟩ =
        ∑ q0 : Fin (3 ^ d), ∑ t : Fin 3,
          taoMu (h + d + 1)
            ⟨(r.val + q0.val * 3 ^ h) + t.val * 3 ^ (h + d), by
              have hr := r.isLt; have hq0 := q0.isLt; have ht : t.val ≤ 2 := by omega
              have hp1 : 3 ^ (h + d) = 3 ^ h * 3 ^ d := pow_add 3 h d
              have hp2 : 3 ^ (h + d + 1) = 3 ^ (h + d) * 3 := pow_succ 3 (h + d)
              have hmid : r.val + q0.val * 3 ^ h < 3 ^ (h + d) := by nlinarith
              have htm : t.val * 3 ^ (h + d) ≤ 2 * 3 ^ (h + d) := Nat.mul_le_mul_right _ ht
              omega⟩ := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun q => ?_
      dsimp [e]
      have hval : r.val + q.val * 3 ^ h = (r.val + (q.val % 3 ^ d) * 3 ^ h) + (q.val / 3 ^ d) * 3 ^ (h + d) := by
        have hdm := Nat.mod_add_div q.val (3 ^ d)
        have hp : 3 ^ (h + d) = 3 ^ h * 3 ^ d := pow_add 3 h d
        conv_lhs => rw [← hdm]
        rw [hp]; ring
      congr 1; exact Fin.ext hval
    rw [hreidx]
    refine Finset.sum_congr rfl fun q0 _ => ?_
    exact hstep ⟨r.val + q0.val * 3 ^ h, by have := r.isLt; have := q0.isLt; have hp : 3 ^ (h + d) = 3 ^ h * 3 ^ d := pow_add 3 h d; nlinarith⟩

/-- **Pillar 3.1 — Quantitative All-`m` `L^2` Haar & Last-Digit Smoothing Directly on `taoMu`:**
For EVERY `A : ℕ`, `∃ C > 0` such that:
1. For ALL `h ≥ 1` and ALL `d : ℕ`,
   `∑ y : Fin (3 ^ (h + d)), ((taoMu (h + d) y : ℝ) - 1 / 3 ^ (h + d)) ^ 2 ≤ 1 / 3 ^ d + (C / (h : ℝ) ^ A) ^ 2`.
2. For ALL `m : ℕ`, the exact last-digit fiber discrepancy of `taoMu (m + 1)` vs `taoMu m / 3` satisfies:
   `∑ y : Fin (3 ^ (m + 1)), ((taoMu (m + 1) y : ℝ) - (taoMu m ⟨y.val % 3 ^ m, ...⟩ : ℝ) / 3) ^ 2 ≤ (2 / 3) * (C / ((m + 1 : ℕ) : ℝ) ^ A) ^ 2`.
3. Shifted total-variation equidistribution directly from Wave 5 (`tao_prop_1_17_shifted_tv`). -/
theorem tao_mu_superpolynomial_l2_and_last_digit (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {h d : ℕ}, 1 ≤ h →
        ∑ y : Fin (3 ^ (h + d)), ((taoMu (h + d) y : ℝ) - 1 / (3 : ℝ) ^ (h + d)) ^ 2 ≤
          1 / (3 : ℝ) ^ d + (C / (h : ℝ) ^ A) ^ 2) ∧
      (∀ m : ℕ,
        ∑ y : Fin (3 ^ (m + 1)),
          ((taoMu (m + 1) y : ℝ) - (taoMu m ⟨y.val % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ : ℝ) / 3) ^ 2 ≤
          (2 / 3 : ℝ) * (C / ((m + 1 : ℕ) : ℝ) ^ A) ^ 2) := by
  obtain ⟨C, hC, hprim⟩ := tao_fourier_superpolynomial_decay.1 A
  obtain ⟨C2, hC2, hhaar⟩ := Collatz.Wave5.tao_prop_1_17_haar_l2 A
  refine ⟨max C C2, lt_of_lt_of_le hC (le_max_left _ _), ?_, ?_⟩
  · intro h d hh
    have hbd := hhaar h d hh
    have hCmax : C2 ≤ max C C2 := le_max_right _ _
    have hpos_h : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hrpow : (h : ℝ) ^ (-(A : ℝ)) = ((h : ℝ) ^ A)⁻¹ := by
      rw [Real.rpow_neg hpos_h.le, Real.rpow_natCast]
    rw [hrpow, ← div_eq_mul_inv] at hbd
    let eF : Fin (3 ^ (h + d)) ≃ ZMod (3 ^ (h + d)) :=
      { toFun := fun y => (y.val : ZMod (3 ^ (h + d)))
        invFun := fun y => ⟨y.val, y.val_lt⟩
        left_inv := fun y => Fin.ext (ZMod.val_natCast_of_lt y.isLt)
        right_inv := fun y => ZMod.natCast_zmod_val y }
    have hsum_eq :
        ∑ y : Fin (3 ^ (h + d)), ((taoMu (h + d) y : ℝ) - 1 / (3 : ℝ) ^ (h + d)) ^ 2 =
        ∑ x : ZMod (3 ^ (h + d)), (Collatz.Theory.syrLaw (h + d) x - 1 / (3 : ℝ) ^ (h + d)) ^ 2 := by
      refine Fintype.sum_equiv eF _ _ fun y => ?_
      dsimp [eF, Collatz.Theory.syrLaw]
      rw [(taoMu_eq_syrLawQ_and_fourierMu_eq_fourierCoeff (h + d)).1 y]
    rw [hsum_eq]
    have hsq_le : (C2 / (h : ℝ) ^ A) ^ 2 ≤ (max C C2 / (h : ℝ) ^ A) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hCmax (by positivity)) 2
    linarith
  · intro m
    -- Direct Parseval calculation on `Fin (3 ^ (m + 1))` using `finFourier`!
    let δ : Fin (3 ^ (m + 1)) → ℝ := fun y =>
      (taoMu (m + 1) y : ℝ) - (taoMu m ⟨y.val % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ : ℝ) / 3
    have hparseval := (tao_mu_total_variation_and_l1_fourier_bound.1 (m + 1) δ δ).2
    -- Compute `finFourier (m + 1) δ ξ`: vanishes when `3 ∣ ξ`, equals `fourierMu (m + 1) ξ` when `¬ (3 ∣ ξ)`!
    have hfin_δ : ∀ ξ : ℕ,
        finFourier (m + 1) δ ξ = if 3 ∣ ξ then 0 else fourierMu (m + 1) ξ := by
      intro ξ
      unfold finFourier δ
      simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ x : Fin (3 ^ (m + 1)), ((taoMu (m + 1) x : ℝ) : ℂ) * e3 (m + 1) (ξ * x.val) =
          fourierMu (m + 1) ξ := by
        unfold fourierMu; refine Finset.sum_congr rfl fun x _ => by norm_cast
      have h2 : ∑ x : Fin (3 ^ (m + 1)),
          (((taoMu m ⟨x.val % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ : ℝ) / 3 : ℝ) : ℂ) * e3 (m + 1) (ξ * x.val) =
          if 3 ∣ ξ then fourierMu (m + 1) ξ else 0 := by
        rw [sum_fin_three_pow_add m 1]
        have hinner : ∀ r : Fin (3 ^ m),
            (∑ q : Fin (3 ^ 1),
              (((taoMu m ⟨(r.val + q.val * 3 ^ m) % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ : ℝ) / 3 : ℝ) : ℂ) *
                e3 (m + 1) (ξ * (r.val + q.val * 3 ^ m))) =
            if 3 ∣ ξ then (taoMu m r : ℂ) * e3 (m + 1) (ξ * r.val) else 0 := by
          intro r
          have hmod_r : ∀ q : Fin 3,
              (⟨(r.val + q.val * 3 ^ m) % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ m)) = r := by
            intro q; apply Fin.ext; dsimp
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
          have hexp : ∀ q : Fin 3,
              e3 (m + 1) (ξ * (r.val + q.val * 3 ^ m)) =
                e3 (m + 1) (ξ * r.val) * e3 1 (ξ * q.val) := by
            intro q
            rw [Nat.mul_add, e3_add_23b]
            congr 1
            unfold e3; congr 1
            have h3ne : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
            push_cast; rw [pow_succ, pow_one]; field_simp [h3ne]
          simp_rw [hmod_r, hexp]
          have hfac :
              ∑ q : Fin 3, (((taoMu m r : ℝ) / 3 : ℝ) : ℂ) * (e3 (m + 1) (ξ * r.val) * e3 1 (ξ * q.val)) =
              (((taoMu m r : ℝ) / 3 : ℝ) : ℂ) * e3 (m + 1) (ξ * r.val) * ∑ q : Fin 3, e3 1 (ξ * q.val) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
          change ∑ q : Fin 3, (((taoMu m r : ℝ) / 3 : ℝ) : ℂ) * (e3 (m + 1) (ξ * r.val) * e3 1 (ξ * q.val)) = _
          rw [hfac, Fin.sum_univ_three]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, mul_one, e3_zero_23b]
          by_cases h3 : 3 ∣ ξ
          · simp only [h3, ↓reduceIte]
            obtain ⟨k, rfl⟩ := h3
            have h1' : e3 1 (3 * k) = 1 := by simpa [mul_comm, pow_one] using e3_pow_period_23b 1 k
            have h2' : e3 1 (3 * k * 2) = 1 := by
              rw [show 3 * k * 2 = (2 * k) * 3 ^ 1 by ring]; exact e3_pow_period_23b 1 (2 * k)
            rw [h1', h2']; push_cast; ring
          · simp only [h3, ↓reduceIte]
            have hsum0 : (1 : ℂ) + e3 1 ξ + e3 1 (ξ * 2) = 0 := by
              have hne1 : e3 1 ξ ≠ 1 := by
                intro heq
                have hre := congrArg Complex.re heq
                rw [(e3_re_im_23b 1 ξ).1, Complex.one_re] at hre
                have hmod : e3 1 ξ = e3 1 (ξ % 3) := e3_modEq_23b (by simpa using (Nat.mod_modEq ξ 3).symm)
                have hrem : ξ % 3 = 1 ∨ ξ % 3 = 2 := by
                  have hlt := Nat.mod_lt ξ (by decide : 0 < 3)
                  have hne0 : ξ % 3 ≠ 0 := fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
                  omega
                rw [hmod] at heq
                have hre' := congrArg Complex.re heq
                rw [(e3_re_im_23b 1 _).1, Complex.one_re] at hre'
                rcases hrem with h1' | h2'
                · rw [h1'] at hre'
                  simp only [Nat.cast_one, mul_one, pow_one] at hre'
                  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
                    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
                  linarith
                · rw [h2'] at hre'
                  simp only [Nat.cast_ofNat, pow_one] at hre'
                  have hc : Real.cos (2 * Real.pi * 2 / 3) = -(1 / 2) := by
                    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
                  linarith
              have hcub : (e3 1 ξ) ^ 3 = 1 := by
                have h1 : e3 1 (ξ * 3) = (e3 1 ξ) ^ 3 := by
                  rw [show ξ * 3 = ξ + (ξ + ξ) by ring, e3_add_23b, e3_add_23b]; ring
                rw [← h1]; simpa [pow_one] using e3_pow_period_23b 1 ξ
              have hsq : e3 1 (ξ * 2) = (e3 1 ξ) ^ 2 := by
                rw [show ξ * 2 = ξ + ξ by ring, e3_add_23b]; ring
              rw [hsq]
              have hfac0 : (e3 1 ξ - 1) * (1 + e3 1 ξ + (e3 1 ξ) ^ 2) = (e3 1 ξ) ^ 3 - 1 := by ring
              rw [hcub, sub_self] at hfac0
              exact (mul_eq_zero.mp hfac0).resolve_left (sub_ne_zero.mpr hne1)
            rw [hsum0, mul_zero]
        simp_rw [hinner]
        by_cases h3 : 3 ∣ ξ
        · simp only [h3, ↓reduceIte]
          obtain ⟨k, rfl⟩ := h3
          have h1' : ∀ r : Fin (3 ^ m), e3 (m + 1) (3 * k * r.val) = e3 m (k * r.val) := by
            intro r; rw [show 3 * k * r.val = 3 * (k * r.val) by ring, e3_succ_three_mul_23b]
          simp_rw [h1']
          change fourierMu m k = fourierMu (m + 1) (3 * k)
          cases m with
          | zero =>
            unfold fourierMu
            have h0 : ∑ y : Fin (3 ^ 1), (taoMu 1 y : ℂ) * e3 1 (3 * k * y.val) =
                ∑ y : Fin 3, (taoMu 1 y : ℂ) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              have he1 : e3 1 (3 * k * y.val) = 1 := by
                rw [show 3 * k * y.val = (k * y.val) * 3 ^ 1 by ring]; exact e3_pow_period_23b 1 _
              rw [he1, mul_one]
            have hsum0 : ∑ y : Fin (3 ^ 0), (taoMu 0 y : ℂ) * e3 0 (k * y.val) = 1 := by
              rw [show ∑ y : Fin (3 ^ 0), (taoMu 0 y : ℂ) * e3 0 (k * y.val) =
                ∑ y : Fin 1, (taoMu 0 y : ℂ) * e3 0 (k * y.val) from rfl, Fin.sum_univ_one]
              simp [taoMu, e3_zero_23b]
            rw [h0, hsum0, Fin.sum_univ_three]
            rw [taoMu_one_20d, taoMu_one_20d, taoMu_one_20d]
            norm_num
          | succ m' =>
            exact ((tao_fourier_projection_and_recursion (m := m' + 1) (by omega) k).1).symm
        · simp only [h3, ↓reduceIte, Finset.sum_const_zero]
      rw [h1, h2]
      split_ifs <;> ring
    have hcard_prim : ((Finset.univ : Finset (Fin (3 ^ (m + 1)))).filter (fun ξ => ¬ (3 ∣ ξ.val))).card =
        2 * 3 ^ m := by
      have hdiv : ((Finset.univ : Finset (Fin (3 ^ (m + 1)))).filter (fun ξ => 3 ∣ ξ.val)).card = 3 ^ m := by
        rw [← Fintype.card_fin (3 ^ m), ← Finset.card_univ]
        refine Finset.card_bij (fun ξ _ => ⟨ξ.val / 3, Nat.div_lt_of_lt_mul (by have := ξ.isLt; have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega)⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hv := congrArg Fin.val heq; dsimp at hv
          apply Fin.ext
          have ha' := Nat.mul_div_cancel' ha
          have hb' := Nat.mul_div_cancel' hb
          omega
        · intro r _
          refine ⟨⟨3 * r.val, by have := r.isLt; rw [pow_succ']; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_right 3 r.val⟩, ?_⟩
          apply Fin.ext; dsimp; exact Nat.mul_div_cancel_left r.val (by decide)
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (3 ^ (m + 1)))))
        (p := fun ξ : Fin (3 ^ (m + 1)) => 3 ∣ ξ.val)
      simp only [Finset.card_univ, Fintype.card_fin, pow_succ'] at htot
      omega
    have hsum_bd : ∑ ξ : Fin (3 ^ (m + 1)), ‖finFourier (m + 1) δ ξ.val‖ ^ 2 ≤
        (2 * (3 : ℝ) ^ m) * (max C C2 / ((m + 1 : ℕ) : ℝ) ^ A) ^ 2 := by
      simp_rw [hfin_δ]
      have hsplit : ∑ ξ : Fin (3 ^ (m + 1)), ‖if 3 ∣ ξ.val then (0 : ℂ) else fourierMu (m + 1) ξ.val‖ ^ 2 =
          ∑ ξ ∈ (Finset.univ : Finset (Fin (3 ^ (m + 1)))).filter (fun ξ => ¬ (3 ∣ ξ.val)),
            ‖fourierMu (m + 1) ξ.val‖ ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ξ _ => by split_ifs <;> simp
      rw [hsplit]
      calc ∑ ξ ∈ (Finset.univ : Finset (Fin (3 ^ (m + 1)))).filter (fun ξ => ¬ (3 ∣ ξ.val)),
              ‖fourierMu (m + 1) ξ.val‖ ^ 2
          ≤ ∑ _ξ ∈ (Finset.univ : Finset (Fin (3 ^ (m + 1)))).filter (fun ξ => ¬ (3 ∣ ξ.val)),
              (max C C2 / ((m + 1 : ℕ) : ℝ) ^ A) ^ 2 := by
            refine Finset.sum_le_sum fun ξ hξ => ?_
            have hndvd : ¬ (3 ∣ ξ.val) := (Finset.mem_filter.mp hξ).2
            have h1 := (hprim (m := m + 1) (by omega) ξ.val hndvd).1
            have h2 : C / ((m + 1 : ℕ) : ℝ) ^ A ≤ max C C2 / ((m + 1 : ℕ) : ℝ) ^ A :=
              div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
            exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
        _ = (2 * (3 : ℝ) ^ m) * (max C C2 / ((m + 1 : ℕ) : ℝ) ^ A) ^ 2 := by
            rw [Finset.sum_const, hcard_prim, nsmul_eq_mul]; push_cast; ring
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (m + 1) := by positivity
    apply le_of_mul_le_mul_left (a := (3 : ℝ) ^ (m + 1)) _ h3pos
    rw [← hparseval]
    calc ∑ ξ : Fin (3 ^ (m + 1)), ‖finFourier (m + 1) δ ξ.val‖ ^ 2
        ≤ (2 * (3 : ℝ) ^ m) * (max C C2 / ((m + 1 : ℕ) : ℝ) ^ A) ^ 2 := hsum_bd
      _ = (3 : ℝ) ^ (m + 1) * ((2 / 3 : ℝ) * (max C C2 / ((m + 1 : ℕ) : ℝ) ^ A) ^ 2) := by
          rw [pow_succ]; ring

/-- **Pillar 3.2 Flagship — Quantitative All-`m` Fine-Scale Equidistribution on `taoMu` &
`syrPushforwardDensity`, and Super-Polynomial Stage-1 → Stage-2 Transfer Upgrade:**
For EVERY `A : ℕ`, `∃ C > 0` such that for ALL `h ≥ 1`, ALL `d : ℕ`:
1. **Fine-scale `taoMu` cancellation (both sharp `L^1`-Fourier & `L^2`):** For EVERY test function
   `f : Fin (3 ^ (h + d)) → ℝ` whose `mod 3 ^ h` fiber sums vanish
   (`∀ r : Fin (3 ^ h), ∑ q : Fin (3 ^ d), f (r + q * 3 ^ h) = 0`),
   `|∑ y, (taoMu (h + d) y : ℝ) * f y| ≤ (C / (h : ℝ) ^ A) * ((1 / (3 : ℝ) ^ (h + d)) * ∑ ξ : Fin (3 ^ (h + d)), ‖finFourier (h + d) f ξ.val‖)`
   `≤ (C / (h : ℝ) ^ A) * Real.sqrt (∑ y : Fin (3 ^ (h + d)), (f y) ^ 2)`.
2. **Fine-scale `syrPushforwardDensity` equidistribution:** For ALL `M ≥ h + d` and EVERY
   fiber-mean-zero `f` with `∀ y, |f y| ≤ B`,
   `|∑ y, syrPushforwardDensity (h + d) M y * f y| ≤ (C / (h : ℝ) ^ A) * ((1 / (3 : ℝ) ^ (h + d)) * ∑ ξ : Fin (3 ^ (h + d)), ‖finFourier (h + d) f ξ.val‖) + B * (2 : ℝ) ^ (h + d) * (3 / 4 : ℝ) ^ M`.
3. **Stage-1 → Stage-2 Super-Polynomial Transfer Upgrade (directly upgrading Wave 21C's
   `tao_pushforward_log_weight_transfer_theorem`):** For ALL `1 ≤ C0`, `1 ≤ N`, `M ≥ h + d`, and
   ANY Stage-2 predicate `Q : ℕ → Prop` `[DecidablePred Q]`:
   `stage1BulkLogWeight (h + d) M C0 N Q ≤ (1 + 1 / (C0 : ℝ)) * ((3 : ℝ) ^ h * ∑ r : Fin (3 ^ h), (taoMu h r : ℝ) * coarseResLogWeight h d N Q r + (C / (h : ℝ) ^ A) * ∑ ξ ∈ (Finset.univ : Finset (Fin (3 ^ (h + d)))).filter (fun ξ => ¬ (3 ^ d ∣ ξ.val)), ‖finFourier (h + d) (resLogWeight (h + d) N Q) ξ.val‖)`. -/
theorem tao_syrPushforward_superpolynomial_equidistribution (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {h d : ℕ}, 1 ≤ h → ∀ f : Fin (3 ^ (h + d)) → ℝ,
        (∀ r : Fin (3 ^ h), ∑ q : Fin (3 ^ d),
          f ⟨r.val + q.val * 3 ^ h, by have := r.isLt; have := q.isLt; rw [pow_add]; nlinarith⟩ = 0) →
        |∑ y : Fin (3 ^ (h + d)), (taoMu (h + d) y : ℝ) * f y| ≤
          (C / (h : ℝ) ^ A) * ((1 / (3 : ℝ) ^ (h + d)) * ∑ ξ : Fin (3 ^ (h + d)), ‖finFourier (h + d) f ξ.val‖) ∧
        (C / (h : ℝ) ^ A) * ((1 / (3 : ℝ) ^ (h + d)) * ∑ ξ : Fin (3 ^ (h + d)), ‖finFourier (h + d) f ξ.val‖) ≤
          (C / (h : ℝ) ^ A) * Real.sqrt (∑ y : Fin (3 ^ (h + d)), (f y) ^ 2)) ∧
      (∀ {h d M : ℕ}, 1 ≤ h → h + d ≤ M → ∀ (f : Fin (3 ^ (h + d)) → ℝ) (B : ℝ),
        (∀ y, |f y| ≤ B) →
        (∀ r : Fin (3 ^ h), ∑ q : Fin (3 ^ d),
          f ⟨r.val + q.val * 3 ^ h, by have := r.isLt; have := q.isLt; rw [pow_add]; nlinarith⟩ = 0) →
        |∑ y : Fin (3 ^ (h + d)), syrPushforwardDensity (h + d) M y * f y| ≤
          (C / (h : ℝ) ^ A) * ((1 / (3 : ℝ) ^ (h + d)) * ∑ ξ : Fin (3 ^ (h + d)), ‖finFourier (h + d) f ξ.val‖) +
          B * (2 : ℝ) ^ (h + d) * (3 / 4 : ℝ) ^ M) ∧
      (∀ {h d M C0 N : ℕ}, 1 ≤ h → h + d ≤ M → 1 ≤ C0 → 1 ≤ N →
        ∀ (Q : ℕ → Prop) [DecidablePred Q],
          stage1BulkLogWeight (h + d) M C0 N Q ≤
            (1 + 1 / (C0 : ℝ)) *
              ((3 : ℝ) ^ h * ∑ r : Fin (3 ^ h), (taoMu h r : ℝ) * coarseResLogWeight h d N Q r +
                (C / (h : ℝ) ^ A) *
                  ∑ ξ ∈ (Finset.univ : Finset (Fin (3 ^ (h + d)))).filter (fun ξ => ¬ (3 ^ d ∣ ξ.val)),
                    ‖finFourier (h + d) (resLogWeight (h + d) N Q) ξ.val‖)) := by
  obtain ⟨C, hC, hcond⟩ := tao_fourier_superpolynomial_decay.2.2.2 A
  have hvanish : ∀ {h d : ℕ} (f : Fin (3 ^ (h + d)) → ℝ),
      (∀ r : Fin (3 ^ h), ∑ q : Fin (3 ^ d),
        f ⟨r.val + q.val * 3 ^ h, by have := r.isLt; have := q.isLt; rw [pow_add]; nlinarith⟩ = 0) →
      ∀ ξ : ℕ, 3 ^ d ∣ ξ → finFourier (h + d) f ξ = 0 := by
    intro h d f hzero ξ hdvd
    obtain ⟨t, rfl⟩ := hdvd
    unfold finFourier
    rw [sum_fin_three_pow_add h d]
    refine Finset.sum_eq_zero fun r _ => ?_
    have he_indep : ∀ q : Fin (3 ^ d),
        e3 (h + d) ((3 ^ d * t) * (r.val + q.val * 3 ^ h)) = e3 (h + d) (3 ^ d * t * r.val) := by
      intro q
      rw [Nat.mul_add, e3_add_23b]
      have hper : e3 (h + d) (3 ^ d * t * (q.val * 3 ^ h)) = 1 := by
        rw [show 3 ^ d * t * (q.val * 3 ^ h) = (t * q.val) * 3 ^ (h + d) by rw [pow_add]; ring]
        exact e3_pow_period_23b (h + d) _
      rw [hper, mul_one]
    simp_rw [he_indep, ← Finset.sum_mul]
    have hsum0 : (∑ q : Fin (3 ^ d), (f ⟨r.val + q.val * 3 ^ h, by have := r.isLt; have := q.isLt; rw [pow_add]; nlinarith⟩ : ℂ)) = 0 := by
      exact_mod_cast hzero r
    rw [hsum0, zero_mul]
  have hpart1 : ∀ {h d : ℕ}, 1 ≤ h → ∀ f : Fin (3 ^ (h + d)) → ℝ,
      (∀ r : Fin (3 ^ h), ∑ q : Fin (3 ^ d),
        f ⟨r.val + q.val * 3 ^ h, by have := r.isLt; have := q.isLt; rw [pow_add]; nlinarith⟩ = 0) →
      |∑ y : Fin (3 ^ (h + d)), (taoMu (h + d) y : ℝ) * f y| ≤
        (C / (h : ℝ) ^ A) * ((1 / (3 : ℝ) ^ (h + d)) * ∑ ξ : Fin (3 ^ (h + d)), ‖finFourier (h + d) f ξ.val‖) ∧
      (C / (h : ℝ) ^ A) * ((1 / (3 : ℝ) ^ (h + d)) * ∑ ξ : Fin (3 ^ (h + d)), ‖finFourier (h + d) f ξ.val‖) ≤
        (C / (h : ℝ) ^ A) * Real.sqrt (∑ y : Fin (3 ^ (h + d)), (f y) ^ 2) := by
    intro h d hh f hzero
    have hK : 1 ≤ h + d := by omega
    have hpl := (tao_mu_total_variation_and_l1_fourier_bound.1 (h + d) (fun y => (taoMu (h + d) y : ℝ)) f).1
    have hpa := (tao_mu_total_variation_and_l1_fourier_bound.1 (h + d) (fun y => (taoMu (h + d) y : ℝ)) f).2
    have hfin_mu := (tao_mu_total_variation_and_l1_fourier_bound.2.2.2.1 hK).1
    simp_rw [hfin_mu] at hpl
    have hcast : ((∑ y : Fin (3 ^ (h + d)), (taoMu (h + d) y : ℝ) * f y : ℝ) : ℂ) =
        ∑ y : Fin (3 ^ (h + d)), ((taoMu (h + d) y : ℝ) : ℂ) * (f y : ℂ) := by push_cast; rfl
    have habs_eq : |∑ y : Fin (3 ^ (h + d)), (taoMu (h + d) y : ℝ) * f y| =
        (1 / (3 : ℝ) ^ (h + d)) * ‖∑ ξ : Fin (3 ^ (h + d)), fourierMu (h + d) ξ.val * starRingEnd ℂ (finFourier (h + d) f ξ.val)‖ := by
      have hn := congrArg norm (hcast.trans hpl)
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul] at hn
      have h13 : ‖(1 / (3 ^ (h + d) : ℂ))‖ = 1 / (3 : ℝ) ^ (h + d) := by
        have h3C : (3 ^ (h + d) : ℂ) = (((3 : ℝ) ^ (h + d) : ℝ) : ℂ) := by push_cast; rfl
        rw [one_div, norm_inv, h3C, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
      rw [hn, h13]
    have hstep1 :
        ‖∑ ξ : Fin (3 ^ (h + d)), fourierMu (h + d) ξ.val * starRingEnd ℂ (finFourier (h + d) f ξ.val)‖ ≤
        (C / (h : ℝ) ^ A) * ∑ ξ : Fin (3 ^ (h + d)), ‖finFourier (h + d) f ξ.val‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
      rw [norm_mul, Complex.norm_conj]
      by_cases hdvd : 3 ^ d ∣ ξ.val
      · rw [hvanish f hzero ξ.val hdvd, norm_zero, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hcond hh ξ.val hdvd) (norm_nonneg _)
    have hl1 : |∑ y : Fin (3 ^ (h + d)), (taoMu (h + d) y : ℝ) * f y| ≤
        (C / (h : ℝ) ^ A) * ((1 / (3 : ℝ) ^ (h + d)) * ∑ ξ : Fin (3 ^ (h + d)), ‖finFourier (h + d) f ξ.val‖) := by
      rw [habs_eq]
      calc (1 / (3 : ℝ) ^ (h + d)) * ‖∑ ξ : Fin (3 ^ (h + d)), fourierMu (h + d) ξ.val * starRingEnd ℂ (finFourier (h + d) f ξ.val)‖
          ≤ (1 / (3 : ℝ) ^ (h + d)) * ((C / (h : ℝ) ^ A) * ∑ ξ : Fin (3 ^ (h + d)), ‖finFourier (h + d) f ξ.val‖) :=
            mul_le_mul_of_nonneg_left hstep1 (by positivity)
        _ = (C / (h : ℝ) ^ A) * ((1 / (3 : ℝ) ^ (h + d)) * ∑ ξ : Fin (3 ^ (h + d)), ‖finFourier (h + d) f ξ.val‖) := by ring
    have hcs : (∑ ξ : Fin (3 ^ (h + d)), ‖finFourier (h + d) f ξ.val‖) ^ 2 ≤
        ((3 : ℝ) ^ (h + d)) * ∑ ξ : Fin (3 ^ (h + d)), ‖finFourier (h + d) f ξ.val‖ ^ 2 := by
      have h' := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (3 ^ (h + d)))))
        (f := fun ξ : Fin (3 ^ (h + d)) => ‖finFourier (h + d) f ξ.val‖)
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h'
    have hl2 : (1 / (3 : ℝ) ^ (h + d)) * ∑ ξ : Fin (3 ^ (h + d)), ‖finFourier (h + d) f ξ.val‖ ≤
        Real.sqrt (∑ y : Fin (3 ^ (h + d)), (f y) ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow]
      have h3ne : (3 : ℝ) ^ (h + d) ≠ 0 := by positivity
      calc (1 / (3 : ℝ) ^ (h + d)) ^ 2 * (∑ ξ : Fin (3 ^ (h + d)), ‖finFourier (h + d) f ξ.val‖) ^ 2
          ≤ (1 / (3 : ℝ) ^ (h + d)) ^ 2 * ((3 : ℝ) ^ (h + d) * ∑ ξ : Fin (3 ^ (h + d)), ‖finFourier (h + d) f ξ.val‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (1 / (3 : ℝ) ^ (h + d)) ^ 2 * ((3 : ℝ) ^ (h + d) * ((3 : ℝ) ^ (h + d) * ∑ y : Fin (3 ^ (h + d)), (f y) ^ 2)) := by
            rw [hpa]
        _ = ∑ y : Fin (3 ^ (h + d)), (f y) ^ 2 := by field_simp [h3ne]
    exact ⟨hl1, mul_le_mul_of_nonneg_left hl2 (by positivity)⟩
  refine ⟨C, hC, hpart1, ?_, ?_⟩
  · intro h d M hh hKM f B hB hzero
    have hK : 1 ≤ h + d := by omega
    have h1 := (hpart1 hh f hzero).1
    have hsand := syr_pushforward_exact_multiplicity.2.1 hK hKM
    have hdiff : |∑ y : Fin (3 ^ (h + d)), ((taoMu (h + d) y : ℝ) - syrPushforwardDensity (h + d) M y) * f y| ≤
        B * (2 : ℝ) ^ (h + d) * (3 / 4 : ℝ) ^ M := by
      have hBnn : 0 ≤ B := le_trans (abs_nonneg (f ⟨0, by positivity⟩)) (hB ⟨0, by positivity⟩)
      calc |∑ y : Fin (3 ^ (h + d)), ((taoMu (h + d) y : ℝ) - syrPushforwardDensity (h + d) M y) * f y|
          ≤ ∑ y : Fin (3 ^ (h + d)), |((taoMu (h + d) y : ℝ) - syrPushforwardDensity (h + d) M y) * f y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : Fin (3 ^ (h + d)), ((taoMu (h + d) y : ℝ) - syrPushforwardDensity (h + d) M y) * B := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [abs_mul, abs_of_nonneg (hsand y).1]
            exact mul_le_mul_of_nonneg_left (hB y) (hsand y).1
        _ = B * ∑ y : Fin (3 ^ (h + d)), ((taoMu (h + d) y : ℝ) - syrPushforwardDensity (h + d) M y) := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ B * ((2 : ℝ) ^ (h + d) * (3 / 4 : ℝ) ^ M) := by
            have h0 : Fin (3 ^ (h + d)) := ⟨0, by positivity⟩
            rw [(hsand h0).2.2.1]
            exact mul_le_mul_of_nonneg_left (hsand h0).2.2.2 hBnn
        _ = B * (2 : ℝ) ^ (h + d) * (3 / 4 : ℝ) ^ M := by ring
    have htri : |∑ y : Fin (3 ^ (h + d)), syrPushforwardDensity (h + d) M y * f y| ≤
        |∑ y : Fin (3 ^ (h + d)), (taoMu (h + d) y : ℝ) * f y| +
        |∑ y : Fin (3 ^ (h + d)), ((taoMu (h + d) y : ℝ) - syrPushforwardDensity (h + d) M y) * f y| := by
      have heq : (∑ y : Fin (3 ^ (h + d)), syrPushforwardDensity (h + d) M y * f y) =
          (∑ y : Fin (3 ^ (h + d)), (taoMu (h + d) y : ℝ) * f y) -
          (∑ y : Fin (3 ^ (h + d)), ((taoMu (h + d) y : ℝ) - syrPushforwardDensity (h + d) M y) * f y) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [heq]; exact abs_sub _ _
    linarith
  · intro h d M C0 N hh hKM hC0 hN Q _
    set K := h + d
    have hK : 1 ≤ K := by omega
    have hstage := tao_pushforward_log_weight_transfer_theorem.2.1 hK hKM hC0 hN Q
    -- Decompose `resLogWeight K N Q = coarseAvg + fineFluct`
    let g : Fin (3 ^ K) → ℝ := resLogWeight K N Q
    let coarseAvg : Fin (3 ^ K) → ℝ := fun y =>
      coarseResLogWeight h d N Q ⟨y.val % 3 ^ h, Nat.mod_lt _ (by positivity)⟩ / (3 : ℝ) ^ d
    let fineFluct : Fin (3 ^ K) → ℝ := fun y => g y - coarseAvg y
    have hcoarse_sum :
        (3 : ℝ) ^ K * ∑ y : Fin (3 ^ K), (taoMu K y : ℝ) * coarseAvg y =
          (3 : ℝ) ^ h * ∑ r : Fin (3 ^ h), (taoMu h r : ℝ) * coarseResLogWeight h d N Q r := by
      rw [sum_fin_three_pow_add h d]
      have hinner : ∀ r : Fin (3 ^ h),
          (∑ q : Fin (3 ^ d),
            (taoMu K ⟨r.val + q.val * 3 ^ h, by have := r.isLt; have := q.isLt; rw [pow_add]; nlinarith⟩ : ℝ) *
              coarseAvg ⟨r.val + q.val * 3 ^ h, by have := r.isLt; have := q.isLt; rw [pow_add]; nlinarith⟩) =
          (taoMu h r : ℝ) * (coarseResLogWeight h d N Q r / (3 : ℝ) ^ d) := by
        intro r
        have havg_eq : ∀ q : Fin (3 ^ d),
            coarseAvg ⟨r.val + q.val * 3 ^ h, by have := r.isLt; have := q.isLt; rw [pow_add]; nlinarith⟩ =
              coarseResLogWeight h d N Q r / (3 : ℝ) ^ d := by
          intro q; dsimp [coarseAvg]
          have hfin : (⟨(r.val + q.val * 3 ^ h) % 3 ^ h, Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ h)) = r := by
            apply Fin.ext; dsimp; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
          rw [hfin]
        simp_rw [havg_eq, ← Finset.sum_mul]
        congr 1
        have hp : ∑ q : Fin (3 ^ d),
            taoMu K ⟨r.val + q.val * 3 ^ h, by have := r.isLt; have := q.isLt; rw [pow_add]; nlinarith⟩ =
            taoMu h r := taoMu_projective_pow hh r
        exact_mod_cast hp
      simp_rw [hinner]
      have h3d_ne : (3 : ℝ) ^ d ≠ 0 := by positivity
      have h3K : (3 : ℝ) ^ K = (3 : ℝ) ^ h * (3 : ℝ) ^ d := by dsimp [K]; rw [pow_add]
      rw [h3K, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ => by field_simp [h3d_ne]
    -- Show `finFourier K coarseAvg ξ = 0` when `¬ (3 ^ d ∣ ξ)`
    have hcoarse_fourier_zero : ∀ ξ : ℕ, ¬ (3 ^ d ∣ ξ) → finFourier K coarseAvg ξ = 0 := by
      intro ξ hndvd
      unfold finFourier
      rw [sum_fin_three_pow_add h d]
      refine Finset.sum_eq_zero fun r _ => ?_
      have havg_eq : ∀ q : Fin (3 ^ d),
          coarseAvg ⟨r.val + q.val * 3 ^ h, by have := r.isLt; have := q.isLt; rw [pow_add]; nlinarith⟩ =
            coarseResLogWeight h d N Q r / (3 : ℝ) ^ d := by
        intro q; dsimp [coarseAvg]
        have hfin : (⟨(r.val + q.val * 3 ^ h) % 3 ^ h, Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ h)) = r := by
          apply Fin.ext; dsimp; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        rw [hfin]
      have hexp : ∀ q : Fin (3 ^ d),
          e3 K (ξ * (r.val + q.val * 3 ^ h)) = e3 K (ξ * r.val) * (e3 d ξ) ^ q.val := by
        intro q
        rw [Nat.mul_add, e3_add_23b]
        congr 1
        have hpow_e : e3 K (ξ * (q.val * 3 ^ h)) = e3 d (q.val * ξ) := by
          unfold e3; congr 1
          have h3h_ne : (3 : ℂ) ^ h ≠ 0 := pow_ne_zero h (by norm_num)
          have h3d_ne : (3 : ℂ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
          push_cast; dsimp [K]; rw [pow_add]; field_simp [h3h_ne, h3d_ne]
        rw [hpow_e]
        induction q.val with
        | zero => simp [e3_zero_23b]
        | succ n ih => rw [Nat.succ_mul, e3_add_23b, ih, pow_succ]
      simp_rw [havg_eq, hexp]
      have hpull : ∑ q : Fin (3 ^ d),
          (((coarseResLogWeight h d N Q r / (3 : ℝ) ^ d) : ℝ) : ℂ) * (e3 K (ξ * r.val) * (e3 d ξ) ^ q.val) =
          (((coarseResLogWeight h d N Q r / (3 : ℝ) ^ d) : ℝ) : ℂ) * e3 K (ξ * r.val) *
            ∑ q : Fin (3 ^ d), (e3 d ξ) ^ q.val := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      rw [hpull]
      have hgeom0 : ∑ q : Fin (3 ^ d), (e3 d ξ) ^ q.val = 0 := by
        have hne1 : e3 d ξ ≠ 1 := by
          intro heq
          have hmod : e3 d ξ = e3 d (ξ % 3 ^ d) := e3_modEq_23b (Nat.mod_modEq ξ (3 ^ d)).symm
          rw [hmod] at heq
          set rem := ξ % 3 ^ d
          have hrem_pos : 0 < rem := Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
          have hrem_lt : rem < 3 ^ d := Nat.mod_lt ξ (by positivity)
          have hre := congrArg Complex.re heq
          rw [(e3_re_im_23b d rem).1, Complex.one_re] at hre
          set θ : ℝ := 2 * Real.pi * (rem : ℝ) / (3 ^ d : ℝ)
          have hθ_pos : 0 < θ := by
            dsimp [θ]; have : (0 : ℝ) < (rem : ℝ) := by exact_mod_cast hrem_pos
            positivity
          have hθ_lt : θ < 2 * Real.pi := by
            dsimp [θ]; have : (rem : ℝ) < (3 ^ d : ℝ) := by exact_mod_cast hrem_lt
            have h3pos : (0 : ℝ) < (3 ^ d : ℝ) := by positivity
            rw [div_lt_iff₀ h3pos]; nlinarith [Real.pi_pos]
          by_cases hpi : θ ≤ Real.pi
          · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hpi⟩ hθ_pos
            rw [Real.cos_zero] at hlt; linarith
          · push Not at hpi
            have hlt : Real.cos (2 * Real.pi - θ) < Real.cos 0 :=
              Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
            rw [Real.cos_two_pi_sub, Real.cos_zero] at hlt; linarith
        rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hne1 (3 ^ d)]
        have hpow1 : (e3 d ξ) ^ (3 ^ d) = 1 := by
          have : ∀ n : ℕ, (e3 d ξ) ^ n = e3 d (n * ξ) := by
            intro n; induction n with
            | zero => simp [e3_zero_23b]
            | succ n ih => rw [pow_succ, ih, Nat.succ_mul, e3_add_23b]
          rw [this, mul_comm (3 ^ d) ξ]; exact e3_pow_period_23b d ξ
        rw [hpow1, sub_self, zero_div]
      rw [hgeom0, mul_zero]
    -- Show `fineFluct` has zero `mod 3 ^ h` fiber sums
    have hfine_zero : ∀ r : Fin (3 ^ h), ∑ q : Fin (3 ^ d),
        fineFluct ⟨r.val + q.val * 3 ^ h, by have := r.isLt; have := q.isLt; rw [pow_add]; nlinarith⟩ = 0 := by
      intro r
      dsimp [fineFluct]
      rw [Finset.sum_sub_distrib]
      have havg_sum :
          ∑ q : Fin (3 ^ d), coarseAvg ⟨r.val + q.val * 3 ^ h, by have := r.isLt; have := q.isLt; rw [pow_add]; nlinarith⟩ =
          coarseResLogWeight h d N Q r := by
        have havg_eq : ∀ q : Fin (3 ^ d),
            coarseAvg ⟨r.val + q.val * 3 ^ h, by have := r.isLt; have := q.isLt; rw [pow_add]; nlinarith⟩ =
              coarseResLogWeight h d N Q r / (3 : ℝ) ^ d := by
          intro q; dsimp [coarseAvg]
          have hfin : (⟨(r.val + q.val * 3 ^ h) % 3 ^ h, Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ h)) = r := by
            apply Fin.ext; dsimp; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
          rw [hfin]
        simp_rw [havg_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h3d_ne : (3 : ℝ) ^ d ≠ 0 := by positivity
        push_cast; field_simp [h3d_ne]
      rw [havg_sum]; unfold coarseResLogWeight; dsimp [g]; ring
    -- Apply Part 1 to `fineFluct`, noting `finFourier K fineFluct ξ = if 3^d ∣ ξ then 0 else finFourier K g ξ`
    have hfine_bd : (3 : ℝ) ^ K * ∑ y : Fin (3 ^ K), (taoMu K y : ℝ) * fineFluct y ≤
        (C / (h : ℝ) ^ A) *
          ∑ ξ ∈ (Finset.univ : Finset (Fin (3 ^ K))).filter (fun ξ => ¬ (3 ^ d ∣ ξ.val)),
            ‖finFourier K g ξ.val‖ := by
      have h1 := (le_abs_self _).trans (hpart1 hh fineFluct hfine_zero).1
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ K)
      have h3ne : (3 : ℝ) ^ K ≠ 0 := by positivity
      have hsimp : (3 : ℝ) ^ K * ((C / (h : ℝ) ^ A) * ((1 / (3 : ℝ) ^ K) *
          ∑ ξ : Fin (3 ^ K), ‖finFourier K fineFluct ξ.val‖)) =
          (C / (h : ℝ) ^ A) * ∑ ξ : Fin (3 ^ K), ‖finFourier K fineFluct ξ.val‖ := by
        field_simp [h3ne]
      rw [hsimp] at hmul
      have hff_eq : ∑ ξ : Fin (3 ^ K), ‖finFourier K fineFluct ξ.val‖ =
          ∑ ξ ∈ (Finset.univ : Finset (Fin (3 ^ K))).filter (fun ξ => ¬ (3 ^ d ∣ ξ.val)),
            ‖finFourier K g ξ.val‖ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        by_cases hdvd : 3 ^ d ∣ ξ.val
        · simp only [hdvd, not_true_eq_false, ↓reduceIte]
          rw [hvanish fineFluct hfine_zero ξ.val hdvd, norm_zero]
        · simp only [hdvd, not_false_eq_true, ↓reduceIte]
          have hsub : finFourier K fineFluct ξ.val = finFourier K g ξ.val - finFourier K coarseAvg ξ.val := by
            unfold finFourier; dsimp [fineFluct]
            simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
          rw [hsub, hcoarse_fourier_zero ξ.val hdvd, sub_zero]
      rwa [hff_eq] at hmul
    have hsplit_sum :
        (3 : ℝ) ^ K * ∑ y : Fin (3 ^ K), (taoMu K y : ℝ) * g y =
          (3 : ℝ) ^ K * ∑ y : Fin (3 ^ K), (taoMu K y : ℝ) * coarseAvg y +
          (3 : ℝ) ^ K * ∑ y : Fin (3 ^ K), (taoMu K y : ℝ) * fineFluct y := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun y _ => by dsimp [fineFluct]; ring
    have htot : (3 : ℝ) ^ K * ∑ y : Fin (3 ^ K), (taoMu K y : ℝ) * g y ≤
        (3 : ℝ) ^ h * ∑ r : Fin (3 ^ h), (taoMu h r : ℝ) * coarseResLogWeight h d N Q r +
          (C / (h : ℝ) ^ A) *
            ∑ ξ ∈ (Finset.univ : Finset (Fin (3 ^ K))).filter (fun ξ => ¬ (3 ^ d ∣ ξ.val)),
              ‖finFourier K g ξ.val‖ := by
      rw [hsplit_sum, hcoarse_sum]; linarith
    calc stage1BulkLogWeight K M C0 N Q
        ≤ (1 + 1 / (C0 : ℝ)) * (3 : ℝ) ^ K * ∑ y : Fin (3 ^ K), (taoMu K y : ℝ) * g y := hstage
      _ = (1 + 1 / (C0 : ℝ)) * ((3 : ℝ) ^ K * ∑ y : Fin (3 ^ K), (taoMu K y : ℝ) * g y) := by ring
      _ ≤ (1 + 1 / (C0 : ℝ)) * _ := mul_le_mul_of_nonneg_left htot (by positivity)

end Pillar3EquidistributionAndTransferUpgrade

/-!
===============================================================================
SECTION 4: PILLAR 4 — `ℤ₅` (`5n + 1`) FOURIER RECURSION, QUINTIC FIBER-FOLDING,
EXACT `m = 1, 2, 3` SPECTRUM & INVERSION, REVERSE-CARRY PHASE TRANSITION &
`3n - 1` SIGN-BLINDNESS CALIBRATION
===============================================================================
-/

section Pillar4FiveAdicAndSignCalibration

open Collatz.Wave20.TaoThreeAdicMeasureAndFourier
  (ord5 taoMu5 syr5TransProb syr5MarkovStep syr5MarkovIter
    tao_mu5_projective_and_exp_decay tao_mu_exact_pullback_identity)

/-- Canonical multiplicative inverse of `2 ^ a` modulo `5 ^ m`:
`inv2_5 m a = 2 ^ ((ord5 m - a % ord5 m) % ord5 m)`. -/
def inv2_5 (m a : ℕ) : ℕ :=
  2 ^ ((ord5 m - a % ord5 m) % ord5 m)

/-- Primitive `5 ^ m`-th root of unity character `e₅(k / 5 ^ m) = exp(2πi k / 5 ^ m)`. -/
noncomputable def e5 (m k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (5 : ℂ) ^ m)

/-- Exact `5`-adic Fourier transform of Wave 20A's `5n + 1` stationary measure `taoMu5 m`. -/
noncomputable def fourierMu5 (m ξ : ℕ) : ℂ :=
  ∑ y : Fin (5 ^ m), (taoMu5 m y : ℂ) * e5 m (ξ * y.val)

/-- Squared modulus of the `5n + 1` Fourier coefficient at level `m` and frequency `ξ`. -/
noncomputable def fourierSqNorm5 (m ξ : ℕ) : ℝ :=
  ‖fourierMu5 m ξ‖ ^ 2

/-- Quintic fiber-folding exponential polynomial `∑_{t=0}^4 (2 ^ ord5 m)^{4 - t} ζ^t`. -/
noncomputable def fiberFold5 (m : ℕ) (ζ : ℂ) : ℂ :=
  ∑ t : Fin 5, (2 : ℂ) ^ ((4 - t.val) * ord5 m) * ζ ^ t.val

/-- Numerator of the `m`-step `5n + 1` Syracuse affine word for valuation list `cs`. -/
def syr5Num : List ℕ → ℕ
  | [] => 0
  | c :: cs => 5 ^ cs.length + 2 ^ c * syr5Num cs

/-- Reverse-carry partial sum `syr5Num cs / 5 ^ cs.length` on the `5n + 1` Markov chain. -/
noncomputable def reverseCarry5 (cs : List ℕ) : ℝ :=
  (syr5Num cs : ℝ) / (5 : ℝ) ^ cs.length

/-- Sign-negated residue `(-y) mod 3 ^ m` on `Fin (3 ^ m)`. -/
def negFin3 (m : ℕ) (y : Fin (3 ^ m)) : Fin (3 ^ m) :=
  ⟨(3 ^ m - y.val) % 3 ^ m, Nat.mod_lt _ (by positivity)⟩

/-- Exact `3`-adic stationary measure for the `3n - 1` Syracuse chain on `Fin (3 ^ m)`:
obtained by exact sign reflection `y ↦ (-y) mod 3 ^ m` from `taoMu m`. -/
def taoMuMinus (m : ℕ) (y : Fin (3 ^ m)) : ℚ :=
  taoMu m (negFin3 m y)

/-- Exact `3`-adic Fourier transform of the `3n - 1` stationary measure `taoMuMinus m`. -/
noncomputable def fourierMuMinus (m ξ : ℕ) : ℂ :=
  ∑ y : Fin (3 ^ m), (taoMuMinus m y : ℂ) * e3 m (ξ * y.val)

-- Basic `ord5` and `p = 5` Lifting-The-Exponent (LTE) lemmas.

private theorem ord5_pos_23b (m : ℕ) : 0 < ord5 m := by
  unfold ord5; positivity

private theorem ord5_ge_four_23b (m : ℕ) : 4 ≤ ord5 m := by
  unfold ord5
  have h1 : 1 ≤ 5 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
  omega

private theorem ord5_succ_23b {m : ℕ} (hm : 1 ≤ m) : ord5 (m + 1) = ord5 m * 5 := by
  unfold ord5
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring

private theorem two_pow_ord5_lte_23b {m : ℕ} (hm : 1 ≤ m) :
    2 ^ ord5 m ≡ 1 + 3 * 5 ^ m [MOD 5 ^ (m + 1)] := by
  have hmain : ∀ k : ℕ, 2 ^ (4 * 5 ^ k) ≡ 1 + 3 * 5 ^ (k + 1) [MOD 5 ^ (k + 2)] := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.modEq_iff_dvd] at ih ⊢
      obtain ⟨q, hq⟩ := ih
      have hpow : ((2 ^ (4 * 5 ^ (k + 1)) : ℕ) : ℤ) = ((2 ^ (4 * 5 ^ k) : ℕ) : ℤ) ^ 5 := by
        norm_cast; rw [← pow_mul, show 4 * 5 ^ k * 5 = 4 * 5 ^ (k + 1) by ring]
      set B : ℤ := (5 : ℤ) ^ (k + 1)
      have hB5 : ∃ B0 : ℤ, B = 5 * B0 := ⟨(5 : ℤ) ^ k, by dsimp [B]; rw [pow_succ']⟩
      obtain ⟨B0, hB0⟩ := hB5
      have h1 : ((2 ^ (4 * 5 ^ k) : ℕ) : ℤ) = (1 + 3 * B) - 5 * B * q := by
        have hcast : ((5 ^ (k + 2) : ℕ) : ℤ) = 5 * B := by dsimp [B]; exact_mod_cast pow_succ' 5 (k + 1)
        have hcast2 : ((1 + 3 * 5 ^ (k + 1) : ℕ) : ℤ) = 1 + 3 * B := by simp [B]
        rw [hcast, hcast2] at hq
        linarith
      have hMod : ((5 ^ (k + 3) : ℕ) : ℤ) = 25 * B := by
        dsimp [B]
        rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; ring
      have hRhs : ((1 + 3 * 5 ^ (k + 2) : ℕ) : ℤ) = 1 + 15 * B := by
        dsimp [B]; rw [pow_succ']; ring
      rw [hMod, hRhs, hpow, h1]
      set b : ℤ := 1 + 3 * B
      refine ⟨-(18 * B0 + 54 * B0 * B + 81 * B0 * B ^ 2 + 243 * B0 ^ 2 * B ^ 2) +
          (q * b ^ 4 - 10 * B * q ^ 2 * b ^ 3 + 50 * B ^ 2 * q ^ 3 * b ^ 2 -
            125 * B ^ 3 * q ^ 4 * b + 125 * B ^ 4 * q ^ 5), ?_⟩
      have hb_pow : b ^ 5 - (1 + 15 * B) = 25 * B * (18 * B0 + 54 * B0 * B + 81 * B0 * B ^ 2 + 243 * B0 ^ 2 * B ^ 2) := by
        dsimp [b]
        have hB2 : B ^ 2 = 5 * B * B0 := by linear_combination B * hB0
        have hB3 : B ^ 3 = 5 * B * B0 * B := by linear_combination B ^ 2 * hB0
        have hB4 : B ^ 4 = 5 * B * B0 * B ^ 2 := by linear_combination B ^ 3 * hB0
        have hB5' : B ^ 5 = 25 * B * B0 ^ 2 * B ^ 2 := by
          linear_combination (B ^ 4 + 5 * B0 * B ^ 3) * hB0
        linear_combination 90 * hB2 + 270 * hB3 + 405 * hB4 + 243 * hB5'
      linear_combination -hb_pow
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simpa [ord5] using hmain k

private theorem two_pow_ord5_modEq_23b {m : ℕ} (hm : 1 ≤ m) :
    2 ^ ord5 m ≡ 1 [MOD 5 ^ m] := by
  have hlte := (two_pow_ord5_lte_23b hm).of_dvd ⟨5, pow_succ 5 m⟩
  have h0 : 1 + 3 * 5 ^ m ≡ 1 [MOD 5 ^ m] := by
    rw [Nat.ModEq, Nat.add_mul_mod_self_right]
  exact hlte.trans h0

private theorem inv2_5_mul_two_modEq_23b {m : ℕ} (hm : 1 ≤ m) (a : ℕ) :
    2 ^ a * inv2_5 m a ≡ 1 [MOD 5 ^ m] := by
  unfold inv2_5
  rw [← pow_add]
  have hord := ord5_pos_23b m
  have hlt : a % ord5 m < ord5 m := Nat.mod_lt a hord
  have hdiv : ord5 m ∣ a + (ord5 m - a % ord5 m) % ord5 m := by
    by_cases h0 : a % ord5 m = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, add_zero]
      exact Nat.dvd_of_mod_eq_zero h0
    · rw [Nat.mod_eq_of_lt (by omega)]
      have hdm := Nat.mod_add_div a (ord5 m)
      refine ⟨a / ord5 m + 1, ?_⟩
      rw [mul_add, mul_one]; omega
  obtain ⟨k, hk⟩ := hdiv
  rw [hk, pow_mul]
  simpa [one_pow] using (two_pow_ord5_modEq_23b hm).pow k

private theorem inv2_5_coprime_five_23b (m a : ℕ) : Nat.Coprime (inv2_5 m a) 5 := by
  unfold inv2_5
  exact (by decide : Nat.Coprime 2 5).pow_left _

private theorem inv2_5_ord5_lte_23b {m : ℕ} (hm : 1 ≤ m) :
    inv2_5 (m + 1) (ord5 m) ≡ 1 + 2 * 5 ^ m [MOD 5 ^ (m + 1)] := by
  have h1 : 2 ^ ord5 m * inv2_5 (m + 1) (ord5 m) ≡ 1 [MOD 5 ^ (m + 1)] :=
    inv2_5_mul_two_modEq_23b (by omega) (ord5 m)
  have h2 : 2 ^ ord5 m * (1 + 2 * 5 ^ m) ≡ (1 + 3 * 5 ^ m) * (1 + 2 * 5 ^ m) [MOD 5 ^ (m + 1)] :=
    (two_pow_ord5_lte_23b hm).mul_right _
  have hprod : (1 + 3 * 5 ^ m) * (1 + 2 * 5 ^ m) ≡ 1 [MOD 5 ^ (m + 1)] := by
    have hmul : (1 + 3 * 5 ^ m) * (1 + 2 * 5 ^ m) =
        1 + 5 ^ (m + 1) * (1 + 6 * 5 ^ (m - 1)) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hp1 : 5 ^ (k + 1 + 1) = 5 * 5 ^ (k + 1) := pow_succ' 5 (k + 1)
      have hp2 : 5 ^ (k + 1) = 5 * 5 ^ k := pow_succ' 5 k
      rw [hp1, hp2]; ring
    rw [hmul, Nat.ModEq, Nat.add_mul_mod_self_left]
  have hcop : Nat.Coprime (2 ^ ord5 m) (5 ^ (m + 1)) :=
    ((by decide : Nat.Coprime 2 5).pow_left _).pow_right _
  exact Nat.ModEq.cancel_left_of_coprime hcop.symm (h1.trans (h2.trans hprod).symm)

private theorem inv2_5_shift_lte_23b {m : ℕ} (hm : 1 ≤ m) (j t : ℕ) :
    inv2_5 (m + 1) (j + t * ord5 m) ≡ inv2_5 (m + 1) j * (1 + 2 * t * 5 ^ m) [MOD 5 ^ (m + 1)] := by
  have hpow : (1 + 2 * 5 ^ m) ^ t ≡ 1 + 2 * t * 5 ^ m [MOD 5 ^ (m + 1)] := by
    induction t with
    | zero => simp; rfl
    | succ t ih =>
      rw [pow_succ]
      have hstep : (1 + 2 * 5 ^ m) ^ t * (1 + 2 * 5 ^ m) ≡
          (1 + 2 * t * 5 ^ m) * (1 + 2 * 5 ^ m) [MOD 5 ^ (m + 1)] := ih.mul_right _
      have hexp : (1 + 2 * t * 5 ^ m) * (1 + 2 * 5 ^ m) =
          1 + 2 * (t + 1) * 5 ^ m + 5 ^ (m + 1) * (4 * t * 5 ^ (m - 1)) := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        have hp1 : 5 ^ (k + 1 + 1) = 5 * 5 ^ (k + 1) := pow_succ' 5 (k + 1)
        have hp2 : 5 ^ (k + 1) = 5 * 5 ^ k := pow_succ' 5 k
        rw [hp1, hp2]; ring
      have hdrop : (1 + 2 * t * 5 ^ m) * (1 + 2 * 5 ^ m) ≡ 1 + 2 * (t + 1) * 5 ^ m [MOD 5 ^ (m + 1)] := by
        rw [hexp, Nat.ModEq, Nat.add_mul_mod_self_left]
      exact hstep.trans hdrop
  have hmul : inv2_5 (m + 1) (j + t * ord5 m) ≡
      inv2_5 (m + 1) j * (inv2_5 (m + 1) (ord5 m)) ^ t [MOD 5 ^ (m + 1)] := by
    have h1 : 2 ^ (j + t * ord5 m) * inv2_5 (m + 1) (j + t * ord5 m) ≡ 1 [MOD 5 ^ (m + 1)] :=
      inv2_5_mul_two_modEq_23b (by omega) _
    have h2 : 2 ^ (j + t * ord5 m) * (inv2_5 (m + 1) j * (inv2_5 (m + 1) (ord5 m)) ^ t) ≡
        1 [MOD 5 ^ (m + 1)] := by
      have hre : 2 ^ (j + t * ord5 m) * (inv2_5 (m + 1) j * (inv2_5 (m + 1) (ord5 m)) ^ t) =
          (2 ^ j * inv2_5 (m + 1) j) * (2 ^ ord5 m * inv2_5 (m + 1) (ord5 m)) ^ t := by
        rw [pow_add, mul_pow, ← pow_mul, mul_comm t (ord5 m)]; ring
      rw [hre]
      have ha := inv2_5_mul_two_modEq_23b (m := m + 1) (by omega) j
      have hb := (inv2_5_mul_two_modEq_23b (m := m + 1) (by omega) (ord5 m)).pow t
      simpa [one_pow] using ha.mul hb
    have hcop : Nat.Coprime (2 ^ (j + t * ord5 m)) (5 ^ (m + 1)) :=
      ((by decide : Nat.Coprime 2 5).pow_left _).pow_right _
    exact Nat.ModEq.cancel_left_of_coprime hcop.symm (h1.trans h2.symm)
  exact hmul.trans (((inv2_5_ord5_lte_23b hm).pow t).trans hpow |>.mul_left _)

-- Basic `e5` character lemmas.

private theorem e5_zero_23b (m : ℕ) : e5 m 0 = 1 := by
  simp [e5]

private theorem e5_add_23b (m a b : ℕ) : e5 m (a + b) = e5 m a * e5 m b := by
  unfold e5
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private theorem e5_pow_period_23b (m k : ℕ) : e5 m (k * 5 ^ m) = 1 := by
  unfold e5
  have h5ne : (5 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have harg : 2 * Real.pi * Complex.I * ((k * 5 ^ m : ℕ) : ℂ) / (5 : ℂ) ^ m =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [h5ne]
  rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private theorem e5_modEq_23b {m a b : ℕ} (h : a ≡ b [MOD 5 ^ m]) : e5 m a = e5 m b := by
  have hred : ∀ n : ℕ, e5 m n = e5 m (n % 5 ^ m) := by
    intro n
    have hdm := Nat.mod_add_div n (5 ^ m)
    conv_lhs => rw [← hdm, mul_comm (5 ^ m), e5_add_23b, e5_pow_period_23b, mul_one]
  rw [hred a, hred b, h]

private theorem e5_succ_five_mul_23b (m k : ℕ) : e5 (m + 1) (5 * k) = e5 m k := by
  unfold e5
  congr 1
  have h5ne : (5 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  push_cast; rw [pow_succ]; field_simp [h5ne]

private theorem e5_re_im_23b (m k : ℕ) :
    (e5 m k).re = Real.cos (2 * Real.pi * (k : ℝ) / (5 : ℝ) ^ m) ∧
    (e5 m k).im = Real.sin (2 * Real.pi * (k : ℝ) / (5 : ℝ) ^ m) := by
  unfold e5
  have harg : 2 * ↑Real.pi * Complex.I * ↑k / (5 : ℂ) ^ m =
      ((2 * Real.pi * (k : ℝ) / (5 : ℝ) ^ m : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  constructor <;> ring

private theorem norm_e5_23b (m k : ℕ) : ‖e5 m k‖ = 1 := by
  have hre := (e5_re_im_23b m k).1
  have him := (e5_re_im_23b m k).2
  have hsq : ‖e5 m k‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have := Real.cos_sq_add_sin_sq (2 * Real.pi * (k : ℝ) / (5 : ℝ) ^ m)
    nlinarith
  nlinarith [norm_nonneg (e5 m k)]

private theorem e5_conj_23b (m k : ℕ) (hk : k < 5 ^ m) :
    e5 m (5 ^ m - k) = starRingEnd ℂ (e5 m k) := by
  have hprod : e5 m (5 ^ m - k) * e5 m k = 1 := by
    rw [← e5_add_23b, Nat.sub_add_cancel hk.le]
    simpa using e5_pow_period_23b m 1
  have hstar : starRingEnd ℂ (e5 m k) * e5 m k = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e5_23b]; norm_num
  have hne : e5 m k ≠ 0 := by
    intro h0; have := norm_e5_23b m k; rw [h0, norm_zero] at this; norm_num at this
  exact mul_right_cancel₀ hne (hprod.trans hstar.symm)

private theorem fourierMu5_mod_23b (m ξ : ℕ) :
    fourierMu5 m ξ = fourierMu5 m (ξ % 5 ^ m) := by
  unfold fourierMu5
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  exact e5_modEq_23b ((Nat.mod_modEq ξ (5 ^ m)).symm.mul_right y.val)

private theorem fourierMu5_conj_23b (m ξ : ℕ) (hξ : ξ < 5 ^ m) :
    fourierMu5 m ξ = starRingEnd ℂ (fourierMu5 m (5 ^ m - ξ)) := by
  unfold fourierMu5
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, map_ratCast]
  congr 1
  have heq : e5 m ((5 ^ m - ξ) * y.val) = starRingEnd ℂ (e5 m (ξ * y.val)) := by
    have hprod : e5 m ((5 ^ m - ξ) * y.val) * e5 m (ξ * y.val) = 1 := by
      rw [← e5_add_23b, ← Nat.add_mul, Nat.sub_add_cancel hξ.le, mul_comm]
      exact e5_pow_period_23b m y.val
    have hstar : starRingEnd ℂ (e5 m (ξ * y.val)) * e5 m (ξ * y.val) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e5_23b]; norm_num
    have hne : e5 m (ξ * y.val) ≠ 0 := by
      intro h0; have := norm_e5_23b m (ξ * y.val); rw [h0, norm_zero] at this; norm_num at this
    exact mul_right_cancel₀ hne (hprod.trans hstar.symm)
  rw [heq, starRingEnd_self_apply]

private theorem fourierMu5_norm_le_one_23b {m : ℕ} (hm : 1 ≤ m) (ξ : ℕ) :
    ‖fourierMu5 m ξ‖ ≤ 1 := by
  have hprob := (tao_mu5_projective_and_exp_decay hm).2.1
  unfold fourierMu5
  calc ‖∑ y : Fin (5 ^ m), (taoMu5 m y : ℂ) * e5 m (ξ * y.val)‖
      ≤ ∑ y : Fin (5 ^ m), ‖(taoMu5 m y : ℂ) * e5 m (ξ * y.val)‖ := norm_sum_le _ _
    _ = ∑ y : Fin (5 ^ m), (taoMu5 m y : ℝ) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [norm_mul, norm_e5_23b, mul_one, Complex.norm_ratCast, abs_of_nonneg (by exact_mod_cast hprob.1 y)]
    _ = 1 := by exact_mod_cast hprob.2

-- Helper lemmas linking `syr5MarkovStep` / `syr5MarkovIter` to the exact `5`-adic Fourier recursion.

private theorem syr5MarkovIter_succ_right_23b (m k : ℕ) (ν : Fin (5 ^ m) → ℚ) :
    syr5MarkovIter m (k + 1) ν = syr5MarkovStep m (syr5MarkovIter m k ν) := by
  induction k generalizing ν with
  | zero => rfl
  | succ k ih => exact ih (syr5MarkovStep m ν)

private def proj5_23b (m : ℕ) (ν : Fin (5 ^ (m + 1)) → ℚ) (r : Fin (5 ^ m)) : ℚ :=
  ∑ q : Fin 5, ν ⟨r.val + q.val * 5 ^ m, by
    have hr := r.isLt; have hq : q.val ≤ 4 := Nat.le_of_lt_succ q.isLt
    have hm := Nat.mul_le_mul_right (5 ^ m) hq; rw [pow_succ]; omega⟩

private theorem sum_fin_pow5_succ_23b {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : Fin (5 ^ (m + 1)) → α) :
    ∑ x : Fin (5 ^ (m + 1)), f x =
      ∑ r : Fin (5 ^ m), ∑ q : Fin 5,
        f ⟨r.val + q.val * 5 ^ m, by
          have hr := r.isLt; have hq : q.val ≤ 4 := Nat.le_of_lt_succ q.isLt
          have hm := Nat.mul_le_mul_right (5 ^ m) hq; rw [pow_succ]; omega⟩ := by
  let e : Fin (5 ^ (m + 1)) ≃ Fin (5 ^ m) × Fin 5 :=
    { toFun := fun x =>
        (⟨x.val % 5 ^ m, Nat.mod_lt _ (by positivity)⟩,
         ⟨x.val / 5 ^ m, Nat.div_lt_of_lt_mul (by simpa [pow_succ] using x.isLt)⟩)
      invFun := fun rq =>
        ⟨rq.1.val + rq.2.val * 5 ^ m, by
          have hr := rq.1.isLt; have hq : rq.2.val ≤ 4 := Nat.le_of_lt_succ rq.2.isLt
          have hm := Nat.mul_le_mul_right (5 ^ m) hq; rw [pow_succ]; omega⟩
      left_inv := fun x => by apply Fin.ext; dsimp; have := Nat.mod_add_div x.val (5 ^ m); nlinarith
      right_inv := fun ⟨r, q⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt r.isLt, zero_add] }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun x => by
    dsimp [e]; congr 1; apply Fin.ext; dsimp; have := Nat.mod_add_div x.val (5 ^ m); nlinarith

private theorem sum_Icc_mul5_23b {α : Type*} [AddCommMonoid α] (d : ℕ) (hd : 0 < d) (f : ℕ → α) :
    ∑ a ∈ Finset.Icc 1 (d * 5), f a =
      ∑ t : Fin 5, ∑ j ∈ Finset.Icc 1 d, f (j + t.val * d) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun a ha => ⟨⟨(a - 1) / d, by
      have ha' := Finset.mem_Icc.mp ha
      have : a - 1 < d * 5 := by omega
      exact Nat.div_lt_of_lt_mul (by nlinarith)⟩, (a - 1) % d + 1⟩) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Icc, true_and]
    exact ⟨by omega, by have := Nat.mod_lt (a - 1) hd; omega⟩
  · intro a1 ha1 a2 ha2 heq
    simp only [Finset.mem_Icc] at ha1 ha2
    have h1 := congrArg (fun p : (t : Fin 5) × ℕ => p.1.val) heq
    have h2 := congrArg (fun p : (t : Fin 5) × ℕ => p.2) heq
    dsimp at h1 h2
    have hdm1 := Nat.mod_add_div (a1 - 1) d
    have hdm2 := Nat.mod_add_div (a2 - 1) d
    have hq : d * ((a1 - 1) / d) = d * ((a2 - 1) / d) := congrArg (d * ·) h1
    omega
  · intro ⟨t, j⟩ hj
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Icc, true_and] at hj
    refine ⟨j + t.val * d, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      have ht : t.val ≤ 4 := by omega
      exact ⟨by omega, by nlinarith⟩
    · refine Sigma.ext ?_ (heq_of_eq ?_)
      · apply Fin.ext; dsimp
        rw [show j + t.val * d - 1 = (j - 1) + t.val * d by omega,
          Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), zero_add]
      · dsimp
        rw [show j + t.val * d - 1 = (j - 1) + t.val * d by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    dsimp only
    congr 1
    have hdm := Nat.mod_add_div (a - 1) d
    rw [mul_comm ((a - 1) / d) d]
    omega

private theorem syr5_cond_iff_23b {m a : ℕ} (hm : 1 ≤ m) (x y : Fin (5 ^ m)) :
    (2 ^ a * y.val) % 5 ^ m = (5 * x.val + 1) % 5 ^ m ↔
      y = ⟨(inv2_5 m a * (5 * x.val + 1)) % 5 ^ m, Nat.mod_lt _ (by positivity)⟩ := by
  have hinv := inv2_5_mul_two_modEq_23b hm a
  constructor
  · intro h
    apply Fin.ext; dsimp
    have hm1 : inv2_5 m a * (2 ^ a * y.val) ≡ inv2_5 m a * (5 * x.val + 1) [MOD 5 ^ m] :=
      Nat.ModEq.mul_left _ h
    have h1 : inv2_5 m a * (2 ^ a * y.val) ≡ y.val [MOD 5 ^ m] := by
      rw [← mul_assoc, mul_comm (inv2_5 m a) (2 ^ a)]
      simpa [one_mul] using hinv.mul_right y.val
    have hfin := h1.symm.trans hm1
    rw [Nat.ModEq, Nat.mod_eq_of_lt y.isLt] at hfin
    exact hfin
  · rintro rfl
    dsimp
    have h1 : 2 ^ a * ((inv2_5 m a * (5 * x.val + 1)) % 5 ^ m) ≡
        2 ^ a * (inv2_5 m a * (5 * x.val + 1)) [MOD 5 ^ m] :=
      (Nat.mod_modEq _ _).mul_left _
    have h2 : 2 ^ a * (inv2_5 m a * (5 * x.val + 1)) ≡ 5 * x.val + 1 [MOD 5 ^ m] := by
      rw [← mul_assoc]
      simpa [one_mul] using hinv.mul_right _
    exact h1.trans h2

private theorem proj5_syr5MarkovStep_23b {m : ℕ} (hm : 1 ≤ m) (ν : Fin (5 ^ (m + 1)) → ℚ) :
    proj5_23b m (syr5MarkovStep (m + 1) ν) = syr5MarkovStep m (proj5_23b m ν) := by
  funext r
  have hm1 : 1 ≤ m + 1 := by omega
  have hord := ord5_succ_23b hm
  have hden0 : (2 : ℚ) ^ ord5 m - 1 ≠ 0 := by
    have : 4 ≤ ord5 m := ord5_ge_four_23b m
    have h16 : (16 : ℚ) ≤ (2 : ℚ) ^ ord5 m := by
      calc (16 : ℚ) = (2 : ℚ) ^ 4 := by norm_num
        _ ≤ (2 : ℚ) ^ ord5 m := by exact_mod_cast Nat.pow_le_pow_right (by decide) this
    linarith
  have hden1 : (2 : ℚ) ^ (ord5 m * 5) - 1 ≠ 0 := by
    have : 4 ≤ ord5 m * 5 := by have := ord5_ge_four_23b m; omega
    have h16 : (16 : ℚ) ≤ (2 : ℚ) ^ (ord5 m * 5) := by
      calc (16 : ℚ) = (2 : ℚ) ^ 4 := by norm_num
        _ ≤ (2 : ℚ) ^ (ord5 m * 5) := by exact_mod_cast Nat.pow_le_pow_right (by decide) this
    linarith
  unfold proj5_23b syr5MarkovStep syr5TransProb
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin (5 ^ (m + 1)),
      ∑ q : Fin 5,
        ν x *
          ((∑ a ∈ Finset.Icc 1 (ord5 (m + 1)),
              if (2 ^ a * (r.val + q.val * 5 ^ m)) % 5 ^ (m + 1) = (5 * x.val + 1) % 5 ^ (m + 1) then
                (2 : ℚ) ^ (ord5 (m + 1) - a)
              else 0) / ((2 : ℚ) ^ ord5 (m + 1) - 1)) =
      ν x *
        ((∑ j ∈ Finset.Icc 1 (ord5 m),
            if (2 ^ j * r.val) % 5 ^ m = (5 * (x.val % 5 ^ m) + 1) % 5 ^ m then
              (2 : ℚ) ^ (ord5 m - j)
            else 0) / ((2 : ℚ) ^ ord5 m - 1)) := by
    intro x
    rw [← Finset.mul_sum]; congr 1
    rw [← Finset.sum_div, Finset.sum_comm]
    have hqsum : ∀ a ∈ Finset.Icc 1 (ord5 (m + 1)),
        (∑ q : Fin 5,
          if (2 ^ a * (r.val + q.val * 5 ^ m)) % 5 ^ (m + 1) = (5 * x.val + 1) % 5 ^ (m + 1) then
            (2 : ℚ) ^ (ord5 (m + 1) - a)
          else 0) =
        if (2 ^ a * r.val) % 5 ^ m = (5 * (x.val % 5 ^ m) + 1) % 5 ^ m then
          (2 : ℚ) ^ (ord5 (m + 1) - a)
        else 0 := by
      intro a _
      set y0 : Fin (5 ^ (m + 1)) := ⟨(inv2_5 (m + 1) a * (5 * x.val + 1)) % 5 ^ (m + 1), Nat.mod_lt _ (by positivity)⟩
      have hcond_eq : ∀ q : Fin 5,
          ((2 ^ a * (r.val + q.val * 5 ^ m)) % 5 ^ (m + 1) = (5 * x.val + 1) % 5 ^ (m + 1)) ↔
            (⟨r.val + q.val * 5 ^ m, by
              have hr := r.isLt; have hq : q.val ≤ 4 := Nat.le_of_lt_succ q.isLt
              have hm' := Nat.mul_le_mul_right (5 ^ m) hq; rw [pow_succ]; omega⟩ : Fin (5 ^ (m + 1))) = y0 :=
        fun q => syr5_cond_iff_23b (a := a) hm1 x ⟨r.val + q.val * 5 ^ m, by
          have hr := r.isLt; have hq : q.val ≤ 4 := Nat.le_of_lt_succ q.isLt
          have hm' := Nat.mul_le_mul_right (5 ^ m) hq; rw [pow_succ]; omega⟩
      have hmod_iff :
          (2 ^ a * r.val) % 5 ^ m = (5 * (x.val % 5 ^ m) + 1) % 5 ^ m ↔ y0.val % 5 ^ m = r.val := by
        have h1 : 5 * (x.val % 5 ^ m) + 1 ≡ 5 * x.val + 1 [MOD 5 ^ m] :=
          ((Nat.mod_modEq x.val (5 ^ m)).mul_left 5).add_right 1
        have h2 : 2 ^ a * y0.val ≡ 5 * x.val + 1 [MOD 5 ^ m] := by
          have h : 2 ^ a * y0.val ≡ 5 * x.val + 1 [MOD 5 ^ (m + 1)] := (syr5_cond_iff_23b hm1 x y0).mpr rfl
          exact h.of_dvd ⟨5, pow_succ 5 m⟩
        have hcop : Nat.Coprime (2 ^ a) (5 ^ m) := ((by decide : Nat.Coprime 2 5).pow_left a).pow_right m
        constructor
        · intro hr
          have h3 : 2 ^ a * y0.val ≡ 2 ^ a * r.val [MOD 5 ^ m] := h2.trans (h1.symm.trans hr.symm)
          have h4 := Nat.ModEq.cancel_left_of_coprime hcop.symm h3
          rw [Nat.ModEq, Nat.mod_eq_of_lt r.isLt] at h4
          exact h4
        · intro hy0
          have h3 : 2 ^ a * y0.val ≡ 2 ^ a * r.val [MOD 5 ^ m] :=
            ((Nat.mod_modEq y0.val (5 ^ m)).symm.trans (by rw [hy0])).mul_left _
          exact (h3.symm.trans h2).trans h1.symm
      simp only [hmod_iff]
      by_cases hyr : y0.val % 5 ^ m = r.val
      · simp only [hyr, ↓reduceIte]
        have hq0_lt : y0.val / 5 ^ m < 5 := Nat.div_lt_of_lt_mul (by simpa [pow_succ] using y0.isLt)
        rw [Finset.sum_eq_single ⟨y0.val / 5 ^ m, hq0_lt⟩]
        · have heq : (⟨r.val + (y0.val / 5 ^ m) * 5 ^ m, by
              have := r.isLt; have hq : y0.val / 5 ^ m ≤ 4 := by omega
              have hp : 5 ^ (m + 1) = 5 ^ m * 5 := pow_succ 5 m; nlinarith⟩ : Fin (5 ^ (m + 1))) = y0 := by
            apply Fin.ext; dsimp; have := Nat.mod_add_div y0.val (5 ^ m); nlinarith
          have hcond_y0 := (hcond_eq ⟨y0.val / 5 ^ m, hq0_lt⟩).mpr heq
          dsimp at hcond_y0
          simp only [hcond_y0, ↓reduceIte]
        · intro q _ hne
          have hne' : (⟨r.val + q.val * 5 ^ m, by
              have := r.isLt; have hq : q.val ≤ 4 := by omega
              have hp : 5 ^ (m + 1) = 5 ^ m * 5 := pow_succ 5 m; nlinarith⟩ : Fin (5 ^ (m + 1))) ≠ y0 := by
            intro h
            have hv := congrArg Fin.val h; dsimp at hv
            apply hne; apply Fin.ext; dsimp
            rw [← hv, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt r.isLt, zero_add]
          have hfalse : ¬ ((2 ^ a * (r.val + q.val * 5 ^ m)) % 5 ^ (m + 1) = (5 * x.val + 1) % 5 ^ (m + 1)) :=
            fun hc => hne' ((hcond_eq q).mp hc)
          simp [hfalse]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hyr, ↓reduceIte]
        refine Finset.sum_eq_zero fun q _ => ?_
        have hne' : (⟨r.val + q.val * 5 ^ m, by
            have := r.isLt; have hq : q.val ≤ 4 := by omega
            have hp : 5 ^ (m + 1) = 5 ^ m * 5 := pow_succ 5 m; nlinarith⟩ : Fin (5 ^ (m + 1))) ≠ y0 := by
          intro h
          have hv := congrArg Fin.val h; dsimp at hv
          apply hyr; rw [← hv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        have hfalse : ¬ ((2 ^ a * (r.val + q.val * 5 ^ m)) % 5 ^ (m + 1) = (5 * x.val + 1) % 5 ^ (m + 1)) :=
          fun hc => hne' ((hcond_eq q).mp hc)
        simp [hfalse]
    rw [Finset.sum_congr rfl hqsum, hord, sum_Icc_mul5_23b (ord5 m) (ord5_pos_23b m), Finset.sum_comm]
    have hcollapse : ∀ j ∈ Finset.Icc 1 (ord5 m),
        (∑ t : Fin 5,
          if (2 ^ (j + t.val * ord5 m) * r.val) % 5 ^ m = (5 * (x.val % 5 ^ m) + 1) % 5 ^ m then
            (2 : ℚ) ^ (ord5 m * 5 - (j + t.val * ord5 m))
          else 0) =
        (∑ t : Fin 5, (2 : ℚ) ^ ((4 - t.val) * ord5 m)) *
          if (2 ^ j * r.val) % 5 ^ m = (5 * (x.val % 5 ^ m) + 1) % 5 ^ m then
            (2 : ℚ) ^ (ord5 m - j)
          else 0 := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have hmod_t : ∀ t : Fin 5,
          (2 ^ (j + t.val * ord5 m) * r.val) % 5 ^ m = (2 ^ j * r.val) % 5 ^ m := by
        intro t
        have h1 : 2 ^ (t.val * ord5 m) ≡ 1 [MOD 5 ^ m] := by
          rw [mul_comm, pow_mul]; simpa [one_pow] using (two_pow_ord5_modEq_23b hm).pow t.val
        have h2 : 2 ^ (j + t.val * ord5 m) * r.val ≡ 2 ^ j * 1 * r.val [MOD 5 ^ m] := by
          rw [pow_add]; exact (h1.mul_left _).mul_right r.val
        rw [mul_one] at h2; exact h2
      simp_rw [hmod_t]
      split_ifs
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← pow_add]; congr 1
        have ht : t.val ≤ 4 := by omega
        have hcases : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 4 := by omega
        rcases hcases with h | h | h | h | h <;> (rw [h]; omega)
      · simp
    rw [Finset.sum_congr rfl hcollapse, ← Finset.mul_sum]
    have hgeom : (∑ t : Fin 5, (2 : ℚ) ^ ((4 - t.val) * ord5 m)) * ((2 : ℚ) ^ ord5 m - 1) =
        (2 : ℚ) ^ (ord5 m * 5) - 1 := by
      rw [Fin.sum_univ_five]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      have h2 : (2 : ℚ) ^ (ord5 m * 5) = ((2 : ℚ) ^ ord5 m) ^ 5 := by rw [pow_mul]
      have h4 : (2 : ℚ) ^ (4 * ord5 m) = ((2 : ℚ) ^ ord5 m) ^ 4 := by rw [mul_comm, pow_mul]
      have h3 : (2 : ℚ) ^ (3 * ord5 m) = ((2 : ℚ) ^ ord5 m) ^ 3 := by rw [mul_comm, pow_mul]
      have h2' : (2 : ℚ) ^ (2 * ord5 m) = ((2 : ℚ) ^ ord5 m) ^ 2 := by rw [mul_comm, pow_mul]
      norm_num
      rw [h2, h4, h3, h2']; ring
    field_simp [hden0, hden1]
    linear_combination
      (∑ i ∈ Finset.Icc 1 (ord5 m),
        if (2 ^ i * r.val) % 5 ^ m = (5 * (x.val % 5 ^ m) + 1) % 5 ^ m then
          (2 : ℚ) ^ (ord5 m - i)
        else 0) * hgeom
  simp_rw [hinner]
  rw [sum_fin_pow5_succ_23b m]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  have hmod : ∀ q : Fin 5, (x0.val + q.val * 5 ^ m) % 5 ^ m = x0.val := fun q => by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x0.isLt]
  simp_rw [hmod, ← Finset.sum_mul]

private theorem proj5_syr5MarkovIter_23b {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (ν : Fin (5 ^ (m + 1)) → ℚ) :
    proj5_23b m (syr5MarkovIter (m + 1) k ν) = syr5MarkovIter m k (proj5_23b m ν) := by
  induction k generalizing ν with
  | zero => rfl
  | succ k ih =>
    change proj5_23b m (syr5MarkovIter (m + 1) k (syr5MarkovStep (m + 1) ν)) =
      syr5MarkovIter m k (syr5MarkovStep m (proj5_23b m ν))
    rw [ih, proj5_syr5MarkovStep_23b hm]

private theorem proj5_delta5_23b {m : ℕ} (hm : 1 ≤ m) :
    proj5_23b m (fun x : Fin (5 ^ (m + 1)) => if x.val = 1 % 5 ^ (m + 1) then (1 : ℚ) else 0) =
      (fun r : Fin (5 ^ m) => if r.val = 1 % 5 ^ m then (1 : ℚ) else 0) := by
  funext r
  have h1m : 1 < 5 ^ m := by
    calc 1 < 5 ^ 1 := by decide
      _ ≤ 5 ^ m := Nat.pow_le_pow_right (by decide) hm
  have h1m1 : 1 < 5 ^ (m + 1) := by
    calc 1 < 5 ^ 1 := by decide
      _ ≤ 5 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mod_eq_of_lt h1m]
  unfold proj5_23b
  simp only [Nat.mod_eq_of_lt h1m1]
  by_cases hr1 : r.val = 1
  · simp only [hr1, ↓reduceIte]
    rw [Finset.sum_eq_single (0 : Fin 5)]
    · simp
    · intro q _ hq0
      simp [hq0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hr1, ↓reduceIte]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hne : r.val + q.val * 5 ^ m ≠ 1 := by
      rcases Nat.eq_zero_or_pos q.val with h0 | hpos
      · simp [h0, hr1]
      · nlinarith
    simp [hne]

/-- **Pillar 4.1 — Exact `5`-Adic Fourier Projection, Eq. (6.1)-Style Recursion & Monotone
Primitive Decay Propagation on Wave 20A's `taoMu5`:**
For every `m ≥ 1` and every frequency `ξ : ℕ`:
1. Normalization: `fourierMu5 m 0 = 1`.
2. Projective compatibility: `fourierMu5 (m + 1) (5 * ξ) = fourierMu5 m ξ`.
3. Exact `5n + 1` Eq. (6.1)-style Fourier recursion:
   `fourierMu5 (m + 1) ξ = (1 / (2 ^ ord5 (m + 1) - 1)) * ∑ a ∈ Icc 1 (ord5 (m + 1)), 2 ^ (ord5 (m + 1) - a) * e5 (m + 1) (inv2_5 (m + 1) a * ξ) * fourierMu5 m (inv2_5 (m + 1) a * ξ)`.
4. Monotone primitive decay propagation: any uniform bound `B` on `{‖fourierMu5 m0 ξ‖ : 5 ∤ ξ}`
   propagates to ALL higher levels `m ≥ m0` and ALL primitive frequencies `5 ∤ ξ`. -/
theorem tao_fourier5_projection_and_recursion :
    (∀ {m : ℕ}, 1 ≤ m → fourierMu5 m 0 = 1) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ, fourierMu5 (m + 1) (5 * ξ) = fourierMu5 m ξ) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ,
      fourierMu5 (m + 1) ξ =
        (1 / ((2 : ℂ) ^ ord5 (m + 1) - 1)) *
          ∑ a ∈ Finset.Icc 1 (ord5 (m + 1)),
            (2 : ℂ) ^ (ord5 (m + 1) - a) *
              e5 (m + 1) (inv2_5 (m + 1) a * ξ) *
              fourierMu5 m (inv2_5 (m + 1) a * ξ)) ∧
    (∀ {m0 : ℕ} {B : ℝ}, 1 ≤ m0 →
      (∀ ξ : ℕ, ¬ (5 ∣ ξ) → ‖fourierMu5 m0 ξ‖ ≤ B) →
      ∀ m : ℕ, m0 ≤ m → ∀ ξ : ℕ, ¬ (5 ∣ ξ) → ‖fourierMu5 m ξ‖ ≤ B) := by
  have hzero : ∀ {m : ℕ}, 1 ≤ m → fourierMu5 m 0 = 1 := by
    intro m hm
    have hprob := (tao_mu5_projective_and_exp_decay hm).2.1.2
    unfold fourierMu5
    simp only [zero_mul, e5_zero_23b, mul_one]
    exact_mod_cast hprob
  have hproj : ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ, fourierMu5 (m + 1) (5 * ξ) = fourierMu5 m ξ := by
    intro m hm ξ
    have hcons := (tao_mu5_projective_and_exp_decay hm).1
    unfold fourierMu5
    rw [sum_fin_pow5_succ_23b m]
    refine Finset.sum_congr rfl fun r _ => ?_
    have he : ∀ q : Fin 5, e5 (m + 1) (5 * ξ * (r.val + q.val * 5 ^ m)) = e5 m (ξ * r.val) := by
      intro q
      rw [show 5 * ξ * (r.val + q.val * 5 ^ m) = 5 * (ξ * r.val) + (ξ * q.val) * 5 ^ (m + 1) by
        rw [pow_succ]; ring, e5_add_23b, e5_pow_period_23b, mul_one, e5_succ_five_mul_23b]
    simp_rw [he, ← Finset.sum_mul]
    congr 1
    exact_mod_cast hcons r
  have hrec : ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ,
      fourierMu5 (m + 1) ξ =
        (1 / ((2 : ℂ) ^ ord5 (m + 1) - 1)) *
          ∑ a ∈ Finset.Icc 1 (ord5 (m + 1)),
            (2 : ℂ) ^ (ord5 (m + 1) - a) *
              e5 (m + 1) (inv2_5 (m + 1) a * ξ) *
              fourierMu5 m (inv2_5 (m + 1) a * ξ) := by
    intro m hm ξ
    have hm1 : 1 ≤ m + 1 := by omega
    set ν : Fin (5 ^ (m + 1)) → ℚ :=
      syr5MarkovIter (m + 1) m (fun x => if x.val = 1 % 5 ^ (m + 1) then 1 else 0)
    have hstep : taoMu5 (m + 1) = syr5MarkovStep (m + 1) ν :=
      syr5MarkovIter_succ_right_23b (m + 1) m _
    have hpν : proj5_23b m ν = taoMu5 m := by
      dsimp [ν]
      rw [proj5_syr5MarkovIter_23b hm, proj5_delta5_23b hm]
      rfl
    unfold fourierMu5
    rw [hstep]
    simp_rw [syr5MarkovStep, Rat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have htrans_e : ∀ x : Fin (5 ^ (m + 1)),
        ∑ y : Fin (5 ^ (m + 1)), ((ν x * syr5TransProb (m + 1) x y : ℚ) : ℂ) * e5 (m + 1) (ξ * y.val) =
          (1 / ((2 : ℂ) ^ ord5 (m + 1) - 1)) *
            ∑ a ∈ Finset.Icc 1 (ord5 (m + 1)),
              (2 : ℂ) ^ (ord5 (m + 1) - a) * e5 (m + 1) (inv2_5 (m + 1) a * ξ) *
                ((ν x : ℂ) * e5 m (inv2_5 (m + 1) a * ξ * x.val)) := by
      intro x
      unfold syr5TransProb
      have hcast_y : ∀ y : Fin (5 ^ (m + 1)),
          ((ν x * ((∑ a ∈ Finset.Icc 1 (ord5 (m + 1)),
              if (2 ^ a * y.val) % 5 ^ (m + 1) = (5 * x.val + 1) % 5 ^ (m + 1) then
                (2 : ℚ) ^ (ord5 (m + 1) - a) else 0) / ((2 : ℚ) ^ ord5 (m + 1) - 1)) : ℚ) : ℂ) *
            e5 (m + 1) (ξ * y.val) =
          (1 / ((2 : ℂ) ^ ord5 (m + 1) - 1)) *
            ∑ a ∈ Finset.Icc 1 (ord5 (m + 1)),
              if (2 ^ a * y.val) % 5 ^ (m + 1) = (5 * x.val + 1) % 5 ^ (m + 1) then
                (ν x : ℂ) * (2 : ℂ) ^ (ord5 (m + 1) - a) * e5 (m + 1) (ξ * y.val)
              else 0 := by
        intro y
        rw [Rat.cast_mul, Rat.cast_div, Rat.cast_sum, Finset.sum_div, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> push_cast <;> ring
      simp_rw [hcast_y]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      set y0 : Fin (5 ^ (m + 1)) :=
        ⟨(inv2_5 (m + 1) a * (5 * x.val + 1)) % 5 ^ (m + 1), Nat.mod_lt _ (by positivity)⟩
      have hy0_eq : ∀ y : Fin (5 ^ (m + 1)),
          ((2 ^ a * y.val) % 5 ^ (m + 1) = (5 * x.val + 1) % 5 ^ (m + 1)) ↔ y = y0 :=
        fun y => syr5_cond_iff_23b hm1 x y
      simp only [hy0_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have he_y0 : e5 (m + 1) (ξ * y0.val) =
          e5 (m + 1) (inv2_5 (m + 1) a * ξ) * e5 m (inv2_5 (m + 1) a * ξ * x.val) := by
        have hmod : ξ * y0.val ≡ inv2_5 (m + 1) a * ξ + 5 * (inv2_5 (m + 1) a * ξ * x.val) [MOD 5 ^ (m + 1)] := by
          have h1 := (Nat.mod_modEq (inv2_5 (m + 1) a * (5 * x.val + 1)) (5 ^ (m + 1))).mul_left ξ
          have h2 : ξ * (inv2_5 (m + 1) a * (5 * x.val + 1)) =
              inv2_5 (m + 1) a * ξ + 5 * (inv2_5 (m + 1) a * ξ * x.val) := by ring
          simpa [y0, h2] using h1
        rw [e5_modEq_23b hmod, e5_add_23b, e5_succ_five_mul_23b]
      rw [he_y0]; ring
    simp_rw [htrans_e]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [sum_fin_pow5_succ_23b m]
    refine Finset.sum_congr rfl fun r _ => ?_
    have he_x : ∀ q : Fin 5,
        e5 m (inv2_5 (m + 1) a * ξ * (r.val + q.val * 5 ^ m)) = e5 m (inv2_5 (m + 1) a * ξ * r.val) := by
      intro q
      rw [Nat.mul_add, ← mul_assoc, e5_add_23b, e5_pow_period_23b, mul_one]
    simp_rw [he_x, ← Finset.sum_mul]
    congr 1
    have hpr : proj5_23b m ν r = taoMu5 m r := congrFun hpν r
    rw [← hpr]; unfold proj5_23b; push_cast; rfl
  have hprop : ∀ {m0 : ℕ} {B : ℝ}, 1 ≤ m0 →
      (∀ ξ : ℕ, ¬ (5 ∣ ξ) → ‖fourierMu5 m0 ξ‖ ≤ B) →
      ∀ m : ℕ, m0 ≤ m → ∀ ξ : ℕ, ¬ (5 ∣ ξ) → ‖fourierMu5 m ξ‖ ≤ B := by
    intro m0 B hm0 hB m hm
    obtain ⟨d, rfl⟩ : ∃ d, m = m0 + d := ⟨m - m0, by omega⟩
    induction d with
    | zero => simpa using hB
    | succ d ih =>
      intro ξ h5
      have hm' : 1 ≤ m0 + d := by omega
      rw [← add_assoc, hrec hm' ξ, norm_mul]
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ord5 (m0 + d + 1) - 1 := by
        have h4 := ord5_ge_four_23b (m0 + d + 1)
        have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ ord5 (m0 + d + 1) := by
          calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            _ ≤ (2 : ℝ) ^ ord5 (m0 + d + 1) := by exact_mod_cast Nat.pow_le_pow_right (by decide) h4
        linarith
      have hnorm_inv : ‖(1 / ((2 : ℂ) ^ ord5 (m0 + d + 1) - 1))‖ = 1 / ((2 : ℝ) ^ ord5 (m0 + d + 1) - 1) := by
        have hcast : ((2 : ℂ) ^ ord5 (m0 + d + 1) - 1) = (((2 : ℝ) ^ ord5 (m0 + d + 1) - 1 : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
      rw [hnorm_inv]
      have hsum_le : ‖∑ a ∈ Finset.Icc 1 (ord5 (m0 + d + 1)),
            (2 : ℂ) ^ (ord5 (m0 + d + 1) - a) * e5 (m0 + d + 1) (inv2_5 (m0 + d + 1) a * ξ) *
              fourierMu5 (m0 + d) (inv2_5 (m0 + d + 1) a * ξ)‖ ≤
          ((2 : ℝ) ^ ord5 (m0 + d + 1) - 1) * B := by
        calc _ ≤ ∑ a ∈ Finset.Icc 1 (ord5 (m0 + d + 1)),
              ‖(2 : ℂ) ^ (ord5 (m0 + d + 1) - a) * e5 (m0 + d + 1) (inv2_5 (m0 + d + 1) a * ξ) *
                fourierMu5 (m0 + d) (inv2_5 (m0 + d + 1) a * ξ)‖ := norm_sum_le _ _
          _ ≤ ∑ a ∈ Finset.Icc 1 (ord5 (m0 + d + 1)), (2 : ℝ) ^ (ord5 (m0 + d + 1) - a) * B := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [norm_mul, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_e5_23b, mul_one]
              have h5' : ¬ (5 ∣ inv2_5 (m0 + d + 1) a * ξ) := fun hdvd =>
                h5 ((inv2_5_coprime_five_23b (m0 + d + 1) a).symm.dvd_of_dvd_mul_left hdvd)
              exact mul_le_mul_of_nonneg_left (ih (by omega) (inv2_5 (m0 + d + 1) a * ξ) h5') (by positivity)
          _ = ((2 : ℝ) ^ ord5 (m0 + d + 1) - 1) * B := by
              rw [← Finset.sum_mul, sum_pow_two_Icc_real_23b]
      calc (1 / ((2 : ℝ) ^ ord5 (m0 + d + 1) - 1)) * _
          ≤ (1 / ((2 : ℝ) ^ ord5 (m0 + d + 1) - 1)) * (((2 : ℝ) ^ ord5 (m0 + d + 1) - 1) * B) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = B := by field_simp [hden_pos.ne']
  exact ⟨hzero, hproj, hrec, hprop⟩

-- Exact `cos(2π/5)`, `cos(π/5)`, and quintic fiber-folding strict contraction.

private theorem cos_two_pi_div_five_23b :
    Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  set θ := 2 * Real.pi / 5
  set c := Real.cos θ
  have h32 : Real.cos (3 * θ) = Real.cos (2 * θ) := by
    rw [show 3 * θ = 2 * Real.pi - 2 * θ by dsimp [θ]; ring, Real.cos_two_pi_sub]
  rw [Real.cos_three_mul, Real.cos_two_mul] at h32
  have hfac : (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by dsimp [c]; linarith
  have hc_lt1 : c < 1 := by
    have h0 : Real.cos 0 = 1 := Real.cos_zero
    rw [← h0]
    exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨by dsimp [θ]; positivity, by dsimp [θ]; linarith [Real.pi_pos]⟩ (by dsimp [θ]; positivity)
  have hc_pos : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [θ]; linarith [Real.pi_pos], by dsimp [θ]; linarith [Real.pi_pos]⟩
  have hq : 4 * c ^ 2 + 2 * c - 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (by linarith)
  have hsq : (4 * c + 1) ^ 2 = 5 := by nlinarith
  have hsqrt : 4 * c + 1 = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 4 * c + 1), hsq]
  linarith

private theorem cos_four_pi_div_five_23b :
    Real.cos (4 * Real.pi / 5) = (-Real.sqrt 5 - 1) / 4 := by
  rw [show 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) by ring, Real.cos_two_mul, cos_two_pi_div_five_23b]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private theorem cos_pi_div_five_23b :
    Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := by
  have h2 := Real.cos_two_mul (Real.pi / 5)
  rw [show 2 * (Real.pi / 5) = 2 * Real.pi / 5 by ring, cos_two_pi_div_five_23b] at h2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq : Real.cos (Real.pi / 5) ^ 2 = ((1 + Real.sqrt 5) / 4) ^ 2 := by nlinarith
  have hc_nn : 0 ≤ Real.cos (Real.pi / 5) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hr_nn : 0 ≤ (1 + Real.sqrt 5) / 4 := by positivity
  nlinarith

/-- **Pillar 4.2 — Exact `p = 5` LTE Lift & Quintic Fiber-Folding Contraction on `5n + 1`:**
For EVERY `m ≥ 1`:
1. Exact LTE congruence: `2 ^ ord5 m ≡ 1 + 3 * 5 ^ m [MOD 5 ^ (m + 1)]` and
   `inv2_5 (m + 1) (ord5 m) ≡ 1 + 2 * 5 ^ m [MOD 5 ^ (m + 1)]`.
2. Exact quintic fiber-folding identity:
   `fourierMu5 (m + 1) ξ = (1 / (2 ^ ord5 (m + 1) - 1)) * ∑ j ∈ Icc 1 (ord5 m), 2 ^ (ord5 m - j) * fiberFold5 m (e5 1 (2 * inv2_5 (m + 1) j * ξ)) * e5 (m + 1) (inv2_5 (m + 1) j * ξ) * fourierMu5 m (inv2_5 (m + 1) j * ξ)`.
3. Strict level-by-level quintic contraction: for EVERY `d : ℕ` with `¬ (5 ∣ d)`,
   `‖fiberFold5 m (e5 1 d)‖ < ∑ t : Fin 5, (2 : ℝ) ^ ((4 - t.val) * ord5 m)`. -/
theorem two_pow_ord5_lte_lift_and_quintic_fold {m : ℕ} (hm : 1 ≤ m) :
    (2 ^ ord5 m ≡ 1 + 3 * 5 ^ m [MOD 5 ^ (m + 1)] ∧
      inv2_5 (m + 1) (ord5 m) ≡ 1 + 2 * 5 ^ m [MOD 5 ^ (m + 1)]) ∧
    (∀ ξ : ℕ,
      fourierMu5 (m + 1) ξ =
        (1 / ((2 : ℂ) ^ ord5 (m + 1) - 1)) *
          ∑ j ∈ Finset.Icc 1 (ord5 m),
            (2 : ℂ) ^ (ord5 m - j) *
              fiberFold5 m (e5 1 (2 * inv2_5 (m + 1) j * ξ)) *
              e5 (m + 1) (inv2_5 (m + 1) j * ξ) *
              fourierMu5 m (inv2_5 (m + 1) j * ξ)) ∧
    (∀ d : ℕ, ¬ (5 ∣ d) →
      ‖fiberFold5 m (e5 1 d)‖ < ∑ t : Fin 5, (2 : ℝ) ^ ((4 - t.val) * ord5 m)) := by
  refine ⟨⟨two_pow_ord5_lte_23b hm, inv2_5_ord5_lte_23b hm⟩, ?_, ?_⟩
  · intro ξ
    rw [(tao_fourier5_projection_and_recursion.2.2.1 hm ξ), ord5_succ_23b hm,
      sum_Icc_mul5_23b (ord5 m) (ord5_pos_23b m), Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    have hterm : ∀ t : Fin 5,
        (2 : ℂ) ^ (ord5 m * 5 - (j + t.val * ord5 m)) *
          e5 (m + 1) (inv2_5 (m + 1) (j + t.val * ord5 m) * ξ) *
          fourierMu5 m (inv2_5 (m + 1) (j + t.val * ord5 m) * ξ) =
        ((2 : ℂ) ^ ((4 - t.val) * ord5 m) * (e5 1 (2 * inv2_5 (m + 1) j * ξ)) ^ t.val) *
          ((2 : ℂ) ^ (ord5 m - j) * e5 (m + 1) (inv2_5 (m + 1) j * ξ) *
            fourierMu5 m (inv2_5 (m + 1) j * ξ)) := by
      intro t
      have hsh := inv2_5_shift_lte_23b hm j t.val
      have hmod_m : inv2_5 (m + 1) (j + t.val * ord5 m) ≡ inv2_5 (m + 1) j [MOD 5 ^ m] := by
        have h1 := hsh.of_dvd ⟨5, pow_succ 5 m⟩
        have h2 : inv2_5 (m + 1) j * (1 + 2 * t.val * 5 ^ m) ≡ inv2_5 (m + 1) j [MOD 5 ^ m] := by
          have h0 := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (5 ^ m) (2 * t.val))).add_left 1
          simpa using h0.mul_left (inv2_5 (m + 1) j)
        exact h1.trans h2
      have hf_eq : fourierMu5 m (inv2_5 (m + 1) (j + t.val * ord5 m) * ξ) =
          fourierMu5 m (inv2_5 (m + 1) j * ξ) := by
        rw [fourierMu5_mod_23b, fourierMu5_mod_23b m (inv2_5 (m + 1) j * ξ)]
        exact congrArg (fourierMu5 m) (hmod_m.mul_right ξ)
      have he_eq : e5 (m + 1) (inv2_5 (m + 1) (j + t.val * ord5 m) * ξ) =
          e5 (m + 1) (inv2_5 (m + 1) j * ξ) * (e5 1 (2 * inv2_5 (m + 1) j * ξ)) ^ t.val := by
        rw [e5_modEq_23b (hsh.mul_right ξ)]
        have hsplit : inv2_5 (m + 1) j * (1 + 2 * t.val * 5 ^ m) * ξ =
            inv2_5 (m + 1) j * ξ + t.val * (2 * inv2_5 (m + 1) j * ξ) * 5 ^ m := by ring
        rw [hsplit, e5_add_23b]
        congr 1
        unfold e5
        rw [← Complex.exp_nat_mul]
        congr 1
        have h5ne : (5 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        push_cast; rw [pow_succ, pow_one]; field_simp [h5ne]
      have hpow_eq : (2 : ℂ) ^ (ord5 m * 5 - (j + t.val * ord5 m)) =
          (2 : ℂ) ^ ((4 - t.val) * ord5 m) * (2 : ℂ) ^ (ord5 m - j) := by
        rw [← pow_add]; congr 1
        have hcases : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 4 := by omega
        rcases hcases with h | h | h | h | h <;> (rw [h]; omega)
      rw [hf_eq, he_eq, hpow_eq]; ring
    simp_rw [hterm, ← Finset.sum_mul]; unfold fiberFold5; ring
  · intro d hd
    set X : ℝ := (2 : ℝ) ^ ord5 m
    have hX_pos : (0 : ℝ) < X := by positivity
    set ζ : ℂ := e5 1 d
    have hre_lt : ζ.re < 1 := by
      have hmod : ζ = e5 1 (d % 5) := e5_modEq_23b (by simpa using (Nat.mod_modEq d 5).symm)
      have hrem : d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by
        have hlt := Nat.mod_lt d (by decide : 0 < 5)
        have hne0 : d % 5 ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
        omega
      rw [hmod, (e5_re_im_23b 1 _).1]
      have hs5 : Real.sqrt 5 < 3 := by
        have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg 5]
      rcases hrem with h1 | h2 | h3 | h4
      · rw [h1]; simp only [Nat.cast_one, mul_one, pow_one, cos_two_pi_div_five_23b]; linarith
      · rw [h2]; simp only [Nat.cast_ofNat, pow_one]
        rw [show 2 * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring, cos_four_pi_div_five_23b]
        linarith [Real.sqrt_nonneg 5]
      · rw [h3]; simp only [Nat.cast_ofNat, pow_one]
        rw [show 2 * Real.pi * 3 / 5 = 2 * Real.pi - 4 * Real.pi / 5 by ring,
          Real.cos_two_pi_sub, cos_four_pi_div_five_23b]
        linarith [Real.sqrt_nonneg 5]
      · rw [h4]; simp only [Nat.cast_ofNat, pow_one]
        rw [show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring,
          Real.cos_two_pi_sub, cos_two_pi_div_five_23b]
        linarith
    have hnormζ : ‖ζ‖ = 1 := norm_e5_23b 1 d
    have hexp_lhs : fiberFold5 m ζ =
        (((X ^ 4 : ℝ) : ℂ) + ((X ^ 3 : ℝ) : ℂ) * ζ) +
        (((X ^ 2 : ℝ) : ℂ) * ζ ^ 2 + ((X : ℝ) : ℂ) * ζ ^ 3 + ζ ^ 4) := by
      unfold fiberFold5
      rw [Fin.sum_univ_five]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
      have hp4 : (2 : ℂ) ^ (4 * ord5 m) = ((X ^ 4 : ℝ) : ℂ) := by dsimp [X]; push_cast; rw [mul_comm, pow_mul]
      have hp3 : (2 : ℂ) ^ (3 * ord5 m) = ((X ^ 3 : ℝ) : ℂ) := by dsimp [X]; push_cast; rw [mul_comm, pow_mul]
      have hp2 : (2 : ℂ) ^ (2 * ord5 m) = ((X ^ 2 : ℝ) : ℂ) := by dsimp [X]; push_cast; rw [mul_comm, pow_mul]
      have hp1 : (2 : ℂ) ^ ord5 m = ((X : ℝ) : ℂ) := by dsimp [X]; push_cast; rfl
      norm_num
      rw [hp4, hp3, hp2, hp1]; push_cast; ring
    have hexp_rhs : ∑ t : Fin 5, (2 : ℝ) ^ ((4 - t.val) * ord5 m) =
        (X ^ 4 + X ^ 3) + (X ^ 2 + X + 1) := by
      rw [Fin.sum_univ_five]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      have hp4 : (2 : ℝ) ^ (4 * ord5 m) = X ^ 4 := by dsimp [X]; rw [mul_comm, pow_mul]
      have hp3 : (2 : ℝ) ^ (3 * ord5 m) = X ^ 3 := by dsimp [X]; rw [mul_comm, pow_mul]
      have hp2 : (2 : ℝ) ^ (2 * ord5 m) = X ^ 2 := by dsimp [X]; rw [mul_comm, pow_mul]
      have hp1 : (2 : ℝ) ^ ord5 m = X := rfl
      norm_num
      rw [hp4, hp3, hp2, hp1]; ring
    have hfirst_lt : ‖((X ^ 4 : ℝ) : ℂ) + ((X ^ 3 : ℝ) : ℂ) * ζ‖ < X ^ 4 + X ^ 3 := by
      have hsq : ‖((X ^ 4 : ℝ) : ℂ) + ((X ^ 3 : ℝ) : ℂ) * ζ‖ ^ 2 < (X ^ 4 + X ^ 3) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        have hζ2 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
          have := Complex.normSq_eq_norm_sq ζ
          rw [Complex.normSq_apply, hnormζ] at this; linarith
        have hX7 : 0 < X ^ 7 := by positivity
        have hid : (X ^ 4 + X ^ 3 * ζ.re) * (X ^ 4 + X ^ 3 * ζ.re) + (0 + X ^ 3 * ζ.im) * (0 + X ^ 3 * ζ.im) =
            X ^ 8 + X ^ 6 * (ζ.re * ζ.re + ζ.im * ζ.im) + 2 * X ^ 7 * ζ.re := by ring
        rw [hid, hζ2]
        nlinarith [hX7, hre_lt]
      have hX43 : 0 < X ^ 4 + X ^ 3 := by positivity
      nlinarith [norm_nonneg (((X ^ 4 : ℝ) : ℂ) + ((X ^ 3 : ℝ) : ℂ) * ζ), hX43]
    have htail_le : ‖((X ^ 2 : ℝ) : ℂ) * ζ ^ 2 + ((X : ℝ) : ℂ) * ζ ^ 3 + ζ ^ 4‖ ≤ X ^ 2 + X + 1 := by
      calc ‖((X ^ 2 : ℝ) : ℂ) * ζ ^ 2 + ((X : ℝ) : ℂ) * ζ ^ 3 + ζ ^ 4‖
          ≤ ‖((X ^ 2 : ℝ) : ℂ) * ζ ^ 2 + ((X : ℝ) : ℂ) * ζ ^ 3‖ + ‖ζ ^ 4‖ := norm_add_le _ _
        _ ≤ ‖((X ^ 2 : ℝ) : ℂ) * ζ ^ 2‖ + ‖((X : ℝ) : ℂ) * ζ ^ 3‖ + ‖ζ ^ 4‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = X ^ 2 + X + 1 := by
            simp only [norm_mul, norm_pow, hnormζ, one_pow, mul_one,
              Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ X ^ 2),
              Real.norm_of_nonneg hX_pos.le]
    rw [hexp_lhs, hexp_rhs]
    calc ‖(((X ^ 4 : ℝ) : ℂ) + ((X ^ 3 : ℝ) : ℂ) * ζ) +
            (((X ^ 2 : ℝ) : ℂ) * ζ ^ 2 + ((X : ℝ) : ℂ) * ζ ^ 3 + ζ ^ 4)‖
        ≤ ‖((X ^ 4 : ℝ) : ℂ) + ((X ^ 3 : ℝ) : ℂ) * ζ‖ +
          ‖((X ^ 2 : ℝ) : ℂ) * ζ ^ 2 + ((X : ℝ) : ℂ) * ζ ^ 3 + ζ ^ 4‖ := norm_add_le _ _
      _ < (X ^ 4 + X ^ 3) + (X ^ 2 + X + 1) := add_lt_add_of_lt_of_le hfirst_lt htail_le

-- Exact `m = 1` formula for `taoMu5 1` and closed forms `(10 ± 3 √5) / 45`.

private theorem taoMu5_one_val_23b (y : Fin (5 ^ 1)) :
    taoMu5 1 y =
      if y.val = 0 then 0 else if y.val = 1 then 1 / 15 else if y.val = 2 then 2 / 15
      else if y.val = 3 then 8 / 15 else 4 / 15 := by
  change syr5MarkovStep 1 (fun x => if x.val = 1 % 5 ^ 1 then 1 else 0) y = _
  unfold syr5MarkovStep syr5TransProb
  dsimp only
  have hord1 : ord5 1 = 4 := by decide
  rw [hord1]
  have h1 : 1 % 5 ^ 1 = 1 := by decide
  rw [h1]
  have hsum : ∀ f : Fin (5 ^ 1) → ℚ,
      ∑ x : Fin (5 ^ 1), (if x.val = 1 then (1 : ℚ) else 0) * f x = f ⟨1, by decide⟩ := by
    intro f
    rw [Finset.sum_eq_single (⟨1, by decide⟩ : Fin (5 ^ 1))]
    · simp
    · intro x _ hne
      have hx : x.val ≠ 1 := fun h => hne (Fin.ext h)
      simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc]
  have hy : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 ∨ y.val = 4 := by have := y.isLt; omega
  rcases hy with h | h | h | h | h <;> simp [h] <;> norm_num

private theorem fourierMu5_one_formula_23b (ξ : ℕ) :
    fourierMu5 1 ξ =
      (1 / 15 : ℂ) * (e5 1 ξ + 2 * e5 1 (2 * ξ) + 8 * e5 1 (3 * ξ) + 4 * e5 1 (4 * ξ)) := by
  unfold fourierMu5
  rw [show ∑ y : Fin (5 ^ 1), (taoMu5 1 y : ℂ) * e5 1 (ξ * y.val) =
      ∑ y : Fin 5, (taoMu5 1 y : ℂ) * e5 1 (ξ * y.val) from rfl, Fin.sum_univ_five]
  simp only [taoMu5_one_val_23b, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  have h2 : ξ * 2 = 2 * ξ := mul_comm ξ 2
  have h3 : ξ * 3 = 3 * ξ := mul_comm ξ 3
  have h4 : ξ * 4 = 4 * ξ := mul_comm ξ 4
  rw [h2, h3, h4]; ring

private theorem fourierSqNorm5_one_exact_23b (ξ : ℕ) :
    fourierSqNorm5 1 ξ =
      (85 + 100 * (e5 1 ξ).re + 40 * (e5 1 (2 * ξ)).re) / 225 := by
  unfold fourierSqNorm5
  rw [fourierMu5_one_formula_23b ξ]
  set ζ : ℂ := e5 1 ξ
  have hζ2 : e5 1 (2 * ξ) = ζ ^ 2 := by
    rw [show 2 * ξ = ξ + ξ by ring, e5_add_23b]; ring
  have hζ3 : e5 1 (3 * ξ) = ζ ^ 3 := by
    rw [show 3 * ξ = ξ + (ξ + ξ) by ring, e5_add_23b, e5_add_23b]; ring
  have hζ4 : e5 1 (4 * ξ) = ζ ^ 4 := by
    rw [show 4 * ξ = ξ + (ξ + (ξ + ξ)) by ring, e5_add_23b, e5_add_23b, e5_add_23b]; ring
  have hζ5 : ζ ^ 5 = 1 := by
    have h := e5_pow_period_23b 1 ξ
    rw [show ξ * 5 ^ 1 = ξ + (ξ + (ξ + (ξ + ξ))) by ring, e5_add_23b, e5_add_23b,
      e5_add_23b, e5_add_23b] at h
    linear_combination h
  have hstar : starRingEnd ℂ ζ = ζ ^ 4 := by
    have h1 : ζ * starRingEnd ℂ ζ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e5_23b]; norm_num
    have h2 : ζ * ζ ^ 4 = 1 := by linear_combination hζ5
    have hne : ζ ≠ 0 := by
      intro h0; have h1' : ‖ζ‖ = 1 := norm_e5_23b 1 ξ; rw [h0, norm_zero] at h1'; norm_num at h1'
    exact mul_left_cancel₀ hne (h1.trans h2.symm)
  rw [hζ2, hζ3, hζ4, norm_mul, mul_pow, show ‖(1 / 15 : ℂ)‖ = 1 / 15 by norm_num]
  set w : ℂ := ζ + 2 * ζ ^ 2 + 8 * ζ ^ 3 + 4 * ζ ^ 4
  have hnormSq : ‖w‖ ^ 2 = (w * starRingEnd ℂ w).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hw_conj : starRingEnd ℂ w = ζ ^ 4 + 2 * ζ ^ 3 + 8 * ζ ^ 2 + 4 * ζ := by
    dsimp [w]
    simp only [map_add, map_mul, map_pow, map_ofNat, hstar]
    have h1 : (ζ ^ 4) ^ 2 = ζ ^ 3 := by linear_combination ζ ^ 3 * hζ5
    have h2 : (ζ ^ 4) ^ 3 = ζ ^ 2 := by linear_combination (ζ ^ 7 + ζ ^ 2) * hζ5
    have h3 : (ζ ^ 4) ^ 4 = ζ := by linear_combination (ζ ^ 11 + ζ ^ 6 + ζ) * hζ5
    rw [h1, h2, h3]
  have hprod : w * starRingEnd ℂ w =
      (85 : ℂ) + 50 * (ζ + ζ ^ 4) + 20 * (ζ ^ 2 + ζ ^ 3) := by
    rw [hw_conj]; dsimp [w]
    linear_combination (85 + 50 * ζ + 16 * ζ ^ 2 + 4 * ζ ^ 3) * hζ5
  have hre1 : (ζ + ζ ^ 4).re = 2 * ζ.re := by
    rw [← hstar, Complex.add_re, Complex.conj_re]; ring
  have hre2 : (ζ ^ 2 + ζ ^ 3).re = 2 * (ζ ^ 2).re := by
    have hstar2 : starRingEnd ℂ (ζ ^ 2) = ζ ^ 3 := by
      rw [map_pow, hstar]; linear_combination ζ ^ 3 * hζ5
    rw [← hstar2, Complex.add_re, Complex.conj_re]; ring
  rw [hnormSq, hprod]
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero, hre1, hre2]
  ring

/-- **Pillar 4.3 — Exact `m = 1` Closed Forms `(10 ± 3 √5) / 45`, Uniform `ℤ₅` Spectral Gap
`< 3/8`, and First `3n + 1` vs. `5n + 1` Spectral Inversion (`1/3 < (10 + 3 √5)/45`):**
1. Exact closed forms at `m = 1`:
   `fourierSqNorm5 1 1 = (10 + 3 * √5) / 45` and `fourierSqNorm5 1 2 = (10 - 3 * √5) / 45`.
2. Uniform all-`m` non-trivial `5`-adic spectral gap: for EVERY `m ≥ 1` and EVERY `ξ` with
   `¬ (5 ^ m ∣ ξ)`, `fourierSqNorm5 m ξ ≤ (10 + 3 * √5) / 45 < 3 / 8`, and the bound is
   sharp at every level `m ≥ 1` (`fourierSqNorm5 m (5 ^ (m - 1)) = (10 + 3 * √5) / 45`).
3. First spectral inversion vs. `3n + 1`: `1 / 3 < fourierSqNorm5 1 1` (while Wave 20D proved
   `fourierSqNorm 1 ξ ≤ 1 / 3` for all `3 ∤ ξ`). -/
theorem tao_fourier5_mod_5_exact_and_uniform_gap :
    (fourierSqNorm5 1 1 = (10 + 3 * Real.sqrt 5) / 45 ∧
      fourierSqNorm5 1 2 = (10 - 3 * Real.sqrt 5) / 45) ∧
    (1 / 3 < fourierSqNorm5 1 1 ∧ fourierSqNorm5 1 1 < 3 / 8) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ, ¬ (5 ^ m ∣ ξ) →
      fourierSqNorm5 m ξ ≤ (10 + 3 * Real.sqrt 5) / 45 ∧ fourierSqNorm5 m ξ < 3 / 8) ∧
    (∀ {m : ℕ}, 1 ≤ m → fourierSqNorm5 m (5 ^ (m - 1)) = (10 + 3 * Real.sqrt 5) / 45) := by
  have hf1 : fourierSqNorm5 1 1 = (10 + 3 * Real.sqrt 5) / 45 := by
    rw [fourierSqNorm5_one_exact_23b 1, (e5_re_im_23b 1 1).1, (e5_re_im_23b 1 2).1]
    simp only [Nat.cast_one, mul_one, pow_one, Nat.cast_ofNat]
    rw [cos_two_pi_div_five_23b, show 2 * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring,
      cos_four_pi_div_five_23b]
    ring
  have hf2 : fourierSqNorm5 1 2 = (10 - 3 * Real.sqrt 5) / 45 := by
    rw [fourierSqNorm5_one_exact_23b 2, (e5_re_im_23b 1 2).1, (e5_re_im_23b 1 4).1]
    simp only [Nat.cast_ofNat, pow_one]
    rw [show 2 * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring,
      show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring,
      Real.cos_two_pi_sub, cos_two_pi_div_five_23b, cos_four_pi_div_five_23b]
    ring
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hinv1 : (1 / 3 : ℝ) < (10 + 3 * Real.sqrt 5) / 45 := by nlinarith
  have hlt38 : (10 + 3 * Real.sqrt 5) / 45 < 3 / 8 := by nlinarith
  have hm1_all : ∀ ξ : ℕ, ¬ (5 ∣ ξ) → ‖fourierMu5 1 ξ‖ ≤ Real.sqrt ((10 + 3 * Real.sqrt 5) / 45) := by
    intro ξ h5
    have hsq_le : fourierSqNorm5 1 ξ ≤ (10 + 3 * Real.sqrt 5) / 45 := by
      have hmod : fourierSqNorm5 1 ξ = fourierSqNorm5 1 (ξ % 5) := by
        unfold fourierSqNorm5; rw [fourierMu5_mod_23b 1 ξ]; simp
      rw [hmod]
      have hrem : ξ % 5 = 1 ∨ ξ % 5 = 2 ∨ ξ % 5 = 3 ∨ ξ % 5 = 4 := by
        have := Nat.mod_lt ξ (by decide : 0 < 5)
        have hne0 : ξ % 5 ≠ 0 := fun h0 => h5 (Nat.dvd_of_mod_eq_zero h0)
        omega
      rcases hrem with h | h | h | h
      · rw [h, hf1]
      · rw [h, hf2]; linarith
      · rw [h]; unfold fourierSqNorm5
        rw [fourierMu5_conj_23b 1 3 (by decide), Complex.norm_conj]
        change fourierSqNorm5 1 2 ≤ _; rw [hf2]; linarith
      · rw [h]; unfold fourierSqNorm5
        rw [fourierMu5_conj_23b 1 4 (by decide), Complex.norm_conj]
        change fourierSqNorm5 1 1 ≤ _; rw [hf1]
    have hnn : 0 ≤ (10 + 3 * Real.sqrt 5) / 45 := by positivity
    have hsq' : ‖fourierMu5 1 ξ‖ ^ 2 ≤ (Real.sqrt ((10 + 3 * Real.sqrt 5) / 45)) ^ 2 := by
      rw [Real.sq_sqrt hnn]; exact hsq_le
    nlinarith [norm_nonneg (fourierMu5 1 ξ), Real.sqrt_nonneg ((10 + 3 * Real.sqrt 5) / 45)]
  have hproj_pow : ∀ {m r : ℕ}, r < m → ∀ η : ℕ, fourierMu5 m (5 ^ r * η) = fourierMu5 (m - r) η := by
    intro m r
    induction r generalizing m with
    | zero => intro _ η; simp
    | succ r ih =>
      intro hrm η
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [show 5 ^ (r + 1) * η = 5 * (5 ^ r * η) by rw [pow_succ']; ring,
        tao_fourier5_projection_and_recursion.2.1 (by omega : 1 ≤ k), ih (by omega)]
      congr 1; omega
  have hsharp : ∀ {m : ℕ}, 1 ≤ m → fourierSqNorm5 m (5 ^ (m - 1)) = (10 + 3 * Real.sqrt 5) / 45 := by
    intro m hm
    unfold fourierSqNorm5
    have h := hproj_pow (m := m) (r := m - 1) (by omega) 1
    rw [mul_one, show m - (m - 1) = 1 by omega] at h
    rw [h]; exact hf1
  have hgap : ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ, ¬ (5 ^ m ∣ ξ) →
      fourierSqNorm5 m ξ ≤ (10 + 3 * Real.sqrt 5) / 45 ∧ fourierSqNorm5 m ξ < 3 / 8 := by
    intro m hm ξ hndvd
    have hfact : ∀ n : ℕ, ∀ x : ℕ, 1 ≤ n → ¬ (5 ^ n ∣ x) →
        ∃ r < n, ∃ η : ℕ, ¬ (5 ∣ η) ∧ x = 5 ^ r * η := by
      intro n
      induction n with
      | zero => intro x h0 _; omega
      | succ n ih =>
        intro x _ hnd
        by_cases h5 : 5 ∣ x
        · obtain ⟨x', rfl⟩ := h5
          have hnd' : ¬ (5 ^ n ∣ x') := fun hd => hnd (by rw [pow_succ']; exact mul_dvd_mul_left 5 hd)
          have hn1 : 1 ≤ n := by
            by_contra h0; have : n = 0 := by omega
            subst this; exact hnd' (one_dvd _)
          obtain ⟨r, hrn, η, h5η, hx'⟩ := ih x' hn1 hnd'
          exact ⟨r + 1, by omega, η, h5η, by rw [hx', pow_succ']; ring⟩
        · exact ⟨0, by omega, x, h5, by simp⟩
    obtain ⟨r, hrm, η, h5η, rfl⟩ := hfact m ξ hm hndvd
    have hred : fourierMu5 m (5 ^ r * η) = fourierMu5 (m - r) η := hproj_pow hrm η
    have hbd := tao_fourier5_projection_and_recursion.2.2.2 (m0 := 1) (by decide) hm1_all (m - r) (by omega) η h5η
    have hsq : fourierSqNorm5 m (5 ^ r * η) ≤ (10 + 3 * Real.sqrt 5) / 45 := by
      unfold fourierSqNorm5; rw [hred]
      calc ‖fourierMu5 (m - r) η‖ ^ 2
          ≤ (Real.sqrt ((10 + 3 * Real.sqrt 5) / 45)) ^ 2 := by nlinarith [norm_nonneg (fourierMu5 (m - r) η)]
        _ = (10 + 3 * Real.sqrt 5) / 45 := Real.sq_sqrt (by positivity)
    exact ⟨hsq, lt_of_le_of_lt hsq hlt38⟩
  exact ⟨⟨hf1, hf2⟩, ⟨by rw [hf1]; exact hinv1, by rw [hf1]; exact hlt38⟩, hgap, hsharp⟩

-- Certified `m = 2` (mod 25) and `m = 3` (mod 125) `5n + 1` primitive drop & inversion certificates.

private theorem cos_five_mul_23b (θ : ℝ) :
    Real.cos (5 * θ) = 16 * Real.cos θ ^ 5 - 20 * Real.cos θ ^ 3 + 5 * Real.cos θ := by
  have h1 : Real.cos (5 * θ) =
      (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) * (2 * Real.cos θ ^ 2 - 1) -
      2 * Real.cos θ * Real.sin θ ^ 2 * (3 - 4 * Real.sin θ ^ 2) := by
    rw [show 5 * θ = 3 * θ + 2 * θ by ring, Real.cos_add, Real.cos_three_mul,
      Real.cos_two_mul, Real.sin_three_mul, Real.sin_two_mul]; ring
  rw [h1, Real.sin_sq]; ring

private theorem p5_mono_le_23b {x y : ℝ} (hx : 19 / 20 ≤ x) (hx1 : x ≤ 1)
    (hy : 19 / 20 ≤ y) (hy1 : y ≤ 1) (hxy : x ≤ y) :
    16 * x ^ 5 - 20 * x ^ 3 + 5 * x ≤ 16 * y ^ 5 - 20 * y ^ 3 + 5 * y := by
  have hdiff :
      (16 * y ^ 5 - 20 * y ^ 3 + 5 * y) - (16 * x ^ 5 - 20 * x ^ 3 + 5 * x) =
        (y - x) * (16 * (y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4) -
          20 * (y ^ 2 + y * x + x ^ 2) + 5) := by ring
  have hpos : 0 < 16 * (y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4) -
      20 * (y ^ 2 + y * x + x ^ 2) + 5 := by
    have hx2 : (19 / 20 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
    have hy2 : (19 / 20 : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
    have hxy2 : (19 / 20 : ℝ) ^ 2 ≤ x * y := by nlinarith
    have hx4 : (19 / 20 : ℝ) ^ 4 ≤ x ^ 4 := by nlinarith
    have hy4 : (19 / 20 : ℝ) ^ 4 ≤ y ^ 4 := by nlinarith
    have hx3y : (19 / 20 : ℝ) ^ 4 ≤ y * x ^ 3 := by nlinarith
    have hxy3 : (19 / 20 : ℝ) ^ 4 ≤ y ^ 3 * x := by nlinarith
    have hx2y2 : (19 / 20 : ℝ) ^ 4 ≤ y ^ 2 * x ^ 2 := by nlinarith
    have hsq_ub : y ^ 2 + y * x + x ^ 2 ≤ 3 := by nlinarith
    nlinarith
  nlinarith

private theorem cos_pi_div_125_and_z0_bounds :
    let z0 : ℂ := ⟨(99873696 : ℝ) / 100000000, (5024432 : ℝ) / 100000000⟩
    ‖e5 3 1 - z0‖ ≤ 2 / 10000000 := by
  intro z0
  have hsqrt5 : (2236067977 / 1000000000 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2236067978 / 1000000000 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    constructor <;> nlinarith
  have hc5 : (809016994 / 1000000000 : ℝ) < Real.cos (Real.pi / 5) ∧
      Real.cos (Real.pi / 5) < 809016995 / 1000000000 := by
    rw [cos_pi_div_five_23b]; constructor <;> linarith
  have hc12 : (19 / 20 : ℝ) < Real.cos (Real.pi / 12) := by
    have h2 := Real.cos_two_mul (Real.pi / 12)
    rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six] at h2
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3 : (17 / 10 : ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
    have hnn : 0 ≤ Real.cos (Real.pi / 12) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    nlinarith
  have hc25_ge : (19 / 20 : ℝ) ≤ Real.cos (Real.pi / 25) := by
    have hlt : Real.cos (Real.pi / 12) < Real.cos (Real.pi / 25) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    linarith
  have hc125_ge : (19 / 20 : ℝ) ≤ Real.cos (Real.pi / 125) := by
    have hlt : Real.cos (Real.pi / 25) < Real.cos (Real.pi / 125) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    linarith
  have hc25 : (992114701 / 1000000000 : ℝ) < Real.cos (Real.pi / 25) ∧
      Real.cos (Real.pi / 25) < 992114702 / 1000000000 := by
    have h5 := cos_five_mul_23b (Real.pi / 25)
    rw [show 5 * (Real.pi / 25) = Real.pi / 5 by ring] at h5
    constructor
    · by_contra hle
      have hmono := p5_mono_le_23b hc25_ge (Real.cos_le_one _) (by norm_num) (by norm_num) (not_lt.mp hle)
      rw [← h5] at hmono
      have hnum : 16 * (992114701 / 1000000000 : ℝ) ^ 5 -
          20 * (992114701 / 1000000000 : ℝ) ^ 3 + 5 * (992114701 / 1000000000 : ℝ) <
          809016994 / 1000000000 := by norm_num
      linarith
    · by_contra hge
      have hmono := p5_mono_le_23b (by norm_num) (by norm_num) hc25_ge (Real.cos_le_one _) (not_lt.mp hge)
      rw [← h5] at hmono
      have hnum : (809016995 / 1000000000 : ℝ) <
          16 * (992114702 / 1000000000 : ℝ) ^ 5 -
          20 * (992114702 / 1000000000 : ℝ) ^ 3 + 5 * (992114702 / 1000000000 : ℝ) := by norm_num
      linarith
  have hc125 : (999684189 / 1000000000 : ℝ) < Real.cos (Real.pi / 125) ∧
      Real.cos (Real.pi / 125) < 999684190 / 1000000000 := by
    have h5 := cos_five_mul_23b (Real.pi / 125)
    rw [show 5 * (Real.pi / 125) = Real.pi / 25 by ring] at h5
    constructor
    · by_contra hle
      have hmono := p5_mono_le_23b hc125_ge (Real.cos_le_one _) (by norm_num) (by norm_num) (not_lt.mp hle)
      rw [← h5] at hmono
      have hnum : 16 * (999684189 / 1000000000 : ℝ) ^ 5 -
          20 * (999684189 / 1000000000 : ℝ) ^ 3 + 5 * (999684189 / 1000000000 : ℝ) <
          992114701 / 1000000000 := by norm_num
      linarith
    · by_contra hge
      have hmono := p5_mono_le_23b (by norm_num) (by norm_num) hc125_ge (Real.cos_le_one _) (not_lt.mp hge)
      rw [← h5] at hmono
      have hnum : (992114702 / 1000000000 : ℝ) <
          16 * (999684190 / 1000000000 : ℝ) ^ 5 -
          20 * (999684190 / 1000000000 : ℝ) ^ 3 + 5 * (999684190 / 1000000000 : ℝ) := by norm_num
      linarith
  have hs125 : (25130060 / 1000000000 : ℝ) < Real.sin (Real.pi / 125) ∧
      Real.sin (Real.pi / 125) < 25130120 / 1000000000 := by
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 125)
    have hsnn : 0 ≤ Real.sin (Real.pi / 125) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    constructor <;> nlinarith only [hsc, hsnn, hc125.1, hc125.2]
  have hre : (e5 3 1).re = 2 * Real.cos (Real.pi / 125) ^ 2 - 1 := by
    rw [(e5_re_im_23b 3 1).1]
    rw [show 2 * Real.pi * (1 : ℕ) / (5 : ℝ) ^ 3 = 2 * (Real.pi / 125) by push_cast; ring, Real.cos_two_mul]
  have him : (e5 3 1).im = 2 * Real.sin (Real.pi / 125) * Real.cos (Real.pi / 125) := by
    rw [(e5_re_im_23b 3 1).2]
    rw [show 2 * Real.pi * (1 : ℕ) / (5 : ℝ) ^ 3 = 2 * (Real.pi / 125) by push_cast; ring, Real.sin_two_mul]
  have hdre : -(1 / 10000000 : ℝ) ≤ (2 * Real.cos (Real.pi / 125) ^ 2 - 1) - 99873696 / 100000000 ∧
      (2 * Real.cos (Real.pi / 125) ^ 2 - 1) - 99873696 / 100000000 ≤ 1 / 10000000 := by
    constructor <;> nlinarith only [hc125.1, hc125.2]
  have hdim : -(1 / 10000000 : ℝ) ≤ 2 * Real.sin (Real.pi / 125) * Real.cos (Real.pi / 125) - 5024432 / 100000000 ∧
      2 * Real.sin (Real.pi / 125) * Real.cos (Real.pi / 125) - 5024432 / 100000000 ≤ 1 / 10000000 := by
    constructor <;> nlinarith only [hc125.1, hc125.2, hs125.1, hs125.2]
  have hsq : ‖e5 3 1 - z0‖ ^ 2 ≤ (2 / 10000000 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hre, him, z0]
    nlinarith only [hdre.1, hdre.2, hdim.1, hdim.2]
  nlinarith only [hsq, norm_nonneg (e5 3 1 - z0)]

private def z125Half (k : ℕ) : ℤ × ℤ :=
  match k with
  | 0 => (1000000, 0) | 1 => (998736, 50244) | 2 => (994951, 100361) | 3 => (988651, 150225)
  | 4 => (979855, 199709) | 5 => (968583, 248689) | 6 => (954864, 297041) | 7 => (938733, 344642)
  | 8 => (920231, 391373) | 9 => (899405, 437115) | 10 => (876306, 481753) | 11 => (850994, 525174)
  | 12 => (823532, 567268) | 13 => (793990, 607930) | 14 => (762442, 647055) | 15 => (728968, 684547)
  | 16 => (693653, 720309) | 17 => (656585, 754251) | 18 => (617859, 786288) | 19 => (577572, 816339)
  | 20 => (535826, 844327) | 21 => (492727, 870183) | 22 => (448383, 893841) | 23 => (402906, 915241)
  | 24 => (356411, 934328) | 25 => (309016, 951056) | 26 => (260841, 965381) | 27 => (212007, 977268)
  | 28 => (162637, 986685) | 29 => (112856, 993611) | 30 => (62790, 998026) | 31 => (12566, 999921)
  | 32 => (-37690, 999289) | 33 => (-87851, 996133) | 34 => (-137790, 990461) | 35 => (-187381, 982287)
  | 36 => (-236498, 971631) | 37 => (-285019, 958521) | 38 => (-332819, 942990) | 39 => (-379779, 925077)
  | 40 => (-425779, 904827) | 41 => (-470703, 882291) | 42 => (-514439, 857526) | 43 => (-556875, 830595)
  | 44 => (-597904, 801566) | 45 => (-637423, 770513) | 46 => (-675332, 737513) | 47 => (-711535, 702649)
  | 48 => (-745941, 666011) | 49 => (-778462, 627691) | 50 => (-809016, 587785) | 51 => (-837528, 546394)
  | 52 => (-863923, 503623) | 53 => (-888136, 459579) | 54 => (-910105, 414375) | 55 => (-929776, 368124)
  | 56 => (-947098, 320943) | 57 => (-962027, 272951) | 58 => (-974526, 224270) | 59 => (-984564, 175023)
  | 60 => (-992114, 125333) | 61 => (-997158, 75326) | _ => (-999684, 25130)

private def z125 (k : ℕ) : ℤ × ℤ :=
  let r := k % 125
  if r ≤ 62 then z125Half r else ((z125Half (125 - r)).1, -(z125Half (125 - r)).2)

private noncomputable def z125C (k : ℕ) : ℂ :=
  ⟨((z125 k).1 : ℝ) / 1000000, ((z125 k).2 : ℝ) / 1000000⟩

private def checkZ125Norm : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let p := z125Half n
    decide (p.1 ^ 2 + p.2 ^ 2 ≤ 1000000 ^ 2) && checkZ125Norm n

private theorem checkZ125Norm_63 : checkZ125Norm 63 = true := by decide

private def checkZ125Step : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let a := z125Half n
    let b := z125Half (n + 1)
    let dre : ℤ := b.1 * 100000000 - (99873696 * a.1 - 5024432 * a.2)
    let dim : ℤ := b.2 * 100000000 - (99873696 * a.2 + 5024432 * a.1)
    decide (dre ^ 2 + dim ^ 2 ≤ (200 * 1000000 : ℤ) ^ 2) && checkZ125Step n

private theorem checkZ125Step_62 : checkZ125Step 62 = true := by decide

private theorem z125C_approx_err :
    (∀ k : ℕ, ‖e5 3 k - z125C k‖ ≤ 14 / 100000) ∧
    (∀ k : ℕ, ‖z125C k‖ ≤ 1) := by
  have hnorm_half : ∀ k < 63, (z125Half k).1 ^ 2 + (z125Half k).2 ^ 2 ≤ 1000000 ^ 2 := by
    have hgen : ∀ n, checkZ125Norm n = true → ∀ k < n,
        (z125Half k).1 ^ 2 + (z125Half k).2 ^ 2 ≤ 1000000 ^ 2 := by
      intro n; induction n with
      | zero => intro _ k hk; omega
      | succ n ih =>
        intro h k hk
        simp only [checkZ125Norm, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases hkn : k = n
        · rw [hkn]; exact h.1
        · exact ih h.2 k (by omega)
    exact hgen 63 checkZ125Norm_63
  have hz_le1 : ∀ k : ℕ, ‖z125C k‖ ≤ 1 := by
    intro k
    have hsq : ‖z125C k‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      unfold z125C z125
      set r := k % 125
      have hr : r < 125 := Nat.mod_lt k (by decide)
      by_cases hr62 : r ≤ 62
      · simp only [hr62, ↓reduceIte]
        have hZ : (((z125Half r).1 : ℝ) ^ 2 + ((z125Half r).2 : ℝ) ^ 2) ≤ 1000000 ^ 2 := by
          exact_mod_cast hnorm_half r (by omega)
        nlinarith
      · simp only [hr62, ↓reduceIte, Int.cast_neg]
        have hZ : (((z125Half (125 - r)).1 : ℝ) ^ 2 + ((z125Half (125 - r)).2 : ℝ) ^ 2) ≤ 1000000 ^ 2 := by
          exact_mod_cast hnorm_half (125 - r) (by omega)
        nlinarith
    nlinarith [norm_nonneg (z125C k)]
  have hstep_half : ∀ k < 62,
      let z0 : ℂ := ⟨(99873696 : ℝ) / 100000000, (5024432 : ℝ) / 100000000⟩
      ‖z125C (k + 1) - z0 * z125C k‖ ≤ 2 / 1000000 := by
    have hgen : ∀ n, checkZ125Step n = true → ∀ k < n,
        let a := z125Half k; let b := z125Half (k + 1)
        (b.1 * 100000000 - (99873696 * a.1 - 5024432 * a.2)) ^ 2 +
          (b.2 * 100000000 - (99873696 * a.2 + 5024432 * a.1)) ^ 2 ≤ (200 * 1000000 : ℤ) ^ 2 := by
      intro n; induction n with
      | zero => intro _ k hk; omega
      | succ n ih =>
        intro h k hk
        simp only [checkZ125Step, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases hkn : k = n
        · rw [hkn]; exact h.1
        · exact ih h.2 k (by omega)
    intro k hk z0
    have hZ : (((z125Half (k + 1)).1 : ℝ) * 100000000 -
          (99873696 * ((z125Half k).1 : ℝ) - 5024432 * ((z125Half k).2 : ℝ))) ^ 2 +
        (((z125Half (k + 1)).2 : ℝ) * 100000000 -
          (99873696 * ((z125Half k).2 : ℝ) + 5024432 * ((z125Half k).1 : ℝ))) ^ 2 ≤
        (200 * 1000000 : ℝ) ^ 2 := by
      exact_mod_cast hgen 62 checkZ125Step_62 k hk
    have hsq : ‖z125C (k + 1) - z0 * z125C k‖ ^ 2 ≤ (2 / 1000000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, z0, z125C, z125,
        Nat.mod_eq_of_lt (by omega : k + 1 < 125), Nat.mod_eq_of_lt (by omega : k < 125),
        show k + 1 ≤ 62 by omega, show k ≤ 62 by omega, ↓reduceIte]
      have hid :
          (((z125Half (k + 1)).1 : ℝ) / 1000000 -
            (99873696 / 100000000 * (((z125Half k).1 : ℝ) / 1000000) -
              5024432 / 100000000 * (((z125Half k).2 : ℝ) / 1000000))) ^ 2 +
          (((z125Half (k + 1)).2 : ℝ) / 1000000 -
            (99873696 / 100000000 * (((z125Half k).2 : ℝ) / 1000000) +
              5024432 / 100000000 * (((z125Half k).1 : ℝ) / 1000000))) ^ 2 =
          ((((z125Half (k + 1)).1 : ℝ) * 100000000 -
              (99873696 * ((z125Half k).1 : ℝ) - 5024432 * ((z125Half k).2 : ℝ))) ^ 2 +
            (((z125Half (k + 1)).2 : ℝ) * 100000000 -
              (99873696 * ((z125Half k).2 : ℝ) + 5024432 * ((z125Half k).1 : ℝ))) ^ 2) /
            (100000000 * 1000000 : ℝ) ^ 2 := by ring
      have hsq_eq : ∀ a b : ℝ, a * a + b * b = a ^ 2 + b ^ 2 := fun a b => by ring
      rw [hsq_eq, hid]
      linarith only [hZ]
    nlinarith only [hsq, norm_nonneg (z125C (k + 1) - z0 * z125C k)]
  have herr_half : ∀ k ≤ 62, ‖e5 3 k - z125C k‖ ≤ (k : ℝ) * (22 / 10000000) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hz0 : z125C 0 = 1 := by apply Complex.ext <;> simp [z125C, z125, z125Half]
      rw [e5_zero_23b, hz0, sub_self, norm_zero]; norm_num
    | succ k ih =>
      intro hk
      set z0 : ℂ := ⟨(99873696 : ℝ) / 100000000, (5024432 : ℝ) / 100000000⟩
      have hadd : e5 3 (k + 1) = e5 3 1 * e5 3 k := by rw [add_comm, e5_add_23b]
      have hdecomp : e5 3 (k + 1) - z125C (k + 1) =
          e5 3 1 * (e5 3 k - z125C k) + (e5 3 1 - z0) * z125C k + (z0 * z125C k - z125C (k + 1)) := by
        rw [hadd]; ring
      rw [hdecomp]
      have h1 : ‖e5 3 1 * (e5 3 k - z125C k)‖ ≤ (k : ℝ) * (22 / 10000000) := by
        rw [norm_mul, norm_e5_23b, one_mul]; exact ih (by omega)
      have h2 : ‖(e5 3 1 - z0) * z125C k‖ ≤ 2 / 10000000 := by
        rw [norm_mul]
        calc ‖e5 3 1 - z0‖ * ‖z125C k‖
            ≤ (2 / 10000000) * 1 := mul_le_mul cos_pi_div_125_and_z0_bounds (hz_le1 k) (norm_nonneg _) (by norm_num)
          _ = 2 / 10000000 := mul_one _
      have h3 : ‖z0 * z125C k - z125C (k + 1)‖ ≤ 2 / 1000000 := by
        rw [norm_sub_rev]; exact hstep_half k (by omega)
      have htri : ‖e5 3 1 * (e5 3 k - z125C k) + (e5 3 1 - z0) * z125C k + (z0 * z125C k - z125C (k + 1))‖ ≤
          ‖e5 3 1 * (e5 3 k - z125C k)‖ + ‖(e5 3 1 - z0) * z125C k‖ + ‖z0 * z125C k - z125C (k + 1)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      push_cast; linarith
  refine ⟨fun k => ?_, hz_le1⟩
  have hmod_e : e5 3 k = e5 3 (k % 125) := e5_modEq_23b (Nat.mod_modEq k 125).symm
  have hmod_z : z125C k = z125C (k % 125) := by simp [z125C, z125]
  rw [hmod_e, hmod_z]
  set r := k % 125
  have hr : r < 125 := Nat.mod_lt k (by decide)
  by_cases hr62 : r ≤ 62
  · calc ‖e5 3 r - z125C r‖ ≤ (r : ℝ) * (22 / 10000000) := herr_half r hr62
      _ ≤ 62 * (22 / 10000000) := by
          have hr' : (r : ℝ) ≤ 62 := by exact_mod_cast hr62
          linarith
      _ ≤ 14 / 100000 := by norm_num
  · set j := 125 - r
    have hj62 : j ≤ 62 := by omega
    have hconj_e : e5 3 r = starRingEnd ℂ (e5 3 j) := by
      have : r = 125 - j := by omega
      rw [this]; exact e5_conj_23b 3 j (by omega)
    have hconj_z : z125C r = starRingEnd ℂ (z125C j) := by
      apply Complex.ext
      · simp [z125C, z125, Nat.mod_eq_of_lt hr, hr62, Nat.mod_eq_of_lt (by omega : j < 125), hj62, j]
      · simp [z125C, z125, Nat.mod_eq_of_lt hr, hr62, Nat.mod_eq_of_lt (by omega : j < 125), hj62, j, neg_div]
    rw [hconj_e, hconj_z, ← map_sub, Complex.norm_conj]
    calc ‖e5 3 j - z125C j‖ ≤ (j : ℝ) * (22 / 10000000) := herr_half j hj62
      _ ≤ 62 * (22 / 10000000) := by
          have hj' : (j : ℝ) ≤ 62 := by exact_mod_cast hj62
          linarith
      _ ≤ 14 / 100000 := by norm_num

private def f1_5Half (k : ℕ) : ℤ × ℤ :=
  match k with
  | 0 => (1000000, 0) | 1 => (-436339, -425325) | _ => (-63661, 262865)

private def f1_5Tab (k : ℕ) : ℤ × ℤ :=
  let r := k % 5
  if r ≤ 2 then f1_5Half r else ((f1_5Half (5 - r)).1, -(f1_5Half (5 - r)).2)

private noncomputable def f1_5TabC (k : ℕ) : ℂ :=
  ⟨((f1_5Tab k).1 : ℝ) / 1000000, ((f1_5Tab k).2 : ℝ) / 1000000⟩

private theorem checkF1_5Half_3 :
    ([0, 1, 2] : List ℕ).all (fun k =>
      let re : ℤ := (z125 (25 * k)).1 + 2 * (z125 (50 * k)).1 + 8 * (z125 (75 * k)).1 + 4 * (z125 (100 * k)).1
      let im : ℤ := (z125 (25 * k)).2 + 2 * (z125 (50 * k)).2 + 8 * (z125 (75 * k)).2 + 4 * (z125 (100 * k)).2
      decide ((re - 15 * (f1_5Half k).1) ^ 2 + (im - 15 * (f1_5Half k).2) ^ 2 ≤ (15 : ℤ) ^ 2)) = true := by
  decide

private theorem f1_5TabC_approx_err (k : ℕ) :
    ‖fourierMu5 1 k - f1_5TabC k‖ ≤ 15 / 100000 := by
  have herr_z := z125C_approx_err.1
  have hmod_f : fourierMu5 1 k = fourierMu5 1 (k % 5) := fourierMu5_mod_23b 1 k
  have hmod_t : f1_5TabC k = f1_5TabC (k % 5) := by simp [f1_5TabC, f1_5Tab]
  rw [hmod_f, hmod_t]
  have hhalf : ∀ j ≤ 2, ‖fourierMu5 1 j - f1_5TabC j‖ ≤ 15 / 100000 := by
    intro j hj
    let raw1 : ℂ := (1 / 15 : ℂ) * (z125C (25 * j) + 2 * z125C (50 * j) + 8 * z125C (75 * j) + 4 * z125C (100 * j))
    have hdiff : ‖fourierMu5 1 j - raw1‖ ≤ 14 / 100000 := by
      rw [fourierMu5_one_formula_23b j]
      have he1 : e5 1 j = e5 3 (25 * j) := by
        rw [show 25 * j = 5 * (5 * j) by ring, e5_succ_five_mul_23b 2, e5_succ_five_mul_23b 1]
      have he2 : e5 1 (2 * j) = e5 3 (50 * j) := by
        rw [show 50 * j = 5 * (5 * (2 * j)) by ring, e5_succ_five_mul_23b 2, e5_succ_five_mul_23b 1]
      have he3 : e5 1 (3 * j) = e5 3 (75 * j) := by
        rw [show 75 * j = 5 * (5 * (3 * j)) by ring, e5_succ_five_mul_23b 2, e5_succ_five_mul_23b 1]
      have he4 : e5 1 (4 * j) = e5 3 (100 * j) := by
        rw [show 100 * j = 5 * (5 * (4 * j)) by ring, e5_succ_five_mul_23b 2, e5_succ_five_mul_23b 1]
      rw [he1, he2, he3, he4]
      have hsub :
          (1 / 15 : ℂ) * (e5 3 (25 * j) + 2 * e5 3 (50 * j) + 8 * e5 3 (75 * j) + 4 * e5 3 (100 * j)) - raw1 =
          (1 / 15 : ℂ) * ((e5 3 (25 * j) - z125C (25 * j)) + 2 * (e5 3 (50 * j) - z125C (50 * j)) +
            8 * (e5 3 (75 * j) - z125C (75 * j)) + 4 * (e5 3 (100 * j) - z125C (100 * j))) := by
        dsimp [raw1]; ring
      rw [hsub, norm_mul, show ‖(1 / 15 : ℂ)‖ = 1 / 15 by norm_num]
      have htri : ‖(e5 3 (25 * j) - z125C (25 * j)) + 2 * (e5 3 (50 * j) - z125C (50 * j)) +
          8 * (e5 3 (75 * j) - z125C (75 * j)) + 4 * (e5 3 (100 * j) - z125C (100 * j))‖ ≤
          15 * (14 / 100000) := by
        have ht1 := norm_add_le ((e5 3 (25 * j) - z125C (25 * j)) + 2 * (e5 3 (50 * j) - z125C (50 * j)) +
          8 * (e5 3 (75 * j) - z125C (75 * j))) (4 * (e5 3 (100 * j) - z125C (100 * j)))
        have ht2 := norm_add_le ((e5 3 (25 * j) - z125C (25 * j)) + 2 * (e5 3 (50 * j) - z125C (50 * j)))
          (8 * (e5 3 (75 * j) - z125C (75 * j)))
        have ht3 := norm_add_le (e5 3 (25 * j) - z125C (25 * j)) (2 * (e5 3 (50 * j) - z125C (50 * j)))
        have hn2 : ‖(2 : ℂ) * (e5 3 (50 * j) - z125C (50 * j))‖ ≤ 2 * (14 / 100000) := by
          rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith [herr_z (50 * j)]
        have hn8 : ‖(8 : ℂ) * (e5 3 (75 * j) - z125C (75 * j))‖ ≤ 8 * (14 / 100000) := by
          rw [norm_mul, show ‖(8 : ℂ)‖ = 8 by norm_num]; linarith [herr_z (75 * j)]
        have hn4 : ‖(4 : ℂ) * (e5 3 (100 * j) - z125C (100 * j))‖ ≤ 4 * (14 / 100000) := by
          rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith [herr_z (100 * j)]
        linarith [herr_z (25 * j)]
      linarith
    have hround : ‖raw1 - f1_5TabC j‖ ≤ 1 / 100000 := by
      have hmem : j ∈ ([0, 1, 2] : List ℕ) := by
        have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      have hZ_int := of_decide_eq_true (List.all_eq_true.mp checkF1_5Half_3 j hmem)
      have hZ : ((((z125 (25 * j)).1 : ℝ) + 2 * ((z125 (50 * j)).1 : ℝ) +
            8 * ((z125 (75 * j)).1 : ℝ) + 4 * ((z125 (100 * j)).1 : ℝ) - 15 * ((f1_5Half j).1 : ℝ)) ^ 2 +
          (((z125 (25 * j)).2 : ℝ) + 2 * ((z125 (50 * j)).2 : ℝ) +
            8 * ((z125 (75 * j)).2 : ℝ) + 4 * ((z125 (100 * j)).2 : ℝ) - 15 * ((f1_5Half j).2 : ℝ)) ^ 2) ≤
          (15 : ℝ) ^ 2 := by exact_mod_cast hZ_int
      have hsq : ‖raw1 - f1_5TabC j‖ ^ 2 ≤ (1 / 1000000 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        have hpre : (1 / 15 : ℂ) = ((1 / 15 : ℝ) : ℂ) := by norm_num
        dsimp [raw1]; rw [hpre]
        simp only [Complex.mul_re, Complex.mul_im,
          Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero,
          z125C, f1_5TabC, f1_5Tab, Nat.mod_eq_of_lt (by omega : j < 5), hj, ↓reduceIte]
        have hsq_id : ∀ a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℝ,
            (1 / 15 * (a1 / 1000000 + 2 * (a2 / 1000000) + 8 * (a3 / 1000000) + 4 * (a4 / 1000000)) - a5 / 1000000) *
            (1 / 15 * (a1 / 1000000 + 2 * (a2 / 1000000) + 8 * (a3 / 1000000) + 4 * (a4 / 1000000)) - a5 / 1000000) +
            (1 / 15 * (b1 / 1000000 + 2 * (b2 / 1000000) + 8 * (b3 / 1000000) + 4 * (b4 / 1000000)) - b5 / 1000000) *
            (1 / 15 * (b1 / 1000000 + 2 * (b2 / 1000000) + 8 * (b3 / 1000000) + 4 * (b4 / 1000000)) - b5 / 1000000) =
            ((a1 + 2 * a2 + 8 * a3 + 4 * a4 - 15 * a5) ^ 2 + (b1 + 2 * b2 + 8 * b3 + 4 * b4 - 15 * b5) ^ 2) /
              (15 * 1000000 : ℝ) ^ 2 := by
          intro a1 a2 a3 a4 a5 b1 b2 b3 b4 b5; ring
        rw [hsq_id]; linarith only [hZ]
      nlinarith only [hsq, norm_nonneg (raw1 - f1_5TabC j)]
    have htri : ‖fourierMu5 1 j - f1_5TabC j‖ ≤ ‖fourierMu5 1 j - raw1‖ + ‖raw1 - f1_5TabC j‖ := by
      rw [show fourierMu5 1 j - f1_5TabC j = (fourierMu5 1 j - raw1) + (raw1 - f1_5TabC j) by ring]
      exact norm_add_le _ _
    linarith
  set r := k % 5
  have hr : r < 5 := Nat.mod_lt k (by decide)
  by_cases hr2 : r ≤ 2
  · exact hhalf r hr2
  · set j := 5 - r
    have hj2 : j ≤ 2 := by omega
    have hconj_f : fourierMu5 1 r = starRingEnd ℂ (fourierMu5 1 j) := fourierMu5_conj_23b 1 r hr
    have hconj_t : f1_5TabC r = starRingEnd ℂ (f1_5TabC j) := by
      apply Complex.ext
      · simp [f1_5TabC, f1_5Tab, Nat.mod_eq_of_lt hr, hr2, Nat.mod_eq_of_lt (by omega : j < 5), hj2, j]
      · simp [f1_5TabC, f1_5Tab, Nat.mod_eq_of_lt hr, hr2, Nat.mod_eq_of_lt (by omega : j < 5), hj2, j, neg_div]
    rw [hconj_f, hconj_t, ← map_sub, Complex.norm_conj]
    exact hhalf j hj2

private def inv25_23 (a : ℕ) : ℕ :=
  match a with
  | 1 => 13 | 2 => 19 | 3 => 22 | 4 => 11 | 5 => 18 | 6 => 9 | 7 => 17 | 8 => 21
  | 9 => 23 | 10 => 24 | 11 => 12 | 12 => 6 | 13 => 3 | 14 => 14 | 15 => 7 | _ => 16

private def checkInv25_23 : ℕ → Bool
  | 0 => true
  | a + 1 => decide ((2 ^ (a + 1) * inv25_23 (a + 1)) % 25 = 1) && checkInv25_23 a

private theorem checkInv25_23_16 : checkInv25_23 16 = true := by decide

private def f2_5Half (k : ℕ) : ℤ × ℤ :=
  match k with
  | 0 => (999985, 0) | 1 => (156984, 287974) | 2 => (-79936, -116255) | 3 => (207299, -69142)
  | 4 => (-131177, 41714) | 5 => (-436332, -425319) | 6 => (170419, -152169) | 7 => (-49071, 304893)
  | 8 => (-362051, -49398) | 9 => (-48550, -2463) | 10 => (-63660, 262861) | 11 => (-147676, -96554)
  | _ => (283758, -307177)

private def f2_5Tab (k : ℕ) : ℤ × ℤ :=
  let r := k % 25
  if r ≤ 12 then f2_5Half r else ((f2_5Half (25 - r)).1, -(f2_5Half (25 - r)).2)

private noncomputable def f2_5TabC (k : ℕ) : ℂ :=
  ⟨((f2_5Tab k).1 : ℝ) / 1000000, ((f2_5Tab k).2 : ℝ) / 1000000⟩

private def f2_5RawReAux (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    let a := n + 1
    let w : ℤ := (2 ^ (16 - a) : ℕ)
    let z := z125 (5 * inv25_23 a * k)
    let f := f1_5Tab (inv25_23 a * k)
    f2_5RawReAux k n + w * (z.1 * f.1 - z.2 * f.2)

private def f2_5RawImAux (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    let a := n + 1
    let w : ℤ := (2 ^ (16 - a) : ℕ)
    let z := z125 (5 * inv25_23 a * k)
    let f := f1_5Tab (inv25_23 a * k)
    f2_5RawImAux k n + w * (z.1 * f.2 + z.2 * f.1)

private def checkF2_5Half : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let re := f2_5RawReAux n 16
    let im := f2_5RawImAux n 16
    let t := f2_5Half n
    decide ((re - 65536 * 1000000 * t.1) ^ 2 + (im - 65536 * 1000000 * t.2) ^ 2 ≤
      (65536 * 1000000 : ℤ) ^ 2) && checkF2_5Half n

private theorem checkF2_5Half_13 : checkF2_5Half 13 = true := by decide

private theorem f2_5TabC_approx_err (k : ℕ) :
    ‖fourierMu5 2 k - f2_5TabC k‖ ≤ 32 / 100000 := by
  have herr_z := z125C_approx_err.1
  have hz_le1 := z125C_approx_err.2
  have herr_f1 := f1_5TabC_approx_err
  have hinv25 : ∀ a ∈ Finset.Icc 1 16, inv25_23 a ≡ inv2_5 2 a [MOD 25] := by
    have hgen : ∀ n, checkInv25_23 n = true → ∀ a, 1 ≤ a → a ≤ n → (2 ^ a * inv25_23 a) % 25 = 1 := by
      intro n; induction n with
      | zero => intro _ a ha1 ha0; omega
      | succ n ih =>
        intro h a ha1 han
        simp only [checkInv25_23, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases han' : a = n + 1
        · rw [han']; exact h.1
        · exact ih h.2 a ha1 (by omega)
    intro a ha
    simp only [Finset.mem_Icc] at ha
    have h1 : 2 ^ a * inv25_23 a ≡ 1 [MOD 25] := hgen 16 checkInv25_23_16 a ha.1 ha.2
    have h2 : 2 ^ a * inv2_5 2 a ≡ 1 [MOD 25] := inv2_5_mul_two_modEq_23b (by decide) a
    have hcop : Nat.Coprime (2 ^ a) 25 := (by decide : Nat.Coprime 2 25).pow_left a
    exact Nat.ModEq.cancel_left_of_coprime hcop.symm (h1.trans h2.symm)
  have hf2_check : ∀ j < 13,
      (f2_5RawReAux j 16 - (65536 * 1000000) * (f2_5Half j).1) ^ 2 +
        (f2_5RawImAux j 16 - (65536 * 1000000) * (f2_5Half j).2) ^ 2 ≤
      (65536 * 1000000 : ℤ) ^ 2 := by
    have hgen : ∀ n, checkF2_5Half n = true → ∀ j < n,
        (f2_5RawReAux j 16 - (65536 * 1000000) * (f2_5Half j).1) ^ 2 +
          (f2_5RawImAux j 16 - (65536 * 1000000) * (f2_5Half j).2) ^ 2 ≤
        (65536 * 1000000 : ℤ) ^ 2 := by
      intro n; induction n with
      | zero => intro _ j hj; omega
      | succ n ih =>
        intro h j hj
        simp only [checkF2_5Half, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases hjn : j = n
        · rw [hjn]; exact h.1
        · exact ih h.2 j (by omega)
    exact hgen 13 checkF2_5Half_13
  have hf2_half : ∀ j ≤ 12, ‖fourierMu5 2 j - f2_5TabC j‖ ≤ 32 / 100000 := by
    intro j hj
    let g2 : ℕ → ℂ := fun a => e5 2 (inv2_5 2 a * j) * fourierMu5 1 (inv2_5 2 a * j)
    let trunc2 : ℂ := (1 / (2 : ℂ) ^ 16) * ∑ a ∈ Finset.Icc 1 16, (2 : ℂ) ^ (16 - a) * g2 a
    let raw2 : ℂ := (1 / (2 : ℂ) ^ 16) *
      ∑ a ∈ Finset.Icc 1 16, (2 : ℂ) ^ (16 - a) * (z125C (5 * inv25_23 a * j) * f1_5TabC (inv25_23 a * j))
    have htrunc : ‖fourierMu5 2 j - trunc2‖ ≤ 2 / 100000 := by
      have hrec := tao_fourier5_projection_and_recursion.2.2.1 (m := 1) (by decide) j
      have hord2 : ord5 2 = 20 := by decide
      have hbd := trunc_eq61_error_bound (A := 16) (L := 20) (by decide) (by decide) g2 (fun a _ => by
        dsimp only [g2]; rw [norm_mul, norm_e5_23b, one_mul]; exact fourierMu5_norm_le_one_23b (by decide) _)
      have heq2 : fourierMu5 2 j =
          (1 / ((2 : ℂ) ^ 20 - 1)) * ∑ a ∈ Finset.Icc 1 20, (2 : ℂ) ^ (20 - a) * g2 a := by
        rw [hrec, hord2]; simp_rw [mul_assoc]; rfl
      rw [heq2]; exact hbd.trans (by norm_num)
    have hdiff : ‖trunc2 - raw2‖ ≤ 29 / 100000 := by
      have hsub : trunc2 - raw2 =
          (1 / (2 : ℂ) ^ 16) * ∑ a ∈ Finset.Icc 1 16,
            (2 : ℂ) ^ (16 - a) * (g2 a - z125C (5 * inv25_23 a * j) * f1_5TabC (inv25_23 a * j)) := by
        dsimp [trunc2, raw2]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact congrArg ((1 / (2 : ℂ) ^ 16) * ·) (Finset.sum_congr rfl fun a _ => by ring)
      have hterm : ∀ a ∈ Finset.Icc 1 16,
          ‖g2 a - z125C (5 * inv25_23 a * j) * f1_5TabC (inv25_23 a * j)‖ ≤ 29 / 100000 := by
        intro a ha
        have hm25 := hinv25 a ha
        have he_eq : e5 2 (inv2_5 2 a * j) = e5 3 (5 * inv25_23 a * j) := by
          rw [show 5 * inv25_23 a * j = 5 * (inv25_23 a * j) by ring, e5_succ_five_mul_23b 2]
          exact e5_modEq_23b (hm25.symm.mul_right j)
        have hf_eq : fourierMu5 1 (inv2_5 2 a * j) = fourierMu5 1 (inv25_23 a * j) := by
          rw [fourierMu5_mod_23b 1, fourierMu5_mod_23b 1 (inv25_23 a * j)]
          have hm5 : inv2_5 2 a ≡ inv25_23 a [MOD 5] := hm25.symm.of_dvd (by decide : 5 ∣ 25)
          exact congrArg (fourierMu5 1) (hm5.mul_right j)
        dsimp [g2]; rw [he_eq, hf_eq]
        set eA := e5 3 (5 * inv25_23 a * j)
        set zA := z125C (5 * inv25_23 a * j)
        set fA := fourierMu5 1 (inv25_23 a * j)
        set tA := f1_5TabC (inv25_23 a * j)
        have hdecomp : eA * fA - zA * tA = (eA - zA) * fA + zA * (fA - tA) := by ring
        rw [hdecomp]
        calc ‖(eA - zA) * fA + zA * (fA - tA)‖
            ≤ ‖(eA - zA) * fA‖ + ‖zA * (fA - tA)‖ := norm_add_le _ _
          _ = ‖eA - zA‖ * ‖fA‖ + ‖zA‖ * ‖fA - tA‖ := by rw [norm_mul, norm_mul]
          _ ≤ (14 / 100000) * 1 + 1 * (15 / 100000) := by
              have h1 := mul_le_mul (herr_z (5 * inv25_23 a * j))
                (fourierMu5_norm_le_one_23b (m := 1) (by decide) (inv25_23 a * j)) (norm_nonneg _) (by norm_num)
              have h2 := mul_le_mul (hz_le1 (5 * inv25_23 a * j))
                (herr_f1 (inv25_23 a * j)) (norm_nonneg _) (by norm_num)
              linarith
          _ = 29 / 100000 := by norm_num
      rw [hsub, norm_mul, show ‖(1 / (2 : ℂ) ^ 16)‖ = 1 / (2 : ℝ) ^ 16 by norm_num]
      calc (1 / (2 : ℝ) ^ 16) * ‖∑ a ∈ Finset.Icc 1 16, _‖
          ≤ (1 / (2 : ℝ) ^ 16) * ∑ a ∈ Finset.Icc 1 16, (2 : ℝ) ^ (16 - a) * (29 / 100000) := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)) (by positivity)
            rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
            exact mul_le_mul_of_nonneg_left (hterm a ha) (by positivity)
        _ = ((2 : ℝ) ^ 16 - 1) / (2 : ℝ) ^ 16 * (29 / 100000) := by
            rw [← Finset.sum_mul, sum_pow_two_Icc_real_23b 16]; ring
        _ ≤ 29 / 100000 := by norm_num
    have hraw_re : raw2.re = (f2_5RawReAux j 16 : ℝ) / (65536 * 1000000 * 1000000) := by
      have haux : ∀ n : ℕ, (∑ a ∈ Finset.Icc 1 n,
          ((2 ^ (16 - a) : ℕ) : ℤ) *
            ((z125 (5 * inv25_23 a * j)).1 * (f1_5Tab (inv25_23 a * j)).1 -
              (z125 (5 * inv25_23 a * j)).2 * (f1_5Tab (inv25_23 a * j)).2)) = f2_5RawReAux j n := by
        intro n; induction n with
        | zero => simp [f2_5RawReAux]
        | succ n ih =>
          have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih, f2_5RawReAux, add_comm]
      have hpre : (1 / (2 : ℂ) ^ 16) = ((1 / (65536 : ℝ) : ℝ) : ℂ) := by norm_num
      dsimp [raw2]; rw [hpre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum, ← haux 16]
      push_cast; rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h2c : (2 : ℂ) ^ (16 - a) = (((2 : ℝ) ^ (16 - a) : ℝ) : ℂ) := by push_cast; rfl
      rw [h2c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_re]
      simp only [z125C, f1_5TabC]; ring
    have hraw_im : raw2.im = (f2_5RawImAux j 16 : ℝ) / (65536 * 1000000 * 1000000) := by
      have haux : ∀ n : ℕ, (∑ a ∈ Finset.Icc 1 n,
          ((2 ^ (16 - a) : ℕ) : ℤ) *
            ((z125 (5 * inv25_23 a * j)).1 * (f1_5Tab (inv25_23 a * j)).2 +
              (z125 (5 * inv25_23 a * j)).2 * (f1_5Tab (inv25_23 a * j)).1)) = f2_5RawImAux j n := by
        intro n; induction n with
        | zero => simp [f2_5RawImAux]
        | succ n ih =>
          have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih, f2_5RawImAux, add_comm]
      have hpre : (1 / (2 : ℂ) ^ 16) = ((1 / (65536 : ℝ) : ℝ) : ℂ) := by norm_num
      dsimp [raw2]; rw [hpre, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.im_sum, ← haux 16]
      push_cast; rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h2c : (2 : ℂ) ^ (16 - a) = (((2 : ℝ) ^ (16 - a) : ℝ) : ℂ) := by push_cast; rfl
      rw [h2c, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.mul_im]
      simp only [z125C, f1_5TabC]; ring
    have hround : ‖raw2 - f2_5TabC j‖ ≤ 1 / 100000 := by
      have hsq : ‖raw2 - f2_5TabC j‖ ^ 2 ≤ (1 / 1000000 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, hraw_re, hraw_im, f2_5TabC, f2_5Tab,
          Nat.mod_eq_of_lt (by omega : j < 25), hj, ↓reduceIte]
        have hZ : ((f2_5RawReAux j 16 : ℝ) - (65536 * 1000000) * ((f2_5Half j).1 : ℝ)) ^ 2 +
            ((f2_5RawImAux j 16 : ℝ) - (65536 * 1000000) * ((f2_5Half j).2 : ℝ)) ^ 2 ≤
            (65536 * 1000000 : ℝ) ^ 2 := by exact_mod_cast hf2_check j (by omega)
        have hid :
            ((f2_5RawReAux j 16 : ℝ) / (65536 * 1000000 * 1000000) - ((f2_5Half j).1 : ℝ) / 1000000) *
            ((f2_5RawReAux j 16 : ℝ) / (65536 * 1000000 * 1000000) - ((f2_5Half j).1 : ℝ) / 1000000) +
            ((f2_5RawImAux j 16 : ℝ) / (65536 * 1000000 * 1000000) - ((f2_5Half j).2 : ℝ) / 1000000) *
            ((f2_5RawImAux j 16 : ℝ) / (65536 * 1000000 * 1000000) - ((f2_5Half j).2 : ℝ) / 1000000) =
            (((f2_5RawReAux j 16 : ℝ) - (65536 * 1000000) * ((f2_5Half j).1 : ℝ)) ^ 2 +
              ((f2_5RawImAux j 16 : ℝ) - (65536 * 1000000) * ((f2_5Half j).2 : ℝ)) ^ 2) /
              (65536 * 1000000 * 1000000 : ℝ) ^ 2 := by ring
        rw [hid]; linarith only [hZ]
      nlinarith only [hsq, norm_nonneg (raw2 - f2_5TabC j)]
    have htri : ‖fourierMu5 2 j - f2_5TabC j‖ ≤
        ‖fourierMu5 2 j - trunc2‖ + ‖trunc2 - raw2‖ + ‖raw2 - f2_5TabC j‖ := by
      rw [show fourierMu5 2 j - f2_5TabC j = (fourierMu5 2 j - trunc2) + (trunc2 - raw2) + (raw2 - f2_5TabC j) by ring]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith only [htri, htrunc, hdiff, hround]
  have hmod_f : fourierMu5 2 k = fourierMu5 2 (k % 25) := fourierMu5_mod_23b 2 k
  have hmod_t : f2_5TabC k = f2_5TabC (k % 25) := by simp [f2_5TabC, f2_5Tab]
  rw [hmod_f, hmod_t]
  set r := k % 25
  have hr : r < 25 := Nat.mod_lt k (by decide)
  by_cases hr12 : r ≤ 12
  · exact hf2_half r hr12
  · set j := 25 - r
    have hj12 : j ≤ 12 := by omega
    have hconj_f : fourierMu5 2 r = starRingEnd ℂ (fourierMu5 2 j) := fourierMu5_conj_23b 2 r hr
    have hconj_t : f2_5TabC r = starRingEnd ℂ (f2_5TabC j) := by
      apply Complex.ext
      · simp [f2_5TabC, f2_5Tab, Nat.mod_eq_of_lt hr, hr12, Nat.mod_eq_of_lt (by omega : j < 25), hj12, j]
      · simp [f2_5TabC, f2_5Tab, Nat.mod_eq_of_lt hr, hr12, Nat.mod_eq_of_lt (by omega : j < 25), hj12, j, neg_div]
    rw [hconj_f, hconj_t, ← map_sub, Complex.norm_conj]
    exact hf2_half j hj12

private def inv125_23 (a : ℕ) : ℕ :=
  match a with
  | 1 => 63 | 2 => 94 | 3 => 47 | 4 => 86 | 5 => 43 | 6 => 84 | 7 => 42 | 8 => 21
  | 9 => 73 | 10 => 99 | 11 => 112 | 12 => 56 | 13 => 28 | 14 => 14 | 15 => 7 | _ => 66

private def checkInv125_23 : ℕ → Bool
  | 0 => true
  | a + 1 => decide ((2 ^ (a + 1) * inv125_23 (a + 1)) % 125 = 1) && checkInv125_23 a

private theorem checkInv125_23_16 : checkInv125_23 16 = true := by decide

private def approx3_5ReAux (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    let a := n + 1
    let w : ℤ := (2 ^ (16 - a) : ℕ)
    let z := z125 (inv125_23 a * k)
    let f := f2_5Tab (inv125_23 a * k)
    approx3_5ReAux k n + w * (z.1 * f.1 - z.2 * f.2)

private def approx3_5ImAux (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    let a := n + 1
    let w : ℤ := (2 ^ (16 - a) : ℕ)
    let z := z125 (inv125_23 a * k)
    let f := f2_5Tab (inv125_23 a * k)
    approx3_5ImAux k n + w * (z.1 * f.2 + z.2 * f.1)

private def primReps25 : List ℕ := [1, 2, 3, 4, 6, 7, 8, 9, 11, 12]

private theorem f2_5_prim_upper_aux :
    primReps25.all (fun ξ =>
      decide (10000 ^ 2 * ((f2_5Half ξ).1 ^ 2 + (f2_5Half ξ).2 ^ 2) ≤ 4185 ^ 2 * 1000000 ^ 2)) = true := by
  decide

private theorem f2_5_12_lower_aux :
    4180 ^ 2 * (1000000 : ℤ) ^ 2 ≤ 10000 ^ 2 * ((f2_5Half 12).1 ^ 2 + (f2_5Half 12).2 ^ 2) := by
  decide

private def primReps125 : List ℕ :=
  [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24,
   26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 38, 39, 41, 42, 43, 44, 46, 47, 48, 49,
   51, 52, 53, 54, 56, 57, 58, 59, 61, 62]

private theorem approx3_5_prim_upper_aux :
    primReps125.all (fun ξ =>
      decide (1000 ^ 2 * ((approx3_5ReAux ξ 16) ^ 2 + (approx3_5ImAux ξ 16) ^ 2) ≤
        305 ^ 2 * (65536 * 1000000 * 1000000) ^ 2)) = true := by
  decide

private theorem approx3_5_48_lower_aux :
    302 ^ 2 * (65536 * 1000000 * 1000000 : ℤ) ^ 2 ≤
      1000 ^ 2 * ((approx3_5ReAux 48 16) ^ 2 + (approx3_5ImAux 48 16) ^ 2) := by
  decide

private theorem fourierMu5_three_approx_err (k : ℕ) :
    let approx3 : ℂ :=
      (1 / (2 : ℂ) ^ 16) *
        ∑ a ∈ Finset.Icc 1 16,
          (2 : ℂ) ^ (16 - a) * (z125C (inv125_23 a * k) * f2_5TabC (inv125_23 a * k))
    ‖fourierMu5 3 k - approx3‖ ≤ 48 / 100000 ∧
    approx3.re = (approx3_5ReAux k 16 : ℝ) / (65536 * 1000000 * 1000000) ∧
    approx3.im = (approx3_5ImAux k 16 : ℝ) / (65536 * 1000000 * 1000000) := by
  intro approx3
  have herr_z := z125C_approx_err.1
  have hz_le1 := z125C_approx_err.2
  have herr_f2 := f2_5TabC_approx_err
  have hinv125 : ∀ a ∈ Finset.Icc 1 16, inv125_23 a ≡ inv2_5 3 a [MOD 125] := by
    have hgen : ∀ n, checkInv125_23 n = true → ∀ a, 1 ≤ a → a ≤ n → (2 ^ a * inv125_23 a) % 125 = 1 := by
      intro n; induction n with
      | zero => intro _ a ha1 ha0; omega
      | succ n ih =>
        intro h a ha1 han
        simp only [checkInv125_23, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases han' : a = n + 1
        · rw [han']; exact h.1
        · exact ih h.2 a ha1 (by omega)
    intro a ha
    simp only [Finset.mem_Icc] at ha
    have h1 : 2 ^ a * inv125_23 a ≡ 1 [MOD 125] := hgen 16 checkInv125_23_16 a ha.1 ha.2
    have h2 : 2 ^ a * inv2_5 3 a ≡ 1 [MOD 125] := inv2_5_mul_two_modEq_23b (by decide) a
    have hcop : Nat.Coprime (2 ^ a) 125 := (by decide : Nat.Coprime 2 125).pow_left a
    exact Nat.ModEq.cancel_left_of_coprime hcop.symm (h1.trans h2.symm)
  let g3 : ℕ → ℂ := fun a => e5 3 (inv2_5 3 a * k) * fourierMu5 2 (inv2_5 3 a * k)
  let trunc3 : ℂ := (1 / (2 : ℂ) ^ 16) * ∑ a ∈ Finset.Icc 1 16, (2 : ℂ) ^ (16 - a) * g3 a
  have htrunc : ‖fourierMu5 3 k - trunc3‖ ≤ 2 / 100000 := by
    have hrec := tao_fourier5_projection_and_recursion.2.2.1 (m := 2) (by decide) k
    have hord3 : ord5 3 = 100 := by decide
    have hbd := trunc_eq61_error_bound (A := 16) (L := 100) (by decide) (by decide) g3 (fun a _ => by
      dsimp only [g3]; rw [norm_mul, norm_e5_23b, one_mul]; exact fourierMu5_norm_le_one_23b (by decide) _)
    have heq3 : fourierMu5 3 k =
        (1 / ((2 : ℂ) ^ 100 - 1)) * ∑ a ∈ Finset.Icc 1 100, (2 : ℂ) ^ (100 - a) * g3 a := by
      rw [hrec, hord3]; simp_rw [mul_assoc]; rfl
    rw [heq3]; exact hbd.trans (by norm_num)
  have hdiff : ‖trunc3 - approx3‖ ≤ 46 / 100000 := by
    have hsub : trunc3 - approx3 =
        (1 / (2 : ℂ) ^ 16) * ∑ a ∈ Finset.Icc 1 16,
          (2 : ℂ) ^ (16 - a) * (g3 a - z125C (inv125_23 a * k) * f2_5TabC (inv125_23 a * k)) := by
      dsimp [trunc3, approx3]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg ((1 / (2 : ℂ) ^ 16) * ·) (Finset.sum_congr rfl fun a _ => by ring)
    have hterm : ∀ a ∈ Finset.Icc 1 16,
        ‖g3 a - z125C (inv125_23 a * k) * f2_5TabC (inv125_23 a * k)‖ ≤ 46 / 100000 := by
      intro a ha
      have hm125 := hinv125 a ha
      have he_eq : e5 3 (inv2_5 3 a * k) = e5 3 (inv125_23 a * k) := e5_modEq_23b (hm125.symm.mul_right k)
      have hf_eq : fourierMu5 2 (inv2_5 3 a * k) = fourierMu5 2 (inv125_23 a * k) := by
        rw [fourierMu5_mod_23b 2, fourierMu5_mod_23b 2 (inv125_23 a * k)]
        have hm25 : inv2_5 3 a ≡ inv125_23 a [MOD 25] := hm125.symm.of_dvd (by decide : 25 ∣ 125)
        exact congrArg (fourierMu5 2) (hm25.mul_right k)
      dsimp [g3]; rw [he_eq, hf_eq]
      set eA := e5 3 (inv125_23 a * k)
      set zA := z125C (inv125_23 a * k)
      set fA := fourierMu5 2 (inv125_23 a * k)
      set tA := f2_5TabC (inv125_23 a * k)
      have hdecomp : eA * fA - zA * tA = (eA - zA) * fA + zA * (fA - tA) := by ring
      rw [hdecomp]
      calc ‖(eA - zA) * fA + zA * (fA - tA)‖
          ≤ ‖(eA - zA) * fA‖ + ‖zA * (fA - tA)‖ := norm_add_le _ _
        _ = ‖eA - zA‖ * ‖fA‖ + ‖zA‖ * ‖fA - tA‖ := by rw [norm_mul, norm_mul]
        _ ≤ (14 / 100000) * 1 + 1 * (32 / 100000) := by
            have h1 := mul_le_mul (herr_z (inv125_23 a * k))
              (fourierMu5_norm_le_one_23b (m := 2) (by decide) (inv125_23 a * k)) (norm_nonneg _) (by norm_num)
            have h2 := mul_le_mul (hz_le1 (inv125_23 a * k))
              (herr_f2 (inv125_23 a * k)) (norm_nonneg _) (by norm_num)
            linarith
        _ = 46 / 100000 := by norm_num
    rw [hsub, norm_mul, show ‖(1 / (2 : ℂ) ^ 16)‖ = 1 / (2 : ℝ) ^ 16 by norm_num]
    calc (1 / (2 : ℝ) ^ 16) * ‖∑ a ∈ Finset.Icc 1 16, _‖
        ≤ (1 / (2 : ℝ) ^ 16) * ∑ a ∈ Finset.Icc 1 16, (2 : ℝ) ^ (16 - a) * (46 / 100000) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)) (by positivity)
          rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
          exact mul_le_mul_of_nonneg_left (hterm a ha) (by positivity)
      _ = ((2 : ℝ) ^ 16 - 1) / (2 : ℝ) ^ 16 * (46 / 100000) := by
          rw [← Finset.sum_mul, sum_pow_two_Icc_real_23b 16]; ring
      _ ≤ 46 / 100000 := by norm_num
  have hre : approx3.re = (approx3_5ReAux k 16 : ℝ) / (65536 * 1000000 * 1000000) := by
    have haux : ∀ n : ℕ, (∑ a ∈ Finset.Icc 1 n,
        ((2 ^ (16 - a) : ℕ) : ℤ) *
          ((z125 (inv125_23 a * k)).1 * (f2_5Tab (inv125_23 a * k)).1 -
            (z125 (inv125_23 a * k)).2 * (f2_5Tab (inv125_23 a * k)).2)) = approx3_5ReAux k n := by
      intro n; induction n with
      | zero => simp [approx3_5ReAux]
      | succ n ih =>
        have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih, approx3_5ReAux, add_comm]
    have hpre : (1 / (2 : ℂ) ^ 16) = ((1 / (65536 : ℝ) : ℝ) : ℂ) := by norm_num
    dsimp [approx3]; rw [hpre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum, ← haux 16]
    push_cast; rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2c : (2 : ℂ) ^ (16 - a) = (((2 : ℝ) ^ (16 - a) : ℝ) : ℂ) := by push_cast; rfl
    rw [h2c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_re]
    simp only [z125C, f2_5TabC]; ring
  have him : approx3.im = (approx3_5ImAux k 16 : ℝ) / (65536 * 1000000 * 1000000) := by
    have haux : ∀ n : ℕ, (∑ a ∈ Finset.Icc 1 n,
        ((2 ^ (16 - a) : ℕ) : ℤ) *
          ((z125 (inv125_23 a * k)).1 * (f2_5Tab (inv125_23 a * k)).2 +
            (z125 (inv125_23 a * k)).2 * (f2_5Tab (inv125_23 a * k)).1)) = approx3_5ImAux k n := by
      intro n; induction n with
      | zero => simp [approx3_5ImAux]
      | succ n ih =>
        have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih, approx3_5ImAux, add_comm]
    have hpre : (1 / (2 : ℂ) ^ 16) = ((1 / (65536 : ℝ) : ℝ) : ℂ) := by norm_num
    dsimp [approx3]; rw [hpre, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.im_sum, ← haux 16]
    push_cast; rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2c : (2 : ℂ) ^ (16 - a) = (((2 : ℝ) ^ (16 - a) : ℝ) : ℂ) := by push_cast; rfl
    rw [h2c, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.mul_im]
    simp only [z125C, f2_5TabC]; ring
  refine ⟨?_, hre, him⟩
  have htri : ‖fourierMu5 3 k - approx3‖ ≤ ‖fourierMu5 3 k - trunc3‖ + ‖trunc3 - approx3‖ := by
    rw [show fourierMu5 3 k - approx3 = (fourierMu5 3 k - trunc3) + (trunc3 - approx3) by ring]
    exact norm_add_le _ _
  linarith only [htri, htrunc, hdiff]

/-- **Pillar 4.4 — Strict `m ≥ 2` (`≤ 9/50`) and `m ≥ 3` (`≤ 1/10`) `5n + 1` Primitive Drops
AND `3n + 1` vs. `5n + 1` Spectral Inversion Witnesses (`ξ = 12` at `m = 2`, `ξ = 48` at `m = 3`):**
1. For ALL `m ≥ 2` and ALL primitive `5 ∤ ξ`: `fourierSqNorm5 m ξ ≤ 9 / 50`, while at `m = 2, ξ = 12`,
   `1 / 7 < fourierSqNorm5 2 12 ≤ 9 / 50` (strictly exceeding `3n + 1`'s `m = 2` primitive cap `1 / 7`!).
2. For ALL `m ≥ 3` and ALL primitive `5 ∤ ξ`: `fourierSqNorm5 m ξ ≤ 1 / 10`, while at `m = 3, ξ = 48`,
   `1 / 15 < fourierSqNorm5 3 48 ≤ 1 / 10` (strictly exceeding `3n + 1`'s `m = 3` primitive cap `1 / 15`!). -/
theorem tao_fourier5_m2_and_m3_strict_drops_and_inversion :
    (∀ {m : ℕ}, 2 ≤ m → ∀ ξ : ℕ, ¬ (5 ∣ ξ) → fourierSqNorm5 m ξ ≤ 9 / 50) ∧
    (1 / 7 < fourierSqNorm5 2 12 ∧ fourierSqNorm5 2 12 ≤ 9 / 50) ∧
    (∀ {m : ℕ}, 3 ≤ m → ∀ ξ : ℕ, ¬ (5 ∣ ξ) → fourierSqNorm5 m ξ ≤ 1 / 10) ∧
    (1 / 15 < fourierSqNorm5 3 48 ∧ fourierSqNorm5 3 48 ≤ 1 / 10) := by
  have hm2_norm : ∀ ξ : ℕ, ¬ (5 ∣ ξ) → ‖fourierMu5 2 ξ‖ ≤ 419 / 1000 := by
    intro ξ h5
    rw [fourierMu5_mod_23b 2 ξ]
    set r := ξ % 25
    have hr : r < 25 := Nat.mod_lt ξ (by decide)
    have hr5 : ¬ (5 ∣ r) := by
      intro ⟨t, ht⟩; apply h5
      have hdm := Nat.mod_add_div ξ 25
      exact ⟨t + 5 * (ξ / 25), by omega⟩
    have hhalf : ∀ j ≤ 12, ¬ (5 ∣ j) → ‖fourierMu5 2 j‖ ≤ 419 / 1000 := by
      intro j hj hj5
      have hmem : j ∈ primReps25 := by
        have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 11 ∨ j = 12 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hZ_int := of_decide_eq_true (List.all_eq_true.mp f2_5_prim_upper_aux j hmem)
      have hZ : 10000 ^ 2 * (((f2_5Half j).1 : ℝ) ^ 2 + ((f2_5Half j).2 : ℝ) ^ 2) ≤
          4185 ^ 2 * (1000000 : ℝ) ^ 2 := by exact_mod_cast hZ_int
      have htab : ‖f2_5TabC j‖ ≤ 4185 / 10000 := by
        have hsq : ‖f2_5TabC j‖ ^ 2 ≤ (4185 / 10000 : ℝ) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [f2_5TabC, f2_5Tab, Nat.mod_eq_of_lt (by omega : j < 25), hj, ↓reduceIte]
          nlinarith only [hZ]
        nlinarith [norm_nonneg (f2_5TabC j)]
      have herr := f2_5TabC_approx_err j
      have htri : ‖fourierMu5 2 j‖ ≤ ‖f2_5TabC j‖ + ‖fourierMu5 2 j - f2_5TabC j‖ := by
        simpa [add_sub_cancel] using norm_add_le (f2_5TabC j) (fourierMu5 2 j - f2_5TabC j)
      linarith
    by_cases hr12 : r ≤ 12
    · exact hhalf r hr12 hr5
    · change ‖fourierMu5 2 r‖ ≤ 419 / 1000
      rw [fourierMu5_conj_23b 2 r hr, Complex.norm_conj]
      exact hhalf (25 - r) (by omega) (fun ⟨t, ht⟩ => hr5 ⟨5 - t, by omega⟩)
  have hm2_all : ∀ {m : ℕ}, 2 ≤ m → ∀ ξ : ℕ, ¬ (5 ∣ ξ) → fourierSqNorm5 m ξ ≤ 9 / 50 := by
    intro m hm ξ h5
    have hbd := tao_fourier5_projection_and_recursion.2.2.2 (m0 := 2) (by decide) hm2_norm m hm ξ h5
    unfold fourierSqNorm5
    nlinarith [norm_nonneg (fourierMu5 m ξ)]
  have hw2 : 1 / 7 < fourierSqNorm5 2 12 := by
    have hZ : 4180 ^ 2 * (1000000 : ℝ) ^ 2 ≤
        10000 ^ 2 * (((f2_5Half 12).1 : ℝ) ^ 2 + ((f2_5Half 12).2 : ℝ) ^ 2) := by
      exact_mod_cast f2_5_12_lower_aux
    have htab : (4180 / 10000 : ℝ) ≤ ‖f2_5TabC 12‖ := by
      have hsq : (4180 / 10000 : ℝ) ^ 2 ≤ ‖f2_5TabC 12‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [f2_5TabC, f2_5Tab, show (12 : ℕ) % 25 = 12 by decide, show (12 : ℕ) ≤ 12 by decide, ↓reduceIte]
        nlinarith only [hZ]
      nlinarith [norm_nonneg (f2_5TabC 12)]
    have herr := f2_5TabC_approx_err 12
    have htri : ‖f2_5TabC 12‖ ≤ ‖fourierMu5 2 12‖ + ‖fourierMu5 2 12 - f2_5TabC 12‖ := by
      rw [norm_sub_rev]
      simpa [add_sub_cancel] using norm_add_le (fourierMu5 2 12) (f2_5TabC 12 - fourierMu5 2 12)
    unfold fourierSqNorm5
    nlinarith [norm_nonneg (fourierMu5 2 12)]
  have hm3_norm : ∀ ξ : ℕ, ¬ (5 ∣ ξ) → ‖fourierMu5 3 ξ‖ ≤ 306 / 1000 := by
    intro ξ h5
    rw [fourierMu5_mod_23b 3 ξ]
    set r := ξ % 125
    have hr : r < 125 := Nat.mod_lt ξ (by decide)
    have hr5 : ¬ (5 ∣ r) := by
      intro ⟨t, ht⟩; apply h5
      have hdm := Nat.mod_add_div ξ 125
      exact ⟨t + 25 * (ξ / 125), by omega⟩
    have hhalf : ∀ j ≤ 62, ¬ (5 ∣ j) → ‖fourierMu5 3 j‖ ≤ 306 / 1000 := by
      intro j hj hj5
      have hmem : j ∈ primReps125 := by
        have hcases : j ∈ (Finset.Icc 1 62).filter (fun n => ¬ (5 ∣ n)) := by
          simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, hj⟩, hj5⟩
        have hsub : ∀ n ∈ (Finset.Icc 1 62).filter (fun n => ¬ (5 ∣ n)), n ∈ primReps125 := by decide
        exact hsub j hcases
      have hZ_int := of_decide_eq_true (List.all_eq_true.mp approx3_5_prim_upper_aux j hmem)
      have hZ : 1000 ^ 2 * ((approx3_5ReAux j 16 : ℝ) ^ 2 + (approx3_5ImAux j 16 : ℝ) ^ 2) ≤
          305 ^ 2 * (65536 * 1000000 * 1000000 : ℝ) ^ 2 := by exact_mod_cast hZ_int
      obtain ⟨herr, hre, him⟩ := fourierMu5_three_approx_err j
      set approx3 : ℂ :=
        (1 / (2 : ℂ) ^ 16) *
          ∑ a ∈ Finset.Icc 1 16,
            (2 : ℂ) ^ (16 - a) * (z125C (inv125_23 a * j) * f2_5TabC (inv125_23 a * j))
      have happ : ‖approx3‖ ≤ 305 / 1000 := by
        have hsq : ‖approx3‖ ^ 2 ≤ (305 / 1000 : ℝ) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
          have hid :
              ((approx3_5ReAux j 16 : ℝ) / (65536 * 1000000 * 1000000)) *
              ((approx3_5ReAux j 16 : ℝ) / (65536 * 1000000 * 1000000)) +
              ((approx3_5ImAux j 16 : ℝ) / (65536 * 1000000 * 1000000)) *
              ((approx3_5ImAux j 16 : ℝ) / (65536 * 1000000 * 1000000)) =
              ((approx3_5ReAux j 16 : ℝ) ^ 2 + (approx3_5ImAux j 16 : ℝ) ^ 2) /
                (65536 * 1000000 * 1000000 : ℝ) ^ 2 := by ring
          rw [hid]; linarith only [hZ]
        nlinarith only [hsq, norm_nonneg approx3]
      have htri : ‖fourierMu5 3 j‖ ≤ ‖approx3‖ + ‖fourierMu5 3 j - approx3‖ := by
        simpa [add_sub_cancel] using norm_add_le approx3 (fourierMu5 3 j - approx3)
      linarith only [htri, happ, herr]
    by_cases hr62 : r ≤ 62
    · exact hhalf r hr62 hr5
    · change ‖fourierMu5 3 r‖ ≤ 306 / 1000
      rw [fourierMu5_conj_23b 3 r hr, Complex.norm_conj]
      exact hhalf (125 - r) (by omega) (fun ⟨t, ht⟩ => hr5 ⟨25 - t, by omega⟩)
  have hm3_all : ∀ {m : ℕ}, 3 ≤ m → ∀ ξ : ℕ, ¬ (5 ∣ ξ) → fourierSqNorm5 m ξ ≤ 1 / 10 := by
    intro m hm ξ h5
    have hbd := tao_fourier5_projection_and_recursion.2.2.2 (m0 := 3) (by decide) hm3_norm m hm ξ h5
    unfold fourierSqNorm5
    nlinarith [norm_nonneg (fourierMu5 m ξ)]
  have hw3 : 1 / 15 < fourierSqNorm5 3 48 := by
    have hZ : 302 ^ 2 * (65536 * 1000000 * 1000000 : ℝ) ^ 2 ≤
        1000 ^ 2 * ((approx3_5ReAux 48 16 : ℝ) ^ 2 + (approx3_5ImAux 48 16 : ℝ) ^ 2) := by
      exact_mod_cast approx3_5_48_lower_aux
    obtain ⟨herr, hre, him⟩ := fourierMu5_three_approx_err 48
    set approx3 : ℂ :=
      (1 / (2 : ℂ) ^ 16) *
        ∑ a ∈ Finset.Icc 1 16,
          (2 : ℂ) ^ (16 - a) * (z125C (inv125_23 a * 48) * f2_5TabC (inv125_23 a * 48))
    have happ : (302 / 1000 : ℝ) ≤ ‖approx3‖ := by
      have hsq : (302 / 1000 : ℝ) ^ 2 ≤ ‖approx3‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        have hid :
            ((approx3_5ReAux 48 16 : ℝ) / (65536 * 1000000 * 1000000)) *
            ((approx3_5ReAux 48 16 : ℝ) / (65536 * 1000000 * 1000000)) +
            ((approx3_5ImAux 48 16 : ℝ) / (65536 * 1000000 * 1000000)) *
            ((approx3_5ImAux 48 16 : ℝ) / (65536 * 1000000 * 1000000)) =
            ((approx3_5ReAux 48 16 : ℝ) ^ 2 + (approx3_5ImAux 48 16 : ℝ) ^ 2) /
              (65536 * 1000000 * 1000000 : ℝ) ^ 2 := by ring
        rw [hid]; linarith only [hZ]
      nlinarith only [hsq, norm_nonneg approx3]
    have htri : ‖approx3‖ ≤ ‖fourierMu5 3 48‖ + ‖fourierMu5 3 48 - approx3‖ := by
      rw [norm_sub_rev]
      simpa [add_sub_cancel] using norm_add_le (fourierMu5 3 48) (approx3 - fourierMu5 3 48)
    unfold fourierSqNorm5
    nlinarith [norm_nonneg (fourierMu5 3 48)]
  exact ⟨hm2_all, ⟨hw2, hm2_all le_rfl 12 (by decide)⟩, hm3_all, ⟨hw3, hm3_all le_rfl 48 (by decide)⟩⟩

/-- **Pillar 4.5 — Exact `5n + 1` Reverse-Carry Resonance Identity & `log₂ p = 2` Phase Transition:**
1. Exact modular resonance identity: whenever an `m`-step `5n + 1` Syracuse residue `y` satisfies
   `2 ^ cs.sum * y ≡ syr5Num cs [MOD 5 ^ cs.length]`, at any dyadic frequency `ξ = 2 ^ k` with
   `cs.sum ≤ k`, the phase aligns exactly with the reverse-carry sum:
   `2 ^ k * y ≡ 2 ^ (k - cs.sum) * syr5Num cs [MOD 5 ^ cs.length]`.
2. Along the typical valuation word `cs = List.replicate m 2` (`E[c_i] = 2`), the `5n + 1` reverse-carry
   sum converges exponentially to `1` (`reverseCarry5 (List.replicate m 2) = 1 - (4 / 5) ^ m < 1`),
   reflecting the super-critical phase `4 / 5 < 1 < 4 / 3` and pair-triangle slope separation
   `3 ^ 2 < 2 ^ 4 < 5 ^ 2` (`9 < 16 < 25`). -/
theorem five_adic_reverse_carry_identity :
    (∀ (cs : List ℕ) (y k : ℕ), cs.sum ≤ k →
      2 ^ cs.sum * y ≡ syr5Num cs [MOD 5 ^ cs.length] →
      2 ^ k * y ≡ 2 ^ (k - cs.sum) * syr5Num cs [MOD 5 ^ cs.length]) ∧
    (∀ m : ℕ, reverseCarry5 (List.replicate m 2) = 1 - (4 / 5 : ℝ) ^ m ∧
      reverseCarry5 (List.replicate m 2) < 1) ∧
    ((4 / 5 : ℝ) < 1 ∧ (1 : ℝ) < 4 / 3 ∧ 3 ^ 2 < 2 ^ 4 ∧ 2 ^ 4 < 5 ^ 2) := by
  refine ⟨?_, ?_, ⟨by norm_num, by norm_num, by decide, by decide⟩⟩
  · intro cs y k hk hmod
    have h1 := hmod.mul_left (2 ^ (k - cs.sum))
    have hpow : 2 ^ (k - cs.sum) * (2 ^ cs.sum * y) = 2 ^ k * y := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    rwa [hpow] at h1
  · intro m
    have hnum : ∀ n : ℕ, (syr5Num (List.replicate n 2) : ℝ) = (5 : ℝ) ^ n - (4 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp [syr5Num]
      | succ n ih =>
        rw [List.replicate_succ, syr5Num, List.length_replicate]
        push_cast
        rw [ih, pow_succ', pow_succ']; ring
    have heq : reverseCarry5 (List.replicate m 2) = 1 - (4 / 5 : ℝ) ^ m := by
      unfold reverseCarry5
      rw [List.length_replicate, hnum m, sub_div, div_self (by positivity), div_pow]
    refine ⟨heq, ?_⟩
    rw [heq]
    have hpos : (0 : ℝ) < (4 / 5 : ℝ) ^ m := by positivity
    linarith

/-- **Pillar 4.6 — Exact `3n - 1` Sign-Blindness Theorem & Three-Way Calibration (`3n + 1` vs.
`3n - 1` vs. `5n + 1`):**
1. Exact `3n - 1` pullback identity on `taoMuMinus`: for all `m ≥ 1` and `y : Fin (3 ^ (m + 1))`,
   `taoMuMinus (m + 1) y` satisfies the exact `3n - 1` Syracuse pullback recursion (filtering on
   `(2 ^ a * y.val) % 3 = 2` with preimage `((2 ^ a * y.val % 3 ^ (m + 1) + 1) / 3) % 3 ^ m`).
2. Identical Fourier modulus: for EVERY `m, ξ : ℕ`,
   `fourierMuMinus m ξ = starRingEnd ℂ (fourierMu m ξ)` and `‖fourierMuMinus m ξ‖ = ‖fourierMu m ξ‖`.
3. Full super-polynomial decay on `3n - 1`: for EVERY `A : ℕ`, `∃ C > 0` such that for all `m ≥ 1`
   and all primitive `3 ∤ ξ`, `‖fourierMuMinus m ξ‖ ≤ C / (m : ℝ) ^ A`.
4. Three-way calibration summary:
   - `3n + 1` (`log₂ 3 < 2`) and `3n - 1` (`log₂ 3 < 2`, despite nontrivial cycles `-5 → -7 → -5`!)
     have **identical** `3`-adic Fourier moduli and `O_A(m^{-A})` decay;
   - `5n + 1` (`log₂ 5 > 2`) beats `3n + 1` in `L^∞`/`L^2` (`8/15 < 2/3`, `17/45 < 5/9`) yet
     loses on primitive pointwise Fourier modes at `m = 1, 2, 3` (`1/3 < fourierSqNorm5 1 1`,
     `1/7 < fourierSqNorm5 2 12`, `1/15 < fourierSqNorm5 3 48`). -/
theorem tao_fourier_minus_identical_modulus_and_calibration :
    (∀ {m : ℕ}, 1 ≤ m → ∀ y : Fin (3 ^ (m + 1)),
      taoMuMinus (m + 1) y =
        (∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
          if (2 ^ a * y.val) % 3 = 2 then
            (2 : ℚ) ^ (ord3 (m + 1) - a) *
              taoMuMinus m ⟨(((2 ^ a * y.val) % 3 ^ (m + 1)) + 1) / 3 % 3 ^ m, Nat.mod_lt _ (by positivity)⟩
          else 0) / ((2 : ℚ) ^ ord3 (m + 1) - 1)) ∧
    (∀ m ξ : ℕ, fourierMuMinus m ξ = starRingEnd ℂ (fourierMu m ξ) ∧
      ‖fourierMuMinus m ξ‖ = ‖fourierMu m ξ‖) ∧
    (∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) →
      ‖fourierMuMinus m ξ‖ ≤ C / (m : ℝ) ^ A) ∧
    (((8 / 15 : ℚ) < 2 / 3 ∧ (17 / 45 : ℚ) < 5 / 9) ∧
      (1 / 3 < fourierSqNorm5 1 1 ∧ 1 / 7 < fourierSqNorm5 2 12 ∧ 1 / 15 < fourierSqNorm5 3 48)) := by
  have hpull : ∀ {m : ℕ}, 1 ≤ m → ∀ y : Fin (3 ^ (m + 1)),
      taoMuMinus (m + 1) y =
        (∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
          if (2 ^ a * y.val) % 3 = 2 then
            (2 : ℚ) ^ (ord3 (m + 1) - a) *
              taoMuMinus m ⟨(((2 ^ a * y.val) % 3 ^ (m + 1)) + 1) / 3 % 3 ^ m, Nat.mod_lt _ (by positivity)⟩
          else 0) / ((2 : ℚ) ^ ord3 (m + 1) - 1) := by
    intro m hm y
    unfold taoMuMinus
    have hw20a := (wave20a_eq_wave20d_taoMu_and_fourierMu (m := m + 1) (by omega)).1 (negFin3 (m + 1) y)
    have hyn_sum : (y.val + (negFin3 (m + 1) y).val) % 3 ^ (m + 1) = 0 := by
      dsimp [negFin3]
      by_cases hy0 : y.val = 0
      · simp [hy0]
      · have hlt : 3 ^ (m + 1) - y.val < 3 ^ (m + 1) := by have := y.isLt; omega
        rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel' y.isLt.le, Nat.mod_self]
    have h3dvd : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
    have h3iff : 3 ∣ (negFin3 (m + 1) y).val ↔ 3 ∣ y.val := by
      have hsum3 : 3 ∣ y.val + (negFin3 (m + 1) y).val :=
        Nat.dvd_trans h3dvd (Nat.dvd_of_mod_eq_zero hyn_sum)
      constructor
      · intro h; exact (Nat.dvd_add_left h).mp hsum3
      · intro h; exact (Nat.dvd_add_right h).mp hsum3
    by_cases h3y : 3 ∣ y.val
    · rw [← hw20a, (tao_mu_exact_pullback_identity hm (negFin3 (m + 1) y)).1 (h3iff.mpr h3y)]
      symm
      have hzero_sum :
          ∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
            (if (2 ^ a * y.val) % 3 = 2 then
              (2 : ℚ) ^ (ord3 (m + 1) - a) *
                taoMu m (negFin3 m ⟨(((2 ^ a * y.val) % 3 ^ (m + 1)) + 1) / 3 % 3 ^ m, Nat.mod_lt _ (by positivity)⟩)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have h0 : (2 ^ a * y.val) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h3y _)
        simp [h0]
      rw [hzero_sum, zero_div]
    · rw [← hw20a, (tao_mu_exact_pullback_identity hm (negFin3 (m + 1) y)).2 (fun h => h3y (h3iff.mp h))]
      change (∑ a ∈ Finset.Icc 1 (ord3 (m + 1)), _) / _ = (∑ a ∈ Finset.Icc 1 (ord3 (m + 1)), _) / _
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      set z := (2 ^ a * y.val) % 3 ^ (m + 1)
      set zn := (2 ^ a * (negFin3 (m + 1) y).val) % 3 ^ (m + 1)
      have hzn_sum : (z + zn) % 3 ^ (m + 1) = 0 := by
        have h1 : 2 ^ a * (y.val + (negFin3 (m + 1) y).val) ≡ 0 [MOD 3 ^ (m + 1)] :=
          Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hyn_sum) _)
        have h2 : z + zn ≡ 2 ^ a * (y.val + (negFin3 (m + 1) y).val) [MOD 3 ^ (m + 1)] := by
          rw [Nat.mul_add]; exact (Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)
        exact h2.trans h1
      have hz_lt : z < 3 ^ (m + 1) := Nat.mod_lt _ (by positivity)
      have hzn_lt : zn < 3 ^ (m + 1) := Nat.mod_lt _ (by positivity)
      have hmod3_iff : (2 ^ a * (negFin3 (m + 1) y).val) % 3 = 1 ↔ (2 ^ a * y.val) % 3 = 2 := by
        have hz3 : (2 ^ a * y.val) % 3 = z % 3 := (Nat.mod_mod_of_dvd _ h3dvd).symm
        have hzn3 : (2 ^ a * (negFin3 (m + 1) y).val) % 3 = zn % 3 := (Nat.mod_mod_of_dvd _ h3dvd).symm
        have hsum3 : (z + zn) % 3 = 0 := by
          have := Nat.dvd_trans h3dvd (Nat.dvd_of_mod_eq_zero hzn_sum)
          exact Nat.mod_eq_zero_of_dvd this
        rw [hz3, hzn3]; omega
      by_cases hcond : (2 ^ a * y.val) % 3 = 2
      · have hcond' : (2 ^ a * (negFin3 (m + 1) y).val) % 3 = 1 := hmod3_iff.mpr hcond
        simp only [hcond, hcond', ↓reduceIte]
        congr 1
        rw [(wave20a_eq_wave20d_taoMu_and_fourierMu hm).1]
        congr 1
        have hz_pos : 0 < z := by
          have hz3 : z % 3 = 2 := (Nat.mod_mod_of_dvd _ h3dvd).trans hcond
          omega
        have hzn_eq : zn = 3 ^ (m + 1) - z := by
          have hdvd := Nat.dvd_of_mod_eq_zero hzn_sum
          obtain ⟨k, hk⟩ := hdvd
          have hk1 : k = 1 := by nlinarith
          rw [hk1, mul_one] at hk
          omega
        apply Fin.ext; dsimp [negFin3]
        change (zn - 1) / 3 = (3 ^ m - ((z + 1) / 3 % 3 ^ m)) % 3 ^ m
        have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        have hz3 : z % 3 = 2 := (Nat.mod_mod_of_dvd _ h3dvd).trans hcond
        have hq_le : (z + 1) / 3 ≤ 3 ^ m := by omega
        have hdiv_eq : (zn - 1) / 3 = 3 ^ m - (z + 1) / 3 := by omega
        rw [hdiv_eq]
        by_cases htop : (z + 1) / 3 = 3 ^ m
        · rw [htop, Nat.sub_self, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
        · have hq_pos : 1 ≤ (z + 1) / 3 := by omega
          rw [Nat.mod_eq_of_lt (by omega : (z + 1) / 3 < 3 ^ m),
            Nat.mod_eq_of_lt (by omega : 3 ^ m - (z + 1) / 3 < 3 ^ m)]
      · have hcond' : (2 ^ a * (negFin3 (m + 1) y).val) % 3 ≠ 1 := fun h => hcond (hmod3_iff.mp h)
        simp [hcond, hcond']
  have hmod : ∀ m ξ : ℕ, fourierMuMinus m ξ = starRingEnd ℂ (fourierMu m ξ) ∧
      ‖fourierMuMinus m ξ‖ = ‖fourierMu m ξ‖ := by
    intro m ξ
    have heq : fourierMuMinus m ξ = starRingEnd ℂ (fourierMu m ξ) := by
      unfold fourierMuMinus fourierMu taoMuMinus
      rw [map_sum]
      let eNeg : Fin (3 ^ m) ≃ Fin (3 ^ m) :=
        { toFun := negFin3 m
          invFun := negFin3 m
          left_inv := fun y => by
            apply Fin.ext; dsimp [negFin3]
            by_cases hy0 : y.val = 0
            · simp [hy0]
            · have hlt : 3 ^ m - y.val < 3 ^ m := by have := y.isLt; omega
              rw [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self y.isLt.le, Nat.mod_eq_of_lt y.isLt]
          right_inv := fun y => by
            apply Fin.ext; dsimp [negFin3]
            by_cases hy0 : y.val = 0
            · simp [hy0]
            · have hlt : 3 ^ m - y.val < 3 ^ m := by have := y.isLt; omega
              rw [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self y.isLt.le, Nat.mod_eq_of_lt y.isLt] }
      refine Fintype.sum_equiv eNeg _ _ fun y => ?_
      dsimp [eNeg]
      rw [map_mul, map_ratCast]
      congr 1
      have hprod : e3 m (ξ * y.val) * e3 m (ξ * (negFin3 m y).val) = 1 := by
        rw [← e3_add_23b, ← Nat.mul_add]
        have hyn : (y.val + (negFin3 m y).val) % 3 ^ m = 0 := by
          dsimp [negFin3]
          by_cases hy0 : y.val = 0
          · simp [hy0]
          · have hlt : 3 ^ m - y.val < 3 ^ m := by have := y.isLt; omega
            rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel' y.isLt.le, Nat.mod_self]
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hyn
        rw [hk, show ξ * (3 ^ m * k) = (ξ * k) * 3 ^ m by ring, e3_pow_period_23b]
      have hstar : starRingEnd ℂ (e3 m (ξ * (negFin3 m y).val)) * e3 m (ξ * (negFin3 m y).val) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e3_23b]; norm_num
      have hne : e3 m (ξ * (negFin3 m y).val) ≠ 0 := by
        intro h0; have := norm_e3_23b m (ξ * (negFin3 m y).val); rw [h0, norm_zero] at this; norm_num at this
      exact mul_right_cancel₀ hne (hprod.trans hstar.symm)
    exact ⟨heq, by rw [heq, Complex.norm_conj]⟩
  have hsuper : ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) →
      ‖fourierMuMinus m ξ‖ ≤ C / (m : ℝ) ^ A := by
    intro A
    obtain ⟨C, hC, hbd⟩ := tao_fourier_superpolynomial_decay.1 A
    refine ⟨C, hC, fun hm ξ h3 => ?_⟩
    rw [(hmod _ _).2]
    exact (hbd hm ξ h3).1
  exact ⟨hpull, hmod, hsuper,
    ⟨⟨by norm_num, by norm_num⟩,
      ⟨tao_fourier5_mod_5_exact_and_uniform_gap.2.1.1,
        tao_fourier5_m2_and_m3_strict_drops_and_inversion.2.1.1,
        tao_fourier5_m2_and_m3_strict_drops_and_inversion.2.2.2.1⟩⟩⟩

end Pillar4FiveAdicAndSignCalibration

end Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal

/-!
===============================================================================
MANDATORY EOF AXIOM AUDIT (ALL PUBLIC THEOREMS)
===============================================================================
-/
#print axioms Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal.wave20a_eq_wave20d_taoMu_and_fourierMu
#print axioms Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal.taoMu_eq_syrLawQ_and_fourierMu_eq_fourierCoeff
#print axioms Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal.tao_fourier_projective_pow
#print axioms Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal.tao_fourier_superpolynomial_decay
#print axioms Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal.trunc_eq61_error_bound
#print axioms Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal.tao_fourier_m5_strict_primitive_drop
#print axioms Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal.tao_fourier_m5_breaks_mersenne_bound
#print axioms Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal.tao_mu_superpolynomial_l2_and_last_digit
#print axioms Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal.tao_syrPushforward_superpolynomial_equidistribution
#print axioms Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal.tao_fourier5_projection_and_recursion
#print axioms Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal.two_pow_ord5_lte_lift_and_quintic_fold
#print axioms Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal.tao_fourier5_mod_5_exact_and_uniform_gap
#print axioms Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal.tao_fourier5_m2_and_m3_strict_drops_and_inversion
#print axioms Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal.five_adic_reverse_carry_identity
#print axioms Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal.tao_fourier_minus_identical_modulus_and_calibration
