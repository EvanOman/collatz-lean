import Collatz.Theory.SyracuseAndCircuits
import Collatz.Wave259.UnconditionalLinearL2AndSubPowerNatDensity

/-!
# Wave 262 — True-`G_∞` `SOL` `3`-Adic Haar Projection, Exact Zero-Resonance & Indicator Tilt,
# Zero-Phase Parseval Rajchman, Exact `2`-Adic Bit-Run Equivalence, Supercritical Diagonal Identity,
# & Exact Single/Double-Epoch `2`-Adic Shadow Repulsion on `Collatz.Theory.syrIter`

This standalone module (`Collatz.Wave262.SOL3AdicProjectionAndBitRunShadowRepulsion`) formalizes
100% unconditionally (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms,
zero floating-point grid bins, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only):

1. **Pillar 1 — True-`G_∞` `SOL` `3`-Adic Haar Projection, Zero-Resonance, Indicator Tilt, & `L = 2` Flatness:**
   - `theorem_sol_3adic_nondivisibility`: for any nonzero binary walk `w : Fin L → Bool` (`1 ≤ |w|`),
     `¬ (3 ∣ solE L w)`.
   - `theorem_sol_3adic_haar_projection_diagonalizes`: exact 6-line algebraic diagonalization identity
     `(solHaarProj L u k φ v) (k - 1 + r) = v (k - 1) * solBlockOp L u φ (solBasisVec (k - 1)) (k - 1 + r)`
     for every `v : ℤ → ℂ`, `k ≥ 1`, `r ∈ {1, ..., L}`, `φ : ℝ`, `u : ℂ`.
   - `theorem_sol_fejer_sum_exact_zero_resonance`: for all `L ≥ 1`, `W ≥ 1`, `1 ≤ M ≤ 2^L`, `α : ℝ`,
     `(2^L)⁻¹ * ∑ r ∈ range (2^L), solFejerTot W M (α + r / 2^L) = W / M` identically.
   - `theorem_sol_indicator_tilt_inverse_expectation`: for all `L ≥ 1`, `W ≥ 1`, `C₀ : ℕ`, `δ ∈ (0, 1)`, `α : ℝ`,
     `(2^L)⁻¹ * ∑ r ∈ range (2^L), (solIndicatorTilt L W C₀ δ (α + r / 2^L))⁻¹ ≤ 1 + (δ / (1 - δ)) * ((2*C₀ + 1)*(W + 1) / 2^L)`.
   - `theorem_sol_L2_exact_flatness_witness`: at `L = 2, u = 1`, on `v(s) = I^s`,
     `∑ j ∈ Ico j₀ (j₀ + 4), ‖solBlockOp 2 1 (r / 4) v j‖^2 = 4 * ∑ j ∈ Ico j₀ (j₀ + 4), ‖v j‖^2`
     identically for all `r ∈ {0, 1, 2, 3}` and all `j₀ ≥ 1`.

2. **Pillar 2 — Zero-Phase Unconditional Parseval Rajchman & Exact `2`-Adic Bit-Run Equivalence:**
   - `theorem_zero_phase_rajchman_from_parseval`: using ONLY `theorem_unconditional_pairExcess_bddAbove`
     (single-orbit Parseval energy `E_m ≤ E_sup`) and Cauchy–Schwarz along `2^{-S} ξ mod 3^{m-K}`
     (zero phase cancellation), proves `∃ C > 0, ∀ m ≥ 2, ∀ ξ : ZMod (3^m), ¬ (3 ∣ ξ.val) → ‖syrHatBiased 3 (1/2) m ξ‖ ≤ C / m^(1/4)`.
   - `theorem_exact_2adic_bitrun_equivalence`: exact iff arithmetic equivalence linking quiet states
     `(|v(M, S)| < 3^M / (2 d) ∧ 2^R ∣ v(M, S))` of `2^{-S} mod_sym 3^M` to
     `2 d * |k_{M, S+R} * 3^M + 1| < 2^S * 3^M` where `k_{M, S+R} ≡ -3^{-M} (mod 2^{S+R})`.

3. **Pillar 3 — Supercritical Diagonal Identity & Exact `2`-Adic Shadow Repulsion on `Collatz.Theory.syrIter`:**
   - `theorem_supercritical_diagonal_sum_identity`: exact identity
     `∑' A : ℕ, superDiagSlice q s r t A = q^(t - r) * superAlpha q s ^ r` for all odd `q ≥ 3`,
     real `s > (q + 1) / 2`, and `r ≤ t`.
   - `theorem_2adic_single_epoch_shadow_repulsion`: directly on frozen `Collatz.Theory.syrIter`,
     if a positive odd integer `x₀ ≥ 1` executes `m ≥ 1` consecutive full periods of a low-`ā` periodic
     word `w` (`2^{S_P} < 3^P`, `D = 3^P - 2^{S_P}`), then `2^{m S_P} ∣ (D * x₀ + syrOffset w)` and
     `2^{m S_P} ≤ D * x₀ + syrOffset w` (plus logarithmic ceiling `theorem_2adic_single_epoch_shadow_log_bound`).
   - `theorem_2adic_double_epoch_reset_congruence`: exact double-epoch reset divisibility
     `2^{m₂ S_P + B} ∣ (3^{m₁ P + R} * q + Δ_reset)` directly on frozen `Collatz.Theory.syrIter`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

namespace Collatz.Wave262.SOL3AdicProjectionAndBitRunShadowRepulsion

open scoped BigOperators
open Classical
open Collatz.Theory
open Collatz.Wave246.QAdicSyracuseESC
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
open Collatz.Wave251.AllRealMultifractalAndUniversalRajchman (eQ syrHat)
open Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
open Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay
open Collatz.Wave256.DivergentCantorConcentrationAndTSFCConcavity
open Collatz.Wave257.GoldieRenewalWeakL2AndCarryMarkov
open Collatz.Wave259.UnconditionalLinearL2AndSubPowerNatDensity

/-! ============================================================================================
## SHARED COMPLEX CHARACTER & ROOTS-OF-UNITY HELPERS
============================================================================================ -/

section SharedCharacterHelpers

private lemma eReal_mul_nat (x : ℝ) (n : ℕ) : eReal ((n : ℝ) * x) = eReal x ^ n := by
  induction n with
  | zero => simp [eReal_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, eReal_add, ih, pow_succ]

private lemma eReal_div_ne_one_of_not_dvd {a : ℤ} {N : ℕ} (hN : 0 < N) (hd : ¬ ((N : ℤ) ∣ a)) :
    eReal ((a : ℝ) / (N : ℝ)) ≠ 1 := by
  intro h
  unfold eReal at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcast : (((a : ℝ) / (N : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc 2 * Real.pi * Complex.I * (((a : ℝ) / (N : ℝ) : ℝ) : ℂ)
        = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) := by push_cast; ring
  have hreal : (a : ℝ) / (N : ℝ) = (k : ℝ) := Complex.ofReal_injective hcast
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmulR : (a : ℝ) = (N : ℝ) * (k : ℝ) := by
    have := (div_eq_iff hNne).mp hreal
    linarith
  have hmulZ : a = (N : ℤ) * k := by exact_mod_cast hmulR
  exact hd ⟨k, hmulZ⟩

private lemma sum_range_eReal_div_eq_zero {a : ℤ} {N M : ℕ} (hN : 0 < N)
    (hd : ¬ ((N : ℤ) ∣ a)) (hNM : N ∣ M) :
    ∑ r ∈ Finset.range M, eReal ((r : ℝ) * ((a : ℝ) / (N : ℝ))) = 0 := by
  set ζ : ℂ := eReal ((a : ℝ) / (N : ℝ))
  have hζ_ne : ζ ≠ 1 := eReal_div_ne_one_of_not_dvd hN hd
  obtain ⟨q, hq⟩ := hNM
  have hζM : ζ ^ M = 1 := by
    rw [← eReal_mul_nat, hq, Nat.cast_mul]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have harg : (N : ℝ) * (q : ℝ) * ((a : ℝ) / (N : ℝ)) = ((q * a : ℤ) : ℝ) := by
      push_cast; field_simp [hNne]
    rw [harg]
    exact eReal_int (q * a)
  have hrew : ∑ r ∈ Finset.range M, eReal ((r : ℝ) * ((a : ℝ) / (N : ℝ))) =
      ∑ r ∈ Finset.range M, ζ ^ r :=
    Finset.sum_congr rfl fun r _ => eReal_mul_nat _ r
  rw [hrew]
  have hgeom := mul_geom_sum ζ M
  rw [hζM, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)

private lemma eReal_conj (x : ℝ) : starRingEnd ℂ (eReal x) = eReal (-x) := by
  have h1 : eReal x * eReal (-x) = 1 := by
    rw [← eReal_add, add_neg_cancel, eReal_zero]
  have h2 : eReal x * starRingEnd ℂ (eReal x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eReal]; norm_num
  have hne : eReal x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

private lemma summable_and_tsum_antidiag_shift (F : ℕ → ℕ → ℝ)
    (hs : Summable (fun p : ℕ × ℕ => F p.1 p.2)) :
    Summable (fun S : ℕ => ∑ a ∈ Finset.range S, F a (S - (a + 1))) ∧
    ∑' S : ℕ, ∑ a ∈ Finset.range S, F a (S - (a + 1)) = ∑' p : ℕ × ℕ, F p.1 p.2 := by
  let e : (Σ S : ℕ, Fin S) ≃ ℕ × ℕ :=
    { toFun := fun x => (x.2.val, x.1 - (x.2.val + 1))
      invFun := fun p => ⟨p.1 + 1 + p.2, ⟨p.1, by omega⟩⟩
      left_inv := fun ⟨S, ⟨a, ha⟩⟩ => by
        have hS : a + 1 + (S - (a + 1)) = S := by omega
        refine Sigma.ext hS ?_
        exact (Fin.heq_ext_iff hS).mpr rfl
      right_inv := fun ⟨a, b⟩ => Prod.ext rfl (by dsimp; omega) }
  have hs_sig : Summable (fun x : Σ S : ℕ, Fin S => F (e x).1 (e x).2) :=
    hs.comp_injective e.injective
  have hhas : HasSum (fun S : ℕ => ∑ a ∈ Finset.range S, F a (S - (a + 1)))
      (∑' p : ℕ × ℕ, F p.1 p.2) := by
    have h1 := hs_sig.hasSum.sigma (fun S => by
      have hf := hasSum_fintype (fun i : Fin S => F (e ⟨S, i⟩).1 (e ⟨S, i⟩).2)
      have hsum : (∑ i : Fin S, F (e ⟨S, i⟩).1 (e ⟨S, i⟩).2) =
          ∑ a ∈ Finset.range S, F a (S - (a + 1)) := by
        dsimp only [e]
        exact Fin.sum_univ_eq_sum_range (fun a => F a (S - (a + 1))) S
      rwa [hsum] at hf)
    have hts : (∑' x : Σ S : ℕ, Fin S, F (e x).1 (e x).2) = ∑' p : ℕ × ℕ, F p.1 p.2 :=
      e.tsum_eq (fun p : ℕ × ℕ => F p.1 p.2)
    rwa [hts] at h1
  exact ⟨hhas.summable, hhas.tsum_eq⟩

private lemma summable_and_tsum_antidiag (F : ℕ → ℕ → ℝ)
    (hs : Summable (fun p : ℕ × ℕ => F p.1 p.2)) :
    Summable (fun k : ℕ => ∑ j ∈ Finset.range (k + 1), F (k - j) j) ∧
    ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), F (k - j) j = ∑' p : ℕ × ℕ, F p.1 p.2 := by
  let e : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ :=
    { toFun := fun x => (x.1 - x.2.val, x.2.val)
      invFun := fun p => ⟨p.1 + p.2, ⟨p.2, by omega⟩⟩
      left_inv := fun ⟨k, ⟨j, hj⟩⟩ => by
        have hk : k - j + j = k := by omega
        have hk' : k - j + j + 1 = k + 1 := by omega
        refine Sigma.ext hk ?_
        exact (Fin.heq_ext_iff hk').mpr rfl
      right_inv := fun ⟨a, b⟩ => Prod.ext (by dsimp; omega) rfl }
  have hs_sig : Summable (fun x : Σ k : ℕ, Fin (k + 1) => F (e x).1 (e x).2) :=
    hs.comp_injective e.injective
  have hhas : HasSum (fun k : ℕ => ∑ j ∈ Finset.range (k + 1), F (k - j) j)
      (∑' p : ℕ × ℕ, F p.1 p.2) := by
    have h1 := hs_sig.hasSum.sigma (fun k => by
      have hf := hasSum_fintype (fun i : Fin (k + 1) => F (e ⟨k, i⟩).1 (e ⟨k, i⟩).2)
      have hsum : (∑ i : Fin (k + 1), F (e ⟨k, i⟩).1 (e ⟨k, i⟩).2) =
          ∑ j ∈ Finset.range (k + 1), F (k - j) j := by
        dsimp only [e]
        exact Fin.sum_univ_eq_sum_range (fun j => F (k - j) j) (k + 1)
      rwa [hsum] at hf)
    have hts : (∑' x : Σ k : ℕ, Fin (k + 1), F (e x).1 (e x).2) = ∑' p : ℕ × ℕ, F p.1 p.2 :=
      e.tsum_eq (fun p : ℕ × ℕ => F p.1 p.2)
    rwa [hts] at h1
  exact ⟨hhas.summable, hhas.tsum_eq⟩

end SharedCharacterHelpers

/-! ============================================================================================
## PILLAR 1: True-`G_∞` `SOL` `3`-Adic Haar Projection, Exact Zero-Resonance,
## `O(W)`-Point Indicator Tilt, & Exact `L = 2` Flatness (`Wave 261C` Theorems 1–3)
============================================================================================ -/

section Pillar1SOL

/-- Strict prefix popcount `c_{a-1}(w) = #{b < a : w_b = 1}` for a binary walk `w : Fin L → Bool`. -/
def solPrefixCount {L : ℕ} (w : Fin L → Bool) (a : Fin L) : ℕ :=
  (Finset.univ.filter fun b : Fin L => b < a ∧ w b = true).card

/-- Total popcount `|w| = #{a : w_a = 1}` of a binary walk `w : Fin L → Bool`. -/
def solWeight {L : ℕ} (w : Fin L → Bool) : ℕ :=
  (Finset.univ.filter fun a : Fin L => w a = true).card

/-- Exact `3`-adic walk frequency `Ẽ_L(w) = ∑_{a=0}^{L-1} w_a · 2^{L-1-a} · 3^{c_a(w)}`. -/
def solE (L : ℕ) (w : Fin L → Bool) : ℕ :=
  ∑ a : Fin L, if w a = true then 2 ^ (L - 1 - a.val) * 3 ^ solPrefixCount w a else 0

/-- **Theorem 1 (`theorem_sol_3adic_nondivisibility`):**
    For every binary walk `w ∈ {0, 1}^L` with `|w| ≥ 1`, `3 ∤ Ẽ_L(w)`. -/
theorem theorem_sol_3adic_nondivisibility (L : ℕ) (w : Fin L → Bool) (hw : 1 ≤ solWeight w) :
    ¬ (3 ∣ solE L w) := by
  set S : Finset (Fin L) := Finset.univ.filter fun a : Fin L => w a = true
  have hSne : S.Nonempty := Finset.card_pos.mp (by change 1 ≤ S.card at hw; omega)
  set a₁ : Fin L := S.min' hSne
  have ha₁_mem : a₁ ∈ S := Finset.min'_mem S hSne
  have ha₁_true : w a₁ = true := (Finset.mem_filter.mp ha₁_mem).2
  have ha₁_pref : solPrefixCount w a₁ = 0 := by
    unfold solPrefixCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _ hcond
    have hb_mem : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcond.2⟩
    have hle : a₁ ≤ b := Finset.min'_le S b hb_mem
    exact not_lt.mpr hle hcond.1
  have hsplit : solE L w = 2 ^ (L - 1 - a₁.val) +
      ∑ a ∈ Finset.univ.erase a₁,
        if w a = true then 2 ^ (L - 1 - a.val) * 3 ^ solPrefixCount w a else 0 := by
    unfold solE
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₁)]
    simp [ha₁_true, ha₁_pref]
  have hdvd_rest : 3 ∣ ∑ a ∈ Finset.univ.erase a₁,
      if w a = true then 2 ^ (L - 1 - a.val) * 3 ^ solPrefixCount w a else 0 := by
    refine Finset.dvd_sum fun a ha => ?_
    by_cases hwa : w a = true
    · simp only [hwa, ↓reduceIte]
      have ha_mem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hwa⟩
      have hne : a ≠ a₁ := (Finset.mem_erase.mp ha).1
      have hle : a₁ ≤ a := Finset.min'_le S a ha_mem
      have hlt : a₁ < a := lt_of_le_of_ne hle hne.symm
      have hpos : 1 ≤ solPrefixCount w a := by
        unfold solPrefixCount
        exact Finset.card_pos.mpr ⟨a₁, Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, hlt, ha₁_true⟩⟩
      exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
    · simp only [hwa]
      exact dvd_zero 3
  intro hdvd
  rw [hsplit] at hdvd
  have h3pow : 3 ∣ 2 ^ (L - 1 - a₁.val) := (Nat.dvd_add_left hdvd_rest).mp hdvd
  have hcop : Nat.Coprime 3 (2 ^ (L - 1 - a₁.val)) := (by decide : Nat.Coprime 3 2).pow_right _
  have h3dvd1 : 3 ∣ 1 := Nat.dvd_gcd (dvd_refl 3) h3pow |>.trans (by rw [hcop.gcd_eq_one])
  omega

/-- Canonical basis vector `e_m : ℤ → ℂ`. -/
def solBasisVec (m : ℤ) : ℤ → ℂ := fun i => if i = m then 1 else 0

/-- Block matrix entry `(B_L(φ) e_i)(i + r)` for `r ∈ {0, ..., L}` and `i : ℤ`. -/
noncomputable def solBlockKernel (L : ℕ) (u : ℂ) (φ : ℝ) (i : ℤ) (r : ℕ) : ℂ :=
  u ^ r * ∑ w ∈ Finset.univ.filter (fun w : Fin L → Bool => solWeight w = r),
    eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ)))

/-- True-`G_∞` `SOL` block transfer operator `(B_L(φ) v)(j)` acting on `v : ℤ → ℂ`. -/
noncomputable def solBlockOp (L : ℕ) (u : ℂ) (φ : ℝ) (v : ℤ → ℂ) (j : ℤ) : ℂ :=
  ∑ r ∈ Finset.range (L + 1), v (j - (r : ℤ)) * solBlockKernel L u φ (j - (r : ℤ)) r

/-- Exact `3`-adic Haar projector `P_k(φ)` acting on `B_L(φ)`. -/
noncomputable def solHaarProj (L : ℕ) (u : ℂ) (k : ℕ) (φ : ℝ) (v : ℤ → ℂ) (j : ℤ) : ℂ :=
  ((3 : ℂ) ^ L)⁻¹ * ∑ a ∈ Finset.range (3 ^ L),
    solBlockOp L u (φ + (a : ℝ) / (3 : ℝ) ^ k) v j
  - ((3 : ℂ) ^ (L + 1))⁻¹ * ∑ b ∈ Finset.range (3 ^ (L + 1)),
    solBlockOp L u (φ + (b : ℝ) / (3 : ℝ) ^ (k + 1)) v j

private lemma solBlockOp_basisVec (L : ℕ) (u : ℂ) (φ : ℝ) (i : ℤ) {r : ℕ} (hr : r ≤ L) :
    solBlockOp L u φ (solBasisVec i) (i + (r : ℤ)) = solBlockKernel L u φ i r := by
  unfold solBlockOp solBasisVec
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ hne
    have hneq : i + (r : ℤ) - (r' : ℤ) ≠ i := by omega
    simp [hneq]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hnot

private lemma solHaarProj_kernel_avg (L k r : ℕ) (u : ℂ) (φ : ℝ) (i : ℤ) (hL : 1 ≤ L)
    (hr1 : 1 ≤ r) (hrL : r ≤ L) (r' : ℕ) (hr'L : r' ≤ L) (hi : i = (k : ℤ) - 1 + (r : ℤ) - (r' : ℤ)) :
    ((3 : ℂ) ^ L)⁻¹ * ∑ a ∈ Finset.range (3 ^ L),
        solBlockKernel L u (φ + (a : ℝ) / (3 : ℝ) ^ k) i r'
    - ((3 : ℂ) ^ (L + 1))⁻¹ * ∑ b ∈ Finset.range (3 ^ (L + 1)),
        solBlockKernel L u (φ + (b : ℝ) / (3 : ℝ) ^ (k + 1)) i r' =
    if r' = r then solBlockKernel L u φ i r' else 0 := by
  set Wset : Finset (Fin L → Bool) := Finset.univ.filter (fun w : Fin L → Bool => solWeight w = r')
  have h3neL : ((3 : ℂ) ^ L) ≠ 0 := pow_ne_zero L (by norm_num)
  have h3neL1 : ((3 : ℂ) ^ (L + 1)) ≠ 0 := pow_ne_zero (L + 1) (by norm_num)
  -- Pull `u^r'` and swap sums over `a, b` inside the walk sum over `w ∈ Wset`.
  have havg : ∀ (N m : ℕ) (hN : ((3 : ℂ) ^ N) ≠ 0),
      ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ Finset.range (3 ^ N),
          solBlockKernel L u (φ + (a : ℝ) / (3 : ℝ) ^ m) i r' =
        u ^ r' * ∑ w ∈ Wset,
          eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) *
          (((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ Finset.range (3 ^ N),
            eReal (-((a : ℝ) / (3 : ℝ) ^ m * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ)))) := by
    intro N m _
    unfold solBlockKernel
    calc ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ Finset.range (3 ^ N),
            u ^ r' * ∑ w ∈ Wset,
              eReal (-((φ + (a : ℝ) / (3 : ℝ) ^ m) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ)))
        = ((3 : ℂ) ^ N)⁻¹ * (u ^ r' * ∑ a ∈ Finset.range (3 ^ N),
            ∑ w ∈ Wset,
              eReal (-((φ + (a : ℝ) / (3 : ℝ) ^ m) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ)))) := by
          congr 1; exact (Finset.mul_sum _ _ _).symm
      _ = u ^ r' * (((3 : ℂ) ^ N)⁻¹ * ∑ w ∈ Wset, ∑ a ∈ Finset.range (3 ^ N),
            eReal (-((φ + (a : ℝ) / (3 : ℝ) ^ m) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ)))) := by
          rw [Finset.sum_comm]; ring
      _ = u ^ r' * ∑ w ∈ Wset,
            eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) *
            (((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ Finset.range (3 ^ N),
              eReal (-((a : ℝ) / (3 : ℝ) ^ m * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ)))) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hsplit : ∀ a : ℕ,
              eReal (-((φ + (a : ℝ) / (3 : ℝ) ^ m) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) =
              eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) *
              eReal (-((a : ℝ) / (3 : ℝ) ^ m * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) := fun a => by
            rw [← eReal_add]; congr 1; ring
          simp_rw [hsplit, ← Finset.mul_sum]
          ring
  rw [havg L k h3neL, havg (L + 1) (k + 1) h3neL1]
  -- Evaluate the inner exponential averages depending on whether `r' < r`, `r' = r`, or `r' > r`.
  by_cases hlt : r' < r
  · -- Case 1: `r' < r`, so `i ≥ k`, i.e. `i + 1 ≥ k + 1`: both shifts are integers and cancel!
    have hne : r' ≠ r := ne_of_lt hlt
    simp only [hne, ↓reduceIte]
    have hexp1 : ∀ w ∈ Wset, ∀ a : ℕ,
        eReal (-((a : ℝ) / (3 : ℝ) ^ k * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) = 1 := by
      intro w _ a
      set d : ℕ := (r - r')
      have hi1 : i + 1 = (k : ℤ) + (d : ℤ) := by omega
      have hpow : (3 : ℝ) ^ (i + 1) / (3 : ℝ) ^ k = (3 : ℝ) ^ d := by
        rw [hi1, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, zpow_natCast,
            mul_div_cancel_left₀ _ (pow_ne_zero k (by norm_num))]
      have harg : -((a : ℝ) / (3 : ℝ) ^ k * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ)) =
          ((-(a * 3 ^ d * solE L w : ℤ) : ℤ) : ℝ) := by
        calc -((a : ℝ) / (3 : ℝ) ^ k * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))
            = -((a : ℝ) * ((3 : ℝ) ^ (i + 1) / (3 : ℝ) ^ k) * (solE L w : ℝ)) := by ring
          _ = -((a : ℝ) * (3 : ℝ) ^ d * (solE L w : ℝ)) := by rw [hpow]
          _ = _ := by push_cast; ring
      rw [harg]; exact eReal_int _
    have hexp2 : ∀ w ∈ Wset, ∀ b : ℕ,
        eReal (-((b : ℝ) / (3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) = 1 := by
      intro w _ b
      set d : ℕ := (r - r' - 1)
      have hi1 : i + 1 = ((k + 1 : ℕ) : ℤ) + (d : ℤ) := by omega
      have hpow : (3 : ℝ) ^ (i + 1) / (3 : ℝ) ^ (k + 1) = (3 : ℝ) ^ d := by
        rw [hi1, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, zpow_natCast,
            mul_div_cancel_left₀ _ (pow_ne_zero (k + 1) (by norm_num))]
      have harg : -((b : ℝ) / (3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ)) =
          ((-(b * 3 ^ d * solE L w : ℤ) : ℤ) : ℝ) := by
        calc -((b : ℝ) / (3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))
            = -((b : ℝ) * ((3 : ℝ) ^ (i + 1) / (3 : ℝ) ^ (k + 1)) * (solE L w : ℝ)) := by ring
          _ = -((b : ℝ) * (3 : ℝ) ^ d * (solE L w : ℝ)) := by rw [hpow]
          _ = _ := by push_cast; ring
      rw [harg]; exact eReal_int _
    have hsum1 : ∑ w ∈ Wset,
        eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) *
          (((3 : ℂ) ^ L)⁻¹ * ∑ a ∈ Finset.range (3 ^ L),
            eReal (-((a : ℝ) / (3 : ℝ) ^ k * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ)))) =
        ∑ w ∈ Wset, eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Finset.sum_congr rfl fun a _ => hexp1 w hw a]
      simp [h3neL]
    have hsum2 : ∑ w ∈ Wset,
        eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) *
          (((3 : ℂ) ^ (L + 1))⁻¹ * ∑ b ∈ Finset.range (3 ^ (L + 1)),
            eReal (-((b : ℝ) / (3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ)))) =
        ∑ w ∈ Wset, eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Finset.sum_congr rfl fun b _ => hexp2 w hw b]
      simp [h3neL1]
    rw [hsum1, hsum2, sub_self]
  · by_cases heq : r' = r
    · -- Case 2: `r' = r`, so `i = k - 1`, `i + 1 = k`: first average = 1, second = 0!
      simp only [heq, ↓reduceIte]
      have hi1 : i + 1 = (k : ℤ) := by omega
      have hpow1 : (3 : ℝ) ^ (i + 1) / (3 : ℝ) ^ k = 1 := by
        rw [hi1, zpow_natCast, div_self (pow_ne_zero k (by norm_num))]
      have hpow2 : (3 : ℝ) ^ (i + 1) / (3 : ℝ) ^ (k + 1) = (3 : ℝ)⁻¹ := by
        rw [hi1, zpow_natCast, pow_succ, div_mul_eq_div_div,
            div_self (pow_ne_zero k (by norm_num)), one_div]
      have hsum1 : ∑ w ∈ Wset,
          eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) *
            (((3 : ℂ) ^ L)⁻¹ * ∑ a ∈ Finset.range (3 ^ L),
              eReal (-((a : ℝ) / (3 : ℝ) ^ k * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ)))) =
          ∑ w ∈ Wset, eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        have h1 : ∀ a : ℕ, eReal (-((a : ℝ) / (3 : ℝ) ^ k * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) = 1 := fun a => by
          have harg : -((a : ℝ) / (3 : ℝ) ^ k * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ)) =
              ((-(a * solE L w : ℤ) : ℤ) : ℝ) := by
            calc -((a : ℝ) / (3 : ℝ) ^ k * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))
                = -((a : ℝ) * ((3 : ℝ) ^ (i + 1) / (3 : ℝ) ^ k) * (solE L w : ℝ)) := by ring
              _ = -((a : ℝ) * 1 * (solE L w : ℝ)) := by rw [hpow1]
              _ = _ := by push_cast; ring
          rw [harg]; exact eReal_int _
        rw [Finset.sum_congr rfl fun a _ => h1 a]
        simp [h3neL]
      have hsum2 : ∑ w ∈ Wset,
          eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) *
            (((3 : ℂ) ^ (L + 1))⁻¹ * ∑ b ∈ Finset.range (3 ^ (L + 1)),
              eReal (-((b : ℝ) / (3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ)))) = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        have hwt : 1 ≤ solWeight w := by
          have := (Finset.mem_filter.mp hw).2; omega
        have hndvd : ¬ (3 ∣ solE L w) := theorem_sol_3adic_nondivisibility L w hwt
        have hndvdZ : ¬ ((3 : ℤ) ∣ -(solE L w : ℤ)) := by
          intro ⟨q, hq⟩
          apply hndvd
          have : (3 : ℤ) ∣ (solE L w : ℤ) := ⟨-q, by linarith⟩
          exact Int.ofNat_dvd.mp this
        have hinner : ∑ b ∈ Finset.range (3 ^ (L + 1)),
            eReal (-((b : ℝ) / (3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) = 0 := by
          have hrew : ∀ b : ℕ,
              eReal (-((b : ℝ) / (3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) =
              eReal ((b : ℝ) * (((-(solE L w : ℤ) : ℤ) : ℝ) / ((3 : ℕ) : ℝ))) := fun b => by
            congr 1
            calc -((b : ℝ) / (3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))
                = -((b : ℝ) * ((3 : ℝ) ^ (i + 1) / (3 : ℝ) ^ (k + 1)) * (solE L w : ℝ)) := by ring
              _ = -((b : ℝ) * (3 : ℝ)⁻¹ * (solE L w : ℝ)) := by rw [hpow2]
              _ = _ := by push_cast; ring
          simp_rw [hrew]
          exact sum_range_eReal_div_eq_zero (by omega : 0 < 3) hndvdZ (dvd_pow_self 3 (by omega))
        rw [hinner, mul_zero, mul_zero]
      rw [hsum1, hsum2, mul_zero, sub_zero]
      subst heq; rfl
    · -- Case 3: `r' > r`, so `1 ≤ d := r' - r ≤ L - 1`: BOTH averages vanish!
      simp only [heq, ↓reduceIte]
      set d : ℕ := r' - r
      have hd1 : 1 ≤ d := by omega
      have hdL : d ≤ L := by omega
      have hi1 : (k : ℤ) = (i + 1) + (d : ℤ) := by omega
      have hpow1 : (3 : ℝ) ^ (i + 1) / (3 : ℝ) ^ k = ((3 : ℝ) ^ d)⁻¹ := by
        have h3ne : (3 : ℝ) ≠ 0 := by norm_num
        have h3k : (3 : ℝ) ^ k = (3 : ℝ) ^ (i + 1) * (3 : ℝ) ^ d := by
          rw [← zpow_natCast (3 : ℝ) k, hi1, zpow_add₀ h3ne, zpow_natCast]
        rw [h3k, div_mul_eq_div_div, div_self (zpow_ne_zero _ h3ne), one_div]
      have hpow2 : (3 : ℝ) ^ (i + 1) / (3 : ℝ) ^ (k + 1) = ((3 : ℝ) ^ (d + 1))⁻¹ := by
        rw [pow_succ, div_mul_eq_div_div, hpow1, pow_succ, mul_inv, div_eq_mul_inv]
      have hvanish : ∀ (N e : ℕ) (he1 : 1 ≤ e) (heN : e ≤ N)
          (hpow : (3 : ℝ) ^ (i + 1) / (3 : ℝ) ^ (k + (e - d)) = ((3 : ℝ) ^ e)⁻¹),
          ∑ w ∈ Wset,
            eReal (-(φ * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) *
              (((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ Finset.range (3 ^ N),
                eReal (-((a : ℝ) / (3 : ℝ) ^ (k + (e - d)) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ)))) = 0 := by
        intro N e he1 heN hpow
        refine Finset.sum_eq_zero fun w hw => ?_
        have hwt : 1 ≤ solWeight w := by
          have := (Finset.mem_filter.mp hw).2; omega
        have hndvd3 : ¬ (3 ∣ solE L w) := theorem_sol_3adic_nondivisibility L w hwt
        have hndvdZ : ¬ (((3 ^ e : ℕ) : ℤ) ∣ -(solE L w : ℤ)) := by
          intro hdvd
          have h3dvd : (3 : ℤ) ∣ -(solE L w : ℤ) :=
            (Int.ofNat_dvd.mpr (dvd_pow_self 3 (by omega : e ≠ 0))).trans hdvd
          have : (3 : ℤ) ∣ (solE L w : ℤ) := dvd_neg.mp h3dvd
          exact hndvd3 (Int.ofNat_dvd.mp this)
        have hinner : ∑ a ∈ Finset.range (3 ^ N),
            eReal (-((a : ℝ) / (3 : ℝ) ^ (k + (e - d)) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) = 0 := by
          have hrew : ∀ a : ℕ,
              eReal (-((a : ℝ) / (3 : ℝ) ^ (k + (e - d)) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))) =
              eReal ((a : ℝ) * (((-(solE L w : ℤ) : ℤ) : ℝ) / ((3 ^ e : ℕ) : ℝ))) := fun a => by
            congr 1
            calc -((a : ℝ) / (3 : ℝ) ^ (k + (e - d)) * (3 : ℝ) ^ (i + 1) * (solE L w : ℝ))
                = -((a : ℝ) * ((3 : ℝ) ^ (i + 1) / (3 : ℝ) ^ (k + (e - d))) * (solE L w : ℝ)) := by ring
              _ = -((a : ℝ) * ((3 : ℝ) ^ e)⁻¹ * (solE L w : ℝ)) := by rw [hpow]
              _ = _ := by push_cast; ring
          simp_rw [hrew]
          exact sum_range_eReal_div_eq_zero (pow_pos (by omega : 0 < 3) e) hndvdZ
            (Nat.pow_dvd_pow 3 heN)
        rw [hinner, mul_zero, mul_zero]
      have h1 := hvanish L d hd1 hdL (by simpa [Nat.sub_self] using hpow1)
      have h2 := hvanish (L + 1) (d + 1) (by omega) (by omega) (by
        have hsub : d + 1 - d = 1 := by omega
        simpa [hsub] using hpow2)
      simp only [Nat.sub_self, add_zero] at h1
      have hsub1 : d + 1 - d = 1 := by omega
      simp only [hsub1] at h2
      rw [h1, h2, mul_zero, sub_self]

/-- **Theorem 2 (`theorem_sol_3adic_haar_projection_diagonalizes`):**
    Exact algebraic `3`-adic Haar projection identity (`Wave 261C` Theorem 2(1)):
    `(P_k(φ) v)(k - 1 + r) = v(k - 1) · (B_L(φ) e_{k - 1})(k - 1 + r)` identically
    for EVERY `v : ℤ → ℂ`, EVERY `L ≥ 1`, `k ≥ 1`, `r ∈ {1, ..., L}`, `φ ∈ ℝ`, and `u ∈ ℂ`. -/
theorem theorem_sol_3adic_haar_projection_diagonalizes
    (L k r : ℕ) (hL : 1 ≤ L) (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hrL : r ≤ L)
    (u : ℂ) (φ : ℝ) (v : ℤ → ℂ) :
    solHaarProj L u k φ v ((k : ℤ) - 1 + (r : ℤ)) =
      v ((k : ℤ) - 1) * solBlockOp L u φ (solBasisVec ((k : ℤ) - 1)) ((k : ℤ) - 1 + (r : ℤ)) := by
  have _ := hk
  unfold solHaarProj solBlockOp
  simp_rw [Finset.sum_comm (s := Finset.range (3 ^ L)) (t := Finset.range (L + 1)),
           Finset.sum_comm (s := Finset.range (3 ^ (L + 1))) (t := Finset.range (L + 1))]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ r' ∈ Finset.range (L + 1),
      ((3 : ℂ) ^ L)⁻¹ * ∑ a ∈ Finset.range (3 ^ L),
          v ((k : ℤ) - 1 + (r : ℤ) - (r' : ℤ)) *
            solBlockKernel L u (φ + (a : ℝ) / (3 : ℝ) ^ k) ((k : ℤ) - 1 + (r : ℤ) - (r' : ℤ)) r'
      - ((3 : ℂ) ^ (L + 1))⁻¹ * ∑ b ∈ Finset.range (3 ^ (L + 1)),
          v ((k : ℤ) - 1 + (r : ℤ) - (r' : ℤ)) *
            solBlockKernel L u (φ + (b : ℝ) / (3 : ℝ) ^ (k + 1)) ((k : ℤ) - 1 + (r : ℤ) - (r' : ℤ)) r' =
      if r' = r then v ((k : ℤ) - 1) * solBlockKernel L u φ ((k : ℤ) - 1) r else 0 := by
    intro r' hr'
    have hr'L : r' ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hfactor :
        ((3 : ℂ) ^ L)⁻¹ * (v ((k : ℤ) - 1 + (r : ℤ) - (r' : ℤ)) *
          ∑ a ∈ Finset.range (3 ^ L),
            solBlockKernel L u (φ + (a : ℝ) / (3 : ℝ) ^ k) ((k : ℤ) - 1 + (r : ℤ) - (r' : ℤ)) r') -
        ((3 : ℂ) ^ (L + 1))⁻¹ * (v ((k : ℤ) - 1 + (r : ℤ) - (r' : ℤ)) *
          ∑ b ∈ Finset.range (3 ^ (L + 1)),
            solBlockKernel L u (φ + (b : ℝ) / (3 : ℝ) ^ (k + 1)) ((k : ℤ) - 1 + (r : ℤ) - (r' : ℤ)) r') =
        v ((k : ℤ) - 1 + (r : ℤ) - (r' : ℤ)) *
          (((3 : ℂ) ^ L)⁻¹ * ∑ a ∈ Finset.range (3 ^ L),
              solBlockKernel L u (φ + (a : ℝ) / (3 : ℝ) ^ k) ((k : ℤ) - 1 + (r : ℤ) - (r' : ℤ)) r'
          - ((3 : ℂ) ^ (L + 1))⁻¹ * ∑ b ∈ Finset.range (3 ^ (L + 1)),
              solBlockKernel L u (φ + (b : ℝ) / (3 : ℝ) ^ (k + 1)) ((k : ℤ) - 1 + (r : ℤ) - (r' : ℤ)) r') := by
      ring
    rw [hfactor, solHaarProj_kernel_avg L k r u φ ((k : ℤ) - 1 + (r : ℤ) - (r' : ℤ)) hL hr1 hrL r' hr'L rfl]
    split_ifs with heq
    · subst heq; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (L + 1)) r]
  simp only [Finset.mem_range.mpr (Nat.lt_succ_of_le hrL), ↓reduceIte]
  rw [← solBlockOp_basisVec L u φ ((k : ℤ) - 1) hrL]
  rfl

/-- Nonnegative Fejér kernel `K_M(x) = M⁻¹ ‖∑_{m=0}^{M-1} e(m x)‖²`. -/
noncomputable def solFejerKernel (M : ℕ) (x : ℝ) : ℝ :=
  ((M : ℝ)⁻¹) * ‖∑ m ∈ Finset.range M, eReal ((m : ℝ) * x)‖ ^ 2

/-- Scale-`k` normalized Fejér weight `w_k(φ) = M⁻¹ K_M(3^{k+1} φ)`. -/
noncomputable def solFejerWeight (M k : ℕ) (φ : ℝ) : ℝ :=
  ((M : ℝ)⁻¹) * solFejerKernel M ((3 : ℝ) ^ (k + 1) * φ)

/-- Total `O(W)`-weight Fejér-Sum tilt `w_tot(φ) = ∑_{k=1}^W w_k(φ)`. -/
noncomputable def solFejerTot (W M : ℕ) (φ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 W, solFejerWeight M k φ

/-- Single-scale exact zero-resonance: `2^{-L} ∑_{r=0}^{2^L - 1} K_M(3^{k+1}(α + r / 2^L)) = 1`. -/
theorem theorem_sol_fejer_single_scale_exact_zero_resonance
    (L M k : ℕ) (hL : 1 ≤ L) (hM1 : 1 ≤ M) (hML : M ≤ 2 ^ L) (α : ℝ) :
    ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L),
      solFejerKernel M ((3 : ℝ) ^ (k + 1) * (α + (r : ℝ) / (2 : ℝ) ^ L)) = 1 := by
  have _ := hL
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2Lne : ((2 : ℝ) ^ L) ≠ 0 := pow_ne_zero L (by norm_num)
  -- Lift to `ℂ` so we can expand `‖∑ e(m x)‖² = ∑_{m₁, m₂} e((m₁ - m₂) x)`.
  suffices hC : ((((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L),
      solFejerKernel M ((3 : ℝ) ^ (k + 1) * (α + (r : ℝ) / (2 : ℝ) ^ L)) : ℝ) : ℂ) = 1 by
    exact Complex.ofReal_injective hC
  have hnorm_sq : ∀ x : ℝ, (‖∑ m ∈ Finset.range M, eReal ((m : ℝ) * x)‖ ^ 2 : ℂ) =
      ∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M, eReal (((m₁ : ℤ) - (m₂ : ℤ) : ℝ) * x) := by
    intro x
    have hmul : (‖∑ m ∈ Finset.range M, eReal ((m : ℝ) * x)‖ ^ 2 : ℂ) =
        (∑ m₁ ∈ Finset.range M, eReal ((m₁ : ℝ) * x)) *
          starRingEnd ℂ (∑ m₂ ∈ Finset.range M, eReal ((m₂ : ℝ) * x)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [hmul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [eReal_conj, ← eReal_add]
    congr 1; push_cast; ring
  unfold solFejerKernel
  push_cast
  simp_rw [hnorm_sq, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∑ m₁ ∈ Finset.range M, ∑ r ∈ Finset.range (2 ^ L),
        ∑ m₂ ∈ Finset.range M,
          eReal ((((m₁ : ℤ) - (m₂ : ℤ) : ℝ) * ((3 : ℝ) ^ (k + 1) * (α + (r : ℝ) / (2 : ℝ) ^ L)))) =
      ∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M,
        ∑ r ∈ Finset.range (2 ^ L),
          eReal ((((m₁ : ℤ) - (m₂ : ℤ) : ℝ) * ((3 : ℝ) ^ (k + 1) * (α + (r : ℝ) / (2 : ℝ) ^ L)))) :=
    Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
  rw [hswap]
  have hinner : ∀ m₁ ∈ Finset.range M, ∀ m₂ ∈ Finset.range M,
      ∑ r ∈ Finset.range (2 ^ L),
        eReal ((((m₁ : ℤ) - (m₂ : ℤ) : ℝ) * ((3 : ℝ) ^ (k + 1) * (α + (r : ℝ) / (2 : ℝ) ^ L)))) =
      if m₁ = m₂ then ((2 : ℂ) ^ L) else 0 := by
    intro m₁ hm₁ m₂ hm₂
    by_cases heq : m₁ = m₂
    · subst heq
      simp [eReal_zero]
    · simp only [heq, ↓reduceIte]
      have hm₁_lt : m₁ < 2 ^ L := lt_of_lt_of_le (Finset.mem_range.mp hm₁) hML
      have hm₂_lt : m₂ < 2 ^ L := lt_of_lt_of_le (Finset.mem_range.mp hm₂) hML
      have hfactor : ∀ r : ℕ,
          eReal ((((m₁ : ℤ) - (m₂ : ℤ) : ℝ) * ((3 : ℝ) ^ (k + 1) * (α + (r : ℝ) / (2 : ℝ) ^ L)))) =
          eReal (((m₁ : ℤ) - (m₂ : ℤ) : ℝ) * (3 : ℝ) ^ (k + 1) * α) *
          eReal ((r : ℝ) * (((((m₁ : ℤ) - (m₂ : ℤ)) * (3 ^ (k + 1) : ℤ) : ℤ) : ℝ) / ((2 ^ L : ℕ) : ℝ))) := fun r => by
        rw [← eReal_add]; congr 1; push_cast; ring
      simp_rw [hfactor, ← Finset.mul_sum]
      have hndvd : ¬ (((2 ^ L : ℕ) : ℤ) ∣ (((m₁ : ℤ) - (m₂ : ℤ)) * (3 ^ (k + 1) : ℤ))) := by
        intro hdvd
        have hcop : IsCoprime ((2 ^ L : ℕ) : ℤ) ((3 ^ (k + 1) : ℕ) : ℤ) := by
          exact_mod_cast ((by decide : Nat.Coprime 2 3).pow L (k + 1)).isCoprime
        have hdvd_diff : ((2 ^ L : ℕ) : ℤ) ∣ ((m₁ : ℤ) - (m₂ : ℤ)) := by
          have hdvd' : ((2 ^ L : ℕ) : ℤ) ∣ ((3 ^ (k + 1) : ℕ) : ℤ) * ((m₁ : ℤ) - (m₂ : ℤ)) := by
            simpa [mul_comm] using hdvd
          exact hcop.dvd_of_dvd_mul_left hdvd'
        obtain ⟨q, hq⟩ := hdvd_diff
        have h1Z : (m₁ : ℤ) < ((2 ^ L : ℕ) : ℤ) := by exact_mod_cast hm₁_lt
        have h2Z : (m₂ : ℤ) < ((2 ^ L : ℕ) : ℤ) := by exact_mod_cast hm₂_lt
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq
        omega
      rw [sum_range_eReal_div_eq_zero (pow_pos (by omega : 0 < 2) L) hndvd (dvd_refl _), mul_zero]
  have hsum_eq : ∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M,
      ∑ r ∈ Finset.range (2 ^ L),
        eReal ((((m₁ : ℤ) - (m₂ : ℤ) : ℝ) * ((3 : ℝ) ^ (k + 1) * (α + (r : ℝ) / (2 : ℝ) ^ L)))) =
      (M : ℂ) * (2 : ℂ) ^ L := by
    calc _ = ∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M, if m₁ = m₂ then ((2 : ℂ) ^ L) else 0 := by
          refine Finset.sum_congr rfl fun m₁ hm₁ => Finset.sum_congr rfl fun m₂ hm₂ => hinner m₁ hm₁ m₂ hm₂
      _ = ∑ m₁ ∈ Finset.range M, ((2 : ℂ) ^ L) := by
          refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
          rw [Finset.sum_ite_eq (Finset.range M) m₁]
          simp [hm₁]
      _ = (M : ℂ) * (2 : ℂ) ^ L := by simp
  rw [hsum_eq]
  have hMneC : (M : ℂ) ≠ 0 := by exact_mod_cast hMne
  have h2LneC : ((2 : ℂ) ^ L) ≠ 0 := pow_ne_zero L (by norm_num)
  field_simp [hMneC, h2LneC]

/-- **Theorem 3 (`theorem_sol_fejer_sum_exact_zero_resonance`):**
    Exact polynomial-`W` zero-resonance for the Fejér-Sum tilt (`Wave 261C` Theorem 2(2)):
    for EVERY `L ≥ 1`, `W ≥ 1`, `1 ≤ M ≤ 2^L`, and EVERY `α ∈ ℝ`,
    `2^{-L} ∑_{r = 0}^{2^L - 1} w_tot(α + r / 2^L) = W / M` identically! -/
theorem theorem_sol_fejer_sum_exact_zero_resonance
    (L W M : ℕ) (hL : 1 ≤ L) (hW : 1 ≤ W) (hM1 : 1 ≤ M) (hML : M ≤ 2 ^ L) (α : ℝ) :
    ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L),
      solFejerTot W M (α + (r : ℝ) / (2 : ℝ) ^ L) = (W : ℝ) / (M : ℝ) := by
  have _ := hW
  unfold solFejerTot solFejerWeight
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.Icc 1 W,
      ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L),
        ((M : ℝ)⁻¹) * solFejerKernel M ((3 : ℝ) ^ (k + 1) * (α + (r : ℝ) / (2 : ℝ) ^ L)) =
      ((M : ℝ)⁻¹) := by
    intro k _
    rw [← Finset.mul_sum, mul_left_comm,
        theorem_sol_fejer_single_scale_exact_zero_resonance L M k hL hM1 hML α, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul]
  rw [div_eq_mul_inv]

/-- Distance to the nearest integer on `𝕋 = ℝ / ℤ`: `‖x‖_𝕋 = min(fract x, 1 - fract x)`. -/
noncomputable def torusDist (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

private lemma torusDist_add_int (x : ℝ) (n : ℤ) : torusDist (x + (n : ℝ)) = torusDist x := by
  unfold torusDist
  rw [Int.fract_add_intCast]

/-- Single-scale `3`-adic resonance set `E_k = {φ : ‖3^k φ‖_𝕋 ≤ C₀ / 2^L}`. -/
def solResSet (L C₀ k : ℕ) : Set ℝ :=
  {φ : ℝ | torusDist ((3 : ℝ) ^ k * φ) ≤ (C₀ : ℝ) / (2 : ℝ) ^ L}

/-- `O(W)`-scale `3`-adic resonance union `E = ⋃_{k=1}^{W+1} E_k`. -/
def solResUnion (L W C₀ : ℕ) : Set ℝ :=
  ⋃ k ∈ Finset.Icc 1 (W + 1), solResSet L C₀ k

/-- Two-level `O(W)`-point indicator tilt `h(φ) = 1 - δ · 1_E(φ)`. -/
noncomputable def solIndicatorTilt (L W C₀ : ℕ) (δ : ℝ) (φ : ℝ) : ℝ :=
  if φ ∈ solResUnion L W C₀ then 1 - δ else 1

/-- Uniform-in-`α` single-scale counting bound: at most `2 C₀ + 1` grid points
    `α + r / 2^L` (`0 ≤ r < 2^L`) fall in `E_k`. -/
theorem theorem_sol_resonance_count_le (L C₀ k : ℕ) (hL : 1 ≤ L) (α : ℝ) :
    ((Finset.range (2 ^ L)).filter (fun r : ℕ => α + (r : ℝ) / (2 : ℝ) ^ L ∈ solResSet L C₀ k)).card ≤
      2 * C₀ + 1 := by
  have _ := hL
  set N : ℕ := 2 ^ L
  have hNpos : 0 < N := pow_pos (by omega) L
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hNR_eq : (N : ℝ) = (2 : ℝ) ^ L := by dsimp [N]; push_cast; rfl
  -- Step 1: Decompose `3^k * α` at resolution `1 / N`:
  -- `N * fract(3^k * α) = q + θ` with `q : ℕ < N` and `θ ∈ [0, 1)`.
  set m0 : ℤ := ⌊(3 : ℝ) ^ k * α⌋
  set β : ℝ := Int.fract ((3 : ℝ) ^ k * α)
  have hβ0 : 0 ≤ β := Int.fract_nonneg _
  have hβ1 : β < 1 := Int.fract_lt_one _
  set q : ℕ := ⌊(N : ℝ) * β⌋₊
  have hq_lt : q < N := by
    have hlt : (N : ℝ) * β < (N : ℝ) := by nlinarith
    exact (Nat.floor_lt (mul_nonneg hNposR.le hβ0)).mpr hlt
  set θ : ℝ := (N : ℝ) * β - (q : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hNposR.le hβ0))
  have hθ1 : θ < 1 := by
    have := Nat.lt_floor_add_one ((N : ℝ) * β)
    linarith
  -- Step 2: Bijection `f(r) = (3^k * r + q) % N` on `Finset.range N`.
  let f : ℕ → ℕ := fun r => (3 ^ k * r + q) % N
  have hf_inj : Set.InjOn f (Finset.range N) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hr₁_lt : r₁ < N := Finset.mem_range.mp hr₁
    have hr₂_lt : r₂ < N := Finset.mem_range.mp hr₂
    have hmod : 3 ^ k * r₁ + q ≡ 3 ^ k * r₂ + q [MOD N] := heq
    have hmod' : 3 ^ k * r₁ ≡ 3 ^ k * r₂ [MOD N] := Nat.ModEq.add_right_cancel' q hmod
    have hcop : Nat.Coprime (3 ^ k) N := (by decide : Nat.Coprime 3 2).pow k L
    have hr_mod : r₁ ≡ r₂ [MOD N] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod'
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at hr_mod
    exact hr_mod
  -- Step 3: For any `r ∈ range N`, `torusDist(3^k * (α + r / N)) = min((f r + θ)/N, 1 - (f r + θ)/N)`.
  have hfract_eq : ∀ r : ℕ,
      Int.fract ((3 : ℝ) ^ k * (α + (r : ℝ) / (N : ℝ))) = ((f r : ℝ) + θ) / (N : ℝ) := by
    intro r
    set q0 : ℕ := (3 ^ k * r + q) / N
    set z0 : ℤ := m0 + (q0 : ℤ)
    have hval : (3 : ℝ) ^ k * (α + (r : ℝ) / (N : ℝ)) =
        ((f r : ℝ) + θ) / (N : ℝ) + (z0 : ℝ) := by
      have hdiv : (3 ^ k * r + q : ℕ) = f r + N * q0 := by
        dsimp [f, q0]
        exact (Nat.mod_add_div (3 ^ k * r + q) N).symm
      have hdivR : (3 : ℝ) ^ k * (r : ℝ) + (q : ℝ) = (f r : ℝ) + (N : ℝ) * (q0 : ℝ) := by
        exact_mod_cast hdiv
      have hα : (3 : ℝ) ^ k * α = (m0 : ℝ) + β := by
        dsimp [m0, β]; rw [Int.fract]; ring
      have hθ : (q : ℝ) + θ = (N : ℝ) * β := by dsimp [θ]; ring
      have hz0R : (z0 : ℝ) = (m0 : ℝ) + (q0 : ℝ) := by dsimp [z0]; push_cast; rfl
      rw [hz0R]
      field_simp [hNposR.ne']
      calc (3 : ℝ) ^ k * (α * (N : ℝ) + (r : ℝ))
          = ((3 : ℝ) ^ k * α) * (N : ℝ) + (3 : ℝ) ^ k * (r : ℝ) := by ring
        _ = ((m0 : ℝ) + β) * (N : ℝ) + (3 : ℝ) ^ k * (r : ℝ) := by rw [hα]
        _ = (m0 : ℝ) * (N : ℝ) + ((N : ℝ) * β) + (3 : ℝ) ^ k * (r : ℝ) := by ring
        _ = (m0 : ℝ) * (N : ℝ) + ((q : ℝ) + θ) + (3 : ℝ) ^ k * (r : ℝ) := by rw [← hθ]
        _ = (m0 : ℝ) * (N : ℝ) + ((3 : ℝ) ^ k * (r : ℝ) + (q : ℝ)) + θ := by ring
        _ = (m0 : ℝ) * (N : ℝ) + ((f r : ℝ) + (N : ℝ) * (q0 : ℝ)) + θ := by rw [hdivR]
        _ = (f r : ℝ) + θ + (N : ℝ) * ((m0 : ℝ) + (q0 : ℝ)) := by ring
    have hfr_lt : f r < N := Nat.mod_lt _ hNpos
    have h0 : 0 ≤ ((f r : ℝ) + θ) / (N : ℝ) := div_nonneg (by positivity) hNposR.le
    have h1 : ((f r : ℝ) + θ) / (N : ℝ) < 1 := by
      rw [div_lt_one hNposR]
      have hfr_le : (f r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hfr_lt
      linarith
    rw [hval, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h0, h1⟩]
  -- Step 4: Map the filtered set injectively via `f` into `range (C₀ + 1) ∪ Ico (N - C₀) N`.
  set A : Finset ℕ := (Finset.range N).filter (fun r : ℕ => α + (r : ℝ) / (2 : ℝ) ^ L ∈ solResSet L C₀ k)
  set T : Finset ℕ := Finset.range (C₀ + 1) ∪ Finset.Ico (N - C₀) N
  have hmaps : Set.MapsTo f A T := by
    intro r hr
    have hres : torusDist ((3 : ℝ) ^ k * (α + (r : ℝ) / (N : ℝ))) ≤ (C₀ : ℝ) / (N : ℝ) := by
      have hmem := (Finset.mem_filter.mp hr).2
      rw [hNR_eq]
      exact hmem
    unfold torusDist at hres
    rw [hfract_eq r] at hres
    have hfr_lt : f r < N := Nat.mod_lt _ hNpos
    rcases min_le_iff.mp hres with hleft | hright
    · have hle : (f r : ℝ) + θ ≤ (C₀ : ℝ) := (div_le_div_iff_of_pos_right hNposR).mp hleft
      have hfr_le : f r ≤ C₀ := by
        have : (f r : ℝ) ≤ (C₀ : ℝ) := by linarith
        exact_mod_cast this
      exact Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hfr_le))
    · have hle : (N : ℝ) - ((f r : ℝ) + θ) ≤ (C₀ : ℝ) := by
        have h1 : 1 - ((f r : ℝ) + θ) / (N : ℝ) = ((N : ℝ) - ((f r : ℝ) + θ)) / (N : ℝ) := by
          field_simp [hNposR.ne']
        rw [h1] at hright
        exact (div_le_div_iff_of_pos_right hNposR).mp hright
      have hfr_ge : N - C₀ ≤ f r := by
        by_cases hCN : C₀ ≤ N
        · have hR : ((N - C₀ : ℕ) : ℝ) < (f r : ℝ) + 1 := by
            rw [Nat.cast_sub hCN]; linarith
          have hN' : N - C₀ < f r + 1 := by exact_mod_cast hR
          omega
        · omega
      exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hfr_ge, hfr_lt⟩)
  have hcard_le : A.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn f hmaps ?_
    exact hf_inj.mono (Finset.filter_subset _ _)
  have hT_card : T.card ≤ 2 * C₀ + 1 := by
    calc T.card ≤ (Finset.range (C₀ + 1)).card + (Finset.Ico (N - C₀) N).card := Finset.card_union_le _ _
      _ = (C₀ + 1) + (N - (N - C₀)) := by rw [Finset.card_range, Nat.card_Ico]
      _ ≤ 2 * C₀ + 1 := by omega
  exact hcard_le.trans hT_card

/-- **Theorem 4 (`theorem_sol_indicator_tilt_inverse_expectation`):**
    Exact `O(W)`-point indicator inverse-tilt peeling bound (`Wave 261C` Theorem 3(1)):
    for EVERY `L ≥ 1`, `W ≥ 1`, `C₀ : ℕ`, `δ ∈ (0, 1)`, and EVERY `α ∈ ℝ`,
    `2^{-L} ∑_{r=0}^{2^L - 1} h(α + r / 2^L)⁻¹ ≤ 1 + (δ / (1 - δ)) · ((2 C₀ + 1)(W + 1) / 2^L)`. -/
theorem theorem_sol_indicator_tilt_inverse_expectation
    (L W C₀ : ℕ) (hL : 1 ≤ L) (hW : 1 ≤ W) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (α : ℝ) :
    ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L),
      (solIndicatorTilt L W C₀ δ (α + (r : ℝ) / (2 : ℝ) ^ L))⁻¹ ≤
    1 + (δ / (1 - δ)) * (((2 * C₀ + 1 : ℕ) * (W + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L) := by
  have _ := hW
  set N : ℕ := 2 ^ L
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) L)
  have hNR_eq : (N : ℝ) = (2 : ℝ) ^ L := by dsimp [N]; push_cast; rfl
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  set Egrid : Finset ℕ :=
    (Finset.range N).filter (fun r : ℕ => α + (r : ℝ) / (2 : ℝ) ^ L ∈ solResUnion L W C₀)
  -- Exact identity: each point in `Egrid` contributes `1 + δ/(1-δ)`, outside contributes `1`.
  have hterm : ∀ r ∈ Finset.range N,
      (solIndicatorTilt L W C₀ δ (α + (r : ℝ) / (2 : ℝ) ^ L))⁻¹ =
      1 + if α + (r : ℝ) / (2 : ℝ) ^ L ∈ solResUnion L W C₀ then δ / (1 - δ) else 0 := by
    intro r _
    unfold solIndicatorTilt
    split_ifs
    · field_simp [h1d.ne']; ring
    · norm_num
  have hsum_exact :
      ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range N, (solIndicatorTilt L W C₀ δ (α + (r : ℝ) / (2 : ℝ) ^ L))⁻¹ =
      1 + (δ / (1 - δ)) * ((Egrid.card : ℝ) / (N : ℝ)) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
    have hEeq : (Finset.range N).filter (fun r : ℕ => α + (r : ℝ) / (2 : ℝ) ^ L ∈ solResUnion L W C₀) = Egrid := rfl
    rw [hEeq, ← hNR_eq]
    field_simp [hNposR.ne', h1d.ne']
  rw [hsum_exact, ← hNR_eq]
  -- Union bound: `Egrid.card ≤ (2 C₀ + 1) * (W + 1)`.
  have hsub : Egrid ⊆ (Finset.Icc 1 (W + 1)).biUnion
      (fun k => (Finset.range N).filter (fun r : ℕ => α + (r : ℝ) / (2 : ℝ) ^ L ∈ solResSet L C₀ k)) := by
    intro r hr
    obtain ⟨hrN, hrU⟩ := Finset.mem_filter.mp hr
    rw [solResUnion, Set.mem_iUnion] at hrU
    obtain ⟨k, hkU⟩ := hrU
    rw [Set.mem_iUnion] at hkU
    obtain ⟨hk, hrk⟩ := hkU
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hrN, hrk⟩⟩
  have hcard_ub : Egrid.card ≤ (2 * C₀ + 1) * (W + 1) := by
    calc Egrid.card
        ≤ ((Finset.Icc 1 (W + 1)).biUnion
            (fun k => (Finset.range N).filter (fun r : ℕ => α + (r : ℝ) / (2 : ℝ) ^ L ∈ solResSet L C₀ k))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.Icc 1 (W + 1),
            ((Finset.range N).filter (fun r : ℕ => α + (r : ℝ) / (2 : ℝ) ^ L ∈ solResSet L C₀ k)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Finset.Icc 1 (W + 1), (2 * C₀ + 1) :=
          Finset.sum_le_sum fun k _ => theorem_sol_resonance_count_le L C₀ k hL α
      _ = (W + 1) * (2 * C₀ + 1) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
      _ = (2 * C₀ + 1) * (W + 1) := mul_comm _ _
  have hcardR : (Egrid.card : ℝ) ≤ ((2 * C₀ + 1 : ℕ) * (W + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard_ub
  have hratio : (Egrid.card : ℝ) / (N : ℝ) ≤
      (((2 * C₀ + 1 : ℕ) * (W + 1 : ℕ) : ℝ) / (N : ℝ)) :=
    div_le_div_of_nonneg_right hcardR hNposR.le
  have hcoef : 0 ≤ δ / (1 - δ) := div_nonneg hδ0.le h1d.le
  nlinarith

private lemma eReal_neg_quarter_eq (n : ℤ) :
    eReal (-((n : ℝ) / 4)) = (-Complex.I) ^ n := by
  have h1 : eReal (-(1 / 4 : ℝ)) = -Complex.I := by
    unfold eReal
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-(1 / 4 : ℝ) : ℝ) : ℂ) =
        -(Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hpos : ∀ m : ℕ, eReal (-((m : ℝ) / 4)) = (-Complex.I) ^ m := fun m => by
    have : -((m : ℝ) / 4) = (m : ℝ) * (-(1 / 4 : ℝ)) := by ring
    rw [this, eReal_mul_nat, h1]
  cases n with
  | ofNat m =>
    simpa [zpow_natCast] using hpos m
  | negSucc m =>
    have hneg : -(((Int.negSucc m : ℤ) : ℝ) / 4) = -(-(((m + 1 : ℕ) : ℝ) / 4)) := by
      push_cast; ring
    rw [hneg, eReal_neg, hpos (m + 1), zpow_negSucc]

private lemma solBlockOp_L2_eval (r : ℕ) (j : ℤ) (hj : 1 ≤ j) :
    solBlockOp 2 1 ((r : ℝ) / 4) (fun s : ℤ => Complex.I ^ s) j =
      Complex.I ^ j *
        (1 - Complex.I * ((-Complex.I) ^ ((r : ℤ) * 3 ^ j.toNat) +
                          (-Complex.I) ^ ((r : ℤ) * (2 * 3 ^ j.toNat)))
         - (-Complex.I) ^ ((r : ℤ) * (5 * 3 ^ (j - 1).toNat))) := by
  unfold solBlockOp solBlockKernel
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  -- Explicitly classify the four walks `Fin 2 → Bool` by `solWeight`.
  let w00 : Fin 2 → Bool := ![false, false]
  let w10 : Fin 2 → Bool := ![true, false]
  let w01 : Fin 2 → Bool := ![false, true]
  let w11 : Fin 2 → Bool := ![true, true]
  have hF0 : Finset.univ.filter (fun w : Fin 2 → Bool => solWeight w = 0) = {w00} := by decide
  have hF1 : Finset.univ.filter (fun w : Fin 2 → Bool => solWeight w = 1) = {w10, w01} := by decide
  have hF2 : Finset.univ.filter (fun w : Fin 2 → Bool => solWeight w = 2) = {w11} := by decide
  have hE00 : solE 2 w00 = 0 := by decide
  have hE10 : solE 2 w10 = 2 := by decide
  have hE01 : solE 2 w01 = 1 := by decide
  have hE11 : solE 2 w11 = 5 := by decide
  have hne10 : w10 ≠ w01 := by decide
  rw [hF0, hF1, hF2, Finset.sum_singleton, Finset.sum_pair hne10, Finset.sum_singleton]
  rw [hE00, hE10, hE01, hE11]
  simp only [one_pow, one_mul, Nat.cast_zero, sub_zero, mul_zero, neg_zero, eReal_zero, mul_one,
    Nat.cast_ofNat, Nat.cast_one]
  -- Simplify powers of `I` and `3`.
  have hIj1 : Complex.I ^ (j - 1) = Complex.I ^ j * (-Complex.I) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    rw [sub_eq_add_neg, zpow_add₀ hI, zpow_neg_one, Complex.inv_I]
  have hIj2 : Complex.I ^ (j - 2) = Complex.I ^ j * (-1) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    rw [sub_eq_add_neg, zpow_add₀ hI]
    have h2 : Complex.I ^ (-2 : ℤ) = -1 := by
      rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, Complex.I_sq]; norm_num
    rw [h2]
  have hj_nat : (j : ℤ) = (j.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hj1_nat : j - 1 = ((j - 1).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have h3j : (3 : ℝ) ^ (j - 1 + 1) = ((3 ^ j.toNat : ℕ) : ℝ) := by
    conv_lhs => rw [sub_add_cancel, hj_nat, zpow_natCast]
    norm_cast
  have h3j1 : (3 : ℝ) ^ (j - 2 + 1) = ((3 ^ (j - 1).toNat : ℕ) : ℝ) := by
    have : j - 2 + 1 = j - 1 := by omega
    conv_lhs => rw [this, hj1_nat, zpow_natCast]
    norm_cast
  rw [hIj1, hIj2, h3j, h3j1]
  have he1 : eReal (-((r : ℝ) / 4 * ((3 ^ j.toNat : ℕ) : ℝ) * 2)) =
      (-Complex.I) ^ ((r : ℤ) * (2 * 3 ^ j.toNat)) := by
    have : -((r : ℝ) / 4 * ((3 ^ j.toNat : ℕ) : ℝ) * 2) =
        -((((r : ℤ) * (2 * 3 ^ j.toNat) : ℤ) : ℝ) / 4) := by push_cast; ring
    rw [this, eReal_neg_quarter_eq]
  have he2 : eReal (-((r : ℝ) / 4 * ((3 ^ j.toNat : ℕ) : ℝ))) =
      (-Complex.I) ^ ((r : ℤ) * 3 ^ j.toNat) := by
    have : -((r : ℝ) / 4 * ((3 ^ j.toNat : ℕ) : ℝ)) =
        -((((r : ℤ) * 3 ^ j.toNat : ℤ) : ℝ) / 4) := by push_cast; ring
    rw [this, eReal_neg_quarter_eq]
  have he3 : eReal (-((r : ℝ) / 4 * ((3 ^ (j - 1).toNat : ℕ) : ℝ) * 5)) =
      (-Complex.I) ^ ((r : ℤ) * (5 * 3 ^ (j - 1).toNat)) := by
    have : -((r : ℝ) / 4 * ((3 ^ (j - 1).toNat : ℕ) : ℝ) * 5) =
        -((((r : ℤ) * (5 * 3 ^ (j - 1).toNat) : ℤ) : ℝ) / 4) := by push_cast; ring
    rw [this, eReal_neg_quarter_eq]
  rw [he1, he2, he3]
  ring

private lemma negI_zpow_mod4 (a b : ℤ) (h : a % 4 = b % 4) :
    (-Complex.I) ^ a = (-Complex.I) ^ b := by
  have h4 : (-Complex.I) ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]
    calc (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [neg_sq, Complex.I_sq]
      _ = 1 := by norm_num
  have hdiv : (4 : ℤ) ∣ a - b := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨k, hk⟩ := hdiv
  have ha : a = b + 4 * k := by linarith
  have hne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  rw [ha, zpow_add₀ hne, zpow_mul, h4, one_zpow, mul_one]

private lemma norm_sq_solBlockOp_L2_pair (r : ℕ) (hr : r < 4) (j : ℤ) (hj : 1 ≤ j) :
    ‖solBlockOp 2 1 ((r : ℝ) / 4) (fun s : ℤ => Complex.I ^ s) j‖ ^ 2 +
    ‖solBlockOp 2 1 ((r : ℝ) / 4) (fun s : ℤ => Complex.I ^ s) (j + 1)‖ ^ 2 = 8 := by
  have hnorm_single : ∀ (k : ℤ), 1 ≤ k →
      ‖solBlockOp 2 1 ((r : ℝ) / 4) (fun s : ℤ => Complex.I ^ s) k‖ ^ 2 =
      if k.toNat % 2 = 0 then
        ‖(1 : ℂ) - Complex.I * ((-Complex.I) ^ (r : ℤ) + (-Complex.I) ^ (2 * (r : ℤ)))
          - (-Complex.I) ^ (3 * (r : ℤ))‖ ^ 2
      else
        ‖(1 : ℂ) - Complex.I * ((-Complex.I) ^ (3 * (r : ℤ)) + (-Complex.I) ^ (2 * (r : ℤ)))
          - (-Complex.I) ^ (r : ℤ)‖ ^ 2 := by
    intro k hk
    rw [solBlockOp_L2_eval r k hk, norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul]
    have h3mod : ∀ m : ℕ, (3 ^ m : ℤ) % 4 = if m % 2 = 0 then 1 else 3 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Int.mul_emod, ih]
        split_ifs with h1 h2 <;> omega
    have hk1_toNat : (k - 1).toNat = k.toNat - 1 := by omega
    have hk_pos : 1 ≤ k.toNat := by omega
    rw [hk1_toNat]
    have hm1 := h3mod k.toNat
    have hm2 := h3mod (k.toNat - 1)
    by_cases heven : k.toNat % 2 = 0
    · simp only [heven, ↓reduceIte]
      have hodd : (k.toNat - 1) % 2 ≠ 0 := by omega
      simp only [heven, ↓reduceIte] at hm1
      simp only [hodd, ↓reduceIte] at hm2
      have hA : (-Complex.I) ^ ((r : ℤ) * 3 ^ k.toNat) = (-Complex.I) ^ (r : ℤ) :=
        negI_zpow_mod4 _ _ (by rw [Int.mul_emod, hm1, mul_one, Int.emod_emod])
      have hB : (-Complex.I) ^ ((r : ℤ) * (2 * 3 ^ k.toNat)) = (-Complex.I) ^ (2 * (r : ℤ)) :=
        negI_zpow_mod4 _ _ (by
          rw [show (r : ℤ) * (2 * 3 ^ k.toNat) = 2 * (r : ℤ) * 3 ^ k.toNat by ring,
              Int.mul_emod, hm1, mul_one, Int.emod_emod])
      have hC : (-Complex.I) ^ ((r : ℤ) * (5 * 3 ^ (k.toNat - 1))) = (-Complex.I) ^ (3 * (r : ℤ)) :=
        negI_zpow_mod4 _ _ (by
          rw [show (r : ℤ) * (5 * 3 ^ (k.toNat - 1)) = (r : ℤ) * 5 * 3 ^ (k.toNat - 1) by ring,
              Int.mul_emod, hm2]
          omega)
      rw [hA, hB, hC]
    · simp only [heven, ↓reduceIte]
      have heven2 : (k.toNat - 1) % 2 = 0 := by omega
      simp only [heven, ↓reduceIte] at hm1
      simp only [heven2, ↓reduceIte] at hm2
      have hA : (-Complex.I) ^ ((r : ℤ) * 3 ^ k.toNat) = (-Complex.I) ^ (3 * (r : ℤ)) :=
        negI_zpow_mod4 _ _ (by rw [Int.mul_emod, hm1]; omega)
      have hB : (-Complex.I) ^ ((r : ℤ) * (2 * 3 ^ k.toNat)) = (-Complex.I) ^ (2 * (r : ℤ)) :=
        negI_zpow_mod4 _ _ (by
          rw [show (r : ℤ) * (2 * 3 ^ k.toNat) = (r : ℤ) * 2 * 3 ^ k.toNat by ring,
              Int.mul_emod, hm1]; omega)
      have hC : (-Complex.I) ^ ((r : ℤ) * (5 * 3 ^ (k.toNat - 1))) = (-Complex.I) ^ (r : ℤ) :=
        negI_zpow_mod4 _ _ (by
          rw [show (r : ℤ) * (5 * 3 ^ (k.toNat - 1)) = (r : ℤ) * 5 * 3 ^ (k.toNat - 1) by ring,
              Int.mul_emod, hm2]; omega)
      rw [hA, hB, hC]
  rw [hnorm_single j hj, hnorm_single (j + 1) (by omega)]
  have hpar : (j + 1).toNat % 2 = 0 ↔ j.toNat % 2 ≠ 0 := by omega
  have hpair_sum :
      ‖(1 : ℂ) - Complex.I * ((-Complex.I) ^ (r : ℤ) + (-Complex.I) ^ (2 * (r : ℤ)))
        - (-Complex.I) ^ (3 * (r : ℤ))‖ ^ 2 +
      ‖(1 : ℂ) - Complex.I * ((-Complex.I) ^ (3 * (r : ℤ)) + (-Complex.I) ^ (2 * (r : ℤ)))
        - (-Complex.I) ^ (r : ℤ)‖ ^ 2 = 8 := by
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · -- r = 0: `‖-2I‖² + ‖-2I‖² = 4 + 4 = 8`
      have h0 : (1 : ℂ) - Complex.I * (1 + 1) - 1 = (-2 : ℂ) * Complex.I := by ring
      simp only [Nat.cast_zero, mul_zero, zpow_zero, h0, norm_mul, Complex.norm_I, mul_one]
      norm_num
    · -- r = 1: `‖0‖² + ‖2 + 2I‖² = 0 + 8 = 8`
      have ha : (1 : ℂ) - Complex.I * ((-Complex.I) ^ (1 : ℤ) + (-Complex.I) ^ (2 : ℤ))
          - (-Complex.I) ^ (3 : ℤ) = 0 := by
        rw [zpow_one, show (2 : ℤ) = (2 : ℕ) from rfl, show (3 : ℤ) = (3 : ℕ) from rfl,
            zpow_natCast, zpow_natCast]
        have h2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
        have h3 : (-Complex.I) ^ 3 = Complex.I := by
          rw [pow_succ, h2]; ring
        rw [h2, h3]; linear_combination Complex.I_sq
      have hb : (1 : ℂ) - Complex.I * ((-Complex.I) ^ (3 : ℤ) + (-Complex.I) ^ (2 : ℤ))
          - (-Complex.I) ^ (1 : ℤ) = 2 + 2 * Complex.I := by
        rw [zpow_one, show (2 : ℤ) = (2 : ℕ) from rfl, show (3 : ℤ) = (3 : ℕ) from rfl,
            zpow_natCast, zpow_natCast]
        have h2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
        have h3 : (-Complex.I) ^ 3 = Complex.I := by rw [pow_succ, h2]; ring
        rw [h2, h3]; linear_combination -Complex.I_sq
      have hnorm : ‖(2 : ℂ) + 2 * Complex.I‖ ^ 2 = 8 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
      simp only [Nat.cast_one, mul_one]
      rw [ha, hb, norm_zero, zero_pow (by decide), zero_add, hnorm]
    · -- r = 2: `‖2‖² + ‖2‖² = 4 + 4 = 8`
      have h2 : (-Complex.I) ^ (2 : ℤ) = -1 := by
        rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, neg_sq, Complex.I_sq]
      have h4 : (-Complex.I) ^ (4 : ℤ) = 1 := by
        rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast,
            show (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 by ring, neg_sq, Complex.I_sq]; norm_num
      have h6 : (-Complex.I) ^ (6 : ℤ) = -1 := by
        rw [show (6 : ℤ) = 4 + 2 by norm_num, zpow_add₀ (neg_ne_zero.mpr Complex.I_ne_zero),
            h4, h2, one_mul]
      simp only [Nat.cast_ofNat]
      norm_num only
      rw [h2, h4, h6]
      have hev : (1 : ℂ) - Complex.I * (-1 + 1) - -1 = 2 := by ring
      rw [hev]; norm_num
    · -- r = 3: `‖2 + 2I‖² + ‖0‖² = 8 + 0 = 8`
      have h3 : (-Complex.I) ^ (3 : ℤ) = Complex.I := by
        rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, pow_succ, neg_sq, Complex.I_sq]; ring
      have h6 : (-Complex.I) ^ (6 : ℤ) = -1 := by
        rw [show (6 : ℤ) = 3 + 3 by norm_num, zpow_add₀ (neg_ne_zero.mpr Complex.I_ne_zero),
            h3, ← sq, Complex.I_sq]
      have h9 : (-Complex.I) ^ (9 : ℤ) = -Complex.I := by
        rw [show (9 : ℤ) = 6 + 3 by norm_num, zpow_add₀ (neg_ne_zero.mpr Complex.I_ne_zero),
            h6, h3]; ring
      simp only [Nat.cast_ofNat]
      norm_num only
      rw [h3, h6, h9]
      have ha : (1 : ℂ) - Complex.I * (Complex.I + -1) - -Complex.I = 2 + 2 * Complex.I := by
        linear_combination -Complex.I_sq
      have hb : (1 : ℂ) - Complex.I * (-Complex.I + -1) - Complex.I = 0 := by
        linear_combination Complex.I_sq
      have hnorm : ‖(2 : ℂ) + 2 * Complex.I‖ ^ 2 = 8 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
      rw [ha, hb, hnorm, norm_zero, zero_pow (by decide), add_zero]
  by_cases he : j.toNat % 2 = 0
  · have hne : ¬ (j + 1).toNat % 2 = 0 := by omega
    simp only [he, hne, ↓reduceIte]
    exact hpair_sum
  · have he1 : (j + 1).toNat % 2 = 0 := by omega
    simp only [he, he1, ↓reduceIte]
    rw [add_comm]
    exact hpair_sum

/-- **Theorem 5 (`theorem_sol_L2_exact_flatness_witness`):**
    Exact `L = 2, u = 1` flatness witness (`Wave 261C` Theorem 1(3)):
    on the period-`4` vector `v(s) = i^s`, for EVERY `r ∈ {0, 1, 2, 3}` and EVERY 4-point
    window `[j₀, j₀ + 4)` (`j₀ ≥ 1`),
    `∑_{j = j₀}^{j₀ + 3} ‖(B_2(r / 4) v)(j)‖² = 4 · ∑_{j = j₀}^{j₀ + 3} ‖v(j)‖² = 16` identically! -/
theorem theorem_sol_L2_exact_flatness_witness (r : ℕ) (hr : r < 4) (j₀ : ℤ) (hj₀ : 1 ≤ j₀) :
    ∑ j ∈ Finset.Ico j₀ (j₀ + 4),
      ‖solBlockOp 2 1 ((r : ℝ) / 4) (fun s : ℤ => Complex.I ^ s) j‖ ^ 2 =
    4 * ∑ j ∈ Finset.Ico j₀ (j₀ + 4), ‖(Complex.I : ℂ) ^ j‖ ^ 2 := by
  have hIco : Finset.Ico j₀ (j₀ + 4) = {j₀, j₀ + 1, j₀ + 2, j₀ + 3} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIco]
  have hsum_lhs :
      ∑ j ∈ ({j₀, j₀ + 1, j₀ + 2, j₀ + 3} : Finset ℤ),
        ‖solBlockOp 2 1 ((r : ℝ) / 4) (fun s : ℤ => Complex.I ^ s) j‖ ^ 2 =
      (‖solBlockOp 2 1 ((r : ℝ) / 4) (fun s : ℤ => Complex.I ^ s) j₀‖ ^ 2 +
       ‖solBlockOp 2 1 ((r : ℝ) / 4) (fun s : ℤ => Complex.I ^ s) (j₀ + 1)‖ ^ 2) +
      (‖solBlockOp 2 1 ((r : ℝ) / 4) (fun s : ℤ => Complex.I ^ s) (j₀ + 2)‖ ^ 2 +
       ‖solBlockOp 2 1 ((r : ℝ) / 4) (fun s : ℤ => Complex.I ^ s) (j₀ + 3)‖ ^ 2) := by
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  have hsum_rhs :
      ∑ j ∈ ({j₀, j₀ + 1, j₀ + 2, j₀ + 3} : Finset ℤ), ‖(Complex.I : ℂ) ^ j‖ ^ 2 = 4 := by
    have h1 : ∀ j : ℤ, ‖(Complex.I : ℂ) ^ j‖ ^ 2 = 1 := fun j => by
      rw [norm_zpow, Complex.norm_I, one_zpow, one_pow]
    simp_rw [h1]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_singleton]
    norm_num
  rw [hsum_lhs, hsum_rhs, norm_sq_solBlockOp_L2_pair r hr j₀ hj₀]
  have h2 := norm_sq_solBlockOp_L2_pair r hr (j₀ + 2) (by omega)
  rw [show j₀ + 2 + 1 = j₀ + 3 by omega] at h2
  rw [h2]; norm_num

end Pillar1SOL

/-! ============================================================================================
## PILLAR 2: 3-Line Zero-Phase Unconditional Parseval Rajchman (`O(m^{-1/4})`)
## & Exact `2`-Adic Bit-Run Equivalence (`Wave 261B` Theorems 1–2)
============================================================================================ -/

section Pillar2RajchmanAndBitRun

/-- Lifting-the-Exponent identity for base `2` and prime `3`:
    `2 ^ (2 * 3^k) = 1 + c * 3^(k + 1)` with `3 ∤ c`. -/
private lemma two_pow_two_mul_three_pow (k : ℕ) :
    ∃ c : ℕ, ¬ (3 ∣ c) ∧ 2 ^ (2 * 3 ^ k) = 1 + c * 3 ^ (k + 1) := by
  induction k with
  | zero => exact ⟨1, by decide, by norm_num⟩
  | succ k ih =>
    obtain ⟨c, hc, hpow⟩ := ih
    refine ⟨c + c ^ 2 * 3 ^ (k + 1) + c ^ 3 * 3 ^ (2 * k + 1), ?_, ?_⟩
    · intro hdvd
      have hd1 : 3 ∣ c ^ 2 * 3 ^ (k + 1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      have hd2 : 3 ∣ c ^ 3 * 3 ^ (2 * k + 1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      have hd12 : 3 ∣ c ^ 2 * 3 ^ (k + 1) + c ^ 3 * 3 ^ (2 * k + 1) := dvd_add hd1 hd2
      rw [add_assoc] at hdvd
      exact hc ((Nat.dvd_add_left hd12).mp hdvd)
    · calc 2 ^ (2 * 3 ^ (k + 1))
          = (2 ^ (2 * 3 ^ k)) ^ 3 := by rw [← pow_mul]; congr 1; ring
        _ = (1 + c * 3 ^ (k + 1)) ^ 3 := by rw [hpow]
        _ = 1 + (c + c ^ 2 * 3 ^ (k + 1) + c ^ 3 * 3 ^ (2 * k + 1)) * 3 ^ (k + 2) := by
            have h1 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ]; ring
            have h3 : 3 ^ (2 * k + 1) * 3 ^ (k + 2) = (3 ^ (k + 1)) ^ 3 := by
              rw [← pow_add, ← pow_mul]; congr 1; omega
            calc (1 + c * 3 ^ (k + 1)) ^ 3
                = 1 + c * (3 * 3 ^ (k + 1)) + c ^ 2 * 3 ^ (k + 1) * (3 * 3 ^ (k + 1)) +
                    c ^ 3 * (3 ^ (k + 1)) ^ 3 := by ring
              _ = 1 + c * 3 ^ (k + 2) + c ^ 2 * 3 ^ (k + 1) * 3 ^ (k + 2) +
                    c ^ 3 * (3 ^ (2 * k + 1) * 3 ^ (k + 2)) := by rw [← h1, ← h3]
              _ = 1 + (c + c ^ 2 * 3 ^ (k + 1) + c ^ 3 * 3 ^ (2 * k + 1)) * 3 ^ (k + 2) := by ring

/-- Exact multiplicative order of `2` modulo `3^n` (`n ≥ 1`): `orderOf (2 : ZMod (3^n)) = 2 * 3^(n - 1)`. -/
theorem theorem_orderOf_two_three_pow (n : ℕ) (hn : 1 ≤ n) :
    orderOf (2 : ZMod (3 ^ n)) = 2 * 3 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨c, hc, hpow⟩ := two_pow_two_mul_three_pow k
  have h1 : (2 : ZMod (3 ^ (k + 1))) ^ (2 * 3 ^ k) = 1 := by
    have h3zero : ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1))) = 0 := ZMod.natCast_self _
    have : ((2 ^ (2 * 3 ^ k) : ℕ) : ZMod (3 ^ (k + 1))) = 1 := by
      rw [hpow, Nat.cast_add, Nat.cast_one, Nat.cast_mul, h3zero, mul_zero, add_zero]
    simpa using this
  have hdvd : orderOf (2 : ZMod (3 ^ (k + 1))) ∣ 2 * 3 ^ k := orderOf_dvd_of_pow_eq_one h1
  -- `2` cannot have order dividing `3^k` (since `2^(3^k) ≡ (-1)^(odd) = -1 ≠ 1 (mod 3)`).
  have hnot_odd : ¬ (orderOf (2 : ZMod (3 ^ (k + 1))) ∣ 3 ^ k) := by
    intro hd
    have hpow3 : (2 : ZMod (3 ^ (k + 1))) ^ (3 ^ k) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hd
    have hmod3 : (2 : ZMod 3) ^ (3 ^ k) = 1 := by
      have hcast := congrArg (ZMod.castHom (dvd_pow_self 3 (by omega : k + 1 ≠ 0)) (ZMod 3)) hpow3
      rwa [map_pow, map_ofNat, map_one] at hcast
    have h2eq : (2 : ZMod 3) = -1 := by decide
    have hodd : Odd (3 ^ k) := (by decide : Odd 3).pow
    rw [h2eq, hodd.neg_one_pow] at hmod3
    exact (by decide : (-1 : ZMod 3) ≠ 1) hmod3
  -- For `k ≥ 1`, `2` cannot have order dividing `2 * 3^(k - 1)` by LTE.
  have hnot_prev : ∀ j : ℕ, k = j + 1 → ¬ (orderOf (2 : ZMod (3 ^ (k + 1))) ∣ 2 * 3 ^ j) := by
    intro j hkj hd
    subst hkj
    have hpowj : (2 : ZMod (3 ^ (j + 2))) ^ (2 * 3 ^ j) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hd
    obtain ⟨c₀, hc₀, hpow₀⟩ := two_pow_two_mul_three_pow j
    have hzero : ((c₀ * 3 ^ (j + 1) : ℕ) : ZMod (3 ^ (j + 2))) = 0 := by
      have hcast : ((2 ^ (2 * 3 ^ j) : ℕ) : ZMod (3 ^ (j + 2))) = 1 := by simpa using hpowj
      rw [hpow₀, Nat.cast_add, Nat.cast_one] at hcast
      linear_combination hcast
    have hdvdZ : 3 ^ (j + 2) ∣ c₀ * 3 ^ (j + 1) := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    rw [pow_succ, mul_comm c₀ (3 ^ (j + 1))] at hdvdZ
    have h3c₀ : 3 ∣ c₀ :=
      (Nat.mul_dvd_mul_iff_left (pow_pos (by omega : 0 < 3) (j + 1))).mp hdvdZ
    exact hc₀ h3c₀
  -- Every divisor of `2 * 3^k` is of the form `a * 3^b` with `a ∣ 2, b ≤ k`.
  have hprime3 : Nat.Prime 3 := by decide
  have h2dvd : 2 ∣ orderOf (2 : ZMod (3 ^ (k + 1))) := by
    by_contra h2n
    have hcop : Nat.Coprime (orderOf (2 : ZMod (3 ^ (k + 1)))) 2 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2n |>.symm
    exact hnot_odd (hcop.dvd_of_dvd_mul_left hdvd)
  obtain ⟨m, hm⟩ := h2dvd
  have hmdvd : m ∣ 3 ^ k := by
    rw [hm] at hdvd
    exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdvd
  obtain ⟨j, hjle, rfl⟩ := (Nat.dvd_prime_pow hprime3).mp hmdvd
  by_cases hjk : j = k
  · rw [hm, hjk]
  · have hjlt : j < k := lt_of_le_of_ne hjle hjk
    obtain ⟨t, ht⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    have hjle' : j ≤ t := by omega
    have hdivt : orderOf (2 : ZMod (3 ^ (k + 1))) ∣ 2 * 3 ^ t := by
      rw [hm]
      exact Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 hjle')
    exact absurd hdivt (hnot_prev t ht)

/-- Exact Parseval identity for `syrL2Sq 3 (1/2) n` in terms of `syrHatBiased 3 (1/2) n`. -/
theorem theorem_syrL2Sq_eq_sum_norm_sq_syrHat (n : ℕ) :
    syrL2Sq 3 (1 / 2) n = ∑ ξ : ZMod (3 ^ n), ‖syrHatBiased 3 (1 / 2) n ξ‖ ^ 2 := by
  have h3pos : 0 < 3 ^ n := pow_pos (by omega) n
  have h3neC : ((3 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  -- Character orthogonality on `ZMod (3^n)`: `∑ ξ, eQ 3 n (ξ * z) = if z = 0 then 3^n else 0`.
  have horth : ∀ z : ZMod (3 ^ n),
      ∑ ξ : ZMod (3 ^ n), eQ 3 n (ξ * z) = if z = 0 then ((3 : ℂ) ^ n) else 0 := by
    intro z
    have hterm : ∀ ξ : ZMod (3 ^ n),
        eQ 3 n (ξ * z) = eReal ((ξ.val : ℝ) * (((z.val : ℤ) : ℝ) / ((3 ^ n : ℕ) : ℝ))) := fun ξ => by
      change eReal (((ξ * z).val : ℝ) / (3 : ℝ) ^ n) =
        eReal ((ξ.val : ℝ) * (((z.val : ℤ) : ℝ) / ((3 ^ n : ℕ) : ℝ)))
      have hval : ((ξ * z).val : ℤ) ≡ (ξ.val : ℤ) * (z.val : ℤ) [ZMOD (3 ^ n : ℕ)] := by
        rw [ZMod.val_mul, Int.natCast_mod, Nat.cast_mul]
        exact Int.mod_modEq _ _
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hval.symm
      have harg : (((ξ * z).val : ℝ) / (3 : ℝ) ^ n) =
          (ξ.val : ℝ) * (((z.val : ℤ) : ℝ) / ((3 ^ n : ℕ) : ℝ)) + (q : ℝ) := by
        have hqR : ((ξ * z).val : ℝ) = (ξ.val : ℝ) * (z.val : ℝ) + (3 : ℝ) ^ n * (q : ℝ) := by
          have : ((ξ * z).val : ℤ) = (ξ.val : ℤ) * (z.val : ℤ) + (3 ^ n : ℕ) * q := by linarith
          exact_mod_cast this
        have h3neR : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
        rw [hqR]; push_cast; field_simp [h3neR]
      rw [harg, eReal_add_int]
    simp_rw [hterm]
    have hsum_range : ∑ ξ : ZMod (3 ^ n), eReal ((ξ.val : ℝ) * (((z.val : ℤ) : ℝ) / ((3 ^ n : ℕ) : ℝ))) =
        ∑ r ∈ Finset.range (3 ^ n), eReal ((r : ℝ) * (((z.val : ℤ) : ℝ) / ((3 ^ n : ℕ) : ℝ))) := by
      refine Finset.sum_bij (fun (ξ : ZMod (3 ^ n)) _ => ξ.val) ?_ ?_ ?_ ?_
      · intro ξ _; exact Finset.mem_range.mpr (ZMod.val_lt ξ)
      · intro a _ b _ h; exact ZMod.val_injective (3 ^ n) h
      · intro r hr
        refine ⟨(r : ZMod (3 ^ n)), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
      · intro _ _; rfl
    rw [hsum_range]
    by_cases hz : z = 0
    · subst hz
      simp [ZMod.val_zero, eReal_zero]
    · simp only [hz, ↓reduceIte]
      have hndvd : ¬ (((3 ^ n : ℕ) : ℤ) ∣ (z.val : ℤ)) := by
        intro hd
        have hdN : 3 ^ n ∣ z.val := Int.ofNat_dvd.mp hd
        have hlt : z.val < 3 ^ n := ZMod.val_lt z
        have h0 : z.val = 0 := Nat.eq_zero_of_dvd_of_lt hdN hlt
        exact hz (ZMod.val_injective (3 ^ n) (by simpa [ZMod.val_zero] using h0))
      exact sum_range_eReal_div_eq_zero h3pos hndvd (dvd_refl _)
  -- Lift equality to `ℂ` and apply character orthogonality.
  suffices hC : ((∑ ξ : ZMod (3 ^ n), ‖syrHatBiased 3 (1 / 2) n ξ‖ ^ 2 : ℝ) : ℂ) =
      ((syrL2Sq 3 (1 / 2) n : ℝ) : ℂ) by
    exact (Complex.ofReal_injective hC).symm
  have hhat : ∀ ξ : ZMod (3 ^ n),
      syrHatBiased 3 (1 / 2) n ξ = ∑ y : ZMod (3 ^ n), (syrDistBiased 3 (1 / 2) n y : ℂ) * eQ 3 n (ξ * y) := by
    intro ξ
    unfold syrHatBiased
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    change Complex.exp (2 * Real.pi * Complex.I * (((ξ.val * y.val : ℕ) : ℝ) : ℂ) / ((3 : ℝ) ^ n : ℂ)) =
      eReal (((ξ * y).val : ℝ) / (3 : ℝ) ^ n)
    have hval : ((ξ * y).val : ℤ) ≡ (ξ.val : ℤ) * (y.val : ℤ) [ZMOD (3 ^ n : ℕ)] := by
      rw [ZMod.val_mul, Int.natCast_mod, Nat.cast_mul]; exact Int.mod_modEq _ _
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hval.symm
    have hqR : ((ξ * y).val : ℝ) = (ξ.val : ℝ) * (y.val : ℝ) + (3 : ℝ) ^ n * (q : ℝ) := by
      have : ((ξ * y).val : ℤ) = (ξ.val : ℤ) * (y.val : ℤ) + (3 ^ n : ℕ) * q := by linarith
      exact_mod_cast this
    have h3neR : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have harg : (((ξ.val * y.val : ℕ) : ℝ) / (3 : ℝ) ^ n) =
        (((ξ * y).val : ℝ) / (3 : ℝ) ^ n) + ((-q : ℤ) : ℝ) := by
      rw [hqR]; push_cast; field_simp [h3neR]; ring
    have hexp := eReal_add_int (((ξ * y).val : ℝ) / (3 : ℝ) ^ n) (-q)
    rw [← harg] at hexp
    rw [← hexp]
    unfold eReal
    congr 1; push_cast; ring
  have hconj_eQ : ∀ z : ZMod (3 ^ n), starRingEnd ℂ (eQ 3 n z) = eQ 3 n (-z) := fun z => by
    change starRingEnd ℂ (eReal ((z.val : ℝ) / (3 : ℝ) ^ n)) = eReal (((-z).val : ℝ) / (3 : ℝ) ^ n)
    rw [eReal_conj]
    have hval : ((-z).val : ℤ) ≡ -(z.val : ℤ) [ZMOD (3 ^ n : ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast; simp
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hval.symm
    have h3neR : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have harg : -((z.val : ℝ) / (3 : ℝ) ^ n) =
        (((-z).val : ℝ) / (3 : ℝ) ^ n) + ((-q : ℤ) : ℝ) := by
      have hqR : ((-z).val : ℝ) = -(z.val : ℝ) + (3 : ℝ) ^ n * (q : ℝ) := by
        have : ((-z).val : ℤ) = -(z.val : ℤ) + (3 ^ n : ℕ) * q := by linarith
        exact_mod_cast this
      rw [hqR]; push_cast; field_simp [h3neR]; ring
    rw [harg, eReal_add_int]
  have heQ_add : ∀ a b : ZMod (3 ^ n), eQ 3 n a * eQ 3 n b = eQ 3 n (a + b) := fun a b => by
    unfold eQ
    change eReal ((a.val : ℝ) / (3 : ℝ) ^ n) * eReal ((b.val : ℝ) / (3 : ℝ) ^ n) =
      eReal (((a + b).val : ℝ) / (3 : ℝ) ^ n)
    rw [← eReal_add]
    have hval : ((a + b).val : ℤ) ≡ (a.val : ℤ) + (b.val : ℤ) [ZMOD (3 ^ n : ℕ)] := by
      rw [ZMod.val_add, Int.natCast_mod, Nat.cast_add]; exact Int.mod_modEq _ _
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hval.symm
    have h3neR : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have harg : (a.val : ℝ) / (3 : ℝ) ^ n + (b.val : ℝ) / (3 : ℝ) ^ n =
        (((a + b).val : ℝ) / (3 : ℝ) ^ n) + ((-q : ℤ) : ℝ) := by
      have hqR : ((a + b).val : ℝ) = (a.val : ℝ) + (b.val : ℝ) + (3 : ℝ) ^ n * (q : ℝ) := by
        have : ((a + b).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) + (3 ^ n : ℕ) * q := by linarith
        exact_mod_cast this
      rw [hqR]; push_cast; field_simp [h3neR]; ring
    rw [harg, eReal_add_int]
  push_cast
  have hterm_sq : ∀ ξ : ZMod (3 ^ n),
      (‖syrHatBiased 3 (1 / 2) n ξ‖ : ℂ) ^ 2 =
      ∑ x : ZMod (3 ^ n), ∑ y : ZMod (3 ^ n),
        (syrDistBiased 3 (1 / 2) n x : ℂ) * (syrDistBiased 3 (1 / 2) n y : ℂ) * eQ 3 n (ξ * (x - y)) := by
    intro ξ
    have h1 : (‖syrHatBiased 3 (1 / 2) n ξ‖ : ℂ) ^ 2 =
        syrHatBiased 3 (1 / 2) n ξ * starRingEnd ℂ (syrHatBiased 3 (1 / 2) n ξ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [h1, hhat ξ, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, Complex.conj_ofReal, hconj_eQ]
    calc (syrDistBiased 3 (1 / 2) n x : ℂ) * eQ 3 n (ξ * x) *
          ((syrDistBiased 3 (1 / 2) n y : ℂ) * eQ 3 n (-(ξ * y)))
        = (syrDistBiased 3 (1 / 2) n x : ℂ) * (syrDistBiased 3 (1 / 2) n y : ℂ) *
          (eQ 3 n (ξ * x) * eQ 3 n (-(ξ * y))) := by ring
      _ = (syrDistBiased 3 (1 / 2) n x : ℂ) * (syrDistBiased 3 (1 / 2) n y : ℂ) *
          eQ 3 n (ξ * (x - y)) := by rw [heQ_add]; congr 2; ring
  simp_rw [hterm_sq]
  rw [Finset.sum_comm]
  have hswap2 : ∑ x : ZMod (3 ^ n), ∑ ξ : ZMod (3 ^ n), ∑ y : ZMod (3 ^ n),
        (syrDistBiased 3 (1 / 2) n x : ℂ) * (syrDistBiased 3 (1 / 2) n y : ℂ) * eQ 3 n (ξ * (x - y)) =
      ∑ x : ZMod (3 ^ n), ∑ y : ZMod (3 ^ n),
        (syrDistBiased 3 (1 / 2) n x : ℂ) * (syrDistBiased 3 (1 / 2) n y : ℂ) *
          ∑ ξ : ZMod (3 ^ n), eQ 3 n (ξ * (x - y)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  rw [hswap2]
  simp_rw [horth]
  have hdiag : ∀ x : ZMod (3 ^ n),
      ∑ y : ZMod (3 ^ n),
        (syrDistBiased 3 (1 / 2) n x : ℂ) * (syrDistBiased 3 (1 / 2) n y : ℂ) *
          (if x - y = 0 then ((3 : ℂ) ^ n) else 0) =
      ((3 : ℂ) ^ n) * (syrDistBiased 3 (1 / 2) n x : ℂ) ^ 2 := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp [sq]; ring
    · intro y _ hyx
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ x) hnot
  simp_rw [hdiag, ← Finset.mul_sum]
  unfold syrL2Sq
  push_cast
  rfl

/-- Projection invariance of `syrHatBiased 3 (1/2)`: frequency `3 * η` drops one level. -/
private lemma syrHatBiased_three_mul (n : ℕ) (η : ZMod (3 ^ n)) :
    syrHatBiased 3 (1 / 2) (n + 1) ((3 * η.val : ℕ) : ZMod (3 ^ (n + 1))) =
      syrHatBiased 3 (1 / 2) n η := by
  have hρ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hodd3 : Odd 3 := by decide
  have hle : n ≤ n + 1 := Nat.le_succ n
  unfold syrHatBiased
  have hfiber : ∀ z : ZMod (3 ^ n),
      syrDistBiased 3 (1 / 2) n z =
        ∑ y : ZMod (3 ^ (n + 1)), if projHom 3 hle y = z then syrDistBiased 3 (1 / 2) (n + 1) y else 0 :=
    fun z => (sum_fiber_syrDistBiased hodd3 hρ0 hρ1 hle z).symm
  have hphase : ∀ y : ZMod (3 ^ (n + 1)),
      Complex.exp (2 * Real.pi * Complex.I *
        (((((3 * η.val : ℕ) : ZMod (3 ^ (n + 1))).val * y.val : ℕ) : ℝ) : ℂ) / ((3 : ℝ) ^ (n + 1) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I *
        (((η.val * (projHom 3 hle y).val : ℕ) : ℝ) : ℂ) / ((3 : ℝ) ^ n : ℂ)) := by
    intro y
    have hη_lt : 3 * η.val < 3 ^ (n + 1) := by
      rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt η) (by omega)
    have hv1 : (((3 * η.val : ℕ) : ZMod (3 ^ (n + 1))).val) = 3 * η.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hη_lt]
    have hproj_val : (projHom 3 hle y).val = y.val % 3 ^ n := by
      unfold projHom
      have : (ZMod.castHom (Nat.pow_dvd_pow 3 hle) (ZMod (3 ^ n))) y = (y.val : ZMod (3 ^ n)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val y]
        exact map_natCast _ y.val
      rw [this, ZMod.val_natCast]
    rw [hv1, hproj_val]
    have hdiv : y.val = y.val % 3 ^ n + 3 ^ n * (y.val / 3 ^ n) := (Nat.mod_add_div y.val (3 ^ n)).symm
    have h3neR : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    set k0 : ℤ := ((η.val * (y.val / 3 ^ n) : ℕ) : ℤ)
    have harg :
        ((3 * η.val * y.val : ℕ) : ℝ) / (3 : ℝ) ^ (n + 1) =
        ((η.val * (y.val % 3 ^ n) : ℕ) : ℝ) / (3 : ℝ) ^ n + (k0 : ℝ) := by
      have hdivR : (y.val : ℝ) = ((y.val % 3 ^ n : ℕ) : ℝ) + (3 : ℝ) ^ n * ((y.val / 3 ^ n : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      have hk0R : (k0 : ℝ) = (η.val : ℝ) * ((y.val / 3 ^ n : ℕ) : ℝ) := by
        dsimp [k0]; push_cast; rfl
      have h3pow : (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n := pow_succ' 3 n
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hdivR, hk0R, h3pow]
      field_simp [h3neR]
      push_cast; ring
    have hexp := eReal_add_int (((η.val * (y.val % 3 ^ n) : ℕ) : ℝ) / (3 : ℝ) ^ n) k0
    rw [← harg] at hexp
    unfold eReal at hexp
    convert hexp using 2 <;> (push_cast; ring)
  have hsum_eq : ∑ y : ZMod (3 ^ (n + 1)),
        (syrDistBiased 3 (1 / 2) (n + 1) y : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((((3 * η.val : ℕ) : ZMod (3 ^ (n + 1))).val * y.val : ℕ) : ℝ) : ℂ) / ((3 : ℝ) ^ (n + 1) : ℂ)) =
      ∑ y : ZMod (3 ^ (n + 1)),
        (syrDistBiased 3 (1 / 2) (n + 1) y : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((η.val * (projHom 3 hle y).val : ℕ) : ℝ) : ℂ) / ((3 : ℝ) ^ n : ℂ)) :=
    Finset.sum_congr rfl fun y _ => by rw [hphase y]
  change ∑ y : ZMod (3 ^ (n + 1)),
        (syrDistBiased 3 (1 / 2) (n + 1) y : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((((3 * η.val : ℕ) : ZMod (3 ^ (n + 1))).val * y.val : ℕ) : ℝ) : ℂ) / ((3 : ℝ) ^ (n + 1) : ℂ)) = _
  rw [hsum_eq]
  calc ∑ y : ZMod (3 ^ (n + 1)),
        (syrDistBiased 3 (1 / 2) (n + 1) y : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((η.val * (projHom 3 hle y).val : ℕ) : ℝ) : ℂ) / ((3 : ℝ) ^ n : ℂ))
      = ∑ z : ZMod (3 ^ n), ∑ y : ZMod (3 ^ (n + 1)),
          if projHom 3 hle y = z then
            (syrDistBiased 3 (1 / 2) (n + 1) y : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I *
                (((η.val * z.val : ℕ) : ℝ) : ℂ) / ((3 : ℝ) ^ n : ℂ))
          else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (projHom 3 hle y)]
        · simp
        · intro z _ hne; simp [hne.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    _ = ∑ z : ZMod (3 ^ n), (syrDistBiased 3 (1 / 2) n z : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((η.val * z.val : ℕ) : ℝ) : ℂ) / ((3 : ℝ) ^ n : ℂ)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hfiber z, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp

/-- Exact single-orbit primitive shell Parseval energy identity (`Wave 261B` `(1.1)`):
    `∑_{ξ : ZMod (3^n), 3 ∤ ξ.val} ‖syrHatBiased 3 (1/2) n ξ‖² = pairExcess 3 2 n` (`n ≥ 1`). -/
theorem theorem_primitive_shell_energy_eq_pairExcess (n : ℕ) (hn : 1 ≤ n) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ n) => ¬ (3 ∣ ξ.val)),
      ‖syrHatBiased 3 (1 / 2) n ξ‖ ^ 2 = pairExcess 3 2 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hrec := theorem_pair_corr_recursion (q := 3) (by decide : Odd 3) (by omega)
    (s := 2) (by norm_num) m
  have hα : pairAlpha 3 2 = 1 := by unfold pairAlpha; norm_num
  rw [hα, one_mul] at hrec
  rw [theorem_syrL2Sq_eq_sum_norm_sq_syrHat (m + 1),
      theorem_syrL2Sq_eq_sum_norm_sq_syrHat m] at hrec
  have hsplit : ∑ ξ : ZMod (3 ^ (m + 1)), ‖syrHatBiased 3 (1 / 2) (m + 1) ξ‖ ^ 2 =
      (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ (m + 1)) => 3 ∣ ξ.val),
        ‖syrHatBiased 3 (1 / 2) (m + 1) ξ‖ ^ 2) +
      (∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ (m + 1)) => ¬ (3 ∣ ξ.val)),
        ‖syrHatBiased 3 (1 / 2) (m + 1) ξ‖ ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun ξ : ZMod (3 ^ (m + 1)) => 3 ∣ ξ.val) _).symm
  have hmult : ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ (m + 1)) => 3 ∣ ξ.val),
      ‖syrHatBiased 3 (1 / 2) (m + 1) ξ‖ ^ 2 =
      ∑ η : ZMod (3 ^ m), ‖syrHatBiased 3 (1 / 2) m η‖ ^ 2 := by
    refine Finset.sum_bij (fun (ξ : ZMod (3 ^ (m + 1))) _ => ((ξ.val / 3 : ℕ) : ZMod (3 ^ m))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb heq
      have hda : 3 ∣ a.val := (Finset.mem_filter.mp ha).2
      have hdb : 3 ∣ b.val := (Finset.mem_filter.mp hb).2
      have ha_lt : a.val / 3 < 3 ^ m := by
        have h1 : a.val < 3 ^ (m + 1) := ZMod.val_lt a
        have h2 : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        omega
      have hb_lt : b.val / 3 < 3 ^ m := by
        have h1 : b.val < 3 ^ (m + 1) := ZMod.val_lt b
        have h2 : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        omega
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hval
      apply ZMod.val_injective (3 ^ (m + 1))
      have ha_eq : 3 * (a.val / 3) = a.val := Nat.mul_div_cancel' hda
      have hb_eq : 3 * (b.val / 3) = b.val := Nat.mul_div_cancel' hdb
      omega
    · intro η _
      set ξ : ZMod (3 ^ (m + 1)) := ((3 * η.val : ℕ) : ZMod (3 ^ (m + 1)))
      have hlt : 3 * η.val < 3 ^ (m + 1) := by
        rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt η) (by omega)
      have hξv : ξ.val = 3 * η.val := by
        dsimp [ξ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      refine ⟨ξ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hξv]; exact dvd_mul_right 3 _⟩, ?_⟩
      rw [hξv, Nat.mul_div_cancel_left _ (by omega : 0 < 3), ZMod.natCast_zmod_val]
    · intro ξ hξ
      have hd : 3 ∣ ξ.val := (Finset.mem_filter.mp hξ).2
      have hlt : ξ.val / 3 < 3 ^ m := by
        have h1 : ξ.val < 3 ^ (m + 1) := ZMod.val_lt ξ
        have h2 : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        omega
      have hηv : (((ξ.val / 3 : ℕ) : ZMod (3 ^ m))).val = ξ.val / 3 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hξeq : ((3 * (((ξ.val / 3 : ℕ) : ZMod (3 ^ m))).val : ℕ) : ZMod (3 ^ (m + 1))) = ξ := by
        rw [hηv, Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]
      conv_lhs => rw [← hξeq]
      rw [syrHatBiased_three_mul]
  linarith

/-- Negative binomial probability mass `P(S_K = S)` for `K` i.i.d. `Geom(1/2)` steps on `ℕ₊`. -/
noncomputable def negBinProb (K S : ℕ) : ℝ :=
  if K = 0 then (if S = 0 then 1 else 0)
  else if S < K then 0
  else (Nat.choose (S - 1) (K - 1) : ℝ) * ((2 : ℝ) ^ S)⁻¹

private lemma negBinProb_nonneg (K S : ℕ) : 0 ≤ negBinProb K S := by
  unfold negBinProb
  split_ifs <;> positivity

private lemma negBinProb_zero_of_lt {K S : ℕ} (h : S < K) : negBinProb K S = 0 := by
  unfold negBinProb
  by_cases hK : K = 0
  · omega
  · simp only [hK, h, ↓reduceIte]

private lemma negBinProb_succ (K S : ℕ) :
    negBinProb (K + 1) S =
      ∑ a ∈ Finset.range S, ((2 : ℝ) ^ (a + 1))⁻¹ * negBinProb K (S - (a + 1)) := by
  cases K with
  | zero =>
    unfold negBinProb
    by_cases hS : S = 0
    · subst hS; simp
    · simp only [Nat.succ_ne_zero, show ¬ S < 1 by omega, ↓reduceIte]
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
      rw [Finset.sum_eq_single (S - 1)]
      · have h1 : S - 1 + 1 = S := by omega
        simp [h1]
      · intro a ha hne
        have ha_lt : a < S := Finset.mem_range.mp ha
        have hnz : S - (a + 1) ≠ 0 := by omega
        simp [hnz]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega : S - 1 < S)) hnot
  | succ K =>
    unfold negBinProb
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hterm : ∀ a ∈ Finset.range S,
        ((2 : ℝ) ^ (a + 1))⁻¹ *
          (if S - (a + 1) < K + 1 then (0 : ℝ)
           else (Nat.choose (S - (a + 1) - 1) K : ℝ) * ((2 : ℝ) ^ (S - (a + 1)))⁻¹) =
        if a + 1 + (K + 1) ≤ S then
          (Nat.choose (S - (a + 1) - 1) K : ℝ) * ((2 : ℝ) ^ S)⁻¹
        else 0 := by
      intro a ha
      have ha_lt : a < S := Finset.mem_range.mp ha
      by_cases hle : a + 1 + (K + 1) ≤ S
      · have hnotlt : ¬ (S - (a + 1) < K + 1) := by omega
        simp only [hnotlt, hle, ↓reduceIte]
        have hexp : (2 : ℝ) ^ (a + 1) * (2 : ℝ) ^ (S - (a + 1)) = (2 : ℝ) ^ S := by
          rw [← pow_add, show a + 1 + (S - (a + 1)) = S by omega]
        rw [← mul_assoc, mul_comm (((2 : ℝ) ^ (a + 1))⁻¹), mul_assoc, ← mul_inv, hexp]
      · have hlt : S - (a + 1) < K + 1 := by omega
        simp only [hlt, hle, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hSlt : S < K + 2
    · simp only [hSlt, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [show ¬ (a + 1 + (K + 1) ≤ S) by omega]
    · simp only [hSlt, ↓reduceIte]
      -- Hockey-stick identity: `∑_{j = K}^{S - 2} C(j, K) = C(S - 1, K + 1)`.
      have hS2 : K + 2 ≤ S := by omega
      have hhockey : ∀ N : ℕ, ∑ j ∈ Finset.range N, Nat.choose j K = Nat.choose N (K + 1) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]
      have hsum_nat :
          (∑ a ∈ Finset.range S, if a + 1 + (K + 1) ≤ S then (Nat.choose (S - (a + 1) - 1) K : ℝ) else 0) =
          (Nat.choose (S - 1) (K + 1) : ℝ) := by
        have h1 : (∑ a ∈ Finset.range S, if a + 1 + (K + 1) ≤ S then Nat.choose (S - (a + 1) - 1) K else 0) =
            ∑ j ∈ Finset.range (S - 1), Nat.choose j K := by
          rw [← Finset.sum_filter]
          have hzero : ∑ j ∈ Finset.range (S - 1), Nat.choose j K =
              ∑ j ∈ (Finset.range (S - 1)).filter (fun j => K ≤ j), Nat.choose j K := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (S - 1)) (fun j => K ≤ j)]
            have hlt0 : ∑ j ∈ (Finset.range (S - 1)).filter (fun j => ¬ K ≤ j), Nat.choose j K = 0 :=
              Finset.sum_eq_zero fun j hj => Nat.choose_eq_zero_of_lt (by have := (Finset.mem_filter.mp hj).2; omega)
            rw [hlt0, add_zero]
          rw [hzero]
          refine Finset.sum_bij (fun a _ => S - (a + 1) - 1) ?_ ?_ ?_ ?_
          · intro a ha
            have hle := (Finset.mem_filter.mp ha).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
          · intro a₁ ha₁ a₂ ha₂ heq
            have h1 := (Finset.mem_filter.mp ha₁).2
            have h2 := (Finset.mem_filter.mp ha₂).2
            omega
          · intro j hj
            obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
            have hjlt := Finset.mem_range.mp hj1
            refine ⟨S - 2 - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
          · intro _ _; rfl
        have hcast : (∑ a ∈ Finset.range S, if a + 1 + (K + 1) ≤ S then (Nat.choose (S - (a + 1) - 1) K : ℝ) else 0) =
            ((∑ a ∈ Finset.range S, if a + 1 + (K + 1) ≤ S then Nat.choose (S - (a + 1) - 1) K else 0 : ℕ) : ℝ) := by
          push_cast
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> simp
        rw [hcast, h1, hhockey (S - 1)]
      calc (Nat.choose (S - 1) (K + 1) : ℝ) * ((2 : ℝ) ^ S)⁻¹
          = (∑ a ∈ Finset.range S, if a + 1 + (K + 1) ≤ S then (Nat.choose (S - (a + 1) - 1) K : ℝ) else 0) *
              ((2 : ℝ) ^ S)⁻¹ := by rw [hsum_nat]
        _ = ∑ a ∈ Finset.range S,
              (if a + 1 + (K + 1) ≤ S then (Nat.choose (S - (a + 1) - 1) K : ℝ) else 0) * ((2 : ℝ) ^ S)⁻¹ :=
            Finset.sum_mul _ _ _
        _ = ∑ a ∈ Finset.range S,
              if a + 1 + (K + 1) ≤ S then (Nat.choose (S - (a + 1) - 1) K : ℝ) * ((2 : ℝ) ^ S)⁻¹ else 0 :=
            Finset.sum_congr rfl fun a _ => by split_ifs <;> ring

private lemma summable_and_tsum_negBinProb (K : ℕ) :
    Summable (negBinProb K) ∧ ∑' S : ℕ, negBinProb K S = 1 := by
  induction K with
  | zero =>
    have h : negBinProb 0 = fun S => if S = 0 then (1 : ℝ) else 0 := by
      ext S; unfold negBinProb; simp
    rw [h]
    exact ⟨summable_of_ne_finset_zero (s := {0}) (fun S hS => by
            have hne : S ≠ 0 := by simpa using hS
            simp [hne]),
           by rw [tsum_ite_eq]⟩
  | succ K ih =>
    obtain ⟨hsK, htK⟩ := ih
    have hsg : Summable (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) := by
      have h1 : (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) = fun a : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by
        ext a; rw [pow_succ', mul_inv, one_div, inv_pow]
      rw [h1]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htg : ∑' a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ = 1 := by
      have h1 : (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) = fun a : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by
        ext a; rw [pow_succ', mul_inv, one_div, inv_pow]
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hs_prod : Summable (fun p : ℕ × ℕ => ((2 : ℝ) ^ (p.1 + 1))⁻¹ * negBinProb K p.2) :=
      hsg.mul_of_nonneg hsK (fun a => by positivity) (fun t => negBinProb_nonneg K t)
    have htsum_prod : ∑' p : ℕ × ℕ, ((2 : ℝ) ^ (p.1 + 1))⁻¹ * negBinProb K p.2 = 1 := by
      rw [(tsum_mul_tsum_of_summable_norm hsg.norm hsK.norm).symm, htg, htK, mul_one]
    have hanti := summable_and_tsum_antidiag_shift (fun a b => ((2 : ℝ) ^ (a + 1))⁻¹ * negBinProb K b) hs_prod
    have hfun : (fun S : ℕ => ∑ a ∈ Finset.range S, ((2 : ℝ) ^ (a + 1))⁻¹ * negBinProb K (S - (a + 1))) =
        negBinProb (K + 1) := by
      ext S; exact (negBinProb_succ K S).symm
    rw [hfun] at hanti
    exact ⟨hanti.1, hanti.2.trans htsum_prod⟩

private lemma summable_and_tsum_mul_negBinProb (K : ℕ) :
    Summable (fun S : ℕ => (S : ℝ) * negBinProb K S) ∧
    ∑' S : ℕ, (S : ℝ) * negBinProb K S = 2 * (K : ℝ) := by
  induction K with
  | zero =>
    have h : (fun S : ℕ => (S : ℝ) * negBinProb 0 S) = fun _ => (0 : ℝ) := by
      ext S; unfold negBinProb; by_cases hS : S = 0 <;> simp [hS]
    rw [h]
    exact ⟨summable_zero, by simp⟩
  | succ K ih =>
    obtain ⟨hs_mK, ht_mK⟩ := ih
    obtain ⟨hsK, htK⟩ := summable_and_tsum_negBinProb K
    have hsg : Summable (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) := by
      have h1 : (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) = fun a : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by
        ext a; rw [pow_succ', mul_inv, one_div, inv_pow]
      rw [h1]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htg : ∑' a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ = 1 := by
      have h1 : (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) = fun a : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by
        ext a; rw [pow_succ', mul_inv, one_div, inv_pow]
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    -- Prove `Summable` and `∑' a, (a + 1) * 2^{-(a + 1)} = 2` directly via `summable_and_tsum_antidiag`!
    have hsg0 : Summable (fun a : ℕ => (1 / 2 : ℝ) ^ a) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have htg0 : ∑' a : ℕ, (1 / 2 : ℝ) ^ a = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hs_half_sq : Summable (fun p : ℕ × ℕ => (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) :=
      hsg0.mul_of_nonneg hsg0 (fun _ => by positivity) (fun _ => by positivity)
    have hanti_half := summable_and_tsum_antidiag (fun a b => (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) hs_half_sq
    have hhalf_fun : (fun k : ℕ => ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (k - j) * (1 / 2 : ℝ) ^ j) =
        fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k
      have hterm : ∀ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (k - j) * (1 / 2 : ℝ) ^ j = (1 / 2 : ℝ) ^ k :=
        fun j hj => by rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hhalf_fun] at hanti_half
    have hsg1 : Summable (fun a : ℕ => ((a + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (a + 1))⁻¹) := by
      have h1 : (fun a : ℕ => ((a + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (a + 1))⁻¹) =
          fun a : ℕ => (1 / 2 : ℝ) * (((a + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ a) := by
        ext a; rw [pow_succ', mul_inv, one_div, inv_pow]; ring
      rw [h1]; exact hanti_half.1.mul_left _
    have htg1 : ∑' a : ℕ, ((a + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (a + 1))⁻¹ = 2 := by
      have h1 : (fun a : ℕ => ((a + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (a + 1))⁻¹) =
          fun a : ℕ => (1 / 2 : ℝ) * (((a + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ a) := by
        ext a; rw [pow_succ', mul_inv, one_div, inv_pow]; ring
      rw [h1, tsum_mul_left, hanti_half.2, (tsum_mul_tsum_of_summable_norm hsg0.norm hsg0.norm).symm, htg0]
      norm_num
    have hs1 : Summable (fun p : ℕ × ℕ => (((p.1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (p.1 + 1))⁻¹) * negBinProb K p.2) :=
      hsg1.mul_of_nonneg hsK (fun a => by positivity) (fun t => negBinProb_nonneg K t)
    have hs2 : Summable (fun p : ℕ × ℕ => ((2 : ℝ) ^ (p.1 + 1))⁻¹ * ((p.2 : ℝ) * negBinProb K p.2)) :=
      hsg.mul_of_nonneg hs_mK (fun a => by positivity) (fun t => mul_nonneg (Nat.cast_nonneg t) (negBinProb_nonneg K t))
    have hs_prod : Summable (fun p : ℕ × ℕ => ((p.1 + 1 + p.2 : ℕ) : ℝ) * (((2 : ℝ) ^ (p.1 + 1))⁻¹ * negBinProb K p.2)) := by
      have hrew : (fun p : ℕ × ℕ => ((p.1 + 1 + p.2 : ℕ) : ℝ) * (((2 : ℝ) ^ (p.1 + 1))⁻¹ * negBinProb K p.2)) =
          fun p => (((p.1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (p.1 + 1))⁻¹) * negBinProb K p.2 +
                   ((2 : ℝ) ^ (p.1 + 1))⁻¹ * ((p.2 : ℝ) * negBinProb K p.2) := by
        ext p; push_cast; ring
      rw [hrew]; exact hs1.add hs2
    have htsum_prod : ∑' p : ℕ × ℕ, ((p.1 + 1 + p.2 : ℕ) : ℝ) * (((2 : ℝ) ^ (p.1 + 1))⁻¹ * negBinProb K p.2) =
        2 * ((K + 1 : ℕ) : ℝ) := by
      have hrew : (fun p : ℕ × ℕ => ((p.1 + 1 + p.2 : ℕ) : ℝ) * (((2 : ℝ) ^ (p.1 + 1))⁻¹ * negBinProb K p.2)) =
          fun p => (((p.1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (p.1 + 1))⁻¹) * negBinProb K p.2 +
                   ((2 : ℝ) ^ (p.1 + 1))⁻¹ * ((p.2 : ℝ) * negBinProb K p.2) := by
        ext p; push_cast; ring
      rw [hrew, hs1.tsum_add hs2,
          (tsum_mul_tsum_of_summable_norm hsg1.norm hsK.norm).symm,
          (tsum_mul_tsum_of_summable_norm hsg.norm hs_mK.norm).symm,
          htg1, htK, htg, ht_mK]
      push_cast; ring
    have hanti := summable_and_tsum_antidiag_shift
      (fun a b => ((a + 1 + b : ℕ) : ℝ) * (((2 : ℝ) ^ (a + 1))⁻¹ * negBinProb K b)) hs_prod
    have hfun : (fun S : ℕ => ∑ a ∈ Finset.range S,
          ((a + 1 + (S - (a + 1)) : ℕ) : ℝ) * (((2 : ℝ) ^ (a + 1))⁻¹ * negBinProb K (S - (a + 1)))) =
        fun S : ℕ => (S : ℝ) * negBinProb (K + 1) S := by
      ext S
      rw [negBinProb_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hlt : a < S := Finset.mem_range.mp ha
      rw [show a + 1 + (S - (a + 1)) = S by omega]
    rw [hfun] at hanti
    exact ⟨hanti.1, hanti.2.trans htsum_prod⟩

/-- Elementary Wallis central binomial inequality: `((2n choose n) / 4^n)^2 ≤ 1 / (2n + 1)`. -/
private lemma central_binom_div_four_pow_sq_le (n : ℕ) :
    ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ^ 2 ≤ ((2 * n + 1 : ℕ) : ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) =
        2 * ((2 * n + 1 : ℕ) : ℝ) * (Nat.choose (2 * n) n : ℝ) := by
      have hnat : Nat.choose (2 * (n + 1)) (n + 1) * (n + 1) =
          2 * (2 * n + 1) * Nat.choose (2 * n) n := by
        have hsym : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
          have := Nat.choose_symm (show n ≤ 2 * n + 1 by omega)
          simpa [show 2 * n + 1 - n = n + 1 by omega] using this
        have h2 : Nat.choose (2 * n + 2) (n + 1) = 2 * Nat.choose (2 * n + 1) n := by
          rw [Nat.choose_succ_succ, hsym]; ring
        have h3 : 2 * n + 2 = 2 * (n + 1) := by omega
        rw [← h3, h2]
        have h4 : Nat.choose (2 * n + 1) n * (n + 1) = (2 * n + 1) * Nat.choose (2 * n) n := by
          have h2 := Nat.choose_mul_succ_eq (2 * n) n
          have hsub : 2 * n + 1 - n = n + 1 := by omega
          rw [hsub] at h2
          linarith
        linarith
      exact_mod_cast hnat
    have hstep : (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1) =
        (((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 2 : ℕ) : ℝ)) *
          ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have h2n2 : ((2 * n + 2 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      have h4ne : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      rw [pow_succ, h2n2]
      field_simp [hn1, h4ne]
      linarith
    rw [hstep, mul_pow]
    have hpos1 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos2 : (0 : ℝ) < ((2 * n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos3 : (0 : ℝ) < ((2 * (n + 1) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 2 : ℕ) : ℝ)) ^ 2 *
          ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ^ 2
        ≤ (((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 2 : ℕ) : ℝ)) ^ 2 * ((2 * n + 1 : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = ((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 2 : ℕ) : ℝ) ^ 2 := by field_simp [hpos1.ne', hpos2.ne']
      _ ≤ ((2 * (n + 1) + 1 : ℕ) : ℝ)⁻¹ := by
          rw [div_le_iff₀ (sq_pos_of_pos hpos2), mul_comm, ← div_eq_inv_mul, le_div_iff₀ hpos3]
          push_cast; nlinarith

/-- Pointwise peak bound for `negBinProb K S`: `negBinProb K S ≤ (2 * √K)⁻¹` for all `K ≥ 1`. -/
private lemma negBinProb_le_inv_two_sqrt (K : ℕ) (hK : 1 ≤ K) (S : ℕ) :
    negBinProb K S ≤ (2 * Real.sqrt (K : ℝ))⁻¹ := by
  -- First show `negBinProb K S` is unimodal with maximum at `S = 2 * K - 1`.
  have hpeak_clean : negBinProb K S ≤ negBinProb K (2 * K - 1) := by
    by_cases hSlt : S < K
    · rw [negBinProb_zero_of_lt hSlt]; exact negBinProb_nonneg K _
    · have hch_rel : ∀ t : ℕ, K ≤ t →
          (Nat.choose t (K - 1) : ℝ) * ((t - K + 1 : ℕ) : ℝ) =
          (Nat.choose (t - 1) (K - 1) : ℝ) * (t : ℝ) := by
        intro t htK
        have hnat : Nat.choose t (K - 1) * (t - K + 1) = Nat.choose (t - 1) (K - 1) * t := by
          -- Induction on `t` or direct `Nat.choose_succ_right_eq` via `choose_symm`!
          have hsym := Nat.choose_symm (show K - 1 ≤ t by omega)
          have hsym' := Nat.choose_symm (show K - 1 ≤ t - 1 by omega)
          have hstep := Nat.choose_succ_right_eq t (t - K)
          have he1 : t - K + 1 = t - (K - 1) := by omega
          have he2 : t - (t - K) = K := by omega
          have hstep2 := Nat.choose_succ_succ (t - 1) (t - K)
          simp only [Nat.succ_eq_add_one] at hstep2
          have he3 : t - 1 + 1 = t := by omega
          have he4 : t - 1 - (K - 1) = t - K := by omega
          have hrec := Nat.choose_succ_right_eq (t - 1) (t - K)
          have hsub : t - 1 - (t - K) = K - 1 := by omega
          rw [he3, he1, hsym] at hstep2
          rw [hsub] at hrec
          have hA : Nat.choose (t - 1) (t - K) = Nat.choose (t - 1) (K - 1) := by
            rw [← he4]; exact hsym'
          rw [hA] at hstep2 hrec
          have hmul : Nat.choose t (K - 1) * (t - K + 1) =
              Nat.choose (t - 1) (K - 1) * (t - K + 1) + Nat.choose (t - 1) (t - K + 1) * (t - K + 1) := by
            rw [hstep2, add_mul, he1]
          rw [hrec] at hmul
          have hsum : (t - K + 1) + (K - 1) = t := by omega
          calc Nat.choose t (K - 1) * (t - K + 1)
              = Nat.choose (t - 1) (K - 1) * ((t - K + 1) + (K - 1)) := by rw [hmul]; ring
            _ = Nat.choose (t - 1) (K - 1) * t := by rw [hsum]
        exact_mod_cast hnat
      have hinc : ∀ t : ℕ, K ≤ t → t < 2 * K - 1 → negBinProb K t ≤ negBinProb K (t + 1) := by
        intro t htK htlt
        unfold negBinProb
        simp only [show K ≠ 0 by omega, show ¬ t < K by omega, show ¬ t + 1 < K by omega, ↓reduceIte,
            Nat.add_sub_cancel, pow_succ, mul_inv]
        have hchR := hch_rel t htK
        have hpos : (0 : ℝ) < ((t - K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hinv : (0 : ℝ) < ((2 : ℝ) ^ t)⁻¹ := inv_pos.mpr (pow_pos (by norm_num) t)
        have hle2 : 2 * ((t - K + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by
          exact_mod_cast (show 2 * (t - K + 1) ≤ t by omega)
        have hbin : 2 * (Nat.choose (t - 1) (K - 1) : ℝ) ≤ (Nat.choose t (K - 1) : ℝ) := by
          nlinarith
        nlinarith
      have hdec : ∀ t : ℕ, 2 * K - 1 ≤ t → negBinProb K (t + 1) ≤ negBinProb K t := by
        intro t ht
        unfold negBinProb
        simp only [show K ≠ 0 by omega, show ¬ t < K by omega, show ¬ t + 1 < K by omega, ↓reduceIte,
            Nat.add_sub_cancel, pow_succ, mul_inv]
        have hchR := hch_rel t (by omega)
        have hpos : (0 : ℝ) < ((t - K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hinv : (0 : ℝ) < ((2 : ℝ) ^ t)⁻¹ := inv_pos.mpr (pow_pos (by norm_num) t)
        have hge2 : (t : ℝ) ≤ 2 * ((t - K + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show t ≤ 2 * (t - K + 1) by omega)
        have hbin : (Nat.choose t (K - 1) : ℝ) ≤ 2 * (Nat.choose (t - 1) (K - 1) : ℝ) := by
          nlinarith
        nlinarith
      by_cases hle : S ≤ 2 * K - 1
      · have hdown : ∀ d : ℕ, d ≤ K - 1 → negBinProb K (2 * K - 1 - d) ≤ negBinProb K (2 * K - 1) := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro hd
            have hstep := hinc (2 * K - 1 - (d + 1)) (by omega) (by omega)
            have heq : 2 * K - 1 - (d + 1) + 1 = 2 * K - 1 - d := by omega
            rw [heq] at hstep
            exact hstep.trans (ih (by omega))
        have hSd : S = 2 * K - 1 - (2 * K - 1 - S) := by omega
        rw [hSd]
        exact hdown (2 * K - 1 - S) (by omega)
      · have hup : ∀ m : ℕ, 2 * K - 1 ≤ m → negBinProb K m ≤ negBinProb K (2 * K - 1) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => exact le_rfl
          | succ m hm ih => exact (hdec m hm).trans ih
        exact hup S (by omega)
  -- Now bound the peak `negBinProb K (2*K - 1) = (1/2) * C(2(K-1), K-1) / 4^(K-1) ≤ (2 * √K)⁻¹`.
  have hval : negBinProb K (2 * K - 1) =
      2⁻¹ * ((Nat.choose (2 * (K - 1)) (K - 1) : ℝ) / (4 : ℝ) ^ (K - 1)) := by
    unfold negBinProb
    simp only [show K ≠ 0 by omega, show ¬ 2 * K - 1 < K by omega, ↓reduceIte]
    have h1 : 2 * K - 1 - 1 = 2 * (K - 1) := by omega
    have h2 : (2 : ℝ) ^ (2 * K - 1) = 2 * (4 : ℝ) ^ (K - 1) := by
      have hexp : 2 * K - 1 = 1 + 2 * (K - 1) := by omega
      rw [hexp, pow_add, pow_one, pow_mul]; norm_num
    rw [h1, h2, mul_inv, div_eq_mul_inv]; ring
  have hwallis := central_binom_div_four_pow_sq_le (K - 1)
  have h2K1 : (K : ℝ) ≤ ((2 * (K - 1) + 1 : ℕ) : ℝ) := by
    have : K ≤ 2 * (K - 1) + 1 := by omega
    exact_mod_cast this
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : (negBinProb K (2 * K - 1)) ^ 2 ≤ ((2 * Real.sqrt (K : ℝ))⁻¹) ^ 2 := by
    rw [hval, mul_pow, inv_pow, inv_pow, mul_pow, Real.sq_sqrt hKpos.le]
    have hinv_le : ((2 * (K - 1) + 1 : ℕ) : ℝ)⁻¹ ≤ (K : ℝ)⁻¹ :=
      inv_anti₀ hKpos h2K1
    calc (2 ^ 2)⁻¹ * ((Nat.choose (2 * (K - 1)) (K - 1) : ℝ) / (4 : ℝ) ^ (K - 1)) ^ 2
        ≤ (2 ^ 2)⁻¹ * ((2 * (K - 1) + 1 : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hwallis (by positivity)
      _ ≤ (2 ^ 2)⁻¹ * (K : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (2 ^ 2 * (K : ℝ))⁻¹ := by rw [mul_inv]
  have hpeak_le : negBinProb K (2 * K - 1) ≤ (2 * Real.sqrt (K : ℝ))⁻¹ := by
    have hnn1 : 0 ≤ negBinProb K (2 * K - 1) := negBinProb_nonneg K _
    have hnn2 : 0 ≤ (2 * Real.sqrt (K : ℝ))⁻¹ := by positivity
    nlinarith
  exact hpeak_clean.trans hpeak_le

/-- Elementary collision-energy bound `∑_{S ∈ s} (negBinProb K S)^2 ≤ (2 * √K)⁻¹` for any `K ≥ 1`. -/
theorem theorem_negBin_coll_le_inv_two_sqrt (K : ℕ) (hK : 1 ≤ K) (s : Finset ℕ) :
    ∑ S ∈ s, (negBinProb K S) ^ 2 ≤ (2 * Real.sqrt (K : ℝ))⁻¹ := by
  obtain ⟨hsK, htK⟩ := summable_and_tsum_negBinProb K
  calc ∑ S ∈ s, (negBinProb K S) ^ 2
      ≤ ∑ S ∈ s, (2 * Real.sqrt (K : ℝ))⁻¹ * negBinProb K S := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (negBinProb_le_inv_two_sqrt K hK S) (negBinProb_nonneg K S)
    _ = (2 * Real.sqrt (K : ℝ))⁻¹ * ∑ S ∈ s, negBinProb K S := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * Real.sqrt (K : ℝ))⁻¹ * ∑' S : ℕ, negBinProb K S := by
        exact mul_le_mul_of_nonneg_left
          (hsK.sum_le_tsum s (fun S _ => negBinProb_nonneg K S)) (by positivity)
    _ = (2 * Real.sqrt (K : ℝ))⁻¹ := by rw [htK, mul_one]

private lemma tsum_shift_negBin_collapse (K : ℕ) (g : ℕ → ℝ) (hg0 : ∀ S, 0 ≤ g S) (hg1 : ∀ S, g S ≤ 1) :
    Summable (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹ * (∑' S' : ℕ, negBinProb K S' * g (a + 1 + S'))) ∧
    ∑' a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ * (∑' S' : ℕ, negBinProb K S' * g (a + 1 + S')) =
    ∑' S : ℕ, negBinProb (K + 1) S * g S := by
  have hsg : Summable (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) := by
    have h1 : (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) = fun a : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by
      ext a; rw [pow_succ', mul_inv, one_div, inv_pow]
    rw [h1]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  obtain ⟨hsK, htK⟩ := summable_and_tsum_negBinProb K
  have hs_inner : ∀ a : ℕ, Summable (fun S' : ℕ => negBinProb K S' * g (a + 1 + S')) := fun a =>
    Summable.of_nonneg_of_le (fun S' => mul_nonneg (negBinProb_nonneg K S') (hg0 _))
      (fun S' => by nlinarith [negBinProb_nonneg K S', hg1 (a + 1 + S')]) hsK
  have hs_prod : Summable (fun p : ℕ × ℕ => ((2 : ℝ) ^ (p.1 + 1))⁻¹ * (negBinProb K p.2 * g (p.1 + 1 + p.2))) := by
    refine Summable.of_nonneg_of_le
      (fun p => mul_nonneg (by positivity) (mul_nonneg (negBinProb_nonneg K p.2) (hg0 _)))
      (fun p => ?_)
      (hsg.mul_of_nonneg hsK (fun _ => by positivity) (fun _ => negBinProb_nonneg K _))
    have hnn : 0 ≤ ((2 : ℝ) ^ (p.1 + 1))⁻¹ * negBinProb K p.2 :=
      mul_nonneg (by positivity) (negBinProb_nonneg K p.2)
    nlinarith [hg1 (p.1 + 1 + p.2)]
  have hs_outer : Summable (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹ * (∑' S' : ℕ, negBinProb K S' * g (a + 1 + S'))) := by
    refine Summable.of_nonneg_of_le
      (fun a => mul_nonneg (by positivity) (tsum_nonneg fun S' => mul_nonneg (negBinProb_nonneg K S') (hg0 _)))
      (fun a => ?_) hsg
    have h1 : ∑' S' : ℕ, negBinProb K S' * g (a + 1 + S') ≤ 1 := by
      calc _ ≤ ∑' S' : ℕ, negBinProb K S' :=
            (hs_inner a).tsum_le_tsum (fun S' => by nlinarith [negBinProb_nonneg K S', hg1 (a + 1 + S')]) hsK
        _ = 1 := htK
    nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (a + 1))⁻¹ by positivity]
  have hprod_eq : ∑' a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ * (∑' S' : ℕ, negBinProb K S' * g (a + 1 + S')) =
      ∑' p : ℕ × ℕ, ((2 : ℝ) ^ (p.1 + 1))⁻¹ * (negBinProb K p.2 * g (p.1 + 1 + p.2)) := by
    have hts := hs_prod.tsum_prod' (fun a => (hs_inner a).mul_left (((2 : ℝ) ^ (a + 1))⁻¹))
    rw [hts]
    exact tsum_congr fun a => (tsum_mul_left).symm
  have hanti := summable_and_tsum_antidiag_shift
    (fun a b => ((2 : ℝ) ^ (a + 1))⁻¹ * (negBinProb K b * g (a + 1 + b))) hs_prod
  have hfun : (fun S : ℕ => ∑ a ∈ Finset.range S,
        ((2 : ℝ) ^ (a + 1))⁻¹ * (negBinProb K (S - (a + 1)) * g (a + 1 + (S - (a + 1))))) =
      fun S : ℕ => negBinProb (K + 1) S * g S := by
    ext S
    rw [negBinProb_succ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hlt : a < S := Finset.mem_range.mp ha
    rw [show a + 1 + (S - (a + 1)) = S by omega, mul_assoc]
  rw [hfun] at hanti
  exact ⟨hs_outer, hprod_eq.trans hanti.2.symm⟩

/-- Exact `K`-step zero-phase triangle inequality for `syrHatBiased 3 (1/2)`:
    `‖syrHatBiased 3 (1/2) (n + K) ξ‖ ≤ ∑' S, negBinProb K S * ‖syrHatBiased 3 (1/2) n (shiftFreqQ 3 n _ ξ S)‖`. -/
private lemma norm_syrHatBiased_k_step_le (n K : ℕ) (ξ : ZMod (3 ^ (n + K))) :
    ‖syrHatBiased 3 (1 / 2) (n + K) ξ‖ ≤
      ∑' S : ℕ, negBinProb K S *
        ‖syrHatBiased 3 (1 / 2) n (shiftFreqQ 3 n (Nat.le_add_right n K) ξ S)‖ := by
  have hρ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hodd3 : Odd 3 := by decide
  induction K with
  | zero =>
    have h : (fun S : ℕ => negBinProb 0 S *
        ‖syrHatBiased 3 (1 / 2) n (shiftFreqQ 3 n (Nat.le_add_right n 0) ξ S)‖) =
        fun S => if S = 0 then ‖syrHatBiased 3 (1 / 2) n ξ‖ else 0 := by
      ext S
      unfold negBinProb
      by_cases hS : S = 0
      · subst hS; simp [shiftFreqQ_zero]
      · simp [hS]
    rw [h, tsum_ite_eq]
    exact le_rfl
  | succ K ih =>
    -- Apply 1-step recursion `syrHatBiased_succ` at level `n + K`.
    have hsucc := syrHatBiased_succ (q := 3) hodd3 hρ0 hρ1 (n + K) ξ
    have hsg : Summable (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) := by
      have h1 : (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹) = fun a : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by
        ext a; rw [pow_succ', mul_inv, one_div, inv_pow]
      rw [h1]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hs_step : Summable (fun a : ℕ =>
        ‖(geomBiased (1 / 2) a : ℂ) *
          eQ 3 (n + K + 1) (shiftFreqQ 3 (n + K + 1) le_rfl ξ (a + 1)) *
          syrHatBiased 3 (1 / 2) (n + K) (shiftFreqQ 3 (n + K) (Nat.le_succ (n + K)) ξ (a + 1))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_) hsg
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (geomBiased_nonneg hρ0 hρ1 a),
          geomBiased_half a]
      have heQ : ‖eQ 3 (n + K + 1) (shiftFreqQ 3 (n + K + 1) le_rfl ξ (a + 1))‖ = 1 := norm_eReal _
      rw [heQ, mul_one]
      have hle1 : ‖syrHatBiased 3 (1 / 2) (n + K) (shiftFreqQ 3 (n + K) (Nat.le_succ (n + K)) ξ (a + 1))‖ ≤ 1 :=
        norm_syrHatBiased_le_one hρ0 hρ1 _ _
      nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (a + 1))⁻¹ by positivity]
    have h1step : ‖syrHatBiased 3 (1 / 2) (n + K + 1) ξ‖ ≤
        ∑' a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ *
          ‖syrHatBiased 3 (1 / 2) (n + K) (shiftFreqQ 3 (n + K) (Nat.le_succ (n + K)) ξ (a + 1))‖ := by
      rw [hsucc]
      calc ‖∑' a : ℕ, _‖
          ≤ ∑' a : ℕ, ‖(geomBiased (1 / 2) a : ℂ) *
              eQ 3 (n + K + 1) (shiftFreqQ 3 (n + K + 1) le_rfl ξ (a + 1)) *
              syrHatBiased 3 (1 / 2) (n + K) (shiftFreqQ 3 (n + K) (Nat.le_succ (n + K)) ξ (a + 1))‖ :=
            norm_tsum_le_tsum_norm hs_step
        _ = _ := by
            refine tsum_congr fun a => ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (geomBiased_nonneg hρ0 hρ1 a),
                geomBiased_half a, show ‖eQ 3 (n + K + 1) _‖ = 1 from norm_eReal _, mul_one]
    have hs_lhs : Summable (fun a : ℕ => ((2 : ℝ) ^ (a + 1))⁻¹ *
        ‖syrHatBiased 3 (1 / 2) (n + K) (shiftFreqQ 3 (n + K) (Nat.le_succ (n + K)) ξ (a + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ => mul_nonneg (by positivity) (norm_nonneg _))
        (fun a => by
          have h1 := norm_syrHatBiased_le_one hρ0 hρ1 (n + K)
            (shiftFreqQ 3 (n + K) (Nat.le_succ (n + K)) ξ (a + 1))
          nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (a + 1))⁻¹ by positivity]) hsg
    obtain ⟨hs_rhs, hcollapse⟩ := tsum_shift_negBin_collapse K
      (fun S => ‖syrHatBiased 3 (1 / 2) n (shiftFreqQ 3 n (Nat.le_add_right n (K + 1)) ξ S)‖)
      (fun _ => norm_nonneg _) (fun _ => norm_syrHatBiased_le_one hρ0 hρ1 n _)
    have hstep2 : ∑' a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ *
          ‖syrHatBiased 3 (1 / 2) (n + K) (shiftFreqQ 3 (n + K) (Nat.le_succ (n + K)) ξ (a + 1))‖ ≤
        ∑' a : ℕ, ((2 : ℝ) ^ (a + 1))⁻¹ *
          (∑' S' : ℕ, negBinProb K S' *
            ‖syrHatBiased 3 (1 / 2) n (shiftFreqQ 3 n (Nat.le_add_right n (K + 1)) ξ (a + 1 + S'))‖) := by
      refine hs_lhs.tsum_le_tsum (fun a => ?_) hs_rhs
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hih := ih (shiftFreqQ 3 (n + K) (Nat.le_succ (n + K)) ξ (a + 1))
      refine hih.trans_eq (tsum_congr fun S' => ?_)
      rw [shiftFreqQ_comp hodd3]
    calc ‖syrHatBiased 3 (1 / 2) (n + (K + 1)) ξ‖
        = ‖syrHatBiased 3 (1 / 2) (n + K + 1) ξ‖ := rfl
      _ ≤ _ := h1step.trans hstep2
      _ = ∑' S : ℕ, negBinProb (K + 1) S *
            ‖syrHatBiased 3 (1 / 2) n (shiftFreqQ 3 n (Nat.le_add_right n (K + 1)) ξ S)‖ := hcollapse

private lemma norm_syrHatBiased_k_step_le_of_eq (m n K : ℕ) (h : m = n + K) (ξ : ZMod (3 ^ m)) :
    ‖syrHatBiased 3 (1 / 2) m ξ‖ ≤
      ∑' S : ℕ, negBinProb K S *
        ‖syrHatBiased 3 (1 / 2) n (shiftFreqQ 3 n (by omega : n ≤ m) ξ S)‖ := by
  subst h
  exact norm_syrHatBiased_k_step_le n K ξ

private lemma two_mul_three_pow_ge_sq (n : ℕ) (hn : 1 ≤ n) : n ^ 2 ≤ 2 * 3 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · have hih := ih (by omega)
      have h3 : 3 ^ (k + 1 + 1) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
      nlinarith

/-- **Theorem 6 (`theorem_zero_phase_rajchman_from_parseval`):**
    3-line zero-phase unconditional Rajchman bound (`Wave 261B` Theorem 1(2)):
    using ONLY `Wave 259A`'s `theorem_unconditional_pairExcess_bddAbove` (single-orbit Parseval
    energy `E_m ≤ E_sup`) and Cauchy–Schwarz along distinct residues `2^{-S} ξ mod 3^{m-K}`
    (ZERO phase cancellation!), there exists `C > 0` such that for ALL `m ≥ 2` and ALL primitive
    `ξ : ZMod (3^m)` (`3 ∤ ξ.val`), `‖syrHatBiased 3 (1/2) m ξ‖ ≤ C / m^(1/4)`. -/
theorem theorem_zero_phase_rajchman_from_parseval :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (ξ : ZMod (3 ^ m)), ¬ (3 ∣ ξ.val) →
      ‖syrHatBiased 3 (1 / 2) m ξ‖ ≤ C / (m : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨E_sup, hE_nn, hE_bdd, _⟩ := theorem_unconditional_pairExcess_bddAbove
  set C : ℝ := Real.sqrt E_sup + 4
  have hC_pos : 0 < C := by linarith [Real.sqrt_nonneg E_sup]
  refine ⟨C, hC_pos, fun m hm ξ hξ => ?_⟩
  have hρ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hodd3 : Odd 3 := by decide
  -- Choose `K = m / 2 ≥ 1`, `n = m - K ≥ 1`, `L = 2 * 3^(n - 1) = ord_{3^n}(2)`.
  set K : ℕ := m / 2
  set n : ℕ := m - K
  have hK1 : 1 ≤ K := by omega
  have hn1 : 1 ≤ n := by omega
  have hmnK : m = n + K := by omega
  set L : ℕ := 2 * 3 ^ (n - 1)
  have hL_ge_sq : n ^ 2 ≤ L := two_mul_three_pow_ge_sq n hn1
  have hL_pos : 0 < L := by nlinarith
  -- Step 1: Apply the `K`-step zero-phase bound.
  have hstep : ‖syrHatBiased 3 (1 / 2) m ξ‖ ≤
      ∑' S : ℕ, negBinProb K S *
        ‖syrHatBiased 3 (1 / 2) n (shiftFreqQ 3 n (by omega : n ≤ m) ξ S)‖ :=
    norm_syrHatBiased_k_step_le_of_eq m n K hmnK ξ
  -- Step 2: Split `∑' S` into `S ∈ [K, K + L)` (injective `2^{-S} ξ mod 3^n`) and `S ≥ K + L` (Markov tail).
  obtain ⟨hsK, _⟩ := summable_and_tsum_negBinProb K
  obtain ⟨hs_mK, ht_mK⟩ := summable_and_tsum_mul_negBinProb K
  set f : ℕ → ℝ := fun S =>
    negBinProb K S * ‖syrHatBiased 3 (1 / 2) n (shiftFreqQ 3 n (by omega : n ≤ m) ξ S)‖
  have hf_nn : ∀ S, 0 ≤ f S := fun S => mul_nonneg (negBinProb_nonneg K S) (norm_nonneg _)
  have hf_le_p : ∀ S, f S ≤ negBinProb K S := fun S => by
    have h1 := norm_syrHatBiased_le_one hρ0 hρ1 n (shiftFreqQ 3 n (by omega : n ≤ m) ξ S)
    nlinarith [negBinProb_nonneg K S]
  have hsf : Summable f := Summable.of_nonneg_of_le hf_nn hf_le_p hsK
  have hsplit_tsum : ∑' S : ℕ, f S =
      (∑ S ∈ Finset.range (K + L), f S) + ∑' j : ℕ, f (j + (K + L)) :=
    (hsf.sum_add_tsum_nat_add (K + L)).symm
  -- Terms `S < K` vanish identically.
  have hhead_eq : ∑ S ∈ Finset.range (K + L), f S = ∑ S ∈ Finset.Ico K (K + L), f S := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive f (Nat.zero_le K) (Nat.le_add_right K L)]
    have h0 : ∑ S ∈ Finset.Ico 0 K, f S = 0 := Finset.sum_eq_zero fun S hS => by
      dsimp [f]; rw [negBinProb_zero_of_lt (Finset.mem_Ico.mp hS).2, zero_mul]
    linarith
  -- Step 3: Injectivity of `S ↦ shiftFreqQ 3 n _ ξ S` on `Ico K (K + L)`.
  have hinj : Set.InjOn (fun S => shiftFreqQ 3 n (by omega : n ≤ m) ξ S) (Finset.Ico K (K + L)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have h1 := Finset.mem_Ico.mp hS₁
    have h2 := Finset.mem_Ico.mp hS₂
    wlog hle : S₁ ≤ S₂ generalizing S₁ S₂
    · exact (this hS₂ hS₁ heq.symm h2 h1 (by omega)).symm
    set d : ℕ := S₂ - S₁
    have hd_lt : d < L := by omega
    -- Multiply `projHom ξ * invTwo^S₁ = projHom ξ * invTwo^S₂` by `2^S₂`.
    have hproj_not3 : ¬ (3 ∣ (projHom 3 (by omega : n ≤ m) ξ).val) := by
      have := shiftFreqQ_not_dvd_q hodd3 hn1 (by omega : n ≤ m) hξ 0
      simpa [shiftFreqQ] using this
    have hproj_unit : IsUnit (projHom 3 (by omega : n ≤ m) ξ) := by
      rw [← ZMod.natCast_zmod_val (projHom 3 (by omega : n ≤ m) ξ), ZMod.isUnit_iff_coprime]
      have hcop3 : Nat.Coprime (projHom 3 (by omega : n ≤ m) ξ).val 3 :=
        ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hproj_not3).symm
      exact hcop3.pow_right n
    have hinv_eq : invTwo (3 ^ n) ^ S₁ = invTwo (3 ^ n) ^ S₂ :=
      hproj_unit.mul_left_cancel heq
    have h2d : (2 : ZMod (3 ^ n)) ^ d = 1 := by
      have hmul := congrArg (fun z => (2 : ZMod (3 ^ n)) ^ S₂ * z) hinv_eq
      rw [pow_two_mul_pow_invTwo_qpow hodd3 n S₂] at hmul
      have hS2 : S₂ = d + S₁ := by omega
      rw [hS2, pow_add, mul_assoc, pow_two_mul_pow_invTwo_qpow hodd3 n S₁, mul_one] at hmul
      exact hmul
    have hdvd : orderOf (2 : ZMod (3 ^ n)) ∣ d := orderOf_dvd_of_pow_eq_one h2d
    rw [theorem_orderOf_two_three_pow n hn1] at hdvd
    have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hd_lt
    omega
  -- Step 4: Cauchy–Schwarz on `Ico K (K + L)` + single-orbit Parseval `E_n ≤ E_sup`.
  have hparseval : ∑ S ∈ Finset.Ico K (K + L),
      ‖syrHatBiased 3 (1 / 2) n (shiftFreqQ 3 n (by omega : n ≤ m) ξ S)‖ ^ 2 ≤ E_sup := by
    set g : ℕ → ZMod (3 ^ n) := fun S => shiftFreqQ 3 n (by omega : n ≤ m) ξ S
    have hsub : (Finset.Ico K (K + L)).image g ⊆
        Finset.univ.filter (fun η : ZMod (3 ^ n) => ¬ (3 ∣ η.val)) := by
      intro η hη
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hη
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, shiftFreqQ_not_dvd_q hodd3 hn1 (by omega) hξ S⟩
    calc ∑ S ∈ Finset.Ico K (K + L), ‖syrHatBiased 3 (1 / 2) n (g S)‖ ^ 2
        = ∑ η ∈ (Finset.Ico K (K + L)).image g, ‖syrHatBiased 3 (1 / 2) n η‖ ^ 2 :=
          (Finset.sum_image (f := fun η => ‖syrHatBiased 3 (1 / 2) n η‖ ^ 2)
            (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ η ∈ Finset.univ.filter (fun η : ZMod (3 ^ n) => ¬ (3 ∣ η.val)),
            ‖syrHatBiased 3 (1 / 2) n η‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = pairExcess 3 2 n := theorem_primitive_shell_energy_eq_pairExcess n hn1
      _ ≤ E_sup := hE_bdd n hn1
  have hmain : ∑ S ∈ Finset.Ico K (K + L), f S ≤ Real.sqrt (E_sup * (2 * Real.sqrt (K : ℝ))⁻¹) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico K (K + L))
      (fun S => negBinProb K S)
      (fun S => ‖syrHatBiased 3 (1 / 2) n (shiftFreqQ 3 n (by omega : n ≤ m) ξ S)‖)
    have hcoll := theorem_negBin_coll_le_inv_two_sqrt K hK1 (Finset.Ico K (K + L))
    have hsq_le : (∑ S ∈ Finset.Ico K (K + L), f S) ^ 2 ≤ E_sup * (2 * Real.sqrt (K : ℝ))⁻¹ := by
      calc (∑ S ∈ Finset.Ico K (K + L), f S) ^ 2
          ≤ (∑ S ∈ Finset.Ico K (K + L), (negBinProb K S) ^ 2) *
            (∑ S ∈ Finset.Ico K (K + L),
              ‖syrHatBiased 3 (1 / 2) n (shiftFreqQ 3 n (by omega : n ≤ m) ξ S)‖ ^ 2) := hcs
        _ ≤ (2 * Real.sqrt (K : ℝ))⁻¹ * E_sup :=
            mul_le_mul hcoll hparseval (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = E_sup * (2 * Real.sqrt (K : ℝ))⁻¹ := mul_comm _ _
    exact Real.le_sqrt_of_sq_le hsq_le
  -- Step 5: Elementary Markov tail `∑' j, f (j + K + L) ≤ 2 * K / L`.
  have htail : ∑' j : ℕ, f (j + (K + L)) ≤ 2 * (K : ℝ) / (L : ℝ) := by
    have hs_tail_f : Summable (fun j : ℕ => f (j + (K + L))) := hsf.comp_injective (add_left_injective _)
    have hs_tail_m : Summable (fun j : ℕ => ((j + (K + L) : ℕ) : ℝ) * negBinProb K (j + (K + L))) :=
      hs_mK.comp_injective (add_left_injective _)
    have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    rw [le_div_iff₀ hLposR, mul_comm, ← tsum_mul_left]
    calc ∑' j : ℕ, (L : ℝ) * f (j + (K + L))
        ≤ ∑' j : ℕ, ((j + (K + L) : ℕ) : ℝ) * negBinProb K (j + (K + L)) := by
          refine (hs_tail_f.mul_left (L : ℝ)).tsum_le_tsum (fun j => ?_) hs_tail_m
          have h1 : f (j + (K + L)) ≤ negBinProb K (j + (K + L)) := hf_le_p _
          have h2 : (L : ℝ) ≤ ((j + (K + L) : ℕ) : ℝ) := by
            exact_mod_cast (show L ≤ j + (K + L) by omega)
          have hnn := negBinProb_nonneg K (j + (K + L))
          nlinarith
      _ ≤ ∑' S : ℕ, (S : ℝ) * negBinProb K S := by
          have hsplit_m := hs_mK.sum_add_tsum_nat_add (K + L)
          have hnn_head : 0 ≤ ∑ S ∈ Finset.range (K + L), (S : ℝ) * negBinProb K S :=
            Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg S) (negBinProb_nonneg K S)
          linarith
      _ = 2 * (K : ℝ) := ht_mK
  -- Step 6: Combine `main` and `tail` into `C / m^(1/4)`.
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_ge : (m : ℝ) ≤ 4 * (K : ℝ) := by
    have : m ≤ 4 * K := by omega
    exact_mod_cast this
  have hmain_bound : Real.sqrt (E_sup * (2 * Real.sqrt (K : ℝ))⁻¹) ≤
      Real.sqrt E_sup / (m : ℝ) ^ ((1 : ℝ) / 4) := by
    have hm14_pos : 0 < (m : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hm_pos _
    rw [le_div_iff₀ hm14_pos]
    have h4K : (m : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * Real.sqrt (K : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt (m : ℝ) ^ 2 ≤ (2 * Real.sqrt (K : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hm_pos.le, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
        linarith
      have hnn1 : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ 2 * Real.sqrt (K : ℝ) := by positivity
      nlinarith
    have hinv_le : (2 * Real.sqrt (K : ℝ))⁻¹ ≤ ((m : ℝ) ^ ((1 : ℝ) / 2))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hm_pos _) h4K
    have hsq_m : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (m : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
    have hsq_goal : (Real.sqrt (E_sup * (2 * Real.sqrt (K : ℝ))⁻¹) * (m : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 ≤
        (Real.sqrt E_sup) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hsq_m, Real.sq_sqrt hE_nn]
      calc E_sup * (2 * Real.sqrt (K : ℝ))⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 2)
          ≤ E_sup * ((m : ℝ) ^ ((1 : ℝ) / 2))⁻¹ * (m : ℝ) ^ ((1 : ℝ) / 2) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le hE_nn)
              (Real.rpow_pos_of_pos hm_pos _).le
        _ = E_sup := by
            rw [mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hm_pos _).ne', mul_one]
    have hnn_lhs : 0 ≤ Real.sqrt (E_sup * (2 * Real.sqrt (K : ℝ))⁻¹) * (m : ℝ) ^ ((1 : ℝ) / 4) := by positivity
    nlinarith [Real.sqrt_nonneg E_sup]
  have htail_bound : 2 * (K : ℝ) / (L : ℝ) ≤ 4 / (m : ℝ) ^ ((1 : ℝ) / 4) := by
    have hKn : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show K ≤ n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_geR : (n : ℝ) ^ 2 ≤ (L : ℝ) := by exact_mod_cast hL_ge_sq
    have hm_le_2n : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show m ≤ 2 * n by omega)
    have h1 : 2 * (K : ℝ) / (L : ℝ) ≤ 4 / (m : ℝ) := by
      have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
      rw [div_le_div_iff₀ hLposR hm_pos]
      nlinarith
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hm14_le_m : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (m : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
    have h2 : 4 / (m : ℝ) ≤ 4 / (m : ℝ) ^ ((1 : ℝ) / 4) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hm_pos _) hm14_le_m
    exact h1.trans h2
  calc ‖syrHatBiased 3 (1 / 2) m ξ‖
      ≤ ∑' S : ℕ, f S := hstep
    _ = (∑ S ∈ Finset.Ico K (K + L), f S) + ∑' j : ℕ, f (j + (K + L)) := by rw [hsplit_tsum, hhead_eq]
    _ ≤ Real.sqrt (E_sup * (2 * Real.sqrt (K : ℝ))⁻¹) + 2 * (K : ℝ) / (L : ℝ) := add_le_add hmain htail
    _ ≤ Real.sqrt E_sup / (m : ℝ) ^ ((1 : ℝ) / 4) + 4 / (m : ℝ) ^ ((1 : ℝ) / 4) :=
        add_le_add hmain_bound htail_bound
    _ = C / (m : ℝ) ^ ((1 : ℝ) / 4) := by dsimp [C]; ring

/-- Direct corollary of `theorem_zero_phase_rajchman_from_parseval` for unweighted `syrHat 3 m ξ`. -/
theorem corollary_zero_phase_rajchman_syrHat :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (ξ : ZMod (3 ^ m)), ¬ (3 ∣ ξ.val) →
      ‖syrHat 3 m ξ‖ ≤ C / (m : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨C, hC, h⟩ := theorem_zero_phase_rajchman_from_parseval
  refine ⟨C, hC, fun m hm ξ hξ => ?_⟩
  rw [← syrHatBiased_half_eq_syrHat 3 m ξ]
  exact h m hm ξ hξ

/-- Canonical symmetric residue of `a : ℤ` modulo `m > 0`, lying in `(-m/2, m/2]`. -/
def symMod (a m : ℤ) : ℤ :=
  let r := a % m
  if 2 * r > m then r - m else r

private lemma symMod_modEq (a m : ℤ) : symMod a m ≡ a [ZMOD m] := by
  unfold symMod
  dsimp only
  split_ifs
  · exact Int.modEq_iff_dvd.mpr ⟨a / m + 1, by
      have := Int.emod_add_mul_ediv a m; linarith⟩
  · exact Int.mod_modEq a m

private lemma symMod_bounds (a m : ℤ) (hm : 0 < m) :
    -m < 2 * symMod a m ∧ 2 * symMod a m ≤ m := by
  unfold symMod
  dsimp only
  have h0 : 0 ≤ a % m := Int.emod_nonneg a hm.ne'
  have hlt : a % m < m := Int.emod_lt_of_pos a hm
  split_ifs with h <;> omega

private lemma symMod_eq_of_bounds {x a m : ℤ} (hm : 0 < m) (hmod : x ≡ a [ZMOD m])
    (hlo : -m < 2 * x) (hhi : 2 * x ≤ m) : x = symMod a m := by
  have hb := symMod_bounds a m hm
  have hdiff : m ∣ x - symMod a m := Int.modEq_iff_dvd.mp (hmod.trans (symMod_modEq a m).symm).symm
  obtain ⟨q, hq⟩ := hdiff
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  linarith

/-- Symmetric residue `v(M, S) := 2^{-S} mod_sym 3^M ∈ (-3^M/2, 3^M/2)`. -/
def vSymMod3 (M S : ℕ) : ℤ :=
  symMod ((invTwo (3 ^ M) ^ S).val : ℤ) (3 ^ M : ℤ)

/-- Symmetric residue `k_{M, N} := (-3^{-M}) mod_sym 2^N ∈ (-2^{N-1}, 2^{N-1}]`. -/
def kSymMod2 (M N : ℕ) : ℤ :=
  symMod (-(((((3 ^ M : ℕ) : ZMod (2 ^ N))⁻¹).val : ℤ))) (2 ^ N : ℤ)

private lemma vSymMod3_spec (M S : ℕ) :
    ((3 ^ M : ℕ) : ℤ) ∣ (2 ^ S : ℤ) * vSymMod3 M S - 1 ∧
    2 * |vSymMod3 M S| < (3 ^ M : ℤ) := by
  have hm : (0 : ℤ) < (3 ^ M : ℤ) := pow_pos (by norm_num) M
  have hmod := symMod_modEq ((invTwo (3 ^ M) ^ S).val : ℤ) (3 ^ M : ℤ)
  have h2inv : (2 : ZMod (3 ^ M)) ^ S * invTwo (3 ^ M) ^ S = 1 :=
    pow_two_mul_pow_invTwo_qpow (by decide : Odd 3) M S
  have hcongr : (2 ^ S : ℤ) * ((invTwo (3 ^ M) ^ S).val : ℤ) ≡ 1 [ZMOD (3 ^ M : ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, h2inv]
  have hmul : (2 ^ S : ℤ) * vSymMod3 M S ≡ 1 [ZMOD (3 ^ M : ℕ)] :=
    (Int.ModEq.mul_left (2 ^ S : ℤ) hmod).trans hcongr
  have hdvd : ((3 ^ M : ℕ) : ℤ) ∣ (2 ^ S : ℤ) * vSymMod3 M S - 1 := by
    have := Int.modEq_iff_dvd.mp hmul.symm
    simpa using this
  have hb : -(3 ^ M : ℤ) < 2 * vSymMod3 M S ∧ 2 * vSymMod3 M S ≤ (3 ^ M : ℤ) :=
    symMod_bounds ((invTwo (3 ^ M) ^ S).val : ℤ) (3 ^ M : ℤ) hm
  have hodd : (3 ^ M : ℤ) % 2 = 1 := by
    have hnat : 3 ^ M % 2 = 1 := by
      have : Odd (3 ^ M) := (by decide : Odd 3).pow
      exact Nat.odd_iff.mp this
    exact_mod_cast hnat
  have hlt : 2 * |vSymMod3 M S| < (3 ^ M : ℤ) := by
    rcases le_or_gt 0 (vSymMod3 M S) with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  exact ⟨hdvd, hlt⟩

private lemma kSymMod2_spec (M N : ℕ) :
    ((2 ^ N : ℕ) : ℤ) ∣ kSymMod2 M N * (3 ^ M : ℤ) + 1 ∧
    -(2 ^ N : ℤ) < 2 * kSymMod2 M N ∧ 2 * kSymMod2 M N ≤ (2 ^ N : ℤ) := by
  have hm : (0 : ℤ) < (2 ^ N : ℤ) := pow_pos (by norm_num) N
  have hmod := symMod_modEq (-(((((3 ^ M : ℕ) : ZMod (2 ^ N))⁻¹).val : ℤ))) (2 ^ N : ℤ)
  have hcop : Nat.Coprime (3 ^ M) (2 ^ N) := (by decide : Nat.Coprime 3 2).pow M N
  have hinv : ((3 ^ M : ℕ) : ZMod (2 ^ N))⁻¹ * ((3 ^ M : ℕ) : ZMod (2 ^ N)) = 1 := by
    have hu : IsUnit ((3 ^ M : ℕ) : ZMod (2 ^ N)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hu
  have hcongr : (-(((((3 ^ M : ℕ) : ZMod (2 ^ N))⁻¹).val : ℤ))) * (3 ^ M : ℤ) ≡ -1 [ZMOD (2 ^ N : ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_neg, Int.cast_one]
    have h3 : ((3 ^ M : ℤ) : ZMod (2 ^ N)) = ((3 ^ M : ℕ) : ZMod (2 ^ N)) := by push_cast; rfl
    rw [h3, neg_mul, hinv]
  have hmul : kSymMod2 M N * (3 ^ M : ℤ) ≡ -1 [ZMOD (2 ^ N : ℕ)] :=
    (Int.ModEq.mul_right (3 ^ M : ℤ) hmod).trans hcongr
  have hdvd : ((2 ^ N : ℕ) : ℤ) ∣ kSymMod2 M N * (3 ^ M : ℤ) + 1 := by
    have := Int.modEq_iff_dvd.mp hmul.symm
    simpa [sub_neg_eq_add] using this
  have hb := symMod_bounds (-(((((3 ^ M : ℕ) : ZMod (2 ^ N))⁻¹).val : ℤ))) (2 ^ N : ℤ) hm
  exact ⟨hdvd, hb.1, hb.2⟩

/-- **Theorem 7 (`theorem_exact_2adic_bitrun_equivalence`):**
    Exact `2`-adic bit-run iff equivalence (`Wave 261B` Theorem 2(1)):
    for every `M ≥ 1`, `S ≥ 1`, `R : ℕ`, `d ≥ 1` with `2 ≤ d ∨ 2 ≤ S + R`
    (covering all thresholds `d ≥ 2`, including `1/12` at `d = 6` and `1/24` at `d = 12`,
    as well as `d = 1` whenever `S + R ≥ 2`),
    `(2 * d * |v(M, S)| < 3^M ∧ 2^R ∣ v(M, S)) ↔ 2 * d * |k_{M, S+R} * 3^M + 1| < 2^S * 3^M`. -/
theorem theorem_exact_2adic_bitrun_equivalence
    (M S R d : ℕ) (hM : 1 ≤ M) (hS : 1 ≤ S) (hd : 1 ≤ d) (hedge : 2 ≤ d ∨ 2 ≤ S + R) :
    (2 * (d : ℤ) * |vSymMod3 M S| < (3 ^ M : ℤ) ∧ ((2 ^ R : ℕ) : ℤ) ∣ vSymMod3 M S) ↔
      2 * (d : ℤ) * |kSymMod2 M (S + R) * (3 ^ M : ℤ) + 1| < (2 ^ S : ℤ) * (3 ^ M : ℤ) := by
  have h3M_ge3 : (3 : ℤ) ≤ (3 ^ M : ℤ) := by
    have : 3 ≤ 3 ^ M := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ M := Nat.pow_le_pow_right (by omega) hM
    exact_mod_cast this
  have h2S_pos : (0 : ℤ) < (2 ^ S : ℤ) := pow_pos (by norm_num) S
  have h2SR_pos : (0 : ℤ) < (2 ^ (S + R) : ℤ) := pow_pos (by norm_num) (S + R)
  obtain ⟨hv_dvd, hv_lt⟩ := vSymMod3_spec M S
  obtain ⟨hk_dvd, hk_lo, hk_hi⟩ := kSymMod2_spec M (S + R)
  constructor
  · -- Forward (`→`)
    rintro ⟨hv_small, ⟨q, hq⟩⟩
    obtain ⟨k, hk⟩ := hv_dvd
    have hk_eq : k * (3 ^ M : ℤ) + 1 = (2 ^ S : ℤ) * vSymMod3 M S := by
      push_cast at hk; linarith
    have hk_dvd2 : ((2 ^ (S + R) : ℕ) : ℤ) ∣ k * (3 ^ M : ℤ) + 1 := by
      rw [hk_eq, hq]; refine ⟨q, ?_⟩; push_cast; rw [pow_add]; ring
    have hk_small : 2 * (d : ℤ) * |k * (3 ^ M : ℤ) + 1| < (2 ^ S : ℤ) * (3 ^ M : ℤ) := by
      rw [hk_eq, abs_mul, abs_of_pos h2S_pos]
      nlinarith
    -- Show `k = kSymMod2 M (S + R)` by bounding `|k|`.
    have hk_mod : k ≡ kSymMod2 M (S + R) [ZMOD (2 ^ (S + R) : ℤ)] := by
      have hsub : ((2 ^ (S + R) : ℕ) : ℤ) ∣ (k - kSymMod2 M (S + R)) * (3 ^ M : ℤ) := by
        have h1 := dvd_sub hk_dvd2 hk_dvd
        simpa [sub_mul] using h1
      have hcop : IsCoprime ((2 ^ (S + R) : ℕ) : ℤ) ((3 ^ M : ℕ) : ℤ) := by
        exact_mod_cast ((by decide : Nat.Coprime 2 3).pow (S + R) M).isCoprime
      have hdvd_diff : ((2 ^ (S + R) : ℕ) : ℤ) ∣ (k - kSymMod2 M (S + R)) :=
        hcop.dvd_of_dvd_mul_right (by simpa using hsub)
      exact Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr hdvd_diff)
    -- `k` is odd since `2 ∣ k * 3^M + 1`.
    have hk_odd : k % 2 ≠ 0 := by
      have h2dvd : (2 : ℤ) ∣ k * (3 ^ M : ℤ) + 1 :=
        (Int.ofNat_dvd.mpr (dvd_pow_self 2 (by omega : S + R ≠ 0))).trans hk_dvd2
      obtain ⟨u, hu⟩ := h2dvd
      have h3odd : (3 ^ M : ℤ) % 2 = 1 := by
        have : Odd (3 ^ M) := (by decide : Odd 3).pow
        exact_mod_cast Nat.odd_iff.mp this
      have hmod := congrArg (· % 2) hu
      rw [Int.add_emod, Int.mul_emod, h3odd] at hmod
      omega
    have hk_eq_sym : k = kSymMod2 M (S + R) := by
      rcases hedge with hd2 | hSR2
      · by_cases hS1R0 : S = 1 ∧ R = 0
        · -- Impossible under `d ≥ 2`: `k` is odd so `|k| ≥ 1`, giving `4(3^M - 1) < 2 * 3^M`.
          rcases hS1R0 with ⟨rfl, rfl⟩
          have habs_k : 1 ≤ |k| := by
            rcases lt_or_gt_of_ne (show k ≠ 0 by omega) with h | h <;> [rw [abs_of_neg h]; rw [abs_of_pos h]] <;> omega
          have htri : |k| * (3 ^ M : ℤ) - 1 ≤ |k * (3 ^ M : ℤ) + 1| := by
            have := abs_sub_abs_le_abs_sub (k * (3 ^ M : ℤ)) (-1)
            rw [sub_neg_eq_add, abs_mul, abs_of_pos (by linarith : (0 : ℤ) < 3 ^ M)] at this
            simpa using this
          have hdZ : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd2
          have h1 : 4 * |k * (3 ^ M : ℤ) + 1| ≤ 2 * (d : ℤ) * |k * (3 ^ M : ℤ) + 1| := by
            nlinarith [abs_nonneg (k * (3 ^ M : ℤ) + 1)]
          norm_num at hk_small
          nlinarith
        · have hSR2' : 2 ≤ S + R := by omega
          have htri : |k| * (3 ^ M : ℤ) - 1 ≤ |k * (3 ^ M : ℤ) + 1| := by
            have := abs_sub_abs_le_abs_sub (k * (3 ^ M : ℤ)) (-1)
            rw [sub_neg_eq_add, abs_mul, abs_of_pos (by linarith : (0 : ℤ) < 3 ^ M)] at this
            simpa using this
          have h2k_le : 2 * |k| * (3 ^ M : ℤ) ≤ (2 ^ S : ℤ) * (3 ^ M : ℤ) + 1 := by
            have hdZ : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
            nlinarith [abs_nonneg (k * (3 ^ M : ℤ) + 1)]
          have hk_le_half : 2 * |k| ≤ (2 ^ S : ℤ) := by nlinarith
          have hk_strict : 2 * |k| < (2 ^ (S + R) : ℤ) := by
            by_cases hR0 : R = 0
            · subst hR0
              simp only [add_zero] at hSR2' ⊢
              -- `2^S` is divisible by 4, while `2 * |k| ≡ 2 (mod 4)` since `k` is odd!
              have h4 : (4 : ℤ) ∣ (2 ^ S : ℤ) := by
                have : 2 ^ 2 ∣ 2 ^ S := Nat.pow_dvd_pow 2 hSR2'
                exact_mod_cast this
              have hne : 2 * |k| ≠ (2 ^ S : ℤ) := by
                intro heq
                rcases le_or_gt 0 k with h | h
                · rw [abs_of_nonneg h] at heq; omega
                · rw [abs_of_neg h] at heq; omega
              omega
            · have h2R : (2 : ℤ) ≤ (2 ^ R : ℤ) := by
                have : 2 ≤ 2 ^ R := by
                  calc 2 = 2 ^ 1 := (pow_one 2).symm
                    _ ≤ 2 ^ R := Nat.pow_le_pow_right (by omega) (by omega)
                exact_mod_cast this
              rw [pow_add]
              nlinarith
          have hlo : -(2 ^ (S + R) : ℤ) < 2 * k := by
            rcases le_or_gt 0 k with h | h <;> [rw [abs_of_nonneg h] at hk_strict; rw [abs_of_neg h] at hk_strict] <;> omega
          have hhi : 2 * k ≤ (2 ^ (S + R) : ℤ) := by
            rcases le_or_gt 0 k with h | h <;> [rw [abs_of_nonneg h] at hk_strict; rw [abs_of_neg h] at hk_strict] <;> omega
          have hdiff := Int.modEq_iff_dvd.mp hk_mod.symm
          obtain ⟨t, ht⟩ := hdiff
          have ht0 : t = 0 := by nlinarith
          rw [ht0, mul_zero] at ht
          linarith
      · have htri : |k| * (3 ^ M : ℤ) - 1 ≤ |k * (3 ^ M : ℤ) + 1| := by
          have := abs_sub_abs_le_abs_sub (k * (3 ^ M : ℤ)) (-1)
          rw [sub_neg_eq_add, abs_mul, abs_of_pos (by linarith : (0 : ℤ) < 3 ^ M)] at this
          simpa using this
        have h2k_le : 2 * |k| * (3 ^ M : ℤ) ≤ (2 ^ S : ℤ) * (3 ^ M : ℤ) + 1 := by
          have hdZ : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
          nlinarith [abs_nonneg (k * (3 ^ M : ℤ) + 1)]
        have hk_le_half : 2 * |k| ≤ (2 ^ S : ℤ) := by nlinarith
        have hk_strict : 2 * |k| < (2 ^ (S + R) : ℤ) := by
          by_cases hR0 : R = 0
          · subst hR0
            simp only [add_zero] at hSR2 ⊢
            have h4 : (4 : ℤ) ∣ (2 ^ S : ℤ) := by
              have : 2 ^ 2 ∣ 2 ^ S := Nat.pow_dvd_pow 2 hSR2
              exact_mod_cast this
            have hne : 2 * |k| ≠ (2 ^ S : ℤ) := by
              intro heq
              rcases le_or_gt 0 k with h | h
              · rw [abs_of_nonneg h] at heq; omega
              · rw [abs_of_neg h] at heq; omega
            omega
          · have h2R : (2 : ℤ) ≤ (2 ^ R : ℤ) := by
              have : 2 ≤ 2 ^ R := by
                calc 2 = 2 ^ 1 := (pow_one 2).symm
                  _ ≤ 2 ^ R := Nat.pow_le_pow_right (by omega) (by omega)
              exact_mod_cast this
            rw [pow_add]
            nlinarith
        have hlo : -(2 ^ (S + R) : ℤ) < 2 * k := by
          rcases le_or_gt 0 k with h | h <;> [rw [abs_of_nonneg h] at hk_strict; rw [abs_of_neg h] at hk_strict] <;> omega
        have hhi : 2 * k ≤ (2 ^ (S + R) : ℤ) := by
          rcases le_or_gt 0 k with h | h <;> [rw [abs_of_nonneg h] at hk_strict; rw [abs_of_neg h] at hk_strict] <;> omega
        have hdiff := Int.modEq_iff_dvd.mp hk_mod.symm
        obtain ⟨t, ht⟩ := hdiff
        have ht0 : t = 0 := by nlinarith
        rw [ht0, mul_zero] at ht
        linarith
    rwa [← hk_eq_sym]
  · -- Backward (`←`)
    intro hk_small
    obtain ⟨q, hq⟩ := hk_dvd
    set v : ℤ := (2 ^ R : ℤ) * q
    have h2Sv : (2 ^ S : ℤ) * v = kSymMod2 M (S + R) * (3 ^ M : ℤ) + 1 := by
      dsimp [v]; push_cast at hq; rw [pow_add] at hq; linarith
    have hv_small : 2 * (d : ℤ) * |v| < (3 ^ M : ℤ) := by
      rw [← h2Sv, abs_mul, abs_of_pos h2S_pos] at hk_small
      nlinarith
    have hv_sym : v = vSymMod3 M S := by
      have hdZ : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
      have hv_half : 2 * |v| < (3 ^ M : ℤ) := by nlinarith [abs_nonneg v]
      have hcongr : (2 ^ S : ℤ) * v ≡ (2 ^ S : ℤ) * vSymMod3 M S [ZMOD (3 ^ M : ℕ)] := by
        have h1 : ((3 ^ M : ℕ) : ℤ) ∣ (2 ^ S : ℤ) * v - 1 := ⟨kSymMod2 M (S + R), by push_cast; linarith⟩
        have hdiff := dvd_sub h1 hv_dvd
        exact Int.modEq_iff_dvd.mpr (by simpa [sub_sub_sub_cancel_right] using dvd_neg.mpr hdiff)
      have hcop : IsCoprime ((2 ^ S : ℕ) : ℤ) ((3 ^ M : ℕ) : ℤ) := by
        exact_mod_cast ((by decide : Nat.Coprime 2 3).pow S M).isCoprime
      have hdvd_v : ((3 ^ M : ℕ) : ℤ) ∣ (v - vSymMod3 M S) := by
        have h1 := Int.modEq_iff_dvd.mp hcongr.symm
        have h2 : ((3 ^ M : ℕ) : ℤ) ∣ ((2 ^ S : ℕ) : ℤ) * (v - vSymMod3 M S) := by
          push_cast at h1 ⊢; convert h1 using 1; ring
        exact hcop.symm.dvd_of_dvd_mul_left h2
      obtain ⟨t, ht⟩ := hdvd_v
      have ht0 : t = 0 := by
        have habs : |v - vSymMod3 M S| < (3 ^ M : ℤ) := by
          have := abs_sub v (vSymMod3 M S)
          linarith
        have h3posZ : (0 : ℤ) < ((3 ^ M : ℕ) : ℤ) := by positivity
        rcases le_or_gt 0 t with h | h
        · rw [ht, abs_mul, abs_of_pos h3posZ, abs_of_nonneg h] at habs
          push_cast at habs; nlinarith
        · rw [ht, abs_mul, abs_of_pos h3posZ, abs_of_neg h] at habs
          push_cast at habs; nlinarith
      rw [ht0, mul_zero] at ht
      linarith
    rw [← hv_sym]
    exact ⟨hv_small, ⟨q, by dsimp [v]⟩⟩

end Pillar2RajchmanAndBitRun

/-! ============================================================================================
## PILLAR 3: Supercritical `L^2` Diagonal Sum Identity & Exact Single/Double-Epoch
## `2`-Adic Shadow Repulsion Directly on Frozen `Collatz.Theory.syrIter` (`Wave 261D` Thms 1A & 2A)
============================================================================================ -/

section Pillar3SupercriticalAndShadowRepulsion

/-- Supercritical contraction parameter `α(q, s) = q / (2 s - 1)`. -/
noncomputable def superAlpha (q : ℕ) (s : ℝ) : ℝ :=
  (q : ℝ) / (2 * s - 1)

/-- In the supercritical regime `s > (q + 1) / 2`, we have `0 < α(q, s) < 1`. -/
theorem theorem_supercritical_diagonal_alpha_lt_one (q : ℕ) (hq : 3 ≤ q) {s : ℝ}
    (hs : ((q : ℝ) + 1) / 2 < s) :
    0 < superAlpha q s ∧ superAlpha q s < 1 := by
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden : 0 < 2 * s - 1 := by linarith
  unfold superAlpha
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Unnormalized fixed-sum slice diagonal `L^2` energy `L_ρ^{diag}(q, s, r, t, A)` (`ρ = 1/s`). -/
noncomputable def superDiagSlice (q : ℕ) (s : ℝ) (r t A : ℕ) : ℝ :=
  if r = 0 then (if A = 0 then (q : ℝ) ^ t else 0)
  else if A < r then 0
  else
    let ρ : ℝ := 1 / s
    (q : ℝ) ^ t * (Nat.choose (A - 1) (r - 1) : ℝ) * ρ ^ (2 * r) * (1 - ρ) ^ (2 * (A - r))

/-- Negative binomial power series identity `∑' k, C(k + m, m) * x^k = ((1 - x)⁻¹)^(m + 1)`
    for `0 ≤ x < 1`. -/
private lemma summable_and_tsum_choose_mul_pow (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun k : ℕ => (Nat.choose (k + m) m : ℝ) * x ^ k) ∧
    ∑' k : ℕ, (Nat.choose (k + m) m : ℝ) * x ^ k = ((1 - x)⁻¹) ^ (m + 1) := by
  induction m with
  | zero =>
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
    exact ⟨summable_geometric_of_lt_one hx0 hx1, by rw [pow_one]; exact tsum_geometric_of_lt_one hx0 hx1⟩
  | succ m ih =>
    obtain ⟨hsm, htm⟩ := ih
    have hsg : Summable (fun j : ℕ => x ^ j) := summable_geometric_of_lt_one hx0 hx1
    have htg : ∑' j : ℕ, x ^ j = (1 - x)⁻¹ := tsum_geometric_of_lt_one hx0 hx1
    have hs_prod : Summable (fun p : ℕ × ℕ => x ^ p.1 * ((Nat.choose (p.2 + m) m : ℝ) * x ^ p.2)) :=
      hsg.mul_of_nonneg hsm (fun _ => pow_nonneg hx0 _) (fun _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _))
    have htsum_prod : ∑' p : ℕ × ℕ, x ^ p.1 * ((Nat.choose (p.2 + m) m : ℝ) * x ^ p.2) =
        ((1 - x)⁻¹) ^ (m + 2) := by
      rw [(tsum_mul_tsum_of_summable_norm hsg.norm hsm.norm).symm, htg, htm, ← pow_succ']
    -- Group fibers `p.1 + p.2 = k` and use hockey-stick `∑_{j=0}^k C(j + m, m) = C(k + m + 1, m + 1)`.
    have hhockey : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), Nat.choose (j + m) m = Nat.choose (k + m + 1) (m + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk]
        have h1 : k + 1 + m + 1 = (k + m + 1) + 1 := by omega
        have h2 : k + 1 + m = k + m + 1 := by omega
        rw [h1, h2, Nat.choose_succ_succ (k + m + 1) m, add_comm]
    have hanti := summable_and_tsum_antidiag
      (fun a b => x ^ a * ((Nat.choose (b + m) m : ℝ) * x ^ b)) hs_prod
    have hfun : (fun k : ℕ => ∑ j ∈ Finset.range (k + 1),
          x ^ (k - j) * ((Nat.choose (j + m) m : ℝ) * x ^ j)) =
        fun k => (Nat.choose (k + (m + 1)) (m + 1) : ℝ) * x ^ k := by
      ext k
      have hterm : ∀ j ∈ Finset.range (k + 1),
          x ^ (k - j) * ((Nat.choose (j + m) m : ℝ) * x ^ j) =
          (Nat.choose (j + m) m : ℝ) * x ^ k := fun j hj => by
        have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc x ^ (k - j) * ((Nat.choose (j + m) m : ℝ) * x ^ j)
            = (Nat.choose (j + m) m : ℝ) * (x ^ (k - j) * x ^ j) := by ring
          _ = (Nat.choose (j + m) m : ℝ) * x ^ k := by rw [← pow_add, Nat.sub_add_cancel hle]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hcast : (∑ j ∈ Finset.range (k + 1), (Nat.choose (j + m) m : ℝ)) =
          (Nat.choose (k + (m + 1)) (m + 1) : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) (hhockey k)
        simpa [add_assoc] using this
      rw [hcast]
    rw [hfun] at hanti
    exact ⟨hanti.1, hanti.2.trans htsum_prod⟩

/-- **Theorem 8 (`theorem_supercritical_diagonal_sum_identity`):**
    Exact supercritical `L^2` diagonal sum identity (`Wave 261D` Theorem 1A(1)):
    for ALL odd `q ≥ 3`, real `s > (q + 1) / 2`, and `r ≤ t`,
    `∑'_{k : ℕ} L_ρ^{diag}(q, s, r, t, r + k) = q^{t - r} · α(q, s)^r`. -/
theorem theorem_supercritical_diagonal_sum_identity
    (q r t : ℕ) (hq_odd : Odd q) (hq3 : 3 ≤ q) (hrt : r ≤ t) {s : ℝ} (hs : ((q : ℝ) + 1) / 2 < s) :
    ∑' k : ℕ, superDiagSlice q s r t (r + k) = (q : ℝ) ^ (t - r) * superAlpha q s ^ r := by
  have _ := hq_odd
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hs1 : 1 < s := by linarith
  have hs0 : 0 < s := by linarith
  cases r with
  | zero =>
    simp only [zero_add, Nat.sub_zero, pow_zero, mul_one]
    have h : (fun k : ℕ => superDiagSlice q s 0 t k) = fun k => if k = 0 then (q : ℝ) ^ t else 0 := by
      ext k; unfold superDiagSlice; simp
    rw [h, tsum_ite_eq]
  | succ r =>
    set ρ : ℝ := 1 / s
    have hρ0 : 0 < ρ := by positivity
    have hρ1 : ρ < 1 := (div_lt_one hs0).mpr hs1
    set x : ℝ := (1 - ρ) ^ 2
    have hx0 : 0 ≤ x := sq_nonneg _
    have hx1 : x < 1 := by nlinarith
    have hterm : ∀ k : ℕ, superDiagSlice q s (r + 1) t (r + 1 + k) =
        ((q : ℝ) ^ t * ρ ^ (2 * (r + 1))) * ((Nat.choose (k + r) r : ℝ) * x ^ k) := fun k => by
      unfold superDiagSlice
      simp only [Nat.succ_ne_zero, show ¬ r + 1 + k < r + 1 by omega, ↓reduceIte]
      have h1 : r + 1 + k - 1 = k + r := by omega
      have h2 : r + 1 - 1 = r := by omega
      have h3 : r + 1 + k - (r + 1) = k := by omega
      rw [h1, h2, h3]
      dsimp only [ρ, x]
      rw [← pow_mul]
      ring
    simp_rw [hterm]
    obtain ⟨_, htsum⟩ := summable_and_tsum_choose_mul_pow r hx0 hx1
    rw [tsum_mul_left, htsum]
    -- Algebraic simplification: `q^t * ρ^(2*(r+1)) * (1 - (1 - ρ)^2)^{-(r+1)} = q^{t - (r+1)} * (q / (2s - 1))^{r+1}`.
    have h2s1 : 0 < 2 * s - 1 := by linarith
    have hfrac : ρ ^ 2 * (1 - x)⁻¹ = (2 * s - 1)⁻¹ := by
      dsimp only [ρ, x]
      have hden : 1 - (1 - 1 / s) ^ 2 = (2 * s - 1) / s ^ 2 := by
        field_simp [hs0.ne']; ring
      rw [hden, inv_div]
      field_simp [hs0.ne', h2s1.ne']
    have hqt : (q : ℝ) ^ t = (q : ℝ) ^ (t - (r + 1)) * (q : ℝ) ^ (r + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hrt]
    calc (q : ℝ) ^ t * ρ ^ (2 * (r + 1)) * ((1 - x)⁻¹) ^ (r + 1)
        = (q : ℝ) ^ t * (ρ ^ 2 * (1 - x)⁻¹) ^ (r + 1) := by
          rw [mul_pow, ← pow_mul, mul_assoc]
      _ = (q : ℝ) ^ (t - (r + 1)) * (q : ℝ) ^ (r + 1) * ((2 * s - 1)⁻¹) ^ (r + 1) := by
          rw [hqt, hfrac]
      _ = (q : ℝ) ^ (t - (r + 1)) * ((q : ℝ) * (2 * s - 1)⁻¹) ^ (r + 1) := by
          rw [mul_pow, mul_assoc]
      _ = (q : ℝ) ^ (t - (r + 1)) * superAlpha q s ^ (r + 1) := by
          unfold superAlpha; rw [div_eq_mul_inv]

/-- Companion total-sum version `∑' A : ℕ, superDiagSlice q s r t A = q^{t - r} * α(q, s)^r`. -/
theorem theorem_supercritical_diagonal_tsum_all
    (q r t : ℕ) (hq_odd : Odd q) (hq3 : 3 ≤ q) (hrt : r ≤ t) {s : ℝ} (hs : ((q : ℝ) + 1) / 2 < s) :
    ∑' A : ℕ, superDiagSlice q s r t A = (q : ℝ) ^ (t - r) * superAlpha q s ^ r := by
  have hshift : ∑' A : ℕ, superDiagSlice q s r t A = ∑' k : ℕ, superDiagSlice q s r t (r + k) := by
    have hzero : ∀ A < r, superDiagSlice q s r t A = 0 := fun A hA => by
      unfold superDiagSlice
      simp only [show r ≠ 0 by omega, hA, ↓reduceIte]
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hs1 : 1 < s := by linarith
    have hs0 : 0 < s := by linarith
    have hs_tail : Summable (fun k : ℕ => superDiagSlice q s r t (r + k)) := by
      cases r with
      | zero =>
        have h : (fun k : ℕ => superDiagSlice q s 0 t (0 + k)) =
            fun k => if k = 0 then (q : ℝ) ^ t else 0 := by
          ext k; unfold superDiagSlice; simp
        rw [h]
        exact summable_of_ne_finset_zero (s := {0}) (fun k hk => by
          have hne : k ≠ 0 := by simpa using hk
          simp [hne])
      | succ r =>
        set ρ : ℝ := 1 / s
        set x : ℝ := (1 - ρ) ^ 2
        have hρ0 : 0 < ρ := by positivity
        have hρ1 : ρ < 1 := (div_lt_one hs0).mpr hs1
        have hx0 : 0 ≤ x := sq_nonneg _
        have hx1 : x < 1 := by nlinarith
        have hterm : (fun k : ℕ => superDiagSlice q s (r + 1) t (r + 1 + k)) =
            fun k => ((q : ℝ) ^ t * ρ ^ (2 * (r + 1))) * ((Nat.choose (k + r) r : ℝ) * x ^ k) := by
          ext k; unfold superDiagSlice
          simp only [Nat.succ_ne_zero, show ¬ r + 1 + k < r + 1 by omega, ↓reduceIte]
          have h1 : r + 1 + k - 1 = k + r := by omega
          have h2 : r + 1 - 1 = r := by omega
          have h3 : r + 1 + k - (r + 1) = k := by omega
          rw [h1, h2, h3]; dsimp only [ρ, x]; rw [← pow_mul]; ring
        rw [hterm]
        exact (summable_and_tsum_choose_mul_pow r hx0 hx1).1.mul_left _
    have hs_all : Summable (fun A : ℕ => superDiagSlice q s r t A) :=
      (summable_nat_add_iff r).mp (by simpa only [add_comm] using hs_tail)
    rw [← hs_all.sum_add_tsum_nat_add r]
    have hfin0 : ∑ A ∈ Finset.range r, superDiagSlice q s r t A = 0 :=
      Finset.sum_eq_zero fun A hA => hzero A (Finset.mem_range.mp hA)
    rw [hfin0, zero_add]
    exact tsum_congr fun k => by rw [add_comm]
  rw [hshift]
  exact theorem_supercritical_diagonal_sum_identity q r t hq_odd hq3 hrt hs

/-- Repeat a valuation word `w : List ℕ` `m` consecutive times. -/
def repeatWord : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | m + 1, w => w ++ repeatWord m w

private lemma repeatWord_length (m : ℕ) (w : List ℕ) : (repeatWord m w).length = m * w.length := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih => simp [repeatWord, ih, Nat.succ_mul, add_comm]

private lemma repeatWord_sum (m : ℕ) (w : List ℕ) : (repeatWord m w).sum = m * w.sum := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih => simp [repeatWord, ih, Nat.succ_mul, add_comm]

/-- Composition identity for frozen `Collatz.Theory.syrIter`. -/
theorem theorem_syrIter_add (a b x : ℕ) :
    syrIter (a + b) x = syrIter b (syrIter a x) := by
  induction a generalizing x with
  | zero => simp [syrIter]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [syrIter]
    exact ih (syrStep x)

/-- Concatenation identity for frozen `Collatz.Theory.syrPath`. -/
theorem theorem_syrPath_add (a b x : ℕ) :
    syrPath (a + b) x = syrPath a x ++ syrPath b (syrIter a x) := by
  induction a generalizing x with
  | zero => simp [syrPath, syrIter]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [syrPath, syrIter, List.cons_append]
    rw [ih (syrStep x)]

/-- Concatenation identity for frozen `Collatz.Theory.syrOffset`. -/
theorem theorem_syrOffset_append (w₁ w₂ : List ℕ) :
    syrOffset (w₁ ++ w₂) = 3 ^ w₂.length * syrOffset w₁ + 2 ^ w₁.sum * syrOffset w₂ := by
  induction w₁ with
  | nil => simp [syrOffset]
  | cons a as ih =>
    simp only [List.cons_append, syrOffset, List.length_append, List.sum_cons, ih]
    rw [Nat.pow_add 3, Nat.pow_add 2]
    ring

/-- Single-period affine shadow identity on frozen `Collatz.Theory.syrIter`:
    if `syrPath P x = w` with `2^{S_P} < 3^P` and `D = 3^P - 2^{S_P}`, then
    `2^{S_P} * (D * syrIter P x + syrOffset w) = 3^P * (D * x + syrOffset w)`. -/
private lemma single_period_shadow_eq (w : List ℕ) (x : ℕ)
    (hlow : 2 ^ w.sum < 3 ^ w.length) (hpath : syrPath w.length x = w) :
    2 ^ w.sum * ((3 ^ w.length - 2 ^ w.sum) * syrIter w.length x + syrOffset w) =
      3 ^ w.length * ((3 ^ w.length - 2 ^ w.sum) * x + syrOffset w) := by
  have haff := syrAffine w.length x
  rw [hpath] at haff
  set D : ℕ := 3 ^ w.length - 2 ^ w.sum
  have hDadd : D + 2 ^ w.sum = 3 ^ w.length := Nat.sub_add_cancel hlow.le
  calc 2 ^ w.sum * (D * syrIter w.length x + syrOffset w)
      = D * (2 ^ w.sum * syrIter w.length x) + 2 ^ w.sum * syrOffset w := by ring
    _ = D * (3 ^ w.length * x + syrOffset w) + 2 ^ w.sum * syrOffset w := by rw [haff]
    _ = 3 ^ w.length * (D * x) + (D + 2 ^ w.sum) * syrOffset w := by ring
    _ = 3 ^ w.length * (D * x) + 3 ^ w.length * syrOffset w := by rw [hDadd]
    _ = 3 ^ w.length * (D * x + syrOffset w) := by ring

/-- Multi-period exact affine shadow identity on frozen `Collatz.Theory.syrIter`. -/
private lemma multi_period_shadow_eq (w : List ℕ) (m x₀ : ℕ)
    (hlow : 2 ^ w.sum < 3 ^ w.length)
    (hpath : syrPath (m * w.length) x₀ = repeatWord m w) :
    2 ^ (m * w.sum) * ((3 ^ w.length - 2 ^ w.sum) * syrIter (m * w.length) x₀ + syrOffset w) =
      3 ^ (m * w.length) * ((3 ^ w.length - 2 ^ w.sum) * x₀ + syrOffset w) := by
  induction m generalizing x₀ with
  | zero => simp [syrIter]
  | succ m ih =>
    have hsplit : (m + 1) * w.length = w.length + m * w.length := by ring
    rw [hsplit, theorem_syrPath_add] at hpath
    simp only [repeatWord] at hpath
    have hlen1 : (syrPath w.length x₀).length = w.length := syrPath_length _ _
    have ⟨hp1, hp2⟩ : syrPath w.length x₀ = w ∧ syrPath (m * w.length) (syrIter w.length x₀) = repeatWord m w :=
      List.append_inj hpath hlen1
    have h1 := single_period_shadow_eq w x₀ hlow hp1
    have h2 := ih (syrIter w.length x₀) hp2
    rw [hsplit, theorem_syrIter_add]
    set D : ℕ := 3 ^ w.length - 2 ^ w.sum
    calc 2 ^ ((m + 1) * w.sum) * (D * syrIter (m * w.length) (syrIter w.length x₀) + syrOffset w)
        = 2 ^ w.sum * (2 ^ (m * w.sum) * (D * syrIter (m * w.length) (syrIter w.length x₀) + syrOffset w)) := by
          rw [show (m + 1) * w.sum = w.sum + m * w.sum by ring, pow_add, mul_assoc]
      _ = 2 ^ w.sum * (3 ^ (m * w.length) * (D * syrIter w.length x₀ + syrOffset w)) := by rw [h2]
      _ = 3 ^ (m * w.length) * (2 ^ w.sum * (D * syrIter w.length x₀ + syrOffset w)) := by ring
      _ = 3 ^ (m * w.length) * (3 ^ w.length * (D * x₀ + syrOffset w)) := by rw [h1]
      _ = 3 ^ (w.length + m * w.length) * (D * x₀ + syrOffset w) := by
          rw [pow_add]; ring

/-- **Theorem 9 (`theorem_2adic_single_epoch_shadow_repulsion`):**
    Exact Single-Epoch `2`-Adic Shadow Repulsion directly on frozen `Collatz.Theory.syrIter`
    (`Wave 261D` Theorem 2A(2)): for ANY periodic parity word `w : List ℕ` of odd-length
    `P = w.length ≥ 1` and halving sum `S_P = w.sum` with `2^{S_P} < 3^P` (so `D = 3^P - 2^{S_P} > 0`
    and negative fixed point `r₀ = -Q(w) / D < 0`), if a positive integer `x₀ ≥ 1` executes `m ≥ 1`
    consecutive full periods of `w` under `syrIter`, then:
    1. `2^{m S_P} * (D * syrIter (m * P) x₀ + syrOffset w) = 3^{m P} * (D * x₀ + syrOffset w)`
    2. `2^{m S_P} ∣ (D * x₀ + syrOffset w)`
    3. `2^{m S_P} ≤ D * x₀ + syrOffset w` — proving unconditionally that no positive integer
       can shadow a low-`ā` periodic `2`-adic orbit indefinitely! -/
theorem theorem_2adic_single_epoch_shadow_repulsion
    (w : List ℕ) (m x₀ : ℕ)
    (hP : 1 ≤ w.length) (hlow : 2 ^ w.sum < 3 ^ w.length) (hm : 1 ≤ m) (hx₀ : 1 ≤ x₀)
    (hpath : syrPath (m * w.length) x₀ = repeatWord m w) :
    2 ^ (m * w.sum) * ((3 ^ w.length - 2 ^ w.sum) * syrIter (m * w.length) x₀ + syrOffset w) =
      3 ^ (m * w.length) * ((3 ^ w.length - 2 ^ w.sum) * x₀ + syrOffset w) ∧
    2 ^ (m * w.sum) ∣ ((3 ^ w.length - 2 ^ w.sum) * x₀ + syrOffset w) ∧
    2 ^ (m * w.sum) ≤ (3 ^ w.length - 2 ^ w.sum) * x₀ + syrOffset w := by
  have _ := hP
  have _ := hm
  have heq := multi_period_shadow_eq w m x₀ hlow hpath
  have hcop : Nat.Coprime (2 ^ (m * w.sum)) (3 ^ (m * w.length)) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  have hdvd_mul : 2 ^ (m * w.sum) ∣ 3 ^ (m * w.length) * ((3 ^ w.length - 2 ^ w.sum) * x₀ + syrOffset w) :=
    ⟨(3 ^ w.length - 2 ^ w.sum) * syrIter (m * w.length) x₀ + syrOffset w, heq.symm⟩
  have hdvd : 2 ^ (m * w.sum) ∣ ((3 ^ w.length - 2 ^ w.sum) * x₀ + syrOffset w) :=
    hcop.dvd_of_dvd_mul_left hdvd_mul
  have hDpos : 0 < 3 ^ w.length - 2 ^ w.sum := Nat.sub_pos_of_lt hlow
  have hpos : 0 < (3 ^ w.length - 2 ^ w.sum) * x₀ + syrOffset w := by nlinarith
  have hle : 2 ^ (m * w.sum) ≤ (3 ^ w.length - 2 ^ w.sum) * x₀ + syrOffset w :=
    Nat.le_of_dvd hpos hdvd
  exact ⟨heq, hdvd, hle⟩

/-- Logarithmic form of `theorem_2adic_single_epoch_shadow_repulsion`:
    `m * P ≤ (P / S_P) * log₂(D * x₀ + syrOffset w)` whenever `1 ≤ S_P`. -/
theorem theorem_2adic_single_epoch_shadow_log_bound
    (w : List ℕ) (m x₀ : ℕ)
    (hP : 1 ≤ w.length) (hSP : 1 ≤ w.sum) (hlow : 2 ^ w.sum < 3 ^ w.length)
    (hm : 1 ≤ m) (hx₀ : 1 ≤ x₀)
    (hpath : syrPath (m * w.length) x₀ = repeatWord m w) :
    ((m * w.length : ℕ) : ℝ) ≤
      ((w.length : ℝ) / (w.sum : ℝ)) *
        Real.logb 2 (((3 ^ w.length - 2 ^ w.sum) * x₀ + syrOffset w : ℕ) : ℝ) := by
  have hle := (theorem_2adic_single_epoch_shadow_repulsion w m x₀ hP hlow hm hx₀ hpath).2.2
  have hleR : ((2 : ℝ) ^ (m * w.sum)) ≤ (((3 ^ w.length - 2 ^ w.sum) * x₀ + syrOffset w : ℕ) : ℝ) := by
    exact_mod_cast hle
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (m * w.sum) := pow_pos (by norm_num) _
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h2pow_pos hleR
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have hSP_pos : (0 : ℝ) < (w.sum : ℝ) := Nat.cast_pos.mpr hSP
  have hP_nn : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ hSP_pos]
  calc ((m * w.length : ℕ) : ℝ) * (w.sum : ℝ)
      = (w.length : ℝ) * ((m * w.sum : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (w.length : ℝ) * Real.logb 2 (((3 ^ w.length - 2 ^ w.sum) * x₀ + syrOffset w : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog hP_nn

/-- Reset discrepancy `Δ_reset(w, u) = (2^B - 3^R) * Q(w) + D * C_u ∈ ℤ` (`Wave 261D` `(2.3)`). -/
def shadowResetDelta (w u : List ℕ) : ℤ :=
  ((2 ^ u.sum : ℤ) - (3 ^ u.length : ℤ)) * (syrOffset w : ℤ) +
    ((3 ^ w.length - 2 ^ w.sum : ℕ) : ℤ) * (syrOffset u : ℤ)

/-- **Theorem 10 (`theorem_2adic_double_epoch_reset_congruence`):**
    Exact Double-Epoch `2`-Adic Reset Congruence directly on frozen `Collatz.Theory.syrIter`
    (`Wave 261D` Theorem 2A(3)):
    if `x₀ ≥ 1` executes `m₁ ≥ 1` full periods of `w` (`P = w.length`, `S_P = w.sum`, `2^{S_P} < 3^P`),
    then resets via an arbitrary word `u` (`R = u.length`, `B = u.sum`), and then re-shadows `w`
    for `m₂ ≥ 1` full periods, then with quotient `q = (D * x₀ + Q(w)) / 2^{m₁ S_P}`:
    `2^{m₂ S_P + B} ∣ (3^{m₁ P + R} * q + Δ_reset(w, u))` in `ℤ`! -/
theorem theorem_2adic_double_epoch_reset_congruence
    (w u : List ℕ) (m₁ m₂ x₀ : ℕ)
    (hP : 1 ≤ w.length) (hlow : 2 ^ w.sum < 3 ^ w.length)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hx₀ : 1 ≤ x₀)
    (hpath₁ : syrPath (m₁ * w.length) x₀ = repeatWord m₁ w)
    (hreset : syrPath u.length (syrIter (m₁ * w.length) x₀) = u)
    (hpath₂ : syrPath (m₂ * w.length) (syrIter u.length (syrIter (m₁ * w.length) x₀)) = repeatWord m₂ w) :
    ((2 ^ (m₂ * w.sum + u.sum) : ℕ) : ℤ) ∣
      ((3 ^ (m₁ * w.length + u.length) : ℕ) : ℤ) *
        ((((3 ^ w.length - 2 ^ w.sum) * x₀ + syrOffset w) / 2 ^ (m₁ * w.sum) : ℕ) : ℤ) +
      shadowResetDelta w u := by
  set D : ℕ := 3 ^ w.length - 2 ^ w.sum
  set Q : ℕ := syrOffset w
  set x₁ : ℕ := syrIter (m₁ * w.length) x₀
  set x₂ : ℕ := syrIter u.length x₁
  set q : ℕ := (D * x₀ + Q) / 2 ^ (m₁ * w.sum)
  -- Epoch 1: `D * x₁ + Q = 3^{m₁ P} * q`.
  obtain ⟨heq₁, hdvd₁, _⟩ :=
    theorem_2adic_single_epoch_shadow_repulsion w m₁ x₀ hP hlow hm₁ hx₀ hpath₁
  have hq_mul : 2 ^ (m₁ * w.sum) * q = D * x₀ + Q := Nat.mul_div_cancel' hdvd₁
  have hx₁_eq : D * x₁ + Q = 3 ^ (m₁ * w.length) * q := by
    have hmul : 2 ^ (m₁ * w.sum) * (D * x₁ + Q) = 2 ^ (m₁ * w.sum) * (3 ^ (m₁ * w.length) * q) := by
      calc 2 ^ (m₁ * w.sum) * (D * x₁ + Q)
          = 3 ^ (m₁ * w.length) * (D * x₀ + Q) := heq₁
        _ = 3 ^ (m₁ * w.length) * (2 ^ (m₁ * w.sum) * q) := by rw [hq_mul]
        _ = 2 ^ (m₁ * w.sum) * (3 ^ (m₁ * w.length) * q) := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) _) hmul
  -- Reset step: `2^B * x₂ = 3^R * x₁ + syrOffset u`.
  have haff_u := syrAffine u.length x₁
  rw [hreset] at haff_u
  have hbridge : ((2 ^ u.sum : ℕ) : ℤ) * ((D * x₂ + Q : ℕ) : ℤ) =
      ((3 ^ (m₁ * w.length + u.length) : ℕ) : ℤ) * (q : ℤ) + shadowResetDelta w u := by
    have haffZ : (2 ^ u.sum : ℤ) * (x₂ : ℤ) = (3 ^ u.length : ℤ) * (x₁ : ℤ) + (syrOffset u : ℤ) := by
      exact_mod_cast haff_u
    have hx₁Z : (D : ℤ) * (x₁ : ℤ) + (Q : ℤ) = (3 ^ (m₁ * w.length) : ℤ) * (q : ℤ) := by
      exact_mod_cast hx₁_eq
    unfold shadowResetDelta
    push_cast
    rw [pow_add (3 : ℤ)]
    calc (2 : ℤ) ^ u.sum * ((D : ℤ) * (x₂ : ℤ) + (Q : ℤ))
        = (D : ℤ) * ((2 : ℤ) ^ u.sum * (x₂ : ℤ)) + (2 : ℤ) ^ u.sum * (Q : ℤ) := by ring
      _ = (D : ℤ) * ((3 : ℤ) ^ u.length * (x₁ : ℤ) + (syrOffset u : ℤ)) + (2 : ℤ) ^ u.sum * (Q : ℤ) := by
          rw [haffZ]
      _ = (3 : ℤ) ^ u.length * ((D : ℤ) * (x₁ : ℤ) + (Q : ℤ)) +
            ((2 : ℤ) ^ u.sum - (3 : ℤ) ^ u.length) * (Q : ℤ) + (D : ℤ) * (syrOffset u : ℤ) := by ring
      _ = (3 : ℤ) ^ u.length * ((3 : ℤ) ^ (m₁ * w.length) * (q : ℤ)) +
            ((2 : ℤ) ^ u.sum - (3 : ℤ) ^ u.length) * (Q : ℤ) + (D : ℤ) * (syrOffset u : ℤ) := by
          rw [hx₁Z]
      _ = (3 : ℤ) ^ (m₁ * w.length) * (3 : ℤ) ^ u.length * (q : ℤ) +
            (((2 : ℤ) ^ u.sum - (3 : ℤ) ^ u.length) * (Q : ℤ) + (D : ℤ) * (syrOffset u : ℤ)) := by ring
  -- Epoch 2: `2^{m₂ S_P} ∣ (D * x₂ + Q)`.
  have hx₂_pos : 1 ≤ x₂ := by
    -- `x₂` is positive because `2^B * x₂ = 3^R * x₁ + syrOffset u ≥ 1` (since `x₁ ≥ 1`).
    have hx₁_pos : 1 ≤ x₁ := by
      have h1 : 0 < 3 ^ (m₁ * w.length) * (D * x₀ + Q) := by
        have hDpos : 0 < D := Nat.sub_pos_of_lt hlow
        positivity
      have h2 : 0 < 2 ^ (m₁ * w.sum) * (D * x₁ + Q) := heq₁ ▸ h1
      by_contra h0
      have hx₁0 : x₁ = 0 := by omega
      change 2 ^ (m₁ * w.sum) * (D * x₁ + Q) = 3 ^ (m₁ * w.length) * (D * x₀ + Q) at heq₁
      have : 2 ^ (m₁ * w.sum) * Q = 3 ^ (m₁ * w.length) * (D * x₀ + Q) := by
        simpa [hx₁0] using heq₁
      -- Impossible since `3^{m₁ P} > 2^{m₁ S_P}` and `D * x₀ ≥ 1`!
      have hpow : 2 ^ (m₁ * w.sum) < 3 ^ (m₁ * w.length) := by
        rw [mul_comm m₁ w.sum, mul_comm m₁ w.length, pow_mul, pow_mul]
        exact Nat.pow_lt_pow_left hlow (by omega)
      have hDpos : 1 ≤ D := Nat.sub_pos_of_lt hlow
      nlinarith
    have h3pos : 0 < 3 ^ u.length * x₁ + syrOffset u := by positivity
    have h2pos : 0 < 2 ^ u.sum * x₂ := haff_u.symm ▸ h3pos
    by_contra h0
    have hx₂0 : x₂ = 0 := by omega
    simp [hx₂0] at h2pos
  have hdvd₂ : 2 ^ (m₂ * w.sum) ∣ (D * x₂ + Q) :=
    (theorem_2adic_single_epoch_shadow_repulsion w m₂ x₂ hP hlow hm₂ hx₂_pos hpath₂).2.1
  obtain ⟨r, hr⟩ := hdvd₂
  rw [← hbridge]
  refine ⟨(r : ℤ), ?_⟩
  have hrZ : ((D * x₂ + Q : ℕ) : ℤ) = ((2 ^ (m₂ * w.sum) : ℕ) : ℤ) * (r : ℤ) := by
    exact_mod_cast hr
  rw [hrZ]
  push_cast
  rw [pow_add]
  ring

end Pillar3SupercriticalAndShadowRepulsion

end Collatz.Wave262.SOL3AdicProjectionAndBitRunShadowRepulsion

/-! ============================================================================================
## AXIOM AUDIT (`#print axioms` ON EVERY TOP-LEVEL PUBLIC THEOREM)
============================================================================================ -/

section AxiomAudit
open Collatz.Wave262.SOL3AdicProjectionAndBitRunShadowRepulsion

#print axioms theorem_sol_3adic_nondivisibility
#print axioms theorem_sol_3adic_haar_projection_diagonalizes
#print axioms theorem_sol_fejer_single_scale_exact_zero_resonance
#print axioms theorem_sol_fejer_sum_exact_zero_resonance
#print axioms theorem_sol_resonance_count_le
#print axioms theorem_sol_indicator_tilt_inverse_expectation
#print axioms theorem_sol_L2_exact_flatness_witness
#print axioms theorem_orderOf_two_three_pow
#print axioms theorem_syrL2Sq_eq_sum_norm_sq_syrHat
#print axioms theorem_primitive_shell_energy_eq_pairExcess
#print axioms theorem_negBin_coll_le_inv_two_sqrt
#print axioms theorem_zero_phase_rajchman_from_parseval
#print axioms corollary_zero_phase_rajchman_syrHat
#print axioms theorem_exact_2adic_bitrun_equivalence
#print axioms theorem_supercritical_diagonal_alpha_lt_one
#print axioms theorem_supercritical_diagonal_sum_identity
#print axioms theorem_supercritical_diagonal_tsum_all
#print axioms theorem_syrIter_add
#print axioms theorem_syrPath_add
#print axioms theorem_syrOffset_append
#print axioms theorem_2adic_single_epoch_shadow_repulsion
#print axioms theorem_2adic_single_epoch_shadow_log_bound
#print axioms theorem_2adic_double_epoch_reset_congruence

end AxiomAudit
