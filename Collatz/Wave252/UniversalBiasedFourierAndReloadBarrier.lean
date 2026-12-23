import Collatz.Statement
import Collatz.Theory.SyracuseAndCircuits
import Collatz.Wave246.QAdicSyracuseESC
import Collatz.Wave247.UltrametricSyracuseDimension
import Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
import Collatz.Wave251.AllRealMultifractalAndUniversalRajchman
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Wave 252 — Universal Biased `q`-Adic Fourier Decay & Exact Global Reload-Defect / Mersenne Carry-Barrier

This standalone module (`Collatz/Wave252/UniversalBiasedFourierAndReloadBarrier.lean`) establishes
two interlocking 100% unconditional theorem families (zero external hypotheses, zero custom axioms,
standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only):

## Part 1: Universal Zero-Tao Biased Quasi-Polynomial & Super-Polynomial `q`-Adic Fourier Decay
For **every** odd integer `q ≥ 3` (prime, prime power, or composite) and **every** supercritical
geometric bias `ρ ∈ (0, 1)` satisfying `ρ * Real.log q < Real.log 2`:
1. `syrDistBiased` & `syrHatBiased` matching `syrDist` / `syrHat` / `syrHat3` identically at `ρ = 1 / 2`.
2. `lemma_biased_feynman_kac_two_step`: universal `q`-independent `(1, 2)`-vs-`(2, 1)` cancellation
   at threshold `1 / (4 * q)`.
3. `lemma_biased_coin_flip_crossing_binomial` & `lemma_biased_subcase1`: exact Pascal coin-flip
   crossing coupling `Bin(K, ρ)` and zero-residual Subcase 1 strong induction at `c = ρ * η_{q,ρ}`.
4. `lemma_universal_odd_q_order_two_pow` & `lemma_universal_odd_q_fresh_bits`: universal 2-adic
   order `ord_{2^E}(q) = 2^{E - v₀(q) + 1}` (`v₀(q) = multiplicity 2 (q^2 - 1) ≥ 3`), adelic
   partial-fraction identity, and exact 2-coset fresh-3-bit product average `(1 - 3 δ_q)^s`.
5. `lemma_biased_binomial_mod_M_fourier_tv`: exact Parseval + Jordan-inequality TV bound
   `TV(Bin(K, ρ) mod M, U_M) ≤ (1 / 2) * √(M - 1) * exp(-8 * ρ * (1 - ρ) * K / M^2)` for all
   `ρ ∈ (0, 1)`, `K ≥ 1`, `M ≥ 2`.
6. `theorem_universal_biased_quasipoly_fourier_decay` &
   `theorem_universal_biased_superpoly_fourier_decay`.

## Part 2: Exact Global Reload-Defect Algebra & Zero-Exception Mersenne Carry-Barrier
1. `theorem_global_reload_defect_identity` (with zero-exception `Collatz.iter` and positive-reload
   exponential defect corollaries).
2. `theorem_mersenne_carry_barrier_exact_descent` (plus general odd-`q` descent).
3. `theorem_mersenne_odd_L_exact_exit_one`: for every odd `L ≥ 3`, `x₀ = 2^L - 1` executes `L - 1`
   exact `a = 1` steps to `2 * 3^(L - 1) - 1`, then exits at `y_L = (3^L - 1) / 2 ≡ 1 (mod 4)`
   with `v₂(y_L + 1) = 1` identically.
4. `theorem_universal_reload_bit_injection_lower_bound`: exact single-reload divisibility,
   `v₂(d - 1) = 1` forcing, and unconditional finite-window Mersenne depth-bit conservation.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier

open scoped BigOperators
open Classical
open Collatz.Wave246.QAdicSyracuseESC
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave250.UnconditionalLowerNatDensityB1Pos
open Collatz.Wave251.AllRealMultifractalAndUniversalRajchman (eQ syrHat h_m_eq_three_pow_mul_syrDist)

/-! ## Section 1: Biased `q`-Adic Syracuse Distribution, Fourier Transform, & 2-Step Feynman–Kac -/

/-- Single-step geometric weight `P(b = a + 1) = ρ * (1 - ρ)^a` on `a : ℕ`. -/
noncomputable def geomBiased (ρ : ℝ) (a : ℕ) : ℝ :=
  ρ * (1 - ρ) ^ a

/-- Biased `q`-adic Syracuse word weight `w_ρ(u) = ρ^m * (1 - ρ)^(S(u) - m)` on `u : Fin m → ℕ+`. -/
noncomputable def wBiased (ρ : ℝ) {m : ℕ} (u : Fin m → ℕ+) : ℝ :=
  ρ ^ m * (1 - ρ) ^ (wordTotalSum u - m)

/-- Biased level-`m` `q`-adic Syracuse distribution on `ZMod (q ^ m)`. -/
noncomputable def syrDistBiased (q : ℕ) [NeZero q] (ρ : ℝ) (m : ℕ) (y : ZMod (q ^ m)) : ℝ :=
  ∑' u : Fin m → ℕ+, if wordResidue q (q ^ m) u = y then wBiased ρ u else 0

/-- Biased level-`m` `q`-adic Fourier transform `syrHatBiased q ρ m ξ`. -/
noncomputable def syrHatBiased (q : ℕ) [NeZero q] (ρ : ℝ) (m : ℕ) (ξ : ZMod (q ^ m)) : ℂ :=
  ∑ y : ZMod (q ^ m),
    (syrDistBiased q ρ m y : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((ξ.val * y.val : ℕ) : ℝ) : ℂ) / ((q : ℝ) ^ m : ℂ))

lemma geomBiased_nonneg {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (a : ℕ) :
    0 ≤ geomBiased ρ a := by
  unfold geomBiased
  exact mul_nonneg hρ0.le (pow_nonneg (by linarith) a)

lemma geomBiased_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (a : ℕ) :
    0 < geomBiased ρ a := by
  unfold geomBiased
  exact mul_pos hρ0 (pow_pos (by linarith) a)

lemma wBiased_nonneg {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m : ℕ} (u : Fin m → ℕ+) :
    0 ≤ wBiased ρ u := by
  unfold wBiased
  exact mul_nonneg (pow_nonneg hρ0.le m) (pow_nonneg (by linarith) _)

lemma wBiased_cons (ρ : ℝ) {m : ℕ} (a : ℕ) (v : Fin m → ℕ+) :
    wBiased ρ (Fin.cons (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v) =
      geomBiased ρ a * wBiased ρ v := by
  unfold wBiased geomBiased
  have hS : wordTotalSum (Fin.cons (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v) = a + 1 + wordTotalSum v := by
    rw [wordTotalSum_cons]; rfl
  have hge : m ≤ wordTotalSum v := wordTotalSum_ge_len v
  have hsub : wordTotalSum (Fin.cons (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v) - (m + 1) =
      a + (wordTotalSum v - m) := by omega
  rw [hsub, pow_succ', pow_add]
  ring

lemma summable_geomBiased_mul_pow {ρ t : ℝ} (_hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht0 : 0 ≤ t) (ht : (1 - ρ) * t < 1) :
    Summable (fun a : ℕ => geomBiased ρ a * t ^ (a + 1)) ∧
    ∑' a : ℕ, geomBiased ρ a * t ^ (a + 1) = ρ * t / (1 - (1 - ρ) * t) := by
  have hrew : (fun a : ℕ => geomBiased ρ a * t ^ (a + 1)) =
      fun a => (ρ * t) * ((1 - ρ) * t) ^ a := by
    ext a; unfold geomBiased; rw [pow_succ', mul_pow]; ring
  rw [hrew]
  have hnn : 0 ≤ (1 - ρ) * t := mul_nonneg (by linarith) ht0
  have hs : Summable (fun a : ℕ => ((1 - ρ) * t) ^ a) :=
    summable_geometric_of_lt_one hnn ht
  refine ⟨hs.mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hnn ht]
  ring

lemma summable_geomBiased {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Summable (geomBiased ρ) := by
  have h := (summable_geomBiased_mul_pow hρ0 hρ1 (t := 1) (by norm_num) (by linarith)).1
  simpa using h

lemma tsum_geomBiased {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∑' a : ℕ, geomBiased ρ a = 1 := by
  have h := (summable_geomBiased_mul_pow hρ0 hρ1 (t := 1) (by norm_num) (by linarith)).2
  have hne : ρ ≠ 0 := hρ0.ne'
  simp only [one_pow, mul_one] at h
  rw [h]
  field_simp [hne]
  ring

private def consNatPNatEquiv (m : ℕ) : (ℕ × (Fin m → ℕ+)) ≃ (Fin (m + 1) → ℕ+) where
  toFun p := Fin.cons (α := fun _ => ℕ+) (⟨p.1 + 1, Nat.succ_pos p.1⟩ : ℕ+) p.2
  invFun u := ((u 0 : ℕ) - 1, Fin.tail u)
  left_inv := by
    rintro ⟨a, v⟩
    refine Prod.ext ?_ ?_
    · change ((Fin.cons (α := fun _ => ℕ+) (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v 0 : ℕ+) : ℕ) - 1 = a
      rw [Fin.cons_zero (α := fun _ => ℕ+) (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v]
      exact Nat.add_sub_cancel a 1
    · funext i
      exact Fin.cons_succ (α := fun _ => ℕ+) (⟨a + 1, Nat.succ_pos a⟩ : ℕ+) v i
  right_inv u := by
    funext i
    refine Fin.cases ?_ ?_ i
    · apply Subtype.ext
      change ((Fin.cons (α := fun _ => ℕ+) (⟨(u 0 : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) (Fin.tail u) 0 : ℕ+) : ℕ) = (u 0 : ℕ)
      rw [Fin.cons_zero (α := fun _ => ℕ+) (⟨(u 0 : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) (Fin.tail u)]
      exact Nat.sub_add_cancel (u 0).pos
    · intro j
      exact Fin.cons_succ (α := fun _ => ℕ+) (⟨(u 0 : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) (Fin.tail u) j

private lemma summable_prod_mul_w {ι ι' : Type*} (f : ι → ℝ) (g : ι' → ℝ)
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : ι × ι' => f p.1 * g p.2) :=
  Summable.mul_of_nonneg hf hg hf0 hg0

lemma summable_wBiased_mul_pow {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht0 : 0 ≤ t) (ht : (1 - ρ) * t < 1) :
    ∀ m : ℕ,
      Summable (fun u : Fin m → ℕ+ => wBiased ρ u * t ^ wordTotalSum u) ∧
      ∑' u : Fin m → ℕ+, wBiased ρ u * t ^ wordTotalSum u = (ρ * t / (1 - (1 - ρ) * t)) ^ m := by
  intro m
  induction m with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]
    simp [wBiased, wordTotalSum]
  | succ m ih =>
    let e := consNatPNatEquiv m
    obtain ⟨h1s, h1v⟩ := summable_geomBiased_mul_pow hρ0 hρ1 ht0 ht
    obtain ⟨ihs, ihv⟩ := ih
    have hfun : (fun p : ℕ × (Fin m → ℕ+) =>
        wBiased ρ (e p) * t ^ wordTotalSum (e p)) =
        fun p => (geomBiased ρ p.1 * t ^ (p.1 + 1)) * (wBiased ρ p.2 * t ^ wordTotalSum p.2) := by
      ext ⟨a, v⟩
      change wBiased ρ (Fin.cons ⟨a + 1, Nat.succ_pos a⟩ v) *
        t ^ wordTotalSum (Fin.cons ⟨a + 1, Nat.succ_pos a⟩ v) = _
      rw [wBiased_cons, wordTotalSum_cons]
      change geomBiased ρ a * wBiased ρ v * t ^ (a + 1 + wordTotalSum v) = _
      rw [pow_add]; ring
    have hprod := summable_prod_mul_w
      (fun a : ℕ => geomBiased ρ a * t ^ (a + 1))
      (fun v : Fin m → ℕ+ => wBiased ρ v * t ^ wordTotalSum v)
      h1s ihs
      (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (pow_nonneg ht0 _))
      (fun v => mul_nonneg (wBiased_nonneg hρ0 hρ1 v) (pow_nonneg ht0 _))
    have hsum : Summable (fun u : Fin (m + 1) → ℕ+ => wBiased ρ u * t ^ wordTotalSum u) := by
      rw [← e.summable_iff]
      change Summable (fun p => wBiased ρ (e p) * t ^ wordTotalSum (e p))
      rw [hfun]; exact hprod
    refine ⟨hsum, ?_⟩
    rw [← e.tsum_eq, hfun, ← h1s.tsum_mul_tsum ihs hprod, h1v, ihv, pow_succ']

lemma summable_wBiased {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    Summable (wBiased ρ (m := m)) := by
  have h := (summable_wBiased_mul_pow hρ0 hρ1 (t := 1) (by norm_num) (by linarith) m).1
  simpa using h

lemma tsum_wBiased {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∑' u : Fin m → ℕ+, wBiased ρ u = 1 := by
  have h := (summable_wBiased_mul_pow hρ0 hρ1 (t := 1) (by norm_num) (by linarith) m).2
  have hne : ρ ≠ 0 := hρ0.ne'
  simp only [one_pow, mul_one] at h
  rw [h]
  have h1 : ρ / (1 - (1 - ρ)) = 1 := by field_simp [hne]; ring
  rw [h1, one_pow]

lemma summable_wBiased_ite {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ)
    (P : (Fin m → ℕ+) → Prop) [DecidablePred P] :
    Summable (fun u : Fin m → ℕ+ => if P u then wBiased ρ u else 0) :=
  Summable.of_nonneg_of_le
    (fun u => by split_ifs; exact wBiased_nonneg hρ0 hρ1 u; exact le_rfl)
    (fun u => by split_ifs; exact le_rfl; exact wBiased_nonneg hρ0 hρ1 u)
    (summable_wBiased hρ0 hρ1 m)

lemma syrDistBiased_nonneg (q : ℕ) [NeZero q] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m : ℕ) (y : ZMod (q ^ m)) : 0 ≤ syrDistBiased q ρ m y :=
  tsum_nonneg fun u => by split_ifs; exact wBiased_nonneg hρ0 hρ1 u; exact le_rfl

lemma sum_syrDistBiased_eq_one (q : ℕ) [NeZero q] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∑ y : ZMod (q ^ m), syrDistBiased q ρ m y = 1 := by
  unfold syrDistBiased
  have hswap : (∑ y : ZMod (q ^ m), ∑' u : Fin m → ℕ+,
        if wordResidue q (q ^ m) u = y then wBiased ρ u else 0) =
      ∑' u : Fin m → ℕ+, ∑ y : ZMod (q ^ m),
        if wordResidue q (q ^ m) u = y then wBiased ρ u else 0 :=
    (Summable.tsum_finsetSum (s := (Finset.univ : Finset (ZMod (q ^ m))))
      (fun y _ => summable_wBiased_ite hρ0 hρ1 m (fun u => wordResidue q (q ^ m) u = y))).symm
  rw [hswap]
  have hpart : ∀ u : Fin m → ℕ+,
      (∑ y : ZMod (q ^ m), if wordResidue q (q ^ m) u = y then wBiased ρ u else 0) =
        wBiased ρ u := by
    intro u
    rw [Finset.sum_eq_single (wordResidue q (q ^ m) u)]
    · rw [ite_eq_left rfl]
    · intro y _ hne; exact ite_eq_right (Ne.symm hne)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp_rw [hpart, tsum_wBiased hρ0 hρ1 m]

lemma wBiased_half_eq_pnatWordWeight {m : ℕ} (u : Fin m → ℕ+) :
    wBiased (1 / 2) u = pnatWordWeight u := by
  unfold wBiased pnatWordWeight
  have hhalf : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
  have hhalf' : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
  rw [hhalf, hhalf', ← pow_add, Nat.add_sub_of_le (wordTotalSum_ge_len u)]

/-- Exact normalization check: `syrDistBiased q (1/2) m` equals `syrDist q m`. -/
theorem syrDistBiased_half_eq_syrDist (q : ℕ) [NeZero q] (m : ℕ) (y : ZMod (q ^ m)) :
    syrDistBiased q (1 / 2) m y = syrDist q m y := by
  unfold syrDistBiased
  rw [syrDist_apply]
  refine tsum_congr fun u => ?_
  rw [wBiased_half_eq_pnatWordWeight]

/-- Exact normalization check: `syrHatBiased q (1/2) m ξ` equals `syrHat q m ξ`. -/
theorem syrHatBiased_half_eq_syrHat (q : ℕ) [NeZero q] (m : ℕ) (ξ : ZMod (q ^ m)) :
    syrHatBiased q (1 / 2) m ξ = syrHat q m ξ := by
  unfold syrHatBiased syrHat
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [syrDistBiased_half_eq_syrDist]

/-- Exact normalization check at `q = 3, ρ = 1/2`: `syrHatBiased 3 (1/2) m ξ = syrHat3 m ξ`. -/
theorem syrHatBiased_three_half_eq_syrHat3 (m : ℕ) (ξ : ZMod (3 ^ m)) :
    syrHatBiased 3 (1 / 2) m ξ = syrHat3 m ξ := by
  rw [syrHatBiased_half_eq_syrHat]
  unfold syrHat syrHat3
  have h3ne : ((3 : ℝ) ^ m : ℂ) ≠ 0 := by exact_mod_cast (show (3 : ℝ) ^ m ≠ 0 by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [h_m_eq_three_pow_mul_syrDist m y, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hinv : (((3 : ℝ) ^ m)⁻¹ : ℂ) * ((3 : ℝ) ^ m : ℂ) = 1 := inv_mul_cancel₀ h3ne
  have hpowc : ((3 : ℂ) ^ m) = ((3 : ℝ) ^ m : ℂ) := by push_cast; rfl
  rw [hpowc]
  calc (syrDist 3 m y : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((ξ.val * y.val : ℕ) : ℝ) : ℂ) / ((3 : ℝ) ^ m : ℂ))
      = ((((3 : ℝ) ^ m)⁻¹ : ℂ) * ((3 : ℝ) ^ m : ℂ)) * ((syrDist 3 m y : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((ξ.val * y.val : ℕ) : ℝ) : ℂ) / ((3 : ℝ) ^ m : ℂ))) := by
          rw [hinv, one_mul]
    _ = _ := by ring

lemma norm_eQ (q m : ℕ) (x : ZMod (q ^ m)) : ‖eQ q m x‖ = 1 :=
  norm_eReal _

lemma eQ_natCast_w {q m : ℕ} [NeZero q] (n : ℕ) :
    eQ q m (n : ZMod (q ^ m)) = eReal ((n : ℝ) / (q : ℝ) ^ m) := by
  unfold eQ
  rw [ZMod.val_natCast]
  set k : ℕ := n / q ^ m
  set r : ℕ := n % q ^ m
  have hnat : n = r + q ^ m * k := (Nat.mod_add_div n (q ^ m)).symm
  have hreal : (n : ℝ) = (r : ℝ) + (q : ℝ) ^ m * (k : ℝ) := by exact_mod_cast hnat
  have hqne : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hdiv : (n : ℝ) / (q : ℝ) ^ m = (r : ℝ) / (q : ℝ) ^ m + ((k : ℤ) : ℝ) := by
    rw [hreal, Int.cast_natCast]; field_simp [hqne]
  rw [hdiv]
  exact (eReal_add_int ((r : ℝ) / (q : ℝ) ^ m) k).symm

lemma eQ_add {q m : ℕ} [NeZero q] (x y : ZMod (q ^ m)) :
    eQ q m (x + y) = eQ q m x * eQ q m y := by
  have hx : ((x.val + y.val : ℕ) : ZMod (q ^ m)) = x + y := by push_cast; simp
  rw [← hx, eQ_natCast_w]
  unfold eQ
  rw [← eReal_add]
  congr 1; push_cast; ring

lemma eQ_mul_eq_w {q m : ℕ} [NeZero q] (ξ y : ZMod (q ^ m)) :
    Complex.exp (2 * Real.pi * Complex.I * (((ξ.val * y.val : ℕ) : ℝ) : ℂ) / ((q : ℝ) ^ m : ℂ)) =
      eQ q m (ξ * y) := by
  have h1 : ((ξ.val * y.val : ℕ) : ZMod (q ^ m)) = ξ * y := by push_cast; simp
  rw [← h1, eQ_natCast_w]
  unfold eReal
  congr 1; push_cast; ring

lemma eQ_q_mul {q m : ℕ} [NeZero q] (x : ZMod (q ^ (m + 1))) :
    eQ q (m + 1) ((q : ZMod (q ^ (m + 1))) * x) = eQ q m (projHom q (Nat.le_succ m) x) := by
  set v : ℕ := x.val
  have h1 : ((q * v : ℕ) : ZMod (q ^ (m + 1))) = (q : ZMod (q ^ (m + 1))) * x := by
    dsimp only [v]; push_cast; simp
  have h2 : (v : ZMod (q ^ m)) = projHom q (Nat.le_succ m) x := by
    dsimp only [v]
    conv_rhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [← h1, eQ_natCast_w, ← h2, eQ_natCast_w]
  congr 1
  rw [pow_succ']
  push_cast
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqmne : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m hqne
  field_simp [hqne, hqmne]

lemma syrHatBiased_eq_tsum {q : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m : ℕ) (ξ : ZMod (q ^ m)) :
    syrHatBiased q ρ m ξ =
      ∑' u : Fin m → ℕ+, (wBiased ρ u : ℂ) * eQ q m (ξ * wordResidue q (q ^ m) u) := by
  unfold syrHatBiased
  have hrew : ∑ y : ZMod (q ^ m),
      (syrDistBiased q ρ m y : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((ξ.val * y.val : ℕ) : ℝ) : ℂ) / ((q : ℝ) ^ m : ℂ)) =
      ∑ y : ZMod (q ^ m), (syrDistBiased q ρ m y : ℂ) * eQ q m (ξ * y) :=
    Finset.sum_congr rfl fun y _ => by rw [eQ_mul_eq_w]
  rw [hrew]
  have hsumm_y : ∀ y : ZMod (q ^ m),
      Summable (fun u : Fin m → ℕ+ =>
        ((if wordResidue q (q ^ m) u = y then wBiased ρ u else 0 : ℝ) : ℂ) * eQ q m (ξ * y)) := by
    intro y
    have h1 := Complex.ofRealCLM.summable
      (summable_wBiased_ite hρ0 hρ1 m (fun u => wordResidue q (q ^ m) u = y))
    exact h1.mul_right (eQ q m (ξ * y))
  have hsum_eq : ∀ y : ZMod (q ^ m),
      (syrDistBiased q ρ m y : ℂ) * eQ q m (ξ * y) =
        ∑' u : Fin m → ℕ+,
          ((if wordResidue q (q ^ m) u = y then wBiased ρ u else 0 : ℝ) : ℂ) * eQ q m (ξ * y) := by
    intro y
    unfold syrDistBiased
    rw [tsum_mul_right, ← Complex.ofReal_tsum]
  simp_rw [hsum_eq]
  have hswap := (Summable.tsum_finsetSum (s := (Finset.univ : Finset (ZMod (q ^ m))))
    (fun y _ => hsumm_y y)).symm
  rw [hswap]
  refine tsum_congr fun u => ?_
  rw [Finset.sum_eq_single (wordResidue q (q ^ m) u)]
  · simp
  · intro y _ hne; simp [hne.symm]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma summable_wBiased_complex {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ)
    (f : (Fin m → ℕ+) → ℂ) (hf : ∀ u, ‖f u‖ ≤ 1) :
    Summable (fun u : Fin m → ℕ+ => (wBiased ρ u : ℂ) * f u) := by
  refine Summable.of_norm_bounded (summable_wBiased hρ0 hρ1 m) fun u => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wBiased_nonneg hρ0 hρ1 u)]
  exact mul_le_of_le_one_right (wBiased_nonneg hρ0 hρ1 u) (hf u)

lemma norm_syrHatBiased_le_one {q : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m : ℕ) (ξ : ZMod (q ^ m)) :
    ‖syrHatBiased q ρ m ξ‖ ≤ 1 := by
  rw [syrHatBiased_eq_tsum hρ0 hρ1]
  have hnorm : ∀ u : Fin m → ℕ+,
      ‖(wBiased ρ u : ℂ) * eQ q m (ξ * wordResidue q (q ^ m) u)‖ = wBiased ρ u := fun u => by
    rw [norm_mul, norm_eQ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (wBiased_nonneg hρ0 hρ1 u)]
  calc ‖∑' u : Fin m → ℕ+, (wBiased ρ u : ℂ) * eQ q m (ξ * wordResidue q (q ^ m) u)‖
      ≤ ∑' u : Fin m → ℕ+, ‖(wBiased ρ u : ℂ) * eQ q m (ξ * wordResidue q (q ^ m) u)‖ :=
        norm_tsum_le_tsum_norm (by simp_rw [hnorm]; exact summable_wBiased hρ0 hρ1 m)
    _ = ∑' u : Fin m → ℕ+, wBiased ρ u := tsum_congr hnorm
    _ = 1 := tsum_wBiased hρ0 hρ1 m

/-- Shifted frequency at lower level `k ≤ m`: `projHom q h ξ * invTwo (q^k)^e`. -/
def shiftFreqQ (q : ℕ) {m : ℕ} (k : ℕ) (h : k ≤ m) (ξ : ZMod (q ^ m)) (e : ℕ) : ZMod (q ^ k) :=
  projHom q h ξ * invTwo (q ^ k) ^ e

lemma two_mul_invTwo_qpow {q : ℕ} (hq : Odd q) (k : ℕ) :
    (2 : ZMod (q ^ k)) * invTwo (q ^ k) = 1 :=
  two_mul_invTwo hq.pow

lemma pow_two_mul_pow_invTwo_qpow {q : ℕ} (hq : Odd q) (k e : ℕ) :
    (2 : ZMod (q ^ k)) ^ e * invTwo (q ^ k) ^ e = 1 := by
  rw [← mul_pow, two_mul_invTwo_qpow hq k, one_pow]

lemma projHom_invTwo {q : ℕ} (hq : Odd q) {k m : ℕ} (h : k ≤ m) :
    projHom q h (invTwo (q ^ m)) = invTwo (q ^ k) := by
  have h1 : (2 : ZMod (q ^ k)) * projHom q h (invTwo (q ^ m)) = 1 := by
    have := congrArg (projHom q h) (two_mul_invTwo_qpow hq m)
    simpa [map_mul, map_ofNat, map_one] using this
  have h2 := congrArg (fun z => invTwo (q ^ k) * z) h1
  have hc : invTwo (q ^ k) * (2 : ZMod (q ^ k)) = 1 := by
    rw [mul_comm, two_mul_invTwo_qpow hq k]
  calc projHom q h (invTwo (q ^ m))
      = 1 * projHom q h (invTwo (q ^ m)) := (one_mul _).symm
    _ = (invTwo (q ^ k) * 2) * projHom q h (invTwo (q ^ m)) := by rw [hc]
    _ = invTwo (q ^ k) * (2 * projHom q h (invTwo (q ^ m))) := by ring
    _ = invTwo (q ^ k) * 1 := h2
    _ = invTwo (q ^ k) := mul_one _

lemma projHom_comp_w {q : ℕ} [NeZero q] {k₁ k₂ m : ℕ} (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ m)
    (x : ZMod (q ^ m)) :
    projHom q h₁ (projHom q h₂ x) = projHom q (h₁.trans h₂) x := by
  rw [← ZMod.natCast_zmod_val x]
  simp only [map_natCast]

lemma projHom_rfl {q m : ℕ} (x : ZMod (q ^ m)) : projHom q le_rfl x = x := by
  unfold projHom
  rw [ZMod.castHom_self]; rfl

lemma shiftFreqQ_zero {q m : ℕ} (ξ : ZMod (q ^ m)) :
    shiftFreqQ q m le_rfl ξ 0 = ξ := by
  unfold shiftFreqQ
  rw [pow_zero, mul_one, projHom_rfl]

lemma shiftFreqQ_comp {q : ℕ} [NeZero q] (hq : Odd q) {k₁ k₂ m : ℕ} (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ m)
    (ξ : ZMod (q ^ m)) (e₂ e₁ : ℕ) :
    shiftFreqQ q k₁ h₁ (shiftFreqQ q k₂ h₂ ξ e₂) e₁ =
      shiftFreqQ q k₁ (h₁.trans h₂) ξ (e₂ + e₁) := by
  unfold shiftFreqQ
  rw [map_mul, map_pow, projHom_comp_w, projHom_invTwo hq, pow_add, mul_assoc]

lemma shiftFreqQ_not_dvd_q {q : ℕ} [NeZero q] (hq : Odd q) {k m : ℕ} (hk : 1 ≤ k) (h : k ≤ m)
    {ξ : ZMod (q ^ m)} (hξ : ¬ q ∣ ξ.val) (e : ℕ) :
    ¬ q ∣ (shiftFreqQ q k h ξ e).val := by
  intro hdvd
  have hdvdqk : q ∣ q ^ k := dvd_pow_self q (by omega)
  let f : ZMod (q ^ k) →+* ZMod q := ZMod.castHom hdvdqk (ZMod q)
  have hf0 : f (shiftFreqQ q k h ξ e) = 0 := by
    rw [← ZMod.natCast_zmod_val (shiftFreqQ q k h ξ e), map_natCast, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hmul : (2 : ZMod (q ^ k)) ^ e * shiftFreqQ q k h ξ e = projHom q h ξ := by
    unfold shiftFreqQ
    calc (2 : ZMod (q ^ k)) ^ e * (projHom q h ξ * invTwo (q ^ k) ^ e)
        = ((2 : ZMod (q ^ k)) ^ e * invTwo (q ^ k) ^ e) * projHom q h ξ := by ring
      _ = 1 * projHom q h ξ := by rw [pow_two_mul_pow_invTwo_qpow hq]
      _ = projHom q h ξ := one_mul _
  have hproj0 : f (projHom q h ξ) = 0 := by
    rw [← hmul, map_mul, hf0, mul_zero]
  have hxi0 : (ξ.val : ZMod q) = 0 := by
    have : f (projHom q h ξ) = (ξ.val : ZMod q) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
      simp only [map_natCast]
    rwa [this] at hproj0
  exact hξ ((ZMod.natCast_eq_zero_iff ξ.val q).mp hxi0)

/-- Exact 1-step self-similar functional equation for `syrHatBiased`. -/
theorem syrHatBiased_succ {q : ℕ} [NeZero q] (hq : Odd q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m : ℕ) (ξ : ZMod (q ^ (m + 1))) :
    syrHatBiased q ρ (m + 1) ξ =
      ∑' a : ℕ, (geomBiased ρ a : ℂ) *
        eQ q (m + 1) (shiftFreqQ q (m + 1) le_rfl ξ (a + 1)) *
        syrHatBiased q ρ m (shiftFreqQ q m (Nat.le_succ m) ξ (a + 1)) := by
  rw [syrHatBiased_eq_tsum hρ0 hρ1]
  let e := consNatPNatEquiv m
  rw [← e.tsum_eq]
  have hterm : ∀ p : ℕ × (Fin m → ℕ+),
      (wBiased ρ (e p) : ℂ) * eQ q (m + 1) (ξ * wordResidue q (q ^ (m + 1)) (e p)) =
        ((geomBiased ρ p.1 : ℂ) * eQ q (m + 1) (shiftFreqQ q (m + 1) le_rfl ξ (p.1 + 1))) *
        ((wBiased ρ p.2 : ℂ) *
          eQ q m (shiftFreqQ q m (Nat.le_succ m) ξ (p.1 + 1) * wordResidue q (q ^ m) p.2)) := by
    rintro ⟨a, v⟩
    change (wBiased ρ (Fin.cons ⟨a + 1, Nat.succ_pos a⟩ v) : ℂ) *
      eQ q (m + 1) (ξ * wordResidue q (q ^ (m + 1)) (Fin.cons ⟨a + 1, Nat.succ_pos a⟩ v)) = _
    rw [wBiased_cons, Complex.ofReal_mul]
    have hY : wordResidue q (q ^ (m + 1)) (Fin.cons ⟨a + 1, Nat.succ_pos a⟩ v) =
        invTwo (q ^ (m + 1)) ^ (a + 1) +
        (q : ZMod (q ^ (m + 1))) * (invTwo (q ^ (m + 1)) ^ (a + 1) *
          ((wordResidue q (q ^ m) v).val : ZMod (q ^ (m + 1)))) := by
      have hc := pow_two_mul_pow_invTwo_qpow hq (m + 1) (wordTotalSum v)
      have hqeq : (q : ZMod (q ^ (m + 1))) *
          ((wordNum q v : ZMod (q ^ (m + 1))) * invTwo (q ^ (m + 1)) ^ wordTotalSum v) =
          (q : ZMod (q ^ (m + 1))) * ((wordResidue q (q ^ m) v).val : ZMod (q ^ (m + 1))) := by
        have hproj : projHom q (Nat.le_succ m)
            ((wordNum q v : ZMod (q ^ (m + 1))) * invTwo (q ^ (m + 1)) ^ wordTotalSum v) =
            wordResidue q (q ^ m) v := by
          rw [map_mul, map_pow, map_natCast, projHom_invTwo hq]; rfl
        have hdiff : projHom q (Nat.le_succ m)
            ((wordNum q v : ZMod (q ^ (m + 1))) * invTwo (q ^ (m + 1)) ^ wordTotalSum v -
              ((wordResidue q (q ^ m) v).val : ZMod (q ^ (m + 1)))) = 0 := by
          rw [map_sub, hproj, map_natCast, ZMod.natCast_zmod_val, sub_self]
        set d := (wordNum q v : ZMod (q ^ (m + 1))) * invTwo (q ^ (m + 1)) ^ wordTotalSum v -
            ((wordResidue q (q ^ m) v).val : ZMod (q ^ (m + 1)))
        have hd0 : (d.val : ZMod (q ^ m)) = 0 := by
          rwa [← ZMod.natCast_zmod_val d, map_natCast] at hdiff
        have hdvd : q ^ m ∣ d.val := (ZMod.natCast_eq_zero_iff d.val (q ^ m)).mp hd0
        have hqd : (q : ZMod (q ^ (m + 1))) * d = 0 := by
          rw [← ZMod.natCast_zmod_val d]
          obtain ⟨t, ht⟩ := hdvd
          rw [ht]; push_cast
          have : (q : ZMod (q ^ (m + 1))) * ((q : ZMod (q ^ (m + 1))) ^ m * (t : ZMod (q ^ (m + 1)))) =
              ((q ^ (m + 1) : ℕ) : ZMod (q ^ (m + 1))) * (t : ZMod (q ^ (m + 1))) := by
            rw [pow_succ']; push_cast; ring
          rw [this, ZMod.natCast_self, zero_mul]
        exact sub_eq_zero.mp (by rw [← mul_sub]; exact hqd)
      unfold wordResidue
      rw [wordNum_cons, wordTotalSum_cons]
      have htail : Fin.tail (Fin.cons (α := fun _ => ℕ+) ⟨a + 1, Nat.succ_pos a⟩ v) = v :=
        funext fun i => Fin.cons_succ (α := fun _ => ℕ+) ⟨a + 1, Nat.succ_pos a⟩ v i
      rw [htail]
      change (((2 ^ wordTotalSum v + q * wordNum q v : ℕ) : ZMod (q ^ (m + 1)))) *
        invTwo (q ^ (m + 1)) ^ (a + 1 + wordTotalSum v) = _
      push_cast
      rw [pow_add (invTwo (q ^ (m + 1))) (a + 1) (wordTotalSum v)]
      calc ((2 : ZMod (q ^ (m + 1))) ^ wordTotalSum v +
              (q : ZMod (q ^ (m + 1))) * (wordNum q v : ZMod (q ^ (m + 1)))) *
            (invTwo (q ^ (m + 1)) ^ (a + 1) * invTwo (q ^ (m + 1)) ^ wordTotalSum v)
          = ((2 : ZMod (q ^ (m + 1))) ^ wordTotalSum v * invTwo (q ^ (m + 1)) ^ wordTotalSum v) *
              invTwo (q ^ (m + 1)) ^ (a + 1) +
            invTwo (q ^ (m + 1)) ^ (a + 1) *
              ((q : ZMod (q ^ (m + 1))) * ((wordNum q v : ZMod (q ^ (m + 1))) *
                invTwo (q ^ (m + 1)) ^ wordTotalSum v)) := by ring
        _ = invTwo (q ^ (m + 1)) ^ (a + 1) +
            invTwo (q ^ (m + 1)) ^ (a + 1) *
              ((q : ZMod (q ^ (m + 1))) * ((wordResidue q (q ^ m) v).val : ZMod (q ^ (m + 1)))) := by
            rw [hc, one_mul, hqeq]
        _ = _ := by unfold wordResidue; ring
    have he : eQ q (m + 1) (ξ * wordResidue q (q ^ (m + 1)) (Fin.cons ⟨a + 1, Nat.succ_pos a⟩ v)) =
        eQ q (m + 1) (shiftFreqQ q (m + 1) le_rfl ξ (a + 1)) *
        eQ q m (shiftFreqQ q m (Nat.le_succ m) ξ (a + 1) * wordResidue q (q ^ m) v) := by
      rw [hY, mul_add, eQ_add]
      congr 1
      · unfold shiftFreqQ; rw [projHom_rfl]
      · have harg : ξ * ((q : ZMod (q ^ (m + 1))) * (invTwo (q ^ (m + 1)) ^ (a + 1) *
            ((wordResidue q (q ^ m) v).val : ZMod (q ^ (m + 1))))) =
          (q : ZMod (q ^ (m + 1))) * (shiftFreqQ q (m + 1) le_rfl ξ (a + 1) *
            ((wordResidue q (q ^ m) v).val : ZMod (q ^ (m + 1)))) := by
          unfold shiftFreqQ; rw [projHom_rfl]; ring
        rw [harg, eQ_q_mul]
        congr 1
        rw [map_mul, map_natCast, ZMod.natCast_zmod_val]
        congr 1
        unfold shiftFreqQ
        rw [map_mul, map_pow, projHom_comp_w, projHom_invTwo hq]
    rw [he]; ring
  have hsum_prod : Summable (fun p : ℕ × (Fin m → ℕ+) =>
      (wBiased ρ (e p) : ℂ) * eQ q (m + 1) (ξ * wordResidue q (q ^ (m + 1)) (e p))) :=
    (e.summable_iff (f := fun w => (wBiased ρ w : ℂ) * eQ q (m + 1) (ξ * wordResidue q (q ^ (m + 1)) w))).mpr
      (summable_wBiased_complex hρ0 hρ1 (m + 1) _ (fun w => by rw [norm_eQ]))
  rw [hsum_prod.tsum_prod]
  refine tsum_congr fun a => ?_
  simp_rw [hterm]
  rw [tsum_mul_left, syrHatBiased_eq_tsum hρ0 hρ1]

/-- Biased Fourier amplitude `FBiased q ρ m ξ = ‖syrHatBiased q ρ m ξ‖`. -/
noncomputable def FBiased (q : ℕ) [NeZero q] (ρ : ℝ) (m : ℕ) (ξ : ZMod (q ^ m)) : ℝ :=
  ‖syrHatBiased q ρ m ξ‖

lemma FBiased_nonneg (q : ℕ) [NeZero q] (ρ : ℝ) (m : ℕ) (ξ : ZMod (q ^ m)) :
    0 ≤ FBiased q ρ m ξ := norm_nonneg _

lemma FBiased_le_one {q : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m : ℕ) (ξ : ZMod (q ^ m)) : FBiased q ρ m ξ ≤ 1 :=
  norm_syrHatBiased_le_one hρ0 hρ1 m ξ

lemma FBiased_one_step_le {q : ℕ} [NeZero q] (hq : Odd q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m : ℕ) (ξ : ZMod (q ^ (m + 1))) :
    FBiased q ρ (m + 1) ξ ≤
      ∑' a : ℕ, geomBiased ρ a * FBiased q ρ m (shiftFreqQ q m (Nat.le_succ m) ξ (a + 1)) := by
  unfold FBiased
  rw [syrHatBiased_succ hq hρ0 hρ1]
  have hnorm : ∀ a : ℕ,
      ‖(geomBiased ρ a : ℂ) * eQ q (m + 1) (shiftFreqQ q (m + 1) le_rfl ξ (a + 1)) *
        syrHatBiased q ρ m (shiftFreqQ q m (Nat.le_succ m) ξ (a + 1))‖ =
      geomBiased ρ a * FBiased q ρ m (shiftFreqQ q m (Nat.le_succ m) ξ (a + 1)) := fun a => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (geomBiased_nonneg hρ0 hρ1 a), norm_eQ, mul_one]; rfl
  have hsumm : Summable (fun a : ℕ =>
      geomBiased ρ a * FBiased q ρ m (shiftFreqQ q m (Nat.le_succ m) ξ (a + 1))) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (FBiased_nonneg q ρ _ _))
      (fun a => mul_le_of_le_one_right (geomBiased_nonneg hρ0 hρ1 a) (FBiased_le_one hρ0 hρ1 _ _))
      (summable_geomBiased hρ0 hρ1)
  calc ‖∑' a : ℕ, (geomBiased ρ a : ℂ) *
          eQ q (m + 1) (shiftFreqQ q (m + 1) le_rfl ξ (a + 1)) *
          syrHatBiased q ρ m (shiftFreqQ q m (Nat.le_succ m) ξ (a + 1))‖
      ≤ ∑' a : ℕ, ‖(geomBiased ρ a : ℂ) *
          eQ q (m + 1) (shiftFreqQ q (m + 1) le_rfl ξ (a + 1)) *
          syrHatBiased q ρ m (shiftFreqQ q m (Nat.le_succ m) ξ (a + 1))‖ :=
        norm_tsum_le_tsum_norm (by simp_rw [hnorm]; exact hsumm)
    _ = _ := tsum_congr hnorm

private lemma one_not_dvd_q_zmod {q m : ℕ} (hq3 : 3 ≤ q) (hm : 1 ≤ m) :
    ¬ q ∣ (1 : ZMod (q ^ m)).val := by
  have h1lt : 1 < q ^ m := one_lt_pow₀ (by omega) (by omega)
  have hval : (1 : ZMod (q ^ m)).val = 1 := by
    have := ZMod.val_natCast (n := q ^ m) 1
    simpa [Nat.mod_eq_of_lt h1lt] using this
  rw [hval]
  intro h
  have := Nat.le_of_dvd (by decide) h
  omega

private lemma primFilterQ_nonempty {q m : ℕ} [NeZero q] (hq3 : 3 ≤ q) (hm : 1 ≤ m) :
    (Finset.univ.filter (fun ξ : ZMod (q ^ m) => ¬ q ∣ ξ.val)).Nonempty :=
  ⟨(1 : ZMod (q ^ m)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_not_dvd_q_zmod hq3 hm⟩⟩

/-- Primitive supremum `MBiased q ρ m = sup_{q ∤ ξ} ‖syrHatBiased q ρ m ξ‖` (and `1` for `m = 0`). -/
noncomputable def MBiased (q : ℕ) [NeZero q] (hq3 : 3 ≤ q) (ρ : ℝ) (m : ℕ) : ℝ :=
  if hm : 1 ≤ m then
    (Finset.univ.filter (fun ξ : ZMod (q ^ m) => ¬ q ∣ ξ.val)).sup'
      (primFilterQ_nonempty hq3 hm) (fun ξ => FBiased q ρ m ξ)
  else 1

lemma FBiased_le_MBiased {q : ℕ} [NeZero q] (hq3 : 3 ≤ q) (ρ : ℝ) {m : ℕ} (hm : 1 ≤ m)
    {ξ : ZMod (q ^ m)} (hξ : ¬ q ∣ ξ.val) :
    FBiased q ρ m ξ ≤ MBiased q hq3 ρ m := by
  unfold MBiased
  rw [dite_eq_left hm]
  exact Finset.le_sup' (f := fun ξ => FBiased q ρ m ξ)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ⟩)

lemma MBiased_nonneg {q : ℕ} [NeZero q] (hq3 : 3 ≤ q) (ρ : ℝ) (m : ℕ) :
    0 ≤ MBiased q hq3 ρ m := by
  by_cases hm : 1 ≤ m
  · exact (FBiased_nonneg q ρ m 1).trans (FBiased_le_MBiased hq3 ρ hm (one_not_dvd_q_zmod hq3 hm))
  · unfold MBiased; rw [dite_eq_right hm]; norm_num

lemma MBiased_le_one {q : ℕ} [NeZero q] (hq3 : 3 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m : ℕ) : MBiased q hq3 ρ m ≤ 1 := by
  unfold MBiased
  split_ifs with hm
  · exact Finset.sup'_le _ _ fun ξ _ => FBiased_le_one hρ0 hρ1 m ξ
  · exact le_rfl

lemma MBiased_le_of_forall {q : ℕ} [NeZero q] (hq3 : 3 ≤ q) (ρ : ℝ) {m : ℕ} (hm : 1 ≤ m) {B : ℝ}
    (hB : ∀ ξ : ZMod (q ^ m), ¬ q ∣ ξ.val → FBiased q ρ m ξ ≤ B) :
    MBiased q hq3 ρ m ≤ B := by
  unfold MBiased
  rw [dite_eq_left hm]
  exact Finset.sup'_le _ _ fun ξ hξ => hB ξ (Finset.mem_filter.mp hξ).2

lemma MBiased_succ_le {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    MBiased q hq3 ρ (m + 1) ≤ MBiased q hq3 ρ m := by
  by_cases hm : 1 ≤ m
  · refine MBiased_le_of_forall hq3 ρ (by omega) fun ξ hξ => ?_
    have hstep := FBiased_one_step_le hq hρ0 hρ1 m ξ
    have hbound : ∑' a : ℕ, geomBiased ρ a * FBiased q ρ m (shiftFreqQ q m (Nat.le_succ m) ξ (a + 1)) ≤
        ∑' a : ℕ, geomBiased ρ a * MBiased q hq3 ρ m := by
      refine Summable.tsum_le_tsum (fun a => ?_)
        (Summable.of_nonneg_of_le
          (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (FBiased_nonneg q ρ _ _))
          (fun a => mul_le_of_le_one_right (geomBiased_nonneg hρ0 hρ1 a) (FBiased_le_one hρ0 hρ1 _ _))
          (summable_geomBiased hρ0 hρ1))
        ((summable_geomBiased hρ0 hρ1).mul_right _)
      exact mul_le_mul_of_nonneg_left
        (FBiased_le_MBiased hq3 ρ hm (shiftFreqQ_not_dvd_q hq hm (Nat.le_succ m) hξ (a + 1)))
        (geomBiased_nonneg hρ0 hρ1 a)
    have hM : ∑' a : ℕ, geomBiased ρ a * MBiased q hq3 ρ m = MBiased q hq3 ρ m := by
      rw [tsum_mul_right, tsum_geomBiased hρ0 hρ1, one_mul]
    linarith
  · have hm0 : m = 0 := by omega
    subst hm0
    have hM0 : MBiased q hq3 ρ 0 = 1 := by unfold MBiased; simp
    rw [hM0]; exact MBiased_le_one hq3 hρ0 hρ1 1

lemma MBiased_antitone {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {k m : ℕ} (h : k ≤ m) :
    MBiased q hq3 ρ m ≤ MBiased q hq3 ρ k := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (MBiased_succ_le hq hq3 hρ0 hρ1 m).trans ih

/-- Universal 2-step cancellation constant `δQ q = (1 - cos(π / (4 q))) / 4 > 0`. -/
noncomputable def δQ (q : ℕ) : ℝ :=
  (1 - Real.cos (Real.pi / (4 * (q : ℝ)))) / 4

/-- Biased 2-step contraction constant `ηQ q ρ = 8 * ρ^2 * (1 - ρ) * δQ q > 0`. -/
noncomputable def ηQ (q : ℕ) (ρ : ℝ) : ℝ :=
  8 * ρ ^ 2 * (1 - ρ) * δQ q

lemma cos_pi_div_four_q_pos {q : ℕ} (hq3 : 3 ≤ q) :
    0 < Real.cos (Real.pi / (4 * (q : ℝ))) := by
  have hq : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hpos : (0 : ℝ) < 4 * (q : ℝ) := by linarith
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [div_pos Real.pi_pos hpos, Real.pi_pos]
  · rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]

lemma cos_pi_div_four_q_lt_one {q : ℕ} (hq3 : 3 ≤ q) :
    Real.cos (Real.pi / (4 * (q : ℝ))) < 1 := by
  have hq : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hpos : (0 : ℝ) < 4 * (q : ℝ) := by linarith
  have hle : Real.pi / (4 * (q : ℝ)) ≤ Real.pi := by
    rw [div_le_iff₀ hpos]; nlinarith [Real.pi_pos]
  have h1 : Real.cos (Real.pi / (4 * (q : ℝ))) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨(div_pos Real.pi_pos hpos).le, hle⟩ (div_pos Real.pi_pos hpos)
  simpa using h1

lemma δQ_pos {q : ℕ} (hq3 : 3 ≤ q) : 0 < δQ q := by
  unfold δQ; linarith [cos_pi_div_four_q_lt_one hq3]

lemma four_mul_δQ_lt_one {q : ℕ} (hq3 : 3 ≤ q) : 4 * δQ q < 1 := by
  unfold δQ; linarith [cos_pi_div_four_q_pos hq3]

lemma one_sub_four_δQ_eq (q : ℕ) : 1 - 4 * δQ q = Real.cos (Real.pi / (4 * (q : ℝ))) := by
  unfold δQ; ring

lemma δQ_lt_quarter {q : ℕ} (hq3 : 3 ≤ q) : δQ q < 1 / 4 := by
  linarith [four_mul_δQ_lt_one hq3]

lemma ηQ_pos {q : ℕ} (hq3 : 3 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < ηQ q ρ := by
  unfold ηQ
  have h1 : 0 < 1 - ρ := by linarith
  have h2 := δQ_pos hq3
  positivity

lemma ηQ_lt_half {q : ℕ} (hq3 : 3 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ηQ q ρ < 1 / 2 := by
  unfold ηQ
  have h1 : ρ * (1 - ρ) ≤ 1 / 4 := by nlinarith [sq_nonneg (ρ - 1 / 2)]
  have h2 : ρ ^ 2 * (1 - ρ) ≤ 1 / 4 := by nlinarith
  have h3 := δQ_pos hq3
  have h4 := δQ_lt_quarter hq3
  nlinarith

/-- Auxiliary frequency `yFreqQ q m ξ = 2^{-2} ξ` in `ZMod (q^m)`. -/
def yFreqQ (q m : ℕ) (ξ : ZMod (q ^ m)) : ZMod (q ^ m) :=
  shiftFreqQ q m le_rfl ξ 2

/-- Separation predicate `‖yFreqQ q m ξ / q^m‖_{ℝ/ℤ} ≥ 1 / (4 q)`. -/
def isFarQ (q m : ℕ) (ξ : ZMod (q ^ m)) : Prop :=
  q ^ m ≤ 4 * q * (yFreqQ q m ξ).val ∧ 4 * q * (yFreqQ q m ξ).val ≤ (4 * q - 1) * q ^ m

/-- 2-step Feynman–Kac multiplicative weight at threshold `ε_q = 1 / (4 q)`. -/
noncomputable def twoStepWeightQ (q m : ℕ) (ξ : ZMod (q ^ m)) (a b : ℕ) : ℝ :=
  if isFarQ q m ξ ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) then 1 - 4 * δQ q else 1

lemma twoStepWeightQ_nonneg {q : ℕ} (hq3 : 3 ≤ q) (m : ℕ) (ξ : ZMod (q ^ m)) (a b : ℕ) :
    0 ≤ twoStepWeightQ q m ξ a b := by
  unfold twoStepWeightQ
  split_ifs
  · linarith [four_mul_δQ_lt_one hq3]
  · norm_num

lemma twoStepWeightQ_le_one {q : ℕ} (hq3 : 3 ≤ q) (m : ℕ) (ξ : ZMod (q ^ m)) (a b : ℕ) :
    twoStepWeightQ q m ξ a b ≤ 1 := by
  unfold twoStepWeightQ
  split_ifs
  · linarith [δQ_pos hq3]
  · exact le_rfl

/-- **Part 1, Lemma 1 (`lemma_biased_feynman_kac_two_step`):**
Universal `q`-independent `(1, 2)`-vs-`(2, 1)` cancellation for EVERY odd `q ≥ 3` and
EVERY `ρ ∈ (0, 1)` at threshold `ε_q = 1 / (4 * q)`. -/
theorem lemma_biased_feynman_kac_two_step {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) (ξ : ZMod (q ^ (m + 2))) :
    FBiased q ρ (m + 2) ξ ≤
      ∑' p : ℕ × ℕ, geomBiased ρ p.1 * geomBiased ρ p.2 *
        twoStepWeightQ q (m + 2) ξ p.1 p.2 *
        FBiased q ρ m (shiftFreqQ q m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2)) := by
  have hsumm_g := summable_geomBiased hρ0 hρ1
  have hsumm_prod : ∀ g : ℕ × ℕ → ℝ, (∀ p, 0 ≤ g p) → (∀ p, g p ≤ 1) →
      Summable (fun p : ℕ × ℕ => geomBiased ρ p.1 * geomBiased ρ p.2 * g p) := fun g hg0 hg1 =>
    Summable.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (geomBiased_nonneg hρ0 hρ1 p.1) (geomBiased_nonneg hρ0 hρ1 p.2)) (hg0 p))
      (fun p => mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg hρ0 hρ1 p.1) (geomBiased_nonneg hρ0 hρ1 p.2)) (hg1 p))
      (Summable.mul_of_nonneg hsumm_g hsumm_g (geomBiased_nonneg hρ0 hρ1) (geomBiased_nonneg hρ0 hρ1))
  have hsumm_rhs : Summable (fun p : ℕ × ℕ => geomBiased ρ p.1 * geomBiased ρ p.2 *
      twoStepWeightQ q (m + 2) ξ p.1 p.2 *
      FBiased q ρ m (shiftFreqQ q m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2))) := by
    have := hsumm_prod (fun p => twoStepWeightQ q (m + 2) ξ p.1 p.2 *
      FBiased q ρ m (shiftFreqQ q m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2)))
      (fun p => mul_nonneg (twoStepWeightQ_nonneg hq3 _ _ _ _) (FBiased_nonneg q ρ _ _))
      (fun p => (mul_le_of_le_one_left (FBiased_nonneg q ρ _ _) (twoStepWeightQ_le_one hq3 _ _ _ _)).trans
        (FBiased_le_one hρ0 hρ1 _ _))
    simpa [mul_assoc] using this
  have h2step : syrHatBiased q ρ (m + 2) ξ =
      ∑' p : ℕ × ℕ,
        (geomBiased ρ p.1 : ℂ) * (geomBiased ρ p.2 : ℂ) *
        (eQ q (m + 2) (shiftFreqQ q (m + 2) le_rfl ξ (p.1 + 1)) *
         eQ q (m + 1) (shiftFreqQ q (m + 1) (Nat.le_succ _) ξ (p.1 + p.2 + 2))) *
        syrHatBiased q ρ m (shiftFreqQ q m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2)) := by
    rw [syrHatBiased_succ hq hρ0 hρ1 (m + 1) ξ]
    have hinner : ∀ a : ℕ,
        (geomBiased ρ a : ℂ) * eQ q (m + 2) (shiftFreqQ q (m + 2) le_rfl ξ (a + 1)) *
          syrHatBiased q ρ (m + 1) (shiftFreqQ q (m + 1) (Nat.le_succ _) ξ (a + 1)) =
        ∑' b : ℕ, (geomBiased ρ a : ℂ) * (geomBiased ρ b : ℂ) *
          (eQ q (m + 2) (shiftFreqQ q (m + 2) le_rfl ξ (a + 1)) *
           eQ q (m + 1) (shiftFreqQ q (m + 1) (Nat.le_succ _) ξ (a + b + 2))) *
          syrHatBiased q ρ m (shiftFreqQ q m (by omega : m ≤ m + 2) ξ (a + b + 2)) := by
      intro a
      rw [syrHatBiased_succ hq hρ0 hρ1 m (shiftFreqQ q (m + 1) (Nat.le_succ _) ξ (a + 1)), ← tsum_mul_left]
      refine tsum_congr fun b => ?_
      rw [shiftFreqQ_comp hq, shiftFreqQ_comp hq]
      have hab : a + 1 + (b + 1) = a + b + 2 := by omega
      rw [hab]; ring
    simp_rw [hinner]
    symm
    refine Summable.tsum_prod ?_
    refine Summable.of_norm_bounded
      (Summable.mul_of_nonneg hsumm_g hsumm_g (geomBiased_nonneg hρ0 hρ1) (geomBiased_nonneg hρ0 hρ1))
      fun p => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (geomBiased_nonneg hρ0 hρ1 p.1),
      abs_of_nonneg (geomBiased_nonneg hρ0 hρ1 p.2), norm_eQ, norm_eQ, mul_one, mul_one]
    exact mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg hρ0 hρ1 p.1) (geomBiased_nonneg hρ0 hρ1 p.2))
      (norm_syrHatBiased_le_one hρ0 hρ1 _ _)
  let term : ℕ × ℕ → ℂ := fun p =>
    (geomBiased ρ p.1 : ℂ) * (geomBiased ρ p.2 : ℂ) *
    (eQ q (m + 2) (shiftFreqQ q (m + 2) le_rfl ξ (p.1 + 1)) *
     eQ q (m + 1) (shiftFreqQ q (m + 1) (Nat.le_succ _) ξ (p.1 + p.2 + 2))) *
    syrHatBiased q ρ m (shiftFreqQ q m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2))
  have hterm_norm : ∀ p : ℕ × ℕ, ‖term p‖ =
      geomBiased ρ p.1 * geomBiased ρ p.2 *
      FBiased q ρ m (shiftFreqQ q m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2)) := fun p => by
    dsimp only [term, FBiased]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (geomBiased_nonneg hρ0 hρ1 p.1),
      abs_of_nonneg (geomBiased_nonneg hρ0 hρ1 p.2), norm_eQ, norm_eQ, mul_one, mul_one]
  have hsumm_term_norm : Summable (fun p : ℕ × ℕ => ‖term p‖) := by
    simp_rw [hterm_norm]
    exact hsumm_prod _ (fun _ => FBiased_nonneg q ρ _ _) (fun _ => FBiased_le_one hρ0 hρ1 _ _)
  by_cases hfar : isFarQ q (m + 2) ξ
  · let pair : Finset (ℕ × ℕ) := {(0, 1), (1, 0)}
    have hsplit : ∑' p : ℕ × ℕ, term p =
        (term (0, 1) + term (1, 0)) + ∑' p : ℕ × ℕ, if p ∈ pair then 0 else term p := by
      have hs1 : Summable (fun p : ℕ × ℕ => if p ∈ pair then term p else 0) :=
        summable_of_ne_finset_zero (s := pair) (fun p hp => ite_eq_right hp)
      have hs2 : Summable (fun p : ℕ × ℕ => if p ∈ pair then 0 else term p) :=
        Summable.of_norm_bounded hsumm_term_norm fun p => by
          by_cases hp : p ∈ pair
          · rw [ite_eq_left hp, norm_zero]; exact norm_nonneg _
          · rw [ite_eq_right hp]
      have hadd : (fun p : ℕ × ℕ => term p) =
          fun p => (if p ∈ pair then term p else 0) + (if p ∈ pair then 0 else term p) := by
        ext p; split_ifs <;> simp
      rw [hadd, hs1.tsum_add hs2]
      congr 1
      rw [tsum_eq_sum (s := pair) (fun p hp => ite_eq_right hp)]
      have hne : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
      simp [pair, hne]
    have hphase : eQ q (m + 2) (shiftFreqQ q (m + 2) le_rfl ξ 1) =
        eQ q (m + 2) (shiftFreqQ q (m + 2) le_rfl ξ 2) * eQ q (m + 2) (yFreqQ q (m + 2) ξ) := by
      rw [← eQ_add]
      congr 1
      unfold yFreqQ shiftFreqQ
      rw [projHom_rfl]
      have h2 := two_mul_invTwo_qpow hq (m + 2)
      calc ξ * invTwo (q ^ (m + 2)) ^ 1
          = ξ * ((2 * invTwo (q ^ (m + 2))) * invTwo (q ^ (m + 2))) := by
              rw [h2, one_mul, pow_one]
        _ = ξ * invTwo (q ^ (m + 2)) ^ 2 + ξ * invTwo (q ^ (m + 2)) ^ 2 := by ring
    have hpair_eq : term (0, 1) + term (1, 0) =
        ((ρ ^ 2 * (1 - ρ) : ℝ) : ℂ) * ((1 : ℂ) + eQ q (m + 2) (yFreqQ q (m + 2) ξ)) *
        (eQ q (m + 2) (shiftFreqQ q (m + 2) le_rfl ξ 2) *
         eQ q (m + 1) (shiftFreqQ q (m + 1) (Nat.le_succ _) ξ 3)) *
        syrHatBiased q ρ m (shiftFreqQ q m (by omega : m ≤ m + 2) ξ 3) := by
      dsimp only [term]
      have hg01 : geomBiased ρ 0 * geomBiased ρ 1 = ρ ^ 2 * (1 - ρ) := by
        unfold geomBiased; ring
      have hg10 : geomBiased ρ 1 * geomBiased ρ 0 = ρ ^ 2 * (1 - ρ) := by
        unfold geomBiased; ring
      have h1 : (geomBiased ρ 0 : ℂ) * (geomBiased ρ 1 : ℂ) = ((ρ ^ 2 * (1 - ρ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hg01]
      have h2 : (geomBiased ρ 1 : ℂ) * (geomBiased ρ 0 : ℂ) = ((ρ ^ 2 * (1 - ρ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hg10]
      rw [h1, h2, hphase]; ring
    have hcos_le : |Real.cos (Real.pi * ((yFreqQ q (m + 2) ξ).val : ℝ) / (q : ℝ) ^ (m + 2))| ≤
        Real.cos (Real.pi / (4 * (q : ℝ))) := by
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hqmpos : (0 : ℝ) < (q : ℝ) ^ (m + 2) := by positivity
      have h4qpos : (0 : ℝ) < 4 * (q : ℝ) := by positivity
      have hlo : Real.pi / (4 * (q : ℝ)) ≤
          Real.pi * ((yFreqQ q (m + 2) ξ).val : ℝ) / (q : ℝ) ^ (m + 2) := by
        have h1 : ((q ^ (m + 2) : ℕ) : ℝ) ≤ ((4 * q * (yFreqQ q (m + 2) ξ).val : ℕ) : ℝ) := by
          exact_mod_cast hfar.1
        push_cast at h1
        rw [div_le_div_iff₀ h4qpos hqmpos]
        nlinarith [Real.pi_pos]
      have hhi : Real.pi * ((yFreqQ q (m + 2) ξ).val : ℝ) / (q : ℝ) ^ (m + 2) ≤
          Real.pi - Real.pi / (4 * (q : ℝ)) := by
        have h2 : (4 * (q : ℝ)) * ((yFreqQ q (m + 2) ξ).val : ℝ) ≤
            (4 * (q : ℝ) - 1) * (q : ℝ) ^ (m + 2) := by
          have h2nat : ((4 * q * (yFreqQ q (m + 2) ξ).val : ℕ) : ℝ) ≤
              (((4 * q - 1) * q ^ (m + 2) : ℕ) : ℝ) := by exact_mod_cast hfar.2
          have h4q1 : ((4 * q - 1 : ℕ) : ℝ) = 4 * (q : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 4 * q)]; push_cast; rfl
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, h4q1, Nat.cast_pow] at h2nat
          push_cast at h2nat; exact h2nat
        have hrhs : Real.pi - Real.pi / (4 * (q : ℝ)) =
            (4 * (q : ℝ) - 1) * Real.pi / (4 * (q : ℝ)) := by field_simp [h4qpos.ne']
        rw [hrhs, div_le_div_iff₀ hqmpos h4qpos]
        nlinarith [Real.pi_pos]
      set θ := Real.pi * ((yFreqQ q (m + 2) ξ).val : ℝ) / (q : ℝ) ^ (m + 2)
      have hpi4q_le : Real.pi / (4 * (q : ℝ)) ≤ Real.pi := by
        rw [div_le_iff₀ h4qpos]; nlinarith [Real.pi_pos, show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq3]
      rw [abs_le]
      constructor
      · have h1 : Real.cos (Real.pi - Real.pi / (4 * (q : ℝ))) ≤ Real.cos θ :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith [hlo, div_pos Real.pi_pos h4qpos], by linarith [div_pos Real.pi_pos h4qpos]⟩
            ⟨by linarith [hpi4q_le], by linarith [div_pos Real.pi_pos h4qpos]⟩ hhi
        rw [Real.cos_pi_sub] at h1
        exact h1
      · exact Real.strictAntiOn_cos.antitoneOn
          ⟨(div_pos Real.pi_pos h4qpos).le, hpi4q_le⟩
          ⟨by linarith [hlo, div_pos Real.pi_pos h4qpos], by linarith [div_pos Real.pi_pos h4qpos]⟩ hlo
    have hpair_norm : ‖term (0, 1) + term (1, 0)‖ ≤
        geomBiased ρ 0 * geomBiased ρ 1 * twoStepWeightQ q (m + 2) ξ 0 1 *
          FBiased q ρ m (shiftFreqQ q m (by omega : m ≤ m + 2) ξ 3) +
        geomBiased ρ 1 * geomBiased ρ 0 * twoStepWeightQ q (m + 2) ξ 1 0 *
          FBiased q ρ m (shiftFreqQ q m (by omega : m ≤ m + 2) ξ 3) := by
      have hρ2 : 0 ≤ ρ ^ 2 * (1 - ρ) := mul_nonneg (sq_nonneg ρ) (by linarith)
      rw [hpair_eq, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hρ2, norm_eQ, norm_eQ, mul_one, mul_one]
      have he1 : ‖(1 : ℂ) + eQ q (m + 2) (yFreqQ q (m + 2) ξ)‖ =
          2 * |Real.cos (Real.pi * ((yFreqQ q (m + 2) ξ).val : ℝ) / (q : ℝ) ^ (m + 2))| := by
        unfold eQ
        rw [eReal_one_add_norm, mul_div_assoc]
      rw [he1]
      have hw01 : twoStepWeightQ q (m + 2) ξ 0 1 = 1 - 4 * δQ q := by
        unfold twoStepWeightQ; exact ite_eq_left ⟨hfar, Or.inl ⟨rfl, rfl⟩⟩
      have hw10 : twoStepWeightQ q (m + 2) ξ 1 0 = 1 - 4 * δQ q := by
        unfold twoStepWeightQ; exact ite_eq_left ⟨hfar, Or.inr ⟨rfl, rfl⟩⟩
      rw [hw01, hw10, one_sub_four_δQ_eq]
      have hg01 : geomBiased ρ 0 * geomBiased ρ 1 = ρ ^ 2 * (1 - ρ) := by unfold geomBiased; ring
      have hg10 : geomBiased ρ 1 * geomBiased ρ 0 = ρ ^ 2 * (1 - ρ) := by unfold geomBiased; ring
      rw [hg01, hg10]
      change (ρ ^ 2 * (1 - ρ)) *
          (2 * |Real.cos (Real.pi * ((yFreqQ q (m + 2) ξ).val : ℝ) / (q : ℝ) ^ (m + 2))|) *
          FBiased q ρ m (shiftFreqQ q m (by omega : m ≤ m + 2) ξ 3) ≤ _
      have hF0 := FBiased_nonneg q ρ m (shiftFreqQ q m (by omega : m ≤ m + 2) ξ 3)
      have hmul := mul_le_mul_of_nonneg_left hcos_le (mul_nonneg hρ2 hF0)
      linarith
    let rhs : ℕ × ℕ → ℝ := fun p => geomBiased ρ p.1 * geomBiased ρ p.2 *
      twoStepWeightQ q (m + 2) ξ p.1 p.2 *
      FBiased q ρ m (shiftFreqQ q m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2))
    have hrhs_split : ∑' p : ℕ × ℕ, rhs p =
        (rhs (0, 1) + rhs (1, 0)) + ∑' p : ℕ × ℕ, if p ∈ pair then 0 else rhs p := by
      have hs1 : Summable (fun p : ℕ × ℕ => if p ∈ pair then rhs p else 0) :=
        summable_of_ne_finset_zero (s := pair) (fun p hp => ite_eq_right hp)
      have hs2 : Summable (fun p : ℕ × ℕ => if p ∈ pair then 0 else rhs p) :=
        Summable.of_nonneg_of_le (fun p => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (mul_nonneg (mul_nonneg (geomBiased_nonneg hρ0 hρ1 _) (geomBiased_nonneg hρ0 hρ1 _))
                (twoStepWeightQ_nonneg hq3 _ _ _ _)) (FBiased_nonneg q ρ _ _))
          (fun p => by
            split_ifs
            · exact mul_nonneg (mul_nonneg (mul_nonneg (geomBiased_nonneg hρ0 hρ1 _) (geomBiased_nonneg hρ0 hρ1 _))
                (twoStepWeightQ_nonneg hq3 _ _ _ _)) (FBiased_nonneg q ρ _ _)
            · exact le_rfl)
          hsumm_rhs
      have hadd : rhs = fun p => (if p ∈ pair then rhs p else 0) + (if p ∈ pair then 0 else rhs p) := by
        ext p; split_ifs <;> simp
      conv_lhs => rw [hadd]
      rw [hs1.tsum_add hs2]
      congr 1
      rw [tsum_eq_sum (s := pair) (fun p hp => ite_eq_right hp)]
      have hne : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
      simp [pair, hne]
    have hrest_le : ‖∑' p : ℕ × ℕ, if p ∈ pair then 0 else term p‖ ≤
        ∑' p : ℕ × ℕ, if p ∈ pair then 0 else rhs p := by
      have hnorm_eq : ∀ p : ℕ × ℕ,
          ‖if p ∈ pair then (0 : ℂ) else term p‖ = if p ∈ pair then 0 else rhs p := fun p => by
        by_cases hp : p ∈ pair
        · simp [hp]
        · rw [ite_eq_right hp, ite_eq_right hp, hterm_norm]
          dsimp only [rhs]
          have hnot : ¬ ((p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0)) := by
            intro h; apply hp
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Finset.mem_insert_self _ _ |> fun hm => by rwa [show p = (0, 1) by ext <;> assumption]
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun hm => by rwa [show p = (1, 0) by ext <;> assumption]
          have hw1 : twoStepWeightQ q (m + 2) ξ p.1 p.2 = 1 := by
            unfold twoStepWeightQ; exact ite_eq_right (fun h => hnot h.2)
          rw [hw1, mul_one]
      have hsumm_rest : Summable (fun p : ℕ × ℕ => if p ∈ pair then 0 else rhs p) :=
        Summable.of_nonneg_of_le (fun p => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (mul_nonneg (mul_nonneg (geomBiased_nonneg hρ0 hρ1 _) (geomBiased_nonneg hρ0 hρ1 _))
                (twoStepWeightQ_nonneg hq3 _ _ _ _)) (FBiased_nonneg q ρ _ _))
          (fun p => by
            split_ifs
            · exact mul_nonneg (mul_nonneg (mul_nonneg (geomBiased_nonneg hρ0 hρ1 _) (geomBiased_nonneg hρ0 hρ1 _))
                (twoStepWeightQ_nonneg hq3 _ _ _ _)) (FBiased_nonneg q ρ _ _)
            · exact le_rfl)
          hsumm_rhs
      calc ‖∑' p : ℕ × ℕ, if p ∈ pair then 0 else term p‖
          ≤ ∑' p : ℕ × ℕ, ‖if p ∈ pair then (0 : ℂ) else term p‖ :=
            norm_tsum_le_tsum_norm (by simp_rw [hnorm_eq]; exact hsumm_rest)
        _ = ∑' p : ℕ × ℕ, if p ∈ pair then 0 else rhs p := tsum_congr hnorm_eq
    change ‖syrHatBiased q ρ (m + 2) ξ‖ ≤ ∑' p : ℕ × ℕ, rhs p
    rw [h2step]
    change ‖∑' p : ℕ × ℕ, term p‖ ≤ _
    rw [hsplit, hrhs_split]
    exact (norm_add_le _ _).trans (add_le_add hpair_norm hrest_le)
  · have hw1 : ∀ p : ℕ × ℕ, twoStepWeightQ q (m + 2) ξ p.1 p.2 = 1 := fun p => by
      unfold twoStepWeightQ; exact ite_eq_right (fun h => hfar h.1)
    change ‖syrHatBiased q ρ (m + 2) ξ‖ ≤ _
    rw [h2step]
    change ‖∑' p : ℕ × ℕ, term p‖ ≤ _
    calc ‖∑' p : ℕ × ℕ, term p‖
        ≤ ∑' p : ℕ × ℕ, ‖term p‖ := norm_tsum_le_tsum_norm hsumm_term_norm
      _ = _ := tsum_congr fun p => by rw [hterm_norm, hw1, mul_one]

/-- Single-hit 2-step contraction on far frequencies: `FBiased (m + 2) ξ ≤ (1 - ηQ q ρ) * B`. -/
theorem FBiased_two_step_far_le {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m : ℕ} (hm : 1 ≤ m) {ξ : ZMod (q ^ (m + 2))}
    (hξ : ¬ q ∣ ξ.val) (hfar : isFarQ q (m + 2) ξ) {B : ℝ}
    (hB : ∀ η : ZMod (q ^ m), ¬ q ∣ η.val → FBiased q ρ m η ≤ B) :
    FBiased q ρ (m + 2) ξ ≤ (1 - ηQ q ρ) * B := by
  have h2 := lemma_biased_feynman_kac_two_step hq hq3 hρ0 hρ1 m ξ
  have hsumm_g := summable_geomBiased hρ0 hρ1
  have hle : ∑' p : ℕ × ℕ, geomBiased ρ p.1 * geomBiased ρ p.2 *
      twoStepWeightQ q (m + 2) ξ p.1 p.2 *
      FBiased q ρ m (shiftFreqQ q m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2)) ≤
      ∑' p : ℕ × ℕ, geomBiased ρ p.1 * geomBiased ρ p.2 * twoStepWeightQ q (m + 2) ξ p.1 p.2 * B := by
    refine Summable.tsum_le_tsum (fun p => ?_) ?_ ?_
    · refine mul_le_mul_of_nonneg_left
        (hB _ (shiftFreqQ_not_dvd_q hq hm (by omega) hξ _))
        (mul_nonneg (mul_nonneg (geomBiased_nonneg hρ0 hρ1 _) (geomBiased_nonneg hρ0 hρ1 _))
          (twoStepWeightQ_nonneg hq3 _ _ _ _))
    · refine Summable.of_nonneg_of_le
        (fun p => mul_nonneg (mul_nonneg (mul_nonneg (geomBiased_nonneg hρ0 hρ1 _) (geomBiased_nonneg hρ0 hρ1 _))
          (twoStepWeightQ_nonneg hq3 _ _ _ _)) (FBiased_nonneg q ρ _ _))
        (fun p => by
          have h1 : twoStepWeightQ q (m + 2) ξ p.1 p.2 *
              FBiased q ρ m (shiftFreqQ q m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2)) ≤ 1 :=
            (mul_le_of_le_one_left (FBiased_nonneg q ρ _ _) (twoStepWeightQ_le_one hq3 _ _ _ _)).trans
              (FBiased_le_one hρ0 hρ1 _ _)
          calc _ = geomBiased ρ p.1 * geomBiased ρ p.2 *
                (twoStepWeightQ q (m + 2) ξ p.1 p.2 *
                  FBiased q ρ m (shiftFreqQ q m (by omega : m ≤ m + 2) ξ (p.1 + p.2 + 2))) := by ring
            _ ≤ geomBiased ρ p.1 * geomBiased ρ p.2 :=
              mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg hρ0 hρ1 _) (geomBiased_nonneg hρ0 hρ1 _)) h1)
        (Summable.mul_of_nonneg hsumm_g hsumm_g (geomBiased_nonneg hρ0 hρ1) (geomBiased_nonneg hρ0 hρ1))
    · refine Summable.mul_right B ?_
      exact Summable.of_nonneg_of_le
        (fun p => mul_nonneg (mul_nonneg (geomBiased_nonneg hρ0 hρ1 _) (geomBiased_nonneg hρ0 hρ1 _))
          (twoStepWeightQ_nonneg hq3 _ _ _ _))
        (fun p => mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg hρ0 hρ1 _) (geomBiased_nonneg hρ0 hρ1 _))
          (twoStepWeightQ_le_one hq3 _ _ _ _))
        (Summable.mul_of_nonneg hsumm_g hsumm_g (geomBiased_nonneg hρ0 hρ1) (geomBiased_nonneg hρ0 hρ1))
  have hsum_w : ∑' p : ℕ × ℕ, geomBiased ρ p.1 * geomBiased ρ p.2 *
      twoStepWeightQ q (m + 2) ξ p.1 p.2 = 1 - ηQ q ρ := by
    let pair : Finset (ℕ × ℕ) := {(0, 1), (1, 0)}
    have hrew : (fun p : ℕ × ℕ => geomBiased ρ p.1 * geomBiased ρ p.2 * twoStepWeightQ q (m + 2) ξ p.1 p.2) =
        fun p => geomBiased ρ p.1 * geomBiased ρ p.2 -
          (if p ∈ pair then geomBiased ρ p.1 * geomBiased ρ p.2 * (4 * δQ q) else 0) := by
      ext p
      by_cases hp : p ∈ pair
      · have hor : (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0) := by
          simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> simp
        rw [ite_eq_left hp]; unfold twoStepWeightQ; rw [ite_eq_left ⟨hfar, hor⟩]; ring
      · have hnot : ¬ ((p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0)) := by
          intro h; apply hp
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Finset.mem_insert_self _ _ |> fun hm => by rwa [show p = (0, 1) by ext <;> assumption]
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun hm => by rwa [show p = (1, 0) by ext <;> assumption]
        rw [ite_eq_right hp]; unfold twoStepWeightQ; rw [ite_eq_right (fun h => hnot h.2)]; ring
    rw [hrew]
    have hs1 := Summable.mul_of_nonneg hsumm_g hsumm_g (geomBiased_nonneg hρ0 hρ1) (geomBiased_nonneg hρ0 hρ1)
    have hs2 : Summable (fun p : ℕ × ℕ => if p ∈ pair then geomBiased ρ p.1 * geomBiased ρ p.2 * (4 * δQ q) else 0) :=
      summable_of_ne_finset_zero (s := pair) (fun p hp => ite_eq_right hp)
    rw [hs1.tsum_sub hs2, ← hsumm_g.tsum_mul_tsum hsumm_g hs1, tsum_geomBiased hρ0 hρ1, mul_one,
      tsum_eq_sum (s := pair) (fun p hp => ite_eq_right hp)]
    have hne : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
    simp only [pair, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte]
    unfold geomBiased ηQ; ring
  calc FBiased q ρ (m + 2) ξ ≤ _ := h2
    _ ≤ ∑' p : ℕ × ℕ, geomBiased ρ p.1 * geomBiased ρ p.2 * twoStepWeightQ q (m + 2) ξ p.1 p.2 * B := hle
    _ = (∑' p : ℕ × ℕ, geomBiased ρ p.1 * geomBiased ρ p.2 * twoStepWeightQ q (m + 2) ξ p.1 p.2) * B :=
        tsum_mul_right
    _ = (1 - ηQ q ρ) * B := by rw [hsum_w]

/-! ## Section 2: Biased Coin-Flip Crossing Coupling & Exact Zero-Residual Subcase 1 -/

/-- Stopped biased crossing-step average at depth `m' - j` with floor `m_bot` and shift `d`. -/
noncomputable def FBiased_stop (q : ℕ) [NeZero q] (hq3 : 3 ≤ q) (ρ : ℝ)
    (m' m_bot j d : ℕ) (ξ : ZMod (q ^ m')) : ℝ :=
  if h : m_bot + 1 ≤ m' - j then
    ∑' a : ℕ, geomBiased ρ a *
      FBiased q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (d + a + 1))
  else
    MBiased q hq3 ρ m_bot

lemma FBiased_stop_nonneg {q : ℕ} [NeZero q] (hq3 : 3 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (m' m_bot j d : ℕ) (ξ : ZMod (q ^ m')) :
    0 ≤ FBiased_stop q hq3 ρ m' m_bot j d ξ := by
  unfold FBiased_stop
  split_ifs
  · exact tsum_nonneg fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (FBiased_nonneg q ρ _ _)
  · exact MBiased_nonneg hq3 ρ m_bot

lemma FBiased_stop_le_MBiased {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m' m_bot : ℕ} (hbot : 1 ≤ m_bot) (j d : ℕ)
    {ξ : ZMod (q ^ m')} (hξ : ¬ q ∣ ξ.val) :
    FBiased_stop q hq3 ρ m' m_bot j d ξ ≤ MBiased q hq3 ρ m_bot := by
  unfold FBiased_stop
  split_ifs with h
  · have hsumm : Summable (fun a : ℕ => geomBiased ρ a *
        FBiased q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (d + a + 1))) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (FBiased_nonneg q ρ _ _))
        (fun a => mul_le_of_le_one_right (geomBiased_nonneg hρ0 hρ1 a) (FBiased_le_one hρ0 hρ1 _ _))
        (summable_geomBiased hρ0 hρ1)
    calc ∑' a : ℕ, geomBiased ρ a *
            FBiased q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (d + a + 1))
        ≤ ∑' a : ℕ, geomBiased ρ a * MBiased q hq3 ρ m_bot :=
          Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left
            ((FBiased_le_MBiased hq3 ρ (by omega) (shiftFreqQ_not_dvd_q hq (by omega) (by omega) hξ _)).trans
              (MBiased_antitone hq hq3 hρ0 hρ1 (by omega))) (geomBiased_nonneg hρ0 hρ1 a))
            hsumm ((summable_geomBiased hρ0 hρ1).mul_right _)
      _ = MBiased q hq3 ρ m_bot := by rw [tsum_mul_right, tsum_geomBiased hρ0 hρ1, one_mul]
  · exact le_rfl

private lemma FBiased_shiftFreqQ_congr {q : ℕ} [NeZero q] (ρ : ℝ) {m k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (h₁ : k₁ ≤ m) (h₂ : k₂ ≤ m) (ξ : ZMod (q ^ m)) (e₁ e₂ : ℕ) (he : e₁ = e₂) :
    FBiased q ρ k₁ (shiftFreqQ q k₁ h₁ ξ e₁) = FBiased q ρ k₂ (shiftFreqQ q k₂ h₂ ξ e₂) := by
  subst hk; subst he; rfl

lemma FBiased_le_FBiased_stop_zero {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m' m_bot : ℕ} (h : m_bot + 1 ≤ m')
    (ξ : ZMod (q ^ m')) :
    FBiased q ρ m' ξ ≤ FBiased_stop q hq3 ρ m' m_bot 0 0 ξ := by
  unfold FBiased_stop
  have h0 : m_bot + 1 ≤ m' - 0 := by omega
  rw [dite_eq_left h0]
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m' = m₁ + 1 := ⟨m' - 1, by omega⟩
  subst hm₁
  simpa [Nat.add_sub_cancel] using FBiased_one_step_le hq hρ0 hρ1 m₁ ξ

lemma FBiased_stop_coin_step {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m' m_bot : ℕ} (hbot : 1 ≤ m_bot) (j d : ℕ)
    {ξ : ZMod (q ^ m')} (hξ : ¬ q ∣ ξ.val) :
    FBiased_stop q hq3 ρ m' m_bot j d ξ ≤
      ρ * FBiased_stop q hq3 ρ m' m_bot (j + 1) (d + 1) ξ +
      (1 - ρ) * FBiased_stop q hq3 ρ m' m_bot j (d + 1) ξ := by
  by_cases h1 : m_bot + 1 ≤ m' - j
  · have hsumm : Summable (fun a : ℕ => geomBiased ρ a *
        FBiased q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (d + a + 1))) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (FBiased_nonneg q ρ _ _))
        (fun a => mul_le_of_le_one_right (geomBiased_nonneg hρ0 hρ1 a) (FBiased_le_one hρ0 hρ1 _ _))
        (summable_geomBiased hρ0 hρ1)
    have hsplit : FBiased_stop q hq3 ρ m' m_bot j d ξ =
        ρ * FBiased q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (d + 1)) +
        (1 - ρ) * FBiased_stop q hq3 ρ m' m_bot j (d + 1) ξ := by
      unfold FBiased_stop
      rw [dite_eq_left h1, dite_eq_left h1, hsumm.tsum_eq_zero_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · unfold geomBiased; simp
      · have hstep : ∀ a : ℕ,
            geomBiased ρ (a + 1) *
              FBiased q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (d + (a + 1) + 1)) =
            (1 - ρ) * (geomBiased ρ a *
              FBiased q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (d + 1 + a + 1))) := by
          intro a
          have hg : geomBiased ρ (a + 1) = (1 - ρ) * geomBiased ρ a := by
            unfold geomBiased; rw [pow_succ']; ring
          have hda : d + (a + 1) + 1 = d + 1 + a + 1 := by omega
          rw [hg, hda, mul_assoc]
        simp_rw [hstep, tsum_mul_left]
    rw [hsplit]
    have hρ_nn : 0 ≤ ρ := hρ0.le
    gcongr
    by_cases h2 : m_bot + 1 ≤ m' - (j + 1)
    · unfold FBiased_stop
      rw [dite_eq_left h2]
      set n₂ : ℕ := m' - (j + 1) - 1
      have hn : m' - j - 1 = n₂ + 1 := by omega
      have hstep := FBiased_one_step_le hq hρ0 hρ1 n₂ (shiftFreqQ q (n₂ + 1) (by omega) ξ (d + 1))
      have hcast : FBiased q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (d + 1)) =
          FBiased q ρ (n₂ + 1) (shiftFreqQ q (n₂ + 1) (by omega) ξ (d + 1)) :=
        FBiased_shiftFreqQ_congr ρ hn (by omega) (by omega) ξ (d + 1) (d + 1) rfl
      rw [hcast]
      refine hstep.trans (le_of_eq ?_)
      refine tsum_congr fun a => ?_
      rw [shiftFreqQ_comp hq]
      exact congrArg (geomBiased ρ a * ·)
        (FBiased_shiftFreqQ_congr ρ rfl (by omega) (by omega) ξ _ _ (by omega))
    · unfold FBiased_stop
      rw [dite_eq_right h2]
      exact (FBiased_le_MBiased hq3 ρ (by omega) (shiftFreqQ_not_dvd_q hq (by omega) (by omega) hξ _)).trans
        (MBiased_antitone hq hq3 hρ0 hρ1 (by omega))
  · have h2 : ¬ m_bot + 1 ≤ m' - (j + 1) := by omega
    unfold FBiased_stop
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1]
    ring_nf; exact le_rfl

/-- **Part 1, Lemma 2 (`lemma_biased_coin_flip_crossing_binomial`):**
Exact Pascal induction on the biased stopping-time operator coupling `τ_cross - 1 ~ Bin(K, ρ)`
independently of post-crossing words for EVERY odd `q ≥ 3` and EVERY `ρ ∈ (0, 1)`. -/
theorem lemma_biased_coin_flip_crossing_binomial {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m' m_bot : ℕ} (hbot : 1 ≤ m_bot)
    (hm' : m_bot + 1 ≤ m') {ξ : ZMod (q ^ m')} (hξ : ¬ q ∣ ξ.val) (K : ℕ) :
    FBiased q ρ m' ξ ≤
      ∑ j ∈ Finset.range (K + 1),
        (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) *
          FBiased_stop q hq3 ρ m' m_bot j K ξ := by
  have hind : ∀ k : ℕ, ∀ j d : ℕ,
      FBiased_stop q hq3 ρ m' m_bot j d ξ ≤
        ∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * ρ ^ i * (1 - ρ) ^ (k - i) *
            FBiased_stop q hq3 ρ m' m_bot (j + i) (d + k) ξ := by
    intro k
    induction k with
    | zero => intro j d; simp
    | succ k ih =>
      intro j d
      have hstep := FBiased_stop_coin_step hq hq3 hρ0 hρ1 hbot j d hξ
      have hih1 := ih (j + 1) (d + 1)
      have hih2 := ih j (d + 1)
      have hsum1 : ρ *
          (∑ i ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * ρ ^ i * (1 - ρ) ^ (k - i) *
              FBiased_stop q hq3 ρ m' m_bot (j + 1 + i) (d + 1 + k) ξ) =
          ∑ i ∈ Finset.range (k + 2),
            (if i = 0 then (0 : ℝ) else (Nat.choose k (i - 1) : ℝ)) *
              ρ ^ i * (1 - ρ) ^ (k + 1 - i) *
              FBiased_stop q hq3 ρ m' m_bot (j + i) (d + (k + 1)) ξ := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [↓reduceIte, zero_mul, add_zero, Nat.add_sub_cancel, Nat.succ_ne_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : j + 1 + i = j + (i + 1) := by omega
        have h2 : d + 1 + k = d + (k + 1) := by omega
        have h3 : k + 1 - (i + 1) = k - i := by omega
        rw [h1, h2, h3, pow_succ']; ring
      have hsum2 : (1 - ρ) *
          (∑ i ∈ Finset.range (k + 1),
            (Nat.choose k i : ℝ) * ρ ^ i * (1 - ρ) ^ (k - i) *
              FBiased_stop q hq3 ρ m' m_bot (j + i) (d + 1 + k) ξ) =
          ∑ i ∈ Finset.range (k + 2),
            (if i = k + 1 then (0 : ℝ) else (Nat.choose k i : ℝ)) *
              ρ ^ i * (1 - ρ) ^ (k + 1 - i) *
              FBiased_stop q hq3 ρ m' m_bot (j + i) (d + (k + 1)) ξ := by
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [↓reduceIte, zero_mul, add_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < k + 1 := Finset.mem_range.mp hi
        have hne : i ≠ k + 1 := by omega
        have h2 : d + 1 + k = d + (k + 1) := by omega
        have h3 : k + 1 - i = (k - i) + 1 := by omega
        rw [ite_eq_right hne, h2, h3, pow_succ']; ring
      have hρ_nn : 0 ≤ ρ := hρ0.le
      have h1ρ_nn : 0 ≤ 1 - ρ := by linarith
      calc FBiased_stop q hq3 ρ m' m_bot j d ξ
          ≤ ρ * FBiased_stop q hq3 ρ m' m_bot (j + 1) (d + 1) ξ +
            (1 - ρ) * FBiased_stop q hq3 ρ m' m_bot j (d + 1) ξ := hstep
        _ ≤ ρ * (∑ i ∈ Finset.range (k + 1),
              (Nat.choose k i : ℝ) * ρ ^ i * (1 - ρ) ^ (k - i) *
                FBiased_stop q hq3 ρ m' m_bot (j + 1 + i) (d + 1 + k) ξ) +
            (1 - ρ) * (∑ i ∈ Finset.range (k + 1),
              (Nat.choose k i : ℝ) * ρ ^ i * (1 - ρ) ^ (k - i) *
                FBiased_stop q hq3 ρ m' m_bot (j + i) (d + 1 + k) ξ) := by
              gcongr
        _ = ∑ i ∈ Finset.range (k + 2),
              ((if i = 0 then (0 : ℝ) else (Nat.choose k (i - 1) : ℝ)) +
               (if i = k + 1 then (0 : ℝ) else (Nat.choose k i : ℝ))) *
              ρ ^ i * (1 - ρ) ^ (k + 1 - i) *
              FBiased_stop q hq3 ρ m' m_bot (j + i) (d + (k + 1)) ξ := by
              rw [hsum1, hsum2, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i ∈ Finset.range (k + 2),
              (Nat.choose (k + 1) i : ℝ) * ρ ^ i * (1 - ρ) ^ (k + 1 - i) *
              FBiased_stop q hq3 ρ m' m_bot (j + i) (d + (k + 1)) ξ := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi_le : i ≤ k + 1 := by have := Finset.mem_range.mp hi; omega
              congr 3
              cases i with
              | zero => simp
              | succ i' =>
                by_cases heq : i' + 1 = k + 1
                · have hk : i' = k := by omega
                  subst hk; simp
                · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                    Nat.add_sub_cancel, ite_eq_right heq, Nat.choose_succ_succ, Nat.cast_add]
  have h0 := (FBiased_le_FBiased_stop_zero hq hq3 hρ0 hρ1 hm' ξ).trans (hind K 0 0)
  simpa using h0

/-- Exact signed representative of `yFreqQ q m ξ` when `¬ isFarQ q m ξ`. -/
lemma signed_rep_of_not_isFarQ {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q) {m : ℕ} (hm : 1 ≤ m)
    {ξ : ZMod (q ^ m)} (hξ : ¬ q ∣ ξ.val) (hnear : ¬ isFarQ q m ξ) :
    ∃ u : ℤ, u ≠ 0 ∧ 4 * q * u.natAbs < q ^ m ∧ (u : ZMod (q ^ m)) = yFreqQ q m ξ := by
  have hy_notq : ¬ q ∣ (yFreqQ q m ξ).val := shiftFreqQ_not_dvd_q hq hm le_rfl hξ 2
  have hy_ne0 : (yFreqQ q m ξ).val ≠ 0 := fun h0 => hy_notq (h0 ▸ dvd_zero q)
  have hlt : (yFreqQ q m ξ).val < q ^ m := ZMod.val_lt _
  unfold isFarQ at hnear
  push Not at hnear
  by_cases h1 : 4 * q * (yFreqQ q m ξ).val < q ^ m
  · refine ⟨((yFreqQ q m ξ).val : ℤ), by omega, by rwa [Int.natAbs_natCast], ?_⟩
    exact_mod_cast ZMod.natCast_zmod_val (yFreqQ q m ξ)
  · have h2 : (4 * q - 1) * q ^ m < 4 * q * (yFreqQ q m ξ).val := hnear (by omega)
    set v : ℕ := q ^ m - (yFreqQ q m ξ).val
    have hv_pos : 0 < v := by omega
    have hv_small : 4 * q * v < q ^ m := by
      have hsub : 4 * q * v + 4 * q * (yFreqQ q m ξ).val = 4 * q * q ^ m := by
        dsimp only [v]; rw [← mul_add, Nat.sub_add_cancel hlt.le]
      have h4q : (4 * q - 1) * q ^ m + q ^ m = 4 * q * q ^ m := by
        have : 1 ≤ 4 * q := by omega
        calc (4 * q - 1) * q ^ m + q ^ m = (4 * q - 1 + 1) * q ^ m := by ring
          _ = 4 * q * q ^ m := by rw [Nat.sub_add_cancel this]
      omega
    refine ⟨-(v : ℤ), by omega, by simpa using hv_small, ?_⟩
    have hadd : ((v : ℤ) : ZMod (q ^ m)) + yFreqQ q m ξ = 0 := by
      have : ((v + (yFreqQ q m ξ).val : ℕ) : ZMod (q ^ m)) = 0 := by
        rw [show v + (yFreqQ q m ξ).val = q ^ m by omega, ZMod.natCast_self]
      push_cast at this
      simpa [ZMod.natCast_zmod_val] using this
    rw [Int.cast_neg]
    exact eq_of_sub_eq_zero (by linear_combination -hadd)

private lemma FBiased_two_step_far_le_sub {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {n : ℕ} (hn : 3 ≤ n) {ξ : ZMod (q ^ n)}
    (hξ : ¬ q ∣ ξ.val) (hfar : isFarQ q n ξ) {B : ℝ}
    (hB : ∀ η : ZMod (q ^ (n - 2)), ¬ q ∣ η.val → FBiased q ρ (n - 2) η ≤ B) :
    FBiased q ρ n ξ ≤ (1 - ηQ q ρ) * B := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact FBiased_two_step_far_le hq hq3 hρ0 hρ1 (by omega) hξ hfar hB

/-- **Exact Zero-Residual Subcase 1 Strong Induction (`lemma_biased_subcase1`):**
For EVERY odd `q ≥ 3` and EVERY `ρ ∈ (0, 1)`, setting `c = ρ * ηQ q ρ`, if `¬ isFarQ q m' ξ`
with signed representative `u` having `v₂(u) = K` and `K + 4 ≤ m'`, then
`FBiased q ρ m' ξ ≤ (1 - ρ * ηQ q ρ) * B` with **exact zero algebraic residual**. -/
theorem lemma_biased_subcase1 {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ K : ℕ, ∀ m' : ℕ, K + 4 ≤ m' → ∀ ξ : ZMod (q ^ m'), ¬ q ∣ ξ.val →
      ∀ u : ℤ, u ≠ 0 → 4 * q * u.natAbs < q ^ m' → (u : ZMod (q ^ m')) = yFreqQ q m' ξ →
      u.natAbs.factorization 2 = K →
      ∀ B : ℝ, 0 ≤ B →
        (∀ n : ℕ, m' - (K + 3) ≤ n → n < m' →
          ∀ η : ZMod (q ^ n), ¬ q ∣ η.val → FBiased q ρ n η ≤ B) →
      FBiased q ρ m' ξ ≤ (1 - ρ * ηQ q ρ) * B := by
  have hη0 := ηQ_pos hq3 hρ0 hρ1
  have hηhalf := ηQ_lt_half hq3 hρ0 hρ1
  have hρη_pos : 0 < ρ * ηQ q ρ := mul_pos hρ0 hη0
  have hρη_lt : ρ * ηQ q ρ < ηQ q ρ := by nlinarith
  have hρη_lt1 : ρ * ηQ q ρ < 1 := by linarith
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro m' hm' ξ hξ u hu0 hu4q huy huK B hB0 hB
    have hpow2_dvd : 2 ^ K ∣ u.natAbs := by
      rw [← huK]; exact Nat.ordProj_dvd u.natAbs 2
    obtain ⟨w, hw⟩ := Int.natCast_dvd.mpr hpow2_dvd
    have hw_odd : w.natAbs % 2 = 1 := by
      have hne : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu0
      have hmul : u.natAbs = 2 ^ K * w.natAbs := by
        have := congrArg Int.natAbs hw
        simpa [Int.natAbs_mul] using this
      have hnot2 : ¬ 2 ∣ w.natAbs := by
        intro h2w
        have h2K1 : 2 ^ (K + 1) ∣ u.natAbs := by
          obtain ⟨t, ht⟩ := h2w; refine ⟨t, ?_⟩; rw [hmul, ht, pow_succ]; ring
        have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp h2K1
        omega
      omega
    obtain ⟨m₁, hm₁⟩ : ∃ m₁, m' = m₁ + 1 := ⟨m' - 1, by omega⟩
    have hstep1 : FBiased q ρ m' ξ ≤
        ∑' a : ℕ, geomBiased ρ a * FBiased q ρ (m' - 1) (shiftFreqQ q (m' - 1) (by omega) ξ (a + 1)) := by
      subst hm₁
      simpa [Nat.add_sub_cancel] using FBiased_one_step_le hq hρ0 hρ1 m₁ ξ
    let g : ℕ → ℝ := fun a =>
      if a < K then (1 - ρ * ηQ q ρ) * B
      else if a = K then (1 - ηQ q ρ) * B
      else B
    have hqpow : q ^ m' = q * q ^ (m' - 1) := by
      have : m' = (m' - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hbranch : ∀ a : ℕ,
        FBiased q ρ (m' - 1) (shiftFreqQ q (m' - 1) (by omega) ξ (a + 1)) ≤ g a := by
      intro a
      set ξ₁ := shiftFreqQ q (m' - 1) (by omega) ξ (a + 1)
      have hξ₁ : ¬ q ∣ ξ₁.val := shiftFreqQ_not_dvd_q hq (by omega) (by omega) hξ (a + 1)
      have hy₁ : (2 : ZMod (q ^ (m' - 1))) ^ (a + 1) * yFreqQ q (m' - 1) ξ₁ =
          (u : ZMod (q ^ (m' - 1))) := by
        have hcast_u : (u : ZMod (q ^ (m' - 1))) = projHom q (by omega : m' - 1 ≤ m') (yFreqQ q m' ξ) := by
          rw [← huy, map_intCast]
        rw [hcast_u]
        unfold yFreqQ ξ₁
        rw [shiftFreqQ_comp hq]
        unfold shiftFreqQ
        have hc := pow_two_mul_pow_invTwo_qpow hq (m' - 1) (a + 1)
        calc (2 : ZMod (q ^ (m' - 1))) ^ (a + 1) *
              (projHom q (by omega) ξ * invTwo (q ^ (m' - 1)) ^ (a + 1 + 2))
            = ((2 : ZMod (q ^ (m' - 1))) ^ (a + 1) * invTwo (q ^ (m' - 1)) ^ (a + 1)) *
              (projHom q (by omega) ξ * invTwo (q ^ (m' - 1)) ^ 2) := by rw [pow_add]; ring
          _ = projHom q (by omega) ξ * invTwo (q ^ (m' - 1)) ^ 2 := by rw [hc, one_mul]
          _ = projHom q (by omega) (projHom q le_rfl ξ * invTwo (q ^ m') ^ 2) := by
                rw [map_mul, map_pow, projHom_comp_w, projHom_invTwo hq]
      by_cases hlt : a < K
      · dsimp only [g]; rw [ite_eq_left hlt]
        set K' : ℕ := K - (a + 1)
        set u' : ℤ := ((2 ^ K' : ℕ) : ℤ) * w
        have hu'_eq : ((2 ^ (a + 1) : ℕ) : ℤ) * u' = u := by
          dsimp only [u']; rw [hw, ← mul_assoc]; congr 1
          norm_cast; rw [← pow_add, show a + 1 + K' = K by omega]
        have hy₁_u' : (u' : ZMod (q ^ (m' - 1))) = yFreqQ q (m' - 1) ξ₁ := by
          have h1 : (2 : ZMod (q ^ (m' - 1))) ^ (a + 1) * (u' : ZMod (q ^ (m' - 1))) =
              (2 : ZMod (q ^ (m' - 1))) ^ (a + 1) * yFreqQ q (m' - 1) ξ₁ := by
            rw [hy₁, ← hu'_eq]; push_cast; rfl
          have h2 := congrArg (fun z => invTwo (q ^ (m' - 1)) ^ (a + 1) * z) h1
          have hc : invTwo (q ^ (m' - 1)) ^ (a + 1) * (2 : ZMod (q ^ (m' - 1))) ^ (a + 1) = 1 := by
            rw [mul_comm, pow_two_mul_pow_invTwo_qpow hq]
          simpa [← mul_assoc, hc] using h2
        by_cases hfar₁ : isFarQ q (m' - 1) ξ₁
        · have hfar' : FBiased q ρ (m' - 1) ξ₁ ≤ (1 - ηQ q ρ) * B :=
            FBiased_two_step_far_le_sub hq hq3 hρ0 hρ1 (by omega) hξ₁ hfar₁
              (fun η hη => hB (m' - 1 - 2) (by omega) (by omega) η hη)
          have hle : (1 - ηQ q ρ) * B ≤ (1 - ρ * ηQ q ρ) * B :=
            mul_le_mul_of_nonneg_right (by linarith) hB0
          exact hfar'.trans hle
        · have hu'_abs : 2 ^ (a + 1) * u'.natAbs = u.natAbs := by
            have := congrArg Int.natAbs hu'_eq; simpa [Int.natAbs_mul] using this
          have h2ge : 2 ≤ 2 ^ (a + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2u' : 2 * u'.natAbs ≤ u.natAbs := by
            calc 2 * u'.natAbs ≤ 2 ^ (a + 1) * u'.natAbs := Nat.mul_le_mul_right _ h2ge
              _ = u.natAbs := hu'_abs
          have hu'_lt_eighth : 8 * u'.natAbs < q ^ (m' - 1) := by nlinarith
          have hu'_small : 4 * q * u'.natAbs < q ^ (m' - 1) := by
            by_contra hbig; push Not at hbig
            apply hfar₁
            unfold isFarQ
            set v : ℕ := u'.natAbs
            have hv_ltq : v < q ^ (m' - 1) := by omega
            have h4qv_hi : 4 * q * v ≤ (4 * q - 1) * q ^ (m' - 1) := by
              have h4q1 : (4 * q - 1) * q ^ (m' - 1) + q ^ (m' - 1) = 4 * q * q ^ (m' - 1) := by
                calc (4 * q - 1) * q ^ (m' - 1) + q ^ (m' - 1) = (4 * q - 1 + 1) * q ^ (m' - 1) := by ring
                  _ = 4 * q * q ^ (m' - 1) := by rw [Nat.sub_add_cancel (by omega)]
              nlinarith
            rcases le_or_gt 0 u' with hpos | hneg
            · have hpos_eq : u' = (v : ℤ) := (Int.natAbs_of_nonneg hpos).symm
              have hval : (yFreqQ q (m' - 1) ξ₁).val = v := by
                rw [← hy₁_u', hpos_eq, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hv_ltq]
              rw [hval]; exact ⟨hbig, h4qv_hi⟩
            · have hneg_eq : u' = -(v : ℤ) := by dsimp only [v]; omega
              have hval : (yFreqQ q (m' - 1) ξ₁).val = q ^ (m' - 1) - v := by
                have hzeq : yFreqQ q (m' - 1) ξ₁ + (v : ZMod (q ^ (m' - 1))) = 0 := by
                  rw [← hy₁_u', hneg_eq, Int.cast_neg, Int.cast_natCast, neg_add_cancel]
                have hdvd : q ^ (m' - 1) ∣ (yFreqQ q (m' - 1) ξ₁).val + v := by
                  have h1 : (((yFreqQ q (m' - 1) ξ₁).val + v : ℕ) : ZMod (q ^ (m' - 1))) = 0 := by
                    push_cast; rwa [ZMod.natCast_zmod_val]
                  exact (ZMod.natCast_eq_zero_iff _ _).mp h1
                have hy_lt : (yFreqQ q (m' - 1) ξ₁).val < q ^ (m' - 1) := ZMod.val_lt _
                have hv_pos : 0 < v := by dsimp only [v]; omega
                obtain ⟨t, ht⟩ := hdvd
                have ht1 : t = 1 := by nlinarith
                rw [ht1, mul_one] at ht
                omega
              rw [hval]
              have hsub : 4 * q * (q ^ (m' - 1) - v) + 4 * q * v = 4 * q * q ^ (m' - 1) := by
                rw [← mul_add, Nat.sub_add_cancel hv_ltq.le]
              have h4q1 : (4 * q - 1) * q ^ (m' - 1) + q ^ (m' - 1) = 4 * q * q ^ (m' - 1) := by
                calc (4 * q - 1) * q ^ (m' - 1) + q ^ (m' - 1) = (4 * q - 1 + 1) * q ^ (m' - 1) := by ring
                  _ = 4 * q * q ^ (m' - 1) := by rw [Nat.sub_add_cancel (by omega)]
              omega
          have hu'_ne0 : u' ≠ 0 := fun h0 => hu0 (by rw [← hu'_eq, h0, mul_zero])
          have hu'_val2 : u'.natAbs.factorization 2 = K' := by
            have hmul : u'.natAbs = 2 ^ K' * w.natAbs := by dsimp only [u']; simp [Int.natAbs_mul]
            have hw_ne0 : w.natAbs ≠ 0 := by omega
            rw [hmul, Nat.factorization_mul (by positivity) hw_ne0, Finsupp.add_apply,
              Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
            have hw0 : w.natAbs.factorization 2 = 0 :=
              Nat.factorization_eq_zero_of_not_dvd (by omega)
            omega
          exact ih K' (by omega) (m' - 1) (by omega) ξ₁ hξ₁ u' hu'_ne0 hu'_small hy₁_u' hu'_val2 B hB0
            (fun n hn1 hn2 η hη => hB n (by omega) (by omega) η hη)
      · by_cases heq : a = K
        · dsimp only [g]; rw [ite_eq_right hlt, ite_eq_left heq]
          have hy₁_w : (2 : ZMod (q ^ (m' - 1))) * yFreqQ q (m' - 1) ξ₁ = (w : ZMod (q ^ (m' - 1))) := by
            have h1 : (2 : ZMod (q ^ (m' - 1))) ^ K * ((2 : ZMod (q ^ (m' - 1))) * yFreqQ q (m' - 1) ξ₁) =
                (2 : ZMod (q ^ (m' - 1))) ^ K * (w : ZMod (q ^ (m' - 1))) := by
              have hlhs : (2 : ZMod (q ^ (m' - 1))) ^ K * ((2 : ZMod (q ^ (m' - 1))) * yFreqQ q (m' - 1) ξ₁) =
                  (2 : ZMod (q ^ (m' - 1))) ^ (a + 1) * yFreqQ q (m' - 1) ξ₁ := by
                rw [heq, pow_succ']; ring
              rw [hlhs, hy₁, hw]; push_cast; rfl
            have h2 := congrArg (fun z => invTwo (q ^ (m' - 1)) ^ K * z) h1
            have hc : invTwo (q ^ (m' - 1)) ^ K * (2 : ZMod (q ^ (m' - 1))) ^ K = 1 := by
              rw [mul_comm, pow_two_mul_pow_invTwo_qpow hq]
            simpa [← mul_assoc, hc] using h2
          have hw_small : 4 * w.natAbs < q ^ (m' - 1) := by
            have hmul : u.natAbs = 2 ^ K * w.natAbs := by
              have := congrArg Int.natAbs hw; simpa [Int.natAbs_mul] using this
            have h2ge1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
            have hwle : w.natAbs ≤ u.natAbs := by
              calc w.natAbs = 1 * w.natAbs := (one_mul _).symm
                _ ≤ 2 ^ K * w.natAbs := Nat.mul_le_mul_right _ h2ge1
                _ = u.natAbs := hmul.symm
            nlinarith
          have hfar₁ : isFarQ q (m' - 1) ξ₁ := by
            unfold isFarQ
            have hqodd : q ^ (m' - 1) % 2 = 1 := Nat.odd_iff.mp hq.pow
            set v : ℕ := w.natAbs
            have h4q1 : (4 * q - 1) * q ^ (m' - 1) + q ^ (m' - 1) = 4 * q * q ^ (m' - 1) := by
              calc (4 * q - 1) * q ^ (m' - 1) + q ^ (m' - 1) = (4 * q - 1 + 1) * q ^ (m' - 1) := by ring
                _ = 4 * q * q ^ (m' - 1) := by rw [Nat.sub_add_cancel (by omega)]
            rcases le_or_gt 0 w with hpos | hneg
            · have hpos_eq : w = (v : ℤ) := (Int.natAbs_of_nonneg hpos).symm
              set t : ℕ := (q ^ (m' - 1) + v) / 2
              have ht_lt : t < q ^ (m' - 1) := by omega
              have h2t : 2 * t = q ^ (m' - 1) + v := by omega
              have hval : (yFreqQ q (m' - 1) ξ₁).val = t := by
                have heq_z : yFreqQ q (m' - 1) ξ₁ = (t : ZMod (q ^ (m' - 1))) := by
                  have h1 : (2 : ZMod (q ^ (m' - 1))) * (t : ZMod (q ^ (m' - 1))) =
                      (w : ZMod (q ^ (m' - 1))) := by
                    have : ((2 * t : ℕ) : ZMod (q ^ (m' - 1))) = (v : ZMod (q ^ (m' - 1))) := by
                      rw [h2t]; push_cast
                      have hq0 : ((q : ZMod (q ^ (m' - 1))) ^ (m' - 1)) = 0 := by
                        exact_mod_cast ZMod.natCast_self (q ^ (m' - 1))
                      rw [hq0, zero_add]
                    push_cast at this
                    rwa [hpos_eq, Int.cast_natCast]
                  have h2 := congrArg (fun z => invTwo (q ^ (m' - 1)) * z) (hy₁_w.trans h1.symm)
                  have hc : invTwo (q ^ (m' - 1)) * 2 = 1 := by
                    rw [mul_comm, two_mul_invTwo_qpow hq]
                  simpa [← mul_assoc, hc] using h2
                rw [heq_z, ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt]
              rw [hval]
              constructor <;> nlinarith
            · have hneg_eq : w = -(v : ℤ) := by dsimp only [v]; omega
              set t : ℕ := (q ^ (m' - 1) - v) / 2
              have ht_lt : t < q ^ (m' - 1) := by omega
              have h2t : 2 * t + v = q ^ (m' - 1) := by omega
              have hval : (yFreqQ q (m' - 1) ξ₁).val = t := by
                have heq_z : yFreqQ q (m' - 1) ξ₁ = (t : ZMod (q ^ (m' - 1))) := by
                  have h1 : (2 : ZMod (q ^ (m' - 1))) * (t : ZMod (q ^ (m' - 1))) =
                      (w : ZMod (q ^ (m' - 1))) := by
                    have : ((2 * t + v : ℕ) : ZMod (q ^ (m' - 1))) = 0 := by
                      rw [h2t, ZMod.natCast_self]
                    push_cast at this
                    rw [hneg_eq, Int.cast_neg, Int.cast_natCast]
                    exact eq_of_sub_eq_zero (by linear_combination this)
                  have h2 := congrArg (fun z => invTwo (q ^ (m' - 1)) * z) (hy₁_w.trans h1.symm)
                  have hc : invTwo (q ^ (m' - 1)) * 2 = 1 := by
                    rw [mul_comm, two_mul_invTwo_qpow hq]
                  simpa [← mul_assoc, hc] using h2
                rw [heq_z, ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt]
              rw [hval]
              constructor <;> nlinarith
          exact FBiased_two_step_far_le_sub hq hq3 hρ0 hρ1 (by omega) hξ₁ hfar₁
            (fun η hη => hB (m' - 1 - 2) (by omega) (by omega) η hη)
        · dsimp only [g]; rw [ite_eq_right hlt, ite_eq_right heq]
          exact hB (m' - 1) (by omega) (by omega) ξ₁ hξ₁
    have hg_le : ∀ a : ℕ, 0 ≤ g a ∧ g a ≤ B := fun a => by
      dsimp only [g]
      split_ifs
      · exact ⟨mul_nonneg (by linarith) hB0, mul_le_of_le_one_left hB0 (by linarith)⟩
      · exact ⟨mul_nonneg (by linarith) hB0, mul_le_of_le_one_left hB0 (by linarith)⟩
      · exact ⟨hB0, le_rfl⟩
    have hsumm_g := summable_geomBiased hρ0 hρ1
    have hsumm_lhs : Summable (fun a : ℕ => geomBiased ρ a *
        FBiased q ρ (m' - 1) (shiftFreqQ q (m' - 1) (by omega) ξ (a + 1))) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (FBiased_nonneg q ρ _ _))
        (fun a => mul_le_of_le_one_right (geomBiased_nonneg hρ0 hρ1 a) (FBiased_le_one hρ0 hρ1 _ _))
        hsumm_g
    have hsumm_rhs : Summable (fun a : ℕ => geomBiased ρ a * g a) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (hg_le a).1)
        (fun a => mul_le_mul_of_nonneg_left (hg_le a).2 (geomBiased_nonneg hρ0 hρ1 a))
        (hsumm_g.mul_right B)
    have hsum_g : ∑' a : ℕ, geomBiased ρ a * g a = (1 - ρ * ηQ q ρ) * B := by
      have hrew : (fun a : ℕ => geomBiased ρ a * g a) =
          fun a => geomBiased ρ a * B -
            ((if a < K then geomBiased ρ a * (ρ * ηQ q ρ * B) else 0) +
             (if a = K then geomBiased ρ a * (ηQ q ρ * B) else 0)) := by
        ext a; dsimp only [g]
        by_cases h1 : a < K
        · have hne : a ≠ K := by omega
          rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right hne]; ring
        · by_cases h2 : a = K
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; ring
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; ring
      have hs1 : Summable (fun a : ℕ => if a < K then geomBiased ρ a * (ρ * ηQ q ρ * B) else 0) :=
        summable_of_ne_finset_zero (s := Finset.range K)
          (fun a ha => ite_eq_right (by simpa [Finset.mem_range] using ha))
      have hs2 : Summable (fun a : ℕ => if a = K then geomBiased ρ a * (ηQ q ρ * B) else 0) :=
        summable_of_ne_finset_zero (s := {K})
          (fun a ha => ite_eq_right (by simpa using ha))
      rw [hrew, (hsumm_g.mul_right B).tsum_sub (hs1.add hs2), hs1.tsum_add hs2,
        tsum_mul_right, tsum_geomBiased hρ0 hρ1, one_mul,
        tsum_eq_sum (s := Finset.range K) (fun a ha => ite_eq_right (by simpa [Finset.mem_range] using ha)),
        tsum_eq_sum (s := {K}) (fun a ha => ite_eq_right (by simpa using ha))]
      have hrange : ∑ a ∈ Finset.range K, (if a < K then geomBiased ρ a * (ρ * ηQ q ρ * B) else 0) =
          (1 - (1 - ρ) ^ K) * (ρ * ηQ q ρ * B) := by
        have hcongr : ∑ a ∈ Finset.range K, (if a < K then geomBiased ρ a * (ρ * ηQ q ρ * B) else 0) =
            (∑ a ∈ Finset.range K, geomBiased ρ a) * (ρ * ηQ q ρ * B) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha => by rw [ite_eq_left (Finset.mem_range.mp ha)]
        rw [hcongr]
        have hgeom : ∑ a ∈ Finset.range K, geomBiased ρ a = 1 - (1 - ρ) ^ K := by
          have hpull : ∑ a ∈ Finset.range K, geomBiased ρ a =
              ρ * ∑ a ∈ Finset.range K, (1 - ρ) ^ a := by
            rw [Finset.mul_sum]; rfl
          rw [hpull, geom_sum_eq (by linarith : 1 - ρ ≠ 1)]
          have hne : -ρ ≠ 0 := by linarith
          field_simp [hne]; ring
        rw [hgeom]
      rw [hrange]
      simp only [Finset.sum_singleton, ↓reduceIte]
      unfold geomBiased; ring
    calc FBiased q ρ m' ξ
        ≤ ∑' a : ℕ, geomBiased ρ a *
            FBiased q ρ (m' - 1) (shiftFreqQ q (m' - 1) (by omega) ξ (a + 1)) := hstep1
      _ ≤ ∑' a : ℕ, geomBiased ρ a * g a :=
          Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hbranch a) (geomBiased_nonneg hρ0 hρ1 a))
            hsumm_lhs hsumm_rhs
      _ = (1 - ρ * ηQ q ρ) * B := hsum_g

/-! ## Section 3: Universal Odd-`q` 2-Adic Order, Adelic Partial Fraction, & Fresh 3-Bit Average -/

/-- Exact 2-adic valuation `v₀(q) = v₂(q^2 - 1)` for odd integers `q ≥ 3`. -/
noncomputable def v0 (q : ℕ) : ℕ :=
  multiplicity 2 (q ^ 2 - 1)

lemma v0_ge_three {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) : 3 ≤ v0 q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold v0
  have hqsq : 9 ≤ q ^ 2 := by nlinarith
  have hne : q ^ 2 - 1 ≠ 0 := by omega
  rw [← multiplicity_dvd_iff_le hne]
  obtain ⟨k, rfl⟩ := hq
  have hsq : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by
    have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    omega
  rw [hsq]
  have heven : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (t + t + 1), by ring⟩
    · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
  obtain ⟨t, ht⟩ := heven
  exact ⟨t, by rw [ht]; ring⟩

lemma odd_q_sq_eq_one_add_odd_mul_v0 {q : ℕ} (_hq : Odd q) (hq3 : 3 ≤ q) :
    ∃ c : ℕ, c % 2 = 1 ∧ q ^ 2 = 1 + c * 2 ^ v0 q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hqsq : 9 ≤ q ^ 2 := by nlinarith
  have hne : q ^ 2 - 1 ≠ 0 := by omega
  have hdvd : 2 ^ v0 q ∣ q ^ 2 - 1 := (multiplicity_dvd_iff_le hne).mpr le_rfl
  obtain ⟨c, hc⟩ := hdvd
  have hc_odd : c % 2 = 1 := by
    by_contra he
    have h2c : 2 ∣ c := by omega
    obtain ⟨t, rfl⟩ := h2c
    have hdvd1 : 2 ^ (v0 q + 1) ∣ q ^ 2 - 1 := ⟨t, by rw [hc, pow_succ]; ring⟩
    have hle := (multiplicity_dvd_iff_le hne).mp hdvd1
    unfold v0 at hle
    omega
  refine ⟨c, hc_odd, ?_⟩
  have h2 : q ^ 2 - 1 = c * 2 ^ v0 q := by rw [hc, mul_comm]
  omega

lemma odd_q_not_dvd_two_pow_v0 {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    ¬ 2 ^ v0 q ∣ q - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hdvd
  have h2_qp1 : 2 ∣ q + 1 := by obtain ⟨k, rfl⟩ := hq; exact ⟨k + 1, by ring⟩
  have hprod : 2 ^ (v0 q + 1) ∣ (q - 1) * (q + 1) := by
    rw [pow_succ]
    exact mul_dvd_mul hdvd h2_qp1
  have hqsq : 9 ≤ q ^ 2 := by nlinarith
  have hdiff : (q - 1) * (q + 1) = q ^ 2 - 1 := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by omega]; ring
  rw [hdiff] at hprod
  have hne : q ^ 2 - 1 ≠ 0 := by omega
  have hle := (multiplicity_dvd_iff_le hne).mp hprod
  unfold v0 at hle
  omega

/-- Universal LTE for EVERY odd `q ≥ 3`: for all `k ≥ 1`, `q^(2^k) = 1 + c * 2^(v0 q + k - 1)` with `c` odd. -/
lemma odd_q_pow_two_pow_lte {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    ∀ k : ℕ, 1 ≤ k → ∃ c : ℕ, c % 2 = 1 ∧ q ^ (2 ^ k) = 1 + c * 2 ^ (v0 q + k - 1) := by
  have hv0 : 3 ≤ v0 q := v0_ge_three hq hq3
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    simpa using odd_q_sq_eq_one_add_odd_mul_v0 hq hq3
  | succ k hk ih =>
    obtain ⟨c, hc, hpow⟩ := ih
    refine ⟨c + c ^ 2 * 2 ^ (v0 q + k - 2), ?_, ?_⟩
    · have h2 : 2 ^ (v0 q + k - 2) % 2 = 0 := by
        have : v0 q + k - 2 = (v0 q + k - 3) + 1 := by omega
        rw [this, pow_succ]; omega
      rw [Nat.add_mod, Nat.mul_mod, h2, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod, hc]
    · have hsq : q ^ (2 ^ (k + 1)) = (q ^ (2 ^ k)) ^ 2 := by rw [← pow_mul, pow_succ]
      rw [hsq, hpow]
      have h2mul : 2 * 2 ^ (v0 q + k - 1) = 2 ^ (v0 q + (k + 1) - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hexp : (2 ^ (v0 q + k - 1)) ^ 2 = 2 ^ (v0 q + k - 2) * 2 ^ (v0 q + (k + 1) - 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      calc (1 + c * 2 ^ (v0 q + k - 1)) ^ 2
          = 1 + c * (2 * 2 ^ (v0 q + k - 1)) + c ^ 2 * (2 ^ (v0 q + k - 1)) ^ 2 := by ring
        _ = 1 + c * 2 ^ (v0 q + (k + 1) - 1) +
            c ^ 2 * (2 ^ (v0 q + k - 2) * 2 ^ (v0 q + (k + 1) - 1)) := by rw [h2mul, hexp]
        _ = 1 + (c + c ^ 2 * 2 ^ (v0 q + k - 2)) * 2 ^ (v0 q + (k + 1) - 1) := by ring

lemma powQ_mod_two_pow_period {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {E : ℕ} (hE : v0 q ≤ E) :
    (q : ZMod (2 ^ E)) ^ (2 ^ (E - v0 q + 1)) = 1 := by
  have hv0 := v0_ge_three hq hq3
  obtain ⟨c, _, hpow⟩ := odd_q_pow_two_pow_lte hq hq3 (E - v0 q + 1) (by omega)
  have heq : v0 q + (E - v0 q + 1) - 1 = E := by omega
  rw [heq] at hpow
  have hcast := congrArg (fun n : ℕ => (n : ZMod (2 ^ E))) hpow
  push_cast at hcast
  have h20 : (2 : ZMod (2 ^ E)) ^ E = 0 := by
    calc (2 : ZMod (2 ^ E)) ^ E = ((2 ^ E : ℕ) : ZMod (2 ^ E)) := by push_cast; rfl
      _ = 0 := ZMod.natCast_self (2 ^ E)
  rw [h20, mul_zero, add_zero] at hcast
  exact hcast

lemma powQ_mod_two_pow_half_ne_one {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {E : ℕ} (hE : v0 q ≤ E) :
    (q : ZMod (2 ^ E)) ^ (2 ^ (E - v0 q)) ≠ 1 := by
  have hv0 := v0_ge_three hq hq3
  by_cases hEq : E = v0 q
  · subst hEq
    simp only [Nat.sub_self, pow_zero, pow_one]
    intro h1
    have h0 : ((q - 1 : ℕ) : ZMod (2 ^ v0 q)) = 0 := by
      have hcast : ((q - 1 : ℕ) : ZMod (2 ^ v0 q)) + ((1 : ℕ) : ZMod (2 ^ v0 q)) =
          (q : ZMod (2 ^ v0 q)) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ q)]
      rw [Nat.cast_one, h1] at hcast
      exact add_right_cancel (hcast.trans (zero_add (1 : ZMod (2 ^ v0 q))).symm)
    exact odd_q_not_dvd_two_pow_v0 hq hq3 ((ZMod.natCast_eq_zero_iff (q - 1) (2 ^ v0 q)).mp h0)
  · obtain ⟨c, hc, hpow⟩ := odd_q_pow_two_pow_lte hq hq3 (E - v0 q) (by omega)
    have heq : v0 q + (E - v0 q) - 1 = E - 1 := by omega
    rw [heq] at hpow
    intro h1
    have hmod : q ^ (2 ^ (E - v0 q)) % 2 ^ E = 1 % 2 ^ E := by
      have hcast1 : ((q ^ (2 ^ (E - v0 q)) : ℕ) : ZMod (2 ^ E)) = ((1 : ℕ) : ZMod (2 ^ E)) := by
        simpa using h1
      have := congrArg ZMod.val hcast1
      rwa [ZMod.val_natCast, ZMod.val_natCast] at this
    rw [hpow] at hmod
    have h2lt : 1 < 2 ^ E := one_lt_pow₀ (by norm_num) (by omega)
    rw [Nat.mod_eq_of_lt h2lt] at hmod
    have hdvd : 2 ^ E ∣ c * 2 ^ (E - 1) := by
      have hmod0 : (c * 2 ^ (E - 1)) % 2 ^ E = 0 := by
        set r := (c * 2 ^ (E - 1)) % 2 ^ E
        have hr_lt : r < 2 ^ E := Nat.mod_lt _ (by positivity)
        have hadd := Nat.add_mod 1 (c * 2 ^ (E - 1)) (2 ^ E)
        rw [hmod, Nat.mod_eq_of_lt h2lt] at hadd
        change 1 = (1 + r) % 2 ^ E at hadd
        by_cases hfull : 1 + r = 2 ^ E
        · rw [hfull, Nat.mod_self] at hadd; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hadd; omega
      exact Nat.dvd_of_mod_eq_zero hmod0
    have h2E : 2 ^ E = 2 * 2 ^ (E - 1) := by
      have : E = (E - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [h2E] at hdvd
    have h2c : 2 ∣ c := by
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨t, ?_⟩
      have hpos : 0 < 2 ^ (E - 1) := by positivity
      have : c * 2 ^ (E - 1) = (2 * t) * 2 ^ (E - 1) := by linarith
      exact Nat.eq_of_mul_eq_mul_right hpos this
    omega

/-- **Part 1, Lemma 3A (`lemma_universal_odd_q_order_two_pow`):**
For EVERY odd integer `q ≥ 3`, `v₀(q) := multiplicity 2 (q^2 - 1) ≥ 3` and
`orderOf (ZMod.unitOfCoprime q ...) = 2^(E - v₀(q) + 1)` for every `E ≥ v₀(q)`. -/
theorem lemma_universal_odd_q_order_two_pow {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    3 ≤ v0 q ∧
    ∀ E : ℕ, v0 q ≤ E →
      orderOf (ZMod.unitOfCoprime q ((Nat.coprime_two_right.mpr hq).pow_right E)) =
        2 ^ (E - v0 q + 1) := by
  refine ⟨v0_ge_three hq hq3, fun E hE => ?_⟩
  let uq : (ZMod (2 ^ E))ˣ := ZMod.unitOfCoprime q ((Nat.coprime_two_right.mpr hq).pow_right E)
  have huq_val : (uq : ZMod (2 ^ E)) = q := rfl
  have hord_dvd : orderOf uq ∣ 2 ^ (E - v0 q + 1) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    ext
    simpa [Units.val_pow_eq_pow_val, huq_val] using powQ_mod_two_pow_period hq hq3 hE
  have hord_not_dvd : ¬ orderOf uq ∣ 2 ^ (E - v0 q) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    intro h
    apply powQ_mod_two_pow_half_ne_one hq hq3 hE
    have := congrArg Units.val h
    simpa [Units.val_pow_eq_pow_val, huq_val] using this
  obtain ⟨k, hk_le, hord_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hk_eq : k = E - v0 q + 1 := by
    by_contra hne
    have : k ≤ E - v0 q := by omega
    exact hord_not_dvd (hord_eq ▸ Nat.pow_dvd_pow 2 this)
  rw [hord_eq, hk_eq]

lemma powQ_mod_two_pow_inj {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {E : ℕ} (hE : v0 q ≤ E) :
    Set.InjOn (fun j : ℕ => (q : ZMod (2 ^ E)) ^ j) (Finset.range (2 ^ (E - v0 q + 1)) : Set ℕ) := by
  let uq : (ZMod (2 ^ E))ˣ := ZMod.unitOfCoprime q ((Nat.coprime_two_right.mpr hq).pow_right E)
  have huq_val : (uq : ZMod (2 ^ E)) = q := rfl
  have hord : orderOf uq = 2 ^ (E - v0 q + 1) :=
    (lemma_universal_odd_q_order_two_pow hq hq3).2 E hE
  intro j₁ hj₁ j₂ hj₂ heq
  simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
  have hu_eq : uq ^ j₁ = uq ^ j₂ := by
    ext; simpa [Units.val_pow_eq_pow_val, huq_val] using heq
  rcases le_total j₁ j₂ with h12 | h21
  · have hdiff : uq ^ (j₂ - j₁) = 1 := by
      have : uq ^ j₁ * uq ^ (j₂ - j₁) = uq ^ j₁ * 1 := by
        rw [← pow_add, Nat.add_sub_of_le h12, mul_one]; exact hu_eq.symm
      exact mul_left_cancel this
    have hdvd := orderOf_dvd_of_pow_eq_one hdiff
    rw [hord] at hdvd
    by_contra hne
    have := Nat.le_of_dvd (by omega : 0 < j₂ - j₁) hdvd
    omega
  · have hdiff : uq ^ (j₁ - j₂) = 1 := by
      have : uq ^ j₂ * uq ^ (j₁ - j₂) = uq ^ j₂ * 1 := by
        rw [← pow_add, Nat.add_sub_of_le h21, mul_one]; exact hu_eq
      exact mul_left_cancel this
    have hdvd := orderOf_dvd_of_pow_eq_one hdiff
    rw [hord] at hdvd
    by_contra hne
    have := Nat.le_of_dvd (by omega : 0 < j₁ - j₂) hdvd
    omega

/-- Inverse of odd `q` modulo `2^E`. -/
def invQ (q : ℕ) (hq : Odd q) (E : ℕ) : ZMod (2 ^ E) :=
  ((ZMod.unitOfCoprime q ((Nat.coprime_two_right.mpr hq).pow_right E))⁻¹ : (ZMod (2 ^ E))ˣ)

lemma q_mul_invQ {q : ℕ} (hq : Odd q) (E : ℕ) :
    (q : ZMod (2 ^ E)) * invQ q hq E = 1 := by
  unfold invQ
  exact Units.mul_inv (ZMod.unitOfCoprime q ((Nat.coprime_two_right.mpr hq).pow_right E))

lemma pow_q_mul_pow_invQ {q : ℕ} (hq : Odd q) (E k : ℕ) :
    (q : ZMod (2 ^ E)) ^ k * invQ q hq E ^ k = 1 := by
  rw [← mul_pow, q_mul_invQ hq E, one_pow]

lemma cast_invQ_two {q : ℕ} (hq : Odd q) {E E_max : ℕ} (h : E ≤ E_max) :
    ZMod.castHom (Nat.pow_dvd_pow 2 h) (ZMod (2 ^ E)) (invQ q hq E_max) = invQ q hq E := by
  let π : ZMod (2 ^ E_max) →+* ZMod (2 ^ E) := ZMod.castHom (Nat.pow_dvd_pow 2 h) (ZMod (2 ^ E))
  have h1 : (q : ZMod (2 ^ E)) * π (invQ q hq E_max) = 1 := by
    have := congrArg π (q_mul_invQ hq E_max)
    simpa [map_mul, map_natCast, map_one] using this
  have h2 := congrArg (fun z => invQ q hq E * z) h1
  have hc : invQ q hq E * (q : ZMod (2 ^ E)) = 1 := by rw [mul_comm, q_mul_invQ hq]
  calc π (invQ q hq E_max) = 1 * π (invQ q hq E_max) := (one_mul _).symm
    _ = (invQ q hq E * q) * π (invQ q hq E_max) := by rw [hc]
    _ = invQ q hq E * (q * π (invQ q hq E_max)) := by ring
    _ = invQ q hq E * 1 := h2
    _ = invQ q hq E := mul_one _

/-- Universal exact adelic partial-fraction identity for every odd `q ≥ 3`:
`q_Q / q^N + q_2 / 2^E ≡ w / (2^E * q^N) (mod 1)`. -/
theorem adelic_partial_fraction_odd_q {q : ℕ} [NeZero q] (hq : Odd q) (N E : ℕ) (w : ℤ) :
    let qQ : ZMod (q ^ N) := (w : ZMod (q ^ N)) * invTwo (q ^ N) ^ E
    let q2 : ZMod (2 ^ E) := (w : ZMod (2 ^ E)) * invQ q hq E ^ N
    ∃ z : ℤ, (qQ.val : ℝ) / (q : ℝ) ^ N + (q2.val : ℝ) / (2 : ℝ) ^ E =
      (w : ℝ) / ((2 : ℝ) ^ E * (q : ℝ) ^ N) + (z : ℝ) := by
  intro qQ q2
  have hcop : Nat.Coprime (2 ^ E) (q ^ N) :=
    ((Nat.coprime_two_left.mpr hq).pow_left E).pow_right N
  have hdvdq : ((q ^ N : ℕ) : ℤ) ∣
      ((2 ^ E : ℕ) : ℤ) * (qQ.val : ℤ) + ((q ^ N : ℕ) : ℤ) * (q2.val : ℤ) - w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hq0 : ((q : ZMod (q ^ N)) ^ N) = 0 := by exact_mod_cast ZMod.natCast_self (q ^ N)
    rw [hq0, zero_mul, add_zero, ZMod.natCast_zmod_val]
    dsimp only [qQ]
    calc (2 : ZMod (q ^ N)) ^ E * ((w : ZMod (q ^ N)) * invTwo (q ^ N) ^ E) - (w : ZMod (q ^ N))
        = ((2 : ZMod (q ^ N)) ^ E * invTwo (q ^ N) ^ E) * (w : ZMod (q ^ N)) - (w : ZMod (q ^ N)) := by ring
      _ = 1 * (w : ZMod (q ^ N)) - (w : ZMod (q ^ N)) := by rw [pow_two_mul_pow_invTwo_qpow hq]
      _ = 0 := by ring
  have hdvd2 : ((2 ^ E : ℕ) : ℤ) ∣
      ((2 ^ E : ℕ) : ℤ) * (qQ.val : ℤ) + ((q ^ N : ℕ) : ℤ) * (q2.val : ℤ) - w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h20 : (2 : ZMod (2 ^ E)) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ E)
    rw [h20, zero_mul, zero_add, ZMod.natCast_zmod_val]
    dsimp only [q2]
    calc (q : ZMod (2 ^ E)) ^ N * ((w : ZMod (2 ^ E)) * invQ q hq E ^ N) - (w : ZMod (2 ^ E))
        = ((q : ZMod (2 ^ E)) ^ N * invQ q hq E ^ N) * (w : ZMod (2 ^ E)) - (w : ZMod (2 ^ E)) := by ring
      _ = 1 * (w : ZMod (2 ^ E)) - (w : ZMod (2 ^ E)) := by rw [pow_q_mul_pow_invQ hq]
      _ = 0 := by ring
  have hdvd : ((2 ^ E * q ^ N : ℕ) : ℤ) ∣
      ((2 ^ E : ℕ) : ℤ) * (qQ.val : ℤ) + ((q ^ N : ℕ) : ℤ) * (q2.val : ℤ) - w := by
    rw [Nat.cast_mul]
    exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hcop) hdvd2 hdvdq
  obtain ⟨z, hz⟩ := hdvd
  refine ⟨z, ?_⟩
  have hreal : (2 : ℝ) ^ E * (qQ.val : ℝ) + (q : ℝ) ^ N * (q2.val : ℝ) - (w : ℝ) =
      ((2 : ℝ) ^ E * (q : ℝ) ^ N) * (z : ℝ) := by
    have := congrArg (fun t : ℤ => (t : ℝ)) hz
    push_cast at this; exact this
  have h2ne : (2 : ℝ) ^ E ≠ 0 := by positivity
  have hqne : (q : ℝ) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr (NeZero.ne q))
  field_simp [h2ne, hqne]
  linarith

/-- Exact universal 2-coset bijection modulo `2^E` (`E ≥ v₀(q)`):
`j ↦ q^j * w₀` visits `{r₁ + 2^{v₀} t, r₂ + 2^{v₀} t}` (`t < 2^{E - v₀}`) once each. -/
theorem powQ_mul_odd_sum {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {E : ℕ} (hE : v0 q ≤ E)
    (w₀ : ZMod (2 ^ E)) (hw₀ : w₀.val % 2 = 1) (f : ZMod (2 ^ E) → ℝ) :
    ∑ j ∈ Finset.range (2 ^ (E - v0 q + 1)), f ((q : ZMod (2 ^ E)) ^ j * w₀) =
      ∑ t ∈ Finset.range (2 ^ (E - v0 q)),
        (f (((w₀.val % 2 ^ v0 q + 2 ^ v0 q * t : ℕ) : ZMod (2 ^ E))) +
         f ((((q * w₀.val) % 2 ^ v0 q + 2 ^ v0 q * t : ℕ) : ZMod (2 ^ E)))) := by
  have hv0 := v0_ge_three hq hq3
  set V : ℕ := 2 ^ v0 q
  have hVpos : 0 < V := by dsimp only [V]; positivity
  have hVdvd : V ∣ 2 ^ E := Nat.pow_dvd_pow 2 hE
  have hVpow : V * 2 ^ (E - v0 q) = 2 ^ E := by
    dsimp only [V]; rw [← pow_add, Nat.add_sub_of_le hE]
  have h2pow : 2 * 2 ^ (E - v0 q) = 2 ^ (E - v0 q + 1) := by rw [← pow_succ']
  set r₁ : ℕ := w₀.val % V
  set r₂ : ℕ := (q * w₀.val) % V
  have hr_ne : r₁ ≠ r₂ := by
    intro heq
    have hmod : (q * w₀.val) % V = w₀.val % V := heq.symm
    have hdvd : V ∣ (q - 1) * w₀.val := by
      have hsub : (q - 1) * w₀.val + w₀.val = q * w₀.val := by
        calc (q - 1) * w₀.val + w₀.val = (q - 1 + 1) * w₀.val := by ring
          _ = q * w₀.val := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
      have hcast : (((q - 1) * w₀.val : ℕ) : ZMod V) = 0 := by
        have h1 : (((q - 1) * w₀.val + w₀.val : ℕ) : ZMod V) = (w₀.val : ZMod V) := by
          rw [hsub]
          have h2 : ((q * w₀.val : ℕ) : ZMod V).val = (w₀.val : ZMod V).val := by
            rw [ZMod.val_natCast, ZMod.val_natCast]; exact hmod
          exact ZMod.val_injective V h2
        push_cast at h1
        rw [Nat.cast_mul]
        exact add_right_cancel (h1.trans (zero_add (w₀.val : ZMod V)).symm)
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hcop : Nat.Coprime V w₀.val :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hw₀)).pow_left (v0 q)
    exact odd_q_not_dvd_two_pow_v0 hq hq3 (hcop.dvd_of_dvd_mul_right hdvd)
  let S : Finset (ZMod (2 ^ E)) :=
    Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % V = r₁ ∨ z.val % V = r₂)
  let g : ℕ → ZMod (2 ^ E) := fun j => (q : ZMod (2 ^ E)) ^ j * w₀
  have huw : IsUnit w₀ := by
    rw [← ZMod.natCast_zmod_val w₀, ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hw₀)).pow_right E
  have hg_inj : Set.InjOn g (Finset.range (2 ^ (E - v0 q + 1)) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    dsimp only [g] at heq
    exact powQ_mod_two_pow_inj hq hq3 hE hj₁ hj₂ (huw.mul_right_cancel heq)
  have hqpowV : ∀ n : ℕ, q ^ n % V = 1 ∨ q ^ n % V = q % V := by
    have hq2V : q ^ 2 % V = 1 := by
      obtain ⟨c, _, hsq⟩ := odd_q_sq_eq_one_add_odd_mul_v0 hq hq3
      rw [hsq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))]
    intro n
    induction n with
    | zero => left; exact Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h
      · right; rw [h, one_mul, Nat.mod_mod]
      · left
        have : (q % V * (q % V)) % V = (q * q) % V := by rw [← Nat.mul_mod]
        rw [h, this, ← sq, hq2V]
  have hg_maps : ∀ j ∈ Finset.range (2 ^ (E - v0 q + 1)), g j ∈ S := by
    intro j _
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hvalV : (g j).val % V = (q ^ j * w₀.val) % V := by
      have h1 : g j = ((q ^ j * w₀.val : ℕ) : ZMod (2 ^ E)) := by
        dsimp only [g]; push_cast; rw [ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hVdvd]
    rw [hvalV]
    rcases hqpowV j with h | h
    · left; rw [Nat.mul_mod, h, one_mul, Nat.mod_mod]
    · right
      dsimp only [r₂]
      rw [Nat.mul_mod, h, ← Nat.mul_mod]
  let φ₁ : ℕ → ZMod (2 ^ E) := fun t => ((r₁ + V * t : ℕ) : ZMod (2 ^ E))
  let φ₂ : ℕ → ZMod (2 ^ E) := fun t => ((r₂ + V * t : ℕ) : ZMod (2 ^ E))
  have hφ_lt : ∀ r < V, ∀ t < 2 ^ (E - v0 q), r + V * t < 2 ^ E := fun r hr t ht => by
    nlinarith
  have hr₁_lt : r₁ < V := Nat.mod_lt _ hVpos
  have hr₂_lt : r₂ < V := Nat.mod_lt _ hVpos
  have hφ₁_inj : Set.InjOn φ₁ (Finset.range (2 ^ (E - v0 q)) : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.coe_range, Set.mem_Iio] at ht₁ ht₂
    have := congrArg ZMod.val heq
    dsimp only [φ₁] at this
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hφ_lt r₁ hr₁_lt t₁ ht₁),
      Nat.mod_eq_of_lt (hφ_lt r₁ hr₁_lt t₂ ht₂)] at this
    have : V * t₁ = V * t₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hVpos this
  have hφ₂_inj : Set.InjOn φ₂ (Finset.range (2 ^ (E - v0 q)) : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.coe_range, Set.mem_Iio] at ht₁ ht₂
    have := congrArg ZMod.val heq
    dsimp only [φ₂] at this
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hφ_lt r₂ hr₂_lt t₁ ht₁),
      Nat.mod_eq_of_lt (hφ_lt r₂ hr₂_lt t₂ ht₂)] at this
    have : V * t₁ = V * t₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hVpos this
  have hS_eq_union : S =
      (Finset.range (2 ^ (E - v0 q))).image φ₁ ∪ (Finset.range (2 ^ (E - v0 q))).image φ₂ := by
    ext z
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      set t := z.val / V
      have ht_lt : t < 2 ^ (E - v0 q) := by
        have hz : z.val < V * 2 ^ (E - v0 q) := by rw [hVpow]; exact ZMod.val_lt z
        exact Nat.div_lt_of_lt_mul hz
      rcases h with h1 | h2
      · left; refine ⟨t, ht_lt, ?_⟩
        dsimp only [φ₁]
        have heq : r₁ + V * t = z.val := by rw [← h1]; exact Nat.mod_add_div z.val V
        rw [heq, ZMod.natCast_zmod_val]
      · right; refine ⟨t, ht_lt, ?_⟩
        dsimp only [φ₂]
        have heq : r₂ + V * t = z.val := by rw [← h2]; exact Nat.mod_add_div z.val V
        rw [heq, ZMod.natCast_zmod_val]
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · left; dsimp only [φ₁]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hφ_lt r₁ hr₁_lt t ht), Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hr₁_lt]
      · right; dsimp only [φ₂]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hφ_lt r₂ hr₂_lt t ht), Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hr₂_lt]
  have hdisj : Disjoint ((Finset.range (2 ^ (E - v0 q))).image φ₁)
      ((Finset.range (2 ^ (E - v0 q))).image φ₂) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.mp hz2
    rw [Finset.mem_range] at ht₁ ht₂
    have hval := congrArg (fun x : ZMod (2 ^ E) => x.val % V) heq
    dsimp only [φ₁, φ₂] at hval
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hφ_lt r₂ hr₂_lt t₂ ht₂),
      Nat.mod_eq_of_lt (hφ_lt r₁ hr₁_lt t₁ ht₁), Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₂_lt, Nat.mod_eq_of_lt hr₁_lt] at hval
    exact hr_ne hval.symm
  have hcard_S : S.card = 2 ^ (E - v0 q + 1) := by
    rw [hS_eq_union, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hφ₁_inj, Finset.card_image_of_injOn hφ₂_inj,
      Finset.card_range, ← two_mul, h2pow]
  have himg_eq : (Finset.range (2 ^ (E - v0 q + 1))).image g = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      exact hg_maps j hj
    · rw [Finset.card_image_of_injOn hg_inj, Finset.card_range, hcard_S]
  calc ∑ j ∈ Finset.range (2 ^ (E - v0 q + 1)), f (g j)
      = ∑ z ∈ (Finset.range (2 ^ (E - v0 q + 1))).image g, f z :=
        (Finset.sum_image (fun a ha b hb h => hg_inj ha hb h)).symm
    _ = ∑ z ∈ S, f z := by rw [himg_eq]
    _ = ∑ z ∈ (Finset.range (2 ^ (E - v0 q))).image φ₁, f z +
        ∑ z ∈ (Finset.range (2 ^ (E - v0 q))).image φ₂, f z := by
        rw [hS_eq_union, Finset.sum_union hdisj]
    _ = ∑ t ∈ Finset.range (2 ^ (E - v0 q)), f (φ₁ t) +
        ∑ t ∈ Finset.range (2 ^ (E - v0 q)), f (φ₂ t) := by
        rw [Finset.sum_image (fun a ha b hb h => hφ₁_inj ha hb h),
            Finset.sum_image (fun a ha b hb h => hφ₂_inj ha hb h)]
    _ = ∑ t ∈ Finset.range (2 ^ (E - v0 q)), (f (φ₁ t) + f (φ₂ t)) :=
        (Finset.sum_add_distrib).symm

/-- Top-3-bit non-extremality predicate on `(c * (r + 2^v₀ * t)) mod 2^E`. -/
def goodTop3V (v₀ E c r t : ℕ) : Prop :=
  let d := ((c * (r + 2 ^ v₀ * t)) % 2 ^ E) / 2 ^ (E - 3)
  1 ≤ d ∧ d ≤ 6

/-- **Universal Fresh-3-Bit Product Average for arbitrary `v₀ ≥ 3` and `δ : ℝ`:**
For any `s` blocks with `v₀ + 6 ≤ E t ≤ E_max`, `E t₁ + 4 ≤ E t₂`, and `c t % 8 = 1`,
averaging `∏ t, (if goodTop3V then 1 - 4δ else 1)` over `t < 2^(E_max - v₀)` equals `(1 - 3δ)^s`. -/
theorem fresh_3bit_prod_avg_v0 (v₀ : ℕ) (hv₀ : 3 ≤ v₀) (δ : ℝ) :
    ∀ s : ℕ, ∀ (E c : Fin s → ℕ) (E_max r : ℕ),
      (v₀ ≤ E_max) →
      (∀ t : Fin s, v₀ + 6 ≤ E t ∧ E t ≤ E_max) →
      (∀ t₁ t₂ : Fin s, t₁ < t₂ → E t₁ + 4 ≤ E t₂) →
      (∀ t : Fin s, c t % 8 = 1) →
      ∑ t ∈ Finset.range (2 ^ (E_max - v₀)),
        ∏ i : Fin s, (if goodTop3V v₀ (E i) (c i) r t then 1 - 4 * δ else 1) =
        (2 : ℝ) ^ (E_max - v₀) * (1 - 3 * δ) ^ s := by
  intro s
  induction s with
  | zero => intro E c E_max r _ _ _ _; simp
  | succ s ih =>
    intro E c E_max r _ hEbnd hEgap hc
    set El : ℕ := E (Fin.last s)
    set cl : ℕ := c (Fin.last s)
    have hEl_lo : v₀ + 6 ≤ El := (hEbnd (Fin.last s)).1
    have hEl_le : El ≤ E_max := (hEbnd (Fin.last s)).2
    have hcl : cl % 8 = 1 := hc (Fin.last s)
    let idx := ((Finset.range (2 ^ (El - v₀ - 3))) ×ˢ (Finset.range 8)) ×ˢ (Finset.range (2 ^ (E_max - El)))
    let pack : (ℕ × ℕ) × ℕ → ℕ := fun p => p.1.1 + 2 ^ (El - v₀ - 3) * p.1.2 + 2 ^ (El - v₀) * p.2
    have hpow_split : 2 ^ (El - v₀ - 3) * 8 = 2 ^ (El - v₀) := by
      rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, show El - v₀ - 3 + 3 = El - v₀ by omega]
    have hpow_tot : 2 ^ (El - v₀) * 2 ^ (E_max - El) = 2 ^ (E_max - v₀) := by
      rw [← pow_add, show El - v₀ + (E_max - El) = E_max - v₀ by omega]
    have hpack_bij : Finset.sum (Finset.range (2 ^ (E_max - v₀)))
        (fun t => ∏ i : Fin (s + 1), (if goodTop3V v₀ (E i) (c i) r t then 1 - 4 * δ else 1)) =
        Finset.sum idx (fun p => ∏ i : Fin (s + 1), (if goodTop3V v₀ (E i) (c i) r (pack p) then 1 - 4 * δ else 1)) := by
      symm
      refine Finset.sum_bij (fun p _ => pack p) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨⟨tl, d⟩, th⟩ hp
        simp only [idx, Finset.mem_product, Finset.mem_range] at hp
        rw [Finset.mem_range]; dsimp only [pack]
        have h1 : tl + 2 ^ (El - v₀ - 3) * d < 2 ^ (El - v₀) := by nlinarith
        nlinarith
      · intro ⟨⟨tl₁, d₁⟩, th₁⟩ hp₁ ⟨⟨tl₂, d₂⟩, th₂⟩ hp₂ heq
        simp only [idx, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        dsimp only [pack] at heq
        have h1 : tl₁ + 2 ^ (El - v₀ - 3) * d₁ < 2 ^ (El - v₀) := by nlinarith
        have h2 : tl₂ + 2 ^ (El - v₀ - 3) * d₂ < 2 ^ (El - v₀) := by nlinarith
        have hth : th₁ = th₂ := by
          have := congrArg (· / 2 ^ (El - v₀)) heq
          have hd1 : (tl₁ + 2 ^ (El - v₀ - 3) * d₁ + 2 ^ (El - v₀) * th₁) / 2 ^ (El - v₀) = th₁ := by
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h1, zero_add]
          have hd2 : (tl₂ + 2 ^ (El - v₀ - 3) * d₂ + 2 ^ (El - v₀) * th₂) / 2 ^ (El - v₀) = th₂ := by
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h2, zero_add]
          omega
        have hrem : tl₁ + 2 ^ (El - v₀ - 3) * d₁ = tl₂ + 2 ^ (El - v₀ - 3) * d₂ := by nlinarith
        have hd : d₁ = d₂ := by
          have := congrArg (· / 2 ^ (El - v₀ - 3)) hrem
          have hd1 : (tl₁ + 2 ^ (El - v₀ - 3) * d₁) / 2 ^ (El - v₀ - 3) = d₁ := by
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hp₁.1.1, zero_add]
          have hd2 : (tl₂ + 2 ^ (El - v₀ - 3) * d₂) / 2 ^ (El - v₀ - 3) = d₂ := by
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hp₂.1.1, zero_add]
          omega
        have htl : tl₁ = tl₂ := by nlinarith
        subst hth; subst hd; subst htl; rfl
      · intro t ht
        rw [Finset.mem_range] at ht
        set th := t / 2 ^ (El - v₀)
        set rem := t % 2 ^ (El - v₀)
        set d := rem / 2 ^ (El - v₀ - 3)
        set tl := rem % 2 ^ (El - v₀ - 3)
        refine ⟨((tl, d), th), ?_, ?_⟩
        · simp only [idx, Finset.mem_product, Finset.mem_range]
          refine ⟨⟨Nat.mod_lt _ (by positivity), ?_⟩, ?_⟩
          · have hrem_lt : rem < 2 ^ (El - v₀ - 3) * 8 := by
              rw [hpow_split]; exact Nat.mod_lt _ (by positivity)
            exact Nat.div_lt_of_lt_mul (by linarith)
          · have : t < 2 ^ (El - v₀) * 2 ^ (E_max - El) := by rwa [hpow_tot]
            exact Nat.div_lt_of_lt_mul (by linarith)
        · dsimp only [pack]
          have h1 : tl + 2 ^ (El - v₀ - 3) * d = rem := Nat.mod_add_div rem (2 ^ (El - v₀ - 3))
          have h2 : rem + 2 ^ (El - v₀) * th = t := Nat.mod_add_div t (2 ^ (El - v₀))
          linarith
    rw [hpack_bij]
    have h2v_mid : 2 ^ v₀ * 2 ^ (El - v₀ - 3) = 2 ^ (El - 3) := by
      rw [← pow_add]; congr 1; omega
    have h2v_hi : 2 ^ v₀ * 2 ^ (El - v₀) = 2 ^ El := by
      rw [← pow_add]; congr 1; omega
    have h2El : 2 ^ El = 2 ^ (El - 3) * 8 := by
      rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, show El - 3 + 3 = El by omega]
    have hearly : ∀ i : Fin s, ∀ tl d th : ℕ,
        goodTop3V v₀ (E i.castSucc) (c i.castSucc) r (pack ((tl, d), th)) ↔
        goodTop3V v₀ (E i.castSucc) (c i.castSucc) r tl := by
      intro i tl d th
      have hEi_le : E i.castSucc ≤ El - 3 := by
        have hgap := hEgap i.castSucc (Fin.last s) (Fin.castSucc_lt_last i)
        omega
      have hdvd : 2 ^ (E i.castSucc) ∣ 2 ^ (El - 3) := Nat.pow_dvd_pow 2 hEi_le
      have hmod : (c i.castSucc * (r + 2 ^ v₀ * pack ((tl, d), th))) % 2 ^ (E i.castSucc) =
          (c i.castSucc * (r + 2 ^ v₀ * tl)) % 2 ^ (E i.castSucc) := by
        dsimp only [pack]
        have hmul : 2 ^ v₀ * (tl + 2 ^ (El - v₀ - 3) * d + 2 ^ (El - v₀) * th) =
            2 ^ v₀ * tl + 2 ^ (El - 3) * (d + 8 * th) := by
          calc 2 ^ v₀ * (tl + 2 ^ (El - v₀ - 3) * d + 2 ^ (El - v₀) * th)
              = 2 ^ v₀ * tl + (2 ^ v₀ * 2 ^ (El - v₀ - 3)) * d + (2 ^ v₀ * 2 ^ (El - v₀)) * th := by ring
            _ = 2 ^ v₀ * tl + 2 ^ (El - 3) * d + 2 ^ El * th := by rw [h2v_mid, h2v_hi]
            _ = 2 ^ v₀ * tl + 2 ^ (El - 3) * d + (2 ^ (El - 3) * 8) * th := by rw [h2El]
            _ = 2 ^ v₀ * tl + 2 ^ (El - 3) * (d + 8 * th) := by ring
        rw [hmul, ← add_assoc, mul_add]
        obtain ⟨k, hk⟩ := hdvd
        rw [show c i.castSucc * (2 ^ (El - 3) * (d + 8 * th)) =
            2 ^ (E i.castSucc) * (k * c i.castSucc * (d + 8 * th)) by rw [hk]; ring]
        exact Nat.add_mul_mod_self_left _ _ _
      unfold goodTop3V; rw [hmod]
    have hlast : ∀ tl d th : ℕ, d < 8 →
        (((cl * (r + 2 ^ v₀ * pack ((tl, d), th))) % 2 ^ El) / 2 ^ (El - 3)) =
        (((cl * (r + 2 ^ v₀ * tl)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 := by
      intro tl d th _
      obtain ⟨k, hk⟩ : ∃ k, cl = 1 + 8 * k := ⟨cl / 8, by omega⟩
      have hmod : (cl * (r + 2 ^ v₀ * pack ((tl, d), th))) % 2 ^ El =
          (cl * (r + 2 ^ v₀ * tl) + 2 ^ (El - 3) * d) % 2 ^ El := by
        dsimp only [pack]
        have hcl_d : cl * (2 ^ (El - 3) * d) = 2 ^ (El - 3) * d + 2 ^ El * (k * d) := by
          calc cl * (2 ^ (El - 3) * d)
              = (1 + 8 * k) * (2 ^ (El - 3) * d) := by rw [hk]
            _ = 2 ^ (El - 3) * d + (2 ^ (El - 3) * 8) * (k * d) := by ring
            _ = 2 ^ (El - 3) * d + 2 ^ El * (k * d) := by rw [← h2El]
        have hexp : cl * (r + 2 ^ v₀ * (tl + 2 ^ (El - v₀ - 3) * d + 2 ^ (El - v₀) * th)) =
            (cl * (r + 2 ^ v₀ * tl) + 2 ^ (El - 3) * d) + 2 ^ El * (k * d + cl * th) := by
          calc cl * (r + 2 ^ v₀ * (tl + 2 ^ (El - v₀ - 3) * d + 2 ^ (El - v₀) * th))
              = cl * (r + 2 ^ v₀ * tl) + cl * ((2 ^ v₀ * 2 ^ (El - v₀ - 3)) * d) +
                cl * ((2 ^ v₀ * 2 ^ (El - v₀)) * th) := by ring
            _ = cl * (r + 2 ^ v₀ * tl) + cl * (2 ^ (El - 3) * d) + cl * (2 ^ El * th) := by
                rw [h2v_mid, h2v_hi]
            _ = cl * (r + 2 ^ v₀ * tl) + (2 ^ (El - 3) * d + 2 ^ El * (k * d)) + cl * (2 ^ El * th) := by
                rw [hcl_d]
            _ = _ := by ring
        rw [hexp, Nat.add_mul_mod_self_left]
      rw [hmod]
      set base := cl * (r + 2 ^ v₀ * tl) % 2 ^ El
      have hmod2 : (cl * (r + 2 ^ v₀ * tl) + 2 ^ (El - 3) * d) % 2 ^ El =
          (base + 2 ^ (El - 3) * d) % 2 ^ El := by
        rw [Nat.add_mod]; conv_rhs => rw [Nat.add_mod]
        dsimp only [base]; rw [Nat.mod_mod]
      rw [hmod2]
      set q0 := base / 2 ^ (El - 3)
      set r0 := base % 2 ^ (El - 3)
      have hbase : base = r0 + 2 ^ (El - 3) * q0 := (Nat.mod_add_div base (2 ^ (El - 3))).symm
      have hr0_lt : r0 < 2 ^ (El - 3) := Nat.mod_lt _ (by positivity)
      have hsum_eq : base + 2 ^ (El - 3) * d =
          r0 + 2 ^ (El - 3) * ((q0 + d) % 8) + 2 ^ El * ((q0 + d) / 8) := by
        have hqd := (Nat.mod_add_div (q0 + d) 8).symm
        calc base + 2 ^ (El - 3) * d
            = r0 + 2 ^ (El - 3) * (q0 + d) := by rw [hbase]; ring
          _ = r0 + 2 ^ (El - 3) * ((q0 + d) % 8 + 8 * ((q0 + d) / 8)) := by rw [← hqd]
          _ = r0 + 2 ^ (El - 3) * ((q0 + d) % 8) + (2 ^ (El - 3) * 8) * ((q0 + d) / 8) := by ring
          _ = r0 + 2 ^ (El - 3) * ((q0 + d) % 8) + 2 ^ El * ((q0 + d) / 8) := by rw [← h2El]
      have hsmall : r0 + 2 ^ (El - 3) * ((q0 + d) % 8) < 2 ^ El := by
        have hlt8 : (q0 + d) % 8 < 8 := Nat.mod_lt _ (by decide)
        nlinarith
      rw [hsum_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr0_lt, zero_add]
    have hsum_d : ∀ a : ℕ,
        ∑ d ∈ Finset.range 8, (if 1 ≤ (a + d) % 8 ∧ (a + d) % 8 ≤ 6 then 1 - 4 * δ else 1) =
        8 * (1 - 3 * δ) := by
      intro a
      have hbij : ∑ d ∈ Finset.range 8, (if 1 ≤ (a + d) % 8 ∧ (a + d) % 8 ≤ 6 then 1 - 4 * δ else 1) =
          ∑ x ∈ Finset.range 8, (if 1 ≤ x ∧ x ≤ 6 then 1 - 4 * δ else 1) := by
        refine Finset.sum_bij (fun d _ => (a + d) % 8) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro d _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
        · intro d₁ hd₁ d₂ hd₂ heq
          rw [Finset.mem_range] at hd₁ hd₂; omega
        · intro x hx
          rw [Finset.mem_range] at hx
          refine ⟨(8 + x - a % 8) % 8, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
          omega
      rw [hbij]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num; ring
    have hidx_sum : ∑ p ∈ idx, ∏ i : Fin (s + 1),
        (if goodTop3V v₀ (E i) (c i) r (pack p) then 1 - 4 * δ else 1) =
        (2 : ℝ) ^ (E_max - El) * (8 * (1 - 3 * δ)) *
        ∑ tl ∈ Finset.range (2 ^ (El - v₀ - 3)),
          ∏ i : Fin s, (if goodTop3V v₀ (E i.castSucc) (c i.castSucc) r tl then 1 - 4 * δ else 1) := by
      dsimp only [idx]
      rw [Finset.sum_product, Finset.sum_product]
      have hinner : ∀ tl ∈ Finset.range (2 ^ (El - v₀ - 3)),
          ∑ d ∈ Finset.range 8, ∑ th ∈ Finset.range (2 ^ (E_max - El)),
            ∏ i : Fin (s + 1), (if goodTop3V v₀ (E i) (c i) r (pack ((tl, d), th)) then 1 - 4 * δ else 1) =
          (2 : ℝ) ^ (E_max - El) * (8 * (1 - 3 * δ)) *
            ∏ i : Fin s, (if goodTop3V v₀ (E i.castSucc) (c i.castSucc) r tl then 1 - 4 * δ else 1) := by
        intro tl _
        have hstep1 : ∀ d ∈ Finset.range 8,
            ∑ th ∈ Finset.range (2 ^ (E_max - El)),
              ∏ i : Fin (s + 1), (if goodTop3V v₀ (E i) (c i) r (pack ((tl, d), th)) then 1 - 4 * δ else 1) =
            (2 : ℝ) ^ (E_max - El) *
              ((∏ i : Fin s, (if goodTop3V v₀ (E i.castSucc) (c i.castSucc) r tl then 1 - 4 * δ else 1)) *
               (if 1 ≤ (((cl * (r + 2 ^ v₀ * tl)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 ∧
                       (((cl * (r + 2 ^ v₀ * tl)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 ≤ 6
                then 1 - 4 * δ else 1)) := by
          intro d hd
          have hconst : ∀ th ∈ Finset.range (2 ^ (E_max - El)),
              ∏ i : Fin (s + 1), (if goodTop3V v₀ (E i) (c i) r (pack ((tl, d), th)) then 1 - 4 * δ else 1) =
              (∏ i : Fin s, (if goodTop3V v₀ (E i.castSucc) (c i.castSucc) r tl then 1 - 4 * δ else 1)) *
              (if 1 ≤ (((cl * (r + 2 ^ v₀ * tl)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 ∧
                      (((cl * (r + 2 ^ v₀ * tl)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 ≤ 6
               then 1 - 4 * δ else 1) := by
            intro th _
            rw [Fin.prod_univ_castSucc]
            congr 1
            · refine Finset.prod_congr rfl fun i _ => ?_
              by_cases h : goodTop3V v₀ (E i.castSucc) (c i.castSucc) r tl
              · rw [ite_eq_left ((hearly i tl d th).mpr h), ite_eq_left h]
              · rw [ite_eq_right (fun h' => h ((hearly i tl d th).mp h')), ite_eq_right h]
            · have hiff : goodTop3V v₀ (E (Fin.last s)) (c (Fin.last s)) r (pack ((tl, d), th)) ↔
                  (1 ≤ (((cl * (r + 2 ^ v₀ * tl)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 ∧
                   (((cl * (r + 2 ^ v₀ * tl)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 ≤ 6) := by
                unfold goodTop3V; dsimp only
                rw [show E (Fin.last s) = El from rfl, show c (Fin.last s) = cl from rfl,
                  hlast tl d th (Finset.mem_range.mp hd)]
              by_cases h : 1 ≤ (((cl * (r + 2 ^ v₀ * tl)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 ∧
                  (((cl * (r + 2 ^ v₀ * tl)) % 2 ^ El) / 2 ^ (El - 3) + d) % 8 ≤ 6
              · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
              · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; rfl
        rw [Finset.sum_congr rfl hstep1, ← Finset.mul_sum, ← Finset.mul_sum, hsum_d]
        ring
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    rw [hidx_sum]
    have hih := ih (fun i => E i.castSucc) (fun i => c i.castSucc) (El - 3) r (by omega)
      (fun i => ⟨(hEbnd i.castSucc).1, by have := hEgap i.castSucc (Fin.last s) (Fin.castSucc_lt_last i); omega⟩)
      (fun i₁ i₂ hlt => hEgap i₁.castSucc i₂.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hlt))
      (fun i => hc i.castSucc)
    have hsub3 : El - 3 - v₀ = El - v₀ - 3 := by omega
    rw [hsub3] at hih
    rw [hih]
    have hpow_r : (2 : ℝ) ^ (E_max - El) * 8 * (2 : ℝ) ^ (El - v₀ - 3) = (2 : ℝ) ^ (E_max - v₀) := by
      have : 2 ^ (E_max - El) * 8 * 2 ^ (El - v₀ - 3) = 2 ^ (E_max - v₀) := by
        calc 2 ^ (E_max - El) * 8 * 2 ^ (El - v₀ - 3)
            = (2 ^ (El - v₀ - 3) * 8) * 2 ^ (E_max - El) := by ring
          _ = 2 ^ (El - v₀) * 2 ^ (E_max - El) := by rw [hpow_split]
          _ = 2 ^ (E_max - v₀) := hpow_tot
      exact_mod_cast this
    calc (2 : ℝ) ^ (E_max - El) * (8 * (1 - 3 * δ)) * ((2 : ℝ) ^ (El - v₀ - 3) * (1 - 3 * δ) ^ s)
        = ((2 : ℝ) ^ (E_max - El) * 8 * (2 : ℝ) ^ (El - v₀ - 3)) * ((1 - 3 * δ) ^ s * (1 - 3 * δ)) := by ring
      _ = (2 : ℝ) ^ (E_max - v₀) * (1 - 3 * δ) ^ (s + 1) := by rw [hpow_r, pow_succ]

/-- **Part 1, Lemma 3B (`lemma_universal_odd_q_fresh_bits`):**
For EVERY odd integer `q ≥ 3`, EVERY `E_max ≥ v₀(q)`, and EVERY odd `w₀ : ZMod (2^E_max)`,
the exact 2-coset average of the `s`-block fresh-3-bit product over `j ∈ range (2^(E_max - v₀(q) + 1))`
equals `(1 - 3 * δQ q)^s` identically! -/
theorem lemma_universal_odd_q_fresh_bits {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    {s E_max : ℕ} (hEmax : v0 q ≤ E_max) (w₀ : ZMod (2 ^ E_max)) (hw₀ : w₀.val % 2 = 1)
    (E c : Fin s → ℕ)
    (hEbnd : ∀ t : Fin s, v0 q + 6 ≤ E t ∧ E t ≤ E_max)
    (hEgap : ∀ t₁ t₂ : Fin s, t₁ < t₂ → E t₁ + 4 ≤ E t₂)
    (hc : ∀ t : Fin s, c t % 8 = 1) :
    ((2 : ℝ) ^ (E_max - v0 q + 1))⁻¹ *
      ∑ j ∈ Finset.range (2 ^ (E_max - v0 q + 1)),
        ∏ t : Fin s,
          (if 1 ≤ ((c t * ((q : ZMod (2 ^ E_max)) ^ j * w₀).val) % 2 ^ (E t)) / 2 ^ (E t - 3) ∧
                  ((c t * ((q : ZMod (2 ^ E_max)) ^ j * w₀).val) % 2 ^ (E t)) / 2 ^ (E t - 3) ≤ 6
           then 1 - 4 * δQ q else 1) =
      (1 - 3 * δQ q) ^ s := by
  have hv0 := v0_ge_three hq hq3
  let f : ZMod (2 ^ E_max) → ℝ := fun z =>
    ∏ t : Fin s,
      (if 1 ≤ ((c t * z.val) % 2 ^ (E t)) / 2 ^ (E t - 3) ∧
              ((c t * z.val) % 2 ^ (E t)) / 2 ^ (E t - 3) ≤ 6
       then 1 - 4 * δQ q else 1)
  change ((2 : ℝ) ^ (E_max - v0 q + 1))⁻¹ *
    ∑ j ∈ Finset.range (2 ^ (E_max - v0 q + 1)), f ((q : ZMod (2 ^ E_max)) ^ j * w₀) = _
  rw [powQ_mul_odd_sum hq hq3 hEmax w₀ hw₀ f, Finset.sum_add_distrib]
  have hf_eq : ∀ r < 2 ^ v0 q, ∀ t ∈ Finset.range (2 ^ (E_max - v0 q)),
      f (((r + 2 ^ v0 q * t : ℕ) : ZMod (2 ^ E_max))) =
      ∏ i : Fin s, (if goodTop3V (v0 q) (E i) (c i) r t then 1 - 4 * δQ q else 1) := by
    intro r hr t ht
    have hlt : r + 2 ^ v0 q * t < 2 ^ E_max := by
      have hVpow : 2 ^ v0 q * 2 ^ (E_max - v0 q) = 2 ^ E_max := by
        rw [← pow_add, Nat.add_sub_of_le hEmax]
      have := Finset.mem_range.mp ht
      nlinarith
    dsimp only [f]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hiff : (1 ≤ ((c i * ((r + 2 ^ v0 q * t : ℕ) : ZMod (2 ^ E_max)).val) % 2 ^ E i) / 2 ^ (E i - 3) ∧
        ((c i * ((r + 2 ^ v0 q * t : ℕ) : ZMod (2 ^ E_max)).val) % 2 ^ E i) / 2 ^ (E i - 3) ≤ 6) ↔
        goodTop3V (v0 q) (E i) (c i) r t := by
      unfold goodTop3V; dsimp only
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    by_cases h : goodTop3V (v0 q) (E i) (c i) r t
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  have hVpos : 0 < 2 ^ v0 q := by positivity
  have hs1 : ∑ t ∈ Finset.range (2 ^ (E_max - v0 q)),
        f (((w₀.val % 2 ^ v0 q + 2 ^ v0 q * t : ℕ) : ZMod (2 ^ E_max))) =
      (2 : ℝ) ^ (E_max - v0 q) * (1 - 3 * δQ q) ^ s := by
    rw [Finset.sum_congr rfl (fun t ht => hf_eq _ (Nat.mod_lt _ hVpos) t ht)]
    exact fresh_3bit_prod_avg_v0 (v0 q) hv0 (δQ q) s E c E_max _ hEmax hEbnd hEgap hc
  have hs2 : ∑ t ∈ Finset.range (2 ^ (E_max - v0 q)),
        f ((((q * w₀.val) % 2 ^ v0 q + 2 ^ v0 q * t : ℕ) : ZMod (2 ^ E_max))) =
      (2 : ℝ) ^ (E_max - v0 q) * (1 - 3 * δQ q) ^ s := by
    rw [Finset.sum_congr rfl (fun t ht => hf_eq _ (Nat.mod_lt _ hVpos) t ht)]
    exact fresh_3bit_prod_avg_v0 (v0 q) hv0 (δQ q) s E c E_max _ hEmax hEbnd hEgap hc
  rw [hs1, hs2, pow_succ']
  have hne : (2 : ℝ) ^ (E_max - v0 q) ≠ 0 := by positivity
  field_simp [hne]; ring

/-! ## Section 4: Universal Biased `Bin(K, ρ) mod M` Fourier TV Bound -/

/-- Distribution of `Bin(K, ρ) mod M` on `ZMod M`. -/
noncomputable def binomModDistBiased (K M : ℕ) (ρ : ℝ) (a : ZMod M) : ℝ :=
  ∑ j ∈ (Finset.range (K + 1)).filter (fun j : ℕ => (j : ZMod M) = a),
    (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j)

private lemma norm_sq_one_sub_rho_add_rho_eReal (ρ x : ℝ) :
    ‖((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * eReal x‖ ^ 2 =
      1 - 4 * ρ * (1 - ρ) * Real.sin (Real.pi * x) ^ 2 := by
  have he : eReal x = (Real.cos (2 * Real.pi * x) : ℂ) + (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I := by
    unfold eReal
    have harg : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  rw [he]
  have hnormsq : ‖((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * ((Real.cos (2 * Real.pi * x) : ℂ) +
      (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I)‖ ^ 2 =
      ((1 - ρ) + ρ * Real.cos (2 * Real.pi * x)) ^ 2 + (ρ * Real.sin (2 * Real.pi * x)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, mul_one, add_zero, Complex.add_im, Complex.mul_im, zero_mul]
    ring
  rw [hnormsq]
  have htrig : Real.cos (2 * Real.pi * x) ^ 2 + Real.sin (2 * Real.pi * x) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hcos2 : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
    rw [show (2 * Real.pi * x : ℝ) = 2 * (Real.pi * x) by ring, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq (Real.pi * x)]
  linear_combination ρ ^ 2 * htrig + 2 * ρ * (1 - ρ) * hcos2

/-- **Part 1, Lemma 4 (`lemma_biased_binomial_mod_M_fourier_tv`):**
Exact Parseval + Jordan-inequality proof of
`TV(Bin(K, ρ) mod M, U_M) ≤ (1 / 2) * √(M - 1) * exp(-8 * ρ * (1 - ρ) * K / M^2)`
for EVERY `ρ ∈ (0, 1)`, EVERY `K ≥ 1`, and EVERY `M ≥ 2`. -/
theorem lemma_biased_binomial_mod_M_fourier_tv {K M : ℕ} [NeZero M] {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hK : 1 ≤ K) (hM : 2 ≤ M) :
    (1 / 2 : ℝ) * ∑ a : ZMod M, |binomModDistBiased K M ρ a - (M : ℝ)⁻¹| ≤
      (1 / 2 : ℝ) * Real.sqrt ((M : ℝ) - 1) *
        Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2) := by
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let f : ZMod M → ℝ := fun a => binomModDistBiased K M ρ a - (M : ℝ)⁻¹
  have hsum_P : ∑ a : ZMod M, binomModDistBiased K M ρ a = 1 := by
    unfold binomModDistBiased
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.range (K + 1)) (t := Finset.univ)
      (g := fun j : ℕ => (j : ZMod M)) (fun _ _ => Finset.mem_univ _)]
    have hbin := add_pow ρ (1 - ρ) K
    have h1 : ρ + (1 - ρ) = 1 := by ring
    rw [h1, one_pow] at hbin
    calc ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j)
        = ∑ j ∈ Finset.range (K + 1), ρ ^ j * (1 - ρ) ^ (K - j) * (Nat.choose K j : ℝ) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = 1 := hbin.symm
  have hhat0 : ∑ a : ZMod M, (f a : ℂ) * eReal (((((0 : ZMod M).val * a.val : ℕ)) : ℝ) / (M : ℝ)) = 0 := by
    simp only [ZMod.val_zero, zero_mul, Nat.cast_zero, zero_div, eReal_zero, mul_one, f]
    push_cast
    rw [Finset.sum_sub_distrib, ← Complex.ofReal_sum, hsum_P, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast (by omega : M ≠ 0))]
    simp
  have hhat_nz : ∀ b : ZMod M, b ≠ 0 →
      ‖∑ a : ZMod M, (f a : ℂ) * eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ))‖ ^ 2 =
        (1 - 4 * ρ * (1 - ρ) * Real.sin (Real.pi * (b.val : ℝ) / (M : ℝ)) ^ 2) ^ K := by
    intro b hb
    have hsub : ∑ a : ZMod M, (f a : ℂ) * eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ)) =
        ∑ a : ZMod M, (binomModDistBiased K M ρ a : ℂ) *
          eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ)) := by
      dsimp only [f]
      simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [zmod_char_sum hM1 b, ite_eq_right hb, mul_zero, sub_zero]
    rw [hsub]
    have hbin_hat : ∑ a : ZMod M, (binomModDistBiased K M ρ a : ℂ) *
          eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ)) =
        (((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * eReal ((b.val : ℝ) / (M : ℝ))) ^ K := by
      unfold binomModDistBiased
      simp_rw [Complex.ofReal_sum, Finset.sum_mul]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.range (K + 1)) (t := Finset.univ)
        (g := fun j : ℕ => (j : ZMod M))
        (f := fun j : ℕ => ((Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) : ℂ) *
          eReal (((b.val * ((j : ZMod M).val) : ℕ) : ℝ) / (M : ℝ)))
        (fun _ _ => Finset.mem_univ _)
      have heq_f : ∑ a : ZMod M, ∑ j ∈ (Finset.range (K + 1)).filter (fun j : ℕ => (j : ZMod M) = a),
            (((Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) : ℝ) : ℂ) *
            eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ)) =
          ∑ a : ZMod M, ∑ j ∈ (Finset.range (K + 1)).filter (fun j : ℕ => (j : ZMod M) = a),
            ((Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) : ℂ) *
            eReal (((b.val * ((j : ZMod M).val) : ℕ) : ℝ) / (M : ℝ)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j hj => ?_
        rw [(Finset.mem_filter.mp hj).2]; push_cast; rfl
      rw [heq_f, hfib]
      have hterm : ∀ j ∈ Finset.range (K + 1),
          ((Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) : ℂ) *
            eReal (((b.val * ((j : ZMod M).val) : ℕ) : ℝ) / (M : ℝ)) =
          ((ρ : ℂ) * eReal ((b.val : ℝ) / (M : ℝ))) ^ j * ((1 - ρ : ℝ) : ℂ) ^ (K - j) *
            (Nat.choose K j : ℂ) := by
        intro j _
        have hej : eReal (((b.val * ((j : ZMod M).val) : ℕ) : ℝ) / (M : ℝ)) =
            eReal ((b.val : ℝ) / (M : ℝ)) ^ j := by
          have hdiv : ((b.val * j : ℕ) : ℝ) / (M : ℝ) =
              ((b.val * ((j : ZMod M).val) : ℕ) : ℝ) / (M : ℝ) + ((b.val * (j / M) : ℕ) : ℤ) := by
            set t : ℕ := j / M
            have hnat : j = (j : ZMod M).val + M * t := by
              rw [ZMod.val_natCast]; exact (Nat.mod_add_div j M).symm
            have hreal : (j : ℝ) = ((j : ZMod M).val : ℝ) + (M : ℝ) * (t : ℝ) := by exact_mod_cast hnat
            rw [Int.cast_natCast]; push_cast; rw [hreal]; field_simp [hMpos.ne']
          have he1 : eReal (((b.val * j : ℕ) : ℝ) / (M : ℝ)) =
              eReal (((b.val * ((j : ZMod M).val) : ℕ) : ℝ) / (M : ℝ)) := by
            rw [hdiv, eReal_add_int]
          rw [← he1]; unfold eReal
          rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        rw [hej, mul_pow]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← add_pow]
      congr 1; ring
    rw [hbin_hat, norm_pow, ← pow_mul, mul_comm K 2, pow_mul, norm_sq_one_sub_rho_add_rho_eReal]
    rw [mul_div_assoc]
  have hcoeff_sq_le : ∀ b : ZMod M, b ≠ 0 →
      (1 - 4 * ρ * (1 - ρ) * Real.sin (Real.pi * (b.val : ℝ) / (M : ℝ)) ^ 2) ^ K ≤
        (Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2)) ^ 2 := by
    intro b hb
    set d : ℕ := min b.val (M - b.val)
    have hb_pos : 0 < b.val := by
      by_contra h0
      have hb0 : b.val = 0 := by omega
      apply hb
      rw [← ZMod.natCast_zmod_val b, hb0, Nat.cast_zero]
    have hb_lt : b.val < M := ZMod.val_lt b
    have hd_ge1 : 1 ≤ d := by dsimp only [d]; omega
    have hd_le : 2 * d ≤ M := by dsimp only [d]; omega
    have hsin_eq : Real.sin (Real.pi * (b.val : ℝ) / (M : ℝ)) =
        Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) := by
      by_cases hle : b.val ≤ M - b.val
      · have hd_eq : d = b.val := min_eq_left hle
        rw [hd_eq]
      · have hd_eq : d = M - b.val := min_eq_right (by omega)
        have hangle : Real.pi * (b.val : ℝ) / (M : ℝ) = Real.pi - Real.pi * (d : ℝ) / (M : ℝ) := by
          have : (b.val : ℝ) + (d : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : b.val + d = M)
          field_simp [hMpos.ne']; nlinarith
        rw [hangle, Real.sin_pi_sub]
    rw [hsin_eq]
    have hx0 : 0 ≤ Real.pi * (d : ℝ) / (M : ℝ) := by positivity
    have hxpi : Real.pi * (d : ℝ) / (M : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hMpos (by norm_num)]
      have : (2 : ℝ) * (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd_le
      nlinarith [Real.pi_pos]
    have hjordan : (2 / (M : ℝ)) ≤ Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) := by
      have h1 := Real.mul_le_sin hx0 hxpi
      have h2 : 2 / Real.pi * (Real.pi * (d : ℝ) / (M : ℝ)) = 2 * (d : ℝ) / (M : ℝ) := by
        field_simp [Real.pi_ne_zero]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
      have h3 : 2 / (M : ℝ) ≤ 2 * (d : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hMpos.le
      linarith
    have hsin_sq : 4 / (M : ℝ) ^ 2 ≤ Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 / (M : ℝ)) hjordan 2
      have h2 : (2 / (M : ℝ)) ^ 2 = 4 / (M : ℝ) ^ 2 := by ring
      linarith
    have hbase_nn : 0 ≤ 1 - 4 * ρ * (1 - ρ) * Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) ^ 2 := by
      have h4ρ : 4 * ρ * (1 - ρ) ≤ 1 := by nlinarith [sq_nonneg (2 * ρ - 1)]
      have hs1 : Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      nlinarith [sq_nonneg (Real.sin (Real.pi * (d : ℝ) / (M : ℝ)))]
    have hbase_le : 1 - 4 * ρ * (1 - ρ) * Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) ^ 2 ≤
        Real.exp (-(16 * ρ * (1 - ρ)) / (M : ℝ) ^ 2) := by
      have h4ρ_pos : 0 < 4 * ρ * (1 - ρ) := by nlinarith
      have hstep1 : 1 - 4 * ρ * (1 - ρ) * Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) ^ 2 ≤
          1 - 4 * ρ * (1 - ρ) * (4 / (M : ℝ) ^ 2) := by nlinarith
      have hstep2 : 1 - 4 * ρ * (1 - ρ) * (4 / (M : ℝ) ^ 2) =
          -(16 * ρ * (1 - ρ)) / (M : ℝ) ^ 2 + 1 := by ring
      rw [hstep2] at hstep1
      exact hstep1.trans (Real.add_one_le_exp _)
    have hpow := pow_le_pow_left₀ hbase_nn hbase_le K
    rw [← Real.exp_nat_mul] at hpow
    refine hpow.trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hcs : (∑ a : ZMod M, |f a|) ^ 2 ≤ (M : ℝ) * ∑ a : ZMod M, (f a) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod M)) (fun _ => (1 : ℝ)) (fun a => |f a|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, sq_abs] at h
    exact h
  have hpars := zmod_fourier_parseval hM1 f
  have hsum_sq : ∑ b : ZMod M,
      ‖∑ a : ZMod M, (f a : ℂ) * eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ))‖ ^ 2 ≤
      ((M : ℝ) - 1) * (Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2)) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod M)), hhat0, norm_zero, zero_pow (by decide), zero_add]
    calc ∑ b ∈ Finset.univ.erase (0 : ZMod M),
            ‖∑ a : ZMod M, (f a : ℂ) * eReal (((b.val * a.val : ℕ) : ℝ) / (M : ℝ))‖ ^ 2
        ≤ ∑ _b ∈ Finset.univ.erase (0 : ZMod M),
            (Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2)) ^ 2 := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hne : b ≠ 0 := Finset.ne_of_mem_erase hb
          rw [hhat_nz b hne]
          exact hcoeff_sq_le b hne
      _ = ((Finset.univ.erase (0 : ZMod M)).card : ℝ) *
            (Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((M : ℝ) - 1) * (Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2)) ^ 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
            Nat.cast_sub (by omega), Nat.cast_one]
  have hL1_sq : (∑ a : ZMod M, |f a|) ^ 2 ≤
      (Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith [show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM])]
    linarith [hcs, hpars, hsum_sq]
  have hL1_le : ∑ a : ZMod M, |f a| ≤
      Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2) := by
    have hrhs_nonneg : 0 ≤ Real.sqrt ((M : ℝ) - 1) *
        Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (ZMod M))) (fun a _ => abs_nonneg (f a))]
  have _ := hK
  linarith

/-! ## Section 5: Subcase 2, Adaptive Stage Induction, & Universal Biased Quasi- and Super-Polynomial Decay -/

/-- General Chernoff upper tail for `Bin(K, ρ)` above `β * K` (`0 < ρ < β < 1`). -/
lemma biased_binom_upper_tail {ρ β : ℝ} (hρ0 : 0 < ρ) (hρβ : ρ < β) (hβ1 : β < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ K : ℕ,
        ∑ j ∈ (Finset.range (K + 1)).filter (fun j : ℕ => β * (K : ℝ) < (j : ℝ)),
          (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) ≤ r ^ K := by
  let g : ℝ → ℝ := fun s => Real.exp (-s * β) * ((1 - ρ) + ρ * Real.exp s)
  have hg0 : g 0 = 1 := by dsimp only [g]; simp
  have hg_deriv : HasDerivAt g (ρ - β) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => -s * β) (-β) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).neg).mul_const β
      simpa using this
    have he1 : HasDerivAt (fun s : ℝ => Real.exp (-s * β)) (Real.exp (-(0 : ℝ) * β) * (-β)) 0 :=
      h1.exp
    have he2 : HasDerivAt (fun s : ℝ => (1 - ρ) + ρ * Real.exp s) (0 + ρ * Real.exp 0) 0 :=
      (hasDerivAt_const 0 (1 - ρ)).add ((Real.hasDerivAt_exp 0).const_mul ρ)
    have hmul := he1.mul he2
    convert hmul using 1
    simp; ring
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv
  rw [Metric.tendsto_nhdsWithin_nhds] at hslope
  obtain ⟨δ, hδpos, hδ⟩ := hslope ((β - ρ) / 2) (by linarith)
  set s : ℝ := δ / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_mem : s ∈ ({0}ᶜ : Set ℝ) := ne_of_gt hs_pos
  have hs_dist : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; dsimp only [s]; linarith
  have hgs_lt : g s < 1 := by
    have h1 := hδ hs_mem hs_dist
    rw [Real.dist_eq, smul_eq_mul, zero_add, hg0] at h1
    have h2 : s⁻¹ * (g s - 1) - (ρ - β) < (β - ρ) / 2 := (abs_lt.mp h1).2
    have h3 : s⁻¹ * (g s - 1) < 0 := by linarith
    have h4 : g s - 1 < 0 := by
      by_contra hge; push Not at hge
      have := mul_nonneg (inv_nonneg.mpr hs_pos.le) hge
      linarith
    linarith
  have hgs_pos : 0 < g s := by
    dsimp only [g]
    exact mul_pos (Real.exp_pos _) (by nlinarith [Real.exp_pos s])
  refine ⟨g s, hgs_pos, hgs_lt, fun K => ?_⟩
  have hmark : ∀ j ∈ (Finset.range (K + 1)).filter (fun j : ℕ => β * (K : ℝ) < (j : ℝ)),
      (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) ≤
        Real.exp (-s * β * (K : ℝ)) *
          ((Nat.choose K j : ℝ) * (ρ * Real.exp s) ^ j * (1 - ρ) ^ (K - j)) := by
    intro j hj
    have hβj : β * (K : ℝ) < (j : ℝ) := (Finset.mem_filter.mp hj).2
    have hle_exp : 1 ≤ Real.exp (-s * β * (K : ℝ)) * (Real.exp s) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have harg : 0 ≤ -s * β * (K : ℝ) + (j : ℝ) * s := by nlinarith
      exact (Real.exp_zero ▸ Real.exp_le_exp.mpr harg)
    have hnn : 0 ≤ (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0.le j))
        (pow_nonneg (by linarith) (K - j))
    calc (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j)
        = 1 * ((Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j)) := (one_mul _).symm
      _ ≤ (Real.exp (-s * β * (K : ℝ)) * (Real.exp s) ^ j) *
            ((Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j)) :=
          mul_le_mul_of_nonneg_right hle_exp hnn
      _ = Real.exp (-s * β * (K : ℝ)) *
            ((Nat.choose K j : ℝ) * (ρ * Real.exp s) ^ j * (1 - ρ) ^ (K - j)) := by
          rw [mul_pow]; ring
  have hmgf : ∑ j ∈ Finset.range (K + 1),
      (Nat.choose K j : ℝ) * (ρ * Real.exp s) ^ j * (1 - ρ) ^ (K - j) =
      ((1 - ρ) + ρ * Real.exp s) ^ K := by
    rw [add_comm (1 - ρ), add_pow]
    refine Finset.sum_congr rfl fun j _ => by ring
  calc ∑ j ∈ (Finset.range (K + 1)).filter (fun j : ℕ => β * (K : ℝ) < (j : ℝ)),
          (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j)
      ≤ ∑ j ∈ (Finset.range (K + 1)).filter (fun j : ℕ => β * (K : ℝ) < (j : ℝ)),
          Real.exp (-s * β * (K : ℝ)) *
            ((Nat.choose K j : ℝ) * (ρ * Real.exp s) ^ j * (1 - ρ) ^ (K - j)) :=
        Finset.sum_le_sum hmark
    _ = Real.exp (-s * β * (K : ℝ)) *
        ∑ j ∈ (Finset.range (K + 1)).filter (fun j : ℕ => β * (K : ℝ) < (j : ℝ)),
          (Nat.choose K j : ℝ) * (ρ * Real.exp s) ^ j * (1 - ρ) ^ (K - j) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-s * β * (K : ℝ)) *
        ∑ j ∈ Finset.range (K + 1),
          (Nat.choose K j : ℝ) * (ρ * Real.exp s) ^ j * (1 - ρ) ^ (K - j) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => ?_))
          (Real.exp_pos _).le
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (mul_nonneg hρ0.le (Real.exp_pos _).le) j)) (pow_nonneg (by linarith) _)
    _ = (Real.exp (-s * β)) ^ K * ((1 - ρ) + ρ * Real.exp s) ^ K := by
        rw [hmgf, ← Real.exp_nat_mul]; congr 2; ring
    _ = (g s) ^ K := by rw [← mul_pow]

/-- Valuation sum `∑ i, (u i + 1)` for a `0`-indexed word `u : Fin k → ℕ`. -/
def wordSumN {k : ℕ} (u : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, (u i + 1)

/-- Biased product weight `∏ i, geomBiased ρ (u i)` for `u : Fin k → ℕ`. -/
noncomputable def wordWeightB (ρ : ℝ) {k : ℕ} (u : Fin k → ℕ) : ℝ :=
  ∏ i : Fin k, geomBiased ρ (u i)

/-- Finite box covering all words `u : Fin d → ℕ` with `wordSumN u ≤ S`. -/
def sumWordBoxN (d S : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.range (S + 1))

lemma wordSumN_ge_len {k : ℕ} (u : Fin k → ℕ) : k ≤ wordSumN u := by
  unfold wordSumN
  calc k = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, (u i + 1) := Finset.sum_le_sum fun i _ => by omega

lemma wordSumN_cons {k : ℕ} (a : ℕ) (u : Fin k → ℕ) :
    wordSumN (Fin.cons a u) = a + 1 + wordSumN u := by
  unfold wordSumN; rw [Fin.sum_univ_succ]; rfl

lemma wordWeightB_nonneg {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {k : ℕ} (u : Fin k → ℕ) :
    0 ≤ wordWeightB ρ u :=
  Finset.prod_nonneg fun i _ => geomBiased_nonneg hρ0 hρ1 (u i)

lemma wordWeightB_cons (ρ : ℝ) {k : ℕ} (a : ℕ) (u : Fin k → ℕ) :
    wordWeightB ρ (Fin.cons a u) = geomBiased ρ a * wordWeightB ρ u := by
  unfold wordWeightB; rw [Fin.prod_univ_succ]; rfl

lemma mem_sumWordBoxN_of_le {d S : ℕ} {u : Fin d → ℕ} (h : wordSumN u ≤ S) :
    u ∈ sumWordBoxN d S := by
  rw [sumWordBoxN, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hi : u i + 1 ≤ wordSumN u :=
    Finset.single_le_sum (f := fun j : Fin d => u j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma summable_wordWeightB_mul_pow {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht0 : 0 ≤ t) (ht : (1 - ρ) * t < 1) :
    ∀ k : ℕ,
      Summable (fun u : Fin k → ℕ => wordWeightB ρ u * t ^ wordSumN u) ∧
      ∑' u : Fin k → ℕ, wordWeightB ρ u * t ^ wordSumN u = (ρ * t / (1 - (1 - ρ) * t)) ^ k := by
  intro k
  induction k with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]; simp [wordWeightB, wordSumN]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)
    obtain ⟨h1s, h1v⟩ := summable_geomBiased_mul_pow hρ0 hρ1 ht0 ht
    obtain ⟨ihs, ihv⟩ := ih
    have hfun : (fun p : ℕ × (Fin k → ℕ) => wordWeightB ρ (e p) * t ^ wordSumN (e p)) =
        fun p => (geomBiased ρ p.1 * t ^ (p.1 + 1)) * (wordWeightB ρ p.2 * t ^ wordSumN p.2) := by
      ext ⟨a, u⟩
      change wordWeightB ρ (Fin.cons a u) * t ^ wordSumN (Fin.cons a u) = _
      rw [wordWeightB_cons, wordSumN_cons, pow_add]; ring
    have hprod := summable_prod_mul_w
      (fun a : ℕ => geomBiased ρ a * t ^ (a + 1))
      (fun u : Fin k → ℕ => wordWeightB ρ u * t ^ wordSumN u)
      h1s ihs
      (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (pow_nonneg ht0 _))
      (fun u => mul_nonneg (wordWeightB_nonneg hρ0 hρ1 u) (pow_nonneg ht0 _))
    have hsum : Summable (fun u : Fin (k + 1) → ℕ => wordWeightB ρ u * t ^ wordSumN u) := by
      rw [← e.summable_iff]
      change Summable (fun p => wordWeightB ρ (e p) * t ^ wordSumN (e p))
      rw [hfun]; exact hprod
    refine ⟨hsum, ?_⟩
    rw [← e.tsum_eq, hfun, ← h1s.tsum_mul_tsum ihs hprod, h1v, ihv, pow_succ']

lemma summable_wordWeightB {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    Summable (wordWeightB ρ (k := k)) := by
  simpa using (summable_wordWeightB_mul_pow hρ0 hρ1 (t := 1) (by norm_num) (by linarith) k).1

lemma tsum_wordWeightB {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ∑' u : Fin k → ℕ, wordWeightB ρ u = 1 := by
  have h := (summable_wordWeightB_mul_pow hρ0 hρ1 (t := 1) (by norm_num) (by linarith) k).2
  have hne : ρ ≠ 0 := hρ0.ne'
  simp only [one_pow, mul_one] at h
  rw [h]
  have h1 : ρ / (1 - (1 - ρ)) = 1 := by field_simp [hne]; ring
  rw [h1, one_pow]

/-- Multi-step triangle inequality for `FBiased`. -/
lemma FBiased_k_step_le {q : ℕ} [NeZero q] (hq : Odd q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ k : ℕ, ∀ n : ℕ, k ≤ n → ∀ ξ : ZMod (q ^ n),
      FBiased q ρ n ξ ≤
        ∑' u : Fin k → ℕ, wordWeightB ρ u *
          FBiased q ρ (n - k) (shiftFreqQ q (n - k) (by omega) ξ (wordSumN u)) := by
  intro k
  induction k with
  | zero =>
    intro n _ ξ
    rw [tsum_fintype]
    simp only [Finset.univ_unique, Finset.sum_singleton, wordWeightB, wordSumN, Finset.univ_eq_empty,
      Finset.prod_empty, Finset.sum_empty, one_mul, Nat.sub_zero, shiftFreqQ_zero]
    exact le_rfl
  | succ k ih =>
    intro n hkn ξ
    obtain ⟨n₁, rfl⟩ : ∃ n₁, n = n₁ + 1 := ⟨n - 1, by omega⟩
    have h1 := FBiased_one_step_le hq hρ0 hρ1 n₁ ξ
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)
    rw [← e.tsum_eq]
    have hsumm_prod : Summable (fun p : ℕ × (Fin k → ℕ) =>
        wordWeightB ρ (e p) * FBiased q ρ (n₁ + 1 - (k + 1))
          (shiftFreqQ q (n₁ + 1 - (k + 1)) (by omega) ξ (wordSumN (e p)))) := by
      refine (e.summable_iff (f := fun u : Fin (k + 1) → ℕ =>
        wordWeightB ρ u * FBiased q ρ (n₁ + 1 - (k + 1))
          (shiftFreqQ q (n₁ + 1 - (k + 1)) (by omega) ξ (wordSumN u)))).mpr ?_
      exact Summable.of_nonneg_of_le
        (fun u => mul_nonneg (wordWeightB_nonneg hρ0 hρ1 u) (FBiased_nonneg q ρ _ _))
        (fun u => mul_le_of_le_one_right (wordWeightB_nonneg hρ0 hρ1 u) (FBiased_le_one hρ0 hρ1 _ _))
        (summable_wordWeightB hρ0 hρ1 (k + 1))
    rw [hsumm_prod.tsum_prod]
    have hstep_a : ∀ a : ℕ,
        geomBiased ρ a * FBiased q ρ n₁ (shiftFreqQ q n₁ (Nat.le_succ n₁) ξ (a + 1)) ≤
        ∑' u : Fin k → ℕ, wordWeightB ρ (e (a, u)) *
          FBiased q ρ (n₁ + 1 - (k + 1)) (shiftFreqQ q (n₁ + 1 - (k + 1)) (by omega) ξ (wordSumN (e (a, u)))) := by
      intro a
      have hih := ih n₁ (by omega) (shiftFreqQ q n₁ (Nat.le_succ n₁) ξ (a + 1))
      calc geomBiased ρ a * FBiased q ρ n₁ (shiftFreqQ q n₁ (Nat.le_succ n₁) ξ (a + 1))
          ≤ geomBiased ρ a * ∑' u : Fin k → ℕ, wordWeightB ρ u *
              FBiased q ρ (n₁ - k) (shiftFreqQ q (n₁ - k) (by omega)
                (shiftFreqQ q n₁ (Nat.le_succ n₁) ξ (a + 1)) (wordSumN u)) :=
            mul_le_mul_of_nonneg_left hih (geomBiased_nonneg hρ0 hρ1 a)
        _ = ∑' u : Fin k → ℕ, geomBiased ρ a *
              (wordWeightB ρ u * FBiased q ρ (n₁ - k) (shiftFreqQ q (n₁ - k) (by omega)
                (shiftFreqQ q n₁ (Nat.le_succ n₁) ξ (a + 1)) (wordSumN u))) := tsum_mul_left.symm
        _ = ∑' u : Fin k → ℕ, wordWeightB ρ (e (a, u)) *
              FBiased q ρ (n₁ + 1 - (k + 1)) (shiftFreqQ q (n₁ + 1 - (k + 1)) (by omega) ξ (wordSumN (e (a, u)))) := by
            refine tsum_congr fun u => ?_
            change geomBiased ρ a * (wordWeightB ρ u * _) =
              wordWeightB ρ (Fin.cons a u) *
                FBiased q ρ (n₁ + 1 - (k + 1)) (shiftFreqQ q (n₁ + 1 - (k + 1)) (by omega) ξ (wordSumN (Fin.cons a u)))
            rw [wordWeightB_cons, wordSumN_cons, shiftFreqQ_comp hq, mul_assoc]
            congr 2
            exact FBiased_shiftFreqQ_congr ρ (m := n₁ + 1) (k₁ := n₁ - k) (k₂ := n₁ + 1 - (k + 1))
              (by omega) (by omega) (by omega) ξ _ _ rfl
    have hsumm_lhs : Summable (fun a : ℕ => geomBiased ρ a *
        FBiased q ρ n₁ (shiftFreqQ q n₁ (Nat.le_succ n₁) ξ (a + 1))) :=
      Summable.of_nonneg_of_le
        (fun a => mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (FBiased_nonneg q ρ _ _))
        (fun a => mul_le_of_le_one_right (geomBiased_nonneg hρ0 hρ1 a) (FBiased_le_one hρ0 hρ1 _ _))
        (summable_geomBiased hρ0 hρ1)
    have hsumm_rhs : Summable (fun a : ℕ => ∑' u : Fin k → ℕ,
        wordWeightB ρ (e (a, u)) * FBiased q ρ (n₁ + 1 - (k + 1))
          (shiftFreqQ q (n₁ + 1 - (k + 1)) (by omega) ξ (wordSumN (e (a, u))))) := by
      refine Summable.of_nonneg_of_le
        (fun a => tsum_nonneg fun u => mul_nonneg (wordWeightB_nonneg hρ0 hρ1 _) (FBiased_nonneg q ρ _ _))
        (fun a => ?_) (summable_geomBiased hρ0 hρ1)
      calc ∑' u : Fin k → ℕ, wordWeightB ρ (e (a, u)) * _
          ≤ ∑' u : Fin k → ℕ, geomBiased ρ a * wordWeightB ρ u :=
            Summable.tsum_le_tsum (fun u => by
              change wordWeightB ρ (Fin.cons a u) * _ ≤ _
              rw [wordWeightB_cons]
              exact mul_le_of_le_one_right
                (mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (wordWeightB_nonneg hρ0 hρ1 u))
                (FBiased_le_one hρ0 hρ1 _ _))
              (hsumm_prod.prod_factor a) ((summable_wordWeightB hρ0 hρ1 k).mul_left _)
        _ = geomBiased ρ a := by rw [tsum_mul_left, tsum_wordWeightB hρ0 hρ1, mul_one]
    exact h1.trans (Summable.tsum_le_tsum hstep_a hsumm_lhs hsumm_rhs)

/-- 4-step biased Feynman–Kac inequality. -/
lemma FBiased_four_step_le {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {n : ℕ} (hn : 4 ≤ n) (ξ : ZMod (q ^ n)) :
    FBiased q ρ n ξ ≤
      ∑' u : Fin 4 → ℕ, wordWeightB ρ u * twoStepWeightQ q n ξ (u 0) (u 1) *
        FBiased q ρ (n - 4) (shiftFreqQ q (n - 4) (by omega) ξ (wordSumN u)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h2 := lemma_biased_feynman_kac_two_step hq hq3 hρ0 hρ1 m ξ
  have hsumm_g := summable_geomBiased hρ0 hρ1
  let e1 : (ℕ × ℕ) × (Fin 2 → ℕ) ≃ (Fin 4 → ℕ) :=
    { toFun := fun ⟨⟨a, b⟩, v⟩ => Fin.cons a (Fin.cons b v)
      invFun := fun u => ((u 0, u 1), fun i => u i.succ.succ)
      left_inv := fun ⟨⟨a, b⟩, v⟩ => by
        refine Prod.ext (Prod.ext rfl rfl) (funext fun i => ?_)
        fin_cases i <;> rfl
      right_inv := fun u => by ext i; fin_cases i <;> rfl }
  have hsumm_u : Summable (fun u : Fin 4 → ℕ =>
      wordWeightB ρ u * twoStepWeightQ q (m + 2) ξ (u 0) (u 1) *
        FBiased q ρ (m + 2 - 4) (shiftFreqQ q (m + 2 - 4) (by omega) ξ (wordSumN u))) :=
    Summable.of_nonneg_of_le
      (fun u => mul_nonneg (mul_nonneg (wordWeightB_nonneg hρ0 hρ1 u) (twoStepWeightQ_nonneg hq3 _ _ _ _))
        (FBiased_nonneg q ρ _ _))
      (fun u => by
        have h1 : twoStepWeightQ q (m + 2) ξ (u 0) (u 1) *
            FBiased q ρ (m + 2 - 4) (shiftFreqQ q (m + 2 - 4) (by omega) ξ (wordSumN u)) ≤ 1 :=
          (mul_le_of_le_one_left (FBiased_nonneg q ρ _ _) (twoStepWeightQ_le_one hq3 _ _ _ _)).trans
            (FBiased_le_one hρ0 hρ1 _ _)
        calc wordWeightB ρ u * twoStepWeightQ q (m + 2) ξ (u 0) (u 1) * _
            = wordWeightB ρ u * (twoStepWeightQ q (m + 2) ξ (u 0) (u 1) * _) := by ring
          _ ≤ wordWeightB ρ u := mul_le_of_le_one_right (wordWeightB_nonneg hρ0 hρ1 u) h1)
      (summable_wordWeightB hρ0 hρ1 4)
  have hsumm_e1 : Summable (fun p : (ℕ × ℕ) × (Fin 2 → ℕ) =>
      wordWeightB ρ (e1 p) * twoStepWeightQ q (m + 2) ξ (e1 p 0) (e1 p 1) *
        FBiased q ρ (m + 2 - 4) (shiftFreqQ q (m + 2 - 4) (by omega) ξ (wordSumN (e1 p)))) :=
    (e1.summable_iff (f := fun u : Fin 4 → ℕ =>
      wordWeightB ρ u * twoStepWeightQ q (m + 2) ξ (u 0) (u 1) *
        FBiased q ρ (m + 2 - 4) (shiftFreqQ q (m + 2 - 4) (by omega) ξ (wordSumN u)))).mpr hsumm_u
  rw [← e1.tsum_eq, hsumm_e1.tsum_prod]
  have hstep_p : ∀ p : ℕ × ℕ,
      geomBiased ρ p.1 * geomBiased ρ p.2 * twoStepWeightQ q (m + 2) ξ p.1 p.2 *
        FBiased q ρ m (shiftFreqQ q m (by omega) ξ (p.1 + p.2 + 2)) ≤
      ∑' v : Fin 2 → ℕ, wordWeightB ρ (e1 (p, v)) * twoStepWeightQ q (m + 2) ξ (e1 (p, v) 0) (e1 (p, v) 1) *
        FBiased q ρ (m + 2 - 4) (shiftFreqQ q (m + 2 - 4) (by omega) ξ (wordSumN (e1 (p, v)))) := by
    rintro ⟨a, b⟩
    have h2b := FBiased_k_step_le hq hρ0 hρ1 2 m (by omega) (shiftFreqQ q m (by omega) ξ (a + b + 2))
    calc geomBiased ρ a * geomBiased ρ b * twoStepWeightQ q (m + 2) ξ a b *
          FBiased q ρ m (shiftFreqQ q m (by omega) ξ (a + b + 2))
        ≤ geomBiased ρ a * geomBiased ρ b * twoStepWeightQ q (m + 2) ξ a b *
          ∑' v : Fin 2 → ℕ, wordWeightB ρ v *
            FBiased q ρ (m - 2) (shiftFreqQ q (m - 2) (by omega)
              (shiftFreqQ q m (by omega) ξ (a + b + 2)) (wordSumN v)) :=
          mul_le_mul_of_nonneg_left h2b
            (mul_nonneg (mul_nonneg (geomBiased_nonneg hρ0 hρ1 a) (geomBiased_nonneg hρ0 hρ1 b))
              (twoStepWeightQ_nonneg hq3 _ _ _ _))
      _ = ∑' v : Fin 2 → ℕ, (geomBiased ρ a * geomBiased ρ b * twoStepWeightQ q (m + 2) ξ a b) *
            (wordWeightB ρ v * FBiased q ρ (m - 2) (shiftFreqQ q (m - 2) (by omega)
              (shiftFreqQ q m (by omega) ξ (a + b + 2)) (wordSumN v))) := tsum_mul_left.symm
      _ = ∑' v : Fin 2 → ℕ, wordWeightB ρ (e1 ((a, b), v)) *
            twoStepWeightQ q (m + 2) ξ (e1 ((a, b), v) 0) (e1 ((a, b), v) 1) *
            FBiased q ρ (m + 2 - 4) (shiftFreqQ q (m + 2 - 4) (by omega) ξ (wordSumN (e1 ((a, b), v)))) := by
          refine tsum_congr fun v => ?_
          have hw : wordWeightB ρ (e1 ((a, b), v)) = geomBiased ρ a * geomBiased ρ b * wordWeightB ρ v := by
            change wordWeightB ρ (Fin.cons a (Fin.cons b v)) = _
            rw [wordWeightB_cons, wordWeightB_cons]; ring
          have hS : wordSumN (e1 ((a, b), v)) = a + b + 2 + wordSumN v := by
            change wordSumN (Fin.cons a (Fin.cons b v)) = _
            rw [wordSumN_cons, wordSumN_cons]; omega
          have h0 : e1 ((a, b), v) 0 = a := rfl
          have h1 : e1 ((a, b), v) 1 = b := rfl
          rw [hw, h0, h1, shiftFreqQ_comp hq]
          have hF : FBiased q ρ (m - 2) (shiftFreqQ q (m - 2) (by omega) ξ (a + b + 2 + wordSumN v)) =
              FBiased q ρ (m + 2 - 4) (shiftFreqQ q (m + 2 - 4) (by omega) ξ (wordSumN (e1 ((a, b), v)))) :=
            FBiased_shiftFreqQ_congr ρ (by omega) (by omega) (by omega) ξ _ _ hS.symm
          rw [hF]; ring
  have hsumm_lhs : Summable (fun p : ℕ × ℕ => geomBiased ρ p.1 * geomBiased ρ p.2 *
      twoStepWeightQ q (m + 2) ξ p.1 p.2 * FBiased q ρ m (shiftFreqQ q m (by omega) ξ (p.1 + p.2 + 2))) :=
    Summable.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (mul_nonneg (geomBiased_nonneg hρ0 hρ1 _) (geomBiased_nonneg hρ0 hρ1 _))
        (twoStepWeightQ_nonneg hq3 _ _ _ _)) (FBiased_nonneg q ρ _ _))
      (fun p => by
        have h1 : twoStepWeightQ q (m + 2) ξ p.1 p.2 * FBiased q ρ m (shiftFreqQ q m (by omega) ξ (p.1 + p.2 + 2)) ≤ 1 :=
          (mul_le_of_le_one_left (FBiased_nonneg q ρ _ _) (twoStepWeightQ_le_one hq3 _ _ _ _)).trans
            (FBiased_le_one hρ0 hρ1 _ _)
        calc _ = geomBiased ρ p.1 * geomBiased ρ p.2 * (twoStepWeightQ q (m + 2) ξ p.1 p.2 * _) := by ring
          _ ≤ geomBiased ρ p.1 * geomBiased ρ p.2 :=
            mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg hρ0 hρ1 _) (geomBiased_nonneg hρ0 hρ1 _)) h1)
      (Summable.mul_of_nonneg hsumm_g hsumm_g (geomBiased_nonneg hρ0 hρ1) (geomBiased_nonneg hρ0 hρ1))
  have hsumm_rhs2 : Summable (fun p : ℕ × ℕ => ∑' v : Fin 2 → ℕ,
      wordWeightB ρ (e1 (p, v)) * twoStepWeightQ q (m + 2) ξ (e1 (p, v) 0) (e1 (p, v) 1) *
        FBiased q ρ (m + 2 - 4) (shiftFreqQ q (m + 2 - 4) (by omega) ξ (wordSumN (e1 (p, v))))) := by
    refine Summable.of_nonneg_of_le
      (fun p => tsum_nonneg fun v => mul_nonneg (mul_nonneg (wordWeightB_nonneg hρ0 hρ1 _)
        (twoStepWeightQ_nonneg hq3 _ _ _ _)) (FBiased_nonneg q ρ _ _))
      (fun ⟨a, b⟩ => ?_)
      (Summable.mul_of_nonneg hsumm_g hsumm_g (geomBiased_nonneg hρ0 hρ1) (geomBiased_nonneg hρ0 hρ1))
    calc ∑' v : Fin 2 → ℕ, wordWeightB ρ (e1 ((a, b), v)) * _ * _
        ≤ ∑' v : Fin 2 → ℕ, (geomBiased ρ a * geomBiased ρ b) * wordWeightB ρ v :=
          Summable.tsum_le_tsum (fun v => by
            have hw : wordWeightB ρ (e1 ((a, b), v)) = geomBiased ρ a * geomBiased ρ b * wordWeightB ρ v := by
              change wordWeightB ρ (Fin.cons a (Fin.cons b v)) = _
              rw [wordWeightB_cons, wordWeightB_cons]; ring
            have h1 : twoStepWeightQ q (m + 2) ξ (e1 ((a, b), v) 0) (e1 ((a, b), v) 1) *
                FBiased q ρ (m + 2 - 4) (shiftFreqQ q (m + 2 - 4) (by omega) ξ (wordSumN (e1 ((a, b), v)))) ≤ 1 :=
              (mul_le_of_le_one_left (FBiased_nonneg q ρ _ _) (twoStepWeightQ_le_one hq3 _ _ _ _)).trans
                (FBiased_le_one hρ0 hρ1 _ _)
            calc wordWeightB ρ (e1 ((a, b), v)) * _ * _
                = (geomBiased ρ a * geomBiased ρ b * wordWeightB ρ v) *
                  (twoStepWeightQ q (m + 2) ξ (e1 ((a, b), v) 0) (e1 ((a, b), v) 1) * _) := by rw [hw]; ring
              _ ≤ geomBiased ρ a * geomBiased ρ b * wordWeightB ρ v :=
                  mul_le_of_le_one_right (mul_nonneg (mul_nonneg (geomBiased_nonneg hρ0 hρ1 a)
                    (geomBiased_nonneg hρ0 hρ1 b)) (wordWeightB_nonneg hρ0 hρ1 v)) h1)
            (hsumm_e1.prod_factor (a, b)) ((summable_wordWeightB hρ0 hρ1 2).mul_left _)
      _ = geomBiased ρ a * geomBiased ρ b := by rw [tsum_mul_left, tsum_wordWeightB hρ0 hρ1, mul_one]
  exact h2.trans (Summable.tsum_le_tsum hstep_p hsumm_lhs hsumm_rhs2)

/-- Product weight on `L` length-4 blocks. -/
noncomputable def blockWeightB (ρ : ℝ) {L : ℕ} (v : Fin L → (Fin 4 → ℕ)) : ℝ :=
  ∏ i : Fin L, wordWeightB ρ (v i)

/-- Total valuation sum across `L` length-4 blocks. -/
def blockSumN {L : ℕ} (v : Fin L → (Fin 4 → ℕ)) : ℕ :=
  ∑ i : Fin L, wordSumN (v i)

/-- Valuation sum strictly before block `i : Fin L`. -/
def blockPrefixSumN {L : ℕ} (v : Fin L → (Fin 4 → ℕ)) (i : Fin L) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin L => t < i), wordSumN (v t)

/-- Active `(1, 2)` or `(2, 1)` pair predicate on a length-4 block. -/
def isActiveBlockN (u : Fin 4 → ℕ) : Prop :=
  (u 0 = 0 ∧ u 1 = 1) ∨ (u 0 = 1 ∧ u 1 = 0)

lemma blockWeightB_nonneg {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {L : ℕ} (v : Fin L → (Fin 4 → ℕ)) :
    0 ≤ blockWeightB ρ v :=
  Finset.prod_nonneg fun i _ => wordWeightB_nonneg hρ0 hρ1 (v i)

lemma blockWeightB_cons (ρ : ℝ) {L : ℕ} (u : Fin 4 → ℕ) (v : Fin L → (Fin 4 → ℕ)) :
    blockWeightB ρ (Fin.cons u v) = wordWeightB ρ u * blockWeightB ρ v := by
  unfold blockWeightB; rw [Fin.prod_univ_succ]; rfl

lemma blockSumN_cons {L : ℕ} (u : Fin 4 → ℕ) (v : Fin L → (Fin 4 → ℕ)) :
    blockSumN (Fin.cons u v) = wordSumN u + blockSumN v := by
  unfold blockSumN; rw [Fin.sum_univ_succ]; rfl

lemma blockPrefixSumN_cons_zero {L : ℕ} (u : Fin 4 → ℕ) (v : Fin L → (Fin 4 → ℕ)) :
    blockPrefixSumN (Fin.cons u v) 0 = 0 := by
  unfold blockPrefixSumN
  have : Finset.univ.filter (fun t : Fin (L + 1) => t < 0) = ∅ := by ext t; simp
  rw [this, Finset.sum_empty]

lemma blockPrefixSumN_cons_succ {L : ℕ} (u : Fin 4 → ℕ) (v : Fin L → (Fin 4 → ℕ)) (i : Fin L) :
    blockPrefixSumN (Fin.cons u v) i.succ = wordSumN u + blockPrefixSumN v i := by
  unfold blockPrefixSumN
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.succ_pos, ↓reduceIte, Fin.cons_zero, Fin.succ_lt_succ_iff, Fin.cons_succ]

lemma blockPrefixSumN_le_blockSumN {L : ℕ} (v : Fin L → (Fin 4 → ℕ)) (i : Fin L) :
    blockPrefixSumN v i ≤ blockSumN v :=
  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

lemma blockPrefixSumN_gap {L : ℕ} (v : Fin L → (Fin 4 → ℕ)) {i₁ i₂ : Fin L} (h : i₁ < i₂) :
    blockPrefixSumN v i₁ + 4 ≤ blockPrefixSumN v i₂ := by
  unfold blockPrefixSumN
  have hsub : insert i₁ (Finset.univ.filter (fun t : Fin L => t < i₁)) ⊆
      Finset.univ.filter (fun t : Fin L => t < i₂) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with rfl | ht
    · exact h
    · exact ht.trans h
  have hnot : i₁ ∉ Finset.univ.filter (fun t : Fin L => t < i₁) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
  have hsum_le : wordSumN (v i₁) + ∑ t ∈ Finset.univ.filter (fun t : Fin L => t < i₁), wordSumN (v t) ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin L => t < i₂), wordSumN (v t) := by
    rw [← Finset.sum_insert (f := fun t : Fin L => wordSumN (v t)) hnot]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have h4 : 4 ≤ wordSumN (v i₁) := wordSumN_ge_len (v i₁)
  omega

lemma summable_blockWeightB_mul_pow {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht0 : 0 ≤ t) (ht : (1 - ρ) * t < 1) :
    ∀ L : ℕ,
      Summable (fun v : Fin L → (Fin 4 → ℕ) => blockWeightB ρ v * t ^ blockSumN v) ∧
      ∑' v : Fin L → (Fin 4 → ℕ), blockWeightB ρ v * t ^ blockSumN v =
        (ρ * t / (1 - (1 - ρ) * t)) ^ (4 * L) := by
  intro L
  induction L with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]; simp [blockWeightB, blockSumN]
  | succ L ih =>
    let e := Fin.consEquiv (fun _ : Fin (L + 1) => (Fin 4 → ℕ))
    obtain ⟨h4s, h4v⟩ := summable_wordWeightB_mul_pow hρ0 hρ1 ht0 ht 4
    obtain ⟨ihs, ihv⟩ := ih
    have hfun : (fun p : (Fin 4 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
        blockWeightB ρ (e p) * t ^ blockSumN (e p)) =
        fun p => (wordWeightB ρ p.1 * t ^ wordSumN p.1) * (blockWeightB ρ p.2 * t ^ blockSumN p.2) := by
      ext ⟨u, v⟩
      change blockWeightB ρ (Fin.cons (α := fun _ => Fin 4 → ℕ) u v) *
        t ^ blockSumN (Fin.cons (α := fun _ => Fin 4 → ℕ) u v) = _
      rw [blockWeightB_cons, blockSumN_cons, pow_add]; ring
    have hprod := summable_prod_mul_w
      (fun u : Fin 4 → ℕ => wordWeightB ρ u * t ^ wordSumN u)
      (fun v : Fin L → (Fin 4 → ℕ) => blockWeightB ρ v * t ^ blockSumN v) h4s ihs
      (fun u => mul_nonneg (wordWeightB_nonneg hρ0 hρ1 u) (pow_nonneg ht0 _))
      (fun v => mul_nonneg (blockWeightB_nonneg hρ0 hρ1 v) (pow_nonneg ht0 _))
    have hsum : Summable (fun v : Fin (L + 1) → (Fin 4 → ℕ) => blockWeightB ρ v * t ^ blockSumN v) := by
      rw [← e.summable_iff]
      change Summable (fun p => blockWeightB ρ (e p) * t ^ blockSumN (e p))
      rw [hfun]; exact hprod
    refine ⟨hsum, ?_⟩
    rw [← e.tsum_eq, hfun, ← h4s.tsum_mul_tsum ihs hprod, h4v, ihv, ← pow_add]
    congr 1; omega

lemma summable_blockWeightB {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) :
    Summable (blockWeightB ρ (L := L)) := by
  simpa using (summable_blockWeightB_mul_pow hρ0 hρ1 (t := 1) (by norm_num) (by linarith) L).1

lemma tsum_blockWeightB {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) :
    ∑' v : Fin L → (Fin 4 → ℕ), blockWeightB ρ v = 1 := by
  have h := (summable_blockWeightB_mul_pow hρ0 hρ1 (t := 1) (by norm_num) (by linarith) L).2
  have hne : ρ ≠ 0 := hρ0.ne'
  simp only [one_pow, mul_one] at h
  rw [h]
  have h1 : ρ / (1 - (1 - ρ)) = 1 := by field_simp [hne]; ring
  rw [h1, one_pow]

lemma tsum_wordWeightB_active_four {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Summable (fun u : Fin 4 → ℕ => wordWeightB ρ u * (if isActiveBlockN u then α else 1)) ∧
    ∑' u : Fin 4 → ℕ, wordWeightB ρ u * (if isActiveBlockN u then α else 1) =
      1 - 2 * ρ ^ 2 * (1 - ρ) * (1 - α) := by
  have hsumm : Summable (fun u : Fin 4 → ℕ => wordWeightB ρ u * (if isActiveBlockN u then α else 1)) :=
    Summable.of_nonneg_of_le
      (fun u => mul_nonneg (wordWeightB_nonneg hρ0 hρ1 u) (by split_ifs <;> linarith))
      (fun u => mul_le_of_le_one_right (wordWeightB_nonneg hρ0 hρ1 u) (by split_ifs <;> linarith))
      (summable_wordWeightB hρ0 hρ1 4)
  refine ⟨hsumm, ?_⟩
  let e : (ℕ × ℕ) × (Fin 2 → ℕ) ≃ (Fin 4 → ℕ) :=
    { toFun := fun ⟨⟨a, b⟩, w⟩ => Fin.cons a (Fin.cons b w)
      invFun := fun u => ((u 0, u 1), fun i => u i.succ.succ)
      left_inv := fun ⟨⟨a, b⟩, w⟩ => by
        refine Prod.ext (Prod.ext rfl rfl) (funext fun i => ?_)
        fin_cases i <;> rfl
      right_inv := fun u => by ext i; fin_cases i <;> rfl }
  have hsumm_g := summable_geomBiased hρ0 hρ1
  have hfun : (fun p : (ℕ × ℕ) × (Fin 2 → ℕ) =>
      wordWeightB ρ (e p) * (if isActiveBlockN (e p) then α else 1)) =
      fun p => (geomBiased ρ p.1.1 * geomBiased ρ p.1.2 *
        (if (p.1.1 = 0 ∧ p.1.2 = 1) ∨ (p.1.1 = 1 ∧ p.1.2 = 0) then α else 1)) * wordWeightB ρ p.2 := by
    ext ⟨⟨a, b⟩, w⟩
    change wordWeightB ρ (Fin.cons a (Fin.cons b w)) * (if isActiveBlockN (Fin.cons a (Fin.cons b w)) then α else 1) = _
    rw [wordWeightB_cons, wordWeightB_cons]
    have hact : isActiveBlockN (Fin.cons a (Fin.cons b w)) ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := Iff.rfl
    by_cases h : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
    · rw [ite_eq_left (hact.mpr h), ite_eq_left h]; ring
    · rw [ite_eq_right (fun h' => h (hact.mp h')), ite_eq_right h]; ring
  have hs1 : Summable (fun p : ℕ × ℕ => geomBiased ρ p.1 * geomBiased ρ p.2 *
      (if (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0) then α else 1)) :=
    Summable.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (geomBiased_nonneg hρ0 hρ1 _) (geomBiased_nonneg hρ0 hρ1 _))
        (by split_ifs <;> linarith))
      (fun p => mul_le_of_le_one_right (mul_nonneg (geomBiased_nonneg hρ0 hρ1 _) (geomBiased_nonneg hρ0 hρ1 _))
        (by split_ifs <;> linarith))
      (Summable.mul_of_nonneg hsumm_g hsumm_g (geomBiased_nonneg hρ0 hρ1) (geomBiased_nonneg hρ0 hρ1))
  have hprod := summable_prod_mul_w
    (fun p : ℕ × ℕ => geomBiased ρ p.1 * geomBiased ρ p.2 *
      (if (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0) then α else 1))
    (wordWeightB ρ (k := 2)) hs1 (summable_wordWeightB hρ0 hρ1 2)
    (fun p => mul_nonneg (mul_nonneg (geomBiased_nonneg hρ0 hρ1 _) (geomBiased_nonneg hρ0 hρ1 _))
      (by split_ifs <;> linarith))
    (wordWeightB_nonneg hρ0 hρ1)
  rw [← e.tsum_eq, hfun, ← hs1.tsum_mul_tsum (summable_wordWeightB hρ0 hρ1 2) hprod,
    tsum_wordWeightB hρ0 hρ1 2, mul_one]
  let pair : Finset (ℕ × ℕ) := {(0, 1), (1, 0)}
  have hrew : (fun p : ℕ × ℕ => geomBiased ρ p.1 * geomBiased ρ p.2 *
      (if (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0) then α else 1)) =
      fun p => geomBiased ρ p.1 * geomBiased ρ p.2 -
        (if p ∈ pair then geomBiased ρ p.1 * geomBiased ρ p.2 * (1 - α) else 0) := by
    ext p
    by_cases hp : p ∈ pair
    · have hor : (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0) := by
        simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp
      rw [ite_eq_left hor, ite_eq_left hp]; ring
    · have hnot : ¬ ((p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0)) := by
        intro h; apply hp
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_insert_self _ _ |> fun hm => by rwa [show p = (0, 1) by ext <;> assumption]
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun hm => by rwa [show p = (1, 0) by ext <;> assumption]
      rw [ite_eq_right hnot, ite_eq_right hp]; ring
  rw [hrew]
  have hs_all := Summable.mul_of_nonneg hsumm_g hsumm_g (geomBiased_nonneg hρ0 hρ1) (geomBiased_nonneg hρ0 hρ1)
  have hs_pair : Summable (fun p : ℕ × ℕ => if p ∈ pair then geomBiased ρ p.1 * geomBiased ρ p.2 * (1 - α) else 0) :=
    summable_of_ne_finset_zero (s := pair) (fun p hp => ite_eq_right hp)
  rw [hs_all.tsum_sub hs_pair, ← hsumm_g.tsum_mul_tsum hsumm_g hs_all,
    tsum_geomBiased hρ0 hρ1, mul_one, tsum_eq_sum (s := pair) (fun p hp => ite_eq_right hp)]
  have hne : ((0, 1) : ℕ × ℕ) ≠ (1, 0) := by decide
  simp only [pair, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
    Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte]
  unfold geomBiased; ring

lemma tsum_blockWeightB_active_prod {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ L : ℕ,
      Summable (fun v : Fin L → (Fin 4 → ℕ) =>
        blockWeightB ρ v * ∏ i : Fin L, (if isActiveBlockN (v i) then α else 1)) ∧
      ∑' v : Fin L → (Fin 4 → ℕ),
        blockWeightB ρ v * ∏ i : Fin L, (if isActiveBlockN (v i) then α else 1) =
        (1 - 2 * ρ ^ 2 * (1 - ρ) * (1 - α)) ^ L := by
  intro L
  induction L with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]; simp [blockWeightB]
  | succ L ih =>
    let e := Fin.consEquiv (fun _ : Fin (L + 1) => (Fin 4 → ℕ))
    obtain ⟨h4s, h4v⟩ := tsum_wordWeightB_active_four hρ0 hρ1 hα0 hα1
    obtain ⟨ihs, ihv⟩ := ih
    have hfun : (fun p : (Fin 4 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
        blockWeightB ρ (e p) * ∏ i : Fin (L + 1), (if isActiveBlockN (e p i) then α else 1)) =
        fun p => (wordWeightB ρ p.1 * (if isActiveBlockN p.1 then α else 1)) *
          (blockWeightB ρ p.2 * ∏ i : Fin L, (if isActiveBlockN (p.2 i) then α else 1)) := by
      ext ⟨u, v⟩
      change blockWeightB ρ (Fin.cons (α := fun _ => Fin 4 → ℕ) u v) *
        ∏ i : Fin (L + 1), (if isActiveBlockN (Fin.cons (α := fun _ => Fin 4 → ℕ) u v i) then α else 1) = _
      rw [blockWeightB_cons, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]; ring
    have hprod := summable_prod_mul_w
      (fun u : Fin 4 → ℕ => wordWeightB ρ u * (if isActiveBlockN u then α else 1))
      (fun v : Fin L → (Fin 4 → ℕ) => blockWeightB ρ v * ∏ i : Fin L, (if isActiveBlockN (v i) then α else 1))
      h4s ihs
      (fun u => mul_nonneg (wordWeightB_nonneg hρ0 hρ1 u) (by split_ifs <;> linarith))
      (fun v => mul_nonneg (blockWeightB_nonneg hρ0 hρ1 v)
        (Finset.prod_nonneg fun i _ => by split_ifs <;> linarith))
    have hsum : Summable (fun v : Fin (L + 1) → (Fin 4 → ℕ) =>
        blockWeightB ρ v * ∏ i : Fin (L + 1), (if isActiveBlockN (v i) then α else 1)) := by
      rw [← e.summable_iff]
      change Summable (fun p => blockWeightB ρ (e p) *
        ∏ i : Fin (L + 1), (if isActiveBlockN (e p i) then α else 1))
      rw [hfun]; exact hprod
    refine ⟨hsum, ?_⟩
    rw [← e.tsum_eq, hfun, ← h4s.tsum_mul_tsum ihs hprod, h4v, ihv, ← pow_succ']

private lemma prod_le_one_of_nonneg_w {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    exact (mul_le_of_le_one_left hs0 ha1).trans hs1

private lemma prod_le_prod_of_nonneg_w {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hsle := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsle hs0 (ha0.trans hag)

/-- Iterated `L`-block biased Feynman–Kac inequality (`4 * L` steps). -/
lemma FBiased_blocks_le {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ L : ℕ, ∀ n m_bot : ℕ, 1 ≤ m_bot → m_bot + 4 * L ≤ n →
      ∀ ξ : ZMod (q ^ n), ¬ q ∣ ξ.val →
      FBiased q ρ n ξ ≤
        ∑' v : Fin L → (Fin 4 → ℕ),
          blockWeightB ρ v *
            (∏ i : Fin L, twoStepWeightQ q (n - 4 * i.val)
              (shiftFreqQ q (n - 4 * i.val) (by omega) ξ (blockPrefixSumN v i)) (v i 0) (v i 1)) *
            MBiased q hq3 ρ m_bot := by
  intro L
  induction L with
  | zero =>
    intro n m_bot hbot hle ξ hξ
    rw [tsum_fintype]
    simp only [Finset.univ_unique, Finset.sum_singleton, blockWeightB, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, one_mul]
    exact (FBiased_le_MBiased hq3 ρ (by omega) hξ).trans (MBiased_antitone hq hq3 hρ0 hρ1 (by omega))
  | succ L ih =>
    intro n m_bot hbot hle ξ hξ
    have h4 := FBiased_four_step_le hq hq3 hρ0 hρ1 (by omega : 4 ≤ n) ξ
    let e := Fin.consEquiv (fun _ : Fin (L + 1) => (Fin 4 → ℕ))
    have hsumm_v : Summable (fun v : Fin (L + 1) → (Fin 4 → ℕ) =>
        blockWeightB ρ v *
          (∏ i : Fin (L + 1), twoStepWeightQ q (n - 4 * i.val)
            (shiftFreqQ q (n - 4 * i.val) (by omega) ξ (blockPrefixSumN v i)) (v i 0) (v i 1)) *
          MBiased q hq3 ρ m_bot) := by
      refine Summable.of_nonneg_of_le
        (fun v => mul_nonneg (mul_nonneg (blockWeightB_nonneg hρ0 hρ1 v)
          (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg hq3 _ _ _ _)) (MBiased_nonneg hq3 ρ m_bot))
        (fun v => by
          have hp := prod_le_one_of_nonneg_w (Finset.univ : Finset (Fin (L + 1)))
            (fun i : Fin (L + 1) => twoStepWeightQ q (n - 4 * i.val)
              (shiftFreqQ q (n - 4 * i.val) (by omega) ξ (blockPrefixSumN v i)) (v i 0) (v i 1))
            (fun i _ => twoStepWeightQ_nonneg hq3 _ _ _ _) (fun i _ => twoStepWeightQ_le_one hq3 _ _ _ _)
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (blockWeightB_nonneg hρ0 hρ1 v) hp)
            (MBiased_nonneg hq3 ρ m_bot))
        ((summable_blockWeightB hρ0 hρ1 (L + 1)).mul_right (MBiased q hq3 ρ m_bot))
    have hsumm_e : Summable (fun p : (Fin 4 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
        blockWeightB ρ (e p) *
          (∏ i : Fin (L + 1), twoStepWeightQ q (n - 4 * i.val)
            (shiftFreqQ q (n - 4 * i.val) (by omega) ξ (blockPrefixSumN (e p) i)) (e p i 0) (e p i 1)) *
          MBiased q hq3 ρ m_bot) :=
      (e.summable_iff (f := fun v : Fin (L + 1) → (Fin 4 → ℕ) =>
        blockWeightB ρ v *
          (∏ i : Fin (L + 1), twoStepWeightQ q (n - 4 * i.val)
            (shiftFreqQ q (n - 4 * i.val) (by omega) ξ (blockPrefixSumN v i)) (v i 0) (v i 1)) *
          MBiased q hq3 ρ m_bot)).mpr hsumm_v
    rw [← e.tsum_eq, hsumm_e.tsum_prod]
    have hstep_u : ∀ u : Fin 4 → ℕ,
        wordWeightB ρ u * twoStepWeightQ q n ξ (u 0) (u 1) *
          FBiased q ρ (n - 4) (shiftFreqQ q (n - 4) (by omega) ξ (wordSumN u)) ≤
        ∑' v : Fin L → (Fin 4 → ℕ),
          blockWeightB ρ (e (u, v)) *
            (∏ i : Fin (L + 1), twoStepWeightQ q (n - 4 * i.val)
              (shiftFreqQ q (n - 4 * i.val) (by omega) ξ (blockPrefixSumN (e (u, v)) i))
              (e (u, v) i 0) (e (u, v) i 1)) *
            MBiased q hq3 ρ m_bot := by
      intro u
      have hih := ih (n - 4) m_bot hbot (by omega) (shiftFreqQ q (n - 4) (by omega) ξ (wordSumN u))
        (shiftFreqQ_not_dvd_q hq (by omega) (by omega) hξ _)
      calc wordWeightB ρ u * twoStepWeightQ q n ξ (u 0) (u 1) *
            FBiased q ρ (n - 4) (shiftFreqQ q (n - 4) (by omega) ξ (wordSumN u))
          ≤ wordWeightB ρ u * twoStepWeightQ q n ξ (u 0) (u 1) *
            ∑' v : Fin L → (Fin 4 → ℕ),
              blockWeightB ρ v *
                (∏ i : Fin L, twoStepWeightQ q (n - 4 - 4 * i.val)
                  (shiftFreqQ q (n - 4 - 4 * i.val) (by omega)
                    (shiftFreqQ q (n - 4) (by omega) ξ (wordSumN u)) (blockPrefixSumN v i))
                  (v i 0) (v i 1)) * MBiased q hq3 ρ m_bot :=
            mul_le_mul_of_nonneg_left hih (mul_nonneg (wordWeightB_nonneg hρ0 hρ1 u) (twoStepWeightQ_nonneg hq3 _ _ _ _))
        _ = ∑' v : Fin L → (Fin 4 → ℕ),
              (wordWeightB ρ u * twoStepWeightQ q n ξ (u 0) (u 1)) *
              (blockWeightB ρ v *
                (∏ i : Fin L, twoStepWeightQ q (n - 4 - 4 * i.val)
                  (shiftFreqQ q (n - 4 - 4 * i.val) (by omega)
                    (shiftFreqQ q (n - 4) (by omega) ξ (wordSumN u)) (blockPrefixSumN v i))
                  (v i 0) (v i 1)) * MBiased q hq3 ρ m_bot) := tsum_mul_left.symm
        _ = ∑' v : Fin L → (Fin 4 → ℕ),
              blockWeightB ρ (e (u, v)) *
                (∏ i : Fin (L + 1), twoStepWeightQ q (n - 4 * i.val)
                  (shiftFreqQ q (n - 4 * i.val) (by omega) ξ (blockPrefixSumN (e (u, v)) i))
                  (e (u, v) i 0) (e (u, v) i 1)) * MBiased q hq3 ρ m_bot := by
            refine tsum_congr fun v => ?_
            let wv : Fin (L + 1) → (Fin 4 → ℕ) := Fin.cons (α := fun _ => Fin 4 → ℕ) u v
            change (wordWeightB ρ u * twoStepWeightQ q n ξ (u 0) (u 1)) * _ =
              blockWeightB ρ wv *
                (∏ i : Fin (L + 1), twoStepWeightQ q (n - 4 * i.val)
                  (shiftFreqQ q (n - 4 * i.val) (by omega) ξ (blockPrefixSumN wv i))
                  (wv i 0) (wv i 1)) * MBiased q hq3 ρ m_bot
            rw [show blockWeightB ρ wv = wordWeightB ρ u * blockWeightB ρ v from blockWeightB_cons ρ u v,
              Fin.prod_univ_succ]
            simp only [wv, Fin.val_zero, blockPrefixSumN_cons_zero, Fin.cons_zero, Fin.cons_succ]
            have h0 : twoStepWeightQ q (n - 4 * 0) (shiftFreqQ q (n - 4 * 0) (by omega) ξ 0) (u 0) (u 1) =
                twoStepWeightQ q n ξ (u 0) (u 1) := by
              have hcongr0 : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n),
                  twoStepWeightQ q k₁ (shiftFreqQ q k₁ h₁ ξ 0) (u 0) (u 1) =
                  twoStepWeightQ q k₂ (shiftFreqQ q k₂ h₂ ξ 0) (u 0) (u 1) := by
                intro k₁ k₂ hk _ _; subst hk; rfl
              rw [hcongr0 (by omega : n - 4 * 0 = n) (by omega) le_rfl, shiftFreqQ_zero]
            have hprod_eq : ∏ i : Fin L, twoStepWeightQ q (n - 4 - 4 * i.val)
                  (shiftFreqQ q (n - 4 - 4 * i.val) (by omega)
                    (shiftFreqQ q (n - 4) (by omega) ξ (wordSumN u)) (blockPrefixSumN v i))
                  (v i 0) (v i 1) =
                ∏ i : Fin L, twoStepWeightQ q (n - 4 * i.succ.val)
                  (shiftFreqQ q (n - 4 * i.succ.val) (by omega) ξ
                    (blockPrefixSumN (Fin.cons (α := fun _ => Fin 4 → ℕ) u v) i.succ))
                  (v i 0) (v i 1) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [shiftFreqQ_comp hq, blockPrefixSumN_cons_succ]
              have hsub : n - 4 - 4 * i.val = n - 4 * i.succ.val := by simp [Fin.val_succ]; omega
              have hcongr : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n) (e : ℕ) (a b : ℕ),
                  twoStepWeightQ q k₁ (shiftFreqQ q k₁ h₁ ξ e) a b =
                  twoStepWeightQ q k₂ (shiftFreqQ q k₂ h₂ ξ e) a b := by
                intro k₁ k₂ hk _ _ _ _ _; subst hk; rfl
              exact hcongr hsub (by omega) (by omega) _ _ _
            rw [h0, hprod_eq]; ring
    have hsumm_lhs : Summable (fun u : Fin 4 → ℕ =>
        wordWeightB ρ u * twoStepWeightQ q n ξ (u 0) (u 1) *
          FBiased q ρ (n - 4) (shiftFreqQ q (n - 4) (by omega) ξ (wordSumN u))) :=
      Summable.of_nonneg_of_le
        (fun u => mul_nonneg (mul_nonneg (wordWeightB_nonneg hρ0 hρ1 u) (twoStepWeightQ_nonneg hq3 _ _ _ _))
          (FBiased_nonneg q ρ _ _))
        (fun u => by
          have h1 : twoStepWeightQ q n ξ (u 0) (u 1) *
              FBiased q ρ (n - 4) (shiftFreqQ q (n - 4) (by omega) ξ (wordSumN u)) ≤ 1 :=
            (mul_le_of_le_one_left (FBiased_nonneg q ρ _ _) (twoStepWeightQ_le_one hq3 _ _ _ _)).trans
              (FBiased_le_one hρ0 hρ1 _ _)
          calc _ = wordWeightB ρ u * (twoStepWeightQ q n ξ (u 0) (u 1) * _) := by ring
            _ ≤ wordWeightB ρ u := mul_le_of_le_one_right (wordWeightB_nonneg hρ0 hρ1 u) h1)
        (summable_wordWeightB hρ0 hρ1 4)
    have hsumm_rhs : Summable (fun u : Fin 4 → ℕ => ∑' v : Fin L → (Fin 4 → ℕ),
        blockWeightB ρ (e (u, v)) *
          (∏ i : Fin (L + 1), twoStepWeightQ q (n - 4 * i.val)
            (shiftFreqQ q (n - 4 * i.val) (by omega) ξ (blockPrefixSumN (e (u, v)) i))
            (e (u, v) i 0) (e (u, v) i 1)) * MBiased q hq3 ρ m_bot) := by
      refine Summable.of_nonneg_of_le
        (fun u => tsum_nonneg fun v => mul_nonneg (mul_nonneg (blockWeightB_nonneg hρ0 hρ1 _)
          (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg hq3 _ _ _ _)) (MBiased_nonneg hq3 ρ m_bot))
        (fun u => ?_) ((summable_wordWeightB hρ0 hρ1 4).mul_right (MBiased q hq3 ρ m_bot))
      calc ∑' v : Fin L → (Fin 4 → ℕ), blockWeightB ρ (e (u, v)) * _ * MBiased q hq3 ρ m_bot
          ≤ ∑' v : Fin L → (Fin 4 → ℕ), (wordWeightB ρ u * MBiased q hq3 ρ m_bot) * blockWeightB ρ v :=
            Summable.tsum_le_tsum (fun v => by
              have hw : blockWeightB ρ (e (u, v)) = wordWeightB ρ u * blockWeightB ρ v := blockWeightB_cons ρ u v
              have hp := prod_le_one_of_nonneg_w (Finset.univ : Finset (Fin (L + 1)))
                (fun i : Fin (L + 1) => twoStepWeightQ q (n - 4 * i.val)
                  (shiftFreqQ q (n - 4 * i.val) (by omega) ξ (blockPrefixSumN (e (u, v)) i))
                  (e (u, v) i 0) (e (u, v) i 1))
                (fun i _ => twoStepWeightQ_nonneg hq3 _ _ _ _) (fun i _ => twoStepWeightQ_le_one hq3 _ _ _ _)
              calc blockWeightB ρ (e (u, v)) * _ * MBiased q hq3 ρ m_bot
                  ≤ blockWeightB ρ (e (u, v)) * MBiased q hq3 ρ m_bot :=
                    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (blockWeightB_nonneg hρ0 hρ1 _) hp)
                      (MBiased_nonneg hq3 ρ m_bot)
                _ = (wordWeightB ρ u * MBiased q hq3 ρ m_bot) * blockWeightB ρ v := by rw [hw]; ring)
              (hsumm_e.prod_factor u) ((summable_blockWeightB hρ0 hρ1 L).mul_left _)
        _ = wordWeightB ρ u * MBiased q hq3 ρ m_bot := by
            rw [tsum_mul_left, tsum_blockWeightB hρ0 hρ1, mul_one]
    exact h4.trans (Summable.tsum_le_tsum hstep_u hsumm_lhs hsumm_rhs)

/-- Top-3-bit non-extremality + real error `< 1 / (16 * q)` forces `isFarQ q N ξ` for all odd `q ≥ 3`. -/
private lemma isFarQ_of_adelic_top3 {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {N E : ℕ} (_hN : 1 ≤ N) (hE : 3 ≤ E) (w : ℤ) (ξ : ZMod (q ^ N))
    (hy : yFreqQ q N ξ = (w : ZMod (q ^ N)) * invTwo (q ^ N) ^ E)
    (herr : |(w : ℝ)| / ((2 : ℝ) ^ E * (q : ℝ) ^ N) < 1 / (16 * (q : ℝ)))
    (htop : let q2 : ZMod (2 ^ E) := (w : ZMod (2 ^ E)) * invQ q hq E ^ N
      1 ≤ q2.val / 2 ^ (E - 3) ∧ q2.val / 2 ^ (E - 3) ≤ 6) :
    isFarQ q N ξ := by
  set qQ : ZMod (q ^ N) := (w : ZMod (q ^ N)) * invTwo (q ^ N) ^ E
  set q2 : ZMod (2 ^ E) := (w : ZMod (2 ^ E)) * invQ q hq E ^ N
  obtain ⟨z, hz⟩ := adelic_partial_fraction_odd_q hq N E w
  change (qQ.val : ℝ) / (q : ℝ) ^ N + (q2.val : ℝ) / (2 : ℝ) ^ E =
    (w : ℝ) / ((2 : ℝ) ^ E * (q : ℝ) ^ N) + (z : ℝ) at hz
  have h2E : 2 ^ E = 8 * 2 ^ (E - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, show 3 + (E - 3) = E by omega]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqNpos : (0 : ℝ) < (q : ℝ) ^ N := by positivity
  have hq2_lo : (1 / 8 : ℝ) ≤ (q2.val : ℝ) / (2 : ℝ) ^ E := by
    have h1 : 2 ^ (E - 3) ≤ q2.val := by
      have := htop.1
      have hdm := Nat.div_mul_le_self q2.val (2 ^ (E - 3))
      nlinarith
    have h1r : (2 : ℝ) ^ (E - 3) ≤ (q2.val : ℝ) := by exact_mod_cast h1
    have h2Er : (2 : ℝ) ^ E = 8 * (2 : ℝ) ^ (E - 3) := by exact_mod_cast h2E
    rw [div_le_div_iff₀ (by norm_num) h2pos, h2Er]; linarith
  have hq2_hi : (q2.val : ℝ) / (2 : ℝ) ^ E < 7 / 8 := by
    have h1 : q2.val < 7 * 2 ^ (E - 3) := by
      have hle6 : q2.val / 2 ^ (E - 3) ≤ 6 := htop.2
      have hdm := Nat.div_add_mod q2.val (2 ^ (E - 3))
      have hmod := Nat.mod_lt q2.val (by positivity : 0 < 2 ^ (E - 3))
      have hmul6 : 2 ^ (E - 3) * (q2.val / 2 ^ (E - 3)) ≤ 2 ^ (E - 3) * 6 :=
        Nat.mul_le_mul_left _ hle6
      omega
    have h1r : (q2.val : ℝ) < 7 * (2 : ℝ) ^ (E - 3) := by exact_mod_cast h1
    have h2Er : (2 : ℝ) ^ E = 8 * (2 : ℝ) ^ (E - 3) := by exact_mod_cast h2E
    rw [div_lt_div_iff₀ h2pos (by norm_num), h2Er]; linarith
  have hqQ_lo : (0 : ℝ) ≤ (qQ.val : ℝ) / (q : ℝ) ^ N := by positivity
  have hqQ_hi : (qQ.val : ℝ) / (q : ℝ) ^ N < 1 :=
    (div_lt_one hqNpos).mpr (by exact_mod_cast ZMod.val_lt qQ)
  have herr_abs : |(w : ℝ) / ((2 : ℝ) ^ E * (q : ℝ) ^ N)| < 1 / (16 * (q : ℝ)) := by
    rw [abs_div, abs_of_pos (mul_pos h2pos hqNpos)]; exact herr
  have h16q_le : 1 / (16 * (q : ℝ)) ≤ 1 / 48 := by
    have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have herr_lo : -(1 / (16 * (q : ℝ))) < (w : ℝ) / ((2 : ℝ) ^ E * (q : ℝ) ^ N) := (abs_lt.mp herr_abs).1
  have herr_hi : (w : ℝ) / ((2 : ℝ) ^ E * (q : ℝ) ^ N) < 1 / (16 * (q : ℝ)) := (abs_lt.mp herr_abs).2
  have hz_eq1 : z = 1 := by
    have hzr_lo : (0 : ℝ) < (z : ℝ) := by linarith
    have hzr_hi : (z : ℝ) < 2 := by linarith
    have hz1 : (0 : ℤ) < z := by exact_mod_cast hzr_lo
    have hz2 : z < 2 := by exact_mod_cast hzr_hi
    omega
  rw [hz_eq1, Int.cast_one] at hz
  have hmargin : 1 / (4 * (q : ℝ)) + 1 / (16 * (q : ℝ)) ≤ 1 / 8 := by
    have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hsum : 1 / (4 * (q : ℝ)) + 1 / (16 * (q : ℝ)) = 5 / (16 * (q : ℝ)) := by
      field_simp [hqpos.ne']; ring
    rw [hsum, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hqQ_ge : 1 / (4 * (q : ℝ)) ≤ (qQ.val : ℝ) / (q : ℝ) ^ N := by linarith
  have hqQ_le : (qQ.val : ℝ) / (q : ℝ) ^ N ≤ 1 - 1 / (4 * (q : ℝ)) := by linarith
  unfold isFarQ
  rw [hy]
  change q ^ N ≤ 4 * q * qQ.val ∧ 4 * q * qQ.val ≤ (4 * q - 1) * q ^ N
  constructor
  · have : (q : ℝ) ^ N ≤ 4 * (q : ℝ) * (qQ.val : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hqNpos] at hqQ_ge; linarith
    exact_mod_cast this
  · have h4q1 : ((4 * q - 1 : ℕ) : ℝ) = 4 * (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 4 * q)]; push_cast; rfl
    have hr : 4 * (q : ℝ) * (qQ.val : ℝ) ≤ (4 * (q : ℝ) - 1) * (q : ℝ) ^ N := by
      have h1 : 1 - 1 / (4 * (q : ℝ)) = (4 * (q : ℝ) - 1) / (4 * (q : ℝ)) := by
        field_simp [hqpos.ne']
      rw [h1, div_le_div_iff₀ hqNpos (by positivity)] at hqQ_le
      linarith
    have hr2 : ((4 * q * qQ.val : ℕ) : ℝ) ≤ (((4 * q - 1) * q ^ N : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, h4q1, Nat.cast_pow]; push_cast; linarith
    exact_mod_cast hr2

/-- Auxiliary inequality: `n ≤ 2^(n / 2)` for all `n ≥ 10`. -/
private lemma nat_le_two_pow_half_w : ∀ n : ℕ, 10 ≤ n → n ≤ 2 ^ (n / 2) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    by_cases he : k % 2 = 0
    · have h1 : (k + 1) / 2 = k / 2 := by omega
      have h2 : 2 ^ (k / 2) ≥ k + 1 := by
        have hstrong : ∀ m : ℕ, 5 ≤ m → 2 * m + 2 ≤ 2 ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ j hj ihj => rw [pow_succ]; omega
        have := hstrong (k / 2) (by omega)
        omega
      rw [h1]; omega
    · have h1 : (k + 1) / 2 = k / 2 + 1 := by omega
      rw [h1, pow_succ]; omega

set_option maxHeartbeats 2000000 in
/-- Single-block power contraction for EVERY odd `q ≥ 3` and EVERY supercritical `ρ ∈ (0, 1)`
with `ρ * Real.log q < Real.log 2`:
there exist `D ≥ 10`, `B_min`, `C₁ > 0`, `c_star > 0` such that for all `m` with `B_min ≤ Nat.log 2 m`,
`MBiased q hq3 ρ m ≤ C₁ * exp(-c_star * log m) * MBiased q hq3 ρ (m / D)`. -/
theorem block_contraction_biased {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hsup : ρ * Real.log (q : ℝ) < Real.log 2) :
    ∃ (D B_min : ℕ) (C₁ c_star : ℝ), 10 ≤ D ∧ 0 < C₁ ∧ 0 < c_star ∧
      ∀ m : ℕ, B_min ≤ Nat.log 2 m →
        MBiased q hq3 ρ m ≤ C₁ * Real.exp (-c_star * Real.log (m : ℝ)) * MBiased q hq3 ρ (m / D) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hv0 : 3 ≤ v0 q := v0_ge_three hq hq3
  have hη0 := ηQ_pos hq3 hρ0 hρ1
  have hηhalf := ηQ_lt_half hq3 hρ0 hρ1
  -- Fixed supercritical parameters depending ONLY on `(q, ρ)`
  set W0 : ℕ := 2 * (v0 q + 4)
  have hW0_even : W0 % 2 = 0 := by dsimp only [W0]; omega
  have hW0_ge : v0 q + 6 ≤ 1 + W0 := by dsimp only [W0]; omega
  set β : ℝ := (ρ + Real.log 2 / Real.log (q : ℝ)) / 2
  have hρ_lt_log : ρ < Real.log 2 / Real.log (q : ℝ) := (lt_div_iff₀ hlogq).mpr hsup
  have hρβ : ρ < β := by dsimp only [β]; linarith
  have hβ_lt_log : β < Real.log 2 / Real.log (q : ℝ) := by dsimp only [β]; linarith
  have hlog2_lt_logq : Real.log 2 < Real.log (q : ℝ) :=
    Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 2 < q))
  have hβ1 : β < 1 := by
    have : Real.log 2 / Real.log (q : ℝ) < 1 := (div_lt_one hlogq).mpr hlog2_lt_logq
    linarith
  set α_gap : ℝ := Real.log 2 - β * Real.log (q : ℝ)
  have hα_pos : 0 < α_gap := by
    dsimp only [α_gap]
    have := (lt_div_iff₀ hlogq).mp hβ_lt_log
    linarith
  obtain ⟨r_tail, hr_tail0, hr_tail1, htail_bound⟩ := biased_binom_upper_tail hρ0 hρβ hβ1
  -- Choose integer `D ≥ 10` with `4 / D ≤ α_gap / log 2`
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (4 * Real.log 2 / α_gap)
  set D : ℕ := max 10 D₀
  have hD10 : 10 ≤ D := le_max_left _ _
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD_gap : (4 : ℝ) / (D : ℝ) ≤ α_gap / Real.log 2 := by
    have hDgt : 4 * Real.log 2 / α_gap < (D : ℝ) :=
      lt_of_lt_of_le hD₀ (by exact_mod_cast le_max_right 10 D₀)
    rw [div_le_div_iff₀ hDpos hlog2]
    have := (div_lt_iff₀ hα_pos).mp hDgt
    linarith
  -- Choose `B_sum ≥ 4` such that `((2 - ρ) / 2)^B_sum * 2 ≤ 1 / 2`
  have hbase_t : 0 < (2 - ρ) / 2 ∧ (2 - ρ) / 2 < 1 := ⟨by linarith, by linarith⟩
  obtain ⟨B₀, hB₀⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hbase_t.2
  set B_sum : ℕ := max 4 B₀
  have hBsum4 : 4 ≤ B_sum := le_max_left _ _
  have hBsum_pow : ((2 - ρ) / 2) ^ B_sum * 2 ≤ 1 / 2 := by
    have h1 : ((2 - ρ) / 2) ^ B_sum ≤ ((2 - ρ) / 2) ^ B₀ :=
      pow_le_pow_of_le_one hbase_t.1.le hbase_t.2.le (le_max_right 4 B₀)
    linarith
  set C_L : ℕ := 16 * B_sum + 10
  have hCL_pos : 1 ≤ C_L := by dsimp only [C_L]; omega
  set q_act : ℝ := 1 - 3 / 4 * ηQ q ρ
  set r_sub1 : ℝ := 1 - ρ * ηQ q ρ
  set r_base : ℝ := max (max r_sub1 q_act) (1 / 2)
  have hr_base_ge_half : (1 / 2 : ℝ) ≤ r_base := le_max_right _ _
  have hr_base_pos : 0 < r_base := by linarith
  have hr_base_lt1 : r_base < 1 := by
    dsimp only [r_base, r_sub1, q_act]
    rw [max_lt_iff, max_lt_iff]
    exact ⟨⟨by nlinarith, by linarith⟩, by norm_num⟩
  have hqact_le : q_act ≤ r_base := (le_max_right _ _).trans (le_max_left _ _)
  have hrsub1_le : r_sub1 ≤ r_base := (le_max_left _ _).trans (le_max_left _ _)
  have h1subη_le : 1 - ηQ q ρ ≤ r_base := by
    have : 1 - ηQ q ρ ≤ r_sub1 := by dsimp only [r_sub1]; nlinarith
    exact this.trans hrsub1_le
  -- Choose `N_tail` with `r_tail^N_tail ≤ r_base`
  obtain ⟨N_tail, hN_tail⟩ := exists_pow_lt_of_lt_one hr_base_pos hr_tail1
  -- Choose `L_min ≥ max 20 (1 + W0)` so all 4 Subcase-2 error terms fit cleanly
  obtain ⟨N_err1, hN_err1⟩ := exists_nat_gt ((5 * Real.log (q : ℝ) + Real.log 4) / α_gap)
  obtain ⟨N_err2, hN_err2⟩ := exists_nat_gt (1 / (8 * ρ * (1 - ρ)))
  set L_min : ℕ := max (max 20 (1 + W0)) (max (2 * N_tail + 2) (max (2 * N_err1 + 2) (2 * N_err2 + 2)))
  have hLmin_20 : 20 ≤ L_min := (le_max_left _ _).trans (le_max_left _ _)
  have hLmin_W0 : 1 + W0 ≤ L_min := (le_max_right _ _).trans (le_max_left _ _)
  -- Subcase 2 contraction lemma specialized to our `(q, ρ)` parameters
  have hsubcase2 : ∀ {m m' : ℕ},
      (2 * D ≤ m) → (m - m / (2 * D) ≤ m') → (m' ≤ m) →
      ∀ {ξ : ZMod (q ^ m')}, ¬ q ∣ ξ.val →
      ∀ {u : ℤ}, u ≠ 0 → 4 * q * u.natAbs < q ^ m' → (u : ZMod (q ^ m')) = yFreqQ q m' ξ →
      ∀ {K : ℕ}, u.natAbs.factorization 2 = K →
      (L_min ≤ Nat.log 2 K / C_L) →
      (1 + W0 + 4 * (Nat.log 2 K / C_L) ≤ m / D) →
      FBiased q ρ m' ξ ≤ 4 * r_base ^ (Nat.log 2 K / C_L) * MBiased q hq3 ρ (m / D) := by
    intro m m' hm_2D hm'_lo hm'_hi ξ hξ u hu0 hu4q huy K huK hL_ge hL_small
    set m_bot : ℕ := m / D
    have hbot1 : 1 ≤ m_bot := by
      dsimp only [m_bot]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    set L : ℕ := Nat.log 2 K / C_L
    have hL_ge20 : 20 ≤ L := hLmin_20.trans hL_ge
    have hL_W0 : 1 + W0 ≤ L := hLmin_W0.trans hL_ge
    have hK_pos : 0 < K := by
      by_contra h0; have : K = 0 := by omega
      subst this; simp [L] at hL_ge20
    have h2powL_le_K : 2 ^ (C_L * L) ≤ K := by
      have hle : C_L * L ≤ Nat.log 2 K := Nat.mul_div_le (Nat.log 2 K) C_L
      calc 2 ^ (C_L * L) ≤ 2 ^ Nat.log 2 K := Nat.pow_le_pow_right (by decide) hle
        _ ≤ K := Nat.pow_log_le_self 2 (by omega)
    have h2L_le_K : 2 ^ L ≤ K :=
      (Nat.pow_le_pow_right (by decide) (by nlinarith : L ≤ C_L * L)).trans h2powL_le_K
    have hpow2_dvd : 2 ^ K ∣ u.natAbs := by rw [← huK]; exact Nat.ordProj_dvd u.natAbs 2
    obtain ⟨w, hw⟩ := Int.natCast_dvd.mpr hpow2_dvd
    have hmul_abs : u.natAbs = 2 ^ K * w.natAbs := by
      have := congrArg Int.natAbs hw; simpa [Int.natAbs_mul] using this
    have hw_odd : w.natAbs % 2 = 1 := by
      have hne : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu0
      have hnot2 : ¬ 2 ∣ w.natAbs := by
        intro h2w
        have h2K1 : 2 ^ (K + 1) ∣ u.natAbs := by
          obtain ⟨t, ht⟩ := h2w; refine ⟨t, ?_⟩; rw [hmul_abs, ht, pow_succ]; ring
        have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp h2K1
        omega
      omega
    have h2K_lt_qm' : 2 ^ K < q ^ m' := by
      have hw_pos : 1 ≤ w.natAbs := by omega
      have h2le : 2 ^ K ≤ u.natAbs := by rw [hmul_abs]; exact Nat.le_mul_of_pos_right _ hw_pos
      have hu_le : u.natAbs ≤ 4 * q * u.natAbs := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hK_log_lt : (K : ℝ) * Real.log 2 < (m' : ℝ) * Real.log (q : ℝ) := by
      have h1 : ((2 : ℝ) ^ K) < ((q : ℝ) ^ m') := by exact_mod_cast h2K_lt_qm'
      have h2 := Real.log_lt_log (by positivity) h1
      rwa [Real.log_pow, Real.log_pow] at h2
    have hm_bot_lt : m_bot + 1 ≤ m' := by
      have hdiv1 : m / (2 * D) ≤ m / D := Nat.div_le_div_left (by omega) (by omega)
      have hdiv2 : 10 * (m / D) ≤ m :=
        (Nat.mul_le_mul_right _ hD10).trans (by rw [mul_comm]; exact Nat.div_mul_le_self m D)
      have h2m : 2 ≤ m / D := by
        have h1 := Nat.div_le_div_right (c := D) hm_2D
        rw [Nat.mul_div_cancel _ (by omega)] at h1
        exact h1
      dsimp only [m_bot]; omega
    have hcoin := lemma_biased_coin_flip_crossing_binomial hq hq3 hρ0 hρ1 hbot1 hm_bot_lt hξ K
    let Sgood := (Finset.range (K + 1)).filter (fun j : ℕ => (j : ℝ) ≤ β * (K : ℝ))
    let Sbad := (Finset.range (K + 1)).filter (fun j : ℕ => β * (K : ℝ) < (j : ℝ))
    have hsplit_j : ∑ j ∈ Finset.range (K + 1),
          (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) * FBiased_stop q hq3 ρ m' m_bot j K ξ =
        (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) * FBiased_stop q hq3 ρ m' m_bot j K ξ) +
        (∑ j ∈ Sbad, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) * FBiased_stop q hq3 ρ m' m_bot j K ξ) := by
      have hdisj : Disjoint Sgood Sbad := by
        rw [Finset.disjoint_filter]; intro _ _ h1 h2; linarith
      have hunion : Sgood ∪ Sbad = Finset.range (K + 1) := by
        ext j
        simp only [Sgood, Sbad, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases le_or_gt (j : ℝ) (β * (K : ℝ)) with hle | hgt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hgt⟩
      rw [← Finset.sum_union hdisj, hunion]
    have hbad_j : ∑ j ∈ Sbad, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) *
          FBiased_stop q hq3 ρ m' m_bot j K ξ ≤ r_tail ^ K * MBiased q hq3 ρ m_bot := by
      calc ∑ j ∈ Sbad, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) *
              FBiased_stop q hq3 ρ m' m_bot j K ξ
          ≤ ∑ j ∈ Sbad, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) * MBiased q hq3 ρ m_bot :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              (FBiased_stop_le_MBiased hq hq3 hρ0 hρ1 hbot1 j K hξ)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0.le _)) (pow_nonneg (by linarith) _))
        _ = (∑ j ∈ Sbad, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j)) * MBiased q hq3 ρ m_bot :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ r_tail ^ K * MBiased q hq3 ρ m_bot :=
            mul_le_mul_of_nonneg_right (htail_bound K) (MBiased_nonneg hq3 ρ m_bot)
    set n_post : ℕ := 1 + W0 + 4 * L
    set E_cap : ℕ := B_sum * n_post
    set M : ℕ := 2 ^ (E_cap - v0 q + 1)
    have : NeZero M := ⟨by dsimp only [M]; positivity⟩
    have hEcap_ge : v0 q + 6 ≤ E_cap := by dsimp only [E_cap, n_post]; nlinarith
    have hM_ge2 : 2 ≤ M := by
      dsimp only [M]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (E_cap - v0 q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hj_depth : ∀ j ∈ Sgood, m_bot + n_post ≤ m' - j := by
      intro j hj
      have hjβ : (j : ℝ) ≤ β * (K : ℝ) := (Finset.mem_filter.mp hj).2
      have hj_real : (j : ℝ) ≤ (1 - 4 / (D : ℝ)) * (m' : ℝ) := by
        have h1 : β * (K : ℝ) * Real.log 2 ≤ β * ((m' : ℝ) * Real.log (q : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hK_log_lt.le (by linarith)
        have h2 : (j : ℝ) * Real.log 2 ≤ (β * Real.log (q : ℝ)) * (m' : ℝ) := by
          calc (j : ℝ) * Real.log 2 ≤ (β * (K : ℝ)) * Real.log 2 :=
                mul_le_mul_of_nonneg_right hjβ hlog2.le
            _ ≤ β * ((m' : ℝ) * Real.log (q : ℝ)) := h1
            _ = (β * Real.log (q : ℝ)) * (m' : ℝ) := by ring
        have h3 : β * Real.log (q : ℝ) ≤ (1 - 4 / (D : ℝ)) * Real.log 2 := by
          have := (div_le_div_iff₀ hDpos hlog2).mp hD_gap
          have h4D : 4 / (D : ℝ) * Real.log 2 = 4 * Real.log 2 / (D : ℝ) := by ring
          have h4le : 4 * Real.log 2 / (D : ℝ) ≤ α_gap := (div_le_iff₀ hDpos).mpr (by linarith)
          dsimp only [α_gap] at h4le
          linarith
        have h4 : (j : ℝ) * Real.log 2 ≤ ((1 - 4 / (D : ℝ)) * (m' : ℝ)) * Real.log 2 := by
          calc (j : ℝ) * Real.log 2 ≤ (β * Real.log (q : ℝ)) * (m' : ℝ) := h2
            _ ≤ ((1 - 4 / (D : ℝ)) * Real.log 2) * (m' : ℝ) :=
                mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg m')
            _ = ((1 - 4 / (D : ℝ)) * (m' : ℝ)) * Real.log 2 := by ring
        exact le_of_mul_le_mul_right h4 hlog2
      have hm'_real : ((m : ℝ) - (m : ℝ) / (2 * (D : ℝ))) ≤ (m' : ℝ) := by
        have hdiv : ((m / (2 * D) : ℕ) : ℝ) ≤ (m : ℝ) / (2 * (D : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self m (2 * D)
        have h1 : (m : ℝ) - ((m / (2 * D) : ℕ) : ℝ) ≤ (m' : ℝ) := by
          have hnat : m ≤ m' + m / (2 * D) := by omega
          have hr : (m : ℝ) ≤ (m' : ℝ) + ((m / (2 * D) : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        linarith
      have hdiff_real : (2 : ℝ) * (m : ℝ) / (D : ℝ) ≤ (m' : ℝ) - (j : ℝ) := by
        have h1 : (4 / (D : ℝ)) * (m' : ℝ) ≤ (m' : ℝ) - (j : ℝ) := by linarith
        have h2 : (4 / (D : ℝ)) * ((m : ℝ) - (m : ℝ) / (2 * (D : ℝ))) ≤ (4 / (D : ℝ)) * (m' : ℝ) :=
          mul_le_mul_of_nonneg_left hm'_real (by positivity)
        have h3 : (2 : ℝ) * (m : ℝ) / (D : ℝ) ≤ (4 / (D : ℝ)) * ((m : ℝ) - (m : ℝ) / (2 * (D : ℝ))) := by
          have hDge10 : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD10
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have heq : (4 / (D : ℝ)) * ((m : ℝ) - (m : ℝ) / (2 * (D : ℝ))) - 2 * (m : ℝ) / (D : ℝ) =
              2 * (m : ℝ) * ((D : ℝ) - 1) / ((D : ℝ) ^ 2) := by field_simp [hDpos.ne']; ring
          have hpos_num : 0 ≤ 2 * (m : ℝ) * ((D : ℝ) - 1) / ((D : ℝ) ^ 2) :=
            div_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
          linarith
        linarith
      have hmbot_real : ((m_bot : ℕ) : ℝ) ≤ (m : ℝ) / (D : ℝ) := by
        rw [le_div_iff₀ hDpos]; exact_mod_cast Nat.div_mul_le_self m D
      have hnpost_real : ((n_post : ℕ) : ℝ) ≤ (m : ℝ) / (D : ℝ) := by
        have : (n_post : ℝ) ≤ ((m_bot : ℕ) : ℝ) := by exact_mod_cast hL_small
        linarith
      have htot_real : ((m_bot + n_post + j : ℕ) : ℝ) ≤ (m' : ℝ) := by
        have h2m : (2 : ℝ) * (m : ℝ) / (D : ℝ) = (m : ℝ) / (D : ℝ) + (m : ℝ) / (D : ℝ) := by ring
        push_cast; linarith only [hdiff_real, h2m, hmbot_real, hnpost_real]
      have htot_nat : m_bot + n_post + j ≤ m' := by exact_mod_cast htot_real
      omega
    -- Define the `2^E_cap`-adic seed `w₀ = w * invQ^{m' - 1}`
    set w₀ : ZMod (2 ^ E_cap) := (w : ZMod (2 ^ E_cap)) * invQ q hq E_cap ^ (m' - 1)
    have hw₀_odd : w₀.val % 2 = 1 := by
      have h2dvd : 2 ∣ 2 ^ E_cap := dvd_pow_self 2 (by omega)
      let f2 : ZMod (2 ^ E_cap) →+* ZMod 2 := ZMod.castHom h2dvd (ZMod 2)
      have hq_odd_mod2 : (q : ZMod 2) = 1 := by
        have hqmod : q % 2 = 1 := Nat.odd_iff.mp hq
        rw [← Nat.mod_add_div q 2, hqmod]; push_cast
        have : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
        rw [this, zero_mul, add_zero]
      have hf_inv : f2 (invQ q hq E_cap) = 1 := by
        have h1 := congrArg f2 (q_mul_invQ hq E_cap)
        rw [map_mul, map_natCast, map_one, hq_odd_mod2, one_mul] at h1
        exact h1
      have hf_w : f2 (w : ZMod (2 ^ E_cap)) = 1 := by
        rw [map_intCast]
        set v : ℕ := w.natAbs with hv_def
        have hv1 : (v : ZMod 2) = 1 := by
          rw [← Nat.mod_add_div v 2, hw_odd]; push_cast
          have : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
          rw [this, zero_mul, add_zero]
        have : (w : ZMod 2) = (v : ZMod 2) := by
          rcases le_or_gt 0 w with h | h
          · rw [← Int.natAbs_of_nonneg h, Int.cast_natCast]
          · have hwv : w = -(v : ℤ) := by dsimp only [v]; omega
            rw [hwv, Int.cast_neg, Int.cast_natCast, hv1]; decide
        rw [this, hv1]
      have hf_w0 : f2 w₀ = 1 := by
        dsimp only [w₀]; rw [map_mul, map_pow, hf_w, hf_inv, one_pow, mul_one]
      have hval2 : (w₀.val : ZMod 2) = 1 := by
        rwa [← ZMod.natCast_zmod_val w₀, map_natCast] at hf_w0
      have := congrArg ZMod.val hval2
      rwa [ZMod.val_natCast] at this
    -- Define the `goodBox` of post-crossing triples `(r, u0, v)` with total sum `≤ E_cap`
    let PostType := ℕ × (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ))
    let postWeight : PostType → ℝ := fun p => geomBiased ρ p.1 * wordWeightB ρ p.2.1 * blockWeightB ρ p.2.2
    let postSum : PostType → ℕ := fun p => (p.1 + 1) + wordSumN p.2.1 + blockSumN p.2.2
    let postBox : Finset PostType :=
      (Finset.range (E_cap + 1)) ×ˢ
      ((sumWordBoxN W0 E_cap) ×ˢ (Fintype.piFinset (fun _ : Fin L => sumWordBoxN 4 E_cap)))
    let goodBox : Finset PostType := postBox.filter (fun p => postSum p ≤ E_cap)
    have hmem_postBox : ∀ p : PostType, postSum p ≤ E_cap → p ∈ postBox := by
      rintro ⟨r, u0, v⟩ hp
      dsimp only [postBox, postSum] at hp ⊢
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset]
      dsimp only
      refine ⟨by omega, mem_sumWordBoxN_of_le (by omega), fun i => mem_sumWordBoxN_of_le ?_⟩
      have hle : wordSumN (v i) ≤ blockSumN v :=
        Finset.single_le_sum (f := fun t : Fin L => wordSumN (v t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hpostWeight_nonneg : ∀ p : PostType, 0 ≤ postWeight p := fun p =>
      mul_nonneg (mul_nonneg (geomBiased_nonneg hρ0 hρ1 p.1) (wordWeightB_nonneg hρ0 hρ1 p.2.1))
        (blockWeightB_nonneg hρ0 hρ1 p.2.2)
    have hsumm_post_mgf : ∀ {t : ℝ}, 0 ≤ t → (1 - ρ) * t < 1 →
        Summable (fun p : PostType => postWeight p * t ^ postSum p) ∧
        ∑' p : PostType, postWeight p * t ^ postSum p = (ρ * t / (1 - (1 - ρ) * t)) ^ n_post := by
      intro t ht0 ht
      obtain ⟨h1s, h1v⟩ := summable_geomBiased_mul_pow hρ0 hρ1 ht0 ht
      obtain ⟨hWs, hWv⟩ := summable_wordWeightB_mul_pow hρ0 hρ1 ht0 ht W0
      obtain ⟨hLs, hLv⟩ := summable_blockWeightB_mul_pow hρ0 hρ1 ht0 ht L
      have h23s := summable_prod_mul_w (fun u0 : Fin W0 → ℕ => wordWeightB ρ u0 * t ^ wordSumN u0)
        (fun v : Fin L → (Fin 4 → ℕ) => blockWeightB ρ v * t ^ blockSumN v) hWs hLs
        (fun u0 => mul_nonneg (wordWeightB_nonneg hρ0 hρ1 u0) (pow_nonneg ht0 _))
        (fun v => mul_nonneg (blockWeightB_nonneg hρ0 hρ1 v) (pow_nonneg ht0 _))
      have h123s := summable_prod_mul_w (fun r : ℕ => geomBiased ρ r * t ^ (r + 1))
        (fun p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
          (wordWeightB ρ p.1 * t ^ wordSumN p.1) * (blockWeightB ρ p.2 * t ^ blockSumN p.2)) h1s h23s
        (fun r => mul_nonneg (geomBiased_nonneg hρ0 hρ1 r) (pow_nonneg ht0 _))
        (fun p => mul_nonneg (mul_nonneg (wordWeightB_nonneg hρ0 hρ1 p.1) (pow_nonneg ht0 _))
          (mul_nonneg (blockWeightB_nonneg hρ0 hρ1 p.2) (pow_nonneg ht0 _)))
      have hrew : (fun p : PostType => postWeight p * t ^ postSum p) =
          fun p => (geomBiased ρ p.1 * t ^ (p.1 + 1)) *
            ((wordWeightB ρ p.2.1 * t ^ wordSumN p.2.1) * (blockWeightB ρ p.2.2 * t ^ blockSumN p.2.2)) := by
        ext ⟨r, u0, v⟩; dsimp only [postWeight, postSum]; rw [pow_add, pow_add]; ring
      rw [hrew]
      refine ⟨h123s, ?_⟩
      rw [← h1s.tsum_mul_tsum h23s h123s, ← hWs.tsum_mul_tsum hLs h23s, h1v, hWv, hLv]
      rw [← pow_add, ← pow_succ']
      congr 1; dsimp only [n_post]; omega
    have hsumm_post : Summable postWeight := by
      simpa using (hsumm_post_mgf (t := 1) (by norm_num) (by linarith)).1
    have htsum_post : ∑' p : PostType, postWeight p = 1 := by
      have h := (hsumm_post_mgf (t := 1) (by norm_num) (by linarith)).2
      have hne : ρ ≠ 0 := hρ0.ne'
      simp only [one_pow, mul_one] at h
      rw [h]
      have h1 : ρ / (1 - (1 - ρ)) = 1 := by field_simp [hne]; ring
      rw [h1, one_pow]
    -- Post-sum tail bound via universal `t = 2 / (2 - ρ)` (MGF = 2 identically!)
    have hpost_tail : (∑' p : PostType, if E_cap < postSum p then postWeight p else 0) ≤
        (1 / 2 : ℝ) ^ n_post := by
      set t : ℝ := 2 / (2 - ρ)
      have h2ρ_pos : 0 < 2 - ρ := by linarith
      have ht_ge1 : 1 ≤ t := by dsimp only [t]; rw [one_le_div h2ρ_pos]; linarith
      have ht_cond : (1 - ρ) * t < 1 := by
        dsimp only [t]; rw [mul_div_assoc', div_lt_one h2ρ_pos]; linarith
      obtain ⟨hts, htv⟩ := hsumm_post_mgf (t := t) (by linarith) ht_cond
      have hbase2 : ρ * t / (1 - (1 - ρ) * t) = 2 := by
        dsimp only [t]
        have hρne : ρ ≠ 0 := hρ0.ne'
        have hden : 1 - (1 - ρ) * (2 / (2 - ρ)) = ρ / (2 - ρ) := by
          field_simp [h2ρ_pos.ne']; ring
        rw [hden]
        field_simp [h2ρ_pos.ne', hρne]
      rw [hbase2] at htv
      have hmark : ∀ p : PostType, (if E_cap < postSum p then postWeight p else 0) ≤
          ((2 - ρ) / 2) ^ E_cap * (postWeight p * t ^ postSum p) := by
        intro p
        by_cases h : E_cap < postSum p
        · rw [ite_eq_left h]
          have hpow : t ^ E_cap ≤ t ^ postSum p := pow_le_pow_right₀ ht_ge1 h.le
          have hc : ((2 - ρ) / 2) ^ E_cap * t ^ E_cap = 1 := by
            rw [← mul_pow]; dsimp only [t]; field_simp [h2ρ_pos.ne']; exact one_pow E_cap
          have h1 : 1 ≤ ((2 - ρ) / 2) ^ E_cap * t ^ postSum p := by
            calc (1 : ℝ) = ((2 - ρ) / 2) ^ E_cap * t ^ E_cap := hc.symm
              _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
          calc postWeight p = 1 * postWeight p := (one_mul _).symm
            _ ≤ (((2 - ρ) / 2) ^ E_cap * t ^ postSum p) * postWeight p :=
                mul_le_mul_of_nonneg_right h1 (hpostWeight_nonneg p)
            _ = _ := by ring
        · rw [ite_eq_right h]
          exact mul_nonneg (by positivity) (mul_nonneg (hpostWeight_nonneg p) (by positivity))
      have hsumm_ite : Summable (fun p : PostType => if E_cap < postSum p then postWeight p else 0) :=
        Summable.of_nonneg_of_le
          (fun p => by split_ifs; exact hpostWeight_nonneg p; exact le_rfl)
          (fun p => by split_ifs; exact le_rfl; exact hpostWeight_nonneg p)
          hsumm_post
      calc (∑' p : PostType, if E_cap < postSum p then postWeight p else 0)
          ≤ ∑' p : PostType, ((2 - ρ) / 2) ^ E_cap * (postWeight p * t ^ postSum p) :=
            Summable.tsum_le_tsum hmark hsumm_ite (hts.mul_left _)
        _ = ((2 - ρ) / 2) ^ E_cap * (2 : ℝ) ^ n_post := by rw [tsum_mul_left, htv]
        _ = (((2 - ρ) / 2) ^ B_sum * 2) ^ n_post := by dsimp only [E_cap]; rw [pow_mul, ← mul_pow]
        _ ≤ (1 / 2 : ℝ) ^ n_post := pow_le_pow_left₀ (by positivity) hBsum_pow n_post
    -- Define `M`-periodic fresh-3-bit upper-bound weight `gPost p j`
    let blockExp : PostType → Fin L → ℕ := fun p i => (p.1 + 1) + wordSumN p.2.1 + blockPrefixSumN p.2.2 i
    let gPost : PostType → ℕ → ℝ := fun p j =>
      ∏ i : Fin L,
        if isActiveBlockN (p.2.2 i) ∧
          (1 ≤ ((q ^ (W0 + 4 * i.val) * ((q : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                2 ^ (blockExp p i - 3) ∧
           ((q ^ (W0 + 4 * i.val) * ((q : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                2 ^ (blockExp p i - 3) ≤ 6)
        then 1 - 4 * δQ q else 1
    have hgPost_nonneg : ∀ p j, 0 ≤ gPost p j := fun p j =>
      Finset.prod_nonneg fun i _ => by split_ifs; linarith [four_mul_δQ_lt_one hq3]; norm_num
    have hgPost_le_one : ∀ p j, gPost p j ≤ 1 := fun p j =>
      prod_le_one_of_nonneg_w _ _ (fun i _ => by split_ifs; linarith [four_mul_δQ_lt_one hq3]; norm_num)
        (fun i _ => by split_ifs; linarith [δQ_pos hq3]; exact le_rfl)
    -- Real error bound on `j ∈ Sgood`, `p ∈ goodBox`, `i : Fin L`
    have herr_small : ∀ j ∈ Sgood, ∀ p ∈ goodBox, ∀ i : Fin L,
        |(w : ℝ)| / ((2 : ℝ) ^ blockExp p i * (q : ℝ) ^ (m' - j - 1 - W0 - 4 * i.val)) <
          1 / (16 * (q : ℝ)) := by
      intro j hj p _ i
      have hjβ : (j : ℝ) ≤ β * (K : ℝ) := (Finset.mem_filter.mp hj).2
      have hj_d := hj_depth j hj
      set N := m' - j - 1 - W0 - 4 * i.val
      set E := blockExp p i
      have hm'eq : m' = N + (j + (1 + W0 + 4 * i.val)) := by
        dsimp only [N, n_post] at *; have := i.isLt; omega
      have hw_bound : 4 * (q : ℝ) * (2 : ℝ) ^ K * |(w : ℝ)| < (q : ℝ) ^ m' := by
        have hnat : 4 * q * 2 ^ K * w.natAbs < q ^ m' := by rw [mul_assoc, ← hmul_abs]; exact hu4q
        have hr : ((4 * q * 2 ^ K * w.natAbs : ℕ) : ℝ) < ((q ^ m' : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hr
        have hwabs : ((w.natAbs : ℕ) : ℝ) = |(w : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rwa [hwabs] at hr
      have h1_le_2E : (1 : ℝ) ≤ (2 : ℝ) ^ E := one_le_pow₀ (by norm_num)
      have hfrac : |(w : ℝ)| / ((2 : ℝ) ^ E * (q : ℝ) ^ N) <
          (1 / (4 * (q : ℝ))) * ((q : ℝ) ^ (1 + W0 + 4 * i.val) * ((q : ℝ) ^ j / (2 : ℝ) ^ K)) := by
        have h1 : |(w : ℝ)| < (q : ℝ) ^ m' / (4 * (q : ℝ) * (2 : ℝ) ^ K) :=
          (lt_div_iff₀ (by positivity)).mpr (by linarith)
        calc |(w : ℝ)| / ((2 : ℝ) ^ E * (q : ℝ) ^ N)
            < ((q : ℝ) ^ m' / (4 * (q : ℝ) * (2 : ℝ) ^ K)) / ((2 : ℝ) ^ E * (q : ℝ) ^ N) :=
              div_lt_div_of_pos_right h1 (by positivity)
          _ ≤ ((q : ℝ) ^ m' / (4 * (q : ℝ) * (2 : ℝ) ^ K)) / (1 * (q : ℝ) ^ N) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_right h1_le_2E (by positivity))
          _ = (1 / (4 * (q : ℝ))) * ((q : ℝ) ^ (1 + W0 + 4 * i.val) * ((q : ℝ) ^ j / (2 : ℝ) ^ K)) := by
              rw [hm'eq, pow_add, pow_add (q : ℝ) j (1 + W0 + 4 * i.val)]
              have hqN : (q : ℝ) ^ N ≠ 0 := by positivity
              have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
              field_simp [hqpos.ne', hqN, h2K]
      have hqj_2K : (q : ℝ) ^ j / (2 : ℝ) ^ K ≤ Real.exp (-α_gap * (K : ℝ)) := by
        have hlhs : (q : ℝ) ^ j / (2 : ℝ) ^ K = Real.exp ((j : ℝ) * Real.log (q : ℝ) - (K : ℝ) * Real.log 2) := by
          rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hqpos, Real.exp_log (by norm_num)]
        rw [hlhs]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (j : ℝ) * Real.log (q : ℝ) ≤ (β * (K : ℝ)) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_right hjβ hlogq.le
        dsimp only [α_gap]; linarith
      have hprod_lt : (q : ℝ) ^ (1 + W0 + 4 * i.val) * Real.exp (-α_gap * (K : ℝ)) ≤ 1 / 4 := by
        have hi5L : 1 + W0 + 4 * i.val ≤ 5 * L := by have := i.isLt; omega
        have hqpow : (q : ℝ) ^ (1 + W0 + 4 * i.val) ≤ (q : ℝ) ^ (5 * L) :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) hi5L
        have h5L_exp : (q : ℝ) ^ (5 * L) * Real.exp (-α_gap * (K : ℝ)) =
            Real.exp ((5 * L : ℕ) * Real.log (q : ℝ) - α_gap * (K : ℝ)) := by
          rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hqpos, neg_mul, Real.exp_neg, div_eq_mul_inv]
        have hK_ge_L2 : L * 2 ^ (L / 2) ≤ K := by
          have h1 := nat_le_two_pow_half_w L (by omega)
          have h2 : 2 ^ (L / 2) * 2 ^ (L / 2) ≤ 2 ^ L := by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
          calc L * 2 ^ (L / 2) ≤ 2 ^ (L / 2) * 2 ^ (L / 2) := Nat.mul_le_mul_right _ h1
            _ ≤ 2 ^ L := h2
            _ ≤ K := h2L_le_K
        have hN1_le : N_err1 ≤ 2 ^ (L / 2) := by
          have hLhalf : N_err1 ≤ L / 2 := by
            have h1 : 2 * N_err1 + 2 ≤ L_min :=
              (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
            omega
          exact hLhalf.trans (Nat.lt_two_pow_self.le)
        have harg_le : ((5 * L : ℕ) : ℝ) * Real.log (q : ℝ) - α_gap * (K : ℝ) ≤ -Real.log 4 := by
          have h1 : (5 * Real.log (q : ℝ) + Real.log 4) / α_gap < ((2 ^ (L / 2) : ℕ) : ℝ) :=
            lt_of_lt_of_le hN_err1 (by exact_mod_cast hN1_le)
          have h2 : 5 * Real.log (q : ℝ) + Real.log 4 < α_gap * ((2 ^ (L / 2) : ℕ) : ℝ) := by
            linarith [(div_lt_iff₀ hα_pos).mp h1]
          have h3 : (5 * Real.log (q : ℝ) + Real.log 4) * (L : ℝ) ≤
              α_gap * ((L : ℝ) * ((2 ^ (L / 2) : ℕ) : ℝ)) := by
            have := mul_le_mul_of_nonneg_right h2.le (Nat.cast_nonneg L)
            linarith
          have h4 : (L : ℝ) * ((2 ^ (L / 2) : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge_L2
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
          have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
          push_cast
          nlinarith
        calc (q : ℝ) ^ (1 + W0 + 4 * i.val) * Real.exp (-α_gap * (K : ℝ))
            ≤ (q : ℝ) ^ (5 * L) * Real.exp (-α_gap * (K : ℝ)) :=
              mul_le_mul_of_nonneg_right hqpow (Real.exp_pos _).le
          _ = Real.exp (((5 * L : ℕ) : ℝ) * Real.log (q : ℝ) - α_gap * (K : ℝ)) := h5L_exp
          _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr harg_le
          _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      have hcombine : (q : ℝ) ^ (1 + W0 + 4 * i.val) * ((q : ℝ) ^ j / (2 : ℝ) ^ K) ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left hqj_2K (by positivity)).trans hprod_lt
      have hfinal : (1 / (4 * (q : ℝ))) * ((q : ℝ) ^ (1 + W0 + 4 * i.val) * ((q : ℝ) ^ j / (2 : ℝ) ^ K)) ≤
          1 / (16 * (q : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hcombine (by positivity : (0 : ℝ) ≤ 1 / (4 * (q : ℝ)))
        linarith [show (1 / (4 * (q : ℝ))) * (1 / 4) = 1 / (16 * (q : ℝ)) by ring]
      linarith
    -- Pointwise bound for every `j ∈ Sgood`
    have hgood_j : ∀ j ∈ Sgood,
        FBiased_stop q hq3 ρ m' m_bot j K ξ ≤
          ((1 / 2 : ℝ) ^ n_post + ∑ p ∈ goodBox, postWeight p * gPost p j) * MBiased q hq3 ρ m_bot := by
      intro j hj
      have hj_d := hj_depth j hj
      unfold FBiased_stop
      rw [dite_eq_left (by dsimp only [n_post] at hj_d; omega : m_bot + 1 ≤ m' - j)]
      let fFull : PostType → ℝ := fun p =>
        postWeight p *
          (∏ i : Fin L, twoStepWeightQ q (m' - j - 1 - W0 - 4 * i.val)
            (shiftFreqQ q (m' - j - 1 - W0 - 4 * i.val) (by omega) ξ (K + blockExp p i))
            (p.2.2 i 0) (p.2.2 i 1)) * MBiased q hq3 ρ m_bot
      have hfFull_le : ∀ p : PostType, fFull p ≤ postWeight p * MBiased q hq3 ρ m_bot := fun p => by
        dsimp only [fFull]
        have hp1 := prod_le_one_of_nonneg_w (Finset.univ : Finset (Fin L))
          (fun i : Fin L => twoStepWeightQ q (m' - j - 1 - W0 - 4 * i.val)
            (shiftFreqQ q (m' - j - 1 - W0 - 4 * i.val) (by omega) ξ (K + blockExp p i))
            (p.2.2 i 0) (p.2.2 i 1))
          (fun i _ => twoStepWeightQ_nonneg hq3 _ _ _ _) (fun i _ => twoStepWeightQ_le_one hq3 _ _ _ _)
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hpostWeight_nonneg p) hp1)
          (MBiased_nonneg hq3 ρ m_bot)
      have hsumm_fFull : Summable fFull :=
        Summable.of_nonneg_of_le
          (fun p => mul_nonneg (mul_nonneg (hpostWeight_nonneg p)
            (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg hq3 _ _ _ _)) (MBiased_nonneg hq3 ρ m_bot))
          hfFull_le (hsumm_post.mul_right (MBiased q hq3 ρ m_bot))
      have hunroll : ∑' r : ℕ, geomBiased ρ r *
            FBiased q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (K + r + 1)) ≤
          ∑' p : PostType, fFull p := by
        rw [hsumm_fFull.tsum_prod]
        have hstep_r : ∀ r : ℕ,
            geomBiased ρ r * FBiased q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (K + r + 1)) ≤
            ∑' p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)), fFull (r, p) := by
          intro r
          have hW := FBiased_k_step_le hq hρ0 hρ1 W0 (m' - j - 1) (by dsimp only [n_post] at hj_d; omega)
            (shiftFreqQ q (m' - j - 1) (by omega) ξ (K + r + 1))
          have hsumm_q : Summable (fun p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)) => fFull (r, p)) :=
            hsumm_fFull.comp_injective (fun q₁ q₂ h => by injection h)
          rw [hsumm_q.tsum_prod]
          calc geomBiased ρ r * FBiased q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (K + r + 1))
              ≤ geomBiased ρ r * ∑' u0 : Fin W0 → ℕ, wordWeightB ρ u0 *
                  FBiased q ρ (m' - j - 1 - W0) (shiftFreqQ q (m' - j - 1 - W0) (by omega)
                    (shiftFreqQ q (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSumN u0)) :=
                mul_le_mul_of_nonneg_left hW (geomBiased_nonneg hρ0 hρ1 r)
            _ = ∑' u0 : Fin W0 → ℕ, geomBiased ρ r * (wordWeightB ρ u0 *
                  FBiased q ρ (m' - j - 1 - W0) (shiftFreqQ q (m' - j - 1 - W0) (by omega)
                    (shiftFreqQ q (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSumN u0))) := tsum_mul_left.symm
            _ ≤ ∑' u0 : Fin W0 → ℕ, ∑' v : Fin L → (Fin 4 → ℕ), fFull (r, u0, v) := by
                have hsumm_u0_rhs : Summable (fun u0 : Fin W0 → ℕ => ∑' v : Fin L → (Fin 4 → ℕ), fFull (r, u0, v)) := by
                  refine Summable.of_nonneg_of_le
                    (fun u0 => tsum_nonneg fun v => mul_nonneg (mul_nonneg (hpostWeight_nonneg _)
                      (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg hq3 _ _ _ _)) (MBiased_nonneg hq3 ρ m_bot))
                    (fun u0 => ?_) ((summable_wordWeightB hρ0 hρ1 W0).mul_left (geomBiased ρ r * MBiased q hq3 ρ m_bot))
                  calc ∑' v : Fin L → (Fin 4 → ℕ), fFull (r, u0, v)
                      ≤ ∑' v : Fin L → (Fin 4 → ℕ), (geomBiased ρ r * MBiased q hq3 ρ m_bot * wordWeightB ρ u0) *
                          blockWeightB ρ v :=
                        Summable.tsum_le_tsum (fun v => (hfFull_le (r, u0, v)).trans (le_of_eq (by dsimp only [postWeight]; ring)))
                          (hsumm_q.prod_factor u0) ((summable_blockWeightB hρ0 hρ1 L).mul_left _)
                    _ = geomBiased ρ r * MBiased q hq3 ρ m_bot * wordWeightB ρ u0 := by
                        rw [tsum_mul_left, tsum_blockWeightB hρ0 hρ1, mul_one]
                refine Summable.tsum_le_tsum (fun u0 => ?_) ?_ hsumm_u0_rhs
                · have hbl := FBiased_blocks_le hq hq3 hρ0 hρ1 L (m' - j - 1 - W0) m_bot hbot1
                    (by dsimp only [n_post] at hj_d; omega)
                    (shiftFreqQ q (m' - j - 1 - W0) (by omega)
                      (shiftFreqQ q (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSumN u0))
                    (shiftFreqQ_not_dvd_q hq (by dsimp only [n_post] at hj_d; omega) (by omega)
                      (shiftFreqQ_not_dvd_q hq (by dsimp only [n_post] at hj_d; omega) (by omega) hξ _) _)
                  calc geomBiased ρ r * (wordWeightB ρ u0 *
                        FBiased q ρ (m' - j - 1 - W0) (shiftFreqQ q (m' - j - 1 - W0) (by omega)
                          (shiftFreqQ q (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSumN u0)))
                      ≤ (geomBiased ρ r * wordWeightB ρ u0) * ∑' v : Fin L → (Fin 4 → ℕ),
                          blockWeightB ρ v *
                            (∏ i : Fin L, twoStepWeightQ q (m' - j - 1 - W0 - 4 * i.val)
                              (shiftFreqQ q (m' - j - 1 - W0 - 4 * i.val) (by omega)
                                (shiftFreqQ q (m' - j - 1 - W0) (by omega)
                                  (shiftFreqQ q (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSumN u0))
                                (blockPrefixSumN v i)) (v i 0) (v i 1)) * MBiased q hq3 ρ m_bot := by
                          rw [← mul_assoc]
                          exact mul_le_mul_of_nonneg_left hbl
                            (mul_nonneg (geomBiased_nonneg hρ0 hρ1 r) (wordWeightB_nonneg hρ0 hρ1 u0))
                    _ = ∑' v : Fin L → (Fin 4 → ℕ), fFull (r, u0, v) := by
                          rw [← tsum_mul_left]
                          refine tsum_congr fun v => ?_
                          dsimp only [fFull, postWeight, blockExp]
                          have hprod_eq : ∏ i : Fin L, twoStepWeightQ q (m' - j - 1 - W0 - 4 * i.val)
                                (shiftFreqQ q (m' - j - 1 - W0 - 4 * i.val) (by omega)
                                  (shiftFreqQ q (m' - j - 1 - W0) (by omega)
                                    (shiftFreqQ q (m' - j - 1) (by omega) ξ (K + r + 1)) (wordSumN u0))
                                  (blockPrefixSumN v i)) (v i 0) (v i 1) =
                              ∏ i : Fin L, twoStepWeightQ q (m' - j - 1 - W0 - 4 * i.val)
                                (shiftFreqQ q (m' - j - 1 - W0 - 4 * i.val) (by omega) ξ
                                  (K + (r + 1 + wordSumN u0 + blockPrefixSumN v i))) (v i 0) (v i 1) := by
                            refine Finset.prod_congr rfl fun i _ => ?_
                            rw [shiftFreqQ_comp hq, shiftFreqQ_comp hq]
                            have he : K + r + 1 + (wordSumN u0 + blockPrefixSumN v i) =
                                K + (r + 1 + wordSumN u0 + blockPrefixSumN v i) := by omega
                            rw [he]
                          rw [hprod_eq]; ring
                · exact (Summable.of_nonneg_of_le
                    (fun u0 => mul_nonneg (wordWeightB_nonneg hρ0 hρ1 u0) (FBiased_nonneg q ρ _ _))
                    (fun u0 => mul_le_of_le_one_right (wordWeightB_nonneg hρ0 hρ1 u0) (FBiased_le_one hρ0 hρ1 _ _))
                    (summable_wordWeightB hρ0 hρ1 W0)).mul_left _
        have hsumm_r : Summable (fun r : ℕ => geomBiased ρ r *
            FBiased q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (K + r + 1))) :=
          Summable.of_nonneg_of_le
            (fun r => mul_nonneg (geomBiased_nonneg hρ0 hρ1 r) (FBiased_nonneg q ρ _ _))
            (fun r => mul_le_of_le_one_right (geomBiased_nonneg hρ0 hρ1 r) (FBiased_le_one hρ0 hρ1 _ _))
            (summable_geomBiased hρ0 hρ1)
        have hsumm_r_rhs : Summable (fun r : ℕ => ∑' p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)), fFull (r, p)) := by
          refine Summable.of_nonneg_of_le
            (fun r => tsum_nonneg fun p => mul_nonneg (mul_nonneg (hpostWeight_nonneg _)
              (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg hq3 _ _ _ _)) (MBiased_nonneg hq3 ρ m_bot))
            (fun r => ?_) ((summable_geomBiased hρ0 hρ1).mul_right (MBiased q hq3 ρ m_bot))
          have h23s := summable_prod_mul_w (wordWeightB ρ (k := W0)) (blockWeightB ρ (L := L))
            (summable_wordWeightB hρ0 hρ1 W0) (summable_blockWeightB hρ0 hρ1 L)
            (wordWeightB_nonneg hρ0 hρ1) (blockWeightB_nonneg hρ0 hρ1)
          calc ∑' p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)), fFull (r, p)
              ≤ ∑' p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)),
                  (geomBiased ρ r * MBiased q hq3 ρ m_bot) * (wordWeightB ρ p.1 * blockWeightB ρ p.2) :=
                Summable.tsum_le_tsum (fun p => (hfFull_le (r, p)).trans (le_of_eq (by dsimp only [postWeight]; ring)))
                  (hsumm_fFull.prod_factor r) (h23s.mul_left _)
            _ = geomBiased ρ r * MBiased q hq3 ρ m_bot := by
                rw [tsum_mul_left, ← (summable_wordWeightB hρ0 hρ1 W0).tsum_mul_tsum (summable_blockWeightB hρ0 hρ1 L) h23s,
                  tsum_wordWeightB hρ0 hρ1 W0, tsum_blockWeightB hρ0 hρ1, mul_one, mul_one]
        exact Summable.tsum_le_tsum hstep_r hsumm_r hsumm_r_rhs
      have hpt_good : ∀ p ∈ goodBox, fFull p ≤ postWeight p * gPost p j * MBiased q hq3 ρ m_bot := by
        intro p hp
        have hp_le : postSum p ≤ E_cap := (Finset.mem_filter.mp hp).2
        dsimp only [fFull, gPost]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hpostWeight_nonneg p))
          (MBiased_nonneg hq3 ρ m_bot)
        refine prod_le_prod_of_nonneg_w _ _ _ (fun i _ => twoStepWeightQ_nonneg hq3 _ _ _ _) (fun i _ => ?_)
        set N := m' - j - 1 - W0 - 4 * i.val
        set E := blockExp p i
        have hE_lo : v0 q + 6 ≤ E := by
          dsimp only [E, blockExp]; have := wordSumN_ge_len p.2.1; omega
        have hE_le : E ≤ E_cap := by
          have := blockPrefixSumN_le_blockSumN p.2.2 i
          dsimp only [E, blockExp, postSum] at *; omega
        by_cases hcond : isActiveBlockN (p.2.2 i) ∧
            (1 ≤ ((q ^ (W0 + 4 * i.val) * ((q : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ E) / 2 ^ (E - 3) ∧
             ((q ^ (W0 + 4 * i.val) * ((q : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ E) / 2 ^ (E - 3) ≤ 6)
        · rw [ite_eq_left hcond]
          have hy_eq : yFreqQ q N (shiftFreqQ q N (by omega) ξ (K + E)) =
              (w : ZMod (q ^ N)) * invTwo (q ^ N) ^ E := by
            unfold yFreqQ
            rw [shiftFreqQ_comp hq]
            have h1 : shiftFreqQ q N (by omega) ξ (K + E + 2) =
                projHom q (by omega : N ≤ m') (yFreqQ q m' ξ) * invTwo (q ^ N) ^ (K + E) := by
              unfold yFreqQ shiftFreqQ
              rw [map_mul, map_pow, projHom_comp_w, projHom_invTwo hq, mul_assoc, ← pow_add,
                show 2 + (K + E) = K + E + 2 by omega]
            rw [h1, ← huy, hw, Int.cast_mul, Int.cast_natCast, map_mul, map_natCast, map_intCast, pow_add]
            have hc := pow_two_mul_pow_invTwo_qpow hq N K
            calc ((2 ^ K : ℕ) : ZMod (q ^ N)) * (w : ZMod (q ^ N)) *
                  (invTwo (q ^ N) ^ K * invTwo (q ^ N) ^ E)
                = ((2 : ZMod (q ^ N)) ^ K * invTwo (q ^ N) ^ K) *
                  ((w : ZMod (q ^ N)) * invTwo (q ^ N) ^ E) := by push_cast; ring
              _ = _ := by rw [hc, one_mul]
          have hq2_val : ((w : ZMod (2 ^ E)) * invQ q hq E ^ N).val =
              (q ^ (W0 + 4 * i.val) * ((q : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ E := by
            let π : ZMod (2 ^ E_cap) →+* ZMod (2 ^ E) := ZMod.castHom (Nat.pow_dvd_pow 2 hE_le) (ZMod (2 ^ E))
            have hzeq : (w : ZMod (2 ^ E)) * invQ q hq E ^ N =
                ((q ^ (W0 + 4 * i.val) * ((q : ZMod (2 ^ E_cap)) ^ j * w₀).val : ℕ) : ZMod (2 ^ E)) := by
              have hpi : π ((q : ZMod (2 ^ E_cap)) ^ j * w₀) =
                  (q : ZMod (2 ^ E)) ^ j * (w : ZMod (2 ^ E)) * invQ q hq E ^ (m' - 1) := by
                dsimp only [w₀]
                rw [map_mul, map_pow, map_natCast, map_mul, map_intCast, map_pow, cast_invQ_two hq hE_le]
                ring
              have hval_cast : ((((q : ZMod (2 ^ E_cap)) ^ j * w₀).val : ℕ) : ZMod (2 ^ E)) =
                  π ((q : ZMod (2 ^ E_cap)) ^ j * w₀) := by
                conv_rhs => rw [← ZMod.natCast_zmod_val ((q : ZMod (2 ^ E_cap)) ^ j * w₀)]
                rw [map_natCast]
              push_cast
              rw [hval_cast, hpi]
              have hm'1 : m' - 1 = (W0 + 4 * i.val + j) + N := by
                dsimp only [N, n_post] at *; have := i.isLt; omega
              rw [hm'1, pow_add (invQ q hq E) (W0 + 4 * i.val + j) N]
              have hc := pow_q_mul_pow_invQ hq E (W0 + 4 * i.val + j)
              calc (w : ZMod (2 ^ E)) * invQ q hq E ^ N
                  = ((q : ZMod (2 ^ E)) ^ (W0 + 4 * i.val + j) * invQ q hq E ^ (W0 + 4 * i.val + j)) *
                    ((w : ZMod (2 ^ E)) * invQ q hq E ^ N) := by rw [hc, one_mul]
                _ = (q : ZMod (2 ^ E)) ^ (W0 + 4 * i.val) *
                    ((q : ZMod (2 ^ E)) ^ j * (w : ZMod (2 ^ E)) *
                      (invQ q hq E ^ (W0 + 4 * i.val + j) * invQ q hq E ^ N)) := by
                    rw [pow_add (q : ZMod (2 ^ E)) (W0 + 4 * i.val) j]; ring
            rw [hzeq, ZMod.val_natCast]
          have hfar_i : isFarQ q N (shiftFreqQ q N (by omega) ξ (K + E)) :=
            isFarQ_of_adelic_top3 hq hq3 (by dsimp only [N, n_post] at *; have := i.isLt; omega)
              (by omega) w _ hy_eq (herr_small j hj p hp i)
              (by dsimp only; rw [hq2_val]; exact hcond.2)
          unfold twoStepWeightQ
          rw [ite_eq_left ⟨hfar_i, hcond.1⟩]
        · rw [ite_eq_right hcond]
          exact twoStepWeightQ_le_one hq3 _ _ _ _
      have hsplit_p : ∑' p : PostType, fFull p ≤
          (∑ p ∈ goodBox, postWeight p * gPost p j) * MBiased q hq3 ρ m_bot +
          (∑' p : PostType, if E_cap < postSum p then postWeight p else 0) * MBiased q hq3 ρ m_bot := by
        have hs1 : Summable (fun p : PostType => if p ∈ goodBox then fFull p else 0) :=
          summable_of_ne_finset_zero (s := goodBox) (fun p hp => ite_eq_right hp)
        have hs2 : Summable (fun p : PostType => if p ∈ goodBox then 0 else fFull p) :=
          Summable.of_nonneg_of_le
            (fun p => by split_ifs; exact le_rfl; exact mul_nonneg (mul_nonneg (hpostWeight_nonneg p)
              (Finset.prod_nonneg fun i _ => twoStepWeightQ_nonneg hq3 _ _ _ _)) (MBiased_nonneg hq3 ρ m_bot))
            (fun p => by split_ifs; exact mul_nonneg (hpostWeight_nonneg p) (MBiased_nonneg hq3 ρ m_bot); exact hfFull_le p)
            (hsumm_post.mul_right (MBiased q hq3 ρ m_bot))
        have hadd : fFull = fun p => (if p ∈ goodBox then fFull p else 0) + (if p ∈ goodBox then 0 else fFull p) := by
          ext p; split_ifs <;> simp
        have htsum_eq : ∑' p : PostType, fFull p =
            (∑ p ∈ goodBox, fFull p) + ∑' p : PostType, if p ∈ goodBox then 0 else fFull p := by
          conv_lhs => rw [hadd]
          rw [hs1.tsum_add hs2]
          congr 1
          rw [tsum_eq_sum (s := goodBox) (f := fun p => if p ∈ goodBox then fFull p else 0) (fun p hp => ite_eq_right hp)]
          exact Finset.sum_congr rfl fun p hp => ite_eq_left hp
        rw [htsum_eq]
        refine add_le_add ?_ ?_
        · rw [Finset.sum_mul]; exact Finset.sum_le_sum hpt_good
        · rw [← tsum_mul_right]
          refine Summable.tsum_le_tsum (fun p => ?_) hs2 ?_
          · by_cases hpg : p ∈ goodBox
            · rw [ite_eq_left hpg]; split_ifs
              · exact mul_nonneg (hpostWeight_nonneg p) (MBiased_nonneg hq3 ρ m_bot)
              · simp
            · rw [ite_eq_right hpg]
              have hgt : E_cap < postSum p := by
                by_contra hle; push Not at hle
                exact hpg (Finset.mem_filter.mpr ⟨hmem_postBox p hle, hle⟩)
              rw [ite_eq_left hgt]; exact hfFull_le p
          · exact (Summable.of_nonneg_of_le
              (fun p => by split_ifs; exact hpostWeight_nonneg p; exact le_rfl)
              (fun p => by split_ifs; exact le_rfl; exact hpostWeight_nonneg p)
              hsumm_post).mul_right (MBiased q hq3 ρ m_bot)
      calc ∑' r : ℕ, geomBiased ρ r *
              FBiased q ρ (m' - j - 1) (shiftFreqQ q (m' - j - 1) (by omega) ξ (K + r + 1))
          ≤ ∑' p : PostType, fFull p := hunroll
        _ ≤ (∑ p ∈ goodBox, postWeight p * gPost p j) * MBiased q hq3 ρ m_bot +
            (∑' p : PostType, if E_cap < postSum p then postWeight p else 0) * MBiased q hq3 ρ m_bot := hsplit_p
        _ ≤ (∑ p ∈ goodBox, postWeight p * gPost p j) * MBiased q hq3 ρ m_bot +
            (1 / 2 : ℝ) ^ n_post * MBiased q hq3 ρ m_bot :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hpost_tail (MBiased_nonneg hq3 ρ m_bot))
        _ = ((1 / 2 : ℝ) ^ n_post + ∑ p ∈ goodBox, postWeight p * gPost p j) * MBiased q hq3 ρ m_bot := by ring
    have hsum_P_le1 : ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) ≤ 1 := by
      have hall : ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) = 1 := by
        have hbin := add_pow ρ (1 - ρ) K
        have h1 : ρ + (1 - ρ) = 1 := by ring
        rw [h1, one_pow] at hbin
        calc ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j)
            = ∑ j ∈ Finset.range (K + 1), ρ ^ j * (1 - ρ) ^ (K - j) * (Nat.choose K j : ℝ) :=
              Finset.sum_congr rfl fun j _ => by ring
          _ = 1 := hbin.symm
      calc ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j)
          ≤ ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0.le _)) (pow_nonneg (by linarith) _)
        _ = 1 := hall
    have havg_p : ∀ p ∈ goodBox,
        ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) * gPost p j ≤
          (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ q else 1) +
          Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2) := by
      intro p hp
      have hp_le : postSum p ≤ E_cap := (Finset.mem_filter.mp hp).2
      have hper : ∀ j : ℕ, gPost p j = gPost p ((j : ZMod M).val) := by
        intro j
        dsimp only [gPost]
        have hqpow : (q : ZMod (2 ^ E_cap)) ^ j = (q : ZMod (2 ^ E_cap)) ^ ((j : ZMod M).val) := by
          have hnat : j = (j : ZMod M).val + M * (j / M) := by
            rw [ZMod.val_natCast]; exact (Nat.mod_add_div j M).symm
          have hM1 : (q : ZMod (2 ^ E_cap)) ^ M = 1 := powQ_mod_two_pow_period hq hq3 (by omega)
          calc (q : ZMod (2 ^ E_cap)) ^ j
              = (q : ZMod (2 ^ E_cap)) ^ ((j : ZMod M).val + M * (j / M)) := by rw [← hnat]
            _ = (q : ZMod (2 ^ E_cap)) ^ ((j : ZMod M).val) * ((q : ZMod (2 ^ E_cap)) ^ M) ^ (j / M) := by
                rw [pow_add, pow_mul (q : ZMod (2 ^ E_cap)) M (j / M)]
            _ = (q : ZMod (2 ^ E_cap)) ^ ((j : ZMod M).val) := by rw [hM1, one_pow, mul_one]
        rw [hqpow]
      have hgroup : ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) * gPost p j =
          ∑ a : ZMod M, binomModDistBiased K M ρ a * gPost p a.val := by
        unfold binomModDistBiased
        simp_rw [Finset.sum_mul]
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (K + 1)) (t := Finset.univ)
          (g := fun j : ℕ => (j : ZMod M)) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j hj => ?_
        rw [hper j, (Finset.mem_filter.mp hj).2]
      let act : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => isActiveBlockN (p.2.2 i))
      let s : ℕ := act.card
      let emb : Fin s ↪o Fin L := act.orderEmbOfFin rfl
      have hprod_act : ∀ j : ℕ, gPost p j =
          ∏ t : Fin s,
            (if 1 ≤ ((q ^ (W0 + 4 * (emb t).val) * ((q : ZMod (2 ^ E_cap)) ^ j * w₀).val) %
                  2 ^ blockExp p (emb t)) / 2 ^ (blockExp p (emb t) - 3) ∧
                 ((q ^ (W0 + 4 * (emb t).val) * ((q : ZMod (2 ^ E_cap)) ^ j * w₀).val) %
                  2 ^ blockExp p (emb t)) / 2 ^ (blockExp p (emb t) - 3) ≤ 6
             then 1 - 4 * δQ q else 1) := by
        intro j
        dsimp only [gPost]
        have hfilt : ∏ i : Fin L,
              (if isActiveBlockN (p.2.2 i) ∧
                (1 ≤ ((q ^ (W0 + 4 * i.val) * ((q : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                      2 ^ (blockExp p i - 3) ∧
                 ((q ^ (W0 + 4 * i.val) * ((q : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                      2 ^ (blockExp p i - 3) ≤ 6)
              then 1 - 4 * δQ q else 1) =
            ∏ i ∈ act,
              (if 1 ≤ ((q ^ (W0 + 4 * i.val) * ((q : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                    2 ^ (blockExp p i - 3) ∧
                  ((q ^ (W0 + 4 * i.val) * ((q : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                    2 ^ (blockExp p i - 3) ≤ 6
              then 1 - 4 * δQ q else 1) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin L => isActiveBlockN (p.2.2 i))]
          have hnot1 : ∏ i ∈ Finset.univ.filter (fun i : Fin L => ¬ isActiveBlockN (p.2.2 i)),
              (if isActiveBlockN (p.2.2 i) ∧
                (1 ≤ ((q ^ (W0 + 4 * i.val) * ((q : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                      2 ^ (blockExp p i - 3) ∧
                 ((q ^ (W0 + 4 * i.val) * ((q : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
                      2 ^ (blockExp p i - 3) ≤ 6)
              then 1 - 4 * δQ q else 1) = 1 :=
            Finset.prod_eq_one fun i hi => ite_eq_right fun h => (Finset.mem_filter.mp hi).2 h.1
          rw [hnot1, mul_one]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hact : isActiveBlockN (p.2.2 i) := (Finset.mem_filter.mp hi).2
          by_cases h2 : 1 ≤ ((q ^ (W0 + 4 * i.val) * ((q : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
              2 ^ (blockExp p i - 3) ∧
              ((q ^ (W0 + 4 * i.val) * ((q : ZMod (2 ^ E_cap)) ^ j * w₀).val) % 2 ^ blockExp p i) /
              2 ^ (blockExp p i - 3) ≤ 6
          · rw [ite_eq_left ⟨hact, h2⟩, ite_eq_left h2]
          · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
        rw [hfilt]
        symm
        refine Finset.prod_bij (fun t _ => emb t)
          (fun t _ => Finset.orderEmbOfFin_mem act rfl t)
          (fun t₁ _ t₂ _ h => emb.injective h)
          (fun i hi => ?_) (fun _ _ => rfl)
        have hrng : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi
        obtain ⟨t, rfl⟩ := hrng
        exact ⟨t, Finset.mem_univ t, rfl⟩
      have hunif_avg : (M : ℝ)⁻¹ * ∑ a : ZMod M, gPost p a.val =
          ∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ q else 1 := by
        have hsum_range : ∑ a : ZMod M, gPost p a.val = ∑ j ∈ Finset.range M, gPost p j :=
          Finset.sum_bij (fun a _ => a.val)
            (fun a _ => Finset.mem_range.mpr (ZMod.val_lt a))
            (fun a₁ _ a₂ _ h => ZMod.val_injective M h)
            (fun j hj => ⟨(j : ZMod M), Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]⟩)
            (fun _ _ => rfl)
        rw [hsum_range]
        simp_rw [hprod_act]
        have hqsq8 : q ^ 2 % 8 = 1 := by
          obtain ⟨k, rfl⟩ := hq
          have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
          have heven : 2 ∣ k * (k + 1) := by
            rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (t + t + 1), by ring⟩
            · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
          obtain ⟨t, ht⟩ := heven; omega
        have hL13 := lemma_universal_odd_q_fresh_bits hq hq3 (s := s) (E_max := E_cap)
          (by omega) w₀ hw₀_odd
          (fun t => blockExp p (emb t))
          (fun t => q ^ (W0 + 4 * (emb t).val))
          (fun t => ⟨by dsimp only [blockExp]; have := wordSumN_ge_len p.2.1; omega,
            by dsimp only [blockExp, postSum] at *; have := blockPrefixSumN_le_blockSumN p.2.2 (emb t); omega⟩)
          (fun t₁ t₂ hlt => by
            dsimp only [blockExp]
            have := blockPrefixSumN_gap p.2.2 (emb.strictMono hlt)
            omega)
          (fun t => by
            have heven : W0 + 4 * (emb t).val = 2 * (W0 / 2 + 2 * (emb t).val) := by omega
            rw [heven, pow_mul, Nat.pow_mod, hqsq8, one_pow]; rfl)
        have hM_cast : (M : ℝ) = (2 : ℝ) ^ (E_cap - v0 q + 1) := by dsimp only [M]; push_cast; rfl
        rw [hM_cast, hL13]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin L => isActiveBlockN (p.2.2 i))]
        have h1 : ∏ i ∈ act, (if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ q else 1) = (1 - 3 * δQ q) ^ s := by
          rw [Finset.prod_congr rfl (fun i hi => ite_eq_left (Finset.mem_filter.mp hi).2), Finset.prod_const]
        have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin L => ¬ isActiveBlockN (p.2.2 i)),
            (if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ q else 1) = 1 :=
          Finset.prod_eq_one fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2
        change (1 - 3 * δQ q) ^ s = (∏ i ∈ act, _) * _
        rw [h1, h2, mul_one]
      have htv := lemma_biased_binomial_mod_M_fourier_tv (K := K) (M := M) hρ0 hρ1 (by omega) hM_ge2
      calc ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) * gPost p j
          ≤ ∑ j ∈ Finset.range (K + 1), (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) * gPost p j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
              mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0.le _))
                (pow_nonneg (by linarith) _)) (hgPost_nonneg p j)
        _ = ∑ a : ZMod M, binomModDistBiased K M ρ a * gPost p a.val := hgroup
        _ = (M : ℝ)⁻¹ * ∑ a : ZMod M, gPost p a.val +
            ∑ a : ZMod M, (binomModDistBiased K M ρ a - (M : ℝ)⁻¹) * gPost p a.val := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ q else 1) +
            ∑ a : ZMod M, |binomModDistBiased K M ρ a - (M : ℝ)⁻¹| := by
            rw [hunif_avg]
            refine add_le_add le_rfl (Finset.sum_le_sum fun a _ => ?_)
            calc (binomModDistBiased K M ρ a - (M : ℝ)⁻¹) * gPost p a.val
                ≤ |binomModDistBiased K M ρ a - (M : ℝ)⁻¹| * gPost p a.val :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (hgPost_nonneg p a.val)
              _ ≤ |binomModDistBiased K M ρ a - (M : ℝ)⁻¹| :=
                  mul_le_of_le_one_right (abs_nonneg _) (hgPost_le_one p a.val)
        _ ≤ _ := by linarith
    have hsum_goodBox_le1 : ∑ p ∈ goodBox, postWeight p ≤ 1 := by
      calc ∑ p ∈ goodBox, postWeight p ≤ ∑' p : PostType, postWeight p :=
            Summable.sum_le_tsum goodBox (fun p _ => hpostWeight_nonneg p) hsumm_post
        _ = 1 := htsum_post
    have hsum_active_le : ∑ p ∈ goodBox, postWeight p *
          (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ q else 1) ≤ q_act ^ L := by
      obtain ⟨hLs, hLv⟩ := tsum_blockWeightB_active_prod hρ0 hρ1
        (α := 1 - 3 * δQ q) (by linarith [four_mul_δQ_lt_one hq3]) (by linarith [δQ_pos hq3]) L
      have hqact_eq : 1 - 2 * ρ ^ 2 * (1 - ρ) * (1 - (1 - 3 * δQ q)) = q_act := by
        dsimp only [q_act, ηQ]; ring
      rw [hqact_eq] at hLv
      have h23 := summable_prod_mul_w (wordWeightB ρ (k := W0))
        (fun v : Fin L → (Fin 4 → ℕ) => blockWeightB ρ v * ∏ i : Fin L, if isActiveBlockN (v i) then 1 - 3 * δQ q else 1)
        (summable_wordWeightB hρ0 hρ1 W0) hLs (wordWeightB_nonneg hρ0 hρ1)
        (fun v => mul_nonneg (blockWeightB_nonneg hρ0 hρ1 v)
          (Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [four_mul_δQ_lt_one hq3]))
      have h123 := summable_prod_mul_w (geomBiased ρ)
        (fun p : (Fin W0 → ℕ) × (Fin L → (Fin 4 → ℕ)) =>
          wordWeightB ρ p.1 * (blockWeightB ρ p.2 * ∏ i : Fin L, if isActiveBlockN (p.2 i) then 1 - 3 * δQ q else 1))
        (summable_geomBiased hρ0 hρ1) h23 (geomBiased_nonneg hρ0 hρ1)
        (fun p => mul_nonneg (wordWeightB_nonneg hρ0 hρ1 p.1) (mul_nonneg (blockWeightB_nonneg hρ0 hρ1 p.2)
          (Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [four_mul_δQ_lt_one hq3])))
      have hrew : (fun p : PostType => postWeight p *
          (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ q else 1)) =
          fun p => geomBiased ρ p.1 * (wordWeightB ρ p.2.1 * (blockWeightB ρ p.2.2 *
            ∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ q else 1)) := by
        ext ⟨r, u0, v⟩; dsimp only [postWeight]; ring
      have hprod_s : Summable (fun p : PostType => postWeight p *
          (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ q else 1)) := by
        rwa [hrew]
      have htsum_val : ∑' p : PostType, postWeight p *
          (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ q else 1) = q_act ^ L := by
        rw [hrew, ← (summable_geomBiased hρ0 hρ1).tsum_mul_tsum h23 h123,
          ← (summable_wordWeightB hρ0 hρ1 W0).tsum_mul_tsum hLs h23,
          tsum_geomBiased hρ0 hρ1, tsum_wordWeightB hρ0 hρ1 W0, one_mul, one_mul, hLv]
      calc ∑ p ∈ goodBox, postWeight p * (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ q else 1)
          ≤ ∑' p : PostType, postWeight p * (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ q else 1) :=
            Summable.sum_le_tsum goodBox (fun p _ => mul_nonneg (hpostWeight_nonneg p)
              (Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [four_mul_δQ_lt_one hq3])) hprod_s
        _ = q_act ^ L := htsum_val
    have hmain : FBiased q ρ m' ξ ≤
        (r_tail ^ K + (1 / 2 : ℝ) ^ n_post +
         Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2) +
         q_act ^ L) * MBiased q hq3 ρ m_bot := by
      have hgood_sum : ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) *
            FBiased_stop q hq3 ρ m' m_bot j K ξ ≤
          ((1 / 2 : ℝ) ^ n_post +
           Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2) +
           q_act ^ L) * MBiased q hq3 ρ m_bot := by
        have h1 : ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) *
              FBiased_stop q hq3 ρ m' m_bot j K ξ ≤
            (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) *
              ((1 / 2 : ℝ) ^ n_post + ∑ p ∈ goodBox, postWeight p * gPost p j)) * MBiased q hq3 ρ m_bot := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [mul_assoc ((Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j))]
          exact mul_le_mul_of_nonneg_left (hgood_j j hj)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0.le _)) (pow_nonneg (by linarith) _))
        have h2 : ∑ j ∈ Sgood, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) *
              ((1 / 2 : ℝ) ^ n_post + ∑ p ∈ goodBox, postWeight p * gPost p j) =
            (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j)) * (1 / 2 : ℝ) ^ n_post +
            ∑ p ∈ goodBox, postWeight p *
              (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) * gPost p j) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
        have h3 : ∑ p ∈ goodBox, postWeight p *
              (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) * gPost p j) ≤
            q_act ^ L +
            Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2) := by
          calc ∑ p ∈ goodBox, postWeight p *
                  (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j) * gPost p j)
              ≤ ∑ p ∈ goodBox, postWeight p *
                  ((∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ q else 1) +
                   Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2)) :=
                Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (havg_p p hp) (hpostWeight_nonneg p)
            _ = (∑ p ∈ goodBox, postWeight p * (∏ i : Fin L, if isActiveBlockN (p.2.2 i) then 1 - 3 * δQ q else 1)) +
                (∑ p ∈ goodBox, postWeight p) *
                  (Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2)) := by
                simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
            _ ≤ q_act ^ L +
                1 * (Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2)) :=
                add_le_add hsum_active_le (mul_le_mul_of_nonneg_right hsum_goodBox_le1 (by positivity))
            _ = _ := by ring
        have h4 : (∑ j ∈ Sgood, (Nat.choose K j : ℝ) * ρ ^ j * (1 - ρ) ^ (K - j)) * (1 / 2 : ℝ) ^ n_post ≤
            (1 / 2 : ℝ) ^ n_post := by
          simpa using mul_le_mul_of_nonneg_right hsum_P_le1 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n_post)
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [h2, h3, h4]) (MBiased_nonneg hq3 ρ m_bot))
      calc FBiased q ρ m' ξ ≤ _ := hcoin
        _ = _ := hsplit_j
        _ ≤ _ := add_le_add hgood_sum hbad_j
        _ = _ := by ring
    -- Dominate all 4 terms by `r_base ^ L`!
    have herr1 : r_tail ^ K ≤ r_base ^ L := by
      have hN_le_K : N_tail * L ≤ K := by
        have h1 := nat_le_two_pow_half_w L (by omega)
        have h2 : 2 ^ (L / 2) * 2 ^ (L / 2) ≤ 2 ^ L := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hNt : N_tail ≤ L / 2 := by
          have : 2 * N_tail + 2 ≤ L_min := (le_max_left _ _).trans (le_max_right _ _)
          omega
        have hNt2 : N_tail ≤ 2 ^ (L / 2) := hNt.trans Nat.lt_two_pow_self.le
        calc N_tail * L ≤ 2 ^ (L / 2) * 2 ^ (L / 2) := Nat.mul_le_mul hNt2 h1
          _ ≤ 2 ^ L := h2
          _ ≤ K := h2L_le_K
      calc r_tail ^ K ≤ r_tail ^ (N_tail * L) := pow_le_pow_of_le_one hr_tail0.le hr_tail1.le hN_le_K
        _ = (r_tail ^ N_tail) ^ L := pow_mul r_tail N_tail L
        _ ≤ r_base ^ L := pow_le_pow_left₀ (pow_nonneg hr_tail0.le _) hN_tail.le L
    have herr2 : (1 / 2 : ℝ) ^ n_post ≤ r_base ^ L := by
      have hLn : L ≤ n_post := by dsimp only [n_post]; omega
      calc (1 / 2 : ℝ) ^ n_post ≤ (1 / 2 : ℝ) ^ L := pow_le_pow_of_le_one (by norm_num) (by norm_num) hLn
        _ ≤ r_base ^ L := pow_le_pow_left₀ (by norm_num) hr_base_ge_half L
    have herr3 : Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2) ≤
        r_base ^ L := by
      have hEcap_le : E_cap ≤ 5 * B_sum * L := by
        dsimp only [E_cap, n_post]
        have : 1 + W0 + 4 * L ≤ 5 * L := by omega
        calc B_sum * (1 + W0 + 4 * L) ≤ B_sum * (5 * L) := Nat.mul_le_mul_left B_sum this
          _ = 5 * B_sum * L := by ring
      have hM_le : M ≤ 2 ^ (5 * B_sum * L) := by
        dsimp only [M]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hM2_le : M ^ 2 * 2 ^ ((5 * B_sum + 1) * L) * 2 ^ (L / 2) ≤ K := by
        have hCL_ineq : 10 * B_sum * L + (5 * B_sum + 1) * L + L / 2 ≤ C_L * L := by
          have h1 : 10 * B_sum * L + (5 * B_sum + 1) * L = (15 * B_sum + 1) * L := by ring
          have h2 : L / 2 ≤ L := Nat.div_le_self L 2
          have h3 : (15 * B_sum + 1) * L + L = (15 * B_sum + 2) * L := by ring
          have h4 : (15 * B_sum + 2) * L ≤ C_L * L :=
            Nat.mul_le_mul_right L (by dsimp only [C_L]; omega)
          omega
        calc M ^ 2 * 2 ^ ((5 * B_sum + 1) * L) * 2 ^ (L / 2)
            ≤ (2 ^ (5 * B_sum * L)) ^ 2 * 2 ^ ((5 * B_sum + 1) * L) * 2 ^ (L / 2) := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM_le 2))
          _ = 2 ^ (10 * B_sum * L + (5 * B_sum + 1) * L + L / 2) := by
              rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (C_L * L) := Nat.pow_le_pow_right (by decide) hCL_ineq
          _ ≤ K := h2powL_le_K
      have hN2_le : 1 ≤ 8 * ρ * (1 - ρ) * ((2 ^ (L / 2) : ℕ) : ℝ) := by
        have hLhalf : N_err2 ≤ L / 2 := by
          have : 2 * N_err2 + 2 ≤ L_min :=
            (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
          omega
        have h1 : 1 / (8 * ρ * (1 - ρ)) < ((2 ^ (L / 2) : ℕ) : ℝ) :=
          lt_of_lt_of_le hN_err2 (by exact_mod_cast hLhalf.trans Nat.lt_two_pow_self.le)
        have h8pos : 0 < 8 * ρ * (1 - ρ) := mul_pos (mul_pos (by norm_num) hρ0) (by linarith only [hρ1])
        have h2 := ((div_lt_iff₀ h8pos).mp h1).le
        rw [mul_comm] at h2
        exact h2
      have hexp_arg : -(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2 ≤ -(2 : ℝ) ^ ((5 * B_sum + 1) * L) := by
        have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by exact_mod_cast (by positivity : 0 < M ^ 2)
        have hK_r : (M : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * B_sum + 1) * L) * ((2 ^ (L / 2) : ℕ) : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast hM2_le
        have h8nn : 0 ≤ 8 * ρ * (1 - ρ) :=
          mul_nonneg (mul_nonneg (by norm_num) hρ0.le) (by linarith only [hρ1])
        have h1 : (2 : ℝ) ^ ((5 * B_sum + 1) * L) * (M : ℝ) ^ 2 ≤ 8 * ρ * (1 - ρ) * (K : ℝ) := by
          calc (2 : ℝ) ^ ((5 * B_sum + 1) * L) * (M : ℝ) ^ 2
              = 1 * ((M : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * B_sum + 1) * L)) := by ring
            _ ≤ (8 * ρ * (1 - ρ) * ((2 ^ (L / 2) : ℕ) : ℝ)) * ((M : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * B_sum + 1) * L)) :=
                mul_le_mul_of_nonneg_right hN2_le (by positivity)
            _ = 8 * ρ * (1 - ρ) * ((M : ℝ) ^ 2 * (2 : ℝ) ^ ((5 * B_sum + 1) * L) * ((2 ^ (L / 2) : ℕ) : ℝ)) := by ring
            _ ≤ 8 * ρ * (1 - ρ) * (K : ℝ) := mul_le_mul_of_nonneg_left hK_r h8nn
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hM2_pos]
        exact h1
      have hsqrt_le : Real.sqrt ((M : ℝ) - 1) ≤ (2 : ℝ) ^ (5 * B_sum * L) := by
        have h1 : Real.sqrt ((M : ℝ) - 1) ≤ (M : ℝ) := by
          have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
          rw [Real.sqrt_le_iff]; exact ⟨by linarith only [hM1], by nlinarith only [hM1]⟩
        exact h1.trans (by exact_mod_cast hM_le)
      have hexp_inv : Real.exp (-(2 : ℝ) ^ ((5 * B_sum + 1) * L)) ≤ ((2 : ℝ) ^ ((5 * B_sum + 1) * L))⁻¹ := by
        rw [Real.exp_neg]
        refine inv_anti₀ (by positivity) ?_
        linarith only [Real.add_one_le_exp ((2 : ℝ) ^ ((5 * B_sum + 1) * L))]
      have h2inv : (2 : ℝ) ^ (5 * B_sum * L) * ((2 : ℝ) ^ ((5 * B_sum + 1) * L))⁻¹ = (1 / 2 : ℝ) ^ L := by
        rw [one_div, inv_pow]
        have hadd : (2 : ℝ) ^ ((5 * B_sum + 1) * L) = (2 : ℝ) ^ (5 * B_sum * L) * (2 : ℝ) ^ L := by
          rw [← pow_add]; congr 1; ring
        rw [hadd]
        have h1 : (2 : ℝ) ^ (5 * B_sum * L) ≠ 0 := by positivity
        have h2 : (2 : ℝ) ^ L ≠ 0 := by positivity
        field_simp [h1, h2]
      calc Real.sqrt ((M : ℝ) - 1) * Real.exp (-(8 * ρ * (1 - ρ) * (K : ℝ)) / (M : ℝ) ^ 2)
          ≤ (2 : ℝ) ^ (5 * B_sum * L) * Real.exp (-(2 : ℝ) ^ ((5 * B_sum + 1) * L)) :=
            mul_le_mul hsqrt_le (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
        _ ≤ (2 : ℝ) ^ (5 * B_sum * L) * ((2 : ℝ) ^ ((5 * B_sum + 1) * L))⁻¹ :=
            mul_le_mul_of_nonneg_left hexp_inv (by positivity)
        _ = (1 / 2 : ℝ) ^ L := h2inv
        _ ≤ r_base ^ L := pow_le_pow_left₀ (by norm_num) hr_base_ge_half L
    have herr4 : q_act ^ L ≤ r_base ^ L :=
      pow_le_pow_left₀ (by dsimp only [q_act]; linarith only [hη0, hηhalf]) hqact_le L
    exact hmain.trans (mul_le_mul_of_nonneg_right (by linarith only [herr1, herr2, herr3, herr4])
      (MBiased_nonneg hq3 ρ m_bot))
  -- Now set up the adaptive stage induction threshold `B_min`!
  set c_star : ℝ := -Real.log r_base / ((5 * (C_L : ℝ)) * Real.log 2)
  have hlogr_neg : Real.log r_base < 0 := Real.log_neg hr_base_pos hr_base_lt1
  have hc_pos : 0 < c_star := div_pos (by linarith) (by positivity)
  set C₁ : ℝ := 5 * r_base⁻¹ ^ 2
  have hC₁_pos : 0 < C₁ := by positivity
  set B_min : ℕ := max 1000 (max (4 * C_L * L_min + 20) (8 * (D + W0 + q + 100)))
  refine ⟨D, B_min, C₁, c_star, hD10, hC₁_pos, hc_pos, fun m hm => ?_⟩
  set b : ℕ := Nat.log 2 m
  have hb_ge1000 : 1000 ≤ b := (le_max_left _ _).trans hm
  have hb_big : 8 * (D + W0 + q + 100) ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hm_ne0 : m ≠ 0 := by intro h0; subst h0; simp [b] at hb_ge1000
  have h2b_le : 2 ^ b ≤ m := Nat.pow_log_le_self 2 hm_ne0
  have hm_lt : m < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hb_le_qpow : b ≤ 2 ^ (b / 4 + 2) := by
    have h1 := nat_le_two_pow_half_w (b / 2) (by omega)
    have hdiv : b / 2 / 2 = b / 4 := by omega
    rw [hdiv] at h1
    have hpow : 2 ^ (b / 4 + 2) = 4 * 2 ^ (b / 4) := by rw [pow_add]; norm_num; ring
    omega
  have hm_2D : 2 * D ≤ m :=
    (by omega : 2 * D ≤ b).trans (Nat.lt_two_pow_self.le.trans h2b_le)
  set K_thr : ℕ := Nat.sqrt (Nat.sqrt m)
  set J : ℕ := b
  set ε₂ : ℝ := 4 * r_base ^ (Nat.log 2 K_thr / C_L)
  have hε₂_nonneg : 0 ≤ ε₂ := by positivity
  have hlogKthr_ge : b ≤ 4 * Nat.log 2 K_thr + 4 := by
    have h1 : m < (K_thr + 1) ^ 4 := by
      have hs1 : m < (Nat.sqrt m + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt m
      have hs2 : Nat.sqrt m + 1 ≤ (K_thr + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (Nat.sqrt m)
      calc m < (Nat.sqrt m + 1) ^ 2 := hs1
        _ ≤ ((K_thr + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hs2 2
        _ = (K_thr + 1) ^ 4 := by rw [← pow_mul]
    have h2 : K_thr + 1 ≤ 2 ^ (Nat.log 2 K_thr + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) K_thr
    have h3 : 2 ^ b < 2 ^ (4 * (Nat.log 2 K_thr + 1)) := by
      calc 2 ^ b ≤ m := h2b_le
        _ < (K_thr + 1) ^ 4 := h1
        _ ≤ (2 ^ (Nat.log 2 K_thr + 1)) ^ 4 := Nat.pow_le_pow_left h2 4
        _ = 2 ^ (4 * (Nat.log 2 K_thr + 1)) := by rw [← pow_mul, mul_comm]
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3
    omega
  have hLmin_Kthr : L_min ≤ Nat.log 2 K_thr / C_L := by
    have hb_CL : 4 * C_L * L_min + 20 ≤ b :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hm)
    have h1 : 4 * (C_L * L_min) + 20 ≤ b := by rw [← mul_assoc]; exact hb_CL
    have hmul : L_min * C_L ≤ Nat.log 2 K_thr := by rw [mul_comm]; omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  have hL_small_all : ∀ K : ℕ, 2 ^ K < q ^ m → 1 + W0 + 4 * (Nat.log 2 K / C_L) ≤ m / D := by
    intro K h2Km
    have hK_lt_qm : K < q * m := by
      have hq_le : q ^ m ≤ (2 ^ q) ^ m := Nat.pow_le_pow_left Nat.lt_two_pow_self.le m
      have hpow : 2 ^ K < 2 ^ (q * m) := by rw [pow_mul]; exact h2Km.trans_le hq_le
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    have hK_lt_2b : K < 2 ^ (2 * b) := by
      calc K < q * m := hK_lt_qm
        _ ≤ 2 ^ q * 2 ^ (b + 1) := Nat.mul_le_mul Nat.lt_two_pow_self.le hm_lt.le
        _ = 2 ^ (q + (b + 1)) := (pow_add 2 q (b + 1)).symm
        _ ≤ 2 ^ (2 * b) := Nat.pow_le_pow_right (by decide) (by omega)
    have hlogK_le : Nat.log 2 K ≤ 2 * b := by
      calc Nat.log 2 K ≤ Nat.log 2 (2 ^ (2 * b)) := Nat.log_mono_right hK_lt_2b.le
        _ = 2 * b := Nat.log_pow (by decide : 1 < 2) _
    have hdiv_le : Nat.log 2 K / C_L ≤ 2 * b := (Nat.div_le_self _ _).trans hlogK_le
    have hmul_le : D * (1 + W0 + 4 * (Nat.log 2 K / C_L)) ≤ m := by
      have h1 : 1 + W0 + 4 * (Nat.log 2 K / C_L) ≤ 10 * b := by omega
      have hD_le_b : D ≤ b := by omega
      have h2 : D * (10 * b) ≤ 16 * (b * b) := by
        calc D * (10 * b) ≤ b * (10 * b) := Nat.mul_le_mul_right _ hD_le_b
          _ = 10 * (b * b) := by ring
          _ ≤ 16 * (b * b) := Nat.mul_le_mul_right _ (by decide)
      have h3 : 16 * (b * b) ≤ 2 ^ (b / 2 + 8) := by
        have hbb : b * b ≤ 2 ^ (b / 4 + 2) * 2 ^ (b / 4 + 2) := Nat.mul_le_mul hb_le_qpow hb_le_qpow
        have hpow : 16 * (2 ^ (b / 4 + 2) * 2 ^ (b / 4 + 2)) ≤ 2 ^ (b / 2 + 8) := by
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        calc 16 * (b * b) ≤ 16 * (2 ^ (b / 4 + 2) * 2 ^ (b / 4 + 2)) := Nat.mul_le_mul_left 16 hbb
          _ ≤ 2 ^ (b / 2 + 8) := hpow
      calc D * (1 + W0 + 4 * (Nat.log 2 K / C_L))
          ≤ D * (10 * b) := Nat.mul_le_mul_left D h1
        _ ≤ 16 * (b * b) := h2
        _ ≤ 2 ^ (b / 2 + 8) := h3
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ m := h2b_le
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul_le)
  -- Adaptive stage induction over `j ≤ J`
  have hstage : ∀ j : ℕ, ∀ t : ℕ, t + j * (K_thr + 4) ≤ m / (2 * D) →
      ∀ ξ : ZMod (q ^ (m - t)), ¬ q ∣ ξ.val →
        FBiased q ρ (m - t) ξ ≤ (r_base ^ j + ε₂) * MBiased q hq3 ρ (m / D) := by
    intro j
    induction j with
    | zero =>
      intro t ht ξ hξ
      have hmbot_le : m / D ≤ m - t := by
        have hdiv1 : m / (2 * D) ≤ m / D := Nat.div_le_div_left (by omega) (by omega)
        have hdiv2 : 10 * (m / D) ≤ m :=
          (Nat.mul_le_mul_right _ hD10).trans (by rw [mul_comm]; exact Nat.div_mul_le_self m D)
        omega
      have h1 : FBiased q ρ (m - t) ξ ≤ MBiased q hq3 ρ (m / D) :=
        (FBiased_le_MBiased hq3 ρ (by
          have : 1 ≤ m / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          omega) hξ).trans (MBiased_antitone hq hq3 hρ0 hρ1 hmbot_le)
      have h2 : MBiased q hq3 ρ (m / D) ≤ (r_base ^ 0 + ε₂) * MBiased q hq3 ρ (m / D) := by
        rw [pow_zero]
        nlinarith only [MBiased_nonneg hq3 ρ (m / D), hε₂_nonneg]
      exact h1.trans h2
    | succ j ih =>
      intro t ht ξ hξ
      have hm'_lo : m - m / (2 * D) ≤ m - t := by omega
      have hm'_hi : m - t ≤ m := Nat.sub_le m t
      have hmt_ge4 : 4 ≤ m - t := by
        have hdiv1 : m / (2 * D) ≤ m / D := Nat.div_le_div_left (by omega) (by omega)
        have hdiv2 : 10 * (m / D) ≤ m :=
          (Nat.mul_le_mul_right _ hD10).trans (by rw [mul_comm]; exact Nat.div_mul_le_self m D)
        omega
      by_cases hfar : isFarQ q (m - t) ξ
      · have hsub0 : FBiased q ρ (m - t) ξ ≤ (1 - ηQ q ρ) * ((r_base ^ j + ε₂) * MBiased q hq3 ρ (m / D)) :=
          FBiased_two_step_far_le_sub hq hq3 hρ0 hρ1 (by omega) hξ hfar (fun η hη => by
            have hsub : m - t - 2 = m - (t + 2) := by omega
            have ht2 : t + 2 + j * (K_thr + 4) ≤ m / (2 * D) := by
              rw [Nat.succ_mul] at ht; omega
            have hih := ih (t + 2) ht2
            rw [← hsub] at hih
            exact hih η hη)
        have hle : (1 - ηQ q ρ) * ((r_base ^ j + ε₂) * MBiased q hq3 ρ (m / D)) ≤
            (r_base ^ (j + 1) + ε₂) * MBiased q hq3 ρ (m / D) := by
          have h2 : r_base * (r_base ^ j + ε₂) ≤ r_base ^ (j + 1) + ε₂ := by
            rw [pow_succ']; nlinarith only [hr_base_lt1, hε₂_nonneg]
          have h3 : (1 - ηQ q ρ) * (r_base ^ j + ε₂) ≤ r_base * (r_base ^ j + ε₂) :=
            mul_le_mul_of_nonneg_right h1subη_le (add_nonneg (pow_nonneg hr_base_pos.le j) hε₂_nonneg)
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (h3.trans h2) (MBiased_nonneg hq3 ρ (m / D))
        exact hsub0.trans hle
      · obtain ⟨u, hu0, hu4q, huy⟩ := signed_rep_of_not_isFarQ hq hq3 (by omega) hξ hfar
        set K : ℕ := u.natAbs.factorization 2
        by_cases hK : K ≤ K_thr
        · have hm'_ge : K + 4 ≤ m - t := by
            have hK4 : K_thr + 4 ≤ m / (2 * D) := by
              have : 1 * (K_thr + 4) ≤ (j + 1) * (K_thr + 4) := Nat.mul_le_mul_right _ (by omega)
              omega
            have hdiv1 : 2 * (m / (2 * D)) ≤ m :=
              (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2 * D)).trans (Nat.mul_div_le m (2 * D))
            omega
          have hsub1 : FBiased q ρ (m - t) ξ ≤ r_sub1 * ((r_base ^ j + ε₂) * MBiased q hq3 ρ (m / D)) :=
            lemma_biased_subcase1 hq hq3 hρ0 hρ1 K (m - t) hm'_ge ξ hξ u hu0 hu4q huy rfl
              ((r_base ^ j + ε₂) * MBiased q hq3 ρ (m / D))
              (mul_nonneg (add_nonneg (pow_nonneg hr_base_pos.le j) hε₂_nonneg) (MBiased_nonneg hq3 ρ (m / D)))
              (fun n hn1 hn2 η hη => by
                set t' := m - n
                have ht'eq : m - t' = n := by dsimp only [t']; omega
                have hstep_le : t' ≤ t + (K_thr + 4) := by dsimp only [t'] at *; omega
                have ht'_le : t' + j * (K_thr + 4) ≤ m / (2 * D) := by
                  rw [Nat.succ_mul] at ht; omega
                have hih := ih t' ht'_le
                rw [ht'eq] at hih
                exact hih η hη)
          have hle : r_sub1 * ((r_base ^ j + ε₂) * MBiased q hq3 ρ (m / D)) ≤
              (r_base ^ (j + 1) + ε₂) * MBiased q hq3 ρ (m / D) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (MBiased_nonneg hq3 ρ (m / D))
            have h1 : r_sub1 * (r_base ^ j + ε₂) ≤ r_base * (r_base ^ j + ε₂) :=
              mul_le_mul_of_nonneg_right hrsub1_le (add_nonneg (pow_nonneg hr_base_pos.le j) hε₂_nonneg)
            have h2 : r_base * (r_base ^ j + ε₂) ≤ r_base ^ (j + 1) + ε₂ := by
              rw [pow_succ']; nlinarith only [hr_base_lt1, hε₂_nonneg]
            exact h1.trans h2
          exact hsub1.trans hle
        · push Not at hK
          have h2Km : 2 ^ K < q ^ m := by
            have hpow2 : 2 ^ K ∣ u.natAbs := Nat.ordProj_dvd u.natAbs 2
            have h2K_le_u : 2 ^ K ≤ u.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hu0) hpow2
            have hu_le : u.natAbs ≤ 4 * q * u.natAbs := Nat.le_mul_of_pos_left _ (by omega)
            have hqm_mono : q ^ (m - t) ≤ q ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m t)
            omega
          have hL_ge : L_min ≤ Nat.log 2 K / C_L :=
            hLmin_Kthr.trans (Nat.div_le_div_right (Nat.log_mono_right hK.le))
          have hsub2 := hsubcase2 hm_2D hm'_lo hm'_hi hξ hu0 hu4q huy rfl hL_ge (hL_small_all K h2Km)
          have hlog_mono : Nat.log 2 K_thr / C_L ≤ Nat.log 2 K / C_L :=
            Nat.div_le_div_right (Nat.log_mono_right hK.le)
          have hpow_le : r_base ^ (Nat.log 2 K / C_L) ≤ r_base ^ (Nat.log 2 K_thr / C_L) :=
            pow_le_pow_of_le_one hr_base_pos.le hr_base_lt1.le hlog_mono
          have h1 : 4 * r_base ^ (Nat.log 2 K / C_L) * MBiased q hq3 ρ (m / D) ≤
              ε₂ * MBiased q hq3 ρ (m / D) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
              (MBiased_nonneg hq3 ρ (m / D))
          have h2 : ε₂ * MBiased q hq3 ρ (m / D) ≤ (r_base ^ (j + 1) + ε₂) * MBiased q hq3 ρ (m / D) :=
            mul_le_mul_of_nonneg_right (by linarith only [pow_nonneg hr_base_pos.le (j + 1)])
              (MBiased_nonneg hq3 ρ (m / D))
          exact hsub2.trans (h1.trans h2)
  have hJ_depth : 0 + J * (K_thr + 4) ≤ m / (2 * D) := by
    have hKthr_le : K_thr ≤ 2 ^ (b / 4 + 2) := by
      have hs1 : Nat.sqrt m ≤ 2 ^ (b / 2 + 1) := by
        refine (Nat.sqrt_lt'.mpr ?_).le
        calc m < 2 ^ (b + 1) := hm_lt
          _ ≤ 2 ^ (2 * (b / 2 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = (2 ^ (b / 2 + 1)) ^ 2 := by rw [sq, ← pow_add]; congr 1; omega
      refine (Nat.sqrt_lt'.mpr ?_).le
      calc Nat.sqrt m ≤ 2 ^ (b / 2 + 1) := hs1
        _ < 2 ^ (b / 2 + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
        _ ≤ 2 ^ (2 * (b / 4 + 2)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2 ^ (b / 4 + 2)) ^ 2 := by rw [sq, ← pow_add]; congr 1; omega
    have h4_le : 4 ≤ 2 ^ (b / 4 + 2) :=
      (by norm_num : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hmul : 2 * D * (b * (K_thr + 4)) ≤ m := by
      have h2D_le : 2 * D ≤ b := by omega
      have hprod1 : 2 * D * b ≤ 2 ^ (b / 2 + 4) := by
        have h1 : 2 * D * b ≤ b * b := Nat.mul_le_mul_right b h2D_le
        have h2 : b * b ≤ 2 ^ (b / 4 + 2) * 2 ^ (b / 4 + 2) := Nat.mul_le_mul hb_le_qpow hb_le_qpow
        have h3 : 2 ^ (b / 4 + 2) * 2 ^ (b / 4 + 2) ≤ 2 ^ (b / 2 + 4) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        exact h1.trans (h2.trans h3)
      have hprod2 : K_thr + 4 ≤ 2 ^ (b / 4 + 3) := by
        have : 2 ^ (b / 4 + 3) = 2 * 2 ^ (b / 4 + 2) := by rw [pow_succ']
        omega
      calc 2 * D * (b * (K_thr + 4)) = (2 * D * b) * (K_thr + 4) := by ring
        _ ≤ 2 ^ (b / 2 + 4) * 2 ^ (b / 4 + 3) := Nat.mul_le_mul hprod1 hprod2
        _ = 2 ^ (b / 2 + 4 + (b / 4 + 3)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ m := h2b_le
    rw [zero_add]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by dsimp only [J]; rw [mul_comm]; exact hmul)
  refine MBiased_le_of_forall hq3 ρ (by omega) fun ξ hξ => ?_
  have hJ_bound : FBiased q ρ m ξ ≤ (r_base ^ J + ε₂) * MBiased q hq3 ρ (m / D) := by
    have := hstage J 0 hJ_depth (cast (by simp) ξ) (by simpa using hξ)
    simpa using this
  have hlogm_le : Real.log (m : ℝ) / Real.log 2 ≤ (J : ℝ) + 1 := by
    rw [div_le_iff₀ hlog2]
    have hm_lt_r : (m : ℝ) < (2 : ℝ) ^ (J + 1) := by exact_mod_cast hm_lt
    have h1 := Real.log_lt_log (by exact_mod_cast (by omega : 0 < m)) hm_lt_r
    rw [Real.log_pow] at h1
    push_cast at h1; linarith only [h1]
  have hexp_ge : Real.log (m : ℝ) / (5 * (C_L : ℝ) * Real.log 2) ≤
      ((Nat.log 2 K_thr / C_L : ℕ) : ℝ) + 2 := by
    have hJ_real : (J : ℝ) ≤ 4 * (Nat.log 2 K_thr : ℝ) + 4 := by exact_mod_cast hlogKthr_ge
    have hdiv_real : (Nat.log 2 K_thr : ℝ) ≤ (C_L : ℝ) * ((Nat.log 2 K_thr / C_L : ℕ) : ℝ) + (C_L : ℝ) := by
      have : Nat.log 2 K_thr ≤ C_L * (Nat.log 2 K_thr / C_L) + C_L := by
        have := Nat.div_add_mod (Nat.log 2 K_thr) C_L
        have := Nat.mod_lt (Nat.log 2 K_thr) (by omega : 0 < C_L)
        omega
      exact_mod_cast this
    have hCL_pos_r : (0 : ℝ) < (C_L : ℝ) := by exact_mod_cast hCL_pos
    have hCL_ge1 : (1 : ℝ) ≤ (C_L : ℝ) := by exact_mod_cast hCL_pos
    rw [div_le_iff₀ (by positivity)]
    have h1 : Real.log (m : ℝ) ≤ ((J : ℝ) + 1) * Real.log 2 := (div_le_iff₀ hlog2).mp hlogm_le
    have h2 : (J : ℝ) + 1 ≤ 5 * (C_L : ℝ) * (((Nat.log 2 K_thr / C_L : ℕ) : ℝ) + 2) := by
      have hK_nn : (0 : ℝ) ≤ ((Nat.log 2 K_thr / C_L : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hJ_real, hdiv_real, hCL_ge1, hK_nn]
    have h3 := mul_le_mul_of_nonneg_right h2 hlog2.le
    linarith only [h1, h3]
  have hr_exp : r_base ^ (Nat.log 2 K_thr / C_L) ≤ r_base⁻¹ ^ 2 * Real.exp (-c_star * Real.log (m : ℝ)) := by
    have hrhs : Real.exp (-c_star * Real.log (m : ℝ)) =
        Real.exp ((Real.log (m : ℝ) / (5 * (C_L : ℝ) * Real.log 2)) * Real.log r_base) := by
      congr 1; dsimp only [c_star]; ring
    rw [hrhs]
    have hlhs : r_base ^ (Nat.log 2 K_thr / C_L) =
        Real.exp (((Nat.log 2 K_thr / C_L : ℕ) : ℝ) * Real.log r_base) := by
      rw [Real.exp_nat_mul, Real.exp_log hr_base_pos]
    have hinv2 : r_base⁻¹ ^ 2 = Real.exp (-2 * Real.log r_base) := by
      rw [inv_pow, show (-2 : ℝ) * Real.log r_base = -((2 : ℕ) * Real.log r_base) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hr_base_pos]
    rw [hlhs, hinv2, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [hexp_ge, hlogr_neg])
  have hrJ_le : r_base ^ J ≤ r_base ^ (Nat.log 2 K_thr / C_L) := by
    have hle : Nat.log 2 K_thr / C_L ≤ J := by
      have hK_le : K_thr ≤ m := (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
      have := Nat.log_mono_right (b := 2) hK_le
      exact (Nat.div_le_self _ _).trans this
    exact pow_le_pow_of_le_one hr_base_pos.le hr_base_lt1.le hle
  have htot : r_base ^ J + ε₂ ≤ C₁ * Real.exp (-c_star * Real.log (m : ℝ)) := by
    dsimp only [C₁, ε₂]; linarith only [hrJ_le, hr_exp]
  exact hJ_bound.trans (mul_le_mul_of_nonneg_right htot (MBiased_nonneg hq3 ρ (m / D)))

/-- **Part 1, Crown Jewel Theorem 1 (`theorem_universal_biased_quasipoly_fourier_decay`):**
For EVERY odd integer `q ≥ 3` (prime, prime power, or composite) and EVERY supercritical
bias `ρ ∈ (0, 1)` with `ρ * Real.log q < Real.log 2`, there exist `C > 0` and `c > 0` such that
for EVERY `m ≥ 2` and EVERY primitive frequency `ξ : ZMod (q ^ m)` (`¬ q ∣ ξ.val`),
`‖syrHatBiased q ρ m ξ‖ ≤ C * Real.exp (-c * (Real.log m) ^ 2)`. -/
theorem theorem_universal_biased_quasipoly_fourier_decay {q : ℕ} [NeZero q]
    (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsup : ρ * Real.log (q : ℝ) < Real.log 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ m : ℕ, 2 ≤ m → ∀ ξ : ZMod (q ^ m), ¬ q ∣ ξ.val →
        ‖syrHatBiased q ρ m ξ‖ ≤ C * Real.exp (-c * (Real.log (m : ℝ)) ^ 2) := by
  obtain ⟨D, B_min, C₁, c_star, hD10, hC₁, hc_star, hblock⟩ :=
    block_contraction_biased hq hq3 hρ0 hρ1 hsup
  set c₁ : ℝ := c_star / 2
  have hc₁ : 0 < c₁ := half_pos hc_star
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, B_min ≤ Nat.log 2 N₁ :=
    ⟨2 ^ B_min, by rw [Nat.log_pow (by decide : 1 < 2)]⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (Real.log (max C₁ 1) / c₁))
  set M₀ : ℕ := max (max N₁ (2 * D)) N₀
  have hM₀_log : B_min ≤ Nat.log 2 M₀ :=
    hN₁.trans (Nat.log_mono_right ((le_max_left _ _).trans (le_max_left _ _)))
  have hM₀_2D : 2 * D ≤ M₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hM₀_N₀ : N₀ ≤ M₀ := le_max_right _ _
  have hpure : ∀ m : ℕ, M₀ ≤ m →
      MBiased q hq3 ρ m ≤ Real.exp (-c₁ * Real.log (m : ℝ)) * MBiased q hq3 ρ (m / D) := by
    intro m hm
    have hb := hblock m (hM₀_log.trans (Nat.log_mono_right hm))
    have hC_kill : C₁ * Real.exp (-c₁ * Real.log (m : ℝ)) ≤ 1 := by
      have hm_gt : Real.exp (Real.log (max C₁ 1) / c₁) < (m : ℝ) :=
        lt_of_lt_of_le hN₀ (by exact_mod_cast (hM₀_N₀.trans hm))
      have hlog_gt : Real.log (max C₁ 1) / c₁ < Real.log (m : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos _) hm_gt
        rwa [Real.log_exp] at this
      have hmul : Real.log (max C₁ 1) < c₁ * Real.log (m : ℝ) := by
        have := (div_lt_iff₀ hc₁).mp hlog_gt; linarith
      have hexp : max C₁ 1 ≤ Real.exp (c₁ * Real.log (m : ℝ)) := by
        have h := Real.exp_le_exp.mpr hmul.le
        rwa [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1))] at h
      have hC_le : C₁ ≤ Real.exp (c₁ * Real.log (m : ℝ)) := (le_max_left C₁ 1).trans hexp
      have h1 := mul_le_mul_of_nonneg_right hC_le (Real.exp_pos (-c₁ * Real.log (m : ℝ))).le
      rw [← Real.exp_add, show c₁ * Real.log (m : ℝ) + -c₁ * Real.log (m : ℝ) = 0 by ring,
        Real.exp_zero] at h1
      exact h1
    have hsplit_exp : C₁ * Real.exp (-c_star * Real.log (m : ℝ)) =
        (C₁ * Real.exp (-c₁ * Real.log (m : ℝ))) * Real.exp (-c₁ * Real.log (m : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [c₁]; ring
    rw [hsplit_exp] at hb
    calc MBiased q hq3 ρ m
        ≤ (C₁ * Real.exp (-c₁ * Real.log (m : ℝ))) * Real.exp (-c₁ * Real.log (m : ℝ)) *
            MBiased q hq3 ρ (m / D) := hb
      _ ≤ 1 * Real.exp (-c₁ * Real.log (m : ℝ)) * MBiased q hq3 ρ (m / D) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_kill (Real.exp_pos _).le) (MBiased_nonneg hq3 ρ _)
      _ = Real.exp (-c₁ * Real.log (m : ℝ)) * MBiased q hq3 ρ (m / D) := by rw [one_mul]
  set a : ℝ := Real.log (2 * (D : ℝ))
  have h2D_gt1 : (1 : ℝ) < 2 * (D : ℝ) := by
    have : (10 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD10
    linarith
  have ha_pos : 0 < a := Real.log_pos h2D_gt1
  set c_qp : ℝ := c₁ / (2 * a)
  have hc_qp : 0 < c_qp := div_pos hc₁ (by positivity)
  set C : ℝ := Real.exp (c_qp * (Real.log (M₀ : ℝ)) ^ 2)
  have hC_pos : 0 < C := Real.exp_pos _
  have hM_bound : ∀ m : ℕ, 2 ≤ m → MBiased q hq3 ρ m ≤ C * Real.exp (-c_qp * (Real.log (m : ℝ)) ^ 2) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm2
      by_cases hbig : M₀ ≤ m
      · have hm'_ge2 : 2 ≤ m / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hm'_lt : m / D < m := Nat.div_lt_self (by omega) (by omega)
        have hih := ih (m / D) hm'_lt hm'_ge2
        have hstep := hpure m hbig
        have hlog_ge : Real.log (m : ℝ) - a ≤ Real.log ((m / D : ℕ) : ℝ) := by
          have hm2D : (m : ℝ) / (2 * (D : ℝ)) ≤ ((m / D : ℕ) : ℝ) := by
            have hnat : m ≤ 2 * D * (m / D) := by
              have hdm := Nat.div_add_mod m D
              have hmod := Nat.mod_lt m (by omega : 0 < D)
              have hge1 : 1 ≤ m / D := by omega
              nlinarith
            have hr : (m : ℝ) ≤ (2 * (D : ℝ)) * ((m / D : ℕ) : ℝ) := by exact_mod_cast hnat
            rw [div_le_iff₀ (by positivity)]
            linarith
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have h1 := Real.log_le_log (by positivity) hm2D
          rwa [Real.log_div hm_pos.ne' (by positivity)] at h1
        have hdiff_nonneg : 0 ≤ Real.log (m : ℝ) - a := by
          have h2D_le : (2 * (D : ℝ)) ≤ (m : ℝ) := by exact_mod_cast (hM₀_2D.trans hbig)
          have := Real.log_le_log (by positivity) h2D_le
          dsimp only [a]; linarith
        have hsq_le : (Real.log (m : ℝ) - a) ^ 2 ≤ (Real.log ((m / D : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hdiff_nonneg hlog_ge 2
        have hexp_le : -c₁ * Real.log (m : ℝ) + -c_qp * (Real.log ((m / D : ℕ) : ℝ)) ^ 2 ≤
            -c_qp * (Real.log (m : ℝ)) ^ 2 := by
          have h2a : 2 * a * c_qp = c₁ := by dsimp only [c_qp]; field_simp [ha_pos.ne']
          nlinarith [sq_nonneg a]
        calc MBiased q hq3 ρ m ≤ Real.exp (-c₁ * Real.log (m : ℝ)) * MBiased q hq3 ρ (m / D) := hstep
          _ ≤ Real.exp (-c₁ * Real.log (m : ℝ)) * (C * Real.exp (-c_qp * (Real.log ((m / D : ℕ) : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
          _ = C * Real.exp (-c₁ * Real.log (m : ℝ) + -c_qp * (Real.log ((m / D : ℕ) : ℝ)) ^ 2) := by
              rw [Real.exp_add]; ring
          _ ≤ C * Real.exp (-c_qp * (Real.log (m : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC_pos.le
      · push Not at hbig
        have hlog_le : Real.log (m : ℝ) ≤ Real.log (M₀ : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hbig.le)
        have hlog_nonneg : 0 ≤ Real.log (m : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
        have hsq_le : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (M₀ : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlog_nonneg hlog_le 2
        have h1_le : 1 ≤ C * Real.exp (-c_qp * (Real.log (m : ℝ)) ^ 2) := by
          dsimp only [C]
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        exact (MBiased_le_one hq3 hρ0 hρ1 m).trans h1_le
  exact ⟨C, c_qp, hC_pos, hc_qp, fun m hm ξ hξ =>
    (FBiased_le_MBiased hq3 ρ (by omega) hξ).trans (hM_bound m hm)⟩

/-- **Part 1, Crown Jewel Theorem 2 (`theorem_universal_biased_superpoly_fourier_decay`):**
For EVERY odd integer `q ≥ 3`, EVERY supercritical bias `ρ ∈ (0, 1)` with
`ρ * Real.log q < Real.log 2`, and EVERY `A : ℕ`, there exists `C > 0` such that for all `m ≥ 1`
and all primitive frequencies `ξ : ZMod (q ^ m)` (`¬ q ∣ ξ.val`),
`‖syrHatBiased q ρ m ξ‖ ≤ C / (m : ℝ) ^ A`. -/
theorem theorem_universal_biased_superpoly_fourier_decay {q : ℕ} [NeZero q]
    (hq : Odd q) (hq3 : 3 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsup : ρ * Real.log (q : ℝ) < Real.log 2) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (q ^ m), ¬ q ∣ ξ.val →
        ‖syrHatBiased q ρ m ξ‖ ≤ C / (m : ℝ) ^ A := by
  obtain ⟨C₀, c, hC₀, hc, hqp⟩ :=
    theorem_universal_biased_quasipoly_fourier_decay hq hq3 hρ0 hρ1 hsup
  set C : ℝ := max 1 (C₀ * Real.exp ((A : ℝ) ^ 2 / (4 * c)))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun m hm ξ hξ => ?_⟩
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.cast_one, one_pow, div_one]
    exact (norm_syrHatBiased_le_one hρ0 hρ1 1 ξ).trans (le_max_left _ _)
  · have hm2 : 2 ≤ m := by omega
    have h1 := hqp m hm2 ξ hξ
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hsq_comp : -c * (Real.log (m : ℝ)) ^ 2 ≤ (A : ℝ) ^ 2 / (4 * c) - (A : ℝ) * Real.log (m : ℝ) := by
      have hnn : 0 ≤ (2 * c * Real.log (m : ℝ) - (A : ℝ)) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (2 * c * Real.log (m : ℝ) - (A : ℝ)) ^ 2 / (4 * c) :=
        div_nonneg hnn (by linarith)
      have hid : (A : ℝ) ^ 2 / (4 * c) - (A : ℝ) * Real.log (m : ℝ) - (-c * (Real.log (m : ℝ)) ^ 2) =
          (2 * c * Real.log (m : ℝ) - (A : ℝ)) ^ 2 / (4 * c) := by
        field_simp [hc.ne']; ring
      linarith
    have hexp_mA : Real.exp (-(A : ℝ) * Real.log (m : ℝ)) = ((m : ℝ) ^ A)⁻¹ := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm_pos]
    calc ‖syrHatBiased q ρ m ξ‖
        ≤ C₀ * Real.exp (-c * (Real.log (m : ℝ)) ^ 2) := h1
      _ ≤ C₀ * Real.exp ((A : ℝ) ^ 2 / (4 * c) + -(A : ℝ) * Real.log (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀.le
          linarith
      _ = (C₀ * Real.exp ((A : ℝ) ^ 2 / (4 * c))) * Real.exp (-(A : ℝ) * Real.log (m : ℝ)) := by
          rw [Real.exp_add]; ring
      _ = (C₀ * Real.exp ((A : ℝ) ^ 2 / (4 * c))) / (m : ℝ) ^ A := by
          rw [hexp_mA, ← div_eq_mul_inv]
      _ ≤ C / (m : ℝ) ^ A :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ## Section 6: Exact Global Reload-Defect Algebra & Zero-Exception Mersenne Carry-Barrier -/

/-- Partial valuation sum `S(k) = ∑_{j < k} a(j)`. -/
def partialSum (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, a j

/-- Canonical zero-exception numerator `C_N^{(1)}(q, a) = ∑_{j < N} q^(N - 1 - j) * 2^(S j)`. -/
def canonCoeff (q : ℕ) (a : ℕ → ℕ) (N : ℕ) : ℤ :=
  ∑ j ∈ Finset.range N, (q : ℤ) ^ (N - 1 - j) * (2 : ℤ) ^ (partialSum a j)

/-- Exact global reload-defect polynomial `Δ_N(q, a, d) = ∑_{j < N} (d j - 1) * q^(N - 1 - j) * 2^(S j)`. -/
def reloadDefect (q : ℕ) (a : ℕ → ℕ) (d : ℕ → ℤ) (N : ℕ) : ℤ :=
  ∑ j ∈ Finset.range N, (d j - 1) * (q : ℤ) ^ (N - 1 - j) * (2 : ℤ) ^ (partialSum a j)

/-- **Part 2, Theorem 1 (`theorem_global_reload_defect_identity`):**
Exact telescoping identity for ANY multiplier `q`, trajectory `x`, valuation sequence `a`,
and offset sequence `d` satisfying `2^(a j) * x (j + 1) = q * x j + d j`:
`2^(S N) * x N - q^N * x 0 - C_N^{(1)}(q, a) = ∑_{j < N} (d j - 1) * q^(N - 1 - j) * 2^(S j)`. -/
theorem theorem_global_reload_defect_identity (q : ℕ) (x : ℕ → ℤ) (a : ℕ → ℕ) (d : ℕ → ℤ) :
    ∀ N : ℕ,
      (∀ j < N, (2 : ℤ) ^ (a j) * x (j + 1) = (q : ℤ) * x j + d j) →
      (2 : ℤ) ^ (partialSum a N) * x N - (q : ℤ) ^ N * x 0 - canonCoeff q a N =
        reloadDefect q a d N := by
  intro N
  induction N with
  | zero =>
    intro _
    simp [partialSum, canonCoeff, reloadDefect]
  | succ N ih =>
    intro hstep
    have hprev := ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)
    have hN := hstep N (Nat.lt_succ_self N)
    have hS : partialSum a (N + 1) = partialSum a N + a N := Finset.sum_range_succ a N
    have h0 : N + 1 - 1 - N = 0 := by omega
    have hC : canonCoeff q a (N + 1) =
        (q : ℤ) * canonCoeff q a N + (2 : ℤ) ^ (partialSum a N) := by
      unfold canonCoeff
      rw [Finset.sum_range_succ, h0, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j < N := Finset.mem_range.mp hj
      have hexp : N + 1 - 1 - j = (N - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']; ring
    have hD : reloadDefect q a d (N + 1) =
        (q : ℤ) * reloadDefect q a d N + (d N - 1) * (2 : ℤ) ^ (partialSum a N) := by
      unfold reloadDefect
      rw [Finset.sum_range_succ, h0, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j < N := Finset.mem_range.mp hj
      have hexp : N + 1 - 1 - j = (N - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']; ring
    rw [hS, pow_add, mul_assoc, hN, hC, hD, pow_succ']
    linear_combination (q : ℤ) * hprev

/-- Zero-exception (`∀ j < N, d j = 1`) forces `Δ_N = 0` identically. -/
theorem corollary_zero_exception_reload_defect_zero (q : ℕ) (x : ℕ → ℤ) (a : ℕ → ℕ)
    (d : ℕ → ℤ) (N : ℕ)
    (hstep : ∀ j < N, (2 : ℤ) ^ (a j) * x (j + 1) = (q : ℤ) * x j + d j)
    (hd : ∀ j < N, d j = 1) :
    (2 : ℤ) ^ (partialSum a N) * x N - (q : ℤ) ^ N * x 0 - canonCoeff q a N = 0 := by
  rw [theorem_global_reload_defect_identity q x a d N hstep]
  unfold reloadDefect
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [hd j (Finset.mem_range.mp hj), sub_self, zero_mul, zero_mul]

private lemma syrIter_succ_right (k n : ℕ) :
    Collatz.Theory.syrIter (k + 1) n = Collatz.Theory.syrStep (Collatz.Theory.syrIter k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (Collatz.Theory.syrStep n)

private lemma syrPath_sum_eq_partialSum (x₀ : ℕ) :
    ∀ N : ℕ,
      (Collatz.Theory.syrPath N x₀).sum =
        partialSum (fun j => Collatz.Theory.syrExp (Collatz.Theory.syrIter j x₀)) N := by
  intro N
  induction N generalizing x₀ with
  | zero => simp [Collatz.Theory.syrPath, partialSum]
  | succ N ih =>
    simp only [Collatz.Theory.syrPath, List.sum_cons]
    rw [ih (Collatz.Theory.syrStep x₀)]
    unfold partialSum
    rw [Finset.sum_range_succ']
    simp only [Collatz.Theory.syrIter, add_comm]

/-- Direct wiring to frozen `Collatz.iter` and `Collatz.Theory.syrIter`:
every odd Collatz Syracuse orbit obeys `Δ_N = 0` identically. -/
theorem corollary_collatz_iter_reload_defect_zero (x₀ : ℕ) (hx₀ : x₀ % 2 = 1) (N : ℕ) :
    let a : ℕ → ℕ := fun j => Collatz.Theory.syrExp (Collatz.Theory.syrIter j x₀)
    Collatz.Theory.syrIter N x₀ = Collatz.iter (N + partialSum a N) x₀ ∧
    (2 : ℤ) ^ (partialSum a N) * (Collatz.iter (N + partialSum a N) x₀ : ℤ) -
      (3 : ℤ) ^ N * (x₀ : ℤ) - canonCoeff 3 a N = 0 := by
  intro a
  have hiter : Collatz.Theory.syrIter N x₀ = Collatz.iter (N + partialSum a N) x₀ := by
    rw [← syrPath_sum_eq_partialSum x₀ N]
    exact Collatz.Theory.syrIter_eq_iter N x₀ hx₀
  refine ⟨hiter, ?_⟩
  rw [← hiter]
  have hzero := corollary_zero_exception_reload_defect_zero 3
    (fun j => (Collatz.Theory.syrIter j x₀ : ℤ)) a (fun _ => 1) N
    (fun j _ => by
      rw [syrIter_succ_right]
      exact_mod_cast Collatz.Theory.syrStep_factor (Collatz.Theory.syrIter j x₀))
    (fun _ _ => rfl)
  simpa [Collatz.Theory.syrIter] using hzero

/-- Any positive reload (`d j₀ ≥ 2` with `∀ j < N, d j ≥ 1`) forces exponential lower bound on `Δ_N`. -/
theorem corollary_positive_reload_exponential_defect (q : ℕ) (x : ℕ → ℤ) (a : ℕ → ℕ)
    (d : ℕ → ℤ) (N j₀ : ℕ) (hj₀ : j₀ < N)
    (hstep : ∀ j < N, (2 : ℤ) ^ (a j) * x (j + 1) = (q : ℤ) * x j + d j)
    (hd_ge : ∀ j < N, 1 ≤ d j) :
    (d j₀ - 1) * (q : ℤ) ^ (N - 1 - j₀) * (2 : ℤ) ^ (partialSum a j₀) ≤
      (2 : ℤ) ^ (partialSum a N) * x N - (q : ℤ) ^ N * x 0 - canonCoeff q a N := by
  rw [theorem_global_reload_defect_identity q x a d N hstep]
  unfold reloadDefect
  refine Finset.single_le_sum
    (f := fun j => (d j - 1) * (q : ℤ) ^ (N - 1 - j) * (2 : ℤ) ^ (partialSum a j))
    (fun j hj => ?_) (Finset.mem_range.mpr hj₀)
  have hdj : (0 : ℤ) ≤ d j - 1 := by linarith [hd_ge j (Finset.mem_range.mp hj)]
  exact mul_nonneg (mul_nonneg hdj (pow_nonneg (Int.natCast_nonneg q) _))
    (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) _)

/-- General odd-`q` Mersenne Carry-Barrier (`M_q(x) = v₂((q - 2) * x + 1)`):
every zero-exception `a = 1` step (`2 * x' = q * x + 1` with `x'` odd) strictly consumes `1` bit. -/
theorem theorem_general_q_mersenne_carry_barrier {q x x' : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (hx' : x' % 2 = 1) (hstep : 2 * x' = q * x + 1) :
    2 ≤ multiplicity 2 ((q - 2) * x + 1) ∧
    multiplicity 2 ((q - 2) * x' + 1) = multiplicity 2 ((q - 2) * x + 1) - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hid : 2 * ((q - 2) * x' + 1) = q * ((q - 2) * x + 1) := by
    zify [show 2 ≤ q by omega] at hstep ⊢
    nlinarith
  have hx'_pos : 0 < (q - 2) * x' + 1 := by omega
  have hqx_pos : 0 < (q - 2) * x + 1 := by omega
  have hval_lhs : multiplicity 2 (2 * ((q - 2) * x' + 1)) =
      1 + multiplicity 2 ((q - 2) * x' + 1) := by
    rw [Nat.multiplicity_mul (by decide) hx'_pos.ne', Nat.multiplicity_self (by decide)]
  have hq_not2 : ¬ 2 ∣ q := by obtain ⟨k, rfl⟩ := hq; omega
  have hval_q : multiplicity 2 q = 0 := multiplicity_eq_zero_of_not_dvd hq_not2
  have hval_rhs : multiplicity 2 (q * ((q - 2) * x + 1)) = multiplicity 2 ((q - 2) * x + 1) := by
    rw [Nat.multiplicity_mul (by omega) hqx_pos.ne', hval_q, zero_add]
  have hval_eq : 1 + multiplicity 2 ((q - 2) * x' + 1) = multiplicity 2 ((q - 2) * x + 1) := by
    rw [← hval_lhs, hid, hval_rhs]
  have h2_x' : 2 ^ 1 ∣ (q - 2) * x' + 1 := by
    have hq2_odd : (q - 2) % 2 = 1 := by obtain ⟨k, rfl⟩ := hq; omega
    have hmul : ((q - 2) * x') % 2 = 1 := by rw [Nat.mul_mod, hq2_odd, hx']
    exact ⟨((q - 2) * x' + 1) / 2, by omega⟩
  have hge1 : 1 ≤ multiplicity 2 ((q - 2) * x' + 1) :=
    (multiplicity_dvd_iff_le hx'_pos.ne').mp h2_x'
  omega

/-- **Part 2, Theorem 2 (`theorem_mersenne_carry_barrier_exact_descent`):**
For ANY odd `x` with `v₂(x + 1) ≥ 2` under zero-exception `3x + 1`,
`v₂(3x + 1) = 1`, `syrExp x = 1`, `syrStep x = (3x + 1) / 2`, AND
`v₂((3x + 1) / 2 + 1) = v₂(x + 1) - 1` identically! -/
theorem theorem_mersenne_carry_barrier_exact_descent {x : ℕ} (hx_odd : x % 2 = 1)
    (hM : 2 ≤ multiplicity 2 (x + 1)) :
    multiplicity 2 (3 * x + 1) = 1 ∧
    Collatz.Theory.syrExp x = 1 ∧
    Collatz.Theory.syrStep x = (3 * x + 1) / 2 ∧
    multiplicity 2 ((3 * x + 1) / 2 + 1) = multiplicity 2 (x + 1) - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4dvd : 2 ^ 2 ∣ x + 1 := (multiplicity_dvd_iff_le (by omega)).mpr hM
  obtain ⟨k, hk⟩ := h4dvd
  have hx4 : x % 4 = 3 := by omega
  have h3x1_mod4 : (3 * x + 1) % 4 = 2 := by omega
  have hval_3x1 : multiplicity 2 (3 * x + 1) = 1 := by
    have h2 : 2 ^ 1 ∣ 3 * x + 1 := ⟨(3 * x + 1) / 2, by omega⟩
    have hn4 : ¬ 2 ^ 2 ∣ 3 * x + 1 := by intro ⟨t, ht⟩; omega
    have hge := (multiplicity_dvd_iff_le (by omega : 3 * x + 1 ≠ 0)).mp h2
    have hlt : ¬ 2 ≤ multiplicity 2 (3 * x + 1) := by
      intro h2le; exact hn4 ((multiplicity_dvd_iff_le (by omega)).mpr h2le)
    omega
  have hsyrExp : Collatz.Theory.syrExp x = 1 := by
    obtain ⟨hdvd, _⟩ := Collatz.Theory.syrExp_exact x
    have hle : Collatz.Theory.syrExp x ≤ 1 := by
      by_contra hgt
      have h2le : 2 ≤ Collatz.Theory.syrExp x := by omega
      have h4 : 4 ∣ 3 * x + 1 := (Nat.pow_dvd_pow 2 h2le).trans hdvd
      obtain ⟨t, ht⟩ := h4; omega
    have hpos := Collatz.Theory.syrExp_pos hx_odd
    omega
  have hsyrStep : Collatz.Theory.syrStep x = (3 * x + 1) / 2 := by
    rw [Collatz.Theory.syrStep_eq_div, hsyrExp, pow_one]
  have hid : 2 * ((3 * x + 1) / 2 + 1) = 3 * (x + 1) := by omega
  have hval_lhs : multiplicity 2 (2 * ((3 * x + 1) / 2 + 1)) =
      1 + multiplicity 2 ((3 * x + 1) / 2 + 1) := by
    rw [Nat.multiplicity_mul (by decide) (by omega), Nat.multiplicity_self (by decide)]
  have hval_rhs : multiplicity 2 (3 * (x + 1)) = multiplicity 2 (x + 1) := by
    rw [Nat.multiplicity_mul (by decide) (by omega),
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), zero_add]
  have hdesc : multiplicity 2 ((3 * x + 1) / 2 + 1) = multiplicity 2 (x + 1) - 1 := by
    have : 1 + multiplicity 2 ((3 * x + 1) / 2 + 1) = multiplicity 2 (x + 1) := by
      rw [← hval_lhs, hid, hval_rhs]
    omega
  exact ⟨hval_3x1, hsyrExp, hsyrStep, hdesc⟩

private lemma mersenne_syrIter_formula (L : ℕ) (m : ℕ) (hm : m % 2 = 1) :
    ∀ k ≤ L - 1,
      Collatz.Theory.syrIter k (2 ^ L * m - 1) = 2 ^ (L - k) * 3 ^ k * m - 1 ∧
      (k < L - 1 → Collatz.Theory.syrExp (Collatz.Theory.syrIter k (2 ^ L * m - 1)) = 1) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨by simp [Collatz.Theory.syrIter], fun h0 => ?_⟩
    simp only [Collatz.Theory.syrIter]
    have hL2 : 2 ≤ L := by omega
    have h4 : 4 ∣ 2 ^ L := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ∣ 2 ^ L := Nat.pow_dvd_pow 2 hL2
    have h2Lpos : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    have hm_pos : 1 ≤ m := by omega
    have hpos : 1 ≤ 2 ^ L * m := by nlinarith
    have hodd : (2 ^ L * m - 1) % 2 = 1 := by
      have h2dvd : 2 ∣ 2 ^ L * m := dvd_mul_of_dvd_left ((by decide : 2 ∣ 4).trans h4) m
      obtain ⟨t, ht⟩ := h2dvd
      rw [ht] at hpos ⊢; omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hM : 2 ≤ multiplicity 2 ((2 ^ L * m - 1) + 1) := by
      rw [Nat.sub_add_cancel hpos, ← multiplicity_dvd_iff_le (by omega)]
      exact dvd_mul_of_dvd_left h4 m
    exact (theorem_mersenne_carry_barrier_exact_descent hodd hM).2.1
  | succ k ih =>
    obtain ⟨hprev, hexp⟩ := ih (by omega)
    have hk_lt : k < L - 1 := by omega
    have hexp_k : Collatz.Theory.syrExp (Collatz.Theory.syrIter k (2 ^ L * m - 1)) = 1 := hexp hk_lt
    have h2Lk_pos : 1 ≤ 2 ^ (L - k) := Nat.one_le_pow (L - k) 2 (by decide)
    have h3k_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    have h2Lk1_pos : 1 ≤ 2 ^ (L - (k + 1)) := Nat.one_le_pow (L - (k + 1)) 2 (by decide)
    have h3k1_pos : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow (k + 1) 3 (by decide)
    have hm_pos : 1 ≤ m := by omega
    have hpos1 : 1 ≤ 2 ^ (L - k) * 3 ^ k * m := by
      have h12 : 1 ≤ 2 ^ (L - k) * 3 ^ k := by nlinarith
      nlinarith
    have hpos2 : 1 ≤ 2 ^ (L - (k + 1)) * 3 ^ (k + 1) * m := by
      have h12 : 1 ≤ 2 ^ (L - (k + 1)) * 3 ^ (k + 1) := by nlinarith
      nlinarith
    have hiter_succ : Collatz.Theory.syrIter (k + 1) (2 ^ L * m - 1) =
        2 ^ (L - (k + 1)) * 3 ^ (k + 1) * m - 1 := by
      rw [syrIter_succ_right, Collatz.Theory.syrStep_eq_div, hexp_k, pow_one, hprev]
      have hpow : 2 ^ (L - k) = 2 * 2 ^ (L - (k + 1)) := by
        have : L - k = (L - (k + 1)) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hnum : 3 * (2 ^ (L - k) * 3 ^ k * m - 1) + 1 =
          2 * (2 ^ (L - (k + 1)) * 3 ^ (k + 1) * m - 1) := by
        zify [hpos1, hpos2]
        have hpowz : (2 : ℤ) ^ (L - k) = 2 * (2 : ℤ) ^ (L - (k + 1)) := by exact_mod_cast hpow
        rw [hpowz, pow_succ]; ring
      rw [hnum, Nat.mul_div_cancel_left _ (by decide)]
    refine ⟨hiter_succ, fun hk1 => ?_⟩
    rw [hiter_succ]
    have hLk : 2 ≤ L - (k + 1) := by omega
    have h4 : 4 ∣ 2 ^ (L - (k + 1)) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ∣ 2 ^ (L - (k + 1)) := Nat.pow_dvd_pow 2 hLk
    have hodd : (2 ^ (L - (k + 1)) * 3 ^ (k + 1) * m - 1) % 2 = 1 := by
      have h2dvd : 2 ∣ 2 ^ (L - (k + 1)) * 3 ^ (k + 1) * m :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((by decide : 2 ∣ 4).trans h4) _) m
      obtain ⟨t, ht⟩ := h2dvd
      rw [ht] at hpos2 ⊢; omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hM : 2 ≤ multiplicity 2 ((2 ^ (L - (k + 1)) * 3 ^ (k + 1) * m - 1) + 1) := by
      rw [Nat.sub_add_cancel hpos2, ← multiplicity_dvd_iff_le (by omega)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h4 _) m
    exact (theorem_mersenne_carry_barrier_exact_descent hodd hM).2.1

/-- **Part 2, Theorem 3 (`theorem_mersenne_odd_L_exact_exit_one`):**
For EVERY odd `L ≥ 3`, starting from the pure Mersenne integer `x₀ = 2^L - 1`:
1. The first `L - 1` steps all have `syrExp = 1`, reaching `x_{L - 1} = 2 * 3^(L - 1) - 1`.
2. The shortcut step reaches the EVEN integer `(3 * x_{L - 1} + 1) / 2 = 3^L - 1`.
3. The exact Syracuse exit has `syrExp (x_{L - 1}) = 2`, odd Syracuse iterate
   `y_L = syrIter L (2^L - 1) = (3^L - 1) / 2`, satisfying `y_L ≡ 1 (mod 4)` AND
   `v₂(y_L + 1) = 1` identically (ZERO immediate Mersenne re-entry!). -/
theorem theorem_mersenne_odd_L_exact_exit_one {L : ℕ} (hL_odd : Odd L) (hL3 : 3 ≤ L) :
    (∀ k < L - 1, Collatz.Theory.syrExp (Collatz.Theory.syrIter k (2 ^ L - 1)) = 1) ∧
    Collatz.Theory.syrIter (L - 1) (2 ^ L - 1) = 2 * 3 ^ (L - 1) - 1 ∧
    (3 * (2 * 3 ^ (L - 1) - 1) + 1) / 2 = 3 ^ L - 1 ∧
    (3 ^ L - 1) % 2 = 0 ∧
    Collatz.Theory.syrExp (2 * 3 ^ (L - 1) - 1) = 2 ∧
    Collatz.Theory.syrIter L (2 ^ L - 1) = (3 ^ L - 1) / 2 ∧
    ((3 ^ L - 1) / 2) % 4 = 1 ∧
    multiplicity 2 ((3 ^ L - 1) / 2 + 1) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbase := mersenne_syrIter_formula L 1 (by decide)
  have h1 : ∀ k < L - 1, Collatz.Theory.syrExp (Collatz.Theory.syrIter k (2 ^ L - 1)) = 1 := by
    intro k hk
    simpa using (hbase k (by omega)).2 hk
  have h2 : Collatz.Theory.syrIter (L - 1) (2 ^ L - 1) = 2 * 3 ^ (L - 1) - 1 := by
    have h := (hbase (L - 1) le_rfl).1
    have hsub : L - (L - 1) = 1 := by omega
    simpa [hsub, pow_one] using h
  have h3L_pos : 3 ≤ 3 ^ L := by
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
  have h3L_eq : 3 * 3 ^ (L - 1) = 3 ^ L := by
    have : L = (L - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  have h3x1 : 3 * (2 * 3 ^ (L - 1) - 1) + 1 = 2 * (3 ^ L - 1) := by
    have hpos : 1 ≤ 2 * 3 ^ (L - 1) := by
      have := Nat.one_le_pow (L - 1) 3 (by decide); omega
    zify [hpos, show 1 ≤ 3 ^ L by omega]
    have h3Lz : (3 : ℤ) * (3 : ℤ) ^ (L - 1) = (3 : ℤ) ^ L := by exact_mod_cast h3L_eq
    linarith
  have h3 : (3 * (2 * 3 ^ (L - 1) - 1) + 1) / 2 = 3 ^ L - 1 := by
    rw [h3x1, Nat.mul_div_cancel_left _ (by decide)]
  have h3L_mod8 : 3 ^ L % 8 = 3 := by
    obtain ⟨t, rfl⟩ := hL_odd
    rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h4 : (3 ^ L - 1) % 2 = 0 := by omega
  have h3x1_mod8 : (3 * (2 * 3 ^ (L - 1) - 1) + 1) % 8 = 4 := by rw [h3x1]; omega
  have h5 : Collatz.Theory.syrExp (2 * 3 ^ (L - 1) - 1) = 2 := by
    obtain ⟨hdvd, hndvd⟩ := Collatz.Theory.syrExp_exact (2 * 3 ^ (L - 1) - 1)
    have hge2 : 2 ≤ Collatz.Theory.syrExp (2 * 3 ^ (L - 1) - 1) := by
      by_contra hlt
      have hle1 : Collatz.Theory.syrExp (2 * 3 ^ (L - 1) - 1) + 1 ≤ 2 := by omega
      apply hndvd
      exact (Nat.pow_dvd_pow 2 hle1).trans ⟨(3 * (2 * 3 ^ (L - 1) - 1) + 1) / 4, by omega⟩
    have hle2 : Collatz.Theory.syrExp (2 * 3 ^ (L - 1) - 1) ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ Collatz.Theory.syrExp (2 * 3 ^ (L - 1) - 1) := by omega
      have h8 : 8 ∣ 3 * (2 * 3 ^ (L - 1) - 1) + 1 := (Nat.pow_dvd_pow 2 hge3).trans hdvd
      obtain ⟨t, ht⟩ := h8; omega
    omega
  have h6 : Collatz.Theory.syrIter L (2 ^ L - 1) = (3 ^ L - 1) / 2 := by
    have hL : L = (L - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hL]
    rw [syrIter_succ_right, h2, Collatz.Theory.syrStep_eq_div, h5, h3x1]
    omega
  have h7 : ((3 ^ L - 1) / 2) % 4 = 1 := by omega
  have h8 : multiplicity 2 ((3 ^ L - 1) / 2 + 1) = 1 := by
    have hne : (3 ^ L - 1) / 2 + 1 ≠ 0 := by omega
    have h2 : 2 ^ 1 ∣ (3 ^ L - 1) / 2 + 1 := ⟨((3 ^ L - 1) / 2 + 1) / 2, by omega⟩
    have hn4 : ¬ 2 ^ 2 ∣ (3 ^ L - 1) / 2 + 1 := by intro ⟨t, ht⟩; omega
    have hge := (multiplicity_dvd_iff_le hne).mp h2
    have hlt : ¬ 2 ≤ multiplicity 2 ((3 ^ L - 1) / 2 + 1) := by
      intro h2le; exact hn4 ((multiplicity_dvd_iff_le hne).mpr h2le)
    omega
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Part 2, Theorem 4 (`theorem_universal_reload_bit_injection_lower_bound`):**
1. *(Single-block reload congruence & `v₂(d - 1) = 1` forcing):* Starting from `x₀ = 2^L * m - 1`
   (`m` odd, `L ≥ 1`), after `L - 1` unperturbed `a = 1` steps reaching `x_{L-1} = 2 * 3^(L-1) * m - 1`,
   any single reload step `2 * x' = 3 * x_{L-1} + d` (`d ≥ 1`) restoring `L' + 1 ≤ v₂(x' + 1)`
   forces `2^(L' + 2) ∣ (d - 1 + 2 * 3^L * m)` (hence `2^(L' + 1) ∣ (d - 1 + 2 * 3^L * m)`) and
   (for `1 ≤ L'`) `v₂(d - 1) = 1` (so `d ≥ 3`).
2. *(Unconditional finite-window Mersenne depth-bit conservation):* For ANY `a ≡ 1` reload orbit
   (`∀ j < N, 2 * x (j + 1) = 3 * x j + d j` with `x j` odd),
   `N + v₂(x N + 1) ≤ v₂(x 0 + 1) + ∑_{j < N, d j ≠ 1} v₂(x (j + 1) + 1)`,
   so whenever reload steps inject `b_inj j ≥ v₂(x (j + 1) + 1)` bits (and `0` when `d j = 1`),
   `N ≤ v₂(x 0 + 1) + ∑_{j < N} b_inj j` (asymptotically `B_inj / N ≥ 1`). -/
theorem theorem_universal_reload_bit_injection_lower_bound :
    (∀ (L L' m d x' : ℕ), 1 ≤ L → 1 ≤ L' → m % 2 = 1 → 1 ≤ d →
      2 * x' = 3 * (2 * 3 ^ (L - 1) * m - 1) + d →
      L' + 1 ≤ multiplicity 2 (x' + 1) →
      2 ^ (L' + 2) ∣ (d - 1 + 2 * 3 ^ L * m) ∧
      2 ^ (L' + 1) ∣ (d - 1 + 2 * 3 ^ L * m) ∧
      multiplicity 2 (d - 1) = 1 ∧ 3 ≤ d) ∧
    (∀ (N : ℕ) (x d : ℕ → ℕ),
      (∀ j ≤ N, x j % 2 = 1) →
      (∀ j < N, 2 * x (j + 1) = 3 * x j + d j) →
      N + multiplicity 2 (x N + 1) ≤
        multiplicity 2 (x 0 + 1) +
        ∑ j ∈ Finset.range N, (if d j = 1 then 0 else multiplicity 2 (x (j + 1) + 1))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro L L' m d x' hL hL' hm hd hstep hM'
    have h3L_eq : 3 * 3 ^ (L - 1) = 3 ^ L := by
      have : L = (L - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    have h3pos : 1 ≤ 3 ^ (L - 1) := Nat.one_le_pow (L - 1) 3 (by decide)
    have hm_pos : 1 ≤ m := by omega
    have hpos : 1 ≤ 2 * 3 ^ (L - 1) * m := by
      have h1 : 1 ≤ 2 * 3 ^ (L - 1) := by omega
      nlinarith
    have hid : 2 * (x' + 1) = d - 1 + 2 * 3 ^ L * m := by
      zify [hpos, hd] at hstep ⊢
      have h3Lz : (3 : ℤ) * (3 : ℤ) ^ (L - 1) = (3 : ℤ) ^ L := by exact_mod_cast h3L_eq
      nlinarith
    have hdvd1 : 2 ^ (L' + 1) ∣ x' + 1 := (multiplicity_dvd_iff_le (by omega)).mpr hM'
    have hdvd2 : 2 ^ (L' + 2) ∣ d - 1 + 2 * 3 ^ L * m := by
      rw [← hid, show L' + 2 = (L' + 1) + 1 by omega, pow_succ']
      exact mul_dvd_mul_left 2 hdvd1
    have hdvd_half : 2 ^ (L' + 1) ∣ d - 1 + 2 * 3 ^ L * m :=
      (Nat.pow_dvd_pow 2 (by omega : L' + 1 ≤ L' + 2)).trans hdvd2
    have h4dvd : 4 ∣ d - 1 + 2 * 3 ^ L * m :=
      (Nat.pow_dvd_pow 2 (by omega : 2 ≤ L' + 2)).trans hdvd2
    have h3m_odd : (3 ^ L * m) % 2 = 1 := by
      have h3odd : 3 ^ L % 2 = 1 := by rw [Nat.pow_mod]; simp
      rw [Nat.mul_mod, h3odd, hm]
    have hd1_mod4 : (d - 1) % 4 = 2 := by
      obtain ⟨t, ht⟩ := h4dvd
      rw [mul_assoc] at ht; omega
    have hd3 : 3 ≤ d := by omega
    have hval_d1 : multiplicity 2 (d - 1) = 1 := by
      have hne : d - 1 ≠ 0 := by omega
      have h2 : 2 ^ 1 ∣ d - 1 := ⟨(d - 1) / 2, by omega⟩
      have hn4 : ¬ 2 ^ 2 ∣ d - 1 := by intro ⟨t, ht⟩; omega
      have hge := (multiplicity_dvd_iff_le hne).mp h2
      have hlt : ¬ 2 ≤ multiplicity 2 (d - 1) := by
        intro h2le; exact hn4 ((multiplicity_dvd_iff_le hne).mpr h2le)
      omega
    exact ⟨hdvd2, hdvd_half, hval_d1, hd3⟩
  · intro N x d hodd hstep
    induction N with
    | zero => simp
    | succ N ih =>
      have hprev := ih (fun j hj => hodd j (by omega)) (fun j hj => hstep j (by omega))
      rw [Finset.sum_range_succ]
      have hNstep := hstep N (Nat.lt_succ_self N)
      by_cases hdN : d N = 1
      · rw [ite_eq_left hdN, add_zero]
        have hM_eq : 1 + multiplicity 2 (x (N + 1) + 1) = multiplicity 2 (x N + 1) := by
          have hid : 2 * (x (N + 1) + 1) = 3 * (x N + 1) := by omega
          have h1 : multiplicity 2 (2 * (x (N + 1) + 1)) = 1 + multiplicity 2 (x (N + 1) + 1) := by
            rw [Nat.multiplicity_mul (by decide) (by omega), Nat.multiplicity_self (by decide)]
          have h2 : multiplicity 2 (3 * (x N + 1)) = multiplicity 2 (x N + 1) := by
            rw [Nat.multiplicity_mul (by decide) (by omega),
              multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), zero_add]
          rw [← h1, hid, h2]
        omega
      · rw [ite_eq_right hdN]
        have hMN_ge1 : 1 ≤ multiplicity 2 (x N + 1) := by
          have h2 : 2 ^ 1 ∣ x N + 1 := ⟨(x N + 1) / 2, by have := hodd N (by omega); omega⟩
          exact (multiplicity_dvd_iff_le (by omega)).mp h2
        omega

end Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier

-- Axiom audit for every headline theorem (must be strictly a subset of `[propext, Classical.choice, Quot.sound]`)
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.syrDistBiased_half_eq_syrDist
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.syrHatBiased_half_eq_syrHat
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.syrHatBiased_three_half_eq_syrHat3
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.lemma_biased_feynman_kac_two_step
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.lemma_biased_coin_flip_crossing_binomial
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.lemma_biased_subcase1
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.lemma_universal_odd_q_order_two_pow
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.lemma_universal_odd_q_fresh_bits
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.lemma_biased_binomial_mod_M_fourier_tv
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.theorem_universal_biased_quasipoly_fourier_decay
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.theorem_universal_biased_superpoly_fourier_decay
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.theorem_global_reload_defect_identity
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.corollary_zero_exception_reload_defect_zero
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.corollary_collatz_iter_reload_defect_zero
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.corollary_positive_reload_exponential_defect
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.theorem_general_q_mersenne_carry_barrier
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.theorem_mersenne_carry_barrier_exact_descent
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.theorem_mersenne_odd_L_exact_exit_one
#print axioms Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier.theorem_universal_reload_bit_injection_lower_bound
