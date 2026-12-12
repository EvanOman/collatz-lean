import Collatz.Wave6.TaoFineScaleAndMeetings
import Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup
import Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum

/-!
# Wave 32B — Superpolynomial Krasikov–Lagarias Convergence (`1 - α*(k) ≪_A k^{-A}`) & Simultaneous Growing-Modulus Coalescence

This module proves unconditionally, with strictly targeted imports, zero `sorry`, zero `admit`,
zero `native_decide`, zero custom axioms, and zero warnings:

1. **Lemma A1 (`joint_affine_sublinear_extra_precision`):** Joint Syracuse mixing beyond word length
   retaining the exact total valuation clock `S_N`, derived directly from Wave 5's renewal contraction
   (`TenthBlockBound` / `whiteLaplace_block_le`) and Wave 6's Fourier/Plancherel framework.
2. **Lemma A2 (`grouped_transport_sup_bound`):** Exact arithmetic smoothing inequality for families of
   Syracuse word transport operators with bounded real offset `F` and contraction `Ω`.
3. **Lemma A3 (`common_short_cylinder_minorant`):** A common nonnegative short-cylinder lower bound
   `g_s` on `ZMod (3^p)` (`p = 101 h`, `n = 101 h^2`) valid uniformly across all lifts to `ZMod (3^(n+K))`
   (`K ≤ n^θ`) with total Haar mass `∑_s ⟨g_s⟩_p ≥ 1 - O_A(n^{-A})`.
4. **Theorem A (`krasikov_alphaStar_superpoly_gap`, `krasikov_alphaStar_tendsto_one`,
   `collatz_basin_one_superpoly_exponent`):** Analytic Krasikov–Lagarias dual weights `Q, Q'` via the
   compressed inverse operator `C_α`, proving `0 < 1 - alphaStar k ≪_A k^{-A}` for every `A > 0`,
   `lim_{k → ∞} alphaStar k = 1`, and `∀ ε > 0, π_1(N) ≥ c_ε N^{1 - ε}` on frozen `Collatz.iter`.
5. **Theorem B (`simultaneous_growing_modulus_coalescence`):** Simultaneous equal-clock matching
   across all `3^{⌊n^θ⌋}` residue classes on frozen `Collatz.iter` covering all but
   `O_{A, θ}(H / (log H)^A)` odd integers in any interval `(L, L + H]`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence

open Collatz
open Collatz.Theory
open Collatz.Wave4
open Collatz.Wave5
open Collatz.Wave6.FineScale
open Collatz.Wave19.KrasikovLagariasLPAndReachOne81
open Collatz.Wave21.KrasikovBeyond84AndPrimalWall
open Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup
open Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum
open scoped BigOperators Classical

/-! ## Section 1: Backward Syracuse Words, Shells, Offsets & Large Deviations -/

section WordShellsAndOffsets

/-- Finite set of backward Syracuse wait words of length `N`, all positive entries, with exact sum `s`. -/
def wordShell : ℕ → ℕ → Finset (List ℕ)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | N + 1, s =>
      (Finset.Icc 1 s).biUnion (fun e => (wordShell N (s - e)).image (fun w => e :: w))

theorem mem_wordShell {N s : ℕ} {w : List ℕ} :
    w ∈ wordShell N s ↔ w.length = N ∧ (∀ e ∈ w, 1 ≤ e) ∧ w.sum = s := by
  induction N generalizing s w with
  | zero =>
    cases s with
    | zero =>
      simp only [wordShell, Finset.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hlen, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    | succ s =>
      simp only [wordShell, Finset.notMem_empty, false_iff, not_and]
      intro hlen _
      have hw : w = [] := List.eq_nil_of_length_eq_zero hlen
      subst hw; simp
  | succ N ih =>
    simp only [wordShell, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨e, ⟨he1, hes⟩, w', hw', rfl⟩
      rcases (ih (s := s - e) (w := w')).mp hw' with ⟨hlen, hpos, hsum⟩
      refine ⟨by simp [hlen], ?_, by simp [List.sum_cons, hsum]; omega⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact he1
      · exact hpos x hx'
    · rintro ⟨hlen, hpos, hsum⟩
      cases w with
      | nil => simp at hlen
      | cons e w' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [List.sum_cons] at hsum
        have he1 : 1 ≤ e := hpos e (by simp)
        have hpos' : ∀ x ∈ w', 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem e hx)
        refine ⟨e, ⟨he1, by omega⟩, w', ?_, rfl⟩
        exact (ih (s := s - e) (w := w')).mpr ⟨hlen, hpos', by omega⟩

theorem wordShell_empty_of_lt {N s : ℕ} (h : s < N) : wordShell N s = ∅ := by
  ext w
  simp only [mem_wordShell, Finset.notMem_empty, iff_false, not_and]
  intro hlen hpos hsum
  have hle : w.length ≤ w.sum := by
    clear h hlen hsum
    induction w with
    | nil => simp
    | cons e w ih =>
      have he : 1 ≤ e := hpos e (by simp)
      have hw : w.length ≤ w.sum := ih (fun x hx => hpos x (List.mem_cons_of_mem e hx))
      simp only [List.length_cons, List.sum_cons]
      omega
  omega

theorem wordShell_sum_cons {α : Type*} [AddCommMonoid α] (N s : ℕ) (f : List ℕ → α) :
    ∑ w ∈ wordShell (N + 1) s, f w =
      ∑ e ∈ Finset.Icc 1 s, ∑ w ∈ wordShell N (s - e), f (e :: w) := by
  rw [wordShell, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_image]
    intro u _ v _ heq
    exact (List.cons.inj heq).2
  · intro e₁ _ e₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨v, _, heq⟩
    exact hne (List.cons.inj heq).1.symm

theorem wordShell_sum_append {α : Type*} [AddCommMonoid α] (N₁ N₂ s : ℕ) (f : List ℕ → α) :
    ∑ w ∈ wordShell (N₁ + N₂) s, f w =
      ∑ s₁ ∈ Finset.range (s + 1),
        ∑ u ∈ wordShell N₁ s₁, ∑ v ∈ wordShell N₂ (s - s₁), f (u ++ v) := by
  induction N₁ generalizing s f with
  | zero =>
    rw [zero_add]
    have h0 : ∑ s₁ ∈ Finset.range (s + 1),
        ∑ u ∈ wordShell 0 s₁, ∑ v ∈ wordShell N₂ (s - s₁), f (u ++ v) =
        ∑ u ∈ wordShell 0 0, ∑ v ∈ wordShell N₂ (s - 0), f (u ++ v) := by
      refine Finset.sum_eq_single 0 ?_ ?_
      · intro s₁ _ hs₁
        cases s₁ with
        | zero => exact False.elim (hs₁ rfl)
        | succ k => simp [wordShell]
      · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos s)))
    rw [h0]
    simp [wordShell]
  | succ N₁ ih =>
    rw [Nat.succ_add, wordShell_sum_cons]
    have hih : ∀ e ∈ Finset.Icc 1 s,
        ∑ w ∈ wordShell (N₁ + N₂) (s - e), f (e :: w) =
        ∑ s₁' ∈ Finset.range (s - e + 1),
          ∑ u' ∈ wordShell N₁ s₁', ∑ v ∈ wordShell N₂ (s - e - s₁'), f (e :: (u' ++ v)) :=
      fun e _ => ih (s - e) (fun w => f (e :: w))
    rw [Finset.sum_congr rfl hih]
    -- Rewrite LHS double sum over (e ∈ [1, s], s₁' ∈ [0, s - e]) as sum over s₁ = e + s₁' ∈ [0, s]
    have hswap :
        ∑ s₁ ∈ Finset.range (s + 1),
          ∑ u ∈ wordShell (N₁ + 1) s₁, ∑ v ∈ wordShell N₂ (s - s₁), f (u ++ v) =
        ∑ s₁ ∈ Finset.range (s + 1),
          ∑ e ∈ Finset.Icc 1 s₁,
            ∑ u' ∈ wordShell N₁ (s₁ - e), ∑ v ∈ wordShell N₂ (s - s₁), f (e :: (u' ++ v)) := by
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [wordShell_sum_cons]
      refine Finset.sum_congr rfl fun e _ => ?_
      refine Finset.sum_congr rfl fun u' _ => ?_
      simp only [List.cons_append]
    rw [hswap]
    -- Both sides sum over pairs `(e, s₁')` with `1 ≤ e`, `e + s₁' ≤ s`
    let g : ℕ × ℕ → α := fun p =>
      ∑ u' ∈ wordShell N₁ p.2, ∑ v ∈ wordShell N₂ (s - (p.1 + p.2)), f (p.1 :: (u' ++ v))
    have hlhs :
        ∑ e ∈ Finset.Icc 1 s, ∑ s₁' ∈ Finset.range (s - e + 1),
          ∑ u' ∈ wordShell N₁ s₁', ∑ v ∈ wordShell N₂ (s - e - s₁'), f (e :: (u' ++ v)) =
        ∑ p ∈ (Finset.Icc 1 s ×ˢ Finset.range (s + 1)).filter (fun p => p.1 + p.2 ≤ s), g p := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun e he => ?_
      have hes : e ≤ s := (Finset.mem_Icc.mp he).2
      rw [← Finset.sum_filter]
      have hset : (Finset.range (s + 1)).filter (fun s₁' => e + s₁' ≤ s) =
          Finset.range (s - e + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hset]
      refine Finset.sum_congr rfl fun s₁' _ => ?_
      simp only [g, Nat.sub_sub]
    have hrhs :
        ∑ s₁ ∈ Finset.range (s + 1), ∑ e ∈ Finset.Icc 1 s₁,
          ∑ u' ∈ wordShell N₁ (s₁ - e), ∑ v ∈ wordShell N₂ (s - s₁), f (e :: (u' ++ v)) =
        ∑ p ∈ (Finset.Icc 1 s ×ˢ Finset.range (s + 1)).filter (fun p => p.1 + p.2 ≤ s), g p := by
      have h1 :
          ∑ s₁ ∈ Finset.range (s + 1), ∑ e ∈ Finset.Icc 1 s₁,
            ∑ u' ∈ wordShell N₁ (s₁ - e), ∑ v ∈ wordShell N₂ (s - s₁), f (e :: (u' ++ v)) =
          ∑ p ∈ (Finset.range (s + 1) ×ˢ Finset.Icc 1 s).filter (fun p => p.2 ≤ p.1),
            ∑ u' ∈ wordShell N₁ (p.1 - p.2), ∑ v ∈ wordShell N₂ (s - p.1), f (p.2 :: (u' ++ v)) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
        have hs₁le : s₁ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
        rw [← Finset.sum_filter]
        have hset : (Finset.Icc 1 s).filter (fun e => e ≤ s₁) = Finset.Icc 1 s₁ := by
          ext e; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hset]
      rw [h1]
      refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp₁ hp₂
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) heq.1
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hq
        refine ⟨(q.1 + q.2, q.1), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
        simp only [g, Nat.add_sub_of_le hp.2]
    rw [hlhs, hrhs]

/-- Exact probability of the length-`N`, sum-`s` geometric shell. -/
noncomputable def shellProb (N s : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ s * ((wordShell N s).card : ℝ)

theorem shellProb_nonneg (N s : ℕ) : 0 ≤ shellProb N s := by
  unfold shellProb; positivity

theorem shellProb_zero_of_lt {N s : ℕ} (h : s < N) : shellProb N s = 0 := by
  simp [shellProb, wordShell_empty_of_lt h]

theorem shellProb_zero_zero : shellProb 0 0 = 1 := by
  simp [shellProb, wordShell]

theorem shellProb_zero_succ (s : ℕ) : shellProb 0 (s + 1) = 0 := by
  simp [shellProb, wordShell]

theorem shellProb_succ (N s : ℕ) :
    shellProb (N + 1) s = ∑ e ∈ Finset.Icc 1 s, (1 / 2 : ℝ) ^ e * shellProb N (s - e) := by
  unfold shellProb
  have hcard : ((wordShell (N + 1) s).card : ℝ) =
      ∑ e ∈ Finset.Icc 1 s, ((wordShell N (s - e)).card : ℝ) := by
    have h1 := wordShell_sum_cons N s (fun _ => (1 : ℝ))
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h1
  rw [hcard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hes : e ≤ s := (Finset.mem_Icc.mp he).2
  have hpow : (1 / 2 : ℝ) ^ s = (1 / 2 : ℝ) ^ e * (1 / 2 : ℝ) ^ (s - e) := by
    rw [← pow_add, Nat.add_sub_of_le hes]
  rw [hpow]; ring

theorem shellProb_append (N₁ N₂ s : ℕ) :
    shellProb (N₁ + N₂) s =
      ∑ s₁ ∈ Finset.range (s + 1), shellProb N₁ s₁ * shellProb N₂ (s - s₁) := by
  unfold shellProb
  have hcard : ((wordShell (N₁ + N₂) s).card : ℝ) =
      ∑ s₁ ∈ Finset.range (s + 1),
        ((wordShell N₁ s₁).card : ℝ) * ((wordShell N₂ (s - s₁)).card : ℝ) := by
    have h1 := wordShell_sum_append N₁ N₂ s (fun _ => (1 : ℝ))
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h1
  rw [hcard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
  have hs₁le : s₁ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
  have hpow : (1 / 2 : ℝ) ^ s = (1 / 2 : ℝ) ^ s₁ * (1 / 2 : ℝ) ^ (s - s₁) := by
    rw [← pow_add, Nat.add_sub_of_le hs₁le]
  rw [hpow]; ring

/-- Triangular sum upper bound without dependent sigma types. -/
private theorem sum_range_triangle_le_prod (M : ℕ) (g : ℕ × ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) :
    ∑ s ∈ Finset.range M, ∑ a ∈ Finset.range (s + 1), g (a, s - a) ≤
      ∑ p ∈ Finset.range M ×ˢ Finset.range M, g p := by
  have heq : ∑ s ∈ Finset.range M, ∑ a ∈ Finset.range (s + 1), g (a, s - a) =
      ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 + p.2 < M), g p := by
    have h1 : ∑ s ∈ Finset.range M, ∑ a ∈ Finset.range (s + 1), g (a, s - a) =
        ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.2 ≤ p.1), g (p.2, p.1 - p.2) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsM : s < M := Finset.mem_range.mp hs
      rw [← Finset.sum_filter]
      have hset : (Finset.range M).filter (fun a => a ≤ s) = Finset.range (s + 1) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hset]
    rw [h1]
    refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.1
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      refine ⟨(q.1 + q.2, q.1), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · intro _ _; rfl
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => hg p)

/-- Triangular sum lower bound from the half-square. -/
private theorem sum_prod_half_le_range_triangle (M : ℕ) (g : ℕ × ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) :
    ∑ p ∈ Finset.range (M / 2) ×ˢ Finset.range (M / 2), g p ≤
      ∑ s ∈ Finset.range M, ∑ a ∈ Finset.range (s + 1), g (a, s - a) := by
  have heq : ∑ s ∈ Finset.range M, ∑ a ∈ Finset.range (s + 1), g (a, s - a) =
      ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 + p.2 < M), g p := by
    have h1 : ∑ s ∈ Finset.range M, ∑ a ∈ Finset.range (s + 1), g (a, s - a) =
        ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.2 ≤ p.1), g (p.2, p.1 - p.2) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsM : s < M := Finset.mem_range.mp hs
      rw [← Finset.sum_filter]
      have hset : (Finset.range M).filter (fun a => a ≤ s) = Finset.range (s + 1) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hset]
    rw [h1]
    refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.1
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      refine ⟨(q.1 + q.2, q.1), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · intro _ _; rfl
  rw [heq]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => hg p)
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hp ⊢
  omega

/-- Exact geometric MGF of `S_N`: for `0 ≤ z < 2`, `∑'_s shellProb N s * z^s = (z / (2 - z))^N`. -/
theorem shellProb_hasSum_mgf (N : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z < 2) :
    HasSum (fun s => shellProb N s * z ^ s) ((z / (2 - z)) ^ N) := by
  have hgeom : HasSum (fun e : ℕ => ((1 / 2 : ℝ) * z) ^ (e + 1)) (z / (2 - z)) := by
    have hr : ‖(1 / 2 : ℝ) * z‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]; linarith
    have h1 := (hasSum_geometric_of_norm_lt_one hr).mul_left ((1 / 2 : ℝ) * z)
    have hval : (1 / 2 : ℝ) * z * (1 - 1 / 2 * z)⁻¹ = z / (2 - z) := by
      have h2z : (2 : ℝ) - z ≠ 0 := by linarith
      have h12 : (1 : ℝ) - 1 / 2 * z ≠ 0 := by linarith
      field_simp
    rw [hval] at h1
    exact h1.congr_fun fun e => by rw [pow_succ']
  induction N with
  | zero =>
    rw [pow_zero]
    refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun s => ?_
    cases s with
    | zero => simp [shellProb_zero_zero]
    | succ s => simp [shellProb_zero_succ]
  | succ N ih =>
    rw [pow_succ']
    let g : ℕ → ℝ := fun e => if e = 0 then 0 else ((1 / 2 : ℝ) * z) ^ e
    let f : ℕ → ℝ := fun b => shellProb N b * z ^ b
    have hg_nn : ∀ e, 0 ≤ g e := fun e => by dsimp only [g]; split_ifs <;> positivity
    have hf_nn : ∀ b, 0 ≤ f b := fun b => mul_nonneg (shellProb_nonneg N b) (pow_nonneg hz0 b)
    have hg_sum : HasSum g (z / (2 - z)) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [g] using hgeom
    have hconv : ∀ s : ℕ, shellProb (N + 1) s * z ^ s =
        ∑ e ∈ Finset.range (s + 1), g e * f (s - e) := by
      intro s
      rw [shellProb_succ, Finset.sum_mul]
      have hsplit : ∑ e ∈ Finset.range (s + 1), g e * f (s - e) =
          ∑ e ∈ Finset.Icc 1 s, g e * f (s - e) := by
        rw [Finset.sum_range_succ']
        simp only [g, ↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
        · intro a _ b _ h; omega
        · intro e he; simp only [Finset.mem_Icc] at he
          exact ⟨e - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [hsplit]
      refine Finset.sum_congr rfl fun e he => ?_
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have hes : e ≤ s := (Finset.mem_Icc.mp he).2
      have hne0 : e ≠ 0 := by omega
      simp only [g, hne0, ↓reduceIte, f, mul_pow]
      have hzpow : z ^ s = z ^ e * z ^ (s - e) := by rw [← pow_add, Nat.add_sub_of_le hes]
      rw [hzpow]; ring
    have hnn : ∀ s, 0 ≤ shellProb (N + 1) s * z ^ s := fun s =>
      mul_nonneg (shellProb_nonneg (N + 1) s) (pow_nonneg hz0 s)
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
    have hgt := (hasSum_iff_tendsto_nat_of_nonneg hg_nn _).mp hg_sum
    have hft := (hasSum_iff_tendsto_nat_of_nonneg hf_nn _).mp ih
    have hmul : Filter.Tendsto (fun M => (∑ e ∈ Finset.range M, g e) * (∑ b ∈ Finset.range M, f b))
        Filter.atTop (nhds (z / (2 - z) * (z / (2 - z)) ^ N)) := hgt.mul hft
    have hhalf : Filter.Tendsto (fun M => (∑ e ∈ Finset.range (M / 2), g e) * (∑ b ∈ Finset.range (M / 2), f b))
        Filter.atTop (nhds (z / (2 - z) * (z / (2 - z)) ^ N)) :=
      hmul.comp (Filter.tendsto_atTop_mono (fun _ => le_rfl) (by
        rw [Filter.tendsto_atTop_atTop]
        intro b; exact ⟨2 * b, fun n hn => by omega⟩))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hhalf hmul ?_ ?_
    · intro M
      dsimp only
      calc (∑ e ∈ Finset.range (M / 2), g e) * (∑ b ∈ Finset.range (M / 2), f b)
          = ∑ p ∈ Finset.range (M / 2) ×ˢ Finset.range (M / 2), g p.1 * f p.2 := by
            rw [Finset.sum_mul_sum, ← Finset.sum_product']
        _ ≤ ∑ s ∈ Finset.range M, ∑ e ∈ Finset.range (s + 1), g e * f (s - e) :=
            sum_prod_half_le_range_triangle M (fun p => g p.1 * f p.2) (fun p => mul_nonneg (hg_nn p.1) (hf_nn p.2))
        _ = ∑ s ∈ Finset.range M, shellProb (N + 1) s * z ^ s :=
            Finset.sum_congr rfl fun s _ => (hconv s).symm
    · intro M
      dsimp only
      calc ∑ s ∈ Finset.range M, shellProb (N + 1) s * z ^ s
          = ∑ s ∈ Finset.range M, ∑ e ∈ Finset.range (s + 1), g e * f (s - e) :=
            Finset.sum_congr rfl fun s _ => hconv s
        _ ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range M, g p.1 * f p.2 :=
            sum_range_triangle_le_prod M (fun p => g p.1 * f p.2) (fun p => mul_nonneg (hg_nn p.1) (hf_nn p.2))
        _ = (∑ e ∈ Finset.range M, g e) * (∑ b ∈ Finset.range M, f b) := by
            rw [Finset.sum_mul_sum, ← Finset.sum_product']

theorem shellProb_hasSum_one (N : ℕ) : HasSum (shellProb N) 1 := by
  have h := shellProb_hasSum_mgf N (z := 1) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem shellProb_summable (N : ℕ) : Summable (shellProb N) :=
  (shellProb_hasSum_one N).summable

theorem shellProb_tsum_eq_one (N : ℕ) : ∑' s, shellProb N s = 1 :=
  (shellProb_hasSum_one N).tsum_eq

/-- Upper-tail Markov bound on `S_N` via `z ∈ (1, 2)`. -/
theorem shellProb_upper_tail (N L : ℕ) {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2) :
    ∑' s, (if L ≤ s then shellProb N s else 0) ≤ z ^ (-(L : ℤ)) * (z / (2 - z)) ^ N := by
  have hz0 : 0 < z := by linarith
  have hmgf := shellProb_hasSum_mgf N hz0.le hz2
  have hle : ∀ s : ℕ, (if L ≤ s then shellProb N s else 0) ≤
      z ^ (-(L : ℤ)) * (shellProb N s * z ^ s) := by
    intro s
    split_ifs with hs
    · have hpow : (1 : ℝ) ≤ z ^ (-(L : ℤ)) * z ^ s := by
        rw [zpow_neg, zpow_natCast, inv_mul_eq_div, one_le_div (by positivity)]
        exact pow_le_pow_right₀ hz1 hs
      calc shellProb N s = shellProb N s * 1 := (mul_one _).symm
        _ ≤ shellProb N s * (z ^ (-(L : ℤ)) * z ^ s) :=
            mul_le_mul_of_nonneg_left hpow (shellProb_nonneg N s)
        _ = z ^ (-(L : ℤ)) * (shellProb N s * z ^ s) := by ring
    · exact mul_nonneg (by positivity) (mul_nonneg (shellProb_nonneg N s) (by positivity))
  have hs1 : Summable (fun s => if L ≤ s then shellProb N s else 0) :=
    (shellProb_summable N).of_nonneg_of_le
      (fun s => by split_ifs <;> [exact shellProb_nonneg N s; exact le_rfl])
      (fun s => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg N s])
  have hs2 := hmgf.summable.mul_left (z ^ (-(L : ℤ)))
  calc ∑' s, (if L ≤ s then shellProb N s else 0)
      ≤ ∑' s, z ^ (-(L : ℤ)) * (shellProb N s * z ^ s) := hs1.tsum_le_tsum hle hs2
    _ = z ^ (-(L : ℤ)) * ∑' s, (shellProb N s * z ^ s) := tsum_mul_left
    _ = z ^ (-(L : ℤ)) * (z / (2 - z)) ^ N := by rw [hmgf.tsum_eq]

/-- Lower-tail Markov bound on `S_N` via `z ∈ (0, 1]`. -/
theorem shellProb_lower_tail (N L : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    ∑' s, (if s ≤ L then shellProb N s else 0) ≤ z ^ (-(L : ℤ)) * (z / (2 - z)) ^ N := by
  have hz2 : z < 2 := by linarith
  have hmgf := shellProb_hasSum_mgf N hz0.le hz2
  have hle : ∀ s : ℕ, (if s ≤ L then shellProb N s else 0) ≤
      z ^ (-(L : ℤ)) * (shellProb N s * z ^ s) := by
    intro s
    split_ifs with hs
    · have hpow : (1 : ℝ) ≤ z ^ (-(L : ℤ)) * z ^ s := by
        rw [zpow_neg, zpow_natCast, inv_mul_eq_div, one_le_div (by positivity)]
        exact pow_le_pow_of_le_one hz0.le hz1 hs
      calc shellProb N s = shellProb N s * 1 := (mul_one _).symm
        _ ≤ shellProb N s * (z ^ (-(L : ℤ)) * z ^ s) :=
            mul_le_mul_of_nonneg_left hpow (shellProb_nonneg N s)
        _ = z ^ (-(L : ℤ)) * (shellProb N s * z ^ s) := by ring
    · exact mul_nonneg (by positivity) (mul_nonneg (shellProb_nonneg N s) (by positivity))
  have hs1 : Summable (fun s => if s ≤ L then shellProb N s else 0) :=
    (shellProb_summable N).of_nonneg_of_le
      (fun s => by split_ifs <;> [exact shellProb_nonneg N s; exact le_rfl])
      (fun s => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg N s])
  have hs2 := hmgf.summable.mul_left (z ^ (-(L : ℤ)))
  calc ∑' s, (if s ≤ L then shellProb N s else 0)
      ≤ ∑' s, z ^ (-(L : ℤ)) * (shellProb N s * z ^ s) := hs1.tsum_le_tsum hle hs2
    _ = z ^ (-(L : ℤ)) * ∑' s, (shellProb N s * z ^ s) := tsum_mul_left
    _ = z ^ (-(L : ℤ)) * (z / (2 - z)) ^ N := by rw [hmgf.tsum_eq]

/-- Explicit exponential upper tail: `Pr(S_N ≥ 3*N) ≤ (64/75)^N` (using `z = 5/4`). -/
theorem shellProb_upper_tail_three (N : ℕ) :
    ∑' s, (if 3 * N ≤ s then shellProb N s else 0) ≤ ((64 : ℝ) / 75) ^ N := by
  have h := shellProb_upper_tail N (3 * N) (z := 5 / 4) (by norm_num) (by norm_num)
  refine h.trans_eq ?_
  rw [zpow_neg, zpow_natCast, pow_mul]
  have h1 : ((5 / 4 : ℝ) ^ 3)⁻¹ * ((5 / 4 : ℝ) / (2 - 5 / 4)) = 64 / 75 := by norm_num
  rw [← inv_pow, ← mul_pow, h1]

/-- Explicit exponential upper tail: for `N ≤ q`, `Pr(S_N ≥ 4*q) ≤ (16/27)^q` (using `z = 3/2`). -/
theorem shellProb_upper_tail_four {N q : ℕ} (hNq : N ≤ q) :
    ∑' s, (if 4 * q ≤ s then shellProb N s else 0) ≤ ((16 : ℝ) / 27) ^ q := by
  have h := shellProb_upper_tail N (4 * q) (z := 3 / 2) (by norm_num) (by norm_num)
  have hval : ((3 / 2 : ℝ) / (2 - 3 / 2)) = 3 := by norm_num
  rw [hval] at h
  have h3 : (3 : ℝ) ^ N ≤ (3 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hNq
  refine h.trans ?_
  calc (3 / 2 : ℝ) ^ (-(4 * q : ℤ)) * (3 : ℝ) ^ N
      ≤ (3 / 2 : ℝ) ^ (-(4 * q : ℤ)) * (3 : ℝ) ^ q :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = ((16 : ℝ) / 27) ^ q := by
        rw [show (-(4 * q : ℤ)) = -((4 * q : ℕ) : ℤ) by push_cast; rfl,
          zpow_neg, zpow_natCast, pow_mul, ← inv_pow, ← mul_pow]
        norm_num

/-- Explicit exponential lower tail: `Pr(5 * S_N < 9 * N) ≤ (10^9 / (9^4 * 11^5))^(N/5) * ...` -/
theorem shellProb_lower_tail_nine_fifths (N : ℕ) :
    ∑' s, (if 5 * s < 9 * N then shellProb N s else 0) ≤
      (10 / 9 : ℝ) * (((10 : ℝ) ^ 9 / ((9 : ℝ) ^ 4 * (11 : ℝ) ^ 5)) ^ ((N : ℝ) / 5)) := by
  have h := shellProb_lower_tail N (9 * N / 5) (z := 9 / 10) (by norm_num) (by norm_num)
  have hiff : ∀ s : ℕ, (5 * s < 9 * N) → (s ≤ 9 * N / 5) := fun s hs => by omega
  have hs1 : Summable (fun s => if 5 * s < 9 * N then shellProb N s else 0) :=
    (shellProb_summable N).of_nonneg_of_le
      (fun s => by split_ifs <;> [exact shellProb_nonneg N s; exact le_rfl])
      (fun s => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg N s])
  have hs2 : Summable (fun s => if s ≤ 9 * N / 5 then shellProb N s else 0) :=
    (shellProb_summable N).of_nonneg_of_le
      (fun s => by split_ifs <;> [exact shellProb_nonneg N s; exact le_rfl])
      (fun s => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg N s])
  have hle : ∑' s, (if 5 * s < 9 * N then shellProb N s else 0) ≤
      ∑' s, (if s ≤ 9 * N / 5 then shellProb N s else 0) := by
    refine hs1.tsum_le_tsum (fun s => ?_) hs2
    by_cases h5 : 5 * s < 9 * N
    · simp [h5, hiff s h5]
    · simp only [h5, ↓reduceIte]; split_ifs <;> [exact shellProb_nonneg N s; exact le_rfl]
  refine (hle.trans h).trans ?_
  -- `(9/10)^(-(9N/5)) * (9/11)^N ≤ (10/9) * (9/10)^(-(9/5)*N) * (9/11)^N`
  have hfrac : (9 * N / 5 : ℕ) ≤ (9 : ℝ) * N / 5 := by
    have : 5 * (9 * N / 5) ≤ 9 * N := Nat.mul_div_le (9 * N) 5
    have : (5 : ℝ) * ((9 * N / 5 : ℕ) : ℝ) ≤ 9 * (N : ℝ) := by exact_mod_cast this
    linarith
  have hpow_le : (9 / 10 : ℝ) ^ (-((9 * N / 5 : ℕ) : ℤ)) ≤
      (10 / 9 : ℝ) * (9 / 10 : ℝ) ^ (-((9 : ℝ) * N / 5)) := by
    rw [zpow_neg, zpow_natCast, Real.rpow_neg (by norm_num)]
    have h1 : (9 / 10 : ℝ) ^ ((9 : ℝ) * N / 5) ≤ (9 / 10 : ℝ) ^ ((9 * N / 5 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hfrac
    rw [Real.rpow_natCast] at h1
    have h2 : ((9 / 10 : ℝ) ^ (9 * N / 5))⁻¹ ≤ ((9 / 10 : ℝ) ^ ((9 : ℝ) * N / 5))⁻¹ :=
      inv_anti₀ (by positivity) h1
    linarith [show (0 : ℝ) ≤ ((9 / 10 : ℝ) ^ ((9 : ℝ) * N / 5))⁻¹ by positivity]
  have hval : ((9 / 10 : ℝ) / (2 - 9 / 10)) = 9 / 11 := by norm_num
  rw [hval]
  calc (9 / 10 : ℝ) ^ (-((9 * N / 5 : ℕ) : ℤ)) * (9 / 11 : ℝ) ^ N
      ≤ ((10 / 9 : ℝ) * (9 / 10 : ℝ) ^ (-((9 : ℝ) * N / 5))) * (9 / 11 : ℝ) ^ N :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = (10 / 9 : ℝ) * (((10 : ℝ) ^ 9 / ((9 : ℝ) ^ 4 * (11 : ℝ) ^ 5)) ^ ((N : ℝ) / 5)) := by
        rw [mul_assoc]; congr 1
        have hbase : (10 : ℝ) ^ 9 / ((9 : ℝ) ^ 4 * (11 : ℝ) ^ 5) =
            (9 / 10 : ℝ) ^ (-9 : ℝ) * (9 / 11 : ℝ) ^ (5 : ℝ) := by
          rw [Real.rpow_neg (by norm_num)]; norm_num
        rw [hbase, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        have he1 : (-9 : ℝ) * ((N : ℝ) / 5) = -((9 : ℝ) * N / 5) := by ring
        have he2 : (5 : ℝ) * ((N : ℝ) / 5) = (N : ℝ) := by ring
        rw [he1, he2, Real.rpow_natCast]

/-- Explicit exponential lower tail for the Lemma A1 prefix `r = 17 * q / 20`:
`Pr(5 * S_r < 8 * q) ≤ (16/15)^2 * (16^32 / (15^15 * 17^17))^(q / 20)`. -/
theorem shellProb_lower_tail_eight_fifths (q : ℕ) :
    ∑' s, (if 5 * s < 8 * q then shellProb (17 * q / 20) s else 0) ≤
      ((16 / 15 : ℝ) ^ 2) *
        (((16 : ℝ) ^ 32 / ((15 : ℝ) ^ 15 * (17 : ℝ) ^ 17)) ^ ((q : ℝ) / 20)) := by
  set r := 17 * q / 20
  have h := shellProb_lower_tail r (8 * q / 5) (z := 15 / 16) (by norm_num) (by norm_num)
  have hs1 : Summable (fun s => if 5 * s < 8 * q then shellProb r s else 0) :=
    (shellProb_summable r).of_nonneg_of_le
      (fun s => by split_ifs <;> [exact shellProb_nonneg r s; exact le_rfl])
      (fun s => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg r s])
  have hs2 : Summable (fun s => if s ≤ 8 * q / 5 then shellProb r s else 0) :=
    (shellProb_summable r).of_nonneg_of_le
      (fun s => by split_ifs <;> [exact shellProb_nonneg r s; exact le_rfl])
      (fun s => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg r s])
  have hle : ∑' s, (if 5 * s < 8 * q then shellProb r s else 0) ≤
      ∑' s, (if s ≤ 8 * q / 5 then shellProb r s else 0) := by
    refine hs1.tsum_le_tsum (fun s => ?_) hs2
    by_cases h5 : 5 * s < 8 * q
    · have hdiv : s ≤ 8 * q / 5 := by omega
      simp [h5, hdiv]
    · simp only [h5, ↓reduceIte]; split_ifs <;> [exact shellProb_nonneg r s; exact le_rfl]
  refine (hle.trans h).trans ?_
  have hval : ((15 / 16 : ℝ) / (2 - 15 / 16)) = 15 / 17 := by norm_num
  rw [hval]
  -- `r ≥ 17*q/20 - 1`, `8*q/5 ≤ 32*q/20`
  have hL : (8 * q / 5 : ℕ) ≤ (32 : ℝ) * q / 20 := by
    have : 5 * (8 * q / 5) ≤ 8 * q := Nat.mul_div_le (8 * q) 5
    have : (5 : ℝ) * ((8 * q / 5 : ℕ) : ℝ) ≤ 8 * (q : ℝ) := by exact_mod_cast this
    linarith
  have hr : (17 : ℝ) * q / 20 - 1 ≤ (r : ℝ) := by
    have : 17 * q < 20 * (r + 1) := by dsimp only [r]; omega
    have : (17 : ℝ) * q ≤ 20 * ((r : ℝ) + 1) := by exact_mod_cast this.le
    linarith
  have hpow1 : (15 / 16 : ℝ) ^ (-((8 * q / 5 : ℕ) : ℤ)) ≤ (15 / 16 : ℝ) ^ (-((32 : ℝ) * q / 20)) := by
    rw [zpow_neg, zpow_natCast, Real.rpow_neg (by norm_num)]
    apply inv_anti₀ (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hL
  have hpow2 : (15 / 17 : ℝ) ^ r ≤ (17 / 15 : ℝ) * (15 / 17 : ℝ) ^ ((17 : ℝ) * q / 20) := by
    rw [← Real.rpow_natCast]
    have h1 := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 15 / 17)
      (by norm_num : (15 / 17 : ℝ) ≤ 1) hr
    rw [Real.rpow_sub (by norm_num), Real.rpow_one] at h1
    have h17 : (15 / 17 : ℝ) ^ ((17 : ℝ) * q / 20) / (15 / 17 : ℝ) =
        (17 / 15 : ℝ) * (15 / 17 : ℝ) ^ ((17 : ℝ) * q / 20) := by ring
    linarith
  have h17_15 : (17 / 15 : ℝ) ≤ (16 / 15 : ℝ) ^ 2 := by norm_num
  have hbase : (16 : ℝ) ^ 32 / ((15 : ℝ) ^ 15 * (17 : ℝ) ^ 17) =
      (15 / 16 : ℝ) ^ (-32 : ℝ) * (15 / 17 : ℝ) ^ (17 : ℝ) := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  calc (15 / 16 : ℝ) ^ (-((8 * q / 5 : ℕ) : ℤ)) * (15 / 17 : ℝ) ^ r
      ≤ (15 / 16 : ℝ) ^ (-((32 : ℝ) * q / 20)) * ((17 / 15 : ℝ) * (15 / 17 : ℝ) ^ ((17 : ℝ) * q / 20)) :=
        mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
    _ = (17 / 15 : ℝ) * ((15 / 16 : ℝ) ^ (-((32 : ℝ) * q / 20)) * (15 / 17 : ℝ) ^ ((17 : ℝ) * q / 20)) := by ring
    _ ≤ ((16 / 15 : ℝ) ^ 2) * ((15 / 16 : ℝ) ^ (-((32 : ℝ) * q / 20)) * (15 / 17 : ℝ) ^ ((17 : ℝ) * q / 20)) :=
        mul_le_mul_of_nonneg_right h17_15 (by positivity)
    _ = ((16 / 15 : ℝ) ^ 2) * (((16 : ℝ) ^ 32 / ((15 : ℝ) ^ 15 * (17 : ℝ) ^ 17)) ^ ((q : ℝ) / 20)) := by
        congr 1
        rw [hbase, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        have he1 : (-32 : ℝ) * ((q : ℝ) / 20) = -((32 : ℝ) * q / 20) := by ring
        have he2 : (17 : ℝ) * ((q : ℝ) / 20) = (17 : ℝ) * q / 20 := by ring
        rw [he1, he2]

/-- Backward Syracuse numerator `2^{w.sum} * β_w`, matching `syrOffset w.reverse`. -/
def backOffset (w : List ℕ) : ℕ :=
  syrOffset w.reverse

theorem backOffset_nil : backOffset [] = 0 := rfl

theorem backOffset_cons (e : ℕ) (w : List ℕ) :
    backOffset (e :: w) = 3 * backOffset w + 2 ^ w.sum := by
  unfold backOffset
  rw [List.reverse_cons]
  have hsnoc : ∀ (as : List ℕ) (a : ℕ), syrOffset (as ++ [a]) = 3 * syrOffset as + 2 ^ as.sum := by
    intro as a
    induction as with
    | nil => simp [syrOffset]
    | cons b bs ih =>
      simp only [List.cons_append, syrOffset, List.length_append, List.length_singleton, ih,
        List.sum_cons, pow_add, pow_one]
      ring
  rw [hsnoc, List.sum_reverse]

theorem backOffset_append (u v : List ℕ) :
    backOffset (u ++ v) = 2 ^ v.sum * backOffset u + 3 ^ u.length * backOffset v := by
  induction u with
  | nil => simp [backOffset_nil]
  | cons e u ih =>
    simp only [List.cons_append, backOffset_cons, List.sum_append, List.length_cons, ih]
    rw [pow_add, pow_succ]
    ring

theorem backOffset_odd {w : List ℕ} (hne : w ≠ []) (hpos : ∀ e ∈ w, 1 ≤ e) :
    backOffset w % 2 = 1 := by
  cases hrev : w.reverse with
  | nil => exact False.elim (hne (List.reverse_eq_nil_iff.mp hrev))
  | cons a as =>
    unfold backOffset
    rw [hrev, syrOffset]
    have ha_mem : a ∈ w.reverse := by rw [hrev]; simp
    have ha1 : 1 ≤ a := hpos a (List.mem_reverse.mp ha_mem)
    have h3 : 3 ^ as.length % 2 = 1 := by rw [Nat.pow_mod]; simp
    have h2 : 2 ^ a % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    rw [Nat.add_mod, Nat.mul_mod, h3, h2]
    simp

theorem backOffset_inj_on_shell {N s : ℕ} {u v : List ℕ}
    (hu : u ∈ wordShell N s) (hv : v ∈ wordShell N s)
    (heq : backOffset u = backOffset v) : u = v := by
  rcases mem_wordShell.mp hu with ⟨hul, hup, hus⟩
  rcases mem_wordShell.mp hv with ⟨hvl, hvp, hvs⟩
  have hq : (syrOffset u.reverse : ℚ) / 2 ^ u.reverse.sum =
      (syrOffset v.reverse : ℚ) / 2 ^ v.reverse.sum := by
    rw [List.sum_reverse, List.sum_reverse, hus, hvs]
    exact congrArg (fun n : ℕ => (n : ℚ) / 2 ^ s) heq
  have hrev := dyadicOffset_inj
    (fun a ha => by have := hup a (List.mem_reverse.mp ha); omega)
    (fun b hb => by have := hvp b (List.mem_reverse.mp hb); omega)
    (by simp [hul, hvl]) hq
  exact List.reverse_injective hrev

/-- Real backward offset `β_w = backOffset w / 2^{w.sum}`. -/
noncomputable def realBackOffset (w : List ℕ) : ℝ :=
  (backOffset w : ℝ) * (1 / 2 : ℝ) ^ w.sum

theorem realBackOffset_nonneg (w : List ℕ) : 0 ≤ realBackOffset w := by
  unfold realBackOffset; positivity

theorem realBackOffset_nil : realBackOffset [] = 0 := by
  simp [realBackOffset, backOffset_nil]

theorem realBackOffset_cons (e : ℕ) (w : List ℕ) :
    realBackOffset (e :: w) = (1 / 2 : ℝ) ^ e * (3 * realBackOffset w + 1) := by
  unfold realBackOffset
  rw [backOffset_cons, List.sum_cons, pow_add]
  have hcancel : (2 : ℝ) ^ w.sum * (1 / 2 : ℝ) ^ w.sum = 1 := by rw [← mul_pow]; norm_num
  push_cast
  linear_combination (1 / 2 : ℝ) ^ e * hcancel

theorem realBackOffset_append (u v : List ℕ) :
    realBackOffset (u ++ v) =
      realBackOffset u + ((3 : ℝ) ^ u.length * (1 / 2 : ℝ) ^ u.sum) * realBackOffset v := by
  unfold realBackOffset
  rw [backOffset_append, List.sum_append, pow_add]
  have hcancel : (2 : ℝ) ^ v.sum * (1 / 2 : ℝ) ^ v.sum = 1 := by rw [← mul_pow]; norm_num
  push_cast
  linear_combination (backOffset u : ℝ) * (1 / 2 : ℝ) ^ u.sum * hcancel

theorem realBackOffset_le_two_pow {w : List ℕ} (hpos : ∀ e ∈ w, 1 ≤ e) :
    realBackOffset w ≤ (2 : ℝ) ^ w.length := by
  induction w with
  | nil => simp [realBackOffset_nil]
  | cons e w ih =>
    have he1 : 1 ≤ e := hpos e (by simp)
    have hw := ih (fun x hx => hpos x (List.mem_cons_of_mem e hx))
    have hpow : (1 / 2 : ℝ) ^ e ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) he1
    rw [realBackOffset_cons, List.length_cons, pow_succ']
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ w.length := one_le_pow₀ (by norm_num)
    have hrb : 0 ≤ realBackOffset w := realBackOffset_nonneg w
    calc (1 / 2 : ℝ) ^ e * (3 * realBackOffset w + 1)
        ≤ (1 / 2 : ℝ) * (3 * (2 : ℝ) ^ w.length + 1) := by
          apply mul_le_mul hpow (by linarith) (by linarith) (by positivity)
      _ ≤ 2 * (2 : ℝ) ^ w.length := by linarith

/-- Exact first-moment bound for `β_N` summed over any finite set of positive length-`N` words. -/
theorem realBackOffset_shell_first_moment (N : ℕ) (S : Finset (List ℕ))
    (hS : ∀ w ∈ S, w.length = N ∧ ∀ e ∈ w, 1 ≤ e) :
    ∑ w ∈ S, (1 / 2 : ℝ) ^ w.sum * realBackOffset w ≤ (N : ℝ) / 3 := by
  set B : ℕ := (S.sup List.sum) + 1
  have hrev := prefix_first_moment (S.image List.reverse) N B
    (fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      simpa using (hS u hu).1)
    (fun w hw a ha => by
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      have hau : a ∈ u := List.mem_reverse.mp ha
      refine ⟨by have := (hS u hu).2 a hau; omega, ?_⟩
      have hle1 : a ≤ u.sum := List.le_sum_of_mem hau
      have hle2 : u.sum ≤ S.sup List.sum := Finset.le_sup (f := List.sum) hu
      dsimp only [B]; omega)
  refine le_trans (le_of_eq ?_) hrev
  rw [Finset.sum_image (fun u _ v _ h => List.reverse_injective h)]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [wordMass, realBackOffset, backOffset, List.sum_reverse]

/-- Backward Syracuse offset in `ZMod (3^q)`: `backPoint q w = β_w mod 3^q`. -/
def backPoint (q : ℕ) : List ℕ → ZMod (3 ^ q)
  | [] => 0
  | e :: w => ((2 : ZMod (3 ^ q))⁻¹) ^ e * (3 * backPoint q w + 1)

theorem backPoint_nil (q : ℕ) : backPoint q [] = 0 := rfl

theorem backPoint_cons (q e : ℕ) (w : List ℕ) :
    backPoint q (e :: w) = ((2 : ZMod (3 ^ q))⁻¹) ^ e * (3 * backPoint q w + 1) := rfl

theorem backPoint_append (q : ℕ) (u v : List ℕ) :
    backPoint q (u ++ v) =
      backPoint q u + (3 : ZMod (3 ^ q)) ^ u.length * ((2 : ZMod (3 ^ q))⁻¹) ^ u.sum * backPoint q v := by
  induction u with
  | nil => simp [backPoint_nil]
  | cons e u ih =>
    simp only [List.cons_append, backPoint_cons, List.length_cons, List.sum_cons, ih,
      pow_succ, pow_add]
    ring

theorem two_mul_inv_zmod_three_pow (q : ℕ) :
    (2 : ZMod (3 ^ q)) * (2 : ZMod (3 ^ q))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one 2 ((show Nat.Coprime 2 3 by decide).pow_right q)

theorem two_pow_mul_backPoint (q : ℕ) (w : List ℕ) :
    (2 : ZMod (3 ^ q)) ^ w.sum * backPoint q w = (backOffset w : ZMod (3 ^ q)) := by
  induction w with
  | nil => simp [backPoint_nil, backOffset_nil]
  | cons e w ih =>
    rw [List.sum_cons, backPoint_cons, backOffset_cons, pow_add]
    have hcancel : (2 : ZMod (3 ^ q)) ^ e * ((2 : ZMod (3 ^ q))⁻¹) ^ e = 1 := by
      rw [← mul_pow, two_mul_inv_zmod_three_pow, one_pow]
    push_cast
    calc (2 : ZMod (3 ^ q)) ^ e * (2 : ZMod (3 ^ q)) ^ w.sum *
          (((2 : ZMod (3 ^ q))⁻¹) ^ e * (3 * backPoint q w + 1))
        = ((2 : ZMod (3 ^ q)) ^ e * ((2 : ZMod (3 ^ q))⁻¹) ^ e) *
          (3 * ((2 : ZMod (3 ^ q)) ^ w.sum * backPoint q w) + (2 : ZMod (3 ^ q)) ^ w.sum) := by ring
      _ = 3 * (backOffset w : ZMod (3 ^ q)) + (2 : ZMod (3 ^ q)) ^ w.sum := by rw [hcancel, one_mul, ih]

theorem backPoint_eq_inv_two_mul_backOffset (q : ℕ) (w : List ℕ) :
    backPoint q w = ((2 : ZMod (3 ^ q))⁻¹) ^ w.sum * (backOffset w : ZMod (3 ^ q)) := by
  rw [← two_pow_mul_backPoint q w, ← mul_assoc, ← mul_pow, mul_comm ((2 : ZMod (3 ^ q))⁻¹),
    two_mul_inv_zmod_three_pow, one_pow, one_mul]

theorem coarseProj_inv_two (m d : ℕ) :
    coarseProj m d ((2 : ZMod (3 ^ (m + d)))⁻¹) = (2 : ZMod (3 ^ m))⁻¹ := by
  apply left_inv_eq_right_inv (a := (2 : ZMod (3 ^ m)))
  · have h := congrArg (coarseProj m d) (two_mul_inv_zmod_three_pow (m + d))
    simpa only [map_mul, map_one, map_ofNat, mul_comm] using h
  · exact two_mul_inv_zmod_three_pow m

theorem coarseProj_backPoint (m d : ℕ) (w : List ℕ) :
    coarseProj m d (backPoint (m + d) w) = backPoint m w := by
  induction w with
  | nil => simp [backPoint_nil]
  | cons e w ih =>
    simp only [backPoint_cons, map_mul, map_pow, map_add, map_ofNat, map_one,
      coarseProj_inv_two, ih]

/-- Exact finite joint law `Pr(β_N ≡ z mod 3^q, S_N = s)`. -/
noncomputable def jointLaw (q N s : ℕ) (z : ZMod (3 ^ q)) : ℝ :=
  (1 / 2 : ℝ) ^ s * (((wordShell N s).filter (fun w => backPoint q w = z)).card : ℝ)

theorem jointLaw_nonneg (q N s : ℕ) (z : ZMod (3 ^ q)) : 0 ≤ jointLaw q N s z := by
  unfold jointLaw; positivity

theorem jointLaw_sum (q N s : ℕ) : ∑ z : ZMod (3 ^ q), jointLaw q N s z = shellProb N s := by
  unfold jointLaw shellProb
  rw [← Finset.mul_sum]
  congr 1
  have h := Finset.card_eq_sum_card_fiberwise
    (s := wordShell N s) (t := (Finset.univ : Finset (ZMod (3 ^ q))))
    (f := backPoint q) (fun _ _ => Finset.mem_univ _)
  exact_mod_cast h.symm

theorem jointLaw_test {α : Type*} [AddCommMonoid α] [Module ℝ α] (q N s : ℕ) (f : ZMod (3 ^ q) → α) :
    ∑ z : ZMod (3 ^ q), jointLaw q N s z • f z =
      ∑ w ∈ wordShell N s, ((1 / 2 : ℝ) ^ s) • f (backPoint q w) := by
  unfold jointLaw
  rw [← Finset.sum_fiberwise (s := wordShell N s) (g := backPoint q)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hcongr : ∑ w ∈ (wordShell N s).filter (fun w => backPoint q w = z),
      ((1 / 2 : ℝ) ^ s) • f (backPoint q w) =
      ∑ _w ∈ (wordShell N s).filter (fun w => backPoint q w = z), ((1 / 2 : ℝ) ^ s) • f z :=
    Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
  rw [hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm]

theorem jointLaw_test_complex (q N s : ℕ) (f : ZMod (3 ^ q) → ℂ) :
    ∑ z : ZMod (3 ^ q), (jointLaw q N s z : ℂ) * f z =
      ∑ w ∈ wordShell N s, (1 / 2 : ℂ) ^ s * f (backPoint q w) := by
  have h := jointLaw_test q N s f
  simpa only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using h

theorem jointLaw_coarseProj (m d N s : ℕ) (y : ZMod (3 ^ m)) :
    pushMass (coarseProj m d) (fun z => (jointLaw (m + d) N s z : ℂ)) y = (jointLaw m N s y : ℂ) := by
  unfold pushMass
  have h : ∑ x : ZMod (3 ^ (m + d)), (if coarseProj m d x = y then (jointLaw (m + d) N s x : ℂ) else 0) =
      ∑ x : ZMod (3 ^ (m + d)), (jointLaw (m + d) N s x : ℂ) * (if coarseProj m d x = y then 1 else 0) :=
    Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [h, jointLaw_test_complex]
  simp_rw [coarseProj_backPoint, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold jointLaw
  push_cast; ring

/-- When `N ≥ q`, the tail beyond `q` only adds an independent clock without changing `β_N mod 3^q`. -/
theorem jointLaw_tail_conv (q t s : ℕ) (z : ZMod (3 ^ q)) :
    jointLaw q (q + t) s z =
      ∑ s₁ ∈ Finset.range (s + 1), shellProb t (s - s₁) * jointLaw q q s₁ z := by
  have h1 : (jointLaw q (q + t) s z : ℂ) =
      ∑ w ∈ wordShell (q + t) s, (1 / 2 : ℂ) ^ s * (if backPoint q w = z then 1 else 0) := by
    have ht := jointLaw_test_complex q (q + t) s (fun x => if x = z then 1 else 0)
    simpa [Finset.sum_ite_eq'] using ht
  have h2 : ∑ w ∈ wordShell (q + t) s, (1 / 2 : ℂ) ^ s * (if backPoint q w = z then 1 else 0) =
      ∑ s₁ ∈ Finset.range (s + 1), ((shellProb t (s - s₁) * jointLaw q q s₁ z : ℝ) : ℂ) := by
    rw [wordShell_sum_append]
    refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
    have hs₁le : s₁ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
    have hpow : (1 / 2 : ℂ) ^ s = (1 / 2 : ℂ) ^ (s - s₁) * (1 / 2 : ℂ) ^ s₁ := by
      rw [← pow_add, Nat.sub_add_cancel hs₁le]
    have hbp : ∀ u ∈ wordShell q s₁, ∀ v ∈ wordShell t (s - s₁),
        backPoint q (u ++ v) = backPoint q u := by
      intro u hu _ _
      rw [backPoint_append, (mem_wordShell.mp hu).1]
      have h3q : (3 : ZMod (3 ^ q)) ^ q = 0 := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ q)
      rw [h3q, zero_mul, zero_mul, add_zero]
    have hsum_uv :
        ∑ u ∈ wordShell q s₁, ∑ v ∈ wordShell t (s - s₁),
          (1 / 2 : ℂ) ^ s * (if backPoint q (u ++ v) = z then (1 : ℂ) else 0) =
        ((wordShell t (s - s₁)).card : ℂ) * (1 / 2 : ℂ) ^ (s - s₁) *
          ∑ u ∈ wordShell q s₁, (1 / 2 : ℂ) ^ s₁ * (if backPoint q u = z then (1 : ℂ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hinner :
          ∑ v ∈ wordShell t (s - s₁),
            (1 / 2 : ℂ) ^ s * (if backPoint q (u ++ v) = z then (1 : ℂ) else 0) =
          ∑ _v ∈ wordShell t (s - s₁),
            (1 / 2 : ℂ) ^ s * (if backPoint q u = z then (1 : ℂ) else 0) :=
        Finset.sum_congr rfl fun v hv => by rw [hbp u hu v hv]
      rw [hinner, Finset.sum_const, nsmul_eq_mul, hpow]
      ring
    rw [hsum_uv]
    have ht := jointLaw_test_complex q q s₁ (fun x => if x = z then 1 else 0)
    have ht' : (jointLaw q q s₁ z : ℂ) =
        ∑ u ∈ wordShell q s₁, (1 / 2 : ℂ) ^ s₁ * (if backPoint q u = z then 1 else 0) := by
      simpa [Finset.sum_ite_eq'] using ht
    rw [← ht']
    unfold shellProb
    push_cast; ring
  have h3 : (jointLaw q (q + t) s z : ℂ) =
      ((∑ s₁ ∈ Finset.range (s + 1), shellProb t (s - s₁) * jointLaw q q s₁ z : ℝ) : ℂ) := by
    rw [h1, h2, Complex.ofReal_sum]
  exact Complex.ofReal_injective h3

end WordShellsAndOffsets

/-! ## Section 2: Lemma A1 — Truncated Joint Fourier Decay & Joint Syracuse Mixing Beyond Word Length -/

section LemmaA1JointMixing

/-- Clock-tracking geometric orbit expectation starting from arbitrary initial state `x₀ : ZMod N`. -/
noncomputable def clockOrbitMeanFrom {N : ℕ} (q x₀ : ZMod N) :
    ℕ → (ℕ → ZMod N → ℂ) → ℂ
  | 0, f => f 0 x₀
  | n + 1, f => ∑' a : ℕ, (1 / 2 : ℂ) ^ (a + 1) *
      clockOrbitMeanFrom q x₀ n (fun s y => f (s + (a + 1)) (q ^ (a + 1) * (3 * y + 1)))

/-- Clock-tracking geometric orbit expectation starting from `0`. -/
noncomputable def clockOrbitMean {N : ℕ} (q : ZMod N) (n : ℕ) (f : ℕ → ZMod N → ℂ) : ℂ :=
  clockOrbitMeanFrom q 0 n f

private theorem geomWait_hasSum_real : HasSum (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1)) 1 := by
  have h := (hasSum_geometric_two).mul_right (1 / 2 : ℝ)
  convert h using 1
  · ext a; rw [pow_succ]
  · norm_num

private theorem geom_summable_complex {g : ℕ → ℂ} {B : ℝ} (hg : ∀ a, ‖g a‖ ≤ B) :
    Summable (fun a : ℕ => (1 / 2 : ℂ) ^ (a + 1) * g a) := by
  have hB : 0 ≤ B := le_trans (norm_nonneg (g 0)) (hg 0)
  apply (geomWait_hasSum_real.summable.mul_right B).of_norm_bounded
  intro a
  rw [norm_mul, norm_pow]
  have h12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [h12]
  exact mul_le_mul_of_nonneg_left (hg a) (by positivity)

theorem norm_clockOrbitMeanFrom_le {N : ℕ} (q x₀ : ZMod N) (n : ℕ) (f : ℕ → ZMod N → ℂ)
    {B : ℝ} (hB : ∀ s y, ‖f s y‖ ≤ B) : ‖clockOrbitMeanFrom q x₀ n f‖ ≤ B := by
  induction n generalizing f with
  | zero => exact hB 0 x₀
  | succ n ih =>
    let g (a : ℕ) := clockOrbitMeanFrom q x₀ n (fun s y => f (s + (a + 1)) (q ^ (a + 1) * (3 * y + 1)))
    have hg : ∀ a, ‖g a‖ ≤ B := fun a => ih _ (fun _ _ => hB _ _)
    have hsum := geom_summable_complex hg
    have h12 : ∀ a : ℕ, ‖(1 / 2 : ℂ) ^ (a + 1) * g a‖ ≤ (1 / 2 : ℝ) ^ (a + 1) * B := fun a => by
      rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      exact mul_le_mul_of_nonneg_left (hg a) (by positivity)
    refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
    calc ∑' a : ℕ, ‖(1 / 2 : ℂ) ^ (a + 1) * g a‖
        ≤ ∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * B :=
          hsum.norm.tsum_le_tsum h12 (geomWait_hasSum_real.summable.mul_right B)
      _ = B := by rw [tsum_mul_right, geomWait_hasSum_real.tsum_eq, one_mul]

theorem clockOrbitMeanFrom_zero_fun {N : ℕ} (q x₀ : ZMod N) (n : ℕ) :
    clockOrbitMeanFrom q x₀ n (fun _ _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [clockOrbitMeanFrom, ih]

theorem clockOrbitMeanFrom_mul {N : ℕ} (q x₀ : ZMod N) (n : ℕ) (z : ℂ) (f : ℕ → ZMod N → ℂ) :
    clockOrbitMeanFrom q x₀ n (fun s x => z * f s x) = z * clockOrbitMeanFrom q x₀ n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [clockOrbitMeanFrom, ih, mul_left_comm _ z, tsum_mul_left]

theorem clockOrbitMeanFrom_sum {N : ℕ} (q x₀ : ZMod N) (n : ℕ)
    {ι : Type*} [Fintype ι] (f : ι → ℕ → ZMod N → ℂ)
    (hbdd : ∀ i, ∃ B, ∀ s y, ‖f i s y‖ ≤ B) :
    clockOrbitMeanFrom q x₀ n (fun s x => ∑ i, f i s x) = ∑ i, clockOrbitMeanFrom q x₀ n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [clockOrbitMeanFrom]
    have hstep : ∀ a : ℕ,
        clockOrbitMeanFrom q x₀ n (fun s y => ∑ i, f i (s + (a + 1)) (q ^ (a + 1) * (3 * y + 1))) =
        ∑ i, clockOrbitMeanFrom q x₀ n (fun s y => f i (s + (a + 1)) (q ^ (a + 1) * (3 * y + 1))) :=
      fun a => ih (fun i s y => f i (s + (a + 1)) (q ^ (a + 1) * (3 * y + 1)))
        (fun i => let ⟨B, hB⟩ := hbdd i; ⟨B, fun s y => hB _ _⟩)
    simp_rw [hstep, Finset.mul_sum]
    apply Summable.tsum_finsetSum
    intro i _
    rcases hbdd i with ⟨B, hB⟩
    exact geom_summable_complex (B := B) (fun a => norm_clockOrbitMeanFrom_le _ _ _ _ (fun _ _ => hB _ _))

/-- Shifting the starting state `x₀` is equivalent to shifting the output by `3^n * q^s * x₀`. -/
theorem clockOrbitMeanFrom_shift {N : ℕ} (q x₀ : ZMod N) (n : ℕ) (f : ℕ → ZMod N → ℂ) :
    clockOrbitMeanFrom q x₀ n f =
      clockOrbitMean q n (fun s y => f s (y + (3 : ZMod N) ^ n * q ^ s * x₀)) := by
  unfold clockOrbitMean
  induction n generalizing f with
  | zero => simp [clockOrbitMeanFrom]
  | succ n ih =>
    simp only [clockOrbitMeanFrom]
    refine tsum_congr fun a => ?_
    congr 1
    rw [ih]
    congr 1
    funext s y
    congr 1
    rw [pow_succ, pow_add]
    ring

/-- Peeling the innermost (earliest) wait from `clockOrbitMean`. -/
theorem clockOrbitMean_peel_inner {N : ℕ} (q : ZMod N) (n : ℕ) (f : ℕ → ZMod N → ℂ)
    {B : ℝ} (hB : ∀ s y, ‖f s y‖ ≤ B) :
    clockOrbitMean q (n + 1) f =
      ∑' b : ℕ, (1 / 2 : ℂ) ^ (b + 1) *
        clockOrbitMeanFrom q (q ^ (b + 1)) n (fun s y => f (s + (b + 1)) y) := by
  unfold clockOrbitMean
  induction n generalizing f with
  | zero =>
    simp [clockOrbitMeanFrom]
  | succ n ih =>
    change (∑' a : ℕ, (1 / 2 : ℂ) ^ (a + 1) *
        clockOrbitMeanFrom q 0 (n + 1) (fun s y => f (s + (a + 1)) (q ^ (a + 1) * (3 * y + 1)))) = _
    have hinner : ∀ a : ℕ,
        clockOrbitMeanFrom q 0 (n + 1) (fun s y => f (s + (a + 1)) (q ^ (a + 1) * (3 * y + 1))) =
        ∑' b : ℕ, (1 / 2 : ℂ) ^ (b + 1) *
          clockOrbitMeanFrom q (q ^ (b + 1)) n
            (fun s y => f (s + (b + 1) + (a + 1)) (q ^ (a + 1) * (3 * y + 1))) :=
      fun a => ih _ (fun _ _ => hB _ _)
    simp_rw [hinner, ← tsum_mul_left]
    have hsumm : Summable (Function.uncurry fun a b : ℕ =>
        (1 / 2 : ℂ) ^ (a + 1) * ((1 / 2 : ℂ) ^ (b + 1) *
          clockOrbitMeanFrom q (q ^ (b + 1)) n
            (fun s y => f (s + (b + 1) + (a + 1)) (q ^ (a + 1) * (3 * y + 1))))) := by
      have hBnn : 0 ≤ B := le_trans (norm_nonneg (f 0 0)) (hB 0 0)
      have hprod : Summable (fun p : ℕ × ℕ => ((1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (p.2 + 1)) * B) :=
        (geomWait_hasSum_real.summable.mul_of_nonneg geomWait_hasSum_real.summable
          (fun _ => by positivity) (fun _ => by positivity)).mul_right B
      apply hprod.of_norm_bounded
      rintro ⟨a, b⟩
      simp only [Function.uncurry, norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have hbd := norm_clockOrbitMeanFrom_le q (q ^ (b + 1)) n
        (fun s y => f (s + (b + 1) + (a + 1)) (q ^ (a + 1) * (3 * y + 1))) (fun _ _ => hB _ _)
      calc (1 / 2 : ℝ) ^ (a + 1) * ((1 / 2 : ℝ) ^ (b + 1) * ‖_‖)
          ≤ (1 / 2 : ℝ) ^ (a + 1) * ((1 / 2 : ℝ) ^ (b + 1) * B) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd (by positivity)) (by positivity)
        _ = (1 / 2 : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ (b + 1) * B := by ring
    have hswap := Summable.tsum_comm hsumm
    rw [← hswap]
    refine tsum_congr fun b => ?_
    have hcomm : ∀ a : ℕ,
        (1 / 2 : ℂ) ^ (a + 1) * ((1 / 2 : ℂ) ^ (b + 1) *
          clockOrbitMeanFrom q (q ^ (b + 1)) n
            (fun s y => f (s + (b + 1) + (a + 1)) (q ^ (a + 1) * (3 * y + 1)))) =
        (1 / 2 : ℂ) ^ (b + 1) * ((1 / 2 : ℂ) ^ (a + 1) *
          clockOrbitMeanFrom q (q ^ (b + 1)) n
            (fun s y => f (s + (a + 1) + (b + 1)) (q ^ (a + 1) * (3 * y + 1)))) := fun a => by
      have heq : ∀ s, s + (b + 1) + (a + 1) = s + (a + 1) + (b + 1) := fun s => by omega
      simp_rw [heq]; ring
    simp_rw [hcomm, tsum_mul_left]
    rfl

/-- `clockOrbitMean` commutes with ring homomorphisms `ZMod N →+* ZMod M`. -/
theorem clockOrbitMean_map {N M : ℕ} (ρ : ZMod N →+* ZMod M) (q : ZMod N)
    (n : ℕ) (f : ℕ → ZMod M → ℂ) :
    clockOrbitMean q n (fun s x => f s (ρ x)) = clockOrbitMean (ρ q) n f := by
  unfold clockOrbitMean
  induction n generalizing f with
  | zero => simp [clockOrbitMeanFrom]
  | succ n ih =>
    simp only [clockOrbitMeanFrom]
    refine tsum_congr fun a => ?_
    congr 1
    have h := ih (fun s y => f (s + (a + 1)) (ρ q ^ (a + 1) * (3 * y + 1)))
    simpa only [map_mul, map_pow, map_add, map_ofNat, map_one] using h

private theorem geom_pair_fibers_local (F : ℕ → ℕ → ℂ) {B : ℝ} (hB : ∀ u v, ‖F u v‖ ≤ B) :
    (∑' v : ℕ, (1 / 2 : ℂ) ^ (v + 1) * ∑' u : ℕ, (1 / 2 : ℂ) ^ (u + 1) * F u v) =
      ∑' s : ℕ, (1 / 2 : ℂ) ^ (s + 2) * ∑ a : Fin (s + 1), F a.val (s - a.val) := by
  have hBnn : 0 ≤ B := le_trans (norm_nonneg (F 0 0)) (hB 0 0)
  let w (p : ℕ × ℕ) : ℂ := (1 / 2 : ℂ) ^ (p.1 + 1) * ((1 / 2 : ℂ) ^ (p.2 + 1) * F p.2 p.1)
  have hpos : 0 ≤ (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1)) := fun _ => by positivity
  have hs : Summable w := by
    apply ((geomWait_hasSum_real.summable.mul_of_nonneg geomWait_hasSum_real.summable hpos hpos).mul_right B).of_norm_bounded
    intro p
    simp only [w, norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB _ _) (by positivity)
  let e := pairTotalEquiv.symm.trans (Equiv.prodComm ℕ ℕ)
  calc _ = ∑' p, w p := by rw [hs.tsum_prod]; simp only [w, tsum_mul_left]
    _ = ∑' z, w (e z) := (e.tsum_eq w).symm
    _ = ∑' s : ℕ, ∑ a : Fin (s + 1), w (e ⟨s, a⟩) := by
        simpa only [Function.comp_apply, tsum_fintype] using (e.summable_iff.mpr hs).tsum_sigma
    _ = _ := by
        refine tsum_congr fun s => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        change (1 / 2 : ℂ) ^ (s - a.val + 1) * ((1 / 2 : ℂ) ^ (a.val + 1) * F a.val (s - a.val)) = _
        rw [← mul_assoc, ← pow_add, show s - a.val + 1 + (a.val + 1) = s + 2 by have := a.isLt; omega]

private theorem clockOrbitMean_pair_step {N : ℕ} [NeZero N] (q : ZMod N) (hq : q * 2 = 1)
    (n : ℕ) (γ : ℕ → ℂ) (hγ : ∀ s, ‖γ s‖ ≤ 1) (ξ : ZMod N) :
    clockOrbitMean q (n + 2) (fun s x => γ s * ZMod.stdAddChar (ξ * x)) =
      ∑' s : ℕ, ((s + 1 : ℂ) * (1 / 2 : ℂ) ^ (s + 2)) *
        (pairSplitFactor s (ξ * q ^ (s + 2)) *
          clockOrbitMean q n (fun t y => γ (t + (s + 2)) * ZMod.stdAddChar (ξ * q ^ (s + 2) * 9 * y))) := by
  let F (u v : ℕ) : ℂ :=
    clockOrbitMean q n (fun t y =>
      γ (t + (u + 1) + (v + 1)) *
        ZMod.stdAddChar (ξ * (q ^ (v + 1) * (3 * (q ^ (u + 1) * (3 * y + 1)) + 1))))
  have hF : ∀ u v, ‖F u v‖ ≤ 1 := fun u v =>
    norm_clockOrbitMeanFrom_le q 0 n _ (fun t y => by
      rw [norm_mul, show ‖ZMod.stdAddChar (ξ * (q ^ (v + 1) * (3 * (q ^ (u + 1) * (3 * y + 1)) + 1)))‖ = 1
        from Circle.norm_coe _, mul_one]; exact hγ _)
  change (∑' v : ℕ, (1 / 2 : ℂ) ^ (v + 1) * ∑' u : ℕ, (1 / 2 : ℂ) ^ (u + 1) * F u v) = _
  rw [geom_pair_fibers_local F hF]
  refine tsum_congr fun s => ?_
  have hsplit : ∀ a : Fin (s + 1),
      F a.val (s - a.val) =
        ZMod.stdAddChar (ξ * q ^ (s + 2) * (3 + (2 : ZMod N) ^ (a.val + 1))) *
          clockOrbitMean q n (fun t y => γ (t + (s + 2)) * ZMod.stdAddChar (ξ * q ^ (s + 2) * 9 * y)) := by
    intro a
    unfold F clockOrbitMean
    rw [← clockOrbitMeanFrom_mul]
    congr 1
    funext t y
    have htime : t + (a.val + 1) + (s - a.val + 1) = t + (s + 2) := by have := a.isLt; omega
    have hexp : s + 2 = (s - a.val + 1) + (a.val + 1) := by have := a.isLt; omega
    have hu : q ^ (a.val + 1) * (2 : ZMod N) ^ (a.val + 1) = 1 := by rw [← mul_pow, hq, one_pow]
    have hstep : q ^ (s - a.val + 1) * (3 * (q ^ (a.val + 1) * (3 * y + 1)) + 1) =
        q ^ (s + 2) * (9 * y + (3 + (2 : ZMod N) ^ (a.val + 1))) := by
      rw [hexp, pow_add]
      linear_combination -(q ^ (s - a.val + 1)) * hu
    have hchar : ZMod.stdAddChar (ξ * (q ^ (s - a.val + 1) * (3 * (q ^ (a.val + 1) * (3 * y + 1)) + 1))) =
        ZMod.stdAddChar (ξ * q ^ (s + 2) * (3 + (2 : ZMod N) ^ (a.val + 1))) *
          ZMod.stdAddChar (ξ * q ^ (s + 2) * 9 * y) := by
      rw [hstep, ← AddChar.map_add_eq_mul]
      congr 1; ring
    rw [htime, hchar]; ring
  simp_rw [hsplit, ← Finset.sum_mul]
  unfold pairSplitFactor
  have hs0 : (s + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  field_simp

/-- Exact pair-total disintegration of `clockOrbitMean` retaining arbitrary bounded clock weight `γ`. -/
theorem clockOrbitMean_pair_product {N : ℕ} [NeZero N] (q : ZMod N) (hq : q * 2 = 1)
    (r : ℕ) (γ : ℕ → ℂ) (hγ : ∀ s, ‖γ s‖ ≤ 1) (ξ : ZMod N) :
    clockOrbitMean q (2 * r) (fun s x => γ s * ZMod.stdAddChar (ξ * x)) =
      pairTotalsMean r (fun ss => γ (ss.sum + 2 * ss.length) * (pairSplitFactors q ss ξ).prod) := by
  induction r generalizing γ ξ with
  | zero =>
    simp [clockOrbitMean, clockOrbitMeanFrom, pairTotalsMean, pairSplitFactors]
  | succ r ih =>
    rw [Nat.mul_succ, clockOrbitMean_pair_step q hq (2 * r) γ hγ ξ]
    simp only [pairTotalsMean]
    refine tsum_congr fun s => ?_
    congr 1
    rw [ih (fun t => γ (t + (s + 2))) (fun t => hγ _) (ξ * q ^ (s + 2) * 9)]
    -- Pull `pairSplitFactor s (ξ * q^(s+2))` inside `pairTotalsMean`
    have hmul : ∀ (m : ℕ) (c : ℂ) (g : List ℕ → ℂ),
        c * pairTotalsMean m g = pairTotalsMean m (fun ss => c * g ss) := by
      intro m c g
      induction m generalizing g with
      | zero => rfl
      | succ m ihm =>
        simp only [pairTotalsMean]
        rw [← tsum_mul_left]
        refine tsum_congr fun t => by rw [← ihm]; ring
    rw [hmul]
    congr 1
    funext ss
    simp only [pairSplitFactors, List.prod_cons, List.sum_cons, List.length_cons]
    have htime : ss.sum + 2 * ss.length + (s + 2) = s + ss.sum + 2 * (ss.length + 1) := by omega
    rw [htime]; ring

/-- Exact identity connecting `clockOrbitMean` with the finite shell sum over `wordShell N s₀`. -/
theorem clockOrbitMean_indicator_eq_shell (q N s₀ : ℕ) (g : ZMod (3 ^ q) → ℂ) :
    clockOrbitMean (2 : ZMod (3 ^ q))⁻¹ N (fun s x => (if s = s₀ then 1 else 0) * g x) =
      ∑ w ∈ wordShell N s₀, (1 / 2 : ℂ) ^ s₀ * g (backPoint q w) := by
  induction N generalizing s₀ g with
  | zero =>
    cases s₀ with
    | zero => simp [clockOrbitMean, clockOrbitMeanFrom, wordShell, backPoint_nil]
    | succ s₀ => simp [clockOrbitMean, clockOrbitMeanFrom, wordShell]
  | succ N ih =>
    unfold clockOrbitMean
    rw [clockOrbitMeanFrom, wordShell_sum_cons]
    have hzero : ∀ a : ℕ, s₀ ≤ a →
        (1 / 2 : ℂ) ^ (a + 1) *
          clockOrbitMeanFrom (2 : ZMod (3 ^ q))⁻¹ 0 N
            (fun s y => (if s + (a + 1) = s₀ then 1 else 0) *
              g (((2 : ZMod (3 ^ q))⁻¹) ^ (a + 1) * (3 * y + 1))) = 0 := by
      intro a ha
      have hne : ∀ s : ℕ, s + (a + 1) ≠ s₀ := fun s => by omega
      have hfun : (fun s y => (if s + (a + 1) = s₀ then (1 : ℂ) else 0) *
          g (((2 : ZMod (3 ^ q))⁻¹) ^ (a + 1) * (3 * y + 1))) = fun _ _ => 0 := by
        funext s y; simp [hne s]
      rw [hfun, clockOrbitMeanFrom_zero_fun, mul_zero]
    rw [tsum_eq_sum (s := Finset.range s₀) (fun a ha => hzero a (by
      simp only [Finset.mem_range, not_lt] at ha; exact ha))]
    refine Finset.sum_bij (fun a _ => a + 1) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_range, Finset.mem_Icc] at ha ⊢; omega
    · intro a₁ _ a₂ _ h; omega
    · intro e he; simp only [Finset.mem_Icc] at he
      exact ⟨e - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro a ha
      have has : a < s₀ := Finset.mem_range.mp ha
      have hiff : ∀ s : ℕ, (s + (a + 1) = s₀) ↔ (s = s₀ - (a + 1)) := fun s => by omega
      simp_rw [hiff]
      change (1 / 2 : ℂ) ^ (a + 1) *
          clockOrbitMean (2 : ZMod (3 ^ q))⁻¹ N
            (fun s y => (if s = s₀ - (a + 1) then 1 else 0) *
              g (((2 : ZMod (3 ^ q))⁻¹) ^ (a + 1) * (3 * y + 1))) = _
      rw [ih (s₀ - (a + 1)) (fun y => g (((2 : ZMod (3 ^ q))⁻¹) ^ (a + 1) * (3 * y + 1))),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [backPoint_cons, ← mul_assoc, ← pow_add, show a + 1 + (s₀ - (a + 1)) = s₀ by omega]

theorem fourierCoeff_jointLaw_eq_clockOrbitMean (q N s₀ : ℕ) (ξ : ZMod (3 ^ q)) :
    fourierCoeff (3 ^ q) (fun z => (jointLaw q N s₀ z : ℂ)) ξ =
      clockOrbitMean (2 : ZMod (3 ^ q))⁻¹ N
        (fun s x => (if s = s₀ then 1 else 0) * eMod (3 ^ q) (ξ * x)) := by
  unfold fourierCoeff
  rw [jointLaw_test_complex, clockOrbitMean_indicator_eq_shell]

private theorem whiteLaplace_le_one_local {k : ℕ} (ξ : ZMod (3 ^ k)) (ε : ℝ) (m j B : ℕ) :
    0 ≤ whiteLaplace ξ ε m j B ∧ whiteLaplace ξ ε m j B ≤ 1 := by
  unfold whiteLaplace
  induction m generalizing j B with
  | zero =>
    simp only [renewalMean, whiteCount, Nat.cast_zero, mul_zero, Real.exp_zero]
    exact ⟨by norm_num, le_rfl⟩
  | succ m ih =>
    simp only [renewalMean]
    have hstep : ∀ s : ℕ,
        0 ≤ renewalMean m (fun ss => Real.exp (-2 * ε ^ 2 * (whiteCount k ξ ε j B (s :: ss) : ℝ))) ∧
        renewalMean m (fun ss => Real.exp (-2 * ε ^ 2 * (whiteCount k ξ ε j B (s :: ss) : ℝ))) ≤ 1 := by
      intro s
      have hrew : ∀ ss : List ℕ,
          Real.exp (-2 * ε ^ 2 * (whiteCount k ξ ε j B (s :: ss) : ℝ)) =
          (if s = 1 ∧ ε < phaseDistance (renewalFrequency k j (B + (s + 2)) ξ) then Real.exp (-2 * ε ^ 2) else 1) *
            Real.exp (-2 * ε ^ 2 * (whiteCount k ξ ε (j + 1) (B + (s + 2)) ss : ℝ)) := fun ss => by
        simp only [whiteCount, Nat.cast_add, mul_add, Real.exp_add]
        split_ifs <;> simp
      have hsmul : ∀ (n : ℕ) (c : ℝ) (f : List ℕ → ℝ),
          renewalMean n (fun ss => c * f ss) = c * renewalMean n f := by
        intro n c f
        induction n generalizing f with
        | zero => rfl
        | succ n ihn => simp only [renewalMean, ihn, mul_left_comm (renewalWeight _), tsum_mul_left]
      simp_rw [hrew, hsmul]
      have hih := ih (j + 1) (B + (s + 2))
      have hc0 : 0 ≤ (if s = 1 ∧ ε < phaseDistance (renewalFrequency k j (B + (s + 2)) ξ)
          then Real.exp (-2 * ε ^ 2) else 1) := by split_ifs <;> positivity
      have hc1 : (if s = 1 ∧ ε < phaseDistance (renewalFrequency k j (B + (s + 2)) ξ)
          then Real.exp (-2 * ε ^ 2) else 1) ≤ 1 := by
        split_ifs
        · exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ε])
        · exact le_rfl
      exact ⟨mul_nonneg hc0 hih.1, (mul_le_of_le_one_right hc0 hih.2).trans hc1⟩
    have hsumm : Summable (fun s : ℕ => renewalWeight s *
        renewalMean m (fun ss => Real.exp (-2 * ε ^ 2 * (whiteCount k ξ ε j B (s :: ss) : ℝ)))) :=
      (renewalWeight_hasSum.summable).of_nonneg_of_le
        (fun s => mul_nonneg (by unfold renewalWeight; positivity) (hstep s).1)
        (fun s => mul_le_of_le_one_right (by unfold renewalWeight; positivity) (hstep s).2)
    refine ⟨tsum_nonneg fun s => mul_nonneg (by unfold renewalWeight; positivity) (hstep s).1, ?_⟩
    calc _ ≤ ∑' s, renewalWeight s :=
          hsumm.tsum_le_tsum (fun s => mul_le_of_le_one_right (by unfold renewalWeight; positivity) (hstep s).2)
            renewalWeight_hasSum.summable
      _ = 1 := renewalWeight_hasSum.tsum_eq

/-- Truncated tenth-block contraction: stopping `d` pairs early at conductor `3^(2*m)` still yields
`whiteLaplace ξ ε (r - d) j B ≤ (10 * (max d R + 2) / r)^A`. -/
theorem whiteLaplace_truncated_of_blocks (A : ℕ) {ε : ℝ}
    (blocks : TenthBlockBound ε ((10 : ℝ) ^ A)⁻¹) :
    ∃ R : ℕ, ∀ (m : ℕ) (ξ : ZMod (3 ^ (2 * m))), IsUnit ξ →
      ∀ (d r j B : ℕ), j + r = m → d ≤ r →
        whiteLaplace ξ ε (r - d) j B * (r : ℝ) ^ A ≤
          ((10 * (max d R + 2) : ℕ) : ℝ) ^ A := by
  obtain ⟨R, hb⟩ := blocks
  refine ⟨R, ?_⟩
  intro m ξ hξ d r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro j B hmr hdr
    have hwl_unit := whiteLaplace_le_one_local ξ ε (r - d) j B
    by_cases hsmall : r < 10 * (max d R + 2)
    · have hr_le : (r : ℝ) ≤ ((10 * (max d R + 2) : ℕ) : ℝ) := by exact_mod_cast hsmall.le
      calc whiteLaplace ξ ε (r - d) j B * (r : ℝ) ^ A
          ≤ 1 * (r : ℝ) ^ A := mul_le_mul_of_nonneg_right hwl_unit.2 (by positivity)
        _ = (r : ℝ) ^ A := one_mul _
        _ ≤ ((10 * (max d R + 2) : ℕ) : ℝ) ^ A := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le A
    · push Not at hsmall
      set t := (r + 9) / 10
      set a := r - t
      have ht_pos : 0 < t := by dsimp only [t]; omega
      have ht_ge_d : d ≤ t := by dsimp only [t]; omega
      have ht_lt : t < r := by dsimp only [t]; omega
      have hr_le_10t : r ≤ 10 * t := by dsimp only [t]; omega
      have hR_le : R ≤ r := by omega
      have hsplit : a + (t - d) = r - d := by dsimp only [a]; omega
      let K : ℝ := ((10 * (max d R + 2) : ℕ) : ℝ) ^ A
      have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
      have ht_posR : (0 : ℝ) < t := by exact_mod_cast ht_pos
      have hpost : ∀ T, whiteLaplace ξ ε (t - d) (j + a) T ≤ K / (t : ℝ) ^ A := by
        intro T
        rw [le_div_iff₀ (pow_pos ht_posR A)]
        exact ih t ht_lt (j + a) T (by dsimp only [a]; omega) ht_ge_d
      have hjoin := whiteLaplace_block_le ξ ε a (t - d) j B hpost
      rw [hsplit] at hjoin
      have hpre : whiteLaplace ξ ε a j B ≤ ((10 : ℝ) ^ A)⁻¹ :=
        hb m ξ hξ j r B hmr hR_le
      have hrpow : (r : ℝ) ^ A ≤ (10 : ℝ) ^ A * (t : ℝ) ^ A := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg r) (by exact_mod_cast hr_le_10t) A
      have hwl_a_nn : 0 ≤ whiteLaplace ξ ε a j B := (whiteLaplace_le_one_local ξ ε a j B).1
      calc whiteLaplace ξ ε (r - d) j B * (r : ℝ) ^ A
          ≤ (whiteLaplace ξ ε a j B * (K / (t : ℝ) ^ A)) * ((10 : ℝ) ^ A * (t : ℝ) ^ A) :=
            mul_le_mul hjoin hrpow (by positivity) (mul_nonneg hwl_a_nn (div_nonneg hK_nn (by positivity)))
        _ ≤ (((10 : ℝ) ^ A)⁻¹ * (K / (t : ℝ) ^ A)) * ((10 : ℝ) ^ A * (t : ℝ) ^ A) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hpre (by positivity)
        _ = K := by field_simp

/-- Truncated primitive Fourier decay retaining arbitrary bounded clock weight `γ(S_N)`. -/
theorem truncated_primitive_fourier_decay (P : ℕ) :
    ∃ R : ℕ, ∀ (q : ℕ), 1 ≤ q → ∀ (N : ℕ) (ξ : ZMod (3 ^ q)), IsUnit ξ →
      ∀ (γ : ℕ → ℂ), (∀ s, ‖γ s‖ ≤ 1) →
        ‖clockOrbitMean (2 : ZMod (3 ^ q))⁻¹ N (fun s x => γ s * eMod (3 ^ q) (ξ * x))‖ ≤
          ((30 * ((q - N) + R + 3) : ℕ) : ℝ) ^ P / (q : ℝ) ^ P := by
  let q_contr : ℝ := ((10 : ℝ) ^ P)⁻¹
  have hq_pos : 0 < q_contr := by dsimp only [q_contr]; positivity
  obtain ⟨ε, hε, hsmall, rows⟩ := deepRowBound_exists ((q_contr / 2) / 2000) (by positivity)
  have hblocks : TenthBlockBound ε ((10 : ℝ) ^ P)⁻¹ :=
    tenthBlockBound_of_deep hε hsmall hq_pos (deepTriangleBound_of_rows hε hsmall (by positivity) rows)
  obtain ⟨R, htrunc⟩ := whiteLaplace_truncated_of_blocks P hblocks
  refine ⟨R, ?_⟩
  -- Helper 1: Even conductor `2 * m` and even word length `2 * r` with `r ≤ m`
  have heven_le : ∀ (m r : ℕ), 1 ≤ m → r ≤ m → ∀ (ξ : ZMod (3 ^ (2 * m))), IsUnit ξ →
      ∀ (γ : ℕ → ℂ), (∀ s, ‖γ s‖ ≤ 1) →
        ‖clockOrbitMean (2 : ZMod (3 ^ (2 * m)))⁻¹ (2 * r) (fun s x => γ s * eMod (3 ^ (2 * m)) (ξ * x))‖ ≤
          ((10 * (max (m - r) R + 2) : ℕ) : ℝ) ^ P / (m : ℝ) ^ P := by
    intro m r hm hrm ξ hξ γ hγ
    let q2 : ZMod (3 ^ (2 * m)) := (2 : ZMod (3 ^ (2 * m)))⁻¹
    have hq2 : q2 * 2 = 1 :=
      (mul_comm q2 2).trans (two_mul_inv_zmod_three_pow (2 * m))
    have hprod := clockOrbitMean_pair_product q2 hq2 r γ hγ ξ
    have hbd : ‖clockOrbitMean q2 (2 * r) (fun s x => γ s * eMod (3 ^ (2 * m)) (ξ * x))‖ ≤
        whiteLaplace ξ ε r 0 0 := by
      change ‖clockOrbitMean q2 (2 * r) (fun s x => γ s * ZMod.stdAddChar (ξ * x))‖ ≤ _
      rw [hprod]
      unfold whiteLaplace
      apply norm_pairTotalsMean_le_renewalMean r _ _ (B := 1)
      intro ss _
      have h1 : ‖γ (ss.sum + 2 * ss.length) * (pairSplitFactors q2 ss ξ).prod‖ ≤
          ‖(pairSplitFactors q2 ss ξ).prod‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hγ _)
      have h2 := norm_pairSplitFactors_le_exp q2 ss ξ
      have h3 := whiteCount_le_pairDistanceSum (2 * m) ξ hε.le 0 0 ss
      simp only [renewalFrequency, pow_zero, one_mul] at h3
      have h4 : Real.exp (-2 * pairDistanceSum q2 ss ξ) ≤
          Real.exp (-2 * ε ^ 2 * (whiteCount (2 * m) ξ ε 0 0 ss : ℝ)) :=
        Real.exp_le_exp.mpr (by dsimp only [q2]; linarith)
      refine ⟨(h1.trans h2).trans h4, Real.exp_le_one_iff.mpr ?_⟩
      have : 0 ≤ ε ^ 2 * (whiteCount (2 * m) ξ ε 0 0 ss : ℝ) := by positivity
      linarith
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have htr := htrunc m ξ hξ (m - r) m 0 0 (Nat.zero_add m) (Nat.sub_le m r)
    rw [Nat.sub_sub_self hrm] at htr
    rw [le_div_iff₀ (pow_pos hm_pos P)]
    exact (mul_le_mul_of_nonneg_right hbd (pow_nonneg hm_pos.le P)).trans htr
  -- Helper 2: Peeling one innermost letter preserves any uniform-in-`γ` bound
  have hpeel_inner : ∀ (q N : ℕ) (ξ : ZMod (3 ^ q)) (C : ℝ),
      (∀ γ : ℕ → ℂ, (∀ s, ‖γ s‖ ≤ 1) →
        ‖clockOrbitMean (2 : ZMod (3 ^ q))⁻¹ N (fun s x => γ s * eMod (3 ^ q) (ξ * x))‖ ≤ C) →
      ∀ γ : ℕ → ℂ, (∀ s, ‖γ s‖ ≤ 1) →
        ‖clockOrbitMean (2 : ZMod (3 ^ q))⁻¹ (N + 1) (fun s x => γ s * eMod (3 ^ q) (ξ * x))‖ ≤ C := by
    intro q N ξ C hC γ hγ
    let qinv : ZMod (3 ^ q) := (2 : ZMod (3 ^ q))⁻¹
    have hpeel := clockOrbitMean_peel_inner qinv N
      (fun s x => γ s * eMod (3 ^ q) (ξ * x)) (B := 1)
      (fun s x => by rw [norm_mul, norm_eMod, mul_one]; exact hγ s)
    rw [hpeel]
    have hterm : ∀ b : ℕ,
        ‖clockOrbitMeanFrom qinv (qinv ^ (b + 1)) N
          (fun s y => γ (s + (b + 1)) * eMod (3 ^ q) (ξ * y))‖ ≤ C := by
      intro b
      rw [clockOrbitMeanFrom_shift]
      let γ' : ℕ → ℂ := fun s =>
        γ (s + (b + 1)) * eMod (3 ^ q) (ξ * ((3 : ZMod (3 ^ q)) ^ N * qinv ^ s * qinv ^ (b + 1)))
      have hγ' : ∀ s, ‖γ' s‖ ≤ 1 := fun s => by
        dsimp only [γ']; rw [norm_mul, norm_eMod, mul_one]; exact hγ _
      have heq : (fun s y => γ (s + (b + 1)) * eMod (3 ^ q) (ξ * (y + (3 : ZMod (3 ^ q)) ^ N * qinv ^ s * qinv ^ (b + 1)))) =
          (fun s y => γ' s * eMod (3 ^ q) (ξ * y)) := by
        funext s y
        dsimp only [γ']
        rw [mul_add, eMod_add]; ring
      rw [heq]
      exact hC γ' hγ'
    have hsum := geom_summable_complex (B := C) hterm
    refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
    calc ∑' b : ℕ, ‖(1 / 2 : ℂ) ^ (b + 1) * clockOrbitMeanFrom qinv (qinv ^ (b + 1)) N _‖
        ≤ ∑' b : ℕ, (1 / 2 : ℝ) ^ (b + 1) * C :=
          hsum.norm.tsum_le_tsum (fun b => by
            rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
            exact mul_le_mul_of_nonneg_left (hterm b) (by positivity))
            (geomWait_hasSum_real.summable.mul_right C)
      _ = C := by rw [tsum_mul_right, geomWait_hasSum_real.tsum_eq, one_mul]
  -- Helper 3: Even conductor `2 * m` and ANY word length `N`
  have heven_any : ∀ (m : ℕ), 1 ≤ m → ∀ (N : ℕ) (ξ : ZMod (3 ^ (2 * m))), IsUnit ξ →
      ∀ (γ : ℕ → ℂ), (∀ s, ‖γ s‖ ≤ 1) →
        ‖clockOrbitMean (2 : ZMod (3 ^ (2 * m)))⁻¹ N (fun s x => γ s * eMod (3 ^ (2 * m)) (ξ * x))‖ ≤
          ((10 * (max (m - min m (N / 2)) R + 2) : ℕ) : ℝ) ^ P / (m : ℝ) ^ P := by
    intro m hm N ξ hξ
    set r := min m (N / 2)
    have h2r_le : 2 * r ≤ N := by dsimp only [r]; omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h2r_le
    rw [ht]
    clear ht
    induction t with
    | zero => exact heven_le m r hm (min_le_left _ _) ξ hξ
    | succ t ih => exact hpeel_inner (2 * m) (2 * r + t) ξ _ ih
  -- Helper 4: Peeling one outermost letter reduces `(q + 1, N + 1)` to `(q, N)`
  have hpeel_outer : ∀ (q N : ℕ) (ξ : ZMod (3 ^ (q + 1))), IsUnit ξ →
      ∀ (C : ℝ),
      (∀ (ξ' : ZMod (3 ^ q)), IsUnit ξ' → ∀ γ : ℕ → ℂ, (∀ s, ‖γ s‖ ≤ 1) →
        ‖clockOrbitMean (2 : ZMod (3 ^ q))⁻¹ N (fun s x => γ s * eMod (3 ^ q) (ξ' * x))‖ ≤ C) →
      ∀ γ : ℕ → ℂ, (∀ s, ‖γ s‖ ≤ 1) →
        ‖clockOrbitMean (2 : ZMod (3 ^ (q + 1)))⁻¹ (N + 1)
          (fun s x => γ s * eMod (3 ^ (q + 1)) (ξ * x))‖ ≤ C := by
    intro q N ξ hξ C hC γ hγ
    unfold clockOrbitMean
    rw [clockOrbitMeanFrom]
    let qinv : ZMod (3 ^ (q + 1)) := (2 : ZMod (3 ^ (q + 1)))⁻¹
    have hterm : ∀ a : ℕ,
        ‖clockOrbitMeanFrom qinv 0 N (fun s y =>
          γ (s + (a + 1)) * eMod (3 ^ (q + 1)) (ξ * (qinv ^ (a + 1) * (3 * y + 1))))‖ ≤ C := by
      intro a
      let ξa : ZMod (3 ^ (q + 1)) := ξ * qinv ^ (a + 1)
      let ξ' : ZMod (3 ^ q) := syrProj q ξa
      have hξ'_unit : IsUnit ξ' := by
        have hq_unit : IsUnit qinv := isUnit_iff_exists_inv.mpr ⟨2,
          (mul_comm qinv 2).trans (two_mul_inv_zmod_three_pow (q + 1))⟩
        exact (hξ.mul (hq_unit.pow (a + 1))).map (syrProj q)
      have hrew : (fun s y => γ (s + (a + 1)) * eMod (3 ^ (q + 1)) (ξ * (qinv ^ (a + 1) * (3 * y + 1)))) =
          (fun s y => (γ (s + (a + 1)) * eMod (3 ^ (q + 1)) ξa) * eMod (3 ^ q) (ξ' * syrProj q y)) := by
        funext s y
        have h1 : ξ * (qinv ^ (a + 1) * (3 * y + 1)) = ξa + 3 * (ξa * y) := by dsimp only [ξa]; ring
        have h2 : eMod (3 ^ (q + 1)) (3 * (ξa * y)) = eMod (3 ^ q) (ξ' * syrProj q y) := by
          have hy : syrProj q y = (y.val : ZMod (3 ^ q)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val y, map_natCast]
          have hξa : ξ' = (ξa.val : ZMod (3 ^ q)) := by
            conv_lhs => dsimp only [ξ']; rw [← ZMod.natCast_zmod_val ξa, map_natCast]
          have h3 := eMod_three_lift q y ξ'
          -- `eMod_three_lift q y ξ' : eMod (3^(q+1)) (3 * y * ξ'.val) = eMod (3^q) (y.val * ξ')`
          have hmul_eq : (3 : ZMod (3 ^ (q + 1))) * (ξa * y) = 3 * y * (ξ'.val : ZMod (3 ^ (q + 1))) := by
            have hmod : ξa.val % 3 ^ q = ξ'.val := by
              rw [hξa, ZMod.val_natCast]
            have hdiv := Nat.div_add_mod ξa.val (3 ^ q)
            rw [hmod] at hdiv
            have hcast : (ξa : ZMod (3 ^ (q + 1))) = (3 ^ q : ZMod (3 ^ (q + 1))) * (ξa.val / 3 ^ q : ℕ) + (ξ'.val : ZMod (3 ^ (q + 1))) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val ξa, ← hdiv]
              push_cast; ring
            rw [hcast]
            have h3pow : (3 : ZMod (3 ^ (q + 1))) * (3 ^ q : ZMod (3 ^ (q + 1))) = 0 := by
              rw [← pow_succ']
              simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ (q + 1))
            linear_combination y * (ξa.val / 3 ^ q : ℕ) * h3pow
          rw [hmul_eq, h3, ← hy, mul_comm]
        rw [h1, eMod_add, h2]; ring
      change ‖clockOrbitMean qinv N _‖ ≤ C
      rw [hrew]
      rw [clockOrbitMean_map (syrProj q) qinv N
        (fun s z => γ (s + (a + 1)) * eMod (3 ^ (q + 1)) ξa * eMod (3 ^ q) (ξ' * z))]
      have hproj_inv : syrProj q qinv = (2 : ZMod (3 ^ q))⁻¹ := by
        apply left_inv_eq_right_inv (a := (2 : ZMod (3 ^ q)))
        · have h := congrArg (syrProj q) (two_mul_inv_zmod_three_pow (q + 1))
          simpa only [map_mul, map_one, map_ofNat, mul_comm] using h
        · exact two_mul_inv_zmod_three_pow q
      rw [hproj_inv]
      exact hC ξ' hξ'_unit (fun s => γ (s + (a + 1)) * eMod (3 ^ (q + 1)) ξa)
        (fun s => by rw [norm_mul, norm_eMod, mul_one]; exact hγ _)
    have hsum := geom_summable_complex (B := C) hterm
    refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
    calc ∑' a : ℕ, ‖(1 / 2 : ℂ) ^ (a + 1) * clockOrbitMeanFrom qinv 0 N _‖
        ≤ ∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * C :=
          hsum.norm.tsum_le_tsum (fun a => by
            rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
            exact mul_le_mul_of_nonneg_left (hterm a) (by positivity))
            (geomWait_hasSum_real.summable.mul_right C)
      _ = C := by rw [tsum_mul_right, geomWait_hasSum_real.tsum_eq, one_mul]
  -- Now combine all cases `(q, N)`
  intro q hq N ξ hξ γ hγ
  have htriv : ‖clockOrbitMean (2 : ZMod (3 ^ q))⁻¹ N (fun s x => γ s * eMod (3 ^ q) (ξ * x))‖ ≤ 1 :=
    norm_clockOrbitMeanFrom_le _ _ _ _ (fun s x => by rw [norm_mul, norm_eMod, mul_one]; exact hγ s)
  by_cases hq1 : q = 1
  · subst hq1
    refine htriv.trans ?_
    have hge : (1 : ℝ) ≤ ((30 * (1 - N + R + 3) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 30 * (1 - N + R + 3) by omega)
    simpa using one_le_pow₀ hge (n := P)
  by_cases hN0 : N = 0
  · subst hN0
    refine htriv.trans ?_
    rw [Nat.sub_zero, one_le_div (by positivity)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg q) (by exact_mod_cast (show q ≤ 30 * (q + R + 3) by omega)) P
  -- Now `q ≥ 2` and `N ≥ 1`
  set m := q / 2
  have hm : 1 ≤ m := by dsimp only [m]; omega
  have hq_le_3m : q ≤ 3 * m := by dsimp only [m]; omega
  have hpar : q = 2 * m ∨ q = 2 * m + 1 := by dsimp only [m]; omega
  have hstep : ∀ d : ℕ, d ≤ (q - N) + 1 →
      ((10 * (max d R + 2) : ℕ) : ℝ) ^ P / (m : ℝ) ^ P ≤
        ((30 * ((q - N) + R + 3) : ℕ) : ℝ) ^ P / (q : ℝ) ^ P := by
    intro d hd
    have hnum : 3 * (10 * (max d R + 2)) ≤ 30 * ((q - N) + R + 3) := by omega
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hq_pos' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    rw [div_le_div_iff₀ (pow_pos hm_pos P) (pow_pos hq_pos' P), ← mul_pow, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h1 : ((10 * (max d R + 2) : ℕ) : ℝ) * (q : ℝ) ≤ ((10 * (max d R + 2) : ℕ) : ℝ) * (3 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hq_le_3m) (Nat.cast_nonneg _)
    have h2 : (3 : ℝ) * ((10 * (max d R + 2) : ℕ) : ℝ) ≤ ((30 * ((q - N) + R + 3) : ℕ) : ℝ) := by
      exact_mod_cast hnum
    linarith [mul_le_mul_of_nonneg_right h2 hm_pos.le]
  have hcast_orbit : ∀ {q₁ q₂ : ℕ} (hqeq : q₁ = q₂) (N : ℕ) (ξ : ZMod (3 ^ q₁))
      (γ : ℕ → ℂ) (C : ℝ),
      (∀ (ξ' : ZMod (3 ^ q₂)), IsUnit ξ' →
        ‖clockOrbitMean (2 : ZMod (3 ^ q₂))⁻¹ N (fun s x => γ s * eMod (3 ^ q₂) (ξ' * x))‖ ≤ C) →
      IsUnit ξ →
      ‖clockOrbitMean (2 : ZMod (3 ^ q₁))⁻¹ N (fun s x => γ s * eMod (3 ^ q₁) (ξ * x))‖ ≤ C := by
    rintro q₁ q₂ rfl N ξ γ C h hξ
    exact h ξ hξ
  rcases hpar with hq_even | hq_odd
  · refine (hcast_orbit hq_even N ξ γ _ (fun ξ' hξ' => heven_any m hm N ξ' hξ' γ hγ) hξ).trans (hstep _ ?_)
    omega
  · obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
    refine (hcast_orbit hq_odd (N' + 1) ξ γ _
      (fun ξ' hξ' => hpeel_outer (2 * m) N' ξ' hξ' _ (fun ξ'' hξ'' => heven_any m hm N' ξ'' hξ'') γ hγ) hξ).trans
      (hstep _ ?_)
    omega

/-- Uniform imprimitive truncated Fourier bound for `jointLaw q N s` on high frequencies `¬ 3^(q - m) ∣ ξ.val`. -/
theorem truncated_jointLaw_high_fourier (P : ℕ) :
    ∃ R : ℕ, ∀ (q m N s : ℕ), m < q → ∀ (ξ : ZMod (3 ^ q)), ¬ 3 ^ (q - m) ∣ ξ.val →
      ‖fourierCoeff (3 ^ q) (fun z => (jointLaw q N s z : ℂ)) ξ‖ ≤
        ((30 * ((q - N) + R + 3) : ℕ) : ℝ) ^ P / ((m + 1 : ℕ) : ℝ) ^ P := by
  obtain ⟨R, hprim⟩ := truncated_primitive_fourier_decay P
  refine ⟨R, ?_⟩
  intro q m N s hmq ξ hhigh
  -- Write `q = (m + 1) + d` and descend on `d = q - (m + 1)`
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ q by omega)
  subst hd
  have hsub : m + 1 + d - m = d + 1 := by omega
  rw [hsub] at hhigh
  clear hmq hsub
  revert ξ hhigh
  induction d with
  | zero =>
    intro ξ hhigh
    simp only [Nat.add_zero, zero_add, pow_one] at hhigh ⊢
    have hu : IsUnit ξ := by
      have h := ZMod.isUnit_natCast_iff_not_dvd_pow (a := ξ.val) Nat.prime_three (Nat.succ_pos m)
      simpa only [ZMod.natCast_zmod_val] using h.mpr hhigh
    rw [fourierCoeff_jointLaw_eq_clockOrbitMean]
    exact hprim (m + 1) (Nat.succ_pos m) N ξ hu
      (fun t => if t = s then 1 else 0) (fun t => by split_ifs <;> norm_num)
  | succ d ih =>
    intro ξ hhigh
    by_cases hu : IsUnit ξ
    · rw [fourierCoeff_jointLaw_eq_clockOrbitMean]
      have h1 := hprim (m + 1 + (d + 1)) (by omega) N ξ hu
        (fun t => if t = s then 1 else 0) (fun t => by split_ifs <;> norm_num)
      refine h1.trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show m + 1 ≤ m + 1 + (d + 1) by omega)) P)
    · have hn := ZMod.isUnit_natCast_iff_not_dvd_pow (a := ξ.val) Nat.prime_three (show 0 < m + 1 + (d + 1) by omega)
      rw [ZMod.natCast_zmod_val] at hn
      obtain ⟨b, hb⟩ := not_not.mp (hu ∘ hn.mpr)
      have hlt := ξ.val_lt
      rw [hb, show m + 1 + (d + 1) = (m + 1 + d) + 1 by omega, pow_succ'] at hlt
      let z : ZMod (3 ^ (m + 1 + d)) := b
      have hz : z.val = b := ZMod.val_natCast_of_lt (Nat.lt_of_mul_lt_mul_left hlt)
      have he : ξ = 3 * (z.val : ZMod (3 ^ ((m + 1 + d) + 1))) := by
        rw [hz, ← ZMod.natCast_zmod_val ξ, hb, Nat.cast_mul, Nat.cast_ofNat]
      have hproj : fourierCoeff (3 ^ ((m + 1 + d) + 1)) (fun x => (jointLaw ((m + 1 + d) + 1) N s x : ℂ))
          (3 * (z.val : ZMod (3 ^ ((m + 1 + d) + 1)))) =
          fourierCoeff (3 ^ (m + 1 + d)) (fun x => (jointLaw (m + 1 + d) N s x : ℂ)) z := by
        unfold fourierCoeff
        have hchar : ∀ x : ZMod (3 ^ ((m + 1 + d) + 1)),
            eMod (3 ^ ((m + 1 + d) + 1)) (3 * (z.val : ZMod (3 ^ ((m + 1 + d) + 1))) * x) =
            eMod (3 ^ (m + 1 + d)) (z * syrProj (m + 1 + d) x) := fun x => by
          have hx : syrProj (m + 1 + d) x = (x.val : ZMod (3 ^ (m + 1 + d))) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
          simpa only [hx, mul_right_comm (3 : ZMod (3 ^ ((m + 1 + d) + 1))) x, mul_comm z] using
            eMod_three_lift (m + 1 + d) x z
        simp_rw [hchar]
        have hcp : pushMass (syrProj (m + 1 + d)) (fun x => (jointLaw ((m + 1 + d) + 1) N s x : ℂ)) =
            (fun y => (jointLaw (m + 1 + d) N s y : ℂ)) := by
          funext y
          have h1 := jointLaw_coarseProj (m + 1 + d) 1 N s y
          have hproj_eq : coarseProj (m + 1 + d) 1 = syrProj (m + 1 + d) := by
            ext x; simp [coarseProj, syrProj]
          rw [hproj_eq] at h1
          exact h1
        have hpt := (pushMass_test (syrProj (m + 1 + d))
          (fun x => (jointLaw ((m + 1 + d) + 1) N s x : ℂ))
          (fun y => eMod (3 ^ (m + 1 + d)) (z * y))).symm
        rw [hcp] at hpt
        exact hpt
      change ‖fourierCoeff (3 ^ ((m + 1 + d) + 1)) (fun x => (jointLaw ((m + 1 + d) + 1) N s x : ℂ)) ξ‖ ≤ _
      rw [he, hproj]
      have hz_high : ¬ 3 ^ (d + 1) ∣ z.val := by
        rw [hz]
        intro hdiv
        exact hhigh (by rw [hb, pow_succ']; exact Nat.mul_dvd_mul_left 3 hdiv)
      refine (ih z hz_high).trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 30 * ((m + 1 + d - N) + R + 3) ≤ 30 * ((m + 1 + (d + 1) - N) + R + 3) by omega)) P

/-- Total joint oscillation `𝒥_{m, q}^{(N)} = ∑_s ∑_{z ∈ G_q} |Pr(β_N = z, S_N = s) - 3^{m-q} Pr(β_N ≡ z mod 3^m, S_N = s)|`. -/
noncomputable def jointMixError (q m N : ℕ) : ℝ :=
  ∑' s : ℕ, 2 * fineTV q m (fun z => (jointLaw q N s z : ℂ))

theorem fineTV_jointLaw_le_shellProb {q m N s : ℕ} (hmq : m ≤ q) :
    fineTV q m (fun z => (jointLaw q N s z : ℂ)) ≤ shellProb N s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmq
  have h1 := fineTV_le_mass m d (fun z => (jointLaw (m + d) N s z : ℂ))
  refine h1.trans_eq ?_
  have hnorm : ∀ z : ZMod (3 ^ (m + d)), ‖(jointLaw (m + d) N s z : ℂ)‖ = jointLaw (m + d) N s z := fun z => by
    rw [Complex.norm_real, Real.norm_of_nonneg (jointLaw_nonneg _ _ _ _)]
  simp_rw [hnorm]
  exact jointLaw_sum (m + d) N s

theorem fineTV_nonneg (q m : ℕ) (μ : ZMod (3 ^ q) → ℂ) : 0 ≤ fineTV q m μ := by
  unfold fineTV
  exact div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)

theorem jointMixError_summable {q m N : ℕ} (hmq : m ≤ q) :
    Summable (fun s : ℕ => 2 * fineTV q m (fun z => (jointLaw q N s z : ℂ))) :=
  ((shellProb_summable N).mul_left 2).of_nonneg_of_le
    (fun s => mul_nonneg (by norm_num) (fineTV_nonneg _ _ _))
    (fun s => mul_le_mul_of_nonneg_left (fineTV_jointLaw_le_shellProb hmq) (by norm_num))

theorem jointMixError_le_two {q m N : ℕ} (hmq : m ≤ q) : jointMixError q m N ≤ 2 := by
  unfold jointMixError
  calc ∑' s, 2 * fineTV q m (fun z => (jointLaw q N s z : ℂ))
      ≤ ∑' s, 2 * shellProb N s :=
        (jointMixError_summable hmq).tsum_le_tsum
          (fun s => mul_le_mul_of_nonneg_left (fineTV_jointLaw_le_shellProb hmq) (by norm_num))
          ((shellProb_summable N).mul_left 2)
    _ = 2 := by rw [tsum_mul_left, shellProb_tsum_eq_one, mul_one]

/-- Projection `ZMod (3^b) →+* ZMod (3^a)` for any `a ≤ b` without dependent arithmetic casts. -/
def coarseProjLe {a b : ℕ} (h : a ≤ b) : ZMod (3 ^ b) →+* ZMod (3 ^ a) :=
  ZMod.castHom (Nat.pow_dvd_pow 3 h) _

theorem coarseProjLe_val_cast {a b : ℕ} (h : a ≤ b) (x : ZMod (3 ^ b)) :
    coarseProjLe h x = (x.val : ZMod (3 ^ a)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]

theorem coarseProjLe_comp {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (x : ZMod (3 ^ c)) :
    coarseProjLe hab (coarseProjLe hbc x) = coarseProjLe (le_trans hab hbc) x := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]

theorem coarseProjLe_fiber_card {a b : ℕ} (h : a ≤ b) (y : ZMod (3 ^ a)) :
    (Finset.univ.filter (fun x : ZMod (3 ^ b) => coarseProjLe h x = y)).card = 3 ^ (b - a) := by
  have sur : Function.Surjective (coarseProjLe h) := ZMod.castHom_surjective _
  have eqs (z : ZMod (3 ^ a)) := AddMonoidHom.card_fiber_eq_of_mem_range
    (coarseProjLe h).toAddMonoidHom (sur z) (sur y)
  change ∀ z : ZMod (3 ^ a),
    (Finset.univ.filter (fun x : ZMod (3 ^ b) => coarseProjLe h x = z)).card =
    (Finset.univ.filter (fun x : ZMod (3 ^ b) => coarseProjLe h x = y)).card at eqs
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (ZMod (3 ^ b)))) (t := Finset.univ)
    (f := coarseProjLe h) (fun _ _ => Finset.mem_univ _)
  simp only [eqs, Finset.card_univ, ZMod.card, Finset.sum_const, nsmul_eq_mul] at hsum
  have hpow : 3 ^ b = 3 ^ a * 3 ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le h]
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ a) (hsum.symm.trans hpow)

theorem coarseProjLe_sum {a b : ℕ} (h : a ≤ b) (f : ZMod (3 ^ a) → ℝ) :
    ∑ x : ZMod (3 ^ b), f (coarseProjLe h x) = (3 : ℝ) ^ (b - a) * ∑ y : ZMod (3 ^ a), f y := by
  rw [← Finset.sum_fiberwise Finset.univ (coarseProjLe h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hconst : ∑ x ∈ Finset.univ.filter (fun x => coarseProjLe h x = y), f (coarseProjLe h x) =
      ∑ _x ∈ Finset.univ.filter (fun x => coarseProjLe h x = y), f y :=
    Finset.sum_congr rfl fun x hx => congrArg f (Finset.mem_filter.mp hx).2
  rw [hconst, Finset.sum_const, nsmul_eq_mul, coarseProjLe_fiber_card h y]
  push_cast; rfl

theorem coarseProjLe_backPoint {a b : ℕ} (h : a ≤ b) (w : List ℕ) :
    coarseProjLe h (backPoint b w) = backPoint a w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact coarseProj_backPoint a d w

theorem jointLaw_coarseProjLe {a b : ℕ} (h : a ≤ b) (N s : ℕ) (y : ZMod (3 ^ a)) :
    pushMass (coarseProjLe h) (fun z => (jointLaw b N s z : ℂ)) y = (jointLaw a N s y : ℂ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact jointLaw_coarseProj a d N s y

/-- Exact formula for `2 * fineTV q m (jointLaw q N s)` for any `m ≤ q`. -/
theorem two_mul_fineTV_jointLaw_le {q m : ℕ} (hmq : m ≤ q) (N s : ℕ) :
    2 * fineTV q m (fun z => (jointLaw q N s z : ℂ)) =
      ∑ x : ZMod (3 ^ q),
        |jointLaw q N s x - jointLaw m N s (coarseProjLe hmq x) / (3 : ℝ) ^ (q - m)| := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmq
  have hsub : m + d - m = d := by omega
  rw [hsub]
  unfold fineTV
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coarse_haar_eq, jointLaw_coarseProj]
  have hcp : coarseProj m d x = coarseProjLe hmq x := rfl
  rw [hcp]
  have hsub' : (jointLaw (m + d) N s x : ℂ) - (jointLaw m N s (coarseProjLe hmq x) : ℂ) / (3 : ℂ) ^ d =
      ((jointLaw (m + d) N s x - jointLaw m N s (coarseProjLe hmq x) / (3 : ℝ) ^ d : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hsub', Complex.norm_real, Real.norm_eq_abs]

/-- Telescoping of `jointMixError` across intermediate precision `m ≤ q₁ ≤ q`. -/
theorem jointMixError_telescope {q q₁ m N : ℕ} (hm : m ≤ q₁) (hq₁ : q₁ ≤ q) :
    jointMixError q m N ≤ jointMixError q q₁ N + jointMixError q₁ m N := by
  have hmq : m ≤ q := le_trans hm hq₁
  unfold jointMixError
  rw [← Summable.tsum_add (jointMixError_summable hq₁) (jointMixError_summable hm)]
  apply (jointMixError_summable hmq).tsum_le_tsum _
    ((jointMixError_summable hq₁).add (jointMixError_summable hm))
  intro s
  rw [two_mul_fineTV_jointLaw_le hmq N s, two_mul_fineTV_jointLaw_le hq₁ N s,
    two_mul_fineTV_jointLaw_le hm N s]
  let g : ZMod (3 ^ q₁) → ℝ := fun y =>
    |jointLaw q₁ N s y - jointLaw m N s (coarseProjLe hm y) / (3 : ℝ) ^ (q₁ - m)|
  have hpt : ∀ x : ZMod (3 ^ q),
      |jointLaw q N s x - jointLaw m N s (coarseProjLe hmq x) / (3 : ℝ) ^ (q - m)| ≤
        |jointLaw q N s x - jointLaw q₁ N s (coarseProjLe hq₁ x) / (3 : ℝ) ^ (q - q₁)| +
        g (coarseProjLe hq₁ x) / (3 : ℝ) ^ (q - q₁) := by
    intro x
    rw [← coarseProjLe_comp hm hq₁ x]
    have hpow : (3 : ℝ) ^ (q - m) = (3 : ℝ) ^ (q₁ - m) * (3 : ℝ) ^ (q - q₁) := by
      rw [← pow_add, show q₁ - m + (q - q₁) = q - m by omega]
    rw [hpow, ← div_div]
    have htri := abs_sub_le
      (jointLaw q N s x)
      (jointLaw q₁ N s (coarseProjLe hq₁ x) / (3 : ℝ) ^ (q - q₁))
      (jointLaw m N s (coarseProjLe hm (coarseProjLe hq₁ x)) / (3 : ℝ) ^ (q₁ - m) / (3 : ℝ) ^ (q - q₁))
    refine htri.trans_eq ?_
    congr 1
    dsimp only [g]
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (q - q₁))]
  calc ∑ x : ZMod (3 ^ q), |jointLaw q N s x - jointLaw m N s (coarseProjLe hmq x) / (3 : ℝ) ^ (q - m)|
      ≤ ∑ x : ZMod (3 ^ q),
          (|jointLaw q N s x - jointLaw q₁ N s (coarseProjLe hq₁ x) / (3 : ℝ) ^ (q - q₁)| +
            g (coarseProjLe hq₁ x) / (3 : ℝ) ^ (q - q₁)) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = (∑ x : ZMod (3 ^ q), |jointLaw q N s x - jointLaw q₁ N s (coarseProjLe hq₁ x) / (3 : ℝ) ^ (q - q₁)|) +
        (∑ x : ZMod (3 ^ q), g (coarseProjLe hq₁ x) / (3 : ℝ) ^ (q - q₁)) :=
        Finset.sum_add_distrib
    _ = (∑ x : ZMod (3 ^ q), |jointLaw q N s x - jointLaw q₁ N s (coarseProjLe hq₁ x) / (3 : ℝ) ^ (q - q₁)|) +
        ∑ y : ZMod (3 ^ q₁), g y := by
        congr 1
        rw [← Finset.sum_div, coarseProjLe_sum hq₁ g, mul_div_cancel_left₀ _ (by positivity)]

/-- Adding unused tail letters contracts `jointMixError`: for `N ≥ q`, `𝒥_{m, q}^{(N)} ≤ 𝒥_{m, q}^{(q)}`. -/
theorem jointMixError_tail_le {q m N : ℕ} (hmq : m ≤ q) (hqN : q ≤ N) :
    jointMixError q m N ≤ jointMixError q m q := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hqN
  let a : ℕ → ℝ := fun s₁ => 2 * fineTV q m (fun z => (jointLaw q q s₁ z : ℂ))
  have ha_nn : ∀ s₁, 0 ≤ a s₁ := fun s₁ => mul_nonneg (by norm_num) (fineTV_nonneg _ _ _)
  have ha_sum : Summable a := jointMixError_summable hmq
  have hterm : ∀ s : ℕ,
      2 * fineTV q m (fun z => (jointLaw q (q + t) s z : ℂ)) ≤
        ∑ s₁ ∈ Finset.range (s + 1), a s₁ * shellProb t (s - s₁) := by
    intro s
    have hfun : (fun z => (jointLaw q (q + t) s z : ℂ)) =
        (fun z => ∑ s₁ ∈ Finset.range (s + 1), (shellProb t (s - s₁) : ℂ) * (jointLaw q q s₁ z : ℂ)) := by
      funext z
      rw [jointLaw_tail_conv]
      push_cast; rfl
    rw [hfun]
    have hsub := fineTV_sum q m (Finset.range (s + 1))
      (fun s₁ z => (shellProb t (s - s₁) : ℂ) * (jointLaw q q s₁ z : ℂ))
    have hscale : ∀ s₁ ∈ Finset.range (s + 1),
        fineTV q m (fun z => (shellProb t (s - s₁) : ℂ) * (jointLaw q q s₁ z : ℂ)) =
          shellProb t (s - s₁) * fineTV q m (fun z => (jointLaw q q s₁ z : ℂ)) := by
      intro s₁ _
      unfold fineTV
      have hconv : ∀ x, zmodConv _ (fun z => (shellProb t (s - s₁) : ℂ) * (jointLaw q q s₁ z : ℂ))
          (cyclicUniform _ (3 ^ m)) x =
          (shellProb t (s - s₁) : ℂ) * zmodConv _ (fun z => (jointLaw q q s₁ z : ℂ))
            (cyclicUniform _ (3 ^ m)) x := fun x => by
        unfold zmodConv; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hconv, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (shellProb_nonneg t (s - s₁)), ← Finset.mul_sum, mul_div_assoc]
    calc 2 * fineTV q m (fun z => ∑ s₁ ∈ Finset.range (s + 1), (shellProb t (s - s₁) : ℂ) * (jointLaw q q s₁ z : ℂ))
        ≤ 2 * ∑ s₁ ∈ Finset.range (s + 1),
            fineTV q m (fun z => (shellProb t (s - s₁) : ℂ) * (jointLaw q q s₁ z : ℂ)) :=
          mul_le_mul_of_nonneg_left hsub (by norm_num)
      _ = ∑ s₁ ∈ Finset.range (s + 1), a s₁ * shellProb t (s - s₁) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
          rw [hscale s₁ hs₁]; dsimp only [a]; ring
  have hlhs_nn : ∀ s, 0 ≤ 2 * fineTV q m (fun z => (jointLaw q (q + t) s z : ℂ)) := fun s =>
    mul_nonneg (by norm_num) (fineTV_nonneg _ _ _)
  have hpart : ∀ M : ℕ,
      ∑ s ∈ Finset.range M, 2 * fineTV q m (fun z => (jointLaw q (q + t) s z : ℂ)) ≤
        jointMixError q m q := by
    intro M
    calc ∑ s ∈ Finset.range M, 2 * fineTV q m (fun z => (jointLaw q (q + t) s z : ℂ))
        ≤ ∑ s ∈ Finset.range M, ∑ s₁ ∈ Finset.range (s + 1), a s₁ * shellProb t (s - s₁) :=
          Finset.sum_le_sum fun s _ => hterm s
      _ ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range M, a p.1 * shellProb t p.2 :=
          sum_range_triangle_le_prod M (fun p => a p.1 * shellProb t p.2)
            (fun p => mul_nonneg (ha_nn p.1) (shellProb_nonneg t p.2))
      _ = (∑ s₁ ∈ Finset.range M, a s₁) * (∑ s₂ ∈ Finset.range M, shellProb t s₂) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
      _ ≤ (∑' s₁, a s₁) * (∑' s₂, shellProb t s₂) :=
          mul_le_mul
            (ha_sum.sum_le_tsum (Finset.range M) (fun _ _ => ha_nn _))
            ((shellProb_summable t).sum_le_tsum (Finset.range M) (fun _ _ => shellProb_nonneg t _))
            (Finset.sum_nonneg fun _ _ => shellProb_nonneg t _)
            (tsum_nonneg ha_nn)
      _ = jointMixError q m q := by rw [shellProb_tsum_eq_one, mul_one]; rfl
  have hlim := (hasSum_iff_tendsto_nat_of_nonneg hlhs_nn _).mp (jointMixError_summable (N := q + t) hmq).hasSum
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hpart)

/-- High-scale joint Syracuse mixing (`m ≥ 9 * q / 10`, `q = N + K`):
explicit bound in terms of cutoff `D` and Fourier exponent `P`. -/
theorem joint_affine_high_scale_mixing (P D : ℕ) :
    ∃ R : ℕ, ∀ (q m N : ℕ), 20 ≤ q → 9 * q ≤ 10 * m → m ≤ N → N ≤ q →
      jointMixError q m N ≤
        2 * (((4 * q + 1 : ℕ) : ℝ) ^ 2 *
          ((((30 * ((q - N) + R + 3) : ℕ) : ℝ) ^ P / ((m - 17 * q / 20 + 1 : ℕ) : ℝ) ^ P) *
            Real.sqrt (1 + (q : ℝ) ^ D) / 2) +
          ((16 / 15 : ℝ) ^ 2) *
            (((16 : ℝ) ^ 32 / ((15 : ℝ) ^ 15 * (17 : ℝ) ^ 17)) ^ ((q : ℝ) / 20)) +
          3 * ((16 : ℝ) / 27) ^ q +
          (q : ℝ) / (3 * (q : ℝ) ^ D)) := by
  obtain ⟨R, hfcap⟩ := truncated_jointLaw_high_fourier P
  refine ⟨R, ?_⟩
  intro q m N hq20 hm9 hmN hNq
  set r := 17 * q / 20
  have hr_le_m : r ≤ m := by dsimp only [r]; omega
  have hr_le_N : r ≤ N := le_trans hr_le_m hmN
  have hr_le_q : r ≤ q := le_trans hr_le_N hNq
  set t := N - r
  have hrt : r + t = N := Nat.add_sub_of_le hr_le_N
  set D_f : ℝ := ((30 * ((q - N) + R + 3) : ℕ) : ℝ) ^ P / ((m - r + 1 : ℕ) : ℝ) ^ P
  have hDf_nn : 0 ≤ D_f := by dsimp only [D_f]; positivity
  -- Good prefix predicate: `8 * q ≤ 5 * u.sum`, `u.sum < 4 * q`, `realBackOffset u ≤ q^D`
  let isGood (u : List ℕ) : Prop :=
    8 * q ≤ 5 * u.sum ∧ u.sum < 4 * q ∧ realBackOffset u ≤ (q : ℝ) ^ D
  let pGood (s₁ : ℕ) (z : ZMod (3 ^ q)) : ℂ :=
    (((1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => isGood u ∧ backPoint q u = z)).card : ℝ) : ℝ) : ℂ)
  let pBad (s₁ : ℕ) (z : ZMod (3 ^ q)) : ℂ :=
    (((1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => ¬ isGood u ∧ backPoint q u = z)).card : ℝ) : ℝ) : ℂ)
  let qTail (s₁ s₂ : ℕ) : ZMod (3 ^ q) → ℂ :=
    pushMass (fun y : ZMod (3 ^ q) => (3 : ZMod (3 ^ q)) ^ r * ((2 : ZMod (3 ^ q))⁻¹) ^ s₁ * y)
      (fun y => (jointLaw q t s₂ y : ℂ))
  -- Exact decomposition: `jointLaw q N s = ∑_{s₁ ≤ s} zmodConv (pGood s₁ + pBad s₁) (qTail s₁ (s - s₁))`
  have hdecomp : ∀ (s : ℕ) (x : ZMod (3 ^ q)),
      (jointLaw q N s x : ℂ) =
        ∑ s₁ ∈ Finset.range (s + 1),
          (zmodConv _ (pGood s₁) (qTail s₁ (s - s₁)) x + zmodConv _ (pBad s₁) (qTail s₁ (s - s₁)) x) := by
    intro s x
    have hsplit_p : ∀ s₁ z, pGood s₁ z + pBad s₁ z = (jointLaw q r s₁ z : ℂ) := by
      intro s₁ z
      dsimp only [pGood, pBad]
      unfold jointLaw
      rw [← Complex.ofReal_add, ← mul_add, ← Nat.cast_add]
      congr 2
      have hdisj : Disjoint
          ((wordShell r s₁).filter (fun u => isGood u ∧ backPoint q u = z))
          ((wordShell r s₁).filter (fun u => ¬ isGood u ∧ backPoint q u = z)) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion :
          ((wordShell r s₁).filter (fun u => isGood u ∧ backPoint q u = z)) ∪
          ((wordShell r s₁).filter (fun u => ¬ isGood u ∧ backPoint q u = z)) =
          (wordShell r s₁).filter (fun u => backPoint q u = z) := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [hunion]
    have hconv_add : ∀ s₁,
        zmodConv _ (pGood s₁) (qTail s₁ (s - s₁)) x + zmodConv _ (pBad s₁) (qTail s₁ (s - s₁)) x =
        zmodConv _ (fun z => (jointLaw q r s₁ z : ℂ)) (qTail s₁ (s - s₁)) x := by
      intro s₁
      unfold zmodConv
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by rw [← add_mul, hsplit_p]
    simp_rw [hconv_add]
    have hLHS : (jointLaw q N s x : ℂ) =
        ∑ w ∈ wordShell (r + t) s, (1 / 2 : ℂ) ^ s * (if backPoint q w = x then 1 else 0) := by
      rw [hrt]
      have ht' := jointLaw_test_complex q N s (fun z => if z = x then 1 else 0)
      simpa [Finset.sum_ite_eq'] using ht'
    rw [hLHS, wordShell_sum_append]
    refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
    have hs₁le : s₁ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
    have hpow : (1 / 2 : ℂ) ^ s = (1 / 2 : ℂ) ^ s₁ * (1 / 2 : ℂ) ^ (s - s₁) := by
      rw [← pow_add, Nat.add_sub_of_le hs₁le]
    unfold zmodConv qTail
    rw [jointLaw_test_complex]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hulen : u.length = r := (mem_wordShell.mp hu).1
    have husum : u.sum = s₁ := (mem_wordShell.mp hu).2.2
    have hpush : pushMass (fun y : ZMod (3 ^ q) => (3 : ZMod (3 ^ q)) ^ r * ((2 : ZMod (3 ^ q))⁻¹) ^ s₁ * y)
        (fun y => (jointLaw q t (s - s₁) y : ℂ)) (x - backPoint q u) =
        ∑ v ∈ wordShell t (s - s₁), (1 / 2 : ℂ) ^ (s - s₁) * (if backPoint q (u ++ v) = x then 1 else 0) := by
      unfold pushMass
      have h1 : ∑ y : ZMod (3 ^ q),
          (if (3 : ZMod (3 ^ q)) ^ r * ((2 : ZMod (3 ^ q))⁻¹) ^ s₁ * y = x - backPoint q u
           then (jointLaw q t (s - s₁) y : ℂ) else 0) =
          ∑ y : ZMod (3 ^ q), (jointLaw q t (s - s₁) y : ℂ) *
            (if backPoint q u + (3 : ZMod (3 ^ q)) ^ r * ((2 : ZMod (3 ^ q))⁻¹) ^ s₁ * y = x then 1 else 0) :=
        Finset.sum_congr rfl fun y _ => by
          have heq : ((3 : ZMod (3 ^ q)) ^ r * ((2 : ZMod (3 ^ q))⁻¹) ^ s₁ * y = x - backPoint q u) ↔
              (backPoint q u + (3 : ZMod (3 ^ q)) ^ r * ((2 : ZMod (3 ^ q))⁻¹) ^ s₁ * y = x) := by
            constructor <;> intro h <;> linear_combination h
          simp [heq]
      rw [h1, jointLaw_test_complex]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [backPoint_append, hulen, husum]
    rw [hpush, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by rw [hpow]; ring
  -- Step 1: High-frequency Fourier bound on `qTail s₁ s₂`
  have hqTail_fourier : ∀ (s₁ s₂ : ℕ) (ξ : ZMod (3 ^ q)), ¬ 3 ^ (q - m) ∣ ξ.val →
      ‖fourierCoeff (3 ^ q) (qTail s₁ s₂) ξ‖ ≤ D_f := by
    intro s₁ s₂ ξ hhigh
    by_cases hmq_eq : m = q
    · subst hmq_eq; simp at hhigh
    have hmq_lt : m < q := lt_of_le_of_ne (le_trans hmN hNq) hmq_eq
    have hqr_le : q - r ≤ q := Nat.sub_le q r
    set η : ZMod (3 ^ q) := ξ * ((2 : ZMod (3 ^ q))⁻¹) ^ s₁
    set η' : ZMod (3 ^ (q - r)) := coarseProjLe hqr_le η
    have hcoeff : fourierCoeff (3 ^ q) (qTail s₁ s₂) ξ =
        fourierCoeff (3 ^ (q - r)) (fun y => (jointLaw (q - r) t s₂ y : ℂ)) η' := by
      unfold fourierCoeff qTail
      rw [pushMass_test]
      have hchar : ∀ y : ZMod (3 ^ q),
          eMod (3 ^ q) (ξ * ((3 : ZMod (3 ^ q)) ^ r * ((2 : ZMod (3 ^ q))⁻¹) ^ s₁ * y)) =
          eMod (3 ^ (q - r)) (η' * coarseProjLe hqr_le y) := by
        intro y
        have h1 : ξ * ((3 : ZMod (3 ^ q)) ^ r * ((2 : ZMod (3 ^ q))⁻¹) ^ s₁ * y) =
            (3 : ZMod (3 ^ q)) ^ r * (η * y) := by dsimp only [η]; ring
        rw [h1, show η' = (η.val : ZMod (3 ^ (q - r))) from coarseProjLe_val_cast hqr_le η,
          coarseProjLe_val_cast hqr_le y]
        have hLHS_cast : (3 : ZMod (3 ^ q)) ^ r * (η * y) = (((3 ^ r * (η.val * y.val) : ℕ) : ZMod (3 ^ q))) := by
          push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        have hRHS_cast : (η.val : ZMod (3 ^ (q - r))) * (y.val : ZMod (3 ^ (q - r))) =
            (((η.val * y.val : ℕ) : ZMod (3 ^ (q - r)))) := by push_cast; rfl
        rw [hLHS_cast, hRHS_cast]
        have hnat : ∀ (M a : ℕ) [NeZero M], eMod M (a : ZMod M) =
            Complex.exp (2 * Real.pi * Complex.I * a / M) := fun M a _ => by
          simpa [eMod] using (ZMod.stdAddChar_coe (N := M) (a : ℤ))
        rw [hnat, hnat]
        congr 1
        have hqpow : (3 : ℂ) ^ q = (3 : ℂ) ^ r * (3 : ℂ) ^ (q - r) := by
          rw [← pow_add, Nat.add_sub_of_le hr_le_q]
        push_cast
        rw [hqpow]
        have h3r : (3 : ℂ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
        have h3qr : (3 : ℂ) ^ (q - r) ≠ 0 := pow_ne_zero (q - r) (by norm_num)
        field_simp
      simp_rw [hchar]
      have hpt := (pushMass_test (coarseProjLe hqr_le)
        (fun y => (jointLaw q t s₂ y : ℂ))
        (fun z => eMod (3 ^ (q - r)) (η' * z))).symm
      rw [hpt]
      refine Finset.sum_congr rfl fun z _ => by rw [jointLaw_coarseProjLe hqr_le]
    rw [hcoeff]
    have hhigh' : ¬ 3 ^ ((q - r) - (m - r)) ∣ η'.val := by
      have hsub_eq : (q - r) - (m - r) = q - m := by omega
      rw [hsub_eq]
      intro hdiv
      have hval_η' : η'.val = η.val % 3 ^ (q - r) := by
        dsimp only [η']
        rw [coarseProjLe_val_cast hqr_le η, ZMod.val_natCast]
      rw [hval_η'] at hdiv
      have hdvd_pow : 3 ^ (q - m) ∣ 3 ^ (q - r) := Nat.pow_dvd_pow 3 (by omega)
      have hη_div : 3 ^ (q - m) ∣ η.val := by
        have hdm := Nat.div_add_mod η.val (3 ^ (q - r))
        rw [← hdm]
        exact dvd_add (dvd_mul_of_dvd_left hdvd_pow _) hdiv
      have hξ_eq : (2 : ZMod (3 ^ q)) ^ s₁ * η = ξ := by
        dsimp only [η]
        rw [mul_comm ξ, ← mul_assoc, ← mul_pow, two_mul_inv_zmod_three_pow, one_pow, one_mul]
      have hξ_mod : ξ.val = (2 ^ s₁ * η.val) % 3 ^ q := by
        have h1 : (ξ : ZMod (3 ^ q)) = ((2 ^ s₁ * η.val : ℕ) : ZMod (3 ^ q)) := by
          rw [← hξ_eq]; push_cast; rw [ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast]
      have hξ_div : 3 ^ (q - m) ∣ ξ.val := by
        rw [hξ_mod]
        have hdvd_q : 3 ^ (q - m) ∣ 3 ^ q := Nat.pow_dvd_pow 3 (by omega)
        have hdm := Nat.div_add_mod (2 ^ s₁ * η.val) (3 ^ q)
        have htot : 3 ^ (q - m) ∣ 2 ^ s₁ * η.val := dvd_mul_of_dvd_right hη_div _
        have hqpart : 3 ^ (q - m) ∣ 3 ^ q * (2 ^ s₁ * η.val / 3 ^ q) := dvd_mul_of_dvd_left hdvd_q _
        exact (Nat.dvd_add_right hqpart).mp (by rwa [hdm])
      exact hhigh hξ_div
    have hbound := hfcap (q - r) (m - r) t s₂ (by omega) η' hhigh'
    refine hbound.trans_eq ?_
    dsimp only [D_f]
    congr 2
    have hqt : (q - r) - t = q - N := by omega
    rw [hqt]
  -- Step 2: Prefix collision energy bound for `pGood s₁`
  have hpGood_energy : ∀ s₁ : ℕ, (3 : ℝ) ^ q * ∑ z : ZMod (3 ^ q), ‖pGood s₁ z‖ ^ 2 ≤ 1 + (q : ℝ) ^ D := by
    intro s₁
    have hnorm : ∀ z : ZMod (3 ^ q), ‖pGood s₁ z‖ =
        (1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => isGood u ∧ backPoint q u = z)).card : ℝ) := fun z => by
      dsimp only [pGood]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp_rw [hnorm]
    by_cases hs₁_good : 8 * q ≤ 5 * s₁
    · have h2_ge_3 : (3 : ℝ) ^ q ≤ (2 : ℝ) ^ s₁ := by
        have hpow5 : ((3 : ℝ) ^ q) ^ 5 ≤ ((2 : ℝ) ^ s₁) ^ 5 := by
          have hL : ((3 : ℝ) ^ q) ^ 5 = (243 : ℝ) ^ q := by
            rw [← pow_mul, mul_comm q 5, pow_mul]; norm_num
          have hR : ((2 : ℝ) ^ s₁) ^ 5 = (2 : ℝ) ^ (5 * s₁) := by
            rw [← pow_mul, mul_comm s₁ 5]
          have h1 : (243 : ℝ) ^ q ≤ (256 : ℝ) ^ q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
          have h2 : (256 : ℝ) ^ q = (2 : ℝ) ^ (8 * q) := by rw [pow_mul]; norm_num
          have h4 : (2 : ℝ) ^ (8 * q) ≤ (2 : ℝ) ^ (5 * s₁) := pow_le_pow_right₀ (by norm_num) hs₁_good
          linarith
        exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity) hpow5
      have hmax : ∀ z : ZMod (3 ^ q),
          (1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => isGood u ∧ backPoint q u = z)).card : ℝ) ≤
            (1 + (q : ℝ) ^ D) / (3 : ℝ) ^ q := by
        intro z
        set S := (wordShell r s₁).filter (fun u => isGood u ∧ backPoint q u = z)
        have hcard_le : (S.card : ℝ) ≤ 1 + (q : ℝ) ^ D * (2 : ℝ) ^ s₁ / (3 : ℝ) ^ q := by
          by_cases hSne : S.card = 0
          · rw [hSne]; simp; positivity
          · set T := S.image backOffset
            have hTcard : T.card = S.card := Finset.card_image_of_injOn (fun u hu v hv heq =>
              backOffset_inj_on_shell (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 heq)
            have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hTcard]; omega)
            set m₀ := T.min' hTne
            set M₀ := T.max' hTne
            have hT_sub : ∀ n ∈ T, n % 3 ^ q = ((2 : ZMod (3 ^ q)) ^ s₁ * z).val := by
              intro n hn
              rcases Finset.mem_image.mp hn with ⟨u, hu, rfl⟩
              have hu' := Finset.mem_filter.mp hu
              have husum : u.sum = s₁ := (mem_wordShell.mp hu'.1).2.2
              have hbp : backPoint q u = z := hu'.2.2
              have heq := two_pow_mul_backPoint q u
              rw [husum, hbp] at heq
              have hv := congrArg ZMod.val heq
              simpa [ZMod.val_natCast] using hv.symm
            have hT_le : ∀ n ∈ T, (n : ℝ) ≤ (q : ℝ) ^ D * (2 : ℝ) ^ s₁ := by
              intro n hn
              rcases Finset.mem_image.mp hn with ⟨u, hu, rfl⟩
              have hu' := Finset.mem_filter.mp hu
              have husum : u.sum = s₁ := (mem_wordShell.mp hu'.1).2.2
              have hrb : realBackOffset u ≤ (q : ℝ) ^ D := hu'.2.1.2.2
              unfold realBackOffset at hrb
              rw [husum] at hrb
              have hmul := mul_le_mul_of_nonneg_right hrb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ s₁)
              have hcancel : (1 / 2 : ℝ) ^ s₁ * (2 : ℝ) ^ s₁ = 1 := by rw [← mul_pow]; norm_num
              linarith [show (backOffset u : ℝ) * (1 / 2 : ℝ) ^ s₁ * (2 : ℝ) ^ s₁ = (backOffset u : ℝ) by
                rw [mul_assoc, hcancel, mul_one]]
            have hq_inj : Set.InjOn (fun n => n / 3 ^ q) (T : Set ℕ) := by
              intro a ha b hb heq
              have ha' := Nat.div_add_mod a (3 ^ q)
              have hb' := Nat.div_add_mod b (3 ^ q)
              have hma := hT_sub a ha
              have hmb := hT_sub b hb
              dsimp only at heq
              rw [← ha', ← hb', hma, hmb, heq]
            have hq_sub : T.image (fun n => n / 3 ^ q) ⊆ Finset.Icc (m₀ / 3 ^ q) (M₀ / 3 ^ q) := by
              intro k hk
              rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
              exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (T.min'_le n hn),
                Nat.div_le_div_right (T.le_max' n hn)⟩
            have hnat_bound : S.card ≤ M₀ / 3 ^ q + 1 := by
              calc S.card = T.card := hTcard.symm
                _ = (T.image (fun n => n / 3 ^ q)).card := (Finset.card_image_of_injOn hq_inj).symm
                _ ≤ (Finset.Icc (m₀ / 3 ^ q) (M₀ / 3 ^ q)).card := Finset.card_le_card hq_sub
                _ = M₀ / 3 ^ q + 1 - m₀ / 3 ^ q := Nat.card_Icc _ _
                _ ≤ M₀ / 3 ^ q + 1 := Nat.sub_le _ _
            have hM₀_le : (M₀ : ℝ) ≤ (q : ℝ) ^ D * (2 : ℝ) ^ s₁ := hT_le M₀ (T.max'_mem hTne)
            have hdiv_le : ((M₀ / 3 ^ q : ℕ) : ℝ) ≤ (M₀ : ℝ) / (3 : ℝ) ^ q := by
              rw [le_div_iff₀ (by positivity)]
              have : (M₀ / 3 ^ q) * 3 ^ q ≤ M₀ := Nat.div_mul_le_self M₀ (3 ^ q)
              exact_mod_cast this
            have hnatR : (S.card : ℝ) ≤ ((M₀ / 3 ^ q : ℕ) : ℝ) + 1 := by exact_mod_cast hnat_bound
            have hdiv2 : (M₀ : ℝ) / (3 : ℝ) ^ q ≤ (q : ℝ) ^ D * (2 : ℝ) ^ s₁ / (3 : ℝ) ^ q :=
              div_le_div_of_nonneg_right hM₀_le (by positivity)
            linarith
        have hcancel : (1 / 2 : ℝ) ^ s₁ * (2 : ℝ) ^ s₁ = 1 := by rw [← mul_pow]; norm_num
        have hinv_le : (1 / 2 : ℝ) ^ s₁ ≤ 1 / (3 : ℝ) ^ q := by
          rw [one_div_pow, one_div, one_div]
          exact inv_anti₀ (by positivity) h2_ge_3
        calc (1 / 2 : ℝ) ^ s₁ * (S.card : ℝ)
            ≤ (1 / 2 : ℝ) ^ s₁ * (1 + (q : ℝ) ^ D * (2 : ℝ) ^ s₁ / (3 : ℝ) ^ q) :=
              mul_le_mul_of_nonneg_left hcard_le (by positivity)
          _ = (1 / 2 : ℝ) ^ s₁ + (q : ℝ) ^ D / (3 : ℝ) ^ q := by
              rw [mul_add, mul_one, mul_div_assoc', ← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ s₁) ((q : ℝ) ^ D),
                mul_assoc, hcancel, mul_one]
          _ ≤ 1 / (3 : ℝ) ^ q + (q : ℝ) ^ D / (3 : ℝ) ^ q := by linarith
          _ = (1 + (q : ℝ) ^ D) / (3 : ℝ) ^ q := by ring
      have hsum_le1 : ∑ z : ZMod (3 ^ q),
          (1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => isGood u ∧ backPoint q u = z)).card : ℝ) ≤ 1 := by
        calc ∑ z, (1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => isGood u ∧ backPoint q u = z)).card : ℝ)
            ≤ ∑ z, jointLaw q r s₁ z := by
              apply Finset.sum_le_sum; intro z _
              unfold jointLaw
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hsub : (wordShell r s₁).filter (fun u => isGood u ∧ backPoint q u = z) ⊆
                  (wordShell r s₁).filter (fun u => backPoint q u = z) := fun u hu => by
                simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.2⟩
              exact_mod_cast Finset.card_le_card hsub
          _ = shellProb r s₁ := jointLaw_sum q r s₁
          _ ≤ ∑' s, shellProb r s :=
              (shellProb_summable r).le_tsum s₁ (fun _ _ => shellProb_nonneg r _)
          _ = 1 := shellProb_tsum_eq_one r
      calc (3 : ℝ) ^ q * ∑ z : ZMod (3 ^ q),
              ((1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => isGood u ∧ backPoint q u = z)).card : ℝ)) ^ 2
          ≤ (3 : ℝ) ^ q * ∑ z : ZMod (3 ^ q),
              ((1 + (q : ℝ) ^ D) / (3 : ℝ) ^ q) *
                ((1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => isGood u ∧ backPoint q u = z)).card : ℝ)) := by
            apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hmax z) (by positivity)
        _ = (1 + (q : ℝ) ^ D) * ∑ z : ZMod (3 ^ q),
              ((1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => isGood u ∧ backPoint q u = z)).card : ℝ)) := by
            rw [← Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]
        _ ≤ (1 + (q : ℝ) ^ D) * 1 := mul_le_mul_of_nonneg_left hsum_le1 (by positivity)
        _ = 1 + (q : ℝ) ^ D := mul_one _
    · have hzero : ∀ z : ZMod (3 ^ q),
          ((wordShell r s₁).filter (fun u => isGood u ∧ backPoint q u = z)).card = 0 := fun z => by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu hgood
        have h1 : 8 * q ≤ 5 * u.sum := hgood.1.1
        rw [(mem_wordShell.mp hu).2.2] at h1
        exact hs₁_good h1
      simp only [hzero, Nat.cast_zero, mul_zero, sq, Finset.sum_const_zero]
      positivity
  -- Step 3: Mass of `zmodConv pGood qTail` and `zmodConv pBad qTail`
  have hconv_mass : ∀ (p qf : ZMod (3 ^ q) → ℂ),
      (∑ x, ‖zmodConv _ p qf x‖) ≤ (∑ x, ‖p x‖) * (∑ y, ‖qf y‖) := by
    intro p qf
    calc ∑ x, ‖zmodConv _ p qf x‖
        ≤ ∑ x, ∑ y, ‖p y * qf (x - y)‖ :=
          Finset.sum_le_sum fun x _ => norm_sum_le _ _
      _ = ∑ y, ∑ x, ‖p y‖ * ‖qf (x - y)‖ := by
          rw [Finset.sum_comm]; simp_rw [norm_mul]
      _ = (∑ y, ‖p y‖) * (∑ z, ‖qf z‖) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          exact Equiv.sum_comp (Equiv.subRight y) (fun z => ‖qf z‖)
  have hqTail_mass : ∀ s₁ s₂, ∑ z, ‖qTail s₁ s₂ z‖ ≤ shellProb t s₂ := by
    intro s₁ s₂
    dsimp only [qTail]
    calc ∑ z, ‖pushMass _ (fun y => (jointLaw q t s₂ y : ℂ)) z‖
        ≤ ∑ z, ∑ y ∈ Finset.univ.filter (fun y => (3 : ZMod (3 ^ q)) ^ r * ((2 : ZMod (3 ^ q))⁻¹) ^ s₁ * y = z),
            ‖(jointLaw q t s₂ y : ℂ)‖ := by
          apply Finset.sum_le_sum; intro z _
          rw [pushMass, ← Finset.sum_filter]; exact norm_sum_le _ _
      _ = ∑ y, ‖(jointLaw q t s₂ y : ℂ)‖ := Finset.sum_fiberwise _ _ _
      _ = shellProb t s₂ := by
          simp_rw [Complex.norm_real, Real.norm_of_nonneg (jointLaw_nonneg _ _ _ _)]
          exact jointLaw_sum q t s₂
  have hpGood_mass : ∀ s₁, ∑ z, ‖pGood s₁ z‖ ≤ shellProb r s₁ := fun s₁ => by
    calc ∑ z, ‖pGood s₁ z‖
        = ∑ z, (1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => isGood u ∧ backPoint q u = z)).card : ℝ) :=
          Finset.sum_congr rfl fun z _ => by
            dsimp only [pGood]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∑ z, jointLaw q r s₁ z := Finset.sum_le_sum fun z _ => by
            unfold jointLaw
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hsub : (wordShell r s₁).filter (fun u => isGood u ∧ backPoint q u = z) ⊆
                (wordShell r s₁).filter (fun u => backPoint q u = z) := fun u hu => by
              simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.2⟩
            exact_mod_cast Finset.card_le_card hsub
      _ = shellProb r s₁ := jointLaw_sum q r s₁
  have hpBad_mass : ∀ s₁, ∑ z, ‖pBad s₁ z‖ =
      (1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => ¬ isGood u)).card : ℝ) := fun s₁ => by
    have hnorm : ∀ z, ‖pBad s₁ z‖ =
        (1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => ¬ isGood u ∧ backPoint q u = z)).card : ℝ) := fun z => by
      dsimp only [pBad]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp_rw [hnorm, ← Finset.mul_sum]
    congr 1
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (wordShell r s₁).filter (fun u => ¬ isGood u))
      (t := (Finset.univ : Finset (ZMod (3 ^ q))))
      (f := backPoint q) (fun _ _ => Finset.mem_univ _)
    have hfilt : ∀ z : ZMod (3 ^ q),
        (((wordShell r s₁).filter (fun u => ¬ isGood u)).filter (fun u => backPoint q u = z)) =
        (wordShell r s₁).filter (fun u => ¬ isGood u ∧ backPoint q u = z) := fun z => by
      ext u; simp [Finset.mem_filter, and_assoc]
    simp_rw [hfilt] at hfib
    exact_mod_cast hfib.symm
  -- Helper: `fineTV q m p ≤ ∑ x, ‖p x‖` for `m ≤ q`
  have hfine_le_mass : ∀ (p : ZMod (3 ^ q) → ℂ), fineTV q m p ≤ ∑ x, ‖p x‖ := by
    have hmq_le : m ≤ q := le_trans hmN hNq
    have hgen : ∀ {q' m' : ℕ}, m' ≤ q' → ∀ p : ZMod (3 ^ q') → ℂ, fineTV q' m' p ≤ ∑ x, ‖p x‖ := by
      intro q' m' hm' p
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hm'
      exact fineTV_le_mass m' d' p
    exact hgen hmq_le
  -- Step 4: Bound `fineTV q m (jointLaw q N s)` for each `s`
  let badMass (s₁ : ℕ) : ℝ :=
    (1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => ¬ isGood u)).card : ℝ)
  have hbad_nn : ∀ s₁, 0 ≤ badMass s₁ := fun s₁ => by dsimp only [badMass]; positivity
  have hbad_le_shell : ∀ s₁, badMass s₁ ≤ shellProb r s₁ := fun s₁ => by
    dsimp only [badMass]; unfold shellProb
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
  have hfine_s : ∀ s : ℕ,
      fineTV q m (fun z => (jointLaw q N s z : ℂ)) ≤
        ∑ s₁ ∈ Finset.range (s + 1),
          ((if s₁ < 4 * q ∧ s - s₁ < 4 * q then D_f * Real.sqrt (1 + (q : ℝ) ^ D) / 2
            else shellProb r s₁ * shellProb t (s - s₁)) +
           badMass s₁ * shellProb t (s - s₁)) := by
    intro s
    have hfun : (fun z => (jointLaw q N s z : ℂ)) =
        (fun z => ∑ s₁ ∈ Finset.range (s + 1),
          (zmodConv _ (pGood s₁) (qTail s₁ (s - s₁)) z + zmodConv _ (pBad s₁) (qTail s₁ (s - s₁)) z)) :=
      funext (hdecomp s)
    rw [hfun]
    refine (fineTV_sum q m (Finset.range (s + 1)) _).trans (Finset.sum_le_sum fun s₁ _ => ?_)
    have hadd_tv : fineTV q m (fun z => zmodConv _ (pGood s₁) (qTail s₁ (s - s₁)) z +
        zmodConv _ (pBad s₁) (qTail s₁ (s - s₁)) z) ≤
        fineTV q m (zmodConv _ (pGood s₁) (qTail s₁ (s - s₁))) +
        fineTV q m (zmodConv _ (pBad s₁) (qTail s₁ (s - s₁))) := by
      have hpair := fineTV_sum q m ({0, 1} : Finset ℕ) (fun i z =>
        if i = 0 then zmodConv _ (pGood s₁) (qTail s₁ (s - s₁)) z
        else zmodConv _ (pBad s₁) (qTail s₁ (s - s₁)) z)
      simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] using hpair
    refine hadd_tv.trans (add_le_add ?_ ?_)
    · split_ifs with hwin
      · have hconv_tv := convolution_fineTV q m (le_trans hmN hNq) (pGood s₁) (qTail s₁ (s - s₁))
          (D := D_f) (hqTail_fourier s₁ (s - s₁))
        refine hconv_tv.trans ?_
        apply div_le_div_of_nonneg_right _ (by norm_num)
        calc Real.sqrt (D_f ^ 2 * ((3 : ℝ) ^ q * ∑ z, ‖pGood s₁ z‖ ^ 2))
            ≤ Real.sqrt (D_f ^ 2 * (1 + (q : ℝ) ^ D)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hpGood_energy s₁) (sq_nonneg _))
          _ = D_f * Real.sqrt (1 + (q : ℝ) ^ D) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hDf_nn]
      · exact (hfine_le_mass _).trans ((hconv_mass _ _).trans
          (mul_le_mul (hpGood_mass s₁) (hqTail_mass s₁ (s - s₁))
            (Finset.sum_nonneg fun _ _ => norm_nonneg _) (shellProb_nonneg r s₁)))
    · refine (hfine_le_mass _).trans ((hconv_mass _ _).trans ?_)
      rw [hpBad_mass s₁]
      exact mul_le_mul_of_nonneg_left (hqTail_mass s₁ (s - s₁)) (hbad_nn s₁)
  -- Step 5: Bound `∑'_s badMass s`
  have hbad_total : ∑' s₁, badMass s₁ ≤
      ((16 / 15 : ℝ) ^ 2) * (((16 : ℝ) ^ 32 / ((15 : ℝ) ^ 15 * (17 : ℝ) ^ 17)) ^ ((q : ℝ) / 20)) +
      ((16 : ℝ) / 27) ^ q + (q : ℝ) / (3 * (q : ℝ) ^ D) := by
    have hbad_summ : Summable badMass :=
      (shellProb_summable r).of_nonneg_of_le hbad_nn hbad_le_shell
    have hpart_bad : ∀ M : ℕ, ∑ s₁ ∈ Finset.range M, badMass s₁ ≤
        ((16 / 15 : ℝ) ^ 2) * (((16 : ℝ) ^ 32 / ((15 : ℝ) ^ 15 * (17 : ℝ) ^ 17)) ^ ((q : ℝ) / 20)) +
        ((16 : ℝ) / 27) ^ q + (q : ℝ) / (3 * (q : ℝ) ^ D) := by
      intro M
      have hsplit_s : ∀ s₁ : ℕ, badMass s₁ ≤
          (if 5 * s₁ < 8 * q then shellProb r s₁ else 0) +
          (if 4 * q ≤ s₁ then shellProb r s₁ else 0) +
          (1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => (q : ℝ) ^ D < realBackOffset u)).card : ℝ) := by
        intro s₁
        dsimp only [badMass]
        by_cases h1 : 5 * s₁ < 8 * q
        · simp only [h1, ↓reduceIte]
          have h2 : badMass s₁ ≤ shellProb r s₁ := hbad_le_shell s₁
          have hnn1 : 0 ≤ (if 4 * q ≤ s₁ then shellProb r s₁ else 0) := by
            split_ifs <;> [exact shellProb_nonneg r s₁; exact le_rfl]
          have hnn2 : 0 ≤ (1 / 2 : ℝ) ^ s₁ *
              (((wordShell r s₁).filter (fun u => (q : ℝ) ^ D < realBackOffset u)).card : ℝ) := by positivity
          linarith
        · by_cases h2 : 4 * q ≤ s₁
          · simp only [h1, h2, ↓reduceIte, zero_add]
            have hb : badMass s₁ ≤ shellProb r s₁ := hbad_le_shell s₁
            have hnn : 0 ≤ (1 / 2 : ℝ) ^ s₁ *
                (((wordShell r s₁).filter (fun u => (q : ℝ) ^ D < realBackOffset u)).card : ℝ) := by positivity
            linarith
          · simp only [h1, h2, ↓reduceIte, zero_add]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact_mod_cast Finset.card_le_card (fun u hu => by
              simp only [Finset.mem_filter] at hu ⊢
              refine ⟨hu.1, ?_⟩
              have husum : u.sum = s₁ := (mem_wordShell.mp hu.1).2.2
              have hng := hu.2
              dsimp only [isGood] at hng
              rw [husum] at hng
              by_contra hle
              push_cast at hle
              have hle' : realBackOffset u ≤ (q : ℝ) ^ D := le_of_not_gt hle
              exact hng ⟨by omega, by omega, hle'⟩)
      have h1_sum : ∑ s₁ ∈ Finset.range M, (if 5 * s₁ < 8 * q then shellProb r s₁ else 0) ≤
          ((16 / 15 : ℝ) ^ 2) * (((16 : ℝ) ^ 32 / ((15 : ℝ) ^ 15 * (17 : ℝ) ^ 17)) ^ ((q : ℝ) / 20)) := by
        have hs1 : Summable (fun s₁ => if 5 * s₁ < 8 * q then shellProb r s₁ else 0) :=
          (shellProb_summable r).of_nonneg_of_le
            (fun s₁ => by split_ifs <;> [exact shellProb_nonneg r s₁; exact le_rfl])
            (fun s₁ => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg r s₁])
        exact (hs1.sum_le_tsum (Finset.range M) (fun s₁ _ => by
          split_ifs <;> [exact shellProb_nonneg r s₁; exact le_rfl])).trans
          (shellProb_lower_tail_eight_fifths q)
      have h2_sum : ∑ s₁ ∈ Finset.range M, (if 4 * q ≤ s₁ then shellProb r s₁ else 0) ≤ ((16 : ℝ) / 27) ^ q := by
        have hs2 : Summable (fun s₁ => if 4 * q ≤ s₁ then shellProb r s₁ else 0) :=
          (shellProb_summable r).of_nonneg_of_le
            (fun s₁ => by split_ifs <;> [exact shellProb_nonneg r s₁; exact le_rfl])
            (fun s₁ => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg r s₁])
        exact (hs2.sum_le_tsum (Finset.range M) (fun s₁ _ => by
          split_ifs <;> [exact shellProb_nonneg r s₁; exact le_rfl])).trans
          (shellProb_upper_tail_four (by dsimp only [r]; omega))
      have h3_sum : ∑ s₁ ∈ Finset.range M,
          (1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => (q : ℝ) ^ D < realBackOffset u)).card : ℝ) ≤
          (q : ℝ) / (3 * (q : ℝ) ^ D) := by
        set Bset := (Finset.range M).biUnion (fun s₁ =>
          (wordShell r s₁).filter (fun u => (q : ℝ) ^ D < realBackOffset u))
        have hpw : (Finset.range M : Set ℕ).PairwiseDisjoint (fun s₁ =>
            (wordShell r s₁).filter (fun u => (q : ℝ) ^ D < realBackOffset u)) := by
          intro a _ b _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro u ha hb
          have ha' := (mem_wordShell.mp (Finset.mem_filter.mp ha).1).2.2
          have hb' := (mem_wordShell.mp (Finset.mem_filter.mp hb).1).2.2
          exact hne (by omega)
        have hLHS_eq : ∑ s₁ ∈ Finset.range M,
            (1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => (q : ℝ) ^ D < realBackOffset u)).card : ℝ) =
            ∑ u ∈ Bset, (1 / 2 : ℝ) ^ u.sum := by
          rw [Finset.sum_biUnion hpw]
          refine Finset.sum_congr rfl fun s₁ _ => ?_
          have hcongr : ∑ u ∈ (wordShell r s₁).filter (fun u => (q : ℝ) ^ D < realBackOffset u),
              (1 / 2 : ℝ) ^ u.sum =
              ∑ _u ∈ (wordShell r s₁).filter (fun u => (q : ℝ) ^ D < realBackOffset u), (1 / 2 : ℝ) ^ s₁ :=
            Finset.sum_congr rfl fun u hu => by rw [(mem_wordShell.mp (Finset.mem_filter.mp hu).1).2.2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hLHS_eq]
        have hmarkov : (q : ℝ) ^ D * ∑ u ∈ Bset, (1 / 2 : ℝ) ^ u.sum ≤ (r : ℝ) / 3 := by
          rw [Finset.mul_sum]
          have hle : ∑ u ∈ Bset, (q : ℝ) ^ D * (1 / 2 : ℝ) ^ u.sum ≤
              ∑ u ∈ Bset, (1 / 2 : ℝ) ^ u.sum * realBackOffset u := by
            apply Finset.sum_le_sum; intro u hu
            rcases Finset.mem_biUnion.mp hu with ⟨s₁, _, hu'⟩
            have hgt : (q : ℝ) ^ D < realBackOffset u := (Finset.mem_filter.mp hu').2
            rw [mul_comm ((q : ℝ) ^ D)]
            exact mul_le_mul_of_nonneg_left hgt.le (by positivity)
          refine hle.trans (realBackOffset_shell_first_moment r Bset fun u hu => ?_)
          rcases Finset.mem_biUnion.mp hu with ⟨s₁, _, hu'⟩
          have hms := mem_wordShell.mp (Finset.mem_filter.mp hu').1
          exact ⟨hms.1, hms.2.1⟩
        have hr_le_q' : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr_le_q
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (q : ℝ) ^ D)]
        linarith
      calc ∑ s₁ ∈ Finset.range M, badMass s₁
          ≤ ∑ s₁ ∈ Finset.range M,
              ((if 5 * s₁ < 8 * q then shellProb r s₁ else 0) +
               (if 4 * q ≤ s₁ then shellProb r s₁ else 0) +
               (1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => (q : ℝ) ^ D < realBackOffset u)).card : ℝ)) :=
            Finset.sum_le_sum fun s₁ _ => hsplit_s s₁
        _ = (∑ s₁ ∈ Finset.range M, (if 5 * s₁ < 8 * q then shellProb r s₁ else 0)) +
            (∑ s₁ ∈ Finset.range M, (if 4 * q ≤ s₁ then shellProb r s₁ else 0)) +
            (∑ s₁ ∈ Finset.range M,
              (1 / 2 : ℝ) ^ s₁ * (((wordShell r s₁).filter (fun u => (q : ℝ) ^ D < realBackOffset u)).card : ℝ)) := by
            simp only [Finset.sum_add_distrib]
        _ ≤ _ := by linarith
    have hlim := (hasSum_iff_tendsto_nat_of_nonneg hbad_nn _).mp hbad_summ.hasSum
    exact le_of_tendsto hlim (Filter.Eventually.of_forall hpart_bad)
  -- Step 6: Sum `hfine_s` over `s < M` and pass to `tsum`
  have hpart_total : ∀ M : ℕ,
      ∑ s ∈ Finset.range M, 2 * fineTV q m (fun z => (jointLaw q N s z : ℂ)) ≤
        2 * (((4 * q + 1 : ℕ) : ℝ) ^ 2 * (D_f * Real.sqrt (1 + (q : ℝ) ^ D) / 2) +
          ((16 / 15 : ℝ) ^ 2) * (((16 : ℝ) ^ 32 / ((15 : ℝ) ^ 15 * (17 : ℝ) ^ 17)) ^ ((q : ℝ) / 20)) +
          3 * ((16 : ℝ) / 27) ^ q + (q : ℝ) / (3 * (q : ℝ) ^ D)) := by
    intro M
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    let g_pair : ℕ × ℕ → ℝ := fun p =>
      (if p.1 < 4 * q ∧ p.2 < 4 * q then D_f * Real.sqrt (1 + (q : ℝ) ^ D) / 2
       else shellProb r p.1 * shellProb t p.2) +
      badMass p.1 * shellProb t p.2
    have hg_nn : ∀ p, 0 ≤ g_pair p := fun p => by
      dsimp only [g_pair]
      have h1 : 0 ≤ (if p.1 < 4 * q ∧ p.2 < 4 * q then D_f * Real.sqrt (1 + (q : ℝ) ^ D) / 2
          else shellProb r p.1 * shellProb t p.2) := by
        split_ifs
        · positivity
        · exact mul_nonneg (shellProb_nonneg r p.1) (shellProb_nonneg t p.2)
      exact add_nonneg h1 (mul_nonneg (hbad_nn p.1) (shellProb_nonneg t p.2))
    have hsum_le : ∑ s ∈ Finset.range M, fineTV q m (fun z => (jointLaw q N s z : ℂ)) ≤
        ∑ p ∈ Finset.range M ×ˢ Finset.range M, g_pair p := by
      calc ∑ s ∈ Finset.range M, fineTV q m (fun z => (jointLaw q N s z : ℂ))
          ≤ ∑ s ∈ Finset.range M, ∑ s₁ ∈ Finset.range (s + 1), g_pair (s₁, s - s₁) :=
            Finset.sum_le_sum fun s _ => hfine_s s
        _ ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range M, g_pair p :=
            sum_range_triangle_le_prod M g_pair hg_nn
    refine hsum_le.trans ?_
    have hpt_g : ∀ p : ℕ × ℕ, g_pair p ≤
        (if p.1 < 4 * q ∧ p.2 < 4 * q then D_f * Real.sqrt (1 + (q : ℝ) ^ D) / 2 else 0) +
        (if 4 * q ≤ p.1 then shellProb r p.1 * shellProb t p.2 else 0) +
        (if 4 * q ≤ p.2 then shellProb r p.1 * shellProb t p.2 else 0) +
        badMass p.1 * shellProb t p.2 := fun p => by
      dsimp only [g_pair]
      have hnn := mul_nonneg (shellProb_nonneg r p.1) (shellProb_nonneg t p.2)
      by_cases h1 : p.1 < 4 * q
      · by_cases h2 : p.2 < 4 * q
        · simp only [h1, h2, and_self, ↓reduceIte, show ¬ 4 * q ≤ p.1 by omega,
            show ¬ 4 * q ≤ p.2 by omega, add_zero]; linarith
        · simp only [h1, h2, and_false, ↓reduceIte, show ¬ 4 * q ≤ p.1 by omega,
            show 4 * q ≤ p.2 by omega, zero_add]; linarith
      · by_cases h2 : p.2 < 4 * q
        · simp only [h1, false_and, ↓reduceIte, show 4 * q ≤ p.1 by omega,
            show ¬ 4 * q ≤ p.2 by omega, zero_add, add_zero]; linarith
        · simp only [h1, false_and, ↓reduceIte, show 4 * q ≤ p.1 by omega,
            show 4 * q ≤ p.2 by omega, zero_add]; linarith
    calc ∑ p ∈ Finset.range M ×ˢ Finset.range M, g_pair p
        ≤ (∑ p ∈ Finset.range M ×ˢ Finset.range M,
            if p.1 < 4 * q ∧ p.2 < 4 * q then D_f * Real.sqrt (1 + (q : ℝ) ^ D) / 2 else 0) +
          (∑ p ∈ Finset.range M ×ˢ Finset.range M,
            if 4 * q ≤ p.1 then shellProb r p.1 * shellProb t p.2 else 0) +
          (∑ p ∈ Finset.range M ×ˢ Finset.range M,
            if 4 * q ≤ p.2 then shellProb r p.1 * shellProb t p.2 else 0) +
          (∑ p ∈ Finset.range M ×ˢ Finset.range M, badMass p.1 * shellProb t p.2) := by
          simp only [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun p _ => hpt_g p
      _ ≤ _ := by
          have ht1 : (∑ p ∈ Finset.range M ×ˢ Finset.range M,
              if p.1 < 4 * q ∧ p.2 < 4 * q then D_f * Real.sqrt (1 + (q : ℝ) ^ D) / 2 else 0) ≤
              ((4 * q + 1 : ℕ) : ℝ) ^ 2 * (D_f * Real.sqrt (1 + (q : ℝ) ^ D) / 2) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hsub : (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 < 4 * q ∧ p.2 < 4 * q) ⊆
                Finset.range (4 * q + 1) ×ˢ Finset.range (4 * q + 1) := by
              intro p hp
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
              omega
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_product, Finset.card_range, ← sq] at hcard
            exact_mod_cast hcard
          have ht2 : (∑ p ∈ Finset.range M ×ˢ Finset.range M,
              if 4 * q ≤ p.1 then shellProb r p.1 * shellProb t p.2 else 0) ≤ ((16 : ℝ) / 27) ^ q := by
            have hfac : (∑ p ∈ Finset.range M ×ˢ Finset.range M,
                if 4 * q ≤ p.1 then shellProb r p.1 * shellProb t p.2 else 0) =
                (∑ s₁ ∈ Finset.range M, if 4 * q ≤ s₁ then shellProb r s₁ else 0) *
                (∑ s₂ ∈ Finset.range M, shellProb t s₂) := by
              rw [Finset.sum_mul_sum, ← Finset.sum_product']
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
            rw [hfac]
            have hs1 : Summable (fun s₁ => if 4 * q ≤ s₁ then shellProb r s₁ else 0) :=
              (shellProb_summable r).of_nonneg_of_le
                (fun s₁ => by split_ifs <;> [exact shellProb_nonneg r s₁; exact le_rfl])
                (fun s₁ => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg r s₁])
            have ha := (hs1.sum_le_tsum (Finset.range M) (fun s₁ _ => by
              split_ifs <;> [exact shellProb_nonneg r s₁; exact le_rfl])).trans
              (shellProb_upper_tail_four hr_le_q)
            have hb : (∑ s₂ ∈ Finset.range M, shellProb t s₂) ≤ 1 := by
              rw [← shellProb_tsum_eq_one t]
              exact (shellProb_summable t).sum_le_tsum (Finset.range M) (fun _ _ => shellProb_nonneg t _)
            exact (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => shellProb_nonneg t _) (by positivity)).trans_eq (mul_one _)
          have ht3 : (∑ p ∈ Finset.range M ×ˢ Finset.range M,
              if 4 * q ≤ p.2 then shellProb r p.1 * shellProb t p.2 else 0) ≤ ((16 : ℝ) / 27) ^ q := by
            have hfac : (∑ p ∈ Finset.range M ×ˢ Finset.range M,
                if 4 * q ≤ p.2 then shellProb r p.1 * shellProb t p.2 else 0) =
                (∑ s₁ ∈ Finset.range M, shellProb r s₁) *
                (∑ s₂ ∈ Finset.range M, if 4 * q ≤ s₂ then shellProb t s₂ else 0) := by
              rw [Finset.sum_mul_sum, ← Finset.sum_product']
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
            rw [hfac]
            have hs2 : Summable (fun s₂ => if 4 * q ≤ s₂ then shellProb t s₂ else 0) :=
              (shellProb_summable t).of_nonneg_of_le
                (fun s₂ => by split_ifs <;> [exact shellProb_nonneg t s₂; exact le_rfl])
                (fun s₂ => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg t s₂])
            have ha : (∑ s₁ ∈ Finset.range M, shellProb r s₁) ≤ 1 := by
              rw [← shellProb_tsum_eq_one r]
              exact (shellProb_summable r).sum_le_tsum (Finset.range M) (fun _ _ => shellProb_nonneg r _)
            have hb := (hs2.sum_le_tsum (Finset.range M) (fun s₂ _ => by
              split_ifs <;> [exact shellProb_nonneg t s₂; exact le_rfl])).trans
              (shellProb_upper_tail_four (by dsimp only [t]; omega))
            exact (mul_le_mul ha hb (Finset.sum_nonneg fun s₂ _ => by
              split_ifs <;> [exact shellProb_nonneg t s₂; exact le_rfl]) (by norm_num)).trans_eq (one_mul _)
          have ht4 : (∑ p ∈ Finset.range M ×ˢ Finset.range M, badMass p.1 * shellProb t p.2) ≤
              ∑' s₁, badMass s₁ := by
            rw [Finset.sum_product, ← Finset.sum_mul_sum]
            have hbad_summ : Summable badMass :=
              (shellProb_summable r).of_nonneg_of_le hbad_nn hbad_le_shell
            have ha := hbad_summ.sum_le_tsum (Finset.range M) (fun _ _ => hbad_nn _)
            have hb : (∑ s₂ ∈ Finset.range M, shellProb t s₂) ≤ 1 := by
              rw [← shellProb_tsum_eq_one t]
              exact (shellProb_summable t).sum_le_tsum (Finset.range M) (fun _ _ => shellProb_nonneg t _)
            exact (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => shellProb_nonneg t _)
              (tsum_nonneg hbad_nn)).trans_eq (mul_one _)
          linarith
  have hlim := (hasSum_iff_tendsto_nat_of_nonneg
    (fun s => mul_nonneg (by norm_num) (fineTV_nonneg _ _ _)) _).mp
    (jointMixError_summable (N := N) (le_trans hmN hNq)).hasSum
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hpart_total)

/-- Elementary exponential-vs-polynomial helper: for `0 < ρ < 1`, `c > 0`, and `B : ℕ`,
there is `C > 0` with `∀ x ≥ 1, ρ^(c * x) ≤ C / x^B`. -/
theorem exp_decay_le_inv_pow {ρ c : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ρ ^ (c * x) ≤ C / x ^ B := by
  set α : ℝ := c * (-Real.log ρ)
  have hlog : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hα : 0 < α := mul_pos hc (neg_pos.mpr hlog)
  refine ⟨(Nat.factorial B : ℝ) / α ^ B, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hpow : ρ ^ (c * x) = (Real.exp (α * x))⁻¹ := by
    rw [Real.rpow_def_of_pos hρ0, ← Real.exp_neg]
    congr 1; dsimp only [α]; ring
  rw [hpow, le_div_iff₀ (pow_pos hx0 B), inv_mul_eq_div,
    div_le_div_iff₀ (Real.exp_pos _) (pow_pos hα B)]
  have hexp := Real.pow_div_factorial_le_exp (α * x) (by positivity) B
  have hmul := mul_le_mul_of_nonneg_right hexp (show (0 : ℝ) ≤ (Nat.factorial B : ℝ) by positivity)
  rw [div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero B), mul_pow] at hmul
  linarith

/-- **Lemma A1 (Joint Syracuse Mixing Beyond Word Length):**
for every `B : ℕ` and every `θ ∈ [0, 1)`, there exists `C > 0` such that for all `1 ≤ m ≤ N`
and `0 ≤ K ≤ N^θ`, `jointMixError (N + K) m N ≤ C / m^B`. -/
theorem joint_affine_sublinear_extra_precision (B : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m N K : ℕ), 1 ≤ m → m ≤ N → (K : ℝ) ≤ (N : ℝ) ^ θ →
      jointMixError (N + K) m N ≤ C / (m : ℝ) ^ B := by
  -- Step 1: Adjacent-digit bound at natural depth (`K = 0`): `𝒥_{k, k+1}^{(k+1)} ≤ C₁ / (k+1)^(B+2)`
  have hadj : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℕ, 1 ≤ k →
      jointMixError (k + 1) k (k + 1) ≤ C₁ / ((k + 1 : ℕ) : ℝ) ^ (B + 2) := by
    set D := B + 3
    set P := B + D + 5
    obtain ⟨R, hhs⟩ := joint_affine_high_scale_mixing P D
    obtain ⟨C_e1, hCe1, he1⟩ := exp_decay_le_inv_pow
      (ρ := (16 : ℝ) ^ 32 / ((15 : ℝ) ^ 15 * (17 : ℝ) ^ 17)) (c := 1 / 20)
      (by positivity) (by norm_num) (by norm_num) (B + 2)
    obtain ⟨C_e2, hCe2, he2⟩ := exp_decay_le_inv_pow
      (ρ := (16 : ℝ) / 27) (c := 1) (by norm_num) (by norm_num) (by norm_num) (B + 2)
    set C_big : ℝ := max (2 * (20 : ℝ) ^ (B + 2))
      (2 * (25 * ((30 * (R + 3) : ℕ) : ℝ) ^ P * (40 : ℝ) ^ P +
        ((16 / 15 : ℝ) ^ 2) * C_e1 + 3 * C_e2 + 1))
    refine ⟨C_big, by positivity, ?_⟩
    intro k hk
    set q := k + 1
    by_cases hq20 : q < 20
    · refine (jointMixError_le_two (by omega)).trans ?_
      rw [le_div_iff₀ (by positivity)]
      have hqle : (q : ℝ) ≤ 20 := by exact_mod_cast hq20.le
      calc 2 * (q : ℝ) ^ (B + 2) ≤ 2 * (20 : ℝ) ^ (B + 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg q) hqle _) (by norm_num)
        _ ≤ C_big := le_max_left _ _
    · push Not at hq20
      have hm9 : 9 * q ≤ 10 * k := by dsimp only [q]; omega
      have hbound := hhs q k q hq20 hm9 (by omega) le_rfl
      have hqpos : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
      -- Bound each of the 4 terms inside `2 * (...)`
      have hsub_ge : (q : ℝ) / 40 ≤ ((k - 17 * q / 20 + 1 : ℕ) : ℝ) := by
        have : q ≤ 40 * (k - 17 * q / 20 + 1) := by dsimp only [q]; omega
        have : (q : ℝ) ≤ 40 * ((k - 17 * q / 20 + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hsqrt : Real.sqrt (1 + (q : ℝ) ^ D) ≤ 2 * (q : ℝ) ^ D := by
        have h1 : 1 + (q : ℝ) ^ D ≤ (2 * (q : ℝ) ^ D) ^ 2 := by
          have hqD : (1 : ℝ) ≤ (q : ℝ) ^ D := one_le_pow₀ hqpos
          nlinarith
        exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
      have h4q : ((4 * q + 1 : ℕ) : ℝ) ^ 2 ≤ 25 * (q : ℝ) ^ 2 := by
        have : ((4 * q + 1 : ℕ) : ℝ) ≤ 5 * (q : ℝ) := by push_cast; linarith
        calc ((4 * q + 1 : ℕ) : ℝ) ^ 2 ≤ (5 * (q : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
          _ = 25 * (q : ℝ) ^ 2 := by ring
      have ht1 : ((4 * q + 1 : ℕ) : ℝ) ^ 2 *
          ((((30 * ((q - q) + R + 3) : ℕ) : ℝ) ^ P / ((k - 17 * q / 20 + 1 : ℕ) : ℝ) ^ P) *
            Real.sqrt (1 + (q : ℝ) ^ D) / 2) ≤
          (25 * ((30 * (R + 3) : ℕ) : ℝ) ^ P * (40 : ℝ) ^ P) / (q : ℝ) ^ (B + 2) := by
        rw [Nat.sub_self, zero_add]
        have hden : ((30 * (R + 3) : ℕ) : ℝ) ^ P / ((k - 17 * q / 20 + 1 : ℕ) : ℝ) ^ P ≤
            ((30 * (R + 3) : ℕ) : ℝ) ^ P * (40 : ℝ) ^ P / (q : ℝ) ^ P := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpow := pow_le_pow_left₀ (by positivity) hsub_ge P
          rw [div_pow] at hpow
          have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ ((30 * (R + 3) : ℕ) : ℝ) ^ P * (40 : ℝ) ^ P by positivity)
          have h40ne : (40 : ℝ) ^ P ≠ 0 := by positivity
          have hlhs : ((30 * (R + 3) : ℕ) : ℝ) ^ P * (40 : ℝ) ^ P * ((q : ℝ) ^ P / (40 : ℝ) ^ P) =
              ((30 * (R + 3) : ℕ) : ℝ) ^ P * (q : ℝ) ^ P := by field_simp
          linarith
        have hqP : (q : ℝ) ^ 2 * (q : ℝ) ^ D / (q : ℝ) ^ P ≤ 1 / (q : ℝ) ^ (B + 2) := by
          rw [← pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
          exact pow_le_pow_right₀ hqpos (by dsimp only [P, D]; omega)
        calc ((4 * q + 1 : ℕ) : ℝ) ^ 2 *
              ((((30 * (R + 3) : ℕ) : ℝ) ^ P / ((k - 17 * q / 20 + 1 : ℕ) : ℝ) ^ P) *
                Real.sqrt (1 + (q : ℝ) ^ D) / 2)
            ≤ (25 * (q : ℝ) ^ 2) *
              ((((30 * (R + 3) : ℕ) : ℝ) ^ P * (40 : ℝ) ^ P / (q : ℝ) ^ P) * (2 * (q : ℝ) ^ D) / 2) := by
              apply mul_le_mul h4q _ (by positivity) (by positivity)
              apply div_le_div_of_nonneg_right _ (by norm_num)
              exact mul_le_mul hden hsqrt (by positivity) (by positivity)
          _ = (25 * ((30 * (R + 3) : ℕ) : ℝ) ^ P * (40 : ℝ) ^ P) * ((q : ℝ) ^ 2 * (q : ℝ) ^ D / (q : ℝ) ^ P) := by ring
          _ ≤ (25 * ((30 * (R + 3) : ℕ) : ℝ) ^ P * (40 : ℝ) ^ P) * (1 / (q : ℝ) ^ (B + 2)) :=
              mul_le_mul_of_nonneg_left hqP (by positivity)
          _ = (25 * ((30 * (R + 3) : ℕ) : ℝ) ^ P * (40 : ℝ) ^ P) / (q : ℝ) ^ (B + 2) := by ring
      have ht2 : ((16 / 15 : ℝ) ^ 2) *
          (((16 : ℝ) ^ 32 / ((15 : ℝ) ^ 15 * (17 : ℝ) ^ 17)) ^ ((q : ℝ) / 20)) ≤
          (((16 / 15 : ℝ) ^ 2) * C_e1) / (q : ℝ) ^ (B + 2) := by
        have h := he1 q hqpos
        rw [show (1 / 20 : ℝ) * (q : ℝ) = (q : ℝ) / 20 by ring] at h
        calc _ ≤ ((16 / 15 : ℝ) ^ 2) * (C_e1 / (q : ℝ) ^ (B + 2)) :=
              mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by ring
      have ht3 : 3 * ((16 : ℝ) / 27) ^ q ≤ (3 * C_e2) / (q : ℝ) ^ (B + 2) := by
        have h := he2 q hqpos
        rw [one_mul, Real.rpow_natCast] at h
        calc _ ≤ 3 * (C_e2 / (q : ℝ) ^ (B + 2)) := mul_le_mul_of_nonneg_left h (by norm_num)
          _ = _ := by ring
      have ht4 : (q : ℝ) / (3 * (q : ℝ) ^ D) ≤ 1 / (q : ℝ) ^ (B + 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hpow : (q : ℝ) * (q : ℝ) ^ (B + 2) = (q : ℝ) ^ D := by
          dsimp only [D]; rw [← pow_succ']
        linarith [show (0 : ℝ) ≤ (q : ℝ) ^ D by positivity]
      refine hbound.trans ?_
      have hC_ge : 2 * (25 * ((30 * (R + 3) : ℕ) : ℝ) ^ P * (40 : ℝ) ^ P +
          ((16 / 15 : ℝ) ^ 2) * C_e1 + 3 * C_e2 + 1) ≤ C_big := le_max_right _ _
      calc 2 * (_ + _ + _ + _)
          ≤ 2 * (((25 * ((30 * (R + 3) : ℕ) : ℝ) ^ P * (40 : ℝ) ^ P) / (q : ℝ) ^ (B + 2)) +
              (((16 / 15 : ℝ) ^ 2) * C_e1) / (q : ℝ) ^ (B + 2) +
              (3 * C_e2) / (q : ℝ) ^ (B + 2) + 1 / (q : ℝ) ^ (B + 2)) := by linarith
        _ = (2 * (25 * ((30 * (R + 3) : ℕ) : ℝ) ^ P * (40 : ℝ) ^ P +
              ((16 / 15 : ℝ) ^ 2) * C_e1 + 3 * C_e2 + 1)) / (q : ℝ) ^ (B + 2) := by ring
        _ ≤ C_big / (q : ℝ) ^ (B + 2) := div_le_div_of_nonneg_right hC_ge (by positivity)
  -- Step 2: Telescope natural-depth `jointMixError N m N ≤ C₁ / m^B` for `1 ≤ m ≤ N`
  obtain ⟨C₁, hC₁, hadj_bd⟩ := hadj
  have hnat_mix : ∀ m N : ℕ, 1 ≤ m → m ≤ N → jointMixError N m N ≤ C₁ / (m : ℝ) ^ B := by
    intro m N hm hmN
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmN
    clear hmN
    have htele : jointMixError (m + d) m (m + d) ≤
        ∑ i ∈ Finset.range d, jointMixError (m + i + 1) (m + i) (m + i + 1) := by
      induction d with
      | zero =>
        simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty]
        unfold jointMixError
        have hzero : ∀ s : ℕ, 2 * fineTV m m (fun z => (jointLaw m m s z : ℂ)) = 0 := fun s => by
          rw [two_mul_fineTV_jointLaw_le (le_refl m) m s]
          have hcp : ∀ x : ZMod (3 ^ m), coarseProjLe (le_refl m) x = x := fun x => by
            rw [coarseProjLe_val_cast, ZMod.natCast_zmod_val]
          simp [hcp]
        simp [hzero]
      | succ d ih =>
        rw [Finset.sum_range_succ]
        have h1 := jointMixError_telescope (q := m + d + 1) (q₁ := m + d) (m := m) (N := m + d + 1)
          (by omega) (by omega)
        have h2 := jointMixError_tail_le (q := m + d) (m := m) (N := m + d + 1) (by omega) (by omega)
        change jointMixError (m + d + 1) m (m + d + 1) ≤ _
        linarith
    have hinv_sum : ∑ i ∈ Finset.range d, (1 : ℝ) / ((m + i + 1 : ℕ) : ℝ) ^ (B + 2) ≤ 1 / (m : ℝ) ^ B := by
      have hsum : ∀ d', ∑ i ∈ Finset.range d', (1 : ℝ) / ((m + i + 1 : ℕ) : ℝ) ^ (B + 2) ≤
          (1 / (m : ℝ) ^ B) * (1 / (m : ℝ) - 1 / ((m + d' : ℕ) : ℝ)) := by
        intro d'
        induction d' with
        | zero => simp
        | succ d' ih' =>
          rw [Finset.sum_range_succ]
          refine (add_le_add ih' le_rfl).trans ?_
          set t : ℝ := ((m + d' : ℕ) : ℝ)
          have hmR : (0 : ℝ) < m := by exact_mod_cast hm
          have ht : (m : ℝ) ≤ t := by dsimp only [t]; exact_mod_cast (show m ≤ m + d' by omega)
          have ht' : 0 < t := hmR.trans_le ht
          have hden : (m : ℝ) ^ B * (t * (t + 1)) ≤ (t + 1) ^ (B + 2) := by
            rw [pow_add, sq]
            exact mul_le_mul (pow_le_pow_left₀ hmR.le (by linarith) B)
              (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by positivity) (by positivity)
          have hrec := one_div_le_one_div_of_le (by positivity : 0 < (m : ℝ) ^ B * (t * (t + 1))) hden
          have heq : 1 / ((m : ℝ) ^ B * (t * (t + 1))) = 1 / (m : ℝ) ^ B * (1 / t - 1 / (t + 1)) := by
            field_simp; ring
          rw [heq] at hrec
          have hcast : ((m + (d' + 1) : ℕ) : ℝ) = t + 1 := by dsimp only [t]; push_cast; ring
          have hcast2 : ((m + d' + 1 : ℕ) : ℝ) = t + 1 := by dsimp only [t]; push_cast; ring
          rw [hcast, hcast2]; linarith
      refine (hsum d).trans ?_
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hsmall : 1 / (m : ℝ) - 1 / ((m + d : ℕ) : ℝ) ≤ 1 := by
        linarith [one_div_le_one_div_of_le zero_lt_one hm1, show 0 ≤ 1 / ((m + d : ℕ) : ℝ) by positivity]
      exact mul_le_of_le_one_right (by positivity) hsmall
    calc jointMixError (m + d) m (m + d)
        ≤ ∑ i ∈ Finset.range d, jointMixError (m + i + 1) (m + i) (m + i + 1) := htele
      _ ≤ ∑ i ∈ Finset.range d, C₁ * (1 / ((m + i + 1 : ℕ) : ℝ) ^ (B + 2)) :=
          Finset.sum_le_sum fun i _ => by
            rw [mul_one_div]; exact hadj_bd (m + i) (by omega)
      _ = C₁ * ∑ i ∈ Finset.range d, (1 : ℝ) / ((m + i + 1 : ℕ) : ℝ) ^ (B + 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ C₁ * (1 / (m : ℝ) ^ B) := mul_le_mul_of_nonneg_left hinv_sum hC₁.le
      _ = C₁ / (m : ℝ) ^ B := by ring
  -- Step 3: Extra-precision step `jointMixError (N + K) N N ≤ C₂ / N^B` for `K ≤ N^θ`
  have hstep_K : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (N K : ℕ), 1 ≤ N → (K : ℝ) ≤ (N : ℝ) ^ θ →
      jointMixError (N + K) N N ≤ C₂ / (N : ℝ) ^ B := by
    set D := B + 2
    set P := Nat.ceil (((B + D + 3 : ℕ) : ℝ) / (1 - θ)) + 1
    have hP_ge : ((B + D + 3 : ℕ) : ℝ) ≤ (P : ℝ) * (1 - θ) := by
      have h1 := Nat.le_ceil (((B + D + 3 : ℕ) : ℝ) / (1 - θ))
      have h1θ : 0 < 1 - θ := by linarith
      have h2 := (div_le_iff₀ h1θ).mp h1
      have hP_cast : (P : ℝ) = (Nat.ceil (((B + D + 3 : ℕ) : ℝ) / (1 - θ)) : ℝ) + 1 := by
        dsimp only [P]; push_cast; rfl
      rw [hP_cast]
      nlinarith
    obtain ⟨R, hhs⟩ := joint_affine_high_scale_mixing P D
    obtain ⟨C_e1, hCe1, he1⟩ := exp_decay_le_inv_pow
      (ρ := (16 : ℝ) ^ 32 / ((15 : ℝ) ^ 15 * (17 : ℝ) ^ 17)) (c := 1 / 20)
      (by positivity) (by norm_num) (by norm_num) B
    obtain ⟨C_e2, hCe2, he2⟩ := exp_decay_le_inv_pow
      (ρ := (16 : ℝ) / 27) (c := 1) (by norm_num) (by norm_num) (by norm_num) B
    set N₀ : ℕ := max 20 (Nat.ceil ((9 : ℝ) ^ (1 / (1 - θ))) + 1)
    set M_num : ℝ := 30 * (1 + (R + 3 : ℝ)) * 40
    set C₂ : ℝ := max (2 * (N₀ : ℝ) ^ B)
      (2 * (25 * M_num ^ P + ((16 / 15 : ℝ) ^ 2) * C_e1 + 3 * C_e2 + 1))
    refine ⟨C₂, by positivity, ?_⟩
    intro N K hN1 hKθ
    by_cases hN_small : N < N₀
    · refine (jointMixError_le_two (by omega)).trans ?_
      rw [le_div_iff₀ (by positivity)]
      have hNle : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN_small.le
      calc 2 * (N : ℝ) ^ B ≤ 2 * (N₀ : ℝ) ^ B :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N) hNle B) (by norm_num)
        _ ≤ C₂ := le_max_left _ _
    · push Not at hN_small
      have h1θ : 0 < 1 - θ := by linarith
      have hN20 : 20 ≤ N := le_trans (le_max_left _ _) hN_small
      have hN9 : (9 : ℝ) ^ (1 / (1 - θ)) ≤ (N : ℝ) := by
        have h1 : Nat.ceil ((9 : ℝ) ^ (1 / (1 - θ))) ≤ N :=
          le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hN_small)
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have h9K : 9 * K ≤ N := by
        have h1 : (9 : ℝ) ≤ (N : ℝ) ^ (1 - θ) := by
          have := Real.rpow_le_rpow (by positivity) hN9 h1θ.le
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel h1θ.ne', Real.rpow_one] at this
          exact this
        have h2 : (9 : ℝ) * (N : ℝ) ^ θ ≤ (N : ℝ) := by
          have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
          calc (9 : ℝ) * (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 - θ) * (N : ℝ) ^ θ :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (N : ℝ) ^ (1 - θ + θ) := (Real.rpow_add hNpos _ _).symm
            _ = (N : ℝ) := by rw [sub_add_cancel, Real.rpow_one]
        have h3 : (9 * K : ℝ) ≤ (N : ℝ) := by linarith
        exact_mod_cast h3
      set q := N + K
      have hq20 : 20 ≤ q := by omega
      have hm9 : 9 * q ≤ 10 * N := by dsimp only [q]; omega
      have hbound := hhs q N N hq20 hm9 le_rfl (by omega)
      have hNpos : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have hq_ge_N : (N : ℝ) ≤ q := by exact_mod_cast (show N ≤ q by omega)
      have hq_le_2N : (q : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show q ≤ 2 * N by omega)
      have hqpos : (1 : ℝ) ≤ q := le_trans hNpos hq_ge_N
      -- Bound `(30 * (K + R + 3) / (N - 17*q/20 + 1))^P`
      have hsub_ge : (q : ℝ) / 40 ≤ ((N - 17 * q / 20 + 1 : ℕ) : ℝ) := by
        have : q ≤ 40 * (N - 17 * q / 20 + 1) := by omega
        have : (q : ℝ) ≤ 40 * ((N - 17 * q / 20 + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hK_ub : ((30 * ((q - N) + R + 3) : ℕ) : ℝ) ≤ (30 * (1 + (R + 3 : ℝ))) * (q : ℝ) ^ θ := by
        have hqN_eq : q - N = K := by dsimp only [q]; omega
        rw [hqN_eq]
        have hqθ : (1 : ℝ) ≤ (q : ℝ) ^ θ := Real.one_le_rpow hqpos hθ0
        have hK_le : (K : ℝ) ≤ (q : ℝ) ^ θ :=
          hKθ.trans (Real.rpow_le_rpow (by positivity) hq_ge_N hθ0)
        push_cast
        nlinarith
      have hfrac_le : ((30 * ((q - N) + R + 3) : ℕ) : ℝ) / ((N - 17 * q / 20 + 1 : ℕ) : ℝ) ≤
          M_num * (q : ℝ) ^ (-(1 - θ)) := by
        rw [div_le_iff₀ (by positivity)]
        have hq_eq : (q : ℝ) ^ (-(1 - θ)) * (q : ℝ) = (q : ℝ) ^ θ := by
          have hq0 : (0 : ℝ) < q := by linarith
          calc (q : ℝ) ^ (-(1 - θ)) * (q : ℝ) = (q : ℝ) ^ (-(1 - θ)) * (q : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (q : ℝ) ^ (-(1 - θ) + 1) := (Real.rpow_add hq0 _ _).symm
            _ = (q : ℝ) ^ θ := by congr 1; ring
        calc ((30 * ((q - N) + R + 3) : ℕ) : ℝ)
            ≤ (30 * (1 + (R + 3 : ℝ))) * (q : ℝ) ^ θ := hK_ub
          _ = M_num * ((q : ℝ) ^ (-(1 - θ)) * ((q : ℝ) / 40)) := by
              dsimp only [M_num]
              calc (30 * (1 + (R + 3 : ℝ))) * (q : ℝ) ^ θ
                  = (30 * (1 + (R + 3 : ℝ))) * ((q : ℝ) ^ (-(1 - θ)) * (q : ℝ)) := by rw [hq_eq]
                _ = 30 * (1 + (R + 3 : ℝ)) * 40 * ((q : ℝ) ^ (-(1 - θ)) * ((q : ℝ) / 40)) := by ring
          _ ≤ M_num * ((q : ℝ) ^ (-(1 - θ)) * ((N - 17 * q / 20 + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_ge (by positivity)) (by dsimp only [M_num]; positivity)
          _ = M_num * (q : ℝ) ^ (-(1 - θ)) * ((N - 17 * q / 20 + 1 : ℕ) : ℝ) := by ring
      have hpow_le : (((30 * ((q - N) + R + 3) : ℕ) : ℝ) ^ P / ((N - 17 * q / 20 + 1 : ℕ) : ℝ) ^ P) ≤
          M_num ^ P / (q : ℝ) ^ (B + D + 3) := by
        rw [← div_pow]
        calc (((30 * ((q - N) + R + 3) : ℕ) : ℝ) / ((N - 17 * q / 20 + 1 : ℕ) : ℝ)) ^ P
            ≤ (M_num * (q : ℝ) ^ (-(1 - θ))) ^ P := pow_le_pow_left₀ (by positivity) hfrac_le P
          _ = M_num ^ P * ((q : ℝ) ^ (-(1 - θ))) ^ P := mul_pow _ _ _
          _ = M_num ^ P * (q : ℝ) ^ (-((P : ℝ) * (1 - θ))) := by
              congr 1
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              congr 1; ring
          _ ≤ M_num ^ P * (q : ℝ) ^ (-((B + D + 3 : ℕ) : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by dsimp only [M_num]; positivity)
              exact Real.rpow_le_rpow_of_exponent_le hqpos (neg_le_neg hP_ge)
          _ = M_num ^ P / (q : ℝ) ^ (B + D + 3) := by
              rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_eq_mul_inv]
      have hsqrt : Real.sqrt (1 + (q : ℝ) ^ D) ≤ 2 * (q : ℝ) ^ D := by
        have h1 : 1 + (q : ℝ) ^ D ≤ (2 * (q : ℝ) ^ D) ^ 2 := by
          have hqD : (1 : ℝ) ≤ (q : ℝ) ^ D := one_le_pow₀ hqpos
          nlinarith
        exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
      have h4q : ((4 * q + 1 : ℕ) : ℝ) ^ 2 ≤ 25 * (q : ℝ) ^ 2 := by
        have : ((4 * q + 1 : ℕ) : ℝ) ≤ 5 * (q : ℝ) := by push_cast; linarith
        calc ((4 * q + 1 : ℕ) : ℝ) ^ 2 ≤ (5 * (q : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
          _ = 25 * (q : ℝ) ^ 2 := by ring
      have ht1 : ((4 * q + 1 : ℕ) : ℝ) ^ 2 *
          ((((30 * ((q - N) + R + 3) : ℕ) : ℝ) ^ P / ((N - 17 * q / 20 + 1 : ℕ) : ℝ) ^ P) *
            Real.sqrt (1 + (q : ℝ) ^ D) / 2) ≤
          (25 * M_num ^ P) / (q : ℝ) ^ B := by
        have hqP : (q : ℝ) ^ 2 * (q : ℝ) ^ D / (q : ℝ) ^ (B + D + 3) ≤ 1 / (q : ℝ) ^ B := by
          rw [← pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
          exact pow_le_pow_right₀ hqpos (by omega)
        calc _ ≤ (25 * (q : ℝ) ^ 2) * ((M_num ^ P / (q : ℝ) ^ (B + D + 3)) * (2 * (q : ℝ) ^ D) / 2) := by
              apply mul_le_mul h4q _ (by positivity) (by positivity)
              apply div_le_div_of_nonneg_right _ (by norm_num)
              exact mul_le_mul hpow_le hsqrt (by positivity) (by positivity)
          _ = (25 * M_num ^ P) * ((q : ℝ) ^ 2 * (q : ℝ) ^ D / (q : ℝ) ^ (B + D + 3)) := by ring
          _ ≤ (25 * M_num ^ P) * (1 / (q : ℝ) ^ B) :=
              mul_le_mul_of_nonneg_left hqP (by dsimp only [M_num]; positivity)
          _ = (25 * M_num ^ P) / (q : ℝ) ^ B := by ring
      have ht2 : ((16 / 15 : ℝ) ^ 2) *
          (((16 : ℝ) ^ 32 / ((15 : ℝ) ^ 15 * (17 : ℝ) ^ 17)) ^ ((q : ℝ) / 20)) ≤
          (((16 / 15 : ℝ) ^ 2) * C_e1) / (q : ℝ) ^ B := by
        have h := he1 q hqpos
        rw [show (1 / 20 : ℝ) * (q : ℝ) = (q : ℝ) / 20 by ring] at h
        calc _ ≤ ((16 / 15 : ℝ) ^ 2) * (C_e1 / (q : ℝ) ^ B) := mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by ring
      have ht3 : 3 * ((16 : ℝ) / 27) ^ q ≤ (3 * C_e2) / (q : ℝ) ^ B := by
        have h := he2 q hqpos
        rw [one_mul, Real.rpow_natCast] at h
        calc _ ≤ 3 * (C_e2 / (q : ℝ) ^ B) := mul_le_mul_of_nonneg_left h (by norm_num)
          _ = _ := by ring
      have ht4 : (q : ℝ) / (3 * (q : ℝ) ^ D) ≤ 1 / (q : ℝ) ^ B := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hpow : (q : ℝ) * (q : ℝ) ^ B ≤ (q : ℝ) ^ D := by
          rw [← pow_succ']; exact pow_le_pow_right₀ hqpos (by dsimp only [D]; omega)
        linarith [show (0 : ℝ) ≤ (q : ℝ) ^ D by positivity]
      have hC_ge : 2 * (25 * M_num ^ P + ((16 / 15 : ℝ) ^ 2) * C_e1 + 3 * C_e2 + 1) ≤ C₂ := le_max_right _ _
      calc jointMixError q N N
          ≤ 2 * (((25 * M_num ^ P) / (q : ℝ) ^ B) +
              (((16 / 15 : ℝ) ^ 2) * C_e1) / (q : ℝ) ^ B +
              (3 * C_e2) / (q : ℝ) ^ B + 1 / (q : ℝ) ^ B) := by linarith
        _ = (2 * (25 * M_num ^ P + ((16 / 15 : ℝ) ^ 2) * C_e1 + 3 * C_e2 + 1)) / (q : ℝ) ^ B := by ring
        _ ≤ C₂ / (q : ℝ) ^ B := div_le_div_of_nonneg_right hC_ge (by positivity)
        _ ≤ C₂ / (N : ℝ) ^ B := div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (Nat.cast_nonneg N) hq_ge_N B)
  -- Step 4: Combine via telescoping `jointMixError (N + K) m N ≤ jointMixError (N + K) N N + jointMixError N m N`
  obtain ⟨C₂, hC₂, hstep_bd⟩ := hstep_K
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  intro m N K hm hmN hKθ
  have h1 := jointMixError_telescope (q := N + K) (q₁ := N) (m := m) (N := N) hmN (Nat.le_add_right N K)
  have h2 := hstep_bd N K (le_trans hm hmN) hKθ
  have h3 := hnat_mix m N hm hmN
  have hN_ge_m : C₂ / (N : ℝ) ^ B ≤ C₂ / (m : ℝ) ^ B :=
    div_le_div_of_nonneg_left hC₂.le (by positivity)
      (pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hmN) B)
  calc jointMixError (N + K) m N
      ≤ jointMixError (N + K) N N + jointMixError N m N := h1
    _ ≤ C₂ / (N : ℝ) ^ B + C₁ / (m : ℝ) ^ B := add_le_add h2 h3
    _ ≤ C₂ / (m : ℝ) ^ B + C₁ / (m : ℝ) ^ B := add_le_add hN_ge_m le_rfl
    _ = (C₁ + C₂) / (m : ℝ) ^ B := by ring

end LemmaA1JointMixing

/-! ## Section 3: Lemma A2 — Word Transport Operators & Arithmetic Smoothing Inequality -/

section LemmaA2Transport

/-- Normalized Haar average `⟨f⟩_q = 3^{-q} ∑_{z ∈ G_q} f(z)`. -/
noncomputable def haarMean (q : ℕ) (f : ZMod (3 ^ q) → ℝ) : ℝ :=
  (3 : ℝ) ^ (-(q : ℤ)) * ∑ z : ZMod (3 ^ q), f z

theorem haarMean_nonneg {q : ℕ} {f : ZMod (3 ^ q) → ℝ} (hf : ∀ z, 0 ≤ f z) :
    0 ≤ haarMean q f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => hf z)

theorem haarMean_const (q : ℕ) (c : ℝ) : haarMean q (fun _ => c) = c := by
  unfold haarMean
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, zpow_neg, zpow_natCast]
  push_cast
  have h3 : (3 : ℝ) ^ q ≠ 0 := by positivity
  field_simp

theorem haarMean_add (q : ℕ) (f g : ZMod (3 ^ q) → ℝ) :
    haarMean q (fun z => f z + g z) = haarMean q f + haarMean q g := by
  unfold haarMean; rw [Finset.sum_add_distrib, mul_add]

theorem haarMean_sub (q : ℕ) (f g : ZMod (3 ^ q) → ℝ) :
    haarMean q (fun z => f z - g z) = haarMean q f - haarMean q g := by
  unfold haarMean; rw [Finset.sum_sub_distrib, mul_sub]

theorem haarMean_mono {q : ℕ} {f g : ZMod (3 ^ q) → ℝ} (h : ∀ z, f z ≤ g z) :
    haarMean q f ≤ haarMean q g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => h z) (by positivity)

theorem haarMean_sum {ι : Type*} (S : Finset ι) (q : ℕ) (f : ι → ZMod (3 ^ q) → ℝ) :
    haarMean q (fun z => ∑ i ∈ S, f i z) = ∑ i ∈ S, haarMean q (f i) := by
  unfold haarMean
  rw [Finset.sum_comm, Finset.mul_sum]

/-- Real contraction weight `ω_w = 3^{|w|} 2^{-S(w)}` of a Syracuse word `w`. -/
noncomputable def wordWeight (w : List ℕ) : ℝ :=
  (3 : ℝ) ^ w.length * (1 / 2 : ℝ) ^ w.sum

theorem wordWeight_nonneg (w : List ℕ) : 0 ≤ wordWeight w := by
  unfold wordWeight; positivity

theorem wordWeight_pos (w : List ℕ) : 0 < wordWeight w := by
  unfold wordWeight; positivity

theorem wordWeight_append (u v : List ℕ) :
    wordWeight (u ++ v) = wordWeight u * wordWeight v := by
  unfold wordWeight
  rw [List.length_append, List.sum_append, pow_add, pow_add]
  ring

/-- Affine map `Φ_w : ZMod (3^q) → ZMod (3^(d+q))` attached to a word `w` of length `d`. -/
def wordAffine (d q : ℕ) (w : List ℕ) (z : ZMod (3 ^ q)) : ZMod (3 ^ (d + q)) :=
  backPoint (d + q) w +
    (3 : ZMod (3 ^ (d + q))) ^ d * ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ w.sum * (z.val : ZMod (3 ^ (d + q)))

theorem wordAffine_inj (d q : ℕ) (w : List ℕ) : Function.Injective (wordAffine d q w) := by
  intro z₁ z₂ heq
  unfold wordAffine at heq
  have h1 : (3 : ZMod (3 ^ (d + q))) ^ d * ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ w.sum * (z₁.val : ZMod (3 ^ (d + q))) =
      (3 : ZMod (3 ^ (d + q))) ^ d * ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ w.sum * (z₂.val : ZMod (3 ^ (d + q))) :=
    add_left_cancel heq
  have h2 := congrArg (fun x => (2 : ZMod (3 ^ (d + q))) ^ w.sum * x) h1
  have hcancel : (2 : ZMod (3 ^ (d + q))) ^ w.sum * ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ w.sum = 1 := by
    rw [← mul_pow, two_mul_inv_zmod_three_pow, one_pow]
  have h3 : (3 : ZMod (3 ^ (d + q))) ^ d * (z₁.val : ZMod (3 ^ (d + q))) =
      (3 : ZMod (3 ^ (d + q))) ^ d * (z₂.val : ZMod (3 ^ (d + q))) := by
    calc (3 : ZMod (3 ^ (d + q))) ^ d * (z₁.val : ZMod (3 ^ (d + q)))
        = (3 : ZMod (3 ^ (d + q))) ^ d * ((2 : ZMod (3 ^ (d + q))) ^ w.sum * ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ w.sum) * (z₁.val : ZMod (3 ^ (d + q))) := by
            rw [hcancel, mul_one]
      _ = (2 : ZMod (3 ^ (d + q))) ^ w.sum * ((3 : ZMod (3 ^ (d + q))) ^ d * ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ w.sum * (z₁.val : ZMod (3 ^ (d + q)))) := by ring
      _ = (2 : ZMod (3 ^ (d + q))) ^ w.sum * ((3 : ZMod (3 ^ (d + q))) ^ d * ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ w.sum * (z₂.val : ZMod (3 ^ (d + q)))) := h2
      _ = (3 : ZMod (3 ^ (d + q))) ^ d * ((2 : ZMod (3 ^ (d + q))) ^ w.sum * ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ w.sum) * (z₂.val : ZMod (3 ^ (d + q))) := by ring
      _ = (3 : ZMod (3 ^ (d + q))) ^ d * (z₂.val : ZMod (3 ^ (d + q))) := by rw [hcancel, mul_one]
  have hnat : ((3 ^ d * z₁.val : ℕ) : ZMod (3 ^ (d + q))) = ((3 ^ d * z₂.val : ℕ) : ZMod (3 ^ (d + q))) := by
    push_cast; exact h3
  have hmodeq : 3 ^ d * z₁.val ≡ 3 ^ d * z₂.val [MOD 3 ^ (d + q)] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hnat
  rw [pow_add] at hmodeq
  have hcancel_mod : z₁.val ≡ z₂.val [MOD 3 ^ q] :=
    Nat.ModEq.mul_left_cancel' (by positivity : 3 ^ d ≠ 0) hmodeq
  have hv1 : z₁.val < 3 ^ q := z₁.val_lt
  have hv2 : z₂.val < 3 ^ q := z₂.val_lt
  have hv_eq : z₁.val = z₂.val := by
    have := hcancel_mod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv2] at this
    exact this
  exact ZMod.val_injective (3 ^ q) hv_eq

theorem wordAffine_mod_three_ne_zero {d q : ℕ} (hd : 1 ≤ d) (w : List ℕ)
    (hw : w.length = d) (z : ZMod (3 ^ q)) :
    ¬ 3 ∣ (wordAffine d q w z).val := by
  cases w with
  | nil => simp at hw; omega
  | cons e w' =>
    unfold wordAffine
    rw [backPoint_cons]
    have hd1 : 1 ≤ d + q := by omega
    have hproj1 : coarseProjLe hd1 (wordAffine d q (e :: w') z) =
        ((2 : ZMod (3 ^ 1))⁻¹) ^ e := by
      unfold wordAffine
      rw [map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat, coarseProjLe_backPoint, backPoint_cons]
      have h3z : (3 : ZMod (3 ^ 1)) = 0 := by decide
      have h3d : (3 : ZMod (3 ^ 1)) ^ d = 0 := by rw [h3z, zero_pow (by omega)]
      rw [h3d, h3z]
      simp
    intro hdiv
    have hval0 : coarseProjLe hd1 (wordAffine d q (e :: w') z) = 0 := by
      rw [coarseProjLe_val_cast, pow_one, ZMod.natCast_eq_zero_iff]
      exact hdiv
    rw [hproj1] at hval0
    have hunit : IsUnit (((2 : ZMod (3 ^ 1))⁻¹) ^ e) := by
      have hu : IsUnit ((2 : ZMod (3 ^ 1))⁻¹) := isUnit_iff_exists_inv.mpr ⟨2,
        (mul_comm _ _).trans (two_mul_inv_zmod_three_pow 1)⟩
      exact hu.pow e
    rcases hunit.exists_right_inv with ⟨v, hv⟩
    rw [hval0, zero_mul] at hv
    exact (show (0 : ZMod (3 ^ 1)) ≠ 1 by decide) hv

/-- Exact word transport operator `(T_w f)(Φ_w(z)) = ω_w f(z)` (and `0` outside the image of `Φ_w`). -/
noncomputable def wordTransport (d q : ℕ) (w : List ℕ) (f : ZMod (3 ^ q) → ℝ)
    (x : ZMod (3 ^ (d + q))) : ℝ :=
  if h : ∃ z : ZMod (3 ^ q), wordAffine d q w z = x then wordWeight w * f h.choose else 0

theorem wordTransport_apply (d q : ℕ) (w : List ℕ) (f : ZMod (3 ^ q) → ℝ) (z : ZMod (3 ^ q)) :
    wordTransport d q w f (wordAffine d q w z) = wordWeight w * f z := by
  unfold wordTransport
  have hex : ∃ z' : ZMod (3 ^ q), wordAffine d q w z' = wordAffine d q w z := ⟨z, rfl⟩
  simp only [hex, ↓reduceDIte]
  congr 1
  exact congrArg f (wordAffine_inj d q w hex.choose_spec)

theorem wordTransport_nonneg {d q : ℕ} {w : List ℕ} {f : ZMod (3 ^ q) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (x : ZMod (3 ^ (d + q))) : 0 ≤ wordTransport d q w f x := by
  unfold wordTransport
  split_ifs with h
  · exact mul_nonneg (wordWeight_nonneg w) (hf h.choose)
  · exact le_rfl

theorem wordTransport_zero_of_dvd_three {d q : ℕ} (hd : 1 ≤ d) {w : List ℕ}
    (hw : w.length = d) (f : ZMod (3 ^ q) → ℝ) {x : ZMod (3 ^ (d + q))} (hx : 3 ∣ x.val) :
    wordTransport d q w f x = 0 := by
  unfold wordTransport
  have hneg : ¬ ∃ z : ZMod (3 ^ q), wordAffine d q w z = x := by
    rintro ⟨z, rfl⟩
    exact wordAffine_mod_three_ne_zero hd w hw z hx
  simp only [hneg, ↓reduceDIte]

theorem wordTransport_add (d q : ℕ) (w : List ℕ) (f g : ZMod (3 ^ q) → ℝ)
    (x : ZMod (3 ^ (d + q))) :
    wordTransport d q w (fun z => f z + g z) x = wordTransport d q w f x + wordTransport d q w g x := by
  unfold wordTransport
  split_ifs with h <;> ring

theorem wordTransport_sub (d q : ℕ) (w : List ℕ) (f g : ZMod (3 ^ q) → ℝ)
    (x : ZMod (3 ^ (d + q))) :
    wordTransport d q w (fun z => f z - g z) x = wordTransport d q w f x - wordTransport d q w g x := by
  unfold wordTransport
  split_ifs with h <;> ring

theorem wordTransport_sum {ι : Type*} (S : Finset ι) (d q : ℕ) (w : List ℕ)
    (f : ι → ZMod (3 ^ q) → ℝ) (x : ZMod (3 ^ (d + q))) :
    wordTransport d q w (fun z => ∑ i ∈ S, f i z) x = ∑ i ∈ S, wordTransport d q w (f i) x := by
  unfold wordTransport
  split_ifs with h
  · rw [Finset.mul_sum]
  · simp

/-- Exact Haar mean identity: `⟨T_w f⟩_{d+q} = 2^{-S(w)} ⟨f⟩_q` for `|w| = d`. -/
theorem wordTransport_mean {d q : ℕ} {w : List ℕ} (hw : w.length = d) (f : ZMod (3 ^ q) → ℝ) :
    haarMean (d + q) (wordTransport d q w f) = (1 / 2 : ℝ) ^ w.sum * haarMean q f := by
  unfold haarMean
  have hsum : ∑ x : ZMod (3 ^ (d + q)), wordTransport d q w f x =
      ∑ z : ZMod (3 ^ q), wordWeight w * f z := by
    have hsplit : ∑ x : ZMod (3 ^ (d + q)), wordTransport d q w f x =
        ∑ x ∈ Finset.univ.image (wordAffine d q w), wordTransport d q w f x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      unfold wordTransport
      have hneg : ¬ ∃ z : ZMod (3 ^ q), wordAffine d q w z = x := by
        rintro ⟨z, rfl⟩
        exact hx (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩)
      simp only [hneg, ↓reduceDIte]
    rw [hsplit, Finset.sum_image (fun a _ b _ h => wordAffine_inj d q w h)]
    refine Finset.sum_congr rfl fun z _ => wordTransport_apply d q w f z
  rw [hsum, ← Finset.mul_sum]
  unfold wordWeight
  rw [hw, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_add]
  have h3d : (3 : ℝ) ^ d ≠ 0 := by positivity
  have h3q : (3 : ℝ) ^ q ≠ 0 := by positivity
  field_simp

/-- Transport commutes with lifting to higher ternary precision. -/
theorem wordTransport_lift {d q q' : ℕ} (hqq' : q ≤ q') (w : List ℕ) (f : ZMod (3 ^ q) → ℝ)
    (x : ZMod (3 ^ (d + q'))) :
    wordTransport d q' w (fun z => f (coarseProjLe hqq' z)) x =
      wordTransport d q w f (coarseProjLe (by omega : d + q ≤ d + q') x) := by
  have hdq : d + q ≤ d + q' := by omega
  have haff_proj : ∀ z : ZMod (3 ^ q'),
      coarseProjLe hdq (wordAffine d q' w z) = wordAffine d q w (coarseProjLe hqq' z) := by
    intro z
    unfold wordAffine
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat, coarseProjLe_backPoint]
    have hinv : coarseProjLe hdq ((2 : ZMod (3 ^ (d + q')))⁻¹) = (2 : ZMod (3 ^ (d + q)))⁻¹ := by
      apply left_inv_eq_right_inv (a := (2 : ZMod (3 ^ (d + q))))
      · have h := congrArg (coarseProjLe hdq) (two_mul_inv_zmod_three_pow (d + q'))
        simpa only [map_mul, map_one, map_ofNat, mul_comm] using h
      · exact two_mul_inv_zmod_three_pow (d + q)
    rw [hinv]
    congr 1
    -- `3^d * (z.val : ZMod (3^(d+q))) = 3^d * ((coarseProjLe hqq' z).val : ZMod (3^(d+q)))`
    have hz_mod : (coarseProjLe hqq' z).val = z.val % 3 ^ q := by
      rw [coarseProjLe_val_cast hqq' z, ZMod.val_natCast]
    have hdiv := Nat.div_add_mod z.val (3 ^ q)
    rw [← hz_mod] at hdiv
    have hcast : (z.val : ZMod (3 ^ (d + q))) =
        (3 : ZMod (3 ^ (d + q))) ^ q * (z.val / 3 ^ q : ℕ) + ((coarseProjLe hqq' z).val : ZMod (3 ^ (d + q))) := by
      conv_lhs => rw [← hdiv]
      push_cast; ring
    have h3dq : (3 : ZMod (3 ^ (d + q))) ^ d * (3 : ZMod (3 ^ (d + q))) ^ q = 0 := by
      rw [← pow_add]
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ (d + q))
    rw [map_natCast, hcast]
    linear_combination ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ w.sum * (z.val / 3 ^ q : ℕ) * h3dq
  by_cases hx : ∃ z' : ZMod (3 ^ q'), wordAffine d q' w z' = x
  · rcases hx with ⟨z', rfl⟩
    rw [wordTransport_apply, haff_proj z', wordTransport_apply]
  · unfold wordTransport
    have hneg2 : ¬ ∃ z : ZMod (3 ^ q), wordAffine d q w z = coarseProjLe hdq x := by
      rintro ⟨z, hz⟩
      have hdiff_mod : 3 ^ (d + q) ∣ (x - wordAffine d q' w (z.val : ZMod (3 ^ q'))).val := by
        have h0 : coarseProjLe hdq (x - wordAffine d q' w (z.val : ZMod (3 ^ q'))) = 0 := by
          rw [map_sub, haff_proj]
          have hz_eq : coarseProjLe hqq' (z.val : ZMod (3 ^ q')) = z := by
            rw [map_natCast, ZMod.natCast_zmod_val]
          rw [hz_eq, hz, sub_self]
        rw [coarseProjLe_val_cast, ZMod.natCast_eq_zero_iff] at h0
        exact h0
      rcases hdiff_mod with ⟨c, hc⟩
      let z' : ZMod (3 ^ q') := (z.val : ZMod (3 ^ q')) +
        (3 : ZMod (3 ^ q')) ^ q * ((2 : ZMod (3 ^ q')) ^ w.sum * (c : ZMod (3 ^ q')))
      apply hx
      refine ⟨z', ?_⟩
      have hzx : x - wordAffine d q' w (z.val : ZMod (3 ^ q')) =
          (3 : ZMod (3 ^ (d + q'))) ^ (d + q) * (c : ZMod (3 ^ (d + q'))) := by
        rw [← ZMod.natCast_zmod_val (x - wordAffine d q' w (z.val : ZMod (3 ^ q'))), hc]
        push_cast; rfl
      have hz'_val : (z'.val : ZMod (3 ^ (d + q'))) * (3 : ZMod (3 ^ (d + q'))) ^ d =
          ((z.val : ZMod (3 ^ (d + q'))) +
            (3 : ZMod (3 ^ (d + q'))) ^ q * ((2 : ZMod (3 ^ (d + q'))) ^ w.sum * (c : ZMod (3 ^ (d + q'))))) *
          (3 : ZMod (3 ^ (d + q'))) ^ d := by
        have hmod : coarseProjLe (by omega : q' ≤ d + q')
            ((z'.val : ZMod (3 ^ (d + q'))) -
              ((z.val : ZMod (3 ^ (d + q'))) +
                (3 : ZMod (3 ^ (d + q'))) ^ q * ((2 : ZMod (3 ^ (d + q'))) ^ w.sum * (c : ZMod (3 ^ (d + q')))))) = 0 := by
          simp only [map_sub, map_add, map_mul, map_pow, map_natCast, map_ofNat, ZMod.natCast_zmod_val]
          dsimp only [z']; ring
        have hdvd : 3 ^ q' ∣ ((z'.val : ZMod (3 ^ (d + q'))) -
            ((z.val : ZMod (3 ^ (d + q'))) +
              (3 : ZMod (3 ^ (d + q'))) ^ q * ((2 : ZMod (3 ^ (d + q'))) ^ w.sum * (c : ZMod (3 ^ (d + q')))))).val := by
          rw [coarseProjLe_val_cast, ZMod.natCast_eq_zero_iff] at hmod; exact hmod
        rcases hdvd with ⟨k, hk⟩
        have hsub_eq : (z'.val : ZMod (3 ^ (d + q'))) -
            ((z.val : ZMod (3 ^ (d + q'))) +
              (3 : ZMod (3 ^ (d + q'))) ^ q * ((2 : ZMod (3 ^ (d + q'))) ^ w.sum * (c : ZMod (3 ^ (d + q'))))) =
            (3 : ZMod (3 ^ (d + q'))) ^ q' * (k : ZMod (3 ^ (d + q'))) := by
          rw [← ZMod.natCast_zmod_val (_ - _), hk]; push_cast; rfl
        have h3zero : (3 : ZMod (3 ^ (d + q'))) ^ q' * (3 : ZMod (3 ^ (d + q'))) ^ d = 0 := by
          rw [mul_comm, ← pow_add]
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ (d + q'))
        linear_combination (3 : ZMod (3 ^ (d + q'))) ^ d * hsub_eq + (k : ZMod (3 ^ (d + q'))) * h3zero
      have hcancel : ((2 : ZMod (3 ^ (d + q')))⁻¹) ^ w.sum * (2 : ZMod (3 ^ (d + q'))) ^ w.sum = 1 := by
        rw [← mul_pow, mul_comm, two_mul_inv_zmod_three_pow, one_pow]
      unfold wordAffine at hzx ⊢
      have h3z : (z.val : ZMod (3 ^ q')).val = z.val := ZMod.val_natCast_of_lt (lt_of_lt_of_le z.val_lt (Nat.pow_le_pow_right (by decide) hqq'))
      rw [h3z] at hzx
      have hpow_dq : (3 : ZMod (3 ^ (d + q'))) ^ (d + q) = (3 : ZMod (3 ^ (d + q'))) ^ d * (3 : ZMod (3 ^ (d + q'))) ^ q := pow_add _ _ _
      rw [hpow_dq] at hzx
      linear_combination -hzx + ((2 : ZMod (3 ^ (d + q')))⁻¹) ^ w.sum * hz'_val +
        (3 : ZMod (3 ^ (d + q'))) ^ d * (3 : ZMod (3 ^ (d + q'))) ^ q * (c : ZMod (3 ^ (d + q'))) * hcancel
    simp only [hx, hneg2, ↓reduceDIte]

/-- Exact composition of word transport operators: `T_{u ++ v} = T_u ∘ T_v`. -/
theorem wordTransport_comp {d₁ d₂ q : ℕ} {u v : List ℕ}
    (hu : u.length = d₁) (_hv : v.length = d₂) (f : ZMod (3 ^ q) → ℝ)
    (x : ZMod (3 ^ (d₁ + d₂ + q))) :
    wordTransport (d₁ + d₂) q (u ++ v) f x =
      wordTransport d₁ (d₂ + q) u (wordTransport d₂ q v f)
        (coarseProjLe (by omega : d₁ + (d₂ + q) ≤ d₁ + d₂ + q) x) := by
  have hle1 : d₁ + (d₂ + q) ≤ d₁ + d₂ + q := by omega
  have hle2 : d₁ + d₂ + q ≤ d₁ + (d₂ + q) := by omega
  have hinv12 : ∀ y : ZMod (3 ^ (d₁ + d₂ + q)), coarseProjLe hle2 (coarseProjLe hle1 y) = y := fun y => by
    rw [coarseProjLe_comp, coarseProjLe_val_cast, ZMod.natCast_zmod_val]
  have hinv21 : ∀ y : ZMod (3 ^ (d₁ + (d₂ + q))), coarseProjLe hle1 (coarseProjLe hle2 y) = y := fun y => by
    rw [coarseProjLe_comp, coarseProjLe_val_cast, ZMod.natCast_zmod_val]
  -- Check `coarseProjLe hle1 (wordAffine (d₁ + d₂) q (u ++ v) z) = wordAffine d₁ (d₂ + q) u (wordAffine d₂ q v z)`
  have haff_comp : ∀ z : ZMod (3 ^ q),
      coarseProjLe hle1 (wordAffine (d₁ + d₂) q (u ++ v) z) =
        wordAffine d₁ (d₂ + q) u (wordAffine d₂ q v z) := by
    intro z
    unfold wordAffine
    rw [backPoint_append, hu, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      map_pow, map_pow, map_pow, map_pow, map_ofNat, map_natCast,
      coarseProjLe_backPoint, coarseProjLe_backPoint]
    have hinv_proj : coarseProjLe hle1 ((2 : ZMod (3 ^ (d₁ + d₂ + q)))⁻¹) =
        (2 : ZMod (3 ^ (d₁ + (d₂ + q))))⁻¹ := by
      apply left_inv_eq_right_inv (a := (2 : ZMod (3 ^ (d₁ + (d₂ + q)))))
      · have h := congrArg (coarseProjLe hle1) (two_mul_inv_zmod_three_pow (d₁ + d₂ + q))
        simpa only [map_mul, map_one, map_ofNat, mul_comm] using h
      · exact two_mul_inv_zmod_three_pow (d₁ + (d₂ + q))
    rw [hinv_proj, List.sum_append,
      pow_add (3 : ZMod (3 ^ (d₁ + (d₂ + q)))) d₁ d₂,
      pow_add ((2 : ZMod (3 ^ (d₁ + (d₂ + q))))⁻¹) u.sum v.sum]
    -- Show `3^{d₁} * ((wordAffine d₂ q v z).val : ZMod (3^(d₁+(d₂+q)))) = 3^{d₁} * (backPoint ... + ...)`
    have hlift : (3 : ZMod (3 ^ (d₁ + (d₂ + q)))) ^ d₁ *
        (((backPoint (d₂ + q) v + (3 : ZMod (3 ^ (d₂ + q))) ^ d₂ * ((2 : ZMod (3 ^ (d₂ + q)))⁻¹) ^ v.sum *
          (z.val : ZMod (3 ^ (d₂ + q)))).val : ℕ) : ZMod (3 ^ (d₁ + (d₂ + q)))) =
        (3 : ZMod (3 ^ (d₁ + (d₂ + q)))) ^ d₁ *
          (backPoint (d₁ + (d₂ + q)) v +
            (3 : ZMod (3 ^ (d₁ + (d₂ + q)))) ^ d₂ * ((2 : ZMod (3 ^ (d₁ + (d₂ + q))))⁻¹) ^ v.sum *
              (z.val : ZMod (3 ^ (d₁ + (d₂ + q))))) := by
      set lhs_el : ZMod (3 ^ (d₁ + (d₂ + q))) :=
        (((backPoint (d₂ + q) v + (3 : ZMod (3 ^ (d₂ + q))) ^ d₂ * ((2 : ZMod (3 ^ (d₂ + q)))⁻¹) ^ v.sum *
          (z.val : ZMod (3 ^ (d₂ + q)))).val : ℕ) : ZMod (3 ^ (d₁ + (d₂ + q))))
      set rhs_el : ZMod (3 ^ (d₁ + (d₂ + q))) :=
        backPoint (d₁ + (d₂ + q)) v +
          (3 : ZMod (3 ^ (d₁ + (d₂ + q)))) ^ d₂ * ((2 : ZMod (3 ^ (d₁ + (d₂ + q))))⁻¹) ^ v.sum *
            (z.val : ZMod (3 ^ (d₁ + (d₂ + q))))
      have hproj_eq : coarseProjLe (by omega : d₂ + q ≤ d₁ + (d₂ + q)) (lhs_el - rhs_el) = 0 := by
        dsimp only [lhs_el, rhs_el]
        rw [map_sub, map_natCast, ZMod.natCast_zmod_val, map_add, map_mul, map_mul,
          map_pow, map_pow, map_ofNat, map_natCast, coarseProjLe_backPoint]
        have hi : coarseProjLe (by omega : d₂ + q ≤ d₁ + (d₂ + q)) ((2 : ZMod (3 ^ (d₁ + (d₂ + q))))⁻¹) =
            (2 : ZMod (3 ^ (d₂ + q)))⁻¹ := by
          apply left_inv_eq_right_inv (a := (2 : ZMod (3 ^ (d₂ + q))))
          · have h := congrArg (coarseProjLe (by omega : d₂ + q ≤ d₁ + (d₂ + q)))
              (two_mul_inv_zmod_three_pow (d₁ + (d₂ + q)))
            simpa only [map_mul, map_one, map_ofNat, mul_comm] using h
          · exact two_mul_inv_zmod_three_pow (d₂ + q)
        rw [hi, sub_self]
      have hdvd : 3 ^ (d₂ + q) ∣ (lhs_el - rhs_el).val := by
        rw [coarseProjLe_val_cast, ZMod.natCast_eq_zero_iff] at hproj_eq; exact hproj_eq
      rcases hdvd with ⟨k, hk⟩
      have hsub : lhs_el - rhs_el = (3 : ZMod (3 ^ (d₁ + (d₂ + q)))) ^ (d₂ + q) * (k : ZMod (3 ^ (d₁ + (d₂ + q)))) := by
        rw [← ZMod.natCast_zmod_val (lhs_el - rhs_el), hk]; push_cast; rfl
      have hzero : (3 : ZMod (3 ^ (d₁ + (d₂ + q)))) ^ d₁ * (3 : ZMod (3 ^ (d₁ + (d₂ + q)))) ^ (d₂ + q) = 0 := by
        rw [← pow_add]
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ (d₁ + (d₂ + q)))
      linear_combination (3 : ZMod (3 ^ (d₁ + (d₂ + q)))) ^ d₁ * hsub + (k : ZMod (3 ^ (d₁ + (d₂ + q)))) * hzero
    calc backPoint (d₁ + (d₂ + q)) u +
          (3 : ZMod (3 ^ (d₁ + (d₂ + q)))) ^ d₁ * ((2 : ZMod (3 ^ (d₁ + (d₂ + q))))⁻¹) ^ u.sum *
            backPoint (d₁ + (d₂ + q)) v +
          (3 : ZMod (3 ^ (d₁ + (d₂ + q)))) ^ d₁ * (3 : ZMod (3 ^ (d₁ + (d₂ + q)))) ^ d₂ *
            (((2 : ZMod (3 ^ (d₁ + (d₂ + q))))⁻¹) ^ u.sum * ((2 : ZMod (3 ^ (d₁ + (d₂ + q))))⁻¹) ^ v.sum) *
            (z.val : ZMod (3 ^ (d₁ + (d₂ + q))))
        = backPoint (d₁ + (d₂ + q)) u +
          ((2 : ZMod (3 ^ (d₁ + (d₂ + q))))⁻¹) ^ u.sum *
            ((3 : ZMod (3 ^ (d₁ + (d₂ + q)))) ^ d₁ *
              (backPoint (d₁ + (d₂ + q)) v +
                (3 : ZMod (3 ^ (d₁ + (d₂ + q)))) ^ d₂ * ((2 : ZMod (3 ^ (d₁ + (d₂ + q))))⁻¹) ^ v.sum *
                  (z.val : ZMod (3 ^ (d₁ + (d₂ + q)))))) := by ring
      _ = backPoint (d₁ + (d₂ + q)) u +
          ((2 : ZMod (3 ^ (d₁ + (d₂ + q))))⁻¹) ^ u.sum *
            ((3 : ZMod (3 ^ (d₁ + (d₂ + q)))) ^ d₁ *
              (((backPoint (d₂ + q) v + (3 : ZMod (3 ^ (d₂ + q))) ^ d₂ * ((2 : ZMod (3 ^ (d₂ + q)))⁻¹) ^ v.sum *
                (z.val : ZMod (3 ^ (d₂ + q)))).val : ℕ) : ZMod (3 ^ (d₁ + (d₂ + q))))) := by rw [← hlift]
      _ = _ := by ring
  by_cases hx : ∃ z : ZMod (3 ^ q), wordAffine (d₁ + d₂) q (u ++ v) z = x
  · rcases hx with ⟨z, rfl⟩
    rw [wordTransport_apply, haff_comp z, wordTransport_apply, wordTransport_apply,
      wordWeight_append, mul_assoc]
  · unfold wordTransport
    simp only [hx, ↓reduceDIte]
    by_cases hy : ∃ y : ZMod (3 ^ (d₂ + q)), wordAffine d₁ (d₂ + q) u y = coarseProjLe hle1 x
    · simp only [hy, ↓reduceDIte]
      have hnz : ¬ ∃ z : ZMod (3 ^ q), wordAffine d₂ q v z = hy.choose := by
        rintro ⟨z, hz⟩
        apply hx; refine ⟨z, ?_⟩
        have h1 : coarseProjLe hle1 (wordAffine (d₁ + d₂) q (u ++ v) z) = coarseProjLe hle1 x := by
          rw [haff_comp z, hz, hy.choose_spec]
        have h2 := congrArg (coarseProjLe hle2) h1
        rw [hinv12, hinv12] at h2
        exact h2
      simp only [hnz, ↓reduceDIte, mul_zero]
    · simp only [hy, ↓reduceDIte]

/-- Scaled joint density `R_q^{t, s}(z) = 3^q Pr(β_t ≡ z mod 3^q, S_t = s)`. -/
noncomputable def jointDensity (q t s : ℕ) (z : ZMod (3 ^ q)) : ℝ :=
  (3 : ℝ) ^ q * jointLaw q t s z

theorem jointDensity_nonneg (q t s : ℕ) (z : ZMod (3 ^ q)) : 0 ≤ jointDensity q t s z :=
  mul_nonneg (by positivity) (jointLaw_nonneg q t s z)

theorem jointDensity_mean (q t s : ℕ) : haarMean q (jointDensity q t s) = shellProb t s := by
  unfold haarMean jointDensity
  rw [← Finset.mul_sum, ← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity),
    one_mul, jointLaw_sum]

/-- Exact expansion of `R_{d+q}^{d+t, s}` into word transports of `R_q^{t, s - s₁}`. -/
theorem jointDensity_expand (d q t s : ℕ) (x : ZMod (3 ^ (d + q))) :
    jointDensity (d + q) (d + t) s x =
      ∑ s₁ ∈ Finset.range (s + 1), ∑ w ∈ wordShell d s₁,
        wordTransport d q w (jointDensity q t (s - s₁)) x := by
  have hLHS : (jointDensity (d + q) (d + t) s x : ℂ) =
      (3 : ℂ) ^ (d + q) * ∑ w ∈ wordShell (d + t) s, (1 / 2 : ℂ) ^ s * (if backPoint (d + q) w = x then 1 else 0) := by
    unfold jointDensity
    have ht := jointLaw_test_complex (d + q) (d + t) s (fun z => if z = x then 1 else 0)
    have ht' : (jointLaw (d + q) (d + t) s x : ℂ) =
        ∑ w ∈ wordShell (d + t) s, (1 / 2 : ℂ) ^ s * (if backPoint (d + q) w = x then 1 else 0) := by
      simpa [Finset.sum_ite_eq'] using ht
    push_cast; rw [ht']
  have hRHS : (∑ s₁ ∈ Finset.range (s + 1), ∑ w ∈ wordShell d s₁,
      (wordTransport d q w (jointDensity q t (s - s₁)) x : ℂ)) =
      (3 : ℂ) ^ (d + q) * ∑ w ∈ wordShell (d + t) s, (1 / 2 : ℂ) ^ s * (if backPoint (d + q) w = x then 1 else 0) := by
    rw [wordShell_sum_append, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
    have hs₁le : s₁ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hulen : u.length = d := (mem_wordShell.mp hu).1
    have husum : u.sum = s₁ := (mem_wordShell.mp hu).2.2
    have hpow2 : (1 / 2 : ℂ) ^ s = (1 / 2 : ℂ) ^ s₁ * (1 / 2 : ℂ) ^ (s - s₁) := by
      rw [← pow_add, Nat.add_sub_of_le hs₁le]
    have hbp : ∀ v : List ℕ, backPoint (d + q) (u ++ v) = wordAffine d q u (backPoint q v) := by
      intro v
      rw [backPoint_append, hulen, husum]
      unfold wordAffine
      rw [husum]
      congr 1
      -- `3^d * (backPoint (d+q) v) = 3^d * ((backPoint q v).val : ZMod (3^(d+q)))`
      have hproj : coarseProjLe (by omega : q ≤ d + q) (backPoint (d + q) v - ((backPoint q v).val : ZMod (3 ^ (d + q)))) = 0 := by
        rw [map_sub, coarseProjLe_backPoint, map_natCast, ZMod.natCast_zmod_val, sub_self]
      have hdvd : 3 ^ q ∣ (backPoint (d + q) v - ((backPoint q v).val : ZMod (3 ^ (d + q)))).val := by
        rw [coarseProjLe_val_cast, ZMod.natCast_eq_zero_iff] at hproj; exact hproj
      rcases hdvd with ⟨k, hk⟩
      have hsub : backPoint (d + q) v - ((backPoint q v).val : ZMod (3 ^ (d + q))) =
          (3 : ZMod (3 ^ (d + q))) ^ q * (k : ZMod (3 ^ (d + q))) := by
        rw [← ZMod.natCast_zmod_val (_ - _), hk]; push_cast; rfl
      have h3zero : (3 : ZMod (3 ^ (d + q))) ^ d * (3 : ZMod (3 ^ (d + q))) ^ q = 0 := by
        rw [← pow_add]
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ (d + q))
      linear_combination (3 : ZMod (3 ^ (d + q))) ^ d * ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ s₁ * hsub +
        ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ s₁ * (k : ZMod (3 ^ (d + q))) * h3zero
    simp_rw [hbp]
    by_cases h : ∃ z : ZMod (3 ^ q), wordAffine d q u z = x
    · rcases h with ⟨z, hz⟩
      rw [← hz, wordTransport_apply]
      have hiff : ∀ v : List ℕ, (wordAffine d q u (backPoint q v) = wordAffine d q u z) ↔ (backPoint q v = z) :=
        fun v => ⟨fun h => wordAffine_inj d q u h, fun h => congrArg _ h⟩
      simp_rw [hiff]
      have ht := jointLaw_test_complex q t (s - s₁) (fun y => if y = z then 1 else 0)
      have ht' : (jointLaw q t (s - s₁) z : ℂ) =
          ∑ v ∈ wordShell t (s - s₁), (1 / 2 : ℂ) ^ (s - s₁) * (if backPoint q v = z then 1 else 0) := by
        simpa [Finset.sum_ite_eq'] using ht
      unfold wordWeight jointDensity
      rw [hulen, husum]
      push_cast
      rw [ht', Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pow_add, hpow2]; ring
    · unfold wordTransport
      simp only [h, ↓reduceDIte, Complex.ofReal_zero]
      have hnone : ∀ v : List ℕ, wordAffine d q u (backPoint q v) ≠ x := fun v hv => h ⟨backPoint q v, hv⟩
      simp [hnone]
  apply Complex.ofReal_injective
  rw [hLHS, ← hRHS]
  push_cast; rfl

/-- **Lemma A2 (Arithmetic Smoothing Inequality):**
for any finite family `Γ` of length-`d` positive Syracuse words with `β_w ≤ F` and `ω_w ≤ Ω`,
and any clock-indexed family `f_u : ZMod (3^q) → ℝ`,
`‖∑_{w ∈ Γ} T_w f_{S(w)}‖_∞ ≤ (F + 3^q Ω) ∑_u ⟨|f_u|⟩_q`. -/
theorem grouped_transport_sup_bound (d q : ℕ) (Γ : Finset (List ℕ))
    (hΓ_len : ∀ w ∈ Γ, w.length = d)
    (hΓ_pos : ∀ w ∈ Γ, ∀ e ∈ w, 1 ≤ e)
    {F Ω : ℝ} (hF : 0 ≤ F) (_hΩ : 0 ≤ Ω)
    (hΓ_off : ∀ w ∈ Γ, realBackOffset w ≤ F)
    (hΓ_wt : ∀ w ∈ Γ, wordWeight w ≤ Ω)
    (f : ℕ → ZMod (3 ^ q) → ℝ) (x : ZMod (3 ^ (d + q))) :
    |∑ w ∈ Γ, wordTransport d q w (f w.sum) x| ≤
      (F + (3 : ℝ) ^ q * Ω) * ∑ u ∈ Γ.image List.sum, haarMean q (fun z => |f u z|) := by
  -- Group `Γ` by `u = w.sum`
  rw [← Finset.sum_fiberwise_of_maps_to (t := Γ.image List.sum) (g := List.sum)
    (fun w hw => Finset.mem_image_of_mem List.sum hw)]
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
  set Γu := Γ.filter (fun w => w.sum = u)
  -- For fixed `u`, bound `|∑_{w ∈ Γu} wordTransport d q w (f u) x|`
  have hsum_u : ∑ w ∈ Γu, wordTransport d q w (f w.sum) x =
      ∑ w ∈ Γu, wordTransport d q w (f u) x :=
    Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
  rw [hsum_u]
  -- Each `w ∈ Γu` with `wordAffine d q w z = x` contributes `ω_w * f u z` with `ω_w = 3^d / 2^u`
  set ωu : ℝ := (3 : ℝ) ^ d * (1 / 2 : ℝ) ^ u
  have hωu_pos : 0 < ωu := by dsimp only [ωu]; positivity
  -- Split active `w ∈ Γu` by their unique preimage `z ∈ ZMod (3^q)`
  let fiber (z : ZMod (3 ^ q)) : Finset (List ℕ) :=
    Γu.filter (fun w => wordAffine d q w z = x)
  have hreorg : |∑ w ∈ Γu, wordTransport d q w (f u) x| ≤
      ∑ z : ZMod (3 ^ q), ωu * |f u z| * ((fiber z).card : ℝ) := by
    have hpt : ∀ w ∈ Γu, |wordTransport d q w (f u) x| =
        ∑ z : ZMod (3 ^ q), if wordAffine d q w z = x then ωu * |f u z| else 0 := by
      intro w hw
      have hwΓ : w ∈ Γ := (Finset.mem_filter.mp hw).1
      have hwlen : w.length = d := hΓ_len w hwΓ
      have hwsum : w.sum = u := (Finset.mem_filter.mp hw).2
      have hwwt : wordWeight w = ωu := by unfold wordWeight; rw [hwlen, hwsum]
      unfold wordTransport
      split_ifs with h
      · rw [hwwt, abs_mul, abs_of_pos hωu_pos]
        have hsum1 : ∑ z : ZMod (3 ^ q), (if wordAffine d q w z = x then ωu * |f u z| else 0) =
            if wordAffine d q w h.choose = x then ωu * |f u h.choose| else 0 := by
          refine Finset.sum_eq_single h.choose ?_ ?_
          · intro z _ hne
            have hnz : wordAffine d q w z ≠ x := fun hzx =>
              hne (wordAffine_inj d q w (hzx.trans h.choose_spec.symm))
            simp [hnz]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [hsum1]; simp [h.choose_spec]
      · rw [abs_zero]
        symm
        refine Finset.sum_eq_zero fun z _ => ?_
        have hnz : wordAffine d q w z ≠ x := fun hz => h ⟨z, hz⟩
        simp [hnz]
    calc |∑ w ∈ Γu, wordTransport d q w (f u) x|
        ≤ ∑ w ∈ Γu, |wordTransport d q w (f u) x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ w ∈ Γu, ∑ z : ZMod (3 ^ q), if wordAffine d q w z = x then ωu * |f u z| else 0 :=
          Finset.sum_congr rfl hpt
      _ = ∑ z : ZMod (3 ^ q), ∑ w ∈ Γu, if wordAffine d q w z = x then ωu * |f u z| else 0 :=
          Finset.sum_comm
      _ = ∑ z : ZMod (3 ^ q), ωu * |f u z| * ((fiber z).card : ℝ) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Key arithmetic multiplicity bound: `(fiber z).card ≤ 1 + F / (ωu * 3^q)`!
  have hfiber_card : ∀ z : ZMod (3 ^ q), ((fiber z).card : ℝ) ≤ 1 + F / (ωu * (3 : ℝ) ^ q) := by
    intro z
    by_cases hfe : (fiber z).card = 0
    · rw [hfe, Nat.cast_zero]; positivity
    · -- Map `w ∈ fiber z` injectively to integer `Z_w = (2^u * x.val - backOffset w) / 3^d : ℤ`
      let Z : List ℕ → ℤ := fun w => ((2 : ℤ) ^ u * (x.val : ℤ) - (backOffset w : ℤ)) / (3 : ℤ) ^ d
      have hZ_exact : ∀ w ∈ fiber z, (3 : ℤ) ^ d * Z w = (2 : ℤ) ^ u * (x.val : ℤ) - (backOffset w : ℤ) := by
        intro w hw
        have hwΓu : w ∈ Γu := (Finset.mem_filter.mp hw).1
        have hwsum : w.sum = u := (Finset.mem_filter.mp hwΓu).2
        have haff : wordAffine d q w z = x := (Finset.mem_filter.mp hw).2
        -- Multiply `haff` by `2^u` in `ZMod (3^(d+q))`
        have hmul := congrArg (fun y : ZMod (3 ^ (d + q)) => (2 : ZMod (3 ^ (d + q))) ^ u * y) haff
        unfold wordAffine at hmul
        rw [hwsum, mul_add, ← hwsum, two_pow_mul_backPoint, hwsum] at hmul
        have hcancel : (2 : ZMod (3 ^ (d + q))) ^ u * ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ u = 1 := by
          rw [← mul_pow, two_mul_inv_zmod_three_pow, one_pow]
        have hmod : ((backOffset w : ℤ) + (3 : ℤ) ^ d * (z.val : ℤ) : ZMod (3 ^ (d + q))) =
            ((2 : ℤ) ^ u * (x.val : ℤ) : ZMod (3 ^ (d + q))) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          calc (backOffset w : ZMod (3 ^ (d + q))) + (3 : ZMod (3 ^ (d + q))) ^ d * (z.val : ZMod (3 ^ (d + q)))
              = (backOffset w : ZMod (3 ^ (d + q))) +
                (3 : ZMod (3 ^ (d + q))) ^ d * ((2 : ZMod (3 ^ (d + q))) ^ u * ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ u) * (z.val : ZMod (3 ^ (d + q))) := by
                  rw [hcancel, mul_one]
            _ = (backOffset w : ZMod (3 ^ (d + q))) +
                (2 : ZMod (3 ^ (d + q))) ^ u * ((3 : ZMod (3 ^ (d + q))) ^ d * ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ u * (z.val : ZMod (3 ^ (d + q)))) := by ring
            _ = (2 : ZMod (3 ^ (d + q))) ^ u * x := hmul
        have hsub0 : (((2 : ℤ) ^ u * (x.val : ℤ) - (backOffset w : ℤ) - (3 : ℤ) ^ d * (z.val : ℤ) : ℤ) : ZMod (3 ^ (d + q))) = 0 := by
          push_cast
          have hmod' : (backOffset w : ZMod (3 ^ (d + q))) + (3 : ZMod (3 ^ (d + q))) ^ d * (z.val : ZMod (3 ^ (d + q))) =
              (2 : ZMod (3 ^ (d + q))) ^ u * (x.val : ZMod (3 ^ (d + q))) := by
            simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] using hmod
          linear_combination -hmod'
        have hdvd_dq : ((3 ^ (d + q) : ℕ) : ℤ) ∣ ((2 : ℤ) ^ u * (x.val : ℤ) - (backOffset w : ℤ) - (3 : ℤ) ^ d * (z.val : ℤ)) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0
        have hdvd_d : (3 : ℤ) ^ d ∣ ((2 : ℤ) ^ u * (x.val : ℤ) - (backOffset w : ℤ)) := by
          have hd1 : (3 : ℤ) ^ d ∣ ((3 ^ (d + q) : ℕ) : ℤ) := by
            push_cast; rw [pow_add]; exact dvd_mul_right _ _
          have hd2 := dvd_trans hd1 hdvd_dq
          have hd3 : (3 : ℤ) ^ d ∣ (3 : ℤ) ^ d * (z.val : ℤ) := dvd_mul_right _ _
          have := dvd_add hd2 hd3
          simpa using this
        exact Int.mul_ediv_cancel' hdvd_d
      -- `Z w ≡ z.val mod 3^q`
      have hZ_mod : ∀ w ∈ fiber z, ((3 : ℤ) ^ q) ∣ (Z w - (z.val : ℤ)) := by
        intro w hw
        have hwΓu : w ∈ Γu := (Finset.mem_filter.mp hw).1
        have hwsum : w.sum = u := (Finset.mem_filter.mp hwΓu).2
        have haff : wordAffine d q w z = x := (Finset.mem_filter.mp hw).2
        have hmul := congrArg (fun y : ZMod (3 ^ (d + q)) => (2 : ZMod (3 ^ (d + q))) ^ u * y) haff
        unfold wordAffine at hmul
        rw [hwsum, mul_add, ← hwsum, two_pow_mul_backPoint, hwsum] at hmul
        have hcancel : (2 : ZMod (3 ^ (d + q))) ^ u * ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ u = 1 := by
          rw [← mul_pow, two_mul_inv_zmod_three_pow, one_pow]
        have hsub0 : (((2 : ℤ) ^ u * (x.val : ℤ) - (backOffset w : ℤ) - (3 : ℤ) ^ d * (z.val : ℤ) : ℤ) : ZMod (3 ^ (d + q))) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          have h1 : (backOffset w : ZMod (3 ^ (d + q))) + (3 : ZMod (3 ^ (d + q))) ^ d * (z.val : ZMod (3 ^ (d + q))) =
              (2 : ZMod (3 ^ (d + q))) ^ u * x := by
            calc (backOffset w : ZMod (3 ^ (d + q))) + (3 : ZMod (3 ^ (d + q))) ^ d * (z.val : ZMod (3 ^ (d + q)))
                = (backOffset w : ZMod (3 ^ (d + q))) +
                  (3 : ZMod (3 ^ (d + q))) ^ d * ((2 : ZMod (3 ^ (d + q))) ^ u * ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ u) * (z.val : ZMod (3 ^ (d + q))) := by
                    rw [hcancel, mul_one]
              _ = (backOffset w : ZMod (3 ^ (d + q))) +
                  (2 : ZMod (3 ^ (d + q))) ^ u * ((3 : ZMod (3 ^ (d + q))) ^ d * ((2 : ZMod (3 ^ (d + q)))⁻¹) ^ u * (z.val : ZMod (3 ^ (d + q)))) := by ring
              _ = (2 : ZMod (3 ^ (d + q))) ^ u * x := hmul
          linear_combination -h1
        have hdvd_dq : ((3 ^ (d + q) : ℕ) : ℤ) ∣ ((2 : ℤ) ^ u * (x.val : ℤ) - (backOffset w : ℤ) - (3 : ℤ) ^ d * (z.val : ℤ)) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0
        rw [← hZ_exact w hw, ← mul_sub] at hdvd_dq
        push_cast at hdvd_dq
        rw [pow_add] at hdvd_dq
        exact (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ d ≠ 0)).mp hdvd_dq
      -- `Z` is injective on `fiber z`
      have hZ_inj : Set.InjOn Z (fiber z : Set (List ℕ)) := by
        intro w₁ hw₁ w₂ hw₂ heq
        have he1 := hZ_exact w₁ hw₁
        have he2 := hZ_exact w₂ hw₂
        rw [heq] at he1
        have hbo : backOffset w₁ = backOffset w₂ := by omega
        have hw1Γ : w₁ ∈ Γ := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).1
        have hw2Γ : w₂ ∈ Γ := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).1
        have hs1 : w₁ ∈ wordShell d u := mem_wordShell.mpr ⟨hΓ_len w₁ hw1Γ, hΓ_pos w₁ hw1Γ, (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).2⟩
        have hs2 : w₂ ∈ wordShell d u := mem_wordShell.mpr ⟨hΓ_len w₂ hw2Γ, hΓ_pos w₂ hw2Γ, (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).2⟩
        exact backOffset_inj_on_shell hs1 hs2 hbo
      -- Every `Z w` lies in an interval of length `F / ωu` and congruent to `z.val mod 3^q`
      let Q : List ℕ → ℤ := fun w => (Z w - (z.val : ℤ)) / (3 : ℤ) ^ q
      have hQ_exact : ∀ w ∈ fiber z, Z w = (z.val : ℤ) + (3 : ℤ) ^ q * Q w := fun w hw => by
        have h := Int.mul_ediv_cancel' (hZ_mod w hw)
        dsimp only [Q]; linarith
      have hQ_inj : Set.InjOn Q (fiber z : Set (List ℕ)) := fun w₁ hw₁ w₂ hw₂ heq => by
        apply hZ_inj hw₁ hw₂
        rw [hQ_exact w₁ hw₁, hQ_exact w₂ hw₂, heq]
      set T := (fiber z).image Q
      have hTcard : T.card = (fiber z).card := Finset.card_image_of_injOn hQ_inj
      have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hTcard]; omega)
      set qmin := T.min' hTne
      set qmax := T.max' hTne
      obtain ⟨w_min, hw_min, hqmin⟩ := Finset.mem_image.mp (T.min'_mem hTne)
      obtain ⟨w_max, hw_max, hqmax⟩ := Finset.mem_image.mp (T.max'_mem hTne)
      have hT_sub : T ⊆ Finset.Icc qmin qmax := fun k hk =>
        Finset.mem_Icc.mpr ⟨T.min'_le k hk, T.le_max' k hk⟩
      have hcard_int : ((fiber z).card : ℤ) ≤ qmax - qmin + 1 := by
        have h1 : (fiber z).card ≤ (Finset.Icc qmin qmax).card := by
          rw [← hTcard]; exact Finset.card_le_card hT_sub
        have h2 : ((Finset.Icc qmin qmax).card : ℤ) = qmax - qmin + 1 := by
          rw [Int.card_Icc]
          have hle : qmin ≤ qmax := T.min'_le qmax (T.max'_mem hTne)
          omega
        omega
      -- Bound `(3^q) * (qmax - qmin) = Z w_max - Z w_min ≤ F / ωu`
      have hdiff_Z : (3 : ℤ) ^ d * ((3 : ℤ) ^ q * (qmax - qmin)) =
          (backOffset w_min : ℤ) - (backOffset w_max : ℤ) := by
        have h1 := hZ_exact w_max hw_max
        have h2 := hZ_exact w_min hw_min
        have h3 := hQ_exact w_max hw_max
        have h4 := hQ_exact w_min hw_min
        dsimp only [qmax, qmin]
        rw [hqmax] at h3; rw [hqmin] at h4
        rw [h3] at h1; rw [h4] at h2
        linear_combination h1 - h2
      have hdiff_real : ((3 : ℝ) ^ d * (3 : ℝ) ^ q) * ((qmax - qmin : ℤ) : ℝ) ≤ F * (2 : ℝ) ^ u := by
        have hr : ((3 : ℝ) ^ d * (3 : ℝ) ^ q) * ((qmax - qmin : ℤ) : ℝ) =
            (backOffset w_min : ℝ) - (backOffset w_max : ℝ) := by
          have hcast := congrArg (fun k : ℤ => (k : ℝ)) hdiff_Z
          simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sub, Int.cast_natCast] at hcast ⊢
          linarith
        rw [hr]
        have hminΓ : w_min ∈ Γ := (Finset.mem_filter.mp (Finset.mem_filter.mp hw_min).1).1
        have hminSum : w_min.sum = u := (Finset.mem_filter.mp (Finset.mem_filter.mp hw_min).1).2
        have hoff := hΓ_off w_min hminΓ
        unfold realBackOffset at hoff
        rw [hminSum] at hoff
        have hmul := mul_le_mul_of_nonneg_right hoff (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ u)
        have hcancel : (1 / 2 : ℝ) ^ u * (2 : ℝ) ^ u = 1 := by rw [← mul_pow]; norm_num
        have hbo_le : (backOffset w_min : ℝ) ≤ F * (2 : ℝ) ^ u := by
          linarith [show (backOffset w_min : ℝ) * (1 / 2 : ℝ) ^ u * (2 : ℝ) ^ u = (backOffset w_min : ℝ) by
            rw [mul_assoc, hcancel, mul_one]]
        linarith [show (0 : ℝ) ≤ (backOffset w_max : ℝ) by positivity]
      have hqdiff : ((qmax - qmin : ℤ) : ℝ) ≤ F / (ωu * (3 : ℝ) ^ q) := by
        rw [le_div_iff₀ (by positivity)]
        have heq : ((qmax - qmin : ℤ) : ℝ) * (ωu * (3 : ℝ) ^ q) =
            (((3 : ℝ) ^ d * (3 : ℝ) ^ q) * ((qmax - qmin : ℤ) : ℝ)) * (1 / 2 : ℝ) ^ u := by
          dsimp only [ωu]; ring
        rw [heq]
        have hcancel : (2 : ℝ) ^ u * (1 / 2 : ℝ) ^ u = 1 := by rw [← mul_pow]; norm_num
        calc (((3 : ℝ) ^ d * (3 : ℝ) ^ q) * ((qmax - qmin : ℤ) : ℝ)) * (1 / 2 : ℝ) ^ u
            ≤ (F * (2 : ℝ) ^ u) * (1 / 2 : ℝ) ^ u := mul_le_mul_of_nonneg_right hdiff_real (by positivity)
          _ = F * ((2 : ℝ) ^ u * (1 / 2 : ℝ) ^ u) := by ring
          _ = F := by rw [hcancel, mul_one]
      have hcard_real : ((fiber z).card : ℝ) ≤ ((qmax - qmin : ℤ) : ℝ) + 1 := by exact_mod_cast hcard_int
      linarith
  -- Combine `hreorg`, `hfiber_card`, and `ωu ≤ Ω`
  have hωu_le_Ω : ωu ≤ Ω := by
    rcases Finset.mem_image.mp hu with ⟨w₀, hw₀, hw₀u⟩
    have h1 := hΓ_wt w₀ hw₀
    unfold wordWeight at h1
    rw [hΓ_len w₀ hw₀, hw₀u] at h1
    exact h1
  calc |∑ w ∈ Γu, wordTransport d q w (f u) x|
      ≤ ∑ z : ZMod (3 ^ q), ωu * |f u z| * ((fiber z).card : ℝ) := hreorg
    _ ≤ ∑ z : ZMod (3 ^ q), ωu * |f u z| * (1 + F / (ωu * (3 : ℝ) ^ q)) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hfiber_card z) (by positivity)
    _ = (F + (3 : ℝ) ^ q * ωu) * haarMean q (fun z => |f u z|) := by
        rw [← Finset.sum_mul]
        unfold haarMean
        rw [zpow_neg, zpow_natCast]
        have h3q : (3 : ℝ) ^ q ≠ 0 := by positivity
        have hωne : ωu ≠ 0 := hωu_pos.ne'
        have hfac : ωu * (1 + F / (ωu * (3 : ℝ) ^ q)) = (F + (3 : ℝ) ^ q * ωu) * ((3 : ℝ) ^ q)⁻¹ := by
          field_simp; ring
        calc (∑ z : ZMod (3 ^ q), ωu * |f u z|) * (1 + F / (ωu * (3 : ℝ) ^ q))
            = (ωu * (1 + F / (ωu * (3 : ℝ) ^ q))) * ∑ z : ZMod (3 ^ q), |f u z| := by
              rw [← Finset.mul_sum]; ring
          _ = ((F + (3 : ℝ) ^ q * ωu) * ((3 : ℝ) ^ q)⁻¹) * ∑ z : ZMod (3 ^ q), |f u z| := by rw [hfac]
          _ = (F + (3 : ℝ) ^ q * ωu) * (((3 : ℝ) ^ q)⁻¹ * ∑ z : ZMod (3 ^ q), |f u z|) := by ring
    _ ≤ (F + (3 : ℝ) ^ q * Ω) * haarMean q (fun z => |f u z|) := by
        apply mul_le_mul_of_nonneg_right _ (haarMean_nonneg fun _ => abs_nonneg _)
        have : (3 : ℝ) ^ q * ωu ≤ (3 : ℝ) ^ q * Ω := mul_le_mul_of_nonneg_left hωu_le_Ω (by positivity)
        linarith

end LemmaA2Transport

/-! ## Section 4: Lemma A3 — Common Short-Cylinder Minorant with Almost Full Mass -/

section LemmaA3Minorant

/-- Good appended block of length `h` with total valuation in `[9h/5, 3h]`. -/
def goodBlock (h : ℕ) : Finset (List ℕ) :=
  ((Finset.range (3 * h + 1)).biUnion (wordShell h)).filter (fun w => 9 * h ≤ 5 * w.sum)

theorem mem_goodBlock {h : ℕ} {w : List ℕ} :
    w ∈ goodBlock h ↔ w.length = h ∧ (∀ e ∈ w, 1 ≤ e) ∧ 9 * h ≤ 5 * w.sum ∧ w.sum ≤ 3 * h := by
  simp only [goodBlock, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_wordShell]
  constructor
  · rintro ⟨⟨s, hs, hlen, hpos, hsum⟩, h9⟩
    exact ⟨hlen, hpos, h9, by omega⟩
  · rintro ⟨hlen, hpos, h9, h3⟩
    exact ⟨⟨w.sum, by omega, hlen, hpos, rfl⟩, h9⟩

/-- Selected prefix sets `Γ_j` of length `(100 + j) * h` for Lemma A3. -/
noncomputable def stageSet (h D : ℕ) : ℕ → Finset (List ℕ)
  | 0 => ((Finset.range (3 * (100 * h) + 1)).biUnion (wordShell (100 * h))).filter
      (fun w => 9 * (100 * h) ≤ 5 * w.sum ∧ realBackOffset w ≤ (h : ℝ) ^ D)
  | j + 1 => (stageSet h D j ×ˢ goodBlock h).image (fun p => p.1 ++ p.2)

theorem stageSet_spec {h D : ℕ} (_hh : 1 ≤ h) :
    ∀ j : ℕ, j ≤ 100 * h → ∀ w ∈ stageSet h D j,
      w.length = (100 + j) * h ∧
      (∀ e ∈ w, 1 ≤ e) ∧
      9 * ((100 + j) * h) ≤ 5 * w.sum ∧
      w.sum ≤ 3 * ((100 + j) * h) ∧
      wordWeight w ≤ (1 / 2 : ℝ) ^ (20 * h) ∧
      realBackOffset w ≤ (h : ℝ) ^ D + (j : ℝ) * (1 / 2 : ℝ) ^ (19 * h) := by
  intro j
  induction j with
  | zero =>
    intro _ w hw
    simp only [stageSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_wordShell] at hw
    rcases hw with ⟨⟨s, hs, hlen, hpos, hsum⟩, h9, hoff⟩
    have hwt : wordWeight w ≤ (1 / 2 : ℝ) ^ (20 * h) := by
      unfold wordWeight
      rw [hlen]
      apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have h3 : (3 : ℝ) ^ (100 * h * 5) = (243 : ℝ) ^ (100 * h) := by
        rw [mul_comm (100 * h) 5, pow_mul]; norm_num
      have h2le : (1 / 2 : ℝ) ^ (w.sum * 5) ≤ (1 / 2 : ℝ) ^ (9 * (100 * h)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2eq : (1 / 2 : ℝ) ^ (9 * (100 * h)) = (1 / 512 : ℝ) ^ (100 * h) := by
        rw [pow_mul]; norm_num
      have h5 : 20 * h * 5 = 100 * h := by ring
      rw [h3, h5]
      calc (243 : ℝ) ^ (100 * h) * (1 / 2 : ℝ) ^ (w.sum * 5)
          ≤ (243 : ℝ) ^ (100 * h) * (1 / 512 : ℝ) ^ (100 * h) :=
            mul_le_mul_of_nonneg_left (h2le.trans_eq h2eq) (by positivity)
        _ = (243 / 512 : ℝ) ^ (100 * h) := by rw [← mul_pow]; ring_nf
        _ ≤ (1 / 2 : ℝ) ^ (100 * h) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    refine ⟨by simpa using hlen, hpos, by simpa using h9, by omega, hwt, by simpa using hoff⟩
  | succ j ih =>
    intro hj w hw
    simp only [stageSet, Finset.mem_image, Finset.mem_product] at hw
    rcases hw with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rcases ih (by omega) u hu with ⟨hulen, hupos, hu9, hu3, huwt, huoff⟩
    rcases mem_goodBlock.mp hv with ⟨hvlen, hvpos, hv9, hv3⟩
    have hlen : (u ++ v).length = (100 + (j + 1)) * h := by
      rw [List.length_append, hulen, hvlen]; ring
    have hpos : ∀ e ∈ u ++ v, 1 ≤ e := fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact hupos e he
      · exact hvpos e he
    have hsum : (u ++ v).sum = u.sum + v.sum := List.sum_append
    have h9 : 9 * ((100 + (j + 1)) * h) ≤ 5 * (u ++ v).sum := by rw [hsum]; nlinarith
    have h3 : (u ++ v).sum ≤ 3 * ((100 + (j + 1)) * h) := by rw [hsum]; nlinarith
    have hwt : wordWeight (u ++ v) ≤ (1 / 2 : ℝ) ^ (20 * h) := by
      rw [wordWeight_append]
      have hvwt_le1 : wordWeight v ≤ 1 := by
        unfold wordWeight
        rw [hvlen]
        apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
        rw [one_pow, mul_pow, ← pow_mul, ← pow_mul]
        have h3v : (3 : ℝ) ^ (h * 5) = (243 : ℝ) ^ h := by rw [mul_comm h 5, pow_mul]; norm_num
        have h2v : (1 / 2 : ℝ) ^ (v.sum * 5) ≤ (1 / 512 : ℝ) ^ h := by
          calc (1 / 2 : ℝ) ^ (v.sum * 5) ≤ (1 / 2 : ℝ) ^ (9 * h) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by linarith)
            _ = (1 / 512 : ℝ) ^ h := by rw [pow_mul]; norm_num
        rw [h3v]
        calc (243 : ℝ) ^ h * (1 / 2 : ℝ) ^ (v.sum * 5)
            ≤ (243 : ℝ) ^ h * (1 / 512 : ℝ) ^ h := mul_le_mul_of_nonneg_left h2v (by positivity)
          _ = (243 / 512 : ℝ) ^ h := by rw [← mul_pow]; ring_nf
          _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact (mul_le_of_le_one_right (wordWeight_nonneg u) hvwt_le1).trans huwt
    have hoff : realBackOffset (u ++ v) ≤ (h : ℝ) ^ D + ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (19 * h) := by
      rw [realBackOffset_append]
      have hv_off : realBackOffset v ≤ (2 : ℝ) ^ h := by
        rw [← hvlen]; exact realBackOffset_le_two_pow hvpos
      have hterm : ((3 : ℝ) ^ u.length * (1 / 2 : ℝ) ^ u.sum) * realBackOffset v ≤ (1 / 2 : ℝ) ^ (19 * h) := by
        have hwt_eq : (3 : ℝ) ^ u.length * (1 / 2 : ℝ) ^ u.sum = wordWeight u := rfl
        rw [hwt_eq]
        calc wordWeight u * realBackOffset v
            ≤ (1 / 2 : ℝ) ^ (20 * h) * (2 : ℝ) ^ h :=
              mul_le_mul huwt hv_off (realBackOffset_nonneg v) (by positivity)
          _ = (1 / 2 : ℝ) ^ (19 * h) * ((1 / 2 : ℝ) ^ h * (2 : ℝ) ^ h) := by
              rw [show 20 * h = 19 * h + h by omega, pow_add]; ring
          _ = (1 / 2 : ℝ) ^ (19 * h) := by
              rw [← mul_pow]; norm_num
      push_cast; linarith
    exact ⟨hlen, hpos, h9, h3, hwt, hoff⟩

theorem stageSet_final_weight {h D : ℕ} (hh : 1 ≤ h) {w : List ℕ}
    (hw : w ∈ stageSet h D (100 * (h - 1))) :
    wordWeight w ≤ (1 / 2 : ℝ) ^ (20 * h ^ 2) := by
  have hj : 100 * (h - 1) ≤ 100 * h := by omega
  rcases stageSet_spec hh (100 * (h - 1)) hj w hw with ⟨hlen, _, h9, _, _, _⟩
  have hlen_eq : w.length = 100 * h ^ 2 := by
    rw [hlen]; zify [hh]; ring
  unfold wordWeight
  rw [hlen_eq]
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have h9' : 9 * (100 * h ^ 2) ≤ 5 * w.sum := by rw [← hlen_eq, hlen]; exact h9
  have h3 : (3 : ℝ) ^ (100 * h ^ 2 * 5) = (243 : ℝ) ^ (100 * h ^ 2) := by
    rw [mul_comm (100 * h ^ 2) 5, pow_mul]; norm_num
  have h2le : (1 / 2 : ℝ) ^ (w.sum * 5) ≤ (1 / 512 : ℝ) ^ (100 * h ^ 2) := by
    calc (1 / 2 : ℝ) ^ (w.sum * 5) ≤ (1 / 2 : ℝ) ^ (9 * (100 * h ^ 2)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (1 / 512 : ℝ) ^ (100 * h ^ 2) := by rw [pow_mul]; norm_num
  have h5 : 20 * h ^ 2 * 5 = 100 * h ^ 2 := by ring
  rw [h3, h5]
  calc (243 : ℝ) ^ (100 * h ^ 2) * (1 / 2 : ℝ) ^ (w.sum * 5)
      ≤ (243 : ℝ) ^ (100 * h ^ 2) * (1 / 512 : ℝ) ^ (100 * h ^ 2) :=
        mul_le_mul_of_nonneg_left h2le (by positivity)
    _ = (243 / 512 : ℝ) ^ (100 * h ^ 2) := by rw [← mul_pow]; ring_nf
    _ ≤ (1 / 2 : ℝ) ^ (100 * h ^ 2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem stageSet_offset_le {h D j : ℕ} (hh : 1 ≤ h) (hj : j ≤ 100 * h) {w : List ℕ}
    (hw : w ∈ stageSet h D j) :
    realBackOffset w ≤ (h : ℝ) ^ D + 1 / 2 := by
  have hspec := (stageSet_spec hh j hj w hw).2.2.2.2.2
  have hle : (j : ℝ) * (1 / 2 : ℝ) ^ (19 * h) ≤ 1 / 2 := by
    have hjR : (j : ℝ) ≤ 100 * (h : ℝ) := by exact_mod_cast hj
    have hh2 : (h : ℝ) ≤ (2 : ℝ) ^ h := by
      have : h ≤ 2 ^ h := Nat.lt_two_pow_self.le
      exact_mod_cast this
    have h18 : (1 / 2 : ℝ) ^ (18 * h) ≤ (1 / 2 : ℝ) ^ 18 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc (j : ℝ) * (1 / 2 : ℝ) ^ (19 * h)
        ≤ (100 * (2 : ℝ) ^ h) * (1 / 2 : ℝ) ^ (19 * h) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 100 * ((2 : ℝ) ^ h * (1 / 2 : ℝ) ^ h) * (1 / 2 : ℝ) ^ (18 * h) := by
          rw [show 19 * h = h + 18 * h by omega, pow_add]; ring
      _ = 100 * (1 / 2 : ℝ) ^ (18 * h) := by rw [← mul_pow]; norm_num
      _ ≤ 100 * (1 / 2 : ℝ) ^ 18 := mul_le_mul_of_nonneg_left h18 (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  linarith

/-- Lifted stage density `G_{j, s}` on `ZMod (3^((100 + j)*h + h))`. -/
noncomputable def stageDensity (h D j s : ℕ) (x : ZMod (3 ^ ((100 + j) * h + h))) : ℝ :=
  ∑ w ∈ stageSet h D j,
    wordTransport ((100 + j) * h) h w
      (if w.sum ≤ s then jointDensity h (101 * h ^ 2 - (100 + j) * h) (s - w.sum) else fun _ => 0) x

theorem stageDensity_nonneg (h D j s : ℕ) (x : ZMod (3 ^ ((100 + j) * h + h))) :
    0 ≤ stageDensity h D j s x := by
  unfold stageDensity
  refine Finset.sum_nonneg fun w _ => wordTransport_nonneg (fun z => ?_) x
  split_ifs
  · exact jointDensity_nonneg _ _ _ _
  · exact le_rfl

theorem stageDensity_zero_of_dvd_three {h D j s : ℕ} (hh : 1 ≤ h) (hj : j ≤ 100 * h)
    {x : ZMod (3 ^ ((100 + j) * h + h))} (hx : 3 ∣ x.val) :
    stageDensity h D j s x = 0 := by
  unfold stageDensity
  refine Finset.sum_eq_zero fun w hw => ?_
  have hwlen := (stageSet_spec hh j hj w hw).1
  exact wordTransport_zero_of_dvd_three (by nlinarith) hwlen _ hx

/-- Exact bad-block probability `Pr(v ∉ goodBlock h)` bounded by exponential tails. -/
private theorem bad_block_prob_le (h : ℕ) :
    ∑' s : ℕ, (if 5 * s < 9 * h ∨ 3 * h < s then shellProb h s else 0) ≤
      (10 / 9 : ℝ) * (((10 : ℝ) ^ 9 / ((9 : ℝ) ^ 4 * (11 : ℝ) ^ 5)) ^ ((h : ℝ) / 5)) +
      ((64 : ℝ) / 75) ^ h := by
  have h1 := shellProb_lower_tail_nine_fifths h
  have h2 := shellProb_upper_tail_three h
  have hs0 : Summable (fun s => if 5 * s < 9 * h ∨ 3 * h < s then shellProb h s else 0) :=
    (shellProb_summable h).of_nonneg_of_le
      (fun s => by split_ifs <;> [exact shellProb_nonneg h s; exact le_rfl])
      (fun s => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg h s])
  have hs1 : Summable (fun s => if 5 * s < 9 * h then shellProb h s else 0) :=
    (shellProb_summable h).of_nonneg_of_le
      (fun s => by split_ifs <;> [exact shellProb_nonneg h s; exact le_rfl])
      (fun s => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg h s])
  have hs2 : Summable (fun s => if 3 * h ≤ s then shellProb h s else 0) :=
    (shellProb_summable h).of_nonneg_of_le
      (fun s => by split_ifs <;> [exact shellProb_nonneg h s; exact le_rfl])
      (fun s => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg h s])
  have hpt : ∀ s : ℕ, (if 5 * s < 9 * h ∨ 3 * h < s then shellProb h s else 0) ≤
      (if 5 * s < 9 * h then shellProb h s else 0) + (if 3 * h ≤ s then shellProb h s else 0) := by
    intro s
    have hnn := shellProb_nonneg h s
    by_cases ha : 5 * s < 9 * h
    · by_cases hb : 3 * h ≤ s <;> simp [ha, hb]; linarith
    · by_cases hb : 3 * h < s
      · simp [ha, hb, show 3 * h ≤ s by omega]
      · simp only [ha, hb, or_self, ↓reduceIte, zero_add]
        split_ifs <;> [exact hnn; exact le_rfl]
  calc ∑' s, (if 5 * s < 9 * h ∨ 3 * h < s then shellProb h s else 0)
      ≤ ∑' s, ((if 5 * s < 9 * h then shellProb h s else 0) + (if 3 * h ≤ s then shellProb h s else 0)) :=
        hs0.tsum_le_tsum hpt (hs1.add hs2)
    _ = (∑' s, if 5 * s < 9 * h then shellProb h s else 0) + (∑' s, if 3 * h ≤ s then shellProb h s else 0) :=
        Summable.tsum_add hs1 hs2
    _ ≤ _ := add_le_add h1 h2

/-- **One-Stage Transition Estimate for Lemma A3:**
stepping from `stageSet h D j` to `stageSet h D (j + 1)` loses at most `E_step s` pointwise,
with `∑_{s ≤ 3n} E_step s ≤ (h^D + 2) * (3n + 1) * (𝒥_{h, 2h}^{(2h)} + Pr(badBlock h))`. -/
theorem stageDensity_step_bound {h D j : ℕ} (hh : 1 ≤ h) (hj : j < 100 * (h - 1)) :
    ∃ E : ℕ → ℝ, (∀ s, 0 ≤ E s) ∧
      (∀ s (x : ZMod (3 ^ ((100 + (j + 1)) * h + h))),
        stageDensity h D j s (coarseProjLe (by nlinarith : (100 + j) * h + h ≤ (100 + (j + 1)) * h + h) x) -
          stageDensity h D (j + 1) s x ≤ E s) ∧
      ∑ s ∈ Finset.range (3 * (101 * h ^ 2) + 1), E s ≤
        ((h : ℝ) ^ D + 2) * ((3 * (101 * h ^ 2) + 1 : ℕ) : ℝ) *
          (jointMixError (2 * h) h (2 * h) +
            ∑' s', if 5 * s' < 9 * h ∨ 3 * h < s' then shellProb h s' else 0) := by
  set n := 101 * h ^ 2
  set d := (100 + j) * h
  set d' := (100 + (j + 1)) * h
  have hd'_eq : d' = d + h := by dsimp only [d, d']; ring
  have hd_le_n : d + 2 * h ≤ n := by
    dsimp only [d, n]
    have h1 : 100 + j + 2 ≤ 101 * h := by omega
    nlinarith
  set rem := n - d
  have hrem_eq : rem = h + (n - d') := by dsimp only [rem]; omega
  -- Define `H t : ZMod (3^(2*h)) → ℝ` = lifted `R_h^{rem, t}` minus good-block transport `∑_{v ∈ goodBlock h} T_v R_h^{rem - h, t - v.sum}`
  let H (t : ℕ) (y : ZMod (3 ^ (2 * h))) : ℝ :=
    jointDensity h rem t (coarseProjLe (by omega : h ≤ 2 * h) y) -
      ∑ v ∈ goodBlock h, wordTransport h h v
        (if v.sum ≤ t then jointDensity h (n - d') (t - v.sum) else fun _ => 0)
        (coarseProjLe (by omega : h + h ≤ 2 * h) y)
  let E (s : ℕ) : ℝ :=
    ((h : ℝ) ^ D + 2) * ∑ u ∈ (stageSet h D j).image List.sum,
      if u ≤ s then haarMean (2 * h) (fun y => |H (s - u) y|) else 0
  refine ⟨E, fun s => mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => by
    split_ifs <;> [exact haarMean_nonneg fun _ => abs_nonneg _; exact le_rfl]), ?_, ?_⟩
  · -- Part 1: Pointwise bound via Lemma A2 on `stageSet h D j` at depth `2 * h`
    intro s x
    have hproj_eq : d + 2 * h = d' + h := by omega
    let x' : ZMod (3 ^ (d + 2 * h)) := coarseProjLe (by omega : d + 2 * h ≤ d' + h) x
    -- Express `stageDensity h D j s (proj x) - stageDensity h D (j+1) s x` as `∑_{w ∈ stageSet h D j} T_w (f w.sum) x'`
    let f (u : ℕ) (y : ZMod (3 ^ (2 * h))) : ℝ := if u ≤ s then H (s - u) y else 0
    have hdiff_eq :
        stageDensity h D j s (coarseProjLe (by omega : d + h ≤ d' + h) x) - stageDensity h D (j + 1) s x =
        ∑ w ∈ stageSet h D j, wordTransport d (2 * h) w (f w.sum) x' := by
      -- First rewrite `stageDensity h D j s (proj x)` using `wordTransport_lift`
      have hterm1 : stageDensity h D j s (coarseProjLe (by omega : d + h ≤ d' + h) x) =
          ∑ w ∈ stageSet h D j, wordTransport d (2 * h) w
            (fun y => if w.sum ≤ s then jointDensity h rem (s - w.sum) (coarseProjLe (by omega : h ≤ 2 * h) y) else 0) x' := by
        unfold stageDensity
        refine Finset.sum_congr rfl fun w _ => ?_
        have hlift := wordTransport_lift (d := d) (by omega : h ≤ 2 * h) w
          (if w.sum ≤ s then jointDensity h rem (s - w.sum) else fun _ => 0) x'
        have hcomp : coarseProjLe (by omega : d + h ≤ d + 2 * h) x' =
            coarseProjLe (by omega : d + h ≤ d' + h) x := by
          dsimp only [x']; exact coarseProjLe_comp _ _ x
        rw [hcomp] at hlift
        rw [← hlift]
        congr 1; funext y; split_ifs <;> rfl
      -- Second rewrite `stageDensity h D (j + 1) s x` using `wordTransport_comp`
      have hterm2 : stageDensity h D (j + 1) s x =
          ∑ w ∈ stageSet h D j, wordTransport d (2 * h) w
            (fun y => if w.sum ≤ s then
              ∑ v ∈ goodBlock h, wordTransport h h v
                (if v.sum ≤ s - w.sum then jointDensity h (n - d') (s - w.sum - v.sum) else fun _ => 0)
                (coarseProjLe (by omega : h + h ≤ 2 * h) y)
            else 0) x' := by
        unfold stageDensity
        change ∑ w' ∈ (stageSet h D j ×ˢ goodBlock h).image (fun p => p.1 ++ p.2), _ = _
        rw [Finset.sum_image]
        · rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hwlen : w.length = d := (stageSet_spec hh j (by omega) w hw).1
          by_cases hws : w.sum ≤ s
          · simp only [hws, ↓reduceIte]
            rw [wordTransport_sum]
            refine Finset.sum_congr rfl fun v hv => ?_
            have hvlen : v.length = h := (mem_goodBlock.mp hv).1
            have hcomp := wordTransport_comp (d₁ := d) (d₂ := h) (q := h) hwlen hvlen
              (if (w ++ v).sum ≤ s then jointDensity h (n - d') (s - (w ++ v).sum) else fun _ => 0)
              (coarseProjLe (by omega : d + h + h ≤ d' + h) x)
            have hsum_iff : (w ++ v).sum ≤ s ↔ v.sum ≤ s - w.sum := by rw [List.sum_append]; omega
            have hsub_eq : s - (w ++ v).sum = s - w.sum - v.sum := by rw [List.sum_append]; omega
            have hfun_eq : (if (w ++ v).sum ≤ s then jointDensity h (n - d') (s - (w ++ v).sum) else fun _ => 0) =
                (if v.sum ≤ s - w.sum then jointDensity h (n - d') (s - w.sum - v.sum) else fun _ => 0) := by
              by_cases h1 : (w ++ v).sum ≤ s
              · have h2 : v.sum ≤ s - w.sum := hsum_iff.mp h1
                simp only [h1, h2, ↓reduceIte, hsub_eq]
              · have h2 : ¬ v.sum ≤ s - w.sum := fun hc => h1 (hsum_iff.mpr hc)
                simp only [h1, h2, ↓reduceIte]
            have hlhs_eq : wordTransport d' h (w ++ v)
                (if (w ++ v).sum ≤ s then jointDensity h (n - d') (s - (w ++ v).sum) else fun _ => 0) x =
                wordTransport (d + h) h (w ++ v)
                (if (w ++ v).sum ≤ s then jointDensity h (n - d') (s - (w ++ v).sum) else fun _ => 0)
                (coarseProjLe (by omega : d + h + h ≤ d' + h) x) := by
              have hgen : ∀ {a b : ℕ} (hab : a = b) (g : ZMod (3 ^ h) → ℝ) (y : ZMod (3 ^ (a + h))),
                  wordTransport a h (w ++ v) g y =
                  wordTransport b h (w ++ v) g (coarseProjLe (by omega : b + h ≤ a + h) y) := by
                rintro a _ rfl g y
                have hcp : coarseProjLe (le_refl (a + h)) y = y := by
                  rw [coarseProjLe_val_cast, ZMod.natCast_zmod_val]
                rw [hcp]
              exact hgen hd'_eq _ x
            rw [hlhs_eq, hcomp, hfun_eq]
            -- Match `wordTransport d (h + h) w (...)` with `wordTransport d (2 * h) w (...)`
            have h2h : h + h = 2 * h := by ring
            have hlift2 := wordTransport_lift (d := d) (by omega : h + h ≤ 2 * h) w
              (wordTransport h h v (if v.sum ≤ s - w.sum then jointDensity h (n - d') (s - w.sum - v.sum) else fun _ => 0))
              x'
            have hcp2 : coarseProjLe (by omega : d + (h + h) ≤ d + 2 * h) x' =
                coarseProjLe (by omega : d + (h + h) ≤ d + h + h)
                  (coarseProjLe (by omega : d + h + h ≤ d' + h) x) := by
              dsimp only [x']; rw [coarseProjLe_comp, coarseProjLe_comp]
            rw [hcp2] at hlift2
            rw [← hlift2]
          · simp only [hws, ↓reduceIte]
            have hzero_wt : wordTransport d (2 * h) w (fun _ => 0) x' = 0 := by
              unfold wordTransport; split_ifs <;> ring
            rw [hzero_wt]
            refine Finset.sum_eq_zero fun v _ => ?_
            have hns : ¬ (w ++ v).sum ≤ s := by rw [List.sum_append]; omega
            simp only [hns, ↓reduceIte]
            unfold wordTransport; split_ifs <;> ring
        · intro p₁ hp₁ p₂ hp₂ heq
          rcases Finset.mem_product.mp hp₁ with ⟨hu1, hv1⟩
          rcases Finset.mem_product.mp hp₂ with ⟨hu2, hv2⟩
          have hl1 := (stageSet_spec hh j (by omega) p₁.1 hu1).1
          have hl2 := (stageSet_spec hh j (by omega) p₂.1 hu2).1
          have h1 := List.append_inj heq (hl1.trans hl2.symm)
          exact Prod.ext h1.1 h1.2
      rw [hterm1, hterm2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← wordTransport_sub]
      congr 1; funext y; dsimp only [f, H]; split_ifs <;> ring
    rw [hdiff_eq]
    have hA2 := grouped_transport_sup_bound d (2 * h) (stageSet h D j)
      (fun w hw => (stageSet_spec hh j (by omega) w hw).1)
      (fun w hw => (stageSet_spec hh j (by omega) w hw).2.1)
      (F := (h : ℝ) ^ D + 1 / 2) (Ω := (1 / 2 : ℝ) ^ (20 * h)) (by positivity) (by positivity)
      (fun w hw => stageSet_offset_le hh (by omega) hw)
      (fun w hw => (stageSet_spec hh j (by omega) w hw).2.2.2.2.1)
      f x'
    have h3Ω : (3 : ℝ) ^ (2 * h) * (1 / 2 : ℝ) ^ (20 * h) ≤ 1 := by
      rw [pow_mul, pow_mul, ← mul_pow]
      have hbase : (3 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 20 ≤ 1 := by norm_num
      exact pow_le_one₀ (by positivity) hbase
    have hcoeff : ((h : ℝ) ^ D + 1 / 2) + (3 : ℝ) ^ (2 * h) * (1 / 2 : ℝ) ^ (20 * h) ≤ (h : ℝ) ^ D + 2 := by
      linarith
    have hsum_eq : ∑ u ∈ (stageSet h D j).image List.sum, haarMean (2 * h) (fun y => |f u y|) =
        ∑ u ∈ (stageSet h D j).image List.sum, if u ≤ s then haarMean (2 * h) (fun y => |H (s - u) y|) else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [f]
      split_ifs
      · rfl
      · simp [haarMean]
    calc ∑ w ∈ stageSet h D j, wordTransport d (2 * h) w (f w.sum) x'
        ≤ |∑ w ∈ stageSet h D j, wordTransport d (2 * h) w (f w.sum) x'| := le_abs_self _
      _ ≤ ((h : ℝ) ^ D + 1 / 2 + (3 : ℝ) ^ (2 * h) * (1 / 2 : ℝ) ^ (20 * h)) *
            ∑ u ∈ (stageSet h D j).image List.sum, haarMean (2 * h) (fun y => |f u y|) := hA2
      _ ≤ ((h : ℝ) ^ D + 2) *
            ∑ u ∈ (stageSet h D j).image List.sum, haarMean (2 * h) (fun y => |f u y|) :=
          mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun _ _ => haarMean_nonneg fun _ => abs_nonneg _)
      _ = E s := by rw [hsum_eq]
  · -- Part 2: Bound `∑_{s ≤ 3n} E s`
    -- For each `t`, bound `haarMean (2 * h) |H t|` by `2 * fineTV (2*h) h (jointLaw (2*h) rem t) + Δ_t`
    let badDelta (t : ℕ) : ℝ :=
      ∑ s₁ ∈ Finset.range (t + 1),
        (if 5 * s₁ < 9 * h ∨ 3 * h < s₁ then shellProb h s₁ else 0) * shellProb (n - d') (t - s₁)
    have hH_mean : ∀ t : ℕ, haarMean (2 * h) (fun y => |H t y|) ≤
        2 * fineTV (2 * h) h (fun z => (jointLaw (2 * h) rem t z : ℂ)) + badDelta t := by
      intro t
      -- Triangle inequality at `R_{2h}^{rem, t}`:
      -- `|R_h^↑ - G_good| ≤ |R_h^↑ - R_{2h}| + |R_{2h} - G_good|`
      have hR_ge : ∀ y : ZMod (3 ^ (2 * h)),
          ∑ v ∈ goodBlock h, wordTransport h h v
            (if v.sum ≤ t then jointDensity h (n - d') (t - v.sum) else fun _ => 0)
            (coarseProjLe (by omega : h + h ≤ 2 * h) y) ≤
          jointDensity (2 * h) rem t y := by
        intro y
        have hexp := jointDensity_expand h h (n - d') t (coarseProjLe (by omega : h + h ≤ 2 * h) y)
        have hrem_cast : jointDensity (2 * h) rem t y =
            jointDensity (h + h) (h + (n - d')) t (coarseProjLe (by omega : h + h ≤ 2 * h) y) := by
          have h2h : 2 * h = h + h := by ring
          have hgen : ∀ {a b : ℕ} (hab : a = b) (c₁ c₂ : ℕ) (hc : c₁ = c₂) (z : ZMod (3 ^ a)),
              jointDensity a c₁ t z = jointDensity b c₂ t (coarseProjLe (by omega : b ≤ a) z) := by
            rintro a _ rfl c _ rfl z
            rw [show coarseProjLe (le_refl a) z = z by rw [coarseProjLe_val_cast, ZMod.natCast_zmod_val]]
          exact hgen h2h rem (h + (n - d')) hrem_eq y
        rw [hrem_cast, hexp]
        -- Group `goodBlock h` by `v.sum ≤ t`
        have hgb_split :
            ∑ v ∈ goodBlock h, wordTransport h h v
              (if v.sum ≤ t then jointDensity h (n - d') (t - v.sum) else fun _ => 0)
              (coarseProjLe (by omega : h + h ≤ 2 * h) y) =
            ∑ s₁ ∈ Finset.range (t + 1), ∑ v ∈ (goodBlock h).filter (fun v => v.sum = s₁),
              wordTransport h h v (jointDensity h (n - d') (t - s₁))
                (coarseProjLe (by omega : h + h ≤ 2 * h) y) := by
          have hfilt : ∑ v ∈ goodBlock h, wordTransport h h v
              (if v.sum ≤ t then jointDensity h (n - d') (t - v.sum) else fun _ => 0)
              (coarseProjLe (by omega : h + h ≤ 2 * h) y) =
              ∑ v ∈ (goodBlock h).filter (fun v => v.sum ≤ t), wordTransport h h v
                (jointDensity h (n - d') (t - v.sum)) (coarseProjLe (by omega : h + h ≤ 2 * h) y) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun v _ => ?_
            split_ifs
            · rfl
            · unfold wordTransport; split_ifs <;> ring
          rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (t + 1)) (g := List.sum)
            (fun v hv => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hv).2))]
          refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
          have hs₁le : s₁ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
          have hset : ((goodBlock h).filter (fun v => v.sum ≤ t)).filter (fun v => v.sum = s₁) =
              (goodBlock h).filter (fun v => v.sum = s₁) := by
            ext v; simp only [Finset.mem_filter]; constructor
            · rintro ⟨⟨hg, _⟩, he⟩; exact ⟨hg, he⟩
            · rintro ⟨hg, he⟩; exact ⟨⟨hg, by omega⟩, he⟩
          rw [hset]
          refine Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
        rw [hgb_split]
        refine Finset.sum_le_sum fun s₁ _ => ?_
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvg, hvs⟩
          rcases mem_goodBlock.mp hvg with ⟨hvlen, hvpos, _, _⟩
          exact mem_wordShell.mpr ⟨hvlen, hvpos, hvs⟩
        · intro v _ _; exact wordTransport_nonneg (jointDensity_nonneg _ _ _) _
      have htri : ∀ y : ZMod (3 ^ (2 * h)), |H t y| ≤
          |jointDensity (2 * h) rem t y - jointDensity h rem t (coarseProjLe (by omega : h ≤ 2 * h) y)| +
          (jointDensity (2 * h) rem t y -
            ∑ v ∈ goodBlock h, wordTransport h h v
              (if v.sum ≤ t then jointDensity h (n - d') (t - v.sum) else fun _ => 0)
              (coarseProjLe (by omega : h + h ≤ 2 * h) y)) := fun y => by
        dsimp only [H]
        have hnn := sub_nonneg.mpr (hR_ge y)
        calc |jointDensity h rem t (coarseProjLe _ y) - ∑ v ∈ goodBlock h, _|
            = |(jointDensity h rem t (coarseProjLe _ y) - jointDensity (2 * h) rem t y) +
               (jointDensity (2 * h) rem t y - ∑ v ∈ goodBlock h, _)| := by ring_nf
          _ ≤ |jointDensity h rem t (coarseProjLe _ y) - jointDensity (2 * h) rem t y| +
               |jointDensity (2 * h) rem t y - ∑ v ∈ goodBlock h, _| := abs_add_le _ _
          _ = |jointDensity (2 * h) rem t y - jointDensity h rem t (coarseProjLe _ y)| +
               (jointDensity (2 * h) rem t y - ∑ v ∈ goodBlock h, _) := by
               rw [abs_sub_comm, abs_of_nonneg hnn]
      refine (haarMean_mono htri).trans ?_
      rw [haarMean_add]
      refine add_le_add ?_ ?_
      · -- First term equals `2 * fineTV (2*h) h (jointLaw (2*h) rem t)`!
        rw [two_mul_fineTV_jointLaw_le (by omega : h ≤ 2 * h) rem t]
        unfold haarMean jointDensity
        rw [zpow_neg, zpow_natCast, Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun y _ => ?_)
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ (2 * h) := by positivity
        have hsub : 2 * h - h = h := by omega
        rw [hsub]
        have hpow : (3 : ℝ) ^ (2 * h) = (3 : ℝ) ^ h * (3 : ℝ) ^ h := by
          rw [← pow_add, show h + h = 2 * h by ring]
        rw [← abs_of_pos (inv_pos.mpr h3pos), ← abs_mul, mul_sub]
        congr 1
        rw [inv_mul_cancel_left₀ h3pos.ne', hpow]
        have h3h : (3 : ℝ) ^ h ≠ 0 := by positivity
        field_simp
      · -- Second term is bounded by `badDelta t`
        rw [haarMean_sub, jointDensity_mean, haarMean_sum]
        have hrem_split : shellProb rem t =
            ∑ s₁ ∈ Finset.range (t + 1), shellProb h s₁ * shellProb (n - d') (t - s₁) := by
          rw [hrem_eq]; exact shellProb_append h (n - d') t
        -- Compute `∑_{v ∈ goodBlock h} haarMean (2 * h) (T_v ...)`
        have hgood_mean :
            ∑ v ∈ goodBlock h, haarMean (2 * h) (fun y => wordTransport h h v
              (if v.sum ≤ t then jointDensity h (n - d') (t - v.sum) else fun _ => 0)
              (coarseProjLe (by omega : h + h ≤ 2 * h) y)) =
            ∑ s₁ ∈ Finset.range (t + 1),
              (if ¬ (5 * s₁ < 9 * h ∨ 3 * h < s₁) then shellProb h s₁ else 0) * shellProb (n - d') (t - s₁) := by
          have hterm_m : ∀ v ∈ goodBlock h,
              haarMean (2 * h) (fun y => wordTransport h h v
                (if v.sum ≤ t then jointDensity h (n - d') (t - v.sum) else fun _ => 0)
                (coarseProjLe (by omega : h + h ≤ 2 * h) y)) =
              if v.sum ≤ t then (1 / 2 : ℝ) ^ v.sum * shellProb (n - d') (t - v.sum) else 0 := by
            intro v hv
            have hvlen : v.length = h := (mem_goodBlock.mp hv).1
            have hcp_mean : ∀ g : ZMod (3 ^ (h + h)) → ℝ,
                haarMean (2 * h) (fun y => g (coarseProjLe (by omega : h + h ≤ 2 * h) y)) =
                haarMean (h + h) g := fun g => by
              unfold haarMean
              rw [coarseProjLe_sum (by omega : h + h ≤ 2 * h) g, show 2 * h - (h + h) = 0 by omega,
                pow_zero, one_mul, show ((2 * h : ℕ) : ℤ) = ((h + h : ℕ) : ℤ) by push_cast; ring]
            rw [hcp_mean, wordTransport_mean hvlen]
            split_ifs
            · rw [jointDensity_mean]
            · simp [haarMean]
          rw [Finset.sum_congr rfl hterm_m, ← Finset.sum_filter]
          rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (t + 1)) (g := List.sum)
            (fun v hv => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hv).2))]
          refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
          have hs₁le : s₁ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
          have hset : ((goodBlock h).filter (fun v => v.sum ≤ t)).filter (fun v => v.sum = s₁) =
              if 5 * s₁ < 9 * h ∨ 3 * h < s₁ then ∅ else wordShell h s₁ := by
            ext v
            by_cases hbad : 5 * s₁ < 9 * h ∨ 3 * h < s₁
            · simp only [hbad, ↓reduceIte, Finset.mem_filter, mem_goodBlock, Finset.notMem_empty, iff_false]
              rintro ⟨⟨⟨_, _, h9, h3⟩, _⟩, hs⟩; omega
            · simp only [hbad, ↓reduceIte, Finset.mem_filter, mem_goodBlock, mem_wordShell]
              constructor
              · rintro ⟨⟨⟨hl, hp, _, _⟩, _⟩, hs⟩; exact ⟨hl, hp, hs⟩
              · rintro ⟨hl, hp, hs⟩; refine ⟨⟨⟨hl, hp, by omega, by omega⟩, by omega⟩, hs⟩
          rw [hset]
          by_cases hbad : 5 * s₁ < 9 * h ∨ 3 * h < s₁
          · simp only [hbad, ↓reduceIte, Finset.sum_empty, not_true_eq_false, zero_mul]
          · simp only [hbad, ↓reduceIte, not_false_eq_true]
            have hcongr : ∑ v ∈ wordShell h s₁, (1 / 2 : ℝ) ^ v.sum * shellProb (n - d') (t - v.sum) =
                ∑ _v ∈ wordShell h s₁, (1 / 2 : ℝ) ^ s₁ * shellProb (n - d') (t - s₁) :=
              Finset.sum_congr rfl fun v hv => by rw [(mem_wordShell.mp hv).2.2]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
            unfold shellProb; ring
        rw [hrem_split, hgood_mean, ← Finset.sum_sub_distrib]
        refine le_of_eq (Finset.sum_congr rfl fun s₁ _ => ?_)
        by_cases hbad : 5 * s₁ < 9 * h ∨ 3 * h < s₁
        · simp only [hbad, ↓reduceIte, not_true_eq_false, zero_mul, sub_zero]
        · simp only [hbad, ↓reduceIte, not_false_eq_true, sub_self, zero_mul]
    -- Now sum `E s` over `s < 3 * n + 1`!
    dsimp only [E]
    rw [← Finset.mul_sum, Finset.sum_comm]
    -- Bound `|image List.sum (stageSet h D j)| ≤ 3 * n + 1`
    have himg_card : ((stageSet h D j).image List.sum).card ≤ 3 * n + 1 := by
      have hsub : (stageSet h D j).image List.sum ⊆ Finset.range (3 * n + 1) := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
        have hw3 := (stageSet_spec hh j (by omega) w hw).2.2.2.1
        rw [Finset.mem_range]; omega
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
    have hinner : ∀ u ∈ (stageSet h D j).image List.sum,
        ∑ s ∈ Finset.range (3 * n + 1), (if u ≤ s then haarMean (2 * h) (fun y => |H (s - u) y|) else 0) ≤
          jointMixError (2 * h) h (2 * h) +
            ∑' s', if 5 * s' < 9 * h ∨ 3 * h < s' then shellProb h s' else 0 := by
      intro u _
      -- Reindex `t = s - u ∈ range (3 * n + 1)`
      have hreindex : ∑ s ∈ Finset.range (3 * n + 1),
          (if u ≤ s then haarMean (2 * h) (fun y => |H (s - u) y|) else 0) ≤
          ∑ t ∈ Finset.range (3 * n + 1), haarMean (2 * h) (fun y => |H t y|) := by
        rw [← Finset.sum_filter]
        calc ∑ s ∈ (Finset.range (3 * n + 1)).filter (fun s => u ≤ s), haarMean (2 * h) (fun y => |H (s - u) y|)
            = ∑ t ∈ ((Finset.range (3 * n + 1)).filter (fun s => u ≤ s)).image (fun s => s - u),
                haarMean (2 * h) (fun y => |H t y|) := by
              rw [Finset.sum_image]
              intro a ha b hb heq
              have ha' : u ≤ a := (Finset.mem_filter.mp ha).2
              have hb' : u ≤ b := (Finset.mem_filter.mp hb).2
              dsimp only at heq; omega
          _ ≤ ∑ t ∈ Finset.range (3 * n + 1), haarMean (2 * h) (fun y => |H t y|) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro t ht
                rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega
              · intro t _ _; exact haarMean_nonneg fun _ => abs_nonneg _
      refine hreindex.trans ?_
      calc ∑ t ∈ Finset.range (3 * n + 1), haarMean (2 * h) (fun y => |H t y|)
          ≤ ∑ t ∈ Finset.range (3 * n + 1),
              (2 * fineTV (2 * h) h (fun z => (jointLaw (2 * h) rem t z : ℂ)) + badDelta t) :=
            Finset.sum_le_sum fun t _ => hH_mean t
        _ = (∑ t ∈ Finset.range (3 * n + 1), 2 * fineTV (2 * h) h (fun z => (jointLaw (2 * h) rem t z : ℂ))) +
            (∑ t ∈ Finset.range (3 * n + 1), badDelta t) := Finset.sum_add_distrib
        _ ≤ jointMixError (2 * h) h (2 * h) +
            ∑' s', if 5 * s' < 9 * h ∨ 3 * h < s' then shellProb h s' else 0 := by
            apply add_le_add
            · have hpart := (jointMixError_summable (q := 2 * h) (m := h) (N := rem) (by omega)).sum_le_tsum
                (Finset.range (3 * n + 1)) (fun t _ => mul_nonneg (by norm_num) (fineTV_nonneg _ _ _))
              exact hpart.trans (jointMixError_tail_le (q := 2 * h) (m := h) (N := rem) (by omega) (by dsimp only [rem]; omega))
            · -- Sum `badDelta t` over `t < 3*n + 1` via `sum_range_triangle_le_prod`
              dsimp only [badDelta]
              have htri := sum_range_triangle_le_prod (3 * n + 1)
                (fun p => (if 5 * p.1 < 9 * h ∨ 3 * h < p.1 then shellProb h p.1 else 0) * shellProb (n - d') p.2)
                (fun p => mul_nonneg (by split_ifs <;> [exact shellProb_nonneg h p.1; exact le_rfl])
                  (shellProb_nonneg _ p.2))
              refine htri.trans ?_
              have hprod : ∑ p ∈ Finset.range (3 * n + 1) ×ˢ Finset.range (3 * n + 1),
                  (if 5 * p.1 < 9 * h ∨ 3 * h < p.1 then shellProb h p.1 else 0) * shellProb (n - d') p.2 =
                  (∑ s₁ ∈ Finset.range (3 * n + 1), if 5 * s₁ < 9 * h ∨ 3 * h < s₁ then shellProb h s₁ else 0) *
                  (∑ s₂ ∈ Finset.range (3 * n + 1), shellProb (n - d') s₂) := by
                rw [Finset.sum_mul_sum, ← Finset.sum_product']
              rw [hprod]
              have hs1 : Summable (fun s' => if 5 * s' < 9 * h ∨ 3 * h < s' then shellProb h s' else 0) :=
                (shellProb_summable h).of_nonneg_of_le
                  (fun s' => by split_ifs <;> [exact shellProb_nonneg h s'; exact le_rfl])
                  (fun s' => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg h s'])
              have ha := hs1.sum_le_tsum (Finset.range (3 * n + 1)) (fun s' _ => by
                split_ifs <;> [exact shellProb_nonneg h s'; exact le_rfl])
              have hb : ∑ s₂ ∈ Finset.range (3 * n + 1), shellProb (n - d') s₂ ≤ 1 := by
                rw [← shellProb_tsum_eq_one (n - d')]
                exact (shellProb_summable _).sum_le_tsum _ (fun _ _ => shellProb_nonneg _ _)
              exact (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => shellProb_nonneg _ _)
                (tsum_nonneg fun s' => by split_ifs <;> [exact shellProb_nonneg h s'; exact le_rfl])).trans_eq (mul_one _)
    have hsum_u : ∑ u ∈ (stageSet h D j).image List.sum,
        ∑ s ∈ Finset.range (3 * n + 1), (if u ≤ s then haarMean (2 * h) (fun y => |H (s - u) y|) else 0) ≤
        ((3 * n + 1 : ℕ) : ℝ) *
          (jointMixError (2 * h) h (2 * h) +
            ∑' s', if 5 * s' < 9 * h ∨ 3 * h < s' then shellProb h s' else 0) := by
      calc _ ≤ ∑ _u ∈ (stageSet h D j).image List.sum,
            (jointMixError (2 * h) h (2 * h) +
              ∑' s', if 5 * s' < 9 * h ∨ 3 * h < s' then shellProb h s' else 0) :=
            Finset.sum_le_sum hinner
        _ = (((stageSet h D j).image List.sum).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((3 * n + 1 : ℕ) : ℝ) * _ := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast himg_card)
            exact add_nonneg (tsum_nonneg fun _ => mul_nonneg (by norm_num) (fineTV_nonneg _ _ _))
              (tsum_nonneg fun _ => by split_ifs <;> [exact shellProb_nonneg h _; exact le_rfl])
    calc ((h : ℝ) ^ D + 2) * ∑ u ∈ (stageSet h D j).image List.sum, _
        ≤ ((h : ℝ) ^ D + 2) * (((3 * n + 1 : ℕ) : ℝ) * _) :=
          mul_le_mul_of_nonneg_left hsum_u (by positivity)
      _ = ((h : ℝ) ^ D + 2) * ((3 * n + 1 : ℕ) : ℝ) * _ := by ring

/-- **Final-Stage Free-Tail Transition for Lemma A3:**
stepping from `stageDensity h D (100*(h-1))` to the full restricted probability at precision `n + K`. -/
theorem stageDensity_final_bound {h D K : ℕ} (hh : 1 ≤ h) (hD : 1 ≤ D) (hK : K ≤ h ^ 2) :
    ∃ E : ℕ → ℝ, (∀ s, 0 ≤ E s) ∧
      (∀ s (z : ZMod (3 ^ (101 * h ^ 2 + K))),
        stageDensity h D (100 * (h - 1)) s
          (coarseProjLe (by
            have : (100 + 100 * (h - 1)) * h = 100 * h ^ 2 := by zify [hh]; ring
            nlinarith : (100 + 100 * (h - 1)) * h + h ≤ 101 * h ^ 2 + K) z) -
          (3 : ℝ) ^ (101 * h ^ 2 + K) * (1 / 2 : ℝ) ^ s *
            (((wordShell (101 * h ^ 2) s).filter
              (fun w => realBackOffset w ≤ ((101 * h ^ 2 : ℕ) : ℝ) ^ D ∧ backPoint (101 * h ^ 2 + K) w = z)).card : ℝ) ≤
          E s) ∧
      ∑ s ∈ Finset.range (3 * (101 * h ^ 2) + 1), E s ≤
        ((h : ℝ) ^ D + 2) * ((3 * (101 * h ^ 2) + 1 : ℕ) : ℝ) *
          jointMixError (h ^ 2 + K) h (h ^ 2) := by
  set n := 101 * h ^ 2
  set J := 100 * (h - 1)
  set dJ := (100 + J) * h
  have hdJ_eq : dJ = 100 * h ^ 2 := by dsimp only [dJ, J]; zify [hh]; ring
  have hrem_eq : n - dJ = h ^ 2 := by dsimp only [n]; omega
  have hmod_eq : dJ + (h ^ 2 + K) = n + K := by dsimp only [n]; omega
  have hh_le_q : h ≤ h ^ 2 + K := by nlinarith
  -- Error function on `ZMod (3^(h^2 + K))`: `H t y = R_h^{h^2, t}(proj y) - R_{h^2+K}^{h^2, t}(y)`
  let H (t : ℕ) (y : ZMod (3 ^ (h ^ 2 + K))) : ℝ :=
    jointDensity h (h ^ 2) t (coarseProjLe hh_le_q y) - jointDensity (h ^ 2 + K) (h ^ 2) t y
  let E (s : ℕ) : ℝ :=
    ((h : ℝ) ^ D + 2) * ∑ u ∈ (stageSet h D J).image List.sum,
      if u ≤ s then haarMean (h ^ 2 + K) (fun y => |H (s - u) y|) else 0
  refine ⟨E, fun s => mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => by
    split_ifs <;> [exact haarMean_nonneg fun _ => abs_nonneg _; exact le_rfl]), ?_, ?_⟩
  · intro s z
    let z' : ZMod (3 ^ (dJ + (h ^ 2 + K))) := coarseProjLe (by omega : dJ + (h ^ 2 + K) ≤ n + K) z
    let f (u : ℕ) (y : ZMod (3 ^ (h ^ 2 + K))) : ℝ := if u ≤ s then H (s - u) y else 0
    -- Lift `stageDensity` and compare with `∑_{w ∈ stageSet h D J} T_w (R_{h^2+K}^{h^2, s - w.sum}) z'`
    have hlift_eq :
        stageDensity h D J s (coarseProjLe (by omega : dJ + h ≤ n + K) z) =
        ∑ w ∈ stageSet h D J, wordTransport dJ (h ^ 2 + K) w
          (fun y => if w.sum ≤ s then jointDensity h (h ^ 2) (s - w.sum) (coarseProjLe hh_le_q y) else 0) z' := by
      unfold stageDensity
      refine Finset.sum_congr rfl fun w _ => ?_
      have hlift := wordTransport_lift (d := dJ) hh_le_q w
        (if w.sum ≤ s then jointDensity h (n - dJ) (s - w.sum) else fun _ => 0) z'
      have hcomp : coarseProjLe (by omega : dJ + h ≤ dJ + (h ^ 2 + K)) z' =
          coarseProjLe (by omega : dJ + h ≤ n + K) z := by
        dsimp only [z']; exact coarseProjLe_comp _ _ z
      rw [hcomp] at hlift
      rw [← hlift, hrem_eq]
      congr 1; funext y; split_ifs <;> rfl
    -- Lower bound the restricted probability by `∑_{w ∈ stageSet h D J} T_w (R_{h^2+K}^{h^2, s - w.sum}) z'`
    have hfin_le :
        ∑ w ∈ stageSet h D J, wordTransport dJ (h ^ 2 + K) w
          (fun y => if w.sum ≤ s then jointDensity (h ^ 2 + K) (h ^ 2) (s - w.sum) y else 0) z' ≤
        (3 : ℝ) ^ (n + K) * (1 / 2 : ℝ) ^ s *
          (((wordShell n s).filter
            (fun w => realBackOffset w ≤ (n : ℝ) ^ D ∧ backPoint (n + K) w = z)).card : ℝ) := by
      -- Every `w ∈ stageSet h D J` and `v ∈ wordShell (h^2) (s - w.sum)` produces `w ++ v ∈ wordShell n s` with `realBackOffset ≤ n^D`!
      have hsum_terms :
          ∑ w ∈ stageSet h D J, wordTransport dJ (h ^ 2 + K) w
            (fun y => if w.sum ≤ s then jointDensity (h ^ 2 + K) (h ^ 2) (s - w.sum) y else 0) z' =
          (3 : ℝ) ^ (n + K) * (1 / 2 : ℝ) ^ s *
            ∑ w ∈ stageSet h D J, if w.sum ≤ s then
              (((wordShell (h ^ 2) (s - w.sum)).filter (fun v => backPoint (n + K) (w ++ v) = z)).card : ℝ)
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hwlen : w.length = dJ := (stageSet_spec hh J (by omega) w hw).1
        by_cases hws : w.sum ≤ s
        · simp only [hws, ↓reduceIte]
          have hbp_eq : ∀ v : List ℕ,
              (backPoint (n + K) (w ++ v) = z) ↔ (wordAffine dJ (h ^ 2 + K) w (backPoint (h ^ 2 + K) v) = z') := by
            intro v
            have h1 : coarseProjLe (by omega : dJ + (h ^ 2 + K) ≤ n + K) (backPoint (n + K) (w ++ v)) =
                wordAffine dJ (h ^ 2 + K) w (backPoint (h ^ 2 + K) v) := by
              rw [coarseProjLe_backPoint, backPoint_append, hwlen]
              unfold wordAffine
              congr 1
              have hproj : coarseProjLe (by omega : h ^ 2 + K ≤ dJ + (h ^ 2 + K))
                  (backPoint (dJ + (h ^ 2 + K)) v - ((backPoint (h ^ 2 + K) v).val : ZMod (3 ^ (dJ + (h ^ 2 + K))))) = 0 := by
                rw [map_sub, coarseProjLe_backPoint, map_natCast, ZMod.natCast_zmod_val, sub_self]
              have hdvd : 3 ^ (h ^ 2 + K) ∣ (backPoint (dJ + (h ^ 2 + K)) v - ((backPoint (h ^ 2 + K) v).val : ZMod (3 ^ (dJ + (h ^ 2 + K))))).val := by
                rw [coarseProjLe_val_cast, ZMod.natCast_eq_zero_iff] at hproj; exact hproj
              rcases hdvd with ⟨k, hk⟩
              have hsub : backPoint (dJ + (h ^ 2 + K)) v - ((backPoint (h ^ 2 + K) v).val : ZMod (3 ^ (dJ + (h ^ 2 + K)))) =
                  (3 : ZMod (3 ^ (dJ + (h ^ 2 + K)))) ^ (h ^ 2 + K) * (k : ZMod (3 ^ (dJ + (h ^ 2 + K)))) := by
                rw [← ZMod.natCast_zmod_val (_ - _), hk]; push_cast; rfl
              have h3zero : (3 : ZMod (3 ^ (dJ + (h ^ 2 + K)))) ^ dJ * (3 : ZMod (3 ^ (dJ + (h ^ 2 + K)))) ^ (h ^ 2 + K) = 0 := by
                rw [← pow_add]
                simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ (dJ + (h ^ 2 + K)))
              linear_combination (3 : ZMod (3 ^ (dJ + (h ^ 2 + K)))) ^ dJ * ((2 : ZMod (3 ^ (dJ + (h ^ 2 + K))))⁻¹) ^ w.sum * hsub +
                ((2 : ZMod (3 ^ (dJ + (h ^ 2 + K))))⁻¹) ^ w.sum * (k : ZMod (3 ^ (dJ + (h ^ 2 + K)))) * h3zero
            constructor
            · intro h; rw [← h1, h]
            · intro heq
              have hle_a : dJ + (h ^ 2 + K) ≤ n + K := by omega
              have hle_b : n + K ≤ dJ + (h ^ 2 + K) := by omega
              have h2 : coarseProjLe hle_a (backPoint (n + K) (w ++ v)) =
                  coarseProjLe hle_a z := h1.trans heq
              have h3 := congrArg (coarseProjLe hle_b) h2
              rw [coarseProjLe_comp, coarseProjLe_comp, coarseProjLe_val_cast, coarseProjLe_val_cast,
                ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h3
              exact h3
          by_cases hex : ∃ y : ZMod (3 ^ (h ^ 2 + K)), wordAffine dJ (h ^ 2 + K) w y = z'
          · rcases hex with ⟨y, hy⟩
            rw [← hy, wordTransport_apply]
            have hfilt_eq : (wordShell (h ^ 2) (s - w.sum)).filter (fun v => backPoint (n + K) (w ++ v) = z) =
                (wordShell (h ^ 2) (s - w.sum)).filter (fun v => backPoint (h ^ 2 + K) v = y) := by
              ext v; simp only [Finset.mem_filter, hbp_eq, ← hy]
              exact ⟨fun ⟨hm, ha⟩ => ⟨hm, wordAffine_inj _ _ _ ha⟩, fun ⟨hm, ha⟩ => ⟨hm, congrArg _ ha⟩⟩
            rw [hfilt_eq]
            unfold wordWeight jointDensity jointLaw
            rw [hwlen, ← hmod_eq, pow_add]
            have hpow2 : (1 / 2 : ℝ) ^ s = (1 / 2 : ℝ) ^ w.sum * (1 / 2 : ℝ) ^ (s - w.sum) := by
              rw [← pow_add, Nat.add_sub_of_le hws]
            rw [hpow2]; ring
          · unfold wordTransport
            simp only [hex, ↓reduceDIte]
            have hempty : (wordShell (h ^ 2) (s - w.sum)).filter (fun v => backPoint (n + K) (w ++ v) = z) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro v _ hv
              exact hex ⟨backPoint (h ^ 2 + K) v, (hbp_eq v).mp hv⟩
            rw [hempty]; simp
        · simp only [hws, ↓reduceIte, mul_zero]
          unfold wordTransport; split_ifs <;> ring
      rw [hsum_terms]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      -- Biunion over `w ∈ stageSet h D J` with `w.sum ≤ s` maps injectively into the filtered `wordShell n s`
      let S_w (w : List ℕ) : Finset (List ℕ) :=
        if w.sum ≤ s then
          ((wordShell (h ^ 2) (s - w.sum)).filter (fun v => backPoint (n + K) (w ++ v) = z)).image (fun v => w ++ v)
        else ∅
      have hpw : (stageSet h D J : Set (List ℕ)).PairwiseDisjoint S_w := by
        intro w₁ hw₁ w₂ hw₂ hne
        dsimp only [Function.onFun, S_w]
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        split_ifs at hu₁ hu₂
        · rcases Finset.mem_image.mp hu₁ with ⟨v₁, _, rfl⟩
          rcases Finset.mem_image.mp hu₂ with ⟨v₂, _, heq⟩
          have hl1 := (stageSet_spec hh J (by omega) w₁ hw₁).1
          have hl2 := (stageSet_spec hh J (by omega) w₂ hw₂).1
          exact hne (List.append_inj heq.symm (hl1.trans hl2.symm)).1
        all_goals simp at hu₁ hu₂
      have hsub : (stageSet h D J).biUnion S_w ⊆
          (wordShell n s).filter (fun w => realBackOffset w ≤ (n : ℝ) ^ D ∧ backPoint (n + K) w = z) := by
        intro u hu
        rcases Finset.mem_biUnion.mp hu with ⟨w, hw, hu'⟩
        dsimp only [S_w] at hu'
        split_ifs at hu' with hws
        · rcases Finset.mem_image.mp hu' with ⟨v, hv, rfl⟩
          rcases Finset.mem_filter.mp hv with ⟨hvs, hbp⟩
          rcases mem_wordShell.mp hvs with ⟨hvlen, hvpos, hvsum⟩
          rcases stageSet_spec hh J (by omega) w hw with ⟨hwlen, hwpos, _, _, _, _⟩
          have hw_off := stageSet_offset_le hh (by omega) hw
          have hw_wt := stageSet_final_weight hh hw
          have hv_off : realBackOffset v ≤ (2 : ℝ) ^ (h ^ 2) := by
            rw [← hvlen]; exact realBackOffset_le_two_pow hvpos
          have hoff_uv : realBackOffset (w ++ v) ≤ (n : ℝ) ^ D := by
            rw [realBackOffset_append]
            have hterm : ((3 : ℝ) ^ w.length * (1 / 2 : ℝ) ^ w.sum) * realBackOffset v ≤ 1 / 2 := by
              have hweq : (3 : ℝ) ^ w.length * (1 / 2 : ℝ) ^ w.sum = wordWeight w := rfl
              rw [hweq]
              calc wordWeight w * realBackOffset v
                  ≤ (1 / 2 : ℝ) ^ (20 * h ^ 2) * (2 : ℝ) ^ (h ^ 2) :=
                    mul_le_mul hw_wt hv_off (realBackOffset_nonneg v) (by positivity)
                _ = (1 / 2 : ℝ) ^ (19 * h ^ 2) * ((1 / 2 : ℝ) ^ (h ^ 2) * (2 : ℝ) ^ (h ^ 2)) := by
                    rw [show 20 * h ^ 2 = 19 * h ^ 2 + h ^ 2 by omega, pow_add]; ring
                _ = (1 / 2 : ℝ) ^ (19 * h ^ 2) := by rw [← mul_pow]; norm_num
                _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
                _ = 1 / 2 := pow_one _
            have hpow_le : (h : ℝ) ^ D + 1 ≤ (n : ℝ) ^ D := by
              have hn_ge : (h : ℝ) + 1 ≤ (n : ℝ) := by
                have : h + 1 ≤ 101 * h ^ 2 := by nlinarith
                exact_mod_cast this
              have h1 : ∀ d : ℕ, 1 ≤ d → (h : ℝ) ^ d + 1 ≤ ((h : ℝ) + 1) ^ d := by
                intro d
                induction d with
                | zero => intro hd0; omega
                | succ d' ih' =>
                  intro _
                  cases d' with
                  | zero => simp
                  | succ d'' =>
                    have hih := ih' (Nat.succ_pos _)
                    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
                    calc (h : ℝ) ^ (d'' + 2) + 1
                        = (h : ℝ) ^ (d'' + 1) * (h : ℝ) + 1 := by rw [pow_succ]
                      _ ≤ ((h : ℝ) ^ (d'' + 1) + 1) * ((h : ℝ) + 1) := by
                          nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) h) (d'' + 1)]
                      _ ≤ ((h : ℝ) + 1) ^ (d'' + 1) * ((h : ℝ) + 1) :=
                          mul_le_mul_of_nonneg_right hih (by positivity)
                      _ = ((h : ℝ) + 1) ^ (d'' + 2) := (pow_succ _ _).symm
              exact (h1 D hD).trans (pow_le_pow_left₀ (by positivity) hn_ge D)
            linarith
          refine Finset.mem_filter.mpr ⟨mem_wordShell.mpr ⟨?_, ?_, ?_⟩, hoff_uv, hbp⟩
          · rw [List.length_append, hwlen, hvlen]; dsimp only [n]; omega
          · intro e he; rcases List.mem_append.mp he with he | he
            · exact hwpos e he
            · exact hvpos e he
          · rw [List.sum_append, hvsum]; omega
        · simp at hu'
      have hcard_eq : ((stageSet h D J).biUnion S_w).card =
          ∑ w ∈ stageSet h D J, if w.sum ≤ s then
            ((wordShell (h ^ 2) (s - w.sum)).filter (fun v => backPoint (n + K) (w ++ v) = z)).card
          else 0 := by
        rw [Finset.card_biUnion hpw]
        refine Finset.sum_congr rfl fun w _ => ?_
        dsimp only [S_w]
        split_ifs
        · exact Finset.card_image_of_injective _ (List.append_right_injective w)
        · simp
      have hnat_le := Finset.card_le_card hsub
      rw [hcard_eq] at hnat_le
      have hreal_le : ((∑ w ∈ stageSet h D J, if w.sum ≤ s then
          ((wordShell (h ^ 2) (s - w.sum)).filter (fun v => backPoint (n + K) (w ++ v) = z)).card
        else 0 : ℕ) : ℝ) ≤
        (((wordShell n s).filter (fun w => realBackOffset w ≤ (n : ℝ) ^ D ∧ backPoint (n + K) w = z)).card : ℝ) := by
        exact_mod_cast hnat_le
      simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero] using hreal_le
    -- Apply Lemma A2 to `stageDensity - ∑ T_w R_{h^2+K}`
    have hA2 := grouped_transport_sup_bound dJ (h ^ 2 + K) (stageSet h D J)
      (fun w hw => (stageSet_spec hh J (by omega) w hw).1)
      (fun w hw => (stageSet_spec hh J (by omega) w hw).2.1)
      (F := (h : ℝ) ^ D + 1 / 2) (Ω := (1 / 2 : ℝ) ^ (20 * h ^ 2)) (by positivity) (by positivity)
      (fun w hw => stageSet_offset_le hh (by omega) hw)
      (fun w hw => stageSet_final_weight hh hw)
      f z'
    have h3Ω : (3 : ℝ) ^ (h ^ 2 + K) * (1 / 2 : ℝ) ^ (20 * h ^ 2) ≤ 1 := by
      have h3le : (3 : ℝ) ^ (h ^ 2 + K) ≤ (3 : ℝ) ^ (2 * h ^ 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (3 : ℝ) ^ (h ^ 2 + K) * (1 / 2 : ℝ) ^ (20 * h ^ 2)
          ≤ (3 : ℝ) ^ (2 * h ^ 2) * (1 / 2 : ℝ) ^ (20 * h ^ 2) :=
            mul_le_mul_of_nonneg_right h3le (by positivity)
        _ = ((3 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 20) ^ (h ^ 2) := by rw [pow_mul, pow_mul, ← mul_pow]
        _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hcoeff : ((h : ℝ) ^ D + 1 / 2) + (3 : ℝ) ^ (h ^ 2 + K) * (1 / 2 : ℝ) ^ (20 * h ^ 2) ≤ (h : ℝ) ^ D + 2 := by
      linarith
    have hdiff_eq :
        stageDensity h D J s (coarseProjLe (by omega : dJ + h ≤ n + K) z) -
          ∑ w ∈ stageSet h D J, wordTransport dJ (h ^ 2 + K) w
            (fun y => if w.sum ≤ s then jointDensity (h ^ 2 + K) (h ^ 2) (s - w.sum) y else 0) z' =
        ∑ w ∈ stageSet h D J, wordTransport dJ (h ^ 2 + K) w (f w.sum) z' := by
      rw [hlift_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← wordTransport_sub]
      congr 1; funext y; dsimp only [f, H]; split_ifs <;> ring
    have hsum_eq : ∑ u ∈ (stageSet h D J).image List.sum, haarMean (h ^ 2 + K) (fun y => |f u y|) =
        ∑ u ∈ (stageSet h D J).image List.sum, if u ≤ s then haarMean (h ^ 2 + K) (fun y => |H (s - u) y|) else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [f]; split_ifs
      · rfl
      · simp [haarMean]
    have hle1 : stageDensity h D J s (coarseProjLe (by omega : dJ + h ≤ n + K) z) -
        ∑ w ∈ stageSet h D J, wordTransport dJ (h ^ 2 + K) w
          (fun y => if w.sum ≤ s then jointDensity (h ^ 2 + K) (h ^ 2) (s - w.sum) y else 0) z' ≤ E s := by
      rw [hdiff_eq]
      calc ∑ w ∈ stageSet h D J, wordTransport dJ (h ^ 2 + K) w (f w.sum) z'
          ≤ |∑ w ∈ stageSet h D J, wordTransport dJ (h ^ 2 + K) w (f w.sum) z'| := le_abs_self _
        _ ≤ _ := hA2
        _ ≤ ((h : ℝ) ^ D + 2) * ∑ u ∈ (stageSet h D J).image List.sum, haarMean (h ^ 2 + K) (fun y => |f u y|) :=
            mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun _ _ => haarMean_nonneg fun _ => abs_nonneg _)
        _ = E s := by rw [hsum_eq]
    linarith
  · -- Part 2: Bound `∑_{s ≤ 3n} E s`
    dsimp only [E]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have himg_card : ((stageSet h D J).image List.sum).card ≤ 3 * n + 1 := by
      have hsub : (stageSet h D J).image List.sum ⊆ Finset.range (3 * n + 1) := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
        have hw3 := (stageSet_spec hh J (by omega) w hw).2.2.2.1
        rw [Finset.mem_range]; omega
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
    have hH_tv : ∀ t : ℕ, haarMean (h ^ 2 + K) (fun y => |H t y|) =
        2 * fineTV (h ^ 2 + K) h (fun z => (jointLaw (h ^ 2 + K) (h ^ 2) t z : ℂ)) := by
      intro t
      rw [two_mul_fineTV_jointLaw_le hh_le_q (h ^ 2) t]
      unfold haarMean
      rw [zpow_neg, zpow_natCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [H, jointDensity]
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ (h ^ 2 + K) := by positivity
      have hpow : (3 : ℝ) ^ (h ^ 2 + K) = (3 : ℝ) ^ h * (3 : ℝ) ^ (h ^ 2 + K - h) := by
        rw [← pow_add, Nat.add_sub_of_le hh_le_q]
      rw [← abs_of_pos (inv_pos.mpr h3pos), ← abs_mul, abs_sub_comm, mul_sub]
      congr 1
      rw [inv_mul_cancel_left₀ h3pos.ne', hpow]
      have h3h : (3 : ℝ) ^ h ≠ 0 := by positivity
      have h3d : (3 : ℝ) ^ (h ^ 2 + K - h) ≠ 0 := by positivity
      field_simp
    have hinner : ∀ u ∈ (stageSet h D J).image List.sum,
        ∑ s ∈ Finset.range (3 * n + 1), (if u ≤ s then haarMean (h ^ 2 + K) (fun y => |H (s - u) y|) else 0) ≤
          jointMixError (h ^ 2 + K) h (h ^ 2) := by
      intro u _
      rw [← Finset.sum_filter]
      calc ∑ s ∈ (Finset.range (3 * n + 1)).filter (fun s => u ≤ s), haarMean (h ^ 2 + K) (fun y => |H (s - u) y|)
          = ∑ t ∈ ((Finset.range (3 * n + 1)).filter (fun s => u ≤ s)).image (fun s => s - u),
              haarMean (h ^ 2 + K) (fun y => |H t y|) := by
            rw [Finset.sum_image]
            intro a ha b hb heq
            have ha' : u ≤ a := (Finset.mem_filter.mp ha).2
            have hb' : u ≤ b := (Finset.mem_filter.mp hb).2
            dsimp only at heq; omega
        _ = ∑ t ∈ ((Finset.range (3 * n + 1)).filter (fun s => u ≤ s)).image (fun s => s - u),
              2 * fineTV (h ^ 2 + K) h (fun z => (jointLaw (h ^ 2 + K) (h ^ 2) t z : ℂ)) :=
            Finset.sum_congr rfl fun t _ => hH_tv t
        _ ≤ jointMixError (h ^ 2 + K) h (h ^ 2) :=
            (jointMixError_summable hh_le_q).sum_le_tsum _ (fun _ _ => mul_nonneg (by norm_num) (fineTV_nonneg _ _ _))
    have hsum_u : ∑ u ∈ (stageSet h D J).image List.sum,
        ∑ s ∈ Finset.range (3 * n + 1), (if u ≤ s then haarMean (h ^ 2 + K) (fun y => |H (s - u) y|) else 0) ≤
        ((3 * n + 1 : ℕ) : ℝ) * jointMixError (h ^ 2 + K) h (h ^ 2) := by
      calc _ ≤ ∑ _u ∈ (stageSet h D J).image List.sum, jointMixError (h ^ 2 + K) h (h ^ 2) :=
            Finset.sum_le_sum hinner
        _ = (((stageSet h D J).image List.sum).card : ℝ) * jointMixError (h ^ 2 + K) h (h ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((3 * n + 1 : ℕ) : ℝ) * jointMixError (h ^ 2 + K) h (h ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast himg_card)
              (tsum_nonneg fun _ => mul_nonneg (by norm_num) (fineTV_nonneg _ _ _))
    calc ((h : ℝ) ^ D + 2) * ∑ u ∈ (stageSet h D J).image List.sum, _
        ≤ ((h : ℝ) ^ D + 2) * (((3 * n + 1 : ℕ) : ℝ) * jointMixError (h ^ 2 + K) h (h ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_u (by positivity)
      _ = ((h : ℝ) ^ D + 2) * ((3 * n + 1 : ℕ) : ℝ) * jointMixError (h ^ 2 + K) h (h ^ 2) := by ring

/-- **Lemma A3 (Common Short-Cylinder Minorant):**
for every `A : ℕ` and `θ ∈ [0, 1)`, there exist `D ≥ 1`, `C > 0`, and `h₀ ≥ 2` such that for every
`h ≥ h₀` and every `K ≤ (101 * h^2)^θ`, putting `n = 101 * h^2` and `p = 101 * h`, there exists
a family `g : ℕ → ZMod (3^p) → ℝ` of nonnegative functions vanishing on multiples of `3` and outside
`9 * n / 5 ≤ s ≤ 3 * n`, satisfying both:
1. Uniform pointwise lift lower bound at precision `n + K` (with real-offset cutoff `β_n ≤ n^D`), and
2. Almost full total Haar mass `∑_{s ∈ Icc (9*n/5) (3*n)} ⟨g_s⟩_p ≥ 1 - C / n^A`. -/
theorem common_short_cylinder_minorant (A : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ (D : ℕ) (C : ℝ) (h₀ : ℕ), 1 ≤ D ∧ 0 < C ∧ 2 ≤ h₀ ∧
      ∀ (h : ℕ), h₀ ≤ h → ∀ (K : ℕ), (K : ℝ) ≤ ((101 * h ^ 2 : ℕ) : ℝ) ^ θ →
        ∃ g : ℕ → ZMod (3 ^ (101 * h)) → ℝ,
          (∀ s z, 0 ≤ g s z) ∧
          (∀ s z, 3 ∣ z.val → g s z = 0) ∧
          (∀ s z, ¬ (9 * (101 * h ^ 2) ≤ 5 * s ∧ s ≤ 3 * (101 * h ^ 2)) → g s z = 0) ∧
          (∀ s (z : ZMod (3 ^ (101 * h ^ 2 + K))),
            g s (coarseProjLe (by
              have : h ≤ h ^ 2 := Nat.le_self_pow (by decide) h
              nlinarith : 101 * h ≤ 101 * h ^ 2 + K) z) ≤
              (3 : ℝ) ^ (101 * h ^ 2 + K) * (1 / 2 : ℝ) ^ s *
                (((wordShell (101 * h ^ 2) s).filter
                  (fun w => realBackOffset w ≤ ((101 * h ^ 2 : ℕ) : ℝ) ^ D ∧
                    backPoint (101 * h ^ 2 + K) w = z)).card : ℝ)) ∧
          1 - C / ((101 * h ^ 2 : ℕ) : ℝ) ^ A ≤
            ∑ s ∈ Finset.range (3 * (101 * h ^ 2) + 1), haarMean (101 * h) (g s) := by
  set D := 2 * A + 3
  set θ' : ℝ := (1 + θ) / 2
  have hθ'0 : 0 ≤ θ' := by dsimp only [θ']; linarith
  have hθ'1 : θ' < 1 := by dsimp only [θ']; linarith
  have hθ_lt : θ < θ' := by dsimp only [θ']; linarith
  set B := D + 2 * A + 6
  obtain ⟨C_mix, hCmix, hmix⟩ := joint_affine_sublinear_extra_precision B hθ'0 hθ'1
  obtain ⟨C_e1, hCe1, he1⟩ := exp_decay_le_inv_pow
    (ρ := (10 : ℝ) ^ 9 / ((9 : ℝ) ^ 4 * (11 : ℝ) ^ 5)) (c := 1 / 5)
    (by positivity) (by norm_num) (by norm_num) B
  obtain ⟨C_e2, hCe2, he2⟩ := exp_decay_le_inv_pow
    (ρ := (64 : ℝ) / 75) (c := 1) (by norm_num) (by norm_num) (by norm_num) B
  -- Threshold `h₀` so that `101^θ * (h^2)^θ ≤ (h^2)^θ'` and `(101 * h^2)^θ ≤ h^2` for `h ≥ h₀`
  have hgap : 0 < θ' - θ := by linarith
  set h₀ : ℕ := max 2 (Nat.ceil ((101 : ℝ) ^ (θ / (2 * (θ' - θ)))) + 1)
  have hbig_exp : ∀ h : ℕ, h₀ ≤ h → (101 : ℝ) ^ θ * ((h ^ 2 : ℕ) : ℝ) ^ θ ≤ ((h ^ 2 : ℕ) : ℝ) ^ θ' := by
    intro h hh
    have hh_ge : (101 : ℝ) ^ (θ / (2 * (θ' - θ))) ≤ (h : ℝ) := by
      have h1 : Nat.ceil ((101 : ℝ) ^ (θ / (2 * (θ' - θ)))) ≤ h :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hh)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hpow : (101 : ℝ) ^ θ ≤ ((h ^ 2 : ℕ) : ℝ) ^ (θ' - θ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hh_ge (show 0 ≤ 2 * (θ' - θ) by linarith)
      rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ (by linarith : 2 * (θ' - θ) ≠ 0)] at h1
      refine h1.trans_eq ?_
      rw [Nat.cast_pow, ← Real.rpow_natCast (h : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg h)]
      push_cast; rfl
    have hh2_pos : (0 : ℝ) < ((h ^ 2 : ℕ) : ℝ) := by
      have : 2 ≤ h := le_trans (le_max_left _ _) hh
      exact_mod_cast (show 0 < h ^ 2 by nlinarith)
    calc (101 : ℝ) ^ θ * ((h ^ 2 : ℕ) : ℝ) ^ θ
        ≤ ((h ^ 2 : ℕ) : ℝ) ^ (θ' - θ) * ((h ^ 2 : ℕ) : ℝ) ^ θ :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = ((h ^ 2 : ℕ) : ℝ) ^ (θ' - θ + θ) := (Real.rpow_add hh2_pos _ _).symm
      _ = ((h ^ 2 : ℕ) : ℝ) ^ θ' := by rw [sub_add_cancel]
  set C_bad : ℝ := (10 / 9 : ℝ) * C_e1 + C_e2
  set C_err : ℝ := 101 ^ A * (100 / 3 + 2 * C_bad + 100 * 3 * 305 * (C_mix + C_bad) + 3 * 305 * C_mix)
  refine ⟨D, C_err, h₀, by dsimp only [D]; omega, by positivity, le_max_left _ _, ?_⟩
  intro h hh K hKθ
  have hh2 : 2 ≤ h := le_trans (le_max_left _ _) hh
  have hh1 : 1 ≤ h := by omega
  set n := 101 * h ^ 2
  set p := 101 * h
  set J := 100 * (h - 1)
  have hK_le_h2θ' : (K : ℝ) ≤ ((h ^ 2 : ℕ) : ℝ) ^ θ' := by
    calc (K : ℝ) ≤ ((101 * h ^ 2 : ℕ) : ℝ) ^ θ := hKθ
      _ = (101 : ℝ) ^ θ * ((h ^ 2 : ℕ) : ℝ) ^ θ := by
          rw [Nat.cast_mul, Real.mul_rpow (by norm_num) (by positivity)]; push_cast; rfl
      _ ≤ ((h ^ 2 : ℕ) : ℝ) ^ θ' := hbig_exp h hh
  have hK_le_h2 : K ≤ h ^ 2 := by
    have hh2_ge1 : (1 : ℝ) ≤ ((h ^ 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ h ^ 2 by nlinarith)
    have h1 : ((h ^ 2 : ℕ) : ℝ) ^ θ' ≤ ((h ^ 2 : ℕ) : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hh2_ge1 hθ'1.le
    rw [Real.rpow_one] at h1
    exact_mod_cast (hK_le_h2θ'.trans h1)
  have hsteps : ∀ j : ℕ, j < J →
      ∃ E : ℕ → ℝ, (∀ s, 0 ≤ E s) ∧
        (∀ s (x : ZMod (3 ^ ((100 + (j + 1)) * h + h))),
          stageDensity h D j s (coarseProjLe (by nlinarith : (100 + j) * h + h ≤ (100 + (j + 1)) * h + h) x) -
            stageDensity h D (j + 1) s x ≤ E s) ∧
        ∑ s ∈ Finset.range (3 * n + 1), E s ≤
          ((h : ℝ) ^ D + 2) * ((3 * n + 1 : ℕ) : ℝ) *
            (jointMixError (2 * h) h (2 * h) +
              ∑' s', if 5 * s' < 9 * h ∨ 3 * h < s' then shellProb h s' else 0) :=
    fun j hj => stageDensity_step_bound hh1 hj
  choose E_step hEstep_nn hEstep_pt hEstep_sum using hsteps
  obtain ⟨E_fin, hEfin_nn, hEfin_pt, hEfin_sum⟩ := stageDensity_final_bound (D := D) (K := K) hh1 (by dsimp only [D]; omega) hK_le_h2
  let E_tot (s : ℕ) : ℝ := (∑ j ∈ Finset.range J, if hj : j < J then E_step j hj s else 0) + E_fin s
  have hEtot_nn : ∀ s, 0 ≤ E_tot s := fun s =>
    add_nonneg (Finset.sum_nonneg fun j _ => by split_ifs with hj <;> [exact hEstep_nn j hj s; exact le_rfl]) (hEfin_nn s)
  have hp_eq : (100 + 0) * h + h = p := by dsimp only [p]; ring
  let g (s : ℕ) (z : ZMod (3 ^ p)) : ℝ :=
    if 9 * n ≤ 5 * s ∧ s ≤ 3 * n then
      max 0 (stageDensity h D 0 s (coarseProjLe (by omega : (100 + 0) * h + h ≤ p) z) - E_tot s)
    else 0
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · intro s z; dsimp only [g]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
  · intro s z hz
    dsimp only [g]
    split_ifs with hs
    · have hz' : 3 ∣ (coarseProjLe (by omega : (100 + 0) * h + h ≤ p) z).val := by
        rw [coarseProjLe_val_cast, ZMod.val_natCast, show 3 ^ ((100 + 0) * h + h) = 3 ^ p by rw [hp_eq],
          Nat.mod_eq_of_lt z.val_lt]
        exact hz
      rw [stageDensity_zero_of_dvd_three hh1 (by omega) hz']
      have hle0 : 0 - E_tot s ≤ 0 := by linarith [hEtot_nn s]
      exact max_eq_left hle0
    · rfl
  · intro s z hs; simp only [g, n, hs, ↓reduceIte]
  · intro s z
    dsimp only [g]
    split_ifs with hs
    · have h0_le : (100 + 0) * h + h ≤ n + K := by dsimp only [n]; nlinarith
      have htele_stage : ∀ (j : ℕ) (hj : j ≤ J),
          stageDensity h D 0 s (coarseProjLe h0_le z) -
            stageDensity h D j s (coarseProjLe (by
              have hJ : (100 + J) * h = 100 * h ^ 2 := by dsimp only [J]; zify [hh1]; ring
              have : (100 + j) * h ≤ (100 + J) * h := Nat.mul_le_mul_right h (by omega)
              dsimp only [n]; nlinarith : (100 + j) * h + h ≤ n + K) z) ≤
          ∑ i ∈ Finset.range j, if hi : i < J then E_step i hi s else 0 := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          rw [Finset.sum_range_succ]
          have hjJ : j < J := by omega
          simp only [hjJ, ↓reduceDIte]
          have hih := ih (by omega)
          have hstep := hEstep_pt j hjJ s
            (coarseProjLe (by
              have hJ : (100 + J) * h = 100 * h ^ 2 := by dsimp only [J]; zify [hh1]; ring
              have : (100 + (j + 1)) * h ≤ (100 + J) * h := Nat.mul_le_mul_right h (by omega)
              dsimp only [n]; nlinarith : (100 + (j + 1)) * h + h ≤ n + K) z)
          rw [coarseProjLe_comp] at hstep
          linarith
      have htele_J := htele_stage J le_rfl
      have hfin := hEfin_pt s z
      have hcp_0 : coarseProjLe (by omega : (100 + 0) * h + h ≤ p)
          (coarseProjLe (by dsimp only [p, n]; nlinarith : p ≤ n + K) z) =
          coarseProjLe h0_le z := coarseProjLe_comp _ _ z
      rw [hcp_0]
      apply max_le
      · positivity
      · dsimp only [E_tot]; linarith
    · positivity
  · have hmass_lb :
        (∑ s ∈ (Finset.range (3 * n + 1)).filter (fun s => 9 * n ≤ 5 * s),
          haarMean ((100 + 0) * h + h) (stageDensity h D 0 s)) -
        (∑ s ∈ Finset.range (3 * n + 1), E_tot s) ≤
        ∑ s ∈ Finset.range (3 * n + 1), haarMean p (g s) := by
      have hge_s : ∀ s ∈ Finset.range (3 * n + 1),
          (if 9 * n ≤ 5 * s then haarMean ((100 + 0) * h + h) (stageDensity h D 0 s) - E_tot s else 0) ≤
          haarMean p (g s) := by
        intro s hs
        have hs3 : s ≤ 3 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        split_ifs with h9
        · have hmax : ∀ z : ZMod (3 ^ p),
              stageDensity h D 0 s (coarseProjLe (by omega : (100 + 0) * h + h ≤ p) z) - E_tot s ≤ g s z := by
            intro z; dsimp only [g]; simp only [h9, hs3, and_self, ↓reduceIte]; exact le_max_right _ _
          refine (haarMean_mono hmax).trans_eq' ?_
          rw [haarMean_sub, haarMean_const]
          congr 1
          unfold haarMean
          rw [coarseProjLe_sum (by omega : (100 + 0) * h + h ≤ p),
            show p - ((100 + 0) * h + h) = 0 by omega, pow_zero, one_mul,
            show (p : ℤ) = (((100 + 0) * h + h : ℕ) : ℤ) by exact_mod_cast hp_eq.symm]
        · exact haarMean_nonneg fun z => by dsimp only [g]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
      calc (∑ s ∈ (Finset.range (3 * n + 1)).filter (fun s => 9 * n ≤ 5 * s),
              haarMean ((100 + 0) * h + h) (stageDensity h D 0 s)) -
            (∑ s ∈ Finset.range (3 * n + 1), E_tot s)
          ≤ ∑ s ∈ Finset.range (3 * n + 1),
              (if 9 * n ≤ 5 * s then haarMean ((100 + 0) * h + h) (stageDensity h D 0 s) - E_tot s else 0) := by
            rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
            refine Finset.sum_le_sum fun s _ => ?_
            split_ifs
            · exact le_rfl
            · linarith [hEtot_nn s]
        _ ≤ ∑ s ∈ Finset.range (3 * n + 1), haarMean p (g s) := Finset.sum_le_sum hge_s
    have hG0_mean : ∀ s : ℕ, haarMean ((100 + 0) * h + h) (stageDensity h D 0 s) =
        ∑ w ∈ stageSet h D 0, if w.sum ≤ s then (1 / 2 : ℝ) ^ w.sum * shellProb (n - 100 * h) (s - w.sum) else 0 := by
      intro s
      unfold stageDensity
      rw [haarMean_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwlen : w.length = (100 + 0) * h := (stageSet_spec hh1 0 (by omega) w hw).1
      rw [wordTransport_mean hwlen]
      split_ifs
      · rw [jointDensity_mean]
      · simp [haarMean]
    have hG0_mass :
        1 - (100 * (h : ℝ) / (3 * (h : ℝ) ^ D) +
          (∑' s', if 5 * s' < 9 * (100 * h) ∨ 3 * (100 * h) < s' then shellProb (100 * h) s' else 0) +
          (∑' s', if 5 * s' < 9 * n ∨ 3 * n < s' then shellProb n s' else 0)) ≤
        ∑ s ∈ (Finset.range (3 * n + 1)).filter (fun s => 9 * n ≤ 5 * s),
          haarMean ((100 + 0) * h + h) (stageDensity h D 0 s) := by
      have hG0_total :
          ∑ s ∈ (Finset.range (3 * n + 1)).filter (fun s => 9 * n ≤ 5 * s),
            haarMean ((100 + 0) * h + h) (stageDensity h D 0 s) ≥
          (∑ w ∈ stageSet h D 0, (1 / 2 : ℝ) ^ w.sum) -
          (∑' s', if 5 * s' < 9 * n ∨ 3 * n < s' then shellProb n s' else 0) := by
        have hG0_le_shell : ∀ s : ℕ, haarMean ((100 + 0) * h + h) (stageDensity h D 0 s) ≤ shellProb n s := by
          intro s
          rw [hG0_mean s]
          have hnsplit : shellProb n s =
              ∑ s₁ ∈ Finset.range (s + 1), shellProb (100 * h) s₁ * shellProb (n - 100 * h) (s - s₁) := by
            have hn_eq : 100 * h + (n - 100 * h) = n := by
              have : 100 * h ≤ n := by dsimp only [n]; nlinarith
              omega
            conv_lhs => rw [← hn_eq]
            exact shellProb_append (100 * h) (n - 100 * h) s
          rw [hnsplit, ← Finset.sum_filter,
            ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (s + 1)) (g := List.sum)
              (fun w hw => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hw).2))]
          refine Finset.sum_le_sum fun s₁ _ => ?_
          have hsub : ((stageSet h D 0).filter (fun w => w.sum ≤ s)).filter (fun w => w.sum = s₁) ⊆
              wordShell (100 * h) s₁ := fun w hw => by
            rcases Finset.mem_filter.mp hw with ⟨hw1, hws⟩
            have hspec := stageSet_spec hh1 0 (by omega) w (Finset.mem_filter.mp hw1).1
            exact mem_wordShell.mpr ⟨by simpa using hspec.1, hspec.2.1, hws⟩
          have hcongr : ∑ w ∈ ((stageSet h D 0).filter (fun w => w.sum ≤ s)).filter (fun w => w.sum = s₁),
              (1 / 2 : ℝ) ^ w.sum * shellProb (n - 100 * h) (s - w.sum) =
              ∑ _w ∈ ((stageSet h D 0).filter (fun w => w.sum ≤ s)).filter (fun w => w.sum = s₁),
              (1 / 2 : ℝ) ^ s₁ * shellProb (n - 100 * h) (s - s₁) :=
            Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          unfold shellProb
          have hcle : ((((stageSet h D 0).filter (fun w => w.sum ≤ s)).filter (fun w => w.sum = s₁)).card : ℝ) ≤
              ((wordShell (100 * h) s₁).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          have hnn : 0 ≤ (1 / 2 : ℝ) ^ s₁ * shellProb (n - 100 * h) (s - s₁) :=
            mul_nonneg (by positivity) (shellProb_nonneg _ _)
          calc _ ≤ ((wordShell (100 * h) s₁).card : ℝ) * ((1 / 2 : ℝ) ^ s₁ * shellProb (n - 100 * h) (s - s₁)) :=
                mul_le_mul_of_nonneg_right hcle hnn
            _ = (1 / 2 : ℝ) ^ s₁ * ((wordShell (100 * h) s₁).card : ℝ) * shellProb (n - 100 * h) (s - s₁) := by ring
        have hG0_hasSum : HasSum (fun s => haarMean ((100 + 0) * h + h) (stageDensity h D 0 s))
            (∑ w ∈ stageSet h D 0, (1 / 2 : ℝ) ^ w.sum) := by
          simp_rw [hG0_mean]
          refine hasSum_sum fun w _ => ?_
          have hshift : HasSum (fun t => (1 / 2 : ℝ) ^ w.sum * shellProb (n - 100 * h) t)
              ((1 / 2 : ℝ) ^ w.sum) := by
            simpa only [mul_one] using (shellProb_hasSum_one (n - 100 * h)).mul_left ((1 / 2 : ℝ) ^ w.sum)
          rw [← hasSum_nat_add_iff' w.sum]
          have hfin0 : ∑ i ∈ Finset.range w.sum,
              (if w.sum ≤ i then (1 / 2 : ℝ) ^ w.sum * shellProb (n - 100 * h) (i - w.sum) else 0) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hlt : ¬ w.sum ≤ i := by rw [Finset.mem_range] at hi; omega
              simp [hlt]
          rw [hfin0, sub_zero]
          exact hshift.congr_fun fun t => by simp
        have hsplit_tsum :
            ∑' s, haarMean ((100 + 0) * h + h) (stageDensity h D 0 s) =
            (∑ s ∈ (Finset.range (3 * n + 1)).filter (fun s => 9 * n ≤ 5 * s),
              haarMean ((100 + 0) * h + h) (stageDensity h D 0 s)) +
            ∑' s, (if 5 * s < 9 * n ∨ 3 * n < s then haarMean ((100 + 0) * h + h) (stageDensity h D 0 s) else 0) := by
          have hs_all := hG0_hasSum.summable
          have hs_bad : Summable (fun s => if 5 * s < 9 * n ∨ 3 * n < s then haarMean ((100 + 0) * h + h) (stageDensity h D 0 s) else 0) :=
            hs_all.of_nonneg_of_le
              (fun s => by split_ifs <;> [exact haarMean_nonneg (stageDensity_nonneg _ _ _ _); exact le_rfl])
              (fun s => by split_ifs <;> [exact le_rfl; exact haarMean_nonneg (stageDensity_nonneg _ _ _ _)])
          have hs_good : Summable (fun s => if ¬ (5 * s < 9 * n ∨ 3 * n < s) then haarMean ((100 + 0) * h + h) (stageDensity h D 0 s) else 0) :=
            hs_all.of_nonneg_of_le
              (fun s => by by_cases h5 : 5 * s < 9 * n ∨ 3 * n < s <;> [simp only [h5, not_true_eq_false, ↓reduceIte, le_rfl]; (simp only [h5, not_false_eq_true, ↓reduceIte]; exact haarMean_nonneg (stageDensity_nonneg _ _ _ _))])
              (fun s => by by_cases h5 : 5 * s < 9 * n ∨ 3 * n < s <;> [ (simp only [h5, not_true_eq_false, ↓reduceIte]; exact haarMean_nonneg (stageDensity_nonneg _ _ _ _)); simp only [h5, not_false_eq_true, ↓reduceIte, le_rfl]])
          have hadd_fn : (fun s => haarMean ((100 + 0) * h + h) (stageDensity h D 0 s)) =
              (fun s => (if ¬ (5 * s < 9 * n ∨ 3 * n < s) then haarMean ((100 + 0) * h + h) (stageDensity h D 0 s) else 0) +
                (if 5 * s < 9 * n ∨ 3 * n < s then haarMean ((100 + 0) * h + h) (stageDensity h D 0 s) else 0)) := by
            funext s; by_cases h5 : 5 * s < 9 * n ∨ 3 * n < s <;> simp [h5]
          conv_lhs => rw [hadd_fn]
          rw [Summable.tsum_add hs_good hs_bad]
          congr 1
          rw [tsum_eq_sum (s := (Finset.range (3 * n + 1)).filter (fun s => 9 * n ≤ 5 * s))]
          · refine Finset.sum_congr rfl fun s hs => ?_
            simp only [Finset.mem_filter, Finset.mem_range] at hs
            have hok : ¬ (5 * s < 9 * n ∨ 3 * n < s) := by omega
            simp [hok]
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_range] at hs
            have hbad : 5 * s < 9 * n ∨ 3 * n < s := by omega
            simp [hbad]
        have hbad_le : ∑' s, (if 5 * s < 9 * n ∨ 3 * n < s then haarMean ((100 + 0) * h + h) (stageDensity h D 0 s) else 0) ≤
            ∑' s, (if 5 * s < 9 * n ∨ 3 * n < s then shellProb n s else 0) := by
          have hs_bad1 : Summable (fun s => if 5 * s < 9 * n ∨ 3 * n < s then haarMean ((100 + 0) * h + h) (stageDensity h D 0 s) else 0) :=
            hG0_hasSum.summable.of_nonneg_of_le
              (fun s => by split_ifs <;> [exact haarMean_nonneg (stageDensity_nonneg _ _ _ _); exact le_rfl])
              (fun s => by split_ifs <;> [exact le_rfl; exact haarMean_nonneg (stageDensity_nonneg _ _ _ _)])
          have hs_bad2 : Summable (fun s => if 5 * s < 9 * n ∨ 3 * n < s then shellProb n s else 0) :=
            (shellProb_summable n).of_nonneg_of_le
              (fun s => by split_ifs <;> [exact shellProb_nonneg n s; exact le_rfl])
              (fun s => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg n s])
          exact hs_bad1.tsum_le_tsum (fun s => by split_ifs <;> [exact hG0_le_shell s; exact le_rfl]) hs_bad2
        rw [hG0_hasSum.tsum_eq] at hsplit_tsum
        linarith
      have hΓ0_mass :
          1 - (100 * (h : ℝ) / (3 * (h : ℝ) ^ D) +
            ∑' s', if 5 * s' < 9 * (100 * h) ∨ 3 * (100 * h) < s' then shellProb (100 * h) s' else 0) ≤
          ∑ w ∈ stageSet h D 0, (1 / 2 : ℝ) ^ w.sum := by
        have hgb_sum : ∑ w ∈ goodBlock (100 * h), (1 / 2 : ℝ) ^ w.sum =
            1 - ∑' s', if 5 * s' < 9 * (100 * h) ∨ 3 * (100 * h) < s' then shellProb (100 * h) s' else 0 := by
          have hgood_eq : ∑ w ∈ goodBlock (100 * h), (1 / 2 : ℝ) ^ w.sum =
              ∑ s ∈ (Finset.range (3 * (100 * h) + 1)).filter (fun s => 9 * (100 * h) ≤ 5 * s),
                shellProb (100 * h) s := by
            rw [← Finset.sum_fiberwise_of_maps_to
              (t := (Finset.range (3 * (100 * h) + 1)).filter (fun s => 9 * (100 * h) ≤ 5 * s))
              (g := List.sum)
              (fun w hw => by
                rcases mem_goodBlock.mp hw with ⟨_, _, h9, h3⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h9⟩)]
            refine Finset.sum_congr rfl fun s hs => ?_
            simp only [Finset.mem_filter, Finset.mem_range] at hs
            have hset : (goodBlock (100 * h)).filter (fun w => w.sum = s) = wordShell (100 * h) s := by
              ext w; simp only [Finset.mem_filter, mem_goodBlock, mem_wordShell]
              constructor
              · rintro ⟨⟨hl, hp, _, _⟩, he⟩; exact ⟨hl, hp, he⟩
              · rintro ⟨hl, hp, he⟩; exact ⟨⟨hl, hp, by omega, by omega⟩, he⟩
            rw [hset]
            have hcongr : ∑ w ∈ wordShell (100 * h) s, (1 / 2 : ℝ) ^ w.sum =
                ∑ _w ∈ wordShell (100 * h) s, (1 / 2 : ℝ) ^ s :=
              Finset.sum_congr rfl fun w hw => by rw [(mem_wordShell.mp hw).2.2]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
          rw [hgood_eq]
          have h1 := shellProb_tsum_eq_one (100 * h)
          have hs_bad : Summable (fun s => if 5 * s < 9 * (100 * h) ∨ 3 * (100 * h) < s then shellProb (100 * h) s else 0) :=
            (shellProb_summable _).of_nonneg_of_le
              (fun s => by split_ifs <;> [exact shellProb_nonneg _ s; exact le_rfl])
              (fun s => by split_ifs <;> [exact le_rfl; exact shellProb_nonneg _ s])
          have hs_good : Summable (fun s => if ¬ (5 * s < 9 * (100 * h) ∨ 3 * (100 * h) < s) then shellProb (100 * h) s else 0) :=
            (shellProb_summable (100 * h)).of_nonneg_of_le
              (fun s => by by_cases h5 : 5 * s < 9 * (100 * h) ∨ 3 * (100 * h) < s <;> [simp only [h5, not_true_eq_false, ↓reduceIte, le_rfl]; (simp only [h5, not_false_eq_true, ↓reduceIte]; exact shellProb_nonneg (100 * h) s)])
              (fun s => by by_cases h5 : 5 * s < 9 * (100 * h) ∨ 3 * (100 * h) < s <;> [(simp only [h5, not_true_eq_false, ↓reduceIte]; exact shellProb_nonneg (100 * h) s); simp only [h5, not_false_eq_true, ↓reduceIte, le_rfl]])
          have hadd_fn : shellProb (100 * h) =
              fun s => (if ¬ (5 * s < 9 * (100 * h) ∨ 3 * (100 * h) < s) then shellProb (100 * h) s else 0) +
                (if 5 * s < 9 * (100 * h) ∨ 3 * (100 * h) < s then shellProb (100 * h) s else 0) := by
            funext s; by_cases h5 : 5 * s < 9 * (100 * h) ∨ 3 * (100 * h) < s <;> simp [h5]
          have hsum_split : (1 : ℝ) = (∑ s ∈ (Finset.range (3 * (100 * h) + 1)).filter (fun s => 9 * (100 * h) ≤ 5 * s),
              shellProb (100 * h) s) +
              ∑' s, if 5 * s < 9 * (100 * h) ∨ 3 * (100 * h) < s then shellProb (100 * h) s else 0 := by
            rw [← h1]
            conv_lhs => rw [hadd_fn]
            rw [Summable.tsum_add hs_good hs_bad]
            congr 1
            rw [tsum_eq_sum (s := (Finset.range (3 * (100 * h) + 1)).filter (fun s => 9 * (100 * h) ≤ 5 * s))]
            · refine Finset.sum_congr rfl fun s hs => ?_
              simp only [Finset.mem_filter, Finset.mem_range] at hs
              have hok : ¬ (5 * s < 9 * (100 * h) ∨ 3 * (100 * h) < s) := by omega
              simp [hok]
            · intro s hs
              simp only [Finset.mem_filter, Finset.mem_range] at hs
              have hbad : 5 * s < 9 * (100 * h) ∨ 3 * (100 * h) < s := by omega
              simp [hbad]
          linarith
        have hstage0_eq : stageSet h D 0 = (goodBlock (100 * h)).filter (fun w => realBackOffset w ≤ (h : ℝ) ^ D) := by
          ext w; simp only [stageSet, goodBlock, Finset.mem_filter]; tauto
        have hcomp_sum : ∑ w ∈ goodBlock (100 * h), (1 / 2 : ℝ) ^ w.sum =
            (∑ w ∈ stageSet h D 0, (1 / 2 : ℝ) ^ w.sum) +
            ∑ w ∈ (goodBlock (100 * h)).filter (fun w => ¬ realBackOffset w ≤ (h : ℝ) ^ D), (1 / 2 : ℝ) ^ w.sum := by
          rw [hstage0_eq, Finset.sum_filter_add_sum_filter_not]
        have htail_off : ∑ w ∈ (goodBlock (100 * h)).filter (fun w => ¬ realBackOffset w ≤ (h : ℝ) ^ D),
            (1 / 2 : ℝ) ^ w.sum ≤ 100 * (h : ℝ) / (3 * (h : ℝ) ^ D) := by
          set Bset := (goodBlock (100 * h)).filter (fun w => ¬ realBackOffset w ≤ (h : ℝ) ^ D)
          have hmarkov : (h : ℝ) ^ D * ∑ w ∈ Bset, (1 / 2 : ℝ) ^ w.sum ≤ ((100 * h : ℕ) : ℝ) / 3 := by
            rw [Finset.mul_sum]
            refine (Finset.sum_le_sum fun w hw => ?_).trans (realBackOffset_shell_first_moment (100 * h) Bset fun w hw => by
              have hgb := mem_goodBlock.mp (Finset.mem_filter.mp hw).1
              exact ⟨hgb.1, hgb.2.1⟩)
            have hgt : (h : ℝ) ^ D < realBackOffset w := lt_of_not_ge (Finset.mem_filter.mp hw).2
            rw [mul_comm ((h : ℝ) ^ D)]
            exact mul_le_mul_of_nonneg_left hgt.le (by positivity)
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (h : ℝ) ^ D)]
          push_cast at hmarkov; linarith
        linarith
      linarith
    have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    have hbad_bound : ∀ m : ℕ, h ≤ m →
        (∑' s', if 5 * s' < 9 * m ∨ 3 * m < s' then shellProb m s' else 0) ≤ C_bad / (h : ℝ) ^ B := by
      intro m hm
      have hm_ge : (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := le_trans hh_ge1 hm_ge
      have h1 := bad_block_prob_le m
      have h2 := he1 m hm1
      rw [show (1 / 5 : ℝ) * (m : ℝ) = (m : ℝ) / 5 by ring] at h2
      have h3 := he2 m hm1
      rw [one_mul, Real.rpow_natCast] at h3
      have hpow_le : (h : ℝ) ^ B ≤ (m : ℝ) ^ B := pow_le_pow_left₀ (Nat.cast_nonneg h) hm_ge B
      calc _ ≤ (10 / 9 : ℝ) * (C_e1 / (m : ℝ) ^ B) + C_e2 / (m : ℝ) ^ B := by
            linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 10 / 9)]
        _ = C_bad / (m : ℝ) ^ B := by dsimp only [C_bad]; ring
        _ ≤ C_bad / (h : ℝ) ^ B := div_le_div_of_nonneg_left (by dsimp only [C_bad]; positivity) (by positivity) hpow_le
    have hmix_2h : jointMixError (2 * h) h (2 * h) ≤ C_mix / (h : ℝ) ^ B :=
      hmix h (2 * h) 0 hh1 (by omega) (by simp; positivity)
    have hmix_fin : jointMixError (h ^ 2 + K) h (h ^ 2) ≤ C_mix / (h : ℝ) ^ B :=
      hmix h (h ^ 2) K hh1 (by nlinarith) hK_le_h2θ'
    have hEtot_sum : ∑ s ∈ Finset.range (3 * n + 1), E_tot s ≤
        (100 * 3 * 305 * (C_mix + C_bad) + 3 * 305 * C_mix) / (h : ℝ) ^ (2 * A) := by
      dsimp only [E_tot]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      have hhd2 : (h : ℝ) ^ D + 2 ≤ 3 * (h : ℝ) ^ D := by
        have : (1 : ℝ) ≤ (h : ℝ) ^ D := one_le_pow₀ hh_ge1
        linarith
      have h3n1 : ((3 * n + 1 : ℕ) : ℝ) ≤ 305 * (h : ℝ) ^ 2 := by
        have : 3 * n + 1 ≤ 305 * h ^ 2 := by dsimp only [n]; nlinarith
        exact_mod_cast this
      have hJ_le : (J : ℝ) ≤ 100 * (h : ℝ) := by
        have : J ≤ 100 * h := by dsimp only [J]; omega
        exact_mod_cast this
      have hpow_drop1 : (h : ℝ) * (h : ℝ) ^ D * (h : ℝ) ^ 2 / (h : ℝ) ^ B ≤ 1 / (h : ℝ) ^ (2 * A) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hL : (h : ℝ) * (h : ℝ) ^ D * (h : ℝ) ^ 2 * (h : ℝ) ^ (2 * A) = (h : ℝ) ^ (D + 2 * A + 3) := by
          rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; omega
        rw [hL]
        exact pow_le_pow_right₀ hh_ge1 (by dsimp only [B]; omega)
      have hpow_drop2 : (h : ℝ) ^ D * (h : ℝ) ^ 2 / (h : ℝ) ^ B ≤ 1 / (h : ℝ) ^ (2 * A) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hL : (h : ℝ) ^ D * (h : ℝ) ^ 2 * (h : ℝ) ^ (2 * A) = (h : ℝ) ^ (D + 2 * A + 2) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hL]
        exact pow_le_pow_right₀ hh_ge1 (by dsimp only [B]; omega)
      have hsum_steps : ∑ j ∈ Finset.range J, ∑ s ∈ Finset.range (3 * n + 1),
          (if hj : j < J then E_step j hj s else 0) ≤
          (100 * 3 * 305 * (C_mix + C_bad)) / (h : ℝ) ^ (2 * A) := by
        have hper_j : ∀ j ∈ Finset.range J, ∑ s ∈ Finset.range (3 * n + 1),
            (if hj : j < J then E_step j hj s else 0) ≤
            (3 * (h : ℝ) ^ D) * (305 * (h : ℝ) ^ 2) * ((C_mix + C_bad) / (h : ℝ) ^ B) := by
          intro j hj
          have hjJ : j < J := Finset.mem_range.mp hj
          simp only [hjJ, ↓reduceDIte]
          refine (hEstep_sum j hjJ).trans ?_
          have hbad_h := hbad_bound h le_rfl
          have hmix_sum : jointMixError (2 * h) h (2 * h) +
              (∑' s', if 5 * s' < 9 * h ∨ 3 * h < s' then shellProb h s' else 0) ≤
              (C_mix + C_bad) / (h : ℝ) ^ B := by
            rw [add_div]; exact add_le_add hmix_2h hbad_h
          exact mul_le_mul (mul_le_mul hhd2 h3n1 (by positivity) (by positivity)) hmix_sum
            (add_nonneg (tsum_nonneg fun _ => mul_nonneg (by norm_num) (fineTV_nonneg _ _ _))
              (tsum_nonneg fun _ => by split_ifs <;> [exact shellProb_nonneg h _; exact le_rfl]))
            (by positivity)
        calc ∑ j ∈ Finset.range J, ∑ s ∈ Finset.range (3 * n + 1), (if hj : j < J then E_step j hj s else 0)
            ≤ ∑ _j ∈ Finset.range J, (3 * (h : ℝ) ^ D) * (305 * (h : ℝ) ^ 2) * ((C_mix + C_bad) / (h : ℝ) ^ B) :=
              Finset.sum_le_sum hper_j
          _ = (J : ℝ) * ((3 * (h : ℝ) ^ D) * (305 * (h : ℝ) ^ 2) * ((C_mix + C_bad) / (h : ℝ) ^ B)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (100 * (h : ℝ)) * ((3 * (h : ℝ) ^ D) * (305 * (h : ℝ) ^ 2) * ((C_mix + C_bad) / (h : ℝ) ^ B)) :=
              mul_le_mul_of_nonneg_right hJ_le (by dsimp only [C_bad]; positivity)
          _ = (100 * 3 * 305 * (C_mix + C_bad)) * ((h : ℝ) * (h : ℝ) ^ D * (h : ℝ) ^ 2 / (h : ℝ) ^ B) := by ring
          _ ≤ (100 * 3 * 305 * (C_mix + C_bad)) * (1 / (h : ℝ) ^ (2 * A)) :=
              mul_le_mul_of_nonneg_left hpow_drop1 (by dsimp only [C_bad]; positivity)
          _ = (100 * 3 * 305 * (C_mix + C_bad)) / (h : ℝ) ^ (2 * A) := by ring
      have hsum_fin : ∑ s ∈ Finset.range (3 * n + 1), E_fin s ≤ (3 * 305 * C_mix) / (h : ℝ) ^ (2 * A) := by
        refine hEfin_sum.trans ?_
        calc ((h : ℝ) ^ D + 2) * ((3 * n + 1 : ℕ) : ℝ) * jointMixError (h ^ 2 + K) h (h ^ 2)
            ≤ (3 * (h : ℝ) ^ D) * (305 * (h : ℝ) ^ 2) * (C_mix / (h : ℝ) ^ B) :=
              mul_le_mul (mul_le_mul hhd2 h3n1 (by positivity) (by positivity)) hmix_fin
                (tsum_nonneg fun _ => mul_nonneg (by norm_num) (fineTV_nonneg _ _ _)) (by positivity)
          _ = (3 * 305 * C_mix) * ((h : ℝ) ^ D * (h : ℝ) ^ 2 / (h : ℝ) ^ B) := by ring
          _ ≤ (3 * 305 * C_mix) * (1 / (h : ℝ) ^ (2 * A)) :=
              mul_le_mul_of_nonneg_left hpow_drop2 (by positivity)
          _ = (3 * 305 * C_mix) / (h : ℝ) ^ (2 * A) := by ring
      rw [add_div]
      exact add_le_add hsum_steps hsum_fin
    have hloss1 : 100 * (h : ℝ) / (3 * (h : ℝ) ^ D) ≤ (100 / 3 : ℝ) / (h : ℝ) ^ (2 * A) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : (h : ℝ) * (h : ℝ) ^ (2 * A) ≤ (h : ℝ) ^ D := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hh_ge1 (by dsimp only [D]; omega)
      nlinarith
    have hloss2 : (∑' s', if 5 * s' < 9 * (100 * h) ∨ 3 * (100 * h) < s' then shellProb (100 * h) s' else 0) ≤
        C_bad / (h : ℝ) ^ (2 * A) := by
      refine (hbad_bound (100 * h) (by omega)).trans ?_
      exact div_le_div_of_nonneg_left (by dsimp only [C_bad]; positivity) (by positivity)
        (pow_le_pow_right₀ hh_ge1 (by dsimp only [B, D]; omega))
    have hloss3 : (∑' s', if 5 * s' < 9 * n ∨ 3 * n < s' then shellProb n s' else 0) ≤
        C_bad / (h : ℝ) ^ (2 * A) := by
      refine (hbad_bound n (by dsimp only [n]; nlinarith)).trans ?_
      exact div_le_div_of_nonneg_left (by dsimp only [C_bad]; positivity) (by positivity)
        (pow_le_pow_right₀ hh_ge1 (by dsimp only [B, D]; omega))
    have hconv_n : ((100 / 3 + 2 * C_bad + 100 * 3 * 305 * (C_mix + C_bad) + 3 * 305 * C_mix) / (h : ℝ) ^ (2 * A)) =
        C_err / (n : ℝ) ^ A := by
      have hn_pow : (n : ℝ) ^ A = (101 : ℝ) ^ A * (h : ℝ) ^ (2 * A) := by
        dsimp only [n]; push_cast; rw [mul_pow, ← pow_mul, mul_comm 2 A]
      rw [hn_pow]; dsimp only [C_err]
      have h101 : (101 : ℝ) ^ A ≠ 0 := by positivity
      have hhA : (h : ℝ) ^ (2 * A) ≠ 0 := by positivity
      field_simp
    have hsum_all : (100 * (h : ℝ) / (3 * (h : ℝ) ^ D) +
        (∑' s', if 5 * s' < 9 * (100 * h) ∨ 3 * (100 * h) < s' then shellProb (100 * h) s' else 0) +
        (∑' s', if 5 * s' < 9 * n ∨ 3 * n < s' then shellProb n s' else 0)) +
        (∑ s ∈ Finset.range (3 * n + 1), E_tot s) ≤ C_err / (n : ℝ) ^ A := by
      rw [← hconv_n]
      have hsum4 : ((100 / 3 : ℝ) + 2 * C_bad + 100 * 3 * 305 * (C_mix + C_bad) + 3 * 305 * C_mix) / (h : ℝ) ^ (2 * A) =
          (100 / 3 : ℝ) / (h : ℝ) ^ (2 * A) + C_bad / (h : ℝ) ^ (2 * A) + C_bad / (h : ℝ) ^ (2 * A) +
            (100 * 3 * 305 * (C_mix + C_bad) + 3 * 305 * C_mix) / (h : ℝ) ^ (2 * A) := by ring
      linarith
    linarith

end LemmaA3Minorant

/-!
## Section 5: Theorem A — Superpolynomial Krasikov–Lagarias Convergence & Basin-1 `N^{1 - ε}`

We construct the linear resolvent operator `C_op k α` on `ZMod (3^k) → ℝ`, establish:
1. `(I - 2^{-α} U_op) (C_op k α f) = (3 / 2)^α M_lin f`;
2. `C_op k α` raises periodicity depth by `1`, so `Q = ∑_{j=1}^n (C_op k α)^[j] f` is `3^{k-1}`-periodic
   and `dualMReal k Q = M_lin k Q`;
3. `(C_op k α)^[m] f x` is bounded below by the finite sum over length-`m` positive words;
4. Lemma A3 at `K = p = 101 h` gives `(C_op k α)^[n] f ≥ (1 + ε₀) f` with `1 - α ≪_A k^{-A}`;
5. Telescoping strictification `Q' = Q + Δ` along the `×2` orbit yields `Q' < transferOp k α Q'`
   everywhere on `nonMult3Set k`, hence `HasKrasikovDualCert k α` and `α < alphaStar k`;
6. Monotonicity of `alphaStar` yields `1 - alphaStar k ≪_A k^{-A}` for all `k ≥ k₀`,
   `lim_{k → ∞} alphaStar k = 1`, and `∀ ε > 0, π_1(N) ≥ c_ε N^{1 - ε}` directly on frozen `Collatz.iter`.
-/

section TheoremAKrasikovSuperpoly

open Collatz.Wave19.KrasikovLagariasLPAndReachOne81
open Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup
open Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum

/-- Linear `×2` shift operator on `ZMod (3^k) → ℝ`. -/
noncomputable def U_op (k : ℕ) (f : ZMod (3 ^ k) → ℝ) (x : ZMod (3 ^ k)) : ℝ :=
  f (2 * x)

/-- Linear odd-branch pullback operator on `ZMod (3^k) → ℝ`. -/
noncomputable def M_lin (k : ℕ) (f : ZMod (3 ^ k) → ℝ) (x : ZMod (3 ^ k)) : ℝ :=
  if (2 * x).val % 3 = 1 then f ((((2 * x).val - 1) / 3 : ℕ) : ZMod (3 ^ k)) else 0

/-- Single-step Syracuse resolvent operator `C_α` on `ZMod (3^k) → ℝ`. -/
noncomputable def C_op (k : ℕ) (α : ℝ) (f : ZMod (3 ^ k) → ℝ) (x : ZMod (3 ^ k)) : ℝ :=
  ∑' e : ℕ, (3 : ℝ) ^ α * (2 : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * α) *
    (if ((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val % 3 = 1 then
      f ((((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val - 1) / 3 : ℕ)
    else 0)

/-- `f : ZMod (3^k) → ℝ` depends only on its residue modulo `3^m` (`m ≤ k`). -/
def IsPeriodicMod {k : ℕ} (m : ℕ) (hm : m ≤ k) (f : ZMod (3 ^ k) → ℝ) : Prop :=
  ∀ x y : ZMod (3 ^ k), coarseProjLe hm x = coarseProjLe hm y → f x = f y

private theorem isUnit_two_zmod_three_pow (q : ℕ) : IsUnit (2 : ZMod (3 ^ q)) :=
  (ZMod.isUnit_iff_coprime 2 (3 ^ q)).mpr ((by decide : Nat.Coprime 2 3).pow_right q)

theorem C_op_summable {k : ℕ} {α : ℝ} (hα : 0 < α) (f : ZMod (3 ^ k) → ℝ) (x : ZMod (3 ^ k)) :
    Summable (fun e : ℕ => (3 : ℝ) ^ α * (2 : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * α) *
      (if ((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val % 3 = 1 then
        f ((((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val - 1) / 3 : ℕ)
      else 0)) := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  let M : ℝ := (Finset.univ : Finset (ZMod (3 ^ k))).sup' Finset.univ_nonempty (fun y => |f y|)
  have hM_ge : ∀ y : ZMod (3 ^ k), |f y| ≤ M := fun y =>
    Finset.le_sup' (fun z => |f z|) (Finset.mem_univ y)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg (f 0)) (hM_ge 0)
  have hr_nn : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
  have hr_lt1 : (2 : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
  have hgeom : Summable (fun e : ℕ => ((3 : ℝ) ^ α * (2 : ℝ) ^ (-α) * M) * ((2 : ℝ) ^ (-α)) ^ e) :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
  refine Summable.of_norm_bounded hgeom fun e => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ α),
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * α))]
  have hpow_eq : (2 : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * α) = (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ e := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) e, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  have hif_le : |if ((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val % 3 = 1 then
      f ((((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val - 1) / 3 : ℕ) else 0| ≤ M := by
    split_ifs
    · exact hM_ge _
    · rw [abs_zero]; exact hM_nn
  rw [hpow_eq]
  calc (3 : ℝ) ^ α * ((2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ e) *
        |if ((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val % 3 = 1 then
          f ((((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val - 1) / 3 : ℕ) else 0|
      ≤ (3 : ℝ) ^ α * ((2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ e) * M :=
        mul_le_mul_of_nonneg_left hif_le (by positivity)
    _ = ((3 : ℝ) ^ α * (2 : ℝ) ^ (-α) * M) * ((2 : ℝ) ^ (-α)) ^ e := by ring

theorem C_op_nonneg {k : ℕ} {α : ℝ} {f : ZMod (3 ^ k) → ℝ} (hf : ∀ y, 0 ≤ f y) (x : ZMod (3 ^ k)) :
    0 ≤ C_op k α f x := by
  unfold C_op
  refine tsum_nonneg fun e => mul_nonneg (by positivity) ?_
  split_ifs
  · exact hf _
  · exact le_rfl

theorem C_op_iterate_nonneg {k : ℕ} {α : ℝ} {f : ZMod (3 ^ k) → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∀ j : ℕ, ∀ x : ZMod (3 ^ k), 0 ≤ (C_op k α)^[j] f x := by
  intro j
  induction j with
  | zero => exact hf
  | succ j ih =>
    intro x
    rw [Function.iterate_succ_apply']
    exact C_op_nonneg ih x

theorem C_op_zero_of_dvd_three {k : ℕ} (hk : 1 ≤ k) (α : ℝ) (f : ZMod (3 ^ k) → ℝ)
    {x : ZMod (3 ^ k)} (hx : 3 ∣ x.val) :
    C_op k α f x = 0 := by
  unfold C_op
  have hfn : (fun e : ℕ => (3 : ℝ) ^ α * (2 : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * α) *
      (if ((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val % 3 = 1 then
        f ((((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val - 1) / 3 : ℕ) else 0)) = fun _ => 0 := by
    funext e
    have hdvd : 3 ∣ ((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val := by
      have h3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      have hmod : ((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val % 3 =
          (((2 : ZMod (3 ^ k)) ^ (e + 1)).val * x.val % 3 ^ k) % 3 := by
        rw [ZMod.val_mul]
      rw [Nat.mod_mod_of_dvd _ h3, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp hx, mul_zero, Nat.zero_mod] at hmod
      exact Nat.dvd_of_mod_eq_zero hmod
    have hne1 : ((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val % 3 ≠ 1 := by
      have := Nat.dvd_iff_mod_eq_zero.mp hdvd; omega
    simp only [hne1, ↓reduceIte, mul_zero]
  rw [hfn, tsum_zero]

theorem C_op_shift_identity {k : ℕ} {α : ℝ} (hα : 0 < α) (f : ZMod (3 ^ k) → ℝ) (x : ZMod (3 ^ k)) :
    C_op k α f x - (2 : ℝ) ^ (-α) * U_op k (C_op k α f) x = ((3 : ℝ) / 2) ^ α * M_lin k f x := by
  have hs := C_op_summable hα f x
  unfold C_op U_op M_lin
  rw [hs.tsum_eq_zero_add]
  have h0 : (3 : ℝ) ^ α * (2 : ℝ) ^ (-((0 + 1 : ℕ) : ℝ) * α) *
      (if ((2 : ZMod (3 ^ k)) ^ (0 + 1) * x).val % 3 = 1 then
        f ((((2 : ZMod (3 ^ k)) ^ (0 + 1) * x).val - 1) / 3 : ℕ) else 0) =
      ((3 : ℝ) / 2) ^ α * (if (2 * x).val % 3 = 1 then f ((((2 * x).val - 1) / 3 : ℕ) : ZMod (3 ^ k)) else 0) := by
    simp only [Nat.zero_add, pow_one, Nat.cast_one, neg_mul, one_mul]
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
  have htail :
      (∑' e : ℕ, (3 : ℝ) ^ α * (2 : ℝ) ^ (-((e + 1 + 1 : ℕ) : ℝ) * α) *
        (if ((2 : ZMod (3 ^ k)) ^ (e + 1 + 1) * x).val % 3 = 1 then
          f ((((2 : ZMod (3 ^ k)) ^ (e + 1 + 1) * x).val - 1) / 3 : ℕ) else 0)) =
      (2 : ℝ) ^ (-α) *
        (∑' e : ℕ, (3 : ℝ) ^ α * (2 : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * α) *
          (if ((2 : ZMod (3 ^ k)) ^ (e + 1) * (2 * x)).val % 3 = 1 then
            f ((((2 : ZMod (3 ^ k)) ^ (e + 1) * (2 * x)).val - 1) / 3 : ℕ) else 0)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun e => ?_
    have hpow2 : (2 : ZMod (3 ^ k)) ^ (e + 1 + 1) * x = (2 : ZMod (3 ^ k)) ^ (e + 1) * (2 * x) := by
      rw [pow_succ, mul_assoc]
    have hcoeff : (3 : ℝ) ^ α * (2 : ℝ) ^ (-((e + 1 + 1 : ℕ) : ℝ) * α) =
        (2 : ℝ) ^ (-α) * ((3 : ℝ) ^ α * (2 : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * α)) := by
      have h2 : (2 : ℝ) ^ (-((e + 1 + 1 : ℕ) : ℝ) * α) = (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * α) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      rw [h2]; ring
    rw [hpow2, hcoeff, mul_assoc]
  rw [h0, htail]; ring

theorem C_op_periodic {k m : ℕ} (hm : m + 1 ≤ k) (α : ℝ) {f : ZMod (3 ^ k) → ℝ}
    (hper : IsPeriodicMod m (by omega) f) :
    IsPeriodicMod (m + 1) hm (C_op k α f) := by
  intro x y hxy
  unfold C_op
  refine tsum_congr fun e => ?_
  set u : ZMod (3 ^ k) := (2 : ZMod (3 ^ k)) ^ (e + 1) * x
  set v : ZMod (3 ^ k) := (2 : ZMod (3 ^ k)) ^ (e + 1) * y
  have huv : coarseProjLe hm u = coarseProjLe hm v := by
    dsimp only [u, v]
    rw [map_mul, map_mul, hxy]
  have huv_mod : u.val % 3 ^ (m + 1) = v.val % 3 ^ (m + 1) := by
    have h1 := congrArg ZMod.val huv
    rwa [coarseProjLe_val_cast, coarseProjLe_val_cast, ZMod.val_natCast, ZMod.val_natCast] at h1
  have hmod3 : u.val % 3 = v.val % 3 := by
    have h3 : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
    rw [← Nat.mod_mod_of_dvd u.val h3, huv_mod, Nat.mod_mod_of_dvd v.val h3]
  rw [hmod3]
  split_ifs with h1
  · congr 1
    apply hper
    rw [coarseProjLe_val_cast, coarseProjLe_val_cast]
    have hult : (u.val - 1) / 3 < 3 ^ k := by
      have := u.val_lt; omega
    have hvlt : (v.val - 1) / 3 < 3 ^ k := by
      have := v.val_lt; omega
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hult, Nat.mod_eq_of_lt hvlt]
    rw [ZMod.natCast_eq_natCast_iff]
    change ((u.val - 1) / 3) % 3 ^ m = ((v.val - 1) / 3) % 3 ^ m
    have hu_eq : 3 * ((u.val - 1) / 3) + 1 = u.val := by omega
    have hv_eq : 3 * ((v.val - 1) / 3) + 1 = v.val := by omega
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
    rw [hpow] at huv_mod
    have h3mod : (3 * ((u.val - 1) / 3)) % (3 * 3 ^ m) = (3 * ((v.val - 1) / 3)) % (3 * 3 ^ m) := by
      have hpos : 0 < 3 * 3 ^ m := by positivity
      have ha : (3 * ((u.val - 1) / 3)) % (3 * 3 ^ m) + 1 = u.val % (3 * 3 ^ m) := by
        have hq : u.val = 3 * ((u.val - 1) / 3) + 1 := hu_eq.symm
        have hlt : (3 * ((u.val - 1) / 3)) % (3 * 3 ^ m) + 1 < 3 * 3 ^ m := by
          have hdiv3 : 3 ∣ (3 * ((u.val - 1) / 3)) % (3 * 3 ^ m) := by
            rw [Nat.mul_mod_mul_left]; exact dvd_mul_right 3 _
          have hlt0 := Nat.mod_lt (3 * ((u.val - 1) / 3)) hpos
          rcases hdiv3 with ⟨t, ht⟩; omega
        conv_rhs => rw [hq]
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 3 * 3 ^ m by
          have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide); omega), Nat.mod_eq_of_lt hlt]
      have hb : (3 * ((v.val - 1) / 3)) % (3 * 3 ^ m) + 1 = v.val % (3 * 3 ^ m) := by
        have hq : v.val = 3 * ((v.val - 1) / 3) + 1 := hv_eq.symm
        have hlt : (3 * ((v.val - 1) / 3)) % (3 * 3 ^ m) + 1 < 3 * 3 ^ m := by
          have hdiv3 : 3 ∣ (3 * ((v.val - 1) / 3)) % (3 * 3 ^ m) := by
            rw [Nat.mul_mod_mul_left]; exact dvd_mul_right 3 _
          have hlt0 := Nat.mod_lt (3 * ((v.val - 1) / 3)) hpos
          rcases hdiv3 with ⟨t, ht⟩; omega
        conv_rhs => rw [hq]
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 3 * 3 ^ m by
          have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide); omega), Nat.mod_eq_of_lt hlt]
      omega
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h3mod
    omega
  · rfl

theorem C_op_iterate_periodic {k p : ℕ} (α : ℝ) {f : ZMod (3 ^ k) → ℝ}
    (hp : p ≤ k) (hper : IsPeriodicMod p hp f) :
    ∀ j : ℕ, (hj : p + j ≤ k) → IsPeriodicMod (p + j) hj ((C_op k α)^[j] f) := by
  intro j
  induction j with
  | zero => intro _; simpa using hper
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply']
    exact C_op_periodic hj α (ih (by omega))

theorem dualMReal_eq_M_lin {k : ℕ} (hk : 2 ≤ k) {f : ZMod (3 ^ k) → ℝ}
    (hzero : ∀ x : ZMod (3 ^ k), 3 ∣ x.val → f x = 0)
    (hper : IsPeriodicMod (k - 1) (by omega) f) {a : ℕ} (_ha : a < 3 ^ k) :
    dualMReal k (fun n => f (n : ZMod (3 ^ k))) a = M_lin k f (a : ZMod (3 ^ k)) := by
  unfold dualMReal M_lin
  have h2val : (2 * (a : ZMod (3 ^ k))).val = (2 * a) % 3 ^ k := by
    rw [show (2 : ZMod (3 ^ k)) * (a : ZMod (3 ^ k)) = ((2 * a : ℕ) : ZMod (3 ^ k)) by push_cast; rfl,
      ZMod.val_natCast]
  rw [h2val]
  by_cases h1 : ((2 * a) % 3 ^ k) % 3 = 1
  · simp only [h1, true_and, ↓reduceIte]
    set r := ((2 * a) % 3 ^ k - 1) / 3
    split_ifs with hr3
    · unfold dualMinReal
      change min (f (r : ZMod (3 ^ k)))
        (min (f ((r + 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k))) (f ((r + 2 * 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k)))) =
        f (r : ZMod (3 ^ k))
      have hper1 : f ((r + 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k)) = f (r : ZMod (3 ^ k)) := by
        apply hper
        rw [map_natCast, map_natCast, Nat.cast_add, ZMod.natCast_self, add_zero]
      have hper2 : f ((r + 2 * 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k)) = f (r : ZMod (3 ^ k)) := by
        apply hper
        rw [map_natCast, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      rw [hper1, hper2, min_self, min_self]
    · symm
      apply hzero
      have hrlt : r < 3 ^ k := by
        have := Nat.mod_lt (2 * a) (show 0 < 3 ^ k by positivity)
        dsimp only [r]; omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrlt]
      exact Nat.dvd_of_mod_eq_zero (by dsimp only [r]; omega)
  · simp only [h1, false_and, ↓reduceIte]

/-- Exact one-step backward matching equivalence for `wordAffine`. -/
theorem wordAffine_cons_iff {k m p e : ℕ} (hmp : m + 1 + p ≤ k) (u : List ℕ)
    (y : ZMod (3 ^ p)) (x : ZMod (3 ^ k)) :
    wordAffine (m + 1) p (e :: u) y = coarseProjLe hmp x ↔
      ((2 : ZMod (3 ^ k)) ^ e * x).val % 3 = 1 ∧
      wordAffine m p u y =
        coarseProjLe (by omega : m + p ≤ k) ((((2 : ZMod (3 ^ k)) ^ e * x).val - 1) / 3 : ℕ) := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have : NeZero (3 ^ (m + 1 + p)) := ⟨pow_ne_zero (m + 1 + p) (by decide)⟩
  have : NeZero (3 ^ (m + p)) := ⟨pow_ne_zero (m + p) (by decide)⟩
  set x_mp1 : ZMod (3 ^ (m + 1 + p)) := coarseProjLe hmp x
  set W : ZMod (3 ^ (m + 1 + p)) :=
    backPoint (m + 1 + p) u + (3 : ZMod (3 ^ (m + 1 + p))) ^ m *
      ((2 : ZMod (3 ^ (m + 1 + p)))⁻¹) ^ u.sum * (y.val : ZMod (3 ^ (m + 1 + p)))
  have h2e_aff : (2 : ZMod (3 ^ (m + 1 + p))) ^ e * wordAffine (m + 1) p (e :: u) y = 3 * W + 1 := by
    unfold wordAffine
    rw [backPoint_cons, List.sum_cons, pow_add ((2 : ZMod (3 ^ (m + 1 + p)))⁻¹) e u.sum]
    have h2inv : (2 : ZMod (3 ^ (m + 1 + p))) ^ e * ((2 : ZMod (3 ^ (m + 1 + p)))⁻¹) ^ e = 1 := by
      rw [← mul_pow, ZMod.mul_inv_of_unit _ (isUnit_two_zmod_three_pow _), one_pow]
    dsimp only [W]
    rw [pow_succ']
    linear_combination (3 * backPoint (m + 1 + p) u + 1) * h2inv +
      (3 : ZMod (3 ^ (m + 1 + p))) * (3 : ZMod (3 ^ (m + 1 + p))) ^ m *
        ((2 : ZMod (3 ^ (m + 1 + p)))⁻¹) ^ u.sum * (y.val : ZMod (3 ^ (m + 1 + p))) * h2inv
  have hproj_W : coarseProjLe (by omega : m + p ≤ m + 1 + p) W = wordAffine m p u y := by
    dsimp only [W]; unfold wordAffine
    rw [map_add, coarseProjLe_backPoint, map_mul, map_mul, map_pow, map_pow, map_natCast, map_ofNat]
    have hinv : coarseProjLe (by omega : m + p ≤ m + 1 + p) ((2 : ZMod (3 ^ (m + 1 + p)))⁻¹) =
        (2 : ZMod (3 ^ (m + p)))⁻¹ := by
      have hmul : (2 : ZMod (3 ^ (m + p))) * coarseProjLe (by omega : m + p ≤ m + 1 + p) ((2 : ZMod (3 ^ (m + 1 + p)))⁻¹) = 1 := by
        rw [← map_ofNat (coarseProjLe (by omega : m + p ≤ m + 1 + p)) 2, ← map_mul,
          ZMod.mul_inv_of_unit _ (isUnit_two_zmod_three_pow _), map_one]
      have hmul2 : (2 : ZMod (3 ^ (m + p))) * (2 : ZMod (3 ^ (m + p)))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (isUnit_two_zmod_three_pow _)
      exact (isUnit_two_zmod_three_pow (m + p)).mul_left_cancel (hmul.trans hmul2.symm)
    rw [hinv]
  constructor
  · intro heq
    have h2e_x : (2 : ZMod (3 ^ (m + 1 + p))) ^ e * x_mp1 = 3 * W + 1 := by
      rw [← heq, h2e_aff]
    have h2e_proj : coarseProjLe hmp ((2 : ZMod (3 ^ k)) ^ e * x) = 3 * W + 1 := by
      rw [map_mul, map_pow, map_ofNat]; exact h2e_x
    have hmod1 : ((2 : ZMod (3 ^ k)) ^ e * x).val % 3 = 1 := by
      have h1 := congrArg (fun z => z.val % 3) h2e_proj
      rw [coarseProjLe_val_cast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))] at h1
      rw [h1]
      have h31 : (3 * W + 1 : ZMod (3 ^ (m + 1 + p))).val % 3 = 1 := by
        have h3dvd : 3 ∣ 3 ^ (m + 1 + p) := dvd_pow_self 3 (by omega)
        rw [ZMod.val_add, ZMod.val_mul, Nat.mod_mod_of_dvd _ h3dvd, Nat.add_mod,
          Nat.mod_mod_of_dvd _ h3dvd, Nat.mul_mod]
        have hv3 : (3 : ZMod (3 ^ (m + 1 + p))).val % 3 = 0 := by
          rw [show (3 : ZMod (3 ^ (m + 1 + p))) = ((3 : ℕ) : ZMod (3 ^ (m + 1 + p))) by rfl,
            ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
        have hv1 : (1 : ZMod (3 ^ (m + 1 + p))).val % 3 = 1 := by
          have h1lt : 1 < 3 ^ (m + 1 + p) := by
            calc 1 < 3 ^ 1 := by decide
              _ ≤ 3 ^ (m + 1 + p) := Nat.pow_le_pow_right (by decide) (by omega)
          rw [ZMod.val_one'']
          omega
        rw [hv3, zero_mul, Nat.zero_mod, hv1]
      exact h31
    refine ⟨hmod1, ?_⟩
    set x₁ : ZMod (3 ^ k) := (((((2 : ZMod (3 ^ k)) ^ e * x).val - 1) / 3 : ℕ) : ZMod (3 ^ k))
    have h3x1 : 3 * x₁ + 1 = (2 : ZMod (3 ^ k)) ^ e * x := by
      have hnat : 3 * ((((2 : ZMod (3 ^ k)) ^ e * x).val - 1) / 3) + 1 = ((2 : ZMod (3 ^ k)) ^ e * x).val := by omega
      have hcast : ((3 * ((((2 : ZMod (3 ^ k)) ^ e * x).val - 1) / 3) + 1 : ℕ) : ZMod (3 ^ k)) =
          (2 : ZMod (3 ^ k)) ^ e * x := by
        rw [hnat, ZMod.natCast_zmod_val]
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hcast
    have h3diff : (3 : ZMod (3 ^ (m + 1 + p))) * (coarseProjLe hmp x₁ - W) = 0 := by
      have h1 : (3 : ZMod (3 ^ (m + 1 + p))) * coarseProjLe hmp x₁ + 1 = 3 * W + 1 := by
        rw [← h2e_proj, ← h3x1, map_add, map_mul, map_ofNat, map_one]
      linear_combination h1
    have hdvd_diff : 3 ^ (m + p) ∣ (coarseProjLe hmp x₁ - W).val := by
      have h0 : 3 ^ (m + 1 + p) ∣ 3 * (coarseProjLe hmp x₁ - W).val := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast; rw [ZMod.natCast_zmod_val]; exact h3diff
      have hpow3 : 3 ^ (m + 1 + p) = 3 * 3 ^ (m + p) := by
        rw [show m + 1 + p = (m + p) + 1 by omega, pow_succ']
      exact (mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp (dvd_trans (dvd_of_eq hpow3.symm) h0)
    have hproj_eq : coarseProjLe (by omega : m + p ≤ m + 1 + p) (coarseProjLe hmp x₁ - W) = 0 := by
      rw [coarseProjLe_val_cast, ZMod.natCast_eq_zero_iff]; exact hdvd_diff
    rw [map_sub, coarseProjLe_comp, hproj_W, sub_eq_zero] at hproj_eq
    exact hproj_eq.symm
  · rintro ⟨hmod1, hrec⟩
    set x₁ : ZMod (3 ^ k) := (((((2 : ZMod (3 ^ k)) ^ e * x).val - 1) / 3 : ℕ) : ZMod (3 ^ k))
    have h3x1 : 3 * x₁ + 1 = (2 : ZMod (3 ^ k)) ^ e * x := by
      have hnat : 3 * ((((2 : ZMod (3 ^ k)) ^ e * x).val - 1) / 3) + 1 = ((2 : ZMod (3 ^ k)) ^ e * x).val := by omega
      have hcast : ((3 * ((((2 : ZMod (3 ^ k)) ^ e * x).val - 1) / 3) + 1 : ℕ) : ZMod (3 ^ k)) =
          (2 : ZMod (3 ^ k)) ^ e * x := by
        rw [hnat, ZMod.natCast_zmod_val]
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hcast
    have hproj0 : coarseProjLe (by omega : m + p ≤ m + 1 + p) (coarseProjLe hmp x₁ - W) = 0 := by
      rw [map_sub, coarseProjLe_comp, hproj_W, hrec, sub_self]
    have hdvd_diff : 3 ^ (m + p) ∣ (coarseProjLe hmp x₁ - W).val := by
      rw [coarseProjLe_val_cast, ZMod.natCast_eq_zero_iff] at hproj0; exact hproj0
    have h3diff : (3 : ZMod (3 ^ (m + 1 + p))) * (coarseProjLe hmp x₁ - W) = 0 := by
      have h0 : 3 ^ (m + 1 + p) ∣ 3 * (coarseProjLe hmp x₁ - W).val := by
        have hpow3 : 3 ^ (m + 1 + p) = 3 * 3 ^ (m + p) := by
          rw [show m + 1 + p = (m + p) + 1 by omega, pow_succ']
        exact dvd_trans (dvd_of_eq hpow3) (mul_dvd_mul_left 3 hdvd_diff)
      have hc : ((3 * (coarseProjLe hmp x₁ - W).val : ℕ) : ZMod (3 ^ (m + 1 + p))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr h0
      simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using hc
    have h2e_eq : (2 : ZMod (3 ^ (m + 1 + p))) ^ e * wordAffine (m + 1) p (e :: u) y =
        (2 : ZMod (3 ^ (m + 1 + p))) ^ e * x_mp1 := by
      have hx_eq : (2 : ZMod (3 ^ (m + 1 + p))) ^ e * x_mp1 = 3 * coarseProjLe hmp x₁ + 1 := by
        have h1 := congrArg (coarseProjLe hmp) h3x1
        rw [map_add, map_mul, map_ofNat, map_one, map_mul, map_pow, map_ofNat] at h1
        exact h1.symm
      rw [h2e_aff, hx_eq]
      linear_combination -h3diff
    exact ((isUnit_two_zmod_three_pow (m + 1 + p)).pow e).mul_left_cancel h2e_eq

/-- Multi-step pointwise lower bound for `(C_op k α)^[m]` over any finite set of positive words. -/
theorem C_op_iterate_ge_wordSum {k p : ℕ} {α : ℝ} (hα : 0 < α)
    {f_p : ZMod (3 ^ p) → ℝ} (hf_nn : ∀ y, 0 ≤ f_p y) (hp : p ≤ k) :
    ∀ (m : ℕ) (hmp : m + p ≤ k) (W : Finset (List ℕ)),
      (∀ w ∈ W, w.length = m ∧ ∀ e ∈ w, 1 ≤ e) →
      ∀ x : ZMod (3 ^ k),
        ∑ w ∈ W, (3 : ℝ) ^ ((m : ℝ) * α) * (2 : ℝ) ^ (-(w.sum : ℝ) * α) *
          (∑ y : ZMod (3 ^ p), if wordAffine m p w y = coarseProjLe hmp x then f_p y else 0) ≤
        (C_op k α)^[m] (fun z => f_p (coarseProjLe hp z)) x := by
  intro m
  induction m with
  | zero =>
    intro hmp W hW x
    rw [Function.iterate_zero_apply]
    have hsub : W ⊆ {[]} := by
      intro w hw
      rw [Finset.mem_singleton]
      exact List.eq_nil_of_length_eq_zero (hW w hw).1
    have hle : ∑ w ∈ W, (3 : ℝ) ^ (((0 : ℕ) : ℝ) * α) * (2 : ℝ) ^ (-(w.sum : ℝ) * α) *
        (∑ y : ZMod (3 ^ p), if wordAffine 0 p w y = coarseProjLe hmp x then f_p y else 0) ≤
        ∑ w ∈ ({[]} : Finset (List ℕ)), (3 : ℝ) ^ (((0 : ℕ) : ℝ) * α) * (2 : ℝ) ^ (-(w.sum : ℝ) * α) *
        (∑ y : ZMod (3 ^ p), if wordAffine 0 p w y = coarseProjLe hmp x then f_p y else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hf_nn y; exact le_rfl])
    refine hle.trans_eq ?_
    simp only [Finset.sum_singleton, List.sum_nil, Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, one_mul]
    have hw0 : ∀ y : ZMod (3 ^ p), wordAffine 0 p [] y = coarseProjLe (by omega : 0 + p ≤ k) x ↔
        y = coarseProjLe hp x := by
      intro y
      have hlhs : wordAffine 0 p [] y = (y.val : ZMod (3 ^ (0 + p))) := by
        unfold wordAffine
        rw [backPoint_nil, List.sum_nil]
        ring
      rw [hlhs]
      have hcast : (y.val : ZMod (3 ^ (0 + p))) = coarseProjLe (by omega : 0 + p ≤ p) y := by
        rw [coarseProjLe_val_cast]
      constructor
      · intro h
        have h1 := congrArg (coarseProjLe (by omega : p ≤ 0 + p)) h
        rw [hcast, coarseProjLe_comp, coarseProjLe_comp, coarseProjLe_val_cast, ZMod.natCast_zmod_val] at h1
        exact h1
      · intro h
        rw [hcast, h, coarseProjLe_comp]
    simp_rw [hw0]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | succ m ih =>
    intro hmp W hW x
    rw [Function.iterate_succ_apply']
    -- Group `W` by `w.head - 1`
    let E_set : Finset ℕ := W.image (fun w => w.headD 1 - 1)
    have hsplit_W :
        ∑ w ∈ W, (3 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * (2 : ℝ) ^ (-(w.sum : ℝ) * α) *
          (∑ y : ZMod (3 ^ p), if wordAffine (m + 1) p w y = coarseProjLe hmp x then f_p y else 0) =
        ∑ e' ∈ E_set, ∑ w ∈ W.filter (fun w => w.headD 1 - 1 = e'),
          (3 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * (2 : ℝ) ^ (-(w.sum : ℝ) * α) *
          (∑ y : ZMod (3 ^ p), if wordAffine (m + 1) p w y = coarseProjLe hmp x then f_p y else 0) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := E_set) (g := fun w => w.headD 1 - 1)
        (fun w hw => Finset.mem_image_of_mem _ hw)]
    rw [hsplit_W]
    have hterm_le : ∀ e' ∈ E_set,
        ∑ w ∈ W.filter (fun w => w.headD 1 - 1 = e'),
          (3 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * (2 : ℝ) ^ (-(w.sum : ℝ) * α) *
          (∑ y : ZMod (3 ^ p), if wordAffine (m + 1) p w y = coarseProjLe hmp x then f_p y else 0) ≤
        (3 : ℝ) ^ α * (2 : ℝ) ^ (-((e' + 1 : ℕ) : ℝ) * α) *
          (if ((2 : ZMod (3 ^ k)) ^ (e' + 1) * x).val % 3 = 1 then
            (C_op k α)^[m] (fun z => f_p (coarseProjLe hp z))
              ((((2 : ZMod (3 ^ k)) ^ (e' + 1) * x).val - 1) / 3 : ℕ)
          else 0) := by
      intro e' _
      let U : Finset (List ℕ) := (W.filter (fun w => w.headD 1 - 1 = e')).image List.tail
      have hU_spec : ∀ u ∈ U, u.length = m ∧ ∀ a ∈ u, 1 ≤ a := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
        have hwW := (Finset.mem_filter.mp hw).1
        rcases hW w hwW with ⟨hlen, hpos⟩
        cases w with
        | nil => simp at hlen
        | cons a u' =>
          simp only [List.tail_cons, List.length_cons] at hlen ⊢
          exact ⟨by omega, fun b hb => hpos b (List.mem_cons_of_mem a hb)⟩
      have hbij : ∑ w ∈ W.filter (fun w => w.headD 1 - 1 = e'),
            (3 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * (2 : ℝ) ^ (-(w.sum : ℝ) * α) *
            (∑ y : ZMod (3 ^ p), if wordAffine (m + 1) p w y = coarseProjLe hmp x then f_p y else 0) =
          (3 : ℝ) ^ α * (2 : ℝ) ^ (-((e' + 1 : ℕ) : ℝ) * α) *
            ∑ u ∈ U, (3 : ℝ) ^ ((m : ℝ) * α) * (2 : ℝ) ^ (-(u.sum : ℝ) * α) *
              (∑ y : ZMod (3 ^ p), if wordAffine (m + 1) p ((e' + 1) :: u) y = coarseProjLe hmp x then f_p y else 0) := by
        rw [Finset.mul_sum]
        dsimp only [U]
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun w hw => ?_
          rcases Finset.mem_filter.mp hw with ⟨hwW, hhd⟩
          rcases hW w hwW with ⟨hlen, hpos⟩
          cases w with
          | nil => simp at hlen
          | cons a u' =>
            have ha1 : 1 ≤ a := hpos a (List.mem_cons_self)
            have ha_eq : a = e' + 1 := by simp only [List.headD_cons] at hhd; omega
            subst ha_eq
            simp only [List.tail_cons, List.sum_cons]
            have h3 : (3 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) = (3 : ℝ) ^ α * (3 : ℝ) ^ ((m : ℝ) * α) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; congr 1; push_cast; ring
            have h2 : (2 : ℝ) ^ (-(((e' + 1 + u'.sum : ℕ) : ℝ)) * α) =
                (2 : ℝ) ^ (-((e' + 1 : ℕ) : ℝ) * α) * (2 : ℝ) ^ (-(u'.sum : ℝ) * α) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
            rw [h3, h2]; ring
        · intro w₁ hw₁ w₂ hw₂ heq
          rcases Finset.mem_filter.mp hw₁ with ⟨hw₁W, hhd₁⟩
          rcases Finset.mem_filter.mp hw₂ with ⟨hw₂W, hhd₂⟩
          rcases hW w₁ hw₁W with ⟨hlen₁, hpos₁⟩
          rcases hW w₂ hw₂W with ⟨hlen₂, hpos₂⟩
          cases w₁ with
          | nil => simp at hlen₁
          | cons a₁ u₁ =>
            cases w₂ with
            | nil => simp at hlen₂
            | cons a₂ u₂ =>
              have h1 : 1 ≤ a₁ := hpos₁ a₁ List.mem_cons_self
              have h2 : 1 ≤ a₂ := hpos₂ a₂ List.mem_cons_self
              simp only [List.headD_cons] at hhd₁ hhd₂
              simp only [List.tail_cons] at heq
              have haeq : a₁ = a₂ := by omega
              rw [haeq, heq]
      rw [hbij]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases hmod1 : ((2 : ZMod (3 ^ k)) ^ (e' + 1) * x).val % 3 = 1
      · simp only [hmod1, ↓reduceIte]
        have hrew : ∀ u ∈ U,
            (∑ y : ZMod (3 ^ p), if wordAffine (m + 1) p ((e' + 1) :: u) y = coarseProjLe hmp x then f_p y else 0) =
            (∑ y : ZMod (3 ^ p), if wordAffine m p u y =
              coarseProjLe (by omega : m + p ≤ k) ((((2 : ZMod (3 ^ k)) ^ (e' + 1) * x).val - 1) / 3 : ℕ) then f_p y else 0) := by
          intro u _
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [wordAffine_cons_iff hmp u y x, hmod1, true_and]
        have hsum_eq : ∑ u ∈ U, (3 : ℝ) ^ ((m : ℝ) * α) * (2 : ℝ) ^ (-(u.sum : ℝ) * α) *
            (∑ y : ZMod (3 ^ p), if wordAffine (m + 1) p ((e' + 1) :: u) y = coarseProjLe hmp x then f_p y else 0) =
          ∑ u ∈ U, (3 : ℝ) ^ ((m : ℝ) * α) * (2 : ℝ) ^ (-(u.sum : ℝ) * α) *
            (∑ y : ZMod (3 ^ p), if wordAffine m p u y =
              coarseProjLe (by omega : m + p ≤ k) ((((2 : ZMod (3 ^ k)) ^ (e' + 1) * x).val - 1) / 3 : ℕ) then f_p y else 0) :=
          Finset.sum_congr rfl fun u hu => by rw [hrew u hu]
        rw [hsum_eq]
        exact ih (by omega) U hU_spec _
      · simp only [hmod1, ↓reduceIte]
        have hzero : ∑ u ∈ U, (3 : ℝ) ^ ((m : ℝ) * α) * (2 : ℝ) ^ (-(u.sum : ℝ) * α) *
            (∑ y : ZMod (3 ^ p), if wordAffine (m + 1) p ((e' + 1) :: u) y = coarseProjLe hmp x then f_p y else 0) = 0 := by
          refine Finset.sum_eq_zero fun u _ => ?_
          have h0 : (∑ y : ZMod (3 ^ p), if wordAffine (m + 1) p ((e' + 1) :: u) y = coarseProjLe hmp x then f_p y else 0) = 0 := by
            refine Finset.sum_eq_zero fun y _ => ?_
            simp only [wordAffine_cons_iff hmp u y x, hmod1, false_and, ↓reduceIte]
          rw [h0, mul_zero]
        rw [hzero]
    refine (Finset.sum_le_sum hterm_le).trans ?_
    unfold C_op
    exact (C_op_summable hα ((C_op k α)^[m] (fun z => f_p (coarseProjLe hp z))) x).sum_le_tsum E_set
      (fun e' _ => mul_nonneg (by positivity) (by
        split_ifs
        · exact C_op_iterate_nonneg (fun z => hf_nn _) m _
        · exact le_rfl))

/-- **Subsequence Superpolynomial Dual Certificate:** for every integer `A ≥ 1`, there exist `C > 0`
and `h₁ ≥ 12` such that for every `h ≥ h₁`, setting `n = 101 h²`, `p = 101 h`, `k = n + p + 1`,
and `α = 1 - C / n^(A + 1)`, we have `1 / 2 < α < 1` and `HasKrasikovDualCert k α`. -/
theorem krasikov_superpoly_cert_subseq (A : ℕ) (hA : 1 ≤ A) :
    ∃ (C : ℝ) (h₁ : ℕ), 0 < C ∧ 12 ≤ h₁ ∧
      ∀ h : ℕ, h₁ ≤ h →
        let n := 101 * h ^ 2
        let k := n + 101 * h + 1
        let α := 1 - C / (n : ℝ) ^ (A + 1)
        (1 / 2 : ℝ) < α ∧ α < 1 ∧ HasKrasikovDualCert k α := by
  obtain ⟨D, C_m, h₀, _, hCm_pos, hh₀2, hminor⟩ :=
    common_short_cylinder_minorant A (θ := (3 : ℝ) / 4) (by norm_num) (by norm_num)
  set C : ℝ := 21 * C_m
  have hC_pos : 0 < C := by positivity
  set h₁ : ℕ := max (max h₀ 12) (Nat.ceil (42 * C_m) + 1)
  refine ⟨C, h₁, hC_pos, le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro h hh
  have hh0 : h₀ ≤ h := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hh)
  have hh12 : 12 ≤ h := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hh)
  have hh_ceil : (42 * C_m : ℝ) < (h : ℝ) := by
    have h1 : Nat.ceil (42 * C_m) + 1 ≤ h := le_trans (le_max_right _ _) hh
    have h2 : (Nat.ceil (42 * C_m) : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (42 * C_m)]
  set n := 101 * h ^ 2
  set p := 101 * h
  set k := n + p + 1
  have hk2 : 2 ≤ k := by dsimp only [k, n, p]; nlinarith
  have hn_ge_h : (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show h ≤ 101 * h ^ 2 by nlinarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by dsimp only [n]; positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ 101 * h ^ 2 by nlinarith)
  set δ : ℝ := C / (n : ℝ) ^ (A + 1)
  set α : ℝ := 1 - δ
  -- Check `C_m / n^A ≤ 1 / 2` and `δ < 1 / 2`
  have hCm_nA : C_m / (n : ℝ) ^ A ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ A := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ A := pow_le_pow_right₀ hn_ge1 hA
    nlinarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt_half : δ < 1 / 2 := by
    dsimp only [δ, C]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ (A + 1) := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ (A + 1) := pow_le_pow_right₀ hn_ge1 (by omega)
    nlinarith
  have hα_half : (1 / 2 : ℝ) < α := by dsimp only [α]; linarith
  have hα_pos : 0 < α := by linarith
  have hα_lt1 : α < 1 := by dsimp only [α]; linarith
  refine ⟨hα_half, hα_lt1, ?_⟩
  -- Check `K = p ≤ n^(3/4)` since `h ≥ 12` (`101 ≤ h^2`)
  have hp_le_n34 : (p : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
    have h4 : (p : ℝ) ^ 4 ≤ (n : ℝ) ^ 3 := by
      have hnat : (101 * h) ^ 4 ≤ (101 * h ^ 2) ^ 3 := by
        have h101 : 101 ≤ h ^ 2 := by nlinarith
        calc (101 * h) ^ 4 = 101 ^ 3 * 101 * h ^ 4 := by ring
          _ ≤ 101 ^ 3 * h ^ 2 * h ^ 4 :=
            Nat.mul_le_mul_right (h ^ 4) (Nat.mul_le_mul_left (101 ^ 3) h101)
          _ = (101 * h ^ 2) ^ 3 := by ring
      exact_mod_cast hnat
    have hpow := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (p : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg p),
      ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg n),
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, show ((3 : ℕ) : ℝ) * (1 / 4) = 3 / 4 by norm_num,
      Real.rpow_one] at hpow
    exact hpow
  obtain ⟨g, hg_nn, hg_zero, hg_supp, hg_pt, hg_mass⟩ := hminor h hh0 p hp_le_n34
  let f_p : ZMod (3 ^ p) → ℝ := fun z => ∑ s ∈ Finset.range (3 * n + 1), g s z
  have hfp_nn : ∀ y, 0 ≤ f_p y := fun y => Finset.sum_nonneg fun s _ => hg_nn s y
  have hfp_zero : ∀ y : ZMod (3 ^ p), 3 ∣ y.val → f_p y = 0 := fun y hy =>
    Finset.sum_eq_zero fun s _ => hg_zero s y hy
  have hfp_mean : 1 - C_m / (n : ℝ) ^ A ≤ haarMean p f_p := by
    dsimp only [f_p]
    rw [haarMean_sum]
    exact hg_mass
  let f : ZMod (3 ^ k) → ℝ := fun x => f_p (coarseProjLe (by omega : p ≤ k) x)
  have hf_nn : ∀ x, 0 ≤ f x := fun x => hfp_nn _
  have hf_per : IsPeriodicMod p (by omega : p ≤ k) f := fun x y hxy => by
    dsimp only [f]; rw [hxy]
  -- Key amplification factor: `2^(δ * n / 5) * (1 - C_m / n^A) > 1`
  have hamp_gt1 : 1 < (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - C_m / (n : ℝ) ^ A) := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2ge : 1 + δ * (n : ℝ) / 10 ≤ (2 : ℝ) ^ (δ * (n : ℝ) / 5) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := Real.add_one_le_exp (Real.log 2 * (δ * (n : ℝ) / 5))
      have hδn_nn : 0 ≤ δ * (n : ℝ) / 5 := by positivity
      have h2 : δ * (n : ℝ) / 10 ≤ Real.log 2 * (δ * (n : ℝ) / 5) := by nlinarith
      linarith
    have hδn : δ * (n : ℝ) = 21 * C_m / (n : ℝ) ^ A := by
      dsimp only [δ, C]
      rw [pow_succ]
      have hnA : (n : ℝ) ^ A ≠ 0 := by positivity
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp
    have hprod : 1 < (1 + δ * (n : ℝ) / 10) * (1 - C_m / (n : ℝ) ^ A) := by
      rw [hδn]
      set u : ℝ := C_m / (n : ℝ) ^ A
      have hu_pos : 0 < u := by dsimp only [u]; positivity
      have hu_half : u ≤ 1 / 2 := hCm_nA
      have hrew : (1 + 21 * C_m / (n : ℝ) ^ A / 10) * (1 - C_m / (n : ℝ) ^ A) =
          1 + u * (11 / 10 - 21 / 10 * u) := by dsimp only [u]; ring
      rw [hrew]
      nlinarith
    exact lt_of_lt_of_le hprod (mul_le_mul_of_nonneg_right h2ge (by linarith))
  -- Prove `(C_op k α)^[n] f x ≥ 2^(δ * n / 5) * (1 - C_m / n^A) * f x` for EVERY `x : ZMod (3^k)`!
  have hCn_ge : ∀ x : ZMod (3 ^ k),
      (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - C_m / (n : ℝ) ^ A) * f x ≤ (C_op k α)^[n] f x := by
    intro x
    set x_np : ZMod (3 ^ (n + p)) := coarseProjLe (by omega : n + p ≤ k) x
    set x_p : ZMod (3 ^ p) := coarseProjLe (by omega : p ≤ k) x
    let W : Finset (List ℕ) := (Finset.range (3 * n + 1)).biUnion (wordShell n)
    have hW_spec : ∀ w ∈ W, w.length = n ∧ ∀ e ∈ w, 1 ≤ e := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨s, _, hws⟩
      exact ⟨(mem_wordShell.mp hws).1, (mem_wordShell.mp hws).2.1⟩
    have hbase := C_op_iterate_ge_wordSum hα_pos hfp_nn (by omega : p ≤ k) n (by omega : n + p ≤ k) W hW_spec x
    have hdisj : (Finset.range (3 * n + 1) : Set ℕ).PairwiseDisjoint (wordShell n) := by
      intro s₁ _ s₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw₁ hw₂
      exact hne ((mem_wordShell.mp hw₁).2.2.symm.trans (mem_wordShell.mp hw₂).2.2)
    have hW_sum :
        ∑ w ∈ W, (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(w.sum : ℝ) * α) *
          (∑ y : ZMod (3 ^ p), if wordAffine n p w y = x_np then f_p y else 0) =
        ∑ s ∈ Finset.range (3 * n + 1),
          (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
            ∑ y : ZMod (3 ^ p), f_p y *
              (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
      dsimp only [W]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hcongr : ∑ w ∈ wordShell n s, (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(w.sum : ℝ) * α) *
            (∑ y : ZMod (3 ^ p), if wordAffine n p w y = x_np then f_p y else 0) =
          (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
            ∑ w ∈ wordShell n s, ∑ y : ZMod (3 ^ p), if wordAffine n p w y = x_np then f_p y else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => by rw [(mem_wordShell.mp hw).2.2]
      rw [hcongr, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Lower-bound each fiber card via Lemma A3!
    have hcard_lb : ∀ s ∈ Finset.range (3 * n + 1), ∀ y : ZMod (3 ^ p),
        (3 : ℝ) ^ (-(n + p : ℤ)) * (2 : ℝ) ^ s * g s x_p ≤
        (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
      intro s _ y
      set z_y : ZMod (3 ^ (n + p)) :=
        x_np - (3 : ZMod (3 ^ (n + p))) ^ n * ((2 : ZMod (3 ^ (n + p)))⁻¹) ^ s * (y.val : ZMod (3 ^ (n + p)))
      have hp_le_n : p ≤ n := by dsimp only [p, n]; nlinarith
      have hproj_zy : coarseProjLe (by omega : p ≤ n + p) z_y = x_p := by
        dsimp only [z_y, x_np, x_p]
        rw [map_sub, coarseProjLe_comp, map_mul, map_mul, map_pow, map_ofNat]
        have h3n0 : (3 : ZMod (3 ^ p)) ^ n = 0 := by
          have hdvd : 3 ^ p ∣ 3 ^ n := Nat.pow_dvd_pow 3 hp_le_n
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff (3 ^ n) (3 ^ p)).mpr hdvd
        rw [h3n0, zero_mul, zero_mul, sub_zero]
      have hpt := hg_pt s z_y
      have hcp_eq : coarseProjLe (by
          have : h ≤ h ^ 2 := Nat.le_self_pow (by decide) h
          nlinarith : 101 * h ≤ 101 * h ^ 2 + p) z_y = x_p := hproj_zy
      rw [hcp_eq] at hpt
      have hsub_filt : (wordShell n s).filter (fun w => realBackOffset w ≤ (n : ℝ) ^ D ∧ backPoint (n + p) w = z_y) ⊆
          (wordShell n s).filter (fun w => wordAffine n p w y = x_np) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hws, _, hbp⟩
        refine Finset.mem_filter.mpr ⟨hws, ?_⟩
        unfold wordAffine
        rw [hbp, (mem_wordShell.mp hws).2.2]
        dsimp only [z_y]; ring
      have hcle : (((wordShell n s).filter (fun w => realBackOffset w ≤ (n : ℝ) ^ D ∧ backPoint (n + p) w = z_y)).card : ℝ) ≤
          (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_filt
      have hpt2 : g s x_p ≤ (3 : ℝ) ^ (n + p) * (1 / 2 : ℝ) ^ s *
          (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) :=
        hpt.trans (mul_le_mul_of_nonneg_left hcle (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hpt2 (show 0 ≤ (3 : ℝ) ^ (-(n + p : ℤ)) * (2 : ℝ) ^ s by positivity)
      refine hmul.trans_eq ?_
      have h3c : (3 : ℝ) ^ (-(n + p : ℤ)) * (3 : ℝ) ^ (n + p) = 1 := by
        rw [show (-(n + p : ℤ)) = -((n + p : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
      have h2c : (2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s = 1 := by rw [← mul_pow]; norm_num
      calc (3 : ℝ) ^ (-(n + p : ℤ)) * (2 : ℝ) ^ s *
            ((3 : ℝ) ^ (n + p) * (1 / 2 : ℝ) ^ s *
              (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ))
          = ((3 : ℝ) ^ (-(n + p : ℤ)) * (3 : ℝ) ^ (n + p)) * ((2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s) *
              (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by ring
        _ = _ := by rw [h3c, h2c, one_mul, one_mul]
    -- Lower-bound `(3^(n*α) * 2^(-s*α)) * (3^(-n) * 2^s) = (2^s / 3^n)^δ ≥ 2^(δ * n / 5)` for `9 * n ≤ 5 * s`!
    have hexp_ge : ∀ s : ℕ, 9 * n ≤ 5 * s →
        (2 : ℝ) ^ (δ * (n : ℝ) / 5) ≤ (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) := by
      intro s hs9
      have hrew : (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) =
          ((2 : ℝ) ^ (5 * s) / (3 : ℝ) ^ (5 * n)) ^ (δ / 5) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (2 : ℝ) (5 * s), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast (3 : ℝ) (5 * n), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
          div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        have h3eq : (3 : ℝ) ^ ((n : ℝ) * α) * (3 : ℝ) ^ (-(n : ℤ)) = (3 : ℝ) ^ (-(((5 * n : ℕ) : ℝ) * (δ / 5))) := by
          rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast (3 : ℝ) n, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          congr 1; dsimp only [α]; push_cast; ring
        have h2eq : (2 : ℝ) ^ (-(s : ℝ) * α) * (2 : ℝ) ^ s = (2 : ℝ) ^ (((5 * s : ℕ) : ℝ) * (δ / 5)) := by
          rw [← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; dsimp only [α]; push_cast; ring
        calc (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s)
            = ((2 : ℝ) ^ (-(s : ℝ) * α) * (2 : ℝ) ^ s) * ((3 : ℝ) ^ ((n : ℝ) * α) * (3 : ℝ) ^ (-(n : ℤ))) := by ring
          _ = _ := by rw [h2eq, h3eq]
      rw [hrew]
      have hratio : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (5 * s) / (3 : ℝ) ^ (5 * n) := by
        rw [le_div_iff₀ (by positivity)]
        have h2s : (2 : ℝ) ^ (9 * n) ≤ (2 : ℝ) ^ (5 * s) :=
          pow_le_pow_right₀ (by norm_num) hs9
        have h512 : (2 : ℝ) ^ n * (3 : ℝ) ^ (5 * n) ≤ (2 : ℝ) ^ (9 * n) := by
          rw [pow_mul (3 : ℝ) 5 n, pow_mul (2 : ℝ) 9 n, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by norm_num : (2 : ℝ) * 3 ^ 5 ≤ 2 ^ 9) n
        exact h512.trans h2s
      have hpow := Real.rpow_le_rpow (by positivity) hratio (show 0 ≤ δ / 5 by positivity)
      refine hpow.trans_eq' ?_
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have hstep_sum :
        (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - C_m / (n : ℝ) ^ A) * f x ≤
        ∑ s ∈ Finset.range (3 * n + 1),
          (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
            ∑ y : ZMod (3 ^ p), f_p y *
              (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
      have h1 :
          ∑ s ∈ Finset.range (3 * n + 1),
            (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
              ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p ≤
          ∑ s ∈ Finset.range (3 * n + 1),
            (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
              ∑ y : ZMod (3 ^ p), f_p y *
                (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hinner : ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p ≤
            ∑ y : ZMod (3 ^ p), f_p y *
              (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
          have hrew_in : ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p =
              ∑ y : ZMod (3 ^ p), f_p y * ((3 : ℝ) ^ (-(n + p : ℤ)) * (2 : ℝ) ^ s * g s x_p) := by
            unfold haarMean
            rw [← Finset.sum_mul]
            have h3split : (3 : ℝ) ^ (-(n + p : ℤ)) = (3 : ℝ) ^ (-(n : ℤ)) * (3 : ℝ) ^ (-(p : ℤ)) := by
              rw [show (-(n + p : ℤ)) = (-(n : ℤ)) + (-(p : ℤ)) by omega, zpow_add₀ (by norm_num)]
            rw [h3split]; ring
          rw [hrew_in]
          exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hcard_lb s hs y) (hfp_nn y)
        calc (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p
            = (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * (((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hinner (by positivity)
      have h2 :
          (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - C_m / (n : ℝ) ^ A) * f x ≤
          ∑ s ∈ Finset.range (3 * n + 1),
            (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
              ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p := by
        have hfx_eq : f x = ∑ s ∈ Finset.range (3 * n + 1), g s x_p := rfl
        rw [hfx_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun s hs => ?_
        by_cases h9 : 9 * n ≤ 5 * s
        · have hge := hexp_ge s h9
          have h1' : (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - C_m / (n : ℝ) ^ A) ≤
              ((3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s)) * haarMean p f_p :=
            mul_le_mul hge hfp_mean (by linarith) (by positivity)
          calc (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - C_m / (n : ℝ) ^ A) * g s x_p
              ≤ (((3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s)) * haarMean p f_p) * g s x_p :=
                mul_le_mul_of_nonneg_right h1' (hg_nn s x_p)
            _ = _ := by ring
        · have hg0 : g s x_p = 0 := hg_supp s x_p (fun ⟨h9', _⟩ => h9 h9')
          rw [hg0]; ring_nf; exact le_rfl
      exact h2.trans h1
    exact hstep_sum.trans (hW_sum ▸ hbase)
  -- Define `Q x := ∑ j ∈ Finset.range n, (C_op k α)^[j + 1] f x`
  let Q : ZMod (3 ^ k) → ℝ := fun x => ∑ j ∈ Finset.range n, (C_op k α)^[j + 1] f x
  have hQ_nn : ∀ x, 0 ≤ Q x := fun x => Finset.sum_nonneg fun j _ => C_op_iterate_nonneg hf_nn (j + 1) x
  have hQ_zero : ∀ x : ZMod (3 ^ k), 3 ∣ x.val → Q x = 0 := fun x hx =>
    Finset.sum_eq_zero fun j _ => by
      rw [Function.iterate_succ_apply']
      exact C_op_zero_of_dvd_three (by omega) α _ hx
  have hQ_per : IsPeriodicMod (k - 1) (by omega : k - 1 ≤ k) Q := by
    intro x y hxy
    dsimp only [Q]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hpj : p + (j + 1) ≤ k - 1 := by dsimp only [k]; omega
    have hproj_pj : coarseProjLe (by omega : p + (j + 1) ≤ k) x = coarseProjLe (by omega : p + (j + 1) ≤ k) y := by
      have h1 := congrArg (coarseProjLe hpj) hxy
      rwa [coarseProjLe_comp, coarseProjLe_comp] at h1
    exact C_op_iterate_periodic α (by omega : p ≤ k) hf_per (j + 1) (by omega) x y hproj_pj
  -- Exact telescope: `((3/2)^α * M_lin k Q + 2^(-α) * U_op k Q) x - Q x = (3/2)^α * M_lin k ((C_op k α)^[n] f - f) x`
  let R : ZMod (3 ^ k) → ℝ := fun x =>
    ((3 : ℝ) / 2) ^ α * M_lin k (fun z => (C_op k α)^[n] f z - f z) x
  have hR_eq : ∀ x : ZMod (3 ^ k),
      ((3 : ℝ) / 2) ^ α * M_lin k Q x + (2 : ℝ) ^ (-α) * U_op k Q x - Q x = R x := by
    intro x
    have hM_sum : M_lin k Q x = ∑ j ∈ Finset.range n, M_lin k ((C_op k α)^[j + 1] f) x := by
      unfold M_lin; dsimp only [Q]
      split_ifs
      · rfl
      · simp
    have hU_sum : U_op k Q x = ∑ j ∈ Finset.range n, U_op k ((C_op k α)^[j + 1] f) x := rfl
    have hsub_sum : Q x - (2 : ℝ) ^ (-α) * U_op k Q x =
        ((3 : ℝ) / 2) ^ α * ∑ j ∈ Finset.range n, M_lin k ((C_op k α)^[j] f) x := by
      rw [hU_sum, Finset.mul_sum, Finset.mul_sum]
      dsimp only [Q]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Function.iterate_succ_apply']
      exact C_op_shift_identity hα_pos _ x
    have htele : (∑ j ∈ Finset.range n, M_lin k ((C_op k α)^[j + 1] f) x) -
        (∑ j ∈ Finset.range n, M_lin k ((C_op k α)^[j] f) x) =
        M_lin k ((C_op k α)^[n] f) x - M_lin k f x := by
      have h1 := Finset.sum_range_sub (fun j => M_lin k ((C_op k α)^[j] f) x) n
      rw [Finset.sum_sub_distrib] at h1
      simpa only [Function.iterate_zero_apply] using h1
    have hM_sub : M_lin k ((C_op k α)^[n] f) x - M_lin k f x =
        M_lin k (fun z => (C_op k α)^[n] f z - f z) x := by
      unfold M_lin; split_ifs <;> ring
    dsimp only [R]
    rw [hM_sum, ← hM_sub, ← htele]
    linarith
  have hR_nn : ∀ x : ZMod (3 ^ k), 0 ≤ R x := by
    intro x
    dsimp only [R]; unfold M_lin
    refine mul_nonneg (by positivity) ?_
    split_ifs
    · have hge := hCn_ge ((((2 * x).val - 1) / 3 : ℕ) : ZMod (3 ^ k))
      have hfx_nn := hf_nn ((((2 * x).val - 1) / 3 : ℕ) : ZMod (3 ^ k))
      have hle : f ((((2 * x).val - 1) / 3 : ℕ) : ZMod (3 ^ k)) ≤
          (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - C_m / (n : ℝ) ^ A) * f ((((2 * x).val - 1) / 3 : ℕ) : ZMod (3 ^ k)) := by
        nlinarith
      linarith
    · exact le_rfl
  -- Find a witness `a₀ ∈ nonMult3Set k` where `R (a₀ : ZMod (3^k)) > 0`!
  have hex_Rpos : ∃ a₀ ∈ nonMult3Set k, 0 < R (a₀ : ZMod (3 ^ k)) := by
    have hfp_pos : ∃ y₀ : ZMod (3 ^ p), 0 < f_p y₀ := by
      by_contra hall
      push Not at hall
      have hmean0 : haarMean p f_p ≤ 0 := by
        unfold haarMean
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun y _ => hall y)
      linarith
    rcases hfp_pos with ⟨y₀, hy₀_pos⟩
    have hy₀_ndvd : ¬ (3 ∣ y₀.val) := fun h3 => by linarith [hfp_zero y₀ h3]
    have hy₀_lt : y₀.val < 3 ^ (k - 1) := by
      calc y₀.val < 3 ^ p := y₀.val_lt
        _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by dsimp only [k]; omega)
    set r := y₀.val
    set a₀ := (inv2Step k * (3 * r + 1)) % 3 ^ k
    have hpow_k : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have h3r1_lt : 3 * r + 1 < 3 ^ k := by omega
    have h2a0 : (2 * a₀) % 3 ^ k = 3 * r + 1 := by
      have h2inv : 2 * inv2Step k = 3 ^ k + 1 := by
        unfold inv2Step
        have hodd : 3 ^ k % 2 = 1 := by
          have : Odd (3 ^ k) := Odd.pow (by decide : Odd 3)
          exact Nat.odd_iff.mp this
        omega
      have h1 : (2 * a₀) % 3 ^ k = (2 * inv2Step k * (3 * r + 1)) % 3 ^ k := by
        dsimp only [a₀]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
      rw [h1, h2inv, add_mul, one_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt h3r1_lt]
    have ha0_mem : a₀ ∈ nonMult3Set k := by
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
      intro h3a
      have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      have hmod3 : ((2 * a₀) % 3 ^ k) % 3 = 0 := by
        rw [Nat.mod_mod_of_dvd _ h3dvd, Nat.mul_mod, h3a, mul_zero, Nat.zero_mod]
      rw [h2a0] at hmod3; omega
    refine ⟨a₀, ha0_mem, ?_⟩
    dsimp only [R]; unfold M_lin
    have h2val : (2 * (a₀ : ZMod (3 ^ k))).val = 3 * r + 1 := by
      rw [show (2 : ZMod (3 ^ k)) * (a₀ : ZMod (3 ^ k)) = ((2 * a₀ : ℕ) : ZMod (3 ^ k)) by push_cast; rfl,
        ZMod.val_natCast, h2a0]
    rw [h2val]
    have hmod1 : (3 * r + 1) % 3 = 1 := by omega
    simp only [hmod1, ↓reduceIte, show (3 * r + 1 - 1) / 3 = r by omega]
    have hfr : f (r : ZMod (3 ^ k)) = f_p y₀ := by
      dsimp only [f, r]
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hstrict : f (r : ZMod (3 ^ k)) < (C_op k α)^[n] f (r : ZMod (3 ^ k)) := by
      have hge := hCn_ge (r : ZMod (3 ^ k))
      rw [hfr] at hge ⊢
      nlinarith
    exact mul_pos (by positivity) (by linarith)
  rcases hex_Rpos with ⟨a₀, ha₀_mem, hRa₀_pos⟩
  -- Strictify `Q` along the `×2` orbit of length `D_ord = 2 * 3^(k - 1)`!
  set D_ord : ℕ := 2 * 3 ^ (k - 1)
  have hD_pos : 0 < D_ord := by dsimp only [D_ord]; positivity
  set b : ℝ := (2 : ℝ) ^ (-α)
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  let Δ : ZMod (3 ^ k) → ℝ := fun x =>
    ∑ i ∈ Finset.range D_ord, (((D_ord - 1 - i : ℕ) : ℝ) / (D_ord : ℝ)) * b ^ i * R ((2 : ZMod (3 ^ k)) ^ i * x)
  have hΔ_nn : ∀ x, 0 ≤ Δ x := fun x =>
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hR_nn _)
  have hΔ_tele : ∀ x : ZMod (3 ^ k),
      R x + b * Δ (2 * x) - Δ x =
      (1 / (D_ord : ℝ)) * ∑ j ∈ Finset.range D_ord, b ^ j * R ((2 : ZMod (3 ^ k)) ^ j * x) := by
    intro x
    have hD1 : D_ord = (D_ord - 1) + 1 := by omega
    -- Rewrite `b * Δ (2 * x)` by dropping the last (`i = D_ord - 1`) zero term and shifting `j = i + 1`
    have hbΔ : b * Δ (2 * x) =
        ∑ i ∈ Finset.range (D_ord - 1),
          (((D_ord - 1 - i : ℕ) : ℝ) / (D_ord : ℝ)) * b ^ (i + 1) * R ((2 : ZMod (3 ^ k)) ^ (i + 1) * x) := by
      dsimp only [Δ]
      rw [Finset.mul_sum, show Finset.range D_ord = Finset.range ((D_ord - 1) + 1) by rw [← hD1], Finset.sum_range_succ]
      have hlast : b * ((((D_ord - 1 - (D_ord - 1) : ℕ) : ℝ) / (D_ord : ℝ)) * b ^ (D_ord - 1) *
          R ((2 : ZMod (3 ^ k)) ^ (D_ord - 1) * (2 * x))) = 0 := by
        simp only [Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, mul_zero]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (2 : ZMod (3 ^ k)) ^ i * (2 * x) = (2 : ZMod (3 ^ k)) ^ (i + 1) * x by
            rw [pow_succ (2 : ZMod (3 ^ k)) i]; ring,
          pow_succ b i]
      ring
    -- Split `Δ x` into `i = 0` plus `i = j + 1` (`j < D_ord - 1`)
    have hΔsplit : Δ x =
        (((D_ord - 1 : ℕ) : ℝ) / (D_ord : ℝ)) * R x +
        ∑ i ∈ Finset.range (D_ord - 1),
          (((D_ord - 1 - (i + 1) : ℕ) : ℝ) / (D_ord : ℝ)) * b ^ (i + 1) * R ((2 : ZMod (3 ^ k)) ^ (i + 1) * x) := by
      dsimp only [Δ]
      rw [show Finset.range D_ord = Finset.range ((D_ord - 1) + 1) by rw [← hD1], Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, mul_one, one_mul]
      ring
    -- Split RHS similarly into `j = 0` plus `j = i + 1`
    have hrhs_split :
        (1 / (D_ord : ℝ)) * ∑ j ∈ Finset.range D_ord, b ^ j * R ((2 : ZMod (3 ^ k)) ^ j * x) =
        (1 / (D_ord : ℝ)) * R x +
        ∑ i ∈ Finset.range (D_ord - 1),
          (1 / (D_ord : ℝ)) * b ^ (i + 1) * R ((2 : ZMod (3 ^ k)) ^ (i + 1) * x) := by
      rw [show Finset.range D_ord = Finset.range ((D_ord - 1) + 1) by rw [← hD1], Finset.sum_range_succ']
      rw [mul_add, Finset.mul_sum]
      simp only [pow_zero, one_mul, mul_assoc]
      ring
    rw [hbΔ, hΔsplit, hrhs_split]
    have h0_coeff : R x - (((D_ord - 1 : ℕ) : ℝ) / (D_ord : ℝ)) * R x = (1 / (D_ord : ℝ)) * R x := by
      have hD_ne : (D_ord : ℝ) ≠ 0 := by positivity
      have hcast : ((D_ord - 1 : ℕ) : ℝ) = (D_ord : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ D_ord)]; simp
      rw [hcast]; field_simp; ring
    have htail_sub :
        (∑ i ∈ Finset.range (D_ord - 1),
          (((D_ord - 1 - i : ℕ) : ℝ) / (D_ord : ℝ)) * b ^ (i + 1) * R ((2 : ZMod (3 ^ k)) ^ (i + 1) * x)) -
        (∑ i ∈ Finset.range (D_ord - 1),
          (((D_ord - 1 - (i + 1) : ℕ) : ℝ) / (D_ord : ℝ)) * b ^ (i + 1) * R ((2 : ZMod (3 ^ k)) ^ (i + 1) * x)) =
        ∑ i ∈ Finset.range (D_ord - 1),
          (1 / (D_ord : ℝ)) * b ^ (i + 1) * R ((2 : ZMod (3 ^ k)) ^ (i + 1) * x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < D_ord - 1 := Finset.mem_range.mp hi
      have hsub_cast : ((D_ord - 1 - i : ℕ) : ℝ) - ((D_ord - 1 - (i + 1) : ℕ) : ℝ) = 1 := by
        have : D_ord - 1 - i = (D_ord - 1 - (i + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]; ring
      have hD_ne : (D_ord : ℝ) ≠ 0 := by positivity
      calc (((D_ord - 1 - i : ℕ) : ℝ) / (D_ord : ℝ)) * b ^ (i + 1) * R ((2 : ZMod (3 ^ k)) ^ (i + 1) * x) -
            (((D_ord - 1 - (i + 1) : ℕ) : ℝ) / (D_ord : ℝ)) * b ^ (i + 1) * R ((2 : ZMod (3 ^ k)) ^ (i + 1) * x)
          = ((((D_ord - 1 - i : ℕ) : ℝ) - ((D_ord - 1 - (i + 1) : ℕ) : ℝ)) / (D_ord : ℝ)) *
              b ^ (i + 1) * R ((2 : ZMod (3 ^ k)) ^ (i + 1) * x) := by ring
        _ = _ := by rw [hsub_cast]
    linarith
  -- Apply `krasikov_dual_cert_iff_transferOp` to `Q' a := Q a + Δ a`!
  rw [krasikov_dual_cert_iff_transferOp hk2 α]
  refine ⟨fun a => Q (a : ZMod (3 ^ k)) + Δ (a : ZMod (3 ^ k)),
    fun a _ => add_nonneg (hQ_nn _) (hΔ_nn _), ?_⟩
  intro a ha
  have ha_lt : a < 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  have ha_mod3 : a % 3 ≠ 0 := (Finset.mem_filter.mp ha).2
  -- Monotonicity of `dualMReal` since `Δ ≥ 0`
  have hdualM_ge : M_lin k Q (a : ZMod (3 ^ k)) ≤
      dualMReal k (fun m => Q (m : ZMod (3 ^ k)) + Δ (m : ZMod (3 ^ k))) a := by
    rw [← dualMReal_eq_M_lin hk2 hQ_zero hQ_per ha_lt]
    unfold dualMReal
    split_ifs
    · unfold dualMinReal; dsimp only
      exact min_le_min (le_add_of_nonneg_right (hΔ_nn _))
        (min_le_min (le_add_of_nonneg_right (hΔ_nn _)) (le_add_of_nonneg_right (hΔ_nn _)))
    · exact le_rfl
  -- Transitivity of `×2` on `(ℤ / 3^k ℤ)^×` via `two_pow_surj_mod_pow isPrimRoot2Prime_three`
  have hex_j : ∃ j < D_ord, (2 : ZMod (3 ^ k)) ^ j * (a : ZMod (3 ^ k)) = (a₀ : ZMod (3 ^ k)) := by
    have ha_cop : Nat.Coprime a (3 ^ k) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (fun h3 => ha_mod3 (Nat.mod_eq_zero_of_dvd h3)) |>.symm.pow_right k
    have ha_unit : IsUnit (a : ZMod (3 ^ k)) := (ZMod.isUnit_iff_coprime a (3 ^ k)).mpr ha_cop
    set u_z : ZMod (3 ^ k) := (a₀ : ZMod (3 ^ k)) * (a : ZMod (3 ^ k))⁻¹
    have hu_ndvd : ¬ (3 ∣ u_z.val) := by
      intro h3u
      have h3a0 : 3 ∣ a₀ := by
        have hmul : (a : ZMod (3 ^ k)) * u_z = (a₀ : ZMod (3 ^ k)) := by
          dsimp only [u_z]; rw [mul_left_comm, ZMod.mul_inv_of_unit _ ha_unit, mul_one]
        have hv : ((a : ZMod (3 ^ k)) * u_z).val % 3 = a₀ % 3 := by
          rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
        rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)), Nat.mul_mod,
          Nat.dvd_iff_mod_eq_zero.mp h3u, mul_zero, Nat.zero_mod] at hv
        exact Nat.dvd_of_mod_eq_zero hv.symm
      exact (Finset.mem_filter.mp ha₀_mem).2 (Nat.mod_eq_zero_of_dvd h3a0)
    rcases two_pow_surj_mod_pow isPrimRoot2Prime_three k (by omega) u_z.val hu_ndvd with ⟨j, hj_lt, hj_mod⟩
    refine ⟨j, by simpa [D_ord] using hj_lt, ?_⟩
    have h2j : (2 : ZMod (3 ^ k)) ^ j = u_z := by
      have hcast : ((2 ^ j : ℕ) : ZMod (3 ^ k)) = (u_z.val : ZMod (3 ^ k)) :=
        (ZMod.natCast_eq_natCast_iff (2 ^ j) u_z.val (3 ^ k)).mpr hj_mod
      simpa only [Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val] using hcast
    rw [h2j]
    dsimp only [u_z]
    rw [mul_assoc, ZMod.inv_mul_of_unit _ ha_unit, mul_one]
  rcases hex_j with ⟨j, hj_lt, hj_eq⟩
  have hsum_pos : 0 < (1 / (D_ord : ℝ)) * ∑ i ∈ Finset.range D_ord, b ^ i * R ((2 : ZMod (3 ^ k)) ^ i * (a : ZMod (3 ^ k))) := by
    refine mul_pos (by positivity) ?_
    have hsingle : b ^ j * R ((2 : ZMod (3 ^ k)) ^ j * (a : ZMod (3 ^ k))) ≤
        ∑ i ∈ Finset.range D_ord, b ^ i * R ((2 : ZMod (3 ^ k)) ^ i * (a : ZMod (3 ^ k))) :=
      Finset.single_le_sum (fun i _ => mul_nonneg (by positivity) (hR_nn _)) (Finset.mem_range.mpr hj_lt)
    rw [hj_eq] at hsingle
    exact lt_of_lt_of_le (mul_pos (by positivity) hRa₀_pos) hsingle
  have h2a_cast : (((2 * a) % 3 ^ k : ℕ) : ZMod (3 ^ k)) = 2 * (a : ZMod (3 ^ k)) := by
    rw [ZMod.natCast_mod]; push_cast; rfl
  unfold transferOp; dsimp only
  rw [h2a_cast]
  have hdiff_ge :
      R (a : ZMod (3 ^ k)) + b * Δ (2 * (a : ZMod (3 ^ k))) - Δ (a : ZMod (3 ^ k)) ≤
      (((3 : ℝ) / 2) ^ α * dualMReal k (fun m => Q (m : ZMod (3 ^ k)) + Δ (m : ZMod (3 ^ k))) a +
        (2 : ℝ) ^ (-α) * (Q (2 * (a : ZMod (3 ^ k))) + Δ (2 * (a : ZMod (3 ^ k))))) -
      (Q (a : ZMod (3 ^ k)) + Δ (a : ZMod (3 ^ k))) := by
    have hRq := hR_eq (a : ZMod (3 ^ k))
    have hM_mul := mul_le_mul_of_nonneg_left hdualM_ge (show 0 ≤ ((3 : ℝ) / 2) ^ α by positivity)
    dsimp only [b, U_op] at hRq ⊢
    linarith
  rw [hΔ_tele] at hdiff_ge
  linarith

/-- **Theorem A1 (Superpolynomial Krasikov–Lagarias Convergence):**
for every real `A > 0`, there exist `C > 0` and `k₀ : ℕ` such that for all `k ≥ k₀`,
`0 < 1 - alphaStar k ∧ 1 - alphaStar k ≤ C * (k : ℝ) ^ (-A)`. -/
theorem krasikov_alphaStar_superpoly_gap (A : ℝ) (_hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      0 < 1 - alphaStar k ∧ 1 - alphaStar k ≤ C * (k : ℝ) ^ (-A) := by
  set M : ℕ := Nat.ceil A + 1
  have hM1 : 1 ≤ M := by omega
  have hA_le_M : A ≤ (M : ℝ) := by
    have h1 := Nat.le_ceil A
    dsimp only [M]; push_cast; linarith
  obtain ⟨C₀, h₁, hC₀_pos, hh₁12, hsub⟩ := krasikov_superpoly_cert_subseq M hM1
  set C : ℝ := C₀ * (4 : ℝ) ^ (M + 1)
  set k₀ : ℕ := 101 * h₁ ^ 2 + 101 * h₁ + 1
  refine ⟨C, by positivity, k₀, ?_⟩
  intro k hk
  have hk2 : 2 ≤ k := by
    have : 2 ≤ k₀ := by dsimp only [k₀]; nlinarith
    omega
  have hlb : 0 < 1 - alphaStar k := by
    have hgap := alphaStar_explicit_gap_and_frontier_synthesis.1 k hk2
    have hpos : (0 : ℝ) < 1 / (32 * (7 : ℝ) ^ (k - 2)) := by positivity
    linarith
  refine ⟨hlb, ?_⟩
  -- Pick the maximal `h ≥ h₁` such that `101 * h^2 + 101 * h + 1 ≤ k`
  let S_h : Finset ℕ := (Finset.Icc h₁ k).filter (fun h => 101 * h ^ 2 + 101 * h + 1 ≤ k)
  have hne : S_h.Nonempty := by
    refine ⟨h₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, hk⟩⟩
    have : h₁ ≤ k₀ := by dsimp only [k₀]; nlinarith
    omega
  let h := S_h.max' hne
  have hh_mem : h ∈ S_h := Finset.max'_mem S_h hne
  rcases Finset.mem_filter.mp hh_mem with ⟨hh_icc, hk_ge⟩
  have hh_ge : h₁ ≤ h := (Finset.mem_Icc.mp hh_icc).1
  have hh12 : 12 ≤ h := le_trans hh₁12 hh_ge
  have hk_lt_next : k < 101 * (h + 1) ^ 2 + 101 * (h + 1) + 1 := by
    by_contra hle
    push Not at hle
    have hnext_mem : h + 1 ∈ S_h := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hle⟩
      nlinarith
    have hmax := Finset.le_max' S_h (h + 1) hnext_mem
    omega
  set n := 101 * h ^ 2
  set k_h := n + 101 * h + 1
  have hk_le_4n : k ≤ 4 * n := by
    dsimp only [n]; nlinarith
  rcases hsub h hh_ge with ⟨hα_half, _, hcert⟩
  have hkh2 : 2 ≤ k_h := by dsimp only [k_h, n]; nlinarith
  have hα_lt : 1 - C₀ / (n : ℝ) ^ (M + 1) < alphaStar k_h :=
    (krasikov_dual_cert_iff_lt_alphaStar.1 k_h hkh2 _ (by linarith)).mp hcert
  have hmono : alphaStar k_h ≤ alphaStar k :=
    krasikov_dual_cert_iff_lt_alphaStar.2.1 k_h k hkh2 hk_ge
  have hgap_n : 1 - alphaStar k ≤ C₀ / (n : ℝ) ^ (M + 1) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hdiv_le : C₀ / (n : ℝ) ^ (M + 1) ≤ C / (k : ℝ) ^ (M + 1) := by
    dsimp only [C]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hkn : (k : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hk_le_4n
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg k) hkn (M + 1)
    rw [mul_pow] at hpow
    calc C₀ * (k : ℝ) ^ (M + 1) ≤ C₀ * ((4 : ℝ) ^ (M + 1) * (n : ℝ) ^ (M + 1)) :=
          mul_le_mul_of_nonneg_left hpow hC₀_pos.le
      _ = C₀ * (4 : ℝ) ^ (M + 1) * (n : ℝ) ^ (M + 1) := by ring
  have hk_rpow : C / (k : ℝ) ^ (M + 1) ≤ C * (k : ℝ) ^ (-A) := by
    rw [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg k)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_le_inv₀ (by positivity) (Real.rpow_pos_of_pos hk_pos A)]
    rw [← Real.rpow_natCast (k : ℝ) (M + 1)]
    exact Real.rpow_le_rpow_of_exponent_le hk_ge1 (by push_cast; linarith)
  exact hgap_n.trans (hdiv_le.trans hk_rpow)

/-- **Two-Sided Quantitative Gap Synthesis:** for every `A > 0`, there exist `C > 0` and `k₀ ≥ 2`
such that for all `k ≥ k₀`,
`1 / (32 * 7^(k - 2)) ≤ 1 - alphaStar k ≤ C * k^(-A)`. -/
theorem krasikov_alphaStar_two_sided_gap (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      1 / (32 * (7 : ℝ) ^ (k - 2)) ≤ 1 - alphaStar k ∧ 1 - alphaStar k ≤ C * (k : ℝ) ^ (-A) := by
  obtain ⟨C, hC, k₀, hbound⟩ := krasikov_alphaStar_superpoly_gap A hA
  refine ⟨C, hC, max k₀ 2, le_max_right _ _, fun k hk => ?_⟩
  have h1 := alphaStar_explicit_gap_and_frontier_synthesis.1 k (le_trans (le_max_right _ _) hk)
  have h2 := (hbound k (le_trans (le_max_left _ _) hk)).2
  exact ⟨by linarith, h2⟩

/-- **Theorem A2 (Asymptotic Convergence to 1):** `lim_{k → ∞} alphaStar k = 1`. -/
theorem krasikov_alphaStar_tendsto_one :
    Filter.Tendsto alphaStar Filter.atTop (nhds 1) := by
  obtain ⟨C, hC, k₀, hgap⟩ := krasikov_alphaStar_superpoly_gap 1 (by norm_num)
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max k₀ (Nat.ceil (C / ε) + 1), fun k hk => ?_⟩
  have hk0 : k₀ ≤ k := le_trans (le_max_left _ _) hk
  have hkC : C / ε < (k : ℝ) := by
    have h1 : Nat.ceil (C / ε) + 1 ≤ k := le_trans (le_max_right _ _) hk
    have h2 : (Nat.ceil (C / ε) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (C / ε)]
  rcases hgap k hk0 with ⟨hlb, hub⟩
  rw [Real.rpow_neg_one] at hub
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans (div_pos hC hε) hkC
  rw [Real.dist_eq, abs_of_neg (by linarith), neg_sub]
  have hdiv : C * (k : ℝ)⁻¹ < ε := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hk_pos]
    have := (div_lt_iff₀ hε).mp hkC
    linarith
  exact lt_of_le_of_lt hub hdiv

/-- Every exponent `0 < α < 1` admits a valid finite-level Krasikov–Lagarias dual certificate. -/
theorem krasikov_all_subunit_exponents {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ k : ℕ, 2 ≤ k ∧ HasKrasikovDualCert k α := by
  have hlim := Metric.tendsto_atTop.mp krasikov_alphaStar_tendsto_one (1 - α) (by linarith)
  rcases hlim with ⟨N, hN⟩
  refine ⟨max N 2, le_max_right _ _, ?_⟩
  have hd := hN (max N 2) (le_max_left _ _)
  rw [Real.dist_eq, abs_lt] at hd
  exact (krasikov_dual_cert_iff_lt_alphaStar.1 (max N 2) (le_max_right _ _) α hα0).mpr (by linarith)

/-- **Theorem A3 (Full Sub-Linear Basin-1 Exponent `1 - ε` on Frozen `Collatz.iter`):**
for every `ε > 0`, there exists `c > 0` such that for every `N ≥ 1`,
`c * N^(1 - ε) ≤ #{1 ≤ x ≤ N | ∃ t, Collatz.iter t x = 1}`. -/
theorem collatz_basin_one_superpoly_exponent (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      c * (N : ℝ) ^ (1 - ε) ≤
        (((Finset.Icc 1 N).filter (fun x => ∃ t, Collatz.iter t x = 1)).card : ℝ) := by
  have h1_mem : ∀ N : ℕ, 1 ≤ N → 1 ∈ (Finset.Icc 1 N).filter (fun x => ∃ t, Collatz.iter t x = 1) := by
    intro N hN
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, ⟨0, rfl⟩⟩
  have hcard_ge1 : ∀ N : ℕ, 1 ≤ N →
      (1 : ℝ) ≤ (((Finset.Icc 1 N).filter (fun x => ∃ t, Collatz.iter t x = 1)).card : ℝ) := by
    intro N hN
    have : 1 ≤ ((Finset.Icc 1 N).filter (fun x => ∃ t, Collatz.iter t x = 1)).card :=
      Finset.card_pos.mpr ⟨1, h1_mem N hN⟩
    exact_mod_cast this
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, by norm_num, fun N hN => ?_⟩
    rw [one_mul]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpow : (N : ℝ) ^ (1 - ε) ≤ 1 := by
      calc (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = 1 := Real.rpow_zero _
    exact hpow.trans (hcard_ge1 N hN)
  · push Not at hε1
    -- Choose rational `p / q ∈ [1 - ε, 1)`
    set q : ℕ := Nat.ceil (2 / ε) + 2
    set p : ℕ := q - 1
    have hq_pos : 0 < q := by dsimp only [q]; omega
    have hp_pos : 0 < p := by dsimp only [p, q]; omega
    have hα_pos : 0 < (p : ℝ) / (q : ℝ) := by positivity
    have hα_lt1 : (p : ℝ) / (q : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast (show p < q by omega)
    have hα_ge : 1 - ε ≤ (p : ℝ) / (q : ℝ) := by
      have hq_gt : 2 / ε < (q : ℝ) := by
        have h1 := Nat.le_ceil (2 / ε)
        dsimp only [q]; push_cast; linarith
      have h1q : 1 / (q : ℝ) ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hq_gt
        linarith
      have hpeq : (p : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp
      rw [hpeq, sub_div, div_self (by positivity : (q : ℝ) ≠ 0)]
      linarith
    obtain ⟨k, hk2, hcert⟩ := krasikov_all_subunit_exponents hα_pos hα_lt1
    rcases hcert with ⟨Q, D, A, B, E, hD, hE, hA_real, hB_real, hdual⟩
    -- Convert real bounds `(A / D) ≤ (3/2)^(p/q)` and `(B / D) ≤ 2^(-p/q)` to exact `ℕ` power inequalities
    have hA_nat : A ^ q * 2 ^ p ≤ D ^ q * 3 ^ p := by
      have hpow : ((A : ℝ) / (D : ℝ)) ^ q ≤ (((3 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ))) ^ q :=
        pow_le_pow_left₀ (by positivity) hA_real q
      rw [div_pow, ← Real.rpow_natCast (((3 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ))) q,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
        div_mul_cancel₀ _ (by positivity : (q : ℝ) ≠ 0), Real.rpow_natCast, div_pow] at hpow
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at hpow
      have hnat : A ^ q * 2 ^ p ≤ 3 ^ p * D ^ q := by exact_mod_cast hpow
      linarith
    have hB_nat : B ^ q * 2 ^ p ≤ D ^ q := by
      have hpow : ((B : ℝ) / (D : ℝ)) ^ q ≤ ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q :=
        pow_le_pow_left₀ (by positivity) hB_real q
      rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) q,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), neg_mul,
        div_mul_cancel₀ _ (by positivity : (q : ℝ) ≠ 0), Real.rpow_neg (by norm_num),
        Real.rpow_natCast, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hpow
      exact_mod_cast hpow
    set Qmax : ℕ := (nonMult3Set k).sup Q + 1
    have hQmax_pos : 0 < Qmax := Nat.succ_pos _
    have hQ_le : ∀ a ∈ nonMult3Set k, Q a ≤ Qmax := fun a ha =>
      le_trans (Finset.le_sup (f := Q) ha) (Nat.le_succ _)
    have hkl := krasikov_lagarias_power_lower_bound_of_dual_cert
      hk2 hp_pos hq_pos hD hE hQmax_pos hA_nat hB_nat hQ_le hdual
    set c₀ : ℝ := (E : ℝ) / ((D : ℝ) * (Qmax : ℝ) * (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)))
    have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
    -- Show `nonMult3ReachCount k N ≤ ((Finset.Icc 1 N).filter (fun x => ∃ t, Collatz.iter t x = 1)).card`
    have hnm_le : ∀ N : ℕ, nonMult3ReachCount k N ≤
        ((Finset.Icc 1 N).filter (fun x => ∃ t, Collatz.iter t x = 1)).card := by
      intro N
      unfold nonMult3ReachCount
      have heq_sum : ∑ a ∈ nonMult3Set k, allReach (3 ^ k) a N =
          ∑ a ∈ nonMult3Set k, ((Finset.Icc 1 N).filter (fun n => n % 3 ^ k = a ∧ ReachesOne n)).card :=
        Finset.sum_congr rfl fun a _ => by
          rw [allReach_eq_card (3 ^ k) a N]; rfl
      rw [heq_sum]
      have hpw : (nonMult3Set k : Set ℕ).PairwiseDisjoint
          (fun a => (Finset.Icc 1 N).filter (fun n => n % 3 ^ k = a ∧ ReachesOne n)) := by
        intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        exact hne ((Finset.mem_filter.mp hx₁).2.1.symm.trans (Finset.mem_filter.mp hx₂).2.1)
      rw [← Finset.card_biUnion hpw]
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_biUnion.mp hx with ⟨a, _, hxa⟩
      rcases Finset.mem_filter.mp hxa with ⟨hIcc, _, hreach⟩
      exact Finset.mem_filter.mpr ⟨hIcc, hreach⟩
    refine ⟨min c₀ 1, lt_min hc₀_pos (by norm_num), fun N hN => ?_⟩
    by_cases hN2 : 2 ≤ N
    · have h1 := hkl N hN2
      have h2 : (nonMult3ReachCount k N : ℝ) ≤
          (((Finset.Icc 1 N).filter (fun x => ∃ t, Collatz.iter t x = 1)).card : ℝ) := by
        exact_mod_cast hnm_le N
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hpow : (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 hα_ge
      calc min c₀ 1 * (N : ℝ) ^ (1 - ε)
          ≤ c₀ * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) :=
            mul_le_mul (min_le_left _ _) hpow (by positivity) hc₀_pos.le
        _ ≤ (nonMult3ReachCount k N : ℝ) := h1
        _ ≤ _ := h2
    · have hN_eq1 : N = 1 := by omega
      subst hN_eq1
      have h1pow : ((1 : ℕ) : ℝ) ^ (1 - ε) = 1 := by simp
      rw [h1pow, mul_one]
      exact (min_le_right _ _).trans (hcard_ge1 1 le_rfl)

end TheoremAKrasikovSuperpoly

/-!
## Section 6: Theorem B — Simultaneous Growing-Modulus Coalescence on Frozen `Collatz.iter`

Using Lemma A3 (`common_short_cylinder_minorant`), `iterGen_exact_backward_eq` (Wave 22C), and
exact Syracuse path determinism, we prove that for every `θ ∈ (0, 1)` and `A : ℕ`, uniformly in
every interval `(L, L + H]` (`L : ℕ`, `H ≥ H₀`), all but `O_{A,θ}(H / (log H)^A)` odd integers
can be partitioned into pairwise disjoint groups of size `3^K` (`K = ⌊n^θ⌋`, `n = 101 h²`,
`h = ⌊√(log₂ H / 1010)⌋`) containing exactly one starting value in every residue class modulo `3^K`,
all reaching the same positive odd endpoint `y` at the exact same frozen `Collatz.iter (s + n)` time
with `9 n ≤ 5 s ∧ s ≤ 3 n`.
-/

section TheoremBCoalescence

open Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup

/-- Exact identity expressing `backOffset w` as Wave 22C's `backSum 3 w.length`. -/
theorem backOffset_eq_backSum (w : List ℕ) :
    backOffset w = backSum 3 w.length (fun j => (w.drop (j + 1)).sum) := by
  induction w with
  | nil => simp [backOffset_nil, backSum]
  | cons e u ih =>
    rw [backOffset_cons, List.length_cons, ih]
    unfold backSum
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.drop_succ_cons, List.drop_zero, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']; ring

/-- Any exact backward word equation `3^n * x + backOffset w = 2^s * y` (`w ∈ wordShell n s`,
`1 ≤ x`, `1 ≤ y`) certifies `Collatz.iter (s + n) x = y` directly on frozen `Collatz.iter`. -/
theorem collatz_iter_of_wordShell_backward {n s x y : ℕ} {w : List ℕ}
    (hw : w ∈ wordShell n s) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (heq : 3 ^ n * x + backOffset w = 2 ^ s * y) :
    Collatz.iter (s + n) x = y := by
  rcases mem_wordShell.mp hw with ⟨hlen, hpos, hsum⟩
  rw [← iterGen_three_true_eq]
  apply iterGen_exact_backward_eq (p := 3) (by decide) (by decide) true n
    (fun j => (w.drop (j + 1)).sum) s x y
  · intro j hj
    have hlt : j + 1 < w.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.sum_cons]
    have h1 : 1 ≤ w[j + 1] := hpos _ (List.getElem_mem hlt)
    omega
  · cases n with
    | zero => left; rfl
    | succ m =>
      right
      cases w with
      | nil => simp at hlen
      | cons e u =>
        simp only [List.drop_succ_cons, List.drop_zero, List.sum_cons] at hsum ⊢
        have he1 : 1 ≤ e := hpos e List.mem_cons_self
        omega
  · exact hx
  · exact hy
  · simp only [↓reduceIte]
    rw [← hlen, ← backOffset_eq_backSum, hlen]
    exact heq

private theorem two_pow_mul_odd_inj {a₁ a₂ z₁ z₂ : ℕ}
    (hz₁ : z₁ % 2 = 1) (hz₂ : z₂ % 2 = 1) (heq : 2 ^ a₁ * z₁ = 2 ^ a₂ * z₂) :
    a₁ = a₂ ∧ z₁ = z₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : a₂ = a₁ + (a₂ - a₁) := by omega
      rw [hsub, pow_add, mul_assoc] at heq
      have hz1_eq : z₁ = 2 ^ (a₂ - a₁) * z₂ := Nat.eq_of_mul_eq_mul_left (by positivity) heq
      have h2dvd : 2 ∣ z₁ := by
        rw [hz1_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) z₂
      omega
    · have hsub : a₁ = a₂ + (a₁ - a₂) := by omega
      rw [hsub, pow_add, mul_assoc] at heq
      have hz2_eq : z₂ = 2 ^ (a₁ - a₂) * z₁ := (Nat.eq_of_mul_eq_mul_left (by positivity) heq).symm
      have h2dvd : 2 ∣ z₂ := by
        rw [hz2_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) z₁
      omega
  subst ha
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) heq⟩

/-- **Exact Backward-Word Determinism:** at fixed odd depth `n`, a starting value `x` uniquely
determines the word `w`, halving clock `s`, and odd endpoint `y` satisfying
`3^n * x + backOffset w = 2^s * y`. -/
theorem wordShell_backward_unique :
    ∀ (n s₁ s₂ x y₁ y₂ : ℕ) (w₁ w₂ : List ℕ),
      w₁ ∈ wordShell n s₁ → w₂ ∈ wordShell n s₂ →
      y₁ % 2 = 1 → y₂ % 2 = 1 →
      3 ^ n * x + backOffset w₁ = 2 ^ s₁ * y₁ →
      3 ^ n * x + backOffset w₂ = 2 ^ s₂ * y₂ →
      w₁ = w₂ ∧ s₁ = s₂ ∧ y₁ = y₂ := by
  intro n
  induction n with
  | zero =>
    intro s₁ s₂ x y₁ y₂ w₁ w₂ hw₁ hw₂ _ _ heq₁ heq₂
    rcases mem_wordShell.mp hw₁ with ⟨hl₁, _, hs₁⟩
    rcases mem_wordShell.mp hw₂ with ⟨hl₂, _, hs₂⟩
    have hw1 : w₁ = [] := List.eq_nil_of_length_eq_zero hl₁
    have hw2 : w₂ = [] := List.eq_nil_of_length_eq_zero hl₂
    subst hw1; subst hw2
    simp only [List.sum_nil] at hs₁ hs₂
    subst hs₁; subst hs₂
    simp only [pow_zero, one_mul, backOffset_nil, add_zero] at heq₁ heq₂
    exact ⟨rfl, rfl, heq₁.symm.trans heq₂⟩
  | succ m ih =>
    intro s₁ s₂ x y₁ y₂ w₁ w₂ hw₁ hw₂ hy₁ hy₂ heq₁ heq₂
    rcases mem_wordShell.mp hw₁ with ⟨hl₁, hp₁, hs₁⟩
    rcases mem_wordShell.mp hw₂ with ⟨hl₂, hp₂, hs₂⟩
    cases hr₁ : w₁.reverse with
    | nil =>
      have := congrArg List.length hr₁
      simp [hl₁] at this
    | cons a₁ u₁ =>
      cases hr₂ : w₂.reverse with
      | nil =>
        have := congrArg List.length hr₂
        simp [hl₂] at this
      | cons a₂ u₂ =>
        have hu₁_len : u₁.length = m := by
          have := congrArg List.length hr₁; simp [hl₁] at this; exact this.symm
        have hu₂_len : u₂.length = m := by
          have := congrArg List.length hr₂; simp [hl₂] at this; exact this.symm
        have ha₁_pos : 1 ≤ a₁ := by
          have : a₁ ∈ w₁.reverse := by rw [hr₁]; exact List.mem_cons_self
          exact hp₁ a₁ (List.mem_reverse.mp this)
        have ha₂_pos : 1 ≤ a₂ := by
          have : a₂ ∈ w₂.reverse := by rw [hr₂]; exact List.mem_cons_self
          exact hp₂ a₂ (List.mem_reverse.mp this)
        have hu₁_pos : ∀ e ∈ u₁, 1 ≤ e := fun e he => by
          have : e ∈ w₁.reverse := by rw [hr₁]; exact List.mem_cons_of_mem a₁ he
          exact hp₁ e (List.mem_reverse.mp this)
        have hu₂_pos : ∀ e ∈ u₂, 1 ≤ e := fun e he => by
          have : e ∈ w₂.reverse := by rw [hr₂]; exact List.mem_cons_of_mem a₂ he
          exact hp₂ e (List.mem_reverse.mp this)
        have hs₁_eq : s₁ = a₁ + u₁.sum := by
          have := congrArg List.sum hr₁
          rw [List.sum_reverse, hs₁, List.sum_cons] at this; exact this
        have hs₂_eq : s₂ = a₂ + u₂.sum := by
          have := congrArg List.sum hr₂
          rw [List.sum_reverse, hs₂, List.sum_cons] at this; exact this
        have hbo₁ : backOffset w₁ = 3 ^ m + 2 ^ a₁ * backOffset u₁.reverse := by
          unfold backOffset; rw [hr₁, syrOffset, hu₁_len, List.reverse_reverse]
        have hbo₂ : backOffset w₂ = 3 ^ m + 2 ^ a₂ * backOffset u₂.reverse := by
          unfold backOffset; rw [hr₂, syrOffset, hu₂_len, List.reverse_reverse]
        -- Extract `3^m * (3 * x + 1) = 2^a₁ * z₁ = 2^a₂ * z₂` with `z₁, z₂` odd
        have hstep1 : 3 ^ m * (3 * x + 1) + 2 ^ a₁ * backOffset u₁.reverse = 2 ^ a₁ * (2 ^ u₁.sum * y₁) := by
          rw [← mul_assoc, ← pow_add, ← hs₁_eq, ← heq₁, hbo₁, pow_succ]; ring
        have hstep2 : 3 ^ m * (3 * x + 1) + 2 ^ a₂ * backOffset u₂.reverse = 2 ^ a₂ * (2 ^ u₂.sum * y₂) := by
          rw [← mul_assoc, ← pow_add, ← hs₂_eq, ← heq₂, hbo₂, pow_succ]; ring
        have hle₁ : backOffset u₁.reverse ≤ 2 ^ u₁.sum * y₁ :=
          Nat.le_of_mul_le_mul_left (show 2 ^ a₁ * backOffset u₁.reverse ≤ 2 ^ a₁ * (2 ^ u₁.sum * y₁) by omega) (by positivity)
        have hle₂ : backOffset u₂.reverse ≤ 2 ^ u₂.sum * y₂ :=
          Nat.le_of_mul_le_mul_left (show 2 ^ a₂ * backOffset u₂.reverse ≤ 2 ^ a₂ * (2 ^ u₂.sum * y₂) by omega) (by positivity)
        set z₁ := 2 ^ u₁.sum * y₁ - backOffset u₁.reverse
        set z₂ := 2 ^ u₂.sum * y₂ - backOffset u₂.reverse
        have hz₁_eq : 3 ^ m * (3 * x + 1) = 2 ^ a₁ * z₁ := by
          dsimp only [z₁]; rw [Nat.mul_sub_left_distrib]; omega
        have hz₂_eq : 3 ^ m * (3 * x + 1) = 2 ^ a₂ * z₂ := by
          dsimp only [z₂]; rw [Nat.mul_sub_left_distrib]; omega
        have hz_odd : ∀ (u : List ℕ) (y : ℕ), u.length = m → (∀ e ∈ u, 1 ≤ e) → y % 2 = 1 →
            backOffset u.reverse ≤ 2 ^ u.sum * y → (2 ^ u.sum * y - backOffset u.reverse) % 2 = 1 := by
          intro u y hulen hupos hy hle
          cases u with
          | nil =>
            simp only [List.sum_nil, pow_zero, one_mul, List.reverse_nil, backOffset_nil, Nat.sub_zero]
            exact hy
          | cons b bs =>
            have hbo_odd : backOffset (b :: bs).reverse % 2 = 1 :=
              backOffset_odd (by simp : (b :: bs).reverse ≠ []) (fun e he => hupos e (List.mem_reverse.mp he))
            have hsum_pos : 1 ≤ (b :: bs).sum := by
              rw [List.sum_cons]; have := hupos b List.mem_cons_self; omega
            have h2even : 2 ^ (b :: bs).sum * y % 2 = 0 := by
              have : 2 ∣ 2 ^ (b :: bs).sum * y := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) y
              exact Nat.mod_eq_zero_of_dvd this
            omega
        have hz₁_odd : z₁ % 2 = 1 := hz_odd u₁ y₁ hu₁_len hu₁_pos hy₁ hle₁
        have hz₂_odd : z₂ % 2 = 1 := hz_odd u₂ y₂ hu₂_len hu₂_pos hy₂ hle₂
        obtain ⟨ha_eq, hz_eq⟩ := two_pow_mul_odd_inj hz₁_odd hz₂_odd (hz₁_eq.symm.trans hz₂_eq)
        subst ha_eq
        -- Since `3^m` is odd and `2^a₁ ∣ 3^m * (3 * x + 1)`, we have `2^a₁ ∣ 3 * x + 1`
        have hcop : Nat.Coprime (2 ^ a₁) (3 ^ m) :=
          ((by decide : Nat.Coprime 2 3).pow_left a₁).pow_right m
        have hdvd_3x1 : 2 ^ a₁ ∣ 3 * x + 1 := hcop.dvd_of_dvd_mul_left ⟨z₁, hz₁_eq⟩
        rcases hdvd_3x1 with ⟨x', hx'⟩
        have hz₁_3x' : 3 ^ m * x' = z₁ := by
          apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ a₁ by positivity)
          rw [← hz₁_eq, hx']; ring
        have hrec₁ : 3 ^ m * x' + backOffset u₁.reverse = 2 ^ u₁.sum * y₁ := by
          rw [hz₁_3x']; dsimp only [z₁]; omega
        have hrec₂ : 3 ^ m * x' + backOffset u₂.reverse = 2 ^ u₂.sum * y₂ := by
          rw [hz₁_3x', hz_eq]; dsimp only [z₂]; omega
        have hmem₁ : u₁.reverse ∈ wordShell m u₁.sum :=
          mem_wordShell.mpr ⟨by simp [hu₁_len], fun e he => hu₁_pos e (List.mem_reverse.mp he), List.sum_reverse u₁⟩
        have hmem₂ : u₂.reverse ∈ wordShell m u₂.sum :=
          mem_wordShell.mpr ⟨by simp [hu₂_len], fun e he => hu₂_pos e (List.mem_reverse.mp he), List.sum_reverse u₂⟩
        obtain ⟨hu_rev_eq, husum_eq, hy_eq⟩ := ih u₁.sum u₂.sum x' y₁ y₂ u₁.reverse u₂.reverse hmem₁ hmem₂ hy₁ hy₂ hrec₁ hrec₂
        have hu_eq : u₁ = u₂ := by
          have := congrArg List.reverse hu_rev_eq
          rwa [List.reverse_reverse, List.reverse_reverse] at this
        have hw_eq : w₁ = w₂ := by
          have h1 : w₁.reverse = w₂.reverse := by rw [hr₁, hr₂, hu_eq]
          have := congrArg List.reverse h1
          rwa [List.reverse_reverse, List.reverse_reverse] at this
        exact ⟨hw_eq, by rw [hs₁_eq, hs₂_eq, husum_eq], hy_eq⟩

/-- Odd integers in `[a, b]` hit every residue class mod `3^p` uniformly across full periods of length `3^p`. -/
theorem odd_interval_zmod_sum_ge (p a b : ℕ) {φ : ZMod (3 ^ p) → ℝ} (hφ : ∀ z, 0 ≤ φ z) :
    ((((Finset.Icc a b).filter (fun y => y % 2 = 1)).card : ℝ) - (3 : ℝ) ^ p) * haarMean p φ ≤
    ∑ y ∈ (Finset.Icc a b).filter (fun y => y % 2 = 1), φ (y : ZMod (3 ^ p)) := by
  have : NeZero (3 ^ p) := ⟨pow_ne_zero p (by decide)⟩
  set S_odd := (Finset.Icc a b).filter (fun y => y % 2 = 1)
  set a₀ := if a % 2 = 1 then a else a + 1
  have ha₀_odd : a₀ % 2 = 1 := by dsimp only [a₀]; split_ifs <;> omega
  set q := S_odd.card / 3 ^ p
  have hS_eq : S_odd = (Finset.range S_odd.card).image (fun j => a₀ + 2 * j) := by
    by_cases hempty : S_odd.card = 0
    · rw [hempty, Finset.range_zero, Finset.image_empty]
      exact Finset.card_eq_zero.mp hempty
    · have hS_ne : S_odd.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
      have ha0_le_b : a₀ ≤ b := by
        rcases hS_ne with ⟨y, hy⟩
        rcases Finset.mem_filter.mp hy with ⟨hyI, hyodd⟩
        rcases Finset.mem_Icc.mp hyI with ⟨hya, hyb⟩
        dsimp only [a₀]; split_ifs <;> omega
      set m := (b - a₀) / 2 + 1
      have hS_eq_m : S_odd = (Finset.range m).image (fun j => a₀ + 2 * j) := by
        ext y
        simp only [S_odd, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨hya, hyb⟩, hyodd⟩
          have ha0y : a₀ ≤ y := by dsimp only [a₀]; split_ifs <;> omega
          refine ⟨(y - a₀) / 2, ?_, by omega⟩
          dsimp only [m]; omega
        · rintro ⟨j, hj, rfl⟩
          dsimp only [m] at hj
          refine ⟨⟨by dsimp only [a₀]; split_ifs <;> omega, by omega⟩, by omega⟩
      have hinj : Set.InjOn (fun j => a₀ + 2 * j) (Finset.range m : Set ℕ) := fun _ _ _ _ heq => by
        dsimp only at heq; omega
      have hcard_m : S_odd.card = m := by rw [hS_eq_m, Finset.card_image_of_injOn hinj, Finset.card_range]
      rw [hcard_m]; exact hS_eq_m
  have hsub : (Finset.range (q * 3 ^ p)).image (fun j => a₀ + 2 * j) ⊆ S_odd := by
    rw [hS_eq]
    exact Finset.image_subset_image (Finset.range_mono (Nat.div_mul_le_self S_odd.card (3 ^ p)))
  have hsum_ge :
      ∑ y ∈ (Finset.range (q * 3 ^ p)).image (fun j => a₀ + 2 * j), φ (y : ZMod (3 ^ p)) ≤
      ∑ y ∈ S_odd, φ (y : ZMod (3 ^ p)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hφ _
  have hinj_q : Set.InjOn (fun j => a₀ + 2 * j) (Finset.range (q * 3 ^ p) : Set ℕ) := fun _ _ _ _ heq => by
    dsimp only at heq; omega
  rw [Finset.sum_image hinj_q] at hsum_ge
  -- Partition `Finset.range (q * 3^p)` into `q` blocks of size `3^p`
  have hblock_sum :
      ∑ j ∈ Finset.range (q * 3 ^ p), φ ((a₀ + 2 * j : ℕ) : ZMod (3 ^ p)) =
      (q : ℝ) * ((3 : ℝ) ^ p * haarMean p φ) := by
    have hsplit : ∑ j ∈ Finset.range (q * 3 ^ p), φ ((a₀ + 2 * j : ℕ) : ZMod (3 ^ p)) =
        ∑ t ∈ Finset.range q, ∑ r ∈ Finset.range (3 ^ p), φ ((a₀ + 2 * (t * 3 ^ p + r) : ℕ) : ZMod (3 ^ p)) := by
      have hbij : Finset.range (q * 3 ^ p) =
          (Finset.range q ×ˢ Finset.range (3 ^ p)).image (fun pr => pr.1 * 3 ^ p + pr.2) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product]
        constructor
        · intro hj
          refine ⟨(j / 3 ^ p, j % 3 ^ p), ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt j (by positivity)⟩, ?_⟩
          rw [mul_comm, Nat.div_add_mod]
        · rintro ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩
          have h1 : (t + 1) * 3 ^ p ≤ q * 3 ^ p := Nat.mul_le_mul_right (3 ^ p) ht
          linarith
      rw [hbij, Finset.sum_image]
      · rw [Finset.sum_product]
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨_, hr₁⟩
        rcases Finset.mem_product.mp hp₂ with ⟨_, hr₂⟩
        rw [Finset.mem_range] at hr₁ hr₂
        have hdiv : p₁.1 = p₂.1 := by
          have h1 := congrArg (· / 3 ^ p) heq
          dsimp only at h1
          have h3pos : 0 < 3 ^ p := by positivity
          rw [Nat.add_comm (p₁.1 * 3 ^ p) p₁.2, Nat.add_comm (p₂.1 * 3 ^ p) p₂.2,
            Nat.add_mul_div_right _ _ h3pos, Nat.add_mul_div_right _ _ h3pos,
            Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂, zero_add, zero_add] at h1
          exact h1
        have hmod : p₁.2 = p₂.2 := by
          have h2 := congrArg (· % 3 ^ p) heq
          dsimp only at h2
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at h2
          exact h2
        exact Prod.ext hdiv hmod
    rw [hsplit]
    have heach : ∀ t ∈ Finset.range q,
        ∑ r ∈ Finset.range (3 ^ p), φ ((a₀ + 2 * (t * 3 ^ p + r) : ℕ) : ZMod (3 ^ p)) =
        (3 : ℝ) ^ p * haarMean p φ := by
      intro t _
      have hfull : (3 : ℝ) ^ p * haarMean p φ = ∑ z : ZMod (3 ^ p), φ z := by
        unfold haarMean
        rw [← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity), one_mul]
      rw [hfull]
      let f_r : ℕ → ZMod (3 ^ p) := fun r => ((a₀ + 2 * (t * 3 ^ p + r) : ℕ) : ZMod (3 ^ p))
      have hinj_r : Set.InjOn f_r (Finset.range (3 ^ p) : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ heq
        dsimp only [f_r] at heq
        push_cast at heq
        have h2eq : (2 : ZMod (3 ^ p)) * (r₁ : ZMod (3 ^ p)) = (2 : ZMod (3 ^ p)) * (r₂ : ZMod (3 ^ p)) := by
          linear_combination heq
        have hreq := (isUnit_two_zmod_three_pow p).mul_left_cancel h2eq
        have hv := congrArg ZMod.val hreq
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (Finset.mem_range.mp hr₁), Nat.mod_eq_of_lt (Finset.mem_range.mp hr₂)] at hv
        exact hv
      have himg_eq : (Finset.range (3 ^ p)).image f_r = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injOn hinj_r, Finset.card_range, ZMod.card]
      rw [← himg_eq, Finset.sum_image hinj_r]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hblock_sum] at hsum_ge
  have hq_ge : (S_odd.card : ℝ) - (3 : ℝ) ^ p ≤ (q : ℝ) * (3 : ℝ) ^ p := by
    have hnat : S_odd.card < (q + 1) * 3 ^ p := by
      dsimp only [q]
      rw [add_mul, one_mul]
      have hdm := Nat.div_add_mod S_odd.card (3 ^ p)
      have hml := Nat.mod_lt S_odd.card (show 0 < 3 ^ p by positivity)
      rw [mul_comm] at hdm; omega
    have hreal : (S_odd.card : ℝ) < ((q : ℝ) + 1) * (3 : ℝ) ^ p := by exact_mod_cast hnat
    linarith
  have hmul := mul_le_mul_of_nonneg_right hq_ge (haarMean_nonneg hφ)
  linarith

/-- **Theorem B (Simultaneous Growing-Modulus Coalescence on Frozen `Collatz.iter`):**
for every `A : ℕ` and `θ ∈ (0, 1)`, there exist `C > 0` and `H₀ ≥ 2` such that uniformly in every
integer interval `(L, L + H]` (`H ≥ H₀`, `L : ℕ`), with `h = ⌊√(log₂ H / 1010)⌋`, `n = 101 h²`,
and `K = ⌊n^θ⌋`, all but at most `C * H / (log H)^A` odd integers in `(L, L + H]` can be
partitioned into pairwise disjoint groups of size `3^K` containing exactly one starting value in
every residue class modulo `3^K`, all reaching the same positive odd endpoint `y` at the exact
same frozen `Collatz.iter (s + n)` time with `9 n ≤ 5 s ∧ s ≤ 3 n`. -/
theorem simultaneous_growing_modulus_coalescence (A : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (C : ℝ) (H₀ : ℕ), 0 < C ∧ 2 ≤ H₀ ∧
      ∀ (H : ℕ), H₀ ≤ H → ∀ (L : ℕ),
        let h : ℕ := Nat.floor (Real.sqrt (Real.logb 2 (H : ℝ) / 1010))
        let n : ℕ := 101 * h ^ 2
        let K : ℕ := Nat.floor ((n : ℝ) ^ θ)
        ∃ (groups : Finset (Finset ℕ)),
          (∀ G ∈ groups, G ⊆ (Finset.Ioc L (L + H)).filter (fun x => x % 2 = 1)) ∧
          (groups : Set (Finset ℕ)).PairwiseDisjoint id ∧
          (∀ G ∈ groups,
            G.card = 3 ^ K ∧
            (∀ r : ZMod (3 ^ K), ∃! x ∈ G, (x : ZMod (3 ^ K)) = r) ∧
            ∃ s y : ℕ, 9 * n ≤ 5 * s ∧ s ≤ 3 * n ∧ 1 ≤ y ∧ y % 2 = 1 ∧
              ∀ x ∈ G, Collatz.iter (s + n) x = y) ∧
          ((((Finset.Ioc L (L + H)).filter (fun x => x % 2 = 1) \ groups.biUnion id).card : ℝ) ≤
            C * (H : ℝ) / (Real.log (H : ℝ)) ^ A) := by
  obtain ⟨D, C_m, h₀, hD1, hCm_pos, hh₀2, hminor⟩ := common_short_cylinder_minorant A hθ0.le hθ1
  obtain ⟨C_D, hCD_pos, hCD_bound⟩ := exp_decay_le_inv_pow (ρ := 1 / 2) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) D
  obtain ⟨C_A, hCA_pos, hCA_bound⟩ := exp_decay_le_inv_pow (ρ := 1 / 2) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) A
  set C_tot : ℝ := (40 : ℝ) ^ A * (C_m / 2 + (C_D + 5) * C_A)
  set H₀ : ℕ := max 2 (2 ^ (1010 * h₀ ^ 2))
  refine ⟨C_tot, H₀, by positivity, le_max_left _ _, ?_⟩
  intro H hH L
  have hH2 : 2 ≤ H := le_trans (le_max_left _ _) hH
  have hH_pow : 2 ^ (1010 * h₀ ^ 2) ≤ H := le_trans (le_max_right _ _) hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  set h := Nat.floor (Real.sqrt (Real.logb 2 (H : ℝ) / 1010))
  set n := 101 * h ^ 2
  set p := 101 * h
  set K := Nat.floor ((n : ℝ) ^ θ)
  have hlogb_ge : (1010 * h₀ ^ 2 : ℝ) ≤ Real.logb 2 (H : ℝ) := by
    have h1 : (2 : ℝ) ^ (1010 * h₀ ^ 2) ≤ (H : ℝ) := by exact_mod_cast hH_pow
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    calc (1010 * h₀ ^ 2 : ℝ) * Real.log 2
        = Real.log ((2 : ℝ) ^ (1010 * h₀ ^ 2)) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ Real.log (H : ℝ) := Real.log_le_log (by positivity) h1
  have hlogb_nn : 0 ≤ Real.logb 2 (H : ℝ) := le_trans (by positivity) hlogb_ge
  have hh_ge_h0 : h₀ ≤ h := by
    dsimp only [h]
    rw [Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    linarith only [hlogb_ge]
  have hh2 : 2 ≤ h := le_trans hh₀2 hh_ge_h0
  have hn_pos_nat : 1 ≤ n := by dsimp only [n]; nlinarith
  have hp_le_n : p ≤ n := by dsimp only [p, n]; nlinarith
  have hK_le : (K : ℝ) ≤ (n : ℝ) ^ θ := Nat.floor_le (by positivity)
  -- Growth relations between `n`, `2^(10*n)`, `H`, and `Real.log H`:
  have h2pow_10n_le_H : (2 : ℝ) ^ (10 * n) ≤ (H : ℝ) := by
    have hsq : (h : ℝ) ^ 2 ≤ Real.logb 2 (H : ℝ) / 1010 := by
      have h1 : (h : ℝ) ≤ Real.sqrt (Real.logb 2 (H : ℝ) / 1010) := Nat.floor_le (Real.sqrt_nonneg _)
      have h2 := mul_self_le_mul_self (Nat.cast_nonneg h) h1
      rw [← sq, Real.mul_self_sqrt (by positivity)] at h2
      exact h2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h10n : ((10 * n : ℕ) : ℝ) * Real.log 2 ≤ Real.log (H : ℝ) := by
      have h1 : (10 * (n : ℝ)) ≤ Real.logb 2 (H : ℝ) := by
        dsimp only [n]; push_cast; linarith
      rw [Real.logb, le_div_iff₀ hlog2_pos] at h1
      push_cast; linarith
    have hexp := Real.exp_le_exp.mpr h10n
    rw [Real.exp_log hH_pos, ← Real.log_pow, Real.exp_log (by positivity)] at hexp
    exact hexp
  have hlogH_le_40n : Real.log (H : ℝ) ≤ 40 * (n : ℝ) := by
    have hlt : Real.sqrt (Real.logb 2 (H : ℝ) / 1010) < (h : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle2h : (h : ℝ) + 1 ≤ 2 * (h : ℝ) := by
      have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
      linarith
    have hsq : Real.logb 2 (H : ℝ) / 1010 ≤ 4 * (h : ℝ) ^ 2 := by
      have h1 : Real.sqrt (Real.logb 2 (H : ℝ) / 1010) ≤ 2 * (h : ℝ) := hlt.le.trans hle2h
      have h2 := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
      rw [Real.mul_self_sqrt (by positivity)] at h2
      linarith
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogb_eq : Real.log (H : ℝ) = Real.log 2 * Real.logb 2 (H : ℝ) := by
      rw [Real.logb, mul_div_cancel₀ _ (ne_of_gt hlog2_pos)]
    rw [hlogb_eq]
    have h1 : Real.log 2 * Real.logb 2 (H : ℝ) ≤ 1 * Real.logb 2 (H : ℝ) :=
      mul_le_mul_of_nonneg_right hlog2_le1 hlogb_nn
    dsimp only [n]; push_cast; linarith
  -- Obtain Lemma A3's common minorant `g s : ZMod (3^p) → ℝ`
  obtain ⟨g, hg_nn, _, hg_supp, hg_pt, hg_mass⟩ := hminor h hh_ge_h0 K hK_le
  -- Also note `∑ s ∈ range (3*n + 1), haarMean p (g s) ≤ 1`
  have hg_sum_le1 : ∑ s ∈ Finset.range (3 * n + 1), haarMean p (g s) ≤ 1 := by
    have hle_sp : ∀ s ∈ Finset.range (3 * n + 1), haarMean p (g s) ≤ shellProb n s := by
      intro s _
      have hmean_eq : haarMean p (g s) =
          haarMean (n + K) (fun z => g s (coarseProjLe (by omega : p ≤ n + K) z)) := by
        unfold haarMean
        rw [coarseProjLe_sum (by omega : p ≤ n + K)]
        have h3eq : (3 : ℝ) ^ (-((n + K : ℕ) : ℤ)) * (3 : ℝ) ^ (n + K - p) = (3 : ℝ) ^ (-(p : ℤ)) := by
          rw [← zpow_natCast (3 : ℝ) (n + K - p), ← zpow_add₀ (by norm_num)]
          congr 1; omega
        rw [← mul_assoc, h3eq]
      rw [hmean_eq]
      have havg := haarMean_mono (q := n + K) (fun z => hg_pt s z)
      refine havg.trans ?_
      unfold haarMean
      rw [← Finset.mul_sum, ← Nat.cast_sum]
      have hcard_sum : ∑ z : ZMod (3 ^ (n + K)),
            ((wordShell n s).filter (fun w => realBackOffset w ≤ (n : ℝ) ^ D ∧ backPoint (n + K) w = z)).card ≤
          (wordShell n s).card := by
        have hle_fib : ∑ z : ZMod (3 ^ (n + K)),
              ((wordShell n s).filter (fun w => realBackOffset w ≤ (n : ℝ) ^ D ∧ backPoint (n + K) w = z)).card ≤
            ∑ z : ZMod (3 ^ (n + K)), ((wordShell n s).filter (fun w => backPoint (n + K) w = z)).card :=
          Finset.sum_le_sum fun z _ => Finset.card_le_card (fun w hw =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.2⟩)
        refine hle_fib.trans_eq ?_
        rw [← Finset.card_biUnion]
        · congr 1; ext w; simp
        · intro z₁ _ z₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro w hw₁ hw₂
          exact hne ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2)
      have h3cancel : (3 : ℝ) ^ (-((n + K : ℕ) : ℤ)) * ((3 : ℝ) ^ (n + K) * (1 / 2 : ℝ) ^ s *
            ((∑ z : ZMod (3 ^ (n + K)),
              ((wordShell n s).filter (fun w => realBackOffset w ≤ (n : ℝ) ^ D ∧ backPoint (n + K) w = z)).card : ℕ) : ℝ)) =
          (1 / 2 : ℝ) ^ s *
            ((∑ z : ZMod (3 ^ (n + K)),
              ((wordShell n s).filter (fun w => realBackOffset w ≤ (n : ℝ) ^ D ∧ backPoint (n + K) w = z)).card : ℕ) : ℝ) := by
        rw [← mul_assoc, ← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), one_mul]
      rw [h3cancel]
      unfold shellProb
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_sum) (by positivity)
    calc ∑ s ∈ Finset.range (3 * n + 1), haarMean p (g s)
        ≤ ∑ s ∈ Finset.range (3 * n + 1), shellProb n s := Finset.sum_le_sum hle_sp
      _ ≤ ∑' s, shellProb n s := (shellProb_summable n).sum_le_tsum _ (fun _ _ => shellProb_nonneg n _)
      _ = 1 := shellProb_tsum_eq_one n
  -- Build the disjoint family of `3^K`-groups explicitly!
  have : NeZero (3 ^ K) := ⟨pow_ne_zero K (by decide)⟩
  set B : ℝ := (n : ℝ) ^ D
  let S_clocks : Finset ℕ := (Finset.range (3 * n + 1)).filter (fun s => 9 * n ≤ 5 * s)
  let yLo (s : ℕ) : ℕ := Nat.floor ((3 : ℝ) ^ n / (2 : ℝ) ^ s * (L : ℝ) + B) + 1
  let yHi (s : ℕ) : ℕ := Nat.floor ((3 : ℝ) ^ n / (2 : ℝ) ^ s * ((L + H : ℕ) : ℝ))
  let Y_set (s : ℕ) : Finset ℕ := (Finset.Icc (yLo s) (yHi s)).filter (fun y => y % 2 = 1)
  let W_cell (s y : ℕ) (r : ZMod (3 ^ K)) : Finset (List ℕ) :=
    (wordShell n s).filter (fun w => realBackOffset w ≤ B ∧
      backPoint (n + K) w = (y : ZMod (3 ^ (n + K))) -
        (3 : ZMod (3 ^ (n + K))) ^ n * ((2 : ZMod (3 ^ (n + K)))⁻¹) ^ s * (r.val : ZMod (3 ^ (n + K))))
  let m_cnt (s y : ℕ) : ℕ :=
    (Finset.univ : Finset (ZMod (3 ^ K))).inf' Finset.univ_nonempty (fun r => (W_cell s y r).card)
  -- For each `(s, y, r)` and `t < m_cnt s y`, pick the `t`-th word in `W_cell s y r`
  let pickWord (s y : ℕ) (r : ZMod (3 ^ K)) (t : ℕ) (ht : t < m_cnt s y) : List ℕ :=
    ((W_cell s y r).equivFin.symm ⟨t, lt_of_lt_of_le ht (Finset.inf'_le (fun r' => (W_cell s y r').card) (Finset.mem_univ r))⟩).1
  have hpick_mem : ∀ s y r t ht, pickWord s y r t ht ∈ W_cell s y r := fun s y r t ht =>
    ((W_cell s y r).equivFin.symm _).2
  have hpick_inj : ∀ s y r t₁ ht₁ t₂ ht₂, pickWord s y r t₁ ht₁ = pickWord s y r t₂ ht₂ → t₁ = t₂ := by
    intro s y r t₁ ht₁ t₂ ht₂ heq
    have hsub : ((W_cell s y r).equivFin.symm ⟨t₁, lt_of_lt_of_le ht₁ (Finset.inf'_le _ (Finset.mem_univ r))⟩) =
        ((W_cell s y r).equivFin.symm ⟨t₂, lt_of_lt_of_le ht₂ (Finset.inf'_le _ (Finset.mem_univ r))⟩) :=
      Subtype.ext heq
    have hfin := ((W_cell s y r).equivFin.symm).injective hsub
    exact congrArg Fin.val hfin
  -- Map each word `w ∈ W_cell s y r` (`s ∈ S_clocks`, `y ∈ Y_set s`) to its exact starting integer `x`
  let startX (s y : ℕ) (w : List ℕ) : ℕ := (2 ^ s * y - backOffset w) / 3 ^ n
  have hstartX_props : ∀ s ∈ S_clocks, ∀ y ∈ Y_set s, ∀ r : ZMod (3 ^ K), ∀ w ∈ W_cell s y r,
      3 ^ n * startX s y w + backOffset w = 2 ^ s * y ∧
      startX s y w ∈ (Finset.Ioc L (L + H)).filter (fun x => x % 2 = 1) ∧
      ((startX s y w : ℕ) : ZMod (3 ^ K)) = r ∧
      Collatz.iter (s + n) (startX s y w) = y := by
    intro s hs y hy r w hw
    rcases Finset.mem_filter.mp hs with ⟨hs_rng, hs9⟩
    have hs3 : s ≤ 3 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_rng)
    rcases Finset.mem_filter.mp hy with ⟨hyI, hyodd⟩
    rcases Finset.mem_Icc.mp hyI with ⟨hy_lo, hy_hi⟩
    rcases Finset.mem_filter.mp hw with ⟨hws, hbo_le, hbp⟩
    rcases mem_wordShell.mp hws with ⟨hwlen, hwpos, hwsum⟩
    -- 1. Real bounds: `3^n * L < 2^s * y - backOffset w ≤ 3^n * (L + H)`
    have hbo_real : (backOffset w : ℝ) ≤ (2 : ℝ) ^ s * B := by
      unfold realBackOffset at hbo_le
      rw [hwsum] at hbo_le
      have hmul := mul_le_mul_of_nonneg_left hbo_le (show (0 : ℝ) ≤ (2 : ℝ) ^ s by positivity)
      have hc : (2 : ℝ) ^ s * ((backOffset w : ℝ) * (1 / 2 : ℝ) ^ s) = (backOffset w : ℝ) := by
        calc (2 : ℝ) ^ s * ((backOffset w : ℝ) * (1 / 2 : ℝ) ^ s)
            = (backOffset w : ℝ) * ((2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s) := by ring
          _ = (backOffset w : ℝ) := by rw [← mul_pow]; norm_num
      linarith only [hmul, hc]
    have hy_gt : (3 : ℝ) ^ n / (2 : ℝ) ^ s * (L : ℝ) + B < (y : ℝ) := by
      dsimp only [yLo] at hy_lo
      have h1 : (Nat.floor ((3 : ℝ) ^ n / (2 : ℝ) ^ s * (L : ℝ) + B) : ℝ) + 1 ≤ (y : ℝ) := by
        exact_mod_cast hy_lo
      linarith [Nat.lt_floor_add_one ((3 : ℝ) ^ n / (2 : ℝ) ^ s * (L : ℝ) + B)]
    have h2sy_gt : (3 : ℝ) ^ n * (L : ℝ) + (backOffset w : ℝ) < (2 : ℝ) ^ s * (y : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left hy_gt (show (0 : ℝ) < (2 : ℝ) ^ s by positivity)
      have h2 : (2 : ℝ) ^ s * ((3 : ℝ) ^ n / (2 : ℝ) ^ s * (L : ℝ) + B) =
          (3 : ℝ) ^ n * (L : ℝ) + (2 : ℝ) ^ s * B := by
        have hne : (2 : ℝ) ^ s ≠ 0 := by positivity
        field_simp
      linarith
    have h2sy_gt_nat : 3 ^ n * L + backOffset w < 2 ^ s * y := by exact_mod_cast h2sy_gt
    have hy_le : (y : ℝ) ≤ (3 : ℝ) ^ n / (2 : ℝ) ^ s * ((L + H : ℕ) : ℝ) := by
      dsimp only [yHi] at hy_hi
      have h1 : (y : ℝ) ≤ (Nat.floor ((3 : ℝ) ^ n / (2 : ℝ) ^ s * ((L + H : ℕ) : ℝ)) : ℝ) := by
        exact_mod_cast hy_hi
      exact h1.trans (Nat.floor_le (by positivity))
    have h2sy_le : (2 : ℝ) ^ s * (y : ℝ) ≤ (3 : ℝ) ^ n * ((L + H : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hy_le (show (0 : ℝ) ≤ (2 : ℝ) ^ s by positivity)
      have h2 : (2 : ℝ) ^ s * ((3 : ℝ) ^ n / (2 : ℝ) ^ s * ((L + H : ℕ) : ℝ)) =
          (3 : ℝ) ^ n * ((L + H : ℕ) : ℝ) := by
        have hne : (2 : ℝ) ^ s ≠ 0 := by positivity
        field_simp
      linarith
    have h2sy_le_nat : 2 ^ s * y ≤ 3 ^ n * (L + H) := by exact_mod_cast h2sy_le
    -- 2. Divisibility `3^n ∣ 2^s * y - backOffset w` and congruence `x ≡ r (mod 3^K)`
    have hcongr_nk : (((2 ^ s * y - backOffset w : ℕ) : ZMod (3 ^ (n + K)))) =
        (3 : ZMod (3 ^ (n + K))) ^ n * (r.val : ZMod (3 ^ (n + K))) := by
      have h2mul := two_pow_mul_backPoint (n + K) w
      rw [hwsum] at h2mul
      have h2bp := congrArg (fun z => (2 : ZMod (3 ^ (n + K))) ^ s * z) hbp
      rw [h2mul, mul_sub] at h2bp
      have h2inv : (2 : ZMod (3 ^ (n + K))) ^ s * ((2 : ZMod (3 ^ (n + K)))⁻¹) ^ s = 1 := by
        rw [← mul_pow, ZMod.mul_inv_of_unit _ (isUnit_two_zmod_three_pow _), one_pow]
      have hterm : (2 : ZMod (3 ^ (n + K))) ^ s *
          ((3 : ZMod (3 ^ (n + K))) ^ n * ((2 : ZMod (3 ^ (n + K)))⁻¹) ^ s * (r.val : ZMod (3 ^ (n + K)))) =
          (3 : ZMod (3 ^ (n + K))) ^ n * (r.val : ZMod (3 ^ (n + K))) := by
        linear_combination (3 : ZMod (3 ^ (n + K))) ^ n * (r.val : ZMod (3 ^ (n + K))) * h2inv
      rw [hterm] at h2bp
      have hcast_sub : ((2 ^ s * y - backOffset w : ℕ) : ZMod (3 ^ (n + K))) =
          ((2 ^ s * y : ℕ) : ZMod (3 ^ (n + K))) - (backOffset w : ZMod (3 ^ (n + K))) :=
        Nat.cast_sub (by omega)
      rw [hcast_sub, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h2bp]; ring
    have hdvd_3n : 3 ^ n ∣ 2 ^ s * y - backOffset w := by
      have hproj := congrArg (coarseProjLe (by omega : n ≤ n + K)) hcongr_nk
      rw [map_natCast, map_mul, map_pow, map_ofNat,
        show (3 : ZMod (3 ^ n)) ^ n = 0 by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3 ^ n),
        zero_mul, ZMod.natCast_eq_zero_iff] at hproj
      exact hproj
    have hexact : 3 ^ n * startX s y w + backOffset w = 2 ^ s * y := by
      dsimp only [startX]
      rw [Nat.mul_div_cancel' hdvd_3n]; omega
    have hx_gt_L : L < startX s y w := by
      have : 3 ^ n * L < 3 ^ n * startX s y w := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hx_le_LH : startX s y w ≤ L + H := by
      have : 3 ^ n * startX s y w ≤ 3 ^ n * (L + H) := by omega
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    have hx_odd : startX s y w % 2 = 1 := by
      have hbo_odd : backOffset w % 2 = 1 := backOffset_odd (by
        intro hnil; rw [hnil] at hwlen; simp at hwlen; omega) hwpos
      have hs_pos : 1 ≤ s := by omega
      have h2even : 2 ^ s * y % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) y)
      have h3odd : 3 ^ n % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
      have hmul_odd : (3 ^ n * startX s y w) % 2 = 1 := by
        have hmod := congrArg (· % 2) hexact
        rw [Nat.add_mod, hbo_odd, h2even] at hmod
        omega
      rw [Nat.mul_mod, h3odd, one_mul, Nat.mod_mod] at hmul_odd
      exact hmul_odd
    have hx_modK : ((startX s y w : ℕ) : ZMod (3 ^ K)) = r := by
      have h1 : ((3 ^ n * startX s y w : ℕ) : ZMod (3 ^ (n + K))) =
          ((3 ^ n * r.val : ℕ) : ZMod (3 ^ (n + K))) := by
        rw [show 3 ^ n * startX s y w = 2 ^ s * y - backOffset w by omega, hcongr_nk]
        push_cast; rfl
      rw [ZMod.natCast_eq_natCast_iff] at h1
      have hmodeq : startX s y w ≡ r.val [MOD 3 ^ K] := by
        rw [Nat.ModEq] at h1 ⊢
        rw [pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
        exact Nat.eq_of_mul_eq_mul_left (show 0 < 3 ^ n by positivity) h1
      rw [← ZMod.natCast_zmod_val r, ZMod.natCast_eq_natCast_iff]
      exact hmodeq
    have hy_pos : 1 ≤ y := by omega
    have hiter := collatz_iter_of_wordShell_backward hws (by omega) hy_pos hexact
    exact ⟨hexact, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hx_gt_L, hx_le_LH⟩, hx_odd⟩, hx_modK, hiter⟩
  -- Build the index set `I_grp` of triples `(s, y, t)` with `s ∈ S_clocks`, `y ∈ Y_set s`, `t < m_cnt s y`
  let I_grp : Finset (ℕ × ℕ × ℕ) :=
    S_clocks.biUnion fun s => (Y_set s).biUnion fun y => (Finset.range (m_cnt s y)).image fun t => (s, y, t)
  let mkGroup (idx : ℕ × ℕ × ℕ) : Finset ℕ :=
    if hlt : idx.2.2 < m_cnt idx.1 idx.2.1 then
      (Finset.univ : Finset (ZMod (3 ^ K))).image (fun r => startX idx.1 idx.2.1 (pickWord idx.1 idx.2.1 r idx.2.2 hlt))
    else ∅
  -- Prove `mkGroup` is injective on `I_grp`, pairwise disjoint, and has all required properties!
  have hmkGroup_spec : ∀ idx ∈ I_grp,
      mkGroup idx ⊆ (Finset.Ioc L (L + H)).filter (fun x => x % 2 = 1) ∧
      (mkGroup idx).card = 3 ^ K ∧
      (∀ r : ZMod (3 ^ K), ∃! x ∈ mkGroup idx, (x : ZMod (3 ^ K)) = r) ∧
      (9 * n ≤ 5 * idx.1 ∧ idx.1 ≤ 3 * n ∧ 1 ≤ idx.2.1 ∧ idx.2.1 % 2 = 1 ∧
        ∀ x ∈ mkGroup idx, Collatz.iter (idx.1 + n) x = idx.2.1) := by
    intro idx hidx
    rcases Finset.mem_biUnion.mp hidx with ⟨s, hs, hidx'⟩
    rcases Finset.mem_biUnion.mp hidx' with ⟨y, hy, hidx''⟩
    rcases Finset.mem_image.mp hidx'' with ⟨t, ht_rng, rfl⟩
    have ht : t < m_cnt s y := Finset.mem_range.mp ht_rng
    have hmk : mkGroup (s, y, t) =
        (Finset.univ : Finset (ZMod (3 ^ K))).image (fun r => startX s y (pickWord s y r t ht)) := by
      dsimp only [mkGroup]; simp only [ht, ↓reduceDIte]
    rw [hmk]
    have hinj_r : Set.InjOn (fun r : ZMod (3 ^ K) => startX s y (pickWord s y r t ht))
        ((Finset.univ : Finset (ZMod (3 ^ K))) : Set (ZMod (3 ^ K))) := by
      intro r₁ _ r₂ _ heq
      dsimp only at heq
      have h1 := (hstartX_props s hs y hy r₁ _ (hpick_mem s y r₁ t ht)).2.2.1
      have h2 := (hstartX_props s hs y hy r₂ _ (hpick_mem s y r₂ t ht)).2.2.1
      rw [← h1, ← h2, heq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      exact (hstartX_props s hs y hy r _ (hpick_mem s y r t ht)).2.1
    · rw [Finset.card_image_of_injOn hinj_r, Finset.card_univ, ZMod.card]
    · intro r
      refine ⟨startX s y (pickWord s y r t ht),
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ r),
          (hstartX_props s hs y hy r _ (hpick_mem s y r t ht)).2.2.1⟩, ?_⟩
      rintro x ⟨hx, hxr⟩
      rcases Finset.mem_image.mp hx with ⟨r', _, rfl⟩
      have hr'eq : r' = r := by
        rw [← (hstartX_props s hs y hy r' _ (hpick_mem s y r' t ht)).2.2.1, hxr]
      subst hr'eq; rfl
    · rcases Finset.mem_filter.mp hs with ⟨hs_rng, hs9⟩
      rcases Finset.mem_filter.mp hy with ⟨_, hyodd⟩
      dsimp only
      refine ⟨hs9, Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_rng), by omega, hyodd, ?_⟩
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      exact (hstartX_props s hs y hy r _ (hpick_mem s y r t ht)).2.2.2
  have hmkGroup_disj : (I_grp : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint mkGroup := by
    intro idx₁ hidx₁ idx₂ hidx₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_biUnion.mp hidx₁ with ⟨s₁, hs₁, h1'⟩
    rcases Finset.mem_biUnion.mp h1' with ⟨y₁, hy₁, h1''⟩
    rcases Finset.mem_image.mp h1'' with ⟨t₁, ht₁_rng, rfl⟩
    rcases Finset.mem_biUnion.mp hidx₂ with ⟨s₂, hs₂, h2'⟩
    rcases Finset.mem_biUnion.mp h2' with ⟨y₂, hy₂, h2''⟩
    rcases Finset.mem_image.mp h2'' with ⟨t₂, ht₂_rng, rfl⟩
    have ht₁ : t₁ < m_cnt s₁ y₁ := Finset.mem_range.mp ht₁_rng
    have ht₂ : t₂ < m_cnt s₂ y₂ := Finset.mem_range.mp ht₂_rng
    dsimp only [mkGroup] at hx₁ hx₂
    simp only [ht₁, ht₂, ↓reduceDIte] at hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨r₁, _, hx₁_eq⟩
    rcases Finset.mem_image.mp hx₂ with ⟨r₂, _, hx₂_eq⟩
    have hp₁ := hstartX_props s₁ hs₁ y₁ hy₁ r₁ _ (hpick_mem s₁ y₁ r₁ t₁ ht₁)
    have hp₂ := hstartX_props s₂ hs₂ y₂ hy₂ r₂ _ (hpick_mem s₂ y₂ r₂ t₂ ht₂)
    have hw₁_sh : pickWord s₁ y₁ r₁ t₁ ht₁ ∈ wordShell n s₁ := (Finset.mem_filter.mp (hpick_mem s₁ y₁ r₁ t₁ ht₁)).1
    have hw₂_sh : pickWord s₂ y₂ r₂ t₂ ht₂ ∈ wordShell n s₂ := (Finset.mem_filter.mp (hpick_mem s₂ y₂ r₂ t₂ ht₂)).1
    have hy₁_odd : y₁ % 2 = 1 := (Finset.mem_filter.mp hy₁).2
    have hy₂_odd : y₂ % 2 = 1 := (Finset.mem_filter.mp hy₂).2
    have heq₁ : 3 ^ n * x + backOffset (pickWord s₁ y₁ r₁ t₁ ht₁) = 2 ^ s₁ * y₁ := by rw [← hx₁_eq]; exact hp₁.1
    have heq₂ : 3 ^ n * x + backOffset (pickWord s₂ y₂ r₂ t₂ ht₂) = 2 ^ s₂ * y₂ := by rw [← hx₂_eq]; exact hp₂.1
    obtain ⟨hw_eq, hs_eq, hy_eq⟩ := wordShell_backward_unique n s₁ s₂ x y₁ y₂ _ _ hw₁_sh hw₂_sh hy₁_odd hy₂_odd heq₁ heq₂
    subst hs_eq; subst hy_eq
    have hr_eq : r₁ = r₂ := by rw [← hp₁.2.2.1, ← hp₂.2.2.1, hx₁_eq, hx₂_eq]
    subst hr_eq
    have ht_eq : t₁ = t₂ := hpick_inj s₁ y₁ r₁ t₁ ht₁ t₂ ht₂ hw_eq
    exact hne (by rw [ht_eq])
  let groups : Finset (Finset ℕ) := I_grp.image mkGroup
  refine ⟨groups, ?_, ?_, ?_, ?_⟩
  · intro G hG
    rcases Finset.mem_image.mp hG with ⟨idx, hidx, rfl⟩
    exact (hmkGroup_spec idx hidx).1
  · intro G₁ hG₁ G₂ hG₂ hne
    rcases Finset.mem_image.mp hG₁ with ⟨idx₁, hidx₁, rfl⟩
    rcases Finset.mem_image.mp hG₂ with ⟨idx₂, hidx₂, rfl⟩
    exact hmkGroup_disj hidx₁ hidx₂ (fun h => hne (congrArg mkGroup h))
  · intro G hG
    rcases Finset.mem_image.mp hG with ⟨idx, hidx, rfl⟩
    rcases hmkGroup_spec idx hidx with ⟨_, hcard, hres, hs9, hs3, hy1, hyodd, hiter⟩
    exact ⟨hcard, hres, idx.1, idx.2.1, hs9, hs3, hy1, hyodd, hiter⟩
  · -- Lower-bound `(groups.biUnion id).card` and hence upper-bound the uncovered odd count!
    have hbiU_eq : groups.biUnion id = I_grp.biUnion mkGroup := by
      dsimp only [groups]; ext x; simp
    have hcov_card : (groups.biUnion id).card = ∑ s ∈ S_clocks, ∑ y ∈ Y_set s, 3 ^ K * m_cnt s y := by
      rw [hbiU_eq, Finset.card_biUnion hmkGroup_disj]
      have hcongr : ∑ idx ∈ I_grp, (mkGroup idx).card = ∑ _idx ∈ I_grp, 3 ^ K :=
        Finset.sum_congr rfl fun idx hidx => (hmkGroup_spec idx hidx).2.1
      rw [hcongr]
      dsimp only [I_grp]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_image (fun _ _ _ _ heq => by cases heq; rfl),
            Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
        · intro y₁ _ y₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro idx h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
          cases heq; exact hne rfl
      · intro s₁ _ s₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro idx h1 h2
        rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
        rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
        rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
        rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
        cases heq; exact hne rfl
    -- Lower-bound `3^K * m_cnt s y ≥ (2^s / 3^n) * g s (y : ZMod (3^p))` via Lemma A3
    have hmcnt_lb : ∀ s ∈ S_clocks, ∀ y ∈ Y_set s,
        ((2 : ℝ) ^ s / (3 : ℝ) ^ n) * g s (y : ZMod (3 ^ p)) ≤ (3 : ℝ) ^ K * (m_cnt s y : ℝ) := by
      intro s _ y _
      have hm_le : ∀ r : ZMod (3 ^ K),
          ((2 : ℝ) ^ s / (3 : ℝ) ^ (n + K)) * g s (y : ZMod (3 ^ p)) ≤ ((W_cell s y r).card : ℝ) := by
        intro r
        set z_r : ZMod (3 ^ (n + K)) :=
          (y : ZMod (3 ^ (n + K))) -
            (3 : ZMod (3 ^ (n + K))) ^ n * ((2 : ZMod (3 ^ (n + K)))⁻¹) ^ s * (r.val : ZMod (3 ^ (n + K)))
        have hproj : coarseProjLe (by omega : p ≤ n + K) z_r = (y : ZMod (3 ^ p)) := by
          dsimp only [z_r]
          rw [map_sub, map_natCast, map_mul, map_mul, map_pow, map_ofNat]
          have h3n0 : (3 : ZMod (3 ^ p)) ^ n = 0 := by
            have hdvd : 3 ^ p ∣ 3 ^ n := Nat.pow_dvd_pow 3 hp_le_n
            simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff (3 ^ n) (3 ^ p)).mpr hdvd
          rw [h3n0, zero_mul, zero_mul, sub_zero]
        have hpt := hg_pt s z_r
        have hcp : coarseProjLe (by
            have : h ≤ h ^ 2 := Nat.le_self_pow (by decide) h
            omega : 101 * h ≤ 101 * h ^ 2 + K) z_r = (y : ZMod (3 ^ p)) := hproj
        rw [hcp] at hpt
        have hmul := mul_le_mul_of_nonneg_left hpt (show (0 : ℝ) ≤ (2 : ℝ) ^ s / (3 : ℝ) ^ (n + K) by positivity)
        refine hmul.trans_eq ?_
        have h2c : (2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s = 1 := by rw [← mul_pow]; norm_num
        have h3ne : (3 : ℝ) ^ (n + K) ≠ 0 := by positivity
        calc ((2 : ℝ) ^ s / (3 : ℝ) ^ (n + K)) *
              ((3 : ℝ) ^ (n + K) * (1 / 2 : ℝ) ^ s * ((W_cell s y r).card : ℝ))
            = ((3 : ℝ) ^ (n + K) / (3 : ℝ) ^ (n + K)) * ((2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s) *
                ((W_cell s y r).card : ℝ) := by ring
          _ = ((W_cell s y r).card : ℝ) := by rw [div_self h3ne, h2c, one_mul, one_mul]
      obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun r : ZMod (3 ^ K) => (W_cell s y r).card)
      have hmr0 : m_cnt s y = (W_cell s y r₀).card := hr₀
      rw [hmr0]
      have h1 := mul_le_mul_of_nonneg_left (hm_le r₀) (show (0 : ℝ) ≤ (3 : ℝ) ^ K by positivity)
      refine h1.trans_eq' ?_
      rw [pow_add]
      have h3ne : (3 : ℝ) ^ K ≠ 0 := by positivity
      field_simp
    -- Lower-bound the covered count in `ℝ` using `odd_interval_zmod_sum_ge`
    have hcov_real :
        ((H : ℝ) / 2) * (1 - C_m / (n : ℝ) ^ A) - ((8 / 3 : ℝ) ^ n * (B + (3 : ℝ) ^ p + 2)) ≤
        ((groups.biUnion id).card : ℝ) := by
      have hstep1 :
          ∑ s ∈ S_clocks, ((2 : ℝ) ^ s / (3 : ℝ) ^ n) * ∑ y ∈ Y_set s, g s (y : ZMod (3 ^ p)) ≤
          ((groups.biUnion id).card : ℝ) := by
        rw [hcov_card]; push_cast
        refine Finset.sum_le_sum fun s hs => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun y hy => hmcnt_lb s hs y hy
      -- Lower-bound `|Y_set s|` for every `s ∈ S_clocks`
      have hY_card : ∀ s ∈ S_clocks,
          ((3 : ℝ) ^ n / (2 : ℝ) ^ s) * ((H : ℝ) / 2) - B - 2 ≤ ((Y_set s).card : ℝ) := by
        intro s _
        have hcard_ge : ∀ a b : ℕ, ((b : ℝ) - (a : ℝ)) / 2 ≤
            (((Finset.Icc a b).filter (fun y => y % 2 = 1)).card : ℝ) := by
          intro a b
          by_cases hab : a ≤ b
          · set a₀ := if a % 2 = 1 then a else a + 1
            by_cases ha0b : a₀ ≤ b
            · set m := (b - a₀) / 2 + 1
              have hS_eq : (Finset.Icc a b).filter (fun y => y % 2 = 1) =
                  (Finset.range m).image (fun j => a₀ + 2 * j) := by
                ext y
                simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
                constructor
                · rintro ⟨⟨hya, hyb⟩, hyodd⟩
                  have ha0y : a₀ ≤ y := by dsimp only [a₀]; split_ifs <;> omega
                  have ha0odd : a₀ % 2 = 1 := by dsimp only [a₀]; split_ifs <;> omega
                  exact ⟨(y - a₀) / 2, by dsimp only [m]; omega, by omega⟩
                · rintro ⟨j, hj, rfl⟩
                  dsimp only [m] at hj
                  exact ⟨⟨by dsimp only [a₀]; split_ifs <;> omega, by omega⟩, by dsimp only [a₀]; split_ifs <;> omega⟩
              have hinj : Set.InjOn (fun j => a₀ + 2 * j) (Finset.range m : Set ℕ) := fun _ _ _ _ heq => by
                dsimp only at heq; omega
              rw [hS_eq, Finset.card_image_of_injOn hinj, Finset.card_range]
              have hm_nat : b - a ≤ 2 * m := by dsimp only [m, a₀]; split_ifs <;> omega
              have hm_real : (b : ℝ) - (a : ℝ) ≤ 2 * (m : ℝ) := by
                have h1 : b ≤ a + 2 * m := by omega
                have h2 : (b : ℝ) ≤ (a : ℝ) + 2 * (m : ℝ) := by exact_mod_cast h1
                linarith
              linarith
            · have hdiff : b - a ≤ 0 := by dsimp only [a₀] at ha0b; split_ifs at ha0b <;> omega
              have hba : (b : ℝ) - (a : ℝ) ≤ 0 := by
                have : b ≤ a := by omega
                have : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast this
                linarith
              linarith [Nat.cast_nonneg (α := ℝ) ((Finset.Icc a b).filter (fun y => y % 2 = 1)).card]
          · have hba : (b : ℝ) - (a : ℝ) ≤ 0 := by
              have : b ≤ a := by omega
              have : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast this
              linarith
            linarith [Nat.cast_nonneg (α := ℝ) ((Finset.Icc a b).filter (fun y => y % 2 = 1)).card]
        have h1 := hcard_ge (yLo s) (yHi s)
        have hlo_le : (yLo s : ℝ) ≤ (3 : ℝ) ^ n / (2 : ℝ) ^ s * (L : ℝ) + B + 1 := by
          dsimp only [yLo]; push_cast
          linarith [Nat.floor_le (show 0 ≤ (3 : ℝ) ^ n / (2 : ℝ) ^ s * (L : ℝ) + B by positivity)]
        have hhi_ge : (3 : ℝ) ^ n / (2 : ℝ) ^ s * ((L + H : ℕ) : ℝ) - 1 ≤ (yHi s : ℝ) := by
          dsimp only [yHi]
          linarith [Nat.lt_floor_add_one ((3 : ℝ) ^ n / (2 : ℝ) ^ s * ((L + H : ℕ) : ℝ))]
        have hLH : ((L + H : ℕ) : ℝ) = (L : ℝ) + (H : ℝ) := by push_cast; rfl
        rw [hLH] at hhi_ge
        have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
        linarith
      have hstep2 :
          ∑ s ∈ S_clocks, ((H : ℝ) / 2 - ((8 / 3 : ℝ) ^ n * (B + (3 : ℝ) ^ p + 2))) * haarMean p (g s) ≤
          ∑ s ∈ S_clocks, ((2 : ℝ) ^ s / (3 : ℝ) ^ n) * ∑ y ∈ Y_set s, g s (y : ZMod (3 ^ p)) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hs3 : s ≤ 3 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
        have hodd := odd_interval_zmod_sum_ge p (yLo s) (yHi s) (hg_nn s)
        have hY := hY_card s hs
        have hge1 : (((3 : ℝ) ^ n / (2 : ℝ) ^ s) * ((H : ℝ) / 2) - (B + (3 : ℝ) ^ p + 2)) * haarMean p (g s) ≤
            ∑ y ∈ Y_set s, g s (y : ZMod (3 ^ p)) := by
          exact (mul_le_mul_of_nonneg_right (by linarith) (haarMean_nonneg (hg_nn s))).trans hodd
        have hmul := mul_le_mul_of_nonneg_left hge1 (show (0 : ℝ) ≤ (2 : ℝ) ^ s / (3 : ℝ) ^ n by positivity)
        have hratio : (2 : ℝ) ^ s / (3 : ℝ) ^ n ≤ (8 / 3 : ℝ) ^ n := by
          have h2s : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (3 * n) := pow_le_pow_right₀ (by norm_num) hs3
          calc (2 : ℝ) ^ s / (3 : ℝ) ^ n ≤ (2 : ℝ) ^ (3 * n) / (3 : ℝ) ^ n :=
                div_le_div_of_nonneg_right h2s (by positivity)
            _ = (8 / 3 : ℝ) ^ n := by rw [pow_mul, div_pow]; norm_num
        have hcancel : ((2 : ℝ) ^ s / (3 : ℝ) ^ n) * ((3 : ℝ) ^ n / (2 : ℝ) ^ s) = 1 := by
          have h2ne : (2 : ℝ) ^ s ≠ 0 := by positivity
          have h3ne : (3 : ℝ) ^ n ≠ 0 := by positivity
          field_simp
        have hcoeff : (H : ℝ) / 2 - (8 / 3 : ℝ) ^ n * (B + (3 : ℝ) ^ p + 2) ≤
            ((2 : ℝ) ^ s / (3 : ℝ) ^ n) * (((3 : ℝ) ^ n / (2 : ℝ) ^ s) * ((H : ℝ) / 2) - (B + (3 : ℝ) ^ p + 2)) := by
          have hrew : ((2 : ℝ) ^ s / (3 : ℝ) ^ n) * (((3 : ℝ) ^ n / (2 : ℝ) ^ s) * ((H : ℝ) / 2) - (B + (3 : ℝ) ^ p + 2)) =
              (H : ℝ) / 2 - ((2 : ℝ) ^ s / (3 : ℝ) ^ n) * (B + (3 : ℝ) ^ p + 2) := by
            rw [mul_sub, ← mul_assoc, hcancel, one_mul]
          rw [hrew]
          have hB32 : 0 ≤ B + (3 : ℝ) ^ p + 2 := by dsimp only [B]; positivity
          have hmul_r := mul_le_mul_of_nonneg_right hratio hB32
          linarith only [hmul_r]
        rw [← mul_assoc] at hmul
        exact (mul_le_mul_of_nonneg_right hcoeff (haarMean_nonneg (hg_nn s))).trans hmul
      have hS_sum : ∑ s ∈ S_clocks, haarMean p (g s) = ∑ s ∈ Finset.range (3 * n + 1), haarMean p (g s) := by
        dsimp only [S_clocks]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs3 : s ≤ 3 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        by_cases h9 : 9 * n ≤ 5 * s
        · simp only [h9, ↓reduceIte]
        · simp only [h9, ↓reduceIte]
          have hg0 : g s = fun _ => 0 := funext fun z => hg_supp s z (fun ⟨h9', _⟩ => h9 h9')
          rw [hg0]; unfold haarMean; simp
      rw [← Finset.mul_sum, hS_sum] at hstep2
      have hsub_le : ((H : ℝ) / 2) * (1 - C_m / (n : ℝ) ^ A) - ((8 / 3 : ℝ) ^ n * (B + (3 : ℝ) ^ p + 2)) ≤
          ((H : ℝ) / 2 - (8 / 3 : ℝ) ^ n * (B + (3 : ℝ) ^ p + 2)) *
            ∑ s ∈ Finset.range (3 * n + 1), haarMean p (g s) := by
        have h1 : ((H : ℝ) / 2) * (1 - C_m / (n : ℝ) ^ A) ≤
            ((H : ℝ) / 2) * ∑ s ∈ Finset.range (3 * n + 1), haarMean p (g s) :=
          mul_le_mul_of_nonneg_left hg_mass (by positivity)
        have h2 : ((8 / 3 : ℝ) ^ n * (B + (3 : ℝ) ^ p + 2)) *
              ∑ s ∈ Finset.range (3 * n + 1), haarMean p (g s) ≤
            (8 / 3 : ℝ) ^ n * (B + (3 : ℝ) ^ p + 2) := by
          have := mul_le_mul_of_nonneg_left hg_sum_le1 (show 0 ≤ (8 / 3 : ℝ) ^ n * (B + (3 : ℝ) ^ p + 2) by dsimp only [B]; positivity)
          linarith
        linarith
      exact hsub_le.trans (hstep2.trans hstep1)
    -- Total odd integers in `(L, L + H]` is at most `H / 2 + 1`
    have htotal_odd : (((Finset.Ioc L (L + H)).filter (fun x => x % 2 = 1)).card : ℝ) ≤ (H : ℝ) / 2 + 1 := by
      have hcard_le : 2 * ((Finset.Ioc L (L + H)).filter (fun x => x % 2 = 1)).card ≤ H + 1 := by
        set S := (Finset.Ioc L (L + H)).filter (fun x => x % 2 = 1)
        have hsub_disj : Disjoint S (S.image (· + 1)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
          have h1 := (Finset.mem_filter.mp hx1).2
          have h2 := (Finset.mem_filter.mp hy).2
          omega
        have hsub_ioc : S ∪ S.image (· + 1) ⊆ Finset.Ioc L (L + H + 1) := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1 with ⟨h1, h2⟩
            exact Finset.mem_Ioc.mpr ⟨h1, by omega⟩
          · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
            rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1 with ⟨h1, h2⟩
            exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        have hcard_u := Finset.card_le_card hsub_ioc
        rw [Finset.card_union_of_disjoint hsub_disj,
          Finset.card_image_of_injective _ (fun _ _ h => by omega), Nat.card_Ioc] at hcard_u
        omega
      have hreal : 2 * (((Finset.Ioc L (L + H)).filter (fun x => x % 2 = 1)).card : ℝ) ≤ (H : ℝ) + 1 := by
        exact_mod_cast hcard_le
      linarith
    -- Uncovered odd count = total odd - covered (since `groups.biUnion id ⊆ S_total`)
    have hsub_tot : groups.biUnion id ⊆ (Finset.Ioc L (L + H)).filter (fun x => x % 2 = 1) := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨G, hG, hxG⟩
      rcases Finset.mem_image.mp hG with ⟨idx, hidx, rfl⟩
      exact (hmkGroup_spec idx hidx).1 hxG
    have hsdiff_card :
        ((((Finset.Ioc L (L + H)).filter (fun x => x % 2 = 1) \ groups.biUnion id).card : ℝ)) =
        (((Finset.Ioc L (L + H)).filter (fun x => x % 2 = 1)).card : ℝ) - ((groups.biUnion id).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub_tot, Nat.cast_sub (Finset.card_le_card hsub_tot)]
    rw [hsdiff_card]
    -- Bound the error terms by `C_tot * H / (log H)^A`
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
    have hinv_nA : 1 / (n : ℝ) ^ A ≤ (40 : ℝ) ^ A / (Real.log (H : ℝ)) ^ A := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hpow := pow_le_pow_left₀ hlogH_pos.le hlogH_le_40n A
      rwa [mul_pow] at hpow
    have hhalf_n : (1 / 2 : ℝ) ^ n ≤ C_A / (n : ℝ) ^ A := by
      have h1 := hCA_bound (n : ℝ) hn_ge1
      rwa [one_mul, Real.rpow_natCast] at h1
    have hB_le : B ≤ C_D * (2 : ℝ) ^ n := by
      have h1 := hCD_bound (n : ℝ) hn_ge1
      rw [one_mul, Real.rpow_natCast, le_div_iff₀ (by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (2 : ℝ) ^ n by positivity)
      have hcancel : (1 / 2 : ℝ) ^ n * (n : ℝ) ^ D * (2 : ℝ) ^ n = B := by
        dsimp only [B]
        calc (1 / 2 : ℝ) ^ n * (n : ℝ) ^ D * (2 : ℝ) ^ n
            = ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) * (n : ℝ) ^ D := by ring
          _ = (n : ℝ) ^ D := by rw [← mul_pow]; norm_num
      linarith
    have h3p_le : (3 : ℝ) ^ p ≤ (2 : ℝ) ^ n := by
      have h2p_le_n : 2 * p ≤ n := by
        dsimp only [p, n]
        have h2h : 2 * h ≤ h ^ 2 := by nlinarith only [hh2]
        omega
      calc (3 : ℝ) ^ p ≤ (4 : ℝ) ^ p := pow_le_pow_left₀ (by norm_num) (by norm_num) p
        _ = (2 : ℝ) ^ (2 * p) := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) h2p_le_n
    have h2_le : (2 : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
    have h83_le : (8 / 3 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n) := by
      calc (8 / 3 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
        _ = (2 : ℝ) ^ (2 * n) := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    have h2_3n_le : (2 : ℝ) ^ (3 * n) ≤ (H : ℝ) * (1 / 2 : ℝ) ^ n := by
      have hmul : (2 : ℝ) ^ (3 * n) * (2 : ℝ) ^ n ≤ (H : ℝ) := by
        rw [← pow_add]
        exact (pow_le_pow_right₀ (by norm_num) (by omega : 3 * n + n ≤ 10 * n)).trans h2pow_10n_le_H
      have h1 := mul_le_mul_of_nonneg_right hmul (show 0 ≤ (1 / 2 : ℝ) ^ n by positivity)
      have hc : (2 : ℝ) ^ (3 * n) * (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (3 * n) := by
        rw [mul_assoc, ← mul_pow]; norm_num
      linarith
    have h1_le_H : (1 : ℝ) ≤ (H : ℝ) * (1 / 2 : ℝ) ^ n := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * n) := one_le_pow₀ (by norm_num)
      exact h1.trans h2_3n_le
    have herr_poly : (8 / 3 : ℝ) ^ n * (B + (3 : ℝ) ^ p + 2) ≤ (C_D + 3) * (H : ℝ) * (1 / 2 : ℝ) ^ n := by
      calc (8 / 3 : ℝ) ^ n * (B + (3 : ℝ) ^ p + 2)
          ≤ (2 : ℝ) ^ (2 * n) * ((C_D + 3) * (2 : ℝ) ^ n) :=
            mul_le_mul h83_le (by linarith) (by dsimp only [B]; positivity) (by positivity)
        _ = (C_D + 3) * (2 : ℝ) ^ (3 * n) := by
            rw [show 3 * n = 2 * n + n by omega, pow_add]; ring
        _ ≤ (C_D + 3) * ((H : ℝ) * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left h2_3n_le (by positivity)
        _ = (C_D + 3) * (H : ℝ) * (1 / 2 : ℝ) ^ n := by ring
    have huncov_le : 1 + ((H : ℝ) / 2) * (C_m / (n : ℝ) ^ A) + (8 / 3 : ℝ) ^ n * (B + (3 : ℝ) ^ p + 2) ≤
        C_tot * (H : ℝ) / (Real.log (H : ℝ)) ^ A := by
      have ht1 : 1 + (8 / 3 : ℝ) ^ n * (B + (3 : ℝ) ^ p + 2) ≤ (C_D + 5) * C_A * (H : ℝ) / (n : ℝ) ^ A := by
        calc 1 + (8 / 3 : ℝ) ^ n * (B + (3 : ℝ) ^ p + 2)
            ≤ (H : ℝ) * (1 / 2 : ℝ) ^ n + (C_D + 3) * (H : ℝ) * (1 / 2 : ℝ) ^ n := add_le_add h1_le_H herr_poly
          _ = (C_D + 4) * (H : ℝ) * (1 / 2 : ℝ) ^ n := by ring
          _ ≤ (C_D + 5) * (H : ℝ) * (1 / 2 : ℝ) ^ n := by
              have hnn : 0 ≤ (H : ℝ) * (1 / 2 : ℝ) ^ n := by positivity
              have h45 : C_D + 4 ≤ C_D + 5 := by linarith only []
              simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h45 hnn
          _ ≤ (C_D + 5) * (H : ℝ) * (C_A / (n : ℝ) ^ A) := mul_le_mul_of_nonneg_left hhalf_n (by positivity)
          _ = (C_D + 5) * C_A * (H : ℝ) / (n : ℝ) ^ A := by ring
      calc 1 + ((H : ℝ) / 2) * (C_m / (n : ℝ) ^ A) + (8 / 3 : ℝ) ^ n * (B + (3 : ℝ) ^ p + 2)
          ≤ ((H : ℝ) / 2) * (C_m / (n : ℝ) ^ A) + (C_D + 5) * C_A * (H : ℝ) / (n : ℝ) ^ A := by linarith only [ht1]
        _ = (C_m / 2 + (C_D + 5) * C_A) * (H : ℝ) * (1 / (n : ℝ) ^ A) := by ring
        _ ≤ (C_m / 2 + (C_D + 5) * C_A) * (H : ℝ) * ((40 : ℝ) ^ A / (Real.log (H : ℝ)) ^ A) :=
            mul_le_mul_of_nonneg_left hinv_nA (by positivity)
        _ = C_tot * (H : ℝ) / (Real.log (H : ℝ)) ^ A := by dsimp only [C_tot]; ring
    linarith only [htotal_odd, hcov_real, huncov_le]

end TheoremBCoalescence

end Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence
