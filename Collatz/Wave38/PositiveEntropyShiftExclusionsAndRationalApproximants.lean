import Collatz.Statement
import Collatz.Wave31.DivergentSummabilityAndAffineDefects
import Collatz.Wave33.GlobalPotentialAndModNineEquivalences
import Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Wave 38B — Positive-Entropy Closed Shift-Invariant Exclusions, `{12, 21}^ℕ` Full-Entropy Push, Critical-Drift Arbitrary-Valuation Shift Exclusion, & Simultaneous Archimedean / `2`-Adic Rational-Cycle Escape + Bernstein–Ridout Product Barrier

This module formally verifies three pillars anchored directly to frozen `Collatz.iter`
(`Collatz/Statement.lean`), with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
ZERO custom axioms, ZERO warnings, and targeted imports only:

1. **Pillar 1 — Closed Shift-Invariant `000`/`111`-Free `{12, 21}^ℕ` Exclusion & Full-Entropy Push:**
   - `cantor_crt_residue_injective` & `cantor_forbidden_word_card_le`: exact injectivity of the
     `72^L` CRT residue map on `{0, 1}^{2L}` and exact upper bound `f_{2L} ≤ 3 * H^2`.
   - `noTripleRuns_word_count_eq_two_fib`: exact Fibonacci word count `|Y_n| = 2 * Nat.fib (n + 1)`
     for the `000`/`111`-free shift `Y`.
   - `no_nine_eighths_orbit_without_triple_runs`: closed, shift-invariant `000`/`111`-free
     subshift `X_{L₀}` containing ZERO rational codes, ZERO `9/8` integer orbits, and ZERO paired
     `{12, 21}^ℕ` Collatz orbits on frozen `Collatz.iter`, with true infinite-orbit prefix count
     `≥ r^m` for every `r < φ = (1 + √5)/2` (topological entropy `→ log₂ φ > 0.6942`).
   - `nine_eighths_active_push`: pushes `{12, 21}^ℕ` / `9/8` confinement strictly beyond Wave 33A's
     `0.857`-dim balanced-18-column exclusion to closed, shift-invariant exclusions with true
     infinite-orbit topological entropy arbitrarily close to `1` bit/symbol (including an explicit
     concrete `L₀ = 10` certificate achieving `> 0.992` bits/symbol via `199^{1000} > 2^{992} * 100^{1000}`).

2. **Pillar 2 — Near-Full Critical-Drift Entropy Arbitrary-Valuation Shift-Invariant Exclusion:**
   - `choose_ge_binEntropy_div` & `card_posCompositions_eq_choose`: elementary binomial-maximum
     entropy lower bound `C(s, r) ≥ 2^{s * H_2(r/s)} / (s + 1)` and exact stars-and-bars count.
   - `future_window_recon_card_le`: exact `3 * D^2` counting bound on length-`L` future valuation
     words of fixed sum `s` admitting a middle-state vector of height `≤ D < 2^L`.
   - `critical_drift_shift_invariant_exclusion`: closed, shift-invariant arbitrary-valuation
     family `CriticalShiftExclusion (31/20) L₀` unconditionally excluding ALL rational `2`-adic
     orbits and ALL positive odd Collatz orbits on frozen `Collatz.iter`, containing strictly
     expanding subshifts whose true infinite-orbit prefix count approaches the ENTIRE critical-drift
     entropy rate `H_2(1 / log₂ 3) ≈ 0.949956` bits per shortcut step, plus an unbounded-valuation
     strictly expanding witness.

3. **Pillar 3 — Simultaneous Archimedean + `2`-Adic Rational-Cycle Escape & Bernstein–Ridout Barrier:**
   - `negCycle_exact_infimum`: exact Archimedean infimum `B_L(x) + 2^L / 3^{k_L}` over all
     negative rational periodic points congruent to `x (mod 2^L)`, approached arbitrarily closely
     by `1`-padded periodic approximants.
   - `rational_periodic_approximant_escape_iff_no_divergence`: exact per-orbit and global
     equivalence between no divergent positive orbits on frozen `Collatz.iter` and simultaneous
     Archimedean escape of every `2`-adically converging sequence of negative rational periodic
     points, plus the exact dyadic coalescence lattice `Q(x) / Q(y) ∈ 2^ℤ`.
   - `bernstein_ridout_product_lower_bound_barrier`: exact canonical 6-form product lower bound
     `≥ 1` across `{∞, 2, 3}` (and `≥ 1/3` for `5x + 1`), extended to ALL linearly independent
     triples of pairs of linear forms, ruling out Subspace-Theorem power-saving along Bernstein
     truncations.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants

open Collatz
open Collatz.Theory
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave31.DivergentSummabilityAndAffineDefects
open Collatz.Wave33.GlobalPotentialAndModNineEquivalences
open Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity
open Filter Topology
open scoped BigOperators Classical

/-! ## Section 0: Shared Factorial-Language, Kőnig Extension, and Counting Infrastructure -/

section SharedSubshift

/-- A finite-word language `Lang` on alphabet `α` is factor-closed if every contiguous subword
of a legal word is legal. -/
def IsFactorClosed {α : Type*} (Lang : ∀ n : ℕ, (Fin n → α) → Prop) : Prop :=
  ∀ {n s m : ℕ} (hsm : s + m ≤ n) (u : Fin n → α),
    Lang n u → Lang m (fun i : Fin m => u ⟨s + i.val, by omega⟩)

/-- The infinite subshift determined by a language `Lang`: all infinite sequences every finite
prefix of which lies in `Lang`. -/
def SubshiftOf {α : Type*} (Lang : ∀ n : ℕ, (Fin n → α) → Prop) : Set (ℕ → α) :=
  { x | ∀ n : ℕ, Lang n (fun i : Fin n => x i.val) }

/-- True infinite-orbit length-`m` prefixes of `SubshiftOf Lang`. -/
noncomputable def ExtendiblePrefix {α : Type*} [Fintype α]
    (Lang : ∀ n : ℕ, (Fin n → α) → Prop) (m : ℕ) : Finset (Fin m → α) :=
  Finset.univ.filter (fun w => ∃ x ∈ SubshiftOf Lang, ∀ i : Fin m, x i.val = w i)

lemma subshiftOf_shift_invariant {α : Type*} {Lang : ∀ n : ℕ, (Fin n → α) → Prop}
    (hfc : IsFactorClosed Lang) {x : ℕ → α} (hx : x ∈ SubshiftOf Lang) :
    (fun i => x (i + 1)) ∈ SubshiftOf Lang := by
  intro n
  have h := hfc (n := 1 + n) (s := 1) (m := n) le_rfl (fun i : Fin (1 + n) => x i.val) (hx (1 + n))
  convert h using 1
  funext i
  simp [Nat.add_comm]

lemma subshiftOf_cylinder_closed {α : Type*} {Lang : ∀ n : ℕ, (Fin n → α) → Prop}
    {x : ℕ → α} (hx : x ∉ SubshiftOf Lang) :
    ∃ N : ℕ, ∀ y : ℕ → α, (∀ i < N, y i = x i) → y ∉ SubshiftOf Lang := by
  unfold SubshiftOf at hx
  simp only [Set.mem_ofPred_eq, not_forall] at hx
  obtain ⟨N, hN⟩ := hx
  refine ⟨N, fun y hy hsub => hN ?_⟩
  have heq : (fun i : Fin N => x i.val) = (fun i : Fin N => y i.val) := by
    funext i
    exact (hy i.val i.isLt).symm
  rw [heq]
  exact hsub N

/-- One-symbol right-extension of a finite word `p : Fin n → α`. -/
def snocWord {α : Type*} {n : ℕ} (p : Fin n → α) (a : α) : Fin (n + 1) → α :=
  fun i => if h : i.val < n then p ⟨i.val, h⟩ else a

lemma snocWord_cast {α : Type*} {n : ℕ} (p : Fin n → α) (a : α) (i : Fin n) :
    snocWord p a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = p i := by
  simp [snocWord, i.isLt]

lemma snocWord_last {α : Type*} {n : ℕ} (p : Fin n → α) (a : α) :
    snocWord p a ⟨n, Nat.lt_succ_self n⟩ = a := by
  simp [snocWord]

/-- Predicate that a length-`n` word extends to arbitrarily long words in `Lang`. -/
def ArbitrarilyExtendible {α : Type*} (Lang : ∀ k : ℕ, (Fin k → α) → Prop) {n : ℕ}
    (p : Fin n → α) : Prop :=
  ∀ k : ℕ, ∃ u : Fin (n + k) → α,
    Lang (n + k) u ∧ ∀ i : Fin n, u ⟨i.val, by omega⟩ = p i

private lemma exists_one_step_extendible {α : Type*} [Fintype α]
    {Lang : ∀ k : ℕ, (Fin k → α) → Prop} (hfc : IsFactorClosed Lang)
    {n : ℕ} {p : Fin n → α} (hp : ArbitrarilyExtendible Lang p) :
    ∃ a : α, ArbitrarilyExtendible Lang (snocWord p a) := by
  by_contra hnone
  push Not at hnone
  have hbad : ∀ a : α, ∃ k : ℕ, ∀ u : Fin (n + 1 + k) → α,
      Lang (n + 1 + k) u → ¬ (∀ i : Fin (n + 1), u ⟨i.val, by omega⟩ = snocWord p a i) := by
    intro a
    have ha := hnone a
    unfold ArbitrarilyExtendible at ha
    push Not at ha
    obtain ⟨k, hk⟩ := ha
    exact ⟨k, fun u hu hall => let ⟨i, hi⟩ := hk u hu; hi (hall i)⟩
  choose K hK using hbad
  let Kmax : ℕ := Finset.univ.sup K
  obtain ⟨u, huL, hup⟩ := hp (1 + Kmax)
  let a₀ : α := u ⟨n, by omega⟩
  have hKa₀ : K a₀ ≤ Kmax := Finset.le_sup (f := K) (Finset.mem_univ a₀)
  let u' : Fin (n + 1 + K a₀) → α := fun i => u ⟨i.val, by omega⟩
  have hu'L : Lang (n + 1 + K a₀) u' := by
    have h := hfc (n := n + (1 + Kmax)) (s := 0) (m := n + 1 + K a₀) (by omega) u huL
    convert h using 1
    funext i; simp [u']
  refine hK a₀ u' hu'L ?_
  intro i
  by_cases hi : i.val < n
  · simp only [u', snocWord, hi, ↓reduceDIte]
    exact hup ⟨i.val, hi⟩
  · have hieq : i.val = n := by omega
    simp only [u', snocWord, hi, ↓reduceDIte, a₀]
    congr 1
    exact Fin.ext hieq

/-- **Finite-Alphabet Kőnig Extension Lemma:** Any word `w` with arbitrarily long right extensions
in a factor-closed language `Lang` is the prefix of an infinite sequence in `SubshiftOf Lang`. -/
theorem konig_extendible_of_all_lengths {α : Type*} [Fintype α]
    {Lang : ∀ k : ℕ, (Fin k → α) → Prop} (hfc : IsFactorClosed Lang)
    {m : ℕ} {w : Fin m → α} (hw : ArbitrarilyExtendible Lang w) :
    ∃ x ∈ SubshiftOf Lang, ∀ i : Fin m, x i.val = w i := by
  let S : (t : ℕ) → { p : Fin (m + t) → α // ArbitrarilyExtendible Lang p } :=
    Nat.rec ⟨w, by simpa using hw⟩ fun t st =>
      let a := Classical.choose (exists_one_step_extendible hfc st.2)
      ⟨snocWord st.1 a, Classical.choose_spec (exists_one_step_extendible hfc st.2)⟩
  have hcompat : ∀ t (i : Fin (m + t)), (S (t + 1)).1 ⟨i.val, by omega⟩ = (S t).1 i := by
    intro t i
    exact snocWord_cast (S t).1 _ i
  have hcompat_le : ∀ {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (i : Fin (m + t₁)),
      (S t₂).1 ⟨i.val, by have := i.isLt; omega⟩ = (S t₁).1 i := by
    intro t₁ t₂ h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => intro i; rfl
    | succ d ih =>
      intro i
      have hi : i.val < m + t₁ := i.isLt
      have hst := hcompat (t₁ + d) ⟨i.val, by omega⟩
      have hih := ih (Nat.le_add_right t₁ d) i
      rw [← hih, ← hst]
      rfl
  let x : ℕ → α := fun j => (S (j + 1)).1 ⟨j, by omega⟩
  have hx_eq : ∀ t (i : Fin (m + t)), x i.val = (S t).1 i := by
    intro t i
    dsimp only [x]
    rcases le_total (i.val + 1) t with hle | hle
    · exact (hcompat_le hle ⟨i.val, by omega⟩).symm
    · exact hcompat_le hle i
  refine ⟨x, ?_, ?_⟩
  · intro n
    obtain ⟨u, huL, hup⟩ := (S n).2 0
    have hpref : Lang (m + n) (S n).1 := by
      have h := hfc (n := m + n + 0) (s := 0) (m := m + n) (by omega) u huL
      have heq : (fun i : Fin (m + n) => u ⟨0 + i.val, by omega⟩) = (S n).1 := by
        funext i; simpa using hup i
      rwa [heq] at h
    have hsub := hfc (n := m + n) (s := 0) (m := n) (by omega) (S n).1 hpref
    convert hsub using 1
    funext i
    simpa using hx_eq n ⟨i.val, by omega⟩
  · intro i
    exact hx_eq 0 i

/-- **Infinite-Orbit Prefix Growth Theorem:** If a factor-closed language `Lang` on a finite
nonempty alphabet `α` has finite-word growth `|Lang n| ≥ c * r^n` (`c > 0`, `r > 0`), then for
EVERY `m : ℕ`, the true infinite-orbit prefix set satisfies `|ExtendiblePrefix Lang m| ≥ r^m`. -/
theorem extendible_card_ge_of_lang_growth {α : Type*} [Fintype α] [Nonempty α]
    {Lang : ∀ k : ℕ, (Fin k → α) → Prop} (hfc : IsFactorClosed Lang)
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hgrowth : ∀ n : ℕ, c * r ^ n ≤ ((Finset.univ.filter (Lang n)).card : ℝ))
    (m : ℕ) :
    r ^ m ≤ ((ExtendiblePrefix Lang m).card : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : ∃ u : Fin 0 → α, ArbitrarilyExtendible Lang u := by
      refine ⟨Fin.elim0, fun k => ?_⟩
      have hpos : (0 : ℝ) < ((Finset.univ.filter (Lang k)).card : ℝ) :=
        lt_of_lt_of_le (mul_pos hc (pow_pos hr k)) (hgrowth k)
      have hne : (Finset.univ.filter (Lang k)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [hemp, Finset.card_empty] at hpos
        norm_num at hpos
      obtain ⟨u, hu⟩ := hne
      have huL : Lang k u := (Finset.mem_filter.mp hu).2
      refine ⟨fun i : Fin (0 + k) => u ⟨i.val, by omega⟩, ?_, fun i => Fin.elim0 i⟩
      have h := hfc (n := k) (s := 0) (m := 0 + k) (by omega) u huL
      convert h using 1
      funext i; simp
    obtain ⟨u0, hu0⟩ := h0
    obtain ⟨x, hx, _⟩ := konig_extendible_of_all_lengths hfc hu0
    have hmem : u0 ∈ ExtendiblePrefix Lang 0 := by
      simp only [ExtendiblePrefix, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, hx, fun i => Fin.elim0 i⟩
    have h1 : 1 ≤ (ExtendiblePrefix Lang 0).card := Finset.card_pos.mpr ⟨u0, hmem⟩
    have h1R : (1 : ℝ) ≤ ((ExtendiblePrefix Lang 0).card : ℝ) := by exact_mod_cast h1
    simpa using h1R
  · -- For each non-extendible length-m word w, find a finite cutoff k_w where extensions stop
    let Bad : Finset (Fin m → α) := Finset.univ.filter (fun w => w ∉ ExtendiblePrefix Lang m)
    have hbad_cut : ∀ w : Fin m → α, ∃ k : ℕ,
        w ∉ ExtendiblePrefix Lang m →
          ∀ u : Fin (m + k) → α, Lang (m + k) u → ¬ (∀ i : Fin m, u ⟨i.val, by omega⟩ = w i) := by
      intro w
      by_cases hw : w ∈ ExtendiblePrefix Lang m
      · exact ⟨0, fun h => absurd hw h⟩
      · have hnot : ¬ ArbitrarilyExtendible Lang w := by
          intro hext
          obtain ⟨x, hx, hxw⟩ := konig_extendible_of_all_lengths hfc hext
          apply hw
          simp only [ExtendiblePrefix, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨x, hx, hxw⟩
        unfold ArbitrarilyExtendible at hnot
        push Not at hnot
        obtain ⟨k, hk⟩ := hnot
        exact ⟨k, fun _ u hu hall => let ⟨i, hi⟩ := hk u hu; hi (hall i)⟩
    choose kcut hkcut using hbad_cut
    let K : ℕ := Bad.sup kcut
    -- Every legal word of length m + K has its length-m prefix in ExtendiblePrefix Lang m
    have hpref_ext : ∀ u : Fin (m + K) → α, Lang (m + K) u →
        (fun i : Fin m => u ⟨i.val, by omega⟩) ∈ ExtendiblePrefix Lang m := by
      intro u hu
      by_contra hnot
      have hwmem : (fun i : Fin m => u ⟨i.val, by omega⟩) ∈ Bad := by
        simp [Bad, hnot]
      have hkle : kcut (fun i : Fin m => u ⟨i.val, by omega⟩) ≤ K :=
        Finset.le_sup (f := kcut) hwmem
      let u' : Fin (m + kcut (fun i : Fin m => u ⟨i.val, by omega⟩)) → α :=
        fun i => u ⟨i.val, by omega⟩
      have hu' : Lang _ u' := by
        have h := hfc (n := m + K) (s := 0) (m := m + kcut (fun i : Fin m => u ⟨i.val, by omega⟩))
          (by omega) u hu
        convert h using 1
        funext i; simp [u']
      exact hkcut _ hnot u' hu' (fun i => rfl)
    -- Block-slicing upper bound: |Lang (q * m + K)| ≤ |ExtendiblePrefix m|^q * |α|^K
    have hslice_card : ∀ q : ℕ,
        (Finset.univ.filter (Lang (q * m + K))).card ≤
          (ExtendiblePrefix Lang m).card ^ q * (Fintype.card α) ^ K := by
      intro q
      let slice : (Fin (q * m + K) → α) → (Fin q → Fin m → α) × (Fin K → α) :=
        fun u => (fun j i => u ⟨j.val * m + i.val, by
            have hj : j.val + 1 ≤ q := j.isLt
            have hi : i.val < m := i.isLt
            nlinarith⟩,
          fun t => u ⟨q * m + t.val, by omega⟩)
      let target : Finset ((Fin q → Fin m → α) × (Fin K → α)) :=
        (Fintype.piFinset (fun _ : Fin q => ExtendiblePrefix Lang m)) ×ˢ Finset.univ
      have hmaps : ∀ u ∈ Finset.univ.filter (Lang (q * m + K)), slice u ∈ target := by
        intro u hu
        have huL : Lang (q * m + K) u := (Finset.mem_filter.mp hu).2
        simp only [target, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ, and_true]
        intro j
        have hbound : j.val * m + (m + K) ≤ q * m + K := by
          have hj : j.val + 1 ≤ q := j.isLt
          nlinarith
        let sub : Fin (m + K) → α := fun t => u ⟨j.val * m + t.val, by omega⟩
        have hsubL : Lang (m + K) sub := hfc hbound u huL
        simpa [slice, sub] using hpref_ext sub hsubL
      have hinj : Set.InjOn slice (Finset.univ.filter (Lang (q * m + K))) := by
        intro u₁ _ u₂ _ heq
        have h1 : ∀ j : Fin q, ∀ i : Fin m,
            u₁ ⟨j.val * m + i.val, by have := j.isLt; have := i.isLt; nlinarith⟩ =
            u₂ ⟨j.val * m + i.val, by have := j.isLt; have := i.isLt; nlinarith⟩ := by
          intro j i
          exact congrFun (congrFun (congrArg Prod.fst heq) j) i
        have h2 : ∀ t : Fin K, u₁ ⟨q * m + t.val, by omega⟩ = u₂ ⟨q * m + t.val, by omega⟩ := by
          intro t
          exact congrFun (congrArg Prod.snd heq) t
        funext idx
        by_cases hlt : idx.val < q * m
        · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          have hlt' : idx.val < m * q := by linarith [mul_comm q m]
          let j : Fin q := ⟨idx.val / m, Nat.div_lt_of_lt_mul hlt'⟩
          let i : Fin m := ⟨idx.val % m, Nat.mod_lt _ hmpos⟩
          have hidx : j.val * m + i.val = idx.val := by
            have hdm := Nat.div_add_mod idx.val m
            have hjv : j.val = idx.val / m := rfl
            have hiv : i.val = idx.val % m := rfl
            rw [hjv, hiv, mul_comm]; exact hdm
          have hfin : (⟨j.val * m + i.val, by have := j.isLt; have := i.isLt; nlinarith⟩ :
              Fin (q * m + K)) = idx := Fin.ext hidx
          rw [← hfin]
          exact h1 j i
        · let t : Fin K := ⟨idx.val - q * m, by omega⟩
          have hfin : (⟨q * m + t.val, by omega⟩ : Fin (q * m + K)) = idx :=
            Fin.ext (by dsimp [t]; omega)
          rw [← hfin]
          exact h2 t
      have hcard_le := Finset.card_le_card_of_injOn slice hmaps hinj
      have htarget_card : target.card = (ExtendiblePrefix Lang m).card ^ q * (Fintype.card α) ^ K := by
        simp [target, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Fintype.card_fin]
      rwa [htarget_card] at hcard_le
    -- Conclude by letting q → ∞
    by_contra hlt
    push Not at hlt
    set E : ℝ := ((ExtendiblePrefix Lang m).card : ℝ)
    have hE_nn : 0 ≤ E := Nat.cast_nonneg _
    have hrm_pos : 0 < r ^ m := pow_pos hr m
    have hrat_lt : E / r ^ m < 1 := (div_lt_one hrm_pos).mpr hlt
    have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := α)
    have htend : Tendsto (fun q : ℕ => (E / r ^ m) ^ q) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hE_nn (le_of_lt hrm_pos)) hrat_lt
    have hε_pos : 0 < c * r ^ K / (Fintype.card α : ℝ) ^ K := by positivity
    obtain ⟨q, hq⟩ := (Metric.tendsto_atTop.mp htend) _ hε_pos
    have hsmall := hq q le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
    have hup : c * r ^ (q * m + K) ≤ E ^ q * (Fintype.card α : ℝ) ^ K := by
      have h1 := hgrowth (q * m + K)
      have h2 : ((Finset.univ.filter (Lang (q * m + K))).card : ℝ) ≤
          E ^ q * (Fintype.card α : ℝ) ^ K := by
        dsimp only [E]
        exact_mod_cast hslice_card q
      exact le_trans h1 h2
    have hrew : r ^ (q * m + K) = (r ^ m) ^ q * r ^ K := by
      rw [pow_add, mul_comm q m, pow_mul]
    rw [hrew] at hup
    have hdiv_le : c * r ^ K / (Fintype.card α : ℝ) ^ K ≤ (E / r ^ m) ^ q := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith

/-- Generic exponential survival induction for suffix-subtraction recurrences:
if `A 0 > 0`, `A n ≥ M * A (n - 1) - ∑_{L₀ ≤ L, 2L ≤ n} C_L * A (n - 2L)`, and the geometric
tail bound `∑_{L ≥ L₀} C_L * r^{1 - 2L} ≤ M - r` holds, then `A n ≥ r * A (n - 1)` and
`A n ≥ A 0 * r^n` for all `n`. -/
lemma suffix_subtraction_exp_growth (A : ℕ → ℝ) (C : ℕ → ℝ) (M r : ℝ) (L₀ : ℕ)
    (hL₀ : 1 ≤ L₀) (hA0 : 0 < A 0) (hr : 0 < r) (hC_nn : ∀ L, 0 ≤ C L)
    (hstep : ∀ n : ℕ, 1 ≤ n →
      M * A (n - 1) -
        ∑ L ∈ (Finset.Icc L₀ (n / 2)), C L * A (n - 2 * L) ≤ A n)
    (htail : ∀ N : ℕ,
      ∑ L ∈ Finset.Icc L₀ N, C L * (r ^ (2 * L - 1))⁻¹ ≤ M - r) :
    (∀ n : ℕ, 1 ≤ n → r * A (n - 1) ≤ A n) ∧ (∀ n : ℕ, A 0 * r ^ n ≤ A n) := by
  have hmain : ∀ n : ℕ, (0 ≤ A n) ∧ (1 ≤ n → r * A (n - 1) ≤ A n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases n with _ | m
      · exact ⟨le_of_lt hA0, fun h => absurd h (by omega)⟩
      · have hAm_nn : 0 ≤ A m := (ih m (Nat.lt_succ_self m)).1
        have hback : ∀ k : ℕ, k ≤ m → A (m - k) ≤ A m * (r ^ k)⁻¹ := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ihk =>
            have hk_le : k ≤ m := by omega
            have h1 := ihk hk_le
            have hstep_prev : r * A (m - k - 1) ≤ A (m - k) := by
              have hpos : 1 ≤ m - k := by omega
              have := (ih (m - k) (by omega)).2 hpos
              exact this
            have hrpos : 0 < r ^ k := pow_pos hr k
            have hdiv : A (m - (k + 1)) ≤ A (m - k) * r⁻¹ := by
              rw [show m - (k + 1) = m - k - 1 by omega]
              rw [le_mul_inv_iff₀ hr, mul_comm]
              exact hstep_prev
            calc A (m - (k + 1)) ≤ A (m - k) * r⁻¹ := hdiv
              _ ≤ (A m * (r ^ k)⁻¹) * r⁻¹ :=
                  mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (le_of_lt hr))
              _ = A m * (r ^ (k + 1))⁻¹ := by
                  rw [pow_succ, mul_inv, mul_assoc]
        have hsum_le : ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), C L * A (m + 1 - 2 * L) ≤
            (M - r) * A m := by
          calc ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), C L * A (m + 1 - 2 * L)
              ≤ ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), C L * (A m * (r ^ (2 * L - 1))⁻¹) := by
                apply Finset.sum_le_sum
                intro L hL
                have hL1 : 1 ≤ L := le_trans hL₀ (Finset.mem_Icc.mp hL).1
                have hL_le : L ≤ (m + 1) / 2 := (Finset.mem_Icc.mp hL).2
                have hsub : m + 1 - 2 * L = m - (2 * L - 1) := by omega
                rw [hsub]
                exact mul_le_mul_of_nonneg_left (hback (2 * L - 1) (by omega)) (hC_nn L)
            _ = (∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), C L * (r ^ (2 * L - 1))⁻¹) * A m := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro L _; ring
            _ ≤ (M - r) * A m :=
                mul_le_mul_of_nonneg_right (htail ((m + 1) / 2)) hAm_nn
        have hst := hstep (m + 1) (Nat.succ_pos m)
        simp only [Nat.add_sub_cancel] at hst
        have hgrow : r * A m ≤ A (m + 1) := by linarith
        exact ⟨le_trans (mul_nonneg (le_of_lt hr) hAm_nn) hgrow, fun _ => hgrow⟩
  refine ⟨fun n hn => (hmain n).2 hn, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    calc A 0 * r ^ (n + 1) = r * (A 0 * r ^ n) := by rw [pow_succ]; ring
      _ ≤ r * A n := mul_le_mul_of_nonneg_left ih (le_of_lt hr)
      _ ≤ A (n + 1) := (hmain (n + 1)).2 (Nat.succ_pos n)

private lemma finset_sum_biUnion_le {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg (fun a _ => hf a)
    linarith

private lemma shiftSeq_zero_38b (b : ℕ → ℕ) : shiftSeq b 0 = b := by
  funext i; simp [shiftSeq]

end SharedSubshift

/-! ## Section 1: Pillar 1 — Closed Shift-Invariant `000`/`111`-Free `{12, 21}^ℕ` Exclusion & Full-Entropy Active Push -/

section Pillar1NineEighthsShiftExclusions

/-- Pad a finite binary word `w : Fin n → Bool` with `0`s into `ℕ → ℕ`. -/
def padBoolWord {n : ℕ} (w : Fin n → Bool) (i : ℕ) : ℕ :=
  if h : i < n then if w ⟨i, h⟩ then 1 else 0 else 0

lemma padBoolWord_le_one {n : ℕ} (w : Fin n → Bool) (i : ℕ) : padBoolWord w i ≤ 1 := by
  unfold padBoolWord
  split_ifs <;> omega

lemma cantorPoly_congr {b₁ b₂ : ℕ → ℕ} {s len : ℕ}
    (h : ∀ i < len, b₁ (s + i) = b₂ (s + i)) :
    cantorPoly b₁ s len = cantorPoly b₂ s len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [cantorPoly]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h len (Nat.lt_succ_self len)]

lemma cantorMiddleCompatible_congr {b₁ b₂ : ℕ → ℕ} {L : ℕ}
    (h : ∀ i < 2 * L, b₁ i = b₂ i) (u : ℤ) (d : ℕ) :
    CantorMiddleCompatible b₁ L u d ↔ CantorMiddleCompatible b₂ L u d := by
  rw [cantorMiddleCompatible_iff_congs, cantorMiddleCompatible_iff_congs]
  have h1 : cantorPoly b₁ 0 L = cantorPoly b₂ 0 L :=
    cantorPoly_congr (fun i hi => by simpa using h i (by omega))
  have h2 : cantorPoly b₁ L L = cantorPoly b₂ L L :=
    cantorPoly_congr (fun i hi => h (L + i) (by omega))
  rw [h1, h2]

/-- `cantorReconHeight b L` depends ONLY on the length-`2L` prefix `b 0, ..., b (2L - 1)`. -/
theorem cantorReconHeight_congr {b₁ b₂ : ℕ → ℕ} {L : ℕ} (h : ∀ i < 2 * L, b₁ i = b₂ i) :
    cantorReconHeight b₁ L = cantorReconHeight b₂ L := by
  apply le_antisymm
  · obtain ⟨u, d, hmc, hle⟩ := cantorReconHeight_spec b₂ L
    exact le_trans (cantorReconHeight_le b₁ L ((cantorMiddleCompatible_congr h u d).mpr hmc)) hle
  · obtain ⟨u, d, hmc, hle⟩ := cantorReconHeight_spec b₁ L
    exact le_trans (cantorReconHeight_le b₂ L ((cantorMiddleCompatible_congr h u d).mp hmc)) hle

private lemma coprime_dvd_left_38b {a b c : ℤ} (hcop : IsCoprime a b) (h : a ∣ b * c) : a ∣ c := by
  obtain ⟨x, y, hxy⟩ := hcop
  rcases h with ⟨k, hk⟩
  refine ⟨x * c + y * k, ?_⟩
  calc c = (x * a + y * b) * c := by rw [hxy, one_mul]
    _ = a * (x * c) + y * (b * c) := by ring
    _ = a * (x * c) + y * (a * k) := by rw [hk]
    _ = a * (x * c + y * k) := by ring

lemma cantorPoly_succ_shift (b : ℕ → ℕ) (s len : ℕ) :
    cantorPoly b s (len + 1) = 9 ^ len * b s + 8 * cantorPoly b (s + 1) len := by
  have h := cantorPoly_add b s 1 len
  rw [show 1 + len = len + 1 by omega] at h
  simpa [cantorPoly] using h

/-- Exact `8`-adic decoding: `F(b_s .. b_{s+L-1}) mod 8^L` uniquely determines all `L` bits. -/
theorem cantorPoly_mod_eight_injective {b₁ b₂ : ℕ → ℕ} (hb₁ : ∀ i, b₁ i ≤ 1) (hb₂ : ∀ i, b₂ i ≤ 1)
    (s L : ℕ)
    (hdvd : ((8 : ℤ) ^ L) ∣ ((cantorPoly b₁ s L : ℤ) - (cantorPoly b₂ s L : ℤ))) :
    ∀ i < L, b₁ (s + i) = b₂ (s + i) := by
  induction L generalizing s with
  | zero => intro i hi; omega
  | succ L ih =>
    have h1 : (8 : ℤ) ∣ ((cantorPoly b₁ s (L + 1) : ℤ) - (cantorPoly b₂ s (L + 1) : ℤ)) :=
      dvd_trans (by rw [pow_succ']; exact dvd_mul_right _ _) hdvd
    rw [cantorPoly_succ_shift, cantorPoly_succ_shift] at hdvd h1
    push_cast at hdvd h1
    have h8_9 : (8 : ℤ) ∣ (9 : ℤ) ^ L * ((b₁ s : ℤ) - (b₂ s : ℤ)) := by
      have hrew : (9 : ℤ) ^ L * ((b₁ s : ℤ) - (b₂ s : ℤ)) =
          ((9 : ℤ) ^ L * (b₁ s : ℤ) + 8 * (cantorPoly b₁ (s + 1) L : ℤ) -
            ((9 : ℤ) ^ L * (b₂ s : ℤ) + 8 * (cantorPoly b₂ (s + 1) L : ℤ))) -
          8 * ((cantorPoly b₁ (s + 1) L : ℤ) - (cantorPoly b₂ (s + 1) L : ℤ)) := by ring
      rw [hrew]
      exact dvd_sub h1 (dvd_mul_right _ _)
    have h8_b : (8 : ℤ) ∣ ((b₁ s : ℤ) - (b₂ s : ℤ)) :=
      coprime_dvd_left_38b (by simpa using isCoprime_eight_pow_nine_pow 1 L) h8_9
    have hbs : b₁ s = b₂ s := by
      have hle1 := hb₁ s
      have hle2 := hb₂ s
      rcases h8_b with ⟨k, hk⟩
      omega
    have htail : ((8 : ℤ) ^ L) ∣
        ((cantorPoly b₁ (s + 1) L : ℤ) - (cantorPoly b₂ (s + 1) L : ℤ)) := by
      rw [hbs] at hdvd
      have hrew : (9 : ℤ) ^ L * (b₂ s : ℤ) + 8 * (cantorPoly b₁ (s + 1) L : ℤ) -
          ((9 : ℤ) ^ L * (b₂ s : ℤ) + 8 * (cantorPoly b₂ (s + 1) L : ℤ)) =
          8 * ((cantorPoly b₁ (s + 1) L : ℤ) - (cantorPoly b₂ (s + 1) L : ℤ)) := by ring
      rw [hrew, pow_succ'] at hdvd
      rcases hdvd with ⟨k, hk⟩
      exact ⟨k, mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) (by linarith)⟩
    intro i hi
    rcases i with _ | j
    · simpa using hbs
    · have := ih (s + 1) htail j (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-- Exact `9`-adic reverse decoding: `F(b_s .. b_{s+L-1}) mod 9^L` uniquely determines all `L` bits. -/
theorem cantorPoly_mod_nine_injective {b₁ b₂ : ℕ → ℕ} (hb₁ : ∀ i, b₁ i ≤ 1) (hb₂ : ∀ i, b₂ i ≤ 1)
    (s L : ℕ)
    (hdvd : ((9 : ℤ) ^ L) ∣ ((cantorPoly b₁ s L : ℤ) - (cantorPoly b₂ s L : ℤ))) :
    ∀ i < L, b₁ (s + i) = b₂ (s + i) := by
  induction L with
  | zero => intro i hi; omega
  | succ L ih =>
    have h1 : (9 : ℤ) ∣ ((cantorPoly b₁ s (L + 1) : ℤ) - (cantorPoly b₂ s (L + 1) : ℤ)) :=
      dvd_trans (by rw [pow_succ']; exact dvd_mul_right _ _) hdvd
    simp only [cantorPoly] at hdvd h1
    push_cast at hdvd h1
    have h9_8 : (9 : ℤ) ∣ (8 : ℤ) ^ L * ((b₁ (s + L) : ℤ) - (b₂ (s + L) : ℤ)) := by
      have hrew : (8 : ℤ) ^ L * ((b₁ (s + L) : ℤ) - (b₂ (s + L) : ℤ)) =
          (9 * (cantorPoly b₁ s L : ℤ) + (b₁ (s + L) : ℤ) * (8 : ℤ) ^ L -
            (9 * (cantorPoly b₂ s L : ℤ) + (b₂ (s + L) : ℤ) * (8 : ℤ) ^ L)) -
          9 * ((cantorPoly b₁ s L : ℤ) - (cantorPoly b₂ s L : ℤ)) := by ring
      rw [hrew]
      exact dvd_sub h1 (dvd_mul_right _ _)
    have h9_b : (9 : ℤ) ∣ ((b₁ (s + L) : ℤ) - (b₂ (s + L) : ℤ)) :=
      coprime_dvd_left_38b (by simpa using isCoprime_nine_pow_eight_pow 1 L) h9_8
    have hbl : b₁ (s + L) = b₂ (s + L) := by
      have hle1 := hb₁ (s + L)
      have hle2 := hb₂ (s + L)
      rcases h9_b with ⟨k, hk⟩
      omega
    have hpref : ((9 : ℤ) ^ L) ∣
        ((cantorPoly b₁ s L : ℤ) - (cantorPoly b₂ s L : ℤ)) := by
      rw [hbl] at hdvd
      have hrew : 9 * (cantorPoly b₁ s L : ℤ) + (b₂ (s + L) : ℤ) * (8 : ℤ) ^ L -
          (9 * (cantorPoly b₂ s L : ℤ) + (b₂ (s + L) : ℤ) * (8 : ℤ) ^ L) =
          9 * ((cantorPoly b₁ s L : ℤ) - (cantorPoly b₂ s L : ℤ)) := by ring
      rw [hrew, pow_succ'] at hdvd
      rcases hdvd with ⟨k, hk⟩
      exact ⟨k, mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) (by linarith)⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · exact ih hpref i hlt
    · exact hbl

/-- Unique canonical `72^L` CRT residue `R_L(w) < 72^L` attached to a length-`2L` binary word. -/
noncomputable def cantorWordResidue (L : ℕ) (w : Fin (2 * L) → Bool) : ℕ :=
  Classical.choose (cantorMiddleCompatible_iff_single_mod (padBoolWord w) L)

lemma cantorWordResidue_spec (L : ℕ) (w : Fin (2 * L) → Bool) :
    cantorWordResidue L w < 72 ^ L ∧
    ∀ u : ℤ, ∀ d : ℕ,
      CantorMiddleCompatible (padBoolWord w) L u d ↔
      (0 < d ∧ ((72 : ℤ) ^ L ∣ u - (cantorWordResidue L w : ℤ) * (d : ℤ))) :=
  Classical.choose_spec (cantorMiddleCompatible_iff_single_mod (padBoolWord w) L)

/-- **Exact CRT Residue Injectivity:** Distinct length-`2L` binary words determine distinct
residues modulo `72^L`. -/
theorem cantor_crt_residue_injective (L : ℕ) :
    Function.Injective (cantorWordResidue L) := by
  intro w₁ w₂ heq
  set R := cantorWordResidue L w₁
  have hmc1 : CantorMiddleCompatible (padBoolWord w₁) L (R : ℤ) 1 := by
    rw [(cantorWordResidue_spec L w₁).2]
    exact ⟨by decide, by simp [R]⟩
  have hmc2 : CantorMiddleCompatible (padBoolWord w₂) L (R : ℤ) 1 := by
    rw [(cantorWordResidue_spec L w₂).2, ← heq]
    exact ⟨by decide, by simp [R]⟩
  rw [cantorMiddleCompatible_iff_congs] at hmc1 hmc2
  have h9 : ((9 : ℤ) ^ L) ∣
      ((cantorPoly (padBoolWord w₁) 0 L : ℤ) - (cantorPoly (padBoolWord w₂) 0 L : ℤ)) := by
    have hsub := dvd_sub hmc2.2.1 hmc1.2.1
    have hrew : (8 : ℤ) ^ L * (R : ℤ) - (cantorPoly (padBoolWord w₂) 0 L : ℤ) * 1 -
        ((8 : ℤ) ^ L * (R : ℤ) - (cantorPoly (padBoolWord w₁) 0 L : ℤ) * 1) =
        (cantorPoly (padBoolWord w₁) 0 L : ℤ) - (cantorPoly (padBoolWord w₂) 0 L : ℤ) := by ring
    simpa [hrew] using hsub
  have h8 : ((8 : ℤ) ^ L) ∣
      ((cantorPoly (padBoolWord w₁) L L : ℤ) - (cantorPoly (padBoolWord w₂) L L : ℤ)) := by
    have hsub := dvd_sub hmc1.2.2 hmc2.2.2
    have hrew : (9 : ℤ) ^ L * (R : ℤ) + (cantorPoly (padBoolWord w₁) L L : ℤ) * 1 -
        ((9 : ℤ) ^ L * (R : ℤ) + (cantorPoly (padBoolWord w₂) L L : ℤ) * 1) =
        (cantorPoly (padBoolWord w₁) L L : ℤ) - (cantorPoly (padBoolWord w₂) L L : ℤ) := by ring
    simpa [hrew] using hsub
  have hleft := cantorPoly_mod_nine_injective (padBoolWord_le_one w₁) (padBoolWord_le_one w₂) 0 L h9
  have hright := cantorPoly_mod_eight_injective (padBoolWord_le_one w₁) (padBoolWord_le_one w₂) L L h8
  funext idx
  have hbit : padBoolWord w₁ idx.val = padBoolWord w₂ idx.val := by
    by_cases hlt : idx.val < L
    · simpa using hleft idx.val hlt
    · have := hright (idx.val - L) (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at this
  unfold padBoolWord at hbit
  simp only [idx.isLt, ↓reduceDIte] at hbit
  cases h1 : w₁ idx <;> cases h2 : w₂ idx <;> simp_all

/-- Counting residues `R ∈ [0, M)` admitting a vector `(u, d)` with `|u| ≤ H` and `M ∣ u - R * d`
for fixed `d ≥ 1`: at most `3 * H` residues! -/
private lemma residue_count_for_fixed_d {M H d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) (hdH : d ≤ H) :
    ((Finset.range M).filter (fun R : ℕ =>
      ∃ u : ℤ, u.natAbs ≤ H ∧ ((M : ℤ) ∣ u - (R : ℤ) * (d : ℤ)))).card ≤ 3 * H := by
  set g : ℕ := Nat.gcd d M
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left M hd
  have hg_le_d : g ≤ d := Nat.gcd_le_left M hd
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d M
  have hg_dvd_M : g ∣ M := Nat.gcd_dvd_right d M
  set d' : ℕ := d / g
  set M' : ℕ := M / g
  have hd_eq : g * d' = d := Nat.mul_div_cancel' hg_dvd_d
  have hM_eq : g * M' = M := Nat.mul_div_cancel' hg_dvd_M
  have hM'_pos : 0 < M' := by
    by_contra h0
    have hM'0 : M' = 0 := Nat.eq_zero_of_not_pos h0
    rw [hM'0, mul_zero] at hM_eq
    omega
  have hcop : Nat.Coprime d' M' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcopZ : IsCoprime (M' : ℤ) (d' : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr hcop).symm
  -- Map each valid R to (u / g, R / M') inside [-H/g, H/g] × [0, g)
  let Uset : Finset ℤ := Finset.Icc (-(H / g : ℕ) : ℤ) ((H / g : ℕ) : ℤ)
  let Qset : Finset ℕ := Finset.range g
  let S : Finset ℕ := (Finset.range M).filter (fun R =>
    ∃ u : ℤ, u.natAbs ≤ H ∧ ((M : ℤ) ∣ u - (R : ℤ) * (d : ℤ)))
  have hchoice : ∀ R ∈ S, ∃ u' ∈ Uset, ∃ q ∈ Qset,
      R / M' = q ∧ ((M' : ℤ) ∣ u' - (R : ℤ) * (d' : ℤ)) := by
    intro R hR
    have hRlt : R < M := Finset.mem_range.mp (Finset.mem_filter.mp hR).1
    obtain ⟨u, huH, hdvd⟩ := (Finset.mem_filter.mp hR).2
    have hgdvd_u : (g : ℤ) ∣ u := by
      have hgM : (g : ℤ) ∣ (M : ℤ) := by exact_mod_cast hg_dvd_M
      have hgd : (g : ℤ) ∣ (R : ℤ) * (d : ℤ) :=
        dvd_mul_of_dvd_right (by exact_mod_cast hg_dvd_d) _
      have hsub := dvd_add (dvd_trans hgM hdvd) hgd
      simpa using hsub
    rcases hgdvd_u with ⟨u', hu'⟩
    have hu'_abs : u'.natAbs ≤ H / g := by
      have hmul : g * u'.natAbs ≤ H := by
        have := congrArg Int.natAbs hu'
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at this
        omega
      exact Nat.le_div_iff_mul_le hg_pos |>.mpr (by linarith)
    have hu'_mem : u' ∈ Uset := by
      simp only [Uset, Finset.mem_Icc]
      have h1 : |u'| ≤ ((H / g : ℕ) : ℤ) := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast hu'_abs
      exact abs_le.mp h1
    have hq_mem : R / M' ∈ Qset := by
      simp only [Qset, Finset.mem_range]
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm, hM_eq]; exact hRlt)
    have hM'_dvd : (M' : ℤ) ∣ u' - (R : ℤ) * (d' : ℤ) := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hcastM : (M : ℤ) = (g : ℤ) * (M' : ℤ) := by exact_mod_cast hM_eq.symm
      have hcastd : (d : ℤ) = (g : ℤ) * (d' : ℤ) := by exact_mod_cast hd_eq.symm
      rw [hcastM, hcastd, hu'] at hk
      have hgne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      apply mul_left_cancel₀ hgne
      linarith
    exact ⟨u', hu'_mem, R / M', hq_mem, rfl, hM'_dvd⟩
  -- For each (u', q), at most ONE R ∈ S maps to it!
  let f : ℕ → ℤ × ℕ := fun R =>
    if h : R ∈ S then (Classical.choose (hchoice R h), R / M') else (0, 0)
  have hmaps : ∀ R ∈ S, f R ∈ Uset ×ˢ Qset := by
    intro R hR
    simp only [f, hR, ↓reduceDIte, Finset.mem_product]
    have hspec := Classical.choose_spec (hchoice R hR)
    refine ⟨hspec.1, ?_⟩
    obtain ⟨q, hq, hqeq, _⟩ := hspec.2
    rwa [hqeq]
  have hinj : Set.InjOn f S := by
    intro R₁ hR₁ R₂ hR₂ hfeq
    have hR₁' : R₁ ∈ S := hR₁
    have hR₂' : R₂ ∈ S := hR₂
    simp only [f, hR₁', hR₂', ↓reduceDIte, Prod.mk.injEq] at hfeq
    obtain ⟨hu'_eq, hq_eq⟩ := hfeq
    have hs1 := Classical.choose_spec (hchoice R₁ hR₁')
    have hs2 := Classical.choose_spec (hchoice R₂ hR₂')
    obtain ⟨_, _, _, hdiv1⟩ := hs1.2
    obtain ⟨_, _, _, hdiv2⟩ := hs2.2
    rw [hu'_eq] at hdiv1
    have hdiff : (M' : ℤ) ∣ ((R₂ : ℤ) - (R₁ : ℤ)) * (d' : ℤ) := by
      have hsub := dvd_sub hdiv1 hdiv2
      have hrew : Classical.choose (hchoice R₂ hR₂) - (R₁ : ℤ) * (d' : ℤ) -
          (Classical.choose (hchoice R₂ hR₂) - (R₂ : ℤ) * (d' : ℤ)) =
          ((R₂ : ℤ) - (R₁ : ℤ)) * (d' : ℤ) := by ring
      rwa [hrew] at hsub
    have hM'_diff : (M' : ℤ) ∣ ((R₂ : ℤ) - (R₁ : ℤ)) :=
      coprime_dvd_left_38b hcopZ (by simpa [mul_comm] using hdiff)
    have hmod_eq : R₁ % M' = R₂ % M' := by
      have h1 : ((R₂ : ℤ) - (R₁ : ℤ)) % (M' : ℤ) = 0 := Int.emod_eq_zero_of_dvd hM'_diff
      have h2 : (R₂ : ℤ) % (M' : ℤ) = (R₁ : ℤ) % (M' : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h1
      exact_mod_cast h2.symm
    have hR1 := Nat.div_add_mod R₁ M'
    have hR2 := Nat.div_add_mod R₂ M'
    rw [hq_eq, hmod_eq] at hR1
    omega
  have hcard_le := Finset.card_le_card_of_injOn f hmaps hinj
  have hU_card : Uset.card = 2 * (H / g) + 1 := by
    simp only [Uset, Int.card_Icc]
    omega
  have hQ_card : Qset.card = g := Finset.card_range g
  rw [Finset.card_product, hU_card, hQ_card] at hcard_le
  have hmul_le : g * (H / g) ≤ H := Nat.mul_div_le H g
  change S.card ≤ 3 * H
  nlinarith

/-- **Forbidden-Word Cardinality Bound (`f_{2L} ≤ 3 * H^2`):** For every `L` and height cutoff
`H`, at most `3 * H^2` length-`2L` binary words have `cantorReconHeight ≤ H`. -/
theorem cantor_forbidden_word_card_le (L H : ℕ) :
    (Finset.univ.filter (fun w : Fin (2 * L) → Bool =>
      cantorReconHeight (padBoolWord w) L ≤ H)).card ≤ 3 * H ^ 2 := by
  set M : ℕ := 72 ^ L
  have hM : 1 ≤ M := Nat.one_le_pow L 72 (by decide)
  let BadRes : Finset ℕ := (Finset.range M).filter (fun R =>
    ∃ d ∈ Finset.Icc 1 H, ∃ u : ℤ, u.natAbs ≤ H ∧ ((M : ℤ) ∣ u - (R : ℤ) * (d : ℤ)))
  have hmaps : ∀ w ∈ Finset.univ.filter (fun w : Fin (2 * L) → Bool =>
      cantorReconHeight (padBoolWord w) L ≤ H), cantorWordResidue L w ∈ BadRes := by
    intro w hw
    have hH : cantorReconHeight (padBoolWord w) L ≤ H := (Finset.mem_filter.mp hw).2
    obtain ⟨u, d, hmc, hle⟩ := cantorReconHeight_spec (padBoolWord w) L
    have hR := cantorWordResidue_spec L w
    obtain ⟨hdpos, hdvd⟩ := (hR.2 u d).mp hmc
    simp only [BadRes, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    refine ⟨hR.1, d, ⟨hdpos, le_trans (le_trans (le_max_right _ _) hle) hH⟩, u,
      le_trans (le_trans (le_max_left _ _) hle) hH, ?_⟩
    simpa [M] using hdvd
  have hinj : Set.InjOn (cantorWordResidue L)
      (Finset.univ.filter (fun w : Fin (2 * L) → Bool =>
        cantorReconHeight (padBoolWord w) L ≤ H) : Set (Fin (2 * L) → Bool)) :=
    fun _ _ _ _ h => cantor_crt_residue_injective L h
  have h1 := Finset.card_le_card_of_injOn (cantorWordResidue L) hmaps hinj
  have hsub : BadRes ⊆ (Finset.Icc 1 H).biUnion (fun d =>
      (Finset.range M).filter (fun R : ℕ =>
        ∃ u : ℤ, u.natAbs ≤ H ∧ ((M : ℤ) ∣ u - (R : ℤ) * (d : ℤ)))) := by
    intro R hR
    simp only [BadRes, Finset.mem_filter, Finset.mem_range] at hR
    obtain ⟨hRM, d, hd, u, hu, hdvd⟩ := hR
    exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hRM, u, hu, hdvd⟩⟩
  have h2 : BadRes.card ≤ ∑ d ∈ Finset.Icc 1 H,
      ((Finset.range M).filter (fun R : ℕ =>
        ∃ u : ℤ, u.natAbs ≤ H ∧ ((M : ℤ) ∣ u - (R : ℤ) * (d : ℤ)))).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have h3 : ∑ d ∈ Finset.Icc 1 H,
      ((Finset.range M).filter (fun R : ℕ =>
        ∃ u : ℤ, u.natAbs ≤ H ∧ ((M : ℤ) ∣ u - (R : ℤ) * (d : ℤ)))).card ≤
      ∑ _d ∈ Finset.Icc 1 H, 3 * H := by
    apply Finset.sum_le_sum
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdH : d ≤ H := (Finset.mem_Icc.mp hd).2
    exact residue_count_for_fixed_d hM hd1 hdH
  have h4 : (∑ _d ∈ Finset.Icc 1 H, 3 * H) = 3 * H ^ 2 := by
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    have : H + 1 - 1 = H := by omega
    rw [this]; ring
  exact le_trans h1 (le_trans h2 (le_trans h3 (le_of_eq h4)))

/-! ### Exact Fibonacci Word Count & Golden-Mean Weighting for the `000`/`111`-Free Shift -/

/-- A finite binary word `w : Fin n → Bool` avoids `000` and `111`. -/
def NoTripleWord {n : ℕ} (w : Fin n → Bool) : Prop :=
  ∀ i : ℕ, (hi : i + 2 < n) → ¬ (w ⟨i, by omega⟩ = w ⟨i + 1, by omega⟩ ∧
    w ⟨i + 1, by omega⟩ = w ⟨i + 2, by omega⟩)

/-- Predicate that a nonempty binary word ends in a run of length 2 (`w_{n-2} = w_{n-1}`). -/
def EndsWithPair {n : ℕ} (w : Fin n → Bool) : Prop :=
  ∃ h : 2 ≤ n, w ⟨n - 2, by omega⟩ = w ⟨n - 1, by omega⟩

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def goldenPhi : ℝ := (1 + Real.sqrt 5) / 2

lemma goldenPhi_sq : goldenPhi ^ 2 = goldenPhi + 1 := by
  unfold goldenPhi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma goldenPhi_gt_three_halves : (3 / 2 : ℝ) < goldenPhi := by
  unfold goldenPhi
  have h : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma goldenPhi_pos : 0 < goldenPhi := by linarith [goldenPhi_gt_three_halves]

lemma goldenPhi_gt_one : 1 < goldenPhi := by linarith [goldenPhi_gt_three_halves]

/-- Golden-mean weight of a finite binary word: `2` for length `0`, `1` if ending in a length-2
run, and `φ` otherwise. Every legal 1-bit extension set has weight EXACTLY `φ` times the parent. -/
noncomputable def goldenWeight {n : ℕ} (w : Fin n → Bool) : ℝ :=
  if n = 0 then 2 else if EndsWithPair w then 1 else goldenPhi

lemma goldenWeight_le_phi {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    goldenWeight w ≤ goldenPhi := by
  unfold goldenWeight
  have hne : n ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  split_ifs
  · exact le_of_lt goldenPhi_gt_one
  · exact le_rfl

lemma goldenWeight_ge_one {n : ℕ} (w : Fin n → Bool) : 1 ≤ goldenWeight w := by
  unfold goldenWeight
  split_ifs
  · norm_num
  · norm_num
  · exact le_of_lt goldenPhi_gt_one

private lemma noTripleWord_snoc_iff {n : ℕ} (w : Fin n → Bool) (a : Bool) :
    NoTripleWord (snocWord w a) ↔
      NoTripleWord w ∧ ¬ (∃ h : 2 ≤ n, w ⟨n - 2, by omega⟩ = w ⟨n - 1, by omega⟩ ∧
        w ⟨n - 1, by omega⟩ = a) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have h0 := h i (by omega)
      simpa [snocWord, show i < n by omega, show i + 1 < n by omega, show i + 2 < n by omega] using h0
    · rintro ⟨hn2, h1, h2⟩
      have h0 := h (n - 2) (by omega)
      have hi0 : n - 2 < n := by omega
      have hi1 : n - 2 + 1 < n := by omega
      have hi2 : ¬ (n - 2 + 2 < n) := by omega
      have hidx1 : (⟨n - 2 + 1, hi1⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [snocWord, hi0, hi1, hi2, ↓reduceDIte] at h0
      rw [hidx1] at h0
      exact h0 ⟨h1, h2⟩
  · rintro ⟨hw, hlast⟩ i hi
    by_cases hlt : i + 2 < n
    · have := hw i hlt
      simpa [snocWord, show i < n by omega, show i + 1 < n by omega, hlt] using this
    · have hieq : i + 2 = n := by omega
      have hn2 : 2 ≤ n := by omega
      have hi0 : i < n := by omega
      have hi1 : i + 1 < n := by omega
      have h0eq : (⟨i, hi0⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have h1eq : (⟨i + 1, hi1⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [snocWord, hi0, hi1, hlt, ↓reduceDIte]
      rw [h0eq, h1eq]
      intro ⟨h1, h2⟩
      exact hlast ⟨hn2, h1, h2⟩

private lemma endsWithPair_snoc_iff {n : ℕ} (w : Fin n → Bool) (a : Bool) :
    EndsWithPair (snocWord w a) ↔ ∃ h : 1 ≤ n, w ⟨n - 1, by omega⟩ = a := by
  unfold EndsWithPair
  constructor
  · rintro ⟨h2, heq⟩
    have hn1 : 1 ≤ n := by omega
    refine ⟨hn1, ?_⟩
    have hlt1 : n + 1 - 2 < n := by omega
    have hlt2 : ¬ (n + 1 - 1 < n) := by omega
    simp only [snocWord, hlt1, hlt2, ↓reduceDIte] at heq
    have hidx : (⟨n + 1 - 2, hlt1⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [hidx] at heq
  · rintro ⟨hn1, heq⟩
    refine ⟨by omega, ?_⟩
    have hlt1 : n + 1 - 2 < n := by omega
    have hlt2 : ¬ (n + 1 - 1 < n) := by omega
    simp only [snocWord, hlt1, hlt2, ↓reduceDIte]
    have hidx : (⟨n + 1 - 2, hlt1⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [hidx]

/-- Exact golden-mean weight multiplication law for 1-bit legal extensions of a `NoTripleWord`. -/
private lemma sum_goldenWeight_snoc {n : ℕ} {w : Fin n → Bool} (hw : NoTripleWord w) :
    ∑ a : Bool, (if NoTripleWord (snocWord w a) then goldenWeight (snocWord w a) else 0) =
      goldenPhi * goldenWeight w := by
  rcases n with _ | m
  · have ht : NoTripleWord (snocWord w true) := (noTripleWord_snoc_iff w true).mpr ⟨hw, by rintro ⟨h, _⟩; omega⟩
    have hf : NoTripleWord (snocWord w false) := (noTripleWord_snoc_iff w false).mpr ⟨hw, by rintro ⟨h, _⟩; omega⟩
    have hnt : ¬ EndsWithPair (snocWord w true) := by rintro ⟨h, _⟩; omega
    have hnf : ¬ EndsWithPair (snocWord w false) := by rintro ⟨h, _⟩; omega
    simp only [Fintype.sum_bool, ht, hf, ↓reduceIte, goldenWeight, hnt, hnf, Nat.succ_ne_zero]
    ring
  · by_cases hpair : EndsWithPair w
    · obtain ⟨hm2, hlast_eq⟩ := hpair
      set last : Bool := w ⟨m, by omega⟩
      have hleg_opp : NoTripleWord (snocWord w (!last)) := by
        rw [noTripleWord_snoc_iff]
        refine ⟨hw, ?_⟩
        rintro ⟨_, _, hcontra⟩
        cases h : last <;> simp_all [last]
      have hnot_same : ¬ NoTripleWord (snocWord w last) := by
        rw [noTripleWord_snoc_iff]
        intro ⟨_, hno⟩
        exact hno ⟨hm2, hlast_eq, rfl⟩
      have hnp_opp : ¬ EndsWithPair (snocWord w (!last)) := by
        rw [endsWithPair_snoc_iff]
        rintro ⟨_, heq⟩
        cases h : last <;> simp_all [last]
      have hgw : goldenWeight w = 1 := by
        unfold goldenWeight
        have hpair' : EndsWithPair w := ⟨hm2, hlast_eq⟩
        simp only [Nat.succ_ne_zero, ↓reduceIte, hpair']
      have hgw_opp : goldenWeight (snocWord w (!last)) = goldenPhi := by
        unfold goldenWeight
        simp only [Nat.succ_ne_zero, ↓reduceIte, hnp_opp]
      cases h : last
      · rw [h] at hleg_opp hnot_same hgw_opp
        simp only [Bool.not_false] at hleg_opp hgw_opp
        simp only [Fintype.sum_bool, hleg_opp, hnot_same, ↓reduceIte, hgw, hgw_opp, add_zero, mul_one]
      · rw [h] at hleg_opp hnot_same hgw_opp
        simp only [Bool.not_true] at hleg_opp hgw_opp
        simp only [Fintype.sum_bool, hleg_opp, hnot_same, ↓reduceIte, hgw, hgw_opp, zero_add, mul_one]
    · set last : Bool := w ⟨m, by omega⟩
      have hleg : ∀ a : Bool, NoTripleWord (snocWord w a) := by
        intro a
        rw [noTripleWord_snoc_iff]
        refine ⟨hw, ?_⟩
        rintro ⟨hm2, h1, _⟩
        exact hpair ⟨hm2, h1⟩
      have hp_same : EndsWithPair (snocWord w last) :=
        (endsWithPair_snoc_iff w last).mpr ⟨Nat.succ_pos m, rfl⟩
      have hp_opp : ¬ EndsWithPair (snocWord w (!last)) := by
        rw [endsWithPair_snoc_iff]
        rintro ⟨_, heq⟩
        cases h : last <;> simp_all [last]
      have hgw : goldenWeight w = goldenPhi := by
        unfold goldenWeight
        simp only [Nat.succ_ne_zero, ↓reduceIte, hpair]
      have hgw_same : goldenWeight (snocWord w last) = 1 := by
        unfold goldenWeight
        simp only [Nat.succ_ne_zero, ↓reduceIte, hp_same]
      have hgw_opp : goldenWeight (snocWord w (!last)) = goldenPhi := by
        unfold goldenWeight
        simp only [Nat.succ_ne_zero, ↓reduceIte, hp_opp]
      have hphi2 := goldenPhi_sq
      cases h : last
      · rw [h] at hgw_same hgw_opp
        simp only [Bool.not_false] at hgw_opp
        simp only [Fintype.sum_bool, hleg, ↓reduceIte, hgw, hgw_same, hgw_opp]
        nlinarith
      · rw [h] at hgw_same hgw_opp
        simp only [Bool.not_true] at hgw_opp
        simp only [Fintype.sum_bool, hleg, ↓reduceIte, hgw, hgw_same, hgw_opp]
        nlinarith

/-- Equivalence splitting `Fin (n + 1) → α` into `(Fin n → α) × α` via `snocWord`. -/
def snocEquiv (α : Type*) (n : ℕ) : (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := snocWord p.1 p.2
  invFun u := (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, u ⟨n, Nat.lt_succ_self n⟩)
  left_inv p := by
    ext i
    · exact snocWord_cast p.1 p.2 i
    · exact snocWord_last p.1 p.2
  right_inv u := by
    funext i
    by_cases h : i.val < n
    · simp [snocWord, h]
    · have hi : i.val = n := by omega
      simp [snocWord, h]
      congr 1; exact Fin.ext hi.symm

/-- **Exact Fibonacci Word-Count Certificate:** For every `n ≥ 1`, the number of `000`/`111`-free
binary words of length `n` is EXACTLY `2 * Nat.fib (n + 1)`. -/
theorem noTripleRuns_word_count_eq_two_fib (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (NoTripleWord (n := n))).card = 2 * Nat.fib (n + 1) := by
  -- Simultaneously track single-ending count `2 * fib n` and pair-ending count `2 * fib (n - 1)`
  have hboth : ∀ k : ℕ,
      (Finset.univ.filter (fun w : Fin (k + 1) → Bool =>
        NoTripleWord w ∧ ¬ EndsWithPair w)).card = 2 * Nat.fib (k + 1) ∧
      (Finset.univ.filter (fun w : Fin (k + 1) → Bool =>
        NoTripleWord w ∧ EndsWithPair w)).card = 2 * Nat.fib k := by
    intro k
    induction k with
    | zero =>
      constructor
      · have heq : Finset.univ.filter (fun w : Fin 1 → Bool =>
            NoTripleWord w ∧ ¬ EndsWithPair w) = Finset.univ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨fun i hi => by omega, fun ⟨h, _⟩ => by omega⟩
        rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        simp
      · have heq : Finset.univ.filter (fun w : Fin 1 → Bool =>
            NoTripleWord w ∧ EndsWithPair w) = ∅ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_and]
          intro _ ⟨h, _⟩; omega
        rw [heq]; simp
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      -- Count via snocEquiv Bool (k + 1)
      have hcard_single :
          (Finset.univ.filter (fun w : Fin (k + 2) → Bool =>
            NoTripleWord w ∧ ¬ EndsWithPair w)).card =
          (Finset.univ.filter (fun w : Fin (k + 1) → Bool =>
            NoTripleWord w ∧ ¬ EndsWithPair w)).card +
          (Finset.univ.filter (fun w : Fin (k + 1) → Bool =>
            NoTripleWord w ∧ EndsWithPair w)).card := by
        -- Bijection: every legal length-(k+1) word has a unique opposite-bit extension!
        have hsum_all : (Finset.univ.filter (fun w : Fin (k + 1) → Bool => NoTripleWord w)).card =
            (Finset.univ.filter (fun w : Fin (k + 1) → Bool =>
              NoTripleWord w ∧ ¬ EndsWithPair w)).card +
            (Finset.univ.filter (fun w : Fin (k + 1) → Bool =>
              NoTripleWord w ∧ EndsWithPair w)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
            tauto
          · rw [Finset.disjoint_filter]; intro w _ h1 h2; exact h1.2 h2.2
        rw [← hsum_all]
        refine Finset.card_bij (fun w _ => fun i : Fin (k + 1) => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          ?_ ?_ ?_
        · intro w hw
          have hnt := (Finset.mem_filter.mp hw).2.1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi
          exact hnt i (by omega)
        · intro w₁ hw₁ w₂ hw₂ hpref
          have h1 := (Finset.mem_filter.mp hw₁).2.2
          have h2 := (Finset.mem_filter.mp hw₂).2.2
          funext idx
          by_cases hlt : idx.val < k + 1
          · exact congrFun hpref ⟨idx.val, hlt⟩
          · have hieq : idx.val = k + 1 := by omega
            have hlast1 : w₁ ⟨k, by omega⟩ ≠ w₁ idx := by
              intro heq; apply h1; refine ⟨by omega, ?_⟩
              have hi1 : (⟨k + 2 - 2, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
              have hi2 : (⟨k + 2 - 1, by omega⟩ : Fin (k + 2)) = idx := Fin.ext (by dsimp; omega)
              rw [hi1, hi2]; exact heq
            have hlast2 : w₂ ⟨k, by omega⟩ ≠ w₂ idx := by
              intro heq; apply h2; refine ⟨by omega, ?_⟩
              have hi1 : (⟨k + 2 - 2, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
              have hi2 : (⟨k + 2 - 1, by omega⟩ : Fin (k + 2)) = idx := Fin.ext (by dsimp; omega)
              rw [hi1, hi2]; exact heq
            have hk : w₁ ⟨k, by omega⟩ = w₂ ⟨k, by omega⟩ := congrFun hpref ⟨k, by omega⟩
            cases a : w₁ ⟨k, by omega⟩ <;> cases b : w₁ idx <;> cases c : w₂ idx <;> simp_all
        · intro p hp
          have hpL := (Finset.mem_filter.mp hp).2
          let a := !(p ⟨k, Nat.lt_succ_self k⟩)
          refine ⟨snocWord p a, ?_, by funext i; exact snocWord_cast p a i⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(noTripleWord_snoc_iff p a).mpr ⟨hpL, ?_⟩, ?_⟩
          · rintro ⟨_, _, hcontra⟩
            cases h : p ⟨k, Nat.lt_succ_self k⟩ <;> simp_all [a]
          · rw [endsWithPair_snoc_iff]
            rintro ⟨_, hcontra⟩
            cases h : p ⟨k, Nat.lt_succ_self k⟩ <;> simp_all [a]
      have hcard_pair :
          (Finset.univ.filter (fun w : Fin (k + 2) → Bool =>
            NoTripleWord w ∧ EndsWithPair w)).card =
          (Finset.univ.filter (fun w : Fin (k + 1) → Bool =>
            NoTripleWord w ∧ ¬ EndsWithPair w)).card := by
        refine Finset.card_bij (fun w _ => fun i : Fin (k + 1) => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          ?_ ?_ ?_
        · intro w hw
          obtain ⟨hnt, ⟨_, hlast⟩⟩ := (Finset.mem_filter.mp hw).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun i hi => hnt i (by omega), ?_⟩
          rintro ⟨hk2, hp⟩
          have hcontra := hnt (k - 1) (by omega)
          have hi0 : (⟨k - 1, by omega⟩ : Fin (k + 2)) = ⟨(k + 1) - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          have hi1 : (⟨k - 1 + 1, by omega⟩ : Fin (k + 2)) = ⟨(k + 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hi2 : (⟨k - 1 + 2, by omega⟩ : Fin (k + 2)) = ⟨k + 2 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hi1' : (⟨k - 1 + 1, by omega⟩ : Fin (k + 2)) = ⟨k + 2 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          apply hcontra
          constructor
          · rw [hi0, hi1]; exact hp
          · rw [hi1', hi2]; exact hlast
        · intro w₁ hw₁ w₂ hw₂ hpref
          obtain ⟨_, hlast1⟩ := (Finset.mem_filter.mp hw₁).2.2
          obtain ⟨_, hlast2⟩ := (Finset.mem_filter.mp hw₂).2.2
          funext idx
          by_cases hlt : idx.val < k + 1
          · exact congrFun hpref ⟨idx.val, hlt⟩
          · have hieq : idx.val = k + 1 := by omega
            have hi1 : (⟨k + 2 - 2, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
            have hi2 : (⟨k + 2 - 1, by omega⟩ : Fin (k + 2)) = idx := Fin.ext (by dsimp; omega)
            rw [hi1, hi2] at hlast1 hlast2
            have hk : w₁ ⟨k, by omega⟩ = w₂ ⟨k, by omega⟩ := congrFun hpref ⟨k, by omega⟩
            rw [← hlast1, ← hlast2, hk]
        · intro p hp
          obtain ⟨hpL, hpnp⟩ := (Finset.mem_filter.mp hp).2
          let a := p ⟨k, Nat.lt_succ_self k⟩
          refine ⟨snocWord p a, ?_, by funext i; exact snocWord_cast p a i⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(noTripleWord_snoc_iff p a).mpr ⟨hpL, ?_⟩, ?_⟩
          · rintro ⟨hk2, h1, _⟩; exact hpnp ⟨hk2, h1⟩
          · exact (endsWithPair_snoc_iff p a).mpr ⟨Nat.succ_pos k, rfl⟩
      constructor
      · rw [hcard_single, ih1, ih2, Nat.fib_add_two]; ring
      · rw [hcard_pair, ih1]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hdisj : (Finset.univ.filter (NoTripleWord (n := k + 1))).card =
      (Finset.univ.filter (fun w : Fin (k + 1) → Bool =>
        NoTripleWord w ∧ ¬ EndsWithPair w)).card +
      (Finset.univ.filter (fun w : Fin (k + 1) → Bool =>
        NoTripleWord w ∧ EndsWithPair w)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_filter]; intro w _ h1 h2; exact h1.2 h2.2
  rw [hdisj, (hboth k).1, (hboth k).2, Nat.fib_add_two]
  ring

/-! ### Closed Shift-Invariant `000`/`111`-Free & Full-Shift Exclusions for `{12, 21}^ℕ` / `9/8` -/

/-- Factor-closed finite language for `NoTripleRunsSubshift L₀`: binary words avoiding `000`, `111`,
and every length-`2L` factor (`L ≥ L₀`) with `cantorReconHeight ≤ (3/2)^L`. -/
def NoTripleLang (L₀ : ℕ) (n : ℕ) (w : Fin n → Bool) : Prop :=
  NoTripleWord w ∧
  ∀ L : ℕ, L₀ ≤ L → ∀ s : ℕ, (hs : s + 2 * L ≤ n) →
    (3 / 2 : ℝ) ^ L < (cantorReconHeight (padBoolWord (fun i : Fin (2 * L) => w ⟨s + i.val, by omega⟩)) L : ℝ)

lemma noTripleLang_factor_closed (L₀ : ℕ) : IsFactorClosed (NoTripleLang L₀) := by
  intro n s m hsm u ⟨hnt, hforb⟩
  refine ⟨fun i hi => ?_, fun L hL t ht => ?_⟩
  · have h := hnt (s + i) (by omega)
    simpa [Nat.add_assoc] using h
  · have h := hforb L hL (s + t) (by omega)
    convert h using 4
    funext i
    simp [Nat.add_assoc]

/-- Closed, shift-invariant `000`/`111`-free subshift `X_{L₀}` on `ℕ → ℕ` (binary sequences
forbidding `000`, `111`, and every `L ≥ L₀` factor with `H_L ≤ (3/2)^L`). -/
def NoTripleRunsSubshift (L₀ : ℕ) : Set (ℕ → ℕ) :=
  { b | (∀ n, b n ≤ 1) ∧
    (∀ n, ¬ (b n = b (n + 1) ∧ b (n + 1) = b (n + 2))) ∧
    (∀ i : ℕ, ∀ L : ℕ, L₀ ≤ L → (3 / 2 : ℝ) ^ L < (cantorReconHeight (shiftSeq b i) L : ℝ)) }

/-- Convert a `Bool`-valued infinite sequence to `{0, 1}` in `ℕ → ℕ`. -/
def boolSeqToNat (x : ℕ → Bool) (i : ℕ) : ℕ := if x i then 1 else 0

lemma subshift_noTripleLang_mem (L₀ : ℕ) {x : ℕ → Bool} (hx : x ∈ SubshiftOf (NoTripleLang L₀)) :
    boolSeqToNat x ∈ NoTripleRunsSubshift L₀ := by
  refine ⟨fun n => by unfold boolSeqToNat; split_ifs <;> omega, ?_, ?_⟩
  · intro n ⟨h1, h2⟩
    have hnt := (hx (n + 3)).1 n (by omega)
    apply hnt
    unfold boolSeqToNat at h1 h2
    cases a : x n <;> cases b : x (n + 1) <;> cases c : x (n + 2) <;> simp_all
  · intro i L hL
    have hf := (hx (i + 2 * L)).2 L hL i le_rfl
    have hcongr : cantorReconHeight
        (padBoolWord (fun j : Fin (2 * L) => x (i + j.val))) L =
        cantorReconHeight (shiftSeq (boolSeqToNat x) i) L := by
      apply cantorReconHeight_congr
      intro j hj
      simp [padBoolWord, hj, shiftSeq, boolSeqToNat]
    rwa [← hcongr]

/-- Every positive integer `8 u_{n+1} = 9 u_n + b_n` orbit has `CantorRational b`. -/
theorem nine_eighths_orbit_is_cantorRational {u b : ℕ → ℕ}
    (hrec : ∀ n, 8 * u (n + 1) = 9 * u n + b n) :
    CantorRational b := by
  have hiter : ∀ n : ℕ, 8 ^ n * u n = 9 ^ n * u 0 + cantorPoly b 0 n := by
    intro n
    induction n with
    | zero => simp [cantorPoly]
    | succ n ih =>
      calc 8 ^ (n + 1) * u (n + 1) = 8 ^ n * (8 * u (n + 1)) := by rw [pow_succ]; ring
        _ = 8 ^ n * (9 * u n + b n) := by rw [hrec n]
        _ = 9 * (8 ^ n * u n) + b n * 8 ^ n := by ring
        _ = 9 * (9 ^ n * u 0 + cantorPoly b 0 n) + b n * 8 ^ n := by rw [ih]
        _ = 9 ^ (n + 1) * u 0 + cantorPoly b 0 (n + 1) := by simp [cantorPoly, pow_succ']; ring
  refine ⟨(u 0 : ℤ), 1, by decide, fun n => ?_⟩
  refine ⟨(u n : ℤ), ?_⟩
  have hZ : (8 : ℤ) ^ n * (u n : ℤ) = (9 : ℤ) ^ n * (u 0 : ℤ) + (cantorPoly b 0 n : ℤ) := by
    exact_mod_cast hiter n
  simp only [Nat.cast_one, mul_one]
  linarith

/-- Any `b` satisfying `∀ L ≥ L₀, lam^L < cantorReconHeight b L` with `9/8 < lam` cannot be
`CantorRational b` (and therefore excludes ALL integer `9/8` and `{12, 21}^ℕ` Collatz orbits). -/
theorem cantor_height_lb_excludes_rational {b : ℕ → ℕ} (hb : ∀ i, b i ≤ 1)
    {lam : ℝ} (hlam : (9 / 8 : ℝ) < lam) {L₀ : ℕ}
    (hlb : ∀ L : ℕ, L₀ ≤ L → lam ^ L < (cantorReconHeight b L : ℝ)) :
    ¬ CantorRational b := by
  intro hrat
  obtain ⟨C, hCpos, hCb⟩ := (nine_eighths_crt_dichotomy b hb).1 hrat
  have hlam_pos : 0 < lam := by linarith
  have hq_lt : (9 / 8 : ℝ) / lam < 1 := (div_lt_one hlam_pos).mpr hlam
  have htend : Tendsto (fun L : ℕ => ((9 / 8 : ℝ) / lam) ^ L) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt
  obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp htend) (1 / C) (by positivity)
  set L := max L₀ L₁
  have hsmall := hL₁ L (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_pow] at hsmall
  have hC_lt : C * (9 / 8 : ℝ) ^ L < lam ^ L := by
    have hlamL : 0 < lam ^ L := pow_pos hlam_pos L
    rw [div_lt_div_iff₀ hlamL hCpos] at hsmall
    linarith
  have hup := hCb L
  have hlow := hlb L (le_max_left _ _)
  linarith

/-- Weighted suffix-subtraction step for `NoTripleLang L₀`. -/
private lemma noTripleLang_weighted_step (L₀ : ℕ) (hL₀ : 1 ≤ L₀) (n : ℕ) (hn : 1 ≤ n) :
    let A : ℕ → ℝ := fun k => ∑ w ∈ Finset.univ.filter (NoTripleLang L₀ k), goldenWeight w
    goldenPhi * A (n - 1) -
      ∑ L ∈ Finset.Icc L₀ (n / 2),
        (goldenPhi * (3 * (9 / 4 : ℝ) ^ L)) * A (n - 2 * L) ≤ A n := by
  intro A
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- Total weight of 1-bit NoTripleWord extensions of NoTripleLang L₀ m equals φ * A m
  let Ext : Finset (Fin (m + 1) → Bool) :=
    Finset.univ.filter (fun u =>
      NoTripleLang L₀ m (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ∧ NoTripleWord u)
  have hExt_weight : ∑ u ∈ Ext, goldenWeight u = goldenPhi * A m := by
    let e := snocEquiv Bool m
    have h1 : ∑ u ∈ Ext, goldenWeight u =
        ∑ p : (Fin m → Bool) × Bool,
          if NoTripleLang L₀ m p.1 ∧ NoTripleWord (snocWord p.1 p.2) then
            goldenWeight (snocWord p.1 p.2) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun u _ => e.symm u) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [Ext, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, snocEquiv]
        have hrew : snocWord (fun i : Fin m => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            (u ⟨m, Nat.lt_succ_self m⟩) = u := e.right_inv u
        simpa [hrew] using hu
      · intro u₁ _ u₂ _ h; exact e.symm.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e p, ?_, e.left_inv p⟩
        simp only [Ext, Finset.mem_filter, Finset.mem_univ, true_and]
        have hpref : (fun i : Fin m => e p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = p.1 := by
          funext i; exact snocWord_cast p.1 p.2 i
        exact ⟨by rw [hpref]; exact hp.1, hp.2⟩
      · intro u _
        have hrew : snocWord (e.symm u).1 (e.symm u).2 = u := e.right_inv u
        rw [hrew]
    rw [h1, Fintype.sum_prod_type]
    have h2 : ∑ w : Fin m → Bool, ∑ a : Bool,
        (if NoTripleLang L₀ m w ∧ NoTripleWord (snocWord w a) then goldenWeight (snocWord w a) else 0) =
        ∑ w ∈ Finset.univ.filter (NoTripleLang L₀ m), goldenPhi * goldenWeight w := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : NoTripleLang L₀ m w
      · simp only [hw, true_and, ↓reduceIte]
        exact sum_goldenWeight_snoc hw.1
      · simp [hw]
    rw [h2, ← Finset.mul_sum]
  -- Every u ∈ Ext \ NoTripleLang (m+1) ends in a newly forbidden length-2L suffix (L₀ ≤ L ≤ (m+1)/2)
  let Legal : Finset (Fin (m + 1) → Bool) := Finset.univ.filter (NoTripleLang L₀ (m + 1))
  have hLegal_sub : Legal ⊆ Ext := by
    intro u hu
    have huL := (Finset.mem_filter.mp hu).2
    simp only [Ext, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, huL.1⟩
    have h := noTripleLang_factor_closed L₀ (n := m + 1) (s := 0) (m := m) (by omega) u huL
    convert h using 1
    funext i; simp
  let BadL : ℕ → Finset (Fin (m + 1) → Bool) := fun L =>
    Ext.filter (fun u =>
      ∃ h2L : 2 * L ≤ m + 1,
        (cantorReconHeight (padBoolWord (fun i : Fin (2 * L) =>
          u ⟨m + 1 - 2 * L + i.val, by omega⟩)) L : ℝ) ≤ (3 / 2 : ℝ) ^ L)
  have hDiff_sub : Ext \ Legal ⊆ (Finset.Icc L₀ ((m + 1) / 2)).biUnion BadL := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    have huExt := (Finset.mem_filter.mp hu.1).2
    have hnotL : ¬ NoTripleLang L₀ (m + 1) u := by
      intro h; exact hu.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    unfold NoTripleLang at hnotL
    push Not at hnotL
    obtain ⟨L, hL, s, hs, hbad⟩ := hnotL huExt.2
    have hs_eq : s + 2 * L = m + 1 := by
      by_contra hne
      have hslt : s + 2 * L ≤ m := by omega
      have hok := huExt.1.2 L hL s hslt
      have hcongr : padBoolWord (fun i : Fin (2 * L) => u ⟨s + i.val, by omega⟩) =
          padBoolWord (fun i : Fin (2 * L) => (fun j : Fin m => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
            ⟨s + i.val, by omega⟩) := rfl
      linarith
    have hs_val : s = m + 1 - 2 * L := by omega
    refine Finset.mem_biUnion.mpr ⟨L, Finset.mem_Icc.mpr ⟨hL, by omega⟩, ?_⟩
    simp only [BadL, Finset.mem_filter]
    refine ⟨hu.1, by omega, ?_⟩
    convert hbad using 4
    funext i; congr 1; exact Fin.ext (by dsimp; omega)
  have hwt_diff : ∑ u ∈ Ext, goldenWeight u - ∑ u ∈ Legal, goldenWeight u ≤
      ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), ∑ u ∈ BadL L, goldenWeight u := by
    have hsdiff : ∑ u ∈ Ext, goldenWeight u - ∑ u ∈ Legal, goldenWeight u =
        ∑ u ∈ Ext \ Legal, goldenWeight u := by
      have := Finset.sum_sdiff hLegal_sub (f := goldenWeight)
      linarith
    rw [hsdiff]
    calc ∑ u ∈ Ext \ Legal, goldenWeight u
        ≤ ∑ u ∈ (Finset.Icc L₀ ((m + 1) / 2)).biUnion BadL, goldenWeight u :=
          Finset.sum_le_sum_of_subset_of_nonneg hDiff_sub (fun u _ _ => by linarith [goldenWeight_ge_one u])
      _ ≤ ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), ∑ u ∈ BadL L, goldenWeight u :=
          finset_sum_biUnion_le _ _ goldenWeight (fun u => by linarith [goldenWeight_ge_one u])
  -- Bound ∑_{u ∈ BadL L} goldenWeight u ≤ φ * (3 * (9/4)^L) * A (m + 1 - 2L)
  have hBadL_bound : ∀ L ∈ Finset.Icc L₀ ((m + 1) / 2),
      ∑ u ∈ BadL L, goldenWeight u ≤ (goldenPhi * (3 * (9 / 4 : ℝ) ^ L)) * A (m + 1 - 2 * L) := by
    intro L hL
    have hL_ge : L₀ ≤ L := (Finset.mem_Icc.mp hL).1
    have h2L_le : 2 * L ≤ m + 1 := by have := (Finset.mem_Icc.mp hL).2; omega
    set k := m + 1 - 2 * L
    set H : ℕ := 3 ^ L / 2 ^ L
    let Pref : Finset (Fin k → Bool) := Finset.univ.filter (NoTripleLang L₀ k)
    let Forb : Finset (Fin (2 * L) → Bool) :=
      Finset.univ.filter (fun v => cantorReconHeight (padBoolWord v) L ≤ H)
    -- Inject BadL L into Pref ×ˢ Forb
    let split : (Fin (m + 1) → Bool) → (Fin k → Bool) × (Fin (2 * L) → Bool) :=
      fun u => (fun i => u ⟨i.val, by omega⟩, fun j => u ⟨k + j.val, by omega⟩)
    have hmaps : ∀ u ∈ BadL L, split u ∈ Pref ×ˢ Forb := by
      intro u hu
      have huExt := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      obtain ⟨_, hbad⟩ := (Finset.mem_filter.mp hu).2
      simp only [Pref, Forb, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · have hk_le : k ≤ m := by omega
        have h := noTripleLang_factor_closed L₀ (n := m) (s := 0) (m := k) (by omega)
          (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) huExt.1
        convert h using 1
        funext i; simp [split]
      · -- Convert (cantorReconHeight : ℝ) ≤ (3/2)^L into ℕ ≤ 3^L / 2^L
        have hmul : (cantorReconHeight (padBoolWord (fun j : Fin (2 * L) => u ⟨k + j.val, by omega⟩)) L : ℝ) *
            (2 : ℝ) ^ L ≤ (3 : ℝ) ^ L := by
          rw [div_pow, le_div_iff₀ (by positivity)] at hbad
          exact hbad
        have hnat : cantorReconHeight (padBoolWord (fun j : Fin (2 * L) => u ⟨k + j.val, by omega⟩)) L *
            2 ^ L ≤ 3 ^ L := by exact_mod_cast hmul
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr hnat
    have hinj : Set.InjOn split (BadL L) := by
      intro u₁ _ u₂ _ heq
      funext idx
      by_cases hlt : idx.val < k
      · exact congrFun (congrArg Prod.fst heq) ⟨idx.val, hlt⟩
      · have h := congrFun (congrArg Prod.snd heq) ⟨idx.val - k, by omega⟩
        have hidx : k + (idx.val - k) = idx.val := by omega
        simpa [split, hidx] using h
    have hcard_forb : Forb.card ≤ 3 * H ^ 2 := cantor_forbidden_word_card_le L H
    have hH_le : (H : ℝ) ≤ (3 / 2 : ℝ) ^ L := by
      have hmul : H * 2 ^ L ≤ 3 ^ L := Nat.div_mul_le_self (3 ^ L) (2 ^ L)
      have hR : (H : ℝ) * (2 : ℝ) ^ L ≤ (3 : ℝ) ^ L := by exact_mod_cast hmul
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact hR
    have hForb_R : (Forb.card : ℝ) ≤ 3 * (9 / 4 : ℝ) ^ L := by
      have h1 : (Forb.card : ℝ) ≤ 3 * (H : ℝ) ^ 2 := by exact_mod_cast hcard_forb
      have h2 : (H : ℝ) ^ 2 ≤ ((3 / 2 : ℝ) ^ L) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le 2
      have h3 : ((3 / 2 : ℝ) ^ L) ^ 2 = (9 / 4 : ℝ) ^ L := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      linarith
    -- Every u ∈ BadL L has goldenWeight u ≤ φ ≤ φ * goldenWeight (split u).1
    have hsum_step : ∑ u ∈ BadL L, goldenWeight u ≤
        ∑ x ∈ Pref ×ˢ Forb, goldenPhi * goldenWeight x.1 := by
      calc ∑ u ∈ BadL L, goldenWeight u
          ≤ ∑ u ∈ BadL L, goldenPhi * goldenWeight (split u).1 := by
            apply Finset.sum_le_sum
            intro u _
            calc goldenWeight u ≤ goldenPhi := goldenWeight_le_phi (Nat.succ_pos m) u
              _ = goldenPhi * 1 := (mul_one _).symm
              _ ≤ goldenPhi * goldenWeight (split u).1 :=
                  mul_le_mul_of_nonneg_left (goldenWeight_ge_one _) (le_of_lt goldenPhi_pos)
        _ = ∑ x ∈ (BadL L).image split, goldenPhi * goldenWeight x.1 := by
            rw [Finset.sum_image (fun u₁ hu₁ u₂ hu₂ h => hinj hu₁ hu₂ h)]
        _ ≤ ∑ x ∈ Pref ×ˢ Forb, goldenPhi * goldenWeight x.1 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro x hx
              rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
              exact hmaps u hu
            · intro x _ _
              exact mul_nonneg (le_of_lt goldenPhi_pos) (by linarith [goldenWeight_ge_one x.1])
    have hprod_eq : ∑ x ∈ Pref ×ˢ Forb, goldenPhi * goldenWeight x.1 =
        (goldenPhi * (Forb.card : ℝ)) * A k := by
      rw [Finset.sum_product]
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp only [A, Pref]
      ring
    have hAk_nn : 0 ≤ A k :=
      Finset.sum_nonneg (fun w _ => by linarith [goldenWeight_ge_one w])
    calc ∑ u ∈ BadL L, goldenWeight u
        ≤ (goldenPhi * (Forb.card : ℝ)) * A k := by rw [← hprod_eq]; exact hsum_step
      _ ≤ (goldenPhi * (3 * (9 / 4 : ℝ) ^ L)) * A k := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hForb_R (le_of_lt goldenPhi_pos)) hAk_nn
  have hsum_bad : ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), ∑ u ∈ BadL L, goldenWeight u ≤
      ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), (goldenPhi * (3 * (9 / 4 : ℝ) ^ L)) * A (m + 1 - 2 * L) :=
    Finset.sum_le_sum hBadL_bound
  have hA_legal : A (m + 1) = ∑ u ∈ Legal, goldenWeight u := rfl
  linarith

/-- **Pillar 1A Flagship (`no_nine_eighths_orbit_without_triple_runs`):**
1. Exact Fibonacci word count `|NoTripleWords n| = 2 * Nat.fib (n + 1)` (`n ≥ 1`).
2. For every `L₀`, `NoTripleRunsSubshift L₀` is closed (cylinder-complement), shift-invariant,
   `000`/`111`-free, and excludes EVERY `CantorRational b`, EVERY integer `8 u_{n+1} = 9 u_n + b_n`
   orbit, and EVERY positive paired `{12, 21}^ℕ` Collatz orbit on frozen `Collatz.iter`.
3. For EVERY `r` with `3 / 2 < r < φ = (1 + √5) / 2`, there exists `L₀` such that EVERY length-`m`
   true infinite-orbit prefix set of `NoTripleRunsSubshift L₀` has cardinality `≥ r^m`
   (topological entropy arbitrarily close to `log₂ φ ≈ 0.69424`). -/
theorem no_nine_eighths_orbit_without_triple_runs :
    (∀ n : ℕ, 1 ≤ n → (Finset.univ.filter (NoTripleWord (n := n))).card = 2 * Nat.fib (n + 1)) ∧
    (∀ L₀ : ℕ,
      (∀ b ∈ NoTripleRunsSubshift L₀, shiftSeq b 1 ∈ NoTripleRunsSubshift L₀) ∧
      (∀ b ∉ NoTripleRunsSubshift L₀, ∃ N : ℕ, ∀ b', (∀ i < N, b' i = b i) → b' ∉ NoTripleRunsSubshift L₀) ∧
      (∀ b ∈ NoTripleRunsSubshift L₀,
        ¬ CantorRational b ∧
        ¬ ∃ u : ℕ → ℕ, (∀ n, 3 ≤ u n) ∧ (∀ n, 8 * u (n + 1) = 9 * u n + b n) ∧
          (∀ n, Collatz.iter 5 (2 * u n - 5) = 2 * u (n + 1) - 5))) ∧
    (∀ r : ℝ, (3 / 2 : ℝ) < r → r < goldenPhi →
      ∃ L₀ : ℕ, (NoTripleRunsSubshift L₀).Nonempty ∧
        ∀ m : ℕ, r ^ m ≤ ((ExtendiblePrefix (NoTripleLang L₀) m).card : ℝ)) := by
  refine ⟨noTripleRuns_word_count_eq_two_fib, ?_, ?_⟩
  · intro L₀
    refine ⟨?_, ?_, ?_⟩
    · -- Shift invariance
      intro b ⟨hb, hnt, hlb⟩
      refine ⟨fun n => hb (1 + n), fun n => ?_, fun i L hL => ?_⟩
      · have := hnt (1 + n); simpa [shiftSeq, Nat.add_assoc] using this
      · have := hlb (1 + i) L hL
        have hsh : shiftSeq (shiftSeq b 1) i = shiftSeq b (1 + i) := by
          funext j; simp [shiftSeq, Nat.add_assoc]
        rwa [hsh]
    · -- Cylinder closedness
      intro b hbnot
      unfold NoTripleRunsSubshift at hbnot
      simp only [Set.mem_ofPred_eq, not_and, not_forall, not_lt] at hbnot
      by_cases hbit : ∀ n, b n ≤ 1
      · by_cases hnt : ∀ n, ¬ (b n = b (n + 1) ∧ b (n + 1) = b (n + 2))
        · obtain ⟨i, L, hL, hle⟩ := hbnot hbit (fun n h1 h2 => hnt n ⟨h1, h2⟩)
          refine ⟨i + 2 * L, fun b' hagree hmem => ?_⟩
          have hcongr : cantorReconHeight (shiftSeq b' i) L = cantorReconHeight (shiftSeq b i) L := by
            apply cantorReconHeight_congr
            intro j hj; exact hagree (i + j) (by omega)
          have hgt := hmem.2.2 i L hL
          rw [hcongr] at hgt
          linarith
        · push Not at hnt
          obtain ⟨n, h1, h2⟩ := hnt
          refine ⟨n + 3, fun b' hagree hmem => hmem.2.1 n ?_⟩
          rw [hagree n (by omega), hagree (n + 1) (by omega), hagree (n + 2) (by omega)]
          exact ⟨h1, h2⟩
      · push Not at hbit
        obtain ⟨n, hn⟩ := hbit
        refine ⟨n + 1, fun b' hagree hmem => ?_⟩
        have := hmem.1 n; rw [hagree n (by omega)] at this; omega
    · -- Exclusion of CantorRational and all paired {12, 21}^ℕ Collatz orbits
      intro b ⟨hb, _, hlb⟩
      have hnotrat : ¬ CantorRational b :=
        cantor_height_lb_excludes_rational hb (by norm_num : (9 / 8 : ℝ) < 3 / 2)
          (fun L hL => by have := hlb 0 L hL; rwa [shiftSeq_zero_38b] at this)
      refine ⟨hnotrat, ?_⟩
      rintro ⟨u, _, hrec, _⟩
      exact hnotrat (nine_eighths_orbit_is_cantorRational hrec)
  · -- Entropy arbitrarily close to goldenPhi
    intro r hr32 hrphi
    have hr_pos : 0 < r := by linarith
    have hq_lt : (9 / 4 : ℝ) / r ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    have hq_nn : 0 ≤ (9 / 4 : ℝ) / r ^ 2 := by positivity
    set q : ℝ := (9 / 4 : ℝ) / r ^ 2
    have htend : Tendsto (fun L : ℕ => q ^ L) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
    have hε_pos : 0 < (goldenPhi - r) * (1 - q) / (3 * goldenPhi * r) := by
      have h1 : 0 < goldenPhi - r := sub_pos.mpr hrphi
      have h2 : 0 < 1 - q := sub_pos.mpr hq_lt
      have h3 : 0 < 3 * goldenPhi * r := by positivity [goldenPhi_pos]
      positivity
    obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp htend) _ hε_pos
    set L₀ : ℕ := max 1 L₁
    have hL₀_pos : 1 ≤ L₀ := le_max_left 1 L₁
    have htail : ∀ N : ℕ,
        ∑ L ∈ Finset.Icc L₀ N, (goldenPhi * (3 * (9 / 4 : ℝ) ^ L)) * (r ^ (2 * L - 1))⁻¹ ≤
          goldenPhi - r := by
      intro N
      have hterm : ∀ L ∈ Finset.Icc L₀ N,
          (goldenPhi * (3 * (9 / 4 : ℝ) ^ L)) * (r ^ (2 * L - 1))⁻¹ =
            (3 * goldenPhi * r) * q ^ L := by
        intro L hL
        have hL1 : 1 ≤ L := le_trans hL₀_pos (Finset.mem_Icc.mp hL).1
        have hpow : r ^ (2 * L) = r * r ^ (2 * L - 1) := by
          conv_lhs => rw [show 2 * L = (2 * L - 1) + 1 by omega, pow_succ']
        have hr2L : (r ^ 2) ^ L = r ^ (2 * L) := by rw [← pow_mul]
        have hqpow : q ^ L = (9 / 4 : ℝ) ^ L / r ^ (2 * L) := by
          dsimp only [q]
          rw [div_pow, hr2L]
        rw [hqpow, hpow]
        field_simp [hr_pos.ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hgeom_sum : ∑ L ∈ Finset.Icc L₀ N, q ^ L ≤ q ^ L₀ / (1 - q) := by
        by_cases hLN : L₀ ≤ N
        · have hshift : ∑ L ∈ Finset.Icc L₀ N, q ^ L =
              q ^ L₀ * ∑ j ∈ Finset.range (N + 1 - L₀), q ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun L _ => L - L₀) ?_ ?_ ?_ ?_
            · intro L hL
              have := Finset.mem_Icc.mp hL
              exact Finset.mem_range.mpr (by omega)
            · intro L₁ hL₁ L₂ hL₂ h
              have := Finset.mem_Icc.mp hL₁; have := Finset.mem_Icc.mp hL₂; omega
            · intro j hj
              refine ⟨L₀ + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
            · intro L hL
              have := Finset.mem_Icc.mp hL
              rw [← pow_add, Nat.add_sub_cancel' this.1]
          rw [hshift, geom_sum_eq (ne_of_lt hq_lt)]
          have h1mq : 0 < 1 - q := sub_pos.mpr hq_lt
          have hnum : 1 - q ^ (N + 1 - L₀) ≤ 1 := by linarith [pow_nonneg hq_nn (N + 1 - L₀)]
          have hrew : (q ^ (N + 1 - L₀) - 1) / (q - 1) = (1 - q ^ (N + 1 - L₀)) / (1 - q) := by
            field_simp [h1mq.ne', (sub_ne_zero.mpr (ne_of_lt hq_lt))]
            ring
          rw [hrew, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hq_nn L₀]) (le_of_lt h1mq)
        · have hemp : Finset.Icc L₀ N = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty]
          exact div_nonneg (pow_nonneg hq_nn L₀) (le_of_lt (sub_pos.mpr hq_lt))
      have hqL₀ := hL₁ L₀ (le_max_right 1 L₁)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nn L₀)] at hqL₀
      have h1mq : 0 < 1 - q := sub_pos.mpr hq_lt
      have h3gr : 0 < 3 * goldenPhi * r := by positivity [goldenPhi_pos]
      have hle_tail : (3 * goldenPhi * r) * (q ^ L₀ / (1 - q)) ≤ goldenPhi - r := by
        rw [← mul_div_assoc, div_le_iff₀ h1mq]
        rw [lt_div_iff₀ h3gr] at hqL₀
        linarith
      exact le_trans (mul_le_mul_of_nonneg_left hgeom_sum (le_of_lt h3gr)) hle_tail
    let A : ℕ → ℝ := fun k => ∑ w ∈ Finset.univ.filter (NoTripleLang L₀ k), goldenWeight w
    have hA0 : A 0 = 2 := by
      have heq : Finset.univ.filter (NoTripleLang L₀ 0) = Finset.univ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨fun i hi => by omega, fun L hL s hs => by omega⟩
      rw [show A 0 = ∑ w ∈ Finset.univ.filter (NoTripleLang L₀ 0), goldenWeight w from rfl, heq]
      simp [goldenWeight]
    have hA_exp := (suffix_subtraction_exp_growth A
      (fun L => goldenPhi * (3 * (9 / 4 : ℝ) ^ L)) goldenPhi r L₀ hL₀_pos
      (by rw [hA0]; norm_num) hr_pos (fun L => by positivity [goldenPhi_pos])
      (fun n hn => noTripleLang_weighted_step L₀ hL₀_pos n hn) htail).2
    have hcard_growth : ∀ n : ℕ, (1 : ℝ) * r ^ n ≤
        ((Finset.univ.filter (NoTripleLang L₀ n)).card : ℝ) := by
      intro n
      have h1 := hA_exp n
      rw [hA0] at h1
      rcases n with _ | m
      · have heq : Finset.univ.filter (NoTripleLang L₀ 0) = Finset.univ := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨fun i hi => by omega, fun L hL s hs => by omega⟩
        rw [heq]; simp
      · have hA_up : A (m + 1) ≤ goldenPhi * ((Finset.univ.filter (NoTripleLang L₀ (m + 1))).card : ℝ) := by
          calc A (m + 1) ≤ ∑ _w ∈ Finset.univ.filter (NoTripleLang L₀ (m + 1)), goldenPhi :=
                Finset.sum_le_sum (fun w _ => goldenWeight_le_phi (Nat.succ_pos m) w)
            _ = goldenPhi * ((Finset.univ.filter (NoTripleLang L₀ (m + 1))).card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hphi2 : goldenPhi ≤ 2 := by
          unfold goldenPhi
          have h5 : Real.sqrt 5 ≤ 3 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
            exact Real.sqrt_le_sqrt (by norm_num)
          linarith
        nlinarith [pow_pos hr_pos (m + 1)]
    have hext := extendible_card_ge_of_lang_growth (noTripleLang_factor_closed L₀)
      (c := 1) (r := r) (by norm_num) hr_pos hcard_growth
    refine ⟨L₀, ?_, hext⟩
    have hne0 : (ExtendiblePrefix (NoTripleLang L₀) 0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h0 := hext 0
      rw [hemp, Finset.card_empty] at h0
      norm_num at h0
    obtain ⟨w0, hw0⟩ := hne0
    obtain ⟨x, hx, _⟩ := (Finset.mem_filter.mp hw0).2
    exact ⟨boolSeqToNat x, subshift_noTripleLang_mem L₀ hx⟩

/-! ### Pillar 1B — Active Push on `{12, 21}^ℕ` / `9/8` Beyond Wave 33A (`→ 1` bit/symbol & Concrete `> 0.992` Certificate!) -/

/-- Factor-closed finite language for the full-shift `9/8` CRT exclusion `FullShiftLang lam L₀`. -/
def FullShiftLang (lam : ℝ) (L₀ : ℕ) (n : ℕ) (w : Fin n → Bool) : Prop :=
  ∀ L : ℕ, L₀ ≤ L → ∀ s : ℕ, (hs : s + 2 * L ≤ n) →
    lam ^ L < (cantorReconHeight (padBoolWord (fun i : Fin (2 * L) => w ⟨s + i.val, by omega⟩)) L : ℝ)

lemma fullShiftLang_factor_closed (lam : ℝ) (L₀ : ℕ) : IsFactorClosed (FullShiftLang lam L₀) := by
  intro n s m hsm u hforb L hL t ht
  have h := hforb L hL (s + t) (by omega)
  convert h using 4
  funext i; simp [Nat.add_assoc]

/-- Closed, shift-invariant full-shift `9/8` CRT exclusion subshift on `ℕ → ℕ`. -/
def FullShiftNineEighthsExclusion (lam : ℝ) (L₀ : ℕ) : Set (ℕ → ℕ) :=
  { b | (∀ n, b n ≤ 1) ∧
    (∀ i : ℕ, ∀ L : ℕ, L₀ ≤ L → lam ^ L < (cantorReconHeight (shiftSeq b i) L : ℝ)) }

lemma subshift_fullShiftLang_mem (lam : ℝ) (L₀ : ℕ) {x : ℕ → Bool}
    (hx : x ∈ SubshiftOf (FullShiftLang lam L₀)) :
    boolSeqToNat x ∈ FullShiftNineEighthsExclusion lam L₀ := by
  refine ⟨fun n => by unfold boolSeqToNat; split_ifs <;> omega, fun i L hL => ?_⟩
  have hf := hx (i + 2 * L) L hL i le_rfl
  have hcongr : cantorReconHeight (padBoolWord (fun j : Fin (2 * L) => x (i + j.val))) L =
      cantorReconHeight (shiftSeq (boolSeqToNat x) i) L := by
    apply cantorReconHeight_congr
    intro j hj; simp [padBoolWord, hj, shiftSeq, boolSeqToNat]
  rwa [← hcongr]

/-- Unweighted suffix-subtraction step for `FullShiftLang lam L₀`. -/
private lemma fullShiftLang_card_step (lam : ℝ) (hlam : 0 < lam) (L₀ : ℕ) (hL₀ : 1 ≤ L₀) (m : ℕ) :
    2 * ((Finset.univ.filter (FullShiftLang lam L₀ m)).card : ℝ) -
      ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2),
        (3 * (lam ^ 2) ^ L) * ((Finset.univ.filter (FullShiftLang lam L₀ (m + 1 - 2 * L))).card : ℝ) ≤
      ((Finset.univ.filter (FullShiftLang lam L₀ (m + 1))).card : ℝ) := by
  let Ext : Finset (Fin (m + 1) → Bool) :=
    Finset.univ.filter (fun u =>
      FullShiftLang lam L₀ m (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
  have hExt_card : (Ext.card : ℝ) = 2 * ((Finset.univ.filter (FullShiftLang lam L₀ m)).card : ℝ) := by
    let e := snocEquiv Bool m
    have hnat : Ext.card = 2 * (Finset.univ.filter (FullShiftLang lam L₀ m)).card := by
      have hbij : Ext.card = ((Finset.univ.filter (FullShiftLang lam L₀ m)) ×ˢ
          (Finset.univ : Finset Bool)).card := by
        refine Finset.card_bij (fun u _ => e.symm u) ?_ ?_ ?_
        · intro u hu
          simp only [Ext, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          simp [e, snocEquiv, hu]
        · intro u₁ _ u₂ _ h; exact e.symm.injective h
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
          refine ⟨e p, ?_, e.left_inv p⟩
          simp only [Ext, Finset.mem_filter, Finset.mem_univ, true_and]
          have hpref : (fun i : Fin m => e p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = p.1 := by
            funext i; exact snocWord_cast p.1 p.2 i
          rw [hpref]; exact hp
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    exact_mod_cast hnat
  let Legal : Finset (Fin (m + 1) → Bool) := Finset.univ.filter (FullShiftLang lam L₀ (m + 1))
  have hLegal_sub : Legal ⊆ Ext := by
    intro u hu
    simp only [Ext, Finset.mem_filter, Finset.mem_univ, true_and]
    have h := fullShiftLang_factor_closed lam L₀ (n := m + 1) (s := 0) (m := m) (by omega) u
      (Finset.mem_filter.mp hu).2
    convert h using 1
    funext i; congr 1; exact Fin.ext (by dsimp; omega)
  let BadL : ℕ → Finset (Fin (m + 1) → Bool) := fun L =>
    Ext.filter (fun u =>
      ∃ h2L : 2 * L ≤ m + 1,
        (cantorReconHeight (padBoolWord (fun i : Fin (2 * L) =>
          u ⟨m + 1 - 2 * L + i.val, by omega⟩)) L : ℝ) ≤ lam ^ L)
  have hDiff_sub : Ext \ Legal ⊆ (Finset.Icc L₀ ((m + 1) / 2)).biUnion BadL := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    have huExt := (Finset.mem_filter.mp hu.1).2
    have hnotL : ¬ FullShiftLang lam L₀ (m + 1) u := by
      intro h; exact hu.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    unfold FullShiftLang at hnotL
    push Not at hnotL
    obtain ⟨L, hL, s, hs, hbad⟩ := hnotL
    have hs_eq : s + 2 * L = m + 1 := by
      by_contra hne
      have hok := huExt L hL s (by omega)
      linarith
    refine Finset.mem_biUnion.mpr ⟨L, Finset.mem_Icc.mpr ⟨hL, by omega⟩, ?_⟩
    simp only [BadL, Finset.mem_filter]
    refine ⟨hu.1, by omega, ?_⟩
    convert hbad using 4
    funext i; congr 1; exact Fin.ext (by dsimp; omega)
  have hcard_diff : (Ext.card : ℝ) - (Legal.card : ℝ) ≤
      ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), ((BadL L).card : ℝ) := by
    have hnat : Ext.card - Legal.card ≤ ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), (BadL L).card := by
      rw [← Finset.card_sdiff_of_subset hLegal_sub]
      exact le_trans (Finset.card_le_card hDiff_sub) Finset.card_biUnion_le
    have hle : Legal.card ≤ Ext.card := Finset.card_le_card hLegal_sub
    have hR : ((Ext.card - Legal.card : ℕ) : ℝ) ≤
        ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), ((BadL L).card : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub hle] at hR
    exact hR
  have hBadL_bound : ∀ L ∈ Finset.Icc L₀ ((m + 1) / 2),
      ((BadL L).card : ℝ) ≤
        (3 * (lam ^ 2) ^ L) * ((Finset.univ.filter (FullShiftLang lam L₀ (m + 1 - 2 * L))).card : ℝ) := by
    intro L hL
    have hL_ge : L₀ ≤ L := (Finset.mem_Icc.mp hL).1
    have h2L_le : 2 * L ≤ m + 1 := by have := (Finset.mem_Icc.mp hL).2; omega
    set k := m + 1 - 2 * L
    set H : ℕ := Nat.floor (lam ^ L)
    let Pref : Finset (Fin k → Bool) := Finset.univ.filter (FullShiftLang lam L₀ k)
    let Forb : Finset (Fin (2 * L) → Bool) :=
      Finset.univ.filter (fun v => cantorReconHeight (padBoolWord v) L ≤ H)
    let split : (Fin (m + 1) → Bool) → (Fin k → Bool) × (Fin (2 * L) → Bool) :=
      fun u => (fun i => u ⟨i.val, by omega⟩, fun j => u ⟨k + j.val, by omega⟩)
    have hmaps : ∀ u ∈ BadL L, split u ∈ Pref ×ˢ Forb := by
      intro u hu
      have huExt := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      obtain ⟨_, hbad⟩ := (Finset.mem_filter.mp hu).2
      simp only [Pref, Forb, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, Nat.le_floor hbad⟩
      have h := fullShiftLang_factor_closed lam L₀ (n := m) (s := 0) (m := k) (by omega)
        (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) huExt
      convert h using 1
      funext i; simp [split]
    have hinj : Set.InjOn split (BadL L) := by
      intro u₁ _ u₂ _ heq
      funext idx
      by_cases hlt : idx.val < k
      · exact congrFun (congrArg Prod.fst heq) ⟨idx.val, hlt⟩
      · have h := congrFun (congrArg Prod.snd heq) ⟨idx.val - k, by omega⟩
        have hidx : k + (idx.val - k) = idx.val := by omega
        simpa [split, hidx] using h
    have hcard_le := Finset.card_le_card_of_injOn split hmaps hinj
    rw [Finset.card_product] at hcard_le
    have hForb_le : Forb.card ≤ 3 * H ^ 2 := cantor_forbidden_word_card_le L H
    have hH_le : (H : ℝ) ≤ lam ^ L := Nat.floor_le (by positivity)
    have hForb_R : (Forb.card : ℝ) ≤ 3 * (lam ^ 2) ^ L := by
      have h1 : (Forb.card : ℝ) ≤ 3 * (H : ℝ) ^ 2 := by exact_mod_cast hForb_le
      have h2 : (H : ℝ) ^ 2 ≤ (lam ^ L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le 2
      have h3 : (lam ^ L) ^ 2 = (lam ^ 2) ^ L := by rw [← pow_mul, mul_comm, pow_mul]
      linarith
    have hR : ((BadL L).card : ℝ) ≤ (Pref.card : ℝ) * (Forb.card : ℝ) := by exact_mod_cast hcard_le
    have hPref_nn : (0 : ℝ) ≤ (Pref.card : ℝ) := Nat.cast_nonneg _
    calc ((BadL L).card : ℝ) ≤ (Pref.card : ℝ) * (Forb.card : ℝ) := hR
      _ ≤ (Pref.card : ℝ) * (3 * (lam ^ 2) ^ L) := mul_le_mul_of_nonneg_left hForb_R hPref_nn
      _ = (3 * (lam ^ 2) ^ L) * (Pref.card : ℝ) := by ring
  have hsum_bad : ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), ((BadL L).card : ℝ) ≤
      ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2),
        (3 * (lam ^ 2) ^ L) * ((Finset.univ.filter (FullShiftLang lam L₀ (m + 1 - 2 * L))).card : ℝ) :=
    Finset.sum_le_sum hBadL_bound
  linarith

/-- Helper: given `lam > 0`, `lam < r < 2`, and `L₀ ≥ 1` satisfying the explicit geometric tail
inequality `3 * r * ((lam / r)^2)^L₀ / (1 - (lam / r)^2) ≤ 2 - r`, EVERY length-`m` true
infinite-orbit prefix set of `FullShiftLang lam L₀` has cardinality `≥ r^m`. -/
theorem fullShiftLang_prefix_growth_of_tail {lam r : ℝ} (hlam : 0 < lam) (hlr : lam < r)
    (hr2 : r < 2) {L₀ : ℕ} (hL₀ : 1 ≤ L₀)
    (htail_cert : 3 * r * ((lam ^ 2 / r ^ 2) ^ L₀ / (1 - lam ^ 2 / r ^ 2)) ≤ 2 - r) :
    (FullShiftNineEighthsExclusion lam L₀).Nonempty ∧
    ∀ m : ℕ, r ^ m ≤ ((ExtendiblePrefix (FullShiftLang lam L₀) m).card : ℝ) := by
  have hr_pos : 0 < r := by linarith
  set q : ℝ := lam ^ 2 / r ^ 2
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    dsimp only [q]
    rw [div_lt_one (by positivity)]
    nlinarith
  have htail : ∀ N : ℕ,
      ∑ L ∈ Finset.Icc L₀ N, (3 * (lam ^ 2) ^ L) * (r ^ (2 * L - 1))⁻¹ ≤ 2 - r := by
    intro N
    have hterm : ∀ L ∈ Finset.Icc L₀ N,
        (3 * (lam ^ 2) ^ L) * (r ^ (2 * L - 1))⁻¹ = (3 * r) * q ^ L := by
      intro L hL
      have hL1 : 1 ≤ L := le_trans hL₀ (Finset.mem_Icc.mp hL).1
      have hpow : r ^ (2 * L) = r * r ^ (2 * L - 1) := by
        conv_lhs => rw [show 2 * L = (2 * L - 1) + 1 by omega, pow_succ']
      have hr2L : (r ^ 2) ^ L = r ^ (2 * L) := by rw [← pow_mul]
      dsimp only [q]
      rw [div_pow, hr2L, hpow]
      field_simp [hr_pos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hgeom_sum : ∑ L ∈ Finset.Icc L₀ N, q ^ L ≤ q ^ L₀ / (1 - q) := by
      by_cases hLN : L₀ ≤ N
      · have hshift : ∑ L ∈ Finset.Icc L₀ N, q ^ L =
            q ^ L₀ * ∑ j ∈ Finset.range (N + 1 - L₀), q ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun L _ => L - L₀) ?_ ?_ ?_ ?_
          · intro L hL; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hL; omega)
          · intro L₁ hL₁ L₂ hL₂ h; have := Finset.mem_Icc.mp hL₁; have := Finset.mem_Icc.mp hL₂; omega
          · intro j hj
            refine ⟨L₀ + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
          · intro L hL
            have := Finset.mem_Icc.mp hL
            rw [← pow_add, Nat.add_sub_cancel' this.1]
        rw [hshift, geom_sum_eq (ne_of_lt hq_lt)]
        have h1mq : 0 < 1 - q := sub_pos.mpr hq_lt
        have hrew : (q ^ (N + 1 - L₀) - 1) / (q - 1) = (1 - q ^ (N + 1 - L₀)) / (1 - q) := by
          field_simp [h1mq.ne', (sub_ne_zero.mpr (ne_of_lt hq_lt))]; ring
        rw [hrew, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hq_nn L₀, pow_nonneg hq_nn (N + 1 - L₀)])
          (le_of_lt h1mq)
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        exact div_nonneg (pow_nonneg hq_nn L₀) (le_of_lt (sub_pos.mpr hq_lt))
    exact le_trans (mul_le_mul_of_nonneg_left hgeom_sum (by positivity)) htail_cert
  let A : ℕ → ℝ := fun k => ((Finset.univ.filter (FullShiftLang lam L₀ k)).card : ℝ)
  have hA0 : A 0 = 1 := by
    have heq : Finset.univ.filter (FullShiftLang lam L₀ 0) = Finset.univ := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro L hL s hs; omega
    dsimp only [A]; rw [heq]; simp
  have hgrowth := (suffix_subtraction_exp_growth A (fun L => 3 * (lam ^ 2) ^ L) 2 r L₀ hL₀
    (by rw [hA0]; norm_num) hr_pos (fun L => by positivity)
    (fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact fullShiftLang_card_step lam hlam L₀ hL₀ m) htail).2
  rw [hA0] at hgrowth
  have hext := extendible_card_ge_of_lang_growth (fullShiftLang_factor_closed lam L₀)
    (c := 1) (r := r) (by norm_num) hr_pos hgrowth
  refine ⟨?_, hext⟩
  have hne0 : (ExtendiblePrefix (FullShiftLang lam L₀) 0).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 := hext 0
    rw [hemp, Finset.card_empty] at h0
    norm_num at h0
  obtain ⟨w0, hw0⟩ := hne0
  obtain ⟨x, hx, _⟩ := (Finset.mem_filter.mp hw0).2
  exact ⟨boolSeqToNat x, subshift_fullShiftLang_mem lam L₀ hx⟩

/-- **Pillar 1B Flagship (`nine_eighths_active_push`):**
Pushes `{12, 21}^ℕ` / `9/8` confinement strictly beyond Wave 33A's `0.857`-dim non-shift-invariant
balanced-18-column exclusion to **closed, shift-invariant exclusions of arbitrarily near-full
entropy `→ 1` bit/symbol**, plus an **explicit concrete `L₀ = 10` certificate achieving `> 0.992`
bits/symbol** (`199^{1000} > 2^{992} * 100^{1000}`):
1. For every `lam > 9/8` and `L₀`, `FullShiftNineEighthsExclusion lam L₀` is closed, shift-invariant,
   and excludes every `CantorRational b`, every integer `8 u_{n+1} = 9 u_n + b_n` orbit, and every
   paired `{12, 21}^ℕ` Collatz orbit on frozen `Collatz.iter`.
2. Universal full-entropy push: for every `r < 2` (with `5/4 < r`), `∃ L₀` such that the true
   infinite-orbit prefix count of `FullShiftNineEighthsExclusion (5/4) L₀` is `≥ r^m` for all `m`.
3. Concrete `> 0.992`-entropy certificate at `lam = 5/4`, `L₀ = 10`, `r = 199/100`:
   `∀ m, (199 / 100 : ℝ)^m ≤ |ExtendiblePrefix m|` AND `2^992 * 100^1000 < 199^1000`. -/
theorem nine_eighths_active_push :
    (∀ lam : ℝ, (9 / 8 : ℝ) < lam → ∀ L₀ : ℕ,
      (∀ b ∈ FullShiftNineEighthsExclusion lam L₀,
        shiftSeq b 1 ∈ FullShiftNineEighthsExclusion lam L₀) ∧
      (∀ b ∉ FullShiftNineEighthsExclusion lam L₀,
        ∃ N : ℕ, ∀ b', (∀ i < N, b' i = b i) → b' ∉ FullShiftNineEighthsExclusion lam L₀) ∧
      (∀ b ∈ FullShiftNineEighthsExclusion lam L₀,
        ¬ CantorRational b ∧
        ¬ ∃ u : ℕ → ℕ, (∀ n, 3 ≤ u n) ∧ (∀ n, 8 * u (n + 1) = 9 * u n + b n) ∧
          (∀ n, Collatz.iter 5 (2 * u n - 5) = 2 * u (n + 1) - 5))) ∧
    (∀ r : ℝ, (5 / 4 : ℝ) < r → r < 2 →
      ∃ L₀ : ℕ, (FullShiftNineEighthsExclusion (5 / 4) L₀).Nonempty ∧
        ∀ m : ℕ, r ^ m ≤ ((ExtendiblePrefix (FullShiftLang (5 / 4) L₀) m).card : ℝ)) ∧
    ((FullShiftNineEighthsExclusion (5 / 4) 10).Nonempty ∧
      (∀ m : ℕ, (199 / 100 : ℝ) ^ m ≤ ((ExtendiblePrefix (FullShiftLang (5 / 4) 10) m).card : ℝ)) ∧
      2 ^ 992 * 100 ^ 1000 < 199 ^ 1000) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam hlam L₀
    refine ⟨?_, ?_, ?_⟩
    · intro b ⟨hb, hlb⟩
      refine ⟨fun n => hb (1 + n), fun i L hL => ?_⟩
      have := hlb (1 + i) L hL
      have hsh : shiftSeq (shiftSeq b 1) i = shiftSeq b (1 + i) := by
        funext j; simp [shiftSeq, Nat.add_assoc]
      rwa [hsh]
    · intro b hbnot
      unfold FullShiftNineEighthsExclusion at hbnot
      simp only [Set.mem_ofPred_eq, not_and, not_forall, not_lt] at hbnot
      by_cases hbit : ∀ n, b n ≤ 1
      · obtain ⟨i, L, hL, hle⟩ := hbnot hbit
        refine ⟨i + 2 * L, fun b' hagree hmem => ?_⟩
        have hcongr : cantorReconHeight (shiftSeq b' i) L = cantorReconHeight (shiftSeq b i) L := by
          apply cantorReconHeight_congr
          intro j hj; exact hagree (i + j) (by omega)
        have hgt := hmem.2 i L hL
        rw [hcongr] at hgt
        linarith
      · push Not at hbit
        obtain ⟨n, hn⟩ := hbit
        refine ⟨n + 1, fun b' hagree hmem => ?_⟩
        have := hmem.1 n; rw [hagree n (by omega)] at this; omega
    · intro b ⟨hb, hlb⟩
      have hnotrat := cantor_height_lb_excludes_rational hb hlam
        (fun L hL => by have := hlb 0 L hL; rwa [shiftSeq_zero_38b] at this)
      refine ⟨hnotrat, ?_⟩
      rintro ⟨u, _, hrec, _⟩
      exact hnotrat (nine_eighths_orbit_is_cantorRational hrec)
  · intro r h54 hr2
    set q : ℝ := (5 / 4 : ℝ) ^ 2 / r ^ 2
    have hq_nn : 0 ≤ q := by positivity
    have hq_lt : q < 1 := by dsimp only [q]; rw [div_lt_one (by positivity)]; nlinarith
    have htend : Tendsto (fun L : ℕ => q ^ L) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
    have hε : 0 < (2 - r) * (1 - q) / (3 * r) := by
      have h1 : 0 < 2 - r := sub_pos.mpr hr2
      have h2 : 0 < 1 - q := sub_pos.mpr hq_lt
      positivity
    obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp htend) _ hε
    set L₀ := max 1 L₁
    have hsmall := hL₁ L₀ (le_max_right 1 L₁)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nn L₀)] at hsmall
    have hcert : 3 * r * (q ^ L₀ / (1 - q)) ≤ 2 - r := by
      have h1mq : 0 < 1 - q := sub_pos.mpr hq_lt
      have h3r : 0 < 3 * r := by linarith
      rw [← mul_div_assoc, div_le_iff₀ h1mq]
      rw [lt_div_iff₀ h3r] at hsmall
      linarith
    exact ⟨L₀, fullShiftLang_prefix_growth_of_tail (by norm_num) h54 hr2 (le_max_left 1 L₁) hcert⟩
  · -- Concrete L₀ = 10, lam = 5/4, r = 199/100 (> 0.992 bits/symbol) certificate
    have hcert10 :
        3 * (199 / 100 : ℝ) * (((5 / 4 : ℝ) ^ 2 / (199 / 100 : ℝ) ^ 2) ^ 10 /
          (1 - (5 / 4 : ℝ) ^ 2 / (199 / 100 : ℝ) ^ 2)) ≤ 2 - 199 / 100 := by
      norm_num
    have hgrow := fullShiftLang_prefix_growth_of_tail (lam := 5 / 4) (r := 199 / 100)
      (by norm_num) (by norm_num) (by norm_num) (L₀ := 10) (by decide) hcert10
    have hbits : 2 ^ 992 * 100 ^ 1000 < 199 ^ 1000 := by
      have h1 : 2 ^ 124 * 100 ^ 125 < 199 ^ 125 := by norm_num
      have h8 := Nat.pow_lt_pow_left h1 (by decide : 8 ≠ 0)
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h8
      rw [show 124 * 8 = 992 by decide, show 125 * 8 = 1000 by decide] at h8
      exact h8
    exact ⟨hgrow.1, hgrow.2, hbits⟩

end Pillar1NineEighthsShiftExclusions

/-! ## Section 2: Pillar 2 — Near-Full Critical-Drift Entropy Arbitrary-Valuation Shift-Invariant Exclusion -/

section Pillar2CriticalDriftShiftExclusion

/-- Binary Shannon entropy `H_2(p) = -(p log p + (1 - p) log(1 - p)) / log 2` in bits. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

/-- Elementary binomial-maximum entropy lower bound (zero Stirling, zero integrals):
for `1 ≤ r < s`, `2^{s * H_2(r / s)} / (s + 1) ≤ C(s, r)`. -/
theorem choose_ge_binEntropy_div {r s : ℕ} (hr : 1 ≤ r) (hrs : r < s) :
    (2 : ℝ) ^ ((s : ℝ) * binEntropy ((r : ℝ) / (s : ℝ))) / ((s : ℝ) + 1) ≤
      (Nat.choose s r : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsr_pos : (0 : ℝ) < ((s - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - r)
  set p : ℝ := (r : ℝ) / (s : ℝ)
  have hp_pos : 0 < p := div_pos hr_pos hs_pos
  have hp_lt1 : p < 1 := (div_lt_one hs_pos).mpr (by exact_mod_cast hrs)
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have h1mp_eq : 1 - p = ((s - r : ℕ) : ℝ) / (s : ℝ) := by
    dsimp only [p]
    rw [Nat.cast_sub (le_of_lt hrs)]
    field_simp [hs_pos.ne']
  let T : ℕ → ℝ := fun k => (Nat.choose s k : ℝ) * p ^ k * (1 - p) ^ (s - k)
  -- Ratio monotonicity: T k ≤ T (k + 1) for k < r, and T (k + 1) ≤ T k for r ≤ k < s
  have hratio : ∀ k < s,
      ((k + 1 : ℕ) : ℝ) * (1 - p) * T (k + 1) = ((s - k : ℕ) : ℝ) * p * T k := by
    intro k hk
    dsimp only [T]
    have hpas : (Nat.choose s (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose s k : ℝ) * ((s - k : ℕ) : ℝ) := by
      have hnat : Nat.choose s (k + 1) * (k + 1) = Nat.choose s k * (s - k) := by
        have := Nat.choose_succ_right_eq s k
        linarith
      exact_mod_cast hnat
    have hpow1 : p ^ (k + 1) = p ^ k * p := pow_succ p k
    have hpow2 : (1 - p) ^ (s - k) = (1 - p) ^ (s - (k + 1)) * (1 - p) := by
      conv_lhs => rw [show s - k = (s - (k + 1)) + 1 by omega, pow_succ]
    rw [hpow1, hpow2]
    calc ((k + 1 : ℕ) : ℝ) * (1 - p) * ((Nat.choose s (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (s - (k + 1)))
        = ((Nat.choose s (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (p ^ k * p * ((1 - p) ^ (s - (k + 1)) * (1 - p))) := by ring
      _ = ((Nat.choose s k : ℝ) * ((s - k : ℕ) : ℝ)) * (p ^ k * p * ((1 - p) ^ (s - (k + 1)) * (1 - p))) := by rw [hpas]
      _ = ((s - k : ℕ) : ℝ) * p * ((Nat.choose s k : ℝ) * p ^ k * ((1 - p) ^ (s - (k + 1)) * (1 - p))) := by ring
  have hstep_up : ∀ k < r, T k ≤ T (k + 1) := by
    intro k hk
    have hks : k < s := lt_trans hk hrs
    have hrat := hratio k hks
    have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    have hTnn : 0 ≤ T k := by dsimp only [T]; positivity
    have hcmp : ((k + 1 : ℕ) : ℝ) * (1 - p) ≤ ((s - k : ℕ) : ℝ) * p := by
      rw [h1mp_eq]
      dsimp only [p]
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hs_pos]
      have hnat : (k + 1) * (s - r) ≤ (s - k) * r := by
        have h1 : k + 1 ≤ r := hk
        have h2 : s - r ≤ s - k := by omega
        calc (k + 1) * (s - r) ≤ r * (s - k) := Nat.mul_le_mul h1 h2
          _ = (s - k) * r := Nat.mul_comm _ _
      exact_mod_cast hnat
    have hmul : ((k + 1 : ℕ) : ℝ) * (1 - p) * T k ≤ ((k + 1 : ℕ) : ℝ) * (1 - p) * T (k + 1) := by
      rw [hrat]
      exact mul_le_mul_of_nonneg_right hcmp hTnn
    exact le_of_mul_le_mul_left hmul hden_pos
  have hstep_down : ∀ k, r ≤ k → k < s → T (k + 1) ≤ T k := by
    intro k hrk hks
    have hrat := hratio k hks
    have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    have hTnn : 0 ≤ T k := by dsimp only [T]; positivity
    have hcmp : ((s - k : ℕ) : ℝ) * p ≤ ((k + 1 : ℕ) : ℝ) * (1 - p) := by
      rw [h1mp_eq]
      dsimp only [p]
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hs_pos]
      have hnat : (s - k) * r ≤ (k + 1) * (s - r) := by
        have h1 : s - k ≤ s - r := by omega
        have h2 : r ≤ k + 1 := by omega
        calc (s - k) * r ≤ (s - r) * (k + 1) := Nat.mul_le_mul h1 h2
          _ = (k + 1) * (s - r) := Nat.mul_comm _ _
      exact_mod_cast hnat
    have hmul : ((k + 1 : ℕ) : ℝ) * (1 - p) * T (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * (1 - p) * T k := by
      rw [hrat]
      exact mul_le_mul_of_nonneg_right hcmp hTnn
    exact le_of_mul_le_mul_left hmul hden_pos
  have hT_max : ∀ k ≤ s, T k ≤ T r := by
    intro k hks
    rcases le_total k r with hkr | hrk
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkr
      induction d generalizing k with
      | zero => simp at hd; rw [hd]
      | succ d ih =>
        have hlt : k < r := by omega
        exact le_trans (hstep_up k hlt) (ih (k + 1) (by omega) (by omega) (by omega))
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrk
      induction d with
      | zero => simp
      | succ d ih =>
        have hlt : r + d < s := by omega
        exact le_trans (hstep_down (r + d) (by omega) hlt) (ih (by omega) (by omega))
  -- Binomial sum equals 1
  have hbinom : ∑ k ∈ Finset.range (s + 1), T k = 1 := by
    have h1 := add_pow p (1 - p) s
    rw [add_sub_cancel, one_pow] at h1
    rw [h1]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [T]
    ring
  have hsum_le : (1 : ℝ) ≤ ((s : ℝ) + 1) * T r := by
    calc (1 : ℝ) = ∑ k ∈ Finset.range (s + 1), T k := hbinom.symm
      _ ≤ ∑ _k ∈ Finset.range (s + 1), T r :=
          Finset.sum_le_sum (fun k hk => hT_max k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      _ = ((s : ℝ) + 1) * T r := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  -- Exact identity: (2 : ℝ) ^ (s * binEntropy p) = (p^r * (1 - p)^(s - r))⁻¹
  have h2pow : (2 : ℝ) ^ ((s : ℝ) * binEntropy p) * (p ^ r * (1 - p) ^ (s - r)) = 1 := by
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpr : p ^ r = Real.exp ((r : ℝ) * Real.log p) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
    have h1mpr : (1 - p) ^ (s - r) = Real.exp (((s - r : ℕ) : ℝ) * Real.log (1 - p)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1mp_pos, mul_comm]
    rw [hpr, h1mpr, ← Real.exp_add, ← Real.exp_add]
    have hexp0 : Real.log 2 * ((s : ℝ) * binEntropy p) +
        ((r : ℝ) * Real.log p + ((s - r : ℕ) : ℝ) * Real.log (1 - p)) = 0 := by
      unfold binEntropy
      have hsr_cast : ((s - r : ℕ) : ℝ) = (s : ℝ) - (r : ℝ) := Nat.cast_sub (le_of_lt hrs)
      have hsp : (s : ℝ) * p = (r : ℝ) := by dsimp only [p]; field_simp [hs_pos.ne']
      have hs1mp : (s : ℝ) * (1 - p) = (s : ℝ) - (r : ℝ) := by linarith
      rw [hsr_cast, ← hs1mp, ← hsp]
      field_simp [hlog2_ne]
      ring
    rw [hexp0, Real.exp_zero]
  have hprod_pos : 0 < p ^ r * (1 - p) ^ (s - r) := by positivity
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hs1_pos]
  have hmul : (2 : ℝ) ^ ((s : ℝ) * binEntropy p) * (p ^ r * (1 - p) ^ (s - r)) ≤
      (Nat.choose s r : ℝ) * ((s : ℝ) + 1) * (p ^ r * (1 - p) ^ (s - r)) := by
    rw [h2pow]
    have hTr : T r = (Nat.choose s r : ℝ) * (p ^ r * (1 - p) ^ (s - r)) := by dsimp only [T]; ring
    linarith
  exact le_of_mul_le_mul_right hmul hprod_pos

/-! ### Exact Composition Finset & Stars-and-Bars Cardinality -/

/-- Finset of all positive integer compositions of `s` into `r` parts (`v_i ≥ 1`, `∑ v_i = s`). -/
def PosCompFinset (r s : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 s)).filter (fun v => (∑ i : Fin r, v i) = s)

lemma mem_posCompFinset {r s : ℕ} {v : Fin r → ℕ} :
    v ∈ PosCompFinset r s ↔ (∀ i : Fin r, 1 ≤ v i) ∧ (∑ i : Fin r, v i) = s := by
  simp only [PosCompFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h, hs⟩; exact ⟨fun i => (h i).1, hs⟩
  · rintro ⟨h1, hs⟩
    refine ⟨fun i => ⟨h1 i, ?_⟩, hs⟩
    have hle : v i ≤ ∑ j : Fin r, v j :=
      Finset.single_le_sum (f := v) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- **Exact Stars-and-Bars Cardinality:** For `1 ≤ r ≤ s`, `|PosCompFinset r s| = C(s - 1, r - 1)`. -/
theorem card_posCompositions_eq_choose :
    ∀ s r : ℕ, 1 ≤ r → r ≤ s → (PosCompFinset r s).card = Nat.choose (s - 1) (r - 1) := by
  intro s
  induction s with
  | zero => intro r hr hrs; omega
  | succ s ih =>
    intro r hr hrs
    rcases r with _ | r'
    · omega
    · rcases r' with _ | r''
      · -- r = 1: unique tuple (fun _ => s + 1)
        have hsing : PosCompFinset 1 (s + 1) = {fun _ : Fin 1 => s + 1} := by
          ext v
          rw [mem_posCompFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hsum⟩
            funext i
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi
            simpa using hsum
          · rintro rfl
            exact ⟨fun _ => Nat.succ_pos s, by simp⟩
        rw [hsing, Finset.card_singleton]
        simp
      · -- r = r'' + 2 ≥ 2, s + 1 ≥ r'' + 2 => s ≥ r'' + 1 ≥ 1
        set k := r'' + 1
        have hk1 : 1 ≤ k := Nat.succ_pos r''
        have hks : k ≤ s := by omega
        -- Partition PosCompFinset (k + 1) (s + 1) by v 0 = 1 vs v 0 ≥ 2
        let S1 := (PosCompFinset (k + 1) (s + 1)).filter (fun v => v 0 = 1)
        let S2 := (PosCompFinset (k + 1) (s + 1)).filter (fun v => 2 ≤ v 0)
        have hpart : (PosCompFinset (k + 1) (s + 1)).card = S1.card + S2.card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext v
            simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hv
              have h1 := (mem_posCompFinset.mp hv).1 0
              by_cases hv0 : v 0 = 1
              · exact Or.inl ⟨hv, hv0⟩
              · exact Or.inr ⟨hv, by omega⟩
            · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
          · rw [Finset.disjoint_filter]; intro v _ h1 h2; omega
        have hS1 : S1.card = (PosCompFinset k s).card := by
          refine Finset.card_bij (fun v _ => fun i : Fin k => v i.succ) ?_ ?_ ?_
          · intro v hv
            have hvm := (Finset.mem_filter.mp hv).1
            have hv0 := (Finset.mem_filter.mp hv).2
            rw [mem_posCompFinset] at hvm ⊢
            refine ⟨fun i => hvm.1 i.succ, ?_⟩
            have hsum := hvm.2
            rw [Fin.sum_univ_succ, hv0] at hsum
            omega
          · intro v₁ hv₁ v₂ hv₂ heq
            have h1 := (Finset.mem_filter.mp hv₁).2
            have h2 := (Finset.mem_filter.mp hv₂).2
            funext i
            refine Fin.cases ?_ (fun j => congrFun heq j) i
            rw [h1, h2]
          · intro w hw
            rw [mem_posCompFinset] at hw
            refine ⟨Fin.cons 1 w, ?_, by funext j; simp⟩
            simp only [S1, Finset.mem_filter, Fin.cons_zero, and_true]
            rw [mem_posCompFinset]
            refine ⟨fun i => Fin.cases (by simp) (fun j => hw.1 j) i, ?_⟩
            rw [Fin.sum_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ]
            omega
        have hS2 : S2.card = (PosCompFinset (k + 1) s).card := by
          refine Finset.card_bij (fun v _ => fun i : Fin (k + 1) => if i = 0 then v 0 - 1 else v i)
            ?_ ?_ ?_
          · intro v hv
            have hvm := (Finset.mem_filter.mp hv).1
            have hv0 := (Finset.mem_filter.mp hv).2
            rw [mem_posCompFinset] at hvm ⊢
            refine ⟨fun i => ?_, ?_⟩
            · by_cases hi : i = 0
              · subst hi; simp; omega
              · simp [hi]; exact hvm.1 i
            · rw [Fin.sum_univ_succ]
              simp only [↓reduceIte, Fin.succ_ne_zero]
              have hsum := hvm.2
              rw [Fin.sum_univ_succ] at hsum
              omega
          · intro v₁ hv₁ v₂ hv₂ heq
            have h1 := (Finset.mem_filter.mp hv₁).2
            have h2 := (Finset.mem_filter.mp hv₂).2
            funext i
            by_cases hi : i = 0
            · subst hi
              have h0 := congrFun heq 0
              simp at h0
              omega
            · have hj := congrFun heq i
              simpa [hi] using hj
          · intro w hw
            rw [mem_posCompFinset] at hw
            refine ⟨fun i : Fin (k + 1) => if i = 0 then w 0 + 1 else w i, ?_, ?_⟩
            · simp only [S2, Finset.mem_filter, ↓reduceIte]
              refine ⟨?_, by have := hw.1 0; omega⟩
              rw [mem_posCompFinset]
              refine ⟨fun i => ?_, ?_⟩
              · by_cases hi : i = 0
                · subst hi; simp
                · simp [hi]; exact hw.1 i
              · rw [Fin.sum_univ_succ]
                simp only [↓reduceIte, Fin.succ_ne_zero]
                have hsum := hw.2
                rw [Fin.sum_univ_succ] at hsum
                omega
            · funext i
              by_cases hi : i = 0
              · subst hi; simp
              · simp [hi]
        rw [hpart, hS1, hS2, ih k hk1 hks]
        by_cases hks' : k + 1 ≤ s
        · rw [ih (k + 1) (by omega) hks']
          have hrew : Nat.choose s k = Nat.choose (s - 1) (k - 1) + Nat.choose (s - 1) k := by
            obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
            simpa [k] using Nat.choose_succ_succ s' r''
          simpa [Nat.add_sub_cancel] using hrew.symm
        · -- k = s, so PosCompFinset (k + 1) s is empty!
          have hemp : PosCompFinset (k + 1) s = ∅ := by
            ext v
            simp only [Finset.notMem_empty, iff_false]
            intro hv
            rw [mem_posCompFinset] at hv
            have hge : k + 1 ≤ ∑ i : Fin (k + 1), v i := by
              calc k + 1 = ∑ _i : Fin (k + 1), 1 := by simp
                _ ≤ ∑ i : Fin (k + 1), v i := Finset.sum_le_sum (fun i _ => hv.1 i)
            omega
          have hks_eq : k = s := by omega
          rw [hemp, Finset.card_empty, add_zero, hks_eq]
          simp [Nat.choose_self]

/-- Monotonicity of composition counts in the target sum `s`: `s₁ ≤ s₂ → |PosComp r s₁| ≤ |PosComp r s₂|`. -/
lemma card_posCompositions_mono {r s₁ s₂ : ℕ} (hr : 1 ≤ r) (hs₁ : r ≤ s₁) (hle : s₁ ≤ s₂) :
    (PosCompFinset r s₁).card ≤ (PosCompFinset r s₂).card := by
  rw [card_posCompositions_eq_choose s₁ r hr hs₁,
      card_posCompositions_eq_choose s₂ r hr (le_trans hs₁ hle)]
  exact Nat.choose_le_choose (r - 1) (by omega)

/-! ### Future-Window `3 * D^2` Counting Lemma (Arbitrary Valuations!) -/

/-- Pad a finite valuation tuple `b : Fin L → ℕ` with `1`s into `ℕ → ℕ`. -/
def padComp {L : ℕ} (b : Fin L → ℕ) (i : ℕ) : ℕ :=
  if h : i < L then b ⟨i, h⟩ else 1

/-- Partial valuation sum up to index `j` of a finite tuple `b : Fin L → ℕ`. -/
def tuplePrefixSum {L : ℕ} (b : Fin L → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < j), b i

lemma tuplePrefixSum_zero {L : ℕ} (b : Fin L → ℕ) : tuplePrefixSum b 0 = 0 := by
  simp [tuplePrefixSum]

lemma tuplePrefixSum_succ {L : ℕ} (b : Fin L → ℕ) {j : ℕ} (hj : j < L) :
    tuplePrefixSum b (j + 1) = tuplePrefixSum b j + b ⟨j, hj⟩ := by
  unfold tuplePrefixSum
  have hdisj : Finset.univ.filter (fun i : Fin L => i.val < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter (fun i : Fin L => i.val < j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨j, hj⟩ : Fin L) ∉ Finset.univ.filter (fun i : Fin L => i.val < j) := by
    simp
  rw [hdisj, Finset.sum_insert hnotmem, add_comm]

lemma tuplePrefixSum_full {L : ℕ} (b : Fin L → ℕ) : tuplePrefixSum b L = ∑ i : Fin L, b i := by
  unfold tuplePrefixSum
  have heq : Finset.univ.filter (fun i : Fin L => i.val < L) = Finset.univ := by
    ext i; simp
  rw [heq]

lemma tuplePrefixSum_strictMono {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 1 ≤ b i)
    {j₁ j₂ : ℕ} (hlt : j₁ < j₂) (hj₂ : j₂ ≤ L) :
    tuplePrefixSum b j₁ < tuplePrefixSum b j₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show j₁ + 1 ≤ j₂ by omega)
  induction d with
  | zero =>
    rw [add_zero, tuplePrefixSum_succ b (by omega)]
    have := hb ⟨j₁, by omega⟩; omega
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 : tuplePrefixSum b (j₁ + 1 + (d + 1)) =
        tuplePrefixSum b (j₁ + 1 + d) + b ⟨j₁ + 1 + d, by omega⟩ := by
      rw [← add_assoc]; exact tuplePrefixSum_succ b (by omega)
    have := hb ⟨j₁ + 1 + d, by omega⟩
    omega

/-- Map a positive composition `b ∈ PosCompFinset L s` to its length-`s` shortcut parity word. -/
def compToPar {L s : ℕ} (b : Fin L → ℕ) : Fin s → Bool :=
  fun t => decide (∃ j : Fin L, tuplePrefixSum b j.val = t.val)

/-- `compToPar` is injective on `PosCompFinset L s`. -/
theorem compToPar_injOn (L s : ℕ) :
    Set.InjOn (compToPar (L := L) (s := s)) (PosCompFinset L s) := by
  intro b₁ hb₁ b₂ hb₂ heq
  have h1 := mem_posCompFinset.mp hb₁
  have h2 := mem_posCompFinset.mp hb₂
  have hsum_eq : ∀ j : ℕ, j ≤ L → tuplePrefixSum b₁ j = tuplePrefixSum b₂ j := by
    intro j hj
    induction j with
    | zero => simp [tuplePrefixSum_zero]
    | succ j ih =>
      by_cases hjL : j + 1 = L
      · rw [hjL, tuplePrefixSum_full, tuplePrefixSum_full, h1.2, h2.2]
      · have hjlt : j + 1 < L := by omega
        have hprev := ih (by omega)
        -- Both tuplePrefixSum b₁ (j+1) and tuplePrefixSum b₂ (j+1) are < s and mark the FIRST
        -- `true` bit strictly after tuplePrefixSum b₁ j!
        have hs1 : tuplePrefixSum b₁ (j + 1) < s := by
          rw [← h1.2, ← tuplePrefixSum_full]
          exact tuplePrefixSum_strictMono h1.1 hjlt le_rfl
        have hs2 : tuplePrefixSum b₂ (j + 1) < s := by
          rw [← h2.2, ← tuplePrefixSum_full]
          exact tuplePrefixSum_strictMono h2.1 hjlt le_rfl
        have hle1 : tuplePrefixSum b₁ (j + 1) ≤ tuplePrefixSum b₂ (j + 1) := by
          by_contra hgt
          push Not at hgt
          have ht2 : compToPar (s := s) b₂ ⟨tuplePrefixSum b₂ (j + 1), hs2⟩ = true := by
            simp only [compToPar, decide_eq_true_eq]
            exact ⟨⟨j + 1, hjlt⟩, rfl⟩
          rw [← heq] at ht2
          simp only [compToPar, decide_eq_true_eq] at ht2
          obtain ⟨k, hk⟩ := ht2
          have hkj : j < k.val := by
            by_contra hle
            have : tuplePrefixSum b₁ k.val ≤ tuplePrefixSum b₁ j := by
              rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
              · exact le_rfl
              · exact le_of_lt (tuplePrefixSum_strictMono h1.1 hlt (by omega))
            have hstrict : tuplePrefixSum b₂ j < tuplePrefixSum b₂ (j + 1) :=
              tuplePrefixSum_strictMono h2.1 (Nat.lt_succ_self j) (by omega)
            omega
          have hge : tuplePrefixSum b₁ (j + 1) ≤ tuplePrefixSum b₁ k.val := by
            rcases Nat.eq_or_lt_of_le (show j + 1 ≤ k.val by omega) with hEq | hlt
            · rw [hEq]
            · exact le_of_lt (tuplePrefixSum_strictMono h1.1 hlt (le_of_lt k.isLt))
          omega
        have hle2 : tuplePrefixSum b₂ (j + 1) ≤ tuplePrefixSum b₁ (j + 1) := by
          by_contra hgt
          push Not at hgt
          have ht1 : compToPar (s := s) b₁ ⟨tuplePrefixSum b₁ (j + 1), hs1⟩ = true := by
            simp only [compToPar, decide_eq_true_eq]
            exact ⟨⟨j + 1, hjlt⟩, rfl⟩
          rw [heq] at ht1
          simp only [compToPar, decide_eq_true_eq] at ht1
          obtain ⟨k, hk⟩ := ht1
          have hkj : j < k.val := by
            by_contra hle
            have : tuplePrefixSum b₂ k.val ≤ tuplePrefixSum b₂ j := by
              rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
              · exact le_rfl
              · exact le_of_lt (tuplePrefixSum_strictMono h2.1 hlt (by omega))
            have hstrict : tuplePrefixSum b₁ j < tuplePrefixSum b₁ (j + 1) :=
              tuplePrefixSum_strictMono h1.1 (Nat.lt_succ_self j) (by omega)
            omega
          have hge : tuplePrefixSum b₂ (j + 1) ≤ tuplePrefixSum b₂ k.val := by
            rcases Nat.eq_or_lt_of_le (show j + 1 ≤ k.val by omega) with hEq | hlt
            · rw [hEq]
            · exact le_of_lt (tuplePrefixSum_strictMono h2.1 hlt (le_of_lt k.isLt))
          omega
        omega
  funext i
  have hi1 : tuplePrefixSum b₁ (i.val + 1) = tuplePrefixSum b₁ i.val + b₁ i := by
    simpa using tuplePrefixSum_succ b₁ i.isLt
  have hi2 : tuplePrefixSum b₂ (i.val + 1) = tuplePrefixSum b₂ i.val + b₂ i := by
    simpa using tuplePrefixSum_succ b₂ i.isLt
  have heq1 := hsum_eq i.val (le_of_lt i.isLt)
  have heq2 := hsum_eq (i.val + 1) (Nat.succ_le_of_lt i.isLt)
  omega

private lemma shortIterQ_two_pow_mul_38b (Q : ℕ) (k : ℕ) (y : ℤ) :
    shortIterQ Q k ((2 : ℤ) ^ k * y) = y := by
  induction k with
  | zero => simp [shortIterQ]
  | succ k ih =>
    rw [shortIterQ]
    have heven : ((2 : ℤ) ^ (k + 1) * y) % 2 = 0 := by
      rw [pow_succ', mul_assoc]; exact Int.mul_emod_right 2 _
    have hstep : shortStepQ Q ((2 : ℤ) ^ (k + 1) * y) = (2 : ℤ) ^ k * y := by
      simp only [shortStepQ, heven, ↓reduceIte]
      rw [pow_succ', mul_assoc]
      exact Int.mul_ediv_cancel_left _ (by norm_num)
    rw [hstep, ih]

private lemma shortIterQ_even_prefix_38b (Q : ℕ) (a : ℕ) (y : ℤ) {t : ℕ} (ht : t < a) :
    shortIterQ Q t ((2 : ℤ) ^ a * y) % 2 = 0 := by
  have hsplit : (2 : ℤ) ^ a * y = (2 : ℤ) ^ t * ((2 : ℤ) ^ (a - t) * y) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt ht)]
  rw [hsplit, shortIterQ_two_pow_mul_38b]
  obtain ⟨r, hr⟩ : ∃ r, a - t = r + 1 := ⟨a - t - 1, by omega⟩
  rw [hr, pow_succ', mul_assoc]
  exact Int.mul_emod_right 2 _

private lemma affConst_padComp_succ {L : ℕ} (b : Fin (L + 1) → ℕ) :
    affConst (padComp b) (L + 1) =
      3 ^ L + 2 ^ (b 0) * affConst (padComp (fun i : Fin L => b i.succ)) L := by
  have h := affConst_succ_shift (padComp b) L
  have hb0 : padComp b 0 = b 0 := by simp [padComp]
  have hsh : affConst (shiftSeq (padComp b) 1) L =
      affConst (padComp (fun i : Fin L => b i.succ)) L := by
    have hcongr : ∀ n ≤ L, affConst (shiftSeq (padComp b) 1) n =
        affConst (padComp (fun i : Fin L => b i.succ)) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [affConst, ih (by omega)]
        congr 2
        unfold valSum
        apply Finset.sum_congr rfl
        intro j hj
        have hjL : j < L := by have := Finset.mem_range.mp hj; omega
        simp [shiftSeq, padComp, hjL, show 1 + j < L + 1 by omega]
        congr 1; exact Fin.ext (by dsimp; omega)
    exact hcongr L le_rfl
  rw [hb0, hsh] at h
  exact h

/-- **Exact Parity-Prefix Determinacy:** For odd `d'`, integer `u'`, composition `b ∈ PosCompFinset L s`,
and `m ≤ s`, the congruence `2^m ∣ 3^L * u' + C_L(b) * d'` uniquely determines the first `m` bits of
`compToPar b` as `parVecQ d' m u'`. -/
lemma congr_determines_parVecQ (d' : ℕ) (hd' : Odd d') :
    ∀ (L s m : ℕ) (u' : ℤ) (b : Fin L → ℕ),
      b ∈ PosCompFinset L s → (hms : m ≤ s) →
      ((2 : ℤ) ^ m ∣ (3 : ℤ) ^ L * u' + (affConst (padComp b) L : ℤ) * (d' : ℤ)) →
      ∀ t : Fin m, compToPar (s := s) b ⟨t.val, lt_of_lt_of_le t.isLt hms⟩ = parVecQ d' m u' t := by
  intro L
  induction L with
  | zero =>
    intro s m u' b hb hms _ t
    have hs0 : s = 0 := by have := (mem_posCompFinset.mp hb).2; simp at this; exact this.symm
    have htlt := t.isLt
    omega
  | succ L ih =>
    intro s m u' b hb hms hdvd t
    rcases m with _ | m'
    · exact Fin.elim0 t
    · have hb_mem := mem_posCompFinset.mp hb
      set a₀ : ℕ := b 0
      have ha₀_pos : 1 ≤ a₀ := hb_mem.1 0
      let b' : Fin L → ℕ := fun i => b i.succ
      have hs_eq : a₀ + ∑ i : Fin L, b' i = s := by
        have := hb_mem.2
        rwa [Fin.sum_univ_succ] at this
      have hb'_mem : b' ∈ PosCompFinset L (s - a₀) := by
        rw [mem_posCompFinset]
        exact ⟨fun i => hb_mem.1 i.succ, by omega⟩
      have haff := affConst_padComp_succ b
      have hsplit : (3 : ℤ) ^ (L + 1) * u' + (affConst (padComp b) (L + 1) : ℤ) * (d' : ℤ) =
          (3 : ℤ) ^ L * (3 * u' + (d' : ℤ)) +
          (2 : ℤ) ^ a₀ * ((affConst (padComp b') L : ℤ) * (d' : ℤ)) := by
        rw [haff, pow_succ']; push_cast; ring
      rw [hsplit] at hdvd
      -- First prove u' is odd (from 2 ∣ 3^L (3 u' + d') + 2^{a₀} * ...)
      have h2_first : (2 : ℤ) ∣ (3 * u' + (d' : ℤ)) := by
        have h2_all : (2 : ℤ) ∣ (3 : ℤ) ^ L * (3 * u' + (d' : ℤ)) +
            (2 : ℤ) ^ a₀ * ((affConst (padComp b') L : ℤ) * (d' : ℤ)) :=
          dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.succ_pos m')) hdvd
        have h2_sec : (2 : ℤ) ∣ (2 : ℤ) ^ a₀ * ((affConst (padComp b') L : ℤ) * (d' : ℤ)) :=
          dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega)) _
        have h2_3 : (2 : ℤ) ∣ (3 : ℤ) ^ L * (3 * u' + (d' : ℤ)) := by
          have := dvd_sub h2_all h2_sec; simpa using this
        exact coprime_dvd_left_38b (by simpa using isCoprime_two_pow_three_pow 1 L) h2_3
      have hu'_odd : u' % 2 ≠ 0 := by
        rcases hd' with ⟨k, hk⟩
        rcases h2_first with ⟨q, hq⟩
        omega
      have hstep0 : 2 * shortStepQ d' u' = 3 * u' + (d' : ℤ) := by
        simp only [shortStepQ, hu'_odd, ↓reduceIte]
        rcases h2_first with ⟨q, hq⟩
        omega
      -- Helper: tuplePrefixSum b (j + 1) = a₀ + tuplePrefixSum b' j
      have hpref_succ : ∀ j : ℕ, j ≤ L → tuplePrefixSum b (j + 1) = a₀ + tuplePrefixSum b' j := by
        intro j hj
        induction j with
        | zero =>
          rw [tuplePrefixSum_zero, add_zero, tuplePrefixSum_succ b (Nat.succ_pos L), tuplePrefixSum_zero, zero_add]
          rfl
        | succ j ihj =>
          rw [tuplePrefixSum_succ b (by omega), ihj (by omega), tuplePrefixSum_succ b' (by omega)]
          simp [b', add_assoc]
      -- Case split on t.val = 0 vs 1 ≤ t.val < a₀ vs a₀ ≤ t.val
      by_cases ht0 : t.val = 0
      · have hleft : compToPar (s := s) b ⟨t.val, by omega⟩ = true := by
          simp only [compToPar, decide_eq_true_eq]
          exact ⟨0, by simp [tuplePrefixSum_zero, ht0]⟩
        have hright : parVecQ d' (m' + 1) u' t = true := by
          simp only [parVecQ, ht0, shortIterQ, decide_eq_true_eq]
          exact hu'_odd
        rw [hleft, hright]
      · by_cases hta : t.val < a₀
        · -- 1 ≤ t.val < a₀: both sides are false!
          have hleft : compToPar (s := s) b ⟨t.val, by omega⟩ = false := by
            simp only [compToPar, decide_eq_false_iff_not]
            rintro ⟨j, hj⟩
            rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
            · rw [hj0, tuplePrefixSum_zero] at hj; omega
            · have hge : a₀ ≤ tuplePrefixSum b j.val := by
                obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 1 := ⟨j.val - 1, by omega⟩
                rw [hj', hpref_succ j' (by omega)]; omega
              omega
          -- Also 2^{min (m' + 1) a₀} ∣ 3 u' + d', so 2^{t.val} ∣ shortStepQ d' u' ...
          have h2t1 : ((2 : ℤ) ^ (t.val + 1)) ∣ (3 * u' + (d' : ℤ)) := by
            have hd1 : ((2 : ℤ) ^ (t.val + 1)) ∣ (3 : ℤ) ^ L * (3 * u' + (d' : ℤ)) +
                (2 : ℤ) ^ a₀ * ((affConst (padComp b') L : ℤ) * (d' : ℤ)) :=
              dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : t.val + 1 ≤ m' + 1)) hdvd
            have hd2 : ((2 : ℤ) ^ (t.val + 1)) ∣
                (2 : ℤ) ^ a₀ * ((affConst (padComp b') L : ℤ) * (d' : ℤ)) :=
              dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega : t.val + 1 ≤ a₀)) _
            have hd3 : ((2 : ℤ) ^ (t.val + 1)) ∣ (3 : ℤ) ^ L * (3 * u' + (d' : ℤ)) := by
              have := dvd_sub hd1 hd2; simpa using this
            exact coprime_dvd_left_38b (isCoprime_two_pow_three_pow (t.val + 1) L) hd3
          rcases h2t1 with ⟨q, hq⟩
          have hst_eq : shortStepQ d' u' = (2 : ℤ) ^ t.val * q := by
            rw [pow_succ'] at hq
            linarith
          have hev_t : shortIterQ d' t.val u' % 2 = 0 := by
            obtain ⟨r, hr⟩ : ∃ r, t.val = r + 1 := ⟨t.val - 1, by omega⟩
            rw [hr] at hst_eq
            rw [hr, show r + 1 = 1 + r by omega, shortIterQ_add, shortIterQ, shortIterQ, hst_eq]
            exact shortIterQ_even_prefix_38b d' (r + 1) q (Nat.lt_succ_self r)
          have hright : parVecQ d' (m' + 1) u' t = false := by
            simp only [parVecQ, decide_eq_false_iff_not, not_not]
            exact hev_t
          rw [hleft, hright]
        · -- a₀ ≤ t.val < m' + 1: peel off a₀ steps and apply ih to (L, s - a₀, m' + 1 - a₀, u₁, b')!
          have ha_le_m : a₀ ≤ m' + 1 := by omega
          have h2a_all : ((2 : ℤ) ^ a₀) ∣ (3 * u' + (d' : ℤ)) := by
            have hd1 := dvd_trans (pow_dvd_pow (2 : ℤ) ha_le_m) hdvd
            have hd2 : ((2 : ℤ) ^ a₀) ∣
                (2 : ℤ) ^ a₀ * ((affConst (padComp b') L : ℤ) * (d' : ℤ)) := dvd_mul_right _ _
            have hd3 : ((2 : ℤ) ^ a₀) ∣ (3 : ℤ) ^ L * (3 * u' + (d' : ℤ)) := by
              have := dvd_sub hd1 hd2; simpa using this
            exact coprime_dvd_left_38b (isCoprime_two_pow_three_pow a₀ L) hd3
          rcases h2a_all with ⟨u₁, hu₁⟩
          have hiter_a₀ : shortIterQ d' a₀ u' = u₁ := by
            obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₀ = 1 + a₁ := ⟨a₀ - 1, by omega⟩
            rw [ha₁, shortIterQ_add, shortIterQ, shortIterQ]
            have hst1 : shortStepQ d' u' = (2 : ℤ) ^ a₁ * u₁ := by
              rw [ha₁, pow_add, pow_one] at hu₁
              linarith
            rw [hst1]
            exact shortIterQ_two_pow_mul_38b d' a₁ u₁
          have hdvd_next : ((2 : ℤ) ^ (m' + 1 - a₀)) ∣
              (3 : ℤ) ^ L * u₁ + (affConst (padComp b') L : ℤ) * (d' : ℤ) := by
            rw [hu₁] at hdvd
            have hfac : (3 : ℤ) ^ L * ((2 : ℤ) ^ a₀ * u₁) +
                (2 : ℤ) ^ a₀ * ((affConst (padComp b') L : ℤ) * (d' : ℤ)) =
                (2 : ℤ) ^ a₀ * ((3 : ℤ) ^ L * u₁ + (affConst (padComp b') L : ℤ) * (d' : ℤ)) := by ring
            have hpow : (2 : ℤ) ^ (m' + 1) = (2 : ℤ) ^ a₀ * (2 : ℤ) ^ (m' + 1 - a₀) := by
              rw [← pow_add, Nat.add_sub_of_le ha_le_m]
            rw [hfac, hpow] at hdvd
            rcases hdvd with ⟨k, hk⟩
            refine ⟨k, ?_⟩
            apply mul_left_cancel₀ (by positivity : ((2 : ℤ) ^ a₀) ≠ 0)
            linarith
          have hih := ih (s - a₀) (m' + 1 - a₀) u₁ b' hb'_mem (by omega) hdvd_next ⟨t.val - a₀, by omega⟩
          have hleft_eq : compToPar (s := s) b ⟨t.val, by omega⟩ =
              compToPar (s := s - a₀) b' ⟨t.val - a₀, by omega⟩ := by
            simp only [compToPar, decide_eq_decide]
            constructor
            · rintro ⟨j, hj⟩
              rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
              · rw [hj0, tuplePrefixSum_zero] at hj; omega
              · obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 1 := ⟨j.val - 1, by omega⟩
                rw [hj', hpref_succ j' (by omega)] at hj
                exact ⟨⟨j', by omega⟩, by dsimp; omega⟩
            · rintro ⟨j', hj'⟩
              refine ⟨j'.succ, ?_⟩
              have := hpref_succ j'.val (le_of_lt j'.isLt)
              simp only [Fin.val_succ, this]
              omega
          have hright_eq : parVecQ d' (m' + 1) u' t =
              parVecQ d' (m' + 1 - a₀) u₁ ⟨t.val - a₀, by omega⟩ := by
            simp only [parVecQ]
            have hidx : t.val = a₀ + (t.val - a₀) := by omega
            conv_lhs => rw [hidx, shortIterQ_add, hiter_a₀]
          rw [hleft_eq, hright_eq]
          exact hih

/-- **Future-Window `3 * D^2` Counting Lemma:**
For `1 ≤ L ≤ s` and `1 ≤ D < 2^L`, the number of positive compositions `b ∈ PosCompFinset L s`
admitting `(u, d)` with `|u| ≤ D`, `1 ≤ d ≤ D`, and `2^s ∣ 3^L * u + C_L(b) * d` is AT MOST `3 * D^2`. -/
theorem future_window_recon_card_le {L s D : ℕ} (_hL : 1 ≤ L) (hLs : L ≤ s)
    (hD : 1 ≤ D) (hDlt : D < 2 ^ L) :
    ((PosCompFinset L s).filter (fun b =>
      ∃ u : ℤ, ∃ d : ℕ, 1 ≤ d ∧ d ≤ D ∧ u.natAbs ≤ D ∧
        ((2 : ℤ) ^ s ∣ (3 : ℤ) ^ L * u + (affConst (padComp b) L : ℤ) * (d : ℤ)))).card ≤
      3 * D ^ 2 := by
  let S_all := (PosCompFinset L s).filter (fun b =>
    ∃ u : ℤ, ∃ d : ℕ, 1 ≤ d ∧ d ≤ D ∧ u.natAbs ≤ D ∧
      ((2 : ℤ) ^ s ∣ (3 : ℤ) ^ L * u + (affConst (padComp b) L : ℤ) * (d : ℤ)))
  let S_d : ℕ → Finset (Fin L → ℕ) := fun d =>
    (PosCompFinset L s).filter (fun b =>
      ∃ u : ℤ, u.natAbs ≤ D ∧
        ((2 : ℤ) ^ s ∣ (3 : ℤ) ^ L * u + (affConst (padComp b) L : ℤ) * (d : ℤ)))
  have hsub : S_all ⊆ (Finset.Icc 1 D).biUnion S_d := by
    intro b hb
    obtain ⟨hbP, u, d, hd1, hdD, huD, hdvd⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd1, hdD⟩,
      Finset.mem_filter.mpr ⟨hbP, u, huD, hdvd⟩⟩
  have hper_d : ∀ d ∈ Finset.Icc 1 D, (S_d d).card ≤ 3 * D := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdD : d ≤ D := (Finset.mem_Icc.mp hd).2
    set q : ℕ := d.factorization 2
    have hq_dvd : 2 ^ q ∣ d := Nat.ordProj_dvd d 2
    set d' : ℕ := d / 2 ^ q
    have hd_eq : 2 ^ q * d' = d := Nat.mul_div_cancel' hq_dvd
    have hd'_odd : Odd d' := by
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      rcases even_iff_two_dvd.mp hnot with ⟨t, ht⟩
      have hpow : 2 ^ (q + 1) ∣ d := ⟨t, by rw [← hd_eq, ht, pow_succ]; ring⟩
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hpow
      omega
    have h2q_le_D : 2 ^ q ≤ D := le_trans (Nat.le_of_dvd (by omega) hq_dvd) hdD
    have hq_lt_L : q < L := by
      by_contra hge
      have hle : L ≤ q := Nat.le_of_not_lt hge
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    have hq_lt_s : q < s := lt_of_lt_of_le hq_lt_L hLs
    let Uset : Finset ℤ := Finset.Icc (-(D / 2 ^ q : ℕ) : ℤ) ((D / 2 ^ q : ℕ) : ℤ)
    let TailSet : Finset (Fin q → Bool) := Finset.univ
    have hchoice : ∀ b ∈ S_d d, ∃ u' ∈ Uset,
        ((2 : ℤ) ^ (s - q) ∣ (3 : ℤ) ^ L * u' + (affConst (padComp b) L : ℤ) * (d' : ℤ)) := by
      intro b hb
      obtain ⟨_, u, huD, hdvd⟩ := Finset.mem_filter.mp hb
      have h2q_dvd_3u : ((2 : ℤ) ^ q) ∣ (3 : ℤ) ^ L * u := by
        have h1 := dvd_trans (pow_dvd_pow (2 : ℤ) (le_of_lt hq_lt_s)) hdvd
        have h2 : ((2 : ℤ) ^ q) ∣ (affConst (padComp b) L : ℤ) * (d : ℤ) :=
          dvd_mul_of_dvd_right (by exact_mod_cast hq_dvd) _
        have := dvd_sub h1 h2; simpa using this
      have h2q_dvd_u : ((2 : ℤ) ^ q) ∣ u :=
        coprime_dvd_left_38b (isCoprime_two_pow_three_pow q L) h2q_dvd_3u
      rcases h2q_dvd_u with ⟨u', hu'⟩
      have hu'_abs : u'.natAbs ≤ D / 2 ^ q := by
        have hmul : 2 ^ q * u'.natAbs ≤ D := by
          have h1 := congrArg Int.natAbs hu'
          have h2 : ((2 : ℤ) ^ q * u').natAbs = 2 ^ q * u'.natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
          rw [h2] at h1
          omega
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
      have hu'_mem : u' ∈ Uset := by
        simp only [Uset, Finset.mem_Icc]
        have h1 : |u'| ≤ ((D / 2 ^ q : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hu'_abs
        exact abs_le.mp h1
      have hdiv : ((2 : ℤ) ^ (s - q)) ∣ (3 : ℤ) ^ L * u' + (affConst (padComp b) L : ℤ) * (d' : ℤ) := by
        have hcastd : (d : ℤ) = (2 : ℤ) ^ q * (d' : ℤ) := by exact_mod_cast hd_eq.symm
        have hpow : (2 : ℤ) ^ s = (2 : ℤ) ^ q * (2 : ℤ) ^ (s - q) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hq_lt_s)]
        rw [hpow, hu', hcastd] at hdvd
        rcases hdvd with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        apply mul_left_cancel₀ (by positivity : ((2 : ℤ) ^ q) ≠ 0)
        linarith
      exact ⟨u', hu'_mem, hdiv⟩
    let enc : (Fin L → ℕ) → ℤ × (Fin q → Bool) := fun b =>
      if h : b ∈ S_d d then
        (Classical.choose (hchoice b h),
          fun i : Fin q => compToPar (s := s) b ⟨s - q + i.val, by omega⟩)
      else (0, fun _ => false)
    have hmaps : ∀ b ∈ S_d d, enc b ∈ Uset ×ˢ TailSet := by
      intro b hb
      simp only [enc, hb, ↓reduceDIte, Finset.mem_product, TailSet, Finset.mem_univ, and_true]
      exact (Classical.choose_spec (hchoice b hb)).1
    have hinj : Set.InjOn enc (S_d d) := by
      intro b₁ hb₁ b₂ hb₂ heq
      have hb₁' : b₁ ∈ S_d d := hb₁
      have hb₂' : b₂ ∈ S_d d := hb₂
      simp only [enc, hb₁', hb₂', ↓reduceDIte, Prod.mk.injEq] at heq
      obtain ⟨hu'_eq, htail_eq⟩ := heq
      have hspec1 := (Classical.choose_spec (hchoice b₁ hb₁')).2
      have hspec2 := (Classical.choose_spec (hchoice b₂ hb₂')).2
      rw [hu'_eq] at hspec1
      have hb1P : b₁ ∈ PosCompFinset L s := (Finset.mem_filter.mp hb₁').1
      have hb2P : b₂ ∈ PosCompFinset L s := (Finset.mem_filter.mp hb₂').1
      have hpar1 := congr_determines_parVecQ d' hd'_odd L s (s - q) _ b₁ hb1P (by omega) hspec1
      have hpar2 := congr_determines_parVecQ d' hd'_odd L s (s - q) _ b₂ hb2P (by omega) hspec2
      have hpar_eq : compToPar (s := s) b₁ = compToPar (s := s) b₂ := by
        funext idx
        by_cases hlt : idx.val < s - q
        · have h1 := hpar1 ⟨idx.val, hlt⟩
          have h2 := hpar2 ⟨idx.val, hlt⟩
          exact h1.trans h2.symm
        · have h3 := congrFun htail_eq ⟨idx.val - (s - q), by omega⟩
          have hfin : (⟨s - q + (idx.val - (s - q)), by omega⟩ : Fin s) = idx :=
            Fin.ext (by dsimp; omega)
          rwa [hfin] at h3
      exact compToPar_injOn L s hb1P hb2P hpar_eq
    have hcard_le := Finset.card_le_card_of_injOn enc hmaps hinj
    rw [Finset.card_product] at hcard_le
    have hU_card : Uset.card = 2 * (D / 2 ^ q) + 1 := by simp only [Uset, Int.card_Icc]; omega
    have hT_card : TailSet.card = 2 ^ q := by simp [TailSet]
    rw [hU_card, hT_card] at hcard_le
    have hmul_le : 2 ^ q * (D / 2 ^ q) ≤ D := Nat.mul_div_le D (2 ^ q)
    nlinarith
  calc S_all.card
      ≤ ((Finset.Icc 1 D).biUnion S_d).card := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ Finset.Icc 1 D, (S_d d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ Finset.Icc 1 D, 3 * D := Finset.sum_le_sum hper_d
    _ = 3 * D ^ 2 := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        have : D + 1 - 1 = D := by omega
        rw [this]; ring

/-! ### Arbitrary-Valuation Excluded Closed Shift-Invariant Family `CriticalShiftExclusion` -/

lemma valSum_congr_38b {a₁ a₂ : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a₁ i = a₂ i) :
    valSum a₁ n = valSum a₂ n := by
  unfold valSum
  exact Finset.sum_congr rfl (fun j hj => h j (Finset.mem_range.mp hj))

lemma affConst_congr_38b {a₁ a₂ : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a₁ i = a₂ i) :
    affConst a₁ n = affConst a₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [affConst, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      valSum_congr_38b (fun i hi => h i (Nat.lt_succ_of_lt hi))]

/-- `reconHeight a L` depends ONLY on the length-`2L` prefix `a 0, ..., a (2L - 1)`. -/
theorem reconHeight_congr {a₁ a₂ : ℕ → ℕ} {L : ℕ} (h : ∀ i < 2 * L, a₁ i = a₂ i) :
    reconHeight a₁ L = reconHeight a₂ L := by
  have hmc_iff : ∀ u d, MiddleCompatible a₁ L u d ↔ MiddleCompatible a₂ L u d := by
    intro u d
    rw [middleCompatible_iff_congs, middleCompatible_iff_congs]
    have hS : valSum a₁ L = valSum a₂ L := valSum_congr_38b (fun i hi => h i (by omega))
    have hB : futureSum a₁ L = futureSum a₂ L := by
      rw [futureSum_eq_shift, futureSum_eq_shift]
      exact valSum_congr_38b (fun i hi => h (L + i) (by omega))
    have hC1 : affConst a₁ L = affConst a₂ L := affConst_congr_38b (fun i hi => h i (by omega))
    have hC2 : affConst (shiftSeq a₁ L) L = affConst (shiftSeq a₂ L) L :=
      affConst_congr_38b (fun i hi => h (L + i) (by omega))
    rw [hS, hB, hC1, hC2]
  apply le_antisymm
  · obtain ⟨u, d, hmc, hle⟩ := reconHeight_spec a₂ L
    exact le_trans (reconHeight_le a₁ L ((hmc_iff u d).mpr hmc)) hle
  · obtain ⟨u, d, hmc, hle⟩ := reconHeight_spec a₁ L
    exact le_trans (reconHeight_le a₂ L ((hmc_iff u d).mp hmc)) hle

/-- Closed, shift-invariant arbitrary-valuation family `CriticalShiftExclusion lam L₀`:
all infinite sequences `a : ℕ → ℕ` with `a_i ≥ 1` (ZERO upper bound!) whose shifted `3^L * 2^{B_L}`
CRT reconstruction heights exceed `lam^L` at every scale `L ≥ L₀`. -/
def CriticalShiftExclusion (lam : ℝ) (L₀ : ℕ) : Set (ℕ → ℕ) :=
  { a | (∀ i, 1 ≤ a i) ∧
    (∀ i : ℕ, ∀ L : ℕ, L₀ ≤ L → lam ^ L < (reconHeight (shiftSeq a i) L : ℝ)) }

/-- Every positive odd orbit on frozen `Collatz.iter` realizes a `RationalWord` valuation sequence. -/
theorem syr_orbit_is_rationalWord (x₀ : ℕ) (_hx₀ : x₀ % 2 = 1) :
    RationalWord (fun k => syrExp (syrIter k x₀)) := by
  have hsum_eq : ∀ n y : ℕ, valSum (fun k => syrExp (syrIter k y)) n = (syrPath n y).sum := by
    intro n
    induction n with
    | zero => intro y; simp [valSum, syrPath]
    | succ n ih =>
      intro y
      have h1 := valSum_add (fun k => syrExp (syrIter k y)) 1 n
      rw [show 1 + n = n + 1 by omega] at h1
      rw [h1, syrPath, List.sum_cons, ← ih (syrStep y)]
      congr 1
      unfold valSum
      apply Finset.sum_congr rfl
      intro j _
      simp [shiftSeq, show 1 + j = j + 1 by omega, syrIter]
  have hoff_eq : ∀ n y : ℕ, affConst (fun k => syrExp (syrIter k y)) n = syrOffset (syrPath n y) := by
    intro n
    induction n with
    | zero => intro y; simp [affConst, syrPath, syrOffset]
    | succ n ih =>
      intro y
      have h1 := affConst_succ_shift (fun k => syrExp (syrIter k y)) n
      have hsh : affConst (shiftSeq (fun k => syrExp (syrIter k y)) 1) n =
          affConst (fun k => syrExp (syrIter k (syrStep y))) n := by
        apply affConst_congr_38b
        intro j _
        simp [shiftSeq, show 1 + j = j + 1 by omega, syrIter]
      rw [hsh, ih (syrStep y)] at h1
      simpa [syrPath, syrOffset, syrPath_length, syrIter] using h1
  refine ⟨(x₀ : ℤ), 1, by decide, fun n => ?_⟩
  have haff := syrAffine n x₀
  rw [← hsum_eq n x₀, ← hoff_eq n x₀] at haff
  refine ⟨(syrIter n x₀ : ℤ), ?_⟩
  have hZ : (2 : ℤ) ^ valSum (fun k => syrExp (syrIter k x₀)) n * (syrIter n x₀ : ℤ) =
      (3 : ℤ) ^ n * (x₀ : ℤ) + (affConst (fun k => syrExp (syrIter k x₀)) n : ℤ) := by
    exact_mod_cast haff
  simp only [Nat.cast_one, mul_one]
  linarith

/-- For every `lam > 3 / 2` and `L₀`, `CriticalShiftExclusion lam L₀` is closed, shift-invariant,
and unconditionally excludes EVERY `RationalWord` and EVERY positive odd Collatz orbit on frozen
`Collatz.iter` (both divergent and bounded!). -/
theorem criticalShiftExclusion_properties {lam : ℝ} (hlam : (3 / 2 : ℝ) < lam) (L₀ : ℕ) :
    (∀ a ∈ CriticalShiftExclusion lam L₀, shiftSeq a 1 ∈ CriticalShiftExclusion lam L₀) ∧
    (∀ a ∉ CriticalShiftExclusion lam L₀,
      ∃ N : ℕ, ∀ a', (∀ i < N, a' i = a i) → a' ∉ CriticalShiftExclusion lam L₀) ∧
    (∀ a ∈ CriticalShiftExclusion lam L₀, ¬ RationalWord a) ∧
    (∀ x₀ : ℕ, x₀ % 2 = 1 → (fun k => syrExp (syrIter k x₀)) ∉ CriticalShiftExclusion lam L₀) := by
  have hnotrat : ∀ a ∈ CriticalShiftExclusion lam L₀, ¬ RationalWord a := by
    intro a ⟨ha, hlb⟩ hrat
    obtain ⟨C, hCpos, hCb⟩ := (universal_crt_reconstruction_spectral_gap a ha).1 hrat
    have hlam_pos : 0 < lam := by linarith
    have hq_lt : (3 / 2 : ℝ) / lam < 1 := (div_lt_one hlam_pos).mpr hlam
    have htend : Tendsto (fun L : ℕ => ((3 / 2 : ℝ) / lam) ^ L) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt
    obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp htend) (1 / C) (by positivity)
    set L := max L₀ L₁
    have hsmall := hL₁ L (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_pow] at hsmall
    have hC_lt : C * (3 / 2 : ℝ) ^ L < lam ^ L := by
      rw [div_lt_div_iff₀ (pow_pos hlam_pos L) hCpos] at hsmall
      linarith
    have hup := (hCb L).2
    have hlow := hlb 0 L (le_max_left _ _)
    rw [shiftSeq_zero_38b] at hlow
    linarith
  refine ⟨?_, ?_, hnotrat, ?_⟩
  · intro a ⟨ha, hlb⟩
    refine ⟨fun i => ha (1 + i), fun i L hL => ?_⟩
    have := hlb (1 + i) L hL
    have hsh : shiftSeq (shiftSeq a 1) i = shiftSeq a (1 + i) := by
      funext j; simp [shiftSeq, Nat.add_assoc]
    rwa [hsh]
  · intro a hanot
    unfold CriticalShiftExclusion at hanot
    simp only [Set.mem_ofPred_eq, not_and, not_forall, not_lt] at hanot
    by_cases hpos : ∀ i, 1 ≤ a i
    · obtain ⟨i, L, hL, hle⟩ := hanot hpos
      refine ⟨i + 2 * L, fun a' hagree hmem => ?_⟩
      have hcongr : reconHeight (shiftSeq a' i) L = reconHeight (shiftSeq a i) L := by
        apply reconHeight_congr
        intro j hj; exact hagree (i + j) (by omega)
      have hgt := hmem.2 i L hL
      rw [hcongr] at hgt
      linarith
    · push Not at hpos
      obtain ⟨i, hi⟩ := hpos
      refine ⟨i + 1, fun a' hagree hmem => ?_⟩
      have := hmem.1 i; rw [hagree i (by omega)] at this; omega
  · intro x₀ hx₀ hmem
    exact hnotrat _ hmem (syr_orbit_is_rationalWord x₀ hx₀)

/-! ### Scheduled Varying-Alphabet Block Survival (Proving Both Near-Full Entropy & Unbounded Valuations!) -/

private lemma mul_right_add_div {r j t : ℕ} (hr : 0 < r) (ht : t < r) : (j * r + t) / r = j := by
  rw [mul_comm j r, Nat.mul_add_div hr, Nat.div_eq_of_lt ht, add_zero]

private lemma mul_right_add_mod {r j t : ℕ} (ht : t < r) : (j * r + t) % r = t := by
  rw [mul_comm j r, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

/-- Flatten a finite sequence of `m` blocks of length `r` into `ℕ → ℕ` (padded with `1`s). -/
def flattenBlocks {r m : ℕ} (w : Fin m → Fin r → ℕ) (idx : ℕ) : ℕ :=
  if h : idx < m * r then
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · simp at h
      · exact hpos
    w ⟨idx / r, Nat.div_lt_of_lt_mul (by linarith [mul_comm m r])⟩ ⟨idx % r, Nat.mod_lt _ hr⟩
  else 1

/-- Flatten an infinite sequence of blocks of length `r` into `ℕ → ℕ`. -/
def flattenInfBlocks {r : ℕ} (hr : 0 < r) (x : ℕ → Fin r → ℕ) (idx : ℕ) : ℕ :=
  x (idx / r) ⟨idx % r, Nat.mod_lt _ hr⟩

lemma flattenBlocks_eq_at {r m : ℕ} (hr : 0 < r) (w : Fin m → Fin r → ℕ)
    (j : Fin m) (t : Fin r) :
    flattenBlocks w (j.val * r + t.val) = w j t := by
  have hlt : j.val * r + t.val < m * r := by
    have hj : j.val + 1 ≤ m := j.isLt; have ht : t.val < r := t.isLt; nlinarith
  unfold flattenBlocks
  simp only [hlt, ↓reduceDIte]
  have hdiv : (j.val * r + t.val) / r = j.val := mul_right_add_div hr t.isLt
  have hmod : (j.val * r + t.val) % r = t.val := mul_right_add_mod t.isLt
  congr 1 <;> exact Fin.ext (by assumption)

/-- Valid `m`-block prefix finset under deterministic block-sum schedule `sched : ℕ → ℕ`. -/
noncomputable def SchedValidFinset (r : ℕ) (sched : ℕ → ℕ) (lam : ℝ) (L₀ m : ℕ) :
    Finset (Fin m → Fin r → ℕ) :=
  (Fintype.piFinset (fun j : Fin m => PosCompFinset r (sched j.val))).filter (fun w =>
    ∀ L : ℕ, L₀ ≤ L → ∀ s : ℕ, s + 2 * L ≤ m * r →
      lam ^ L < (reconHeight (shiftSeq (flattenBlocks w) s) L : ℝ))

/-- Counting bound on `SchedValidFinset` blocks failing a fixed window `[m*r - t - 2L, m*r - t)`. -/
private lemma sched_bad_window_card_le {r : ℕ} (hr : 1 ≤ r) (sched : ℕ → ℕ)
    (_hsched : ∀ j, r ≤ sched j) {lam : ℝ} (hlam : 0 < lam) (hlam2 : lam < 2)
    {L₀ m L t : ℕ} (hL₀ : 2 * r ≤ L₀) (hL : L₀ ≤ L) (ht : t < r)
    (hfit : 2 * L + t ≤ m * r) (hm : 1 ≤ m) :
    let Ext : Finset (Fin m → Fin r → ℕ) :=
      (Fintype.piFinset (fun j : Fin m => PosCompFinset r (sched j.val))).filter (fun w =>
        (fun j : Fin (m - 1) => w ⟨j.val, by omega⟩) ∈ SchedValidFinset r sched lam L₀ (m - 1))
    let Bad := Ext.filter (fun w =>
      (reconHeight (shiftSeq (flattenBlocks w) (m * r - t - 2 * L)) L : ℝ) ≤ lam ^ L)
    let k : ℕ := (2 * L + t + r - 1) / r
    let j_lo : ℕ := (m * r - t - L + r - 1) / r
    let j_hi : ℕ := (m * r - t) / r
    1 ≤ k ∧ k ≤ m ∧ m - k ≤ j_lo ∧ j_lo ≤ j_hi ∧ j_hi ≤ m ∧
    (Bad.card : ℝ) * (∏ j ∈ Finset.Ico j_lo j_hi, ((PosCompFinset r (sched j)).card : ℝ)) ≤
      3 * (lam ^ 2) ^ L *
        ((SchedValidFinset r sched lam L₀ (m - k)).card : ℝ) *
        (∏ j ∈ Finset.Ico (m - k) m, ((PosCompFinset r (sched j)).card : ℝ)) := by
  intro Ext Bad k j_lo j_hi
  have hr_pos : 0 < r := by omega
  have hL_ge_2r : 2 * r ≤ L := le_trans hL₀ hL
  have hk_mul_ge : 2 * L + t ≤ k * r := by
    have hdm := Nat.div_add_mod (2 * L + t + r - 1) r
    have hmod := Nat.mod_lt (2 * L + t + r - 1) hr_pos
    have hcomm : r * k = k * r := mul_comm r k
    dsimp only [k] at hcomm ⊢; omega
  have hk_mul_lt : k * r < 2 * L + t + r := by
    have := Nat.div_mul_le_self (2 * L + t + r - 1) r
    dsimp only [k]; omega
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos (by omega)
    rw [hk0, zero_mul] at hk_mul_ge; omega
  have hkm : k ≤ m := by
    have hmr1 : r * (m + 1) = m * r + r := by ring
    have h1 : 2 * L + t + r - 1 < r * (m + 1) := by rw [hmr1]; omega
    have h2 : k < m + 1 := Nat.div_lt_of_lt_mul h1
    omega
  have hjhi_mul_le : j_hi * r ≤ m * r - t := by
    dsimp only [j_hi]; rw [mul_comm]; exact Nat.mul_div_le _ _
  have hjhi_le_m : j_hi ≤ m := by
    have h1 : j_hi * r ≤ m * r := le_trans hjhi_mul_le (Nat.sub_le _ _)
    exact Nat.le_of_mul_le_mul_right h1 hr_pos
  have hjlo_mul_ge : m * r - t - L ≤ j_lo * r := by
    have hdm := Nat.div_add_mod (m * r - t - L + r - 1) r
    have hmod := Nat.mod_lt (m * r - t - L + r - 1) hr_pos
    have hcomm : r * j_lo = j_lo * r := mul_comm r j_lo
    dsimp only [j_lo] at hcomm ⊢; omega
  have hjlo_mul_lt : j_lo * r < m * r - t - L + r := by
    have := Nat.div_mul_le_self (m * r - t - L + r - 1) r
    dsimp only [j_lo]; omega
  have hmk_le_jlo : m - k ≤ j_lo := by
    have h1 : (m - k) * r ≤ j_lo * r := by
      have : (m - k) * r = m * r - k * r := Nat.sub_mul m k r
      rw [this]; omega
    exact Nat.le_of_mul_le_mul_right h1 hr_pos
  have hjlo_le_jhi : j_lo ≤ j_hi := by
    have h1 : j_lo * r ≤ j_hi * r := by
      have hdm := Nat.div_add_mod (m * r - t) r
      have hmod := Nat.mod_lt (m * r - t) hr_pos
      have hcomm : r * j_hi = j_hi * r := mul_comm r j_hi
      dsimp only [j_hi] at hcomm ⊢
      have h2 : m * r - t < j_hi * r + r := by dsimp only [j_hi]; linarith
      omega
    exact Nat.le_of_mul_le_mul_right h1 hr_pos
  refine ⟨hk1, hkm, hmk_le_jlo, hjlo_le_jhi, hjhi_le_m, ?_⟩
  -- Split Bad into outer choices (prefix in W_{m-k} + outer blocks in Ico (m-k) m \ Ico j_lo j_hi)
  -- For each fixed outer choice, the future window [m*r - t - L, m*r - t) has a FIXED total sum `s_fut`
  -- and uniquely determines all interior blocks in Ico j_lo j_hi, giving at most 3 * D^2 choices!
  set D : ℕ := Nat.floor (lam ^ L)
  have hD_le : (D : ℝ) ≤ lam ^ L := Nat.floor_le (by positivity)
  have hD_lt_2L : D < 2 ^ L := by
    have h1 : (D : ℝ) < (2 : ℝ) ^ L :=
      lt_of_le_of_lt hD_le (pow_lt_pow_left₀ hlam2 (le_of_lt hlam) (by omega))
    exact_mod_cast h1
  let OuterIdx : Finset ℕ := Finset.Ico (m - k) m \ Finset.Ico j_lo j_hi
  let InnerIdx : Finset ℕ := Finset.Ico j_lo j_hi
  have hInner_sub : InnerIdx ⊆ Finset.Ico (m - k) m := by
    intro j hj; simp only [InnerIdx, Finset.mem_Ico] at hj ⊢; omega
  -- Product of outer block alphabet sizes
  have hprod_split :
      (∏ j ∈ Finset.Ico (m - k) m, (PosCompFinset r (sched j)).card) =
        (∏ j ∈ OuterIdx, (PosCompFinset r (sched j)).card) *
        (∏ j ∈ InnerIdx, (PosCompFinset r (sched j)).card) := by
    have hdisj : Disjoint OuterIdx InnerIdx := disjoint_sdiff_self_left
    have hunion : OuterIdx ∪ InnerIdx = Finset.Ico (m - k) m := Finset.sdiff_union_of_subset hInner_sub
    rw [← Finset.prod_union hdisj, hunion]
  -- Bound Bad.card ≤ (3 * D^2) * |W_{m-k}| * ∏_{j ∈ OuterIdx} A_j
  have hBad_nat : Bad.card ≤
      (3 * D ^ 2) * (SchedValidFinset r sched lam L₀ (m - k)).card *
        (∏ j ∈ OuterIdx, (PosCompFinset r (sched j)).card) := by
    -- Group Bad by outer projection: (prefix of length m-k, blocks at j ∈ OuterIdx)
    let OuterSpace := (SchedValidFinset r sched lam L₀ (m - k)) ×ˢ
      (Fintype.piFinset (fun j : OuterIdx => PosCompFinset r (sched j.val)))
    let proj : (Fin m → Fin r → ℕ) →
        (Fin (m - k) → Fin r → ℕ) × (OuterIdx → Fin r → ℕ) :=
      fun w => (fun i => w ⟨i.val, by omega⟩, fun j => w ⟨j.val, by
        have := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp j.2).1).2; omega⟩)
    have hmaps : ∀ w ∈ Bad, proj w ∈ OuterSpace := by
      intro w hw
      have hwExt := (Finset.mem_filter.mp hw).1
      have hwPi := (Finset.mem_filter.mp hwExt).1
      have hwPrev := (Finset.mem_filter.mp hwExt).2
      simp only [OuterSpace, Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨?_, fun j => ?_⟩
      · -- prefix of length m - k lies in SchedValidFinset (m - k) since m - k ≤ m - 1!
        have hprev_mem := Finset.mem_filter.mp hwPrev
        simp only [SchedValidFinset, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => (Fintype.mem_piFinset.mp hwPi) ⟨i.val, by omega⟩, fun L' hL' s' hs' => ?_⟩
        have hok := hprev_mem.2 L' hL' s' (by
          have : (m - k) * r ≤ (m - 1) * r := Nat.mul_le_mul_right r (by omega)
          omega)
        have hcongr : reconHeight (shiftSeq (flattenBlocks (fun i : Fin (m - k) => w ⟨i.val, by omega⟩)) s') L' =
            reconHeight (shiftSeq (flattenBlocks (fun j : Fin (m - 1) => w ⟨j.val, by omega⟩)) s') L' := by
          apply reconHeight_congr
          intro i hi
          have hlt1 : s' + i < (m - k) * r := by omega
          have hlt2 : s' + i < (m - 1) * r := by
            have : (m - k) * r ≤ (m - 1) * r := Nat.mul_le_mul_right r (by omega); omega
          simp only [shiftSeq, flattenBlocks, hlt1, hlt2, ↓reduceDIte]
        rwa [hcongr]
      · exact (Fintype.mem_piFinset.mp hwPi) ⟨j.val, by
          have := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp j.2).1).2; omega⟩
    -- Each fiber of `proj` inside `Bad` has cardinality ≤ 3 * D^2!
    have hfiber : ∀ p ∈ OuterSpace, (Bad.filter (fun w => proj w = p)).card ≤ 3 * D ^ 2 := by
      intro p _
      by_cases hemp : (Bad.filter (fun w => proj w = p)).Nonempty
      · obtain ⟨w₀, hw₀⟩ := hemp
        have hw₀B := (Finset.mem_filter.mp hw₀).1
        have hw₀P := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₀B).1).1
        -- Future window start index
        set start : ℕ := m * r - t - L
        -- Total sum of future window is fixed across all w in this fiber!
        let futWord : (Fin m → Fin r → ℕ) → (Fin L → ℕ) :=
          fun w i => flattenBlocks w (start + i.val)
        set s_fut : ℕ := ∑ i : Fin L, futWord w₀ i
        have hsum_same : ∀ w ∈ Bad.filter (fun w => proj w = p),
            futWord w ∈ PosCompFinset L s_fut := by
          intro w hw
          have hwB := (Finset.mem_filter.mp hw).1
          have hwPi := (Finset.mem_filter.mp (Finset.mem_filter.mp hwB).1).1
          have hpeq : proj w = proj w₀ :=
            (Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hw₀).2.symm
          rw [mem_posCompFinset]
          refine ⟨fun i => ?_, ?_⟩
          · have hlt : start + i.val < m * r := by have := i.isLt; omega
            dsimp only [futWord, flattenBlocks]
            simp only [hlt, ↓reduceDIte]
            exact (mem_posCompFinset.mp ((Fintype.mem_piFinset.mp hwPi) _)).1 _
          · -- Show ∑_{i < L} flattenBlocks w (start + i) = ∑_{i < L} flattenBlocks w₀ (start + i)
            -- Split indices [start, start + L) into those with block idx ∈ InnerIdx vs ∉ InnerIdx!
            have hblk_eq : ∀ i : Fin L, (start + i.val) / r ∉ InnerIdx →
                futWord w i = futWord w₀ i := by
              intro i hnotIn
              have hlt : start + i.val < m * r := by have := i.isLt; omega
              dsimp only [futWord, flattenBlocks]
              simp only [hlt, ↓reduceDIte]
              set bidx := (start + i.val) / r
              have hbidx_lt : bidx < m := Nat.div_lt_of_lt_mul (by linarith [mul_comm m r])
              have hge_mk : m - k ≤ bidx := by
                have h1 : (m - k) * r ≤ start + i.val := by
                  have : (m - k) * r = m * r - k * r := Nat.sub_mul m k r
                  dsimp only [start]; omega
                exact (Nat.le_div_iff_mul_le hr_pos).mpr h1
              have hout : bidx ∈ OuterIdx :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hge_mk, hbidx_lt⟩, hnotIn⟩
              have h2 := congrFun (congrArg Prod.snd hpeq) ⟨bidx, hout⟩
              exact congrFun h2 _
            -- Every complete block j ∈ InnerIdx has all r indices inside [start, start + L) and sum = sched j!
            have hsplit_sum : ∀ u : Fin m → Fin r → ℕ,
                u ∈ Fintype.piFinset (fun j : Fin m => PosCompFinset r (sched j.val)) →
                ∑ i : Fin L, futWord u i =
                  (∑ i ∈ Finset.univ.filter (fun i : Fin L => (start + i.val) / r ∉ InnerIdx), futWord u i) +
                  (∑ j ∈ InnerIdx, sched j) := by
              intro u huPi
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun i : Fin L => (start + i.val) / r ∉ InnerIdx)]
              congr 1
              simp only [not_not]
              -- Biject {i : Fin L | (start + i)/r ∈ InnerIdx} with InnerIdx ×ˢ Fin r!
              have hinner_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin L => (start + i.val) / r ∈ InnerIdx),
                  futWord u i =
                  ∑ q ∈ InnerIdx ×ˢ (Finset.univ : Finset (Fin r)),
                    if h : q.1 < m then u ⟨q.1, h⟩ q.2 else 0 := by
                refine Finset.sum_bij (fun i _ => ((start + i.val) / r,
                    ⟨(start + i.val) % r, Nat.mod_lt _ hr_pos⟩)) ?_ ?_ ?_ ?_
                · intro i hi
                  exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_univ _⟩
                · intro i₁ _ i₂ _ hq
                  simp only [Prod.mk.injEq, Fin.ext_iff] at hq
                  have h1 := Nat.div_add_mod (start + i₁.val) r
                  have h2 := Nat.div_add_mod (start + i₂.val) r
                  rw [hq.1, hq.2] at h1
                  exact Fin.ext (by omega)
                · intro q hq
                  have hqIn := (Finset.mem_product.mp hq).1
                  have hq_bounds := Finset.mem_Ico.mp hqIn
                  have hge_s : start ≤ q.1 * r + q.2.val := by
                    have h1 : j_lo * r ≤ q.1 * r := Nat.mul_le_mul_right r hq_bounds.1
                    dsimp only [start]; omega
                  have hstL : start + L = m * r - t := by dsimp only [start]; omega
                  have hlt_sL : q.1 * r + q.2.val < start + L := by
                    have h1 : (q.1 + 1) * r ≤ j_hi * r := Nat.mul_le_mul_right r hq_bounds.2
                    have h2 : q.2.val < r := q.2.isLt
                    have h3 : (q.1 + 1) * r = q.1 * r + r := by ring
                    omega
                  refine ⟨⟨q.1 * r + q.2.val - start, by omega⟩, ?_, ?_⟩
                  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    rw [Nat.add_sub_cancel' hge_s, mul_right_add_div hr_pos q.2.isLt]
                    exact hqIn
                  · ext
                    · dsimp; rw [Nat.add_sub_cancel' hge_s, mul_right_add_div hr_pos q.2.isLt]
                    · dsimp; rw [Nat.add_sub_cancel' hge_s, mul_right_add_mod q.2.isLt]
                · intro i hi
                  have hlt : start + i.val < m * r := by have := i.isLt; omega
                  have hdiv_lt : (start + i.val) / r < m :=
                    Nat.div_lt_of_lt_mul (by linarith [mul_comm m r])
                  dsimp only [futWord, flattenBlocks]
                  simp only [hlt, hdiv_lt, ↓reduceDIte]
              rw [hinner_sum, Finset.sum_product]
              apply Finset.sum_congr rfl
              intro j hj
              have hjm : j < m := (Finset.mem_Ico.mp (hInner_sub hj)).2
              simp only [hjm, ↓reduceDIte]
              exact (mem_posCompFinset.mp ((Fintype.mem_piFinset.mp huPi) ⟨j, hjm⟩)).2
            dsimp only [s_fut]
            rw [hsplit_sum w hwPi, hsplit_sum w₀ hw₀P]
            congr 1
            exact Finset.sum_congr rfl (fun i hi => hblk_eq i (Finset.mem_filter.mp hi).2)
        -- Also futWord is injective on Bad.filter (proj = p)
        have hfut_inj : Set.InjOn futWord (Bad.filter (fun w => proj w = p)) := by
          intro w₁ hw₁ w₂ hw₂ hfeq
          have hpeq : proj w₁ = proj w₂ :=
            (Finset.mem_filter.mp hw₁).2.trans (Finset.mem_filter.mp hw₂).2.symm
          funext j idx
          by_cases hj1 : j.val < m - k
          · exact congrFun (congrFun (congrArg Prod.fst hpeq) ⟨j.val, hj1⟩) idx
          · by_cases hjIn : j.val ∈ InnerIdx
            · have hj_bounds := Finset.mem_Ico.mp hjIn
              have hge_s : start ≤ j.val * r + idx.val := by
                have h1 : j_lo * r ≤ j.val * r := Nat.mul_le_mul_right r hj_bounds.1
                dsimp only [start]; omega
              have hstL : start + L = m * r - t := by dsimp only [start]; omega
              have hlt_sL : j.val * r + idx.val < start + L := by
                have h1 : (j.val + 1) * r ≤ j_hi * r := Nat.mul_le_mul_right r hj_bounds.2
                have h2 : idx.val < r := idx.isLt
                have h3 : (j.val + 1) * r = j.val * r + r := by ring
                omega
              have hfi := congrFun hfeq ⟨j.val * r + idx.val - start, by omega⟩
              dsimp only [futWord] at hfi
              rw [Nat.add_sub_cancel' hge_s, flattenBlocks_eq_at hr_pos, flattenBlocks_eq_at hr_pos] at hfi
              exact hfi
            · have hout : j.val ∈ OuterIdx :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, j.isLt⟩, hjIn⟩
              exact congrFun (congrFun (congrArg Prod.snd hpeq) ⟨j.val, hout⟩) idx
        -- And every w in the fiber maps into the future-window bad set of size ≤ 3 * D^2
        have hs_ge_L : L ≤ s_fut := by
          have hmem0 := hsum_same w₀ hw₀
          rw [mem_posCompFinset] at hmem0
          calc L = ∑ _i : Fin L, 1 := by simp
            _ ≤ ∑ i : Fin L, futWord w₀ i := Finset.sum_le_sum (fun i _ => hmem0.1 i)
            _ = s_fut := hmem0.2
        by_cases hD0 : D = 0
        · -- Impossible since reconHeight ≥ 1 > 0
          exfalso
          have hbad0 := (Finset.mem_filter.mp hw₀B).2
          have hpos1 : 1 ≤ reconHeight (shiftSeq (flattenBlocks w₀) (m * r - t - 2 * L)) L :=
            reconHeight_pos _ _
          have h1R : (1 : ℝ) ≤ lam ^ L := le_trans (by exact_mod_cast hpos1) hbad0
          have hD1 : 1 ≤ D := Nat.le_floor h1R
          omega
        · have hD1 : 1 ≤ D := by omega
          have hmaps_fut : ∀ w ∈ Bad.filter (fun w => proj w = p),
              futWord w ∈ (PosCompFinset L s_fut).filter (fun b =>
                ∃ u : ℤ, ∃ d : ℕ, 1 ≤ d ∧ d ≤ D ∧ u.natAbs ≤ D ∧
                  ((2 : ℤ) ^ s_fut ∣ (3 : ℤ) ^ L * u + (affConst (padComp b) L : ℤ) * (d : ℤ))) := by
            intro w hw
            have hwB := (Finset.mem_filter.mp hw).1
            have hle_lam := (Finset.mem_filter.mp hwB).2
            have hle_D : reconHeight (shiftSeq (flattenBlocks w) (m * r - t - 2 * L)) L ≤ D :=
              Nat.le_floor hle_lam
            obtain ⟨u, d, hmc, hmin⟩ := reconHeight_spec (shiftSeq (flattenBlocks w) (m * r - t - 2 * L)) L
            rw [middleCompatible_iff_congs] at hmc
            have hfut_mem := hsum_same w hw
            refine Finset.mem_filter.mpr ⟨hfut_mem, u, d, hmc.1,
              le_trans (le_trans (le_max_right _ _) hmin) hle_D,
              le_trans (le_trans (le_max_left _ _) hmin) hle_D, ?_⟩
            -- Match futureSum and affConst (shiftSeq ...) with s_fut and affConst (padComp (futWord w))
            have hagree : ∀ i < L, shiftSeq (shiftSeq (flattenBlocks w) (m * r - t - 2 * L)) L i =
                padComp (futWord w) i := by
              intro i hi
              simp only [shiftSeq, padComp, hi, ↓reduceDIte, futWord]
              congr 1; dsimp only [start]; omega
            have hB_eq : futureSum (shiftSeq (flattenBlocks w) (m * r - t - 2 * L)) L = s_fut := by
              rw [futureSum_eq_shift, valSum_congr_38b hagree]
              have hval_eq : valSum (padComp (futWord w)) L = ∑ i : Fin L, futWord w i := by
                unfold valSum
                rw [← Fin.sum_univ_eq_sum_range (fun i => padComp (futWord w) i) L]
                apply Finset.sum_congr rfl
                intro i _; simp [padComp, i.isLt]
              rw [hval_eq, (mem_posCompFinset.mp hfut_mem).2]
            have hC_eq : affConst (shiftSeq (shiftSeq (flattenBlocks w) (m * r - t - 2 * L)) L) L =
                affConst (padComp (futWord w)) L := affConst_congr_38b hagree
            rw [← hB_eq, ← hC_eq]
            exact hmc.2.2
          exact le_trans (Finset.card_le_card_of_injOn futWord hmaps_fut hfut_inj)
            (future_window_recon_card_le (by omega) hs_ge_L hD1 hD_lt_2L)
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    -- Sum fiber bounds over OuterSpace
    have hcard_sum : Bad.card = ∑ p ∈ OuterSpace, (Bad.filter (fun w => proj w = p)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hprod_outer : (∏ j : OuterIdx, (PosCompFinset r (sched j.val)).card) =
        ∏ j ∈ OuterIdx, (PosCompFinset r (sched j)).card :=
      Finset.prod_coe_sort OuterIdx (fun j => (PosCompFinset r (sched j)).card)
    calc Bad.card = ∑ p ∈ OuterSpace, (Bad.filter (fun w => proj w = p)).card := hcard_sum
      _ ≤ ∑ _p ∈ OuterSpace, (3 * D ^ 2) := Finset.sum_le_sum hfiber
      _ = OuterSpace.card * (3 * D ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (3 * D ^ 2) * (SchedValidFinset r sched lam L₀ (m - k)).card *
            (∏ j ∈ OuterIdx, (PosCompFinset r (sched j)).card) := by
          simp only [OuterSpace, Finset.card_product, Fintype.card_piFinset]
          rw [hprod_outer]
          ring
  -- Multiply both sides by ∏_{j ∈ InnerIdx} A_j and cast to ℝ
  have hmul_nat : Bad.card * (∏ j ∈ InnerIdx, (PosCompFinset r (sched j)).card) ≤
      (3 * D ^ 2) * (SchedValidFinset r sched lam L₀ (m - k)).card *
        (∏ j ∈ Finset.Ico (m - k) m, (PosCompFinset r (sched j)).card) := by
    rw [hprod_split]
    calc Bad.card * (∏ j ∈ InnerIdx, (PosCompFinset r (sched j)).card)
        ≤ ((3 * D ^ 2) * (SchedValidFinset r sched lam L₀ (m - k)).card *
            (∏ j ∈ OuterIdx, (PosCompFinset r (sched j)).card)) *
            (∏ j ∈ InnerIdx, (PosCompFinset r (sched j)).card) :=
          Nat.mul_le_mul_right _ hBad_nat
      _ = (3 * D ^ 2) * (SchedValidFinset r sched lam L₀ (m - k)).card *
            ((∏ j ∈ OuterIdx, (PosCompFinset r (sched j)).card) *
              (∏ j ∈ InnerIdx, (PosCompFinset r (sched j)).card)) := by ring
  have hmul_R : (Bad.card : ℝ) * (∏ j ∈ InnerIdx, ((PosCompFinset r (sched j)).card : ℝ)) ≤
      (3 * (D : ℝ) ^ 2) * ((SchedValidFinset r sched lam L₀ (m - k)).card : ℝ) *
        (∏ j ∈ Finset.Ico (m - k) m, ((PosCompFinset r (sched j)).card : ℝ)) := by
    have hcast : ((Bad.card * (∏ j ∈ InnerIdx, (PosCompFinset r (sched j)).card) : ℕ) : ℝ) ≤
        (((3 * D ^ 2) * (SchedValidFinset r sched lam L₀ (m - k)).card *
          (∏ j ∈ Finset.Ico (m - k) m, (PosCompFinset r (sched j)).card) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hmul_nat
    push_cast at hcast
    exact hcast
  have hD2_le : (D : ℝ) ^ 2 ≤ (lam ^ 2) ^ L := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le 2
    rwa [← pow_mul, mul_comm L 2, pow_mul] at h1
  have hW_nn : (0 : ℝ) ≤ ((SchedValidFinset r sched lam L₀ (m - k)).card : ℝ) := Nat.cast_nonneg _
  have hP_nn : (0 : ℝ) ≤ ∏ j ∈ Finset.Ico (m - k) m, ((PosCompFinset r (sched j)).card : ℝ) :=
    Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have h3D_le : 3 * (D : ℝ) ^ 2 ≤ 3 * (lam ^ 2) ^ L := mul_le_mul_of_nonneg_left hD2_le (by norm_num)
  exact le_trans hmul_R (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3D_le hW_nn) hP_nn)

/-- **Scheduled Varying-Alphabet Survival Theorem:**
If `1 ≤ r ≤ s_r`, `∀ j, s_r ≤ sched j`, `A = C(s_r - 1, r - 1)`, `0 < lam < 2`, `0 < θ < 1`,
and `q := lam^2 * (θ⁻¹)^(2 / r) * A^(-1 / r) < 1`, then there exists `L₀ ≥ 2 * r` such that for
EVERY `m : ℕ`:
  `θ * A_m * |W_m| ≤ |W_{m+1}|`  and  `(θ * A)^m ≤ |W_m|`! -/
theorem scheduled_block_survival {r s_r : ℕ} (hr : 1 ≤ r) (hsr : r ≤ s_r)
    (sched : ℕ → ℕ) (hsched : ∀ j, s_r ≤ sched j)
    {lam θ : ℝ} (hlam : 0 < lam) (hlam2 : lam < 2) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hbase : lam ^ (2 * r) < ((Nat.choose (s_r - 1) (r - 1) : ℕ) : ℝ) * θ ^ 2) :
    ∃ L₀ : ℕ, 2 * r ≤ L₀ ∧
      (∀ m : ℕ, θ * ((PosCompFinset r (sched m)).card : ℝ) *
          ((SchedValidFinset r sched lam L₀ m).card : ℝ) ≤
          ((SchedValidFinset r sched lam L₀ (m + 1)).card : ℝ)) ∧
      (∀ m : ℕ, (θ * ((Nat.choose (s_r - 1) (r - 1) : ℕ) : ℝ)) ^ m ≤
          ((SchedValidFinset r sched lam L₀ m).card : ℝ)) := by
  set A : ℕ := Nat.choose (s_r - 1) (r - 1)
  have hA_card : (PosCompFinset r s_r).card = A := card_posCompositions_eq_choose s_r r hr hsr
  have hA_ge : ∀ j, A ≤ (PosCompFinset r (sched j)).card := by
    intro j; rw [← hA_card]; exact card_posCompositions_mono hr hsr (hsched j)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by
    have : 1 ≤ A := Nat.choose_pos (by omega)
    exact_mod_cast (by omega : 0 < A)
  -- Per-L decay ratio β = (lam^{2r} / (A * θ^2))^(1 / r) < 1
  set γ : ℝ := lam ^ (2 * r) / ((A : ℝ) * θ ^ 2)
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt1 : γ < 1 := (div_lt_one (by positivity)).mpr hbase
  set β : ℝ := γ ^ ((1 : ℝ) / (r : ℝ))
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hγ_pos _
  have hβ_lt1 : β < 1 := Real.rpow_lt_one (le_of_lt hγ_pos) hγ_lt1 (by positivity)
  have hβ_pow : β ^ r = γ := by
    dsimp only [β]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hγ_pos)]
    have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    rw [one_div_mul_cancel hrne, Real.rpow_one]
  -- Choose L₀ ≥ 2*r so that C_const * β^L₀ / (1 - β) ≤ 1 - θ
  set C_const : ℝ := 3 * (r : ℝ) * (θ⁻¹) ^ 2 * (A : ℝ) ^ 2
  have hC_pos : 0 < C_const := by positivity
  have htend : Tendsto (fun L : ℕ => β ^ L) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hβ_pos) hβ_lt1
  have hε_pos : 0 < (1 - θ) * (1 - β) / C_const := by
    have h1 : 0 < 1 - θ := sub_pos.mpr hθ1
    have h2 : 0 < 1 - β := sub_pos.mpr hβ_lt1
    positivity
  obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp htend) _ hε_pos
  set L₀ : ℕ := max (2 * r) L₁
  have hL₀_ge : 2 * r ≤ L₀ := le_max_left _ _
  have hβL₀ : C_const * (β ^ L₀ / (1 - β)) ≤ 1 - θ := by
    have hsmall := hL₁ L₀ (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (le_of_lt hβ_pos) L₀)] at hsmall
    have h1mβ : 0 < 1 - β := sub_pos.mpr hβ_lt1
    rw [← mul_div_assoc, div_le_iff₀ h1mβ]
    rw [lt_div_iff₀ hC_pos] at hsmall
    linarith
  -- Now prove the survival invariant by strong induction on m
  let W : ℕ → ℝ := fun m => ((SchedValidFinset r sched lam L₀ m).card : ℝ)
  have hW0 : W 0 = 1 := by
    have heq : SchedValidFinset r sched lam L₀ 0 = Finset.univ := by
      ext w
      simp only [SchedValidFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, iff_true]
      exact ⟨fun j => Fin.elim0 j, fun L hL s hs => by omega⟩
    dsimp only [W]; rw [heq]; simp
  have hstep_all : ∀ m : ℕ, θ * ((PosCompFinset r (sched m)).card : ℝ) * W m ≤ W (m + 1) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      -- Step from m to m + 1
      let Ext : Finset (Fin (m + 1) → Fin r → ℕ) :=
        (Fintype.piFinset (fun j : Fin (m + 1) => PosCompFinset r (sched j.val))).filter (fun w =>
          (fun j : Fin m => w ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ∈ SchedValidFinset r sched lam L₀ m)
      have hExt_card : (Ext.card : ℝ) = ((PosCompFinset r (sched m)).card : ℝ) * W m := by
        let e := snocEquiv (Fin r → ℕ) m
        have hnat : Ext.card = (PosCompFinset r (sched m)).card *
            (SchedValidFinset r sched lam L₀ m).card := by
          have hbij : Ext.card = ((SchedValidFinset r sched lam L₀ m) ×ˢ
              PosCompFinset r (sched m)).card := by
            refine Finset.card_bij (fun u _ => e.symm u) ?_ ?_ ?_
            · intro u hu
              have hu1 := (Finset.mem_filter.mp hu).1
              have hu2 := (Finset.mem_filter.mp hu).2
              simp only [e, snocEquiv, Finset.mem_product]
              exact ⟨hu2, (Fintype.mem_piFinset.mp hu1) ⟨m, Nat.lt_succ_self m⟩⟩
            · intro u₁ _ u₂ _ h; exact e.symm.injective h
            · intro p hp
              obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
              refine ⟨e p, ?_, e.left_inv p⟩
              simp only [Ext, Finset.mem_filter, Fintype.mem_piFinset]
              have hpref : (fun j : Fin m => e p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = p.1 := by
                funext j; exact snocWord_cast p.1 p.2 j
              refine ⟨fun j => ?_, by rwa [hpref]⟩
              by_cases hj : j.val < m
              · have h1 := snocWord_cast p.1 p.2 ⟨j.val, hj⟩
                have h2 := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp1).1) ⟨j.val, hj⟩
                simpa [e, snocEquiv, snocWord, hj] using h2
              · have hjeq : j.val = m := by omega
                have hlast : e p j = p.2 := by
                  have : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjeq
                  rw [this]; exact snocWord_last p.1 p.2
                rw [hlast, hjeq]; exact hp2
          rw [hbij, Finset.card_product, mul_comm]
        dsimp only [W]
        exact_mod_cast hnat
      let Legal := SchedValidFinset r sched lam L₀ (m + 1)
      have hLegal_sub : Legal ⊆ Ext := by
        intro w hw
        have hwPi := (Finset.mem_filter.mp hw).1
        have hwOk := (Finset.mem_filter.mp hw).2
        simp only [Ext, Finset.mem_filter, hwPi, true_and, SchedValidFinset, Fintype.mem_piFinset]
        refine ⟨fun j => (Fintype.mem_piFinset.mp hwPi) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
          fun L hL s hs => ?_⟩
        have hok := hwOk L hL s (by nlinarith)
        have hcongr : reconHeight (shiftSeq (flattenBlocks (fun j : Fin m => w ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) s) L =
            reconHeight (shiftSeq (flattenBlocks w) s) L := by
          apply reconHeight_congr
          intro i hi
          have h1 : s + i < m * r := by omega
          have h2 : s + i < (m + 1) * r := by nlinarith
          simp only [shiftSeq, flattenBlocks, h1, h2, ↓reduceDIte]
        rwa [hcongr]
      -- Cover Ext \ Legal by bad pairs (L, t) ∈ Icc L₀ ((m+1)*r / 2) ×ˢ range r
      let BadPair : ℕ × ℕ → Finset (Fin (m + 1) → Fin r → ℕ) := fun p =>
        Ext.filter (fun w =>
          2 * p.1 + p.2 ≤ (m + 1) * r ∧
          (reconHeight (shiftSeq (flattenBlocks w) ((m + 1) * r - p.2 - 2 * p.1)) p.1 : ℝ) ≤ lam ^ p.1)
      let Pairs : Finset (ℕ × ℕ) := Finset.Icc L₀ ((m + 1) * r / 2) ×ˢ Finset.range r
      have hDiff_sub : Ext \ Legal ⊆ Pairs.biUnion BadPair := by
        intro w hw
        rw [Finset.mem_sdiff] at hw
        have hwExt := (Finset.mem_filter.mp hw.1).2
        have hwPi := (Finset.mem_filter.mp hw.1).1
        have hnotL : ¬ ∀ L : ℕ, L₀ ≤ L → ∀ s : ℕ, s + 2 * L ≤ (m + 1) * r →
            lam ^ L < (reconHeight (shiftSeq (flattenBlocks w) s) L : ℝ) := by
          intro hall; exact hw.2 (Finset.mem_filter.mpr ⟨hwPi, hall⟩)
        push Not at hnotL
        obtain ⟨L, hL, s, hs, hbad⟩ := hnotL
        have hgt_mr : m * r < s + 2 * L := by
          by_contra hle
          have hok := (Finset.mem_filter.mp hwExt).2 L hL s (by omega)
          have hcongr : reconHeight (shiftSeq (flattenBlocks (fun j : Fin m => w ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) s) L =
              reconHeight (shiftSeq (flattenBlocks w) s) L := by
            apply reconHeight_congr
            intro i hi
            have h1 : s + i < m * r := by omega
            have h2 : s + i < (m + 1) * r := by omega
            simp only [shiftSeq, flattenBlocks, h1, h2, ↓reduceDIte]
          rw [hcongr] at hok; linarith
        set t : ℕ := (m + 1) * r - (s + 2 * L)
        have ht_lt : t < r := by
          have hmr1 : (m + 1) * r = m * r + r := by ring
          dsimp only [t]; omega
        have hs_eq : s = (m + 1) * r - t - 2 * L := by dsimp only [t]; omega
        refine Finset.mem_biUnion.mpr ⟨(L, t), Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hL, by omega⟩, Finset.mem_range.mpr ht_lt⟩, ?_⟩
        simp only [BadPair, Finset.mem_filter]
        exact ⟨hw.1, by omega, by rwa [← hs_eq]⟩
      -- Backward product bound from inductive hypothesis:
      -- for 1 ≤ k ≤ m + 1, W (m + 1 - k) * ∏_{j ∈ Ico (m + 1 - k) m} A_j ≤ (θ⁻¹)^(k - 1) * W m
      have hback : ∀ k : ℕ, 1 ≤ k → k ≤ m + 1 →
          W (m + 1 - k) * (∏ j ∈ Finset.Ico (m + 1 - k) m, ((PosCompFinset r (sched j)).card : ℝ)) ≤
            (θ⁻¹) ^ (k - 1) * W m := by
        intro k hk1 hkm
        obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
        induction d with
        | zero => simp
        | succ d ihd =>
          have hsub : m + 1 - (d + 1 + 1) = m - (d + 1) := by omega
          have hsub1 : m + 1 - (d + 1) = m - d := by omega
          have hprev := ihd (by omega) (by omega)
          have hstep_d := ih (m - (d + 1)) (by omega)
          have hmd : m - (d + 1) + 1 = m - d := by omega
          rw [hmd] at hstep_d
          have hprod_split :
              ∏ j ∈ Finset.Ico (m - (d + 1)) m, ((PosCompFinset r (sched j)).card : ℝ) =
                ((PosCompFinset r (sched (m - (d + 1)))).card : ℝ) *
                  ∏ j ∈ Finset.Ico (m - d) m, ((PosCompFinset r (sched j)).card : ℝ) := by
            have hcons : Finset.Ico (m - (d + 1)) m =
                insert (m - (d + 1)) (Finset.Ico (m - d) m) := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hcons, Finset.prod_insert (by simp; omega)]
          rw [hsub, hprod_split]
          rw [hsub1] at hprev
          have hW_div : ((PosCompFinset r (sched (m - (d + 1)))).card : ℝ) * W (m - (d + 1)) ≤
              θ⁻¹ * W (m - d) := by
            rw [le_inv_mul_iff₀ hθ0]
            linarith
          have hprod_nn : 0 ≤ ∏ j ∈ Finset.Ico (m - d) m, ((PosCompFinset r (sched j)).card : ℝ) :=
            Finset.prod_nonneg (fun j _ => Nat.cast_nonneg _)
          calc W (m - (d + 1)) * (((PosCompFinset r (sched (m - (d + 1)))).card : ℝ) *
                ∏ j ∈ Finset.Ico (m - d) m, ((PosCompFinset r (sched j)).card : ℝ))
              = (((PosCompFinset r (sched (m - (d + 1)))).card : ℝ) * W (m - (d + 1))) *
                ∏ j ∈ Finset.Ico (m - d) m, ((PosCompFinset r (sched j)).card : ℝ) := by ring
            _ ≤ (θ⁻¹ * W (m - d)) *
                ∏ j ∈ Finset.Ico (m - d) m, ((PosCompFinset r (sched j)).card : ℝ) :=
                mul_le_mul_of_nonneg_right hW_div hprod_nn
            _ = θ⁻¹ * (W (m - d) * ∏ j ∈ Finset.Ico (m - d) m, ((PosCompFinset r (sched j)).card : ℝ)) := by ring
            _ ≤ θ⁻¹ * ((θ⁻¹) ^ d * W m) := mul_le_mul_of_nonneg_left hprev (by positivity)
            _ = (θ⁻¹) ^ (d + 1) * W m := by rw [pow_succ']; ring
      -- Bound each (BadPair (L, t)).card ≤ (3 * (θ⁻¹)^2 * A^2) * β^L * (A_m * W m)
      have hBadPair_bound : ∀ p ∈ Pairs,
          ((BadPair p).card : ℝ) ≤
            (3 * (θ⁻¹) ^ 2 * (A : ℝ) ^ 2) * β ^ p.1 *
              (((PosCompFinset r (sched m)).card : ℝ) * W m) := by
        intro p hp
        obtain ⟨hL_mem, ht_mem⟩ := Finset.mem_product.mp hp
        have hL_ge : L₀ ≤ p.1 := (Finset.mem_Icc.mp hL_mem).1
        have ht_lt : p.2 < r := Finset.mem_range.mp ht_mem
        by_cases hfit : 2 * p.1 + p.2 ≤ (m + 1) * r
        · have hbw := sched_bad_window_card_le hr sched (fun j => le_trans hsr (hsched j))
            hlam hlam2 hL₀_ge hL_ge ht_lt hfit (Nat.succ_pos m)
          obtain ⟨hk1, hkm, hmk_jlo, hjlo_jhi, hjhi_m, hcard_ineq⟩ := hbw
          set k := (2 * p.1 + p.2 + r - 1) / r
          set j_lo := ((m + 1) * r - p.2 - p.1 + r - 1) / r
          set j_hi := ((m + 1) * r - p.2) / r
          -- Lower bound ∏_{j ∈ Ico j_lo j_hi} A_j ≥ A^(j_hi - j_lo)
          have hinner_ge : (A : ℝ) ^ (j_hi - j_lo) ≤
              ∏ j ∈ Finset.Ico j_lo j_hi, ((PosCompFinset r (sched j)).card : ℝ) := by
            have hnat : A ^ (j_hi - j_lo) ≤
                ∏ j ∈ Finset.Ico j_lo j_hi, (PosCompFinset r (sched j)).card := by
              calc A ^ (j_hi - j_lo)
                  = ∏ _j ∈ Finset.Ico j_lo j_hi, A := by rw [Finset.prod_const, Nat.card_Ico]
                _ ≤ ∏ j ∈ Finset.Ico j_lo j_hi, (PosCompFinset r (sched j)).card :=
                    Finset.prod_le_prod (fun j _ => hA_ge j)
            exact_mod_cast hnat
          -- Split ∏_{j ∈ Ico (m+1-k) (m+1)} A_j = A_m * ∏_{j ∈ Ico (m+1-k) m} A_j
          have hprod_m : ∏ j ∈ Finset.Ico (m + 1 - k) (m + 1), ((PosCompFinset r (sched j)).card : ℝ) =
              ((PosCompFinset r (sched m)).card : ℝ) *
                ∏ j ∈ Finset.Ico (m + 1 - k) m, ((PosCompFinset r (sched j)).card : ℝ) := by
            have hsnoc : Finset.Ico (m + 1 - k) (m + 1) = insert m (Finset.Ico (m + 1 - k) m) := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hsnoc, Finset.prod_insert (by simp)]
          -- Note BadPair p ⊆ the Bad of sched_bad_window_card_le
          have hsub_bad : (BadPair p).card ≤
              (Ext.filter (fun w =>
                (reconHeight (shiftSeq (flattenBlocks w) ((m + 1) * r - p.2 - 2 * p.1)) p.1 : ℝ) ≤
                  lam ^ p.1)).card := by
            apply Finset.card_le_card
            intro w hw
            simp only [BadPair, Finset.mem_filter] at hw ⊢
            exact ⟨hw.1, hw.2.2⟩
          have hbad_prod : ((BadPair p).card : ℝ) * (A : ℝ) ^ (j_hi - j_lo) ≤
              3 * (lam ^ 2) ^ p.1 * (θ⁻¹) ^ (k - 1) *
                (((PosCompFinset r (sched m)).card : ℝ) * W m) := by
            calc ((BadPair p).card : ℝ) * (A : ℝ) ^ (j_hi - j_lo)
                ≤ ((Ext.filter (fun w =>
                    (reconHeight (shiftSeq (flattenBlocks w) ((m + 1) * r - p.2 - 2 * p.1)) p.1 : ℝ) ≤
                      lam ^ p.1)).card : ℝ) *
                    ∏ j ∈ Finset.Ico j_lo j_hi, ((PosCompFinset r (sched j)).card : ℝ) :=
                  mul_le_mul (by exact_mod_cast hsub_bad) hinner_ge (by positivity) (Nat.cast_nonneg _)
              _ ≤ 3 * (lam ^ 2) ^ p.1 * W (m + 1 - k) *
                    ∏ j ∈ Finset.Ico (m + 1 - k) (m + 1), ((PosCompFinset r (sched j)).card : ℝ) := hcard_ineq
              _ = 3 * (lam ^ 2) ^ p.1 * ((PosCompFinset r (sched m)).card : ℝ) *
                    (W (m + 1 - k) * ∏ j ∈ Finset.Ico (m + 1 - k) m, ((PosCompFinset r (sched j)).card : ℝ)) := by
                  rw [hprod_m]; ring
              _ ≤ 3 * (lam ^ 2) ^ p.1 * ((PosCompFinset r (sched m)).card : ℝ) * ((θ⁻¹) ^ (k - 1) * W m) :=
                  mul_le_mul_of_nonneg_left (hback k hk1 hkm) (by positivity)
              _ = 3 * (lam ^ 2) ^ p.1 * (θ⁻¹) ^ (k - 1) *
                    (((PosCompFinset r (sched m)).card : ℝ) * W m) := by ring
          -- Exponent comparison: r * (k - 1) ≤ 2 * L + 2 * r and L ≤ r * (j_hi - j_lo + 2)
          have hk_exp : r * (k - 1) ≤ 2 * p.1 + 2 * r := by
            have h1 : k * r ≤ 2 * p.1 + p.2 + r - 1 := by
              dsimp only [k]; rw [mul_comm]; exact Nat.mul_div_le _ _
            have : r * (k - 1) ≤ k * r := by rw [mul_comm]; exact Nat.mul_le_mul_right r (Nat.sub_le k 1)
            omega
          have hc_exp : p.1 ≤ r * (j_hi - j_lo + 2) := by
            have h1 : j_lo * r ≤ (m + 1) * r - p.2 - p.1 + r - 1 := by
              dsimp only [j_lo]; rw [mul_comm]; exact Nat.mul_div_le _ _
            have h2 : (m + 1) * r - p.2 < (j_hi + 1) * r := by
              have := Nat.div_add_mod ((m + 1) * r - p.2) r
              have hmod := Nat.mod_lt ((m + 1) * r - p.2) (by omega : 0 < r)
              dsimp only [j_hi]; nlinarith
            have h3 : (j_hi - j_lo) * r = j_hi * r - j_lo * r := Nat.sub_mul j_hi j_lo r
            have h4 : r * (j_hi - j_lo + 2) = (j_hi - j_lo) * r + 2 * r := by ring
            have h5 : (j_hi + 1) * r = j_hi * r + r := by ring
            omega
          -- Raise to r-th power to prove:
          -- (lam^2)^p.1 * (θ⁻¹)^(k-1) / A^(j_hi - j_lo) ≤ (θ⁻¹)^2 * A^2 * β^p.1
          have hrate_pow : ((lam ^ 2) ^ p.1 * (θ⁻¹) ^ (k - 1)) ^ r ≤
              ((θ⁻¹) ^ 2 * (A : ℝ) ^ 2 * β ^ p.1 * (A : ℝ) ^ (j_hi - j_lo)) ^ r := by
            have hθinv_ge1 : (1 : ℝ) ≤ θ⁻¹ := (one_le_inv₀ hθ0).mpr (le_of_lt hθ1)
            have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by
              have : 1 ≤ A := Nat.choose_pos (by omega); exact_mod_cast this
            have hL1 : ((lam ^ 2) ^ p.1) ^ r = (lam ^ (2 * r)) ^ p.1 := by
              rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
            have hθ1_le : ((θ⁻¹) ^ (k - 1)) ^ r ≤ (θ⁻¹) ^ (2 * p.1 + 2 * r) := by
              rw [← pow_mul, mul_comm (k - 1) r]
              exact pow_le_pow_right₀ hθinv_ge1 hk_exp
            have hA1_ge : (A : ℝ) ^ p.1 ≤ ((A : ℝ) ^ 2 * (A : ℝ) ^ (j_hi - j_lo)) ^ r := by
              rw [← pow_add, ← pow_mul, mul_comm _ r]
              exact pow_le_pow_right₀ hA_ge1 (by rw [add_comm 2 (j_hi - j_lo)]; exact hc_exp)
            have hβr : (β ^ p.1) ^ r = γ ^ p.1 := by
              rw [← pow_mul, mul_comm p.1 r, pow_mul, hβ_pow]
            have hrhs : ((θ⁻¹) ^ 2 * (A : ℝ) ^ 2 * β ^ p.1 * (A : ℝ) ^ (j_hi - j_lo)) ^ r =
                (θ⁻¹) ^ (2 * r) * γ ^ p.1 * ((A : ℝ) ^ 2 * (A : ℝ) ^ (j_hi - j_lo)) ^ r := by
              calc ((θ⁻¹) ^ 2 * (A : ℝ) ^ 2 * β ^ p.1 * (A : ℝ) ^ (j_hi - j_lo)) ^ r
                  = (((θ⁻¹) ^ 2) ^ r) * ((β ^ p.1) ^ r) * (((A : ℝ) ^ 2 * (A : ℝ) ^ (j_hi - j_lo)) ^ r) := by
                    rw [← mul_pow, ← mul_pow]; ring
                _ = (θ⁻¹) ^ (2 * r) * γ ^ p.1 * ((A : ℝ) ^ 2 * (A : ℝ) ^ (j_hi - j_lo)) ^ r := by
                    rw [← pow_mul, hβr]
            rw [mul_pow, hL1, hrhs]
            have hγ_eq : γ ^ p.1 * (A : ℝ) ^ p.1 = (lam ^ (2 * r)) ^ p.1 * (θ⁻¹) ^ (2 * p.1) := by
              dsimp only [γ]
              rw [div_pow, mul_pow, div_mul_eq_mul_div, inv_pow, ← pow_mul]
              have hA_ne : (A : ℝ) ^ p.1 ≠ 0 := by positivity
              have hθ_ne : θ ^ (2 * p.1) ≠ 0 := by positivity
              field_simp [hA_ne, hθ_ne]
              exact pow_mul θ 2 p.1
            calc (lam ^ (2 * r)) ^ p.1 * ((θ⁻¹) ^ (k - 1)) ^ r
                ≤ (lam ^ (2 * r)) ^ p.1 * (θ⁻¹) ^ (2 * p.1 + 2 * r) :=
                  mul_le_mul_of_nonneg_left hθ1_le (by positivity)
              _ = (θ⁻¹) ^ (2 * r) * ((lam ^ (2 * r)) ^ p.1 * (θ⁻¹) ^ (2 * p.1)) := by
                  rw [pow_add]; ring
              _ = (θ⁻¹) ^ (2 * r) * (γ ^ p.1 * (A : ℝ) ^ p.1) := by rw [hγ_eq]
              _ = (θ⁻¹) ^ (2 * r) * γ ^ p.1 * (A : ℝ) ^ p.1 := by ring
              _ ≤ (θ⁻¹) ^ (2 * r) * γ ^ p.1 * ((A : ℝ) ^ 2 * (A : ℝ) ^ (j_hi - j_lo)) ^ r :=
                  mul_le_mul_of_nonneg_left hA1_ge (by positivity)
          have hrate : (lam ^ 2) ^ p.1 * (θ⁻¹) ^ (k - 1) ≤
              (θ⁻¹) ^ 2 * (A : ℝ) ^ 2 * β ^ p.1 * (A : ℝ) ^ (j_hi - j_lo) :=
            le_of_pow_le_pow_left₀ (by omega) (by positivity) hrate_pow
          have hcomb : ((BadPair p).card : ℝ) * (A : ℝ) ^ (j_hi - j_lo) ≤
              ((3 * (θ⁻¹) ^ 2 * (A : ℝ) ^ 2) * β ^ p.1 *
                (((PosCompFinset r (sched m)).card : ℝ) * W m)) * (A : ℝ) ^ (j_hi - j_lo) := by
            calc ((BadPair p).card : ℝ) * (A : ℝ) ^ (j_hi - j_lo)
                ≤ 3 * ((lam ^ 2) ^ p.1 * (θ⁻¹) ^ (k - 1)) *
                    (((PosCompFinset r (sched m)).card : ℝ) * W m) := by linarith
              _ ≤ 3 * ((θ⁻¹) ^ 2 * (A : ℝ) ^ 2 * β ^ p.1 * (A : ℝ) ^ (j_hi - j_lo)) *
                    (((PosCompFinset r (sched m)).card : ℝ) * W m) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hrate (by norm_num))
                    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              _ = ((3 * (θ⁻¹) ^ 2 * (A : ℝ) ^ 2) * β ^ p.1 *
                    (((PosCompFinset r (sched m)).card : ℝ) * W m)) * (A : ℝ) ^ (j_hi - j_lo) := by ring
          exact le_of_mul_le_mul_right hcomb (by positivity)
        · -- Window doesn't even fit in (m + 1) * r, so BadPair p = ∅!
          have hemp : BadPair p = ∅ := by
            ext w; simp only [BadPair, Finset.mem_filter, Finset.notMem_empty, iff_false]
            intro ⟨_, h, _⟩; exact hfit h
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          positivity
      -- Sum over all pairs (L, t) ∈ Pairs
      have hcard_diff : (Ext.card : ℝ) - (Legal.card : ℝ) ≤
          ∑ p ∈ Pairs, ((BadPair p).card : ℝ) := by
        have hnat : Ext.card - Legal.card ≤ ∑ p ∈ Pairs, (BadPair p).card := by
          rw [← Finset.card_sdiff_of_subset hLegal_sub]
          exact le_trans (Finset.card_le_card hDiff_sub) Finset.card_biUnion_le
        have hle : Legal.card ≤ Ext.card := Finset.card_le_card hLegal_sub
        have hR : ((Ext.card - Legal.card : ℕ) : ℝ) ≤ ∑ p ∈ Pairs, ((BadPair p).card : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub hle] at hR; exact hR
      have hsum_pairs : ∑ p ∈ Pairs, ((BadPair p).card : ℝ) ≤
          (1 - θ) * (((PosCompFinset r (sched m)).card : ℝ) * W m) := by
        calc ∑ p ∈ Pairs, ((BadPair p).card : ℝ)
            ≤ ∑ p ∈ Pairs, (3 * (θ⁻¹) ^ 2 * (A : ℝ) ^ 2) * β ^ p.1 *
                (((PosCompFinset r (sched m)).card : ℝ) * W m) :=
              Finset.sum_le_sum hBadPair_bound
          _ = C_const * (∑ L ∈ Finset.Icc L₀ ((m + 1) * r / 2), β ^ L) *
                (((PosCompFinset r (sched m)).card : ℝ) * W m) := by
              dsimp only [Pairs, C_const]
              rw [Finset.sum_product]
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
                ← Finset.sum_mul]
              ring
          _ ≤ C_const * (β ^ L₀ / (1 - β)) * (((PosCompFinset r (sched m)).card : ℝ) * W m) := by
              have hgeom : ∑ L ∈ Finset.Icc L₀ ((m + 1) * r / 2), β ^ L ≤ β ^ L₀ / (1 - β) := by
                set N := (m + 1) * r / 2
                by_cases hLN : L₀ ≤ N
                · have hshift : ∑ L ∈ Finset.Icc L₀ N, β ^ L =
                      β ^ L₀ * ∑ j ∈ Finset.range (N + 1 - L₀), β ^ j := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_bij (fun L _ => L - L₀) ?_ ?_ ?_ ?_
                    · intro L hL; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hL; omega)
                    · intro L₁ hL₁ L₂ hL₂ h; have := Finset.mem_Icc.mp hL₁; have := Finset.mem_Icc.mp hL₂; omega
                    · intro j hj
                      refine ⟨L₀ + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
                    · intro L hL; have := Finset.mem_Icc.mp hL; rw [← pow_add, Nat.add_sub_cancel' this.1]
                  rw [hshift, geom_sum_eq (ne_of_lt hβ_lt1)]
                  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ_lt1
                  have hrew : (β ^ (N + 1 - L₀) - 1) / (β - 1) = (1 - β ^ (N + 1 - L₀)) / (1 - β) := by
                    field_simp [h1mβ.ne', (sub_ne_zero.mpr (ne_of_lt hβ_lt1))]; ring
                  rw [hrew, ← mul_div_assoc]
                  exact div_le_div_of_nonneg_right
                    (by nlinarith [pow_nonneg (le_of_lt hβ_pos) L₀, pow_nonneg (le_of_lt hβ_pos) (N + 1 - L₀)])
                    (le_of_lt h1mβ)
                · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
                  exact div_nonneg (pow_nonneg (le_of_lt hβ_pos) L₀) (le_of_lt (sub_pos.mpr hβ_lt1))
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hgeom (by dsimp only [C_const]; positivity))
                (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          _ ≤ (1 - θ) * (((PosCompFinset r (sched m)).card : ℝ) * W m) :=
              mul_le_mul_of_nonneg_right hβL₀
                (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hW_legal : W (m + 1) = (Legal.card : ℝ) := rfl
      linarith
  refine ⟨L₀, hL₀_ge, hstep_all, ?_⟩
  intro m
  induction m with
  | zero => simp [W, hW0]
  | succ m ih =>
    have hst := hstep_all m
    have hAm : (A : ℝ) ≤ ((PosCompFinset r (sched m)).card : ℝ) := by exact_mod_cast hA_ge m
    have hWm_nn : 0 ≤ W m := Nat.cast_nonneg _
    calc (θ * (A : ℝ)) ^ (m + 1) = (θ * (A : ℝ)) * (θ * (A : ℝ)) ^ m := by rw [pow_succ']
      _ ≤ (θ * (A : ℝ)) * W m := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ (θ * ((PosCompFinset r (sched m)).card : ℝ)) * W m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAm (le_of_lt hθ0)) hWm_nn
      _ ≤ W (m + 1) := hst

/-! ### Constant-Block Subshift & Unbounded-Valuation Witness Inside `CriticalShiftExclusion` -/

/-- Finite alphabet of positive compositions of `s_r` into `r` parts. -/
abbrev BlockAlpha (r s_r : ℕ) := { v : Fin r → ℕ // v ∈ PosCompFinset r s_r }

/-- Factor-closed language on `BlockAlpha r s_r` enforcing `lam^L < reconHeight` on every
valuation window of length `2L` (`L ≥ L₀`). -/
def ConstBlockLang (r s_r : ℕ) (lam : ℝ) (L₀ : ℕ) (m : ℕ) (w : Fin m → BlockAlpha r s_r) : Prop :=
  ∀ L : ℕ, L₀ ≤ L → ∀ s : ℕ, s + 2 * L ≤ m * r →
    lam ^ L < (reconHeight (shiftSeq (flattenBlocks (fun j => (w j).1)) s) L : ℝ)

lemma constBlockLang_factor_closed {r s_r : ℕ} (hr : 0 < r) (lam : ℝ) (L₀ : ℕ) :
    IsFactorClosed (ConstBlockLang r s_r lam L₀) := by
  intro n a m ham u hu L hL s hs
  have hok := hu L hL (a * r + s) (by
    have h1 : (a + m) * r ≤ n * r := Nat.mul_le_mul_right r ham
    have h2 : (a + m) * r = a * r + m * r := Nat.add_mul a m r
    omega)
  have hcongr : reconHeight (shiftSeq (flattenBlocks (fun j : Fin m => (u ⟨a + j.val, by omega⟩).1)) s) L =
      reconHeight (shiftSeq (flattenBlocks (fun j => (u j).1)) (a * r + s)) L := by
    apply reconHeight_congr
    intro i hi
    have h1 : s + i < m * r := by omega
    have h2 : a * r + s + i < n * r := by
      have : (a + m) * r ≤ n * r := Nat.mul_le_mul_right r ham
      have : (a + m) * r = a * r + m * r := Nat.add_mul a m r
      omega
    simp only [shiftSeq, flattenBlocks, h1, h2, ↓reduceDIte]
    have hdiv : (a * r + s + i) / r = a + (s + i) / r := by
      rw [add_assoc, mul_comm a r, Nat.mul_add_div hr]
    have hmod : (a * r + s + i) % r = (s + i) % r := by
      rw [add_assoc, mul_comm a r, Nat.mul_add_mod]
    have hsi_div : (s + i) / r < m := Nat.div_lt_of_lt_mul (by linarith [mul_comm m r])
    have hfin1 : (⟨a + (s + i) / r, by omega⟩ : Fin n) =
        ⟨(a * r + s + i) / r, Nat.div_lt_of_lt_mul (by linarith [mul_comm n r])⟩ :=
      Fin.ext hdiv.symm
    have hfin2 : (⟨(s + i) % r, Nat.mod_lt _ hr⟩ : Fin r) =
        ⟨(a * r + s + i) % r, Nat.mod_lt _ hr⟩ :=
      Fin.ext hmod.symm
    rw [hfin1, hfin2]
  rwa [hcongr]

lemma subshift_constBlockLang_mem {r s_r : ℕ} (hr : 0 < r) {lam : ℝ} {L₀ : ℕ}
    {x : ℕ → BlockAlpha r s_r} (hx : x ∈ SubshiftOf (ConstBlockLang r s_r lam L₀)) :
    flattenInfBlocks hr (fun j => (x j).1) ∈ CriticalShiftExclusion lam L₀ := by
  refine ⟨fun idx => (mem_posCompFinset.mp (x (idx / r)).2).1 _, fun i L hL => ?_⟩
  set m : ℕ := (i + 2 * L) / r + 1
  have hfit : i + 2 * L ≤ m * r := by
    have := Nat.div_add_mod (i + 2 * L) r
    have hmod := Nat.mod_lt (i + 2 * L) hr
    dsimp only [m]; nlinarith
  have hok := hx m L hL i hfit
  have hcongr : reconHeight (shiftSeq (flattenBlocks (fun j : Fin m => (x j.val).1)) i) L =
      reconHeight (shiftSeq (flattenInfBlocks hr (fun j => (x j).1)) i) L := by
    apply reconHeight_congr
    intro t ht
    have hlt : i + t < m * r := by omega
    simp only [shiftSeq, flattenBlocks, hlt, ↓reduceDIte, flattenInfBlocks]
  rwa [← hcongr]

/-- Concrete numerical bound: `1 / log₂ 3 ∈ (0, 1)` and `H_2(1 / log₂ 3) * log₂ 3 > 2 * log₂(31/20)`. -/
private lemma critical_entropy_beats_31_20 :
    let g : ℝ := Real.log 3 / Real.log 2
    (1 : ℝ) < g ∧ g < 2 ∧
    (31 / 20 : ℝ) ^ 2 < (2 : ℝ) ^ (g * binEntropy (1 / g)) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_gt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlog3_lt : Real.log 3 < 2 * Real.log 2 := by
    have h : Real.log 3 < Real.log (2 ^ 2) := Real.log_lt_log (by norm_num) (by norm_num)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  intro g
  have hg1 : 1 < g := (one_lt_div hlog2_pos).mpr hlog3_gt
  have hg2 : g < 2 := (div_lt_iff₀ hlog2_pos).mpr hlog3_lt
  refine ⟨hg1, hg2, ?_⟩
  -- Exact identity: 2^{g * binEntropy(1/g)} = g^g / (g - 1)^(g - 1)
  have hpow_eq : (2 : ℝ) ^ (g * binEntropy (1 / g)) =
      g ^ g / (g - 1) ^ (g - 1) := by
    have hg_pos : 0 < g := by linarith
    have hgm1_pos : 0 < g - 1 := by linarith
    have h1mg : 1 - 1 / g = (g - 1) / g := by field_simp [hg_pos.ne']
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos hg_pos, Real.rpow_def_of_pos hgm1_pos, ← Real.exp_sub]
    congr 1
    unfold binEntropy
    rw [h1mg, Real.log_div (by norm_num) hg_pos.ne', Real.log_one, zero_sub,
        Real.log_div hgm1_pos.ne' hg_pos.ne']
    field_simp [hlog2_pos.ne', hg_pos.ne']
    ring
  rw [hpow_eq]
  -- Lower bound g^g / (g - 1)^(g - 1) using g ∈ (8/5, 19/12) or even simpler:
  -- Note 2^19 = 524288 < 531441 = 3^12 => g > 19/12, and 3^5 = 243 < 256 = 2^8 => g < 8/5!
  have hg_lo : (19 / 12 : ℝ) < g := by
    dsimp only [g]
    rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
    have h : Real.log ((2 : ℝ) ^ 19) < Real.log ((3 : ℝ) ^ 12) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have hg_hi : g < (8 / 5 : ℝ) := by
    dsimp only [g]
    rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
    have h : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  -- For g ∈ (19/12, 8/5), g^g ≥ (19/12)^(19/12) and (g-1)^(g-1) ≤ (3/5)^(7/12) (since 0 < g-1 < 1!)
  -- Even simpler: (g - 1)^(g - 1) < (3/5)^(7/12) is FALSE because x^x increases on [1/e, 1]!
  -- Since 1/e < 7/12 < g - 1 < 3/5 < 1, (g - 1)^(g - 1) < (3/5)^(7/12)? No, (3/5)^(3/5) < (3/5)^(7/12),
  -- wait: g - 1 < 3/5 and g - 1 > 7/12 => (g - 1)^(g - 1) < (3/5)^(g - 1) < (3/5)^(7/12)!!
  -- CHECK THAT! 0 < g - 1 < 3/5 < 1 and 7/12 < g - 1 =>
  --   (g - 1)^(g - 1) < (3/5)^(g - 1) < (3/5)^(7/12)!!
  -- Wait: check numerically: (19/12)^(19/12) / (3/5)^(7/12) = 2.067 / 0.742 = 2.785 > (31/20)^2 = 2.4025!!
  have hnum_ge : ((19 / 12 : ℝ) ^ (19 / 12 : ℝ)) ≤ g ^ g := by
    calc (19 / 12 : ℝ) ^ (19 / 12 : ℝ)
        ≤ (19 / 12 : ℝ) ^ g := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hg_lo)
      _ ≤ g ^ g := Real.rpow_le_rpow (by norm_num) (le_of_lt hg_lo) (by linarith)
  have hden_le : (g - 1) ^ (g - 1) ≤ (3 / 5 : ℝ) ^ (7 / 12 : ℝ) := by
    calc (g - 1) ^ (g - 1)
        ≤ (3 / 5 : ℝ) ^ (g - 1) := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      _ ≤ (3 / 5 : ℝ) ^ (7 / 12 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  -- Raise (31/20)^2 * (3/5)^(7/12) < (19/12)^(19/12) to the 12th power!
  -- ((31/20)^2)^12 * (3/5)^7 = (961/400)^12 * (3/5)^7 < (19/12)^19!
  have h12 : ((31 / 20 : ℝ) ^ 2 * (3 / 5 : ℝ) ^ (7 / 12 : ℝ)) ^ 12 <
      ((19 / 12 : ℝ) ^ (19 / 12 : ℝ)) ^ 12 := by
    have hL : ((31 / 20 : ℝ) ^ 2 * (3 / 5 : ℝ) ^ (7 / 12 : ℝ)) ^ 12 =
        (961 / 400 : ℝ) ^ 12 * (3 / 5 : ℝ) ^ 7 := by
      rw [mul_pow, ← Real.rpow_natCast ((3 / 5 : ℝ) ^ (7 / 12 : ℝ)) 12,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 5)]
      norm_num
    have hR : ((19 / 12 : ℝ) ^ (19 / 12 : ℝ)) ^ 12 = (19 / 12 : ℝ) ^ 19 := by
      rw [← Real.rpow_natCast ((19 / 12 : ℝ) ^ (19 / 12 : ℝ)) 12,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 19 / 12)]
      norm_num
    rw [hL, hR]
    norm_num
  have hroot : (31 / 20 : ℝ) ^ 2 * (3 / 5 : ℝ) ^ (7 / 12 : ℝ) < (19 / 12 : ℝ) ^ (19 / 12 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 12 (by positivity) h12
  rw [lt_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
  calc (31 / 20 : ℝ) ^ 2 * (g - 1) ^ (g - 1)
      ≤ (31 / 20 : ℝ) ^ 2 * (3 / 5 : ℝ) ^ (7 / 12 : ℝ) := by gcongr
    _ < (19 / 12 : ℝ) ^ (19 / 12 : ℝ) := hroot
    _ ≤ g ^ g := hnum_ge

/-- Power-of-4 spike schedule: adds `k` at block index `4^k` (`k ≥ 1`), preserving `s_r ≤ sched j`
while forcing unbounded valuations and preserving asymptotically expanding drift. -/
def spikeBlockSched (s_r j : ℕ) : ℕ :=
  s_r + if 4 ≤ j ∧ 4 ^ Nat.log 4 j = j then Nat.log 4 j else 0

/-- **Pillar 2 Flagship (`critical_drift_shift_invariant_exclusion`):**
1. For EVERY `L₀`, `CriticalShiftExclusion (31/20) L₀` is closed, shift-invariant, allows
   unbounded arbitrary valuations `a_i ≥ 1`, and unconditionally excludes ALL `RationalWord`
   sequences AND ALL positive odd Collatz orbits on frozen `Collatz.iter`.
2. **Near-Full Critical-Drift Entropy `→ H_2(1 / log₂ 3) ≈ 0.949956`:**
   For EVERY `ε > 0`, there exist strictly expanding block parameters `r ≥ 1`, `s_r` (`2^{s_r} < 3^r`)
   and `L₀ ≥ 1` such that for EVERY `m ≥ 1`, the true infinite-orbit prefix set of
   `ConstBlockLang r s_r (31/20) L₀` (whose flattened sequences all lie in
   `CriticalShiftExclusion (31/20) L₀`) satisfies:
     `(2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - ε) * ((m * s_r : ℕ) : ℝ)) ≤ |ExtendiblePrefix m|`.
3. **Unbounded-Valuation Strictly Expanding Witness:**
   There exists `L₀` and an infinite sequence `a ∈ CriticalShiftExclusion (31/20) L₀` with
   unbounded valuations (`∀ M, ∃ n, M < a n`) and asymptotically expanding drift
   (`∀ᶠ n in atTop, (valSum a n : ℝ) < (n : ℝ) * (Real.log 3 / Real.log 2)`). -/
private lemma critical_drift_near_full_entropy :
    ∀ ε : ℝ, 0 < ε →
      ∃ r s_r L₀ : ℕ, ∃ hr : 1 ≤ r, r < s_r ∧ 2 ^ s_r < 3 ^ r ∧
        (∀ x ∈ SubshiftOf (ConstBlockLang r s_r (31 / 20) L₀),
          flattenInfBlocks (Nat.lt_of_lt_of_le Nat.zero_lt_one hr) (fun j => (x j).1) ∈
            CriticalShiftExclusion (31 / 20) L₀) ∧
        ∀ m : ℕ,
          (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - ε) * ((m * s_r : ℕ) : ℝ)) ≤
            ((ExtendiblePrefix (ConstBlockLang r s_r (31 / 20) L₀) m).card : ℝ) := by
  have hcrit := critical_entropy_beats_31_20
  set g : ℝ := Real.log 3 / Real.log 2
  have hg1 : 1 < g := hcrit.1
  have hg2 : g < 2 := hcrit.2.1
  have hbeat : (31 / 20 : ℝ) ^ 2 < (2 : ℝ) ^ (g * binEntropy (1 / g)) := hcrit.2.2
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1g_eq : 1 / g = Real.log 2 / Real.log 3 := by dsimp only [g]; rw [one_div_div]
  intro ε hε
  have hpstar0 : 0 < 1 / g := by positivity
  have hpstar1 : 1 / g < 1 := (div_lt_one (by linarith)).mpr hg1
  have hcont : ContinuousAt binEntropy (1 / g) := by
    unfold binEntropy
    apply ContinuousAt.div_const
    apply ContinuousAt.neg
    apply ContinuousAt.add
    · exact continuousAt_id.mul (Real.continuousAt_log hpstar0.ne')
    · exact (continuousAt_const.sub continuousAt_id).mul
        ((Real.continuousAt_log (sub_pos.mpr hpstar1).ne').comp (continuousAt_const.sub continuousAt_id))
  have hgap_pos : 0 < g * binEntropy (1 / g) - Real.log ((31 / 20 : ℝ) ^ 2) / Real.log 2 := by
    have hlt : Real.log ((31 / 20 : ℝ) ^ 2) < Real.log ((2 : ℝ) ^ (g * binEntropy (1 / g))) :=
      Real.log_lt_log (by positivity) hbeat
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlt
    rw [sub_pos, div_lt_iff₀ hlog2_pos]
    linarith
  set η : ℝ := min (ε / 4) ((g * binEntropy (1 / g) - Real.log ((31 / 20 : ℝ) ^ 2) / Real.log 2) / (4 * g))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont η hη_pos
  have hη_4g : 4 * η * g ≤ g * binEntropy (1 / g) - Real.log ((31 / 20 : ℝ) ^ 2) / Real.log 2 := by
    have h1 : η ≤ (g * binEntropy (1 / g) - Real.log ((31 / 20 : ℝ) ^ 2) / Real.log 2) / (4 * g) :=
      min_le_right _ _
    have h4g : 0 < 4 * g := by linarith
    rw [le_div_iff₀ h4g] at h1
    linarith
  set η' : ℝ := η / 2
  have hη'_pos : 0 < η' := by positivity
  have hη'_lt_η : η' < η := by dsimp only [η']; linarith
  have hpoly_tend : Tendsto (fun r : ℕ => ((2 * (r : ℝ) + 1) ^ 2 + 1) / (2 : ℝ) ^ (η' * (r : ℝ)))
      atTop (nhds 0) := by
    have hc : 1 < (2 : ℝ) ^ η' := Real.one_lt_rpow (by norm_num) hη'_pos
    have hc_sub : 0 < (2 : ℝ) ^ η' - 1 := sub_pos.mpr hc
    rw [Metric.tendsto_atTop]
    intro e he
    set d : ℝ := (2 : ℝ) ^ η' - 1
    obtain ⟨R₀, hR₀⟩ := exists_nat_gt (80 / (e * d ^ 3) + 10)
    refine ⟨max 6 R₀, fun r hr => ?_⟩
    have hr6 : 6 ≤ r := le_trans (le_max_left 6 R₀) hr
    have hrR : R₀ ≤ r := le_trans (le_max_right 6 R₀) hr
    have hc_pow : (2 : ℝ) ^ (η' * (r : ℝ)) = ((2 : ℝ) ^ η') ^ r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hcr_ge : ((Nat.choose r 3 : ℕ) : ℝ) * d ^ 3 ≤ ((2 : ℝ) ^ η') ^ r := by
      have hbin := add_pow d 1 r
      have h1d : d + 1 = (2 : ℝ) ^ η' := by dsimp only [d]; ring
      rw [h1d] at hbin
      rw [hbin]
      have hmem : 3 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun k => d ^ k * 1 ^ (r - k) * (Nat.choose r k : ℝ))
        (fun k _ => by positivity) hmem
      simpa [one_pow, mul_one, mul_comm] using hle
    have hchoose_ge : ((r : ℝ) ^ 3) / 12 ≤ (Nat.choose r 3 : ℝ) := by
      have hnat : 6 * Nat.choose r 3 = r * (r - 1) * (r - 2) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ r by omega)
        have hfac : r.factorial = r * (r - 1) * (r - 2) * (r - 3).factorial := by
          obtain ⟨t, rfl⟩ : ∃ t, r = t + 3 := ⟨r - 3, by omega⟩
          simp [Nat.factorial_succ]; ring
        rw [hfac] at h1
        have hpos : 0 < (r - 3).factorial := Nat.factorial_pos _
        have h3f : Nat.factorial 3 = 6 := by decide
        rw [h3f] at h1
        have h2 : (Nat.choose r 3 * 6) * (r - 3).factorial =
            (r * (r - 1) * (r - 2)) * (r - 3).factorial := by linarith
        have h3 := Nat.eq_of_mul_eq_mul_right hpos h2
        linarith
      have hR : 6 * (Nat.choose r 3 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) := by
        have hcast : ((r * (r - 1) * (r - 2) : ℕ) : ℝ) =
            (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) := by
          push_cast [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_sub (show 2 ≤ r by omega)]; ring
        rw [← hcast]; exact_mod_cast hnat
      have hrR_ge6 : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr6
      nlinarith
    have hnum_le : (2 * (r : ℝ) + 1) ^ 2 + 1 ≤ 6 * (r : ℝ) ^ 2 := by
      have hr6R : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr6
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), hc_pow]
    have hden_ge : ((r : ℝ) ^ 3 / 12) * d ^ 3 ≤ ((2 : ℝ) ^ η') ^ r :=
      le_trans (mul_le_mul_of_nonneg_right hchoose_ge (by positivity)) hcr_ge
    have hden_pos : 0 < ((r : ℝ) ^ 3 / 12) * d ^ 3 := by positivity
    have hr_gt : 80 / (e * d ^ 3) + 10 < (r : ℝ) := lt_of_lt_of_le hR₀ (by exact_mod_cast hrR)
    calc ((2 * (r : ℝ) + 1) ^ 2 + 1) / ((2 : ℝ) ^ η') ^ r
        ≤ (6 * (r : ℝ) ^ 2) / (((r : ℝ) ^ 3 / 12) * d ^ 3) :=
          div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
      _ = 72 / ((r : ℝ) * d ^ 3) := by
          have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
          field_simp [hrne, hc_sub.ne']; ring
      _ < e := by
          rw [div_lt_iff₀ (by positivity)]
          have hed : 0 < e * d ^ 3 := by positivity
          have h1 : 80 / (e * d ^ 3) < (r : ℝ) := by linarith
          rw [div_lt_iff₀ hed] at h1
          linarith
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hpoly_tend) 1 (by norm_num)
  obtain ⟨R₂, hR₂⟩ := exists_nat_gt (1 / δ + 2)
  obtain ⟨R₃, hR₃⟩ := exists_nat_gt (2 / (η * g) + 2)
  set r : ℕ := max 10 (max R₁ (max R₂ R₃))
  have hr10 : 10 ≤ r := le_max_left _ _
  have hrR1 : R₁ ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
  have hrR2 : R₂ ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hrR3 : R₃ ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  set s_r : ℕ := Nat.floor (g * (r : ℝ))
  have hs_le : (s_r : ℝ) ≤ g * (r : ℝ) := Nat.floor_le (by positivity)
  have hs_gt : g * (r : ℝ) - 1 < (s_r : ℝ) := Nat.sub_one_lt_floor (g * (r : ℝ))
  have hr_ge10 : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr10
  have hrs : r < s_r := by
    have hg15 : (3 / 2 : ℝ) < g := by
      dsimp only [g]
      rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
      have h : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
        Real.log_lt_log (by positivity) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
    have h2 : (r : ℝ) < (s_r : ℝ) := by nlinarith
    exact_mod_cast h2
  have hsr_le_2r : s_r ≤ 2 * r := by
    have : (s_r : ℝ) ≤ (2 * r : ℕ) := by push_cast; nlinarith
    exact_mod_cast this
  have hexp_drift : 2 ^ s_r < 3 ^ r := by
    have hlog_le : Real.log ((2 ^ s_r : ℕ) : ℝ) ≤ Real.log ((3 ^ r : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
      dsimp only [g] at hs_le
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos] at hs_le
      push_cast; linarith
    have hle : 2 ^ s_r ≤ 3 ^ r := by
      have hR : ((2 ^ s_r : ℕ) : ℝ) ≤ ((3 ^ r : ℕ) : ℝ) :=
        (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
      exact_mod_cast hR
    have hne : 2 ^ s_r ≠ 3 ^ r := by
      intro heq
      have hev : (2 ^ s_r) % 2 = 0 := by
        obtain ⟨t, ht⟩ : ∃ t, s_r = t + 1 := ⟨s_r - 1, by omega⟩
        rw [ht, pow_succ']; exact Nat.mul_mod_right 2 _
      have hodd : (3 ^ r) % 2 = 1 := by rw [Nat.pow_mod]; simp
      omega
    omega
  have hdist_p : dist ((r : ℝ) / (s_r : ℝ)) (1 / g) < δ := by
    have hs_pos : (0 : ℝ) < (s_r : ℝ) := by exact_mod_cast (by omega : 0 < s_r)
    have hg_pos : 0 < g := by linarith
    have hge : 1 / g ≤ (r : ℝ) / (s_r : ℝ) := by
      rw [div_le_div_iff₀ hg_pos hs_pos]; linarith
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
    have hdiff : (r : ℝ) / (s_r : ℝ) - 1 / g = (g * (r : ℝ) - (s_r : ℝ)) / ((s_r : ℝ) * g) := by
      field_simp [hs_pos.ne', hg_pos.ne']
    rw [hdiff]
    have hnum : g * (r : ℝ) - (s_r : ℝ) < 1 := by linarith
    have hden : (r : ℝ) - 1 < (s_r : ℝ) * g := by
      have hr1 : (r : ℝ) < (s_r : ℝ) := by exact_mod_cast hrs
      nlinarith
    have hr_gt2 : 1 / δ + 2 < (r : ℝ) := lt_of_lt_of_le hR₂ (by exact_mod_cast hrR2)
    have hden_pos : 0 < (s_r : ℝ) * g := by positivity
    have hrm1_pos : 0 < (r : ℝ) - 1 := by linarith
    calc (g * (r : ℝ) - (s_r : ℝ)) / ((s_r : ℝ) * g)
        < 1 / ((s_r : ℝ) * g) := div_lt_div_of_pos_right hnum hden_pos
      _ < 1 / ((r : ℝ) - 1) := div_lt_div_of_pos_left (by norm_num) hrm1_pos hden
      _ < δ := by
          rw [div_lt_iff₀ hrm1_pos]
          have h1 : 1 / δ < (r : ℝ) - 1 := by linarith
          rw [div_lt_iff₀ hδ_pos] at h1
          linarith
  have hH2_close : binEntropy (1 / g) - η < binEntropy ((r : ℝ) / (s_r : ℝ)) := by
    have hd := hδ hdist_p
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hpoly_le : (s_r : ℝ) * ((s_r : ℝ) + 1) ≤ (2 : ℝ) ^ (η' * (s_r : ℝ)) := by
    have h1 := hR₁ r hrR1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [div_lt_one (Real.rpow_pos_of_pos (by norm_num) _)] at h1
    have hsrR : (s_r : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hsr_le_2r
    have hsr_ge_r : (r : ℝ) ≤ (s_r : ℝ) := by exact_mod_cast (le_of_lt hrs)
    calc (s_r : ℝ) * ((s_r : ℝ) + 1)
        ≤ (2 * (r : ℝ) + 1) ^ 2 + 1 := by nlinarith
      _ ≤ (2 : ℝ) ^ (η' * (r : ℝ)) := le_of_lt h1
      _ ≤ (2 : ℝ) ^ (η' * (s_r : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  set A : ℕ := Nat.choose (s_r - 1) (r - 1)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by
    have : 1 ≤ A := Nat.choose_pos (by omega)
    exact_mod_cast (by omega : 0 < A)
  have hA_eq_choose : (s_r : ℝ) * (A : ℝ) = (r : ℝ) * (Nat.choose s_r r : ℝ) := by
    have hnat : s_r * A = r * Nat.choose s_r r := by
      obtain ⟨s', hs'⟩ : ∃ s', s_r = s' + 1 := ⟨s_r - 1, by omega⟩
      obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have h := Nat.add_one_mul_choose_eq s' r'
      dsimp only [A]
      rw [hs', hr', Nat.add_sub_cancel, Nat.add_sub_cancel]
      linarith
    exact_mod_cast hnat
  have hA_lb : (2 : ℝ) ^ ((s_r : ℝ) * (binEntropy (1 / g) - 2 * η)) ≤ (A : ℝ) := by
    have hch := choose_ge_binEntropy_div (by omega : 1 ≤ r) hrs
    have hs_pos : (0 : ℝ) < (s_r : ℝ) := by exact_mod_cast (by omega : 0 < s_r)
    have hs1_pos : (0 : ℝ) < (s_r : ℝ) + 1 := by positivity
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by linarith
    have hA_step1 : (2 : ℝ) ^ ((s_r : ℝ) * binEntropy ((r : ℝ) / (s_r : ℝ))) /
        ((s_r : ℝ) * ((s_r : ℝ) + 1)) ≤ (A : ℝ) := by
      rw [div_le_iff₀ (mul_pos hs_pos hs1_pos)]
      have h1 : (2 : ℝ) ^ ((s_r : ℝ) * binEntropy ((r : ℝ) / (s_r : ℝ))) ≤
          (Nat.choose s_r r : ℝ) * ((s_r : ℝ) + 1) := (div_le_iff₀ hs1_pos).mp hch
      have hch_nn : 0 ≤ (Nat.choose s_r r : ℝ) * ((s_r : ℝ) + 1) := by positivity
      calc (2 : ℝ) ^ ((s_r : ℝ) * binEntropy ((r : ℝ) / (s_r : ℝ)))
          ≤ (Nat.choose s_r r : ℝ) * ((s_r : ℝ) + 1) := h1
        _ ≤ ((r : ℝ) * (Nat.choose s_r r : ℝ)) * ((s_r : ℝ) + 1) := by nlinarith
        _ = ((s_r : ℝ) * (A : ℝ)) * ((s_r : ℝ) + 1) := by rw [hA_eq_choose]
        _ = (A : ℝ) * ((s_r : ℝ) * ((s_r : ℝ) + 1)) := by ring
    have hdiv_ge : (2 : ℝ) ^ ((s_r : ℝ) * (binEntropy (1 / g) - 2 * η)) ≤
        (2 : ℝ) ^ ((s_r : ℝ) * binEntropy ((r : ℝ) / (s_r : ℝ))) /
          ((s_r : ℝ) * ((s_r : ℝ) + 1)) := by
      rw [le_div_iff₀ (mul_pos hs_pos hs1_pos)]
      calc (2 : ℝ) ^ ((s_r : ℝ) * (binEntropy (1 / g) - 2 * η)) * ((s_r : ℝ) * ((s_r : ℝ) + 1))
          ≤ (2 : ℝ) ^ ((s_r : ℝ) * (binEntropy (1 / g) - 2 * η)) * (2 : ℝ) ^ (η' * (s_r : ℝ)) :=
            mul_le_mul_of_nonneg_left hpoly_le (by positivity)
        _ = (2 : ℝ) ^ ((s_r : ℝ) * (binEntropy (1 / g) - 2 * η) + η' * (s_r : ℝ)) :=
            (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
        _ ≤ (2 : ℝ) ^ ((s_r : ℝ) * binEntropy ((r : ℝ) / (s_r : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              have hs_nn : (0 : ℝ) ≤ (s_r : ℝ) := Nat.cast_nonneg _
              dsimp only [η']; nlinarith)
    exact le_trans hdiv_ge hA_step1
  set θ : ℝ := (2 : ℝ) ^ (-(η' * (s_r : ℝ)))
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    have hs_pos : (0 : ℝ) < (s_r : ℝ) := by exact_mod_cast (by omega : 0 < s_r)
    nlinarith)
  have hH2_le1 : binEntropy (1 / g) ≤ 1 := by
    unfold binEntropy
    rw [div_le_one hlog2_pos]
    have h1mg_pos : 0 < 1 - 1 / g := sub_pos.mpr hpstar1
    have h1 : Real.log (1 / (2 * (1 / g))) ≤ 1 / (2 * (1 / g)) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log (1 / (2 * (1 - 1 / g))) ≤ 1 / (2 * (1 - 1 / g)) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hl1 : Real.log (1 / (2 * (1 / g))) = -Real.log 2 - Real.log (1 / g) := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hpstar0.ne']; ring
    have hl2 : Real.log (1 / (2 * (1 - 1 / g))) = -Real.log 2 - Real.log (1 - 1 / g) := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1mg_pos.ne']; ring
    rw [hl1] at h1
    rw [hl2] at h2
    have hmul1 : (1 / g) * (-Real.log 2 - Real.log (1 / g)) ≤ (1 / g) * (1 / (2 * (1 / g)) - 1) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hpstar0)
    have hmul2 : (1 - 1 / g) * (-Real.log 2 - Real.log (1 - 1 / g)) ≤
        (1 - 1 / g) * (1 / (2 * (1 - 1 / g)) - 1) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt h1mg_pos)
    have hr1 : (1 / g) * (1 / (2 * (1 / g)) - 1) = 1 / 2 - 1 / g := by field_simp [hpstar0.ne']
    have hr2 : (1 - 1 / g) * (1 / (2 * (1 - 1 / g)) - 1) = 1 / 2 - (1 - 1 / g) := by
      field_simp [h1mg_pos.ne']
    linarith
  have hbase : (31 / 20 : ℝ) ^ (2 * r) < (A : ℝ) * θ ^ 2 := by
    have hθ2 : θ ^ 2 = (2 : ℝ) ^ (-(2 * η' * (s_r : ℝ))) := by
      dsimp only [θ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    have hAθ2 : (2 : ℝ) ^ ((s_r : ℝ) * (binEntropy (1 / g) - 3 * η)) ≤ (A : ℝ) * θ ^ 2 := by
      calc (2 : ℝ) ^ ((s_r : ℝ) * (binEntropy (1 / g) - 3 * η))
          = (2 : ℝ) ^ ((s_r : ℝ) * (binEntropy (1 / g) - 2 * η)) * (2 : ℝ) ^ (-(2 * η' * (s_r : ℝ))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; dsimp only [η']; ring
        _ = (2 : ℝ) ^ ((s_r : ℝ) * (binEntropy (1 / g) - 2 * η)) * θ ^ 2 := by rw [hθ2]
        _ ≤ (A : ℝ) * θ ^ 2 := mul_le_mul_of_nonneg_right hA_lb (by positivity)
    have h31_eq : (31 / 20 : ℝ) ^ (2 * r) =
        (2 : ℝ) ^ ((r : ℝ) * (Real.log ((31 / 20 : ℝ) ^ 2) / Real.log 2)) := by
      rw [pow_mul, ← Real.rpow_natCast ((31 / 20 : ℝ) ^ 2) r,
          Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (31 / 20 : ℝ) ^ 2),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; field_simp [hlog2_pos.ne']
    rw [h31_eq]
    refine lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_) hAθ2
    have hH2_pos : 0 < binEntropy (1 / g) - 3 * η := by
      have : 0 < Real.log ((31 / 20 : ℝ) ^ 2) / Real.log 2 :=
        div_pos (Real.log_pos (by norm_num)) hlog2_pos
      nlinarith
    have hsr_lb : (g * (r : ℝ) - 1) * (binEntropy (1 / g) - 3 * η) <
        (s_r : ℝ) * (binEntropy (1 / g) - 3 * η) :=
      mul_lt_mul_of_pos_right hs_gt hH2_pos
    have hr_gt3 : 2 / (η * g) + 2 < (r : ℝ) := lt_of_lt_of_le hR₃ (by exact_mod_cast hrR3)
    have hηgr : 2 < (r : ℝ) * (η * g) := by
      have h1 : 2 / (η * g) < (r : ℝ) := by linarith
      rwa [div_lt_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨L₀, hL₀, _, hW_growth⟩ := scheduled_block_survival (by omega : 1 ≤ r) (le_of_lt hrs)
    (fun _ => s_r) (fun _ => le_rfl) (by norm_num : (0 : ℝ) < 31 / 20) (by norm_num : (31 / 20 : ℝ) < 2)
    hθ0 hθ1 hbase
  have hcard_eq : ∀ m : ℕ,
      (SchedValidFinset r (fun _ => s_r) (31 / 20) L₀ m).card =
        (Finset.univ.filter (ConstBlockLang r s_r (31 / 20) L₀ m)).card := by
    intro m
    refine Finset.card_bij
      (fun w hw => fun j : Fin m => ⟨w j, (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1) j⟩)
      ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp hw).2
    · intro w₁ _ w₂ _ heq
      funext j; exact congrArg Subtype.val (congrFun heq j)
    · intro u hu
      refine ⟨fun j => (u j).1, ?_, by funext j; rfl⟩
      simp only [SchedValidFinset, Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun j => (u j).2, (Finset.mem_filter.mp hu).2⟩
  have hnonempty : Nonempty (BlockAlpha r s_r) := by
    have hpos : 0 < (PosCompFinset r s_r).card := by
      rw [card_posCompositions_eq_choose s_r r (by omega) (le_of_lt hrs)]
      exact Nat.choose_pos (by omega)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨v, hv⟩⟩
  have hgrowth_const : ∀ m : ℕ, (1 : ℝ) * (θ * (A : ℝ)) ^ m ≤
      ((Finset.univ.filter (ConstBlockLang r s_r (31 / 20) L₀ m)).card : ℝ) := by
    intro m
    rw [one_mul, ← hcard_eq m]
    exact hW_growth m
  have hext := extendible_card_ge_of_lang_growth (constBlockLang_factor_closed (by omega : 0 < r) (31 / 20) L₀)
    (c := 1) (r := θ * (A : ℝ)) (by norm_num) (mul_pos hθ0 hA_pos) hgrowth_const
  refine ⟨r, s_r, L₀, by omega, hrs, hexp_drift,
    fun x hx => subshift_constBlockLang_mem (by omega) hx, fun m => ?_⟩
  have hrate_ge : (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - ε) * (s_r : ℝ)) ≤
      θ * (A : ℝ) := by
    rw [← h1g_eq]
    calc (2 : ℝ) ^ ((binEntropy (1 / g) - ε) * (s_r : ℝ))
        ≤ (2 : ℝ) ^ ((s_r : ℝ) * (binEntropy (1 / g) - 3 * η)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have hηε : η ≤ ε / 4 := min_le_left _ _
            have hs_nn : (0 : ℝ) ≤ (s_r : ℝ) := Nat.cast_nonneg _
            nlinarith)
      _ ≤ (2 : ℝ) ^ (-(η' * (s_r : ℝ))) * (2 : ℝ) ^ ((s_r : ℝ) * (binEntropy (1 / g) - 2 * η)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have hs_nn : (0 : ℝ) ≤ (s_r : ℝ) := Nat.cast_nonneg _
            dsimp only [η']; nlinarith)
      _ ≤ θ * (A : ℝ) := mul_le_mul_of_nonneg_left hA_lb (le_of_lt hθ0)
  have hpow_m : (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - ε) * ((m * s_r : ℕ) : ℝ)) =
      ((2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - ε) * (s_r : ℝ))) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_mul]
    congr 1; ring
  rw [hpow_m]
  exact le_trans (pow_le_pow_left₀ (by positivity) hrate_ge m) (hext m)

private lemma critical_drift_unbounded_witness :
    ∃ L₀ : ℕ, ∃ a ∈ CriticalShiftExclusion (31 / 20) L₀,
      (∀ M : ℕ, ∃ n : ℕ, M < a n) ∧
      ∀ᶠ n : ℕ in atTop, (valSum a n : ℝ) < (n : ℝ) * (Real.log 3 / Real.log 2) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hchoose30 : Nat.choose 30 19 = 54627300 := by decide
  have hbase20 : (31 / 20 : ℝ) ^ (2 * 20) <
      ((Nat.choose (31 - 1) (20 - 1) : ℕ) : ℝ) * (9 / 10 : ℝ) ^ 2 := by
    have h1 : Nat.choose (31 - 1) (20 - 1) = 54627300 := hchoose30
    rw [h1]
    norm_num
  obtain ⟨L₀, hL₀, _, hW_ge⟩ := scheduled_block_survival (r := 20) (s_r := 31)
    (by decide) (by decide) (spikeBlockSched 31) (fun j => Nat.le_add_right 31 _)
    (lam := 31 / 20) (θ := 9 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbase20
  have hpref_closed : ∀ {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (u : Fin m₂ → Fin 20 → ℕ),
      u ∈ SchedValidFinset 20 (spikeBlockSched 31) (31 / 20) L₀ m₂ →
      (fun j : Fin m₁ => u ⟨j.val, lt_of_lt_of_le j.isLt hle⟩) ∈
        SchedValidFinset 20 (spikeBlockSched 31) (31 / 20) L₀ m₁ := by
    intro m₁ m₂ hle u hu
    have huPi := (Finset.mem_filter.mp hu).1
    have huOk := (Finset.mem_filter.mp hu).2
    simp only [SchedValidFinset, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun j => (Fintype.mem_piFinset.mp huPi) ⟨j.val, lt_of_lt_of_le j.isLt hle⟩,
      fun L hL s hs => ?_⟩
    have hok := huOk L hL s (by omega)
    have hcongr : reconHeight (shiftSeq (flattenBlocks (fun j : Fin m₁ => u ⟨j.val, lt_of_lt_of_le j.isLt hle⟩)) s) L =
        reconHeight (shiftSeq (flattenBlocks u) s) L := by
      apply reconHeight_congr
      intro i hi
      have h1 : s + i < m₁ * 20 := by omega
      have h2 : s + i < m₂ * 20 := by omega
      simp only [shiftSeq, flattenBlocks, h1, h2, ↓reduceDIte]
    rwa [hcongr]
  let ExtDep : ∀ m : ℕ, (Fin m → Fin 20 → ℕ) → Prop := fun m p =>
    ∀ k : ℕ, ∃ u ∈ SchedValidFinset 20 (spikeBlockSched 31) (31 / 20) L₀ (m + k),
      ∀ j : Fin m, u ⟨j.val, by omega⟩ = p j
  have hExtDep_step : ∀ m (p : Fin m → Fin 20 → ℕ), ExtDep m p →
      ∃ b ∈ PosCompFinset 20 (spikeBlockSched 31 m), ExtDep (m + 1) (snocWord p b) := by
    intro m p hp
    by_contra hnone
    push Not at hnone
    have hbad : ∀ b ∈ PosCompFinset 20 (spikeBlockSched 31 m),
        ∃ k : ℕ, ∀ u ∈ SchedValidFinset 20 (spikeBlockSched 31) (31 / 20) L₀ (m + 1 + k),
          ¬ (∀ j : Fin (m + 1), u ⟨j.val, by omega⟩ = snocWord p b j) := by
      intro b hb
      have h1 := hnone b hb
      dsimp only [ExtDep] at h1
      push Not at h1
      obtain ⟨k, hk⟩ := h1
      exact ⟨k, fun u hu hall => let ⟨j, hj⟩ := hk u hu; hj (hall j)⟩
    let Kfin : (Fin 20 → ℕ) → ℕ := fun b =>
      if h : b ∈ PosCompFinset 20 (spikeBlockSched 31 m) then Classical.choose (hbad b h) else 0
    let Kmax : ℕ := (PosCompFinset 20 (spikeBlockSched 31 m)).sup Kfin
    obtain ⟨u, hu, hup⟩ := hp (1 + Kmax)
    let b₀ : Fin 20 → ℕ := u ⟨m, by omega⟩
    have hb₀ : b₀ ∈ PosCompFinset 20 (spikeBlockSched 31 m) :=
      (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1) ⟨m, by omega⟩
    have hKb₀ : Kfin b₀ ≤ Kmax := Finset.le_sup (f := Kfin) hb₀
    have hk₀_le : Classical.choose (hbad b₀ hb₀) ≤ Kmax := by
      simpa [Kfin, hb₀] using hKb₀
    let u' : Fin (m + 1 + Classical.choose (hbad b₀ hb₀)) → Fin 20 → ℕ :=
      fun j => u ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩
    have hu' : u' ∈ SchedValidFinset 20 (spikeBlockSched 31) (31 / 20) L₀
        (m + 1 + Classical.choose (hbad b₀ hb₀)) :=
      hpref_closed (by omega : m + 1 + Classical.choose (hbad b₀ hb₀) ≤ m + (1 + Kmax)) u hu
    refine Classical.choose_spec (hbad b₀ hb₀) u' hu' ?_
    intro j
    by_cases hj : j.val < m
    · simp only [u', snocWord, hj, ↓reduceDIte]
      exact hup ⟨j.val, hj⟩
    · have hjeq : j.val = m := by omega
      simp only [u', snocWord, hj, ↓reduceDIte, b₀]
      congr 1; exact Fin.ext hjeq
  have hExtDep0 : ExtDep 0 Fin.elim0 := by
    intro k
    have hpos : (0 : ℝ) < ((SchedValidFinset 20 (spikeBlockSched 31) (31 / 20) L₀ k).card : ℝ) := by
      have h1 := hW_ge k
      have hApos : (0 : ℝ) < ((Nat.choose (31 - 1) (20 - 1) : ℕ) : ℝ) := by rw [hchoose30]; norm_num
      have hpow : (0 : ℝ) < ((9 / 10 : ℝ) * ((Nat.choose (31 - 1) (20 - 1) : ℕ) : ℝ)) ^ k := by positivity
      linarith
    have hne : (SchedValidFinset 20 (spikeBlockSched 31) (31 / 20) L₀ k).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; rw [hemp, Finset.card_empty] at hpos; norm_num at hpos
    obtain ⟨u, hu⟩ := hne
    exact ⟨fun j : Fin (0 + k) => u ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩,
      hpref_closed (by omega : 0 + k ≤ k) u hu, fun j => Fin.elim0 j⟩
  let S : (t : ℕ) → { p : Fin t → Fin 20 → ℕ // ExtDep t p } :=
    Nat.rec ⟨Fin.elim0, hExtDep0⟩ fun t st =>
      let b := Classical.choose (hExtDep_step t st.1 st.2)
      ⟨snocWord st.1 b, (Classical.choose_spec (hExtDep_step t st.1 st.2)).2⟩
  have hcompat : ∀ t (j : Fin t), (S (t + 1)).1 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = (S t).1 j :=
    fun t j => snocWord_cast (S t).1 _ j
  have hcompat_le : ∀ {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (j : Fin t₁),
      (S t₂).1 ⟨j.val, lt_of_lt_of_le j.isLt h⟩ = (S t₁).1 j := by
    intro t₁ t₂ h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => intro j; rfl
    | succ d ih =>
      intro j
      have hst := hcompat (t₁ + d) ⟨j.val, by have := j.isLt; omega⟩
      rw [← ih (Nat.le_add_right t₁ d) j, ← hst]
      rfl
  let x : ℕ → Fin 20 → ℕ := fun j => (S (j + 1)).1 ⟨j, Nat.lt_succ_self j⟩
  have hx_eq : ∀ t (j : Fin t), x j.val = (S t).1 j := by
    intro t j
    exact (hcompat_le (Nat.succ_le_of_lt j.isLt) ⟨j.val, Nat.lt_succ_self j.val⟩).symm
  have hx_valid : ∀ m : ℕ, (fun j : Fin m => x j.val) ∈
      SchedValidFinset 20 (spikeBlockSched 31) (31 / 20) L₀ m := by
    intro m
    obtain ⟨u, hu, hup⟩ := (S m).2 0
    have hmem : (fun j : Fin m => u ⟨j.val, by omega⟩) ∈
        SchedValidFinset 20 (spikeBlockSched 31) (31 / 20) L₀ m :=
      hpref_closed (by omega : m ≤ m + 0) u hu
    have heq : (fun j : Fin m => x j.val) = (fun j : Fin m => u ⟨j.val, by omega⟩) := by
      funext j; rw [hx_eq m j, ← hup j]
    rwa [heq]
  let a : ℕ → ℕ := flattenInfBlocks (by decide : 0 < 20) x
  have ha_mem : a ∈ CriticalShiftExclusion (31 / 20) L₀ := by
    refine ⟨fun idx => ?_, fun i L hL => ?_⟩
    · have hm := hx_valid (idx / 20 + 1)
      have hblk := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hm).1) ⟨idx / 20, Nat.lt_succ_self _⟩
      exact (mem_posCompFinset.mp hblk).1 _
    · set m : ℕ := (i + 2 * L) / 20 + 1
      have hfit : i + 2 * L ≤ m * 20 := by
        have := Nat.div_add_mod (i + 2 * L) 20
        have hmod := Nat.mod_lt (i + 2 * L) (by decide : 0 < 20)
        dsimp only [m]; omega
      have hok := (Finset.mem_filter.mp (hx_valid m)).2 L hL i hfit
      have hcongr : reconHeight (shiftSeq (flattenBlocks (fun j : Fin m => x j.val)) i) L =
          reconHeight (shiftSeq a i) L := by
        apply reconHeight_congr
        intro t ht
        have hlt : i + t < m * 20 := by omega
        simp only [shiftSeq, flattenBlocks, hlt, ↓reduceDIte, a, flattenInfBlocks]
      rwa [← hcongr]
  have ha_unbdd : ∀ M : ℕ, ∃ n : ℕ, M < a n := by
    intro M
    set k : ℕ := 20 * M + 1
    set j : ℕ := 4 ^ k
    have hj4 : 4 ≤ j := by
      calc 4 = 4 ^ 1 := by decide
        _ ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hjlog : Nat.log 4 j = k := Nat.log_pow (by decide) k
    have hsched_j : spikeBlockSched 31 j = 31 + k := by
      unfold spikeBlockSched
      simp [hj4, hjlog]
      rfl
    have hblk := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (hx_valid (j + 1))).1)
      ⟨j, Nat.lt_succ_self j⟩
    have hsum_j : (∑ t : Fin 20, x j t) = 31 + k := by
      rw [(mem_posCompFinset.mp hblk).2, hsched_j]
    have hex : ∃ t : Fin 20, M < x j t := by
      by_contra hall
      push Not at hall
      have hle : ∑ t : Fin 20, x j t ≤ ∑ _t : Fin 20, M := Finset.sum_le_sum (fun t _ => hall t)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega
    obtain ⟨t, ht⟩ := hex
    refine ⟨j * 20 + t.val, ?_⟩
    have ha_at : a (j * 20 + t.val) = x j t := by
      dsimp only [a, flattenInfBlocks]
      have hdiv : (j * 20 + t.val) / 20 = j := mul_right_add_div (by decide) t.isLt
      have hmod : (j * 20 + t.val) % 20 = t.val := mul_right_add_mod t.isLt
      have hfin : (⟨(j * 20 + t.val) % 20, Nat.mod_lt _ (by decide)⟩ : Fin 20) = t := Fin.ext hmod
      rw [hdiv, hfin]
    rwa [ha_at]
  have ha_exp : ∀ᶠ n : ℕ in atTop, (valSum a n : ℝ) < (n : ℝ) * (Real.log 3 / Real.log 2) := by
    refine Filter.eventually_atTop.mpr ⟨4000, fun n hn => ?_⟩
    set m : ℕ := n / 20 + 1
    have hm_ge : 200 ≤ m := by omega
    have hn_le : n ≤ m * 20 := by
      have := Nat.div_add_mod n 20
      have := Nat.mod_lt n (by decide : 0 < 20)
      dsimp only [m]; omega
    have hm_sub : 20 * (m - 1) ≤ n := by
      have := Nat.div_add_mod n 20
      dsimp only [m]; omega
    have hsum_m20 : valSum a (m * 20) = ∑ j ∈ Finset.range m, spikeBlockSched 31 j := by
      unfold valSum
      have hbij : ∑ idx ∈ Finset.range (m * 20), a idx =
          ∑ p ∈ Finset.range m ×ˢ (Finset.univ : Finset (Fin 20)), x p.1 p.2 := by
        refine Finset.sum_bij (fun idx _ => (idx / 20, ⟨idx % 20, Nat.mod_lt _ (by decide)⟩))
          ?_ ?_ ?_ ?_
        · intro idx hidx
          have hlt := Finset.mem_range.mp hidx
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith)), Finset.mem_univ _⟩
        · intro i₁ _ i₂ _ h
          simp only [Prod.mk.injEq, Fin.ext_iff] at h
          have h1 := Nat.div_add_mod i₁ 20; have h2 := Nat.div_add_mod i₂ 20; omega
        · intro p hp
          have hp1 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
          refine ⟨p.1 * 20 + p.2.val, Finset.mem_range.mpr (by have := p.2.isLt; omega), ?_⟩
          ext
          · dsimp; exact mul_right_add_div (by decide) p.2.isLt
          · dsimp; exact mul_right_add_mod p.2.isLt
        · intro idx _; rfl
      rw [hbij, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt := Finset.mem_range.mp hj
      have hblk := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (hx_valid m)).1) ⟨j, hjlt⟩
      exact (mem_posCompFinset.mp hblk).2
    have hspike_bound : ∑ j ∈ Finset.range m, spikeBlockSched 31 j ≤
        31 * m + (Nat.log 4 m + 1) ^ 2 := by
      unfold spikeBlockSched
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      apply Nat.add_le_add_left
      rw [← Finset.sum_filter]
      set R := Nat.log 4 m
      have hsub : (Finset.range m).filter (fun j => 4 ≤ j ∧ 4 ^ Nat.log 4 j = j) ⊆
          (Finset.range (R + 1)).image (fun k => 4 ^ k) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        refine Finset.mem_image.mpr ⟨Nat.log 4 j, Finset.mem_range.mpr ?_, hj.2.2⟩
        have hle : Nat.log 4 j ≤ R := Nat.log_mono_right (le_of_lt hj.1)
        omega
      calc ∑ j ∈ (Finset.range m).filter (fun j => 4 ≤ j ∧ 4 ^ Nat.log 4 j = j), Nat.log 4 j
          ≤ ∑ j ∈ (Finset.range (R + 1)).image (fun k => 4 ^ k), Nat.log 4 j :=
            Finset.sum_le_sum_of_subset hsub
        _ = ∑ k ∈ Finset.range (R + 1), Nat.log 4 (4 ^ k) :=
            Finset.sum_image (fun k₁ _ k₂ _ h => Nat.pow_right_injective (by decide : 1 < 4) h)
        _ = ∑ k ∈ Finset.range (R + 1), k :=
            Finset.sum_congr rfl (fun k _ => Nat.log_pow (by decide) k)
        _ ≤ ∑ _k ∈ Finset.range (R + 1), (R + 1) :=
            Finset.sum_le_sum (fun k hk => le_of_lt (Finset.mem_range.mp hk))
        _ = (R + 1) ^ 2 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, sq]
    have hlog_sq : 3 * (Nat.log 4 m + 1) ^ 2 ≤ m := by
      have h3pow : ∀ k : ℕ, 3 ≤ k → 3 * (k + 1) ^ 2 ≤ 4 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ k hk ih =>
          have hstep : 3 * (k + 1 + 1) ^ 2 ≤ 4 * (3 * (k + 1) ^ 2) := by nlinarith
          calc 3 * (k + 1 + 1) ^ 2 ≤ 4 * (3 * (k + 1) ^ 2) := hstep
            _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 ih
            _ = 4 ^ (k + 1) := by rw [pow_succ']
      have hlog3 : 3 ≤ Nat.log 4 m := by
        rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
        omega
      exact le_trans (h3pow _ hlog3) (Nat.pow_log_le_self 4 (by omega))
    have hval_nat : 3 * valSum a n ≤ 94 * m := by
      have h1 : valSum a n ≤ valSum a (m * 20) := valSum_mono a hn_le
      omega
    have hg_lo : (19 / 12 : ℝ) < Real.log 3 / Real.log 2 := by
      rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
      have h : Real.log ((2 : ℝ) ^ 19) < Real.log ((3 : ℝ) ^ 12) :=
        Real.log_lt_log (by positivity) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
    have hval_R : (3 : ℝ) * (valSum a n : ℝ) ≤ 94 * (m : ℝ) := by exact_mod_cast hval_nat
    have hn_R : (20 : ℝ) * ((m : ℝ) - 1) ≤ (n : ℝ) := by
      have : ((20 * (m - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_sub
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m)] at this
      simpa using this
    have hm_R : (200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    calc (valSum a n : ℝ) ≤ (94 / 3 : ℝ) * (m : ℝ) := by linarith
      _ < (n : ℝ) * (19 / 12 : ℝ) := by nlinarith
      _ < (n : ℝ) * (Real.log 3 / Real.log 2) := mul_lt_mul_of_pos_left hg_lo hn_pos
  exact ⟨L₀, a, ha_mem, ha_unbdd, ha_exp⟩

/-- **Pillar 2 Flagship (`critical_drift_shift_invariant_exclusion`):**
1. For EVERY `L₀`, `CriticalShiftExclusion (31/20) L₀` is closed, shift-invariant, allows
   unbounded arbitrary valuations `a_i ≥ 1`, and unconditionally excludes ALL `RationalWord`
   sequences AND ALL positive odd Collatz orbits on frozen `Collatz.iter`.
2. **Near-Full Critical-Drift Entropy `→ H_2(1 / log₂ 3) ≈ 0.949956`:**
   For EVERY `ε > 0`, there exist strictly expanding block parameters `r ≥ 1`, `s_r` (`2^{s_r} < 3^r`)
   and `L₀ ≥ 1` such that for EVERY `m ≥ 1`, the true infinite-orbit prefix set of
   `ConstBlockLang r s_r (31/20) L₀` (whose flattened sequences all lie in
   `CriticalShiftExclusion (31/20) L₀`) satisfies:
     `(2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - ε) * ((m * s_r : ℕ) : ℝ)) ≤ |ExtendiblePrefix m|`.
3. **Unbounded-Valuation Strictly Expanding Witness:**
   There exists `L₀` and an infinite sequence `a ∈ CriticalShiftExclusion (31/20) L₀` with
   unbounded valuations (`∀ M, ∃ n, M < a n`) and asymptotically expanding drift
   (`∀ᶠ n in atTop, (valSum a n : ℝ) < (n : ℝ) * (Real.log 3 / Real.log 2)`). -/
theorem critical_drift_shift_invariant_exclusion :
    (∀ L₀ : ℕ,
      (∀ a ∈ CriticalShiftExclusion (31 / 20) L₀, shiftSeq a 1 ∈ CriticalShiftExclusion (31 / 20) L₀) ∧
      (∀ a ∉ CriticalShiftExclusion (31 / 20) L₀,
        ∃ N : ℕ, ∀ a', (∀ i < N, a' i = a i) → a' ∉ CriticalShiftExclusion (31 / 20) L₀) ∧
      (∀ a ∈ CriticalShiftExclusion (31 / 20) L₀, ¬ RationalWord a) ∧
      (∀ x₀ : ℕ, x₀ % 2 = 1 →
        (fun k => syrExp (syrIter k x₀)) ∉ CriticalShiftExclusion (31 / 20) L₀)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ r s_r L₀ : ℕ, ∃ hr : 1 ≤ r, r < s_r ∧ 2 ^ s_r < 3 ^ r ∧
        (∀ x ∈ SubshiftOf (ConstBlockLang r s_r (31 / 20) L₀),
          flattenInfBlocks (Nat.lt_of_lt_of_le Nat.zero_lt_one hr) (fun j => (x j).1) ∈
            CriticalShiftExclusion (31 / 20) L₀) ∧
        ∀ m : ℕ,
          (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - ε) * ((m * s_r : ℕ) : ℝ)) ≤
            ((ExtendiblePrefix (ConstBlockLang r s_r (31 / 20) L₀) m).card : ℝ)) ∧
    (∃ L₀ : ℕ, ∃ a ∈ CriticalShiftExclusion (31 / 20) L₀,
      (∀ M : ℕ, ∃ n : ℕ, M < a n) ∧
      ∀ᶠ n : ℕ in atTop, (valSum a n : ℝ) < (n : ℝ) * (Real.log 3 / Real.log 2)) :=
  ⟨fun L₀ => criticalShiftExclusion_properties (by norm_num) L₀,
    critical_drift_near_full_entropy,
    critical_drift_unbounded_witness⟩

end Pillar2CriticalDriftShiftExclusion

open Collatz.Wave18.SeventyFourPinningAndEscapeDecay hiding syrIter
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount

/-! ## Section 3: Pillar 3 — Exact Simultaneous Archimedean + `2`-Adic Rational-Cycle Escape Equivalence & Bernstein–Ridout Product Lower-Bound Barrier -/

section Pillar3RationalApproximantsAndBernsteinBarrier

/-! ### Part 3A: Negative Rational Periodic Points & Exact Infimum `B_L(x) + 2^L / 3^{k_L}` -/

/-- Number of odd (`true`) steps in a Boolean parity word. -/
def listOddCount : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + listOddCount bs

/-- Exact affine numerator `A(w)` for a shortcut parity word `w : List Bool`:
`2^{|w|} * T^{|w|}(x) = 3^{k(w)} * x + listAffNum w`. -/
def listAffNum : List Bool → ℕ
  | [] => 0
  | false :: bs => 2 * listAffNum bs
  | true :: bs => 3 ^ listOddCount bs + 2 * listAffNum bs

/-- `r`-fold repetition of a parity word `w`. -/
def listRepeat : ℕ → List Bool → List Bool
  | 0, _ => []
  | r + 1, w => w ++ listRepeat r w

/-- Chronological length-`L` shortcut parity word of `x`. -/
def shortcutParityList : ℕ → ℕ → List Bool
  | _, 0 => []
  | x, L + 1 => (decide (x % 2 = 1)) :: shortcutParityList (shortcut x) L

/-- A nonempty parity word `w` is an expanding cycle (`2^{|w|} < 3^{k(w)}`), whose unique
rational periodic point `z = -listAffNum w / (3^{k(w)} - 2^{|w|})` is negative with odd denominator. -/
def IsExpandingCycle (w : List Bool) : Prop :=
  1 ≤ w.length ∧ 2 ^ w.length < 3 ^ listOddCount w

/-- Archimedean magnitude `|z| = listAffNum w / (3^{k(w)} - 2^{|w|})` of the negative rational
periodic point associated to an expanding cycle `w`. -/
noncomputable def negCycleAbs (w : List Bool) : ℝ :=
  (listAffNum w : ℝ) / ((3 ^ listOddCount w : ℝ) - (2 ^ w.length : ℝ))

/-- Exact `2`-adic congruence `z ≡ x (mod 2^L)` for the negative rational periodic point
`z = -listAffNum w / (3^{k(w)} - 2^{|w|})`, cleared of its odd denominator. -/
def negCycleCong (x L : ℕ) (w : List Bool) : Prop :=
  (2 : ℤ) ^ L ∣ (((3 ^ listOddCount w : ℤ) - (2 ^ w.length : ℤ)) * (x : ℤ) + (listAffNum w : ℤ))

/-- Exact `2`-adic shell infimum `I_L(x) = B_L(x) + 2^L / 3^{k_L} = (A_L(x) + 2^L) / 3^{k_L}`. -/
noncomputable def negCycleInfVal (x L : ℕ) : ℝ :=
  ((listAffNum (shortcutParityList x L) : ℝ) + (2 : ℝ) ^ L) /
    (3 : ℝ) ^ listOddCount (shortcutParityList x L)

private lemma listOddCount_append (p q : List Bool) :
    listOddCount (p ++ q) = listOddCount p + listOddCount q := by
  induction p with
  | nil => simp [listOddCount]
  | cons b ps ih => simp [listOddCount, ih]; omega

private lemma listAffNum_append (p q : List Bool) :
    listAffNum (p ++ q) = 3 ^ listOddCount q * listAffNum p + 2 ^ p.length * listAffNum q := by
  induction p with
  | nil => simp [listAffNum]
  | cons b ps ih =>
    cases b with
    | false =>
      simp only [List.cons_append, listAffNum, List.length_cons, ih, pow_succ']
      ring
    | true =>
      simp only [List.cons_append, listAffNum, List.length_cons, listOddCount_append, ih, pow_add, pow_succ']
      ring

private lemma listOddCount_replicate_true (M : ℕ) :
    listOddCount (List.replicate M true) = M := by
  induction M with
  | zero => simp [listOddCount]
  | succ M ih => simp [List.replicate_succ, listOddCount, ih]; omega

private lemma listAffNum_replicate_true (M : ℕ) :
    listAffNum (List.replicate M true) + 2 ^ M = 3 ^ M := by
  induction M with
  | zero => simp [listAffNum]
  | succ M ih =>
    simp only [List.replicate_succ, listAffNum, listOddCount_replicate_true, pow_succ']
    omega

private lemma listAffNum_add_two_pow_ge_three_pow (q : List Bool) :
    3 ^ listOddCount q ≤ listAffNum q + 2 ^ q.length := by
  induction q with
  | nil => simp [listOddCount, listAffNum]
  | cons b qs ih =>
    cases b with
    | false =>
      simp only [listOddCount, Bool.false_eq_true, ↓reduceIte, zero_add, listAffNum, List.length_cons, pow_succ']
      omega
    | true =>
      simp only [listOddCount, ↓reduceIte, listAffNum, List.length_cons, pow_succ']
      have h1 : 3 ^ (1 + listOddCount qs) = 3 * 3 ^ listOddCount qs := by
        rw [add_comm, pow_succ']
      omega

private lemma listRepeat_length (r : ℕ) (w : List Bool) :
    (listRepeat r w).length = r * w.length := by
  induction r with
  | zero => simp [listRepeat]
  | succ r ih => simp [listRepeat, ih, Nat.succ_mul]; omega

private lemma listRepeat_oddCount (r : ℕ) (w : List Bool) :
    listOddCount (listRepeat r w) = r * listOddCount w := by
  induction r with
  | zero => simp [listRepeat, listOddCount]
  | succ r ih => simp [listRepeat, listOddCount_append, ih, Nat.succ_mul]; omega

private lemma listRepeat_affNum_mul (r : ℕ) (w : List Bool) (hexp : 2 ^ w.length ≤ 3 ^ listOddCount w) :
    listAffNum (listRepeat r w) * (3 ^ listOddCount w - 2 ^ w.length) =
      listAffNum w * (3 ^ (r * listOddCount w) - 2 ^ (r * w.length)) := by
  induction r with
  | zero => simp [listRepeat, listAffNum]
  | succ r ih =>
    have hpow_le : 2 ^ (r * w.length) ≤ 3 ^ (r * listOddCount w) := by
      rw [mul_comm r w.length, mul_comm r (listOddCount w), pow_mul, pow_mul]
      exact Nat.pow_le_pow_left hexp r
    have hpow_le1 : 2 ^ ((r + 1) * w.length) ≤ 3 ^ ((r + 1) * listOddCount w) := by
      rw [mul_comm (r + 1) w.length, mul_comm (r + 1) (listOddCount w), pow_mul, pow_mul]
      exact Nat.pow_le_pow_left hexp (r + 1)
    have hZ : ((listAffNum (listRepeat (r + 1) w) * (3 ^ listOddCount w - 2 ^ w.length) : ℕ) : ℤ) =
        ((listAffNum w * (3 ^ ((r + 1) * listOddCount w) - 2 ^ ((r + 1) * w.length)) : ℕ) : ℤ) := by
      simp only [listRepeat, listAffNum_append, listRepeat_oddCount, Nat.cast_mul, Nat.cast_add,
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hexp, Nat.cast_sub hpow_le1]
      have ihZ : (listAffNum (listRepeat r w) : ℤ) * ((3 : ℤ) ^ listOddCount w - (2 : ℤ) ^ w.length) =
          (listAffNum w : ℤ) * ((3 : ℤ) ^ (r * listOddCount w) - (2 : ℤ) ^ (r * w.length)) := by
        have := congrArg (Nat.cast (R := ℤ)) ih
        simpa [Nat.cast_sub hexp, Nat.cast_sub hpow_le] using this
      have h3 : (3 : ℤ) ^ ((r + 1) * listOddCount w) = (3 : ℤ) ^ (r * listOddCount w) * (3 : ℤ) ^ listOddCount w := by
        rw [← pow_add]; congr 1; ring
      have h2 : (2 : ℤ) ^ ((r + 1) * w.length) = (2 : ℤ) ^ w.length * (2 : ℤ) ^ (r * w.length) := by
        rw [← pow_add]; congr 1; ring
      rw [h3, h2]
      calc ((3 : ℤ) ^ (r * listOddCount w) * (listAffNum w : ℤ) +
              (2 : ℤ) ^ w.length * (listAffNum (listRepeat r w) : ℤ)) *
              ((3 : ℤ) ^ listOddCount w - (2 : ℤ) ^ w.length)
          = (3 : ℤ) ^ (r * listOddCount w) * (listAffNum w : ℤ) * ((3 : ℤ) ^ listOddCount w - (2 : ℤ) ^ w.length) +
              (2 : ℤ) ^ w.length * ((listAffNum (listRepeat r w) : ℤ) * ((3 : ℤ) ^ listOddCount w - (2 : ℤ) ^ w.length)) := by ring
        _ = (3 : ℤ) ^ (r * listOddCount w) * (listAffNum w : ℤ) * ((3 : ℤ) ^ listOddCount w - (2 : ℤ) ^ w.length) +
              (2 : ℤ) ^ w.length * ((listAffNum w : ℤ) * ((3 : ℤ) ^ (r * listOddCount w) - (2 : ℤ) ^ (r * w.length))) := by rw [ihZ]
        _ = (listAffNum w : ℤ) * ((3 : ℤ) ^ (r * listOddCount w) * (3 : ℤ) ^ listOddCount w -
              (2 : ℤ) ^ w.length * (2 : ℤ) ^ (r * w.length)) := by ring
    exact_mod_cast hZ

private lemma negCycleAbs_repeat {w : List Bool} (hw : IsExpandingCycle w) {r : ℕ} (hr : 1 ≤ r) :
    IsExpandingCycle (listRepeat r w) ∧ negCycleAbs (listRepeat r w) = negCycleAbs w := by
  have hlen : (listRepeat r w).length = r * w.length := listRepeat_length r w
  have hodd : listOddCount (listRepeat r w) = r * listOddCount w := listRepeat_oddCount r w
  have hexp_r : 2 ^ (r * w.length) < 3 ^ (r * listOddCount w) := by
    rw [mul_comm r w.length, mul_comm r (listOddCount w), pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hw.2 (by omega)
  have hIs : IsExpandingCycle (listRepeat r w) := ⟨by rw [hlen]; exact Nat.mul_le_mul hr hw.1, by rw [hlen, hodd]; exact hexp_r⟩
  have hmul := listRepeat_affNum_mul r w (le_of_lt hw.2)
  have hden1 : (0 : ℝ) < (3 ^ listOddCount w : ℝ) - (2 ^ w.length : ℝ) := by
    have : (2 ^ w.length : ℝ) < (3 ^ listOddCount w : ℝ) := by exact_mod_cast hw.2
    linarith
  have hden2 : (0 : ℝ) < (3 ^ (r * listOddCount w) : ℝ) - (2 ^ (r * w.length) : ℝ) := by
    have : (2 ^ (r * w.length) : ℝ) < (3 ^ (r * listOddCount w) : ℝ) := by exact_mod_cast hexp_r
    linarith
  have hmulR : (listAffNum (listRepeat r w) : ℝ) * ((3 ^ listOddCount w : ℝ) - (2 ^ w.length : ℝ)) =
      (listAffNum w : ℝ) * ((3 ^ (r * listOddCount w) : ℝ) - (2 ^ (r * w.length) : ℝ)) := by
    have h := congrArg (Nat.cast (R := ℝ)) hmul
    simpa [Nat.cast_sub (le_of_lt hw.2), Nat.cast_sub (le_of_lt hexp_r)] using h
  refine ⟨hIs, ?_⟩
  unfold negCycleAbs
  rw [hlen, hodd, div_eq_div_iff hden2.ne' hden1.ne']
  exact hmulR

private lemma negCycleCong_repeat {x L : ℕ} {w : List Bool} (hw : IsExpandingCycle w)
    (hcong : negCycleCong x L w) (r : ℕ) :
    negCycleCong x L (listRepeat r w) := by
  unfold negCycleCong at hcong ⊢
  rw [listRepeat_length, listRepeat_oddCount]
  have hmul := listRepeat_affNum_mul r w (le_of_lt hw.2)
  have hpow_le : 2 ^ (r * w.length) ≤ 3 ^ (r * listOddCount w) := by
    rw [mul_comm r w.length, mul_comm r (listOddCount w), pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (le_of_lt hw.2) r
  have hmulZ : (listAffNum (listRepeat r w) : ℤ) * ((3 : ℤ) ^ listOddCount w - (2 : ℤ) ^ w.length) =
      (listAffNum w : ℤ) * ((3 : ℤ) ^ (r * listOddCount w) - (2 : ℤ) ^ (r * w.length)) := by
    have h := congrArg (Nat.cast (R := ℤ)) hmul
    simpa [Nat.cast_sub (le_of_lt hw.2), Nat.cast_sub hpow_le] using h
  have hprod_eq :
      (((3 : ℤ) ^ (r * listOddCount w) - (2 : ℤ) ^ (r * w.length)) * (x : ℤ) +
        (listAffNum (listRepeat r w) : ℤ)) * ((3 : ℤ) ^ listOddCount w - (2 : ℤ) ^ w.length) =
      ((3 : ℤ) ^ (r * listOddCount w) - (2 : ℤ) ^ (r * w.length)) *
        (((3 : ℤ) ^ listOddCount w - (2 : ℤ) ^ w.length) * (x : ℤ) + (listAffNum w : ℤ)) := by
    linear_combination hmulZ
  have hdvd_prod : (2 : ℤ) ^ L ∣
      (((3 : ℤ) ^ (r * listOddCount w) - (2 : ℤ) ^ (r * w.length)) * (x : ℤ) +
        (listAffNum (listRepeat r w) : ℤ)) * ((3 : ℤ) ^ listOddCount w - (2 : ℤ) ^ w.length) := by
    rw [hprod_eq]; exact dvd_mul_of_dvd_right hcong _
  have hcop : IsCoprime ((2 : ℤ) ^ L) ((3 : ℤ) ^ listOddCount w - (2 : ℤ) ^ w.length) := by
    refine IsCoprime.pow_left ?_
    have hodd : ((3 : ℤ) ^ listOddCount w - (2 : ℤ) ^ w.length) % 2 = 1 := by
      have h3 : (3 : ℤ) ^ listOddCount w % 2 = 1 := by
        induction listOddCount w with
        | zero => decide
        | succ k ih => rw [pow_succ, Int.mul_emod, ih]; decide
      have h2 : (2 : ℤ) ^ w.length % 2 = 0 := by
        obtain ⟨l, hl⟩ : ∃ l, w.length = l + 1 := ⟨w.length - 1, by have := hw.1; omega⟩
        rw [hl, pow_succ']; omega
      omega
    exact ⟨-(((3 : ℤ) ^ listOddCount w - (2 : ℤ) ^ w.length) / 2), 1, by omega⟩
  exact hcop.dvd_of_dvd_mul_right hdvd_prod

private lemma shortcutParityList_length (x L : ℕ) : (shortcutParityList x L).length = L := by
  induction L generalizing x with
  | zero => rfl
  | succ L ih => simp [shortcutParityList, ih]

private lemma shortcutParityList_affine (x L : ℕ) :
    2 ^ L * shortcutIter L x =
      3 ^ listOddCount (shortcutParityList x L) * x + listAffNum (shortcutParityList x L) := by
  induction L generalizing x with
  | zero => simp [shortcutParityList, shortcutIter, listOddCount, listAffNum]
  | succ L ih =>
    simp only [shortcutParityList, shortcutIter]
    have hsub := ih (shortcut x)
    by_cases hx : x % 2 = 1
    · have hsc : 2 * shortcut x = 3 * x + 1 := by
        unfold shortcut; have : x % 2 ≠ 0 := by omega
        simp [this]; omega
      simp only [hx, decide_true, listOddCount, ↓reduceIte, listAffNum]
      calc 2 ^ (L + 1) * shortcutIter L (shortcut x)
          = 2 * (2 ^ L * shortcutIter L (shortcut x)) := by rw [pow_succ']; ring
        _ = 2 * (3 ^ listOddCount (shortcutParityList (shortcut x) L) * shortcut x +
              listAffNum (shortcutParityList (shortcut x) L)) := by rw [hsub]
        _ = 3 ^ listOddCount (shortcutParityList (shortcut x) L) * (2 * shortcut x) +
              2 * listAffNum (shortcutParityList (shortcut x) L) := by ring
        _ = 3 ^ listOddCount (shortcutParityList (shortcut x) L) * (3 * x + 1) +
              2 * listAffNum (shortcutParityList (shortcut x) L) := by rw [hsc]
        _ = 3 ^ (1 + listOddCount (shortcutParityList (shortcut x) L)) * x +
              (3 ^ listOddCount (shortcutParityList (shortcut x) L) +
                2 * listAffNum (shortcutParityList (shortcut x) L)) := by
            rw [add_comm 1, pow_succ]; ring
    · have hev : x % 2 = 0 := by omega
      have hsc : 2 * shortcut x = x := by unfold shortcut; simp [hev]; omega
      simp only [hx, decide_false, listOddCount, Bool.false_eq_true, ↓reduceIte, zero_add, listAffNum]
      calc 2 ^ (L + 1) * shortcutIter L (shortcut x)
          = 2 * (2 ^ L * shortcutIter L (shortcut x)) := by rw [pow_succ']; ring
        _ = 2 * (3 ^ listOddCount (shortcutParityList (shortcut x) L) * shortcut x +
              listAffNum (shortcutParityList (shortcut x) L)) := by rw [hsub]
        _ = 3 ^ listOddCount (shortcutParityList (shortcut x) L) * (2 * shortcut x) +
              2 * listAffNum (shortcutParityList (shortcut x) L) := by ring
        _ = 3 ^ listOddCount (shortcutParityList (shortcut x) L) * x +
              2 * listAffNum (shortcutParityList (shortcut x) L) := by rw [hsc]

private lemma shortcutParityList_add (x a b : ℕ) :
    shortcutParityList x (a + b) = shortcutParityList x a ++ shortcutParityList (shortcutIter a x) b := by
  induction a generalizing x with
  | zero => simp [shortcutParityList, shortcutIter]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [shortcutParityList, shortcutIter, List.cons_append]
    rw [ih (shortcut x)]

private lemma shortcutParityList_unique_of_dvd :
    ∀ (L : ℕ) (x : ℕ) (p : List Bool),
      p.length = L →
      ((2 : ℤ) ^ L ∣ (3 : ℤ) ^ listOddCount p * (x : ℤ) + (listAffNum p : ℤ)) →
      p = shortcutParityList x L := by
  intro L
  induction L with
  | zero =>
    intro x p hlen _
    cases p with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ L ih =>
    intro x p hlen hdvd
    cases p with
    | nil => simp at hlen
    | cons b ps =>
      have hps_len : ps.length = L := by simp at hlen; exact hlen
      have h3_odd : ∀ k : ℕ, (3 : ℤ) ^ k % 2 = 1 := by
        intro k; induction k with
        | zero => decide
        | succ k ihk => rw [pow_succ, Int.mul_emod, ihk]; decide
      have hdvd2 : (2 : ℤ) ∣ (3 : ℤ) ^ listOddCount (b :: ps) * (x : ℤ) + (listAffNum (b :: ps) : ℤ) :=
        dvd_trans (dvd_pow_self 2 (by omega)) hdvd
      cases b with
      | false =>
        have hx_ev : x % 2 = 0 := by
          simp only [listOddCount, Bool.false_eq_true, ↓reduceIte, zero_add, listAffNum, Nat.cast_mul,
            Nat.cast_ofNat] at hdvd2
          obtain ⟨q, hq⟩ := hdvd2
          have h3o := h3_odd (listOddCount ps)
          have hmul : ((3 : ℤ) ^ listOddCount ps * (x : ℤ)) % 2 = (x : ℤ) % 2 := by
            rw [Int.mul_emod, h3o, one_mul, Int.emod_emod]
          omega
        have hsc : 2 * shortcut x = x := by unfold shortcut; simp [hx_ev]; omega
        have hdvd_ps : (2 : ℤ) ^ L ∣ (3 : ℤ) ^ listOddCount ps * (shortcut x : ℤ) + (listAffNum ps : ℤ) := by
          simp only [listOddCount, Bool.false_eq_true, ↓reduceIte, zero_add, listAffNum, Nat.cast_mul,
            Nat.cast_ofNat] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          refine ⟨q, ?_⟩
          have hscZ : (x : ℤ) = 2 * (shortcut x : ℤ) := by exact_mod_cast hsc.symm
          rw [hscZ, pow_succ'] at hq
          linarith
        have hrec := ih (shortcut x) ps hps_len hdvd_ps
        have hne : x % 2 ≠ 1 := by omega
        simp only [shortcutParityList, hne, decide_false, hrec]
      | true =>
        have hx_odd : x % 2 = 1 := by
          simp only [listOddCount, ↓reduceIte, listAffNum, Nat.cast_add, Nat.cast_pow, Nat.cast_mul,
            Nat.cast_ofNat] at hdvd2
          obtain ⟨q, hq⟩ := hdvd2
          have h3o := h3_odd (listOddCount ps)
          have h3o1 := h3_odd (1 + listOddCount ps)
          have hmul : ((3 : ℤ) ^ (1 + listOddCount ps) * (x : ℤ)) % 2 = (x : ℤ) % 2 := by
            rw [Int.mul_emod, h3o1, one_mul, Int.emod_emod]
          omega
        have hsc : 2 * shortcut x = 3 * x + 1 := by
          unfold shortcut
          have hne : x % 2 ≠ 0 := by omega
          simp only [hne, ↓reduceIte]
          omega
        have hdvd_ps : (2 : ℤ) ^ L ∣ (3 : ℤ) ^ listOddCount ps * (shortcut x : ℤ) + (listAffNum ps : ℤ) := by
          simp only [listOddCount, ↓reduceIte, listAffNum, Nat.cast_add, Nat.cast_pow, Nat.cast_mul,
            Nat.cast_ofNat] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          refine ⟨q, ?_⟩
          have hscZ : 3 * (x : ℤ) + 1 = 2 * (shortcut x : ℤ) := by exact_mod_cast hsc.symm
          have h3pow : (3 : ℤ) ^ (1 + listOddCount ps) = (3 : ℤ) ^ listOddCount ps * 3 := by
            rw [add_comm, pow_succ]
          rw [h3pow, pow_succ'] at hq
          have hrew : (3 : ℤ) ^ listOddCount ps * 3 * (x : ℤ) +
              ((3 : ℤ) ^ listOddCount ps + 2 * (listAffNum ps : ℤ)) =
              2 * ((3 : ℤ) ^ listOddCount ps * (shortcut x : ℤ) + (listAffNum ps : ℤ)) := by
            calc (3 : ℤ) ^ listOddCount ps * 3 * (x : ℤ) +
                  ((3 : ℤ) ^ listOddCount ps + 2 * (listAffNum ps : ℤ))
                = (3 : ℤ) ^ listOddCount ps * (3 * (x : ℤ) + 1) + 2 * (listAffNum ps : ℤ) := by ring
              _ = (3 : ℤ) ^ listOddCount ps * (2 * (shortcut x : ℤ)) + 2 * (listAffNum ps : ℤ) := by rw [hscZ]
              _ = 2 * ((3 : ℤ) ^ listOddCount ps * (shortcut x : ℤ) + (listAffNum ps : ℤ)) := by ring
          linarith
        have hrec := ih (shortcut x) ps hps_len hdvd_ps
        simp only [shortcutParityList, hx_odd, decide_true, hrec]

private lemma shortcutParityList_even_run (a u : ℕ) :
    shortcutIter a (2 ^ a * u) = u ∧
    shortcutParityList (2 ^ a * u) a = List.replicate a false := by
  induction a with
  | zero => simp [shortcutIter, shortcutParityList]
  | succ a ih =>
    have hev : (2 ^ (a + 1) * u) % 2 = 0 := by rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
    have hsc : shortcut (2 ^ (a + 1) * u) = 2 ^ a * u := by
      unfold shortcut; simp only [hev, ↓reduceIte]
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
    have hne : (2 ^ (a + 1) * u) % 2 ≠ 1 := by omega
    simp only [shortcutIter, shortcutParityList, List.replicate_succ, hsc, hne, decide_false]
    exact ⟨ih.1, by rw [ih.2]⟩

private lemma listOddCount_replicate_false (m : ℕ) :
    listOddCount (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, listOddCount, ih]

private lemma listAffNum_replicate_false (m : ℕ) :
    listAffNum (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, listAffNum, ih]

private lemma shortcut_one_syr_step {x : ℕ} (hx : x % 2 = 1) :
    shortcutIter (syrVal x) x = syr x ∧
    listOddCount (shortcutParityList x (syrVal x)) = 1 ∧
    listAffNum (shortcutParityList x (syrVal x)) = 1 := by
  have hpos : 1 ≤ syrVal x := by
    have hge := (syracuse_affine_identity hx 1).2.1
    simpa [syrValSum, syrCValSum, syrVal] using hge
  obtain ⟨a, ha⟩ : ∃ a, syrVal x = a + 1 := ⟨syrVal x - 1, by omega⟩
  have hfac : 2 ^ syrVal x * syr x = 3 * x + 1 := by
    have haff := (syracuse_affine_identity hx 1).1
    simpa [syrValSum, syrCValSum, syrIter, syrCIter, syrCarry, syrVal, syr] using haff
  have hsc : shortcut x = 2 ^ a * syr x := by
    unfold shortcut
    have hne : x % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    rw [ha, pow_succ', mul_assoc] at hfac
    omega
  rw [ha]
  have hrun := shortcutParityList_even_run a (syr x)
  have hne1 : x % 2 = 1 := hx
  simp only [shortcutIter, shortcutParityList, hsc, hne1, decide_true, hrun.1, hrun.2,
    listOddCount, listAffNum, listOddCount_replicate_false, listAffNum_replicate_false]
  exact ⟨trivial, rfl, rfl⟩

private lemma syrOdd_odd_38b {x : ℕ} (hx : x % 2 = 1) (K : ℕ) : syrOdd x K % 2 = 1 := by
  have hfac_eq : ∀ n : ℕ, 0 < n → twoVal n = n.factorization 2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro hn
      by_cases h2n : n % 2 = 0
      · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
        have hq0 : 0 < q := by omega
        have htv : twoVal (2 * q) = twoVal q + 1 := by
          obtain ⟨t, ht⟩ : ∃ t, 2 * q = t + 1 := ⟨2 * q - 1, by omega⟩
          rw [ht]; conv_lhs => unfold twoVal
          have hev : (t + 1) % 2 = 0 := by omega
          have hd : (t + 1) / 2 = q := by omega
          simp only [hev, ↓reduceIte, hd]
        rw [htv, ihn q (by omega) hq0, Nat.factorization_mul (by decide) hq0.ne',
          Finsupp.add_apply, (by decide : Nat.Prime 2).factorization_self]
        omega
      · have htv0 : twoVal n = 0 := by
          cases n with
          | zero => omega
          | succ m =>
            unfold twoVal
            have hne : (m + 1) % 2 ≠ 0 := by omega
            simp only [hne, ↓reduceIte]
        rw [htv0]
        exact (Nat.factorization_eq_zero_of_not_dvd (by omega)).symm
  have hodd_step : ∀ y : ℕ, y % 2 = 1 → syr y % 2 = 1 := by
    intro y hy
    have hstep : 2 ^ syrVal y * syr y = 3 * y + 1 := by
      simpa [syrValSum, syrCValSum, syrCIter, syrCarry, syrVal, syr] using
        (syracuse_affine_identity hy 1).1
    by_contra hev
    have h2div : 2 ∣ syr y := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨m, hm⟩ := h2div
    have hpow_dvd : 2 ^ (syrVal y + 1) ∣ 3 * y + 1 := ⟨m, by rw [pow_succ, mul_assoc, ← hm, hstep]⟩
    have hle : syrVal y + 1 ≤ (3 * y + 1).factorization 2 :=
      ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization (by omega)).mp hpow_dvd
    have htv : syrVal y = (3 * y + 1).factorization 2 := hfac_eq (3 * y + 1) (by omega)
    omega
  have hodd_all : ∀ k y : ℕ, y % 2 = 1 → syrCIter 3 k y % 2 = 1 := by
    intro k
    induction k with
    | zero => intro y hy; exact hy
    | succ k ihk => intro y hy; exact ihk (syr y) (hodd_step y hy)
  exact hodd_all K x hx

private lemma shortcutParityList_at_syrValSum {x : ℕ} (hx : x % 2 = 1) (K : ℕ) :
    shortcutIter (syrValSum x K) x = syrOdd x K ∧
    listOddCount (shortcutParityList x (syrValSum x K)) = K ∧
    listAffNum (shortcutParityList x (syrValSum x K)) = syrCarry x K := by
  induction K with
  | zero =>
    simp [syrValSum, syrCValSum, syrOdd, syrCIter, syrCarry, shortcutIter,
      shortcutParityList, listOddCount, listAffNum]
  | succ K ih =>
    have hsum_succ : syrValSum x (K + 1) = syrValSum x K + syrVal (syrOdd x K) := by
      have hadd : ∀ c a b y, syrCValSum c y (a + b) = syrCValSum c y a + syrCValSum c (syrCIter c a y) b := by
        intro c a; induction a with
        | zero => intro b y; simp [syrCValSum, syrCIter]
        | succ a iha =>
          intro b y; rw [Nat.succ_add]
          change syrCVal c y + syrCValSum c (syrC c y) (a + b) =
            (syrCVal c y + syrCValSum c (syrC c y) a) + syrCValSum c (syrCIter c a (syrC c y)) b
          rw [iha b (syrC c y)]; omega
      simpa [syrValSum, syrCValSum, syrVal, syrOdd] using hadd 3 K 1 x
    have hodd_succ : syrOdd x (K + 1) = syr (syrOdd x K) := by
      have hadd : ∀ c a b y, syrCIter c (a + b) y = syrCIter c b (syrCIter c a y) := by
        intro c a; induction a with
        | zero => intro b y; simp [syrCIter]
        | succ a iha => intro b y; rw [Nat.succ_add]; exact iha b (syrC c y)
      simpa [syrOdd, syrCIter, syr] using hadd 3 K 1 x
    have hxk_odd : syrOdd x K % 2 = 1 := syrOdd_odd_38b hx K
    have hstep := shortcut_one_syr_step hxk_odd
    have hsc_add : ∀ a b y, shortcutIter (a + b) y = shortcutIter b (shortcutIter a y) := by
      intro a; induction a with
      | zero => intro b y; simp [shortcutIter]
      | succ a iha => intro b y; rw [Nat.succ_add]; exact iha b (shortcut y)
    rw [hsum_succ, hodd_succ, hsc_add, ih.1, shortcutParityList_add, ih.1,
      listOddCount_append, ih.2.1, listAffNum_append, shortcutParityList_length, ih.2.2,
      hstep.1, hstep.2.1, hstep.2.2, syrCarry]
    refine ⟨rfl, rfl, ?_⟩
    ring

private lemma negCycleInfVal_mono (x : ℕ) : Monotone (negCycleInfVal x) := by
  refine monotone_nat_of_le_succ fun L => ?_
  unfold negCycleInfVal
  rw [shortcutParityList_add x L 1]
  set p := shortcutParityList x L
  set y := shortcutIter L x
  have hp_len : p.length = L := shortcutParityList_length x L
  by_cases hy : y % 2 = 1
  · have h1 : shortcutParityList y 1 = [true] := by simp [shortcutParityList, hy]
    rw [h1, listOddCount_append, listAffNum_append, hp_len]
    simp only [listOddCount, ↓reduceIte, add_zero, listAffNum, pow_zero, mul_zero,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ listOddCount p := by positivity
    rw [pow_succ 3 (listOddCount p), pow_succ 2 L]
    field_simp [h3pos.ne']
    linarith
  · have h1 : shortcutParityList y 1 = [false] := by
      have : y % 2 ≠ 1 := hy; simp [shortcutParityList, this]
    rw [h1, listOddCount_append, listAffNum_append, hp_len]
    simp only [listOddCount, Bool.false_eq_true, ↓reduceIte, add_zero, listAffNum, mul_zero,
      pow_zero, one_mul]
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ listOddCount p := by positivity
    rw [pow_succ]
    apply div_le_div_of_nonneg_right _ h3pos.le
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]

/-- **Pillar 3A Flagship (`negCycle_exact_infimum`):**
For EVERY `x : ℕ` and EVERY `L : ℕ`:
1. **Exact lower bound:** Every expanding cycle `w` whose negative rational periodic point satisfies
   `z ≡ x (mod 2^L)` (`negCycleCong x L w`) obeys `negCycleInfVal x L ≤ negCycleAbs w`, where
   `negCycleInfVal x L = (A_L(x) + 2^L) / 3^{k_L} = B_L(x) + 2^L / 3^{k_L}`.
2. **Exact tightness via `1`-padded periodic approximants:** For EVERY `ε > 0`, there exists `M : ℕ`
   such that `w_M = shortcutParityList x L ++ List.replicate M true` is an expanding cycle with
   `negCycleCong x L w_M` and `negCycleAbs w_M < negCycleInfVal x L + ε`.
3. **Exact Syracuse identification:** For odd `x` and every `K : ℕ`, at `L = syrValSum x K`:
   `listOddCount (shortcutParityList x (syrValSum x K)) = K`,
   `(listAffNum (shortcutParityList x (syrValSum x K)) : ℝ) / 3^K = syrPartialSum x K`, and
   `negCycleInfVal x (syrValSum x K) = syrPartialSum x K + 3 * syrTerm x K`. -/
theorem negCycle_exact_infimum (x L : ℕ) :
    (∀ w : List Bool, IsExpandingCycle w → negCycleCong x L w →
      negCycleInfVal x L ≤ negCycleAbs w) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      let w := shortcutParityList x L ++ List.replicate M true
      IsExpandingCycle w ∧ negCycleCong x L w ∧ negCycleAbs w < negCycleInfVal x L + ε) ∧
    (x % 2 = 1 → ∀ K : ℕ,
      listOddCount (shortcutParityList x (syrValSum x K)) = K ∧
      (listAffNum (shortcutParityList x (syrValSum x K)) : ℝ) / (3 : ℝ) ^ K = syrPartialSum x K ∧
      negCycleInfVal x (syrValSum x K) = syrPartialSum x K + 3 * syrTerm x K) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: exact lower bound
    intro w hw hcong
    set r := max 1 L
    have hr1 : 1 ≤ r := le_max_left 1 L
    have hrL : L ≤ r := le_max_right 1 L
    have hrep := negCycleAbs_repeat hw hr1
    have hrep_cong := negCycleCong_repeat hw hcong r
    set W := listRepeat r w
    have hW_len : L ≤ W.length := by
      rw [listRepeat_length]
      calc L ≤ r := hrL
        _ = r * 1 := (mul_one r).symm
        _ ≤ r * w.length := Nat.mul_le_mul_left r hw.1
    set p := W.take L
    set q := W.drop L
    have hpq : p ++ q = W := List.take_append_drop L W
    have hp_len : p.length = L := by simp [p, List.length_take, min_eq_left hW_len]
    -- Show p = shortcutParityList x L from negCycleCong x L W
    have hp_eq : p = shortcutParityList x L := by
      apply shortcutParityList_unique_of_dvd L x p hp_len
      unfold negCycleCong at hrep_cong
      rw [← hpq, listOddCount_append, listAffNum_append, List.length_append, hp_len] at hrep_cong
      have hdvd_3q : (2 : ℤ) ^ L ∣
          (3 : ℤ) ^ listOddCount q * ((3 : ℤ) ^ listOddCount p * (x : ℤ) + (listAffNum p : ℤ)) := by
        obtain ⟨k, hk⟩ := hrep_cong
        refine ⟨k + (2 : ℤ) ^ q.length * (x : ℤ) - (listAffNum q : ℤ), ?_⟩
        have h3 : (3 : ℤ) ^ (listOddCount p + listOddCount q) =
            (3 : ℤ) ^ listOddCount q * (3 : ℤ) ^ listOddCount p := by rw [pow_add]; ring
        have h2 : (2 : ℤ) ^ (L + q.length) = (2 : ℤ) ^ L * (2 : ℤ) ^ q.length := pow_add 2 L q.length
        push_cast at hk
        rw [h3, h2] at hk
        linarith
      have hcop : IsCoprime ((2 : ℤ) ^ L) ((3 : ℤ) ^ listOddCount q) := by
        refine IsCoprime.pow_left (IsCoprime.pow_right ?_)
        exact ⟨-1, 1, by norm_num⟩
      exact hcop.dvd_of_dvd_mul_left hdvd_3q
    -- 4-line integer inequality proving negCycleInfVal x L ≤ negCycleAbs W = negCycleAbs w
    rw [← hrep.2]
    unfold negCycleInfVal negCycleAbs
    rw [← hp_eq]
    have hden_W : (0 : ℝ) < (3 ^ listOddCount W : ℝ) - (2 ^ W.length : ℝ) := by
      have : (2 ^ W.length : ℝ) < (3 ^ listOddCount W : ℝ) := by exact_mod_cast hrep.1.2
      linarith
    have hden_p : (0 : ℝ) < (3 : ℝ) ^ listOddCount p := by positivity
    rw [div_le_div_iff₀ hden_p hden_W]
    have hNat : (listAffNum p + 2 ^ L) * (3 ^ listOddCount W - 2 ^ W.length) ≤
        listAffNum W * 3 ^ listOddCount p := by
      rw [← hpq, listOddCount_append, listAffNum_append, List.length_append, hp_len]
      have hq_ge := listAffNum_add_two_pow_ge_three_pow q
      have hp_ge := listAffNum_add_two_pow_ge_three_pow p
      rw [hp_len] at hp_ge
      have hpow_lt : 2 ^ (L + q.length) ≤ 3 ^ (listOddCount p + listOddCount q) := by
        have := hrep.1.2
        rw [← hpq, listOddCount_append, List.length_append, hp_len] at this
        exact le_of_lt this
      zify [hpow_lt]
      have h1 : ((2 : ℤ) ^ L * (3 : ℤ) ^ listOddCount p) * (3 : ℤ) ^ listOddCount q ≤
          ((2 : ℤ) ^ L * (3 : ℤ) ^ listOddCount p) * ((listAffNum q : ℤ) + (2 : ℤ) ^ q.length) := by
        have hqZ : (3 : ℤ) ^ listOddCount q ≤ (listAffNum q : ℤ) + (2 : ℤ) ^ q.length := by exact_mod_cast hq_ge
        exact mul_le_mul_of_nonneg_left hqZ (by positivity)
      have h2 : (3 : ℤ) ^ listOddCount p * (2 : ℤ) ^ (L + q.length) ≤
          ((listAffNum p : ℤ) + (2 : ℤ) ^ L) * (2 : ℤ) ^ (L + q.length) := by
        have hpZ : (3 : ℤ) ^ listOddCount p ≤ (listAffNum p : ℤ) + (2 : ℤ) ^ L := by exact_mod_cast hp_ge
        exact mul_le_mul_of_nonneg_right hpZ (by positivity)
      have h3a : (3 : ℤ) ^ (listOddCount p + listOddCount q) = (3 : ℤ) ^ listOddCount p * (3 : ℤ) ^ listOddCount q := pow_add _ _ _
      have h2a : (2 : ℤ) ^ (L + q.length) = (2 : ℤ) ^ L * (2 : ℤ) ^ q.length := pow_add _ _ _
      rw [h3a, h2a]
      nlinarith [h1, h2]
    have hR : ((listAffNum p : ℝ) + (2 : ℝ) ^ L) * ((3 ^ listOddCount W : ℝ) - (2 ^ W.length : ℝ)) ≤
        (listAffNum W : ℝ) * (3 : ℝ) ^ listOddCount p := by
      have h : (((listAffNum p + 2 ^ L) * (3 ^ listOddCount W - 2 ^ W.length) : ℕ) : ℝ) ≤
          ((listAffNum W * 3 ^ listOddCount p : ℕ) : ℝ) := Nat.cast_le.mpr hNat
      simpa [Nat.cast_sub (le_of_lt hrep.1.2)] using h
    exact hR
  · -- Part 2: 1-padded periodic approximants w_M = p ++ replicate M true
    intro ε hε
    set p := shortcutParityList x L
    have hp_len : p.length = L := shortcutParityList_length x L
    set K := listOddCount p
    set A := listAffNum p
    have hI_nn : 0 ≤ negCycleInfVal x L := by unfold negCycleInfVal; positivity
    -- Choose M large enough that 2^{L + M} < 3^{K + M} and I * 2^{L+M} / (3^{K+M} - 2^{L+M}) < ε
    have htend : Tendsto (fun M : ℕ => ((2 / 3 : ℝ) ^ M)) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    set C : ℝ := (2 : ℝ) ^ L / (3 : ℝ) ^ K
    have hC_pos : 0 < C := by positivity
    set δ : ℝ := min (1 / (2 * C)) (ε / (2 * (negCycleInfVal x L + 1) * C))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htend δ hδ_pos
    set M := max M₀ 1
    have hM1 : 1 ≤ M := le_max_right M₀ 1
    have hM_small : (2 / 3 : ℝ) ^ M < δ := by
      have h := hM₀ M (le_max_left M₀ 1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    have hrat_lt_half : (2 : ℝ) ^ (L + M) / (3 : ℝ) ^ (K + M) < 1 / 2 := by
      have hrew : (2 : ℝ) ^ (L + M) / (3 : ℝ) ^ (K + M) = C * (2 / 3 : ℝ) ^ M := by
        dsimp only [C]; rw [pow_add, pow_add, div_pow]; ring
      rw [hrew]
      have hle : δ ≤ 1 / (2 * C) := min_le_left _ _
      calc C * (2 / 3 : ℝ) ^ M < C * δ := mul_lt_mul_of_pos_left hM_small hC_pos
        _ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left hle hC_pos.le
        _ = 1 / 2 := by field_simp [hC_pos.ne']
    have hrat_lt_eps : (2 : ℝ) ^ (L + M) / (3 : ℝ) ^ (K + M) * (2 * negCycleInfVal x L) < ε := by
      have hrew : (2 : ℝ) ^ (L + M) / (3 : ℝ) ^ (K + M) = C * (2 / 3 : ℝ) ^ M := by
        dsimp only [C]; rw [pow_add, pow_add, div_pow]; ring
      rw [hrew]
      have hle : δ ≤ ε / (2 * (negCycleInfVal x L + 1) * C) := min_le_right _ _
      have hstep : C * (2 / 3 : ℝ) ^ M < ε / (2 * (negCycleInfVal x L + 1)) := by
        calc C * (2 / 3 : ℝ) ^ M < C * δ := mul_lt_mul_of_pos_left hM_small hC_pos
          _ ≤ C * (ε / (2 * (negCycleInfVal x L + 1) * C)) := mul_le_mul_of_nonneg_left hle hC_pos.le
          _ = ε / (2 * (negCycleInfVal x L + 1)) := by field_simp [hC_pos.ne']
      calc C * (2 / 3 : ℝ) ^ M * (2 * negCycleInfVal x L)
          ≤ C * (2 / 3 : ℝ) ^ M * (2 * (negCycleInfVal x L + 1)) := by
            apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ < (ε / (2 * (negCycleInfVal x L + 1))) * (2 * (negCycleInfVal x L + 1)) :=
            mul_lt_mul_of_pos_right hstep (by positivity)
        _ = ε := by field_simp [show (2 * (negCycleInfVal x L + 1)) ≠ 0 by positivity]
    refine ⟨M, ?_⟩
    set w := p ++ List.replicate M true
    have hw_len : w.length = L + M := by simp [w, hp_len]
    have hw_odd : listOddCount w = K + M := by
      simp [w, listOddCount_append, listOddCount_replicate_true, K]
    have hw_exp : 2 ^ w.length < 3 ^ listOddCount w := by
      rw [hw_len, hw_odd]
      have h1 : (2 : ℝ) ^ (L + M) < (3 : ℝ) ^ (K + M) := by
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ (K + M) := by positivity
        have := (div_lt_iff₀ h3pos).mp (lt_trans hrat_lt_half (by norm_num : (1 / 2 : ℝ) < 1))
        linarith
      exact_mod_cast h1
    have hIs : IsExpandingCycle w := ⟨by rw [hw_len]; omega, hw_exp⟩
    have hcong : negCycleCong x L w := by
      unfold negCycleCong
      rw [hw_len, hw_odd]
      have haff_w : listAffNum w = 3 ^ M * A + 2 ^ L * listAffNum (List.replicate M true) := by
        simp [w, listAffNum_append, listOddCount_replicate_true, hp_len, A]
      rw [haff_w]
      have hsc := shortcutParityList_affine x L
      have hscZ : (3 : ℤ) ^ K * (x : ℤ) + (A : ℤ) = (2 : ℤ) ^ L * (shortcutIter L x : ℤ) := by
        exact_mod_cast hsc.symm
      refine ⟨(3 : ℤ) ^ M * (shortcutIter L x : ℤ) - (2 : ℤ) ^ M * (x : ℤ) +
          (listAffNum (List.replicate M true) : ℤ), ?_⟩
      have h3 : (3 : ℤ) ^ (K + M) = (3 : ℤ) ^ M * (3 : ℤ) ^ K := by rw [pow_add]; ring
      have h2 : (2 : ℤ) ^ (L + M) = (2 : ℤ) ^ L * (2 : ℤ) ^ M := pow_add 2 L M
      push_cast
      rw [h3, h2]
      linear_combination (3 : ℤ) ^ M * hscZ
    have hlt_eps : negCycleAbs w < negCycleInfVal x L + ε := by
      unfold negCycleAbs
      rw [hw_len, hw_odd]
      have haff_w : (listAffNum w : ℝ) =
          (3 : ℝ) ^ M * ((A : ℝ) + (2 : ℝ) ^ L) - (2 : ℝ) ^ (L + M) := by
        have h1 := listAffNum_append p (List.replicate M true)
        have h2 := listAffNum_replicate_true M
        have h1R : (listAffNum w : ℝ) =
            (3 : ℝ) ^ M * (A : ℝ) + (2 : ℝ) ^ L * (listAffNum (List.replicate M true) : ℝ) := by
          have := congrArg (Nat.cast (R := ℝ)) h1
          simpa [w, listOddCount_replicate_true, hp_len, A] using this
        have h2R : (listAffNum (List.replicate M true) : ℝ) = (3 : ℝ) ^ M - (2 : ℝ) ^ M := by
          have := congrArg (Nat.cast (R := ℝ)) h2; push_cast at this; linarith
        rw [h1R, h2R, pow_add]; ring
      rw [haff_w]
      have hden_pos : (0 : ℝ) < (3 : ℝ) ^ (K + M) - (2 : ℝ) ^ (L + M) := by
        have : (2 ^ (L + M) : ℝ) < (3 ^ (K + M) : ℝ) := by exact_mod_cast (by simpa [hw_len, hw_odd] using hw_exp)
        linarith
      have hden_ge_half : (3 : ℝ) ^ (K + M) / 2 < (3 : ℝ) ^ (K + M) - (2 : ℝ) ^ (L + M) := by
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ (K + M) := by positivity
        have := (div_lt_iff₀ h3pos).mp hrat_lt_half
        linarith
      have hI_eq : (3 : ℝ) ^ M * ((A : ℝ) + (2 : ℝ) ^ L) = negCycleInfVal x L * (3 : ℝ) ^ (K + M) := by
        unfold negCycleInfVal
        dsimp only [A, K, p]
        have h3ne : (3 : ℝ) ^ listOddCount (shortcutParityList x L) ≠ 0 := by positivity
        rw [pow_add]; field_simp [h3ne]
      rw [hI_eq, div_lt_iff₀ hden_pos]
      have hbound : negCycleInfVal x L * (2 : ℝ) ^ (L + M) < ε * ((3 : ℝ) ^ (K + M) - (2 : ℝ) ^ (L + M)) := by
        have h1 : negCycleInfVal x L * (2 : ℝ) ^ (L + M) < ε * ((3 : ℝ) ^ (K + M) / 2) := by
          have h3pos : (0 : ℝ) < (3 : ℝ) ^ (K + M) := by positivity
          have h2 := mul_lt_mul_of_pos_right hrat_lt_eps h3pos
          have hrew : (2 : ℝ) ^ (L + M) / (3 : ℝ) ^ (K + M) * (2 * negCycleInfVal x L) * (3 : ℝ) ^ (K + M) =
              2 * (negCycleInfVal x L * (2 : ℝ) ^ (L + M)) := by field_simp [h3pos.ne']
          rw [hrew] at h2
          linarith
        nlinarith [hden_ge_half, hε]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (L + M) := by positivity
      linarith
    exact ⟨hIs, hcong, hlt_eps⟩
  · -- Part 3: Syracuse identification at L = syrValSum x K
    intro hx K
    have hid := shortcutParityList_at_syrValSum hx K
    have hps : (syrCarry x K : ℝ) / (3 : ℝ) ^ K = syrPartialSum x K := by
      have h := syr_scaled_product_eq_sum hx K
      linarith [h.2.2.1, h.2.2.2.1]
    refine ⟨hid.2.1, ?_, ?_⟩
    · rw [hid.2.2]; exact hps
    · unfold negCycleInfVal syrTerm
      rw [hid.2.1, hid.2.2, add_div, hps, pow_succ]
      have h3ne : (3 : ℝ) ^ K ≠ 0 := by positivity
      field_simp [h3ne]

/-! ### Part 3B: Simultaneous Archimedean + `2`-Adic Rational-Cycle Escape Equivalence & Dyadic Coalescence Lattice -/

private lemma iter_add_38b (a b n : ℕ) : Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add]; exact ih (Collatz.step n)

private lemma iter_halve_38b (a u : ℕ) : Collatz.iter a (2 ^ a * u) = u := by
  induction a with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    have hev : (2 ^ (a + 1) * u) % 2 = 0 := by rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
    have hstep : Collatz.step (2 ^ (a + 1) * u) = 2 ^ a * u := by
      unfold Collatz.step; simp only [hev, ↓reduceIte]
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
    show Collatz.iter a (Collatz.step (2 ^ (a + 1) * u)) = u
    rw [hstep]; exact ih

private lemma isDivergentOrbit_iff_odd_part {n : ℕ} (hn : 0 < n) :
    ∃ x : ℕ, x % 2 = 1 ∧ (IsDivergentOrbit n ↔ IsDivergentOrbit x) := by
  set a := n.factorization 2
  have h2dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  set x := n / 2 ^ a
  have hmul : 2 ^ a * x = n := Nat.mul_div_cancel' h2dvd
  have hx_odd : x % 2 = 1 := by
    by_contra hev
    have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨q, hq⟩ := h2x
    have hdvd1 : 2 ^ (a + 1) ∣ n := ⟨q, by rw [← hmul, hq, pow_succ]; ring⟩
    have hle : a + 1 ≤ a := ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hn.ne').mp hdvd1
    omega
  refine ⟨x, hx_odd, ?_⟩
  have hiter_a : Collatz.iter a n = x := by rw [← hmul]; exact iter_halve_38b a x
  constructor
  · intro hdiv B
    set M := max B ((Finset.range a).sup (fun k => Collatz.iter k n))
    obtain ⟨k, hk⟩ := hdiv M
    have hka : a ≤ k := by
      by_contra hlt
      have hmem : k ∈ Finset.range a := Finset.mem_range.mpr (by omega)
      have hle : Collatz.iter k n ≤ (Finset.range a).sup (fun j => Collatz.iter j n) :=
        Finset.le_sup (f := fun j => Collatz.iter j n) hmem
      have : M ≥ (Finset.range a).sup (fun j => Collatz.iter j n) := le_max_right _ _
      omega
    refine ⟨k - a, ?_⟩
    have heq : Collatz.iter (k - a) x = Collatz.iter k n := by
      rw [← hiter_a, ← iter_add_38b, Nat.add_sub_cancel' hka]
    rw [heq]
    exact lt_of_le_of_lt (le_max_left _ _) hk
  · intro hdiv B
    obtain ⟨k, hk⟩ := hdiv B
    refine ⟨a + k, ?_⟩
    rw [iter_add_38b, hiter_a]
    exact hk

/-- **Pillar 3B Flagship (`rational_periodic_approximant_escape_iff_no_divergence`):**
1. **Per-orbit exact equivalence (for every odd `x`):**
   `IsDivergentOrbit x` holds IF AND ONLY IF there exists a uniform Archimedean bound `B : ℝ` such
   that at every `2`-adic precision `L`, some expanding negative rational periodic point `z ≡ x (mod 2^L)`
   satisfies `|z| ≤ B` — and equivalently, `¬ IsDivergentOrbit x` holds IF AND ONLY IF EVERY sequence
   of `2`-adically converging negative rational periodic points escapes every bounded real interval
   (`∀ B, ∃ L₀, ∀ L ≥ L₀, ∀ w, IsExpandingCycle w → negCycleCong x L w → B < negCycleAbs w`).
2. **Global equivalence on frozen `Collatz.iter`:**
   `(∀ n, 0 < n → ¬ IsDivergentOrbit n) ↔ (∀ x, x % 2 = 1 → ∀ B, ∃ L₀, ∀ L ≥ L₀, ∀ w, IsExpandingCycle w → negCycleCong x L w → B < negCycleAbs w)`.
3. **Exact Archimedean limit & dyadic coalescence lattice:**
   For every divergent odd `x`, `negCycleInfVal x L → ∑' j, syrTerm x j = syrCInfty x - x`, AND if
   two divergent odd orbits `x, y` coalesce at step `(a, b)` (`syrOdd x a = syrOdd y b`), then
   `(3 : ℝ) ^ a * (2 : ℝ) ^ syrValSum y b * syrCInfty x = (3 : ℝ) ^ b * (2 : ℝ) ^ syrValSum x a * syrCInfty y`
   (in particular, synchronous coalescence `a = b = t` forces `syrCInfty x / syrCInfty y ∈ 2^ℤ`!). -/
theorem rational_periodic_approximant_escape_iff_no_divergence :
    (∀ x : ℕ, x % 2 = 1 →
      (IsDivergentOrbit x ↔
        ∃ B : ℝ, ∀ L : ℕ, ∃ w : List Bool,
          IsExpandingCycle w ∧ negCycleCong x L w ∧ negCycleAbs w ≤ B) ∧
      (¬ IsDivergentOrbit x ↔
        ∀ B : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ w : List Bool,
          IsExpandingCycle w → negCycleCong x L w → B < negCycleAbs w)) ∧
    ((∀ n : ℕ, 0 < n → ¬ IsDivergentOrbit n) ↔
      (∀ x : ℕ, x % 2 = 1 → ∀ B : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ w : List Bool,
        IsExpandingCycle w → negCycleCong x L w → B < negCycleAbs w)) ∧
    (∀ x : ℕ, x % 2 = 1 → IsDivergentOrbit x →
      Tendsto (negCycleInfVal x) atTop (nhds (∑' j : ℕ, syrTerm x j)) ∧
      (x : ℝ) + ∑' j : ℕ, syrTerm x j = syrCInfty x) ∧
    (∀ x y a b : ℕ, x % 2 = 1 → y % 2 = 1 → IsDivergentOrbit x → IsDivergentOrbit y →
      syrOdd x a = syrOdd y b →
      (3 : ℝ) ^ a * (2 : ℝ) ^ syrValSum y b * syrCInfty x =
        (3 : ℝ) ^ b * (2 : ℝ) ^ syrValSum x a * syrCInfty y) := by
  -- Helper: if x is odd and divergent, negCycleInfVal x → ∑' j, syrTerm x j
  have hlim_div : ∀ x : ℕ, x % 2 = 1 → IsDivergentOrbit x →
      Tendsto (negCycleInfVal x) atTop (nhds (∑' j : ℕ, syrTerm x j)) ∧
      ∀ L : ℕ, negCycleInfVal x L ≤ ∑' j : ℕ, syrTerm x j := by
    intro x hx hdiv
    have hsum := (divergent_summable_syrTerm hx hdiv).1
    have hsub_tend : Tendsto (fun K : ℕ => negCycleInfVal x (syrValSum x K)) atTop
        (nhds (∑' j : ℕ, syrTerm x j)) := by
      have hrew : (fun K : ℕ => negCycleInfVal x (syrValSum x K)) =
          fun K => syrPartialSum x K + 3 * syrTerm x K := by
        funext K; exact ((negCycle_exact_infimum x (syrValSum x K)).2.2 hx K).2.2
      rw [hrew]
      have h1 : Tendsto (syrPartialSum x) atTop (nhds (∑' j : ℕ, syrTerm x j)) :=
        hsum.hasSum.tendsto_sum_nat
      have h2 : Tendsto (fun K : ℕ => 3 * syrTerm x K) atTop (nhds 0) := by
        simpa using hsum.tendsto_atTop_zero.const_mul 3
      simpa using h1.add h2
    have hmono := negCycleInfVal_mono x
    have hle_lim : ∀ L : ℕ, negCycleInfVal x L ≤ ∑' j : ℕ, syrTerm x j := by
      intro L
      have hSge : ∀ K : ℕ, K ≤ syrValSum x K := fun K => (syracuse_affine_identity hx K).2.1
      refine ge_of_tendsto hsub_tend (Filter.eventually_atTop.mpr ⟨L, fun K hKL => ?_⟩)
      exact hmono (le_trans hKL (hSge K))
    have htend : Tendsto (negCycleInfVal x) atTop (nhds (∑' j : ℕ, syrTerm x j)) := by
      rw [Metric.tendsto_atTop] at hsub_tend ⊢
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := hsub_tend ε hε
      refine ⟨syrValSum x K₀, fun L hL => ?_⟩
      have h1 : negCycleInfVal x (syrValSum x K₀) ≤ negCycleInfVal x L := hmono hL
      have h2 : negCycleInfVal x L ≤ ∑' j : ℕ, syrTerm x j := hle_lim L
      have h3 := hK₀ K₀ le_rfl
      rw [Real.dist_eq] at h3 ⊢
      have h4 : |negCycleInfVal x (syrValSum x K₀) - ∑' j : ℕ, syrTerm x j| =
          (∑' j : ℕ, syrTerm x j) - negCycleInfVal x (syrValSum x K₀) := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hle_lim _))]; ring
      have h5 : |negCycleInfVal x L - ∑' j : ℕ, syrTerm x j| =
          (∑' j : ℕ, syrTerm x j) - negCycleInfVal x L := by
        rw [abs_of_nonpos (sub_nonpos.mpr h2)]; ring
      linarith
    exact ⟨htend, hle_lim⟩
  -- Helper: if x is odd and NOT divergent, negCycleInfVal x L → +∞
  have hinf_bdd : ∀ x : ℕ, x % 2 = 1 → ¬ IsDivergentOrbit x →
      ∀ B : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, B < negCycleInfVal x L := by
    intro x hx hndiv B
    unfold IsDivergentOrbit at hndiv
    push Not at hndiv
    obtain ⟨M, hM⟩ := hndiv
    have hx_pos : 0 < x := by omega
    have hM_ge_x : x ≤ M := by simpa [Collatz.iter] using hM 0
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hterm_ge : ∀ j : ℕ, (x : ℝ) / (3 * (M : ℝ)) ≤ syrTerm x j := by
      intro j
      have hsp := syr_scaled_product_eq_sum hx j
      have hxj_le : syrOdd x j ≤ M := by rw [hsp.1]; exact hM _
      have hxj_pos : (0 : ℝ) < (syrOdd x j : ℝ) := by
        have haff := (syracuse_affine_identity hx j).1
        have hpos : 0 < syrOdd x j := by
          by_contra h0; have hz : syrOdd x j = 0 := by omega
          have : 3 ^ j * x + syrCarry x j = 0 := by simpa [syrOdd, hz] using haff.symm
          have : 0 < 3 ^ j * x := by positivity
          omega
        exact_mod_cast hpos
      have hid : syrTerm x j = syrScaled x j / (3 * (syrOdd x j : ℝ)) := by
        unfold syrTerm syrScaled; rw [pow_succ]; field_simp [hxj_pos.ne']
      rw [hid]
      have h1 : (x : ℝ) / (3 * (M : ℝ)) ≤ (x : ℝ) / (3 * (syrOdd x j : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hxj_le) (by norm_num))
      have h2 : (x : ℝ) / (3 * (syrOdd x j : ℝ)) ≤ syrScaled x j / (3 * (syrOdd x j : ℝ)) :=
        div_le_div_of_nonneg_right hsp.2.2.2.2.2 (by positivity)
      exact le_trans h1 h2
    have hc_pos : (0 : ℝ) < (x : ℝ) / (3 * (M : ℝ)) := by positivity
    obtain ⟨K, hK⟩ := exists_nat_gt (B / ((x : ℝ) / (3 * (M : ℝ))))
    refine ⟨syrValSum x K, fun L hL => ?_⟩
    have hps_ge : (K : ℝ) * ((x : ℝ) / (3 * (M : ℝ))) ≤ syrPartialSum x K := by
      calc (K : ℝ) * ((x : ℝ) / (3 * (M : ℝ)))
          = ∑ _j ∈ Finset.range K, (x : ℝ) / (3 * (M : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range K, syrTerm x j := Finset.sum_le_sum fun j _ => hterm_ge j
    have hI_K : syrPartialSum x K ≤ negCycleInfVal x (syrValSum x K) := by
      rw [((negCycle_exact_infimum x (syrValSum x K)).2.2 hx K).2.2]
      have : (0 : ℝ) ≤ syrTerm x K := by unfold syrTerm; positivity
      linarith
    have hB_lt : B < (K : ℝ) * ((x : ℝ) / (3 * (M : ℝ))) := (div_lt_iff₀ hc_pos).mp hK
    exact lt_of_lt_of_le hB_lt (le_trans hps_ge (le_trans hI_K (negCycleInfVal_mono x hL)))
  -- Part 1: per-orbit equivalences
  have hpart1 : ∀ x : ℕ, x % 2 = 1 →
      (IsDivergentOrbit x ↔
        ∃ B : ℝ, ∀ L : ℕ, ∃ w : List Bool,
          IsExpandingCycle w ∧ negCycleCong x L w ∧ negCycleAbs w ≤ B) ∧
      (¬ IsDivergentOrbit x ↔
        ∀ B : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ w : List Bool,
          IsExpandingCycle w → negCycleCong x L w → B < negCycleAbs w) := by
    intro x hx
    have hfwd : IsDivergentOrbit x →
        ∃ B : ℝ, ∀ L : ℕ, ∃ w : List Bool,
          IsExpandingCycle w ∧ negCycleCong x L w ∧ negCycleAbs w ≤ B := by
      intro hdiv
      have hle := (hlim_div x hx hdiv).2
      refine ⟨(∑' j : ℕ, syrTerm x j) + 1, fun L => ?_⟩
      obtain ⟨M, hM⟩ := (negCycle_exact_infimum x L).2.1 1 (by norm_num)
      exact ⟨shortcutParityList x L ++ List.replicate M true, hM.1, hM.2.1, by linarith [hle L, hM.2.2]⟩
    have hrev : ¬ IsDivergentOrbit x →
        ∀ B : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ w : List Bool,
          IsExpandingCycle w → negCycleCong x L w → B < negCycleAbs w := by
      intro hndiv B
      obtain ⟨L₀, hL₀⟩ := hinf_bdd x hx hndiv B
      refine ⟨L₀, fun L hL w hw hc => lt_of_lt_of_le (hL₀ L hL) ((negCycle_exact_infimum x L).1 w hw hc)⟩
    constructor
    · refine ⟨hfwd, fun ⟨B, hB⟩ => ?_⟩
      by_contra hndiv
      obtain ⟨L₀, hL₀⟩ := hrev hndiv B
      obtain ⟨w, hw, hc, hle⟩ := hB L₀
      linarith [hL₀ L₀ le_rfl w hw hc]
    · refine ⟨hrev, fun hall hdiv => ?_⟩
      obtain ⟨B, hB⟩ := hfwd hdiv
      obtain ⟨L₀, hL₀⟩ := hall B
      obtain ⟨w, hw, hc, hle⟩ := hB L₀
      linarith [hL₀ L₀ le_rfl w hw hc]
  -- Part 2: global equivalence
  have hpart2 : (∀ n : ℕ, 0 < n → ¬ IsDivergentOrbit n) ↔
      (∀ x : ℕ, x % 2 = 1 → ∀ B : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ w : List Bool,
        IsExpandingCycle w → negCycleCong x L w → B < negCycleAbs w) := by
    constructor
    · intro hno x hx
      exact (hpart1 x hx).2.mp (hno x (by omega))
    · intro hesc n hn
      obtain ⟨x, hx, hiff⟩ := isDivergentOrbit_iff_odd_part hn
      exact mt hiff.mp ((hpart1 x hx).2.mpr (hesc x hx))
  -- Part 3: limit identity
  have hpart3 : ∀ x : ℕ, x % 2 = 1 → IsDivergentOrbit x →
      Tendsto (negCycleInfVal x) atTop (nhds (∑' j : ℕ, syrTerm x j)) ∧
      (x : ℝ) + ∑' j : ℕ, syrTerm x j = syrCInfty x := by
    intro x hx hdiv
    exact ⟨(hlim_div x hx hdiv).1, rfl⟩
  -- Part 4: dyadic coalescence lattice
  have hpart4 : ∀ x y a b : ℕ, x % 2 = 1 → y % 2 = 1 → IsDivergentOrbit x → IsDivergentOrbit y →
      syrOdd x a = syrOdd y b →
      (3 : ℝ) ^ a * (2 : ℝ) ^ syrValSum y b * syrCInfty x =
        (3 : ℝ) ^ b * (2 : ℝ) ^ syrValSum x a * syrCInfty y := by
    intro x y a b hx hy hdx hdy hcoal
    have hadd_iter : ∀ u v w, syrOdd w (u + v) = syrOdd (syrOdd w u) v := by
      intro u; induction u with
      | zero => intro v w; simp [syrOdd, syrCIter]
      | succ u ihu => intro v w; rw [Nat.succ_add]; exact ihu v (syrC 3 w)
    have hadd_sum : ∀ u v w, syrValSum w (u + v) = syrValSum w u + syrValSum (syrOdd w u) v := by
      intro u; induction u with
      | zero => intro v w; simp [syrValSum, syrCValSum, syrOdd, syrCIter]
      | succ u ihu =>
        intro v w; rw [Nat.succ_add]
        have hstep := ihu v (syrC 3 w)
        change syrCVal 3 w + syrCValSum 3 (syrC 3 w) (u + v) =
          (syrCVal 3 w + syrCValSum 3 (syrC 3 w) u) + syrCValSum 3 (syrCIter 3 u (syrC 3 w)) v
        change syrCValSum 3 (syrC 3 w) (u + v) =
          syrCValSum 3 (syrC 3 w) u + syrCValSum 3 (syrCIter 3 u (syrC 3 w)) v at hstep
        omega
    have hscaled_shift : ∀ w u m,
        syrScaled w (u + m) = ((2 : ℝ) ^ syrValSum w u / (3 : ℝ) ^ u) * syrScaled (syrOdd w u) m := by
      intro w u m
      unfold syrScaled
      rw [hadd_iter, hadd_sum, pow_add, pow_add]
      ring
    have htx : Tendsto (fun m => syrScaled x (a + m)) atTop (nhds (syrCInfty x)) := by
      have h := (divergent_summable_syrTerm hx hdx).2.1.comp (tendsto_add_atTop_nat a)
      simpa [Function.comp_def, add_comm] using h
    have hty : Tendsto (fun m => syrScaled y (b + m)) atTop (nhds (syrCInfty y)) := by
      have h := (divergent_summable_syrTerm hy hdy).2.1.comp (tendsto_add_atTop_nat b)
      simpa [Function.comp_def, add_comm] using h
    have hrel : ∀ m : ℕ,
        (3 : ℝ) ^ a * (2 : ℝ) ^ syrValSum y b * syrScaled x (a + m) =
        (3 : ℝ) ^ b * (2 : ℝ) ^ syrValSum x a * syrScaled y (b + m) := by
      intro m
      rw [hscaled_shift x a m, hscaled_shift y b m, hcoal]
      have h3a : (3 : ℝ) ^ a ≠ 0 := by positivity
      have h3b : (3 : ℝ) ^ b ≠ 0 := by positivity
      field_simp [h3a, h3b]
    have ht1 : Tendsto (fun m => (3 : ℝ) ^ a * (2 : ℝ) ^ syrValSum y b * syrScaled x (a + m))
        atTop (nhds ((3 : ℝ) ^ a * (2 : ℝ) ^ syrValSum y b * syrCInfty x)) :=
      htx.const_mul _
    have ht2 : Tendsto (fun m => (3 : ℝ) ^ b * (2 : ℝ) ^ syrValSum x a * syrScaled y (b + m))
        atTop (nhds ((3 : ℝ) ^ b * (2 : ℝ) ^ syrValSum x a * syrCInfty y)) :=
      hty.const_mul _
    have ht2' : Tendsto (fun m => (3 : ℝ) ^ a * (2 : ℝ) ^ syrValSum y b * syrScaled x (a + m))
        atTop (nhds ((3 : ℝ) ^ b * (2 : ℝ) ^ syrValSum x a * syrCInfty y)) := by
      simpa only [hrel] using ht2
    exact tendsto_nhds_unique ht1 ht2'
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-! ### Part 3C: Exact Bernstein–Ridout–Subspace Product Lower-Bound Barrier -/

/-- Exact `p`-adic absolute value on `ℤ`: `|0|_p = 0` and `|z|_p = p^{-v_p(|z|)}` for `z ≠ 0`. -/
noncomputable def padicNormInt (p : ℕ) (z : ℤ) : ℝ :=
  if z = 0 then 0 else ((p : ℝ) ^ (z.natAbs.factorization p))⁻¹

private lemma padicNormInt_nonneg (p : ℕ) (z : ℤ) : 0 ≤ padicNormInt p z := by
  unfold padicNormInt; split_ifs <;> positivity

private lemma padicNormInt_pos {p : ℕ} (hp : Nat.Prime p) {z : ℤ} (hz : z ≠ 0) :
    0 < padicNormInt p z := by
  unfold padicNormInt; simp only [hz, ↓reduceIte]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  positivity

private lemma padicNormInt_le_one {p : ℕ} (hp : Nat.Prime p) (z : ℤ) :
    padicNormInt p z ≤ 1 := by
  unfold padicNormInt
  split_ifs
  · norm_num
  · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hp1)

private lemma padicNormInt_mul {p : ℕ} (_hp : Nat.Prime p) (z₁ z₂ : ℤ) :
    padicNormInt p (z₁ * z₂) = padicNormInt p z₁ * padicNormInt p z₂ := by
  by_cases h1 : z₁ = 0
  · simp [padicNormInt, h1]
  · by_cases h2 : z₂ = 0
    · simp [padicNormInt, h2]
    · have h12 : z₁ * z₂ ≠ 0 := mul_ne_zero h1 h2
      have ha1 : z₁.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h1
      have ha2 : z₂.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h2
      unfold padicNormInt
      simp only [h1, h2, h12, ↓reduceIte, Int.natAbs_mul]
      rw [Nat.factorization_mul ha1 ha2, Finsupp.add_apply, pow_add, mul_inv]

private lemma padicNormInt_eq_of_factor {p : ℕ} (hp : Nat.Prime p) {z u : ℤ} {e : ℕ}
    (hu : ¬ (p ∣ u.natAbs)) (h : z = (p : ℤ) ^ e * u) :
    padicNormInt p z = ((p : ℝ) ^ e)⁻¹ := by
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, Int.natAbs_zero] at hu; exact hu (dvd_zero p)
  have hz_ne : z ≠ 0 := by
    rw [h]; exact mul_ne_zero (pow_ne_zero e (by exact_mod_cast hp.ne_zero)) hu_ne
  have hna : z.natAbs = p ^ e * u.natAbs := by
    have := congrArg Int.natAbs h
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hfac : z.natAbs.factorization p = e := by
    rw [hna, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (Int.natAbs_ne_zero.mpr hu_ne),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self,
      smul_eq_mul, mul_one, Nat.factorization_eq_zero_of_not_dvd hu, add_zero]
  unfold padicNormInt
  simp only [hz_ne, ↓reduceIte, hfac]

private lemma padicNormInt_add_eq_left_of_lt {p : ℕ} (hp : Nat.Prime p) {x y : ℤ}
    (hlt : padicNormInt p y < padicNormInt p x) :
    padicNormInt p (x + y) = padicNormInt p x := by
  have hx_ne : x ≠ 0 := by
    intro h0; rw [h0] at hlt
    have hnn := padicNormInt_nonneg p y
    have hz : padicNormInt p 0 = 0 := by simp [padicNormInt]
    rw [hz] at hlt; linarith
  by_cases hy : y = 0
  · simp [hy]
  · set vx := x.natAbs.factorization p
    set vy := y.natAbs.factorization p
    have hlt_exp : vx < vy := by
      unfold padicNormInt at hlt
      simp only [hx_ne, hy, ↓reduceIte] at hlt
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have hpow_lt : (p : ℝ) ^ vx < (p : ℝ) ^ vy := by
        exact (inv_lt_inv₀ (by positivity) (by positivity)).mp hlt
      by_contra hge
      have : (p : ℝ) ^ vy ≤ (p : ℝ) ^ vx := pow_le_pow_right₀ hp1.le (by omega)
      linarith
    have hpx : (p : ℤ) ^ vx ∣ x := by
      have : p ^ vx ∣ x.natAbs := Nat.ordProj_dvd x.natAbs p
      exact Int.natCast_dvd.mpr this
    have hpy : (p : ℤ) ^ (vx + 1) ∣ y := by
      have : p ^ (vx + 1) ∣ y.natAbs :=
        (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hy)).mpr (by omega)
      exact Int.natCast_dvd.mpr this
    obtain ⟨ux, hux⟩ := hpx
    obtain ⟨uy, huy⟩ := hpy
    have hux_ndvd : ¬ (p ∣ ux.natAbs) := by
      intro hd
      have h1 : p ^ (vx + 1) ∣ x.natAbs := by
        obtain ⟨q, hq⟩ := hd
        refine ⟨q, ?_⟩
        have hna := congrArg Int.natAbs hux
        simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hna
        rw [hna, hq, pow_succ]; ring
      have hle : vx + 1 ≤ vx := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx_ne)).mp h1
      omega
    have hsum_eq : x + y = (p : ℤ) ^ vx * (ux + (p : ℤ) * uy) := by
      rw [hux, huy, pow_succ]; ring
    have hsum_ndvd : ¬ (p ∣ (ux + (p : ℤ) * uy).natAbs) := by
      intro hd
      have hdZ : (p : ℤ) ∣ ux + (p : ℤ) * uy := Int.natCast_dvd.mpr hd
      have huxZ : (p : ℤ) ∣ ux := (dvd_add_left (dvd_mul_right (p : ℤ) uy)).mp hdZ
      exact hux_ndvd (Int.natCast_dvd.mp huxZ)
    rw [padicNormInt_eq_of_factor hp hsum_ndvd hsum_eq, padicNormInt_eq_of_factor hp hux_ndvd hux]

/-- Generic `p`-adic 2-form product lower bound for any linearly independent integer forms
`L_1(u, v) = α u + β v`, `L_2(u, v) = γ u + δ v` along a sequence `(u_K, v_K)` where
`|u_K|_p = 1` and `|w_K|_p → 0` with `w_K = r * u_K + v_K`. -/
private lemma padic_pair_product_lower_bound {p : ℕ} (hp : Nat.Prime p)
    (u v : ℕ → ℤ) (r : ℤ)
    (hu_unit : ∀ K, 1 ≤ K → padicNormInt p (u K) = 1)
    (hw_tend : Tendsto (fun K => padicNormInt p (r * u K + v K)) atTop (nhds 0))
    (α β γ δ : ℤ) (hdet : α * δ - β * γ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀,
      c * padicNormInt p (r * u K + v K) ≤
        padicNormInt p (α * u K + β * v K) * padicNormInt p (γ * u K + δ * v K) := by
  set α' : ℤ := α - β * r
  set γ' : ℤ := γ - δ * r
  have hdet' : α' * δ - β * γ' ≠ 0 := by
    have : α' * δ - β * γ' = α * δ - β * γ := by dsimp only [α', γ']; ring
    rwa [this]
  have hrew1 : ∀ K, α * u K + β * v K = α' * u K + β * (r * u K + v K) := by
    intro K; dsimp only [α']; ring
  have hrew2 : ∀ K, γ * u K + δ * v K = γ' * u K + δ * (r * u K + v K) := by
    intro K; dsimp only [γ']; ring
  have h_nonzero_term : ∀ (a b : ℤ), a ≠ 0 →
      ∃ K₁ : ℕ, ∀ K ≥ K₁, padicNormInt p (a * u K + b * (r * u K + v K)) = padicNormInt p a := by
    intro a b ha
    have ha_pos : 0 < padicNormInt p a := padicNormInt_pos hp ha
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hw_tend (padicNormInt p a) ha_pos
    refine ⟨max K₁ 1, fun K hK => ?_⟩
    have hK1 : K₁ ≤ K := le_trans (le_max_left _ _) hK
    have hKge1 : 1 ≤ K := le_trans (le_max_right _ _) hK
    have hw_lt : padicNormInt p (r * u K + v K) < padicNormInt p a := by
      have h := hK₁ K hK1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (padicNormInt_nonneg p _)] at h
      exact h
    have h1 : padicNormInt p (a * u K) = padicNormInt p a := by
      rw [padicNormInt_mul hp, hu_unit K hKge1, mul_one]
    have h2 : padicNormInt p (b * (r * u K + v K)) < padicNormInt p (a * u K) := by
      rw [padicNormInt_mul hp, h1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (padicNormInt_nonneg p _) (padicNormInt_le_one hp b)) hw_lt
    rw [padicNormInt_add_eq_left_of_lt hp h2, h1]
  by_cases hα' : α' = 0
  · have hβ : β ≠ 0 := by intro h0; apply hdet'; rw [hα', h0]; ring
    have hγ' : γ' ≠ 0 := by intro h0; apply hdet'; rw [hα', h0]; ring
    obtain ⟨K₁, hK₁⟩ := h_nonzero_term γ' δ hγ'
    refine ⟨padicNormInt p β * padicNormInt p γ',
      mul_pos (padicNormInt_pos hp hβ) (padicNormInt_pos hp hγ'), K₁, fun K hK => ?_⟩
    rw [hrew1 K, hrew2 K, hα', zero_mul, zero_add, padicNormInt_mul hp, hK₁ K hK]
    ring_nf; exact le_rfl
  · by_cases hγ' : γ' = 0
    · have hδ : δ ≠ 0 := by intro h0; apply hdet'; rw [hγ', h0]; ring
      obtain ⟨K₁, hK₁⟩ := h_nonzero_term α' β hα'
      refine ⟨padicNormInt p α' * padicNormInt p δ,
        mul_pos (padicNormInt_pos hp hα') (padicNormInt_pos hp hδ), K₁, fun K hK => ?_⟩
      rw [hrew1 K, hrew2 K, hγ', zero_mul, zero_add, padicNormInt_mul hp, hK₁ K hK]
      ring_nf; exact le_rfl
    · obtain ⟨K₁, hK₁⟩ := h_nonzero_term α' β hα'
      obtain ⟨K₂, hK₂⟩ := h_nonzero_term γ' δ hγ'
      refine ⟨padicNormInt p α' * padicNormInt p γ',
        mul_pos (padicNormInt_pos hp hα') (padicNormInt_pos hp hγ'), max K₁ K₂, fun K hK => ?_⟩
      rw [hrew1 K, hrew2 K, hK₁ K (le_trans (le_max_left _ _) hK), hK₂ K (le_trans (le_max_right _ _) hK)]
      exact mul_le_of_le_one_right
        (mul_nonneg (padicNormInt_nonneg p _) (padicNormInt_nonneg p _)) (padicNormInt_le_one hp _)

/-- **Pillar 3C Flagship (`bernstein_ridout_product_lower_bound_barrier`):**
1. **Exact truncation identities & canonical 6-form product lower bound `≥ 1`:**
   For EVERY divergent odd `x` (`IsDivergentOrbit x`), setting `B = ∑' j, syrTerm x j`,
   `q K = (3 : ℤ) ^ K`, `A K = (syrCarry x K : ℤ)`, for EVERY `K ≥ 1`:
   - `q K * x + A K = 2^{S_K} * x_K` and `¬ (3 ∣ syrCarry x K)`,
   - `padicNormInt 2 (q K) = 1`, `padicNormInt 2 (q K * x + A K) = ((2 : ℝ) ^ S_K)⁻¹`,
   - `padicNormInt 3 (q K) = ((3 : ℝ) ^ K)⁻¹`, `padicNormInt 3 (A K) = 1`,
   - Exact canonical 6-form product across `{∞, 2, 3}`:
     `|(q K : ℝ)| * |B * (q K : ℝ) - (A K : ℝ)| * padicNormInt 2 (q K) * padicNormInt 2 ((x : ℤ) * q K + A K) * padicNormInt 3 (q K) * padicNormInt 3 (A K) ≥ 1`.
2. **General linearly independent 6-form Subspace-Theorem barrier:**
   For EVERY divergent odd `x` and EVERY choice of linearly independent linear forms
   `(L_{∞,1}, L_{∞,2})` over `ℝ` (`α0 δ0 - β0 γ0 ≠ 0`), `(L_{2,1}, L_{2,2})` over `ℤ` (`α2 δ2 - β2 γ2 ≠ 0`),
   and `(L_{3,1}, L_{3,2})` over `ℤ` (`α3 δ3 - β3 γ3 ≠ 0`), there exist `c > 0` and `K₀` such that
   for ALL `K ≥ K₀`, the 6-form product at `(q K, A K)` is `≥ c > 0` — hence for EVERY `ε > 0`,
   the Subspace-Theorem power-saving inequality `< (max (q K) (A K) : ℝ) ^ (-ε)` FAILS for all
   sufficiently large `K`!
3. **`5x + 1` companion geometric barrier (`≥ 1 / 3`):**
   For ANY positive valuation sequence `a` (`∀ i, 1 ≤ a i`) with summable `2^{S_j} / 5^{j+1}`,
   the corresponding Bernstein truncation tail satisfies
   `(B5 - A5_K / 5^K) * 5^K / 2^{S_K} ≥ 1 / 3` for EVERY `K : ℕ`. -/
theorem bernstein_ridout_product_lower_bound_barrier :
    (∀ x : ℕ, x % 2 = 1 → IsDivergentOrbit x →
      let B : ℝ := ∑' j : ℕ, syrTerm x j
      let q : ℕ → ℤ := fun K => (3 : ℤ) ^ K
      let A : ℕ → ℤ := fun K => (syrCarry x K : ℤ)
      ∀ K : ℕ, 1 ≤ K →
        (q K * (x : ℤ) + A K = (2 : ℤ) ^ syrValSum x K * (syrOdd x K : ℤ)) ∧
        ¬ (3 ∣ syrCarry x K) ∧
        padicNormInt 2 (q K) = 1 ∧
        padicNormInt 2 ((x : ℤ) * q K + A K) = ((2 : ℝ) ^ syrValSum x K)⁻¹ ∧
        padicNormInt 3 (q K) = ((3 : ℝ) ^ K)⁻¹ ∧
        padicNormInt 3 (A K) = 1 ∧
        1 ≤ |(q K : ℝ)| * |B * (q K : ℝ) - (A K : ℝ)| *
              padicNormInt 2 (q K) * padicNormInt 2 ((x : ℤ) * q K + A K) *
              padicNormInt 3 (q K) * padicNormInt 3 (A K)) ∧
    (∀ x : ℕ, x % 2 = 1 → IsDivergentOrbit x →
      let q : ℕ → ℤ := fun K => (3 : ℤ) ^ K
      let A : ℕ → ℤ := fun K => (syrCarry x K : ℤ)
      ∀ (α0 β0 γ0 δ0 : ℝ), α0 * δ0 - β0 * γ0 ≠ 0 →
      ∀ (α2 β2 γ2 δ2 : ℤ), α2 * δ2 - β2 * γ2 ≠ 0 →
      ∀ (α3 β3 γ3 δ3 : ℤ), α3 * δ3 - β3 * γ3 ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ,
        (∀ K ≥ K₀,
          c ≤ |α0 * (q K : ℝ) + β0 * (A K : ℝ)| * |γ0 * (q K : ℝ) + δ0 * (A K : ℝ)| *
              padicNormInt 2 (α2 * q K + β2 * A K) * padicNormInt 2 (γ2 * q K + δ2 * A K) *
              padicNormInt 3 (α3 * q K + β3 * A K) * padicNormInt 3 (γ3 * q K + δ3 * A K)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁,
          ((max (3 ^ K) (syrCarry x K) : ℕ) : ℝ) ^ (-ε) ≤
            |α0 * (q K : ℝ) + β0 * (A K : ℝ)| * |γ0 * (q K : ℝ) + δ0 * (A K : ℝ)| *
            padicNormInt 2 (α2 * q K + β2 * A K) * padicNormInt 2 (γ2 * q K + δ2 * A K) *
            padicNormInt 3 (α3 * q K + β3 * A K) * padicNormInt 3 (γ3 * q K + δ3 * A K))) ∧
    (∀ a : ℕ → ℕ, (∀ i, 1 ≤ a i) →
      Summable (fun j : ℕ => (2 : ℝ) ^ valSum a j / (5 : ℝ) ^ (j + 1)) →
      ∀ K : ℕ,
        (1 / 3 : ℝ) ≤
          ((∑' j : ℕ, (2 : ℝ) ^ valSum a j / (5 : ℝ) ^ (j + 1)) -
            (∑ j ∈ Finset.range K, (2 : ℝ) ^ valSum a j / (5 : ℝ) ^ (j + 1))) *
            (5 : ℝ) ^ K / (2 : ℝ) ^ valSum a K) := by
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  -- Core helper for Part 1 (reused in Part 2)
  have hpart1 : ∀ x : ℕ, x % 2 = 1 → IsDivergentOrbit x →
      let B : ℝ := ∑' j : ℕ, syrTerm x j
      let q : ℕ → ℤ := fun K => (3 : ℤ) ^ K
      let A : ℕ → ℤ := fun K => (syrCarry x K : ℤ)
      ∀ K : ℕ, 1 ≤ K →
        (q K * (x : ℤ) + A K = (2 : ℤ) ^ syrValSum x K * (syrOdd x K : ℤ)) ∧
        ¬ (3 ∣ syrCarry x K) ∧
        padicNormInt 2 (q K) = 1 ∧
        padicNormInt 2 ((x : ℤ) * q K + A K) = ((2 : ℝ) ^ syrValSum x K)⁻¹ ∧
        padicNormInt 3 (q K) = ((3 : ℝ) ^ K)⁻¹ ∧
        padicNormInt 3 (A K) = 1 ∧
        1 ≤ |(q K : ℝ)| * |B * (q K : ℝ) - (A K : ℝ)| *
              padicNormInt 2 (q K) * padicNormInt 2 ((x : ℤ) * q K + A K) *
              padicNormInt 3 (q K) * padicNormInt 3 (A K) := by
    intro x hx hdiv B q A K hK
    have haff : q K * (x : ℤ) + A K = (2 : ℤ) ^ syrValSum x K * (syrOdd x K : ℤ) := by
      have h := (syracuse_affine_identity hx K).1
      dsimp only [q, A, syrOdd]
      exact_mod_cast h.symm
    have hndvd3 : ¬ (3 ∣ syrCarry x K) := by
      obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
      rw [syrCarry]
      intro hd
      have h2dvd : 3 ∣ 2 ^ syrValSum x k := (Nat.dvd_add_right (dvd_mul_right 3 _)).mp hd
      have h32 : 3 ∣ 2 := hp3.dvd_of_dvd_pow h2dvd
      omega
    have hq_2 : padicNormInt 2 (q K) = 1 := by
      have hndvd2 : ¬ (2 ∣ (q K).natAbs) := by
        have hna : (q K).natAbs = 3 ^ K := by
          dsimp only [q]; rw [Int.natAbs_pow]; rfl
        rw [hna]
        intro hd; have := hp2.dvd_of_dvd_pow hd; omega
      simpa using padicNormInt_eq_of_factor hp2 (e := 0) hndvd2 (by simp)
    have hxk_odd : ¬ (2 ∣ (syrOdd x K : ℤ).natAbs) := by
      have hodd : syrOdd x K % 2 = 1 := syrOdd_odd_38b hx K
      rw [Int.natAbs_natCast]; omega
    have hqxA_2 : padicNormInt 2 ((x : ℤ) * q K + A K) = ((2 : ℝ) ^ syrValSum x K)⁻¹ := by
      have hrew : (x : ℤ) * q K + A K = (2 : ℤ) ^ syrValSum x K * (syrOdd x K : ℤ) := by linarith [haff]
      exact padicNormInt_eq_of_factor hp2 hxk_odd hrew
    have hq_3 : padicNormInt 3 (q K) = ((3 : ℝ) ^ K)⁻¹ := by
      exact padicNormInt_eq_of_factor hp3 (u := 1) (by decide) (by dsimp only [q]; ring)
    have hA_3 : padicNormInt 3 (A K) = 1 := by
      have hna : ¬ (3 ∣ (A K).natAbs) := by dsimp only [A]; rw [Int.natAbs_natCast]; exact hndvd3
      simpa using padicNormInt_eq_of_factor hp3 (e := 0) hna (by simp)
    -- Tail lower bound: (B - A K / 3^K) * 3^K / 2^{S_K} ≥ ∑' i, 2^i / 3^{i+1} = 1
    have hsum := (divergent_summable_syrTerm hx hdiv).1
    have htail_eq : B - (A K : ℝ) / (3 : ℝ) ^ K = ∑' i : ℕ, syrTerm x (K + i) := by
      have hps : (A K : ℝ) / (3 : ℝ) ^ K = ∑ j ∈ Finset.range K, syrTerm x j := by
        have h := syr_scaled_product_eq_sum hx K
        dsimp only [A]; push_cast
        unfold syrPartialSum at h
        linarith [h.2.2.1, h.2.2.2.1]
      dsimp only [B]; rw [hps]
      have hsp := hsum.sum_add_tsum_nat_add K
      have hcomm : (∑' i : ℕ, syrTerm x (K + i)) = ∑' i : ℕ, syrTerm x (i + K) := by
        congr 1; funext i; rw [add_comm]
      rw [hcomm]; linarith
    have hgeom_sum : Summable (fun i : ℕ => (2 : ℝ) ^ i / (3 : ℝ) ^ (i + 1)) := by
      have hrew : (fun i : ℕ => (2 : ℝ) ^ i / (3 : ℝ) ^ (i + 1)) =
          fun i => (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ i := by
        funext i; rw [pow_succ', div_pow]; ring
      rw [hrew]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 3)
    have hgeom_val : (∑' i : ℕ, (2 : ℝ) ^ i / (3 : ℝ) ^ (i + 1)) = 1 := by
      have hrew : (fun i : ℕ => (2 : ℝ) ^ i / (3 : ℝ) ^ (i + 1)) =
          fun i => (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ i := by
        funext i; rw [pow_succ', div_pow]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hS_step : ∀ i : ℕ, syrValSum x K + i ≤ syrValSum x (K + i) := by
      intro i
      induction i with
      | zero => simp
      | succ i ihi =>
        have hadd : ∀ c a b y, syrCValSum c y (a + b) = syrCValSum c y a + syrCValSum c (syrCIter c a y) b := by
          intro c a; induction a with
          | zero => intro b y; simp [syrCValSum, syrCIter]
          | succ a iha =>
            intro b y; rw [Nat.succ_add]
            change syrCVal c y + syrCValSum c (syrC c y) (a + b) =
              (syrCVal c y + syrCValSum c (syrC c y) a) + syrCValSum c (syrCIter c a (syrC c y)) b
            rw [iha b (syrC c y)]; omega
        have hsucc : syrValSum x (K + (i + 1)) = syrValSum x (K + i) + syrVal (syrOdd x (K + i)) := by
          rw [show K + (i + 1) = (K + i) + 1 by omega]
          simpa [syrValSum, syrCValSum, syrVal, syrOdd] using hadd 3 (K + i) 1 x
        have hv1 : 1 ≤ syrVal (syrOdd x (K + i)) := by
          have := (syracuse_affine_identity (syrOdd_odd_38b hx (K + i)) 1).2.1
          simpa [syrValSum, syrCValSum, syrVal] using this
        omega
    have htail_ge : (2 : ℝ) ^ syrValSum x K / (3 : ℝ) ^ K ≤ B - (A K : ℝ) / (3 : ℝ) ^ K := by
      rw [htail_eq]
      have hfactor : (2 : ℝ) ^ syrValSum x K / (3 : ℝ) ^ K =
          ∑' i : ℕ, ((2 : ℝ) ^ syrValSum x K / (3 : ℝ) ^ K) * ((2 : ℝ) ^ i / (3 : ℝ) ^ (i + 1)) := by
        rw [tsum_mul_left, hgeom_val, mul_one]
      rw [hfactor]
      apply Summable.tsum_le_tsum _ (hgeom_sum.mul_left _) (hsum.comp_injective (add_right_injective K))
      intro i
      unfold syrTerm
      have h2le : (2 : ℝ) ^ (syrValSum x K + i) ≤ (2 : ℝ) ^ syrValSum x (K + i) :=
        pow_le_pow_right₀ (by norm_num) (hS_step i)
      have hrew : (2 : ℝ) ^ syrValSum x K / (3 : ℝ) ^ K * ((2 : ℝ) ^ i / (3 : ℝ) ^ (i + 1)) =
          (2 : ℝ) ^ (syrValSum x K + i) / (3 : ℝ) ^ (K + i + 1) := by
        rw [pow_add, show K + i + 1 = K + (i + 1) by omega, pow_add]; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right h2le (by positivity)
    have hprod_ge : 1 ≤ |(q K : ℝ)| * |B * (q K : ℝ) - (A K : ℝ)| *
        padicNormInt 2 (q K) * padicNormInt 2 ((x : ℤ) * q K + A K) *
        padicNormInt 3 (q K) * padicNormInt 3 (A K) := by
      rw [hq_2, hqxA_2, hq_3, hA_3]
      have hqR : (q K : ℝ) = (3 : ℝ) ^ K := by dsimp only [q]; push_cast; rfl
      have hdiff_nn : 0 ≤ B * (q K : ℝ) - (A K : ℝ) := by
        rw [hqR]
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
        have h1 : (0 : ℝ) ≤ B - (A K : ℝ) / (3 : ℝ) ^ K := le_trans (by positivity) htail_ge
        have h2 := mul_nonneg h1 h3pos.le
        field_simp [h3pos.ne'] at h2
        linarith
      rw [abs_of_nonneg (by rw [hqR]; positivity : (0 : ℝ) ≤ (q K : ℝ)), abs_of_nonneg hdiff_nn, hqR]
      have h3ne : (3 : ℝ) ^ K ≠ 0 := by positivity
      have h2ne : (2 : ℝ) ^ syrValSum x K ≠ 0 := by positivity
      have hsim : (3 : ℝ) ^ K * (B * (3 : ℝ) ^ K - (A K : ℝ)) * 1 * ((2 : ℝ) ^ syrValSum x K)⁻¹ *
          ((3 : ℝ) ^ K)⁻¹ * 1 =
          (B - (A K : ℝ) / (3 : ℝ) ^ K) * ((3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum x K) := by
        field_simp [h3ne, h2ne]
      rw [hsim]
      have hmul := mul_le_mul_of_nonneg_right htail_ge (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum x K)
      have h1eq : (2 : ℝ) ^ syrValSum x K / (3 : ℝ) ^ K * ((3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum x K) = 1 := by
        field_simp [h3ne, h2ne]
      linarith
    exact ⟨haff, hndvd3, hq_2, hqxA_2, hq_3, hA_3, hprod_ge⟩
  -- Part 2: general linearly independent 6-form barrier
  have hpart2 : ∀ x : ℕ, x % 2 = 1 → IsDivergentOrbit x →
      let q : ℕ → ℤ := fun K => (3 : ℤ) ^ K
      let A : ℕ → ℤ := fun K => (syrCarry x K : ℤ)
      ∀ (α0 β0 γ0 δ0 : ℝ), α0 * δ0 - β0 * γ0 ≠ 0 →
      ∀ (α2 β2 γ2 δ2 : ℤ), α2 * δ2 - β2 * γ2 ≠ 0 →
      ∀ (α3 β3 γ3 δ3 : ℤ), α3 * δ3 - β3 * γ3 ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ,
        (∀ K ≥ K₀,
          c ≤ |α0 * (q K : ℝ) + β0 * (A K : ℝ)| * |γ0 * (q K : ℝ) + δ0 * (A K : ℝ)| *
              padicNormInt 2 (α2 * q K + β2 * A K) * padicNormInt 2 (γ2 * q K + δ2 * A K) *
              padicNormInt 3 (α3 * q K + β3 * A K) * padicNormInt 3 (γ3 * q K + δ3 * A K)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁,
          ((max (3 ^ K) (syrCarry x K) : ℕ) : ℝ) ^ (-ε) ≤
            |α0 * (q K : ℝ) + β0 * (A K : ℝ)| * |γ0 * (q K : ℝ) + δ0 * (A K : ℝ)| *
            padicNormInt 2 (α2 * q K + β2 * A K) * padicNormInt 2 (γ2 * q K + δ2 * A K) *
            padicNormInt 3 (α3 * q K + β3 * A K) * padicNormInt 3 (γ3 * q K + δ3 * A K)) := by
    intro x hx hdiv q A α0 β0 γ0 δ0 hdet0 α2 β2 γ2 δ2 hdet2 α3 β3 γ3 δ3 hdet3
    set B : ℝ := ∑' j : ℕ, syrTerm x j
    have hsum := (divergent_summable_syrTerm hx hdiv).1
    have hAq_tend : Tendsto (fun K : ℕ => (A K : ℝ) / (q K : ℝ)) atTop (nhds B) := by
      have hrew : (fun K : ℕ => (A K : ℝ) / (q K : ℝ)) = syrPartialSum x := by
        funext K
        have h := syr_scaled_product_eq_sum hx K
        have hqR : (q K : ℝ) = (3 : ℝ) ^ K := by dsimp only [q]; push_cast; rfl
        rw [hqR]; dsimp only [A]; push_cast; linarith [h.2.2.1, h.2.2.2.1]
      rw [hrew]; exact hsum.hasSum.tendsto_sum_nat
    -- Place ∞ lower bound: c_∞ * |q_K| * |B * q_K - A_K| ≤ |L_{∞,1}| * |L_{∞,2}|
    have hinf_lb : ∃ c0 : ℝ, 0 < c0 ∧ ∃ K0 : ℕ, ∀ K ≥ K0,
        c0 * (|(q K : ℝ)| * |B * (q K : ℝ) - (A K : ℝ)|) ≤
          |α0 * (q K : ℝ) + β0 * (A K : ℝ)| * |γ0 * (q K : ℝ) + δ0 * (A K : ℝ)| := by
      have hform_nz : ∀ (a b : ℝ), a + b * B ≠ 0 →
          ∃ K₁ : ℕ, ∀ K ≥ K₁,
            (|a + b * B| / 2) * |(q K : ℝ)| ≤ |a * (q K : ℝ) + b * (A K : ℝ)| := by
        intro a b hne
        have hpos : 0 < |a + b * B| / 2 := by positivity
        have ht : Tendsto (fun K => a + b * ((A K : ℝ) / (q K : ℝ))) atTop (nhds (a + b * B)) :=
          tendsto_const_nhds.add (hAq_tend.const_mul b)
        obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp ht (|a + b * B| / 2) hpos
        refine ⟨K₁, fun K hK => ?_⟩
        have hq_pos : (0 : ℝ) < (q K : ℝ) := by dsimp only [q]; positivity
        have hrew : a * (q K : ℝ) + b * (A K : ℝ) = (q K : ℝ) * (a + b * ((A K : ℝ) / (q K : ℝ))) := by
          field_simp [hq_pos.ne']
        rw [hrew, abs_mul, abs_of_pos hq_pos]
        have hd := hK₁ K hK
        rw [Real.dist_eq] at hd
        have htri : |a + b * B| - |a + b * ((A K : ℝ) / (q K : ℝ))| ≤
            |(a + b * ((A K : ℝ) / (q K : ℝ))) - (a + b * B)| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
        have hge : |a + b * B| / 2 ≤ |a + b * ((A K : ℝ) / (q K : ℝ))| := by linarith
        nlinarith
      have hnot_both : ¬ (α0 + β0 * B = 0 ∧ γ0 + δ0 * B = 0) := by
        rintro ⟨h1, h2⟩
        apply hdet0
        have : α0 * δ0 - β0 * γ0 = (α0 + β0 * B) * δ0 - (γ0 + δ0 * B) * β0 := by ring
        rw [this, h1, h2]; ring
      by_cases h1 : α0 + β0 * B = 0
      · have hβ : β0 ≠ 0 := by
          intro h0; rw [h0, zero_mul, add_zero] at h1
          apply hdet0; rw [h1, h0]; ring
        have h2 : γ0 + δ0 * B ≠ 0 := fun h2 => hnot_both ⟨h1, h2⟩
        obtain ⟨K₁, hK₁⟩ := hform_nz γ0 δ0 h2
        refine ⟨|β0| * (|γ0 + δ0 * B| / 2), by positivity, K₁, fun K hK => ?_⟩
        have heq1 : α0 * (q K : ℝ) + β0 * (A K : ℝ) = -β0 * (B * (q K : ℝ) - (A K : ℝ)) := by
          have : α0 = -β0 * B := by linarith
          rw [this]; ring
        rw [heq1, abs_mul, abs_neg]
        have h2b := hK₁ K hK
        calc |β0| * (|γ0 + δ0 * B| / 2) * (|(q K : ℝ)| * |B * (q K : ℝ) - (A K : ℝ)|)
            = (|β0| * |B * (q K : ℝ) - (A K : ℝ)|) * ((|γ0 + δ0 * B| / 2) * |(q K : ℝ)|) := by ring
          _ ≤ (|β0| * |B * (q K : ℝ) - (A K : ℝ)|) * |γ0 * (q K : ℝ) + δ0 * (A K : ℝ)| :=
              mul_le_mul_of_nonneg_left h2b (by positivity)
      · by_cases h2 : γ0 + δ0 * B = 0
        · have hδ : δ0 ≠ 0 := by
            intro h0; rw [h0, zero_mul, add_zero] at h2
            apply hdet0; rw [h2, h0]; ring
          obtain ⟨K₁, hK₁⟩ := hform_nz α0 β0 h1
          refine ⟨(|α0 + β0 * B| / 2) * |δ0|, by positivity, K₁, fun K hK => ?_⟩
          have heq2 : γ0 * (q K : ℝ) + δ0 * (A K : ℝ) = -δ0 * (B * (q K : ℝ) - (A K : ℝ)) := by
            have : γ0 = -δ0 * B := by linarith
            rw [this]; ring
          rw [heq2, abs_mul, abs_neg]
          have h1b := hK₁ K hK
          calc (|α0 + β0 * B| / 2) * |δ0| * (|(q K : ℝ)| * |B * (q K : ℝ) - (A K : ℝ)|)
              = ((|α0 + β0 * B| / 2) * |(q K : ℝ)|) * (|δ0| * |B * (q K : ℝ) - (A K : ℝ)|) := by ring
            _ ≤ |α0 * (q K : ℝ) + β0 * (A K : ℝ)| * (|δ0| * |B * (q K : ℝ) - (A K : ℝ)|) :=
                mul_le_mul_of_nonneg_right h1b (by positivity)
        · obtain ⟨K₁, hK₁⟩ := hform_nz α0 β0 h1
          obtain ⟨K₂, hK₂⟩ := hform_nz γ0 δ0 h2
          -- Eventually |B - A K / q K| ≤ 1
          obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp hAq_tend 1 (by norm_num)
          refine ⟨(|α0 + β0 * B| / 2) * (|γ0 + δ0 * B| / 2), by positivity,
            max (max K₁ K₂) K₃, fun K hK => ?_⟩
          have h1b := hK₁ K (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK)
          have h2b := hK₂ K (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK)
          have h3b := hK₃ K (le_trans (le_max_right _ _) hK)
          have hq_pos : (0 : ℝ) < (q K : ℝ) := by dsimp only [q]; positivity
          have hdiff_le : |B * (q K : ℝ) - (A K : ℝ)| ≤ |(q K : ℝ)| := by
            rw [Real.dist_eq, abs_sub_comm] at h3b
            have hrew : B * (q K : ℝ) - (A K : ℝ) = (q K : ℝ) * (B - (A K : ℝ) / (q K : ℝ)) := by
              field_simp [hq_pos.ne']
            rw [hrew, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) h3b.le
          calc (|α0 + β0 * B| / 2) * (|γ0 + δ0 * B| / 2) * (|(q K : ℝ)| * |B * (q K : ℝ) - (A K : ℝ)|)
              ≤ (|α0 + β0 * B| / 2) * (|γ0 + δ0 * B| / 2) * (|(q K : ℝ)| * |(q K : ℝ)|) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)) (by positivity)
            _ = ((|α0 + β0 * B| / 2) * |(q K : ℝ)|) * ((|γ0 + δ0 * B| / 2) * |(q K : ℝ)|) := by ring
            _ ≤ |α0 * (q K : ℝ) + β0 * (A K : ℝ)| * |γ0 * (q K : ℝ) + δ0 * (A K : ℝ)| :=
                mul_le_mul h1b h2b (by positivity) (abs_nonneg _)
    -- Place 2 lower bound via padic_pair_product_lower_bound
    have h2_tend : Tendsto (fun K => padicNormInt 2 ((x : ℤ) * q K + A K)) atTop (nhds 0) := by
      have hgeom : Tendsto (fun K : ℕ => ((1 / 2 : ℝ) ^ K)) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine squeeze_zero_norm' (a := fun K => (1 / 2 : ℝ) ^ K) ?_ hgeom
      refine Filter.eventually_atTop.mpr ⟨1, fun K hK => ?_⟩
      rw [Real.norm_of_nonneg (padicNormInt_nonneg 2 _), (hpart1 x hx hdiv K hK).2.2.2.1]
      have hSK : K ≤ syrValSum x K := (syracuse_affine_identity hx K).2.1
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hSK)
    obtain ⟨c2, hc2, K2, hK2⟩ := padic_pair_product_lower_bound hp2 q A (x : ℤ)
      (fun K hK => (hpart1 x hx hdiv K hK).2.2.1) h2_tend α2 β2 γ2 δ2 hdet2
    -- Place 3 lower bound via padic_pair_product_lower_bound (with u = A, v = q, r = 0!)
    have h3_tend : Tendsto (fun K => padicNormInt 3 (0 * A K + q K)) atTop (nhds 0) := by
      have hgeom : Tendsto (fun K : ℕ => ((1 / 3 : ℝ) ^ K)) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine squeeze_zero_norm' (a := fun K => (1 / 3 : ℝ) ^ K) ?_ hgeom
      refine Filter.eventually_atTop.mpr ⟨1, fun K hK => ?_⟩
      rw [zero_mul, zero_add, Real.norm_of_nonneg (padicNormInt_nonneg 3 _),
        (hpart1 x hx hdiv K hK).2.2.2.2.1, one_div, inv_pow]
    have hdet3_sw : β3 * γ3 - α3 * δ3 ≠ 0 := by intro h; apply hdet3; linarith
    obtain ⟨c3, hc3, K3, hK3⟩ := padic_pair_product_lower_bound hp3 A q 0
      (fun K hK => (hpart1 x hx hdiv K hK).2.2.2.2.2.1) h3_tend β3 α3 δ3 γ3 hdet3_sw
    obtain ⟨c0, hc0, K0, hK0⟩ := hinf_lb
    set c := c0 * c2 * c3
    have hc_pos : 0 < c := by positivity
    set K₀ := max (max K0 K2) (max K3 1)
    have hK₀_lb : ∀ K ≥ K₀,
        c ≤ |α0 * (q K : ℝ) + β0 * (A K : ℝ)| * |γ0 * (q K : ℝ) + δ0 * (A K : ℝ)| *
            padicNormInt 2 (α2 * q K + β2 * A K) * padicNormInt 2 (γ2 * q K + δ2 * A K) *
            padicNormInt 3 (α3 * q K + β3 * A K) * padicNormInt 3 (γ3 * q K + δ3 * A K) := by
      intro K hK
      have hK1 : 1 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
      have h1 := hK0 K (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK)
      have h2 := hK2 K (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK)
      have h3 := hK3 K (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK)
      simp only [zero_mul, zero_add, add_comm (β3 * A K), add_comm (δ3 * A K)] at h3
      have hcanon := hpart1 x hx hdiv K hK1
      have hcanon_prod : 1 ≤ |(q K : ℝ)| * |B * (q K : ℝ) - (A K : ℝ)| *
          padicNormInt 2 ((x : ℤ) * q K + A K) * padicNormInt 3 (q K) := by
        have h := hcanon.2.2.2.2.2.2
        rw [hcanon.2.2.1, hcanon.2.2.2.2.2.1] at h
        linarith
      have hmul12 : (c0 * c2) * (|(q K : ℝ)| * |B * (q K : ℝ) - (A K : ℝ)| *
          padicNormInt 2 ((x : ℤ) * q K + A K)) ≤
          (|α0 * (q K : ℝ) + β0 * (A K : ℝ)| * |γ0 * (q K : ℝ) + δ0 * (A K : ℝ)|) *
          (padicNormInt 2 (α2 * q K + β2 * A K) * padicNormInt 2 (γ2 * q K + δ2 * A K)) := by
        have := mul_le_mul h1 h2 (mul_nonneg hc2.le (padicNormInt_nonneg 2 _)) (by positivity)
        linarith
      have hmul123 : c * (|(q K : ℝ)| * |B * (q K : ℝ) - (A K : ℝ)| *
          padicNormInt 2 ((x : ℤ) * q K + A K) * padicNormInt 3 (q K)) ≤
          |α0 * (q K : ℝ) + β0 * (A K : ℝ)| * |γ0 * (q K : ℝ) + δ0 * (A K : ℝ)| *
          padicNormInt 2 (α2 * q K + β2 * A K) * padicNormInt 2 (γ2 * q K + δ2 * A K) *
          padicNormInt 3 (α3 * q K + β3 * A K) * padicNormInt 3 (γ3 * q K + δ3 * A K) := by
        have := mul_le_mul hmul12 h3 (mul_nonneg hc3.le (padicNormInt_nonneg 3 _))
          (mul_nonneg (by positivity) (mul_nonneg (padicNormInt_nonneg 2 _) (padicNormInt_nonneg 2 _)))
        dsimp only [c]
        linarith
      calc c = c * 1 := (mul_one c).symm
        _ ≤ c * (|(q K : ℝ)| * |B * (q K : ℝ) - (A K : ℝ)| *
              padicNormInt 2 ((x : ℤ) * q K + A K) * padicNormInt 3 (q K)) :=
            mul_le_mul_of_nonneg_left hcanon_prod hc_pos.le
        _ ≤ _ := hmul123
    refine ⟨c, hc_pos, K₀, hK₀_lb, ?_⟩
    intro ε hε
    have h3eps_lt1 : (3 : ℝ) ^ (-ε) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hε)
    have htend : Tendsto (fun K : ℕ => ((3 : ℝ) ^ (-ε)) ^ K) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h3eps_lt1
    obtain ⟨K₁', hK₁'⟩ := Metric.tendsto_atTop.mp htend c hc_pos
    refine ⟨max K₀ K₁', fun K hK => ?_⟩
    have hpow_le : ((max (3 ^ K) (syrCarry x K) : ℕ) : ℝ) ^ (-ε) ≤ c := by
      have hge3 : (3 : ℝ) ^ K ≤ ((max (3 ^ K) (syrCarry x K) : ℕ) : ℝ) := by
        exact_mod_cast le_max_left (3 ^ K) (syrCarry x K)
      have h1 : ((max (3 ^ K) (syrCarry x K) : ℕ) : ℝ) ^ (-ε) ≤ ((3 : ℝ) ^ K) ^ (-ε) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hge3 (by linarith)
      have h2 : ((3 : ℝ) ^ K) ^ (-ε) = ((3 : ℝ) ^ (-ε)) ^ K := by
        rw [← Real.rpow_natCast (3 : ℝ) K, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
          mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]
      have h3 := hK₁' K (le_trans (le_max_right _ _) hK)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
      linarith
    exact le_trans hpow_le (hK₀_lb K (le_trans (le_max_left _ _) hK))
  -- Part 3: 5x + 1 companion barrier ≥ 1 / 3
  have hpart3 : ∀ a : ℕ → ℕ, (∀ i, 1 ≤ a i) →
      Summable (fun j : ℕ => (2 : ℝ) ^ valSum a j / (5 : ℝ) ^ (j + 1)) →
      ∀ K : ℕ,
        (1 / 3 : ℝ) ≤
          ((∑' j : ℕ, (2 : ℝ) ^ valSum a j / (5 : ℝ) ^ (j + 1)) -
            (∑ j ∈ Finset.range K, (2 : ℝ) ^ valSum a j / (5 : ℝ) ^ (j + 1))) *
            (5 : ℝ) ^ K / (2 : ℝ) ^ valSum a K := by
    intro a ha hsum K
    have htail : (∑' j : ℕ, (2 : ℝ) ^ valSum a j / (5 : ℝ) ^ (j + 1)) -
        (∑ j ∈ Finset.range K, (2 : ℝ) ^ valSum a j / (5 : ℝ) ^ (j + 1)) =
        ∑' i : ℕ, (2 : ℝ) ^ valSum a (K + i) / (5 : ℝ) ^ (K + i + 1) := by
      have hsp := hsum.sum_add_tsum_nat_add K
      have hcomm : (∑' i : ℕ, (2 : ℝ) ^ valSum a (K + i) / (5 : ℝ) ^ (K + i + 1)) =
          ∑' i : ℕ, (2 : ℝ) ^ valSum a (i + K) / (5 : ℝ) ^ (i + K + 1) := by
        congr 1; funext i; rw [add_comm K i]
      rw [hcomm]; linarith
    have hgeom_sum : Summable (fun i : ℕ => (2 : ℝ) ^ i / (5 : ℝ) ^ (i + 1)) := by
      have hrew : (fun i : ℕ => (2 : ℝ) ^ i / (5 : ℝ) ^ (i + 1)) =
          fun i => (1 / 5 : ℝ) * (2 / 5 : ℝ) ^ i := by
        funext i; rw [pow_succ', div_pow]; ring
      rw [hrew]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 5)
    have hgeom_val : (∑' i : ℕ, (2 : ℝ) ^ i / (5 : ℝ) ^ (i + 1)) = 1 / 3 := by
      have hrew : (fun i : ℕ => (2 : ℝ) ^ i / (5 : ℝ) ^ (i + 1)) =
          fun i => (1 / 5 : ℝ) * (2 / 5 : ℝ) ^ i := by
        funext i; rw [pow_succ', div_pow]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hS_step : ∀ i : ℕ, valSum a K + i ≤ valSum a (K + i) := by
      intro i
      induction i with
      | zero => simp
      | succ i ihi =>
        have h1 := valSum_add a (K + i) 1
        rw [show K + (i + 1) = (K + i) + 1 by omega, h1]
        have hv : 1 ≤ valSum (shiftSeq a (K + i)) 1 := by
          simp only [valSum, Finset.sum_range_one, shiftSeq, add_zero]; exact ha (K + i)
        omega
    rw [htail, ← hgeom_val, mul_div_assoc]
    have hscale : (∑' i : ℕ, (2 : ℝ) ^ valSum a (K + i) / (5 : ℝ) ^ (K + i + 1)) *
        ((5 : ℝ) ^ K / (2 : ℝ) ^ valSum a K) =
        ∑' i : ℕ, ((2 : ℝ) ^ valSum a (K + i) / (5 : ℝ) ^ (K + i + 1)) *
          ((5 : ℝ) ^ K / (2 : ℝ) ^ valSum a K) := (tsum_mul_right).symm
    rw [hscale]
    apply Summable.tsum_le_tsum _ hgeom_sum ((hsum.comp_injective (add_right_injective K)).mul_right _)
    intro i
    have h2le : (2 : ℝ) ^ valSum a K * (2 : ℝ) ^ i ≤ (2 : ℝ) ^ valSum a (K + i) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (hS_step i)
    have h5ne : (5 : ℝ) ^ K ≠ 0 := by positivity
    have h2ne : (2 : ℝ) ^ valSum a K ≠ 0 := by positivity
    have hrew : (2 : ℝ) ^ valSum a (K + i) / (5 : ℝ) ^ (K + i + 1) * ((5 : ℝ) ^ K / (2 : ℝ) ^ valSum a K) =
        (2 : ℝ) ^ valSum a (K + i) / ((2 : ℝ) ^ valSum a K * (5 : ℝ) ^ (i + 1)) := by
      rw [show K + i + 1 = K + (i + 1) by omega, pow_add]; field_simp [h5ne, h2ne]
    dsimp only [Function.comp_apply]
    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
    have h5pos : (0 : ℝ) < (5 : ℝ) ^ (i + 1) := by positivity
    nlinarith [h2le, h5pos]
  exact ⟨hpart1, hpart2, hpart3⟩

end Pillar3RationalApproximantsAndBernsteinBarrier

/-! ## Section 4: Wave 38B Master Capstone & Complete Axiom Audit -/

/-- **Wave 38B Master Capstone (`wave38b_master`):**
Packages all five flagship theorems across Pillars 1–3 into a single kernel-verified conjunction:
1. Closed, shift-invariant `000`/`111`-free `{12, 21}^ℕ` exclusion at entropy `→ log₂ φ > 0.6942`,
2. Active push of `{12, 21}^ℕ` / `9/8` confinement to arbitrarily near-full entropy `→ 1` bit/symbol
   (with concrete `L₀ = 10` certificate `> 0.992` bits/symbol),
3. Closed, shift-invariant arbitrary-valuation exclusion approaching the ENTIRE critical-drift
   entropy rate `H_2(1 / log₂ 3) ≈ 0.949956` plus an unbounded-valuation expanding witness,
4. Exact simultaneous Archimedean + `2`-adic rational-cycle infimum & global no-divergence escape
   equivalence on frozen `Collatz.iter`, plus exact dyadic coalescence lattice,
5. Exact canonical (`≥ 1`) & general linearly independent (`≥ c > 0`) 6-form Bernstein–Ridout–Subspace
   product lower-bound barrier (plus `5x + 1` companion `≥ 1 / 3`). -/
theorem wave38b_master :
    (∀ r : ℝ, (3 / 2 : ℝ) < r → r < goldenPhi →
      ∃ L₀ : ℕ, (NoTripleRunsSubshift L₀).Nonempty ∧
        (∀ b ∈ NoTripleRunsSubshift L₀, shiftSeq b 1 ∈ NoTripleRunsSubshift L₀) ∧
        (∀ b ∈ NoTripleRunsSubshift L₀,
          ¬ CantorRational b ∧
          ¬ ∃ u : ℕ → ℕ, (∀ n, 3 ≤ u n) ∧ (∀ n, 8 * u (n + 1) = 9 * u n + b n) ∧
            (∀ n, Collatz.iter 5 (2 * u n - 5) = 2 * u (n + 1) - 5)) ∧
        (∀ m : ℕ, r ^ m ≤ ((ExtendiblePrefix (NoTripleLang L₀) m).card : ℝ))) ∧
    (∀ r : ℝ, (5 / 4 : ℝ) < r → r < 2 →
      ∃ L₀ : ℕ, (FullShiftNineEighthsExclusion (5 / 4) L₀).Nonempty ∧
        (∀ b ∈ FullShiftNineEighthsExclusion (5 / 4) L₀,
          ¬ CantorRational b ∧
          ¬ ∃ u : ℕ → ℕ, (∀ n, 3 ≤ u n) ∧ (∀ n, 8 * u (n + 1) = 9 * u n + b n) ∧
            (∀ n, Collatz.iter 5 (2 * u n - 5) = 2 * u (n + 1) - 5)) ∧
        (∀ m : ℕ, r ^ m ≤ ((ExtendiblePrefix (FullShiftLang (5 / 4) L₀) m).card : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ r s_r L₀ : ℕ, ∃ hr : 1 ≤ r, r < s_r ∧ 2 ^ s_r < 3 ^ r ∧
        (∀ x ∈ SubshiftOf (ConstBlockLang r s_r (31 / 20) L₀),
          flattenInfBlocks (Nat.lt_of_lt_of_le Nat.zero_lt_one hr) (fun j => (x j).1) ∈
            CriticalShiftExclusion (31 / 20) L₀) ∧
        ∀ m : ℕ,
          (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - ε) * ((m * s_r : ℕ) : ℝ)) ≤
            ((ExtendiblePrefix (ConstBlockLang r s_r (31 / 20) L₀) m).card : ℝ)) ∧
    ((∀ n : ℕ, 0 < n → ¬ IsDivergentOrbit n) ↔
      (∀ x : ℕ, x % 2 = 1 → ∀ B : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ w : List Bool,
        IsExpandingCycle w → negCycleCong x L w → B < negCycleAbs w)) ∧
    (∀ x : ℕ, x % 2 = 1 → IsDivergentOrbit x →
      ∀ (α0 β0 γ0 δ0 : ℝ), α0 * δ0 - β0 * γ0 ≠ 0 →
      ∀ (α2 β2 γ2 δ2 : ℤ), α2 * δ2 - β2 * γ2 ≠ 0 →
      ∀ (α3 β3 γ3 δ3 : ℤ), α3 * δ3 - β3 * γ3 ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ,
        ∀ K ≥ K₀,
          c ≤ |α0 * (((3 : ℤ) ^ K : ℤ) : ℝ) + β0 * ((syrCarry x K : ℤ) : ℝ)| *
              |γ0 * (((3 : ℤ) ^ K : ℤ) : ℝ) + δ0 * ((syrCarry x K : ℤ) : ℝ)| *
              padicNormInt 2 (α2 * (3 : ℤ) ^ K + β2 * (syrCarry x K : ℤ)) *
              padicNormInt 2 (γ2 * (3 : ℤ) ^ K + δ2 * (syrCarry x K : ℤ)) *
              padicNormInt 3 (α3 * (3 : ℤ) ^ K + β3 * (syrCarry x K : ℤ)) *
              padicNormInt 3 (γ3 * (3 : ℤ) ^ K + δ3 * (syrCarry x K : ℤ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r h1 h2
    obtain ⟨L₀, hne, hpref⟩ := (no_nine_eighths_orbit_without_triple_runs).2.2 r h1 h2
    have hprop := (no_nine_eighths_orbit_without_triple_runs).2.1 L₀
    exact ⟨L₀, hne, hprop.1, hprop.2.2, hpref⟩
  · intro r h1 h2
    obtain ⟨L₀, hne, hpref⟩ := (nine_eighths_active_push).2.1 r h1 h2
    have hprop := (nine_eighths_active_push).1 (5 / 4) (by norm_num) L₀
    exact ⟨L₀, hne, hprop.2.2, hpref⟩
  · exact (critical_drift_shift_invariant_exclusion).2.1
  · exact (rational_periodic_approximant_escape_iff_no_divergence).2.1
  · intro x hx hdiv α0 β0 γ0 δ0 h1 α2 β2 γ2 δ2 h2 α3 β3 γ3 δ3 h3
    obtain ⟨c, hc, K₀, hlb, _⟩ :=
      (bernstein_ridout_product_lower_bound_barrier).2.1 x hx hdiv α0 β0 γ0 δ0 h1 α2 β2 γ2 δ2 h2 α3 β3 γ3 δ3 h3
    exact ⟨c, hc, K₀, fun K hK => by simpa using hlb K hK⟩

end Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants

/-! ### Complete Axiom Audit (All Public Theorems & Lemmas) -/

#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.subshiftOf_shift_invariant
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.subshiftOf_cylinder_closed
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.snocWord_cast
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.snocWord_last
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.konig_extendible_of_all_lengths
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.extendible_card_ge_of_lang_growth
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.suffix_subtraction_exp_growth
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.padBoolWord_le_one
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.cantorPoly_congr
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.cantorMiddleCompatible_congr
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.cantorReconHeight_congr
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.cantorPoly_succ_shift
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.cantorPoly_mod_eight_injective
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.cantorPoly_mod_nine_injective
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.cantorWordResidue_spec
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.cantor_crt_residue_injective
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.cantor_forbidden_word_card_le
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.goldenPhi_sq
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.goldenPhi_gt_three_halves
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.goldenPhi_pos
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.goldenPhi_gt_one
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.goldenWeight_le_phi
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.goldenWeight_ge_one
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.noTripleRuns_word_count_eq_two_fib
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.noTripleLang_factor_closed
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.subshift_noTripleLang_mem
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.nine_eighths_orbit_is_cantorRational
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.cantor_height_lb_excludes_rational
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.no_nine_eighths_orbit_without_triple_runs
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.fullShiftLang_factor_closed
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.subshift_fullShiftLang_mem
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.fullShiftLang_prefix_growth_of_tail
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.nine_eighths_active_push
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.choose_ge_binEntropy_div
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.mem_posCompFinset
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.card_posCompositions_eq_choose
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.card_posCompositions_mono
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.tuplePrefixSum_zero
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.tuplePrefixSum_succ
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.tuplePrefixSum_full
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.tuplePrefixSum_strictMono
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.compToPar_injOn
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.congr_determines_parVecQ
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.future_window_recon_card_le
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.valSum_congr_38b
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.affConst_congr_38b
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.reconHeight_congr
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.syr_orbit_is_rationalWord
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.criticalShiftExclusion_properties
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.flattenBlocks_eq_at
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.scheduled_block_survival
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.constBlockLang_factor_closed
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.subshift_constBlockLang_mem
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.critical_drift_shift_invariant_exclusion
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.negCycle_exact_infimum
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.rational_periodic_approximant_escape_iff_no_divergence
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.bernstein_ridout_product_lower_bound_barrier
#print axioms Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants.wave38b_master
