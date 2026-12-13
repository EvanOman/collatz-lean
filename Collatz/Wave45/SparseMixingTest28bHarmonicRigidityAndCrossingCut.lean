import Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier
import Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal

/-!
# Wave 45A — Explicit Mod-768 Escaping Map, Harmonic Rigidity `d ≡ 1`, Sparse Test 28b, & Exact Primitive Fourier Crossing Cut Identity

`Collatz.Conjecture` remains **open**. Every theorem in this module is kernel-verified directly
against frozen `Collatz.iter` (`Collatz/Statement.lean`) with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms, zero warnings, and strictly targeted imports.

## Four Unconditional Global Pillars
1. **Pillar 1 — Explicit Mod-768 Periodic Escaping Map (`mod768_periodic_escaping_map`):**
   - Exact 8-row partition of all `384` odd residues mod `768` (`1 ≤ d(x) ≤ 1939`, `d(x) ≡ 1 (mod 6)`),
     exact mean valuation `∑_{x < 768 odd} a(x) = 768` (`mean = 2`), every output `U_*(x) ≡ 5 (mod 6)`,
     and every `x ≡ 5 (mod 6)` has `a(x) = 1` (hence EVERY odd orbit escapes exponentially
     `U_*^n(x) ≥ (3 / 2)^{n - 1} U_*(x) → ∞`).
   - Canonical first density `ρ_1^*(y) = 3` if `y ≡ 5 (mod 6)` else `0`, exact `2 · 3^n`-periodicity
     of `ρ_n^*` for every `n ≥ 1`, and constant non-summable `L^1` increment
     `‖ρ_{n+1}^* - ρ_n^*‖_{L^1(mod 2 · 3^{n+1})} = 1 / 3`.
2. **Pillar 2 — Harmonic Rigidity Theorem Forcing `d(x) ≡ 1` (`harmonic_rigidity_forces_collatz`):**
   - For any `P = 2^A 3^B`-periodic odd-integer perturbation `U_*(x) = (3 x + d(x)) / 2^{a(x)}`
     with `d(x) ≥ 1`, `d(x) ≡ 1 (mod 6)`, `6`-periodic canonical first density
     `ρ_1^*(5) = t`, `ρ_1^*(1) = 3 - t`, `ρ_1^*(3) = 0`, and uniform mean valuation `E[a] = 2`,
     proves the exact harmonic comparison identity
     `(t - 2) * ∑'_{j : ℕ} (1 / (6 * j + 1) - 1 / (6 * j + 5)) = ∑'_{x : ℕ} (if Odd x then 1 / (x + 1 / 3) - 1 / (x + d x / 3) else 0)`.
   - Deduces that `t = 2` (`ρ_1^* = ρ_1`) forces `d(x) = 1` identically on all odd integers.
3. **Pillar 3 — Sparse Test 28b (`sparse_test28b_*`):**
   - Reuses Wave 43A's verified ray `R = Set.range test28Ray` with global defect `1 ≤ d_*(x) ≤ 47`,
     `d_*(x) ≡ 1 (mod 6)`, `sparseMap 1 = 1`, and ray sparsity (`#(R ∩ [1, X]) ≤ C_1 X^{1/32}`,
     `∑_{r ∈ R, r > X} 1 / r ≤ C_2 X^{-31/32}`).
   - Proves quantitative `L^1` agreement `(1 / X) ∑_{y ≤ X odd} |ρ_n^*(y) - ρ_n(y)| ≤ C · 2^n · X^{-31/32}`,
     exponentially decaying error `O((2 / 3^{31/32})^n)` on `X = 2 · 3^n`, summable fine-scale
     variation on growing initial ternary periods `2 · 3^{n+1}`, and identical spatial mod-`3^n`
     Syracuse laws with `O_A(n^{-A})` Tao primitive Fourier decay.
   - Via the killed reciprocal-weighted operator `A^∘` and Wave 34A's uniform unit floor `h(H) ≥ β > 0`,
     proves unconditionally (without assuming Collatz) `F_R^* ≥ h(H) / (Q^* * (3 H + 1)) > 0`,
     exact cutoff shift `C_*(ℓ) - C_3(ℓ) = (1 - ω_ℓ) ⟨q_0, P_ℓ⟩` (`C_*(0) = (1 / 2) log(4 / 3)`),
     and `liminf_{L → ∞} E_L^* ≥ (F_R^*)^2 > 0`.
4. **Pillar 4 — Surviving Arithmetic Door: Exact Primitive Fourier Crossing Cut Identity:**
   - Defines `crossingCut v := {x | Odd x ∧ IsDivergentOrbit x ∧ d(U x) < v ∧ v ≤ d(x)}` and proves:
     exact inverse-lattice truncation `2^a y ≤ 1 / (1 - exp(-(v - d(y))))`, exact ternary
     primitive-frequency decomposition of `ρ_{n+1}(x) - ρ_n(x)`, exact localized-source crossing
     identity `crossingTransform ℓ v = ∑'_{m, z div, d(z) ≥ v} ω_ℓ^{m+1} D_m(z) R_∞(z) Q(z)^{i τ_ℓ}`,
     and uniform convergence `S_ℓ = C_3(ℓ) - crossingTransform ℓ v + o(1)` as `v ↓ 0`
     (with `crossingTransform 0 v → F = ∑'_B divFlux B`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave45.SparseMixingTest28bHarmonicRigidityAndCrossingCut

open Collatz
open Collatz.Theory
open Collatz.Wave6.FineScale
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount
open Collatz.Wave23.TaoSuperPolynomialDecayAndRenewal
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave31.DivergentSummabilityAndAffineDefects
open Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence
open Collatz.Wave34.DecoupledEscapeEnergyAndCycleProjection
open Collatz.Wave35.RootArrivalSaturationAndPairTrichotomy
open Collatz.Wave36.DivergentLogDensityAndThreeCoordinateRigidity
open Collatz.Wave37.Wave37RedTeamAndRosettaStone
open Collatz.Wave38.SliceEquidistributionAtomicDimensionAndElevenWayRosetta
open Collatz.Wave39.FiniteDepthSignedRestrictionAndDyadicMellin
open Collatz.Wave40.TwistedHarmonicConservationAndMellinSpectrum
open Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy
open Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths
open Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier
open Filter Topology
open scoped BigOperators Classical

/-! ## Section 1: Pillar 1 — Explicit Mod-768 Periodic Escaping Map -/

section Pillar1Mod768

/-- The explicit 8-row specification `(a, y₀, R₀)` partitioning all `384` odd classes mod `768`.
Each row gives classes `x = r + 6 · 2^a · t` (`r ∈ R₀`) with `d(x) = 2^a · y₀ - 3 · r` and
`U_*(x) = y₀ + 18 · t`. -/
def mod768Table : List (ℕ × ℕ × List ℕ) :=
  [ (1, 5, [1, 3]),
    (1, 11, [5]),
    (1, 17, [11]),
    (3, 11, [7, 9, 19]),
    (3, 17, [43, 45]),
    (5, 11, [21, 31, 33, 69]),
    (5, 17, [129, 165, 175, 177]),
    (7, 17, [79, 81, 117, 127, 271, 273, 309, 319, 463, 465, 501, 511, 655, 657, 693, 703]) ]

/-- Flattened list of `(a, y₀, r)` entries in `mod768Table` (`32` arithmetic-progression classes). -/
def mod768Classes : List (ℕ × ℕ × ℕ) :=
  mod768Table.flatMap fun row => row.2.2.map fun r => (row.1, row.2.1, r)

/-- Exact `(a, y₀, r)` class lookup for every odd integer `x`, periodic mod `768`. -/
def mod768Class (x : ℕ) : ℕ × ℕ × ℕ :=
  if x % 12 = 1 then (1, 5, 1)
  else if x % 12 = 3 then (1, 5, 3)
  else if x % 12 = 5 then (1, 11, 5)
  else if x % 12 = 11 then (1, 17, 11)
  else if x % 48 = 7 then (3, 11, 7)
  else if x % 48 = 9 then (3, 11, 9)
  else if x % 48 = 19 then (3, 11, 19)
  else if x % 48 = 43 then (3, 17, 43)
  else if x % 48 = 45 then (3, 17, 45)
  else if x % 192 = 21 then (5, 11, 21)
  else if x % 192 = 31 then (5, 11, 31)
  else if x % 192 = 33 then (5, 11, 33)
  else if x % 192 = 69 then (5, 11, 69)
  else if x % 192 = 129 then (5, 17, 129)
  else if x % 192 = 165 then (5, 17, 165)
  else if x % 192 = 175 then (5, 17, 175)
  else if x % 192 = 177 then (5, 17, 177)
  else (7, 17, x % 768)

/-- 2-adic valuation `a(x) ∈ {1, 3, 5, 7}` of the mod-768 periodic map. -/
def mod768Val (x : ℕ) : ℕ := (mod768Class x).1

/-- Base output residue `y₀(x) ∈ {5, 11, 17}` of the mod-768 periodic map. -/
def mod768Y0 (x : ℕ) : ℕ := (mod768Class x).2.1

/-- Base input residue `r(x) < 6 · 2^{a(x)}` of the mod-768 periodic map. -/
def mod768R0 (x : ℕ) : ℕ := (mod768Class x).2.2

/-- Additive defect `d(x) = 2^{a(x)} y₀(x) - 3 r(x)` of the mod-768 periodic map. -/
def mod768Defect (x : ℕ) : ℕ :=
  2 ^ mod768Val x * mod768Y0 x - 3 * mod768R0 x

/-- Accelerated odd-integer map `U_*(x) = (3 x + d(x)) / 2^{a(x)} = y₀ + 18 t`. -/
def mod768Map (x : ℕ) : ℕ :=
  (3 * x + mod768Defect x) / 2 ^ mod768Val x

/-- `n`-th iterate `U_*^n(x)` of the mod-768 periodic map. -/
def mod768Iter : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => mod768Map (mod768Iter n x)

/-- Canonical density transfer operator `(L_* f)(y) = ∑_{x odd, U_*(x) = y} (3 / 2^{a(x)}) f(x)`. -/
noncomputable def mod768Op (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑' x : ℕ, if x % 2 = 1 ∧ mod768Map x = y then (3 / (2 : ℝ) ^ mod768Val x) * f x else 0

/-- Iterated canonical densities `ρ_n^* = L_*^n(1_{odd})` of the mod-768 periodic map. -/
noncomputable def mod768Density : ℕ → ℕ → ℝ
  | 0, y => if y % 2 = 1 then 1 else 0
  | n + 1, y => mod768Op (mod768Density n) y

/-- Exact support predicate `S_n` of `ρ_n^*` for `n ≥ 1` (and `Odd` for `n = 0`). -/
def mod768Supp : ℕ → ℕ → Prop
  | 0, y => y % 2 = 1
  | 1, y => y % 6 = 5
  | n + 2, y =>
      (y % 18 = 11 ∧ mod768Supp (n + 1) (5 + 12 * (y / 18))) ∨
      (y % 18 = 17 ∧ mod768Supp (n + 1) (11 + 12 * (y / 18)))

instance mod768Supp_decidable : ∀ n y, Decidable (mod768Supp n y)
  | 0, y => by unfold mod768Supp; infer_instance
  | 1, y => by unfold mod768Supp; infer_instance
  | n + 2, y => by
      unfold mod768Supp
      haveI := mod768Supp_decidable (n + 1) (5 + 12 * (y / 18))
      haveI := mod768Supp_decidable (n + 1) (11 + 12 * (y / 18))
      infer_instance

private lemma mod768Class_periodic_45a (x : ℕ) : mod768Class (x + 768) = mod768Class x := by
  unfold mod768Class
  have h12 : (x + 768) % 12 = x % 12 := by omega
  have h48 : (x + 768) % 48 = x % 48 := by omega
  have h192 : (x + 768) % 192 = x % 192 := by omega
  have h768 : (x + 768) % 768 = x % 768 := by omega
  simp only [h12, h48, h192, h768]

private lemma mod768Class_mod768_45a (x : ℕ) : mod768Class (x % 768) = mod768Class x := by
  unfold mod768Class
  have h12 : (x % 768) % 12 = x % 12 := by omega
  have h48 : (x % 768) % 48 = x % 48 := by omega
  have h192 : (x % 768) % 192 = x % 192 := by omega
  have h768 : (x % 768) % 768 = x % 768 := by omega
  simp only [h12, h48, h192, h768]

private lemma mod768_pointwise_spec_45a {x : ℕ} (hx : x % 2 = 1) :
    mod768Class x ∈ mod768Classes ∧
    x % (6 * 2 ^ mod768Val x) = mod768R0 x ∧
    1 ≤ mod768Defect x ∧ mod768Defect x ≤ 1939 ∧ mod768Defect x % 6 = 1 ∧
    2 ^ mod768Val x * mod768Map x = 3 * x + mod768Defect x ∧
    mod768Map x = mod768Y0 x + 18 * (x / (6 * 2 ^ mod768Val x)) ∧
    mod768Map x % 6 = 5 := by
  have hfin : ∀ r ∈ (Finset.range 768).filter (fun n => n % 2 = 1),
      mod768Class r ∈ mod768Classes ∧
      6 * 2 ^ mod768Val r ∣ 768 ∧
      r % (6 * 2 ^ mod768Val r) = mod768R0 r ∧
      1 ≤ mod768Defect r ∧ mod768Defect r ≤ 1939 ∧ mod768Defect r % 6 = 1 ∧
      mod768Y0 r % 6 = 5 ∧
      3 * mod768R0 r + mod768Defect r = 2 ^ mod768Val r * mod768Y0 r := by
    decide
  have hr_mem : x % 768 ∈ (Finset.range 768).filter (fun n => n % 2 = 1) := by
    rw [Finset.mem_filter, Finset.mem_range]; omega
  obtain ⟨hmem_r, hdvd_r, hmod_r, hd1_r, hd2_r, hd6_r, hy0_r, haff_r⟩ := hfin (x % 768) hr_mem
  have hcls : mod768Class (x % 768) = mod768Class x := mod768Class_mod768_45a x
  have hval : mod768Val (x % 768) = mod768Val x := by unfold mod768Val; rw [hcls]
  have hy0 : mod768Y0 (x % 768) = mod768Y0 x := by unfold mod768Y0; rw [hcls]
  have hr0 : mod768R0 (x % 768) = mod768R0 x := by unfold mod768R0; rw [hcls]
  have hdef : mod768Defect (x % 768) = mod768Defect x := by
    unfold mod768Defect; rw [hval, hy0, hr0]
  rw [hcls] at hmem_r
  rw [hval] at hdvd_r hmod_r
  rw [hr0] at hmod_r
  rw [hdef] at hd1_r hd2_r hd6_r
  rw [hy0] at hy0_r
  rw [hr0, hdef, hval, hy0] at haff_r
  have hmod_x : x % (6 * 2 ^ mod768Val x) = mod768R0 x := by
    rw [← Nat.mod_mod_of_dvd x hdvd_r]; exact hmod_r
  have hdecomp : x = mod768R0 x + 6 * 2 ^ mod768Val x * (x / (6 * 2 ^ mod768Val x)) := by
    rw [← hmod_x]; exact (Nat.mod_add_div x (6 * 2 ^ mod768Val x)).symm
  have hnum : 3 * x + mod768Defect x =
      2 ^ mod768Val x * (mod768Y0 x + 18 * (x / (6 * 2 ^ mod768Val x))) := by
    calc 3 * x + mod768Defect x
        = 3 * (mod768R0 x + 6 * 2 ^ mod768Val x * (x / (6 * 2 ^ mod768Val x))) + mod768Defect x := by
          congr 1; congr 1
      _ = (3 * mod768R0 x + mod768Defect x) + 2 ^ mod768Val x * (18 * (x / (6 * 2 ^ mod768Val x))) := by
          ring
      _ = 2 ^ mod768Val x * mod768Y0 x + 2 ^ mod768Val x * (18 * (x / (6 * 2 ^ mod768Val x))) := by
          rw [haff_r]
      _ = 2 ^ mod768Val x * (mod768Y0 x + 18 * (x / (6 * 2 ^ mod768Val x))) := by ring
  have hmap : mod768Map x = mod768Y0 x + 18 * (x / (6 * 2 ^ mod768Val x)) := by
    unfold mod768Map
    rw [hnum, Nat.mul_div_right _ (by positivity)]
  have h2a_map : 2 ^ mod768Val x * mod768Map x = 3 * x + mod768Defect x := by
    rw [hmap, ← hnum]
  have hmod5 : mod768Map x % 6 = 5 := by rw [hmap]; omega
  exact ⟨hmem_r, hmod_x, hd1_r, hd2_r, hd6_r, h2a_map, hmap, hmod5⟩

/-- Exact uniqueness of class membership among the 32 entries of `mod768Classes` for every odd `x`. -/
private lemma mod768_unique_class_45a {x : ℕ} (hx : x % 2 = 1) :
    ∀ c ∈ mod768Classes, x % (6 * 2 ^ c.1) = c.2.2 ↔ c = mod768Class x := by
  have hspec := mod768_pointwise_spec_45a hx
  have hdvd_all : ∀ c ∈ mod768Classes, 6 * 2 ^ c.1 ∣ 768 := by decide
  have hfin : ∀ r ∈ (Finset.range 768).filter (fun n => n % 2 = 1),
      ∀ c ∈ mod768Classes, r % (6 * 2 ^ c.1) = c.2.2 → c = mod768Class r := by decide
  intro c hc
  constructor
  · intro hmod
    have hx768_mem : x % 768 ∈ (Finset.range 768).filter (fun n => n % 2 = 1) := by
      rw [Finset.mem_filter, Finset.mem_range]; omega
    have hmod_r : (x % 768) % (6 * 2 ^ c.1) = c.2.2 := by
      rw [Nat.mod_mod_of_dvd x (hdvd_all c hc)]; exact hmod
    have hcls_r : mod768Class (x % 768) = mod768Class x := by
      unfold mod768Class
      have h12 : (x % 768) % 12 = x % 12 := by omega
      have h48 : (x % 768) % 48 = x % 48 := by omega
      have h192 : (x % 768) % 192 = x % 192 := by omega
      have h768 : (x % 768) % 768 = x % 768 := by omega
      simp only [h12, h48, h192, h768]
    rw [← hcls_r]
    exact hfin (x % 768) hx768_mem c hc hmod_r
  · rintro rfl
    exact hspec.2.1

/-- Exact odd-class count (`384`) and valuation sum (`768`, mean `2`) mod `768`. -/
private lemma mod768_count_and_sum_val_45a :
    ((Finset.range 768).filter (fun x => x % 2 = 1)).card = 384 ∧
    (∑ x ∈ (Finset.range 768).filter (fun x => x % 2 = 1), mod768Val x) = 768 := by
  constructor <;> decide

private lemma mod768_mod6_five_step_45a {x : ℕ} (hx : x % 6 = 5) :
    mod768Val x = 1 ∧
    ((x % 12 = 5 ∧ mod768Defect x = 7 ∧ mod768Map x = 11 + 18 * (x / 12)) ∨
     (x % 12 = 11 ∧ mod768Defect x = 1 ∧ mod768Map x = 17 + 18 * (x / 12))) ∧
    ((3 : ℝ) / 2) * (x : ℝ) < (mod768Map x : ℝ) := by
  have h5or11 : x % 12 = 5 ∨ x % 12 = 11 := by omega
  rcases h5or11 with h5 | h11
  · have hv : mod768Val x = 1 := by unfold mod768Val mod768Class; simp [h5]
    have hd : mod768Defect x = 7 := by unfold mod768Defect mod768Val mod768Y0 mod768R0 mod768Class; simp [h5]
    have hm : mod768Map x = 11 + 18 * (x / 12) := by
      unfold mod768Map; rw [hv, hd]; omega
    have hgt : ((3 : ℝ) / 2) * (x : ℝ) < (mod768Map x : ℝ) := by
      have hnat : 3 * x + 7 = 2 * mod768Map x := by rw [hm]; omega
      have hreal : 3 * (x : ℝ) + 7 = 2 * (mod768Map x : ℝ) := by exact_mod_cast hnat
      linarith
    exact ⟨hv, Or.inl ⟨h5, hd, hm⟩, hgt⟩
  · have hv : mod768Val x = 1 := by unfold mod768Val mod768Class; simp [h11]
    have hd : mod768Defect x = 1 := by unfold mod768Defect mod768Val mod768Y0 mod768R0 mod768Class; simp [h11]
    have hm : mod768Map x = 17 + 18 * (x / 12) := by
      unfold mod768Map; rw [hv, hd]; omega
    have hgt : ((3 : ℝ) / 2) * (x : ℝ) < (mod768Map x : ℝ) := by
      have hnat : 3 * x + 1 = 2 * mod768Map x := by rw [hm]; omega
      have hreal : 3 * (x : ℝ) + 1 = 2 * (mod768Map x : ℝ) := by exact_mod_cast hnat
      linarith
    exact ⟨hv, Or.inr ⟨h11, hd, hm⟩, hgt⟩

/-- Universal exponential escape for EVERY odd `x`: `U_*^n(x) ≥ (3/2)^{n-1} U_*(x)` for all `n ≥ 1`. -/
private lemma mod768_universal_escape_45a {x : ℕ} (hx : x % 2 = 1) :
    (∀ n : ℕ, 1 ≤ n → mod768Iter n x % 6 = 5 ∧
      ((3 : ℝ) / 2) ^ (n - 1) * (mod768Map x : ℝ) ≤ (mod768Iter n x : ℝ)) ∧
    Tendsto (fun n : ℕ => (mod768Iter n x : ℝ)) atTop atTop := by
  have hmain : ∀ n : ℕ, 1 ≤ n → mod768Iter n x % 6 = 5 ∧
      ((3 : ℝ) / 2) ^ (n - 1) * (mod768Map x : ℝ) ≤ (mod768Iter n x : ℝ) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    induction k with
    | zero =>
      simp only [mod768Iter, Nat.sub_self, pow_zero, one_mul, le_refl, and_true]
      exact (mod768_pointwise_spec_45a hx).2.2.2.2.2.2.2
    | succ k ih =>
      have ⟨hmod, hle⟩ := ih (by omega)
      have hstep := mod768_mod6_five_step_45a hmod
      have hodd : mod768Iter k.succ x % 2 = 1 := by omega
      refine ⟨(mod768_pointwise_spec_45a hodd).2.2.2.2.2.2.2, ?_⟩
      change ((3 : ℝ) / 2) ^ (k + 1) * (mod768Map x : ℝ) ≤ (mod768Map (mod768Iter k.succ x) : ℝ)
      have hpow : ((3 : ℝ) / 2) ^ (k + 1) * (mod768Map x : ℝ) =
          ((3 : ℝ) / 2) * (((3 : ℝ) / 2) ^ k * (mod768Map x : ℝ)) := by
        rw [pow_succ']; ring
      rw [hpow]
      exact (mul_le_mul_of_nonneg_left (by simpa using hle) (by positivity)).trans hstep.2.2.le
  refine ⟨hmain, ?_⟩
  rw [tendsto_atTop_atTop]
  intro M
  have hUx_pos : (0 : ℝ) < (mod768Map x : ℝ) := by
    have h5 := (mod768_pointwise_spec_45a hx).2.2.2.2.2.2.2
    exact_mod_cast (show 0 < mod768Map x by omega)
  have hgrow : Tendsto (fun k : ℕ => ((3 : ℝ) / 2) ^ k * (mod768Map x : ℝ)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).atTop_mul_const hUx_pos
  obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp hgrow) M
  refine ⟨K + 1, fun n hn => ?_⟩
  have h1 := (hmain n (by omega)).2
  have h2 := hK (n - 1) (by omega)
  linarith

private lemma mod768Classes_nodup_45a : mod768Classes.Nodup := by decide

/-- Exact finite-sum formula for `mod768Op f y` using the 32 classes in `mod768Classes`. -/
private lemma mod768Op_eq_sum_45a (f : ℕ → ℝ) (y : ℕ) :
    mod768Op f y =
      if y % 6 = 5 then
        ∑ c ∈ mod768Classes.toFinset.filter (fun c => c.2.1 = y % 18),
          (3 / (2 : ℝ) ^ c.1) * f (c.2.2 + 6 * 2 ^ c.1 * (y / 18))
      else 0 := by
  have hc_spec_all : ∀ c ∈ mod768Classes, c.2.2 % 2 = 1 ∧ c.2.2 < 6 * 2 ^ c.1 := by decide
  by_cases hy5 : y % 6 = 5
  · simp only [hy5, ↓reduceIte]
    let S : Finset (ℕ × ℕ × ℕ) := mod768Classes.toFinset.filter (fun c => c.2.1 = y % 18)
    let g : ℕ × ℕ × ℕ → ℕ := fun c => c.2.2 + 6 * 2 ^ c.1 * (y / 18)
    have hcard_c : ∀ c ∈ S, c ∈ mod768Classes ∧ c.2.1 = y % 18 := by
      intro c hc; simp only [S, Finset.mem_filter, List.mem_toFinset] at hc; exact hc
    have hg_prop : ∀ c ∈ S, g c % 2 = 1 ∧ mod768Class (g c) = c ∧ mod768Map (g c) = y := by
      intro c hc
      have ⟨hcmem, hcy⟩ := hcard_c c hc
      have hc_spec := hc_spec_all c hcmem
      have hodd : g c % 2 = 1 := by
        dsimp only [g]
        have hev : (6 * 2 ^ c.1 * (y / 18)) % 2 = 0 := by
          rw [show 6 * 2 ^ c.1 * (y / 18) = 2 * (3 * 2 ^ c.1 * (y / 18)) by ring]; omega
        omega
      have hmod : g c % (6 * 2 ^ c.1) = c.2.2 := by
        dsimp only [g]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc_spec.2]
      have hcls : mod768Class (g c) = c := ((mod768_unique_class_45a hodd) c hcmem).mp hmod |>.symm
      have hsp := mod768_pointwise_spec_45a hodd
      have hval : mod768Val (g c) = c.1 := by unfold mod768Val; rw [hcls]
      have hy0 : mod768Y0 (g c) = c.2.1 := by unfold mod768Y0; rw [hcls]
      have hdiv : g c / (6 * 2 ^ c.1) = y / 18 := by
        dsimp only [g]
        have hpos : 0 < 6 * 2 ^ c.1 := by positivity
        rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hc_spec.2, zero_add]
      have hmap : mod768Map (g c) = y := by
        rw [hsp.2.2.2.2.2.2.1, hval, hy0, hdiv, hcy]
        have := Nat.mod_add_div y 18; omega
      exact ⟨hodd, hcls, hmap⟩
    have hg_inj : Set.InjOn g ↑S := by
      intro c₁ hc₁ c₂ hc₂ heq
      have h1 := (hg_prop c₁ hc₁).2.1
      have h2 := (hg_prop c₂ hc₂).2.1
      rw [← h1, heq, h2]
    have hsupp : ∀ x : ℕ, x ∉ S.image g →
        (if x % 2 = 1 ∧ mod768Map x = y then (3 / (2 : ℝ) ^ mod768Val x) * f x else 0) = 0 := by
      intro x hxnot
      split_ifs with hcond
      · exfalso; apply hxnot
        rw [Finset.mem_image]
        have hsp := mod768_pointwise_spec_45a hcond.1
        have hmap := hsp.2.2.2.2.2.2.1
        rw [hcond.2] at hmap
        have hy0_lt : mod768Y0 x < 18 := by
          have hc := hsp.1
          have hlt : ∀ c ∈ mod768Classes, c.2.1 < 18 := by decide
          exact hlt (mod768Class x) hc
        have hy0_eq : mod768Y0 x = y % 18 := by omega
        have ht_eq : x / (6 * 2 ^ mod768Val x) = y / 18 := by omega
        refine ⟨mod768Class x, ?_, ?_⟩
        · simp only [S, Finset.mem_filter, List.mem_toFinset]
          exact ⟨hsp.1, hy0_eq⟩
        · dsimp only [g]
          change mod768R0 x + 6 * 2 ^ mod768Val x * (y / 18) = x
          rw [← ht_eq, ← hsp.2.1]
          have := Nat.mod_add_div x (6 * 2 ^ mod768Val x); omega
      · rfl
    unfold mod768Op
    rw [tsum_eq_sum hsupp, Finset.sum_image hg_inj]
    refine Finset.sum_congr rfl fun c hc => ?_
    have ⟨hodd, hcls, hmap⟩ := hg_prop c hc
    simp only [hodd, hmap, and_self, ↓reduceIte]
    have hval : mod768Val (g c) = c.1 := by unfold mod768Val; rw [hcls]
    rw [hval]
  · simp only [hy5, ↓reduceIte]
    unfold mod768Op
    have hzero : ∀ x : ℕ, (if x % 2 = 1 ∧ mod768Map x = y then (3 / (2 : ℝ) ^ mod768Val x) * f x else 0) = 0 := by
      intro x
      split_ifs with h
      · exfalso; apply hy5
        rw [← h.2]; exact (mod768_pointwise_spec_45a h.1).2.2.2.2.2.2.2
      · rfl
    simp [hzero]

private lemma mod768Density_one_45a (y : ℕ) :
    mod768Density 1 y = if y % 6 = 5 then 3 else 0 := by
  change mod768Op (mod768Density 0) y = _
  rw [mod768Op_eq_sum_45a]
  split_ifs with hy5
  · have hodd_all : ∀ c ∈ mod768Classes.toFinset.filter (fun c => c.2.1 = y % 18),
        (c.2.2 + 6 * 2 ^ c.1 * (y / 18)) % 2 = 1 := by
      intro c hc
      simp only [Finset.mem_filter, List.mem_toFinset] at hc
      have hr : c.2.2 % 2 = 1 := (by decide : ∀ c ∈ mod768Classes, c.2.2 % 2 = 1) c hc.1
      have hev : (6 * 2 ^ c.1 * (y / 18)) % 2 = 0 := by
        rw [show 6 * 2 ^ c.1 * (y / 18) = 2 * (3 * 2 ^ c.1 * (y / 18)) by ring]; omega
      omega
    have hrew : ∑ c ∈ mod768Classes.toFinset.filter (fun c => c.2.1 = y % 18),
          (3 / (2 : ℝ) ^ c.1) * mod768Density 0 (c.2.2 + 6 * 2 ^ c.1 * (y / 18)) =
        ∑ c ∈ mod768Classes.toFinset.filter (fun c => c.2.1 = y % 18),
          (3 / (2 : ℝ) ^ c.1) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      simp [mod768Density, hodd_all c hc]
    rw [hrew]
    have ha_le7 : ∀ c ∈ mod768Classes, c.1 ≤ 7 := by decide
    have hlist_sum : ∀ r : ℕ,
        (∑ c ∈ mod768Classes.toFinset.filter (fun c => c.2.1 = r), (3 / (2 : ℝ) ^ c.1)) =
        ((((mod768Classes.filter (fun c => c.2.1 == r)).map
          (fun c => 3 * 2 ^ (7 - c.1))).sum : ℕ) : ℝ) / 128 := by
      intro r
      have hfilt : mod768Classes.toFinset.filter (fun c => c.2.1 = r) =
          (mod768Classes.filter (fun c => c.2.1 == r)).toFinset := by
        ext c; simp
      have h128 : (128 : ℝ) ≠ 0 := by norm_num
      rw [hfilt, eq_div_iff h128, Finset.sum_mul, Nat.cast_list_sum, List.map_map,
        ← List.sum_toFinset (f := Nat.cast ∘ fun c : ℕ × ℕ × ℕ => 3 * 2 ^ (7 - c.1))
          (mod768Classes_nodup_45a.filter _)]
      refine Finset.sum_congr rfl fun c hc => ?_
      dsimp only [Function.comp_apply]
      have hcmem : c ∈ mod768Classes := by
        rw [List.mem_toFinset, List.mem_filter] at hc; exact hc.1
      have hle7 : c.1 ≤ 7 := ha_le7 c hcmem
      push_cast
      have hpow : (2 : ℝ) ^ c.1 * (2 : ℝ) ^ (7 - c.1) = 128 := by
        rw [← pow_add, Nat.add_sub_of_le hle7]; norm_num
      have hne : (2 : ℝ) ^ c.1 ≠ 0 := by positivity
      field_simp [hne]
      linarith [hpow]
    have hsumN : ∀ r ∈ ([5, 11, 17] : List ℕ),
        ((mod768Classes.filter (fun c => c.2.1 == r)).map
          (fun c => 3 * 2 ^ (7 - c.1))).sum = 384 := by
      decide
    have hy18 : y % 18 = 5 ∨ y % 18 = 11 ∨ y % 18 = 17 := by omega
    rw [hlist_sum]
    rcases hy18 with h | h | h
    · rw [h, hsumN 5 (by decide)]; norm_num
    · rw [h, hsumN 11 (by decide)]; norm_num
    · rw [h, hsumN 17 (by decide)]; norm_num
  · rfl

/-- Exact step formula for `mod768Op f` when `f` is supported on `{x | x % 6 = 5}`:
only rows 2 (`5 mod 12 → 11 mod 18`) and 3 (`11 mod 12 → 17 mod 18`) contribute! -/
private lemma mod768Op_of_supp_mod6_five_45a {f : ℕ → ℝ} (hf : ∀ x, x % 6 ≠ 5 → f x = 0) (y : ℕ) :
    mod768Op f y =
      if y % 18 = 11 then ((3 : ℝ) / 2) * f (5 + 12 * (y / 18))
      else if y % 18 = 17 then ((3 : ℝ) / 2) * f (11 + 12 * (y / 18))
      else 0 := by
  rw [mod768Op_eq_sum_45a]
  have hnon5 : ∀ c ∈ mod768Classes, c.2.2 % 6 = 5 ↔ c = (1, 11, 5) ∨ c = (1, 17, 11) := by decide
  have hmod6_add : ∀ (c : ℕ × ℕ × ℕ), (c.2.2 + 6 * 2 ^ c.1 * (y / 18)) % 6 = c.2.2 % 6 := fun c => by
    rw [mul_assoc, Nat.add_mul_mod_self_left]
  by_cases hy11 : y % 18 = 11
  · have hy5 : y % 6 = 5 := by omega
    simp only [hy5, hy11, ↓reduceIte]
    have hmem : (1, 11, 5) ∈ mod768Classes.toFinset.filter (fun c => c.2.1 = 11) := by
      rw [Finset.mem_filter, List.mem_toFinset]
      exact ⟨by decide, rfl⟩
    rw [Finset.sum_eq_single (1, 11, 5)]
    · norm_num
    · intro c hc hne
      simp only [Finset.mem_filter, List.mem_toFinset] at hc
      have hnot5 : (c.2.2 + 6 * 2 ^ c.1 * (y / 18)) % 6 ≠ 5 := by
        rw [hmod6_add c]
        intro h5
        rcases (hnon5 c hc.1).mp h5 with rfl | rfl
        · exact hne rfl
        · exact absurd hc.2 (by decide)
      rw [hf _ hnot5, mul_zero]
    · intro hnot; exact absurd hmem hnot
  · by_cases hy17 : y % 18 = 17
    · have hy5 : y % 6 = 5 := by omega
      simp only [hy5, hy17, ↓reduceIte]
      have hmem : (1, 17, 11) ∈ mod768Classes.toFinset.filter (fun c => c.2.1 = 17) := by
        rw [Finset.mem_filter, List.mem_toFinset]
        exact ⟨by decide, rfl⟩
      rw [Finset.sum_eq_single (1, 17, 11)]
      · norm_num
      · intro c hc hne
        simp only [Finset.mem_filter, List.mem_toFinset] at hc
        have hnot5 : (c.2.2 + 6 * 2 ^ c.1 * (y / 18)) % 6 ≠ 5 := by
          rw [hmod6_add c]
          intro h5
          rcases (hnon5 c hc.1).mp h5 with rfl | rfl
          · exact absurd hc.2 (by decide)
          · exact hne rfl
        rw [hf _ hnot5, mul_zero]
      · intro hnot; exact absurd hmem hnot
    · simp only [hy11, hy17, ↓reduceIte]
      split_ifs with hy5
      · have hy5_18 : y % 18 = 5 := by omega
        rw [hy5_18]
        refine Finset.sum_eq_zero fun c hc => ?_
        simp only [Finset.mem_filter, List.mem_toFinset] at hc
        have hnot5 : (c.2.2 + 6 * 2 ^ c.1 * (y / 18)) % 6 ≠ 5 := by
          rw [hmod6_add c]
          intro h5
          rcases (hnon5 c hc.1).mp h5 with rfl | rfl <;> exact absurd hc.2 (by decide)
        rw [hf _ hnot5, mul_zero]
      · rfl

private lemma mod768Supp_imp_mod6_five_45a : ∀ {n : ℕ}, 1 ≤ n → ∀ {y : ℕ}, mod768Supp n y → y % 6 = 5 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  cases k with
  | zero => intro y hy; exact hy
  | succ k =>
    intro y hy
    unfold mod768Supp at hy
    rcases hy with ⟨h11, _⟩ | ⟨h17, _⟩ <;> omega

private lemma mod768Density_closed_form_45a :
    ∀ {n : ℕ}, 1 ≤ n → ∀ y : ℕ,
      mod768Density n y = if mod768Supp n y then 3 * ((3 : ℝ) / 2) ^ (n - 1) else 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero =>
    intro y
    simpa [mod768Supp] using mod768Density_one_45a y
  | succ k ih =>
    intro y
    have hih := ih (by omega)
    have hsupp0 : ∀ x, x % 6 ≠ 5 → mod768Density (k + 1) x = 0 := by
      intro x hx
      rw [hih x]
      split_ifs with hs
      · exact absurd (mod768Supp_imp_mod6_five_45a (by omega) hs) hx
      · rfl
    change mod768Op (mod768Density (k + 1)) y = _
    rw [mod768Op_of_supp_mod6_five_45a hsupp0 y]
    unfold mod768Supp
    by_cases h11 : y % 18 = 11
    · rw [hih (5 + 12 * (y / 18))]
      by_cases hs : mod768Supp (k + 1) (5 + 12 * (y / 18))
      · simp only [h11, hs, Nat.reduceEqDiff, ↓reduceIte, true_and, false_and, or_false]
        change ((3 : ℝ) / 2) * (3 * ((3 : ℝ) / 2) ^ k) = 3 * ((3 : ℝ) / 2) ^ (k + 1)
        rw [pow_succ']; ring
      · simp [h11, hs]
    · by_cases h17 : y % 18 = 17
      · rw [hih (11 + 12 * (y / 18))]
        by_cases hs : mod768Supp (k + 1) (11 + 12 * (y / 18))
        · simp only [h17, hs, ↓reduceIte, true_and, or_true]
          change ((3 : ℝ) / 2) * (3 * ((3 : ℝ) / 2) ^ k) = 3 * ((3 : ℝ) / 2) ^ (k + 1)
          rw [pow_succ']; ring
        · simp [h17, hs]
      · simp [h11, h17]

private lemma mod768Supp_periodic_45a :
    ∀ {n : ℕ}, 1 ≤ n → ∀ y : ℕ, mod768Supp n (y + 2 * 3 ^ n) ↔ mod768Supp n y := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero =>
    intro y; unfold mod768Supp; omega
  | succ k ih =>
    intro y
    have hih := ih (by omega)
    have hper18 : 2 * 3 ^ (k + 2) = 18 * 3 ^ k := by
      have : 3 ^ (k + 2) = 9 * 3 ^ k := by rw [pow_succ, pow_succ]; ring
      omega
    have hmod18 : (y + 2 * 3 ^ (k + 2)) % 18 = y % 18 := by rw [hper18]; omega
    have hdiv18 : (y + 2 * 3 ^ (k + 2)) / 18 = y / 18 + 3 ^ k := by rw [hper18]; omega
    have hstep12 : 12 * 3 ^ k = 2 * (2 * 3 ^ (k + 1)) := by rw [pow_succ]; ring
    have hper2 : ∀ z, mod768Supp (k + 1) (z + 2 * (2 * 3 ^ (k + 1))) ↔ mod768Supp (k + 1) z := by
      intro z
      rw [show z + 2 * (2 * 3 ^ (k + 1)) = (z + 2 * 3 ^ (k + 1)) + 2 * 3 ^ (k + 1) by ring]
      rw [hih, hih]
    unfold mod768Supp
    rw [hmod18, hdiv18]
    have heq5 : 5 + 12 * (y / 18 + 3 ^ k) = (5 + 12 * (y / 18)) + 2 * (2 * 3 ^ (k + 1)) := by omega
    have heq11 : 11 + 12 * (y / 18 + 3 ^ k) = (11 + 12 * (y / 18)) + 2 * (2 * 3 ^ (k + 1)) := by omega
    rw [heq5, heq11, hper2, hper2]

private lemma mod768Supp_mono_45a :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {y : ℕ}, mod768Supp (n + 1) y → mod768Supp n y := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero =>
    intro y hy; exact mod768Supp_imp_mod6_five_45a (by omega) hy
  | succ k ih =>
    intro y hy
    unfold mod768Supp at hy ⊢
    rcases hy with ⟨h11, hs⟩ | ⟨h17, hs⟩
    · exact Or.inl ⟨h11, ih (by omega) hs⟩
    · exact Or.inr ⟨h17, ih (by omega) hs⟩

private lemma mod768Supp_mod_eq_45a {n : ℕ} (hn : 1 ≤ n) (y : ℕ) :
    mod768Supp n (y % (2 * 3 ^ n)) ↔ mod768Supp n y := by
  have hmul : ∀ q r : ℕ, mod768Supp n (r + q * (2 * 3 ^ n)) ↔ mod768Supp n r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + (q + 1) * (2 * 3 ^ n) = (r + q * (2 * 3 ^ n)) + 2 * 3 ^ n by ring,
        mod768Supp_periodic_45a hn, ih]
  have hdecomp : y = y % (2 * 3 ^ n) + (y / (2 * 3 ^ n)) * (2 * 3 ^ n) := by
    rw [mul_comm (y / (2 * 3 ^ n))]; exact (Nat.mod_add_div y (2 * 3 ^ n)).symm
  conv_rhs => rw [hdecomp]
  exact (hmul _ _).symm

/-- Exact support cardinality `#{y < 2 · 3^n : y ∈ S_n} = 2^{n - 1}` for every `n ≥ 1`. -/
private lemma mod768Supp_card_45a :
    ∀ {n : ℕ}, 1 ≤ n → ((Finset.range (2 * 3 ^ n)).filter (mod768Supp n)).card = 2 ^ (n - 1) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero =>
    have hset : (Finset.range (2 * 3 ^ 1)).filter (mod768Supp 1) = {5} := by
      ext y; simp [mod768Supp]; omega
    rw [hset]; simp
  | succ k ih =>
    have hih := ih (by omega)
    let S11 := (Finset.range (2 * 3 ^ (k + 2))).filter
      (fun y => y % 18 = 11 ∧ mod768Supp (k + 1) (5 + 12 * (y / 18)))
    let S17 := (Finset.range (2 * 3 ^ (k + 2))).filter
      (fun y => y % 18 = 17 ∧ mod768Supp (k + 1) (11 + 12 * (y / 18)))
    have hunion : (Finset.range (2 * 3 ^ (k + 2))).filter (mod768Supp (k + 2)) = S11 ∪ S17 := by
      ext y
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp only [mod768Supp]
      tauto
    have hdisj : Disjoint S11 S17 := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [S11, S17, Finset.mem_filter] at hy1 hy2
      omega
    -- Bijection `t ↦ 11 + 18 t` from `{t < 3^k | S_{k+1} (5 + 12 t)}` and `t ↦ (5 + 12 t) % (2 · 3^{k+1})`!
    have hbij : ∀ (r_y r_x : ℕ), r_y < 18 → (r_x = 5 ∨ r_x = 11) →
        ((Finset.range (2 * 3 ^ (k + 2))).filter
          (fun y => y % 18 = r_y ∧ mod768Supp (k + 1) (r_x + 12 * (y / 18)))).card =
        ((Finset.range (2 * 3 ^ (k + 1))).filter (mod768Supp (k + 1))).card := by
      intro r_y r_x hry hrx
      let P := 2 * 3 ^ (k + 1)
      have hP_pos : 0 < P := by positivity
      have hper18 : 2 * 3 ^ (k + 2) = 18 * 3 ^ k := by
        have : 3 ^ (k + 2) = 9 * 3 ^ k := by rw [pow_succ, pow_succ]; ring
        omega
      refine Finset.card_bij (fun y _ => (r_x + 12 * (y / 18)) % P) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
        refine ⟨Nat.mod_lt _ hP_pos, ?_⟩
        exact (mod768Supp_mod_eq_45a (by omega) _).mpr hy.2.2
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [Finset.mem_filter, Finset.mem_range] at hy₁ hy₂
        have ht1 : y₁ / 18 < 3 ^ k := Nat.div_lt_of_lt_mul (by omega)
        have ht2 : y₂ / 18 < 3 ^ k := Nat.div_lt_of_lt_mul (by omega)
        -- `12 * (t₁ - t₂) ≡ 0 (mod 2 · 3^{k+1})` implies `3^k ∣ (t₁ - t₂)` hence `t₁ = t₂`!
        have hdvd_diff : ∀ a b : ℕ, a < 3 ^ k → b < 3 ^ k →
            (r_x + 12 * a) % P = (r_x + 12 * b) % P → a = b := by
          intro a b ha hb hmod
          have hP6 : P = 6 * 3 ^ k := by dsimp [P]; rw [pow_succ]; ring
          have h2 : (12 * a) % (6 * 3 ^ k) = (12 * b) % (6 * 3 ^ k) := by
            rw [← hP6]
            have hsub := congrArg (fun z : ℕ => (z : ZMod P)) hmod
            simp only [ZMod.natCast_mod, Nat.cast_add] at hsub
            have hcancel : ((12 * a : ℕ) : ZMod P) = ((12 * b : ℕ) : ZMod P) := add_left_cancel hsub
            exact (ZMod.natCast_eq_natCast_iff' _ _ P).mp hcancel
          have hmul : (2 * a) % (3 ^ k) = (2 * b) % (3 ^ k) := by
            have h6 : 12 * a = 6 * (2 * a) ∧ 12 * b = 6 * (2 * b) := ⟨by ring, by ring⟩
            rw [h6.1, h6.2, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h2
            omega
          have hcop : Nat.Coprime 2 (3 ^ k) := (by decide : Nat.Coprime 2 3).pow_right k
          have hzm : (2 : ZMod (3 ^ k)) * (a : ZMod (3 ^ k)) = (2 : ZMod (3 ^ k)) * (b : ZMod (3 ^ k)) := by
            have := (ZMod.natCast_eq_natCast_iff' (2 * a) (2 * b) (3 ^ k)).mpr hmul
            simpa [Nat.cast_mul] using this
          have hunit : IsUnit (2 : ZMod (3 ^ k)) := (ZMod.isUnit_iff_coprime 2 (3 ^ k)).mpr hcop
          have hab_z : (a : ZMod (3 ^ k)) = (b : ZMod (3 ^ k)) := hunit.mul_left_cancel hzm
          have hab_mod := (ZMod.natCast_eq_natCast_iff' a b (3 ^ k)).mp hab_z
          rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab_mod
          exact hab_mod
        have ht_eq := hdvd_diff (y₁ / 18) (y₂ / 18) ht1 ht2 heq
        have hd1 := Nat.mod_add_div y₁ 18
        have hd2 := Nat.mod_add_div y₂ 18
        omega
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_range] at hz
        have hz5 : z % 6 = 5 := mod768Supp_imp_mod6_five_45a (by omega) hz.2
        have hP6 : P = 6 * 3 ^ k := by dsimp [P]; rw [pow_succ]; ring
        -- Solve `r_x + 12 * t ≡ z (mod 6 * 3^k)` via `d6 := (z + 2 * P - r_x) / 6`!
        have h2P_ge : r_x ≤ 2 * P := by
          have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
          rcases hrx with rfl | rfl <;> omega
        let d6 : ℕ := (z + 2 * P - r_x) / 6
        have hd6_spec : z + 2 * P - r_x = 6 * d6 := by
          have hPmod6 : P % 6 = 0 := by rw [hP6]; omega
          rcases hrx with rfl | rfl <;> omega
        have hcop : Nat.Coprime 2 (3 ^ k) := (by decide : Nat.Coprime 2 3).pow_right k
        let t_z : ZMod (3 ^ k) := (2 : ZMod (3 ^ k))⁻¹ * (d6 : ZMod (3 ^ k))
        let t : ℕ := t_z.val
        have ht_lt : t < 3 ^ k := t_z.val_lt
        have h2t_mod : (2 * t) % 3 ^ k = d6 % 3 ^ k := by
          have hunit : IsUnit (2 : ZMod (3 ^ k)) := (ZMod.isUnit_iff_coprime 2 (3 ^ k)).mpr hcop
          have h2inv : (2 : ZMod (3 ^ k)) * (2 : ZMod (3 ^ k))⁻¹ = 1 :=
            ZMod.mul_inv_of_unit 2 hunit
          have hz_eq : ((2 * t : ℕ) : ZMod (3 ^ k)) = (d6 : ZMod (3 ^ k)) := by
            rw [Nat.cast_mul, show (t : ZMod (3 ^ k)) = t_z by exact ZMod.natCast_zmod_val t_z]
            dsimp [t_z]
            rw [← mul_assoc, h2inv, one_mul]
          exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz_eq
        have h12t_mod : (r_x + 12 * t) % P = z := by
          have h1 : (12 * t) % P = (6 * d6) % P := by
            rw [hP6, show 12 * t = 6 * (2 * t) by ring, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h2t_mod]
          have hzm1 : ((12 * t : ℕ) : ZMod P) = ((6 * d6 : ℕ) : ZMod P) :=
            (ZMod.natCast_eq_natCast_iff' _ _ P).mpr h1
          have hzm2 : ((r_x + 12 * t : ℕ) : ZMod P) = ((r_x + 6 * d6 : ℕ) : ZMod P) := by
            simp only [Nat.cast_add, hzm1]
          have hr_add : r_x + 6 * d6 = z + 2 * P := by omega
          rw [hr_add] at hzm2
          have hmod_eq := (ZMod.natCast_eq_natCast_iff' _ _ P).mp hzm2
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz.1] at hmod_eq
          exact hmod_eq
        refine ⟨r_y + 18 * t, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          have hdiv_t : (r_y + 18 * t) / 18 = t := by
            rw [Nat.add_mul_div_left _ _ (by decide : 0 < 18), Nat.div_eq_of_lt hry, zero_add]
          have hmod_ry : (r_y + 18 * t) % 18 = r_y := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hry]
          refine ⟨by omega, hmod_ry, ?_⟩
          rw [hdiv_t, ← mod768Supp_mod_eq_45a (by omega), h12t_mod]
          exact hz.2
        · have hdiv_t : (r_y + 18 * t) / 18 = t := by
            rw [Nat.add_mul_div_left _ _ (by decide : 0 < 18), Nat.div_eq_of_lt hry, zero_add]
          rw [hdiv_t, h12t_mod]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hc11 := hbij 11 5 (by omega) (Or.inl rfl)
    have hc17 := hbij 17 11 (by omega) (Or.inr rfl)
    rw [hc11, hc17, hih]
    change 2 ^ k + 2 ^ k = 2 ^ (k + 1)
    rw [pow_succ']; ring

/-- Exact `L^1` increment on period `2 · 3^{n + 1}`:
`(1 / (2 · 3^{n + 1})) * ∑_{y < 2 · 3^{n + 1}} |ρ_{n + 1}^*(y) - ρ_n^*(y)| = 1 / 3` for EVERY `n ≥ 1`. -/
private lemma mod768Density_l1_increment_45a {n : ℕ} (hn : 1 ≤ n) :
    (1 / ((2 * 3 ^ (n + 1) : ℕ) : ℝ)) *
      ∑ y ∈ Finset.range (2 * 3 ^ (n + 1)), |mod768Density (n + 1) y - mod768Density n y| =
    1 / 3 := by
  let P := 2 * 3 ^ n
  let Q := 2 * 3 ^ (n + 1)
  have hQ3P : Q = 3 * P := by dsimp [P, Q]; rw [pow_succ]; ring
  let A : Finset ℕ := (Finset.range Q).filter (mod768Supp (n + 1))
  let B : Finset ℕ := (Finset.range Q).filter (mod768Supp n)
  have hAB : A ⊆ B := by
    intro y hy
    simp only [A, B, Finset.mem_filter, Finset.mem_range] at hy ⊢
    exact ⟨hy.1, mod768Supp_mono_45a hn hy.2⟩
  have hcardA : A.card = 2 ^ n := by
    simpa [A, Q] using mod768Supp_card_45a (n := n + 1) (by omega)
  have hcardB : B.card = 3 * 2 ^ (n - 1) := by
    -- Partition `Finset.range (3 * P)` into 3 blocks of length `P` using `P`-periodicity of `mod768Supp n`!
    let block (i : ℕ) : Finset ℕ := (Finset.range P).image (fun r => r + i * P)
    have hcard_block : ∀ i : ℕ, ((block i).filter (mod768Supp n)).card = 2 ^ (n - 1) := by
      intro i
      have hcard_base := mod768Supp_card_45a hn
      rw [← hcard_base]
      refine Finset.card_bij (fun y _ => y % P) ?_ ?_ ?_
      · intro y hy
        simp only [block, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hy ⊢
        rcases hy.1 with ⟨r, hr, rfl⟩
        refine ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]; exact hr, ?_⟩
        exact (mod768Supp_mod_eq_45a hn _).mpr hy.2
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [block, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hy₁ hy₂
        rcases hy₁.1 with ⟨r₁, hr₁, rfl⟩
        rcases hy₂.1 with ⟨r₂, hr₂, rfl⟩
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₁,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₂] at heq
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        refine ⟨r + i * P, ?_, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr.1]⟩
        simp only [block, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
        refine ⟨⟨r, hr.1, rfl⟩, ?_⟩
        rw [← mod768Supp_mod_eq_45a hn, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr.1]
        exact hr.2
    have hB_eq : B = ((block 0).filter (mod768Supp n)) ∪ ((block 1).filter (mod768Supp n)) ∪
        ((block 2).filter (mod768Supp n)) := by
      ext y
      simp only [B, block, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hyQ, hsy⟩
        have hP_pos : 0 < P := by positivity
        have hdiv_lt : y / P < 3 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hQ3P]; exact hyQ)
        have hdecomp : y % P + (y / P) * P = y := by
          rw [mul_comm]; exact Nat.mod_add_div y P
        have hq : y / P = 0 ∨ y / P = 1 ∨ y / P = 2 := by
          rcases Nat.eq_zero_or_pos (y / P) with h0 | hpos
          · exact Or.inl h0
          · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
            · exact Or.inr (Or.inl h1.symm)
            · exact Or.inr (Or.inr (by linarith))
        rcases hq with h0 | h1 | h2
        · exact Or.inl (Or.inl ⟨⟨y % P, Nat.mod_lt _ hP_pos, by rw [h0] at hdecomp; exact hdecomp⟩, hsy⟩)
        · exact Or.inl (Or.inr ⟨⟨y % P, Nat.mod_lt _ hP_pos, by rw [h1] at hdecomp; exact hdecomp⟩, hsy⟩)
        · exact Or.inr ⟨⟨y % P, Nat.mod_lt _ hP_pos, by rw [h2] at hdecomp; exact hdecomp⟩, hsy⟩
      · rintro ((⟨⟨r, hr, rfl⟩, hsy⟩ | ⟨⟨r, hr, rfl⟩, hsy⟩) | ⟨⟨r, hr, rfl⟩, hsy⟩) <;>
          exact ⟨by omega, hsy⟩
    have hd01 : Disjoint ((block 0).filter (mod768Supp n)) ((block 1).filter (mod768Supp n)) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [block, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at h1 h2
      rcases h1.1 with ⟨r₁, hr₁, rfl⟩; rcases h2.1 with ⟨r₂, hr₂, heq⟩; omega
    have hd012 : Disjoint (((block 0).filter (mod768Supp n)) ∪ ((block 1).filter (mod768Supp n)))
        ((block 2).filter (mod768Supp n)) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [block, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at h1 h2
      rcases h2.1 with ⟨r₂, hr₂, h2eq⟩
      rcases h1 with ⟨⟨r₁, hr₁, rfl⟩, _⟩ | ⟨⟨r₁, hr₁, rfl⟩, _⟩ <;> omega
    rw [hB_eq, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      hcard_block 0, hcard_block 1, hcard_block 2]
    ring
  have hcardBA : (B \ A).card = 2 ^ (n - 1) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB, hcardB, hcardA]
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Nat.succ_sub_one, pow_succ']
    omega
  -- Evaluate `∑_{y < Q} |ρ_{n+1}^*(y) - ρ_n^*(y)| = 2 · 3^n`!
  have hsum_eq : ∑ y ∈ Finset.range Q, |mod768Density (n + 1) y - mod768Density n y| =
      2 * (3 : ℝ) ^ n := by
    have hsub_B : B ⊆ Finset.range Q := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub_B (fun y hy hnotB => by
      have hnotS : ¬ mod768Supp n y := fun hs => hnotB (Finset.mem_filter.mpr ⟨hy, hs⟩)
      have hnotS1 : ¬ mod768Supp (n + 1) y := fun hs => hnotS (mod768Supp_mono_45a hn hs)
      rw [mod768Density_closed_form_45a (by omega), mod768Density_closed_form_45a hn]
      simp [hnotS, hnotS1])]
    rw [← Finset.sum_sdiff hAB]
    have hsum_A : ∑ y ∈ A, |mod768Density (n + 1) y - mod768Density n y| = (3 : ℝ) ^ n := by
      have hterm : ∀ y ∈ A, |mod768Density (n + 1) y - mod768Density n y| = ((3 : ℝ) / 2) ^ n := by
        intro y hy
        have hs1 : mod768Supp (n + 1) y := (Finset.mem_filter.mp hy).2
        have hs0 : mod768Supp n y := mod768Supp_mono_45a hn hs1
        rw [mod768Density_closed_form_45a (by omega), mod768Density_closed_form_45a hn]
        simp only [hs1, hs0, ↓reduceIte, Nat.add_sub_cancel]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simp only [Nat.succ_sub_one]
        have hdiff : 3 * ((3 : ℝ) / 2) ^ (k + 1) - 3 * ((3 : ℝ) / 2) ^ k = ((3 : ℝ) / 2) ^ (k + 1) := by
          rw [pow_succ]; ring
        rw [hdiff, abs_of_pos (by positivity)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcardA, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, div_pow]
      field_simp
    have hsum_BA : ∑ y ∈ B \ A, |mod768Density (n + 1) y - mod768Density n y| = (3 : ℝ) ^ n := by
      have hterm : ∀ y ∈ B \ A, |mod768Density (n + 1) y - mod768Density n y| =
          3 * ((3 : ℝ) / 2) ^ (n - 1) := by
        intro y hy
        have hmemB := (Finset.mem_sdiff.mp hy).1
        have hnotA := (Finset.mem_sdiff.mp hy).2
        have hs0 : mod768Supp n y := (Finset.mem_filter.mp hmemB).2
        have hs1 : ¬ mod768Supp (n + 1) y := fun hs =>
          hnotA (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmemB).1, hs⟩)
        rw [mod768Density_closed_form_45a (by omega), mod768Density_closed_form_45a hn]
        simp only [hs1, hs0, ↓reduceIte, zero_sub, abs_neg]
        exact abs_of_pos (by positivity)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcardBA, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, div_pow]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp only [Nat.succ_sub_one, pow_succ]
      field_simp
    rw [hsum_BA, hsum_A]; ring
  rw [hsum_eq]
  push_cast [Q]
  rw [pow_succ]
  have h3ne : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h3ne]

/-- **Pillar 1 Flagship (`mod768_periodic_escaping_map`):**
The explicit 8-row mod-768 periodic odd-integer map `U_* = mod768Map` satisfies:
1. Every odd integer belongs to a unique arithmetic-progression class in `mod768Classes`
   (`384` odd residues mod `768`), with `1 ≤ d(x) ≤ 1939`, `d(x) ≡ 1 (mod 6)`,
   `2^{a(x)} U_*(x) = 3 x + d(x)`, and `U_*(x) ≡ 5 (mod 6)`;
2. Exact uniform-input mean valuation `∑_{x < 768 odd} a(x) = 768` (`mean = 2`);
3. Every `x ≡ 5 (mod 6)` has `a(x) = 1`, hence EVERY odd orbit escapes exponentially:
   `U_*^n(x) ≥ (3 / 2)^{n - 1} U_*(x) → ∞`;
4. Canonical first density `ρ_1^*(y) = 3` if `y ≡ 5 (mod 6)` else `0`, exact `2 · 3^n`-periodicity
   of `ρ_n^*` for every `n ≥ 1`, and constant non-summable `L^1` increment
   `(1 / (2 · 3^{n+1})) ∑_{y < 2 · 3^{n+1}} |ρ_{n+1}^*(y) - ρ_n^*(y)| = 1 / 3`. -/
theorem mod768_periodic_escaping_map :
    (∀ x : ℕ, x % 2 = 1 →
      (∀ c ∈ mod768Classes, x % (6 * 2 ^ c.1) = c.2.2 ↔ c = mod768Class x) ∧
      mod768Class x ∈ mod768Classes ∧
      1 ≤ mod768Defect x ∧ mod768Defect x ≤ 1939 ∧ mod768Defect x % 6 = 1 ∧
      2 ^ mod768Val x * mod768Map x = 3 * x + mod768Defect x ∧
      mod768Map x % 6 = 5) ∧
    (((Finset.range 768).filter (fun x => x % 2 = 1)).card = 384 ∧
      (∑ x ∈ (Finset.range 768).filter (fun x => x % 2 = 1), mod768Val x) = 768) ∧
    ((∀ x : ℕ, x % 6 = 5 → mod768Val x = 1) ∧
      (∀ x : ℕ, x % 2 = 1 →
        (∀ n : ℕ, 1 ≤ n → ((3 : ℝ) / 2) ^ (n - 1) * (mod768Map x : ℝ) ≤ (mod768Iter n x : ℝ)) ∧
        Tendsto (fun n : ℕ => (mod768Iter n x : ℝ)) atTop atTop)) ∧
    ((∀ y : ℕ, mod768Density 1 y = if y % 6 = 5 then 3 else 0) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ y : ℕ, mod768Density n (y + 2 * 3 ^ n) = mod768Density n y) ∧
      (∀ n : ℕ, 1 ≤ n →
        (1 / ((2 * 3 ^ (n + 1) : ℕ) : ℝ)) *
          ∑ y ∈ Finset.range (2 * 3 ^ (n + 1)), |mod768Density (n + 1) y - mod768Density n y| =
        1 / 3)) := by
  refine ⟨fun x hx => ?_, mod768_count_and_sum_val_45a,
    ⟨fun x hx => (mod768_mod6_five_step_45a hx).1, fun x hx =>
      ⟨fun n hn => ((mod768_universal_escape_45a hx).1 n hn).2,
       (mod768_universal_escape_45a hx).2⟩⟩,
    ⟨mod768Density_one_45a, fun n hn y => ?_, fun n hn => mod768Density_l1_increment_45a hn⟩⟩
  · have hsp := mod768_pointwise_spec_45a hx
    exact ⟨mod768_unique_class_45a hx, hsp.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1,
      hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2⟩
  · rw [mod768Density_closed_form_45a hn, mod768Density_closed_form_45a hn]
    simp only [mod768Supp_periodic_45a hn]

end Pillar1Mod768

/-! ## Section 2: Pillar 2 — Harmonic Rigidity Theorem Forcing `d(x) ≡ 1` -/

section Pillar2HarmonicRigidity

/-- Canonical first density `ρ_1^*(y) = ∑_{x odd, U_*(x) = y} (3 / 2^{a(x)})` of an odd-integer
perturbation `U_*(x) = (3 x + d(x)) / 2^{a(x)}`. -/
noncomputable def periodicFirstDensity (a d : ℕ → ℕ) (y : ℕ) : ℝ :=
  ∑' x : ℕ, if Odd x ∧ (3 * x + d x) / 2 ^ a x = y then (3 : ℝ) / (2 : ℝ) ^ a x else 0

/-- Elementary logarithm step sandwich: `1 / (u + 1) ≤ log((u + 1) / u) ≤ 1 / u` for `u > 0`. -/
private lemma inv_le_log_div_le_inv_45a {u : ℝ} (hu : 0 < u) :
    1 / (u + 1) ≤ Real.log ((u + 1) / u) ∧ Real.log ((u + 1) / u) ≤ 1 / u := by
  have hu1 : 0 < u + 1 := by linarith
  constructor
  · have h1 : Real.log (u / (u + 1)) ≤ -1 / (u + 1) := by
      have hexp := Real.log_le_sub_one_of_pos (div_pos hu hu1)
      have hrew : u / (u + 1) - 1 = -1 / (u + 1) := by field_simp [hu1.ne']; ring
      linarith
    have hneg : Real.log ((u + 1) / u) = -Real.log (u / (u + 1)) := by
      rw [← Real.log_inv, inv_div]
    have hneg1 : -(-1 / (u + 1)) = 1 / (u + 1) := by ring
    linarith
  · have hexp := Real.log_le_sub_one_of_pos (div_pos hu1 hu)
    have hrew : (u + 1) / u - 1 = 1 / u := by field_simp [hu.ne']; ring
    linarith

/-- Elementary Riemann-sum logarithmic limit for arithmetic progressions:
`∑_{m = N}^{k N - 1} 1 / (P m + c) → (log k) / P` for every `P ≥ 1`, `c > 0`, `k ≥ 1`. -/
private lemma arith_prog_recip_block_tendsto_45a {P k : ℕ} (hP : 1 ≤ P) (hk : 1 ≤ k)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => ∑ m ∈ Finset.Ico N (k * N), (1 : ℝ) / ((P : ℝ) * (m : ℝ) + c))
      atTop (nhds (Real.log (k : ℝ) / (P : ℝ))) := by
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let b : ℝ := c / (P : ℝ)
  have hb : 0 < b := div_pos hc hPpos
  -- Upper and lower bounds via telescoping `Real.log ((m + 1 + b) / (m + b))`
  have hsqueeze : ∀ N : ℕ, 1 ≤ N →
      (Real.log (((k * N : ℕ) : ℝ) + b) - Real.log ((N : ℝ) + b)) / (P : ℝ) ≤
        (∑ m ∈ Finset.Ico N (k * N), (1 : ℝ) / ((P : ℝ) * (m : ℝ) + c)) ∧
      (∑ m ∈ Finset.Ico N (k * N), (1 : ℝ) / ((P : ℝ) * (m : ℝ) + c)) ≤
        (Real.log (((k * N : ℕ) : ℝ) + b) - Real.log ((N : ℝ) + b)) / (P : ℝ) +
          1 / ((P : ℝ) * (N : ℝ) + c) := by
    intro N hN
    have hNle : N ≤ k * N := Nat.le_mul_of_pos_left N (by omega)
    have htel : ∑ m ∈ Finset.Ico N (k * N),
          (Real.log ((m : ℝ) + 1 + b) - Real.log ((m : ℝ) + b)) =
        Real.log (((k * N : ℕ) : ℝ) + b) - Real.log ((N : ℝ) + b) := by
      have h1 := Finset.sum_Ico_sub (f := fun m : ℕ => Real.log ((m : ℝ) + b)) hNle
      refine (Finset.sum_congr rfl fun m _ => ?_).trans h1
      push_cast; rfl
    have hlog_step : ∀ m : ℕ,
        Real.log ((m : ℝ) + 1 + b) - Real.log ((m : ℝ) + b) =
        Real.log (((m : ℝ) + b + 1) / ((m : ℝ) + b)) := by
      intro m
      have hm1 : 0 < (m : ℝ) + b := by positivity
      have hm2 : 0 < (m : ℝ) + 1 + b := by positivity
      rw [← Real.log_div hm2.ne' hm1.ne']
      congr 1; ring
    have hlower : Real.log (((k * N : ℕ) : ℝ) + b) - Real.log ((N : ℝ) + b) ≤
        ∑ m ∈ Finset.Ico N (k * N), (1 : ℝ) / ((m : ℝ) + b) := by
      rw [← htel]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [hlog_step m]
      exact (inv_le_log_div_le_inv_45a (by positivity : 0 < (m : ℝ) + b)).2
    have hupper : ∑ m ∈ Finset.Ico N (k * N), (1 : ℝ) / ((m : ℝ) + b) ≤
        (Real.log (((k * N : ℕ) : ℝ) + b) - Real.log ((N : ℝ) + b)) + 1 / ((N : ℝ) + b) := by
      have hshift : ∑ m ∈ Finset.Ico N (k * N), (1 : ℝ) / ((m : ℝ) + b) =
          1 / ((N : ℝ) + b) + ∑ m ∈ Finset.Ico N (k * N), (1 : ℝ) / ((m : ℝ) + b + 1) -
            1 / (((k * N : ℕ) : ℝ) + b) := by
        have htel2 := Finset.sum_Ico_sub (f := fun m : ℕ => (1 : ℝ) / ((m : ℝ) + b)) hNle
        have hrew : ∑ m ∈ Finset.Ico N (k * N), (1 / ((m : ℝ) + b) - 1 / ((m : ℝ) + b + 1)) =
            1 / ((N : ℝ) + b) - 1 / (((k * N : ℕ) : ℝ) + b) := by
          have hneg : ∑ m ∈ Finset.Ico N (k * N), (1 / (((m + 1 : ℕ) : ℝ) + b) - 1 / ((m : ℝ) + b)) =
              1 / (((k * N : ℕ) : ℝ) + b) - 1 / ((N : ℝ) + b) := htel2
          have hcongr : ∑ m ∈ Finset.Ico N (k * N), (1 / ((m : ℝ) + b) - 1 / ((m : ℝ) + b + 1)) =
              -(∑ m ∈ Finset.Ico N (k * N), (1 / (((m + 1 : ℕ) : ℝ) + b) - 1 / ((m : ℝ) + b))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            push_cast; ring
          linarith
        rw [Finset.sum_sub_distrib] at hrew
        linarith
      have hbd : ∑ m ∈ Finset.Ico N (k * N), (1 : ℝ) / ((m : ℝ) + b + 1) ≤
          Real.log (((k * N : ℕ) : ℝ) + b) - Real.log ((N : ℝ) + b) := by
        rw [← htel]
        refine Finset.sum_le_sum fun m _ => ?_
        rw [hlog_step m]
        exact (inv_le_log_div_le_inv_45a (by positivity : 0 < (m : ℝ) + b)).1
      have hpos_end : 0 ≤ 1 / (((k * N : ℕ) : ℝ) + b) := by positivity
      linarith
    have hscale : ∑ m ∈ Finset.Ico N (k * N), (1 : ℝ) / ((P : ℝ) * (m : ℝ) + c) =
        (∑ m ∈ Finset.Ico N (k * N), (1 : ℝ) / ((m : ℝ) + b)) / (P : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [b]; field_simp [hPpos.ne']
    have hscale1 : 1 / ((P : ℝ) * (N : ℝ) + c) = (1 / ((N : ℝ) + b)) / (P : ℝ) := by
      dsimp [b]; field_simp [hPpos.ne']
    rw [hscale, hscale1]
    constructor
    · exact div_le_div_of_nonneg_right hlower hPpos.le
    · rw [← add_div]; exact div_le_div_of_nonneg_right hupper hPpos.le
  -- Both bounds converge to `Real.log k / P`
  have hlog_lim : Tendsto (fun N : ℕ =>
      (Real.log (((k * N : ℕ) : ℝ) + b) - Real.log ((N : ℝ) + b)) / (P : ℝ))
      atTop (nhds (Real.log (k : ℝ) / (P : ℝ))) := by
    have hratio : Tendsto (fun N : ℕ => (((k * N : ℕ) : ℝ) + b) / ((N : ℝ) + b))
        atTop (nhds (k : ℝ)) := by
      have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have hnum : Tendsto (fun N : ℕ => (k : ℝ) + b * (1 / (N : ℝ))) atTop (nhds ((k : ℝ) + b * 0)) :=
        tendsto_const_nhds.add (hinv.const_mul b)
      have hden : Tendsto (fun N : ℕ => (1 : ℝ) + b * (1 / (N : ℝ))) atTop (nhds ((1 : ℝ) + b * 0)) :=
        tendsto_const_nhds.add (hinv.const_mul b)
      have hq := hnum.div hden (by norm_num)
      simp only [mul_zero, add_zero, div_one] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      simp only [Pi.div_apply]
      push_cast; field_simp [hNpos.ne']
    have hlog := (Real.continuousAt_log hkpos.ne').tendsto.comp hratio
    have hdiv := hlog.div_const (P : ℝ)
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h1 : (0 : ℝ) < ((k * N : ℕ) : ℝ) + b := by positivity
    have h2 : (0 : ℝ) < (N : ℝ) + b := by positivity
    simp only [Function.comp_apply, Real.log_div h1.ne' h2.ne']
  have herr_lim : Tendsto (fun N : ℕ => (1 : ℝ) / ((P : ℝ) * (N : ℝ) + c)) atTop (nhds 0) := by
    have hmul0 : Tendsto (fun N : ℕ => 1 / (P : ℝ) * (1 / (N : ℝ))) atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / (P : ℝ))
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity)
      (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩) hmul0
    · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      calc (1 : ℝ) / ((P : ℝ) * (N : ℝ) + c)
          ≤ 1 / ((P : ℝ) * (N : ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = 1 / (P : ℝ) * (1 / (N : ℝ)) := by ring
  have hupper_lim : Tendsto (fun N : ℕ =>
      (Real.log (((k * N : ℕ) : ℝ) + b) - Real.log ((N : ℝ) + b)) / (P : ℝ) +
        1 / ((P : ℝ) * (N : ℝ) + c)) atTop (nhds (Real.log (k : ℝ) / (P : ℝ))) := by
    simpa only [add_zero] using hlog_lim.add herr_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog_lim hupper_lim
    (eventually_atTop.mpr ⟨1, fun N hN => (hsqueeze N hN).1⟩)
    (eventually_atTop.mpr ⟨1, fun N hN => (hsqueeze N hN).2⟩)

/-- Exact finite harmonic identity `4 C_{4K} - 2 B_{2K} = A_K + C_K` yielding the Collatz
baseline `∑_{j < M} (1/(6j+1) + 2/(6j+5) - 3/(6j+4)) → log 2` without digamma functions. -/
private lemma collatz_harmonic_baseline_tendsto_log2_45a :
    Tendsto (fun M : ℕ =>
      ∑ j ∈ Finset.range M,
        ((1 : ℝ) / (6 * (j : ℝ) + 1) + 2 / (6 * (j : ℝ) + 5) - 3 / (6 * (j : ℝ) + 4)))
      atTop (nhds (Real.log 2)) := by
  let A : ℕ → ℝ := fun K => ∑ j ∈ Finset.range K, (1 : ℝ) / (6 * (j : ℝ) + 1)
  let B : ℕ → ℝ := fun K => ∑ j ∈ Finset.range K, (1 : ℝ) / (6 * (j : ℝ) + 5)
  let C : ℕ → ℝ := fun K => ∑ j ∈ Finset.range K, (1 : ℝ) / (6 * (j : ℝ) + 4)
  -- Split `Finset.range (2 * K)` into even `2 * k` and odd `2 * k + 1`
  have hsplit : ∀ (f : ℕ → ℝ) (K : ℕ),
      ∑ j ∈ Finset.range (2 * K), f j =
        (∑ k ∈ Finset.range K, f (2 * k)) + ∑ k ∈ Finset.range K, f (2 * k + 1) := by
    intro f K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have hidentity : ∀ K : ℕ, 4 * C (4 * K) - 2 * B (2 * K) = A K + C K := by
    intro K
    -- Step 1: `2 * C (2 * K) = (∑_{k < K} 1 / (6 k + 2)) + B K`
    have h1 : ∀ M : ℕ, 2 * C (2 * M) =
        (∑ k ∈ Finset.range M, (1 : ℝ) / (6 * (k : ℝ) + 2)) + B M := by
      intro M
      dsimp [C, B]
      rw [hsplit _ M, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_; push_cast; field_simp; ring
      · refine Finset.sum_congr rfl fun k _ => ?_; push_cast; field_simp; ring
    -- Step 2: `2 * ∑_{k < 2 K} 1 / (6 k + 2) = A K + C K`
    have h2 : 2 * (∑ k ∈ Finset.range (2 * K), (1 : ℝ) / (6 * (k : ℝ) + 2)) = A K + C K := by
      dsimp [A, C]
      rw [hsplit _ K, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_; push_cast; field_simp
      · refine Finset.sum_congr rfl fun k _ => ?_; push_cast; field_simp; ring
    have h1' := h1 (2 * K)
    rw [show 2 * (2 * K) = 4 * K by ring] at h1'
    linarith
  have hrew : ∀ M : ℕ,
      (∑ j ∈ Finset.range M,
        ((1 : ℝ) / (6 * (j : ℝ) + 1) + 2 / (6 * (j : ℝ) + 5) - 3 / (6 * (j : ℝ) + 4))) =
      4 * (∑ j ∈ Finset.Ico M (4 * M), (1 : ℝ) / (6 * (j : ℝ) + 4)) -
      2 * (∑ j ∈ Finset.Ico M (2 * M), (1 : ℝ) / (6 * (j : ℝ) + 5)) := by
    intro M
    have hsum : (∑ j ∈ Finset.range M,
        ((1 : ℝ) / (6 * (j : ℝ) + 1) + 2 / (6 * (j : ℝ) + 5) - 3 / (6 * (j : ℝ) + 4))) =
        A M + 2 * B M - 3 * C M := by
      dsimp [A, B, C]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun j _ => by ring
    have hCdiff : C (4 * M) - C M = ∑ j ∈ Finset.Ico M (4 * M), (1 : ℝ) / (6 * (j : ℝ) + 4) := by
      dsimp [C]
      have := Finset.sum_range_add_sum_Ico (f := fun j : ℕ => (1 : ℝ) / (6 * (j : ℝ) + 4))
        (by omega : M ≤ 4 * M)
      linarith
    have hBdiff : B (2 * M) - B M = ∑ j ∈ Finset.Ico M (2 * M), (1 : ℝ) / (6 * (j : ℝ) + 5) := by
      dsimp [B]
      have := Finset.sum_range_add_sum_Ico (f := fun j : ℕ => (1 : ℝ) / (6 * (j : ℝ) + 5))
        (by omega : M ≤ 2 * M)
      linarith
    linarith [hidentity M]
  simp_rw [hrew]
  have hlim4 := (arith_prog_recip_block_tendsto_45a (P := 6) (k := 4) (by omega) (by omega)
    (c := 4) (by norm_num)).const_mul 4
  have hlim2 := (arith_prog_recip_block_tendsto_45a (P := 6) (k := 2) (by omega) (by omega)
    (c := 5) (by norm_num)).const_mul 2
  have hsub := hlim4.sub hlim2
  have hval : 4 * (Real.log (4 : ℕ) / (6 : ℕ)) - 2 * (Real.log (2 : ℕ) / (6 : ℕ)) = Real.log 2 := by
    have hlog4 : Real.log ((4 : ℕ) : ℝ) = 2 * Real.log 2 := by
      have : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    rw [hlog4]; norm_num; ring
  rw [hval] at hsub
  simpa using hsub

/-- **Pillar 2 Flagship (`harmonic_rigidity_comparison_identity` & `harmonic_rigidity_forces_collatz`):**
Let `U_*(x) = (3 x + d(x)) / 2^{a(x)}` be any `P = 2^A · 3^B`-periodic (`A, B ≥ 1`) odd-integer
perturbation with `a(x) ≥ 1`, `d(x) ≥ 1`, `d(x) ≡ 1 (mod 6)`, `6`-periodic canonical first density
`ρ_1^*(5) = t`, `ρ_1^*(1) = 3 - t`, `ρ_1^*(3) = 0`, and uniform mean valuation `E[a] = 2`.
Then:
1. Both infinite series converge absolutely and satisfy the exact harmonic comparison identity:
   `(t - 2) * ∑'_{j : ℕ} (1 / (6 * j + 1 : ℝ) - 1 / (6 * j + 5 : ℝ)) = ∑'_{x : ℕ} (if Odd x then 1 / (x + 1/3 : ℝ) - 1 / (x + d x / 3 : ℝ) else 0)`.
2. Necessarily `2 ≤ t`, and if `t = 2` (`ρ_1^* = ρ_1`), then `∀ x, Odd x → d x = 1` identically! -/
theorem harmonic_rigidity_forces_collatz
    {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (a d : ℕ → ℕ) (t : ℝ)
    (_ha_pos : ∀ x : ℕ, Odd x → 1 ≤ a x)
    (hd_ge : ∀ x : ℕ, Odd x → 1 ≤ d x)
    (_hd_mod6 : ∀ x : ℕ, Odd x → d x % 6 = 1)
    (hdiv : ∀ x : ℕ, Odd x → 2 ^ a x ∣ 3 * x + d x ∧ Odd ((3 * x + d x) / 2 ^ a x))
    (hper : ∀ x : ℕ, Odd x → a (x + 2 ^ A * 3 ^ B) = a x ∧ d (x + 2 ^ A * 3 ^ B) = d x)
    (hmean : (∑ r ∈ (Finset.range (2 ^ A * 3 ^ B)).filter (fun x => x % 2 = 1), (a r : ℝ)) /
      (((2 ^ A * 3 ^ B) / 2 : ℕ) : ℝ) = 2)
    (hrho1 : ∀ y : ℕ, periodicFirstDensity a d y =
      if y % 6 = 5 then t else if y % 6 = 1 then 3 - t else 0) :
    (Summable (fun j : ℕ => (1 : ℝ) / (6 * (j : ℝ) + 1) - 1 / (6 * (j : ℝ) + 5)) ∧
     Summable (fun x : ℕ =>
       if Odd x then (1 : ℝ) / ((x : ℝ) + 1 / 3) - 1 / ((x : ℝ) + (d x : ℝ) / 3) else 0) ∧
     (t - 2) * (∑' j : ℕ, ((1 : ℝ) / (6 * (j : ℝ) + 1) - 1 / (6 * (j : ℝ) + 5))) =
       ∑' x : ℕ, (if Odd x then (1 : ℝ) / ((x : ℝ) + 1 / 3) - 1 / ((x : ℝ) + (d x : ℝ) / 3) else 0)) ∧
    2 ≤ t ∧
    (t = 2 → ∀ x : ℕ, Odd x → d x = 1) := by
  let P : ℕ := 2 ^ A * 3 ^ B
  have hP_even : 2 ∣ P := by
    dsimp [P]
    obtain ⟨A', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A ≠ 0)
    rw [pow_succ', mul_assoc]; exact dvd_mul_right 2 _
  have hP_dvd6 : 6 ∣ P := by
    dsimp [P]
    obtain ⟨A', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A ≠ 0)
    obtain ⟨B', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0)
    refine ⟨2 ^ A' * 3 ^ B', ?_⟩
    rw [pow_succ', pow_succ']; ring
  have hP_pos : 0 < P := by dsimp [P]; positivity
  have hP_half : 2 * (P / 2) = P := Nat.mul_div_cancel' hP_even
  have hP_half_pos : 0 < P / 2 := by omega
  -- Periodicity implies `a (r + m * P) = a r` and `d (r + m * P) = d r` for odd `r`
  have hper_mul : ∀ r m : ℕ, Odd r → a (r + m * P) = a r ∧ d (r + m * P) = d r := by
    intro r m hr
    induction m with
    | zero => simp
    | succ m ih =>
      have hodd_m : Odd (r + m * P) := by
        rcases hr with ⟨u, rfl⟩
        rcases hP_even with ⟨v, hv⟩
        exact ⟨u + m * v, by rw [hv]; ring⟩
      rw [show r + (m + 1) * P = (r + m * P) + P by ring]
      exact ⟨(hper _ hodd_m).1.trans ih.1, (hper _ hodd_m).2.trans ih.2⟩
  -- Automatic divisibility `2^{a x} ∣ P` (in fact `2^{a x + 1} ∣ P`) for every odd `x`!
  have h2a_dvd_P : ∀ x : ℕ, Odd x → 2 ^ a x ∣ P := by
    intro x hx
    have hodd_xP : Odd (x + P) := by
      rcases hx with ⟨u, rfl⟩; rcases hP_even with ⟨v, hv⟩
      exact ⟨u + v, by rw [hv]; ring⟩
    have h1 := (hdiv x hx).1
    have h2 := (hdiv (x + P) hodd_xP).1
    rw [(hper x hx).1, (hper x hx).2] at h2
    have h3P : 2 ^ a x ∣ 3 * P := by
      have heq : 3 * (x + P) + d x = (3 * x + d x) + 3 * P := by ring
      rw [heq] at h2
      exact (Nat.dvd_add_right h1).mp h2
    have hcop : Nat.Coprime (2 ^ a x) 3 := (by decide : Nat.Coprime 2 3).pow_left (a x)
    exact hcop.dvd_of_dvd_mul_left h3P
  -- Uniform bound `d x ≤ D_max` on all odd `x`
  let oddP : Finset ℕ := (Finset.range P).filter (fun x => x % 2 = 1)
  have hoddP_odd : ∀ r ∈ oddP, Odd r := by
    intro r hr; rw [Finset.mem_filter] at hr; exact Nat.odd_iff.mpr hr.2
  -- From `hmean`, `∑_{r ∈ oddP} (a r : ℝ) = P`
  have hsum_a_eq : ∑ r ∈ oddP, (a r : ℝ) = (P : ℝ) := by
    have hPh : ((P / 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hP_half_pos.ne'
    have h1 := (div_eq_iff hPh).mp hmean
    have h2 : (2 : ℝ) * ((P / 2 : ℕ) : ℝ) = (P : ℝ) := by exact_mod_cast hP_half
    linarith
  -- Helper: `x % P` is odd whenever `x` is odd
  have hmod_odd_of_odd : ∀ x : ℕ, Odd x → x % P % 2 = 1 := fun x hx => by
    rw [Nat.mod_mod_of_dvd x hP_even]; exact Nat.odd_iff.mp hx
  -- Uniform upper bound `D_max` on `d x` for all odd `x`
  let D_max : ℕ := oddP.sup d + 1
  have hd_le_D : ∀ x : ℕ, Odd x → d x ≤ D_max := by
    intro x hx
    have hmod_odd := hmod_odd_of_odd x hx
    have hmem : x % P ∈ oddP := by
      simp only [oddP, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt x hP_pos, hmod_odd⟩
    have hx_eq : x = x % P + (x / P) * P := by
      rw [mul_comm (x / P)]; exact (Nat.mod_add_div x P).symm
    have hd_eq : d x = d (x % P) := by
      conv_lhs => rw [hx_eq]
      exact (hper_mul (x % P) (x / P) (Nat.odd_iff.mpr hmod_odd)).2
    rw [hd_eq]
    exact (Finset.le_sup (f := d) hmem).trans (Nat.le_succ _)
  -- Summability of LHS series `1/(6j+1) - 1/(6j+5)` and RHS series `1/(x+1/3) - 1/(x+d x/3)`
  have hsumm_lhs : Summable (fun j : ℕ => (1 : ℝ) / (6 * (j : ℝ) + 1) - 1 / (6 * (j : ℝ) + 5)) := by
    have hp : Summable (fun j : ℕ => (4 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
      have h2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
      have hshift : Summable (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) :=
        (summable_nat_add_iff 1).mpr h2
      refine (hshift.mul_left 4).congr fun j => ?_
      push_cast; ring
    refine hp.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    · rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · have hrew : (1 : ℝ) / (6 * (j : ℝ) + 1) - 1 / (6 * (j : ℝ) + 5) =
          4 / ((6 * (j : ℝ) + 1) * (6 * (j : ℝ) + 5)) := by
        field_simp; ring
      rw [hrew]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      nlinarith
  have hsumm_rhs : Summable (fun x : ℕ =>
      if Odd x then (1 : ℝ) / ((x : ℝ) + 1 / 3) - 1 / ((x : ℝ) + (d x : ℝ) / 3) else 0) := by
    have hp : Summable (fun x : ℕ => ((D_max : ℝ) / 3) / ((x : ℝ) + 1 / 3) ^ 2) := by
      have h2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
      have hshift : Summable (fun x : ℕ => (1 : ℝ) / ((x + 1 : ℕ) : ℝ) ^ 2) :=
        (summable_nat_add_iff 1).mpr h2
      refine ((hshift.mul_left (9 * ((D_max : ℝ) / 3)))).of_nonneg_of_le (fun _ => by positivity) (fun x => ?_)
      have h1 : ((x + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * ((x : ℝ) + 1 / 3) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) x]
      have hden : (1 : ℝ) / ((x : ℝ) + 1 / 3) ^ 2 ≤ 9 * (1 / ((x + 1 : ℕ) : ℝ) ^ 2) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc ((D_max : ℝ) / 3) / ((x : ℝ) + 1 / 3) ^ 2
          = ((D_max : ℝ) / 3) * (1 / ((x : ℝ) + 1 / 3) ^ 2) := by ring
        _ ≤ ((D_max : ℝ) / 3) * (9 * (1 / ((x + 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
        _ = 9 * ((D_max : ℝ) / 3) * (1 / ((x + 1 : ℕ) : ℝ) ^ 2) := by ring
    refine hp.of_nonneg_of_le (fun x => ?_) (fun x => ?_)
    · split_ifs with hx
      · have hd1 : (1 : ℝ) ≤ (d x : ℝ) := by exact_mod_cast hd_ge x hx
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      · exact le_rfl
    · split_ifs with hx
      · have hd1 : (1 : ℝ) ≤ (d x : ℝ) := by exact_mod_cast hd_ge x hx
        have hdle : (d x : ℝ) ≤ (D_max : ℝ) := by exact_mod_cast hd_le_D x hx
        have hrew : (1 : ℝ) / ((x : ℝ) + 1 / 3) - 1 / ((x : ℝ) + (d x : ℝ) / 3) =
            (((d x : ℝ) - 1) / 3) / (((x : ℝ) + 1 / 3) * ((x : ℝ) + (d x : ℝ) / 3)) := by
          field_simp; ring
        rw [hrew]
        calc (((d x : ℝ) - 1) / 3) / (((x : ℝ) + 1 / 3) * ((x : ℝ) + (d x : ℝ) / 3))
            ≤ ((D_max : ℝ) / 3) / (((x : ℝ) + 1 / 3) * ((x : ℝ) + (d x : ℝ) / 3)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ ≤ ((D_max : ℝ) / 3) / ((x : ℝ) + 1 / 3) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      · positivity
  -- Define `S_1(N)` and `S_*(N)` at scale `Y = 3 * P * N = 6 * ((P / 2) * N)`
  let U : ℕ → ℕ := fun x => (3 * x + d x) / 2 ^ a x
  let S1 : ℕ → ℝ := fun N =>
    ∑ j ∈ Finset.range ((P / 2) * N), ((1 : ℝ) / (6 * (j : ℝ) + 1) + 2 / (6 * (j : ℝ) + 5))
  let Sstar : ℕ → ℝ := fun N =>
    ∑ y ∈ Finset.range (3 * P * N), if y = 0 then 0 else periodicFirstDensity a d y / (y : ℝ)
  -- Step A: `S1 N - Sstar N = (t - 2) * ∑_{j < (P/2) N} (1/(6j+1) - 1/(6j+5))`
  have hdiff_y : ∀ N : ℕ,
      S1 N - Sstar N =
        (t - 2) * ∑ j ∈ Finset.range ((P / 2) * N),
          ((1 : ℝ) / (6 * (j : ℝ) + 1) - 1 / (6 * (j : ℝ) + 5)) := by
    intro N
    have hSstar_eq : Sstar N =
        ∑ j ∈ Finset.range ((P / 2) * N), ((3 - t) / (6 * (j : ℝ) + 1) + t / (6 * (j : ℝ) + 5)) := by
      have h3PN : 3 * P * N = 6 * ((P / 2) * N) := by
        calc 3 * P * N = 3 * (2 * (P / 2)) * N := by rw [hP_half]
          _ = 6 * ((P / 2) * N) := by ring
      dsimp [Sstar]
      rw [h3PN]
      -- Block `Finset.range (6 * M)` into 6 residues mod 6
      have hblock6 : ∀ (f : ℕ → ℝ) (M : ℕ),
          ∑ y ∈ Finset.range (6 * M), f y =
            ∑ j ∈ Finset.range M,
              (f (6 * j) + f (6 * j + 1) + f (6 * j + 2) + f (6 * j + 3) + f (6 * j + 4) + f (6 * j + 5)) := by
        intro f M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [show 6 * (M + 1) = 6 * M + 1 + 1 + 1 + 1 + 1 + 1 by ring]
          simp only [Finset.sum_range_succ, ih]
          ring
      rw [hblock6]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h0 : (6 * j) % 6 = 0 := by omega
      have h1 : (6 * j + 1) % 6 = 1 := by omega
      have h2 : (6 * j + 2) % 6 = 2 := by omega
      have h3 : (6 * j + 3) % 6 = 3 := by omega
      have h4 : (6 * j + 4) % 6 = 4 := by omega
      have h5 : (6 * j + 5) % 6 = 5 := by omega
      simp only [hrho1, h0, h1, h2, h3, h4, h5]
      have hne1 : 6 * j + 1 ≠ 0 := by omega
      have hne2 : 6 * j + 2 ≠ 0 := by omega
      have hne3 : 6 * j + 3 ≠ 0 := by omega
      have hne4 : 6 * j + 4 ≠ 0 := by omega
      have hne5 : 6 * j + 5 ≠ 0 := by omega
      simp only [hne1, hne2, hne3, hne4, hne5, ↓reduceIte, Nat.reduceEqDiff, zero_div]
      split_ifs <;> push_cast <;> ring
    rw [hSstar_eq]
    dsimp [S1]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Step B: `S1 N - ∑_{x < P N, odd} 1 / (x + 1/3) → log 2`
  have hS1_lim : Tendsto (fun N : ℕ =>
      S1 N - ∑ x ∈ Finset.range (P * N), if Odd x then (1 : ℝ) / ((x : ℝ) + 1 / 3) else 0)
      atTop (nhds (Real.log 2)) := by
    have hodd_sum : ∀ N : ℕ,
        (∑ x ∈ Finset.range (P * N), if Odd x then (1 : ℝ) / ((x : ℝ) + 1 / 3) else 0) =
        ∑ j ∈ Finset.range ((P / 2) * N), (3 : ℝ) / (6 * (j : ℝ) + 4) := by
      intro N
      have hPN : P * N = 2 * ((P / 2) * N) := by
        calc P * N = (2 * (P / 2)) * N := by rw [hP_half]
          _ = 2 * ((P / 2) * N) := by ring
      rw [hPN]
      have hsplit2 : ∀ (f : ℕ → ℝ) (M : ℕ),
          ∑ x ∈ Finset.range (2 * M), f x =
            ∑ j ∈ Finset.range M, (f (2 * j) + f (2 * j + 1)) := by
        intro f M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, Finset.sum_range_succ]
          ring
      rw [hsplit2]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hev : ¬ Odd (2 * j) := by simp
      have hod : Odd (2 * j + 1) := ⟨j, rfl⟩
      simp only [hev, hod, ↓reduceIte, zero_add]
      push_cast; field_simp; ring
    have hrew : ∀ N : ℕ,
        S1 N - (∑ x ∈ Finset.range (P * N), if Odd x then (1 : ℝ) / ((x : ℝ) + 1 / 3) else 0) =
        ∑ j ∈ Finset.range ((P / 2) * N),
          ((1 : ℝ) / (6 * (j : ℝ) + 1) + 2 / (6 * (j : ℝ) + 5) - 3 / (6 * (j : ℝ) + 4)) := by
      intro N
      rw [hodd_sum N]
      dsimp [S1]
      rw [← Finset.sum_sub_distrib]
    simp_rw [hrew]
    have hmul_top : Tendsto (fun N : ℕ => (P / 2) * N) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b; refine ⟨b, fun n hn => by nlinarith⟩
    exact collatz_harmonic_baseline_tendsto_log2_45a.comp hmul_top
  -- Step C: Exact finite rearrangement of `Sstar N` over `x = r + P m` (`r ∈ oddP`, `U x < 3 P N`)
  have hSstar_x_eq : ∀ N : ℕ,
      Sstar N = ∑ r ∈ oddP,
        ∑ m ∈ (Finset.range (2 ^ a r * N)).filter (fun m => U (r + m * P) < 3 * P * N),
          (1 : ℝ) / (((r + m * P : ℕ) : ℝ) + (d r : ℝ) / 3) := by
    intro N
    -- First show `U x ≥ 1` for odd `x` and `2^a x * U x = 3 x + d x`
    have hU_spec : ∀ x : ℕ, Odd x → 2 ^ a x * U x = 3 * x + d x ∧ 1 ≤ U x := by
      intro x hx
      have hdv := hdiv x hx
      have hmul : 2 ^ a x * U x = 3 * x + d x := Nat.mul_div_cancel' hdv.1
      have hoddU : U x % 2 = 1 := Nat.odd_iff.mp hdv.2
      exact ⟨hmul, by omega⟩
    -- Bound on preimages: if `Odd x` and `U x < 3 * P * N`, then `x < P * (2 ^ a x * N)`!
    have hx_bound : ∀ x : ℕ, Odd x → U x < 3 * P * N → x < 2 ^ a x * P * N := by
      intro x hx hlt
      have hmul := (hU_spec x hx).1
      have hd1 := hd_ge x hx
      have h3x : 3 * x + 1 ≤ 2 ^ a x * U x := by omega
      have h2a_pos : 0 < 2 ^ a x := by positivity
      have hlt2 : 2 ^ a x * U x < 2 ^ a x * (3 * P * N) := Nat.mul_lt_mul_of_pos_left hlt h2a_pos
      have : 3 * x < 3 * (2 ^ a x * P * N) := by linarith
      omega
    -- Rewrite `Sstar N` using `periodicFirstDensity a d y / y = ∑_{x odd, U x = y} 1 / (x + d x / 3)`
    let M_cap : ℕ := P * (P * N) + 1
    have h2a_le_P : ∀ x : ℕ, Odd x → 2 ^ a x ≤ P := fun x hx =>
      Nat.le_of_dvd hP_pos (h2a_dvd_P x hx)
    have hterm_y : ∀ y ∈ Finset.range (3 * P * N),
        (if y = 0 then (0 : ℝ) else periodicFirstDensity a d y / (y : ℝ)) =
        ∑ x ∈ Finset.range M_cap,
          if Odd x ∧ U x = y then (1 : ℝ) / ((x : ℝ) + (d x : ℝ) / 3) else 0 := by
      intro y hy
      rw [Finset.mem_range] at hy
      by_cases hy0 : y = 0
      · subst hy0
        simp only [↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with h
        · exfalso; have := (hU_spec x h.1).2; omega
        · rfl
      · simp only [hy0, ↓reduceIte]
        unfold periodicFirstDensity
        rw [tsum_eq_sum (s := Finset.range M_cap) fun x hx => ?_]
        · rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs with h
          · have hmul : (2 : ℝ) ^ a x * (y : ℝ) = 3 * (x : ℝ) + (d x : ℝ) := by
              have hnat := (hU_spec x h.1).1
              have hUy : U x = y := h.2
              rw [hUy] at hnat
              exact_mod_cast hnat
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ a x := by positivity
            have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
            have hden : (x : ℝ) + (d x : ℝ) / 3 ≠ 0 := by
              have := hd_ge x h.1; positivity
            rw [div_div, div_eq_div_iff (by positivity) hden]
            linarith
          · simp
        · rw [Finset.mem_range] at hx
          split_ifs with h
          · exfalso
            have hUy : U x = y := h.2
            have hlt := hx_bound x h.1 (by rw [hUy]; exact hy)
            have h2le := h2a_le_P x h.1
            have : 2 ^ a x * P * N ≤ P * P * N := by
              have := Nat.mul_le_mul_right (P * N) h2le
              simpa [mul_assoc] using this
            dsimp [M_cap] at hx; nlinarith
          · rfl
    dsimp [Sstar]
    rw [Finset.sum_congr rfl hterm_y, Finset.sum_comm]
    have hinner : ∀ x ∈ Finset.range M_cap,
        (∑ y ∈ Finset.range (3 * P * N),
          if Odd x ∧ U x = y then (1 : ℝ) / ((x : ℝ) + (d x : ℝ) / 3) else 0) =
        if Odd x ∧ U x < 3 * P * N then (1 : ℝ) / ((x : ℝ) + (d x : ℝ) / 3) else 0 := by
      intro x _
      by_cases hcond : Odd x ∧ U x < 3 * P * N
      · simp only [hcond]
        rw [Finset.sum_eq_single (U x)]
        · simp
        · intro y _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hcond.2) hnot
      · simp only [hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [Finset.mem_range] at hy
        split_ifs with h
        · exfalso; exact hcond ⟨h.1, by rw [h.2]; exact hy⟩
        · rfl
    rw [Finset.sum_congr rfl hinner]
    -- Bijection between `{x < M_cap | Odd x ∧ U x < 3 P N}` and `Sigma (r ∈ oddP) {m < 2^a r * N | U (r + m P) < 3 P N}`
    rw [← Finset.sum_filter]
    have hsig_rhs : (∑ r ∈ oddP,
          ∑ m ∈ (Finset.range (2 ^ a r * N)).filter (fun m => U (r + m * P) < 3 * P * N),
            (1 : ℝ) / (((r + m * P : ℕ) : ℝ) + (d r : ℝ) / 3)) =
        ∑ p ∈ oddP.sigma (fun r => (Finset.range (2 ^ a r * N)).filter (fun m => U (r + m * P) < 3 * P * N)),
          (1 : ℝ) / (((p.1 + p.2 * P : ℕ) : ℝ) + (d p.1 : ℝ) / 3) :=
      Finset.sum_sigma' _ _ _
    rw [hsig_rhs]
    refine Finset.sum_bij (fun x _ => ⟨x % P, x / P⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      have hmod_odd := hmod_odd_of_odd x hx.2.1
      have hrmem : x % P ∈ oddP := by
        simp only [oddP, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt x hP_pos, hmod_odd⟩
      have hx_eq : x = x % P + (x / P) * P := by
        rw [mul_comm (x / P)]; exact (Nat.mod_add_div x P).symm
      have ha_eq : a x = a (x % P) := by
        conv_lhs => rw [hx_eq]
        exact (hper_mul (x % P) (x / P) (Nat.odd_iff.mpr hmod_odd)).1
      have hlt_x := hx_bound x hx.2.1 hx.2.2
      rw [ha_eq] at hlt_x
      have hdiv_lt : x / P < 2 ^ a (x % P) * N :=
        Nat.div_lt_of_lt_mul (by linarith)
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]
      exact ⟨hrmem, hdiv_lt, by rw [← hx_eq]; exact hx.2.2⟩
    · intro x₁ _ x₂ _ heq
      have h1 : x₁ % P = x₂ % P := congrArg Sigma.fst heq
      have h2 : x₁ / P = x₂ / P := by
        have := congrArg Sigma.snd heq; simpa using this
      rw [← Nat.mod_add_div x₁ P, ← Nat.mod_add_div x₂ P, h1, h2]
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨r, m⟩ := p
      dsimp only at hp
      have hrodd := hoddP_odd r hp.1
      have hrlt : r < P := (Finset.mem_range.mp (Finset.mem_filter.mp hp.1).1)
      have hxodd : Odd (r + m * P) := by
        rcases hrodd with ⟨u, rfl⟩; rcases hP_even with ⟨v, hv⟩
        exact ⟨u + m * v, by rw [hv]; ring⟩
      have h2le : 2 ^ a r ≤ P := h2a_le_P r hrodd
      have hxlt : r + m * P < M_cap := by
        have hmle : m + 1 ≤ 2 ^ a r * N := hp.2.1
        have h1 : (m + 1) * P ≤ P * (P * N) := by
          calc (m + 1) * P ≤ (2 ^ a r * N) * P := Nat.mul_le_mul_right P hmle
            _ = 2 ^ a r * (P * N) := by ring
            _ ≤ P * (P * N) := Nat.mul_le_mul_right (P * N) h2le
        dsimp [M_cap]; nlinarith
      refine ⟨r + m * P, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨hxlt, hxodd, hp.2.2⟩
      · apply Sigma.ext
        · dsimp; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrlt]
        · apply heq_of_eq; dsimp
          rw [Nat.add_mul_div_right _ _ hP_pos, Nat.div_eq_of_lt hrlt, zero_add]
    · intro x hx
      simp only [Finset.mem_filter] at hx
      have hmod_odd := hmod_odd_of_odd x hx.2.1
      have hx_eq : x = x % P + (x / P) * P := by
        rw [mul_comm (x / P)]; exact (Nat.mod_add_div x P).symm
      have hd_eq : d x = d (x % P) := by
        conv_lhs => rw [hx_eq]
        exact (hper_mul (x % P) (x / P) (Nat.odd_iff.mpr hmod_odd)).2
      rw [← hx_eq, hd_eq]
  -- Step D: `Sstar N - ∑_{x < P N, odd} 1 / (x + d x / 3) → log 2`
  have hSstar_lim : Tendsto (fun N : ℕ =>
      Sstar N - ∑ x ∈ Finset.range (P * N), if Odd x then (1 : ℝ) / ((x : ℝ) + (d x : ℝ) / 3) else 0)
      atTop (nhds (Real.log 2)) := by
    have hodd_decomp : ∀ N : ℕ,
        (∑ x ∈ Finset.range (P * N), if Odd x then (1 : ℝ) / ((x : ℝ) + (d x : ℝ) / 3) else 0) =
        ∑ r ∈ oddP, ∑ m ∈ Finset.range N, (1 : ℝ) / (((r + m * P : ℕ) : ℝ) + (d r : ℝ) / 3) := by
      intro N
      rw [← Finset.sum_filter]
      have hsig_rhs : (∑ r ∈ oddP, ∑ m ∈ Finset.range N, (1 : ℝ) / (((r + m * P : ℕ) : ℝ) + (d r : ℝ) / 3)) =
          ∑ p ∈ oddP.sigma (fun _ => Finset.range N),
            (1 : ℝ) / (((p.1 + p.2 * P : ℕ) : ℝ) + (d p.1 : ℝ) / 3) :=
        Finset.sum_sigma' _ _ _
      rw [hsig_rhs]
      refine Finset.sum_bij (fun x _ => ⟨x % P, x / P⟩) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx
        have hmod_odd := hmod_odd_of_odd x hx.2
        simp only [Finset.mem_sigma, oddP, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨Nat.mod_lt x hP_pos, hmod_odd⟩, Nat.div_lt_of_lt_mul (by linarith)⟩
      · intro x₁ _ x₂ _ heq
        have h1 : x₁ % P = x₂ % P := congrArg Sigma.fst heq
        have h2 : x₁ / P = x₂ / P := by have := congrArg Sigma.snd heq; simpa using this
        rw [← Nat.mod_add_div x₁ P, ← Nat.mod_add_div x₂ P, h1, h2]
      · intro p hp
        obtain ⟨r, m⟩ := p
        simp only [Finset.mem_sigma, oddP, Finset.mem_filter, Finset.mem_range] at hp
        have hxodd : Odd (r + m * P) := by
          have hrodd := Nat.odd_iff.mpr hp.1.2
          rcases hrodd with ⟨u, rfl⟩; rcases hP_even with ⟨v, hv⟩
          exact ⟨u + m * v, by rw [hv]; ring⟩
        refine ⟨r + m * P, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by nlinarith, hxodd⟩
        · apply Sigma.ext
          · dsimp; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.1.1]
          · apply heq_of_eq; dsimp
            rw [Nat.add_mul_div_right _ _ hP_pos, Nat.div_eq_of_lt hp.1.1, zero_add]
      · intro x hx
        simp only [Finset.mem_filter] at hx
        have hmod_odd := hmod_odd_of_odd x hx.2
        have hx_eq : x = x % P + (x / P) * P := by
          rw [mul_comm (x / P)]; exact (Nat.mod_add_div x P).symm
        have hd_eq : d x = d (x % P) := by
          conv_lhs => rw [hx_eq]
          exact (hper_mul (x % P) (x / P) (Nat.odd_iff.mpr hmod_odd)).2
        rw [← hx_eq, hd_eq]
    have hdiff_r : ∀ r ∈ oddP,
        Tendsto (fun N : ℕ =>
          (∑ m ∈ (Finset.range (2 ^ a r * N)).filter (fun m => U (r + m * P) < 3 * P * N),
            (1 : ℝ) / (((r + m * P : ℕ) : ℝ) + (d r : ℝ) / 3)) -
          (∑ m ∈ Finset.range N, (1 : ℝ) / (((r + m * P : ℕ) : ℝ) + (d r : ℝ) / 3)))
          atTop (nhds ((a r : ℝ) * Real.log 2 / (P : ℝ))) := by
      intro r hr
      have hrodd := hoddP_odd r hr
      let f : ℕ → ℝ := fun m => (1 : ℝ) / (((r + m * P : ℕ) : ℝ) + (d r : ℝ) / 3)
      have hf_eq : ∀ m : ℕ, f m = (1 : ℝ) / ((P : ℝ) * (m : ℝ) + ((r : ℝ) + (d r : ℝ) / 3)) := by
        intro m; dsimp [f]; push_cast; ring
      -- Full block `∑_{m = N}^{2^{a r} N - 1} f m → a r * log 2 / P`
      have hblock_lim : Tendsto (fun N : ℕ => ∑ m ∈ Finset.Ico N (2 ^ a r * N), f m)
          atTop (nhds ((a r : ℝ) * Real.log 2 / (P : ℝ))) := by
        have h1 := arith_prog_recip_block_tendsto_45a (P := P) (k := 2 ^ a r) hP_pos
          (Nat.one_le_pow _ _ (by decide)) (c := (r : ℝ) + (d r : ℝ) / 3)
          (by have := hd_ge r hrodd; positivity)
        have hlog : Real.log ((2 ^ a r : ℕ) : ℝ) = (a r : ℝ) * Real.log 2 := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        rw [hlog] at h1
        exact h1.congr fun N => Finset.sum_congr rfl fun m _ => (hf_eq m).symm
      -- Boundary error: `∑_{m < 2^a r * N, ¬ U(r + m P) < 3 P N} f m → 0`
      let C_r : ℕ := (3 * r + d r) / (3 * P) + 1
      have herr_lim : Tendsto (fun N : ℕ =>
          ∑ m ∈ (Finset.range (2 ^ a r * N)).filter (fun m => ¬ U (r + m * P) < 3 * P * N), f m)
          atTop (nhds 0) := by
        have hbound : ∀ N : ℕ, C_r + 1 ≤ N →
            (∑ m ∈ (Finset.range (2 ^ a r * N)).filter (fun m => ¬ U (r + m * P) < 3 * P * N), f m) ≤
              (C_r : ℝ) / ((P : ℝ) * ((N - C_r : ℕ) : ℝ)) := by
          intro N hN
          have hsub : (Finset.range (2 ^ a r * N)).filter (fun m => ¬ U (r + m * P) < 3 * P * N) ⊆
              Finset.Ico (2 ^ a r * N - C_r) (2 ^ a r * N) := by
            intro m hm
            simp only [Finset.mem_filter, Finset.mem_range, not_lt] at hm
            rw [Finset.mem_Ico]
            refine ⟨?_, hm.1⟩
            have hmodd : Odd (r + m * P) := by
              rcases hrodd with ⟨u, rfl⟩; rcases hP_even with ⟨v, hv⟩
              exact ⟨u + m * v, by rw [hv]; ring⟩
            have hmul : 2 ^ a r * U (r + m * P) = 3 * (r + m * P) + d r := by
              have hdv := (hdiv (r + m * P) hmodd).1
              have hp := hper_mul r m hrodd
              dsimp [U]
              rw [hp.1, hp.2] at hdv ⊢
              exact Nat.mul_div_cancel' hdv
            have hge : 2 ^ a r * (3 * P * N) ≤ 3 * (r + m * P) + d r := by
              rw [← hmul]; exact Nat.mul_le_mul_left _ hm.2
            have h3rd : 3 * r + d r < 3 * P * C_r := by
              dsimp [C_r]
              have hpos3P : 0 < 3 * P := by positivity
              have := Nat.lt_div_mul_add hpos3P (a := 3 * r + d r)
              have hdiv_lt : 3 * r + d r < ((3 * r + d r) / (3 * P) + 1) * (3 * P) := by
                have hq := Nat.div_add_mod (3 * r + d r) (3 * P)
                have hmod := Nat.mod_lt (3 * r + d r) hpos3P
                nlinarith
              linarith
            have : 3 * P * (2 ^ a r * N) < 3 * P * (m + C_r) := by linarith
            have : 2 ^ a r * N < m + C_r := by nlinarith
            omega
          have h2a_ge1 : 1 ≤ 2 ^ a r := Nat.one_le_pow _ _ (by decide)
          have hge_N : N ≤ 2 ^ a r * N := Nat.le_mul_of_pos_left N (by omega)
          have hpos_den : (0 : ℝ) < (P : ℝ) * ((N - C_r : ℕ) : ℝ) := by
            have : 0 < N - C_r := by omega
            positivity
          calc ∑ m ∈ (Finset.range (2 ^ a r * N)).filter (fun m => ¬ U (r + m * P) < 3 * P * N), f m
              ≤ ∑ m ∈ Finset.Ico (2 ^ a r * N - C_r) (2 ^ a r * N), f m :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp [f]; positivity
            _ ≤ ∑ _m ∈ Finset.Ico (2 ^ a r * N - C_r) (2 ^ a r * N),
                  (1 : ℝ) / ((P : ℝ) * ((N - C_r : ℕ) : ℝ)) := by
                refine Finset.sum_le_sum fun m hm => ?_
                rw [Finset.mem_Ico] at hm
                rw [hf_eq m]
                refine one_div_le_one_div_of_le hpos_den ?_
                have hm_ge : N - C_r ≤ m := by omega
                have hm_real : ((N - C_r : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
                have hcr_nn : (0 : ℝ) ≤ (r : ℝ) + (d r : ℝ) / 3 := by positivity
                nlinarith
            _ = (((Finset.Ico (2 ^ a r * N - C_r) (2 ^ a r * N)).card : ℕ) : ℝ) *
                  ((1 : ℝ) / ((P : ℝ) * ((N - C_r : ℕ) : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (C_r : ℝ) / ((P : ℝ) * ((N - C_r : ℕ) : ℝ)) := by
                rw [Nat.card_Ico, Nat.sub_sub_self (by linarith : C_r ≤ 2 ^ a r * N)]
                ring_nf; exact le_rfl
        have hdom_lim : Tendsto (fun N : ℕ => (C_r : ℝ) / ((P : ℝ) * ((N - C_r : ℕ) : ℝ)))
            atTop (nhds 0) := by
          have h1 : Tendsto (fun k : ℕ => ((C_r : ℝ) / (P : ℝ)) * (1 / (k : ℝ))) atTop (nhds 0) := by
            simpa only [mul_zero] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((C_r : ℝ) / (P : ℝ))
          have hshift : Tendsto (fun N : ℕ => N - C_r) atTop atTop := by
            rw [tendsto_atTop_atTop]; intro b; exact ⟨b + C_r, fun n hn => by omega⟩
          exact (h1.comp hshift).congr fun N => by simp only [Function.comp_apply]; ring
        refine squeeze_zero' (Eventually.of_forall fun N => Finset.sum_nonneg fun _ _ => by dsimp [f]; positivity)
          (eventually_atTop.mpr ⟨C_r + 1, hbound⟩) hdom_lim
      have hsplit_eq : ∀ N : ℕ,
          (∑ m ∈ (Finset.range (2 ^ a r * N)).filter (fun m => U (r + m * P) < 3 * P * N), f m) -
          (∑ m ∈ Finset.range N, f m) =
          (∑ m ∈ Finset.Ico N (2 ^ a r * N), f m) -
          (∑ m ∈ (Finset.range (2 ^ a r * N)).filter (fun m => ¬ U (r + m * P) < 3 * P * N), f m) := by
        intro N
        have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ a r * N))
          (fun m => U (r + m * P) < 3 * P * N) f
        have hico := Finset.sum_range_add_sum_Ico f
          (Nat.le_mul_of_pos_left N (Nat.one_le_pow _ _ (by decide) : 0 < 2 ^ a r))
        linarith
      simpa only [sub_zero] using (hblock_lim.sub herr_lim).congr fun N => (hsplit_eq N).symm
    have hsum_lim : Tendsto (fun N : ℕ =>
          ∑ r ∈ oddP,
            ((∑ m ∈ (Finset.range (2 ^ a r * N)).filter (fun m => U (r + m * P) < 3 * P * N),
              (1 : ℝ) / (((r + m * P : ℕ) : ℝ) + (d r : ℝ) / 3)) -
            (∑ m ∈ Finset.range N, (1 : ℝ) / (((r + m * P : ℕ) : ℝ) + (d r : ℝ) / 3))))
        atTop (nhds (∑ r ∈ oddP, (a r : ℝ) * Real.log 2 / (P : ℝ))) := by
      have hfin : ∀ (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (L : ℕ → ℝ),
          (∀ r ∈ s, Tendsto (f r) atTop (nhds (L r))) →
          Tendsto (fun N : ℕ => ∑ r ∈ s, f r N) atTop (nhds (∑ r ∈ s, L r)) := by
        intro s f L hf
        induction s using Finset.induction_on with
        | empty => simp
        | insert r s hr ih =>
          simp only [Finset.sum_insert hr]
          exact (hf r (Finset.mem_insert_self r s)).add
            (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
      exact hfin oddP _ _ hdiff_r
    have hlim_val : ∑ r ∈ oddP, (a r : ℝ) * Real.log 2 / (P : ℝ) = Real.log 2 := by
      rw [← Finset.sum_div, ← Finset.sum_mul, hsum_a_eq]
      have hPne : (P : ℝ) ≠ 0 := by exact_mod_cast hP_pos.ne'
      field_simp [hPne]
    rw [hlim_val] at hsum_lim
    refine hsum_lim.congr fun N => ?_
    rw [hSstar_x_eq N, hodd_decomp N, Finset.sum_sub_distrib]
  -- Step E: Combine `hdiff_y`, `hS1_lim`, and `hSstar_lim` via `tendsto_nhds_unique`!
  have hlhs_tendsto : Tendsto (fun N : ℕ => S1 N - Sstar N) atTop
      (nhds ((t - 2) * ∑' j : ℕ, ((1 : ℝ) / (6 * (j : ℝ) + 1) - 1 / (6 * (j : ℝ) + 5)))) := by
    have hmul_top : Tendsto (fun N : ℕ => (P / 2) * N) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro b; exact ⟨b, fun n hn => by nlinarith⟩
    have h1 := (hsumm_lhs.hasSum.tendsto_sum_nat.comp hmul_top).const_mul (t - 2)
    exact h1.congr fun N => (hdiff_y N).symm
  have hrhs_tendsto : Tendsto (fun N : ℕ => S1 N - Sstar N) atTop
      (nhds (∑' x : ℕ, if Odd x then (1 : ℝ) / ((x : ℝ) + 1 / 3) - 1 / ((x : ℝ) + (d x : ℝ) / 3) else 0)) := by
    have hmul_top : Tendsto (fun N : ℕ => P * N) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro b; exact ⟨b, fun n hn => by nlinarith⟩
    have htail := hsumm_rhs.hasSum.tendsto_sum_nat.comp hmul_top
    have hcomb := (hS1_lim.sub hSstar_lim).add htail
    rw [sub_self, zero_add] at hcomb
    refine hcomb.congr fun N => ?_
    simp only [Function.comp_apply]
    have hsub : ∑ x ∈ Finset.range (P * N),
          (if Odd x then (1 : ℝ) / ((x : ℝ) + 1 / 3) - 1 / ((x : ℝ) + (d x : ℝ) / 3) else 0) =
        (∑ x ∈ Finset.range (P * N), if Odd x then (1 : ℝ) / ((x : ℝ) + 1 / 3) else 0) -
        (∑ x ∈ Finset.range (P * N), if Odd x then (1 : ℝ) / ((x : ℝ) + (d x : ℝ) / 3) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    linarith
  have hid : (t - 2) * (∑' j : ℕ, ((1 : ℝ) / (6 * (j : ℝ) + 1) - 1 / (6 * (j : ℝ) + 5))) =
      ∑' x : ℕ, (if Odd x then (1 : ℝ) / ((x : ℝ) + 1 / 3) - 1 / ((x : ℝ) + (d x : ℝ) / 3) else 0) :=
    tendsto_nhds_unique hlhs_tendsto hrhs_tendsto
  -- Step F: Nonnegativity of RHS terms + strict positivity of LHS series gives `2 ≤ t` and `t = 2 → d ≡ 1`!
  have hrhs_nn : ∀ x : ℕ,
      0 ≤ (if Odd x then (1 : ℝ) / ((x : ℝ) + 1 / 3) - 1 / ((x : ℝ) + (d x : ℝ) / 3) else 0) := by
    intro x
    split_ifs with hx
    · have hd1 : (1 : ℝ) ≤ (d x : ℝ) := by exact_mod_cast hd_ge x hx
      rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · exact le_rfl
  have hlhs_pos : 0 < ∑' j : ℕ, ((1 : ℝ) / (6 * (j : ℝ) + 1) - 1 / (6 * (j : ℝ) + 5)) := by
    have h0 : (0 : ℝ) < (1 : ℝ) / (6 * ((0 : ℕ) : ℝ) + 1) - 1 / (6 * ((0 : ℕ) : ℝ) + 5) := by
      norm_num
    have hle : (1 : ℝ) / (6 * ((0 : ℕ) : ℝ) + 1) - 1 / (6 * ((0 : ℕ) : ℝ) + 5) ≤
        ∑' j : ℕ, ((1 : ℝ) / (6 * (j : ℝ) + 1) - 1 / (6 * (j : ℝ) + 5)) :=
      hsumm_lhs.le_tsum 0 fun j _ => by
        rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have ht_ge2 : 2 ≤ t := by
    have hr_nn : 0 ≤ ∑' x : ℕ,
        (if Odd x then (1 : ℝ) / ((x : ℝ) + 1 / 3) - 1 / ((x : ℝ) + (d x : ℝ) / 3) else 0) :=
      tsum_nonneg hrhs_nn
    rw [← hid] at hr_nn
    nlinarith
  have hrigidity : t = 2 → ∀ x : ℕ, Odd x → d x = 1 := by
    intro ht2 x hx
    have hsum0 : (∑' y : ℕ,
        if Odd y then (1 : ℝ) / ((y : ℝ) + 1 / 3) - 1 / ((y : ℝ) + (d y : ℝ) / 3) else 0) = 0 := by
      rw [← hid, ht2]; ring
    have hterm0 : (if Odd x then (1 : ℝ) / ((x : ℝ) + 1 / 3) - 1 / ((x : ℝ) + (d x : ℝ) / 3) else 0) = 0 := by
      refine le_antisymm ?_ (hrhs_nn x)
      calc (if Odd x then (1 : ℝ) / ((x : ℝ) + 1 / 3) - 1 / ((x : ℝ) + (d x : ℝ) / 3) else 0)
          ≤ ∑' y : ℕ, (if Odd y then (1 : ℝ) / ((y : ℝ) + 1 / 3) - 1 / ((y : ℝ) + (d y : ℝ) / 3) else 0) :=
            hsumm_rhs.le_tsum x fun y _ => hrhs_nn y
        _ = 0 := hsum0
    simp only [hx, ↓reduceIte] at hterm0
    have heq : (1 : ℝ) / ((x : ℝ) + 1 / 3) = 1 / ((x : ℝ) + (d x : ℝ) / 3) := sub_eq_zero.mp hterm0
    have hden : (x : ℝ) + 1 / 3 = (x : ℝ) + (d x : ℝ) / 3 :=
      inv_injective (by simpa [one_div] using heq)
    have hd_real : (d x : ℝ) = 1 := by linarith
    exact_mod_cast hd_real
  exact ⟨⟨hsumm_lhs, hsumm_rhs, hid⟩, ht_ge2, hrigidity⟩

end Pillar2HarmonicRigidity

/-! ## Section 3: Pillar 3 — Sparse Test 28b (`1 ≤ d_* ≤ 47`, Exact Spatial Tao Laws & Summable Variation, Yet `F_R^* > 0` & `liminf E_L^* ≥ (F_R^*)^2 > 0`) -/

section Pillar3SparseTest28b

/-- The sparse divergent ray `R = Set.range test28Ray` reused directly from Wave 43A. -/
noncomputable def sparseRay : Set ℕ := Set.range test28Ray

/-- Sparse Test 28b accelerated odd-integer map: follows `test28Ray` on `R`, exact Syracuse `syrOdd x 1` elsewhere. -/
noncomputable def sparseMap (x : ℕ) : ℕ :=
  if h : ∃ j : ℕ, test28Ray j = x then test28Ray (Classical.choose h + 1) else syrOdd x 1

/-- Sparse Test 28b 2-adic valuation `a_*(x)`. -/
noncomputable def sparseVal (x : ℕ) : ℕ :=
  if h : ∃ j : ℕ, test28Ray j = x then test28A (Classical.choose h) else syrVal x

/-- Sparse Test 28b additive defect `d_*(x) = 2^{a_*(x)} U_*(x) - 3 x`. -/
noncomputable def sparseDefect (x : ℕ) : ℕ :=
  2 ^ sparseVal x * sparseMap x - 3 * x

/-- `k`-th iterate `U_*^k(x)` of Sparse Test 28b. -/
noncomputable def sparseIter : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => sparseMap (sparseIter k x)

/-- Cumulative density multiplier `∏_{i < k} (3 / 2^{a_*(U_*^i x)})` along `k` steps of `sparseMap`. -/
noncomputable def sparseWeightProd (x k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (3 / (2 : ℝ) ^ sparseVal (sparseIter i x))

/-- Sparse Test 28b canonical density transfer operator `(L_* f)(y)`. -/
noncomputable def sparseOp (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑' x : ℕ, if x % 2 = 1 ∧ sparseMap x = y then (3 / (2 : ℝ) ^ sparseVal x) * f x else 0

/-- `k`-fold iterate of `sparseOp`. -/
noncomputable def sparseOpIter : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, f => f
  | k + 1, f => sparseOp (sparseOpIter k f)

/-- Sparse Test 28b iterated canonical densities `ρ_n^* = L_*^n(1)`. -/
noncomputable def sparseDensity : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, y => sparseOp (sparseDensity n) y

/-- Sparse Test 28b Archimedean discount factor `r_*(x) = 3 x / (3 x + d_*(x))`. -/
noncomputable def sparseRDisc (x : ℕ) : ℝ :=
  (3 * (x : ℝ)) / (3 * (x : ℝ) + (sparseDefect x : ℝ))

/-- Cumulative Sparse Test 28b discount product `∏_{i < k} r_*(U_*^i x)`. -/
noncomputable def sparseRDiscProd (x k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, sparseRDisc (sparseIter i x)

/-- Sparse Test 28b discounted pushforward `(A_* f)(y)`. -/
noncomputable def sparseDiscPush (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑' x : ℕ, if x % 2 = 1 ∧ sparseMap x = y then sparseRDisc x * f x else 0

/-- `k`-fold iterate of `sparseDiscPush`. -/
noncomputable def sparseDiscPushIter : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, f => f
  | k + 1, f => sparseDiscPush (sparseDiscPushIter k f)

/-- Killed Collatz discounted pushforward `(A^∘ f)(y)` deleting all outgoing edges from `R`. -/
noncomputable def killedDiscPush (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑' x : ℕ, if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * f x else 0

/-- `k`-fold iterate `(A^∘)^k`. -/
noncomputable def killedDiscPushIter : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, f => f
  | k + 1, f => killedDiscPush (killedDiscPushIter k f)

/-- Killed reciprocal density `a_n^∘ = (A^∘)^n R_0`. -/
noncomputable def killedRecip (n : ℕ) (y : ℕ) : ℝ :=
  killedDiscPushIter n (syrRecip 0) y

/-- Killed reciprocal depth increment `b_n^∘ = a_{n+1}^∘ - a_n^∘`. -/
noncomputable def killedRecipDiff (n y : ℕ) : ℝ :=
  killedRecip (n + 1) y - killedRecip n y

/-- First-entry mass on `R`: `p(r) = R_0(r) + ∑'_{n : ℕ} b_n^∘(r) = lim_{n → ∞} a_n^∘(r)`. -/
noncomputable def rayFirstEntry (r : ℕ) : ℝ :=
  syrRecip 0 r + ∑' n : ℕ, killedRecipDiff n r

/-- Exact infinite discount product along the escaping ray `R`: `R_∞^*(r_j) = (r_j / w_j) / Q^*`. -/
noncomputable def sparseRayRInf (j : ℕ) : ℝ :=
  ((test28Ray j : ℝ) / test28W j) / test28RayQ

/-- Escaping flux `F_R^* = ∑'_{j : ℕ} p(r_j) * R_∞^*(r_j)` carried by the ray `R` under `sparseMap`. -/
noncomputable def sparseRayFlux : ℝ :=
  ∑' j : ℕ, rayFirstEntry (test28Ray j) * sparseRayRInf j

private lemma syrOdd_one_eq_syr_45a (x : ℕ) : syrOdd x 1 = syr x := rfl

private lemma syr_spec_45a (x : ℕ) : 2 ^ syrVal x * syr x = 3 * x + 1 ∧ syr x % 2 = 1 := by
  have hpos : 0 < 3 * x + 1 := Nat.succ_pos _
  have htv : ∀ n : ℕ, 0 < n → 2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
    intro n hn
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hev : n % 2 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
        have hm : 0 < m := by omega
        have h2m : twoVal (2 * m) = twoVal m + 1 := by
          obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
          rw [hk]; conv_lhs => unfold twoVal
          have h1 : (k + 1) % 2 = 0 := by omega
          have h2 : (k + 1) / 2 = m := by omega
          simp [h1, h2]
        have hsub := ih m (by omega) hm
        rw [h2m, pow_succ', mul_assoc,
          show 2 * m / (2 * 2 ^ twoVal m) = m / 2 ^ twoVal m from Nat.mul_div_mul_left m _ (by decide)]
        exact ⟨by rw [hsub.1], hsub.2⟩
      · have hodd : n % 2 = 1 := by omega
        have hv0 : twoVal n = 0 := by
          cases n with
          | zero => omega
          | succ k => unfold twoVal; simp [show (k + 1) % 2 ≠ 0 by omega]
        rw [hv0]; simpa using hodd
  exact htv (3 * x + 1) hpos

private lemma syrVal_pos_45a {x : ℕ} (hx : x % 2 = 1) : 1 ≤ syrVal x := by
  have hsp := (syr_spec_45a x).1
  by_contra h0
  have hv : syrVal x = 0 := by omega
  rw [hv, pow_zero, one_mul] at hsp
  have := (syr_spec_45a x).2
  omega

private lemma test28Ray_inj_45a : Function.Injective test28Ray := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (test28_ray_properties_and_non_repetition.2.2.2.1 i j hlt)
  · rfl
  · exact absurd hij.symm (test28_ray_properties_and_non_repetition.2.2.2.1 j i hgt)

private lemma sparseMap_on_ray_45a (j : ℕ) :
    sparseMap (test28Ray j) = test28Ray (j + 1) ∧
    sparseVal (test28Ray j) = test28A j ∧
    sparseDefect (test28Ray j) = test28RayD j := by
  have hex : ∃ i : ℕ, test28Ray i = test28Ray j := ⟨j, rfl⟩
  have hch : Classical.choose hex = j := test28Ray_inj_45a (Classical.choose_spec hex)
  have hm : sparseMap (test28Ray j) = test28Ray (j + 1) := by
    unfold sparseMap; simp only [hex, ↓reduceDIte, hch]
  have hv : sparseVal (test28Ray j) = test28A j := by
    unfold sparseVal; simp only [hex, ↓reduceDIte, hch]
  have hd : sparseDefect (test28Ray j) = test28RayD j := by
    unfold sparseDefect test28RayD; rw [hm, hv]
  exact ⟨hm, hv, hd⟩

private lemma sparseMap_off_ray_45a {x : ℕ} (hx : x ∉ sparseRay) :
    sparseMap x = syr x ∧ sparseVal x = syrVal x ∧ sparseDefect x = 1 := by
  have hnex : ¬ ∃ j : ℕ, test28Ray j = x := hx
  have hm : sparseMap x = syr x := by unfold sparseMap; simp only [hnex, ↓reduceDIte]; rfl
  have hv : sparseVal x = syrVal x := by unfold sparseVal; simp only [hnex, ↓reduceDIte]
  have hd : sparseDefect x = 1 := by
    unfold sparseDefect; rw [hm, hv, (syr_spec_45a x).1]; omega
  exact ⟨hm, hv, hd⟩

/-- Pointwise global specification of Sparse Test 28b on all odd integers:
`1 ≤ d_*(x) ≤ 47`, `d_*(x) ≡ 1 (mod 6)`, `a_*(x) ≥ 1`, `2^{a_*(x)} U_*(x) = 3 x + d_*(x)`,
`U_*(x)` odd, and `U_*(1) = 1`. -/
private lemma sparseMap_global_spec_45a :
    sparseMap 1 = 1 ∧
    ∀ x : ℕ, x % 2 = 1 →
      2 ^ sparseVal x * sparseMap x = 3 * x + sparseDefect x ∧
      1 ≤ sparseVal x ∧
      1 ≤ sparseDefect x ∧ sparseDefect x ≤ 47 ∧ sparseDefect x % 6 = 1 ∧
      sparseMap x % 2 = 1 := by
  have h1_not : 1 ∉ sparseRay := by
    rintro ⟨j, hj⟩
    have hge := (test28_ray_properties_and_non_repetition.2.2.2.2.2.2.2 j).1
    have h1pow : (1 : ℝ) ≤ (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp :=
      one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (j : ℝ) / (test28N : ℝ) by positivity])
    have hHgt : (2 : ℝ) ≤ (test28H : ℝ) := by unfold test28H test28B test28N; norm_num
    have hr1 : (test28Ray j : ℝ) = 1 := by exact_mod_cast hj
    nlinarith
  have hm1 : sparseMap 1 = 1 := by
    rw [(sparseMap_off_ray_45a h1_not).1]
    have hsp := (syr_spec_45a 1).1
    have hodd := (syr_spec_45a 1).2
    have h1 : 2 ^ syrVal 1 * syr 1 = 4 := by omega
    have hle : syr 1 ≤ 4 := by
      have : 1 ≤ 2 ^ syrVal 1 := Nat.one_le_pow _ _ (by decide)
      nlinarith
    have : syr 1 = 1 ∨ syr 1 = 3 := by omega
    rcases this with h | h
    · exact h
    · rw [h] at h1; omega
  refine ⟨hm1, fun x hx => ?_⟩
  by_cases hR : x ∈ sparseRay
  · rcases hR with ⟨j, rfl⟩
    have ⟨hm, hv, hd⟩ := sparseMap_on_ray_45a j
    have hray := test28_ray_properties_and_non_repetition.2.2.1 j
    have ha := test28_ray_properties_and_non_repetition.1 j
    have hodd_next := (test28_ray_properties_and_non_repetition.2.2.1 (j + 1)).2.2.2.2.1
    rw [hm, hv, hd]
    exact ⟨hray.1, by rcases ha with h | h <;> omega, hray.2.1, hray.2.2.1, hray.2.2.2.1, hodd_next⟩
  · have ⟨hm, hv, hd⟩ := sparseMap_off_ray_45a hR
    rw [hm, hv, hd]
    exact ⟨(syr_spec_45a x).1, syrVal_pos_45a hx, le_rfl, by omega, by omega, (syr_spec_45a x).2⟩

/-- Explicit ray sparsity bounds:
1. `#(R ∩ [0, X]) ≤ 129 * X^{1/32}` for all `X ≥ 1`;
2. `∑'_{j : ℕ} (if X < test28Ray j then 1 / test28Ray j else 0) ≤ 100 * X^{-31/32}` for all `X ≥ 1`. -/
private lemma sparseRay_sparsity_45a :
    (∀ X : ℕ, 1 ≤ X →
      (((Finset.range (X + 1)).filter (fun r => r ∈ sparseRay)).card : ℝ) ≤
        129 * (X : ℝ) ^ ((1 : ℝ) / 32)) ∧
    (Summable (fun j : ℕ => (1 : ℝ) / (test28Ray j : ℝ))) ∧
    (∀ X : ℕ, 1 ≤ X →
      (∑' j : ℕ, if X < test28Ray j then (1 : ℝ) / (test28Ray j : ℝ) else 0) ≤
        100 * (X : ℝ) ^ (-(31 : ℝ) / 32)) := by
  have hH_gt : (1000 : ℝ) ≤ (test28H : ℝ) := by unfold test28H test28B test28N; norm_num
  have hH_pos : (0 : ℝ) < (test28H : ℝ) := by linarith
  have hQ_gt : (test28H : ℝ) < test28RayQ := test28_ray_properties_and_non_repetition.2.2.2.2.2.1
  have hQ_pos : 0 < test28RayQ := lt_trans hH_pos hQ_gt
  have hQ_le : test28RayQ ≤ (test28H : ℝ) + 4100 := test28_ray_properties_and_non_repetition.2.2.2.2.2.2.1
  have hQ_le2H : 2 * test28RayQ ≤ 12 * (test28H : ℝ) := by linarith
  have hr_bd := test28_ray_properties_and_non_repetition.2.2.2.2.2.2.2
  have hN_eq : (test28N : ℝ) = 128 := by unfold test28N; norm_num
  have hP_eq : test28PExp = 32 := rfl
  -- Part 1: Counting bound `#(R ∩ [0, X]) ≤ 129 * X^{1/32}`
  have hcount : ∀ X : ℕ, 1 ≤ X →
      (((Finset.range (X + 1)).filter (fun r => r ∈ sparseRay)).card : ℝ) ≤
        129 * (X : ℝ) ^ ((1 : ℝ) / 32) := by
    intro X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    let J : ℕ := Nat.floor (128 * (X : ℝ) ^ ((1 : ℝ) / 32)) + 1
    have hsub : (Finset.range (X + 1)).filter (fun r => r ∈ sparseRay) ⊆
        (Finset.range J).image test28Ray := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      rcases hr.2 with ⟨j, rfl⟩
      rw [Finset.mem_image]
      refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
      have hlb := (hr_bd j).1
      rw [hN_eq, hP_eq] at hlb
      have hrX : (test28Ray j : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show test28Ray j ≤ X by omega)
      have hpow_le : (1 + (j : ℝ) / 128) ^ (32 : ℕ) ≤ (X : ℝ) := by
        have : (1 + (j : ℝ) / 128) ^ (32 : ℕ) ≤ (test28H : ℝ) * (1 + (j : ℝ) / 128) ^ (32 : ℕ) :=
          le_mul_of_one_le_left (by positivity) (by linarith)
        linarith
      have hbase_le : 1 + (j : ℝ) / 128 ≤ (X : ℝ) ^ ((1 : ℝ) / 32) := by
        have h1 := Real.rpow_le_rpow (by positivity) hpow_le (by norm_num : (0 : ℝ) ≤ 1 / 32)
        rw [← Real.rpow_natCast (1 + (j : ℝ) / 128) 32, ← Real.rpow_mul (by positivity)] at h1
        norm_num at h1; exact h1
      have hj_le : (j : ℝ) ≤ 128 * (X : ℝ) ^ ((1 : ℝ) / 32) := by linarith
      have hj_fl : j ≤ Nat.floor (128 * (X : ℝ) ^ ((1 : ℝ) / 32)) :=
        Nat.le_floor hj_le
      dsimp [J]; omega
    have hcard_le : ((Finset.range (X + 1)).filter (fun r => r ∈ sparseRay)).card ≤ J :=
      (Finset.card_le_card hsub).trans Finset.card_image_le |>.trans (by simp)
    have hJ_real : (J : ℝ) ≤ 128 * (X : ℝ) ^ ((1 : ℝ) / 32) + 1 := by
      dsimp [J]; push_cast
      linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 128 * (X : ℝ) ^ ((1 : ℝ) / 32))]
    have hXr1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 32) := Real.one_le_rpow hX1 (by norm_num)
    have hcard_r : (((Finset.range (X + 1)).filter (fun r => r ∈ sparseRay)).card : ℝ) ≤ (J : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  -- Part 2: Summability of `1 / test28Ray j` and explicit tail bound
  have hbase_summ : Summable (fun j : ℕ => ((1 : ℝ) + (j : ℝ) / 128) ^ (-(32 : ℝ))) := by
    have h32 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (32 : ℕ)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 32)
    have hshift : Summable (fun j : ℕ => (1 : ℝ) / ((j + 128 : ℕ) : ℝ) ^ (32 : ℕ)) :=
      (summable_nat_add_iff 128).mpr h32
    refine (hshift.mul_left ((128 : ℝ) ^ (32 : ℕ))).congr fun j => ?_
    have hpos : (0 : ℝ) < 1 + (j : ℝ) / 128 := by positivity
    rw [Real.rpow_neg hpos.le, show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrew : (1 : ℝ) + (j : ℝ) / 128 = ((j + 128 : ℕ) : ℝ) / 128 := by push_cast; ring
    rw [hrew, div_pow, inv_div]; ring
  have hray_summ : Summable (fun j : ℕ => (1 : ℝ) / (test28Ray j : ℝ)) := by
    refine (hbase_summ.mul_left (1 / (test28H : ℝ))).of_nonneg_of_le (fun _ => by positivity) fun j => ?_
    have hlb := (hr_bd j).1
    rw [hN_eq, hP_eq] at hlb
    have hpos : (0 : ℝ) < (test28H : ℝ) * (1 + (j : ℝ) / 128) ^ (32 : ℕ) := by positivity
    have h1 : (1 : ℝ) / (test28Ray j : ℝ) ≤ 1 / ((test28H : ℝ) * (1 + (j : ℝ) / 128) ^ (32 : ℕ)) :=
      one_div_le_one_div_of_le hpos hlb
    have h2 : (1 : ℝ) / ((test28H : ℝ) * (1 + (j : ℝ) / 128) ^ (32 : ℕ)) =
        (1 / (test28H : ℝ)) * (1 + (j : ℝ) / 128) ^ (-(32 : ℝ)) := by
      have hp : (0 : ℝ) < 1 + (j : ℝ) / 128 := by positivity
      rw [Real.rpow_neg hp.le, show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        one_div, one_div, mul_inv]
    linarith
  have htel_step : ∀ u : ℝ, 2 ≤ u →
      (1 : ℝ) / u ^ (32 : ℕ) ≤ (1 / 31 : ℝ) * (1 / (u - 1) ^ (31 : ℕ) - 1 / u ^ (31 : ℕ)) := by
    intro u hu
    have hu_pos : 0 < u := by linarith
    have hu1_pos : 0 < u - 1 := by linarith
    have hbern : 1 + (31 : ℝ) * (1 / (u - 1)) ≤ (1 + 1 / (u - 1)) ^ (31 : ℕ) :=
      one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 1 / (u - 1) by positivity] : (-2 : ℝ) ≤ 1 / (u - 1)) 31
    have hrew : 1 + 1 / (u - 1) = u / (u - 1) := by field_simp [hu1_pos.ne']; ring
    rw [hrew, div_pow] at hbern
    have hmul := mul_le_mul_of_nonneg_right hbern (by positivity : (0 : ℝ) ≤ (u - 1) ^ (31 : ℕ))
    have hcancel : u ^ (31 : ℕ) / (u - 1) ^ (31 : ℕ) * (u - 1) ^ (31 : ℕ) = u ^ (31 : ℕ) :=
      div_mul_cancel₀ _ (by positivity)
    rw [hcancel] at hmul
    have hdiff : 31 * (u - 1) ^ (31 : ℕ) / u ≤ u ^ (31 : ℕ) - (u - 1) ^ (31 : ℕ) := by
      have h1 : 31 / u ≤ 31 * (1 / (u - 1)) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_left (by norm_num) hu1_pos (by linarith)
      have h2 : (31 / u) * (u - 1) ^ (31 : ℕ) ≤ (31 * (1 / (u - 1))) * (u - 1) ^ (31 : ℕ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have hmul_exp : (u - 1) ^ (31 : ℕ) + (31 * (1 / (u - 1))) * (u - 1) ^ (31 : ℕ) ≤ u ^ (31 : ℕ) := by
        linarith [show (1 + 31 * (1 / (u - 1))) * (u - 1) ^ (31 : ℕ) =
          (u - 1) ^ (31 : ℕ) + (31 * (1 / (u - 1))) * (u - 1) ^ (31 : ℕ) by ring]
      have h31_eq : 31 * (u - 1) ^ (31 : ℕ) / u = (31 / u) * (u - 1) ^ (31 : ℕ) := by ring
      linarith
    have h3 : (1 : ℝ) / u ^ (32 : ℕ) = (31 * (u - 1) ^ (31 : ℕ) / u) / (31 * (u - 1) ^ (31 : ℕ) * u ^ (31 : ℕ)) := by
      rw [pow_succ]; field_simp [hu_pos.ne', hu1_pos.ne']
    have h4 : (1 / 31 : ℝ) * (1 / (u - 1) ^ (31 : ℕ) - 1 / u ^ (31 : ℕ)) =
        (u ^ (31 : ℕ) - (u - 1) ^ (31 : ℕ)) / (31 * (u - 1) ^ (31 : ℕ) * u ^ (31 : ℕ)) := by
      field_simp [hu_pos.ne', hu1_pos.ne']
    rw [h3, h4]
    exact div_le_div_of_nonneg_right hdiff (by positivity)
  have htail_sum : ∀ J : ℕ,
      (∑' j : ℕ, if J ≤ j then (1 : ℝ) / ((j + 128 : ℕ) : ℝ) ^ (32 : ℕ) else 0) ≤
        (1 / 31 : ℝ) / (((J + 127 : ℕ) : ℝ) ^ (31 : ℕ)) := by
    intro J
    have hshift : Summable (fun j : ℕ => (1 : ℝ) / ((j + 128 : ℕ) : ℝ) ^ (32 : ℕ)) :=
      (summable_nat_add_iff 128).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 32))
    have hcut : Summable (fun j : ℕ => if J ≤ j then (1 : ℝ) / ((j + 128 : ℕ) : ℝ) ^ (32 : ℕ) else 0) :=
      hshift.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun j => by split_ifs <;> [exact le_rfl; positivity])
    refine le_of_tendsto hcut.hasSum.tendsto_sum_nat (eventually_atTop.mpr ⟨J, fun N hN => ?_⟩)
    calc ∑ j ∈ Finset.range N, (if J ≤ j then (1 : ℝ) / ((j + 128 : ℕ) : ℝ) ^ (32 : ℕ) else 0)
        = ∑ j ∈ Finset.Ico J N, (1 : ℝ) / ((j + 128 : ℕ) : ℝ) ^ (32 : ℕ) := by
          rw [← Finset.sum_filter]
          congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      _ ≤ ∑ j ∈ Finset.Ico J N,
            (1 / 31 : ℝ) * (1 / (((j + 127 : ℕ) : ℝ) ^ (31 : ℕ)) - 1 / (((j + 128 : ℕ) : ℝ) ^ (31 : ℕ))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h := htel_step ((j + 128 : ℕ) : ℝ) (by push_cast; linarith)
          have hsub : ((j + 128 : ℕ) : ℝ) - 1 = ((j + 127 : ℕ) : ℝ) := by push_cast; ring
          rwa [hsub] at h
      _ = (1 / 31 : ℝ) * (1 / (((J + 127 : ℕ) : ℝ) ^ (31 : ℕ)) - 1 / (((N + 127 : ℕ) : ℝ) ^ (31 : ℕ))) := by
          rw [← Finset.mul_sum]
          congr 1
          have htel := Finset.sum_Ico_sub (f := fun m : ℕ => (1 : ℝ) / (((m + 127 : ℕ) : ℝ) ^ (31 : ℕ))) hN
          have hneg : ∑ j ∈ Finset.Ico J N,
                (1 / (((j + 127 : ℕ) : ℝ) ^ (31 : ℕ)) - 1 / (((j + 128 : ℕ) : ℝ) ^ (31 : ℕ))) =
              -(∑ j ∈ Finset.Ico J N,
                (1 / ((((j + 1) + 127 : ℕ) : ℝ) ^ (31 : ℕ)) - 1 / (((j + 127 : ℕ) : ℝ) ^ (31 : ℕ)))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            have : j + 1 + 127 = j + 128 := by omega
            rw [this]; ring
          linarith
      _ ≤ (1 / 31 : ℝ) / (((J + 127 : ℕ) : ℝ) ^ (31 : ℕ)) := by
          have : 0 ≤ (1 : ℝ) / (((N + 127 : ℕ) : ℝ) ^ (31 : ℕ)) := by positivity
          have hrew : (1 / 31 : ℝ) * (1 / (((J + 127 : ℕ) : ℝ) ^ (31 : ℕ))) =
              (1 / 31 : ℝ) / (((J + 127 : ℕ) : ℝ) ^ (31 : ℕ)) := by ring
          nlinarith
  have htail : ∀ X : ℕ, 1 ≤ X →
      (∑' j : ℕ, if X < test28Ray j then (1 : ℝ) / (test28Ray j : ℝ) else 0) ≤
        100 * (X : ℝ) ^ (-(31 : ℝ) / 32) := by
    intro X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    let J₀ : ℕ := Nat.floor (128 * ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32)) - 128
    have hif_le : ∀ j : ℕ,
        (if X < test28Ray j then (1 : ℝ) / (test28Ray j : ℝ) else 0) ≤
        ((128 : ℝ) ^ (32 : ℕ) / (test28H : ℝ)) *
          (if J₀ ≤ j then (1 : ℝ) / ((j + 128 : ℕ) : ℝ) ^ (32 : ℕ) else 0) := by
      intro j
      split_ifs with hgt hge
      · have hlb := (hr_bd j).1
        rw [hN_eq, hP_eq] at hlb
        have hrew : (1 : ℝ) + (j : ℝ) / 128 = ((j + 128 : ℕ) : ℝ) / 128 := by push_cast; ring
        rw [hrew, div_pow] at hlb
        calc (1 : ℝ) / (test28Ray j : ℝ)
            ≤ 1 / ((test28H : ℝ) * (((j + 128 : ℕ) : ℝ) ^ (32 : ℕ) / (128 : ℝ) ^ (32 : ℕ))) :=
              one_div_le_one_div_of_le (by positivity) hlb
          _ = ((128 : ℝ) ^ (32 : ℕ) / (test28H : ℝ)) * (1 / ((j + 128 : ℕ) : ℝ) ^ (32 : ℕ)) := by
              field_simp
      · exfalso
        have hub := (hr_bd j).2
        rw [hN_eq, hP_eq] at hub
        have hXr : (X : ℝ) < (test28Ray j : ℝ) := by exact_mod_cast hgt
        have hpow_gt : (X : ℝ) / (2 * test28RayQ) < (1 + (j : ℝ) / 128) ^ (32 : ℕ) := by
          rw [div_lt_iff₀ (by positivity)]; linarith
        have hbase_gt : ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32) ≤ 1 + (j : ℝ) / 128 := by
          have h1 := Real.rpow_le_rpow (by positivity) hpow_gt.le (by norm_num : (0 : ℝ) ≤ 1 / 32)
          rw [← Real.rpow_natCast (1 + (j : ℝ) / 128) 32, ← Real.rpow_mul (by positivity)] at h1
          norm_num at h1; exact h1
        have hj128 : 128 * ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32) ≤ ((j + 128 : ℕ) : ℝ) := by
          push_cast; linarith
        have hfl : Nat.floor (128 * ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32)) ≤ j + 128 :=
          Nat.floor_le_of_le hj128
        dsimp [J₀] at hge; omega
      · positivity
      · rw [mul_zero]
    have hcut_summ : Summable (fun j : ℕ => if J₀ ≤ j then (1 : ℝ) / ((j + 128 : ℕ) : ℝ) ^ (32 : ℕ) else 0) :=
      ((summable_nat_add_iff 128).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 32))).of_nonneg_of_le
        (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> [exact le_rfl; positivity])
    have hts_le : (∑' j : ℕ, if X < test28Ray j then (1 : ℝ) / (test28Ray j : ℝ) else 0) ≤
        ((128 : ℝ) ^ (32 : ℕ) / (test28H : ℝ)) * ((1 / 31 : ℝ) / (((J₀ + 127 : ℕ) : ℝ) ^ (31 : ℕ))) := by
      calc (∑' j : ℕ, if X < test28Ray j then (1 : ℝ) / (test28Ray j : ℝ) else 0)
          ≤ ∑' j : ℕ, ((128 : ℝ) ^ (32 : ℕ) / (test28H : ℝ)) *
              (if J₀ ≤ j then (1 : ℝ) / ((j + 128 : ℕ) : ℝ) ^ (32 : ℕ) else 0) :=
            (hray_summ.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
              (fun _ => by split_ifs <;> [exact le_rfl; positivity])).tsum_le_tsum hif_le
              (hcut_summ.mul_left _)
        _ = ((128 : ℝ) ^ (32 : ℕ) / (test28H : ℝ)) *
              ∑' j : ℕ, if J₀ ≤ j then (1 : ℝ) / ((j + 128 : ℕ) : ℝ) ^ (32 : ℕ) else 0 := tsum_mul_left
        _ ≤ ((128 : ℝ) ^ (32 : ℕ) / (test28H : ℝ)) *
              ((1 / 31 : ℝ) / (((J₀ + 127 : ℕ) : ℝ) ^ (31 : ℕ))) :=
            mul_le_mul_of_nonneg_left (htail_sum J₀) (by positivity)
    -- Sharp lower bound `(J₀ + 127 : ℝ) ≥ 126 * (X / (2 Q^*))^{1/32}`!
    have hden_lb : 126 * ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32) ≤ ((J₀ + 127 : ℕ) : ℝ) := by
      by_cases hbig : 128 ≤ Nat.floor (128 * ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32))
      · have hJeq : J₀ + 127 = Nat.floor (128 * ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32)) - 1 := by
          dsimp [J₀]; omega
        have hfl_gt : 128 * ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32) - 1 <
            (Nat.floor (128 * ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32)) : ℝ) := by
          linarith [Nat.lt_floor_add_one (128 * ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32))]
        have hge128 : (128 : ℝ) ≤ 128 * ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32) := by
          have hfl1 : (128 : ℝ) ≤ (Nat.floor (128 * ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32)) : ℝ) := by
            exact_mod_cast hbig
          linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 128 * ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32))]
        have hJ_r : ((J₀ + 127 : ℕ) : ℝ) =
            (Nat.floor (128 * ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32)) : ℝ) - 1 := by
          rw [hJeq, Nat.cast_sub (by omega)]; norm_num
        linarith
      · have hlt128 : 128 * ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32) < 128 := by
          by_contra hge
          push Not at hge
          exact hbig (Nat.le_floor hge)
        have hJ127 : (127 : ℝ) ≤ ((J₀ + 127 : ℕ) : ℝ) := by exact_mod_cast (show 127 ≤ J₀ + 127 by omega)
        linarith
    have hpow31 : (126 * ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32)) ^ (31 : ℕ) ≤
        ((J₀ + 127 : ℕ) : ℝ) ^ (31 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hden_lb 31
    have hpow31_eq : (126 * ((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32)) ^ (31 : ℕ) =
        (126 : ℝ) ^ (31 : ℕ) * (X : ℝ) ^ ((31 : ℝ) / 32) / (2 * test28RayQ) ^ ((31 : ℝ) / 32) := by
      rw [mul_pow, ← Real.rpow_natCast (((X : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32)) 31,
        ← Real.rpow_mul (by positivity), Real.div_rpow hX_pos.le (by positivity)]
      norm_num; ring
    have h2Q_pow : (2 * test28RayQ) ^ ((31 : ℝ) / 32) ≤ 2 * test28RayQ := by
      have hge1 : (1 : ℝ) ≤ 2 * test28RayQ := by linarith
      calc (2 * test28RayQ) ^ ((31 : ℝ) / 32)
          ≤ (2 * test28RayQ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
        _ = 2 * test28RayQ := Real.rpow_one _
    have hconst_le : ((128 : ℝ) ^ (32 : ℕ) / (31 * (126 : ℝ) ^ (31 : ℕ))) * 12 ≤ 100 := by norm_num
    have hfinal : ((128 : ℝ) ^ (32 : ℕ) / (test28H : ℝ)) *
        ((1 / 31 : ℝ) / (((J₀ + 127 : ℕ) : ℝ) ^ (31 : ℕ))) ≤
        100 * (X : ℝ) ^ (-(31 : ℝ) / 32) := by
      calc ((128 : ℝ) ^ (32 : ℕ) / (test28H : ℝ)) *
              ((1 / 31 : ℝ) / (((J₀ + 127 : ℕ) : ℝ) ^ (31 : ℕ)))
          ≤ ((128 : ℝ) ^ (32 : ℕ) / (test28H : ℝ)) *
              ((1 / 31 : ℝ) / ((126 : ℝ) ^ (31 : ℕ) * (X : ℝ) ^ ((31 : ℝ) / 32) /
                (2 * test28RayQ) ^ ((31 : ℝ) / 32))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← hpow31_eq]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow31
        _ = ((128 : ℝ) ^ (32 : ℕ) / (31 * (126 : ℝ) ^ (31 : ℕ))) *
              ((2 * test28RayQ) ^ ((31 : ℝ) / 32) / (test28H : ℝ)) * (X : ℝ) ^ (-(31 : ℝ) / 32) := by
            rw [show -(31 : ℝ) / 32 = -((31 : ℝ) / 32) by ring, Real.rpow_neg hX_pos.le]
            field_simp
        _ ≤ ((128 : ℝ) ^ (32 : ℕ) / (31 * (126 : ℝ) ^ (31 : ℕ))) * 12 * (X : ℝ) ^ (-(31 : ℝ) / 32) := by
            have hratio : (2 * test28RayQ) ^ ((31 : ℝ) / 32) / (test28H : ℝ) ≤ 12 := by
              rw [div_le_iff₀ hH_pos]; linarith
            have hfac : 0 ≤ (128 : ℝ) ^ (32 : ℕ) / (31 * (126 : ℝ) ^ (31 : ℕ)) := by positivity
            have hxpow : 0 ≤ (X : ℝ) ^ (-(31 : ℝ) / 32) := by positivity
            nlinarith
        _ ≤ 100 * (X : ℝ) ^ (-(31 : ℝ) / 32) :=
            mul_le_mul_of_nonneg_right hconst_le (by positivity)
    exact hts_le.trans hfinal
  exact ⟨hcount, hray_summ, htail⟩

/-! ### Subsection 3.1 — Telescoping `L^1` Agreement, Summable Initial-Period Variation, & Exact Spatial Tao Laws -/

private lemma sparseIter_odd_45a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    sparseIter k x % 2 = 1 := by
  induction k with
  | zero => exact hx
  | succ k ih => exact (sparseMap_global_spec_45a.2 _ ih).2.2.2.2.2

private lemma sparseWeightProd_bounds_45a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    0 ≤ sparseWeightProd x k ∧
    sparseWeightProd x k ≤ ((3 : ℝ) / 2) ^ k ∧
    sparseWeightProd x k ≤ (sparseIter k x : ℝ) / (x : ℝ) := by
  induction k with
  | zero =>
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    simp [sparseWeightProd, sparseIter, div_self hx_pos.ne']
  | succ k ih =>
    have hxk_odd := sparseIter_odd_45a hx k
    have hxk_pos : (0 : ℝ) < (sparseIter k x : ℝ) := by exact_mod_cast (show 0 < sparseIter k x by omega)
    have hsp := sparseMap_global_spec_45a.2 (sparseIter k x) hxk_odd
    have hstep_nn : 0 ≤ 3 / (2 : ℝ) ^ sparseVal (sparseIter k x) := by positivity
    have hstep_32 : 3 / (2 : ℝ) ^ sparseVal (sparseIter k x) ≤ 3 / 2 := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ sparseVal (sparseIter k x) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ sparseVal (sparseIter k x) := pow_le_pow_right₀ (by norm_num) hsp.2.1
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
    have hstep_ratio : 3 / (2 : ℝ) ^ sparseVal (sparseIter k x) ≤
        (sparseMap (sparseIter k x) : ℝ) / (sparseIter k x : ℝ) := by
      have heq : (2 : ℝ) ^ sparseVal (sparseIter k x) * (sparseMap (sparseIter k x) : ℝ) =
          3 * (sparseIter k x : ℝ) + (sparseDefect (sparseIter k x) : ℝ) := by exact_mod_cast hsp.1
      rw [div_le_div_iff₀ (by positivity) hxk_pos]
      have hd_nn : (0 : ℝ) ≤ (sparseDefect (sparseIter k x) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsucc : sparseWeightProd x (k + 1) =
        sparseWeightProd x k * (3 / (2 : ℝ) ^ sparseVal (sparseIter k x)) :=
      Finset.prod_range_succ _ k
    rw [hsucc]
    refine ⟨mul_nonneg ih.1 hstep_nn, ?_, ?_⟩
    · rw [pow_succ]
      exact mul_le_mul ih.2.1 hstep_32 hstep_nn (by positivity)
    · have hprod : ((sparseIter k x : ℝ) / (x : ℝ)) *
          ((sparseMap (sparseIter k x) : ℝ) / (sparseIter k x : ℝ)) =
          (sparseIter (k + 1) x : ℝ) / (x : ℝ) := by
        change ((sparseIter k x : ℝ) / (x : ℝ)) *
            ((sparseMap (sparseIter k x) : ℝ) / (sparseIter k x : ℝ)) =
            (sparseMap (sparseIter k x) : ℝ) / (x : ℝ)
        field_simp [hxk_pos.ne']
      rw [← hprod]
      exact mul_le_mul ih.2.2 hstep_ratio hstep_nn (by positivity)

private lemma sparseOp_summable_of_bound_45a {f : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x : ℕ, x % 2 = 1 → |f x| ≤ M) (y : ℕ) :
    Summable (fun x : ℕ =>
      if x % 2 = 1 ∧ sparseMap x = y then ‖(3 / (2 : ℝ) ^ sparseVal x) * f x‖ else 0) := by
  by_cases hy : y % 2 = 1
  · -- Split `x ∈ sparseRay` (at most 1 preimage `r_j` with `r_{j+1} = y`) and `x ∉ sparseRay` (`syr x = y`)
    have hsyr_sum : Summable (fun x : ℕ =>
        if x % 2 = 1 ∧ syr x = y then (3 / (2 : ℝ) ^ syrVal x) * M else 0) := by
      have h1 := (syrDensity_step 0 hy).summable
      refine (h1.mul_right M).congr fun x => ?_
      split_ifs <;> simp [syrDensity_zero]
    have hray_sum : Summable (fun x : ℕ =>
        if x % 2 = 1 ∧ x ∈ sparseRay ∧ sparseMap x = y then (3 / 2 : ℝ) * M else 0) := by
      by_cases hex : ∃ j : ℕ, test28Ray (j + 1) = y
      · obtain ⟨j, hj⟩ := hex
        refine summable_of_ne_finset_zero (s := {test28Ray j}) fun x hx => ?_
        rw [Finset.mem_singleton] at hx
        split_ifs with h
        · exfalso; rcases h.2.1 with ⟨i, rfl⟩
          have hmap := (sparseMap_on_ray_45a i).1
          rw [hmap] at h
          have hij : i + 1 = j + 1 := test28Ray_inj_45a (h.2.2.trans hj.symm)
          exact hx (by congr 1; omega)
        · rfl
      · refine summable_of_ne_finset_zero (s := ∅) fun x _ => ?_
        split_ifs with h
        · exfalso; rcases h.2.1 with ⟨i, rfl⟩
          have hmap := (sparseMap_on_ray_45a i).1
          rw [hmap] at h
          exact hex ⟨i, h.2.2⟩
        · rfl
    refine (hsyr_sum.add hray_sum).of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun x => ?_
    by_cases h1 : x % 2 = 1 ∧ sparseMap x = y
    · have hlhs : (if x % 2 = 1 ∧ sparseMap x = y then ‖(3 / (2 : ℝ) ^ sparseVal x) * f x‖ else 0) =
          (3 / (2 : ℝ) ^ sparseVal x) * |f x| := by
        simp only [h1, and_self, ↓reduceIte, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / (2 : ℝ) ^ sparseVal x)]
      rw [hlhs]
      by_cases hR : x ∈ sparseRay
      · have hval1 := (sparseMap_global_spec_45a.2 x h1.1).2.1
        have h32 : 3 / (2 : ℝ) ^ sparseVal x ≤ 3 / 2 := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ sparseVal x := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
              _ ≤ (2 : ℝ) ^ sparseVal x := pow_le_pow_right₀ (by norm_num) hval1
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
        have hle1 : (3 / (2 : ℝ) ^ sparseVal x) * |f x| ≤ (3 / 2 : ℝ) * M :=
          mul_le_mul h32 (hf x h1.1) (abs_nonneg _) (by positivity)
        have hpos0 : 0 ≤ (if x % 2 = 1 ∧ syr x = y then (3 / (2 : ℝ) ^ syrVal x) * M else 0) := by
          split_ifs <;> positivity
        have hposR : (if x % 2 = 1 ∧ x ∈ sparseRay ∧ sparseMap x = y then (3 / 2 : ℝ) * M else 0) =
            (3 / 2 : ℝ) * M := by simp [h1.1, hR, h1.2]
        linarith
      · have hoff := sparseMap_off_ray_45a hR
        have hsyr_y : syr x = y := hoff.1 ▸ h1.2
        rw [hoff.2.1]
        have hle1 : (3 / (2 : ℝ) ^ syrVal x) * |f x| ≤ (3 / (2 : ℝ) ^ syrVal x) * M :=
          mul_le_mul_of_nonneg_left (hf x h1.1) (by positivity)
        have hpos0 : (if x % 2 = 1 ∧ syr x = y then (3 / (2 : ℝ) ^ syrVal x) * M else 0) =
            (3 / (2 : ℝ) ^ syrVal x) * M := by simp [h1.1, hsyr_y]
        have hposR : 0 ≤ (if x % 2 = 1 ∧ x ∈ sparseRay ∧ sparseMap x = y then (3 / 2 : ℝ) * M else 0) := by
          split_ifs <;> positivity
        linarith
    · have hlhs : (if x % 2 = 1 ∧ sparseMap x = y then ‖(3 / (2 : ℝ) ^ sparseVal x) * f x‖ else 0) = 0 := by
        simp [h1]
      rw [hlhs]
      have hpos0 : 0 ≤ (if x % 2 = 1 ∧ syr x = y then (3 / (2 : ℝ) ^ syrVal x) * M else 0) := by
        split_ifs <;> positivity
      have hposR : 0 ≤ (if x % 2 = 1 ∧ x ∈ sparseRay ∧ sparseMap x = y then (3 / 2 : ℝ) * M else 0) := by
        split_ifs <;> positivity
      linarith
  · refine summable_of_ne_finset_zero (s := ∅) fun x _ => ?_
    split_ifs with h
    · exfalso; exact hy (by rw [← h.2]; exact (sparseMap_global_spec_45a.2 x h.1).2.2.2.2.2)
    · rfl

/-- Pointwise nonnegativity and exponential upper bound `0 ≤ ρ_n^*(y) ≤ (9 / 2)^n` (actually `≤ 4^n`
is enough for summability of `sparseOp`; we prove the sharper `0 ≤ sparseDensity n y ≤ 4 ^ n` cleanly!). -/
private lemma sparseDensity_bounds_45a (n : ℕ) :
    ∀ y : ℕ, 0 ≤ sparseDensity n y ∧ sparseDensity n y ≤ (4 : ℝ) ^ n := by
  induction n with
  | zero => intro y; simp [sparseDensity]
  | succ n ih =>
    intro y
    change 0 ≤ sparseOp (sparseDensity n) y ∧ sparseOp (sparseDensity n) y ≤ (4 : ℝ) ^ (n + 1)
    have hnn : 0 ≤ sparseOp (sparseDensity n) y :=
      tsum_nonneg fun x => by split_ifs <;> [exact mul_nonneg (by positivity) (ih x).1; exact le_rfl]
    refine ⟨hnn, ?_⟩
    by_cases hy : y % 2 = 1
    · have hf_bd : ∀ x : ℕ, x % 2 = 1 → |sparseDensity n x| ≤ (4 : ℝ) ^ n := fun x _ => by
        rw [abs_of_nonneg (ih x).1]; exact (ih x).2
      have hsum_lhs : Summable (fun x : ℕ =>
          if x % 2 = 1 ∧ sparseMap x = y then (3 / (2 : ℝ) ^ sparseVal x) * sparseDensity n x else 0) :=
        Summable.of_norm ((sparseOp_summable_of_bound_45a (by positivity) hf_bd y).congr fun x => by
          split_ifs <;> simp)
      have hsyr_has := (syrDensity_step 0 hy).mul_right ((4 : ℝ) ^ n)
      have hsyr1_le : syrDensity 1 y ≤ 2 := by
        simpa using syrDensity_le_two_pow 1 y
      have hray_has : HasSum (fun x : ℕ =>
          if x % 2 = 1 ∧ x ∈ sparseRay ∧ sparseMap x = y then (3 / 2 : ℝ) * (4 : ℝ) ^ n else 0)
          (if ∃ j : ℕ, test28Ray (j + 1) = y then (3 / 2 : ℝ) * (4 : ℝ) ^ n else 0) := by
        by_cases hex : ∃ j : ℕ, test28Ray (j + 1) = y
        · obtain ⟨j, hj⟩ := hex
          simp only [show ∃ j, test28Ray (j + 1) = y from ⟨j, hj⟩, ↓reduceIte]
          have hsingle : ∀ x : ℕ, x ≠ test28Ray j →
              (if x % 2 = 1 ∧ x ∈ sparseRay ∧ sparseMap x = y then (3 / 2 : ℝ) * (4 : ℝ) ^ n else 0) = 0 := by
            intro x hne
            split_ifs with h
            · exfalso; rcases h.2.1 with ⟨i, rfl⟩
              have hmap := (sparseMap_on_ray_45a i).1
              rw [hmap] at h
              have hij : i + 1 = j + 1 := test28Ray_inj_45a (h.2.2.trans hj.symm)
              exact hne (by congr 1; omega)
            · rfl
          have hval_j : (if test28Ray j % 2 = 1 ∧ test28Ray j ∈ sparseRay ∧ sparseMap (test28Ray j) = y
              then (3 / 2 : ℝ) * (4 : ℝ) ^ n else 0) = (3 / 2 : ℝ) * (4 : ℝ) ^ n := by
            have hodd := (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
            have hmem : test28Ray j ∈ sparseRay := ⟨j, rfl⟩
            have hmap : sparseMap (test28Ray j) = y := (sparseMap_on_ray_45a j).1.trans hj
            simp [hodd, hmem, hmap]
          have hbase : HasSum (fun x : ℕ => if x = test28Ray j then (3 / 2 : ℝ) * (4 : ℝ) ^ n else 0)
              ((3 / 2 : ℝ) * (4 : ℝ) ^ n) := hasSum_ite_eq (test28Ray j) _
          refine hbase.congr_fun fun x => ?_
          by_cases hx : x = test28Ray j
          · subst hx; simp [hval_j]
          · simp only [hx, ↓reduceIte]; exact hsingle x hx
        · simp only [hex, ↓reduceIte]
          exact hasSum_zero.congr_fun fun x => by
            split_ifs with h
            · exfalso; rcases h.2.1 with ⟨i, rfl⟩
              rw [(sparseMap_on_ray_45a i).1] at h
              exact hex ⟨i, h.2.2⟩
            · rfl
      have hdom := hsyr_has.add hray_has
      have hle_pt : ∀ x : ℕ,
          (if x % 2 = 1 ∧ sparseMap x = y then (3 / (2 : ℝ) ^ sparseVal x) * sparseDensity n x else 0) ≤
          (if x % 2 = 1 ∧ syr x = y then (3 / (2 : ℝ) ^ syrVal x) * syrDensity 0 x else 0) * (4 : ℝ) ^ n +
          (if x % 2 = 1 ∧ x ∈ sparseRay ∧ sparseMap x = y then (3 / 2 : ℝ) * (4 : ℝ) ^ n else 0) := by
        intro x
        by_cases h1 : x % 2 = 1 ∧ sparseMap x = y
        · have hlhs : (if x % 2 = 1 ∧ sparseMap x = y then (3 / (2 : ℝ) ^ sparseVal x) * sparseDensity n x else 0) =
              (3 / (2 : ℝ) ^ sparseVal x) * sparseDensity n x := by simp [h1]
          rw [hlhs]
          by_cases hR : x ∈ sparseRay
          · have hval1 := (sparseMap_global_spec_45a.2 x h1.1).2.1
            have h32 : 3 / (2 : ℝ) ^ sparseVal x ≤ 3 / 2 := by
              have : (2 : ℝ) ≤ (2 : ℝ) ^ sparseVal x := by
                calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
                  _ ≤ (2 : ℝ) ^ sparseVal x := pow_le_pow_right₀ (by norm_num) hval1
              exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
            have h1' : (3 / (2 : ℝ) ^ sparseVal x) * sparseDensity n x ≤ (3 / 2 : ℝ) * (4 : ℝ) ^ n :=
              mul_le_mul h32 (ih x).2 (ih x).1 (by positivity)
            have hpos1 : 0 ≤ (if x % 2 = 1 ∧ syr x = y then (3 / (2 : ℝ) ^ syrVal x) * syrDensity 0 x else 0) * (4 : ℝ) ^ n := by
              by_cases hs : x % 2 = 1 ∧ syr x = y
              · simp only [hs, and_self, ↓reduceIte, syrDensity_zero]; positivity
              · simp [hs]
            have hR_eq : (if x % 2 = 1 ∧ x ∈ sparseRay ∧ sparseMap x = y then (3 / 2 : ℝ) * (4 : ℝ) ^ n else 0) =
                (3 / 2 : ℝ) * (4 : ℝ) ^ n := by simp [h1.1, hR, h1.2]
            linarith
          · have hoff := sparseMap_off_ray_45a hR
            have hsyr_y : syr x = y := hoff.1 ▸ h1.2
            rw [hoff.2.1]
            have hs_eq : (if x % 2 = 1 ∧ syr x = y then (3 / (2 : ℝ) ^ syrVal x) * syrDensity 0 x else 0) * (4 : ℝ) ^ n =
                (3 / (2 : ℝ) ^ syrVal x) * (4 : ℝ) ^ n := by simp [h1.1, hsyr_y, syrDensity_zero]
            have hposR : 0 ≤ (if x % 2 = 1 ∧ x ∈ sparseRay ∧ sparseMap x = y then (3 / 2 : ℝ) * (4 : ℝ) ^ n else 0) := by
              split_ifs <;> positivity
            have hle1 : (3 / (2 : ℝ) ^ syrVal x) * sparseDensity n x ≤ (3 / (2 : ℝ) ^ syrVal x) * (4 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left (ih x).2 (by positivity)
            linarith
        · have hlhs : (if x % 2 = 1 ∧ sparseMap x = y then (3 / (2 : ℝ) ^ sparseVal x) * sparseDensity n x else 0) = 0 := by
            simp [h1]
          rw [hlhs]
          have hpos1 : 0 ≤ (if x % 2 = 1 ∧ syr x = y then (3 / (2 : ℝ) ^ syrVal x) * syrDensity 0 x else 0) * (4 : ℝ) ^ n := by
            by_cases hs : x % 2 = 1 ∧ syr x = y
            · simp only [hs, and_self, ↓reduceIte, syrDensity_zero]; positivity
            · simp [hs]
          have hposR : 0 ≤ (if x % 2 = 1 ∧ x ∈ sparseRay ∧ sparseMap x = y then (3 / 2 : ℝ) * (4 : ℝ) ^ n else 0) := by
            split_ifs <;> positivity
          linarith
      have hts := hsum_lhs.tsum_le_tsum hle_pt hdom.summable
      rw [hdom.tsum_eq] at hts
      have hite_le : (if ∃ j : ℕ, test28Ray (j + 1) = y then (3 / 2 : ℝ) * (4 : ℝ) ^ n else 0) ≤
          (3 / 2 : ℝ) * (4 : ℝ) ^ n := by split_ifs <;> [exact le_rfl; positivity]
      have h4n_nn : (0 : ℝ) ≤ (4 : ℝ) ^ n := by positivity
      calc sparseOp (sparseDensity n) y
          ≤ syrDensity 1 y * (4 : ℝ) ^ n + (if ∃ j : ℕ, test28Ray (j + 1) = y then (3 / 2 : ℝ) * (4 : ℝ) ^ n else 0) := hts
        _ ≤ 2 * (4 : ℝ) ^ n + (3 / 2 : ℝ) * (4 : ℝ) ^ n := by nlinarith
        _ ≤ (4 : ℝ) ^ (n + 1) := by rw [pow_succ]; linarith
    · unfold sparseOp
      have h0 : (fun x : ℕ => if x % 2 = 1 ∧ sparseMap x = y then (3 / (2 : ℝ) ^ sparseVal x) * sparseDensity n x else 0) = fun _ => 0 := by
        funext x; split_ifs with h
        · exfalso; exact hy (by rw [← h.2]; exact (sparseMap_global_spec_45a.2 x h.1).2.2.2.2.2)
        · rfl
      rw [h0, tsum_zero]; positivity

/-- Pointwise telescoping majorant for `|ρ_n^*(y) - ρ_n(y)|` on every odd `y`. -/
private noncomputable def sparseDiffMaj (n y : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (2 : ℝ) ^ (n - 1 - k) *
      ∑' j : ℕ,
        ((if sparseIter k (test28Ray (j + 1)) = y then
            (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) k else 0) +
         (if sparseIter k (syr (test28Ray j)) = y then
            (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) k else 0))

private lemma sparseDiffMaj_inner_summable_45a (k y : ℕ) :
    Summable (fun j : ℕ =>
      (if sparseIter k (test28Ray (j + 1)) = y then
          (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) k else 0) +
      (if sparseIter k (syr (test28Ray j)) = y then
          (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) k else 0)) := by
  refine (sparseRay_sparsity_45a.2.1.mul_left (2 * (y : ℝ))).of_nonneg_of_le (fun j => ?_) fun j => ?_
  · have h1 := (sparseWeightProd_bounds_45a (test28_ray_properties_and_non_repetition.2.2.1 (j + 1)).2.2.2.2.1 k).1
    have h2 := (sparseWeightProd_bounds_45a (syr_spec_45a (test28Ray j)).2 k).1
    exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  · have hr_odd := (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
    have hr_pos : (0 : ℝ) < (test28Ray j : ℝ) := by exact_mod_cast (show 0 < test28Ray j by omega)
    have h1 : (if sparseIter k (test28Ray (j + 1)) = y then
          (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) k else 0) ≤
        (y : ℝ) * (1 / (test28Ray j : ℝ)) := by
      split_ifs with heq
      · have hstep : 3 / (2 : ℝ) ^ test28A j ≤ (test28Ray (j + 1) : ℝ) / (test28Ray j : ℝ) := by
          have hsp : (2 : ℝ) ^ test28A j * (test28Ray (j + 1) : ℝ) =
              3 * (test28Ray j : ℝ) + (test28RayD j : ℝ) := by
            exact_mod_cast (test28_ray_properties_and_non_repetition.2.2.1 j).1
          rw [div_le_div_iff₀ (by positivity) hr_pos]
          have : (0 : ℝ) ≤ (test28RayD j : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hw := (sparseWeightProd_bounds_45a
          (test28_ray_properties_and_non_repetition.2.2.1 (j + 1)).2.2.2.2.1 k)
        have hr1_pos : (0 : ℝ) < (test28Ray (j + 1) : ℝ) := by
          have := (test28_ray_properties_and_non_repetition.2.2.1 (j + 1)).2.2.2.2.1
          exact_mod_cast (show 0 < test28Ray (j + 1) by omega)
        calc (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) k
            ≤ ((test28Ray (j + 1) : ℝ) / (test28Ray j : ℝ)) * ((y : ℝ) / (test28Ray (j + 1) : ℝ)) := by
              rw [← heq]; exact mul_le_mul hstep hw.2.2 hw.1 (by positivity)
          _ = (y : ℝ) * (1 / (test28Ray j : ℝ)) := by field_simp [hr1_pos.ne', hr_pos.ne']
      · positivity
    have h2 : (if sparseIter k (syr (test28Ray j)) = y then
          (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) k else 0) ≤
        (y : ℝ) * (1 / (test28Ray j : ℝ)) := by
      split_ifs with heq
      · have hstep : 3 / (2 : ℝ) ^ syrVal (test28Ray j) ≤ (syr (test28Ray j) : ℝ) / (test28Ray j : ℝ) := by
          have hsp : (2 : ℝ) ^ syrVal (test28Ray j) * (syr (test28Ray j) : ℝ) =
              3 * (test28Ray j : ℝ) + 1 := by exact_mod_cast (syr_spec_45a (test28Ray j)).1
          rw [div_le_div_iff₀ (by positivity) hr_pos]
          nlinarith
        have hw := sparseWeightProd_bounds_45a (syr_spec_45a (test28Ray j)).2 k
        have hs_pos : (0 : ℝ) < (syr (test28Ray j) : ℝ) := by
          have := (syr_spec_45a (test28Ray j)).2
          exact_mod_cast (show 0 < syr (test28Ray j) by omega)
        calc (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) k
            ≤ ((syr (test28Ray j) : ℝ) / (test28Ray j : ℝ)) * ((y : ℝ) / (syr (test28Ray j) : ℝ)) := by
              rw [← heq]; exact mul_le_mul hstep hw.2.2 hw.1 (by positivity)
          _ = (y : ℝ) * (1 / (test28Ray j : ℝ)) := by field_simp [hs_pos.ne', hr_pos.ne']
      · positivity
    linarith

private lemma abs_sparseDensity_sub_syrDensity_le_maj_45a :
    ∀ (n y : ℕ), y % 2 = 1 → |sparseDensity n y - syrDensity n y| ≤ sparseDiffMaj n y := by
  intro n
  induction n with
  | zero =>
    intro y _
    simp [sparseDensity, syrDensity_zero, sparseDiffMaj]
  | succ n ih =>
    intro y hy
    -- Write `ρ_{n+1}^*(y) - ρ_{n+1}(y) = (L_* (ρ_n^* - ρ_n))(y) + (L_* ρ_n - L ρ_n)(y)`!
    have hsum_star : Summable (fun x : ℕ =>
        if x % 2 = 1 ∧ sparseMap x = y then (3 / (2 : ℝ) ^ sparseVal x) * sparseDensity n x else 0) :=
      Summable.of_norm ((sparseOp_summable_of_bound_45a (M := (4 : ℝ) ^ n) (by positivity)
        (fun x _ => by rw [abs_of_nonneg (sparseDensity_bounds_45a n x).1]; exact (sparseDensity_bounds_45a n x).2) y).congr
        fun x => by split_ifs <;> simp)
    have hsum_syr_star : Summable (fun x : ℕ =>
        if x % 2 = 1 ∧ sparseMap x = y then (3 / (2 : ℝ) ^ sparseVal x) * syrDensity n x else 0) :=
      Summable.of_norm ((sparseOp_summable_of_bound_45a (M := (2 : ℝ) ^ n) (by positivity)
        (fun x _ => by rw [abs_of_nonneg (syrDensity_nonneg n x)]; exact syrDensity_le_two_pow n x) y).congr
        fun x => by split_ifs <;> simp)
    have hsum_syr : Summable (fun x : ℕ =>
        if x % 2 = 1 ∧ syr x = y then (3 / (2 : ℝ) ^ syrVal x) * syrDensity n x else 0) :=
      (syrDensity_step n hy).summable
    have hdecomp : sparseDensity (n + 1) y - syrDensity (n + 1) y =
        sparseOp (fun x => sparseDensity n x - syrDensity n x) y +
        (sparseOp (syrDensity n) y - syrDensity (n + 1) y) := by
      change sparseOp (sparseDensity n) y - syrDensity (n + 1) y = _
      have hlin : sparseOp (fun x => sparseDensity n x - syrDensity n x) y =
          sparseOp (sparseDensity n) y - sparseOp (syrDensity n) y := by
        unfold sparseOp
        rw [← hsum_star.tsum_sub hsum_syr_star]
        refine tsum_congr fun x => ?_
        split_ifs <;> ring
      linarith
    -- Part 1: Bound `|sparseOp (syrDensity n) y - syrDensity (n + 1) y|` by the `k = 0` term!
    have hpart0 : |sparseOp (syrDensity n) y - syrDensity (n + 1) y| ≤
        (2 : ℝ) ^ n * ∑' j : ℕ,
          ((if sparseIter 0 (test28Ray (j + 1)) = y then
              (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) 0 else 0) +
           (if sparseIter 0 (syr (test28Ray j)) = y then
              (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) 0 else 0)) := by
      have hdiff_eq : sparseOp (syrDensity n) y - syrDensity (n + 1) y =
          ∑' x : ℕ,
            ((if x % 2 = 1 ∧ sparseMap x = y then (3 / (2 : ℝ) ^ sparseVal x) * syrDensity n x else 0) -
             (if x % 2 = 1 ∧ syr x = y then (3 / (2 : ℝ) ^ syrVal x) * syrDensity n x else 0)) := by
        unfold sparseOp
        rw [← (syrDensity_step n hy).tsum_eq, ← hsum_syr_star.tsum_sub hsum_syr]
      have hdiff_summ : Summable (fun x : ℕ =>
          ‖(if x % 2 = 1 ∧ sparseMap x = y then (3 / (2 : ℝ) ^ sparseVal x) * syrDensity n x else 0) -
           (if x % 2 = 1 ∧ syr x = y then (3 / (2 : ℝ) ^ syrVal x) * syrDensity n x else 0)‖) := by
        have h1 := hsum_syr_star.norm
        have h2 := hsum_syr.norm
        exact (h1.add h2).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => norm_sub_le _ _
      have hrhs_summ_j : Summable (fun j : ℕ =>
          (2 : ℝ) ^ n *
            ((if sparseIter 0 (test28Ray (j + 1)) = y then
                (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) 0 else 0) +
             (if sparseIter 0 (syr (test28Ray j)) = y then
                (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) 0 else 0))) :=
        (sparseDiffMaj_inner_summable_45a 0 y).mul_left _
      have hrhs_eq_j : HasSum (fun x : ℕ => if x ∈ sparseRay then
            ((if sparseMap x = y then (3 / (2 : ℝ) ^ sparseVal x) * (2 : ℝ) ^ n else 0) +
             (if syr x = y then (3 / (2 : ℝ) ^ syrVal x) * (2 : ℝ) ^ n else 0))
          else 0)
          ((2 : ℝ) ^ n * ∑' j : ℕ,
            ((if sparseIter 0 (test28Ray (j + 1)) = y then
                (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) 0 else 0) +
             (if sparseIter 0 (syr (test28Ray j)) = y then
                (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) 0 else 0))) := by
        rw [← tsum_mul_left]
        refine (test28Ray_inj_45a.hasSum_iff fun x hx => ?_).mp ?_
        · have hnotR : x ∉ sparseRay := hx
          simp [hnotR]
        · refine hrhs_summ_j.hasSum.congr_fun fun j => ?_
          dsimp only [Function.comp_apply]
          have hmem : test28Ray j ∈ sparseRay := ⟨j, rfl⟩
          have hon := sparseMap_on_ray_45a j
          simp only [hmem, hon.1, hon.2.1, sparseIter, sparseWeightProd, Finset.prod_range_zero,
            mul_one, ↓reduceIte]
          split_ifs <;> ring
      have hle_abs : |sparseOp (syrDensity n) y - syrDensity (n + 1) y| ≤
          ∑' x : ℕ, if x ∈ sparseRay then
            ((if sparseMap x = y then (3 / (2 : ℝ) ^ sparseVal x) * (2 : ℝ) ^ n else 0) +
             (if syr x = y then (3 / (2 : ℝ) ^ syrVal x) * (2 : ℝ) ^ n else 0))
          else 0 := by
        rw [hdiff_eq]
        have h1 := norm_tsum_le_tsum_norm hdiff_summ
        rw [Real.norm_eq_abs] at h1
        refine h1.trans (hdiff_summ.tsum_le_tsum (fun x => ?_) hrhs_eq_j.summable)
        by_cases hR : x ∈ sparseRay
        · simp only [hR, ↓reduceIte, Real.norm_eq_abs]
          have hsub_le := abs_sub
            (if x % 2 = 1 ∧ sparseMap x = y then (3 / (2 : ℝ) ^ sparseVal x) * syrDensity n x else 0)
            (if x % 2 = 1 ∧ syr x = y then (3 / (2 : ℝ) ^ syrVal x) * syrDensity n x else 0)
          have hA : |if x % 2 = 1 ∧ sparseMap x = y then (3 / (2 : ℝ) ^ sparseVal x) * syrDensity n x else 0| ≤
              if sparseMap x = y then (3 / (2 : ℝ) ^ sparseVal x) * (2 : ℝ) ^ n else 0 := by
            split_ifs with h1 h2
            · rw [abs_of_nonneg (mul_nonneg (by positivity) (syrDensity_nonneg n x))]
              exact mul_le_mul_of_nonneg_left (syrDensity_le_two_pow n x) (by positivity)
            · exfalso; exact h2 h1.2
            · simp only [abs_zero]; positivity
            · simp
          have hB : |if x % 2 = 1 ∧ syr x = y then (3 / (2 : ℝ) ^ syrVal x) * syrDensity n x else 0| ≤
              if syr x = y then (3 / (2 : ℝ) ^ syrVal x) * (2 : ℝ) ^ n else 0 := by
            split_ifs with h1 h2
            · rw [abs_of_nonneg (mul_nonneg (by positivity) (syrDensity_nonneg n x))]
              exact mul_le_mul_of_nonneg_left (syrDensity_le_two_pow n x) (by positivity)
            · exfalso; exact h2 h1.2
            · simp only [abs_zero]; positivity
            · simp
          linarith
        · have hoff := sparseMap_off_ray_45a hR
          simp [hR, hoff.1, hoff.2.1]
      exact hle_abs.trans_eq hrhs_eq_j.tsum_eq
    -- Part 2: Bound `|sparseOp (ρ_n^* - ρ_n) y|` by the `k + 1` terms (`k ∈ Finset.range n`)!
    have hpart_ind : |sparseOp (fun x => sparseDensity n x - syrDensity n x) y| ≤
        ∑ k ∈ Finset.range n,
          (2 : ℝ) ^ (n - 1 - k) *
            ∑' j : ℕ,
              ((if sparseIter (k + 1) (test28Ray (j + 1)) = y then
                  (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) (k + 1) else 0) +
               (if sparseIter (k + 1) (syr (test28Ray j)) = y then
                  (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) (k + 1) else 0)) := by
      have hdiff_bd : ∀ x : ℕ, x % 2 = 1 → |sparseDensity n x - syrDensity n x| ≤ (4 : ℝ) ^ n + (2 : ℝ) ^ n := by
        intro x _
        calc |sparseDensity n x - syrDensity n x|
            ≤ |sparseDensity n x| + |syrDensity n x| := abs_sub _ _
          _ ≤ (4 : ℝ) ^ n + (2 : ℝ) ^ n := by
              rw [abs_of_nonneg (sparseDensity_bounds_45a n x).1, abs_of_nonneg (syrDensity_nonneg n x)]
              exact add_le_add (sparseDensity_bounds_45a n x).2 (syrDensity_le_two_pow n x)
      have hsum_norm := sparseOp_summable_of_bound_45a (by positivity) hdiff_bd y
      have h1 : |sparseOp (fun x => sparseDensity n x - syrDensity n x) y| ≤
          ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - k) * ∑' j : ℕ,
            ((if sparseIter (k + 1) (test28Ray (j + 1)) = y then
                (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) (k + 1) else 0) +
             (if sparseIter (k + 1) (syr (test28Ray j)) = y then
                (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) (k + 1) else 0)) := by
        unfold sparseOp
        have hsum_norm' : Summable (fun x : ℕ =>
            ‖if x % 2 = 1 ∧ sparseMap x = y then
              (3 / (2 : ℝ) ^ sparseVal x) * (sparseDensity n x - syrDensity n x) else 0‖) :=
          hsum_norm.congr fun x => by
            by_cases hx : x % 2 = 1 ∧ sparseMap x = y <;> simp [hx]
        have htri := norm_tsum_le_tsum_norm hsum_norm'
        rw [Real.norm_eq_abs] at htri
        -- Show RHS is summable and equals the shifted `k + 1` sum!
        have hstep_push : ∀ (k : ℕ),
            HasSum (fun x : ℕ => if x % 2 = 1 ∧ sparseMap x = y then
              (3 / (2 : ℝ) ^ sparseVal x) *
                ((2 : ℝ) ^ (n - 1 - k) * ∑' j : ℕ,
                  ((if sparseIter k (test28Ray (j + 1)) = x then
                      (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) k else 0) +
                   (if sparseIter k (syr (test28Ray j)) = x then
                      (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) k else 0)))
              else 0)
              ((2 : ℝ) ^ (n - 1 - k) * ∑' j : ℕ,
                ((if sparseIter (k + 1) (test28Ray (j + 1)) = y then
                    (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) (k + 1) else 0) +
                 (if sparseIter (k + 1) (syr (test28Ray j)) = y then
                    (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) (k + 1) else 0))) := by
          intro k
          -- Product sum over `(x, j)` via Tonelli (`summable_prod_of_nonneg`)!
          let F : ℕ × ℕ → ℝ := fun p =>
            if p.1 % 2 = 1 ∧ sparseMap p.1 = y then
              (3 / (2 : ℝ) ^ sparseVal p.1) *
                ((if sparseIter k (test28Ray (p.2 + 1)) = p.1 then
                    (3 / (2 : ℝ) ^ test28A p.2) * sparseWeightProd (test28Ray (p.2 + 1)) k else 0) +
                 (if sparseIter k (syr (test28Ray p.2)) = p.1 then
                    (3 / (2 : ℝ) ^ syrVal (test28Ray p.2)) * sparseWeightProd (syr (test28Ray p.2)) k else 0))
            else 0
          have hF_nn : ∀ p : ℕ × ℕ, 0 ≤ F p := fun p => by
            dsimp [F]
            have h1 := (sparseWeightProd_bounds_45a (test28_ray_properties_and_non_repetition.2.2.1 (p.2 + 1)).2.2.2.2.1 k).1
            have h2 := (sparseWeightProd_bounds_45a (syr_spec_45a (test28Ray p.2)).2 k).1
            split_ifs <;> positivity
          have hcol : ∀ j : ℕ, HasSum (fun x : ℕ => F (x, j))
              ((if sparseIter (k + 1) (test28Ray (j + 1)) = y then
                  (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) (k + 1) else 0) +
               (if sparseIter (k + 1) (syr (test28Ray j)) = y then
                  (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) (k + 1) else 0)) := by
            intro j
            let x₁ := sparseIter k (test28Ray (j + 1))
            let x₂ := sparseIter k (syr (test28Ray j))
            have hx1_odd : x₁ % 2 = 1 :=
              sparseIter_odd_45a (test28_ray_properties_and_non_repetition.2.2.1 (j + 1)).2.2.2.2.1 k
            have hx2_odd : x₂ % 2 = 1 :=
              sparseIter_odd_45a (syr_spec_45a (test28Ray j)).2 k
            have hA : HasSum (fun x : ℕ =>
                if x % 2 = 1 ∧ sparseMap x = y then
                  (3 / (2 : ℝ) ^ sparseVal x) *
                    (if x₁ = x then (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) k else 0)
                else 0)
                (if sparseIter (k + 1) (test28Ray (j + 1)) = y then
                  (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) (k + 1) else 0) := by
              refine (hasSum_ite_eq x₁ _).congr_fun fun x => ?_
              by_cases hx : x = x₁
              · subst hx
                simp only [hx1_odd, true_and, ↓reduceIte]
                change (if sparseMap x₁ = y then (3 / (2 : ℝ) ^ sparseVal x₁) *
                    ((3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) k) else 0) =
                  if sparseMap x₁ = y then
                    (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) (k + 1) else 0
                split_ifs
                · unfold sparseWeightProd; rw [Finset.prod_range_succ]; ring
                · rfl
              · simp [hx, Ne.symm hx]
            have hB : HasSum (fun x : ℕ =>
                if x % 2 = 1 ∧ sparseMap x = y then
                  (3 / (2 : ℝ) ^ sparseVal x) *
                    (if x₂ = x then (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) k else 0)
                else 0)
                (if sparseIter (k + 1) (syr (test28Ray j)) = y then
                  (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) (k + 1) else 0) := by
              refine (hasSum_ite_eq x₂ _).congr_fun fun x => ?_
              by_cases hx : x = x₂
              · subst hx
                simp only [hx2_odd, true_and, ↓reduceIte]
                change (if sparseMap x₂ = y then (3 / (2 : ℝ) ^ sparseVal x₂) *
                    ((3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) k) else 0) =
                  if sparseMap x₂ = y then
                    (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) (k + 1) else 0
                split_ifs
                · unfold sparseWeightProd; rw [Finset.prod_range_succ]; ring
                · rfl
              · simp [hx, Ne.symm hx]
            exact (hA.add hB).congr_fun fun x => by dsimp [F, x₁, x₂]; split_ifs <;> ring
          have hprod_swap : Summable (fun p : ℕ × ℕ => F (p.2, p.1)) :=
            (summable_prod_of_nonneg (fun p => hF_nn (p.2, p.1))).mpr
              ⟨fun j => (hcol j).summable,
               (sparseDiffMaj_inner_summable_45a (k + 1) y).congr fun j => ((hcol j).tsum_eq).symm⟩
          have hprod : Summable F :=
            ((Equiv.prodComm ℕ ℕ).summable_iff (f := F)).mp hprod_swap
          have hrow_has := (summable_prod_of_nonneg hF_nn).mp hprod
          have htsum_eq : (∑' x : ℕ, ∑' j : ℕ, F (x, j)) =
              ∑' j : ℕ,
                ((if sparseIter (k + 1) (test28Ray (j + 1)) = y then
                    (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) (k + 1) else 0) +
                 (if sparseIter (k + 1) (syr (test28Ray j)) = y then
                    (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) (k + 1) else 0)) := by
            calc (∑' x : ℕ, ∑' j : ℕ, F (x, j))
                = ∑' p : ℕ × ℕ, F p := (hprod.tsum_prod' hrow_has.1).symm
              _ = ∑' p : ℕ × ℕ, F (p.2, p.1) := ((Equiv.prodComm ℕ ℕ).tsum_eq F).symm
              _ = ∑' j : ℕ, ∑' x : ℕ, F (x, j) := hprod_swap.tsum_prod' (fun j => (hcol j).summable)
              _ = _ := tsum_congr fun j => (hcol j).tsum_eq
          have hfinal_has : HasSum (fun x : ℕ => (2 : ℝ) ^ (n - 1 - k) * ∑' j : ℕ, F (x, j))
              ((2 : ℝ) ^ (n - 1 - k) * ∑' j : ℕ,
                ((if sparseIter (k + 1) (test28Ray (j + 1)) = y then
                    (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) (k + 1) else 0) +
                 (if sparseIter (k + 1) (syr (test28Ray j)) = y then
                    (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) (k + 1) else 0))) := by
            rw [← htsum_eq]
            exact (hrow_has.2.hasSum).mul_left _
          refine hfinal_has.congr_fun fun x => ?_
          dsimp [F]
          by_cases hx : x % 2 = 1 ∧ sparseMap x = y
          · simp only [hx, and_self, ↓reduceIte, tsum_mul_left]; ring
          · simp [hx]
        have hsum_all := hasSum_sum (s := Finset.range n) (fun k _ => hstep_push k)
        have hrhs_has : HasSum (fun x : ℕ => if x % 2 = 1 ∧ sparseMap x = y then
              (3 / (2 : ℝ) ^ sparseVal x) * sparseDiffMaj n x else 0)
            (∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - k) * ∑' j : ℕ,
              ((if sparseIter (k + 1) (test28Ray (j + 1)) = y then
                  (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) (k + 1) else 0) +
               (if sparseIter (k + 1) (syr (test28Ray j)) = y then
                  (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) (k + 1) else 0))) := by
          refine hsum_all.congr_fun fun x => ?_
          unfold sparseDiffMaj
          split_ifs
          · rw [Finset.mul_sum]
          · simp
        rw [← hrhs_has.tsum_eq]
        refine htri.trans ((hsum_norm.congr fun x => by split_ifs <;> simp).tsum_le_tsum (fun x => ?_) hrhs_has.summable)
        split_ifs with hx
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / (2 : ℝ) ^ sparseVal x)]
          exact mul_le_mul_of_nonneg_left (ih x hx.1) (by positivity)
        · simp
      exact h1
    -- Combine `hpart0` and `hpart_ind` into `sparseDiffMaj (n + 1) y`!
    rw [hdecomp]
    have htri := abs_add_le
      (sparseOp (fun x => sparseDensity n x - syrDensity n x) y)
      (sparseOp (syrDensity n) y - syrDensity (n + 1) y)
    have hmaj_split : sparseDiffMaj (n + 1) y =
        (2 : ℝ) ^ n * ∑' j : ℕ,
          ((if sparseIter 0 (test28Ray (j + 1)) = y then
              (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) 0 else 0) +
           (if sparseIter 0 (syr (test28Ray j)) = y then
              (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) 0 else 0)) +
        ∑ k ∈ Finset.range n,
          (2 : ℝ) ^ (n - 1 - k) * ∑' j : ℕ,
            ((if sparseIter (k + 1) (test28Ray (j + 1)) = y then
                (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) (k + 1) else 0) +
             (if sparseIter (k + 1) (syr (test28Ray j)) = y then
                (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) (k + 1) else 0)) := by
      unfold sparseDiffMaj
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.add_sub_cancel, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp : n - (k + 1) = n - 1 - k := by omega
      rw [hexp]
    linarith

/-- Quantitative `L^1` agreement between Sparse Test 28b and exact Collatz on `[1, X]`:
`(1 / X) * ∑_{y ≤ X odd} |ρ_n^*(y) - ρ_n(y)| ≤ 974 * 2^n * X^{-31/32}` for all `n ≥ 0, X ≥ 1`! -/
private lemma sparseDensity_l1_agreement_45a (n X : ℕ) (hX : 1 ≤ X) :
    (1 / (X : ℝ)) *
      (∑ y ∈ (Finset.range (X + 1)).filter (fun y => y % 2 = 1),
        |sparseDensity n y - syrDensity n y|) ≤
    974 * (2 : ℝ) ^ n * (X : ℝ) ^ (-(31 : ℝ) / 32) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  let oddX : Finset ℕ := (Finset.range (X + 1)).filter (fun y => y % 2 = 1)
  have hsum_maj : ∑ y ∈ oddX, |sparseDensity n y - syrDensity n y| ≤
      ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - k) *
        ∑' j : ℕ,
          ∑ y ∈ oddX,
            ((if sparseIter k (test28Ray (j + 1)) = y then
                (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) k else 0) +
             (if sparseIter k (syr (test28Ray j)) = y then
                (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) k else 0)) := by
    calc ∑ y ∈ oddX, |sparseDensity n y - syrDensity n y|
        ≤ ∑ y ∈ oddX, sparseDiffMaj n y :=
          Finset.sum_le_sum fun y hy => abs_sparseDensity_sub_syrDensity_le_maj_45a n y (Finset.mem_filter.mp hy).2
      _ = ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - k) *
            ∑ y ∈ oddX, ∑' j : ℕ,
              ((if sparseIter k (test28Ray (j + 1)) = y then
                  (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) k else 0) +
               (if sparseIter k (syr (test28Ray j)) = y then
                  (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) k else 0)) := by
          unfold sparseDiffMaj
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          exact (Summable.tsum_finsetSum fun y _ => sparseDiffMaj_inner_summable_45a k y).symm
  -- Bound each `k`-slice over `j`: split `test28Ray j ≤ X` (use `(3/2)^{k+1}`) vs `X < test28Ray j` (use `X / r_j`)!
  have hslice_le : ∀ k : ℕ,
      (∑' j : ℕ, ∑ y ∈ oddX,
        ((if sparseIter k (test28Ray (j + 1)) = y then
            (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) k else 0) +
         (if sparseIter k (syr (test28Ray j)) = y then
            (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) k else 0))) ≤
      2 * (129 * ((3 : ℝ) / 2) ^ (k + 1) + 100) * (X : ℝ) ^ ((1 : ℝ) / 32) := by
    intro k
    have hpt : ∀ j : ℕ,
        (∑ y ∈ oddX,
          ((if sparseIter k (test28Ray (j + 1)) = y then
              (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) k else 0) +
           (if sparseIter k (syr (test28Ray j)) = y then
              (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) k else 0))) ≤
        (if test28Ray j ≤ X then 2 * ((3 : ℝ) / 2) ^ (k + 1) else 0) +
        (if X < test28Ray j then 2 * (X : ℝ) * (1 / (test28Ray j : ℝ)) else 0) := by
      intro j
      have hr_odd := (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
      have hr_pos : (0 : ℝ) < (test28Ray j : ℝ) := by exact_mod_cast (show 0 < test28Ray j by omega)
      have ha1 : 1 ≤ test28A j := by
        rcases test28_ray_properties_and_non_repetition.1 j with h | h <;> omega
      have hs1 : 1 ≤ syrVal (test28Ray j) := syrVal_pos_45a hr_odd
      have hw1 := sparseWeightProd_bounds_45a (test28_ray_properties_and_non_repetition.2.2.1 (j + 1)).2.2.2.2.1 k
      have hw2 := sparseWeightProd_bounds_45a (syr_spec_45a (test28Ray j)).2 k
      -- Evaluate the two single-point sums over `oddX`
      have hsum1 : ∀ (z : ℕ) (w : ℝ), 0 ≤ w →
          (∑ y ∈ oddX, if z = y then w else 0) = if z ∈ oddX then w else 0 := by
        intro z w _
        by_cases hz : z ∈ oddX
        · simp only [hz, ↓reduceIte]
          rw [Finset.sum_eq_single z]
          · simp
          · intro y _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd hz hnot
        · simp only [hz, ↓reduceIte]
          refine Finset.sum_eq_zero fun y hy => ?_
          split_ifs with heq
          · exfalso; exact hz (heq ▸ hy)
          · rfl
      rw [Finset.sum_add_distrib,
        hsum1 _ _ (mul_nonneg (by positivity) hw1.1),
        hsum1 _ _ (mul_nonneg (by positivity) hw2.1)]
      by_cases hleX : test28Ray j ≤ X
      · have hnotlt : ¬ X < test28Ray j := by omega
        simp only [hleX, hnotlt, ↓reduceIte, add_zero]
        have hstep1 : 3 / (2 : ℝ) ^ test28A j ≤ 3 / 2 := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ test28A j := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
              _ ≤ (2 : ℝ) ^ test28A j := pow_le_pow_right₀ (by norm_num) ha1
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
        have hstep2 : 3 / (2 : ℝ) ^ syrVal (test28Ray j) ≤ 3 / 2 := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ syrVal (test28Ray j) := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
              _ ≤ (2 : ℝ) ^ syrVal (test28Ray j) := pow_le_pow_right₀ (by norm_num) hs1
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
        have hb1 : (if sparseIter k (test28Ray (j + 1)) ∈ oddX then
              (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) k else 0) ≤
            ((3 : ℝ) / 2) ^ (k + 1) := by
          split_ifs
          · rw [pow_succ']; exact mul_le_mul hstep1 hw1.2.1 hw1.1 (by positivity)
          · positivity
        have hb2 : (if sparseIter k (syr (test28Ray j)) ∈ oddX then
              (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) k else 0) ≤
            ((3 : ℝ) / 2) ^ (k + 1) := by
          split_ifs
          · rw [pow_succ']; exact mul_le_mul hstep2 hw2.2.1 hw2.1 (by positivity)
          · positivity
        linarith
      · have hltX : X < test28Ray j := by omega
        simp only [hleX, hltX, ↓reduceIte, zero_add]
        have hb1 : (if sparseIter k (test28Ray (j + 1)) ∈ oddX then
              (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) k else 0) ≤
            (X : ℝ) * (1 / (test28Ray j : ℝ)) := by
          split_ifs with hmem
          · have hyX : (sparseIter k (test28Ray (j + 1)) : ℝ) ≤ (X : ℝ) := by
              have h1 := (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
              exact_mod_cast (show sparseIter k (test28Ray (j + 1)) ≤ X by omega)
            have hstep : 3 / (2 : ℝ) ^ test28A j ≤ (test28Ray (j + 1) : ℝ) / (test28Ray j : ℝ) := by
              have hsp : (2 : ℝ) ^ test28A j * (test28Ray (j + 1) : ℝ) =
                  3 * (test28Ray j : ℝ) + (test28RayD j : ℝ) := by
                exact_mod_cast (test28_ray_properties_and_non_repetition.2.2.1 j).1
              rw [div_le_div_iff₀ (by positivity) hr_pos]
              have : (0 : ℝ) ≤ (test28RayD j : ℝ) := Nat.cast_nonneg _
              nlinarith
            have hr1_pos : (0 : ℝ) < (test28Ray (j + 1) : ℝ) := by
              have := (test28_ray_properties_and_non_repetition.2.2.1 (j + 1)).2.2.2.2.1
              exact_mod_cast (show 0 < test28Ray (j + 1) by omega)
            calc (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) k
                ≤ ((test28Ray (j + 1) : ℝ) / (test28Ray j : ℝ)) *
                    ((sparseIter k (test28Ray (j + 1)) : ℝ) / (test28Ray (j + 1) : ℝ)) :=
                  mul_le_mul hstep hw1.2.2 hw1.1 (by positivity)
              _ = (sparseIter k (test28Ray (j + 1)) : ℝ) * (1 / (test28Ray j : ℝ)) := by
                  field_simp [hr1_pos.ne', hr_pos.ne']
              _ ≤ (X : ℝ) * (1 / (test28Ray j : ℝ)) :=
                  mul_le_mul_of_nonneg_right hyX (by positivity)
          · positivity
        have hb2 : (if sparseIter k (syr (test28Ray j)) ∈ oddX then
              (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) k else 0) ≤
            (X : ℝ) * (1 / (test28Ray j : ℝ)) := by
          split_ifs with hmem
          · have hyX : (sparseIter k (syr (test28Ray j)) : ℝ) ≤ (X : ℝ) := by
              have h1 := (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
              exact_mod_cast (show sparseIter k (syr (test28Ray j)) ≤ X by omega)
            have hstep : 3 / (2 : ℝ) ^ syrVal (test28Ray j) ≤ (syr (test28Ray j) : ℝ) / (test28Ray j : ℝ) := by
              have hsp : (2 : ℝ) ^ syrVal (test28Ray j) * (syr (test28Ray j) : ℝ) =
                  3 * (test28Ray j : ℝ) + 1 := by exact_mod_cast (syr_spec_45a (test28Ray j)).1
              rw [div_le_div_iff₀ (by positivity) hr_pos]; nlinarith
            have hs_pos : (0 : ℝ) < (syr (test28Ray j) : ℝ) := by
              have := (syr_spec_45a (test28Ray j)).2
              exact_mod_cast (show 0 < syr (test28Ray j) by omega)
            calc (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) k
                ≤ ((syr (test28Ray j) : ℝ) / (test28Ray j : ℝ)) *
                    ((sparseIter k (syr (test28Ray j)) : ℝ) / (syr (test28Ray j) : ℝ)) :=
                  mul_le_mul hstep hw2.2.2 hw2.1 (by positivity)
              _ = (sparseIter k (syr (test28Ray j)) : ℝ) * (1 / (test28Ray j : ℝ)) := by
                  field_simp [hs_pos.ne', hr_pos.ne']
              _ ≤ (X : ℝ) * (1 / (test28Ray j : ℝ)) :=
                  mul_le_mul_of_nonneg_right hyX (by positivity)
          · positivity
        linarith
    -- Sum the two pieces over `j : ℕ`!
    have hfin_supp : ∃ J : ℕ, ∀ j : ℕ, J ≤ j → X < test28Ray j := by
      refine ⟨Nat.floor (128 * (X : ℝ)) + 2, fun j hj => ?_⟩
      have hlb := (test28_ray_properties_and_non_repetition.2.2.2.2.2.2.2 j).1
      have hH1 : (1 : ℝ) ≤ (test28H : ℝ) := by unfold test28H test28B test28N; norm_num
      have hN128 : (test28N : ℝ) = 128 := by unfold test28N; norm_num
      have hpow : (1 + (j : ℝ) / 128) ≤ (1 + (j : ℝ) / 128) ^ (32 : ℕ) :=
        le_self_pow₀ (by linarith [show (0 : ℝ) ≤ (j : ℝ) / 128 by positivity]) (by omega)
      have hj_gt : 128 * (X : ℝ) < (j : ℝ) := by
        have := Nat.lt_floor_add_one (128 * (X : ℝ))
        have h1 : (Nat.floor (128 * (X : ℝ)) + 1 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : Nat.floor (128 * (X : ℝ)) + 1 < j)
        linarith
      have hr_gt : (X : ℝ) < (test28Ray j : ℝ) := by
        change (test28H : ℝ) * (1 + (j : ℝ) / (test28N : ℝ)) ^ (32 : ℕ) ≤ (test28Ray j : ℝ) at hlb
        rw [hN128] at hlb
        nlinarith
      exact_mod_cast hr_gt
    obtain ⟨J_cut, hJ_cut⟩ := hfin_supp
    have hsum_leX : Summable (fun j : ℕ => if test28Ray j ≤ X then 2 * ((3 : ℝ) / 2) ^ (k + 1) else 0) :=
      summable_of_ne_finset_zero (s := Finset.range J_cut) fun j hj => by
        rw [Finset.mem_range] at hj; have := hJ_cut j (by omega); simp [show ¬ test28Ray j ≤ X by omega]
    have hsum_gtX : Summable (fun j : ℕ => if X < test28Ray j then 2 * (X : ℝ) * (1 / (test28Ray j : ℝ)) else 0) :=
      (sparseRay_sparsity_45a.2.1.mul_left (2 * (X : ℝ))).of_nonneg_of_le
        (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> [exact le_rfl; positivity])
    have hts_lhs : Summable (fun j : ℕ => ∑ y ∈ oddX,
        ((if sparseIter k (test28Ray (j + 1)) = y then
            (3 / (2 : ℝ) ^ test28A j) * sparseWeightProd (test28Ray (j + 1)) k else 0) +
         (if sparseIter k (syr (test28Ray j)) = y then
            (3 / (2 : ℝ) ^ syrVal (test28Ray j)) * sparseWeightProd (syr (test28Ray j)) k else 0))) :=
      summable_sum fun y _ => sparseDiffMaj_inner_summable_45a k y
    have hts_leX_val : (∑' j : ℕ, if test28Ray j ≤ X then 2 * ((3 : ℝ) / 2) ^ (k + 1) else 0) ≤
        2 * 129 * ((3 : ℝ) / 2) ^ (k + 1) * (X : ℝ) ^ ((1 : ℝ) / 32) := by
      rw [tsum_eq_sum (s := Finset.range J_cut) fun j hj => by
        rw [Finset.mem_range] at hj; have := hJ_cut j (by omega); simp [show ¬ test28Ray j ≤ X by omega]]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((Finset.range J_cut).filter (fun j => test28Ray j ≤ X)).card ≤
          ((Finset.range (X + 1)).filter (fun r => r ∈ sparseRay)).card := by
        refine Finset.card_le_card_of_injOn test28Ray ?_ (fun a _ b _ h => test28Ray_inj_45a h)
        intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact ⟨by omega, ⟨j, rfl⟩⟩
      have hcard_r : (((Finset.range J_cut).filter (fun j => test28Ray j ≤ X)).card : ℝ) ≤
          129 * (X : ℝ) ^ ((1 : ℝ) / 32) :=
        (by exact_mod_cast hcard_le : _ ≤ (((Finset.range (X + 1)).filter (fun r => r ∈ sparseRay)).card : ℝ)).trans
          (sparseRay_sparsity_45a.1 X hX)
      have hpow_nn : (0 : ℝ) ≤ 2 * ((3 : ℝ) / 2) ^ (k + 1) := by positivity
      nlinarith
    have hts_gtX_val : (∑' j : ℕ, if X < test28Ray j then 2 * (X : ℝ) * (1 / (test28Ray j : ℝ)) else 0) ≤
        2 * 100 * (X : ℝ) ^ ((1 : ℝ) / 32) := by
      have hpull : (∑' j : ℕ, if X < test28Ray j then 2 * (X : ℝ) * (1 / (test28Ray j : ℝ)) else 0) =
          2 * (X : ℝ) * ∑' j : ℕ, if X < test28Ray j then (1 : ℝ) / (test28Ray j : ℝ) else 0 := by
        rw [← tsum_mul_left]; refine tsum_congr fun j => by split_ifs <;> ring
      rw [hpull]
      have htl := sparseRay_sparsity_45a.2.2 X hX
      calc 2 * (X : ℝ) * (∑' j : ℕ, if X < test28Ray j then (1 : ℝ) / (test28Ray j : ℝ) else 0)
          ≤ 2 * (X : ℝ) * (100 * (X : ℝ) ^ (-(31 : ℝ) / 32)) :=
            mul_le_mul_of_nonneg_left htl (by positivity)
        _ = 2 * 100 * ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-(31 : ℝ) / 32)) := by rw [Real.rpow_one]; ring
        _ = 2 * 100 * (X : ℝ) ^ ((1 : ℝ) / 32) := by
            rw [← Real.rpow_add hX_pos]; congr 1; norm_num
    have hcomb := (hts_lhs.tsum_le_tsum hpt (hsum_leX.add hsum_gtX)).trans_eq (hsum_leX.tsum_add hsum_gtX)
    linarith
  -- Sum over `k ∈ Finset.range n` using `∑_{k < n} 2^{n-1-k} (3/2)^{k+1} ≤ 3 * 2^n` and `∑_{k < n} 2^{n-1-k} ≤ 2^n`!
  have hgeom1 : ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - k) * ((3 : ℝ) / 2) ^ (k + 1) ≤ 3 * (2 : ℝ) ^ n := by
    have hrew : ∀ k ∈ Finset.range n,
        (2 : ℝ) ^ (n - 1 - k) * ((3 : ℝ) / 2) ^ (k + 1) =
        ((3 : ℝ) / 4) * (2 : ℝ) ^ n * ((3 : ℝ) / 4) ^ k := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hpow2 : (2 : ℝ) ^ (n - 1 - k) * (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ n := by
        rw [← pow_add, show n - 1 - k + (k + 1) = n by omega]
      rw [div_pow, div_pow, pow_succ]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      rw [h4k]
      have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1 - k) * ((2 : ℝ) ^ k * 2) := by
        rw [← hpow2, pow_succ]
      rw [h2n, pow_succ (2 : ℝ) k]; field_simp [h2k]; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    have hgs : ∑ k ∈ Finset.range n, ((3 : ℝ) / 4) ^ k ≤ 4 := by
      rw [geom_sum_eq (by norm_num : (3 : ℝ) / 4 ≠ 1)]
      have hden : ((3 : ℝ) / 4) - 1 = -(1 / 4 : ℝ) := by norm_num
      rw [hden]
      have : (0 : ℝ) ≤ ((3 : ℝ) / 4) ^ n := by positivity
      linarith
    have hfac : (0 : ℝ) ≤ ((3 : ℝ) / 4) * (2 : ℝ) ^ n := by positivity
    nlinarith
  have hgeom2 : ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - k) ≤ (2 : ℝ) ^ n := by
    have hrew : ∀ k ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - k) = (2 : ℝ) ^ n * ((1 : ℝ) / 2) ^ (k + 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hpow2 : (2 : ℝ) ^ (n - 1 - k) * (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ n := by
        rw [← pow_add, show n - 1 - k + (k + 1) = n by omega]
      rw [← hpow2, one_div_pow]; field_simp
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    have hgs : ∑ k ∈ Finset.range n, ((1 : ℝ) / 2) ^ (k + 1) ≤ 1 := by
      have h1 : ∑ k ∈ Finset.range n, ((1 : ℝ) / 2) ^ (k + 1) =
          (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, ((1 : ℝ) / 2) ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
      rw [h1, geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
      have hden : ((1 : ℝ) / 2) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hden]
      have : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ n := by positivity
      linarith
    have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    nlinarith
  have htotal : ∑ y ∈ oddX, |sparseDensity n y - syrDensity n y| ≤
      974 * (2 : ℝ) ^ n * (X : ℝ) ^ ((1 : ℝ) / 32) := by
    calc ∑ y ∈ oddX, |sparseDensity n y - syrDensity n y|
        ≤ ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - k) *
            (2 * (129 * ((3 : ℝ) / 2) ^ (k + 1) + 100) * (X : ℝ) ^ ((1 : ℝ) / 32)) :=
          hsum_maj.trans (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hslice_le k) (by positivity))
      _ = (258 * (∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - k) * ((3 : ℝ) / 2) ^ (k + 1)) +
            200 * (∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - k))) * (X : ℝ) ^ ((1 : ℝ) / 32) := by
          rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (258 * (3 * (2 : ℝ) ^ n) + 200 * (2 : ℝ) ^ n) * (X : ℝ) ^ ((1 : ℝ) / 32) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 974 * (2 : ℝ) ^ n * (X : ℝ) ^ ((1 : ℝ) / 32) := by ring
  calc (1 / (X : ℝ)) * ∑ y ∈ oddX, |sparseDensity n y - syrDensity n y|
      ≤ (1 / (X : ℝ)) * (974 * (2 : ℝ) ^ n * (X : ℝ) ^ ((1 : ℝ) / 32)) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = 974 * (2 : ℝ) ^ n * ((X : ℝ) ^ ((1 : ℝ) / 32) / (X : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = 974 * (2 : ℝ) ^ n * (X : ℝ) ^ (-(31 : ℝ) / 32) := by
        rw [← Real.rpow_sub hX_pos]; norm_num

/-- **Pillar 3A Flagship (`sparse_test28b_spatial_laws_and_summable_variation`):**
Sparse Test 28b (`U_* = sparseMap`) satisfies:
1. Global bounded defect `1 ≤ sparseDefect x ≤ 47`, `sparseDefect x ≡ 1 (mod 6)` on all odd `x`,
   and fixed point `sparseMap 1 = 1`;
2. Ray sparsity `#(R ∩ [0, X]) ≤ 129 X^{1/32}` and `∑_{r ∈ R, r > X} 1 / r ≤ 100 X^{-31/32}`;
3. Quantitative `L^1` agreement `(1 / X) ∑_{y ≤ X odd} |ρ_n^*(y) - ρ_n(y)| ≤ 974 · 2^n · X^{-31/32}`,
   giving exponentially decaying error `O((2 / 3^{31/32})^n)` on `X = 2 · 3^n` (with `2 / 3^{31/32} < 1`);
4. Summable fine-scale `L^1` variation on growing initial ternary periods `2 · 3^{n + 1}`:
   `Summable (fun n => (1 / (2 · 3^{n+1})) ∑_{y < 2 · 3^{n+1} odd} |ρ_{n+1}^*(y) - ρ_n^*(y)|)`;
5. Exact spatial mod-`3^n` Syracuse laws: for every `n ≥ 1` and `z : ZMod (3^n)`,
   `lim_{X → ∞} (2 / X) ∑_{y ≤ X odd, (y : ZMod (3^n)) = z} ρ_n^*(y) = syrLaw n z`,
   hence identical spatial mod-`3^n` Fourier coefficients with `O_A(n^{-A})` Tao super-polynomial decay! -/
theorem sparse_test28b_spatial_laws_and_summable_variation :
    (sparseMap 1 = 1 ∧ ∀ x : ℕ, x % 2 = 1 →
      2 ^ sparseVal x * sparseMap x = 3 * x + sparseDefect x ∧
      1 ≤ sparseDefect x ∧ sparseDefect x ≤ 47 ∧ sparseDefect x % 6 = 1 ∧ sparseMap x % 2 = 1) ∧
    ((∀ X : ℕ, 1 ≤ X →
        (((Finset.range (X + 1)).filter (fun r => r ∈ sparseRay)).card : ℝ) ≤
          129 * (X : ℝ) ^ ((1 : ℝ) / 32)) ∧
      (∀ X : ℕ, 1 ≤ X →
        (∑' j : ℕ, if X < test28Ray j then (1 : ℝ) / (test28Ray j : ℝ) else 0) ≤
          100 * (X : ℝ) ^ (-(31 : ℝ) / 32))) ∧
    ((∀ n X : ℕ, 1 ≤ X →
        (1 / (X : ℝ)) * (∑ y ∈ (Finset.range (X + 1)).filter (fun y => y % 2 = 1),
          |sparseDensity n y - syrDensity n y|) ≤
        974 * (2 : ℝ) ^ n * (X : ℝ) ^ (-(31 : ℝ) / 32)) ∧
      ((2 : ℝ) / (3 : ℝ) ^ ((31 : ℝ) / 32) < 1) ∧
      (∀ n : ℕ,
        (1 / ((2 * 3 ^ n : ℕ) : ℝ)) *
          (∑ y ∈ (Finset.range (2 * 3 ^ n + 1)).filter (fun y => y % 2 = 1),
            |sparseDensity n y - syrDensity n y|) ≤
        974 * ((2 : ℝ) / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ n)) ∧
    Summable (fun n : ℕ =>
      (1 / ((2 * 3 ^ (n + 1) : ℕ) : ℝ)) *
        ∑ y ∈ (Finset.range (2 * 3 ^ (n + 1))).filter (fun y => y % 2 = 1),
          |sparseDensity (n + 1) y - sparseDensity n y|) ∧
    ((∀ n : ℕ, 1 ≤ n → ∀ z : ZMod (3 ^ n),
        Tendsto (fun X : ℕ =>
          (2 / (X : ℝ)) * ∑ y ∈ (Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z),
            sparseDensity n y)
          atTop (nhds (Collatz.Theory.syrLaw n z))) ∧
      (∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) →
        ‖Collatz.Theory.fourierCoeff (3 ^ m) (fun z => (Collatz.Theory.syrLaw m z : ℂ)) (ξ : ZMod (3 ^ m))‖ ≤
          C / (m : ℝ) ^ A)) := by
  have hbase_lt1 : (2 : ℝ) / (3 : ℝ) ^ ((31 : ℝ) / 32) < 1 := by
    rw [div_lt_one (by positivity)]
    have hpow : (2 : ℝ) ^ (32 : ℕ) < (3 : ℝ) ^ (31 : ℕ) := by norm_num
    have h1 := Real.rpow_lt_rpow (by positivity) hpow (by norm_num : (0 : ℝ) < 1 / 32)
    rw [← Real.rpow_natCast (2 : ℝ) 32, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (3 : ℝ) 31, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1; exact h1
  have hinit_err : ∀ n : ℕ,
      (1 / ((2 * 3 ^ n : ℕ) : ℝ)) *
        (∑ y ∈ (Finset.range (2 * 3 ^ n + 1)).filter (fun y => y % 2 = 1),
          |sparseDensity n y - syrDensity n y|) ≤
      974 * ((2 : ℝ) / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ n := by
    intro n
    have hX : 1 ≤ 2 * 3 ^ n := by have := Nat.one_le_pow n 3 (by decide); omega
    have h1 := sparseDensity_l1_agreement_45a n (2 * 3 ^ n) hX
    have h2 : (2 : ℝ) ^ n * ((2 * 3 ^ n : ℕ) : ℝ) ^ (-(31 : ℝ) / 32) ≤
        ((2 : ℝ) / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ n := by
      have hcast : ((2 * 3 ^ n : ℕ) : ℝ) = 2 * (3 : ℝ) ^ n := by push_cast; ring
      rw [hcast, Real.mul_rpow (by norm_num) (by positivity), div_pow]
      have h2le1 : (2 : ℝ) ^ (-(31 : ℝ) / 32) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      have h3eq : ((3 : ℝ) ^ n) ^ (-(31 : ℝ) / 32) = (((3 : ℝ) ^ ((31 : ℝ) / 32)) ^ n)⁻¹ := by
        rw [← Real.rpow_natCast (3 : ℝ) n, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((3 : ℝ) ^ ((31 : ℝ) / 32)) n, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      rw [h3eq, div_eq_mul_inv]
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n * (((3 : ℝ) ^ ((31 : ℝ) / 32)) ^ n)⁻¹ := by positivity
      calc (2 : ℝ) ^ n * ((2 : ℝ) ^ (-(31 : ℝ) / 32) * (((3 : ℝ) ^ ((31 : ℝ) / 32)) ^ n)⁻¹)
          = (2 : ℝ) ^ (-(31 : ℝ) / 32) * ((2 : ℝ) ^ n * (((3 : ℝ) ^ ((31 : ℝ) / 32)) ^ n)⁻¹) := by ring
        _ ≤ 1 * ((2 : ℝ) ^ n * (((3 : ℝ) ^ ((31 : ℝ) / 32)) ^ n)⁻¹) :=
            mul_le_mul_of_nonneg_right h2le1 hpos
        _ = (2 : ℝ) ^ n * (((3 : ℝ) ^ ((31 : ℝ) / 32)) ^ n)⁻¹ := one_mul _
    nlinarith
  -- Summable fine-scale variation on growing initial periods `2 · 3^{n + 1}` via triangle inequality + `tao_prop_1_14`!
  have hvar_summ : Summable (fun n : ℕ =>
      (1 / ((2 * 3 ^ (n + 1) : ℕ) : ℝ)) *
        ∑ y ∈ (Finset.range (2 * 3 ^ (n + 1))).filter (fun y => y % 2 = 1),
          |sparseDensity (n + 1) y - sparseDensity n y|) := by
    obtain ⟨C_tao, hC_pos, htao⟩ := Collatz.Wave6.FineScale.tao_prop_1_14 2 (by norm_num)
    have hgeom : Summable (fun n : ℕ => ((2 : ℝ) / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ n) :=
      summable_geometric_of_lt_one (by positivity) hbase_lt1
    have hinv2 : Summable (fun n : ℕ => C_tao / ((n : ℝ) ^ (2 : ℕ))) := by
      have h2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
      exact (h2.mul_left C_tao).congr fun n => by ring
    -- Compare for `n ≥ 1` (`summable_nat_add_iff 1`)
    rw [← summable_nat_add_iff 1]
    have hdom : Summable (fun k : ℕ =>
        974 * ((2 : ℝ) / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ (k + 2) +
        974 * ((2 : ℝ) / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ (k + 1) +
        C_tao / (((k + 1 : ℕ) : ℝ) ^ (2 : ℕ))) :=
      (((summable_nat_add_iff 2).mpr hgeom).mul_left 974).add
        (((summable_nat_add_iff 1).mpr hgeom).mul_left 974) |>.add ((summable_nat_add_iff 1).mpr hinv2)
    refine hdom.of_nonneg_of_le (fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) fun k => ?_
    let n := k + 1
    have hn1 : 1 ≤ n := by omega
    let oddP := (Finset.range (2 * 3 ^ (n + 1))).filter (fun y => y % 2 = 1)
    have hsub1 : oddP ⊆ (Finset.range (2 * 3 ^ (n + 1) + 1)).filter (fun y => y % 2 = 1) := by
      intro y hy; simp only [oddP, Finset.mem_filter, Finset.mem_range] at hy ⊢; exact ⟨by omega, hy.2⟩
    have htri : ∑ y ∈ oddP, |sparseDensity (n + 1) y - sparseDensity n y| ≤
        (∑ y ∈ oddP, |sparseDensity (n + 1) y - syrDensity (n + 1) y|) +
        (∑ y ∈ oddP, |syrDensity (n + 1) y - syrDensity n y|) +
        (∑ y ∈ oddP, |sparseDensity n y - syrDensity n y|) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      have h1 := abs_add_le (sparseDensity (n + 1) y - syrDensity (n + 1) y) (syrDensity (n + 1) y - sparseDensity n y)
      rw [show (sparseDensity (n + 1) y - syrDensity (n + 1) y) + (syrDensity (n + 1) y - sparseDensity n y) =
          sparseDensity (n + 1) y - sparseDensity n y by ring] at h1
      have h2 := abs_add_le (syrDensity (n + 1) y - syrDensity n y) (syrDensity n y - sparseDensity n y)
      rw [show (syrDensity (n + 1) y - syrDensity n y) + (syrDensity n y - sparseDensity n y) =
          syrDensity (n + 1) y - sparseDensity n y by ring,
        abs_sub_comm (syrDensity n y) (sparseDensity n y)] at h2
      linarith
    have hA : (1 / ((2 * 3 ^ (n + 1) : ℕ) : ℝ)) * ∑ y ∈ oddP, |sparseDensity (n + 1) y - syrDensity (n + 1) y| ≤
        974 * ((2 : ℝ) / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ (n + 1) := by
      calc _ ≤ (1 / ((2 * 3 ^ (n + 1) : ℕ) : ℝ)) *
              ∑ y ∈ (Finset.range (2 * 3 ^ (n + 1) + 1)).filter (fun y => y % 2 = 1),
                |sparseDensity (n + 1) y - syrDensity (n + 1) y| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => abs_nonneg _) (by positivity)
        _ ≤ 974 * ((2 : ℝ) / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ (n + 1) := hinit_err (n + 1)
    have hC : (1 / ((2 * 3 ^ (n + 1) : ℕ) : ℝ)) * ∑ y ∈ oddP, |sparseDensity n y - syrDensity n y| ≤
        974 * ((2 : ℝ) / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ n := by
      have hX : 1 ≤ 2 * 3 ^ (n + 1) := by have := Nat.one_le_pow (n + 1) 3 (by decide); omega
      have h1 := sparseDensity_l1_agreement_45a n (2 * 3 ^ (n + 1)) hX
      have hcast1 : ((2 * 3 ^ (n + 1) : ℕ) : ℝ) = 2 * (3 : ℝ) ^ (n + 1) := by push_cast; ring
      have h3 : (2 : ℝ) ^ n * ((2 * 3 ^ (n + 1) : ℕ) : ℝ) ^ (-(31 : ℝ) / 32) ≤
          ((2 : ℝ) / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ n := by
        rw [hcast1]
        have h3n_le : (3 : ℝ) ^ n ≤ 2 * (3 : ℝ) ^ (n + 1) := by
          rw [pow_succ (3 : ℝ) n]; linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ n by positivity]
        have hle3 : (2 * (3 : ℝ) ^ (n + 1)) ^ (-(31 : ℝ) / 32) ≤ ((3 : ℝ) ^ n) ^ (-(31 : ℝ) / 32) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h3n_le (by norm_num)
        have h3eq : ((3 : ℝ) ^ n) ^ (-(31 : ℝ) / 32) = (((3 : ℝ) ^ ((31 : ℝ) / 32)) ^ n)⁻¹ := by
          rw [show -(31 : ℝ) / 32 = -((31 : ℝ) / 32) by ring,
            ← Real.rpow_natCast (3 : ℝ) n, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((3 : ℝ) ^ ((31 : ℝ) / 32)) n, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_neg (by norm_num)]
          congr 1; ring
        rw [div_pow, div_eq_mul_inv ((2 : ℝ) ^ n), ← h3eq]
        exact mul_le_mul_of_nonneg_left hle3 (by positivity)
      have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg hsub1
        (f := fun y => |sparseDensity n y - syrDensity n y|) fun _ _ _ => abs_nonneg _
      have h1' : (1 / ((2 * 3 ^ (n + 1) : ℕ) : ℝ)) * ∑ y ∈ oddP, |sparseDensity n y - syrDensity n y| ≤
          974 * (2 : ℝ) ^ n * ((2 * 3 ^ (n + 1) : ℕ) : ℝ) ^ (-(31 : ℝ) / 32) :=
        (mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans h1
      nlinarith
    -- Middle term: exact bijection `y ∈ oddP ↔ z ∈ ZMod (3^{n+1})` + `tao_prop_1_14`!
    have hB : (1 / ((2 * 3 ^ (n + 1) : ℕ) : ℝ)) * ∑ y ∈ oddP, |syrDensity (n + 1) y - syrDensity n y| ≤
        C_tao / ((n : ℝ) ^ (2 : ℕ)) := by
      have hbij_zmod : ∑ y ∈ oddP, |syrDensity (n + 1) y - syrDensity n y| =
          ((3 : ℝ) ^ (n + 1)) * ∑ z : ZMod (3 ^ (n + 1)),
            |Collatz.Theory.syrLaw (n + 1) z - Collatz.Theory.syrLaw n (coarseProj n 1 z) / (3 : ℝ) ^ (1 : ℕ)| := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun y _ => (y : ZMod (3 ^ (n + 1)))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro y₁ hy₁ y₂ hy₂ heq
          simp only [oddP, Finset.mem_filter, Finset.mem_range] at hy₁ hy₂
          have hmod := (ZMod.natCast_eq_natCast_iff' y₁ y₂ (3 ^ (n + 1))).mp heq
          have h1 := Nat.mod_add_div y₁ (3 ^ (n + 1))
          have h2 := Nat.mod_add_div y₂ (3 ^ (n + 1))
          have hq1 : y₁ / 3 ^ (n + 1) < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hy₁.1)
          have hq2 : y₂ / 3 ^ (n + 1) < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hy₂.1)
          have h3odd : (3 ^ (n + 1)) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
          have hpar1 : (y₁ % 3 ^ (n + 1) + y₁ / 3 ^ (n + 1)) % 2 = 1 := by
            have hmul : (3 ^ (n + 1) * (y₁ / 3 ^ (n + 1))) % 2 = (y₁ / 3 ^ (n + 1)) % 2 := by
              rw [Nat.mul_mod, h3odd, one_mul, Nat.mod_mod]
            have hadd := congrArg (· % 2) h1
            rw [Nat.add_mod, hmul] at hadd
            rw [← Nat.add_mod] at hadd
            omega
          have hpar2 : (y₂ % 3 ^ (n + 1) + y₂ / 3 ^ (n + 1)) % 2 = 1 := by
            have hmul : (3 ^ (n + 1) * (y₂ / 3 ^ (n + 1))) % 2 = (y₂ / 3 ^ (n + 1)) % 2 := by
              rw [Nat.mul_mod, h3odd, one_mul, Nat.mod_mod]
            have hadd := congrArg (· % 2) h2
            rw [Nat.add_mod, hmul] at hadd
            rw [← Nat.add_mod] at hadd
            omega
          have hqeq : y₁ / 3 ^ (n + 1) = y₂ / 3 ^ (n + 1) := by
            rcases Nat.eq_zero_or_pos (y₁ / 3 ^ (n + 1)) with hq1z | hq1p <;>
              rcases Nat.eq_zero_or_pos (y₂ / 3 ^ (n + 1)) with hq2z | hq2p
            · omega
            · have hq21 : y₂ / 3 ^ (n + 1) = 1 := by omega
              rw [hq1z, hmod] at hpar1; rw [hq21] at hpar2; omega
            · have hq11 : y₁ / 3 ^ (n + 1) = 1 := by omega
              rw [hq11, hmod] at hpar1; rw [hq2z] at hpar2; omega
            · omega
          rw [← h1, ← h2, hmod, hqeq]
        · intro z _
          by_cases hzodd : z.val % 2 = 1
          · refine ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
            simp only [oddP, Finset.mem_filter, Finset.mem_range]
            exact ⟨by linarith [z.val_lt], hzodd⟩
          · refine ⟨z.val + 3 ^ (n + 1), ?_, ?_⟩
            · simp only [oddP, Finset.mem_filter, Finset.mem_range]
              have h3odd : (3 ^ (n + 1)) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
              exact ⟨by linarith [z.val_lt], by omega⟩
            · simp
        · intro y _
          unfold syrDensity syrDensityMod
          have hproj : coarseProj n 1 (y : ZMod (3 ^ (n + 1))) = (y : ZMod (3 ^ n)) := by
            simp [coarseProj]
          rw [hproj, pow_one, ← abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (n + 1)), ← abs_mul]
          congr 1
          rw [abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (n + 1)), mul_sub, pow_succ]
          field_simp
      rw [hbij_zmod]
      have htao_n := htao n 1 hn1
      have hrpow : (n : ℝ) ^ (-(2 : ℝ)) = 1 / ((n : ℝ) ^ (2 : ℕ)) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        rw [Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
      rw [hrpow] at htao_n
      have hdiv_eq : (1 / ((2 * 3 ^ (n + 1) : ℕ) : ℝ)) * (3 : ℝ) ^ (n + 1) = 1 / 2 := by
        push_cast; field_simp
      calc (1 / ((2 * 3 ^ (n + 1) : ℕ) : ℝ)) * ((3 : ℝ) ^ (n + 1) * _)
          = (1 / 2 : ℝ) * ∑ z : ZMod (3 ^ (n + 1)),
              |Collatz.Theory.syrLaw (n + 1) z - Collatz.Theory.syrLaw n (coarseProj n 1 z) / (3 : ℝ) ^ (1 : ℕ)| := by
            rw [← mul_assoc, hdiv_eq]
        _ ≤ (1 / 2 : ℝ) * (C_tao * (1 / (n : ℝ) ^ (2 : ℕ))) := mul_le_mul_of_nonneg_left htao_n (by norm_num)
        _ ≤ C_tao / (n : ℝ) ^ (2 : ℕ) := by
            have : 0 ≤ C_tao / (n : ℝ) ^ (2 : ℕ) := by positivity
            linarith [show (1 / 2 : ℝ) * (C_tao * (1 / (n : ℝ) ^ (2 : ℕ))) = (1 / 2) * (C_tao / (n : ℝ) ^ (2 : ℕ)) by ring]
    have hcomb := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ 1 / ((2 * 3 ^ (n + 1) : ℕ) : ℝ))
    rw [mul_add, mul_add] at hcomb
    dsimp [n] at hA hB hC hcomb ⊢
    linarith
  -- Part 5: Exact spatial mod-`3^n` Syracuse laws & `O_A(m^{-A})` Tao primitive Fourier decay!
  have hspatial_law : ∀ n : ℕ, 1 ≤ n → ∀ z : ZMod (3 ^ n),
      Tendsto (fun X : ℕ =>
        (2 / (X : ℝ)) * ∑ y ∈ (Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z),
          sparseDensity n y)
        atTop (nhds (Collatz.Theory.syrLaw n z)) := by
    intro n _ z
    have hcollatz_lim : Tendsto (fun X : ℕ =>
        (2 / (X : ℝ)) * ∑ y ∈ (Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z),
          syrDensity n y)
        atTop (nhds (Collatz.Theory.syrLaw n z)) := by
      let P := 2 * 3 ^ n
      have hP_pos : 0 < P := by positivity
      let r₀ : ℕ := if z.val % 2 = 1 then z.val else z.val + 3 ^ n
      have hr₀_spec : r₀ < P ∧ r₀ % 2 = 1 ∧ (r₀ : ZMod (3 ^ n)) = z := by
        have h3odd : (3 ^ n) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
        dsimp [r₀, P]
        split_ifs with h
        · exact ⟨by linarith [z.val_lt], h, ZMod.natCast_zmod_val z⟩
        · exact ⟨by linarith [z.val_lt], by omega, by simp⟩
      have hcount_sand : ∀ X : ℕ,
          (X / P : ℕ) ≤ ((Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z)).card ∧
          ((Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z)).card ≤ X / P + 1 := by
        intro X
        have hiff : ∀ y : ℕ, (y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z) ↔ y % P = r₀ := by
          intro y
          constructor
          · rintro ⟨hyodd, hyz⟩
            have hmod3 : y % 3 ^ n = r₀ % 3 ^ n :=
              (ZMod.natCast_eq_natCast_iff' y r₀ (3 ^ n)).mp (hyz.trans hr₀_spec.2.2.symm)
            have h3odd : (3 ^ n) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
            have hP_mod2 : (y % P) % 2 = 1 := by
              rw [Nat.mod_mod_of_dvd y (dvd_mul_right 2 _)]; exact hyodd
            have hP_mod3 : (y % P) % 3 ^ n = r₀ % 3 ^ n := by
              rw [Nat.mod_mod_of_dvd y (dvd_mul_left (3 ^ n) 2)]; exact hmod3
            have hlt1 : y % P < 2 * 3 ^ n := Nat.mod_lt y hP_pos
            have hq1 : (y % P) / 3 ^ n < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt1)
            have hq2 : r₀ / 3 ^ n < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr₀_spec.1)
            have hd1 := Nat.mod_add_div (y % P) (3 ^ n)
            have hd2 := Nat.mod_add_div r₀ (3 ^ n)
            have hpar1 : ((y % P) % 3 ^ n + (y % P) / 3 ^ n) % 2 = 1 := by
              have hmul : (3 ^ n * ((y % P) / 3 ^ n)) % 2 = ((y % P) / 3 ^ n) % 2 := by
                rw [Nat.mul_mod, h3odd, one_mul, Nat.mod_mod]
              have hadd := congrArg (· % 2) hd1
              rw [Nat.add_mod, hmul, ← Nat.add_mod] at hadd; omega
            have hpar2 : (r₀ % 3 ^ n + r₀ / 3 ^ n) % 2 = 1 := by
              have hmul : (3 ^ n * (r₀ / 3 ^ n)) % 2 = (r₀ / 3 ^ n) % 2 := by
                rw [Nat.mul_mod, h3odd, one_mul, Nat.mod_mod]
              have hadd := congrArg (· % 2) hd2
              rw [Nat.add_mod, hmul, ← Nat.add_mod] at hadd; omega
            have hqeq : (y % P) / 3 ^ n = r₀ / 3 ^ n := by
              rcases Nat.eq_zero_or_pos ((y % P) / 3 ^ n) with hq1z | hq1p <;>
                rcases Nat.eq_zero_or_pos (r₀ / 3 ^ n) with hq2z | hq2p
              · omega
              · have hq21 : r₀ / 3 ^ n = 1 := by omega
                rw [hq1z, hP_mod3] at hpar1; rw [hq21] at hpar2; omega
              · have hq11 : (y % P) / 3 ^ n = 1 := by omega
                rw [hq11, hP_mod3] at hpar1; rw [hq2z] at hpar2; omega
              · omega
            rw [← hd1, ← hd2, hP_mod3, hqeq]
          · intro hmod
            refine ⟨?_, ?_⟩
            · rw [← Nat.mod_mod_of_dvd y (dvd_mul_right 2 _), hmod]; exact hr₀_spec.2.1
            · rw [← hr₀_spec.2.2]
              exact (ZMod.natCast_eq_natCast_iff' y r₀ (3 ^ n)).mpr
                (by rw [← Nat.mod_mod_of_dvd y (dvd_mul_left (3 ^ n) 2), hmod])
        have hlow : (Finset.range (X / P)).image (fun q => r₀ + q * P) ⊆
            (Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z) := by
          intro y hy
          rw [Finset.mem_image] at hy
          rcases hy with ⟨q, hq, rfl⟩
          rw [Finset.mem_range] at hq
          rw [Finset.mem_filter, Finset.mem_range, hiff]
          refine ⟨?_, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀_spec.1]⟩
          have hq1 : (q + 1) * P ≤ (X / P) * P := Nat.mul_le_mul_right P hq
          have hdiv := Nat.div_mul_le_self X P
          nlinarith [hr₀_spec.1]
        have hup : (Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z) ⊆
            (Finset.range (X / P + 1)).image (fun q => r₀ + q * P) := by
          intro y hy
          rw [Finset.mem_filter, Finset.mem_range, hiff] at hy
          rw [Finset.mem_image]
          refine ⟨y / P, Finset.mem_range.mpr ?_, ?_⟩
          · have : y / P ≤ X / P := Nat.div_le_div_right (by omega)
            omega
          · rw [← hy.2, mul_comm (y / P)]; exact Nat.mod_add_div y P
        have hinj : Function.Injective (fun q : ℕ => r₀ + q * P) := fun q₁ q₂ h =>
          Nat.eq_of_mul_eq_mul_right hP_pos (Nat.add_left_cancel h)
        refine ⟨?_, ?_⟩
        · calc X / P = ((Finset.range (X / P)).image (fun q => r₀ + q * P)).card := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
            _ ≤ _ := Finset.card_le_card hlow
        · calc _ ≤ ((Finset.range (X / P + 1)).image (fun q => r₀ + q * P)).card := Finset.card_le_card hup
            _ = X / P + 1 := by rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      have hconst : ∀ X : ℕ,
          (2 / (X : ℝ)) * (∑ y ∈ (Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z),
            syrDensity n y) =
          (((Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z)).card : ℝ) *
            (2 * (3 : ℝ) ^ n / (X : ℝ)) * Collatz.Theory.syrLaw n z := by
        intro X
        have hsum : ∑ y ∈ (Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z),
              syrDensity n y =
            (((Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z)).card : ℝ) *
              ((3 : ℝ) ^ n * Collatz.Theory.syrLaw n z) := by
          have hcon : ∀ y ∈ (Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z),
              syrDensity n y = (3 : ℝ) ^ n * Collatz.Theory.syrLaw n z := by
            intro y hy; unfold syrDensity syrDensityMod; rw [(Finset.mem_filter.mp hy).2.2]
          rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
        rw [hsum]; ring
      simp_rw [hconst]
      have hratio_one : Tendsto (fun X : ℕ =>
          (((Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z)).card : ℝ) *
            (2 * (3 : ℝ) ^ n / (X : ℝ))) atTop (nhds 1) := by
        have hlow_lim : Tendsto (fun X : ℕ => (1 : ℝ) - (P : ℝ) / (X : ℝ)) atTop (nhds 1) := by
          have h0 : Tendsto (fun X : ℕ => (P : ℝ) * (1 / (X : ℝ))) atTop (nhds 0) := by
            simpa only [mul_zero] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (P : ℝ)
          simpa only [sub_zero] using (tendsto_const_nhds.sub (h0.congr fun X => by ring))
        have hup_lim : Tendsto (fun X : ℕ => (1 : ℝ) + (P : ℝ) / (X : ℝ)) atTop (nhds 1) := by
          have h0 : Tendsto (fun X : ℕ => (P : ℝ) * (1 / (X : ℝ))) atTop (nhds 0) := by
            simpa only [mul_zero] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (P : ℝ)
          simpa only [add_zero] using (tendsto_const_nhds.add (h0.congr fun X => by ring))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim
          (eventually_atTop.mpr ⟨1, fun X hX => ?_⟩) (eventually_atTop.mpr ⟨1, fun X hX => ?_⟩)
        · have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
          have hPcast : (P : ℝ) = 2 * (3 : ℝ) ^ n := by dsimp [P]; push_cast; ring
          have hc : ((X / P : ℕ) : ℝ) ≤
              (((Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z)).card : ℝ) := by
            exact_mod_cast (hcount_sand X).1
          have hdiv_lb : (X : ℝ) - (P : ℝ) ≤ ((X / P : ℕ) : ℝ) * (P : ℝ) := by
            have h1 : X < (X / P + 1) * P := by
              have hq := Nat.div_add_mod X P
              have hm := Nat.mod_lt X hP_pos
              nlinarith
            have h1r : (X : ℝ) < (((X / P : ℕ) : ℝ) + 1) * (P : ℝ) := by exact_mod_cast h1
            linarith
          rw [← hPcast, mul_div_assoc', le_div_iff₀ hXpos, sub_mul, div_mul_cancel₀ _ hXpos.ne', one_mul]
          exact hdiv_lb.trans (mul_le_mul_of_nonneg_right hc (by positivity))
        · have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
          have hPcast : (P : ℝ) = 2 * (3 : ℝ) ^ n := by dsimp [P]; push_cast; ring
          have hc : (((Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z)).card : ℝ) ≤
              ((X / P + 1 : ℕ) : ℝ) := by
            exact_mod_cast (hcount_sand X).2
          have hdiv_ub : ((X / P : ℕ) : ℝ) * (P : ℝ) ≤ (X : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self X P
          rw [← hPcast, mul_div_assoc', div_le_iff₀ hXpos, add_mul, div_mul_cancel₀ _ hXpos.ne', one_mul]
          have h1 : (((X / P + 1 : ℕ) : ℝ)) * (P : ℝ) ≤ (X : ℝ) + (P : ℝ) := by push_cast; linarith
          exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h1
      simpa only [one_mul] using hratio_one.mul_const (Collatz.Theory.syrLaw n z)
    have hdiff_zero : Tendsto (fun X : ℕ =>
        (2 / (X : ℝ)) * ∑ y ∈ (Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z),
          (sparseDensity n y - syrDensity n y))
        atTop (nhds 0) := by
      have hdom : Tendsto (fun X : ℕ => (2 * 974 * (2 : ℝ) ^ n) * (X : ℝ) ^ (-(31 : ℝ) / 32)) atTop (nhds 0) := by
        have h1 : Tendsto (fun x : ℝ => x ^ (-(31 : ℝ) / 32)) atTop (nhds 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 31 / 32)).congr fun x => by
            congr 1; ring
        have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul (2 * 974 * (2 : ℝ) ^ n)
        simpa only [mul_zero, Function.comp_apply] using h2
      refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun X hX => ?_⟩) hdom
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (X : ℝ))]
      have hsub : (Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z) ⊆
          (Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1) := by
        intro y hy; simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.1⟩
      calc (2 / (X : ℝ)) * |∑ y ∈ (Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z),
              (sparseDensity n y - syrDensity n y)|
          ≤ (2 / (X : ℝ)) * ∑ y ∈ (Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1 ∧ (y : ZMod (3 ^ n)) = z),
              |sparseDensity n y - syrDensity n y| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ 2 * ((1 / (X : ℝ)) * ∑ y ∈ (Finset.range (X + 1)).filter (fun y : ℕ => y % 2 = 1),
              |sparseDensity n y - syrDensity n y|) := by
            rw [show (2 / (X : ℝ)) = 2 * (1 / (X : ℝ)) by ring, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _) (by positivity))
              (by norm_num)
        _ ≤ 2 * (974 * (2 : ℝ) ^ n * (X : ℝ) ^ (-(31 : ℝ) / 32)) :=
            mul_le_mul_of_nonneg_left (sparseDensity_l1_agreement_45a n X hX) (by norm_num)
        _ = (2 * 974 * (2 : ℝ) ^ n) * (X : ℝ) ^ (-(31 : ℝ) / 32) := by ring
    have hsum := hcollatz_lim.add hdiff_zero
    rw [add_zero] at hsum
    refine hsum.congr fun X => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun y _ => by ring
  -- Part 5b: Direct reuse of Wave 23B's `tao_fourier_superpolynomial_decay`
  have htao_four : ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) →
      ‖Collatz.Theory.fourierCoeff (3 ^ m) (fun z => (Collatz.Theory.syrLaw m z : ℂ)) (ξ : ZMod (3 ^ m))‖ ≤
        C / (m : ℝ) ^ A := by
    intro A
    obtain ⟨C, hC, hbd⟩ := tao_fourier_superpolynomial_decay.1 A
    refine ⟨C, hC, fun {m} hm ξ hξ => ?_⟩
    have hbridge := (taoMu_eq_syrLawQ_and_fourierMu_eq_fourierCoeff m).2 ξ
    have hmass : (fun z : ZMod (3 ^ m) => (Collatz.Theory.syrLaw m z : ℂ)) = Collatz.Wave5.syrMass m := by
      funext z; rfl
    rw [hmass, ← hbridge]
    exact (hbd hm ξ hξ).1
  exact ⟨⟨sparseMap_global_spec_45a.1, fun x hx =>
      let h := sparseMap_global_spec_45a.2 x hx
      ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩,
    ⟨sparseRay_sparsity_45a.1, sparseRay_sparsity_45a.2.2⟩,
    ⟨sparseDensity_l1_agreement_45a, hbase_lt1, hinit_err⟩,
    hvar_summ,
    ⟨hspatial_law, htao_four⟩⟩

/-! ### Subsection 3.2: Killed Operator `A^∘`, First-Entry Masses, Unconditional Positive Escaping Flux `F_R^* > 0`, Exact Cutoff Shift & Fejér Energy Lower Bound -/

/-- Outgoing Collatz pushforward restricted to the sparse ray `R`: `(A_R f)(y)`. -/
noncomputable def rayOutPush (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑' x : ℕ, if x % 2 = 1 ∧ x ∈ sparseRay ∧ syr x = y then rDisc x * f x else 0

/-- Forward shift pushforward along the sparse ray `R`: `(R_shift f)(y)`. -/
noncomputable def rayShiftPush (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑' x : ℕ, if x % 2 = 1 ∧ x ∈ sparseRay ∧ sparseMap x = y then sparseRDisc x * f x else 0

/-- Killed initial localized source `q_0^∘ = -A_R R_0`. -/
noncomputable def killedSource0 (y : ℕ) : ℝ :=
  -rayOutPush (syrRecip 0) y

/-- Killed depth-`m` localized source `q_{m+1}^∘ = D_m - A_R E_m`. -/
noncomputable def killedSourceSucc (m y : ℕ) : ℝ :=
  locSource m y - rayOutPush (extCut m) y

/-- Perturbed initial localized source `q_0^* = (A_* - A) R_0 = R_shift R_0 - A_R R_0`. -/
noncomputable def sparseQ0 (y : ℕ) : ℝ :=
  rayShiftPush (syrRecip 0) y - rayOutPush (syrRecip 0) y

/-- Perturbed depth-`m` localized source `q_{m+1}^* = D_m + (R_shift - A_R) E_m`. -/
noncomputable def sparseSourceSucc (m y : ℕ) : ℝ :=
  locSource m y + rayShiftPush (extCut m) y - rayOutPush (extCut m) y

/-- Perturbed reciprocal density `R_n^* = A_*^n R_0`. -/
noncomputable def sparseRecip (n y : ℕ) : ℝ :=
  sparseDiscPushIter n (syrRecip 0) y

/-- Perturbed reciprocal depth increment `b_n^* = R_{n+1}^* - R_n^*`. -/
noncomputable def sparseRecipDiff (n y : ℕ) : ℝ :=
  sparseRecip (n + 1) y - sparseRecip n y

/-- Sparse Test 28b twisted single-step Mellin loss `λ_ℓ^*(x)`. -/
noncomputable def sparseTwistedLoss (ℓ : ℤ) (x : ℕ) : ℂ :=
  1 - (sparseRDisc x : ℂ) *
    cPhase (dyadicFreq ℓ * Real.log (1 + (sparseDefect x : ℝ) / (3 * (x : ℝ))))

/-- Dyadic Mellin pairing `⟨q_0^*, P_ℓ⟩ = ∑_{y odd} q_0^*(y) y^{i τ_ℓ}`. -/
noncomputable def sparseQ0Mellin (ℓ : ℤ) : ℂ :=
  ∑' y : ℕ, if y % 2 = 1 then (sparseQ0 y : ℂ) * dyadicPhase ℓ (y : ℝ) else 0

/-- Exact perturbed Mellin cutoff constant `C_*(ℓ)`. -/
noncomputable def sparseCutoffConst (ℓ : ℤ) : ℂ :=
  (fullDyadicMellin 0 ℓ + sparseQ0Mellin ℓ) +
    ∑' x : ℕ, if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x else 0

/-- Pointwise twisted trace `T_ℓ^*(x) = 1 + ∑'_{n : ℕ} ω_ℓ^n (ρ_{n+1}^*(x) - ρ_n^*(x))`. -/
noncomputable def sparseTwistedTrace (ℓ : ℤ) (x : ℕ) : ℂ :=
  1 + ∑' n : ℕ, (omegaPhase ℓ) ^ n * ((sparseDensity (n + 1) x - sparseDensity n x : ℝ) : ℂ)

/-- Sparse Test 28b twisted total defect `S_ℓ^*`. -/
noncomputable def sparseTotalDefect (ℓ : ℤ) : ℂ :=
  ∑' x : ℕ, if x % 2 = 1 then
    (1 / (x : ℂ)) * sparseTwistedTrace ℓ x * dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x
  else 0

/-- Exact 3-fate limiting Mellin phase `lim_{K → ∞} ω_ℓ^K r_*(z, K) (U_*^K z)^{i τ_ℓ}` for odd `z`. -/
noncomputable def sparseSourceLimit (ℓ : ℤ) (z : ℕ) : ℂ :=
  if h : ∃ k : ℕ, syrOdd z k ∈ sparseRay then
    let k₀ := Nat.find h
    let j := Classical.choose (Nat.find_spec h)
    ((rDiscProd z k₀ * sparseRayRInf j : ℝ) : ℂ) *
      (omegaPhase ℓ) ^ ((k₀ : ℤ) - (j : ℤ)) * dyadicPhase ℓ test28RayQ
  else if IsDivergentOrbit z then
    (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight z)
  else 0

/-- Sparse Test 28b atomic escape Fourier transform `μ̂_*(ℓ)`. -/
noncomputable def sparseAtomicFourierCoeff (ℓ : ℤ) : ℂ :=
  (∑' z : ℕ, if z % 2 = 1 then (sparseQ0 z : ℂ) * sparseSourceLimit ℓ z else 0) +
    ∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) *
      ∑' z : ℕ, if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * sparseSourceLimit ℓ z else 0

/-- Surviving Fate-2 flux `F_B^∘` carried by a divergent Collatz component `B` avoiding `R`. -/
noncomputable def killedCompFlux (B : DivComp) : ℝ :=
  (∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then
      killedSource0 z * rDiscInf z else 0) +
    ∑' m : ℕ, ∑' z : ℕ,
      if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then
        killedSourceSucc m z * rDiscInf z else 0

/-- Phase-free Fejér-weighted mean-square energy `E_L^*` of Sparse Test 28b. -/
noncomputable def sparseFejerEnergy (L : ℕ) : ℝ :=
  fejerL2Sq L sparseTotalDefect

private lemma syrOdd_succ_45a (x k : ℕ) : syrOdd x (k + 1) = syr (syrOdd x k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (syr x)

private lemma syrOdd_odd_45a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) : syrOdd x k % 2 = 1 := by
  induction k with
  | zero => exact hx
  | succ k _ => rw [syrOdd_succ_45a]; exact (syr_spec_45a _).2

private lemma syrOdd_add_45a (x a b : ℕ) : syrOdd x (a + b) = syrOdd (syrOdd x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, syrOdd_succ_45a, syrOdd_succ_45a, ih]

private lemma isDivergentOrbit_syr_iff_45a {x : ℕ} (hx : x % 2 = 1) :
    IsDivergentOrbit (syr x) ↔ IsDivergentOrbit x := by
  constructor
  · intro hdiv
    let B : DivComp := Quotient.mk divCompSetoid ⟨syr x, (syr_spec_45a x).2, hdiv⟩
    have hin : inDivComp B (syr x) := ⟨⟨(syr_spec_45a x).2, hdiv⟩, rfl⟩
    exact ((inDivComp_syr_iff hx).mpr hin).1.2
  · intro hdiv
    let B : DivComp := Quotient.mk divCompSetoid ⟨x, hx, hdiv⟩
    have hin : inDivComp B x := ⟨⟨hx, hdiv⟩, rfl⟩
    exact ((inDivComp_syr_iff hx).mp hin).1.2

private lemma isDivergentOrbit_syrOdd_iff_45a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    IsDivergentOrbit (syrOdd x k) ↔ IsDivergentOrbit x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [syrOdd_succ_45a, isDivergentOrbit_syr_iff_45a (syrOdd_odd_45a hx k), ih]

private lemma dyadicPhase_bernsteinHeight_iter_45a (ℓ : ℤ) {z : ℕ}
    (hz : z % 2 = 1) (hdiv : IsDivergentOrbit z) (k : ℕ) :
    (omegaPhase ℓ) ^ k * dyadicPhase ℓ (bernsteinHeight (syrOdd z k)) =
      dyadicPhase ℓ (bernsteinHeight z) := by
  have hQ_pos : 0 < bernsteinHeight z := by
    unfold bernsteinHeight
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    have hR_pos : 0 < rDiscInf z := rDiscInf_pos_of_divergent hz hdiv
    positivity
  rw [bernsteinHeight_iter hz hdiv k]
  have hinv := dyadic_phase_mul_two_pow_invariant ℓ (syrValSum z k)
    (by positivity : 0 < ((3 : ℝ) ^ k / (2 : ℝ) ^ syrValSum z k) * bernsteinHeight z)
  rw [← hinv]
  have hcancel : (2 : ℝ) ^ syrValSum z k * (((3 : ℝ) ^ k / (2 : ℝ) ^ syrValSum z k) * bernsteinHeight z) =
      (3 : ℝ) ^ k * bernsteinHeight z := by
    have h2ne : (2 : ℝ) ^ syrValSum z k ≠ 0 := by positivity
    field_simp [h2ne]
  rw [hcancel]
  unfold dyadicPhase omegaPhase cPhase
  rw [Real.log_mul (by positivity) hQ_pos.ne', Real.log_pow, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma atomicPhase_cPhase_eq_45a (ℓ : ℤ) (m : ℕ) {z : ℕ} :
    cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) =
      (omegaPhase ℓ) ^ (m + 1) * dyadicPhase ℓ (bernsteinHeight z) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hfract : atomicPhaseMod1 m z = atomicPhase m z - (Int.floor (atomicPhase m z) : ℝ) := rfl
  have hper : cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) =
      cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhase m z) := by
    rw [hfract]
    unfold cPhase
    have harg : Complex.I * ((2 * Real.pi * (ℓ : ℝ) * (atomicPhase m z - (Int.floor (atomicPhase m z) : ℝ)) : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi * (ℓ : ℝ) * atomicPhase m z : ℝ) : ℂ) +
        ((-(ℓ * Int.floor (atomicPhase m z)) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hper]
  unfold omegaPhase dyadicPhase dyadicFreq atomicPhase cPhase
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; field_simp [hlog2]; ring

private lemma rDisc_bounds_45a (x : ℕ) : 0 ≤ rDisc x ∧ rDisc x ≤ 1 := by
  unfold rDisc
  constructor
  · positivity
  · rw [div_le_one (by positivity)]; linarith

private lemma finset_prod_le_one_45a {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have hpa := h0 a (Finset.mem_cons_self _ _)
    have h1a := h1 a (Finset.mem_cons_self _ _)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_cons_of_mem hi)
    have h1s : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_cons_of_mem hi)) (fun i hi => h1 i (Finset.mem_cons_of_mem hi))
    nlinarith

private lemma rDiscProd_bounds_45a (x k : ℕ) : 0 ≤ rDiscProd x k ∧ rDiscProd x k ≤ 1 := by
  unfold rDiscProd
  exact ⟨Finset.prod_nonneg fun i _ => (rDisc_bounds_45a _).1,
         finset_prod_le_one_45a _ (fun i _ => (rDisc_bounds_45a _).1) (fun i _ => (rDisc_bounds_45a _).2)⟩

private lemma rDiscProd_add_45a (x a b : ℕ) :
    rDiscProd x (a + b) = rDiscProd x a * rDiscProd (syrOdd x a) b := by
  unfold rDiscProd
  rw [Finset.prod_range_add]
  congr 1; refine Finset.prod_congr rfl fun i _ => by rw [syrOdd_add_45a]

private lemma sparseRDisc_bounds_45a {x : ℕ} (hx : x % 2 = 1) :
    0 < sparseRDisc x ∧ sparseRDisc x < 1 ∧
    (x ∉ sparseRay → sparseRDisc x = rDisc x) ∧
    (1 / (x : ℝ) ≤ 50 * (1 - sparseRDisc x)) := by
  have hsp := sparseMap_global_spec_45a.2 x hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hd1 : (1 : ℝ) ≤ (sparseDefect x : ℝ) := by exact_mod_cast hsp.2.2.1
  have hd47 : (sparseDefect x : ℝ) ≤ 47 := by exact_mod_cast hsp.2.2.2.1
  have hden : 0 < 3 * (x : ℝ) + (sparseDefect x : ℝ) := by linarith
  refine ⟨by unfold sparseRDisc; positivity, by unfold sparseRDisc; rw [div_lt_one hden]; linarith,
    fun hnot => by
      unfold sparseRDisc rDisc
      have hdef1 : sparseDefect x = 1 := (sparseMap_off_ray_45a hnot).2.2
      rw [hdef1]; norm_num, ?_⟩
  have hsub : 1 - sparseRDisc x = (sparseDefect x : ℝ) / (3 * (x : ℝ) + (sparseDefect x : ℝ)) := by
    unfold sparseRDisc; field_simp [hden.ne']; ring
  rw [hsub, div_le_iff₀ hxpos]
  have hnum : 3 * (x : ℝ) + (sparseDefect x : ℝ) ≤ 50 * (x : ℝ) * (sparseDefect x : ℝ) := by nlinarith
  have hmul := (div_le_div_of_nonneg_right hnum hden.le)
  rw [div_self hden.ne'] at hmul
  calc (1 : ℝ) ≤ 50 * (x : ℝ) * (sparseDefect x : ℝ) / (3 * (x : ℝ) + (sparseDefect x : ℝ)) := hmul
    _ = 50 * ((sparseDefect x : ℝ) / (3 * (x : ℝ) + (sparseDefect x : ℝ))) * (x : ℝ) := by ring

private lemma sparseRDiscProd_bounds_45a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    0 < sparseRDiscProd x k ∧ sparseRDiscProd x k ≤ 1 := by
  unfold sparseRDiscProd
  exact ⟨Finset.prod_pos fun i _ => (sparseRDisc_bounds_45a (sparseIter_odd_45a hx i)).1,
         finset_prod_le_one_45a _ (fun i _ => (sparseRDisc_bounds_45a (sparseIter_odd_45a hx i)).1.le)
           (fun i _ => (sparseRDisc_bounds_45a (sparseIter_odd_45a hx i)).2.1.le)⟩

private lemma sparseDiscPush_eq_sparseOp_div_45a (f : ℕ → ℝ) (y : ℕ) :
    sparseDiscPush (fun x => if x % 2 = 1 then f x / (x : ℝ) else 0) y =
      if y % 2 = 1 then sparseOp f y / (y : ℝ) else 0 := by
  unfold sparseDiscPush sparseOp
  by_cases hy : y % 2 = 1
  · simp only [hy, ↓reduceIte]
    rw [← tsum_div_const]
    refine tsum_congr fun x => ?_
    by_cases h : x % 2 = 1 ∧ sparseMap x = y
    · simp only [h, and_self, ↓reduceIte]
      have hsp := sparseMap_global_spec_45a.2 x h.1
      have hstep : ((2 ^ sparseVal x * y : ℕ) : ℝ) = 3 * (x : ℝ) + (sparseDefect x : ℝ) := by
        rw [← h.2]; exact_mod_cast hsp.1
      have hxne : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
      have hyne : (y : ℝ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
      have h2ne : (2 : ℝ) ^ sparseVal x ≠ 0 := by positivity
      have hden_ne : 3 * (x : ℝ) + (sparseDefect x : ℝ) ≠ 0 := by
        rw [← hstep]; push_cast; positivity
      unfold sparseRDisc
      rw [← hstep]; push_cast
      field_simp [hxne, hyne, h2ne]
    · simp [h]
  · simp only [hy, ↓reduceIte]
    exact (hasSum_zero.congr_fun fun x => by
      by_cases h : x % 2 = 1 ∧ sparseMap x = y
      · exfalso
        have := (sparseMap_global_spec_45a.2 x h.1).2.2.2.2.2
        rw [h.2] at this; exact hy this
      · simp [h]).tsum_eq

private lemma sparseRecip_eq_density_div_45a (n y : ℕ) :
    sparseRecip n y = if y % 2 = 1 then sparseDensity n y / (y : ℝ) else 0 := by
  induction n generalizing y with
  | zero =>
    unfold sparseRecip sparseDiscPushIter syrRecip sparseDensity
    rw [syrDensity_zero]
  | succ n ih =>
    unfold sparseRecip sparseDiscPushIter sparseDensity
    have hfun : sparseDiscPushIter n (syrRecip 0) = fun x => if x % 2 = 1 then sparseDensity n x / (x : ℝ) else 0 :=
      funext fun x => ih x
    rw [hfun]
    exact sparseDiscPush_eq_sparseOp_div_45a (sparseDensity n) y

private lemma sparseRecipDiff_eq_density_diff_45a (n y : ℕ) :
    sparseRecipDiff n y = if y % 2 = 1 then (sparseDensity (n + 1) y - sparseDensity n y) / (y : ℝ) else 0 := by
  unfold sparseRecipDiff
  rw [sparseRecip_eq_density_div_45a, sparseRecip_eq_density_div_45a]
  split_ifs <;> ring

private lemma rayShiftPush_eval_45a (f : ℕ → ℝ) (y : ℕ) :
    rayShiftPush f y =
      if h : ∃ j : ℕ, test28Ray (j + 1) = y then
        sparseRDisc (test28Ray (Classical.choose h)) * f (test28Ray (Classical.choose h))
      else 0 := by
  unfold rayShiftPush
  by_cases h : ∃ j : ℕ, test28Ray (j + 1) = y
  · simp only [h, ↓reduceDIte]
    set j := Classical.choose h
    have hj : test28Ray (j + 1) = y := Classical.choose_spec h
    have hodd : test28Ray j % 2 = 1 := (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
    have hmap : sparseMap (test28Ray j) = y := (sparseMap_on_ray_45a j).1.trans hj
    rw [tsum_eq_single (test28Ray j)]
    · have hmem : test28Ray j ∈ sparseRay := ⟨j, rfl⟩
      simp [hodd, hmem, hmap]
    · intro x hx
      split_ifs with hc
      · exfalso
        rcases hc.2.1 with ⟨i, rfl⟩
        rw [(sparseMap_on_ray_45a i).1, ← hj] at hc
        have hi : i + 1 = j + 1 := test28Ray_inj_45a hc.2.2
        exact hx (by rw [show i = j by omega])
      · rfl
  · simp only [h, ↓reduceDIte]
    exact (hasSum_zero.congr_fun fun x => by
      split_ifs with hc
      · exfalso
        rcases hc.2.1 with ⟨i, rfl⟩
        rw [(sparseMap_on_ray_45a i).1] at hc
        exact h ⟨i, hc.2.2⟩
      · rfl).tsum_eq

private lemma rayShiftPush_eq_zero_of_not_mem_45a (f : ℕ → ℝ) {y : ℕ} (hy : y ∉ sparseRay) :
    rayShiftPush f y = 0 := by
  rw [rayShiftPush_eval_45a]
  split_ifs with h
  · exfalso; rcases h with ⟨j, rfl⟩; exact hy ⟨j + 1, rfl⟩
  · rfl

private lemma killedDiscPush_rayShiftPush_45a (f : ℕ → ℝ) (y : ℕ) :
    killedDiscPush (rayShiftPush f) y = 0 := by
  unfold killedDiscPush
  exact (hasSum_zero.congr_fun fun x => by
    split_ifs with h
    · rw [rayShiftPush_eq_zero_of_not_mem_45a f h.2.1, mul_zero]
    · rfl).tsum_eq

private lemma rayOutPush_summable_of_l1_45a {f : ℕ → ℝ} (hf : Summable fun j : ℕ => |f (test28Ray j)|) :
    Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∈ sparseRay then |rDisc x * f x| else 0) := by
  have hcomp : Summable (fun j : ℕ => |rDisc (test28Ray j) * f (test28Ray j)|) :=
    hf.of_nonneg_of_le (fun _ => abs_nonneg _) fun j => by
      rw [abs_mul, abs_of_nonneg (rDisc_bounds_45a _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (rDisc_bounds_45a _).2
  refine (test28Ray_inj_45a.summable_iff (f := fun x : ℕ => if x % 2 = 1 ∧ x ∈ sparseRay then |rDisc x * f x| else 0) ?_).mp ?_
  · intro x hx
    split_ifs with h
    · exfalso; rcases h.2 with ⟨j, rfl⟩; exact hx ⟨j, rfl⟩
    · rfl
  · refine hcomp.congr fun j => ?_
    have hodd : test28Ray j % 2 = 1 := (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
    have hmem : test28Ray j ∈ sparseRay := ⟨j, rfl⟩
    simp [hodd, hmem]

private lemma rayOutPush_l1_le_45a {f : ℕ → ℝ} (hf : Summable fun j : ℕ => |f (test28Ray j)|) :
    Summable (fun y : ℕ => |rayOutPush f y|) ∧
    (∑' y : ℕ, |rayOutPush f y|) ≤ ∑' j : ℕ, |f (test28Ray j)| := by
  let G : ℕ × ℕ → ℝ := fun p =>
    if syr (test28Ray p.2) = p.1 then |rDisc (test28Ray p.2) * f (test28Ray p.2)| else 0
  have hcol : ∀ j : ℕ, HasSum (fun y : ℕ => G (y, j)) |rDisc (test28Ray j) * f (test28Ray j)| := fun j =>
    (hasSum_ite_eq (syr (test28Ray j)) _).congr_fun fun y => by
      dsimp [G]; by_cases h : y = syr (test28Ray j) <;> simp [h, eq_comm]
  have hcomp : Summable (fun j : ℕ => |rDisc (test28Ray j) * f (test28Ray j)|) :=
    hf.of_nonneg_of_le (fun _ => abs_nonneg _) fun j => by
      rw [abs_mul, abs_of_nonneg (rDisc_bounds_45a _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (rDisc_bounds_45a _).2
  have hswap : Summable (fun p : ℕ × ℕ => G (p.2, p.1)) :=
    (summable_prod_of_nonneg (fun _ => by dsimp [G]; split_ifs <;> positivity)).mpr
      ⟨fun j => (hcol j).summable, hcomp.congr fun j => ((hcol j).tsum_eq).symm⟩
  have hprod : Summable G := ((Equiv.prodComm ℕ ℕ).summable_iff (f := G)).mp hswap
  have hrow := (summable_prod_of_nonneg (fun _ => by dsimp [G]; split_ifs <;> positivity)).mp hprod
  have hle_y : ∀ y : ℕ, |rayOutPush f y| ≤ ∑' j : ℕ, G (y, j) := by
    intro y
    have hts : rayOutPush f y = ∑' j : ℕ, if syr (test28Ray j) = y then rDisc (test28Ray j) * f (test28Ray j) else 0 := by
      unfold rayOutPush
      rw [← test28Ray_inj_45a.tsum_eq (f := fun x => if x % 2 = 1 ∧ x ∈ sparseRay ∧ syr x = y then rDisc x * f x else 0)]
      · refine tsum_congr fun j => ?_
        have hodd : test28Ray j % 2 = 1 := (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
        have hmem : test28Ray j ∈ sparseRay := ⟨j, rfl⟩
        simp [hodd, hmem]
      · intro x hx
        rw [Function.mem_support] at hx
        by_contra hnot
        apply hx
        have hnot' : x ∉ sparseRay := fun ⟨j, hj⟩ => hnot ⟨j, hj⟩
        simp [hnot']
    rw [hts]
    have hsumm_j : Summable (fun j : ℕ => ‖if syr (test28Ray j) = y then rDisc (test28Ray j) * f (test28Ray j) else 0‖) :=
      (hrow.1 y).congr fun j => by dsimp [G]; split_ifs <;> simp
    refine (norm_tsum_le_tsum_norm hsumm_j).trans (le_of_eq (tsum_congr fun j => by
      dsimp [G]; split_ifs <;> simp))
  have hs_abs : Summable (fun y : ℕ => |rayOutPush f y|) :=
    hrow.2.of_nonneg_of_le (fun _ => abs_nonneg _) hle_y
  refine ⟨hs_abs, ?_⟩
  have htot : (∑' y : ℕ, ∑' j : ℕ, G (y, j)) = ∑' j : ℕ, |rDisc (test28Ray j) * f (test28Ray j)| := by
    calc (∑' y : ℕ, ∑' j : ℕ, G (y, j))
        = ∑' p : ℕ × ℕ, G p := (hprod.tsum_prod' hrow.1).symm
      _ = ∑' p : ℕ × ℕ, G (p.2, p.1) := ((Equiv.prodComm ℕ ℕ).tsum_eq G).symm
      _ = ∑' j : ℕ, ∑' y : ℕ, G (y, j) := hswap.tsum_prod' (fun j => (hcol j).summable)
      _ = _ := tsum_congr fun j => (hcol j).tsum_eq
  calc (∑' y : ℕ, |rayOutPush f y|)
      ≤ ∑' y : ℕ, ∑' j : ℕ, G (y, j) := hs_abs.tsum_le_tsum hle_y hrow.2
    _ = ∑' j : ℕ, |rDisc (test28Ray j) * f (test28Ray j)| := htot
    _ ≤ ∑' j : ℕ, |f (test28Ray j)| := hcomp.tsum_le_tsum (fun j => by
        rw [abs_mul, abs_of_nonneg (rDisc_bounds_45a _).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (rDisc_bounds_45a _).2) hf

private lemma rayShiftPush_l1_le_45a {f : ℕ → ℝ} (hf : Summable fun j : ℕ => |f (test28Ray j)|) :
    Summable (fun y : ℕ => |rayShiftPush f y|) ∧
    (∑' y : ℕ, |rayShiftPush f y|) ≤ ∑' j : ℕ, |f (test28Ray j)| := by
  have hinj : Function.Injective (fun j : ℕ => test28Ray (j + 1)) := fun _ _ h => by
    have := test28Ray_inj_45a h; omega
  have hcomp : Summable (fun j : ℕ => |sparseRDisc (test28Ray j) * f (test28Ray j)|) :=
    hf.of_nonneg_of_le (fun _ => abs_nonneg _) fun j => by
      have hbd := sparseRDisc_bounds_45a (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
      rw [abs_mul, abs_of_pos hbd.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hbd.2.1.le
  have hval : ∀ j : ℕ, rayShiftPush f (test28Ray (j + 1)) = sparseRDisc (test28Ray j) * f (test28Ray j) := by
    intro j
    rw [rayShiftPush_eval_45a]
    have hex : ∃ i : ℕ, test28Ray (i + 1) = test28Ray (j + 1) := ⟨j, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = j := by
      have := test28Ray_inj_45a (Classical.choose_spec hex); omega
    rw [hch]
  have hout : ∀ y : ℕ, y ∉ Set.range (fun j : ℕ => test28Ray (j + 1)) → |rayShiftPush f y| = 0 := by
    intro y hy
    rw [rayShiftPush_eval_45a]
    split_ifs with h
    · exfalso; rcases h with ⟨j, rfl⟩; exact hy ⟨j, rfl⟩
    · simp
  have hsupp : Function.support (fun y : ℕ => |rayShiftPush f y|) ⊆ Set.range (fun j : ℕ => test28Ray (j + 1)) := by
    intro y hy; by_contra hnot; exact hy (hout y hnot)
  have hs : Summable (fun y : ℕ => |rayShiftPush f y|) :=
    (hinj.summable_iff hout).mp (hcomp.congr fun j => by rw [← hval j]; rfl)
  refine ⟨hs, ?_⟩
  rw [← hinj.tsum_eq hsupp]
  refine (hcomp.congr fun j => by rw [← hval j]).tsum_le_tsum (fun j => ?_) hf
  change |rayShiftPush f (test28Ray (j + 1))| ≤ |f (test28Ray j)|
  rw [hval j]
  have hbd := sparseRDisc_bounds_45a (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
  rw [abs_mul, abs_of_pos hbd.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hbd.2.1.le

private lemma discPush_syr_summable_of_bound_45a {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ x : ℕ, x % 2 = 1 → |f x| ≤ C / (x : ℝ)) (y : ℕ) :
    Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then |rDisc x * f x| else 0) := by
  by_cases hy : y % 2 = 1
  · have hstep0 := syrRecip_step_hasSum 0 y
    have hdom_raw : Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then rDisc x * syrRecip 0 x else 0) :=
      hstep0.summable
    have hdom : Summable (fun x : ℕ => max C 0 * (if x % 2 = 1 ∧ syr x = y then rDisc x * syrRecip 0 x else 0)) :=
      hdom_raw.mul_left (max C 0)
    refine hdom.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun x => ?_
    split_ifs with h
    · rw [abs_mul, abs_of_nonneg (rDisc_bounds_45a x).1]
      have hs0 : syrRecip 0 x = 1 / (x : ℝ) := by unfold syrRecip; simp [h.1, syrDensity_zero]
      rw [hs0]
      have hfx : |f x| ≤ max C 0 * (1 / (x : ℝ)) := by
        calc |f x| ≤ C / (x : ℝ) := hf x h.1
          _ ≤ max C 0 / (x : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
          _ = max C 0 * (1 / (x : ℝ)) := by ring
      calc rDisc x * |f x| ≤ rDisc x * (max C 0 * (1 / (x : ℝ))) :=
            mul_le_mul_of_nonneg_left hfx (rDisc_bounds_45a x).1
        _ = max C 0 * (rDisc x * (1 / (x : ℝ))) := by ring
    · simp
  · refine (summable_zero (α := ℝ) (β := ℕ)).congr fun x => ?_
    split_ifs with h
    · exfalso; have := (syr_spec_45a x).2; rw [h.2] at this; exact hy this
    · rfl

private lemma discPush_l1_step_45a {f : ℕ → ℝ} (hf : Summable fun x : ℕ => |f x|) :
    (∀ y : ℕ, Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then rDisc x * f x else 0)) ∧
    (∀ y : ℕ, Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * f x else 0)) ∧
    (∀ y : ℕ, Summable (fun x : ℕ => if x % 2 = 1 ∧ sparseMap x = y then sparseRDisc x * f x else 0)) ∧
    Summable (fun y : ℕ => |discPush f y|) ∧ (∑' y : ℕ, |discPush f y|) ≤ ∑' x : ℕ, |f x| ∧
    Summable (fun y : ℕ => |killedDiscPush f y|) ∧
      (∑' j : ℕ, |f (test28Ray j)|) + (∑' y : ℕ, |killedDiscPush f y|) ≤ ∑' x : ℕ, |f x| ∧
    Summable (fun y : ℕ => |sparseDiscPush f y|) ∧ (∑' y : ℕ, |sparseDiscPush f y|) ≤ ∑' x : ℕ, |f x| := by
  have hs_syr : ∀ y : ℕ, Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then rDisc x * f x else 0) := fun y =>
    Summable.of_abs (hf.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => by
      split_ifs
      · rw [abs_mul, abs_of_nonneg (rDisc_bounds_45a x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (rDisc_bounds_45a x).2
      · simp)
  have hs_kill : ∀ y : ℕ, Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * f x else 0) := fun y =>
    Summable.of_abs (hf.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => by
      split_ifs
      · rw [abs_mul, abs_of_nonneg (rDisc_bounds_45a x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (rDisc_bounds_45a x).2
      · simp)
  have hs_sp : ∀ y : ℕ, Summable (fun x : ℕ => if x % 2 = 1 ∧ sparseMap x = y then sparseRDisc x * f x else 0) := fun y =>
    Summable.of_abs (hf.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => by
      split_ifs with h
      · have hbd := sparseRDisc_bounds_45a h.1
        rw [abs_mul, abs_of_pos hbd.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hbd.2.1.le
      · simp)
  -- Helper: pushforward of any `g ≥ 0` in `ℓ¹` along any map `T : ℕ → ℕ` preserves `ℓ¹` norm!
  have hpush_gen : ∀ (T : ℕ → ℕ) (w : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ |f x|),
      Summable (fun y : ℕ => ∑' x : ℕ, if T x = y then w x else 0) ∧
      (∑' y : ℕ, ∑' x : ℕ, if T x = y then w x else 0) = ∑' x : ℕ, w x := by
    intro T w hw
    have hw_summ : Summable w := hf.of_nonneg_of_le (fun x => (hw x).1) (fun x => (hw x).2)
    let G : ℕ × ℕ → ℝ := fun p => if T p.2 = p.1 then w p.2 else 0
    have hcol : ∀ x : ℕ, HasSum (fun y : ℕ => G (y, x)) (w x) := fun x =>
      (hasSum_ite_eq (T x) (w x)).congr_fun fun y => by dsimp [G]; by_cases h : y = T x <;> simp [h, eq_comm]
    have hswap : Summable (fun p : ℕ × ℕ => G (p.2, p.1)) :=
      (summable_prod_of_nonneg (fun p => by dsimp [G]; split_ifs <;> [exact (hw p.1).1; exact le_rfl])).mpr
        ⟨fun x => (hcol x).summable, hw_summ.congr fun x => ((hcol x).tsum_eq).symm⟩
    have hprod : Summable G := ((Equiv.prodComm ℕ ℕ).summable_iff (f := G)).mp hswap
    have hrow := (summable_prod_of_nonneg (fun p => by dsimp [G]; split_ifs <;> [exact (hw p.2).1; exact le_rfl])).mp hprod
    refine ⟨hrow.2, ?_⟩
    calc (∑' y : ℕ, ∑' x : ℕ, G (y, x))
        = ∑' p : ℕ × ℕ, G p := (hprod.tsum_prod' hrow.1).symm
      _ = ∑' p : ℕ × ℕ, G (p.2, p.1) := ((Equiv.prodComm ℕ ℕ).tsum_eq G).symm
      _ = ∑' x : ℕ, ∑' y : ℕ, G (y, x) := hswap.tsum_prod' (fun x => (hcol x).summable)
      _ = ∑' x : ℕ, w x := tsum_congr fun x => (hcol x).tsum_eq
  -- Apply to `discPush`:
  have h1 := hpush_gen syr (fun x => if x % 2 = 1 then |rDisc x * f x| else 0) (fun x => by
    split_ifs
    · refine ⟨abs_nonneg _, ?_⟩
      rw [abs_mul, abs_of_nonneg (rDisc_bounds_45a x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (rDisc_bounds_45a x).2
    · exact ⟨le_rfl, abs_nonneg _⟩)
  have h1_le : ∀ y : ℕ, |discPush f y| ≤ ∑' x : ℕ, if syr x = y then (if x % 2 = 1 then |rDisc x * f x| else 0) else 0 := fun y => by
    unfold discPush
    have ha : Summable (fun x : ℕ => ‖if x % 2 = 1 ∧ syr x = y then rDisc x * f x else 0‖) :=
      (hs_syr y).abs.congr fun _ => (Real.norm_eq_abs _).symm
    exact (norm_tsum_le_tsum_norm ha).trans (le_of_eq (tsum_congr fun x => by
      by_cases h1 : x % 2 = 1 <;> by_cases h2 : syr x = y <;> simp [h1, h2]))
  have h1_summ : Summable (fun y : ℕ => |discPush f y|) := h1.1.of_nonneg_of_le (fun _ => abs_nonneg _) h1_le
  have h1_bd : (∑' y : ℕ, |discPush f y|) ≤ ∑' x : ℕ, |f x| := by
    calc (∑' y : ℕ, |discPush f y|)
        ≤ ∑' y : ℕ, ∑' x : ℕ, if syr x = y then (if x % 2 = 1 then |rDisc x * f x| else 0) else 0 :=
          h1_summ.tsum_le_tsum h1_le h1.1
      _ = ∑' x : ℕ, if x % 2 = 1 then |rDisc x * f x| else 0 := h1.2
      _ ≤ ∑' x : ℕ, |f x| := (hf.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun x => by
            split_ifs
            · rw [abs_mul, abs_of_nonneg (rDisc_bounds_45a x).1]
              exact mul_le_of_le_one_left (abs_nonneg _) (rDisc_bounds_45a x).2
            · exact abs_nonneg _)).tsum_le_tsum (fun x => by
              split_ifs
              · rw [abs_mul, abs_of_nonneg (rDisc_bounds_45a x).1]
                exact mul_le_of_le_one_left (abs_nonneg _) (rDisc_bounds_45a x).2
              · exact abs_nonneg _) hf
  -- Apply to `killedDiscPush` (with exact ray mass subtraction!):
  have h2 := hpush_gen syr (fun x => if x % 2 = 1 ∧ x ∉ sparseRay then |rDisc x * f x| else 0) (fun x => by
    split_ifs
    · refine ⟨abs_nonneg _, ?_⟩
      rw [abs_mul, abs_of_nonneg (rDisc_bounds_45a x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (rDisc_bounds_45a x).2
    · exact ⟨le_rfl, abs_nonneg _⟩)
  have h2_le : ∀ y : ℕ, |killedDiscPush f y| ≤
      ∑' x : ℕ, if syr x = y then (if x % 2 = 1 ∧ x ∉ sparseRay then |rDisc x * f x| else 0) else 0 := fun y => by
    unfold killedDiscPush
    have ha : Summable (fun x : ℕ => ‖if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * f x else 0‖) :=
      (hs_kill y).abs.congr fun _ => (Real.norm_eq_abs _).symm
    exact (norm_tsum_le_tsum_norm ha).trans (le_of_eq (tsum_congr fun x => by
      by_cases h1 : x % 2 = 1 <;> by_cases h2 : x ∉ sparseRay <;> by_cases h3 : syr x = y <;> simp [h1, h2, h3]))
  have h2_summ : Summable (fun y : ℕ => |killedDiscPush f y|) := h2.1.of_nonneg_of_le (fun _ => abs_nonneg _) h2_le
  have h2_bd : (∑' j : ℕ, |f (test28Ray j)|) + (∑' y : ℕ, |killedDiscPush f y|) ≤ ∑' x : ℕ, |f x| := by
    have hs_in : Summable (fun x : ℕ => if x ∈ sparseRay then |f x| else 0) :=
      hf.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> [exact le_rfl; exact abs_nonneg _])
    have hs_out : Summable (fun x : ℕ => if x ∉ sparseRay then |f x| else 0) :=
      hf.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun x => by by_cases h : x ∈ sparseRay <;> simp [h])
    have hray_eq : (∑' j : ℕ, |f (test28Ray j)|) = ∑' x : ℕ, if x ∈ sparseRay then |f x| else 0 := by
      rw [← test28Ray_inj_45a.tsum_eq (f := fun x => if x ∈ sparseRay then |f x| else 0)]
      · refine tsum_congr fun j => by simp [show test28Ray j ∈ sparseRay from ⟨j, rfl⟩]
      · intro x hx; rw [Function.mem_support] at hx; by_contra hnot; apply hx
        have hnot' : x ∉ sparseRay := fun ⟨j, hj⟩ => hnot ⟨j, hj⟩
        simp [hnot']
    have hsplit : (∑' x : ℕ, if x ∈ sparseRay then |f x| else 0) + (∑' x : ℕ, if x ∉ sparseRay then |f x| else 0) =
        ∑' x : ℕ, |f x| := by
      rw [← hs_in.tsum_add hs_out]
      refine tsum_congr fun x => by by_cases hx : x ∈ sparseRay <;> simp [hx]
    have hkill_le_out : (∑' y : ℕ, |killedDiscPush f y|) ≤ ∑' x : ℕ, if x ∉ sparseRay then |f x| else 0 := by
      have hpt_out : ∀ x : ℕ, (if x % 2 = 1 ∧ x ∉ sparseRay then |rDisc x * f x| else 0) ≤
          if x ∉ sparseRay then |f x| else 0 := fun x => by
        by_cases hnot : x ∉ sparseRay
        · by_cases hodd : x % 2 = 1
          · simp only [hodd, hnot, abs_mul, abs_of_nonneg (rDisc_bounds_45a x).1]
            exact mul_le_of_le_one_left (abs_nonneg _) (rDisc_bounds_45a x).2
          · simp [hodd, hnot]
        · simp [hnot]
      calc (∑' y : ℕ, |killedDiscPush f y|)
          ≤ ∑' y : ℕ, ∑' x : ℕ, if syr x = y then (if x % 2 = 1 ∧ x ∉ sparseRay then |rDisc x * f x| else 0) else 0 :=
            h2_summ.tsum_le_tsum h2_le h2.1
        _ = ∑' x : ℕ, if x % 2 = 1 ∧ x ∉ sparseRay then |rDisc x * f x| else 0 := h2.2
        _ ≤ ∑' x : ℕ, if x ∉ sparseRay then |f x| else 0 :=
            (hs_out.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) hpt_out).tsum_le_tsum hpt_out hs_out
    linarith
  -- Apply to `sparseDiscPush`:
  have h3 := hpush_gen sparseMap (fun x => if x % 2 = 1 then |sparseRDisc x * f x| else 0) (fun x => by
    split_ifs with hx
    · have hbd := sparseRDisc_bounds_45a hx
      refine ⟨abs_nonneg _, ?_⟩
      rw [abs_mul, abs_of_pos hbd.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hbd.2.1.le
    · exact ⟨le_rfl, abs_nonneg _⟩)
  have h3_le : ∀ y : ℕ, |sparseDiscPush f y| ≤
      ∑' x : ℕ, if sparseMap x = y then (if x % 2 = 1 then |sparseRDisc x * f x| else 0) else 0 := fun y => by
    unfold sparseDiscPush
    have ha : Summable (fun x : ℕ => ‖if x % 2 = 1 ∧ sparseMap x = y then sparseRDisc x * f x else 0‖) :=
      (hs_sp y).abs.congr fun _ => (Real.norm_eq_abs _).symm
    exact (norm_tsum_le_tsum_norm ha).trans (le_of_eq (tsum_congr fun x => by
      by_cases h1 : x % 2 = 1 <;> by_cases h2 : sparseMap x = y <;> simp [h1, h2]))
  have h3_summ : Summable (fun y : ℕ => |sparseDiscPush f y|) := h3.1.of_nonneg_of_le (fun _ => abs_nonneg _) h3_le
  have h3_bd : (∑' y : ℕ, |sparseDiscPush f y|) ≤ ∑' x : ℕ, |f x| := by
    calc (∑' y : ℕ, |sparseDiscPush f y|)
        ≤ ∑' y : ℕ, ∑' x : ℕ, if sparseMap x = y then (if x % 2 = 1 then |sparseRDisc x * f x| else 0) else 0 :=
          h3_summ.tsum_le_tsum h3_le h3.1
      _ = ∑' x : ℕ, if x % 2 = 1 then |sparseRDisc x * f x| else 0 := h3.2
      _ ≤ ∑' x : ℕ, |f x| := (hf.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun x => by
            split_ifs with hx
            · have hbd := sparseRDisc_bounds_45a hx
              rw [abs_mul, abs_of_pos hbd.1]
              exact mul_le_of_le_one_left (abs_nonneg _) hbd.2.1.le
            · exact abs_nonneg _)).tsum_le_tsum (fun x => by
              split_ifs with hx
              · have hbd := sparseRDisc_bounds_45a hx
                rw [abs_mul, abs_of_pos hbd.1]
                exact mul_le_of_le_one_left (abs_nonneg _) hbd.2.1.le
              · exact abs_nonneg _) hf
  exact ⟨hs_syr, hs_kill, hs_sp, h1_summ, h1_bd, h2_summ, h2_bd, h3_summ, h3_bd⟩

private lemma discPushIter_l1_45a {f : ℕ → ℝ} (hf : Summable fun x : ℕ => |f x|) (k : ℕ) :
    Summable (fun y : ℕ => |discPushIter k f y|) ∧ (∑' y : ℕ, |discPushIter k f y|) ≤ ∑' x : ℕ, |f x| ∧
    Summable (fun y : ℕ => |killedDiscPushIter k f y|) ∧ (∑' y : ℕ, |killedDiscPushIter k f y|) ≤ ∑' x : ℕ, |f x| ∧
    Summable (fun y : ℕ => |sparseDiscPushIter k f y|) ∧ (∑' y : ℕ, |sparseDiscPushIter k f y|) ≤ ∑' x : ℕ, |f x| := by
  induction k with
  | zero => exact ⟨hf, le_rfl, hf, le_rfl, hf, le_rfl⟩
  | succ k ih =>
    have h1 := discPush_l1_step_45a ih.1
    have h2 := discPush_l1_step_45a ih.2.2.1
    have h3 := discPush_l1_step_45a ih.2.2.2.2.1
    refine ⟨h1.2.2.2.1, h1.2.2.2.2.1.trans ih.2.1,
      h2.2.2.2.2.2.1, (le_trans (le_add_of_nonneg_left (tsum_nonneg fun _ => abs_nonneg _)) h2.2.2.2.2.2.2.1).trans ih.2.2.2.1,
      h3.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.trans ih.2.2.2.2.2⟩

/-- **3-line killing telescope (`killedDiscPush_l1_telescope_45a`):**
For every `f ∈ ℓ¹(ℕ)`, `∑'_{k : ℕ} ∑'_{j : ℕ} |((A^∘)^k f)(r_j)| ≤ ∑'_{x : ℕ} |f x|`. -/
private lemma killedDiscPush_l1_telescope_45a {f : ℕ → ℝ} (hf : Summable fun x : ℕ => |f x|) :
    Summable (fun p : ℕ × ℕ => |killedDiscPushIter p.1 f (test28Ray p.2)|) ∧
    (∑' p : ℕ × ℕ, |killedDiscPushIter p.1 f (test28Ray p.2)|) ≤ ∑' x : ℕ, |f x| := by
  have hstep : ∀ k : ℕ,
      Summable (fun j : ℕ => |killedDiscPushIter k f (test28Ray j)|) ∧
      (∑' j : ℕ, |killedDiscPushIter k f (test28Ray j)|) +
        (∑' y : ℕ, |killedDiscPushIter (k + 1) f y|) ≤ ∑' x : ℕ, |killedDiscPushIter k f x| := by
    intro k
    have hk := (discPushIter_l1_45a hf k).2.2.1
    have hs := discPush_l1_step_45a hk
    exact ⟨hk.comp_injective test28Ray_inj_45a, hs.2.2.2.2.2.2.1⟩
  have hfin : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, ∑' j : ℕ, |killedDiscPushIter k f (test28Ray j)|) ≤ ∑' x : ℕ, |f x| := by
    intro K
    have htel : ∀ K : ℕ,
        (∑ k ∈ Finset.range K, ∑' j : ℕ, |killedDiscPushIter k f (test28Ray j)|) +
          (∑' y : ℕ, |killedDiscPushIter K f y|) ≤ ∑' x : ℕ, |f x| := by
      intro K
      induction K with
      | zero => simp [killedDiscPushIter]
      | succ K ih =>
        rw [Finset.sum_range_succ]
        linarith [(hstep K).2]
    have hnn_K : (0 : ℝ) ≤ ∑' y : ℕ, |killedDiscPushIter K f y| := tsum_nonneg fun _ => abs_nonneg _
    linarith [htel K]
  have houter : Summable (fun k : ℕ => ∑' j : ℕ, |killedDiscPushIter k f (test28Ray j)|) :=
    summable_of_sum_range_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) hfin
  have hprod : Summable (fun p : ℕ × ℕ => |killedDiscPushIter p.1 f (test28Ray p.2)|) :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨fun k => (hstep k).1, houter⟩
  refine ⟨hprod, ?_⟩
  rw [hprod.tsum_prod' (fun k => (hstep k).1)]
  exact houter.tsum_le_of_sum_range_le hfin

private lemma discPush_split_of_bound_45a {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ x : ℕ, x % 2 = 1 → |f x| ≤ C / (x : ℝ)) (y : ℕ) :
    discPush f y = killedDiscPush f y + rayOutPush f y ∧
    sparseDiscPush f y = killedDiscPush f y + rayShiftPush f y := by
  have hdom := discPush_syr_summable_of_bound_45a hf y
  have hs_kill : Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * f x else 0) :=
    Summable.of_abs (hdom.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => by
      by_cases h1 : x % 2 = 1 <;> by_cases h2 : x ∉ sparseRay <;> by_cases h3 : syr x = y <;> simp [h1, h2, h3]
      positivity)
  have hs_out : Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∈ sparseRay ∧ syr x = y then rDisc x * f x else 0) :=
    Summable.of_abs (hdom.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => by
      by_cases h1 : x % 2 = 1 <;> by_cases h2 : x ∈ sparseRay <;> by_cases h3 : syr x = y <;> simp [h1, h2, h3]
      positivity)
  have hs_shift : Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∈ sparseRay ∧ sparseMap x = y then sparseRDisc x * f x else 0) := by
    by_cases h : ∃ j : ℕ, test28Ray (j + 1) = y
    · rcases h with ⟨j, hj⟩
      refine summable_of_ne_finset_zero (s := {test28Ray j}) fun x hx => ?_
      rw [Finset.mem_singleton] at hx
      split_ifs with hc
      · exfalso; rcases hc.2.1 with ⟨i, rfl⟩
        rw [(sparseMap_on_ray_45a i).1, ← hj] at hc
        have := test28Ray_inj_45a hc.2.2; exact hx (by rw [show i = j by omega])
      · rfl
    · refine (summable_zero (α := ℝ) (β := ℕ)).congr fun x => ?_
      split_ifs with hc
      · exfalso; rcases hc.2.1 with ⟨i, rfl⟩
        rw [(sparseMap_on_ray_45a i).1] at hc; exact h ⟨i, hc.2.2⟩
      · rfl
  constructor
  · unfold discPush killedDiscPush rayOutPush
    rw [← hs_kill.tsum_add hs_out]
    refine tsum_congr fun x => by by_cases hx : x ∈ sparseRay <;> simp [hx]
  · unfold sparseDiscPush killedDiscPush rayShiftPush
    rw [← hs_kill.tsum_add hs_shift]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ sparseRay
    · simp [hx]
    · by_cases hodd : x % 2 = 1
      · have hoff := sparseMap_off_ray_45a hx
        have hdisc := (sparseRDisc_bounds_45a hodd).2.2.1 hx
        simp [hx, hodd, hoff.1, hdisc]
      · simp [hodd]

private lemma killed_and_sparse_sources_l1_45a :
    Summable (fun j : ℕ => |syrRecip 0 (test28Ray j)|) ∧
    Summable (fun y : ℕ => |killedSource0 y|) ∧
    Summable (fun y : ℕ => |sparseQ0 y|) ∧
    (∀ m : ℕ, Summable (fun j : ℕ => |extCut m (test28Ray j)|) ∧
      (∑' j : ℕ, |extCut m (test28Ray j)|) ≤ 300 * (2 / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ m) ∧
    Summable (fun m : ℕ => ∑' y : ℕ, |killedSourceSucc m y|) ∧
    Summable (fun m : ℕ => ∑' y : ℕ, |sparseSourceSucc m y|) ∧
    (∀ m : ℕ, Summable (fun y : ℕ => |killedSourceSucc m y|) ∧
      Summable (fun y : ℕ => |sparseSourceSucc m y|)) := by
  -- 1. `∑_j 1 / r_j < ∞` directly from `sparseRay_sparsity_45a.2.1`!
  have hr0_summ : Summable (fun j : ℕ => |syrRecip 0 (test28Ray j)|) := by
    refine sparseRay_sparsity_45a.2.1.of_nonneg_of_le (fun _ => abs_nonneg _) fun j => ?_
    have hodd := (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
    unfold syrRecip
    simp only [hodd, ↓reduceIte, syrDensity_zero]
    rw [abs_of_nonneg (by positivity)]
  have hk0 := rayOutPush_l1_le_45a hr0_summ
  have hs0 := rayShiftPush_l1_le_45a hr0_summ
  have hk0_summ : Summable (fun y : ℕ => |killedSource0 y|) :=
    hk0.1.congr fun y => by unfold killedSource0; rw [abs_neg]
  have hq0_summ : Summable (fun y : ℕ => |sparseQ0 y|) :=
    (hs0.1.add hk0.1).of_nonneg_of_le (fun _ => abs_nonneg _) fun y => by
      unfold sparseQ0; exact abs_sub _ _
  -- 2. Geometric `ℓ¹` decay on `extCut m` restricted to `R`!
  have hext_ray : ∀ m : ℕ, Summable (fun j : ℕ => |extCut m (test28Ray j)|) ∧
      (∑' j : ℕ, |extCut m (test28Ray j)|) ≤ 300 * (2 / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ m := by
    intro m
    have hsp_s : Summable (fun j : ℕ => if 3 ^ m - 1 < test28Ray j then 1 / (test28Ray j : ℝ) else 0) :=
      sparseRay_sparsity_45a.2.1.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun j => by split_ifs <;> [exact le_rfl; positivity])
    have h3pos : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
    have htail : (∑' j : ℕ, if 3 ^ m - 1 < test28Ray j then 1 / (test28Ray j : ℝ) else 0) ≤
        100 * ((3 : ℝ) ^ m) ^ (-(31 : ℝ) / 32) := by
      by_cases hm0 : m = 0
      · subst hm0
        have htl := sparseRay_sparsity_45a.2.2 1 le_rfl
        have hlt1 : ∀ j : ℕ, 1 < test28Ray j := fun j => by
          have h1 := (test28_ray_properties_and_non_repetition.2.2.2.2.2.2.2 j).1
          have hH2 : (2 : ℝ) ≤ (test28H : ℝ) := by unfold test28H test28B test28N; norm_num
          have hp1 : (1 : ℝ) ≤ (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp :=
            one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (j : ℝ) / (test28N : ℝ) by positivity])
          have h2r : (2 : ℝ) ≤ (test28Ray j : ℝ) := by nlinarith
          have h2n : 2 ≤ test28Ray j := by exact_mod_cast h2r
          omega
        have heq : (fun j : ℕ => if 3 ^ 0 - 1 < test28Ray j then 1 / (test28Ray j : ℝ) else 0) =
            (fun j : ℕ => if 1 < test28Ray j then 1 / (test28Ray j : ℝ) else 0) :=
          funext fun j => by simp [hlt1 j, show 0 < test28Ray j by have := hlt1 j; omega]
        rw [heq]; simpa using htl
      · have hnot3 : ∀ j : ℕ, test28Ray j ≠ 3 ^ m := fun j heq =>
          (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.2 (heq ▸ dvd_pow_self 3 hm0)
        have heq : (fun j : ℕ => if 3 ^ m - 1 < test28Ray j then 1 / (test28Ray j : ℝ) else 0) =
            (fun j : ℕ => if 3 ^ m < test28Ray j then 1 / (test28Ray j : ℝ) else 0) :=
          funext fun j => by
            have hiff : 3 ^ m - 1 < test28Ray j ↔ 3 ^ m < test28Ray j := by
              have := hnot3 j; omega
            simp [hiff]
        rw [heq]
        simpa using sparseRay_sparsity_45a.2.2 (3 ^ m) h3pos
    have hpt : ∀ j : ℕ, |extCut m (test28Ray j)| ≤
        (3 * (2 : ℝ) ^ m) * (if 3 ^ m - 1 < test28Ray j then 1 / (test28Ray j : ℝ) else 0) := by
      intro j
      unfold extCut syrRecipDiff
      have hodd := (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
      have hiff : 3 ^ m ≤ test28Ray j ↔ 3 ^ m - 1 < test28Ray j := by omega
      by_cases hge : 3 ^ m ≤ test28Ray j
      · simp only [hge, hodd, hiff.mp hge, ↓reduceIte, abs_div, Nat.abs_cast]
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (abs_syrDiff_le m (test28Ray j)) (Nat.cast_nonneg _)
      · simp [hge, hiff.not.mp hge]
    have hs_m : Summable (fun j : ℕ => |extCut m (test28Ray j)|) :=
      (hsp_s.mul_left (3 * (2 : ℝ) ^ m)).of_nonneg_of_le (fun _ => abs_nonneg _) hpt
    refine ⟨hs_m, ?_⟩
    have hts : (∑' j : ℕ, |extCut m (test28Ray j)|) ≤
        (3 * (2 : ℝ) ^ m) * (100 * ((3 : ℝ) ^ m) ^ (-(31 : ℝ) / 32)) := by
      calc (∑' j : ℕ, |extCut m (test28Ray j)|)
          ≤ ∑' j : ℕ, (3 * (2 : ℝ) ^ m) * (if 3 ^ m - 1 < test28Ray j then 1 / (test28Ray j : ℝ) else 0) :=
            hs_m.tsum_le_tsum hpt (hsp_s.mul_left _)
        _ = (3 * (2 : ℝ) ^ m) * ∑' j : ℕ, (if 3 ^ m - 1 < test28Ray j then 1 / (test28Ray j : ℝ) else 0) :=
            tsum_mul_left
        _ ≤ (3 * (2 : ℝ) ^ m) * (100 * ((3 : ℝ) ^ m) ^ (-(31 : ℝ) / 32)) :=
            mul_le_mul_of_nonneg_left htail (by positivity)
    have hpow : ((3 : ℝ) ^ m) ^ (-(31 : ℝ) / 32) = (((3 : ℝ) ^ ((31 : ℝ) / 32)) ^ m)⁻¹ := by
      rw [← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_natCast ((3 : ℝ) ^ ((31 : ℝ) / 32)) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1; ring
    rw [hpow] at hts
    rw [div_pow, div_eq_mul_inv]
    linarith
  -- 3. `locSource m` `ℓ¹` norm equals `∑_{y < 3^(m+1)} |locSource m y|`!
  have hloc_summ : ∀ m : ℕ, Summable (fun y : ℕ => |locSource m y|) ∧
      (∑' y : ℕ, |locSource m y|) = ∑ y ∈ Finset.range (3 ^ (m + 1)), |locSource m y| := by
    intro m
    have hout : ∀ y : ℕ, y ∉ Finset.range (3 ^ (m + 1)) → |locSource m y| = 0 := fun y hy => by
      rw [Finset.mem_range] at hy
      rw [locSource_eq_zero_of_ge (by omega : 3 ^ (m + 1) ≤ y), abs_zero]
    exact ⟨summable_of_ne_finset_zero hout, tsum_eq_sum hout⟩
  have hgeom_summ : Summable (fun m : ℕ => 300 * (2 / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ m) := by
    have hbase : 2 / (3 : ℝ) ^ ((31 : ℝ) / 32) < 1 := by
      have h1 : (2 : ℝ) ^ (32 : ℕ) < (3 : ℝ) ^ (31 : ℕ) := by norm_num
      have h2 : (2 : ℝ) < (3 : ℝ) ^ ((31 : ℝ) / 32) := by
        have hr : ((3 : ℝ) ^ ((31 : ℝ) / 32)) ^ (32 : ℕ) = (3 : ℝ) ^ (31 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
        by_contra hle; push Not at hle
        have := pow_le_pow_left₀ (by positivity) hle 32
        rw [hr] at this; linarith
      rw [div_lt_one (by positivity)]; exact h2
    exact (summable_geometric_of_lt_one (by positivity) hbase).mul_left 300
  have hsucc_each : ∀ m : ℕ,
      Summable (fun y : ℕ => |killedSourceSucc m y|) ∧
      (∑' y : ℕ, |killedSourceSucc m y|) ≤
        (∑ y ∈ Finset.range (3 ^ (m + 1)), |locSource m y|) + 300 * (2 / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ m ∧
      Summable (fun y : ℕ => |sparseSourceSucc m y|) ∧
      (∑' y : ℕ, |sparseSourceSucc m y|) ≤
        (∑ y ∈ Finset.range (3 ^ (m + 1)), |locSource m y|) + 2 * (300 * (2 / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ m) := by
    intro m
    have hout := rayOutPush_l1_le_45a (hext_ray m).1
    have hsh := rayShiftPush_l1_le_45a (hext_ray m).1
    have hks : Summable (fun y : ℕ => |killedSourceSucc m y|) :=
      ((hloc_summ m).1.add hout.1).of_nonneg_of_le (fun _ => abs_nonneg _) fun y => by
        unfold killedSourceSucc; exact abs_sub _ _
    have hss : Summable (fun y : ℕ => |sparseSourceSucc m y|) :=
      (((hloc_summ m).1.add hsh.1).add hout.1).of_nonneg_of_le (fun _ => abs_nonneg _) fun y => by
        unfold sparseSourceSucc
        calc |locSource m y + rayShiftPush (extCut m) y - rayOutPush (extCut m) y|
            ≤ |locSource m y + rayShiftPush (extCut m) y| + |rayOutPush (extCut m) y| := abs_sub _ _
          _ ≤ |locSource m y| + |rayShiftPush (extCut m) y| + |rayOutPush (extCut m) y| :=
              add_le_add (abs_add_le _ _) le_rfl
    have hk_bd : (∑' y : ℕ, |killedSourceSucc m y|) ≤
        (∑ y ∈ Finset.range (3 ^ (m + 1)), |locSource m y|) + 300 * (2 / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ m := by
      calc (∑' y : ℕ, |killedSourceSucc m y|)
          ≤ ∑' y : ℕ, (|locSource m y| + |rayOutPush (extCut m) y|) :=
            hks.tsum_le_tsum (fun y => by unfold killedSourceSucc; exact abs_sub _ _) ((hloc_summ m).1.add hout.1)
        _ = (∑' y : ℕ, |locSource m y|) + (∑' y : ℕ, |rayOutPush (extCut m) y|) := (hloc_summ m).1.tsum_add hout.1
        _ ≤ _ := by rw [(hloc_summ m).2]; linarith [hout.2, (hext_ray m).2]
    have hs_bd : (∑' y : ℕ, |sparseSourceSucc m y|) ≤
        (∑ y ∈ Finset.range (3 ^ (m + 1)), |locSource m y|) + 2 * (300 * (2 / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ m) := by
      calc (∑' y : ℕ, |sparseSourceSucc m y|)
          ≤ ∑' y : ℕ, ((|locSource m y| + |rayShiftPush (extCut m) y|) + |rayOutPush (extCut m) y|) :=
            hss.tsum_le_tsum (fun y => by
              unfold sparseSourceSucc
              exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) (((hloc_summ m).1.add hsh.1).add hout.1)
        _ = ((∑' y : ℕ, |locSource m y|) + (∑' y : ℕ, |rayShiftPush (extCut m) y|)) + (∑' y : ℕ, |rayOutPush (extCut m) y|) := by
            rw [((hloc_summ m).1.add hsh.1).tsum_add hout.1, (hloc_summ m).1.tsum_add hsh.1]
        _ ≤ _ := by rw [(hloc_summ m).2]; linarith [hsh.2, hout.2, (hext_ray m).2]
    exact ⟨hks, hk_bd, hss, hs_bd⟩
  exact ⟨hr0_summ, hk0_summ, hq0_summ, hext_ray,
    (source_l1_summable.add hgeom_summ).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) (fun m => (hsucc_each m).2.1),
    (source_l1_summable.add (hgeom_summ.mul_left 2)).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) (fun m => (hsucc_each m).2.2.2),
    fun m => ⟨(hsucc_each m).1, (hsucc_each m).2.2.1⟩⟩

private lemma killedDiscPush_nonneg_and_le_syr_45a (n y : ℕ) :
    0 ≤ killedRecip n y ∧ killedRecip n y ≤ syrRecip n y := by
  induction n generalizing y with
  | zero =>
    unfold killedRecip killedDiscPushIter syrRecip
    refine ⟨by split_ifs <;> [exact div_nonneg (syrDensity_nonneg 0 y) (Nat.cast_nonneg _); exact le_rfl], le_rfl⟩
  | succ n ih =>
    unfold killedRecip killedDiscPushIter
    have hkill_nn : 0 ≤ killedDiscPush (killedRecip n) y :=
      tsum_nonneg fun x => by split_ifs <;> [exact mul_nonneg (rDisc_bounds_45a x).1 (ih x).1; exact le_rfl]
    refine ⟨hkill_nn, ?_⟩
    rw [syrRecip_step n y]
    unfold killedDiscPush discPush
    have hs_syr : Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then rDisc x * syrRecip n x else 0) :=
      (syrRecip_step_hasSum n y).summable
    have hs_kill : Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * killedRecip n x else 0) :=
      hs_syr.of_nonneg_of_le (fun x => by split_ifs <;> [exact mul_nonneg (rDisc_bounds_45a x).1 (ih x).1; exact le_rfl])
        fun x => by
          split_ifs with h1 h2
          · exact mul_le_mul_of_nonneg_left (ih x).2 (rDisc_bounds_45a x).1
          · exfalso; exact h2 ⟨h1.1, h1.2.2⟩
          · exact mul_nonneg (rDisc_bounds_45a x).1 (by unfold syrRecip; split_ifs <;> [exact div_nonneg (syrDensity_nonneg n x) (Nat.cast_nonneg _); exact le_rfl])
          · exact le_rfl
    exact hs_kill.tsum_le_tsum (fun x => by
      split_ifs with h1 h2
      · exact mul_le_mul_of_nonneg_left (ih x).2 (rDisc_bounds_45a x).1
      · exfalso; exact h2 ⟨h1.1, h1.2.2⟩
      · exact mul_nonneg (rDisc_bounds_45a x).1 (by unfold syrRecip; split_ifs <;> [exact div_nonneg (syrDensity_nonneg n x) (Nat.cast_nonneg _); exact le_rfl])
      · exact le_rfl) hs_syr

private lemma killedRecipDiff_decomp_45a (n y : ℕ) :
    killedRecipDiff n y =
      extCut n y + killedDiscPushIter n killedSource0 y +
        ∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) y := by
  have hk_add : ∀ (f g : ℕ → ℝ) (y : ℕ),
      Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * f x else 0) →
      Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * g x else 0) →
      killedDiscPush (fun x => f x + g x) y = killedDiscPush f y + killedDiscPush g y := by
    intro f g y hf hg
    unfold killedDiscPush
    rw [← hf.tsum_add hg]
    refine tsum_congr fun x => by split_ifs <;> ring
  have hk_sub : ∀ (f g : ℕ → ℝ) (y : ℕ),
      Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * f x else 0) →
      Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * g x else 0) →
      killedDiscPush (fun x => f x - g x) y = killedDiscPush f y - killedDiscPush g y := by
    intro f g y hf hg
    unfold killedDiscPush
    rw [← hf.tsum_sub hg]
    refine tsum_congr fun x => by split_ifs <;> ring
  have hk_sum_fin : ∀ (s : Finset ℕ) (F : ℕ → ℕ → ℝ) (y : ℕ),
      (∀ m ∈ s, Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * F m x else 0)) →
      killedDiscPush (fun x => ∑ m ∈ s, F m x) y = ∑ m ∈ s, killedDiscPush (F m) y := by
    intro s F y hF
    induction s using Finset.cons_induction with
    | empty => unfold killedDiscPush; simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      have hs_s : Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * (∑ m ∈ s, F m x) else 0) := by
        have h1 := summable_sum (s := s) (f := fun m x => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * F m x else 0)
          (fun m hm => hF m (Finset.mem_cons_of_mem hm))
        exact h1.congr fun x => by split_ifs <;> [rw [Finset.mul_sum]; simp]
      rw [hk_add _ _ y (hF a (Finset.mem_cons_self _ _)) hs_s, ih (fun m hm => hF m (Finset.mem_cons_of_mem hm))]
  have hbd_kill : ∀ k : ℕ, ∀ x : ℕ, x % 2 = 1 → |killedRecip k x| ≤ (2 : ℝ) ^ k / (x : ℝ) := fun k x hx => by
    have hnn := killedDiscPush_nonneg_and_le_syr_45a k x
    rw [abs_of_nonneg hnn.1]
    calc killedRecip k x ≤ syrRecip k x := hnn.2
      _ = syrDensity k x / (x : ℝ) := by unfold syrRecip; simp [hx]
      _ ≤ (2 : ℝ) ^ k / (x : ℝ) := div_le_div_of_nonneg_right (syrDensity_le_two_pow k x) (Nat.cast_nonneg _)
  have hstep_b : ∀ k y : ℕ, killedRecipDiff (k + 1) y = killedDiscPush (killedRecipDiff k) y := fun k y => by
    unfold killedRecipDiff
    have h1 : Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * killedRecip (k + 1) x else 0) :=
      Summable.of_abs ((discPush_syr_summable_of_bound_45a (hbd_kill (k + 1)) y).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => by
        by_cases h1 : x % 2 = 1 <;> by_cases h2 : x ∉ sparseRay <;> by_cases h3 : syr x = y <;> simp [h1, h2, h3]
        positivity)
    have h0 : Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * killedRecip k x else 0) :=
      Summable.of_abs ((discPush_syr_summable_of_bound_45a (hbd_kill k) y).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => by
        by_cases h1 : x % 2 = 1 <;> by_cases h2 : x ∉ sparseRay <;> by_cases h3 : syr x = y <;> simp [h1, h2, h3]
        positivity)
    exact (hk_sub _ _ y h1 h0).symm
  induction n generalizing y with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, killedDiscPushIter]
    unfold killedRecipDiff killedRecip killedDiscPushIter killedSource0
    have hsp := (discPush_split_of_bound_45a (f := syrRecip 0) (C := 1) (fun x hx => by
      unfold syrRecip; simp [hx, syrDensity_zero]) y).1
    have h1 : discPush (syrRecip 0) y = syrRecip 1 y := (syrRecip_step 0 y).symm
    have h2 : syrRecip 1 y - syrRecip 0 y = extCut 0 y := by
      unfold syrRecip extCut syrRecipDiff syrDiff
      by_cases hy : y % 2 = 1
      · have h1y : 1 ≤ y := by omega
        simp [hy, h1y]; ring
      · simp [hy]
    change killedDiscPush (syrRecip 0) y - syrRecip 0 y = extCut 0 y + -rayOutPush (syrRecip 0) y
    linarith
  | succ n ih =>
    rw [hstep_b n y]
    have hfun : killedRecipDiff n = fun x =>
        (extCut n x + killedDiscPushIter n killedSource0 x) +
          ∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) x :=
      funext fun x => ih x
    rw [hfun]
    have hbd_ext : ∀ x : ℕ, x % 2 = 1 → |extCut n x| ≤ 3 * (2 : ℝ) ^ n / (x : ℝ) := fun x hx => by
      unfold extCut syrRecipDiff; split_ifs
      · rw [abs_div, Nat.abs_cast]; exact div_le_div_of_nonneg_right (abs_syrDiff_le n x) (Nat.cast_nonneg _)
      · simp; positivity
    have hs_ext : Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * extCut n x else 0) :=
      Summable.of_abs ((discPush_syr_summable_of_bound_45a hbd_ext y).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => by
        by_cases h1 : x % 2 = 1 <;> by_cases h2 : x ∉ sparseRay <;> by_cases h3 : syr x = y <;> simp [h1, h2, h3]
        positivity)
    have hs_q0 : Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * killedDiscPushIter n killedSource0 x else 0) :=
      (discPush_l1_step_45a (discPushIter_l1_45a killed_and_sparse_sources_l1_45a.2.1 n).2.2.1).2.1 y
    have hs_qm : ∀ m ∈ Finset.range n, Summable (fun x : ℕ =>
        if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then rDisc x * killedDiscPushIter (n - 1 - m) (killedSourceSucc m) x else 0) :=
      fun m _ => (discPush_l1_step_45a (discPushIter_l1_45a (killed_and_sparse_sources_l1_45a.2.2.2.2.2.2 m).1 (n - 1 - m)).2.2.1).2.1 y
    have hs_sum : Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then
        rDisc x * (∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) x) else 0) := by
      exact (summable_sum hs_qm).congr fun x => by split_ifs <;> [rw [Finset.mul_sum]; simp]
    have hs_left : Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ syr x = y then
        rDisc x * (extCut n x + killedDiscPushIter n killedSource0 x) else 0) :=
      (hs_ext.add hs_q0).congr fun x => by split_ifs <;> ring
    rw [hk_add _ _ y hs_left hs_sum, hk_add _ _ y hs_ext hs_q0, hk_sum_fin _ _ y hs_qm]
    have hkill_ext : killedDiscPush (extCut n) y = extCut (n + 1) y + killedSourceSucc n y := by
      have hsp := (discPush_split_of_bound_45a hbd_ext y).1
      unfold killedSourceSucc locSource; linarith
    rw [hkill_ext, Finset.sum_range_succ]
    have h0sub : n + 1 - 1 - n = 0 := by omega
    rw [h0sub]
    have hsum_congr : ∑ m ∈ Finset.range n, killedDiscPush (killedDiscPushIter (n - 1 - m) (killedSourceSucc m)) y =
        ∑ m ∈ Finset.range n, killedDiscPushIter (n + 1 - 1 - m) (killedSourceSucc m) y :=
      Finset.sum_congr rfl fun m hm => by
        rw [Finset.mem_range] at hm
        have hidx : n + 1 - 1 - m = (n - 1 - m) + 1 := by omega
        rw [hidx]; rfl
    rw [hsum_congr]
    change (extCut (n + 1) y + killedSourceSucc n y) + killedDiscPushIter (n + 1) killedSource0 y +
        ∑ m ∈ Finset.range n, killedDiscPushIter (n + 1 - 1 - m) (killedSourceSucc m) y =
      extCut (n + 1) y + killedDiscPushIter (n + 1) killedSource0 y +
        ((∑ m ∈ Finset.range n, killedDiscPushIter (n + 1 - 1 - m) (killedSourceSucc m) y) + killedSourceSucc n y)
    ring

private lemma sparseRecipDiff_decomp_45a (n y : ℕ) :
    sparseRecipDiff n y =
      extCut n y + sparseDiscPushIter n sparseQ0 y +
        ∑ m ∈ Finset.range n, sparseDiscPushIter (n - 1 - m) (sparseSourceSucc m) y := by
  have hs_add : ∀ (f g : ℕ → ℝ) (y : ℕ),
      Summable (fun x : ℕ => if x % 2 = 1 ∧ sparseMap x = y then sparseRDisc x * f x else 0) →
      Summable (fun x : ℕ => if x % 2 = 1 ∧ sparseMap x = y then sparseRDisc x * g x else 0) →
      sparseDiscPush (fun x => f x + g x) y = sparseDiscPush f y + sparseDiscPush g y := by
    intro f g y hf hg; unfold sparseDiscPush; rw [← hf.tsum_add hg]; exact tsum_congr fun x => by split_ifs <;> ring
  have hs_sub : ∀ (f g : ℕ → ℝ) (y : ℕ),
      Summable (fun x : ℕ => if x % 2 = 1 ∧ sparseMap x = y then sparseRDisc x * f x else 0) →
      Summable (fun x : ℕ => if x % 2 = 1 ∧ sparseMap x = y then sparseRDisc x * g x else 0) →
      sparseDiscPush (fun x => f x - g x) y = sparseDiscPush f y - sparseDiscPush g y := by
    intro f g y hf hg; unfold sparseDiscPush; rw [← hf.tsum_sub hg]; exact tsum_congr fun x => by split_ifs <;> ring
  have hs_sum_fin : ∀ (s : Finset ℕ) (F : ℕ → ℕ → ℝ) (y : ℕ),
      (∀ m ∈ s, Summable (fun x : ℕ => if x % 2 = 1 ∧ sparseMap x = y then sparseRDisc x * F m x else 0)) →
      sparseDiscPush (fun x => ∑ m ∈ s, F m x) y = ∑ m ∈ s, sparseDiscPush (F m) y := by
    intro s F y hF
    induction s using Finset.cons_induction with
    | empty => unfold sparseDiscPush; simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      have hs_s : Summable (fun x : ℕ => if x % 2 = 1 ∧ sparseMap x = y then sparseRDisc x * (∑ m ∈ s, F m x) else 0) :=
        (summable_sum (fun m hm => hF m (Finset.mem_cons_of_mem hm))).congr fun x => by split_ifs <;> [rw [Finset.mul_sum]; simp]
      rw [hs_add _ _ y (hF a (Finset.mem_cons_self _ _)) hs_s, ih (fun m hm => hF m (Finset.mem_cons_of_mem hm))]
  have hs_of_bd : ∀ {f : ℕ → ℝ} {C : ℝ}, (∀ x : ℕ, x % 2 = 1 → |f x| ≤ C / (x : ℝ)) → ∀ y : ℕ,
      Summable (fun x : ℕ => if x % 2 = 1 ∧ sparseMap x = y then sparseRDisc x * f x else 0) := by
    intro f C hf y
    have hkill : Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∉ sparseRay ∧ sparseMap x = y then sparseRDisc x * f x else 0) :=
      Summable.of_abs ((discPush_syr_summable_of_bound_45a hf y).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => by
        split_ifs with h1 h2
        · rw [(sparseRDisc_bounds_45a h1.1).2.2.1 h1.2.1]
        · exfalso; exact h2 ⟨h1.1, (sparseMap_off_ray_45a h1.2.1).1.symm.trans h1.2.2⟩
        · positivity
        · exact le_rfl)
    have hsh : Summable (fun x : ℕ => if x % 2 = 1 ∧ x ∈ sparseRay ∧ sparseMap x = y then sparseRDisc x * f x else 0) := by
      by_cases h : ∃ j : ℕ, test28Ray (j + 1) = y
      · rcases h with ⟨j, hj⟩
        refine summable_of_ne_finset_zero (s := {test28Ray j}) fun x hx => ?_
        rw [Finset.mem_singleton] at hx
        split_ifs with hc
        · exfalso; rcases hc.2.1 with ⟨i, rfl⟩
          rw [(sparseMap_on_ray_45a i).1, ← hj] at hc
          have := test28Ray_inj_45a hc.2.2; exact hx (by rw [show i = j by omega])
        · rfl
      · refine (summable_zero (α := ℝ) (β := ℕ)).congr fun x => ?_
        split_ifs with hc
        · exfalso; rcases hc.2.1 with ⟨i, rfl⟩
          rw [(sparseMap_on_ray_45a i).1] at hc; exact h ⟨i, hc.2.2⟩
        · rfl
    exact (hkill.add hsh).congr fun x => by by_cases hx : x ∈ sparseRay <;> simp [hx]
  have hbd_sp : ∀ k x : ℕ, x % 2 = 1 → |sparseRecip k x| ≤ (4 : ℝ) ^ k / (x : ℝ) := fun k x hx => by
    rw [sparseRecip_eq_density_div_45a]; simp only [hx, ↓reduceIte]
    have hbd := sparseDensity_bounds_45a k x
    rw [abs_of_nonneg (div_nonneg hbd.1 (Nat.cast_nonneg _))]
    exact div_le_div_of_nonneg_right hbd.2 (Nat.cast_nonneg _)
  have hstep_b : ∀ k y : ℕ, sparseRecipDiff (k + 1) y = sparseDiscPush (sparseRecipDiff k) y := fun k y => by
    unfold sparseRecipDiff
    exact (hs_sub _ _ y (hs_of_bd (hbd_sp (k + 1)) y) (hs_of_bd (hbd_sp k) y)).symm
  induction n generalizing y with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, sparseDiscPushIter]
    unfold sparseRecipDiff sparseRecip sparseDiscPushIter sparseQ0
    have hsp := discPush_split_of_bound_45a (f := syrRecip 0) (C := 1) (fun x hx => by
      unfold syrRecip; simp [hx, syrDensity_zero]) y
    have h1 : discPush (syrRecip 0) y = syrRecip 1 y := (syrRecip_step 0 y).symm
    have h2 : syrRecip 1 y - syrRecip 0 y = extCut 0 y := by
      unfold syrRecip extCut syrRecipDiff syrDiff
      by_cases hy : y % 2 = 1
      · have h1y : 1 ≤ y := by omega
        simp [hy, h1y]; ring
      · simp [hy]
    change sparseDiscPush (syrRecip 0) y - syrRecip 0 y =
      extCut 0 y + (rayShiftPush (syrRecip 0) y - rayOutPush (syrRecip 0) y)
    linarith [hsp.1, hsp.2]
  | succ n ih =>
    rw [hstep_b n y]
    have hfun : sparseRecipDiff n = fun x =>
        (extCut n x + sparseDiscPushIter n sparseQ0 x) +
          ∑ m ∈ Finset.range n, sparseDiscPushIter (n - 1 - m) (sparseSourceSucc m) x :=
      funext fun x => ih x
    rw [hfun]
    have hbd_ext : ∀ x : ℕ, x % 2 = 1 → |extCut n x| ≤ 3 * (2 : ℝ) ^ n / (x : ℝ) := fun x hx => by
      unfold extCut syrRecipDiff; split_ifs
      · rw [abs_div, Nat.abs_cast]; exact div_le_div_of_nonneg_right (abs_syrDiff_le n x) (Nat.cast_nonneg _)
      · simp; positivity
    have hs_ext := hs_of_bd hbd_ext y
    have hs_q0 := (discPush_l1_step_45a (discPushIter_l1_45a killed_and_sparse_sources_l1_45a.2.2.1 n).2.2.2.2.1).2.2.1 y
    have hs_qm : ∀ m ∈ Finset.range n, Summable (fun x : ℕ =>
        if x % 2 = 1 ∧ sparseMap x = y then sparseRDisc x * sparseDiscPushIter (n - 1 - m) (sparseSourceSucc m) x else 0) :=
      fun m _ => (discPush_l1_step_45a (discPushIter_l1_45a (killed_and_sparse_sources_l1_45a.2.2.2.2.2.2 m).2 (n - 1 - m)).2.2.2.2.1).2.2.1 y
    have hs_sum : Summable (fun x : ℕ => if x % 2 = 1 ∧ sparseMap x = y then
        sparseRDisc x * (∑ m ∈ Finset.range n, sparseDiscPushIter (n - 1 - m) (sparseSourceSucc m) x) else 0) :=
      (summable_sum hs_qm).congr fun x => by split_ifs <;> [rw [Finset.mul_sum]; simp]
    have hs_left : Summable (fun x : ℕ => if x % 2 = 1 ∧ sparseMap x = y then
        sparseRDisc x * (extCut n x + sparseDiscPushIter n sparseQ0 x) else 0) :=
      (hs_ext.add hs_q0).congr fun x => by split_ifs <;> ring
    rw [hs_add _ _ y hs_left hs_sum, hs_add _ _ y hs_ext hs_q0, hs_sum_fin _ _ y hs_qm]
    have hsp_ext : sparseDiscPush (extCut n) y = extCut (n + 1) y + sparseSourceSucc n y := by
      have hsp := discPush_split_of_bound_45a hbd_ext y
      unfold sparseSourceSucc locSource; linarith [hsp.1, hsp.2]
    rw [hsp_ext, Finset.sum_range_succ]
    have h0sub : n + 1 - 1 - n = 0 := by omega
    rw [h0sub]
    have hsum_congr : ∑ m ∈ Finset.range n, sparseDiscPush (sparseDiscPushIter (n - 1 - m) (sparseSourceSucc m)) y =
        ∑ m ∈ Finset.range n, sparseDiscPushIter (n + 1 - 1 - m) (sparseSourceSucc m) y :=
      Finset.sum_congr rfl fun m hm => by
        rw [Finset.mem_range] at hm
        have hidx : n + 1 - 1 - m = (n - 1 - m) + 1 := by omega
        rw [hidx]; rfl
    rw [hsum_congr]
    change (extCut (n + 1) y + sparseSourceSucc n y) + sparseDiscPushIter (n + 1) sparseQ0 y +
        ∑ m ∈ Finset.range n, sparseDiscPushIter (n + 1 - 1 - m) (sparseSourceSucc m) y =
      extCut (n + 1) y + sparseDiscPushIter (n + 1) sparseQ0 y +
        ((∑ m ∈ Finset.range n, sparseDiscPushIter (n + 1 - 1 - m) (sparseSourceSucc m) y) + sparseSourceSucc n y)
    ring

/-- Joint absolute summability `∑'_j ∑'_n |b_n^∘(r_j)| < ∞` and first-entry mass convergence `a_n^∘(r_j) → p(r_j) ≥ 0`! -/
private lemma killedRecipDiff_ray_abs_summable_45a :
    Summable (fun p : ℕ × ℕ => |killedRecipDiff p.2 (test28Ray p.1)|) ∧
    (∀ j : ℕ, Tendsto (fun n : ℕ => killedRecip n (test28Ray j)) atTop (nhds (rayFirstEntry (test28Ray j))) ∧
      0 ≤ rayFirstEntry (test28Ray j)) ∧
    (∃ M : ℕ → ℝ, Summable M ∧ ∀ n j : ℕ, killedRecip n (test28Ray j) ≤ M j) := by
  have hsrc := killed_and_sparse_sources_l1_45a
  -- Term 1: `∑_n ∑_j |E_n(r_j)| < ∞`
  have hbase : 2 / (3 : ℝ) ^ ((31 : ℝ) / 32) < 1 := by
    have h1 : (2 : ℝ) ^ (32 : ℕ) < (3 : ℝ) ^ (31 : ℕ) := by norm_num
    have h2 : (2 : ℝ) < (3 : ℝ) ^ ((31 : ℝ) / 32) := by
      have hr : ((3 : ℝ) ^ ((31 : ℝ) / 32)) ^ (32 : ℕ) = (3 : ℝ) ^ (31 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      by_contra hle; push Not at hle
      have := pow_le_pow_left₀ (by positivity) hle 32
      rw [hr] at this; linarith
    rw [div_lt_one (by positivity)]; exact h2
  have hE_prod : Summable (fun p : ℕ × ℕ => |extCut p.1 (test28Ray p.2)|) :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun n => (hsrc.2.2.2.1 n).1,
       ((summable_geometric_of_lt_one (by positivity) hbase).mul_left 300).of_nonneg_of_le
         (fun _ => tsum_nonneg fun _ => abs_nonneg _) (fun n => (hsrc.2.2.2.1 n).2)⟩
  -- Term 2: `∑_n ∑_j |(A^∘)^n q_0^∘(r_j)| < ∞` via killing telescope!
  have hQ0_prod := (killedDiscPush_l1_telescope_45a hsrc.2.1).1
  -- Term 3: `∑_m ∑_k ∑_j |(A^∘)^k q_{m+1}^∘(r_j)| ≤ ∑_m ‖q_{m+1}^∘‖₁ < ∞`!
  have hQm_triple : Summable (fun q : ℕ × (ℕ × ℕ) => |killedDiscPushIter q.2.1 (killedSourceSucc q.1) (test28Ray q.2.2)|) :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun m => (killedDiscPush_l1_telescope_45a (hsrc.2.2.2.2.2.2 m).1).1,
       hsrc.2.2.2.2.1.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
         (fun m => (killedDiscPush_l1_telescope_45a (hsrc.2.2.2.2.2.2 m).1).2)⟩
  -- Reindex `(m, (k, j)) ↦ (m + 1 + k, j)`!
  have hQm_prod : Summable (fun p : ℕ × ℕ => ∑ m ∈ Finset.range p.1, |killedDiscPushIter (p.1 - 1 - m) (killedSourceSucc m) (test28Ray p.2)|) := by
    let G : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) → ℝ := fun r =>
      if (r.2.1 + 1 + r.2.2.1, r.2.2.2) = r.1 then
        |killedDiscPushIter r.2.2.1 (killedSourceSucc r.2.1) (test28Ray r.2.2.2)|
      else 0
    have hcol : ∀ q : ℕ × (ℕ × ℕ), HasSum (fun p : ℕ × ℕ => G (p, q))
        |killedDiscPushIter q.2.1 (killedSourceSucc q.1) (test28Ray q.2.2)| := fun q =>
      (hasSum_ite_eq (q.1 + 1 + q.2.1, q.2.2) _).congr_fun fun p => by
        dsimp [G]; by_cases h : p = (q.1 + 1 + q.2.1, q.2.2) <;> simp [h, eq_comm]
    have hswap : Summable (fun r : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => G (r.2, r.1)) :=
      (summable_prod_of_nonneg (fun _ => by dsimp [G]; split_ifs <;> positivity)).mpr
        ⟨fun q => (hcol q).summable, hQm_triple.congr fun q => ((hcol q).tsum_eq).symm⟩
    have hG_prod : Summable G :=
      ((Equiv.prodComm (ℕ × (ℕ × ℕ)) (ℕ × ℕ)).summable_iff (f := G)).mp hswap
    have hrow := (summable_prod_of_nonneg (fun _ => by dsimp [G]; split_ifs <;> positivity)).mp hG_prod
    refine hrow.2.congr fun ⟨n, j⟩ => ?_
    let S : Finset (ℕ × (ℕ × ℕ)) := (Finset.range n).image (fun m => (m, (n - 1 - m, j)))
    have hout : ∀ q : ℕ × (ℕ × ℕ), q ∉ S → G ((n, j), q) = 0 := fun q hq => by
      dsimp [G]; split_ifs with h
      · exfalso; apply hq
        rw [Finset.mem_image]
        have h1 : q.1 + 1 + q.2.1 = n := congrArg Prod.fst h
        have h2 : q.2.2 = j := congrArg Prod.snd h
        refine ⟨q.1, Finset.mem_range.mpr (by omega), ?_⟩
        ext <;> dsimp <;> omega
      · rfl
    rw [tsum_eq_sum hout]
    have hinj : Set.InjOn (fun m : ℕ => (m, (n - 1 - m, j))) ↑(Finset.range n) := fun m₁ _ m₂ _ h =>
      congrArg Prod.fst h
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    dsimp [G]; simp [show m + 1 + (n - 1 - m) = n by omega]
  -- Combine Terms 1 + 2 + 3!
  have hb_nj : Summable (fun p : ℕ × ℕ => |killedRecipDiff p.1 (test28Ray p.2)|) :=
    ((hE_prod.add hQ0_prod).add hQm_prod).of_nonneg_of_le (fun _ => abs_nonneg _) fun ⟨n, j⟩ => by
      rw [killedRecipDiff_decomp_45a n (test28Ray j)]
      calc |extCut n (test28Ray j) + killedDiscPushIter n killedSource0 (test28Ray j) +
              ∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) (test28Ray j)|
          ≤ |extCut n (test28Ray j) + killedDiscPushIter n killedSource0 (test28Ray j)| +
              |∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) (test28Ray j)| := abs_add_le _ _
        _ ≤ (|extCut n (test28Ray j)| + |killedDiscPushIter n killedSource0 (test28Ray j)|) +
              ∑ m ∈ Finset.range n, |killedDiscPushIter (n - 1 - m) (killedSourceSucc m) (test28Ray j)| :=
            add_le_add (abs_add_le _ _) (Finset.abs_sum_le_sum_abs _ _)
  have hb_jn : Summable (fun p : ℕ × ℕ => |killedRecipDiff p.2 (test28Ray p.1)|) :=
    ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ => |killedRecipDiff p.1 (test28Ray p.2)|)).mpr hb_nj
  have hrow_j := (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hb_jn
  refine ⟨hb_jn, fun j => ?_, ⟨fun j => syrRecip 0 (test28Ray j) + ∑' n : ℕ, |killedRecipDiff n (test28Ray j)|,
    (hsrc.1.congr fun j => abs_of_nonneg (by unfold syrRecip; split_ifs <;> [exact div_nonneg (syrDensity_nonneg 0 _) (Nat.cast_nonneg _); exact le_rfl])).add hrow_j.2, ?_⟩⟩
  · have hs_j : Summable (fun n : ℕ => killedRecipDiff n (test28Ray j)) := Summable.of_abs (hrow_j.1 j)
    have htend : Tendsto (fun n : ℕ => killedRecip n (test28Ray j)) atTop (nhds (rayFirstEntry (test28Ray j))) := by
      have h1 := (tendsto_const_nhds (x := syrRecip 0 (test28Ray j))).add hs_j.hasSum.tendsto_sum_nat
      refine h1.congr fun n => ?_
      have htel : ∑ k ∈ Finset.range n, killedRecipDiff k (test28Ray j) =
          killedRecip n (test28Ray j) - killedRecip 0 (test28Ray j) := by
        unfold killedRecipDiff; exact Finset.sum_range_sub (fun k => killedRecip k (test28Ray j)) n
      rw [htel]; unfold killedRecip killedDiscPushIter; ring
    have hnn : 0 ≤ rayFirstEntry (test28Ray j) :=
      ge_of_tendsto htend (eventually_atTop.mpr ⟨0, fun n _ => (killedDiscPush_nonneg_and_le_syr_45a n _).1⟩)
    exact ⟨htend, hnn⟩
  · intro n j
    have htel : killedRecip n (test28Ray j) =
        syrRecip 0 (test28Ray j) + ∑ k ∈ Finset.range n, killedRecipDiff k (test28Ray j) := by
      have h := Finset.sum_range_sub (fun k => killedRecip k (test28Ray j)) n
      change ∑ k ∈ Finset.range n, killedRecipDiff k (test28Ray j) = killedRecip n (test28Ray j) - syrRecip 0 (test28Ray j) at h
      linarith
    rw [htel]
    have hle_sum : ∑ k ∈ Finset.range n, killedRecipDiff k (test28Ray j) ≤ ∑' k : ℕ, |killedRecipDiff k (test28Ray j)| :=
      (Finset.sum_le_sum fun k _ => le_abs_self _).trans ((hrow_j.1 j).sum_le_tsum (Finset.range n) (fun _ _ => abs_nonneg _))
    linarith

/-- Explicit unconditional visit bound `≤ 3 * y + 1` for EVERY odd `y` and EVERY odd `r` (zero Collatz assumption!). -/
private lemma deterministic_visit_bound_explicit_45a {y : ℕ} (_hy : y % 2 = 1) {r : ℕ} (_hr : r % 2 = 1) :
    Summable (fun t : ℕ => if syrOdd r t = y then rDiscProd r t else 0) ∧
    (∑' t : ℕ, if syrOdd r t = y then rDiscProd r t else 0) ≤ 3 * (y : ℝ) + 1 := by
  by_cases hhit : ∃ t : ℕ, syrOdd r t = y
  · let t₀ := Nat.find hhit
    have ht₀ : syrOdd r t₀ = y := Nat.find_spec hhit
    by_cases hper : ∃ K : ℕ, 0 < K ∧ syrOdd y K = y
    · let K := Nat.find hper
      have hK_pos : 0 < K := (Nat.find_spec hper).1
      have hK_eq : syrOdd y K = y := (Nat.find_spec hper).2
      have hK_min : ∀ d : ℕ, 0 < d → d < K → syrOdd y d ≠ y := fun d hd hlt h =>
        Nat.find_min hper hlt ⟨hd, h⟩
      have hq_le : rDiscProd y K ≤ rDisc y := by
        obtain ⟨K', hK'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
        rw [hK']
        unfold rDiscProd
        rw [Finset.prod_range_succ']
        have hle1 : (∏ i ∈ Finset.range K', rDisc (syrOdd y (i + 1))) ≤ 1 :=
          finset_prod_le_one_45a _ (fun i _ => (rDisc_bounds_45a _).1) (fun i _ => (rDisc_bounds_45a _).2)
        have h0 : syrOdd y 0 = y := rfl
        rw [h0]
        exact mul_le_of_le_one_left (rDisc_bounds_45a y).1 hle1
      have hq_lt1 : rDisc y < 1 := by unfold rDisc; rw [div_lt_one (by positivity)]; linarith
      have h1sub : 1 - rDisc y = 1 / (3 * (y : ℝ) + 1) := by
        unfold rDisc; field_simp [(by positivity : 3 * (y : ℝ) + 1 ≠ 0)]; ring
      have hmul_K : ∀ s : ℕ, syrOdd y (s * K) = y := by
        intro s
        induction s with
        | zero => rw [zero_mul]; rfl
        | succ s ihs => rw [Nat.succ_mul, syrOdd_add_45a, ihs, hK_eq]
      have hhit_form : ∀ t : ℕ, syrOdd r t = y → ∃ m : ℕ, t = t₀ + m * K := by
        intro t ht
        have hge : t₀ ≤ t := Nat.find_min' hhit ht
        let d := t - t₀
        have hd_eq : syrOdd y d = y := by
          have : syrOdd r (t₀ + d) = y := by rwa [show t₀ + d = t by omega]
          rwa [syrOdd_add_45a, ht₀] at this
        have hrem : d % K = 0 := by
          by_contra hne
          have hrem_pos : 0 < d % K := Nat.pos_of_ne_zero hne
          have hrem_lt : d % K < K := Nat.mod_lt d hK_pos
          have heq : syrOdd y (d % K) = y := by
            have h1 : d = (d / K) * K + d % K := by rw [mul_comm]; exact (Nat.div_add_mod d K).symm
            rw [h1, syrOdd_add_45a, hmul_K (d / K)] at hd_eq
            exact hd_eq
          exact hK_min (d % K) hrem_pos hrem_lt heq
        have hd_mul : d = (d / K) * K := by
          have hdiv := Nat.div_add_mod d K
          rw [hrem, add_zero, mul_comm] at hdiv
          exact hdiv.symm
        exact ⟨d / K, by omega⟩
      have hpow_le : ∀ m : ℕ, rDiscProd r (t₀ + m * K) ≤ (rDisc y) ^ m := by
        intro m
        rw [rDiscProd_add_45a, ht₀]
        have hm_le : rDiscProd y (m * K) ≤ (rDiscProd y K) ^ m := by
          induction m with
          | zero => simp [rDiscProd]
          | succ m ihm =>
            rw [Nat.succ_mul, rDiscProd_add_45a, pow_succ, hmul_K m]
            exact mul_le_mul_of_nonneg_right ihm (rDiscProd_bounds_45a y K).1
        calc rDiscProd r t₀ * rDiscProd y (m * K)
            ≤ 1 * (rDiscProd y K) ^ m := mul_le_mul (rDiscProd_bounds_45a r t₀).2 hm_le (rDiscProd_bounds_45a _ _).1 zero_le_one
          _ ≤ (rDisc y) ^ m := by rw [one_mul]; exact pow_le_pow_left₀ (rDiscProd_bounds_45a y K).1 hq_le m
      have hinj : Function.Injective (fun m : ℕ => t₀ + m * K) := fun m₁ m₂ h => by
        dsimp only at h
        have h1 : m₁ * K = m₂ * K := Nat.add_left_cancel h
        exact Nat.eq_of_mul_eq_mul_right hK_pos h1
      have hout : ∀ t : ℕ, t ∉ Set.range (fun m : ℕ => t₀ + m * K) → (if syrOdd r t = y then rDiscProd r t else 0) = 0 := by
        intro t ht
        split_ifs with h
        · exfalso; rcases hhit_form t h with ⟨m, rfl⟩; exact ht ⟨m, rfl⟩
        · rfl
      have hsupp : Function.support (fun t : ℕ => if syrOdd r t = y then rDiscProd r t else 0) ⊆ Set.range (fun m : ℕ => t₀ + m * K) := by
        intro t ht; by_contra hnot; exact ht (hout t hnot)
      have hgeom : Summable (fun m : ℕ => (rDisc y) ^ m) :=
        summable_geometric_of_lt_one (rDisc_bounds_45a y).1 hq_lt1
      have hs_m : Summable (fun m : ℕ => if syrOdd r (t₀ + m * K) = y then rDiscProd r (t₀ + m * K) else 0) :=
        hgeom.of_nonneg_of_le (fun _ => by split_ifs <;> [exact (rDiscProd_bounds_45a _ _).1; exact le_rfl])
          (fun m => by split_ifs <;> [exact hpow_le m; exact pow_nonneg (rDisc_bounds_45a y).1 m])
      refine ⟨(hinj.summable_iff hout).mp hs_m, ?_⟩
      rw [← hinj.tsum_eq hsupp]
      calc (∑' m : ℕ, if syrOdd r (t₀ + m * K) = y then rDiscProd r (t₀ + m * K) else 0)
          ≤ ∑' m : ℕ, (rDisc y) ^ m := hs_m.tsum_le_tsum (fun m => by split_ifs <;> [exact hpow_le m; exact pow_nonneg (rDisc_bounds_45a y).1 m]) hgeom
        _ = (1 - rDisc y)⁻¹ := tsum_geometric_of_lt_one (rDisc_bounds_45a y).1 hq_lt1
        _ = 3 * (y : ℝ) + 1 := by rw [h1sub, one_div, inv_inv]
    · -- Non-periodic case: unique visit `t = t₀`!
      have huniq : ∀ t : ℕ, syrOdd r t = y → t = t₀ := by
        intro t ht
        have hge : t₀ ≤ t := Nat.find_min' hhit ht
        by_contra hne
        have hpos : 0 < t - t₀ := by omega
        have hret : syrOdd y (t - t₀) = y := by
          have : syrOdd r (t₀ + (t - t₀)) = y := by rwa [show t₀ + (t - t₀) = t by omega]
          rwa [syrOdd_add_45a, ht₀] at this
        exact hper ⟨t - t₀, hpos, hret⟩
      have hs : HasSum (fun t : ℕ => if syrOdd r t = y then rDiscProd r t else 0) (rDiscProd r t₀) :=
        (hasSum_ite_eq t₀ (rDiscProd r t₀)).congr_fun fun t => by
          by_cases h : t = t₀
          · subst h; simp [ht₀]
          · have hne : syrOdd r t ≠ y := fun heq => h (huniq t heq)
            simp [h, hne]
      refine ⟨hs.summable, ?_⟩
      rw [hs.tsum_eq]
      have := (rDiscProd_bounds_45a r t₀).2
      have : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg _
      linarith
  · have hzero : ∀ t : ℕ, (if syrOdd r t = y then rDiscProd r t else 0) = 0 := fun t => by
      simp [show syrOdd r t ≠ y from fun h => hhit ⟨t, h⟩]
    have hhs : HasSum (fun t : ℕ => if syrOdd r t = y then rDiscProd r t else 0) 0 :=
      hasSum_zero.congr_fun fun t => hzero t
    refine ⟨hhs.summable, ?_⟩
    rw [hhs.tsum_eq]; positivity

/-- Exact renewal decomposition of `syrRecip n` via killed paths + last exit from `R`! -/
private lemma syrRecip_renewal_H_45a (n : ℕ) :
    syrRecip n test28H =
      ∑' j : ℕ, ∑ t ∈ Finset.range (n + 1),
        if syrOdd (test28Ray j) t = test28H then rDiscProd (test28Ray j) t * killedRecip (n - t) (test28Ray j) else 0 := by
  -- First prove exact pushforward formula for `discPushIter k (rayOutPush g) y` for any `g ≥ 0` with `∑_j g(r_j) < ∞`!
  have hpush_ray : ∀ (g : ℕ → ℝ) (hg_nn : ∀ j : ℕ, 0 ≤ g (test28Ray j))
      (hg_s : Summable fun j : ℕ => g (test28Ray j)) (k y : ℕ),
      discPushIter k (rayOutPush g) y =
        ∑' j : ℕ, if syrOdd (test28Ray j) (k + 1) = y then rDiscProd (test28Ray j) (k + 1) * g (test28Ray j) else 0 := by
    intro g hg_nn hg_s k
    induction k with
    | zero =>
      intro y
      unfold discPushIter rayOutPush
      rw [← test28Ray_inj_45a.tsum_eq (f := fun x => if x % 2 = 1 ∧ x ∈ sparseRay ∧ syr x = y then rDisc x * g x else 0)]
      · refine tsum_congr fun j => ?_
        have hodd := (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
        have hmem : test28Ray j ∈ sparseRay := ⟨j, rfl⟩
        have h0 : syrOdd (test28Ray j) 0 = test28Ray j := rfl
        unfold rDiscProd; simp [hodd, hmem, syrOdd_one_eq_syr_45a, h0]
      · intro x hx; rw [Function.mem_support] at hx; by_contra hnot; apply hx
        have hnot' : x ∉ sparseRay := fun ⟨j, hj⟩ => hnot ⟨j, hj⟩
        simp [hnot']
    | succ k ih =>
      intro y
      unfold discPushIter discPush
      simp_rw [ih]
      let F : ℕ × ℕ → ℝ := fun p =>
        if p.1 % 2 = 1 ∧ syr p.1 = y then
          rDisc p.1 * (if syrOdd (test28Ray p.2) (k + 1) = p.1 then
            rDiscProd (test28Ray p.2) (k + 1) * g (test28Ray p.2) else 0)
        else 0
      have hF_nn : ∀ p : ℕ × ℕ, 0 ≤ F p := fun p => by
        dsimp [F]; split_ifs
        · exact mul_nonneg (rDisc_bounds_45a _).1 (mul_nonneg (rDiscProd_bounds_45a _ _).1 (hg_nn p.2))
        · exact mul_nonneg (rDisc_bounds_45a _).1 le_rfl
        · exact le_rfl
      have hcol : ∀ j : ℕ, HasSum (fun x : ℕ => F (x, j))
          (if syrOdd (test28Ray j) (k + 2) = y then rDiscProd (test28Ray j) (k + 2) * g (test28Ray j) else 0) := by
        intro j
        set x₀ := syrOdd (test28Ray j) (k + 1) with hx₀_def
        have hx₀_odd : x₀ % 2 = 1 :=
          syrOdd_odd_45a (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1 (k + 1)
        refine (hasSum_ite_eq x₀ _).congr_fun fun x => ?_
        by_cases hx : x = x₀
        · subst hx
          dsimp only [F]
          have hstep : syrOdd (test28Ray j) (k + 2) = syr x₀ := syrOdd_succ_45a (test28Ray j) (k + 1)
          have hrp : rDiscProd (test28Ray j) (k + 2) = rDiscProd (test28Ray j) (k + 1) * rDisc x₀ := by
            unfold rDiscProd; rw [Finset.prod_range_succ]
          rw [← hx₀_def, hstep, hrp]
          simp only [hx₀_odd, true_and, ↓reduceIte]
          split_ifs <;> ring
        · dsimp only [F]
          have hne : syrOdd (test28Ray j) (k + 1) ≠ x := fun heq => hx (heq.symm.trans hx₀_def.symm)
          simp [hx, hne]
      have hcol_sum : Summable (fun j : ℕ => if syrOdd (test28Ray j) (k + 2) = y then
          rDiscProd (test28Ray j) (k + 2) * g (test28Ray j) else 0) :=
        hg_s.of_nonneg_of_le (fun j => by split_ifs <;> [exact mul_nonneg (rDiscProd_bounds_45a _ _).1 (hg_nn j); exact le_rfl])
          fun j => by
            split_ifs
            · exact mul_le_of_le_one_left (hg_nn j) (rDiscProd_bounds_45a _ _).2
            · exact hg_nn j
      have hswap : Summable (fun p : ℕ × ℕ => F (p.2, p.1)) :=
        (summable_prod_of_nonneg (fun p => hF_nn (p.2, p.1))).mpr
          ⟨fun j => (hcol j).summable, hcol_sum.congr fun j => ((hcol j).tsum_eq).symm⟩
      have hprod : Summable F := ((Equiv.prodComm ℕ ℕ).summable_iff (f := F)).mp hswap
      have hrow := (summable_prod_of_nonneg hF_nn).mp hprod
      have hmul_in : ∀ x : ℕ,
          (if x % 2 = 1 ∧ syr x = y then
            rDisc x * ∑' j : ℕ, if syrOdd (test28Ray j) (k + 1) = x then rDiscProd (test28Ray j) (k + 1) * g (test28Ray j) else 0
          else 0) = ∑' j : ℕ, F (x, j) := fun x => by
        by_cases h : x % 2 = 1 ∧ syr x = y
        · simp only [h, and_self, ↓reduceIte, ← tsum_mul_left]
          exact tsum_congr fun j => by dsimp [F]; simp [h]
        · simp only [h, ↓reduceIte]
          exact ((hasSum_zero.congr_fun fun j => by dsimp [F]; simp [h]).tsum_eq).symm
      simp_rw [hmul_in]
      calc (∑' x : ℕ, ∑' j : ℕ, F (x, j))
          = ∑' p : ℕ × ℕ, F p := (hprod.tsum_prod' hrow.1).symm
        _ = ∑' p : ℕ × ℕ, F (p.2, p.1) := ((Equiv.prodComm ℕ ℕ).tsum_eq F).symm
        _ = ∑' j : ℕ, ∑' x : ℕ, F (x, j) := hswap.tsum_prod' (fun j => (hcol j).summable)
        _ = _ := tsum_congr fun j => (hcol j).tsum_eq
  -- Next prove `syrRecip n y = killedRecip n y + ∑ k ∈ Finset.range n, discPushIter (n - 1 - k) (rayOutPush (killedRecip k)) y`!
  have hren : ∀ (m y : ℕ), syrRecip m y =
      killedRecip m y + ∑ k ∈ Finset.range m, discPushIter (m - 1 - k) (rayOutPush (killedRecip k)) y := by
    intro m
    induction m with
    | zero => intro y; simp [killedRecip, killedDiscPushIter]
    | succ m ih =>
      intro y
      rw [syrRecip_step m y]
      have hfun : syrRecip m = fun x =>
          killedRecip m x + ∑ k ∈ Finset.range m, discPushIter (m - 1 - k) (rayOutPush (killedRecip k)) x :=
        funext fun x => ih x
      rw [hfun]
      have hbd_kill : ∀ x : ℕ, x % 2 = 1 → |killedRecip m x| ≤ (2 : ℝ) ^ m / (x : ℝ) := fun x hx => by
        have hnn := killedDiscPush_nonneg_and_le_syr_45a m x
        rw [abs_of_nonneg hnn.1]
        calc killedRecip m x ≤ syrRecip m x := hnn.2
          _ = syrDensity m x / (x : ℝ) := by unfold syrRecip; simp [hx]
          _ ≤ (2 : ℝ) ^ m / (x : ℝ) := div_le_div_of_nonneg_right (syrDensity_le_two_pow m x) (Nat.cast_nonneg _)
      have hs_kill : Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then rDisc x * killedRecip m x else 0) :=
        Summable.of_abs ((discPush_syr_summable_of_bound_45a hbd_kill y).congr fun x => by split_ifs <;> simp)
      have hray_l1 : ∀ k : ℕ, Summable (fun x : ℕ => |rayOutPush (killedRecip k) x|) := fun k => by
        obtain ⟨M, hM, hMle⟩ := killedRecipDiff_ray_abs_summable_45a.2.2
        have hkj : Summable (fun j : ℕ => |killedRecip k (test28Ray j)|) :=
          hM.of_nonneg_of_le (fun _ => abs_nonneg _) fun j => by
            rw [abs_of_nonneg (killedDiscPush_nonneg_and_le_syr_45a k _).1]; exact hMle k j
        exact (rayOutPush_l1_le_45a hkj).1
      have hs_k : ∀ k ∈ Finset.range m, Summable (fun x : ℕ =>
          if x % 2 = 1 ∧ syr x = y then rDisc x * discPushIter (m - 1 - k) (rayOutPush (killedRecip k)) x else 0) :=
        fun k _ => (discPush_l1_step_45a (discPushIter_l1_45a (hray_l1 k) (m - 1 - k)).1).1 y
      have hs_sum : Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then
          rDisc x * (∑ k ∈ Finset.range m, discPushIter (m - 1 - k) (rayOutPush (killedRecip k)) x) else 0) :=
        (summable_sum hs_k).congr fun x => by split_ifs <;> [rw [Finset.mul_sum]; simp]
      have hd_add : discPush (fun x => killedRecip m x + ∑ k ∈ Finset.range m, discPushIter (m - 1 - k) (rayOutPush (killedRecip k)) x) y =
          discPush (killedRecip m) y + ∑ k ∈ Finset.range m, discPush (discPushIter (m - 1 - k) (rayOutPush (killedRecip k))) y := by
        unfold discPush
        rw [show (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then rDisc x * (killedRecip m x + ∑ k ∈ Finset.range m, discPushIter (m - 1 - k) (rayOutPush (killedRecip k)) x) else 0) =
              fun x => (if x % 2 = 1 ∧ syr x = y then rDisc x * killedRecip m x else 0) +
                (if x % 2 = 1 ∧ syr x = y then rDisc x * (∑ k ∈ Finset.range m, discPushIter (m - 1 - k) (rayOutPush (killedRecip k)) x) else 0) from
              funext fun x => by split_ifs <;> ring,
          hs_kill.tsum_add hs_sum]
        congr 1
        rw [← Summable.tsum_finsetSum hs_k]
        refine tsum_congr fun x => by split_ifs <;> [rw [Finset.mul_sum]; simp]
      rw [hd_add, (discPush_split_of_bound_45a hbd_kill y).1, Finset.sum_range_succ]
      have h0sub : m + 1 - 1 - m = 0 := by omega
      rw [h0sub]
      have hcongr : ∑ k ∈ Finset.range m, discPush (discPushIter (m - 1 - k) (rayOutPush (killedRecip k))) y =
          ∑ k ∈ Finset.range m, discPushIter (m + 1 - 1 - k) (rayOutPush (killedRecip k)) y :=
        Finset.sum_congr rfl fun k hk => by
          rw [Finset.mem_range] at hk
          rw [show m + 1 - 1 - k = (m - 1 - k) + 1 by omega]; rfl
      rw [hcongr]
      change killedRecip (m + 1) y + rayOutPush (killedRecip m) y +
          ∑ k ∈ Finset.range m, discPushIter (m + 1 - 1 - k) (rayOutPush (killedRecip k)) y =
        killedRecip (m + 1) y + ((∑ k ∈ Finset.range m, discPushIter (m + 1 - 1 - k) (rayOutPush (killedRecip k)) y) + rayOutPush (killedRecip m) y)
      ring
  -- Evaluate at `y = test28H = test28Ray 0` and combine `t = 0` (`killedRecip n test28H`) with `t = n - k ≥ 1`!
  rw [hren n test28H]
  obtain ⟨M, hM, hMle⟩ := killedRecipDiff_ray_abs_summable_45a.2.2
  have hkj_s : ∀ k : ℕ, Summable (fun j : ℕ => killedRecip k (test28Ray j)) := fun k =>
    hM.of_nonneg_of_le (fun j => (killedDiscPush_nonneg_and_le_syr_45a k _).1) (fun j => hMle k j)
  have hterm_t : ∀ t : ℕ, t ≤ n →
      Summable (fun j : ℕ => if syrOdd (test28Ray j) t = test28H then rDiscProd (test28Ray j) t * killedRecip (n - t) (test28Ray j) else 0) :=
    fun t _ => (hkj_s (n - t)).of_nonneg_of_le
      (fun j => by split_ifs <;> [exact mul_nonneg (rDiscProd_bounds_45a _ _).1 (killedDiscPush_nonneg_and_le_syr_45a _ _).1; exact le_rfl])
      fun j => by
        split_ifs
        · exact mul_le_of_le_one_left (killedDiscPush_nonneg_and_le_syr_45a _ _).1 (rDiscProd_bounds_45a _ _).2
        · exact (killedDiscPush_nonneg_and_le_syr_45a _ _).1
  have ht0 : killedRecip n test28H =
      ∑' j : ℕ, if syrOdd (test28Ray j) 0 = test28H then rDiscProd (test28Ray j) 0 * killedRecip (n - 0) (test28Ray j) else 0 := by
    rw [tsum_eq_single 0]
    · have h0 : syrOdd test28H 0 = test28H := rfl
      simp only [Nat.sub_zero, rDiscProd, Finset.range_zero, Finset.prod_empty, one_mul, test28Ray, h0, ↓reduceIte]
    · intro j hj
      split_ifs with h
      · exfalso
        have h0 : test28Ray 0 = test28H := rfl
        have : test28Ray j = test28Ray 0 := h.trans h0.symm
        exact hj (test28Ray_inj_45a this)
      · rfl
  have hsum_tail : (∑ k ∈ Finset.range n, discPushIter (n - 1 - k) (rayOutPush (killedRecip k)) test28H) =
      ∑ t ∈ Finset.range n, ∑' j : ℕ,
        if syrOdd (test28Ray j) (t + 1) = test28H then rDiscProd (test28Ray j) (t + 1) * killedRecip (n - (t + 1)) (test28Ray j) else 0 := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    have hidx : n - 1 - (n - 1 - t) = t := by omega
    have hsub : n - 1 - t = n - (t + 1) := by omega
    rw [hidx, hsub]
    exact hpush_ray (killedRecip (n - (t + 1))) (fun j => (killedDiscPush_nonneg_and_le_syr_45a _ _).1)
      (hkj_s (n - (t + 1))) t test28H
  rw [ht0, hsum_tail]
  have htsum_fin : (∑' j : ℕ, ∑ t ∈ Finset.range (n + 1),
      if syrOdd (test28Ray j) t = test28H then rDiscProd (test28Ray j) t * killedRecip (n - t) (test28Ray j) else 0) =
      ∑ t ∈ Finset.range (n + 1), ∑' j : ℕ,
        if syrOdd (test28Ray j) t = test28H then rDiscProd (test28Ray j) t * killedRecip (n - t) (test28Ray j) else 0 :=
    Summable.tsum_finsetSum fun t ht => hterm_t t (by rw [Finset.mem_range] at ht; omega)
  rw [htsum_fin, Finset.sum_range_succ']
  ring

/-- **Unconditional positive escaping flux lower bound (`sparseRayFlux_pos_lower_bound_45a`):**
WITHOUT assuming Collatz, `0 < syrLimit test28H / (test28RayQ * (3 * test28H + 1)) ≤ sparseRayFlux`! -/
private lemma sparseRayFlux_pos_lower_bound_45a :
    syrLimit test28H / (test28H : ℝ) =
      ∑' j : ℕ, rayFirstEntry (test28Ray j) *
        (∑' t : ℕ, if syrOdd (test28Ray j) t = test28H then rDiscProd (test28Ray j) t else 0) ∧
    syrLimit test28H / (test28H : ℝ) ≤ (3 * (test28H : ℝ) + 1) * ∑' j : ℕ, rayFirstEntry (test28Ray j) ∧
    (∀ j : ℕ, (test28H : ℝ) / test28RayQ ≤ sparseRayRInf j ∧
      sparseRDisc (test28Ray j) * sparseRayRInf (j + 1) = sparseRayRInf j) ∧
    0 < syrLimit test28H / (test28RayQ * (3 * (test28H : ℝ) + 1)) ∧
    syrLimit test28H / (test28RayQ * (3 * (test28H : ℝ) + 1)) ≤ sparseRayFlux := by
  have hH_odd : test28H % 2 = 1 := (test28_ray_properties_and_non_repetition.2.2.1 0).2.2.2.2.1
  have hH_not3 : ¬ 3 ∣ test28H := (test28_ray_properties_and_non_repetition.2.2.1 0).2.2.2.2.2
  have hH_pos : (0 : ℝ) < (test28H : ℝ) := by exact_mod_cast (show 0 < test28H by omega)
  have hQ_pos : 0 < test28RayQ := lt_trans hH_pos test28_ray_properties_and_non_repetition.2.2.2.2.2.1
  -- Step 1: Dominated convergence on `(j, t) : ℕ × ℕ` in `syrRecip_renewal_H_45a`!
  obtain ⟨M, hM_summ, hM_le⟩ := killedRecipDiff_ray_abs_summable_45a.2.2
  let bound : ℕ × ℕ → ℝ := fun p =>
    (if syrOdd (test28Ray p.1) p.2 = test28H then rDiscProd (test28Ray p.1) p.2 else 0) * M p.1
  have hV_bd : ∀ j : ℕ,
      Summable (fun t : ℕ => if syrOdd (test28Ray j) t = test28H then rDiscProd (test28Ray j) t else 0) ∧
      (∑' t : ℕ, if syrOdd (test28Ray j) t = test28H then rDiscProd (test28Ray j) t else 0) ≤ 3 * (test28H : ℝ) + 1 :=
    fun j => deterministic_visit_bound_explicit_45a hH_odd (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
  have hM_nn : ∀ j : ℕ, 0 ≤ M j := fun j =>
    le_trans (killedDiscPush_nonneg_and_le_syr_45a 0 _).1 (hM_le 0 j)
  have hbound_summ : Summable bound := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (by split_ifs <;> [exact (rDiscProd_bounds_45a _ _).1; exact le_rfl]) (hM_nn p.1))).mpr
      ⟨fun j => (hV_bd j).1.mul_right (M j), ?_⟩
    refine (hM_summ.mul_left (3 * (test28H : ℝ) + 1)).of_nonneg_of_le
      (fun j => tsum_nonneg fun t => mul_nonneg (by split_ifs <;> [exact (rDiscProd_bounds_45a _ _).1; exact le_rfl]) (hM_nn j))
      fun j => by
        dsimp [bound]; rw [tsum_mul_right]
        exact mul_le_mul_of_nonneg_right (hV_bd j).2 (hM_nn j)
  let F : ℕ → ℕ × ℕ → ℝ := fun n p =>
    if p.2 ≤ n ∧ syrOdd (test28Ray p.1) p.2 = test28H then rDiscProd (test28Ray p.1) p.2 * killedRecip (n - p.2) (test28Ray p.1) else 0
  let Flim : ℕ × ℕ → ℝ := fun p =>
    (if syrOdd (test28Ray p.1) p.2 = test28H then rDiscProd (test28Ray p.1) p.2 else 0) * rayFirstEntry (test28Ray p.1)
  have hF_eq : ∀ n : ℕ, syrRecip n test28H = ∑' p : ℕ × ℕ, F n p := by
    intro n
    rw [syrRecip_renewal_H_45a n]
    have hFn_summ : Summable (F n) := hbound_summ.of_nonneg_of_le
      (fun p => by dsimp [F]; split_ifs <;> [exact mul_nonneg (rDiscProd_bounds_45a _ _).1 (killedDiscPush_nonneg_and_le_syr_45a _ _).1; exact le_rfl])
      fun p => by
        dsimp [F, bound]; split_ifs with h1 h2
        · exact mul_le_mul_of_nonneg_left (hM_le (n - p.2) p.1) (rDiscProd_bounds_45a _ _).1
        · exfalso; exact h2 h1.2
        · exact mul_nonneg (rDiscProd_bounds_45a _ _).1 (hM_nn p.1)
        · rw [zero_mul]
    have hrow_n : ∀ j : ℕ, Summable (fun t : ℕ => F n (j, t)) := fun j =>
      hFn_summ.comp_injective (Prod.mk_right_injective j)
    rw [hFn_summ.tsum_prod' hrow_n]
    refine tsum_congr fun j => ?_
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun t ht => by
      rw [Finset.mem_range] at ht; dsimp [F]; simp [show ¬ t ≤ n by omega]]
    refine Finset.sum_congr rfl fun t ht => by
      rw [Finset.mem_range] at ht; dsimp [F]; simp [show t ≤ n by omega]
  have hF_tend : Tendsto (fun n : ℕ => ∑' p : ℕ × ℕ, F n p) atTop (nhds (∑' p : ℕ × ℕ, Flim p)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_summ (fun p => ?_) (eventually_atTop.mpr ⟨0, fun n _ p => ?_⟩)
    · have hbase := (killedRecipDiff_ray_abs_summable_45a.2.1 p.1).1
      have hshift : Tendsto (fun n : ℕ => killedRecip (n - p.2) (test28Ray p.1)) atTop (nhds (rayFirstEntry (test28Ray p.1))) :=
        hbase.comp (tendsto_sub_atTop_nat p.2)
      have hmul := hshift.const_mul (if syrOdd (test28Ray p.1) p.2 = test28H then rDiscProd (test28Ray p.1) p.2 else 0)
      refine hmul.congr' (eventually_atTop.mpr ⟨p.2, fun n hn => ?_⟩)
      dsimp [F, Flim]
      by_cases hhit : syrOdd (test28Ray p.1) p.2 = test28H
      · simp [hn, hhit]
      · simp [hhit]
    · rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [F]; split_ifs <;> [exact mul_nonneg (rDiscProd_bounds_45a _ _).1 (killedDiscPush_nonneg_and_le_syr_45a _ _).1; exact le_rfl])]
      dsimp [F, bound]; split_ifs with h1 h2
      · exact mul_le_mul_of_nonneg_left (hM_le (n - p.2) p.1) (rDiscProd_bounds_45a _ _).1
      · exfalso; exact h2 h1.2
      · exact mul_nonneg (rDiscProd_bounds_45a _ _).1 (hM_nn p.1)
      · rw [zero_mul]
  have hLHS_tend : Tendsto (fun n : ℕ => syrRecip n test28H) atTop (nhds (syrLimit test28H / (test28H : ℝ))) := by
    have hlim := (syracuse_density_pointwise_limit_exists.1 test28H hH_odd).1.div_const (test28H : ℝ)
    refine hlim.congr fun n => by unfold syrRecip; simp [hH_odd]
  have hFlim_summ : Summable Flim := hbound_summ.of_nonneg_of_le
    (fun p => mul_nonneg (by split_ifs <;> [exact (rDiscProd_bounds_45a _ _).1; exact le_rfl]) (killedRecipDiff_ray_abs_summable_45a.2.1 p.1).2)
    fun p => by
      dsimp [Flim, bound]
      have hp_le : rayFirstEntry (test28Ray p.1) ≤ M p.1 :=
        le_of_tendsto (killedRecipDiff_ray_abs_summable_45a.2.1 p.1).1 (eventually_atTop.mpr ⟨0, fun n _ => hM_le n p.1⟩)
      exact mul_le_mul_of_nonneg_left hp_le (by split_ifs <;> [exact (rDiscProd_bounds_45a _ _).1; exact le_rfl])
  have hren_eq : syrLimit test28H / (test28H : ℝ) =
      ∑' j : ℕ, rayFirstEntry (test28Ray j) *
        (∑' t : ℕ, if syrOdd (test28Ray j) t = test28H then rDiscProd (test28Ray j) t else 0) := by
    have h1 := tendsto_nhds_unique hLHS_tend (hF_tend.congr fun n => (hF_eq n).symm)
    rw [h1, hFlim_summ.tsum_prod' (fun j => hFlim_summ.comp_injective (Prod.mk_right_injective j))]
    refine tsum_congr fun j => by dsimp [Flim]; rw [tsum_mul_right, mul_comm]
  have hp_summ : Summable (fun j : ℕ => rayFirstEntry (test28Ray j)) :=
    hM_summ.of_nonneg_of_le (fun j => (killedRecipDiff_ray_abs_summable_45a.2.1 j).2) fun j =>
      le_of_tendsto (killedRecipDiff_ray_abs_summable_45a.2.1 j).1 (eventually_atTop.mpr ⟨0, fun n _ => hM_le n j⟩)
  have hren_le : syrLimit test28H / (test28H : ℝ) ≤ (3 * (test28H : ℝ) + 1) * ∑' j : ℕ, rayFirstEntry (test28Ray j) := by
    rw [hren_eq, ← tsum_mul_left]
    have hs_lhs : Summable (fun j : ℕ => rayFirstEntry (test28Ray j) *
        ∑' t : ℕ, if syrOdd (test28Ray j) t = test28H then rDiscProd (test28Ray j) t else 0) :=
      (hp_summ.mul_left (3 * (test28H : ℝ) + 1)).of_nonneg_of_le
        (fun j => mul_nonneg (killedRecipDiff_ray_abs_summable_45a.2.1 j).2 (tsum_nonneg fun _ => by split_ifs <;> [exact (rDiscProd_bounds_45a _ _).1; exact le_rfl]))
        (fun j => by rw [mul_comm (rayFirstEntry _)]; exact mul_le_mul_of_nonneg_right (hV_bd j).2 (killedRecipDiff_ray_abs_summable_45a.2.1 j).2)
    exact hs_lhs.tsum_le_tsum (fun j => by
      rw [mul_comm (rayFirstEntry _)]; exact mul_le_mul_of_nonneg_right (hV_bd j).2 (killedRecipDiff_ray_abs_summable_45a.2.1 j).2)
      (hp_summ.mul_left _)
  -- Step 2: `sparseRayRInf j ≥ H / Q^*` and exact step `sparseRDisc r_j * R_∞^*(r_{j+1}) = R_∞^*(r_j)`!
  have hW_step : ∀ j : ℕ, test28W (j + 1) = (3 / (2 : ℝ) ^ test28A j) * test28W j ∧ 0 < test28W j := by
    intro j
    have hw_pos : ∀ k : ℕ, 0 < test28W k := fun k => by
      have h1 := (test28_ray_properties_and_non_repetition.2.1 k).1
      have h2 : (0 : ℝ) < (1 + (k : ℝ) / (test28N : ℝ)) ^ test28PExp := by
        unfold test28N test28PExp; positivity
      linarith
    refine ⟨?_, hw_pos j⟩
    have hA1 : 1 ≤ test28A j := by rcases test28_ray_properties_and_non_repetition.1 j with h | h <;> omega
    have hP_eq : test28P (j + 1) = test28P j + test28A j := by unfold test28A at hA1 ⊢; omega
    unfold test28W
    rw [pow_succ, hP_eq, pow_add]
    field_simp [(by positivity : (2 : ℝ) ^ test28P j ≠ 0), (by positivity : (2 : ℝ) ^ test28A j ≠ 0)]
  have hratio_mono : ∀ j : ℕ, (test28Ray j : ℝ) / test28W j ≤ (test28Ray (j + 1) : ℝ) / test28W (j + 1) ∧
      sparseRDisc (test28Ray j) * sparseRayRInf (j + 1) = sparseRayRInf j := by
    intro j
    have hsp := test28_ray_properties_and_non_repetition.2.2.1 j
    have hstep_r : (2 : ℝ) ^ test28A j * (test28Ray (j + 1) : ℝ) = 3 * (test28Ray j : ℝ) + (test28RayD j : ℝ) := by
      exact_mod_cast hsp.1
    have hws := hW_step j
    have hWne : test28W j ≠ 0 := hws.2.ne'
    have h2ne : (2 : ℝ) ^ test28A j ≠ 0 := by positivity
    have hratio_step : (test28Ray (j + 1) : ℝ) / test28W (j + 1) =
        (test28Ray j : ℝ) / test28W j + (test28RayD j : ℝ) / (3 * test28W j) := by
      rw [hws.1]
      have hr1 : (test28Ray (j + 1) : ℝ) = (3 * (test28Ray j : ℝ) + (test28RayD j : ℝ)) / (2 : ℝ) ^ test28A j := by
        rw [eq_div_iff h2ne, mul_comm]; exact hstep_r
      rw [hr1]; field_simp [hWne, h2ne]
    have hle : (test28Ray j : ℝ) / test28W j ≤ (test28Ray (j + 1) : ℝ) / test28W (j + 1) := by
      rw [hratio_step]; linarith [show (0 : ℝ) ≤ (test28RayD j : ℝ) / (3 * test28W j) by
        have := hws.2; positivity]
    refine ⟨hle, ?_⟩
    unfold sparseRayRInf sparseRDisc
    rw [(sparseMap_on_ray_45a j).2.2, ← hstep_r, hws.1]
    have hr1_ne : (test28Ray (j + 1) : ℝ) ≠ 0 := by
      have : 0 < test28Ray (j + 1) := by have := (test28_ray_properties_and_non_repetition.2.2.1 (j + 1)).2.2.2.2.1; omega
      positivity
    field_simp [hQ_pos.ne', hWne, h2ne, hr1_ne]
  have hRinf_lb : ∀ j : ℕ, (test28H : ℝ) / test28RayQ ≤ sparseRayRInf j := by
    intro j
    have hgeH : (test28H : ℝ) ≤ (test28Ray j : ℝ) / test28W j := by
      induction j with
      | zero =>
        have hW0 : test28W 0 = 1 := by
          unfold test28W test28P test28F test28N test28PExp
          simp
        rw [hW0, div_one]; rfl
      | succ j ih => exact ih.trans (hratio_mono j).1
    unfold sparseRayRInf
    exact div_le_div_of_nonneg_right hgeH hQ_pos.le
  have hRinf_ub : ∀ j : ℕ, sparseRayRInf j ≤ 1 := by
    intro j
    unfold sparseRayRInf
    rw [div_le_one hQ_pos]
    have hmono : Monotone (fun k : ℕ => (test28Ray k : ℝ) / test28W k) :=
      monotone_nat_of_le_succ fun k => (hratio_mono k).1
    exact ge_of_tendsto test28_ray_properties_and_non_repetition.2.2.2.2.1
      (eventually_atTop.mpr ⟨j, fun k hk => hmono hk⟩)
  -- Step 3: Uniform unit floor at `test28H` directly via Wave 34A's `syracuse_density_pointwise_limit_exists`!
  obtain ⟨β, hβ_pos, hβ_floor⟩ := syracuse_density_pointwise_limit_exists.2.2
  have hH_floor : β ≤ syrLimit test28H := hβ_floor test28H hH_odd hH_not3
  have hlim_pos : 0 < syrLimit test28H := lt_of_lt_of_le hβ_pos hH_floor
  have hlb_pos : 0 < syrLimit test28H / (test28RayQ * (3 * (test28H : ℝ) + 1)) := by positivity
  -- Step 4: Conclude `syrLimit H / (Q^* (3 H + 1)) ≤ sparseRayFlux`!
  have hflux_summ : Summable (fun j : ℕ => rayFirstEntry (test28Ray j) * sparseRayRInf j) :=
    hp_summ.of_nonneg_of_le
      (fun j => mul_nonneg (killedRecipDiff_ray_abs_summable_45a.2.1 j).2 (le_trans (by positivity) (hRinf_lb j)))
      (fun j => mul_le_of_le_one_right (killedRecipDiff_ray_abs_summable_45a.2.1 j).2 (hRinf_ub j))
  have hflux_lb : syrLimit test28H / (test28RayQ * (3 * (test28H : ℝ) + 1)) ≤ sparseRayFlux := by
    have h1 : ((test28H : ℝ) / test28RayQ) * ∑' j : ℕ, rayFirstEntry (test28Ray j) ≤ sparseRayFlux := by
      unfold sparseRayFlux
      rw [← tsum_mul_left]
      exact (hp_summ.mul_left _).tsum_le_tsum (fun j => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hRinf_lb j) (killedRecipDiff_ray_abs_summable_45a.2.1 j).2) hflux_summ
    have h2 : syrLimit test28H / ((test28H : ℝ) * (3 * (test28H : ℝ) + 1)) ≤ ∑' j : ℕ, rayFirstEntry (test28Ray j) := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hren_le hH_pos.le
      rw [mul_div_cancel₀ _ hH_pos.ne'] at hmul
      linarith
    calc syrLimit test28H / (test28RayQ * (3 * (test28H : ℝ) + 1))
        = ((test28H : ℝ) / test28RayQ) * (syrLimit test28H / ((test28H : ℝ) * (3 * (test28H : ℝ) + 1))) := by
          field_simp [hH_pos.ne', hQ_pos.ne', (by positivity : 3 * (test28H : ℝ) + 1 ≠ 0)]
      _ ≤ ((test28H : ℝ) / test28RayQ) * ∑' j : ℕ, rayFirstEntry (test28Ray j) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ sparseRayFlux := h1
  exact ⟨hren_eq, hren_le, fun j => ⟨hRinf_lb j, (hratio_mono j).2⟩, hlb_pos, hflux_lb⟩

/-! ### Block C: Exact Cutoff Shift, Twisted Conservation Law & Fate 1/2/3 Decomposition -/

private lemma syrOdd_zero_45a (z : ℕ) : syrOdd z 0 = z := rfl

private lemma abs_tsum_le_tsum_abs_45a {α : Type*} {f : α → ℝ} (hf : Summable fun x => |f x|) :
    |∑' x : α, f x| ≤ ∑' x : α, |f x| :=
  Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm (hf.congr fun _ => (Real.norm_eq_abs _).symm)

private lemma norm_cPhase_sub_one_le_45a (θ : ℝ) : ‖cPhase θ - 1‖ ≤ |θ| := by
  have hsq : ‖cPhase θ - 1‖ ^ 2 ≤ θ ^ 2 := by
    unfold cPhase
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    have hre : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).re = Real.cos θ - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).im = Real.sin θ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ = 4 * Real.sin (θ / 2) ^ 2 := by
      have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h1 := Real.cos_two_mul (θ / 2)
        have h2 := Real.sin_sq_add_cos_sq (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h1
        linarith
      have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have h1 := Real.sin_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h1
        exact h1
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      rw [hc, hs]
      nlinarith [sq_nonneg (Real.sin (θ / 2)), hsc]
    rw [htrig]
    have habs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsq' := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, sq_abs] at hsq'
    linarith [show 4 * (θ / 2) ^ 2 = θ ^ 2 by ring]
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hsq) (abs_nonneg _)

private lemma norm_twistedLoss_le_45a (ℓ : ℤ) {x : ℕ} (hx : x % 2 = 1) :
    ‖twistedLoss ℓ x‖ ≤ (1 + |dyadicFreq ℓ|) / (3 * (x : ℝ)) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  set u : ℝ := 1 / (3 * (x : ℝ))
  have hu_nn : 0 ≤ u := by positivity
  have hlog : 0 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u :=
    ⟨Real.log_nonneg (by linarith), (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩
  have hph : ‖cPhase (dyadicFreq ℓ * Real.log (1 + u)) - 1‖ ≤ |dyadicFreq ℓ| * u :=
    (norm_cPhase_sub_one_le_45a _).trans (by
      rw [abs_mul, abs_of_nonneg hlog.1]
      exact mul_le_mul_of_nonneg_left hlog.2 (abs_nonneg _))
  have hr_sub : 1 - rDisc x ≤ u := by
    unfold rDisc; dsimp [u]
    have hden : 0 < 3 * (x : ℝ) + 1 := by positivity
    rw [show 1 - 3 * (x : ℝ) / (3 * (x : ℝ) + 1) = 1 / (3 * (x : ℝ) + 1) by field_simp [hden.ne']; ring]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hsp : twistedLoss ℓ x = ((1 - rDisc x : ℝ) : ℂ) - (rDisc x : ℂ) * (cPhase (dyadicFreq ℓ * Real.log (1 + u)) - 1) := by
    unfold twistedLoss rDisc; dsimp [u]; push_cast; ring
  rw [hsp]
  calc ‖((1 - rDisc x : ℝ) : ℂ) - (rDisc x : ℂ) * (cPhase (dyadicFreq ℓ * Real.log (1 + u)) - 1)‖
      ≤ ‖((1 - rDisc x : ℝ) : ℂ)‖ + ‖(rDisc x : ℂ) * (cPhase (dyadicFreq ℓ * Real.log (1 + u)) - 1)‖ := norm_sub_le _ _
    _ = (1 - rDisc x) + rDisc x * ‖cPhase (dyadicFreq ℓ * Real.log (1 + u)) - 1‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(rDisc_bounds_45a x).2]),
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rDisc_bounds_45a x).1]
    _ ≤ u + 1 * (|dyadicFreq ℓ| * u) := add_le_add hr_sub (mul_le_mul (rDisc_bounds_45a x).2 hph (norm_nonneg _) zero_le_one)
    _ = (1 + |dyadicFreq ℓ|) / (3 * (x : ℝ)) := by dsimp [u]; ring

private lemma sparse_attenuation_identity_45a (ℓ : ℤ) {x : ℕ} (hx : x % 2 = 1) :
    omegaPhase ℓ * (sparseRDisc x : ℂ) * dyadicPhase ℓ (sparseMap x : ℝ) =
      dyadicPhase ℓ (x : ℝ) * (1 - sparseTwistedLoss ℓ x) ∧
    (x ∉ sparseRay → sparseTwistedLoss ℓ x = twistedLoss ℓ x) ∧
    ‖sparseTwistedLoss ℓ x‖ ≤ (47 + 47 * |dyadicFreq ℓ|) / (x : ℝ) := by
  have hsp := sparseMap_global_spec_45a.2 x hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hmap_pos : (0 : ℝ) < (sparseMap x : ℝ) := by exact_mod_cast (show 0 < sparseMap x by have := hsp.2.2.2.2.2; omega)
  have hstep : (2 : ℝ) ^ sparseVal x * (sparseMap x : ℝ) = 3 * (x : ℝ) + (sparseDefect x : ℝ) := by
    exact_mod_cast hsp.1
  have hfac : 3 * (x : ℝ) + (sparseDefect x : ℝ) = 3 * (x : ℝ) * (1 + (sparseDefect x : ℝ) / (3 * (x : ℝ))) := by
    field_simp [hx_pos.ne']
  have h1u_pos : 0 < 1 + (sparseDefect x : ℝ) / (3 * (x : ℝ)) := by positivity
  have hatt : omegaPhase ℓ * (sparseRDisc x : ℂ) * dyadicPhase ℓ (sparseMap x : ℝ) =
      dyadicPhase ℓ (x : ℝ) * (1 - sparseTwistedLoss ℓ x) := by
    have hinv := dyadic_phase_mul_two_pow_invariant ℓ (sparseVal x) hmap_pos
    rw [← hinv, hstep, hfac]
    unfold dyadicPhase omegaPhase sparseTwistedLoss cPhase
    rw [Real.log_mul (by positivity) h1u_pos.ne', Real.log_mul (by positivity) hx_pos.ne']
    have hsub : 1 - (1 - (sparseRDisc x : ℂ) * Complex.exp (Complex.I * ↑(dyadicFreq ℓ * Real.log (1 + ↑(sparseDefect x) / (3 * ↑x))))) =
        (sparseRDisc x : ℂ) * Complex.exp (Complex.I * ↑(dyadicFreq ℓ * Real.log (1 + ↑(sparseDefect x) / (3 * ↑x)))) := by ring
    rw [hsub]
    calc Complex.exp (Complex.I * ↑(-dyadicFreq ℓ * Real.log 3)) * ↑(sparseRDisc x) *
            Complex.exp (Complex.I * ↑(dyadicFreq ℓ * (Real.log 3 + Real.log ↑x + Real.log (1 + ↑(sparseDefect x) / (3 * ↑x)))))
        = ↑(sparseRDisc x) *
            (Complex.exp (Complex.I * ↑(-dyadicFreq ℓ * Real.log 3)) *
             Complex.exp (Complex.I * ↑(dyadicFreq ℓ * (Real.log 3 + Real.log ↑x + Real.log (1 + ↑(sparseDefect x) / (3 * ↑x)))))) := by ring
      _ = ↑(sparseRDisc x) *
            Complex.exp (Complex.I * ↑(dyadicFreq ℓ * Real.log ↑x) +
              Complex.I * ↑(dyadicFreq ℓ * Real.log (1 + ↑(sparseDefect x) / (3 * ↑x)))) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
      _ = _ := by rw [Complex.exp_add]; ring
  have hoff : x ∉ sparseRay → sparseTwistedLoss ℓ x = twistedLoss ℓ x := fun hnot => by
    unfold sparseTwistedLoss twistedLoss
    rw [(sparseRDisc_bounds_45a hx).2.2.1 hnot, (sparseMap_off_ray_45a hnot).2.2]
    unfold rDisc; push_cast; norm_num
  have hnorm : ‖sparseTwistedLoss ℓ x‖ ≤ (47 + 47 * |dyadicFreq ℓ|) / (x : ℝ) := by
    have hd47 : (sparseDefect x : ℝ) ≤ 47 := by exact_mod_cast hsp.2.2.2.1
    have hbd := sparseRDisc_bounds_45a hx
    set u : ℝ := (sparseDefect x : ℝ) / (3 * (x : ℝ))
    have hu_nn : 0 ≤ u := by positivity
    have hlog_le : 0 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u :=
      ⟨Real.log_nonneg (by linarith), (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩
    have hphase_sub : ‖cPhase (dyadicFreq ℓ * Real.log (1 + u)) - 1‖ ≤ |dyadicFreq ℓ| * u :=
      (norm_cPhase_sub_one_le_45a _).trans (by
        rw [abs_mul, abs_of_nonneg hlog_le.1]
        exact mul_le_mul_of_nonneg_left hlog_le.2 (abs_nonneg _))
    have h1sub_r : 1 - sparseRDisc x ≤ (sparseDefect x : ℝ) / (3 * (x : ℝ)) := by
      unfold sparseRDisc
      have hden : 0 < 3 * (x : ℝ) + (sparseDefect x : ℝ) := by positivity
      rw [show 1 - 3 * (x : ℝ) / (3 * (x : ℝ) + (sparseDefect x : ℝ)) =
            (sparseDefect x : ℝ) / (3 * (x : ℝ) + (sparseDefect x : ℝ)) by field_simp [hden.ne']; ring]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
    have hsplit : sparseTwistedLoss ℓ x = ((1 - sparseRDisc x : ℝ) : ℂ) -
        (sparseRDisc x : ℂ) * (cPhase (dyadicFreq ℓ * Real.log (1 + u)) - 1) := by
      unfold sparseTwistedLoss; push_cast; ring
    rw [hsplit]
    calc ‖((1 - sparseRDisc x : ℝ) : ℂ) - (sparseRDisc x : ℂ) * (cPhase (dyadicFreq ℓ * Real.log (1 + u)) - 1)‖
        ≤ ‖((1 - sparseRDisc x : ℝ) : ℂ)‖ + ‖(sparseRDisc x : ℂ) * (cPhase (dyadicFreq ℓ * Real.log (1 + u)) - 1)‖ := norm_sub_le _ _
      _ = (1 - sparseRDisc x) + sparseRDisc x * ‖cPhase (dyadicFreq ℓ * Real.log (1 + u)) - 1‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hbd.2.1]),
              norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbd.1]
      _ ≤ u + 1 * (|dyadicFreq ℓ| * u) := add_le_add h1sub_r (mul_le_mul hbd.2.1.le hphase_sub (norm_nonneg _) zero_le_one)
      _ = (1 + |dyadicFreq ℓ|) * ((sparseDefect x : ℝ) / (3 * (x : ℝ))) := by dsimp [u]; ring
      _ ≤ (1 + |dyadicFreq ℓ|) * (47 / (x : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) hx_pos]; nlinarith
      _ = (47 + 47 * |dyadicFreq ℓ|) / (x : ℝ) := by ring
  exact ⟨hatt, hoff, hnorm⟩

/-- Exact perturbation identity for any `f` with `∑_j |f(r_j)| < ∞`:
`∑_{x odd} f(x) x^{i τ_ℓ} (λ_ℓ^*(x) - λ_ℓ(x)) = -ω_ℓ ∑_{y odd} ((R_shift - A_R) f)(y) y^{i τ_ℓ}`! -/
private lemma sparse_loss_diff_eq_neg_omega_push_45a (ℓ : ℤ) {f : ℕ → ℝ}
    (hf : Summable fun j : ℕ => |f (test28Ray j)|) :
    Summable (fun x : ℕ => if x % 2 = 1 then (f x : ℂ) * dyadicPhase ℓ (x : ℝ) * (sparseTwistedLoss ℓ x - twistedLoss ℓ x) else 0) ∧
    Summable (fun y : ℕ => if y % 2 = 1 then ((rayShiftPush f y - rayOutPush f y : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ) else 0) ∧
    (∑' x : ℕ, if x % 2 = 1 then (f x : ℂ) * dyadicPhase ℓ (x : ℝ) * (sparseTwistedLoss ℓ x - twistedLoss ℓ x) else 0) =
      -omegaPhase ℓ * ∑' y : ℕ, if y % 2 = 1 then ((rayShiftPush f y - rayOutPush f y : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ) else 0 := by
  have hsh := rayShiftPush_l1_le_45a hf
  have hout := rayOutPush_l1_le_45a hf
  have hsh_C : Summable (fun y : ℕ => if y % 2 = 1 then (rayShiftPush f y : ℂ) * dyadicPhase ℓ (y : ℝ) else 0) :=
    Summable.of_norm (hsh.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun y => by
      split_ifs <;> [simp [dyadicPhase_norm]; simp])
  have hout_C : Summable (fun y : ℕ => if y % 2 = 1 then (rayOutPush f y : ℂ) * dyadicPhase ℓ (y : ℝ) else 0) :=
    Summable.of_norm (hout.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun y => by
      split_ifs <;> [simp [dyadicPhase_norm]; simp])
  have hdiff_C : Summable (fun y : ℕ => if y % 2 = 1 then ((rayShiftPush f y - rayOutPush f y : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ) else 0) :=
    (hsh_C.sub hout_C).congr fun y => by split_ifs <;> push_cast <;> ring
  -- Evaluate `∑_{y odd} (rayShiftPush f y) * y^{i τ_ℓ}` and `∑_{y odd} (rayOutPush f y) * y^{i τ_ℓ}`!
  have hsum_sh : (∑' y : ℕ, if y % 2 = 1 then (rayShiftPush f y : ℂ) * dyadicPhase ℓ (y : ℝ) else 0) =
      ∑' j : ℕ, (f (test28Ray j) : ℂ) * (sparseRDisc (test28Ray j) : ℂ) * dyadicPhase ℓ (test28Ray (j + 1) : ℝ) := by
    have hinj : Function.Injective (fun j : ℕ => test28Ray (j + 1)) := fun _ _ h => by
      have := test28Ray_inj_45a h; omega
    have hsupp : Function.support (fun y : ℕ => if y % 2 = 1 then (rayShiftPush f y : ℂ) * dyadicPhase ℓ (y : ℝ) else 0) ⊆
        Set.range (fun j : ℕ => test28Ray (j + 1)) := by
      intro y hy
      by_contra hnot
      apply hy
      dsimp only
      rw [rayShiftPush_eval_45a]
      split_ifs with h1 h2
      · exfalso; rcases h2 with ⟨j, rfl⟩; exact hnot ⟨j, rfl⟩
      · simp
      · rfl
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun j => ?_
    have hodd1 := (test28_ray_properties_and_non_repetition.2.2.1 (j + 1)).2.2.2.2.1
    have hex : ∃ i : ℕ, test28Ray (i + 1) = test28Ray (j + 1) := ⟨j, rfl⟩
    have hch : Classical.choose hex = j := by have := test28Ray_inj_45a (Classical.choose_spec hex); omega
    change (if test28Ray (j + 1) % 2 = 1 then (rayShiftPush f (test28Ray (j + 1)) : ℂ) * dyadicPhase ℓ (test28Ray (j + 1) : ℝ) else 0) = _
    rw [rayShiftPush_eval_45a]
    simp only [hodd1, hex, hch, ↓reduceIte, ↓reduceDIte]
    push_cast; ring
  have hsum_out : (∑' y : ℕ, if y % 2 = 1 then (rayOutPush f y : ℂ) * dyadicPhase ℓ (y : ℝ) else 0) =
      ∑' j : ℕ, (f (test28Ray j) : ℂ) * (rDisc (test28Ray j) : ℂ) * dyadicPhase ℓ (syr (test28Ray j) : ℝ) := by
    let G : ℕ × ℕ → ℂ := fun p =>
      if syr (test28Ray p.2) = p.1 then
        (rDisc (test28Ray p.2) * f (test28Ray p.2) : ℂ) * dyadicPhase ℓ (p.1 : ℝ)
      else 0
    have hcol : ∀ j : ℕ, HasSum (fun y : ℕ => G (y, j))
        ((rDisc (test28Ray j) * f (test28Ray j) : ℂ) * dyadicPhase ℓ (syr (test28Ray j) : ℝ)) ∧
        HasSum (fun y : ℕ => ‖G (y, j)‖) |rDisc (test28Ray j) * f (test28Ray j)| := fun j => by
      refine ⟨(hasSum_ite_eq (syr (test28Ray j)) _).congr_fun fun y => by
          dsimp [G]
          by_cases h : y = syr (test28Ray j)
          · subst h; simp
          · simp [h, eq_comm],
        (hasSum_ite_eq (syr (test28Ray j)) _).congr_fun fun y => by
          dsimp [G]; by_cases h : y = syr (test28Ray j)
          · subst h; simp [dyadicPhase_norm, Complex.norm_real]
          · simp [h, eq_comm]⟩
    have hcomp_abs : Summable (fun j : ℕ => |rDisc (test28Ray j) * f (test28Ray j)|) :=
      hf.of_nonneg_of_le (fun _ => abs_nonneg _) fun j => by
        rw [abs_mul, abs_of_nonneg (rDisc_bounds_45a _).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (rDisc_bounds_45a _).2
    have hswap_abs : Summable (fun p : ℕ × ℕ => ‖G (p.2, p.1)‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun j => (hcol j).2.summable, hcomp_abs.congr fun j => ((hcol j).2.tsum_eq).symm⟩
    have hprod_abs : Summable (fun p : ℕ × ℕ => ‖G p‖) :=
      ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p => ‖G p‖)).mp hswap_abs
    have hprod : Summable G := Summable.of_norm hprod_abs
    have hswap : Summable (fun p : ℕ × ℕ => G (p.2, p.1)) := Summable.of_norm hswap_abs
    have hrow_y : ∀ y : ℕ, (∑' j : ℕ, G (y, j)) = if y % 2 = 1 then (rayOutPush f y : ℂ) * dyadicPhase ℓ (y : ℝ) else 0 := by
      intro y
      by_cases hy : y % 2 = 1
      · simp only [hy, ↓reduceIte]
        have hray_j : rayOutPush f y = ∑' j : ℕ, if syr (test28Ray j) = y then rDisc (test28Ray j) * f (test28Ray j) else 0 := by
          unfold rayOutPush
          rw [← test28Ray_inj_45a.tsum_eq (f := fun x => if x % 2 = 1 ∧ x ∈ sparseRay ∧ syr x = y then rDisc x * f x else 0)]
          · refine tsum_congr fun j => by
              have hodd := (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
              have hmem : test28Ray j ∈ sparseRay := ⟨j, rfl⟩
              simp [hodd, hmem]
          · intro x hx; rw [Function.mem_support] at hx; by_contra hnot; apply hx
            have hnot' : x ∉ sparseRay := fun ⟨j, hj⟩ => hnot ⟨j, hj⟩
            simp [hnot']
        rw [hray_j, Complex.ofReal_tsum, ← tsum_mul_right]
        refine tsum_congr fun j => by dsimp [G]; split_ifs <;> simp
      · simp only [hy, ↓reduceIte]
        exact (hasSum_zero.congr_fun fun j => by
          dsimp [G]; split_ifs with h
          · exfalso; have := (syr_spec_45a (test28Ray j)).2; rw [h] at this; exact hy this
          · rfl).tsum_eq
    calc (∑' y : ℕ, if y % 2 = 1 then (rayOutPush f y : ℂ) * dyadicPhase ℓ (y : ℝ) else 0)
        = ∑' y : ℕ, ∑' j : ℕ, G (y, j) := tsum_congr fun y => (hrow_y y).symm
      _ = ∑' p : ℕ × ℕ, G p := (hprod.tsum_prod' (fun y => hprod.comp_injective (Prod.mk_right_injective y))).symm
      _ = ∑' p : ℕ × ℕ, G (p.2, p.1) := ((Equiv.prodComm ℕ ℕ).tsum_eq G).symm
      _ = ∑' j : ℕ, ∑' y : ℕ, G (y, j) := hswap.tsum_prod' (fun j => (hcol j).1.summable)
      _ = ∑' j : ℕ, (f (test28Ray j) : ℂ) * (rDisc (test28Ray j) : ℂ) * dyadicPhase ℓ (syr (test28Ray j) : ℝ) :=
          tsum_congr fun j => by rw [(hcol j).1.tsum_eq]; ring
  -- Combine on `R` using `sparse_attenuation_identity_45a` and `twisted_attenuation_factor_identity`!
  have hj_att : ∀ j : ℕ,
      (f (test28Ray j) : ℂ) * dyadicPhase ℓ (test28Ray j : ℝ) *
        (sparseTwistedLoss ℓ (test28Ray j) - twistedLoss ℓ (test28Ray j)) =
      -omegaPhase ℓ *
        ((f (test28Ray j) : ℂ) * (sparseRDisc (test28Ray j) : ℂ) * dyadicPhase ℓ (test28Ray (j + 1) : ℝ) -
         (f (test28Ray j) : ℂ) * (rDisc (test28Ray j) : ℂ) * dyadicPhase ℓ (syr (test28Ray j) : ℝ)) := by
    intro j
    have hodd := (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
    have h1 := (sparse_attenuation_identity_45a ℓ hodd).1
    rw [(sparseMap_on_ray_45a j).1] at h1
    have h2 := twisted_attenuation_factor_identity.1 ℓ hodd
    have hr : ((3 * (test28Ray j : ℝ) / (3 * (test28Ray j : ℝ) + 1) : ℝ) : ℂ) = (rDisc (test28Ray j) : ℂ) := rfl
    rw [hr] at h2
    linear_combination (f (test28Ray j) : ℂ) * (h1 - h2)
  have hs_j1 : Summable (fun j : ℕ => (f (test28Ray j) : ℂ) * (sparseRDisc (test28Ray j) : ℂ) * dyadicPhase ℓ (test28Ray (j + 1) : ℝ)) :=
    Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
      have hbd := sparseRDisc_bounds_45a (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
      rw [norm_mul, norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hbd.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hbd.2.1.le)
  have hs_j2 : Summable (fun j : ℕ => (f (test28Ray j) : ℂ) * (rDisc (test28Ray j) : ℂ) * dyadicPhase ℓ (syr (test28Ray j) : ℝ)) :=
    Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
      rw [norm_mul, norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rDisc_bounds_45a _).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (rDisc_bounds_45a _).2)
  have hsupp_x : Function.support (fun x : ℕ => if x % 2 = 1 then
      (f x : ℂ) * dyadicPhase ℓ (x : ℝ) * (sparseTwistedLoss ℓ x - twistedLoss ℓ x) else 0) ⊆ Set.range test28Ray := by
    intro x hx
    by_contra hnot
    apply hx
    have hnot' : x ∉ sparseRay := fun ⟨j, hj⟩ => hnot ⟨j, hj⟩
    by_cases hodd : x % 2 = 1
    · simp [hodd, (sparse_attenuation_identity_45a ℓ hodd).2.1 hnot']
    · simp [hodd]
  have hs_j_lhs : Summable (fun j : ℕ =>
      (f (test28Ray j) : ℂ) * dyadicPhase ℓ (test28Ray j : ℝ) *
        (sparseTwistedLoss ℓ (test28Ray j) - twistedLoss ℓ (test28Ray j))) :=
    ((hs_j1.sub hs_j2).mul_left (-omegaPhase ℓ)).congr fun j => (hj_att j).symm
  have hs_lhs : Summable (fun x : ℕ => if x % 2 = 1 then
      (f x : ℂ) * dyadicPhase ℓ (x : ℝ) * (sparseTwistedLoss ℓ x - twistedLoss ℓ x) else 0) :=
    (test28Ray_inj_45a.summable_iff (fun x hx => by
      by_contra hne; exact hx (hsupp_x hne))).mp (hs_j_lhs.congr fun j => by
        have hodd := (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
        change _ = if test28Ray j % 2 = 1 then _ else 0; simp [hodd])
  refine ⟨hs_lhs, hdiff_C, ?_⟩
  rw [← test28Ray_inj_45a.tsum_eq hsupp_x]
  have heq_lhs : (∑' j : ℕ, if test28Ray j % 2 = 1 then
      (f (test28Ray j) : ℂ) * dyadicPhase ℓ (test28Ray j : ℝ) * (sparseTwistedLoss ℓ (test28Ray j) - twistedLoss ℓ (test28Ray j)) else 0) =
      -omegaPhase ℓ * ((∑' j : ℕ, (f (test28Ray j) : ℂ) * (sparseRDisc (test28Ray j) : ℂ) * dyadicPhase ℓ (test28Ray (j + 1) : ℝ)) -
        (∑' j : ℕ, (f (test28Ray j) : ℂ) * (rDisc (test28Ray j) : ℂ) * dyadicPhase ℓ (syr (test28Ray j) : ℝ))) := by
    rw [← hs_j1.tsum_sub hs_j2, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have hodd := (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
    simp only [hodd, ↓reduceIte]
    exact hj_att j
  change (∑' j : ℕ, if test28Ray j % 2 = 1 then
      (f (test28Ray j) : ℂ) * dyadicPhase ℓ (test28Ray j : ℝ) * (sparseTwistedLoss ℓ (test28Ray j) - twistedLoss ℓ (test28Ray j)) else 0) = _
  rw [heq_lhs, ← hsum_sh, ← hsum_out, ← hsh_C.tsum_sub hout_C]
  congr 1
  refine tsum_congr fun y => by split_ifs <;> push_cast <;> ring

/-- **Exact cutoff shift (`sparseCutoffConst_shift_and_zero_45a`):**
`C_*(ℓ) - C_3(ℓ) = (1 - ω_ℓ) ⟨q_0^*, P_ℓ⟩` for EVERY `ℓ : ℤ`, and `C_*(0) = (1/2) log(4/3)`! -/
private lemma sparseCutoffConst_shift_and_zero_45a (ℓ : ℤ) :
    sparseCutoffConst ℓ - twistedCutoffConst ℓ = (1 - omegaPhase ℓ) * sparseQ0Mellin ℓ ∧
    sparseCutoffConst 0 = (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ) := by
  have hshift := sparse_loss_diff_eq_neg_omega_push_45a ℓ killed_and_sparse_sources_l1_45a.1
  -- Summability of `∑_{x odd} (1 / x) * x^{i τ_ℓ} * twistedLoss ℓ x` (via `1 / x^2`)!
  have hs_col : Summable (fun x : ℕ => if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0) := by
    have hinv2 : Summable (fun x : ℕ => ((47 + 47 * |dyadicFreq ℓ|) : ℝ) * (1 / ((x : ℝ) ^ 2))) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _
    refine Summable.of_norm (hinv2.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_)
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte, norm_mul, norm_div, norm_one, Complex.norm_natCast, dyadicPhase_norm, mul_one]
      have hloss : ‖twistedLoss ℓ x‖ ≤ (47 + 47 * |dyadicFreq ℓ|) / (x : ℝ) := by
        have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
        refine (norm_twistedLoss_le_45a ℓ hx).trans ?_
        rw [div_le_div_iff₀ (by positivity) hx_pos]; nlinarith [abs_nonneg (dyadicFreq ℓ)]
      calc 1 / (x : ℝ) * ‖twistedLoss ℓ x‖
          ≤ 1 / (x : ℝ) * ((47 + 47 * |dyadicFreq ℓ|) / (x : ℝ)) := mul_le_mul_of_nonneg_left hloss (by positivity)
        _ = (47 + 47 * |dyadicFreq ℓ|) * (1 / (x : ℝ) ^ 2) := by ring
    · simp [hx]; positivity
  have hs_diff : Summable (fun x : ℕ => if x % 2 = 1 then
      (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * (sparseTwistedLoss ℓ x - twistedLoss ℓ x) else 0) :=
    hshift.1.congr fun x => by
      by_cases hx : x % 2 = 1
      · unfold syrRecip; simp [hx, syrDensity_zero]
      · simp [hx]
  have hs_sp : Summable (fun x : ℕ => if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x else 0) :=
    (hs_col.add hs_diff).congr fun x => by split_ifs <;> ring
  have hts_diff : (∑' x : ℕ, if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x else 0) -
      (∑' x : ℕ, if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0) =
      -omegaPhase ℓ * sparseQ0Mellin ℓ := by
    rw [← hs_sp.tsum_sub hs_col]
    calc (∑' x : ℕ, ((if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x else 0) -
            (if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0)))
        = ∑' x : ℕ, if x % 2 = 1 then (syrRecip 0 x : ℂ) * dyadicPhase ℓ (x : ℝ) * (sparseTwistedLoss ℓ x - twistedLoss ℓ x) else 0 :=
          tsum_congr fun x => by
            by_cases hx : x % 2 = 1
            · unfold syrRecip; simp [hx, syrDensity_zero]; ring
            · simp [hx]
      _ = -omegaPhase ℓ * sparseQ0Mellin ℓ := hshift.2.2
  have hmain : sparseCutoffConst ℓ - twistedCutoffConst ℓ = (1 - omegaPhase ℓ) * sparseQ0Mellin ℓ := by
    unfold sparseCutoffConst twistedCutoffConst
    linear_combination hts_diff
  refine ⟨hmain, ?_⟩
  have h0_eq : sparseCutoffConst 0 - twistedCutoffConst 0 = 0 := by
    have h := (sparse_loss_diff_eq_neg_omega_push_45a 0 killed_and_sparse_sources_l1_45a.1).2.2
    -- Even simpler: re-derive at `0` from `hmain`? We need `hmain` for `ℓ = 0`, so just evaluate directly:
    have h0_shift : sparseCutoffConst 0 - twistedCutoffConst 0 = (1 - omegaPhase 0) * sparseQ0Mellin 0 := by
      have hsh0 := sparse_loss_diff_eq_neg_omega_push_45a 0 killed_and_sparse_sources_l1_45a.1
      have hs0_col : Summable (fun x : ℕ => if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase 0 (x : ℝ) * twistedLoss 0 x else 0) := by
        have hinv2 : Summable (fun x : ℕ => (1 : ℝ) / ((x : ℝ) ^ 2)) := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
        refine Summable.of_norm (hinv2.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_)
        by_cases hx : x % 2 = 1
        · simp only [hx, ↓reduceIte, dyadicPhase_zero, mul_one, twisted_attenuation_factor_identity.2.2.2.1 x,
            norm_mul, norm_div, norm_one, Complex.norm_natCast]
          have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          calc 1 / (x : ℝ) * (1 / (3 * (x : ℝ) + 1)) ≤ 1 / (x : ℝ) * (1 / (x : ℝ)) :=
                mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hxpos (by linarith)) (by positivity)
            _ = 1 / (x : ℝ) ^ 2 := by ring
        · simp [hx]
      have hs0_diff : Summable (fun x : ℕ => if x % 2 = 1 then
          (1 / (x : ℂ)) * dyadicPhase 0 (x : ℝ) * (sparseTwistedLoss 0 x - twistedLoss 0 x) else 0) :=
        hsh0.1.congr fun x => by
          by_cases hx : x % 2 = 1
          · unfold syrRecip; simp [hx, syrDensity_zero]
          · simp [hx]
      have hs0_sp : Summable (fun x : ℕ => if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase 0 (x : ℝ) * sparseTwistedLoss 0 x else 0) :=
        (hs0_col.add hs0_diff).congr fun x => by split_ifs <;> ring
      unfold sparseCutoffConst twistedCutoffConst
      have hts0 : (∑' x : ℕ, if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase 0 (x : ℝ) * sparseTwistedLoss 0 x else 0) -
          (∑' x : ℕ, if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase 0 (x : ℝ) * twistedLoss 0 x else 0) =
          -omegaPhase 0 * sparseQ0Mellin 0 := by
        rw [← hs0_sp.tsum_sub hs0_col]
        calc _ = ∑' x : ℕ, if x % 2 = 1 then (syrRecip 0 x : ℂ) * dyadicPhase 0 (x : ℝ) * (sparseTwistedLoss 0 x - twistedLoss 0 x) else 0 :=
              tsum_congr fun x => by
                by_cases hx : x % 2 = 1
                · unfold syrRecip; simp [hx, syrDensity_zero]; ring
                · simp [hx]
          _ = -omegaPhase 0 * sparseQ0Mellin 0 := hsh0.2.2
      linear_combination hts0
    rw [h0_shift, omegaPhase_zero, sub_self, zero_mul]
  rw [← twisted_mellin_telescoping_and_conservation_law.2.2.1.1]
  linear_combination h0_eq

/-- Exact 3-fate orbit telescoping for EVERY odd `z : ℕ` and EVERY `ℓ : ℤ`:
`∑'_{k : ℕ} ω_ℓ^k r_*(z, k) (U_*^k z)^{i τ_ℓ} λ_ℓ^*(U_*^k z) = z^{i τ_ℓ} - sparseSourceLimit ℓ z`,
with uniform absolute bound `≤ 50 * (47 + 47 * |dyadicFreq ℓ|)`. -/
private lemma sparse_orbit_loss_telescope_45a (ℓ : ℤ) {z : ℕ} (hz : z % 2 = 1) :
    Summable (fun k : ℕ => ‖(omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) *
      dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z)‖) ∧
    (∑' k : ℕ, ‖(omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) *
      dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z)‖) ≤
      50 * (47 + 47 * |dyadicFreq ℓ|) ∧
    (∑' k : ℕ, (omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) *
      dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z)) =
      dyadicPhase ℓ (z : ℝ) - sparseSourceLimit ℓ z ∧
    ‖sparseSourceLimit ℓ z‖ ≤ 1 := by
  set Cℓ : ℝ := 47 + 47 * |dyadicFreq ℓ|
  have hCℓ_nn : 0 ≤ Cℓ := by positivity
  -- Step 1: Uniform `≤ 50 * Cℓ` absolute bound via telescoping `1 - sparseRDisc`!
  have htel_real : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, sparseRDiscProd z k * (1 - sparseRDisc (sparseIter k z))) =
        1 - sparseRDiscProd z K := by
    intro K
    have hdiff : ∀ k : ℕ, sparseRDiscProd z k * (1 - sparseRDisc (sparseIter k z)) =
        sparseRDiscProd z k - sparseRDiscProd z (k + 1) := fun k => by
      unfold sparseRDiscProd; rw [Finset.prod_range_succ]; ring
    simp_rw [hdiff]
    have h := Finset.sum_range_sub' (fun k => sparseRDiscProd z k) K
    simpa [sparseRDiscProd] using h
  have hpt_bd : ∀ k : ℕ,
      ‖(omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) *
        dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z)‖ ≤
      (50 * Cℓ) * (sparseRDiscProd z k * (1 - sparseRDisc (sparseIter k z))) := by
    intro k
    have hk_odd := sparseIter_odd_45a hz k
    have hrp_pos := (sparseRDiscProd_bounds_45a hz k).1
    have hloss := (sparse_attenuation_identity_45a ℓ hk_odd).2.2
    have h50 := (sparseRDisc_bounds_45a hk_odd).2.2.2
    rw [norm_mul, norm_mul, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul,
      dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrp_pos]
    calc sparseRDiscProd z k * ‖sparseTwistedLoss ℓ (sparseIter k z)‖
        ≤ sparseRDiscProd z k * (Cℓ / (sparseIter k z : ℝ)) := mul_le_mul_of_nonneg_left hloss hrp_pos.le
      _ = Cℓ * sparseRDiscProd z k * (1 / (sparseIter k z : ℝ)) := by ring
      _ ≤ Cℓ * sparseRDiscProd z k * (50 * (1 - sparseRDisc (sparseIter k z))) :=
          mul_le_mul_of_nonneg_left h50 (by positivity)
      _ = (50 * Cℓ) * (sparseRDiscProd z k * (1 - sparseRDisc (sparseIter k z))) := by ring
  have hfin_bd : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, ‖(omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) *
        dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z)‖) ≤ 50 * Cℓ := by
    intro K
    calc (∑ k ∈ Finset.range K, ‖(omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) *
            dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z)‖)
        ≤ ∑ k ∈ Finset.range K, (50 * Cℓ) * (sparseRDiscProd z k * (1 - sparseRDisc (sparseIter k z))) :=
          Finset.sum_le_sum fun k _ => hpt_bd k
      _ = (50 * Cℓ) * (1 - sparseRDiscProd z K) := by rw [← Finset.mul_sum, htel_real K]
      _ ≤ (50 * Cℓ) * 1 := mul_le_mul_of_nonneg_left (by linarith [(sparseRDiscProd_bounds_45a hz K).1]) (by positivity)
      _ = 50 * Cℓ := mul_one _
  have habs_summ : Summable (fun k : ℕ => ‖(omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) *
      dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z)‖) :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hfin_bd
  have habs_le : (∑' k : ℕ, ‖(omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) *
      dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z)‖) ≤ 50 * Cℓ :=
    habs_summ.tsum_le_of_sum_range_le hfin_bd
  -- Step 2: Exact finite telescoping `∑_{k < K} ... = z^{i τ_ℓ} - ω_ℓ^K r_*(z, K) (U_*^K z)^{i τ_ℓ}`!
  have htel_C : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, (omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) *
        dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z)) =
      dyadicPhase ℓ (z : ℝ) -
        (omegaPhase ℓ) ^ K * (sparseRDiscProd z K : ℂ) * dyadicPhase ℓ (sparseIter K z : ℝ) := by
    intro K
    have hstep_k : ∀ k : ℕ,
        (omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) *
          dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z) =
        (omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) * dyadicPhase ℓ (sparseIter k z : ℝ) -
        (omegaPhase ℓ) ^ (k + 1) * (sparseRDiscProd z (k + 1) : ℂ) * dyadicPhase ℓ (sparseIter (k + 1) z : ℝ) := by
      intro k
      have hatt := (sparse_attenuation_identity_45a ℓ (sparseIter_odd_45a hz k)).1
      have hrp : sparseRDiscProd z (k + 1) = sparseRDiscProd z k * sparseRDisc (sparseIter k z) := by
        unfold sparseRDiscProd; rw [Finset.prod_range_succ]
      have hiter : sparseIter (k + 1) z = sparseMap (sparseIter k z) := rfl
      rw [hrp, hiter, pow_succ]
      push_cast
      linear_combination (omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) * hatt
    simp_rw [hstep_k]
    have h := Finset.sum_range_sub' (fun k => (omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) * dyadicPhase ℓ (sparseIter k z : ℝ)) K
    simpa [sparseRDiscProd, sparseIter] using h
  -- Step 3: Evaluate `lim_{K → ∞} ω_ℓ^K r_*(z, K) (U_*^K z)^{i τ_ℓ} = sparseSourceLimit ℓ z` across the 3 fates!
  have hlim_K : Tendsto (fun K : ℕ => (omegaPhase ℓ) ^ K * (sparseRDiscProd z K : ℂ) * dyadicPhase ℓ (sparseIter K z : ℝ))
      atTop (nhds (sparseSourceLimit ℓ z)) ∧ ‖sparseSourceLimit ℓ z‖ ≤ 1 := by
    by_cases hhit : ∃ k : ℕ, syrOdd z k ∈ sparseRay
    · -- Fate 1: hits `R` for the first time at `k₀`, with `syrOdd z k₀ = test28Ray j`!
      set k₀ := Nat.find hhit
      have hk₀_mem : syrOdd z k₀ ∈ sparseRay := Nat.find_spec hhit
      set j := Classical.choose hk₀_mem
      have hj_eq : test28Ray j = syrOdd z k₀ := Classical.choose_spec hk₀_mem
      have hbefore : ∀ i : ℕ, i < k₀ → syrOdd z i ∉ sparseRay := fun i hi => Nat.find_min hhit hi
      have hagree : ∀ i : ℕ, i ≤ k₀ → sparseIter i z = syrOdd z i ∧ sparseRDiscProd z i = rDiscProd z i := by
        intro i hi
        induction i with
        | zero =>
          exact ⟨rfl, by simp [sparseRDiscProd, rDiscProd]⟩
        | succ i ih =>
          have ih' := ih (by omega)
          have hnot : syrOdd z i ∉ sparseRay := hbefore i (by omega)
          have hstep_it : sparseIter (i + 1) z = syrOdd z (i + 1) := by
            rw [syrOdd_succ_45a]
            change sparseMap (sparseIter i z) = syr (syrOdd z i)
            rw [ih'.1, (sparseMap_off_ray_45a hnot).1]
          have hstep_r : sparseRDiscProd z (i + 1) = rDiscProd z (i + 1) := by
            have h1 : sparseRDiscProd z (i + 1) = sparseRDiscProd z i * sparseRDisc (sparseIter i z) :=
              Finset.prod_range_succ _ i
            have h2 : rDiscProd z (i + 1) = rDiscProd z i * rDisc (syrOdd z i) :=
              Finset.prod_range_succ _ i
            rw [h1, h2, ih'.2, ih'.1, (sparseRDisc_bounds_45a (syrOdd_odd_45a hz i)).2.2.1 hnot]
          exact ⟨hstep_it, hstep_r⟩
      have hafter : ∀ t : ℕ,
          sparseIter (k₀ + t) z = test28Ray (j + t) ∧
          sparseRDiscProd z (k₀ + t) = rDiscProd z k₀ * ((test28Ray j : ℝ) / test28W j) / ((test28Ray (j + t) : ℝ) / test28W (j + t)) := by
        intro t
        induction t with
        | zero =>
          simp only [add_zero]
          have hW_pos : 0 < test28W j := by
            have h1 := (test28_ray_properties_and_non_repetition.2.1 j).1
            have h2 : (0 : ℝ) < (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp := by unfold test28N test28PExp; positivity
            linarith
          have hr_pos : (0 : ℝ) < (test28Ray j : ℝ) := by
            have := (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
            exact_mod_cast (show 0 < test28Ray j by omega)
          refine ⟨(hagree k₀ le_rfl).1.trans hj_eq.symm, ?_⟩
          rw [(hagree k₀ le_rfl).2, mul_div_cancel_right₀ _ (div_pos hr_pos hW_pos).ne']
        | succ t iht =>
          have hstep_it : sparseIter (k₀ + (t + 1)) z = test28Ray (j + (t + 1)) := by
            rw [← Nat.add_assoc]; change sparseMap (sparseIter (k₀ + t) z) = test28Ray (j + t + 1)
            rw [iht.1]; exact (sparseMap_on_ray_45a (j + t)).1
          have hstep_r : sparseRDiscProd z (k₀ + (t + 1)) =
              rDiscProd z k₀ * ((test28Ray j : ℝ) / test28W j) / ((test28Ray (j + (t + 1)) : ℝ) / test28W (j + (t + 1))) := by
            rw [← Nat.add_assoc]
            unfold sparseRDiscProd; rw [Finset.prod_range_succ]
            change sparseRDiscProd z (k₀ + t) * sparseRDisc (sparseIter (k₀ + t) z) = _
            rw [iht.1, iht.2]
            have hrel := (sparseRayFlux_pos_lower_bound_45a.2.2.1 (j + t)).2
            unfold sparseRayRInf at hrel
            have hQ_pos : 0 < test28RayQ := lt_trans (by unfold test28H test28B test28N; norm_num)
              test28_ray_properties_and_non_repetition.2.2.2.2.2.1
            have hrel' : sparseRDisc (test28Ray (j + t)) * ((test28Ray (j + t + 1) : ℝ) / test28W (j + t + 1)) =
                (test28Ray (j + t) : ℝ) / test28W (j + t) := by
              have hmul := congrArg (· * test28RayQ) hrel
              field_simp [hQ_pos.ne'] at hmul ⊢
              linarith
            have hpos_t : 0 < (test28Ray (j + t) : ℝ) / test28W (j + t) := by
              have h1 := (test28_ray_properties_and_non_repetition.2.2.1 (j + t)).2.2.2.2.1
              have hW := (test28_ray_properties_and_non_repetition.2.1 (j + t)).1
              have h2 : (0 : ℝ) < (1 + ((j + t : ℕ) : ℝ) / (test28N : ℝ)) ^ test28PExp := by unfold test28N test28PExp; positivity
              exact div_pos (by exact_mod_cast (show 0 < test28Ray (j + t) by omega)) (by linarith)
            have hpos_t1 : 0 < (test28Ray (j + t + 1) : ℝ) / test28W (j + t + 1) := by
              have h1 := (test28_ray_properties_and_non_repetition.2.2.1 (j + t + 1)).2.2.2.2.1
              have hW := (test28_ray_properties_and_non_repetition.2.1 (j + t + 1)).1
              have h2 : (0 : ℝ) < (1 + ((j + t + 1 : ℕ) : ℝ) / (test28N : ℝ)) ^ test28PExp := by unfold test28N test28PExp; positivity
              exact div_pos (by exact_mod_cast (show 0 < test28Ray (j + t + 1) by omega)) (by linarith)
            have hdisc_eq : sparseRDisc (test28Ray (j + t)) =
                ((test28Ray (j + t) : ℝ) / test28W (j + t)) / ((test28Ray (j + t + 1) : ℝ) / test28W (j + t + 1)) := by
              rw [eq_div_iff hpos_t1.ne']; exact hrel'
            have hrt_ne : (test28Ray (j + t) : ℝ) ≠ 0 := by
              have := (test28_ray_properties_and_non_repetition.2.2.1 (j + t)).2.2.2.2.1
              exact_mod_cast (show test28Ray (j + t) ≠ 0 by omega)
            have hWt_ne : test28W (j + t) ≠ 0 := by
              have hW := (test28_ray_properties_and_non_repetition.2.1 (j + t)).1
              have h2 : (0 : ℝ) < (1 + ((j + t : ℕ) : ℝ) / (test28N : ℝ)) ^ test28PExp := by unfold test28N test28PExp; positivity
              linarith
            rw [hdisc_eq, ← Nat.add_assoc]
            field_simp [hpos_t.ne', hpos_t1.ne', hrt_ne, hWt_ne]
          exact ⟨hstep_it, hstep_r⟩
      -- Exact phase simplification for `K = k₀ + t`:
      have hphase_after : ∀ t : ℕ,
          (omegaPhase ℓ) ^ (k₀ + t) * dyadicPhase ℓ (test28Ray (j + t) : ℝ) =
            (omegaPhase ℓ) ^ ((k₀ : ℤ) - (j : ℤ)) * dyadicPhase ℓ ((test28Ray (j + t) : ℝ) / test28W (j + t)) := by
        intro t
        have hr_pos : (0 : ℝ) < (test28Ray (j + t) : ℝ) := by
          have := (test28_ray_properties_and_non_repetition.2.2.1 (j + t)).2.2.2.2.1
          exact_mod_cast (show 0 < test28Ray (j + t) by omega)
        have hinv := dyadic_phase_mul_two_pow_invariant ℓ (test28P (j + t))
          (div_pos hr_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (j + t)))
        have hmul_eq : (test28Ray (j + t) : ℝ) / test28W (j + t) =
            (2 : ℝ) ^ test28P (j + t) * ((test28Ray (j + t) : ℝ) / (3 : ℝ) ^ (j + t)) := by
          unfold test28W; field_simp [(by positivity : (2 : ℝ) ^ test28P (j + t) ≠ 0), (by positivity : (3 : ℝ) ^ (j + t) ≠ 0)]
        rw [hmul_eq, hinv]
        unfold dyadicPhase omegaPhase cPhase
        rw [Real.log_div hr_pos.ne' (by positivity), Real.log_pow, ← Complex.exp_nat_mul, ← Complex.exp_int_mul,
          ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hQ_pos : 0 < test28RayQ := lt_trans (by unfold test28H test28B test28N; norm_num)
        test28_ray_properties_and_non_repetition.2.2.2.2.2.1
      have hq_tend : Tendsto (fun t : ℕ => (test28Ray (j + t) : ℝ) / test28W (j + t)) atTop (nhds test28RayQ) :=
        test28_ray_properties_and_non_repetition.2.2.2.2.1.comp ((tendsto_add_atTop_nat j).congr fun t => Nat.add_comm t j)
      have hr_tend : Tendsto (fun t : ℕ => ((rDiscProd z k₀ * ((test28Ray j : ℝ) / test28W j) /
            ((test28Ray (j + t) : ℝ) / test28W (j + t)) : ℝ) : ℂ))
          atTop (nhds (((rDiscProd z k₀ * sparseRayRInf j : ℝ) : ℂ))) := by
        have hreal : Tendsto (fun t : ℕ => rDiscProd z k₀ * ((test28Ray j : ℝ) / test28W j) /
            ((test28Ray (j + t) : ℝ) / test28W (j + t))) atTop (nhds (rDiscProd z k₀ * sparseRayRInf j)) := by
          have h1 := (tendsto_const_nhds (x := rDiscProd z k₀ * ((test28Ray j : ℝ) / test28W j))).div hq_tend hQ_pos.ne'
          rw [show rDiscProd z k₀ * sparseRayRInf j = rDiscProd z k₀ * ((test28Ray j : ℝ) / test28W j) / test28RayQ by
            unfold sparseRayRInf; ring]
          exact h1.congr fun t => rfl
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      have hdp_tend : Tendsto (fun t : ℕ => dyadicPhase ℓ ((test28Ray (j + t) : ℝ) / test28W (j + t)))
          atTop (nhds (dyadicPhase ℓ test28RayQ)) := by
        unfold dyadicPhase cPhase
        have hlog : Tendsto (fun t : ℕ => Real.log ((test28Ray (j + t) : ℝ) / test28W (j + t)))
            atTop (nhds (Real.log test28RayQ)) :=
          (Real.continuousAt_log hQ_pos.ne').tendsto.comp hq_tend
        have hmul : Tendsto (fun t : ℕ => Complex.I * ((dyadicFreq ℓ * Real.log ((test28Ray (j + t) : ℝ) / test28W (j + t)) : ℝ) : ℂ))
            atTop (nhds (Complex.I * ((dyadicFreq ℓ * Real.log test28RayQ : ℝ) : ℂ))) :=
          tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul hlog))
        exact Complex.continuous_exp.continuousAt.tendsto.comp hmul
      have hcomb : Tendsto (fun t : ℕ => (omegaPhase ℓ) ^ (k₀ + t) * (sparseRDiscProd z (k₀ + t) : ℂ) *
            dyadicPhase ℓ (sparseIter (k₀ + t) z : ℝ))
          atTop (nhds (sparseSourceLimit ℓ z)) := by
        have hprod := (hr_tend.mul (tendsto_const_nhds (x := (omegaPhase ℓ) ^ ((k₀ : ℤ) - (j : ℤ))))).mul hdp_tend
        have hlim_eq : ((rDiscProd z k₀ * sparseRayRInf j : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((k₀ : ℤ) - (j : ℤ)) *
            dyadicPhase ℓ test28RayQ = sparseSourceLimit ℓ z := by
          unfold sparseSourceLimit; simp only [hhit, ↓reduceDIte]; dsimp only [k₀, j]
        rw [hlim_eq] at hprod
        refine hprod.congr fun t => ?_
        rw [(hafter t).1, (hafter t).2]
        have hph := hphase_after t
        linear_combination (((rDiscProd z k₀ * ((test28Ray j : ℝ) / test28W j) /
            ((test28Ray (j + t) : ℝ) / test28W (j + t)) : ℝ) : ℂ)) * hph.symm
      have hshift_back : Tendsto (fun K : ℕ => (omegaPhase ℓ) ^ K * (sparseRDiscProd z K : ℂ) *
            dyadicPhase ℓ (sparseIter K z : ℝ)) atTop (nhds (sparseSourceLimit ℓ z)) :=
        (tendsto_add_atTop_iff_nat k₀).mp (hcomb.congr fun t => by rw [Nat.add_comm])
      have hnorm1 : ‖sparseSourceLimit ℓ z‖ ≤ 1 := by
        have hbdK : ∀ K : ℕ, ‖(omegaPhase ℓ) ^ K * (sparseRDiscProd z K : ℂ) * dyadicPhase ℓ (sparseIter K z : ℝ)‖ ≤ 1 := fun K => by
          rw [norm_mul, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul, dyadicPhase_norm, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sparseRDiscProd_bounds_45a hz K).1]
          exact (sparseRDiscProd_bounds_45a hz K).2
        exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hshift_back) (eventually_atTop.mpr ⟨0, fun K _ => hbdK K⟩)
      exact ⟨hshift_back, hnorm1⟩
    · -- Fates 2 & 3: orbit NEVER touches `R`, so `sparseIter K z = syrOdd z K` and `sparseRDiscProd z K = rDiscProd z K`!
      have hnever : ∀ k : ℕ, syrOdd z k ∉ sparseRay := fun k hk => hhit ⟨k, hk⟩
      have hagree : ∀ K : ℕ, sparseIter K z = syrOdd z K ∧ sparseRDiscProd z K = rDiscProd z K := by
        intro K
        induction K with
        | zero =>
          exact ⟨rfl, by simp [sparseRDiscProd, rDiscProd]⟩
        | succ K ih =>
          refine ⟨by rw [syrOdd_succ_45a]; change sparseMap (sparseIter K z) = syr (syrOdd z K); rw [ih.1, (sparseMap_off_ray_45a (hnever K)).1], ?_⟩
          have h1 : sparseRDiscProd z (K + 1) = sparseRDiscProd z K * sparseRDisc (sparseIter K z) :=
            Finset.prod_range_succ _ K
          have h2 : rDiscProd z (K + 1) = rDiscProd z K * rDisc (syrOdd z K) :=
            Finset.prod_range_succ _ K
          rw [h1, h2, ih.2, ih.1, (sparseRDisc_bounds_45a (syrOdd_odd_45a hz K)).2.2.1 (hnever K)]
      by_cases hdiv : IsDivergentOrbit z
      · -- Fate 2: divergent Collatz orbit avoiding `R`!
        have hQ_pos : 0 < bernsteinHeight z := by
          unfold bernsteinHeight
          have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
          have hR_pos := rDiscInf_pos_of_divergent hz hdiv
          positivity
        have hphase_K : ∀ K : ℕ,
            (omegaPhase ℓ) ^ K * dyadicPhase ℓ (syrOdd z K : ℝ) =
              dyadicPhase ℓ (bernsteinHeight z) * dyadicPhase ℓ (rDiscInf (syrOdd z K)) := by
          intro K
          have h1 := dyadicPhase_bernsteinHeight_iter_45a ℓ hz hdiv K
          have hoddK := syrOdd_odd_45a hz K
          have hdivK := (isDivergentOrbit_syrOdd_iff_45a hz K).mpr hdiv
          have hRK_pos : 0 < rDiscInf (syrOdd z K) := rDiscInf_pos_of_divergent hoddK hdivK
          have hQK_eq : bernsteinHeight (syrOdd z K) = (syrOdd z K : ℝ) / rDiscInf (syrOdd z K) := rfl
          have hmul : (syrOdd z K : ℝ) = bernsteinHeight (syrOdd z K) * rDiscInf (syrOdd z K) := by
            rw [hQK_eq, div_mul_cancel₀ _ hRK_pos.ne']
          have hQK_pos : 0 < bernsteinHeight (syrOdd z K) := div_pos (by exact_mod_cast (show 0 < syrOdd z K by omega)) hRK_pos
          have hdp_mul : dyadicPhase ℓ (syrOdd z K : ℝ) =
              dyadicPhase ℓ (bernsteinHeight (syrOdd z K)) * dyadicPhase ℓ (rDiscInf (syrOdd z K)) := by
            rw [hmul]; unfold dyadicPhase cPhase
            rw [Real.log_mul hQK_pos.ne' hRK_pos.ne', mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]
          rw [hdp_mul, ← mul_assoc, h1]
        have hR_tend : Tendsto (fun K : ℕ => rDiscProd z K) atTop (nhds (rDiscInf z)) := by
          have h1 := rDiscInf_tendsto_one_of_divergent hz hdiv
          have hR_pos : 0 < rDiscInf z := rDiscInf_pos_of_divergent hz hdiv
          have hinv := (tendsto_const_nhds (x := rDiscInf z)).div h1 one_ne_zero
          rw [div_one] at hinv
          refine hinv.congr fun K => ?_
          dsimp only [Pi.div_apply]
          have hRK_pos : 0 < rDiscInf (syrOdd z K) :=
            rDiscInf_pos_of_divergent (syrOdd_odd_45a hz K) ((isDivergentOrbit_syrOdd_iff_45a hz K).mpr hdiv)
          rw [rDiscInf_eq_rDiscProd_mul z K, mul_div_cancel_right₀ _ hRK_pos.ne']
        have hdp1_tend : Tendsto (fun K : ℕ => dyadicPhase ℓ (rDiscInf (syrOdd z K))) atTop (nhds 1) := by
          have h1 := rDiscInf_tendsto_one_of_divergent hz hdiv
          have hlog : Tendsto (fun K : ℕ => Real.log (rDiscInf (syrOdd z K))) atTop (nhds 0) := by
            have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
            rw [Real.log_one] at h; exact h
          unfold dyadicPhase cPhase
          have h := Complex.continuous_exp.continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := Complex.I)).mul
              (Complex.continuous_ofReal.continuousAt.tendsto.comp
                ((tendsto_const_nhds (x := dyadicFreq ℓ)).mul hlog)))
          rw [mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
          exact h
        have hcomb : Tendsto (fun K : ℕ => (omegaPhase ℓ) ^ K * (sparseRDiscProd z K : ℂ) * dyadicPhase ℓ (sparseIter K z : ℝ))
            atTop (nhds (sparseSourceLimit ℓ z)) := by
          have hprod := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hR_tend).mul
            (tendsto_const_nhds (x := dyadicPhase ℓ (bernsteinHeight z)))).mul hdp1_tend
          rw [mul_one] at hprod
          have hlim_eq : (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight z) = sparseSourceLimit ℓ z := by
            unfold sparseSourceLimit; simp only [hhit, hdiv, ↓reduceDIte, ↓reduceIte]
          rw [hlim_eq] at hprod
          refine hprod.congr fun K => ?_
          dsimp only [Function.comp_apply]
          rw [(hagree K).1, (hagree K).2]
          linear_combination (rDiscProd z K : ℂ) * (hphase_K K).symm
        have hnorm1 : ‖sparseSourceLimit ℓ z‖ ≤ 1 := by
          unfold sparseSourceLimit; simp only [hhit, hdiv, ↓reduceDIte, ↓reduceIte]
          rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (rDiscInf_nonneg z)]
          exact rDiscInf_le_one z
        exact ⟨hcomb, hnorm1⟩
      · -- Fate 3: non-divergent Collatz orbit avoiding `R`, so `rDiscProd z K → rDiscInf z = 0`!
        have hR0 : rDiscInf z = 0 := rDiscInf_eq_zero_of_not_divergent hz hdiv
        have hR_tend : Tendsto (fun K : ℕ => rDiscProd z K) atTop (nhds 0) := by
          have hanti : Antitone (fun K : ℕ => rDiscProd z K) := antitone_nat_of_succ_le fun K => by
            unfold rDiscProd; rw [Finset.prod_range_succ]
            exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => (rDisc_bounds_45a _).1) (rDisc_bounds_45a _).2
          have hinf := tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨K, hK⟩ => hK ▸ (rDiscProd_bounds_45a z K).1⟩
          change Tendsto (fun K : ℕ => rDiscProd z K) atTop (nhds (rDiscInf z)) at hinf
          rwa [hR0] at hinf
        have hcomb : Tendsto (fun K : ℕ => (omegaPhase ℓ) ^ K * (sparseRDiscProd z K : ℂ) * dyadicPhase ℓ (sparseIter K z : ℝ))
            atTop (nhds (sparseSourceLimit ℓ z)) := by
          have hlim_eq : sparseSourceLimit ℓ z = 0 := by unfold sparseSourceLimit; simp [hhit, hdiv]
          rw [hlim_eq, tendsto_zero_iff_norm_tendsto_zero]
          refine hR_tend.congr fun K => ?_
          rw [(hagree K).2, norm_mul, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul,
            dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (rDiscProd_bounds_45a z K).1]
        have hnorm1 : ‖sparseSourceLimit ℓ z‖ ≤ 1 := by
          unfold sparseSourceLimit; simp [hhit, hdiv]
        exact ⟨hcomb, hnorm1⟩
  have htsum_eq : (∑' k : ℕ, (omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) *
      dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z)) =
      dyadicPhase ℓ (z : ℝ) - sparseSourceLimit ℓ z := by
    have h1 := (Summable.of_norm habs_summ).hasSum.tendsto_sum_nat
    have h2 := (tendsto_const_nhds (x := dyadicPhase ℓ (z : ℝ))).sub hlim_K.1
    exact tendsto_nhds_unique h1 (h2.congr fun K => (htel_C K).symm)
  exact ⟨habs_summ, habs_le, htsum_eq, hlim_K.2⟩

/-- Explicit preimage formulas for `sparseDiscPushIter k f`, `killedDiscPushIter k f`, and `discPushIter k f` on odd-supported `f ∈ ℓ¹`. -/
private lemma pushIter_eq_tsum_45a {f : ℕ → ℝ} (hf : Summable fun x : ℕ => |f x|)
    (hodd_supp : ∀ x : ℕ, x % 2 ≠ 1 → f x = 0) (k : ℕ) :
    (∀ y : ℕ, sparseDiscPushIter k f y =
      ∑' z : ℕ, if z % 2 = 1 ∧ sparseIter k z = y then sparseRDiscProd z k * f z else 0) ∧
    (∀ y : ℕ, killedDiscPushIter k f y =
      ∑' z : ℕ, if z % 2 = 1 ∧ (∀ i < k, syrOdd z i ∉ sparseRay) ∧ syrOdd z k = y then rDiscProd z k * f z else 0) ∧
    (∀ y : ℕ, discPushIter k f y =
      ∑' z : ℕ, if z % 2 = 1 ∧ syrOdd z k = y then rDiscProd z k * f z else 0) := by
  -- Helper: generic pushforward iteration on `ℓ¹`!
  have hgen : ∀ (T : ℕ → ℕ) (w : ℕ → ℝ) (P : ℕ → Prop)
      (hT_odd : ∀ x, x % 2 = 1 → T x % 2 = 1)
      (hw : ∀ x, x % 2 = 1 → 0 ≤ w x ∧ w x ≤ 1)
      (Op : (ℕ → ℝ) → ℕ → ℝ)
      (hOp : ∀ g y, Op g y = ∑' x : ℕ, if x % 2 = 1 ∧ P x ∧ T x = y then w x * g x else 0)
      (OpIter : ℕ → (ℕ → ℝ) → ℕ → ℝ)
      (h0 : ∀ g y, OpIter 0 g y = g y)
      (hs : ∀ m g y, OpIter (m + 1) g y = Op (OpIter m g) y)
      (hodd_supp : ∀ x, x % 2 ≠ 1 → f x = 0),
      ∀ m y, OpIter m f y =
        ∑' z : ℕ, if z % 2 = 1 ∧ (∀ i < m, P (T^[i] z)) ∧ T^[m] z = y then
          (∏ i ∈ Finset.range m, w (T^[i] z)) * f z else 0 := by
    intro T w P hT_odd hw Op hOp OpIter h0 hs hodd_supp m
    have hT_iter_odd : ∀ i z, z % 2 = 1 → T^[i] z % 2 = 1 := fun i z hz => by
      induction i with | zero => exact hz | succ i ih => rw [Function.iterate_succ_apply']; exact hT_odd _ ih
    have hprod_bd : ∀ i z, z % 2 = 1 → 0 ≤ ∏ u ∈ Finset.range i, w (T^[u] z) ∧
        (∏ u ∈ Finset.range i, w (T^[u] z)) ≤ 1 := fun i z hz =>
      ⟨Finset.prod_nonneg fun u _ => (hw _ (hT_iter_odd u z hz)).1,
       finset_prod_le_one_45a _ (fun u _ => (hw _ (hT_iter_odd u z hz)).1) (fun u _ => (hw _ (hT_iter_odd u z hz)).2)⟩
    induction m with
    | zero =>
      intro y
      rw [h0]
      by_cases hy : y % 2 = 1
      · rw [tsum_eq_single y]
        · simp [hy]
        · intro z hz; simp [hz]
      · rw [hodd_supp y hy]
        exact (hasSum_zero.congr_fun fun z => by
          by_cases hzy : z = y
          · subst hzy; simp [hy]
          · simp [hzy]).tsum_eq.symm
    | succ m ih =>
      intro y
      rw [hs, hOp]
      simp_rw [ih]
      let F : ℕ × ℕ → ℝ := fun p =>
        if p.1 % 2 = 1 ∧ P p.1 ∧ T p.1 = y then
          w p.1 * (if p.2 % 2 = 1 ∧ (∀ i < m, P (T^[i] p.2)) ∧ T^[m] p.2 = p.1 then
            (∏ i ∈ Finset.range m, w (T^[i] p.2)) * f p.2 else 0)
        else 0
      have hcol : ∀ z : ℕ, HasSum (fun x : ℕ => F (x, z))
          (if z % 2 = 1 ∧ (∀ i < m + 1, P (T^[i] z)) ∧ T^[m + 1] z = y then
            (∏ i ∈ Finset.range (m + 1), w (T^[i] z)) * f z else 0) ∧
          HasSum (fun x : ℕ => |F (x, z)|)
            (if z % 2 = 1 ∧ (∀ i < m + 1, P (T^[i] z)) ∧ T^[m + 1] z = y then
              |(∏ i ∈ Finset.range (m + 1), w (T^[i] z)) * f z| else 0) := by
        intro z
        set x₀ := T^[m] z with hx₀_def
        have hstep_T : T x₀ = T^[m + 1] z := by rw [hx₀_def, Function.iterate_succ_apply']
        have hpt : ∀ x : ℕ, F (x, z) =
            if x = x₀ then
              if z % 2 = 1 ∧ (∀ i < m + 1, P (T^[i] z)) ∧ T^[m + 1] z = y then
                (∏ i ∈ Finset.range (m + 1), w (T^[i] z)) * f z else 0
            else 0 := by
          intro x
          by_cases hx : x = x₀
          · subst hx
            dsimp only [F]
            by_cases hz : z % 2 = 1
            · have hx₀_odd : x₀ % 2 = 1 := hT_iter_odd m z hz
              have hiff_P : (P x₀ ∧ (∀ i < m, P (T^[i] z))) ↔ ∀ i < m + 1, P (T^[i] z) := by
                constructor
                · rintro ⟨hPm, hlt⟩ i hi
                  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
                  · exact hlt i h
                  · exact hPm
                · intro hall
                  exact ⟨hall m (Nat.lt_succ_self m), fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩
              have hprod_succ : (∏ i ∈ Finset.range (m + 1), w (T^[i] z)) =
                  (∏ i ∈ Finset.range m, w (T^[i] z)) * w x₀ := by
                rw [Finset.prod_range_succ, hx₀_def]
              by_cases hc : P x₀ ∧ T x₀ = y ∧ ∀ i < m, P (T^[i] z)
              · have hc' : z % 2 = 1 ∧ (∀ i < m + 1, P (T^[i] z)) ∧ T^[m + 1] z = y :=
                  ⟨hz, hiff_P.mp ⟨hc.1, hc.2.2⟩, hstep_T.symm.trans hc.2.1⟩
                have h_left : x₀ % 2 = 1 ∧ P x₀ ∧ T x₀ = y := ⟨hx₀_odd, hc.1, hc.2.1⟩
                have h_mid : z % 2 = 1 ∧ (∀ i < m, P (T^[i] z)) ∧ T^[m] z = x₀ := ⟨hz, hc.2.2, hx₀_def.symm⟩
                rw [show (if x₀ % 2 = 1 ∧ P x₀ ∧ T x₀ = y then
                      w x₀ * (if z % 2 = 1 ∧ (∀ i < m, P (T^[i] z)) ∧ T^[m] z = x₀ then (∏ i ∈ Finset.range m, w (T^[i] z)) * f z else 0)
                    else 0) = w x₀ * ((∏ i ∈ Finset.range m, w (T^[i] z)) * f z) from by
                      rw [show (if x₀ % 2 = 1 ∧ P x₀ ∧ T x₀ = y then
                          w x₀ * (if z % 2 = 1 ∧ (∀ i < m, P (T^[i] z)) ∧ T^[m] z = x₀ then (∏ i ∈ Finset.range m, w (T^[i] z)) * f z else 0)
                        else 0) = w x₀ * (if z % 2 = 1 ∧ (∀ i < m, P (T^[i] z)) ∧ T^[m] z = x₀ then (∏ i ∈ Finset.range m, w (T^[i] z)) * f z else 0)
                          from ite_eq_left_iff.mpr fun h => False.elim (h h_left)]
                      congr 1; exact ite_eq_left_iff.mpr fun h => False.elim (h h_mid)]
                rw [ite_eq_left_iff.mpr fun h => False.elim (h hc'), hprod_succ]
                simp only [↓reduceIte]; ring
              · have hnc' : ¬ (z % 2 = 1 ∧ (∀ i < m + 1, P (T^[i] z)) ∧ T^[m + 1] z = y) := by
                  rintro ⟨_, hall, hTy⟩
                  have h1 := hiff_P.mpr hall
                  exact hc ⟨h1.1, hstep_T.trans hTy, h1.2⟩
                simp only [hnc', ↓reduceIte]
                by_cases h1 : P x₀ ∧ T x₀ = y
                · have h2 : ¬ ∀ i < m, P (T^[i] z) := fun h => hc ⟨h1.1, h1.2, h⟩
                  simp [hx₀_odd, h1.1, h1.2, h2]
                · simp [hx₀_odd, h1]
            · simp [hz]
          · dsimp only [F]
            have hne : T^[m] z ≠ x := fun h => hx (h.symm.trans hx₀_def.symm)
            simp [hx, hne]
        refine ⟨(hasSum_ite_eq x₀ _).congr_fun fun x => hpt x,
          (hasSum_ite_eq x₀ _).congr_fun fun x => by rw [hpt x]; split_ifs <;> simp⟩
      have hcol_abs_summ : Summable (fun z : ℕ =>
          if z % 2 = 1 ∧ (∀ i < m + 1, P (T^[i] z)) ∧ T^[m + 1] z = y then
            |(∏ i ∈ Finset.range (m + 1), w (T^[i] z)) * f z| else 0) :=
        hf.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun z => by
          split_ifs with h
          · rw [abs_mul, abs_of_nonneg (hprod_bd (m + 1) z h.1).1]
            exact mul_le_of_le_one_left (abs_nonneg _) (hprod_bd (m + 1) z h.1).2
          · exact abs_nonneg _
      have hswap_abs : Summable (fun p : ℕ × ℕ => |F (p.2, p.1)|) :=
        (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
          ⟨fun z => (hcol z).2.summable, hcol_abs_summ.congr fun z => ((hcol z).2.tsum_eq).symm⟩
      have hprod_abs : Summable (fun p : ℕ × ℕ => |F p|) :=
        ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p => |F p|)).mp hswap_abs
      have hprod : Summable F := Summable.of_abs hprod_abs
      have hswap : Summable (fun p : ℕ × ℕ => F (p.2, p.1)) := Summable.of_abs hswap_abs
      have hmul_in : ∀ x : ℕ,
          (if x % 2 = 1 ∧ P x ∧ T x = y then
            w x * ∑' z : ℕ, if z % 2 = 1 ∧ (∀ i < m, P (T^[i] z)) ∧ T^[m] z = x then
              (∏ i ∈ Finset.range m, w (T^[i] z)) * f z else 0
          else 0) = ∑' z : ℕ, F (x, z) := fun x => by
        by_cases h : x % 2 = 1 ∧ P x ∧ T x = y
        · simp only [h, and_self, ↓reduceIte, ← tsum_mul_left]
          exact tsum_congr fun z => by dsimp [F]; simp [h]
        · simp only [h, ↓reduceIte]
          exact ((hasSum_zero.congr_fun fun z => by dsimp [F]; simp [h]).tsum_eq).symm
      simp_rw [hmul_in]
      calc (∑' x : ℕ, ∑' z : ℕ, F (x, z))
          = ∑' p : ℕ × ℕ, F p := (hprod.tsum_prod' (fun x => hprod.comp_injective (Prod.mk_right_injective x))).symm
        _ = ∑' p : ℕ × ℕ, F (p.2, p.1) := ((Equiv.prodComm ℕ ℕ).tsum_eq F).symm
        _ = ∑' z : ℕ, ∑' x : ℕ, F (x, z) := hswap.tsum_prod' (fun z => (hcol z).1.summable)
        _ = _ := tsum_congr fun z => (hcol z).1.tsum_eq
  have hiter_sp : ∀ i z : ℕ, sparseMap^[i] z = sparseIter i z := fun i z => by
    induction i with | zero => rfl | succ i ih => rw [Function.iterate_succ_apply', ih]; rfl
  have hiter_syr : ∀ i z : ℕ, syr^[i] z = syrOdd z i := fun i z => by
    induction i with | zero => rfl | succ i ih => rw [Function.iterate_succ_apply', ih, syrOdd_succ_45a]
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩
  · have h := hgen sparseMap sparseRDisc (fun _ => True)
      (fun x hx => (sparseMap_global_spec_45a.2 x hx).2.2.2.2.2)
      (fun x hx => ⟨(sparseRDisc_bounds_45a hx).1.le, (sparseRDisc_bounds_45a hx).2.1.le⟩)
      sparseDiscPush (fun g y => by unfold sparseDiscPush; exact tsum_congr fun x => by simp)
      sparseDiscPushIter (fun _ _ => rfl) (fun _ _ _ => rfl) hodd_supp k y
    rw [h]; refine tsum_congr fun z => ?_
    simp_rw [hiter_sp]; simp only [implies_true, true_and]; rfl
  · have h := hgen syr rDisc (fun x => x ∉ sparseRay)
      (fun x _ => (syr_spec_45a x).2)
      (fun x _ => rDisc_bounds_45a x)
      killedDiscPush (fun g y => by unfold killedDiscPush; exact tsum_congr fun x => by congr 1)
      killedDiscPushIter (fun _ _ => rfl) (fun _ _ _ => rfl) hodd_supp k y
    rw [h]; refine tsum_congr fun z => ?_
    simp_rw [hiter_syr]; rfl
  · have h := hgen syr rDisc (fun _ => True)
      (fun x _ => (syr_spec_45a x).2)
      (fun x _ => rDisc_bounds_45a x)
      discPush (fun g y => by unfold discPush; exact tsum_congr fun x => by simp)
      discPushIter (fun _ _ => rfl) (fun _ _ _ => rfl) hodd_supp k y
    rw [h]; refine tsum_congr fun z => ?_
    simp_rw [hiter_syr]; simp only [implies_true, true_and]; rfl

private lemma sources_even_zero_45a :
    (∀ x : ℕ, x % 2 ≠ 1 → killedSource0 x = 0) ∧
    (∀ m x : ℕ, x % 2 ≠ 1 → killedSourceSucc m x = 0) ∧
    (∀ x : ℕ, x % 2 ≠ 1 → sparseQ0 x = 0) ∧
    (∀ m x : ℕ, x % 2 ≠ 1 → sparseSourceSucc m x = 0) := by
  have hout0 : ∀ (f : ℕ → ℝ) (x : ℕ), x % 2 ≠ 1 → rayOutPush f x = 0 := fun f x hx => by
    unfold rayOutPush
    exact (hasSum_zero.congr_fun fun u => by
      by_cases h : u % 2 = 1 ∧ u ∈ sparseRay ∧ syr u = x
      · exfalso; have := (syr_spec_45a u).2; rw [h.2.2] at this; exact hx this
      · simp [h]).tsum_eq
  have hsh0 : ∀ (f : ℕ → ℝ) (x : ℕ), x % 2 ≠ 1 → rayShiftPush f x = 0 := fun f x hx => by
    unfold rayShiftPush
    exact (hasSum_zero.congr_fun fun u => by
      by_cases h : u % 2 = 1 ∧ u ∈ sparseRay ∧ sparseMap u = x
      · exfalso; have := (sparseMap_global_spec_45a.2 u h.1).2.2.2.2.2; rw [h.2.2] at this; exact hx this
      · simp [h]).tsum_eq
  refine ⟨fun x hx => by unfold killedSource0; rw [hout0 _ x hx, neg_zero],
    fun m x hx => by unfold killedSourceSucc; rw [locSource_eq_zero_of_even hx, hout0 _ x hx, sub_zero],
    fun x hx => by unfold sparseQ0; rw [hsh0 _ x hx, hout0 _ x hx, sub_zero],
    fun m x hx => by unfold sparseSourceSucc; rw [locSource_eq_zero_of_even hx, hsh0 _ x hx, hout0 _ x hx]; ring⟩

/-- Exact pushforward-loss pairing for any odd-supported `f ∈ ℓ¹(ℕ)` under `sparseDiscPushIter`. -/
private lemma sparseDiscPushIter_loss_sum_45a (ℓ : ℤ) {f : ℕ → ℝ}
    (hf : Summable fun x : ℕ => |f x|) (hodd : ∀ x : ℕ, x % 2 ≠ 1 → f x = 0) :
    Summable (fun p : ℕ × ℕ => ‖if p.2 % 2 = 1 then
        (omegaPhase ℓ) ^ p.1 * (sparseDiscPushIter p.1 f p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * sparseTwistedLoss ℓ p.2
      else 0‖) ∧
    (∑' p : ℕ × ℕ, ‖if p.2 % 2 = 1 then
        (omegaPhase ℓ) ^ p.1 * (sparseDiscPushIter p.1 f p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * sparseTwistedLoss ℓ p.2
      else 0‖) ≤ 50 * (47 + 47 * |dyadicFreq ℓ|) * ∑' z : ℕ, |f z| ∧
    (∑' p : ℕ × ℕ, if p.2 % 2 = 1 then
        (omegaPhase ℓ) ^ p.1 * (sparseDiscPushIter p.1 f p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * sparseTwistedLoss ℓ p.2
      else 0) =
      ∑' z : ℕ, if z % 2 = 1 then (f z : ℂ) * (dyadicPhase ℓ (z : ℝ) - sparseSourceLimit ℓ z) else 0 := by
  set Cℓ : ℝ := 47 + 47 * |dyadicFreq ℓ|
  let G : (ℕ × ℕ) × ℕ → ℂ := fun r =>
    let k := r.1.1; let x := r.1.2; let z := r.2
    if z % 2 = 1 ∧ sparseIter k z = x then
      (f z : ℂ) * ((omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) * dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x)
    else 0
  have hcol_kx : ∀ k z : ℕ,
      HasSum (fun x : ℕ => G ((k, x), z))
        (if z % 2 = 1 then
          (f z : ℂ) * ((omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) * dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z))
        else 0) ∧
      HasSum (fun x : ℕ => ‖G ((k, x), z)‖)
        (if z % 2 = 1 then
          |f z| * ‖(omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) * dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z)‖
        else 0) := by
    intro k z
    have hpt : ∀ x : ℕ, G ((k, x), z) =
        if x = sparseIter k z then
          if z % 2 = 1 then
            (f z : ℂ) * ((omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) * dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z))
          else 0
        else 0 := fun x => by
      dsimp only [G]
      by_cases hx : x = sparseIter k z
      · subst hx; by_cases hz : z % 2 = 1 <;> simp [hz]
      · have hne : sparseIter k z ≠ x := Ne.symm hx
        simp [hx, hne]
    refine ⟨(hasSum_ite_eq (sparseIter k z) _).congr_fun fun x => hpt x,
      (hasSum_ite_eq (sparseIter k z) _).congr_fun fun x => by
        rw [hpt x]; split_ifs <;> simp [Complex.norm_real]⟩
  -- Step 1: Joint absolute summability of `G` via `sparse_orbit_loss_telescope_45a`!
  have hG_z_summ : ∀ z : ℕ, Summable (fun q : ℕ × ℕ => ‖G (q, z)‖) ∧
      (∑' q : ℕ × ℕ, ‖G (q, z)‖) ≤ (50 * Cℓ) * |f z| := by
    intro z
    by_cases hz : z % 2 = 1
    · have ht := sparse_orbit_loss_telescope_45a ℓ hz
      have hq : Summable (fun q : ℕ × ℕ => ‖G (q, z)‖) :=
        (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
          ⟨fun k => (hcol_kx k z).2.summable,
           (ht.1.mul_left |f z|).congr fun k => by rw [(hcol_kx k z).2.tsum_eq]; simp [hz]⟩
      refine ⟨hq, ?_⟩
      rw [hq.tsum_prod' (fun k => (hcol_kx k z).2.summable)]
      calc (∑' k : ℕ, ∑' x : ℕ, ‖G ((k, x), z)‖)
          = ∑' k : ℕ, |f z| * ‖(omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) * dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z)‖ :=
            tsum_congr fun k => by rw [(hcol_kx k z).2.tsum_eq]; simp [hz]
        _ = |f z| * ∑' k : ℕ, ‖(omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) * dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z)‖ :=
            tsum_mul_left
        _ ≤ |f z| * (50 * Cℓ) := mul_le_mul_of_nonneg_left ht.2.1 (abs_nonneg _)
        _ = (50 * Cℓ) * |f z| := mul_comm _ _
    · have hzero : ∀ q : ℕ × ℕ, ‖G (q, z)‖ = 0 := fun q => by dsimp [G]; simp [hz]
      have hhs : HasSum (fun q : ℕ × ℕ => ‖G (q, z)‖) 0 := hasSum_zero.congr_fun fun q => hzero q
      exact ⟨hhs.summable, by rw [hhs.tsum_eq]; positivity⟩
  have hG_swap_abs : Summable (fun r : ℕ × (ℕ × ℕ) => ‖G (r.2, r.1)‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun z => (hG_z_summ z).1,
       (hf.mul_left (50 * Cℓ)).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun z => (hG_z_summ z).2)⟩
  have hG_abs : Summable (fun r : (ℕ × ℕ) × ℕ => ‖G r‖) :=
    ((Equiv.prodComm ℕ (ℕ × ℕ)).summable_iff (f := fun r => ‖G r‖)).mp hG_swap_abs
  have hG_summ : Summable G := Summable.of_norm hG_abs
  have hG_swap : Summable (fun r : ℕ × (ℕ × ℕ) => G (r.2, r.1)) := Summable.of_norm hG_swap_abs
  -- Step 2: Evaluate `∑'_z G ((k, x), z)` = `if x % 2 = 1 then ω_ℓ^k (A_*^k f x) x^{i τ_ℓ} λ_ℓ^*(x) else 0`!
  have hrow_eq : ∀ q : ℕ × ℕ, (∑' z : ℕ, G (q, z)) =
      if q.2 % 2 = 1 then
        (omegaPhase ℓ) ^ q.1 * (sparseDiscPushIter q.1 f q.2 : ℂ) * dyadicPhase ℓ (q.2 : ℝ) * sparseTwistedLoss ℓ q.2
      else 0 := by
    intro ⟨k, x⟩
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte]
      rw [(pushIter_eq_tsum_45a hf hodd k).1 x, Complex.ofReal_tsum]
      have hpull : (omegaPhase ℓ) ^ k * (∑' z : ℕ, ((if z % 2 = 1 ∧ sparseIter k z = x then sparseRDiscProd z k * f z else 0 : ℝ) : ℂ)) *
            dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x =
          ∑' z : ℕ, ((omegaPhase ℓ) ^ k * (((if z % 2 = 1 ∧ sparseIter k z = x then sparseRDiscProd z k * f z else 0 : ℝ) : ℂ)) *
            dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x) := by
        rw [← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_right]
      rw [hpull]
      refine tsum_congr fun z => by dsimp [G]; split_ifs <;> push_cast <;> ring
    · simp only [hx, ↓reduceIte]
      exact (hasSum_zero.congr_fun fun z => by
        dsimp [G]; split_ifs with h
        · exfalso; have := sparseIter_odd_45a h.1 k; rw [h.2] at this; exact hx this
        · rfl).tsum_eq
  have hrow_abs := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hG_abs
  have hp_norm_summ : Summable (fun q : ℕ × ℕ => ‖if q.2 % 2 = 1 then
      (omegaPhase ℓ) ^ q.1 * (sparseDiscPushIter q.1 f q.2 : ℂ) * dyadicPhase ℓ (q.2 : ℝ) * sparseTwistedLoss ℓ q.2 else 0‖) :=
    hrow_abs.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun q => by
      rw [← hrow_eq q]; exact norm_tsum_le_tsum_norm (hrow_abs.1 q)
  have hp_norm_le : (∑' q : ℕ × ℕ, ‖if q.2 % 2 = 1 then
      (omegaPhase ℓ) ^ q.1 * (sparseDiscPushIter q.1 f q.2 : ℂ) * dyadicPhase ℓ (q.2 : ℝ) * sparseTwistedLoss ℓ q.2 else 0‖) ≤
      50 * Cℓ * ∑' z : ℕ, |f z| := by
    calc _ ≤ ∑' q : ℕ × ℕ, ∑' z : ℕ, ‖G (q, z)‖ :=
          hp_norm_summ.tsum_le_tsum (fun q => by rw [← hrow_eq q]; exact norm_tsum_le_tsum_norm (hrow_abs.1 q)) hrow_abs.2
      _ = ∑' r : (ℕ × ℕ) × ℕ, ‖G r‖ := (hG_abs.tsum_prod' hrow_abs.1).symm
      _ = ∑' r : ℕ × (ℕ × ℕ), ‖G (r.2, r.1)‖ := ((Equiv.prodComm ℕ (ℕ × ℕ)).tsum_eq (fun r => ‖G r‖)).symm
      _ = ∑' z : ℕ, ∑' q : ℕ × ℕ, ‖G (q, z)‖ := hG_swap_abs.tsum_prod' (fun z => (hG_z_summ z).1)
      _ ≤ ∑' z : ℕ, (50 * Cℓ) * |f z| :=
          ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hG_swap_abs).2.tsum_le_tsum
            (fun z => (hG_z_summ z).2) (hf.mul_left _)
      _ = 50 * Cℓ * ∑' z : ℕ, |f z| := tsum_mul_left
  have hp_eq : (∑' q : ℕ × ℕ, if q.2 % 2 = 1 then
      (omegaPhase ℓ) ^ q.1 * (sparseDiscPushIter q.1 f q.2 : ℂ) * dyadicPhase ℓ (q.2 : ℝ) * sparseTwistedLoss ℓ q.2 else 0) =
      ∑' z : ℕ, if z % 2 = 1 then (f z : ℂ) * (dyadicPhase ℓ (z : ℝ) - sparseSourceLimit ℓ z) else 0 := by
    calc _ = ∑' q : ℕ × ℕ, ∑' z : ℕ, G (q, z) := tsum_congr fun q => (hrow_eq q).symm
      _ = ∑' r : (ℕ × ℕ) × ℕ, G r := (hG_summ.tsum_prod' (fun q => Summable.of_norm (hrow_abs.1 q))).symm
      _ = ∑' r : ℕ × (ℕ × ℕ), G (r.2, r.1) := ((Equiv.prodComm ℕ (ℕ × ℕ)).tsum_eq G).symm
      _ = ∑' z : ℕ, ∑' q : ℕ × ℕ, G (q, z) := hG_swap.tsum_prod' (fun z => Summable.of_norm (hG_z_summ z).1)
      _ = ∑' z : ℕ, if z % 2 = 1 then (f z : ℂ) * (dyadicPhase ℓ (z : ℝ) - sparseSourceLimit ℓ z) else 0 := by
          refine tsum_congr fun z => ?_
          have hqz : Summable (fun q : ℕ × ℕ => G (q, z)) := Summable.of_norm (hG_z_summ z).1
          rw [hqz.tsum_prod' (fun k => (hcol_kx k z).1.summable)]
          by_cases hz : z % 2 = 1
          · simp only [hz, ↓reduceIte]
            calc (∑' k : ℕ, ∑' x : ℕ, G ((k, x), z))
                = ∑' k : ℕ, (f z : ℂ) * ((omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) *
                    dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z)) :=
                  tsum_congr fun k => by rw [(hcol_kx k z).1.tsum_eq]; simp [hz]
              _ = (f z : ℂ) * ∑' k : ℕ, ((omegaPhase ℓ) ^ k * (sparseRDiscProd z k : ℂ) *
                    dyadicPhase ℓ (sparseIter k z : ℝ) * sparseTwistedLoss ℓ (sparseIter k z)) := tsum_mul_left
              _ = (f z : ℂ) * (dyadicPhase ℓ (z : ℝ) - sparseSourceLimit ℓ z) := by
                  rw [(sparse_orbit_loss_telescope_45a ℓ hz).2.2.1]
          · simp only [hz, ↓reduceIte]
            exact (hasSum_zero.congr_fun fun k => by rw [(hcol_kx k z).1.tsum_eq]; simp [hz]).tsum_eq
  exact ⟨hp_norm_summ, hp_norm_le, hp_eq⟩

/-- Collatz counterpart of `sparseDiscPushIter_loss_sum_45a` for `locSource m`. -/
private lemma discPushIter_loss_sum_45a (ℓ : ℤ) {f : ℕ → ℝ}
    (hf : Summable fun x : ℕ => |f x|) (hodd : ∀ x : ℕ, x % 2 ≠ 1 → f x = 0) :
    Summable (fun p : ℕ × ℕ => ‖if p.2 % 2 = 1 then
        (omegaPhase ℓ) ^ p.1 * (discPushIter p.1 f p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * twistedLoss ℓ p.2
      else 0‖) ∧
    (∑' p : ℕ × ℕ, ‖if p.2 % 2 = 1 then
        (omegaPhase ℓ) ^ p.1 * (discPushIter p.1 f p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * twistedLoss ℓ p.2
      else 0‖) ≤ 4 * (1 + |dyadicFreq ℓ|) * ∑' z : ℕ, |f z| ∧
    (∑' p : ℕ × ℕ, if p.2 % 2 = 1 then
        (omegaPhase ℓ) ^ p.1 * (discPushIter p.1 f p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * twistedLoss ℓ p.2
      else 0) =
      ∑' z : ℕ, if z % 2 = 1 then
        (f z : ℂ) * (dyadicPhase ℓ (z : ℝ) - if IsDivergentOrbit z then (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight z) else 0)
      else 0 := by
  set Cℓ : ℝ := 1 + |dyadicFreq ℓ|
  have hloss_bd : ∀ u : ℕ, u % 2 = 1 → ‖twistedLoss ℓ u‖ ≤ 4 * Cℓ * (1 - rDisc u) := fun u hu => by
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 1 ≤ u by omega)
    have hden : 0 < 3 * (u : ℝ) + 1 := by positivity
    have h1sub : 1 - rDisc u = 1 / (3 * (u : ℝ) + 1) := by unfold rDisc; field_simp [hden.ne']; ring
    refine (norm_twistedLoss_le_45a ℓ hu).trans ?_
    rw [h1sub]; dsimp [Cℓ]
    rw [show 4 * (1 + |dyadicFreq ℓ|) * (1 / (3 * (u : ℝ) + 1)) = (4 * (1 + |dyadicFreq ℓ|)) / (3 * (u : ℝ) + 1) by ring,
      div_le_div_iff₀ (by positivity) hden]
    nlinarith [abs_nonneg (dyadicFreq ℓ)]
  have horb : ∀ z : ℕ, z % 2 = 1 →
      Summable (fun k : ℕ => ‖(omegaPhase ℓ) ^ k * (rDiscProd z k : ℂ) * dyadicPhase ℓ (syrOdd z k : ℝ) * twistedLoss ℓ (syrOdd z k)‖) ∧
      (∑' k : ℕ, ‖(omegaPhase ℓ) ^ k * (rDiscProd z k : ℂ) * dyadicPhase ℓ (syrOdd z k : ℝ) * twistedLoss ℓ (syrOdd z k)‖) ≤ 4 * Cℓ ∧
      (∑' k : ℕ, (omegaPhase ℓ) ^ k * (rDiscProd z k : ℂ) * dyadicPhase ℓ (syrOdd z k : ℝ) * twistedLoss ℓ (syrOdd z k)) =
        dyadicPhase ℓ (z : ℝ) - if IsDivergentOrbit z then (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight z) else 0 := by
    intro z hz
    have htel_r : ∀ K : ℕ, (∑ k ∈ Finset.range K, rDiscProd z k * (1 - rDisc (syrOdd z k))) = 1 - rDiscProd z K := fun K => by
      have hd : ∀ k, rDiscProd z k * (1 - rDisc (syrOdd z k)) = rDiscProd z k - rDiscProd z (k + 1) := fun k => by
        unfold rDiscProd; rw [Finset.prod_range_succ]; ring
      simp_rw [hd]; simpa [rDiscProd] using Finset.sum_range_sub' (fun k => rDiscProd z k) K
    have hfin : ∀ K : ℕ, (∑ k ∈ Finset.range K, ‖(omegaPhase ℓ) ^ k * (rDiscProd z k : ℂ) *
        dyadicPhase ℓ (syrOdd z k : ℝ) * twistedLoss ℓ (syrOdd z k)‖) ≤ 4 * Cℓ := fun K => by
      calc _ ≤ ∑ k ∈ Finset.range K, (4 * Cℓ) * (rDiscProd z k * (1 - rDisc (syrOdd z k))) :=
            Finset.sum_le_sum fun k _ => by
              rw [norm_mul, norm_mul, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul,
                dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rDiscProd_bounds_45a z k).1]
              calc rDiscProd z k * ‖twistedLoss ℓ (syrOdd z k)‖
                  ≤ rDiscProd z k * (4 * Cℓ * (1 - rDisc (syrOdd z k))) :=
                    mul_le_mul_of_nonneg_left (hloss_bd _ (syrOdd_odd_45a hz k)) (rDiscProd_bounds_45a z k).1
                _ = (4 * Cℓ) * (rDiscProd z k * (1 - rDisc (syrOdd z k))) := by ring
        _ = (4 * Cℓ) * (1 - rDiscProd z K) := by rw [← Finset.mul_sum, htel_r K]
        _ ≤ 4 * Cℓ := by nlinarith [(rDiscProd_bounds_45a z K).1, show (0 : ℝ) ≤ 4 * Cℓ by positivity]
    have habs : Summable (fun k : ℕ => ‖(omegaPhase ℓ) ^ k * (rDiscProd z k : ℂ) * dyadicPhase ℓ (syrOdd z k : ℝ) * twistedLoss ℓ (syrOdd z k)‖) :=
      summable_of_sum_range_le (fun _ => norm_nonneg _) hfin
    have htel_C : ∀ K : ℕ, (∑ k ∈ Finset.range K, (omegaPhase ℓ) ^ k * (rDiscProd z k : ℂ) *
        dyadicPhase ℓ (syrOdd z k : ℝ) * twistedLoss ℓ (syrOdd z k)) =
        dyadicPhase ℓ (z : ℝ) - (omegaPhase ℓ) ^ K * (rDiscProd z K : ℂ) * dyadicPhase ℓ (syrOdd z K : ℝ) := fun K => by
      have hd : ∀ k : ℕ, (omegaPhase ℓ) ^ k * (rDiscProd z k : ℂ) * dyadicPhase ℓ (syrOdd z k : ℝ) * twistedLoss ℓ (syrOdd z k) =
          (omegaPhase ℓ) ^ k * (rDiscProd z k : ℂ) * dyadicPhase ℓ (syrOdd z k : ℝ) -
          (omegaPhase ℓ) ^ (k + 1) * (rDiscProd z (k + 1) : ℂ) * dyadicPhase ℓ (syrOdd z (k + 1) : ℝ) := fun k => by
        have hatt := twisted_attenuation_factor_identity.1 ℓ (syrOdd_odd_45a hz k)
        have hr : ((3 * (syrOdd z k : ℝ) / (3 * (syrOdd z k : ℝ) + 1) : ℝ) : ℂ) = (rDisc (syrOdd z k) : ℂ) := rfl
        rw [hr] at hatt
        have hrp : rDiscProd z (k + 1) = rDiscProd z k * rDisc (syrOdd z k) := by unfold rDiscProd; rw [Finset.prod_range_succ]
        rw [hrp, syrOdd_succ_45a, pow_succ]; push_cast
        linear_combination (omegaPhase ℓ) ^ k * (rDiscProd z k : ℂ) * hatt
      simp_rw [hd]; simpa [rDiscProd, syrOdd_zero_45a] using
        Finset.sum_range_sub' (fun k => (omegaPhase ℓ) ^ k * (rDiscProd z k : ℂ) * dyadicPhase ℓ (syrOdd z k : ℝ)) K
    have hlim : Tendsto (fun K : ℕ => (omegaPhase ℓ) ^ K * (rDiscProd z K : ℂ) * dyadicPhase ℓ (syrOdd z K : ℝ))
        atTop (nhds (if IsDivergentOrbit z then (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight z) else 0)) := by
      by_cases hdiv : IsDivergentOrbit z
      · simp only [hdiv, ↓reduceIte]
        have hR_tend : Tendsto (fun K : ℕ => rDiscProd z K) atTop (nhds (rDiscInf z)) := by
          have h1 := rDiscInf_tendsto_one_of_divergent hz hdiv
          have hinv := (tendsto_const_nhds (x := rDiscInf z)).div h1 one_ne_zero
          rw [div_one] at hinv
          refine hinv.congr fun K => ?_
          dsimp only [Pi.div_apply]
          have hRK_pos := rDiscInf_pos_of_divergent (syrOdd_odd_45a hz K) ((isDivergentOrbit_syrOdd_iff_45a hz K).mpr hdiv)
          rw [rDiscInf_eq_rDiscProd_mul z K, mul_div_cancel_right₀ _ hRK_pos.ne']
        have hdp1 : Tendsto (fun K : ℕ => dyadicPhase ℓ (rDiscInf (syrOdd z K))) atTop (nhds 1) := by
          have hlog : Tendsto (fun K : ℕ => Real.log (rDiscInf (syrOdd z K))) atTop (nhds 0) := by
            have h := (Real.continuousAt_log one_ne_zero).tendsto.comp (rDiscInf_tendsto_one_of_divergent hz hdiv)
            rw [Real.log_one] at h; exact h
          unfold dyadicPhase cPhase
          have h := Complex.continuous_exp.continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := Complex.I)).mul
              (Complex.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds (x := dyadicFreq ℓ)).mul hlog)))
          rw [mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
          exact h
        have hprod := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hR_tend).mul
          (tendsto_const_nhds (x := dyadicPhase ℓ (bernsteinHeight z)))).mul hdp1
        rw [mul_one] at hprod
        refine hprod.congr fun K => ?_
        dsimp only [Function.comp_apply]
        have h1 := dyadicPhase_bernsteinHeight_iter_45a ℓ hz hdiv K
        have hoddK := syrOdd_odd_45a hz K
        have hRK_pos := rDiscInf_pos_of_divergent hoddK ((isDivergentOrbit_syrOdd_iff_45a hz K).mpr hdiv)
        have hQK_pos : 0 < bernsteinHeight (syrOdd z K) := div_pos (by exact_mod_cast (show 0 < syrOdd z K by omega)) hRK_pos
        have hmul : (syrOdd z K : ℝ) = bernsteinHeight (syrOdd z K) * rDiscInf (syrOdd z K) := by
          unfold bernsteinHeight; rw [div_mul_cancel₀ _ hRK_pos.ne']
        have hdp : dyadicPhase ℓ (syrOdd z K : ℝ) = dyadicPhase ℓ (bernsteinHeight (syrOdd z K)) * dyadicPhase ℓ (rDiscInf (syrOdd z K)) := by
          rw [hmul]; unfold dyadicPhase cPhase
          rw [Real.log_mul hQK_pos.ne' hRK_pos.ne', mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]
        rw [hdp]
        linear_combination (rDiscProd z K : ℂ) * dyadicPhase ℓ (rDiscInf (syrOdd z K)) * h1.symm
      · simp only [hdiv, ↓reduceIte]
        have hR0 : rDiscInf z = 0 := rDiscInf_eq_zero_of_not_divergent hz hdiv
        have hanti : Antitone (fun K : ℕ => rDiscProd z K) := antitone_nat_of_succ_le fun K => by
          unfold rDiscProd; rw [Finset.prod_range_succ]
          exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => (rDisc_bounds_45a _).1) (rDisc_bounds_45a _).2
        have hR_tend : Tendsto (fun K : ℕ => rDiscProd z K) atTop (nhds 0) := by
          have hinf := tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨K, hK⟩ => hK ▸ (rDiscProd_bounds_45a z K).1⟩
          change Tendsto (fun K : ℕ => rDiscProd z K) atTop (nhds (rDiscInf z)) at hinf
          rwa [hR0] at hinf
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine hR_tend.congr fun K => by
          rw [norm_mul, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul, dyadicPhase_norm, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rDiscProd_bounds_45a z K).1]
    exact ⟨habs, habs.tsum_le_of_sum_range_le hfin,
      tendsto_nhds_unique (Summable.of_norm habs).hasSum.tendsto_sum_nat
        ((tendsto_const_nhds.sub hlim).congr fun K => (htel_C K).symm)⟩
  -- Fubini over `((k, x), z)` identical to `sparseDiscPushIter_loss_sum_45a`!
  let G : (ℕ × ℕ) × ℕ → ℂ := fun r =>
    let k := r.1.1; let x := r.1.2; let z := r.2
    if z % 2 = 1 ∧ syrOdd z k = x then
      (f z : ℂ) * ((omegaPhase ℓ) ^ k * (rDiscProd z k : ℂ) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x)
    else 0
  have hcol_kx : ∀ k z : ℕ,
      HasSum (fun x : ℕ => G ((k, x), z))
        (if z % 2 = 1 then
          (f z : ℂ) * ((omegaPhase ℓ) ^ k * (rDiscProd z k : ℂ) * dyadicPhase ℓ (syrOdd z k : ℝ) * twistedLoss ℓ (syrOdd z k))
        else 0) ∧
      HasSum (fun x : ℕ => ‖G ((k, x), z)‖)
        (if z % 2 = 1 then
          |f z| * ‖(omegaPhase ℓ) ^ k * (rDiscProd z k : ℂ) * dyadicPhase ℓ (syrOdd z k : ℝ) * twistedLoss ℓ (syrOdd z k)‖
        else 0) := fun k z => by
    have hpt : ∀ x : ℕ, G ((k, x), z) = if x = syrOdd z k then
        if z % 2 = 1 then (f z : ℂ) * ((omegaPhase ℓ) ^ k * (rDiscProd z k : ℂ) * dyadicPhase ℓ (syrOdd z k : ℝ) * twistedLoss ℓ (syrOdd z k)) else 0
      else 0 := fun x => by
      dsimp only [G]
      by_cases hx : x = syrOdd z k
      · subst hx; by_cases hz : z % 2 = 1 <;> simp [hz]
      · simp [hx, Ne.symm hx]
    exact ⟨(hasSum_ite_eq (syrOdd z k) _).congr_fun fun x => hpt x,
      (hasSum_ite_eq (syrOdd z k) _).congr_fun fun x => by rw [hpt x]; split_ifs <;> simp [Complex.norm_real]⟩
  have hG_z : ∀ z : ℕ, Summable (fun q : ℕ × ℕ => ‖G (q, z)‖) ∧ (∑' q : ℕ × ℕ, ‖G (q, z)‖) ≤ (4 * Cℓ) * |f z| := fun z => by
    by_cases hz : z % 2 = 1
    · have ht := horb z hz
      have hq : Summable (fun q : ℕ × ℕ => ‖G (q, z)‖) :=
        (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
          ⟨fun k => (hcol_kx k z).2.summable, (ht.1.mul_left |f z|).congr fun k => by rw [(hcol_kx k z).2.tsum_eq]; simp [hz]⟩
      refine ⟨hq, ?_⟩
      rw [hq.tsum_prod' (fun k => (hcol_kx k z).2.summable)]
      calc _ = |f z| * ∑' k : ℕ, ‖(omegaPhase ℓ) ^ k * (rDiscProd z k : ℂ) * dyadicPhase ℓ (syrOdd z k : ℝ) * twistedLoss ℓ (syrOdd z k)‖ := by
              rw [← tsum_mul_left]; exact tsum_congr fun k => by rw [(hcol_kx k z).2.tsum_eq]; simp [hz]
        _ ≤ |f z| * (4 * Cℓ) := mul_le_mul_of_nonneg_left ht.2.1 (abs_nonneg _)
        _ = (4 * Cℓ) * |f z| := mul_comm _ _
    · have hhs : HasSum (fun q : ℕ × ℕ => ‖G (q, z)‖) 0 := hasSum_zero.congr_fun fun q => by dsimp [G]; simp [hz]
      exact ⟨hhs.summable, by rw [hhs.tsum_eq]; positivity⟩
  have hG_swap_abs : Summable (fun r : ℕ × (ℕ × ℕ) => ‖G (r.2, r.1)‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun z => (hG_z z).1, (hf.mul_left (4 * Cℓ)).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun z => (hG_z z).2)⟩
  have hG_abs : Summable (fun r : (ℕ × ℕ) × ℕ => ‖G r‖) :=
    ((Equiv.prodComm ℕ (ℕ × ℕ)).summable_iff (f := fun r => ‖G r‖)).mp hG_swap_abs
  have hG_summ : Summable G := Summable.of_norm hG_abs
  have hG_swap : Summable (fun r : ℕ × (ℕ × ℕ) => G (r.2, r.1)) := Summable.of_norm hG_swap_abs
  have hrow_eq : ∀ q : ℕ × ℕ, (∑' z : ℕ, G (q, z)) =
      if q.2 % 2 = 1 then
        (omegaPhase ℓ) ^ q.1 * (discPushIter q.1 f q.2 : ℂ) * dyadicPhase ℓ (q.2 : ℝ) * twistedLoss ℓ q.2
      else 0 := fun ⟨k, x⟩ => by
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte]
      rw [(pushIter_eq_tsum_45a hf hodd k).2.2 x, Complex.ofReal_tsum, ← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_right]
      refine tsum_congr fun z => by dsimp [G]; split_ifs <;> push_cast <;> ring
    · simp only [hx, ↓reduceIte]
      exact (hasSum_zero.congr_fun fun z => by
        dsimp [G]; split_ifs with h
        · exfalso; have := syrOdd_odd_45a h.1 k; rw [h.2] at this; exact hx this
        · rfl).tsum_eq
  have hrow_abs := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hG_abs
  have hp_norm_summ : Summable (fun q : ℕ × ℕ => ‖if q.2 % 2 = 1 then
      (omegaPhase ℓ) ^ q.1 * (discPushIter q.1 f q.2 : ℂ) * dyadicPhase ℓ (q.2 : ℝ) * twistedLoss ℓ q.2 else 0‖) :=
    hrow_abs.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun q => by
      rw [← hrow_eq q]; exact norm_tsum_le_tsum_norm (hrow_abs.1 q)
  refine ⟨hp_norm_summ, ?_, ?_⟩
  · calc _ ≤ ∑' q : ℕ × ℕ, ∑' z : ℕ, ‖G (q, z)‖ :=
          hp_norm_summ.tsum_le_tsum (fun q => by rw [← hrow_eq q]; exact norm_tsum_le_tsum_norm (hrow_abs.1 q)) hrow_abs.2
      _ = ∑' r : (ℕ × ℕ) × ℕ, ‖G r‖ := (hG_abs.tsum_prod' hrow_abs.1).symm
      _ = ∑' r : ℕ × (ℕ × ℕ), ‖G (r.2, r.1)‖ := ((Equiv.prodComm ℕ (ℕ × ℕ)).tsum_eq (fun r => ‖G r‖)).symm
      _ = ∑' z : ℕ, ∑' q : ℕ × ℕ, ‖G (q, z)‖ := hG_swap_abs.tsum_prod' (fun z => (hG_z z).1)
      _ ≤ ∑' z : ℕ, (4 * Cℓ) * |f z| :=
          ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hG_swap_abs).2.tsum_le_tsum (fun z => (hG_z z).2) (hf.mul_left _)
      _ = 4 * Cℓ * ∑' z : ℕ, |f z| := tsum_mul_left
  · calc _ = ∑' q : ℕ × ℕ, ∑' z : ℕ, G (q, z) := tsum_congr fun q => (hrow_eq q).symm
      _ = ∑' r : (ℕ × ℕ) × ℕ, G r := (hG_summ.tsum_prod' (fun q => Summable.of_norm (hrow_abs.1 q))).symm
      _ = ∑' r : ℕ × (ℕ × ℕ), G (r.2, r.1) := ((Equiv.prodComm ℕ (ℕ × ℕ)).tsum_eq G).symm
      _ = ∑' z : ℕ, ∑' q : ℕ × ℕ, G (q, z) := hG_swap.tsum_prod' (fun z => Summable.of_norm (hG_z z).1)
      _ = _ := tsum_congr fun z => by
          have hqz : Summable (fun q : ℕ × ℕ => G (q, z)) := Summable.of_norm (hG_z z).1
          rw [hqz.tsum_prod' (fun k => (hcol_kx k z).1.summable)]
          by_cases hz : z % 2 = 1
          · simp only [hz, ↓reduceIte]
            calc _ = (f z : ℂ) * ∑' k : ℕ, ((omegaPhase ℓ) ^ k * (rDiscProd z k : ℂ) *
                    dyadicPhase ℓ (syrOdd z k : ℝ) * twistedLoss ℓ (syrOdd z k)) := by
                  rw [← tsum_mul_left]; exact tsum_congr fun k => by rw [(hcol_kx k z).1.tsum_eq]; simp [hz]
              _ = _ := by rw [(horb z hz).2.2]
          · simp only [hz, ↓reduceIte]
            exact (hasSum_zero.congr_fun fun k => by rw [(hcol_kx k z).1.tsum_eq]; simp [hz]).tsum_eq

private lemma extCut_loss_abs_summable_45a (ℓ : ℤ) :
    Summable (fun p : ℕ × ℕ => ‖if p.2 % 2 = 1 then
      (omegaPhase ℓ) ^ p.1 * (extCut p.1 p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * sparseTwistedLoss ℓ p.2 else 0‖) ∧
    Summable (fun p : ℕ × ℕ => ‖if p.2 % 2 = 1 then
      (omegaPhase ℓ) ^ p.1 * (extCut p.1 p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * twistedLoss ℓ p.2 else 0‖) := by
  set Cℓ : ℝ := 47 + 47 * |dyadicFreq ℓ|
  have hinv2_tail : ∀ n : ℕ, Summable (fun x : ℕ => if 3 ^ n ≤ x then (3 * Cℓ * (2 : ℝ) ^ n) * (1 / (x : ℝ) ^ 2) else 0) ∧
      (∑' x : ℕ, if 3 ^ n ≤ x then (3 * Cℓ * (2 : ℝ) ^ n) * (1 / (x : ℝ) ^ 2) else 0) ≤ 6 * Cℓ * ((2 : ℝ) / 3) ^ n := by
    intro n
    have hs2 : Summable (fun x : ℕ => (1 : ℝ) / (x : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hs_cut : Summable (fun x : ℕ => if 3 ^ n ≤ x then (1 : ℝ) / (x : ℝ) ^ 2 else 0) :=
      hs2.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> [exact le_rfl; positivity])
    refine ⟨(hs_cut.mul_left (3 * Cℓ * (2 : ℝ) ^ n)).congr fun x => by split_ifs <;> ring, ?_⟩
    set N := 3 ^ n
    have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
    have htele : ∀ K : ℕ, (∑ x ∈ Finset.range K, if N ≤ x then (1 : ℝ) / (x : ℝ) ^ 2 else 0) ≤ 2 / (N : ℝ) := by
      intro K
      have hpt : ∀ x : ℕ, (if N ≤ x then (1 : ℝ) / (x : ℝ) ^ 2 else 0) ≤
          if N ≤ x then 2 * (1 / (x : ℝ) - 1 / ((x : ℝ) + 1)) else 0 := fun x => by
        split_ifs with h
        · have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
          have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
          rw [show 2 * (1 / (x : ℝ) - 1 / ((x : ℝ) + 1)) = 2 / ((x : ℝ) * ((x : ℝ) + 1)) by field_simp [hx0.ne', (by linarith : (x : ℝ) + 1 ≠ 0)]; ring]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        · exact le_rfl
      have hsum_le : (∑ x ∈ Finset.range K, if N ≤ x then (1 : ℝ) / (x : ℝ) ^ 2 else 0) ≤
          ∑ x ∈ Finset.range K, if N ≤ x then 2 * (1 / (x : ℝ) - 1 / ((x : ℝ) + 1)) else 0 :=
        Finset.sum_le_sum fun x _ => hpt x
      by_cases hKN : K ≤ N
      · have h0 : ∑ x ∈ Finset.range K, (if N ≤ x then 2 * (1 / (x : ℝ) - 1 / ((x : ℝ) + 1)) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [Finset.mem_range] at hx; simp [show ¬ N ≤ x by omega]
        linarith [show (0 : ℝ) ≤ 2 / (N : ℝ) by positivity]
      · have hsplit : ∑ x ∈ Finset.range K, (if N ≤ x then 2 * (1 / (x : ℝ) - 1 / ((x : ℝ) + 1)) else 0) =
            2 * (1 / (N : ℝ) - 1 / (K : ℝ)) := by
          have h1 : ∑ x ∈ Finset.range K, (if N ≤ x then (1 / (x : ℝ) - 1 / ((x : ℝ) + 1)) else 0) =
              ∑ k ∈ Finset.range (K - N), (1 / ((N + k : ℕ) : ℝ) - 1 / (((N + k + 1 : ℕ) : ℝ))) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun x _ => x - N) ?_ ?_ ?_ ?_
            · intro x hx; rw [Finset.mem_filter, Finset.mem_range] at hx; rw [Finset.mem_range]; omega
            · intro x₁ hx₁ x₂ hx₂ heq; rw [Finset.mem_filter] at hx₁ hx₂; omega
            · intro k hk; rw [Finset.mem_range] at hk
              refine ⟨N + k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
            · intro x hx; rw [Finset.mem_filter] at hx
              have heq : N + (x - N) = x := by omega
              rw [heq]; push_cast; ring
          have htel2 := Finset.sum_range_sub' (fun k : ℕ => 1 / ((N + k : ℕ) : ℝ)) (K - N)
          have hKeq : N + (K - N) = K := by omega
          rw [Nat.add_zero, hKeq] at htel2
          have h2 : ∑ x ∈ Finset.range K, (if N ≤ x then 2 * (1 / (x : ℝ) - 1 / ((x : ℝ) + 1)) else 0) =
              2 * ∑ x ∈ Finset.range K, (if N ≤ x then (1 / (x : ℝ) - 1 / ((x : ℝ) + 1)) else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
          rw [h2, h1]; simp_rw [Nat.add_assoc]; rw [htel2]
        have hle2 : 2 * (1 / (N : ℝ) - 1 / (K : ℝ)) ≤ 2 / (N : ℝ) := by
          have hKnn : (0 : ℝ) ≤ 2 / (K : ℝ) := by positivity
          linarith [show 2 * (1 / (N : ℝ) - 1 / (K : ℝ)) = 2 / (N : ℝ) - 2 / (K : ℝ) by ring]
        linarith
    have hts_le : (∑' x : ℕ, if N ≤ x then (1 : ℝ) / (x : ℝ) ^ 2 else 0) ≤ 2 / (N : ℝ) :=
      hs_cut.tsum_le_of_sum_range_le htele
    calc (∑' x : ℕ, if N ≤ x then (3 * Cℓ * (2 : ℝ) ^ n) * (1 / (x : ℝ) ^ 2) else 0)
        = (3 * Cℓ * (2 : ℝ) ^ n) * ∑' x : ℕ, if N ≤ x then (1 : ℝ) / (x : ℝ) ^ 2 else 0 := by
          rw [← tsum_mul_left]; exact tsum_congr fun x => by split_ifs <;> ring
      _ ≤ (3 * Cℓ * (2 : ℝ) ^ n) * (2 / (N : ℝ)) := mul_le_mul_of_nonneg_left hts_le (by positivity)
      _ = 6 * Cℓ * ((2 : ℝ) / 3) ^ n := by dsimp [N]; rw [div_pow]; push_cast; ring
  have hgeom : Summable (fun n : ℕ => 6 * Cℓ * ((2 : ℝ) / 3) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ) / 3 < 1)).mul_left _
  have hpt_sp : ∀ n x : ℕ, ‖if x % 2 = 1 then
      (omegaPhase ℓ) ^ n * (extCut n x : ℂ) * dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x else 0‖ ≤
      if 3 ^ n ≤ x then (3 * Cℓ * (2 : ℝ) ^ n) * (1 / (x : ℝ) ^ 2) else 0 := fun n x => by
    by_cases hx : x % 2 = 1
    · by_cases hge : 3 ^ n ≤ x
      · simp only [hx, hge, ↓reduceIte, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul,
          dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
        unfold extCut syrRecipDiff; simp only [hge, hx, ↓reduceIte, abs_div, Nat.abs_cast]
        have h1 := abs_syrDiff_le n x
        have h2 := (sparse_attenuation_identity_45a ℓ hx).2.2
        calc |syrDiff n x| / (x : ℝ) * ‖sparseTwistedLoss ℓ x‖
            ≤ (3 * (2 : ℝ) ^ n / (x : ℝ)) * (Cℓ / (x : ℝ)) :=
              mul_le_mul (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)
          _ = (3 * Cℓ * (2 : ℝ) ^ n) * (1 / (x : ℝ) ^ 2) := by ring
      · unfold extCut; simp [hx, hge]
    · simp [hx]; split_ifs <;> positivity
  have hpt_col : ∀ n x : ℕ, ‖if x % 2 = 1 then
      (omegaPhase ℓ) ^ n * (extCut n x : ℂ) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0‖ ≤
      if 3 ^ n ≤ x then (3 * Cℓ * (2 : ℝ) ^ n) * (1 / (x : ℝ) ^ 2) else 0 := fun n x => by
    by_cases hx : x % 2 = 1
    · by_cases hge : 3 ^ n ≤ x
      · simp only [hx, hge, ↓reduceIte, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul,
          dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
        unfold extCut syrRecipDiff; simp only [hge, hx, ↓reduceIte, abs_div, Nat.abs_cast]
        have h1 := abs_syrDiff_le n x
        have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
        have h2 : ‖twistedLoss ℓ x‖ ≤ Cℓ / (x : ℝ) :=
          (norm_twistedLoss_le_45a ℓ hx).trans (by
            dsimp [Cℓ]; rw [div_le_div_iff₀ (by positivity) hx_pos]; nlinarith [abs_nonneg (dyadicFreq ℓ)])
        calc |syrDiff n x| / (x : ℝ) * ‖twistedLoss ℓ x‖
            ≤ (3 * (2 : ℝ) ^ n / (x : ℝ)) * (Cℓ / (x : ℝ)) :=
              mul_le_mul (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) (by positivity)
          _ = (3 * Cℓ * (2 : ℝ) ^ n) * (1 / (x : ℝ) ^ 2) := by ring
      · unfold extCut; simp [hx, hge]
    · simp [hx]; split_ifs <;> positivity
  have hdom_prod : Summable (fun p : ℕ × ℕ => if 3 ^ p.1 ≤ p.2 then (3 * Cℓ * (2 : ℝ) ^ p.1) * (1 / (p.2 : ℝ) ^ 2) else 0) :=
    (summable_prod_of_nonneg (fun _ => by split_ifs <;> positivity)).mpr
      ⟨fun n => (hinv2_tail n).1, hgeom.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by split_ifs <;> positivity) (fun n => (hinv2_tail n).2)⟩
  exact ⟨hdom_prod.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hpt_sp p.1 p.2),
         hdom_prod.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hpt_col p.1 p.2)⟩

private lemma reindex_omega_m_45a (ℓ : ℤ) (F : ℕ → ℕ → ℕ → ℂ)
    (habs : Summable (fun q : ℕ × (ℕ × ℕ) => ‖F q.1 q.2.1 q.2.2‖)) :
    Summable (fun p : ℕ × ℕ => ‖∑ m ∈ Finset.range p.1, (omegaPhase ℓ) ^ p.1 * F m (p.1 - 1 - m) p.2‖) ∧
    (∑' p : ℕ × ℕ, ∑ m ∈ Finset.range p.1, (omegaPhase ℓ) ^ p.1 * F m (p.1 - 1 - m) p.2) =
      ∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑' q : ℕ × ℕ, (omegaPhase ℓ) ^ q.1 * F m q.1 q.2 := by
  let H : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) → ℂ := fun r =>
    if (r.2.1 + 1 + r.2.2.1, r.2.2.2) = r.1 then (omegaPhase ℓ) ^ (r.2.1 + 1 + r.2.2.1) * F r.2.1 r.2.2.1 r.2.2.2 else 0
  have hcol : ∀ q : ℕ × (ℕ × ℕ), HasSum (fun p : ℕ × ℕ => H (p, q))
      ((omegaPhase ℓ) ^ (q.1 + 1 + q.2.1) * F q.1 q.2.1 q.2.2) ∧
      HasSum (fun p : ℕ × ℕ => ‖H (p, q)‖) ‖F q.1 q.2.1 q.2.2‖ := fun q => by
    refine ⟨(hasSum_ite_eq (q.1 + 1 + q.2.1, q.2.2) _).congr_fun fun p => by
        dsimp [H]; by_cases h : p = (q.1 + 1 + q.2.1, q.2.2) <;> simp [h, eq_comm],
      (hasSum_ite_eq (q.1 + 1 + q.2.1, q.2.2) _).congr_fun fun p => by
        dsimp [H]; by_cases h : p = (q.1 + 1 + q.2.1, q.2.2)
        · simp [h, norm_pow, omegaPhase_norm]
        · simp [h, eq_comm]⟩
  have hswap_abs : Summable (fun r : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => ‖H (r.2, r.1)‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun q => (hcol q).2.summable, habs.congr fun q => ((hcol q).2.tsum_eq).symm⟩
  have hH_abs : Summable (fun r : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) => ‖H r‖) :=
    ((Equiv.prodComm (ℕ × (ℕ × ℕ)) (ℕ × ℕ)).summable_iff (f := fun r => ‖H r‖)).mp hswap_abs
  have hH_summ : Summable H := Summable.of_norm hH_abs
  have hH_swap : Summable (fun r : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => H (r.2, r.1)) := Summable.of_norm hswap_abs
  have hrow_eq : ∀ p : ℕ × ℕ, HasSum (fun q : ℕ × (ℕ × ℕ) => H (p, q))
      (∑ m ∈ Finset.range p.1, (omegaPhase ℓ) ^ p.1 * F m (p.1 - 1 - m) p.2) := fun ⟨n, x⟩ => by
    let S : Finset (ℕ × (ℕ × ℕ)) := (Finset.range n).image (fun m => (m, (n - 1 - m, x)))
    have hout : ∀ q : ℕ × (ℕ × ℕ), q ∉ S → H ((n, x), q) = 0 := fun q hq => by
      dsimp [H]; split_ifs with h
      · exfalso; apply hq; rw [Finset.mem_image]
        have h1 : q.1 + 1 + q.2.1 = n := congrArg Prod.fst h
        have h2 : q.2.2 = x := congrArg Prod.snd h
        refine ⟨q.1, Finset.mem_range.mpr (by omega), ?_⟩
        ext
        · rfl
        · dsimp; omega
        · exact h2.symm
      · rfl
    have hfin : (∑ q ∈ S, H ((n, x), q)) = ∑ m ∈ Finset.range n, (omegaPhase ℓ) ^ n * F m (n - 1 - m) x := by
      have hinj : Set.InjOn (fun m : ℕ => (m, (n - 1 - m, x))) ↑(Finset.range n) := fun _ _ _ _ h => congrArg Prod.fst h
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun m hm => by
        rw [Finset.mem_range] at hm
        dsimp [H]; simp [show m + 1 + (n - 1 - m) = n by omega]
    rw [← hfin]; exact hasSum_sum_of_ne_finset_zero hout
  have hrow_abs := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hH_abs
  have hp_abs : Summable (fun p : ℕ × ℕ => ‖∑ m ∈ Finset.range p.1, (omegaPhase ℓ) ^ p.1 * F m (p.1 - 1 - m) p.2‖) :=
    hrow_abs.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
      rw [← (hrow_eq p).tsum_eq]; exact norm_tsum_le_tsum_norm (hrow_abs.1 p)
  refine ⟨hp_abs, ?_⟩
  have hq_summ : Summable (fun q : ℕ × (ℕ × ℕ) => (omegaPhase ℓ) ^ (q.1 + 1 + q.2.1) * F q.1 q.2.1 q.2.2) :=
    Summable.of_norm (habs.congr fun q => by rw [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul])
  calc (∑' p : ℕ × ℕ, ∑ m ∈ Finset.range p.1, (omegaPhase ℓ) ^ p.1 * F m (p.1 - 1 - m) p.2)
      = ∑' p : ℕ × ℕ, ∑' q : ℕ × (ℕ × ℕ), H (p, q) := tsum_congr fun p => (hrow_eq p).tsum_eq.symm
    _ = ∑' r : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)), H r := (hH_summ.tsum_prod' (fun p => (hrow_eq p).summable)).symm
    _ = ∑' r : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ), H (r.2, r.1) := ((Equiv.prodComm (ℕ × (ℕ × ℕ)) (ℕ × ℕ)).tsum_eq H).symm
    _ = ∑' q : ℕ × (ℕ × ℕ), ∑' p : ℕ × ℕ, H (p, q) := hH_swap.tsum_prod' (fun q => (hcol q).1.summable)
    _ = ∑' q : ℕ × (ℕ × ℕ), (omegaPhase ℓ) ^ (q.1 + 1 + q.2.1) * F q.1 q.2.1 q.2.2 :=
        tsum_congr fun q => (hcol q).1.tsum_eq
    _ = ∑' m : ℕ, ∑' q : ℕ × ℕ, (omegaPhase ℓ) ^ (m + 1 + q.1) * F m q.1 q.2 :=
        hq_summ.tsum_prod' (fun m => hq_summ.comp_injective (Prod.mk_right_injective m))
    _ = ∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑' q : ℕ × ℕ, (omegaPhase ℓ) ^ q.1 * F m q.1 q.2 :=
        tsum_congr fun m => by rw [← tsum_mul_left]; exact tsum_congr fun q => by rw [pow_add, mul_assoc]

/-- **Exact Sparse Test 28b Twisted Conservation Law (`sparse_twisted_conservation_law_45a`):**
For EVERY `ℓ : ℤ`, `sparseTotalDefect ℓ + sparseAtomicFourierCoeff ℓ = sparseCutoffConst ℓ`! -/
private lemma sparse_twisted_conservation_law_45a (ℓ : ℤ) :
    sparseTotalDefect ℓ + sparseAtomicFourierCoeff ℓ = sparseCutoffConst ℓ := by
  have hsrc := killed_and_sparse_sources_l1_45a
  have heven := sources_even_zero_45a
  set Cℓ : ℝ := 47 + 47 * |dyadicFreq ℓ|
  have hE_abs := extCut_loss_abs_summable_45a ℓ
  -- Step 2: Reindex `∑_m ∑_k (A_*^k q_{m+1}^*)(x) = ∑_n ∑_{m < n} (A_*^{n-1-m} q_{m+1}^*)(x)` and Collatz counterpart!
  have hQ0_loss := sparseDiscPushIter_loss_sum_45a ℓ hsrc.2.2.1 heven.2.2.1
  have hQm_loss := fun m : ℕ => sparseDiscPushIter_loss_sum_45a ℓ (hsrc.2.2.2.2.2.2 m).2 (heven.2.2.2 m)
  have hloc_summ : ∀ m : ℕ, Summable (fun y : ℕ => |locSource m y|) ∧
      (∑' y : ℕ, |locSource m y|) = ∑ y ∈ Finset.range (3 ^ (m + 1)), |locSource m y| := fun m => by
    have hout : ∀ y : ℕ, y ∉ Finset.range (3 ^ (m + 1)) → |locSource m y| = 0 := fun y hy => by
      rw [Finset.mem_range] at hy; rw [locSource_eq_zero_of_ge (by omega), abs_zero]
    exact ⟨summable_of_ne_finset_zero hout, tsum_eq_sum hout⟩
  have hDm_loss := fun m : ℕ => discPushIter_loss_sum_45a ℓ (hloc_summ m).1 (fun x hx => locSource_eq_zero_of_even hx)
  -- Apply `reindex_omega_m_45a` to `sparseSourceSucc` and `locSource`!
  have hF_sp_abs : Summable (fun q : ℕ × (ℕ × ℕ) =>
      ‖if q.2.2 % 2 = 1 then (sparseDiscPushIter q.2.1 (sparseSourceSucc q.1) q.2.2 : ℂ) * dyadicPhase ℓ (q.2.2 : ℝ) * sparseTwistedLoss ℓ q.2.2 else 0‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun m => (hQm_loss m).1.congr fun q => by
          by_cases h : q.2 % 2 = 1
          · simp only [h, ↓reduceIte, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul]
          · simp [h],
       (hsrc.2.2.2.2.2.1.mul_left (50 * Cℓ)).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun m => by
         have h := (hQm_loss m).2.1
         refine le_trans (le_of_eq (tsum_congr fun q => ?_)) h
         by_cases hq : q.2 % 2 = 1
         · simp only [hq, ↓reduceIte, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul]
         · simp [hq]⟩
  have hF_col_abs : Summable (fun q : ℕ × (ℕ × ℕ) =>
      ‖if q.2.2 % 2 = 1 then (discPushIter q.2.1 (locSource q.1) q.2.2 : ℂ) * dyadicPhase ℓ (q.2.2 : ℝ) * twistedLoss ℓ q.2.2 else 0‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun m => (hDm_loss m).1.congr fun q => by
          by_cases h : q.2 % 2 = 1
          · simp only [h, ↓reduceIte, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul]
          · simp [h],
       (source_l1_summable.mul_left (4 * (1 + |dyadicFreq ℓ|))).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun m => by
         have h := (hDm_loss m).2.1; rw [(hloc_summ m).2] at h
         refine le_trans (le_of_eq (tsum_congr fun q => ?_)) h
         by_cases hq : q.2 % 2 = 1
         · simp only [hq, ↓reduceIte, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul]
         · simp [hq]⟩
  have hre_sp := reindex_omega_m_45a ℓ (fun m k x => if x % 2 = 1 then
      (sparseDiscPushIter k (sparseSourceSucc m) x : ℂ) * dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x else 0) hF_sp_abs
  have hre_col := reindex_omega_m_45a ℓ (fun m k x => if x % 2 = 1 then
      (discPushIter k (locSource m) x : ℂ) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0) hF_col_abs
  -- Step 3: Evaluate `∑_{x odd} (∑_n ω_ℓ^n b_n^*(x)) x^{i τ_ℓ} λ_ℓ^*(x)` and Collatz counterpart!
  have hb_sp_abs : Summable (fun p : ℕ × ℕ => ‖if p.2 % 2 = 1 then
      (omegaPhase ℓ) ^ p.1 * (sparseRecipDiff p.1 p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * sparseTwistedLoss ℓ p.2 else 0‖) :=
    ((hE_abs.1.add hQ0_loss.1).add hre_sp.1).of_nonneg_of_le (fun _ => norm_nonneg _) fun ⟨n, x⟩ => by
      by_cases hx : x % 2 = 1
      · simp only [hx, ↓reduceIte]
        rw [sparseRecipDiff_decomp_45a n x]
        have hrew : (omegaPhase ℓ) ^ n * (((extCut n x + sparseDiscPushIter n sparseQ0 x +
            ∑ m ∈ Finset.range n, sparseDiscPushIter (n - 1 - m) (sparseSourceSucc m) x : ℝ) : ℂ)) *
              dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x =
            ((omegaPhase ℓ) ^ n * (extCut n x : ℂ) * dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x +
             (omegaPhase ℓ) ^ n * (sparseDiscPushIter n sparseQ0 x : ℂ) * dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x) +
            ∑ m ∈ Finset.range n, (omegaPhase ℓ) ^ n * ((sparseDiscPushIter (n - 1 - m) (sparseSourceSucc m) x : ℂ) *
              dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x) := by
          simp only [Complex.ofReal_add, Complex.ofReal_sum]
          have hsum_eq : (omegaPhase ℓ) ^ n * (∑ m ∈ Finset.range n, (sparseDiscPushIter (n - 1 - m) (sparseSourceSucc m) x : ℂ)) *
                dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x =
              ∑ m ∈ Finset.range n, (omegaPhase ℓ) ^ n * ((sparseDiscPushIter (n - 1 - m) (sparseSourceSucc m) x : ℂ) *
                dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x) := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
          linear_combination hsum_eq
        rw [hrew]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      · simp [hx]
  have hb_col_abs : Summable (fun p : ℕ × ℕ => ‖if p.2 % 2 = 1 then
      (omegaPhase ℓ) ^ p.1 * (syrRecipDiff p.1 p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * twistedLoss ℓ p.2 else 0‖) :=
    (hE_abs.2.add hre_col.1).of_nonneg_of_le (fun _ => norm_nonneg _) fun ⟨n, x⟩ => by
      by_cases hx : x % 2 = 1
      · simp only [hx, ↓reduceIte]
        rw [syrRecipDiff_decomp n x]
        have hrew : (omegaPhase ℓ) ^ n * (((extCut n x + ∑ m ∈ Finset.range n, discPushIter (n - 1 - m) (locSource m) x : ℝ) : ℂ)) *
              dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x =
            (omegaPhase ℓ) ^ n * (extCut n x : ℂ) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x +
            ∑ m ∈ Finset.range n, (omegaPhase ℓ) ^ n * ((discPushIter (n - 1 - m) (locSource m) x : ℂ) *
              dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x) := by
          simp only [Complex.ofReal_add, Complex.ofReal_sum]
          have hsum_eq : (omegaPhase ℓ) ^ n * (∑ m ∈ Finset.range n, (discPushIter (n - 1 - m) (locSource m) x : ℂ)) *
                dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x =
              ∑ m ∈ Finset.range n, (omegaPhase ℓ) ^ n * ((discPushIter (n - 1 - m) (locSource m) x : ℂ) *
                dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x) := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
          linear_combination hsum_eq
        rw [hrew]; exact norm_add_le _ _
      · simp [hx]
  -- Split `sparseTotalDefect ℓ` and `twistedTotalDefectLim ℓ` into `1`-part + `b_n`-part, then subtract!
  have hs0_sp : Summable (fun x : ℕ => if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x else 0) := by
    have hinv2 : Summable (fun x : ℕ => Cℓ * (1 / (x : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left Cℓ
    refine Summable.of_norm (hinv2.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_)
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte, norm_mul, norm_div, norm_one, Complex.norm_natCast, dyadicPhase_norm, mul_one]
      calc 1 / (x : ℝ) * ‖sparseTwistedLoss ℓ x‖ ≤ 1 / (x : ℝ) * (Cℓ / (x : ℝ)) :=
            mul_le_mul_of_nonneg_left (sparse_attenuation_identity_45a ℓ hx).2.2 (by positivity)
        _ = Cℓ * (1 / (x : ℝ) ^ 2) := by ring
    · simp [hx]; positivity
  have hs0_col : Summable (fun x : ℕ => if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0) := by
    have hsh := (sparse_loss_diff_eq_neg_omega_push_45a ℓ hsrc.1).1
    have hdiff : Summable (fun x : ℕ => if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * (sparseTwistedLoss ℓ x - twistedLoss ℓ x) else 0) :=
      hsh.congr fun x => by
        by_cases hx : x % 2 = 1
        · unfold syrRecip; simp [hx, syrDensity_zero]
        · simp [hx]
    exact (hs0_sp.sub hdiff).congr fun x => by split_ifs <;> ring
  let Bsp : ℕ × ℕ → ℂ := fun p => if p.2 % 2 = 1 then
      (omegaPhase ℓ) ^ p.1 * (sparseRecipDiff p.1 p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * sparseTwistedLoss ℓ p.2 else 0
  let Bcol : ℕ × ℕ → ℂ := fun p => if p.2 % 2 = 1 then
      (omegaPhase ℓ) ^ p.1 * (syrRecipDiff p.1 p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * twistedLoss ℓ p.2 else 0
  have hsp_sw_abs : Summable (fun p : ℕ × ℕ => ‖Bsp (p.2, p.1)‖) :=
    ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ => ‖Bsp p‖)).mpr hb_sp_abs
  have hcol_sw_abs : Summable (fun p : ℕ × ℕ => ‖Bcol (p.2, p.1)‖) :=
    ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ => ‖Bcol p‖)).mpr hb_col_abs
  have hswap_sp : Summable (fun p : ℕ × ℕ => Bsp (p.2, p.1)) := Summable.of_norm hsp_sw_abs
  have hswap_col : Summable (fun p : ℕ × ℕ => Bcol (p.2, p.1)) := Summable.of_norm hcol_sw_abs
  have htot_sp : sparseTotalDefect ℓ =
      (∑' x : ℕ, if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x else 0) +
      (∑' p : ℕ × ℕ, Bsp p) := by
    have hr := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hsp_sw_abs
    have hx_sum : Summable (fun x : ℕ => ∑' n : ℕ, Bsp (n, x)) :=
      Summable.of_norm (hr.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => norm_tsum_le_tsum_norm (hr.1 x))
    have hts_swap : (∑' x : ℕ, ∑' n : ℕ, Bsp (n, x)) = ∑' p : ℕ × ℕ, Bsp p := by
      calc _ = ∑' p : ℕ × ℕ, Bsp (p.2, p.1) :=
              (hswap_sp.tsum_prod' (fun x => hswap_sp.comp_injective (Prod.mk_right_injective x))).symm
        _ = ∑' p : ℕ × ℕ, Bsp p := (Equiv.prodComm ℕ ℕ).tsum_eq Bsp
    rw [← hts_swap, ← hs0_sp.tsum_add hx_sum]
    unfold sparseTotalDefect sparseTwistedTrace
    refine tsum_congr fun x => ?_
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte]
      have hpull : (1 / (x : ℂ)) * (∑' n : ℕ, (omegaPhase ℓ) ^ n * ((sparseDensity (n + 1) x - sparseDensity n x : ℝ) : ℂ)) *
            dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x =
          ∑' n : ℕ, Bsp (n, x) := by
        rw [← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_right]
        refine tsum_congr fun n => ?_
        dsimp only [Bsp]
        rw [sparseRecipDiff_eq_density_diff_45a]; simp only [hx, ↓reduceIte]; push_cast; ring
      linear_combination hpull
    · simp only [hx, ↓reduceIte, zero_add]
      exact (hasSum_zero.congr_fun fun n => by dsimp only [Bsp]; simp [hx]).tsum_eq.symm
  have htot_col : twistedTotalDefectLim ℓ =
      (∑' x : ℕ, if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0) +
      (∑' p : ℕ × ℕ, Bcol p) := by
    have hr := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hcol_sw_abs
    have hx_sum : Summable (fun x : ℕ => ∑' n : ℕ, Bcol (n, x)) :=
      Summable.of_norm (hr.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => norm_tsum_le_tsum_norm (hr.1 x))
    have hts_swap : (∑' x : ℕ, ∑' n : ℕ, Bcol (n, x)) = ∑' p : ℕ × ℕ, Bcol p := by
      calc _ = ∑' p : ℕ × ℕ, Bcol (p.2, p.1) :=
              (hswap_col.tsum_prod' (fun x => hswap_col.comp_injective (Prod.mk_right_injective x))).symm
        _ = ∑' p : ℕ × ℕ, Bcol p := (Equiv.prodComm ℕ ℕ).tsum_eq Bcol
    rw [← hts_swap, ← hs0_col.tsum_add hx_sum]
    unfold twistedTotalDefectLim twistedTrace
    refine tsum_congr fun x => ?_
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte]
      have hpull : (1 / (x : ℂ)) * (∑' n : ℕ, (omegaPhase ℓ) ^ n * ((syrDensity (n + 1) x - syrDensity n x : ℝ) : ℂ)) *
            dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x =
          ∑' n : ℕ, Bcol (n, x) := by
        rw [← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_right]
        refine tsum_congr fun n => ?_
        dsimp only [Bcol]
        unfold syrRecipDiff syrDiff; simp only [hx, ↓reduceIte]; push_cast; ring
      linear_combination hpull
    · simp only [hx, ↓reduceIte, zero_add]
      exact (hasSum_zero.congr_fun fun n => by dsimp only [Bcol]; simp [hx]).tsum_eq.symm
  -- Step 4: Expand the `b_n^*` and `b_n` sums into `E_n` + `q_0^*` + `q_{m+1}^*` vs `E_n` + `D_m`!
  have hb_sp_exp : (∑' p : ℕ × ℕ, Bsp p) =
      (∑' p : ℕ × ℕ, if p.2 % 2 = 1 then (omegaPhase ℓ) ^ p.1 * (extCut p.1 p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * sparseTwistedLoss ℓ p.2 else 0) +
      (∑' z : ℕ, if z % 2 = 1 then (sparseQ0 z : ℂ) * (dyadicPhase ℓ (z : ℝ) - sparseSourceLimit ℓ z) else 0) +
      (∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑' z : ℕ, if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * (dyadicPhase ℓ (z : ℝ) - sparseSourceLimit ℓ z) else 0) := by
    have h1 := (Summable.of_norm hE_abs.1).tsum_add (Summable.of_norm hQ0_loss.1)
    have h2 := ((Summable.of_norm hE_abs.1).add (Summable.of_norm hQ0_loss.1)).tsum_add (Summable.of_norm hre_sp.1)
    have hre_inner : (∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑' z : ℕ, if z % 2 = 1 then
        (sparseSourceSucc m z : ℂ) * (dyadicPhase ℓ (z : ℝ) - sparseSourceLimit ℓ z) else 0) =
        ∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑' q : ℕ × ℕ, (omegaPhase ℓ) ^ q.1 *
          (if q.2 % 2 = 1 then (sparseDiscPushIter q.1 (sparseSourceSucc m) q.2 : ℂ) * dyadicPhase ℓ (q.2 : ℝ) * sparseTwistedLoss ℓ q.2 else 0) :=
      tsum_congr fun m => by
        congr 1; rw [← (hQm_loss m).2.2]
        exact tsum_congr fun q => by split_ifs <;> ring
    rw [hre_inner, ← hre_sp.2, ← hQ0_loss.2.2, ← h1, ← h2]
    refine tsum_congr fun ⟨n, x⟩ => ?_
    dsimp only [Bsp]
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte]
      rw [sparseRecipDiff_decomp_45a n x]; simp only [Complex.ofReal_add, Complex.ofReal_sum]
      have hs_eq : (omegaPhase ℓ) ^ n * (∑ m ∈ Finset.range n, (sparseDiscPushIter (n - 1 - m) (sparseSourceSucc m) x : ℂ)) *
            dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x =
          ∑ m ∈ Finset.range n, (omegaPhase ℓ) ^ n * ((sparseDiscPushIter (n - 1 - m) (sparseSourceSucc m) x : ℂ) *
            dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      linear_combination hs_eq
    · simp [hx]
  have hb_col_exp : (∑' p : ℕ × ℕ, Bcol p) =
      (∑' p : ℕ × ℕ, if p.2 % 2 = 1 then (omegaPhase ℓ) ^ p.1 * (extCut p.1 p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * twistedLoss ℓ p.2 else 0) +
      (∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑' z : ℕ, if z % 2 = 1 then
        (locSource m z : ℂ) * (dyadicPhase ℓ (z : ℝ) - if IsDivergentOrbit z then (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight z) else 0) else 0) := by
    have hre_inner : (∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑' z : ℕ, if z % 2 = 1 then
        (locSource m z : ℂ) * (dyadicPhase ℓ (z : ℝ) - if IsDivergentOrbit z then (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight z) else 0) else 0) =
        ∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑' q : ℕ × ℕ, (omegaPhase ℓ) ^ q.1 *
          (if q.2 % 2 = 1 then (discPushIter q.1 (locSource m) q.2 : ℂ) * dyadicPhase ℓ (q.2 : ℝ) * twistedLoss ℓ q.2 else 0) :=
      tsum_congr fun m => by
        congr 1; rw [← (hDm_loss m).2.2]
        exact tsum_congr fun q => by split_ifs <;> ring
    rw [hre_inner, ← hre_col.2, ← (Summable.of_norm hE_abs.2).tsum_add (Summable.of_norm hre_col.1)]
    refine tsum_congr fun ⟨n, x⟩ => ?_
    dsimp only [Bcol]
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte]
      rw [syrRecipDiff_decomp n x]; simp only [Complex.ofReal_add, Complex.ofReal_sum]
      have hs_eq : (omegaPhase ℓ) ^ n * (∑ m ∈ Finset.range n, (discPushIter (n - 1 - m) (locSource m) x : ℂ)) *
            dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x =
          ∑ m ∈ Finset.range n, (omegaPhase ℓ) ^ n * ((discPushIter (n - 1 - m) (locSource m) x : ℂ) *
            dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      linear_combination hs_eq
    · simp [hx]
  -- Step 5: Exact `E_m` cancellation!
  -- `∑_m ω_ℓ^m ∑_{x odd} E_m(x) x^{i τ_ℓ} (λ_ℓ^*(x) - λ_ℓ(x)) = -∑_m ω_ℓ^{m+1} ∑_{z odd} (sparseSourceSucc m z - locSource m z) z^{i τ_ℓ}`!
  have hE_diff : (∑' p : ℕ × ℕ, if p.2 % 2 = 1 then (omegaPhase ℓ) ^ p.1 * (extCut p.1 p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * sparseTwistedLoss ℓ p.2 else 0) -
      (∑' p : ℕ × ℕ, if p.2 % 2 = 1 then (omegaPhase ℓ) ^ p.1 * (extCut p.1 p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * twistedLoss ℓ p.2 else 0) =
      -∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑' z : ℕ, if z % 2 = 1 then
        ((rayShiftPush (extCut m) z - rayOutPush (extCut m) z : ℝ) : ℂ) * dyadicPhase ℓ (z : ℝ) else 0 := by
    rw [← (Summable.of_norm hE_abs.1).tsum_sub (Summable.of_norm hE_abs.2)]
    have hsub_summ : Summable (fun p : ℕ × ℕ =>
        (if p.2 % 2 = 1 then (omegaPhase ℓ) ^ p.1 * (extCut p.1 p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * sparseTwistedLoss ℓ p.2 else 0) -
        (if p.2 % 2 = 1 then (omegaPhase ℓ) ^ p.1 * (extCut p.1 p.2 : ℂ) * dyadicPhase ℓ (p.2 : ℝ) * twistedLoss ℓ p.2 else 0)) :=
      (Summable.of_norm hE_abs.1).sub (Summable.of_norm hE_abs.2)
    rw [hsub_summ.tsum_prod' (fun m => hsub_summ.comp_injective (Prod.mk_right_injective m)), ← tsum_neg]
    refine tsum_congr fun m => ?_
    have hsh := (sparse_loss_diff_eq_neg_omega_push_45a ℓ (hsrc.2.2.2.1 m).1).2.2
    calc (∑' x : ℕ, ((if x % 2 = 1 then (omegaPhase ℓ) ^ m * (extCut m x : ℂ) * dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x else 0) -
            (if x % 2 = 1 then (omegaPhase ℓ) ^ m * (extCut m x : ℂ) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0)))
        = (omegaPhase ℓ) ^ m * ∑' x : ℕ, if x % 2 = 1 then (extCut m x : ℂ) * dyadicPhase ℓ (x : ℝ) * (sparseTwistedLoss ℓ x - twistedLoss ℓ x) else 0 := by
          rw [← tsum_mul_left]; exact tsum_congr fun x => by split_ifs <;> ring
      _ = (omegaPhase ℓ) ^ m * (-omegaPhase ℓ * ∑' y : ℕ, if y % 2 = 1 then
            ((rayShiftPush (extCut m) y - rayOutPush (extCut m) y : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ) else 0) := by rw [hsh]
      _ = -((omegaPhase ℓ) ^ (m + 1) * ∑' y : ℕ, if y % 2 = 1 then
            ((rayShiftPush (extCut m) y - rayOutPush (extCut m) y : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ) else 0) := by rw [pow_succ]; ring
  -- Step 6: Split `q_0^*` and `q_{m+1}^*` and `D_m` differences into Mellin pairing minus atomic Fourier transform!
  have hQ0_split : (∑' z : ℕ, if z % 2 = 1 then (sparseQ0 z : ℂ) * (dyadicPhase ℓ (z : ℝ) - sparseSourceLimit ℓ z) else 0) =
      sparseQ0Mellin ℓ - ∑' z : ℕ, if z % 2 = 1 then (sparseQ0 z : ℂ) * sparseSourceLimit ℓ z else 0 := by
    have hs1 : Summable (fun z : ℕ => if z % 2 = 1 then (sparseQ0 z : ℂ) * dyadicPhase ℓ (z : ℝ) else 0) :=
      Summable.of_norm (hsrc.2.2.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by split_ifs <;> simp [dyadicPhase_norm])
    have hs2 : Summable (fun z : ℕ => if z % 2 = 1 then (sparseQ0 z : ℂ) * sparseSourceLimit ℓ z else 0) :=
      Summable.of_norm (hsrc.2.2.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
        split_ifs with hz
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (sparse_orbit_loss_telescope_45a ℓ hz).2.2.2
        · simp)
    unfold sparseQ0Mellin; rw [← hs1.tsum_sub hs2]
    refine tsum_congr fun z => by split_ifs <;> ring
  have hm_sp_split : ∀ m : ℕ,
      (∑' z : ℕ, if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * (dyadicPhase ℓ (z : ℝ) - sparseSourceLimit ℓ z) else 0) =
      (∑' z : ℕ, if z % 2 = 1 then (locSource m z : ℂ) * dyadicPhase ℓ (z : ℝ) else 0) +
      (∑' z : ℕ, if z % 2 = 1 then ((rayShiftPush (extCut m) z - rayOutPush (extCut m) z : ℝ) : ℂ) * dyadicPhase ℓ (z : ℝ) else 0) -
      (∑' z : ℕ, if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * sparseSourceLimit ℓ z else 0) := fun m => by
    have hsm := (hsrc.2.2.2.2.2.2 m).2
    have hs1 : Summable (fun z : ℕ => if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * dyadicPhase ℓ (z : ℝ) else 0) :=
      Summable.of_norm (hsm.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by split_ifs <;> simp [dyadicPhase_norm])
    have hs2 : Summable (fun z : ℕ => if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * sparseSourceLimit ℓ z else 0) :=
      Summable.of_norm (hsm.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
        split_ifs with hz
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (sparse_orbit_loss_telescope_45a ℓ hz).2.2.2
        · simp)
    have hsD : Summable (fun z : ℕ => if z % 2 = 1 then (locSource m z : ℂ) * dyadicPhase ℓ (z : ℝ) else 0) :=
      Summable.of_norm ((hloc_summ m).1.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by split_ifs <;> simp [dyadicPhase_norm])
    have hsR := (sparse_loss_diff_eq_neg_omega_push_45a ℓ (hsrc.2.2.2.1 m).1).2.1
    rw [← hsD.tsum_add hsR]
    have hsum_eq : (∑' z : ℕ, ((if z % 2 = 1 then (locSource m z : ℂ) * dyadicPhase ℓ (z : ℝ) else 0) +
          (if z % 2 = 1 then ((rayShiftPush (extCut m) z - rayOutPush (extCut m) z : ℝ) : ℂ) * dyadicPhase ℓ (z : ℝ) else 0))) =
        ∑' z : ℕ, if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * dyadicPhase ℓ (z : ℝ) else 0 :=
      tsum_congr fun z => by unfold sparseSourceSucc; split_ifs <;> push_cast <;> ring
    rw [hsum_eq, ← hs1.tsum_sub hs2]
    refine tsum_congr fun z => by split_ifs <;> ring
  have hm_col_split : ∀ m : ℕ,
      (∑' z : ℕ, if z % 2 = 1 then (locSource m z : ℂ) *
        (dyadicPhase ℓ (z : ℝ) - if IsDivergentOrbit z then (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight z) else 0) else 0) =
      (∑' z : ℕ, if z % 2 = 1 then (locSource m z : ℂ) * dyadicPhase ℓ (z : ℝ) else 0) -
      (∑ z ∈ Finset.range (3 ^ (m + 1)), if z % 2 = 1 ∧ IsDivergentOrbit z then
        ((locSource m z * rDiscInf z : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight z) else 0) := fun m => by
    have hsD : Summable (fun z : ℕ => if z % 2 = 1 then (locSource m z : ℂ) * dyadicPhase ℓ (z : ℝ) else 0) :=
      Summable.of_norm ((hloc_summ m).1.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by split_ifs <;> simp [dyadicPhase_norm])
    have hsA : Summable (fun z : ℕ => if z % 2 = 1 then (locSource m z : ℂ) *
        (if IsDivergentOrbit z then (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight z) else 0) else 0) :=
      Summable.of_norm ((hloc_summ m).1.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
        split_ifs
        · rw [norm_mul, norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rDiscInf_nonneg z)]
          exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
        · simp
        · simp)
    have hfinA : (∑' z : ℕ, if z % 2 = 1 then (locSource m z : ℂ) *
        (if IsDivergentOrbit z then (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight z) else 0) else 0) =
        ∑ z ∈ Finset.range (3 ^ (m + 1)), if z % 2 = 1 ∧ IsDivergentOrbit z then
          ((locSource m z * rDiscInf z : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight z) else 0 := by
      rw [tsum_eq_sum (s := Finset.range (3 ^ (m + 1))) fun z hz => by
        rw [Finset.mem_range] at hz; rw [locSource_eq_zero_of_ge (by omega)]; simp]
      refine Finset.sum_congr rfl fun z _ => by by_cases h1 : z % 2 = 1 <;> by_cases h2 : IsDivergentOrbit z <;> simp [h1, h2, mul_assoc]
    rw [← hfinA, ← hsD.tsum_sub hsA]
    refine tsum_congr fun z => by split_ifs <;> ring
  -- Summability over `m` for the 4 pieces!
  have hgeom_m : Summable (fun m : ℕ => 2 * (300 * (2 / (3 : ℝ) ^ ((31 : ℝ) / 32)) ^ m)) := by
    have hbase : 2 / (3 : ℝ) ^ ((31 : ℝ) / 32) < 1 := by
      have h1 : (2 : ℝ) ^ (32 : ℕ) < (3 : ℝ) ^ (31 : ℕ) := by norm_num
      have h2 : (2 : ℝ) < (3 : ℝ) ^ ((31 : ℝ) / 32) := by
        have hr : ((3 : ℝ) ^ ((31 : ℝ) / 32)) ^ (32 : ℕ) = (3 : ℝ) ^ (31 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        by_contra hle; push Not at hle
        have := pow_le_pow_left₀ (by positivity) hle 32; rw [hr] at this; linarith
      rw [div_lt_one (by positivity)]; exact h2
    exact ((summable_geometric_of_lt_one (by positivity) hbase).mul_left 300).mul_left 2
  have hs_mD : Summable (fun m : ℕ => (omegaPhase ℓ) ^ (m + 1) * ∑' z : ℕ, if z % 2 = 1 then (locSource m z : ℂ) * dyadicPhase ℓ (z : ℝ) else 0) :=
    Summable.of_norm (source_l1_summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
      rw [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul, ← (hloc_summ m).2]
      have h1 : Summable (fun z : ℕ => ‖if z % 2 = 1 then (locSource m z : ℂ) * dyadicPhase ℓ (z : ℝ) else 0‖) :=
        (hloc_summ m).1.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by split_ifs <;> simp [dyadicPhase_norm]
      exact (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_tsum (fun z => by split_ifs <;> simp [dyadicPhase_norm]) (hloc_summ m).1))
  have hs_mR : Summable (fun m : ℕ => (omegaPhase ℓ) ^ (m + 1) * ∑' z : ℕ, if z % 2 = 1 then
      ((rayShiftPush (extCut m) z - rayOutPush (extCut m) z : ℝ) : ℂ) * dyadicPhase ℓ (z : ℝ) else 0) :=
    Summable.of_norm (hgeom_m.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
      rw [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul]
      have hsh := rayShiftPush_l1_le_45a (hsrc.2.2.2.1 m).1
      have hout := rayOutPush_l1_le_45a (hsrc.2.2.2.1 m).1
      have hs_abs : Summable (fun z : ℕ => ‖if z % 2 = 1 then ((rayShiftPush (extCut m) z - rayOutPush (extCut m) z : ℝ) : ℂ) * dyadicPhase ℓ (z : ℝ) else 0‖) :=
        (hsh.1.add hout.1).of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
          split_ifs
          · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact abs_sub _ _
          · simp; positivity
      calc _ ≤ ∑' z : ℕ, (|rayShiftPush (extCut m) z| + |rayOutPush (extCut m) z|) :=
            (norm_tsum_le_tsum_norm hs_abs).trans (hs_abs.tsum_le_tsum (fun z => by
              split_ifs
              · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact abs_sub _ _
              · simp; positivity) (hsh.1.add hout.1))
        _ = (∑' z : ℕ, |rayShiftPush (extCut m) z|) + (∑' z : ℕ, |rayOutPush (extCut m) z|) := hsh.1.tsum_add hout.1
        _ ≤ _ := by linarith [hsh.2, hout.2, (hsrc.2.2.2.1 m).2])
  have hs_mAsp : Summable (fun m : ℕ => (omegaPhase ℓ) ^ (m + 1) * ∑' z : ℕ, if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * sparseSourceLimit ℓ z else 0) :=
    Summable.of_norm (hsrc.2.2.2.2.2.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
      rw [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul]
      have hsm := (hsrc.2.2.2.2.2.2 m).2
      have h1 : Summable (fun z : ℕ => ‖if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * sparseSourceLimit ℓ z else 0‖) :=
        hsm.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
          split_ifs with hz
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (sparse_orbit_loss_telescope_45a ℓ hz).2.2.2
          · simp
      exact (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_tsum (fun z => by
        split_ifs with hz
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (sparse_orbit_loss_telescope_45a ℓ hz).2.2.2
        · simp) hsm))
  have hs_mAcol : Summable (fun m : ℕ => (omegaPhase ℓ) ^ (m + 1) * ∑ z ∈ Finset.range (3 ^ (m + 1)),
      if z % 2 = 1 ∧ IsDivergentOrbit z then ((locSource m z * rDiscInf z : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight z) else 0) :=
    Summable.of_norm (source_l1_summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
      rw [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      split_ifs
      · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (rDiscInf_nonneg z)]
        exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
      · simp)
  have hatom_col : atomicFourierCoeff ℓ =
      ∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑ z ∈ Finset.range (3 ^ (m + 1)),
        if z % 2 = 1 ∧ IsDivergentOrbit z then ((locSource m z * rDiscInf z : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight z) else 0 := by
    unfold atomicFourierCoeff
    refine tsum_congr fun m => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with h
    · rw [atomicPhase_cPhase_eq_45a ℓ m]; ring
    · simp
  have hm_sp_tot : (∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑' z : ℕ, if z % 2 = 1 then
      (sparseSourceSucc m z : ℂ) * (dyadicPhase ℓ (z : ℝ) - sparseSourceLimit ℓ z) else 0) =
      (∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑' z : ℕ, if z % 2 = 1 then (locSource m z : ℂ) * dyadicPhase ℓ (z : ℝ) else 0) +
      (∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑' z : ℕ, if z % 2 = 1 then ((rayShiftPush (extCut m) z - rayOutPush (extCut m) z : ℝ) : ℂ) * dyadicPhase ℓ (z : ℝ) else 0) -
      (∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑' z : ℕ, if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * sparseSourceLimit ℓ z else 0) := by
    rw [← hs_mD.tsum_add hs_mR, ← (hs_mD.add hs_mR).tsum_sub hs_mAsp]
    refine tsum_congr fun m => by rw [hm_sp_split m]; ring
  have hm_col_tot : (∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑' z : ℕ, if z % 2 = 1 then
      (locSource m z : ℂ) * (dyadicPhase ℓ (z : ℝ) - if IsDivergentOrbit z then (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight z) else 0) else 0) =
      (∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑' z : ℕ, if z % 2 = 1 then (locSource m z : ℂ) * dyadicPhase ℓ (z : ℝ) else 0) -
      atomicFourierCoeff ℓ := by
    rw [hatom_col, ← hs_mD.tsum_sub hs_mAcol]
    refine tsum_congr fun m => by rw [hm_col_split m]; ring
  -- Step 7: Combine everything with Wave 40A's `twistedCutoffConst ℓ = twistedTotalDefectLim ℓ + atomicFourierCoeff ℓ`!
  have h1_diff : (∑' x : ℕ, if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * sparseTwistedLoss ℓ x else 0) -
      (∑' x : ℕ, if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0) =
      -omegaPhase ℓ * sparseQ0Mellin ℓ := by
    have hshift := (sparseCutoffConst_shift_and_zero_45a ℓ).1
    unfold sparseCutoffConst twistedCutoffConst at hshift
    linear_combination hshift
  have hcons40 := (twisted_mellin_telescoping_and_conservation_law.2.1 ℓ).2
  have hcut := (sparseCutoffConst_shift_and_zero_45a ℓ).1
  unfold sparseAtomicFourierCoeff
  linear_combination htot_sp - htot_col + hb_sp_exp - hb_col_exp + hE_diff + hQ0_split + hm_sp_tot - hm_col_tot + h1_diff - hcons40 - hcut

/-- Fate-1 real weight `h_0(z) = 1_{∃ k, U^k z ∈ R} * rDiscProd z k₀ * sparseRayRInf j`. -/
private noncomputable def fate1Harmonic_45a (z : ℕ) : ℝ :=
  if h : ∃ k : ℕ, syrOdd z k ∈ sparseRay then
    let k₀ := Nat.find h
    let j := Classical.choose (Nat.find_spec h)
    rDiscProd z k₀ * sparseRayRInf j
  else 0

private lemma fate1Harmonic_spec_45a :
    (∀ z : ℕ, 0 ≤ fate1Harmonic_45a z ∧ fate1Harmonic_45a z ≤ 1) ∧
    (∀ j : ℕ, fate1Harmonic_45a (test28Ray j) = sparseRayRInf j) ∧
    (∀ (f : ℕ → ℝ), (Summable fun x : ℕ => |f x|) → (∀ x, x % 2 ≠ 1 → f x = 0) →
      (∑' z : ℕ, f z * fate1Harmonic_45a z) =
        ∑' j : ℕ, (∑' k : ℕ, killedDiscPushIter k f (test28Ray j)) * sparseRayRInf j) := by
  have hQ_pos : 0 < test28RayQ := lt_trans (by unfold test28H test28B test28N; norm_num)
    test28_ray_properties_and_non_repetition.2.2.2.2.2.1
  have hRinf_bd : ∀ j : ℕ, 0 ≤ sparseRayRInf j ∧ sparseRayRInf j ≤ 1 := fun j => by
    have hlb := (sparseRayFlux_pos_lower_bound_45a.2.2.1 j).1
    have hmono : Monotone (fun k : ℕ => (test28Ray k : ℝ) / test28W k) :=
      monotone_nat_of_le_succ fun k => by
        have hstep := (sparseRayFlux_pos_lower_bound_45a.2.2.1 k).2
        unfold sparseRayRInf at hstep
        have hbd := sparseRDisc_bounds_45a (test28_ray_properties_and_non_repetition.2.2.1 k).2.2.2.2.1
        have hpos1 : 0 < (test28Ray (k + 1) : ℝ) / test28W (k + 1) := by
          have hr_pos : (0 : ℝ) < (test28Ray (k + 1) : ℝ) := by
            have := (test28_ray_properties_and_non_repetition.2.2.1 (k + 1)).2.2.2.2.1
            exact_mod_cast (show 0 < test28Ray (k + 1) by omega)
          have hW_pos : 0 < test28W (k + 1) := by
            have h1 := (test28_ray_properties_and_non_repetition.2.1 (k + 1)).1
            have h2 : (0 : ℝ) < (1 + ((k + 1 : ℕ) : ℝ) / (test28N : ℝ)) ^ test28PExp := by unfold test28N test28PExp; positivity
            linarith
          exact div_pos hr_pos hW_pos
        have heq : (test28Ray k : ℝ) / test28W k = sparseRDisc (test28Ray k) * ((test28Ray (k + 1) : ℝ) / test28W (k + 1)) := by
          have := congrArg (· * test28RayQ) hstep
          field_simp [hQ_pos.ne'] at this ⊢; linarith
        rw [heq]; exact mul_le_of_le_one_left hpos1.le hbd.2.1.le
    refine ⟨le_trans (by positivity) hlb, ?_⟩
    unfold sparseRayRInf; rw [div_le_one hQ_pos]
    exact ge_of_tendsto test28_ray_properties_and_non_repetition.2.2.2.2.1 (eventually_atTop.mpr ⟨j, fun k hk => hmono hk⟩)
  have hbd : ∀ z : ℕ, 0 ≤ fate1Harmonic_45a z ∧ fate1Harmonic_45a z ≤ 1 := fun z => by
    unfold fate1Harmonic_45a
    split_ifs with h
    · exact ⟨mul_nonneg (rDiscProd_bounds_45a _ _).1 (hRinf_bd _).1,
        (mul_le_of_le_one_left (hRinf_bd _).1 (rDiscProd_bounds_45a _ _).2).trans (hRinf_bd _).2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hon_ray : ∀ j : ℕ, fate1Harmonic_45a (test28Ray j) = sparseRayRInf j := fun j => by
    unfold fate1Harmonic_45a
    have hex : ∃ k : ℕ, syrOdd (test28Ray j) k ∈ sparseRay := ⟨0, j, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hk0 : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex ⟨j, rfl⟩)
    have hch : Classical.choose (Nat.find_spec hex) = j := by
      have hspec := Classical.choose_spec (Nat.find_spec hex)
      have h0 : syrOdd (test28Ray j) (Nat.find hex) = test28Ray j := by rw [hk0]; rfl
      exact test28Ray_inj_45a (hspec.trans h0)
    rw [hch]
    have hr0 : rDiscProd (test28Ray j) (Nat.find hex) = 1 := by rw [hk0]; simp [rDiscProd]
    rw [hr0, one_mul]
  -- Exact adjoint identity via `pushIter_eq_tsum_45a`:
  -- For fixed `z`, `∑'_{j, k} 1_{∀ i < k, U^i z ∉ R ∧ U^k z = r_j} rDiscProd z k * sparseRayRInf j = fate1Harmonic_45a z`!
  refine ⟨hbd, hon_ray, fun f hf hodd => ?_⟩
  let G : (ℕ × ℕ) × ℕ → ℝ := fun r =>
    let j := r.1.1; let k := r.1.2; let z := r.2
    if z % 2 = 1 ∧ (∀ i < k, syrOdd z i ∉ sparseRay) ∧ syrOdd z k = test28Ray j then
      rDiscProd z k * f z * sparseRayRInf j
    else 0
  have hcol_z : ∀ z : ℕ,
      HasSum (fun q : ℕ × ℕ => G (q, z)) (f z * fate1Harmonic_45a z) ∧
      HasSum (fun q : ℕ × ℕ => |G (q, z)|) (|f z| * fate1Harmonic_45a z) := by
    intro z
    by_cases hzo : z % 2 = 1
    · by_cases hhit : ∃ k : ℕ, syrOdd z k ∈ sparseRay
      · set k₀ := Nat.find hhit
        set j₀ := Classical.choose (Nat.find_spec hhit)
        have hj₀ : test28Ray j₀ = syrOdd z k₀ := Classical.choose_spec (Nat.find_spec hhit)
        have huniq : ∀ q : ℕ × ℕ,
            (z % 2 = 1 ∧ (∀ i < q.2, syrOdd z i ∉ sparseRay) ∧ syrOdd z q.2 = test28Ray q.1) ↔ q = (j₀, k₀) := by
          intro ⟨j, k⟩
          constructor
          · rintro ⟨_, hbefore, hhit_k⟩
            have hle1 : k₀ ≤ k := Nat.find_min' hhit ⟨j, hhit_k.symm⟩
            have hle2 : k ≤ k₀ := by
              by_contra hlt; push Not at hlt
              exact hbefore k₀ hlt (Nat.find_spec hhit)
            have hk_eq : k = k₀ := by omega
            subst hk_eq
            have hj_eq : j = j₀ := test28Ray_inj_45a (hhit_k.symm.trans hj₀.symm)
            exact Prod.ext hj_eq rfl
          · rintro hq
            have hj : j = j₀ := congrArg Prod.fst hq
            have hk : k = k₀ := congrArg Prod.snd hq
            subst hj; subst hk
            exact ⟨hzo, fun i hi => Nat.find_min hhit hi, hj₀.symm⟩
        have hval : fate1Harmonic_45a z = rDiscProd z k₀ * sparseRayRInf j₀ := by
          unfold fate1Harmonic_45a; simp only [hhit, ↓reduceDIte]; rfl
        have hpt : ∀ q : ℕ × ℕ, G (q, z) = if q = (j₀, k₀) then f z * fate1Harmonic_45a z else 0 := fun q => by
          dsimp only [G]
          by_cases hq : q = (j₀, k₀)
          · subst hq
            have hcond : z % 2 = 1 ∧ (∀ i < k₀, syrOdd z i ∉ sparseRay) ∧ syrOdd z k₀ = test28Ray j₀ :=
              (huniq (j₀, k₀)).mpr rfl
            rw [ite_eq_left_iff.mpr fun h => False.elim (h hcond), ite_eq_left_iff.mpr fun h => False.elim (h rfl), hval]
            ring
          · have hnc : ¬ (z % 2 = 1 ∧ (∀ i < q.2, syrOdd z i ∉ sparseRay) ∧ syrOdd z q.2 = test28Ray q.1) :=
              fun hc => hq ((huniq q).mp hc)
            simp only [hq, hnc, ↓reduceIte]
        refine ⟨(hasSum_ite_eq (j₀, k₀) _).congr_fun fun q => hpt q,
          (hasSum_ite_eq (j₀, k₀) _).congr_fun fun q => by
            rw [hpt q]; split_ifs
            · rw [abs_mul, abs_of_nonneg (hbd z).1]
            · simp⟩
      · have h0 : fate1Harmonic_45a z = 0 := by unfold fate1Harmonic_45a; simp [hhit]
        have hpt : ∀ q : ℕ × ℕ, G (q, z) = 0 := fun q => by
          dsimp [G]
          by_cases h : z % 2 = 1 ∧ (∀ i < q.2, syrOdd z i ∉ sparseRay) ∧ syrOdd z q.2 = test28Ray q.1
          · exfalso; exact hhit ⟨q.2, q.1, h.2.2.symm⟩
          · simp [h]
        rw [h0, mul_zero, mul_zero]
        exact ⟨hasSum_zero.congr_fun fun q => hpt q, hasSum_zero.congr_fun fun q => by rw [hpt q, abs_zero]⟩
    · have hf0 : f z = 0 := hodd z hzo
      have hpt : ∀ q : ℕ × ℕ, G (q, z) = 0 := fun q => by dsimp [G]; simp [hzo]
      rw [hf0, abs_zero, zero_mul]
      exact ⟨hasSum_zero.congr_fun fun q => hpt q, hasSum_zero.congr_fun fun q => by rw [hpt q, abs_zero]⟩
  have hswap_abs : Summable (fun r : ℕ × (ℕ × ℕ) => |G (r.2, r.1)|) :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun z => (hcol_z z).2.summable,
       (hf.of_nonneg_of_le (fun z => mul_nonneg (abs_nonneg _) (hbd z).1)
         (fun z => mul_le_of_le_one_right (abs_nonneg _) (hbd z).2)).congr fun z => ((hcol_z z).2.tsum_eq).symm⟩
  have hG_abs : Summable (fun r : (ℕ × ℕ) × ℕ => |G r|) :=
    ((Equiv.prodComm ℕ (ℕ × ℕ)).summable_iff (f := fun r => |G r|)).mp hswap_abs
  have hG_summ : Summable G := Summable.of_abs hG_abs
  have hG_swap : Summable (fun r : ℕ × (ℕ × ℕ) => G (r.2, r.1)) := Summable.of_abs hswap_abs
  have hrow_q : ∀ q : ℕ × ℕ, (∑' z : ℕ, G (q, z)) = killedDiscPushIter q.2 f (test28Ray q.1) * sparseRayRInf q.1 := by
    intro ⟨j, k⟩
    rw [(pushIter_eq_tsum_45a hf hodd k).2.1 (test28Ray j), ← tsum_mul_right]
    refine tsum_congr fun z => by dsimp [G]; split_ifs <;> ring
  have hq_summ : Summable (fun q : ℕ × ℕ => killedDiscPushIter q.2 f (test28Ray q.1) * sparseRayRInf q.1) := by
    have hprod_jk := (killedDiscPush_l1_telescope_45a hf).1
    have hprod_kj : Summable (fun q : ℕ × ℕ => |killedDiscPushIter q.2 f (test28Ray q.1)|) :=
      ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ => |killedDiscPushIter p.1 f (test28Ray p.2)|)).mpr hprod_jk
    exact Summable.of_abs (hprod_kj.of_nonneg_of_le (fun _ => abs_nonneg _) fun q => by
      rw [abs_mul, abs_of_nonneg (hRinf_bd q.1).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hRinf_bd q.1).2)
  calc (∑' z : ℕ, f z * fate1Harmonic_45a z)
      = ∑' z : ℕ, ∑' q : ℕ × ℕ, G (q, z) := tsum_congr fun z => (hcol_z z).1.tsum_eq.symm
    _ = ∑' r : ℕ × (ℕ × ℕ), G (r.2, r.1) := (hG_swap.tsum_prod' (fun z => (hcol_z z).1.summable)).symm
    _ = ∑' r : (ℕ × ℕ) × ℕ, G r := (Equiv.prodComm ℕ (ℕ × ℕ)).tsum_eq G
    _ = ∑' q : ℕ × ℕ, ∑' z : ℕ, G (q, z) := hG_summ.tsum_prod' (fun q => hG_summ.comp_injective (Prod.mk_right_injective q))
    _ = ∑' q : ℕ × ℕ, killedDiscPushIter q.2 f (test28Ray q.1) * sparseRayRInf q.1 := tsum_congr hrow_q
    _ = ∑' j : ℕ, ∑' k : ℕ, killedDiscPushIter k f (test28Ray j) * sparseRayRInf j :=
        hq_summ.tsum_prod' (fun j => hq_summ.comp_injective (Prod.mk_right_injective j))
    _ = ∑' j : ℕ, (∑' k : ℕ, killedDiscPushIter k f (test28Ray j)) * sparseRayRInf j :=
        tsum_congr fun j => tsum_mul_right

private lemma reindex_triple_real_45a (a : ℕ → ℕ → ℕ → ℝ)
    (ha : Summable (fun q : ℕ × (ℕ × ℕ) => |a q.1 q.2.1 q.2.2|)) :
    (∑' m : ℕ, ∑' j : ℕ, ∑' k : ℕ, a m k j) =
      ∑' j : ℕ, ∑' n : ℕ, ∑ m ∈ Finset.range n, a m (n - 1 - m) j := by
  let H : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) → ℝ := fun r =>
    if (r.2.2.2, r.2.1 + 1 + r.2.2.1) = r.1 then a r.2.1 r.2.2.1 r.2.2.2 else 0
  have hcol : ∀ q : ℕ × (ℕ × ℕ), HasSum (fun p : ℕ × ℕ => H (p, q)) (a q.1 q.2.1 q.2.2) ∧
      HasSum (fun p : ℕ × ℕ => |H (p, q)|) |a q.1 q.2.1 q.2.2| := fun q =>
    ⟨(hasSum_ite_eq (q.2.2, q.1 + 1 + q.2.1) _).congr_fun fun p => by dsimp [H]; by_cases h : p = (q.2.2, q.1 + 1 + q.2.1) <;> simp [h, eq_comm],
     (hasSum_ite_eq (q.2.2, q.1 + 1 + q.2.1) _).congr_fun fun p => by dsimp [H]; by_cases h : p = (q.2.2, q.1 + 1 + q.2.1) <;> simp [h, eq_comm]⟩
  have hswap_abs : Summable (fun r : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => |H (r.2, r.1)|) :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun q => (hcol q).2.summable, ha.congr fun q => ((hcol q).2.tsum_eq).symm⟩
  have hH_abs : Summable (fun r : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) => |H r|) :=
    ((Equiv.prodComm (ℕ × (ℕ × ℕ)) (ℕ × ℕ)).summable_iff (f := fun r => |H r|)).mp hswap_abs
  have hH_summ : Summable H := Summable.of_abs hH_abs
  have hH_swap : Summable (fun r : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => H (r.2, r.1)) := Summable.of_abs hswap_abs
  have hrow_p : ∀ p : ℕ × ℕ, HasSum (fun q : ℕ × (ℕ × ℕ) => H (p, q))
      (∑ m ∈ Finset.range p.2, a m (p.2 - 1 - m) p.1) := fun ⟨j, n⟩ => by
    let S : Finset (ℕ × (ℕ × ℕ)) := (Finset.range n).image (fun m => (m, (n - 1 - m, j)))
    have hout : ∀ q : ℕ × (ℕ × ℕ), q ∉ S → H ((j, n), q) = 0 := fun q hq => by
      dsimp [H]; split_ifs with h
      · exfalso; apply hq; rw [Finset.mem_image]
        have h1 : q.2.2 = j := congrArg Prod.fst h
        have h2 : q.1 + 1 + q.2.1 = n := congrArg Prod.snd h
        refine ⟨q.1, Finset.mem_range.mpr (by omega), ?_⟩
        ext
        · rfl
        · dsimp; omega
        · exact h1.symm
      · rfl
    have hfin : (∑ q ∈ S, H ((j, n), q)) = ∑ m ∈ Finset.range n, a m (n - 1 - m) j := by
      have hinj : Set.InjOn (fun m : ℕ => (m, (n - 1 - m, j))) ↑(Finset.range n) := fun _ _ _ _ h => congrArg Prod.fst h
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun m hm => by
        rw [Finset.mem_range] at hm; dsimp [H]; simp [show m + 1 + (n - 1 - m) = n by omega]
    rw [← hfin]; exact hasSum_sum_of_ne_finset_zero hout
  have hq_summ : Summable (fun q : ℕ × (ℕ × ℕ) => a q.1 q.2.1 q.2.2) := Summable.of_abs ha
  have hp_summ : Summable (fun p : ℕ × ℕ => ∑ m ∈ Finset.range p.2, a m (p.2 - 1 - m) p.1) := by
    have hrow_abs := (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hH_abs
    exact Summable.of_abs (hrow_abs.2.of_nonneg_of_le (fun _ => abs_nonneg _) fun p => by
      rw [← (hrow_p p).tsum_eq]
      exact Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm ((hrow_abs.1 p).congr fun _ => (Real.norm_eq_abs _).symm))
  calc (∑' m : ℕ, ∑' j : ℕ, ∑' k : ℕ, a m k j)
      = ∑' m : ℕ, ∑' q : ℕ × ℕ, a m q.1 q.2 := by
        refine tsum_congr fun m => ?_
        let g : ℕ × ℕ → ℝ := fun q => a m q.1 q.2
        have hqm : Summable g := hq_summ.comp_injective (Prod.mk_right_injective m)
        have hqm_sw : Summable (fun q : ℕ × ℕ => g (q.2, q.1)) :=
          ((Equiv.prodComm ℕ ℕ).summable_iff (f := g)).mpr hqm
        calc _ = ∑' q : ℕ × ℕ, g (q.2, q.1) :=
              (hqm_sw.tsum_prod' (fun j => hqm_sw.comp_injective (Prod.mk_right_injective j))).symm
          _ = ∑' q : ℕ × ℕ, g q := (Equiv.prodComm ℕ ℕ).tsum_eq g
    _ = ∑' q : ℕ × (ℕ × ℕ), a q.1 q.2.1 q.2.2 :=
        (hq_summ.tsum_prod' (fun m => hq_summ.comp_injective (Prod.mk_right_injective m))).symm
    _ = ∑' q : ℕ × (ℕ × ℕ), ∑' p : ℕ × ℕ, H (p, q) := tsum_congr fun q => (hcol q).1.tsum_eq.symm
    _ = ∑' r : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ), H (r.2, r.1) := (hH_swap.tsum_prod' (fun q => (hcol q).1.summable)).symm
    _ = ∑' r : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)), H r := (Equiv.prodComm (ℕ × (ℕ × ℕ)) (ℕ × ℕ)).tsum_eq H
    _ = ∑' p : ℕ × ℕ, ∑' q : ℕ × (ℕ × ℕ), H (p, q) := hH_summ.tsum_prod' (fun p => (hrow_p p).summable)
    _ = ∑' p : ℕ × ℕ, ∑ m ∈ Finset.range p.2, a m (p.2 - 1 - m) p.1 := tsum_congr fun p => (hrow_p p).tsum_eq
    _ = ∑' j : ℕ, ∑' n : ℕ, ∑ m ∈ Finset.range n, a m (n - 1 - m) j :=
        hp_summ.tsum_prod' (fun j => hp_summ.comp_injective (Prod.mk_right_injective j))

private lemma killed_source_ray_reindex_45a
    (hQm_triple : Summable (fun q : ℕ × (ℕ × ℕ) => |killedDiscPushIter q.2.1 (killedSourceSucc q.1) (test28Ray q.2.2) * sparseRayRInf q.2.2|)) :
    (∑' m : ℕ, ∑' j : ℕ, (∑' k : ℕ, killedDiscPushIter k (killedSourceSucc m) (test28Ray j)) * sparseRayRInf j) =
      ∑' j : ℕ, (∑' n : ℕ, ∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) (test28Ray j)) * sparseRayRInf j := by
  have h := reindex_triple_real_45a (fun m k j => killedDiscPushIter k (killedSourceSucc m) (test28Ray j) * sparseRayRInf j) hQm_triple
  calc _ = ∑' m : ℕ, ∑' j : ℕ, ∑' k : ℕ, killedDiscPushIter k (killedSourceSucc m) (test28Ray j) * sparseRayRInf j :=
        tsum_congr fun m => tsum_congr fun j => tsum_mul_right.symm
    _ = ∑' j : ℕ, ∑' n : ℕ, ∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) (test28Ray j) * sparseRayRInf j := h
    _ = _ := tsum_congr fun j => by
        rw [← tsum_mul_right]; exact tsum_congr fun n => (Finset.sum_mul _ _ _).symm

private lemma sparse_fate1_split_sources_45a :
    ((∑' z : ℕ, sparseQ0 z * fate1Harmonic_45a z) =
      (∑' j : ℕ, syrRecip 0 (test28Ray j) * sparseRayRInf j) +
      (∑' j : ℕ, (∑' k : ℕ, killedDiscPushIter k killedSource0 (test28Ray j)) * sparseRayRInf j)) ∧
    (∀ m : ℕ, (∑' z : ℕ, sparseSourceSucc m z * fate1Harmonic_45a z) =
      (∑' j : ℕ, extCut m (test28Ray j) * sparseRayRInf j) +
      (∑' j : ℕ, (∑' k : ℕ, killedDiscPushIter k (killedSourceSucc m) (test28Ray j)) * sparseRayRInf j)) := by
  have hsrc := killed_and_sparse_sources_l1_45a
  have heven := sources_even_zero_45a
  have hspec := fate1Harmonic_spec_45a
  have hshift_pair : ∀ (g : ℕ → ℝ) (_ : Summable fun j : ℕ => |g (test28Ray j)|),
      (∑' z : ℕ, rayShiftPush g z * fate1Harmonic_45a z) = ∑' j : ℕ, g (test28Ray j) * sparseRayRInf j := by
    intro g _
    have hinj : Function.Injective (fun j : ℕ => test28Ray (j + 1)) := fun _ _ h => by
      have := test28Ray_inj_45a h; omega
    have hsupp : Function.support (fun z : ℕ => rayShiftPush g z * fate1Harmonic_45a z) ⊆
        Set.range (fun j : ℕ => test28Ray (j + 1)) := by
      intro z hz; by_contra hnot; apply hz
      dsimp only
      rw [rayShiftPush_eval_45a]
      split_ifs with h
      · exfalso; rcases h with ⟨j, rfl⟩; exact hnot ⟨j, rfl⟩
      · simp
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun j => ?_
    rw [rayShiftPush_eval_45a, hspec.2.1 (j + 1)]
    have hex : ∃ i : ℕ, test28Ray (i + 1) = test28Ray (j + 1) := ⟨j, rfl⟩
    have hch : Classical.choose hex = j := by have := test28Ray_inj_45a (Classical.choose_spec hex); omega
    simp only [hex, hch, ↓reduceDIte]
    rw [mul_assoc, mul_comm (g (test28Ray j)), ← mul_assoc, (sparseRayFlux_pos_lower_bound_45a.2.2.1 j).2, mul_comm]
  refine ⟨?_, fun m => ?_⟩
  · have h1 : Summable (fun z : ℕ => rayShiftPush (syrRecip 0) z * fate1Harmonic_45a z) :=
      Summable.of_abs ((rayShiftPush_l1_le_45a hsrc.1).1.of_nonneg_of_le (fun _ => abs_nonneg _) fun z => by
        rw [abs_mul, abs_of_nonneg (hspec.1 z).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hspec.1 z).2)
    have h2 : Summable (fun z : ℕ => killedSource0 z * fate1Harmonic_45a z) :=
      Summable.of_abs (hsrc.2.1.of_nonneg_of_le (fun _ => abs_nonneg _) fun z => by
        rw [abs_mul, abs_of_nonneg (hspec.1 z).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hspec.1 z).2)
    rw [← hspec.2.2 killedSource0 hsrc.2.1 heven.1, ← hshift_pair (syrRecip 0) hsrc.1, ← h1.tsum_add h2]
    refine tsum_congr fun z => by unfold sparseQ0 killedSource0; ring
  · have h1 : Summable (fun z : ℕ => rayShiftPush (extCut m) z * fate1Harmonic_45a z) :=
      Summable.of_abs ((rayShiftPush_l1_le_45a (hsrc.2.2.2.1 m).1).1.of_nonneg_of_le (fun _ => abs_nonneg _) fun z => by
        rw [abs_mul, abs_of_nonneg (hspec.1 z).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hspec.1 z).2)
    have h2 : Summable (fun z : ℕ => killedSourceSucc m z * fate1Harmonic_45a z) :=
      Summable.of_abs ((hsrc.2.2.2.2.2.2 m).1.of_nonneg_of_le (fun _ => abs_nonneg _) fun z => by
        rw [abs_mul, abs_of_nonneg (hspec.1 z).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hspec.1 z).2)
    rw [← hspec.2.2 (killedSourceSucc m) (hsrc.2.2.2.2.2.2 m).1 (heven.2.1 m),
      ← hshift_pair (extCut m) (hsrc.2.2.2.1 m).1, ← h1.tsum_add h2]
    refine tsum_congr fun z => by unfold sparseSourceSucc killedSourceSucc; ring

private lemma tsum_add3_45a {f0 f1 f2 : ℕ → ℝ}
    (h0 : Summable f0) (h1 : Summable f1) (h2 : Summable f2) :
    (∑' n, f0 n) + (∑' n, f1 n) + (∑' n, f2 n) = ∑' n, (f0 n + f1 n + f2 n) := by
  have h01 : Summable (fun n => f0 n + f1 n) := h0.add h1
  rw [← h0.tsum_add h1, ← h01.tsum_add h2]

private lemma tsum_add4_45a {f0 f1 f2 f3 : ℕ → ℝ}
    (h0 : Summable f0) (h1 : Summable f1) (h2 : Summable f2) (h3 : Summable f3) :
    ((∑' j, f0 j) + (∑' j, f1 j)) + ((∑' j, f2 j) + (∑' j, f3 j)) =
      ∑' j, ((f0 j + f1 j) + (f2 j + f3 j)) := by
  have h01 : Summable (fun j => f0 j + f1 j) := h0.add h1
  have h23 : Summable (fun j => f2 j + f3 j) := h2.add h3
  rw [← h0.tsum_add h1, ← h2.tsum_add h3, ← h01.tsum_add h23]

/-- Joint absolute summability bundle for `extCut`, `killedSource0`, and `killedSourceSucc`
weighted by `sparseRayRInf`. -/
private lemma sparse_fate1_ray_summability_45a :
    Summable (fun p : ℕ × ℕ => |extCut p.1 (test28Ray p.2) * sparseRayRInf p.2|) ∧
    Summable (fun p : ℕ × ℕ => |killedDiscPushIter p.1 killedSource0 (test28Ray p.2) * sparseRayRInf p.2|) ∧
    Summable (fun q : ℕ × (ℕ × ℕ) => |killedDiscPushIter q.2.1 (killedSourceSucc q.1) (test28Ray q.2.2) * sparseRayRInf q.2.2|) ∧
    Summable (fun p : ℕ × ℕ => |extCut p.1 (test28Ray p.2)|) := by
  have hsrc := killed_and_sparse_sources_l1_45a
  have hspec := fate1Harmonic_spec_45a
  have hRinf_le1 : ∀ j : ℕ, 0 ≤ sparseRayRInf j ∧ sparseRayRInf j ≤ 1 := fun j => by
    rw [← hspec.2.1 j]; exact hspec.1 (test28Ray j)
  have hbase : 2 / (3 : ℝ) ^ ((31 : ℝ) / 32) < 1 := by
    have h1 : (2 : ℝ) ^ (32 : ℕ) < (3 : ℝ) ^ (31 : ℕ) := by norm_num
    have h2 : (2 : ℝ) < (3 : ℝ) ^ ((31 : ℝ) / 32) := by
      have hr : ((3 : ℝ) ^ ((31 : ℝ) / 32)) ^ (32 : ℕ) = (3 : ℝ) ^ (31 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      by_contra hle; push Not at hle
      have := pow_le_pow_left₀ (by positivity) hle 32; rw [hr] at this; linarith
    rw [div_lt_one (by positivity)]; exact h2
  have hE_prod_raw : Summable (fun p : ℕ × ℕ => |extCut p.1 (test28Ray p.2)|) :=
    (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => |extCut p.1 (test28Ray p.2)|) (fun _ => abs_nonneg _)).mpr
      ⟨fun m => (hsrc.2.2.2.1 m).1,
       ((summable_geometric_of_lt_one (by positivity) hbase).mul_left 300).of_nonneg_of_le
         (fun _ => tsum_nonneg fun _ => abs_nonneg _) (fun m => (hsrc.2.2.2.1 m).2)⟩
  have hE_abs : Summable (fun p : ℕ × ℕ => |extCut p.1 (test28Ray p.2) * sparseRayRInf p.2|) :=
    hE_prod_raw.of_nonneg_of_le (fun _ => abs_nonneg _) fun p => by
      rw [abs_mul, abs_of_nonneg (hRinf_le1 p.2).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hRinf_le1 p.2).2
  have hQ0_abs : Summable (fun p : ℕ × ℕ => |killedDiscPushIter p.1 killedSource0 (test28Ray p.2) * sparseRayRInf p.2|) :=
    (killedDiscPush_l1_telescope_45a hsrc.2.1).1.of_nonneg_of_le (fun _ => abs_nonneg _) fun p => by
      rw [abs_mul, abs_of_nonneg (hRinf_le1 p.2).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hRinf_le1 p.2).2
  have hQm_raw : Summable (fun q : ℕ × (ℕ × ℕ) => |killedDiscPushIter q.2.1 (killedSourceSucc q.1) (test28Ray q.2.2)|) :=
    (summable_prod_of_nonneg (f := fun q : ℕ × (ℕ × ℕ) => |killedDiscPushIter q.2.1 (killedSourceSucc q.1) (test28Ray q.2.2)|)
      (fun _ => abs_nonneg _)).mpr
      ⟨fun m => (killedDiscPush_l1_telescope_45a (hsrc.2.2.2.2.2.2 m).1).1,
       hsrc.2.2.2.2.1.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
         (fun m => (killedDiscPush_l1_telescope_45a (hsrc.2.2.2.2.2.2 m).1).2)⟩
  have hQm_triple : Summable (fun q : ℕ × (ℕ × ℕ) => |killedDiscPushIter q.2.1 (killedSourceSucc q.1) (test28Ray q.2.2) * sparseRayRInf q.2.2|) :=
    hQm_raw.of_nonneg_of_le (fun _ => abs_nonneg _) fun q => by
      rw [abs_mul, abs_of_nonneg (hRinf_le1 q.2.2).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hRinf_le1 q.2.2).2
  exact ⟨hE_abs, hQ0_abs, hQm_triple, hE_prod_raw⟩

private lemma tsum_swap_mul_right_45a {F : ℕ → ℕ → ℝ} {w : ℕ → ℝ}
    (habs : Summable (fun p : ℕ × ℕ => |F p.1 p.2 * w p.2|)) :
    (∑' m : ℕ, ∑' j : ℕ, F m j * w j) = ∑' j : ℕ, (∑' n : ℕ, F n j) * w j := by
  have hE : Summable (fun p : ℕ × ℕ => F p.1 p.2 * w p.2) := Summable.of_abs habs
  have hE_sw : Summable (fun p : ℕ × ℕ => F p.2 p.1 * w p.1) :=
    ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ => F p.1 p.2 * w p.2)).mpr hE
  calc (∑' m : ℕ, ∑' j : ℕ, F m j * w j)
      = ∑' p : ℕ × ℕ, F p.1 p.2 * w p.2 :=
        (hE.tsum_prod' (fun m => hE.comp_injective (Prod.mk_right_injective m))).symm
    _ = ∑' p : ℕ × ℕ, F p.2 p.1 * w p.1 :=
        ((Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => F p.1 p.2 * w p.2)).symm
    _ = ∑' j : ℕ, ∑' n : ℕ, F n j * w j :=
        hE_sw.tsum_prod' (fun j => hE_sw.comp_injective (Prod.mk_right_injective j))
    _ = ∑' j : ℕ, (∑' n : ℕ, F n j) * w j := tsum_congr fun j => tsum_mul_right

private lemma summable_tsum_mul_right_45a {F : ℕ → ℕ → ℝ} {w : ℕ → ℝ}
    (habs : Summable (fun p : ℕ × ℕ => |F p.1 p.2 * w p.2|)) :
    Summable (fun j : ℕ => (∑' n : ℕ, F n j) * w j) := by
  have hsw := ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ => |F p.1 p.2 * w p.2|)).mpr habs
  have hr := (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hsw
  exact Summable.of_abs (hr.2.of_nonneg_of_le (fun _ => abs_nonneg _) fun j => by
    rw [← tsum_mul_right]; exact abs_tsum_le_tsum_abs_45a (hr.1 j))

private lemma summable_outer_tsum_mul_right_45a {G : ℕ → ℕ → ℕ → ℝ} {w : ℕ → ℝ}
    (habs : Summable (fun q : ℕ × (ℕ × ℕ) => |G q.1 q.2.1 q.2.2 * w q.2.2|)) :
    Summable (fun m : ℕ => ∑' j : ℕ, (∑' k : ℕ, G m k j) * w j) := by
  have hm_abs := ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp habs).2
  refine Summable.of_abs (hm_abs.of_nonneg_of_le (fun _ => abs_nonneg _) fun m => ?_)
  have hqm_abs : Summable (fun q : ℕ × ℕ => |G m q.1 q.2 * w q.2|) :=
    ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp habs).1 m
  have hqm := Summable.of_abs hqm_abs
  have hqm_sw := ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun q : ℕ × ℕ => G m q.1 q.2 * w q.2)).mpr hqm
  have heq : (∑' j : ℕ, (∑' k : ℕ, G m k j) * w j) = ∑' q : ℕ × ℕ, G m q.1 q.2 * w q.2 := by
    calc (∑' j : ℕ, (∑' k : ℕ, G m k j) * w j)
        = ∑' j : ℕ, ∑' k : ℕ, G m k j * w j := tsum_congr fun j => tsum_mul_right.symm
      _ = ∑' q : ℕ × ℕ, G m q.2 q.1 * w q.1 :=
          (hqm_sw.tsum_prod' (fun j => hqm_sw.comp_injective (Prod.mk_right_injective j))).symm
      _ = ∑' q : ℕ × ℕ, G m q.1 q.2 * w q.2 :=
          (Equiv.prodComm ℕ ℕ).tsum_eq (fun q : ℕ × ℕ => G m q.1 q.2 * w q.2)
  rw [heq]; exact abs_tsum_le_tsum_abs_45a hqm_abs

private lemma summable_outer_abs_tsum_45a {F : ℕ → ℕ → ℝ}
    (habs : Summable (fun p : ℕ × ℕ => |F p.1 p.2|)) :
    Summable (fun m : ℕ => ∑' j : ℕ, F m j) := by
  have hr := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => |F p.1 p.2|) (fun _ => abs_nonneg _)).mp habs
  exact Summable.of_abs (hr.2.of_nonneg_of_le (fun _ => abs_nonneg _) fun m => abs_tsum_le_tsum_abs_45a (hr.1 m))

private lemma summable_sub2_congr_45a {b e q r : ℕ → ℝ}
    (hb : Summable b) (he : Summable e) (hq : Summable q)
    (h : ∀ n, b n = e n + q n + r n) : Summable r :=
  ((hb.sub he).sub hq).congr fun n => by
    change (b n - e n) - q n = r n
    rw [h n]; ring

private lemma summable_sub2_mul_congr_45a {b e q r w : ℕ → ℝ}
    (hb : Summable (fun j => b j * w j))
    (he : Summable (fun j => e j * w j))
    (hq : Summable (fun j => q j * w j))
    (h : ∀ j, b j = e j + q j + r j) :
    Summable (fun j => r j * w j) :=
  ((hb.sub he).sub hq).congr fun j => by
    change (b j * w j - e j * w j) - q j * w j = r j * w j
    rw [h j]; ring

private lemma add4_mul_rearrange_45a (r a b c w : ℝ) :
    (r * w + b * w) + (a * w + c * w) = (r + (a + b + c)) * w := by ring

private lemma summable_col_of_abs_prod_45a {F : ℕ → ℕ → ℝ}
    (h : Summable (fun p : ℕ × ℕ => |F p.1 p.2|)) (j : ℕ) :
    Summable (fun n : ℕ => F n j) :=
  Summable.of_abs (h.comp_injective (Prod.mk_left_injective j))

private lemma summable_row_of_abs_prod_45a {F : ℕ → ℕ → ℝ}
    (h : Summable (fun p : ℕ × ℕ => |F p.1 p.2|)) (j : ℕ) :
    Summable (fun n : ℕ => F j n) :=
  Summable.of_abs (h.comp_injective (Prod.mk_right_injective j))

private lemma tsum_decomp3_of_abs_45a {b e q r : ℕ → ℝ}
    (hb : Summable b) (he : Summable e) (hq : Summable q)
    (h : ∀ n, b n = e n + q n + r n) :
    (∑' n, b n) = (∑' n, e n) + (∑' n, q n) + (∑' n, r n) := by
  have hr : Summable r := summable_sub2_congr_45a hb he hq h
  rw [tsum_add3_45a he hq hr]
  exact tsum_congr h

private lemma killedRecipDiff_tsum_decomp_45a (j : ℕ) :
    (∑' n : ℕ, killedRecipDiff n (test28Ray j)) =
      (∑' n : ℕ, extCut n (test28Ray j)) +
      (∑' n : ℕ, killedDiscPushIter n killedSource0 (test28Ray j)) +
      (∑' n : ℕ, ∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) (test28Ray j)) :=
  @tsum_decomp3_of_abs_45a
    (fun n => killedRecipDiff n (test28Ray j))
    (fun n => extCut n (test28Ray j))
    (fun n => killedDiscPushIter n killedSource0 (test28Ray j))
    (fun n => ∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) (test28Ray j))
    (@summable_row_of_abs_prod_45a (fun j n => killedRecipDiff n (test28Ray j))
      killedRecipDiff_ray_abs_summable_45a.1 j)
    (@summable_col_of_abs_prod_45a (fun n j => extCut n (test28Ray j))
      sparse_fate1_ray_summability_45a.2.2.2 j)
    (@summable_col_of_abs_prod_45a (fun n j => killedDiscPushIter n killedSource0 (test28Ray j))
      (killedDiscPush_l1_telescope_45a killed_and_sparse_sources_l1_45a.2.1).1 j)
    (fun n => killedRecipDiff_decomp_45a n (test28Ray j))

/-- **Exact Fate-1 mass identity (`sparse_fate1_mass_eq_rayFlux_45a`):**
The total `ℓ = 0` Fate-1 mass from `sparseQ0` and `sparseSourceSucc` equals `sparseRayFlux`! -/
private lemma sparse_fate1_mass_eq_rayFlux_45a :
    (∑' z : ℕ, sparseQ0 z * fate1Harmonic_45a z) +
      (∑' m : ℕ, ∑' z : ℕ, sparseSourceSucc m z * fate1Harmonic_45a z) = sparseRayFlux := by
  have hsrc := killed_and_sparse_sources_l1_45a
  have hspec := fate1Harmonic_spec_45a
  have hq0_eq := sparse_fate1_split_sources_45a.1
  have hqm_eq := sparse_fate1_split_sources_45a.2
  have hRinf_le1 : ∀ j : ℕ, 0 ≤ sparseRayRInf j ∧ sparseRayRInf j ≤ 1 := fun j => by
    rw [← hspec.2.1 j]; exact hspec.1 (test28Ray j)
  obtain ⟨hE_abs, hQ0_abs, hQm_triple, _⟩ := sparse_fate1_ray_summability_45a
  have hQm_reindex := killed_source_ray_reindex_45a hQm_triple
  have hs_m1 : Summable (fun m : ℕ => ∑' j : ℕ, extCut m (test28Ray j) * sparseRayRInf j) :=
    summable_outer_abs_tsum_45a (F := fun m j => extCut m (test28Ray j) * sparseRayRInf j) hE_abs
  have hs_m2 : Summable (fun m : ℕ => ∑' j : ℕ, (∑' k : ℕ, killedDiscPushIter k (killedSourceSucc m) (test28Ray j)) * sparseRayRInf j) :=
    summable_outer_tsum_mul_right_45a
      (G := fun m k j => killedDiscPushIter k (killedSourceSucc m) (test28Ray j)) (w := sparseRayRInf) hQm_triple
  have hE_swap : (∑' m : ℕ, ∑' j : ℕ, extCut m (test28Ray j) * sparseRayRInf j) =
      ∑' j : ℕ, (∑' n : ℕ, extCut n (test28Ray j)) * sparseRayRInf j :=
    tsum_swap_mul_right_45a (F := fun m j => extCut m (test28Ray j)) (w := sparseRayRInf) hE_abs
  have hs_j0 : Summable (fun j : ℕ => syrRecip 0 (test28Ray j) * sparseRayRInf j) :=
    Summable.of_abs (hsrc.1.of_nonneg_of_le (fun _ => abs_nonneg _) fun j => by
      rw [abs_mul, abs_of_nonneg (hRinf_le1 j).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hRinf_le1 j).2)
  have hs_jE : Summable (fun j : ℕ => (∑' n : ℕ, extCut n (test28Ray j)) * sparseRayRInf j) :=
    summable_tsum_mul_right_45a (F := fun n j => extCut n (test28Ray j)) (w := sparseRayRInf) hE_abs
  have hs_jQ0 : Summable (fun j : ℕ => (∑' n : ℕ, killedDiscPushIter n killedSource0 (test28Ray j)) * sparseRayRInf j) :=
    summable_tsum_mul_right_45a (F := fun n j => killedDiscPushIter n killedSource0 (test28Ray j)) (w := sparseRayRInf) hQ0_abs
  have hs_b : Summable (fun j : ℕ => (∑' n : ℕ, killedRecipDiff n (test28Ray j)) * sparseRayRInf j) := by
    have hr := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => |killedRecipDiff p.2 (test28Ray p.1)|)
      (fun _ => abs_nonneg _)).mp killedRecipDiff_ray_abs_summable_45a.1
    refine Summable.of_abs (hr.2.of_nonneg_of_le (fun _ => abs_nonneg _) fun j => ?_)
    rw [abs_mul, abs_of_nonneg (hRinf_le1 j).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hRinf_le1 j).2).trans (abs_tsum_le_tsum_abs_45a (hr.1 j))
  have hs_jQm : Summable (fun j : ℕ => (∑' n : ℕ, ∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) (test28Ray j)) * sparseRayRInf j) :=
    summable_sub2_mul_congr_45a hs_b hs_jE hs_jQ0 killedRecipDiff_tsum_decomp_45a
  have hL : (∑' z : ℕ, sparseQ0 z * fate1Harmonic_45a z) +
      (∑' m : ℕ, ∑' z : ℕ, sparseSourceSucc m z * fate1Harmonic_45a z) =
      ((∑' j : ℕ, syrRecip 0 (test28Ray j) * sparseRayRInf j) +
        (∑' j : ℕ, (∑' n : ℕ, killedDiscPushIter n killedSource0 (test28Ray j)) * sparseRayRInf j)) +
      ((∑' j : ℕ, (∑' n : ℕ, extCut n (test28Ray j)) * sparseRayRInf j) +
        (∑' j : ℕ, (∑' n : ℕ, ∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) (test28Ray j)) * sparseRayRInf j)) := by
    refine congrArg₂ (· + ·) hq0_eq ?_
    calc (∑' m : ℕ, ∑' z : ℕ, sparseSourceSucc m z * fate1Harmonic_45a z)
        = ∑' m : ℕ, ((∑' j : ℕ, extCut m (test28Ray j) * sparseRayRInf j) +
            (∑' j : ℕ, (∑' k : ℕ, killedDiscPushIter k (killedSourceSucc m) (test28Ray j)) * sparseRayRInf j)) :=
          tsum_congr hqm_eq
      _ = (∑' m : ℕ, ∑' j : ℕ, extCut m (test28Ray j) * sparseRayRInf j) +
            (∑' m : ℕ, ∑' j : ℕ, (∑' k : ℕ, killedDiscPushIter k (killedSourceSucc m) (test28Ray j)) * sparseRayRInf j) :=
          hs_m1.tsum_add hs_m2
      _ = _ := congrArg₂ (· + ·) hE_swap hQm_reindex
  refine hL.trans ((tsum_add4_45a hs_j0 hs_jQ0 hs_jE hs_jQm).trans ?_)
  unfold sparseRayFlux rayFirstEntry
  exact tsum_congr fun j =>
    (add4_mul_rearrange_45a _ _ _ _ _).trans
      (congrArg (fun x => (syrRecip 0 (test28Ray j) + x) * sparseRayRInf j) (killedRecipDiff_tsum_decomp_45a j).symm)

/-- **Nonnegativity of surviving Fate-2 flux (`killedCompFlux_nonneg_45a`):**
For EVERY divergent Collatz component `B : DivComp`, `0 ≤ killedCompFlux B`! -/
private lemma killedCompFlux_nonneg_45a (B : DivComp) : 0 ≤ killedCompFlux B := by
  have hsrc := killed_and_sparse_sources_l1_45a
  have heven := sources_even_zero_45a
  let r := compRep B
  have hr_in : inDivComp B r := ⟨(Quotient.out B).2, Quotient.out_eq B⟩
  have hr_odd : r % 2 = 1 := hr_in.1.1
  have hr_div : IsDivergentOrbit r := hr_in.1.2
  by_cases hinf : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ syrOdd r t ∈ sparseRay
  · -- Subcase A: forward ray of `r` hits `R` infinitely often → EVERY `z ∈ B` hits `R`, so `killedCompFlux B = 0`!
    have hnone : ∀ z : ℕ, ¬ (z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z) := by
      rintro z ⟨hz_odd, hnever, hz_in⟩
      -- By `inDivComp`, `∃ a b, syrOdd z a = syrOdd r b`!
      have hrel : divCompSetoid.r ⟨z, hz_odd, hz_in.1.2⟩ ⟨r, hr_odd, hr_div⟩ :=
        Quotient.exact (hz_in.2.trans hr_in.2.symm)
      rcases hrel with ⟨a, b, hab⟩
      obtain ⟨t, hbt, ht_mem⟩ := hinf b
      have hhit : syrOdd z (a + (t - b)) ∈ sparseRay := by
        rw [syrOdd_add_45a, hab, ← syrOdd_add_45a, show b + (t - b) = t by omega]
        exact ht_mem
      exact hnever (a + (t - b)) hhit
    unfold killedCompFlux
    rw [(hasSum_zero.congr_fun fun z => by simp [hnone z]).tsum_eq,
      (hasSum_zero.congr_fun fun m => (hasSum_zero.congr_fun fun z => by simp [hnone z]).tsum_eq).tsum_eq, add_zero]
  · -- Subcase B: forward ray of `r` eventually leaves `R` forever!
    push Not at hinf
    rcases hinf with ⟨T, hT⟩
    let r' := syrOdd r T
    have hr'_odd : r' % 2 = 1 := syrOdd_odd_45a hr_odd T
    have hr'_div : IsDivergentOrbit r' := (isDivergentOrbit_syrOdd_iff_45a hr_odd T).mpr hr_div
    have hr'_in : inDivComp B r' := (inDivComp_syrOdd_iff hr_odd T).mp hr_in
    have hr'_never : ∀ k : ℕ, syrOdd r' k ∉ sparseRay := fun k => by
      dsimp [r']; rw [← syrOdd_add_45a]; exact hT (T + k) (by omega)
    let y : ℕ → ℕ := fun t => syrOdd r' t
    have hy_odd : ∀ t : ℕ, y t % 2 = 1 := fun t => syrOdd_odd_45a hr'_odd t
    have hy_div : ∀ t : ℕ, IsDivergentOrbit (y t) := fun t => (isDivergentOrbit_syrOdd_iff_45a hr'_odd t).mpr hr'_div
    have hy_never : ∀ t k : ℕ, syrOdd (y t) k ∉ sparseRay := fun t k => by
      dsimp [y]; rw [← syrOdd_add_45a]; exact hr'_never (t + k)
    -- Step 1: `y t → ∞` as `t → ∞` (3 lines from `rDiscInf_tendsto_one_of_divergent`)!
    have hy_atTop : Tendsto y atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      have h1 := rDiscInf_tendsto_one_of_divergent hr'_odd hr'_div
      have hε_pos : (0 : ℝ) < 1 / (3 * (M : ℝ) + 1) := by positivity
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h1) (1 / (3 * (M : ℝ) + 1)) hε_pos
      refine ⟨N, fun t ht => ?_⟩
      have hd := hN t ht
      rw [Real.dist_eq, abs_of_nonpos (by linarith [rDiscInf_le_one (y t)]), neg_sub] at hd
      have hr_le : rDiscInf (y t) ≤ rDisc (y t) := by
        have h1 := rDiscInf_eq_rDiscProd_mul (y t) 1
        have h1p : rDiscProd (y t) 1 = rDisc (y t) := by unfold rDiscProd; simp [syrOdd_zero_45a]
        rw [h1p] at h1
        rw [h1]; exact mul_le_of_le_one_right (rDisc_bounds_45a _).1 (rDiscInf_le_one _)
      have h1sub : 1 - rDisc (y t) = 1 / (3 * (y t : ℝ) + 1) := by
        unfold rDisc; field_simp [(by positivity : 3 * (y t : ℝ) + 1 ≠ 0)]; ring
      have hinv_lt : 1 / (3 * (y t : ℝ) + 1) < 1 / (3 * (M : ℝ) + 1) := by linarith
      have hlt_r : 3 * (M : ℝ) + 1 < 3 * (y t : ℝ) + 1 := by
        rw [one_div_lt_one_div (by positivity) (by positivity)] at hinv_lt; exact hinv_lt
      have hlt_n : M < y t := by exact_mod_cast (show (M : ℝ) < (y t : ℝ) by linarith)
      omega
    -- Step 2: `y t` is strictly non-repeating (if `y t₁ = y t₂` with `t₁ < t₂`, `y` is bounded, contradicting `hy_atTop`)!
    have hy_inj : ∀ t₁ t₂ : ℕ, y t₁ = y t₂ → t₁ = t₂ := by
      intro t₁ t₂ heq
      by_contra hne
      wlog hlt : t₁ < t₂ generalizing t₁ t₂
      · exact this t₂ t₁ heq.symm (Ne.symm hne) (by omega)
      set K := t₂ - t₁
      have hK_pos : 0 < K := by omega
      have hper : ∀ m : ℕ, y (t₁ + m) = y (t₁ + m % K) := fun m => by
        have hstep : ∀ s : ℕ, y (t₁ + s * K) = y t₁ := fun s => by
          induction s with
          | zero => simp
          | succ s ih =>
            dsimp [y] at ih ⊢
            rw [Nat.succ_mul, ← Nat.add_assoc, syrOdd_add_45a, ih, ← syrOdd_add_45a, show t₁ + K = t₂ by omega]
            exact heq.symm
        have hdiv : m = (m / K) * K + m % K := by rw [mul_comm]; exact (Nat.div_add_mod m K).symm
        conv_lhs => rw [hdiv, ← Nat.add_assoc]
        dsimp [y] at hstep ⊢
        rw [syrOdd_add_45a, hstep (m / K), ← syrOdd_add_45a]
      set Bmax := (Finset.range K).sup (fun r => y (t₁ + r))
      obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hy_atTop) (Bmax + 1)
      have hle : y (t₁ + N) ≤ Bmax := by
        rw [hper N]
        exact Finset.le_sup (f := fun r => y (t₁ + r)) (Finset.mem_range.mpr (Nat.mod_lt N hK_pos))
      have hge := hN (t₁ + N) (by omega)
      omega
    -- Step 3: For any `f ∈ ℓ¹` odd-supported and `t : ℕ`, compute `∑'_k killedDiscPushIter k f (y t) * rDiscInf (y t)`!
    have hkill_sum_f : ∀ (f : ℕ → ℝ) (hf : Summable fun x : ℕ => |f x|) (hodd : ∀ x, x % 2 ≠ 1 → f x = 0) (t : ℕ),
        Summable (fun k : ℕ => |killedDiscPushIter k f (y t)|) ∧
        (∑' k : ℕ, |killedDiscPushIter k f (y t)|) ≤ (3 * (y t : ℝ) + 1) * ∑' z : ℕ, |f z| ∧
        (∑' k : ℕ, killedDiscPushIter k f (y t)) * rDiscInf (y t) =
          (∑' z : ℕ, if z % 2 = 1 ∧ (∀ i : ℕ, syrOdd z i ∉ sparseRay) ∧ (∃ k : ℕ, syrOdd z k = y t) then
            f z * rDiscInf z else 0) ∧
        |(∑' k : ℕ, killedDiscPushIter k f (y t)) * rDiscInf (y t)| ≤ ∑' z : ℕ, |f z| := by
      intro f hf hodd t
      let G : ℕ × ℕ → ℝ := fun p =>
        if p.2 % 2 = 1 ∧ (∀ i < p.1, syrOdd p.2 i ∉ sparseRay) ∧ syrOdd p.2 p.1 = y t then
          rDiscProd p.2 p.1 * f p.2
        else 0
      -- For fixed `z`, at most ONE `k` has `syrOdd z k = y t` (since `y` is non-repeating)!
      have huniq_k : ∀ z k₁ k₂ : ℕ, syrOdd z k₁ = y t → syrOdd z k₂ = y t → k₁ = k₂ := by
        intro z k₁ k₂ h1 h2
        by_contra hne
        wlog hlt : k₁ < k₂ generalizing k₁ k₂
        · exact this k₂ k₁ h2 h1 (Ne.symm hne) (by omega)
        have hshift : y (t + (k₂ - k₁)) = y t := by
          dsimp [y] at h1 h2 ⊢
          conv_lhs => rw [syrOdd_add_45a, ← h1, ← syrOdd_add_45a, show k₁ + (k₂ - k₁) = k₂ by omega]
          exact h2
        have := hy_inj (t + (k₂ - k₁)) t hshift; omega
      have hcol_z : ∀ z : ℕ,
          HasSum (fun k : ℕ => G (k, z) * rDiscInf (y t))
            (if z % 2 = 1 ∧ (∀ i : ℕ, syrOdd z i ∉ sparseRay) ∧ (∃ k : ℕ, syrOdd z k = y t) then f z * rDiscInf z else 0) ∧
          HasSum (fun k : ℕ => |G (k, z)|)
            (if hc : z % 2 = 1 ∧ (∀ i : ℕ, syrOdd z i ∉ sparseRay) ∧ (∃ k : ℕ, syrOdd z k = y t) then
              rDiscProd z (Classical.choose hc.2.2) * |f z| else 0) := by
        intro z
        by_cases hc : z % 2 = 1 ∧ (∀ i : ℕ, syrOdd z i ∉ sparseRay) ∧ (∃ k : ℕ, syrOdd z k = y t)
        · rcases hc.2.2 with ⟨k₀, hk₀⟩
          have hch : Classical.choose hc.2.2 = k₀ := huniq_k z _ k₀ (Classical.choose_spec hc.2.2) hk₀
          have hpt : ∀ k : ℕ, G (k, z) = if k = k₀ then rDiscProd z k₀ * f z else 0 := fun k => by
            dsimp only [G]
            by_cases hk : k = k₀
            · subst hk; simp [hc.1, hc.2.1, hk₀]
            · have hne : syrOdd z k ≠ y t := fun h => hk (huniq_k z k k₀ h hk₀)
              simp [hk, hne]
          have hr_eq : rDiscProd z k₀ * f z * rDiscInf (y t) = f z * rDiscInf z := by
            rw [← hk₀, mul_right_comm, ← rDiscInf_eq_rDiscProd_mul z k₀, mul_comm]
          have ht1 : (if z % 2 = 1 ∧ (∀ i : ℕ, syrOdd z i ∉ sparseRay) ∧ (∃ k : ℕ, syrOdd z k = y t) then f z * rDiscInf z else 0) =
              f z * rDiscInf z := ite_eq_left_iff.mpr fun h => False.elim (h hc)
          have ht2 : (if hc' : z % 2 = 1 ∧ (∀ i : ℕ, syrOdd z i ∉ sparseRay) ∧ (∃ k : ℕ, syrOdd z k = y t) then
              rDiscProd z (Classical.choose hc'.2.2) * |f z| else 0) = rDiscProd z k₀ * |f z| := by
            split_ifs
            rw [hch]
          rw [ht1, ht2]
          refine ⟨(hasSum_ite_eq k₀ _).congr_fun fun k => by
              rw [hpt k]; split_ifs
              · exact hr_eq
              · simp,
            (hasSum_ite_eq k₀ _).congr_fun fun k => by
              rw [hpt k]; split_ifs
              · rw [abs_mul, abs_of_nonneg (rDiscProd_bounds_45a z k₀).1]
              · simp⟩
        · have hpt : ∀ k : ℕ, G (k, z) = 0 := fun k => by
            dsimp only [G]
            split_ifs with h
            · exfalso
              have hnever : ∀ i : ℕ, syrOdd z i ∉ sparseRay := fun i => by
                by_cases hik : i < k
                · exact h.2.1 i hik
                · have hge : k ≤ i := by omega
                  have heq : syrOdd z i = syrOdd (y t) (i - k) := by
                    rw [← h.2.2, ← syrOdd_add_45a, show k + (i - k) = i by omega]
                  rw [heq]; exact hy_never t (i - k)
              exact hc ⟨h.1, hnever, k, h.2.2⟩
            · rfl
          rw [ite_eq_right_iff.mpr fun h => False.elim (hc h), dite_eq_right_iff.mpr fun h => False.elim (hc h)]
          exact ⟨hasSum_zero.congr_fun fun k => by rw [hpt k, zero_mul],
                 hasSum_zero.congr_fun fun k => by rw [hpt k, abs_zero]⟩
      have hswap_abs : Summable (fun p : ℕ × ℕ => |G (p.2, p.1)|) :=
        (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
          ⟨fun z => (hcol_z z).2.summable,
           (hf.of_nonneg_of_le (fun _ => by split_ifs <;> [exact mul_nonneg (rDiscProd_bounds_45a _ _).1 (abs_nonneg _); exact le_rfl])
             fun z => by split_ifs <;> [exact mul_le_of_le_one_left (abs_nonneg _) (rDiscProd_bounds_45a _ _).2; exact abs_nonneg _]).congr
             fun z => ((hcol_z z).2.tsum_eq).symm⟩
      have hG_abs : Summable (fun p : ℕ × ℕ => |G p|) :=
        ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p => |G p|)).mp hswap_abs
      have hG_summ : Summable G := Summable.of_abs hG_abs
      have hG_swap : Summable (fun p : ℕ × ℕ => G (p.2, p.1)) := Summable.of_abs hswap_abs
      have hrow_k : ∀ k : ℕ, (∑' z : ℕ, G (k, z)) = killedDiscPushIter k f (y t) := fun k => by
        rw [(pushIter_eq_tsum_45a hf hodd k).2.1 (y t)]
      have hrow_abs := (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hG_abs
      have hk_abs : Summable (fun k : ℕ => |killedDiscPushIter k f (y t)|) :=
        hrow_abs.2.of_nonneg_of_le (fun _ => abs_nonneg _) fun k => by
          rw [← hrow_k k]
          exact Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm ((hrow_abs.1 k).congr fun _ => (Real.norm_eq_abs _).symm)
      have hk_bd : (∑' k : ℕ, |killedDiscPushIter k f (y t)|) ≤ ∑' z : ℕ, |f z| := by
        calc _ ≤ ∑' k : ℕ, ∑' z : ℕ, |G (k, z)| := hk_abs.tsum_le_tsum (fun k => by
                rw [← hrow_k k]
                exact Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm ((hrow_abs.1 k).congr fun _ => (Real.norm_eq_abs _).symm)) hrow_abs.2
          _ = ∑' p : ℕ × ℕ, |G p| := (hG_abs.tsum_prod' hrow_abs.1).symm
          _ = ∑' p : ℕ × ℕ, |G (p.2, p.1)| := ((Equiv.prodComm ℕ ℕ).tsum_eq (fun p => |G p|)).symm
          _ = ∑' z : ℕ, ∑' k : ℕ, |G (k, z)| := hswap_abs.tsum_prod' (fun z => (hcol_z z).2.summable)
          _ ≤ ∑' z : ℕ, |f z| :=
              (((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hswap_abs).2).tsum_le_tsum (fun z => by
                rw [(hcol_z z).2.tsum_eq]
                split_ifs <;> [exact mul_le_of_le_one_left (abs_nonneg _) (rDiscProd_bounds_45a _ _).2; exact abs_nonneg _]) hf
      have heq : (∑' k : ℕ, killedDiscPushIter k f (y t)) * rDiscInf (y t) =
          ∑' z : ℕ, if z % 2 = 1 ∧ (∀ i : ℕ, syrOdd z i ∉ sparseRay) ∧ (∃ k : ℕ, syrOdd z k = y t) then f z * rDiscInf z else 0 := by
        calc _ = ∑' k : ℕ, (∑' z : ℕ, G (k, z)) * rDiscInf (y t) := by rw [← tsum_mul_right]; exact tsum_congr fun k => by rw [hrow_k k]
          _ = ∑' k : ℕ, ∑' z : ℕ, G (k, z) * rDiscInf (y t) := tsum_congr fun k => tsum_mul_right.symm
          _ = ∑' p : ℕ × ℕ, G p * rDiscInf (y t) := ((hG_summ.mul_right _).tsum_prod' (fun k => (hG_summ.comp_injective (Prod.mk_right_injective k)).mul_right _)).symm
          _ = ∑' p : ℕ × ℕ, G (p.2, p.1) * rDiscInf (y t) := ((Equiv.prodComm ℕ ℕ).tsum_eq (fun p => G p * rDiscInf (y t))).symm
          _ = ∑' z : ℕ, ∑' k : ℕ, G (k, z) * rDiscInf (y t) := (hG_swap.mul_right _).tsum_prod' (fun z => (hcol_z z).1.summable)
          _ = _ := tsum_congr fun z => (hcol_z z).1.tsum_eq
      refine ⟨hk_abs, hk_bd.trans (le_mul_of_one_le_left (tsum_nonneg fun _ => abs_nonneg _) (by linarith [show (0 : ℝ) ≤ (y t : ℝ) by positivity])), heq, ?_⟩
      rw [abs_mul, abs_of_nonneg (rDiscInf_nonneg (y t))]
      exact (mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one (y t))).trans ((abs_tsum_le_tsum_abs_45a hk_abs).trans hk_bd)
    -- Step 4: Pointwise convergence `killedRecip n (y t) → a_∞^∘(y t) ≥ 0`, and `a_∞^∘(y t) * rDiscInf (y t) → killedCompFlux B`!
    have hkill_lim_t : ∀ t : ℕ,
        0 ≤ (syrRecip 0 (y t) + (∑' n : ℕ, extCut n (y t)) +
            (∑' k : ℕ, killedDiscPushIter k killedSource0 (y t)) +
            (∑' m : ℕ, ∑' k : ℕ, killedDiscPushIter k (killedSourceSucc m) (y t))) * rDiscInf (y t) := by
      intro t
      have hE_fin : Summable (fun n : ℕ => |extCut n (y t)|) := by
        refine summable_of_ne_finset_zero (s := Finset.range (y t + 1)) fun n hn => ?_
        rw [Finset.mem_range] at hn
        have hlt : y t < 3 ^ n := lt_of_lt_of_le (by omega : y t < n) (Nat.lt_pow_self (by decide : 1 < 3)).le
        unfold extCut; simp [show ¬ 3 ^ n ≤ y t by omega]
      have hQ0_s := (hkill_sum_f killedSource0 hsrc.2.1 heven.1 t).1
      have hQm_triple : Summable (fun p : ℕ × ℕ => |killedDiscPushIter p.2 (killedSourceSucc p.1) (y t)|) :=
        (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
          ⟨fun m => (hkill_sum_f (killedSourceSucc m) (hsrc.2.2.2.2.2.2 m).1 (heven.2.1 m) t).1,
           (hsrc.2.2.2.2.1.mul_left (3 * (y t : ℝ) + 1)).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
             fun m => (hkill_sum_f (killedSourceSucc m) (hsrc.2.2.2.2.2.2 m).1 (heven.2.1 m) t).2.1⟩
      -- Reindex `∑_m ∑_k = ∑_n ∑_{m < n}` for fixed `y t`:
      have hQm_re : Summable (fun n : ℕ => ∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) (y t)) ∧
          (∑' n : ℕ, ∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) (y t)) =
            ∑' m : ℕ, ∑' k : ℕ, killedDiscPushIter k (killedSourceSucc m) (y t) := by
        let H : ℕ × (ℕ × ℕ) → ℝ := fun r =>
          if r.2.1 + 1 + r.2.2 = r.1 then killedDiscPushIter r.2.2 (killedSourceSucc r.2.1) (y t) else 0
        have hcol : ∀ q : ℕ × ℕ, HasSum (fun n : ℕ => H (n, q)) (killedDiscPushIter q.2 (killedSourceSucc q.1) (y t)) ∧
            HasSum (fun n : ℕ => |H (n, q)|) |killedDiscPushIter q.2 (killedSourceSucc q.1) (y t)| := fun q =>
          ⟨(hasSum_ite_eq (q.1 + 1 + q.2) _).congr_fun fun n => by dsimp [H]; by_cases h : n = q.1 + 1 + q.2 <;> simp [h, eq_comm],
           (hasSum_ite_eq (q.1 + 1 + q.2) _).congr_fun fun n => by dsimp [H]; by_cases h : n = q.1 + 1 + q.2 <;> simp [h, eq_comm]⟩
        have hswap_abs : Summable (fun r : (ℕ × ℕ) × ℕ => |H (r.2, r.1)|) :=
          (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
            ⟨fun q => (hcol q).2.summable, hQm_triple.congr fun q => ((hcol q).2.tsum_eq).symm⟩
        have hH_abs : Summable (fun r : ℕ × (ℕ × ℕ) => |H r|) :=
          ((Equiv.prodComm (ℕ × ℕ) ℕ).summable_iff (f := fun r => |H r|)).mp hswap_abs
        have hH_summ : Summable H := Summable.of_abs hH_abs
        have hH_swap : Summable (fun r : (ℕ × ℕ) × ℕ => H (r.2, r.1)) := Summable.of_abs hswap_abs
        have hrow_n : ∀ n : ℕ, HasSum (fun q : ℕ × ℕ => H (n, q))
            (∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) (y t)) := fun n => by
          let S : Finset (ℕ × ℕ) := (Finset.range n).image (fun m => (m, n - 1 - m))
          have hout : ∀ q : ℕ × ℕ, q ∉ S → H (n, q) = 0 := fun q hq => by
            dsimp [H]; split_ifs with h
            · exfalso; apply hq; rw [Finset.mem_image]
              refine ⟨q.1, Finset.mem_range.mpr (by omega), ?_⟩
              ext
              · rfl
              · dsimp; omega
            · rfl
          have hfin : (∑ q ∈ S, H (n, q)) = ∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) (y t) := by
            have hinj : Set.InjOn (fun m : ℕ => (m, n - 1 - m)) ↑(Finset.range n) := fun _ _ _ _ h => congrArg Prod.fst h
            rw [Finset.sum_image hinj]
            exact Finset.sum_congr rfl fun m hm => by rw [Finset.mem_range] at hm; dsimp [H]; simp [show m + 1 + (n - 1 - m) = n by omega]
          rw [← hfin]; exact hasSum_sum_of_ne_finset_zero hout
        have hn_summ : Summable (fun n : ℕ => ∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) (y t)) := by
          have hr := (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hH_abs
          exact Summable.of_abs (hr.2.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => by
            rw [← (hrow_n n).tsum_eq]; exact abs_tsum_le_tsum_abs_45a (hr.1 n))
        refine ⟨hn_summ, ?_⟩
        calc (∑' n : ℕ, ∑ m ∈ Finset.range n, killedDiscPushIter (n - 1 - m) (killedSourceSucc m) (y t))
            = ∑' n : ℕ, ∑' q : ℕ × ℕ, H (n, q) := tsum_congr fun n => (hrow_n n).tsum_eq.symm
          _ = ∑' r : ℕ × (ℕ × ℕ), H r := (hH_summ.tsum_prod' (fun n => (hrow_n n).summable)).symm
          _ = ∑' r : (ℕ × ℕ) × ℕ, H (r.2, r.1) := ((Equiv.prodComm (ℕ × ℕ) ℕ).tsum_eq H).symm
          _ = ∑' q : ℕ × ℕ, ∑' n : ℕ, H (n, q) := hH_swap.tsum_prod' (fun q => (hcol q).1.summable)
          _ = ∑' q : ℕ × ℕ, killedDiscPushIter q.2 (killedSourceSucc q.1) (y t) := tsum_congr fun q => (hcol q).1.tsum_eq
          _ = _ := (Summable.of_abs hQm_triple).tsum_prod' (fun m => (Summable.of_abs hQm_triple).comp_injective (Prod.mk_right_injective m))
      have hb_summ : Summable (fun n : ℕ => killedRecipDiff n (y t)) :=
        (((Summable.of_abs hE_fin).add (Summable.of_abs hQ0_s)).add hQm_re.1).congr fun n => (killedRecipDiff_decomp_45a n (y t)).symm
      have hb_eq : (∑' n : ℕ, killedRecipDiff n (y t)) =
          (∑' n : ℕ, extCut n (y t)) + (∑' k : ℕ, killedDiscPushIter k killedSource0 (y t)) +
          (∑' m : ℕ, ∑' k : ℕ, killedDiscPushIter k (killedSourceSucc m) (y t)) := by
        rw [← hQm_re.2, ← (Summable.of_abs hE_fin).tsum_add (Summable.of_abs hQ0_s),
          ← ((Summable.of_abs hE_fin).add (Summable.of_abs hQ0_s)).tsum_add hQm_re.1]
        exact tsum_congr fun n => killedRecipDiff_decomp_45a n (y t)
      have htend : Tendsto (fun n : ℕ => killedRecip n (y t)) atTop
          (nhds (syrRecip 0 (y t) + ∑' n : ℕ, killedRecipDiff n (y t))) := by
        have h1 := (tendsto_const_nhds (x := syrRecip 0 (y t))).add hb_summ.hasSum.tendsto_sum_nat
        refine h1.congr fun n => ?_
        have htel := Finset.sum_range_sub (fun k => killedRecip k (y t)) n
        change ∑ k ∈ Finset.range n, killedRecipDiff k (y t) = killedRecip n (y t) - syrRecip 0 (y t) at htel
        linarith
      have hnn : 0 ≤ syrRecip 0 (y t) + ∑' n : ℕ, killedRecipDiff n (y t) :=
        ge_of_tendsto htend (eventually_atTop.mpr ⟨0, fun n _ => (killedDiscPush_nonneg_and_le_syr_45a n _).1⟩)
      rw [hb_eq] at hnn
      exact mul_nonneg (by linarith) (rDiscInf_nonneg (y t))
    -- Step 5: Show each of the 4 terms converges as `t → ∞` (`0`, `0`, `⟨q_0^∘, h_B⟩`, `∑_m ⟨q_{m+1}^∘, h_B⟩`)!
    have hT1 : Tendsto (fun t : ℕ => syrRecip 0 (y t) * rDiscInf (y t)) atTop (nhds 0) := by
      refine squeeze_zero (fun t => mul_nonneg (by unfold syrRecip; split_ifs <;> [exact div_nonneg (syrDensity_nonneg 0 _) (Nat.cast_nonneg _); exact le_rfl]) (rDiscInf_nonneg _))
        (fun t => ?_) ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hy_atTop)
      unfold syrRecip; simp only [hy_odd t, ↓reduceIte, syrDensity_zero]
      exact mul_le_of_le_one_right (by positivity) (rDiscInf_le_one _)
    have hT2 : Tendsto (fun t : ℕ => (∑' n : ℕ, extCut n (y t)) * rDiscInf (y t)) atTop (nhds 0) := by
      -- `|∑_n extCut n (y t)| ≤ 6 * (y t)^{-1/3} → 0` (since `2^n ≤ (3^n)^{2/3} ≤ (y t)^{2/3}` for `3^n ≤ y t`)!
      have hbound : ∀ t : ℕ, |(∑' n : ℕ, extCut n (y t)) * rDiscInf (y t)| ≤ 6 * (y t : ℝ) ^ (-(1 : ℝ) / 3) := by
        intro t
        have hy_pos : 0 < y t := by have := hy_odd t; omega
        have hy_rpos : (0 : ℝ) < (y t : ℝ) := by exact_mod_cast hy_pos
        set N := Nat.log 3 (y t) + 1
        have hout : ∀ n : ℕ, n ∉ Finset.range N → extCut n (y t) = 0 := fun n hn => by
          rw [Finset.mem_range] at hn
          have hlt : y t < 3 ^ n := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) (y t)) (Nat.pow_le_pow_right (by decide) (by omega))
          unfold extCut; simp [show ¬ 3 ^ n ≤ y t by omega]
        rw [tsum_eq_sum hout, abs_mul, abs_of_nonneg (rDiscInf_nonneg _)]
        refine (mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one _)).trans ?_
        have hsum_le : |∑ n ∈ Finset.range N, extCut n (y t)| ≤ (3 / (y t : ℝ)) * (2 : ℝ) ^ N := by
          calc _ ≤ ∑ n ∈ Finset.range N, |extCut n (y t)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ n ∈ Finset.range N, (3 * (2 : ℝ) ^ n / (y t : ℝ)) := Finset.sum_le_sum fun n _ => by
                unfold extCut syrRecipDiff
                by_cases hge : 3 ^ n ≤ y t
                · simp only [hge, hy_odd t, ↓reduceIte, abs_div, Nat.abs_cast]
                  exact div_le_div_of_nonneg_right (abs_syrDiff_le n (y t)) (Nat.cast_nonneg _)
                · simp only [hge, ↓reduceIte, abs_zero]; positivity
            _ = (3 / (y t : ℝ)) * ∑ n ∈ Finset.range N, (2 : ℝ) ^ n := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ (3 / (y t : ℝ)) * (2 : ℝ) ^ N := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hgeom := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) N
                rw [hgeom]; linarith
        -- Since `3^(N-1) ≤ y t` and `2^3 = 8 < 9 = 3^2`, `2^(N-1) ≤ (y t)^(2/3)`, hence `2^N ≤ 2 * (y t)^(2/3)`!
        have h2N : (2 : ℝ) ^ N ≤ 2 * (y t : ℝ) ^ ((2 : ℝ) / 3) := by
          have h3le : (3 : ℝ) ^ (Nat.log 3 (y t)) ≤ (y t : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 3 hy_pos.ne'
          have h2le3 : (2 : ℝ) ^ (Nat.log 3 (y t)) ≤ ((3 : ℝ) ^ (Nat.log 3 (y t))) ^ ((2 : ℝ) / 3) := by
            have hpow3 : ((2 : ℝ) ^ (Nat.log 3 (y t))) ^ (3 : ℕ) ≤ (((3 : ℝ) ^ (Nat.log 3 (y t))) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
              rw [← Real.rpow_natCast (((3 : ℝ) ^ (Nat.log 3 (y t))) ^ ((2 : ℝ) / 3)) 3,
                ← Real.rpow_mul (by positivity), show ((2 : ℝ) / 3) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
              rw [← pow_mul, ← pow_mul, mul_comm (Nat.log 3 (y t)) 3, mul_comm (Nat.log 3 (y t)) 2, pow_mul, pow_mul]
              exact pow_le_pow_left₀ (by positivity) (by norm_num : (2 : ℝ) ^ 3 ≤ (3 : ℝ) ^ 2) _
            by_contra hlt; push Not at hlt
            have := pow_lt_pow_left₀ hlt (by positivity) (by decide : 3 ≠ 0); linarith
          have hpow_mono : ((3 : ℝ) ^ (Nat.log 3 (y t))) ^ ((2 : ℝ) / 3) ≤ (y t : ℝ) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) h3le (by positivity)
          dsimp [N]; rw [pow_succ]; linarith
        calc |∑ n ∈ Finset.range N, extCut n (y t)|
            ≤ (3 / (y t : ℝ)) * (2 * (y t : ℝ) ^ ((2 : ℝ) / 3)) :=
              hsum_le.trans (mul_le_mul_of_nonneg_left h2N (by positivity))
          _ = 6 * ((y t : ℝ) ^ ((2 : ℝ) / 3) / (y t : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = 6 * (y t : ℝ) ^ (-(1 : ℝ) / 3) := by rw [← Real.rpow_sub hy_rpos]; congr 2; norm_num
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim_rpow : Tendsto (fun t : ℕ => 6 * (y t : ℝ) ^ (-(1 : ℝ) / 3)) atTop (nhds 0) := by
        have hneg : -(1 : ℝ) / 3 = -((1 : ℝ) / 3) := by ring
        simp_rw [hneg]
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
          (tendsto_natCast_atTop_atTop.comp hy_atTop)).const_mul 6
      exact squeeze_zero (fun _ => norm_nonneg _) (fun t => by rw [Real.norm_eq_abs]; exact hbound t) hlim_rpow
    -- Helper: dominated convergence for any odd-supported `f ∈ ℓ¹`:
    have hTf : ∀ (f : ℕ → ℝ) (hf : Summable fun x : ℕ => |f x|) (hodd : ∀ x, x % 2 ≠ 1 → f x = 0),
        Tendsto (fun t : ℕ => (∑' k : ℕ, killedDiscPushIter k f (y t)) * rDiscInf (y t)) atTop
          (nhds (∑' z : ℕ, if z % 2 = 1 ∧ (∀ i : ℕ, syrOdd z i ∉ sparseRay) ∧ inDivComp B z then f z * rDiscInf z else 0)) := by
      intro f hf hodd
      have heq_t : ∀ t : ℕ, (∑' k : ℕ, killedDiscPushIter k f (y t)) * rDiscInf (y t) =
          ∑' z : ℕ, if z % 2 = 1 ∧ (∀ i : ℕ, syrOdd z i ∉ sparseRay) ∧ (∃ k : ℕ, syrOdd z k = y t) then f z * rDiscInf z else 0 :=
        fun t => (hkill_sum_f f hf hodd t).2.2.1
      simp_rw [heq_t]
      refine tendsto_tsum_of_dominated_convergence hf (fun z => ?_) (eventually_atTop.mpr ⟨0, fun t _ z => ?_⟩)
      · by_cases hc : z % 2 = 1 ∧ (∀ i : ℕ, syrOdd z i ∉ sparseRay) ∧ inDivComp B z
        · have hrel : divCompSetoid.r ⟨z, hc.1, hc.2.2.1.2⟩ ⟨r', hr'_odd, hr'_div⟩ :=
            Quotient.exact (hc.2.2.2.trans hr'_in.2.symm)
          rcases hrel with ⟨a, b, hab⟩
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨b, fun t ht => ?_⟩)
          have hex : ∃ k : ℕ, syrOdd z k = y t :=
            ⟨a + (t - b), by rw [syrOdd_add_45a, hab, ← syrOdd_add_45a, show b + (t - b) = t by omega]⟩
          simp [hc, hex]
        · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t _ => ?_⟩)
          have hno : ¬ (z % 2 = 1 ∧ (∀ i : ℕ, syrOdd z i ∉ sparseRay) ∧ (∃ k : ℕ, syrOdd z k = y t)) := by
            rintro ⟨hzo, hnev, k, hk⟩
            have hdiv_z : IsDivergentOrbit z := (isDivergentOrbit_syrOdd_iff_45a hzo k).mp (hk ▸ hy_div t)
            have hy_in : inDivComp B (syrOdd z k) := by rw [hk]; exact (inDivComp_syrOdd_iff hr'_odd t).mp hr'_in
            have hin_z : inDivComp B z := (inDivComp_syrOdd_iff hzo k).mpr hy_in
            exact hc ⟨hzo, hnev, hin_z⟩
          simp [hc, hno]
      · rw [Real.norm_eq_abs]; split_ifs
        · rw [abs_mul, abs_of_nonneg (rDiscInf_nonneg z)]; exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
        · simp
    have hT3 := hTf killedSource0 hsrc.2.1 heven.1
    have hT4 : Tendsto (fun t : ℕ => (∑' m : ℕ, ∑' k : ℕ, killedDiscPushIter k (killedSourceSucc m) (y t)) * rDiscInf (y t)) atTop
        (nhds (∑' m : ℕ, ∑' z : ℕ, if z % 2 = 1 ∧ (∀ i : ℕ, syrOdd z i ∉ sparseRay) ∧ inDivComp B z then
          killedSourceSucc m z * rDiscInf z else 0)) := by
      have hrew : ∀ t : ℕ, (∑' m : ℕ, ∑' k : ℕ, killedDiscPushIter k (killedSourceSucc m) (y t)) * rDiscInf (y t) =
          ∑' m : ℕ, (∑' k : ℕ, killedDiscPushIter k (killedSourceSucc m) (y t)) * rDiscInf (y t) := fun t => tsum_mul_right.symm
      simp_rw [hrew]
      exact tendsto_tsum_of_dominated_convergence hsrc.2.2.2.2.1
        (fun m => hTf (killedSourceSucc m) (hsrc.2.2.2.2.2.2 m).1 (heven.2.1 m))
        (eventually_atTop.mpr ⟨0, fun t _ m => by
          rw [Real.norm_eq_abs]; exact (hkill_sum_f (killedSourceSucc m) (hsrc.2.2.2.2.2.2 m).1 (heven.2.1 m) t).2.2.2⟩)
    have htot := ((hT1.add hT2).add hT3).add hT4
    rw [zero_add, zero_add] at htot
    change Tendsto _ atTop (nhds (killedCompFlux B)) at htot
    exact ge_of_tendsto (htot.congr fun t => by ring) (eventually_atTop.mpr ⟨0, fun t _ => hkill_lim_t t⟩)

/-! ### Block D: Fejér `L²` Energy Lower Bound `liminf_{L → ∞} E_L^* ≥ (F_R^*)^2 > 0` & Pillar 3B Flagship -/

private lemma fejerWeight_nonneg_45a (L : ℕ) (ℓ : ℤ) (hℓ : ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)) :
    0 ≤ fejerWeight L ℓ := by
  unfold fejerWeight
  split_ifs with hL0
  · exact le_rfl
  · rw [Finset.mem_Icc] at hℓ
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have habs : (|ℓ| : ℝ) ≤ (L : ℝ) := by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |ℓ| ≤ (L : ℤ))
    exact mul_nonneg (mul_nonneg (by positivity) (by rw [sub_nonneg, div_le_one hLpos]; exact habs))
      (fejerKernel_nonneg _ _)

private lemma fejerL2Sq_nonneg_45a (L : ℕ) (f : ℤ → ℂ) : 0 ≤ fejerL2Sq L f :=
  Finset.sum_nonneg fun ℓ hℓ => mul_nonneg (fejerWeight_nonneg_45a L ℓ hℓ) (sq_nonneg _)

private lemma fejerL2Sq_sqrt_add_le_45a (L : ℕ) (f g : ℤ → ℂ) :
    Real.sqrt (fejerL2Sq L (fun ℓ => f ℓ + g ℓ)) ≤
      Real.sqrt (fejerL2Sq L f) + Real.sqrt (fejerL2Sq L g) := by
  have hf_nn := fejerL2Sq_nonneg_45a L f
  have hg_nn := fejerL2Sq_nonneg_45a L g
  have hfg_nn := fejerL2Sq_nonneg_45a L (fun ℓ => f ℓ + g ℓ)
  -- Cauchy–Schwarz on `∑ w_ℓ ‖f ℓ‖ ‖g ℓ‖ ≤ √(∑ w_ℓ ‖f ℓ‖^2) * √(∑ w_ℓ ‖g ℓ‖^2)`!
  have hcs : (∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), fejerWeight L ℓ * (‖f ℓ‖ * ‖g ℓ‖)) ≤
      Real.sqrt (fejerL2Sq L f) * Real.sqrt (fejerL2Sq L g) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1))
      (fun ℓ => Real.sqrt (fejerWeight L ℓ) * ‖f ℓ‖) (fun ℓ => Real.sqrt (fejerWeight L ℓ) * ‖g ℓ‖)
    have h1 : (∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        (Real.sqrt (fejerWeight L ℓ) * ‖f ℓ‖) * (Real.sqrt (fejerWeight L ℓ) * ‖g ℓ‖)) =
        ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), fejerWeight L ℓ * (‖f ℓ‖ * ‖g ℓ‖) :=
      Finset.sum_congr rfl fun ℓ hℓ => by
        rw [show (Real.sqrt (fejerWeight L ℓ) * ‖f ℓ‖) * (Real.sqrt (fejerWeight L ℓ) * ‖g ℓ‖) =
            (Real.sqrt (fejerWeight L ℓ) * Real.sqrt (fejerWeight L ℓ)) * (‖f ℓ‖ * ‖g ℓ‖) by ring,
          Real.mul_self_sqrt (fejerWeight_nonneg_45a L ℓ hℓ)]
    have h2 : (∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), (Real.sqrt (fejerWeight L ℓ) * ‖f ℓ‖) ^ 2) = fejerL2Sq L f :=
      Finset.sum_congr rfl fun ℓ hℓ => by rw [mul_pow, Real.sq_sqrt (fejerWeight_nonneg_45a L ℓ hℓ)]
    have h3 : (∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), (Real.sqrt (fejerWeight L ℓ) * ‖g ℓ‖) ^ 2) = fejerL2Sq L g :=
      Finset.sum_congr rfl fun ℓ hℓ => by rw [mul_pow, Real.sq_sqrt (fejerWeight_nonneg_45a L ℓ hℓ)]
    rw [h1, h2, h3] at hsq
    have hlhs_nn : 0 ≤ ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), fejerWeight L ℓ * (‖f ℓ‖ * ‖g ℓ‖) :=
      Finset.sum_nonneg fun ℓ hℓ => mul_nonneg (fejerWeight_nonneg_45a L ℓ hℓ) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [← Real.sqrt_mul hf_nn]
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt (mul_nonneg hf_nn hg_nn)]; exact hsq) (Real.sqrt_nonneg _)
  have hle : fejerL2Sq L (fun ℓ => f ℓ + g ℓ) ≤ (Real.sqrt (fejerL2Sq L f) + Real.sqrt (fejerL2Sq L g)) ^ 2 := by
    calc fejerL2Sq L (fun ℓ => f ℓ + g ℓ)
        ≤ ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), fejerWeight L ℓ * (‖f ℓ‖ + ‖g ℓ‖) ^ 2 :=
          Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) (fejerWeight_nonneg_45a L ℓ hℓ)
      _ = fejerL2Sq L f + 2 * (∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), fejerWeight L ℓ * (‖f ℓ‖ * ‖g ℓ‖)) + fejerL2Sq L g := by
          unfold fejerL2Sq
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ fejerL2Sq L f + 2 * (Real.sqrt (fejerL2Sq L f) * Real.sqrt (fejerL2Sq L g)) + fejerL2Sq L g := by linarith
      _ = (Real.sqrt (fejerL2Sq L f) + Real.sqrt (fejerL2Sq L g)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hf_nn, Real.sq_sqrt hg_nn]; ring
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hle⟩

private lemma fejerL2Sq_one_sub_omega_le_45a {L : ℕ} (hL : 1 ≤ L) :
    fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ) ≤ 4 / (fejerOrder L : ℝ) := by
  have hLne : L ≠ 0 := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hM1 : 1 ≤ fejerOrder L := le_max_left _ _
  have hsum_w1 : (∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) = 1 := by
    have hfk := fejerKernel_eq_sum hL (0 : ℝ)
    rw [fejerKernel_zero_phase hL] at hfk
    have hre := congrArg Complex.re hfk
    rw [Complex.ofReal_re, Complex.re_sum] at hre
    have hsum_Icc : ∑ k ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), (1 - (|k| : ℝ) / (L : ℝ)) = (L : ℝ) := by
      have h1 : (∑ k ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
          (((1 - (|k| : ℝ) / (L : ℝ) : ℝ) : ℂ) * cPhase (2 * Real.pi * (k : ℝ) * 0)).re) =
          ∑ k ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), (1 - (|k| : ℝ) / (L : ℝ)) :=
        Finset.sum_congr rfl fun k _ => by unfold cPhase; simp
      linarith
    rw [← Finset.mul_sum, hsum_Icc, one_div, inv_mul_cancel₀ hLpos.ne']
  calc fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ)
      ≤ ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
          ((1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) * (4 / (fejerOrder L : ℝ)) := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        rw [Finset.mem_Icc] at hℓ
        have habs : (|ℓ| : ℝ) ≤ (L : ℝ) := by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |ℓ| ≤ (L : ℤ))
        have hfac_nn : 0 ≤ (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ)) :=
          mul_nonneg (by positivity) (by rw [sub_nonneg, div_le_one hLpos]; exact habs)
        have h1om_eq : ‖1 - omegaPhase ℓ‖ = ‖1 - cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))‖ := by
          have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
          have hom : omegaPhase ℓ = starRingEnd ℂ (cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) := by
            unfold omegaPhase dyadicFreq cPhase
            rw [← Complex.exp_conj]; congr 1
            simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
            push_cast; field_simp [hlog2]
          rw [hom]
          have hconj : starRingEnd ℂ (1 - cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) =
              1 - starRingEnd ℂ (cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) := by simp
          rw [← hconj, Complex.norm_conj]
        unfold fejerWeight; simp only [hLne, ↓reduceIte]; rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hfac_nn
        rw [h1om_eq]; exact fejerKernel_mul_norm_sub_one_sq_le hM1 _
    _ = (∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) * (4 / (fejerOrder L : ℝ)) := by
        rw [← Finset.sum_mul]
    _ = 4 / (fejerOrder L : ℝ) := by rw [hsum_w1, one_mul]

private lemma fejerOrder_tendsto_atTop_45a : Tendsto (fun L : ℕ => (fejerOrder L : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun L : ℕ => (L : ℝ) ^ ((1 : ℝ) / 10) - 1) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono (fun L => ?_) h1
  have hle : (Nat.floor ((L : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) ≤ (fejerOrder L : ℝ) := by
    exact_mod_cast le_max_right 1 (Nat.floor ((L : ℝ) ^ ((1 : ℝ) / 10)))
  have hfl := Nat.sub_one_lt_floor ((L : ℝ) ^ ((1 : ℝ) / 10))
  linarith

private lemma fejerL2Sq_one_sub_omega_tendsto_zero_45a :
    Tendsto (fun L : ℕ => fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ)) atTop (nhds 0) := by
  have hlim : Tendsto (fun L : ℕ => 4 / (fejerOrder L : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp fejerOrder_tendsto_atTop_45a).const_mul 4
  exact squeeze_zero' (eventually_atTop.mpr ⟨1, fun L _ => fejerL2Sq_nonneg_45a L _⟩)
    (eventually_atTop.mpr ⟨1, fun L hL => fejerL2Sq_one_sub_omega_le_45a hL⟩) hlim

private lemma fejerL2Sq_sparseCutoffConst_tendsto_zero_45a :
    Tendsto (fun L : ℕ => fejerL2Sq L sparseCutoffConst) atTop (nhds 0) := by
  -- Step 1: `fejerL2Sq L twistedCutoffConst → 0` via `twistedCutoffConst_eq_one_sub_omega_mul_zetaRho1` and `norm_zetaRho1Lim_le`!
  have hC3_zero : Tendsto (fun L : ℕ => fejerL2Sq L twistedCutoffConst) atTop (nhds 0) := by
    have hlog_bd : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 40 * x ^ ((1 : ℝ) / 40) := fun x hx => by
      have h1 : Real.log (x ^ ((1 : ℝ) / 40)) ≤ x ^ ((1 : ℝ) / 40) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)).trans (by linarith)
      rw [Real.log_rpow (by linarith)] at h1; linarith
    have hM_ge : ∀ L : ℕ, 1024 ≤ L → (L : ℝ) ^ ((1 : ℝ) / 10) / 2 ≤ (fejerOrder L : ℝ) := fun L hL => by
      have hL1024 : (1024 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have h2_le : (2 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := by
        have h1 : (2 : ℝ) ^ (10 : ℕ) ≤ ((L : ℝ) ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) := by
          rw [← Real.rpow_natCast ((L : ℝ) ^ ((1 : ℝ) / 10)) 10, ← Real.rpow_mul (by positivity),
            show ((1 : ℝ) / 10) * (10 : ℕ) = 1 by norm_num, Real.rpow_one]; norm_num; linarith
        by_contra hlt; push Not at hlt
        have := pow_lt_pow_left₀ hlt (by positivity) (by decide : 10 ≠ 0); linarith
      have hfl := Nat.sub_one_lt_floor ((L : ℝ) ^ ((1 : ℝ) / 10))
      have hle : (Nat.floor ((L : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) ≤ (fejerOrder L : ℝ) := by
        exact_mod_cast le_max_right 1 _
      linarith
    have hM_le : ∀ L : ℕ, 1 ≤ L → (fejerOrder L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := fun L hL => by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have h1 : (1 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := Real.one_le_rpow hL1 (by norm_num)
      unfold fejerOrder; push_cast
      exact max_le h1 (Nat.floor_le (by positivity))
    have hbd : ∀ L : ℕ, 1024 ≤ L →
        fejerL2Sq L twistedCutoffConst ≤
          ‖twistedCutoffConst 0‖ ^ 2 * (L : ℝ) ^ (-(9 : ℝ) / 10) +
          (33 * 40) ^ 2 * 8 * ((2 + (L : ℝ)) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10)) := by
      intro L hL
      have hL1 : 1 ≤ L := by omega
      have hLne : L ≠ 0 := by omega
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1) := by rw [Finset.mem_Icc]; omega
      unfold fejerL2Sq
      rw [← Finset.add_sum_erase _ _ h0mem]
      have h0_bd : fejerWeight L 0 * ‖twistedCutoffConst 0‖ ^ 2 ≤ ‖twistedCutoffConst 0‖ ^ 2 * (L : ℝ) ^ (-(9 : ℝ) / 10) := by
        unfold fejerWeight; simp only [hLne, ↓reduceIte, abs_zero, Int.cast_zero, zero_div, sub_zero, mul_one, zero_mul]
        rw [fejerKernel_zero_phase (show 1 ≤ fejerOrder L from le_max_left _ _)]
        have hdiv : (fejerOrder L : ℝ) / (L : ℝ) ≤ (L : ℝ) ^ (-(9 : ℝ) / 10) := by
          calc (fejerOrder L : ℝ) / (L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) / (L : ℝ) ^ (1 : ℝ) := by
                rw [Real.rpow_one]; exact div_le_div_of_nonneg_right (hM_le L hL1) hLpos.le
            _ = (L : ℝ) ^ (-(9 : ℝ) / 10) := by rw [← Real.rpow_sub hLpos]; norm_num
        calc 1 / (L : ℝ) * (fejerOrder L : ℝ) * ‖twistedCutoffConst 0‖ ^ 2 = ‖twistedCutoffConst 0‖ ^ 2 * ((fejerOrder L : ℝ) / (L : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
      have hrest : (∑ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0, fejerWeight L ℓ * ‖twistedCutoffConst ℓ‖ ^ 2) ≤
          (33 * 40) ^ 2 * 8 * ((2 + (L : ℝ)) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10)) := by
        have hC_pos : 0 ≤ 33 * (40 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 40)) := by positivity
        have hterm : ∀ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0,
            fejerWeight L ℓ * ‖twistedCutoffConst ℓ‖ ^ 2 ≤
              (33 * (40 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 40))) ^ 2 * (fejerWeight L ℓ * ‖1 - omegaPhase ℓ‖ ^ 2) := by
          intro ℓ hℓ
          have hℓ0 : ℓ ≠ 0 := (Finset.mem_erase.mp hℓ).1
          have hℓIcc := Finset.mem_erase.mp hℓ |>.2
          rw [Finset.mem_Icc] at hℓIcc
          have habs : (|ℓ| : ℝ) ≤ (L : ℝ) := by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |ℓ| ≤ (L : ℤ))
          have hnorm : ‖twistedCutoffConst ℓ‖ ≤ 33 * (40 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 40)) * ‖1 - omegaPhase ℓ‖ := by
            rw [twistedCutoffConst_eq_one_sub_omega_mul_zetaRho1 hℓ0, norm_mul, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            calc ‖zetaRho1Lim ℓ‖ ≤ 33 * Real.log (2 + (|ℓ| : ℝ)) := norm_zetaRho1Lim_le hℓ0
              _ ≤ 33 * Real.log (2 + (L : ℝ)) := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by norm_num)
              _ ≤ 33 * (40 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 40)) := mul_le_mul_of_nonneg_left (hlog_bd (2 + (L : ℝ)) (by linarith)) (by norm_num)
          have hsq : ‖twistedCutoffConst ℓ‖ ^ 2 ≤ (33 * (40 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 40))) ^ 2 * ‖1 - omegaPhase ℓ‖ ^ 2 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          calc fejerWeight L ℓ * ‖twistedCutoffConst ℓ‖ ^ 2
              ≤ fejerWeight L ℓ * ((33 * (40 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 40))) ^ 2 * ‖1 - omegaPhase ℓ‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hsq (fejerWeight_nonneg_45a L ℓ (Finset.mem_Icc.mpr hℓIcc))
            _ = _ := by ring
        have hsub_le : (∑ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0, fejerWeight L ℓ * ‖1 - omegaPhase ℓ‖ ^ 2) ≤
            fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun ℓ hℓ _ =>
            mul_nonneg (fejerWeight_nonneg_45a L ℓ hℓ) (sq_nonneg _)
        calc (∑ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0, fejerWeight L ℓ * ‖twistedCutoffConst ℓ‖ ^ 2)
            ≤ (33 * (40 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 40))) ^ 2 *
                ∑ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0, fejerWeight L ℓ * ‖1 - omegaPhase ℓ‖ ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
          _ ≤ (33 * (40 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 40))) ^ 2 * (4 / (fejerOrder L : ℝ)) :=
              mul_le_mul_of_nonneg_left (hsub_le.trans (fejerL2Sq_one_sub_omega_le_45a hL1)) (sq_nonneg _)
          _ ≤ (33 * (40 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 40))) ^ 2 * (8 / (L : ℝ) ^ ((1 : ℝ) / 10)) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have hMpos : (0 : ℝ) < (fejerOrder L : ℝ) := by
                exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (Nat.floor ((L : ℝ) ^ ((1 : ℝ) / 10)))))
              rw [div_le_div_iff₀ hMpos (by positivity)]; linarith [hM_ge L hL]
          _ = (33 * 40) ^ 2 * 8 * ((2 + (L : ℝ)) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10)) := by
              have hrp : ((2 + (L : ℝ)) ^ ((1 : ℝ) / 40)) ^ 2 = (2 + (L : ℝ)) ^ ((1 : ℝ) / 20) := by
                rw [← Real.rpow_natCast ((2 + (L : ℝ)) ^ ((1 : ℝ) / 40)) 2, ← Real.rpow_mul (by positivity)]
                congr 1; norm_num
              rw [mul_pow, mul_pow, hrp]; ring
      linarith
    have hlim1 : Tendsto (fun L : ℕ => ‖twistedCutoffConst 0‖ ^ 2 * (L : ℝ) ^ (-(9 : ℝ) / 10)) atTop (nhds 0) := by
      have hneg : -(9 : ℝ) / 10 = -((9 : ℝ) / 10) := by ring
      simp_rw [hneg]
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp tendsto_natCast_atTop_atTop).const_mul (‖twistedCutoffConst 0‖ ^ 2)
    have hlim2 : Tendsto (fun L : ℕ => (33 * 40) ^ 2 * 8 * ((2 + (L : ℝ)) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10))) atTop (nhds 0) := by
      have hdom : ∀ L : ℕ, 1024 ≤ L → (2 + (L : ℝ)) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10) ≤
          2 * (L : ℝ) ^ (-(1 : ℝ) / 20) := fun L hL => by
        have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
        have h2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 2 ≤ L by omega)
        have h2L : 2 + (L : ℝ) ≤ 2 * (L : ℝ) := by linarith
        calc (2 + (L : ℝ)) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10)
            ≤ (2 * (L : ℝ)) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10) :=
              div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) h2L (by norm_num)) (by positivity)
          _ = (2 : ℝ) ^ ((1 : ℝ) / 20) * ((L : ℝ) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10)) := by
              rw [Real.mul_rpow (by norm_num) hLpos.le]; ring
          _ ≤ 2 * (L : ℝ) ^ (-(1 : ℝ) / 20) := by
              rw [← Real.rpow_sub hLpos, show ((1 : ℝ) / 20) - ((1 : ℝ) / 10) = -(1 : ℝ) / 20 by norm_num]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 20 ≤ 1)).trans (by norm_num)
      have h0 : Tendsto (fun L : ℕ => 2 * (L : ℝ) ^ (-(1 : ℝ) / 20)) atTop (nhds 0) := by
        have hneg : -(1 : ℝ) / 20 = -((1 : ℝ) / 20) := by ring
        simp_rw [hneg]
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop).const_mul 2
      have hq0 := squeeze_zero' (eventually_atTop.mpr ⟨1024, fun L _ => by positivity⟩)
        (eventually_atTop.mpr ⟨1024, hdom⟩) h0
      simpa using hq0.const_mul ((33 * 40) ^ 2 * 8)
    have hsum0 := hlim1.add hlim2
    rw [add_zero] at hsum0
    exact squeeze_zero' (eventually_atTop.mpr ⟨1024, fun L _ => fejerL2Sq_nonneg_45a L _⟩)
      (eventually_atTop.mpr ⟨1024, hbd⟩) hsum0
  -- Step 2: `sparseCutoffConst ℓ = twistedCutoffConst ℓ + (1 - omegaPhase ℓ) * sparseQ0Mellin ℓ`!
  set Mq : ℝ := ∑' y : ℕ, |sparseQ0 y|
  have hMq_nn : 0 ≤ Mq := tsum_nonneg fun _ => abs_nonneg _
  have hQ0_bd : ∀ ℓ : ℤ, ‖sparseQ0Mellin ℓ‖ ≤ Mq := fun ℓ => by
    unfold sparseQ0Mellin
    have hs : Summable (fun y : ℕ => ‖if y % 2 = 1 then (sparseQ0 y : ℂ) * dyadicPhase ℓ (y : ℝ) else 0‖) :=
      killed_and_sparse_sources_l1_45a.2.2.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun y => by
        split_ifs <;> simp [dyadicPhase_norm]
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun y => by split_ifs <;> simp [dyadicPhase_norm])
      killed_and_sparse_sources_l1_45a.2.2.1)
  have hshift_zero : Tendsto (fun L : ℕ => fejerL2Sq L (fun ℓ => (1 - omegaPhase ℓ) * sparseQ0Mellin ℓ)) atTop (nhds 0) := by
    have hlim : Tendsto (fun L : ℕ => Mq ^ 2 * fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ)) atTop (nhds 0) := by
      simpa using fejerL2Sq_one_sub_omega_tendsto_zero_45a.const_mul (Mq ^ 2)
    exact squeeze_zero (fun L => fejerL2Sq_nonneg_45a L _) (fun L => by
      unfold fejerL2Sq; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      rw [norm_mul, mul_pow]
      have h1 : ‖1 - omegaPhase ℓ‖ ^ 2 * ‖sparseQ0Mellin ℓ‖ ^ 2 ≤ ‖1 - omegaPhase ℓ‖ ^ 2 * Mq ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hQ0_bd ℓ) 2) (sq_nonneg _)
      calc fejerWeight L ℓ * (‖1 - omegaPhase ℓ‖ ^ 2 * ‖sparseQ0Mellin ℓ‖ ^ 2)
          ≤ fejerWeight L ℓ * (‖1 - omegaPhase ℓ‖ ^ 2 * Mq ^ 2) := mul_le_mul_of_nonneg_left h1 (fejerWeight_nonneg_45a L ℓ hℓ)
        _ = Mq ^ 2 * (fejerWeight L ℓ * ‖1 - omegaPhase ℓ‖ ^ 2) := by ring) hlim
  have htot_lim : Tendsto (fun L : ℕ => 2 * fejerL2Sq L twistedCutoffConst +
      2 * fejerL2Sq L (fun ℓ => (1 - omegaPhase ℓ) * sparseQ0Mellin ℓ)) atTop (nhds 0) := by
    simpa using (hC3_zero.const_mul 2).add (hshift_zero.const_mul 2)
  refine squeeze_zero (fun L => fejerL2Sq_nonneg_45a L _) (fun L => ?_) htot_lim
  have heq : sparseCutoffConst = fun ℓ => twistedCutoffConst ℓ + (1 - omegaPhase ℓ) * sparseQ0Mellin ℓ :=
    funext fun ℓ => by linear_combination (sparseCutoffConst_shift_and_zero_45a ℓ).1
  rw [heq]
  have hsq := fejerL2Sq_sqrt_add_le_45a L twistedCutoffConst (fun ℓ => (1 - omegaPhase ℓ) * sparseQ0Mellin ℓ)
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
  rw [Real.sq_sqrt (fejerL2Sq_nonneg_45a L _)] at h2
  have ha := Real.sq_sqrt (fejerL2Sq_nonneg_45a L twistedCutoffConst)
  have hb := Real.sq_sqrt (fejerL2Sq_nonneg_45a L (fun ℓ => (1 - omegaPhase ℓ) * sparseQ0Mellin ℓ))
  nlinarith [sq_nonneg (Real.sqrt (fejerL2Sq L twistedCutoffConst) - Real.sqrt (fejerL2Sq L (fun ℓ => (1 - omegaPhase ℓ) * sparseQ0Mellin ℓ)))]

/-- Untwisted atomic approximant `G_*(ℓ) = F_R^* (Q^*)^{i τ_ℓ} + ∑'_B F_B^∘ Q(r_B)^{i τ_ℓ}`. -/
private noncomputable def sparseUntwistedFourier_45a (ℓ : ℤ) : ℂ :=
  (sparseRayFlux : ℂ) * dyadicPhase ℓ test28RayQ +
    ∑' B : DivComp, (killedCompFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B))

/-- Pointwise untwisted limit `sparseUntwistedLimit_45a ℓ z` matching `sparseSourceLimit ℓ z` modulo powers of `ω_ℓ`. -/
private noncomputable def sparseUntwistedLimit_45a (ℓ : ℤ) (z : ℕ) : ℂ :=
  if _ : ∃ k : ℕ, syrOdd z k ∈ sparseRay then
    (fate1Harmonic_45a z : ℂ) * dyadicPhase ℓ test28RayQ
  else if hdiv : z % 2 = 1 ∧ IsDivergentOrbit z then
    let B : DivComp := Quotient.mk divCompSetoid ⟨z, hdiv.1, hdiv.2⟩
    (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B))
  else 0

private lemma norm_omegaPhase_zpow_sub_one_le_45a (ℓ : ℤ) (d : ℤ) :
    ‖(omegaPhase ℓ) ^ d - 1‖ ≤ (|d| : ℝ) * ‖1 - omegaPhase ℓ‖ := by
  have hnat : ∀ n : ℕ, ‖(omegaPhase ℓ) ^ n - 1‖ ≤ (n : ℝ) * ‖1 - omegaPhase ℓ‖ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : (omegaPhase ℓ) ^ (n + 1) - 1 = (omegaPhase ℓ) ^ n * (omegaPhase ℓ - 1) + ((omegaPhase ℓ) ^ n - 1) := by
        rw [pow_succ]; ring
      rw [hsplit]
      calc ‖(omegaPhase ℓ) ^ n * (omegaPhase ℓ - 1) + ((omegaPhase ℓ) ^ n - 1)‖
          ≤ ‖(omegaPhase ℓ) ^ n * (omegaPhase ℓ - 1)‖ + ‖(omegaPhase ℓ) ^ n - 1‖ := norm_add_le _ _
        _ = ‖1 - omegaPhase ℓ‖ + ‖(omegaPhase ℓ) ^ n - 1‖ := by
            rw [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul, norm_sub_rev]
        _ ≤ ‖1 - omegaPhase ℓ‖ + (n : ℝ) * ‖1 - omegaPhase ℓ‖ := by linarith
        _ = ((n + 1 : ℕ) : ℝ) * ‖1 - omegaPhase ℓ‖ := by push_cast; ring
  rcases Int.natAbs_eq d with hpos | hneg
  · conv_lhs => rw [hpos, zpow_natCast]
    have habs : (|d| : ℝ) = (d.natAbs : ℝ) := by rw [hpos]; simp
    rw [habs]; exact hnat d.natAbs
  · conv_lhs => rw [hneg, zpow_neg, zpow_natCast]
    have hne : (omegaPhase ℓ) ^ d.natAbs ≠ 0 := pow_ne_zero _ (omegaPhase_ne_zero ℓ)
    have hnorm_inv : ‖((omegaPhase ℓ) ^ d.natAbs)⁻¹ - 1‖ = ‖(omegaPhase ℓ) ^ d.natAbs - 1‖ := by
      have h1 : ((omegaPhase ℓ) ^ d.natAbs)⁻¹ - 1 = -((omegaPhase ℓ) ^ d.natAbs)⁻¹ * ((omegaPhase ℓ) ^ d.natAbs - 1) := by
        field_simp [hne]; ring
      rw [h1, norm_mul, norm_neg, norm_inv, norm_pow, omegaPhase_norm, one_pow, inv_one, one_mul]
    have habs : (|d| : ℝ) = (d.natAbs : ℝ) := by rw [hneg]; simp
    rw [hnorm_inv, habs]; exact hnat d.natAbs

/-- Summability of `killedCompFlux B` and exact equality between `sparseUntwistedFourier_45a ℓ` and the untwisted source sum! -/
private lemma sparseUntwistedFourier_eq_source_sum_45a (ℓ : ℤ) :
    Summable (fun B : DivComp => killedCompFlux B) ∧
    sparseUntwistedFourier_45a ℓ =
      (∑' z : ℕ, if z % 2 = 1 then (sparseQ0 z : ℂ) * sparseUntwistedLimit_45a ℓ z else 0) +
      ∑' m : ℕ, ∑' z : ℕ, if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * sparseUntwistedLimit_45a ℓ z else 0 := by
  have hsrc := killed_and_sparse_sources_l1_45a
  have heven := sources_even_zero_45a
  -- Step 1: For any `f ∈ ℓ¹`, `∑'_{z odd, never hits R, div} f(z) * rDiscInf z * dyadicPhase ℓ (bernsteinHeight (compRep [z]))`
  -- equals `∑'_B (∑'_{z odd, never hits R, inDivComp B z} f(z) * rDiscInf z) * dyadicPhase ℓ (bernsteinHeight (compRep B))`!
  have hcomp_group : ∀ (f : ℕ → ℝ) (hf : Summable fun x : ℕ => |f x|) (_ : ∀ x, x % 2 ≠ 1 → f x = 0),
      Summable (fun B : DivComp => |∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then f z * rDiscInf z else 0|) ∧
      (∑' B : DivComp, |∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then f z * rDiscInf z else 0|) ≤ ∑' z : ℕ, |f z| ∧
      (∑' z : ℕ, if h : z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ IsDivergentOrbit z then
          (f z : ℂ) * (rDiscInf z : ℂ) *
            dyadicPhase ℓ (bernsteinHeight (compRep (Quotient.mk divCompSetoid ⟨z, h.1, h.2.2⟩)))
        else 0) =
        ∑' B : DivComp, ((∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then f z * rDiscInf z else 0 : ℝ) : ℂ) *
          dyadicPhase ℓ (bernsteinHeight (compRep B)) := by
    intro f hf _
    let G : DivComp × ℕ → ℂ := fun p =>
      if p.2 % 2 = 1 ∧ (∀ k : ℕ, syrOdd p.2 k ∉ sparseRay) ∧ inDivComp p.1 p.2 then
        (f p.2 : ℂ) * (rDiscInf p.2 : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep p.1))
      else 0
    have hcol_z : ∀ z : ℕ,
        HasSum (fun B : DivComp => G (B, z))
          (if h : z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ IsDivergentOrbit z then
            (f z : ℂ) * (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep (Quotient.mk divCompSetoid ⟨z, h.1, h.2.2⟩)))
          else 0) ∧
        HasSum (fun B : DivComp => ‖G (B, z)‖)
          (if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ IsDivergentOrbit z then |f z * rDiscInf z| else 0) := by
      intro z
      by_cases h : z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ IsDivergentOrbit z
      · set B₀ : DivComp := Quotient.mk divCompSetoid ⟨z, h.1, h.2.2⟩
        have hin_iff : ∀ B : DivComp, inDivComp B z ↔ B = B₀ := fun B => by
          constructor
          · rintro ⟨_, hq⟩; exact hq.symm
          · rintro rfl; exact ⟨⟨h.1, h.2.2⟩, rfl⟩
        have hpt : ∀ B : DivComp, G (B, z) = if B = B₀ then (f z : ℂ) * (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B₀)) else 0 := fun B => by
          dsimp only [G]; rw [hin_iff B]
          by_cases hB : B = B₀
          · subst hB; simp [h.1, h.2.1]
          · simp [hB]
        have ht1 : (if h' : z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ IsDivergentOrbit z then
            (f z : ℂ) * (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep (Quotient.mk divCompSetoid ⟨z, h'.1, h'.2.2⟩))) else 0) =
            (f z : ℂ) * (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B₀)) := by
          split_ifs
          rfl
        have ht2 : (if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ IsDivergentOrbit z then |f z * rDiscInf z| else 0) =
            |f z * rDiscInf z| := ite_eq_left_iff.mpr fun hc => False.elim (hc h)
        rw [ht1, ht2]
        refine ⟨(hasSum_ite_eq B₀ _).congr_fun fun B => hpt B,
          (hasSum_ite_eq B₀ _).congr_fun fun B => by
            rw [hpt B]
            by_cases hB : B = B₀
            · subst hB
              simp only [↓reduceIte, norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real,
                Real.norm_eq_abs, abs_mul]
            · simp [hB]⟩
      · have hpt : ∀ B : DivComp, G (B, z) = 0 := fun B => by
          dsimp only [G]
          by_cases hc : z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z
          · exfalso; exact h ⟨hc.1, hc.2.1, hc.2.2.1.2⟩
          · simp [hc]
        rw [dite_eq_right_iff.mpr fun hc => False.elim (h hc), ite_eq_right_iff.mpr fun hc => False.elim (h hc)]
        exact ⟨hasSum_zero.congr_fun fun B => hpt B, hasSum_zero.congr_fun fun B => by rw [hpt B, norm_zero]⟩
    have hswap_abs : Summable (fun p : ℕ × DivComp => ‖G (p.2, p.1)‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun z => (hcol_z z).2.summable,
         (hf.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun z => by
           split_ifs
           · rw [abs_mul, abs_of_nonneg (rDiscInf_nonneg z)]; exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
           · exact abs_nonneg _).congr fun z => ((hcol_z z).2.tsum_eq).symm⟩
    have hG_abs : Summable (fun p : DivComp × ℕ => ‖G p‖) :=
      ((Equiv.prodComm ℕ DivComp).summable_iff (f := fun p => ‖G p‖)).mp hswap_abs
    have hG_summ : Summable G := Summable.of_norm hG_abs
    have hG_swap : Summable (fun p : ℕ × DivComp => G (p.2, p.1)) := Summable.of_norm hswap_abs
    have hrow_B : ∀ B : DivComp, (∑' z : ℕ, G (B, z)) =
        ((∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then f z * rDiscInf z else 0 : ℝ) : ℂ) *
          dyadicPhase ℓ (bernsteinHeight (compRep B)) := fun B => by
      rw [Complex.ofReal_tsum, ← tsum_mul_right]
      exact tsum_congr fun z => by dsimp [G]; split_ifs <;> simp [mul_assoc]
    have hrow_abs := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hG_abs
    have hB_abs_summ : Summable (fun B : DivComp =>
        |∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then f z * rDiscInf z else 0|) :=
      hrow_abs.2.of_nonneg_of_le (fun _ => abs_nonneg _) fun B => by
        have hn : ‖∑' z : ℕ, G (B, z)‖ = |∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then f z * rDiscInf z else 0| := by
          rw [hrow_B B, norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
        rw [← hn]; exact norm_tsum_le_tsum_norm (hrow_abs.1 B)
    have hB_abs_le : (∑' B : DivComp,
        |∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then f z * rDiscInf z else 0|) ≤ ∑' z : ℕ, |f z| := by
      calc _ ≤ ∑' B : DivComp, ∑' z : ℕ, ‖G (B, z)‖ :=
            hB_abs_summ.tsum_le_tsum (fun B => by
              have hn : ‖∑' z : ℕ, G (B, z)‖ = |∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then f z * rDiscInf z else 0| := by
                rw [hrow_B B, norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
              rw [← hn]; exact norm_tsum_le_tsum_norm (hrow_abs.1 B)) hrow_abs.2
        _ = ∑' p : DivComp × ℕ, ‖G p‖ := (hG_abs.tsum_prod' hrow_abs.1).symm
        _ = ∑' p : ℕ × DivComp, ‖G (p.2, p.1)‖ := ((Equiv.prodComm ℕ DivComp).tsum_eq (fun p => ‖G p‖)).symm
        _ = ∑' z : ℕ, ∑' B : DivComp, ‖G (B, z)‖ := hswap_abs.tsum_prod' (fun z => (hcol_z z).2.summable)
        _ ≤ ∑' z : ℕ, |f z| :=
            (((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hswap_abs).2).tsum_le_tsum (fun z => by
              rw [(hcol_z z).2.tsum_eq]; split_ifs
              · rw [abs_mul, abs_of_nonneg (rDiscInf_nonneg z)]; exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
              · exact abs_nonneg _) hf
    have heq : (∑' z : ℕ, if h : z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ IsDivergentOrbit z then
          (f z : ℂ) * (rDiscInf z : ℂ) *
            dyadicPhase ℓ (bernsteinHeight (compRep (Quotient.mk divCompSetoid ⟨z, h.1, h.2.2⟩)))
        else 0) =
        ∑' B : DivComp, ((∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then f z * rDiscInf z else 0 : ℝ) : ℂ) *
          dyadicPhase ℓ (bernsteinHeight (compRep B)) := by
      calc _ = ∑' z : ℕ, ∑' B : DivComp, G (B, z) := tsum_congr fun z => (hcol_z z).1.tsum_eq.symm
        _ = ∑' p : ℕ × DivComp, G (p.2, p.1) := (hG_swap.tsum_prod' (fun z => (hcol_z z).1.summable)).symm
        _ = ∑' p : DivComp × ℕ, G p := (Equiv.prodComm ℕ DivComp).tsum_eq G
        _ = ∑' B : DivComp, ∑' z : ℕ, G (B, z) := hG_summ.tsum_prod' (fun B => hG_summ.comp_injective (Prod.mk_right_injective B))
        _ = _ := tsum_congr hrow_B
    exact ⟨hB_abs_summ, hB_abs_le, heq⟩
  -- Step 2: Notice `rayShiftPush` vanishes on `{z | ∀ k, syrOdd z k ∉ sparseRay}`, so `sparseQ0` and `killedSource0` agree there (same for `sparseSourceSucc m` and `killedSourceSucc m`)!
  have hQ0_agree : ∀ z : ℕ, (∀ k : ℕ, syrOdd z k ∉ sparseRay) → sparseQ0 z = killedSource0 z := fun z hnev => by
    unfold sparseQ0 killedSource0
    have h0 : z ∉ sparseRay := hnev 0
    rw [rayShiftPush_eq_zero_of_not_mem_45a _ h0, zero_sub]
  have hQm_agree : ∀ m z : ℕ, (∀ k : ℕ, syrOdd z k ∉ sparseRay) → sparseSourceSucc m z = killedSourceSucc m z := fun m z hnev => by
    unfold sparseSourceSucc killedSourceSucc
    have h0 : z ∉ sparseRay := hnev 0
    rw [rayShiftPush_eq_zero_of_not_mem_45a _ h0, add_zero]
  have hcg0 := hcomp_group killedSource0 hsrc.2.1 heven.1
  have hcgm := fun m : ℕ => hcomp_group (killedSourceSucc m) (hsrc.2.2.2.2.2.2 m).1 (heven.2.1 m)
  have hB_m_abs : Summable (fun p : ℕ × DivComp =>
      |∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp p.2 z then killedSourceSucc p.1 z * rDiscInf z else 0|) :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun m => (hcgm m).1, hsrc.2.2.2.2.1.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) (fun m => (hcgm m).2.1)⟩
  have hB_m_sw := ((Equiv.prodComm DivComp ℕ).summable_iff (f := fun p : ℕ × DivComp =>
      |∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp p.2 z then killedSourceSucc p.1 z * rDiscInf z else 0|)).mpr hB_m_abs
  have hB_m_row := (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hB_m_sw
  have hflux_summ : Summable (fun B : DivComp => killedCompFlux B) :=
    (hcg0.1.add hB_m_row.2).of_nonneg_of_le (fun B => killedCompFlux_nonneg_45a B) fun B => by
      unfold killedCompFlux
      have hnt := Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm ((hB_m_row.1 B).congr fun _ => (Real.norm_eq_abs _).symm)
      exact (le_abs_self _).trans ((abs_add_le _ _).trans (add_le_add le_rfl hnt))
  refine ⟨hflux_summ, ?_⟩
  -- Step 3: Split each `sparseUntwistedLimit_45a ℓ z` into Fate 1 + Fate 2 and sum!
  have hsplit_f : ∀ (f : ℕ → ℝ) (hf : Summable fun x : ℕ => |f x|) (hodd : ∀ x, x % 2 ≠ 1 → f x = 0),
      (∑' z : ℕ, if z % 2 = 1 then (f z : ℂ) * sparseUntwistedLimit_45a ℓ z else 0) =
      ((∑' z : ℕ, f z * fate1Harmonic_45a z : ℝ) : ℂ) * dyadicPhase ℓ test28RayQ +
      ∑' B : DivComp, ((∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then f z * rDiscInf z else 0 : ℝ) : ℂ) *
        dyadicPhase ℓ (bernsteinHeight (compRep B)) := by
    intro f hf hodd
    have h1s : Summable (fun z : ℕ => if z % 2 = 1 then ((f z * fate1Harmonic_45a z : ℝ) : ℂ) * dyadicPhase ℓ test28RayQ else 0) :=
      Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
        split_ifs
        · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (fate1Harmonic_spec_45a.1 z).1]
          exact mul_le_of_le_one_right (abs_nonneg _) (fate1Harmonic_spec_45a.1 z).2
        · simp)
    have h2s : Summable (fun z : ℕ => if h : z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ IsDivergentOrbit z then
        (f z : ℂ) * (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep (Quotient.mk divCompSetoid ⟨z, h.1, h.2.2⟩))) else 0) :=
      Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
        split_ifs
        · rw [norm_mul, norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rDiscInf_nonneg z)]
          exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
        · simp)
    have hf1_eq : (∑' z : ℕ, if z % 2 = 1 then ((f z * fate1Harmonic_45a z : ℝ) : ℂ) * dyadicPhase ℓ test28RayQ else 0) =
        ((∑' z : ℕ, f z * fate1Harmonic_45a z : ℝ) : ℂ) * dyadicPhase ℓ test28RayQ := by
      rw [Complex.ofReal_tsum, ← tsum_mul_right]
      exact tsum_congr fun z => by
        by_cases hz : z % 2 = 1
        · simp [hz]
        · simp [hz, hodd z hz]
    rw [← (hcomp_group f hf hodd).2.2, ← hf1_eq, ← h1s.tsum_add h2s]
    refine tsum_congr fun z => ?_
    by_cases hz : z % 2 = 1
    · by_cases hhit : ∃ k : ℕ, syrOdd z k ∈ sparseRay
      · have hnot : ¬ ∀ k : ℕ, syrOdd z k ∉ sparseRay := fun hall => by rcases hhit with ⟨k, hk⟩; exact hall k hk
        unfold sparseUntwistedLimit_45a
        simp only [hz, hhit, hnot, false_and, and_false, ↓reduceIte, ↓reduceDIte, add_zero]
        push_cast; ring
      · have hnev : ∀ k : ℕ, syrOdd z k ∉ sparseRay := fun k hk => hhit ⟨k, hk⟩
        have hf10 : fate1Harmonic_45a z = 0 := by unfold fate1Harmonic_45a; simp [hhit]
        unfold sparseUntwistedLimit_45a
        by_cases hdiv : IsDivergentOrbit z
        · have hc : z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ IsDivergentOrbit z := ⟨hz, hnev, hdiv⟩
          have h12 : z % 2 = 1 ∧ IsDivergentOrbit z := ⟨hz, hdiv⟩
          have hl : (if _ : ∃ k : ℕ, syrOdd z k ∈ sparseRay then
              (fate1Harmonic_45a z : ℂ) * dyadicPhase ℓ test28RayQ
            else if hdiv' : z % 2 = 1 ∧ IsDivergentOrbit z then
              (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep (Quotient.mk divCompSetoid ⟨z, hdiv'.1, hdiv'.2⟩)))
            else 0) = (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep (Quotient.mk divCompSetoid ⟨z, hz, hdiv⟩))) :=
            (dite_eq_right_of_eq_false (eq_false hhit)).trans (dite_eq_left_of_eq_true (eq_true h12))
          have hr : (if h : z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ IsDivergentOrbit z then
              (f z : ℂ) * (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep (Quotient.mk divCompSetoid ⟨z, h.1, h.2.2⟩)))
            else 0) = (f z : ℂ) * (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep (Quotient.mk divCompSetoid ⟨z, hz, hdiv⟩))) :=
            dite_eq_left_of_eq_true (eq_true hc)
          rw [hl, hr]
          simp only [hz, hf10, mul_zero, Complex.ofReal_zero, zero_mul, zero_add, ↓reduceIte]
          ring
        · simp [hz, hhit, hdiv, hf10]
    · simp [hz]
  rw [hsplit_f sparseQ0 hsrc.2.2.1 heven.2.2.1]
  have hsplit_m : ∀ m : ℕ,
      (∑' z : ℕ, if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * sparseUntwistedLimit_45a ℓ z else 0) =
      ((∑' z : ℕ, sparseSourceSucc m z * fate1Harmonic_45a z : ℝ) : ℂ) * dyadicPhase ℓ test28RayQ +
      ∑' B : DivComp, ((∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then
        killedSourceSucc m z * rDiscInf z else 0 : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B)) := fun m => by
    rw [hsplit_f (sparseSourceSucc m) (hsrc.2.2.2.2.2.2 m).2 (heven.2.2.2 m)]
    congr 1; refine tsum_congr fun B => by
      congr 2; exact tsum_congr fun z => by
        by_cases h : z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z
        · rw [ite_eq_left_iff.mpr fun hc => False.elim (hc h), ite_eq_left_iff.mpr fun hc => False.elim (hc h), hQm_agree m z h.2.1]
        · rw [ite_eq_right_iff.mpr fun hc => False.elim (h hc), ite_eq_right_iff.mpr fun hc => False.elim (h hc)]
  simp_rw [hsplit_m]
  have hs_m1 : Summable (fun m : ℕ => ((∑' z : ℕ, sparseSourceSucc m z * fate1Harmonic_45a z : ℝ) : ℂ) * dyadicPhase ℓ test28RayQ) :=
    Summable.of_norm (hsrc.2.2.2.2.2.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
      rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hsm := (hsrc.2.2.2.2.2.2 m).2
      have h1 : Summable (fun z : ℕ => |sparseSourceSucc m z * fate1Harmonic_45a z|) :=
        hsm.of_nonneg_of_le (fun _ => abs_nonneg _) fun z => by
          rw [abs_mul, abs_of_nonneg (fate1Harmonic_spec_45a.1 z).1]; exact mul_le_of_le_one_right (abs_nonneg _) (fate1Harmonic_spec_45a.1 z).2
      exact (abs_tsum_le_tsum_abs_45a h1).trans (h1.tsum_le_tsum (fun z => by
        rw [abs_mul, abs_of_nonneg (fate1Harmonic_spec_45a.1 z).1]; exact mul_le_of_le_one_right (abs_nonneg _) (fate1Harmonic_spec_45a.1 z).2) hsm))
  have hs_m2 : Summable (fun m : ℕ => ∑' B : DivComp, ((∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then
      killedSourceSucc m z * rDiscInf z else 0 : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B))) :=
    Summable.of_norm (hsrc.2.2.2.2.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
      have h1 : Summable (fun B : DivComp => ‖((∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then
          killedSourceSucc m z * rDiscInf z else 0 : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B))‖) :=
        (hcgm m).1.congr fun B => by rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm h1).trans ((le_of_eq (tsum_congr fun B => by
        rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs])).trans (hcgm m).2.1))
  rw [hs_m1.tsum_add hs_m2]
  -- Swap `∑_m ∑_B` to `∑_B ∑_m`, combine with `q_0`, and apply `sparse_fate1_mass_eq_rayFlux_45a`!
  have hQ0_B_eq : (∑' B : DivComp, ((∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then
      sparseQ0 z * rDiscInf z else 0 : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B))) =
      ∑' B : DivComp, ((∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then
        killedSource0 z * rDiscInf z else 0 : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B)) :=
    tsum_congr fun B => by
      congr 2; exact tsum_congr fun z => by
        by_cases h : z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z
        · rw [ite_eq_left_iff.mpr fun hc => False.elim (hc h), ite_eq_left_iff.mpr fun hc => False.elim (hc h), hQ0_agree z h.2.1]
        · rw [ite_eq_right_iff.mpr fun hc => False.elim (h hc), ite_eq_right_iff.mpr fun hc => False.elim (h hc)]
  have hBm_swap : (∑' m : ℕ, ∑' B : DivComp, ((∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then
      killedSourceSucc m z * rDiscInf z else 0 : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B))) =
      ∑' B : DivComp, ((∑' m : ℕ, ∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then
        killedSourceSucc m z * rDiscInf z else 0 : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B)) := by
    let K : ℕ × DivComp → ℂ := fun p =>
      ((∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp p.2 z then
        killedSourceSucc p.1 z * rDiscInf z else 0 : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep p.2))
    have hK_abs : Summable (fun p : ℕ × DivComp => ‖K p‖) :=
      hB_m_abs.congr fun p => by dsimp [K]; rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hK_summ : Summable K := Summable.of_norm hK_abs
    have hK_sw : Summable (fun p : DivComp × ℕ => K (p.2, p.1)) :=
      ((Equiv.prodComm DivComp ℕ).summable_iff (f := K)).mpr hK_summ
    calc (∑' m : ℕ, ∑' B : DivComp, K (m, B))
        = ∑' p : ℕ × DivComp, K p := (hK_summ.tsum_prod' (fun m => hK_summ.comp_injective (Prod.mk_right_injective m))).symm
      _ = ∑' p : DivComp × ℕ, K (p.2, p.1) := ((Equiv.prodComm DivComp ℕ).tsum_eq K).symm
      _ = ∑' B : DivComp, ∑' m : ℕ, K (m, B) := hK_sw.tsum_prod' (fun B => hK_sw.comp_injective (Prod.mk_right_injective B))
      _ = _ := tsum_congr fun B => by dsimp [K]; rw [Complex.ofReal_tsum, ← tsum_mul_right]
  have hB0_C : Summable (fun B : DivComp => ((∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then
      killedSource0 z * rDiscInf z else 0 : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B))) :=
    Summable.of_norm (hcg0.1.congr fun B => by rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs])
  have hBm_C : Summable (fun B : DivComp => ((∑' m : ℕ, ∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then
      killedSourceSucc m z * rDiscInf z else 0 : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B))) :=
    Summable.of_norm (hB_m_row.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun B => by
      rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm ((hB_m_row.1 B).congr fun _ => (Real.norm_eq_abs _).symm))
  have hF1_eq : ((∑' z : ℕ, sparseQ0 z * fate1Harmonic_45a z : ℝ) : ℂ) * dyadicPhase ℓ test28RayQ +
      (∑' m : ℕ, ((∑' z : ℕ, sparseSourceSucc m z * fate1Harmonic_45a z : ℝ) : ℂ) * dyadicPhase ℓ test28RayQ) =
      (sparseRayFlux : ℂ) * dyadicPhase ℓ test28RayQ := by
    rw [tsum_mul_right, ← Complex.ofReal_tsum, ← add_mul, ← Complex.ofReal_add, sparse_fate1_mass_eq_rayFlux_45a]
  have hF2_eq : (∑' B : DivComp, ((∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then
      killedSource0 z * rDiscInf z else 0 : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B))) +
      (∑' B : DivComp, ((∑' m : ℕ, ∑' z : ℕ, if z % 2 = 1 ∧ (∀ k : ℕ, syrOdd z k ∉ sparseRay) ∧ inDivComp B z then
        killedSourceSucc m z * rDiscInf z else 0 : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B))) =
      ∑' B : DivComp, (killedCompFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B)) := by
    rw [← hB0_C.tsum_add hBm_C]
    exact tsum_congr fun B => by unfold killedCompFlux; push_cast; ring
  unfold sparseUntwistedFourier_45a
  rw [hQ0_B_eq, hBm_swap]
  linear_combination -hF1_eq - hF2_eq

private lemma summable_option_iff_45a {α β : Type*} [NormedAddCommGroup β] [CompleteSpace β]
    {f : Option α → β} : Summable f ↔ Summable (fun a => f (some a)) := by
  constructor
  · exact fun h => h.comp_injective (Option.some_injective α)
  · intro hs
    have h0 : Summable (fun o : Option α => if o = none then f none else 0) :=
      (hasSum_ite_eq none (f none)).summable
    have h1 : Summable (fun o : Option α => if o = none then 0 else f o) := by
      have hout : ∀ o : Option α, o ∉ Set.range Option.some → (if o = none then (0 : β) else f o) = 0 := by
        intro o ho; cases o with | none => simp | some a => exact False.elim (ho ⟨a, rfl⟩)
      exact ((Option.some_injective α).summable_iff hout).mp (hs.congr fun a => by simp)
    exact (h0.add h1).congr fun o => by cases o <;> simp

private lemma tsum_option_45a {α β : Type*} [NormedAddCommGroup β] [CompleteSpace β]
    (f : Option α → β) (hf : Summable f) :
    (∑' o : Option α, f o) = f none + ∑' a : α, f (some a) := by
  have h0 : HasSum (fun o : Option α => if o = none then f none else 0) (f none) := hasSum_ite_eq none (f none)
  have h1s : Summable (fun o : Option α => if o = none then (0 : β) else f o) := by
    have hout : ∀ o : Option α, o ∉ Set.range Option.some → (if o = none then (0 : β) else f o) = 0 := by
      intro o ho; cases o with | none => simp | some a => exact False.elim (ho ⟨a, rfl⟩)
    exact ((Option.some_injective α).summable_iff hout).mp ((hf.comp_injective (Option.some_injective α)).congr fun a => by simp)
  have hsupp : Function.support (fun o : Option α => if o = none then (0 : β) else f o) ⊆ Set.range Option.some := by
    intro o ho; cases o with | none => exfalso; exact ho (by simp) | some a => exact ⟨a, rfl⟩
  have h1eq : (∑' o : Option α, if o = none then (0 : β) else f o) = ∑' a : α, f (some a) := by
    rw [← (Option.some_injective α).tsum_eq hsupp]; exact tsum_congr fun a => by simp
  rw [← h1eq, ← h0.tsum_eq, ← h0.summable.tsum_add h1s]
  exact tsum_congr fun o => by cases o <;> simp

/-- Fejér `L²` approximation: `fejerL2Sq L (sparseAtomicFourierCoeff - sparseUntwistedFourier_45a) → 0`! -/
private lemma fejerL2Sq_sparseAtomic_sub_untwisted_tendsto_zero_45a :
    Tendsto (fun L : ℕ => fejerL2Sq L (fun ℓ => sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ)) atTop (nhds 0) := by
  have hsrc := killed_and_sparse_sources_l1_45a
  -- For EVERY odd `z`, `∃ d : ℤ`, `∀ ℓ : ℤ`, `‖sparseSourceLimit ℓ z - sparseUntwistedLimit_45a ℓ z‖ ≤ |d| * ‖1 - omegaPhase ℓ‖`!
  have hphase_shift : ∀ z : ℕ, z % 2 = 1 →
      ∃ d : ℤ, ∀ ℓ : ℤ,
        ‖sparseSourceLimit ℓ z - sparseUntwistedLimit_45a ℓ z‖ ≤ (|d| : ℝ) * ‖1 - omegaPhase ℓ‖ ∧
        ‖sparseSourceLimit ℓ z - sparseUntwistedLimit_45a ℓ z‖ ≤ 2 := by
    intro z hz
    by_cases hhit : ∃ k : ℕ, syrOdd z k ∈ sparseRay
    · set k₀ := Nat.find hhit
      set j := Classical.choose (Nat.find_spec hhit)
      refine ⟨(k₀ : ℤ) - (j : ℤ), fun ℓ => ?_⟩
      have hdiff : sparseSourceLimit ℓ z - sparseUntwistedLimit_45a ℓ z =
          (fate1Harmonic_45a z : ℂ) * dyadicPhase ℓ test28RayQ * ((omegaPhase ℓ) ^ ((k₀ : ℤ) - (j : ℤ)) - 1) := by
        unfold sparseSourceLimit sparseUntwistedLimit_45a fate1Harmonic_45a
        simp only [hhit, ↓reduceDIte]; ring
      rw [hdiff, norm_mul, norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (fate1Harmonic_spec_45a.1 z).1]
      refine ⟨(mul_le_of_le_one_left (norm_nonneg _) (fate1Harmonic_spec_45a.1 z).2).trans (norm_omegaPhase_zpow_sub_one_le_45a ℓ _), ?_⟩
      have h2 : ‖(omegaPhase ℓ) ^ ((k₀ : ℤ) - (j : ℤ)) - 1‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_zpow, omegaPhase_norm, one_zpow, norm_one]; norm_num
      exact (mul_le_of_le_one_left (norm_nonneg _) (fate1Harmonic_spec_45a.1 z).2).trans h2
    · by_cases hdiv : IsDivergentOrbit z
      · set B : DivComp := Quotient.mk divCompSetoid ⟨z, hz, hdiv⟩
        have hr_in : inDivComp B (compRep B) := ⟨(Quotient.out B).2, Quotient.out_eq B⟩
        have hrel : divCompSetoid.r ⟨z, hz, hdiv⟩ ⟨compRep B, hr_in.1.1, hr_in.1.2⟩ :=
          Quotient.exact hr_in.2.symm
        rcases hrel with ⟨a, b, hab⟩
        refine ⟨(a : ℤ) - (b : ℤ), fun ℓ => ?_⟩
        have hdp_eq : dyadicPhase ℓ (bernsteinHeight z) =
            (omegaPhase ℓ) ^ ((a : ℤ) - (b : ℤ)) * dyadicPhase ℓ (bernsteinHeight (compRep B)) := by
          have ha := dyadicPhase_bernsteinHeight_iter_45a ℓ hz hdiv a
          have hb := dyadicPhase_bernsteinHeight_iter_45a ℓ hr_in.1.1 hr_in.1.2 b
          rw [hab] at ha
          have hne : (omegaPhase ℓ) ^ b ≠ 0 := pow_ne_zero _ (omegaPhase_ne_zero ℓ)
          have hmul : (omegaPhase ℓ) ^ ((a : ℤ) - (b : ℤ)) * (omegaPhase ℓ) ^ b = (omegaPhase ℓ) ^ a := by
            rw [← zpow_natCast (omegaPhase ℓ) b, ← zpow_add₀ (omegaPhase_ne_zero ℓ), sub_add_cancel, zpow_natCast]
          calc dyadicPhase ℓ (bernsteinHeight z)
              = (omegaPhase ℓ) ^ a * dyadicPhase ℓ (bernsteinHeight (syrOdd (compRep B) b)) := ha.symm
            _ = ((omegaPhase ℓ) ^ ((a : ℤ) - (b : ℤ)) * (omegaPhase ℓ) ^ b) * dyadicPhase ℓ (bernsteinHeight (syrOdd (compRep B) b)) := by rw [hmul]
            _ = (omegaPhase ℓ) ^ ((a : ℤ) - (b : ℤ)) * ((omegaPhase ℓ) ^ b * dyadicPhase ℓ (bernsteinHeight (syrOdd (compRep B) b))) := by ring
            _ = (omegaPhase ℓ) ^ ((a : ℤ) - (b : ℤ)) * dyadicPhase ℓ (bernsteinHeight (compRep B)) := by rw [hb]
        have hdiff : sparseSourceLimit ℓ z - sparseUntwistedLimit_45a ℓ z =
            (rDiscInf z : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B)) * ((omegaPhase ℓ) ^ ((a : ℤ) - (b : ℤ)) - 1) := by
          unfold sparseSourceLimit sparseUntwistedLimit_45a
          simp only [hhit, hz, hdiv, and_self, ↓reduceDIte, ↓reduceIte]
          rw [hdp_eq]; ring
        rw [hdiff, norm_mul, norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (rDiscInf_nonneg z)]
        refine ⟨(mul_le_of_le_one_left (norm_nonneg _) (rDiscInf_le_one z)).trans (norm_omegaPhase_zpow_sub_one_le_45a ℓ _), ?_⟩
        have h2 : ‖(omegaPhase ℓ) ^ ((a : ℤ) - (b : ℤ)) - 1‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_zpow, omegaPhase_norm, one_zpow, norm_one]; norm_num
        exact (mul_le_of_le_one_left (norm_nonneg _) (rDiscInf_le_one z)).trans h2
      · refine ⟨0, fun ℓ => ?_⟩
        have h0 : sparseSourceLimit ℓ z - sparseUntwistedLimit_45a ℓ z = 0 := by
          unfold sparseSourceLimit sparseUntwistedLimit_45a; simp [hhit, hdiv]
        rw [h0, norm_zero]; simp
  -- Combine `q_0^*` and `q_{m+1}^*` into a single `ℓ¹` sum over `Option ℕ × ℕ`!
  let a : Option ℕ × ℕ → ℝ := fun p => match p.1 with | none => sparseQ0 p.2 | some m => sparseSourceSucc m p.2
  have ha_summ : Summable (fun p : Option ℕ × ℕ => |a p|) :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun o => by cases o with | none => exact hsrc.2.2.1 | some m => exact (hsrc.2.2.2.2.2.2 m).2,
       (summable_option_iff_45a (f := fun o : Option ℕ => ∑' z : ℕ, |a (o, z)|)).mpr hsrc.2.2.2.2.2.1⟩
  let g : ℤ → Option ℕ × ℕ → ℂ := fun ℓ p =>
    if p.2 % 2 = 1 then
      match p.1 with
      | none => (sparseQ0 p.2 : ℂ) * (sparseSourceLimit ℓ p.2 - sparseUntwistedLimit_45a ℓ p.2)
      | some m => (sparseSourceSucc m p.2 : ℂ) * ((omegaPhase ℓ) ^ (m + 1) * sparseSourceLimit ℓ p.2 - sparseUntwistedLimit_45a ℓ p.2)
    else 0
  have hg_norm : ∀ ℓ p, ‖g ℓ p‖ ≤ 2 * |a p| := fun ℓ ⟨o, z⟩ => by
    dsimp only [g, a]
    by_cases hz : z % 2 = 1
    · simp only [hz, ↓reduceIte]
      have h1 : ‖sparseSourceLimit ℓ z‖ ≤ 1 := (sparse_orbit_loss_telescope_45a ℓ hz).2.2.2
      have h2 : ‖sparseUntwistedLimit_45a ℓ z‖ ≤ 1 := by
        unfold sparseUntwistedLimit_45a; split_ifs
        · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fate1Harmonic_spec_45a.1 z).1]
          exact (fate1Harmonic_spec_45a.1 z).2
        · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rDiscInf_nonneg z)]
          exact rDiscInf_le_one z
        · simp
      cases o with
      | none =>
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) (abs_nonneg _)
      | some m =>
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        have htri : ‖(omegaPhase ℓ) ^ (m + 1) * sparseSourceLimit ℓ z - sparseUntwistedLimit_45a ℓ z‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul]; linarith
        exact mul_le_mul_of_nonneg_right htri (abs_nonneg _)
    · simp [hz]
  have hg_lip : ∀ p : Option ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℤ, ‖g ℓ p‖ ≤ C * ‖1 - omegaPhase ℓ‖ := fun ⟨o, z⟩ => by
    by_cases hz : z % 2 = 1
    · obtain ⟨d, hd⟩ := hphase_shift z hz
      cases o with
      | none =>
        refine ⟨|sparseQ0 z| * (|d| : ℝ), by positivity, fun ℓ => ?_⟩
        dsimp only [g]; simp only [hz, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |sparseQ0 z| * ‖sparseSourceLimit ℓ z - sparseUntwistedLimit_45a ℓ z‖
            ≤ |sparseQ0 z| * ((|d| : ℝ) * ‖1 - omegaPhase ℓ‖) := mul_le_mul_of_nonneg_left (hd ℓ).1 (abs_nonneg _)
          _ = _ := by ring
      | some m =>
        refine ⟨|sparseSourceSucc m z| * ((m + 1 : ℕ) + (|d| : ℝ)), by positivity, fun ℓ => ?_⟩
        dsimp only [g]; simp only [hz, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hsplit : (omegaPhase ℓ) ^ (m + 1) * sparseSourceLimit ℓ z - sparseUntwistedLimit_45a ℓ z =
            ((omegaPhase ℓ) ^ (m + 1) - 1) * sparseSourceLimit ℓ z + (sparseSourceLimit ℓ z - sparseUntwistedLimit_45a ℓ z) := by ring
        have htri : ‖(omegaPhase ℓ) ^ (m + 1) * sparseSourceLimit ℓ z - sparseUntwistedLimit_45a ℓ z‖ ≤
            ((m + 1 : ℕ) + (|d| : ℝ)) * ‖1 - omegaPhase ℓ‖ := by
          rw [hsplit]
          have h1 : ‖((omegaPhase ℓ) ^ (m + 1) - 1) * sparseSourceLimit ℓ z‖ ≤ ((m + 1 : ℕ) : ℝ) * ‖1 - omegaPhase ℓ‖ := by
            rw [norm_mul]
            refine (mul_le_of_le_one_right (norm_nonneg _) (sparse_orbit_loss_telescope_45a ℓ hz).2.2.2).trans ?_
            have h1' := norm_omegaPhase_zpow_sub_one_le_45a ℓ ((m + 1 : ℕ) : ℤ)
            rw [zpow_natCast] at h1'
            have habs : (|((m + 1 : ℕ) : ℤ)| : ℝ) = ((m + 1 : ℕ) : ℝ) := by
              rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
            rwa [habs] at h1'
          calc _ ≤ _ + _ := norm_add_le _ _
            _ ≤ ((m + 1 : ℕ) : ℝ) * ‖1 - omegaPhase ℓ‖ + (|d| : ℝ) * ‖1 - omegaPhase ℓ‖ := add_le_add h1 (hd ℓ).1
            _ = _ := by ring
        calc |sparseSourceSucc m z| * ‖(omegaPhase ℓ) ^ (m + 1) * sparseSourceLimit ℓ z - sparseUntwistedLimit_45a ℓ z‖
            ≤ |sparseSourceSucc m z| * (((m + 1 : ℕ) + (|d| : ℝ)) * ‖1 - omegaPhase ℓ‖) := mul_le_mul_of_nonneg_left htri (abs_nonneg _)
          _ = _ := by ring
    · exact ⟨0, le_rfl, fun ℓ => by dsimp [g]; simp [hz]⟩
  have hdiff_eq : ∀ ℓ : ℤ, sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ = ∑' p : Option ℕ × ℕ, g ℓ p := by
    intro ℓ
    rw [(sparseUntwistedFourier_eq_source_sum_45a ℓ).2]
    unfold sparseAtomicFourierCoeff
    have hg_summ : Summable (g ℓ) := Summable.of_norm ((ha_summ.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) (hg_norm ℓ))
    have hts_e : (∑' p : Option ℕ × ℕ, g ℓ p) =
        (∑' z : ℕ, g ℓ (none, z)) + ∑' m : ℕ, ∑' z : ℕ, g ℓ (some m, z) := by
      have hg_abs : Summable (fun p : Option ℕ × ℕ => ‖g ℓ p‖) :=
        (ha_summ.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) (hg_norm ℓ)
      have ho_summ : Summable (fun o : Option ℕ => ∑' z : ℕ, g ℓ (o, z)) := by
        have hr := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hg_abs
        exact Summable.of_norm (hr.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun o => norm_tsum_le_tsum_norm (hr.1 o))
      rw [hg_summ.tsum_prod' (fun o => hg_summ.comp_injective (Prod.mk_right_injective o)), tsum_option_45a _ ho_summ]
    rw [hts_e]
    -- Match the `none` sum and the `some m` sum!
    have hs0a : Summable (fun z : ℕ => if z % 2 = 1 then (sparseQ0 z : ℂ) * sparseSourceLimit ℓ z else 0) :=
      Summable.of_norm (hsrc.2.2.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
        by_cases hz : z % 2 = 1
        · simp only [hz, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (sparse_orbit_loss_telescope_45a ℓ hz).2.2.2
        · simp [hz])
    have hs0u : Summable (fun z : ℕ => if z % 2 = 1 then (sparseQ0 z : ℂ) * sparseUntwistedLimit_45a ℓ z else 0) :=
      Summable.of_norm (hsrc.2.2.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
        split_ifs with hz
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h2 : ‖sparseUntwistedLimit_45a ℓ z‖ ≤ 1 := by
            unfold sparseUntwistedLimit_45a; split_ifs
            · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fate1Harmonic_spec_45a.1 z).1]
              exact (fate1Harmonic_spec_45a.1 z).2
            · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rDiscInf_nonneg z)]
              exact rDiscInf_le_one z
            · simp
          exact mul_le_of_le_one_right (abs_nonneg _) h2
        · simp)
    have hnone_eq : (∑' z : ℕ, g ℓ (none, z)) =
        (∑' z : ℕ, if z % 2 = 1 then (sparseQ0 z : ℂ) * sparseSourceLimit ℓ z else 0) -
        (∑' z : ℕ, if z % 2 = 1 then (sparseQ0 z : ℂ) * sparseUntwistedLimit_45a ℓ z else 0) := by
      rw [← hs0a.tsum_sub hs0u]; exact tsum_congr fun z => by dsimp [g]; split_ifs <;> ring
    have hsma : Summable (fun m : ℕ => (omegaPhase ℓ) ^ (m + 1) * ∑' z : ℕ, if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * sparseSourceLimit ℓ z else 0) :=
      Summable.of_norm (hsrc.2.2.2.2.2.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
        rw [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul]
        have hsm := (hsrc.2.2.2.2.2.2 m).2
        have h1 : Summable (fun z : ℕ => ‖if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * sparseSourceLimit ℓ z else 0‖) :=
          hsm.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
            by_cases hz : z % 2 = 1
            · simp only [hz, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_of_le_one_right (abs_nonneg _) (sparse_orbit_loss_telescope_45a ℓ hz).2.2.2
            · simp [hz]
        exact (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_tsum (fun z => by
          by_cases hz : z % 2 = 1
          · simp only [hz, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (sparse_orbit_loss_telescope_45a ℓ hz).2.2.2
          · simp [hz]) hsm))
    have hsmu : Summable (fun m : ℕ => ∑' z : ℕ, if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * sparseUntwistedLimit_45a ℓ z else 0) :=
      Summable.of_norm (hsrc.2.2.2.2.2.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
        have hsm := (hsrc.2.2.2.2.2.2 m).2
        have h1 : Summable (fun z : ℕ => ‖if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * sparseUntwistedLimit_45a ℓ z else 0‖) :=
          hsm.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
            split_ifs with hz
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have h2 : ‖sparseUntwistedLimit_45a ℓ z‖ ≤ 1 := by
                unfold sparseUntwistedLimit_45a; split_ifs
                · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fate1Harmonic_spec_45a.1 z).1]
                  exact (fate1Harmonic_spec_45a.1 z).2
                · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rDiscInf_nonneg z)]
                  exact rDiscInf_le_one z
                · simp
              exact mul_le_of_le_one_right (abs_nonneg _) h2
            · simp
        exact (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_tsum (fun z => by
          split_ifs with hz
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h2 : ‖sparseUntwistedLimit_45a ℓ z‖ ≤ 1 := by
              unfold sparseUntwistedLimit_45a; split_ifs
              · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fate1Harmonic_spec_45a.1 z).1]
                exact (fate1Harmonic_spec_45a.1 z).2
              · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rDiscInf_nonneg z)]
                exact rDiscInf_le_one z
              · simp
            exact mul_le_of_le_one_right (abs_nonneg _) h2
          · simp) hsm))
    have hsome_eq : (∑' m : ℕ, ∑' z : ℕ, g ℓ (some m, z)) =
        (∑' m : ℕ, (omegaPhase ℓ) ^ (m + 1) * ∑' z : ℕ, if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * sparseSourceLimit ℓ z else 0) -
        (∑' m : ℕ, ∑' z : ℕ, if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * sparseUntwistedLimit_45a ℓ z else 0) := by
      rw [← hsma.tsum_sub hsmu]
      refine tsum_congr fun m => ?_
      have hsm := (hsrc.2.2.2.2.2.2 m).2
      have hza : Summable (fun z : ℕ => if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * ((omegaPhase ℓ) ^ (m + 1) * sparseSourceLimit ℓ z) else 0) :=
        Summable.of_norm (hsm.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
          split_ifs with hz
          · rw [norm_mul, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (sparse_orbit_loss_telescope_45a ℓ hz).2.2.2
          · simp)
      have hzu : Summable (fun z : ℕ => if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * sparseUntwistedLimit_45a ℓ z else 0) :=
        Summable.of_norm (hsm.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
          split_ifs with hz
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h2 : ‖sparseUntwistedLimit_45a ℓ z‖ ≤ 1 := by
              unfold sparseUntwistedLimit_45a; split_ifs
              · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fate1Harmonic_spec_45a.1 z).1]
                exact (fate1Harmonic_spec_45a.1 z).2
              · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rDiscInf_nonneg z)]
                exact rDiscInf_le_one z
              · simp
            exact mul_le_of_le_one_right (abs_nonneg _) h2
          · simp)
      have hpull : (omegaPhase ℓ) ^ (m + 1) * (∑' z : ℕ, if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * sparseSourceLimit ℓ z else 0) =
          ∑' z : ℕ, if z % 2 = 1 then (sparseSourceSucc m z : ℂ) * ((omegaPhase ℓ) ^ (m + 1) * sparseSourceLimit ℓ z) else 0 := by
        rw [← tsum_mul_left]; exact tsum_congr fun z => by split_ifs <;> ring
      rw [hpull, ← hza.tsum_sub hzu]
      exact tsum_congr fun z => by dsimp [g]; split_ifs <;> ring
    rw [hnone_eq, hsome_eq]; ring
  -- Now prove `fejerL2Sq L (fun ℓ => ∑'_p g ℓ p) → 0` by `ε`-truncation!
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ_pos : 0 < Real.sqrt (ε / 4) / 2 := by positivity
  -- Pick a finite `S : Finset (Option ℕ × ℕ)` with `∑'_{p ∉ S} 2 * |a p| < √(ε / 4)`!
  obtain ⟨S, hS⟩ : ∃ S : Finset (Option ℕ × ℕ), (∑' p : Option ℕ × ℕ, if p ∉ S then 2 * |a p| else 0) < Real.sqrt (ε / 4) := by
    have hhas := (ha_summ.mul_left 2).hasSum
    have hdist : ∀ᶠ s : Finset (Option ℕ × ℕ) in atTop,
        dist (∑ b ∈ s, 2 * |a b|) (∑' b : Option ℕ × ℕ, 2 * |a b|) < Real.sqrt (ε / 4) :=
      Metric.tendsto_nhds.mp hhas (Real.sqrt (ε / 4)) (by positivity)
    obtain ⟨S, hS⟩ := eventually_atTop.mp hdist
    refine ⟨S, ?_⟩
    have hd := hS S Finset.Subset.rfl
    have hsplit : (∑ p ∈ S, 2 * |a p|) + (∑' p : Option ℕ × ℕ, if p ∉ S then 2 * |a p| else 0) = ∑' p : Option ℕ × ℕ, 2 * |a p| := by
      have hs1 : Summable (fun p : Option ℕ × ℕ => if p ∈ S then 2 * |a p| else 0) :=
        summable_of_ne_finset_zero (s := S) fun p hp => by simp [hp]
      have hs2 : Summable (fun p : Option ℕ × ℕ => if p ∉ S then 2 * |a p| else 0) :=
        (ha_summ.mul_left 2).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun p => by by_cases hp : p ∉ S <;> simp [hp])
      have h1 : (∑ p ∈ S, 2 * |a p|) = ∑' p : Option ℕ × ℕ, if p ∈ S then 2 * |a p| else 0 := by
        rw [tsum_eq_sum (s := S) fun p hp => by simp [hp]]
        exact Finset.sum_congr rfl fun p hp => by simp [hp]
      rw [h1, ← hs1.tsum_add hs2]
      exact tsum_congr fun p => by by_cases hp : p ∈ S <;> simp [hp]
    have htail_nn : 0 ≤ ∑' p : Option ℕ × ℕ, if p ∉ S then 2 * |a p| else 0 :=
      tsum_nonneg fun _ => by split_ifs <;> positivity
    rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hd
    linarith
  choose Cf hCf_nn hCf_bd using hg_lip
  set C_S : ℝ := ∑ p ∈ S, Cf p
  have hCS_nn : 0 ≤ C_S := Finset.sum_nonneg fun p _ => hCf_nn p
  have hnorm_all : ∀ ℓ : ℤ, ‖sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ‖ ^ 2 ≤
      2 * C_S ^ 2 * ‖1 - omegaPhase ℓ‖ ^ 2 + ε / 2 := by
    intro ℓ
    rw [hdiff_eq ℓ]
    have hg_summ : Summable (g ℓ) := Summable.of_norm ((ha_summ.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) (hg_norm ℓ))
    have hs1 : Summable (fun p : Option ℕ × ℕ => if p ∈ S then g ℓ p else 0) :=
      summable_of_ne_finset_zero (s := S) fun p hp => by simp [hp]
    have hs2 : Summable (fun p : Option ℕ × ℕ => if p ∉ S then g ℓ p else 0) :=
      Summable.of_norm ((ha_summ.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
        by_cases hp : p ∉ S
        · simp only [hp]; exact hg_norm ℓ p
        · simp [hp])
    have hsp : (∑' p : Option ℕ × ℕ, g ℓ p) = (∑ p ∈ S, g ℓ p) + ∑' p : Option ℕ × ℕ, if p ∉ S then g ℓ p else 0 := by
      have hfin : (∑ p ∈ S, g ℓ p) = ∑' p : Option ℕ × ℕ, if p ∈ S then g ℓ p else 0 := by
        rw [tsum_eq_sum (s := S) fun p hp => by simp [hp]]
        exact Finset.sum_congr rfl fun p hp => by simp [hp]
      rw [hfin, ← hs1.tsum_add hs2]
      exact tsum_congr fun p => by by_cases hp : p ∈ S <;> simp [hp]
    have h1 : ‖∑ p ∈ S, g ℓ p‖ ≤ C_S * ‖1 - omegaPhase ℓ‖ := by
      calc ‖∑ p ∈ S, g ℓ p‖ ≤ ∑ p ∈ S, ‖g ℓ p‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ S, Cf p * ‖1 - omegaPhase ℓ‖ := Finset.sum_le_sum fun p _ => hCf_bd p ℓ
        _ = C_S * ‖1 - omegaPhase ℓ‖ := (Finset.sum_mul _ _ _).symm
    have h2 : ‖∑' p : Option ℕ × ℕ, if p ∉ S then g ℓ p else 0‖ ≤ Real.sqrt (ε / 4) := by
      have hdom : Summable (fun p : Option ℕ × ℕ => if p ∉ S then 2 * |a p| else 0) :=
        (ha_summ.mul_left 2).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun p => by by_cases hp : p ∉ S <;> simp [hp])
      have hns : Summable (fun p : Option ℕ × ℕ => ‖if p ∉ S then g ℓ p else 0‖) :=
        hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
          by_cases hp : p ∉ S
          · simp only [hp]; exact hg_norm ℓ p
          · simp [hp]
      exact ((norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum (fun p => by
        by_cases hp : p ∉ S
        · simp only [hp]; exact hg_norm ℓ p
        · simp [hp]) hdom)).trans hS.le
    have htri : ‖∑' p : Option ℕ × ℕ, g ℓ p‖ ≤ C_S * ‖1 - omegaPhase ℓ‖ + Real.sqrt (ε / 4) := by
      rw [hsp]; exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsqrt_sq : Real.sqrt (ε / 4) ^ 2 = ε / 4 := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (C_S * ‖1 - omegaPhase ℓ‖ - Real.sqrt (ε / 4))]
  -- Since `2 * C_S^2 * fejerL2Sq L (1 - ω) + (ε / 2) * fejerWeightSum L → ε / 2 < ε`, eventually `< ε`!
  have hlim_rhs : Tendsto (fun L : ℕ => 2 * C_S ^ 2 * fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ) + (ε / 2) * fejerWeightSum L)
      atTop (nhds (ε / 2)) := by
    have h1 := (fejerL2Sq_one_sub_omega_tendsto_zero_45a.const_mul (2 * C_S ^ 2)).add
      (fejerWeightSum_tendsto_one.2.const_mul (ε / 2))
    simpa using h1
  obtain ⟨N, hN⟩ := (tendsto_order.mp hlim_rhs).2 ε (by linarith) |> eventually_atTop.mp
  refine ⟨N, fun L hL => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (fejerL2Sq_nonneg_45a L _)]
  have hle_L : fejerL2Sq L (fun ℓ => sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ) ≤
      2 * C_S ^ 2 * fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ) + (ε / 2) * fejerWeightSum L := by
    unfold fejerL2Sq fejerWeightSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hnorm_all ℓ) (fejerWeight_nonneg_45a L ℓ hℓ)
    linarith
  exact hle_L.trans_lt (hN L hL)

/-- Exact two-frequency Fejér duality `∑_{|ℓ| < L} w_L(ℓ) e(ℓ β) = T_L(β)` and `1 ≤ T_L(0)` for `L ≥ 1`! -/
private lemma twoFreqKernel_duality_and_zero_ge_one_45a {L : ℕ} (hL : 1 ≤ L) (β : ℝ) :
    (∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), (fejerWeight L ℓ : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * β)) =
      (twoFreqKernel L β : ℂ) ∧
    1 ≤ twoFreqKernel L 0 := by
  have hLne : L ≠ 0 := by omega
  have hM1 : 1 ≤ fejerOrder L := le_max_left _ _
  have hset : Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1) = Finset.Ioo (-(L : ℤ)) (L : ℤ) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega
  have hsetM : Finset.Icc (-(fejerOrder L : ℤ) + 1) ((fejerOrder L : ℤ) - 1) = Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega
  have hdual : (∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), (fejerWeight L ℓ : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * β)) =
      (twoFreqKernel L β : ℂ) := by
    rw [hset]
    have hrew : ∀ ℓ : ℤ, (fejerWeight L ℓ : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * β) =
        ∑ j ∈ Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ),
          (((1 - (|j| : ℝ) / (fejerOrder L : ℝ)) : ℝ) : ℂ) *
            ((1 / (L : ℂ)) * (((1 - (|ℓ| : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
              cPhase (2 * Real.pi * (ℓ : ℝ) * (β + (j : ℝ) * (Real.log 3 / Real.log 2)))) := by
      intro ℓ
      unfold fejerWeight; simp only [hLne, ↓reduceIte]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, fejerKernel_eq_sum hM1 _, hsetM, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hph : cPhase (2 * Real.pi * (j : ℝ) * ((ℓ : ℝ) * (Real.log 3 / Real.log 2))) * cPhase (2 * Real.pi * (ℓ : ℝ) * β) =
          cPhase (2 * Real.pi * (ℓ : ℝ) * (β + (j : ℝ) * (Real.log 3 / Real.log 2))) := by
        unfold cPhase; rw [← Complex.exp_add]; congr 1; push_cast; ring
      push_cast; linear_combination (((1 / (L : ℂ)) * (1 - ((|ℓ| : ℝ) : ℂ) / (L : ℂ))) * (1 - ((|j| : ℝ) : ℂ) / (fejerOrder L : ℂ))) * hph
    simp_rw [hrew]
    rw [Finset.sum_comm]
    unfold twoFreqKernel; rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, Complex.ofReal_mul]
    congr 1
    unfold fejerNormalizedKernel; simp only [hLne, ↓reduceIte, Complex.ofReal_div]
    rw [fejerKernel_eq_sum hL _, hset, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => by push_cast; ring
  have h1_le : 1 ≤ twoFreqKernel L 0 := by
    unfold twoFreqKernel
    have h0mem : (0 : ℤ) ∈ Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ) := by
      rw [Finset.mem_Ioo]; omega
    have hterm_nn : ∀ j ∈ Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ),
        0 ≤ (1 - (|j| : ℝ) / (fejerOrder L : ℝ)) * fejerNormalizedKernel L (0 + (j : ℝ) * (Real.log 3 / Real.log 2)) := by
      intro j hj
      rw [Finset.mem_Ioo] at hj
      have hMpos : (0 : ℝ) < (fejerOrder L : ℝ) := by exact_mod_cast (show 0 < fejerOrder L by omega)
      have habs : (|j| : ℝ) ≤ (fejerOrder L : ℝ) := by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |j| ≤ (fejerOrder L : ℤ))
      refine mul_nonneg (by rw [sub_nonneg, div_le_one hMpos]; exact habs) ?_
      unfold fejerNormalizedKernel; simp only [hLne, ↓reduceIte]
      exact div_nonneg (fejerKernel_nonneg L _) (Nat.cast_nonneg _)
    have h0_val : (1 - (|(0 : ℤ)| : ℝ) / (fejerOrder L : ℝ)) * fejerNormalizedKernel L (0 + ((0 : ℤ) : ℝ) * (Real.log 3 / Real.log 2)) = 1 := by
      unfold fejerNormalizedKernel; simp only [hLne, ↓reduceIte, abs_zero, Int.cast_zero, zero_div, sub_zero, one_mul, zero_mul, add_zero]
      rw [fejerKernel_zero_phase hL, div_self (by exact_mod_cast hLne)]
    calc (1 : ℝ) = (1 - (|(0 : ℤ)| : ℝ) / (fejerOrder L : ℝ)) * fejerNormalizedKernel L (0 + ((0 : ℤ) : ℝ) * (Real.log 3 / Real.log 2)) := h0_val.symm
      _ ≤ _ := Finset.single_le_sum hterm_nn h0mem
  exact ⟨hdual, h1_le⟩

private lemma fejerL2Sq_atomic_diag_floor_45a {ι : Type*} {L : ℕ} (hL : 1 ≤ L)
    (c : ι → ℝ) (θ : ι → ℝ) (hc_nn : ∀ s, 0 ≤ c s) (hc_summ : Summable c) (s₀ : ι) :
    (c s₀) ^ 2 ≤ fejerL2Sq L (fun ℓ => ∑' s : ι, (c s : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * θ s)) := by
  have hprod_c : Summable (fun p : ι × ι => c p.1 * c p.2) :=
    (summable_prod_of_nonneg (fun p => mul_nonneg (hc_nn p.1) (hc_nn p.2))).mpr
      ⟨fun s => hc_summ.mul_left (c s), (hc_summ.mul_right (∑' t, c t)).congr fun s => tsum_mul_left.symm⟩
  have hnorm_sq : ∀ ℓ : ℤ, ‖∑' s : ι, (c s : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * θ s)‖ ^ 2 =
      (∑' p : ι × ι, ((c p.1 * c p.2 : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * (θ p.1 - θ p.2))).re := by
    intro ℓ
    set S := ∑' s : ι, (c s : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * θ s)
    have hns : (‖S‖ ^ 2 : ℝ) = (S * starRingEnd ℂ S).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hns]
    have hpC : Summable (fun p : ι × ι =>
        ((c p.1 * c p.2 : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * (θ p.1 - θ p.2))) :=
      Summable.of_norm (hprod_c.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hc_nn p.1) (hc_nn p.2)),
          show ‖cPhase (2 * Real.pi * (ℓ : ℝ) * (θ p.1 - θ p.2))‖ = 1 by unfold cPhase; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, mul_one])
    congr 1
    calc S * starRingEnd ℂ S
        = (∑' s : ι, (c s : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * θ s)) *
            (∑' t : ι, starRingEnd ℂ ((c t : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * θ t))) := by
          dsimp [S]; rw [Complex.conj_tsum]
      _ = ∑' s : ι, ∑' t : ι,
            ((c s : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * θ s)) * starRingEnd ℂ ((c t : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * θ t)) := by
          rw [← tsum_mul_right]
          exact tsum_congr fun s => tsum_mul_left.symm
      _ = ∑' s : ι, ∑' t : ι,
            ((c s * c t : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * (θ s - θ t)) := by
          refine tsum_congr fun s => tsum_congr fun t => ?_
          have hconj_ph : starRingEnd ℂ (cPhase (2 * Real.pi * (ℓ : ℝ) * θ t)) = cPhase (-(2 * Real.pi * (ℓ : ℝ) * θ t)) := by
            unfold cPhase; rw [← Complex.exp_conj]; simp [map_ofNat]
          rw [map_mul, Complex.conj_ofReal, hconj_ph]
          have hadd : cPhase (2 * Real.pi * (ℓ : ℝ) * θ s) * cPhase (-(2 * Real.pi * (ℓ : ℝ) * θ t)) =
              cPhase (2 * Real.pi * (ℓ : ℝ) * (θ s - θ t)) := by
            unfold cPhase; rw [← Complex.exp_add]; congr 1; push_cast; ring
          push_cast; linear_combination (c s : ℂ) * (c t : ℂ) * hadd
      _ = _ := (hpC.tsum_prod' (fun s => hpC.comp_injective (Prod.mk_right_injective s))).symm
  have hE_eq : fejerL2Sq L (fun ℓ => ∑' s : ι, (c s : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * θ s)) =
      ∑' p : ι × ι, c p.1 * c p.2 * twoFreqKernel L (θ p.1 - θ p.2) := by
    unfold fejerL2Sq
    simp_rw [hnorm_sq]
    have hre_pull : ∀ ℓ : ℤ,
        fejerWeight L ℓ * (∑' p : ι × ι, ((c p.1 * c p.2 : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * (θ p.1 - θ p.2))).re =
        ((fejerWeight L ℓ : ℂ) * ∑' p : ι × ι, ((c p.1 * c p.2 : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * (θ p.1 - θ p.2))).re :=
      fun ℓ => by simp
    simp_rw [hre_pull]
    rw [← Complex.re_sum]
    have hp_ell : ∀ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        Summable (fun p : ι × ι =>
          (fejerWeight L ℓ : ℂ) * (((c p.1 * c p.2 : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * (θ p.1 - θ p.2)))) := fun ℓ _ =>
      Summable.of_norm ((hprod_c.mul_left |fejerWeight L ℓ|).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hc_nn p.1) (hc_nn p.2)),
          show ‖cPhase (2 * Real.pi * (ℓ : ℝ) * (θ p.1 - θ p.2))‖ = 1 by unfold cPhase; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, mul_one])
    have hswap : (∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        (fejerWeight L ℓ : ℂ) * ∑' p : ι × ι, ((c p.1 * c p.2 : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * (θ p.1 - θ p.2))) =
        ∑' p : ι × ι, ((c p.1 * c p.2 * twoFreqKernel L (θ p.1 - θ p.2) : ℝ) : ℂ) := by
      have h1 : ∀ ℓ : ℤ, (fejerWeight L ℓ : ℂ) * ∑' p : ι × ι,
          ((c p.1 * c p.2 : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * (θ p.1 - θ p.2)) =
          ∑' p : ι × ι, (fejerWeight L ℓ : ℂ) * (((c p.1 * c p.2 : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * (θ p.1 - θ p.2))) :=
        fun ℓ => tsum_mul_left.symm
      simp_rw [h1]
      rw [← Summable.tsum_finsetSum hp_ell]
      refine tsum_congr fun p => ?_
      have hpull : (∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
          (fejerWeight L ℓ : ℂ) * (((c p.1 * c p.2 : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * (θ p.1 - θ p.2)))) =
          ((c p.1 * c p.2 : ℝ) : ℂ) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
            (fejerWeight L ℓ : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * (θ p.1 - θ p.2)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull, (twoFreqKernel_duality_and_zero_ge_one_45a hL (θ p.1 - θ p.2)).1, ← Complex.ofReal_mul]
    rw [hswap, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [hE_eq]
  have hT_bd := twoFreqKernel_basic_and_near_collision.2.1 L
  have htot_summ : Summable (fun p : ι × ι => c p.1 * c p.2 * twoFreqKernel L (θ p.1 - θ p.2)) :=
    (hprod_c.mul_right (twoFreqKernel L 0)).of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (hc_nn p.1) (hc_nn p.2)) (hT_bd _).1)
      (fun p => mul_le_mul_of_nonneg_left (hT_bd _).2 (mul_nonneg (hc_nn p.1) (hc_nn p.2)))
  have hsingle := htot_summ.le_tsum (s₀, s₀) (fun p _ => mul_nonneg (mul_nonneg (hc_nn p.1) (hc_nn p.2)) (hT_bd _).1)
  have hdiag : (c s₀) ^ 2 ≤ c s₀ * c s₀ * twoFreqKernel L (θ s₀ - θ s₀) := by
    rw [sub_self, sq]
    exact le_mul_of_one_le_right (mul_nonneg (hc_nn s₀) (hc_nn s₀)) (twoFreqKernel_duality_and_zero_ge_one_45a hL 0).2
  exact hdiag.trans hsingle

/-- **Untwisted Fejér energy floor (`fejerL2Sq_sparseUntwisted_ge_sq_45a`):**
For EVERY `L ≥ 1`, `sparseRayFlux ^ 2 ≤ fejerL2Sq L sparseUntwistedFourier_45a`! -/
private lemma fejerL2Sq_sparseUntwisted_ge_sq_45a {L : ℕ} (hL : 1 ≤ L) :
    sparseRayFlux ^ 2 ≤ fejerL2Sq L sparseUntwistedFourier_45a := by
  have hflux_summ := (sparseUntwistedFourier_eq_source_sum_45a 0).1
  let c : Option DivComp → ℝ := fun s => match s with | none => sparseRayFlux | some B => killedCompFlux B
  let θ : Option DivComp → ℝ := fun s => match s with
    | none => Real.log test28RayQ / Real.log 2
    | some B => compPhaseLog2 B
  have hc_nn : ∀ s : Option DivComp, 0 ≤ c s := fun s => by
    cases s with
    | none => exact le_trans sparseRayFlux_pos_lower_bound_45a.2.2.2.1.le sparseRayFlux_pos_lower_bound_45a.2.2.2.2
    | some B => exact killedCompFlux_nonneg_45a B
  have hc_summ : Summable c := (summable_option_iff_45a (f := c)).mpr hflux_summ
  have hU_eq : sparseUntwistedFourier_45a = fun ℓ : ℤ => ∑' s : Option DivComp, (c s : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * θ s) := by
    funext ℓ
    have hs : Summable (fun s : Option DivComp => (c s : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * θ s)) :=
      Summable.of_norm (hc_summ.of_nonneg_of_le (fun _ => norm_nonneg _) fun s => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc_nn s),
          show ‖cPhase (2 * Real.pi * (ℓ : ℝ) * θ s)‖ = 1 by unfold cPhase; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, mul_one])
    rw [tsum_option_45a _ hs]
    unfold sparseUntwistedFourier_45a
    refine congrArg₂ (· + ·) ?_ ?_
    · change (sparseRayFlux : ℂ) * dyadicPhase ℓ test28RayQ =
        (sparseRayFlux : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * (Real.log test28RayQ / Real.log 2))
      exact congrArg ((sparseRayFlux : ℂ) * ·) (by unfold dyadicPhase dyadicFreq; exact congrArg cPhase (by ring))
    · refine tsum_congr fun B => ?_
      change (killedCompFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B)) =
        (killedCompFlux B : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * compPhaseLog2 B)
      exact congrArg ((killedCompFlux B : ℂ) * ·) (by unfold dyadicPhase dyadicFreq compPhaseLog2; exact congrArg cPhase (by ring))
  have hfloor := fejerL2Sq_atomic_diag_floor_45a hL c θ hc_nn hc_summ none
  change sparseRayFlux ^ 2 ≤ fejerL2Sq L (fun ℓ => ∑' s : Option DivComp, (c s : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * θ s)) at hfloor
  rwa [← hU_eq] at hfloor

/-- **Pillar 3B Flagship (`sparse_test28b_positive_flux_cutoff_and_fejer_energy`):**
WITHOUT assuming Collatz, Sparse Test 28b satisfies:
1. Joint absolute summability `∑'_j ∑'_n |b_n^∘(r_j)| < ∞` and nonnegative first-entry masses `p(r_j) = lim a_n^∘(r_j) ≥ 0`;
2. Exact renewal formula `h(H)/H = ∑'_j p(r_j) ∑'_t 1_{U^t r_j = H} R_t(r_j) ≤ (3 H + 1) ∑'_j p(r_j)`;
3. Strictly positive escaping flux `0 < h(H) / (Q^* * (3 H + 1)) ≤ F_R^*`;
4. Exact cutoff shift `C_*(ℓ) - C_3(ℓ) = (1 - ω_ℓ) ⟨q_0^*, P_ℓ⟩` with `C_*(0) = (1/2) log(4/3)` and exact twisted conservation law `S_ℓ^* + μ̂_*(ℓ) = C_*(ℓ)`;
5. Strictly positive Fejér energy floor `0 < (F_R^*)^2 ≤ liminf_{L → ∞} E_L^*`! -/
theorem sparse_test28b_positive_flux_cutoff_and_fejer_energy :
    Summable (fun p : ℕ × ℕ => |killedRecipDiff p.2 (test28Ray p.1)|) ∧
    (∀ j : ℕ, Tendsto (fun n : ℕ => killedRecip n (test28Ray j)) atTop (nhds (rayFirstEntry (test28Ray j))) ∧
      0 ≤ rayFirstEntry (test28Ray j)) ∧
    (syrLimit test28H / (test28H : ℝ) =
      ∑' j : ℕ, rayFirstEntry (test28Ray j) *
        (∑' t : ℕ, if syrOdd (test28Ray j) t = test28H then rDiscProd (test28Ray j) t else 0)) ∧
    (syrLimit test28H / (test28H : ℝ) ≤ (3 * (test28H : ℝ) + 1) * ∑' j : ℕ, rayFirstEntry (test28Ray j)) ∧
    (0 < syrLimit test28H / (test28RayQ * (3 * (test28H : ℝ) + 1)) ∧
      syrLimit test28H / (test28RayQ * (3 * (test28H : ℝ) + 1)) ≤ sparseRayFlux) ∧
    (∀ ℓ : ℤ, sparseCutoffConst ℓ - twistedCutoffConst ℓ = (1 - omegaPhase ℓ) * sparseQ0Mellin ℓ ∧
      sparseTotalDefect ℓ + sparseAtomicFourierCoeff ℓ = sparseCutoffConst ℓ) ∧
    sparseCutoffConst 0 = (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ) ∧
    (0 < sparseRayFlux ^ 2 ∧ sparseRayFlux ^ 2 ≤ Filter.liminf sparseFejerEnergy atTop) := by
  have hflux := sparseRayFlux_pos_lower_bound_45a
  have hF_pos : 0 < sparseRayFlux := lt_of_lt_of_le hflux.2.2.2.1 hflux.2.2.2.2
  have hliminf : sparseRayFlux ^ 2 ≤ Filter.liminf sparseFejerEnergy atTop := by
    -- By triangle inequality: `F_R^* ≤ √(E_L^*) + √(fejerL2Sq L C_*) + √(fejerL2Sq L (μ̂_* - G_*))` for all `L ≥ 1`!
    have htri : ∀ L : ℕ, 1 ≤ L →
        sparseRayFlux - Real.sqrt (fejerL2Sq L sparseCutoffConst) -
          Real.sqrt (fejerL2Sq L (fun ℓ => sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ)) ≤
          Real.sqrt (sparseFejerEnergy L) := by
      intro L hL
      have hU_eq : sparseUntwistedFourier_45a = fun ℓ =>
          (-sparseTotalDefect ℓ) + (sparseCutoffConst ℓ + (-(sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ))) :=
        funext fun ℓ => by linear_combination sparse_twisted_conservation_law_45a ℓ
      have hneg_sq : ∀ f : ℤ → ℂ, fejerL2Sq L (fun ℓ => -f ℓ) = fejerL2Sq L f := fun f => by
        unfold fejerL2Sq; exact Finset.sum_congr rfl fun _ _ => by rw [norm_neg]
      have h1 : sparseRayFlux ≤ Real.sqrt (fejerL2Sq L sparseUntwistedFourier_45a) := by
        rw [Real.le_sqrt hF_pos.le (fejerL2Sq_nonneg_45a L _)]
        exact fejerL2Sq_sparseUntwisted_ge_sq_45a hL
      have h2 := fejerL2Sq_sqrt_add_le_45a L (fun ℓ => -sparseTotalDefect ℓ)
        (fun ℓ => sparseCutoffConst ℓ + -(sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ))
      have h3 := fejerL2Sq_sqrt_add_le_45a L sparseCutoffConst (fun ℓ => -(sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ))
      rw [← hU_eq, hneg_sq sparseTotalDefect] at h2
      rw [hneg_sq (fun ℓ => sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ)] at h3
      unfold sparseFejerEnergy
      linarith
    -- For every `ε > 0`, eventually `(F_R^* - ε)^2 ≤ sparseFejerEnergy L`!
    have h_ev : ∀ a : ℝ, a < sparseRayFlux ^ 2 → ∀ᶠ L : ℕ in atTop, a ≤ sparseFejerEnergy L := by
      intro a ha
      by_cases ha0 : a ≤ 0
      · exact eventually_atTop.mpr ⟨0, fun L _ => ha0.trans (fejerL2Sq_nonneg_45a L _)⟩
      · push Not at ha0
        have hsqa : Real.sqrt a < sparseRayFlux := by
          rw [Real.sqrt_lt' hF_pos]; exact ha
        have hlim_lb : Tendsto (fun L : ℕ => sparseRayFlux - Real.sqrt (fejerL2Sq L sparseCutoffConst) -
            Real.sqrt (fejerL2Sq L (fun ℓ => sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ)))
            atTop (nhds sparseRayFlux) := by
          have h1 : Tendsto (fun L : ℕ => Real.sqrt (fejerL2Sq L sparseCutoffConst)) atTop (nhds 0) := by
            have h := Real.continuous_sqrt.continuousAt.tendsto.comp fejerL2Sq_sparseCutoffConst_tendsto_zero_45a
            rw [Real.sqrt_zero] at h; exact h
          have h2 : Tendsto (fun L : ℕ => Real.sqrt (fejerL2Sq L (fun ℓ => sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ)))
              atTop (nhds 0) := by
            have h := Real.continuous_sqrt.continuousAt.tendsto.comp fejerL2Sq_sparseAtomic_sub_untwisted_tendsto_zero_45a
            rw [Real.sqrt_zero] at h; exact h
          simpa using (tendsto_const_nhds.sub h1).sub h2
        filter_upwards [(tendsto_order.mp hlim_lb).1 (Real.sqrt a) hsqa, eventually_ge_atTop 1] with L hLgt hL1
        have hle := hLgt.le.trans (htri L hL1)
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg a) hle 2
        unfold sparseFejerEnergy at hsq ⊢
        rwa [Real.sq_sqrt ha0.le, Real.sq_sqrt (fejerL2Sq_nonneg_45a L _)] at hsq
    -- Upper bound `IsBoundedUnder (· ≤ ·) atTop sparseFejerEnergy` (so `liminf` is well-behaved in `ℝ`)!
    have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) atTop sparseFejerEnergy := by
      -- Since `‖G_*(ℓ)‖ ≤ F_R^* + ∑'_B F_B^∘`, `fejerL2Sq L G_* ≤ M_U^2 * fejerWeightSum L → M_U^2`!
      set MU : ℝ := sparseRayFlux + ∑' B : DivComp, killedCompFlux B
      have hU_bd : ∀ ℓ : ℤ, ‖sparseUntwistedFourier_45a ℓ‖ ≤ MU := fun ℓ => by
        unfold sparseUntwistedFourier_45a
        have hs : Summable (fun B : DivComp => ‖(killedCompFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B))‖) :=
          ((sparseUntwistedFourier_eq_source_sum_45a 0).1).congr fun B => by
            rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (killedCompFlux_nonneg_45a B)]
        have h1 : ‖(sparseRayFlux : ℂ) * dyadicPhase ℓ test28RayQ‖ = sparseRayFlux := by
          rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF_pos]
        have h2 : ‖∑' B : DivComp, (killedCompFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B))‖ ≤ ∑' B : DivComp, killedCompFlux B :=
          (norm_tsum_le_tsum_norm hs).trans (le_of_eq (tsum_congr fun B => by
            rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (killedCompFlux_nonneg_45a B)]))
        exact (norm_add_le _ _).trans (by rw [h1]; linarith)
      have hU_L2 : ∀ L : ℕ, fejerL2Sq L sparseUntwistedFourier_45a ≤ MU ^ 2 * fejerWeightSum L := fun L => by
        unfold fejerL2Sq fejerWeightSum; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        calc fejerWeight L ℓ * ‖sparseUntwistedFourier_45a ℓ‖ ^ 2
            ≤ fejerWeight L ℓ * MU ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hU_bd ℓ) 2) (fejerWeight_nonneg_45a L ℓ hℓ)
          _ = MU ^ 2 * fejerWeight L ℓ := mul_comm _ _
      have hlim_U : Tendsto (fun L : ℕ => MU ^ 2 * fejerWeightSum L) atTop (nhds (MU ^ 2)) := by
        simpa using fejerWeightSum_tendsto_one.2.const_mul (MU ^ 2)
      have hlim_tot : Tendsto (fun L : ℕ => 3 * (fejerL2Sq L sparseCutoffConst +
          fejerL2Sq L (fun ℓ => sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ) +
          MU ^ 2 * fejerWeightSum L)) atTop (nhds (3 * MU ^ 2)) := by
        have h := ((fejerL2Sq_sparseCutoffConst_tendsto_zero_45a.add fejerL2Sq_sparseAtomic_sub_untwisted_tendsto_zero_45a).add hlim_U).const_mul 3
        simpa using h
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim_tot).2 (3 * MU ^ 2 + 1) (by linarith))
      refine ⟨3 * MU ^ 2 + 1, eventually_atTop.mpr ⟨N, fun L hL => ?_⟩⟩
      have hS_eq : sparseTotalDefect = fun ℓ =>
          sparseCutoffConst ℓ + (-(sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ) + (-sparseUntwistedFourier_45a ℓ)) :=
        funext fun ℓ => by linear_combination sparse_twisted_conservation_law_45a ℓ
      have hneg_sq : ∀ f : ℤ → ℂ, fejerL2Sq L (fun ℓ => -f ℓ) = fejerL2Sq L f := fun f => by
        unfold fejerL2Sq; exact Finset.sum_congr rfl fun _ _ => by rw [norm_neg]
      have h1 := fejerL2Sq_sqrt_add_le_45a L sparseCutoffConst
        (fun ℓ => -(sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ) + -sparseUntwistedFourier_45a ℓ)
      have h2 := fejerL2Sq_sqrt_add_le_45a L (fun ℓ => -(sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ))
        (fun ℓ => -sparseUntwistedFourier_45a ℓ)
      rw [← hS_eq] at h1
      rw [hneg_sq, hneg_sq] at h2
      have h3 : Real.sqrt (sparseFejerEnergy L) ≤
          Real.sqrt (fejerL2Sq L sparseCutoffConst) +
          Real.sqrt (fejerL2Sq L (fun ℓ => sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ)) +
          Real.sqrt (fejerL2Sq L sparseUntwistedFourier_45a) := by
        unfold sparseFejerEnergy; linarith
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
      unfold sparseFejerEnergy at hsq ⊢
      rw [Real.sq_sqrt (fejerL2Sq_nonneg_45a L _)] at hsq
      have ha := Real.sq_sqrt (fejerL2Sq_nonneg_45a L sparseCutoffConst)
      have hb := Real.sq_sqrt (fejerL2Sq_nonneg_45a L (fun ℓ => sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ))
      have hc := Real.sq_sqrt (fejerL2Sq_nonneg_45a L sparseUntwistedFourier_45a)
      have hcs3 : fejerL2Sq L sparseTotalDefect ≤ 3 * (fejerL2Sq L sparseCutoffConst +
          fejerL2Sq L (fun ℓ => sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ) +
          fejerL2Sq L sparseUntwistedFourier_45a) := by
        set x := Real.sqrt (fejerL2Sq L sparseCutoffConst)
        set y := Real.sqrt (fejerL2Sq L (fun ℓ => sparseAtomicFourierCoeff ℓ - sparseUntwistedFourier_45a ℓ))
        set z := Real.sqrt (fejerL2Sq L sparseUntwistedFourier_45a)
        nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
      have hle_N := (hN L hL).le
      change fejerL2Sq L sparseTotalDefect ≤ 3 * MU ^ 2 + 1
      linarith [hU_L2 L]
    by_contra hlt
    push Not at hlt
    have hmid : (Filter.liminf sparseFejerEnergy atTop + sparseRayFlux ^ 2) / 2 < sparseRayFlux ^ 2 := by linarith
    have hle := Filter.le_liminf_of_le (Filter.IsBoundedUnder.isCoboundedUnder_ge hbdd_above) (h_ev _ hmid)
    linarith
  exact ⟨killedRecipDiff_ray_abs_summable_45a.1,
    killedRecipDiff_ray_abs_summable_45a.2.1,
    hflux.1, hflux.2.1,
    ⟨hflux.2.2.2.1, hflux.2.2.2.2⟩,
    fun ℓ => ⟨(sparseCutoffConst_shift_and_zero_45a ℓ).1, sparse_twisted_conservation_law_45a ℓ⟩,
    (sparseCutoffConst_shift_and_zero_45a 0).2,
    ⟨sq_pos_of_pos hF_pos, hliminf⟩⟩

end Pillar3SparseTest28b

/-! ## Section 4: Pillar 4 — Surviving Arithmetic Door: Exact Primitive Fourier Crossing Identity on `C_v` -/

section Pillar4CrossingCut

/-- The remaining-phase crossing cut `C_v = {x odd divergent : d(U x) < v ≤ d(x)}`. -/
def crossingCut (v : ℝ) : Set ℕ :=
  {x : ℕ | Odd x ∧ IsDivergentOrbit x ∧ remainingPhase (syr x) < v ∧ v ≤ remainingPhase x}

/-- Normalized ternary Fourier coefficient `ρ̂_n(u) = fourierCoeff (3^n) (syrLaw n) (-u)`
so that `(syrDensity n x : ℂ) = ∑ u : ZMod (3^n), ρ̂_n(u) * eMod (3^n) (u * x)`. -/
noncomputable def syrDensityFourier (n : ℕ) (u : ZMod (3 ^ n)) : ℂ :=
  Collatz.Theory.fourierCoeff (3 ^ n) (fun z => (Collatz.Theory.syrLaw n z : ℂ)) (-u)

/-- Localized-source crossing transform `T_ℓ(v)` on the remaining-phase cut `C_v`:
`T_ℓ(v) = ∑'_{x ∈ C_v} (R_∞(x) * Q(x)^{i τ_ℓ} / x) * ∑'_{n : ℕ, 3^n > x} ω_ℓ^n * (ρ_{n+1}(x) - ρ_n(x))`. -/
noncomputable def crossingTransform (ℓ : ℤ) (v : ℝ) : ℂ :=
  ∑' x : ℕ,
    if x ∈ crossingCut v then
      (((rDiscInf x / (x : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight x)) *
        ∑' n : ℕ, if x < 3 ^ n then (omegaPhase ℓ) ^ n * ((syrDensity (n + 1) x - syrDensity n x : ℝ) : ℂ) else 0
    else 0

private lemma twoVal_unique_45a {n a y : ℕ} (hy : y % 2 = 1) (h : 2 ^ a * y = n) :
    twoVal n = a ∧ n / 2 ^ a = y := by
  have hdiv : n / 2 ^ a = y := by rw [← h, Nat.mul_div_right y (by positivity)]
  have hval : ∀ k : ℕ, twoVal (2 ^ k * y) = k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      cases y with
      | zero => omega
      | succ m => unfold twoVal; simp [show (m + 1) % 2 ≠ 0 by omega]
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      have hpos : 0 < 2 ^ k * y := Nat.mul_pos (by positivity) (by omega)
      obtain ⟨m, hm⟩ : ∃ m, 2 * (2 ^ k * y) = m + 1 := ⟨2 * (2 ^ k * y) - 1, by omega⟩
      rw [hm]; conv_lhs => unfold twoVal
      have hev : (m + 1) % 2 = 0 := by omega
      have hq : (m + 1) / 2 = 2 ^ k * y := by omega
      simp [hev, hq, ih]
  rw [← h, hval a]
  exact ⟨rfl, by simpa [h] using hdiv⟩

/-- **Pillar 4.1 (`mem_crossingCut_iff_inverse_lattice`):**
Exact inverse-lattice truncation characterization of the remaining-phase cut `C_v`:
`x ∈ C_v ↔ ∃ y odd divergent with d(y) < v, ∃ a ≥ 1, 3 x + 1 = 2^a y ∧ 2^a y ≤ 1 / (1 - exp(-(v - d(y))))`. -/
theorem mem_crossingCut_iff_inverse_lattice {v : ℝ} {x : ℕ} :
    x ∈ crossingCut v ↔
      ∃ y : ℕ, Odd y ∧ IsDivergentOrbit y ∧ remainingPhase y < v ∧
        ∃ a : ℕ, 1 ≤ a ∧ 3 * x + 1 = 2 ^ a * y ∧
          ((2 ^ a * y : ℕ) : ℝ) ≤ 1 / (1 - Real.exp (-(v - remainingPhase y))) := by
  have hstep_equiv : ∀ {x y a : ℕ}, x % 2 = 1 → IsDivergentOrbit x →
      y = syr x → 3 * x + 1 = 2 ^ a * y → remainingPhase y < v →
      (v ≤ remainingPhase x ↔
        ((2 ^ a * y : ℕ) : ℝ) ≤ 1 / (1 - Real.exp (-(v - remainingPhase y)))) := by
    intro x y a hx hdiv hy h3x hdy_lt
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have h2ay_eq : ((2 ^ a * y : ℕ) : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast h3x.symm
    have h2ay_pos : (0 : ℝ) < ((2 ^ a * y : ℕ) : ℝ) := by rw [h2ay_eq]; positivity
    have hstep := (remainingPhase_series_and_edge_integral hx hdiv).2.2.1
    rw [← hy] at hstep
    have h1sub_pos : 0 < 1 - 1 / ((2 ^ a * y : ℕ) : ℝ) := by
      rw [h2ay_eq, sub_pos, div_lt_one (by positivity)]; linarith
    have hinv_eq : 1 + 1 / (3 * (x : ℝ)) = (1 - 1 / ((2 ^ a * y : ℕ) : ℝ))⁻¹ := by
      rw [h2ay_eq]; field_simp [hx_pos.ne']; ring
    have hlog_eq : Real.log (1 - 1 / ((2 ^ a * y : ℕ) : ℝ)) = -(remainingPhase x - remainingPhase y) := by
      rw [hstep, hinv_eq, Real.log_inv, neg_neg]
    have hexp_pos : 0 < 1 - Real.exp (-(v - remainingPhase y)) := by
      rw [sub_pos, Real.exp_lt_one_iff]; linarith
    constructor
    · intro hv_le
      have hlog_le : Real.log (1 - 1 / ((2 ^ a * y : ℕ) : ℝ)) ≤ -(v - remainingPhase y) := by
        rw [hlog_eq]; linarith
      have hexp_le : 1 - 1 / ((2 ^ a * y : ℕ) : ℝ) ≤ Real.exp (-(v - remainingPhase y)) := by
        have h1 := Real.exp_le_exp.mpr hlog_le
        rwa [Real.exp_log h1sub_pos] at h1
      have hinv_le : 1 - Real.exp (-(v - remainingPhase y)) ≤ 1 / ((2 ^ a * y : ℕ) : ℝ) := by linarith
      rw [le_div_iff₀ hexp_pos]
      have h2 := mul_le_mul_of_nonneg_left hinv_le h2ay_pos.le
      rw [mul_one_div_cancel h2ay_pos.ne'] at h2
      linarith
    · intro hle
      have hinv_le : 1 - Real.exp (-(v - remainingPhase y)) ≤ 1 / ((2 ^ a * y : ℕ) : ℝ) := by
        rw [le_div_iff₀ hexp_pos] at hle
        rw [le_div_iff₀ h2ay_pos]; linarith
      have hexp_le : 1 - 1 / ((2 ^ a * y : ℕ) : ℝ) ≤ Real.exp (-(v - remainingPhase y)) := by linarith
      have hlog_le : Real.log (1 - 1 / ((2 ^ a * y : ℕ) : ℝ)) ≤ -(v - remainingPhase y) := by
        have h1 := Real.log_le_log h1sub_pos hexp_le
        rwa [Real.log_exp] at h1
      rw [hlog_eq] at hlog_le
      linarith
  constructor
  · rintro ⟨hxodd, hdiv, hdy_lt, hv_le⟩
    have hx : x % 2 = 1 := Nat.odd_iff.mp hxodd
    have hsp := syr_spec_45a x
    refine ⟨syr x, Nat.odd_iff.mpr hsp.2, (isDivergentOrbit_syr_iff_45a hx).mpr hdiv, hdy_lt,
      syrVal x, syrVal_pos_45a hx, hsp.1.symm, ?_⟩
    exact (hstep_equiv hx hdiv rfl hsp.1.symm hdy_lt).mp hv_le
  · rintro ⟨y, hyodd, hydiv, hdy_lt, a, ha1, h3x, hle⟩
    have hy : y % 2 = 1 := Nat.odd_iff.mp hyodd
    have h2_dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have hx : x % 2 = 1 := by
      rcases h2_dvd with ⟨k, hk⟩
      have hmul : 2 * (k * y) = 3 * x + 1 := by rw [← mul_assoc, ← hk, h3x]
      omega
    have hu := twoVal_unique_45a hy h3x.symm
    have hsyr_eq : syr x = y := by unfold syr syrC syrCVal; rw [hu.1]; exact hu.2
    have hdiv : IsDivergentOrbit x := (isDivergentOrbit_syr_iff_45a hx).mp (hsyr_eq ▸ hydiv)
    refine ⟨Nat.odd_iff.mpr hx, hdiv, hsyr_eq.symm ▸ hdy_lt, ?_⟩
    exact (hstep_equiv hx hdiv hsyr_eq.symm h3x hdy_lt).mpr hle

/-- **Pillar 4.2 (`syrDiff_eq_primitive_fourier_sum`):**
Exact ternary primitive-frequency decomposition of `ρ_{n+1}(x) - ρ_n(x)`:
all non-primitive frequencies `3 ∣ u.val` cancel identically by the ternary martingale relation,
leaving strictly primitive frequencies `¬ 3 ∣ u.val`, each bounded by `O_A((n + 1)^{-A})`! -/
theorem syrDiff_eq_primitive_fourier_sum (n x : ℕ) :
    ((syrDensity (n + 1) x - syrDensity n x : ℝ) : ℂ) =
      ∑ u ∈ Finset.univ.filter (fun u : ZMod (3 ^ (n + 1)) => ¬ 3 ∣ u.val),
        syrDensityFourier (n + 1) u * Collatz.Theory.eMod (3 ^ (n + 1)) (u * (x : ZMod (3 ^ (n + 1)))) := by
  -- Step 1: Full Fourier inversion of `syrDensity k x` for every `k : ℕ`:
  have hinv : ∀ k : ℕ, ((syrDensity k x : ℝ) : ℂ) =
      ∑ u : ZMod (3 ^ k), syrDensityFourier k u * Collatz.Theory.eMod (3 ^ k) (u * (x : ZMod (3 ^ k))) := by
    intro k
    have : NeZero (3 ^ k) := ⟨by positivity⟩
    have h1 := Collatz.Theory.fourier_inversion (3 ^ k)
      (fun z => (Collatz.Theory.syrLaw k z : ℂ)) (x : ZMod (3 ^ k))
    have hmul : ((3 ^ k : ℕ) : ℂ) * (Collatz.Theory.syrLaw k (x : ZMod (3 ^ k)) : ℂ) =
        ∑ ξ : ZMod (3 ^ k),
          Collatz.Theory.fourierCoeff (3 ^ k) (fun z => (Collatz.Theory.syrLaw k z : ℂ)) ξ *
            Collatz.Theory.eMod (3 ^ k) (-(ξ * (x : ZMod (3 ^ k)))) := by
      have hne : ((3 ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      calc ((3 ^ k : ℕ) : ℂ) * (Collatz.Theory.syrLaw k (x : ZMod (3 ^ k)) : ℂ)
          = ((3 ^ k : ℕ) : ℂ) * (((3 ^ k : ℕ) : ℂ)⁻¹ *
              ∑ ξ : ZMod (3 ^ k),
                Collatz.Theory.fourierCoeff (3 ^ k) (fun z => (Collatz.Theory.syrLaw k z : ℂ)) ξ *
                  Collatz.Theory.eMod (3 ^ k) (-(ξ * (x : ZMod (3 ^ k))))) := by rw [← h1]
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hlhs : ((syrDensity k x : ℝ) : ℂ) =
        ((3 ^ k : ℕ) : ℂ) * (Collatz.Theory.syrLaw k (x : ZMod (3 ^ k)) : ℂ) := by
      unfold syrDensity syrDensityMod; push_cast; rfl
    rw [hlhs, hmul]
    refine Fintype.sum_equiv (Equiv.neg (ZMod (3 ^ k))) _ _ fun ξ => ?_
    unfold syrDensityFourier
    simp [Equiv.neg_apply, neg_mul]
  -- Step 2: Non-primitive (`3 ∣ u.val`) part of `syrDensity (n + 1) x` equals `syrDensity n x`!
  have hnonprim : (∑ u ∈ Finset.univ.filter (fun u : ZMod (3 ^ (n + 1)) => 3 ∣ u.val),
        syrDensityFourier (n + 1) u * Collatz.Theory.eMod (3 ^ (n + 1)) (u * (x : ZMod (3 ^ (n + 1))))) =
      ((syrDensity n x : ℝ) : ℂ) := by
    rw [hinv n]
    -- Bijection `v : ZMod (3^n) ↦ ((3 * v.val : ℕ) : ZMod (3^(n+1)))` onto `{u | 3 ∣ u.val}`!
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ']
    have : NeZero (3 ^ (n + 1)) := ⟨by positivity⟩
    have : NeZero (3 ^ n) := ⟨by positivity⟩
    symm
    refine Finset.sum_bij (fun (v : ZMod (3 ^ n)) _ => ((3 * v.val : ℕ) : ZMod (3 ^ (n + 1)))) ?_ ?_ ?_ ?_
    · intro v _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlt : 3 * v.val < 3 ^ (n + 1) := by rw [hpow]; exact Nat.mul_lt_mul_of_pos_left v.val_lt (by decide)
      rw [ZMod.val_natCast_of_lt hlt]
      exact dvd_mul_right 3 v.val
    · intro v₁ _ v₂ _ heq
      have hlt1 : 3 * v₁.val < 3 ^ (n + 1) := by rw [hpow]; exact Nat.mul_lt_mul_of_pos_left v₁.val_lt (by decide)
      have hlt2 : 3 * v₂.val < 3 ^ (n + 1) := by rw [hpow]; exact Nat.mul_lt_mul_of_pos_left v₂.val_lt (by decide)
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      have hv : v₁.val = v₂.val := by omega
      exact ZMod.val_injective (3 ^ n) hv
    · intro u hu
      rw [Finset.mem_filter] at hu
      rcases hu.2 with ⟨q, hq⟩
      have hqlt : q < 3 ^ n := by
        have := u.val_lt; rw [hq, hpow] at this; omega
      refine ⟨(q : ZMod (3 ^ n)), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hqlt, ← hq, ZMod.natCast_zmod_val]
    · intro v _
      -- Step 2a: `eMod (3^(n+1)) ((3 * v.val) * x) = eMod (3^n) (v * x)`!
      have he_eq : ∀ (a : ℕ),
          Collatz.Theory.eMod (3 ^ (n + 1)) (((3 * v.val : ℕ) : ZMod (3 ^ (n + 1))) * (a : ZMod (3 ^ (n + 1)))) =
          Collatz.Theory.eMod (3 ^ n) (v * (a : ZMod (3 ^ n))) := by
        intro a
        rw [Collatz.Theory.eMod_eq_exp, Collatz.Theory.eMod_eq_exp]
        have h1 : (((3 * v.val : ℕ) : ZMod (3 ^ (n + 1))) * (a : ZMod (3 ^ (n + 1)))).val =
            (3 * (v.val * a)) % (3 * 3 ^ n) := by
          rw [← Nat.cast_mul, ZMod.val_natCast, hpow, mul_assoc]
        have h2 : (v * (a : ZMod (3 ^ n))).val = (v.val * a) % 3 ^ n := by
          have : v * (a : ZMod (3 ^ n)) = ((v.val * a : ℕ) : ZMod (3 ^ n)) := by
            rw [Nat.cast_mul, ZMod.natCast_zmod_val]
          rw [this, ZMod.val_natCast]
        rw [h1, h2, Nat.mul_mod_mul_left, hpow]
        congr 1; push_cast
        have h3ne : (3 : ℂ) ≠ 0 := by norm_num
        field_simp [h3ne]
      -- Step 2b: `syrDensityFourier (n + 1) (3 * v.val) = syrDensityFourier n v`!
      have hf_eq : syrDensityFourier (n + 1) ((3 * v.val : ℕ) : ZMod (3 ^ (n + 1))) =
          syrDensityFourier n v := by
        by_cases hn0 : n = 0
        · subst hn0
          have hv0 : v = 0 := ZMod.val_injective (3 ^ 0) (by have := v.val_lt; rw [ZMod.val_zero]; omega)
          subst hv0
          unfold syrDensityFourier
          simp only [ZMod.val_zero, mul_zero, Nat.cast_zero, neg_zero, Collatz.Theory.fourierCoeff_zero]
          have hsum1 : ∑ z : ZMod (3 ^ (0 + 1)), (Collatz.Theory.syrLaw (0 + 1) z : ℂ) = 1 := by
            rw [← Complex.ofReal_sum, Collatz.Theory.syrLaw_sum_one]; norm_num
          have hsum0 : ∑ z : ZMod (3 ^ 0), (Collatz.Theory.syrLaw 0 z : ℂ) = 1 := by
            rw [← Complex.ofReal_sum, Collatz.Theory.syrLaw_sum_one]; norm_num
          rw [hsum1, hsum0]
        · have hn1 : 1 ≤ n := by omega
          -- Bridge directly to Wave 23B's `tao_fourier_projective_pow`!
          have hneg_eq : ∀ {k : ℕ} [NeZero (3 ^ k)] (w : ZMod (3 ^ k)),
              syrDensityFourier k w =
                Collatz.Theory.fourierCoeff (3 ^ k) (Collatz.Wave5.syrMass k) (((-w).val : ℕ) : ZMod (3 ^ k)) := by
            intro k _ w
            unfold syrDensityFourier
            rw [ZMod.natCast_zmod_val]
          rw [hneg_eq, hneg_eq,
            ← (taoMu_eq_syrLawQ_and_fourierMu_eq_fourierCoeff (n + 1)).2,
            ← (taoMu_eq_syrLawQ_and_fourierMu_eq_fourierCoeff n).2]
          have h3dvd : (-((3 * v.val : ℕ) : ZMod (3 ^ (n + 1)))).val = 3 * (-v).val := by
            by_cases hv0 : v = 0
            · subst hv0; simp
            · have hv_pos : 0 < v.val := Nat.pos_of_ne_zero (fun h => hv0 (by
                rw [← ZMod.natCast_zmod_val v, h]; simp))
              have hlt1 : 3 * v.val < 3 ^ (n + 1) := by rw [hpow]; exact Nat.mul_lt_mul_of_pos_left v.val_lt (by decide)
              have hval_neg1 : (-((3 * v.val : ℕ) : ZMod (3 ^ (n + 1)))).val = 3 ^ (n + 1) - 3 * v.val := by
                rw [ZMod.neg_val', ZMod.val_natCast_of_lt hlt1, Nat.mod_eq_of_lt (by omega)]
              have hval_neg2 : (-v).val = 3 ^ n - v.val := by
                rw [ZMod.neg_val', Nat.mod_eq_of_lt (by have := v.val_lt; omega)]
              rw [hval_neg1, hval_neg2, hpow, Nat.mul_sub_left_distrib]
          rw [h3dvd]
          have hproj := tao_fourier_projective_pow (m := n + 1) (r := 1) (by omega) (-v).val
          simpa using hproj
      rw [he_eq x, hf_eq]
  -- Step 3: Split `Finset.univ` into `3 ∣ u.val` and `¬ 3 ∣ u.val`!
  have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ZMod (3 ^ (n + 1)))))
    (p := fun u : ZMod (3 ^ (n + 1)) => 3 ∣ u.val)
    (f := fun u => syrDensityFourier (n + 1) u * Collatz.Theory.eMod (3 ^ (n + 1)) (u * (x : ZMod (3 ^ (n + 1)))))
  rw [hnonprim, ← hinv (n + 1)] at hpart
  push_cast
  linear_combination -hpart

/-- Every odd divergent orbit crosses `C_v` at a UNIQUE step `k` iff `v ≤ remainingPhase z`! -/
private lemma crossingCut_unique_hit_45a {v : ℝ} (hv : 0 < v) {z : ℕ}
    (hz : z % 2 = 1) (hdiv : IsDivergentOrbit z) :
    (v ≤ remainingPhase z → ∃! k : ℕ, syrOdd z k ∈ crossingCut v) ∧
    (remainingPhase z < v → ∀ k : ℕ, syrOdd z k ∉ crossingCut v) := by
  have hdec : ∀ k : ℕ, remainingPhase (syrOdd z (k + 1)) < remainingPhase (syrOdd z k) := by
    intro k
    have hk_odd := syrOdd_odd_45a hz k
    have hk_div := (isDivergentOrbit_syrOdd_iff_45a hz k).mpr hdiv
    have hstep := (remainingPhase_series_and_edge_integral hk_odd hk_div).2.2.1
    rw [syrOdd_succ_45a]
    have hpos : 0 < Real.log (1 + 1 / (3 * (syrOdd z k : ℝ))) := by
      have hk_pos : (0 : ℝ) < (syrOdd z k : ℝ) := by exact_mod_cast (show 0 < syrOdd z k by omega)
      exact Real.log_pos (by linarith [show (0 : ℝ) < 1 / (3 * (syrOdd z k : ℝ)) by positivity])
    linarith
  have hanti : StrictAnti (fun k : ℕ => remainingPhase (syrOdd z k)) :=
    strictAnti_nat_of_succ_lt hdec
  have htend0 : Tendsto (fun k : ℕ => remainingPhase (syrOdd z k)) atTop (nhds 0) := by
    have h1 := rDiscInf_tendsto_one_of_divergent hz hdiv
    have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
    have hneg := hlog.neg
    rw [Real.log_one, neg_zero] at hneg
    refine hneg.congr fun k => ?_
    have hk_odd := syrOdd_odd_45a hz k
    have hk_div := (isDivergentOrbit_syrOdd_iff_45a hz k).mpr hdiv
    simp [Function.comp_apply, remainingPhase, hk_odd, hk_div]
  constructor
  · intro hv_le
    -- Find first `m` with `remainingPhase (syrOdd z m) < v`; since `v ≤ d(z)`, `m ≥ 1`, so `k = m - 1` works!
    have hex : ∃ m : ℕ, remainingPhase (syrOdd z m) < v := by
      have hev := (tendsto_order.mp htend0).2 v hv
      rcases eventually_atTop.mp hev with ⟨M, hM⟩
      exact ⟨M, hM M le_rfl⟩
    let m := Nat.find hex
    have hm_lt : remainingPhase (syrOdd z m) < v := Nat.find_spec hex
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_lt
      change remainingPhase z < v at hm_lt
      linarith
    let k₀ := m - 1
    have hk₀_succ : k₀ + 1 = m := by omega
    have hk₀_ge : v ≤ remainingPhase (syrOdd z k₀) := by
      by_contra hlt
      push Not at hlt
      exact Nat.find_min hex (by omega : k₀ < m) hlt
    refine ⟨k₀, ?_, ?_⟩
    · refine ⟨Nat.odd_iff.mpr (syrOdd_odd_45a hz k₀), (isDivergentOrbit_syrOdd_iff_45a hz k₀).mpr hdiv, ?_, hk₀_ge⟩
      rw [← syrOdd_succ_45a, hk₀_succ]; exact hm_lt
    · intro k hk
      rcases lt_trichotomy k k₀ with hlt | rfl | hgt
      · have h1 : k + 1 ≤ k₀ := by omega
        have h2 : remainingPhase (syrOdd z k₀) ≤ remainingPhase (syrOdd z (k + 1)) :=
          hanti.antitone h1
        have h3 : remainingPhase (syrOdd z (k + 1)) < v := by rw [syrOdd_succ_45a]; exact hk.2.2.1
        linarith
      · rfl
      · have h1 : m ≤ k := by omega
        have h2 : remainingPhase (syrOdd z k) ≤ remainingPhase (syrOdd z m) := hanti.antitone h1
        have h3 : v ≤ remainingPhase (syrOdd z k) := hk.2.2.2
        linarith
  · intro hlt k hk
    have h1 : remainingPhase (syrOdd z k) ≤ remainingPhase z := hanti.antitone (Nat.zero_le k)
    linarith [hk.2.2.2]

private lemma syrOdd_le_two_pow_mul_45a {z : ℕ} (hz : z % 2 = 1) (k : ℕ) :
    syrOdd z k ≤ 2 ^ k * z := by
  induction k with
  | zero => simp only [pow_zero, one_mul]; exact le_rfl
  | succ k ih =>
    rw [syrOdd_succ_45a]
    have hk_odd := syrOdd_odd_45a hz k
    have hstep : syr (syrOdd z k) ≤ 2 * syrOdd z k := by
      have hsp := (syr_spec_45a (syrOdd z k)).1
      have hv := syrVal_pos_45a hk_odd
      have h2 : 2 ≤ 2 ^ syrVal (syrOdd z k) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ syrVal (syrOdd z k) := Nat.pow_le_pow_right (by decide) hv
      have : 2 * syr (syrOdd z k) ≤ 3 * syrOdd z k + 1 := by nlinarith
      omega
    rw [pow_succ']
    nlinarith

private lemma crossingCut_part1_45a (ℓ : ℤ) {v : ℝ} (hv : 0 < v) :
    crossingTransform ℓ v =
      ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
        if z % 2 = 1 ∧ IsDivergentOrbit z ∧ v ≤ remainingPhase z then
          (omegaPhase ℓ) ^ (m + 1) * ((locSource m z * rDiscInf z : ℝ) : ℂ) *
            dyadicPhase ℓ (bernsteinHeight z)
        else 0 := by
    -- Define the triple-indexed summand `G (m, z, k)` supported on `z < 3^(m+1)`, `z odd`, `U^k z ∈ C_v`!
    let G : ℕ × ℕ × ℕ → ℂ := fun p =>
      let m := p.1; let z := p.2.1; let k := p.2.2
      if z < 3 ^ (m + 1) ∧ z % 2 = 1 ∧ syrOdd z k ∈ crossingCut v then
        (omegaPhase ℓ) ^ (m + 1 + k) *
          ((locSource m z * rDiscProd z k * rDiscInf (syrOdd z k) : ℝ) : ℂ) *
          dyadicPhase ℓ (bernsteinHeight (syrOdd z k))
      else 0
    -- Simplify `G(m, z, k)` using `rDiscProd z k * R_∞(U^k z) = R_∞(z)` and `ω_ℓ^k Q(U^k z)^{i τ_ℓ} = Q(z)^{i τ_ℓ}`!
    have hG_simp : ∀ (m z k : ℕ),
        G (m, z, k) =
          if z < 3 ^ (m + 1) ∧ z % 2 = 1 ∧ syrOdd z k ∈ crossingCut v then
            (omegaPhase ℓ) ^ (m + 1) * ((locSource m z * rDiscInf z : ℝ) : ℂ) *
              dyadicPhase ℓ (bernsteinHeight z)
          else 0 := by
      intro m z k
      dsimp only [G]
      split_ifs with h
      · have hz_div : IsDivergentOrbit z :=
          (isDivergentOrbit_syrOdd_iff_45a h.2.1 k).mp h.2.2.2.1
        have hr_eq : rDiscProd z k * rDiscInf (syrOdd z k) = rDiscInf z :=
          (rDiscInf_eq_rDiscProd_mul z k).symm
        have hph_eq := dyadicPhase_bernsteinHeight_iter_45a ℓ h.2.1 hz_div k
        have hr_mul : locSource m z * rDiscProd z k * rDiscInf (syrOdd z k) = locSource m z * rDiscInf z := by
          rw [mul_assoc, hr_eq]
        rw [hr_mul, pow_add]
        linear_combination (omegaPhase ℓ) ^ (m + 1) * ((locSource m z * rDiscInf z : ℝ) : ℂ) * hph_eq
      · rfl
    -- Step 1a: For each fixed `(m, z)`, `∑'_k ‖G(m, z, k)‖ ≤ 1_{z < 3^(m+1)} |locSource m z|` and
    -- `∑'_k G(m, z, k) = 1_{z < 3^(m+1), z odd div, d(z) ≥ v} ω_ℓ^{m+1} D_m(z) R_∞(z) Q(z)^{i τ_ℓ}`!
    have hk_has : ∀ m z : ℕ,
        HasSum (fun k : ℕ => G (m, z, k))
          (if z < 3 ^ (m + 1) ∧ z % 2 = 1 ∧ IsDivergentOrbit z ∧ v ≤ remainingPhase z then
            (omegaPhase ℓ) ^ (m + 1) * ((locSource m z * rDiscInf z : ℝ) : ℂ) *
              dyadicPhase ℓ (bernsteinHeight z)
          else 0) ∧
        HasSum (fun k : ℕ => ‖G (m, z, k)‖)
          (if z < 3 ^ (m + 1) ∧ z % 2 = 1 ∧ IsDivergentOrbit z ∧ v ≤ remainingPhase z then
            |locSource m z * rDiscInf z|
          else 0) := by
      intro m z
      by_cases hcond : z < 3 ^ (m + 1) ∧ z % 2 = 1 ∧ IsDivergentOrbit z ∧ v ≤ remainingPhase z
      · obtain ⟨k₀, hk₀_mem, hk₀_uniq⟩ := (crossingCut_unique_hit_45a hv hcond.2.1 hcond.2.2.1).1 hcond.2.2.2
        have hterm : ∀ k : ℕ, G (m, z, k) =
            if k = k₀ then
              (omegaPhase ℓ) ^ (m + 1) * ((locSource m z * rDiscInf z : ℝ) : ℂ) *
                dyadicPhase ℓ (bernsteinHeight z)
            else 0 := by
          intro k
          rw [hG_simp]
          by_cases hk : k = k₀
          · subst hk; simp [hcond.1, hcond.2.1, hk₀_mem]
          · have hnot : syrOdd z k ∉ crossingCut v := fun hm => hk (hk₀_uniq k hm)
            simp [hk, hnot]
        have hnorm : ∀ k : ℕ, ‖G (m, z, k)‖ =
            if k = k₀ then |locSource m z * rDiscInf z| else 0 := by
          intro k
          rw [hterm k]
          split_ifs
          · rw [norm_mul, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul,
              dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
          · simp
        simp only [hcond, and_self, ↓reduceIte]
        exact ⟨(hasSum_ite_eq k₀ _).congr_fun fun k => hterm k,
               (hasSum_ite_eq k₀ _).congr_fun fun k => hnorm k⟩
      · have hzero : ∀ k : ℕ, G (m, z, k) = 0 := by
          intro k
          rw [hG_simp]
          split_ifs with h
          · exfalso
            have hz_div : IsDivergentOrbit z := (isDivergentOrbit_syrOdd_iff_45a h.2.1 k).mp h.2.2.2.1
            have hv_le : v ≤ remainingPhase z := by
              by_contra hlt
              push Not at hlt
              exact (crossingCut_unique_hit_45a hv h.2.1 hz_div).2 hlt k h.2.2
            exact hcond ⟨h.1, h.2.1, hz_div, hv_le⟩
          · rfl
        simp only [hcond, ↓reduceIte]
        exact ⟨hasSum_zero.congr_fun fun k => hzero k,
               hasSum_zero.congr_fun fun k => by rw [hzero k, norm_zero]⟩
    -- Step 1b: Absolute summability of `G` on `ℕ × ℕ × ℕ` directly from `source_l1_summable`!
    have hG_abs_summ : Summable (fun p : ℕ × ℕ × ℕ => ‖G p‖) := by
      have hinner : ∀ m : ℕ, Summable (fun q : ℕ × ℕ => ‖G (m, q.1, q.2)‖) ∧
          (∑' q : ℕ × ℕ, ‖G (m, q.1, q.2)‖) ≤ ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| := by
        intro m
        have hz_summ : Summable (fun z : ℕ => ∑' k : ℕ, ‖G (m, z, k)‖) := by
          refine summable_of_ne_finset_zero (s := Finset.range (3 ^ (m + 1))) fun z hz => ?_
          rw [Finset.mem_range] at hz
          rw [(hk_has m z).2.tsum_eq]
          simp [hz]
        have hq : Summable (fun q : ℕ × ℕ => ‖G (m, q.1, q.2)‖) :=
          (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun z => (hk_has m z).2.summable, hz_summ⟩
        refine ⟨hq, ?_⟩
        rw [hq.tsum_prod' (fun z => (hk_has m z).2.summable), tsum_eq_sum (s := Finset.range (3 ^ (m + 1))) fun z hz => by
          rw [Finset.mem_range] at hz; rw [(hk_has m z).2.tsum_eq]; simp [hz]]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [(hk_has m z).2.tsum_eq]
        split_ifs
        · rw [abs_mul, abs_of_nonneg (rDiscInf_nonneg z)]
          exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
        · exact abs_nonneg _
      exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun m => (hinner m).1,
         source_l1_summable.of_nonneg_of_le (fun m => tsum_nonneg fun _ => norm_nonneg _) fun m => (hinner m).2⟩
    have hG_summ : Summable G := Summable.of_norm hG_abs_summ
    -- Step 1c: Evaluate `∑'_p G p` by summing `k` first → exact RHS!
    have hsum_rhs : (∑' p : ℕ × ℕ × ℕ, G p) =
        ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          if z % 2 = 1 ∧ IsDivergentOrbit z ∧ v ≤ remainingPhase z then
            (omegaPhase ℓ) ^ (m + 1) * ((locSource m z * rDiscInf z : ℝ) : ℂ) *
              dyadicPhase ℓ (bernsteinHeight z)
          else 0 := by
      have hqm_all : ∀ m : ℕ, Summable (fun q : ℕ × ℕ => G (m, q.1, q.2)) := fun m =>
        Summable.of_norm ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hG_abs_summ |>.1 m)
      rw [hG_summ.tsum_prod' hqm_all]
      refine tsum_congr fun m => ?_
      rw [(hqm_all m).tsum_prod' (fun z => (hk_has m z).1.summable),
        tsum_eq_sum (s := Finset.range (3 ^ (m + 1))) fun z hz => by
          rw [Finset.mem_range] at hz; rw [(hk_has m z).1.tsum_eq]; simp [hz]]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [(hk_has m z).1.tsum_eq]
      simp [Finset.mem_range.mp hz]
    -- Step 1d: Evaluate `∑'_p G p` by grouping along `x = syrOdd z k` and `n = m + 1 + k` → exact `crossingTransform ℓ v`!
    -- For each `x ∈ crossingCut v` and `n > log₃ x` (`x < 3^n`), the fiber `{(m, z, k) | m + 1 + k = n ∧ syrOdd z k = x}`
    -- sums to `((rDiscInf x / x) * Q(x)^{i τ_ℓ}) * ω_ℓ^n * (ρ_{n+1}(x) - ρ_n(x))`!
    let fib : ℕ × ℕ × ℕ → ℕ × ℕ := fun p => (syrOdd p.2.1 p.2.2, p.1 + 1 + p.2.2)
    have hfib_sum : ∀ (x n : ℕ),
        HasSum (fun p : ℕ × ℕ × ℕ => if fib p = (x, n) then G p else 0)
          (if x ∈ crossingCut v ∧ x < 3 ^ n then
            (((rDiscInf x / (x : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight x)) *
              ((omegaPhase ℓ) ^ n * ((syrDensity (n + 1) x - syrDensity n x : ℝ) : ℂ))
          else 0) := by
      intro x n
      -- Notice `G p = 0` unless `m < n`, `k = n - 1 - m`, and `z < 3^(m+1)` — a FINITE set!
      let S_fin : Finset (ℕ × ℕ × ℕ) :=
        ((Finset.range n).sigma (fun m => Finset.range (3 ^ (m + 1)))).image
          (fun q => (q.1, q.2, n - 1 - q.1))
      have houtside : ∀ p : ℕ × ℕ × ℕ, p ∉ S_fin → (if fib p = (x, n) then G p else 0) = 0 := by
        intro p hp
        split_ifs with hfib
        · dsimp only [G]
          split_ifs with hg
          · exfalso; apply hp
            have hn_eq : p.1 + 1 + p.2.2 = n := congrArg Prod.snd hfib
            rw [Finset.mem_image]
            refine ⟨⟨p.1, p.2.1⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨by omega, hg.1⟩
            · ext
              · rfl
              · rfl
              · dsimp; omega
          · rfl
        · rfl
      have hsum_fin : (∑ p ∈ S_fin, if fib p = (x, n) then G p else 0) =
          if x ∈ crossingCut v ∧ x < 3 ^ n then
            (((rDiscInf x / (x : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight x)) *
              ((omegaPhase ℓ) ^ n * ((syrDensity (n + 1) x - syrDensity n x : ℝ) : ℂ))
          else 0 := by
        -- Compute the finite sum over `S_fin`!
        have hinj : Set.InjOn (fun q : Sigma (fun _ : ℕ => ℕ) => (q.1, q.2, n - 1 - q.1))
            ↑((Finset.range n).sigma (fun m => Finset.range (3 ^ (m + 1)))) := by
          intro q₁ _ q₂ _ heq
          have h1 : q₁.1 = q₂.1 := congrArg Prod.fst heq
          have h2 : q₁.2 = q₂.2 := congrArg (fun p => p.2.1) heq
          exact Sigma.ext h1 (heq_of_eq h2)
        rw [Finset.sum_image hinj, Finset.sum_sigma]
        by_cases hcond : x ∈ crossingCut v ∧ x < 3 ^ n
        · simp only [hcond, and_self, ↓reduceIte]
          have hx_odd : x % 2 = 1 := Nat.odd_iff.mp hcond.1.1
          -- By Wave 34A's `syrRecipDiff_decomp`, since `x < 3^n` (`extCut n x = 0`):
          -- `(ρ_{n+1}(x) - ρ_n(x)) / x = ∑_{m < n} (A^{n - 1 - m} D_m)(x)`!
          have hdecomp := syrRecipDiff_decomp n x
          have hext0 : extCut n x = 0 := by
            unfold extCut; simp [show ¬ 3 ^ n ≤ x by omega]
          rw [hext0, zero_add] at hdecomp
          have hrecip : syrRecipDiff n x = (syrDensity (n + 1) x - syrDensity n x) / (x : ℝ) := by
            unfold syrRecipDiff syrDiff; simp [hx_odd]
          rw [hrecip] at hdecomp
          have hpush_eq : ∀ m ∈ Finset.range n,
              discPushIter (n - 1 - m) (locSource m) x =
              ∑ z ∈ Finset.range (3 ^ (m + 1)),
                if z % 2 = 1 ∧ syrOdd z (n - 1 - m) = x then rDiscProd z (n - 1 - m) * locSource m z else 0 := by
            intro m _
            exact discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz) (fun z hz => locSource_eq_zero_of_even hz) (n - 1 - m) x
          have hreal_eq : (syrDensity (n + 1) x - syrDensity n x) / (x : ℝ) =
              ∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
                if z % 2 = 1 ∧ syrOdd z (n - 1 - m) = x then locSource m z * rDiscProd z (n - 1 - m) else 0 := by
            rw [hdecomp]
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [hpush_eq m hm]
            refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
          have hrew_rhs : (((rDiscInf x / (x : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight x)) *
                ((omegaPhase ℓ) ^ n * ((syrDensity (n + 1) x - syrDensity n x : ℝ) : ℂ)) =
              ((omegaPhase ℓ) ^ n * ((rDiscInf x : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight x)) *
                ((((syrDensity (n + 1) x - syrDensity n x) / (x : ℝ) : ℝ) : ℂ)) := by
            push_cast; ring
          rw [hrew_rhs, hreal_eq, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_range] at hm
          rw [Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z hz => ?_
          rw [Finset.mem_range] at hz
          have hmn : m + 1 + (n - 1 - m) = n := by omega
          by_cases hzok : z % 2 = 1 ∧ syrOdd z (n - 1 - m) = x
          · have hfib_eq : fib (m, z, n - 1 - m) = (x, n) := by
              dsimp only [fib]; ext <;> [exact hzok.2; exact hmn]
            simp only [hfib_eq, hzok, and_self, ↓reduceIte, G, hz, hcond.1, hmn]
            push_cast; ring
          · have hfib_ne : ¬ (fib (m, z, n - 1 - m) = (x, n) ∧ z % 2 = 1) := by
              rintro ⟨hf, hzo⟩
              exact hzok ⟨hzo, congrArg Prod.fst hf⟩
            simp only [hzok, ↓reduceIte, Complex.ofReal_zero, mul_zero]
            dsimp only [G]
            split_ifs with h1 h2
            · exfalso; exact hfib_ne ⟨h1, h2.2.1⟩
            · rfl
            · rfl
        · simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun z hz => ?_
          rw [Finset.mem_range] at hm hz
          dsimp only [G]
          split_ifs with hfib hg
          · exfalso
            have hx_eq : syrOdd z (n - 1 - m) = x := congrArg Prod.fst hfib
            have hmem_cut : x ∈ crossingCut v := hx_eq ▸ hg.2.2
            have hx_lt : x < 3 ^ n := by
              have hle := syrOdd_le_two_pow_mul_45a hg.2.1 (n - 1 - m)
              have h23 : 2 ^ (n - 1 - m) ≤ 3 ^ (n - 1 - m) := Nat.pow_le_pow_left (by decide) _
              have hpow_eq : 3 ^ (n - 1 - m) * 3 ^ (m + 1) = 3 ^ n := by
                rw [← pow_add, show n - 1 - m + (m + 1) = n by omega]
              have h1 : 2 ^ (n - 1 - m) * z < 2 ^ (n - 1 - m) * 3 ^ (m + 1) :=
                Nat.mul_lt_mul_of_pos_left hz (by positivity)
              have h2 : 2 ^ (n - 1 - m) * 3 ^ (m + 1) ≤ 3 ^ (n - 1 - m) * 3 ^ (m + 1) :=
                Nat.mul_le_mul_right _ h23
              omega
            exact hcond ⟨hmem_cut, hx_lt⟩
          · rfl
          · rfl
      rw [← hsum_fin]
      exact hasSum_sum_of_ne_finset_zero houtside
    -- Now group `∑'_p G p` by `q = fib p = (x, n)` via pure `tsum_prod'` (zero `Subtype` overhead)!
    have hsum_lhs : (∑' p : ℕ × ℕ × ℕ, G p) = crossingTransform ℓ v := by
      let H : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → ℂ := fun r => if fib r.2 = r.1 then G r.2 else 0
      have hH_col : ∀ p : ℕ × ℕ × ℕ, HasSum (fun q : ℕ × ℕ => H (q, p)) (G p) ∧
          HasSum (fun q : ℕ × ℕ => ‖H (q, p)‖) ‖G p‖ := fun p => by
        refine ⟨(hasSum_ite_eq (fib p) (G p)).congr_fun fun q => by dsimp [H]; by_cases h : q = fib p <;> simp [h, eq_comm],
                (hasSum_ite_eq (fib p) ‖G p‖).congr_fun fun q => by dsimp [H]; by_cases h : q = fib p <;> simp [h, eq_comm]⟩
      have hH_swap_abs : Summable (fun r : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => ‖H (r.2, r.1)‖) :=
        (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
          ⟨fun p => (hH_col p).2.summable, hG_abs_summ.congr fun p => ((hH_col p).2.tsum_eq).symm⟩
      have hH_abs : Summable (fun r : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => ‖H r‖) :=
        ((Equiv.prodComm (ℕ × ℕ × ℕ) (ℕ × ℕ)).summable_iff (f := fun r => ‖H r‖)).mp hH_swap_abs
      have hH_summ : Summable H := Summable.of_norm hH_abs
      have hH_swap : Summable (fun r : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => H (r.2, r.1)) := Summable.of_norm hH_swap_abs
      have hrow_abs : Summable (fun q : ℕ × ℕ => ∑' p : ℕ × ℕ × ℕ, ‖H (q, p)‖) :=
        ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hH_abs).2
      have hq_summ : Summable (fun q : ℕ × ℕ =>
          if q.1 ∈ crossingCut v ∧ q.1 < 3 ^ q.2 then
            (((rDiscInf q.1 / (q.1 : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight q.1)) *
              ((omegaPhase ℓ) ^ q.2 * ((syrDensity (q.2 + 1) q.1 - syrDensity q.2 q.1 : ℝ) : ℂ))
          else 0) := by
        refine Summable.of_norm (hrow_abs.of_nonneg_of_le (fun _ => norm_nonneg _) fun q => ?_)
        rw [← (hfib_sum q.1 q.2).tsum_eq]
        exact norm_tsum_le_tsum_norm (((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hH_abs).1 q)
      have hsum_H_eq : (∑' p : ℕ × ℕ × ℕ, G p) =
          ∑' q : ℕ × ℕ,
            if q.1 ∈ crossingCut v ∧ q.1 < 3 ^ q.2 then
              (((rDiscInf q.1 / (q.1 : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (bernsteinHeight q.1)) *
                ((omegaPhase ℓ) ^ q.2 * ((syrDensity (q.2 + 1) q.1 - syrDensity q.2 q.1 : ℝ) : ℂ))
            else 0 := by
        calc (∑' p : ℕ × ℕ × ℕ, G p)
            = ∑' p : ℕ × ℕ × ℕ, ∑' q : ℕ × ℕ, H (q, p) := tsum_congr fun p => ((hH_col p).1.tsum_eq).symm
          _ = ∑' r : (ℕ × ℕ × ℕ) × (ℕ × ℕ), H (r.2, r.1) := (hH_swap.tsum_prod' (fun p => (hH_col p).1.summable)).symm
          _ = ∑' r : (ℕ × ℕ) × (ℕ × ℕ × ℕ), H r := (Equiv.prodComm (ℕ × ℕ × ℕ) (ℕ × ℕ)).tsum_eq H
          _ = ∑' q : ℕ × ℕ, ∑' p : ℕ × ℕ × ℕ, H (q, p) := hH_summ.tsum_prod' (fun q => (hfib_sum q.1 q.2).summable)
          _ = _ := tsum_congr fun q => (hfib_sum q.1 q.2).tsum_eq
      rw [hsum_H_eq, hq_summ.tsum_prod' (fun x => hq_summ.comp_injective (Prod.mk_right_injective x))]
      unfold crossingTransform
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ crossingCut v
      · simp only [hx, true_and, ↓reduceIte]
        rw [← tsum_mul_left]
        refine tsum_congr fun n => by split_ifs <;> simp
      · simp [hx]
    rw [← hsum_lhs, hsum_rhs]

private lemma crossingCut_part2_45a {v : ℝ} (_ : 0 < v) :
    crossingTransform 0 v =
      ∑' x : ℕ,
        if x ∈ crossingCut v then
          (((rDiscInf x / (x : ℝ)) * (syrLimit x - syrDensity (Nat.log 3 x + 1) x) : ℝ) : ℂ)
        else 0 := by
    unfold crossingTransform
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ crossingCut v
    · simp only [hx, ↓reduceIte, dyadicPhase_zero, omegaPhase_zero, one_pow, mul_one, one_mul]
      have hx_odd : x % 2 = 1 := Nat.odd_iff.mp hx.1
      have hx_pos : 0 < x := by omega
      let N₀ := Nat.log 3 x + 1
      have hiff_log : ∀ n : ℕ, x < 3 ^ n ↔ N₀ ≤ n := by
        intro n
        constructor
        · intro hlt
          have h1 : Nat.log 3 x < n := (Nat.log_lt_of_lt_pow hx_pos.ne' hlt)
          dsimp [N₀]; omega
        · intro hge
          have h1 : x < 3 ^ (Nat.log 3 x + 1) := Nat.lt_pow_succ_log_self (by decide) x
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hge)
      have hsumm_diff : Summable (fun n : ℕ => syrDiff n x) :=
        Summable.of_abs (syracuse_density_pointwise_abs_summable hx_odd)
      have htail_eq : (∑' n : ℕ, if x < 3 ^ n then syrDiff n x else 0) =
          syrLimit x - syrDensity N₀ x := by
        have hsum_range : ∑ n ∈ Finset.range N₀, syrDiff n x = syrDensity N₀ x - syrDensity 0 x := by
          unfold syrDiff
          exact Finset.sum_range_sub (fun n => syrDensity n x) N₀
        have hsplit := hsumm_diff.sum_add_tsum_nat_add N₀
        have hts_eq : (∑' n : ℕ, if x < 3 ^ n then syrDiff n x else 0) = ∑' k : ℕ, syrDiff (k + N₀) x := by
          have hhs : Summable (fun n : ℕ => if x < 3 ^ n then syrDiff n x else 0) := by
            refine Summable.of_abs ((syracuse_density_pointwise_abs_summable hx_odd).of_nonneg_of_le
              (fun _ => abs_nonneg _) fun n => by split_ifs <;> [exact le_rfl; simp])
          have hfin0 : ∑ n ∈ Finset.range N₀, (if x < 3 ^ n then syrDiff n x else 0) = 0 :=
            Finset.sum_eq_zero fun n hn => by
              rw [Finset.mem_range] at hn; simp [(hiff_log n).not.mpr (by omega)]
          rw [← hhs.sum_add_tsum_nat_add N₀, hfin0, zero_add]
          refine tsum_congr fun k => by simp [(hiff_log (k + N₀)).mpr (by omega)]
        rw [hts_eq]
        unfold syrLimit
        linarith
      have hrew_C : (∑' n : ℕ, if x < 3 ^ n then ((syrDensity (n + 1) x - syrDensity n x : ℝ) : ℂ) else 0) =
          ((∑' n : ℕ, if x < 3 ^ n then syrDiff n x else 0 : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun n => by unfold syrDiff; split_ifs <;> simp
      rw [hrew_C, htail_eq, ← Complex.ofReal_mul]
    · simp [hx]

private lemma crossingCut_part3_45a (ε : ℝ) (hε : 0 < ε) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ v : ℝ, 0 < v → v ≤ v₀ → ∀ ℓ : ℤ,
      ‖crossingTransform ℓ v - atomicFourierCoeff ℓ‖ < ε ∧
      ‖twistedTotalDefectLim ℓ - (twistedCutoffConst ℓ - crossingTransform ℓ v)‖ < ε := by
    -- Choose `M₀` such that `∑'_{m ≥ M₀} ‖D_m‖₁ < ε`!
    have htail_zero : Tendsto (fun M₀ : ℕ => ∑' m : ℕ, if M₀ ≤ m then ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| else 0)
        atTop (nhds 0) := by
      have h1 : Tendsto (fun M₀ : ℕ =>
          (∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z|) -
          ∑ m ∈ Finset.range M₀, ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z|)
          atTop (nhds 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z|)).sub
          source_l1_summable.hasSum.tendsto_sum_nat
      refine h1.congr fun M₀ => ?_
      have hsp := source_l1_summable.sum_add_tsum_nat_add M₀
      have hhs : Summable (fun m : ℕ => if M₀ ≤ m then ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| else 0) :=
        source_l1_summable.of_nonneg_of_le (fun _ => by split_ifs <;> [exact Finset.sum_nonneg fun _ _ => abs_nonneg _; exact le_rfl])
          (fun _ => by split_ifs <;> [exact le_rfl; exact Finset.sum_nonneg fun _ _ => abs_nonneg _])
      have hfin0 : ∑ m ∈ Finset.range M₀, (if M₀ ≤ m then ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| else 0) = 0 :=
        Finset.sum_eq_zero fun m hm => by rw [Finset.mem_range] at hm; simp [show ¬ M₀ ≤ m by omega]
      have hshift : (∑' m : ℕ, if M₀ ≤ m then ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| else 0) =
          ∑' k : ℕ, ∑ z ∈ Finset.range (3 ^ ((k + M₀) + 1)), |locSource (k + M₀) z| := by
        rw [← hhs.sum_add_tsum_nat_add M₀, hfin0, zero_add]
        refine tsum_congr fun k => by simp
      linarith
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp htail_zero) ε hε
    have hM₀_lt : (∑' m : ℕ, if M₀ ≤ m then ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| else 0) < ε := by
      have h := hM₀ M₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by split_ifs <;> [exact Finset.sum_nonneg fun _ _ => abs_nonneg _; exact le_rfl])] at h
      exact h
    -- Choose `v₀ := 1 / (3 ^ (M₀ + 1) + 1) > 0`: for every `z < 3 ^ (m + 1)` with `m < M₀`, `d(z) ≥ 1 / (z + 1) ≥ v₀`!
    let v₀ : ℝ := 1 / ((3 ^ M₀ : ℕ) + 1 : ℝ)
    refine ⟨v₀, by positivity, fun v hv hvv₀ ℓ => ?_⟩
    have hdiff_le : ‖crossingTransform ℓ v - atomicFourierCoeff ℓ‖ < ε := by
      rw [crossingCut_part1_45a ℓ hv]
      -- Rewrite `atomicFourierCoeff ℓ` using `atomicPhase_cPhase_eq_45a`!
      have hatom_eq : atomicFourierCoeff ℓ =
          ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if z % 2 = 1 ∧ IsDivergentOrbit z then
              (omegaPhase ℓ) ^ (m + 1) * ((locSource m z * rDiscInf z : ℝ) : ℂ) *
                dyadicPhase ℓ (bernsteinHeight z)
            else 0 := by
        unfold atomicFourierCoeff
        refine tsum_congr fun m => Finset.sum_congr rfl fun z _ => ?_
        split_ifs with h
        · rw [atomicPhase_cPhase_eq_45a ℓ m]; ring
        · rfl
      rw [hatom_eq]
      have hs1 : Summable (fun m : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)),
          if z % 2 = 1 ∧ IsDivergentOrbit z ∧ v ≤ remainingPhase z then
            (omegaPhase ℓ) ^ (m + 1) * ((locSource m z * rDiscInf z : ℝ) : ℂ) *
              dyadicPhase ℓ (bernsteinHeight z)
          else 0) := by
        refine Summable.of_norm (source_l1_summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        split_ifs
        · rw [norm_mul, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul,
            dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (rDiscInf_nonneg z)]
          exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
        · simp
      have hs2 : Summable (fun m : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)),
          if z % 2 = 1 ∧ IsDivergentOrbit z then
            (omegaPhase ℓ) ^ (m + 1) * ((locSource m z * rDiscInf z : ℝ) : ℂ) *
              dyadicPhase ℓ (bernsteinHeight z)
          else 0) := by
        refine Summable.of_norm (source_l1_summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        split_ifs
        · rw [norm_mul, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul,
            dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (rDiscInf_nonneg z)]
          exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
        · simp
      rw [← hs1.tsum_sub hs2]
      have hterm_bd : ∀ m : ℕ,
          ‖(∑ z ∈ Finset.range (3 ^ (m + 1)),
              if z % 2 = 1 ∧ IsDivergentOrbit z ∧ v ≤ remainingPhase z then
                (omegaPhase ℓ) ^ (m + 1) * ((locSource m z * rDiscInf z : ℝ) : ℂ) *
                  dyadicPhase ℓ (bernsteinHeight z)
              else 0) -
           (∑ z ∈ Finset.range (3 ^ (m + 1)),
              if z % 2 = 1 ∧ IsDivergentOrbit z then
                (omegaPhase ℓ) ^ (m + 1) * ((locSource m z * rDiscInf z : ℝ) : ℂ) *
                  dyadicPhase ℓ (bernsteinHeight z)
              else 0)‖ ≤
          if M₀ ≤ m then ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| else 0 := by
        intro m
        rw [← Finset.sum_sub_distrib]
        by_cases hm : M₀ ≤ m
        · simp only [hm, ↓reduceIte]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
          by_cases h1 : z % 2 = 1 ∧ IsDivergentOrbit z
          · by_cases hvz : v ≤ remainingPhase z
            · simp [h1, hvz]
            · simp only [h1, hvz, and_false, and_true, ↓reduceIte, zero_sub, norm_neg,
                norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul, dyadicPhase_norm, mul_one,
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rDiscInf_nonneg z)]
              exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
          · have h1' : ¬ (z % 2 = 1 ∧ IsDivergentOrbit z ∧ v ≤ remainingPhase z) := fun h => h1 ⟨h.1, h.2.1⟩
            simp [h1, h1']
        · simp only [hm, ↓reduceIte]
          have h0 : ∑ z ∈ Finset.range (3 ^ (m + 1)),
              ((if z % 2 = 1 ∧ IsDivergentOrbit z ∧ v ≤ remainingPhase z then
                  (omegaPhase ℓ) ^ (m + 1) * ((locSource m z * rDiscInf z : ℝ) : ℂ) *
                    dyadicPhase ℓ (bernsteinHeight z)
                else 0) -
               (if z % 2 = 1 ∧ IsDivergentOrbit z then
                  (omegaPhase ℓ) ^ (m + 1) * ((locSource m z * rDiscInf z : ℝ) : ℂ) *
                    dyadicPhase ℓ (bernsteinHeight z)
                else 0)) = 0 := by
            refine Finset.sum_eq_zero fun z hz => ?_
            rw [Finset.mem_range] at hz
            by_cases h1 : z % 2 = 1 ∧ IsDivergentOrbit z
            · have hvz : v ≤ remainingPhase z := by
                have hlb := (remainingPhase_series_and_edge_integral h1.1 h1.2).2.2.2.1
                have hz_le : z ≤ 3 ^ M₀ := by
                  have hle : m + 1 ≤ M₀ := by omega
                  exact le_trans hz.le (Nat.pow_le_pow_right (by decide) hle)
                have hinv_le : v₀ ≤ 1 / ((z : ℝ) + 1) := by
                  dsimp [v₀]
                  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : z + 1 ≤ 3 ^ M₀ + 1))
                linarith
              simp [h1, hvz]
            · have h1' : ¬ (z % 2 = 1 ∧ IsDivergentOrbit z ∧ v ≤ remainingPhase z) := fun h => h1 ⟨h.1, h.2.1⟩
              simp [h1, h1']
          rw [h0, norm_zero]
      have hdom_summ : Summable (fun m : ℕ => if M₀ ≤ m then ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| else 0) :=
        source_l1_summable.of_nonneg_of_le (fun _ => by split_ifs <;> [exact Finset.sum_nonneg fun _ _ => abs_nonneg _; exact le_rfl])
          (fun _ => by split_ifs <;> [exact le_rfl; exact Finset.sum_nonneg fun _ _ => abs_nonneg _])
      have hnorm_summ : Summable (fun m : ℕ =>
          ‖(∑ z ∈ Finset.range (3 ^ (m + 1)),
              if z % 2 = 1 ∧ IsDivergentOrbit z ∧ v ≤ remainingPhase z then
                (omegaPhase ℓ) ^ (m + 1) * ((locSource m z * rDiscInf z : ℝ) : ℂ) *
                  dyadicPhase ℓ (bernsteinHeight z)
              else 0) -
           (∑ z ∈ Finset.range (3 ^ (m + 1)),
              if z % 2 = 1 ∧ IsDivergentOrbit z then
                (omegaPhase ℓ) ^ (m + 1) * ((locSource m z * rDiscInf z : ℝ) : ℂ) *
                  dyadicPhase ℓ (bernsteinHeight z)
              else 0)‖) :=
        hdom_summ.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd
      exact ((norm_tsum_le_tsum_norm hnorm_summ).trans (hnorm_summ.tsum_le_tsum hterm_bd hdom_summ)).trans_lt hM₀_lt
    refine ⟨hdiff_le, ?_⟩
    -- Exact Wave 40A conservation law `twistedCutoffConst ℓ = twistedTotalDefectLim ℓ + atomicFourierCoeff ℓ`!
    have hcons := (twisted_mellin_telescoping_and_conservation_law.2.1 ℓ).2
    have hrew : twistedTotalDefectLim ℓ - (twistedCutoffConst ℓ - crossingTransform ℓ v) =
        crossingTransform ℓ v - atomicFourierCoeff ℓ := by
      linear_combination -hcons
    rw [hrew]; exact hdiff_le

/-- **Pillar 4 Flagship (`crossingCut_exact_localized_source_identity_and_limit`):**
On the remaining-phase crossing cut `C_v = {x odd divergent : d(U x) < v ≤ d(x)}`:
1. **Exact localized-source crossing identity (`T_ℓ(v)`):** For every `ℓ : ℤ` and `v > 0`,
   `crossingTransform ℓ v = ∑'_{m : ℕ} ∑_{z < 3^{m+1}} 1_{z odd div, d(z) ≥ v} ω_ℓ^{m+1} D_m(z) R_∞(z) Q(z)^{i τ_ℓ}`;
2. **Exact `ℓ = 0` reduction:** For every `v > 0`,
   `crossingTransform 0 v = ∑'_{x ∈ C_v} (R_∞(x) / x) * (h(x) - ρ_{⌊log₃ x⌋ + 1}(x))`;
3. **Uniform `v ↓ 0` convergence across ALL `ℓ : ℤ`:**
   - `sup_{ℓ : ℤ} ‖crossingTransform ℓ v - atomicFourierCoeff ℓ‖ → 0` as `v ↓ 0`;
   - `sup_{ℓ : ℤ} ‖twistedTotalDefectLim ℓ - (twistedCutoffConst ℓ - crossingTransform ℓ v)‖ → 0` as `v ↓ 0`;
   - `Tendsto (fun v : ℝ => crossingTransform 0 v) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((∑'_B divFlux B : ℝ) : ℂ))`! -/
theorem crossingCut_exact_localized_source_identity_and_limit :
    (∀ (ℓ : ℤ) {v : ℝ}, 0 < v →
      crossingTransform ℓ v =
        ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          if z % 2 = 1 ∧ IsDivergentOrbit z ∧ v ≤ remainingPhase z then
            (omegaPhase ℓ) ^ (m + 1) * ((locSource m z * rDiscInf z : ℝ) : ℂ) *
              dyadicPhase ℓ (bernsteinHeight z)
          else 0) ∧
    (∀ {v : ℝ}, 0 < v →
      crossingTransform 0 v =
        ∑' x : ℕ,
          if x ∈ crossingCut v then
            (((rDiscInf x / (x : ℝ)) * (syrLimit x - syrDensity (Nat.log 3 x + 1) x) : ℝ) : ℂ)
          else 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ v : ℝ, 0 < v → v ≤ v₀ → ∀ ℓ : ℤ,
      ‖crossingTransform ℓ v - atomicFourierCoeff ℓ‖ < ε ∧
      ‖twistedTotalDefectLim ℓ - (twistedCutoffConst ℓ - crossingTransform ℓ v)‖ < ε) ∧
    Tendsto (fun v : ℝ => crossingTransform 0 v) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((∑' B : DivComp, divFlux B : ℝ) : ℂ))) := by
  refine ⟨fun ℓ {v} hv => crossingCut_part1_45a ℓ hv, fun {v} hv => crossingCut_part2_45a hv,
    fun ε hε => crossingCut_part3_45a ε hε, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨v₀, hv₀, hbd⟩ := crossingCut_part3_45a ε hε
  refine ⟨v₀, hv₀, fun v hv_pos hdist => ?_⟩
  have hv_gt : 0 < v := hv_pos
  have hv_le : v ≤ v₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hv_gt] at hdist; exact hdist.le
  rw [dist_eq_norm, ← twisted_mellin_telescoping_and_conservation_law.2.2.1.2.2]
  exact (hbd v hv_gt hv_le 0).1

end Pillar4CrossingCut

/-! ## Section 5: Master Wave 45A Package & Complete Axiom Audit -/

/-- **Wave 45A Master Package (`wave45a_master_package`):**
Bundles all 4 unconditional pillars of Wave 45A (ZERO custom axioms, ZERO `sorry`):
1. Explicit Mod-768 periodic escaping map (`mod768_periodic_escaping_map`);
2. Harmonic rigidity theorem forcing `d ≡ 1` (`harmonic_rigidity_forces_collatz`);
3. Sparse Test 28b spatial laws, summable variation, positive escaping flux `F_R^* > 0`, cutoff shift & Fejér energy floor (`sparse_test28b_spatial_laws_and_summable_variation` & `sparse_test28b_positive_flux_cutoff_and_fejer_energy`);
4. Surviving arithmetic door: inverse-lattice truncation, primitive Fourier decomposition, and exact localized-source crossing identity (`mem_crossingCut_iff_inverse_lattice`, `syrDiff_eq_primitive_fourier_sum`, `crossingCut_exact_localized_source_identity_and_limit`). -/
theorem wave45a_master_package :
    ((∀ x : ℕ, x % 2 = 1 → 1 ≤ mod768Defect x ∧ mod768Defect x ≤ 1939 ∧ mod768Defect x % 6 = 1 ∧ mod768Map x % 6 = 5) ∧
      (∀ n : ℕ, 1 ≤ n → (1 / ((2 * 3 ^ (n + 1) : ℕ) : ℝ)) *
        ∑ y ∈ Finset.range (2 * 3 ^ (n + 1)), |mod768Density (n + 1) y - mod768Density n y| = 1 / 3)) ∧
    (∀ {A B : ℕ}, 1 ≤ A → 1 ≤ B → ∀ (a d : ℕ → ℕ) (t : ℝ),
      (∀ x : ℕ, Odd x → 1 ≤ a x) →
      (∀ x : ℕ, Odd x → 1 ≤ d x) →
      (∀ x : ℕ, Odd x → d x % 6 = 1) →
      (∀ x : ℕ, Odd x → 2 ^ a x ∣ 3 * x + d x ∧ Odd ((3 * x + d x) / 2 ^ a x)) →
      (∀ x : ℕ, Odd x → a (x + 2 ^ A * 3 ^ B) = a x ∧ d (x + 2 ^ A * 3 ^ B) = d x) →
      ((∑ r ∈ (Finset.range (2 ^ A * 3 ^ B)).filter (fun r => r % 2 = 1), (a r : ℝ)) /
        ((2 ^ A * 3 ^ B / 2 : ℕ) : ℝ) = 2) →
      (∀ y : ℕ, periodicFirstDensity a d y = if y % 6 = 5 then t else if y % 6 = 1 then 3 - t else 0) →
      t = 2 → ∀ x : ℕ, Odd x → d x = 1) ∧
    ((∀ x : ℕ, x % 2 = 1 → 1 ≤ sparseDefect x ∧ sparseDefect x ≤ 47 ∧ sparseDefect x % 6 = 1) ∧
      (0 < syrLimit test28H / (test28RayQ * (3 * (test28H : ℝ) + 1)) ∧
        syrLimit test28H / (test28RayQ * (3 * (test28H : ℝ) + 1)) ≤ sparseRayFlux) ∧
      (0 < sparseRayFlux ^ 2 ∧ sparseRayFlux ^ 2 ≤ Filter.liminf sparseFejerEnergy atTop)) ∧
    ((∀ n x : ℕ, ((syrDensity (n + 1) x - syrDensity n x : ℝ) : ℂ) =
        ∑ u ∈ Finset.univ.filter (fun u : ZMod (3 ^ (n + 1)) => ¬ 3 ∣ u.val),
          syrDensityFourier (n + 1) u * Collatz.Theory.eMod (3 ^ (n + 1)) (u * (x : ZMod (3 ^ (n + 1))))) ∧
      Tendsto (fun v : ℝ => crossingTransform 0 v) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((∑' B : DivComp, divFlux B : ℝ) : ℂ)))) := by
  have hp1 := mod768_periodic_escaping_map
  have hp3a := sparse_test28b_spatial_laws_and_summable_variation
  have hp3b := sparse_test28b_positive_flux_cutoff_and_fejer_energy
  have hp4 := crossingCut_exact_localized_source_identity_and_limit
  refine ⟨⟨fun x hx => ⟨(hp1.1 x hx).2.2.1, (hp1.1 x hx).2.2.2.1, (hp1.1 x hx).2.2.2.2.1, (hp1.1 x hx).2.2.2.2.2.2⟩,
      hp1.2.2.2.2.2⟩,
    fun hA hB a d t ha hd hd6 hdiv hper hmean hrho ht x hx =>
      (harmonic_rigidity_forces_collatz hA hB a d t ha hd hd6 hdiv hper hmean hrho).2.2 ht x hx,
    ⟨fun x hx => ⟨(hp3a.1.2 x hx).2.1, (hp3a.1.2 x hx).2.2.1, (hp3a.1.2 x hx).2.2.2.1⟩,
      hp3b.2.2.2.2.1, hp3b.2.2.2.2.2.2.2⟩,
    ⟨syrDiff_eq_primitive_fourier_sum, hp4.2.2.2⟩⟩

end Collatz.Wave45.SparseMixingTest28bHarmonicRigidityAndCrossingCut

#print axioms Collatz.Wave45.SparseMixingTest28bHarmonicRigidityAndCrossingCut.mod768_periodic_escaping_map
#print axioms Collatz.Wave45.SparseMixingTest28bHarmonicRigidityAndCrossingCut.harmonic_rigidity_forces_collatz
#print axioms Collatz.Wave45.SparseMixingTest28bHarmonicRigidityAndCrossingCut.sparse_test28b_spatial_laws_and_summable_variation
#print axioms Collatz.Wave45.SparseMixingTest28bHarmonicRigidityAndCrossingCut.sparse_test28b_positive_flux_cutoff_and_fejer_energy
#print axioms Collatz.Wave45.SparseMixingTest28bHarmonicRigidityAndCrossingCut.mem_crossingCut_iff_inverse_lattice
#print axioms Collatz.Wave45.SparseMixingTest28bHarmonicRigidityAndCrossingCut.syrDiff_eq_primitive_fourier_sum
#print axioms Collatz.Wave45.SparseMixingTest28bHarmonicRigidityAndCrossingCut.crossingCut_exact_localized_source_identity_and_limit
#print axioms Collatz.Wave45.SparseMixingTest28bHarmonicRigidityAndCrossingCut.wave45a_master_package

