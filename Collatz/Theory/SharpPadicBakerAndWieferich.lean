import Collatz.Theory.PadicBakerAndInterpolation
import Collatz.Wave22.UnconditionalSmoothDenominatorExclusion

/-!
# Theory T21 — Linear-in-`p` (`O(p / (log₃ p)²)`) Yu / Bugeaud–Laurent-Style `p`-Adic Baker, Wieferich Primes (`1093`, `3511`), & Unconditional `P⁺(2^S - 3^K) ≥ 4001` on Frozen `Collatz.iter`

This module extends Theory T20 (`Collatz.Theory.PadicBakerAndInterpolation`) and Wave 22D
(`Collatz.Wave22.UnconditionalSmoothDenominatorExclusion`) along three pillars:

1. **Pillar 1 — True Linear-in-`p` (`O(p / (log₃ p)²)`) Non-Archimedean `p`-Adic Baker Theorem:**
   - Constructs an exact `ℤ`-basis `(v₁, v₂)` of the 2D multiplicative-relation lattice
     `Λ_p = {(r, s) ∈ ℤ² : 2^r ≡ 3^s (mod p)}` of covolume `M = |⟨2, 3⟩| ≤ p - 1`, and applies
     weighted 2D Gauss reduction under `Q(r, s) = 4 r² + 9 s²` (`exists_reduced_rel_lattice_basis`)
     to prove `h₁ · h₂ < 14 (p - 1)` where `h_i = 2 |r_i| + 3 |s_i| ≥ 3 · Nat.log 3 p + 1`.
   - Lifts T20's `p`-adic interpolation determinant (`padic_exp_poly_det_dvd`) to rational principal
     units `u_i / w_i ≡ 1 (mod p)` (`padic_rational_two_log_grid_contradiction`,
     `padic_baker_rational_units`), clearing denominators column-wise with zero Leibniz height loss
     via `Fin.rev` pairing `∏_j u_i^j w_i^{L-1-j} = (u_i w_i)^(L.choose 2)`.
   - Proves **`sharp_padic_baker_linear_in_p`**: for EVERY odd prime `p ≥ 5` and ALL `S, K ≥ 1`,
     `v_p(2^S - 3^K) ≤ (753 * (p - 1) / (Nat.log 3 p)^2 + 1) * (max (Nat.log p (max S K) + 2) 24)^2`,
     improving T20's quadratic `O(p²)` bound by **`> 10,000×` at `p = 1093`**, **`> 43,000×` at
     `p = 3511`**, and **`> 49,000×` at `p = 4001`**, and shrinking the 548-prime smooth cutoff by
     **`55,743×`** (`2.75 × 10¹¹` vs `1.53 × 10¹⁶`).

2. **Pillar 2 — Exact Formalization of Both Known Wieferich Primes (`1093`, `3511`), Mirimanoff
   Prime (`11`), & Unified Wieferich-Safe 2D Gauss Lattice Engine:**
   - Proves `wieferich_prime_1093`, `wieferich_prime_3511`, and `mirimanoff_prime_11` in
     millisecond kernel time via verified binary modular exponentiation (`modPowOpt`).
   - Generalizes Wave 22D's `PrimeCert` to `WieferichSafePrimeCert`, supporting BOTH ordinary
     (`v_p(2^m - 1) = 1`, `S ≡ α K mod p^{e-1}`) and Wieferich (`v_p(3^m - 1) = 1`,
     `K ≡ β S mod p^{e-1}`) primes via one unified soundness theorem
     (`wieferichSafeCert_excludes_prime_pow_dvd`).

3. **Pillar 3 — 100% Unconditional `P⁺(2^S - 3^K) ≥ 4001` (Crossing Both `1093` & `3511`)
   Directly on Frozen `Collatz.iter` (Zero `RawFloor`, Zero Shards, Standard Axioms Only):**
   - Combines `collatz_den_not_smooth_large_sharp` (`S ≥ 274,597,823,635`) with a single
     548-prime Wieferich-safe 2D Gauss lattice suite covering ALL odd primes `5 ≤ p ≤ 3989`
     to prove `diophantine_largest_prime_ge_4001_of_K_ge_32000`,
     `collatz_cycle_den_largest_prime_ge_4001`, `collatz_cycle_den_largest_prime_ge_3517`,
     `collatz_cycle_den_not_wieferich_prime_pow`, `collatz_bohm_sontacchi_largest_prime_ge_4001`,
     and the honest sign-breaking comparison `t21_sign_breaking_and_3n_minus_1_comparison`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace Collatz.Theory.SharpPadicBakerAndWieferich

open Collatz
open Collatz.Theory
open Collatz.Theory.InterpolationDeterminantTwoLogs
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Theory.PadicLinearFormsAndPrimePowerDens
open Collatz.Theory.PadicBakerAndInterpolation
open Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi
open Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD
open Collatz.Wave22.UnconditionalSmoothDenominatorExclusion
open Finset

/-! ## Section 1: 2D Multiplicative-Relation Lattice `Λ_p` & Weighted 2D Gauss Reduction -/

private lemma isPrime_to_natPrime' {p : ℕ} (hp : IsPrime p) : Nat.Prime p := by
  rw [Nat.prime_def_lt]
  refine ⟨hp.1, fun m hlt hd => ?_⟩
  rcases hp.2 m hd with rfl | rfl
  · rfl
  · omega

private lemma isPrime_of_natPrime' {p : ℕ} (hp : Nat.Prime p) : IsPrime p :=
  ⟨hp.two_le, fun d hd => hp.eq_one_or_self_of_dvd d hd⟩

/-- Positive integer numerator `2^{r^+} * 3^{s^-}` of the rational principal unit `2^r * 3^{-s}`. -/
private def ratNum (r s : ℤ) : ℕ :=
  2 ^ r.toNat * 3 ^ (-s).toNat

/-- Positive integer denominator `2^{r^-} * 3^{s^+}` of the rational principal unit `2^r * 3^{-s}`. -/
private def ratDen (r s : ℤ) : ℕ :=
  2 ^ (-r).toNat * 3 ^ s.toNat

private lemma ratNum_pos (r s : ℤ) : 1 ≤ ratNum r s := by
  dsimp [ratNum]
  exact Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)

private lemma ratDen_pos (r s : ℤ) : 1 ≤ ratDen r s := by
  dsimp [ratDen]
  exact Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)

private lemma int_toNat_add_neg_toNat (z : ℤ) : z.toNat + (-z).toNat = z.natAbs := by
  omega

private lemma ratNum_mul_ratDen (r s : ℤ) :
    ratNum r s * ratDen r s = 2 ^ r.natAbs * 3 ^ s.natAbs := by
  dsimp [ratNum, ratDen]
  calc
    2 ^ r.toNat * 3 ^ (-s).toNat * (2 ^ (-r).toNat * 3 ^ s.toNat)
        = (2 ^ r.toNat * 2 ^ (-r).toNat) * (3 ^ (-s).toNat * 3 ^ s.toNat) := by ring
    _ = 2 ^ (r.toNat + (-r).toNat) * 3 ^ ((-s).toNat + s.toNat) := by rw [← pow_add, ← pow_add]
    _ = 2 ^ r.natAbs * 3 ^ s.natAbs := by
        rw [int_toNat_add_neg_toNat r, add_comm ((-s).toNat), int_toNat_add_neg_toNat s]

private lemma ratNum_ne_ratDen {r s : ℤ} (hne : r ≠ 0 ∨ s ≠ 0) :
    ratNum r s ≠ ratDen r s := by
  intro heq
  dsimp [ratNum, ratDen] at heq
  have h2_eq : r.toNat = (-r).toNat := by
    have hcop : ∀ a b, Nat.Coprime (2 ^ a) (3 ^ b) := fun a b =>
      ((by decide : Nat.Coprime 2 3).pow_left a).pow_right b
    have h1 : 2 ^ r.toNat ∣ 2 ^ (-r).toNat :=
      (hcop r.toNat s.toNat).dvd_of_dvd_mul_right ⟨3 ^ (-s).toNat, by linarith⟩
    have h2 : 2 ^ (-r).toNat ∣ 2 ^ r.toNat :=
      (hcop (-r).toNat (-s).toNat).dvd_of_dvd_mul_right ⟨3 ^ s.toNat, by linarith⟩
    have hle1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (pow_pos (by decide) _) h1)
    have hle2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (pow_pos (by decide) _) h2)
    omega
  have h3_eq : (-s).toNat = s.toNat := by
    rw [h2_eq] at heq
    have h3pow : 3 ^ (-s).toNat = 3 ^ s.toNat := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) heq
    exact Nat.pow_right_injective (by decide : 2 ≤ 3) h3pow
  omega

private lemma ratNum_not_dvd {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (r s : ℤ) :
    ¬ (p ∣ ratNum r s) := by
  dsimp [ratNum]
  intro hd
  have hnp : Nat.Prime p := isPrime_to_natPrime' hp
  rcases hnp.dvd_mul.mp hd with h2 | h3
  · have := Nat.le_of_dvd (by decide : 0 < 2) (hnp.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hnp.dvd_of_dvd_pow h3); omega

private lemma ratDen_not_dvd {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (r s : ℤ) :
    ¬ (p ∣ ratDen r s) := by
  dsimp [ratDen]
  intro hd
  have hnp : Nat.Prime p := isPrime_to_natPrime' hp
  rcases hnp.dvd_mul.mp hd with h2 | h3
  · have := Nat.le_of_dvd (by decide : 0 < 2) (hnp.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hnp.dvd_of_dvd_pow h3); omega

private lemma ratNum_div_ratDen_rat (r s : ℤ) :
    ((ratNum r s : ℚ) / (ratDen r s : ℚ)) = (2 : ℚ) ^ r * (3 : ℚ) ^ (-s) := by
  dsimp [ratNum, ratDen]
  have hr : r = (r.toNat : ℤ) - ((-r).toNat : ℤ) := by omega
  have hs : -s = ((-s).toNat : ℤ) - (s.toNat : ℤ) := by omega
  conv_rhs => rw [hr, hs]
  rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0),
    zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
  push_cast
  field_simp

private lemma zmod_units_rel_iff_dvd {p : ℕ} [Fact (Nat.Prime p)]
    (u₂ u₃ : (ZMod p)ˣ) (hu₂ : (u₂ : ZMod p) = 2) (hu₃ : (u₃ : ZMod p) = 3)
    (r s : ℤ) :
    u₂ ^ r = u₃ ^ s ↔ (p : ℤ) ∣ (ratNum r s : ℤ) - (ratDen r s : ℤ) := by
  have hr : r = (r.toNat : ℤ) - ((-r).toNat : ℤ) := by omega
  have hs : s = (s.toNat : ℤ) - ((-s).toNat : ℤ) := by omega
  have heq : u₂ ^ r = u₃ ^ s ↔
      u₂ ^ (r.toNat : ℤ) * u₃ ^ ((-s).toNat : ℤ) = u₂ ^ ((-r).toNat : ℤ) * u₃ ^ (s.toNat : ℤ) := by
    conv_lhs => rw [hr, hs]
    rw [zpow_sub, zpow_sub, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_eq_div_iff_mul_eq_mul, mul_comm (u₃ ^ (s.toNat : ℤ))]
  rw [heq]
  have hcast : u₂ ^ (r.toNat : ℤ) * u₃ ^ ((-s).toNat : ℤ) =
      u₂ ^ ((-r).toNat : ℤ) * u₃ ^ (s.toNat : ℤ) ↔
      ((ratNum r s : ℤ) : ZMod p) = ((ratDen r s : ℤ) : ZMod p) := by
    rw [← Units.val_inj]
    simp only [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, hu₂, hu₃, ratNum, ratDen]
    push_cast
    rfl
  rw [hcast, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Weighted quadratic form `Q(r, s) = 4 r² + 9 s²` matching `2^r, 3^s` log-height scaling. -/
private def relQuad (v : ℤ × ℤ) : ℕ :=
  4 * v.1.natAbs ^ 2 + 9 * v.2.natAbs ^ 2

private lemma relQuad_cast (v : ℤ × ℤ) :
    (relQuad v : ℤ) = 4 * v.1 ^ 2 + 9 * v.2 ^ 2 := by
  dsimp [relQuad]
  push_cast
  simp only [sq_abs]

/-- **Theorem 1.1 (`exists_reduced_rel_lattice_basis`):**
For every odd prime `p ≥ 5`, the 2D multiplicative-relation lattice
`Λ_p = {(r, s) ∈ ℤ² : 2^r ≡ 3^s (mod p)}` admits a weighted Gauss-reduced `ℤ`-basis
`v₁ = (r₁, s₁)`, `v₂ = (r₂, s₂)` of covolume `1 ≤ M ≤ p - 1` such that:
1. Both rational units `u_i / w_i = 2^{r_i} / 3^{s_i}` satisfy `p ∣ (u_i - w_i)`, `u_i ≠ w_i`,
   `¬ (p ∣ w_i)`, and `(u_i * w_i)^{3 k} ≤ p^{h_i}` where `k = Nat.log 3 p` and
   `h_i = 2 |r_i| + 3 |s_i|`;
2. `3 * k + 1 ≤ h₁`, `3 * k + 1 ≤ h₂`, and **`h₁ * h₂ < 14 * M ≤ 14 * (p - 1)`**;
3. Every `(S, K) : ℕ × ℕ` with `1 ≤ S, 1 ≤ K` and `(p : ℤ) ∣ 2^S - 3^K` decomposes as
   `S = B₁ r₁ + B₂ r₂`, `K = B₁ s₁ + B₂ s₂` with `B₁.natAbs < 2 * max S K` and
   `B₂.natAbs < 2 * max S K`! -/
theorem exists_reduced_rel_lattice_basis {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) :
    ∃ (M : ℕ) (r₁ s₁ r₂ s₂ : ℤ),
      1 ≤ M ∧ M ≤ p - 1 ∧
      (r₁ * s₂ - s₁ * r₂).natAbs = M ∧
      (r₁ ≠ 0 ∨ s₁ ≠ 0) ∧ (r₂ ≠ 0 ∨ s₂ ≠ 0) ∧
      ((p : ℤ) ∣ (ratNum r₁ s₁ : ℤ) - (ratDen r₁ s₁ : ℤ)) ∧
      ((p : ℤ) ∣ (ratNum r₂ s₂ : ℤ) - (ratDen r₂ s₂ : ℤ)) ∧
      3 * Nat.log 3 p + 1 ≤ 2 * r₁.natAbs + 3 * s₁.natAbs ∧
      3 * Nat.log 3 p + 1 ≤ 2 * r₂.natAbs + 3 * s₂.natAbs ∧
      (2 * r₁.natAbs + 3 * s₁.natAbs) * (2 * r₂.natAbs + 3 * s₂.natAbs) < 14 * M ∧
      (∀ S K : ℕ, 1 ≤ S → 1 ≤ K → (p : ℤ) ∣ (2 : ℤ) ^ S - (3 : ℤ) ^ K →
        ∃ B₁ B₂ : ℤ,
          (S : ℤ) = B₁ * r₁ + B₂ * r₂ ∧
          (K : ℤ) = B₁ * s₁ + B₂ * s₂ ∧
          B₁.natAbs < 2 * max S K ∧
          B₂.natAbs < 2 * max S K) := by
  classical
  have hnp : Nat.Prime p := isPrime_to_natPrime' hp
  have : Fact (Nat.Prime p) := ⟨hnp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  let u₂ : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2ne
  let u₃ : (ZMod p)ˣ := Units.mk0 (3 : ZMod p) h3ne
  have hu₂ : (u₂ : ZMod p) = 2 := rfl
  have hu₃ : (u₃ : ZMod p) = 3 := rfl
  have hferm2 : u₂ ^ (p - 1 : ℕ) = 1 := by
    rw [← Units.val_inj]
    simpa [hu₂] using ZMod.pow_card_sub_one_eq_one h2ne
  have hferm3 : u₃ ^ (p - 1 : ℕ) = 1 := by
    rw [← Units.val_inj]
    simpa [hu₃] using ZMod.pow_card_sub_one_eq_one h3ne
  -- Step 1: Minimal order g₂ of u₂ and minimal index d₃ of u₃ into ⟨u₂⟩
  have hex_g₂ : ∃ g : ℕ, 1 ≤ g ∧ u₂ ^ g = 1 := ⟨p - 1, by omega, hferm2⟩
  let g₂ : ℕ := Nat.find hex_g₂
  have hg₂_spec : 1 ≤ g₂ ∧ u₂ ^ g₂ = 1 := Nat.find_spec hex_g₂
  have hg₂_min : ∀ g : ℕ, 1 ≤ g → g < g₂ → u₂ ^ g ≠ 1 := fun g h1 hlt h =>
    Nat.find_min hex_g₂ hlt ⟨h1, h⟩
  have hex_d₃ : ∃ d : ℕ, 1 ≤ d ∧ ∃ c : ℕ, c < g₂ ∧ u₂ ^ c = u₃ ^ d :=
    ⟨p - 1, by omega, 0, by omega, by simp [hferm3]⟩
  let d₃ : ℕ := Nat.find hex_d₃
  have hd₃_spec : 1 ≤ d₃ ∧ ∃ c : ℕ, c < g₂ ∧ u₂ ^ c = u₃ ^ d₃ := Nat.find_spec hex_d₃
  have hd₃_min : ∀ d : ℕ, 1 ≤ d → d < d₃ → ∀ c : ℕ, c < g₂ → u₂ ^ c ≠ u₃ ^ d := by
    intro d h1 hlt c hc heq
    exact Nat.find_min hex_d₃ hlt ⟨h1, c, hc, heq⟩
  obtain ⟨c₀, hc₀_lt, hc₀_eq⟩ := hd₃_spec.2
  have hu₂_zpow_mod : ∀ z : ℤ, u₂ ^ z = u₂ ^ ((z % (g₂ : ℤ)).toNat) := by
    intro z
    have hgz : (0 : ℤ) < (g₂ : ℤ) := by omega
    have hnn : 0 ≤ z % (g₂ : ℤ) := Int.emod_nonneg z (ne_of_gt hgz)
    have hdiv : z = (g₂ : ℤ) * (z / (g₂ : ℤ)) + ((z % (g₂ : ℤ)).toNat : ℤ) := by
      have h1 := Int.mul_ediv_add_emod z (g₂ : ℤ)
      have h2 : ((z % (g₂ : ℤ)).toNat : ℤ) = z % (g₂ : ℤ) := Int.toNat_of_nonneg hnn
      linarith
    conv_lhs => rw [hdiv]
    rw [zpow_add, zpow_mul, zpow_natCast, hg₂_spec.1 |> fun _ => hg₂_spec.2, one_zpow, one_mul, zpow_natCast]
  -- Step 2: Covolume M = g₂ * d₃ ≤ p - 1 by injectivity into (ZMod p)ˣ
  let M : ℕ := g₂ * d₃
  have hM_pos : 1 ≤ M := Nat.mul_pos hg₂_spec.1 hd₃_spec.1
  have hM_le : M ≤ p - 1 := by
    let f : Fin g₂ × Fin d₃ → (ZMod p)ˣ :=
      fun ab => u₂ ^ ab.1.val * (u₃ ^ ab.2.val)⁻¹
    have hfinj : Function.Injective f := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hf
      dsimp [f] at hf
      have hcase : ∀ (x₁ x₂ : Fin g₂) (y₁ y₂ : Fin d₃),
          y₂.val ≤ y₁.val →
          u₂ ^ x₁.val * (u₃ ^ y₁.val)⁻¹ = u₂ ^ x₂.val * (u₃ ^ y₂.val)⁻¹ →
          x₁ = x₂ ∧ y₁ = y₂ := by
        intro x₁ x₂ y₁ y₂ hle hEq
        have h3eq : u₃ ^ (y₁.val - y₂.val) = u₂ ^ ((x₁.val : ℤ) - (x₂.val : ℤ)) := by
          have hy : (y₁.val : ℤ) - (y₂.val : ℤ) = ((y₁.val - y₂.val : ℕ) : ℤ) := by omega
          have h1 : u₂ ^ (x₁.val : ℤ) * (u₃ ^ (y₁.val : ℤ))⁻¹ =
              u₂ ^ (x₂.val : ℤ) * (u₃ ^ (y₂.val : ℤ))⁻¹ := by
            simpa only [zpow_natCast] using hEq
          have h2 : u₃ ^ ((y₁.val : ℤ) - (y₂.val : ℤ)) = u₂ ^ ((x₁.val : ℤ) - (x₂.val : ℤ)) := by
            rw [zpow_sub, zpow_sub, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
            rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul] at h1
            calc u₃ ^ (y₁.val : ℤ) * u₂ ^ (x₂.val : ℤ)
                = u₂ ^ (x₂.val : ℤ) * u₃ ^ (y₁.val : ℤ) := mul_comm _ _
              _ = u₂ ^ (x₁.val : ℤ) * u₃ ^ (y₂.val : ℤ) := h1.symm
          rwa [hy, zpow_natCast] at h2
        rw [hu₂_zpow_mod] at h3eq
        have hlt_c : (((x₁.val : ℤ) - (x₂.val : ℤ)) % (g₂ : ℤ)).toNat < g₂ := by
          have hgz : (0 : ℤ) < (g₂ : ℤ) := by omega
          have hlt := Int.emod_lt_of_pos ((x₁.val : ℤ) - (x₂.val : ℤ)) hgz
          have hnn := Int.emod_nonneg ((x₁.val : ℤ) - (x₂.val : ℤ)) (ne_of_gt hgz)
          omega
        have hy_eq : y₁.val = y₂.val := by
          by_contra hne
          have hpos : 1 ≤ y₁.val - y₂.val := by omega
          have hlt : y₁.val - y₂.val < d₃ := by have := y₁.isLt; omega
          exact hd₃_min (y₁.val - y₂.val) hpos hlt _ hlt_c h3eq.symm
        have hx_eq : x₁.val = x₂.val := by
          rw [hy_eq, Nat.sub_self, pow_zero] at h3eq
          by_contra hne
          have hmod_ne : (((x₁.val : ℤ) - (x₂.val : ℤ)) % (g₂ : ℤ)).toNat ≠ 0 := by
            intro hz
            have hgz : (0 : ℤ) < (g₂ : ℤ) := by omega
            have hnn := Int.emod_nonneg ((x₁.val : ℤ) - (x₂.val : ℤ)) (ne_of_gt hgz)
            have hmod0 : ((x₁.val : ℤ) - (x₂.val : ℤ)) % (g₂ : ℤ) = 0 := by omega
            have hdvd : (g₂ : ℤ) ∣ (x₁.val : ℤ) - (x₂.val : ℤ) := Int.dvd_iff_emod_eq_zero.mpr hmod0
            have hlt1 := x₁.isLt
            have hlt2 := x₂.isLt
            obtain ⟨q, hq⟩ := hdvd
            have hqabs : g₂ * q.natAbs = ((x₁.val : ℤ) - (x₂.val : ℤ)).natAbs := by
              have h1 := congrArg Int.natAbs hq
              simpa [Int.natAbs_mul] using h1.symm
            have hlt_abs : ((x₁.val : ℤ) - (x₂.val : ℤ)).natAbs < g₂ := by omega
            have hq0 : q.natAbs = 0 := by
              by_contra hne
              have hq1 : 1 ≤ q.natAbs := by omega
              have : g₂ ≤ g₂ * q.natAbs := Nat.le_mul_of_pos_right g₂ hq1
              omega
            rw [hq0, mul_zero] at hqabs
            have hdiff0 : (x₁.val : ℤ) - (x₂.val : ℤ) = 0 := Int.natAbs_eq_zero.mp hqabs.symm
            omega
          exact hg₂_min _ (by omega) hlt_c h3eq.symm
        exact ⟨Fin.ext hx_eq, Fin.ext hy_eq⟩
      rcases le_total b₂.val b₁.val with hle | hle
      · obtain ⟨hx, hy⟩ := hcase a₁ a₂ b₁ b₂ hle hf
        exact Prod.ext hx hy
      · obtain ⟨hx, hy⟩ := hcase a₂ a₁ b₂ b₁ hle hf.symm
        exact Prod.ext hx.symm hy.symm
    have hcard := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card_units_eq_totient,
      Nat.totient_prime hnp] at hcard
    exact hcard
  -- Step 3: Initial basis ((g₂, 0), (c₀, d₃)) spans Λ_p
  let IsBasis (v₁ v₂ : ℤ × ℤ) : Prop :=
    u₂ ^ v₁.1 = u₃ ^ v₁.2 ∧
    u₂ ^ v₂.1 = u₃ ^ v₂.2 ∧
    (v₁.1 * v₂.2 - v₁.2 * v₂.1).natAbs = M ∧
    (∀ r s : ℤ, u₂ ^ r = u₃ ^ s →
      ∃ B₁ B₂ : ℤ, r = B₁ * v₁.1 + B₂ * v₂.1 ∧ s = B₁ * v₁.2 + B₂ * v₂.2)
  have hinit_basis : IsBasis ((g₂ : ℤ), 0) ((c₀ : ℤ), (d₃ : ℤ)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [zpow_natCast, hg₂_spec.2]
    · simp [zpow_natCast, hc₀_eq]
    · simp only [zero_mul, sub_zero]
      rw [← Nat.cast_mul, Int.natAbs_natCast]
    · intro r s hrs
      have hd3z : (0 : ℤ) < (d₃ : ℤ) := by omega
      let q : ℤ := s / (d₃ : ℤ)
      let s' : ℤ := s % (d₃ : ℤ)
      have hs'_nn : 0 ≤ s' := Int.emod_nonneg s (ne_of_gt hd3z)
      have hs'_lt : s' < (d₃ : ℤ) := Int.emod_lt_of_pos s hd3z
      have hs_eq : s = q * (d₃ : ℤ) + s' := by
        have := Int.mul_ediv_add_emod s (d₃ : ℤ)
        linarith
      have hs'_rel : u₃ ^ s'.toNat = u₂ ^ (r - q * (c₀ : ℤ)) := by
        have hs'cast : (s'.toNat : ℤ) = s' := Int.toNat_of_nonneg hs'_nn
        rw [← zpow_natCast, hs'cast,
          show s' = s - (d₃ : ℤ) * q by linarith,
          show r - q * (c₀ : ℤ) = r - (c₀ : ℤ) * q by ring,
          zpow_sub, zpow_sub, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hc₀_eq, hrs]
      rw [hu₂_zpow_mod] at hs'_rel
      have hrem_lt : ((r - q * (c₀ : ℤ)) % (g₂ : ℤ)).toNat < g₂ := by
        have hgz : (0 : ℤ) < (g₂ : ℤ) := by omega
        have hnn := Int.emod_nonneg (r - q * (c₀ : ℤ)) (ne_of_gt hgz)
        have hlt := Int.emod_lt_of_pos (r - q * (c₀ : ℤ)) hgz
        omega
      have hs'_zero : s' = 0 := by
        by_contra hne
        have hpos : 1 ≤ s'.toNat := by omega
        have hlt : s'.toNat < d₃ := by omega
        exact hd₃_min s'.toNat hpos hlt _ hrem_lt hs'_rel.symm
      have hr_rel : u₂ ^ (r - q * (c₀ : ℤ)) = 1 := by
        have hs_q : s = q * (d₃ : ℤ) := by linarith
        rw [zpow_sub, hrs, hs_q, mul_comm q (d₃ : ℤ), zpow_mul, zpow_natCast,
          mul_comm q (c₀ : ℤ), zpow_mul, zpow_natCast, hc₀_eq, mul_inv_cancel]
      rw [hu₂_zpow_mod] at hr_rel
      have hrmod0 : (r - q * (c₀ : ℤ)) % (g₂ : ℤ) = 0 := by
        by_contra hne
        have hgz : (0 : ℤ) < (g₂ : ℤ) := by omega
        have hnn := Int.emod_nonneg (r - q * (c₀ : ℤ)) (ne_of_gt hgz)
        exact hg₂_min _ (by omega) hrem_lt hr_rel
      obtain ⟨t, ht⟩ := Int.dvd_iff_emod_eq_zero.mpr hrmod0
      refine ⟨t, q, ?_, ?_⟩ <;> linarith
  -- Step 4: Weighted 2D Gauss reduction by well-ordering on Q(v₁) + Q(v₂)
  have hex_min : ∃ N : ℕ, ∃ v₁ v₂ : ℤ × ℤ, IsBasis v₁ v₂ ∧ relQuad v₁ + relQuad v₂ = N :=
    ⟨relQuad ((g₂ : ℤ), 0) + relQuad ((c₀ : ℤ), (d₃ : ℤ)), _, _, hinit_basis, rfl⟩
  let Nmin : ℕ := Nat.find hex_min
  obtain ⟨w₁, w₂, hwb, hwsum⟩ := Nat.find_spec hex_min
  have hmin_le : ∀ v₁ v₂ : ℤ × ℤ, IsBasis v₁ v₂ → Nmin ≤ relQuad v₁ + relQuad v₂ := by
    intro v₁ v₂ hv
    by_contra hlt
    exact Nat.find_min hex_min (Nat.lt_of_not_ge hlt) ⟨v₁, v₂, hv, rfl⟩
  -- Ensure Q(v₁) ≤ Q(v₂) by swapping if needed
  have hswap_basis : ∀ v₁ v₂ : ℤ × ℤ, IsBasis v₁ v₂ → IsBasis v₂ v₁ := by
    rintro v₁ v₂ ⟨h1, h2, hdet, hspan⟩
    refine ⟨h2, h1, ?_, ?_⟩
    · have : v₂.1 * v₁.2 - v₂.2 * v₁.1 = -(v₁.1 * v₂.2 - v₁.2 * v₂.1) := by ring
      rw [this, Int.natAbs_neg, hdet]
    · intro r s hrs
      obtain ⟨B₁, B₂, hr, hs⟩ := hspan r s hrs
      exact ⟨B₂, B₁, by linarith, by linarith⟩
  obtain ⟨v₁, v₂, hvb, hvsum, hv_le⟩ :
      ∃ v₁ v₂ : ℤ × ℤ, IsBasis v₁ v₂ ∧ relQuad v₁ + relQuad v₂ = Nmin ∧ relQuad v₁ ≤ relQuad v₂ := by
    by_cases hle : relQuad w₁ ≤ relQuad w₂
    · exact ⟨w₁, w₂, hwb, hwsum, hle⟩
    · exact ⟨w₂, w₁, hswap_basis w₁ w₂ hwb, by omega, by omega⟩
  -- Shear invariance: (v₁, v₂ ± v₁) is still a basis!
  have hshear_add : IsBasis v₁ (v₂.1 + v₁.1, v₂.2 + v₁.2) := by
    obtain ⟨h1, h2, hdet, hspan⟩ := hvb
    refine ⟨h1, ?_, ?_, ?_⟩
    · rw [zpow_add, zpow_add, h2, h1]
    · have : v₁.1 * (v₂.2 + v₁.2) - v₁.2 * (v₂.1 + v₁.1) = v₁.1 * v₂.2 - v₁.2 * v₂.1 := by ring
      rw [this, hdet]
    · intro r s hrs
      obtain ⟨B₁, B₂, hr, hs⟩ := hspan r s hrs
      exact ⟨B₁ - B₂, B₂, by linarith, by linarith⟩
  have hshear_sub : IsBasis v₁ (v₂.1 - v₁.1, v₂.2 - v₁.2) := by
    obtain ⟨h1, h2, hdet, hspan⟩ := hvb
    refine ⟨h1, ?_, ?_, ?_⟩
    · rw [zpow_sub, zpow_sub, h2, h1]
    · have : v₁.1 * (v₂.2 - v₁.2) - v₁.2 * (v₂.1 - v₁.1) = v₁.1 * v₂.2 - v₁.2 * v₂.1 := by ring
      rw [this, hdet]
    · intro r s hrs
      obtain ⟨B₁, B₂, hr, hs⟩ := hspan r s hrs
      exact ⟨B₁ + B₂, B₂, by linarith, by linarith⟩
  have hq_add : relQuad v₂ ≤ relQuad (v₂.1 + v₁.1, v₂.2 + v₁.2) := by
    have := hmin_le _ _ hshear_add; omega
  have hq_sub : relQuad v₂ ≤ relQuad (v₂.1 - v₁.1, v₂.2 - v₁.2) := by
    have := hmin_le _ _ hshear_sub; omega
  -- Deduce |2 ⟨v₁, v₂⟩_Q| ≤ Q(v₁) and Q(v₁) * Q(v₂) ≤ 48 * M²
  have hdot_le : (2 * (4 * v₁.1 * v₂.1 + 9 * v₁.2 * v₂.2)) ^ 2 ≤ (relQuad v₁ : ℤ) ^ 2 := by
    have ha : (relQuad v₂ : ℤ) ≤ (relQuad (v₂.1 + v₁.1, v₂.2 + v₁.2) : ℤ) := by exact_mod_cast hq_add
    have hs : (relQuad v₂ : ℤ) ≤ (relQuad (v₂.1 - v₁.1, v₂.2 - v₁.2) : ℤ) := by exact_mod_cast hq_sub
    rw [relQuad_cast, relQuad_cast] at ha hs
    have hq1 := relQuad_cast v₁
    have h1 : -(relQuad v₁ : ℤ) ≤ 2 * (4 * v₁.1 * v₂.1 + 9 * v₁.2 * v₂.2) := by
      linarith only [ha, hq1]
    have h2 : 2 * (4 * v₁.1 * v₂.1 + 9 * v₁.2 * v₂.2) ≤ (relQuad v₁ : ℤ) := by
      linarith only [hs, hq1]
    nlinarith only [h1, h2]
  have hlagrange :
      (relQuad v₁ : ℤ) * (relQuad v₂ : ℤ) - (4 * v₁.1 * v₂.1 + 9 * v₁.2 * v₂.2) ^ 2 =
        36 * (M : ℤ) ^ 2 := by
    rw [relQuad_cast, relQuad_cast]
    have hdet_sq : (v₁.1 * v₂.2 - v₁.2 * v₂.1) ^ 2 = (M : ℤ) ^ 2 := by
      rw [← Int.natAbs_sq, hvb.2.2.1]
    calc (4 * v₁.1 ^ 2 + 9 * v₁.2 ^ 2) * (4 * v₂.1 ^ 2 + 9 * v₂.2 ^ 2) -
          (4 * v₁.1 * v₂.1 + 9 * v₁.2 * v₂.2) ^ 2
        = 36 * (v₁.1 * v₂.2 - v₁.2 * v₂.1) ^ 2 := by ring
      _ = 36 * (M : ℤ) ^ 2 := by rw [hdet_sq]
  have hQprod_Z : (relQuad v₁ : ℤ) * (relQuad v₂ : ℤ) ≤ 48 * (M : ℤ) ^ 2 := by
    have hqle : (relQuad v₁ : ℤ) ≤ (relQuad v₂ : ℤ) := by exact_mod_cast hv_le
    have hqnn : (0 : ℤ) ≤ (relQuad v₁ : ℤ) := Nat.cast_nonneg _
    nlinarith only [hdot_le, hlagrange, hqle, hqnn]
  have hQprod : relQuad v₁ * relQuad v₂ ≤ 48 * M ^ 2 := by exact_mod_cast hQprod_Z
  -- Step 5: Height product bound h₁ * h₂ < 14 * M and lower bounds h_i ≥ 3 k + 1
  set h₁ := 2 * v₁.1.natAbs + 3 * v₁.2.natAbs
  set h₂ := 2 * v₂.1.natAbs + 3 * v₂.2.natAbs
  have hcs1 : h₁ ^ 2 ≤ 2 * relQuad v₁ := by
    dsimp [h₁, relQuad]
    have hsq : (2 * |v₁.1| - 3 * |v₁.2|) ^ 2 ≥ 0 := sq_nonneg _
    zify; nlinarith only [hsq]
  have hcs2 : h₂ ^ 2 ≤ 2 * relQuad v₂ := by
    dsimp [h₂, relQuad]
    have hsq : (2 * |v₂.1| - 3 * |v₂.2|) ^ 2 ≥ 0 := sq_nonneg _
    zify; nlinarith only [hsq]
  have hh_prod_lt : h₁ * h₂ < 14 * M := by
    have hsq : (h₁ * h₂) ^ 2 < (14 * M) ^ 2 := by
      have hM2_pos : 0 < M ^ 2 := pow_pos (by omega) 2
      calc (h₁ * h₂) ^ 2 = h₁ ^ 2 * h₂ ^ 2 := by ring
        _ ≤ (2 * relQuad v₁) * (2 * relQuad v₂) := Nat.mul_le_mul hcs1 hcs2
        _ = 4 * (relQuad v₁ * relQuad v₂) := by ring
        _ ≤ 4 * (48 * M ^ 2) := Nat.mul_le_mul_left 4 hQprod
        _ = 192 * M ^ 2 := by ring
        _ < 196 * M ^ 2 := by linarith only [hM2_pos]
        _ = (14 * M) ^ 2 := by ring
    nlinarith only [hsq]
  have hv1_ne : v₁.1 ≠ 0 ∨ v₁.2 ≠ 0 := by
    by_contra h0; push Not at h0
    have hdet := hvb.2.2.1
    rw [h0.1, h0.2] at hdet; simp at hdet; omega
  have hv2_ne : v₂.1 ≠ 0 ∨ v₂.2 ≠ 0 := by
    by_contra h0; push Not at h0
    have hdet := hvb.2.2.1
    rw [h0.1, h0.2] at hdet; simp at hdet; omega
  have hdvd1 : (p : ℤ) ∣ (ratNum v₁.1 v₁.2 : ℤ) - (ratDen v₁.1 v₁.2 : ℤ) :=
    (zmod_units_rel_iff_dvd u₂ u₃ hu₂ hu₃ v₁.1 v₁.2).mp hvb.1
  have hdvd2 : (p : ℤ) ∣ (ratNum v₂.1 v₂.2 : ℤ) - (ratDen v₂.1 v₂.2 : ℤ) :=
    (zmod_units_rel_iff_dvd u₂ u₃ hu₂ hu₃ v₂.1 v₂.2).mp hvb.2.1
  -- Lower bound h_i ≥ 3 * Nat.log 3 p + 1 from u_i ≠ w_i and p ∣ u_i - w_i
  have hlower : ∀ v : ℤ × ℤ, (v.1 ≠ 0 ∨ v.2 ≠ 0) →
      (p : ℤ) ∣ (ratNum v.1 v.2 : ℤ) - (ratDen v.1 v.2 : ℤ) →
      3 * Nat.log 3 p + 1 ≤ 2 * v.1.natAbs + 3 * v.2.natAbs := by
    intro v hne hdvd
    set k := Nat.log 3 p
    have hk_pos : 1 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 3) (by omega : 3 ^ 1 ≤ p)
    have h3k_le : 3 ^ k ≤ p := Nat.pow_log_le_self 3 (by omega)
    have h2_3k : 2 ^ (3 * k) ≤ p ^ 2 := by
      calc 2 ^ (3 * k) = (2 ^ 3) ^ k := by rw [pow_mul]
        _ ≤ (3 ^ 2) ^ k := Nat.pow_le_pow_left (by decide) k
        _ = (3 ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ p ^ 2 := Nat.pow_le_pow_left h3k_le 2
    have h3_3k : 3 ^ (3 * k) ≤ p ^ 3 := by
      calc 3 ^ (3 * k) = (3 ^ k) ^ 3 := by rw [← pow_mul, mul_comm]
        _ ≤ p ^ 3 := Nat.pow_le_pow_left h3k_le 3
    have hprod_gt_p : p < ratNum v.1 v.2 * ratDen v.1 v.2 := by
      have hne_uw : ratNum v.1 v.2 ≠ ratDen v.1 v.2 := ratNum_ne_ratDen hne
      have habs_pos : 0 < ((ratNum v.1 v.2 : ℤ) - (ratDen v.1 v.2 : ℤ)).natAbs := by
        apply Int.natAbs_pos.mpr
        omega
      have hp_dvd_abs : p ∣ ((ratNum v.1 v.2 : ℤ) - (ratDen v.1 v.2 : ℤ)).natAbs := by
        simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdvd
      have hp_le_abs : p ≤ ((ratNum v.1 v.2 : ℤ) - (ratDen v.1 v.2 : ℤ)).natAbs :=
        Nat.le_of_dvd habs_pos hp_dvd_abs
      have hu1 := ratNum_pos v.1 v.2
      have hw1 := ratDen_pos v.1 v.2
      have hmax_gt : p < max (ratNum v.1 v.2) (ratDen v.1 v.2) := by
        rcases le_total (ratNum v.1 v.2) (ratDen v.1 v.2) with hle | hle
        · rw [max_eq_right hle]; omega
        · rw [max_eq_left hle]; omega
      calc p < max (ratNum v.1 v.2) (ratDen v.1 v.2) := hmax_gt
        _ ≤ ratNum v.1 v.2 * ratDen v.1 v.2 := by
            rcases le_total (ratNum v.1 v.2) (ratDen v.1 v.2) with hle | hle
            · rw [max_eq_right hle]; exact Nat.le_mul_of_pos_left _ hu1
            · rw [max_eq_left hle]; exact Nat.le_mul_of_pos_right _ hw1
    have hpow_lt : p ^ (3 * k) < p ^ (2 * v.1.natAbs + 3 * v.2.natAbs) := by
      calc p ^ (3 * k) < (ratNum v.1 v.2 * ratDen v.1 v.2) ^ (3 * k) :=
            Nat.pow_lt_pow_left hprod_gt_p (by omega)
        _ = (2 ^ v.1.natAbs * 3 ^ v.2.natAbs) ^ (3 * k) := by rw [ratNum_mul_ratDen]
        _ = (2 ^ (3 * k)) ^ v.1.natAbs * (3 ^ (3 * k)) ^ v.2.natAbs := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm v.1.natAbs (3 * k),
              mul_comm v.2.natAbs (3 * k), pow_mul 2 (3 * k), pow_mul 3 (3 * k)]
        _ ≤ (p ^ 2) ^ v.1.natAbs * (p ^ 3) ^ v.2.natAbs :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h2_3k _) (Nat.pow_le_pow_left h3_3k _)
        _ = p ^ (2 * v.1.natAbs + 3 * v.2.natAbs) := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
    have hlt_exp := (Nat.pow_lt_pow_iff_right (by omega : 1 < p)).mp hpow_lt
    omega
  have hh1_lo : 3 * Nat.log 3 p + 1 ≤ h₁ := hlower v₁ hv1_ne hdvd1
  have hh2_lo : 3 * Nat.log 3 p + 1 ≤ h₂ := hlower v₂ hv2_ne hdvd2
  -- Step 6: Coordinate bounds |B_1|, |B_2| < 2 * max S K via Cramer's rule
  refine ⟨M, v₁.1, v₁.2, v₂.1, v₂.2, hM_pos, hM_le, hvb.2.2.1, hv1_ne, hv2_ne,
    hdvd1, hdvd2, hh1_lo, hh2_lo, hh_prod_lt, ?_⟩
  intro S K hS hK h23
  have hrelSK : u₂ ^ (S : ℤ) = u₃ ^ (K : ℤ) := by
    rw [zmod_units_rel_iff_dvd u₂ u₃ hu₂ hu₃ (S : ℤ) (K : ℤ)]
    have hrN : ratNum (S : ℤ) (K : ℤ) = 2 ^ S := by simp [ratNum]
    have hrD : ratDen (S : ℤ) (K : ℤ) = 3 ^ K := by simp [ratDen]
    rw [hrN, hrD]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h23
  obtain ⟨B₁, B₂, hS_eq, hK_eq⟩ := hvb.2.2.2 (S : ℤ) (K : ℤ) hrelSK
  have hk_ge1 : 1 ≤ Nat.log 3 p := Nat.le_log_of_pow_le (by decide : 1 < 3) (by omega : 3 ^ 1 ≤ p)
  have hh1_ge4 : 4 ≤ h₁ := by omega
  have hh2_ge4 : 4 ≤ h₂ := by omega
  have hsum2_lt : v₂.1.natAbs + v₂.2.natAbs < 2 * M := by
    have hh2_lt : 4 * h₂ < 14 * M := by nlinarith only [hh_prod_lt, hh1_ge4]
    have h2l : 2 * (v₂.1.natAbs + v₂.2.natAbs) ≤ h₂ := by dsimp [h₂]; omega
    omega
  have hsum1_lt : v₁.1.natAbs + v₁.2.natAbs < 2 * M := by
    have hh1_lt : 4 * h₁ < 14 * M := by nlinarith only [hh_prod_lt, hh2_ge4]
    have h1l : 2 * (v₁.1.natAbs + v₁.2.natAbs) ≤ h₁ := by dsimp [h₁]; omega
    omega
  have hcram1 : (v₁.1 * v₂.2 - v₁.2 * v₂.1) * B₁ = (S : ℤ) * v₂.2 - (K : ℤ) * v₂.1 := by
    rw [hS_eq, hK_eq]; ring
  have hcram2 : (v₁.1 * v₂.2 - v₁.2 * v₂.1) * B₂ = (K : ℤ) * v₁.1 - (S : ℤ) * v₁.2 := by
    rw [hS_eq, hK_eq]; ring
  have hB1_lt : B₁.natAbs < 2 * max S K := by
    have hmul : M * B₁.natAbs ≤ max S K * (v₂.2.natAbs + v₂.1.natAbs) := by
      have h1 := congrArg Int.natAbs hcram1
      rw [Int.natAbs_mul, hvb.2.2.1] at h1
      rw [h1]
      calc ((S : ℤ) * v₂.2 - (K : ℤ) * v₂.1).natAbs
          ≤ ((S : ℤ) * v₂.2).natAbs + ((K : ℤ) * v₂.1).natAbs := Int.natAbs_sub_le _ _
        _ = S * v₂.2.natAbs + K * v₂.1.natAbs := by simp [Int.natAbs_mul]
        _ ≤ max S K * v₂.2.natAbs + max S K * v₂.1.natAbs :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _))
              (Nat.mul_le_mul_right _ (le_max_right _ _))
        _ = max S K * (v₂.2.natAbs + v₂.1.natAbs) := by ring
    have hmax_pos : 0 < max S K := lt_of_lt_of_le (by omega) (le_max_left S K)
    have hlt : M * B₁.natAbs < M * (2 * max S K) := by
      calc M * B₁.natAbs ≤ max S K * (v₂.2.natAbs + v₂.1.natAbs) := hmul
        _ < max S K * (2 * M) := Nat.mul_lt_mul_of_pos_left (by omega) hmax_pos
        _ = M * (2 * max S K) := by ring
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hB2_lt : B₂.natAbs < 2 * max S K := by
    have hmul : M * B₂.natAbs ≤ max S K * (v₁.1.natAbs + v₁.2.natAbs) := by
      have h1 := congrArg Int.natAbs hcram2
      rw [Int.natAbs_mul, hvb.2.2.1] at h1
      rw [h1]
      calc ((K : ℤ) * v₁.1 - (S : ℤ) * v₁.2).natAbs
          ≤ ((K : ℤ) * v₁.1).natAbs + ((S : ℤ) * v₁.2).natAbs := Int.natAbs_sub_le _ _
        _ = K * v₁.1.natAbs + S * v₁.2.natAbs := by simp [Int.natAbs_mul]
        _ ≤ max S K * v₁.1.natAbs + max S K * v₁.2.natAbs :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_right _ _))
              (Nat.mul_le_mul_right _ (le_max_left _ _))
        _ = max S K * (v₁.1.natAbs + v₁.2.natAbs) := by ring
    have hmax_pos : 0 < max S K := lt_of_lt_of_le (by omega) (le_max_left S K)
    have hlt : M * B₂.natAbs < M * (2 * max S K) := by
      calc M * B₂.natAbs ≤ max S K * (v₁.1.natAbs + v₁.2.natAbs) := hmul
        _ < max S K * (2 * M) := Nat.mul_lt_mul_of_pos_left (by omega) hmax_pos
        _ = M * (2 * max S K) := by ring
    exact Nat.lt_of_mul_lt_mul_left hlt
  exact ⟨B₁, B₂, hS_eq, hK_eq, hB1_lt, hB2_lt⟩

/-! ## Section 2: Rational-Unit `p`-Adic Interpolation Determinant & Linear-in-`p` `p`-Adic Baker -/

private lemma rect_grid_additive_injective' {R1 R2 b₁ b₂ : ℕ}
    (hcop : Nat.Coprime b₁ b₂)
    (hside : (0 < b₁ ∧ R1 ≤ b₁) ∨ (0 < b₂ ∧ R2 ≤ b₂)) :
    Function.Injective (fun t : Fin R1 × Fin R2 =>
      (t.1.val : ℚ) * (b₂ : ℚ) + (t.2.val : ℚ) * (b₁ : ℚ)) := by
  rintro ⟨r, s⟩ ⟨r', s'⟩ h
  dsimp only at h
  have hn : r.val * b₂ + s.val * b₁ = r'.val * b₂ + s'.val * b₁ := by exact_mod_cast h
  rcases hside with ⟨hb₁, hR1⟩ | ⟨hb₂, hR2⟩
  · have hm : r.val * b₂ ≡ r'.val * b₂ [MOD b₁] := by
      simpa [Nat.ModEq, Nat.add_mod] using congrArg (· % b₁) hn
    have hr := Nat.ModEq.cancel_right_of_coprime hcop hm
    change r.val % b₁ = r'.val % b₁ at hr
    rw [Nat.mod_eq_of_lt (r.isLt.trans_le hR1), Nat.mod_eq_of_lt (r'.isLt.trans_le hR1)] at hr
    have he : r = r' := Fin.ext hr
    subst r'
    exact Prod.ext rfl (Fin.ext (Nat.eq_of_mul_eq_mul_right hb₁ (Nat.add_left_cancel hn)))
  · have hm : s.val * b₁ ≡ s'.val * b₁ [MOD b₂] := by
      simpa [Nat.ModEq, Nat.add_mod] using congrArg (· % b₂) hn
    have hs := Nat.ModEq.cancel_right_of_coprime hcop.symm hm
    change s.val % b₂ = s'.val % b₂ at hs
    rw [Nat.mod_eq_of_lt (s.isLt.trans_le hR2), Nat.mod_eq_of_lt (s'.isLt.trans_le hR2)] at hs
    have he : s = s' := Fin.ext hs
    subst s'
    exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right hb₂ (Nat.add_right_cancel hn))) rfl

/-- Column-cleared integer interpolation matrix for rational bases `u₁/w₁` and `u₂/w₂`. -/
private def ratClearedMatrix (J L R1 R2 b₁ b₂ u₁ w₁ u₂ w₂ : ℕ)
    (e : (Fin J × Fin L) ↪ (Fin (R1 + L) × Fin R2)) :
    Matrix (Fin J × Fin L) (Fin J × Fin L) ℤ :=
  Matrix.of fun ij c =>
    let r := (e c).1.val
    let s := (e c).2.val
    let x := r * b₂ + s * b₁
    (x : ℤ) ^ ij.1.val *
      ((u₁ : ℤ) ^ (r * ij.2.val) * (w₁ : ℤ) ^ (r * (L - 1 - ij.2.val)) *
       (u₂ : ℤ) ^ (s * ij.2.val) * (w₂ : ℤ) ^ (s * (L - 1 - ij.2.val)))

/-- **Theorem 2.1 (`twoLog_rational_grid_minor`):**
Nonzero minor extraction for rational principal units `u₁/w₁ ≠ 1`, `u₂/w₂` on a rectangular
grid, producing a column-cleared integer matrix `ratClearedMatrix` with nonzero determinant. -/
theorem twoLog_rational_grid_minor {J L R1 R2 b₁ b₂ u₁ w₁ u₂ w₂ : ℕ}
    (hu₁ : 1 ≤ u₁) (hw₁ : 1 ≤ w₁) (hu₂ : 1 ≤ u₂) (hw₂ : 1 ≤ w₂)
    (hne₁ : u₁ ≠ w₁)
    (hcard : (J - 1) * L < R1 * R2)
    (hcop : Nat.Coprime b₁ b₂)
    (hside : (0 < b₁ ∧ R1 ≤ b₁) ∨ (0 < b₂ ∧ R2 ≤ b₂)) :
    ∃ e : (Fin J × Fin L) ↪ (Fin (R1 + L) × Fin R2),
      (ratClearedMatrix J L R1 R2 b₁ b₂ u₁ w₁ u₂ w₂ e).det ≠ 0 := by
  classical
  let β₁ : ℚ := (u₁ : ℚ) / (w₁ : ℚ)
  let β₂ : ℚ := (u₂ : ℚ) / (w₂ : ℚ)
  have hβ₁_pos : 0 < β₁ := div_pos (by exact_mod_cast hu₁) (by exact_mod_cast hw₁)
  have hβ₂_pos : 0 < β₂ := div_pos (by exact_mod_cast hu₂) (by exact_mod_cast hw₂)
  have hβ₁_ne1 : β₁ ≠ 1 := by
    intro h
    have hw0 : (w₁ : ℚ) ≠ 0 := by exact_mod_cast (show w₁ ≠ 0 by omega)
    have hq : (u₁ : ℚ) = (w₁ : ℚ) := (div_eq_one_iff_eq hw0).mp h
    exact hne₁ (by exact_mod_cast hq)
  let x (i : Fin L) : ℚ := (i.val : ℚ) * (b₂ : ℚ)
  let y (i : Fin L) : ℚ := β₁ ^ i.val
  let u (t : Fin R1 × Fin R2) : ℚ := (t.1.val : ℚ) * (b₂ : ℚ) + (t.2.val : ℚ) * (b₁ : ℚ)
  let v (t : Fin R1 × Fin R2) : ℚ := β₁ ^ t.1.val * β₂ ^ t.2.val
  let X (t : Fin (R1 + L) × Fin R2) : ℚ := (t.1.val : ℚ) * (b₂ : ℚ) + (t.2.val : ℚ) * (b₁ : ℚ)
  let Y (t : Fin (R1 + L) × Fin R2) : ℚ := β₁ ^ t.1.val * β₂ ^ t.2.val
  let node (i : Fin L) (t : Fin R1 × Fin R2) : Fin (R1 + L) × Fin R2 :=
    (⟨t.1.val + i.val, by have := i.isLt; have := t.1.isLt; omega⟩, t.2)
  have hy_inj : Function.Injective y := by
    intro a b heq
    dsimp [y] at heq
    rcases lt_or_gt_of_ne hβ₁_ne1 with hlt | hgt
    · have hinv_gt : 1 < β₁⁻¹ := (one_lt_inv₀ hβ₁_pos).mpr hlt
      have heq' : (β₁⁻¹) ^ a.val = (β₁⁻¹) ^ b.val := by
        rw [inv_pow, inv_pow, heq]
      exact Fin.ext (pow_right_injective₀ (by linarith) (by linarith) heq')
    · exact Fin.ext (pow_right_injective₀ (by linarith) (by linarith) heq)
  have hi := gridInterpolation_independent (k := J) X Y x y u v node
    (by intro i t; simp [X, x, u, node]; ring)
    (by intro i t; simp [Y, y, v, node, pow_add]; ring)
    hy_inj
    (fun i => pow_ne_zero _ hβ₁_pos.ne')
    (rect_grid_additive_injective' hcop hside)
    (fun t => mul_ne_zero (pow_ne_zero _ hβ₁_pos.ne') (pow_ne_zero _ hβ₂_pos.ne'))
    (by simpa using hcard)
  obtain ⟨e, he⟩ := exists_nonzero_column_minor _ hi
  refine ⟨e, ?_⟩
  -- Relate ratClearedMatrix to the rational gridInterpolationMatrix via positive column scaling
  let G : Matrix (Fin J × Fin L) (Fin J × Fin L) ℚ :=
    (gridInterpolationMatrix J L X Y).submatrix id e
  let D : (Fin J × Fin L) → ℚ := fun c =>
    ((w₁ : ℚ) ^ (e c).1.val * (w₂ : ℚ) ^ (e c).2.val) ^ (L - 1)
  have hcast : (ratClearedMatrix J L R1 R2 b₁ b₂ u₁ w₁ u₂ w₂ e).map (Int.castRingHom ℚ) =
      G * Matrix.diagonal D := by
    ext ij c
    have hw1_ne : (w₁ : ℚ) ≠ 0 := by exact_mod_cast (show w₁ ≠ 0 by omega)
    have hw2_ne : (w₂ : ℚ) ≠ 0 := by exact_mod_cast (show w₂ ≠ 0 by omega)
    have hj_le : ij.2.val ≤ L - 1 := Nat.le_sub_one_of_lt ij.2.isLt
    have hsplit : ij.2.val + (L - 1 - ij.2.val) = L - 1 := Nat.add_sub_of_le hj_le
    simp only [Matrix.map_apply, Matrix.mul_diagonal, ratClearedMatrix,
      Matrix.of_apply, G, gridInterpolationMatrix, Matrix.submatrix_apply, id_eq, X, Y, D, β₁, β₂]
    push_cast
    simp only [mul_pow, div_pow, ← pow_mul]
    have hw1_split : (w₁ : ℚ) ^ ((e c).1.val * (L - 1)) =
        (w₁ : ℚ) ^ ((e c).1.val * ij.2.val) * (w₁ : ℚ) ^ ((e c).1.val * (L - 1 - ij.2.val)) := by
      rw [← pow_add, ← Nat.mul_add, hsplit]
    have hw2_split : (w₂ : ℚ) ^ ((e c).2.val * (L - 1)) =
        (w₂ : ℚ) ^ ((e c).2.val * ij.2.val) * (w₂ : ℚ) ^ ((e c).2.val * (L - 1 - ij.2.val)) := by
      rw [← pow_add, ← Nat.mul_add, hsplit]
    rw [hw1_split, hw2_split]
    have h1 : (w₁ : ℚ) ^ ((e c).1.val * ij.2.val) ≠ 0 := pow_ne_zero _ hw1_ne
    have h2 : (w₂ : ℚ) ^ ((e c).2.val * ij.2.val) ≠ 0 := pow_ne_zero _ hw2_ne
    simp only [map_mul, map_pow, map_add, map_natCast]
    field_simp [h1, h2]
  intro hdet0
  have hdetQ : ((ratClearedMatrix J L R1 R2 b₁ b₂ u₁ w₁ u₂ w₂ e).map (Int.castRingHom ℚ)).det = 0 := by
    have hmap : ((ratClearedMatrix J L R1 R2 b₁ b₂ u₁ w₁ u₂ w₂ e).map (Int.castRingHom ℚ)).det =
        (Int.castRingHom ℚ) (ratClearedMatrix J L R1 R2 b₁ b₂ u₁ w₁ u₂ w₂ e).det :=
      (RingHom.map_det (Int.castRingHom ℚ) _).symm
    rw [hmap, hdet0, map_zero]
  rw [hcast, Matrix.det_mul, Matrix.det_diagonal] at hdetQ
  have hD_ne : (∏ c : Fin J × Fin L, D c) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro c _
    dsimp [D]
    have hw1_ne : (w₁ : ℚ) ≠ 0 := by exact_mod_cast (show w₁ ≠ 0 by omega)
    have hw2_ne : (w₂ : ℚ) ≠ 0 := by exact_mod_cast (show w₂ ≠ 0 by omega)
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hw1_ne) (pow_ne_zero _ hw2_ne))
  exact he ((mul_eq_zero.mp hdetQ).resolve_right hD_ne)

private lemma int_det_natAbs_le_factorial_mul_prod' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (B : ι → ℕ) (hB : ∀ i j, (M i j).natAbs ≤ B i) :
    M.det.natAbs ≤ (Fintype.card ι).factorial * ∏ i, B i := by
  classical
  rw [Matrix.det_apply]
  calc
    (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i, M (σ i) i).natAbs
        ≤ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ • ∏ i, M (σ i) i).natAbs :=
          Int.natAbs_sum_le _ _
    _ = ∑ σ : Equiv.Perm ι, ∏ i, (M (σ i) i).natAbs := by
          apply Finset.sum_congr rfl
          intro σ _
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
          · simp [h, Int.natAbs_prod]
          · simp [h, Units.neg_smul, Int.natAbs_prod]
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ i, B i := by
          apply Finset.sum_le_sum
          intro σ _
          rw [← Equiv.prod_comp σ B]
          exact Finset.prod_le_prod (fun i _ => hB (σ i) i)
    _ = (Fintype.card ι).factorial * ∏ i, B i := by
          simp [Finset.sum_const, Fintype.card_perm]

/-- **Theorem 2.2 (`padic_rational_grid_leibniz_upper`):**
Zero-loss pure-`ℕ` Leibniz upper bound on `ratClearedMatrix`, using `Fin.rev` pairing
`∏_{j < L} u_i^j w_i^{L-1-j} = (u_i * w_i)^(L.choose 2)`. -/
theorem padic_rational_grid_leibniz_upper {J L R1 R2 b₁ b₂ u₁ w₁ u₂ w₂ : ℕ}
    (hu₁ : 1 ≤ u₁) (hw₁ : 1 ≤ w₁) (hu₂ : 1 ≤ u₂) (hw₂ : 1 ≤ w₂)
    (e : (Fin J × Fin L) ↪ (Fin (R1 + L) × Fin R2)) :
    (ratClearedMatrix J L R1 R2 b₁ b₂ u₁ w₁ u₂ w₂ e).det.natAbs ≤
      (J * L).factorial *
        ((R1 + L + R2) * max b₁ b₂) ^ (L * J.choose 2) *
        ((u₁ * w₁) ^ (R1 + L) * (u₂ * w₂) ^ R2) ^ (J * L.choose 2) := by
  let M := ratClearedMatrix J L R1 R2 b₁ b₂ u₁ w₁ u₂ w₂ e
  let Xmax := (R1 + L + R2) * max b₁ b₂
  let B (ij : Fin J × Fin L) : ℕ :=
    Xmax ^ ij.1.val *
      (u₁ ^ ij.2.val * w₁ ^ (L - 1 - ij.2.val)) ^ (R1 + L) *
      (u₂ ^ ij.2.val * w₂ ^ (L - 1 - ij.2.val)) ^ R2
  have hB : ∀ ij c, (M ij c).natAbs ≤ B ij := by
    intro ij c
    dsimp [M, ratClearedMatrix, B]
    have hcastX : (((e c).1.val * b₂ + (e c).2.val * b₁ : ℕ) : ℤ) =
        ((e c).1.val : ℤ) * (b₂ : ℤ) + ((e c).2.val : ℤ) * (b₁ : ℤ) := by push_cast; rfl
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
      Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_pow,
      Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast,
      ← hcastX, Int.natAbs_natCast]
    have hX : (e c).1.val * b₂ + (e c).2.val * b₁ ≤ Xmax := by
      have h1 : (e c).1.val ≤ R1 + L := (e c).1.isLt.le
      have h2 : (e c).2.val ≤ R2 := (e c).2.isLt.le
      calc (e c).1.val * b₂ + (e c).2.val * b₁
          ≤ (R1 + L) * max b₁ b₂ + R2 * max b₁ b₂ :=
            Nat.add_le_add (Nat.mul_le_mul h1 (le_max_right _ _))
              (Nat.mul_le_mul h2 (le_max_left _ _))
        _ = Xmax := by dsimp [Xmax]; ring
    have hY1 : u₁ ^ ((e c).1.val * ij.2.val) * w₁ ^ ((e c).1.val * (L - 1 - ij.2.val)) ≤
        (u₁ ^ ij.2.val * w₁ ^ (L - 1 - ij.2.val)) ^ (R1 + L) := by
      have hrew : u₁ ^ ((e c).1.val * ij.2.val) * w₁ ^ ((e c).1.val * (L - 1 - ij.2.val)) =
          (u₁ ^ ij.2.val * w₁ ^ (L - 1 - ij.2.val)) ^ (e c).1.val := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm ij.2.val, mul_comm (L - 1 - ij.2.val)]
      rw [hrew]
      exact Nat.pow_le_pow_right (Nat.mul_pos (pow_pos hu₁ _) (pow_pos hw₁ _)) (e c).1.isLt.le
    have hY2 : u₂ ^ ((e c).2.val * ij.2.val) * w₂ ^ ((e c).2.val * (L - 1 - ij.2.val)) ≤
        (u₂ ^ ij.2.val * w₂ ^ (L - 1 - ij.2.val)) ^ R2 := by
      have hrew : u₂ ^ ((e c).2.val * ij.2.val) * w₂ ^ ((e c).2.val * (L - 1 - ij.2.val)) =
          (u₂ ^ ij.2.val * w₂ ^ (L - 1 - ij.2.val)) ^ (e c).2.val := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm ij.2.val, mul_comm (L - 1 - ij.2.val)]
      rw [hrew]
      exact Nat.pow_le_pow_right (Nat.mul_pos (pow_pos hu₂ _) (pow_pos hw₂ _)) (e c).2.isLt.le
    have hgrp :
        ((e c).1.val * b₂ + (e c).2.val * b₁) ^ ij.1.val *
          (u₁ ^ ((e c).1.val * ij.2.val) * w₁ ^ ((e c).1.val * (L - 1 - ij.2.val)) *
           u₂ ^ ((e c).2.val * ij.2.val) * w₂ ^ ((e c).2.val * (L - 1 - ij.2.val))) =
        ((e c).1.val * b₂ + (e c).2.val * b₁) ^ ij.1.val *
          (u₁ ^ ((e c).1.val * ij.2.val) * w₁ ^ ((e c).1.val * (L - 1 - ij.2.val))) *
          (u₂ ^ ((e c).2.val * ij.2.val) * w₂ ^ ((e c).2.val * (L - 1 - ij.2.val))) := by ring
    rw [hgrp]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hX _) hY1) hY2
  have hle := int_det_natAbs_le_factorial_mul_prod' M B hB
  have hcard : Fintype.card (Fin J × Fin L) = J * L := by simp
  have hsumJ : ∑ i : Fin J, i.val = J.choose 2 := by
    simpa only [id_eq, Finset.sum_range_id, Nat.choose_two_right] using
      (Finset.sum_range (n := J) id).symm
  have hsumL : ∑ j : Fin L, j.val = L.choose 2 := by
    simpa only [id_eq, Finset.sum_range_id, Nat.choose_two_right] using
      (Finset.sum_range (n := L) id).symm
  have hsumL_rev : ∑ j : Fin L, (L - 1 - j.val) = L.choose 2 := by
    have hrev : ∑ j : Fin L, (L - 1 - j.val) = ∑ j : Fin L, (Fin.revPerm j).val := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hrev, Equiv.sum_comp Fin.revPerm (fun j : Fin L => j.val), hsumL]
  have hprod_pair : ∀ a b : ℕ, ∏ j : Fin L, (a ^ j.val * b ^ (L - 1 - j.val)) =
      (a * b) ^ L.choose 2 := by
    intro a b
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      hsumL, hsumL_rev, ← mul_pow]
  have hprodB : ∏ ij : Fin J × Fin L, B ij =
      Xmax ^ (L * J.choose 2) * ((u₁ * w₁) ^ (R1 + L) * (u₂ * w₂) ^ R2) ^ (J * L.choose 2) := by
    dsimp [B]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Fintype.prod_prod_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
    have hP1 : ∏ i : Fin J, ∏ _j : Fin L, Xmax ^ i.val = Xmax ^ (L * J.choose 2) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
        Finset.prod_pow_eq_pow_sum]
      rw [show (∑ i : Fin J, i.val * L) = L * ∑ i : Fin J, i.val by
        rw [← Finset.sum_mul, mul_comm], hsumJ]
    have hP2 : ∏ _i : Fin J, ∏ j : Fin L, (u₁ ^ j.val * w₁ ^ (L - 1 - j.val)) ^ (R1 + L) =
        ((u₁ * w₁) ^ (R1 + L)) ^ (J * L.choose 2) := by
      simp only [Finset.prod_pow, hprod_pair u₁ w₁, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul]
      congr 1; ring
    have hP3 : ∏ _i : Fin J, ∏ j : Fin L, (u₂ ^ j.val * w₂ ^ (L - 1 - j.val)) ^ R2 =
        ((u₂ * w₂) ^ R2) ^ (J * L.choose 2) := by
      simp only [Finset.prod_pow, hprod_pair u₂ w₂, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul]
      congr 1; ring
    rw [hP1, hP2, hP3, Nat.mul_assoc, ← mul_pow]
  rw [hcard, hprodB, ← Nat.mul_assoc] at hle
  exact hle

private lemma exists_nat_mul_modEq_one' {a m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    ∃ z : ℕ, a * z ≡ 1 [MOD m] := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm1
  · exact ⟨0, by simp [Nat.ModEq]⟩
  · refine ⟨(Nat.gcdA a m % (m : ℤ)).toNat, ?_⟩
    have hbez := Nat.gcd_eq_gcd_ab a m
    rw [hcop.gcd_eq_one] at hbez
    have hmodZ : ((a : ℤ) * (Nat.gcdA a m % (m : ℤ))) % (m : ℤ) = 1 % (m : ℤ) := by
      have h1 : ((a : ℤ) * Nat.gcdA a m) % (m : ℤ) = 1 % (m : ℤ) := by
        have hbez' : (1 : ℤ) = (a : ℤ) * a.gcdA m + (m : ℤ) * a.gcdB m := by simpa using hbez
        have heq : (a : ℤ) * Nat.gcdA a m = 1 + (-(Nat.gcdB a m)) * (m : ℤ) := by linarith
        rw [heq, Int.add_mul_emod_self_right]
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, h1]
    have hnn : 0 ≤ Nat.gcdA a m % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hcast : ((Int.toNat (Nat.gcdA a m % (m : ℤ)) : ℕ) : ℤ) = Nat.gcdA a m % (m : ℤ) :=
      Int.toNat_of_nonneg hnn
    have hnatZ : (((a * (Nat.gcdA a m % (m : ℤ)).toNat) % m : ℕ) : ℤ) = ((1 % m : ℕ) : ℤ) := by
      rw [Int.natCast_emod, Int.natCast_emod, Nat.cast_mul, hcast]
      simpa using hmodZ
    exact_mod_cast hnatZ

private lemma valExp_mul_ge' {p : ℕ} (h3 : 3 ≤ p) (r : ℕ) :
    (p - 2) * r ≤ (p - 1) * valExp p r := by
  unfold valExp
  have hpos : 0 < p - 1 := by omega
  have hdm := Nat.div_add_mod ((p - 2) * r + (p - 2)) (p - 1)
  have hmod := Nat.mod_lt ((p - 2) * r + (p - 2)) hpos
  omega

private lemma valExp_le_of_mul_le' {p r m : ℕ} (h3 : 3 ≤ p)
    (h : (p - 2) * r ≤ (p - 1) * m) : valExp p r ≤ m := by
  unfold valExp
  have hpos : 0 < p - 1 := by omega
  rw [Nat.div_le_iff_le_mul_add_pred hpos]
  omega

private lemma valExp_le_self' {p : ℕ} (h3 : 3 ≤ p) (r : ℕ) : valExp p r ≤ r :=
  valExp_le_of_mul_le' h3 (Nat.mul_le_mul_right r (by omega))

private lemma valExp_mul_sq_le' {p A T : ℕ} (h3 : 3 ≤ p) :
    valExp p (A * T * T) ≤ valExp p A * T * T := by
  apply valExp_le_of_mul_le' h3
  have h1 := valExp_mul_ge' h3 A
  have h2 := Nat.mul_le_mul_right (T * T) h1
  nlinarith

/-- **Theorem 2.3 (`padic_rational_two_log_grid_contradiction`):**
Rational-unit non-Archimedean interpolation-determinant criterion: if the zero-loss Leibniz
majorant is strictly smaller than `p ^ (valExp p ((J * L).choose 2 - L * J.choose 2))`, then
`¬ ((p : ℤ) ^ (valExp p (J * L)) ∣ u₁^b₁ w₂^b₂ - w₁^b₁ u₂^b₂)`. -/
theorem padic_rational_two_log_grid_contradiction
    {p J L R1 R2 b₁ b₂ u₁ w₁ u₂ w₂ : ℕ}
    (hp : IsPrime p) (h3 : 3 ≤ p)
    (hu₁ : 1 ≤ u₁) (hw₁ : 1 ≤ w₁) (hu₂ : 1 ≤ u₂) (hw₂ : 1 ≤ w₂)
    (hne₁ : u₁ ≠ w₁)
    (hpw₁ : ¬ (p ∣ w₁)) (hpw₂ : ¬ (p ∣ w₂))
    (hmod₁ : (p : ℤ) ∣ (u₁ : ℤ) - (w₁ : ℤ))
    (hmod₂ : (p : ℤ) ∣ (u₂ : ℤ) - (w₂ : ℤ))
    (hJ : 1 ≤ J) (hL : 1 ≤ L)
    (hcard : (J - 1) * L < R1 * R2)
    (hcop : Nat.Coprime b₁ b₂)
    (hside : (0 < b₁ ∧ R1 ≤ b₁) ∨ (0 < b₂ ∧ R2 ≤ b₂))
    (hbudget : (J * L).factorial *
        ((R1 + L + R2) * max b₁ b₂) ^ (L * J.choose 2) *
        ((u₁ * w₁) ^ (R1 + L) * (u₂ * w₂) ^ R2) ^ (J * L.choose 2) <
        p ^ (valExp p ((J * L).choose 2 - L * J.choose 2))) :
    ¬ ((p : ℤ) ^ (valExp p (J * L)) ∣
        (u₁ : ℤ) ^ b₁ * (w₂ : ℤ) ^ b₂ - (w₁ : ℤ) ^ b₁ * (u₂ : ℤ) ^ b₂) := by
  intro hdvd
  obtain ⟨e, hdet_ne⟩ := twoLog_rational_grid_minor hu₁ hw₁ hu₂ hw₂ hne₁ hcard hcop hside
  set V := valExp p (J * L)
  have hV_pos : 1 ≤ V := by
    have hJL : 1 ≤ J * L := Nat.mul_pos hJ hL
    have hve := valExp_mul_ge' h3 (J * L)
    have hprod : 1 ≤ (p - 2) * (J * L) := Nat.mul_pos (by omega) hJL
    by_contra h0
    have hz : V = 0 := by omega
    change (p - 2) * (J * L) ≤ (p - 1) * V at hve
    rw [hz, mul_zero] at hve; omega
  have hpV_pos : 0 < p ^ V := pow_pos (by omega) V
  have hcop_w1 : Nat.Coprime w₁ (p ^ V) := (hp.coprime_of_not_dvd hpw₁).symm.pow_right V
  have hcop_w2 : Nat.Coprime w₂ (p ^ V) := (hp.coprime_of_not_dvd hpw₂).symm.pow_right V
  obtain ⟨w₁i, hw₁i⟩ := exists_nat_mul_modEq_one' hpV_pos hcop_w1
  obtain ⟨w₂i, hw₂i⟩ := exists_nat_mul_modEq_one' hpV_pos hcop_w2
  have hw₁i_dvd : (p : ℤ) ^ V ∣ (w₁ : ℤ) * (w₁i : ℤ) - 1 := by
    have hd : ((p ^ V : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) - ((w₁ * w₁i : ℕ) : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hw₁i)
    simpa [Nat.cast_pow, Nat.cast_mul, neg_sub] using dvd_neg.mpr hd
  have hw₂i_dvd : (p : ℤ) ^ V ∣ (w₂ : ℤ) * (w₂i : ℤ) - 1 := by
    have hd : ((p ^ V : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) - ((w₂ * w₂i : ℕ) : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hw₂i)
    simpa [Nat.cast_pow, Nat.cast_mul, neg_sub] using dvd_neg.mpr hd
  have hp_dvd_pV : (p : ℤ) ∣ (p : ℤ) ^ V := by
    simpa using pow_dvd_pow (p : ℤ) hV_pos
  have hpw1i : ¬ (p ∣ w₁i) := by
    intro hd
    have h1 : (p : ℤ) ∣ (w₁ : ℤ) * (w₁i : ℤ) := dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hd) _
    have h2 : (p : ℤ) ∣ 1 := by
      have := Int.dvd_sub h1 (dvd_trans hp_dvd_pV hw₁i_dvd); simpa using this
    have := Int.le_of_dvd (by decide) h2; omega
  have hpw2i : ¬ (p ∣ w₂i) := by
    intro hd
    have h1 : (p : ℤ) ∣ (w₂ : ℤ) * (w₂i : ℤ) := dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hd) _
    have h2 : (p : ℤ) ∣ 1 := by
      have := Int.dvd_sub h1 (dvd_trans hp_dvd_pV hw₂i_dvd); simpa using this
    have := Int.le_of_dvd (by decide) h2; omega
  -- Construct integer principal units γ₁ = u₁ * w₁i ≡ 1 (mod p), γ₂ = u₂ * w₂i ≡ 1 (mod p)
  let γ₁ : ℤ := (u₁ : ℤ) * (w₁i : ℤ)
  let γ₂ : ℤ := (u₂ : ℤ) * (w₂i : ℤ)
  have hγ₁_mod : (p : ℤ) ∣ γ₁ - 1 := by
    have hid : γ₁ - 1 = ((u₁ : ℤ) - (w₁ : ℤ)) * (w₁i : ℤ) + ((w₁ : ℤ) * (w₁i : ℤ) - 1) := by
      dsimp [γ₁]; ring
    rw [hid]
    exact Int.dvd_add (dvd_mul_of_dvd_left hmod₁ _) (dvd_trans hp_dvd_pV hw₁i_dvd)
  have hγ₂_mod : (p : ℤ) ∣ γ₂ - 1 := by
    have hid : γ₂ - 1 = ((u₂ : ℤ) - (w₂ : ℤ)) * (w₂i : ℤ) + ((w₂ : ℤ) * (w₂i : ℤ) - 1) := by
      dsimp [γ₂]; ring
    rw [hid]
    exact Int.dvd_add (dvd_mul_of_dvd_left hmod₂ _) (dvd_trans hp_dvd_pV hw₂i_dvd)
  have hγ_dvd : (p : ℤ) ^ V ∣ γ₁ ^ b₁ - γ₂ ^ b₂ := by
    have hmul : (p : ℤ) ^ V ∣
        ((u₁ : ℤ) ^ b₁ * (w₂ : ℤ) ^ b₂ - (w₁ : ℤ) ^ b₁ * (u₂ : ℤ) ^ b₂) *
          ((w₁i : ℤ) ^ b₁ * (w₂i : ℤ) ^ b₂) := dvd_mul_of_dvd_left hdvd _
    have hw1p : (p : ℤ) ^ V ∣ ((w₁ : ℤ) * (w₁i : ℤ)) ^ b₁ - 1 :=
      dvd_trans hw₁i_dvd (by simpa only [one_pow] using sub_dvd_pow_sub_pow ((w₁ : ℤ) * (w₁i : ℤ)) (1 : ℤ) b₁)
    have hw2p : (p : ℤ) ^ V ∣ ((w₂ : ℤ) * (w₂i : ℤ)) ^ b₂ - 1 :=
      dvd_trans hw₂i_dvd (by simpa only [one_pow] using sub_dvd_pow_sub_pow ((w₂ : ℤ) * (w₂i : ℤ)) (1 : ℤ) b₂)
    have hid : γ₁ ^ b₁ - γ₂ ^ b₂ =
        ((u₁ : ℤ) ^ b₁ * (w₂ : ℤ) ^ b₂ - (w₁ : ℤ) ^ b₁ * (u₂ : ℤ) ^ b₂) *
          ((w₁i : ℤ) ^ b₁ * (w₂i : ℤ) ^ b₂) -
        γ₁ ^ b₁ * (((w₂ : ℤ) * (w₂i : ℤ)) ^ b₂ - 1) +
        γ₂ ^ b₂ * (((w₁ : ℤ) * (w₁i : ℤ)) ^ b₁ - 1) := by
      dsimp [γ₁, γ₂]; ring
    rw [hid]
    exact Int.dvd_add (Int.dvd_sub hmul (dvd_mul_of_dvd_right hw2p _))
      (dvd_mul_of_dvd_right hw1p _)
  obtain ⟨u0, hu0⟩ := exists_common_base_mod_pow hp hV_pos hγ₁_mod hγ₂_mod hcop hγ_dvd
  -- Reindex and column-scale M by unit inverses D_inv c so N ≡ x^d * (1 + p u)^x (mod p^V)!
  let eqv : Fin (J * L) ≃ Fin J × Fin L := finProdFinEquiv.symm
  let M0 := ratClearedMatrix J L R1 R2 b₁ b₂ u₁ w₁ u₂ w₂ e
  let M : Matrix (Fin (J * L)) (Fin (J * L)) ℤ := M0.submatrix eqv eqv
  have hdet_eq : M.det = M0.det := Matrix.det_submatrix_equiv_self eqv M0
  let Dinv (c : Fin (J * L)) : ℤ :=
    (w₁i : ℤ) ^ ((e (eqv c)).1.val * (L - 1)) * (w₂i : ℤ) ^ ((e (eqv c)).2.val * (L - 1))
  let Nmat : Matrix (Fin (J * L)) (Fin (J * L)) ℤ :=
    Matrix.of fun i c => M i c * Dinv c
  have hN_det : Nmat.det = M.det * ∏ c : Fin (J * L), Dinv c := by
    have hEq : Nmat = M * Matrix.diagonal Dinv := by
      ext i c; simp [Nmat, Matrix.mul_diagonal]
    rw [hEq, Matrix.det_mul, Matrix.det_diagonal]
  let d : Fin (J * L) → ℕ := fun i => (eqv i).1.val
  let j : Fin (J * L) → ℕ := fun i => (eqv i).2.val
  let x : Fin (J * L) → ℕ := fun c => (e (eqv c)).1.val * b₂ + (e (eqv c)).2.val * b₁
  have hex_u : ∀ k : ℕ, ∃ u : ℤ, (1 + (p : ℤ) * u0) ^ k = 1 + (p : ℤ) * u := by
    intro k
    have hd : (p : ℤ) ∣ (1 + (p : ℤ) * u0) ^ k - 1 := by
      have h1 : (p : ℤ) ∣ (1 + (p : ℤ) * u0) - 1 := by simp
      exact dvd_trans h1 (by simpa only [one_pow] using sub_dvd_pow_sub_pow (1 + (p : ℤ) * u0) 1 k)
    obtain ⟨u, hu⟩ := hd
    exact ⟨u, by linarith⟩
  let u : Fin (J * L) → ℤ := fun i => (hex_u (j i)).choose
  have hd_lt : ∀ i, d i < J * L := by
    intro i
    calc (eqv i).1.val < J := (eqv i).1.isLt
      _ = J * 1 := (mul_one J).symm
      _ ≤ J * L := Nat.mul_le_mul_left J hL
  have hN_congr : ∀ i c,
      (p : ℤ) ^ V ∣ Nmat i c - (x c : ℤ) ^ (d i) * (1 + (p : ℤ) * u i) ^ (x c) := by
    intro i c
    set r := (e (eqv c)).1.val
    set s := (e (eqv c)).2.val
    set jv := j i
    have hj_le : jv ≤ L - 1 := Nat.le_sub_one_of_lt (eqv i).2.isLt
    have hsplit : jv + (L - 1 - jv) = L - 1 := Nat.add_sub_of_le hj_le
    have hpowu : 1 + (p : ℤ) * u i = (1 + (p : ℤ) * u0) ^ jv := (hex_u jv).choose_spec.symm
    rw [hpowu, ← pow_mul, mul_comm jv (x c), pow_mul]
    have hN_eq : Nmat i c = (x c : ℤ) ^ (d i) *
        ((γ₁ ^ r * γ₂ ^ s) ^ jv *
          (((w₁ : ℤ) * (w₁i : ℤ)) ^ (r * (L - 1 - jv)) *
           ((w₂ : ℤ) * (w₂i : ℤ)) ^ (s * (L - 1 - jv)))) := by
      dsimp [Nmat, M, M0, ratClearedMatrix, Dinv, γ₁, γ₂, x, d, jv, j, r, s]
      have h1 : (w₁i : ℤ) ^ ((e (eqv c)).1.val * (L - 1)) =
          (w₁i : ℤ) ^ ((e (eqv c)).1.val * (eqv i).2.val) *
          (w₁i : ℤ) ^ ((e (eqv c)).1.val * (L - 1 - (eqv i).2.val)) := by
        rw [← pow_add, ← Nat.mul_add, hsplit]
      have h2 : (w₂i : ℤ) ^ ((e (eqv c)).2.val * (L - 1)) =
          (w₂i : ℤ) ^ ((e (eqv c)).2.val * (eqv i).2.val) *
          (w₂i : ℤ) ^ ((e (eqv c)).2.val * (L - 1 - (eqv i).2.val)) := by
        rw [← pow_add, ← Nat.mul_add, hsplit]
      rw [h1, h2]
      simp only [mul_pow, ← pow_mul]
      ring
    rw [hN_eq, ← mul_sub]
    apply dvd_mul_of_dvd_right
    have hw1_one : (p : ℤ) ^ V ∣ ((w₁ : ℤ) * (w₁i : ℤ)) ^ (r * (L - 1 - jv)) - 1 :=
      dvd_trans hw₁i_dvd (by simpa only [one_pow] using sub_dvd_pow_sub_pow ((w₁ : ℤ) * (w₁i : ℤ)) (1 : ℤ) _)
    have hw2_one : (p : ℤ) ^ V ∣ ((w₂ : ℤ) * (w₂i : ℤ)) ^ (s * (L - 1 - jv)) - 1 :=
      dvd_trans hw₂i_dvd (by simpa only [one_pow] using sub_dvd_pow_sub_pow ((w₂ : ℤ) * (w₂i : ℤ)) (1 : ℤ) _)
    have hw12_one : (p : ℤ) ^ V ∣
        ((w₁ : ℤ) * (w₁i : ℤ)) ^ (r * (L - 1 - jv)) *
          ((w₂ : ℤ) * (w₂i : ℤ)) ^ (s * (L - 1 - jv)) - 1 := by
      have hid : ((w₁ : ℤ) * (w₁i : ℤ)) ^ (r * (L - 1 - jv)) *
            ((w₂ : ℤ) * (w₂i : ℤ)) ^ (s * (L - 1 - jv)) - 1 =
          (((w₁ : ℤ) * (w₁i : ℤ)) ^ (r * (L - 1 - jv)) - 1) *
            ((w₂ : ℤ) * (w₂i : ℤ)) ^ (s * (L - 1 - jv)) +
          (((w₂ : ℤ) * (w₂i : ℤ)) ^ (s * (L - 1 - jv)) - 1) := by ring
      rw [hid]
      exact Int.dvd_add (dvd_mul_of_dvd_left hw1_one _) hw2_one
    have hγ_u : (p : ℤ) ^ V ∣ (γ₁ ^ r * γ₂ ^ s) ^ jv - ((1 + (p : ℤ) * u0) ^ (x c)) ^ jv :=
      dvd_trans (hu0 r s) (sub_dvd_pow_sub_pow _ _ jv)
    have hid : (γ₁ ^ r * γ₂ ^ s) ^ jv *
          (((w₁ : ℤ) * (w₁i : ℤ)) ^ (r * (L - 1 - jv)) *
           ((w₂ : ℤ) * (w₂i : ℤ)) ^ (s * (L - 1 - jv))) -
        ((1 + (p : ℤ) * u0) ^ (x c)) ^ jv =
        (γ₁ ^ r * γ₂ ^ s) ^ jv *
          (((w₁ : ℤ) * (w₁i : ℤ)) ^ (r * (L - 1 - jv)) *
           ((w₂ : ℤ) * (w₂i : ℤ)) ^ (s * (L - 1 - jv)) - 1) +
        ((γ₁ ^ r * γ₂ ^ s) ^ jv - ((1 + (p : ℤ) * u0) ^ (x c)) ^ jv) := by ring
    rw [hid]
    exact Int.dvd_add (dvd_mul_of_dvd_right hw12_one _) hγ_u
  have hdet_dvd := padic_exp_poly_det_dvd hp h3 d x u Nmat hd_lt le_rfl hN_congr
  have hsum_d : ∑ i : Fin (J * L), d i = L * J.choose 2 := by
    change ∑ i : Fin (J * L), (eqv i).1.val = L * J.choose 2
    rw [Equiv.sum_comp eqv (fun q : Fin J × Fin L => q.1.val), Fintype.sum_prod_type]
    have hsumJ : ∑ a : Fin J, a.val = J.choose 2 := by
      simpa only [id_eq, Finset.sum_range_id, Nat.choose_two_right] using
        (Finset.sum_range (n := J) id).symm
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← Finset.mul_sum, hsumJ]
  rw [hsum_d, hN_det, hdet_eq] at hdet_dvd
  -- Cancel ∏ c, Dinv c (coprime to p) from (p : ℤ)^E_min ∣ M0.det * ∏ c, Dinv c
  have hprod_not_dvd : ¬ (p ∣ (∏ c : Fin (J * L), Dinv c).natAbs) := by
    have hnp : Nat.Prime p := isPrime_to_natPrime' hp
    rw [Int.natAbs_prod]
    intro hd
    have hmem : ∀ s : Finset (Fin (J * L)), p ∣ ∏ c ∈ s, (Dinv c).natAbs →
        ∃ c ∈ s, p ∣ (Dinv c).natAbs := by
      intro s
      induction s using Finset.induction with
      | empty => intro h1; simp at h1; exact absurd h1 hnp.ne_one
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        intro hmul
        rcases hnp.dvd_mul.mp hmul with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · obtain ⟨c, hc, hpc⟩ := ih h2
          exact ⟨c, Finset.mem_insert_of_mem hc, hpc⟩
    obtain ⟨c, _, hpc⟩ := hmem Finset.univ hd
    dsimp [Dinv] at hpc
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at hpc
    rcases hnp.dvd_mul.mp hpc with h1 | h2
    · exact hpw1i (hnp.dvd_of_dvd_pow h1)
    · exact hpw2i (hnp.dvd_of_dvd_pow h2)
  have hdvd_nat : p ^ (valExp p ((J * L).choose 2 - L * J.choose 2)) ∣ M0.det.natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdet_dvd
    rw [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul] at h1
    exact ((hp.coprime_of_not_dvd hprod_not_dvd).pow_left _).dvd_of_dvd_mul_right h1
  have hlower : p ^ (valExp p ((J * L).choose 2 - L * J.choose 2)) ≤ M0.det.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_ne) hdvd_nat
  have hupper := padic_rational_grid_leibniz_upper (b₁ := b₁) (b₂ := b₂) hu₁ hw₁ hu₂ hw₂ e
  exact not_lt_of_ge (hlower.trans hupper) hbudget

private lemma linear_le_pow_of_base' {p A m0 : ℕ} (hp : 2 ≤ p) (hbase : A * (m0 + 1) ≤ p ^ m0) :
    ∀ m : ℕ, m0 ≤ m → A * (m + 1) ≤ p ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    have hstep : A * (k + 2) ≤ 2 * (A * (k + 1)) := by nlinarith
    calc A * (k + 2) ≤ 2 * (A * (k + 1)) := hstep
      _ ≤ p * p ^ k := Nat.mul_le_mul hp ih
      _ = p ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma quad_le_pow_of_base' {p A t0 : ℕ} (hp : 4 ≤ p) (ht0 : 1 ≤ t0)
    (hbase : A * t0 * t0 ≤ p ^ t0) :
    ∀ t : ℕ, t0 ≤ t → A * t * t ≤ p ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    have hk1 : 1 ≤ k := le_trans ht0 hk
    have hstep : A * (k + 1) * (k + 1) ≤ 4 * (A * k * k) := by
      have hk2 : (k + 1) * (k + 1) ≤ 4 * (k * k) := by nlinarith only [hk1]
      calc A * (k + 1) * (k + 1) = A * ((k + 1) * (k + 1)) := by ring
        _ ≤ A * (4 * (k * k)) := Nat.mul_le_mul_left A hk2
        _ = 4 * (A * k * k) := by ring
    calc A * (k + 1) * (k + 1) ≤ 4 * (A * k * k) := hstep
      _ ≤ p * p ^ k := Nat.mul_le_mul hp ih
      _ = p ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma choose_two_sub_identity' (J L : ℕ) (hJ : 1 ≤ J) (hL : 1 ≤ L) :
    2 * ((J * L).choose 2 - L * J.choose 2) = J * L * (J * L - J) := by
  have h1 : 2 * (J * L).choose 2 = J * L * (J * L - 1) := by
    rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel]
    exact Nat.even_mul_pred_self (J * L) |>.two_dvd
  have h2 : 2 * J.choose 2 = J * (J - 1) := by
    rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel]
    exact Nat.even_mul_pred_self J |>.two_dvd
  have hle_prod : L * (J * (J - 1)) ≤ J * L * (J * L - 1) := by
    have hJL : J ≤ J * L := Nat.le_mul_of_pos_right J hL
    have hpred : J - 1 ≤ J * L - 1 := by omega
    calc L * (J * (J - 1)) = J * L * (J - 1) := by ring
      _ ≤ J * L * (J * L - 1) := Nat.mul_le_mul_left (J * L) hpred
  have hle : L * J.choose 2 ≤ (J * L).choose 2 := by
    have : 2 * (L * J.choose 2) ≤ 2 * (J * L).choose 2 := by
      rw [show 2 * (L * J.choose 2) = L * (2 * J.choose 2) by ring, h2, h1]
      exact hle_prod
    omega
  rw [Nat.mul_sub_left_distrib, h1, show 2 * (L * J.choose 2) = L * (2 * J.choose 2) by ring, h2]
  have hJL : J ≤ J * L := Nat.le_mul_of_pos_right J hL
  have hJL1 : 1 ≤ J * L := Nat.mul_pos hJ hL
  zify [hle_prod, hJL, hJL1, hJ]
  ring

/-- **Theorem 2.4 (`padic_baker_rational_units`):**
Parametric `p`-adic Baker engine for rational principal units `u₁/w₁ ≠ 1, u₂/w₂` (`p ∣ u_i - w_i`),
with sharpened symmetric small-exponent criterion `cR1 * h₁ + cR2 * h₂ + d ≤ d * (valExp p (cJ * cL) + 1) * t₀`
(avoiding any skew blowup `max(cR1, cR2) * max(h₁, h₂)` when `h₂ ≫ h₁`)! -/
theorem padic_baker_rational_units
    {p d h₁ h₂ cL cJ cR1 cR2 q_b t₀ u₁ w₁ u₂ w₂ : ℕ}
    (hp : IsPrime p) (h5 : 5 ≤ p)
    (hu₁ : 1 ≤ u₁) (hw₁ : 1 ≤ w₁) (hu₂ : 1 ≤ u₂) (hw₂ : 1 ≤ w₂)
    (hne₁ : u₁ ≠ w₁)
    (hpw₁ : ¬ (p ∣ w₁)) (hpw₂ : ¬ (p ∣ w₂))
    (hmod₁ : (p : ℤ) ∣ (u₁ : ℤ) - (w₁ : ℤ))
    (hmod₂ : (p : ℤ) ∣ (u₂ : ℤ) - (w₂ : ℤ))
    (hd : 1 ≤ d) (hcL : 1 ≤ cL) (hcJ : 2 ≤ cJ) (hqb : 1 ≤ q_b)
    (ht0_ge : q_b ≤ t₀)
    (hgrid : cJ * cL ≤ cR1 * cR2)
    (hh₁ : (u₁ * w₁) ^ d ≤ p ^ h₁) (hh₂ : (u₂ * w₂) ^ d ≤ p ^ h₂)
    (hb_base : (cR1 + cL + cR2) * q_b * (t₀ / q_b + 1) ≤ p ^ (t₀ / q_b))
    (ha_base : cJ * cL * t₀ * t₀ ≤ p ^ t₀)
    (hpoly :
      2 * (p - 1) * q_b * d + (p - 2) * q_b * d * cJ +
        ((p - 1) * d * (q_b + 1) * cJ +
          (p - 1) * q_b * ((cR1 + cL) * h₁ + cR2 * h₂) * cL) * t₀ ≤
        (p - 2) * q_b * d * cJ * cL * t₀)
    (hsmall : cR1 * h₁ + cR2 * h₂ + d ≤ d * (valExp p (cJ * cL) + 1) * t₀)
    (b₁ b₂ : ℕ) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) :
    padicValInt p ((u₁ : ℤ) ^ b₁ * (w₂ : ℤ) ^ b₂ - (w₁ : ℤ) ^ b₁ * (u₂ : ℤ) ^ b₂) ≤
      (valExp p (cJ * cL) + 1) * (max (Nat.log p (max b₁ b₂) + 1) t₀) ^ 2 := by
  have h3 : 3 ≤ p := by omega
  have hp0 : 0 < p := by omega
  have ht0_pos : 1 ≤ t₀ := le_trans hqb ht0_ge
  by_cases heq0 : (u₁ : ℤ) ^ b₁ * (w₂ : ℤ) ^ b₂ - (w₁ : ℤ) ^ b₁ * (u₂ : ℤ) ^ b₂ = 0
  · rw [heq0, padicValInt_zero]; exact Nat.zero_le _
  obtain ⟨g, b₁', b₂', hg_pos, hcop, hb₁_eq, hb₂_eq⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b₂ hb₁)
  have hb₁'_pos : 1 ≤ b₁' := by
    by_contra h0; push Not at h0
    have hz : b₁' = 0 := by omega
    rw [hz, zero_mul] at hb₁_eq; omega
  have hb₂'_pos : 1 ≤ b₂' := by
    by_contra h0; push Not at h0
    have hz : b₂' = 0 := by omega
    rw [hz, zero_mul] at hb₂_eq; omega
  let A : ℤ := (u₁ : ℤ) ^ b₁' * (w₂ : ℤ) ^ b₂'
  let C : ℤ := (w₁ : ℤ) ^ b₁' * (u₂ : ℤ) ^ b₂'
  have hpow_rew : (u₁ : ℤ) ^ b₁ * (w₂ : ℤ) ^ b₂ - (w₁ : ℤ) ^ b₁ * (u₂ : ℤ) ^ b₂ = A ^ g - C ^ g := by
    dsimp [A, C]
    rw [hb₁_eq, hb₂_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  have hne_prim : A ≠ C := by
    intro h; apply heq0; rw [hpow_rew, h, sub_self]
  have hdvd_prim : (p : ℤ) ∣ A - C := by
    have h1 : (p : ℤ) ∣ (u₁ : ℤ) ^ b₁' - (w₁ : ℤ) ^ b₁' :=
      dvd_trans hmod₁ (sub_dvd_pow_sub_pow _ _ b₁')
    have h2 : (p : ℤ) ∣ (w₂ : ℤ) ^ b₂' - (u₂ : ℤ) ^ b₂' :=
      dvd_trans (by simpa only [neg_sub] using dvd_neg.mpr hmod₂) (sub_dvd_pow_sub_pow _ _ b₂')
    have hid : A - C = ((u₁ : ℤ) ^ b₁' - (w₁ : ℤ) ^ b₁') * (w₂ : ℤ) ^ b₂' +
        (w₁ : ℤ) ^ b₁' * ((w₂ : ℤ) ^ b₂' - (u₂ : ℤ) ^ b₂') := by dsimp [A, C]; ring
    rw [hid]
    exact Int.dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
  have hndvd_A : ¬ ((p : ℤ) ∣ A) := by
    have hpu₁ : ¬ (p ∣ u₁) := by
      intro hd
      have h1 : (p : ℤ) ∣ (w₁ : ℤ) := by
        have := Int.dvd_sub (Int.ofNat_dvd.mpr hd) hmod₁; simpa using this
      exact hpw₁ (Int.ofNat_dvd.mp h1)
    intro hd
    have hnat : p ∣ u₁ ^ b₁' * w₂ ^ b₂' := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hd
      simpa only [A, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using h1
    have hnp : Nat.Prime p := isPrime_to_natPrime' hp
    rcases hnp.dvd_mul.mp hnat with h1 | h2
    · exact hpu₁ (hnp.dvd_of_dvd_pow h1)
    · exact hpw₂ (hnp.dvd_of_dvd_pow h2)
  have hlte : padicValInt p ((u₁ : ℤ) ^ b₁ * (w₂ : ℤ) ^ b₂ - (w₁ : ℤ) ^ b₁ * (u₂ : ℤ) ^ b₂) =
      padicValInt p (A - C) + padicVal p g := by
    rw [hpow_rew]
    exact lte_odd_prime_sub_int hp h3 hne_prim hg_pos hdvd_prim hndvd_A
  set B := max b₁ b₂
  set B' := max b₁' b₂'
  have hB'_le : B' ≤ B := max_le_max (hb₁_eq ▸ Nat.le_mul_of_pos_right b₁' hg_pos)
    (hb₂_eq ▸ Nat.le_mul_of_pos_right b₂' hg_pos)
  set T := max (Nat.log p B + 1) t₀
  have hT_ge_t0 : t₀ ≤ T := le_max_right _ _
  have hT_pos : 1 ≤ T := le_trans ht0_pos hT_ge_t0
  have hB_lt_pT : B < p ^ T := by
    calc B < p ^ (Nat.log p B + 1) := Nat.lt_pow_succ_log_self hp.1 B
      _ ≤ p ^ T := Nat.pow_le_pow_right hp0 (le_max_left _ _)
  have hB'_lt_pT : B' < p ^ T := lt_of_le_of_lt hB'_le hB_lt_pT
  have hvg_lt_T : padicVal p g < T := by
    have hg_le_B : g ≤ B := le_trans (hb₁_eq ▸ Nat.le_mul_of_pos_left g hb₁'_pos) (le_max_left _ _)
    have hpow_g : p ^ padicVal p g ≤ g := Nat.le_of_dvd hg_pos (pow_padicVal_dvd hp.1 g)
    exact (Nat.pow_lt_pow_iff_right hp.1).mp (lt_of_le_of_lt (hpow_g.trans hg_le_B) hB_lt_pT)
  let J := cJ * T
  let L := cL * T
  let R1 := cR1 * T
  let R2 := cR2 * T
  by_cases hside : R1 ≤ b₁' ∨ R2 ≤ b₂'
  · -- Large branch: run padic_rational_two_log_grid_contradiction!
    have hside' : (0 < b₁' ∧ R1 ≤ b₁') ∨ (0 < b₂' ∧ R2 ≤ b₂') := by
      rcases hside with h1 | h2
      · exact Or.inl ⟨hb₁'_pos, h1⟩
      · exact Or.inr ⟨hb₂'_pos, h2⟩
    have hJ1 : 1 ≤ J := Nat.mul_pos (by omega) hT_pos
    have hL1 : 1 ≤ L := Nat.mul_pos hcL hT_pos
    have hcard : (J - 1) * L < R1 * R2 := by
      have hJL_le : J * L ≤ R1 * R2 := by
        dsimp [J, L, R1, R2]
        have h1 : cJ * T * (cL * T) = (cJ * cL) * (T * T) := by ring
        have h2 : cR1 * T * (cR2 * T) = (cR1 * cR2) * (T * T) := by ring
        have h3 := Nat.mul_le_mul_right (T * T) hgrid
        linarith only [h1, h2, h3]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : J - 1 < J) hL1) hJL_le
    have hbudget : (J * L).factorial *
        ((R1 + L + R2) * B') ^ (L * J.choose 2) *
        ((u₁ * w₁) ^ (R1 + L) * (u₂ * w₂) ^ R2) ^ (J * L.choose 2) <
        p ^ (valExp p ((J * L).choose 2 - L * J.choose 2)) := by
      have hN_le : J * L ≤ p ^ T := by
        have h := quad_le_pow_of_base' (by omega : 4 ≤ p) ht0_pos ha_base T hT_ge_t0
        have heq : J * L = cJ * cL * T * T := by dsimp [J, L]; ring
        rwa [heq]
      have hfac_le : (J * L).factorial ≤ p ^ (T * (J * L)) := by
        calc (J * L).factorial ≤ (J * L) ^ (J * L) := Nat.factorial_le_pow (J * L)
          _ ≤ (p ^ T) ^ (J * L) := Nat.pow_le_pow_left hN_le _
          _ = p ^ (T * (J * L)) := (pow_mul _ _ _).symm
      have hR_le : R1 + L + R2 ≤ p ^ (T / q_b) := by
        have hm_ge : t₀ / q_b ≤ T / q_b := Nat.div_le_div_right hT_ge_t0
        have hlin := linear_le_pow_of_base' hp.1 hb_base (T / q_b) hm_ge
        have hT_le : T ≤ q_b * (T / q_b + 1) := by
          have h1 := Nat.div_add_mod T q_b
          have h2 := Nat.mod_lt T (by omega : 0 < q_b)
          rw [Nat.mul_add, mul_one]
          omega
        have hSR : R1 + L + R2 = (cR1 + cL + cR2) * T := by dsimp [R1, L, R2]; ring
        rw [hSR]
        calc (cR1 + cL + cR2) * T
            ≤ (cR1 + cL + cR2) * (q_b * (T / q_b + 1)) := Nat.mul_le_mul_left _ hT_le
          _ = (cR1 + cL + cR2) * q_b * (T / q_b + 1) := by ring
          _ ≤ p ^ (T / q_b) := hlin
      have hX_lt : (R1 + L + R2) * B' < p ^ (T + T / q_b) := by
        have hR_pos : 0 < R1 + L + R2 := by dsimp [R1, L, R2]; omega
        calc (R1 + L + R2) * B'
            < (R1 + L + R2) * p ^ T := Nat.mul_lt_mul_of_pos_left hB'_lt_pT hR_pos
          _ ≤ p ^ (T / q_b) * p ^ T := Nat.mul_le_mul_right _ hR_le
          _ = p ^ (T + T / q_b) := by rw [← pow_add, add_comm]
      have hJ2_pos : 0 < L * J.choose 2 := by
        have hJ2 : 2 ≤ J := le_trans hcJ (Nat.le_mul_of_pos_right cJ hT_pos)
        have hc2 : 1 ≤ J.choose 2 := by
          rw [Nat.choose_two_right]
          have hpred : 1 ≤ J - 1 := by omega
          exact Nat.div_pos (by nlinarith only [hJ2, hpred]) (by decide)
        exact Nat.mul_pos hL1 hc2
      have hLHS_lt :
          ((J * L).factorial * ((R1 + L + R2) * B') ^ (L * J.choose 2) *
            ((u₁ * w₁) ^ (R1 + L) * (u₂ * w₂) ^ R2) ^ (J * L.choose 2)) ^ d <
          p ^ (d * (T * (J * L)) + d * ((T + T / q_b) * (L * J.choose 2)) +
            ((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2)) := by
        rw [mul_pow, mul_pow]
        have h1 : (J * L).factorial ^ d ≤ p ^ (d * (T * (J * L))) := by
          calc (J * L).factorial ^ d ≤ (p ^ (T * (J * L))) ^ d := Nat.pow_le_pow_left hfac_le d
            _ = p ^ (d * (T * (J * L))) := by rw [← pow_mul, mul_comm]
        have h2 : (((R1 + L + R2) * B') ^ (L * J.choose 2)) ^ d <
            p ^ (d * ((T + T / q_b) * (L * J.choose 2))) := by
          have hpow := Nat.pow_lt_pow_left hX_lt (Nat.ne_of_gt hJ2_pos)
          have hpowd := Nat.pow_lt_pow_left hpow (Nat.ne_of_gt hd)
          calc (((R1 + L + R2) * B') ^ (L * J.choose 2)) ^ d
              < ((p ^ (T + T / q_b)) ^ (L * J.choose 2)) ^ d := hpowd
            _ = p ^ (d * ((T + T / q_b) * (L * J.choose 2))) := by
                rw [← pow_mul, ← pow_mul]; congr 1; ring
        have h3p : (((u₁ * w₁) ^ (R1 + L) * (u₂ * w₂) ^ R2) ^ (J * L.choose 2)) ^ d ≤
            p ^ (((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2)) := by
          have hbase_le : ((u₁ * w₁) ^ (R1 + L) * (u₂ * w₂) ^ R2) ^ d ≤
              p ^ ((R1 + L) * h₁ + R2 * h₂) := by
            rw [mul_pow]
            have ha1 : ((u₁ * w₁) ^ (R1 + L)) ^ d ≤ p ^ ((R1 + L) * h₁) := by
              rw [← pow_mul, mul_comm (R1 + L) d, pow_mul]
              calc ((u₁ * w₁) ^ d) ^ (R1 + L) ≤ (p ^ h₁) ^ (R1 + L) := Nat.pow_le_pow_left hh₁ _
                _ = p ^ ((R1 + L) * h₁) := by rw [← pow_mul, mul_comm]
            have ha2 : ((u₂ * w₂) ^ R2) ^ d ≤ p ^ (R2 * h₂) := by
              rw [← pow_mul, mul_comm R2 d, pow_mul]
              calc ((u₂ * w₂) ^ d) ^ R2 ≤ (p ^ h₂) ^ R2 := Nat.pow_le_pow_left hh₂ _
                _ = p ^ (R2 * h₂) := by rw [← pow_mul, mul_comm]
            calc ((u₁ * w₁) ^ (R1 + L)) ^ d * ((u₂ * w₂) ^ R2) ^ d
                ≤ p ^ ((R1 + L) * h₁) * p ^ (R2 * h₂) := Nat.mul_le_mul ha1 ha2
              _ = p ^ ((R1 + L) * h₁ + R2 * h₂) := (pow_add _ _ _).symm
          calc (((u₁ * w₁) ^ (R1 + L) * (u₂ * w₂) ^ R2) ^ (J * L.choose 2)) ^ d
              = (((u₁ * w₁) ^ (R1 + L) * (u₂ * w₂) ^ R2) ^ d) ^ (J * L.choose 2) := by
                rw [← pow_mul, ← pow_mul]; congr 1; ring
            _ ≤ (p ^ ((R1 + L) * h₁ + R2 * h₂)) ^ (J * L.choose 2) := Nat.pow_le_pow_left hbase_le _
            _ = p ^ (((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2)) := (pow_mul _ _ _).symm
        have h1_pos : 0 < (J * L).factorial ^ d := pow_pos (Nat.factorial_pos _) d
        have h3_pos : 0 < (((u₁ * w₁) ^ (R1 + L) * (u₂ * w₂) ^ R2) ^ (J * L.choose 2)) ^ d :=
          pow_pos (pow_pos (Nat.mul_pos (pow_pos (Nat.mul_pos hu₁ hw₁) _)
            (pow_pos (Nat.mul_pos hu₂ hw₂) _)) _) _
        have h12 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h2 h1_pos) (Nat.mul_le_mul_right _ h1)
        have h123 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h12 h3_pos)
          (Nat.mul_le_mul_left _ h3p)
        simpa only [pow_add] using h123
      have hexp_le :
          d * (T * (J * L)) + d * ((T + T / q_b) * (L * J.choose 2)) +
            ((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2) ≤
          d * valExp p ((J * L).choose 2 - L * J.choose 2) := by
        suffices hs : 2 * (p - 1) * q_b *
            (d * (T * (J * L)) + d * ((T + T / q_b) * (L * J.choose 2)) +
              ((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2)) ≤
            2 * (p - 1) * q_b * (d * valExp p ((J * L).choose 2 - L * J.choose 2)) by
          exact Nat.le_of_mul_le_mul_left hs (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hqb)
        have hve := valExp_mul_ge' h3 ((J * L).choose 2 - L * J.choose 2)
        have hsub_id := choose_two_sub_identity' J L hJ1 hL1
        have hRHS_ge : (p - 2) * q_b * d * (J * L * (J * L - J)) ≤
            2 * (p - 1) * q_b * (d * valExp p ((J * L).choose 2 - L * J.choose 2)) := by
          have h1 : (p - 2) * (2 * ((J * L).choose 2 - L * J.choose 2)) ≤
              (p - 1) * (2 * valExp p ((J * L).choose 2 - L * J.choose 2)) := by
            have hve2 := Nat.mul_le_mul_left 2 hve; linarith only [hve2]
          rw [hsub_id] at h1
          have h2 := Nat.mul_le_mul_left (q_b * d) h1; linarith only [h2]
        have hJ2_le : 2 * J.choose 2 ≤ J * J := by
          rw [Nat.choose_two_right]
          exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left J (Nat.sub_le J 1))
        have hL2_le : 2 * L.choose 2 ≤ L * L := by
          rw [Nat.choose_two_right]
          exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left L (Nat.sub_le L 1))
        have hTqb : q_b * (T + T / q_b) ≤ (q_b + 1) * T := by
          have h1 : q_b * (T / q_b) ≤ T := Nat.mul_div_le T q_b; linarith only [h1]
        have hLHS_le :
            2 * (p - 1) * q_b *
              (d * (T * (J * L)) + d * ((T + T / q_b) * (L * J.choose 2)) +
                ((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2)) ≤
            (J * L) * (2 * (p - 1) * q_b * d * T +
              (p - 1) * d * (q_b + 1) * T * J +
              (p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L) := by
          have ha : 2 * (p - 1) * q_b * (d * (T * (J * L))) =
              (J * L) * (2 * (p - 1) * q_b * d * T) := by ring
          have hb : 2 * (p - 1) * q_b * (d * ((T + T / q_b) * (L * J.choose 2))) ≤
              (J * L) * ((p - 1) * d * (q_b + 1) * T * J) := by
            have h1 : 2 * (L * J.choose 2) ≤ L * (J * J) := by
              calc 2 * (L * J.choose 2) = L * (2 * J.choose 2) := by ring
                _ ≤ L * (J * J) := Nat.mul_le_mul_left L hJ2_le
            have h3m := Nat.mul_le_mul_left ((p - 1) * d) (Nat.mul_le_mul hTqb h1)
            calc 2 * (p - 1) * q_b * (d * ((T + T / q_b) * (L * J.choose 2)))
                = (p - 1) * d * (q_b * (T + T / q_b) * (2 * (L * J.choose 2))) := by ring
              _ ≤ (p - 1) * d * ((q_b + 1) * T * (L * (J * J))) := h3m
              _ = (J * L) * ((p - 1) * d * (q_b + 1) * T * J) := by ring
          have hc : 2 * (p - 1) * q_b * (((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2)) ≤
              (J * L) * ((p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L) := by
            have h1 : 2 * (J * L.choose 2) ≤ J * (L * L) := by
              calc 2 * (J * L.choose 2) = J * (2 * L.choose 2) := by ring
                _ ≤ J * (L * L) := Nat.mul_le_mul_left J hL2_le
            have h2 := Nat.mul_le_mul_left ((p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂)) h1
            calc 2 * (p - 1) * q_b * (((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2))
                = (p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * (2 * (J * L.choose 2)) := by ring
              _ ≤ (p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * (J * (L * L)) := h2
              _ = (J * L) * ((p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L) := by ring
          calc 2 * (p - 1) * q_b *
                (d * (T * (J * L)) + d * ((T + T / q_b) * (L * J.choose 2)) +
                  ((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2))
              = 2 * (p - 1) * q_b * (d * (T * (J * L))) +
                2 * (p - 1) * q_b * (d * ((T + T / q_b) * (L * J.choose 2))) +
                2 * (p - 1) * q_b * (((R1 + L) * h₁ + R2 * h₂) * (J * L.choose 2)) := by ring
            _ ≤ (J * L) * (2 * (p - 1) * q_b * d * T) +
                (J * L) * ((p - 1) * d * (q_b + 1) * T * J) +
                (J * L) * ((p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L) :=
                Nat.add_le_add (Nat.add_le_add ha.le hb) hc
            _ = (J * L) * (2 * (p - 1) * q_b * d * T +
                (p - 1) * d * (q_b + 1) * T * J +
                (p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L) := by ring
        have hinner :
            2 * (p - 1) * q_b * d * T +
              (p - 1) * d * (q_b + 1) * T * J +
              (p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L ≤
            (p - 2) * q_b * d * (J * L - J) := by
          have hJ_le_JL : J ≤ J * L := Nat.le_mul_of_pos_right J hL1
          have hsub : (p - 2) * q_b * d * (J * L - J) + (p - 2) * q_b * d * J =
              (p - 2) * q_b * d * (J * L) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hJ_le_JL]
          suffices hsum_in :
              (2 * (p - 1) * q_b * d + (p - 2) * q_b * d * cJ) * T +
                ((p - 1) * d * (q_b + 1) * cJ +
                  (p - 1) * q_b * ((cR1 + cL) * h₁ + cR2 * h₂) * cL) * (T * T) ≤
              (p - 2) * q_b * d * cJ * cL * (T * T) by
            have hL_eq : 2 * (p - 1) * q_b * d * T +
                (p - 1) * d * (q_b + 1) * T * J +
                (p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L + (p - 2) * q_b * d * J =
                (2 * (p - 1) * q_b * d + (p - 2) * q_b * d * cJ) * T +
                  ((p - 1) * d * (q_b + 1) * cJ +
                    (p - 1) * q_b * ((cR1 + cL) * h₁ + cR2 * h₂) * cL) * (T * T) := by
              dsimp [J, L, R1, R2]; ring
            have hR_eq : (p - 2) * q_b * d * (J * L) = (p - 2) * q_b * d * cJ * cL * (T * T) := by
              dsimp [J, L]; ring
            omega
          set A1 := 2 * (p - 1) * q_b * d + (p - 2) * q_b * d * cJ
          set A2 := (p - 1) * d * (q_b + 1) * cJ +
            (p - 1) * q_b * ((cR1 + cL) * h₁ + cR2 * h₂) * cL
          set B2 := (p - 2) * q_b * d * cJ * cL
          have hA2_le_B2 : A2 ≤ B2 :=
            Nat.le_of_mul_le_mul_right (by linarith only [hpoly] : A2 * t₀ ≤ B2 * t₀) ht0_pos
          have hgap : A1 ≤ (B2 - A2) * t₀ := by
            have h1 : A2 * t₀ + (B2 - A2) * t₀ = B2 * t₀ := by
              rw [← Nat.add_mul, Nat.add_sub_of_le hA2_le_B2]
            omega
          have hgapT : A1 * T ≤ (B2 - A2) * (T * T) := by
            calc A1 * T ≤ ((B2 - A2) * t₀) * T := Nat.mul_le_mul_right T hgap
              _ ≤ ((B2 - A2) * T) * T := Nat.mul_le_mul_right T (Nat.mul_le_mul_left _ hT_ge_t0)
              _ = (B2 - A2) * (T * T) := by ring
          have hsplit2 : A2 * (T * T) + (B2 - A2) * (T * T) = B2 * (T * T) := by
            rw [← Nat.add_mul, Nat.add_sub_of_le hA2_le_B2]
          omega
        have hmid : (J * L) * (2 * (p - 1) * q_b * d * T +
              (p - 1) * d * (q_b + 1) * T * J +
              (p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L) ≤
            (p - 2) * q_b * d * (J * L * (J * L - J)) := by
          have h1 := Nat.mul_le_mul_left (J * L) hinner
          calc (J * L) * (2 * (p - 1) * q_b * d * T +
                (p - 1) * d * (q_b + 1) * T * J +
                (p - 1) * q_b * ((R1 + L) * h₁ + R2 * h₂) * L)
              ≤ (J * L) * ((p - 2) * q_b * d * (J * L - J)) := h1
            _ = (p - 2) * q_b * d * (J * L * (J * L - J)) := by ring
        exact (hLHS_le.trans hmid).trans hRHS_ge
      have hpow_d_lt :
          ((J * L).factorial * ((R1 + L + R2) * B') ^ (L * J.choose 2) *
            ((u₁ * w₁) ^ (R1 + L) * (u₂ * w₂) ^ R2) ^ (J * L.choose 2)) ^ d <
          (p ^ (valExp p ((J * L).choose 2 - L * J.choose 2))) ^ d := by
        rw [← pow_mul, mul_comm _ d]
        exact lt_of_lt_of_le hLHS_lt (Nat.pow_le_pow_right hp0 hexp_le)
      by_contra hge
      exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) d) hpow_d_lt
    have hndvd := padic_rational_two_log_grid_contradiction hp h3 hu₁ hw₁ hu₂ hw₂ hne₁
      hpw₁ hpw₂ hmod₁ hmod₂ hJ1 hL1 hcard hcop hside' hbudget
    have hv_lt : padicValInt p (A - C) < valExp p (J * L) := by
      by_contra hge
      have hle : valExp p (J * L) ≤ padicValInt p (A - C) := by omega
      exact hndvd ((padicValInt_dvd_iff hp.1 (sub_ne_zero.mpr hne_prim)).mpr hle)
    have hve_le : valExp p (J * L) ≤ valExp p (cJ * cL) * T ^ 2 := by
      have hJL : J * L = cJ * cL * T * T := by dsimp [J, L]; ring
      rw [hJL, sq]
      simpa only [mul_assoc] using valExp_mul_sq_le' (A := cJ * cL) (T := T) h3
    have hT_le_T2 : T ≤ T ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right T hT_pos
    rw [hlte]
    calc padicValInt p (A - C) + padicVal p g
        ≤ valExp p (J * L) + T := by omega
      _ ≤ valExp p (cJ * cL) * T ^ 2 + T ^ 2 := Nat.add_le_add hve_le hT_le_T2
      _ = (valExp p (cJ * cL) + 1) * T ^ 2 := by ring
  · -- Small branch: BOTH b₁' < R1 AND b₂' < R2! Symmetric bound R1 * h₁ + R2 * h₂!
    push Not at hside
    obtain ⟨hb1_lt, hb2_lt⟩ := hside
    have hpos_diff : 0 < (A - C).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne_prim)
    have hpow_le : p ^ padicValInt p (A - C) ≤ (A - C).natAbs :=
      Nat.le_of_dvd hpos_diff (by
        have h1 := Int.natAbs_dvd_natAbs.mpr (pow_padicValInt_dvd hp.1 (A - C))
        simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h1)
    have habs_lt : (A - C).natAbs < (u₁ * w₁) ^ b₁' * (u₂ * w₂) ^ b₂' := by
      have hA_pos : 0 < A := mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
      have hC_pos : 0 < C := mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
      have hA_le : A ≤ ((u₁ * w₁) ^ b₁' * (u₂ * w₂) ^ b₂' : ℕ) := by
        dsimp [A]
        have h1 : (u₁ : ℤ) ^ b₁' ≤ ((u₁ : ℤ) * (w₁ : ℤ)) ^ b₁' :=
          pow_le_pow_left₀ (by omega) (by nlinarith only [hu₁, hw₁]) _
        have h2 : (w₂ : ℤ) ^ b₂' ≤ ((u₂ : ℤ) * (w₂ : ℤ)) ^ b₂' :=
          pow_le_pow_left₀ (by omega) (by nlinarith only [hu₂, hw₂]) _
        simpa [Nat.cast_mul, Nat.cast_pow] using
          mul_le_mul h1 h2 (pow_nonneg (by omega) _) (pow_nonneg (by nlinarith only [hu₁, hw₁]) _)
      have hC_le : C ≤ ((u₁ * w₁) ^ b₁' * (u₂ * w₂) ^ b₂' : ℕ) := by
        dsimp [C]
        have h1 : (w₁ : ℤ) ^ b₁' ≤ ((u₁ : ℤ) * (w₁ : ℤ)) ^ b₁' :=
          pow_le_pow_left₀ (by omega) (by nlinarith only [hu₁, hw₁]) _
        have h2 : (u₂ : ℤ) ^ b₂' ≤ ((u₂ : ℤ) * (w₂ : ℤ)) ^ b₂' :=
          pow_le_pow_left₀ (by omega) (by nlinarith only [hu₂, hw₂]) _
        simpa [Nat.cast_mul, Nat.cast_pow] using
          mul_le_mul h1 h2 (pow_nonneg (by omega) _) (pow_nonneg (by nlinarith only [hu₁, hw₁]) _)
      omega
    have hpowd_lt : p ^ (d * padicValInt p (A - C)) < p ^ (b₁' * h₁ + b₂' * h₂) := by
      calc p ^ (d * padicValInt p (A - C))
          = (p ^ padicValInt p (A - C)) ^ d := by rw [← pow_mul, mul_comm]
        _ < ((u₁ * w₁) ^ b₁' * (u₂ * w₂) ^ b₂') ^ d :=
            Nat.pow_lt_pow_left (lt_of_le_of_lt hpow_le habs_lt) (Nat.ne_of_gt hd)
        _ = ((u₁ * w₁) ^ d) ^ b₁' * ((u₂ * w₂) ^ d) ^ b₂' := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b₁' d, mul_comm b₂' d, pow_mul, pow_mul]
        _ ≤ (p ^ h₁) ^ b₁' * (p ^ h₂) ^ b₂' :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hh₁ _) (Nat.pow_le_pow_left hh₂ _)
        _ = p ^ (b₁' * h₁ + b₂' * h₂) := by rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm h₁, mul_comm h₂]
    have hdv_lt : d * padicValInt p (A - C) < b₁' * h₁ + b₂' * h₂ :=
      (Nat.pow_lt_pow_iff_right hp.1).mp hpowd_lt
    have hsum_le : d * (padicValInt p (A - C) + padicVal p g) ≤
        d * ((valExp p (cJ * cL) + 1) * T ^ 2) := by
      have h1 : b₁' * h₁ + b₂' * h₂ ≤ (cR1 * h₁ + cR2 * h₂) * T := by
        have ha : b₁' * h₁ ≤ (cR1 * T) * h₁ := Nat.mul_le_mul_right h₁ (Nat.le_of_lt hb1_lt)
        have hb : b₂' * h₂ ≤ (cR2 * T) * h₂ := Nat.mul_le_mul_right h₂ (Nat.le_of_lt hb2_lt)
        linarith only [ha, hb]
      have h2 : d * padicVal p g ≤ d * T := Nat.mul_le_mul_left d (Nat.le_of_lt hvg_lt_T)
      have h3m : (cR1 * h₁ + cR2 * h₂ + d) * T ≤ d * (valExp p (cJ * cL) + 1) * t₀ * T :=
        Nat.mul_le_mul_right T hsmall
      have h4m : d * (valExp p (cJ * cL) + 1) * t₀ * T ≤
          d * ((valExp p (cJ * cL) + 1) * T ^ 2) := by
        have ht : t₀ * T ≤ T ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right T hT_ge_t0
        have hm := Nat.mul_le_mul_left (d * (valExp p (cJ * cL) + 1)) ht
        linarith only [hm]
      calc d * (padicValInt p (A - C) + padicVal p g)
          = d * padicValInt p (A - C) + d * padicVal p g := by ring
        _ ≤ (cR1 * h₁ + cR2 * h₂) * T + d * T := Nat.add_le_add ((Nat.le_of_lt hdv_lt).trans h1) h2
        _ = (cR1 * h₁ + cR2 * h₂ + d) * T := by ring
        _ ≤ d * (valExp p (cJ * cL) + 1) * t₀ * T := h3m
        _ ≤ d * ((valExp p (cJ * cL) + 1) * T ^ 2) := h4m
    rw [hlte]
    exact Nat.le_of_mul_le_mul_left hsum_le hd

/-- T21 universal linear-in-`p` (`O(p / (log₃ p)²)`) `p`-adic Baker coefficient. -/
def sharpPadicCoeff (p : ℕ) : ℕ :=
  753 * (p - 1) / (Nat.log 3 p) ^ 2 + 1

private lemma natLog_mul_two_le {p B : ℕ} (h5 : 5 ≤ p) :
    Nat.log p (2 * B) ≤ Nat.log p B + 1 := by
  by_cases hB : B = 0
  · simp [hB]
  have hlt : 2 * B < p ^ (Nat.log p B + 2) := by
    have h1 : B < p ^ (Nat.log p B + 1) := Nat.lt_pow_succ_log_self (by omega) B
    calc 2 * B ≤ 2 * p ^ (Nat.log p B + 1) := Nat.mul_le_mul_left 2 h1.le
      _ < p * p ^ (Nat.log p B + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
      _ = p ^ (Nat.log p B + 2) := (pow_succ' p _).symm
  have hlt_log := Nat.log_lt_of_lt_pow (by omega) hlt
  omega

/-- Helper: exact `p`-adic valuation transfer from `2^S - 3^K` to `u₁^{b₁} w₂^{b₂} - w₁^{b₁} u₂^{b₂}`
when `(2^S / 3^K) = (u₁ / w₁)^{±b₁} * (u₂ / w₂)^{±b₂}` in `ℚ`. -/
private lemma padicValInt_eq_of_rat_ratio {p S K u₁ w₁ u₂ w₂ b₁ b₂ : ℕ}
    (hp : IsPrime p) (h5 : 5 ≤ p)
    (hpw₁ : ¬ (p ∣ w₁)) (hpu₂ : ¬ (p ∣ u₂)) (hpw₂ : ¬ (p ∣ w₂))
    (hrat : ((2 : ℚ) ^ S) / ((3 : ℚ) ^ K) =
      (((u₁ : ℚ) / (w₁ : ℚ)) ^ b₁) / (((u₂ : ℚ) / (w₂ : ℚ)) ^ b₂)) :
    padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) =
      padicValInt p ((u₁ : ℤ) ^ b₁ * (w₂ : ℤ) ^ b₂ - (w₁ : ℤ) ^ b₁ * (u₂ : ℤ) ^ b₂) := by
  have hw₁0 : (w₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hpw₁ (h ▸ dvd_zero p))
  have hw₂0 : (w₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hpw₂ (h ▸ dvd_zero p))
  have hu₂0 : (u₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hpu₂ (h ▸ dvd_zero p))
  have hcrossQ : ((2 : ℚ) ^ S) * ((w₁ : ℚ) ^ b₁ * (u₂ : ℚ) ^ b₂) =
      ((3 : ℚ) ^ K) * ((u₁ : ℚ) ^ b₁ * (w₂ : ℚ) ^ b₂) := by
    rw [div_pow, div_pow] at hrat
    field_simp [hw₁0, hw₂0, hu₂0] at hrat
    linarith
  have hcrossZ : ((2 : ℤ) ^ S) * ((w₁ : ℤ) ^ b₁ * (u₂ : ℤ) ^ b₂) =
      ((3 : ℤ) ^ K) * ((u₁ : ℤ) ^ b₁ * (w₂ : ℤ) ^ b₂) := by exact_mod_cast hcrossQ
  have hident : ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * ((w₁ : ℤ) ^ b₁ * (u₂ : ℤ) ^ b₂) =
      (3 : ℤ) ^ K * ((u₁ : ℤ) ^ b₁ * (w₂ : ℤ) ^ b₂ - (w₁ : ℤ) ^ b₁ * (u₂ : ℤ) ^ b₂) := by
    linarith [hcrossZ]
  have hnp : Nat.Prime p := isPrime_to_natPrime' hp
  have h3_not_dvd : ¬ (p ∣ ((3 : ℤ) ^ K).natAbs) := by
    rw [Int.natAbs_pow]; intro hd
    have := Nat.le_of_dvd (by decide : 0 < 3) (hnp.dvd_of_dvd_pow hd); omega
  have hwu_not_dvd : ¬ (p ∣ ((w₁ : ℤ) ^ b₁ * (u₂ : ℤ) ^ b₂).natAbs) := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
    intro hd
    rcases hnp.dvd_mul.mp hd with h1 | h2
    · exact hpw₁ (hnp.dvd_of_dvd_pow h1)
    · exact hpu₂ (hnp.dvd_of_dvd_pow h2)
  have hmul_val : ∀ (x y : ℤ), ¬ (p ∣ y.natAbs) → padicValInt p (x * y) = padicValInt p x := by
    intro x y hy
    by_cases hx : x = 0
    · simp [hx]
    have hy0 : y ≠ 0 := fun h0 => hy (by simp [h0])
    unfold padicValInt
    rw [Int.natAbs_mul, padicVal_mul hp (Int.natAbs_pos.mpr hx) (Int.natAbs_pos.mpr hy0)]
    have hvy0 : padicVal p y.natAbs = 0 := by
      apply (padicVal_eq_iff hp.1 (Int.natAbs_pos.mpr hy0)).2
      exact ⟨by simp, by simpa only [zero_add, pow_one] using hy⟩
    rw [hvy0, add_zero]
  calc padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K)
      = padicValInt p (((2 : ℤ) ^ S - (3 : ℤ) ^ K) * ((w₁ : ℤ) ^ b₁ * (u₂ : ℤ) ^ b₂)) :=
        (hmul_val _ _ hwu_not_dvd).symm
    _ = padicValInt p ((3 : ℤ) ^ K * ((u₁ : ℤ) ^ b₁ * (w₂ : ℤ) ^ b₂ - (w₁ : ℤ) ^ b₁ * (u₂ : ℤ) ^ b₂)) := by
        rw [hident]
    _ = padicValInt p (((u₁ : ℤ) ^ b₁ * (w₂ : ℤ) ^ b₂ - (w₁ : ℤ) ^ b₁ * (u₂ : ℤ) ^ b₂) * (3 : ℤ) ^ K) := by
        rw [mul_comm]
    _ = padicValInt p ((u₁ : ℤ) ^ b₁ * (w₂ : ℤ) ^ b₂ - (w₁ : ℤ) ^ b₁ * (u₂ : ℤ) ^ b₂) :=
        hmul_val _ _ h3_not_dvd

/-- **Theorem 2.5 (`sharp_padic_baker_linear_in_p`, Flagship Pillar 1 Theorem):**
Universal unconditional **linear-in-`p` (`O(p / (log₃ p)²)`)** Yu / Bugeaud–Laurent-style
`p`-adic Baker bound on `v_p(2^S - 3^K)` for EVERY odd prime `p ≥ 5` and ALL `S, K ≥ 1`:
`padicValInt p ((2 : ℤ)^S - (3 : ℤ)^K) ≤ (753 * (p - 1) / (Nat.log 3 p)^2 + 1) * (max (Nat.log p (max S K) + 2) 24)^2`. -/
theorem sharp_padic_baker_linear_in_p {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p)
    (S K : ℕ) (hS : 1 ≤ S) (hK : 1 ≤ K) :
    padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ≤
      sharpPadicCoeff p * (max (Nat.log p (max S K) + 2) 24) ^ 2 := by
  -- Trivial case: p ∤ (2^S - 3^K) => valuation is 0
  by_cases hpdiv : (p : ℤ) ∣ (2 : ℤ) ^ S - (3 : ℤ) ^ K
  swap
  · have hne0 : (2 : ℤ) ^ S - (3 : ℤ) ^ K ≠ 0 := by
      intro h0; exact hpdiv (by rw [h0]; exact dvd_zero _)
    have hv0 : padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) = 0 := by
      unfold padicValInt
      apply (padicVal_eq_iff hp.1 (Int.natAbs_pos.mpr hne0)).2
      refine ⟨by simp, ?_⟩
      intro hd
      rw [zero_add, pow_one] at hd
      exact hpdiv (Int.ofNat_dvd_left.mpr hd)
    rw [hv0]; exact Nat.zero_le _
  -- Extract weighted Gauss-reduced basis of Λ_p and coordinates (B₁, B₂) of (S, K)
  obtain ⟨M, r₁, s₁, r₂, s₂, hM1, hMle, _, hne1, hne2, hmod1, hmod2,
    hh1_lo, hh2_lo, hh_prod_lt, hcoord⟩ := exists_reduced_rel_lattice_basis hp h5
  obtain ⟨B₁, B₂, hS_eq, hK_eq, hB1_lt, hB2_lt⟩ := hcoord S K hS hK hpdiv
  set k := Nat.log 3 p
  have hk_pos : 1 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 3) (by omega : 3 ^ 1 ≤ p)
  set d := 3 * k
  have hd_ge3 : 3 ≤ d := by omega
  set h₁ := 2 * r₁.natAbs + 3 * s₁.natAbs
  set h₂ := 2 * r₂.natAbs + 3 * s₂.natAbs
  set T_out := max (Nat.log p (max S K) + 2) 24
  have hT_ge24 : 24 ≤ T_out := le_max_right _ _
  have h3k_le : 3 ^ k ≤ p := Nat.pow_log_le_self 3 (by omega)
  have h2_d : 2 ^ d ≤ p ^ 2 := by
    calc 2 ^ (3 * k) = (2 ^ 3) ^ k := by rw [pow_mul]
      _ ≤ (3 ^ 2) ^ k := Nat.pow_le_pow_left (by decide) k
      _ = (3 ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ p ^ 2 := Nat.pow_le_pow_left h3k_le 2
  have h3_d : 3 ^ d ≤ p ^ 3 := by
    calc 3 ^ (3 * k) = (3 ^ k) ^ 3 := by rw [← pow_mul, mul_comm]
      _ ≤ p ^ 3 := Nat.pow_le_pow_left h3k_le 3
  have hh_pow : ∀ r s : ℤ, (ratNum r s * ratDen r s) ^ d ≤ p ^ (2 * r.natAbs + 3 * s.natAbs) := by
    intro r s
    rw [ratNum_mul_ratDen]
    calc (2 ^ r.natAbs * 3 ^ s.natAbs) ^ d
        = (2 ^ d) ^ r.natAbs * (3 ^ d) ^ s.natAbs := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r.natAbs d, mul_comm s.natAbs d,
              pow_mul 2 d, pow_mul 3 d]
      _ ≤ (p ^ 2) ^ r.natAbs * (p ^ 3) ^ s.natAbs :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h2_d _) (Nat.pow_le_pow_left h3_d _)
      _ = p ^ (2 * r.natAbs + 3 * s.natAbs) := by rw [← pow_mul, ← pow_mul, ← pow_add]
  -- Exact rational ratio 2^S / 3^K = (u₁/w₁)^B₁ * (u₂/w₂)^B₂
  have hrat_main : ((2 : ℚ) ^ S) / ((3 : ℚ) ^ K) =
      ((ratNum r₁ s₁ : ℚ) / (ratDen r₁ s₁ : ℚ)) ^ B₁ *
      ((ratNum r₂ s₂ : ℚ) / (ratDen r₂ s₂ : ℚ)) ^ B₂ := by
    rw [ratNum_div_ratDen_rat, ratNum_div_ratDen_rat,
      mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
    have h2S : ((2 : ℚ) ^ S) = (2 : ℚ) ^ (S : ℤ) := (zpow_natCast _ _).symm
    have h3K : ((3 : ℚ) ^ K)⁻¹ = (3 : ℚ) ^ (-(K : ℤ)) := by rw [zpow_neg, zpow_natCast]
    rw [div_eq_mul_inv, h2S, h3K, hS_eq, hK_eq,
      show -(B₁ * s₁ + B₂ * s₂) = -s₁ * B₁ + -s₂ * B₂ by ring,
      show B₁ * r₁ + B₂ * r₂ = r₁ * B₁ + r₂ * B₂ by ring,
      zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
    ring
  -- Helper for degenerate 1-variable case (B₁ = 0 or B₂ = 0) via LTE
  have hdegen : ∀ (r s B : ℤ), (r ≠ 0 ∨ s ≠ 0) →
      (p : ℤ) ∣ (ratNum r s : ℤ) - (ratDen r s : ℤ) →
      d * (2 * r.natAbs + 3 * s.natAbs) < 14 * (p - 1) →
      B.natAbs < 2 * max S K →
      ((2 : ℚ) ^ S) / ((3 : ℚ) ^ K) = ((ratNum r s : ℚ) / (ratDen r s : ℚ)) ^ B →
      padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ≤ sharpPadicCoeff p * T_out ^ 2 := by
    intro r s B hne hmod hhr hBlt hrat1
    have hB0 : B ≠ 0 := by
      intro hz; subst hz; simp only [zpow_zero] at hrat1
      have h23 : (2 : ℚ) ^ S = (3 : ℚ) ^ K := (div_eq_one_iff_eq (by positivity)).mp hrat1
      have h23N : 2 ^ S = 3 ^ K := by exact_mod_cast h23
      have h2e : 2 ^ S % 2 = 0 := by
        have : S = (S - 1) + 1 := by omega
        rw [this, pow_succ]; omega
      have h3o : 3 ^ K % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    obtain ⟨u, w, hu1, hw1, hne_uw, hpu, hpw, hmod_uw, huw_prod, hrat_pos⟩ :
        ∃ u w : ℕ, 1 ≤ u ∧ 1 ≤ w ∧ u ≠ w ∧ ¬ (p ∣ u) ∧ ¬ (p ∣ w) ∧
          (p : ℤ) ∣ (u : ℤ) - (w : ℤ) ∧ u * w = ratNum r s * ratDen r s ∧
          ((2 : ℚ) ^ S) / ((3 : ℚ) ^ K) = ((u : ℚ) / (w : ℚ)) ^ B.natAbs / ((1 : ℚ) / (1 : ℚ)) ^ 1 := by
      by_cases hBn : 0 ≤ B
      · refine ⟨ratNum r s, ratDen r s, ratNum_pos r s, ratDen_pos r s, ratNum_ne_ratDen hne,
          ratNum_not_dvd hp h5 r s, ratDen_not_dvd hp h5 r s, hmod, rfl, ?_⟩
        have hBcast : (B.natAbs : ℤ) = B := Int.natAbs_of_nonneg hBn
        rw [← hBcast, zpow_natCast] at hrat1
        simpa [div_one, one_pow] using hrat1
      · refine ⟨ratDen r s, ratNum r s, ratDen_pos r s, ratNum_pos r s, (ratNum_ne_ratDen hne).symm,
          ratDen_not_dvd hp h5 r s, ratNum_not_dvd hp h5 r s,
          by simpa only [neg_sub] using dvd_neg.mpr hmod, mul_comm _ _, ?_⟩
        have hBcast : (-(B.natAbs : ℤ)) = B := by omega
        rw [← hBcast, zpow_neg, zpow_natCast, ← inv_pow, inv_div] at hrat1
        simpa [div_one, one_pow] using hrat1
    have hv_eq := padicValInt_eq_of_rat_ratio hp h5 hpw
      (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 1) hd; omega)
      (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 1) hd; omega) hrat_pos
    simp only [Nat.cast_one, pow_one, mul_one] at hv_eq
    rw [hv_eq]
    have hbp : 1 ≤ B.natAbs := Int.natAbs_pos.mpr hB0
    have hlte := lte_odd_prime_sub_int hp (by omega) (by omega : (u : ℤ) ≠ (w : ℤ))
      hbp hmod_uw (fun hd => hpu (Int.ofNat_dvd.mp hd))
    rw [hlte]
    have hvu : padicValInt p ((u : ℤ) - (w : ℤ)) ≤ sharpPadicCoeff p := by
      have hpos : 0 < ((u : ℤ) - (w : ℤ)).natAbs := by omega
      have hle : p ^ padicValInt p ((u : ℤ) - (w : ℤ)) ≤ ((u : ℤ) - (w : ℤ)).natAbs :=
        Nat.le_of_dvd hpos (by
          have h1 := Int.natAbs_dvd_natAbs.mpr (pow_padicValInt_dvd hp.1 ((u : ℤ) - (w : ℤ)))
          simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h1)
      have hlt_uw : ((u : ℤ) - (w : ℤ)).natAbs < u * w := by
        have : max u w ≤ u * w := by
          rcases le_total u w with h | h
          · rw [max_eq_right h]; exact Nat.le_mul_of_pos_left _ hu1
          · rw [max_eq_left h]; exact Nat.le_mul_of_pos_right _ hw1
        omega
      have hpowd : p ^ (d * padicValInt p ((u : ℤ) - (w : ℤ))) < p ^ (2 * r.natAbs + 3 * s.natAbs) := by
        calc p ^ (d * padicValInt p ((u : ℤ) - (w : ℤ)))
            = (p ^ padicValInt p ((u : ℤ) - (w : ℤ))) ^ d := by rw [← pow_mul, mul_comm]
          _ < (u * w) ^ d := Nat.pow_lt_pow_left (lt_of_le_of_lt hle hlt_uw) (by omega)
          _ = (ratNum r s * ratDen r s) ^ d := by rw [huw_prod]
          _ ≤ p ^ (2 * r.natAbs + 3 * s.natAbs) := hh_pow r s
      have hlt := (Nat.pow_lt_pow_iff_right hp.1).mp hpowd
      have hmul9 : 9 * k ^ 2 * padicValInt p ((u : ℤ) - (w : ℤ)) ≤ 14 * (p - 1) := by
        have h1 : d * (d * padicValInt p ((u : ℤ) - (w : ℤ))) ≤ d * (2 * r.natAbs + 3 * s.natAbs) :=
          Nat.mul_le_mul_left d hlt.le
        have h2 : d * (d * padicValInt p ((u : ℤ) - (w : ℤ))) =
            9 * k ^ 2 * padicValInt p ((u : ℤ) - (w : ℤ)) := by dsimp [d]; ring
        omega
      have hk2_pos : 0 < k ^ 2 := pow_pos (by omega) 2
      have hle_div : padicValInt p ((u : ℤ) - (w : ℤ)) ≤ 753 * (p - 1) / k ^ 2 := by
        rw [Nat.le_div_iff_mul_le hk2_pos]
        nlinarith only [hmul9]
      unfold sharpPadicCoeff
      exact hle_div.trans (Nat.le_succ _)
    have hvb : padicVal p B.natAbs < T_out := by
      have hpow : p ^ padicVal p B.natAbs ≤ B.natAbs := Nat.le_of_dvd hbp (pow_padicVal_dvd hp.1 _)
      have hlt_p : B.natAbs < p ^ (Nat.log p (2 * max S K) + 1) :=
        lt_of_lt_of_le hBlt (Nat.lt_pow_succ_log_self hp.1 _).le
      have hlog : Nat.log p (2 * max S K) + 1 ≤ T_out :=
        le_trans (Nat.add_le_add_right (natLog_mul_two_le h5) 1) (le_max_left _ _)
      exact (Nat.pow_lt_pow_iff_right hp.1).mp
        (lt_of_le_of_lt hpow (lt_of_lt_of_le hlt_p (Nat.pow_le_pow_right (by omega) hlog)))
    have hsc1 : 1 ≤ sharpPadicCoeff p := by
      unfold sharpPadicCoeff; exact Nat.succ_le_succ (Nat.zero_le _)
    have hT2 : 1 + T_out ≤ T_out ^ 2 := by nlinarith only [hT_ge24]
    have hsum_le : sharpPadicCoeff p + T_out ≤ sharpPadicCoeff p * (1 + T_out) := by
      nlinarith only [hsc1]
    calc padicValInt p ((u : ℤ) - (w : ℤ)) + padicVal p B.natAbs
        ≤ sharpPadicCoeff p + T_out := Nat.add_le_add hvu hvb.le
      _ ≤ sharpPadicCoeff p * (1 + T_out) := hsum_le
      _ ≤ sharpPadicCoeff p * T_out ^ 2 := Nat.mul_le_mul_left _ hT2
  have hh_prod_p : h₁ * h₂ < 14 * (p - 1) := lt_of_lt_of_le hh_prod_lt (Nat.mul_le_mul_left 14 hMle)
  have hd_h1 : d * h₁ < 14 * (p - 1) := by
    have : d * h₁ ≤ h₂ * h₁ := Nat.mul_le_mul_right h₁ (by omega)
    nlinarith only [this, hh_prod_p]
  have hd_h2 : d * h₂ < 14 * (p - 1) := by
    have : d * h₂ ≤ h₁ * h₂ := Nat.mul_le_mul_right h₂ (by omega)
    nlinarith only [this, hh_prod_p]
  -- Dispatch B₁ = 0 or B₂ = 0 to hdegen
  by_cases hB1z : B₁ = 0
  · apply hdegen r₂ s₂ B₂ hne2 hmod2 hd_h2 hB2_lt
    simpa [hB1z] using hrat_main
  by_cases hB2z : B₂ = 0
  · apply hdegen r₁ s₁ B₁ hne1 hmod1 hd_h1 hB1_lt
    simpa [hB2z] using hrat_main
  -- Genuine 2-variable case: B₁ ≠ 0 and B₂ ≠ 0!
  -- Normalize signs so 2^S / 3^K = ((u₁/w₁)^b₁) / ((u₂/w₂)^b₂) with b₁ = |B₁| ≥ 1, b₂ = |B₂| ≥ 1!
  set b₁ := B₁.natAbs
  set b₂ := B₂.natAbs
  have hb₁ : 1 ≤ b₁ := Int.natAbs_pos.mpr hB1z
  have hb₂ : 1 ≤ b₂ := Int.natAbs_pos.mpr hB2z
  obtain ⟨u₁, w₁, hu₁, hw₁, hne₁, hpu₁, hpw₁, hmod₁', hprod₁, hq₁⟩ :
      ∃ u₁ w₁ : ℕ, 1 ≤ u₁ ∧ 1 ≤ w₁ ∧ u₁ ≠ w₁ ∧ ¬ (p ∣ u₁) ∧ ¬ (p ∣ w₁) ∧
        (p : ℤ) ∣ (u₁ : ℤ) - (w₁ : ℤ) ∧ u₁ * w₁ = ratNum r₁ s₁ * ratDen r₁ s₁ ∧
        ((ratNum r₁ s₁ : ℚ) / (ratDen r₁ s₁ : ℚ)) ^ B₁ = ((u₁ : ℚ) / (w₁ : ℚ)) ^ b₁ := by
    by_cases h : 0 ≤ B₁
    · refine ⟨ratNum r₁ s₁, ratDen r₁ s₁, ratNum_pos r₁ s₁, ratDen_pos r₁ s₁, ratNum_ne_ratDen hne1,
        ratNum_not_dvd hp h5 r₁ s₁, ratDen_not_dvd hp h5 r₁ s₁, hmod1, rfl, ?_⟩
      have hc : (b₁ : ℤ) = B₁ := Int.natAbs_of_nonneg h
      rw [← hc, zpow_natCast]
    · refine ⟨ratDen r₁ s₁, ratNum r₁ s₁, ratDen_pos r₁ s₁, ratNum_pos r₁ s₁,
        (ratNum_ne_ratDen hne1).symm, ratDen_not_dvd hp h5 r₁ s₁, ratNum_not_dvd hp h5 r₁ s₁,
        by simpa only [neg_sub] using dvd_neg.mpr hmod1, mul_comm _ _, ?_⟩
      have hc : (-(b₁ : ℤ)) = B₁ := by omega
      rw [← hc, zpow_neg, zpow_natCast, ← inv_pow, inv_div]
  obtain ⟨u₂, w₂, hu₂, hw₂, hpu₂, hpw₂, hmod₂', hprod₂, hq₂⟩ :
      ∃ u₂ w₂ : ℕ, 1 ≤ u₂ ∧ 1 ≤ w₂ ∧ ¬ (p ∣ u₂) ∧ ¬ (p ∣ w₂) ∧
        (p : ℤ) ∣ (u₂ : ℤ) - (w₂ : ℤ) ∧ u₂ * w₂ = ratNum r₂ s₂ * ratDen r₂ s₂ ∧
        ((ratNum r₂ s₂ : ℚ) / (ratDen r₂ s₂ : ℚ)) ^ B₂ = (((u₂ : ℚ) / (w₂ : ℚ)) ^ b₂)⁻¹ := by
    by_cases h : 0 ≤ B₂
    · refine ⟨ratDen r₂ s₂, ratNum r₂ s₂, ratDen_pos r₂ s₂, ratNum_pos r₂ s₂,
        ratDen_not_dvd hp h5 r₂ s₂, ratNum_not_dvd hp h5 r₂ s₂,
        by simpa only [neg_sub] using dvd_neg.mpr hmod2, mul_comm _ _, ?_⟩
      have hc : (b₂ : ℤ) = B₂ := Int.natAbs_of_nonneg h
      rw [← hc, zpow_natCast, ← inv_pow, inv_div]
    · refine ⟨ratNum r₂ s₂, ratDen r₂ s₂, ratNum_pos r₂ s₂, ratDen_pos r₂ s₂,
        ratNum_not_dvd hp h5 r₂ s₂, ratDen_not_dvd hp h5 r₂ s₂, hmod2, rfl, ?_⟩
      have hc : (-(b₂ : ℤ)) = B₂ := by omega
      rw [← hc, zpow_neg, zpow_natCast]
  have hrat_norm : ((2 : ℚ) ^ S) / ((3 : ℚ) ^ K) =
      (((u₁ : ℚ) / (w₁ : ℚ)) ^ b₁) / (((u₂ : ℚ) / (w₂ : ℚ)) ^ b₂) := by
    rw [div_eq_mul_inv (((u₁ : ℚ) / (w₁ : ℚ)) ^ b₁), ← hq₁, ← hq₂, hrat_main]
  rw [padicValInt_eq_of_rat_ratio hp h5 hpw₁ hpu₂ hpw₂ hrat_norm]
  -- Instantiate parametric profile: cL = 3, q_b = 4, t₀ = 24, a = 21!
  let cR1 := (21 * h₂) / d + 1
  let cR2 := (21 * h₁) / d + 1
  let cJ := (cR1 * cR2) / 3
  have hcR1_lo : 21 * h₂ < cR1 * d := by
    have hdm := Nat.div_add_mod (21 * h₂) d
    have hmod := Nat.mod_lt (21 * h₂) (by omega : 0 < d)
    have hexp : cR1 * d = d * ((21 * h₂) / d) + d := by dsimp [cR1]; ring
    linarith only [hdm, hmod, hexp]
  have hcR2_lo : 21 * h₁ < cR2 * d := by
    have hdm := Nat.div_add_mod (21 * h₁) d
    have hmod := Nat.mod_lt (21 * h₁) (by omega : 0 < d)
    have hexp : cR2 * d = d * ((21 * h₁) / d) + d := by dsimp [cR2]; ring
    linarith only [hdm, hmod, hexp]
  have hcR1_hi : cR1 * d ≤ 22 * h₂ := by
    have h1 : (21 * h₂) / d * d ≤ 21 * h₂ := Nat.div_mul_le_self _ _
    have hexp : cR1 * d = (21 * h₂) / d * d + d := by dsimp [cR1]; ring
    linarith only [h1, hexp, hh2_lo]
  have hcR2_hi : cR2 * d ≤ 22 * h₁ := by
    have h1 : (21 * h₁) / d * d ≤ 21 * h₁ := Nat.div_mul_le_self _ _
    have hexp : cR2 * d = (21 * h₁) / d * d + d := by dsimp [cR2]; ring
    linarith only [h1, hexp, hh1_lo]
  have hcR1_ge22 : 22 ≤ cR1 := by
    have hlt1 : 21 * d < cR1 * d :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by linarith only [hh2_lo] : d < h₂) (by decide)) hcR1_lo.le
    exact Nat.lt_of_mul_lt_mul_right hlt1
  have hcR2_ge22 : 22 ≤ cR2 := by
    have hlt1 : 21 * d < cR2 * d :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by linarith only [hh1_lo] : d < h₁) (by decide)) hcR2_lo.le
    exact Nat.lt_of_mul_lt_mul_right hlt1
  have hcJ_ge161 : 161 ≤ cJ := by
    have h484 : 484 ≤ cR1 * cR2 := by nlinarith only [hcR1_ge22, hcR2_ge22]
    exact Nat.le_div_iff_mul_le (by decide : 0 < 3) |>.mpr (by linarith only [h484])
  have hcJ_mul3_le : cJ * 3 ≤ cR1 * cR2 := Nat.div_mul_le_self (cR1 * cR2) 3
  have hcJ_mul3_ge : cR1 * cR2 ≤ 3 * cJ + 2 := by
    have hdm := Nat.div_add_mod (cR1 * cR2) 3
    have hmod := Nat.mod_lt (cR1 * cR2) (by decide : 0 < 3)
    have hq : 3 * cJ = 3 * ((cR1 * cR2) / 3) := rfl
    linarith only [hdm, hmod, hq]
  have hcJ3_bound : cJ * 3 ≤ 753 * (p - 1) / k ^ 2 := by
    have hk2_pos : 0 < k ^ 2 := pow_pos (by linarith only [hk_pos]) 2
    rw [Nat.le_div_iff_mul_le hk2_pos]
    have h9 : (cJ * 3) * (9 * k ^ 2) ≤ 9 * (753 * (p - 1)) := by
      have hd2 : d * d = 9 * k ^ 2 := by dsimp [d]; ring
      calc (cJ * 3) * (9 * k ^ 2)
          = (cJ * 3) * (d * d) := by rw [hd2]
        _ ≤ (cR1 * cR2) * (d * d) := Nat.mul_le_mul_right _ hcJ_mul3_le
        _ = (cR1 * d) * (cR2 * d) := by ring
        _ ≤ (22 * h₂) * (22 * h₁) := Nat.mul_le_mul hcR1_hi hcR2_hi
        _ = 484 * (h₁ * h₂) := by ring
        _ ≤ 484 * (14 * (p - 1)) := Nat.mul_le_mul_left 484 hh_prod_p.le
        _ ≤ 9 * (753 * (p - 1)) := by linarith only
    nlinarith only [h9]
  -- Verify all 4 hypotheses of padic_baker_rational_units!
  have hb_base : (cR1 + 3 + cR2) * 4 * (24 / 4 + 1) ≤ p ^ (24 / 4) := by
    have hh1_le : h₁ ≤ 4 * (p - 1) := by
      have : 4 * h₁ < 14 * (p - 1) := by nlinarith only [hh_prod_p, hh2_lo, hd_ge3]
      linarith only [this]
    have hh2_le : h₂ ≤ 4 * (p - 1) := by
      have : 4 * h₂ < 14 * (p - 1) := by nlinarith only [hh_prod_p, hh1_lo, hd_ge3]
      linarith only [this]
    have hR1_le : cR1 ≤ 30 * (p - 1) := by
      have h1 : 3 * cR1 ≤ cR1 * d := by
        have := Nat.mul_le_mul_left cR1 hd_ge3; linarith only [this]
      linarith only [h1, hcR1_hi, hh2_le]
    have hR2_le : cR2 ≤ 30 * (p - 1) := by
      have h1 : 3 * cR2 ≤ cR2 * d := by
        have := Nat.mul_le_mul_left cR2 hd_ge3; linarith only [this]
      linarith only [h1, hcR2_hi, hh1_le]
    have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel (by linarith only [h5])
    have hlin : (cR1 + 3 + cR2) * 4 * (24 / 4 + 1) ≤ 1764 * p := by
      change (cR1 + 3 + cR2) * 4 * 7 ≤ 1764 * p
      linarith only [hR1_le, hR2_le, hp_sub, h5]
    have h1764 : 1764 ≤ p ^ 5 := by
      calc 1764 ≤ 5 ^ 5 := by decide
        _ ≤ p ^ 5 := Nat.pow_le_pow_left h5 5
    have hp6 : 1764 * p ≤ p ^ 6 := by
      calc 1764 * p ≤ p ^ 5 * p := Nat.mul_le_mul_right p h1764
        _ = p ^ 6 := (pow_succ p 5).symm
    exact hlin.trans hp6
  have ha_base : cJ * 3 * 24 * 24 ≤ p ^ 24 := by
    have hcJ_le : cJ * 3 ≤ 753 * p := by
      have h1 : 753 * (p - 1) / k ^ 2 ≤ 753 * (p - 1) := Nat.div_le_self _ _
      have hp_sub : p - 1 ≤ p := Nat.sub_le p 1
      linarith only [hcJ3_bound, h1, hp_sub]
    have h1 : cJ * 3 * 24 * 24 ≤ 433728 * p := by linarith only [hcJ_le]
    have h2 : 433728 ≤ p ^ 23 := by
      calc 433728 ≤ 5 ^ 9 := by decide
        _ ≤ 5 ^ 23 := Nat.pow_le_pow_right (by decide) (by decide)
        _ ≤ p ^ 23 := Nat.pow_le_pow_left h5 23
    calc cJ * 3 * 24 * 24 ≤ 433728 * p := h1
      _ ≤ p ^ 23 * p := Nat.mul_le_mul_right p h2
      _ = p ^ 24 := (pow_succ p 23).symm
  have hpoly :
      2 * (p - 1) * 4 * d + (p - 2) * 4 * d * cJ +
        ((p - 1) * d * (4 + 1) * cJ +
          (p - 1) * 4 * ((cR1 + 3) * h₁ + cR2 * h₂) * 3) * 24 ≤
        (p - 2) * 4 * d * cJ * 3 * 24 := by
    have hp4 : 3 * (p - 1) ≤ 4 * (p - 2) := by
      have h1 : p - 2 + 2 = p := Nat.sub_add_cancel (by linarith only [h5])
      have h2 : p - 1 + 1 = p := Nat.sub_add_cancel (by linarith only [h5])
      linarith only [h1, h2, h5]
    have hpa : p - 2 ≤ p - 1 := Nat.sub_le_sub_left (by decide) p
    have h21_1 : 21 * ((cR1 + 3) * h₁) ≤ (cR1 + 3) * (cR2 * d) := by
      have := Nat.mul_le_mul_left (cR1 + 3) hcR2_lo.le; linarith only [this]
    have h21_2 : 21 * (cR2 * h₂) ≤ cR2 * (cR1 * d) := by
      have := Nat.mul_le_mul_left cR2 hcR1_lo.le; linarith only [this]
    have h47 : 22 * ((cR1 + 3) * (cR2 * d) + cR2 * (cR1 * d)) ≤ 47 * (cR1 * cR2) * d := by
      have h1 : 22 * (cR1 + 3) ≤ 25 * cR1 := by linarith only [hcR1_ge22]
      have h2 := Nat.mul_le_mul_right (cR2 * d) h1
      linarith only [h2]
    have hR_bound : 462 * ((cR1 + 3) * h₁ + cR2 * h₂) ≤ 47 * (3 * cJ + 2) * d := by
      have h1 : 22 * (21 * ((cR1 + 3) * h₁ + cR2 * h₂)) ≤
          22 * ((cR1 + 3) * (cR2 * d) + cR2 * (cR1 * d)) :=
        Nat.mul_le_mul_left 22 (by linarith only [h21_1, h21_2])
      have h2 := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 47 hcJ_mul3_ge)
      linarith only [h1, h47, h2]
    suffices h462 :
        462 * (2 * (p - 1) * 4 * d + (p - 2) * 4 * d * cJ +
          ((p - 1) * d * (4 + 1) * cJ +
            (p - 1) * 4 * ((cR1 + 3) * h₁ + cR2 * h₂) * 3) * 24) ≤
        462 * ((p - 2) * 4 * d * cJ * 3 * 24) by
      exact Nat.le_of_mul_le_mul_left h462 (by decide)
    have hT1 : 462 * (2 * (p - 1) * 4 * d) ≤ 24 * ((p - 1) * d * cJ) := by
      have : 3696 ≤ 24 * cJ := by linarith only [hcJ_ge161]
      have := Nat.mul_le_mul_left ((p - 1) * d) this
      linarith only [this]
    have hT2 : 462 * ((p - 2) * 4 * d * cJ) ≤ 1848 * ((p - 1) * d * cJ) := by
      have := Nat.mul_le_mul_right (1848 * d * cJ) hpa
      linarith only [this]
    have hT4 : 462 * (((p - 1) * 4 * ((cR1 + 3) * h₁ + cR2 * h₂) * 3) * 24) ≤
        288 * (47 * (3 * cJ + 2)) * ((p - 1) * d) := by
      have := Nat.mul_le_mul_left (288 * (p - 1)) hR_bound
      linarith only [this]
    have hT4' : 288 * (47 * (3 * cJ + 2)) * ((p - 1) * d) ≤ 40780 * ((p - 1) * d * cJ) := by
      have : 288 * (47 * (3 * cJ + 2)) ≤ 40780 * cJ := by linarith only [hcJ_ge161]
      have := Nat.mul_le_mul_right ((p - 1) * d) this
      linarith only [this]
    have hRHS : 99792 * ((p - 1) * d * cJ) ≤ 462 * ((p - 2) * 4 * d * cJ * 3 * 24) := by
      have := Nat.mul_le_mul_right (33264 * d * cJ) hp4
      linarith only [this]
    linarith only [hT1, hT2, hT4, hT4', hRHS]
  have hsmall : cR1 * h₁ + cR2 * h₂ + d ≤ d * (valExp p (cJ * 3) + 1) * 24 := by
    have h1 : 21 * (cR1 * h₁ + cR2 * h₂) ≤ 2 * (cR1 * cR2) * d := by
      have ha : 21 * (cR1 * h₁) ≤ cR1 * (cR2 * d) := by
        have := Nat.mul_le_mul_left cR1 hcR2_lo.le; linarith only [this]
      have hb : 21 * (cR2 * h₂) ≤ cR2 * (cR1 * d) := by
        have := Nat.mul_le_mul_left cR2 hcR1_lo.le; linarith only [this]
      linarith only [ha, hb]
    have hve : 3 * (cJ * 3) ≤ 4 * valExp p (cJ * 3) := by
      have hv := valExp_mul_ge' (by linarith only [h5]) (cJ * 3)
      have hp4 : 3 * (p - 1) ≤ 4 * (p - 2) := by
        have h1' : p - 2 + 2 = p := Nat.sub_add_cancel (by linarith only [h5])
        have h2' : p - 1 + 1 = p := Nat.sub_add_cancel (by linarith only [h5])
        linarith only [h1', h2', h5]
      have h2 : (p - 1) * (3 * (cJ * 3)) ≤ (p - 1) * (4 * valExp p (cJ * 3)) := by
        have := Nat.mul_le_mul_right (cJ * 3) hp4
        linarith only [hv, this]
      have hp1_pos : 0 < p - 1 := by
        have h2' : p - 1 + 1 = p := Nat.sub_add_cancel (by linarith only [h5])
        linarith only [h2', h5]
      exact Nat.le_of_mul_le_mul_left h2 hp1_pos
    have h2 : cR1 * h₁ + cR2 * h₂ ≤ (cJ * 3) * d := by
      have : 2 * (cR1 * cR2) ≤ 21 * (cJ * 3) := by linarith only [hcJ_mul3_ge, hcJ_ge161]
      have h3 := Nat.mul_le_mul_right d this
      have h4 : 21 * (cR1 * h₁ + cR2 * h₂) ≤ 21 * ((cJ * 3) * d) := by linarith only [h1, h3]
      exact Nat.le_of_mul_le_mul_left h4 (by decide)
    have h3 : 4 * (cR1 * h₁ + cR2 * h₂ + d) ≤ 4 * (d * (valExp p (cJ * 3) + 1) * 24) := by
      have h4 := Nat.mul_le_mul_left d hve
      have h5' : 4 * (d * (valExp p (cJ * 3) + 1) * 24) = 24 * (d * (4 * valExp p (cJ * 3))) + 96 * d := by ring
      have h2' : 4 * (cR1 * h₁ + cR2 * h₂) ≤ 4 * (d * (cJ * 3)) := by linarith only [h2]
      have h4' : 4 * (d * (cJ * 3)) ≤ 24 * (d * (4 * valExp p (cJ * 3))) :=
        calc 4 * (d * (cJ * 3)) ≤ 72 * (d * (cJ * 3)) := Nat.mul_le_mul_right _ (by decide)
          _ = 24 * (d * (3 * (cJ * 3))) := by ring
          _ ≤ 24 * (d * (4 * valExp p (cJ * 3))) := Nat.mul_le_mul_left 24 h4
      linarith only [h2', h4', h5']
    exact Nat.le_of_mul_le_mul_left h3 (by decide)
  have hmain := padic_baker_rational_units
    (p := p) (d := d) (h₁ := h₁) (h₂ := h₂)
    (cL := 3) (cJ := cJ) (cR1 := cR1) (cR2 := cR2) (q_b := 4) (t₀ := 24)
    (u₁ := u₁) (w₁ := w₁) (u₂ := u₂) (w₂ := w₂)
    hp h5 hu₁ hw₁ hu₂ hw₂ hne₁ hpw₁ hpw₂ hmod₁' hmod₂'
    (by linarith only [hd_ge3]) (by decide) (by linarith only [hcJ_ge161]) (by decide) (by decide) hcJ_mul3_le
    (hprod₁ ▸ hh_pow r₁ s₁) (hprod₂ ▸ hh_pow r₂ s₂)
    hb_base ha_base hpoly hsmall b₁ b₂ hb₁ hb₂
  have hve_le : valExp p (cJ * 3) + 1 ≤ sharpPadicCoeff p := by
    dsimp [sharpPadicCoeff]
    exact Nat.add_le_add_right ((valExp_le_self' (by linarith only [h5]) (cJ * 3)).trans hcJ3_bound) 1
  have hlog_le : max (Nat.log p (max b₁ b₂) + 1) 24 ≤ T_out := by
    apply max_le_max _ le_rfl
    have hmax_le : max b₁ b₂ ≤ 2 * max S K := max_le hB1_lt.le hB2_lt.le
    have h1 := Nat.log_mono_right (b := p) hmax_le
    have h2 := natLog_mul_two_le (B := max S K) h5
    linarith only [h1, h2]
  exact hmain.trans (Nat.mul_le_mul hve_le (Nat.pow_le_pow_left hlog_le 2))

/-- **Theorem 2.6 (`sharp_padic_baker_linear_in_p_real_log`):**
Clean `Real.log` form of `sharp_padic_baker_linear_in_p` for EVERY prime `p ≥ 5` and ALL `S, K ≥ 1`:
`v_p(2^S - 3^K) ≤ (753 * (p - 1) / (Nat.log 3 p)^2 + 1) * (max (Real.log (max S K) / Real.log p + 2) 24)^2`. -/
theorem sharp_padic_baker_linear_in_p_real_log {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p)
    (S K : ℕ) (hS : 1 ≤ S) (hK : 1 ≤ K) :
    (padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) : ℝ) ≤
      (753 * ((p - 1 : ℕ) : ℝ) / ((Nat.log 3 p : ℝ) ^ 2) + 1) *
        (max (Real.log (max S K : ℕ) / Real.log p + 2) 24) ^ 2 := by
  have hnat := sharp_padic_baker_linear_in_p hp h5 S K hS hK
  have hcast : (padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) : ℝ) ≤
      (sharpPadicCoeff p : ℝ) * ((max (Nat.log p (max S K) + 2) 24 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hk_pos : (0 : ℝ) < (Nat.log 3 p : ℝ) ^ 2 := by
    have hk1 : 1 ≤ Nat.log 3 p := Nat.le_log_of_pow_le (by decide : 1 < 3) (by omega : 3 ^ 1 ≤ p)
    have : (1 : ℝ) ≤ (Nat.log 3 p : ℝ) := by exact_mod_cast hk1
    positivity
  have hcoef : (sharpPadicCoeff p : ℝ) ≤
      753 * ((p - 1 : ℕ) : ℝ) / ((Nat.log 3 p : ℝ) ^ 2) + 1 := by
    unfold sharpPadicCoeff
    rw [Nat.cast_add, Nat.cast_one]
    gcongr
    rw [le_div_iff₀ hk_pos]
    have hdiv : (753 * (p - 1) / (Nat.log 3 p) ^ 2) * (Nat.log 3 p) ^ 2 ≤ 753 * (p - 1) :=
      Nat.div_mul_le_self _ _
    exact_mod_cast hdiv
  have hlogp_pos : (0 : ℝ) < Real.log p :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hB_pos : 0 < max S K := lt_of_lt_of_le (by omega : 0 < S) (le_max_left S K)
  have hlog_le : (Nat.log p (max S K) : ℝ) ≤ Real.log (max S K : ℕ) / Real.log p := by
    rw [le_div_iff₀ hlogp_pos]
    have hpow : (p : ℝ) ^ (Nat.log p (max S K)) ≤ ((max S K : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self p (Nat.ne_of_gt hB_pos)
    have hrl := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at hrl
  have hmax_le : ((max (Nat.log p (max S K) + 2) 24 : ℕ) : ℝ) ≤
      max (Real.log (max S K : ℕ) / Real.log p + 2) 24 := by
    rw [Nat.cast_max (Nat.log p (max S K) + 2) 24]
    apply max_le_max _ (by norm_num)
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith only [hlog_le]
  have hsq_le : ((max (Nat.log p (max S K) + 2) 24 : ℕ) : ℝ) ^ 2 ≤
      (max (Real.log (max S K : ℕ) / Real.log p + 2) 24) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le 2
  exact hcast.trans (mul_le_mul hcoef hsq_le (sq_nonneg _) (by positivity))

/-- **Theorem 2.7 (`sharp_padic_baker_beats_t20`):**
Exact quantitative improvement of T21 (`O(p / (log₃ p)²)`) over T20 (`192 (p - 2)(p - 1) + 1`):
1. Strictly sharper for EVERY prime `p ≥ 7`;
2. `> 10,000×` sharper at the first Wieferich prime `p = 1093`;
3. `> 43,000×` sharper at the second Wieferich prime `p = 3511`;
4. `> 49,000×` sharper at `p = 4001`. -/
theorem sharp_padic_baker_beats_t20 :
    (∀ p : ℕ, 7 ≤ p → sharpPadicCoeff p < 192 * (p - 2) * (p - 1) + 1) ∧
    10000 * sharpPadicCoeff 1093 < 192 * (1093 - 2) * (1093 - 1) + 1 ∧
    43000 * sharpPadicCoeff 3511 < 192 * (3511 - 2) * (3511 - 1) + 1 ∧
    49000 * sharpPadicCoeff 4001 < 192 * (4001 - 2) * (4001 - 1) + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p h7
    unfold sharpPadicCoeff
    have hk1 : 1 ≤ Nat.log 3 p := Nat.le_log_of_pow_le (by decide : 1 < 3) (by omega : 3 ^ 1 ≤ p)
    have hdiv : 753 * (p - 1) / (Nat.log 3 p) ^ 2 ≤ 753 * (p - 1) := Nat.div_le_self _ _
    have hp2 : 5 ≤ p - 2 := by omega
    have hp1 : 6 ≤ p - 1 := by omega
    have hlt : 753 * (p - 1) < 192 * (p - 2) * (p - 1) := by nlinarith only [hp2, hp1]
    omega
  · have hlog : Nat.log 3 1093 = 6 := by
      have h1 : 6 ≤ Nat.log 3 1093 := Nat.le_log_of_pow_le (by decide) (by norm_num)
      have h2 : Nat.log 3 1093 < 7 := Nat.log_lt_of_lt_pow (by decide) (by norm_num)
      omega
    unfold sharpPadicCoeff; rw [hlog]; norm_num
  · have hlog : Nat.log 3 3511 = 7 := by
      have h1 : 7 ≤ Nat.log 3 3511 := Nat.le_log_of_pow_le (by decide) (by norm_num)
      have h2 : Nat.log 3 3511 < 8 := Nat.log_lt_of_lt_pow (by decide) (by norm_num)
      omega
    unfold sharpPadicCoeff; rw [hlog]; norm_num
  · have hlog : Nat.log 3 4001 = 7 := by
      have h1 : 7 ≤ Nat.log 3 4001 := Nat.le_log_of_pow_le (by decide) (by norm_num)
      have h2 : Nat.log 3 4001 < 8 := Nat.log_lt_of_lt_pow (by decide) (by norm_num)
      omega
    unfold sharpPadicCoeff; rw [hlog]; norm_num

/-! ### Section 2.1: Sharp `O(p / (log₃ p)²)` `P`-Smooth Exclusion Engine -/

/-- T21 sharp `P`-smooth weight (replacing T20's `O(p²)` term with `sharpPadicCoeff p`). -/
def sharpSmoothWeight (P : Finset ℕ) : ℕ :=
  ∑ p ∈ P, 2 * (Nat.log 3 p + 1) * sharpPadicCoeff p

/-- T21 sharp `P`-smooth cutoff (`~55,743×` smaller than T20 for `5 ≤ p ≤ 3989`!). -/
def sharpSmoothCutoff (P : Finset ℕ) : ℕ :=
  let A := sharpSmoothWeight P
  let m₁ := max 24 (2 * Nat.log 5 (A + 20) + 8)
  max 4 (A * m₁ ^ 2 + 18 * (2 * m₁ + 1) + 1)

private lemma natLog_mono_base_five' {p S : ℕ} (h5 : 5 ≤ p) :
    Nat.log p S ≤ Nat.log 5 S := by
  by_cases hS : S = 0
  · simp [hS]
  apply Nat.le_log_of_pow_le (by decide : 1 < 5)
  calc 5 ^ Nat.log p S ≤ p ^ Nat.log p S := Nat.pow_le_pow_left h5 _
    _ ≤ S := Nat.pow_log_le_self p hS

private lemma padicVal_nat_eq_int' (p S K : ℕ) (hlt : 3 ^ K < 2 ^ S) :
    padicVal p (2 ^ S - 3 ^ K) = padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) := by
  have hcast : ((2 ^ S - 3 ^ K : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
    rw [Nat.cast_sub hlt.le, Nat.cast_pow, Nat.cast_pow]; norm_num
  rw [← hcast, padicValInt_natCast]

private lemma quad_aux_pow_five' (L : ℕ) :
    (2 * L + 9) ^ 2 + 2 * (2 * L + 9) + 1 ≤ 5 ^ (L + 6) := by
  induction L with
  | zero => decide
  | succ k ih =>
    have h1 : (2 * (k + 1) + 9) ^ 2 + 2 * (2 * (k + 1) + 9) + 1 ≤
        5 * ((2 * k + 9) ^ 2 + 2 * (2 * k + 9) + 1) := by nlinarith only
    calc (2 * (k + 1) + 9) ^ 2 + 2 * (2 * (k + 1) + 9) + 1
        ≤ 5 * ((2 * k + 9) ^ 2 + 2 * (2 * k + 9) + 1) := h1
      _ ≤ 5 * 5 ^ (k + 6) := Nat.mul_le_mul_left 5 ih
      _ = 5 ^ (k + 1 + 6) := by rw [← pow_succ']

private lemma quad_natLog_S_lt_linear' {A m₁ S₀ : ℕ}
    (hm₁ : 24 ≤ m₁) (hS₀_pos : 1 ≤ S₀)
    (hbase1 : A * m₁ ^ 2 + 18 * (2 * m₁ + 1) < S₀)
    (hbase2 : A * (m₁ + 1) ^ 2 + 18 * (2 * (m₁ + 1) + 1) < 5 ^ (m₁ - 1)) :
    ∀ S : ℕ, S₀ ≤ S →
      A * (max (Nat.log 5 S + 2) 24) ^ 2 + 18 * (Nat.log 3 S + 1) < S := by
  intro S hS
  have hS_pos : 0 < S := lt_of_lt_of_le (by omega) hS
  set m := Nat.log 5 S + 2
  have hlog3 : Nat.log 3 S ≤ 2 * m := by
    have h1 : S < 3 ^ (2 * (Nat.log 5 S + 1)) := by
      calc S < 5 ^ (Nat.log 5 S + 1) := Nat.lt_pow_succ_log_self (by decide) S
        _ ≤ (3 ^ 2) ^ (Nat.log 5 S + 1) := Nat.pow_le_pow_left (by decide) _
        _ = 3 ^ (2 * (Nat.log 5 S + 1)) := (pow_mul _ _ _).symm
    have hlt3 := Nat.log_lt_of_lt_pow (Nat.ne_of_gt hS_pos) h1
    omega
  by_cases hm : m ≤ m₁
  · have hmax : max m 24 ≤ m₁ := max_le hm hm₁
    have h1 : A * (max m 24) ^ 2 ≤ A * m₁ ^ 2 :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left hmax 2)
    omega
  · have hm_ge : m₁ + 1 ≤ m := by omega
    have hmax : max m 24 = m := max_eq_left (by omega)
    rw [hmax]
    have hind : ∀ k : ℕ, m₁ + 1 ≤ k → A * k ^ 2 + 18 * (2 * k + 1) < 5 ^ (k - 2) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        have hsub : m₁ + 1 - 2 = m₁ - 1 := by omega
        rwa [hsub]
      | succ k hk ih =>
        have hk3 : 3 ≤ k := by omega
        have hsq : (k + 1) ^ 2 ≤ 3 * k ^ 2 := by nlinarith only [hk3]
        have hlin : 2 * (k + 1) + 1 ≤ 3 * (2 * k + 1) := by omega
        have hstep : A * (k + 1) ^ 2 + 18 * (2 * (k + 1) + 1) ≤
            3 * (A * k ^ 2 + 18 * (2 * k + 1)) := by
          have := Nat.mul_le_mul_left A hsq; linarith only [this, hlin]
        have hpow_step : 3 * 5 ^ (k - 2) ≤ 5 ^ (k + 1 - 2) := by
          have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
          rw [hsub, pow_succ]; omega
        exact lt_of_le_of_lt hstep ((Nat.mul_lt_mul_of_pos_left ih (by decide)).trans_le hpow_step)
    have hpm : 5 ^ (m - 2) ≤ S := by
      have hsub : m - 2 = Nat.log 5 S := by dsimp [m]; omega
      rw [hsub]
      exact Nat.pow_log_le_self 5 (by omega)
    have hm_bound := hind m hm_ge
    omega

/-- **Theorem 2.8 (`collatz_den_not_smooth_large_sharp`):**
Sharp T21 effective `P`-smoothness exclusion for ANY finite set `P` of odd primes `≥ 5`:
for ALL `S, K ≥ 1` with `3^K < 2^S` and `sharpSmoothCutoff P ≤ S`, `2^S - 3^K` is NOT `P`-smooth! -/
theorem collatz_den_not_smooth_large_sharp (P : Finset ℕ)
    (hP : ∀ p ∈ P, IsPrime p ∧ 5 ≤ p)
    (S K : ℕ) (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) (hS : sharpSmoothCutoff P ≤ S) :
    ¬ IsSmoothOver P (2 ^ S - 3 ^ K) := by
  intro ⟨_, hprod⟩
  set A := sharpSmoothWeight P
  set L := Nat.log 5 (A + 20)
  set m₁ := max 24 (2 * L + 8)
  have hS4 : 4 ≤ S := le_trans (le_max_left _ _) hS
  have hS1 : 1 ≤ S := by omega
  have hKltS : K < S := ((collatz_den_archimedean_lower_bound S K hlt).2.2 hK).2
  have hmax_SK : max S K = S := max_eq_left hKltS.le
  have hD2_le : (2 ^ S - 3 ^ K) ^ 2 ≤ 3 ^ (A * (max (Nat.log 5 S + 2) 24) ^ 2) := by
    rw [hprod, ← Finset.prod_pow]
    have hterm : ∀ p ∈ P,
        (p ^ padicVal p (2 ^ S - 3 ^ K)) ^ 2 ≤
          3 ^ (2 * (Nat.log 3 p + 1) * sharpPadicCoeff p *
            (max (Nat.log 5 S + 2) 24) ^ 2) := by
      intro p hp_mem
      obtain ⟨hp, h5⟩ := hP p hp_mem
      have hbp : p ≤ 3 ^ (Nat.log 3 p + 1) := (Nat.lt_pow_succ_log_self (by decide) p).le
      have hvp := sharp_padic_baker_linear_in_p hp h5 S K hS1 hK
      rw [hmax_SK] at hvp
      rw [padicVal_nat_eq_int' p S K hlt]
      have hlog5 : Nat.log p S + 2 ≤ Nat.log 5 S + 2 :=
        Nat.add_le_add_right (natLog_mono_base_five' h5) 2
      have hve_le : padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ≤
          sharpPadicCoeff p * (max (Nat.log 5 S + 2) 24) ^ 2 :=
        hvp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le_max hlog5 le_rfl) 2))
      rw [← pow_mul]
      calc p ^ (padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * 2)
          ≤ (3 ^ (Nat.log 3 p + 1)) ^ (padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * 2) :=
            Nat.pow_le_pow_left hbp _
        _ = 3 ^ ((Nat.log 3 p + 1) * (padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) * 2)) :=
            (pow_mul _ _ _).symm
        _ ≤ 3 ^ (2 * (Nat.log 3 p + 1) * sharpPadicCoeff p *
              (max (Nat.log 5 S + 2) 24) ^ 2) := by
            apply Nat.pow_le_pow_right (by decide)
            have := Nat.mul_le_mul_left (2 * (Nat.log 3 p + 1)) hve_le
            linarith only [this]
    calc ∏ p ∈ P, (p ^ padicVal p (2 ^ S - 3 ^ K)) ^ 2
        ≤ ∏ p ∈ P, 3 ^ (2 * (Nat.log 3 p + 1) * sharpPadicCoeff p *
            (max (Nat.log 5 S + 2) 24) ^ 2) := Finset.prod_le_prod hterm
      _ = 3 ^ (∑ p ∈ P, 2 * (Nat.log 3 p + 1) * sharpPadicCoeff p *
            (max (Nat.log 5 S + 2) 24) ^ 2) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = 3 ^ (A * (max (Nat.log 5 S + 2) 24) ^ 2) := by rw [← Finset.sum_mul]; rfl
  have harch := (collatz_den_archimedean_lower_bound S K hlt).2.1 hK hS4
  have hS_lt : S < 3 ^ (Nat.log 3 S + 1) := Nat.lt_pow_succ_log_self (by decide) S
  have h3S_lt : 3 ^ S < 3 ^ (A * (max (Nat.log 5 S + 2) 24) ^ 2 + 18 * (Nat.log 3 S + 1)) := by
    have hS18 : S ^ 18 < 3 ^ (18 * (Nat.log 3 S + 1)) := by
      calc S ^ 18 < (3 ^ (Nat.log 3 S + 1)) ^ 18 := Nat.pow_lt_pow_left hS_lt (by decide)
        _ = 3 ^ (18 * (Nat.log 3 S + 1)) := by rw [← pow_mul, mul_comm]
    have hD2_pos : 0 < (2 ^ S - 3 ^ K) ^ 2 := pow_pos (Nat.sub_pos_of_lt hlt) 2
    calc 3 ^ S ≤ S ^ 18 * (2 ^ S - 3 ^ K) ^ 2 := harch
      _ < 3 ^ (18 * (Nat.log 3 S + 1)) * 3 ^ (A * (max (Nat.log 5 S + 2) 24) ^ 2) :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hS18 hD2_pos) (Nat.mul_le_mul_left _ hD2_le)
      _ = 3 ^ (A * (max (Nat.log 5 S + 2) 24) ^ 2 + 18 * (Nat.log 3 S + 1)) := by
          rw [← pow_add, add_comm]
  have hexp_lt : S < A * (max (Nat.log 5 S + 2) 24) ^ 2 + 18 * (Nat.log 3 S + 1) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h3S_lt
  have hbase1 : A * m₁ ^ 2 + 18 * (2 * m₁ + 1) < sharpSmoothCutoff P := by
    have hdef : sharpSmoothCutoff P = max 4 (A * m₁ ^ 2 + 18 * (2 * m₁ + 1) + 1) := rfl
    rw [hdef]
    have := le_max_right 4 (A * m₁ ^ 2 + 18 * (2 * m₁ + 1) + 1)
    omega
  have hbase2 : A * (m₁ + 1) ^ 2 + 18 * (2 * (m₁ + 1) + 1) < 5 ^ (m₁ - 1) := by
    have hA_lt : A + 20 < 5 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) (A + 20)
    by_cases hL : 2 * L + 8 ≤ 24
    · have hm24 : m₁ = 24 := max_eq_left hL
      rw [hm24]
      have hA_le : A < 5 ^ 9 := by
        have hL8 : L ≤ 8 := by omega
        exact lt_of_lt_of_le (by omega : A < A + 20)
          (hA_lt.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      have hnum : 5 ^ 9 * 25 ^ 2 + 18 * 51 < 5 ^ 23 := by norm_num
      change A * 25 ^ 2 + 18 * 51 < 5 ^ 23
      nlinarith only [hA_le, hnum]
    · have hm_eq : m₁ = 2 * L + 8 := max_eq_right (by omega)
      rw [hm_eq]
      have hq := quad_aux_pow_five' L
      have hLHS : A * (2 * L + 8 + 1) ^ 2 + 18 * (2 * (2 * L + 8 + 1) + 1) ≤
          (A + 20) * ((2 * L + 9) ^ 2 + 2 * (2 * L + 9) + 1) := by
        have h1 : 18 * (2 * (2 * L + 9) + 1) ≤ 20 * (2 * (2 * L + 9) + 1) := by omega
        nlinarith only [h1]
      have hRHS : 5 ^ (L + 1) * 5 ^ (L + 6) = 5 ^ (2 * L + 8 - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpos_q : 0 < (2 * L + 9) ^ 2 + 2 * (2 * L + 9) + 1 := by omega
      calc A * (2 * L + 8 + 1) ^ 2 + 18 * (2 * (2 * L + 8 + 1) + 1)
          ≤ (A + 20) * ((2 * L + 9) ^ 2 + 2 * (2 * L + 9) + 1) := hLHS
        _ < 5 ^ (L + 1) * 5 ^ (L + 6) :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hA_lt hpos_q) (Nat.mul_le_mul_left _ hq)
        _ = 5 ^ (2 * L + 8 - 1) := hRHS
  have hcontra := quad_natLog_S_lt_linear' (le_max_left _ _) (by dsimp [sharpSmoothCutoff]; omega)
    hbase1 hbase2 S hS
  omega

/-! ## Section 3: Wieferich Primes (`1093`, `3511`), Mirimanoff Prime (`11`), & Unified Wieferich-Safe 2D Gauss Lattice Engine -/

private lemma modPowOpt_sound' (m fuel b e acc r : ℕ)
    (h : modPowOpt m fuel b e acc = some r) :
    r ≡ acc * b ^ e [MOD m] := by
  induction fuel generalizing b e acc with
  | zero =>
    unfold modPowOpt at h
    by_cases he : e = 0
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; simp [Nat.ModEq]
    · simp [he] at h
  | succ fuel ih =>
    unfold modPowOpt at h
    by_cases he : e = 0
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; simp [Nat.ModEq]
    · have hbeq : (e == 0) = false := beq_false_of_ne he
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      have hih := ih ((b * b) % m) (e / 2) (if e % 2 == 1 then (acc * b) % m else acc) h
      have hsq : ((b * b) % m) ^ (e / 2) ≡ b ^ (2 * (e / 2)) [MOD m] := by
        have hb2 : (b * b) % m ≡ b ^ 2 [MOD m] := by rw [sq]; exact Nat.mod_modEq (b * b) m
        simpa [pow_mul] using hb2.pow (e / 2)
      by_cases hodd : e % 2 = 1
      · have hodd_b : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hodd_b, ↓reduceIte] at hih
        have hmul := (Nat.mod_modEq (acc * b) m).mul hsq
        have hexp : acc * b * b ^ (2 * (e / 2)) = acc * b ^ e := by
          have heq : 1 + 2 * (e / 2) = e := by omega
          calc acc * b * b ^ (2 * (e / 2)) = acc * (b ^ 1 * b ^ (2 * (e / 2))) := by ring
            _ = acc * b ^ (1 + 2 * (e / 2)) := by rw [← pow_add]
            _ = acc * b ^ e := by rw [heq]
        rw [hexp] at hmul; exact hih.trans hmul
      · have hodd_b : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hodd_b, Bool.false_eq_true, ↓reduceIte] at hih
        have hmul := (Nat.ModEq.refl acc).mul hsq
        have hexp : 2 * (e / 2) = e := by omega
        rw [hexp] at hmul; exact hih.trans hmul

private lemma dvd_pow_sub_one_iff_of_modPowOpt {m fuel b e r : ℕ}
    (hb : 1 ≤ b) (hm : 2 ≤ m)
    (h : modPowOpt m fuel b e 1 = some r) :
    m ∣ (b ^ e - 1) ↔ r % m = 1 := by
  have hmod : r ≡ b ^ e [MOD m] := by
    simpa [one_mul] using modPowOpt_sound' m fuel b e 1 r h
  have h1le : 1 ≤ b ^ e := Nat.one_le_pow e b hb
  constructor
  · intro hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hbe : b ^ e = 1 + m * q := by omega
    have hrem : b ^ e % m = 1 := by
      rw [hbe, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact Eq.trans hmod hrem
  · intro hr
    have hbe_rem : b ^ e % m = 1 := Eq.trans hmod.symm hr
    have hdm := Nat.div_add_mod (b ^ e) m
    rw [hbe_rem] at hdm
    exact ⟨b ^ e / m, by omega⟩

private lemma hasDivFrom_true_not_prime' (n d fuel : ℕ) (hd : 2 ≤ d)
    (h : hasDivFrom n d fuel = true) : ¬ Nat.Prime n := by
  induction fuel generalizing d with
  | zero => simp [hasDivFrom] at h
  | succ fuel ih =>
    unfold hasDivFrom at h
    split_ifs at h with hlt hdiv
    · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
      have hd_le : d * d ≤ n := Nat.le_of_not_lt hlt
      have hd_lt : d < n := by nlinarith
      intro hp
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih (d + 1) (by omega) h

private lemma hasDivFrom_false_no_dvd' (n d fuel : ℕ)
    (h : hasDivFrom n d fuel = false) :
    ∀ k : ℕ, d ≤ k → k < d + fuel → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero => intro k hk1 hk2; omega
  | succ fuel ih =>
    unfold hasDivFrom at h
    split_ifs at h with hlt hdiv
    · intro k hk1 _ hksq
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · intro k hk1 hk2 hksq hdvd
      by_cases hkd : k = d
      · subst hkd
        exact hdiv (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
      · exact ih (d + 1) h k (by omega) (by omega) hksq hdvd

private lemma isPrime_of_hasDivFrom_false' (n fuel : ℕ) (hn : 2 ≤ n)
    (hfuel : n < (2 + fuel) * (2 + fuel))
    (h : hasDivFrom n 2 fuel = false) : IsPrime n := by
  refine ⟨hn, fun k hk => ?_⟩
  by_contra hne
  have hk_ne1 : k ≠ 1 := fun h1 => hne (Or.inl h1)
  have hk_nen : k ≠ n := fun hn' => hne (Or.inr hn')
  have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk (by omega)
  have hk_ge2 : 2 ≤ k := by omega
  obtain ⟨q, hq⟩ := hk
  have hq_ge2 : 2 ≤ q := by
    by_contra h1
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · simp at hq; omega
    · simp at hq; exact hk_nen hq.symm
  have hmin_dvd : min k q ∣ n := by
    by_cases hle : k ≤ q
    · rw [min_eq_left hle]; exact ⟨q, hq⟩
    · rw [min_eq_right (Nat.le_of_not_le hle)]; exact ⟨k, by linarith⟩
  have hmin_ge2 : 2 ≤ min k q := le_min hk_ge2 hq_ge2
  have hmin_sq : min k q * min k q ≤ n := by
    by_cases hle : k ≤ q
    · rw [min_eq_left hle]; nlinarith
    · rw [min_eq_right (Nat.le_of_not_le hle)]; nlinarith
  have hmin_lt : min k q < 2 + fuel := by
    by_contra hge
    have h1 : 2 + fuel ≤ min k q := Nat.le_of_not_lt hge
    have h2 : (2 + fuel) * (2 + fuel) ≤ min k q * min k q := Nat.mul_le_mul h1 h1
    omega
  exact hasDivFrom_false_no_dvd' n 2 fuel h (min k q) hmin_ge2 hmin_lt hmin_sq hmin_dvd

/-- **Theorem 3.1 (`wieferich_prime_1093`):**
Exact formal verification of the first Wieferich prime `p = 1093`:
`1093` is prime, `v_{1093}(2^{1092} - 1) = 2` (Wieferich!), and `v_{1093}(3^{1092} - 1) = 1`
(non-Mirimanoff, enabling our base-3 swapped `p`-adic lattice obstruction!). -/
theorem wieferich_prime_1093 :
    Nat.Prime 1093 ∧
    1093 ^ 2 ∣ (2 ^ 1092 - 1) ∧
    ¬ (1093 ^ 3 ∣ (2 ^ 1092 - 1)) ∧
    1093 ∣ (3 ^ 1092 - 1) ∧
    ¬ (1093 ^ 2 ∣ (3 ^ 1092 - 1)) := by
  have hp : Nat.Prime 1093 := isPrime_to_natPrime'
    (isPrime_of_hasDivFrom_false' 1093 35 (by decide) (by decide) (by decide))
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · exact (dvd_pow_sub_one_iff_of_modPowOpt (m := 1093 ^ 2) (fuel := 16) (b := 2) (e := 1092)
      (r := 1) (by decide) (by decide) (by decide)).mpr (by decide)
  · intro hd
    have h := (dvd_pow_sub_one_iff_of_modPowOpt (m := 1093 ^ 3) (fuel := 16) (b := 2) (e := 1092)
      (r := 581794064) (by decide) (by decide) (by decide)).mp hd
    exact (by decide : 581794064 % 1093 ^ 3 ≠ 1) h
  · exact (dvd_pow_sub_one_iff_of_modPowOpt (m := 1093) (fuel := 16) (b := 3) (e := 1092)
      (r := 1) (by decide) (by decide) (by decide)).mpr (by decide)
  · intro hd
    have h := (dvd_pow_sub_one_iff_of_modPowOpt (m := 1093 ^ 2) (fuel := 16) (b := 3) (e := 1092)
      (r := 341017) (by decide) (by decide) (by decide)).mp hd
    exact (by decide : 341017 % 1093 ^ 2 ≠ 1) h

/-- **Theorem 3.2 (`wieferich_prime_3511`):**
Exact formal verification of the second known Wieferich prime `p = 3511`:
`3511` is prime, `v_{3511}(2^{3510} - 1) = 2` (Wieferich!), and `v_{3511}(3^{3510} - 1) = 1`
(non-Mirimanoff, enabling our base-3 swapped `p`-adic lattice obstruction!). -/
theorem wieferich_prime_3511 :
    Nat.Prime 3511 ∧
    3511 ^ 2 ∣ (2 ^ 3510 - 1) ∧
    ¬ (3511 ^ 3 ∣ (2 ^ 3510 - 1)) ∧
    3511 ∣ (3 ^ 3510 - 1) ∧
    ¬ (3511 ^ 2 ∣ (3 ^ 3510 - 1)) := by
  have hp : Nat.Prime 3511 := isPrime_to_natPrime'
    (isPrime_of_hasDivFrom_false' 3511 63 (by decide) (by decide) (by decide))
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · exact (dvd_pow_sub_one_iff_of_modPowOpt (m := 3511 ^ 2) (fuel := 16) (b := 2) (e := 3510)
      (r := 1) (by decide) (by decide) (by decide)).mpr (by decide)
  · intro hd
    have h := (dvd_pow_sub_one_iff_of_modPowOpt (m := 3511 ^ 3) (fuel := 16) (b := 2) (e := 3510)
      (r := 628683172) (by decide) (by decide) (by decide)).mp hd
    exact (by decide : 628683172 % 3511 ^ 3 ≠ 1) h
  · exact (dvd_pow_sub_one_iff_of_modPowOpt (m := 3511) (fuel := 16) (b := 3) (e := 3510)
      (r := 1) (by decide) (by decide) (by decide)).mpr (by decide)
  · intro hd
    have h := (dvd_pow_sub_one_iff_of_modPowOpt (m := 3511 ^ 2) (fuel := 16) (b := 3) (e := 3510)
      (r := 24578) (by decide) (by decide) (by decide)).mp hd
    exact (by decide : 24578 % 3511 ^ 2 ≠ 1) h

/-- **Theorem 3.3 (`mirimanoff_prime_11`):**
Exact formal verification of the first Mirimanoff prime `p = 11`:
`11` is prime, `v_{11}(3^{10} - 1) = 2` (Mirimanoff!), and `v_{11}(2^{10} - 1) = 1`
(non-Wieferich, so base-2 stays non-degenerate!). -/
theorem mirimanoff_prime_11 :
    Nat.Prime 11 ∧
    11 ^ 2 ∣ (3 ^ 10 - 1) ∧
    ¬ (11 ^ 3 ∣ (3 ^ 10 - 1)) ∧
    ¬ (11 ^ 2 ∣ (2 ^ 10 - 1)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Section 3.1: Unified Wieferich-Safe 2D Gauss Lattice Certificate Engine -/

/-- Unified `p`-adic Gauss lattice certificate supporting BOTH ordinary (`swapBase = false`,
`v_p(2^m - 1) = 1`, `a^alpha ≡ b mod p^e`, lattice `S ≡ alpha * K mod p^{e-1}`) AND Wieferich
(`swapBase = true`, `v_p(3^m - 1) = 1`, `b^alpha ≡ a mod p^e`, lattice `K ≡ alpha * S mod p^{e-1}`)
primes! -/
structure WieferichSafePrimeCert where
  p : ℕ
  log3p : ℕ
  swapBase : Bool
  m : ℕ
  e : ℕ
  a : ℕ
  b : ℕ
  alpha : ℕ
  x1 : ℤ
  y1 : ℤ
  x2 : ℤ
  y2 : ℤ
  deriving Repr

/-- Reflected Boolean verifier for a single `WieferichSafePrimeCert` up to `p < 65² = 4225`. -/
def checkWieferichSafeCert (c : WieferichSafePrimeCert) (B_sq : ℕ) : Bool :=
  let pe := c.p ^ c.e
  let M := c.p ^ (c.e - 1)
  let Mz : ℤ := (M : ℤ)
  let A : ℤ := c.x1 * c.x1 + c.y1 * c.y1
  let Bz : ℤ := (B_sq : ℤ)
  let gen := if c.swapBase then c.b else c.a
  let tgt := if c.swapBase then c.a else c.b
  (5 ≤ c.p) &&
  (c.p < 65 * 65) &&
  !(hasDivFrom c.p 2 63) &&
  (3 ^ c.log3p ≤ c.p) &&
  (c.p < 3 ^ (c.log3p + 1)) &&
  (1 ≤ c.m) &&
  (2 ≤ c.e) &&
  (1 < gen) &&
  (gen % c.p == 1) &&
  ((gen - 1) % (c.p * c.p) != 0) &&
  (modPowOpt pe 16 2 c.m 1 == some c.a) &&
  (modPowOpt pe 16 3 c.m 1 == some c.b) &&
  (modPowOpt pe 128 gen c.alpha 1 == some tgt) &&
  (c.x1 * c.y2 - c.x2 * c.y1 == Mz) &&
  ((c.y1 - (c.alpha : ℤ) * c.x1) % Mz == 0) &&
  ((c.y2 - (c.alpha : ℤ) * c.x2) % Mz == 0) &&
  (Bz < A) &&
  (A * Bz < Mz * Mz)

private lemma wCert_isPrime_and_ge5 {c : WieferichSafePrimeCert} {B_sq : ℕ}
    (hc : checkWieferichSafeCert c B_sq = true) : IsPrime c.p ∧ 5 ≤ c.p := by
  unfold checkWieferichSafeCert at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h5, hlt⟩, hndiv⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨isPrime_of_hasDivFrom_false' c.p 63 (by omega) (by omega) hndiv, h5⟩

private lemma wCert_log3_eq {c : WieferichSafePrimeCert} {B_sq : ℕ}
    (hc : checkWieferichSafeCert c B_sq = true) : Nat.log 3 c.p = c.log3p := by
  unfold checkWieferichSafeCert at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h5, _⟩, _⟩, hle⟩, hlt⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have h1 : c.log3p ≤ Nat.log 3 c.p := Nat.le_log_of_pow_le (by decide : 1 < 3) hle
  have h2 : Nat.log 3 c.p < c.log3p + 1 := Nat.log_lt_of_lt_pow (by omega) hlt
  omega

/-- **Theorem 3.4 (`wieferichSafeCert_excludes_prime_pow_dvd`):**
Unified symmetric soundness theorem handling BOTH ordinary (`swapBase = false`) AND Wieferich
(`swapBase = true`, e.g. `1093` and `3511`) primes: if `checkWieferichSafeCert c B_sq = true`,
then for EVERY `(S, K)` with `1 ≤ K`, `3^K < 2^S`, and `K² + S² ≤ B_sq`,
`¬ (c.p ^ c.e ∣ 2^S - 3^K)` and `padicVal c.p (2^S - 3^K) ≤ c.e - 1`. -/
theorem wieferichSafeCert_excludes_prime_pow_dvd (c : WieferichSafePrimeCert) (B_sq : ℕ)
    (hc : checkWieferichSafeCert c B_sq = true)
    (S K : ℕ) (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) (hB : K ^ 2 + S ^ 2 ≤ B_sq) :
    ¬ (c.p ^ c.e ∣ (2 ^ S - 3 ^ K)) ∧ padicVal c.p (2 ^ S - 3 ^ K) ≤ c.e - 1 := by
  have hp5 := wCert_isPrime_and_ge5 hc
  have hp : IsPrime c.p := hp5.1
  have h5 : 5 ≤ c.p := hp5.2
  unfold checkWieferichSafeCert at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hm1⟩, he2⟩, hgen1⟩, hgen_mod⟩, hgen_nw⟩,
    hmp2⟩, hmp3⟩, hmpa⟩, hdet⟩, hlat1⟩, hlat2⟩, hB1⟩, hB2⟩
  set gen := if c.swapBase then c.b else c.a
  set tgt := if c.swapBase then c.a else c.b
  have h2m : c.a ≡ 2 ^ c.m [MOD c.p ^ c.e] := by
    simpa [one_mul] using modPowOpt_sound' (c.p ^ c.e) 16 2 c.m 1 c.a hmp2
  have h3m : c.b ≡ 3 ^ c.m [MOD c.p ^ c.e] := by
    simpa [one_mul] using modPowOpt_sound' (c.p ^ c.e) 16 3 c.m 1 c.b hmp3
  have hgen_alp : tgt ≡ gen ^ c.alpha [MOD c.p ^ c.e] := by
    simpa [one_mul] using modPowOpt_sound' (c.p ^ c.e) 128 gen c.alpha 1 tgt hmpa
  have hp_dvd_g1 : c.p ∣ gen - 1 := by
    refine ⟨gen / c.p, ?_⟩
    have hdm := Nat.div_add_mod gen c.p; omega
  have hp_ndvd_g : ¬ (c.p ∣ gen) := by
    intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
  have hv_g1 : padicVal c.p (gen - 1) = 1 := by
    apply (padicVal_eq_iff hp.1 (by omega : 0 < gen - 1)).2
    refine ⟨by simpa using hp_dvd_g1, ?_⟩
    intro h2; rw [sq] at h2; exact hgen_nw (Nat.mod_eq_zero_of_dvd h2)
  -- Helper: from gen ^ Y ≡ gen ^ (alpha * X) [MOD p^e] with X ≥ 1, X² + Y² ≤ B_sq, derive False!
  have hcore : ∀ X Y : ℕ, (X ≠ 0 ∨ Y ≠ 0) → X ^ 2 + Y ^ 2 ≤ B_sq →
      gen ^ Y ≡ gen ^ (c.alpha * X) [MOD c.p ^ c.e] → False := by
    intro X Y hneXY hBXY hgXY
    have hM_dvd : ((c.p ^ (c.e - 1) : ℕ) : ℤ) ∣ (Y : ℤ) - (c.alpha : ℤ) * (X : ℤ) := by
      have hlte_step : ∀ d : ℕ, 0 < d → gen ^ d ≡ 1 [MOD c.p ^ c.e] → c.p ^ (c.e - 1) ∣ d := by
        intro d hd hcong
        have hgt1 : 1 < gen ^ d := by
          calc 1 = 1 ^ d := (one_pow d).symm
            _ < gen ^ d := Nat.pow_lt_pow_left hgen1 (by omega)
        have hdvd_pow : c.p ^ c.e ∣ gen ^ d - 1 := by
          have hpe1 : 1 < c.p ^ c.e := by
            calc 1 < c.p := by omega
              _ = c.p ^ 1 := (pow_one _).symm
              _ ≤ c.p ^ c.e := Nat.pow_le_pow_right (by omega) (by omega)
          have hmod : gen ^ d % c.p ^ c.e = 1 % c.p ^ c.e := hcong
          rw [Nat.mod_eq_of_lt hpe1] at hmod
          have hdm := Nat.div_add_mod (gen ^ d) (c.p ^ c.e)
          rw [hmod] at hdm
          exact ⟨gen ^ d / c.p ^ c.e, by omega⟩
        have hv_ge : c.e ≤ padicVal c.p (gen ^ d - 1) :=
          (padicVal_dvd_iff hp.1 (by omega : 0 < gen ^ d - 1)).mp hdvd_pow
        have hlte := lte_odd_prime_sub hp (by omega : 3 ≤ c.p) hgen1 hd hp_dvd_g1 hp_ndvd_g
        rw [one_pow, hv_g1] at hlte
        exact (padicVal_dvd_iff hp.1 hd).mpr (by omega)
      have hcop : ∀ n : ℕ, Nat.Coprime (gen ^ n) (c.p ^ c.e) := fun n =>
        ((hp.coprime_of_not_dvd hp_ndvd_g).symm.pow_left n).pow_right c.e
      by_cases hEq : Y = c.alpha * X
      · rw [hEq]; simp
      · rcases lt_or_gt_of_ne hEq with hlt' | hgt'
        · set d := c.alpha * X - Y
          have hmul : gen ^ Y * 1 ≡ gen ^ Y * gen ^ d [MOD c.p ^ c.e] := by
            rw [mul_one, ← pow_add, show Y + d = c.alpha * X by omega]; exact hgXY
          have hdvd_d := hlte_step d (by omega)
            (Nat.ModEq.cancel_left_of_coprime (hcop Y).symm hmul).symm
          have hsubZ : (Y : ℤ) - (c.alpha : ℤ) * (X : ℤ) = -(d : ℤ) := by dsimp [d]; omega
          rw [hsubZ]; exact dvd_neg.mpr (Int.ofNat_dvd.mpr hdvd_d)
        · set d := Y - c.alpha * X
          have hmul : gen ^ (c.alpha * X) * gen ^ d ≡ gen ^ (c.alpha * X) * 1 [MOD c.p ^ c.e] := by
            rw [mul_one, ← pow_add, show c.alpha * X + d = Y by omega]; exact hgXY
          have hdvd_d := hlte_step d (by omega)
            (Nat.ModEq.cancel_left_of_coprime (hcop (c.alpha * X)).symm hmul)
          have hsubZ : (Y : ℤ) - (c.alpha : ℤ) * (X : ℤ) = (d : ℤ) := by dsimp [d]; omega
          rw [hsubZ]; exact Int.ofNat_dvd.mpr hdvd_d
    have hM_pos : (0 : ℤ) < ((c.p ^ (c.e - 1) : ℕ) : ℤ) := by
      exact_mod_cast pow_pos (by omega : 0 < c.p) (c.e - 1)
    have hneZ : (X : ℤ) ≠ 0 ∨ (Y : ℤ) ≠ 0 := by
      rcases hneXY with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hshort := lattice_short_vector_lower_bound
      (M := ((c.p ^ (c.e - 1) : ℕ) : ℤ)) (α := (c.alpha : ℤ))
      (x₁ := c.x1) (y₁ := c.y1) (x₂ := c.x2) (y₂ := c.y2)
      (B_sq := (B_sq : ℤ)) (K := (X : ℤ)) (S := (Y : ℤ))
      hM_pos hdet
      (Int.dvd_iff_emod_eq_zero.mpr hlat1)
      (Int.dvd_iff_emod_eq_zero.mpr hlat2)
      (by simpa only [sq] using hB1) (by simpa only [sq] using hB2) hneZ hM_dvd
    have hB_Z : (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 ≤ (B_sq : ℤ) := by exact_mod_cast hBXY
    linarith
  have hndvd : ¬ (c.p ^ c.e ∣ (2 ^ S - 3 ^ K)) := by
    intro hdvd
    have h23 : 2 ^ S ≡ 3 ^ K [MOD c.p ^ c.e] := by
      have hsub := Nat.sub_add_cancel hlt.le
      obtain ⟨q, hq⟩ := hdvd
      have hEq : 2 ^ S = 3 ^ K + c.p ^ c.e * q := by linarith
      rw [Nat.ModEq, hEq, Nat.add_mul_mod_self_left]
    have h23m : (2 ^ c.m) ^ S ≡ (3 ^ c.m) ^ K [MOD c.p ^ c.e] := by
      simpa [← pow_mul, mul_comm] using h23.pow c.m
    have hab : c.a ^ S ≡ c.b ^ K [MOD c.p ^ c.e] :=
      ((h2m.pow S).trans h23m).trans (h3m.symm.pow K)
    cases hsb : c.swapBase
    · -- Ordinary prime: gen = a, tgt = b, a^S ≡ a^(alpha * K)
      have hga : gen = c.a := by simp [gen, hsb]
      have htb : tgt = c.b := by simp [tgt, hsb]
      rw [hga, htb] at hgen_alp
      have hcong : gen ^ S ≡ gen ^ (c.alpha * K) [MOD c.p ^ c.e] := by
        rw [hga]
        exact hab.trans (by simpa [← pow_mul] using hgen_alp.pow K)
      exact hcore K S (Or.inl (by omega)) hB hcong
    · -- Wieferich prime: gen = b, tgt = a, b^K ≡ b^(alpha * S)
      have hgb : gen = c.b := by simp [gen, hsb]
      have hta : tgt = c.a := by simp [tgt, hsb]
      rw [hgb, hta] at hgen_alp
      have hcong : gen ^ K ≡ gen ^ (c.alpha * S) [MOD c.p ^ c.e] := by
        rw [hgb]
        exact hab.symm.trans (by simpa [← pow_mul] using hgen_alp.pow S)
      exact hcore S K (Or.inr (by omega)) (by omega) hcong
  refine ⟨hndvd, ?_⟩
  by_contra hge
  exact hndvd ((padicVal_dvd_iff hp.1 (Nat.sub_pos_of_lt hlt)).mpr (by omega))

/-- Linear-time `O(target)` verifier checking that every integer `q ∈ [cur, target]` is either
in the sorted list `ps` or composite (via `hasDivFrom cur 2 63`, valid for `target < 4225`). -/
def checkCoversFrom4225 (cur target : ℕ) (ps : List ℕ) : ℕ → Bool
  | 0 => decide (target < cur)
  | fuel + 1 =>
    if target < cur then true
    else match ps with
      | p :: rest =>
        if cur == p then checkCoversFrom4225 (cur + 1) target rest fuel
        else hasDivFrom cur 2 63 && checkCoversFrom4225 (cur + 1) target (p :: rest) fuel
      | [] => hasDivFrom cur 2 63 && checkCoversFrom4225 (cur + 1) target [] fuel

private lemma checkCoversFrom4225_sound (cur target : ℕ) (ps : List ℕ) (fuel : ℕ)
    (hcur : 2 ≤ cur) (h : checkCoversFrom4225 cur target ps fuel = true) :
    ∀ q : ℕ, Nat.Prime q → cur ≤ q → q ≤ target → q ∈ ps := by
  induction fuel generalizing cur ps with
  | zero =>
    unfold checkCoversFrom4225 at h
    have hlt : target < cur := of_decide_eq_true h
    intro q _ h1 h2; omega
  | succ fuel ih =>
    unfold checkCoversFrom4225 at h
    by_cases hlt : target < cur
    · intro q _ h1 h2; omega
    · simp only [hlt, ↓reduceIte] at h
      intro q hq h1 h2
      cases ps with
      | nil =>
        simp only [Bool.and_eq_true] at h
        by_cases hqc : q = cur
        · subst hqc; exact absurd hq (hasDivFrom_true_not_prime' q 2 63 (by decide) h.1)
        · exact ih (cur + 1) [] (by omega) h.2 q hq (by omega) h2
      | cons p rest =>
        by_cases hcp : cur = p
        · have hbeq : (cur == p) = true := beq_iff_eq.mpr hcp
          simp only [hbeq, ↓reduceIte] at h
          by_cases hqc : q = cur
          · subst hqc; rw [hcp]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem p (ih (cur + 1) rest (by omega) h q hq (by omega) h2)
        · have hbeq : (cur == p) = false := beq_false_of_ne hcp
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
          by_cases hqc : q = cur
          · subst hqc; exact absurd hq (hasDivFrom_true_not_prime' q 2 63 (by decide) h.1)
          · exact ih (cur + 1) (p :: rest) (by omega) h.2 q hq (by omega) h2

/-- Reflected T21 sharp `sharpSmoothWeight` computed over a `WieferichSafePrimeCert` list. -/
def wCertSharpSmoothWeight : List WieferichSafePrimeCert → ℕ
  | [] => 0
  | c :: cs =>
    2 * (c.log3p + 1) * (753 * (c.p - 1) / (c.log3p * c.log3p) + 1) + wCertSharpSmoothWeight cs

/-- Reflected exponent-budget sum `∑ (log3p + 1) * (e - 1)` over a `WieferichSafePrimeCert` list. -/
def wCertExpSum : List WieferichSafePrimeCert → ℕ
  | [] => 0
  | c :: cs => (c.log3p + 1) * (c.e - 1) + wCertExpSum cs

/-- Reflected verifier for an entire T21 sharp Wieferich-safe `P`-smooth certificate suite! -/
def checkSharpSmoothSuite (certs : List WieferichSafePrimeCert) (S₀ L5 maxPrime expBudget : ℕ) : Bool :=
  let ps := certs.map WieferichSafePrimeCert.p
  let B_sq := 2 * S₀ * S₀
  let A := wCertSharpSmoothWeight certs
  let m₁ := max 24 (2 * L5 + 8)
  isStrictlySorted ps &&
  certs.all (fun c => checkWieferichSafeCert c B_sq) &&
  checkCoversFrom4225 5 maxPrime ps (maxPrime + 1) &&
  (5 ^ L5 ≤ A + 20) &&
  (A + 20 < 5 ^ (L5 + 1)) &&
  (max 4 (A * m₁ * m₁ + 18 * (2 * m₁ + 1) + 1) == S₀) &&
  (wCertExpSum certs ≤ expBudget)

private lemma isStrictlySorted_pairwise_lt' (l : List ℕ)
    (h : isStrictlySorted l = true) : l.Pairwise (· < ·) := by
  match l with
  | [] => exact List.Pairwise.nil
  | [_] => exact List.pairwise_singleton _ _
  | a :: b :: rest =>
    unfold isStrictlySorted at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := isStrictlySorted_pairwise_lt' (b :: rest) h.2
    rw [List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hx')

private lemma isStrictlySorted_nodup' (l : List ℕ)
    (h : isStrictlySorted l = true) : l.Nodup :=
  (isStrictlySorted_pairwise_lt' l h).imp (fun hlt => ne_of_lt hlt)

private lemma sharpSmoothWeight_eq_wCert (certs : List WieferichSafePrimeCert) (B_sq : ℕ)
    (hnodup : (certs.map WieferichSafePrimeCert.p).Nodup)
    (hall : ∀ c ∈ certs, checkWieferichSafeCert c B_sq = true) :
    sharpSmoothWeight (certs.map WieferichSafePrimeCert.p).toFinset =
      wCertSharpSmoothWeight certs := by
  induction certs with
  | nil => simp [sharpSmoothWeight, wCertSharpSmoothWeight]
  | cons c cs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hc : checkWieferichSafeCert c B_sq = true := hall c (by simp)
    have hcs : ∀ x ∈ cs, checkWieferichSafeCert x B_sq = true := fun x hx => hall x (by simp [hx])
    have hnotmem : c.p ∉ (cs.map WieferichSafePrimeCert.p).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    rw [List.map_cons, List.toFinset_cons, sharpSmoothWeight, Finset.sum_insert hnotmem,
      ← sharpSmoothWeight, ih hnodup.2 hcs, wCertSharpSmoothWeight, sharpPadicCoeff,
      wCert_log3_eq hc, sq]

private lemma prod_bound_of_wCert_list (certs : List WieferichSafePrimeCert) (B_sq S K : ℕ)
    (hnodup : (certs.map WieferichSafePrimeCert.p).Nodup)
    (hall : ∀ c ∈ certs, checkWieferichSafeCert c B_sq = true)
    (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) (hB : K ^ 2 + S ^ 2 ≤ B_sq) :
    ∏ p ∈ (certs.map WieferichSafePrimeCert.p).toFinset, p ^ padicVal p (2 ^ S - 3 ^ K) ≤
      3 ^ wCertExpSum certs := by
  induction certs with
  | nil => simp [wCertExpSum]
  | cons c cs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hc : checkWieferichSafeCert c B_sq = true := hall c (by simp)
    have hcs : ∀ x ∈ cs, checkWieferichSafeCert x B_sq = true := fun x hx => hall x (by simp [hx])
    have hnotmem : c.p ∉ (cs.map WieferichSafePrimeCert.p).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have hv_le : padicVal c.p (2 ^ S - 3 ^ K) ≤ c.e - 1 :=
      (wieferichSafeCert_excludes_prime_pow_dvd c B_sq hc S K hK hlt hB).2
    have hlog3 : Nat.log 3 c.p = c.log3p := wCert_log3_eq hc
    have hp_le_3 : c.p ≤ 3 ^ (c.log3p + 1) := by
      rw [← hlog3]; exact (Nat.lt_pow_succ_log_self (by decide) c.p).le
    have hterm : c.p ^ padicVal c.p (2 ^ S - 3 ^ K) ≤ 3 ^ ((c.log3p + 1) * (c.e - 1)) := by
      calc c.p ^ padicVal c.p (2 ^ S - 3 ^ K)
          ≤ c.p ^ (c.e - 1) := Nat.pow_le_pow_right (by have := (wCert_isPrime_and_ge5 hc).2; omega) hv_le
        _ ≤ (3 ^ (c.log3p + 1)) ^ (c.e - 1) := Nat.pow_le_pow_left hp_le_3 _
        _ = 3 ^ ((c.log3p + 1) * (c.e - 1)) := (pow_mul _ _ _).symm
    have hrest := ih hnodup.2 hcs
    rw [List.map_cons, List.toFinset_cons, Finset.prod_insert hnotmem, wCertExpSum, pow_add]
    exact Nat.mul_le_mul hterm hrest

/-- Elementary induction proving `(32000 + m) ^ 9 < 3 ^ (96 + m)` for every `m : ℕ`, so that
`3 ^ 31904 < 2 ^ S - 3 ^ K` for ALL `K ≥ 32,000` (and in particular ALL `K ≥ 190,537`)! -/
theorem pow9_lt_three_pow_from_32000 : ∀ m : ℕ, (32000 + m) ^ 9 < 3 ^ (96 + m) := by
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h11 : 11 ^ 9 < 3 * 10 ^ 9 := by norm_num
    have hlin : 10 * (32000 + m + 1) ≤ 11 * (32000 + m) := by omega
    have hpow := Nat.pow_le_pow_left hlin 9
    rw [mul_pow, mul_pow] at hpow
    have hpos : 0 < (32000 + m) ^ 9 := by positivity
    have hstep : 10 ^ 9 * (32000 + m + 1) ^ 9 < 10 ^ 9 * (3 * (32000 + m) ^ 9) := by
      calc 10 ^ 9 * (32000 + m + 1) ^ 9 ≤ 11 ^ 9 * (32000 + m) ^ 9 := hpow
        _ < (3 * 10 ^ 9) * (32000 + m) ^ 9 := Nat.mul_lt_mul_of_pos_right h11 hpos
        _ = 10 ^ 9 * (3 * (32000 + m) ^ 9) := by ring
    have hnext : (32000 + m + 1) ^ 9 < 3 * (32000 + m) ^ 9 := Nat.lt_of_mul_lt_mul_left hstep
    calc (32000 + (m + 1)) ^ 9 = (32000 + m + 1) ^ 9 := by rw [Nat.add_assoc]
      _ < 3 * (32000 + m) ^ 9 := hnext
      _ < 3 * 3 ^ (96 + m) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 3 ^ (96 + (m + 1)) := by rw [← Nat.add_assoc, pow_succ, mul_comm]

private lemma prod_padicVal_of_prime_factors_mem' (P : Finset ℕ) (hP : ∀ p ∈ P, IsPrime p)
    (m : ℕ) (hm : 0 < m) (hpf : ∀ q : ℕ, Nat.Prime q → q ∣ m → q ∈ P) :
    m = ∏ p ∈ P, p ^ padicVal p m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      have h1 : ∀ p ∈ P, p ^ padicVal p 1 = 1 := by
        intro p hp
        have h2 : 2 ≤ p := (hP p hp).1
        have hv : padicVal p 1 = 0 := by
          apply (padicVal_eq_iff h2 (by decide)).2
          refine ⟨by simp, ?_⟩
          intro hd; rw [zero_add, pow_one] at hd
          have := Nat.le_of_dvd (by decide) hd; omega
        simp [hv]
      rw [Finset.prod_eq_one h1]
    · set q := m.minFac
      have hq_prime : Nat.Prime q := Nat.minFac_prime hm1
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      have hq_mem : q ∈ P := hpf q hq_prime hq_dvd
      obtain ⟨m', hm'⟩ := hq_dvd
      have hm'_pos : 0 < m' := by
        by_contra h0; have : m' = 0 := by omega
        rw [this, mul_zero] at hm'; omega
      have hm'_lt : m' < m := by have := hq_prime.two_le; nlinarith
      have hih := ih m' hm'_lt hm'_pos (fun r hr hrm' => hpf r hr (dvd_trans hrm' ⟨q, by linarith⟩))
      have hsplit : ∀ p ∈ P, p ^ padicVal p m = (if p = q then q else 1) * p ^ padicVal p m' := by
        intro p hp
        have hp_isP : IsPrime p := hP p hp
        rw [hm', padicVal_mul hp_isP hq_prime.pos hm'_pos]
        by_cases hpq : p = q
        · subst hpq; rw [padicVal_self hp_isP.1, pow_add, pow_one]; simp
        · have hv0 : padicVal p q = 0 := by
            apply (padicVal_eq_iff hp_isP.1 hq_prime.pos).2
            refine ⟨by simp, ?_⟩
            intro hd
            rcases hq_prime.eq_one_or_self_of_dvd p (by simpa using hd) with h1 | hself
            · have := hp_isP.1; omega
            · exact hpq hself
          rw [hv0, zero_add]; simp [hpq]
      calc m = q * m' := hm'
        _ = q * ∏ p ∈ P, p ^ padicVal p m' := by rw [← hih]
        _ = (∏ p ∈ P, (if p = q then q else 1)) * ∏ p ∈ P, p ^ padicVal p m' := by
              rw [Finset.prod_ite_eq' P q (fun _ => q)]; simp [hq_mem]
        _ = ∏ p ∈ P, ((if p = q then q else 1) * p ^ padicVal p m') := by rw [Finset.prod_mul_distrib]
        _ = ∏ p ∈ P, p ^ padicVal p m := Finset.prod_congr rfl (fun p hp => (hsplit p hp).symm)

private lemma collatz_den_not_dvd_two_three' (S K : ℕ) (hK : 1 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    ¬ (2 ∣ (2 ^ S - 3 ^ K)) ∧ ¬ (3 ∣ (2 ^ S - 3 ^ K)) := by
  have hS1 : 1 ≤ S := by have := (collatz_den_archimedean_lower_bound S K hlt).2.2 hK; omega
  have hadd : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel hlt.le
  constructor
  · have h2e : 2 ^ S % 2 = 0 := by
      have : S = (S - 1) + 1 := by omega
      rw [this, pow_succ]; omega
    have h3o : 3 ^ K % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    intro h2; have := Nat.mod_eq_zero_of_dvd h2; omega
  · intro h3
    have h3_2S : 3 ∣ 2 ^ S := by rw [← hadd]; exact Nat.dvd_add h3 (dvd_pow_self 3 (by omega))
    have hcop : Nat.Coprime 3 (2 ^ S) := (by decide : Nat.Coprime 3 2).pow_right S
    have h1 := Nat.dvd_gcd (dvd_refl 3) h3_2S
    rw [hcop.gcd_eq_one] at h1
    exact (by decide : ¬ (3 ∣ 1)) h1

/-- **Theorem 3.5 (`diophantine_largest_prime_of_sharp_suite`):**
Master pure-Diophantine theorem uniting T21's linear-in-`p` `collatz_den_not_smooth_large_sharp`
(`S ≥ S₀`) with our Wieferich-safe 2D Gauss lattice suite (`S < S₀`) and T13's Archimedean bound
(`K ≥ 32,000`): for EVERY `K ≥ 32,000` and EVERY `S` with `3^K < 2^S`, `2^S - 3^K` MUST have a
prime divisor `q > maxPrime`! -/
theorem diophantine_largest_prime_of_sharp_suite
    (certs : List WieferichSafePrimeCert) (S₀ L5 maxPrime : ℕ)
    (hsuite : checkSharpSmoothSuite certs S₀ L5 maxPrime 31904 = true)
    (S K : ℕ) (hK : 32000 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    ∃ q : ℕ, Nat.Prime q ∧ maxPrime < q ∧ q ∣ (2 ^ S - 3 ^ K) := by
  unfold checkSharpSmoothSuite at hsuite
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hsuite
  rcases hsuite with ⟨⟨⟨⟨⟨⟨hsort, hall⟩, hcov⟩, h5lo⟩, h5hi⟩, hcut⟩, hexp⟩
  set P : Finset ℕ := (certs.map WieferichSafePrimeCert.p).toFinset
  have hnodup : (certs.map WieferichSafePrimeCert.p).Nodup := isStrictlySorted_nodup' _ hsort
  have hP_prime : ∀ p ∈ P, IsPrime p ∧ 5 ≤ p := by
    intro p hp
    obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact wCert_isPrime_and_ge5 (hall c hc_mem)
  have hA_eq : sharpSmoothWeight P = wCertSharpSmoothWeight certs :=
    sharpSmoothWeight_eq_wCert certs (2 * S₀ * S₀) hnodup hall
  have hL5_eq : Nat.log 5 (sharpSmoothWeight P + 20) = L5 := by
    rw [hA_eq]
    have h1 : L5 ≤ Nat.log 5 (wCertSharpSmoothWeight certs + 20) :=
      Nat.le_log_of_pow_le (by decide : 1 < 5) h5lo
    have h2 : Nat.log 5 (wCertSharpSmoothWeight certs + 20) < L5 + 1 :=
      Nat.log_lt_of_lt_pow (by omega) h5hi
    omega
  have hS0_eq : sharpSmoothCutoff P = S₀ := by
    unfold sharpSmoothCutoff
    dsimp only
    rw [hL5_eq, hA_eq]
    simpa only [sq, mul_assoc] using hcut
  have hnot_smooth : ¬ IsSmoothOver P (2 ^ S - 3 ^ K) := by
    by_cases hS_big : S₀ ≤ S
    · rw [← hS0_eq] at hS_big
      exact collatz_den_not_smooth_large_sharp P hP_prime S K (by omega) hlt hS_big
    · intro ⟨_, hprod⟩
      have hKltS : K < S := ((collatz_den_archimedean_lower_bound S K hlt).2.2 (by omega)).2
      have hB : K ^ 2 + S ^ 2 ≤ 2 * S₀ * S₀ := by nlinarith
      generalize hE : (31904 : ℕ) = E at hexp
      have hD_le : 2 ^ S - 3 ^ K ≤ 3 ^ E := by
        rw [hprod]
        exact (prod_bound_of_wCert_list certs (2 * S₀ * S₀) S K hnodup hall (by omega) hlt hB).trans
          (Nat.pow_le_pow_right (n := 3) (Nat.succ_pos 2) hexp)
      have harch := (collatz_den_archimedean_lower_bound S K hlt).1 (by omega)
      obtain ⟨m, hm⟩ : ∃ m, K = 32000 + m := ⟨K - 32000, by omega⟩
      have h9 := pow9_lt_three_pow_from_32000 m
      have h3pos : 0 < 3 ^ E := pow_pos (Nat.succ_pos 2) E
      have hK9_mul : K ^ 9 * 3 ^ E < 3 ^ K := by
        calc K ^ 9 * 3 ^ E = (32000 + m) ^ 9 * 3 ^ E := by rw [hm]
          _ < 3 ^ (96 + m) * 3 ^ E := Nat.mul_lt_mul_of_pos_right h9 h3pos
          _ = 3 ^ (32000 + m) := by rw [← pow_add]; congr 1; omega
          _ = 3 ^ K := by rw [← hm]
      have hmul := Nat.mul_le_mul_left (K ^ 9) hD_le
      exact absurd (lt_of_le_of_lt (harch.trans hmul) hK9_mul) (Nat.lt_irrefl _)
  by_contra hall_small
  push Not at hall_small
  apply hnot_smooth
  refine ⟨Nat.sub_pos_of_lt hlt, ?_⟩
  apply prod_padicVal_of_prime_factors_mem' P (fun p hp => (hP_prime p hp).1) (2 ^ S - 3 ^ K)
    (Nat.sub_pos_of_lt hlt)
  intro q hq hqdvd
  have h23 := collatz_den_not_dvd_two_three' S K (by omega) hlt
  have hq2 : q ≠ 2 := fun h2 => h23.1 (h2 ▸ hqdvd)
  have hq3 : q ≠ 3 := fun h3 => h23.2 (h3 ▸ hqdvd)
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    by_contra hlt5
    interval_cases q
    · exact hq2 rfl
    · exact hq3 rfl
    · exact (by decide : ¬ Nat.Prime 4) hq
  have hqle : q ≤ maxPrime := by
    by_contra hgt
    exact hall_small q hq (by omega) hqdvd
  exact List.mem_toFinset.mpr
    (checkCoversFrom4225_sound 5 maxPrime (certs.map WieferichSafePrimeCert.p) (maxPrime + 1)
      (by decide) hcov q hq hq5 hqle)


/-! ## Section 4: The 548-Prime Wieferich-Safe Certificate Suite (`5 ≤ p ≤ 3989`, Crossing `1093` & `3511`) & Pure Diophantine `P⁺ ≥ 4001` Flagship -/

private def certs3989_c1 : List WieferichSafePrimeCert := [
  ⟨5, 1, false, 4, 36, 16, 81, 116190180864951214811232, -1588842696571, -117073763597, -366732819119, -1858785544608⟩,
  ⟨7, 1, false, 6, 30, 64, 729, 1740128019279925154960853, -1774831373626, -28483149207, -841495121589, -1827708386905⟩,
  ⟨11, 2, false, 10, 24, 1024, 59049, 669534183888566966119535, -496948603055, 493610245942, -966454906643, -841894305615⟩,
  ⟨13, 2, false, 12, 23, 4096, 531441, 899142679068174832835018, 432123752852, -297433916631, 3573900211291, 4972741549799⟩,
  ⟨17, 2, false, 16, 21, 65536, 43046721, 2346565142632359773042776, -571008329224, 42074132901, -546140575645, -7077397664194⟩,
  ⟨19, 2, false, 18, 20, 262144, 387420489, 1159654715786339273579862, -1198903089383, -492260019589, 486447214624, -1450460137821⟩,
  ⟨23, 2, false, 11, 19, 2048, 177147, 2271139135536198933816836, 426179419627, -307985693894, 3737841822850, 4910957700047⟩,
  ⟨29, 3, false, 28, 18, 268435456, 22876792454961, 6771243442693248015706585, 2264035440903, -1309528772090, 1429764483658, 2378421252063⟩,
  ⟨31, 3, false, 30, 17, 1073741824, 205891132094649, 384304486057710769139343, -221629281882, -586469764373, 1189443455789, -134686618312⟩,
  ⟨37, 3, false, 36, 17, 68719476736, 150094635296999121, 12279675100244642051151602, 896174721133, -769788083950, 6734639610349, 7981999964727⟩,
  ⟨41, 3, false, 40, 17, 1099511627776, 12157665459056928801, 47167542506047545086490703, -1434453336831, 4125379558330, -13873228357144, -4549955076591⟩,
  ⟨43, 3, false, 42, 16, 4398046511104, 109418989131512359209, 2342886129640877922819594, 485442918803, -1105086101166, 2578962478088, 673806874433⟩,
  ⟨47, 3, false, 23, 16, 8388608, 94143178827, 6491000197236289351416911, -1433498387337, 1155162344845, -3756692775674, -5388048136949⟩,
  ⟨53, 3, false, 52, 15, 4503599627370496, 6461081889226673298932241, 528315367203331306234945, 567418658396, -524276246369, 1347711757217, 1186730451726⟩,
  ⟨59, 3, false, 58, 15, 288230376151711744, 325211258518840956597968901, 337825140866197204310378, -1117570459427, -2168481179846, 2785826195022, -136344458087⟩,
  ⟨61, 3, false, 60, 15, 1152921504606846976, 217083357763375248164310131, 8626434454798913824021104, -2549364637621, -213091855013, 1171604271260, -3776302951641⟩,
  ⟨67, 3, false, 66, 15, 73786976294838206464, 2096499895273042051943663621, 7016225817666626456155780, -2084514248311, 4384481616556, -7768840332381, -1280820001963⟩,
  ⟨71, 3, false, 35, 14, 34359738368, 50031545098999707, 308651841718803121751455, 1084148758009, -257639534182, 708240468257, 906348619593⟩,
  ⟨73, 3, false, 36, 14, 68719476736, 150094635296999121, 455802963220346513399640, 628994295003, 1017905626883, -1393096187042, 403515678649⟩,
  ⟨79, 3, false, 78, 14, 302231454903657293676544, 187990415286141848778557056, 727914530878287568535690, -1683037841875, -666412179354, 642092437466, -2519450867593⟩,
  ⟨83, 4, false, 82, 14, 4835703278458516698824704, 349685795460594672828655185, 1897501966759877918876312, 1416375301283, -1359460784655, 2764588427487, 3610286824966⟩,
  ⟨89, 4, false, 88, 14, 309485009821345068724781056, 1789512968549567900488825012, 11731357268205447744385614, 3528933145354, -795024953597, 321232949079, 6156749593139⟩,
  ⟨97, 4, false, 48, 13, 281474976710656, 79766443076872509863361, 309981506340755865548031, 458825171638, -128516671489, 584629952257, 1348460598336⟩,
  ⟨101, 4, false, 100, 13, 42304481631647875533074838, 68749945792228706481241850, 306760298632678764845071, 255604796887, -392691364301, 1941656465224, 1425455657471⟩,
  ⟨103, 4, false, 102, 13, 49195107356343259238254560, 90888745733641060817901302, 50904288794597947624032, 1124036241298, 250145231135, -431583248411, 1172384258622⟩,
  ⟨107, 4, false, 106, 13, 37622774766522110105777151, 145969125928560373925700326, 1410877018292974254468863, -1188924312014, 186261638269, -669119849561, -1789483323778⟩,
  ⟨109, 4, false, 108, 13, 69658440457795652941543466, 211441356219436776610888036, 1529552401124623227843319, -1091232018703, 506535986740, -1377307016898, -1938184709287⟩,
  ⟨113, 4, false, 112, 13, 23606989240069132751083765, 141048238909010964522677870, 1795600910150134384413931, -46788360601, -1042009510880, 4136909342639, -509191157961⟩,
  ⟨127, 4, false, 126, 13, 375338720131137800054081216, 495405340545970580987685306, 6516923408074710657507452, 1112269275865, -484782399533, 5932810338797, 13242501437208⟩,
  ⟨131, 4, false, 130, 13, 1488632265767509313749567230, 2867012252993039427260041469, 22908410075918356727537689, -1740851311571, -4285625246645, 4382052578091, -3884423020046⟩,
  ⟨137, 4, false, 136, 13, 4036171666719432483176542991, 3404337924519897047234501221, 2992024857702506029876339, -4973212216089, 4157648019449, -2460811454459, -6733164352110⟩,
  ⟨139, 4, false, 138, 13, 1793597588138167669914577022, 3848318451397865999780981609, 48714951576730644971514971, 4990788752877, 3632652960788, -5576970391754, 6364058389197⟩,
  ⟨149, 4, false, 148, 12, 58335050015079863629289482, 18141583854573653856793523, 793616733514783116541543, 567544118637, -328897160335, 801886026209, 951254085782⟩,
  ⟨151, 4, false, 150, 12, 100971517695095408638115742, 99870303404445796320789959, 426213048430607414673923, -451401202259, -185205429790, 736461942576, -1759338734429⟩,
  ⟨157, 4, false, 156, 12, 95084449458642909561322630, 216895632547469090058122285, 605077322643085133417650, 510608806373, 592461438490, -1414495690301, 1156498371511⟩,
  ⟨163, 4, false, 162, 12, 291938343308902519706439887, 109049938588869443180684310, 1568837636352935545827334, -819321793979, 817389763891, -1043059483906, -1593359931279⟩,
  ⟨167, 4, false, 83, 12, 9671406556917033397649408, 3316634201557717971649276, 2232147100243649119987534, -613777570033, 415272619239, -2066440227125, -3192485378276⟩,
  ⟨173, 4, false, 172, 12, 426019474026257730346089166, 169522517482412613682050456, 438905585104025194815342, 628978731544, 804436438273, -2902527766773, 2892768178892⟩,
  ⟨179, 4, false, 178, 12, 539812856668351907911098331, 1003047690444673784594783584, 721552749287299484420800, -257523571076, 1518374088331, -3964677888881, -96905204268⟩,
  ⟨181, 4, false, 180, 12, 1090499134511237575516551611, 275605664255048775150229631, 1195188588460405039355333, 711770037041, 2117781580771, -2719018626088, 1506664244613⟩,
  ⟨191, 4, false, 95, 12, 1898536095897197755730137072, 116257089765111921566197619, 2450817847480588372534383, -3294048818158, -1468577071799, 2586804571405, -2593328997462⟩,
  ⟨193, 4, false, 96, 12, 1766697583146090922304494307, 2445081520562992779124999473, 5564188700093775953861595, 2899957520764, -1001512315221, 502977105481, 4598715939679⟩,
  ⟨197, 4, false, 196, 12, 2154079803057569065906603777, 2637384588712035347589796254, 17173547346314156813573717, -331460865025, -2451195279687, 6809202411444, -1968514310705⟩,
  ⟨199, 4, false, 198, 12, 1658338701738128581441098878, 1846772119481910230668939084, 8725759510076400166667039, 1055924685334, -2687312904843, 5953237159657, 3203950809022⟩,
  ⟨211, 4, false, 210, 12, 6623311713347685070215230556, 1672201256522286222150394523, 35249962077271860551357808, 1656303844985, 909618147422, -9840714668773, 16878279829693⟩,
  ⟨223, 4, false, 222, 12, 8187325832768154280073589817, 12814631256356768128679517314, 5633150448370862335795233, -4023699831713, -3702311184632, 6507604194473, -10867151081607⟩,
  ⟨227, 4, false, 226, 12, 16210616953960660740140438995, 12809112701215485789219514999, 14326234905467313861740130, 4660640321031, 5867873336813, -10087574248558, 4993991007699⟩,
  ⟨229, 4, false, 228, 12, 18886081463451046666133442420, 10535350176366497224134283860, 765694939572193122137790, 5862326211205, -1516738847086, 1902548912964, 15000218169025⟩,
  ⟨233, 4, false, 232, 12, 16039616917293637050152590061, 16572560883419783751761314122, 66261097330449878428769429, -9363910431377, 3506486753153, -7117672248355, -9068976761526⟩,
  ⟨239, 4, false, 119, 11, 88316499800306759368536160, 77851061207400312348220549, 69374787899046013286121, 189324158933, 454554864644, -1174212872790, 392773095077⟩,
  ⟨241, 4, false, 120, 11, 10291257489160350695768157, 74232082216565073956414135, 439785814259997263520136, -339327556457, -317533049301, 985004460072, -1026092021297⟩,
  ⟨251, 5, false, 250, 11, 183642087177173775329061201, 177363336502524583138352025, 340946643121955903026466, -227079687410, -420907890907, 1753419894753, -1120694868983⟩,
  ⟨257, 5, false, 256, 11, 110303563068455630723277761, 49204358731757996346936203, 976052218601485667321900, 599079396463, 565393298710, -911570074676, 1237887143303⟩,
  ⟨263, 5, false, 131, 11, 119316404986163040907629190, 323661390004094829311473158, 1298390983214305501812553, 535378545514, 398194472191, -1413207858939, 1906216774750⟩,
  ⟨269, 5, false, 268, 11, 430317686592726525662787329, 31384159525609789196205836, 688454295827100940043978, -1350888687495, -220702458478, -363317419163, -1527956281157⟩,
  ⟨271, 5, false, 270, 11, 397569938402151127516247075, 379610898671235681024047526, 1657845848907370923332073, -1127858852343, 878161563373, -1392861240004, -809758824763⟩,
  ⟨277, 5, false, 276, 11, 343300003793778078517829393, 30302236740860436043664642, 1461671387222130393625334, 463172850223, -708302743901, 2411515082670, 2054099544973⟩,
  ⟨281, 5, false, 280, 11, 255988120704028404924144130, 753568999651232380659739905, 2781389604102256348472717, -720755803359, -1267878346973, 2106659574551, -552864878442⟩,
  ⟨283, 5, false, 282, 11, 60892881001609979336975497, 281634821201361187640133123, 2707781504324433571426706, -455110155132, 545193718817, -3704826593753, -2802002104464⟩,
  ⟨293, 5, false, 292, 11, 100725064464158839873367718, 1284057082886767937244220351, 4596931915424580870688240, -474219680951, 1854843669443, -2128663106647, -1507273050028⟩,
  ⟨307, 5, false, 102, 11, 2153122842620658646050278044, 1394989835239057251693619796, 1645037155376034246230820, -1306964680737, -314131279831, 1480665104191, -5334219573344⟩,
  ⟨311, 5, false, 155, 11, 1813541798636876190098241629, 399705065675829392650719908, 992703925411530333777688, 2380193407493, -770211195724, -36946355112, 3568200286973⟩,
  ⟨313, 5, false, 156, 11, 1346727190314926773711696322, 1923984677040741479553863609, 8752356780797073801339606, -542707086467, 1358665445533, -5777974855391, -2164308430138⟩,
  ⟨317, 5, false, 316, 11, 683982614716120796535784530, 400619018710018798066911335, 10244874627934136733179752, -68883063931, 2332749661684, -4391631516916, -33767317755⟩,
  ⟨331, 5, false, 330, 11, 1252857292931766144658668981, 2870298723244852436764518996, 7582071262214314397621991, -3889929845260, 31631500489, -309189029869, -4055729914011⟩,
  ⟨337, 5, false, 168, 11, 3424385475597784864383152003, 2141822777013498429562835844, 10721114634524521030704125, 2988755034179, 2933619130331, -3215659533267, 3164995532768⟩,
  ⟨347, 5, false, 346, 11, 8552597845458763376782403975, 640861193247034011293556821, 8788432430293708748003484, 3321143250860, 616926179541, 185797787231, 7655428653107⟩,
  ⟨349, 5, false, 348, 11, 4077572980767738869939318550, 4711038481716110662865523619, 23283462085095764600524627, 2751877459169, -985292869661, 4380635434570, 8173025594599⟩,
  ⟨353, 5, false, 352, 11, 9662600025468322144578125890, 5152678257247255064605007184, 27466302001642165738974066, -2581160910829, 466393599002, -2439360103672, -11198665598645⟩
]

private theorem certs3989_c1_ok :
    certs3989_c1.all (fun c => checkWieferichSafeCert c (2 * 274597823635 * 274597823635)) = true := by
  decide

private def certs3989_c2 : List WieferichSafePrimeCert := [
  ⟨359, 5, false, 179, 11, 2603300194632254092393986858, 10647489546869234554193724113, 13436846310200631754153811, 622919004330, -2713744505377, 12263641997323, 3657289543511⟩,
  ⟨367, 5, false, 366, 11, 11253264393254000473962623309, 11458420209883296209481507928, 20653335232962945029968432, 4913532789844, -4249578219063, 6245595388111, 3619609151074⟩,
  ⟨373, 5, false, 372, 11, 4888407451936629940510580, 8268826952737294276610003541, 5787659036079816197841268, -6900828275640, -2148953831021, 4207097938469, -6244063791445⟩,
  ⟨379, 5, false, 378, 11, 8407206542704148808952380908, 7140171641328266493516079138, 28250444690557670076134776, -5463190278654, -2137317575951, 2478737344553, -10223245781687⟩,
  ⟨383, 5, false, 191, 11, 7381799761100850883112544317, 22656074514808964208792194675, 35372166300552233485085772, -619022989903, 6323602219838, -10471596971672, -2746637913471⟩,
  ⟨389, 5, false, 388, 11, 24065622417794008298178006778, 8900014296119385709265418117, 6820657169041044324839530, 1838586885452, -4943260968701, 13749962296541, 6184665783180⟩,
  ⟨397, 5, false, 396, 11, 21589046085448061271591009322, 37383942133652213726513788109, 39299761312885136368082496, 5889338548603, -3939100818312, 6629668779385, 12079205013043⟩,
  ⟨401, 5, false, 400, 11, 26216513665415781811176438544, 30228267132909814326733880001, 32941917151377451362560221, -778995617149, -9498270544473, 11444729694110, 1535836975121⟩,
  ⟨409, 5, false, 204, 11, 34154982754926156313550826793, 33284215495747537015223060779, 61922634751397012489816959, -8871402190621, -1354427524127, 5037855122150, -13996103536131⟩,
  ⟨419, 5, false, 418, 11, 25450263958842894813951799340, 23222314974049399948128127720, 82546280251141453389998182, -8338193632629, -1234212211859, 6022229361668, -19110356728841⟩,
  ⟨421, 5, false, 420, 11, 57508270136994975181016317633, 32811739832762599998458471665, 32196367452385319741335009, 12212773375232, 4202648021531, -4505394986043, 12771706366424⟩,
  ⟨431, 5, false, 43, 11, 8796093022208, 328256967394537077627, 9704314172301124613270453, 2348124635335, -14285491408504, 15083648433224, 2434429365143⟩,
  ⟨433, 5, false, 216, 11, 60245497332796582669977659972, 83575318659857889318042311868, 138959340181928173451057252, 7031277135475, -5861974581481, 16563963169654, 19139817033945⟩,
  ⟨439, 5, false, 146, 10, 155865548709427809760955367, 213452477695322188360671090, 574720588116485148658397, -524541442237, -85236008476, 80030040854, -1141513865915⟩,
  ⟨443, 5, false, 442, 10, 239735970956967551868827157, 88938983195674803906500343, 608903667840958850021737, -147698813380, -753575691847, 835543081449, -185906534303⟩,
  ⟨449, 5, false, 448, 10, 247728467384552339341977472, 132105944062863079382283425, 126663817628589528343744, -704788562126, -519184159785, 157578264163, -936264792469⟩,
  ⟨457, 5, false, 228, 10, 299988382294913107394325882, 371403752372961251789009443, 328205801743978104360937, 752358603608, -533172315991, 225668248191, 995711770772⟩,
  ⟨461, 5, false, 460, 11, 103719856152571095455197914551, 83001307422669861982773487895, 295317469006540291667901864, -17729047526897, 6589212839122, -15323766299991, -18757271507867⟩,
  ⟨463, 5, false, 462, 10, 317190513676342977996345654, 14785051675304091870437079, 647308410587947204926089, 787253573318, 377690931295, -295191780665, 1100358556636⟩,
  ⟨467, 5, false, 466, 10, 61415643095398175452781509, 319057293691810986969260121, 679195824556847033824739, 17295037423, -795370530858, 1328916200685, -30271149121⟩,
  ⟨479, 5, false, 239, 11, 77245422108560220067680142795, 261885631122691146563937694887, 497444855294172064447512650, -1608191857261, -11565353181212, 54576772256833, -2892083217305⟩,
  ⟨487, 5, false, 486, 10, 26968018249328781075852056, 21248566958861033775969880, 122390582023331567028761, -772277249039, 813633910662, -647264115035, -1313278347563⟩,
  ⟨491, 5, false, 490, 10, 688183255752493689687464697, 244756750718071871565001055, 831323620589518629813269, -999913495586, 801762764361, -884571380545, -949434296881⟩,
  ⟨499, 5, false, 166, 10, 894446710196187676887037613, 838950045861549522535687698, 1342578071052983909897134, -282869429514, -506047710509, 2784847284215, -1799357039076⟩,
  ⟨503, 5, false, 251, 10, 215731876693803413944702922, 857515329241083869914281052, 371342535335652481601876, -297879121559, 494210950129, -2950137781894, -2024882976023⟩,
  ⟨509, 5, false, 508, 10, 686925748518717412923374230, 832478329376730379651412031, 147466727697302958332650, -435913620826, -329616767737, 2631956770983, -3270736369043⟩,
  ⟨521, 5, false, 520, 10, 737241039658392023106236988, 502872467547574141308840577, 1502060450211329120888112, -1135884551861, 1029931948132, -1172708290360, -1426713369701⟩,
  ⟨523, 5, false, 522, 10, 205155251288930896776734068, 1190135918542097716657289937, 691645425358888873586753, 350675829204, 1130286919189, -2490792530587, 320276186505⟩,
  ⟨541, 5, false, 540, 10, 1699541959637260645327994433, 1891412627268087981014446014, 1906660343322760470889254, 571213723570, 369672765029, -3220858768009, 4865425843160⟩,
  ⟨547, 5, false, 546, 10, 1700625643005800175735217387, 1682566153075859470239626935, 1447107999488253884268952, 716636615825, 1644877706961, -2541510906147, 284217603440⟩,
  ⟨557, 5, false, 556, 10, 334867562396643071216217357, 1337437095957731905873564205, 5103648988091264107587607, -575102764771, -730579213314, 4096802090554, -3768927555731⟩,
  ⟨563, 5, false, 562, 10, 2890770593285541613961148598, 2794120266904843390613421378, 721187890601485595463943, 1610420516629, 234811672541, -857373100838, 3403863289585⟩,
  ⟨569, 5, false, 568, 10, 3441184091321656483855658115, 2405833199392694607166859171, 1167991312783632400495800, 876967903061, -2084620345757, 2879326943730, 284586327379⟩,
  ⟨571, 5, false, 570, 10, 3136539185089805660309196509, 1795595281721817776779241940, 2813541293524844479796577, -1422700593111, -2006519187821, 2092200251177, -1584602488074⟩,
  ⟨577, 5, false, 144, 10, 1549879490979451219957700152, 3795663358284964264545340192, 149648664980710314329999, -1177456732051, -711770013185, 2431508210952, -4550725166467⟩,
  ⟨587, 5, false, 586, 10, 526412087046387823351145135, 3981824183502687445883902126, 7821600650517517294248251, -1373684772301, -1133688666441, 3233279587920, -3355201715207⟩,
  ⟨593, 5, false, 592, 10, 796258080783030786801993452, 1610217246970722152668896562, 5313406181829898455595468, -1718096143955, 1738320099577, -2564878337099, -2682631050474⟩,
  ⟨599, 5, false, 299, 10, 5559690014707617630674945728, 4106561997825098540313583224, 3322518378043840344958176, 2102044749853, 2388917967093, -2976660972947, 1339902749576⟩,
  ⟨601, 5, false, 75, 10, 37778931862957161709568, 1246967094236667265552912438, 2787422237986701664128063, -745337077586, -1875730844919, 4529202751811, -2326877175722⟩,
  ⟨607, 5, false, 606, 10, 1422454047126719169486758343, 887140044235207922036051339, 10971918511995925828726637, 2527701889872, -1144161226721, 2752041593807, 3179893796155⟩,
  ⟨613, 5, false, 612, 10, 3455330203459170844833214225, 4090453519523326509279213036, 8419328063106686271269553, 1473305542277, 190536295456, -1789360861252, 8064259251393⟩,
  ⟨617, 5, false, 616, 10, 4733307800540685751977543852, 4579274816760875838853787847, 1174955723104731008200484, -1321072852445, -2251929966444, 4839759139603, -1559377864297⟩,
  ⟨619, 5, false, 618, 10, 6221402467638348792796287473, 3787691107106805463146788791, 8455092235334588468556458, -1133357011557, -1018324115017, 6026390329996, -6357242069171⟩,
  ⟨631, 5, false, 630, 10, 5410644107633270817609684480, 6613203783163570445977051757, 1617837951251107994291587, -298637860404, 1834931675509, -8562755077831, -490584597973⟩,
  ⟨641, 5, false, 640, 10, 8218610964249261230021566222, 9636728022731676398381492739, 13956346256527467199607164, 1869772353992, -1124684517541, 5240297768749, 6618791467856⟩,
  ⟨643, 5, false, 214, 10, 7831951076804219124296395251, 2341507836746199678493959578, 6537204269379853391475171, -57214759679, 1718517782195, -10941464938738, 250188700973⟩,
  ⟨647, 5, false, 323, 10, 4966372385530745514022301838, 1678471056669201343764273805, 64391379186600671763625, -2364250680755, 2550093634091, -3992084474592, -4097321854909⟩,
  ⟨653, 5, false, 652, 10, 3843532079426485669771176030, 963128354306817605073222460, 15974381833199232084363175, -512241139825, 1605478080832, -11964775043819, -4644541468605⟩,
  ⟨659, 5, false, 658, 10, 8968703073679541612983305714, 14456240664413471198075024365, 8730839874932722109386969, 517104811611, -4855918334875, 4600136469380, 2132475562949⟩,
  ⟨661, 5, false, 660, 10, 2867726787886164544631835725, 12627348243920059481655401462, 19694867561855358468601393, 2854965908917, -3246043039451, 3352644570921, 4625574954010⟩,
  ⟨673, 5, false, 336, 10, 15468673933157528628231888361, 14481603187714531820834759019, 500014611105677326287179, 3089505072113, 2903050445847, -4942933852638, 4522787218079⟩,
  ⟨677, 5, false, 676, 10, 1546727930554967583831440874, 15075705285949476590645531445, 5840672873666189567954774, 2599458490595, 4528657565599, -5294258040953, 2269102418442⟩,
  ⟨683, 5, false, 682, 10, 8723265825684258268264767079, 5904272922717522606843641011, 11564416726231468358496008, 888333340913, -3504423814824, 8675855116531, 2183387559043⟩,
  ⟨691, 5, false, 690, 10, 13123821523121484005018738368, 7784595493024743474190236545, 3930026018773745512668241, -4270271652722, 846698121271, -3708612068523, -7675652496899⟩,
  ⟨701, 5, false, 700, 10, 6385274175923324954303453256, 3816862338064019788440169176, 3309840726146637855187110, 473847444874, -1591224243289, 23396551064221, 7694996618068⟩,
  ⟨709, 5, false, 708, 10, 1705671424564817641163288999, 25287009601581985239386296513, 10376216321232708062202799, 4730028000042, -1926402167885, 3748013036483, 8044435594627⟩,
  ⟨719, 5, false, 359, 10, 2393836743591132598158788251, 31953128625767153412994830298, 42310922424618285482147175, -5053201633988, 2867021833927, -5121002606161, -7256842257014⟩,
  ⟨727, 5, false, 242, 10, 23529066515221944610399126571, 28220249742375471774425005074, 28387325722691721198998514, 1266124936074, -1350820732807, 22555365454045, 20741508892878⟩,
  ⟨733, 6, false, 732, 10, 33915207979253584063143906269, 43052615094672041617318688849, 8631342200338632345373001, -5255624149134, -2493355699541, 3895927658783, -9774525914975⟩,
  ⟨739, 6, false, 738, 10, 31767124494161659825001979434, 19312792922616457519984641362, 35329301263221125825629721, -5595915341319, -4874541501215, 5660314276772, -6816411083041⟩,
  ⟨743, 6, false, 371, 10, 35411616940620554489965335596, 27577401627493690319784697147, 25568491937896442910635247, -4437634667535, 3316466569252, -7319654743754, -10080278010961⟩,
  ⟨751, 6, false, 750, 10, 22253619864204009693572477132, 49556447422882004848794429911, 53903989643976836485636119, -4248022564781, -6741679557350, 7691740558520, -5681531221371⟩,
  ⟨757, 6, false, 756, 10, 18325378796615849236585391524, 31364519171591887886820710248, 10067109938082383150702015, -2533007731403, 4546946670705, -14457607439454, -6274949608229⟩,
  ⟨761, 6, false, 760, 10, 8411220454579115205511936764, 39260865932017533229041317170, 71562589111189558334235376, 718503994992, -3904720178551, 20988460774031, 5071088495580⟩,
  ⟨769, 6, false, 384, 10, 6576366221496074057055113917, 25925885077675653433366792764, 27746443088553827886557882, -3830063258464, 2053123599085, -9354295702245, -19540086278536⟩,
  ⟨773, 6, false, 772, 10, 53176448933844987374463135728, 75465387055196604484146710983, 43768620281736946718863428, 5510159558753, 8265907441093, -5688082040542, 9350635841519⟩,
  ⟨787, 6, false, 786, 10, 58030288014361937238076257628, 10342449247029330250634511261, 52330103827591387492563838, 1093122880569, -10139189125633, 11325512759161, 901599330506⟩,
  ⟨797, 6, false, 796, 10, 40189605005776383687812016972, 45935023012158225663365416917, 67854044395501744536426797, 513890509635, -1568678576258, 74751788354449, 24312002325705⟩,
  ⟨809, 6, false, 808, 10, 116837046395026163501745757435, 23094585597231476987488507159, 85769886862421487271761264, 6744951858609, -10337282176991, 7831859875045, 10003775417166⟩
]

private theorem certs3989_c2_ok :
    certs3989_c2.all (fun c => checkWieferichSafeCert c (2 * 274597823635 * 274597823635)) = true := by
  decide

private def certs3989_c3 : List WieferichSafePrimeCert := [
  ⟨811, 6, false, 810, 10, 65076962430899862565817028134, 25102200281824342445047092877, 95377052434308653365028151, 11488314448787, -4417160543977, 6259646259171, 10804087140752⟩,
  ⟨821, 6, false, 820, 10, 74160009581727122725989400666, 106869139973029484999781672494, 37740268664721048582545561, 8918022762109, -9756391990155, 12274966502282, 5573981308019⟩,
  ⟨823, 6, false, 822, 10, 23100385997188798057709462881, 120258828269851482948297032762, 69443760185647638112619710, -372465200436, -4384876244335, 39083542855237, -4949976246863⟩,
  ⟨827, 6, false, 826, 10, 59074590738479923646981814377, 140506980311829730469549867743, 139148059493357168569301233, 6713720426300, -11742029889761, 10033266774067, 9403926167454⟩,
  ⟨829, 6, false, 828, 10, 79608772078615692148263153002, 143674460194260969341249002694, 182354585261861924528594888, 3620891237516, 4963735375997, -24544560233117, 17423951112495⟩,
  ⟨839, 6, false, 419, 10, 85197976064525903706411933421, 34056242125216627359025879294, 40855678911245572220360488, -3971063638075, -1324501085002, 17283973461867, -46109263006523⟩,
  ⟨853, 6, false, 852, 10, 199519588567568945233951627234, 142716177854191491979339720352, 115019009127026010343747961, 10852578306761, 10408237695680, -13285082116314, 9288541582733⟩,
  ⟨857, 6, false, 856, 10, 177739704781214502483120815788, 191660926124152482045702584512, 49412497375451671014046752, -6414747044658, 12489850060207, -15143962385483, -9386890736122⟩,
  ⟨859, 6, false, 858, 10, 159650690494934748878179002446, 45284033053595538255015862682, 132305291926547790111190823, 5823618845293, -6018174321840, 19694131858663, 23374508603383⟩,
  ⟨863, 6, false, 431, 10, 135890565718288295039583071277, 213713434939844856060001661810, 157379065481952232979662514, -2006742084103, 7949084726721, -32042629565553, -5387027628770⟩,
  ⟨877, 6, false, 876, 10, 72886109582551071945306902892, 169183350469570339142761543851, 176936337703800821350185594, 15166499953169, 5458398336139, -4449573694603, 18633967485780⟩,
  ⟨881, 6, false, 880, 10, 164962305010420043054846568686, 211104505343814685575504452709, 103522042612767404212444950, 6001443352666, -2086503920949, 19088927138863, 46638901040999⟩,
  ⟨883, 6, false, 882, 10, 105471687528968705163139046024, 164017147472248500038686568495, 237649758335232641953404535, -2613515346957, 13029493925600, -23618264972276, -7112238157279⟩,
  ⟨887, 6, false, 443, 10, 44816306202507206994758592742, 68781477097316578269342798364, 329072247898668196798189817, -130975731173, -3405039155814, 99698033241131, -3008916509041⟩,
  ⟨907, 6, false, 906, 10, 164119155704080408828244835674, 70818857056930267075393107649, 153348645388487717665759498, -12668140920909, 7531979241892, -10652665648603, -26457194976859⟩,
  ⟨911, 6, false, 455, 10, 270251903912363509509737920516, 34316418812334038439915948128, 273461370561019112302041028, -2091344494075, 19287113212459, -21543084111649, -7974210798412⟩,
  ⟨919, 6, false, 306, 10, 47020337012608067495959617514, 381835203504251265507174039124, 249325229730313691862913376, 8544582798445, 7346300012359, -29358375353511, 29479144596574⟩,
  ⟨929, 6, false, 928, 10, 392553967999629396107266591036, 179551793815332939692679443661, 461265354150590284945320456, 10698063935231, 1583206904269, -11276258243465, 46507836070164⟩,
  ⟨937, 6, false, 234, 10, 401628618783128761751529683212, 383300299393066134047892181474, 313344151282357141047560815, 12087446974033, 9337974145407, -24621325765900, 27038934503269⟩,
  ⟨941, 6, false, 940, 9, 419875152593367769745008288, 387843645137741215788960412, 34494925252349784505349, 94235409453, 560809163086, -1058295780871, 225755326555⟩,
  ⟨947, 6, false, 946, 9, 218620107910276824876983296, 242038353459436049681765065, 281451128894159255503082, 721326551360, -444715273507, 725737483563, 449308111397⟩,
  ⟨953, 6, false, 952, 9, 14534927340319838787564129, 318307463410422730878346497, 412564964834665755698370, 728170522888, -7318565025, -286471598287, 937230337822⟩,
  ⟨967, 6, false, 966, 10, 96973357724249998507537219873, 570350510914000876931527456427, 479260763750668153210058761, -16278122767756, 21314060053099, -17797910891617, -22114598686869⟩,
  ⟨971, 6, false, 970, 9, 142491700004934686619801966, 173654255514439988684302602, 731567496013095675271374, 582941101022, 140270186541, -280682046801, 1288053405710⟩,
  ⟨977, 6, false, 976, 9, 339131096593485313163888694, 453948577080698048019804400, 686543179911481661420387, -671094179878, -477717773379, 775073451903, -685274184598⟩,
  ⟨983, 6, false, 491, 9, 553207761847208399225871086, 441549161871071217713716781, 783339268105466946459851, -257981756076, -461045465939, 1516869216767, -668562643503⟩,
  ⟨991, 6, false, 990, 9, 223703733626086841947943566, 240980441528416867960610187, 884952348970015226953235, 357058464197, 480561621091, -1159586413632, 1044576568397⟩,
  ⟨997, 6, false, 332, 9, 827999278666997466186333441, 583088421483733794357677523, 983119198518890255977, 476927958469, -305029830556, 962311086045, 1431488538289⟩,
  ⟨1009, 6, false, 504, 9, 52799270444659495837464536, 989651707123681386670779203, 253643357335397474891066, -815945519288, 320228136647, -639412912903, -1065697721710⟩,
  ⟨1013, 6, false, 1012, 10, 1083611328080762570902259518553, 448920237324956768435946960270, 479632670799810607180959270, -8994835501100, 2723802111437, -38349237001429, -113266825283859⟩,
  ⟨1019, 6, false, 1018, 9, 569298240050301015704698054, 1053511490097856527947957494, 626350056951650373090265, -197265717661, 874512532867, -1275412935852, -238950639937⟩,
  ⟨1021, 6, false, 340, 9, 357855344784145212477966572, 843385065506623961529893450, 540841284958958328621609, 940128059629, 26849448040, -459777232947, 1242953748589⟩,
  ⟨1031, 6, false, 515, 9, 1175145832729263147797721504, 1127133067044980833819597325, 14554927580597041000349, -969423421211, -241823558366, -174071356482, -1360331406023⟩,
  ⟨1033, 6, false, 516, 10, 947405420915222317778068977763, 1036246969902010152063993456513, 870814145165227565822974811, 15262689160020, -10744608977329, 44685907433677, 56297062985111⟩,
  ⟨1039, 6, false, 1038, 9, 321132857281840772941483291, 607883137442159287677613269, 891569569922223750481590, -347807001005, 475111365904, -1936917550329, -1258817139413⟩,
  ⟨1049, 6, false, 1048, 10, 111715750507083683892512423613, 191482641691257300414601214832, 1448426594400313751186390377, -40092437292562, -3530319842987, -16109476508645, -39781898344872⟩,
  ⟨1051, 6, false, 1050, 9, 269810470439604921577105674, 541624340893415812420467613, 744447113221487249330915, -112527753947, -842538796231, 1736095916288, -231246755059⟩,
  ⟨1061, 6, false, 1060, 10, 724808134934621134027168676464, 515602929967598909704278760237, 344749611060573442053458699, -17369823848173, -2345228771640, 16724313794072, -95836061110457⟩,
  ⟨1063, 6, false, 1062, 9, 44308432309909453617655610, 54657911325321840099631558, 892830389144408576732797, 163559674937, 615198536962, -2470646194160, 674718717673⟩,
  ⟨1069, 6, false, 1068, 9, 321815026828099783366191349, 1637348658623529183954573029, 107885077979673122805647, -1032605658038, 571350615161, -756090659881, -1233180349600⟩,
  ⟨1087, 6, false, 1086, 9, 1126236674588114250893224916, 1107930232214449731421651292, 1261412603637427972662209, 474901923695, -865419569247, 1658374288808, 1082161232231⟩,
  ⟨1091, 6, false, 1090, 9, 1493210494119269858788688166, 1208500313548584712100954976, 122930130229167609674202, 550772394123, 1087910718763, -1512474602542, 656889618325⟩,
  ⟨1093, 6, true, 364, 9, 614466320206564189996224810, 79402718027267829395275798, 257807484269700260183180, 1031019017967, -638418774077, 431450443100, 1708420941403⟩,
  ⟨1097, 6, false, 1096, 9, 8272817946697434944123739, 593021810374321421331619802, 692101280056669709297971, -81684992811, 1330078216556, -1592104169912, 249243686301⟩,
  ⟨1103, 6, false, 551, 9, 584132865234660644324886531, 1822325695834530462167770679, 530558329159920974030557, -46412622103, -1425509648909, 1528544963559, -255346548010⟩,
  ⟨1109, 6, false, 1108, 9, 2270155450099861667945440867, 1231152573483539570691032942, 1823369415481740426698304, 1305264534178, 199611595807, -172062196041, 1726573500853⟩,
  ⟨1117, 6, false, 1116, 9, 1085849208384914264482411736, 2031219440063937304531702918, 1079973876786015078223647, 1201881847571, 691524892817, -383926561777, 1795440042592⟩,
  ⟨1123, 6, false, 1122, 9, 2805884476132088313593477030, 1229076817850861075018038497, 618885109919764522674487, -564238614794, -573324153071, 2318279472757, -2127458065111⟩,
  ⟨1129, 6, false, 564, 9, 226933482063601200566961010, 1961995232560892830858000385, 943679927912447604464481, -1082000588531, 434540421366, -945504983423, -2059907758253⟩,
  ⟨1151, 6, false, 575, 9, 1971050950221668427786943137, 1040271948133570143799897479, 2845054038585702176289087, 839803988337, 205126284787, -839000376817, 3463030552606⟩,
  ⟨1153, 6, false, 576, 10, 1082296210897716772191182206927, 266081728878435675782575450314, 1349304671141354931768275815, 7174786477945, -51805204000136, 67971135907398, 11161093183129⟩,
  ⟨1163, 6, false, 1162, 9, 2087959123684818543998948984, 697233222093451105473478161, 2323610973136116994826534, -1517527293113, 400943784154, -620038047425, -2041650872767⟩,
  ⟨1171, 6, false, 1170, 9, 1180574020971202932466187287, 1739007661783445103976457672, 2991339362401566138005135, 1019037809434, 376447128119, -1287760645103, 2993766605556⟩,
  ⟨1181, 6, false, 1180, 9, 3024950396320071683156266436, 4134663510873775335643136991, 579381422280643275445677, -341368012324, 1842149473841, -1848529843777, -1110679433516⟩,
  ⟨1187, 6, false, 1186, 9, 1662107272315297032991811976, 3498863900202425082669277757, 1678654280322774277950217, -528561575244, -1240110607063, 2701804597315, -1117102128429⟩,
  ⟨1193, 6, false, 1192, 9, 1924408805570685517908461735, 3182516647433766080364052783, 4911161509096859755556, 490440334210, -498500313061, 4368973651391, 3925601728115⟩,
  ⟨1201, 6, false, 300, 9, 4620473160978749768512259280, 964443000036653605833323912, 453265309720680806426436, -2155438164647, 262991011212, 783937484163, -2103857461331⟩,
  ⟨1213, 6, false, 1212, 9, 1598722614512128491924805659, 1436454462325937290267370082, 2380746116931045531361003, 996741956975, -1882680350901, 2104248429621, 727651311704⟩,
  ⟨1217, 6, false, 1216, 9, 2274526031867627608313203521, 5533241681579291101806358320, 882519858672111540666319, 319655507404, 367032457049, -7372999429729, 6587901206630⟩,
  ⟨1223, 6, false, 611, 9, 2449119540586497556911180535, 2598035691891657480775689454, 3007067201003045284916297, 1629336868034, -719599652969, 1825364931333, 2265679610906⟩,
  ⟨1229, 6, false, 1228, 9, 5398510820002008513311782382, 553590649642685976368454402, 3165756669419589456518066, -776137690016, 2054233057103, -2068123064495, -1232416984461⟩,
  ⟨1231, 6, false, 1230, 9, 3678256173520567029932475655, 1578164957253035482547628537, 366184212693795407581613, -1193600953409, -816154046925, 2270232313213, -2865464766824⟩,
  ⟨1237, 6, false, 1236, 9, 3710545065164634831578157778, 4138921825876643961434486762, 1372235264353190084849476, 426745665247, -2172549213938, 2542357885717, -96458551975⟩,
  ⟨1249, 6, false, 624, 9, 2164008096460552227422064841, 1080616930515621721720549301, 1574810102717435159219313, 82244278279, -909015672338, 6429496177043, 947316422973⟩,
  ⟨1259, 6, false, 1258, 9, 1121605215366481731598402558, 4956370739873966926218554235, 3733813906564228270513880, 655761557783, 1394093611874, -3826178391014, 1492179303795⟩,
  ⟨1277, 6, false, 1276, 9, 7623361955273183327296731799, 5446413058595551550361799268, 3756450936251488334661291, -1490591408053, 442938382577, -724523914933, -4528964178380⟩,
  ⟨1279, 6, false, 1278, 9, 6156730486785366280414787625, 4681068521625734644197037471, 5597139779321602684987962, 389724180683, 1040753023144, -6033861140348, 2260796689603⟩,
  ⟨1283, 6, false, 1282, 9, 2240393988960965163934715948, 5837247745200082947078958890, 5915866280453146324110543, -1069493648246, 455540251713, -2689633343227, -5719290311465⟩,
  ⟨1289, 6, false, 1288, 9, 79173451232582851060571951, 5303529985981036802649199089, 5096438598421371057971248, 1667132000273, -973175564247, 1992841387535, 3408137512232⟩
]

private theorem certs3989_c3_ok :
    certs3989_c3.all (fun c => checkWieferichSafeCert c (2 * 274597823635 * 274597823635)) = true := by
  decide

private def certs3989_c4 : List WieferichSafePrimeCert := [
  ⟨1291, 6, false, 1290, 9, 8069388880754191616618147587, 8351679326939701647497186101, 2590405737195376096061899, 471341060657, 674807590713, -7723749302016, 5313074479409⟩,
  ⟨1297, 6, false, 648, 9, 5228288349113198497048276833, 4402677531895519279621775691, 2745945998696662592573126, -110826901363, -1942767258006, 4163158860268, 722994104669⟩,
  ⟨1301, 6, false, 1300, 9, 4594597874968086987356479424, 4436978693516885789543274801, 6829321184067129691941576, 138212971229, 513258932448, -14858694520665, 4205710143989⟩,
  ⟨1303, 6, false, 1302, 9, 1486854786705097167716201590, 9357923611276628852213144858, 6456392129603039521123368, 1254795166881, 104268290123, -1173000186047, 6524426559180⟩,
  ⟨1307, 6, false, 1306, 9, 2120627265182620834685201866, 10524743055583910970968887217, 1144689572327500021647411, -520437718067, 815705653887, -7546144154479, -4534568793584⟩,
  ⟨1319, 6, false, 659, 9, 2068373992984066963400915017, 6496103629499716586497831138, 4392738260624000608227615, -441375791840, -2467206726791, 3669146274711, -246466158911⟩,
  ⟨1321, 6, false, 660, 9, 1669604703410175585489888928, 708194148711461565001293349, 969301685000553883228431, -215636314429, 1896085700188, -4734918676384, -1369143752661⟩,
  ⟨1327, 6, false, 1326, 9, 4333859055370792521631724914, 4994083411257161338116902749, 775506143686335834496606, 908324557746, 2072726062663, -4135514045083, 1148942690962⟩,
  ⟨1361, 6, false, 1360, 9, 14533670800668355611403767891, 9679029955947345072592185774, 3201374730827359544869559, 996872117358, -2534663927491, 4068907032001, 1463666069305⟩,
  ⟨1367, 6, false, 683, 9, 12021416781097726997384341408, 8258662191763777401818855942, 11012135206174943030560129, -1086940627659, 1829387077009, -4573405618474, -3521374433925⟩,
  ⟨1373, 6, false, 1372, 9, 13729266633503722779612660624, 13464021074946078406891866773, 407140545105147763240595, -295723668530, 1175440776211, -10229595314281, -2044411533603⟩,
  ⟨1381, 6, false, 1380, 9, 11789371610158657218529471827, 8968873036134222583169465777, 3555773758938008951297658, 1811626145551, -1752971296504, 2910862873689, 4486037953735⟩,
  ⟨1399, 6, false, 466, 9, 7669122876686665946432707011, 1901002309936789487816943285, 7366195604098059208291783, 574533292416, -1848898089725, 7196606875925, 2381024033861⟩,
  ⟨1409, 6, false, 1408, 9, 19838403685622139974985126579, 16276562986595727081286185554, 980704719344969713339926, 1938788932964, 3149451843871, -4334010259987, 971951858421⟩,
  ⟨1423, 6, false, 1422, 9, 13119945873681953652119818468, 8387832706269167943775048657, 1445362788177590773644308, 2858059225591, -2218144081858, 2357060702534, 4053263450099⟩,
  ⟨1427, 6, false, 1426, 9, 695152717911408684197267903, 16952847250303366882202324417, 720113334718638217467580, 3692937486448, -1506148759845, 2277735976541, 3727108639357⟩,
  ⟨1429, 6, false, 1428, 9, 3247892335218949891702409644, 11292106608455514550356250186, 996754296124397932126852, -2206618656393, -286854196796, 1172707466543, -7727629852981⟩,
  ⟨1433, 6, false, 1432, 9, 14635878013956190600314951330, 8160848098238776767392833894, 17461236556217994475095736, -993280356791, -2356478844744, 6814526974164, -1734915590375⟩,
  ⟨1439, 6, false, 719, 9, 20364739024398025637343165106, 12048160204618277749052189079, 8932347761430062375127811, 1821319501294, -683172379443, 3482412719869, 8788613706331⟩,
  ⟨1447, 6, false, 1446, 9, 15985131179196746515582161770, 5140068190112397208858318155, 17088562128220507167347028, 2001732546985, 2526793954129, -5540202629784, 2608151760385⟩,
  ⟨1451, 6, false, 1450, 9, 7915636263309526259775757245, 6049527743145064878740422737, 3773491180137804941243051, -1631602996093, 3595247121330, -4176403693253, -2839995074227⟩,
  ⟨1453, 6, false, 1452, 9, 6021664596122984055043317939, 239246341649710127234362857, 17302035681374762345114118, 889977341119, 1850283388723, -8574968930452, 4495103150235⟩,
  ⟨1459, 6, false, 1458, 9, 18438253214766675661559972907, 11635106936708360206287640356, 9945931439136553213446804, -2322394747465, -804537341072, 3436967643938, -7650445739769⟩,
  ⟨1471, 6, false, 1470, 9, 1127372814415771597463918365, 21724059413426249226662634250, 21291739139114842479109794, -462921109137, 4572690332129, -4786939230554, -73187046135⟩,
  ⟨1481, 6, false, 1480, 9, 16364324242614398388526473987, 3794420690783145344083935957, 19443089000566449500806384, 3309346543878, 2684918826635, -4423794321227, 3404472849132⟩,
  ⟨1483, 6, false, 1482, 9, 22785399793167331663851065579, 12481513934480014485599568203, 20610361903011366593140025, 1270350196667, -121513410826, 2354905174444, 18191187962091⟩,
  ⟨1487, 6, false, 743, 9, 2629265451273143813287235537, 30425056513974192335148301199, 17032230516352515654093961, 2448065503304, -1105385337135, 4745977977719, 7621859166989⟩,
  ⟨1489, 6, false, 744, 9, 19661696934851118000204889343, 21619206777575190459124514582, 6591377064175345865431237, 4681591717905, -1473788769763, 1506023792212, 4687254828725⟩,
  ⟨1493, 6, false, 1492, 9, 19974934676753278406385263977, 16536383780678784322948673950, 17508639054176919906470581, -3200508876435, -217639878587, -982826366422, -7780474870369⟩,
  ⟨1499, 6, false, 1498, 9, 2183881317548192005573950077, 7235396219748529952652284674, 18619421106412806236958492, -378025235027, 4399299298880, -5711385241790, -969364314363⟩,
  ⟨1511, 6, false, 755, 9, 6440703780802258047758665037, 30860499226032217797593036555, 19872536895767162837596914, -1657445428033, -2954312610390, 7289247848053, -3400965414067⟩,
  ⟨1523, 6, false, 1522, 9, 34040889120140890631955835824, 24962168410619756047498194166, 4027090910256225760676050, -3385153110703, 3730178935606, -3782970377428, -4382535796071⟩,
  ⟨1531, 6, false, 1530, 9, 2215839108999151798545379781, 34632832265425333787804556690, 6585867711942518939969503, -5342174850143, 1442528732703, 983446059901, -5916011574908⟩,
  ⟨1543, 6, false, 1542, 9, 30884621479564890686274926707, 10529833138986649998541406245, 22953867711642584562097466, 3373554393589, 2608327153497, -5333883994469, 5400452365972⟩,
  ⟨1549, 6, false, 1548, 9, 50705905106769841590802255705, 37608178999657123817895021584, 18744583116452667684421490, 3818035896217, 640700706757, -1824779781924, 8374817122549⟩,
  ⟨1553, 6, false, 1552, 9, 7164325051280785510830810399, 38847079156853432340924890805, 14284660347071411815872551, -4315564560959, -2325961342762, 1234365642428, -7175037834775⟩,
  ⟨1559, 6, false, 779, 9, 49505525197348498741736029550, 7153328593342392551130457962, 4950706748190289447230202, -569674641495, -4324410181564, 7925487030274, -1092558194143⟩,
  ⟨1567, 6, false, 1566, 9, 20581213948174993926584653802, 49648091391983674949903382324, 3895107137843008771235857, -148747241859, -3775856138447, 9685828290371, 1467681356644⟩,
  ⟨1571, 6, false, 1570, 9, 52448965630624567362828362937, 42597820403739762189771869168, 24942816279274172895884699, -3415794056321, 32433143250, 766024369045, -10869473612891⟩,
  ⟨1579, 6, false, 1578, 9, 907533757377079438801970911, 34056634684718623628864064335, 23035132646813461863033732, 1439542806257, -2532886359102, 11854243103070, 5985457241453⟩,
  ⟨1583, 6, false, 791, 9, 9998918756895325112209361596, 13461759956486901914299179260, 9285148325011605526690034, 5305046323133, 2268655118087, -2759538270146, 6252805803183⟩,
  ⟨1597, 6, false, 532, 9, 46781301566190632619789642253, 41995946239989410326567298467, 12598790532769643629331122, -5579249566259, 3712039448472, -5594615156482, -3861129976523⟩,
  ⟨1601, 6, false, 1600, 9, 43546743260825472610090058842, 41913528918472526116310075098, 22254339073584234014377585, -4614355469309, -361647437556, -547255517576, -9397369907573⟩,
  ⟨1607, 6, false, 803, 9, 67882665329408461642508655113, 403352617357423150574271942, 37251767402587049190857780, 4729566421589, 104064609089, -2570361376458, 9347294186651⟩,
  ⟨1609, 6, false, 804, 9, 1945610010290902448310373945, 55997874093871507784481122271, 17302624531557732040820291, -4836602621427, 2307370773112, -5157629220559, -6827173891619⟩,
  ⟨1613, 6, false, 1612, 9, 57935041558299210321617015677, 6218731126661380310217808611, 17202965720937655532957659, 3676090961645, -3315943111504, 7150064633179, 6015326449749⟩,
  ⟨1619, 6, false, 1618, 9, 40889317316578863520515116659, 21466211458996816917190990431, 44049810415706011075736332, 3487997636921, 1680816758850, -5254193193114, 11001219608021⟩,
  ⟨1621, 6, false, 1620, 9, 68935650598682562767869583149, 30139977950762773070773397668, 13188050864771590888175587, 1968456603543, -3606066830756, 11060694443432, 3955626228583⟩,
  ⟨1627, 6, false, 1626, 9, 9408051498429085768866065949, 4730423564773807689652772821, 45289421428663715445225735, 4980646653387, 790790967614, -2628827114183, 9441201294637⟩,
  ⟨1637, 6, false, 1636, 9, 38546486041976178510597079091, 31572330128848783791504702775, 7719674974680560530997377, 5247785574391, -668736176058, 2653876532784, 9488639005639⟩,
  ⟨1657, 6, false, 828, 9, 58980219465762219246444054649, 38449505396306850106856597261, 46018591612022115645879806, -6847107722921, 2816434891964, -505098328257, -8092137764093⟩,
  ⟨1663, 6, false, 1662, 9, 20463190221929580489177211983, 65306129504312383178816912655, 2566857283418215212756933, 2992063803039, -218831462944, 465475260238, 19516873916191⟩,
  ⟨1667, 6, false, 1666, 9, 15839164580194398088938536853, 13096022870902541966074229103, 12287902876402941053250809, -4473339042079, -3226509636449, 4829559157470, -9847258407709⟩,
  ⟨1669, 6, false, 1668, 9, 42660246740775280539875590573, 38666354062180116087980174446, 24181978277465107271946411, 1426661909203, -3574945520933, 15127769253665, 4294334041332⟩,
  ⟨1693, 6, false, 1692, 9, 19297985335660641366947822176, 50586402946638715735327595808, 46185478453197883087839894, -31236199138, 1151859339269, -58557925057829, -1345566808500⟩,
  ⟨1697, 6, false, 1696, 9, 1902591966571879642957544877, 49518387716136159880730315526, 58924284926266964557516296, -6300646369391, 5167290550194, -3796403589878, -7802644294619⟩,
  ⟨1699, 6, false, 1698, 9, 218966651178140822671220017, 66161499829009273540999556377, 38668668411732206420107753, -918991127555, -3937350679314, 16600766289544, -4425440006747⟩,
  ⟨1709, 6, false, 1708, 9, 67112807579002314549468417998, 101219108209873570782276054245, 11938633566406014072362165, 3495346971360, 2930286575917, -10316729222053, 12169426256807⟩,
  ⟨1721, 6, false, 1720, 9, 49963357802827320272136074238, 75599399274003183804665351998, 19024284268746080414370463, -3533376759727, 7915180856042, -6994719028158, -6110960868475⟩,
  ⟨1723, 6, false, 1722, 9, 133713934800678027712786323721, 55471030268195350170707134222, 30190696837558798671425315, -695402607379, -696147094613, 55577306589608, -56061323840163⟩,
  ⟨1733, 6, false, 1732, 9, 53719098800479131532595087503, 104423624093639182607012905554, 24574352276949344307105024, 3637976235647, 5793631881532, -11525091005080, 4008729289023⟩,
  ⟨1741, 6, false, 1740, 9, 123982725641493990840792276809, 122254206088849673859090681186, 36408636052109988231663949, 6170776708587, -6609537585115, 5402090605126, 7892678050813⟩,
  ⟨1747, 6, false, 1746, 9, 145401264126340645845181694193, 59324429408526963899162407565, 20434556610668504865965739, 7471174924262, -4294561828241, 5289314443271, 8572874652375⟩,
  ⟨1753, 6, false, 876, 9, 97924731932528298818335678797, 95029000624072794719166539263, 59380540756255341677345990, 5257061728449, -7035929968307, 10084077893594, 3467077692947⟩,
  ⟨1759, 6, false, 1758, 9, 38465043498422316907493239232, 25221902409091235708729979226, 84821049809552335571168140, 750110713783, 235670875376, -34711894664072, 111274511444103⟩,
  ⟨1777, 6, false, 888, 9, 140931486352953963972816590470, 5144735681109619626444531271, 81950372744165851386047702, 4683667142964, 585100430923, -1502193311215, 21040551817499⟩,
  ⟨1783, 6, false, 1782, 9, 179623815116413295086518695992, 74092482167709006265139149709, 78184206004496439267981754, 2401323694381, -8392099722821, 10595896739590, 5505996697871⟩,
  ⟨1787, 6, false, 1786, 9, 134197559070092802015873918943, 17874079595654484443517957858, 64765363779692002575470628, 8722595175215, -597894429983, 875486345447, 11862032901528⟩,
  ⟨1789, 6, false, 1788, 9, 121032546869163889398800656873, 89648340507914696781847560892, 70300349141638130980730029, -6064417565095, -721601566446, 3154868013001, -16926497291653⟩
]

private theorem certs3989_c4_ok :
    certs3989_c4.all (fun c => checkWieferichSafeCert c (2 * 274597823635 * 274597823635)) = true := by
  decide

private def certs3989_c5 : List WieferichSafePrimeCert := [
  ⟨1801, 6, false, 450, 9, 189261546329245039461178778552, 43551395015114800325746199330, 43323733427633961140046076, -938921288353, 8743568619191, -12339157703930, -2984342920107⟩,
  ⟨1811, 6, false, 1810, 9, 169862137353894706080441872802, 173156724473227449203241582637, 104419303311150031200567980, 1485276246459, -4826997591059, 21633586630427, 7593553153632⟩,
  ⟨1823, 6, false, 911, 9, 38057725213097767956502090459, 136218393348165810389448195, 78946703713216021451459196, -7137303998839, 1308606298981, -3757294692061, -16401782282160⟩,
  ⟨1831, 6, false, 1830, 9, 166714972777569601602065791342, 212732492152914441353742529425, 125148711737956150837453945, -7651852970236, -288927548211, 1851988827327, -16439806805779⟩,
  ⟨1847, 6, false, 923, 9, 221104526505981897192735981476, 43946484164875147761126672904, 36404282658820615771434141, 3011718244853, -4459527450658, 19564495126673, 16000143050659⟩,
  ⟨1861, 6, false, 1860, 9, 149837622671226345741911243441, 55219251097535819231124617591, 123665280860969341439652571, 2886830661587, 4105078024677, -22038703046500, 18497673161663⟩,
  ⟨1867, 6, false, 1866, 9, 258638484125805650868184534450, 110748434714321526867409598242, 73518633864150059747815391, 7473005518733, 7417675100833, -9470751632908, 10353560811369⟩,
  ⟨1871, 6, false, 935, 9, 201281822077822072054968895318, 225682142475397169796987890125, 41227970404181756242383465, -3521676144223, -5780612459919, 17800850645941, -13423336140634⟩,
  ⟨1873, 6, false, 936, 9, 171754393464897359511913555398, 57540084339401602894016938460, 145022964457468709809401874, 7114464584657, -7065017627001, 9823674512231, 11533834118450⟩,
  ⟨1877, 6, false, 1876, 9, 273999239801075227804744632166, 182308652628638237291636420058, 73797251968468533217037578, -11605815400513, -1232828496733, 5466442233878, -12694448863139⟩,
  ⟨1879, 6, false, 1878, 9, 137786847989432422262389580497, 207700237021880868188142562945, 46391614826592596156250150, 11086929417658, 1449684579219, -5388660763571, 13310717347564⟩,
  ⟨1889, 6, false, 1888, 9, 226602813577273595381928465746, 77142774488261317305895888683, 137506116328207270937589419, -9447455852646, -5836159898077, 3067665803023, -15265880293085⟩,
  ⟨1901, 6, false, 1900, 9, 322900908393344101640487474382, 270345202071874682287139598489, 56876659058170113303533347, 10595946074156, -436687806875, -531244006141, 16117865555196⟩,
  ⟨1907, 6, false, 1906, 9, 164268425845400870728833378585, 170760297264669263975792988596, 83712753100764829516980579, 483433610871, -4143811082779, 41751109243411, 3925311892192⟩,
  ⟨1913, 6, false, 1912, 9, 182961405385308956953937708608, 330893283494538124264994715493, 138148896754249442027341109, -1070437595886, -12307092880949, 14893116096233, 3674546654386⟩,
  ⟨1931, 6, false, 1930, 9, 103974148505721397529346910274, 44737559850388315053636785694, 184826946087688414013152740, -5151688733789, 9412029729119, -13383103456740, -13073296584329⟩,
  ⟨1933, 6, false, 644, 9, 14430325730114343700608031843, 47608759614372662866966258831, 70960105445429486803035443, 8924831072629, -36765661598, -3006714488852, 21852496411253⟩,
  ⟨1949, 6, false, 1948, 9, 152705145851379817201979377180, 261616830955438554073883167101, 194869720387779292825546596, 10506828635417, -9662299700477, 8451651244206, 12044007085667⟩,
  ⟨1951, 6, false, 1950, 9, 342184727471028412415327228154, 64200715219188933544020153873, 51443142536668778495160464, 718093277197, -14113208761577, 14553768302869, 6296850809204⟩,
  ⟨1973, 6, false, 1972, 9, 73243254578716726915471782693, 283918086339407124154248324185, 139708632633965777744505594, -2443008662461, 13504234644861, -15773571956095, -6800494924726⟩,
  ⟨1979, 6, false, 1978, 9, 19310953338902020769521662020, 427755231096247880583914557834, 142006356108801680108817192, 1273711814174, 1724169401105, -87759123377153, 65916242714904⟩,
  ⟨1987, 6, false, 1986, 9, 153860699808180706238899648246, 463287479115174720772564728963, 27135689311917278545937582, -5487297182183, -13456677751834, 17008922797249, -2570181519585⟩,
  ⟨1993, 6, false, 996, 9, 215632268913542150050793288536, 226943634792087642127920544735, 50993239589323040508746014, -11068476471449, 8120527201173, -12921545133764, -13008966288821⟩,
  ⟨1997, 6, false, 1996, 9, 290351504611132961829899236844, 294740304439919410269740222538, 72070119703716703127488910, 7675267484244, 14244480560179, -11316335339287, 11953819347927⟩,
  ⟨1999, 6, false, 1998, 9, 46415240019928613231940100225, 247412703260169802206941689285, 122779082997878573013936909, -9266208306927, 13168091526767, -15134455682417, -6009566235806⟩,
  ⟨2003, 6, false, 2002, 9, 292196501575319014621022583936, 475933710438509420203818380435, 246231554880714376029025786, 2117191854295, 1569293303727, -57575132803913, 79697976242518⟩,
  ⟨2011, 6, false, 2010, 9, 232372064182752319284500606244, 359460615763329662714505903364, 17820130092670779351260982, 14499239814519, 1615887904681, 1354586503355, 18599050503244⟩,
  ⟨2017, 6, false, 1008, 9, 445287573571736247910670995886, 20581783413851031725730461160, 93776975851324324887396570, 9990192129542, 13823809019601, -9293461304961, 14560656109640⟩,
  ⟨2027, 6, false, 2026, 9, 576037658826438407739161419703, 197607364446405936985607127042, 146840593197478129307555342, 241701280101, 8927723956976, -31891121957444, 1138215351437⟩,
  ⟨2029, 6, false, 2028, 9, 25502243859411705526251011034, 233599770147624868532424146038, 52945650098584620460515075, -2985388117975, 15984530514269, -18309848377844, 1817770887477⟩,
  ⟨2039, 6, false, 1019, 9, 1828177230897564677083070114, 1392908759590758643859301982, 49696874099980919878929515, 5036009463669, -6432132307751, 27724974092642, 23915733835431⟩,
  ⟨2053, 6, false, 2052, 9, 89862983762905532252007605194, 566052126833592515068519517613, 31845275725824527985552080, -10311953309185, 6855679911844, -14393438890769, -21034301301245⟩,
  ⟨2063, 6, false, 1031, 9, 59964390199635862486198062894, 186541824979199285744430439224, 27394271816477246572561237, 7153379038987, 6841802404891, -20905648627817, 25870055137802⟩,
  ⟨2069, 6, false, 2068, 9, 115917296962828073917544030899, 682370276494936015453644617400, 254335210374377827400626553, -2547035068884, 15987032906495, -21716348663423, 4466950861416⟩,
  ⟨2081, 6, false, 2080, 9, 486192319021083857658057634541, 274261990112843482982665019584, 234461138523917903648955200, -420200867764, 13756391486913, -25668945921305, 3352226468366⟩,
  ⟨2083, 6, false, 2082, 9, 53607055095819416103808725678, 259943025717776982709368558200, 209733856538718420082274617, 5954594757791, -6697849773396, 31399314735483, 24201276181403⟩,
  ⟨2087, 6, false, 1043, 9, 588286664424978626693177165498, 163259729830785944022112545262, 140311305852894913514102209, -5508309156598, 1282014751601, -13451109174193, -62206677562736⟩,
  ⟨2089, 6, false, 1044, 9, 634724645768690325398179181923, 305816658604524355493624565738, 304882774513709501351828346, -2791910343939, -13094426108824, 27327018183880, -1731769581099⟩,
  ⟨2099, 6, false, 2098, 9, 19173752847803810213187932313, 309950221961105669674251361270, 87263040293567541409875178, 3951642950871, -8782257267092, 34712815876082, 18203376000367⟩,
  ⟨2111, 6, false, 1055, 9, 51750685782370096870644690386, 330138584512300476796137930720, 140569947966307527986905984, -11293688711784, -15933517568417, 11794491011369, -18279597397987⟩,
  ⟨2113, 6, false, 1056, 9, 360203472698051653834780033537, 665982687402891122103054874876, 65240923386262871109238597, -15627405781709, 5754041713343, -6194612341653, -23146949070638⟩,
  ⟨2129, 6, false, 2128, 9, 372892856467771592347841329083, 828508034258344965419467952863, 6685049034801182571317721, -11981595736668, -4425444128669, 5971594148993, -33022585170383⟩,
  ⟨2131, 6, false, 2130, 9, 567284594531659128025861432825, 757964050865603336720771033644, 162121763533916082442086466, -1213995793259, 4943616446698, -81681076721323, -17687768910393⟩,
  ⟨2137, 6, false, 1068, 9, 529959742138154829651020010936, 671480168366081287444243187043, 211855629764217409569487476, -4174161225880, -13381219684669, 29701107946309, -8986185497070⟩,
  ⟨2141, 6, false, 2140, 9, 478981624828376764597617691509, 773778536556530552268250879722, 139749981670049559814126005, 19902171327261, 4105959750475, 3112713896756, 22825818580161⟩,
  ⟨2143, 6, false, 2142, 9, 383754092233334240520188633557, 295297818439437688509752236649, 303966968838011444992277314, 201216287767, 336026778339, -974350002093718, 583477628062297⟩,
  ⟨2153, 6, false, 2152, 9, 324521616122101900977688683385, 134094444490200298642698447546, 265158809085566924523183755, -16244428399939, 14151915852599, -16211329110245, -14298472750554⟩,
  ⟨2161, 6, false, 1080, 9, 1024140794463564771968750494242, 160767610418658017979836679347, 46329841965349874751929668, 20660866803185, 3825257501838, 368841889018, 23087455910909⟩,
  ⟨2179, 6, false, 726, 9, 1084066148778645174396186682080, 845991949240486331002692088788, 101823298724132679692271543, -12693341371845, -8317669665317, 22616137824758, -25219014750455⟩,
  ⟨2203, 7, false, 734, 9, 1043885093319338265774339182546, 772103114438443646021938635161, 307369716548254814719059362, -20143722829830, 9401343337477, -20252402106313, -18088714859262⟩,
  ⟨2207, 7, false, 1103, 9, 1181727751226274492481148663091, 40582513597945430004839078624, 357267638312145905027677627, -10947068098238, 11109157999023, -25322252442823, -25721479469444⟩,
  ⟨2213, 7, false, 2212, 9, 176907637645654583985415445391, 963699346199798295220944412420, 212879360862747512158563435, -19262045801413, 6189385569563, -4862757171544, -28301535845573⟩,
  ⟨2221, 7, false, 2220, 9, 1133949786153786405210634338788, 1007047940739368147087670315017, 103175950606692447813477057, 19605725090209, -9223975469092, 15379777372235, 22964125048949⟩,
  ⟨2237, 7, false, 2236, 9, 994642214228997207817533276174, 31176766024960635633626227091, 188002771361116624667312294, 3479984969378, -7660825926941, 66303493215067, 34237960713433⟩,
  ⟨2239, 7, false, 2238, 9, 1254262414931789772707634562405, 496900739710115968207368039609, 284498206236826880126277293, -18501029215363, -12979768603604, 16457543570446, -22591784333219⟩,
  ⟨2243, 7, false, 2242, 9, 1324019584063726377732028783295, 556318791553554810199946416557, 264963197865456467143559497, 5076315839935, 24185830124027, -23503653582008, 14225736752391⟩,
  ⟨2251, 7, false, 750, 9, 244939760500430279077988235028, 1379440496811260667418043101736, 307795544770981301001964019, -9138288844357, 13112679138987, -31173072292633, -27403096498390⟩,
  ⟨2267, 7, false, 2266, 9, 93529494860478761727336154682, 549155281876082197528465356887, 589079815730509727051567884, -6242149292797, -3013224130251, 40670353396770, -92125359572743⟩,
  ⟨2269, 7, false, 2268, 9, 414115184603851733666406314017, 867241908424728509307195499548, 252132039936140098264156306, 8808641002769, 2079991922775, -14502123085199, 76332279267464⟩,
  ⟨2273, 7, false, 2272, 9, 791473358043844087400919585391, 1555979416330086289328881469783, 558563248287197657258357413, -8790487732591, -3447873167132, 24225897625279, -71553435410483⟩,
  ⟨2281, 7, false, 1140, 9, 973393132052679160846691560508, 1305547801885265879299007016159, 679991826682770002027445883, 4032311273704, -13439393404545, 51622065974225, 9686536703254⟩,
  ⟨2287, 7, false, 762, 9, 1575096406967763559388588845770, 405754835088141140453126882399, 10842691552069672898141671, -6629534128505, 4703722157223, -52716963895267, -75484393033676⟩,
  ⟨2293, 7, false, 2292, 9, 1178427392971203751111563034897, 1289280596626979358502063810561, 271361379176118308449453808, 4663429305248, 7887516167243, -70434572507171, 44750517463101⟩,
  ⟨2297, 7, false, 2296, 9, 1459740821955715852946230439817, 1221940054429731382962135708620, 692978321126814848097638949, 16122526810237, -17480354796308, 29287447679577, 16313851184785⟩,
  ⟨2309, 7, false, 2308, 9, 9973068777238872819484297415, 473333170670362338465313566175, 622930607884185226049978453, -6696604555179, -6378338417551, 61343004346999, -62225048109368⟩,
  ⟨2311, 7, false, 2310, 9, 873100348166106890862184379952, 1128374789842736312203535022188, 170362800549265295688532190, 27031452967699, -5501791981274, -845230239209, 30269514940553⟩,
  ⟨2333, 7, false, 2332, 9, 1662535877524186954347920861553, 1596678983392310386611222023060, 158583002692830028774512388, -27968633287376, 880304516575, 12095609273553, -31760252452391⟩,
  ⟨2339, 7, false, 2338, 9, 267116499560449747742098987516, 379139431546089988483634920687, 49018410917329253599080677, 1149051811621, -26669877404700, 33352202694317, 5538655809361⟩,
  ⟨2341, 7, false, 780, 9, 1094961635565086320580915925446, 1540206685866923432071340606028, 62303010070459545991549322, 9747962980988, 22023041267243, -34276847331315, 15093357272252⟩
]

private theorem certs3989_c5_ok :
    certs3989_c5.all (fun c => checkWieferichSafeCert c (2 * 274597823635 * 274597823635)) = true := by
  decide

private def certs3989_c6 : List WieferichSafePrimeCert := [
  ⟨2347, 7, false, 2346, 9, 1665399198419559875687317409959, 505916744713737526101619967832, 603655820054759962264396702, 11020875239293, 6044222068601, -38526000097966, 62409910442015⟩,
  ⟨2351, 7, false, 1175, 9, 891357601959431259609074519857, 779251923592055534135241254060, 696482276016687188220575593, 6917236995510, -23294194977887, 37772308889483, 7723310860738⟩,
  ⟨2357, 7, false, 2356, 9, 211178327196022339189782450743, 606467419250750137900074506949, 359736476683720158611295585, -4395232669936, 20635977170889, -44001551257161, -10127018083327⟩,
  ⟨2371, 7, false, 2370, 9, 2191734708348499166213844665147, 1114537052010218928614815600835, 897044832785435532151184114, -22377610956880, 7790780627477, -20415753286813, -37523456753372⟩,
  ⟨2377, 7, false, 1188, 9, 223348840720471753019697417343, 633083696187778492417210526934, 244228475017741912969991158, -20028032906969, 25282237549648, -33386940698509, -8739875319321⟩,
  ⟨2381, 7, false, 2380, 9, 1685996903509800518652362177756, 2348596345724655282914309770315, 630630559065036313034849918, 6354926618785, -9843267317411, 77053208758466, 43192446739899⟩,
  ⟨2383, 7, false, 794, 9, 1482933016157626475832605100363, 1990506017859645843742771215513, 671859230179573791330949747, 13269268394327, -30801305150012, 34482569284227, -1673514852229⟩,
  ⟨2389, 7, false, 2388, 9, 542256032175970303495319980855, 2358196302350478808462691439096, 604197539363899239787922977, -23253497952101, 21189989313388, -12419407063914, -34311682812149⟩,
  ⟨2393, 7, false, 2392, 9, 1447123780660743701584501256341, 1817326799212955666105928332601, 515317334414199611588761600, 17952717141979, 9405996998879, -24299272343215, 47166714750704⟩,
  ⟨2399, 7, false, 1199, 9, 99640451036980309794583417829, 325071389214302849391236147258, 427827222145601474209170896, -23604383196983, 8643953213547, -10966762364734, -42462161451041⟩,
  ⟨2411, 7, false, 2410, 9, 964479329035199806407891047322, 2034919002671642647451396847986, 367746250844401260507925687, 9231014371059, -28197923906606, 32301312245966, 25017572527215⟩,
  ⟨2417, 7, false, 2416, 9, 1195293687128439410910396026728, 1282992284085435751206238408964, 86997556645616845504590353, 3961684559533, -1555928600251, 101321637000278, 254197024756811⟩,
  ⟨2423, 7, false, 1211, 9, 2240034046957275121091345857663, 1063478084408147329425873583613, 613120180108336095931451951, 5857133449865, -27519118997167, 44137808805313, -4542131634366⟩,
  ⟨2437, 7, false, 2436, 9, 447964018980016146544001754762, 1273569693563777135678182292859, 902847663243820202560346185, 15172677502247, -19621410123362, 33735276779912, 38367297118791⟩,
  ⟨2441, 7, false, 2440, 9, 1431854125282819405409165382764, 1812880220720978326580411733893, 833114414355695865847602120, 16936369878445, -22350396715224, 43785594307569, 16643047760557⟩,
  ⟨2447, 7, false, 1223, 9, 1429412784227598825860590222115, 2181931937937097433469176608574, 358258743001513931678411778, 24917565633379, 18207467865141, -16281842018020, 39692798798479⟩,
  ⟨2459, 7, false, 2458, 9, 2418493417030043050767519365578, 1231670960299968194225697763196, 1197386351229634607178427408, 25593985871669, -21667512833136, 30331499269739, 26553010259693⟩,
  ⟨2467, 7, false, 2466, 9, 3334734098230865997919813877152, 736367747643190767539400898033, 321336407176252864811135180, -8608704489142, 22984891054815, -52027842261747, -20461013846158⟩,
  ⟨2473, 7, false, 618, 9, 721166079103145681218744181970, 73183395428428520946903014065, 1092536449021726683847340233, 8796570056297, 22929414028972, -54996152872655, 15675496966693⟩,
  ⟨2477, 7, false, 2476, 9, 372101410273850261055362938626, 2033313854312460280792414322512, 389196996719060791534255098, -8129271205029, -17578631740708, 69437235324610, -24173515333669⟩,
  ⟨2503, 7, false, 2502, 8, 21661698433280089802213573, 714399755145643418117169577, 111477266952749045813271, 164217123214, -738103299729, 784146360927, 223582001836⟩,
  ⟨2521, 7, false, 1260, 8, 203666125999589171233074722, 1423298773881787570597229294, 306931716923383391346, 646739065797, 301960054970, -146056180895, 932453746503⟩,
  ⟨2531, 7, false, 2530, 8, 402456246784980462700682067, 1378339468074965788529717094, 170106473157340748131549, 228471139142, 726080398041, -849031793103, 213929757214⟩,
  ⟨2539, 7, false, 2538, 9, 3506047158833322468084560964148, 200358385709066632070825532412, 1465564409457341911070552695, -34374903539337, -26825379229988, 40568872249196, -18582204226409⟩,
  ⟨2543, 7, false, 1271, 8, 274112718863521999574969068, 535239306237312006240386340, 133188339243311776428449, -95054883006, 535178985695, -1263302734321, -122532360752⟩,
  ⟨2549, 7, false, 2548, 8, 862948791643267567630615057, 418265498773193778373565983, 320449100366740717586145, 171863257681, 654282502671, -929041636410, 531376369319⟩,
  ⟨2551, 7, false, 2550, 8, 1675864942979258287746529683, 566696390564504097854208076, 114588087871652187409564, 624875885543, -447874985583, 382793960793, 850705115024⟩,
  ⟨2557, 7, false, 2556, 8, 622290766255490984271437107, 1667445328790950499205033679, 603917526510271838904181, 325830022645, 466444292303, -972192597666, 801681857851⟩,
  ⟨2579, 7, false, 2578, 8, 128721693475346460028746796, 717719825826805536716954906, 605106306409001061581361, -493999357561, 551782995197, -853568157237, -582736881770⟩,
  ⟨2591, 7, false, 1295, 8, 945506303325486202766529826, 2014077431967673638866057975, 488929281687849387935008, -501642444531, 50324785019, -114339330523, -1551236683074⟩,
  ⟨2593, 7, false, 648, 8, 1856270621789321308330336503, 973173428056402761358468790, 651541362303678079563755, -464899854681, 387036437165, -727066449782, -1090051208667⟩,
  ⟨2609, 7, false, 2608, 8, 1017386482837124490533087827, 2089572158105537059173288218, 722120678793972645102659, 171462163546, 916232516721, -788180499883, 587239648631⟩,
  ⟨2617, 7, false, 1308, 9, 4569862728670945293551151912236, 5142631604556690148342146408941, 946908561016340497485237948, 17245791081161, -36498635106388, 47365056072742, 27327019535745⟩,
  ⟨2621, 7, false, 2620, 9, 3353820222839918481635606391293, 4670856575897137640185882246414, 550443703421554572996348275, 4605102402512, 15054325188965, -135790923235741, 39704019911383⟩,
  ⟨2633, 7, false, 2632, 8, 1993668220443148275899235233, 1872008155660980483454321791, 136894785286988944059942, -901999650691, 205457180842, -155001234434, -937328312439⟩,
  ⟨2647, 7, false, 2646, 8, 1159897656727404584204511117, 531169603065756511817842188, 163093922943623788849373, -521588768958, 254189975687, -901671956171, -1306199669267⟩,
  ⟨2657, 7, false, 2656, 8, 422347402653979542293021944, 912427584694943484323876984, 197496122462498999977386, -358224599854, 499066381939, -1075396005983, -1111463989014⟩,
  ⟨2659, 7, false, 2658, 9, 1141284129174256327399562011674, 757367498573308069291214837580, 1565914796014137110654871296, 35576959749334, -16764062965925, 35088347984089, 53705100272294⟩,
  ⟨2663, 7, false, 1331, 8, 460752367000581395847317661, 1116941232329389155214185129, 567389746057937814880338, -584700012347, 93886786988, -54409326618, -1615558932589⟩,
  ⟨2671, 7, false, 890, 8, 774816751231192792193110774, 1782164275788796071125456840, 484531362778067131839746, -673532577827, 306572451039, -437444102487, -1240875286274⟩,
  ⟨2677, 7, false, 2676, 8, 314564026875680957391198816, 427469679537201394089508260, 16261589808143731552867, -313639364103, -434393941025, 1342218651428, -1282302537951⟩,
  ⟨2683, 7, false, 2682, 8, 491344842640927811489303232, 2605972313789414164477373799, 489706297169240607553009, 547720283596, 768725284075, -992918399589, 433638418237⟩,
  ⟨2687, 7, false, 1343, 9, 5713955488202436366660168954755, 5263815777002990903669506375314, 999836121029686120757226032, -9963402084133, -20543808092513, 104754603671144, -56734129361253⟩,
  ⟨2689, 7, false, 1344, 8, 2572307573656179251303623111, 837226175456655022186205132, 4468237681299499218585, -503534050451, 817981436287, -666149850692, -936714946375⟩,
  ⟨2693, 7, false, 2692, 8, 1880727033358349420659987261, 738068728965351185387560567, 264565741709812370887467, 563750745108, -42513277663, 58123501475, 1817696417404⟩,
  ⟨2699, 7, false, 2698, 8, 1811327243644686176396350820, 1213365214810292436953637543, 121465971223698836065402, 408533209093, -139745102203, 882804958027, 2251857863026⟩,
  ⟨2707, 7, false, 2706, 8, 2660914905083713389196239442, 1648007443267646324162567344, 643251315397286087939166, 623346294282, 649196868485, -620392255055, 1062668553624⟩,
  ⟨2711, 7, false, 1355, 8, 1427447946499459892903611894, 2607977348214933569845188653, 790890860028450699927367, -403010946246, 738770352941, -1098541560955, -656716288396⟩,
  ⟨2713, 7, false, 1356, 8, 1430516757421186047110645693, 258740742449207366122194289, 220587675535607264219724, -955650054569, -209307188291, 510527595919, -1020192311452⟩,
  ⟨2719, 7, false, 2718, 8, 216746232248787496122750936, 1464055690376628359650244422, 140947633039184794698461, -558064870383, -139621193963, 458721650849, -1853934326444⟩,
  ⟨2729, 7, false, 2728, 8, 450268495484763023232155613, 707052012339792400017690400, 179205210507014962827832, 883412049784, 563858901653, -850923442901, 732909334084⟩,
  ⟨2731, 7, false, 2730, 8, 745573780406845716672405251, 2282284785980397001241683971, 407463536687573829608358, -660521027152, 607206340333, -909056080271, -879718787084⟩,
  ⟨2741, 7, false, 2740, 8, 1902173129317383469864801889, 2048790415416589441848254591, 219628048231904757970526, 237501980041, 468497366686, -1898942139582, 1148500222769⟩,
  ⟨2749, 7, false, 2748, 8, 2760022966203637725225189219, 3173315055788969143038162109, 1022657086588188380908095, 736081533361, 241146924319, -756598448759, 1363879982348⟩,
  ⟨2753, 7, false, 2752, 8, 2432557292521588559714150023, 2331914986066825245550710832, 511914972618353811890674, -542930089839, 763950944993, -1100637327952, -658799532959⟩,
  ⟨2767, 7, false, 2766, 8, 400671672635153074510133349, 2567517069021791462636973373, 116132792993563979081620, 444368041877, -745460982959, 1202680441528, 777023203723⟩,
  ⟨2777, 7, false, 2776, 8, 1299337806243929910992693324, 1368936824757718881134727121, 798454988906530723097517, 959333422351, -384438881025, 863918547413, 981379934828⟩,
  ⟨2789, 7, false, 2788, 8, 1400774861186475786192781009, 2436737494479999742982567013, 645812057366726258718524, -908121217037, -298438985161, 483358385539, -1286577995450⟩,
  ⟨2791, 7, false, 2790, 8, 3016112373102821146391212743, 386300816006205783114047177, 1254542311218357037877598, 186524931036, -670608295321, 1910396517931, 204247199855⟩,
  ⟨2797, 7, false, 2796, 8, 2101873467272242758786358888, 3244416609813194363434654524, 670479776511968115610356, -592386687109, -418267532607, 831577900689, -1673541302110⟩,
  ⟨2801, 7, false, 2800, 8, 917952985699127819512762958, 37093651620289421900789936, 685570998582093602301771, -593964226639, 810274027702, -1277069445455, -535206468969⟩,
  ⟨2803, 7, false, 2802, 8, 1646883195011988496156042940, 565843894944311097944329652, 432050911800943057125539, 359578522198, -243740865371, 1635115174043, 2672297388483⟩,
  ⟨2819, 7, false, 2818, 8, 634931771321193050902042381, 572825197707753399062691486, 622704515495820267175128, -278256777987, 592361588009, -1826797407124, -1195224156829⟩,
  ⟨2833, 7, false, 708, 8, 845578300007105173129296931, 4051728494898684535860208517, 1016908100788187208931776, 235109454999, 393295387259, -2682783890390, 1741729400633⟩,
  ⟨2837, 7, false, 2836, 8, 4084488039145744000748148983, 3117272789342417854794426971, 1019676903638632556662544, 89990935459, -612822920770, 2331851352160, 557264050687⟩,
  ⟨2843, 7, false, 2842, 8, 2629836670425206839549113358, 1805688397462834859728169466, 284100075273232549604403, 465244131085, 57287061679, -397183531383, 3177782511170⟩,
  ⟨2851, 7, false, 2850, 8, 3694956440754955202495021391, 1411980627519461662260881646, 755401092696474773312348, -1143067050637, 332742394926, -4905994324, -1337967320671⟩,
  ⟨2857, 7, false, 1428, 8, 4377964303777857974062826040, 1006949858457049645982264053, 100216376557313304242211, -260407388638, 968057317397, -1579316951947, -95415217943⟩,
  ⟨2861, 7, false, 2860, 8, 1104022331177820979985592181, 1128170653205824694847723732, 707188029815810966691304, -389366369684, -486664018367, 1831028355931, -1741064153016⟩
]

private theorem certs3989_c6_ok :
    certs3989_c6.all (fun c => checkWieferichSafeCert c (2 * 274597823635 * 274597823635)) = true := by
  decide

private def certs3989_c7 : List WieferichSafePrimeCert := [
  ⟨2879, 7, false, 1439, 8, 3953724940501072533157728629, 1834387837443135930054441802, 1575688918979094301700456, 383362403334, -571769056969, 2150465456387, 1069107900134⟩,
  ⟨2887, 7, false, 2886, 8, 4456023943247326591618099402, 550120683179313956638319898, 756663334560639768283291, -133527308887, 979823790394, -1721515782010, 113841010011⟩,
  ⟨2897, 7, false, 2896, 8, 1428890913025536749936778705, 2498820885062432611737866345, 967697246816861660407504, -838203829568, -427597462529, 780782275953, -1644796255807⟩,
  ⟨2903, 7, false, 1451, 8, 3937003086815734637946167930, 4241875280910481848514064380, 98060787513182508060156, 784854995351, 1073468304080, -733546588071, 1210514996257⟩,
  ⟨2909, 7, false, 2908, 8, 178135554778063920961828322, 836146624250384171739193544, 418706959460052460750307, -630928685637, 199714951189, -1026529247729, -2469057124624⟩,
  ⟨2917, 7, false, 2916, 8, 1499455220702037195083615522, 5134953507696112361776382300, 1649860250433567820792012, 819012384338, -441331022255, 1128271481291, 1586163384036⟩,
  ⟨2927, 7, false, 1463, 8, 4655213177643505817412594642, 3356058674618282575141794218, 1230860191525313458516416, 227358937207, 685949238324, -2312972150209, 1117250942141⟩,
  ⟨2939, 7, false, 2938, 8, 3824143424570895651246394781, 1897138834389259323529018753, 129889410351493193721135, -524918307458, -1067018015983, 1548029872371, -461593606267⟩,
  ⟨2953, 7, false, 1476, 8, 1988182825673475343121939990, 4723498165200945559178268249, 896440107679466813352091, 1314921721476, -79163925223, 702891907447, 1446852724006⟩,
  ⟨2957, 7, false, 2956, 8, 3833914613778952091669011889, 1766223651607883763810024134, 459821404808134360325082, 462203912766, -1085353952245, 1579326189293, 568269370038⟩,
  ⟨2963, 7, false, 2962, 8, 4988781595013656229400555654, 4807128891066467873188607132, 1672276686329969625982422, -1288191511349, -430026361504, 1013780104753, -1218049474895⟩,
  ⟨2969, 7, false, 2968, 8, 2241880060359474935210340256, 777229107046310425965564613, 259801210288069711510621, -1152390206489, 260499856816, 189530831085, -1807547595841⟩,
  ⟨2971, 7, false, 990, 9, 14143915332753649997497673561240, 478563160694598436132168706450, 1959148389300494292377928078, 24799927357935, 55735115997973, -87299880260227, 48580208143614⟩,
  ⟨2999, 7, false, 1499, 8, 4434093585445862144620153797, 3245987130453388408522130748, 817541618186289820987355, -453404204428, 547388050819, -2261989495657, -2081401252897⟩,
  ⟨3001, 7, false, 1500, 8, 372469283295776547556605239, 4710992303125527013033804513, 932756710667185692980397, 892878966171, 489921219509, -1293773957081, 1745209429332⟩,
  ⟨3011, 7, false, 3010, 8, 4937997046004398369873634410, 2593929539481543399113287883, 1186858052483605918561139, -612618725975, -617246869718, 1641653584622, -2008506534017⟩,
  ⟨3019, 7, false, 3018, 8, 679114582115597392837048757, 2885685285716408750193272709, 443342866171852499563024, 1260115525147, 515970945784, -943961241256, 1427458150905⟩,
  ⟨3023, 7, false, 1511, 8, 6165881875902404459844706114, 6751858809186169539965041938, 2173815618478338816657023, -891685207175, 109298209891, -709371205517, -2500400618136⟩,
  ⟨3037, 7, false, 3036, 8, 211819421985701968291754419, 2362236633890467731233228655, 1961656943971588695808592, -247311020967, -1215838670903, 1916700407825, -212460875874⟩,
  ⟨3041, 7, false, 3040, 8, 6418442562574758314387674896, 7195177088309172019197776013, 254401800304874396162883, -296594844086, -656664968689, 3160356776157, -1111629718078⟩,
  ⟨3049, 7, false, 1524, 8, 3076368351090180288396966769, 6341888740744665234441490796, 740730828077034933229098, -1284272239131, -609445637092, 350178415144, -1741238005371⟩,
  ⟨3061, 7, false, 3060, 8, 849661500094429514882156711, 2454065315362174296390496922, 772630693243327800739905, -650255303987, 316808294864, -1400431365755, -3189915889023⟩,
  ⟨3067, 7, false, 3066, 8, 2936286578312263759115473614, 4480223560398173635225315722, 1277714657028626773981231, -1168616427989, -764069965252, 1545873415968, -1173631355783⟩,
  ⟨3079, 7, false, 3078, 8, 1052797297507194098184038175, 1503586560205628492240467477, 2538357811141668539160399, -1469247981469, 139590872319, -74871644197, -1778439458764⟩,
  ⟨3083, 7, false, 3082, 8, 4974542681308776005791493686, 6160383795950924691871209237, 728252484700128924162046, 1322568401370, 274982179307, -783831235231, 1838718178083⟩,
  ⟨3089, 7, false, 3088, 8, 1812730899331260250420161820, 6154664837318526078189409696, 2301553018365574718423308, 1480795287665, -235031945982, 547630832702, 1725381008701⟩,
  ⟨3109, 7, false, 3108, 8, 1648087492854068840977746836, 7323826426796474943606414972, 75576879152850394145715, 587860681012, 462424614211, -2192749090427, 3051203106131⟩,
  ⟨3119, 7, false, 1559, 8, 3818243940650132116619051700, 6065599893880985119309819329, 48475454278088554280583, 178810003067, 1425209446147, -1937140028123, 618879341274⟩,
  ⟨3121, 7, false, 1560, 8, 8921454030689058928511728400, 5329071824082158308855409253, 471156913632562406254880, 966343817749, -685752066749, 1471642878849, 1940534782660⟩,
  ⟨3137, 7, false, 3136, 8, 1460023278270645618271965256, 1733106226670942991601971559, 1840880395494463997531775, 1139833226543, 78273795847, -270359877312, 2604204712783⟩,
  ⟨3163, 7, false, 3162, 8, 7282796139620864192565188476, 1483524340814224025665992770, 2138972773677187333332309, -1267624428855, 861256280381, -1141228583612, -1723260589329⟩,
  ⟨3167, 7, false, 1583, 8, 3803254731021195261012377461, 4365464899924264157733893896, 2351814998565706039803611, -476373345463, 1749957411112, -1578196652987, -910432071633⟩,
  ⟨3169, 7, false, 1584, 8, 6646155646365362424371325394, 118598575941121387326691664, 756536525700675972721298, -750033269477, -198776472347, 1300610427326, -3934631392971⟩,
  ⟨3181, 7, false, 1060, 8, 3775641995407963810050513200, 4533656842752594981095558180, 2088913940075316388665914, -333596487517, 1484313006884, -2013432567592, -920635483049⟩,
  ⟨3187, 7, false, 3186, 8, 7468773651082659993183379063, 4787021017013238644116108167, 706633079012640602980501, -265831801220, 1330960524833, -2490653126051, -92107698630⟩,
  ⟨3191, 7, false, 1595, 8, 4599773980268396963193019003, 1882383262682728547017543883, 578340556615847530243004, 1675505359769, -447820346240, 800182006005, 1796806195999⟩,
  ⟨3203, 7, false, 3202, 8, 420335218572822120778650922, 9716573679479741869426057570, 2611720082729326856719339, 218234972564, 1730260309359, -1913984387249, 673103455639⟩,
  ⟨3209, 7, false, 3208, 8, 11044614118218487355452581434, 10870667971694165597498379614, 729746692768310006648904, 71732917127, 916252682938, -3819189800198, 67613512635⟩,
  ⟨3217, 7, false, 1608, 8, 8451972004226308927799286181, 2368892495414344725754563466, 2032045857040572769795959, 466185356737, -463582380100, 3807217753928, 3862936845329⟩,
  ⟨3221, 7, false, 644, 8, 3886398803998033955051491409, 6375970750828261059641226801, 2855985676176311476805912, -1585565177512, -1143179039519, 1779790299059, -985349975110⟩,
  ⟨3229, 7, false, 3228, 8, 6815165075884013797766515882, 7833486756932122663959584934, 481046897357383895444695, -674158224701, 361773720367, -2288566279691, -4200818973712⟩,
  ⟨3251, 7, false, 3250, 8, 10352257022016734456618311181, 7644322472288390748854630978, 1415530266823467338263413, 827539486531, 1278816541453, -1711876335434, 1992589297779⟩,
  ⟨3253, 7, false, 3252, 8, 3824645124769292073466806366, 5953640396319965459186783020, 677773788010555545632469, -922360867479, -1815138764063, 2148816638399, 49567778300⟩,
  ⟨3257, 7, false, 3256, 8, 10885829779479110778172039215, 7885250502832205454414404934, 1619016039457217680656990, -1690706868169, 871472484094, -144911024669, -2224925370603⟩,
  ⟨3259, 7, false, 3258, 8, 2729168668056750440107023708, 4116322582623310329627930714, 1310305159663404662363843, -337834041071, -689643992592, 4708922901662, -1945467776765⟩,
  ⟨3271, 7, false, 3270, 8, 2408178412155225497894777775, 7688130675828482531259515594, 173241464067036120746304, 201208091749, -958532443812, 4070992147850, 518416538659⟩,
  ⟨3299, 7, false, 3298, 8, 3182282020530026336663449238, 2990828165231075202258133503, 4060691034727012341204851, 820579241348, 333249435309, -2071718184311, 4341339802000⟩,
  ⟨3301, 7, false, 3300, 8, 9472989842493802133296139321, 1421151553656538588769453893, 4132182030374670405081543, 67785357805, -1396634511979, 3053062766164, 101496397269⟩,
  ⟨3307, 7, false, 3306, 8, 5119710748910301697624363941, 8933002771615414889172730731, 1329815601728929945117762, -1431420725124, 1478545058327, -1329732708569, -1648334826745⟩,
  ⟨3313, 7, false, 1656, 8, 7295553625518868109234971618, 7478445342984946087305348177, 170979217630566865248789, 1108869845779, -1592476549607, 1443092319762, 1878196330177⟩,
  ⟨3319, 7, false, 3318, 8, 5118886864981201980032428707, 13525079026826998379422177598, 727017430906985174517544, 521148754127, 476470757519, -4139393186410, 4728602341087⟩,
  ⟨3323, 7, false, 3322, 8, 12940438677266268113622691505, 878580587976510774307824111, 3381102751943139931738039, -1433785811365, -83104961741, -155933585918, -3129566401029⟩,
  ⟨3329, 7, false, 3328, 8, 5672847542951190290061283662, 1040794068651871659570766523, 2432598162793933496617051, -736635282132, -629321432885, 2955831606817, -3625753484927⟩,
  ⟨3331, 7, false, 3330, 8, 3744981056043760713797447998, 8522974191033788718233703658, 2688309377762019709204428, -714566247766, -1651018194939, 2467761932677, -665852512438⟩,
  ⟨3343, 7, false, 1114, 8, 3124568808263636599072308986, 8437083125170939589151474224, 3882103711369698574164093, -1882649355033, -189683451277, 867612742897, -2391063737986⟩,
  ⟨3347, 7, false, 3346, 8, 15540435142117610677708590094, 226539167193032631721137699, 2619221091290518805040402, -75785813997, 684680939399, -6775637693611, -873236339142⟩,
  ⟨3359, 7, false, 1679, 8, 3277137665221382482517119629, 805254340891308483743206606, 417550339297923768857147, 2005619385347, -258813735541, 703161795721, 2314850421014⟩,
  ⟨3361, 7, false, 1680, 8, 2755712772777562738615807500, 15202714794083118042336613429, 1755592601694337061759660, 46334723551, -1651787835085, 2918278844181, 527987581936⟩,
  ⟨3371, 7, false, 3370, 8, 7582218990261732096515064243, 1474091910690653188921679528, 4705549685399411053244019, 2018873970015, -445576439386, 643200303386, 2308245156833⟩,
  ⟨3373, 7, false, 1124, 8, 8413646168564759182101157543, 6889654613031586044855452651, 973212807854112675713272, -296294873521, -1170014927401, 3959373765504, -1129634619733⟩,
  ⟨3389, 7, false, 3388, 8, 12916378920793377860610758, 12092562747321951018156068782, 325813852297199109041932, 1632098118293, -290876039104, -41318389556, 3153334873121⟩,
  ⟨3391, 7, false, 3390, 8, 16464563140849373388677413574, 15465245697538213000501275522, 4531867052887011189597900, 1577842446020, 254620333193, 88549721093, 3281904580939⟩,
  ⟨3407, 7, false, 1703, 8, 14973434576878084344463234185, 15219481683482319888554015448, 2868073759872603752893821, 661617529880, 495099003219, -4142905998117, 4953543083074⟩,
  ⟨3413, 7, false, 3412, 8, 17565306586875504088852615139, 14401071143370908152861567790, 1807628485399615255281961, -883507083780, -1130629044731, 2541280299427, -2853728921411⟩,
  ⟨3433, 7, false, 1716, 8, 17386077399493882347686056335, 4892994542039742478471640363, 5186735719008311667404102, -1597667371932, 769390588679, -961691506943, -3054345902840⟩,
  ⟨3449, 7, false, 3448, 8, 10195367717032226917762499453, 16011256788957174283268496307, 2862033570703382976861246, 354154337433, -171814279579, 6287470668071, 13342750450380⟩,
  ⟨3457, 7, false, 1728, 8, 10228724556717629992740880014, 3441015426309609610046411310, 4855733569115774535529260, -70286929512, -2387527812755, 2470429757003, -33764541094⟩,
  ⟨3461, 7, false, 3460, 8, 2645488805141363588241221277, 11121598295554657089904387171, 331243121512769031601588, 475991700569, -794664664418, 5619550025955, 3115376256799⟩,
  ⟨3463, 7, false, 3462, 8, 488783721209311658308468533, 18737242464410335137235110708, 1639073668566165179173638, 476064657730, 1221711153483, -4463604201599, 1091070537985⟩
]

private theorem certs3989_c7_ok :
    certs3989_c7.all (fun c => checkWieferichSafeCert c (2 * 274597823635 * 274597823635)) = true := by
  decide

private def certs3989_c8 : List WieferichSafePrimeCert := [
  ⟨3467, 7, false, 3466, 8, 5351753526352103755735583299, 20327451663892736479529680348, 4810370259856260194452892, -406584475354, 1335465906619, -3974233061971, -1755260865781⟩,
  ⟨3469, 7, false, 3468, 8, 17511840279602300469784488105, 4809461129767247989017460271, 3950628358251414966508103, -365730375898, 676622383439, -6942881295441, -3685123237855⟩,
  ⟨3491, 7, false, 3490, 8, 17832633973567455085504063275, 12120633740510441480871647093, 2124233666842172959756475, -72526631122, -2517826445417, 2492122101955, -610501232568⟩,
  ⟨3499, 7, false, 3498, 8, 7723677807692105330975401369, 15076317715620462357511564189, 3155859052671162370852073, -303498151789, -661714766117, 7961999636179, -3797387623604⟩,
  ⟨3511, 7, true, 3510, 8, 22702347897975964899184791040, 11537718120098043022562992788, 2385303296833212853132767, 755831217489, -1407523108231, 3421298646250, 2330230332689⟩,
  ⟨3517, 7, false, 3516, 8, 12001796720797810717057769201, 14087086470742480713517000323, 3376337905421387987938616, -2334169830652, -1017332292611, 204506875939, -2762371977197⟩,
  ⟨3527, 7, false, 1763, 8, 15996470013234680148329332354, 14524860741432770528064633310, 5584156773226854926747902, -588074370141, 2290082570771, -2634347372875, -1286629172958⟩,
  ⟨3529, 7, false, 882, 8, 10753404898736037885503856924, 20052949452286827784074746054, 3411142368642536100393161, 1343578316712, -841415522665, 2623282895209, 3430564228577⟩,
  ⟨3533, 7, false, 3532, 8, 5079308726282033144696316949, 8228032958556945805252542304, 5184358546731641090917655, 1428270149541, 1449069549632, -1795779197500, 2988623588097⟩,
  ⟨3539, 7, false, 3538, 8, 18221985927396192573253225457, 5875130759431844367574648894, 4175339268177353258889049, -1670891933662, 930132885315, -1152706570625, -3519495700292⟩,
  ⟨3541, 7, false, 3540, 8, 5606237486550849116059261534, 10331843733299378941308612021, 2017957225826497232681593, -1202086545230, -1535596157349, 2788259958939, -2245077658829⟩,
  ⟨3547, 7, false, 3546, 8, 17671633617291462465208064093, 1528586518695863757783690145, 4029867559438549031580970, 1006241520863, -1969031980045, 2416350321343, 2291462859456⟩,
  ⟨3557, 7, false, 3556, 8, 2107352609431148264289622, 6558183273920178270456417565, 1801915816606847102538249, -1563024739054, -1321792812235, 2242843818207, -2712462920612⟩,
  ⟨3559, 7, false, 3558, 8, 13114060498731299489091630221, 17506405126019577313323090677, 4512177246452699216200336, -1128377809141, -338686234116, 1646139270273, -5915660251111⟩,
  ⟨3571, 7, false, 3570, 8, 7695797332765617152267285836, 4310091698278034581190315593, 6898219198999884780947480, 2187826489817, -1645126041244, 958080097306, 2664244084731⟩,
  ⟨3581, 7, false, 3580, 8, 4565990296901841485418971137, 20379522786529344271992543220, 1833733444292011607863743, -37792678326, -807619249207, 9322660327115, -589750637956⟩,
  ⟨3583, 7, false, 3582, 8, 22233128401749896806308341353, 25517056567973414436944790182, 1398215398036321187296610, -1165949663097, -37143451379, 146187220643, -6497356275190⟩,
  ⟨3593, 7, false, 3592, 8, 1814110988641428570809068087, 5844427355540778551721908434, 879025221737286721473455, 395990612543, -1035517374373, 6642611057441, 2151149727948⟩,
  ⟨3607, 7, false, 1202, 8, 14806679978001295052878536402, 2122012207563804853270825297, 7699861492355811401470271, 29810814339, 1137035198938, -6970870800541, 589634810215⟩,
  ⟨3613, 7, false, 3612, 8, 9443795289898573887143583088, 19313908551231534650902220266, 1974582662308179997301439, -544063535062, 1843195321339, -4241654011445, -401544426701⟩,
  ⟨3617, 7, false, 3616, 8, 20368457367601557348064929646, 20862077487139217996723489446, 3108113169161760008340647, 1182361646309, -384005823946, 2082692771796, 6173564651173⟩,
  ⟨3623, 7, false, 1811, 8, 28607756834957454675908050185, 17836362029715453353829481135, 6700449060488504322323328, -1618155390959, 829699334470, -2411863911563, -3826916555643⟩,
  ⟨3631, 7, false, 1210, 8, 16136818999555023766274626178, 8882398172933223085050423603, 6348199335696885509475396, -1255734148355, 787918664254, -3051955313334, -4711558538345⟩,
  ⟨3637, 7, false, 3636, 8, 10140645833341911055284958766, 26567429242120076460896638080, 1111855529589640127936799, -7785794267, 2386132296565, -3528742493848, 277315873761⟩,
  ⟨3643, 7, false, 3642, 8, 21105093170777942405587527725, 20153123846320224454919087903, 1325213936379526249638578, -948092843632, -74802689449, 920152681403, -8909200700030⟩,
  ⟨3659, 7, false, 3658, 8, 5609646259255615133577057695, 20874222549205881402599762815, 7322066455728763302128875, 732446744131, -287881848123, 4304528956611, 10296530823686⟩,
  ⟨3671, 7, false, 1835, 8, 19923588414456881949288461134, 9080905001063647797436980045, 8356301335467604080536013, 445076578350, 673012188911, -9077308748581, 6460222947938⟩,
  ⟨3673, 7, false, 918, 8, 22135768407039649590357693535, 11561666216348053742245805625, 7129303009414805241064543, 1842731370220, -38787256087, 715584102211, 4879168888107⟩,
  ⟨3677, 7, false, 3676, 8, 22266042477499656095538727477, 2346324283589630505941528660, 3577238657967022969782468, 1226260087685, 596929763503, -2413806140241, 6235917823678⟩,
  ⟨3691, 7, false, 3690, 8, 10785490479462542725704445748, 10528509823665978924580754236, 7763247329415054670201816, -1352581495173, -1474629073255, 3301709911381, -3300299692912⟩,
  ⟨3697, 7, false, 1848, 8, 2228879905568941595556963422, 32458941735473814440811919592, 5175761578005015775735983, -3256236521801, -47033427989, 1632329295032, -2875302281265⟩,
  ⟨3701, 7, false, 3700, 8, 23088284422234221905162235908, 13462338496501525020427627740, 4016285091472663922141321, -645553212806, 1611787101911, -5060355644029, -2098891899147⟩,
  ⟨3709, 7, false, 3708, 8, 3807947386033556637741617630, 3546628277125143049205347365, 5679536454206219594853297, -1039308239429, -2914659187309, 2551779994740, -2134538841821⟩,
  ⟨3719, 7, false, 1859, 8, 3912168136398863355410411161, 5053064006765778927591485707, 141496346114949397561052, 1056136597996, 2323409152669, -3647455977415, 1292634793249⟩,
  ⟨3727, 7, false, 3726, 8, 9997212750339010859685680276, 32308858626487103809563168894, 5462964778708814705553968, -2452128097689, 1993672759322, -1433483007593, -2908069897613⟩,
  ⟨3733, 7, false, 3732, 8, 17078685777995386795590982743, 19781230720749133953650940780, 5814759957702605868111635, -1983328230087, 2139714442384, -2063343064411, -2867403179819⟩,
  ⟨3739, 7, false, 3738, 8, 3520880356785673641389461091, 33332132752974060579867740446, 9959796805315247707579716, -156553102193, 1360902221261, -7417573533153, -776612606822⟩,
  ⟨3761, 7, false, 3760, 8, 39666487205013738028248344871, 4616250159030463397180053710, 9205177668556995753954617, 2012720426011, -1910569976057, 2695970054763, 2729446735130⟩,
  ⟨3767, 7, false, 1883, 8, 25115790546689664705849912426, 204096296381373846775595692, 7877531823755832505711811, -2026026835244, -1470099676917, 3320271358451, -2903595495274⟩,
  ⟨3769, 7, false, 1884, 8, 34295779954319558740348167013, 39239659620180308310304194424, 8818828232040159231852432, -1070251459823, 2961996466291, -3411127804453, -654249386742⟩,
  ⟨3779, 7, false, 3778, 8, 21430727321510680536482320468, 16290620569961627130116848850, 6376792810999275186494929, -296361795047, 1765497853808, -6099290535985, -802859944557⟩,
  ⟨3793, 7, false, 1896, 8, 27681616074639759744914733592, 25600895913239059852608569261, 5967621913258315101457349, 2062172401854, -182581046075, 338680764611, 5447167515808⟩,
  ⟨3797, 7, false, 3796, 8, 26438643802852912986470707080, 25640163963868336727654815152, 3101321075659328238050034, -3382842883987, 385066309508, 976033428989, -3474685684875⟩,
  ⟨3803, 7, false, 3802, 8, 12773967387474512025649228212, 36745469955690397763580155905, 5924010078309023554421884, 2244643022732, 1596217267417, -2603465236479, 3274124943217⟩,
  ⟨3821, 7, false, 3820, 8, 14672335616357856856671748046, 22674815706119702427685464876, 9062660941058212056476003, -1226333873599, -1389046035436, 4946113669476, -4094474076395⟩,
  ⟨3823, 7, false, 3822, 8, 10465592830347688077169882103, 3757901022209434564609103520, 3516064369944379985676128, 2439965969475, -2224996031419, 2665864372063, 2460556012942⟩,
  ⟨3833, 7, false, 3832, 8, 33900095811985869182513576614, 30019345525656222632498794587, 5683546429241815011951534, -592534941020, 1148029225509, -8635114344453, -3783921627340⟩,
  ⟨3847, 7, false, 3846, 8, 22008155552784191659451037531, 13315351591663118753518755931, 12279611500981171812726899, -2258064599875, 2618509268572, -2704638694104, -2385918623581⟩,
  ⟨3851, 7, false, 3850, 8, 24358674121569495702239138398, 40773666506862223085123909757, 9944235810807488142578986, -249638025062, -1391566223085, 8731606519043, -1642834923658⟩,
  ⟨3853, 7, false, 3852, 8, 8361226222164588061462439297, 2471437463723764030150859736, 217669579976323564634230, 1215064831443, 413731731818, -2816125117538, 9416235952971⟩,
  ⟨3863, 7, false, 1931, 9, 32472975301845231307056338624657, 54564790490965475096419667977810, 21149523041822964909959221908, -200382034471613, -35206070641316, -55686541871317, -257263135420761⟩,
  ⟨3877, 7, false, 3876, 8, 23394827542540407266081375209, 47344508518602660042507294310, 254900595924657324508260, 3598651161097, -571853851601, 1340978839140, 3445642136929⟩,
  ⟨3881, 7, false, 776, 8, 10944718434855250493902179196, 17524234493662729341251780906, 6499619025938106712889360, 2508045796546, -2133836220709, 1426380007305, 4074180410246⟩,
  ⟨3889, 7, false, 648, 8, 9092490036619038697746740564, 8723019098850411663520292975, 9664961301561409837641421, 2481884790217, -1195236396730, 1296141408420, 4796855965537⟩,
  ⟨3907, 7, false, 3906, 8, 7324326352854148285580145388, 23041963273044481750249670586, 10769652735261273547205131, -2852102824798, -54858313919, -1212735050833, -4895678648115⟩,
  ⟨3911, 7, false, 1955, 8, 7897239531041903366101211128, 19479280779914222000314608198, 1811934098648515299243304, 87661718114, -887553658059, 15641281407153, 1298979928846⟩,
  ⟨3917, 7, false, 3916, 8, 10367809744607484303848585814, 1936235198656609813472895254, 10650143528811646953436151, 3243660398401, 473420437492, -1008768067906, 4214305364221⟩,
  ⟨3919, 7, false, 3918, 8, 33987333070899497817498704109, 15288552086923957717097428935, 9772372805091102630635306, -250297109931, 1798472656880, -7638240067679, -1841105497949⟩,
  ⟨3923, 7, false, 3922, 8, 56035349724254761886328987875, 20748298296225281875168798747, 13904680836206874636951031, -694823173801, -2735893844857, 5032492258506, -764764252505⟩,
  ⟨3929, 7, false, 3928, 8, 25503548820773761546586103555, 39514691775071130560561015303, 6497971700972651090034652, -2459933454341, 1039154440108, -3048644281517, -4587736647753⟩,
  ⟨3931, 7, false, 3930, 8, 15130885659005785223130525695, 23281189906695176126446905684, 6101159489649048406162441, -175545162229, 1295247643341, -10913797690993, -2102300122462⟩,
  ⟨3943, 7, false, 3942, 8, 21930598446788388059382078140, 30067819479407701047338485140, 12965516824537348983844772, -551337410175, -481197598597, 13396151162281, -15184405568566⟩,
  ⟨3947, 7, false, 3946, 8, 41636088435734483861273303455, 21380775828808601497693592531, 13237093630185493857180749, -1839237091279, -846322014821, 3356516759332, -6569451194529⟩,
  ⟨3967, 7, false, 3966, 8, 38791369680483073103336780736, 8543097520982747565475933892, 15240873085010959104464241, -860396657744, -1884029280293, 6661131937011, -3383503257950⟩,
  ⟨3989, 7, false, 3988, 8, 48872669893768533320337892577, 45702949095723876797575134497, 4735878678289369283800744, 1613120929946, 712371318345, -3035314708489, 8622370891294⟩
]

private theorem certs3989_c8_ok :
    certs3989_c8.all (fun c => checkWieferichSafeCert c (2 * 274597823635 * 274597823635)) = true := by
  decide

/-- Exact 548-prime Wieferich-safe 2D Gauss-reduced `p`-adic lattice certificate suite covering ALL
odd primes `5 ≤ p ≤ 3989`, explicitly crossing BOTH known Wieferich primes `p = 1093` (`swapBase = true`)
and `p = 3511` (`swapBase = true`), generated and audited by `scripts/theory_t21.py`. -/
def wieferichSafeCerts3989 : List WieferichSafePrimeCert :=
  certs3989_c1 ++ certs3989_c2 ++ certs3989_c3 ++ certs3989_c4 ++
  certs3989_c5 ++ certs3989_c6 ++ certs3989_c7 ++ certs3989_c8

private theorem wieferichSafeCerts3989_meta_ok :
    let ps := wieferichSafeCerts3989.map WieferichSafePrimeCert.p
    let A := wCertSharpSmoothWeight wieferichSafeCerts3989
    let m₁ := max 24 (2 * 12 + 8)
    isStrictlySorted ps &&
    checkCoversFrom4225 5 4000 ps 4001 &&
    (5 ^ 12 ≤ A + 20) &&
    (A + 20 < 5 ^ 13) &&
    (max 4 (A * m₁ * m₁ + 18 * (2 * m₁ + 1) + 1) == 274597823635) &&
    (wCertExpSum wieferichSafeCerts3989 ≤ 31904) = true := by
  decide

/-- Kernel-verified soundness check of all 548 Wieferich-safe 2D Gauss lattice certificates
(`5 ≤ p ≤ 3989`), covering every prime `5 ≤ p ≤ 4000` against T21's sharp linear-in-`p` cutoff
`sharpSmoothCutoff = 274,597,823,635` (`55,743×` smaller than T20's `1.53 × 10¹⁶`; `expSum = 31,465 ≤ 31,904`). -/
private theorem wieferichSafeCerts3989_verified :
    checkSharpSmoothSuite wieferichSafeCerts3989 274597823635 12 4000 31904 = true := by
  have hall : wieferichSafeCerts3989.all
      (fun c => checkWieferichSafeCert c (2 * 274597823635 * 274597823635)) = true := by
    unfold wieferichSafeCerts3989
    simp only [List.all_append, certs3989_c1_ok, certs3989_c2_ok, certs3989_c3_ok, certs3989_c4_ok,
      certs3989_c5_ok, certs3989_c6_ok, certs3989_c7_ok, certs3989_c8_ok, Bool.and_self]
  have hmeta := wieferichSafeCerts3989_meta_ok
  dsimp only at hmeta
  simp only [Bool.and_eq_true] at hmeta
  unfold checkSharpSmoothSuite
  dsimp only
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨hmeta.1.1.1.1.1, hall⟩, hmeta.1.1.1.1.2⟩, hmeta.1.1.1.2⟩,
    hmeta.1.1.2⟩, hmeta.1.2⟩, hmeta.2⟩

/-- Finite set of all 548 odd primes `5 ≤ p ≤ 3989` (including `1093` and `3511`). -/
def primes5To3989 : Finset ℕ :=
  (wieferichSafeCerts3989.map WieferichSafePrimeCert.p).toFinset

/-- Finite set of all 550 primes `2 ≤ p ≤ 3989` (`{2, 3} ∪ primes5To3989`). -/
def primes2To3989 : Finset ℕ :=
  insert 2 (insert 3 primes5To3989)

private lemma exclusions_of_large_prime_factor_pos' {D B : ℕ} (hD : 0 < D)
    (hex : ∃ q : ℕ, Nat.Prime q ∧ B ≤ q ∧ q ∣ D) :
    (∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ p < B) → ¬ IsSmoothOver P D) ∧
    (∀ m e : ℕ, m < B → D ≠ m ^ e) := by
  obtain ⟨q, hq_prime, hqB, hqdvd⟩ := hex
  constructor
  · intro P hP ⟨_, hprod⟩
    rw [hprod] at hqdvd
    have hmem_dvd : ∃ p ∈ P, q ∣ p ^ padicVal p D := by
      have hP' : ∀ s : Finset ℕ, q ∣ ∏ p ∈ s, p ^ padicVal p D → ∃ p ∈ s, q ∣ p ^ padicVal p D := by
        intro s
        induction s using Finset.induction with
        | empty =>
          intro h1; simp only [Finset.prod_empty] at h1; exact absurd h1 hq_prime.not_dvd_one
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          intro hmul
          rcases hq_prime.dvd_mul.mp hmul with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a s, h1⟩
          · obtain ⟨p, hp, hpd⟩ := ih h2; exact ⟨p, Finset.mem_insert_of_mem hp, hpd⟩
      exact hP' P hqdvd
    obtain ⟨p, hp_mem, hqp⟩ := hmem_dvd
    have hq_dvd_p : q ∣ p := hq_prime.dvd_of_dvd_pow hqp
    obtain ⟨hp_prime, hp_lt⟩ := hP p hp_mem
    rcases hp_prime.eq_one_or_self_of_dvd q hq_dvd_p with h1 | hself
    · exact hq_prime.ne_one h1
    · omega
  · intro m e hm hme
    by_cases hm0 : m = 0
    · subst hm0
      cases e with
      | zero =>
        simp only [pow_zero] at hme; rw [hme] at hqdvd; exact hq_prime.not_dvd_one hqdvd
      | succ e' =>
        simp only [zero_pow (Nat.succ_ne_zero e')] at hme; omega
    · rw [hme] at hqdvd
      have hqm : q ∣ m := hq_prime.dvd_of_dvd_pow hqdvd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hqm
      omega

/-- **Theorem 4.1 (`diophantine_largest_prime_ge_4001_of_K_ge_32000`):**
Pure Diophantine all-`(K, S)` theorem (NO upper bound on `S`!): for EVERY `K ≥ 32,000` (in
particular EVERY `K ≥ 190,537`) and EVERY `S : ℕ` with `3^K < 2^S`, `2^S - 3^K` has a prime
divisor **`q ≥ 4001`** (strictly crossing both known Wieferich primes `1093` and `3511`)! -/
theorem diophantine_largest_prime_ge_4001_of_K_ge_32000 (S K : ℕ)
    (hK : 32000 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    ∃ q : ℕ, Nat.Prime q ∧ 4001 ≤ q ∧ q ∣ (2 ^ S - 3 ^ K) := by
  obtain ⟨q, hq, hgt, hdvd⟩ :=
    diophantine_largest_prime_of_sharp_suite wieferichSafeCerts3989 274597823635 12 4000
      wieferichSafeCerts3989_verified S K hK hlt
  exact ⟨q, hq, by omega, hdvd⟩

/-- **Corollary 4.1a (`diophantine_largest_prime_ge_3517_of_K_ge_32000`):**
Pure Diophantine all-`(K, S)` floor `P⁺(2^S - 3^K) ≥ 3517` for every `K ≥ 32,000` and `3^K < 2^S`. -/
theorem diophantine_largest_prime_ge_3517_of_K_ge_32000 (S K : ℕ)
    (hK : 32000 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    ∃ q : ℕ, Nat.Prime q ∧ 3517 ≤ q ∧ q ∣ (2 ^ S - 3 ^ K) := by
  obtain ⟨q, hq, h4001, hdvd⟩ := diophantine_largest_prime_ge_4001_of_K_ge_32000 S K hK hlt
  exact ⟨q, hq, by omega, hdvd⟩

/-- **Theorem 4.2 (`diophantine_not_smooth_and_not_prime_pow_le_3989`):**
Pure Diophantine corollary for EVERY `K ≥ 32,000` (hence EVERY `K ≥ 190,537`) and EVERY `S` with
`3^K < 2^S`:
1. `∃ q, Nat.Prime q ∧ 4001 ≤ q ∧ q ∣ (2^S - 3^K)`;
2. `¬ IsSmoothOver P (2^S - 3^K)` for EVERY finite set `P` of primes `< 4001`;
3. `2^S - 3^K ≠ m^e` for EVERY `m ≤ 4000` and EVERY `e : ℕ` (in particular excluding BOTH
   Wieferich prime powers `1093^e` and `3511^e`, Mirimanoff `11^e`, and all 550 primes `p ≤ 3989`). -/
theorem diophantine_not_smooth_and_not_prime_pow_le_3989 (S K : ℕ)
    (hK : 32000 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    (∃ q : ℕ, Nat.Prime q ∧ 4001 ≤ q ∧ q ∣ (2 ^ S - 3 ^ K)) ∧
    (∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ p < 4001) → ¬ IsSmoothOver P (2 ^ S - 3 ^ K)) ∧
    (∀ m e : ℕ, m ≤ 4000 → 2 ^ S - 3 ^ K ≠ m ^ e) := by
  have hex := diophantine_largest_prime_ge_4001_of_K_ge_32000 S K hK hlt
  have hEx := exclusions_of_large_prime_factor_pos' (Nat.sub_pos_of_lt hlt) hex
  exact ⟨hex, hEx.1, fun m e hm => hEx.2 m e (by omega)⟩

/-! ## Section 5: 100% Unconditional Frozen-`Collatz.iter` Exclusions (`P⁺ ≥ 4001`, Wieferich Prime-Power Exclusion, & Honest Sign-Breaking Control) -/

private lemma primes5To3989_all_prime_lt_4001 :
    ∀ p ∈ primes5To3989, Nat.Prime p ∧ p < 4001 := by
  have hsuite := wieferichSafeCerts3989_verified
  unfold checkSharpSmoothSuite at hsuite
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hsuite
  have hall := hsuite.1.1.1.1.1.2
  have hlt_all : ∀ c ∈ wieferichSafeCerts3989, c.p < 4001 := by
    have hchk : wieferichSafeCerts3989.all (fun c => decide (c.p < 4001)) = true := by decide
    simpa [List.all_eq_true] using hchk
  intro p hp
  obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  exact ⟨isPrime_to_natPrime' (wCert_isPrime_and_ge5 (hall c hc_mem)).1, hlt_all c hc_mem⟩

private lemma primes2To3989_all_prime_lt_4001 :
    ∀ p ∈ primes2To3989, Nat.Prime p ∧ p < 4001 := by
  intro p hp
  simp only [primes2To3989, Finset.mem_insert] at hp
  rcases hp with rfl | rfl | hp'
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact primes5To3989_all_prime_lt_4001 p hp'

/-- **Theorem 5.1 (`collatz_cycle_den_largest_prime_ge_4001`, Flagship Unconditional Theorem):**
100% unconditionally (ZERO `RawFloor`, ZERO external axioms, ZERO shards), for EVERY nontrivial
cycle `IsNontrivialFrozenCycle n L` of frozen `Collatz.iter`, the cycle denominator
`D = 2 ^ evenCount L n - 3 ^ oddCount L n` has a prime divisor **`q ≥ 4001`**! -/
theorem collatz_cycle_den_largest_prime_ge_4001 {n L : ℕ} (h : IsNontrivialFrozenCycle n L) :
    ∃ q : ℕ, Nat.Prime q ∧ 4001 ≤ q ∧ q ∣ (2 ^ evenCount L n - 3 ^ oddCount L n) := by
  have hlen := unconditional_frozen_cycle_length_ge_492531 h
  obtain ⟨_, _, h32, _⟩ := frozen_cycle_exact_step_ratio_and_min h
  exact diophantine_largest_prime_ge_4001_of_K_ge_32000 (evenCount L n) (oddCount L n)
    (by have := hlen.2.2.1; omega) h32

/-- **Corollary 5.1a (`collatz_cycle_den_largest_prime_ge_3517`):**
100% unconditionally on frozen `Collatz.iter`, every nontrivial cycle denominator has a prime
divisor **`q ≥ 3517`**, strictly surpassing BOTH known Wieferich primes `1093` and `3511`! -/
theorem collatz_cycle_den_largest_prime_ge_3517 {n L : ℕ} (h : IsNontrivialFrozenCycle n L) :
    ∃ q : ℕ, Nat.Prime q ∧ 3517 ≤ q ∧ q ∣ (2 ^ evenCount L n - 3 ^ oddCount L n) := by
  obtain ⟨q, hq, h4001, hdvd⟩ := collatz_cycle_den_largest_prime_ge_4001 h
  exact ⟨q, hq, by omega, hdvd⟩

/-- **Theorem 5.2 (`collatz_cycle_den_not_wieferich_prime_pow`):**
100% unconditionally on frozen `Collatz.iter` (ALL `K ≥ 1`, ZERO `RawFloor`):
for EVERY nontrivial cycle `IsNontrivialFrozenCycle n L`, let `D := 2 ^ evenCount L n - 3 ^ oddCount L n`.
Then:
1. `D ≠ 1093 ^ e`, `D ≠ 3511 ^ e`, and `D ≠ 11 ^ e` for EVERY `e : ℕ` (explicit exclusion of BOTH
   known Wieferich prime powers and Mirimanoff `11`);
2. `D ≠ m ^ e` for EVERY `m ≤ 4000` and EVERY `e : ℕ` (excluding all 550 primes `p ≤ 3989`);
3. `¬ IsSmoothOver P D` for EVERY finite set `P` of primes `< 4001` (in particular
   `¬ IsSmoothOver primes5To3989 D` and `¬ IsSmoothOver primes2To3989 D`);
4. `D ≠ p ^ e` for EVERY prime `p` (even `p ≥ 4001`) with `p % 24 ∉ {5, 13, 23}` (`5/8` of all primes). -/
theorem collatz_cycle_den_not_wieferich_prime_pow {n L : ℕ} (h : IsNontrivialFrozenCycle n L) :
    let D := 2 ^ evenCount L n - 3 ^ oddCount L n
    (∀ e : ℕ, D ≠ 1093 ^ e ∧ D ≠ 3511 ^ e ∧ D ≠ 11 ^ e) ∧
    (∀ m e : ℕ, m ≤ 4000 → D ≠ m ^ e) ∧
    (∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ p < 4001) → ¬ IsSmoothOver P D) ∧
    ¬ IsSmoothOver primes5To3989 D ∧
    ¬ IsSmoothOver primes2To3989 D ∧
    (∀ p e : ℕ, IsPrime p → 1 ≤ e →
      p % 24 ≠ 5 → p % 24 ≠ 13 → p % 24 ≠ 23 → D ≠ p ^ e) := by
  have hlen := unconditional_frozen_cycle_length_ge_492531 h
  obtain ⟨_, _, h32, _⟩ := frozen_cycle_exact_step_ratio_and_min h
  have hD := diophantine_not_smooth_and_not_prime_pow_le_3989 (evenCount L n) (oddCount L n)
    (by have := hlen.2.2.1; omega) h32
  have hmod24 := (collatz_cycle_den_not_prime_pow_all_le_1009_and_mod24 h).2.2.2.2
  refine ⟨fun e => ⟨hD.2.2 1093 e (by decide), hD.2.2 3511 e (by decide), hD.2.2 11 e (by decide)⟩,
    hD.2.2, hD.2.1, hD.2.1 primes5To3989 primes5To3989_all_prime_lt_4001,
    hD.2.1 primes2To3989 primes2To3989_all_prime_lt_4001, hmod24⟩

/-- **Theorem 5.3 (`collatz_bohm_sontacchi_largest_prime_ge_4001`):**
Universal Böhm–Sontacchi form directly on frozen `Collatz.iter`: for EVERY odd `n > 1` and EVERY
Böhm–Sontacchi realization `(2^S - 3^K) * n = bohmNum K d`:
1. `190,537 ≤ K`, `301,994 ≤ S`, and `S < 2 * K`;
2. `2^S - 3^K` has a prime divisor **`q ≥ 4001`** (crossing `1093` and `3511`);
3. `2^S - 3^K` is NOT `3989`-smooth (`¬ IsSmoothOver primes2To3989 (2^S - 3^K)`);
4. `2^S - 3^K ≠ m^e` for EVERY `m ≤ 4000` and EVERY `e : ℕ` (including `1093^e`, `3511^e`, `11^e`),
   and `2^S - 3^K ≠ p^e` for EVERY prime `p` with `p % 24 ∉ {5, 13, 23}`. -/
theorem collatz_bohm_sontacchi_largest_prime_ge_4001
    (n S K : ℕ) (d : ℕ → ℕ)
    (hn_odd : n % 2 = 1) (hn_gt : 1 < n)
    (hS : 1 ≤ S) (hK : 1 ≤ K)
    (hmono : ∀ i j, i < j → j < K → d i < d j)
    (hlt : ∀ j < K, d j < S)
    (hpow : 3 ^ K < 2 ^ S)
    (hdioph : (2 ^ S - 3 ^ K) * n = bohmNum K d) :
    190537 ≤ K ∧ 301994 ≤ S ∧ S < 2 * K ∧
    (∃ q : ℕ, Nat.Prime q ∧ 4001 ≤ q ∧ q ∣ (2 ^ S - 3 ^ K)) ∧
    ¬ IsSmoothOver primes2To3989 (2 ^ S - 3 ^ K) ∧
    (∀ m e : ℕ, m ≤ 4000 → 2 ^ S - 3 ^ K ≠ m ^ e) ∧
    (∀ p e : ℕ, IsPrime p → 1 ≤ e →
      p % 24 ≠ 5 → p % 24 ≠ 13 → p % 24 ≠ 23 → 2 ^ S - 3 ^ K ≠ p ^ e) := by
  have h22 := collatz_bohm_sontacchi_unconditional_smooth_and_prime_pow_exclusion
    n S K d hn_odd hn_gt hS hK hmono hlt hpow hdioph
  have hD := diophantine_not_smooth_and_not_prime_pow_le_3989 S K (by have := h22.1; omega) hpow
  exact ⟨h22.1, h22.2.1, h22.2.2.1, hD.1, hD.2.1 primes2To3989 primes2To3989_all_prime_lt_4001,
    hD.2.2, h22.2.2.2.2.2.2.2⟩

/-- **Theorem 5.4 (`t21_sign_breaking_and_3n_minus_1_comparison`):**
Honest red-team & sign-breaking comparison contrasting `3n + 1` against `3n - 1`:
1. `3n - 1` has the genuine `17`-cycle (`iterMinus 18 17 = 17`) with denominator
   `3^7 - 2^{11} = 139` (prime) dividing its cycle numerator `2363 = 17 * 139`;
2. On frozen `Collatz.iter` (`3n + 1`), our unconditional floor `P⁺(D) ≥ 4001` exceeds `139` by
   `> 28×` (`28 * 139 < 4001`) and excludes `D = 139^e`, `D = 1093^e`, `D = 3511^e`, and all
   `3989`-smooth denominators;
3. **Honest sign-symmetry wall:** T21's linear-in-`p` `p`-adic Baker bound
   `sharp_padic_baker_linear_in_p` remains strictly sign-symmetric on `|2^S - 3^K|`:
   `padicValInt p ((3 : ℤ)^K - (2 : ℤ)^S) = padicValInt p ((2 : ℤ)^S - (3 : ℤ)^K)`, so `p`-adic
   Baker bounds alone cannot break the `3n + 1` vs `3n - 1` symmetry for large prime factors
   `q ≥ 4001`. -/
theorem t21_sign_breaking_and_3n_minus_1_comparison :
    (iterMinus 18 17 = 17 ∧ 3 ^ 7 - 2 ^ 11 = 139 ∧ Nat.Prime 139 ∧ 17 * 139 = 2363 ∧
      139 ∣ 2363 ∧ 28 * 139 < 4001) ∧
    (∀ (n L : ℕ), IsNontrivialFrozenCycle n L →
      (∃ q : ℕ, Nat.Prime q ∧ 4001 ≤ q ∧ q ∣ (2 ^ evenCount L n - 3 ^ oddCount L n)) ∧
      (∀ e : ℕ, 2 ^ evenCount L n - 3 ^ oddCount L n ≠ 139 ^ e)) ∧
    (∀ p S K : ℕ, IsPrime p → 5 ≤ p → 1 ≤ S → 1 ≤ K →
      padicValInt p ((3 : ℤ) ^ K - (2 : ℤ) ^ S) = padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ∧
      padicValInt p ((3 : ℤ) ^ K - (2 : ℤ) ^ S) ≤
        sharpPadicCoeff p * (max (Nat.log p (max S K) + 2) 24) ^ 2) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro n L h
    exact ⟨collatz_cycle_den_largest_prime_ge_4001 h,
      fun e => (collatz_cycle_den_not_wieferich_prime_pow h).2.1 139 e (by decide)⟩
  · intro p S K hp h5 hS hK
    have hsym : padicValInt p ((3 : ℤ) ^ K - (2 : ℤ) ^ S) =
        padicValInt p ((2 : ℤ) ^ S - (3 : ℤ) ^ K) := by
      rw [show (3 : ℤ) ^ K - (2 : ℤ) ^ S = -((2 : ℤ) ^ S - (3 : ℤ) ^ K) by ring, padicValInt_neg]
    exact ⟨hsym, hsym ▸ sharp_padic_baker_linear_in_p hp h5 S K hS hK⟩

end Collatz.Theory.SharpPadicBakerAndWieferich

/-! ## Axiom Audit (Every Public Theorem) -/

#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.exists_reduced_rel_lattice_basis
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.twoLog_rational_grid_minor
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.padic_rational_grid_leibniz_upper
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.padic_rational_two_log_grid_contradiction
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.padic_baker_rational_units
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.sharp_padic_baker_linear_in_p
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.sharp_padic_baker_linear_in_p_real_log
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.sharp_padic_baker_beats_t20
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.collatz_den_not_smooth_large_sharp
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.wieferich_prime_1093
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.wieferich_prime_3511
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.mirimanoff_prime_11
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.wieferichSafeCert_excludes_prime_pow_dvd
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.pow9_lt_three_pow_from_32000
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.diophantine_largest_prime_of_sharp_suite
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.diophantine_largest_prime_ge_4001_of_K_ge_32000
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.diophantine_largest_prime_ge_3517_of_K_ge_32000
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.diophantine_not_smooth_and_not_prime_pow_le_3989
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.collatz_cycle_den_largest_prime_ge_4001
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.collatz_cycle_den_largest_prime_ge_3517
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.collatz_cycle_den_not_wieferich_prime_pow
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.collatz_bohm_sontacchi_largest_prime_ge_4001
#print axioms Collatz.Theory.SharpPadicBakerAndWieferich.t21_sign_breaking_and_3n_minus_1_comparison
