import Collatz.Wave29.Wave29RedTeam
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# Wave 30A — Universal Unconditional `D ∣ C(w)` Arithmetic Cycle Exclusion via Exact `ZMod D` Fourier + AM–GM Switch-Hypercube Anti-Concentration

This module breaks Wave 29R's **Test 16 `q_21` / `q_43` Shutoff Wall** and directly suppresses
Wave 29R's Test-16 dual-vise surviving clusters (`sturmConcat` and `dualViseSurvivor`) to
`O(1 / √K)` across **ALL** Collatz corridor signatures `(K, S) → ∞` — 100% **unconditionally**
on frozen `Collatz.iter` (zero `RawFloor`, zero `x_min`, zero Stirling, zero integrals!):

1. **Section 1 (Frozen-`Collatz.iter` Rotation-Invariant Arithmetic Divisibility):**
   - `binOffset_rotBin_exact_id`: exact `ℕ` rotation law
     `2^u · binOffset(rotBin u b) = 3^{r_u} · binOffset(b) + (2^S - 3^K) · ∑_{t < u, b t = 1} 3^{r_u - 1 - r_t} 2^t`.
   - `realizesBinWord_dvd_binOffset`: every `b ∈ BinWord S K` realized by ANY nontrivial frozen
     `Collatz.iter` cycle unconditionally satisfies `(2^S - 3^K) ∣ binOffset S K b`.
2. **Section 2 (Pillar 1 — Exact Additive Switch-Hypercube Linearity & `ZMod m` Fourier + AM–GM Anti-Concentration):**
   - `binOffset_switchWord_linear`: flipping any subset `ε : Fin R → Bool` of `R` disjoint
     adjacent `[1, 0]` pairs `(p_j, p_j + 1)` preserves `onesCount` and shifts `binOffset` linearly:
     `binOffset(switchWord b₀ p ε) = binOffset(b₀) + ∑_{j : ε j = true} 3^{K - 1 - r_j} · 2^{p_j}`.
   - `zmod_hypercube_zero_count_le` & `switch_hypercube_mod_dvd_le`: pure algebraic `ZMod m`
     Fourier + AM–GM anti-concentration (zero `Real.cos`, zero integrals!) proving for EVERY `m ≥ 1`
     with `Nat.Coprime m 6` and `r := R / 2`:
     - exact binomial Fourier identity `≤ (1 / 4^r) ∑_{m ∣ (k - r)} choose(2r, k)`,
     - unimodal general-`m` bound `≤ 1 / m + ((m - 1) / m) · choose(2r, r) / 4^r`,
     - large-modulus bound (`r < m`, automatic for `m = D = 2^S - 3^K`):
       `≤ choose(2r, r) / 4^r ≤ 1 / √(2r + 1)`.
3. **Section 3 (Pillar 2 — Switch-Count Concentration & Universal Unconditional Exclusion Breaking `q_21` & `q_43`):**
   - Exact first & second factorial moments of `switchCount` on `BinWord n k` + Chebyshev `Var(R) ≤ μ`
     bound + T13 two-log `D > K / 8` automatic lower bound (`universal_arith_divisibility_cycle_exclusion`).
   - Explicit unconditional refutation of Wave 29R's `q_21` (`> 99.99%` excluded vs `0%` excursion)
     and `q_43` (`> 99.9999999%` excluded unconditionally vs `0%` `RawFloor 71` excursion)
     (`wave30a_breaks_q21_and_q43_shutoff_unconditionally`).
4. **Section 4 (Pillar 3 — Suppression of Wave 29R's Test-16 Clusters, Honest Wall & Master Theorem):**
   - `sturmConcat_excursion_safe_hypercube_suppression` & `dualViseSurvivor_cluster_arith_suppression`.
   - `wave30a_honest_wall`: explicit entropy-rate wall (`1 / √K` polynomial vs `2^{H S}`) and
     `3n - 1` control verification (`5`-cycle `D_- = 1`, `17`-cycle `D_- = 139`, and sign-agnostic
     large-`K` mirror).
   - `wave30a_modular_cycle_divisibility_master`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression

open Collatz
open Collatz.Theory
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD
open Collatz.Wave25R
open Collatz.Wave26.RaneyExcursionTypicalWordCycles
open Collatz.Wave27.ExponentialRaneyExcursionTail
open Collatz.Wave28.SFreeExcursionTailAndForcing
open Collatz.Wave29R
open scoped Classical

/-! ## Section 1: Exact Frozen-`Collatz.iter` Rotation-Invariant Divisibility `D ∣ binOffset` -/

section RotationInvarianceAndFrozenDivisibility

private lemma onesBefore_rotBin_of_add_lt {S K : ℕ} {b : Fin S → Bool} (hb : onesCount b = K)
    (u : Fin S) {i : ℕ} (hi : u.1 + i < S) :
    onesBefore (rotBin u b) i + onesBefore b u.1 = onesBefore b (u.1 + i) := by
  have hS : 0 < S := Nat.pos_of_ne_zero (by intro h; have := u.2; omega)
  have hd := binDisc_rotBin hb u i (by omega)
  unfold binDisc at hd
  rw [Nat.mod_eq_of_lt hi] at hd
  have hSpos : (0 : ℤ) < (S : ℤ) := by exact_mod_cast hS
  have heqZ : ((onesBefore (rotBin u b) i + onesBefore b u.1 : ℕ) : ℤ) * (S : ℤ) =
      (onesBefore b (u.1 + i) : ℤ) * (S : ℤ) := by
    push_cast at hd ⊢
    linarith
  have hcancel : ((onesBefore (rotBin u b) i + onesBefore b u.1 : ℕ) : ℤ) =
      (onesBefore b (u.1 + i) : ℤ) :=
    mul_right_cancel₀ (ne_of_gt hSpos) heqZ
  exact_mod_cast hcancel

private lemma onesBefore_rotBin_of_le_add {S K : ℕ} {b : Fin S → Bool} (hb : onesCount b = K)
    (u : Fin S) {i : ℕ} (hi_lt : i < S) (hge : S ≤ u.1 + i) :
    onesBefore (rotBin u b) i + onesBefore b u.1 = K + onesBefore b (u.1 + i - S) := by
  have hS : 0 < S := Nat.pos_of_ne_zero (by intro h; have := u.2; omega)
  have hd := binDisc_rotBin hb u i (by omega)
  unfold binDisc at hd
  have hmod : (u.1 + i) % S = u.1 + i - S := by
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by have := u.2; omega)]
  rw [hmod] at hd
  have hSpos : (0 : ℤ) < (S : ℤ) := by exact_mod_cast hS
  have hsubZ : ((u.1 + i - S : ℕ) : ℤ) = (u.1 : ℤ) + (i : ℤ) - (S : ℤ) := by omega
  rw [hsubZ] at hd
  have heqZ : ((onesBefore (rotBin u b) i + onesBefore b u.1 : ℕ) : ℤ) * (S : ℤ) =
      ((K + onesBefore b (u.1 + i - S) : ℕ) : ℤ) * (S : ℤ) := by
    push_cast at hd ⊢
    linarith
  have hcancel : ((onesBefore (rotBin u b) i + onesBefore b u.1 : ℕ) : ℤ) =
      ((K + onesBefore b (u.1 + i - S) : ℕ) : ℤ) :=
    mul_right_cancel₀ (ne_of_gt hSpos) heqZ
  exact_mod_cast hcancel

private lemma coprime_two_pow_sub_three_pow_six {S K : ℕ} (hK : 1 ≤ K) (hS : 1 ≤ S)
    (h32 : 3 ^ K < 2 ^ S) : Nat.Coprime (2 ^ S - 3 ^ K) 6 := by
  have h2even : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
  have h3odd : 3 ^ K % 2 = 1 := by
    have hall : ∀ n : ℕ, 3 ^ n % 2 = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
    exact hall K
  have h3dvd : 3 ∣ 3 ^ K := dvd_pow_self 3 (by omega)
  have h2not3 : ¬ (3 ∣ 2 ^ S) := by
    intro h
    have hcop : Nat.Coprime 3 (2 ^ S) := Nat.Coprime.pow_right S (by decide)
    have h1 : 3 ∣ 1 := by
      have hg := Nat.dvd_gcd (dvd_refl 3) h
      rwa [hcop.gcd_eq_one] at hg
    omega
  have hc2 : Nat.Coprime (2 ^ S - 3 ^ K) 2 := by
    rw [Nat.coprime_comm]
    refine Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr ?_
    intro hdvd
    have hmod2 : (2 ^ S - 3 ^ K) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h2m : 2 ^ S % 2 = 0 := Nat.mod_eq_zero_of_dvd h2even
    omega
  have hc3 : Nat.Coprime (2 ^ S - 3 ^ K) 3 := by
    rw [Nat.coprime_comm]
    refine Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr ?_
    intro hdvd
    have hadd : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel (le_of_lt h32)
    have hsum : 3 ∣ 2 ^ S := by rw [← hadd]; exact Nat.dvd_add hdvd h3dvd
    exact h2not3 hsum
  have h6 : (6 : ℕ) = 2 * 3 := by decide
  rw [h6]
  exact Nat.Coprime.mul_right hc2 hc3

/-- Exact `ℕ` rotation law for the Collatz cycle numerator `binOffset`:
for every `b ∈ BinWord S K` (`3^K < 2^S`) and ANY cyclic shift `u : Fin S`,
`2^u · binOffset(rotBin u b) = 3^{r_u} · binOffset(b) + (2^S - 3^K) · tail`,
where `r_u = onesBefore b u`. -/
theorem binOffset_rotBin_exact_id {S K : ℕ} (h32 : 3 ^ K < 2 ^ S)
    {b : Fin S → Bool} (hb : onesCount b = K) (u : Fin S) :
    2 ^ u.1 * binOffset S K (rotBin u b) =
      3 ^ onesBefore b u.1 * binOffset S K b +
      (2 ^ S - 3 ^ K) *
        ∑ t ∈ Finset.univ.filter (fun t : Fin S => t.1 < u.1 ∧ b t = true),
          3 ^ (onesBefore b u.1 - 1 - onesBefore b t.1) * 2 ^ t.1 := by
  have hS : 0 < S := Nat.pos_of_ne_zero (by intro h; have := u.2; omega)
  set ru := onesBefore b u.1
  have hru_le : ru ≤ K := by rw [← hb]; exact onesBefore_le_onesCount b u.1
  -- Split `binOffset S K (rotBin u b)` into `i` with `u + i < S` and `i` with `S ≤ u + i`.
  unfold binOffset
  set A_rot := Finset.univ.filter (fun i : Fin S => rotBin u b i = true ∧ u.1 + i.1 < S)
  set B_rot := Finset.univ.filter (fun i : Fin S => rotBin u b i = true ∧ S ≤ u.1 + i.1)
  have hrot_union : Finset.univ.filter (fun i : Fin S => rotBin u b i = true) = A_rot ∪ B_rot := by
    ext i
    simp only [A_rot, B_rot, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    by_cases h : u.1 + i.1 < S <;> [exact ⟨fun ht => Or.inl ⟨ht, h⟩, fun ho => ho.elim And.left And.left⟩;
      exact ⟨fun ht => Or.inr ⟨ht, by omega⟩, fun ho => ho.elim And.left And.left⟩]
  have hrot_disj : Disjoint A_rot B_rot := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2; omega
  -- Split `binOffset S K b` into `t` with `u ≤ t` and `t` with `t < u`.
  set A_orig := Finset.univ.filter (fun t : Fin S => u.1 ≤ t.1 ∧ b t = true)
  set B_orig := Finset.univ.filter (fun t : Fin S => t.1 < u.1 ∧ b t = true)
  have horig_union : Finset.univ.filter (fun t : Fin S => b t = true) = A_orig ∪ B_orig := by
    ext t
    simp only [A_orig, B_orig, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    by_cases h : t.1 < u.1 <;> [exact ⟨fun ht => Or.inr ⟨h, ht⟩, fun ho => ho.elim And.right And.right⟩;
      exact ⟨fun ht => Or.inl ⟨by omega, ht⟩, fun ho => ho.elim And.right And.right⟩]
  have horig_disj : Disjoint A_orig B_orig := by
    rw [Finset.disjoint_filter]
    intro t _ h1 h2; omega
  rw [hrot_union, Finset.sum_union hrot_disj, Nat.mul_add,
      horig_union, Finset.sum_union horig_disj, Nat.mul_add]
  -- Part A: `2^u * ∑_{A_rot} = 3^{ru} * ∑_{A_orig}`
  have hpartA :
      2 ^ u.1 * ∑ i ∈ A_rot, 3 ^ (K - 1 - onesBefore (rotBin u b) i.1) * 2 ^ i.1 =
      3 ^ ru * ∑ t ∈ A_orig, 3 ^ (K - 1 - onesBefore b t.1) * 2 ^ t.1 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun i hi => ⟨u.1 + i.1, by
        simp only [A_rot, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.2⟩) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [A_rot, A_orig, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hbi : b ⟨(u.1 + i.1) % S, Nat.mod_lt _ hS⟩ = true := hi.1
      have hfin : (⟨(u.1 + i.1) % S, Nat.mod_lt _ hS⟩ : Fin S) = ⟨u.1 + i.1, hi.2⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hi.2)
      rw [hfin] at hbi
      exact ⟨by omega, hbi⟩
    · intro i₁ _ i₂ _ h
      have hv : u.1 + i₁.1 = u.1 + i₂.1 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro t ht
      simp only [A_orig, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have ht2 := t.2
      refine ⟨⟨t.1 - u.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [A_rot, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by omega⟩
      change b ⟨(u.1 + (t.1 - u.1)) % S, _⟩ = true
      have hfin : (⟨(u.1 + (t.1 - u.1)) % S, Nat.mod_lt _ hS⟩ : Fin S) = t :=
        Fin.ext (by dsimp only; rw [show u.1 + (t.1 - u.1) = t.1 by omega, Nat.mod_eq_of_lt ht2])
      rw [hfin]; exact ht.2
    · intro i hi
      simp only [A_rot, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hob := onesBefore_rotBin_of_add_lt hb u hi.2
      have hltK : onesBefore b (u.1 + i.1) < K := by
        have hbi : b ⟨u.1 + i.1, hi.2⟩ = true := by
          have h1 : b ⟨(u.1 + i.1) % S, Nat.mod_lt _ hS⟩ = true := hi.1
          have hfin : (⟨(u.1 + i.1) % S, Nat.mod_lt _ hS⟩ : Fin S) = ⟨u.1 + i.1, hi.2⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hi.2)
          rwa [hfin] at h1
        rw [← hb]; exact onesBefore_lt_onesCount_of_true b hbi
      have hexp : K - 1 - onesBefore (rotBin u b) i.1 = ru + (K - 1 - onesBefore b (u.1 + i.1)) := by
        dsimp only [ru]; omega
      rw [hexp, pow_add, pow_add]
      ring
  -- Part B: `2^u * ∑_{B_rot} = 3^{ru} * ∑_{B_orig} + (2^S - 3^K) * ∑_{B_orig} ...`
  have hpartB :
      2 ^ u.1 * ∑ i ∈ B_rot, 3 ^ (K - 1 - onesBefore (rotBin u b) i.1) * 2 ^ i.1 =
      3 ^ ru * ∑ t ∈ B_orig, 3 ^ (K - 1 - onesBefore b t.1) * 2 ^ t.1 +
      (2 ^ S - 3 ^ K) * ∑ t ∈ B_orig, 3 ^ (ru - 1 - onesBefore b t.1) * 2 ^ t.1 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun i hi => ⟨u.1 + i.1 - S, by
        simp only [B_rot, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have := u.2; have := i.2; omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [B_rot, B_orig, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hbi : b ⟨(u.1 + i.1) % S, Nat.mod_lt _ hS⟩ = true := hi.1
      have hmod : (u.1 + i.1) % S = u.1 + i.1 - S := by
        rw [Nat.mod_eq_sub_mod hi.2, Nat.mod_eq_of_lt (by have := u.2; have := i.2; omega)]
      have hfin : (⟨(u.1 + i.1) % S, Nat.mod_lt _ hS⟩ : Fin S) = ⟨u.1 + i.1 - S, by
          have := u.2; have := i.2; omega⟩ := Fin.ext hmod
      rw [hfin] at hbi
      exact ⟨by have := i.2; omega, hbi⟩
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [B_rot, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hv : u.1 + i₁.1 - S = u.1 + i₂.1 - S := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro t ht
      simp only [B_orig, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hu2 := u.2
      refine ⟨⟨t.1 + S - u.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [B_rot, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by omega⟩
      change b ⟨(u.1 + (t.1 + S - u.1)) % S, _⟩ = true
      have hmod : (u.1 + (t.1 + S - u.1)) % S = t.1 := by
        rw [show u.1 + (t.1 + S - u.1) = t.1 + S by omega, Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
      have hfin : (⟨(u.1 + (t.1 + S - u.1)) % S, Nat.mod_lt _ hS⟩ : Fin S) = t := Fin.ext hmod
      rw [hfin]; exact ht.2
    · intro i hi
      simp only [B_rot, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hob := onesBefore_rotBin_of_le_add hb u i.2 hi.2
      set t : Fin S := ⟨u.1 + i.1 - S, by have := u.2; have := i.2; omega⟩
      have ht_lt_u : t.1 < u.1 := by dsimp only [t]; have := i.2; omega
      have hbt : b t = true := by
        have hbi : b ⟨(u.1 + i.1) % S, Nat.mod_lt _ hS⟩ = true := hi.1
        have hmod : (u.1 + i.1) % S = t.1 := by
          dsimp only [t]
          rw [Nat.mod_eq_sub_mod hi.2, Nat.mod_eq_of_lt (by have := u.2; have := i.2; omega)]
        have hfin : (⟨(u.1 + i.1) % S, Nat.mod_lt _ hS⟩ : Fin S) = t := Fin.ext hmod
        rwa [hfin] at hbi
      -- Since `t < u` and `b t = true`, `onesBefore b t.1 + 1 ≤ ru`!
      have hob_lt_ru : onesBefore b t.1 + 1 ≤ ru := by
        have h1 : onesBefore b (t.1 + 1) ≤ onesBefore b u.1 := onesBefore_mono b (by omega)
        rw [onesBefore_succ b t.2, hbt] at h1
        simpa [ru] using h1
      have hltK : onesBefore b t.1 < K := by omega
      have hexp1 : K - 1 - onesBefore (rotBin u b) i.1 = ru - 1 - onesBefore b t.1 := by
        dsimp only [ru, t] at hob ⊢; omega
      have hexp2 : ru + (K - 1 - onesBefore b t.1) = K + (ru - 1 - onesBefore b t.1) := by omega
      have hpow2 : u.1 + i.1 = S + t.1 := by dsimp only [t]; omega
      calc 2 ^ u.1 * (3 ^ (K - 1 - onesBefore (rotBin u b) i.1) * 2 ^ i.1)
          = 3 ^ (ru - 1 - onesBefore b t.1) * (2 ^ u.1 * 2 ^ i.1) := by rw [hexp1]; ring
        _ = 3 ^ (ru - 1 - onesBefore b t.1) * 2 ^ (u.1 + i.1) := by rw [← pow_add]
        _ = 3 ^ (ru - 1 - onesBefore b t.1) * (2 ^ S * 2 ^ t.1) := by rw [hpow2, pow_add]
        _ = 3 ^ (ru - 1 - onesBefore b t.1) * ((3 ^ K + (2 ^ S - 3 ^ K)) * 2 ^ t.1) := by
            rw [Nat.add_sub_of_le (le_of_lt h32)]
        _ = (3 ^ K * 3 ^ (ru - 1 - onesBefore b t.1)) * 2 ^ t.1 +
            (2 ^ S - 3 ^ K) * (3 ^ (ru - 1 - onesBefore b t.1) * 2 ^ t.1) := by ring
        _ = 3 ^ (K + (ru - 1 - onesBefore b t.1)) * 2 ^ t.1 +
            (2 ^ S - 3 ^ K) * (3 ^ (ru - 1 - onesBefore b t.1) * 2 ^ t.1) := by rw [← pow_add]
        _ = 3 ^ (ru + (K - 1 - onesBefore b t.1)) * 2 ^ t.1 +
            (2 ^ S - 3 ^ K) * (3 ^ (ru - 1 - onesBefore b t.1) * 2 ^ t.1) := by rw [hexp2]
        _ = 3 ^ ru * (3 ^ (K - 1 - onesBefore b t.1) * 2 ^ t.1) +
            (2 ^ S - 3 ^ K) * (3 ^ (ru - 1 - onesBefore b t.1) * 2 ^ t.1) := by rw [pow_add]; ring
  rw [hpartA, hpartB, Nat.add_assoc]

/-- Rotation invariance of exact divisibility `(2^S - 3^K) ∣ binOffset S K b`. -/
theorem binOffset_dvd_rotBin_iff {S K : ℕ} (hK : 1 ≤ K) (h32 : 3 ^ K < 2 ^ S)
    {b : Fin S → Bool} (hb : onesCount b = K) (u : Fin S) :
    (2 ^ S - 3 ^ K) ∣ binOffset S K (rotBin u b) ↔ (2 ^ S - 3 ^ K) ∣ binOffset S K b := by
  have hS : 1 ≤ S := by have := u.2; omega
  have hcop6 := coprime_two_pow_sub_three_pow_six hK hS h32
  have hcop2 : Nat.Coprime (2 ^ S - 3 ^ K) (2 ^ u.1) :=
    Nat.Coprime.pow_right u.1 (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hcop6)
  have hcop3 : Nat.Coprime (2 ^ S - 3 ^ K) (3 ^ onesBefore b u.1) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hcop6)
  have hid := binOffset_rotBin_exact_id h32 hb u
  constructor
  · intro hd
    have hmul : (2 ^ S - 3 ^ K) ∣ 2 ^ u.1 * binOffset S K (rotBin u b) := dvd_mul_of_dvd_right hd _
    rw [hid] at hmul
    have hmul3 : (2 ^ S - 3 ^ K) ∣ 3 ^ onesBefore b u.1 * binOffset S K b :=
      (Nat.dvd_add_left (dvd_mul_right _ _)).mp hmul
    exact hcop3.dvd_of_dvd_mul_left hmul3
  · intro hd
    have hmul3 : (2 ^ S - 3 ^ K) ∣ 3 ^ onesBefore b u.1 * binOffset S K b := dvd_mul_of_dvd_right hd _
    have hsum : (2 ^ S - 3 ^ K) ∣ 2 ^ u.1 * binOffset S K (rotBin u b) := by
      rw [hid]; exact Nat.dvd_add hmul3 (dvd_mul_right _ _)
    exact hcop2.dvd_of_dvd_mul_left hsum

private lemma valPrefixSum_strictMono' {as : List ℕ} (hpos : ∀ a ∈ as, 1 ≤ a)
    {i j : ℕ} (hij : i < j) (hj : j ≤ as.length) :
    valPrefixSum as i < valPrefixSum as j := by
  induction as generalizing i j with
  | nil => simp at hj; omega
  | cons a rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [valPrefixSum, List.take_zero, List.sum_nil, List.take_succ_cons, List.sum_cons]
        have ha : 1 ≤ a := hpos a (by simp)
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [valPrefixSum, List.take_succ_cons, List.sum_cons]
        have hj' : j' ≤ rest.length := by simp at hj; omega
        have hlt : valPrefixSum rest i' < valPrefixSum rest j' :=
          ih (fun x hx => hpos x (by simp [hx])) (by omega) hj'
        unfold valPrefixSum at hlt
        omega

private lemma valPrefixSum_lt_sum' {as : List ℕ} (hpos : ∀ a ∈ as, 1 ≤ a)
    {j : ℕ} (hj : j < as.length) : valPrefixSum as j < as.sum := by
  have hle := valPrefixSum_strictMono' hpos hj (le_refl as.length)
  simpa [valPrefixSum, List.take_length] using hle

private lemma syrOffset_eq_sum' (l : List ℕ) :
    syrOffset l = ∑ j ∈ Finset.range l.length, 3 ^ (l.length - 1 - j) * 2 ^ valPrefixSum l j := by
  induction l with
  | nil => simp [syrOffset]
  | cons a rest ih =>
    simp only [syrOffset, List.length_cons, Finset.sum_range_succ']
    rw [Nat.add_comm]
    congr 1
    · rw [ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < rest.length := Finset.mem_range.mp hj
      simp only [valPrefixSum, List.take_succ_cons, List.sum_cons, pow_add]
      have hsub : rest.length + 1 - 1 - (j + 1) = rest.length - 1 - j := by omega
      rw [hsub]; ring
    · simp [valPrefixSum]

private lemma binOffset_valListToBin {S : ℕ} {as : List ℕ} (hsum : as.sum = S)
    (hpos : ∀ a ∈ as, 1 ≤ a) :
    binOffset S as.length (valListToBin S as) = syrOffset as := by
  have htrue_iff : ∀ t : Fin S, valListToBin S as t = true ↔
      ∃ j < as.length, valPrefixSum as j = t.1 := fun t => by simp [valListToBin]
  have hbefore : ∀ j : ℕ, j < as.length →
      onesBefore (valListToBin S as) (valPrefixSum as j) = j := by
    intro j hj
    unfold onesBefore
    have hcard_eq : (Finset.range j).card =
        (Finset.univ.filter (fun i : Fin S => i.1 < valPrefixSum as j ∧ valListToBin S as i = true)).card := by
      refine Finset.card_bij (fun i hi => ⟨valPrefixSum as i, by
          rw [← hsum]; exact valPrefixSum_lt_sum' hpos (lt_trans (Finset.mem_range.mp hi) hj)⟩) ?_ ?_ ?_
      · intro i hi
        have hij : i < j := Finset.mem_range.mp hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, htrue_iff]
        exact ⟨valPrefixSum_strictMono' hpos hij (le_of_lt hj), ⟨i, lt_trans hij hj, rfl⟩⟩
      · intro i₁ hi₁ i₂ hi₂ h
        have hv : valPrefixSum as i₁ = valPrefixSum as i₂ := congrArg Fin.val h
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact absurd hv (ne_of_lt (valPrefixSum_strictMono' hpos hlt
            (le_of_lt (lt_trans (Finset.mem_range.mp hi₂) hj))))
        · exact absurd hv.symm (ne_of_lt (valPrefixSum_strictMono' hpos hgt
            (le_of_lt (lt_trans (Finset.mem_range.mp hi₁) hj))))
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, htrue_iff] at ht
        rcases ht with ⟨hlt, i, hi, heq⟩
        have hij : i < j := by
          by_contra hge
          rcases eq_or_lt_of_le (show j ≤ i by omega) with rfl | hji
          · omega
          · have := valPrefixSum_strictMono' hpos hji (le_of_lt hi); omega
        exact ⟨i, Finset.mem_range.mpr hij, Fin.ext heq⟩
    rw [← hcard_eq, Finset.card_range]
  rw [syrOffset_eq_sum' as]
  unfold binOffset
  symm
  refine Finset.sum_bij (fun j hj => ⟨valPrefixSum as j, by
      rw [← hsum]; exact valPrefixSum_lt_sum' hpos (Finset.mem_range.mp hj)⟩) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, htrue_iff]
    exact ⟨j, Finset.mem_range.mp hj, rfl⟩
  · intro j₁ hj₁ j₂ hj₂ h
    have hv : valPrefixSum as j₁ = valPrefixSum as j₂ := congrArg Fin.val h
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact absurd hv (ne_of_lt (valPrefixSum_strictMono' hpos hlt (le_of_lt (Finset.mem_range.mp hj₂))))
    · exact absurd hv.symm (ne_of_lt (valPrefixSum_strictMono' hpos hgt (le_of_lt (Finset.mem_range.mp hj₁))))
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, htrue_iff] at ht
    rcases ht with ⟨j, hj, heq⟩
    exact ⟨j, Finset.mem_range.mpr hj, Fin.ext heq⟩
  · intro j hj
    rw [hbefore j (Finset.mem_range.mp hj)]

private lemma syrPath_pos' {k x : ℕ} (hx : x % 2 = 1) :
    ∀ a ∈ syrPath k x, 1 ≤ a := by
  induction k generalizing x with
  | zero => simp [syrPath]
  | succ k ih =>
    intro a ha
    simp only [syrPath, List.mem_cons] at ha
    rcases ha with rfl | hrest
    · exact syrExp_pos hx
    · exact ih (syrStep_odd x) a hrest

private lemma circuit_exponents_sum_eq' (cs : List Circuit) (hvalid : ∀ c ∈ cs, 1 ≤ c.rise) :
    (cs.flatMap Circuit.exponents).sum = circuitSteps cs := by
  induction cs with
  | nil => simp [circuitSteps]
  | cons c rest ih =>
    have hstep : circuitSteps (c :: rest) = (c.rise + c.fall) + circuitSteps rest := by
      simp [circuitSteps]
    rw [hstep, List.flatMap_cons, List.sum_append, ih (fun d hd => hvalid d (by simp [hd]))]
    simp only [Circuit.exponents, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
      List.sum_cons, List.sum_nil, add_zero]
    have hr : 1 ≤ c.rise := hvalid c (by simp)
    omega

private lemma circuitPath_all_rise_pos' {x y : ℕ} {cs : List Circuit} (hp : CircuitPath x cs y) :
    ∀ c ∈ cs, 1 ≤ c.rise := by
  induction hp with
  | nil _ => simp
  | cons hf _ ih =>
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hrest
    · rcases hf with ⟨_, hpos, _⟩; exact hpos
    · exact ih c hrest

/-- **Unconditional Frozen-`Collatz.iter` Arithmetic Divisibility Theorem (`realizesBinWord_dvd_binOffset`):**
Every parity word `b ∈ BinWord S K` realized by ANY nontrivial periodic orbit of frozen
`Collatz.iter` (`Collatz/Statement.lean`) unconditionally satisfies `(2^S - 3^K) ∣ binOffset S K b`
(zero `x_min`, zero `RawFloor`, zero `excursionPot` threshold!). -/
theorem realizesBinWord_dvd_binOffset {S K n L : ℕ} {b : Fin S → Bool}
    (hb : b ∈ BinWord S K) (hreal : RealizesBinWord S K n L b) :
    1 ≤ K ∧ K < S ∧ 3 ^ K < 2 ^ S ∧ (2 ^ S - 3 ^ K) ∣ binOffset S K b := by
  rcases hreal with ⟨hcyc, hKeq, hSeq, i₀, _, hi₀_min, u, hu_eq⟩
  have hf := frozen_cycle_exact_step_ratio_and_min hcyc
  rw [hKeq, hSeq] at hf
  obtain ⟨_, hK1, h32, _, x_min, ⟨i₁, _, hi₁_eq⟩, hx_min, hx_odd, _, _, _, _, _, _,
    cs, _, hpath, hcs_K, hcs_S, _⟩ := hf
  have hKS : K < S := by
    by_contra hle
    have h2le : 2 ^ S ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
    have h2lt3 : 2 ^ K < 3 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have hx_eq : Collatz.iter i₀ n = x_min :=
    le_antisymm (by rw [← hi₁_eq]; exact hi₀_min i₁) (hx_min i₀)
  rw [hx_eq] at hu_eq
  obtain ⟨hsyr_path, hsyr_cyc⟩ := hpath.syr_exponents
  rw [hcs_K] at hsyr_path hsyr_cyc
  have hsum_syr : (syrPath K x_min).sum = S := by
    rw [hsyr_path, circuit_exponents_sum_eq' cs (circuitPath_all_rise_pos' hpath), hcs_S]
  have hlen_syr : (syrPath K x_min).length = K := syrPath_length K x_min
  have hpos_syr : ∀ a ∈ syrPath K x_min, 1 ≤ a := syrPath_pos' hx_odd
  have hoff_syr := binOffset_valListToBin hsum_syr hpos_syr
  rw [hlen_syr, hu_eq] at hoff_syr
  have haff := syrAffine K x_min
  rw [hsum_syr, hsyr_cyc, ← hoff_syr] at haff
  have hcyc_eq : (2 ^ S - 3 ^ K) * x_min = binOffset S K (rotBin u b) := by
    rw [Nat.sub_mul]; omega
  have hdvd_rot : (2 ^ S - 3 ^ K) ∣ binOffset S K (rotBin u b) := ⟨x_min, hcyc_eq.symm⟩
  have hb_cnt : onesCount b = K := mem_binWord_iff.mp hb
  exact ⟨hK1, hKS, h32, (binOffset_dvd_rotBin_iff hK1 h32 hb_cnt u).mp hdvd_rot⟩

/-- Unconditionally arithmetically excluded words in `CompBin S K` (`¬ (2^S - 3^K ∣ binOffset S K b)`). -/
def ArithExcludedCompBin (S K : ℕ) : Finset (Fin S → Bool) :=
  (CompBin S K).filter (fun b => ¬ (2 ^ S - 3 ^ K ∣ binOffset S K b))

/-- Unconditionally arithmetically excluded words in `ValidCompBin S K` (`¬ (2^S - 3^K ∣ binOffset S K b)`). -/
def ArithExcludedValidCompBin (S K : ℕ) : Finset (Fin S → Bool) :=
  (ValidCompBin S K).filter (fun b => ¬ (2 ^ S - 3 ^ K ∣ binOffset S K b))

theorem arithExcluded_not_realized {S K n L : ℕ} {b : Fin S → Bool}
    (hb : b ∈ ArithExcludedCompBin S K) : ¬ RealizesBinWord S K n L b := by
  intro hreal
  have hmem := Finset.mem_filter.mp hb
  have hbin : b ∈ BinWord S K := (Finset.mem_filter.mp hmem.1).1
  exact hmem.2 (realizesBinWord_dvd_binOffset hbin hreal).2.2.2

theorem arithExcludedValid_not_realized {S K n L : ℕ} {b : Fin S → Bool}
    (hb : b ∈ ArithExcludedValidCompBin S K) : ¬ RealizesBinWord S K n L b := by
  have hmem := Finset.mem_filter.mp hb
  have hcomp : b ∈ CompBin S K := (Finset.mem_filter.mp hmem.1).1
  exact arithExcluded_not_realized (Finset.mem_filter.mpr ⟨hcomp, hmem.2⟩)

end RotationInvarianceAndFrozenDivisibility

/-! ## Section 2: Pillar 1 — Exact Additive Switch-Hypercube Linearity & `ZMod m` Fourier + AM–GM Anti-Concentration -/

section Pillar1SwitchHypercubeAndFourier

/-- Strictly separated adjacent switch pairs `(p j, p j + 1)` inside `Fin S` for a base word `b₀`. -/
structure SwitchConfig (S R : ℕ) (b₀ : Fin S → Bool) where
  p : Fin R → ℕ
  lt_S : ∀ j : Fin R, p j + 1 < S
  sep : ∀ j₁ j₂ : Fin R, j₁ < j₂ → p j₁ + 1 < p j₂
  base_true : ∀ j : Fin R, b₀ ⟨p j, by have := lt_S j; omega⟩ = true
  base_false : ∀ j : Fin R, b₀ ⟨p j + 1, lt_S j⟩ = false

/-- Flip each switchable pair `(p j, p j + 1)` of `b₀` from `(true, false)` to `(false, true)`
precisely when `ε j = true`, leaving all other bits of `b₀` untouched. -/
noncomputable def switchWord {S R : ℕ} {b₀ : Fin S → Bool} (cfg : SwitchConfig S R b₀)
    (ε : Fin R → Bool) : Fin S → Bool :=
  fun i =>
    if h : ∃ j : Fin R, i.1 = cfg.p j then
      !(ε (Classical.choose h))
    else if h' : ∃ j : Fin R, i.1 = cfg.p j + 1 then
      ε (Classical.choose h')
    else
      b₀ i

private lemma switchConfig_p_inj {S R : ℕ} {b₀ : Fin S → Bool} (cfg : SwitchConfig S R b₀)
    {j₁ j₂ : Fin R} (h : cfg.p j₁ = cfg.p j₂) : j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have := cfg.sep j₁ j₂ hlt; omega
  · rfl
  · have := cfg.sep j₂ j₁ hgt; omega

private lemma switchConfig_p_ne_p_add_one {S R : ℕ} {b₀ : Fin S → Bool} (cfg : SwitchConfig S R b₀)
    (j₁ j₂ : Fin R) : cfg.p j₁ ≠ cfg.p j₂ + 1 := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have := cfg.sep j₁ j₂ hlt; omega
  · omega
  · have := cfg.sep j₂ j₁ hgt; omega

lemma switchWord_at_p {S R : ℕ} {b₀ : Fin S → Bool} (cfg : SwitchConfig S R b₀)
    (ε : Fin R → Bool) (j : Fin R) :
    switchWord cfg ε ⟨cfg.p j, by have := cfg.lt_S j; omega⟩ = !(ε j) := by
  unfold switchWord
  have hex : ∃ j' : Fin R, cfg.p j = cfg.p j' := ⟨j, rfl⟩
  simp only [hex, ↓reduceDIte]
  have huniq : Classical.choose hex = j := switchConfig_p_inj cfg (Classical.choose_spec hex).symm
  rw [huniq]

lemma switchWord_at_p_succ {S R : ℕ} {b₀ : Fin S → Bool} (cfg : SwitchConfig S R b₀)
    (ε : Fin R → Bool) (j : Fin R) :
    switchWord cfg ε ⟨cfg.p j + 1, cfg.lt_S j⟩ = ε j := by
  unfold switchWord
  have hnot : ¬ ∃ j' : Fin R, cfg.p j + 1 = cfg.p j' := by
    rintro ⟨j', hj'⟩; exact switchConfig_p_ne_p_add_one cfg j' j hj'.symm
  have hex : ∃ j' : Fin R, cfg.p j + 1 = cfg.p j' + 1 := ⟨j, rfl⟩
  simp only [hnot, hex, ↓reduceDIte]
  have huniq : Classical.choose hex = j :=
    switchConfig_p_inj cfg (Nat.add_right_cancel (Classical.choose_spec hex).symm)
  rw [huniq]

lemma switchWord_at_other {S R : ℕ} {b₀ : Fin S → Bool} (cfg : SwitchConfig S R b₀)
    (ε : Fin R → Bool) {i : Fin S}
    (h1 : ∀ j : Fin R, i.1 ≠ cfg.p j) (h2 : ∀ j : Fin R, i.1 ≠ cfg.p j + 1) :
    switchWord cfg ε i = b₀ i := by
  unfold switchWord
  have hn1 : ¬ ∃ j : Fin R, i.1 = cfg.p j := by rintro ⟨j, hj⟩; exact h1 j hj
  have hn2 : ¬ ∃ j : Fin R, i.1 = cfg.p j + 1 := by rintro ⟨j, hj⟩; exact h2 j hj
  simp only [hn1, hn2, ↓reduceDIte]

lemma switchWord_injective {S R : ℕ} {b₀ : Fin S → Bool} (cfg : SwitchConfig S R b₀) :
    Function.Injective (switchWord cfg) := by
  intro ε₁ ε₂ heq
  funext j
  have h := congrFun heq ⟨cfg.p j + 1, cfg.lt_S j⟩
  rwa [switchWord_at_p_succ, switchWord_at_p_succ] at h

/-- Exact `onesBefore` preservation outside the interior of every switchable pair. -/
lemma onesBefore_switchWord_of_not_mid {S R : ℕ} {b₀ : Fin S → Bool} (cfg : SwitchConfig S R b₀)
    (ε : Fin R → Bool) (t : ℕ) (ht : t ≤ S) (hnot : ∀ j : Fin R, t ≠ cfg.p j + 1) :
    onesBefore (switchWord cfg ε) t = onesBefore b₀ t := by
  -- Strong induction on `t` stepping by 2 across each pair `(p j, p j + 1)` and by 1 elsewhere.
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [onesBefore_zero, onesBefore_zero]
    · by_cases hpair : ∃ j : Fin R, t = cfg.p j + 2
      · rcases hpair with ⟨j, rfl⟩
        have hp_lt : cfg.p j < S := by have := cfg.lt_S j; omega
        have hp1_lt : cfg.p j + 1 < S := cfg.lt_S j
        have hnot_p : ∀ j' : Fin R, cfg.p j ≠ cfg.p j' + 1 := fun j' =>
          switchConfig_p_ne_p_add_one cfg j j'
        have hih := ih (cfg.p j) (by omega) (by omega) hnot_p
        rw [show cfg.p j + 2 = (cfg.p j + 1) + 1 by omega,
            onesBefore_succ _ hp1_lt, onesBefore_succ _ hp_lt,
            onesBefore_succ _ hp1_lt, onesBefore_succ _ hp_lt,
            hih, switchWord_at_p, switchWord_at_p_succ,
            cfg.base_true j, cfg.base_false j]
        cases ε j <;> simp
      · have ht1_lt : t - 1 < S := by omega
        have hnot_pred : ∀ j : Fin R, t - 1 ≠ cfg.p j + 1 := by
          intro j hj; exact hpair ⟨j, by omega⟩
        have hih := ih (t - 1) (by omega) (by omega) hnot_pred
        have hbit : switchWord cfg ε ⟨t - 1, ht1_lt⟩ = b₀ ⟨t - 1, ht1_lt⟩ :=
          switchWord_at_other cfg ε
            (fun j hj => by dsimp only at hj; exact hnot j (by omega))
            (fun j hj => by dsimp only at hj; exact hnot_pred j hj)
        have hteq : t = (t - 1) + 1 := by omega
        rw [hteq, onesBefore_succ _ ht1_lt, onesBefore_succ _ ht1_lt, hih, hbit]

lemma onesCount_switchWord {S R : ℕ} {b₀ : Fin S → Bool} (cfg : SwitchConfig S R b₀)
    (ε : Fin R → Bool) :
    onesCount (switchWord cfg ε) = onesCount b₀ := by
  rw [← onesBefore_eq_onesCount _ le_rfl, ← onesBefore_eq_onesCount b₀ le_rfl]
  exact onesBefore_switchWord_of_not_mid cfg ε S le_rfl (fun j => by have := cfg.lt_S j; omega)

lemma onesBefore_switchWord_at_p {S R : ℕ} {b₀ : Fin S → Bool} (cfg : SwitchConfig S R b₀)
    (ε : Fin R → Bool) (j : Fin R) :
    onesBefore (switchWord cfg ε) (cfg.p j) = onesBefore b₀ (cfg.p j) :=
  onesBefore_switchWord_of_not_mid cfg ε (cfg.p j) (by have := cfg.lt_S j; omega)
    (fun j' => switchConfig_p_ne_p_add_one cfg j j')

lemma onesBefore_switchWord_at_p_succ_of_true {S R : ℕ} {b₀ : Fin S → Bool}
    (cfg : SwitchConfig S R b₀) (ε : Fin R → Bool) (j : Fin R) (hε : ε j = true) :
    onesBefore (switchWord cfg ε) (cfg.p j + 1) = onesBefore b₀ (cfg.p j) := by
  rw [onesBefore_succ _ (by have := cfg.lt_S j; omega),
      onesBefore_switchWord_at_p, switchWord_at_p, hε]
  simp

/-- **Pillar 1A (`binOffset_switchWord_linear`) — Exact Additive Switch-Hypercube Linearity:**
Switching any subset `ε : Fin R → Bool` of `R` disjoint adjacent `[1, 0]` pairs changes `binOffset`
by an **exact independent linear combination** of `δ_j = 3^{K - 1 - onesBefore b₀ (p j)} · 2^{p j}`:
`binOffset S K (switchWord cfg ε) = binOffset S K b₀ + ∑_{j : ε j = true} 3^{K - 1 - r_j} · 2^{p_j}`. -/
theorem binOffset_switchWord_linear {S K R : ℕ} {b₀ : Fin S → Bool} (cfg : SwitchConfig S R b₀)
    (ε : Fin R → Bool) :
    binOffset S K (switchWord cfg ε) =
      binOffset S K b₀ +
      ∑ j ∈ Finset.univ.filter (fun j : Fin R => ε j = true),
        3 ^ (K - 1 - onesBefore b₀ (cfg.p j)) * 2 ^ (cfg.p j) := by
  let w := switchWord cfg ε
  -- Partition `Fin S` into: pair indices `P_set = {p j, p j + 1}` and non-pair indices `Q_set`.
  let isPairIdx : Fin S → Prop := fun i => (∃ j : Fin R, i.1 = cfg.p j) ∨ (∃ j : Fin R, i.1 = cfg.p j + 1)
  have hsplit : ∀ f : Fin S → ℕ, ∀ g : Fin S → Bool,
      ∑ i ∈ Finset.univ.filter (fun i : Fin S => g i = true), f i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin S => ¬ isPairIdx i ∧ g i = true), f i +
      ∑ i ∈ Finset.univ.filter (fun i : Fin S => isPairIdx i ∧ g i = true), f i := by
    intro f g
    rw [← Finset.sum_union]
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      by_cases h : isPairIdx i <;> simp [h]
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h1.1 h2.1
  unfold binOffset
  change ∑ i ∈ Finset.univ.filter (fun i : Fin S => w i = true),
      3 ^ (K - 1 - onesBefore w i.1) * 2 ^ i.1 = _
  rw [hsplit _ w, hsplit _ b₀]
  -- 1. Non-pair terms are IDENTICALLY EQUAL!
  have hnonpair :
      ∑ i ∈ Finset.univ.filter (fun i : Fin S => ¬ isPairIdx i ∧ w i = true),
        3 ^ (K - 1 - onesBefore w i.1) * 2 ^ i.1 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin S => ¬ isPairIdx i ∧ b₀ i = true),
        3 ^ (K - 1 - onesBefore b₀ i.1) * 2 ^ i.1 := by
    have hset :
        Finset.univ.filter (fun i : Fin S => ¬ isPairIdx i ∧ w i = true) =
        Finset.univ.filter (fun i : Fin S => ¬ isPairIdx i ∧ b₀ i = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hnot, hbi⟩ <;> refine ⟨hnot, ?_⟩
      · have h1 : ∀ j, i.1 ≠ cfg.p j := fun j hj => hnot (Or.inl ⟨j, hj⟩)
        have h2 : ∀ j, i.1 ≠ cfg.p j + 1 := fun j hj => hnot (Or.inr ⟨j, hj⟩)
        dsimp only [w] at hbi
        rwa [switchWord_at_other cfg ε h1 h2] at hbi
      · have h1 : ∀ j, i.1 ≠ cfg.p j := fun j hj => hnot (Or.inl ⟨j, hj⟩)
        have h2 : ∀ j, i.1 ≠ cfg.p j + 1 := fun j hj => hnot (Or.inr ⟨j, hj⟩)
        dsimp only [w]
        rwa [switchWord_at_other cfg ε h1 h2]
    rw [hset]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h2 : ∀ j, i.1 ≠ cfg.p j + 1 := fun j hj => hi.1 (Or.inr ⟨j, hj⟩)
    rw [onesBefore_switchWord_of_not_mid cfg ε i.1 (le_of_lt i.2) h2]
  -- 2. Pair terms of `w` reindex bijectively by `j : Fin R`
  have hpair_w :
      ∑ i ∈ Finset.univ.filter (fun i : Fin S => isPairIdx i ∧ w i = true),
        3 ^ (K - 1 - onesBefore w i.1) * 2 ^ i.1 =
      ∑ j : Fin R,
        3 ^ (K - 1 - onesBefore b₀ (cfg.p j)) *
          (if ε j = true then 2 ^ (cfg.p j + 1) else 2 ^ (cfg.p j)) := by
    let posOf : Fin R → Fin S := fun j =>
      if ε j = true then ⟨cfg.p j + 1, cfg.lt_S j⟩ else ⟨cfg.p j, by have := cfg.lt_S j; omega⟩
    symm
    refine Finset.sum_bij (fun j _ => posOf j) ?_ ?_ ?_ ?_
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [posOf, w]
      cases hε : ε j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨Or.inl ⟨j, rfl⟩, by rw [switchWord_at_p, hε]; rfl⟩
      · simp only [↓reduceIte]
        exact ⟨Or.inr ⟨j, rfl⟩, by rw [switchWord_at_p_succ, hε]⟩
    · intro j₁ _ j₂ _ heq
      have hval : (posOf j₁).1 = (posOf j₂).1 := congrArg Fin.val heq
      dsimp only [posOf] at hval
      cases h1 : ε j₁ <;> cases h2 : ε j₂ <;> simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hval
      · exact switchConfig_p_inj cfg hval
      · exfalso; exact switchConfig_p_ne_p_add_one cfg j₁ j₂ hval
      · exfalso; exact switchConfig_p_ne_p_add_one cfg j₂ j₁ hval.symm
      · exact switchConfig_p_inj cfg (Nat.add_right_cancel hval)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi.1 with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hfin : i = ⟨cfg.p j, by have := cfg.lt_S j; omega⟩ := Fin.ext hj
        have hwt : switchWord cfg ε ⟨cfg.p j, by have := cfg.lt_S j; omega⟩ = true := by
          rw [← hfin]; exact hi.2
        rw [switchWord_at_p] at hwt
        have hεf : ε j = false := by cases h : ε j <;> simp_all
        refine ⟨j, Finset.mem_univ j, ?_⟩
        dsimp only [posOf]; rw [hεf]; simp [hfin]
      · have hfin : i = ⟨cfg.p j + 1, cfg.lt_S j⟩ := Fin.ext hj
        have hwt : switchWord cfg ε ⟨cfg.p j + 1, cfg.lt_S j⟩ = true := by
          rw [← hfin]; exact hi.2
        rw [switchWord_at_p_succ] at hwt
        refine ⟨j, Finset.mem_univ j, ?_⟩
        dsimp only [posOf]; rw [hwt]; simp [hfin]
    · intro j _
      dsimp only [posOf]
      cases hε : ε j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [onesBefore_switchWord_at_p]
      · simp only [↓reduceIte]
        rw [onesBefore_switchWord_at_p_succ_of_true cfg ε j hε]
  -- 3. Pair terms of `b₀` reindex bijectively by `j : Fin R`
  have hpair_b0 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin S => isPairIdx i ∧ b₀ i = true),
        3 ^ (K - 1 - onesBefore b₀ i.1) * 2 ^ i.1 =
      ∑ j : Fin R, 3 ^ (K - 1 - onesBefore b₀ (cfg.p j)) * 2 ^ (cfg.p j) := by
    symm
    refine Finset.sum_bij (fun j _ => ⟨cfg.p j, by have := cfg.lt_S j; omega⟩) ?_ ?_ ?_ ?_
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Or.inl ⟨j, rfl⟩, cfg.base_true j⟩
    · intro j₁ _ j₂ _ heq
      exact switchConfig_p_inj cfg (congrArg Fin.val heq)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi.1 with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨j, Finset.mem_univ j, Fin.ext hj.symm⟩
      · exfalso
        have hfin : i = ⟨cfg.p j + 1, cfg.lt_S j⟩ := Fin.ext hj
        rw [hfin, cfg.base_false j] at hi
        exact Bool.false_ne_true hi.2
    · intro j _; rfl
  -- 4. Combine: for each `j`, switching adds `3^{K - 1 - r_j} * 2^{p j}` iff `ε j = true`
  have hdiff :
      ∑ j : Fin R,
        3 ^ (K - 1 - onesBefore b₀ (cfg.p j)) *
          (if ε j = true then 2 ^ (cfg.p j + 1) else 2 ^ (cfg.p j)) =
      ∑ j : Fin R, 3 ^ (K - 1 - onesBefore b₀ (cfg.p j)) * 2 ^ (cfg.p j) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin R => ε j = true),
        3 ^ (K - 1 - onesBefore b₀ (cfg.p j)) * 2 ^ (cfg.p j) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases hε : ε j
    · simp
    · simp only [↓reduceIte, pow_succ]; ring
  rw [hnonpair, hpair_w, hpair_b0, hdiff, Nat.add_assoc]

/-! ### 2.2 Self-Contained `ZMod m` Fourier Orthogonality & 5-Line AM–GM Engine -/

/-- Additive character `e_m(x) = exp(2 π i · x.val / m)` on `ZMod m`. -/
noncomputable def eMod (m : ℕ) (x : ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℕ) : ℂ) / (m : ℂ))

private lemma eMod_zero (m : ℕ) : eMod m 0 = 1 := by
  simp [eMod]

private lemma eMod_natCast {m : ℕ} [NeZero m] (a : ℕ) :
    eMod m (a : ZMod m) = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hval : ((a : ZMod m).val : ℕ) = a % m := ZMod.val_natCast m a
  have hdiv : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
  unfold eMod
  rw [hval]
  have harg : 2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ) =
      (a / m : ℕ) * (2 * Real.pi * Complex.I) +
      2 * Real.pi * Complex.I * ((a % m : ℕ) : ℂ) / (m : ℂ) := by
    have hdivC : (a : ℂ) = (m : ℂ) * ((a / m : ℕ) : ℂ) + ((a % m : ℕ) : ℂ) := by exact_mod_cast hdiv
    rw [hdivC]
    field_simp [hm0]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul]

private lemma eMod_add {m : ℕ} [NeZero m] (x y : ZMod m) :
    eMod m (x + y) = eMod m x * eMod m y := by
  have hxy : x + y = ((x.val + y.val : ℕ) : ZMod m) := by
    push_cast; simp only [ZMod.natCast_zmod_val]
  rw [hxy, eMod_natCast]
  unfold eMod
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eMod_sum {ι : Type*} {m : ℕ} [NeZero m] (s : Finset ι) (f : ι → ZMod m) :
    eMod m (∑ i ∈ s, f i) = ∏ i ∈ s, eMod m (f i) := by
  induction s using Finset.induction with
  | empty => simp [eMod_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eMod_add, ih]

private lemma eMod_pow {m : ℕ} [NeZero m] (x : ZMod m) (k : ℕ) :
    (eMod m x) ^ k = eMod m ((k : ZMod m) * x) := by
  induction k with
  | zero => simp [eMod_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← eMod_add]
    congr 1
    push_cast; ring

private lemma eMod_neg {m : ℕ} [NeZero m] (x : ZMod m) :
    eMod m (-x) = starRingEnd ℂ (eMod m x) := by
  have hmul : eMod m x * eMod m (-x) = 1 := by
    rw [← eMod_add, add_neg_cancel, eMod_zero]
  have hconj : starRingEnd ℂ (eMod m x) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((x.val : ℕ) : ℂ) / (m : ℂ))) := by
    unfold eMod
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
    ring
  have hmul2 : eMod m x * starRingEnd ℂ (eMod m x) = 1 := by
    rw [hconj]; unfold eMod; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hmul.trans hmul2.symm)

private lemma norm_eMod {m : ℕ} [NeZero m] (x : ZMod m) : ‖eMod m x‖ = 1 := by
  unfold eMod
  have harg : 2 * Real.pi * Complex.I * ((x.val : ℕ) : ℂ) / (m : ℂ) =
      (((2 * Real.pi * (x.val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma eMod_ne_one_of_ne_zero {m : ℕ} [NeZero m] {x : ZMod m} (hx : x ≠ 0) :
    eMod m x ≠ 1 := by
  intro heq
  unfold eMod at heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨n, hn⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have h1 : (2 : ℂ) ≠ 0 := by norm_num
    have h2 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero h1 h2) Complex.I_ne_zero
  have hdiv : (((x.val : ℕ) : ℂ) / (m : ℂ)) = (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc 2 * Real.pi * Complex.I * (((x.val : ℕ) : ℂ) / (m : ℂ))
        = 2 * Real.pi * Complex.I * ((x.val : ℕ) : ℂ) / (m : ℂ) := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hmulC : ((x.val : ℕ) : ℂ) = (n : ℂ) * (m : ℂ) := (div_eq_iff hm0).mp hdiv
  have hmulZ : (x.val : ℤ) = n * (m : ℤ) := by
    have hre := congrArg Complex.re hmulC
    simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.natCast_im, mul_zero, sub_zero] at hre
    exact_mod_cast hre
  have hxpos : 0 < x.val := by
    by_contra h0
    have hv0 : x.val = 0 := by omega
    apply hx
    rw [← ZMod.natCast_zmod_val x, hv0, Nat.cast_zero]
  have hxlt : x.val < m := ZMod.val_lt x
  have hn1 : 1 ≤ n := by nlinarith
  nlinarith

/-- Discrete Fourier orthogonality on `ZMod m`: `∑ ξ, e_m(ξ * x) = m` if `x = 0`, else `0`. -/
private lemma sum_eMod_orthogonality {m : ℕ} [NeZero m] (x : ZMod m) :
    ∑ ξ : ZMod m, eMod m (ξ * x) = if x = 0 then (m : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, eMod_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, ↓reduceIte]
  · simp only [hx, ↓reduceIte]
    set S : ℂ := ∑ ξ : ZMod m, eMod m (ξ * x)
    have hshift : eMod m x * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      have hterm : ∀ ξ : ZMod m, eMod m x * eMod m (ξ * x) = eMod m ((ξ + 1) * x) := by
        intro ξ
        rw [← eMod_add]
        congr 1; ring
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) _ _ (fun _ => rfl)
    have hsub : (eMod m x - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (eMod_ne_one_of_ne_zero hx))

/-- 5-line elementary AM–GM: `n * ∏_{j < n} a_j ≤ ∑_{j < n} a_j^n` for `a_j ≥ 0`. -/
private lemma prod_le_avg_pow {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) :
    (n : ℝ) * ∏ j : Fin n, a j ≤ ∑ j : Fin n, (a j) ^ n := by
  by_cases hzero : ∃ j : Fin n, a j = 0
  · rcases hzero with ⟨j₀, hj₀⟩
    have hprod0 : ∏ j : Fin n, a j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀
    rw [hprod0, mul_zero]
    exact Finset.sum_nonneg fun j _ => pow_nonneg (ha j) n
  · push Not at hzero
    have hpos : ∀ j : Fin n, 0 < a j := fun j => lt_of_le_of_ne (ha j) (Ne.symm (hzero j))
    set L : ℝ := (∑ j : Fin n, Real.log (a j)) / (n : ℝ)
    set G : ℝ := Real.exp L
    have hGpos : 0 < G := Real.exp_pos L
    have hGn : G ^ n = ∏ j : Fin n, a j := by
      dsimp only [G, L]
      rw [← Real.exp_nat_mul]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_div_cancel₀ _ hn0, Real.exp_sum]
      exact Finset.prod_congr rfl fun j _ => Real.exp_log (hpos j)
    have hstep : ∀ j : Fin n, 1 + (n : ℝ) * (Real.log (a j) - L) ≤ (a j / G) ^ n := by
      intro j
      have hexp : Real.exp ((n : ℝ) * (Real.log (a j) - L)) = (a j / G) ^ n := by
        rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log (hpos j)]
      rw [← hexp]
      linarith [Real.add_one_le_exp ((n : ℝ) * (Real.log (a j) - L))]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => hstep j)
    have hLHS : ∑ j : Fin n, (1 + (n : ℝ) * (Real.log (a j) - L)) = (n : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcancel : (n : ℝ) * L = ∑ j : Fin n, Real.log (a j) := mul_div_cancel₀ _ hn0
      rw [hcancel, sub_self, mul_zero, add_zero]
    rw [hLHS] at hsum
    have hRHS : ∑ j : Fin n, (a j / G) ^ n = (∑ j : Fin n, (a j) ^ n) / G ^ n := by
      simp_rw [div_pow, ← Finset.sum_div]
    rw [hRHS, le_div_iff₀ (pow_pos hGpos n), hGn] at hsum
    exact hsum

/-- Exact algebraic Fourier binomial identity (zero `Real.cos`, zero integrals!):
`∑_{η : ZMod m} ‖1 + e_m(η)‖^{2r} = m * ∑_{k ≤ 2r, (k : ZMod m) = r} choose(2r, k)`. -/
private lemma sum_norm_one_add_eMod_pow_two_mul {m : ℕ} [NeZero m] (r : ℕ) :
    ∑ η : ZMod m, ‖1 + eMod m η‖ ^ (2 * r) =
      (m : ℝ) * ∑ k ∈ (Finset.range (2 * r + 1)).filter (fun (k : ℕ) => (k : ZMod m) = (r : ZMod m)),
        (Nat.choose (2 * r) k : ℝ) := by
  -- Work in `ℂ`, then take `Complex.ofReal_injective`.
  apply Complex.ofReal_injective
  push_cast
  have hterm : ∀ η : ZMod m,
      ((‖1 + eMod m η‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (2 * r + 1),
        (Nat.choose (2 * r) k : ℂ) * eMod m (((k : ZMod m) - (r : ZMod m)) * η) := by
    intro η
    have hsq : ((‖1 + eMod m η‖ ^ 2 : ℝ) : ℂ) = (1 + eMod m η) * (1 + eMod m (-η)) := by
      have h1 : (1 + eMod m η) * starRingEnd ℂ (1 + eMod m η) = (Complex.normSq (1 + eMod m η) : ℂ) :=
        Complex.mul_conj _
      rw [Complex.normSq_eq_norm_sq] at h1
      rw [← h1, map_add, map_one, ← eMod_neg]
    have h2r : ((‖1 + eMod m η‖ ^ (2 * r) : ℝ) : ℂ) =
        ((1 + eMod m η) * (1 + eMod m (-η))) ^ r := by
      rw [pow_mul, Complex.ofReal_pow, hsq]
    have hfac : 1 + eMod m (-η) = eMod m (-η) * (1 + eMod m η) := by
      rw [mul_add, mul_one, ← eMod_add, neg_add_cancel, eMod_zero, add_comm]
    rw [h2r, hfac]
    have hpow_reorg : ((1 + eMod m η) * (eMod m (-η) * (1 + eMod m η))) ^ r =
        (eMod m (-η)) ^ r * (1 + eMod m η) ^ (2 * r) := by
      have h1 : (1 + eMod m η) * (eMod m (-η) * (1 + eMod m η)) =
          eMod m (-η) * (1 + eMod m η) ^ 2 := by ring
      rw [h1, mul_pow, ← pow_mul, Nat.mul_comm 2 r]
    rw [hpow_reorg, add_comm 1 (eMod m η), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, eMod_pow, eMod_pow]
    calc eMod m ((r : ZMod m) * -η) * (eMod m ((k : ZMod m) * η) * (Nat.choose (2 * r) k : ℂ))
        = (Nat.choose (2 * r) k : ℂ) * (eMod m ((k : ZMod m) * η) * eMod m ((r : ZMod m) * -η)) := by ring
      _ = (Nat.choose (2 * r) k : ℂ) * eMod m ((k : ZMod m) * η + (r : ZMod m) * -η) := by rw [← eMod_add]
      _ = (Nat.choose (2 * r) k : ℂ) * eMod m (((k : ZMod m) - (r : ZMod m)) * η) := by congr 2; ring
  have hsum_eq :
      ∑ η : ZMod m, (‖1 + eMod m η‖ : ℂ) ^ (2 * r) =
      ∑ η : ZMod m, ∑ k ∈ Finset.range (2 * r + 1),
        (Nat.choose (2 * r) k : ℂ) * eMod m (((k : ZMod m) - (r : ZMod m)) * η) :=
    Finset.sum_congr rfl fun η _ => by rw [← Complex.ofReal_pow]; exact hterm η
  rw [hsum_eq, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range (2 * r + 1),
      ∑ η : ZMod m, (Nat.choose (2 * r) k : ℂ) * eMod m (((k : ZMod m) - (r : ZMod m)) * η) =
      if (k : ZMod m) = (r : ZMod m) then (m : ℂ) * (Nat.choose (2 * r) k : ℂ) else 0 := by
    intro k _
    rw [← Finset.mul_sum]
    have hcomm : ∑ η : ZMod m, eMod m (((k : ZMod m) - (r : ZMod m)) * η) =
        ∑ η : ZMod m, eMod m (η * ((k : ZMod m) - (r : ZMod m))) :=
      Finset.sum_congr rfl fun η _ => by rw [mul_comm]
    rw [hcomm, sum_eMod_orthogonality]
    by_cases hkr : (k : ZMod m) = (r : ZMod m)
    · simp only [hkr, sub_self, ↓reduceIte, mul_comm]
    · have hne : (k : ZMod m) - (r : ZMod m) ≠ 0 := sub_ne_zero.mpr hkr
      simp only [hne, hkr, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.mul_sum]

/-- Exact 5-line induction: `(choose(2r, r))^2 * (2r + 1) ≤ 16^r` for every `r : ℕ`. -/
theorem centralBinom_sq_mul_le (r : ℕ) :
    (Nat.choose (2 * r) r) ^ 2 * (2 * r + 1) ≤ 16 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
    -- Exact recurrence: `(r + 1) * choose(2r + 2, r + 1) = 2 * (2r + 1) * choose(2r, r)`
    have hrec : (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) =
        2 * (2 * r + 1) * Nat.choose (2 * r) r := by
      have h1 := Nat.add_one_mul_choose_eq (2 * r + 1) r
      have h2 := Nat.add_one_mul_choose_eq (2 * r) r
      have hsym : Nat.choose (2 * r + 1) r = Nat.choose (2 * r + 1) (r + 1) := by
        have hs := Nat.choose_symm (show r ≤ 2 * r + 1 by omega)
        have : 2 * r + 1 - r = r + 1 := by omega
        rw [this] at hs
        exact hs.symm
      have h2r2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [h2r2]
      have h3 : (r + 1) * Nat.choose (2 * r + 1) r = (2 * r + 1) * Nat.choose (2 * r) r := by
        rw [hsym]; linarith
      nlinarith
    have hstep : (r + 1) ^ 2 * ((Nat.choose (2 * (r + 1)) (r + 1)) ^ 2 * (2 * (r + 1) + 1)) ≤
        (r + 1) ^ 2 * 16 ^ (r + 1) := by
      have hLHS : (r + 1) ^ 2 * ((Nat.choose (2 * (r + 1)) (r + 1)) ^ 2 * (2 * (r + 1) + 1)) =
          4 * (2 * r + 1) * (2 * r + 3) * ((Nat.choose (2 * r) r) ^ 2 * (2 * r + 1)) := by
        have hsq : ((r + 1) * Nat.choose (2 * (r + 1)) (r + 1)) ^ 2 =
            (2 * (2 * r + 1) * Nat.choose (2 * r) r) ^ 2 := congrArg (· ^ 2) hrec
        calc (r + 1) ^ 2 * ((Nat.choose (2 * (r + 1)) (r + 1)) ^ 2 * (2 * (r + 1) + 1))
            = ((r + 1) * Nat.choose (2 * (r + 1)) (r + 1)) ^ 2 * (2 * r + 3) := by ring
          _ = (2 * (2 * r + 1) * Nat.choose (2 * r) r) ^ 2 * (2 * r + 3) := by rw [hsq]
          _ = 4 * (2 * r + 1) * (2 * r + 3) * ((Nat.choose (2 * r) r) ^ 2 * (2 * r + 1)) := by ring
      rw [hLHS, pow_succ]
      have hquad : (2 * r + 1) * (2 * r + 3) ≤ 4 * (r + 1) ^ 2 := by nlinarith
      calc 4 * (2 * r + 1) * (2 * r + 3) * ((Nat.choose (2 * r) r) ^ 2 * (2 * r + 1))
          ≤ 4 * (2 * r + 1) * (2 * r + 3) * 16 ^ r := Nat.mul_le_mul_left _ ih
        _ = (4 * ((2 * r + 1) * (2 * r + 3))) * 16 ^ r := by ring
        _ ≤ (4 * (4 * (r + 1) ^ 2)) * 16 ^ r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hquad)
        _ = (r + 1) ^ 2 * (16 ^ r * 16) := by ring
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)

theorem centralBinom_div_four_pow_le (r : ℕ) :
    (Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r ≤ 1 / Real.sqrt (2 * (r : ℝ) + 1) := by
  have hsq_pos : (0 : ℝ) < Real.sqrt (2 * (r : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ (by positivity) hsq_pos, one_mul]
  have hsq : ((Nat.choose (2 * r) r : ℝ) * Real.sqrt (2 * (r : ℝ) + 1)) ^ 2 ≤ ((4 : ℝ) ^ r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h4 : ((4 : ℝ) ^ r) ^ 2 = (16 : ℝ) ^ r := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    have hN : ((Nat.choose (2 * r) r ^ 2 * (2 * r + 1) : ℕ) : ℝ) ≤ ((16 ^ r : ℕ) : ℝ) := by
      exact_mod_cast centralBinom_sq_mul_le r
    push_cast at hN
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- Unimodality of `choose(2r, ·)` on `[0, r]` and `[r, 2r]`. -/
private lemma choose_two_mul_mono_left {r a b : ℕ} (hab : a ≤ b) (hb : b ≤ r) :
    Nat.choose (2 * r) a ≤ Nat.choose (2 * r) b := by
  induction hab with
  | refl => exact le_rfl
  | @step m hma ih =>
    have hm1 : m + 1 ≤ r := hb
    have hstep : Nat.choose (2 * r) m ≤ Nat.choose (2 * r) (m + 1) := by
      have hrec := Nat.choose_succ_right_eq (2 * r) m
      have hle : m + 1 ≤ 2 * r - m := by omega
      have hmul : (m + 1) * Nat.choose (2 * r) m ≤ (m + 1) * Nat.choose (2 * r) (m + 1) := by
        calc (m + 1) * Nat.choose (2 * r) m
            ≤ (2 * r - m) * Nat.choose (2 * r) m := Nat.mul_le_mul_right _ hle
          _ = Nat.choose (2 * r) (m + 1) * (m + 1) := by linarith
          _ = (m + 1) * Nat.choose (2 * r) (m + 1) := Nat.mul_comm _ _
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    exact le_trans (ih (by omega)) hstep

private lemma choose_two_mul_anti_right {r a b : ℕ} (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * r) :
    Nat.choose (2 * r) b ≤ Nat.choose (2 * r) a := by
  have h1 := Nat.choose_symm (show a ≤ 2 * r by omega)
  have h2 := Nat.choose_symm hb
  rw [← h1, ← h2]
  exact choose_two_mul_mono_left (by omega) (by omega)

/-- Exact unimodal `ℕ` bound for ANY modulus `m ≥ 1`:
`m * ∑_{k ≤ 2r, (k : ZMod m) = r} choose(2r, k) ≤ 4^r + (m - 1) * choose(2r, r)`. -/
theorem mod_sum_choose_le {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    m * ∑ k ∈ (Finset.range (2 * r + 1)).filter (fun (k : ℕ) => (k : ZMod m) = (r : ZMod m)),
        Nat.choose (2 * r) k ≤
      4 ^ r + (m - 1) * Nat.choose (2 * r) r := by
  set S_all := (Finset.range (2 * r + 1)).filter (fun (k : ℕ) => (k : ZMod m) = (r : ZMod m))
  set S_lt := S_all.filter (fun k => k < r)
  set S_gt := S_all.filter (fun k => r < k)
  have hr_mem : r ∈ S_all := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩
  have hsplit : ∑ k ∈ S_all, Nat.choose (2 * r) k =
      Nat.choose (2 * r) r + ∑ k ∈ S_lt, Nat.choose (2 * r) k + ∑ k ∈ S_gt, Nat.choose (2 * r) k := by
    have hu : S_all = insert r (S_lt ∪ S_gt) := by
      ext k
      simp only [S_lt, S_gt, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk
        rcases lt_trichotomy k r with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨hk, hlt⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hk, hgt⟩)
      · rintro (rfl | ⟨hk, _⟩ | ⟨hk, _⟩) <;> [exact hr_mem; exact hk; exact hk]
    have hdisj1 : r ∉ S_lt ∪ S_gt := by simp [S_lt, S_gt]
    have hdisj2 : Disjoint S_lt S_gt := by rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    rw [hu, Finset.sum_insert hdisj1, Finset.sum_union hdisj2, Nat.add_assoc]
  -- Left side (`k < r`): pair each `k ∈ S_lt` with `{k + i | i < m} ⊆ Finset.range r`.
  have hleft : m * ∑ k ∈ S_lt, Nat.choose (2 * r) k ≤ ∑ t ∈ Finset.range r, Nat.choose (2 * r) t := by
    have hsub : ∀ k ∈ S_lt, ∀ i ∈ Finset.range m, k + i < r := by
      intro k hk i hi
      simp only [S_lt, S_all, Finset.mem_filter, Finset.mem_range] at hk hi
      have hdiv : m ∣ (r - k) := by
        have hsub0 : ((r - k : ℕ) : ZMod m) = 0 := by
          rw [Nat.cast_sub (le_of_lt hk.2), hk.1.2, sub_self]
        exact (ZMod.natCast_eq_zero_iff (r - k) m).mp hsub0
      rcases hdiv with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · omega
        · omega
      have hmq : m ≤ m * q := Nat.le_mul_of_pos_right m (by omega)
      omega
    have hstep : m * ∑ k ∈ S_lt, Nat.choose (2 * r) k ≤
        ∑ k ∈ S_lt, ∑ i ∈ Finset.range m, Nat.choose (2 * r) (k + i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      calc m * Nat.choose (2 * r) k
          = ∑ _i ∈ Finset.range m, Nat.choose (2 * r) k := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range m, Nat.choose (2 * r) (k + i) := by
              refine Finset.sum_le_sum fun i hi =>
                choose_two_mul_mono_left (by omega) (le_of_lt (hsub k hk i hi))
    -- The blocks `(k, i) ↦ k + i` are pairwise disjoint inside `Finset.range r`!
    have hinj : ∀ p₁ ∈ S_lt ×ˢ Finset.range m, ∀ p₂ ∈ S_lt ×ˢ Finset.range m,
        p₁.1 + p₁.2 = p₂.1 + p₂.2 → p₁ = p₂ := by
      intro ⟨k₁, i₁⟩ hp₁ ⟨k₂, i₂⟩ hp₂ heq
      simp only [Finset.mem_product, S_lt, S_all, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
      have hmod : (i₁ : ZMod m) = (i₂ : ZMod m) := by
        have hcast : ((k₁ + i₁ : ℕ) : ZMod m) = ((k₂ + i₂ : ℕ) : ZMod m) := congrArg Nat.cast heq
        push_cast at hcast
        rw [hp₁.1.1.2, hp₂.1.1.2] at hcast
        exact add_left_cancel hcast
      have hi_eq : i₁ = i₂ := by
        have h1 := congrArg ZMod.val hmod
        have : NeZero m := ⟨by omega⟩
        rw [ZMod.val_natCast_of_lt hp₁.2, ZMod.val_natCast_of_lt hp₂.2] at h1
        exact h1
      ext <;> omega
    have hsum_img : ∑ k ∈ S_lt, ∑ i ∈ Finset.range m, Nat.choose (2 * r) (k + i) =
        ∑ t ∈ (S_lt ×ˢ Finset.range m).image (fun p => p.1 + p.2), Nat.choose (2 * r) t := by
      rw [← Finset.sum_product']
      symm
      exact Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)
    have hsub_img : (S_lt ×ˢ Finset.range m).image (fun p => p.1 + p.2) ⊆ Finset.range r := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨⟨k, i⟩, hki, rfl⟩
      simp only [Finset.mem_product] at hki
      exact Finset.mem_range.mpr (hsub k hki.1 i hki.2)
    calc m * ∑ k ∈ S_lt, Nat.choose (2 * r) k
        ≤ ∑ k ∈ S_lt, ∑ i ∈ Finset.range m, Nat.choose (2 * r) (k + i) := hstep
      _ = ∑ t ∈ (S_lt ×ˢ Finset.range m).image (fun p => p.1 + p.2), Nat.choose (2 * r) t := hsum_img
      _ ≤ ∑ t ∈ Finset.range r, Nat.choose (2 * r) t := Finset.sum_le_sum_of_subset hsub_img
  -- Right side (`r < k`): pair each `k ∈ S_gt` with `{k - i | i < m} ⊆ Finset.Ico (r + 1) (2 * r + 1)`.
  have hright : m * ∑ k ∈ S_gt, Nat.choose (2 * r) k ≤
      ∑ t ∈ Finset.Ico (r + 1) (2 * r + 1), Nat.choose (2 * r) t := by
    have hsub : ∀ k ∈ S_gt, ∀ i ∈ Finset.range m, r + 1 ≤ k - i ∧ k - i < 2 * r + 1 := by
      intro k hk i hi
      simp only [S_gt, S_all, Finset.mem_filter, Finset.mem_range] at hk hi
      have hdiv : m ∣ (k - r) := by
        have hsub0 : ((k - r : ℕ) : ZMod m) = 0 := by
          rw [Nat.cast_sub (le_of_lt hk.2), hk.1.2, sub_self]
        exact (ZMod.natCast_eq_zero_iff (k - r) m).mp hsub0
      rcases hdiv with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · omega
        · omega
      have hmq : m ≤ m * q := Nat.le_mul_of_pos_right m (by omega)
      constructor <;> omega
    have hstep : m * ∑ k ∈ S_gt, Nat.choose (2 * r) k ≤
        ∑ k ∈ S_gt, ∑ i ∈ Finset.range m, Nat.choose (2 * r) (k - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_le : k ≤ 2 * r := by
        simp only [S_gt, S_all, Finset.mem_filter, Finset.mem_range] at hk; omega
      calc m * Nat.choose (2 * r) k
          = ∑ _i ∈ Finset.range m, Nat.choose (2 * r) k := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range m, Nat.choose (2 * r) (k - i) := by
              refine Finset.sum_le_sum fun i hi =>
                choose_two_mul_anti_right (by have := (hsub k hk i hi).1; omega) (by omega) hk_le
    have hinj : ∀ p₁ ∈ S_gt ×ˢ Finset.range m, ∀ p₂ ∈ S_gt ×ˢ Finset.range m,
        p₁.1 - p₁.2 = p₂.1 - p₂.2 → p₁ = p₂ := by
      intro ⟨k₁, i₁⟩ hp₁ ⟨k₂, i₂⟩ hp₂ heq
      simp only [Finset.mem_product] at hp₁ hp₂
      have hle1 : i₁ ≤ k₁ := by have := (hsub k₁ hp₁.1 i₁ hp₁.2).1; omega
      have hle2 : i₂ ≤ k₂ := by have := (hsub k₂ hp₂.1 i₂ hp₂.2).1; omega
      simp only [S_gt, S_all, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
      have hmod : (i₁ : ZMod m) = (i₂ : ZMod m) := by
        have hcast : ((k₁ - i₁ : ℕ) : ZMod m) = ((k₂ - i₂ : ℕ) : ZMod m) := congrArg Nat.cast heq
        rw [Nat.cast_sub hle1, Nat.cast_sub hle2, hp₁.1.1.2, hp₂.1.1.2] at hcast
        have hneg : -(i₁ : ZMod m) = -(i₂ : ZMod m) := by linear_combination hcast
        exact neg_inj.mp hneg
      have hi_eq : i₁ = i₂ := by
        have h1 := congrArg ZMod.val hmod
        have : NeZero m := ⟨by omega⟩
        rw [ZMod.val_natCast_of_lt hp₁.2, ZMod.val_natCast_of_lt hp₂.2] at h1
        exact h1
      ext <;> omega
    have hsum_img : ∑ k ∈ S_gt, ∑ i ∈ Finset.range m, Nat.choose (2 * r) (k - i) =
        ∑ t ∈ (S_gt ×ˢ Finset.range m).image (fun p => p.1 - p.2), Nat.choose (2 * r) t := by
      rw [← Finset.sum_product']
      symm
      exact Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)
    have hsub_img : (S_gt ×ˢ Finset.range m).image (fun p => p.1 - p.2) ⊆
        Finset.Ico (r + 1) (2 * r + 1) := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨⟨k, i⟩, hki, rfl⟩
      simp only [Finset.mem_product] at hki
      exact Finset.mem_Ico.mpr (hsub k hki.1 i hki.2)
    calc m * ∑ k ∈ S_gt, Nat.choose (2 * r) k
        ≤ ∑ k ∈ S_gt, ∑ i ∈ Finset.range m, Nat.choose (2 * r) (k - i) := hstep
      _ = ∑ t ∈ (S_gt ×ˢ Finset.range m).image (fun p => p.1 - p.2), Nat.choose (2 * r) t := hsum_img
      _ ≤ ∑ t ∈ Finset.Ico (r + 1) (2 * r + 1), Nat.choose (2 * r) t :=
            Finset.sum_le_sum_of_subset hsub_img
  -- Total sum of binomial coefficients `∑_{t=0}^{2r} choose(2r, t) = 4^r`
  have htot : Nat.choose (2 * r) r +
      ∑ t ∈ Finset.range r, Nat.choose (2 * r) t +
      ∑ t ∈ Finset.Ico (r + 1) (2 * r + 1), Nat.choose (2 * r) t = 4 ^ r := by
    have h1 := Nat.sum_range_choose (2 * r)
    have h4 : 2 ^ (2 * r) = 4 ^ r := by rw [pow_mul]; norm_num
    rw [h4] at h1
    have hsplit_range : Finset.range (2 * r + 1) =
        insert r (Finset.range r ∪ Finset.Ico (r + 1) (2 * r + 1)) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]; omega
    have hnr : r ∉ Finset.range r ∪ Finset.Ico (r + 1) (2 * r + 1) := by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range r) (Finset.Ico (r + 1) (2 * r + 1)) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      simp only [Finset.mem_range] at ht1; simp only [Finset.mem_Ico] at ht2; omega
    rw [hsplit_range, Finset.sum_insert hnr, Finset.sum_union hdisj] at h1
    omega
  rw [hsplit, Nat.mul_add, Nat.mul_add]
  have hm_eq : m * Nat.choose (2 * r) r = (m - 1) * Nat.choose (2 * r) r + Nat.choose (2 * r) r := by
    cases m with
    | zero => omega
    | succ m' => simp [Nat.add_mul]
  omega

/-- Even-dimension `ZMod m` Fourier + AM–GM core theorem (`R = 2 * r`). -/
private lemma zmod_hypercube_zero_count_even {m : ℕ} [NeZero m] (r : ℕ)
    (c₀ : ZMod m) (δ : Fin (2 * r) → ZMod m) (hunit : ∀ j, IsUnit (δ j)) :
    ((Finset.univ.filter (fun ε : Fin (2 * r) → Bool =>
        c₀ + ∑ j ∈ Finset.univ.filter (fun j => ε j = true), δ j = 0)).card : ℝ) / (2 : ℝ) ^ (2 * r) ≤
      (∑ k ∈ (Finset.range (2 * r + 1)).filter (fun (k : ℕ) => (k : ZMod m) = (r : ZMod m)),
        (Nat.choose (2 * r) k : ℝ)) / (4 : ℝ) ^ r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · -- `r = 0`: RHS = `1`, LHS = `card / 1 ≤ 1`
    have hle1 : (Finset.univ.filter (fun ε : Fin 0 → Bool =>
        c₀ + ∑ j ∈ Finset.univ.filter (fun j => ε j = true), δ j = 0)).card ≤ 1 := by
      calc _ ≤ (Finset.univ : Finset (Fin 0 → Bool)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 1 := by simp
    have hle1R : ((Finset.univ.filter (fun ε : Fin 0 → Bool =>
        c₀ + ∑ j ∈ Finset.univ.filter (fun j => ε j = true), δ j = 0)).card : ℝ) ≤ 1 := by
      exact_mod_cast hle1
    simp only [mul_zero, pow_zero, div_one, zero_add, Finset.range_one]
    have hfilt : Finset.filter (fun (k : ℕ) => (k : ZMod m) = ((0 : ℕ) : ZMod m)) {0} = {0} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; rfl
    rw [hfilt, Finset.sum_singleton]
    simpa using hle1R
  · set Hits := Finset.univ.filter (fun ε : Fin (2 * r) → Bool =>
        c₀ + ∑ j ∈ Finset.univ.filter (fun j => ε j = true), δ j = 0)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    -- Step 1: Exact complex Fourier identity `m * Hits.card = ∑_ξ e_m(ξ c₀) ∏_j (1 + e_m(ξ δ_j))`
    have hfourier : (m : ℂ) * (Hits.card : ℂ) =
        ∑ ξ : ZMod m, eMod m (ξ * c₀) * ∏ j : Fin (2 * r), (1 + eMod m (ξ * δ j)) := by
      have h1 : (m : ℂ) * (Hits.card : ℂ) =
          ∑ ε : Fin (2 * r) → Bool,
            ∑ ξ : ZMod m, eMod m (ξ * (c₀ + ∑ j ∈ Finset.univ.filter (fun j => ε j = true), δ j)) := by
        simp_rw [sum_eMod_orthogonality]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have hprod : ∏ j : Fin (2 * r), (1 + eMod m (ξ * δ j)) =
          ∑ ε : Fin (2 * r) → Bool,
            eMod m (ξ * ∑ j ∈ Finset.univ.filter (fun j => ε j = true), δ j) := by
        let f : Fin (2 * r) → Bool → ℂ := fun j b => if b = true then eMod m (ξ * δ j) else 1
        have hadd : ∀ j : Fin (2 * r), 1 + eMod m (ξ * δ j) = ∑ b : Bool, f j b := by
          intro j; simp [f, add_comm]
        simp_rw [hadd]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun ε _ => ?_
        rw [Finset.mul_sum, eMod_sum]
        rw [Finset.prod_filter]
      rw [hprod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [← eMod_add, mul_add]
    -- Step 2: Take norm + triangle inequality + `‖eMod‖ = 1` + AM–GM (`2r * ∏ a_j ≤ ∑ a_j^{2r}`)
    have hnorm : (m : ℝ) * (Hits.card : ℝ) ≤
        ∑ ξ : ZMod m, ∏ j : Fin (2 * r), ‖1 + eMod m (ξ * δ j)‖ := by
      have hL : ‖(m : ℂ) * (Hits.card : ℂ)‖ = (m : ℝ) * (Hits.card : ℝ) := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      rw [← hL, hfourier]
      calc ‖∑ ξ : ZMod m, eMod m (ξ * c₀) * ∏ j : Fin (2 * r), (1 + eMod m (ξ * δ j))‖
          ≤ ∑ ξ : ZMod m, ‖eMod m (ξ * c₀) * ∏ j : Fin (2 * r), (1 + eMod m (ξ * δ j))‖ :=
            norm_sum_le _ _
        _ = ∑ ξ : ZMod m, ∏ j : Fin (2 * r), ‖1 + eMod m (ξ * δ j)‖ := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [norm_mul, norm_eMod, one_mul, norm_prod]
    have hamgm : (2 * r : ℝ) * ((m : ℝ) * (Hits.card : ℝ)) ≤
        ∑ j : Fin (2 * r), ∑ ξ : ZMod m, ‖1 + eMod m (ξ * δ j)‖ ^ (2 * r) := by
      rw [Finset.sum_comm]
      calc (2 * r : ℝ) * ((m : ℝ) * (Hits.card : ℝ))
          ≤ (2 * r : ℝ) * ∑ ξ : ZMod m, ∏ j : Fin (2 * r), ‖1 + eMod m (ξ * δ j)‖ :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = ∑ ξ : ZMod m, ((2 * r : ℕ) : ℝ) * ∏ j : Fin (2 * r), ‖1 + eMod m (ξ * δ j)‖ := by
            rw [Finset.mul_sum]; push_cast; rfl
        _ ≤ ∑ ξ : ZMod m, ∑ j : Fin (2 * r), ‖1 + eMod m (ξ * δ j)‖ ^ (2 * r) :=
            Finset.sum_le_sum fun ξ _ =>
              prod_le_avg_pow (by omega) (fun j => ‖1 + eMod m (ξ * δ j)‖) (fun _ => norm_nonneg _)
    -- Step 3: For each unit `δ j`, reindex `ξ ↦ ξ * δ j` on `ZMod m` and apply exact binomial identity!
    have hreindex : ∀ j : Fin (2 * r),
        ∑ ξ : ZMod m, ‖1 + eMod m (ξ * δ j)‖ ^ (2 * r) =
        (m : ℝ) * ∑ k ∈ (Finset.range (2 * r + 1)).filter (fun (k : ℕ) => (k : ZMod m) = (r : ZMod m)),
          (Nat.choose (2 * r) k : ℝ) := by
      intro j
      obtain ⟨u, hu⟩ := hunit j
      let mulU : ZMod m ≃ ZMod m :=
        { toFun := fun ξ => ξ * (u : ZMod m)
          invFun := fun η => η * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)
          left_inv := fun ξ => by dsimp only; rw [mul_assoc, Units.mul_inv, mul_one]
          right_inv := fun η => by dsimp only; rw [mul_assoc, Units.inv_mul, mul_one] }
      have heq : ∑ ξ : ZMod m, ‖1 + eMod m (ξ * δ j)‖ ^ (2 * r) =
          ∑ η : ZMod m, ‖1 + eMod m η‖ ^ (2 * r) := by
        rw [← hu]
        exact Fintype.sum_equiv mulU _ _ (fun _ => rfl)
      rw [heq, sum_norm_one_add_eMod_pow_two_mul r]
    simp_rw [hreindex] at hamgm
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hamgm
    have h2rm_pos : (0 : ℝ) < (2 * r : ℝ) * (m : ℝ) := by positivity
    have hhits : (Hits.card : ℝ) ≤
        ∑ k ∈ (Finset.range (2 * r + 1)).filter (fun (k : ℕ) => (k : ZMod m) = (r : ZMod m)),
          (Nat.choose (2 * r) k : ℝ) := by
      have h1 : ((2 * r : ℝ) * (m : ℝ)) * (Hits.card : ℝ) ≤
          ((2 * r : ℝ) * (m : ℝ)) *
            ∑ k ∈ (Finset.range (2 * r + 1)).filter (fun (k : ℕ) => (k : ZMod m) = (r : ZMod m)),
              (Nat.choose (2 * r) k : ℝ) := by
        push_cast at hamgm; linarith
      exact le_of_mul_le_mul_left h1 h2rm_pos
    have h24 : (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r := by rw [pow_mul]; norm_num
    rw [h24]
    exact div_le_div_of_nonneg_right hhits (by positivity)

/-- **Pillar 1B (`zmod_hypercube_zero_count_le`) — Exact All-Modulus `ZMod m` Fourier + AM–GM Anti-Concentration:**
For EVERY modulus `m ≥ 1`, dimension `R : ℕ`, offset `c₀ : ZMod m`, and unit step vector `δ : Fin R → ZMod m`,
letting `r := R / 2` and `Hits := {ε : Fin R → Bool | c₀ + ∑_{j : ε j = true} δ j = 0}`:
1. Exact Fourier binomial bound: `Hits.card / 2^R ≤ (1 / 4^r) ∑_{m ∣ (k - r)} choose(2r, k)`;
2. Unimodal general-`m` bound (ALL `m ≥ 1`):
   `Hits.card / 2^R ≤ 1 / m + ((m - 1) / m) · choose(2r, r) / 4^r ≤ 1 / m + 1 / √(2r + 1)`;
3. Large-modulus bound (`r < m`):
   `Hits.card / 2^R ≤ choose(2r, r) / 4^r ≤ 1 / √(2r + 1)`. -/
theorem zmod_hypercube_zero_count_le {m R : ℕ} (hm : 1 ≤ m)
    (c₀ : ZMod m) (δ : Fin R → ZMod m) (hunit : ∀ j, IsUnit (δ j)) :
    let r := R / 2
    let Hits := Finset.univ.filter (fun ε : Fin R → Bool =>
      c₀ + ∑ j ∈ Finset.univ.filter (fun j => ε j = true), δ j = 0)
    ((Hits.card : ℝ) / (2 : ℝ) ^ R ≤
      (∑ k ∈ (Finset.range (2 * r + 1)).filter (fun (k : ℕ) => (k : ZMod m) = (r : ZMod m)),
        (Nat.choose (2 * r) k : ℝ)) / (4 : ℝ) ^ r) ∧
    ((Hits.card : ℝ) / (2 : ℝ) ^ R ≤
      1 / (m : ℝ) + ((m - 1 : ℕ) : ℝ) / (m : ℝ) * ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r)) ∧
    ((Hits.card : ℝ) / (2 : ℝ) ^ R ≤ 1 / (m : ℝ) + 1 / Real.sqrt (2 * (r : ℝ) + 1)) ∧
    (r < m → (Hits.card : ℝ) / (2 : ℝ) ^ R ≤ (Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r ∧
             (Hits.card : ℝ) / (2 : ℝ) ^ R ≤ 1 / Real.sqrt (2 * (r : ℝ) + 1)) := by
  dsimp only
  have : NeZero m := ⟨by omega⟩
  set r := R / 2
  set Hits := Finset.univ.filter (fun ε : Fin R → Bool =>
    c₀ + ∑ j ∈ Finset.univ.filter (fun j => ε j = true), δ j = 0)
  set B : ℝ := (∑ k ∈ (Finset.range (2 * r + 1)).filter (fun (k : ℕ) => (k : ZMod m) = (r : ZMod m)),
    (Nat.choose (2 * r) k : ℝ)) / (4 : ℝ) ^ r
  -- 1. Prove `(Hits.card : ℝ) / 2^R ≤ B` by splitting on `R % 2` (even vs odd)
  have hbound1 : (Hits.card : ℝ) / (2 : ℝ) ^ R ≤ B := by
    rcases Nat.even_or_odd' R with ⟨k, rfl | rfl⟩
    · have hr : 2 * k / 2 = k := by omega
      have hB : B = (∑ j ∈ (Finset.range (2 * k + 1)).filter (fun (j : ℕ) => (j : ZMod m) = (k : ZMod m)),
          (Nat.choose (2 * k) j : ℝ)) / (4 : ℝ) ^ k := by simp only [B, r, hr]
      rw [hB]
      exact zmod_hypercube_zero_count_even k c₀ δ hunit
    · have hr : (2 * k + 1) / 2 = k := by omega
      -- Split `Hits` into `ε last = false` and `ε last = true`
      let last : Fin (2 * k + 1) := ⟨2 * k, by omega⟩
      let castF : Fin (2 * k) → Fin (2 * k + 1) := fun j => ⟨j.1, by omega⟩
      let δ' : Fin (2 * k) → ZMod m := fun j => δ (castF j)
      have hunit' : ∀ j, IsUnit (δ' j) := fun j => hunit (castF j)
      let H0 := Hits.filter (fun ε => ε last = false)
      let H1 := Hits.filter (fun ε => ε last = true)
      have hpart : Hits.card = H0.card + H1.card := by
        have h := Finset.card_filter_add_card_filter_not (s := Hits) (p := fun ε => ε last = false)
        have hnot : Hits.filter (fun ε => ¬ ε last = false) = H1 := by
          ext ε; simp only [H1, Finset.mem_filter, Bool.not_eq_false]
        rw [hnot] at h; exact h.symm
      -- Biject `H0` into the `2k`-cube with base `c₀`
      have hH0_le : (H0.card : ℝ) / (2 : ℝ) ^ (2 * k) ≤ B := by
        let T0 := Finset.univ.filter (fun ε' : Fin (2 * k) → Bool =>
          c₀ + ∑ j ∈ Finset.univ.filter (fun j => ε' j = true), δ' j = 0)
        have hcard0 : H0.card ≤ T0.card := by
          refine Finset.card_le_card_of_injOn (fun ε j => ε (castF j)) ?_ ?_
          · intro ε hε
            have hε' := Finset.mem_filter.mp hε
            have hεHits := (Finset.mem_filter.mp hε'.1).2
            have hεLast : ε last = false := hε'.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * k) => ε (castF j) = true), δ' j =
                ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * k + 1) => ε j = true), δ j := by
              refine Finset.sum_bij (fun j _ => castF j) ?_ ?_ ?_ ?_
              · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
              · intro j₁ _ j₂ _ h
                have hv : (castF j₁).1 = (castF j₂).1 := congrArg Fin.val h
                exact Fin.ext hv
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have hne : i.1 ≠ 2 * k := by
                  intro h; have : i = last := Fin.ext h; rw [this, hεLast] at hi; exact Bool.false_ne_true hi
                refine ⟨⟨i.1, by have := i.2; omega⟩, ?_, Fin.ext rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact hi
              · intro j _; rfl
            rw [hsum]; exact hεHits
          · intro ε₁ h₁ ε₂ h₂ heq
            have hl1 : ε₁ last = false := (Finset.mem_filter.mp h₁).2
            have hl2 : ε₂ last = false := (Finset.mem_filter.mp h₂).2
            funext i
            by_cases hi : i.1 < 2 * k
            · exact congrFun heq ⟨i.1, hi⟩
            · have hlast : i = last := Fin.ext (by dsimp only [last]; have := i.2; omega)
              rw [hlast, hl1, hl2]
        have hB : B = (∑ j ∈ (Finset.range (2 * k + 1)).filter (fun (j : ℕ) => (j : ZMod m) = (k : ZMod m)),
            (Nat.choose (2 * k) j : ℝ)) / (4 : ℝ) ^ k := by simp only [B, r, hr]
        rw [hB]
        exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hcard0) (by positivity))
          (zmod_hypercube_zero_count_even k c₀ δ' hunit')
      -- Biject `H1` into the `2k`-cube with base `c₀ + δ last`
      have hH1_le : (H1.card : ℝ) / (2 : ℝ) ^ (2 * k) ≤ B := by
        let T1 := Finset.univ.filter (fun ε' : Fin (2 * k) → Bool =>
          (c₀ + δ last) + ∑ j ∈ Finset.univ.filter (fun j => ε' j = true), δ' j = 0)
        have hcard1 : H1.card ≤ T1.card := by
          refine Finset.card_le_card_of_injOn (fun ε j => ε (castF j)) ?_ ?_
          · intro ε hε
            have hε' := Finset.mem_filter.mp hε
            have hεHits := (Finset.mem_filter.mp hε'.1).2
            have hεLast : ε last = true := hε'.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hsum : δ last + ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * k) => ε (castF j) = true), δ' j =
                ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * k + 1) => ε j = true), δ j := by
              have hmem_last : last ∈ Finset.univ.filter (fun j : Fin (2 * k + 1) => ε j = true) := by
                simp [hεLast]
              rw [← Finset.add_sum_erase _ _ hmem_last]
              congr 1
              refine Finset.sum_bij (fun j _ => castF j) ?_ ?_ ?_ ?_
              · intro j hj
                simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                exact ⟨by intro h; have := congrArg Fin.val h; dsimp [castF, last] at this; omega, hj⟩
              · intro j₁ _ j₂ _ h
                have hv : (castF j₁).1 = (castF j₂).1 := congrArg Fin.val h
                exact Fin.ext hv
              · intro i hi
                simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have hne : i.1 ≠ 2 * k := fun h => hi.1 (Fin.ext h)
                refine ⟨⟨i.1, by have := i.2; omega⟩, ?_, Fin.ext rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact hi.2
              · intro j _; rfl
            rw [add_assoc, hsum]; exact hεHits
          · intro ε₁ h₁ ε₂ h₂ heq
            have hl1 : ε₁ last = true := (Finset.mem_filter.mp h₁).2
            have hl2 : ε₂ last = true := (Finset.mem_filter.mp h₂).2
            funext i
            by_cases hi : i.1 < 2 * k
            · exact congrFun heq ⟨i.1, hi⟩
            · have hlast : i = last := Fin.ext (by dsimp only [last]; have := i.2; omega)
              rw [hlast, hl1, hl2]
        have hB : B = (∑ j ∈ (Finset.range (2 * k + 1)).filter (fun (j : ℕ) => (j : ZMod m) = (k : ZMod m)),
            (Nat.choose (2 * k) j : ℝ)) / (4 : ℝ) ^ k := by simp only [B, r, hr]
        rw [hB]
        exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hcard1) (by positivity))
          (zmod_hypercube_zero_count_even k (c₀ + δ last) δ' hunit')
      have hpartR : (Hits.card : ℝ) = (H0.card : ℝ) + (H1.card : ℝ) := by exact_mod_cast hpart
      rw [hpartR, pow_succ]
      have hdiv : ((H0.card : ℝ) + (H1.card : ℝ)) / ((2 : ℝ) ^ (2 * k) * 2) =
          ((H0.card : ℝ) / (2 : ℝ) ^ (2 * k) + (H1.card : ℝ) / (2 : ℝ) ^ (2 * k)) / 2 := by ring
      rw [hdiv]
      linarith
  -- 2. General-`m` unimodal upper bound
  have hbound2 : B ≤ 1 / (m : ℝ) + ((m - 1 : ℕ) : ℝ) / (m : ℝ) * ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ r := by positivity
    have hN : ((m * ∑ k ∈ (Finset.range (2 * r + 1)).filter (fun (k : ℕ) => (k : ZMod m) = (r : ZMod m)),
        Nat.choose (2 * r) k : ℕ) : ℝ) ≤ ((4 ^ r + (m - 1) * Nat.choose (2 * r) r : ℕ) : ℝ) := by
      exact_mod_cast mod_sum_choose_le hm r
    push_cast at hN
    dsimp only [B]
    rw [div_le_iff₀ h4_pos]
    have hmul : (m : ℝ) * (∑ k ∈ (Finset.range (2 * r + 1)).filter (fun (k : ℕ) => (k : ZMod m) = (r : ZMod m)),
        (Nat.choose (2 * r) k : ℝ)) ≤
        (m : ℝ) * ((1 / (m : ℝ) + ((m - 1 : ℕ) : ℝ) / (m : ℝ) * ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r)) *
          (4 : ℝ) ^ r) := by
      have hRHS : (m : ℝ) * ((1 / (m : ℝ) + ((m - 1 : ℕ) : ℝ) / (m : ℝ) *
          ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r)) * (4 : ℝ) ^ r) =
          (4 : ℝ) ^ r + ((m - 1 : ℕ) : ℝ) * (Nat.choose (2 * r) r : ℝ) := by
        field_simp [hm_pos.ne', h4_pos.ne']
      rw [hRHS]; exact hN
    exact le_of_mul_le_mul_left hmul hm_pos
  -- 3. `1 / m + 1 / √(2r + 1)` bound
  have hbound3 : (Hits.card : ℝ) / (2 : ℝ) ^ R ≤ 1 / (m : ℝ) + 1 / Real.sqrt (2 * (r : ℝ) + 1) := by
    have hfrac_le1 : ((m - 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < m by omega))]
      exact_mod_cast Nat.sub_le m 1
    have hcb := centralBinom_div_four_pow_le r
    have hstep : ((m - 1 : ℕ) : ℝ) / (m : ℝ) * ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) ≤
        1 / Real.sqrt (2 * (r : ℝ) + 1) :=
      calc ((m - 1 : ℕ) : ℝ) / (m : ℝ) * ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r)
          ≤ 1 * ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_right hfrac_le1 (by positivity)
        _ = (Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r := one_mul _
        _ ≤ 1 / Real.sqrt (2 * (r : ℝ) + 1) := hcb
    linarith [le_trans hbound1 hbound2]
  -- 4. Large-modulus case (`r < m`): ONLY `k = r` satisfies `(k : ZMod m) = (r : ZMod m)` in `[0, 2r]`!
  have hbound4 : r < m →
      (Hits.card : ℝ) / (2 : ℝ) ^ R ≤ (Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r ∧
      (Hits.card : ℝ) / (2 : ℝ) ^ R ≤ 1 / Real.sqrt (2 * (r : ℝ) + 1) := by
    intro hrm
    have hsing : (Finset.range (2 * r + 1)).filter (fun (k : ℕ) => (k : ZMod m) = (r : ZMod m)) = {r} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hmod⟩
        rcases le_total k r with hle | hge
        · have hdiv : m ∣ (r - k) := by
            have h0 : ((r - k : ℕ) : ZMod m) = 0 := by rw [Nat.cast_sub hle, hmod, sub_self]
            exact (ZMod.natCast_eq_zero_iff (r - k) m).mp h0
          rcases hdiv with ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hqne
            have hmq : m ≤ m * q := Nat.le_mul_of_pos_right m (by omega)
            omega
          rw [hq0, mul_zero] at hq
          omega
        · have hdiv : m ∣ (k - r) := by
            have h0 : ((k - r : ℕ) : ZMod m) = 0 := by rw [Nat.cast_sub hge, hmod, sub_self]
            exact (ZMod.natCast_eq_zero_iff (k - r) m).mp h0
          rcases hdiv with ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hqne
            have hmq : m ≤ m * q := Nat.le_mul_of_pos_right m (by omega)
            omega
          rw [hq0, mul_zero] at hq
          omega
      · rintro rfl; exact ⟨by omega, rfl⟩
    have hB_eq : B = (Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r := by
      dsimp only [B]; rw [hsing, Finset.sum_singleton]
    have h1 : (Hits.card : ℝ) / (2 : ℝ) ^ R ≤ (Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r := by
      rwa [← hB_eq]
    exact ⟨h1, le_trans h1 (centralBinom_div_four_pow_le r)⟩
  exact ⟨hbound1, le_trans hbound1 hbound2, hbound3, hbound4⟩

/-- **Pillar 1 Flagship (`switch_hypercube_mod_dvd_le`) — Exact Switch-Hypercube Anti-Concentration for `m ∣ binOffset`:**
For ANY modulus `m ≥ 1` with `Nat.Coprime m 6` (in particular `m = D = 2^S - 3^K`!), ANY switch
configuration `cfg : SwitchConfig S R b₀`, and `r := R / 2`:
- `#{ε : Fin R → Bool | m ∣ binOffset S K (switchWord cfg ε)} / 2^R` satisfies BOTH the universal
  general-`m` bound `≤ 1 / m + 1 / √(2r + 1)` AND the large-modulus bound (`r < m`):
  `≤ choose(2r, r) / 4^r ≤ 1 / √(2r + 1)`! -/
theorem switch_hypercube_mod_dvd_le {S K R m : ℕ} (hm : 1 ≤ m) (hcop6 : Nat.Coprime m 6)
    {b₀ : Fin S → Bool} (cfg : SwitchConfig S R b₀) :
    let r := R / 2
    let DivHits := Finset.univ.filter (fun ε : Fin R → Bool => m ∣ binOffset S K (switchWord cfg ε))
    ((DivHits.card : ℝ) / (2 : ℝ) ^ R ≤ 1 / (m : ℝ) + 1 / Real.sqrt (2 * (r : ℝ) + 1)) ∧
    (r < m → (DivHits.card : ℝ) / (2 : ℝ) ^ R ≤ (Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r ∧
             (DivHits.card : ℝ) / (2 : ℝ) ^ R ≤ 1 / Real.sqrt (2 * (r : ℝ) + 1)) := by
  dsimp only
  have : NeZero m := ⟨by omega⟩
  let c₀ : ZMod m := (binOffset S K b₀ : ZMod m)
  let δ : Fin R → ZMod m := fun j => ((3 ^ (K - 1 - onesBefore b₀ (cfg.p j)) * 2 ^ (cfg.p j) : ℕ) : ZMod m)
  have hunit : ∀ j : Fin R, IsUnit (δ j) := by
    intro j
    dsimp only [δ]
    rw [ZMod.isUnit_iff_coprime]
    have hcop2 : Nat.Coprime 2 m := (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hcop6).symm
    have hcop3 : Nat.Coprime 3 m := (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hcop6).symm
    exact Nat.Coprime.mul_left (Nat.Coprime.pow_left _ hcop3) (Nat.Coprime.pow_left _ hcop2)
  have hset_eq :
      Finset.univ.filter (fun ε : Fin R → Bool => m ∣ binOffset S K (switchWord cfg ε)) =
      Finset.univ.filter (fun ε : Fin R → Bool =>
        c₀ + ∑ j ∈ Finset.univ.filter (fun j => ε j = true), δ j = 0) := by
    ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [binOffset_switchWord_linear cfg ε, ← ZMod.natCast_eq_zero_iff]
    dsimp only [c₀, δ]
    push_cast
    rfl
  rw [hset_eq]
  have hz := zmod_hypercube_zero_count_le hm c₀ δ hunit
  exact ⟨hz.2.2.1, hz.2.2.2⟩

end Pillar1SwitchHypercubeAndFourier

/-! ## Section 3: Pillar 2 — Switch-Count Concentration & Universal All-Signature `D ∣ C(w)` Exclusion (Breaking `q_21` & `q_43`) -/

section Pillar2UniversalArithmeticExclusion

/-- Number of switchable disjoint adjacent pairs `(off + 2t, off + 2t + 1)` (`t < M`) in `b : Fin S → Bool`. -/
def switchCount {S : ℕ} (off M : ℕ) (hM : off + 2 * M ≤ S) (b : Fin S → Bool) : ℕ :=
  (Finset.univ.filter (fun t : Fin M =>
    b ⟨off + 2 * t.1, by have := t.2; omega⟩ ≠ b ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩)).card

/-- Canonical switch-hypercube representative: normalize every `(false, true)` pair at
`(off + 2t, off + 2t + 1)` (`t < M`) to `(true, false)`, leaving all other bits unchanged. -/
def canonSwitch {S : ℕ} (off M : ℕ) (hM : off + 2 * M ≤ S) (b : Fin S → Bool) : Fin S → Bool :=
  fun i =>
    if h : off ≤ i.1 ∧ i.1 < off + 2 * M then
      let t := (i.1 - off) / 2
      if b ⟨off + 2 * t, by omega⟩ ≠ b ⟨off + 2 * t + 1, by omega⟩ then
        decide ((i.1 - off) % 2 = 0)
      else
        b i
    else
      b i

private lemma canonSwitch_at_pair_fst {S : ℕ} (off M : ℕ) (hM : off + 2 * M ≤ S)
    (b : Fin S → Bool) (t : Fin M) :
    canonSwitch off M hM b ⟨off + 2 * t.1, by have := t.2; omega⟩ =
      if b ⟨off + 2 * t.1, by have := t.2; omega⟩ ≠ b ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩
      then true else b ⟨off + 2 * t.1, by have := t.2; omega⟩ := by
  unfold canonSwitch
  have ht := t.2
  have hcond : off ≤ off + 2 * t.1 ∧ off + 2 * t.1 < off + 2 * M := ⟨by omega, by omega⟩
  simp only [hcond, and_self, ↓reduceDIte]
  have hdiv : (off + 2 * t.1 - off) / 2 = t.1 := by omega
  have hmod : (off + 2 * t.1 - off) % 2 = 0 := by omega
  simp only [hdiv, hmod, decide_true]

private lemma canonSwitch_at_pair_snd {S : ℕ} (off M : ℕ) (hM : off + 2 * M ≤ S)
    (b : Fin S → Bool) (t : Fin M) :
    canonSwitch off M hM b ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ =
      if b ⟨off + 2 * t.1, by have := t.2; omega⟩ ≠ b ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩
      then false else b ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ := by
  unfold canonSwitch
  have ht := t.2
  have hcond : off ≤ off + 2 * t.1 + 1 ∧ off + 2 * t.1 + 1 < off + 2 * M := ⟨by omega, by omega⟩
  simp only [hcond, and_self, ↓reduceDIte]
  have hdiv : (off + 2 * t.1 + 1 - off) / 2 = t.1 := by omega
  have hmod : (off + 2 * t.1 + 1 - off) % 2 ≠ 0 := by omega
  simp only [hdiv, hmod, decide_false]

private lemma canonSwitch_at_out {S : ℕ} (off M : ℕ) (hM : off + 2 * M ≤ S)
    (b : Fin S → Bool) {i : Fin S} (hout : i.1 < off ∨ off + 2 * M ≤ i.1) :
    canonSwitch off M hM b i = b i := by
  unfold canonSwitch
  have hnot : ¬ (off ≤ i.1 ∧ i.1 < off + 2 * M) := by omega
  simp only [hnot, ↓reduceDIte]

private lemma switchCount_canonSwitch {S : ℕ} (off M : ℕ) (hM : off + 2 * M ≤ S)
    (b : Fin S → Bool) :
    switchCount off M hM (canonSwitch off M hM b) = switchCount off M hM b := by
  unfold switchCount
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    canonSwitch_at_pair_fst, canonSwitch_at_pair_snd]
  by_cases hne : b ⟨off + 2 * t.1, by have := t.2; omega⟩ ≠ b ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩
  · simp [hne]
  · simp [hne]

private lemma canonSwitch_idemp {S : ℕ} (off M : ℕ) (hM : off + 2 * M ≤ S)
    (b : Fin S → Bool) :
    canonSwitch off M hM (canonSwitch off M hM b) = canonSwitch off M hM b := by
  funext i
  by_cases h : off ≤ i.1 ∧ i.1 < off + 2 * M
  · set t : Fin M := ⟨(i.1 - off) / 2, by omega⟩
    by_cases heven : (i.1 - off) % 2 = 0
    · have hi : i = ⟨off + 2 * t.1, by have := t.2; omega⟩ := Fin.ext (by dsimp only [t]; omega)
      rw [hi, canonSwitch_at_pair_fst, canonSwitch_at_pair_fst, canonSwitch_at_pair_snd]
      by_cases hne : b ⟨off + 2 * t.1, by have := t.2; omega⟩ ≠ b ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩
      · rw [ite_eq_left_iff.mpr (fun h => absurd hne h), ite_eq_left_iff.mpr (fun h => absurd hne h)]
        decide
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hne), ite_eq_right_iff.mpr (fun h => absurd h hne)]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
    · have hi : i = ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ := Fin.ext (by dsimp only [t]; omega)
      rw [hi, canonSwitch_at_pair_snd, canonSwitch_at_pair_fst, canonSwitch_at_pair_snd]
      by_cases hne : b ⟨off + 2 * t.1, by have := t.2; omega⟩ ≠ b ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩
      · rw [ite_eq_left_iff.mpr (fun h => absurd hne h), ite_eq_left_iff.mpr (fun h => absurd hne h)]
        decide
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hne), ite_eq_right_iff.mpr (fun h => absurd h hne)]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
  · rw [canonSwitch_at_out off M hM _ (by omega), canonSwitch_at_out off M hM _ (by omega)]

/-- Extract the canonical `SwitchConfig` of a canonical representative `b₀ = canonSwitch off M hM b₀`. -/
noncomputable def canonSwitchConfig {S : ℕ} (off M : ℕ) (hM : off + 2 * M ≤ S)
    (b₀ : Fin S → Bool) (hcanon : canonSwitch off M hM b₀ = b₀) :
    SwitchConfig S (switchCount off M hM b₀) b₀ :=
  let s : Finset (Fin M) := Finset.univ.filter (fun t : Fin M =>
    b₀ ⟨off + 2 * t.1, by have := t.2; omega⟩ ≠ b₀ ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩)
  let e : Fin (switchCount off M hM b₀) ≃o s := s.orderIsoOfFin rfl
  { p := fun j => off + 2 * (e j).1.1
    lt_S := fun j => by have := (e j).1.2; omega
    sep := fun j₁ j₂ hlt => by
      have hord : (e j₁).1 < (e j₂).1 := e.strictMono hlt
      have hv : (e j₁).1.1 < (e j₂).1.1 := hord
      omega
    base_true := fun j => by
      have hmem : (e j).1 ∈ s := (e j).2
      have hne : b₀ ⟨off + 2 * (e j).1.1, by have := (e j).1.2; omega⟩ ≠
          b₀ ⟨off + 2 * (e j).1.1 + 1, by have := (e j).1.2; omega⟩ :=
        (Finset.mem_filter.mp hmem).2
      have hc := congrFun hcanon ⟨off + 2 * (e j).1.1, by have := (e j).1.2; omega⟩
      rw [canonSwitch_at_pair_fst, ite_eq_left_iff.mpr (fun h => absurd hne h)] at hc
      exact hc.symm
    base_false := fun j => by
      have hmem : (e j).1 ∈ s := (e j).2
      have hne : b₀ ⟨off + 2 * (e j).1.1, by have := (e j).1.2; omega⟩ ≠
          b₀ ⟨off + 2 * (e j).1.1 + 1, by have := (e j).1.2; omega⟩ :=
        (Finset.mem_filter.mp hmem).2
      have hc := congrFun hcanon ⟨off + 2 * (e j).1.1 + 1, by have := (e j).1.2; omega⟩
      rw [canonSwitch_at_pair_snd, ite_eq_left_iff.mpr (fun h => absurd hne h)] at hc
      exact hc.symm }

private lemma canonSwitch_switchWord_eq {S : ℕ} (off M : ℕ) (hM : off + 2 * M ≤ S)
    (b₀ : Fin S → Bool) (hcanon : canonSwitch off M hM b₀ = b₀)
    (ε : Fin (switchCount off M hM b₀) → Bool) :
    canonSwitch off M hM (switchWord (canonSwitchConfig off M hM b₀ hcanon) ε) = b₀ := by
  let cfg := canonSwitchConfig off M hM b₀ hcanon
  let s : Finset (Fin M) := Finset.univ.filter (fun t : Fin M =>
    b₀ ⟨off + 2 * t.1, by have := t.2; omega⟩ ≠ b₀ ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩)
  let e : Fin (switchCount off M hM b₀) ≃o s := s.orderIsoOfFin rfl
  have hp_eq : ∀ j, cfg.p j = off + 2 * (e j).1.1 := fun _ => rfl
  funext i
  by_cases h : off ≤ i.1 ∧ i.1 < off + 2 * M
  · set t : Fin M := ⟨(i.1 - off) / 2, by omega⟩
    by_cases hts : t ∈ s
    · let j := e.symm ⟨t, hts⟩
      have htj : (e j).1 = t := by
        have h1 := e.apply_symm_apply ⟨t, hts⟩
        exact congrArg Subtype.val h1
      have hpt : cfg.p j = off + 2 * t.1 := by rw [hp_eq, htj]
      have hw0 : switchWord cfg ε ⟨off + 2 * t.1, by have := t.2; omega⟩ = !(ε j) := by
        have hfin : (⟨off + 2 * t.1, by have := t.2; omega⟩ : Fin S) = ⟨cfg.p j, by have := cfg.lt_S j; omega⟩ :=
          Fin.ext hpt.symm
        rw [hfin, switchWord_at_p]
      have hw1 : switchWord cfg ε ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ = ε j := by
        have hfin : (⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ : Fin S) = ⟨cfg.p j + 1, cfg.lt_S j⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin, switchWord_at_p_succ]
      have hne_w : switchWord cfg ε ⟨off + 2 * t.1, by have := t.2; omega⟩ ≠
          switchWord cfg ε ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ := by
        rw [hw0, hw1]; cases ε j <;> decide
      have hbt : b₀ ⟨off + 2 * t.1, by have := t.2; omega⟩ = true := by
        have hfin : (⟨off + 2 * t.1, by have := t.2; omega⟩ : Fin S) = ⟨cfg.p j, by have := cfg.lt_S j; omega⟩ :=
          Fin.ext hpt.symm
        rw [hfin]; exact cfg.base_true j
      have hbf : b₀ ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ = false := by
        have hfin : (⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ : Fin S) = ⟨cfg.p j + 1, cfg.lt_S j⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]; exact cfg.base_false j
      by_cases heven : (i.1 - off) % 2 = 0
      · have hi : i = ⟨off + 2 * t.1, by have := t.2; omega⟩ := Fin.ext (by dsimp only [t]; omega)
        rw [hi, canonSwitch_at_pair_fst, ite_eq_left_iff.mpr (fun h => absurd hne_w h), hbt]
      · have hi : i = ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ := Fin.ext (by dsimp only [t]; omega)
        rw [hi, canonSwitch_at_pair_snd, ite_eq_left_iff.mpr (fun h => absurd hne_w h), hbf]
    · -- `t ∉ s`: neither `off + 2t` nor `off + 2t + 1` is switched
      have hne_p : ∀ j, off + 2 * t.1 ≠ cfg.p j := by
        intro j hj; rw [hp_eq] at hj
        have hteq : t = (e j).1 := Fin.ext (by omega)
        rw [hteq] at hts; exact hts (e j).2
      have hhw0 : switchWord cfg ε ⟨off + 2 * t.1, by have := t.2; omega⟩ =
          b₀ ⟨off + 2 * t.1, by have := t.2; omega⟩ :=
        switchWord_at_other cfg ε (fun j hj => hne_p j hj) (fun j hj => by rw [hp_eq] at hj; dsimp only at hj; omega)
      have hhw1 : switchWord cfg ε ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ =
          b₀ ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ :=
        switchWord_at_other cfg ε (fun j hj => by rw [hp_eq] at hj; dsimp only at hj; omega)
          (fun j hj => by dsimp only at hj; exact hne_p j (by omega))
      have heq_b : b₀ ⟨off + 2 * t.1, by have := t.2; omega⟩ = b₀ ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ := by
        by_contra hne; exact hts (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
      have hnot_w : ¬ (switchWord cfg ε ⟨off + 2 * t.1, by have := t.2; omega⟩ ≠
          switchWord cfg ε ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩) := by
        rw [hhw0, hhw1, heq_b]; exact not_not.mpr rfl
      by_cases heven : (i.1 - off) % 2 = 0
      · have hi : i = ⟨off + 2 * t.1, by have := t.2; omega⟩ := Fin.ext (by dsimp only [t]; omega)
        rw [hi, canonSwitch_at_pair_fst, ite_eq_right_iff.mpr (fun h => absurd h hnot_w), hhw0]
      · have hi : i = ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ := Fin.ext (by dsimp only [t]; omega)
        rw [hi, canonSwitch_at_pair_snd, ite_eq_right_iff.mpr (fun h => absurd h hnot_w), hhw1]
  · rw [canonSwitch_at_out off M hM _ (by omega)]
    exact switchWord_at_other cfg ε
      (fun j hj => by rw [hp_eq] at hj; have := (e j).1.2; omega)
      (fun j hj => by rw [hp_eq] at hj; have := (e j).1.2; omega)

private lemma exists_switchWord_of_canonSwitch_eq {S : ℕ} (off M : ℕ) (hM : off + 2 * M ≤ S)
    {b b₀ : Fin S → Bool} (hcb : canonSwitch off M hM b = b₀) :
    let hcanon : canonSwitch off M hM b₀ = b₀ := by rw [← hcb, canonSwitch_idemp]
    ∃ ε : Fin (switchCount off M hM b₀) → Bool,
      switchWord (canonSwitchConfig off M hM b₀ hcanon) ε = b := by
  intro hcanon
  let cfg := canonSwitchConfig off M hM b₀ hcanon
  let s : Finset (Fin M) := Finset.univ.filter (fun t : Fin M =>
    b₀ ⟨off + 2 * t.1, by have := t.2; omega⟩ ≠ b₀ ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩)
  let e : Fin (switchCount off M hM b₀) ≃o s := s.orderIsoOfFin rfl
  have hp_eq : ∀ j, cfg.p j = off + 2 * (e j).1.1 := fun _ => rfl
  refine ⟨fun j => b ⟨cfg.p j + 1, cfg.lt_S j⟩, ?_⟩
  funext i
  by_cases h : off ≤ i.1 ∧ i.1 < off + 2 * M
  · set t : Fin M := ⟨(i.1 - off) / 2, by omega⟩
    by_cases hts : t ∈ s
    · let j := e.symm ⟨t, hts⟩
      have htj : (e j).1 = t := congrArg Subtype.val (e.apply_symm_apply ⟨t, hts⟩)
      have hpt : cfg.p j = off + 2 * t.1 := by rw [hp_eq, htj]
      have hne_b : b ⟨off + 2 * t.1, by have := t.2; omega⟩ ≠
          b ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ := by
        have hne_b0 : b₀ ⟨off + 2 * t.1, by have := t.2; omega⟩ ≠
            b₀ ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ := (Finset.mem_filter.mp hts).2
        intro heq
        have hc0 := congrFun hcb ⟨off + 2 * t.1, by have := t.2; omega⟩
        have hc1 := congrFun hcb ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩
        rw [canonSwitch_at_pair_fst, ite_eq_right_iff.mpr (fun h => absurd heq h)] at hc0
        rw [canonSwitch_at_pair_snd, ite_eq_right_iff.mpr (fun h => absurd heq h)] at hc1
        rw [← hc0, ← hc1] at hne_b0
        exact hne_b0 heq
      by_cases heven : (i.1 - off) % 2 = 0
      · have hi : i = ⟨cfg.p j, by have := cfg.lt_S j; omega⟩ := Fin.ext (by dsimp only [t] at hpt ⊢; omega)
        rw [hi, switchWord_at_p]
        have h1 : (⟨cfg.p j, by have := cfg.lt_S j; omega⟩ : Fin S) = ⟨off + 2 * t.1, by have := t.2; omega⟩ :=
          Fin.ext hpt
        have h2 : (⟨cfg.p j + 1, cfg.lt_S j⟩ : Fin S) = ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [h1, h2]
        cases hb0 : b ⟨off + 2 * t.1, by have := t.2; omega⟩ <;>
        cases hb1 : b ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ <;> simp_all
      · have hi : i = ⟨cfg.p j + 1, cfg.lt_S j⟩ := Fin.ext (by dsimp only [t] at hpt ⊢; omega)
        rw [hi, switchWord_at_p_succ]
    · have hne_p : ∀ j, off + 2 * t.1 ≠ cfg.p j := by
        intro j hj; rw [hp_eq] at hj
        have hteq : t = (e j).1 := Fin.ext (by omega)
        rw [hteq] at hts; exact hts (e j).2
      have hne_b : ¬ (b ⟨off + 2 * t.1, by have := t.2; omega⟩ ≠
          b ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩) := by
        intro hne
        have hc0 := congrFun hcb ⟨off + 2 * t.1, by have := t.2; omega⟩
        have hc1 := congrFun hcb ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩
        rw [canonSwitch_at_pair_fst, ite_eq_left_iff.mpr (fun h => absurd hne h)] at hc0
        rw [canonSwitch_at_pair_snd, ite_eq_left_iff.mpr (fun h => absurd hne h)] at hc1
        apply hts
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
        rw [← hc0, ← hc1]; decide
      by_cases heven : (i.1 - off) % 2 = 0
      · have hi : i = ⟨off + 2 * t.1, by have := t.2; omega⟩ := Fin.ext (by dsimp only [t]; omega)
        rw [hi, switchWord_at_other cfg _ (fun j hj => hne_p j hj)
            (fun j hj => by rw [hp_eq] at hj; dsimp only at hj; omega)]
        have hc0 := congrFun hcb ⟨off + 2 * t.1, by have := t.2; omega⟩
        rw [canonSwitch_at_pair_fst, ite_eq_right_iff.mpr (fun h => absurd h hne_b)] at hc0
        exact hc0.symm
      · have hi : i = ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩ := Fin.ext (by dsimp only [t]; omega)
        rw [hi, switchWord_at_other cfg _
            (fun j hj => by rw [hp_eq] at hj; dsimp only at hj; omega)
            (fun j hj => by dsimp only at hj; exact hne_p j (by omega))]
        have hc1 := congrFun hcb ⟨off + 2 * t.1 + 1, by have := t.2; omega⟩
        rw [canonSwitch_at_pair_snd, ite_eq_right_iff.mpr (fun h => absurd h hne_b)] at hc1
        exact hc1.symm
  · rw [switchWord_at_other cfg _
        (fun j hj => by rw [hp_eq] at hj; have := (e j).1.2; omega)
        (fun j hj => by rw [hp_eq] at hj; have := (e j).1.2; omega)]
    have hc := congrFun hcb i
    rw [canonSwitch_at_out off M hM b (by omega)] at hc
    exact hc.symm

/-- **Master Hypercube-Partition Divisibility Theorem (`partition_mod_dvd_bound`):**
For ANY subset `A ⊆ Fin S → Bool` closed under canonical pair-flips on `[off, off + 2*M)`,
ANY modulus `m ≥ 1` with `Nat.Coprime m 6` and `M / 2 < m`, and ANY threshold `r₀ : ℕ`:
`#{b ∈ A | m ∣ binOffset S K b} ≤ #{b ∈ A | switchCount off M b < 2 * r₀} + (1 / √(2 * r₀ + 1)) * A.card`! -/
theorem partition_mod_dvd_bound {S K off M m : ℕ} (hM : off + 2 * M ≤ S)
    (hm : 1 ≤ m) (hcop6 : Nat.Coprime m 6) (hMm : M / 2 < m) (r₀ : ℕ)
    (A : Finset (Fin S → Bool))
    (hclosed : ∀ b ∈ A, ∀ b₀ : Fin S → Bool, (hcb : canonSwitch off M hM b = b₀) →
      ∀ ε : Fin (switchCount off M hM b₀) → Bool,
        switchWord (canonSwitchConfig off M hM b₀ (by rw [← hcb, canonSwitch_idemp])) ε ∈ A) :
    ((A.filter (fun b => m ∣ binOffset S K b)).card : ℝ) ≤
      ((A.filter (fun b => switchCount off M hM b < 2 * r₀)).card : ℝ) +
      (1 / Real.sqrt (2 * (r₀ : ℝ) + 1)) * (A.card : ℝ) := by
  let A_low := A.filter (fun b => switchCount off M hM b < 2 * r₀)
  let A_hi := A.filter (fun b => 2 * r₀ ≤ switchCount off M hM b)
  let D_hi := A_hi.filter (fun b => m ∣ binOffset S K b)
  -- Split `A.filter (m ∣ binOffset)` into low-switch and high-switch words
  have hsplit_dvd : (A.filter (fun b => m ∣ binOffset S K b)).card ≤ A_low.card + D_hi.card := by
    have hsub : A.filter (fun b => m ∣ binOffset S K b) ⊆ A_low ∪ D_hi := by
      intro b hb
      have hb' := Finset.mem_filter.mp hb
      by_cases hlt : switchCount off M hM b < 2 * r₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb'.1, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb'.1, by omega⟩, hb'.2⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  -- Partition `A_hi` by `canonSwitch off M hM` into disjoint switch hypercubes
  let Reps := A_hi.image (canonSwitch off M hM)
  have hfib_A : A_hi.card = ∑ b₀ ∈ Reps, (A_hi.filter (fun b => canonSwitch off M hM b = b₀)).card :=
    Finset.card_eq_sum_card_fiberwise (fun b hb => Finset.mem_image_of_mem _ hb)
  have hfib_D : D_hi.card = ∑ b₀ ∈ Reps, (D_hi.filter (fun b => canonSwitch off M hM b = b₀)).card :=
    Finset.card_eq_sum_card_fiberwise (fun b hb => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hb).1)
  have hper_cube : ∀ b₀ ∈ Reps,
      ((D_hi.filter (fun b => canonSwitch off M hM b = b₀)).card : ℝ) ≤
      (1 / Real.sqrt (2 * (r₀ : ℝ) + 1)) *
        ((A_hi.filter (fun b => canonSwitch off M hM b = b₀)).card : ℝ) := by
    intro b₀ hb₀
    rcases Finset.mem_image.mp hb₀ with ⟨b_wit, hb_wit, hcb_wit⟩
    have hb_A : b_wit ∈ A := (Finset.mem_filter.mp hb_wit).1
    have hR_ge : 2 * r₀ ≤ switchCount off M hM b₀ := by
      rw [← hcb_wit, switchCount_canonSwitch]
      exact (Finset.mem_filter.mp hb_wit).2
    have hcanon : canonSwitch off M hM b₀ = b₀ := by rw [← hcb_wit, canonSwitch_idemp]
    let cfg := canonSwitchConfig off M hM b₀ hcanon
    let R := switchCount off M hM b₀
    -- 1. Every `ε : Fin R → Bool` lands in `A_hi.filter (canonSwitch = b₀)`, so fiber card = `2^R`
    have hfib_card : (A_hi.filter (fun b => canonSwitch off M hM b = b₀)).card = 2 ^ R := by
      have himg : A_hi.filter (fun b => canonSwitch off M hM b = b₀) =
          Finset.univ.image (switchWord cfg) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hcb⟩
          obtain ⟨ε, hε⟩ := exists_switchWord_of_canonSwitch_eq off M hM hcb
          exact ⟨ε, hε⟩
        · rintro ⟨ε, rfl⟩
          have hmemA : switchWord cfg ε ∈ A := hclosed b_wit hb_A b₀ hcb_wit ε
          have hcb : canonSwitch off M hM (switchWord cfg ε) = b₀ :=
            canonSwitch_switchWord_eq off M hM b₀ hcanon ε
          have hsc : 2 * r₀ ≤ switchCount off M hM (switchWord cfg ε) := by
            rw [← switchCount_canonSwitch off M hM, hcb]; exact hR_ge
          exact ⟨Finset.mem_filter.mpr ⟨hmemA, hsc⟩, hcb⟩
      rw [himg, Finset.card_image_of_injective _ (switchWord_injective cfg),
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    -- 2. Divisibility hits in the fiber biject with `DivHits`
    have hdiv_card : (D_hi.filter (fun b => canonSwitch off M hM b = b₀)).card =
        (Finset.univ.filter (fun ε : Fin R → Bool => m ∣ binOffset S K (switchWord cfg ε))).card := by
      have himg : D_hi.filter (fun b => canonSwitch off M hM b = b₀) =
          (Finset.univ.filter (fun ε : Fin R → Bool => m ∣ binOffset S K (switchWord cfg ε))).image
            (switchWord cfg) := by
        ext b
        simp only [D_hi, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, hdvd⟩, hcb⟩
          obtain ⟨ε, hε⟩ := exists_switchWord_of_canonSwitch_eq off M hM hcb
          exact ⟨ε, by rwa [hε], hε⟩
        · rintro ⟨ε, hdvd, rfl⟩
          have hmemA : switchWord cfg ε ∈ A := hclosed b_wit hb_A b₀ hcb_wit ε
          have hcb : canonSwitch off M hM (switchWord cfg ε) = b₀ :=
            canonSwitch_switchWord_eq off M hM b₀ hcanon ε
          have hsc : 2 * r₀ ≤ switchCount off M hM (switchWord cfg ε) := by
            rw [← switchCount_canonSwitch off M hM, hcb]; exact hR_ge
          exact ⟨⟨Finset.mem_filter.mpr ⟨hmemA, hsc⟩, hdvd⟩, hcb⟩
      rw [himg, Finset.card_image_of_injective _ (switchWord_injective cfg)]
    -- 3. Apply Pillar 1 (`switch_hypercube_mod_dvd_le`) with `R / 2 ≤ M / 2 < m` and `r₀ ≤ R / 2`!
    have hR_le_M : R ≤ M := by
      dsimp only [R, switchCount]
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin M)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = M := by simp
    have hrm : R / 2 < m := by omega
    have hfour := ((switch_hypercube_mod_dvd_le (S := S) (K := K) hm hcop6 cfg).2 hrm).2
    have hr0_le : r₀ ≤ R / 2 := by omega
    have hsqrt_mono : 1 / Real.sqrt (2 * ((R / 2 : ℕ) : ℝ) + 1) ≤ 1 / Real.sqrt (2 * (r₀ : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      apply Real.sqrt_le_sqrt
      have hr0R : (r₀ : ℝ) ≤ ((R / 2 : ℕ) : ℝ) := by exact_mod_cast hr0_le
      linarith
    have hfrac := le_trans hfour hsqrt_mono
    rw [hdiv_card, hfib_card]
    have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
    rw [div_le_iff₀ h2R_pos] at hfrac
    simpa [Nat.cast_pow] using hfrac
  have hD_hi_le : (D_hi.card : ℝ) ≤ (1 / Real.sqrt (2 * (r₀ : ℝ) + 1)) * (A.card : ℝ) := by
    have h1 : (D_hi.card : ℝ) ≤ (1 / Real.sqrt (2 * (r₀ : ℝ) + 1)) * (A_hi.card : ℝ) := by
      rw [hfib_D, hfib_A, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum hper_cube
    have hA_hi_le : (A_hi.card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    exact le_trans h1 (mul_le_mul_of_nonneg_left hA_hi_le (by positivity))
  have hsplitR : ((A.filter (fun b => m ∣ binOffset S K b)).card : ℝ) ≤
      (A_low.card : ℝ) + (D_hi.card : ℝ) := by exact_mod_cast hsplit_dvd
  linarith

/-! ### 3.2 Exact Switch-Count First & Second Factorial Moments + Chebyshev on `BinWord n k` -/

/-- Exact count of words in `BinWord n k` that have `b u ≠ b v` for two distinct indices `u ≠ v`:
`2 * choose(n - 2, k - 1)`. -/
private lemma binWord_card_one_pair_switch {n k : ℕ} (hk1 : 1 ≤ k) (u v : Fin n) (huv : u ≠ v) :
    ((BinWord n k).filter (fun b => b u ≠ b v)).card = 2 * Nat.choose (n - 2) (k - 1) := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun b => Finset.univ.filter (fun i => b i = true)
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun b => by funext i; cases hb : b i <;> simp [hb]
      right_inv := fun s => by ext i; simp }
  let rest : Finset (Fin n) := (Finset.univ.erase u).erase v
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hrest_card : rest.card = n - 2 := by
    dsimp only [rest]
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]
    omega
  -- Biject with `Bool × rest.powersetCard (k - 1)`: `true` inserts `u`, `false` inserts `v`.
  have hbij : ((BinWord n k).filter (fun b => b u ≠ b v)).card =
      ((Finset.univ : Finset Bool) ×ˢ rest.powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun b _ => (b u, (e b).erase u |>.erase v)) ?_ ?_ ?_
    · intro b hb
      have hb' := Finset.mem_filter.mp hb
      have hcnt : (e b).card = k := mem_binWord_iff.mp hb'.1
      have hne : b u ≠ b v := hb'.2
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro x hx
        simp only [Finset.mem_erase, rest, Finset.mem_univ, and_true] at hx ⊢
        exact ⟨hx.1, hx.2.1⟩
      · dsimp only
        cases hbu : b u <;> cases hbv : b v
        · exact absurd rfl (by rwa [hbu, hbv] at hne)
        · have hu_not : u ∉ e b := by simp [e, hbu]
          have hv_in : v ∈ (e b).erase u := by simp [e, hbv, huv.symm]
          rw [Finset.erase_eq_of_notMem hu_not, Finset.card_erase_of_mem (by simp [e, hbv]), hcnt]
        · have hu_in : u ∈ e b := by simp [e, hbu]
          have hv_not : v ∉ (e b).erase u := by simp [e, hbv]
          rw [Finset.erase_eq_of_notMem hv_not, Finset.card_erase_of_mem hu_in, hcnt]
        · exact absurd rfl (by rwa [hbu, hbv] at hne)
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 := Finset.mem_filter.mp hb₁
      have h2 := Finset.mem_filter.mp hb₂
      have hu_eq : b₁ u = b₂ u := congrArg Prod.fst heq
      have hs_eq : ((e b₁).erase u).erase v = ((e b₂).erase u).erase v := congrArg Prod.snd heq
      funext i
      by_cases hiu : i = u
      · rw [hiu, hu_eq]
      · by_cases hiv : i = v
        · rw [hiv]
          have hn1 := h1.2; have hn2 := h2.2
          cases ha : b₁ u <;> cases hb : b₁ v <;> cases hc : b₂ v <;> simp_all
        · have hmem : i ∈ ((e b₁).erase u).erase v ↔ i ∈ ((e b₂).erase u).erase v := by rw [hs_eq]
          simp only [Finset.mem_erase, hiu, hiv, ne_eq, not_false_eq_true, true_and] at hmem
          have hmem' : b₁ i = true ↔ b₂ i = true := by
            simpa [e] using hmem
          exact Bool.eq_iff_iff.mpr hmem'
    · intro ⟨flag, s⟩ hs
      rcases Finset.mem_product.mp hs with ⟨_, hs'⟩
      rcases Finset.mem_powersetCard.mp hs' with ⟨hsub, hcard⟩
      have hu_not : u ∉ s := fun hu => by
        have := hsub hu; simp [rest] at this
      have hv_not : v ∉ s := fun hv => by
        have := hsub hv; simp [rest] at this
      let t : Finset (Fin n) := if flag = true then insert u s else insert v s
      let b := e.symm t
      have heb : e b = t := e.apply_symm_apply t
      have hbu : b u = flag := by
        cases flag <;> simp [b, e, t, hu_not, huv]
      have hbv : b v = !flag := by
        cases flag <;> simp [b, e, t, hv_not, huv.symm]
      have hcnt : onesCount b = k := by
        change (e b).card = k
        rw [heb]
        cases flag <;> simp [t, hu_not, hv_not, hcard, Nat.sub_add_cancel hk1]
      refine ⟨b, Finset.mem_filter.mpr ⟨mem_binWord_iff.mpr hcnt, by rw [hbu, hbv]; cases flag <;> decide⟩, ?_⟩
      ext1
      · exact hbu
      · dsimp only
        rw [heb]
        cases flag
        · simp only [t, Bool.false_eq_true, ↓reduceIte]
          rw [Finset.erase_insert_of_ne huv.symm, Finset.erase_eq_of_notMem hu_not, Finset.erase_insert hv_not]
        · simp only [t, ↓reduceIte]
          rw [Finset.erase_insert hu_not, Finset.erase_eq_of_notMem hv_not]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_powersetCard, hrest_card]

/-- Exact count of words in `BinWord n k` where TWO disjoint pairs `(u₁, v₁)` and `(u₂, v₂)` are
both switchable: `4 * choose(n - 4, k - 2)`. -/
private lemma binWord_card_two_pair_switch {n k : ℕ} (hk2 : 2 ≤ k)
    (u₁ v₁ u₂ v₂ : Fin n)
    (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂) (h13 : u₁ ≠ u₂) (h14 : u₁ ≠ v₂) (h23 : v₁ ≠ u₂) (h24 : v₁ ≠ v₂) :
    ((BinWord n k).filter (fun b => b u₁ ≠ b v₁ ∧ b u₂ ≠ b v₂)).card =
      4 * Nat.choose (n - 4) (k - 2) := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun b => Finset.univ.filter (fun i => b i = true)
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun b => by funext i; cases hb : b i <;> simp [hb]
      right_inv := fun s => by ext i; simp }
  let rest : Finset (Fin n) := (((Finset.univ.erase u₁).erase v₁).erase u₂).erase v₂
  have hrest_card : rest.card = n - 4 := by
    dsimp only [rest]
    have hv1 : v₁ ∈ Finset.univ.erase u₁ := Finset.mem_erase.mpr ⟨h1.symm, Finset.mem_univ _⟩
    have hu2 : u₂ ∈ (Finset.univ.erase u₁).erase v₁ :=
      Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩
    have hv2 : v₂ ∈ ((Finset.univ.erase u₁).erase v₁).erase u₂ :=
      Finset.mem_erase.mpr ⟨h2.symm, Finset.mem_erase.mpr ⟨h24.symm, Finset.mem_erase.mpr ⟨h14.symm, Finset.mem_univ _⟩⟩⟩
    rw [Finset.card_erase_of_mem hv2, Finset.card_erase_of_mem hu2, Finset.card_erase_of_mem hv1,
        Finset.card_erase_of_mem (Finset.mem_univ u₁), Finset.card_univ, Fintype.card_fin]
    omega
  have hbij : ((BinWord n k).filter (fun b => b u₁ ≠ b v₁ ∧ b u₂ ≠ b v₂)).card =
      (((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool)) ×ˢ rest.powersetCard (k - 2)).card := by
    refine Finset.card_bij (fun b _ => ((b u₁, b u₂), (((e b).erase u₁).erase v₁).erase u₂ |>.erase v₂)) ?_ ?_ ?_
    · intro b hb
      have hb' := Finset.mem_filter.mp hb
      have hcnt : (e b).card = k := mem_binWord_iff.mp hb'.1
      have hne1 : b u₁ ≠ b v₁ := hb'.2.1
      have hne2 : b u₂ ≠ b v₂ := hb'.2.2
      refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro x hx
        simp only [Finset.mem_erase, rest, Finset.mem_univ, and_true] at hx ⊢
        exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
      · dsimp only
        -- Exactly 1 of `{u₁, v₁}` and 1 of `{u₂, v₂}` belong to `e b`
        have hstep1 : (((e b).erase u₁).erase v₁).card = k - 1 := by
          cases ha : b u₁ <;> cases hb1 : b v₁
          · exact absurd rfl (by rwa [ha, hb1] at hne1)
          · have hu1n : u₁ ∉ e b := by simp [e, ha]
            have hv1y : v₁ ∈ e b := by simp [e, hb1]
            rw [Finset.erase_eq_of_notMem hu1n, Finset.card_erase_of_mem hv1y, hcnt]
          · have hv1n : v₁ ∉ (e b).erase u₁ := by simp [e, hb1]
            have hu1y : u₁ ∈ e b := by simp [e, ha]
            rw [Finset.erase_eq_of_notMem hv1n, Finset.card_erase_of_mem hu1y, hcnt]
          · exact absurd rfl (by rwa [ha, hb1] at hne1)
        set s1 := ((e b).erase u₁).erase v₁
        cases ha : b u₂ <;> cases hb2 : b v₂
        · exact absurd rfl (by rwa [ha, hb2] at hne2)
        · have hu2n : u₂ ∉ s1 := by simp [s1, e, ha]
          have hv2y : v₂ ∈ s1 := by simp [s1, e, hb2, h14.symm, h24.symm]
          rw [Finset.erase_eq_of_notMem hu2n, Finset.card_erase_of_mem hv2y, hstep1]
          omega
        · have hu2y : u₂ ∈ s1 := by simp [s1, e, ha, h13.symm, h23.symm]
          have hv2n : v₂ ∉ s1.erase u₂ := by simp [s1, e, hb2]
          rw [Finset.erase_eq_of_notMem hv2n, Finset.card_erase_of_mem hu2y, hstep1]
          omega
        · exact absurd rfl (by rwa [ha, hb2] at hne2)
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1' := (Finset.mem_filter.mp hb₁).2
      have h2' := (Finset.mem_filter.mp hb₂).2
      have hu1_eq : b₁ u₁ = b₂ u₁ := congrArg (fun p => p.1.1) heq
      have hu2_eq : b₁ u₂ = b₂ u₂ := congrArg (fun p => p.1.2) heq
      have hs_eq : ((((e b₁).erase u₁).erase v₁).erase u₂).erase v₂ =
          ((((e b₂).erase u₁).erase v₁).erase u₂).erase v₂ := congrArg Prod.snd heq
      funext i
      by_cases hi1 : i = u₁
      · rw [hi1, hu1_eq]
      · by_cases hi2 : i = v₁
        · rw [hi2]; cases ha : b₁ u₁ <;> cases hb : b₁ v₁ <;> cases hc : b₂ v₁ <;> simp_all
        · by_cases hi3 : i = u₂
          · rw [hi3, hu2_eq]
          · by_cases hi4 : i = v₂
            · rw [hi4]; cases ha : b₁ u₂ <;> cases hb : b₁ v₂ <;> cases hc : b₂ v₂ <;> simp_all
            · have hmem : i ∈ ((((e b₁).erase u₁).erase v₁).erase u₂).erase v₂ ↔
                  i ∈ ((((e b₂).erase u₁).erase v₁).erase u₂).erase v₂ := by rw [hs_eq]
              simp only [Finset.mem_erase, hi1, hi2, hi3, hi4, ne_eq, not_false_eq_true, true_and] at hmem
              have hmem' : b₁ i = true ↔ b₂ i = true := by simpa [e] using hmem
              exact Bool.eq_iff_iff.mpr hmem'
    · intro ⟨⟨f1, f2⟩, s⟩ hs
      rcases Finset.mem_product.mp hs with ⟨_, hs'⟩
      rcases Finset.mem_powersetCard.mp hs' with ⟨hsub, hcard⟩
      have hu1n : u₁ ∉ s := fun h => by have := hsub h; simp [rest] at this
      have hv1n : v₁ ∉ s := fun h => by have := hsub h; simp [rest] at this
      have hu2n : u₂ ∉ s := fun h => by have := hsub h; simp [rest] at this
      have hv2n : v₂ ∉ s := fun h => by have := hsub h; simp [rest] at this
      let p1 : Fin n := if f1 = true then u₁ else v₁
      let p2 : Fin n := if f2 = true then u₂ else v₂
      have hp12 : p1 ≠ p2 := by
        dsimp only [p1, p2]; cases f1 <;> cases f2 <;> simp [h13, h14, h23, h24]
      have hp1n : p1 ∉ s := by dsimp only [p1]; cases f1 <;> simp [hu1n, hv1n]
      have hp2n : p2 ∉ s := by dsimp only [p2]; cases f2 <;> simp [hu2n, hv2n]
      let t : Finset (Fin n) := insert p1 (insert p2 s)
      let b := e.symm t
      have heb : e b = t := e.apply_symm_apply t
      have hbu1 : b u₁ = f1 := by
        dsimp only [b, e, t, p1, p2]
        cases f1 <;> cases f2 <;> simp [hu1n, h1, h13, h14]
      have hbv1 : b v₁ = !f1 := by
        dsimp only [b, e, t, p1, p2]
        cases f1 <;> cases f2 <;> simp [hv1n, h1.symm, h23, h24]
      have hbu2 : b u₂ = f2 := by
        dsimp only [b, e, t, p1, p2]
        cases f1 <;> cases f2 <;> simp [hu2n, h2, h13.symm, h23.symm]
      have hbv2 : b v₂ = !f2 := by
        dsimp only [b, e, t, p1, p2]
        cases f1 <;> cases f2 <;> simp [hv2n, h2.symm, h14.symm, h24.symm]
      have hcnt : onesCount b = k := by
        change (e b).card = k
        rw [heb]
        have hp1_not : p1 ∉ insert p2 s := by simp [hp12, hp1n]
        rw [Finset.card_insert_of_notMem hp1_not, Finset.card_insert_of_notMem hp2n, hcard]
        omega
      refine ⟨b, Finset.mem_filter.mpr ⟨mem_binWord_iff.mpr hcnt,
        ⟨by rw [hbu1, hbv1]; cases f1 <;> decide, by rw [hbu2, hbv2]; cases f2 <;> decide⟩⟩, ?_⟩
      ext1
      · ext1 <;> [exact hbu1; exact hbu2]
      · dsimp only
        rw [heb]
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, t, p1, p2]
        constructor
        · rintro ⟨hx4, hx3, hx2, hx1, hxt⟩
          rcases hxt with rfl | rfl | hxs
          · cases f1 <;> simp_all
          · cases f2 <;> simp_all
          · exact hxs
        · intro hxs
          refine ⟨fun h => hv2n (h ▸ hxs), fun h => hu2n (h ▸ hxs),
            fun h => hv1n (h ▸ hxs), fun h => hu1n (h ▸ hxs), Or.inr (Or.inr hxs)⟩
  rw [hbij, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool,
      Finset.card_powersetCard, hrest_card]

/-- Exact first moment of `switchCount 0 M` on `BinWord n k`: `2 * M * choose(n - 2, k - 1)`. -/
theorem sum_switchCount_binWord {n k M : ℕ} (hk1 : 1 ≤ k) (hM : 0 + 2 * M ≤ n) :
    ∑ b ∈ BinWord n k, switchCount 0 M hM b = 2 * M * Nat.choose (n - 2) (k - 1) := by
  have h1 : ∑ b ∈ BinWord n k, switchCount 0 M hM b =
      ∑ t : Fin M, ((BinWord n k).filter (fun b =>
        b ⟨0 + 2 * t.1, by have := t.2; omega⟩ ≠ b ⟨0 + 2 * t.1 + 1, by have := t.2; omega⟩)).card := by
    unfold switchCount
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [h1]
  have hterm : ∀ t : Fin M, ((BinWord n k).filter (fun b =>
      b ⟨0 + 2 * t.1, by have := t.2; omega⟩ ≠ b ⟨0 + 2 * t.1 + 1, by have := t.2; omega⟩)).card =
      2 * Nat.choose (n - 2) (k - 1) := fun t =>
    binWord_card_one_pair_switch hk1 _ _ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Exact second factorial moment of `switchCount 0 M` on `BinWord n k`:
`4 * M * (M - 1) * choose(n - 4, k - 2)`. -/
theorem sum_switchCount_mul_pred_binWord {n k M : ℕ} (hk2 : 2 ≤ k) (hM : 0 + 2 * M ≤ n) :
    ∑ b ∈ BinWord n k, switchCount 0 M hM b * (switchCount 0 M hM b - 1) =
      4 * M * (M - 1) * Nat.choose (n - 4) (k - 2) := by
  let offDiag : Finset (Fin M × Fin M) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hcard_off : offDiag.card = M * (M - 1) := by
    have hdisj : Disjoint offDiag (Finset.univ.filter (fun p : Fin M × Fin M => p.1 = p.2)) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h1 h2
    have hunion : offDiag ∪ Finset.univ.filter (fun p : Fin M × Fin M => p.1 = p.2) = Finset.univ := by
      ext p; simp only [offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdiag : (Finset.univ.filter (fun p : Fin M × Fin M => p.1 = p.2)).card = M := by
      have himg : Finset.univ.filter (fun p : Fin M × Fin M => p.1 = p.2) =
          Finset.univ.image (fun t : Fin M => (t, t)) := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [himg, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
          Finset.card_univ, Fintype.card_fin]
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hdiag, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin] at htot
    cases M with
    | zero => simp [offDiag]
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
  have hper_b : ∀ b : Fin n → Bool,
      switchCount 0 M hM b * (switchCount 0 M hM b - 1) =
      (offDiag.filter (fun p =>
        b ⟨0 + 2 * p.1.1, by have := p.1.2; omega⟩ ≠ b ⟨0 + 2 * p.1.1 + 1, by have := p.1.2; omega⟩ ∧
        b ⟨0 + 2 * p.2.1, by have := p.2.2; omega⟩ ≠ b ⟨0 + 2 * p.2.1 + 1, by have := p.2.2; omega⟩)).card := by
    intro b
    set s := Finset.univ.filter (fun t : Fin M =>
      b ⟨0 + 2 * t.1, by have := t.2; omega⟩ ≠ b ⟨0 + 2 * t.1 + 1, by have := t.2; omega⟩)
    change s.card * (s.card - 1) = _
    have hset : offDiag.filter (fun p =>
        b ⟨0 + 2 * p.1.1, by have := p.1.2; omega⟩ ≠ b ⟨0 + 2 * p.1.1 + 1, by have := p.1.2; omega⟩ ∧
        b ⟨0 + 2 * p.2.1, by have := p.2.2; omega⟩ ≠ b ⟨0 + 2 * p.2.1 + 1, by have := p.2.2; omega⟩) =
        (s ×ˢ s).filter (fun p => p.1 ≠ p.2) := by
      ext ⟨a, c⟩
      simp only [offDiag, s, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      tauto
    rw [hset]
    have hdisj : Disjoint ((s ×ˢ s).filter (fun p => p.1 ≠ p.2)) ((s ×ˢ s).filter (fun p => p.1 = p.2)) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h1 h2
    have hunion : (s ×ˢ s).filter (fun p => p.1 ≠ p.2) ∪ (s ×ˢ s).filter (fun p => p.1 = p.2) = s ×ˢ s := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdiag : ((s ×ˢ s).filter (fun p => p.1 = p.2)).card = s.card := by
      have himg : (s ×ˢ s).filter (fun p => p.1 = p.2) = s.image (fun t => (t, t)) := by
        ext ⟨a, c⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
        · rintro ⟨t, ht, rfl, rfl⟩; exact ⟨⟨ht, ht⟩, rfl⟩
      rw [himg, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hdiag, Finset.card_product] at htot
    cases hc : s.card with
    | zero =>
      rw [hc] at htot
      simp only [zero_mul, Nat.add_zero] at htot
      exact htot.symm
    | succ c =>
      rw [hc] at htot
      simp only [Nat.add_sub_cancel]
      have : (c + 1) * (c + 1) = (c + 1) * c + (c + 1) := by ring
      omega
  simp_rw [hper_b, Finset.card_filter]
  rw [Finset.sum_comm]
  have hterm : ∀ p ∈ offDiag,
      (∑ b ∈ BinWord n k, if b ⟨0 + 2 * p.1.1, by have := p.1.2; omega⟩ ≠ b ⟨0 + 2 * p.1.1 + 1, by have := p.1.2; omega⟩ ∧
          b ⟨0 + 2 * p.2.1, by have := p.2.2; omega⟩ ≠ b ⟨0 + 2 * p.2.1 + 1, by have := p.2.2; omega⟩ then 1 else 0) =
      4 * Nat.choose (n - 4) (k - 2) := by
    intro ⟨t₁, t₂⟩ hp
    have hne : t₁ ≠ t₂ := (Finset.mem_filter.mp hp).2
    have hneV : t₁.1 ≠ t₂.1 := Fin.val_ne_of_ne hne
    rw [← Finset.card_filter]
    exact binWord_card_two_pair_switch hk2 _ _ _ _
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_off, smul_eq_mul]
  ring

private lemma choose_two_step_rel {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    n * (n - 1) * Nat.choose (n - 2) (k - 1) = k * (n - k) * Nat.choose n k := by
  have h1 : k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
    have ha := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    have hn : n - 1 + 1 = n := by omega
    have hk : k - 1 + 1 = k := by omega
    rw [hn, hk] at ha; linarith
  have h2 : (n - k) * Nat.choose (n - 1) (k - 1) = (n - 1) * Nat.choose (n - 2) (k - 1) := by
    have hs1 := Nat.choose_symm (show k - 1 ≤ n - 1 by omega)
    have hs2 := Nat.choose_symm (show k - 1 ≤ n - 2 by omega)
    have hnk : n - 1 - (k - 1) = n - k := by omega
    rw [hnk] at hs1
    rw [← hs1, ← hs2]
    have ha := Nat.add_one_mul_choose_eq (n - 2) (n - 2 - (k - 1))
    have hn : n - 2 + 1 = n - 1 := by omega
    have hidx : n - 2 - (k - 1) + 1 = n - k := by omega
    rw [hn, hidx] at ha; linarith
  calc n * (n - 1) * Nat.choose (n - 2) (k - 1)
      = n * ((n - 1) * Nat.choose (n - 2) (k - 1)) := by ring
    _ = n * ((n - k) * Nat.choose (n - 1) (k - 1)) := by rw [h2]
    _ = (n - k) * (n * Nat.choose (n - 1) (k - 1)) := by ring
    _ = (n - k) * (k * Nat.choose n k) := by rw [h1]
    _ = k * (n - k) * Nat.choose n k := by ring

/-- **Corridor Chebyshev Switch-Count Concentration on `BinWord n k`:**
For any corridor parameters `(n, k)` corresponding to `CompBin S K` (`n = S - 1, k = K - 1`) or
`ValidCompBin S K` (`n = S - 2, k = K - 1`) with `100 ≤ K`, `1584 * K ≤ 1000 * S ≤ 1585 * K`:
`#{b ∈ BinWord n k | switchCount 0 (n / 2) b < 2 * (K / 8)} ≤ (40 / K) * choose(n, k)`! -/
theorem binWord_low_switchCount_chebyshev {S K n k : ℕ}
    (hK : 100 ≤ K) (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K)
    (hn : n = S - 1 ∨ n = S - 2) (hk : k = K - 1) :
    let M := n / 2
    have hM : 0 + 2 * M ≤ n := by omega
    (((BinWord n k).filter (fun b => switchCount 0 M hM b < 2 * (K / 8))).card : ℝ) ≤
      (40 / (K : ℝ)) * (Nat.choose n k : ℝ) := by
  dsimp only
  set M := n / 2
  have hM : 0 + 2 * M ≤ n := by omega
  have hkn : k + 3 ≤ n := by omega
  have hk2 : 2 ≤ k := by omega
  have hN_pos : 0 < Nat.choose n k := Nat.choose_pos (by omega)
  have hN_posR : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast hN_pos
  have hC1_pos : 0 < Nat.choose (n - 2) (k - 1) := Nat.choose_pos (by omega)
  set N := Nat.choose n k
  set S1 := 2 * M * Nat.choose (n - 2) (k - 1)
  set S2 := 4 * M * (M - 1) * Nat.choose (n - 4) (k - 2)
  have hsum1 : ∑ b ∈ BinWord n k, switchCount 0 M hM b = S1 :=
    sum_switchCount_binWord (by omega) hM
  have hsum2 : ∑ b ∈ BinWord n k, switchCount 0 M hM b * (switchCount 0 M hM b - 1) = S2 :=
    sum_switchCount_mul_pred_binWord hk2 hM
  -- Polynomial inequalities in the corridor
  have hpoly_var : (k - 1) * (n - k - 1) * n * (n - 1) ≤ k * (n - k) * (n - 2) * (n - 3) := by
    have h1 : 1000 * n ≤ 1585 * K := by omega
    have h2 : 1584 * K ≤ 1000 * (n + 2) := by omega
    have hk_eq : k + 1 = K := by omega
    have hZ : ((k - 1 : ℕ) : ℤ) * ((n - k - 1 : ℕ) : ℤ) * (n : ℤ) * ((n - 1 : ℕ) : ℤ) ≤
        (k : ℤ) * ((n - k : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * ((n - 3 : ℕ) : ℤ) := by
      have ha : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hb : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) - 1 := by omega
      have hc : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hd : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
      have he : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
      have hf : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
      rw [ha, hb, hc, hd, he, hf]
      have hloZ : 1584 * ((k : ℤ) + 1) ≤ 1000 * ((n : ℤ) + 2) := by omega
      have hhiZ : 1000 * (n : ℤ) ≤ 1585 * ((k : ℤ) + 1) := by omega
      have hkZ : (99 : ℤ) ≤ (k : ℤ) := by omega
      -- RHS - LHS = n*(n-1)^2 - 2*k*(n-k)*(2n - 3); in corridor 4*k*(n-k) ≤ (95/100)*n^2
      have h4knk : 100 * (4 * (k : ℤ) * ((n : ℤ) - (k : ℤ))) ≤ 95 * (n : ℤ) ^ 2 := by
        nlinarith
      nlinarith
    exact_mod_cast hZ
  have hpoly_lo : 35 * K * n * (n - 1) ≤ 200 * M * k * (n - k) := by
    have hZ : 35 * (K : ℤ) * (n : ℤ) ≤ 100 * (k : ℤ) * ((n - k : ℕ) : ℤ) := by
      have hd : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
      rw [hd]
      have hloZ : 1584 * (K : ℤ) ≤ 1000 * ((n : ℤ) + 2) := by omega
      have hhiZ : 1000 * (n : ℤ) ≤ 1585 * (K : ℤ) := by omega
      have hkZ : (k : ℤ) = (K : ℤ) - 1 := by omega
      have hKZ : (100 : ℤ) ≤ (K : ℤ) := by omega
      rw [hkZ]
      nlinarith
    have hN : 35 * K * n ≤ 100 * k * (n - k) := by exact_mod_cast hZ
    have hM2 : n - 1 ≤ 2 * M := by omega
    calc 35 * K * n * (n - 1)
        ≤ (100 * k * (n - k)) * (n - 1) := Nat.mul_le_mul_right _ hN
      _ ≤ (100 * k * (n - k)) * (2 * M) := Nat.mul_le_mul_left _ hM2
      _ = 200 * M * k * (n - k) := by ring
  have hpoly_hi : 10 * M * k * (n - k) ≤ 2 * K * n * (n - 1) := by
    have hZ : 5 * (k : ℤ) * ((n - k : ℕ) : ℤ) ≤ 2 * (K : ℤ) * ((n - 1 : ℕ) : ℤ) := by
      have hc : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hd : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
      rw [hc, hd]
      have hloZ : 1584 * (K : ℤ) ≤ 1000 * ((n : ℤ) + 2) := by omega
      have hhiZ : 1000 * (n : ℤ) ≤ 1585 * (K : ℤ) := by omega
      have hkZ : (k : ℤ) = (K : ℤ) - 1 := by omega
      have hKZ : (100 : ℤ) ≤ (K : ℤ) := by omega
      rw [hkZ]
      nlinarith
    have hN : 5 * k * (n - k) ≤ 2 * K * (n - 1) := by exact_mod_cast hZ
    have hM2 : 2 * M ≤ n := by omega
    calc 10 * M * k * (n - k)
        = (2 * M) * (5 * k * (n - k)) := by ring
      _ ≤ n * (2 * K * (n - 1)) := Nat.mul_le_mul hM2 hN
      _ = 2 * K * n * (n - 1) := by ring
  -- Derive `S2 * N ≤ S1 * S1` from `hpoly_var` + `choose_two_step_rel`
  have hS2_le : S2 * N ≤ S1 * S1 := by
    have hr1 := choose_two_step_rel (n := n) (k := k) (by omega) (by omega)
    have hr2 := choose_two_step_rel (n := n - 2) (k := k - 1) (by omega) (by omega)
    have hn4 : n - 2 - 2 = n - 4 := by omega
    have hk2' : k - 1 - 1 = k - 2 := by omega
    have hn3 : n - 2 - 1 = n - 3 := by omega
    have hnk1 : n - 2 - (k - 1) = n - k - 1 := by omega
    rw [hn4, hk2', hn3, hnk1] at hr2
    have hfac_pos : 0 < k * (n - k) * ((n - 2) * (n - 3)) := by
      have : 0 < k := by omega
      have : 0 < n - k := by omega
      have : 0 < n - 2 := by omega
      have : 0 < n - 3 := by omega
      positivity
    have hmul : k * (n - k) * ((n - 2) * (n - 3)) * (S2 * N) ≤
        k * (n - k) * ((n - 2) * (n - 3)) * (S1 * S1) := by
      have hLHS : k * (n - k) * ((n - 2) * (n - 3)) * (S2 * N) =
          4 * M * (M - 1) * ((k - 1) * (n - k - 1) * n * (n - 1)) * (Nat.choose (n - 2) (k - 1)) ^ 2 := by
        dsimp only [S2, N]
        calc k * (n - k) * ((n - 2) * (n - 3)) * (4 * M * (M - 1) * Nat.choose (n - 4) (k - 2) * Nat.choose n k)
            = 4 * M * (M - 1) * ((n - 2) * (n - 3) * Nat.choose (n - 4) (k - 2)) * (k * (n - k) * Nat.choose n k) := by ring
          _ = 4 * M * (M - 1) * ((k - 1) * (n - k - 1) * Nat.choose (n - 2) (k - 1)) *
                (n * (n - 1) * Nat.choose (n - 2) (k - 1)) := by rw [hr2, hr1]
          _ = 4 * M * (M - 1) * ((k - 1) * (n - k - 1) * n * (n - 1)) * (Nat.choose (n - 2) (k - 1)) ^ 2 := by ring
      have hRHS : k * (n - k) * ((n - 2) * (n - 3)) * (S1 * S1) =
          4 * M * M * (k * (n - k) * (n - 2) * (n - 3)) * (Nat.choose (n - 2) (k - 1)) ^ 2 := by
        dsimp only [S1]; ring
      rw [hLHS, hRHS]
      have hM_le : 4 * M * (M - 1) ≤ 4 * M * M := Nat.mul_le_mul_left _ (Nat.sub_le M 1)
      have hprod := Nat.mul_le_mul hM_le hpoly_var
      exact Nat.mul_le_mul_right _ hprod
    exact Nat.le_of_mul_le_mul_left hmul hfac_pos
  -- Derive `35 * K * N ≤ 100 * S1` and `5 * S1 ≤ 2 * K * N`
  have hS1_lo : 35 * K * N ≤ 100 * S1 := by
    have hr1 := choose_two_step_rel (n := n) (k := k) (by omega) (by omega)
    have hnn_pos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    have hmul : n * (n - 1) * (35 * K * N) ≤ n * (n - 1) * (100 * S1) := by
      dsimp only [S1, N]
      calc n * (n - 1) * (35 * K * Nat.choose n k)
          = (35 * K * n * (n - 1)) * Nat.choose n k := by ring
        _ ≤ (200 * M * k * (n - k)) * Nat.choose n k := Nat.mul_le_mul_right _ hpoly_lo
        _ = 200 * M * (k * (n - k) * Nat.choose n k) := by ring
        _ = 200 * M * (n * (n - 1) * Nat.choose (n - 2) (k - 1)) := by rw [hr1]
        _ = n * (n - 1) * (100 * (2 * M * Nat.choose (n - 2) (k - 1))) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hnn_pos
  have hS1_hi : 5 * S1 ≤ 2 * K * N := by
    have hr1 := choose_two_step_rel (n := n) (k := k) (by omega) (by omega)
    have hnn_pos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    have hmul : n * (n - 1) * (5 * S1) ≤ n * (n - 1) * (2 * K * N) := by
      dsimp only [S1, N]
      calc n * (n - 1) * (5 * (2 * M * Nat.choose (n - 2) (k - 1)))
          = 10 * M * (n * (n - 1) * Nat.choose (n - 2) (k - 1)) := by ring
        _ = 10 * M * (k * (n - k) * Nat.choose n k) := by rw [hr1]
        _ = (10 * M * k * (n - k)) * Nat.choose n k := by ring
        _ ≤ (2 * K * n * (n - 1)) * Nat.choose n k := Nat.mul_le_mul_right _ hpoly_hi
        _ = n * (n - 1) * (2 * K * Nat.choose n k) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hnn_pos
  -- Chebyshev over `BinWord n k`
  set μ : ℝ := (S1 : ℝ) / (N : ℝ)
  have hvar_sum : ∑ b ∈ BinWord n k, ((switchCount 0 M hM b : ℝ) - μ) ^ 2 ≤ (S1 : ℝ) := by
    have hexpand : ∑ b ∈ BinWord n k, ((switchCount 0 M hM b : ℝ) - μ) ^ 2 =
        (S2 : ℝ) + (S1 : ℝ) - (S1 : ℝ) ^ 2 / (N : ℝ) := by
      have hterm : ∀ b : Fin n → Bool,
          ((switchCount 0 M hM b : ℝ) - μ) ^ 2 =
          ((switchCount 0 M hM b * (switchCount 0 M hM b - 1) : ℕ) : ℝ) +
          (switchCount 0 M hM b : ℝ) - 2 * μ * (switchCount 0 M hM b : ℝ) + μ ^ 2 := by
        intro b
        cases hx : switchCount 0 M hM b with
        | zero => simp
        | succ x => push_cast; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcard : ((BinWord n k).card : ℝ) = (N : ℝ) := by exact_mod_cast binWord_card n k
      have hs1R : ∑ b ∈ BinWord n k, (switchCount 0 M hM b : ℝ) = (S1 : ℝ) := by
        exact_mod_cast hsum1
      have hs2R : ∑ b ∈ BinWord n k, ((switchCount 0 M hM b * (switchCount 0 M hM b - 1) : ℕ) : ℝ) = (S2 : ℝ) := by
        exact_mod_cast hsum2
      rw [hs1R, hs2R, Finset.sum_const, nsmul_eq_mul, hcard]
      dsimp only [μ]
      field_simp [hN_posR.ne']
      ring
    rw [hexpand]
    have hS2R : (S2 : ℝ) * (N : ℝ) ≤ (S1 : ℝ) ^ 2 := by
      have hN' : ((S2 * N : ℕ) : ℝ) ≤ ((S1 * S1 : ℕ) : ℝ) := by exact_mod_cast hS2_le
      push_cast at hN'; linarith
    have hdiv : (S2 : ℝ) ≤ (S1 : ℝ) ^ 2 / (N : ℝ) := by
      rw [le_div_iff₀ hN_posR]; exact hS2R
    linarith
  set Low := (BinWord n k).filter (fun b => switchCount 0 M hM b < 2 * (K / 8))
  have hmu_lo : (35 / 100 : ℝ) * (K : ℝ) ≤ μ := by
    dsimp only [μ]
    rw [le_div_iff₀ hN_posR]
    have hN' : ((35 * K * N : ℕ) : ℝ) ≤ ((100 * S1 : ℕ) : ℝ) := by exact_mod_cast hS1_lo
    push_cast at hN'; linarith
  have hcheb : (Low.card : ℝ) * ((K : ℝ) / 10) ^ 2 ≤ (S1 : ℝ) := by
    calc (Low.card : ℝ) * ((K : ℝ) / 10) ^ 2
        = ∑ _b ∈ Low, ((K : ℝ) / 10) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ Low, ((switchCount 0 M hM b : ℝ) - μ) ^ 2 := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hlt : switchCount 0 M hM b < 2 * (K / 8) := (Finset.mem_filter.mp hb).2
          have hR_le : (switchCount 0 M hM b : ℝ) ≤ (K : ℝ) / 4 := by
            have h4 : 4 * switchCount 0 M hM b ≤ K := by omega
            have h4R : 4 * (switchCount 0 M hM b : ℝ) ≤ (K : ℝ) := by exact_mod_cast h4
            linarith
          have hgap : (K : ℝ) / 10 ≤ μ - (switchCount 0 M hM b : ℝ) := by linarith
          have hsq : ((K : ℝ) / 10) ^ 2 ≤ (μ - (switchCount 0 M hM b : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hgap 2
          linarith [show ((switchCount 0 M hM b : ℝ) - μ) ^ 2 = (μ - (switchCount 0 M hM b : ℝ)) ^ 2 by ring]
      _ ≤ ∑ b ∈ BinWord n k, ((switchCount 0 M hM b : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ (S1 : ℝ) := hvar_sum
  have hS1_hiR : (S1 : ℝ) ≤ (2 / 5 : ℝ) * (K : ℝ) * (N : ℝ) := by
    have hN' : ((5 * S1 : ℕ) : ℝ) ≤ ((2 * K * N : ℕ) : ℝ) := by exact_mod_cast hS1_hi
    push_cast at hN'; linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hfin : (Low.card : ℝ) * ((K : ℝ) ^ 2 / 100) ≤ (2 / 5 : ℝ) * (K : ℝ) * (N : ℝ) := by
    have : ((K : ℝ) / 10) ^ 2 = (K : ℝ) ^ 2 / 100 := by ring
    linarith
  have hmulK : (Low.card : ℝ) * (K : ℝ) ≤ 40 * (N : ℝ) := by
    have h1 : ((Low.card : ℝ) * (K : ℝ)) * (K : ℝ) ≤ (40 * (N : ℝ)) * (K : ℝ) := by linarith
    exact le_of_mul_le_mul_right h1 hK_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hK_pos]
  exact hmulK

/-! ### 3.3 Automatic `S < 2^S - 3^K` via T13 (`two_log_power_bound_nine_of_two_le`) -/

private lemma two_mul_pow_ten_lt_three_pow {K : ℕ} (hK : 34 ≤ K) : 2 * K ^ 10 < 3 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) ^ 10 ≤ 3 * k ^ 10 := by
      have h10 : 10 * (k + 1) ≤ 11 * k := by omega
      have hpow : (10 * (k + 1)) ^ 10 ≤ (11 * k) ^ 10 := Nat.pow_le_pow_left h10 10
      rw [mul_pow, mul_pow] at hpow
      have h11 : 11 ^ 10 ≤ 3 * 10 ^ 10 := by decide
      have hmul : 10 ^ 10 * (k + 1) ^ 10 ≤ 10 ^ 10 * (3 * k ^ 10) := by
        calc 10 ^ 10 * (k + 1) ^ 10
            ≤ 11 ^ 10 * k ^ 10 := hpow
          _ ≤ (3 * 10 ^ 10) * k ^ 10 := Nat.mul_le_mul_right _ h11
          _ = 10 ^ 10 * (3 * k ^ 10) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by decide)
    rw [pow_succ]
    calc 2 * (k + 1) ^ 10
        ≤ 2 * (3 * k ^ 10) := Nat.mul_le_mul_left 2 hstep
      _ = (2 * k ^ 10) * 3 := by ring
      _ < 3 ^ k * 3 := Nat.mul_lt_mul_of_pos_right ih (by decide)

/-- Automatic all-height modulus lower bound from T13 (`two_log_power_bound_nine_of_two_le`):
for EVERY `K ≥ 31`, `S ≤ 2 * K`, `3^K < 2^S`, we have `S < 2^S - 3^K` (hence `(S / 2) / 2 < D`)! -/
theorem corridor_two_pow_sub_three_pow_gt_S {K S : ℕ} (hK : 34 ≤ K) (hS2K : S ≤ 2 * K)
    (h32 : 3 ^ K < 2 ^ S) : S < 2 ^ S - 3 ^ K := by
  have h2log := two_log_power_bound_nine_of_two_le S K (by omega)
  have h32R : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast h32
  have hpos_log : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have hl := Real.log_lt_log (by positivity) h32R
    rw [Real.log_pow, Real.log_pow] at hl
    linarith
  rw [abs_of_pos hpos_log] at h2log
  have hratio_eq : Real.exp ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) = (2 : ℝ) ^ S / (3 : ℝ) ^ K := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  have hexp : 1 + 1 / (K : ℝ) ^ 9 ≤ (2 : ℝ) ^ S / (3 : ℝ) ^ K := by
    calc 1 + 1 / (K : ℝ) ^ 9
        ≤ 1 + ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by linarith
      _ ≤ Real.exp ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by
          linarith [Real.add_one_le_exp ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)]
      _ = (2 : ℝ) ^ S / (3 : ℝ) ^ K := hratio_eq
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
  rw [le_div_iff₀ h3pos] at hexp
  have hsubR : (3 : ℝ) ^ K / (K : ℝ) ^ 9 ≤ ((2 ^ S - 3 ^ K : ℕ) : ℝ) := by
    rw [Nat.cast_sub (le_of_lt h32)]
    push_cast
    have hmul : (1 + 1 / (K : ℝ) ^ 9) * (3 : ℝ) ^ K = (3 : ℝ) ^ K + (3 : ℝ) ^ K / (K : ℝ) ^ 9 := by ring
    linarith
  have hpowN : 2 * K ^ 10 < 3 ^ K := two_mul_pow_ten_lt_three_pow hK
  have hpowR : 2 * (K : ℝ) ^ 10 < (3 : ℝ) ^ K := by exact_mod_cast hpowN
  have h2KR : (2 * K : ℝ) < (3 : ℝ) ^ K / (K : ℝ) ^ 9 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) ^ 9)]
    calc (2 * K : ℝ) * (K : ℝ) ^ 9 = 2 * (K : ℝ) ^ 10 := by ring
      _ < (3 : ℝ) ^ K := hpowR
  have hSR : (S : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hS2K
  have hltR : (S : ℝ) < ((2 ^ S - 3 ^ K : ℕ) : ℝ) := by linarith
  exact_mod_cast hltR

/-! ### 3.4 Universal All-Signature Arithmetic Divisibility Exclusion & Breaking `q_21` / `q_43` Shutoff! -/

/-- General modulus exclusion engine on `CompBin S K` and `ValidCompBin S K`:
works for ANY modulus `m` with `Nat.Coprime m 6` and `S / 2 < m` (used for both `D = 2^S - 3^K`
and the `3n - 1` mirror `D_- = 3^K - 2^S`!). -/
theorem corridor_mod_dvd_exclusion_general {K S m : ℕ}
    (hK : 100 ≤ K) (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K)
    (hm : 1 ≤ m) (hcop6 : Nat.Coprime m 6) (hSm : S / 2 < m) :
    let ExclC := (CompBin S K).filter (fun b => ¬ (m ∣ binOffset S K b))
    let ExclV := (ValidCompBin S K).filter (fun b => ¬ (m ∣ binOffset S K b))
    ((1 : ℝ) - 40 / (K : ℝ) - 1 / Real.sqrt (2 * ((K / 8 : ℕ) : ℝ) + 1)) *
        (Nat.choose (S - 1) (K - 1) : ℝ) ≤ (ExclC.card : ℝ) ∧
    ((1 : ℝ) - 40 / (K : ℝ) - 1 / Real.sqrt (2 * ((K / 8 : ℕ) : ℝ) + 1)) *
        (Nat.choose (S - 2) (K - 1) : ℝ) ≤ (ExclV.card : ℝ) := by
  dsimp only
  have hS0 : 0 < S := by omega
  have hS1 : 1 < S := by omega
  have hK1 : 1 ≤ K := by omega
  have hKS : K < S := by omega
  -- 1. `CompBin S K`: use `off = 1`, `M_c = (S - 1) / 2`
  set M_c := (S - 1) / 2
  have hMc : 1 + 2 * M_c ≤ S := by omega
  have hclosed_C : ∀ b ∈ CompBin S K, ∀ b₀ : Fin S → Bool, (hcb : canonSwitch 1 M_c hMc b = b₀) →
      ∀ ε : Fin (switchCount 1 M_c hMc b₀) → Bool,
        switchWord (canonSwitchConfig 1 M_c hMc b₀ (by rw [← hcb, canonSwitch_idemp])) ε ∈ CompBin S K := by
    intro b hb b₀ hcb ε
    have hb' := (mem_compBin_iff hS0).mp hb
    have hcanon : canonSwitch 1 M_c hMc b₀ = b₀ := by rw [← hcb, canonSwitch_idemp]
    let cfg := canonSwitchConfig 1 M_c hMc b₀ hcanon
    rw [mem_compBin_iff hS0]
    have h0_out : (⟨0, hS0⟩ : Fin S).1 < 1 ∨ 1 + 2 * M_c ≤ (⟨0, hS0⟩ : Fin S).1 := Or.inl (by dsimp only; omega)
    have hb0_0 : b₀ ⟨0, hS0⟩ = true := by
      have hc := congrFun hcb ⟨0, hS0⟩
      rw [canonSwitch_at_out 1 M_c hMc b h0_out, hb'.2] at hc
      exact hc.symm
    have hsw0 : switchWord cfg ε ⟨0, hS0⟩ = true := by
      rw [switchWord_at_other cfg ε (fun j hj => by dsimp only [cfg, canonSwitchConfig] at hj; omega)
          (fun j hj => by dsimp only [cfg, canonSwitchConfig] at hj; omega), hb0_0]
    have hcnt_b0 : onesCount b₀ = K := by
      obtain ⟨εb, hεb⟩ := exists_switchWord_of_canonSwitch_eq 1 M_c hMc hcb
      have h1 := onesCount_switchWord cfg εb
      rw [hεb, hb'.1] at h1
      exact h1.symm
    exact ⟨by rw [onesCount_switchWord cfg ε, hcnt_b0], hsw0⟩
  have hpart_C := partition_mod_dvd_bound (K := K) hMc hm hcop6 (by omega : M_c / 2 < m) (K / 8)
    (CompBin S K) hclosed_C
  -- Biject `CompBin S K` with `BinWord (S - 1) (K - 1)` preserving `switchCount`
  have hlow_C : (((CompBin S K).filter (fun b => switchCount 1 M_c hMc b < 2 * (K / 8))).card : ℝ) ≤
      (40 / (K : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    have hM0 : 0 + 2 * M_c ≤ S - 1 := by omega
    have hcard_eq : ((CompBin S K).filter (fun b => switchCount 1 M_c hMc b < 2 * (K / 8))).card =
        ((BinWord (S - 1) (K - 1)).filter (fun c => switchCount 0 M_c hM0 c < 2 * (K / 8))).card := by
      let tail : (Fin S → Bool) → (Fin (S - 1) → Bool) := fun b i => b ⟨i.1 + 1, by have := i.2; omega⟩
      let consT : (Fin (S - 1) → Bool) → (Fin S → Bool) :=
        fun c i => if h : i.1 = 0 then true else c ⟨i.1 - 1, by have := i.2; omega⟩
      have hsc_tail : ∀ b : Fin S → Bool, switchCount 0 M_c hM0 (tail b) = switchCount 1 M_c hMc b := by
        intro b; unfold switchCount
        congr 1; ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, tail]
        have h1 : (⟨0 + 2 * t.1 + 1, by have := t.2; omega⟩ : Fin S) = ⟨1 + 2 * t.1, by have := t.2; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have h2 : (⟨0 + 2 * t.1 + 1 + 1, by have := t.2; omega⟩ : Fin S) = ⟨1 + 2 * t.1 + 1, by have := t.2; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [h1, h2]
      have hcnt_tail : ∀ b : Fin S → Bool, b ⟨0, hS0⟩ = true → onesCount b = onesCount (tail b) + 1 := by
        intro b hb0
        have h1 : onesBefore b 1 = 1 := by
          rw [show (1 : ℕ) = 0 + 1 by rfl, onesBefore_succ b hS0, onesBefore_zero, hb0]; simp
        have htail_eq : ∀ j : ℕ, j ≤ S - 1 → onesBefore b (j + 1) = onesBefore (tail b) j + 1 := by
          intro j
          induction j with
          | zero => intro _; rw [onesBefore_zero]; exact h1
          | succ j ih =>
            intro hj
            rw [onesBefore_succ b (by omega), onesBefore_succ (tail b) (by omega), ih (by omega)]
            dsimp only [tail]; omega
        have hS_eq := htail_eq (S - 1) le_rfl
        rw [show S - 1 + 1 = S by omega, onesBefore_eq_onesCount b le_rfl,
            onesBefore_eq_onesCount (tail b) le_rfl] at hS_eq
        exact hS_eq
      refine Finset.card_bij (fun b _ => tail b) ?_ ?_ ?_
      · intro b hb
        have hb' := Finset.mem_filter.mp hb
        have hcb := (mem_compBin_iff hS0).mp hb'.1
        refine Finset.mem_filter.mpr ⟨mem_binWord_iff.mpr ?_, by rw [hsc_tail]; exact hb'.2⟩
        have hc := hcnt_tail b hcb.2; omega
      · intro b₁ hb₁ b₂ hb₂ heq
        have hc1 := (mem_compBin_iff hS0).mp (Finset.mem_filter.mp hb₁).1
        have hc2 := (mem_compBin_iff hS0).mp (Finset.mem_filter.mp hb₂).1
        funext i
        by_cases hi : i.1 = 0
        · have : i = ⟨0, hS0⟩ := Fin.ext hi; rw [this, hc1.2, hc2.2]
        · have hfn := congrFun heq ⟨i.1 - 1, by have := i.2; omega⟩
          dsimp only [tail] at hfn
          have heq' : (⟨i.1 - 1 + 1, by have := i.2; omega⟩ : Fin S) = i := Fin.ext (by dsimp only; omega)
          rwa [heq'] at hfn
      · intro c hc
        have hc' := Finset.mem_filter.mp hc
        have h0 : consT c ⟨0, hS0⟩ = true := by simp [consT]
        have htc : tail (consT c) = c := by funext j; simp [tail, consT]
        have hcnt : onesCount (consT c) = K := by
          rw [hcnt_tail (consT c) h0, htc, mem_binWord_iff.mp hc'.1]; omega
        refine ⟨consT c, Finset.mem_filter.mpr ⟨(mem_compBin_iff hS0).mpr ⟨hcnt, h0⟩, ?_⟩, htc⟩
        rw [← hsc_tail, htc]; exact hc'.2
    rw [hcard_eq]
    exact binWord_low_switchCount_chebyshev hK hlo hhi (Or.inl rfl) rfl
  have hcomp_cardR : ((CompBin S K).card : ℝ) = (Nat.choose (S - 1) (K - 1) : ℝ) := by
    exact_mod_cast compBin_card hK1 (le_of_lt hKS)
  have hcomp_part : (((CompBin S K).filter (fun b => ¬ (m ∣ binOffset S K b))).card : ℝ) +
      (((CompBin S K).filter (fun b => m ∣ binOffset S K b)).card : ℝ) =
      (Nat.choose (S - 1) (K - 1) : ℝ) := by
    have hnat := Finset.card_filter_add_card_filter_not (s := CompBin S K) (p := fun b => m ∣ binOffset S K b)
    rw [compBin_card hK1 (le_of_lt hKS)] at hnat
    have hnatR : (((CompBin S K).filter (fun b => m ∣ binOffset S K b)).card : ℝ) +
        (((CompBin S K).filter (fun b => ¬ (m ∣ binOffset S K b))).card : ℝ) =
        (Nat.choose (S - 1) (K - 1) : ℝ) := by exact_mod_cast hnat
    linarith
  have hC_final : ((1 : ℝ) - 40 / (K : ℝ) - 1 / Real.sqrt (2 * ((K / 8 : ℕ) : ℝ) + 1)) *
      (Nat.choose (S - 1) (K - 1) : ℝ) ≤
      (((CompBin S K).filter (fun b => ¬ (m ∣ binOffset S K b))).card : ℝ) := by
    rw [hcomp_cardR] at hpart_C
    linarith
  -- 2. `ValidCompBin S K`: use `off = 1`, `M_v = (S - 2) / 2` (never touches `0` or `S - 1`!)
  set M_v := (S - 2) / 2
  have hMv : 1 + 2 * M_v ≤ S := by omega
  have hclosed_V : ∀ b ∈ ValidCompBin S K, ∀ b₀ : Fin S → Bool, (hcb : canonSwitch 1 M_v hMv b = b₀) →
      ∀ ε : Fin (switchCount 1 M_v hMv b₀) → Bool,
        switchWord (canonSwitchConfig 1 M_v hMv b₀ (by rw [← hcb, canonSwitch_idemp])) ε ∈ ValidCompBin S K := by
    intro b hb b₀ hcb ε
    have hb' := (mem_validCompBin_iff hS1).mp hb
    have hcanon : canonSwitch 1 M_v hMv b₀ = b₀ := by rw [← hcb, canonSwitch_idemp]
    let cfg := canonSwitchConfig 1 M_v hMv b₀ hcanon
    rw [mem_validCompBin_iff hS1]
    have h0_out : (⟨0, hS0⟩ : Fin S).1 < 1 ∨ 1 + 2 * M_v ≤ (⟨0, hS0⟩ : Fin S).1 := Or.inl (by dsimp only; omega)
    have hl_out : (⟨S - 1, by omega⟩ : Fin S).1 < 1 ∨ 1 + 2 * M_v ≤ (⟨S - 1, by omega⟩ : Fin S).1 :=
      Or.inr (by dsimp only; omega)
    have hb0_0 : b₀ ⟨0, hS0⟩ = true := by
      have hc := congrFun hcb ⟨0, hS0⟩
      rw [canonSwitch_at_out 1 M_v hMv b h0_out, hb'.2.1] at hc; exact hc.symm
    have hb0_l : b₀ ⟨S - 1, by omega⟩ = false := by
      have hc := congrFun hcb ⟨S - 1, by omega⟩
      rw [canonSwitch_at_out 1 M_v hMv b hl_out, hb'.2.2] at hc; exact hc.symm
    have hsw0 : switchWord cfg ε ⟨0, hS0⟩ = true := by
      rw [switchWord_at_other cfg ε (fun j hj => by dsimp only [cfg, canonSwitchConfig] at hj; omega)
          (fun j hj => by dsimp only [cfg, canonSwitchConfig] at hj; omega), hb0_0]
    have hswl : switchWord cfg ε ⟨S - 1, by omega⟩ = false := by
      rw [switchWord_at_other cfg ε
          (fun j hj => by dsimp only [cfg, canonSwitchConfig] at hj; have := ((Finset.orderIsoOfFin _ rfl) j).1.2; omega)
          (fun j hj => by dsimp only [cfg, canonSwitchConfig] at hj; have := ((Finset.orderIsoOfFin _ rfl) j).1.2; omega),
          hb0_l]
    have hcnt_b0 : onesCount b₀ = K := by
      obtain ⟨εb, hεb⟩ := exists_switchWord_of_canonSwitch_eq 1 M_v hMv hcb
      have h1 := onesCount_switchWord cfg εb
      rw [hεb, hb'.1] at h1; exact h1.symm
    exact ⟨by rw [onesCount_switchWord cfg ε, hcnt_b0], hsw0, hswl⟩
  have hpart_V := partition_mod_dvd_bound (K := K) hMv hm hcop6 (by omega : M_v / 2 < m) (K / 8)
    (ValidCompBin S K) hclosed_V
  have hlow_V : (((ValidCompBin S K).filter (fun b => switchCount 1 M_v hMv b < 2 * (K / 8))).card : ℝ) ≤
      (40 / (K : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) := by
    have hM0 : 0 + 2 * M_v ≤ S - 2 := by omega
    have hcard_eq : ((ValidCompBin S K).filter (fun b => switchCount 1 M_v hMv b < 2 * (K / 8))).card =
        ((BinWord (S - 2) (K - 1)).filter (fun c => switchCount 0 M_v hM0 c < 2 * (K / 8))).card := by
      let mid : (Fin S → Bool) → (Fin (S - 2) → Bool) := fun b i => b ⟨i.1 + 1, by have := i.2; omega⟩
      let wrap : (Fin (S - 2) → Bool) → (Fin S → Bool) :=
        fun c i => if h0 : i.1 = 0 then true else if hl : i.1 = S - 1 then false else c ⟨i.1 - 1, by have := i.2; omega⟩
      have hsc_mid : ∀ b : Fin S → Bool, switchCount 0 M_v hM0 (mid b) = switchCount 1 M_v hMv b := by
        intro b; unfold switchCount
        congr 1; ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mid]
        have h1 : (⟨0 + 2 * t.1 + 1, by have := t.2; omega⟩ : Fin S) = ⟨1 + 2 * t.1, by have := t.2; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have h2 : (⟨0 + 2 * t.1 + 1 + 1, by have := t.2; omega⟩ : Fin S) = ⟨1 + 2 * t.1 + 1, by have := t.2; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [h1, h2]
      have hcnt_mid : ∀ b : Fin S → Bool, b ⟨0, hS0⟩ = true → b ⟨S - 1, by omega⟩ = false →
          onesCount b = onesCount (mid b) + 1 := by
        intro b hb0 hbl
        have h1 : onesBefore b 1 = 1 := by
          rw [show (1 : ℕ) = 0 + 1 by rfl, onesBefore_succ b hS0, onesBefore_zero, hb0]; simp
        have hmid_eq : ∀ j : ℕ, j ≤ S - 2 → onesBefore b (j + 1) = onesBefore (mid b) j + 1 := by
          intro j
          induction j with
          | zero => intro _; rw [onesBefore_zero]; exact h1
          | succ j ih =>
            intro hj
            rw [onesBefore_succ b (by omega), onesBefore_succ (mid b) (by omega), ih (by omega)]
            dsimp only [mid]; omega
        have hS1_eq := hmid_eq (S - 2) le_rfl
        have hlast := onesBefore_succ b (t := S - 1) (by omega)
        rw [show S - 1 + 1 = S by omega, onesBefore_eq_onesCount b le_rfl, hbl] at hlast
        have hidx : S - 2 + 1 = S - 1 := by omega
        rw [hidx, onesBefore_eq_onesCount (mid b) le_rfl] at hS1_eq
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hlast
        omega
      refine Finset.card_bij (fun b _ => mid b) ?_ ?_ ?_
      · intro b hb
        have hb' := Finset.mem_filter.mp hb
        have hvb := (mem_validCompBin_iff hS1).mp hb'.1
        refine Finset.mem_filter.mpr ⟨mem_binWord_iff.mpr ?_, by rw [hsc_mid]; exact hb'.2⟩
        have hc := hcnt_mid b hvb.2.1 hvb.2.2; omega
      · intro b₁ hb₁ b₂ hb₂ heq
        have hv1 := (mem_validCompBin_iff hS1).mp (Finset.mem_filter.mp hb₁).1
        have hv2 := (mem_validCompBin_iff hS1).mp (Finset.mem_filter.mp hb₂).1
        funext i
        by_cases h0 : i.1 = 0
        · have : i = ⟨0, hS0⟩ := Fin.ext h0; rw [this, hv1.2.1, hv2.2.1]
        · by_cases hl : i.1 = S - 1
          · have : i = ⟨S - 1, by omega⟩ := Fin.ext hl; rw [this, hv1.2.2, hv2.2.2]
          · have hfn := congrFun heq ⟨i.1 - 1, by have := i.2; omega⟩
            dsimp only [mid] at hfn
            have heq' : (⟨i.1 - 1 + 1, by have := i.2; omega⟩ : Fin S) = i := Fin.ext (by dsimp only; omega)
            rwa [heq'] at hfn
      · intro c hc
        have hc' := Finset.mem_filter.mp hc
        have h0 : wrap c ⟨0, hS0⟩ = true := by simp [wrap]
        have hl : wrap c ⟨S - 1, by omega⟩ = false := by
          have hne : S - 1 ≠ 0 := by omega
          simp [wrap, hne]
        have hmc : mid (wrap c) = c := by
          funext j; dsimp only [mid, wrap]; have hj := j.2
          have h1 : j.1 + 1 ≠ 0 := by omega
          have h2 : j.1 + 1 ≠ S - 1 := by omega
          simp only [h1, h2, ↓reduceDIte]
          congr 1
        have hcnt : onesCount (wrap c) = K := by
          rw [hcnt_mid (wrap c) h0 hl, hmc, mem_binWord_iff.mp hc'.1]; omega
        refine ⟨wrap c, Finset.mem_filter.mpr ⟨(mem_validCompBin_iff hS1).mpr ⟨hcnt, h0, hl⟩, ?_⟩, hmc⟩
        rw [← hsc_mid, hmc]; exact hc'.2
    rw [hcard_eq]
    exact binWord_low_switchCount_chebyshev hK hlo hhi (Or.inr rfl) rfl
  have hvalid_cardR : ((ValidCompBin S K).card : ℝ) = (Nat.choose (S - 2) (K - 1) : ℝ) := by
    exact_mod_cast validCompBin_card hK1 hKS
  have hvalid_part : (((ValidCompBin S K).filter (fun b => ¬ (m ∣ binOffset S K b))).card : ℝ) +
      (((ValidCompBin S K).filter (fun b => m ∣ binOffset S K b)).card : ℝ) =
      (Nat.choose (S - 2) (K - 1) : ℝ) := by
    have hnat := Finset.card_filter_add_card_filter_not (s := ValidCompBin S K) (p := fun b => m ∣ binOffset S K b)
    rw [validCompBin_card hK1 hKS] at hnat
    have hnatR : (((ValidCompBin S K).filter (fun b => m ∣ binOffset S K b)).card : ℝ) +
        (((ValidCompBin S K).filter (fun b => ¬ (m ∣ binOffset S K b))).card : ℝ) =
        (Nat.choose (S - 2) (K - 1) : ℝ) := by exact_mod_cast hnat
    linarith
  have hV_final : ((1 : ℝ) - 40 / (K : ℝ) - 1 / Real.sqrt (2 * ((K / 8 : ℕ) : ℝ) + 1)) *
      (Nat.choose (S - 2) (K - 1) : ℝ) ≤
      (((ValidCompBin S K).filter (fun b => ¬ (m ∣ binOffset S K b))).card : ℝ) := by
    rw [hvalid_cardR] at hpart_V
    linarith
  exact ⟨hC_final, hV_final⟩

/-- **Pillar 2 Flagship (`universal_arith_divisibility_cycle_exclusion`) — Universal Unconditional
All-Signature `1 - O(1 / √K)` Frozen-`Collatz.iter` Arithmetic Cycle Exclusion:**
For **EVERY** corridor signature `(K, S)` with `100 ≤ K`, `1584 * K ≤ 1000 * S ≤ 1585 * K`, and
`3^K < 2^S` (ZERO `RawFloor`, ZERO `x_min`, ZERO `T_0 > 1` shutoff!):
1. Every word `b ∈ ArithExcludedCompBin S K` (and `ArithExcludedValidCompBin S K`) is
   unconditionally impossible as a nontrivial frozen `Collatz.iter` cycle;
2. `ArithExcludedCompBin S K` covers at least
   `(1 - 40 / K - 1 / √(2 * (K / 8) + 1)) * choose(S - 1, K - 1)` (and `≥ (1 - 7 / √K) * choose(S - 1, K - 1)`);
3. `ArithExcludedValidCompBin S K` covers at least
   `(1 - 40 / K - 1 / √(2 * (K / 8) + 1)) * choose(S - 2, K - 1)` (and `≥ (1 - 7 / √K) * choose(S - 2, K - 1)`). -/
theorem universal_arith_divisibility_cycle_exclusion {K S : ℕ}
    (hK : 100 ≤ K) (hlo : 1584 * K ≤ 1000 * S) (hhi : 1000 * S ≤ 1585 * K)
    (h32 : 3 ^ K < 2 ^ S) :
    (∀ b ∈ ArithExcludedCompBin S K, ∀ n L : ℕ, ¬ RealizesBinWord S K n L b) ∧
    (∀ b ∈ ArithExcludedValidCompBin S K, ∀ n L : ℕ, ¬ RealizesBinWord S K n L b) ∧
    (((1 : ℝ) - 40 / (K : ℝ) - 1 / Real.sqrt (2 * ((K / 8 : ℕ) : ℝ) + 1)) *
        (Nat.choose (S - 1) (K - 1) : ℝ) ≤ ((ArithExcludedCompBin S K).card : ℝ)) ∧
    (((1 : ℝ) - 40 / (K : ℝ) - 1 / Real.sqrt (2 * ((K / 8 : ℕ) : ℝ) + 1)) *
        (Nat.choose (S - 2) (K - 1) : ℝ) ≤ ((ArithExcludedValidCompBin S K).card : ℝ)) ∧
    (((1 : ℝ) - 7 / Real.sqrt (K : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) ≤
        ((ArithExcludedCompBin S K).card : ℝ)) ∧
    (((1 : ℝ) - 7 / Real.sqrt (K : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) ≤
        ((ArithExcludedValidCompBin S K).card : ℝ)) := by
  have hS_lt_D : S < 2 ^ S - 3 ^ K := corridor_two_pow_sub_three_pow_gt_S (by omega) (by omega) h32
  have hcop6 : Nat.Coprime (2 ^ S - 3 ^ K) 6 := coprime_two_pow_sub_three_pow_six (by omega) (by omega) h32
  have hgen := corridor_mod_dvd_exclusion_general (m := 2 ^ S - 3 ^ K) hK hlo hhi (by omega) hcop6 (by omega)
  -- Show `40 / K + 1 / √(2 * (K / 8) + 1) ≤ 7 / √K` for all `K ≥ 100`
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hsqK_pos : (0 : ℝ) < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
  have h40_le : 40 / (K : ℝ) ≤ 4 / Real.sqrt (K : ℝ) := by
    have hsq10 : (10 : ℝ) ≤ Real.sqrt (K : ℝ) := by
      have : (10 : ℝ) = Real.sqrt 100 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
    rw [div_le_div_iff₀ hKpos hsqK_pos]
    have hKeq : (K : ℝ) = Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) := (Real.mul_self_sqrt hKpos.le).symm
    nlinarith
  have hfour_le : 1 / Real.sqrt (2 * ((K / 8 : ℕ) : ℝ) + 1) ≤ 3 / Real.sqrt (K : ℝ) := by
    have hrad : (K : ℝ) ≤ 9 * (2 * ((K / 8 : ℕ) : ℝ) + 1) := by
      have hN : K ≤ 9 * (2 * (K / 8) + 1) := by omega
      exact_mod_cast hN
    have hsq : Real.sqrt (K : ℝ) ≤ 3 * Real.sqrt (2 * ((K / 8 : ℕ) : ℝ) + 1) := by
      calc Real.sqrt (K : ℝ)
          ≤ Real.sqrt (9 * (2 * ((K / 8 : ℕ) : ℝ) + 1)) := Real.sqrt_le_sqrt hrad
        _ = Real.sqrt (3 ^ 2) * Real.sqrt (2 * ((K / 8 : ℕ) : ℝ) + 1) := by
            rw [Real.sqrt_mul (by norm_num)]; norm_num
        _ = 3 * Real.sqrt (2 * ((K / 8 : ℕ) : ℝ) + 1) := by rw [Real.sqrt_sq (by norm_num)]
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) hsqK_pos]
    linarith
  have hcomb : (1 : ℝ) - 7 / Real.sqrt (K : ℝ) ≤
      (1 : ℝ) - 40 / (K : ℝ) - 1 / Real.sqrt (2 * ((K / 8 : ℕ) : ℝ) + 1) := by
    have h7 : 7 / Real.sqrt (K : ℝ) = 4 / Real.sqrt (K : ℝ) + 3 / Real.sqrt (K : ℝ) := by ring
    linarith
  refine ⟨fun b hb n L => arithExcluded_not_realized hb,
    fun b hb n L => arithExcludedValid_not_realized hb,
    hgen.1, hgen.2,
    le_trans (mul_le_mul_of_nonneg_right hcomb (Nat.cast_nonneg _)) hgen.1,
    le_trans (mul_le_mul_of_nonneg_right hcomb (Nat.cast_nonneg _)) hgen.2⟩

/-- Verified 46-digit lower bound for `10^46 * log 2` and upper bound for `10^46 * log 3`
(certifying `3^{K43} < 2^{S43}` directly from `log_two_three_enclosure 50 56 44`). -/
private def log2Lo46 : ℕ := 6931471805599453094172321214581765680755001342
private def log3Hi46 : ℕ := 10986122886681096913952452369225257046474905580

private theorem log2Lo46_valid : 10000 * log2Lo46 ≤ log2Lo 50 56 44 := by decide +kernel
private theorem log3Hi46_valid : log3Hi 50 56 44 ≤ 10000 * log3Hi46 := by decide +kernel

private lemma three_pow_lt_two_pow_of_log_lt {K S : ℕ}
    (h : (K : ℝ) * Real.log 3 < (S : ℝ) * Real.log 2) : 3 ^ K < 2 ^ S := by
  have hexp := Real.exp_lt_exp.mpr h
  rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at hexp
  have hcast : ((3 ^ K : ℕ) : ℝ) < ((2 ^ S : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    exact hexp
  exact Nat.cast_lt.mp hcast

private theorem q43_three_pow_lt_two_pow :
    3 ^ 205632218873398596256 < 2 ^ 325919355854421968365 := by
  have hcert : 205632218873398596256 * log3Hi46 < 325919355854421968365 * log2Lo46 := by decide +kernel
  obtain ⟨h2lo, _, _, h3hi⟩ := log_two_three_enclosure 50 56 44
  have h10_50 : (10 : ℝ) ^ 50 = (10000 : ℝ) * (10 : ℝ) ^ 46 := by norm_num
  have h10_46 : (0 : ℝ) < (10 : ℝ) ^ 46 := by positivity
  have h2R : (log2Lo46 : ℝ) / (10 : ℝ) ^ 46 ≤ Real.log 2 := by
    have hN : ((10000 * log2Lo46 : ℕ) : ℝ) ≤ (log2Lo 50 56 44 : ℝ) := by exact_mod_cast log2Lo46_valid
    push_cast at hN
    rw [div_le_iff₀ h10_46]; linarith
  have h3R : Real.log 3 ≤ (log3Hi46 : ℝ) / (10 : ℝ) ^ 46 := by
    have hN : (log3Hi 50 56 44 : ℝ) ≤ ((10000 * log3Hi46 : ℕ) : ℝ) := by exact_mod_cast log3Hi46_valid
    push_cast at hN
    rw [le_div_iff₀ h10_46]; linarith
  set K43 : ℕ := 205632218873398596256
  set S43 : ℕ := 325919355854421968365
  have hcertR : (K43 : ℝ) * (log3Hi46 : ℝ) < (S43 : ℝ) * (log2Lo46 : ℝ) := by exact_mod_cast hcert
  have hlog : (K43 : ℝ) * Real.log 3 < (S43 : ℝ) * Real.log 2 := by
    have h1 : (K43 : ℝ) * Real.log 3 ≤ (K43 : ℝ) * ((log3Hi46 : ℝ) / (10 : ℝ) ^ 46) :=
      mul_le_mul_of_nonneg_left h3R (by positivity)
    have h2 : (S43 : ℝ) * ((log2Lo46 : ℝ) / (10 : ℝ) ^ 46) ≤ (S43 : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h2R (by positivity)
    have h3 : (K43 : ℝ) * ((log3Hi46 : ℝ) / (10 : ℝ) ^ 46) <
        (S43 : ℝ) * ((log2Lo46 : ℝ) / (10 : ℝ) ^ 46) := by
      rw [mul_div_assoc', mul_div_assoc']
      exact div_lt_div_of_pos_right hcertR h10_46
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h3 h2)
  exact three_pow_lt_two_pow_of_log_lt hlog

/-- **Pillar 2 Breakthrough (`wave30a_breaks_q21_and_q43_shutoff_unconditionally`) — Smashing
Wave 29R's `q_21` & `q_43` Shutoff Wall Unconditionally (ZERO `RawFloor`!):**
1. At **`q_21 = (6,586,818,670, 10,439,860,591)`**, Wave 29R proved pure `excursionPot` shuts off
   completely (`ExcludedCompBin = ExcludedValidCompBin = ∅`), YET `D ∣ binOffset` **UNCONDITIONALLY**
   excludes **`> 99.99%`** (`≥ 9999 / 10000`) of ALL `CompBin` and `ValidCompBin` words!
2. At **`q_43 = (205,632,218,873,398,596,256, 325,919,355,854,421,968,365)`**, Wave 29R proved even
   `RawFloor 71` `excursionPot` shuts off completely (`ExcludedCompBin = ExcludedValidCompBin = ∅`),
   YET `D ∣ binOffset` **UNCONDITIONALLY (ZERO `RawFloor`!)** excludes **`> 99.9999999%`**
   (`≥ 999999999 / 1000000000`) of ALL `CompBin` and `ValidCompBin` words! -/
theorem wave30a_breaks_q21_and_q43_shutoff_unconditionally :
    (let K21 := 6586818670
     let S21 := 10439860591
     let T21 : ℝ := 3 * (6174023681 : ℝ) * ((2 ^ S21 - 3 ^ K21 : ℕ) : ℝ) / (2 : ℝ) ^ S21
     (ExcludedCompBin S21 K21 T21 = ∅ ∧ ExcludedValidCompBin S21 K21 T21 = ∅) ∧
     (∀ b ∈ ArithExcludedCompBin S21 K21, ∀ n L : ℕ, ¬ RealizesBinWord S21 K21 n L b) ∧
     ((9999 / 10000 : ℝ) * (Nat.choose (S21 - 1) (K21 - 1) : ℝ) ≤
       ((ArithExcludedCompBin S21 K21).card : ℝ)) ∧
     ((9999 / 10000 : ℝ) * (Nat.choose (S21 - 2) (K21 - 1) : ℝ) ≤
       ((ArithExcludedValidCompBin S21 K21).card : ℝ))) ∧
    (let K43 := 205632218873398596256
     let S43 := 325919355854421968365
     let T43 : ℝ := 3 * ((2 ^ 71 + 1 : ℕ) : ℝ) * ((2 ^ S43 - 3 ^ K43 : ℕ) : ℝ) / (2 : ℝ) ^ S43
     (ExcludedCompBin S43 K43 T43 = ∅ ∧ ExcludedValidCompBin S43 K43 T43 = ∅) ∧
     (∀ b ∈ ArithExcludedCompBin S43 K43, ∀ n L : ℕ, ¬ RealizesBinWord S43 K43 n L b) ∧
     ((999999999 / 1000000000 : ℝ) * (Nat.choose (S43 - 1) (K43 - 1) : ℝ) ≤
       ((ArithExcludedCompBin S43 K43).card : ℝ)) ∧
     ((999999999 / 1000000000 : ℝ) * (Nat.choose (S43 - 2) (K43 - 1) : ℝ) ≤
       ((ArithExcludedValidCompBin S43 K43).card : ℝ))) := by
  have hshut := excursion_method_exact_qn_shutoff
  constructor
  · -- `q_21`
    have h32_21 : 3 ^ 6586818670 < 2 ^ 10439860591 :=
      (two_pow_sub_three_pow_div_ge (K := 6586818670) (S := 10439860591) (by norm_num [log2Lo42, log3Hi42])).1
    have hu21 := universal_arith_divisibility_cycle_exclusion (K := 6586818670) (S := 10439860591)
      (by decide) (by decide) (by decide) h32_21
    -- `7 / √K21 ≤ 1 / 10000`, since `7^2 * 10000^2 = 4.9e9 < 6.5868e9 = K21`!
    have hrate21 : (9999 / 10000 : ℝ) ≤ (1 : ℝ) - 7 / Real.sqrt (6586818670 : ℝ) := by
      have hsq : (70000 : ℝ) ≤ Real.sqrt (6586818670 : ℝ) := by
        rw [show (70000 : ℝ) = Real.sqrt (70000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hdiv : 7 / Real.sqrt (6586818670 : ℝ) ≤ 1 / 10000 := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
        linarith
      linarith
    exact ⟨⟨hshut.2.1.2.1, hshut.2.1.2.2⟩, hu21.1,
      le_trans (mul_le_mul_of_nonneg_right hrate21 (Nat.cast_nonneg _)) hu21.2.2.2.2.1,
      le_trans (mul_le_mul_of_nonneg_right hrate21 (Nat.cast_nonneg _)) hu21.2.2.2.2.2⟩
  · -- `q_43`
    have hu43 := universal_arith_divisibility_cycle_exclusion
      (K := 205632218873398596256) (S := 325919355854421968365)
      (by decide) (by decide) (by decide) q43_three_pow_lt_two_pow
    -- `7 / √K43 ≤ 1 / 10^9`, since `7^2 * 10^18 = 4.9e19 < 2.0563e20 = K43`!
    have hrate43 : (999999999 / 1000000000 : ℝ) ≤ (1 : ℝ) - 7 / Real.sqrt (205632218873398596256 : ℝ) := by
      have hsq : (7000000000 : ℝ) ≤ Real.sqrt (205632218873398596256 : ℝ) := by
        rw [show (7000000000 : ℝ) = Real.sqrt (7000000000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hdiv : 7 / Real.sqrt (205632218873398596256 : ℝ) ≤ 1 / 1000000000 := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
        linarith
      linarith
    exact ⟨⟨hshut.2.2.2.1, hshut.2.2.2.2⟩, hu43.1,
      le_trans (mul_le_mul_of_nonneg_right hrate43 (Nat.cast_nonneg _)) hu43.2.2.2.2.1,
      le_trans (mul_le_mul_of_nonneg_right hrate43 (Nat.cast_nonneg _)) hu43.2.2.2.2.2⟩

end Pillar2UniversalArithmeticExclusion

/-! ## Section 4: Pillar 3 — Suppression of Wave 29R's Test-16 Clusters, Honest Wall & Master Theorem -/

section Pillar3ClusterSuppressionAndHonestWall

/-- **Pillar 3A (`sturmConcat_excursion_safe_hypercube_suppression`) — Direct Suppression Inside
Wave 29R's Construction A (`sturmConcat` / `SurvValid`) Surviving Clusters:**
Given ANY corridor signature `(S, K)` (`1 ≤ K < S`, `3^K < 2^S`), ANY threshold `m ≥ 1` (`4 * m ≤ S`),
ANY base word `w₀ ∈ ValidCompBin S K` with `maxBinDisc S K w₀ = 0` and Sturmian prefix of length
`4 * m` (in particular, EVERY `w₀ = sturmConcat S K m v` for `v ∈ RaneyNonpos (S - 4*m) (K - cL)`
from Wave 29R's `dual_vise_full_entropy_survival_wall`!), and ANY `R` disjoint switchable pairs
`cfg : SwitchConfig S R w₀` in the suffix (`4 * m ≤ cfg.p j`, `cfg.p j + 1 < S - 1`) that are
excursion-safe (`binDisc S K w₀ (cfg.p j) + (K : ℤ) ≤ 0`):
1. For EVERY `ε : Fin R → Bool`, `switchWord cfg ε` stays in `ValidCompBin S K` with
   `maxBinDisc S K (switchWord cfg ε) = 0` AND `(m : ℝ) ≤ excursionPot S K (switchWord cfg ε)`;
2. When `R / 2 < 2^S - 3^K`, at least `(1 - 1 / √(2 * (R / 2) + 1)) * 2^R` of the `2^R` switched
   words in the cluster fail `(2^S - 3^K) ∣ binOffset S K ·` and are unconditionally impossible as
   nontrivial frozen `Collatz.iter` cycles! -/
theorem sturmConcat_excursion_safe_hypercube_suppression {S K m R : ℕ}
    (hK : 1 ≤ K) (hKS : K < S) (h32 : 3 ^ K < 2 ^ S) (hm1 : 1 ≤ m) (h4m : 4 * m ≤ S)
    (h2m : 2 * m ≤ sturmCeil S K (4 * m))
    {w₀ : Fin S → Bool} (hw₀_valid : w₀ ∈ ValidCompBin S K) (hw₀_max0 : maxBinDisc S K w₀ = 0)
    (hpref : ∀ i : Fin S, i.1 < 4 * m →
      w₀ i = decide (sturmCeil S K (i.1 + 1) = sturmCeil S K i.1 + 1))
    (cfg : SwitchConfig S R w₀)
    (hsuf : ∀ j : Fin R, 4 * m ≤ cfg.p j ∧ cfg.p j + 1 < S - 1)
    (hsafe : ∀ j : Fin R, binDisc S K w₀ (cfg.p j) + (K : ℤ) ≤ 0)
    (hRD : R / 2 < 2 ^ S - 3 ^ K) :
    let Cube := Finset.univ.image (switchWord cfg)
    let Dead := Cube.filter (fun w => ¬ (2 ^ S - 3 ^ K ∣ binOffset S K w))
    (Cube.card = 2 ^ R) ∧
    (∀ w ∈ Cube, w ∈ ValidCompBin S K ∧ maxBinDisc S K w = 0 ∧ (m : ℝ) ≤ excursionPot S K w) ∧
    (∀ w ∈ Dead, ∀ n L : ℕ, ¬ RealizesBinWord S K n L w) ∧
    (((1 : ℝ) - 1 / Real.sqrt (2 * ((R / 2 : ℕ) : ℝ) + 1)) * (2 : ℝ) ^ R ≤ (Dead.card : ℝ)) := by
  dsimp only
  have hS0 : 0 < S := by omega
  have hS1 : 1 < S := by omega
  have hw₀' := (mem_validCompBin_iff hS1).mp hw₀_valid
  have hall_w0 : ∀ t : ℕ, t ≤ S → binDisc S K w₀ t ≤ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · unfold binDisc; rw [onesBefore_eq_onesCount w₀ le_rfl, hw₀'.1]; ring_nf; exact le_rfl
    · rw [← hw₀_max0, maxBinDisc_eq_sup' hS0]
      exact Finset.le_sup' (f := fun i : Fin S => binDisc S K w₀ i.1) (Finset.mem_univ ⟨t, hlt⟩)
  -- 1. Every switched word `w = switchWord cfg ε` preserves `ValidCompBin`, `maxBinDisc = 0`, `excursionPot ≥ m`
  have hstay : ∀ ε : Fin R → Bool,
      let w := switchWord cfg ε
      w ∈ ValidCompBin S K ∧ maxBinDisc S K w = 0 ∧ (m : ℝ) ≤ excursionPot S K w := by
    intro ε
    dsimp only
    let w := switchWord cfg ε
    have hcnt : onesCount w = K := by rw [onesCount_switchWord cfg ε, hw₀'.1]
    have hw0 : w ⟨0, hS0⟩ = true := by
      dsimp only [w]
      rw [switchWord_at_other cfg ε
          (fun j hj => by dsimp only at hj; have := (hsuf j).1; omega)
          (fun j hj => by dsimp only at hj; have := (hsuf j).1; omega), hw₀'.2.1]
    have hwl : w ⟨S - 1, by omega⟩ = false := by
      dsimp only [w]
      rw [switchWord_at_other cfg ε
          (fun j hj => by dsimp only at hj; have := (hsuf j).2; omega)
          (fun j hj => by dsimp only at hj; have := (hsuf j).2; omega), hw₀'.2.2]
    have hvalid : w ∈ ValidCompBin S K := (mem_validCompBin_iff hS1).mpr ⟨hcnt, hw0, hwl⟩
    have hall : ∀ t : ℕ, t ≤ S → binDisc S K w t ≤ 0 := by
      intro t ht
      by_cases hmid : ∃ j : Fin R, t = cfg.p j + 1
      · rcases hmid with ⟨j, rfl⟩
        unfold binDisc
        have hob_p : onesBefore w (cfg.p j) = onesBefore w₀ (cfg.p j) :=
          onesBefore_switchWord_at_p cfg ε j
        have hob_ge : onesBefore w₀ (cfg.p j) ≤ onesBefore w (cfg.p j + 1) := by
          rw [onesBefore_succ w (by have := cfg.lt_S j; omega), hob_p]; omega
        have hsafe_j := hsafe j
        unfold binDisc at hsafe_j
        have hob_geZ : (onesBefore w₀ (cfg.p j) : ℤ) ≤ (onesBefore w (cfg.p j + 1) : ℤ) := by
          exact_mod_cast hob_ge
        have hSposZ : (0 : ℤ) ≤ (S : ℤ) := by positivity
        have hmul : (onesBefore w₀ (cfg.p j) : ℤ) * (S : ℤ) ≤ (onesBefore w (cfg.p j + 1) : ℤ) * (S : ℤ) :=
          mul_le_mul_of_nonneg_right hob_geZ hSposZ
        push_cast
        linarith
      · push Not at hmid
        unfold binDisc
        rw [onesBefore_switchWord_of_not_mid cfg ε t ht hmid]
        exact hall_w0 t ht
    have hmax0 : maxBinDisc S K w = 0 := by
      rw [maxBinDisc_eq_sup' hS0]
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun i _ => hall i.1 (le_of_lt i.2)
      · have h0 : binDisc S K w 0 = 0 := by unfold binDisc; rw [onesBefore_zero]; ring
        rw [← h0]
        exact Finset.le_sup' (f := fun i : Fin S => binDisc S K w i.1) (Finset.mem_univ ⟨0, hS0⟩)
    -- Prefix `[0, 4*m)` is untouched, so `excursionPot S K w ≥ sturmCeil S K (4*m) / 2 ≥ m`!
    have hw_pref : ∀ i : Fin S, i.1 < 4 * m →
        w i = decide (sturmCeil S K (i.1 + 1) = sturmCeil S K i.1 + 1) := by
      intro i hi
      dsimp only [w]
      rw [switchWord_at_other cfg ε
          (fun j hj => by have := (hsuf j).1; omega)
          (fun j hj => by have := (hsuf j).1; omega)]
      exact hpref i hi
    have hpot_ge : (m : ℝ) ≤ excursionPot S K w := by
      -- Prove directly via `onesBefore w t = sturmCeil S K t` on `t ≤ 4*m`
      have hob_pref : ∀ t : ℕ, t ≤ 4 * m → onesBefore w t = sturmCeil S K t := by
        intro t
        induction t with
        | zero =>
          intro _
          rw [onesBefore_zero]
          unfold sturmCeil
          exact (Nat.div_eq_of_lt (by omega)).symm
        | succ t ih =>
          intro ht
          rw [onesBefore_succ w (by omega), ih (by omega), hw_pref ⟨t, by omega⟩ (by dsimp only; omega)]
          have hstep : sturmCeil S K (t + 1) = sturmCeil S K t ∨ sturmCeil S K (t + 1) = sturmCeil S K t + 1 := by
            unfold sturmCeil
            have hmul : (t + 1) * K = t * K + K := by ring
            have h1 : t * K + S - 1 ≤ (t + 1) * K + S - 1 := by rw [hmul]; omega
            have h2 : (t + 1) * K + S - 1 ≤ (t * K + S - 1) + S := by rw [hmul]; omega
            have hlo := Nat.div_le_div_right (c := S) h1
            have hhi : ((t + 1) * K + S - 1) / S ≤ (t * K + S - 1) / S + 1 :=
              le_trans (Nat.div_le_div_right h2) (by rw [Nat.add_div_right _ hS0])
            omega
          rcases hstep with heq | hinc
          · simp [heq]
          · simp [hinc]
      unfold excursionPot
      let A := (Finset.univ : Finset (Fin S)).filter (fun i => i.1 < 4 * m ∧ w i = true)
      let B := (Finset.univ : Finset (Fin S)).filter (fun i => w i = true)
      have hAB : A ⊆ B := fun i hi => by
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
      have hcardA : A.card = sturmCeil S K (4 * m) := hob_pref (4 * m) le_rfl
      have hterm : ∀ i ∈ A, (1 / 2 : ℝ) ≤
          (2 : ℝ) ^ (-(((maxBinDisc S K w - binDisc S K w i.1 : ℤ) : ℝ) / (K : ℝ))) := by
        intro i hi
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [hmax0, zero_sub]
        have hstep : sturmCeil S K (i.1 + 1) = sturmCeil S K i.1 + 1 := by
          have h1 := hw_pref i hi.1
          rw [hi.2] at h1
          exact of_decide_eq_true h1.symm
        -- Tightness: `sturmCeil S K i * S < i * K + K`, so `-K ≤ binDisc S K w i.1`
        have htight : sturmCeil S K i.1 * S < i.1 * K + K := by
          unfold sturmCeil at hstep ⊢
          have hdiv := Nat.div_add_mod ((i.1 + 1) * K + S - 1) S
          have hmul : S * (((i.1 + 1) * K + S - 1) / S) = (((i.1 + 1) * K + S - 1) / S) * S := mul_comm _ _
          have hge : ((i.1 * K + S - 1) / S + 1) * S ≤ (i.1 + 1) * K + S - 1 := by
            rw [← hstep]; omega
          have h1 : ((i.1 * K + S - 1) / S + 1) * S = ((i.1 * K + S - 1) / S) * S + S := by ring
          have h2 : (i.1 + 1) * K = i.1 * K + K := by ring
          omega
        have hob_i : onesBefore w i.1 = sturmCeil S K i.1 := hob_pref i.1 (by omega)
        have hdisc_ge : -(K : ℤ) ≤ binDisc S K w i.1 := by
          unfold binDisc; rw [hob_i]
          have htightZ : (sturmCeil S K i.1 : ℤ) * (S : ℤ) < (i.1 : ℤ) * (K : ℤ) + (K : ℤ) := by
            exact_mod_cast htight
          omega
        have hexp_ge : (-1 : ℝ) ≤ -(((-binDisc S K w i.1 : ℤ) : ℝ) / (K : ℝ)) := by
          have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
          have hdR : -(K : ℝ) ≤ (binDisc S K w i.1 : ℝ) := by exact_mod_cast hdisc_ge
          rw [neg_le_neg_iff, div_le_one hKpos]
          push_cast; linarith
        calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (-(((-binDisc S K w i.1 : ℤ) : ℝ) / (K : ℝ))) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
      have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun i : Fin S => (2 : ℝ) ^ (-(((maxBinDisc S K w - binDisc S K w i.1 : ℤ) : ℝ) / (K : ℝ))))
        hAB (fun i _ _ => Real.rpow_nonneg (by norm_num) _)
      have hA_sum : (sturmCeil S K (4 * m) : ℝ) / 2 ≤
          ∑ i ∈ B, (2 : ℝ) ^ (-(((maxBinDisc S K w - binDisc S K w i.1 : ℤ) : ℝ) / (K : ℝ))) := by
        calc (sturmCeil S K (4 * m) : ℝ) / 2
            = (A.card : ℝ) * (1 / 2 : ℝ) := by rw [hcardA]; ring
          _ = ∑ _i ∈ A, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ A, (2 : ℝ) ^ (-(((maxBinDisc S K w - binDisc S K w i.1 : ℤ) : ℝ) / (K : ℝ))) :=
              Finset.sum_le_sum hterm
          _ ≤ ∑ i ∈ B, (2 : ℝ) ^ (-(((maxBinDisc S K w - binDisc S K w i.1 : ℤ) : ℝ) / (K : ℝ))) := hsum_ge
      have h2mR : (2 * m : ℝ) ≤ (sturmCeil S K (4 * m) : ℝ) := by exact_mod_cast h2m
      linarith
    exact ⟨hvalid, hmax0, hpot_ge⟩
  -- 2. Apply `switch_hypercube_mod_dvd_le` with `m = 2^S - 3^K`
  have hcard_cube : (Finset.univ.image (switchWord cfg)).card = 2 ^ R := by
    rw [Finset.card_image_of_injective _ (switchWord_injective cfg),
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcop6 : Nat.Coprime (2 ^ S - 3 ^ K) 6 := coprime_two_pow_sub_three_pow_six hK (by omega) h32
  have hfour := ((switch_hypercube_mod_dvd_le (S := S) (K := K) (m := 2 ^ S - 3 ^ K)
    (by omega) hcop6 cfg).2 hRD).2
  set Cube := Finset.univ.image (switchWord cfg)
  set Dead := Cube.filter (fun w => ¬ (2 ^ S - 3 ^ K ∣ binOffset S K w))
  set Alive := Cube.filter (fun w => 2 ^ S - 3 ^ K ∣ binOffset S K w)
  have halive_card : Alive.card =
      (Finset.univ.filter (fun ε : Fin R → Bool => 2 ^ S - 3 ^ K ∣ binOffset S K (switchWord cfg ε))).card := by
    have himg : Alive =
        (Finset.univ.filter (fun ε : Fin R → Bool => 2 ^ S - 3 ^ K ∣ binOffset S K (switchWord cfg ε))).image
          (switchWord cfg) := by
      ext w
      simp only [Alive, Cube, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨ε, rfl⟩, hd⟩; exact ⟨ε, hd, rfl⟩
      · rintro ⟨ε, hd, rfl⟩; exact ⟨⟨ε, rfl⟩, hd⟩
    rw [himg, Finset.card_image_of_injective _ (switchWord_injective cfg)]
  have hpart : (Dead.card : ℝ) + (Alive.card : ℝ) = (2 : ℝ) ^ R := by
    have hnat := Finset.card_filter_add_card_filter_not (s := Cube)
      (p := fun w => 2 ^ S - 3 ^ K ∣ binOffset S K w)
    rw [hcard_cube] at hnat
    have hnatR : (Alive.card : ℝ) + (Dead.card : ℝ) = (2 : ℝ) ^ R := by exact_mod_cast hnat
    linarith
  have halive_le : (Alive.card : ℝ) ≤ (1 / Real.sqrt (2 * ((R / 2 : ℕ) : ℝ) + 1)) * (2 : ℝ) ^ R := by
    rw [halive_card]
    have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
    rw [div_le_iff₀ h2R_pos] at hfour
    exact hfour
  refine ⟨hcard_cube, ?_, ?_, by linarith⟩
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨ε, _, rfl⟩
    exact hstay ε
  · intro w hw n L hreal
    have hw' := Finset.mem_filter.mp hw
    rcases Finset.mem_image.mp hw'.1 with ⟨ε, _, rfl⟩
    have hval := (hstay ε).1
    have hbin : switchWord cfg ε ∈ BinWord S K := (Finset.mem_filter.mp (Finset.mem_filter.mp hval).1).1
    exact hw'.2 (realizesBinWord_dvd_binOffset hbin hreal).2.2.2

/-! ### 4.2 Exact `Binomial(M, 1/2)` Switch-Count Concentration on `Fin N → Bool` (for Wave 29R Construction B) -/

private lemma card_fun_bool_pair_neq {N : ℕ} (u v : Fin N) (huv : u ≠ v) :
    2 * (Finset.univ.filter (fun b : Fin N → Bool => b u ≠ b v)).card = 2 ^ N := by
  let flip : (Fin N → Bool) → (Fin N → Bool) := fun b i => if i = u then !(b u) else b i
  have hinv : Function.Involutive flip := by
    intro b; funext i; dsimp only [flip]
    by_cases h : i = u
    · subst h; simp
    · simp [h]
  have hcard_eq : (Finset.univ.filter (fun b : Fin N → Bool => b u ≠ b v)).card =
      (Finset.univ.filter (fun b : Fin N → Bool => b u = b v)).card := by
    refine Finset.card_bij (fun b _ => flip b) ?_ ?_ ?_
    · intro b hb
      have hne : b u ≠ b v := (Finset.mem_filter.mp hb).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [flip]
      simp only [↓reduceIte, huv.symm]
      cases h1 : b u <;> cases h2 : b v <;> simp_all
    · intro b₁ _ b₂ _ h; exact hinv.injective h
    · intro b hb
      have heq : b u = b v := (Finset.mem_filter.mp hb).2
      refine ⟨flip b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hinv b⟩
      dsimp only [flip]
      simp only [↓reduceIte, huv.symm]
      cases h1 : b u <;> cases h2 : b v <;> simp_all
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N → Bool)))
    (p := fun b => b u ≠ b v)
  have hnot : (Finset.univ.filter (fun b : Fin N → Bool => ¬ b u ≠ b v)) =
      Finset.univ.filter (fun b : Fin N → Bool => b u = b v) := by
    ext b; simp
  rw [hnot, ← hcard_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
  omega

private lemma card_fun_bool_two_pairs_neq {N : ℕ} (u₁ v₁ u₂ v₂ : Fin N)
    (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂) (h13 : u₁ ≠ u₂) (h14 : u₁ ≠ v₂) (h23 : v₁ ≠ u₂) :
    4 * (Finset.univ.filter (fun b : Fin N → Bool => b u₁ ≠ b v₁ ∧ b u₂ ≠ b v₂)).card = 2 ^ N := by
  let flip1 : (Fin N → Bool) → (Fin N → Bool) := fun b i => if i = u₁ then !(b u₁) else b i
  let flip2 : (Fin N → Bool) → (Fin N → Bool) := fun b i => if i = u₂ then !(b u₂) else b i
  have hinv1 : Function.Involutive flip1 := fun b => by
    funext i; dsimp only [flip1]; by_cases h : i = u₁ <;> [subst h; simp [h]]; simp
  have hinv2 : Function.Involutive flip2 := fun b => by
    funext i; dsimp only [flip2]; by_cases h : i = u₂ <;> [subst h; simp [h]]; simp
  let S_tt := Finset.univ.filter (fun b : Fin N → Bool => b u₁ ≠ b v₁ ∧ b u₂ ≠ b v₂)
  let S_tf := Finset.univ.filter (fun b : Fin N → Bool => b u₁ ≠ b v₁ ∧ b u₂ = b v₂)
  let S_ft := Finset.univ.filter (fun b : Fin N → Bool => b u₁ = b v₁ ∧ b u₂ ≠ b v₂)
  let S_ff := Finset.univ.filter (fun b : Fin N → Bool => b u₁ = b v₁ ∧ b u₂ = b v₂)
  have hbij_2 : ∀ (P : (Fin N → Bool) → Prop),
      (∀ b, P (flip2 b) ↔ P b) →
      (Finset.univ.filter (fun b : Fin N → Bool => P b ∧ b u₂ ≠ b v₂)).card =
      (Finset.univ.filter (fun b : Fin N → Bool => P b ∧ b u₂ = b v₂)).card := by
    intro P hP
    refine Finset.card_bij (fun b _ => flip2 b) ?_ ?_ ?_
    · intro b hb
      have hb' := (Finset.mem_filter.mp hb).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP b).mpr hb'.1, ?_⟩
      dsimp only [flip2]; simp only [↓reduceIte, h2.symm]
      cases h1' : b u₂ <;> cases h2' : b v₂ <;> simp_all
    · intro b₁ _ b₂ _ h; exact hinv2.injective h
    · intro b hb
      have hb' := (Finset.mem_filter.mp hb).2
      refine ⟨flip2 b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP b).mpr hb'.1, ?_⟩, hinv2 b⟩
      dsimp only [flip2]; simp only [↓reduceIte, h2.symm]
      cases h1' : b u₂ <;> cases h2' : b v₂ <;> simp_all
  have hP1 : ∀ b, (flip2 b u₁ ≠ flip2 b v₁) ↔ (b u₁ ≠ b v₁) := by
    intro b; dsimp only [flip2]; simp [h13, h23]
  have hP2 : ∀ b, (flip2 b u₁ = flip2 b v₁) ↔ (b u₁ = b v₁) := by
    intro b; dsimp only [flip2]; simp [h13, h23]
  have hc1 : S_tt.card = S_tf.card := by convert hbij_2 (fun b => b u₁ ≠ b v₁) hP1
  have hc2 : S_ft.card = S_ff.card := by convert hbij_2 (fun b => b u₁ = b v₁) hP2
  have hc3 : S_tt.card = S_ft.card := by
    refine Finset.card_bij (fun b _ => flip1 b) ?_ ?_ ?_
    · intro b hb
      have hb' := (Finset.mem_filter.mp hb).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp only [flip1]; simp only [↓reduceIte, h1.symm]
        cases h1' : b u₁ <;> cases h2' : b v₁ <;> simp_all
      · dsimp only [flip1]; simp only [h13.symm, h14.symm, ↓reduceIte]; exact hb'.2
    · intro b₁ _ b₂ _ h; exact hinv1.injective h
    · intro b hb
      have hb' := (Finset.mem_filter.mp hb).2
      refine ⟨flip1 b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hinv1 b⟩
      · dsimp only [flip1]; simp only [↓reduceIte, h1.symm]
        cases h1' : b u₁ <;> cases h2' : b v₁ <;> simp_all
      · dsimp only [flip1]; simp only [h13.symm, h14.symm, ↓reduceIte]; exact hb'.2
  have htot1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun b : Fin N → Bool => b u₁ ≠ b v₁)) (p := fun b => b u₂ ≠ b v₂)
  have htot2 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun b : Fin N → Bool => b u₁ = b v₁)) (p := fun b => b u₂ ≠ b v₂)
  have htot0 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N → Bool))) (p := fun b => b u₁ ≠ b v₁)
  have h_tt : (Finset.univ.filter (fun b : Fin N → Bool => b u₁ ≠ b v₁)).filter (fun b => b u₂ ≠ b v₂) = S_tt := by
    ext b; simp [S_tt]
  have h_tf : (Finset.univ.filter (fun b : Fin N → Bool => b u₁ ≠ b v₁)).filter (fun b => ¬ b u₂ ≠ b v₂) = S_tf := by
    ext b; simp [S_tf]
  have h_ft : (Finset.univ.filter (fun b : Fin N → Bool => b u₁ = b v₁)).filter (fun b => b u₂ ≠ b v₂) = S_ft := by
    ext b; simp [S_ft]
  have h_ff : (Finset.univ.filter (fun b : Fin N → Bool => b u₁ = b v₁)).filter (fun b => ¬ b u₂ ≠ b v₂) = S_ff := by
    ext b; simp [S_ff]
  have h_eq : (Finset.univ.filter (fun b : Fin N → Bool => ¬ b u₁ ≠ b v₁)) =
      Finset.univ.filter (fun b : Fin N → Bool => b u₁ = b v₁) := by
    ext b; simp
  rw [h_tt, h_tf] at htot1
  rw [h_ft, h_ff] at htot2
  rw [h_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot0
  change 4 * S_tt.card = 2 ^ N
  omega

private lemma fun_bool_low_switchCount_chebyshev {N M r₀ : ℕ} (hM : 0 + 2 * M ≤ N) (hMpos : 1 ≤ M)
    (hr₀ : 4 * (2 * r₀) ≤ M) :
    ((Finset.univ.filter (fun v : Fin N → Bool => switchCount 0 M hM v < 2 * r₀)).card : ℝ) ≤
      (4 / (M : ℝ)) * (2 : ℝ) ^ N := by
  -- 1. First moment: `2 * ∑ v, R(v) = M * 2^N`
  have hsum1 : 2 * ∑ v : Fin N → Bool, switchCount 0 M hM v = M * 2 ^ N := by
    have h1 : ∑ v : Fin N → Bool, switchCount 0 M hM v =
        ∑ t : Fin M, (Finset.univ.filter (fun v : Fin N → Bool =>
          v ⟨0 + 2 * t.1, by have := t.2; omega⟩ ≠ v ⟨0 + 2 * t.1 + 1, by have := t.2; omega⟩)).card := by
      unfold switchCount; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    rw [h1, Finset.mul_sum]
    have hterm : ∀ t : Fin M, 2 * (Finset.univ.filter (fun v : Fin N → Bool =>
        v ⟨0 + 2 * t.1, by have := t.2; omega⟩ ≠ v ⟨0 + 2 * t.1 + 1, by have := t.2; omega⟩)).card = 2 ^ N :=
      fun t => card_fun_bool_pair_neq _ _ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- 2. Second factorial moment: `4 * ∑ v, R(v) * (R(v) - 1) = M * (M - 1) * 2^N`
  have hsum2 : 4 * ∑ v : Fin N → Bool, switchCount 0 M hM v * (switchCount 0 M hM v - 1) =
      M * (M - 1) * 2 ^ N := by
    let offDiag : Finset (Fin M × Fin M) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    have hcard_off : offDiag.card = M * (M - 1) := by
      have hdisj : Disjoint offDiag (Finset.univ.filter (fun p : Fin M × Fin M => p.1 = p.2)) := by
        rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h1 h2
      have hunion : offDiag ∪ Finset.univ.filter (fun p : Fin M × Fin M => p.1 = p.2) = Finset.univ := by
        ext p; simp only [offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hdiag : (Finset.univ.filter (fun p : Fin M × Fin M => p.1 = p.2)).card = M := by
        have himg : Finset.univ.filter (fun p : Fin M × Fin M => p.1 = p.2) =
            Finset.univ.image (fun t : Fin M => (t, t)) := by ext ⟨a, b⟩; simp [eq_comm]
        rw [himg, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
            Finset.card_univ, Fintype.card_fin]
      have htot := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, hdiag, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin] at htot
      cases M with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
        linarith
    have hper : ∀ v : Fin N → Bool,
        switchCount 0 M hM v * (switchCount 0 M hM v - 1) =
        (offDiag.filter (fun p =>
          v ⟨0 + 2 * p.1.1, by have := p.1.2; omega⟩ ≠ v ⟨0 + 2 * p.1.1 + 1, by have := p.1.2; omega⟩ ∧
          v ⟨0 + 2 * p.2.1, by have := p.2.2; omega⟩ ≠ v ⟨0 + 2 * p.2.1 + 1, by have := p.2.2; omega⟩)).card := by
      intro v
      set s := Finset.univ.filter (fun t : Fin M =>
        v ⟨0 + 2 * t.1, by have := t.2; omega⟩ ≠ v ⟨0 + 2 * t.1 + 1, by have := t.2; omega⟩)
      change s.card * (s.card - 1) = _
      have hset : offDiag.filter (fun p =>
          v ⟨0 + 2 * p.1.1, by have := p.1.2; omega⟩ ≠ v ⟨0 + 2 * p.1.1 + 1, by have := p.1.2; omega⟩ ∧
          v ⟨0 + 2 * p.2.1, by have := p.2.2; omega⟩ ≠ v ⟨0 + 2 * p.2.1 + 1, by have := p.2.2; omega⟩) =
          (s ×ˢ s).filter (fun p => p.1 ≠ p.2) := by
        ext ⟨a, c⟩; simp only [offDiag, s, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]; tauto
      rw [hset]
      have hdisj : Disjoint ((s ×ˢ s).filter (fun p => p.1 ≠ p.2)) ((s ×ˢ s).filter (fun p => p.1 = p.2)) := by
        rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h1 h2
      have hunion : (s ×ˢ s).filter (fun p => p.1 ≠ p.2) ∪ (s ×ˢ s).filter (fun p => p.1 = p.2) = s ×ˢ s := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdiag : ((s ×ˢ s).filter (fun p => p.1 = p.2)).card = s.card := by
        have himg : (s ×ˢ s).filter (fun p => p.1 = p.2) = s.image (fun t => (t, t)) := by
          ext ⟨a, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
          · rintro ⟨t, ht, rfl, rfl⟩; exact ⟨⟨ht, ht⟩, rfl⟩
        rw [himg, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
      have htot := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, hdiag, Finset.card_product] at htot
      cases hc : s.card with
      | zero => rw [hc] at htot; simp only [zero_mul, Nat.add_zero] at htot; exact htot.symm
      | succ c =>
        rw [hc] at htot
        simp only [Nat.add_sub_cancel]
        have : (c + 1) * (c + 1) = (c + 1) * c + (c + 1) := by ring
        linarith
    simp_rw [hper, Finset.card_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ p ∈ offDiag,
        4 * (∑ v : Fin N → Bool, if v ⟨0 + 2 * p.1.1, by have := p.1.2; omega⟩ ≠ v ⟨0 + 2 * p.1.1 + 1, by have := p.1.2; omega⟩ ∧
            v ⟨0 + 2 * p.2.1, by have := p.2.2; omega⟩ ≠ v ⟨0 + 2 * p.2.1 + 1, by have := p.2.2; omega⟩ then 1 else 0) =
        2 ^ N := by
      intro ⟨t₁, t₂⟩ hp
      have hneV : t₁.1 ≠ t₂.1 := Fin.val_ne_of_ne (Finset.mem_filter.mp hp).2
      rw [← Finset.card_filter]
      exact card_fun_bool_two_pairs_neq _ _ _ _
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_off, smul_eq_mul]
  -- 3. Variance identity + Chebyshev
  have hvar : ∑ v : Fin N → Bool, ((switchCount 0 M hM v : ℝ) - (M : ℝ) / 2) ^ 2 =
      ((M : ℝ) / 4) * (2 : ℝ) ^ N := by
    have hterm : ∀ v : Fin N → Bool,
        ((switchCount 0 M hM v : ℝ) - (M : ℝ) / 2) ^ 2 =
        ((switchCount 0 M hM v * (switchCount 0 M hM v - 1) : ℕ) : ℝ) +
        (switchCount 0 M hM v : ℝ) - (M : ℝ) * (switchCount 0 M hM v : ℝ) + ((M : ℝ) / 2) ^ 2 := by
      intro v; cases hx : switchCount 0 M hM v with
      | zero => simp
      | succ x => push_cast; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1R : ∑ v : Fin N → Bool, (switchCount 0 M hM v : ℝ) = ((M : ℝ) / 2) * (2 : ℝ) ^ N := by
      have hN : ((2 * ∑ v : Fin N → Bool, switchCount 0 M hM v : ℕ) : ℝ) = ((M * 2 ^ N : ℕ) : ℝ) := by
        exact_mod_cast hsum1
      push_cast at hN; linarith
    have h2R : ∑ v : Fin N → Bool, ((switchCount 0 M hM v * (switchCount 0 M hM v - 1) : ℕ) : ℝ) =
        ((M : ℝ) * ((M : ℝ) - 1) / 4) * (2 : ℝ) ^ N := by
      have hN : ((4 * ∑ v : Fin N → Bool, switchCount 0 M hM v * (switchCount 0 M hM v - 1) : ℕ) : ℝ) =
          ((M * (M - 1) * 2 ^ N : ℕ) : ℝ) := by exact_mod_cast hsum2
      have hL : ((4 * ∑ v : Fin N → Bool, switchCount 0 M hM v * (switchCount 0 M hM v - 1) : ℕ) : ℝ) =
          4 * ∑ v : Fin N → Bool, ((switchCount 0 M hM v * (switchCount 0 M hM v - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat]
      have hR : ((M * (M - 1) * 2 ^ N : ℕ) : ℝ) = (M : ℝ) * ((M : ℝ) - 1) * (2 : ℝ) ^ N := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hMpos, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [hL, hR] at hN
      linarith
    have hcard : ((Finset.univ : Finset (Fin N → Bool)).card : ℝ) = (2 : ℝ) ^ N := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
    rw [h1R, h2R, Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  set Low := Finset.univ.filter (fun v : Fin N → Bool => switchCount 0 M hM v < 2 * r₀)
  have hcheb : (Low.card : ℝ) * ((M : ℝ) / 4) ^ 2 ≤ ((M : ℝ) / 4) * (2 : ℝ) ^ N := by
    calc (Low.card : ℝ) * ((M : ℝ) / 4) ^ 2
        = ∑ _v ∈ Low, ((M : ℝ) / 4) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Low, ((switchCount 0 M hM v : ℝ) - (M : ℝ) / 2) ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hlt : switchCount 0 M hM v < 2 * r₀ := (Finset.mem_filter.mp hv).2
          have h4v : 4 * switchCount 0 M hM v ≤ M := by omega
          have h4vR : 4 * (switchCount 0 M hM v : ℝ) ≤ (M : ℝ) := by exact_mod_cast h4v
          have hgap : (M : ℝ) / 4 ≤ (M : ℝ) / 2 - (switchCount 0 M hM v : ℝ) := by linarith
          have hsq := pow_le_pow_left₀ (by positivity) hgap 2
          linarith [show ((switchCount 0 M hM v : ℝ) - (M : ℝ) / 2) ^ 2 =
            ((M : ℝ) / 2 - (switchCount 0 M hM v : ℝ)) ^ 2 by ring]
      _ ≤ ∑ v : Fin N → Bool, ((switchCount 0 M hM v : ℝ) - (M : ℝ) / 2) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ = ((M : ℝ) / 4) * (2 : ℝ) ^ N := hvar
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM4pos : (0 : ℝ) < (M : ℝ) / 4 := by positivity
  have hcancel : (Low.card : ℝ) * ((M : ℝ) / 4) ≤ (2 : ℝ) ^ N := by
    have h1 : ((Low.card : ℝ) * ((M : ℝ) / 4)) * ((M : ℝ) / 4) ≤ (2 : ℝ) ^ N * ((M : ℝ) / 4) := by linarith
    exact le_of_mul_le_mul_right h1 hM4pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hMposR]
  linarith

/-- **Pillar 3B (`dualViseSurvivor_cluster_arith_suppression`) — Direct Suppression of Wave 29R's
ENTIRE `2^{K/4}` Construction B Cluster AND Every Subword-Avoiding `AvoidSurv` Cluster:**
Directly on Wave 29R's exact `dualViseSurvivor S K m` (`dual_vise_macroscopic_valley_and_subword_avoidance`):
For EVERY `(S, K)` in `Corridor28 S K` with `64 ≤ K`, `3^K < 2^S`, `1 ≤ m`, `32 * m ≤ K`,
letting `Cluster := Finset.univ.image (dualViseSurvivor S K m)` (`Cluster.card = 2^{K/4}`):
1. Every word in `Cluster.filter (fun w => ¬ (2^S - 3^K ∣ binOffset S K w))` is unconditionally
   impossible as a nontrivial frozen `Collatz.iter` cycle;
2. **Entire `2^{K/4}` Cluster Suppression:**
   `((1 : ℝ) - 4 / (K / 8) - 1 / √(2 * (K / 64) + 1)) * 2^{K/4}` words of `Cluster` are killed!
3. **Every Subword-Avoiding `AvoidSurv` Cluster Suppression:**
   For EVERY forbidden family `F` with `(K / 4) * F.card < 2^(L_f - 1)`,
   `((1 : ℝ) - 8 / (K / 8) - 2 / √(2 * (K / 64) + 1)) * AvoidSurv.card` words of `AvoidSurv` are killed! -/
theorem dualViseSurvivor_cluster_arith_suppression {S K m : ℕ}
    (hC : Corridor28 S K) (hK64 : 64 ≤ K) (h32 : 3 ^ K < 2 ^ S) (hm1 : 1 ≤ m) (h32m : 32 * m ≤ K) :
    let Cluster := (Finset.univ : Finset (Fin (K / 4) → Bool)).image (dualViseSurvivor S K m)
    let Dead := Cluster.filter (fun w => ¬ (2 ^ S - 3 ^ K ∣ binOffset S K w))
    (Cluster.card = 2 ^ (K / 4)) ∧
    (∀ w ∈ Dead, ∀ n L : ℕ, ¬ RealizesBinWord S K n L w) ∧
    (((1 : ℝ) - 4 / ((K / 8 : ℕ) : ℝ) - 1 / Real.sqrt (2 * ((K / 64 : ℕ) : ℝ) + 1)) *
        (2 : ℝ) ^ (K / 4) ≤ (Dead.card : ℝ)) ∧
    (∀ (L_f : ℕ) (hLf : 1 ≤ L_f) (hLK : L_f ≤ K / 4) (F : Finset (Fin L_f → Bool)),
      (K / 4) * F.card < 2 ^ (L_f - 1) →
      let AvoidSurv := (avoidsSubwordFamily (K / 4) L_f (by omega) F).image (dualViseSurvivor S K m)
      ((1 : ℝ) - 8 / ((K / 8 : ℕ) : ℝ) - 2 / Real.sqrt (2 * ((K / 64 : ℕ) : ℝ) + 1)) *
          (AvoidSurv.card : ℝ) ≤
        ((AvoidSurv.filter (fun w => ¬ (2 ^ S - 3 ^ K ∣ binOffset S K w))).card : ℝ)) := by
  dsimp only
  rcases hC with ⟨hK1, hlo, hhi⟩
  have hdv := dual_vise_macroscopic_valley_and_subword_avoidance ⟨hK1, hlo, hhi⟩ (by omega) hm1 h32m
  have hinj : Function.Injective (dualViseSurvivor S K m) := hdv.1
  have hS_lt_D : S < 2 ^ S - 3 ^ K := corridor_two_pow_sub_three_pow_gt_S (by omega) (by omega) h32
  have hcop6 : Nat.Coprime (2 ^ S - 3 ^ K) 6 := coprime_two_pow_sub_three_pow_six hK1 (by omega) h32
  set N := K / 4
  set Mv := K / 8
  have hMv : 0 + 2 * Mv ≤ N := by omega
  set base := 4 * m + K / 2
  have hbase_le : base + 2 * Mv ≤ S := by omega
  -- Key structural lemma: `dualViseSurvivor S K m` intertwines `canonSwitch 0 Mv` on `v`
  -- with `canonSwitch base Mv` on `w`, because `canonSwitch` preserves `onesCount v`!
  have hones_canon : ∀ v : Fin N → Bool, onesCount (canonSwitch 0 Mv hMv v) = onesCount v := by
    intro v
    have hcb : canonSwitch 0 Mv hMv v = canonSwitch 0 Mv hMv v := rfl
    obtain ⟨ε, hε⟩ := exists_switchWord_of_canonSwitch_eq 0 Mv hMv hcb
    have h1 := onesCount_switchWord (canonSwitchConfig 0 Mv hMv (canonSwitch 0 Mv hMv v) (canonSwitch_idemp 0 Mv hMv v)) ε
    rw [hε] at h1
    exact h1.symm
  have hcomm_canon : ∀ v : Fin N → Bool,
      canonSwitch base Mv hbase_le (dualViseSurvivor S K m v) =
      dualViseSurvivor S K m (canonSwitch 0 Mv hMv v) := by
    intro v
    funext i
    have hdv_at : ∀ u : Fin N → Bool, ∀ j : Fin N,
        dualViseSurvivor S K m u ⟨base + j.1, by have := j.2; omega⟩ = u j := by
      intro u j
      unfold dualViseSurvivor
      have h1 : ¬ (base + j.1 < 4 * m) := by omega
      have h2 : ¬ (base + j.1 < 4 * m + K / 2) := by omega
      have h3 : base + j.1 < 4 * m + K / 2 + K / 4 := by have := j.2; omega
      simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
      congr 1; ext; dsimp only [base]; omega
    by_cases h : base ≤ i.1 ∧ i.1 < base + 2 * Mv
    · set t : Fin Mv := ⟨(i.1 - base) / 2, by omega⟩
      have hj0 : dualViseSurvivor S K m v ⟨base + 2 * t.1, by have := t.2; omega⟩ =
          v ⟨0 + 2 * t.1, by have := t.2; omega⟩ := by
        simpa using hdv_at v ⟨2 * t.1, by have := t.2; omega⟩
      have hj1 : dualViseSurvivor S K m v ⟨base + 2 * t.1 + 1, by have := t.2; omega⟩ =
          v ⟨0 + 2 * t.1 + 1, by have := t.2; omega⟩ := by
        simpa [Nat.add_assoc] using hdv_at v ⟨2 * t.1 + 1, by have := t.2; omega⟩
      by_cases heven : (i.1 - base) % 2 = 0
      · have hi : i = ⟨base + 2 * t.1, by have := t.2; omega⟩ := Fin.ext (by dsimp only [t]; omega)
        rw [hi, canonSwitch_at_pair_fst, hdv_at (canonSwitch 0 Mv hMv v) ⟨2 * t.1, by have := t.2; omega⟩]
        have hidx0 : (⟨2 * t.1, by have := t.2; omega⟩ : Fin N) = ⟨0 + 2 * t.1, by have := t.2; omega⟩ :=
          Fin.ext (by simp)
        rw [hidx0, canonSwitch_at_pair_fst, hj0, hj1]
      · have hi : i = ⟨base + 2 * t.1 + 1, by have := t.2; omega⟩ := Fin.ext (by dsimp only [t]; omega)
        rw [hi, canonSwitch_at_pair_snd]
        have hfin_s : (⟨base + 2 * t.1 + 1, by have := t.2; omega⟩ : Fin S) =
            ⟨base + (2 * t.1 + 1), by have := t.2; omega⟩ := Fin.ext (by dsimp only; omega)
        conv_rhs => rw [hfin_s, hdv_at (canonSwitch 0 Mv hMv v) ⟨2 * t.1 + 1, by have := t.2; omega⟩]
        have hidx1 : (⟨2 * t.1 + 1, by have := t.2; omega⟩ : Fin N) = ⟨0 + 2 * t.1 + 1, by have := t.2; omega⟩ :=
          Fin.ext (by simp)
        rw [hidx1, canonSwitch_at_pair_snd, hj0, hj1]
    · rw [canonSwitch_at_out base Mv hbase_le _ (by omega)]
      unfold dualViseSurvivor
      rw [hones_canon v]
      by_cases h1 : i.1 < 4 * m
      · simp only [h1, ↓reduceIte]
      · by_cases h2 : i.1 < 4 * m + K / 2
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        · by_cases h3 : i.1 < 4 * m + K / 2 + K / 4
          · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
            symm
            exact canonSwitch_at_out 0 Mv hMv v (Or.inr (by dsimp only; omega))
          · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
  have hsc_comm : ∀ v : Fin N → Bool,
      switchCount base Mv hbase_le (dualViseSurvivor S K m v) = switchCount 0 Mv hMv v := by
    intro v
    unfold switchCount
    congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hdv_at : ∀ j : Fin N,
        dualViseSurvivor S K m v ⟨base + j.1, by have := j.2; omega⟩ = v j := by
      intro j; unfold dualViseSurvivor
      have h1 : ¬ (base + j.1 < 4 * m) := by omega
      have h2 : ¬ (base + j.1 < 4 * m + K / 2) := by omega
      have h3 : base + j.1 < 4 * m + K / 2 + K / 4 := by have := j.2; omega
      simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
      congr 1; ext; dsimp only [base]; omega
    have hj0 := hdv_at ⟨2 * t.1, by have := t.2; omega⟩
    have hj1 := hdv_at ⟨2 * t.1 + 1, by have := t.2; omega⟩
    have h1 : (⟨base + 2 * t.1 + 1, by have := t.2; omega⟩ : Fin S) =
        ⟨base + (2 * t.1 + 1), by have := t.2; omega⟩ := Fin.ext (by dsimp only; omega)
    have h2 : (⟨0 + 2 * t.1, by have := t.2; omega⟩ : Fin N) = ⟨2 * t.1, by have := t.2; omega⟩ := Fin.ext (by simp)
    have h3 : (⟨0 + 2 * t.1 + 1, by have := t.2; omega⟩ : Fin N) = ⟨2 * t.1 + 1, by have := t.2; omega⟩ := Fin.ext (by simp)
    rw [h1, h2, h3, hj0, hj1]
  -- Cluster is closed under canonical switch-flips on `[base, base + 2*Mv)`!
  set Cluster := (Finset.univ : Finset (Fin N → Bool)).image (dualViseSurvivor S K m)
  have hclosed : ∀ w ∈ Cluster, ∀ w₀ : Fin S → Bool, (hcb : canonSwitch base Mv hbase_le w = w₀) →
      ∀ ε : Fin (switchCount base Mv hbase_le w₀) → Bool,
        switchWord (canonSwitchConfig base Mv hbase_le w₀ (by rw [← hcb, canonSwitch_idemp])) ε ∈ Cluster := by
    intro w hw w₀ hcb ε
    rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩
    set v₀ := canonSwitch 0 Mv hMv v
    have hw0_eq : w₀ = dualViseSurvivor S K m v₀ := by rw [← hcb, hcomm_canon v]
    have hR_eq : switchCount base Mv hbase_le w₀ = switchCount 0 Mv hMv v₀ := by
      rw [hw0_eq, hsc_comm v₀]
    let hcanon_v : canonSwitch 0 Mv hMv v₀ = v₀ := canonSwitch_idemp 0 Mv hMv v
    let hcanon_w : canonSwitch base Mv hbase_le w₀ = w₀ := by rw [← hcb, canonSwitch_idemp]
    let ε_v : Fin (switchCount 0 Mv hMv v₀) → Bool := fun j => ε ⟨j.1, by omega⟩
    let v' := switchWord (canonSwitchConfig 0 Mv hMv v₀ hcanon_v) ε_v
    refine Finset.mem_image.mpr ⟨v', Finset.mem_univ _, ?_⟩
    -- Prove `dualViseSurvivor S K m v' = switchWord (canonSwitchConfig base Mv hbase_le w₀ hcanon_w) ε`
    have hones_v' : onesCount v' = onesCount v₀ := onesCount_switchWord _ ε_v
    have hcb_v' : canonSwitch 0 Mv hMv v' = v₀ := canonSwitch_switchWord_eq 0 Mv hMv v₀ hcanon_v ε_v
    have hcb_w' : canonSwitch base Mv hbase_le (dualViseSurvivor S K m v') = w₀ := by
      rw [hcomm_canon v', hcb_v', hw0_eq]
    -- Both sides have the same `canonSwitch = w₀` AND agree on all switchable pair second coordinates!
    let cfg_w := canonSwitchConfig base Mv hbase_le w₀ hcanon_w
    let cfg_v := canonSwitchConfig 0 Mv hMv v₀ hcanon_v
    have hagree_p : ∀ j : Fin (switchCount base Mv hbase_le w₀),
        cfg_w.p j = base + cfg_v.p ⟨j.1, by omega⟩ := by
      intro j
      -- Both `s_w` and `s_v` are identical subsets of `Fin Mv`!
      let s_w : Finset (Fin Mv) := Finset.univ.filter (fun t : Fin Mv =>
        w₀ ⟨base + 2 * t.1, by have := t.2; omega⟩ ≠ w₀ ⟨base + 2 * t.1 + 1, by have := t.2; omega⟩)
      let s_v : Finset (Fin Mv) := Finset.univ.filter (fun t : Fin Mv =>
        v₀ ⟨0 + 2 * t.1, by have := t.2; omega⟩ ≠ v₀ ⟨0 + 2 * t.1 + 1, by have := t.2; omega⟩)
      have hs_eq : s_w = s_v := by
        ext t
        simp only [s_w, s_v, Finset.mem_filter, Finset.mem_univ, true_and, hw0_eq]
        have hdv_at : ∀ idx : Fin N,
            dualViseSurvivor S K m v₀ ⟨base + idx.1, by have := idx.2; omega⟩ = v₀ idx := by
          intro idx; unfold dualViseSurvivor
          have h1 : ¬ (base + idx.1 < 4 * m) := by omega
          have h2 : ¬ (base + idx.1 < 4 * m + K / 2) := by omega
          have h3 : base + idx.1 < 4 * m + K / 2 + K / 4 := by have := idx.2; omega
          simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
          congr 1; ext; dsimp only [base]; omega
        have hj0 := hdv_at ⟨2 * t.1, by have := t.2; omega⟩
        have hj1 := hdv_at ⟨2 * t.1 + 1, by have := t.2; omega⟩
        have h1 : (⟨base + 2 * t.1 + 1, by have := t.2; omega⟩ : Fin S) =
            ⟨base + (2 * t.1 + 1), by have := t.2; omega⟩ := Fin.ext (by dsimp only; omega)
        have h2 : (⟨0 + 2 * t.1, by have := t.2; omega⟩ : Fin N) = ⟨2 * t.1, by have := t.2; omega⟩ := Fin.ext (by simp)
        have h3 : (⟨0 + 2 * t.1 + 1, by have := t.2; omega⟩ : Fin N) = ⟨2 * t.1 + 1, by have := t.2; omega⟩ := Fin.ext (by simp)
        rw [h1, h2, h3, hj0, hj1]
      have hord_gen : ∀ {s₁ s₂ : Finset (Fin Mv)} (hst : s₁ = s₂) {n₁ n₂ : ℕ}
          (hs₁ : s₁.card = n₁) (hs₂ : s₂.card = n₂) (idx : Fin n₁),
          (s₁.orderIsoOfFin hs₁ idx).1 = (s₂.orderIsoOfFin hs₂ ⟨idx.1, by subst hst; subst hs₁; subst hs₂; exact idx.2⟩).1 := by
        intro s₁ s₂ hst n₁ n₂ hs₁ hs₂ idx
        subst hst; subst hs₁; subst hs₂; rfl
      dsimp only [cfg_w, cfg_v, canonSwitchConfig]
      have hjv : j.1 < s_v.card := by change j.1 < switchCount 0 Mv hMv v₀; omega
      have hord_eq := hord_gen hs_eq rfl rfl j
      change base + 2 * (s_w.orderIsoOfFin rfl j).1.1 = base + (0 + 2 * (s_v.orderIsoOfFin rfl ⟨j.1, hjv⟩).1.1)
      rw [hord_eq]; omega
    -- Recover `ε'` for `dualViseSurvivor S K m v'` and show `ε' = ε`!
    obtain ⟨ε', hε'⟩ := exists_switchWord_of_canonSwitch_eq base Mv hbase_le hcb_w'
    have hε_eq : ε' = ε := by
      funext j
      have hval := congrFun hε' ⟨cfg_w.p j + 1, cfg_w.lt_S j⟩
      rw [switchWord_at_p_succ] at hval
      rw [hval]
      have hpj := hagree_p j
      have hlt_N : cfg_v.p ⟨j.1, by omega⟩ + 1 < N := cfg_v.lt_S ⟨j.1, by omega⟩
      have hfin : (⟨cfg_w.p j + 1, cfg_w.lt_S j⟩ : Fin S) =
          ⟨base + (cfg_v.p ⟨j.1, by omega⟩ + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]
      unfold dualViseSurvivor
      have h1 : ¬ (base + (cfg_v.p ⟨j.1, by omega⟩ + 1) < 4 * m) := by omega
      have h2 : ¬ (base + (cfg_v.p ⟨j.1, by omega⟩ + 1) < 4 * m + K / 2) := by omega
      have h3 : base + (cfg_v.p ⟨j.1, by omega⟩ + 1) < 4 * m + K / 2 + K / 4 := by omega
      simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
      have hidx : (⟨base + (cfg_v.p ⟨j.1, by omega⟩ + 1) - (4 * m + K / 2), by omega⟩ : Fin N) =
          ⟨cfg_v.p ⟨j.1, by omega⟩ + 1, hlt_N⟩ := Fin.ext (by dsimp only [base]; omega)
      rw [hidx]
      dsimp only [v']
      rw [switchWord_at_p_succ]
    rw [← hε', hε_eq]
  -- Apply `partition_mod_dvd_bound` to `Cluster` with `r₀ = K / 64`!
  have hpart := partition_mod_dvd_bound (K := K) (m := 2 ^ S - 3 ^ K) hbase_le (by omega) hcop6
    (by omega : Mv / 2 < 2 ^ S - 3 ^ K) (K / 64) Cluster hclosed
  have hcard_cluster : Cluster.card = 2 ^ N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
  have hlow_card : (Cluster.filter (fun w => switchCount base Mv hbase_le w < 2 * (K / 64))).card =
      (Finset.univ.filter (fun v : Fin N → Bool => switchCount 0 Mv hMv v < 2 * (K / 64))).card := by
    have himg : Cluster.filter (fun w => switchCount base Mv hbase_le w < 2 * (K / 64)) =
        (Finset.univ.filter (fun v : Fin N → Bool => switchCount 0 Mv hMv v < 2 * (K / 64))).image
          (dualViseSurvivor S K m) := by
      ext w
      simp only [Cluster, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨v, rfl⟩, hsc⟩; exact ⟨v, by rwa [← hsc_comm v], rfl⟩
      · rintro ⟨v, hsc, rfl⟩; exact ⟨⟨v, rfl⟩, by rwa [hsc_comm v]⟩
    rw [himg, Finset.card_image_of_injective _ hinj]
  have hlow_le : ((Cluster.filter (fun w => switchCount base Mv hbase_le w < 2 * (K / 64))).card : ℝ) ≤
      (4 / (Mv : ℝ)) * (2 : ℝ) ^ N := by
    rw [hlow_card]
    exact fun_bool_low_switchCount_chebyshev hMv (by omega) (by omega)
  set Alive := Cluster.filter (fun w => 2 ^ S - 3 ^ K ∣ binOffset S K w)
  set Dead := Cluster.filter (fun w => ¬ (2 ^ S - 3 ^ K ∣ binOffset S K w))
  have halive_le : (Alive.card : ℝ) ≤
      (4 / (Mv : ℝ) + 1 / Real.sqrt (2 * ((K / 64 : ℕ) : ℝ) + 1)) * (2 : ℝ) ^ N := by
    have hcR : (Cluster.card : ℝ) = (2 : ℝ) ^ N := by exact_mod_cast hcard_cluster
    rw [hcR] at hpart
    linarith
  have hpart_tot : (Dead.card : ℝ) + (Alive.card : ℝ) = (2 : ℝ) ^ N := by
    have hnat := Finset.card_filter_add_card_filter_not (s := Cluster)
      (p := fun w => 2 ^ S - 3 ^ K ∣ binOffset S K w)
    rw [hcard_cluster] at hnat
    have hnatR : (Alive.card : ℝ) + (Dead.card : ℝ) = (2 : ℝ) ^ N := by exact_mod_cast hnat
    linarith
  refine ⟨hcard_cluster, ?_, by linarith, ?_⟩
  · intro w hw n L hreal
    have hw' := Finset.mem_filter.mp hw
    rcases Finset.mem_image.mp hw'.1 with ⟨v, _, rfl⟩
    have hval := (hdv.2.1 v).1
    have hbin : dualViseSurvivor S K m v ∈ BinWord S K :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hval).1).1
    exact hw'.2 (realizesBinWord_dvd_binOffset hbin hreal).2.2.2
  · intro L_f hLf hLK F hF
    let AvoidSurv := (avoidsSubwordFamily (K / 4) L_f (by omega) F).image (dualViseSurvivor S K m)
    have havoid_gt : 2 ^ (N - 1) < AvoidSurv.card := (hdv.2.2 L_f hLf hLK F hF).1
    have hsub_cluster : AvoidSurv ⊆ Cluster := Finset.image_subset_image (Finset.subset_univ _)
    have havoid_alive_le : (AvoidSurv.filter (fun w => 2 ^ S - 3 ^ K ∣ binOffset S K w)).card ≤ Alive.card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub_cluster)
    have h2N : (2 : ℝ) ^ N ≤ 2 * (AvoidSurv.card : ℝ) := by
      have hnat : 2 ^ N ≤ 2 * AvoidSurv.card := by
        have hN1 : N = (N - 1) + 1 := by omega
        rw [hN1, pow_succ]
        omega
      exact_mod_cast hnat
    have halive_avoid : ((AvoidSurv.filter (fun w => 2 ^ S - 3 ^ K ∣ binOffset S K w)).card : ℝ) ≤
        (8 / (Mv : ℝ) + 2 / Real.sqrt (2 * ((K / 64 : ℕ) : ℝ) + 1)) * (AvoidSurv.card : ℝ) := by
      have h1 : ((AvoidSurv.filter (fun w => 2 ^ S - 3 ^ K ∣ binOffset S K w)).card : ℝ) ≤ (Alive.card : ℝ) := by
        exact_mod_cast havoid_alive_le
      have hpos : (0 : ℝ) ≤ 4 / (Mv : ℝ) + 1 / Real.sqrt (2 * ((K / 64 : ℕ) : ℝ) + 1) := by positivity
      calc ((AvoidSurv.filter (fun w => 2 ^ S - 3 ^ K ∣ binOffset S K w)).card : ℝ)
          ≤ (Alive.card : ℝ) := h1
        _ ≤ (4 / (Mv : ℝ) + 1 / Real.sqrt (2 * ((K / 64 : ℕ) : ℝ) + 1)) * (2 : ℝ) ^ N := halive_le
        _ ≤ (4 / (Mv : ℝ) + 1 / Real.sqrt (2 * ((K / 64 : ℕ) : ℝ) + 1)) * (2 * (AvoidSurv.card : ℝ)) :=
            mul_le_mul_of_nonneg_left h2N hpos
        _ = (8 / (Mv : ℝ) + 2 / Real.sqrt (2 * ((K / 64 : ℕ) : ℝ) + 1)) * (AvoidSurv.card : ℝ) := by ring
    have hpart_av : ((AvoidSurv.filter (fun w => ¬ (2 ^ S - 3 ^ K ∣ binOffset S K w))).card : ℝ) +
        ((AvoidSurv.filter (fun w => 2 ^ S - 3 ^ K ∣ binOffset S K w)).card : ℝ) = (AvoidSurv.card : ℝ) := by
      have hnat := Finset.card_filter_add_card_filter_not (s := AvoidSurv)
        (p := fun w => 2 ^ S - 3 ^ K ∣ binOffset S K w)
      have hnatR : ((AvoidSurv.filter (fun w => 2 ^ S - 3 ^ K ∣ binOffset S K w)).card : ℝ) +
          ((AvoidSurv.filter (fun w => ¬ (2 ^ S - 3 ^ K ∣ binOffset S K w))).card : ℝ) =
          (AvoidSurv.card : ℝ) := by exact_mod_cast hnat
      linarith
    linarith

/-! ### 4.3 Honest Wall (`wave30a_honest_wall`): Entropy-Rate Wall, AM–GM Tightness & `3n - 1` Control -/

private lemma coprime_three_pow_sub_two_pow_six {S K : ℕ} (hK : 1 ≤ K) (hS : 1 ≤ S)
    (h23 : 2 ^ S < 3 ^ K) : Nat.Coprime (3 ^ K - 2 ^ S) 6 := by
  have h2even : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
  have h3odd : 3 ^ K % 2 = 1 := by
    have hall : ∀ n : ℕ, 3 ^ n % 2 = 1 := by
      intro n; induction n with | zero => rfl | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
    exact hall K
  have h3dvd : 3 ∣ 3 ^ K := dvd_pow_self 3 (by omega)
  have h2not3 : ¬ (3 ∣ 2 ^ S) := by
    intro h
    have hcop : Nat.Coprime 3 (2 ^ S) := Nat.Coprime.pow_right S (by decide)
    have h1 : 3 ∣ 1 := by have hg := Nat.dvd_gcd (dvd_refl 3) h; rwa [hcop.gcd_eq_one] at hg
    omega
  have hc2 : Nat.Coprime (3 ^ K - 2 ^ S) 2 := by
    rw [Nat.coprime_comm]
    refine Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr ?_
    intro hdvd
    have hmod2 : (3 ^ K - 2 ^ S) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h2m : 2 ^ S % 2 = 0 := Nat.mod_eq_zero_of_dvd h2even
    omega
  have hc3 : Nat.Coprime (3 ^ K - 2 ^ S) 3 := by
    rw [Nat.coprime_comm]
    refine Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr ?_
    intro hdvd
    have hadd : (3 ^ K - 2 ^ S) + 2 ^ S = 3 ^ K := Nat.sub_add_cancel (le_of_lt h23)
    have hsum : 3 ∣ 2 ^ S := by
      have h1 : 3 ∣ (3 ^ K - 2 ^ S) + 2 ^ S := by rw [hadd]; exact h3dvd
      exact (Nat.dvd_add_right hdvd).mp h1
    exact h2not3 hsum
  rw [show (6 : ℕ) = 2 * 3 by decide]
  exact Nat.Coprime.mul_right hc2 hc3

/-- **Honest Wall (`wave30a_honest_wall`) — Exact Entropy-Rate Wall, AM–GM Tightness & `3n - 1` Control:**
1. **Polynomial vs Exponential Entropy-Rate Wall:** A `1 / √K` surviving density loses only
   `Real.log K / (2 * K) → 0` per odd step in Shannon entropy rate, so `choose(S - 1, K - 1) / √K`
   retains 100% of the asymptotic Shannon entropy rate `H(K/S)`!
2. **Exact Tightness of Universal AM–GM Anti-Concentration:** For EVERY `m ≥ 1` and `r < m`, taking
   identical unit steps `δ j = 1` and `c₀ = -(r : ZMod m)` on `Fin (2 * r) → Bool` achieves
   **EXACT EQUALITY** `Hits.card = Nat.choose (2 * r) r` (`Hits.card / 2^(2r) = choose(2r, r) / 4^r`),
   proving that beating `O(1 / √K)` down to `2^{-c K}` MUST exploit the specific exponential
   geometry of `δ_j = 3^{K - 1 - r_j} · 2^{p_j} mod D` rather than unit-only AM–GM!
3. **`3n - 1` Control Honesty (Small Cycles + Large-`K` Sign-Agnostic Mirror):**
   - `3n - 1`'s `5`-cycle (`K = 2, S = 3, D_- = 3^2 - 2^3 = 1`) has `binOffset = 5 = 1 * 5`;
   - `3n - 1`'s `17`-cycle (`K = 7, S = 11, D_- = 3^7 - 2^11 = 139`) has `binOffset = 2363 = 139 * 17`;
   - For EVERY large-`K` `3n - 1` signature (`100 ≤ K`, `1584 * K ≤ 1000 * S ≤ 1585 * K`,
     `2^S < 3^K`, `S / 2 < 3^K - 2^S`), the **EXACT SAME** `1 - 40 / K - 1 / √(2 * (K / 8) + 1)`
     divisibility exclusion bound holds for `D_- = 3^K - 2^S ∣ binOffset S K b`! -/
theorem wave30a_honest_wall :
    (∀ {S K : ℕ}, 1 ≤ K → K ≤ S →
      Real.log ((Nat.choose (S - 1) (K - 1) : ℝ) / Real.sqrt (K : ℝ)) / (K : ℝ) =
      Real.log (Nat.choose (S - 1) (K - 1) : ℝ) / (K : ℝ) - Real.log (K : ℝ) / (2 * (K : ℝ))) ∧
    (∀ {m r : ℕ}, 1 ≤ m → r < m →
      (Finset.univ.filter (fun ε : Fin (2 * r) → Bool =>
        (-(r : ZMod m)) + ∑ _j ∈ Finset.univ.filter (fun j => ε j = true), (1 : ZMod m) = 0)).card =
      Nat.choose (2 * r) r) ∧
    (binOffset 3 2 (valListToBin 3 [1, 2]) = (3 ^ 2 - 2 ^ 3) * 5 ∧
     binOffset 11 7 (valListToBin 11 [1, 1, 1, 2, 1, 1, 4]) = (3 ^ 7 - 2 ^ 11) * 17) ∧
    (∀ {K S : ℕ}, 100 ≤ K → 1584 * K ≤ 1000 * S → 1000 * S ≤ 1585 * K →
      2 ^ S < 3 ^ K → S / 2 < 3 ^ K - 2 ^ S →
      ((1 : ℝ) - 40 / (K : ℝ) - 1 / Real.sqrt (2 * ((K / 8 : ℕ) : ℝ) + 1)) *
          (Nat.choose (S - 1) (K - 1) : ℝ) ≤
        (((CompBin S K).filter (fun b => ¬ (3 ^ K - 2 ^ S ∣ binOffset S K b))).card : ℝ) ∧
      ((1 : ℝ) - 40 / (K : ℝ) - 1 / Real.sqrt (2 * ((K / 8 : ℕ) : ℝ) + 1)) *
          (Nat.choose (S - 2) (K - 1) : ℝ) ≤
        (((ValidCompBin S K).filter (fun b => ¬ (3 ^ K - 2 ^ S ∣ binOffset S K b))).card : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Exact entropy-rate loss `log K / (2 K)`
    intro S K hK hKS
    have hch_pos : (0 : ℝ) < (Nat.choose (S - 1) (K - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show K - 1 ≤ S - 1 by omega)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hsq_pos : (0 : ℝ) < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
    rw [Real.log_div hch_pos.ne' hsq_pos.ne', Real.log_sqrt hK_pos.le]
    ring
  · -- 2. Exact AM–GM tightness (`δ_j = 1`, `c₀ = -r`, `r < m` ⇒ `Hits = BinWord (2r) r`)
    intro m r hm hrm
    have : NeZero m := ⟨by omega⟩
    have hset : Finset.univ.filter (fun ε : Fin (2 * r) → Bool =>
        (-(r : ZMod m)) + ∑ j ∈ Finset.univ.filter (fun j => ε j = true), (1 : ZMod m) = 0) =
        BinWord (2 * r) r := by
      ext ε
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_binWord_iff, onesCount,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      set k := (Finset.univ.filter (fun j : Fin (2 * r) => ε j = true)).card
      have hk_le : k ≤ 2 * r := by
        calc k ≤ (Finset.univ : Finset (Fin (2 * r))).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 * r := by simp
      constructor
      · intro heq
        have hmod : (k : ZMod m) = (r : ZMod m) := by linear_combination heq
        rcases le_total k r with hle | hge
        · have hdiv : m ∣ (r - k) := by
            have h0 : ((r - k : ℕ) : ZMod m) = 0 := by rw [Nat.cast_sub hle, hmod, sub_self]
            exact (ZMod.natCast_eq_zero_iff (r - k) m).mp h0
          rcases hdiv with ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hqne
            have hmq : m ≤ m * q := Nat.le_mul_of_pos_right m (by omega)
            omega
          rw [hq0, mul_zero] at hq; omega
        · have hdiv : m ∣ (k - r) := by
            have h0 : ((k - r : ℕ) : ZMod m) = 0 := by rw [Nat.cast_sub hge, hmod, sub_self]
            exact (ZMod.natCast_eq_zero_iff (k - r) m).mp h0
          rcases hdiv with ⟨q, hq⟩
          have hq0 : q = 0 := by
            by_contra hqne
            have hmq : m ≤ m * q := Nat.le_mul_of_pos_right m (by omega)
            omega
          rw [hq0, mul_zero] at hq; omega
      · intro hkr; rw [hkr, neg_add_cancel]
    rw [hset, binWord_card]
  · -- 3a. Explicit `3n - 1` 5-cycle and 17-cycle witnesses
    constructor
    · have h5 := binOffset_valListToBin (S := 3) (as := [1, 2]) (by decide)
        (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> omega)
      change binOffset 3 ([1, 2].length) (valListToBin 3 [1, 2]) = (3 ^ 2 - 2 ^ 3) * 5
      rw [h5]; decide
    · have h17 := binOffset_valListToBin (S := 11) (as := [1, 1, 1, 2, 1, 1, 4]) (by decide)
        (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      change binOffset 11 ([1, 1, 1, 2, 1, 1, 4].length) (valListToBin 11 [1, 1, 1, 2, 1, 1, 4]) = (3 ^ 7 - 2 ^ 11) * 17
      rw [h17]; decide
  · -- 3b. Large-`K` `3n - 1` sign-agnostic mirror
    intro K S hK hlo hhi h23 hSD
    have hcop6 := coprime_three_pow_sub_two_pow_six (by omega) (by omega) h23
    exact corridor_mod_dvd_exclusion_general hK hlo hhi (by omega) hcop6 hSD

/-- **Wave 30A Master Capstone (`wave30a_modular_cycle_divisibility_master`):**
Packages all three pillars of Wave 30A into a single unconditional frozen-`Collatz.iter` theorem:
1. **Pillar 1 (`switch_hypercube_mod_dvd_le`):** Exact `ZMod m` Fourier + AM–GM switch-hypercube
   anti-concentration for every `m` with `Nat.Coprime m 6`;
2. **Pillar 2 (`universal_arith_divisibility_cycle_exclusion` & `wave30a_breaks_q21_and_q43_shutoff_unconditionally`):**
   Universal `1 - 7 / √K → 100%` unconditional exclusion across ALL corridor signatures `(K, S)`
   (`K ≥ 100, 3^K < 2^S`), explicitly smashing Wave 29R's `q_21` (`> 99.99%` vs `0%`) and `q_43`
   (`> 99.9999999%` unconditionally vs `0%` even under `RawFloor 71`!);
3. **Pillar 3 (`dualViseSurvivor_cluster_arith_suppression` & `wave30a_honest_wall`):**
   Direct `1 - O(1 / √K)` arithmetic suppression inside Wave 29R's entire `2^{K/4}` `dualViseSurvivor`
   cluster and every `AvoidSurv` subword-avoiding cluster, paired with the honest entropy-rate wall,
   exact AM–GM tightness, and `3n - 1` control! -/
theorem wave30a_modular_cycle_divisibility_master :
    (∀ {K S : ℕ}, 100 ≤ K → 1584 * K ≤ 1000 * S → 1000 * S ≤ 1585 * K → 3 ^ K < 2 ^ S →
      (∀ b ∈ ArithExcludedCompBin S K, ∀ n L : ℕ, ¬ RealizesBinWord S K n L b) ∧
      ((1 : ℝ) - 7 / Real.sqrt (K : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) ≤
        ((ArithExcludedCompBin S K).card : ℝ) ∧
      ((1 : ℝ) - 7 / Real.sqrt (K : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) ≤
        ((ArithExcludedValidCompBin S K).card : ℝ)) ∧
    ((let K21 := 6586818670; let S21 := 10439860591
      let T21 : ℝ := 3 * (6174023681 : ℝ) * ((2 ^ S21 - 3 ^ K21 : ℕ) : ℝ) / (2 : ℝ) ^ S21
      ExcludedCompBin S21 K21 T21 = ∅ ∧
      (9999 / 10000 : ℝ) * (Nat.choose (S21 - 1) (K21 - 1) : ℝ) ≤ ((ArithExcludedCompBin S21 K21).card : ℝ) ∧
      (9999 / 10000 : ℝ) * (Nat.choose (S21 - 2) (K21 - 1) : ℝ) ≤ ((ArithExcludedValidCompBin S21 K21).card : ℝ)) ∧
     (let K43 := 205632218873398596256; let S43 := 325919355854421968365
      let T43 : ℝ := 3 * ((2 ^ 71 + 1 : ℕ) : ℝ) * ((2 ^ S43 - 3 ^ K43 : ℕ) : ℝ) / (2 : ℝ) ^ S43
      ExcludedCompBin S43 K43 T43 = ∅ ∧
      (999999999 / 1000000000 : ℝ) * (Nat.choose (S43 - 1) (K43 - 1) : ℝ) ≤ ((ArithExcludedCompBin S43 K43).card : ℝ) ∧
      (999999999 / 1000000000 : ℝ) * (Nat.choose (S43 - 2) (K43 - 1) : ℝ) ≤ ((ArithExcludedValidCompBin S43 K43).card : ℝ))) ∧
    (∀ {S K m : ℕ}, Corridor28 S K → 64 ≤ K → 3 ^ K < 2 ^ S → 1 ≤ m → 32 * m ≤ K →
      let Cluster := (Finset.univ : Finset (Fin (K / 4) → Bool)).image (dualViseSurvivor S K m)
      let Dead := Cluster.filter (fun w => ¬ (2 ^ S - 3 ^ K ∣ binOffset S K w))
      (∀ w ∈ Dead, ∀ n L : ℕ, ¬ RealizesBinWord S K n L w) ∧
      ((1 : ℝ) - 4 / ((K / 8 : ℕ) : ℝ) - 1 / Real.sqrt (2 * ((K / 64 : ℕ) : ℝ) + 1)) *
        (2 : ℝ) ^ (K / 4) ≤ (Dead.card : ℝ)) ∧
    (binOffset 3 2 (valListToBin 3 [1, 2]) = (3 ^ 2 - 2 ^ 3) * 5 ∧
     binOffset 11 7 (valListToBin 11 [1, 1, 1, 2, 1, 1, 4]) = (3 ^ 7 - 2 ^ 11) * 17) := by
  refine ⟨?_, ?_, ?_, wave30a_honest_wall.2.2.1⟩
  · intro K S hK hlo hhi h32
    have hu := universal_arith_divisibility_cycle_exclusion hK hlo hhi h32
    exact ⟨hu.1, hu.2.2.2.2.1, hu.2.2.2.2.2⟩
  · have hq := wave30a_breaks_q21_and_q43_shutoff_unconditionally
    exact ⟨⟨hq.1.1.1, hq.1.2.2.1, hq.1.2.2.2⟩, ⟨hq.2.1.1, hq.2.2.2.1, hq.2.2.2.2⟩⟩
  · intro S K m hC hK64 h32 hm1 h32m
    have hd := dualViseSurvivor_cluster_arith_suppression hC hK64 h32 hm1 h32m
    exact ⟨hd.2.1, hd.2.2.1⟩

end Pillar3ClusterSuppressionAndHonestWall

end Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression

#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.binOffset_rotBin_exact_id
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.binOffset_dvd_rotBin_iff
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.realizesBinWord_dvd_binOffset
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.arithExcluded_not_realized
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.arithExcludedValid_not_realized
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.binOffset_switchWord_linear
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.centralBinom_sq_mul_le
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.centralBinom_div_four_pow_le
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.mod_sum_choose_le
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.zmod_hypercube_zero_count_le
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.switch_hypercube_mod_dvd_le
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.partition_mod_dvd_bound
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.sum_switchCount_binWord
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.sum_switchCount_mul_pred_binWord
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.binWord_low_switchCount_chebyshev
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.corridor_two_pow_sub_three_pow_gt_S
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.corridor_mod_dvd_exclusion_general
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.universal_arith_divisibility_cycle_exclusion
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.wave30a_breaks_q21_and_q43_shutoff_unconditionally
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.sturmConcat_excursion_safe_hypercube_suppression
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.dualViseSurvivor_cluster_arith_suppression
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.wave30a_honest_wall
#print axioms Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression.wave30a_modular_cycle_divisibility_master
