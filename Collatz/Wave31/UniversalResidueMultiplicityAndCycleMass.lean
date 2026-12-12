import Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression

/-!
# Wave 31A — Universal Modular Multiplicity (`0.000000` Cycle Entropy Rate) & Global Simultaneous Reciprocal-Mass / Gap Bound `∑ Λ_c < 3/5` Forcing `S = ⌈K log₂ 3⌉` on Frozen `Collatz.iter`

This module proves two landmark, 100% unconditional theorems anchored directly to frozen
`Collatz.iter` (`Collatz/Statement.lean`) with **zero `RawFloor`**, **zero measure theory**,
**zero Stirling**, **zero `sorry`**, and **zero custom axioms**:

1. **Pillar 1 (`Theorem A` — Universal Modular Multiplicity & Zero Cycle Entropy Rate):**
   - `binOffset_sub_twoVal_first_diff` & `binOffset_injective_on_binWord`: the exact Syracuse
     numerator `binOffset S K` is **100% injective** on `BinWord S K` via 2-adic valuation at the
     first differing bit.
   - `raney_nonpos_binOffset_le`: every Raney-nonpositive word `v ∈ BinWord S K` satisfies
     `3 * binOffset S K v ≤ K * 2^S` (pure `ℕ` proof).
   - `universal_zero_residue_card_le` & `universal_arbitrary_residue_card_le`: setting
     `D = 2^S - 3^K` and `B = (K * 2^S) / (3 * D)`, we obtain:
     - `N_0 = (ZeroResidueCompBin S K).card ≤ K * B`,
     - `∀ a, N_a = (ResidueCompBin S K a).card ≤ S * K * (B + 1)`.
   - `polynomial_cycle_survivors_all_K` & `zero_entropy_rate_cycle_survivors`: combining with
     T13 (`two_log_power_bound_nine_of_two_le` and `two_log_window_sharp_nat`), unconditionally
     `N_0 ≤ K^2 * (K^9 + 1) / 3` for ALL `2 ≤ K < S` (`3^K < 2^S`) and
     `N_0 ≤ K^2 * (82 * K + 1) / 3` for `K ≤ 10^{105}` — collapsing surviving cycle word count
     from `2^{1.5056 K}` (and Wave 29R's `2^{K/4}` `dualViseSurvivor` / `sturmConcat` clusters)
     down to `O(K^{11})`, i.e., **asymptotic Shannon entropy rate `0.000000` bits/odd-step**.
   - `wave31a_convergent_survivor_caps`: explicit unconditional polynomial survivor caps at
     `q_13`, `q_19`, `q_21`, and `q_43`.

2. **Pillar 2 (`Theorem B` — Global Simultaneous Reciprocal Mass & Logarithmic Gap Bound):**
   - `periodic_union_properties`: for ANY finite collection `C` of distinct nontrivial primitive
     positive cycles of frozen `Collatz.iter`, the union `P` of their shortcut cycle states under
     `T(x) = shortStep x` satisfies `∀ x ∈ P, 6174023680 < x`, `∀ x ∈ P, ¬ (3 ∣ x)`,
     `T` bijects `P` onto `P`, and `shortIter n` is injective on `P` for every `n`.
   - `periodic_count_step_bound`: exact shortcut counting recurrence for `X = F + g * 2^n`
     (`g ∈ {3, 4}`), `F ≤ Y < X`:
     `A(X) ≤ A(Y) + (g - 1) * ∑_{k ≤ n, 3^k (3 X + 2^n) > 3 Y 2^n} choose n k`.
   - `periodic_reciprocal_mass_lt_235`: exact 514-row pure-`ℕ` kernel certificate (`n = 0..256`,
     `g ∈ {3, 4}`, `Q = 2^{32}`, giving `≤ 9773263907 / 2^{32} < 2.28 < 2.31`) plus elementary
     geometric tail (`n ≥ 257`, `≤ 100 * (97/100)^{257} < 4/100`), proving
     `∑ x ∈ P, (1 : ℝ) / x < 235 / 100`.
   - `global_primitive_cycle_gap_sum_lt_three_fifths`: permutation invariance of `T` on `P`
     gives `∑_{c ∈ C} (S_c log 2 - K_c log 3) < 235 / 400 < 3 / 5 < log 2`.
   - `every_nontrivial_primitive_cycle_S_eq_ceil`: EVERY nontrivial primitive positive cycle of
     frozen `Collatz.iter` satisfies `2 ^ (S - 1) < 3 ^ K ∧ 3 ^ K < 2 ^ S` and
     `S = ⌈K · log₂ 3⌉` **EXACTLY**.
   - `sharper_zero_fiber_cycle_count` & `global_primitive_odd_periods_sparse`: sharper nontrivial
     zero-fiber bound `N_0^{nt} < 3 K / (5 Λ)` (`< (3/5) K^{10}` unconditionally, `< 49.2 K^2`
     for `K ≤ 10^{105}`) and global odd-period sparsity `r(N) < √(98.4 N)` for `N ≤ 10^{105}`
     and `r(N) < 4 N^{9/10}` unconditionally for all `N ≥ 1`.
   - `wave31a_honest_wall` & `wave31a_master`: single-quotient obstruction and explicit
     `3n - 1` (`5, 17`) / `5n + 1` (`13, 17`, `5^5 > 2^8`) controls.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass

open Collatz
open Collatz.Theory
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Wave1.AdversarialBarriers
open Collatz.Wave17.OddFloor190537AndSeventyThree
open Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD
open Collatz.Wave26.RaneyExcursionTypicalWordCycles
open Collatz.Wave28.SFreeExcursionTailAndForcing
open Collatz.Wave29R
open Collatz.Wave30.ModularCycleDivisibilityAndClusterSuppression
open scoped Classical

/-! ## Section 1: Pillar 1 — Universal Modular Multiplicity (`Theorem A`) -/

section Pillar1UniversalMultiplicity

private lemma three_pow_mod_two (m : ℕ) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma onesBefore_eq_of_prefix_eq {S : ℕ} {w v : Fin S → Bool} {t : ℕ}
    (hpre : ∀ i : Fin S, i.1 < t → w i = v i) {k : ℕ} (hk : k ≤ t) :
    onesBefore w k = onesBefore v k := by
  unfold onesBefore
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hi, hb⟩
  · exact ⟨hi, by rw [← hpre i (lt_of_lt_of_le hi hk)]; exact hb⟩
  · exact ⟨hi, by rw [hpre i (lt_of_lt_of_le hi hk)]; exact hb⟩

private lemma two_pow_dvd_suffix_binOffset {S K : ℕ} (b : Fin S → Bool) (t : ℕ) :
    2 ^ (t + 1) ∣ ∑ i ∈ Finset.univ.filter (fun i : Fin S => t < i.1 ∧ b i = true),
      3 ^ (K - 1 - onesBefore b i.1) * 2 ^ i.1 := by
  refine Finset.dvd_sum fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _

private lemma binOffset_split_at {S K : ℕ} (b : Fin S → Bool) (t : Fin S) :
    binOffset S K b =
      (∑ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < t.1 ∧ b i = true),
        3 ^ (K - 1 - onesBefore b i.1) * 2 ^ i.1) +
      (if b t = true then 3 ^ (K - 1 - onesBefore b t.1) * 2 ^ t.1 else 0) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin S => t.1 < i.1 ∧ b i = true),
        3 ^ (K - 1 - onesBefore b i.1) * 2 ^ i.1) := by
  unfold binOffset
  set sLt := Finset.univ.filter (fun i : Fin S => i.1 < t.1 ∧ b i = true)
  set sEq := Finset.univ.filter (fun i : Fin S => i.1 = t.1 ∧ b i = true)
  set sGt := Finset.univ.filter (fun i : Fin S => t.1 < i.1 ∧ b i = true)
  have h12 : Disjoint sLt sEq := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have h123 : Disjoint (sLt ∪ sEq) sGt := by
    rw [Finset.disjoint_left]
    intro i hi hgt
    simp only [sLt, sEq, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi hgt
    omega
  have hunion : Finset.univ.filter (fun i : Fin S => b i = true) = (sLt ∪ sEq) ∪ sGt := by
    ext i
    simp only [sLt, sEq, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hb
      rcases lt_trichotomy i.1 t.1 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hlt, hb⟩)
      · exact Or.inl (Or.inr ⟨heq, hb⟩)
      · exact Or.inr ⟨hgt, hb⟩
    · rintro ((⟨_, hb⟩ | ⟨_, hb⟩) | ⟨_, hb⟩) <;> exact hb
  rw [hunion, Finset.sum_union h123, Finset.sum_union h12]
  congr 1; congr 1
  by_cases hbt : b t = true
  · have hsing : sEq = {t} := by
      ext i
      simp only [sEq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Fin.ext h.1, fun h => by subst h; exact ⟨rfl, hbt⟩⟩
    rw [hsing, Finset.sum_singleton]
    simp only [hbt, ↓reduceIte]
  · have hemp : sEq = ∅ := by
      ext i
      simp only [sEq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hi, hbi⟩
      have : i = t := Fin.ext hi
      exact hbt (this ▸ hbi)
    rw [hemp, Finset.sum_empty]
    simp [hbt]

/-- **2-adic First-Difference Congruence (`binOffset_sub_twoVal_first_diff`):**
If `w, v : Fin S → Bool` first differ at index `t : Fin S` with `w t = true` and `v t = false`,
then `((binOffset S K w : ℤ) - (binOffset S K v : ℤ)) % 2^{t + 1} = 2^t`. -/
theorem binOffset_sub_twoVal_first_diff {S K : ℕ} {w v : Fin S → Bool} {t : Fin S}
    (hpre : ∀ i : Fin S, i.1 < t.1 → w i = v i) (hwt : w t = true) (hvt : v t = false) :
    ((binOffset S K w : ℤ) - (binOffset S K v : ℤ)) % ((2 ^ (t.1 + 1) : ℕ) : ℤ) =
      ((2 ^ t.1 : ℕ) : ℤ) := by
  rw [binOffset_split_at w t, binOffset_split_at v t]
  simp only [hwt, hvt, ↓reduceIte, Bool.false_eq_true]
  have hpre_sum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < t.1 ∧ w i = true),
        3 ^ (K - 1 - onesBefore w i.1) * 2 ^ i.1 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < t.1 ∧ v i = true),
        3 ^ (K - 1 - onesBefore v i.1) * 2 ^ i.1 := by
    have hset : Finset.univ.filter (fun i : Fin S => i.1 < t.1 ∧ w i = true) =
        Finset.univ.filter (fun i : Fin S => i.1 < t.1 ∧ v i = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hi, hb⟩
      · exact ⟨hi, by rw [← hpre i hi]; exact hb⟩
      · exact ⟨hi, by rw [hpre i hi]; exact hb⟩
    rw [hset]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [onesBefore_eq_of_prefix_eq hpre (le_of_lt hi.1)]
  rw [hpre_sum, add_zero]
  obtain ⟨qw, hqw⟩ := two_pow_dvd_suffix_binOffset (K := K) w t.1
  obtain ⟨qv, hqv⟩ := two_pow_dvd_suffix_binOffset (K := K) v t.1
  rw [hqw, hqv]
  set m := K - 1 - onesBefore w t.1
  have h3odd : 3 ^ m = 2 * (3 ^ m / 2) + 1 := by
    have := three_pow_mod_two m; omega
  have h3mul : (3 ^ m * 2 ^ t.1 : ℕ) = 2 ^ t.1 + 2 ^ (t.1 + 1) * (3 ^ m / 2) := by
    calc 3 ^ m * 2 ^ t.1 = (2 * (3 ^ m / 2) + 1) * 2 ^ t.1 := by rw [← h3odd]
      _ = 2 ^ t.1 + (2 ^ t.1 * 2) * (3 ^ m / 2) := by ring
      _ = 2 ^ t.1 + 2 ^ (t.1 + 1) * (3 ^ m / 2) := by rw [← pow_succ]
  rw [h3mul]
  set M : ℤ := ((3 ^ m / 2 : ℕ) : ℤ) + (qw : ℤ) - (qv : ℤ)
  have hdiff :
      (((∑ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < t.1 ∧ v i = true),
            3 ^ (K - 1 - onesBefore v i.1) * 2 ^ i.1) +
          (2 ^ t.1 + 2 ^ (t.1 + 1) * (3 ^ m / 2)) + 2 ^ (t.1 + 1) * qw : ℕ) : ℤ) -
      (((∑ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < t.1 ∧ v i = true),
            3 ^ (K - 1 - onesBefore v i.1) * 2 ^ i.1) + 2 ^ (t.1 + 1) * qv : ℕ) : ℤ) =
      ((2 ^ t.1 : ℕ) : ℤ) + ((2 ^ (t.1 + 1) : ℕ) : ℤ) * M := by
    dsimp only [M]; push_cast; ring
  rw [hdiff, Int.add_mul_emod_self_left]
  refine Int.emod_eq_of_lt (by positivity) ?_
  have hlt : 2 ^ t.1 < 2 ^ (t.1 + 1) := by rw [pow_succ]; have := Nat.pow_pos (a := 2) (n := t.1) (by decide); omega
  exact_mod_cast hlt

/-- **Universal Injectivity of `binOffset` (`binOffset_injective_on_binWord`):**
The Syracuse numerator `binOffset S K` is **100% injective** on `BinWord S K` (for EVERY `S, K`). -/
theorem binOffset_injective_on_binWord (S K : ℕ) :
    Set.InjOn (binOffset S K) (↑(BinWord S K)) := by
  intro w _ v _ heq
  by_contra hne
  have hex : ∃ i : Fin S, w i ≠ v i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  set Diff : Finset (Fin S) := Finset.univ.filter (fun i : Fin S => w i ≠ v i)
  have hne_diff : Diff.Nonempty := by
    rcases hex with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  set t := Diff.min' hne_diff
  have ht_mem : t ∈ Diff := Finset.min'_mem Diff hne_diff
  have ht_ne : w t ≠ v t := (Finset.mem_filter.mp ht_mem).2
  have hpre : ∀ i : Fin S, i.1 < t.1 → w i = v i := by
    intro i hi
    by_contra hni
    have hi_mem : i ∈ Diff := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩
    have hle : t ≤ i := Finset.min'_le Diff i hi_mem
    have : t.1 ≤ i.1 := hle
    omega
  have hpos : (0 : ℤ) < ((2 ^ t.1 : ℕ) : ℤ) := by positivity
  cases hwt : w t <;> cases hvt : v t
  · exact ht_ne (by rw [hwt, hvt])
  · have hcong := binOffset_sub_twoVal_first_diff (K := K) (fun i hi => (hpre i hi).symm) hvt hwt
    rw [heq, sub_self, Int.zero_emod] at hcong
    omega
  · have hcong := binOffset_sub_twoVal_first_diff (K := K) hpre hwt hvt
    rw [heq, sub_self, Int.zero_emod] at hcong
    omega
  · exact ht_ne (by rw [hwt, hvt])

/-- **Raney-Nonpositive Syracuse Numerator Bound (`raney_nonpos_binOffset_le`, pure `ℕ`):**
For every `1 ≤ K ≤ S` with `3^K < 2^S` and every Raney-nonpositive word `v ∈ BinWord S K`,
`3 * binOffset S K v ≤ K * 2^S`. -/
theorem raney_nonpos_binOffset_le {S K : ℕ} (hK : 1 ≤ K) (h32 : 3 ^ K < 2 ^ S)
    {v : Fin S → Bool} (hv : v ∈ BinWord S K)
    (hnonpos : ∀ t : ℕ, t ≤ S → binDisc S K v t ≤ 0) :
    3 * binOffset S K v ≤ K * 2 ^ S := by
  have hcnt : onesCount v = K := mem_binWord_iff.mp hv
  unfold binOffset
  rw [Finset.mul_sum]
  calc ∑ t ∈ Finset.univ.filter (fun t : Fin S => v t = true),
          3 * (3 ^ (K - 1 - onesBefore v t.1) * 2 ^ t.1)
      ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin S => v t = true), 2 ^ S := by
        refine Finset.sum_le_sum fun t ht => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        set j := onesBefore v t.1
        have hj_lt : j < K := by rw [← hcnt]; exact onesBefore_lt_onesCount_of_true v ht
        have hdisc := hnonpos t.1 (le_of_lt t.2)
        unfold binDisc at hdisc
        have htK_le : t.1 * K ≤ j * S := by
          have : (t.1 : ℤ) * (K : ℤ) ≤ (j : ℤ) * (S : ℤ) := by dsimp only [j]; linarith
          exact_mod_cast this
        have h3eq : 3 * (3 ^ (K - 1 - j) * 2 ^ t.1) = 3 ^ (K - j) * 2 ^ t.1 := by
          have hexp : K - j = (K - 1 - j) + 1 := by omega
          rw [hexp, pow_succ]; ring
        rw [h3eq]
        have hpow : (3 ^ (K - j) * 2 ^ t.1) ^ K ≤ (2 ^ S) ^ K := by
          calc (3 ^ (K - j) * 2 ^ t.1) ^ K
              = (3 ^ K) ^ (K - j) * 2 ^ (t.1 * K) := by
                rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (K - j) K, pow_mul]
            _ ≤ (2 ^ S) ^ (K - j) * 2 ^ (j * S) := by
                exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_of_lt h32) _)
                  (Nat.pow_le_pow_right (by decide) htK_le)
            _ = 2 ^ (S * (K - j) + j * S) := by rw [← pow_mul, ← pow_add]
            _ = (2 ^ S) ^ K := by
                rw [← pow_mul]
                congr 1
                have : S * (K - j) + S * j = S * K := by rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hj_lt)]
                linarith
        exact (Nat.pow_le_pow_iff_left (by omega : K ≠ 0)).mp hpow
    _ = K * 2 ^ S := by
        rw [Finset.sum_const, smul_eq_mul]
        change onesCount v * 2 ^ S = K * 2 ^ S
        rw [hcnt]

private lemma binOffset_pos_of_mem_binWord {S K : ℕ} (hK : 1 ≤ K) {v : Fin S → Bool}
    (hv : v ∈ BinWord S K) : 0 < binOffset S K v := by
  have hcnt : (Finset.univ.filter (fun t : Fin S => v t = true)).card = K := mem_binWord_iff.mp hv
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun t : Fin S => v t = true)).card)
  unfold binOffset
  have hterm : 0 < 3 ^ (K - 1 - onesBefore v t.1) * 2 ^ t.1 :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hle : 3 ^ (K - 1 - onesBefore v t.1) * 2 ^ t.1 ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin S => v i = true),
        3 ^ (K - 1 - onesBefore v i.1) * 2 ^ i.1 :=
    Finset.single_le_sum (f := fun i : Fin S => 3 ^ (K - 1 - onesBefore v i.1) * 2 ^ i.1)
      (fun _ _ => Nat.zero_le _) ht
  exact lt_of_lt_of_le hterm hle

private lemma rotBin_inv_cancel {S : ℕ} (hS : 0 < S) (u : Fin S) (w : Fin S → Bool) :
    rotBin ⟨(S - u.1) % S, Nat.mod_lt _ hS⟩ (rotBin u w) = w := by
  rw [rotBin_add]
  have h0 : (u.1 + (S - u.1) % S) % S = 0 := by
    have hu := u.2
    by_cases h : u.1 = 0
    · simp [h]
    · have hmod : (S - u.1) % S = S - u.1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod, show u.1 + (S - u.1) = S by omega, Nat.mod_self]
  have hfin : (⟨(u.1 + (S - u.1) % S) % S, Nat.mod_lt _ hS⟩ : Fin S) = ⟨0, hS⟩ := Fin.ext h0
  rw [hfin, rotBin_zero hS]

private lemma onesBefore_strictMono_on_true {S : ℕ} (v : Fin S → Bool) {r₁ r₂ : Fin S}
    (hr₁ : v r₁ = true) (hlt : r₁.1 < r₂.1) : onesBefore v r₁.1 < onesBefore v r₂.1 := by
  have h1 : onesBefore v (r₁.1 + 1) ≤ onesBefore v r₂.1 := onesBefore_mono v (by omega)
  rw [onesBefore_succ v r₁.2] at h1
  simp only [hr₁, ↓reduceIte] at h1
  omega

/-- Zero-residue surviving compositions `{w ∈ CompBin S K | (2^S - 3^K) ∣ binOffset S K w}`. -/
def ZeroResidueCompBin (S K : ℕ) : Finset (Fin S → Bool) :=
  (CompBin S K).filter (fun w => 2 ^ S - 3 ^ K ∣ binOffset S K w)

/-- Zero-residue surviving valley-anchored compositions `{w ∈ ValidCompBin S K | D ∣ binOffset}`. -/
def ZeroResidueValidCompBin (S K : ℕ) : Finset (Fin S → Bool) :=
  (ValidCompBin S K).filter (fun w => 2 ^ S - 3 ^ K ∣ binOffset S K w)

/-- Arbitrary-residue fiber `{w ∈ CompBin S K | binOffset S K w ≡ a (mod 2^S - 3^K)}`. -/
def ResidueCompBin (S K a : ℕ) : Finset (Fin S → Bool) :=
  (CompBin S K).filter (fun w => binOffset S K w % (2 ^ S - 3 ^ K) = a % (2 ^ S - 3 ^ K))

/-- **Pillar 1A (`universal_zero_residue_card_le` — Exact Zero-Residue Multiplicity Bound):**
For EVERY `1 ≤ K < S` with `3^K < 2^S`, setting `D := 2^S - 3^K` and `B := (K * 2^S) / (3 * D)`:
`(ZeroResidueCompBin S K).card ≤ K * B` (and the same bound holds for `ZeroResidueValidCompBin S K`
and every subset of `CompBin S K`). -/
theorem universal_zero_residue_card_le {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S)
    (h32 : 3 ^ K < 2 ^ S) :
    (ZeroResidueCompBin S K).card ≤ K * ((K * 2 ^ S) / (3 * (2 ^ S - 3 ^ K))) ∧
    (ZeroResidueValidCompBin S K).card ≤ K * ((K * 2 ^ S) / (3 * (2 ^ S - 3 ^ K))) := by
  have hS : 0 < S := by omega
  set D := 2 ^ S - 3 ^ K
  have hD : 0 < D := by dsimp only [D]; omega
  set B := (K * 2 ^ S) / (3 * D)
  -- For each `w ∈ ZeroResidueCompBin S K`, pick a Raney-nonpositive rotation index `u w`.
  let chooseU : (Fin S → Bool) → Fin S := fun w =>
    if h : w ∈ BinWord S K then
      Classical.choose (exists_raney_nonpos_rotation hK (le_of_lt hKS) h)
    else ⟨0, hS⟩
  let f : (Fin S → Bool) → ℕ × ℕ := fun w =>
    let u := chooseU w
    let v := rotBin u w
    let r : Fin S := ⟨(S - u.1) % S, Nat.mod_lt _ hS⟩
    (binOffset S K v / D, onesBefore v r.1)
  have hcard : (ZeroResidueCompBin S K).card ≤ (Finset.Icc 1 B ×ˢ Finset.range K).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, ZeroResidueCompBin, Finset.mem_filter] at hw
      have hcomp := (mem_compBin_iff hS).mp hw.1
      have hbin : w ∈ BinWord S K := mem_binWord_iff.mpr hcomp.1
      have hspec := Classical.choose_spec (exists_raney_nonpos_rotation hK (le_of_lt hKS) hbin)
      set u := chooseU w
      have hu_eq : u = Classical.choose (exists_raney_nonpos_rotation hK (le_of_lt hKS) hbin) := by
        simp [u, chooseU, hbin]
      rw [← hu_eq] at hspec
      set v := rotBin u w
      have hv_bin : v ∈ BinWord S K := (Finset.mem_filter.mp hspec.2.1).1
      have hv_cnt : onesCount v = K := mem_binWord_iff.mp hv_bin
      have hdvd_v : D ∣ binOffset S K v := (binOffset_dvd_rotBin_iff hK h32 hcomp.1 u).mpr hw.2
      have hpos_v : 0 < binOffset S K v := binOffset_pos_of_mem_binWord hK hv_bin
      have hmul_v : D * (binOffset S K v / D) = binOffset S K v := Nat.mul_div_cancel' hdvd_v
      have hq_pos : 1 ≤ binOffset S K v / D := by
        by_contra h0
        have hq0 : binOffset S K v / D = 0 := Nat.eq_zero_of_not_pos (by omega)
        rw [hq0, Nat.mul_zero] at hmul_v; omega
      have hbound_v : 3 * binOffset S K v ≤ K * 2 ^ S :=
        raney_nonpos_binOffset_le hK h32 hv_bin hspec.2.2.1
      have hq_le : binOffset S K v / D ≤ B := by
        dsimp only [B]
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 3 * D)]
        calc (binOffset S K v / D) * (3 * D) = 3 * (D * (binOffset S K v / D)) := by ring
          _ = 3 * binOffset S K v := by rw [hmul_v]
          _ ≤ K * 2 ^ S := hbound_v
      set r : Fin S := ⟨(S - u.1) % S, Nat.mod_lt _ hS⟩
      have hvr : v r = true := by
        have hback := congrFun (rotBin_inv_cancel hS u w) ⟨0, hS⟩
        have hrot0 : rotBin r v ⟨0, hS⟩ = v r := by
          simp only [rotBin, Nat.add_zero, Nat.mod_eq_of_lt r.2]
        rw [hrot0] at hback
        rw [hback]; exact hcomp.2
      have hj_lt : onesBefore v r.1 < K := by
        rw [← hv_cnt]; exact onesBefore_lt_onesCount_of_true v hvr
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc, Finset.mem_range, f]
      exact ⟨⟨hq_pos, hq_le⟩, hj_lt⟩
    · intro w₁ hw₁ w₂ hw₂ hfeq
      simp only [Finset.mem_coe, ZeroResidueCompBin, Finset.mem_filter] at hw₁ hw₂
      have hc₁ := (mem_compBin_iff hS).mp hw₁.1
      have hc₂ := (mem_compBin_iff hS).mp hw₂.1
      have hb₁ : w₁ ∈ BinWord S K := mem_binWord_iff.mpr hc₁.1
      have hb₂ : w₂ ∈ BinWord S K := mem_binWord_iff.mpr hc₂.1
      set u₁ := chooseU w₁; set u₂ := chooseU w₂
      set v₁ := rotBin u₁ w₁; set v₂ := rotBin u₂ w₂
      set r₁ : Fin S := ⟨(S - u₁.1) % S, Nat.mod_lt _ hS⟩
      set r₂ : Fin S := ⟨(S - u₂.1) % S, Nat.mod_lt _ hS⟩
      have hq_eq : binOffset S K v₁ / D = binOffset S K v₂ / D := congrArg Prod.fst hfeq
      have hj_eq : onesBefore v₁ r₁.1 = onesBefore v₂ r₂.1 := congrArg Prod.snd hfeq
      have hd₁ : D ∣ binOffset S K v₁ := (binOffset_dvd_rotBin_iff hK h32 hc₁.1 u₁).mpr hw₁.2
      have hd₂ : D ∣ binOffset S K v₂ := (binOffset_dvd_rotBin_iff hK h32 hc₂.1 u₂).mpr hw₂.2
      have hoff_eq : binOffset S K v₁ = binOffset S K v₂ := by
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hq_eq]
      have hv₁_bin : v₁ ∈ BinWord S K := mem_binWord_iff.mpr (by rw [onesCount_rotBin, hc₁.1])
      have hv₂_bin : v₂ ∈ BinWord S K := mem_binWord_iff.mpr (by rw [onesCount_rotBin, hc₂.1])
      have hv_eq : v₁ = v₂ := binOffset_injective_on_binWord S K hv₁_bin hv₂_bin hoff_eq
      have hvr₁ : v₁ r₁ = true := by
        have hback := congrFun (rotBin_inv_cancel hS u₁ w₁) ⟨0, hS⟩
        have hrot0 : rotBin r₁ v₁ ⟨0, hS⟩ = v₁ r₁ := by
          simp only [rotBin, Nat.add_zero, Nat.mod_eq_of_lt r₁.2]
        rw [hrot0] at hback; rw [hback]; exact hc₁.2
      have hvr₂ : v₁ r₂ = true := by
        rw [hv_eq]
        have hback := congrFun (rotBin_inv_cancel hS u₂ w₂) ⟨0, hS⟩
        have hrot0 : rotBin r₂ v₂ ⟨0, hS⟩ = v₂ r₂ := by
          simp only [rotBin, Nat.add_zero, Nat.mod_eq_of_lt r₂.2]
        rw [hrot0] at hback; rw [hback]; exact hc₂.2
      rw [← hv_eq] at hj_eq
      have hr_eq : r₁ = r₂ := by
        rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
        · exact absurd hj_eq (ne_of_lt (onesBefore_strictMono_on_true v₁ hvr₁ hlt))
        · exact Fin.ext heq
        · exact absurd hj_eq.symm (ne_of_lt (onesBefore_strictMono_on_true v₁ hvr₂ hgt))
      calc w₁ = rotBin r₁ v₁ := (rotBin_inv_cancel hS u₁ w₁).symm
        _ = rotBin r₂ v₂ := by rw [hr_eq, hv_eq]
        _ = w₂ := rotBin_inv_cancel hS u₂ w₂
  rw [Finset.card_product, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel, Nat.mul_comm] at hcard
  have hsub : ZeroResidueValidCompBin S K ⊆ ZeroResidueCompBin S K :=
    Finset.filter_subset_filter _ (Finset.filter_subset _ _)
  exact ⟨hcard, (Finset.card_le_card hsub).trans hcard⟩

private lemma coprime_two_pow_sub_three_pow_two {S K : ℕ} (hS : 1 ≤ S) (h32 : 3 ^ K < 2 ^ S) :
    Nat.Coprime (2 ^ S - 3 ^ K) 2 := by
  rw [Nat.coprime_comm]
  refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_
  intro hdvd
  have h2even : 2 ^ S % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  have h3odd : 3 ^ K % 2 = 1 := three_pow_mod_two K
  have hmod : (2 ^ S - 3 ^ K) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  omega

/-- **Pillar 1B (`universal_arbitrary_residue_card_le` — Arbitrary-Residue Fiber Multiplicity):**
For EVERY `1 ≤ K < S` with `3^K < 2^S` and EVERY residue `a : ℕ`:
`(ResidueCompBin S K a).card ≤ S * K * ((K * 2^S) / (3 * (2^S - 3^K)) + 1)`. -/
theorem universal_arbitrary_residue_card_le {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S)
    (h32 : 3 ^ K < 2 ^ S) (a : ℕ) :
    (ResidueCompBin S K a).card ≤ S * K * ((K * 2 ^ S) / (3 * (2 ^ S - 3 ^ K)) + 1) := by
  have hS : 0 < S := by omega
  set D := 2 ^ S - 3 ^ K
  have hD : 0 < D := by dsimp only [D]; omega
  set B := (K * 2 ^ S) / (3 * D)
  let chooseU : (Fin S → Bool) → Fin S := fun w =>
    if h : w ∈ BinWord S K then
      Classical.choose (exists_raney_nonpos_rotation hK (le_of_lt hKS) h)
    else ⟨0, hS⟩
  let f : (Fin S → Bool) → (Fin S × ℕ) × ℕ := fun w =>
    let u := chooseU w
    let v := rotBin u w
    ((u, onesBefore w u.1), binOffset S K v / D)
  have hcard : (ResidueCompBin S K a).card ≤
      (((Finset.univ : Finset (Fin S)) ×ˢ Finset.range K) ×ˢ Finset.range (B + 1)).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, ResidueCompBin, Finset.mem_filter] at hw
      have hcomp := (mem_compBin_iff hS).mp hw.1
      have hbin : w ∈ BinWord S K := mem_binWord_iff.mpr hcomp.1
      have hspec := Classical.choose_spec (exists_raney_nonpos_rotation hK (le_of_lt hKS) hbin)
      set u := chooseU w
      have hu_eq : u = Classical.choose (exists_raney_nonpos_rotation hK (le_of_lt hKS) hbin) := by
        simp [u, chooseU, hbin]
      rw [← hu_eq] at hspec
      set v := rotBin u w
      have hv_bin : v ∈ BinWord S K := (Finset.mem_filter.mp hspec.2.1).1
      have hku_lt : onesBefore w u.1 < K := by
        rw [← hcomp.1]; exact onesBefore_lt_onesCount_of_true w hspec.1
      have hbound_v : 3 * binOffset S K v ≤ K * 2 ^ S :=
        raney_nonpos_binOffset_le hK h32 hv_bin hspec.2.2.1
      have hq_le : binOffset S K v / D ≤ B := by
        dsimp only [B]
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 3 * D)]
        calc (binOffset S K v / D) * (3 * D) = 3 * (D * (binOffset S K v / D)) := by ring
          _ ≤ 3 * binOffset S K v := Nat.mul_le_mul_left 3 (Nat.mul_div_le _ _)
          _ ≤ K * 2 ^ S := hbound_v
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ,
        Finset.mem_range, true_and, f]
      have hq_lt : binOffset S K (rotBin (chooseU w) w) / D < B + 1 := Nat.lt_succ_of_le hq_le
      exact ⟨hku_lt, hq_lt⟩
    · intro w₁ hw₁ w₂ hw₂ hfeq
      simp only [Finset.mem_coe, ResidueCompBin, Finset.mem_filter] at hw₁ hw₂
      have hc₁ := (mem_compBin_iff hS).mp hw₁.1
      have hc₂ := (mem_compBin_iff hS).mp hw₂.1
      have hu_eq : chooseU w₁ = chooseU w₂ := congrArg (fun p => p.1.1) hfeq
      have hku_eq : onesBefore w₁ (chooseU w₁).1 = onesBefore w₂ (chooseU w₂).1 :=
        congrArg (fun p => p.1.2) hfeq
      have hq_eq : binOffset S K (rotBin (chooseU w₁) w₁) / D =
          binOffset S K (rotBin (chooseU w₂) w₂) / D := congrArg Prod.snd hfeq
      set u := chooseU w₁
      set v₁ := rotBin u w₁
      set v₂ := rotBin u w₂
      rw [← hu_eq] at hku_eq hq_eq
      have hid₁ := binOffset_rotBin_exact_id h32 hc₁.1 u
      have hid₂ := binOffset_rotBin_exact_id h32 hc₂.1 u
      have hmod₁ : (2 ^ u.1 * binOffset S K v₁) % D = (3 ^ onesBefore w₁ u.1 * a) % D := by
        rw [hid₁, Nat.add_mul_mod_self_left, Nat.mul_mod, hw₁.2, ← Nat.mul_mod]
      have hmod₂ : (2 ^ u.1 * binOffset S K v₂) % D = (3 ^ onesBefore w₁ u.1 * a) % D := by
        rw [hid₂, ← hku_eq, Nat.add_mul_mod_self_left, Nat.mul_mod, hw₂.2, ← Nat.mul_mod]
      have hmod_mul : (2 ^ u.1 * binOffset S K v₁) % D = (2 ^ u.1 * binOffset S K v₂) % D :=
        hmod₁.trans hmod₂.symm
      have hcop2 : Nat.Coprime D (2 ^ u.1) :=
        Nat.Coprime.pow_right u.1 (coprime_two_pow_sub_three_pow_two (by omega) h32)
      have hmod_v : binOffset S K v₁ % D = binOffset S K v₂ % D := by
        have hdvd_of_mod : ∀ x y : ℕ, x ≤ y → x % D = y % D → D ∣ (y - x) := by
          intro x y hxy hmod
          have h1 : x = D * (x / D) + x % D := (Nat.div_add_mod x D).symm
          have h2 : y = D * (y / D) + y % D := (Nat.div_add_mod y D).symm
          have hdiv_le : x / D ≤ y / D := Nat.div_le_div_right hxy
          refine ⟨y / D - x / D, ?_⟩
          rw [Nat.mul_sub_left_distrib]
          omega
        rcases le_total (binOffset S K v₁) (binOffset S K v₂) with hle | hle
        · have hdvd_mul : D ∣ 2 ^ u.1 * (binOffset S K v₂ - binOffset S K v₁) := by
            rw [Nat.mul_sub_left_distrib]
            exact hdvd_of_mod _ _ (Nat.mul_le_mul_left _ hle) hmod_mul
          have hdvd : D ∣ binOffset S K v₂ - binOffset S K v₁ := hcop2.dvd_of_dvd_mul_left hdvd_mul
          rcases hdvd with ⟨m, hm⟩
          have heq' : binOffset S K v₂ = binOffset S K v₁ + D * m := by omega
          rw [heq', Nat.add_mul_mod_self_left]
        · have hdvd_mul : D ∣ 2 ^ u.1 * (binOffset S K v₁ - binOffset S K v₂) := by
            rw [Nat.mul_sub_left_distrib]
            exact hdvd_of_mod _ _ (Nat.mul_le_mul_left _ hle) hmod_mul.symm
          have hdvd : D ∣ binOffset S K v₁ - binOffset S K v₂ := hcop2.dvd_of_dvd_mul_left hdvd_mul
          rcases hdvd with ⟨m, hm⟩
          have heq' : binOffset S K v₁ = binOffset S K v₂ + D * m := by omega
          rw [heq', Nat.add_mul_mod_self_left]
      have hoff_eq : binOffset S K v₁ = binOffset S K v₂ := by
        rw [← Nat.div_add_mod (binOffset S K v₁) D, ← Nat.div_add_mod (binOffset S K v₂) D,
            hq_eq, hmod_v]
      have hv₁_bin : v₁ ∈ BinWord S K := mem_binWord_iff.mpr (by rw [onesCount_rotBin, hc₁.1])
      have hv₂_bin : v₂ ∈ BinWord S K := mem_binWord_iff.mpr (by rw [onesCount_rotBin, hc₂.1])
      have hv_eq : v₁ = v₂ := binOffset_injective_on_binWord S K hv₁_bin hv₂_bin hoff_eq
      calc w₁ = rotBin ⟨(S - u.1) % S, Nat.mod_lt _ hS⟩ v₁ := (rotBin_inv_cancel hS u w₁).symm
        _ = rotBin ⟨(S - u.1) % S, Nat.mod_lt _ hS⟩ v₂ := by rw [hv_eq]
        _ = w₂ := rotBin_inv_cancel hS u w₂
  simpa only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range] using hcard

/-- Elementary conversion from a linear-form lower bound `1 / c ≤ S log 2 - K log 3` to
`2^S ≤ (2^S - 3^K) * (c + 1)`. -/
theorem two_pow_le_diff_mul_one_add_of_gap {S K c : ℕ} (hc : 1 ≤ c) (h32 : 3 ^ K < 2 ^ S)
    (hgap : 1 / (c : ℝ) ≤ (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) :
    2 ^ S ≤ (2 ^ S - 3 ^ K) * (c + 1) := by
  set Λ : ℝ := (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3
  have hexp : Real.exp Λ = (2 : ℝ) ^ S / (3 : ℝ) ^ K := by
    dsimp only [Λ]
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have h1 : 1 + Λ ≤ (2 : ℝ) ^ S / (3 : ℝ) ^ K := by
    rw [← hexp]; linarith [Real.add_one_le_exp Λ]
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
  have h2 : Λ * (3 : ℝ) ^ K ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
    have hmul := (le_div_iff₀ h3pos).mp h1
    linarith
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have h3 : (3 : ℝ) ^ K ≤ (c : ℝ) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) := by
    have hmul := mul_le_mul_of_nonneg_right hgap h3pos.le
    have hle : (3 : ℝ) ^ K / (c : ℝ) ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
      calc (3 : ℝ) ^ K / (c : ℝ) = (1 / (c : ℝ)) * (3 : ℝ) ^ K := by ring
        _ ≤ Λ * (3 : ℝ) ^ K := hmul
        _ ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ K := h2
    have h3' := (div_le_iff₀ hcpos).mp hle
    linarith
  have hsubR : ((2 ^ S - 3 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
    rw [Nat.cast_sub (le_of_lt h32)]; push_cast; rfl
  have hfinalR : ((2 ^ S : ℕ) : ℝ) ≤ (((2 ^ S - 3 ^ K) * (c + 1) : ℕ) : ℝ) := by
    push_cast [hsubR]
    linarith
  exact_mod_cast hfinalR

/-- **Pillar 1C (`polynomial_cycle_survivors_all_K` — Unconditional `O(K^{11})` & `O(K^3)` Caps):**
Combining `universal_zero_residue_card_le` with T13 (`two_log_power_bound_nine_of_two_le` and
`two_log_window_sharp_nat`), unconditionally across ALL signatures `(K, S)`:
1. For ALL `2 ≤ K < S` with `3^K < 2^S`:
   `(ZeroResidueCompBin S K).card ≤ K^2 * (K^9 + 1) / 3`
   and `(ZeroResidueValidCompBin S K).card ≤ K^2 * (K^9 + 1) / 3`
   and `∀ a, (ResidueCompBin S K a).card ≤ S * K * (K * (K^9 + 1) / 3 + 1)`.
2. For ALL `1 ≤ K < S` with `K ≤ 10^{105}` and `3^K < 2^S`:
   `(ZeroResidueCompBin S K).card ≤ K^2 * (82 * K + 1) / 3`
   and `(ZeroResidueValidCompBin S K).card ≤ K^2 * (82 * K + 1) / 3`
   and `∀ a, (ResidueCompBin S K a).card ≤ S * K * (K * (82 * K + 1) / 3 + 1)`. -/
theorem polynomial_cycle_survivors_all_K :
    (∀ {S K : ℕ}, 2 ≤ K → K < S → 3 ^ K < 2 ^ S →
      (ZeroResidueCompBin S K).card ≤ K ^ 2 * (K ^ 9 + 1) / 3 ∧
      (ZeroResidueValidCompBin S K).card ≤ K ^ 2 * (K ^ 9 + 1) / 3 ∧
      ∀ a : ℕ, (ResidueCompBin S K a).card ≤ S * K * (K * (K ^ 9 + 1) / 3 + 1)) ∧
    (∀ {S K : ℕ}, 1 ≤ K → K < S → K ≤ 10 ^ 105 → 3 ^ K < 2 ^ S →
      (ZeroResidueCompBin S K).card ≤ K ^ 2 * (82 * K + 1) / 3 ∧
      (ZeroResidueValidCompBin S K).card ≤ K ^ 2 * (82 * K + 1) / 3 ∧
      ∀ a : ℕ, (ResidueCompBin S K a).card ≤ S * K * (K * (82 * K + 1) / 3 + 1)) := by
  have hhelper : ∀ {S K c : ℕ}, 1 ≤ K → K < S → 3 ^ K < 2 ^ S →
      2 ^ S ≤ (2 ^ S - 3 ^ K) * (c + 1) →
      (ZeroResidueCompBin S K).card ≤ K ^ 2 * (c + 1) / 3 ∧
      (ZeroResidueValidCompBin S K).card ≤ K ^ 2 * (c + 1) / 3 ∧
      ∀ a : ℕ, (ResidueCompBin S K a).card ≤ S * K * (K * (c + 1) / 3 + 1) := by
    intro S K c hK hKS h32 h2le
    set D := 2 ^ S - 3 ^ K
    have hD : 0 < D := by dsimp only [D]; omega
    set B := (K * 2 ^ S) / (3 * D)
    have h3B : 3 * B ≤ K * (c + 1) := by
      have hmul : 3 * D * B ≤ K * 2 ^ S := Nat.mul_div_le (K * 2 ^ S) (3 * D)
      have hmul2 : D * (3 * B) ≤ D * (K * (c + 1)) := by
        calc D * (3 * B) = 3 * D * B := by ring
          _ ≤ K * 2 ^ S := hmul
          _ ≤ K * (D * (c + 1)) := Nat.mul_le_mul_left K h2le
          _ = D * (K * (c + 1)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul2 hD
    have hKB : K * B ≤ K ^ 2 * (c + 1) / 3 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 3)]
      calc K * B * 3 = K * (3 * B) := by ring
        _ ≤ K * (K * (c + 1)) := Nat.mul_le_mul_left K h3B
        _ = K ^ 2 * (c + 1) := by ring
    have hB_le : B ≤ K * (c + 1) / 3 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 3)]; linarith
    obtain ⟨hz1, hz2⟩ := universal_zero_residue_card_le hK hKS h32
    refine ⟨hz1.trans hKB, hz2.trans hKB, fun a => ?_⟩
    exact (universal_arbitrary_residue_card_le hK hKS h32 a).trans
      (Nat.mul_le_mul_left (S * K) (Nat.add_le_add_right hB_le 1))
  constructor
  · intro S K hK hKS h32
    have hlogpos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
      have h32R : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast h32
      have h := Real.log_lt_log (by positivity) h32R
      rw [Real.log_pow, Real.log_pow] at h
      linarith
    have hgap := two_log_power_bound_nine_of_two_le S K hK
    rw [abs_of_pos hlogpos] at hgap
    have h2le := two_pow_le_diff_mul_one_add_of_gap (c := K ^ 9)
      (Nat.one_le_pow 9 K (by omega)) h32 (by simpa only [Nat.cast_pow] using hgap)
    exact hhelper (by omega) hKS h32 h2le
  · intro S K hK hKS h105 h32
    have hlogpos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
      have h32R : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast h32
      have h := Real.log_lt_log (by positivity) h32R
      rw [Real.log_pow, Real.log_pow] at h
      linarith
    have hgap := two_log_window_sharp_nat S K (by omega) h105
    rw [abs_of_pos hlogpos] at hgap
    have h2le := two_pow_le_diff_mul_one_add_of_gap (c := 82 * K) (by omega) h32
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hgap)
    exact hhelper hK hKS h32 h2le

/-- **Pillar 1D (`zero_entropy_rate_cycle_survivors` — Asymptotic `0.000000` Cycle Entropy Rate):**
1. For EVERY `2 ≤ K < S` with `3^K < 2^S`:
   `(ZeroResidueCompBin S K).card ≤ K^11` and
   `Real.log ((ZeroResidueCompBin S K).card : ℝ) / K ≤ 11 * Real.log K / K`.
2. For EVERY `ε > 0`, there exists `K₀` such that for ALL `K ≥ K₀` and ALL `S > K` with
   `3^K < 2^S`, `Real.log ((ZeroResidueCompBin S K).card : ℝ) / K < ε` (zero asymptotic
   Shannon entropy rate — collapsing Test 16's `1.5056` bits/odd-step to `0.000000`).
3. Every subset `T ⊆ CompBin S K` — in particular Wave 29R's entire `2^{K/4}` `dualViseSurvivor`
   cluster — has at most `K^2 * (K^9 + 1) / 3` arithmetic survivors (and `≤ K^2 * (82 * K + 1) / 3`
   for `K ≤ 10^{105}`), unconditionally excluding all non-survivors from `RealizesBinWord`. -/
theorem zero_entropy_rate_cycle_survivors :
    (∀ {S K : ℕ}, 2 ≤ K → K < S → 3 ^ K < 2 ^ S →
      (ZeroResidueCompBin S K).card ≤ K ^ 11 ∧
      Real.log ((ZeroResidueCompBin S K).card : ℝ) / (K : ℝ) ≤
        11 * Real.log (K : ℝ) / (K : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ {K S : ℕ}, K₀ ≤ K → K < S → 3 ^ K < 2 ^ S →
      Real.log ((ZeroResidueCompBin S K).card : ℝ) / (K : ℝ) < ε) ∧
    (∀ {S K : ℕ}, 2 ≤ K → K < S → 3 ^ K < 2 ^ S → ∀ T : Finset (Fin S → Bool),
      T ⊆ CompBin S K →
      (T.filter (fun w => 2 ^ S - 3 ^ K ∣ binOffset S K w)).card ≤ K ^ 2 * (K ^ 9 + 1) / 3 ∧
      (∀ w ∈ T.filter (fun w => ¬ (2 ^ S - 3 ^ K ∣ binOffset S K w)),
        ∀ n L : ℕ, ¬ RealizesBinWord S K n L w)) := by
  have hle11 : ∀ {S K : ℕ}, 2 ≤ K → K < S → 3 ^ K < 2 ^ S →
      (ZeroResidueCompBin S K).card ≤ K ^ 11 := by
    intro S K hK hKS h32
    have h1 := (polynomial_cycle_survivors_all_K.1 hK hKS h32).1
    have h2 : K ^ 2 * (K ^ 9 + 1) / 3 ≤ K ^ 11 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 3)]
      have hK9 : 1 ≤ K ^ 9 := Nat.one_le_pow 9 K (by omega)
      have hK2 : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K (by omega)
      have hmul : K ^ 2 * (K ^ 9 + 1) ≤ 2 * K ^ 11 := by
        calc K ^ 2 * (K ^ 9 + 1) = K ^ 11 + K ^ 2 := by ring
          _ ≤ K ^ 11 + K ^ 2 * K ^ 9 := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hK9) _
          _ = 2 * K ^ 11 := by ring
      omega
    exact h1.trans h2
  have hlog_bound : ∀ {S K : ℕ}, 2 ≤ K → K < S → 3 ^ K < 2 ^ S →
      Real.log ((ZeroResidueCompBin S K).card : ℝ) / (K : ℝ) ≤
        11 * Real.log (K : ℝ) / (K : ℝ) := by
    intro S K hK hKS h32
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
    rcases Nat.eq_zero_or_pos (ZeroResidueCompBin S K).card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero, zero_div]
      exact div_nonneg (by positivity) hKpos.le
    · have hleR : ((ZeroResidueCompBin S K).card : ℝ) ≤ (K : ℝ) ^ (11 : ℕ) := by
        exact_mod_cast hle11 hK hKS h32
      have hlog : Real.log ((ZeroResidueCompBin S K).card : ℝ) ≤ 11 * Real.log (K : ℝ) := by
        calc Real.log ((ZeroResidueCompBin S K).card : ℝ)
            ≤ Real.log ((K : ℝ) ^ (11 : ℕ)) := Real.log_le_log (by exact_mod_cast hpos) hleR
          _ = 11 * Real.log (K : ℝ) := by rw [Real.log_pow]; norm_num
      exact div_le_div_of_nonneg_right hlog hKpos.le
  refine ⟨fun hK hKS h32 => ⟨hle11 hK hKS h32, hlog_bound hK hKS h32⟩, ?_, ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((22 / ε) ^ 2)
    refine ⟨max 2 N, fun {K S} hK hKS h32 => ?_⟩
    have hK2 : 2 ≤ K := le_trans (le_max_left 2 N) hK
    have hKN : N ≤ K := le_trans (le_max_right 2 N) hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hsq_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
    have hlog_sq : Real.log (K : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
      have h1 : Real.log (Real.sqrt (K : ℝ)) ≤ Real.sqrt (K : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hsq_pos
      have h2 : Real.log (K : ℝ) = 2 * Real.log (Real.sqrt (K : ℝ)) := by
        rw [Real.log_sqrt hKpos.le]; ring
      linarith
    have hdiv : 11 * Real.log (K : ℝ) / (K : ℝ) ≤ 22 / Real.sqrt (K : ℝ) := by
      have hmul : 11 * Real.log (K : ℝ) ≤ 22 * Real.sqrt (K : ℝ) := by linarith
      rw [div_le_div_iff₀ hKpos hsq_pos]
      calc 11 * Real.log (K : ℝ) * Real.sqrt (K : ℝ)
          ≤ (22 * Real.sqrt (K : ℝ)) * Real.sqrt (K : ℝ) := mul_le_mul_of_nonneg_right hmul hsq_pos.le
        _ = 22 * (Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) := by ring
        _ = 22 * (K : ℝ) := by rw [Real.mul_self_sqrt hKpos.le]
    have hlt_eps : 22 / Real.sqrt (K : ℝ) < ε := by
      rw [div_lt_iff₀ hsq_pos]
      have hK_gt : (22 / ε) ^ 2 < (K : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hKN)
      have hsqrt_gt : 22 / ε < Real.sqrt (K : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 22 / ε)]
        exact Real.sqrt_lt_sqrt (by positivity) hK_gt
      exact (div_lt_iff₀ hε).mp hsqrt_gt |> fun h => by linarith
    exact lt_of_le_of_lt ((hlog_bound hK2 hKS h32).trans hdiv) hlt_eps
  · intro S K hK hKS h32 T hT
    refine ⟨?_, ?_⟩
    · have hsub : T.filter (fun w => 2 ^ S - 3 ^ K ∣ binOffset S K w) ⊆ ZeroResidueCompBin S K :=
        Finset.filter_subset_filter _ hT
      exact (Finset.card_le_card hsub).trans (polynomial_cycle_survivors_all_K.1 hK hKS h32).1
    · intro w hw n L hreal
      have hw' := Finset.mem_filter.mp hw
      have hcomp : w ∈ CompBin S K := hT hw'.1
      exact arithExcluded_not_realized (Finset.mem_filter.mpr ⟨hcomp, hw'.2⟩) hreal

private lemma three_pow_lt_two_pow_of_log_cert {K S : ℕ}
    (hcert : K * log3Hi 50 56 44 < S * log2Lo 50 56 44) : 3 ^ K < 2 ^ S := by
  obtain ⟨h2lo, _, _, h3hi⟩ := log_two_three_enclosure 50 56 44
  have h10 : (0 : ℝ) < (10 : ℝ) ^ (50 : ℕ) := by positivity
  have hcertR : (K : ℝ) * (log3Hi 50 56 44 : ℝ) < (S : ℝ) * (log2Lo 50 56 44 : ℝ) := by
    exact_mod_cast hcert
  have hlog : (K : ℝ) * Real.log 3 < (S : ℝ) * Real.log 2 := by
    have h1 : (K : ℝ) * ((10 : ℝ) ^ (50 : ℕ) * Real.log 3) ≤ (K : ℝ) * (log3Hi 50 56 44 : ℝ) :=
      mul_le_mul_of_nonneg_left h3hi (Nat.cast_nonneg K)
    have h2 : (S : ℝ) * (log2Lo 50 56 44 : ℝ) ≤ (S : ℝ) * ((10 : ℝ) ^ (50 : ℕ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left h2lo (Nat.cast_nonneg S)
    have h3 : (10 : ℝ) ^ (50 : ℕ) * ((K : ℝ) * Real.log 3) <
        (10 : ℝ) ^ (50 : ℕ) * ((S : ℝ) * Real.log 2) := by linarith
    exact lt_of_mul_lt_mul_left h3 h10.le
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
  exact_mod_cast hexp

/-- **Concrete Convergent Survivor Caps (`wave31a_convergent_survivor_caps`):**
Unconditional exact polynomial zero-residue survivor caps (and exponential collapse inside Wave 29R's
`dualViseSurvivor` clusters) at `q_13`, `q_19`, `q_21`, and `q_43`, certified via T13. -/
theorem wave31a_convergent_survivor_caps :
    (ZeroResidueCompBin 301994 190537).card ≤ 190537 ^ 2 * (82 * 190537 + 1) / 3 ∧
    (ZeroResidueCompBin 630138897 397573379).card ≤ 397573379 ^ 2 * (82 * 397573379 + 1) / 3 ∧
    (ZeroResidueCompBin 10439860591 6586818670).card ≤ 6586818670 ^ 2 * (82 * 6586818670 + 1) / 3 ∧
    (ZeroResidueCompBin 325919355854421968365 205632218873398596256).card ≤
      205632218873398596256 ^ 2 * (82 * 205632218873398596256 + 1) / 3 := by
  have h13 : 3 ^ 190537 < 2 ^ 301994 :=
    three_pow_lt_two_pow_of_log_cert (by decide +kernel)
  have h19 : 3 ^ 397573379 < 2 ^ 630138897 :=
    three_pow_lt_two_pow_of_log_cert (by decide +kernel)
  have h21 : 3 ^ 6586818670 < 2 ^ 10439860591 :=
    three_pow_lt_two_pow_of_log_cert (by decide +kernel)
  have h43 : 3 ^ 205632218873398596256 < 2 ^ 325919355854421968365 :=
    three_pow_lt_two_pow_of_log_cert (by decide +kernel)
  refine ⟨(polynomial_cycle_survivors_all_K.2 (by decide) (by decide) (by norm_num) h13).1,
          (polynomial_cycle_survivors_all_K.2 (by decide) (by decide) (by norm_num) h19).1,
          (polynomial_cycle_survivors_all_K.2 (by decide) (by decide) (by norm_num) h21).1,
          (polynomial_cycle_survivors_all_K.2 (by decide) (by decide) (by norm_num) h43).1⟩

end Pillar1UniversalMultiplicity

/-! ## Section 2: Pillar 2 — Global Simultaneous Reciprocal Mass & Logarithmic Gap Bound (`Theorem B`) -/

section Pillar2OrbitUnionAndCounting

/-- Verified unconditional raw floor `F = 6,174,023,680` from Wave 17D (`raw_floor_6174023680`). -/
def verifiedFloor : ℕ := 6174023680

/-- A nontrivial primitive positive cycle of frozen `Collatz.iter` (`Collatz/Statement.lean`),
represented by a base point `n` and its minimal positive frozen period `L`. -/
def IsPrimitiveNontrivialFrozenCycle (n L : ℕ) : Prop :=
  IsNontrivialFrozenCycle n L ∧ ∀ t : ℕ, 0 < t → t < L → Collatz.iter t n ≠ n

/-- The finite set of all `L` frozen `Collatz.iter` states along a cycle `(n, L)`. -/
def frozenOrbit (n L : ℕ) : Finset ℕ :=
  (Finset.range L).image (fun j => Collatz.iter j n)

/-- Exact number of frozen `Collatz.step` iterations consumed by `k` steps of `shortStep` from `x`. -/
def shortTicks : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => (if x % 2 = 0 then 1 else 2) + shortTicks k (shortStep x)

/-- Number of odd shortcut steps among the first `k` steps of `shortStep` starting from `x`. -/
def shortOddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => (if x % 2 = 1 then 1 else 0) + shortOddCount k (shortStep x)

private lemma iter_add' (a b n : ℕ) : Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add, Collatz.iter, ih]; rfl

private lemma shortIter_add (a b x : ℕ) : shortIter (a + b) x = shortIter b (shortIter a x) := by
  induction a generalizing x with
  | zero => simp [shortIter]
  | succ a ih => rw [Nat.succ_add, shortIter, ih]; rfl

private lemma oddCount_add_evenCount' (L n : ℕ) : oddCount L n + evenCount L n = L := by
  unfold oddCount evenCount
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range L)
    (p := fun i => Collatz.iter i n % 2 = 1)
  have hnot : (Finset.range L).filter (fun i => ¬ (Collatz.iter i n % 2 = 1)) =
      (Finset.range L).filter (fun i => Collatz.iter i n % 2 = 0) := by
    ext i; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hi, hm⟩ <;> exact ⟨hi, by omega⟩
  rw [hnot, Finset.card_range] at h
  exact h

private lemma shortIter_eq_iter_shortTicks (k x : ℕ) :
    shortIter k x = Collatz.iter (shortTicks k x) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [shortIter, shortTicks]
    rw [ih (shortStep x), shortStep_eq_iter, ← iter_add']

private lemma shortTicks_add (a b x : ℕ) :
    shortTicks (a + b) x = shortTicks a x + shortTicks b (shortIter a x) := by
  induction a generalizing x with
  | zero => simp [shortTicks, shortIter]
  | succ a ih =>
    rw [Nat.succ_add, shortTicks, shortTicks, shortIter, ih (shortStep x), Nat.add_assoc]

private lemma shortTicks_strictMono (x : ℕ) {a b : ℕ} (hab : a < b) :
    shortTicks a x < shortTicks b x := by
  have hsub : b = a + (b - a) := by omega
  rw [hsub, shortTicks_add]
  cases h : b - a with
  | zero => omega
  | succ d =>
    simp only [shortTicks]
    split_ifs <;> omega

private lemma evenCount_add (a b x : ℕ) :
    evenCount (a + b) x = evenCount a x + evenCount b (Collatz.iter a x) := by
  unfold evenCount
  have hsplit : (Finset.range (a + b)).filter (fun i => Collatz.iter i x % 2 = 0) =
      ((Finset.range a).filter (fun i => Collatz.iter i x % 2 = 0)) ∪
      ((Finset.Ico a (a + b)).filter (fun i => Collatz.iter i x % 2 = 0)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hi, hev⟩
      by_cases ha : i < a
      · exact Or.inl ⟨ha, hev⟩
      · exact Or.inr ⟨⟨by omega, hi⟩, hev⟩
    · rintro (⟨hi, hev⟩ | ⟨⟨_, hi⟩, hev⟩) <;> exact ⟨by omega, hev⟩
  have hdisj : Disjoint
      ((Finset.range a).filter (fun i => Collatz.iter i x % 2 = 0))
      ((Finset.Ico a (a + b)).filter (fun i => Collatz.iter i x % 2 = 0)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi1 hi2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  refine Finset.card_bij (fun i _ => i - a) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hi ⊢
    refine ⟨by omega, ?_⟩
    rw [← iter_add', show a + (i - a) = i by omega]
    exact hi.2
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨a + j, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [iter_add']; exact hj.2

private lemma oddCount_add (a b x : ℕ) :
    oddCount (a + b) x = oddCount a x + oddCount b (Collatz.iter a x) := by
  have h1 := oddCount_add_evenCount' (a + b) x
  have h2 := oddCount_add_evenCount' a x
  have h3 := oddCount_add_evenCount' b (Collatz.iter a x)
  have hev := evenCount_add a b x
  omega

private lemma evenCount_shortTicks (k x : ℕ) :
    evenCount (shortTicks k x) x = k ∧ oddCount (shortTicks k x) x = shortOddCount k x := by
  induction k generalizing x with
  | zero => simp [shortTicks, shortOddCount, evenCount, oddCount]
  | succ k ih =>
    simp only [shortTicks, shortOddCount]
    rw [evenCount_add, oddCount_add, ← shortStep_eq_iter]
    obtain ⟨ihE, ihO⟩ := ih (shortStep x)
    by_cases hx : x % 2 = 0
    · simp only [hx, ↓reduceIte, zero_ne_one, zero_add]
      have he1 : evenCount 1 x = 1 := by
        unfold evenCount
        have hs : (Finset.range 1).filter (fun i => Collatz.iter i x % 2 = 0) = {0} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hi, _⟩; omega
          · rintro rfl; exact ⟨by omega, by simpa [Collatz.iter] using hx⟩
        rw [hs, Finset.card_singleton]
      have ho1 : oddCount 1 x = 0 := by have := oddCount_add_evenCount' 1 x; omega
      omega
    · simp only [hx, ↓reduceIte]
      have hx1 : x % 2 = 1 := by omega
      simp only [hx1, ↓reduceIte]
      have he2 : evenCount 2 x = 1 := by
        unfold evenCount
        have hs : (Finset.range 2).filter (fun i => Collatz.iter i x % 2 = 0) = {1} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hi, hev⟩
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
            · simp [Collatz.iter] at hev; omega
            · rfl
          · rintro rfl
            refine ⟨by omega, ?_⟩
            have hstep : Collatz.iter 1 x = 3 * x + 1 := by simp [Collatz.iter, Collatz.step, hx]
            rw [hstep]; omega
        rw [hs, Finset.card_singleton]
      have ho2 : oddCount 2 x = 1 := by have := oddCount_add_evenCount' 2 x; omega
      omega

private lemma iter_shortTicks_pred_even {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    Collatz.iter (shortTicks k x - 1) x % 2 = 0 := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [shortTicks, add_zero]
      by_cases hx : x % 2 = 0
      · simp [hx, Collatz.iter]
      · simp only [hx, ↓reduceIte, show 2 - 1 = 1 by decide]
        have hstep : Collatz.iter 1 x = 3 * x + 1 := by simp [Collatz.iter, Collatz.step, hx]
        rw [hstep]; omega
    · have hst : 1 ≤ shortTicks k (shortStep x) := by
        have hlt := shortTicks_strictMono (shortStep x) hkpos
        simp only [shortTicks] at hlt; omega
      simp only [shortTicks]
      have hsub : (if x % 2 = 0 then 1 else 2) + shortTicks k (shortStep x) - 1 =
          (if x % 2 = 0 then 1 else 2) + (shortTicks k (shortStep x) - 1) := by omega
      rw [hsub, iter_add', ← shortStep_eq_iter]
      exact ih hkpos (shortStep x)

private lemma evenCount_mono (x : ℕ) {a b : ℕ} (hab : a ≤ b) :
    evenCount a x ≤ evenCount b x := by
  unfold evenCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))

private lemma evenCount_lt_of_lt_and_pred_even {x a b : ℕ} (hab : a < b)
    (he : Collatz.iter (b - 1) x % 2 = 0) : evenCount a x < evenCount b x := by
  have hb1 : b = (b - 1) + 1 := by omega
  have hmono : evenCount a x ≤ evenCount (b - 1) x := evenCount_mono x (by omega)
  have hstep : evenCount b x = evenCount (b - 1) x + 1 := by
    rw [hb1, evenCount_add]
    congr 1
    unfold evenCount
    have hs : (Finset.range 1).filter (fun i => Collatz.iter i (Collatz.iter (b - 1) x) % 2 = 0) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, _⟩; omega
      · rintro rfl; exact ⟨by omega, by simpa [Collatz.iter] using he⟩
    rw [hs, Finset.card_singleton]
  omega

private lemma iter_period_pred_even_of_odd {x L : ℕ} (hL : 1 ≤ L) (hcyc : Collatz.iter L x = x)
    (hx : x % 2 = 1) : Collatz.iter (L - 1) x % 2 = 0 := by
  have h1 : Collatz.iter L x = Collatz.step (Collatz.iter (L - 1) x) := by
    have hL1 : L = (L - 1) + 1 := by omega
    conv_lhs => rw [hL1, iter_add']
    rfl
  rw [hcyc] at h1
  by_contra hodd
  have hstep : Collatz.step (Collatz.iter (L - 1) x) = 3 * Collatz.iter (L - 1) x + 1 := by
    unfold Collatz.step; simp [hodd]
  omega

private lemma cycle_shift_preserves_primitive {n L : ℕ} (h : IsPrimitiveNontrivialFrozenCycle n L)
    (i₀ : ℕ) :
    let m := Collatz.iter i₀ n
    IsPrimitiveNontrivialFrozenCycle m L ∧
    oddCount L m = oddCount L n ∧
    evenCount L m = evenCount L n ∧
    frozenOrbit m L = frozenOrbit n L := by
  dsimp only
  obtain ⟨⟨hL, hcyc, hn, hne1⟩, hprim⟩ := h
  set m := Collatz.iter i₀ n
  have hcyc_m : Collatz.iter L m = m := by
    dsimp only [m]; rw [← iter_add', Nat.add_comm, iter_add', hcyc]
  have hm_pos : 0 < m := by
    have : ∀ k y : ℕ, 0 < y → 0 < Collatz.iter k y := by
      intro k; induction k with
      | zero => intro y hy; exact hy
      | succ k ih =>
        intro y hy
        apply ih
        unfold Collatz.step
        split_ifs <;> omega
    exact this i₀ n hn
  have hm_ne1 : ∀ k : ℕ, Collatz.iter k m ≠ 1 := fun k hk => by
    dsimp only [m] at hk; rw [← iter_add'] at hk; exact hne1 (i₀ + k) hk
  have hiter_mul : ∀ q : ℕ, Collatz.iter (q * L) n = n := by
    intro q; induction q with
    | zero => simp [Collatz.iter]
    | succ q ih => rw [Nat.succ_mul, iter_add', ih, hcyc]
  have hiter_mod : ∀ t : ℕ, Collatz.iter t n = Collatz.iter (t % L) n := by
    intro t
    have hdiv : t = (t / L) * L + t % L := by
      have := Nat.div_add_mod t L; linarith
    conv_lhs => rw [hdiv, iter_add', hiter_mul]
  have hprim_m : ∀ t : ℕ, 0 < t → t < L → Collatz.iter t m ≠ m := by
    intro t ht0 htL heq
    have hback : Collatz.iter (L - i₀ % L) m = n := by
      dsimp only [m]
      rw [← iter_add', hiter_mod (i₀ + (L - i₀ % L))]
      have hmod0 : (i₀ + (L - i₀ % L)) % L = 0 := by
        have h1 : i₀ = L * (i₀ / L) + i₀ % L := (Nat.div_add_mod i₀ L).symm
        have hlt : i₀ % L < L := Nat.mod_lt i₀ (by omega)
        have h2 : i₀ + (L - i₀ % L) = L * (i₀ / L + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h2, Nat.mul_mod_right]
      rw [hmod0]; rfl
    have hret : Collatz.iter t n = n := by
      calc Collatz.iter t n = Collatz.iter t (Collatz.iter (L - i₀ % L) m) := by rw [hback]
        _ = Collatz.iter (L - i₀ % L) (Collatz.iter t m) := by rw [← iter_add', Nat.add_comm, iter_add']
        _ = Collatz.iter (L - i₀ % L) m := by rw [heq]
        _ = n := hback
    exact hprim t ht0 htL hret
  have hE_shift : evenCount L m = evenCount L n := by
    have h1 := evenCount_add i₀ L n
    have h2 := evenCount_add L i₀ n
    rw [Nat.add_comm L i₀, hcyc] at h2
    dsimp only [m]; omega
  have hO_shift : oddCount L m = oddCount L n := by
    have h1 := oddCount_add_evenCount' L m
    have h2 := oddCount_add_evenCount' L n
    omega
  have horb : frozenOrbit m L = frozenOrbit n L := by
    ext x
    simp only [frozenOrbit, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, _, rfl⟩
      refine ⟨(i₀ + j) % L, Nat.mod_lt _ (by omega), ?_⟩
      dsimp only [m]; rw [← iter_add']; exact (hiter_mod (i₀ + j)).symm
    · rintro ⟨j, hj, rfl⟩
      set k := (j + L - i₀ % L) % L
      refine ⟨k, Nat.mod_lt _ (by omega), ?_⟩
      dsimp only [m]
      rw [← iter_add', hiter_mod (i₀ + k)]
      have hmod : (i₀ + k) % L = j := by
        have hlt : i₀ % L < L := Nat.mod_lt i₀ (by omega)
        dsimp only [k]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h1 : i₀ = L * (i₀ / L) + i₀ % L := (Nat.div_add_mod i₀ L).symm
        have h2 : i₀ + (j + L - i₀ % L) = L * (i₀ / L + 1) + j := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      rw [hmod]
  exact ⟨⟨⟨hL, hcyc_m, hm_pos, hm_ne1⟩, hprim_m⟩, hO_shift, hE_shift, horb⟩

/-- Canonical minimum element of a primitive nontrivial frozen cycle `(n, L)`. -/
noncomputable def cycleMin (n L : ℕ) : ℕ :=
  if h : (frozenOrbit n L).Nonempty then (frozenOrbit n L).min' h else n

/-- The shortcut cycle state set `{shortIter j (cycleMin n L) | j < evenCount L n}` of `(n, L)`. -/
noncomputable def cycleShortcutSet (n L : ℕ) : Finset ℕ :=
  (Finset.range (evenCount L n)).image (fun j => shortIter j (cycleMin n L))

/-- Core bridge for a single primitive nontrivial frozen cycle `(n, L)`:
connecting frozen `Collatz.iter` to the shortcut cycle `cycleShortcutSet n L`. -/
theorem primitive_cycle_shortcut_spec {n L : ℕ} (h : IsPrimitiveNontrivialFrozenCycle n L) :
    let x₀ := cycleMin n L
    let K := oddCount L n
    let S := evenCount L n
    let O := cycleShortcutSet n L
    1 ≤ K ∧ K < S ∧ K + S = L ∧ 3 ^ K < 2 ^ S ∧
    x₀ % 2 = 1 ∧ verifiedFloor < x₀ ∧
    shortTicks S x₀ = L ∧
    shortIter S x₀ = x₀ ∧
    O ⊆ frozenOrbit n L ∧
    O.card = S ∧
    (O.filter (fun x => x % 2 = 1)).card = K ∧
    (∀ x ∈ O, verifiedFloor < x ∧ ¬ (3 ∣ x) ∧ shortStep x ∈ O) ∧
    Set.InjOn shortStep ↑O ∧
    (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 =
      ∑ x ∈ O.filter (fun x => x % 2 = 1), Real.log (1 + 1 / (3 * (x : ℝ))) := by
  dsimp only
  have hf := frozen_cycle_exact_step_ratio_and_min h.1
  set K := oddCount L n
  set S := evenCount L n
  obtain ⟨hKL, hK1, h32, _, x_min, ⟨i₀, hi₀, hi₀_eq⟩, hx_min, hx_odd, _, _, hx_floor, _, _, _, _⟩ := hf
  have hKS : K < S := by
    by_contra hle
    have h2le : 2 ^ S ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
    have h2lt3 : 2 ^ K < 3 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have hS1 : 1 ≤ S := by omega
  have hL1 : 1 ≤ L := by omega
  have hne_orb : (frozenOrbit n L).Nonempty :=
    ⟨n, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL1, rfl⟩⟩
  have hx₀_eq : cycleMin n L = x_min := by
    unfold cycleMin
    simp only [hne_orb, ↓reduceDIte]
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i₀, Finset.mem_range.mpr hi₀, hi₀_eq⟩)
    · have hmem := Finset.min'_mem (frozenOrbit n L) hne_orb
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      rw [← hj]; exact hx_min j
  have hshift := cycle_shift_preserves_primitive h i₀
  rw [hi₀_eq] at hshift
  obtain ⟨hprim_x, hOx, hEx, horb_x⟩ := hshift
  -- Exact tick matching: `shortTicks S x_min = L`
  have hticks_eq : shortTicks S x_min = L := by
    have he1 : evenCount (shortTicks S x_min) x_min = S := (evenCount_shortTicks S x_min).1
    have he2 : evenCount L x_min = S := hEx
    have hpred1 : Collatz.iter (shortTicks S x_min - 1) x_min % 2 = 0 :=
      iter_shortTicks_pred_even hS1 x_min
    have hpred2 : Collatz.iter (L - 1) x_min % 2 = 0 :=
      iter_period_pred_even_of_odd hL1 hprim_x.1.2.1 hx_odd
    rcases lt_trichotomy (shortTicks S x_min) L with hlt | heq | hgt
    · have := evenCount_lt_of_lt_and_pred_even hlt hpred2; omega
    · exact heq
    · have := evenCount_lt_of_lt_and_pred_even hgt hpred1; omega
  have hret_S : shortIter S x_min = x_min := by
    rw [shortIter_eq_iter_shortTicks, hticks_eq]; exact hprim_x.1.2.1
  -- Injectivity of `j ↦ shortIter j x_min` on `Finset.range S`
  have hinj_j : Set.InjOn (fun j => shortIter j x_min) ↑(Finset.range S) := by
    have hlt_ne : ∀ j₁ j₂ : ℕ, j₁ < j₂ → j₂ < S → shortIter j₁ x_min ≠ shortIter j₂ x_min := by
      intro j₁ j₂ hlt hj₂ heq
      have hstep_eq : shortIter (j₂ - j₁) (shortIter j₁ x_min) = shortIter j₁ x_min := by
        rw [← shortIter_add, show j₁ + (j₂ - j₁) = j₂ by omega, heq]
      have hret_d : shortIter (j₂ - j₁) x_min = x_min := by
        calc shortIter (j₂ - j₁) x_min
            = shortIter (j₂ - j₁) (shortIter S x_min) := by rw [hret_S]
          _ = shortIter (S + (j₂ - j₁)) x_min := (shortIter_add S (j₂ - j₁) x_min).symm
          _ = shortIter (j₁ + (j₂ - j₁) + (S - j₁)) x_min := by congr 1; omega
          _ = shortIter (S - j₁) (shortIter (j₂ - j₁) (shortIter j₁ x_min)) := by
              rw [shortIter_add, shortIter_add]
          _ = shortIter (S - j₁) (shortIter j₁ x_min) := by rw [hstep_eq]
          _ = shortIter S x_min := by rw [← shortIter_add, show j₁ + (S - j₁) = S by omega]
          _ = x_min := hret_S
      have ht_pos : 0 < shortTicks (j₂ - j₁) x_min := by
        have := shortTicks_strictMono x_min (show 0 < j₂ - j₁ by omega)
        simpa [shortTicks] using this
      have ht_lt : shortTicks (j₂ - j₁) x_min < L := by
        rw [← hticks_eq]; exact shortTicks_strictMono x_min (by omega)
      rw [shortIter_eq_iter_shortTicks] at hret_d
      exact hprim_x.2 (shortTicks (j₂ - j₁) x_min) ht_pos ht_lt hret_d
    intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd heq (hlt_ne j₁ j₂ hlt hj₂)
    · rfl
    · exact absurd heq.symm (hlt_ne j₂ j₁ hgt hj₁)
  set O := cycleShortcutSet n L
  have hO_eq : O = (Finset.range S).image (fun j => shortIter j x_min) := by
    dsimp only [O, cycleShortcutSet]; rw [hx₀_eq]
  have hO_sub : O ⊆ frozenOrbit n L := by
    rw [hO_eq, ← horb_x]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    rw [shortIter_eq_iter_shortTicks]
    refine Finset.mem_image.mpr ⟨shortTicks j x_min, Finset.mem_range.mpr ?_, rfl⟩
    rw [← hticks_eq]; exact shortTicks_strictMono x_min hj
  have hO_card : O.card = S := by
    rw [hO_eq, Finset.card_image_of_injOn hinj_j, Finset.card_range]
  have hO_odd_card : (O.filter (fun x => x % 2 = 1)).card = K := by
    have hshort_odd : shortOddCount S x_min = K := by
      have h1 := (evenCount_shortTicks S x_min).2
      rw [hticks_eq, hOx] at h1; exact h1.symm
    have hsum_odd : ∀ k x : ℕ,
        ((Finset.range k).filter (fun j => shortIter j x % 2 = 1)).card = shortOddCount k x := by
      intro k; induction k with
      | zero => intro x; simp [shortOddCount]
      | succ k ih =>
        intro x
        rw [shortOddCount, ← ih (shortStep x)]
        have hsplit : (Finset.range (k + 1)).filter (fun j => shortIter j x % 2 = 1) =
            ((Finset.range 1).filter (fun j => shortIter j x % 2 = 1)) ∪
            ((Finset.Ico 1 (k + 1)).filter (fun j => shortIter j x % 2 = 1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
          constructor
          · rintro ⟨hj, ho⟩
            rcases Nat.eq_zero_or_pos j with rfl | hpos
            · exact Or.inl ⟨by omega, ho⟩
            · exact Or.inr ⟨⟨hpos, hj⟩, ho⟩
          · rintro (⟨hj, ho⟩ | ⟨⟨_, hj⟩, ho⟩) <;> exact ⟨by omega, ho⟩
        have hdisj : Disjoint
            ((Finset.range 1).filter (fun j => shortIter j x % 2 = 1))
            ((Finset.Ico 1 (k + 1)).filter (fun j => shortIter j x % 2 = 1)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
        rw [hsplit, Finset.card_union_of_disjoint hdisj]
        congr 1
        · by_cases hx1 : x % 2 = 1
          · have hs : (Finset.range 1).filter (fun j => shortIter j x % 2 = 1) = {0} := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
              constructor
              · rintro ⟨hj, _⟩; omega
              · rintro rfl; exact ⟨by omega, by simpa [shortIter] using hx1⟩
            rw [hs, Finset.card_singleton]; simp [hx1]
          · have hs : (Finset.range 1).filter (fun j => shortIter j x % 2 = 1) = ∅ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
              rintro ⟨hj, ho⟩
              have hj0 : j = 0 := by omega
              subst hj0; simp [shortIter] at ho; exact hx1 ho
            rw [hs, Finset.card_empty]; simp [hx1]
        · refine Finset.card_bij (fun j _ => j - 1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hj ⊢
            refine ⟨by omega, ?_⟩
            have hj1 : j = (j - 1) + 1 := by omega
            have hstep : shortIter j x = shortIter (j - 1) (shortStep x) := by
              rw [hj1]; rfl
            rw [← hstep]; exact hj.2
          · intro j₁ hj₁ j₂ hj₂ h
            simp only [Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂; omega
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_range] at hj
            refine ⟨j + 1, ?_, by omega⟩
            simp only [Finset.mem_filter, Finset.mem_Ico]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            simpa [shortIter] using hj.2
    rw [← hshort_odd, ← hsum_odd S x_min, hO_eq]
    have himg : ((Finset.range S).image (fun j => shortIter j x_min)).filter (fun x => x % 2 = 1) =
        ((Finset.range S).filter (fun j => shortIter j x_min % 2 = 1)).image (fun j => shortIter j x_min) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, ho⟩; exact ⟨j, ⟨hj, ho⟩, rfl⟩
      · rintro ⟨j, ⟨hj, ho⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, ho⟩
    rw [himg, Finset.card_image_of_injOn]
    exact hinj_j.mono (by intro j hj; exact (Finset.mem_filter.mp hj).1)
  have hO_floor : ∀ x ∈ O, verifiedFloor < x := by
    intro x hx
    have hmem := hO_sub hx
    rcases Finset.mem_image.mp hmem with ⟨j, _, rfl⟩
    have hge := hx_min j
    unfold verifiedFloor; omega
  have hO_closed : ∀ x ∈ O, shortStep x ∈ O := by
    intro x hx
    rw [hO_eq] at hx ⊢
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    have hstep : shortStep (shortIter j x_min) = shortIter (j + 1) x_min := by
      rw [shortIter_add]; rfl
    rw [hstep]
    by_cases hlast : j + 1 < S
    · exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr hlast, rfl⟩
    · have hS_eq : j + 1 = S := by omega
      rw [hS_eq, hret_S]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hO_inj : Set.InjOn shortStep ↑O := by
    intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_coe, hO_eq] at hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j₂, hj₂, rfl⟩
    rw [Finset.mem_range] at hj₁ hj₂
    have hstep : ∀ j, shortStep (shortIter j x_min) = shortIter (j + 1) x_min := fun j => by
      rw [shortIter_add]; rfl
    rw [hstep, hstep] at heq
    have hmod_it : ∀ t, shortIter (t % S) x_min = shortIter t x_min := by
      intro t
      have hmul : ∀ q, shortIter (q * S) x_min = x_min := by
        intro q; induction q with
        | zero => simp [shortIter]
        | succ q ih => rw [Nat.succ_mul, shortIter_add, ih, hret_S]
      have hdiv : t = (t / S) * S + t % S := by have := Nat.div_add_mod t S; linarith
      conv_rhs => rw [hdiv, shortIter_add, hmul]
    rw [← hmod_it (j₁ + 1), ← hmod_it (j₂ + 1)] at heq
    have hmod_eq : (j₁ + 1) % S = (j₂ + 1) % S :=
      hinj_j (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
        (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) heq
    have hj_eq : j₁ = j₂ := by
      by_cases c1 : j₁ + 1 < S <;> by_cases c2 : j₂ + 1 < S
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod_eq; omega
      · rw [Nat.mod_eq_of_lt c1, show j₂ + 1 = S by omega, Nat.mod_self] at hmod_eq; omega
      · rw [Nat.mod_eq_of_lt c2, show j₁ + 1 = S by omega, Nat.mod_self] at hmod_eq; omega
      · omega
    rw [hj_eq]
  have hO_surj : ∀ x ∈ O, ∃ y ∈ O, shortStep y = x := by
    intro x hx
    rw [hO_eq] at hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · refine ⟨shortIter (S - 1) x_min, ?_, ?_⟩
      · rw [hO_eq]; exact Finset.mem_image.mpr ⟨S - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · rw [show shortStep (shortIter (S - 1) x_min) = shortIter S x_min by
          rw [show S = (S - 1) + 1 by omega, shortIter_add]; rfl, hret_S]; rfl
    · refine ⟨shortIter (j - 1) x_min, ?_, ?_⟩
      · rw [hO_eq]; exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · rw [show shortStep (shortIter (j - 1) x_min) = shortIter j x_min by
          rw [show j = (j - 1) + 1 by omega, shortIter_add]; rfl]
  have hO_no3 : ∀ x ∈ O, ¬ (3 ∣ x) := by
    by_contra hex
    push Not at hex
    set M3 := O.filter (fun x => 3 ∣ x)
    have hne3 : M3.Nonempty := by
      rcases hex with ⟨x, hx, hd⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hd⟩⟩
    set xm := M3.max' hne3
    have hxm_mem : xm ∈ M3 := Finset.max'_mem M3 hne3
    have hxm_O : xm ∈ O := (Finset.mem_filter.mp hxm_mem).1
    have hxm_3 : 3 ∣ xm := (Finset.mem_filter.mp hxm_mem).2
    have hxm_pos : 0 < xm := lt_trans (by decide : 0 < verifiedFloor) (hO_floor xm hxm_O)
    obtain ⟨y, hyO, hy_eq⟩ := hO_surj xm hxm_O
    have hy_even : y % 2 = 0 := by
      by_contra hodd
      have h1 : shortStep y = (3 * y + 1) / 2 := by unfold shortStep; simp [hodd]
      rw [h1] at hy_eq
      have h2 : 2 * xm = 3 * y + 1 := by omega
      rcases hxm_3 with ⟨q, hq⟩
      omega
    have hy_val : y = 2 * xm := by
      have h1 : shortStep y = y / 2 := by unfold shortStep; simp [hy_even]
      rw [h1] at hy_eq; omega
    have hy_3 : 3 ∣ y := by rw [hy_val]; exact dvd_mul_of_dvd_right hxm_3 2
    have hy_M3 : y ∈ M3 := Finset.mem_filter.mpr ⟨hyO, hy_3⟩
    have hle : y ≤ xm := Finset.le_max' M3 y hy_M3
    omega
  -- Exact logarithmic gap identity from permutation invariance of `∏ x ∈ O, (shortStep x / x) = 1`
  have hlog_id : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 =
      ∑ x ∈ O.filter (fun x => x % 2 = 1), Real.log (1 + 1 / (3 * (x : ℝ))) := by
    have hprod_eq : (∏ x ∈ O, (shortStep x : ℝ)) = ∏ x ∈ O, (x : ℝ) :=
      Finset.prod_bij (fun x _ => shortStep x)
        (fun x hx => hO_closed x hx)
        (fun x₁ hx₁ x₂ hx₂ h => hO_inj hx₁ hx₂ h)
        (fun y hy => by rcases hO_surj y hy with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)
        (fun _ _ => rfl)
    have hprod_pos : (0 : ℝ) < ∏ x ∈ O, (x : ℝ) :=
      Finset.prod_pos fun x hx => by
        have := hO_floor x hx; unfold verifiedFloor at this; positivity
    have hprod_ratio : (∏ x ∈ O, ((shortStep x : ℝ) / (x : ℝ))) = 1 := by
      rw [Finset.prod_div_distrib, hprod_eq, div_self hprod_pos.ne']
    have hsplit : O = O.filter (fun x => x % 2 = 0) ∪ O.filter (fun x => x % 2 = 1) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx; rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
        · exact Or.inl ⟨hx, h0⟩
        · exact Or.inr ⟨hx, h1⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj : Disjoint (O.filter (fun x => x % 2 = 0)) (O.filter (fun x => x % 2 = 1)) := by
      rw [Finset.disjoint_filter]; intro x _ h0 h1; omega
    have hcard_ev : (O.filter (fun x => x % 2 = 0)).card = S - K := by
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [← hsplit, hO_card, hO_odd_card] at hsum; omega
    have hev_prod : ∏ x ∈ O.filter (fun x => x % 2 = 0), ((shortStep x : ℝ) / (x : ℝ)) =
        (1 / 2 : ℝ) ^ (S - K) := by
      have hcongr : ∀ x ∈ O.filter (fun x => x % 2 = 0),
          ((shortStep x : ℝ) / (x : ℝ)) = (1 / 2 : ℝ) := by
        intro x hx
        have hxO := (Finset.mem_filter.mp hx).1
        have hxev := (Finset.mem_filter.mp hx).2
        have hxpos : (0 : ℝ) < (x : ℝ) := by
          have := hO_floor x hxO; unfold verifiedFloor at this; positivity
        have hstep : shortStep x = x / 2 := by unfold shortStep; simp [hxev]
        have h2 : 2 * shortStep x = x := by omega
        have h2R : (2 : ℝ) * (shortStep x : ℝ) = (x : ℝ) := by exact_mod_cast h2
        field_simp [hxpos.ne']; linarith
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard_ev]
    have hodd_prod : ∏ x ∈ O.filter (fun x => x % 2 = 1), ((shortStep x : ℝ) / (x : ℝ)) =
        (3 / 2 : ℝ) ^ K * ∏ x ∈ O.filter (fun x => x % 2 = 1), (1 + 1 / (3 * (x : ℝ))) := by
      have hcongr : ∀ x ∈ O.filter (fun x => x % 2 = 1),
          ((shortStep x : ℝ) / (x : ℝ)) = (3 / 2 : ℝ) * (1 + 1 / (3 * (x : ℝ))) := by
        intro x hx
        have hxO := (Finset.mem_filter.mp hx).1
        have hxod := (Finset.mem_filter.mp hx).2
        have hxpos : (0 : ℝ) < (x : ℝ) := by
          have := hO_floor x hxO; unfold verifiedFloor at this; positivity
        have hne0 : ¬ (x % 2 = 0) := by omega
        have hstep : shortStep x = (3 * x + 1) / 2 := by unfold shortStep; simp [hne0]
        have h2 : 2 * shortStep x = 3 * x + 1 := by omega
        have h2R : (2 : ℝ) * (shortStep x : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast h2
        field_simp [hxpos.ne']; linarith
      rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_const, hO_odd_card]
    rw [hsplit, Finset.prod_union hdisj, hev_prod, hodd_prod] at hprod_ratio
    have hcomb : (1 / 2 : ℝ) ^ (S - K) * ((3 / 2 : ℝ) ^ K *
        ∏ x ∈ O.filter (fun x => x % 2 = 1), (1 + 1 / (3 * (x : ℝ)))) =
        ((3 : ℝ) ^ K / (2 : ℝ) ^ S) *
        ∏ x ∈ O.filter (fun x => x % 2 = 1), (1 + 1 / (3 * (x : ℝ))) := by
      rw [div_pow, div_pow, one_pow]
      have h2eq : (2 : ℝ) ^ (S - K) * (2 : ℝ) ^ K = (2 : ℝ) ^ S := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hKS)]
      field_simp; rw [← h2eq]
    rw [hcomb] at hprod_ratio
    have hprod_one_pos : ∀ x ∈ O.filter (fun x => x % 2 = 1), (1 + 1 / (3 * (x : ℝ))) ≠ 0 := by
      intro x hx
      have hxpos : (0 : ℝ) < (x : ℝ) := by
        have := hO_floor x (Finset.mem_filter.mp hx).1; unfold verifiedFloor at this; positivity
      positivity
    have hprod_eq2 : (2 : ℝ) ^ S / (3 : ℝ) ^ K =
        ∏ x ∈ O.filter (fun x => x % 2 = 1), (1 + 1 / (3 * (x : ℝ))) := by
      have h3ne : (3 : ℝ) ^ K ≠ 0 := by positivity
      have h2ne : (2 : ℝ) ^ S ≠ 0 := by positivity
      field_simp at hprod_ratio ⊢
      linarith
    have hlog := congrArg Real.log hprod_eq2
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_prod hprod_one_pos] at hlog
    exact hlog
  refine ⟨hK1, hKS, hKL, h32, by rwa [hx₀_eq], by rw [hx₀_eq]; unfold verifiedFloor; omega,
          by rwa [hx₀_eq], by rwa [hx₀_eq], hO_sub, hO_card, hO_odd_card,
          fun x hx => ⟨hO_floor x hx, hO_no3 x hx, hO_closed x hx⟩, hO_inj, hlog_id⟩

/-- A finite collection of distinct nontrivial primitive positive cycles of frozen `Collatz.iter`:
each entry `(n, L)` is primitive and nontrivial, and distinct entries have disjoint frozen orbits. -/
def IsDistinctPrimitiveCycleSet (C : Finset (ℕ × ℕ)) : Prop :=
  (∀ c ∈ C, IsPrimitiveNontrivialFrozenCycle c.1 c.2) ∧
  (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → Disjoint (frozenOrbit c₁.1 c₁.2) (frozenOrbit c₂.1 c₂.2))

/-- The union `P` of shortcut cycle states across all distinct primitive cycles in `C`. -/
noncomputable def cycleUnionStates (C : Finset (ℕ × ℕ)) : Finset ℕ :=
  C.biUnion (fun c => cycleShortcutSet c.1 c.2)

/-- **Pillar 2A (`periodic_union_properties`):**
For ANY finite collection `C` of distinct nontrivial primitive positive cycles of frozen
`Collatz.iter`, the union `P = cycleUnionStates C` of their shortcut cycle states satisfies:
1. Every `x ∈ P` satisfies `verifiedFloor < x` (`6,174,023,680 < x`);
2. No `x ∈ P` is divisible by `3`;
3. `shortStep` maps `P` bijectively onto `P` (closed, injective, surjective), and hence
   `shortIter n` is injective on `P` and maps `P` into `P` for every `n : ℕ`;
4. The total logarithmic gap across `C` equals
   `∑ x ∈ P.filter (· % 2 = 1), Real.log (1 + 1 / (3 * x))`. -/
theorem periodic_union_properties {C : Finset (ℕ × ℕ)} (hC : IsDistinctPrimitiveCycleSet C) :
    let P := cycleUnionStates C
    (∀ x ∈ P, verifiedFloor < x) ∧
    (∀ x ∈ P, ¬ (3 ∣ x)) ∧
    (∀ x ∈ P, shortStep x ∈ P) ∧
    Set.InjOn shortStep ↑P ∧
    (∀ y ∈ P, ∃ x ∈ P, shortStep x = y) ∧
    (∀ n : ℕ, (∀ x ∈ P, shortIter n x ∈ P) ∧ Set.InjOn (shortIter n) ↑P) ∧
    (∑ c ∈ C, ((evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3) =
      ∑ x ∈ P.filter (fun x => x % 2 = 1), Real.log (1 + 1 / (3 * (x : ℝ)))) := by
  dsimp only
  set P := cycleUnionStates C
  have hdisj_short : Set.PairwiseDisjoint (↑C : Set (ℕ × ℕ)) (fun c => cycleShortcutSet c.1 c.2) := by
    intro c₁ hc₁ c₂ hc₂ hne
    have h1 := (primitive_cycle_shortcut_spec (hC.1 c₁ hc₁)).2.2.2.2.2.2.2.2.1
    have h2 := (primitive_cycle_shortcut_spec (hC.1 c₂ hc₂)).2.2.2.2.2.2.2.2.1
    exact (hC.2 c₁ hc₁ c₂ hc₂ hne).mono h1 h2
  have hfloor : ∀ x ∈ P, verifiedFloor < x := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨c, hc, hxc⟩
    exact ((primitive_cycle_shortcut_spec (hC.1 c hc)).2.2.2.2.2.2.2.2.2.2.2.1 x hxc).1
  have hno3 : ∀ x ∈ P, ¬ (3 ∣ x) := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨c, hc, hxc⟩
    exact ((primitive_cycle_shortcut_spec (hC.1 c hc)).2.2.2.2.2.2.2.2.2.2.2.1 x hxc).2.1
  have hclosed : ∀ x ∈ P, shortStep x ∈ P := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨c, hc, hxc⟩
    exact Finset.mem_biUnion.mpr ⟨c, hc,
      ((primitive_cycle_shortcut_spec (hC.1 c hc)).2.2.2.2.2.2.2.2.2.2.2.1 x hxc).2.2⟩
  have hinj : Set.InjOn shortStep ↑P := by
    intro x₁ hx₁ x₂ hx₂ heq
    rcases Finset.mem_biUnion.mp hx₁ with ⟨c₁, hc₁, hxc₁⟩
    rcases Finset.mem_biUnion.mp hx₂ with ⟨c₂, hc₂, hxc₂⟩
    have hstep1 := ((primitive_cycle_shortcut_spec (hC.1 c₁ hc₁)).2.2.2.2.2.2.2.2.2.2.2.1 x₁ hxc₁).2.2
    have hstep2 := ((primitive_cycle_shortcut_spec (hC.1 c₂ hc₂)).2.2.2.2.2.2.2.2.2.2.2.1 x₂ hxc₂).2.2
    have hc_eq : c₁ = c₂ := by
      by_contra hne
      have hd := hdisj_short hc₁ hc₂ hne
      rw [heq] at hstep1
      exact Finset.disjoint_left.mp hd hstep1 hstep2
    subst hc_eq
    exact (primitive_cycle_shortcut_spec (hC.1 c₁ hc₁)).2.2.2.2.2.2.2.2.2.2.2.2.1 hxc₁ hxc₂ heq
  have hsurj : ∀ y ∈ P, ∃ x ∈ P, shortStep x = y := by
    have himg : P.image shortStep = P := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact hclosed x hx
      · rw [Finset.card_image_of_injOn hinj]
    intro y hy
    rw [← himg] at hy
    exact Finset.mem_image.mp hy
  have hiter_prop : ∀ n : ℕ, (∀ x ∈ P, shortIter n x ∈ P) ∧ Set.InjOn (shortIter n) ↑P := by
    intro n
    induction n with
    | zero => exact ⟨fun x hx => hx, fun _ _ _ _ h => h⟩
    | succ n ih =>
      refine ⟨fun x hx => ih.1 (shortStep x) (hclosed x hx), ?_⟩
      intro x₁ hx₁ x₂ hx₂ heq
      exact hinj hx₁ hx₂ (ih.2 (hclosed x₁ hx₁) (hclosed x₂ hx₂) heq)
  have hgap_sum : ∑ c ∈ C, ((evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3) =
      ∑ x ∈ P.filter (fun x => x % 2 = 1), Real.log (1 + 1 / (3 * (x : ℝ))) := by
    have hfilt : P.filter (fun x => x % 2 = 1) =
        C.biUnion (fun c => (cycleShortcutSet c.1 c.2).filter (fun x => x % 2 = 1)) := by
      ext x
      simp only [P, cycleUnionStates, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨c, hc, hxc⟩, ho⟩; exact ⟨c, hc, hxc, ho⟩
      · rintro ⟨c, hc, hxc, ho⟩; exact ⟨⟨c, hc, hxc⟩, ho⟩
    rw [hfilt, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun c hc => ?_
      exact (primitive_cycle_shortcut_spec (hC.1 c hc)).2.2.2.2.2.2.2.2.2.2.2.2.2
    · intro c₁ hc₁ c₂ hc₂ hne
      exact (hdisj_short hc₁ hc₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  exact ⟨hfloor, hno3, hclosed, hinj, hsurj, hiter_prop, hgap_sum⟩

/-! ### 2.2 Exact Shortcut Affine Bound, Parity-Vector Uniqueness & Counting Recurrence -/

/-- Exact length-`n` parity vector `i ↦ decide (shortIter i x % 2 = 1)` under `shortStep`. -/
def shortParVec (n x : ℕ) : Fin n → Bool :=
  fun i => decide (shortIter i.1 x % 2 = 1)

private lemma shortOddCount_eq_onesCount (n x : ℕ) :
    shortOddCount n x = onesCount (shortParVec n x) := by
  induction n generalizing x with
  | zero => simp [shortOddCount, onesCount]
  | succ n ih =>
    rw [shortOddCount, ih (shortStep x)]
    unfold onesCount
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin (n + 1) => i.1 = 0 ∧ shortParVec (n + 1) x i = true))
        (Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≠ 0 ∧ shortParVec (n + 1) x i = true)) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2.1 h1.1
    have hunion :
        Finset.univ.filter (fun i : Fin (n + 1) => shortParVec (n + 1) x i = true) =
        Finset.univ.filter (fun i : Fin (n + 1) => i.1 = 0 ∧ shortParVec (n + 1) x i = true) ∪
        Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≠ 0 ∧ shortParVec (n + 1) x i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      by_cases h0 : i.1 = 0 <;> simp [h0]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    congr 1
    · by_cases hx : x % 2 = 1
      · simp only [hx, ↓reduceIte]
        have hs : Finset.univ.filter (fun i : Fin (n + 1) => i.1 = 0 ∧ shortParVec (n + 1) x i = true) =
            {⟨0, Nat.succ_pos n⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hi, _⟩; exact Fin.ext hi
          · rintro rfl; exact ⟨rfl, by simp [shortParVec, shortIter, hx]⟩
        rw [hs, Finset.card_singleton]
      · simp only [hx, ↓reduceIte]
        have hs : Finset.univ.filter (fun i : Fin (n + 1) => i.1 = 0 ∧ shortParVec (n + 1) x i = true) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hi, hbt⟩
          have hfin : i = ⟨0, Nat.succ_pos n⟩ := Fin.ext hi
          rw [hfin] at hbt
          simp only [shortParVec, shortIter] at hbt
          exact hx (of_decide_eq_true hbt)
        rw [hs, Finset.card_empty]
    · symm
      refine Finset.card_bij (fun i hi => ⟨i.1 - 1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have := i.2; omega⟩) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, shortParVec, decide_eq_true_eq] at hi ⊢
        have hi1 : i.1 = (i.1 - 1) + 1 := by omega
        have hstep : shortIter i.1 x = shortIter (i.1 - 1) (shortStep x) := by
          rw [hi1]; rfl
        rw [← hstep]; exact hi.2
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have hv : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, shortParVec, decide_eq_true_eq] at hj
        refine ⟨⟨j.1 + 1, by have := j.2; omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, shortParVec, decide_eq_true_eq]
        exact ⟨by omega, by simpa [shortIter] using hj⟩

/-- **Exact Shortcut Affine Upper Bound (`shortIter_affine_bound`):**
For EVERY `n, x : ℕ`, letting `k := shortOddCount n x`:
`3 * 2^n * shortIter n x ≤ 3^k * (3 * x + 2^n)`. -/
theorem shortIter_affine_bound (n x : ℕ) :
    3 * 2 ^ n * shortIter n x ≤ 3 ^ shortOddCount n x * (3 * x + 2 ^ n) := by
  -- Prove exact `∃ c, 2^n * shortIter n x = 3^k * x + c ∧ 3 * c ≤ 3^k * 2^n` by induction on `n`!
  suffices h : ∃ c : ℕ, 2 ^ n * shortIter n x = 3 ^ shortOddCount n x * x + c ∧
      3 * c ≤ 3 ^ shortOddCount n x * 2 ^ n by
    rcases h with ⟨c, h1, h2⟩
    calc 3 * 2 ^ n * shortIter n x = 3 * (2 ^ n * shortIter n x) := by ring
      _ = 3 * (3 ^ shortOddCount n x * x + c) := by rw [h1]
      _ = 3 ^ shortOddCount n x * (3 * x) + 3 * c := by ring
      _ ≤ 3 ^ shortOddCount n x * (3 * x) + 3 ^ shortOddCount n x * 2 ^ n := Nat.add_le_add_left h2 _
      _ = 3 ^ shortOddCount n x * (3 * x + 2 ^ n) := by ring
  induction n generalizing x with
  | zero => exact ⟨0, by simp [shortIter, shortOddCount], by simp⟩
  | succ n ih =>
    obtain ⟨c, h1, h2⟩ := ih (shortStep x)
    rw [shortIter, shortOddCount]
    by_cases hx : x % 2 = 0
    · have hx1 : ¬ (x % 2 = 1) := by omega
      have hstep : shortStep x = x / 2 := by unfold shortStep; simp [hx]
      have h2x : 2 * shortStep x = x := by omega
      simp only [hx1, ↓reduceIte, zero_add]
      refine ⟨2 * c, ?_, ?_⟩
      · calc 2 ^ (n + 1) * shortIter n (shortStep x)
            = 2 * (2 ^ n * shortIter n (shortStep x)) := by rw [pow_succ]; ring
          _ = 2 * (3 ^ shortOddCount n (shortStep x) * shortStep x + c) := by rw [h1]
          _ = 3 ^ shortOddCount n (shortStep x) * (2 * shortStep x) + 2 * c := by ring
          _ = 3 ^ shortOddCount n (shortStep x) * x + 2 * c := by rw [h2x]
      · calc 3 * (2 * c) = 2 * (3 * c) := by ring
          _ ≤ 2 * (3 ^ shortOddCount n (shortStep x) * 2 ^ n) := Nat.mul_le_mul_left 2 h2
          _ = 3 ^ shortOddCount n (shortStep x) * 2 ^ (n + 1) := by rw [pow_succ]; ring
    · have hx1 : x % 2 = 1 := by omega
      have hstep : shortStep x = (3 * x + 1) / 2 := by unfold shortStep; simp [hx]
      have h2x : 2 * shortStep x = 3 * x + 1 := by omega
      simp only [hx1, ↓reduceIte]
      set k := shortOddCount n (shortStep x)
      refine ⟨3 ^ k + 2 * c, ?_, ?_⟩
      · calc 2 ^ (n + 1) * shortIter n (shortStep x)
            = 2 * (2 ^ n * shortIter n (shortStep x)) := by rw [pow_succ]; ring
          _ = 2 * (3 ^ k * shortStep x + c) := by rw [h1]
          _ = 3 ^ k * (2 * shortStep x) + 2 * c := by ring
          _ = 3 ^ k * (3 * x + 1) + 2 * c := by rw [h2x]
          _ = 3 ^ (1 + k) * x + (3 ^ k + 2 * c) := by rw [pow_add, pow_one]; ring
      · have h2pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
        calc 3 * (3 ^ k + 2 * c) = 3 * 3 ^ k + 2 * (3 * c) := by ring
          _ ≤ 3 * 3 ^ k * 2 ^ n + 2 * (3 ^ k * 2 ^ n) := by
              have ha : 3 * 3 ^ k ≤ 3 * 3 ^ k * 2 ^ n := Nat.le_mul_of_pos_right _ h2pos
              have hb : 2 * (3 * c) ≤ 2 * (3 ^ k * 2 ^ n) := Nat.mul_le_mul_left 2 h2
              omega
          _ = 5 * (3 ^ k * 2 ^ n) := by ring
          _ ≤ 6 * (3 ^ k * 2 ^ n) := Nat.mul_le_mul_right _ (by decide)
          _ = 3 ^ (1 + k) * 2 ^ (n + 1) := by rw [pow_add, pow_one, pow_succ]; ring

/-- Exact parity-vector residue uniqueness: `shortParVec n x = shortParVec n y → x % 2^n = y % 2^n`. -/
theorem mod_two_pow_eq_of_shortParVec_eq (n : ℕ) :
    ∀ x y : ℕ, shortParVec n x = shortParVec n y → x % 2 ^ n = y % 2 ^ n := by
  induction n with
  | zero => intro x y _; simp [Nat.mod_one]
  | succ n ih =>
    intro x y hvec
    have h0 : x % 2 = y % 2 := by
      have hv0 := congrFun hvec ⟨0, Nat.succ_pos n⟩
      simp only [shortParVec, shortIter] at hv0
      have hiff : (x % 2 = 1) ↔ (y % 2 = 1) := by
        constructor
        · intro hx1; exact of_decide_eq_true (hv0 ▸ decide_eq_true hx1)
        · intro hy1; exact of_decide_eq_true (hv0.symm ▸ decide_eq_true hy1)
      omega
    have htail : shortParVec n (shortStep x) = shortParVec n (shortStep y) := by
      funext i
      have hvi := congrFun hvec ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
      exact hvi
    have hmod_step : shortStep x % 2 ^ n = shortStep y % 2 ^ n := ih (shortStep x) (shortStep y) htail
    by_cases hx : x % 2 = 0
    · have hy : y % 2 = 0 := by omega
      have hsx : shortStep x = x / 2 := by unfold shortStep; simp [hx]
      have hsy : shortStep y = y / 2 := by unfold shortStep; simp [hy]
      rw [hsx, hsy] at hmod_step
      have hdivx : x = 2 * (x / 2) := by omega
      have hdivy : y = 2 * (y / 2) := by omega
      rw [pow_succ', hdivx, hdivy, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod_step]
    · have hx1 : x % 2 = 1 := by omega
      have hy1 : y % 2 = 1 := by omega
      have hy0 : ¬ (y % 2 = 0) := by omega
      have hsx : shortStep x = (3 * x + 1) / 2 := by unfold shortStep; simp [hx]
      have hsy : shortStep y = (3 * y + 1) / 2 := by unfold shortStep; simp [hy0]
      rw [hsx, hsy] at hmod_step
      -- `2 * shortStep x = 3 * x + 1`, so `(3 * x + 1) % 2^(n+1) = (3 * y + 1) % 2^(n+1)`!
      have h3mod : (3 * x + 1) % 2 ^ (n + 1) = (3 * y + 1) % 2 ^ (n + 1) := by
        have h2x : 3 * x + 1 = 2 * ((3 * x + 1) / 2) := by omega
        have h2y : 3 * y + 1 = 2 * ((3 * y + 1) / 2) := by omega
        rw [pow_succ', h2x, h2y, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod_step]
      -- Since `Nat.Coprime (2^(n+1)) 3`, `x % 2^(n+1) = y % 2^(n+1)`!
      have hcop : Nat.Coprime (2 ^ (n + 1)) 3 := Nat.Coprime.pow_left (n + 1) (by decide)
      have hdvd_of_mod : ∀ a b : ℕ, a ≤ b → a % 2 ^ (n + 1) = b % 2 ^ (n + 1) →
          2 ^ (n + 1) ∣ (b - a) := by
        intro a b hab hm
        have ha : a = 2 ^ (n + 1) * (a / 2 ^ (n + 1)) + a % 2 ^ (n + 1) := (Nat.div_add_mod _ _).symm
        have hb : b = 2 ^ (n + 1) * (b / 2 ^ (n + 1)) + b % 2 ^ (n + 1) := (Nat.div_add_mod _ _).symm
        refine ⟨b / 2 ^ (n + 1) - a / 2 ^ (n + 1), ?_⟩
        have hdiv_le : a / 2 ^ (n + 1) ≤ b / 2 ^ (n + 1) := Nat.div_le_div_right hab
        rw [Nat.mul_sub_left_distrib]; omega
      rcases le_total x y with hle | hle
      · have hd3 : 2 ^ (n + 1) ∣ 3 * (y - x) := by
          have heq : 3 * (y - x) = (3 * y + 1) - (3 * x + 1) := by rw [Nat.mul_sub_left_distrib]; omega
          rw [heq]; exact hdvd_of_mod _ _ (by omega) h3mod
        rcases hcop.dvd_of_dvd_mul_left hd3 with ⟨q, hq⟩
        have hy_eq : y = x + 2 ^ (n + 1) * q := by omega
        rw [hy_eq, Nat.add_mul_mod_self_left]
      · have hd3 : 2 ^ (n + 1) ∣ 3 * (x - y) := by
          have heq : 3 * (x - y) = (3 * x + 1) - (3 * y + 1) := by rw [Nat.mul_sub_left_distrib]; omega
          rw [heq]; exact hdvd_of_mod _ _ (by omega) h3mod.symm
        rcases hcop.dvd_of_dvd_mul_left hd3 with ⟨q, hq⟩
        have hx_eq : x = y + 2 ^ (n + 1) * q := by omega
        rw [hx_eq, Nat.add_mul_mod_self_left]

/-- In `(F, F + g * 2^n]` (`g ≥ 3`), among elements with a fixed residue mod `2^n` and NOT divisible
by `3`, there are at most `g - 1` elements (since at least one of the first 3 AP terms is `0 mod 3`). -/
private lemma card_fiber_no_mult3_le (F n g : ℕ) (hg : 3 ≤ g) (S : Finset ℕ)
    (hS : ∀ x ∈ S, F < x ∧ x ≤ F + g * 2 ^ n ∧ ¬ (3 ∣ x))
    (hmod : ∀ x ∈ S, ∀ y ∈ S, x % 2 ^ n = y % 2 ^ n) :
    S.card ≤ g - 1 := by
  have h2pos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  -- Every `x ∈ S` writes uniquely as `x = a₀ + q * 2^n` where `a₀ = F + 1 + ((x₀ - (F + 1)) % 2^n)`
  -- and `q ∈ Finset.range g`!
  set a₀ := F + 1 + (x₀ - (F + 1)) % 2 ^ n
  have ha₀_mod : a₀ % 2 ^ n = x₀ % 2 ^ n := by
    have hx₀_gt : F + 1 ≤ x₀ := (hS x₀ hx₀).1
    have hdiv := Nat.div_add_mod (x₀ - (F + 1)) (2 ^ n)
    have hx₀_eq : x₀ = a₀ + 2 ^ n * ((x₀ - (F + 1)) / 2 ^ n) := by dsimp only [a₀]; omega
    rw [hx₀_eq, Nat.add_mul_mod_self_left]
  -- Among `q ∈ {0, 1, 2}`, there exists `q_bad < 3 ≤ g` with `3 ∣ (a₀ + q_bad * 2^n)`!
  have hbad : ∃ q_bad < g, 3 ∣ (a₀ + q_bad * 2 ^ n) := by
    have h2m : 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
      have hcop : Nat.Coprime (2 ^ n) 3 := Nat.Coprime.pow_left n (by decide)
      have hnd : ¬ (3 ∣ 2 ^ n) := fun hd => by
        have h1 : 3 ∣ 1 := by have := Nat.dvd_gcd hd (dvd_refl 3); rwa [hcop.gcd_eq_one] at this
        omega
      omega
    rcases h2m with h21 | h22
    · refine ⟨(3 - a₀ % 3) % 3, by omega, ?_⟩
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, h21]
      omega
    · refine ⟨(2 * (3 - a₀ % 3)) % 3, by omega, ?_⟩
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, h22]
      omega
  rcases hbad with ⟨q_bad, hq_bad_lt, hq_bad_dvd⟩
  have hsub_mod_eq : ∀ x ∈ S, (x - (F + 1)) % 2 ^ n = (x₀ - (F + 1)) % 2 ^ n := by
    intro x hx
    have hxs := hS x hx
    have hx₀s := hS x₀ hx₀
    have hxm : x % 2 ^ n = x₀ % 2 ^ n := hmod x hx x₀ hx₀
    have hdvd_of_mod : ∀ a b : ℕ, a ≤ b → a % 2 ^ n = b % 2 ^ n → 2 ^ n ∣ (b - a) := by
      intro a b hab hm
      have ha : a = 2 ^ n * (a / 2 ^ n) + a % 2 ^ n := (Nat.div_add_mod _ _).symm
      have hb : b = 2 ^ n * (b / 2 ^ n) + b % 2 ^ n := (Nat.div_add_mod _ _).symm
      refine ⟨b / 2 ^ n - a / 2 ^ n, ?_⟩
      have hdiv_le : a / 2 ^ n ≤ b / 2 ^ n := Nat.div_le_div_right hab
      rw [Nat.mul_sub_left_distrib]; omega
    rcases le_total x x₀ with hle | hle
    · rcases hdvd_of_mod x x₀ hle hxm with ⟨q, hq⟩
      have heq : x₀ - (F + 1) = (x - (F + 1)) + 2 ^ n * q := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    · rcases hdvd_of_mod x₀ x hle hxm.symm with ⟨q, hq⟩
      have heq : x - (F + 1) = (x₀ - (F + 1)) + 2 ^ n * q := by omega
      rw [heq, Nat.add_mul_mod_self_left]
  have ha_le : ∀ x ∈ S, a₀ ≤ x ∧ 2 ^ n ∣ (x - a₀) := by
    intro x hx
    have hxs := hS x hx
    have hxm : x % 2 ^ n = a₀ % 2 ^ n := (hmod x hx x₀ hx₀).trans ha₀_mod.symm
    have h1 : x - (F + 1) = 2 ^ n * ((x - (F + 1)) / 2 ^ n) + (x - (F + 1)) % 2 ^ n :=
      (Nat.div_add_mod _ _).symm
    have h2 : (x - (F + 1)) % 2 ^ n = (x₀ - (F + 1)) % 2 ^ n := hsub_mod_eq x hx
    have ha₀_le : a₀ ≤ x := by dsimp only [a₀]; omega
    refine ⟨ha₀_le, ?_⟩
    have hx1 : x = 2 ^ n * (x / 2 ^ n) + x % 2 ^ n := (Nat.div_add_mod _ _).symm
    have ha1 : a₀ = 2 ^ n * (a₀ / 2 ^ n) + a₀ % 2 ^ n := (Nat.div_add_mod _ _).symm
    have hle_div : a₀ / 2 ^ n ≤ x / 2 ^ n := Nat.div_le_div_right ha₀_le
    refine ⟨x / 2 ^ n - a₀ / 2 ^ n, ?_⟩
    rw [Nat.mul_sub_left_distrib]; omega
  let f : ℕ → ℕ := fun x => (x - a₀) / 2 ^ n
  have hle : S.card ≤ ((Finset.range g).erase q_bad).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro x hx
      have hxs := hS x hx
      obtain ⟨ha₀_le, hdvd_x⟩ := ha_le x hx
      have hmul_x : a₀ + f x * 2 ^ n = x := by
        dsimp only [f]; rw [Nat.mul_comm, Nat.mul_div_cancel' hdvd_x]; omega
      have hfx_lt : f x < g := by
        by_contra hge
        have hge' : g * 2 ^ n ≤ f x * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) (by omega)
        have ha₀_gt : F < a₀ := by dsimp only [a₀]; omega
        omega
      have hfx_ne : f x ≠ q_bad := by
        intro heq
        rw [heq] at hmul_x
        exact hxs.2.2 (hmul_x ▸ hq_bad_dvd)
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hfx_ne, Finset.mem_range.mpr hfx_lt⟩)
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨h1a, h1d⟩ := ha_le x₁ hx₁
      obtain ⟨h2a, h2d⟩ := ha_le x₂ hx₂
      have he1 : a₀ + f x₁ * 2 ^ n = x₁ := by
        dsimp only [f]; rw [Nat.mul_comm, Nat.mul_div_cancel' h1d]; omega
      have he2 : a₀ + f x₂ * 2 ^ n = x₂ := by
        dsimp only [f]; rw [Nat.mul_comm, Nat.mul_div_cancel' h2d]; omega
      rw [← he1, ← he2, heq]
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hq_bad_lt), Finset.card_range] at hle
  exact hle

/-- **Pillar 2B (`periodic_count_step_bound` — Exact Shortcut Counting Recurrence):**
For ANY finite set `P : Finset ℕ` satisfying `∀ x ∈ P, F < x`, `∀ x ∈ P, ¬ (3 ∣ x)`,
`∀ x ∈ P, shortIter n x ∈ P`, and `Set.InjOn (shortIter n) ↑P`, letting `A(Z) := (P.filter (· ≤ Z)).card`,
for any `n : ℕ`, `3 ≤ g`, `X := F + g * 2^n`, and `Y < X`:
`A(X) ≤ A(Y) + (g - 1) * ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 3 * Y * 2^n < 3^k * (3 * X + 2^n)), Nat.choose n k`. -/
theorem periodic_count_step_bound {P : Finset ℕ} {F n g Y : ℕ} (hg : 3 ≤ g)
    (hfloor : ∀ x ∈ P, F < x) (hno3 : ∀ x ∈ P, ¬ (3 ∣ x))
    (hclosed : ∀ x ∈ P, shortIter n x ∈ P) (hinj : Set.InjOn (shortIter n) ↑P) :
    let X := F + g * 2 ^ n
    (P.filter (· ≤ X)).card ≤
      (P.filter (· ≤ Y)).card +
      (g - 1) * ∑ k ∈ (Finset.range (n + 1)).filter
          (fun k => 3 * Y * 2 ^ n < 3 ^ k * (3 * X + 2 ^ n)), Nat.choose n k := by
  dsimp only
  set X := F + g * 2 ^ n
  set SX := P.filter (· ≤ X)
  set S_small := SX.filter (fun x => 3 ^ shortOddCount n x * (3 * X + 2 ^ n) ≤ 3 * Y * 2 ^ n)
  set S_large := SX.filter (fun x => 3 * Y * 2 ^ n < 3 ^ shortOddCount n x * (3 * X + 2 ^ n))
  have hpart : SX.card = S_small.card + S_large.card := by
    have h := Finset.card_filter_add_card_filter_not (s := SX)
      (p := fun x => 3 ^ shortOddCount n x * (3 * X + 2 ^ n) ≤ 3 * Y * 2 ^ n)
    have hnot : SX.filter (fun x => ¬ (3 ^ shortOddCount n x * (3 * X + 2 ^ n) ≤ 3 * Y * 2 ^ n)) = S_large := by
      ext x; simp only [S_large, Finset.mem_filter, not_le]
    rw [hnot] at h; exact h.symm
  -- 1. `S_small` injects via `shortIter n` into `P.filter (· ≤ Y)`!
  have hsmall_le : S_small.card ≤ (P.filter (· ≤ Y)).card := by
    refine Finset.card_le_card_of_injOn (shortIter n) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, S_small, SX, Finset.mem_filter] at hx ⊢
      refine ⟨hclosed x hx.1.1, ?_⟩
      have haff := shortIter_affine_bound n x
      have hle_x : 3 ^ shortOddCount n x * (3 * x + 2 ^ n) ≤
          3 ^ shortOddCount n x * (3 * X + 2 ^ n) :=
        Nat.mul_le_mul_left _ (by omega)
      have hcomb : 3 * 2 ^ n * shortIter n x ≤ 3 * 2 ^ n * Y := by
        calc 3 * 2 ^ n * shortIter n x ≤ 3 ^ shortOddCount n x * (3 * x + 2 ^ n) := haff
          _ ≤ 3 ^ shortOddCount n x * (3 * X + 2 ^ n) := hle_x
          _ ≤ 3 * Y * 2 ^ n := hx.2
          _ = 3 * 2 ^ n * Y := by ring
      exact Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    · exact hinj.mono (by
        intro x hx; simp only [Finset.mem_coe, S_small, SX, Finset.mem_filter] at hx; exact hx.1.1)
  -- 2. Partition `S_large` by `k = shortOddCount n x` and then by `p = shortParVec n x ∈ BinWord n k`!
  set K_bad := (Finset.range (n + 1)).filter (fun k => 3 * Y * 2 ^ n < 3 ^ k * (3 * X + 2 ^ n))
  have hlarge_le : S_large.card ≤ (g - 1) * ∑ k ∈ K_bad, Nat.choose n k := by
    have hmap_K : ∀ x ∈ S_large, shortOddCount n x ∈ K_bad := by
      intro x hx
      simp only [S_large, K_bad, Finset.mem_filter, Finset.mem_range] at hx ⊢
      have hle_n : shortOddCount n x ≤ n := by
        rw [shortOddCount_eq_onesCount]
        calc onesCount (shortParVec n x) ≤ (Finset.univ : Finset (Fin n)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = n := by simp
      exact ⟨by omega, hx.2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap_K, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    set Sk := S_large.filter (fun x => shortOddCount n x = k)
    have hmap_p : ∀ x ∈ Sk, shortParVec n x ∈ BinWord n k := by
      intro x hx
      simp only [Sk, Finset.mem_filter] at hx
      rw [mem_binWord_iff, ← shortOddCount_eq_onesCount, hx.2]
    rw [Finset.card_eq_sum_card_fiberwise hmap_p]
    calc ∑ p ∈ BinWord n k, (Sk.filter (fun x => shortParVec n x = p)).card
        ≤ ∑ _p ∈ BinWord n k, (g - 1) := by
          refine Finset.sum_le_sum fun p _ => ?_
          refine card_fiber_no_mult3_le F n g hg _ ?_ ?_
          · intro x hx
            simp only [Sk, S_large, SX, Finset.mem_filter] at hx
            exact ⟨hfloor x hx.1.1.1.1, hx.1.1.1.2, hno3 x hx.1.1.1.1⟩
          · intro x hx y hy
            simp only [Finset.mem_filter] at hx hy
            exact mod_two_pow_eq_of_shortParVec_eq n x y (hx.2.trans hy.2.symm)
      _ = (BinWord n k).card * (g - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (g - 1) * Nat.choose n k := by rw [binWord_card, Nat.mul_comm]
  omega

end Pillar2OrbitUnionAndCounting

/-! ### 2.3 Exact 514-Row Pure-`ℕ` Kernel Certificate & Infinite Geometric Tail (`∑ 1/x < 235/100`) -/

section Pillar2CertificateAndMassBound

/-- Helper for linear-time Pascal-row advance. -/
def nextPascalAux : ℕ → List ℕ → List ℕ
  | prev, [] => [prev]
  | prev, b :: bs => (prev + b) :: nextPascalAux b bs

/-- Advance a Pascal row `[C(n, 0), ..., C(n, n)]` to `[C(n+1, 0), ..., C(n+1, n+1)]`. -/
def nextPascal : List ℕ → List ℕ
  | [] => [1]
  | a :: rest => a :: nextPascalAux a rest

/-- `n`-th Pascal row `[C(n, 0), ..., C(n, n)]`. -/
def pascalRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => nextPascal (pascalRow n)

private lemma nextPascalAux_spec (a : ℕ) (l : List ℕ) :
    (nextPascalAux a l).length = l.length + 1 ∧
    (∀ k < l.length, (nextPascalAux a l)[k]? =
      some ((if k = 0 then a else l[k - 1]?.getD 0) + l[k]?.getD 0)) ∧
    (nextPascalAux a l)[l.length]? = some (if l.length = 0 then a else l[l.length - 1]?.getD 0) := by
  induction l generalizing a with
  | nil => simp [nextPascalAux]
  | cons b bs ih =>
    obtain ⟨hlen, hget, hlast⟩ := ih b
    refine ⟨by simp [nextPascalAux, hlen], ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => simp [nextPascalAux]
      | succ k' =>
        simp only [List.length_cons] at hk
        have hk' : k' < bs.length := by omega
        have h1 := hget k' hk'
        cases k' with
        | zero => simpa [nextPascalAux] using h1
        | succ k'' => simpa [nextPascalAux] using h1
    · simp only [List.length_cons, nextPascalAux, List.getElem?_cons_succ]
      rw [hlast]
      cases bs with
      | nil => simp
      | cons c cs => simp

private lemma pascalRow_spec (n : ℕ) :
    (pascalRow n).length = n + 1 ∧
    ∀ k ≤ n, (pascalRow n)[k]? = some (Nat.choose n k) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    obtain ⟨hlen, hget⟩ := ih
    cases hrow : pascalRow n with
    | nil => rw [hrow] at hlen; simp at hlen
    | cons a rest =>
      rw [hrow] at hlen hget
      have hlen_rest : rest.length = n := by simp at hlen; omega
      have ha : a = 1 := by
        have h0 := hget 0 (Nat.zero_le n)
        simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.choose_zero_right] at h0
        exact h0
      have hrest_get : ∀ j < n, rest[j]? = some (Nat.choose n (j + 1)) := by
        intro j hj
        have h1 := hget (j + 1) (by omega)
        simpa only [List.getElem?_cons_succ] using h1
      obtain ⟨hal, hag, halast⟩ := nextPascalAux_spec a rest
      have hpr : pascalRow (n + 1) = a :: nextPascalAux a rest := by
        simp [pascalRow, hrow, nextPascal]
      rw [hpr]
      refine ⟨by simp [hal, hlen_rest], ?_⟩
      intro k hk
      cases k with
      | zero => simp [ha]
      | succ k' =>
        simp only [List.getElem?_cons_succ]
        by_cases hlt : k' < n
        · have hg := hag k' (by omega)
          rw [hg]
          cases k' with
          | zero =>
            have hr0 := hrest_get 0 (by omega)
            simp only [↓reduceIte, hr0, Option.getD_some, ha, Nat.choose_succ_succ,
              Nat.choose_zero_right, Nat.choose_one_right]
            simp
          | succ k'' =>
            have h1 := hrest_get k'' (by omega)
            have h2 := hrest_get (k'' + 1) (by omega)
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, h1, h2, Option.getD_some, Nat.choose_succ_succ]
        · have hkeq : k' = n := by omega
          subst k'
          rw [← hlen_rest, halast]
          cases hrest_eq : rest with
          | nil =>
            rw [hrest_eq] at hlen_rest
            have hn0 : n = 0 := by simpa using hlen_rest.symm
            subst hn0; simp [ha]
          | cons c cs =>
            have hnpos : 0 < n := by rw [hrest_eq] at hlen_rest; simp at hlen_rest; omega
            have hlast_val : rest[rest.length - 1]? = some (Nat.choose n n) := by
              have := hrest_get (n - 1) (by omega)
              rw [show n - 1 + 1 = n by omega] at this
              rwa [hlen_rest]
            rw [← hrest_eq]
            have hne0 : ¬ (rest.length = 0) := by omega
            simp only [hne0, ↓reduceIte, hlast_val, Option.getD_some, Nat.choose_self]

private lemma list_drop_sum_eq_finset_Ico (l : List ℕ) (f : ℕ → ℕ) (m : ℕ)
    (hlen : l.length = m) (hget : ∀ k < m, l[k]? = some (f k)) (k0 : ℕ) :
    (l.drop k0).sum = ∑ k ∈ Finset.Ico k0 m, f k := by
  induction l generalizing f m k0 with
  | nil =>
    have hm0 : m = 0 := by simpa using hlen.symm
    subst hm0; simp
  | cons a rest ih =>
    have hmpos : 1 ≤ m := by simp at hlen; omega
    have hlen' : rest.length = m - 1 := by simp at hlen; omega
    have ha : a = f 0 := by
      have h0 := hget 0 (by omega)
      simpa only [List.getElem?_cons_zero, Option.some.injEq] using h0
    have hget' : ∀ k < m - 1, rest[k]? = some (f (k + 1)) := by
      intro k hk
      have h1 := hget (k + 1) (by omega)
      simpa only [List.getElem?_cons_succ] using h1
    cases k0 with
    | zero =>
      simp only [List.drop_zero, List.sum_cons, ha]
      have hih := ih (fun k => f (k + 1)) (m - 1) hlen' hget' 0
      rw [List.drop_zero] at hih
      rw [hih]
      have hsplit : Finset.Ico 0 m = insert 0 (Finset.Ico 1 m) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      congr 1
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
      · intro k₁ _ k₂ _ h; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨j - 1, by simp; omega, by omega⟩
      · intro k _; rfl
    | succ k0' =>
      simp only [List.drop_succ_cons]
      rw [ih (fun k => f (k + 1)) (m - 1) hlen' hget' k0']
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
      · intro k₁ _ k₂ _ h; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨j - 1, by simp; omega, by omega⟩
      · intro k _; rfl

private lemma pascalRow_drop_sum (n k0 : ℕ) :
    ((pascalRow n).drop k0).sum = ∑ k ∈ Finset.Ico k0 (n + 1), Nat.choose n k := by
  obtain ⟨hlen, hget⟩ := pascalRow_spec n
  exact list_drop_sum_eq_finset_Ico (pascalRow n) (Nat.choose n) (n + 1) hlen
    (fun k hk => hget k (by omega)) k0

/-- Scaling denominator `Q = 2^32` for the exact 514-row Abel-summation certificate. -/
def certQ : ℕ := 2 ^ 32

/-- Exact integer ceiling division `⌈a / b⌉` for `b > 0`. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

private lemma div_le_ceilDiv (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  unfold ceilDiv
  have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
  have hle : a ≤ ((a + b - 1) / b) * b := by omega
  exact_mod_cast hle

/-- One certified counting step advancing the running Abel bound to `X = verifiedFloor + g * pow2`. -/
def certStep (pow2 g : ℕ) (row : List ℕ) (off k0 : ℕ)
    (hist : List (ℕ × ℕ)) (accQ : ℕ) : Option (List (ℕ × ℕ) × ℕ) :=
  match hist, hist[off]? with
  | (Z_prev, _) :: _, some (Y, Uy) =>
    let X := verifiedFloor + g * pow2
    let ok := decide (Z_prev < X) && (decide (k0 = 0) || decide (3 ^ (k0 - 1) * (3 * X + pow2) ≤ 3 * Y * pow2))
    if ok then
      let Ux := Uy + (g - 1) * (row.drop k0).sum
      let addQ := ceilDiv (certQ * Ux * (X - Z_prev)) (Z_prev * X)
      some (((X, Ux) :: hist).take 6, accQ + addQ)
    else none
  | _, _ => none

/-- Full 514-row kernel loop advancing `(n, 2^n, pascalRow n)` for `n = 0..256` with `g ∈ {3, 4}`. -/
def certLoop : ℕ → ℕ → List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → Option (ℕ × ℕ × ℕ)
  | _, _, _, [], (Z_last, U_last) :: _, accQ =>
      some (Z_last, U_last, accQ + ceilDiv (certQ * U_last) Z_last)
  | n, pow2, row, (o3, k3) :: (o4, k4) :: rest, hist, accQ =>
      match certStep pow2 3 row o3 k3 hist accQ with
      | none => none
      | some (hist1, acc1) =>
        match certStep pow2 4 row o4 k4 hist1 acc1 with
        | none => none
        | some (hist2, acc2) =>
          certLoop (n + 1) (2 * pow2) (nextPascal row) rest hist2 acc2
  | _, _, _, _, _, _ => none

/-- Exact 514-row `(off, k0)` witness table for `n = 0..256`, `g ∈ {3, 4}` (generated by
`scripts/wave31_31a.py` and verified unconditionally inside Lean's kernel). -/
def certWitness514 : List (ℕ × ℕ) :=
  [ (0, 0), (1, 0), (2, 1), (3, 1), (4, 2), (5, 2), (1, 2), (2, 2), (3, 3), (4, 3), (5, 4), (5, 4), (5, 4), (4, 4),
    (5, 5), (4, 5), (5, 6), (5, 6), (5, 6), (4, 6), (5, 7), (4, 7), (5, 7), (5, 7), (5, 8), (4, 8), (5, 9), (5, 9),
    (5, 9), (5, 9), (5, 10), (4, 10), (5, 11), (5, 11), (5, 11), (4, 11), (5, 12), (4, 12), (5, 12), (5, 12), (5, 13), (4, 13),
    (5, 14), (5, 14), (5, 14), (5, 14), (5, 15), (4, 15), (5, 16), (5, 16), (5, 16), (4, 16), (5, 17), (4, 17), (1, 18), (0, 18),
    (5, 18), (4, 18), (5, 19), (5, 19), (5, 19), (5, 19), (3, 20), (2, 20), (5, 20), (5, 20), (2, 21), (2, 21), (4, 21), (4, 21),
    (2, 22), (2, 22), (1, 23), (1, 23), (3, 23), (3, 23), (1, 24), (2, 24), (3, 24), (4, 24), (2, 25), (2, 25), (1, 26), (1, 26),
    (3, 26), (3, 26), (2, 27), (2, 27), (1, 28), (1, 28), (3, 28), (3, 28), (1, 29), (2, 29), (3, 29), (4, 29), (2, 30), (2, 30),
    (1, 31), (1, 31), (3, 31), (3, 31), (2, 32), (2, 32), (1, 33), (1, 33), (3, 33), (3, 33), (1, 34), (2, 34), (3, 34), (4, 34),
    (2, 35), (2, 35), (1, 36), (1, 36), (3, 36), (3, 36), (2, 37), (2, 37), (1, 38), (1, 38), (3, 38), (3, 38), (2, 39), (2, 39),
    (1, 40), (1, 40), (3, 40), (3, 40), (1, 41), (2, 41), (3, 41), (4, 41), (2, 42), (2, 42), (1, 43), (1, 43), (3, 43), (3, 43),
    (2, 44), (2, 44), (1, 45), (1, 45), (3, 45), (3, 45), (1, 46), (2, 46), (3, 46), (4, 46), (2, 47), (2, 47), (1, 48), (1, 48),
    (3, 48), (3, 48), (2, 49), (2, 49), (1, 50), (1, 50), (3, 50), (3, 50), (2, 51), (2, 51), (1, 52), (1, 52), (3, 52), (3, 52),
    (1, 53), (2, 53), (3, 53), (4, 53), (2, 54), (2, 54), (1, 55), (1, 55), (3, 55), (3, 55), (2, 56), (2, 56), (1, 57), (1, 57),
    (3, 57), (3, 57), (1, 58), (2, 58), (3, 58), (4, 58), (2, 59), (2, 59), (1, 60), (1, 60), (3, 60), (3, 60), (2, 61), (2, 61),
    (1, 62), (1, 62), (3, 62), (3, 62), (1, 63), (2, 63), (3, 63), (1, 64), (2, 64), (3, 64), (1, 65), (2, 65), (3, 65), (4, 65),
    (2, 66), (2, 66), (1, 67), (1, 67), (3, 67), (3, 67), (2, 68), (2, 68), (1, 69), (1, 69), (3, 69), (3, 69), (1, 70), (2, 70),
    (3, 70), (4, 70), (2, 71), (2, 71), (1, 72), (1, 72), (3, 72), (3, 72), (2, 73), (2, 73), (1, 74), (1, 74), (3, 74), (3, 74),
    (1, 75), (2, 75), (3, 75), (1, 76), (2, 76), (3, 76), (1, 77), (2, 77), (3, 77), (4, 77), (2, 78), (2, 78), (1, 79), (1, 79),
    (3, 79), (3, 79), (2, 80), (2, 80), (1, 81), (1, 81), (3, 81), (3, 81), (1, 82), (2, 82), (3, 82), (4, 82), (2, 83), (2, 83),
    (1, 84), (1, 84), (3, 84), (3, 84), (2, 85), (2, 85), (1, 86), (1, 86), (3, 86), (3, 86), (1, 87), (2, 87), (3, 87), (4, 87),
    (2, 88), (2, 88), (1, 89), (1, 89), (3, 89), (3, 89), (2, 90), (2, 90), (1, 91), (1, 91), (3, 91), (3, 91), (2, 92), (2, 92),
    (1, 93), (1, 93), (3, 93), (3, 93), (1, 94), (2, 94), (3, 94), (4, 94), (2, 95), (2, 95), (1, 96), (1, 96), (3, 96), (3, 96),
    (2, 97), (2, 97), (1, 98), (1, 98), (3, 98), (3, 98), (1, 99), (2, 99), (3, 99), (4, 99), (2, 100), (2, 100), (1, 101), (1, 101),
    (3, 101), (3, 101), (2, 102), (2, 102), (1, 103), (1, 103), (3, 103), (3, 103), (2, 104), (2, 104), (1, 105), (1, 105), (3, 105), (3, 105),
    (1, 106), (2, 106), (3, 106), (4, 106), (2, 107), (2, 107), (1, 108), (1, 108), (3, 108), (3, 108), (2, 109), (2, 109), (1, 110), (1, 110),
    (3, 110), (3, 110), (1, 111), (2, 111), (3, 111), (4, 111), (2, 112), (2, 112), (1, 113), (1, 113), (3, 113), (3, 113), (2, 114), (2, 114),
    (1, 115), (1, 115), (3, 115), (3, 115), (1, 116), (2, 116), (3, 116), (1, 117), (2, 117), (3, 117), (1, 118), (2, 118), (3, 118), (4, 118),
    (2, 119), (2, 119), (1, 120), (1, 120), (3, 120), (3, 120), (2, 121), (2, 121), (1, 122), (1, 122), (3, 122), (3, 122), (1, 123), (2, 123),
    (3, 123), (4, 123), (2, 124), (2, 124), (1, 125), (1, 125), (3, 125), (3, 125), (2, 126), (2, 126), (1, 127), (1, 127), (3, 127), (3, 127),
    (1, 128), (2, 128), (3, 128), (1, 129), (2, 129), (3, 129), (1, 130), (2, 130), (3, 130), (4, 130), (2, 131), (2, 131), (1, 132), (1, 132),
    (3, 132), (3, 132), (2, 133), (2, 133), (1, 134), (1, 134), (3, 134), (3, 134), (1, 135), (2, 135), (3, 135), (4, 135), (2, 136), (2, 136),
    (1, 137), (1, 137), (3, 137), (3, 137), (2, 138), (2, 138), (1, 139), (1, 139), (3, 139), (3, 139), (1, 140), (2, 140), (3, 140), (4, 140),
    (2, 141), (2, 141), (1, 142), (1, 142), (3, 142), (3, 142), (2, 143), (2, 143), (1, 144), (1, 144), (3, 144), (3, 144), (2, 145), (2, 145),
    (1, 146), (1, 146), (3, 146), (3, 146), (1, 147), (2, 147), (3, 147), (4, 147), (2, 148), (2, 148), (1, 149), (1, 149), (3, 149), (3, 149),
    (2, 150), (2, 150), (1, 151), (1, 151), (3, 151), (3, 151), (1, 152), (2, 152), (3, 152), (4, 152), (2, 153), (2, 153), (1, 154), (1, 154),
    (3, 154), (3, 154), (2, 155), (2, 155), (1, 156), (1, 156), (3, 156), (3, 156), (2, 157), (2, 157), (1, 158), (1, 158), (3, 158), (3, 158),
    (1, 159), (2, 159), (3, 159), (4, 159), (2, 160), (2, 160), (1, 161), (1, 161), (3, 161), (3, 161) ]

/-- Boolean kernel check: `certLoop` succeeds at `Z_514 = F + 4 * 2^256` with `totalQ / 2^32 < 231/100`. -/
def certValid514 : Bool :=
  match certLoop 0 1 [1] certWitness514 [(verifiedFloor, 0)] 0 with
  | some (Z_last, _, totalQ) =>
      decide (Z_last = verifiedFloor + 4 * 2 ^ 256 ∧ totalQ * 100 < 231 * certQ)
  | none => false

private lemma certValid514_true : certValid514 = true := by decide +kernel

private lemma certStep_sound {P : Finset ℕ} {n g off k0 accQ : ℕ} {hist hist' : List (ℕ × ℕ)}
    {accQ' : ℕ} (hg : 3 ≤ g)
    (hfloor : ∀ x ∈ P, verifiedFloor < x) (hno3 : ∀ x ∈ P, ¬ (3 ∣ x))
    (hclosed : ∀ x ∈ P, shortIter n x ∈ P) (hinj : Set.InjOn (shortIter n) ↑P)
    (hstep : certStep (2 ^ n) g (pascalRow n) off k0 hist accQ = some (hist', accQ'))
    (hhist : ∀ p ∈ hist, verifiedFloor ≤ p.1 ∧ (P.filter (· ≤ p.1)).card ≤ p.2)
    (hhead : ∀ Z_prev U_prev rest, hist = (Z_prev, U_prev) :: rest →
      ∑ x ∈ P.filter (· ≤ Z_prev), (1 : ℝ) / (x : ℝ) ≤
        (accQ : ℝ) / (certQ : ℝ) + ((P.filter (· ≤ Z_prev)).card : ℝ) / (Z_prev : ℝ)) :
    (∀ p ∈ hist', verifiedFloor ≤ p.1 ∧ (P.filter (· ≤ p.1)).card ≤ p.2) ∧
    (∃ Z_new U_new rest', hist' = (Z_new, U_new) :: rest' ∧
      ∑ x ∈ P.filter (· ≤ Z_new), (1 : ℝ) / (x : ℝ) ≤
        (accQ' : ℝ) / (certQ : ℝ) + ((P.filter (· ≤ Z_new)).card : ℝ) / (Z_new : ℝ)) := by
  unfold certStep at hstep
  cases hhist_eq : hist with
  | nil => simp [hhist_eq] at hstep
  | cons hd tl =>
    rcases hd with ⟨Z_prev, U_prev⟩
    rw [hhist_eq] at hstep
    cases hget : ((Z_prev, U_prev) :: tl)[off]? with
    | none => simp [hget] at hstep
    | some Ypair =>
      rcases Ypair with ⟨Y, Uy⟩
      rw [hget] at hstep
      dsimp only at hstep
      split_ifs at hstep with hok
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hZlt, hk0_ok⟩ := hok
      set X := verifiedFloor + g * 2 ^ n
      have hY_mem : (Y, Uy) ∈ (Z_prev, U_prev) :: tl := List.mem_of_getElem? hget
      have hY_inv := hhist (Y, Uy) (hhist_eq ▸ hY_mem)
      have hZp_inv := hhist (Z_prev, U_prev) (hhist_eq ▸ List.mem_cons_self)
      -- Bound `A(X)` via `periodic_count_step_bound` and `pascalRow_drop_sum`
      have hAX_step := periodic_count_step_bound (P := P) (F := verifiedFloor) (n := n)
        (g := g) (Y := Y) hg hfloor hno3 hclosed hinj
      have hfilt_sub : (Finset.range (n + 1)).filter
          (fun k => 3 * Y * 2 ^ n < 3 ^ k * (3 * X + 2 ^ n)) ⊆ Finset.Ico k0 (n + 1) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hk ⊢
        refine ⟨?_, hk.1⟩
        rcases hk0_ok with hk00 | hk0_ineq
        · omega
        · by_contra hlt
          have hle_k : k ≤ k0 - 1 := by omega
          have h3le : 3 ^ k ≤ 3 ^ (k0 - 1) := Nat.pow_le_pow_right (by decide) hle_k
          have hmul := Nat.mul_le_mul_right (3 * X + 2 ^ n) h3le
          omega
      have hsum_le : ∑ k ∈ (Finset.range (n + 1)).filter
            (fun k => 3 * Y * 2 ^ n < 3 ^ k * (3 * X + 2 ^ n)), Nat.choose n k ≤
          ((pascalRow n).drop k0).sum := by
        rw [pascalRow_drop_sum]
        exact Finset.sum_le_sum_of_subset hfilt_sub
      set Ux := Uy + (g - 1) * ((pascalRow n).drop k0).sum
      have hAX_le : (P.filter (· ≤ X)).card ≤ Ux := by
        calc (P.filter (· ≤ X)).card
            ≤ (P.filter (· ≤ Y)).card + (g - 1) *
                ∑ k ∈ (Finset.range (n + 1)).filter
                  (fun k => 3 * Y * 2 ^ n < 3 ^ k * (3 * X + 2 ^ n)), Nat.choose n k := hAX_step
          _ ≤ Uy + (g - 1) * ((pascalRow n).drop k0).sum :=
              Nat.add_le_add hY_inv.2 (Nat.mul_le_mul_left _ hsum_le)
      -- Advance the Abel-summation invariant from `Z_prev` to `X`!
      have hZp_pos : (0 : ℝ) < (Z_prev : ℝ) := by
        have : 0 < Z_prev := lt_of_lt_of_le (by unfold verifiedFloor; decide) hZp_inv.1
        exact_mod_cast this
      have hX_pos : (0 : ℝ) < (X : ℝ) := by
        have : 0 < X := lt_trans (lt_of_lt_of_le (by unfold verifiedFloor; decide) hZp_inv.1) hZlt
        exact_mod_cast this
      have hQ_pos : (0 : ℝ) < (certQ : ℝ) := by unfold certQ; positivity
      have hprev_sum := hhead Z_prev U_prev tl hhist_eq
      -- Split `P.filter (· ≤ X)` into `P.filter (· ≤ Z_prev)` and `P.filter (Z_prev < · ∧ · ≤ X)`
      have hsplit : P.filter (· ≤ X) =
          P.filter (· ≤ Z_prev) ∪ P.filter (fun x => Z_prev < x ∧ x ≤ X) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hx, hle⟩
          by_cases h1 : x ≤ Z_prev
          · exact Or.inl ⟨hx, h1⟩
          · exact Or.inr ⟨hx, by omega, hle⟩
        · rintro (⟨hx, hle⟩ | ⟨hx, _, hle⟩) <;> exact ⟨hx, by omega⟩
      have hdisj : Disjoint (P.filter (· ≤ Z_prev)) (P.filter (fun x => Z_prev < x ∧ x ≤ X)) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
      have hcard_add : (P.filter (· ≤ X)).card =
          (P.filter (· ≤ Z_prev)).card + (P.filter (fun x => Z_prev < x ∧ x ≤ X)).card := by
        rw [hsplit, Finset.card_union_of_disjoint hdisj]
      have hmid_le : ∑ x ∈ P.filter (fun x => Z_prev < x ∧ x ≤ X), (1 : ℝ) / (x : ℝ) ≤
          ((P.filter (fun x => Z_prev < x ∧ x ≤ X)).card : ℝ) / (Z_prev : ℝ) := by
        calc ∑ x ∈ P.filter (fun x => Z_prev < x ∧ x ≤ X), (1 : ℝ) / (x : ℝ)
            ≤ ∑ _x ∈ P.filter (fun x => Z_prev < x ∧ x ≤ X), (1 : ℝ) / (Z_prev : ℝ) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hlt : Z_prev < x := (Finset.mem_filter.mp hx).2.1
              exact one_div_le_one_div_of_le hZp_pos (by exact_mod_cast le_of_lt hlt)
          _ = ((P.filter (fun x => Z_prev < x ∧ x ≤ X)).card : ℝ) / (Z_prev : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hsum_X1 : ∑ x ∈ P.filter (· ≤ X), (1 : ℝ) / (x : ℝ) ≤
          (accQ : ℝ) / (certQ : ℝ) + ((P.filter (· ≤ X)).card : ℝ) / (Z_prev : ℝ) := by
        have hLHS : ∑ x ∈ P.filter (· ≤ X), (1 : ℝ) / (x : ℝ) =
            ∑ x ∈ P.filter (· ≤ Z_prev), (1 : ℝ) / (x : ℝ) +
            ∑ x ∈ P.filter (fun x => Z_prev < x ∧ x ≤ X), (1 : ℝ) / (x : ℝ) := by
          rw [hsplit, Finset.sum_union hdisj]
        have hcR : ((P.filter (· ≤ X)).card : ℝ) =
            ((P.filter (· ≤ Z_prev)).card : ℝ) + ((P.filter (fun x => Z_prev < x ∧ x ≤ X)).card : ℝ) := by
          exact_mod_cast hcard_add
        rw [hLHS, hcR, add_div]
        linarith
      have hdiff_id : ((P.filter (· ≤ X)).card : ℝ) / (Z_prev : ℝ) =
          ((P.filter (· ≤ X)).card : ℝ) * (((X - Z_prev : ℕ) : ℝ) / ((Z_prev * X : ℕ) : ℝ)) +
          ((P.filter (· ≤ X)).card : ℝ) / (X : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hZlt), Nat.cast_mul]
        field_simp [hZp_pos.ne', hX_pos.ne']
        ring
      have hdiff_nn : (0 : ℝ) ≤ ((X - Z_prev : ℕ) : ℝ) / ((Z_prev * X : ℕ) : ℝ) := by positivity
      have hAX_R : ((P.filter (· ≤ X)).card : ℝ) ≤ (Ux : ℝ) := by exact_mod_cast hAX_le
      have hterm_le : ((P.filter (· ≤ X)).card : ℝ) * (((X - Z_prev : ℕ) : ℝ) / ((Z_prev * X : ℕ) : ℝ)) ≤
          ((ceilDiv (certQ * Ux * (X - Z_prev)) (Z_prev * X) : ℕ) : ℝ) / (certQ : ℝ) := by
        have h1 : ((P.filter (· ≤ X)).card : ℝ) * (((X - Z_prev : ℕ) : ℝ) / ((Z_prev * X : ℕ) : ℝ)) ≤
            (Ux : ℝ) * (((X - Z_prev : ℕ) : ℝ) / ((Z_prev * X : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hAX_R hdiff_nn
        have hden_pos : 0 < Z_prev * X := Nat.mul_pos
          (lt_of_lt_of_le (by unfold verifiedFloor; decide) hZp_inv.1)
          (lt_trans (lt_of_lt_of_le (by unfold verifiedFloor; decide) hZp_inv.1) hZlt)
        have hceil := div_le_ceilDiv (certQ * Ux * (X - Z_prev)) (Z_prev * X) hden_pos
        have h2 : (Ux : ℝ) * (((X - Z_prev : ℕ) : ℝ) / ((Z_prev * X : ℕ) : ℝ)) ≤
            ((ceilDiv (certQ * Ux * (X - Z_prev)) (Z_prev * X) : ℕ) : ℝ) / (certQ : ℝ) := by
          rw [le_div_iff₀ hQ_pos]
          have hcast : ((certQ * Ux * (X - Z_prev) : ℕ) : ℝ) / ((Z_prev * X : ℕ) : ℝ) =
              (Ux : ℝ) * (((X - Z_prev : ℕ) : ℝ) / ((Z_prev * X : ℕ) : ℝ)) * (certQ : ℝ) := by
            push_cast; ring
          linarith
        exact h1.trans h2
      have hsum_X : ∑ x ∈ P.filter (· ≤ X), (1 : ℝ) / (x : ℝ) ≤
          ((accQ + ceilDiv (certQ * Ux * (X - Z_prev)) (Z_prev * X) : ℕ) : ℝ) / (certQ : ℝ) +
          ((P.filter (· ≤ X)).card : ℝ) / (X : ℝ) := by
        rw [Nat.cast_add, add_div]
        linarith
      refine ⟨?_, ⟨X, Ux, ((Z_prev, U_prev) :: tl).take 5, rfl, hsum_X⟩⟩
      intro p hp
      have hp' := List.mem_of_mem_take hp
      rcases List.mem_cons.mp hp' with rfl | htl
      · exact ⟨by dsimp only [X]; omega, hAX_le⟩
      · exact hhist p (hhist_eq ▸ htl)

private lemma certLoop_sound_len {P : Finset ℕ}
    (hfloor : ∀ x ∈ P, verifiedFloor < x) (hno3 : ∀ x ∈ P, ¬ (3 ∣ x))
    (hiter : ∀ n : ℕ, (∀ x ∈ P, shortIter n x ∈ P) ∧ Set.InjOn (shortIter n) ↑P) :
    ∀ (len : ℕ) (wits : List (ℕ × ℕ)), wits.length = len →
      ∀ (n accQ Z_last U_last totalQ : ℕ) (hist : List (ℕ × ℕ)),
        certLoop n (2 ^ n) (pascalRow n) wits hist accQ = some (Z_last, U_last, totalQ) →
        (∀ p ∈ hist, verifiedFloor ≤ p.1 ∧ (P.filter (· ≤ p.1)).card ≤ p.2) →
        (∀ Z_prev U_prev rest, hist = (Z_prev, U_prev) :: rest →
          ∑ x ∈ P.filter (· ≤ Z_prev), (1 : ℝ) / (x : ℝ) ≤
            (accQ : ℝ) / (certQ : ℝ) + ((P.filter (· ≤ Z_prev)).card : ℝ) / (Z_prev : ℝ)) →
        ∑ x ∈ P.filter (· ≤ Z_last), (1 : ℝ) / (x : ℝ) ≤ (totalQ : ℝ) / (certQ : ℝ) := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro wits hlen n accQ Z_last U_last totalQ hist hloop hhist hhead
    match wits with
    | [] =>
      cases hhist_eq : hist with
      | nil => simp [certLoop, hhist_eq] at hloop
      | cons hd tl =>
        rcases hd with ⟨Z_cur, U_cur⟩
        rw [hhist_eq] at hloop
        simp only [certLoop, Option.some.injEq, Prod.mk.injEq] at hloop
        rcases hloop with ⟨rfl, rfl, rfl⟩
        have hcur_inv := hhist (Z_cur, U_cur) (hhist_eq ▸ List.mem_cons_self)
        have hsum_cur := hhead Z_cur U_cur tl hhist_eq
        have hZpos : 0 < Z_cur := lt_of_lt_of_le (by unfold verifiedFloor; decide) hcur_inv.1
        have hZposR : (0 : ℝ) < (Z_cur : ℝ) := by exact_mod_cast hZpos
        have hQposR : (0 : ℝ) < (certQ : ℝ) := by unfold certQ; positivity
        have hA_le : ((P.filter (· ≤ Z_cur)).card : ℝ) ≤ (U_cur : ℝ) := by exact_mod_cast hcur_inv.2
        have htail_le : ((P.filter (· ≤ Z_cur)).card : ℝ) / (Z_cur : ℝ) ≤
            ((ceilDiv (certQ * U_cur) Z_cur : ℕ) : ℝ) / (certQ : ℝ) := by
          have h1 : ((P.filter (· ≤ Z_cur)).card : ℝ) / (Z_cur : ℝ) ≤ (U_cur : ℝ) / (Z_cur : ℝ) :=
            div_le_div_of_nonneg_right hA_le hZposR.le
          have hceil := div_le_ceilDiv (certQ * U_cur) Z_cur hZpos
          have h2 : (U_cur : ℝ) / (Z_cur : ℝ) ≤
              ((ceilDiv (certQ * U_cur) Z_cur : ℕ) : ℝ) / (certQ : ℝ) := by
            rw [le_div_iff₀ hQposR]
            have hcast : ((certQ * U_cur : ℕ) : ℝ) / (Z_cur : ℝ) =
                (U_cur : ℝ) / (Z_cur : ℝ) * (certQ : ℝ) := by push_cast; ring
            linarith
          exact h1.trans h2
        rw [Nat.cast_add, add_div]
        linarith
    | [(_, _)] => simp [certLoop] at hloop
    | (o3, k3) :: (o4, k4) :: rest =>
      simp only [certLoop] at hloop
      cases hs1 : certStep (2 ^ n) 3 (pascalRow n) o3 k3 hist accQ with
      | none => simp [hs1] at hloop
      | some st1 =>
        rcases st1 with ⟨hist1, acc1⟩
        rw [hs1] at hloop
        dsimp only at hloop
        cases hs2 : certStep (2 ^ n) 4 (pascalRow n) o4 k4 hist1 acc1 with
        | none => simp [hs2] at hloop
        | some st2 =>
          rcases st2 with ⟨hist2, acc2⟩
          rw [hs2] at hloop
          dsimp only at hloop
          have h1 := certStep_sound (by decide) hfloor hno3 (hiter n).1 (hiter n).2 hs1 hhist hhead
          have hhead1 : ∀ Zp Up r, hist1 = (Zp, Up) :: r →
              ∑ x ∈ P.filter (· ≤ Zp), (1 : ℝ) / (x : ℝ) ≤
                (acc1 : ℝ) / (certQ : ℝ) + ((P.filter (· ≤ Zp)).card : ℝ) / (Zp : ℝ) := by
            intro Zp Up r heq
            rcases h1.2 with ⟨Zn, Un, rn, hheq, hsum⟩
            rw [heq] at hheq
            injection hheq with hpair _
            injection hpair with hZ hU
            subst hZ; exact hsum
          have h2 := certStep_sound (by decide) hfloor hno3 (hiter n).1 (hiter n).2 hs2 h1.1 hhead1
          have hhead2 : ∀ Zp Up r, hist2 = (Zp, Up) :: r →
              ∑ x ∈ P.filter (· ≤ Zp), (1 : ℝ) / (x : ℝ) ≤
                (acc2 : ℝ) / (certQ : ℝ) + ((P.filter (· ≤ Zp)).card : ℝ) / (Zp : ℝ) := by
            intro Zp Up r heq
            rcases h2.2 with ⟨Zn, Un, rn, hheq, hsum⟩
            rw [heq] at hheq
            injection hheq with hpair _
            injection hpair with hZ hU
            subst hZ; exact hsum
          have hpow : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ]; ring
          have hrow : nextPascal (pascalRow n) = pascalRow (n + 1) := rfl
          rw [hpow, hrow] at hloop
          have hlt_len : rest.length < len := by simp at hlen; omega
          exact ih rest.length hlt_len rest rfl (n + 1) acc2 Z_last U_last totalQ hist2
            hloop h2.1 hhead2

/-- Finite-range reciprocal mass bound (`x ≤ F + 4 * 2^256`): `< 231 / 100`. -/
theorem periodic_reciprocal_mass_fin_lt_231 {P : Finset ℕ}
    (hfloor : ∀ x ∈ P, verifiedFloor < x) (hno3 : ∀ x ∈ P, ¬ (3 ∣ x))
    (hiter : ∀ n : ℕ, (∀ x ∈ P, shortIter n x ∈ P) ∧ Set.InjOn (shortIter n) ↑P) :
    ∑ x ∈ P.filter (· ≤ verifiedFloor + 4 * 2 ^ 256), (1 : ℝ) / (x : ℝ) < 231 / 100 := by
  have hv := certValid514_true
  unfold certValid514 at hv
  cases hloop : certLoop 0 1 [1] certWitness514 [(verifiedFloor, 0)] 0 with
  | none => simp [hloop] at hv
  | some res =>
    rcases res with ⟨Z_last, U_last, totalQ⟩
    rw [hloop] at hv
    simp only [decide_eq_true_eq] at hv
    obtain ⟨rfl, hQlt⟩ := hv
    have h0_hist : ∀ p ∈ ([(verifiedFloor, 0)] : List (ℕ × ℕ)),
        verifiedFloor ≤ p.1 ∧ (P.filter (· ≤ p.1)).card ≤ p.2 := by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨le_rfl, ?_⟩
      have hemp : P.filter (· ≤ verifiedFloor) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hx, hle⟩; have := hfloor x hx; omega
      rw [hemp, Finset.card_empty]
    have h0_head : ∀ Zp Up r, ([(verifiedFloor, 0)] : List (ℕ × ℕ)) = (Zp, Up) :: r →
        ∑ x ∈ P.filter (· ≤ Zp), (1 : ℝ) / (x : ℝ) ≤
          ((0 : ℕ) : ℝ) / (certQ : ℝ) + ((P.filter (· ≤ Zp)).card : ℝ) / (Zp : ℝ) := by
      intro Zp Up r heq
      injection heq with hpair _
      injection hpair with hZ _
      subst hZ
      have hemp : P.filter (· ≤ verifiedFloor) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hx, hle⟩; have := hfloor x hx; omega
      rw [hemp, Finset.sum_empty, Finset.card_empty]; simp
    have hsum := certLoop_sound_len hfloor hno3 hiter certWitness514.length certWitness514 rfl
      0 0 (verifiedFloor + 4 * 2 ^ 256) U_last totalQ [(verifiedFloor, 0)]
      (by simpa [pascalRow] using hloop) h0_hist h0_head
    have hQpos : (0 : ℝ) < (certQ : ℝ) := by unfold certQ; positivity
    have hltR : (totalQ : ℝ) / (certQ : ℝ) < 231 / 100 := by
      rw [div_lt_div_iff₀ hQpos (by norm_num)]
      have : ((totalQ * 100 : ℕ) : ℝ) < ((231 * certQ : ℕ) : ℝ) := by exact_mod_cast hQlt
      push_cast at this; linarith
    exact lt_of_le_of_lt hsum hltR

/-- Geometric dyadic increment bound for `n ≥ 2`:
`A(F + 4 * 2^n) - A(F + 4 * 2^(n-1)) ≤ 6 * (194 / 100)^n`. -/
private lemma dyadic_tail_increment_le {P : Finset ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hfloor : ∀ x ∈ P, verifiedFloor < x) (hno3 : ∀ x ∈ P, ¬ (3 ∣ x))
    (hclosed : ∀ x ∈ P, shortIter n x ∈ P) (hinj : Set.InjOn (shortIter n) ↑P) :
    ((P.filter (fun x => verifiedFloor + 4 * 2 ^ (n - 1) < x ∧ x ≤ verifiedFloor + 4 * 2 ^ n)).card : ℝ) ≤
      6 * (194 / 100 : ℝ) ^ n := by
  set Y := verifiedFloor + 4 * 2 ^ (n - 1)
  set X := verifiedFloor + 4 * 2 ^ n
  have hY_le_X : Y ≤ X := by
    dsimp only [Y, X]
    have h2 : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsplit : P.filter (· ≤ X) = P.filter (· ≤ Y) ∪ P.filter (fun x => Y < x ∧ x ≤ X) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, hle⟩
      by_cases h1 : x ≤ Y
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, by omega, hle⟩
    · rintro (⟨hx, hle⟩ | ⟨hx, _, hle⟩) <;> exact ⟨hx, by omega⟩
  have hdisj : Disjoint (P.filter (· ≤ Y)) (P.filter (fun x => Y < x ∧ x ≤ X)) := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  have hcard_eq : (P.filter (· ≤ X)).card =
      (P.filter (· ≤ Y)).card + (P.filter (fun x => Y < x ∧ x ≤ X)).card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hstep := periodic_count_step_bound (P := P) (F := verifiedFloor) (n := n)
    (g := 4) (Y := Y) (by decide) hfloor hno3 hclosed hinj
  have hdiff_nat : (P.filter (fun x => Y < x ∧ x ≤ X)).card ≤
      3 * ∑ k ∈ (Finset.range (n + 1)).filter
        (fun k => 3 * Y * 2 ^ n < 3 ^ k * (3 * X + 2 ^ n)), Nat.choose n k := by
    dsimp only [X] at hcard_eq hstep ⊢; omega
  -- Every `k` in the filtered sum satisfies `8 * k > 5 * (n - 2)`!
  have hfilt_sub : (Finset.range (n + 1)).filter
      (fun k => 3 * Y * 2 ^ n < 3 ^ k * (3 * X + 2 ^ n)) ⊆
      (Finset.range (n + 1)).filter (fun k => 5 * (n - 2) ≤ 8 * k) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, pow_succ]
      exact Nat.mul_comm _ _
    have h3X_lt : 3 * X + 2 ^ n ≤ 4 * (3 * Y) := by
      dsimp only [X, Y]; omega
    have h4_3k : 2 ^ n < 4 * 3 ^ k := by
      have hmul : 3 * Y * 2 ^ n < 3 * Y * (4 * 3 ^ k) := by
        calc 3 * Y * 2 ^ n < 3 ^ k * (3 * X + 2 ^ n) := hk.2
          _ ≤ 3 ^ k * (4 * (3 * Y)) := Nat.mul_le_mul_left _ h3X_lt
          _ = 3 * Y * (4 * 3 ^ k) := by ring
      have h3Y_pos : 0 < 3 * Y := by dsimp only [Y]; unfold verifiedFloor; omega
      exact lt_of_mul_lt_mul_left hmul (Nat.zero_le _)
    have h2nm2 : 2 ^ (n - 2) < 3 ^ k := by
      have hpow2 : 2 ^ n = 4 * 2 ^ (n - 2) := by
        have hn2 : n = (n - 2) + 2 := by omega
        conv_lhs => rw [hn2, pow_add]
        exact Nat.mul_comm _ _
      omega
    have hpow8 : 3 ^ (5 * (n - 2)) < 3 ^ (8 * k) := by
      calc 3 ^ (5 * (n - 2)) = (3 ^ 5) ^ (n - 2) := by rw [pow_mul]
        _ ≤ (2 ^ 8) ^ (n - 2) := Nat.pow_le_pow_left (by decide) (n - 2)
        _ = (2 ^ (n - 2)) ^ 8 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ < (3 ^ k) ^ 8 := Nat.pow_lt_pow_left h2nm2 (by decide)
        _ = 3 ^ (8 * k) := by rw [← pow_mul, Nat.mul_comm]
    have hlt_exp : 5 * (n - 2) < 8 * k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hpow8
    omega
  set S_tail : ℝ := ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 5 * (n - 2) ≤ 8 * k), (Nat.choose n k : ℝ)
  have hdiff_R : ((P.filter (fun x => Y < x ∧ x ≤ X)).card : ℝ) ≤ 3 * S_tail := by
    have hnat : (P.filter (fun x => Y < x ∧ x ≤ X)).card ≤
        3 * ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 5 * (n - 2) ≤ 8 * k), Nat.choose n k :=
      hdiff_nat.trans (Nat.mul_le_mul_left 3 (Finset.sum_le_sum_of_subset hfilt_sub))
    have hR : ((P.filter (fun x => Y < x ∧ x ≤ X)).card : ℝ) ≤
        ((3 * ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 5 * (n - 2) ≤ 8 * k), Nat.choose n k : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, S_tail] using hR
  -- Binomial generating function with `t = 5/3` and `α = (5/3)^(1/8)`
  set α : ℝ := (5 / 3 : ℝ) ^ (1 / 8 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα_ge1 : 1 ≤ α := Real.one_le_rpow (by norm_num) (by norm_num)
  have hα8 : α ^ 8 = (5 / 3 : ℝ) := by
    dsimp only [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hmgf : α ^ (5 * (n - 2)) * S_tail ≤ (8 / 3 : ℝ) ^ n := by
    dsimp only [S_tail]
    rw [Finset.mul_sum]
    calc ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 5 * (n - 2) ≤ 8 * k),
            α ^ (5 * (n - 2)) * (Nat.choose n k : ℝ)
        ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 5 * (n - 2) ≤ 8 * k),
            (5 / 3 : ℝ) ^ k * (Nat.choose n k : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hge : 5 * (n - 2) ≤ 8 * k := (Finset.mem_filter.mp hk).2
          have hpow_le : α ^ (5 * (n - 2)) ≤ (5 / 3 : ℝ) ^ k := by
            calc α ^ (5 * (n - 2)) ≤ α ^ (8 * k) := pow_le_pow_right₀ hα_ge1 hge
              _ = (α ^ 8) ^ k := by rw [pow_mul]
              _ = (5 / 3 : ℝ) ^ k := by rw [hα8]
          exact mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ Finset.range (n + 1), (5 / 3 : ℝ) ^ k * (Nat.choose n k : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (5 / 3 + 1 : ℝ) ^ n := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
      _ = (8 / 3 : ℝ) ^ n := by norm_num
  -- Raise both sides to the 8th power to eliminate `α` completely!
  have hpow8_le : (3 * S_tail) ^ 8 ≤ (6 * (194 / 100 : ℝ) ^ n) ^ 8 := by
    have hS_nn : 0 ≤ S_tail := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 : (α ^ (5 * (n - 2)) * S_tail) ^ 8 ≤ ((8 / 3 : ℝ) ^ n) ^ 8 :=
      pow_le_pow_left₀ (mul_nonneg (pow_nonneg hα_pos.le _) hS_nn) hmgf 8
    have hα_pow : (α ^ (5 * (n - 2))) ^ 8 = (5 / 3 : ℝ) ^ (5 * (n - 2)) := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hα8]
    rw [mul_pow, hα_pow] at h1
    have hmul_35 : (3 * S_tail) ^ 8 ≤
        (3 : ℝ) ^ 8 * (5 / 3 : ℝ) ^ 10 * ((8 / 3 : ℝ) ^ 8 * (3 / 5 : ℝ) ^ 5) ^ n := by
      have hinv : (5 / 3 : ℝ) ^ (5 * (n - 2)) * (3 / 5 : ℝ) ^ (5 * n) = (3 / 5 : ℝ) ^ 10 := by
        have h5n : 5 * n = 5 * (n - 2) + 10 := by omega
        rw [h5n, pow_add, ← mul_assoc, ← mul_pow]
        norm_num
      have hpos35 : (0 : ℝ) < (3 / 5 : ℝ) ^ (5 * n) := by positivity
      have h2 := mul_le_mul_of_nonneg_right h1 hpos35.le
      have h3 : (3 / 5 : ℝ) ^ 10 * S_tail ^ 8 ≤ ((8 / 3 : ℝ) ^ 8 * (3 / 5 : ℝ) ^ 5) ^ n := by
        have hL : (5 / 3 : ℝ) ^ (5 * (n - 2)) * S_tail ^ 8 * (3 / 5 : ℝ) ^ (5 * n) =
            (3 / 5 : ℝ) ^ 10 * S_tail ^ 8 := by
          calc (5 / 3 : ℝ) ^ (5 * (n - 2)) * S_tail ^ 8 * (3 / 5 : ℝ) ^ (5 * n)
              = ((5 / 3 : ℝ) ^ (5 * (n - 2)) * (3 / 5 : ℝ) ^ (5 * n)) * S_tail ^ 8 := by ring
            _ = (3 / 5 : ℝ) ^ 10 * S_tail ^ 8 := by rw [hinv]
        have hR : ((8 / 3 : ℝ) ^ n) ^ 8 * (3 / 5 : ℝ) ^ (5 * n) =
            ((8 / 3 : ℝ) ^ 8 * (3 / 5 : ℝ) ^ 5) ^ n := by
          rw [← pow_mul, Nat.mul_comm n 8, pow_mul, pow_mul, ← mul_pow]
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ 8 * (5 / 3 : ℝ) ^ 10)
      have h5 : (3 : ℝ) ^ 8 * (5 / 3 : ℝ) ^ 10 * ((3 / 5 : ℝ) ^ 10 * S_tail ^ 8) = (3 * S_tail) ^ 8 := by
        rw [mul_pow]; ring
      linarith
    have hconst1 : (3 : ℝ) ^ 8 * (5 / 3 : ℝ) ^ 10 ≤ (6 : ℝ) ^ 8 := by norm_num
    have hconst2 : ((8 / 3 : ℝ) ^ 8 * (3 / 5 : ℝ) ^ 5) ^ n ≤ ((194 / 100 : ℝ) ^ 8) ^ n :=
      pow_le_pow_left₀ (by positivity) (by norm_num) n
    have hcomb : (3 : ℝ) ^ 8 * (5 / 3 : ℝ) ^ 10 * ((8 / 3 : ℝ) ^ 8 * (3 / 5 : ℝ) ^ 5) ^ n ≤
        (6 : ℝ) ^ 8 * ((194 / 100 : ℝ) ^ 8) ^ n :=
      mul_le_mul hconst1 hconst2 (by positivity) (by positivity)
    have hR : (6 : ℝ) ^ 8 * ((194 / 100 : ℝ) ^ 8) ^ n = (6 * (194 / 100 : ℝ) ^ n) ^ 8 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 8 n]
    linarith
  have h3S : 3 * S_tail ≤ 6 * (194 / 100 : ℝ) ^ n :=
    le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) hpow8_le
  exact hdiff_R.trans h3S

/-- **Pillar 2C (`periodic_reciprocal_mass_lt_235` — Global Unconditional Reciprocal-Mass Bound):**
For ANY finite set `P : Finset ℕ` satisfying `∀ x ∈ P, verifiedFloor < x`, `∀ x ∈ P, ¬ (3 ∣ x)`,
and `∀ n, (∀ x ∈ P, shortIter n x ∈ P) ∧ Set.InjOn (shortIter n) ↑P`:
`∑ x ∈ P, (1 : ℝ) / x < 235 / 100`. -/
theorem periodic_reciprocal_mass_lt_235 {P : Finset ℕ}
    (hfloor : ∀ x ∈ P, verifiedFloor < x) (hno3 : ∀ x ∈ P, ¬ (3 ∣ x))
    (hiter : ∀ n : ℕ, (∀ x ∈ P, shortIter n x ∈ P) ∧ Set.InjOn (shortIter n) ↑P) :
    ∑ x ∈ P, (1 : ℝ) / (x : ℝ) < 235 / 100 := by
  -- Pick `N ≥ 256` so every `x ∈ P` satisfies `x ≤ verifiedFloor + 4 * 2^N`
  set M := P.sup id
  set N := max 256 M
  have hPN : P.filter (· ≤ verifiedFloor + 4 * 2 ^ N) = P := by
    ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hx
    have hxM : x ≤ M := Finset.le_sup (f := id) hx
    have hN2 : N < 2 ^ N := Nat.lt_two_pow_self
    have hMN : M ≤ N := le_max_right 256 M
    omega
  -- Prove inductively for `k : ℕ`:
  -- `∑ x ∈ P.filter (· ≤ Y_{256 + k}), 1/x ≤ ∑ x ∈ P.filter (· ≤ Y_256), 1/x + ∑ j ∈ range k, 3 * (97/100)^(257 + j)`
  have htail_step : ∀ k : ℕ,
      ∑ x ∈ P.filter (· ≤ verifiedFloor + 4 * 2 ^ (256 + k)), (1 : ℝ) / (x : ℝ) ≤
        ∑ x ∈ P.filter (· ≤ verifiedFloor + 4 * 2 ^ 256), (1 : ℝ) / (x : ℝ) +
        ∑ j ∈ Finset.range k, 3 * (97 / 100 : ℝ) ^ (257 + j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      set n := 256 + k + 1
      set Yprev := verifiedFloor + 4 * 2 ^ (256 + k)
      set Ycur := verifiedFloor + 4 * 2 ^ n
      have hsplit : P.filter (· ≤ Ycur) =
          P.filter (· ≤ Yprev) ∪ P.filter (fun x => Yprev < x ∧ x ≤ Ycur) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_union]
        have hle : Yprev ≤ Ycur := by
          dsimp only [Yprev, Ycur, n]
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 256 + k ≤ 256 + k + 1 by omega)
          omega
        constructor
        · rintro ⟨hx, h⟩
          by_cases h1 : x ≤ Yprev
          · exact Or.inl ⟨hx, h1⟩
          · exact Or.inr ⟨hx, by omega, h⟩
        · rintro (⟨hx, h⟩ | ⟨hx, _, h⟩) <;> exact ⟨hx, by omega⟩
      have hdisj : Disjoint (P.filter (· ≤ Yprev)) (P.filter (fun x => Yprev < x ∧ x ≤ Ycur)) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
      have hshell : ∑ x ∈ P.filter (fun x => Yprev < x ∧ x ≤ Ycur), (1 : ℝ) / (x : ℝ) ≤
          3 * (97 / 100 : ℝ) ^ n := by
        have hY_ge : (2 : ℝ) * (2 : ℝ) ^ n ≤ (Yprev : ℝ) := by
          have hnat : 2 * 2 ^ n ≤ Yprev := by
            dsimp only [Yprev, n]
            rw [pow_succ]; omega
          exact_mod_cast hnat
        have h2pos : (0 : ℝ) < 2 * (2 : ℝ) ^ n := by positivity
        calc ∑ x ∈ P.filter (fun x => Yprev < x ∧ x ≤ Ycur), (1 : ℝ) / (x : ℝ)
            ≤ ∑ _x ∈ P.filter (fun x => Yprev < x ∧ x ≤ Ycur), (1 : ℝ) / (2 * (2 : ℝ) ^ n) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hx_gt : Yprev < x := (Finset.mem_filter.mp hx).2.1
              have hxR : (2 : ℝ) * (2 : ℝ) ^ n ≤ (x : ℝ) := hY_ge.trans (by exact_mod_cast le_of_lt hx_gt)
              exact one_div_le_one_div_of_le h2pos hxR
          _ = ((P.filter (fun x => Yprev < x ∧ x ≤ Ycur)).card : ℝ) / (2 * (2 : ℝ) ^ n) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          _ ≤ (6 * (194 / 100 : ℝ) ^ n) / (2 * (2 : ℝ) ^ n) := by
              refine div_le_div_of_nonneg_right ?_ h2pos.le
              have hinc := dyadic_tail_increment_le (P := P) (n := n) (by omega) hfloor hno3
                (hiter n).1 (hiter n).2
              simpa only [show n - 1 = 256 + k by omega] using hinc
          _ = 3 * (97 / 100 : ℝ) ^ n := by
              rw [show (194 / 100 : ℝ) = 2 * (97 / 100 : ℝ) by norm_num, mul_pow]
              field_simp; ring
      rw [show 256 + (k + 1) = n by omega, hsplit, Finset.sum_union hdisj, Finset.sum_range_succ]
      have hn_eq : 257 + k = n := by omega
      rw [hn_eq]
      have hcomb := add_le_add ih hshell
      rw [← add_assoc]
      exact hcomb
  have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range k, 3 * (97 / 100 : ℝ) ^ (257 + j) ≤
      100 * (97 / 100 : ℝ) ^ 257 := by
    intro k
    have hsum_gen : ∀ (c : ℝ) (m : ℕ),
        ∑ j ∈ Finset.range m, 3 * (c * (97 / 100 : ℝ) ^ j) =
        100 * c * (1 - (97 / 100 : ℝ) ^ m) := by
      intro c m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    have hsum_id : ∑ j ∈ Finset.range k, 3 * (97 / 100 : ℝ) ^ (257 + j) =
        100 * (97 / 100 : ℝ) ^ 257 * (1 - (97 / 100 : ℝ) ^ k) := by
      simpa only [pow_add] using hsum_gen ((97 / 100 : ℝ) ^ 257) k
    rw [hsum_id]
    have hnonneg : (0 : ℝ) ≤ (97 / 100 : ℝ) ^ k := pow_nonneg (by norm_num) k
    have hc_nn : (0 : ℝ) ≤ (97 / 100 : ℝ) ^ 257 := pow_nonneg (by norm_num) 257
    have hpos : (0 : ℝ) ≤ 100 * (97 / 100 : ℝ) ^ 257 := mul_nonneg (by norm_num) hc_nn
    calc 100 * (97 / 100 : ℝ) ^ 257 * (1 - (97 / 100 : ℝ) ^ k)
        ≤ 100 * (97 / 100 : ℝ) ^ 257 * 1 := mul_le_mul_of_nonneg_left (by linarith) hpos
      _ = 100 * (97 / 100 : ℝ) ^ 257 := mul_one _
  have htail_lt : 100 * (97 / 100 : ℝ) ^ 257 < 4 / 100 := by
    have hnat : 2500 * (97 ^ 256 * 97) < 100 ^ 256 * 100 := by decide
    have hnat' : 2500 * 97 ^ 257 < 100 ^ 257 := by simpa only [pow_succ] using hnat
    have hR0 : ((2500 * 97 ^ 257 : ℕ) : ℝ) < ((100 ^ 257 : ℕ) : ℝ) := by exact_mod_cast hnat'
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR0
    set p97 : ℝ := (97 : ℝ) ^ 257
    set p100 : ℝ := (100 : ℝ) ^ 257
    have hR : 2500 * p97 < p100 := hR0
    have hp100 : 0 < p100 := pow_pos (by norm_num) 257
    rw [div_pow]
    change 100 * (p97 / p100) < 4 / 100
    rw [mul_div_assoc', div_lt_div_iff₀ hp100 (by norm_num)]
    have hmul4 : 100 * p97 * 100 = 4 * (2500 * p97) := by
      have hgen : ∀ x : ℝ, 100 * x * 100 = 4 * (2500 * x) := fun x => by ring
      exact hgen p97
    rw [hmul4]
    exact mul_lt_mul_of_pos_left hR (by norm_num)
  have hfin := periodic_reciprocal_mass_fin_lt_231 hfloor hno3 hiter
  have hN_eq : 256 + (N - 256) = N := by dsimp only [N]; omega
  have htotal := htail_step (N - 256)
  rw [hN_eq, hPN] at htotal
  have hgeomN := hgeom (N - 256)
  have hadd : ∑ x ∈ P.filter (· ≤ verifiedFloor + 4 * 2 ^ 256), (1 : ℝ) / (x : ℝ) +
      100 * (97 / 100 : ℝ) ^ 257 < (231 / 100 : ℝ) + (4 / 100 : ℝ) := add_lt_add hfin htail_lt
  have hsum235 : (231 / 100 : ℝ) + (4 / 100 : ℝ) = 235 / 100 := by norm_num
  rw [hsum235] at hadd
  exact lt_of_le_of_lt (htotal.trans (add_le_add le_rfl hgeomN)) hadd

end Pillar2CertificateAndMassBound

/-! ### 2.4 Global Simultaneous Gap Bound `∑ Λ_c < 3/5`, Exact Ceiling Pin `S = ⌈K log₂ 3⌉`, Sharper Zero-Fiber Bound & Odd-Period Sparsity -/

section Pillar2GlobalGapAndCorollaries

/-- **Pillar 2D (`global_primitive_cycle_gap_sum_lt_three_fifths`):**
For ANY finite collection `C` of distinct nontrivial primitive positive cycles of frozen
`Collatz.iter`, the sum of logarithmic gaps across ALL cycles in `C` simultaneously satisfies:
`∑ c ∈ C, (S_c * log 2 - K_c * log 3) < 235 / 400 < 3 / 5 < log 2`. -/
theorem global_primitive_cycle_gap_sum_lt_three_fifths {C : Finset (ℕ × ℕ)}
    (hC : IsDistinctPrimitiveCycleSet C) :
    let G := ∑ c ∈ C, ((evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3)
    G < 235 / 400 ∧ G < 3 / 5 ∧ G < Real.log 2 := by
  dsimp only
  obtain ⟨hfloor, hno3, hclosed, hinj, hsurj, hiter, hgap_eq⟩ := periodic_union_properties hC
  set P := cycleUnionStates C
  have hmass : ∑ x ∈ P, (1 : ℝ) / (x : ℝ) < 235 / 100 :=
    periodic_reciprocal_mass_lt_235 hfloor hno3 hiter
  -- Split `P` into even and odd shortcut states
  set Pev := P.filter (fun x => x % 2 = 0)
  set Pod := P.filter (fun x => x % 2 = 1)
  have hsplit : P = Pev ∪ Pod := by
    ext x; simp only [Pev, Pod, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx; rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · exact Or.inl ⟨hx, h0⟩
      · exact Or.inr ⟨hx, h1⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint Pev Pod := by
    rw [Finset.disjoint_filter]; intro x _ h0 h1; omega
  set E : ℝ := ∑ x ∈ Pev, (1 : ℝ) / (x : ℝ)
  set O : ℝ := ∑ x ∈ Pod, (1 : ℝ) / (x : ℝ)
  have hEO : E + O = ∑ x ∈ P, (1 : ℝ) / (x : ℝ) := by
    dsimp only [E, O]; rw [hsplit, Finset.sum_union hdisj]
  -- Permutation invariance of `shortStep` on `P`: `∑_{x ∈ P} 1/x = ∑_{x ∈ P} 1 / shortStep x`
  have hperm : ∑ x ∈ P, (1 : ℝ) / (shortStep x : ℝ) = ∑ x ∈ P, (1 : ℝ) / (x : ℝ) :=
    Finset.sum_bij (fun x _ => shortStep x)
      (fun x hx => hclosed x hx)
      (fun x₁ hx₁ x₂ hx₂ h => hinj hx₁ hx₂ h)
      (fun y hy => by rcases hsurj y hy with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)
      (fun _ _ => rfl)
  have hev_sum : ∑ x ∈ Pev, (1 : ℝ) / (shortStep x : ℝ) = 2 * E := by
    dsimp only [E]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxP := (Finset.mem_filter.mp hx).1
    have hxev := (Finset.mem_filter.mp hx).2
    have hxpos : (0 : ℝ) < (x : ℝ) := by
      have := hfloor x hxP; unfold verifiedFloor at this; positivity
    have hstep : shortStep x = x / 2 := by unfold shortStep; simp [hxev]
    have h2 : 2 * shortStep x = x := by omega
    have h2R : (2 : ℝ) * (shortStep x : ℝ) = (x : ℝ) := by exact_mod_cast h2
    have hst_pos : (0 : ℝ) < (shortStep x : ℝ) := by linarith
    field_simp [hxpos.ne', hst_pos.ne']
    linarith
  have hod_sum : ∑ x ∈ Pod, (1 : ℝ) / (shortStep x : ℝ) =
      ∑ x ∈ Pod, (2 : ℝ) / (3 * (x : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxP := (Finset.mem_filter.mp hx).1
    have hxod := (Finset.mem_filter.mp hx).2
    have hxpos : (0 : ℝ) < (x : ℝ) := by
      have := hfloor x hxP; unfold verifiedFloor at this; positivity
    have hne0 : ¬ (x % 2 = 0) := by omega
    have hstep : shortStep x = (3 * x + 1) / 2 := by unfold shortStep; simp [hne0]
    have h2 : 2 * shortStep x = 3 * x + 1 := by omega
    have h2R : (2 : ℝ) * (shortStep x : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast h2
    have hst_pos : (0 : ℝ) < (shortStep x : ℝ) := by linarith
    field_simp [hst_pos.ne']; linarith
  have hE_eq : E = ∑ x ∈ Pod, ((1 : ℝ) / (x : ℝ) - (2 : ℝ) / (3 * (x : ℝ) + 1)) := by
    have h1 : 2 * E + ∑ x ∈ Pod, (2 : ℝ) / (3 * (x : ℝ) + 1) = E + O := by
      calc 2 * E + ∑ x ∈ Pod, (2 : ℝ) / (3 * (x : ℝ) + 1)
          = ∑ x ∈ Pev, (1 : ℝ) / (shortStep x : ℝ) + ∑ x ∈ Pod, (1 : ℝ) / (shortStep x : ℝ) := by
              rw [hev_sum, hod_sum]
        _ = ∑ x ∈ P, (1 : ℝ) / (shortStep x : ℝ) := by rw [hsplit, Finset.sum_union hdisj]
        _ = ∑ x ∈ P, (1 : ℝ) / (x : ℝ) := hperm
        _ = E + O := hEO.symm
    rw [Finset.sum_sub_distrib]
    change E = O - ∑ x ∈ Pod, (2 : ℝ) / (3 * (x : ℝ) + 1)
    linarith
  have hO3_le_E : O / 3 ≤ E := by
    rw [hE_eq]
    have hO3_eq : O / 3 = ∑ x ∈ Pod, (1 : ℝ) / (3 * (x : ℝ)) := by
      dsimp only [O]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hO3_eq]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxpos : (0 : ℝ) < (x : ℝ) := by
      have := hfloor x (Finset.mem_filter.mp hx).1; unfold verifiedFloor at this; positivity
    have h31 : (0 : ℝ) < 3 * (x : ℝ) + 1 := by linarith
    have hdiff : (1 : ℝ) / (x : ℝ) - (2 : ℝ) / (3 * (x : ℝ) + 1) - (1 : ℝ) / (3 * (x : ℝ)) =
        2 / (3 * (x : ℝ) * (3 * (x : ℝ) + 1)) := by
      field_simp [hxpos.ne', h31.ne']; ring
    have hnn : (0 : ℝ) ≤ 2 / (3 * (x : ℝ) * (3 * (x : ℝ) + 1)) := by positivity
    linarith
  have hgap_le : ∑ x ∈ Pod, Real.log (1 + 1 / (3 * (x : ℝ))) ≤ O / 3 := by
    have hO3_eq : O / 3 = ∑ x ∈ Pod, (1 : ℝ) / (3 * (x : ℝ)) := by
      dsimp only [O]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hO3_eq]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxpos : (0 : ℝ) < (x : ℝ) := by
      have := hfloor x (Finset.mem_filter.mp hx).1; unfold verifiedFloor at this; positivity
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (x : ℝ)))
    linarith
  have hG_lt_235 : ∑ c ∈ C, ((evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3) <
      235 / 400 := by
    rw [hgap_eq]
    linarith
  have hlog2 := Real.log_two_gt_d9
  exact ⟨hG_lt_235, by linarith, by linarith⟩

/-- **Pillar 2E — Corollary 1 (`every_nontrivial_primitive_cycle_S_eq_ceil`):**
EVERY nontrivial primitive positive cycle `(n, L)` of frozen `Collatz.iter` (`K = oddCount L n`,
`S = evenCount L n`) satisfies:
1. `0 < S * log 2 - K * log 3 < 3 / 5 < log 2`,
2. **`2 ^ (S - 1) < 3 ^ K ∧ 3 ^ K < 2 ^ S`**,
3. **`S = ⌈K · log₂ 3⌉` EXACTLY** (`S = Nat.ceil (K * (Real.log 3 / Real.log 2))`). -/
theorem every_nontrivial_primitive_cycle_S_eq_ceil {n L : ℕ}
    (h : IsPrimitiveNontrivialFrozenCycle n L) :
    let K := oddCount L n
    let S := evenCount L n
    0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ∧
    (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 < 3 / 5 ∧
    2 ^ (S - 1) < 3 ^ K ∧
    3 ^ K < 2 ^ S ∧
    S = Nat.ceil ((K : ℝ) * (Real.log 3 / Real.log 2)) := by
  dsimp only
  set K := oddCount L n
  set S := evenCount L n
  have hspec := primitive_cycle_shortcut_spec h
  have hK1 : 1 ≤ K := hspec.1
  have hKS : K < S := hspec.2.1
  have h32 : 3 ^ K < 2 ^ S := hspec.2.2.2.1
  have hC : IsDistinctPrimitiveCycleSet {(n, L)} := by
    refine ⟨fun c hc => by simp only [Finset.mem_singleton] at hc; subst hc; exact h,
            fun c₁ hc₁ c₂ hc₂ hne => by
              simp only [Finset.mem_singleton] at hc₁ hc₂; exact absurd (hc₁.trans hc₂.symm) hne⟩
  have hG := global_primitive_cycle_gap_sum_lt_three_fifths hC
  simp only [Finset.sum_singleton] at hG
  have hpos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have h32R : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast h32
    have hlog := Real.log_lt_log (by positivity) h32R
    rw [Real.log_pow, Real.log_pow] at hlog; linarith
  have hlog_lt : ((S - 1 : ℕ) : ℝ) * Real.log 2 < (K : ℝ) * Real.log 3 := by
    rw [Nat.cast_sub (by omega : 1 ≤ S), Nat.cast_one]
    linarith [hG.2.2]
  have h2_lt_3 : 2 ^ (S - 1) < 3 ^ K := by
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.exp_log (by norm_num : (0 : ℝ) < 3)] at hexp
    exact_mod_cast hexp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : S = Nat.ceil ((K : ℝ) * (Real.log 3 / Real.log 2)) := by
    symm
    rw [Nat.ceil_eq_iff (by omega : S ≠ 0)]
    have h1 : ((S - 1 : ℕ) : ℝ) < (K : ℝ) * (Real.log 3 / Real.log 2) := by
      rw [← mul_div_assoc, lt_div_iff₀ hlog2_pos]; linarith
    have h2 : (K : ℝ) * (Real.log 3 / Real.log 2) ≤ (S : ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ hlog2_pos]; linarith
    exact ⟨h1, h2⟩
  exact ⟨hpos, hG.2.1, h2_lt_3, h32, hceil⟩

/-! ### 2.5 Corollary 2 — Sharper Zero-Fiber Cycle Count & Global Odd-Period Sparsity -/

/-- Nontrivial zero-residue compositions: `w ∈ ZeroResidueCompBin S K` whose associated positive
orbit starting at `binOffset S K w / (2^S - 3^K)` never reaches `1`. -/
noncomputable def NontrivialZeroResidueCompBin (S K : ℕ) : Finset (Fin S → Bool) :=
  (ZeroResidueCompBin S K).filter (fun w =>
    ∀ j : ℕ, Collatz.iter j (binOffset S K w / (2 ^ S - 3 ^ K)) ≠ 1)

private lemma binOffset_mod_two_iff {S K : ℕ} (hS : 0 < S) (b : Fin S → Bool) :
    binOffset S K b % 2 = 1 ↔ b ⟨0, hS⟩ = true := by
  have hsp := binOffset_split_at (K := K) b ⟨0, hS⟩
  have hpre : Finset.univ.filter (fun i : Fin S => i.1 < 0 ∧ b i = true) = ∅ := by
    ext i; simp
  rw [hpre, Finset.sum_empty, zero_add] at hsp
  obtain ⟨q, hq⟩ := two_pow_dvd_suffix_binOffset (K := K) b 0
  rw [hq, pow_one] at hsp
  rw [hsp]
  by_cases hb0 : b ⟨0, hS⟩ = true
  · simp only [hb0, ↓reduceIte, pow_zero, mul_one, iff_true]
    have h3 := three_pow_mod_two (K - 1 - onesBefore b 0)
    omega
  · have hbf : b ⟨0, hS⟩ = false := Bool.eq_false_iff.mpr hb0
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, zero_add, iff_false]
    omega

private lemma zeroResidue_orbit_step {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S) (h32 : 3 ^ K < 2 ^ S)
    {w : Fin S → Bool} (hw : w ∈ ZeroResidueCompBin S K) :
    let D := 2 ^ S - 3 ^ K
    let x := binOffset S K w / D
    0 < x ∧ x % 2 = 1 ∧
    (∀ j : ℕ, shortIter j x = binOffset S K (rotBin ⟨j % S, Nat.mod_lt _ (by omega)⟩ w) / D) ∧
    shortIter S x = x := by
  dsimp only
  have hS : 0 < S := by omega
  set D := 2 ^ S - 3 ^ K
  have hD : 0 < D := by dsimp only [D]; omega
  have hD_odd : D % 2 = 1 := by
    have h2e : 2 ^ S % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    have h3o : 3 ^ K % 2 = 1 := three_pow_mod_two K
    dsimp only [D]; omega
  have hw_f := Finset.mem_filter.mp hw
  have hcomp := (mem_compBin_iff hS).mp hw_f.1
  have hbin : w ∈ BinWord S K := mem_binWord_iff.mpr hcomp.1
  have hdvd_rot : ∀ u : Fin S, D ∣ binOffset S K (rotBin u w) :=
    fun u => (binOffset_dvd_rotBin_iff hK h32 hcomp.1 u).mpr hw_f.2
  have hstep_rot : ∀ u : Fin S,
      shortStep (binOffset S K (rotBin u w) / D) =
      binOffset S K (rotBin ⟨(u.1 + 1) % S, Nat.mod_lt _ hS⟩ w) / D := by
    intro u
    set b := rotBin u w
    have hb_cnt : onesCount b = K := by rw [onesCount_rotBin, hcomp.1]
    have hdb : D ∣ binOffset S K b := hdvd_rot u
    have h1lt : 1 < S := by omega
    have hid := binOffset_rotBin_exact_id h32 hb_cnt ⟨1, h1lt⟩
    have hrot_eq : rotBin ⟨1, h1lt⟩ b = rotBin ⟨(u.1 + 1) % S, Nat.mod_lt _ hS⟩ w := by
      dsimp only [b]; rw [rotBin_add]
    rw [hrot_eq] at hid
    have hdb1 : D ∣ binOffset S K (rotBin ⟨(u.1 + 1) % S, Nat.mod_lt _ hS⟩ w) :=
      hdvd_rot ⟨(u.1 + 1) % S, Nat.mod_lt _ hS⟩
    have hxb_par : (binOffset S K b / D) % 2 = 1 ↔ b ⟨0, hS⟩ = true := by
      have hmul : D * (binOffset S K b / D) = binOffset S K b := Nat.mul_div_cancel' hdb
      have hpar_off : binOffset S K b % 2 = 1 ↔ b ⟨0, hS⟩ = true := binOffset_mod_two_iff hS b
      have hmod : binOffset S K b % 2 = (binOffset S K b / D) % 2 := by
        conv_lhs => rw [← hmul]
        rw [Nat.mul_mod, hD_odd, Nat.one_mul, Nat.mod_mod]
      rw [← hpar_off, hmod]
    by_cases hb0 : b ⟨0, hS⟩ = true
    · have hxodd : (binOffset S K b / D) % 2 = 1 := hxb_par.mpr hb0
      have hob1 : onesBefore b 1 = 1 := by
        rw [onesBefore_succ b hS, onesBefore_zero]; simp [hb0]
      have hfilt1 : Finset.univ.filter (fun t : Fin S => t.1 < 1 ∧ b t = true) = {⟨0, hS⟩} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨ht, _⟩; exact Fin.ext (by change t.1 = 0; omega)
        · rintro rfl; exact ⟨by change 0 < 1; omega, hb0⟩
      rw [hob1, hfilt1, Finset.sum_singleton, onesBefore_zero] at hid
      simp only [pow_one, pow_zero, Nat.sub_self, mul_one] at hid
      have hmul1 : D * (2 * (binOffset S K (rotBin ⟨(u.1 + 1) % S, Nat.mod_lt _ hS⟩ w) / D)) =
          D * (3 * (binOffset S K b / D) + 1) := by
        calc D * (2 * (binOffset S K (rotBin ⟨(u.1 + 1) % S, Nat.mod_lt _ hS⟩ w) / D))
            = 2 * (D * (binOffset S K (rotBin ⟨(u.1 + 1) % S, Nat.mod_lt _ hS⟩ w) / D)) := by ring
          _ = 2 * binOffset S K (rotBin ⟨(u.1 + 1) % S, Nat.mod_lt _ hS⟩ w) := by rw [Nat.mul_div_cancel' hdb1]
          _ = 3 * binOffset S K b + D := by simpa [D] using hid
          _ = 3 * (D * (binOffset S K b / D)) + D := by rw [Nat.mul_div_cancel' hdb]
          _ = D * (3 * (binOffset S K b / D) + 1) := by ring
      have heq2 : 2 * (binOffset S K (rotBin ⟨(u.1 + 1) % S, Nat.mod_lt _ hS⟩ w) / D) =
          3 * (binOffset S K b / D) + 1 := Nat.eq_of_mul_eq_mul_left hD hmul1
      unfold shortStep
      have hne0 : ¬ (binOffset S K b / D % 2 = 0) := by omega
      simp only [hne0, ↓reduceIte]; omega
    · have hxeven : (binOffset S K b / D) % 2 = 0 := by
        have := hxb_par.not.mpr hb0; omega
      have hob1 : onesBefore b 1 = 0 := by
        rw [onesBefore_succ b hS, onesBefore_zero]; simp [hb0]
      have hfilt1 : Finset.univ.filter (fun t : Fin S => t.1 < 1 ∧ b t = true) = ∅ := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨ht, hbt⟩
        have hfin : t = ⟨0, hS⟩ := Fin.ext (by change t.1 = 0; omega)
        exact hb0 (hfin ▸ hbt)
      rw [hob1, hfilt1, Finset.sum_empty] at hid
      simp only [pow_one, pow_zero, one_mul, mul_zero, add_zero] at hid
      have hmul1 : D * (2 * (binOffset S K (rotBin ⟨(u.1 + 1) % S, Nat.mod_lt _ hS⟩ w) / D)) =
          D * (binOffset S K b / D) := by
        calc D * (2 * (binOffset S K (rotBin ⟨(u.1 + 1) % S, Nat.mod_lt _ hS⟩ w) / D))
            = 2 * (D * (binOffset S K (rotBin ⟨(u.1 + 1) % S, Nat.mod_lt _ hS⟩ w) / D)) := by ring
          _ = 2 * binOffset S K (rotBin ⟨(u.1 + 1) % S, Nat.mod_lt _ hS⟩ w) := by rw [Nat.mul_div_cancel' hdb1]
          _ = binOffset S K b := hid
          _ = D * (binOffset S K b / D) := (Nat.mul_div_cancel' hdb).symm
      have heq2 : 2 * (binOffset S K (rotBin ⟨(u.1 + 1) % S, Nat.mod_lt _ hS⟩ w) / D) =
          binOffset S K b / D := Nat.eq_of_mul_eq_mul_left hD hmul1
      unfold shortStep
      simp only [hxeven, ↓reduceIte]; omega
  have hall : ∀ j : ℕ,
      shortIter j (binOffset S K w / D) =
      binOffset S K (rotBin ⟨j % S, Nat.mod_lt _ hS⟩ w) / D := by
    intro j
    induction j with
    | zero =>
      simp only [shortIter, Nat.zero_mod]
      rw [rotBin_zero hS]
    | succ j ih =>
      have hstep : shortIter (j + 1) (binOffset S K w / D) =
          shortStep (shortIter j (binOffset S K w / D)) := by
        rw [shortIter_add]; rfl
      rw [hstep, ih, hstep_rot]
      congr 2; congr 1; ext; dsimp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hx_pos : 0 < binOffset S K w / D := by
    have hpos := binOffset_pos_of_mem_binWord hK hbin
    have hmul := Nat.mul_div_cancel' hw_f.2
    by_contra h0
    have hz : binOffset S K w / D = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, Nat.mul_zero] at hmul; omega
  have hx_odd : (binOffset S K w / D) % 2 = 1 := by
    have hmul := Nat.mul_div_cancel' hw_f.2
    have hpar := (binOffset_mod_two_iff (K := K) hS w).mpr hcomp.2
    have hmod : binOffset S K w % 2 = (binOffset S K w / D) % 2 := by
      conv_lhs => rw [← hmul]
      rw [Nat.mul_mod, hD_odd, Nat.one_mul, Nat.mod_mod]
    omega
  have hret : shortIter S (binOffset S K w / D) = binOffset S K w / D := by
    rw [hall S]
    have hfin : (⟨S % S, Nat.mod_lt _ hS⟩ : Fin S) = ⟨0, hS⟩ := Fin.ext (Nat.mod_self S)
    rw [hfin, rotBin_zero hS]
  exact ⟨hx_pos, hx_odd, hall, hret⟩

private lemma zeroResidue_nontrivial_eq_of_ne_two_mul {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S)
    (h32 : 3 ^ K < 2 ^ S) (hne : S ≠ 2 * K) :
    NontrivialZeroResidueCompBin S K = ZeroResidueCompBin S K := by
  ext w
  simp only [NontrivialZeroResidueCompBin, Finset.mem_filter, and_iff_left_iff_imp]
  intro hw j hj
  set D := 2 ^ S - 3 ^ K
  set x := binOffset S K w / D
  obtain ⟨hx_pos, hx_odd, hall, hret⟩ := zeroResidue_orbit_step hK hKS h32 hw
  change 0 < x at hx_pos
  change x % 2 = 1 at hx_odd
  change ∀ j : ℕ, shortIter j x = binOffset S K (rotBin ⟨j % S, Nat.mod_lt _ (by omega)⟩ w) / D at hall
  change shortIter S x = x at hret
  -- `x` is periodic under `Collatz.iter` with period `L = shortTicks S x`!
  set L := shortTicks S x
  have hL_pos : 1 ≤ L := by
    have := shortTicks_strictMono x (show 0 < S by omega)
    simp only [shortTicks] at this; omega
  have hcyc : Collatz.iter L x = x := by
    rw [← shortIter_eq_iter_shortTicks]; exact hret
  -- Since `iter j x = 1` and `x` is odd and periodic, `x` is in the trivial cycle `{1, 2, 4}`, so `x = 1`!
  have hx1 : x = 1 := by
    have hmul : ∀ q, Collatz.iter (q * L) x = x := by
      intro q; induction q with
      | zero => simp [Collatz.iter]
      | succ q ih => rw [Nat.succ_mul, iter_add', ih, hcyc]
    have htriv : ∀ t, Collatz.iter t 1 = 1 ∨ Collatz.iter t 1 = 2 ∨ Collatz.iter t 1 = 4 := by
      intro t; induction t with
      | zero => exact Or.inl rfl
      | succ t ih =>
        have hstep : Collatz.iter (t + 1) 1 = Collatz.step (Collatz.iter t 1) := by
          rw [iter_add']; rfl
        rw [hstep]
        rcases ih with h | h | h <;> rw [h] <;> decide
    set m := j / L + 1
    have hjle : j ≤ m * L := by
      have hlt := Nat.lt_mul_div_succ j (by omega : 0 < L)
      have hm : m * L = L * (j / L + 1) := by dsimp only [m]; ring
      omega
    have hxeq : x = Collatz.iter (m * L - j) 1 := by
      rw [← hj, ← iter_add', Nat.add_sub_of_le hjle, hmul m]
    rcases htriv (m * L - j) with h | h | h
    · rw [h] at hxeq; exact hxeq
    · rw [h] at hxeq; omega
    · rw [h] at hxeq; omega
  -- If `x = 1`, then `shortIter i 1` alternates `1, 2, 1, 2, ...`, so `shortOddCount S 1 = S / 2` and `2 ∣ S`!
  have hodd_count : shortOddCount S x = K := by
    rw [shortOddCount_eq_onesCount]
    have hvec_eq : shortParVec S x = w := by
      funext i
      simp only [shortParVec]
      rw [hall i.1]
      have hfin_i : (⟨i.1 % S, Nat.mod_lt _ (by omega)⟩ : Fin S) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
      rw [hfin_i]
      have hD_odd : D % 2 = 1 := by
        have h2e : 2 ^ S % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
        have h3o : 3 ^ K % 2 = 1 := three_pow_mod_two K
        dsimp only [D]; omega
      have hcomp := (mem_compBin_iff (by omega : 0 < S)).mp (Finset.mem_filter.mp hw).1
      have hdvd : D ∣ binOffset S K (rotBin i w) :=
        (binOffset_dvd_rotBin_iff hK h32 hcomp.1 i).mpr (Finset.mem_filter.mp hw).2
      have hmul := Nat.mul_div_cancel' hdvd
      have hpar := binOffset_mod_two_iff (K := K) (by omega : 0 < S) (rotBin i w)
      have hrot0 : rotBin i w ⟨0, by omega⟩ = w i := by
        simp only [rotBin, Nat.add_zero, Nat.mod_eq_of_lt i.2]
      rw [hrot0] at hpar
      have hiff : (binOffset S K (rotBin i w) / D) % 2 = 1 ↔ w i = true := by
        have hmod : binOffset S K (rotBin i w) % 2 = (binOffset S K (rotBin i w) / D) % 2 := by
          conv_lhs => rw [← hmul]
          rw [Nat.mul_mod, hD_odd, Nat.one_mul, Nat.mod_mod]
        rw [← hpar, hmod]
      cases hwi : w i
      · exact decide_eq_false (hiff.not.mpr (by rw [hwi]; decide))
      · exact decide_eq_true (hiff.mpr hwi)
    rw [hvec_eq]
    exact ((mem_compBin_iff (by omega : 0 < S)).mp (Finset.mem_filter.mp hw).1).1
  rw [hx1] at hret hodd_count
  have h1_it : ∀ t, shortIter t 1 = if t % 2 = 0 then 1 else 2 := by
    intro t; induction t with
    | zero => simp [shortIter]
    | succ t ih =>
      have hstep : shortIter (t + 1) 1 = shortStep (shortIter t 1) := by rw [shortIter_add]; rfl
      rw [hstep, ih]
      by_cases ht : t % 2 = 0
      · have ht1 : ¬ ((t + 1) % 2 = 0) := by omega
        simp only [ht, ht1, ↓reduceIte]; decide
      · have ht1 : (t + 1) % 2 = 0 := by omega
        simp only [ht, ht1, ↓reduceIte]; decide
  have hS_even : S % 2 = 0 := by
    have hret' := hret
    rw [h1_it S] at hret'
    by_contra hodd; simp only [hodd, ↓reduceIte] at hret'; omega
  have h1_odd : ∀ t, shortOddCount (2 * t) 1 = t := by
    intro t; induction t with
    | zero => rfl
    | succ t ih =>
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega]
      have h2step : shortOddCount ((2 * t + 1) + 1) 1 =
          1 + shortOddCount (2 * t + 1) 2 := by
        change (if 1 % 2 = 1 then 1 else 0) + shortOddCount (2 * t + 1) (shortStep 1) = _
        have hs1 : shortStep 1 = 2 := by decide
        rw [hs1]; norm_num
      have h1step : shortOddCount (2 * t + 1) 2 = shortOddCount (2 * t) 1 := by
        change (if 2 % 2 = 1 then 1 else 0) + shortOddCount (2 * t) (shortStep 2) = _
        have hs2 : shortStep 2 = 1 := by decide
        rw [hs2]; norm_num
      rw [h2step, h1step, ih]; omega
  have hS_eq : S = 2 * (S / 2) := by omega
  rw [hS_eq, h1_odd] at hodd_count
  omega

/-- **Pillar 2F — Corollary 2A (`sharper_zero_fiber_cycle_count`):**
Using Theorem B's global gap sum `< 3 / 5` together with Pillar 1's injectivity of `binOffset`:
1. For EVERY `1 ≤ K < S` with `3^K < 2^S` (`Λ := S log 2 - K log 3`):
   `((NontrivialZeroResidueCompBin S K).card : ℝ) < (3 / 5 : ℝ) * (K : ℝ) / Λ`,
   and whenever `S ≠ 2 * K`, `NontrivialZeroResidueCompBin S K = ZeroResidueCompBin S K`.
2. Unconditionally for ALL `2 ≤ K < S`, `3^K < 2^S`:
   `((NontrivialZeroResidueCompBin S K).card : ℝ) < (3 / 5 : ℝ) * (K : ℝ) ^ 10`.
3. For ALL `1 ≤ K < S`, `K ≤ 10^{105}`, `3^K < 2^S`:
   `((NontrivialZeroResidueCompBin S K).card : ℝ) < (246 / 5 : ℝ) * (K : ℝ) ^ 2`. -/
theorem sharper_zero_fiber_cycle_count :
    (∀ {S K : ℕ}, 1 ≤ K → K < S → 3 ^ K < 2 ^ S →
      ((NontrivialZeroResidueCompBin S K).card : ℝ) <
        (3 / 5 : ℝ) * (K : ℝ) / ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) ∧
      (S ≠ 2 * K → NontrivialZeroResidueCompBin S K = ZeroResidueCompBin S K)) ∧
    (∀ {S K : ℕ}, 2 ≤ K → K < S → 3 ^ K < 2 ^ S →
      ((NontrivialZeroResidueCompBin S K).card : ℝ) < (3 / 5 : ℝ) * (K : ℝ) ^ 10) ∧
    (∀ {S K : ℕ}, 1 ≤ K → K < S → K ≤ 10 ^ 105 → 3 ^ K < 2 ^ S →
      ((NontrivialZeroResidueCompBin S K).card : ℝ) < (246 / 5 : ℝ) * (K : ℝ) ^ 2) := by
  have hmain : ∀ {S K : ℕ}, 1 ≤ K → K < S → 3 ^ K < 2 ^ S →
      ((NontrivialZeroResidueCompBin S K).card : ℝ) <
        (3 / 5 : ℝ) * (K : ℝ) / ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by
    intro S K hK hKS h32
    set D := 2 ^ S - 3 ^ K
    have hD : 0 < D := by dsimp only [D]; omega
    have hS : 0 < S := by omega
    set Λ : ℝ := (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3
    have hΛ_pos : 0 < Λ := by
      have h32R : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast h32
      have hlog := Real.log_lt_log (by positivity) h32R
      rw [Real.log_pow, Real.log_pow] at hlog; dsimp only [Λ]; linarith
    set W := NontrivialZeroResidueCompBin S K
    -- For each `w ∈ W`, associate its canonical primitive cycle `(cycleMin (x w) L_min, L_min)`!
    let xOf : (Fin S → Bool) → ℕ := fun w => binOffset S K w / D
    have hnt_cyc : ∀ w ∈ W, ∃ L_min : ℕ,
        IsPrimitiveNontrivialFrozenCycle (xOf w) L_min ∧
        L_min ∣ shortTicks S (xOf w) ∧
        evenCount (shortTicks S (xOf w)) (xOf w) = S ∧
        oddCount (shortTicks S (xOf w)) (xOf w) = K := by
      intro w hw
      have hw' := Finset.mem_filter.mp hw
      obtain ⟨hx_pos, hx_odd, hall, hret⟩ := zeroResidue_orbit_step hK hKS h32 hw'.1
      change 0 < xOf w at hx_pos
      change xOf w % 2 = 1 at hx_odd
      change ∀ j : ℕ, shortIter j (xOf w) = binOffset S K (rotBin ⟨j % S, Nat.mod_lt _ hS⟩ w) / D at hall
      change shortIter S (xOf w) = xOf w at hret
      set L := shortTicks S (xOf w)
      have hL1 : 1 ≤ L := by
        have := shortTicks_strictMono (xOf w) hS; simp only [shortTicks] at this; omega
      have hcycL : Collatz.iter L (xOf w) = xOf w := by
        dsimp only [L]; rw [← shortIter_eq_iter_shortTicks]; exact hret
      have hex : ∃ t : ℕ, 1 ≤ t ∧ Collatz.iter t (xOf w) = xOf w := ⟨L, hL1, hcycL⟩
      let L_min := Nat.find hex
      have hspec : 1 ≤ L_min ∧ Collatz.iter L_min (xOf w) = xOf w := Nat.find_spec hex
      have hprim : IsPrimitiveNontrivialFrozenCycle (xOf w) L_min := by
        refine ⟨⟨hspec.1, hspec.2, hx_pos, hw'.2⟩, fun t ht0 htL => ?_⟩
        intro hret_t
        exact Nat.find_min hex htL ⟨by omega, hret_t⟩
      -- Minimal period `L_min` divides `L`
      have hdvd_L : L_min ∣ L := by
        have hmul_min : ∀ q, Collatz.iter (q * L_min) (xOf w) = xOf w := by
          intro q; induction q with
          | zero => simp [Collatz.iter]
          | succ q ih => rw [Nat.succ_mul, iter_add', ih, hspec.2]
        have hmod : Collatz.iter (L % L_min) (xOf w) = xOf w := by
          have hdiv : L = (L / L_min) * L_min + L % L_min := by
            have := Nat.div_add_mod L L_min; linarith
          have h1 := hcycL
          conv_lhs at h1 => rw [hdiv, iter_add', hmul_min]
          exact h1
        have hrem0 : L % L_min = 0 := by
          by_contra hne0
          have hlt := Nat.mod_lt L (by omega : 0 < L_min)
          exact hprim.2 (L % L_min) (Nat.pos_of_ne_zero hne0) hlt hmod
        exact Nat.dvd_of_mod_eq_zero hrem0
      -- `oddCount L (xOf w) = K` and `evenCount L (xOf w) = S`
      have hES : evenCount L (xOf w) = S := (evenCount_shortTicks S (xOf w)).1
      have hOK : oddCount L (xOf w) = K := by
        rw [(evenCount_shortTicks S (xOf w)).2, shortOddCount_eq_onesCount]
        have hvec_eq : shortParVec S (xOf w) = w := by
          funext i
          simp only [shortParVec]
          rw [hall i.1]
          have hfin_i : (⟨i.1 % S, Nat.mod_lt _ hS⟩ : Fin S) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
          rw [hfin_i]
          have hD_odd : D % 2 = 1 := by
            have h2e : 2 ^ S % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
            have h3o : 3 ^ K % 2 = 1 := three_pow_mod_two K
            dsimp only [D]; omega
          have hcomp := (mem_compBin_iff hS).mp (Finset.mem_filter.mp hw'.1).1
          have hdvd := (binOffset_dvd_rotBin_iff hK h32 hcomp.1 i).mpr (Finset.mem_filter.mp hw'.1).2
          have hmul := Nat.mul_div_cancel' hdvd
          have hpar := binOffset_mod_two_iff (K := K) hS (rotBin i w)
          have hrot0 : rotBin i w ⟨0, hS⟩ = w i := by
            simp only [rotBin, Nat.add_zero, Nat.mod_eq_of_lt i.2]
          rw [hrot0] at hpar
          have hiff : (binOffset S K (rotBin i w) / D) % 2 = 1 ↔ w i = true := by
            have hmod : binOffset S K (rotBin i w) % 2 = (binOffset S K (rotBin i w) / D) % 2 := by
              conv_lhs => rw [← hmul]
              rw [Nat.mul_mod, hD_odd, Nat.one_mul, Nat.mod_mod]
            rw [← hpar, hmod]
          cases hwi : w i
          · exact decide_eq_false (hiff.not.mpr (by rw [hwi]; decide))
          · exact decide_eq_true (hiff.mpr hwi)
        rw [hvec_eq]
        exact ((mem_compBin_iff hS).mp (Finset.mem_filter.mp hw'.1).1).1
      exact ⟨L_min, hprim, hdvd_L, hES, hOK⟩
    let canon : (Fin S → Bool) → ℕ × ℕ := fun w =>
      if h : w ∈ W then
        let L_min := Classical.choose (hnt_cyc w h)
        (cycleMin (xOf w) L_min, L_min)
      else (0, 0)
    have hcanon_spec : ∀ w ∈ W,
        let c := canon w
        IsPrimitiveNontrivialFrozenCycle c.1 c.2 ∧
        xOf w ∈ (cycleShortcutSet c.1 c.2).filter (fun x => x % 2 = 1) ∧
        (evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3 =
          ((oddCount c.2 c.1 : ℝ) / (K : ℝ)) * Λ := by
      intro w hw
      have hspec := Classical.choose_spec (hnt_cyc w hw)
      set L_min := Classical.choose (hnt_cyc w hw)
      have hc_eq : canon w = (cycleMin (xOf w) L_min, L_min) := by simp [canon, hw, L_min]
      rw [hc_eq]
      dsimp only
      obtain ⟨hprim, hdvd_L, hES, hOK⟩ := hspec
      have hf := frozen_cycle_exact_step_ratio_and_min hprim.1
      obtain ⟨_, _, _, _, x_min, ⟨i₀, hi₀, hi₀_eq⟩, hx_min, _, _, _, _, _, _, _, _⟩ := hf
      have hne_orb : (frozenOrbit (xOf w) L_min).Nonempty :=
        ⟨xOf w, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hprim.1.1, rfl⟩⟩
      have hcmin_eq : cycleMin (xOf w) L_min = x_min := by
        unfold cycleMin
        simp only [hne_orb, ↓reduceDIte]
        apply le_antisymm
        · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i₀, Finset.mem_range.mpr hi₀, hi₀_eq⟩)
        · rcases Finset.mem_image.mp (Finset.min'_mem _ hne_orb) with ⟨j, _, hj⟩
          rw [← hj]; exact hx_min j
      have hshift := cycle_shift_preserves_primitive hprim i₀
      rw [hi₀_eq, ← hcmin_eq] at hshift
      obtain ⟨hprim_c, hOc, hEc, horb_c⟩ := hshift
      -- Show `xOf w ∈ (cycleShortcutSet (cycleMin (xOf w) L_min) L_min).filter (· % 2 = 1)`!
      have hx_odd : xOf w % 2 = 1 :=
        (zeroResidue_orbit_step hK hKS h32 (Finset.mem_filter.mp hw).1).2.1
      have hsc_c := primitive_cycle_shortcut_spec hprim_c
      have hx_in_short : xOf w ∈ cycleShortcutSet (cycleMin (xOf w) L_min) L_min := by
        -- Every odd element of `frozenOrbit` lies in `cycleShortcutSet`!
        have hodd_sub : (cycleShortcutSet (cycleMin (xOf w) L_min) L_min).filter (fun x => x % 2 = 1) ⊆
            (frozenOrbit (cycleMin (xOf w) L_min) L_min).filter (fun x => x % 2 = 1) :=
          Finset.filter_subset_filter _ hsc_c.2.2.2.2.2.2.2.2.1
        have hcard_forb_odd : ((frozenOrbit (cycleMin (xOf w) L_min) L_min).filter (fun x => x % 2 = 1)).card =
            oddCount L_min (cycleMin (xOf w) L_min) := by
          have hinj_f : Set.InjOn (fun j => Collatz.iter j (cycleMin (xOf w) L_min)) ↑(Finset.range L_min) := by
            have hlt_ne : ∀ j₁ j₂, j₁ < j₂ → j₂ < L_min →
                Collatz.iter j₁ (cycleMin (xOf w) L_min) ≠ Collatz.iter j₂ (cycleMin (xOf w) L_min) := by
              intro j₁ j₂ hlt hj₂ heq
              have hstep : Collatz.iter (j₂ - j₁) (Collatz.iter j₁ (cycleMin (xOf w) L_min)) =
                  Collatz.iter j₁ (cycleMin (xOf w) L_min) := by
                rw [← iter_add', show j₁ + (j₂ - j₁) = j₂ by omega, heq]
              have hret : Collatz.iter (j₂ - j₁) (cycleMin (xOf w) L_min) = cycleMin (xOf w) L_min := by
                calc Collatz.iter (j₂ - j₁) (cycleMin (xOf w) L_min)
                    = Collatz.iter (j₂ - j₁) (Collatz.iter L_min (cycleMin (xOf w) L_min)) := by rw [hprim_c.1.2.1]
                  _ = Collatz.iter (L_min + (j₂ - j₁)) (cycleMin (xOf w) L_min) := (iter_add' _ _ _).symm
                  _ = Collatz.iter (j₁ + (j₂ - j₁) + (L_min - j₁)) (cycleMin (xOf w) L_min) := by congr 1; omega
                  _ = Collatz.iter (L_min - j₁) (Collatz.iter (j₂ - j₁) (Collatz.iter j₁ (cycleMin (xOf w) L_min))) := by
                      rw [iter_add', iter_add']
                  _ = Collatz.iter (L_min - j₁) (Collatz.iter j₁ (cycleMin (xOf w) L_min)) := by rw [hstep]
                  _ = Collatz.iter L_min (cycleMin (xOf w) L_min) := by rw [← iter_add', show j₁ + (L_min - j₁) = L_min by omega]
                  _ = cycleMin (xOf w) L_min := hprim_c.1.2.1
              exact hprim_c.2 (j₂ - j₁) (by omega) (by omega) hret
            intro j₁ hj₁ j₂ hj₂ heq
            simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
            rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
            · exact absurd heq (hlt_ne j₁ j₂ hlt hj₂)
            · rfl
            · exact absurd heq.symm (hlt_ne j₂ j₁ hgt hj₁)
          have himg : (frozenOrbit (cycleMin (xOf w) L_min) L_min).filter (fun x => x % 2 = 1) =
              ((Finset.range L_min).filter (fun j => Collatz.iter j (cycleMin (xOf w) L_min) % 2 = 1)).image
                (fun j => Collatz.iter j (cycleMin (xOf w) L_min)) := by
            ext x; simp only [frozenOrbit, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨j, hj, rfl⟩, ho⟩; exact ⟨j, ⟨hj, ho⟩, rfl⟩
            · rintro ⟨j, ⟨hj, ho⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, ho⟩
          rw [himg, Finset.card_image_of_injOn (hinj_f.mono (fun j hj => (Finset.mem_filter.mp hj).1))]
          rfl
        have hodd_eq : (cycleShortcutSet (cycleMin (xOf w) L_min) L_min).filter (fun x => x % 2 = 1) =
            (frozenOrbit (cycleMin (xOf w) L_min) L_min).filter (fun x => x % 2 = 1) :=
          Finset.eq_of_subset_of_card_le hodd_sub (by rw [hcard_forb_odd, hsc_c.2.2.2.2.2.2.2.2.2.2.1])
        have hx_in_forb : xOf w ∈ (frozenOrbit (cycleMin (xOf w) L_min) L_min).filter (fun x => x % 2 = 1) := by
          rw [Finset.mem_filter, horb_c]
          exact ⟨Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hprim.1.1, rfl⟩, hx_odd⟩
        rw [← hodd_eq] at hx_in_forb
        exact (Finset.mem_filter.mp hx_in_forb).1
      -- Ratio scaling: `shortTicks S (xOf w) = d * L_min` gives `S = d * S_c` and `K = d * K_c`!
      rcases hdvd_L with ⟨d, hd_eq⟩
      have hev_mul : ∀ q, evenCount (q * L_min) (xOf w) = q * evenCount L_min (xOf w) := by
        intro q; induction q with
        | zero => simp [evenCount]
        | succ q ih =>
          rw [Nat.succ_mul, evenCount_add, ih]
          have hq : Collatz.iter (q * L_min) (xOf w) = xOf w := by
            clear ih; induction q with
            | zero => simp [Collatz.iter]
            | succ q ihq => rw [Nat.succ_mul, iter_add', ihq, hprim.1.2.1]
          rw [hq, Nat.succ_mul]
      have hodd_mul : ∀ q, oddCount (q * L_min) (xOf w) = q * oddCount L_min (xOf w) := by
        intro q; induction q with
        | zero => simp [oddCount]
        | succ q ih =>
          rw [Nat.succ_mul, oddCount_add, ih]
          have hq : Collatz.iter (q * L_min) (xOf w) = xOf w := by
            clear ih; induction q with
            | zero => simp [Collatz.iter]
            | succ q ihq => rw [Nat.succ_mul, iter_add', ihq, hprim.1.2.1]
          rw [hq, Nat.succ_mul]
      have hS_d : S = d * evenCount L_min (cycleMin (xOf w) L_min) := by
        rw [← hES, hd_eq, Nat.mul_comm, hev_mul, hEc]
      have hK_d : K = d * oddCount L_min (cycleMin (xOf w) L_min) := by
        rw [← hOK, hd_eq, Nat.mul_comm, hodd_mul, hOc]
      have hd_pos : 0 < d := by
        by_contra h0; have hd0 : d = 0 := by omega
        rw [hd0, zero_mul] at hK_d; omega
      have hgap_scale : (evenCount L_min (cycleMin (xOf w) L_min) : ℝ) * Real.log 2 -
          (oddCount L_min (cycleMin (xOf w) L_min) : ℝ) * Real.log 3 =
          ((oddCount L_min (cycleMin (xOf w) L_min) : ℝ) / (K : ℝ)) * Λ := by
        have hSR : (S : ℝ) = (d : ℝ) * (evenCount L_min (cycleMin (xOf w) L_min) : ℝ) := by exact_mod_cast hS_d
        have hKR : (K : ℝ) = (d : ℝ) * (oddCount L_min (cycleMin (xOf w) L_min) : ℝ) := by exact_mod_cast hK_d
        have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
        have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        dsimp only [Λ]
        rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hKposR.ne', hSR, hKR]
        ring
      exact ⟨hprim_c, Finset.mem_filter.mpr ⟨hx_in_short, hx_odd⟩, hgap_scale⟩
    -- Build `C := W.image canon` and prove `IsDistinctPrimitiveCycleSet C`!
    set C := W.image canon
    have hC_dist : IsDistinctPrimitiveCycleSet C := by
      refine ⟨fun c hc => by
        rcases Finset.mem_image.mp hc with ⟨w, hw, rfl⟩
        exact (hcanon_spec w hw).1, ?_⟩
      intro c₁ hc₁ c₂ hc₂ hne
      rcases Finset.mem_image.mp hc₁ with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨w₂, hw₂, rfl⟩
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      -- If `frozenOrbit c₁` and `frozenOrbit c₂` intersect at `z`, both are the SAME orbit!
      have h1 := (hcanon_spec w₁ hw₁).1
      have h2 := (hcanon_spec w₂ hw₂).1
      rcases Finset.mem_image.mp hz₁ with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨j₂, hj₂, hj₂_eq⟩
      have hs1 := cycle_shift_preserves_primitive h1 j₁
      have hs2 := cycle_shift_preserves_primitive h2 j₂
      rw [hj₂_eq] at hs2
      -- Minimal period of `z` is unique: `c₁.2 = c₂.2`!
      have hL_eq : (canon w₁).2 = (canon w₂).2 := by
        rcases lt_trichotomy (canon w₁).2 (canon w₂).2 with hlt | heq | hgt
        · exact absurd hs1.1.1.2.1 (hs2.1.2 _ hs1.1.1.1 hlt)
        · exact heq
        · exact absurd hs2.1.1.2.1 (hs1.1.2 _ hs2.1.1.1 hgt)
      -- Same starting point `z` and same period ⇒ identical `frozenOrbit`!
      have horb_eq : frozenOrbit (canon w₁).1 (canon w₁).2 = frozenOrbit (canon w₂).1 (canon w₂).2 := by
        rw [← hs1.2.2.2, ← hs2.2.2.2, hL_eq]
      -- Same `frozenOrbit` ⇒ same `cycleMin`!
      have hmin_eq : (canon w₁).1 = (canon w₂).1 := by
        have hcmin_idemp : ∀ w ∈ W, (canon w).1 = cycleMin (canon w).1 (canon w).2 := by
          intro w hw
          have hsp := Classical.choose_spec (hnt_cyc w hw)
          set L_w := Classical.choose (hnt_cyc w hw)
          have hcw : canon w = (cycleMin (xOf w) L_w, L_w) := by simp [canon, hw, L_w]
          rw [hcw]
          have horb_w : frozenOrbit (cycleMin (xOf w) L_w) L_w = frozenOrbit (xOf w) L_w := by
            have hne_o : (frozenOrbit (xOf w) L_w).Nonempty :=
              ⟨xOf w, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hsp.1.1.1, rfl⟩⟩
            have hm_mem : cycleMin (xOf w) L_w ∈ frozenOrbit (xOf w) L_w := by
              unfold cycleMin; simp only [hne_o, ↓reduceDIte]; exact Finset.min'_mem _ hne_o
            rcases Finset.mem_image.mp hm_mem with ⟨k, _, hk⟩
            rw [← hk]; exact (cycle_shift_preserves_primitive hsp.1 k).2.2.2
          have hne_o : (frozenOrbit (xOf w) L_w).Nonempty :=
            ⟨xOf w, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hsp.1.1.1, rfl⟩⟩
          have hcm_eq : ∀ a b : ℕ, frozenOrbit a L_w = frozenOrbit b L_w →
              (frozenOrbit b L_w).Nonempty → cycleMin a L_w = cycleMin b L_w := by
            intro a b hab hneb
            unfold cycleMin; simp only [hab, hneb, ↓reduceDIte]
          exact (hcm_eq (cycleMin (xOf w) L_w) (xOf w) horb_w hne_o).symm
        have hne2 : (frozenOrbit (canon w₂).1 (canon w₂).2).Nonempty :=
          ⟨(canon w₂).1, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr h2.1.1, rfl⟩⟩
        rw [hcmin_idemp w₁ hw₁, hcmin_idemp w₂ hw₂]
        unfold cycleMin
        simp only [horb_eq, hne2, ↓reduceDIte]
      exact hne (Prod.ext hmin_eq hL_eq)
    -- Fiber bound: for each `c ∈ C`, `(W.filter (fun w => canon w = c)).card ≤ oddCount c.2 c.1`!
    have hW_le : W.card ≤ ∑ c ∈ C, oddCount c.2 c.1 := by
      rw [Finset.card_eq_sum_card_fiberwise (fun w hw => Finset.mem_image_of_mem canon hw)]
      refine Finset.sum_le_sum fun c hc => ?_
      rcases Finset.mem_image.mp hc with ⟨w₀, hw₀, rfl⟩
      have hsc := primitive_cycle_shortcut_spec (hcanon_spec w₀ hw₀).1
      rw [← hsc.2.2.2.2.2.2.2.2.2.2.1]
      refine Finset.card_le_card_of_injOn xOf ?_ ?_
      · intro w hw
        simp only [Finset.mem_coe, Finset.mem_filter] at hw
        have hsp := (hcanon_spec w hw.1).2.1
        rw [hw.2] at hsp
        exact Finset.mem_coe.mpr hsp
      · intro w₁ hw₁ w₂ hw₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
        have hz₁ := Finset.mem_filter.mp (Finset.mem_filter.mp hw₁.1).1
        have hz₂ := Finset.mem_filter.mp (Finset.mem_filter.mp hw₂.1).1
        have hb₁ : w₁ ∈ BinWord S K := (Finset.mem_filter.mp hz₁.1).1
        have hb₂ : w₂ ∈ BinWord S K := (Finset.mem_filter.mp hz₂.1).1
        have hoff_eq : binOffset S K w₁ = binOffset S K w₂ := by
          rw [← Nat.mul_div_cancel' hz₁.2, ← Nat.mul_div_cancel' hz₂.2]
          exact congrArg (D * ·) heq
        exact binOffset_injective_on_binWord S K hb₁ hb₂ hoff_eq
    -- Combine with `global_primitive_cycle_gap_sum_lt_three_fifths hC_dist`!
    have hG := (global_primitive_cycle_gap_sum_lt_three_fifths hC_dist).2.1
    have hsum_eq : ∑ c ∈ C, ((evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3) =
        (Λ / (K : ℝ)) * ∑ c ∈ C, (oddCount c.2 c.1 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rcases Finset.mem_image.mp hc with ⟨w, hw, rfl⟩
      rw [(hcanon_spec w hw).2.2]; ring
    rw [hsum_eq] at hG
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hW_R : (W.card : ℝ) ≤ ∑ c ∈ C, (oddCount c.2 c.1 : ℝ) := by exact_mod_cast hW_le
    have hsum_lt : ∑ c ∈ C, (oddCount c.2 c.1 : ℝ) < (3 / 5 : ℝ) * (K : ℝ) / Λ := by
      rw [lt_div_iff₀ hΛ_pos]
      have hmul := (mul_lt_mul_iff_of_pos_left hKpos).mpr hG
      have hL : (K : ℝ) * ((Λ / (K : ℝ)) * ∑ c ∈ C, (oddCount c.2 c.1 : ℝ)) =
          (∑ c ∈ C, (oddCount c.2 c.1 : ℝ)) * Λ := by field_simp [hKpos.ne']
      linarith
    exact lt_of_le_of_lt hW_R hsum_lt
  refine ⟨fun hK hKS h32 => ⟨hmain hK hKS h32, zeroResidue_nontrivial_eq_of_ne_two_mul hK hKS h32⟩, ?_, ?_⟩
  · intro S K hK hKS h32
    have h1 := hmain (by omega) hKS h32
    have hlogpos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
      have h32R : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast h32
      have hlog := Real.log_lt_log (by positivity) h32R
      rw [Real.log_pow, Real.log_pow] at hlog; linarith
    have hgap := two_log_power_bound_nine_of_two_le S K hK
    rw [abs_of_pos hlogpos] at hgap
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have h2 : (3 / 5 : ℝ) * (K : ℝ) / ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) ≤
        (3 / 5 : ℝ) * (K : ℝ) ^ 10 := by
      rw [div_le_iff₀ hlogpos]
      have hmul := mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ (3 / 5 : ℝ) * (K : ℝ) ^ 10)
      have hR : (3 / 5 : ℝ) * (K : ℝ) ^ 10 * (1 / (K : ℝ) ^ 9) = (3 / 5 : ℝ) * (K : ℝ) := by
        field_simp [hKpos.ne']
      linarith
    exact lt_of_lt_of_le h1 h2
  · intro S K hK hKS h105 h32
    have h1 := hmain hK hKS h32
    have hlogpos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
      have h32R : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast h32
      have hlog := Real.log_lt_log (by positivity) h32R
      rw [Real.log_pow, Real.log_pow] at hlog; linarith
    have hgap := two_log_window_sharp_nat S K (by omega) h105
    rw [abs_of_pos hlogpos] at hgap
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have h2 : (3 / 5 : ℝ) * (K : ℝ) / ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) ≤
        (246 / 5 : ℝ) * (K : ℝ) ^ 2 := by
      rw [div_le_iff₀ hlogpos]
      have hmul := mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ (246 / 5 : ℝ) * (K : ℝ) ^ 2)
      have hR : (246 / 5 : ℝ) * (K : ℝ) ^ 2 * (1 / (82 * (K : ℝ))) = (3 / 5 : ℝ) * (K : ℝ) := by
        field_simp [hKpos.ne']; ring
      linarith
    exact lt_of_lt_of_le h1 h2

/-- Helper: if `s : Finset ℕ` has pairwise-separated values `f : ℕ → ℝ` (`∀ x ≠ y ∈ s, δ ≤ |f x - f y|`)
and `∀ x ∈ s, δ₀ ≤ f x`, then `∑ x ∈ s, f x ≥ s.card * δ₀ + (s.card * (s.card - 1) / 2) * δ`. -/
private lemma sum_ge_of_pairwise_sep (s : Finset ℕ) (f : ℕ → ℝ) (δ₀ δ : ℝ)
    (hδ₀ : ∀ x ∈ s, δ₀ ≤ f x)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |f x - f y|) :
    (s.card : ℝ) * δ₀ + ((s.card : ℝ) * ((s.card : ℝ) - 1) / 2) * δ ≤ ∑ x ∈ s, f x := by
  induction s using Finset.strongInduction generalizing δ₀ with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨xm, hxm_mem, hxm_min⟩ := Finset.exists_min_image s f hne
      set s' := s.erase xm
      have hsub : s' ⊂ s := Finset.erase_ssubset hxm_mem
      have hcard_s : (s.card : ℝ) = (s'.card : ℝ) + 1 := by
        have h1 : s'.card + 1 = s.card := Finset.card_erase_add_one hxm_mem
        exact_mod_cast h1.symm
      have hδ' : ∀ x ∈ s', δ₀ + δ ≤ f x := by
        intro x hx
        have hxs : x ∈ s := Finset.mem_of_mem_erase hx
        have hxne : x ≠ xm := (Finset.mem_erase.mp hx).1
        have hle : f xm ≤ f x := hxm_min x hxs
        have hs := hsep x hxs xm hxm_mem hxne
        rw [abs_of_nonneg (by linarith)] at hs
        linarith [hδ₀ xm hxm_mem]
      have hsep' : ∀ x ∈ s', ∀ y ∈ s', x ≠ y → δ ≤ |f x - f y| :=
        fun x hx y hy hne => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hne
      have hih := ih s' hsub (δ₀ + δ) hδ' hsep'
      have hsum_split : ∑ x ∈ s, f x = f xm + ∑ x ∈ s', f x :=
        (Finset.add_sum_erase s f hxm_mem).symm
      have hxm_ge : δ₀ ≤ f xm := hδ₀ xm hxm_mem
      have halg : ((s'.card : ℝ) + 1) * δ₀ + ((s'.card : ℝ) + 1) * (((s'.card : ℝ) + 1) - 1) / 2 * δ =
          δ₀ + ((s'.card : ℝ) * (δ₀ + δ) + (s'.card : ℝ) * ((s'.card : ℝ) - 1) / 2 * δ) := by ring
      rw [hsum_split, hcard_s, halg]
      linarith

private lemma two_log_sep_all_L {L : ℕ} (hL : 2 ≤ L) {S₁ K₁ S₂ K₂ : ℕ}
    (hne : K₁ ≠ K₂) (hdiff : (K₁ : ℤ) - (K₂ : ℤ) ≤ L ∧ (K₂ : ℤ) - (K₁ : ℤ) ≤ L) :
    1 / (L : ℝ) ^ 9 ≤
      |((S₁ : ℝ) * Real.log 2 - (K₁ : ℝ) * Real.log 3) -
       ((S₂ : ℝ) * Real.log 2 - (K₂ : ℝ) * Real.log 3)| := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  wlog hlt : K₂ < K₁ generalizing S₁ K₁ S₂ K₂
  · have hgt : K₁ < K₂ := by omega
    have h := this (S₁ := S₂) (K₁ := K₂) (S₂ := S₁) (K₂ := K₁) hne.symm ⟨hdiff.2, hdiff.1⟩ hgt
    rwa [abs_sub_comm] at h
  set dK : ℕ := K₁ - K₂
  have hdK_pos : 1 ≤ dK := by omega
  have hdK_le : dK ≤ L := by omega
  set dS : ℤ := (S₁ : ℤ) - (S₂ : ℤ)
  have hrew : ((S₁ : ℝ) * Real.log 2 - (K₁ : ℝ) * Real.log 3) -
      ((S₂ : ℝ) * Real.log 2 - (K₂ : ℝ) * Real.log 3) =
      (dS : ℝ) * Real.log 2 - (dK : ℝ) * Real.log 3 := by
    dsimp only [dS, dK]; rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; ring
  rw [hrew]
  by_cases hdS_neg : dS < 0
  · -- `dS ≤ -1`, `dK ≥ 1`: `dS log 2 - dK log 3 ≤ -(log 2 + log 3) < -1`
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3 : (1 : ℝ) < Real.log 3 := by
      have h := Real.log_two_gt_d9
      have h27 : (2 : ℝ) ^ 3 < (3 : ℝ) ^ 2 := by norm_num
      have hl := Real.log_lt_log (by positivity) h27
      rw [Real.log_pow, Real.log_pow] at hl
      norm_num at hl
      linarith
    have hdS_R : (dS : ℝ) ≤ -1 := by exact_mod_cast (show dS ≤ -1 by omega)
    have hdK_R : (1 : ℝ) ≤ (dK : ℝ) := by exact_mod_cast hdK_pos
    have hneg : (dS : ℝ) * Real.log 2 - (dK : ℝ) * Real.log 3 ≤ -1 := by nlinarith
    have habs : 1 ≤ |(dS : ℝ) * Real.log 2 - (dK : ℝ) * Real.log 3| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    have h1 : 1 / (L : ℝ) ^ 9 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ L by omega))
    linarith
  · set dSn : ℕ := dS.toNat
    have hdS_eq : (dS : ℝ) = (dSn : ℝ) := by
      have : (dSn : ℤ) = dS := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this.symm
    rw [hdS_eq]
    rcases eq_or_lt_of_le hdK_pos with hd1 | hd2
    · rw [← hd1]
      have hopt := two_log_power_bound_nine dSn 1 (by decide)
      have hL9 : (2 : ℝ) ^ 9 ≤ (L : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hL) 9
      have hlog43 : (1 : ℝ) / 512 ≤ Real.log (4 / 3) := by
        have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
        have h2 : Real.log (4 / 3) = -Real.log (3 / 4) := by
          rw [← Real.log_inv]; norm_num
        linarith
      have hle : 1 / (L : ℝ) ^ 9 ≤ Real.log (4 / 3) / (1 : ℝ) ^ 9 := by
        simp only [one_pow, div_one]
        calc 1 / (L : ℝ) ^ 9 ≤ 1 / (2 : ℝ) ^ 9 := one_div_le_one_div_of_le (by norm_num) hL9
          _ = 1 / 512 := by norm_num
          _ ≤ Real.log (4 / 3) := hlog43
      exact hle.trans (by simpa using hopt)
    · have h2log := two_log_power_bound_nine_of_two_le dSn dK (by omega)
      have hpow : (dK : ℝ) ^ 9 ≤ (L : ℝ) ^ 9 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdK_le) 9
      exact (one_div_le_one_div_of_le (by positivity) hpow).trans h2log

/-- **Pillar 2G — Corollary 2B (`global_primitive_odd_periods_sparse`):**
For ANY finite collection `C` of distinct nontrivial primitive positive cycles of frozen
`Collatz.iter` and ANY cutoff `N ≥ 1`, letting `K_set(N)` be the set of distinct odd periods
`K_c ≤ N` occurring in `C`:
1. For `N ≤ 10^{105}`:
   `(K_set.card : ℝ) ^ 2 < (492 / 5 : ℝ) * N` and `(K_set.card : ℝ) < √(98.4 * N)`.
2. Unconditionally for ALL `N ≥ 1`:
   `(K_set.card : ℝ) ^ 10 < (4 : ℝ) ^ 10 * N ^ 9` and `(K_set.card : ℝ) < 4 * N ^ (9 / 10)`. -/
theorem global_primitive_odd_periods_sparse {C : Finset (ℕ × ℕ)}
    (hC : IsDistinctPrimitiveCycleSet C) {N : ℕ} (hN : 1 ≤ N) :
    let K_set := (C.filter (fun c => oddCount c.2 c.1 ≤ N)).image (fun c => oddCount c.2 c.1)
    (N ≤ 10 ^ 105 →
      (K_set.card : ℝ) ^ 2 < (492 / 5 : ℝ) * (N : ℝ) ∧
      (K_set.card : ℝ) < Real.sqrt ((492 / 5 : ℝ) * (N : ℝ))) ∧
    ((K_set.card : ℝ) ^ 10 < (4 : ℝ) ^ 10 * (N : ℝ) ^ 9 ∧
     (K_set.card : ℝ) < 4 * (N : ℝ) ^ (9 / 10 : ℝ)) := by
  dsimp only
  set C_N := C.filter (fun c => oddCount c.2 c.1 ≤ N)
  set K_set := C_N.image (fun c => oddCount c.2 c.1)
  have hCN_dist : IsDistinctPrimitiveCycleSet C_N :=
    ⟨fun c hc => hC.1 c (Finset.mem_filter.mp hc).1,
     fun c₁ hc₁ c₂ hc₂ hne => hC.2 c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1 hne⟩
  -- For each `K ∈ K_set`, pick one witness cycle `c(K) ∈ C_N` with `oddCount = K`, and define
  -- `S_of K := evenCount c(K).2 c(K).1`, `Λ_of K := S_of K * log 2 - K * log 3`.
  let pickC : ℕ → ℕ × ℕ := fun K =>
    if h : ∃ c ∈ C_N, oddCount c.2 c.1 = K then Classical.choose h else (0, 0)
  have hpick_spec : ∀ K ∈ K_set, pickC K ∈ C_N ∧ oddCount (pickC K).2 (pickC K).1 = K := by
    intro K hK
    have hex : ∃ c ∈ C_N, oddCount c.2 c.1 = K := Finset.mem_image.mp hK
    have hsp := Classical.choose_spec hex
    simp only [pickC, hex, ↓reduceDIte]
    exact hsp
  let S_of : ℕ → ℕ := fun K => evenCount (pickC K).2 (pickC K).1
  let Λ_of : ℕ → ℝ := fun K => (S_of K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3
  -- The sum of `Λ_of K` over `K ∈ K_set` is `< 3 / 5`!
  have hsum_Λ_lt : ∑ K ∈ K_set, Λ_of K < 3 / 5 := by
    set C_sub := K_set.image pickC
    have hsub_CN : C_sub ⊆ C_N := by
      intro c hc; rcases Finset.mem_image.mp hc with ⟨K, hK, rfl⟩; exact (hpick_spec K hK).1
    have hCsub_dist : IsDistinctPrimitiveCycleSet C_sub :=
      ⟨fun c hc => hCN_dist.1 c (hsub_CN hc),
       fun c₁ hc₁ c₂ hc₂ hne => hCN_dist.2 c₁ (hsub_CN hc₁) c₂ (hsub_CN hc₂) hne⟩
    have hG := (global_primitive_cycle_gap_sum_lt_three_fifths hCsub_dist).2.1
    have hinj_pick : Set.InjOn pickC ↑K_set := by
      intro K₁ hK₁ K₂ hK₂ heq
      have h1 := (hpick_spec K₁ hK₁).2
      have h2 := (hpick_spec K₂ hK₂).2
      rw [heq] at h1; exact h1.symm.trans h2
    have hsum_eq : ∑ K ∈ K_set, Λ_of K =
        ∑ c ∈ C_sub, ((evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3) := by
      rw [Finset.sum_image hinj_pick]
      refine Finset.sum_congr rfl fun K hK => ?_
      dsimp only [Λ_of, S_of]
      rw [(hpick_spec K hK).2]
    rw [hsum_eq]; exact hG
  have hK_bounds : ∀ K ∈ K_set, 1 ≤ K ∧ K ≤ N ∧ 0 < Λ_of K := by
    intro K hK
    have hp := hpick_spec K hK
    have hprim := hCN_dist.1 (pickC K) hp.1
    have hce := every_nontrivial_primitive_cycle_S_eq_ceil hprim
    have hleN := (Finset.mem_filter.mp hp.1).2
    have hK1 := (primitive_cycle_shortcut_spec hprim).1
    rw [hp.2] at hK1 hleN hce
    exact ⟨hK1, hleN, hce.1⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  constructor
  · -- Part 1: `N ≤ 10^105` ⇒ `r^2 < (492 / 5) * N`
    intro hN105
    have hδ₀ : ∀ K ∈ K_set, 1 / (82 * (N : ℝ)) ≤ Λ_of K := by
      intro K hK
      obtain ⟨hK1, hKN, hΛpos⟩ := hK_bounds K hK
      have h2log := two_log_window_sharp_nat (S_of K) K (by omega) (hKN.trans hN105)
      rw [abs_of_pos hΛpos] at h2log
      have hmono : 1 / (82 * (N : ℝ)) ≤ 1 / (82 * (K : ℝ)) :=
        one_div_le_one_div_of_le (by exact_mod_cast (show 0 < 82 * K by omega))
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hKN) (by norm_num))
      exact hmono.trans h2log
    have hsep : ∀ K₁ ∈ K_set, ∀ K₂ ∈ K_set, K₁ ≠ K₂ → 1 / (82 * (N : ℝ)) ≤ |Λ_of K₁ - Λ_of K₂| := by
      intro K₁ hK₁ K₂ hK₂ hne
      wlog hlt : K₂ < K₁ generalizing K₁ K₂
      · rw [abs_sub_comm]; exact this K₂ hK₂ K₁ hK₁ hne.symm (by omega)
      obtain ⟨h1a, h1b, _⟩ := hK_bounds K₁ hK₁
      obtain ⟨h2a, h2b, _⟩ := hK_bounds K₂ hK₂
      set dK : ℤ := (K₁ : ℤ) - (K₂ : ℤ)
      set dS : ℤ := (S_of K₁ : ℤ) - (S_of K₂ : ℤ)
      have hdK1 : 1 ≤ dK := by dsimp only [dK]; omega
      have hdKN : dK ≤ (N : ℤ) := by dsimp only [dK]; omega
      have h2log := two_log_window_sharp dS dK hdK1 (hdKN.trans (by exact_mod_cast hN105))
      have hrew : Λ_of K₁ - Λ_of K₂ = (dS : ℝ) * Real.log 2 - (dK : ℝ) * Real.log 3 := by
        dsimp only [Λ_of, dS, dK]; push_cast; ring
      rw [hrew]
      have hmono : 1 / (82 * (N : ℝ)) ≤ 1 / (82 * (dK : ℝ)) :=
        one_div_le_one_div_of_le (by exact_mod_cast (show (0 : ℤ) < 82 * dK by omega))
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hdKN) (by norm_num))
      exact hmono.trans h2log
    have hsum_ge := sum_ge_of_pairwise_sep K_set Λ_of (1 / (82 * (N : ℝ))) (1 / (82 * (N : ℝ))) hδ₀ hsep
    set r : ℝ := (K_set.card : ℝ)
    have hquad : (r * (r + 1) / 2) * (1 / (82 * (N : ℝ))) < 3 / 5 := by
      have hrew : r * (1 / (82 * (N : ℝ))) + r * (r - 1) / 2 * (1 / (82 * (N : ℝ))) =
          (r * (r + 1) / 2) * (1 / (82 * (N : ℝ))) := by ring
      linarith
    have hsq : r ^ 2 < (492 / 5 : ℝ) * (N : ℝ) := by
      have h1 : r * (r + 1) < (492 / 5 : ℝ) * (N : ℝ) := by
        have hmul := (mul_lt_mul_iff_of_pos_right (by positivity : (0 : ℝ) < 164 * (N : ℝ))).mpr hquad
        have hL : (r * (r + 1) / 2) * (1 / (82 * (N : ℝ))) * (164 * (N : ℝ)) = r * (r + 1) := by
          field_simp [hNpos.ne']; ring
        have hR : (3 / 5 : ℝ) * (164 * (N : ℝ)) = (492 / 5 : ℝ) * (N : ℝ) := by ring
        linarith
      have hr_nn : 0 ≤ r := Nat.cast_nonneg _
      nlinarith
    refine ⟨hsq, ?_⟩
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    change r < Real.sqrt ((492 / 5 : ℝ) * (N : ℝ))
    rw [← Real.sqrt_sq hr_nn]
    exact Real.sqrt_lt_sqrt (sq_nonneg r) hsq
  · -- Part 2: Unconditional all-`N` sparsity `r^10 < 4^10 * N^9` and `r < 4 * N^(9/10)`!
    set r_nat := K_set.card
    have hr_le_N : r_nat ≤ N := by
      have hsub : K_set ⊆ Finset.Icc 1 N := fun K hK =>
        Finset.mem_Icc.mpr ⟨(hK_bounds K hK).1, (hK_bounds K hK).2.1⟩
      calc r_nat ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
        _ = N := by rw [Nat.card_Icc]; omega
    have hpow10 : ((r_nat : ℝ)) ^ 10 < (4 : ℝ) ^ 10 * (N : ℝ) ^ 9 := by
      by_cases hr4 : r_nat < 4
      · have hr3 : (r_nat : ℝ) ≤ 3 := by exact_mod_cast (show r_nat ≤ 3 by omega)
        have h1 : (r_nat : ℝ) ^ 10 ≤ (3 : ℝ) ^ 10 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr3 10
        have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 9 := one_le_pow₀ (by exact_mod_cast hN)
        nlinarith
      · set M := r_nat / 2
        have hM2 : 2 ≤ M := by dsimp only [M]; omega
        have h2M : 2 * M ≤ r_nat := by dsimp only [M]; omega
        have h5M : 2 * r_nat ≤ 5 * M := by dsimp only [M]; omega
        set L := N / M + 1
        have hL2 : 2 ≤ L := by
          have hNM : 2 ≤ N / M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          dsimp only [L]; omega
        -- Partition `K_set` into `M` blocks `B_b = K_set.filter (fun K => K / L = b)` for `b ∈ range M`
        have hcover : ∀ K ∈ K_set, K / L ∈ Finset.range M := by
          intro K hK
          rw [Finset.mem_range]
          have hKN := (hK_bounds K hK).2.1
          have hN_lt_ML : N < M * L := by
            dsimp only [L]
            have hlt := Nat.lt_div_mul_add (a := N) (b := M) (by omega)
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm M (N / M)]; omega
          exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (lt_of_le_of_lt hKN hN_lt_ML)
        -- Inside each block `b`, pairwise `|ΔK| < L`, so `∑_{K ∈ B_b} Λ_of K ≥ r_b (r_b - 1) / (2 L^9)`!
        have hblock_sum : ∀ b ∈ Finset.range M,
            let Bb := K_set.filter (fun K => K / L = b)
            ((Bb.card : ℝ) * ((Bb.card : ℝ) - 1) / 2) * (1 / (L : ℝ) ^ 9) ≤ ∑ K ∈ Bb, Λ_of K := by
          intro b _
          set Bb := K_set.filter (fun K => K / L = b)
          have h0 := sum_ge_of_pairwise_sep Bb Λ_of 0 (1 / (L : ℝ) ^ 9)
            (fun K hK => (hK_bounds K (Finset.mem_filter.mp hK).1).2.2.le)
            (fun K₁ hK₁ K₂ hK₂ hne => by
              have hq1 : K₁ / L = b := (Finset.mem_filter.mp hK₁).2
              have hq2 : K₂ / L = b := (Finset.mem_filter.mp hK₂).2
              have h1 := Nat.div_add_mod K₁ L
              have h2 := Nat.div_add_mod K₂ L
              rw [hq1] at h1; rw [hq2] at h2
              have hm1 := Nat.mod_lt K₁ (by omega : 0 < L)
              have hm2 := Nat.mod_lt K₂ (by omega : 0 < L)
              exact two_log_sep_all_L hL2 hne ⟨by omega, by omega⟩)
          simpa only [mul_zero, zero_add] using h0
        -- Sum over `b ∈ Finset.range M`
        have htot_ge : ∑ b ∈ Finset.range M,
            (((K_set.filter (fun K => K / L = b)).card : ℝ) *
              (((K_set.filter (fun K => K / L = b)).card : ℝ) - 1) / 2) * (1 / (L : ℝ) ^ 9) ≤
            ∑ K ∈ K_set, Λ_of K := by
          calc _ ≤ ∑ b ∈ Finset.range M, ∑ K ∈ K_set.filter (fun K => K / L = b), Λ_of K :=
                Finset.sum_le_sum hblock_sum
            _ = ∑ K ∈ K_set, Λ_of K := (Finset.sum_fiberwise_of_maps_to hcover Λ_of)
        -- Sum of `r_b` is `r_nat`, and Cauchy-Schwarz gives `M * ∑ r_b^2 ≥ r_nat^2`!
        have hsum_rb : ∑ b ∈ Finset.range M, ((K_set.filter (fun K => K / L = b)).card : ℝ) = (r_nat : ℝ) := by
          have hnat : ∑ b ∈ Finset.range M, (K_set.filter (fun K => K / L = b)).card = r_nat :=
            (Finset.card_eq_sum_card_fiberwise hcover).symm
          exact_mod_cast hnat
        have hcs : (r_nat : ℝ) ^ 2 ≤ (M : ℝ) * ∑ b ∈ Finset.range M,
            ((K_set.filter (fun K => K / L = b)).card : ℝ) ^ 2 := by
          let f : ℕ → ℝ := fun b => ((K_set.filter (fun K => K / L = b)).card : ℝ)
          have hnn : (0 : ℝ) ≤ ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, (f a - f b) ^ 2 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hexp : ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, (f a - f b) ^ 2 =
              2 * ((M : ℝ) * ∑ a ∈ Finset.range M, f a ^ 2 - (∑ a ∈ Finset.range M, f a) ^ 2) := by
            have h1 : ∀ a, ∑ b ∈ Finset.range M, (f a - f b) ^ 2 =
                (M : ℝ) * f a ^ 2 - 2 * f a * (∑ b ∈ Finset.range M, f b) +
                ∑ b ∈ Finset.range M, f b ^ 2 := by
              intro a
              have hsq' : ∀ b, (f a - f b) ^ 2 = f a ^ 2 - (2 * f a) * f b + f b ^ 2 := fun b => by ring
              simp_rw [hsq', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
            have h2 : ∑ a ∈ Finset.range M, ((M : ℝ) * f a ^ 2 - 2 * f a * (∑ b ∈ Finset.range M, f b) +
                ∑ b ∈ Finset.range M, f b ^ 2) =
                (M : ℝ) * (∑ a ∈ Finset.range M, f a ^ 2) -
                2 * (∑ a ∈ Finset.range M, f a) * (∑ b ∈ Finset.range M, f b) +
                (M : ℝ) * (∑ b ∈ Finset.range M, f b ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                  ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              congr 1; congr 1
              rw [← Finset.mul_sum]
            simp_rw [h1]
            rw [h2]; ring
          change (r_nat : ℝ) ^ 2 ≤ (M : ℝ) * ∑ a ∈ Finset.range M, f a ^ 2
          have hfsum : ∑ a ∈ Finset.range M, f a = (r_nat : ℝ) := hsum_rb
          rw [hfsum] at hexp
          linarith
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
        have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
        have hsum_sq_sub : (r_nat : ℝ) ≤ ∑ b ∈ Finset.range M,
            ((K_set.filter (fun K => K / L = b)).card : ℝ) *
              (((K_set.filter (fun K => K / L = b)).card : ℝ) - 1) := by
          have hrew : ∑ b ∈ Finset.range M,
              ((K_set.filter (fun K => K / L = b)).card : ℝ) *
                (((K_set.filter (fun K => K / L = b)).card : ℝ) - 1) =
              (∑ b ∈ Finset.range M, ((K_set.filter (fun K => K / L = b)).card : ℝ) ^ 2) - (r_nat : ℝ) := by
            rw [← hsum_rb, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [hrew]
          have h2Mr : (2 : ℝ) * (M : ℝ) ≤ (r_nat : ℝ) := by exact_mod_cast h2M
          have hdiv : (2 : ℝ) * (r_nat : ℝ) ≤
              ∑ b ∈ Finset.range M, ((K_set.filter (fun K => K / L = b)).card : ℝ) ^ 2 := by
            have hmul : (M : ℝ) * (2 * (r_nat : ℝ)) ≤
                (M : ℝ) * ∑ b ∈ Finset.range M, ((K_set.filter (fun K => K / L = b)).card : ℝ) ^ 2 := by
              nlinarith
            exact le_of_mul_le_mul_left hmul hMpos
          linarith
        have hr_lt_L9 : (r_nat : ℝ) < (6 / 5 : ℝ) * (L : ℝ) ^ 9 := by
          have hfac : (∑ b ∈ Finset.range M,
              ((K_set.filter (fun K => K / L = b)).card : ℝ) *
                (((K_set.filter (fun K => K / L = b)).card : ℝ) - 1)) / 2 * (1 / (L : ℝ) ^ 9) < 3 / 5 := by
            have hrew : (∑ b ∈ Finset.range M,
                ((K_set.filter (fun K => K / L = b)).card : ℝ) *
                  (((K_set.filter (fun K => K / L = b)).card : ℝ) - 1)) / 2 * (1 / (L : ℝ) ^ 9) =
                ∑ b ∈ Finset.range M,
                  (((K_set.filter (fun K => K / L = b)).card : ℝ) *
                    (((K_set.filter (fun K => K / L = b)).card : ℝ) - 1) / 2) * (1 / (L : ℝ) ^ 9) := by
              rw [Finset.sum_div, Finset.sum_mul]
            rw [hrew]; exact lt_of_le_of_lt htot_ge hsum_Λ_lt
          have h1 : (r_nat : ℝ) / 2 * (1 / (L : ℝ) ^ 9) < 3 / 5 := by
            have hle := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum_sq_sub (by norm_num : (0 : ℝ) ≤ 2))
              (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 9)
            linarith
          have hmul := (mul_lt_mul_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * (L : ℝ) ^ 9)).mpr h1
          have hL_simp : (r_nat : ℝ) / 2 * (1 / (L : ℝ) ^ 9) * (2 * (L : ℝ) ^ 9) = (r_nat : ℝ) := by
            field_simp [hLpos.ne']
          linarith
        -- Upper bound `L ≤ (15 / 4) * N / r_nat`:
        have hL_le : (L : ℝ) ≤ (15 / 4 : ℝ) * (N : ℝ) / (r_nat : ℝ) := by
          have hrpos : (0 : ℝ) < (r_nat : ℝ) := by exact_mod_cast (show 0 < r_nat by omega)
          rw [le_div_iff₀ hrpos]
          have hNM2 : 2 ≤ N / M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have hL_div : 2 * L ≤ 3 * (N / M) := by dsimp only [L]; omega
          have hL_divR : (2 : ℝ) * (L : ℝ) ≤ 3 * ((N / M : ℕ) : ℝ) := by exact_mod_cast hL_div
          have hNM_R : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := Nat.cast_div_le
          have h5MR : (2 : ℝ) * (r_nat : ℝ) ≤ 5 * (M : ℝ) := by exact_mod_cast h5M
          have h1 : (L : ℝ) * (M : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_right (show (L : ℝ) ≤ (3 / 2 : ℝ) * ((N : ℝ) / (M : ℝ)) by linarith) hMpos.le
            have hR : (3 / 2 : ℝ) * ((N : ℝ) / (M : ℝ)) * (M : ℝ) = (3 / 2 : ℝ) * (N : ℝ) := by
              field_simp [hMpos.ne']
            linarith
          nlinarith
        have hL9_le : (L : ℝ) ^ 9 ≤ ((15 / 4 : ℝ) * (N : ℝ) / (r_nat : ℝ)) ^ 9 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hL_le 9
        have hrpos : (0 : ℝ) < (r_nat : ℝ) := by exact_mod_cast (show 0 < r_nat by omega)
        have h10_1 : (r_nat : ℝ) ^ 10 < (6 / 5 : ℝ) * (15 / 4 : ℝ) ^ 9 * (N : ℝ) ^ 9 := by
          have h1 : (r_nat : ℝ) < (6 / 5 : ℝ) * (((15 / 4 : ℝ) * (N : ℝ)) ^ 9 / (r_nat : ℝ) ^ 9) := by
            rw [div_pow] at hL9_le; linarith
          have hmul := (mul_lt_mul_iff_of_pos_right (by positivity : (0 : ℝ) < (r_nat : ℝ) ^ 9)).mpr h1
          have hL_eq : (r_nat : ℝ) * (r_nat : ℝ) ^ 9 = (r_nat : ℝ) ^ 10 := by ring
          have hR_eq : (6 / 5 : ℝ) * (((15 / 4 : ℝ) * (N : ℝ)) ^ 9 / (r_nat : ℝ) ^ 9) * (r_nat : ℝ) ^ 9 =
              (6 / 5 : ℝ) * (15 / 4 : ℝ) ^ 9 * (N : ℝ) ^ 9 := by
            rw [mul_pow]; field_simp [hrpos.ne']
          linarith
        have hconst : (6 / 5 : ℝ) * (15 / 4 : ℝ) ^ 9 ≤ (4 : ℝ) ^ 10 := by norm_num
        have hN9pos : (0 : ℝ) < (N : ℝ) ^ 9 := by positivity
        nlinarith
    refine ⟨hpow10, ?_⟩
    have hRHS_pow : (4 * (N : ℝ) ^ (9 / 10 : ℝ)) ^ 10 = (4 : ℝ) ^ 10 * (N : ℝ) ^ 9 := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (9 / 10 : ℝ)) 10, ← Real.rpow_mul hNpos.le]
      norm_num
    rw [← hRHS_pow] at hpow10
    by_contra hge
    push Not at hge
    have hpow_ge : (4 * (N : ℝ) ^ (9 / 10 : ℝ)) ^ 10 ≤ (r_nat : ℝ) ^ 10 :=
      pow_le_pow_left₀ (by positivity) hge 10
    linarith

/-! ### 2.6 Honest Wall (`3n - 1` & `5n + 1` Controls, Single-Quotient Room) & Master Theorem -/

/-- Shortcut `5n + 1` map `T_5(x) = if x % 2 = 0 then x / 2 else (5 * x + 1) / 2`. -/
def fiveNPlusOneShort (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (5 * x + 1) / 2

/-- **Honest Wall (`wave31a_honest_wall`):**
1. **Single-Quotient Obstruction:** Both Theorem A (`N_0 ≤ K * B`) and Theorem B (`∑ Λ_c < 3/5`)
   still leave room for a single exceptional cycle at a close signature `S = ⌈K log₂ 3⌉` with
   `0 < S log 2 - K log 3 < 3 / 5` (e.g., at `q_19, q_21, q_43` where `Λ < 10^{-10} ≪ 3/5`).
2. **`3n - 1` Control:** `3n - 1` admits positive nontrivial cycles (`5`-cycle with `K = 2, S = 3,
   D_- = 1` and `17`-cycle with `K = 7, S = 11, D_- = 139`), showing that counting/multiplicity
   bounds alone (without the `3n + 1` verified floor `F = 6,174,023,680`) cannot rule out cycles.
3. **`5n + 1` Control:** `T_5` admits the nontrivial positive `13`-cycle (`K = 3, S = 7, 5^3 < 2^7`)
   and `17`-cycle (`K = 3, S = 7, 5^3 < 2^7`), and the geometric contraction `3^5 < 2^8` powering
   Theorem B's tail FAILS for multiplier `5` (`3^5 < 2^8` vs `2^8 < 5^5` and `2^2 < 5`). -/
theorem wave31a_honest_wall :
    (binOffset 3 2 (valListToBin 3 [1, 2]) = (3 ^ 2 - 2 ^ 3) * 5 ∧
     binOffset 11 7 (valListToBin 11 [1, 1, 1, 2, 1, 1, 4]) = (3 ^ 7 - 2 ^ 11) * 17) ∧
    (fiveNPlusOneShort^[7] 13 = 13 ∧ fiveNPlusOneShort^[7] 17 = 17 ∧ 5 ^ 3 < 2 ^ 7) ∧
    (3 ^ 5 < 2 ^ 8 ∧ 2 ^ 8 < 5 ^ 5 ∧ 2 ^ 2 < 5) := by
  refine ⟨wave30a_honest_wall.2.2.1, ?_, by decide⟩
  refine ⟨by decide, by decide, by decide⟩

/-- **Wave 31A Master Theorem (`wave31a_master`):**
Packages Pillar 1 (`Theorem A` — Universal Modular Multiplicity & `0.000000` Cycle Entropy Rate),
Pillar 2 (`Theorem B` — Global Simultaneous Reciprocal Mass `< 235/100`, Gap Sum `< 3/5 < log 2`,
Exact `S = ⌈K log₂ 3⌉` Forcing, Sharper `N_0^{nt} < 3 K / (5 Λ)` Bound, and Global Odd-Period
Sparsity `r(N) < √(98.4 N)` / `r(N) < 4 N^{9/10}`), and the Honest Wall (`3n - 1` & `5n + 1`). -/
theorem wave31a_master :
    -- Pillar 1: Universal Modular Multiplicity & Zero Cycle Entropy Rate
    (∀ {S K : ℕ}, 2 ≤ K → K < S → 3 ^ K < 2 ^ S →
      (ZeroResidueCompBin S K).card ≤ K ^ 2 * (K ^ 9 + 1) / 3 ∧
      (ZeroResidueValidCompBin S K).card ≤ K ^ 2 * (K ^ 9 + 1) / 3 ∧
      Real.log ((ZeroResidueCompBin S K).card : ℝ) / (K : ℝ) ≤
        11 * Real.log (K : ℝ) / (K : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ {K S : ℕ}, K₀ ≤ K → K < S → 3 ^ K < 2 ^ S →
      Real.log ((ZeroResidueCompBin S K).card : ℝ) / (K : ℝ) < ε) ∧
    -- Pillar 2: Global Simultaneous Gap Sum `< 3/5 < log 2` & Exact `S = ⌈K log₂ 3⌉`
    (∀ {C : Finset (ℕ × ℕ)}, IsDistinctPrimitiveCycleSet C →
      ∑ c ∈ C, ((evenCount c.2 c.1 : ℝ) * Real.log 2 - (oddCount c.2 c.1 : ℝ) * Real.log 3) < 3 / 5) ∧
    (∀ {n L : ℕ}, IsPrimitiveNontrivialFrozenCycle n L →
      2 ^ (evenCount L n - 1) < 3 ^ (oddCount L n) ∧
      3 ^ (oddCount L n) < 2 ^ (evenCount L n) ∧
      evenCount L n = Nat.ceil ((oddCount L n : ℝ) * (Real.log 3 / Real.log 2))) ∧
    -- Pillar 2 Corollaries: Sharper `N_0^{nt}` & Global Odd-Period Sparsity
    (∀ {S K : ℕ}, 2 ≤ K → K < S → 3 ^ K < 2 ^ S →
      ((NontrivialZeroResidueCompBin S K).card : ℝ) < (3 / 5 : ℝ) * (K : ℝ) ^ 10) ∧
    (∀ {C : Finset (ℕ × ℕ)}, IsDistinctPrimitiveCycleSet C → ∀ {N : ℕ}, 1 ≤ N →
      let K_set := (C.filter (fun c => oddCount c.2 c.1 ≤ N)).image (fun c => oddCount c.2 c.1)
      (N ≤ 10 ^ 105 → (K_set.card : ℝ) < Real.sqrt ((492 / 5 : ℝ) * (N : ℝ))) ∧
      (K_set.card : ℝ) < 4 * (N : ℝ) ^ (9 / 10 : ℝ)) ∧
    -- Honest Wall: `3n - 1` & `5n + 1` controls
    (fiveNPlusOneShort^[7] 13 = 13 ∧ fiveNPlusOneShort^[7] 17 = 17 ∧ 3 ^ 5 < 2 ^ 8 ∧ 2 ^ 8 < 5 ^ 5) := by
  refine ⟨fun hK hKS h32 => ⟨(polynomial_cycle_survivors_all_K.1 hK hKS h32).1,
            (polynomial_cycle_survivors_all_K.1 hK hKS h32).2.1,
            (zero_entropy_rate_cycle_survivors.1 hK hKS h32).2⟩,
          zero_entropy_rate_cycle_survivors.2.1,
          fun hC => (global_primitive_cycle_gap_sum_lt_three_fifths hC).2.1,
          fun h => let e := every_nontrivial_primitive_cycle_S_eq_ceil h; ⟨e.2.2.1, e.2.2.2.1, e.2.2.2.2⟩,
          fun hK hKS h32 => sharper_zero_fiber_cycle_count.2.1 hK hKS h32,
          fun {C} hC {N} hN => ⟨fun h => ((global_primitive_odd_periods_sparse hC hN).1 h).2,
            (global_primitive_odd_periods_sparse hC hN).2.2⟩,
          ⟨wave31a_honest_wall.2.1.1, wave31a_honest_wall.2.1.2.1,
           wave31a_honest_wall.2.2.1, wave31a_honest_wall.2.2.2.1⟩⟩

end Pillar2GlobalGapAndCorollaries

end Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass

#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.binOffset_sub_twoVal_first_diff
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.binOffset_injective_on_binWord
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.raney_nonpos_binOffset_le
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.universal_zero_residue_card_le
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.universal_arbitrary_residue_card_le
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.two_pow_le_diff_mul_one_add_of_gap
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.polynomial_cycle_survivors_all_K
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.zero_entropy_rate_cycle_survivors
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.wave31a_convergent_survivor_caps
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.primitive_cycle_shortcut_spec
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.periodic_union_properties
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.shortIter_affine_bound
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.mod_two_pow_eq_of_shortParVec_eq
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.periodic_count_step_bound
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.periodic_reciprocal_mass_fin_lt_231
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.periodic_reciprocal_mass_lt_235
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.global_primitive_cycle_gap_sum_lt_three_fifths
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.every_nontrivial_primitive_cycle_S_eq_ceil
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.sharper_zero_fiber_cycle_count
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.global_primitive_odd_periods_sparse
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.wave31a_honest_wall
#print axioms Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass.wave31a_master
