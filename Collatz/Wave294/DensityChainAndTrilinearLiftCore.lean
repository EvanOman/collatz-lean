import Collatz.Statement
import Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence
import Collatz.Wave288.HistoricSubExpBasinOneShortIntervalCollapseAndAP
import Collatz.Wave290.QuadraticRunsArithmeticBasinQuasipolyPrimeTaoAndSparse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave 294: Iterated Basin-Density Chain (`π_Collatz(X) ≥ X · exp(-C (ln ln X)²)`), & Sieve-Free Trilinear Lift Core (`B1–B4`) on Frozen `Collatz.iter`

This standalone zero-axiom module (`Collatz.Wave294.DensityChainAndTrilinearLiftCore`) formalizes
the two three-model-refereed (`basin-sieve` / `operator-atlas` / `adversarial-falsifier`) results
directly on frozen `Collatz.iter`:

1. **`TrilinearLiftCore` (Sieve-Free Elementary Core `B1–B4` + Assembled Lift with Merge-State & Mod-6 Guards):**
   - `theorem_trilinear_lift_block_reaches_one` (`B1`): From an `(I3)` coalescing cylinder
     `T_plus^[L](2^L q + r + j) = 3^K q + y`, `K_plus L = K` (`j < H`) and an exact backward word
     equation `3^m (3^K Q + y) + backOffset w = 2^S x₀` with `x₀ ∈ Basin(1)`, proves that EVERY
     `n = 2^L Q + r + j` (`j < H`) satisfies `Collatz.iter (L + K) n = 3^K Q + y` and reaches `1`.
     Includes the `adversarial-falsifier` merge-state guard (`z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4`, e.g. `4 < z`
     or odd `z > 2`): under this guard, all `H` block members share the **exact same first hitting
     time** to `1` on frozen `Collatz.iter`; and under `1 ≤ L`, `3 ∣ Q`, preserves `n ≡ r + j (mod 6)`.
   - `theorem_block_ap_count` (`B2`): Exact pointwise block equidistribution: for every `d > 0`
     with `Nat.Coprime d 6`, `N, a, ν : ℕ`,
     `N / d ≤ #{i < N : (a + 6 i) % d = ν % d} ≤ N / d + 1`.
   - `theorem_exists_shell_with_top_residue` (`B3`): From Wave 288A `(I2)` Part 2 at `A = 1`,
     `θ = 1 / 2`, proves uniform shell selection `S ∈ [9m/5, 3m]` with prescribed top residue
     `backPoint (m + K') w = x - 3^m ζ 2^{-S}` in `ZMod (3^(m + K'))` for any finite set `A` of
     integers coprime to `3` and any `K' ≤ √m`.
   - `theorem_lift_multiplicity` (`B4`): Exact multiplicity bound `P.card ≤ m^D + 1` per target
     `z`, via `backOffset_inj_on_shell`.
   - `theorem_trilinear_lift_core_assembled`: Assembles `B1–B4` with `K' = K + 1`, `ζ = y`,
     `x₀ > m^D + y`, yielding `≥ β₀ / (8m) · 2^S / 3^(m+K+1) · |A|` pairs producing blocks of `H`
     consecutive integers in `Basin(1)` with `3 ∣ Q`, `n ≡ r + j (mod 6)`, equal first hitting time
     on frozen `Collatz.iter`, multiplicity `≤ m^D + 1`, and `B2` equidistribution on every block.
2. **`DensityChain` (Superseding Wave 288A Theorem 3 Tier 2 Directly on Frozen `Collatz.iter`):**
   - `theorem_basin_density_lift_step` (`D1`): One-lift dyadic density transfer from `(N/2, N]`
     to `(N'/2, N']` with `δ' ≥ c · m^{-(D+1)} · δ` (`m = 101 h²`), preserving `3 ∤ n` and
     `Collatz.iter t n = 1`.
   - `theorem_basin_one_density_exp_loglog_sq` (`D2`): Unconditional all-large-`X` lower bound
     `π_Collatz(X) ≥ X · exp(-C · (ln ln X)²)` directly on frozen `Collatz.iter`, strictly
     superseding Wave 288A Tier 2 (`X · exp(-C₁ exp(C₂ √(ln ln X)))`).

**Honest scope note:** `Collatz.Conjecture` (`Collatz/Statement.lean`) remains OPEN and untouched.
The analytic sieve step (`P_3` / Jurkat–Richert / large sieve) is intentionally out of scope here.
-/

set_option maxHeartbeats 600000

namespace Collatz.Wave294.DensityChainAndTrilinearLiftCore

open scoped BigOperators Classical
open Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence
  (wordShell mem_wordShell backOffset realBackOffset backPoint coarseProjLe
   backOffset_inj_on_shell two_pow_mul_backPoint collatz_iter_of_wordShell_backward)
open Collatz.Wave285 (T_plus K_plus T_qb K_qb isOddBit)
open Collatz.Wave288 (theorem_unconditional_h1_uniform_unit_density_floor)

/-! ============================================================================================
## SECTION 1 — FROZEN `Collatz.iter` BRIDGES & MERGE-STATE GUARD
============================================================================================ -/

private lemma iter_add_w294 (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    rw [Nat.succ_add, Collatz.iter, Collatz.iter, ih]

private lemma collatz_iter_one_mem_cycle (t : ℕ) :
    Collatz.iter t 1 = 1 ∨ Collatz.iter t 1 = 2 ∨ Collatz.iter t 1 = 4 := by
  induction t with
  | zero => left; rfl
  | succ t ih =>
    rw [iter_add_w294]
    rcases ih with h | h | h
    · rw [h]; right; right; decide
    · rw [h]; left; decide
    · rw [h]; right; left; decide

/-- **Merge-State Guard (`adversarial-falsifier` Cycle 2):**
If `Collatz.iter t n = z` and `z ∉ {1, 2, 4}` (e.g., `4 < z` or odd `z > 2`), then `n` CANNOT
have hit `1` at any step `s ≤ t` under frozen `Collatz.iter`. -/
private lemma collatz_iter_ne_one_le_of_not_cycle {t n z : ℕ}
    (hreach : Collatz.iter t n = z) (hz : z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) :
    ∀ s ≤ t, Collatz.iter s n ≠ 1 := by
  intro s hs h1
  have hts : t = s + (t - s) := by omega
  rw [hts, iter_add_w294, h1] at hreach
  rcases collatz_iter_one_mem_cycle (t - s) with h | h | h
  · exact hz.1 (hreach.symm.trans h)
  · exact hz.2.1 (hreach.symm.trans h)
  · exact hz.2.2 (hreach.symm.trans h)

private lemma T_plus_nat_eq (n : ℕ) :
    T_plus (n : ℤ) = if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else (((3 * n + 1) / 2 : ℕ) : ℤ) := by
  unfold T_plus T_qb
  have hmod : ((n : ℤ) % 2 = 0) ↔ (n % 2 = 0) := by omega
  by_cases h : n % 2 = 0
  · rw [ite_eq_left (hmod.mpr h), ite_eq_left h]; omega
  · rw [ite_eq_right (fun hc => h (hmod.mp hc)), ite_eq_right h]; omega

private lemma K_plus_succ_nat (L n : ℕ) :
    K_plus (L + 1) (n : ℤ) =
      (if n % 2 = 0 then 0 else 1) + K_plus L (T_plus (n : ℤ)) := by
  unfold K_plus K_qb isOddBit
  rw [Finset.sum_range_succ']
  have h0 : (if (T_qb 3 1)^[0] (n : ℤ) % 2 = 0 then (0 : ℕ) else 1) =
      if n % 2 = 0 then 0 else 1 := by
    simp only [Function.iterate_zero_apply]
    by_cases h : n % 2 = 0
    · have hz : (n : ℤ) % 2 = 0 := by omega
      simp [h, hz]
    · have hz : (n : ℤ) % 2 ≠ 0 := by omega
      simp [h, hz]
  rw [h0, add_comm]
  congr 1

/-- Direct bridge from `(T_plus, K_plus)` to frozen `Collatz.iter` on natural numbers. -/
private lemma collatz_iter_of_T_plus (L n : ℕ) :
    ∃ y : ℕ, T_plus^[L] (n : ℤ) = (y : ℤ) ∧ Collatz.iter (L + K_plus L (n : ℤ)) n = y := by
  induction L generalizing n with
  | zero =>
    refine ⟨n, rfl, ?_⟩
    simp [K_plus, K_qb, Collatz.iter]
  | succ L ih =>
    rw [Function.iterate_succ_apply, K_plus_succ_nat]
    by_cases h : n % 2 = 0
    · have hT : T_plus (n : ℤ) = ((n / 2 : ℕ) : ℤ) := by rw [T_plus_nat_eq, ite_eq_left h]
      rw [hT, ite_eq_left h, zero_add]
      rcases ih (n / 2) with ⟨y, hyT, hyIter⟩
      refine ⟨y, hyT, ?_⟩
      have hstep : Collatz.iter 1 n = n / 2 := by simp [Collatz.iter, Collatz.step, h]
      have hadd : L + 1 + K_plus L ((n / 2 : ℕ) : ℤ) = 1 + (L + K_plus L ((n / 2 : ℕ) : ℤ)) := by omega
      rw [hadd, iter_add_w294, hstep, hyIter]
    · have hT : T_plus (n : ℤ) = (((3 * n + 1) / 2 : ℕ) : ℤ) := by rw [T_plus_nat_eq, ite_eq_right h]
      rw [hT, ite_eq_right h]
      rcases ih ((3 * n + 1) / 2) with ⟨y, hyT, hyIter⟩
      refine ⟨y, hyT, ?_⟩
      have h3e : (3 * n + 1) % 2 = 0 := by omega
      have hstep : Collatz.iter 2 n = (3 * n + 1) / 2 := by
        simp [Collatz.iter, Collatz.step, h, h3e]
      have hadd : L + 1 + (1 + K_plus L (((3 * n + 1) / 2 : ℕ) : ℤ)) =
          2 + (L + K_plus L (((3 * n + 1) / 2 : ℕ) : ℤ)) := by omega
      rw [hadd, iter_add_w294, hstep, hyIter]

/-! ============================================================================================
## SECTION 2 — SIEVE-FREE TRILINEAR LIFT CORE (`B1–B4` + ASSEMBLED LIFT WITH GUARDS)
============================================================================================ -/

/-- **Headline Theorem 1 (`TrilinearLiftCore` B1 + Merge-State & Mod-6 Guards):**
From the `(I3)` cylinder hypothesis on `2^L q + r + j` (`j < H`) and a backward word equation
`3^m * (3^K * Q + y) + backOffset w = 2^S * x₀` (`w ∈ wordShell m S`, `x₀ ∈ Basin(1)`):
1. Every `n = 2^L * Q + r + j` (`j < H`) satisfies `Collatz.iter (L + K) n = 3^K * Q + y`
   and reaches `1` under frozen `Collatz.iter`.
2. **Equal First-Hitting Guard (`adversarial-falsifier` Cycle 2):** If `z := 3^K * Q + y`
   satisfies `z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4` (e.g., `4 < z` or odd `z > 2`), then there exists a single
   `t_first : ℕ` such that EVERY `2^L * Q + r + j` (`j < H`) hits `1` for the **EXACT FIRST TIME**
   at step `t_first` under frozen `Collatz.iter`.
3. **Modulo-6 Guard:** If `1 ≤ L` and `3 ∣ Q`, then `(2^L * Q + r + j) % 6 = (r + j) % 6` for
   all `j < H`. -/
theorem theorem_trilinear_lift_block_reaches_one
    {m S L K r y H x₀ Q : ℕ} {w : List ℕ}
    (hw : w ∈ wordShell m S)
    (hcyl : ∀ q j : ℕ, j < H →
      K_plus L ((2 ^ L * q + r + j : ℕ) : ℤ) = K ∧
      T_plus^[L] ((2 ^ L * q + r + j : ℕ) : ℤ) = ((3 ^ K * q + y : ℕ) : ℤ))
    (hx₀ : 1 ≤ x₀) (hbasin : ∃ t, Collatz.iter t x₀ = 1)
    (hz : 1 ≤ 3 ^ K * Q + y)
    (heq : 3 ^ m * (3 ^ K * Q + y) + backOffset w = 2 ^ S * x₀) :
    (∀ j < H, Collatz.iter (L + K) (2 ^ L * Q + r + j) = 3 ^ K * Q + y ∧
      ∃ t, Collatz.iter t (2 ^ L * Q + r + j) = 1) ∧
    ((3 ^ K * Q + y ≠ 1 ∧ 3 ^ K * Q + y ≠ 2 ∧ 3 ^ K * Q + y ≠ 4) →
      ∃ t_first : ℕ, ∀ j < H,
        Collatz.iter t_first (2 ^ L * Q + r + j) = 1 ∧
        ∀ s < t_first, Collatz.iter s (2 ^ L * Q + r + j) ≠ 1) ∧
    (1 ≤ L → 3 ∣ Q → ∀ j < H, (2 ^ L * Q + r + j) % 6 = (r + j) % 6) := by
  set z : ℕ := 3 ^ K * Q + y
  have hz_to_x0 : Collatz.iter (S + m) z = x₀ :=
    collatz_iter_of_wordShell_backward hw hz hx₀ heq
  have hz_basin : ∃ t, Collatz.iter t z = 1 := by
    rcases hbasin with ⟨t₀, ht₀⟩
    exact ⟨(S + m) + t₀, by rw [iter_add_w294, hz_to_x0, ht₀]⟩
  have harr : ∀ j < H, Collatz.iter (L + K) (2 ^ L * Q + r + j) = z := by
    intro j hj
    rcases hcyl Q j hj with ⟨hK_eq, hT_eq⟩
    rcases collatz_iter_of_T_plus L (2 ^ L * Q + r + j) with ⟨y', hy'T, hy'Iter⟩
    have hy'z : y' = z := by
      have : (y' : ℤ) = (z : ℤ) := hy'T.symm.trans hT_eq
      exact_mod_cast this
    rw [hK_eq, hy'z] at hy'Iter
    exact hy'Iter
  refine ⟨fun j hj => ⟨harr j hj, ?_⟩, fun hz_guard => ?_, fun hL h3Q j _ => ?_⟩
  · rcases hz_basin with ⟨tz, htz⟩
    exact ⟨(L + K) + tz, by rw [iter_add_w294, harr j hj, htz]⟩
  · -- Minimal hitting time of z to 1 by Nat.find
    classical
    let tz : ℕ := Nat.find hz_basin
    have htz_hit : Collatz.iter tz z = 1 := Nat.find_spec hz_basin
    have htz_min : ∀ u < tz, Collatz.iter u z ≠ 1 := fun u hu => Nat.find_min hz_basin hu
    refine ⟨(L + K) + tz, fun j hj => ⟨?_, fun s hs => ?_⟩⟩
    · rw [iter_add_w294, harr j hj, htz_hit]
    · by_cases hsle : s ≤ L + K
      · exact collatz_iter_ne_one_le_of_not_cycle (harr j hj) hz_guard s hsle
      · have hdecomp : s = (L + K) + (s - (L + K)) := by omega
        rw [hdecomp, iter_add_w294, harr j hj]
        exact htz_min (s - (L + K)) (by omega)
  · rcases h3Q with ⟨q', rfl⟩
    have h2L : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
    rcases h2L with ⟨k, hk⟩
    have h6 : 2 ^ L * (3 * q') + r + j = (r + j) + 6 * (k * q') := by rw [hk]; ring
    rw [h6, Nat.add_mul_mod_self_left]

/-- **Headline Theorem 2 (`TrilinearLiftCore` B2 — Exact Pointwise Block Equidistribution):**
For every `d > 0` with `Nat.Coprime d 6` and every `N, a, ν : ℕ`:
`N / d ≤ #{i < N : (a + 6 * i) % d = ν % d} ≤ N / d + 1`. -/
theorem theorem_block_ap_count (d N a : ℕ) (hd : 0 < d) (hcop : Nat.Coprime d 6) (ν : ℕ) :
    N / d ≤ ((Finset.range N).filter (fun i => (a + 6 * i) % d = ν % d)).card ∧
    ((Finset.range N).filter (fun i => (a + 6 * i) % d = ν % d)).card ≤ N / d + 1 := by
  have : NeZero d := ⟨by omega⟩
  have hunit6 : IsUnit (6 : ZMod d) := (ZMod.isUnit_iff_coprime 6 d).mpr hcop.symm
  rcases hunit6 with ⟨u6, hu6⟩
  let u6inv : ZMod d := ((u6⁻¹ : (ZMod d)ˣ) : ZMod d)
  have hu6_mul : (6 : ZMod d) * u6inv = 1 := by
    rw [← hu6]; exact Units.mul_inv u6
  have hu6_inv_mul : u6inv * (6 : ZMod d) = 1 := by
    rw [mul_comm]; exact hu6_mul
  -- Every window of d consecutive integers [base, base + d) contains EXACTLY 1 solution!
  have hwin : ∀ base : ℕ,
      ((Finset.Ico base (base + d)).filter (fun i => (a + 6 * i) % d = ν % d)).card = 1 := by
    intro base
    -- Unique target residue in ZMod d: t = u6inv * (ν - a)
    let t : ZMod d := u6inv * ((ν : ZMod d) - (a : ZMod d))
    -- Unique representative in [base, base + d) with i ≡ t (mod d)
    let r0 : ℕ := (t - (base : ZMod d)).val
    let i0 : ℕ := base + r0
    have hr0_lt : r0 < d := ZMod.val_lt _
    have hi0_mem : i0 ∈ (Finset.Ico base (base + d)).filter (fun i => (a + 6 * i) % d = ν % d) := by
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff']
      have hi0_zmod : (i0 : ZMod d) = t := by
        dsimp only [i0, r0]
        push_cast
        rw [ZMod.natCast_zmod_val, add_sub_cancel]
      push_cast
      rw [hi0_zmod]
      calc
        (a : ZMod d) + 6 * (u6inv * ((ν : ZMod d) - (a : ZMod d)))
            = (a : ZMod d) + ((6 : ZMod d) * u6inv) * ((ν : ZMod d) - (a : ZMod d)) := by ring
        _ = (a : ZMod d) + 1 * ((ν : ZMod d) - (a : ZMod d)) := by rw [hu6_mul]
        _ = (ν : ZMod d) := by ring
    rw [Finset.card_eq_one]
    refine ⟨i0, Finset.ext fun i => ⟨fun hi => ?_, fun hi => by rw [Finset.mem_singleton.mp hi]; exact hi0_mem⟩⟩
    rw [Finset.mem_singleton]
    rw [Finset.mem_filter, Finset.mem_Ico] at hi
    have hmod_i : ((a + 6 * i : ℕ) : ZMod d) = (ν : ZMod d) :=
      (ZMod.natCast_eq_natCast_iff' _ _ d).mpr hi.2
    have hi_zmod : (i : ZMod d) = t := by
      have h6i : (6 : ZMod d) * (i : ZMod d) = (ν : ZMod d) - (a : ZMod d) := by
        push_cast at hmod_i
        exact eq_sub_of_add_eq' hmod_i
      calc
        (i : ZMod d) = (u6inv * (6 : ZMod d)) * (i : ZMod d) := by rw [hu6_inv_mul, one_mul]
        _ = u6inv * ((6 : ZMod d) * (i : ZMod d)) := by ring
        _ = t := by rw [h6i]
    have hsub_eq : ((i - base : ℕ) : ZMod d) = t - (base : ZMod d) := by
      rw [Nat.cast_sub hi.1.1, hi_zmod]
    have hval : i - base = r0 := by
      have hlt : i - base < d := by omega
      calc
        i - base = ((i - base : ℕ) : ZMod d).val := (ZMod.val_natCast_of_lt hlt).symm
        _ = (t - (base : ZMod d)).val := congrArg ZMod.val hsub_eq
    omega
  -- Split range N into (N / d) full windows of length d + 1 partial tail window of length N % d
  set q := N / d
  have hqd_le : q * d ≤ N := Nat.div_mul_le_self N d
  have hN_lt : N < (q + 1) * d := by
    have := Nat.lt_mul_div_succ N hd
    dsimp only [q]; linarith
  have hfull : ∀ k : ℕ,
      ((Finset.range (k * d)).filter (fun i => (a + 6 * i) % d = ν % d)).card = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.range ((k + 1) * d) = Finset.range (k * d) ∪ Finset.Ico (k * d) (k * d + d) := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have : (k + 1) * d = k * d + d := by ring
        omega
      have hdisj : Disjoint (Finset.range (k * d)) (Finset.Ico (k * d) (k * d + d)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.filter_union,
          Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          ih, hwin (k * d)]
  have hsub1 : (Finset.range (q * d)).filter (fun i => (a + 6 * i) % d = ν % d) ⊆
      (Finset.range N).filter (fun i => (a + 6 * i) % d = ν % d) :=
    Finset.filter_subset_filter _ (Finset.range_mono hqd_le)
  have hsub2 : (Finset.range N).filter (fun i => (a + 6 * i) % d = ν % d) ⊆
      (Finset.range ((q + 1) * d)).filter (fun i => (a + 6 * i) % d = ν % d) :=
    Finset.filter_subset_filter _ (Finset.range_mono hN_lt.le)
  refine ⟨?_, ?_⟩
  · rw [← hfull q]; exact Finset.card_le_card hsub1
  · rw [← hfull (q + 1)]; exact Finset.card_le_card hsub2

/-- **Headline Theorem 3 (`TrilinearLiftCore` B3 — Shell Selection with Prescribed Top Residue):**
From Wave 288A `(I2)` Part 2 (`A = 1, θ = 1 / 2`), for every `h ≥ h₀`, `K' ≤ √(101 h²)`,
every top residue `ζ ∈ ZMod (3^(101 h² + K'))`, and every finite set `A` of integers coprime to `3`,
there exists a shell `S ∈ [9m/5, 3m]` (`m = 101 h²`) such that
`(β₀ / (8 m)) * 2^S * |A| ≤ 3^(m + K') * #{(x, w) ∈ A ×ˢ wordShell m S : realBackOffset w ≤ m^D ∧ backPoint (m + K') w = x - 3^m ζ 2^{-S}}`. -/
theorem theorem_exists_shell_with_top_residue :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ (D h₀ : ℕ), 1 ≤ D ∧ 2 ≤ h₀ ∧
      ∀ h : ℕ, h₀ ≤ h → ∀ K' : ℕ, (K' : ℝ) ≤ Real.sqrt ((101 * h ^ 2 : ℕ) : ℝ) →
      ∀ (ζ : ZMod (3 ^ (101 * h ^ 2 + K'))) (A : Finset ℕ), (∀ x ∈ A, ¬ 3 ∣ x) →
        ∃ S : ℕ, 9 * (101 * h ^ 2) ≤ 5 * S ∧ S ≤ 3 * (101 * h ^ 2) ∧
          β₀ / (8 * (101 * h ^ 2 : ℕ)) * 2 ^ S * (A.card : ℝ) ≤
            3 ^ (101 * h ^ 2 + K') *
              (((A ×ˢ wordShell (101 * h ^ 2) S).filter (fun p =>
                  realBackOffset p.2 ≤ ((101 * h ^ 2 : ℕ) : ℝ) ^ D ∧
                  backPoint (101 * h ^ 2 + K') p.2 =
                    (p.1 : ZMod _) - 3 ^ (101 * h ^ 2) * ζ * ((2 : ZMod _)⁻¹) ^ S)).card : ℝ) := by
  obtain ⟨β₀, hβ₀, _, hpart2⟩ := theorem_unconditional_h1_uniform_unit_density_floor
  obtain ⟨D, C, h₀, hD1, _, hh₀2, hmin⟩ := hpart2 1 (1 / 2 : ℝ) (by norm_num) (by norm_num)
  refine ⟨β₀, hβ₀, D, h₀, hD1, hh₀2, fun h hh K' hK' ζ A hA => ?_⟩
  let m : ℕ := 101 * h ^ 2
  have hm_pos : 0 < m := by dsimp only [m]; nlinarith
  have hK'_rpow : (K' : ℝ) ≤ ((m : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    rwa [← Real.sqrt_eq_rpow]
  obtain ⟨g, hg_nonneg, _, hg_supp, hg_ub, _, hg_floor⟩ := hmin h hh K' hK'_rpow
  have hle_proj : 101 * h ≤ m + K' := by
    have : h ≤ h ^ 2 := Nat.le_self_pow (by decide) h
    dsimp only [m]; nlinarith
  -- Allowed shell set S_set = {s ≤ 3m : 9m ≤ 5s}
  let S_set : Finset ℕ := (Finset.range (3 * m + 1)).filter (fun s => 9 * m ≤ 5 * s ∧ s ≤ 3 * m)
  have hS_ne : S_set.Nonempty := by
    refine ⟨2 * m, ?_⟩
    simp only [S_set, Finset.mem_filter, Finset.mem_range]
    omega
  have hS_card : S_set.card ≤ 2 * m := by
    have hsub : S_set ⊆ Finset.Ioc m (3 * m) := by
      intro s hs
      simp only [S_set, Finset.mem_filter, Finset.mem_range] at hs
      rw [Finset.mem_Ioc]
      omega
    calc
      S_set.card ≤ (Finset.Ioc m (3 * m)).card := Finset.card_le_card hsub
      _ = 3 * m - m := Nat.card_Ioc m (3 * m)
      _ = 2 * m := by omega
  -- For every x ∈ A, ¬ 3 ∣ (x : ZMod (3^(101*h))).val
  have hunit_x : ∀ x ∈ A, ¬ 3 ∣ ((x : ZMod (3 ^ (101 * h))).val) := by
    intro x hx h3
    have hval : (x : ZMod (3 ^ (101 * h))).val = x % 3 ^ (101 * h) := ZMod.val_natCast (3 ^ (101 * h)) x
    rw [hval] at h3
    have h3pow : 3 ∣ 3 ^ (101 * h) := dvd_pow_self 3 (by omega)
    have h3x : 3 ∣ x := (Nat.dvd_mod_iff h3pow).mp h3
    exact hA x hx h3x
  -- Lower bound ∑_{s ∈ S_set} ∑_{x ∈ A} g s x ≥ (β₀ / 4) * |A|
  have hsum_lb : (β₀ / 4) * (A.card : ℝ) ≤ ∑ s ∈ S_set, ∑ x ∈ A, g s (x : ZMod (3 ^ (101 * h))) := by
    rw [Finset.sum_comm]
    calc
      (β₀ / 4) * (A.card : ℝ) = ∑ _x ∈ A, (β₀ / 4) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ A, ∑ s ∈ Finset.range (3 * m + 1), g s (x : ZMod (3 ^ (101 * h))) :=
        Finset.sum_le_sum fun x hx => hg_floor (x : ZMod (3 ^ (101 * h))) (hunit_x x hx)
      _ = ∑ x ∈ A, ∑ s ∈ S_set, g s (x : ZMod (3 ^ (101 * h))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot => ?_
        simp only [S_set, Finset.mem_filter] at hnot
        exact hg_supp s _ (fun hcond => hnot ⟨hs, hcond⟩)
  -- Pigeonhole over S_set to pick a single shell S
  obtain ⟨S, hS_mem, hS_max⟩ :=
    Finset.exists_max_image S_set (fun s => ∑ x ∈ A, g s (x : ZMod (3 ^ (101 * h)))) hS_ne
  have hS_bounds : 9 * m ≤ 5 * S ∧ S ≤ 3 * m := (Finset.mem_filter.mp hS_mem).2
  have hS_avg : (β₀ / (8 * (m : ℝ))) * (A.card : ℝ) ≤ ∑ x ∈ A, g S (x : ZMod (3 ^ (101 * h))) := by
    have h1 : ∑ s ∈ S_set, ∑ x ∈ A, g s (x : ZMod (3 ^ (101 * h))) ≤
        (S_set.card : ℝ) * ∑ x ∈ A, g S (x : ZMod (3 ^ (101 * h))) := by
      calc
        ∑ s ∈ S_set, ∑ x ∈ A, g s (x : ZMod (3 ^ (101 * h)))
            ≤ ∑ _s ∈ S_set, ∑ x ∈ A, g S (x : ZMod (3 ^ (101 * h))) :=
              Finset.sum_le_sum fun s hs => hS_max s hs
        _ = (S_set.card : ℝ) * ∑ x ∈ A, g S (x : ZMod (3 ^ (101 * h))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hnonneg : 0 ≤ ∑ x ∈ A, g S (x : ZMod (3 ^ (101 * h))) :=
      Finset.sum_nonneg fun x _ => hg_nonneg S _
    have hS_card_r : (S_set.card : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hS_card
    have h2 : (β₀ / 4) * (A.card : ℝ) ≤ (2 * (m : ℝ)) * ∑ x ∈ A, g S (x : ZMod (3 ^ (101 * h))) :=
      le_trans hsum_lb (le_trans h1 (mul_le_mul_of_nonneg_right hS_card_r hnonneg))
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    calc
      (β₀ / (8 * (m : ℝ))) * (A.card : ℝ) = ((β₀ / 4) * (A.card : ℝ)) / (2 * (m : ℝ)) := by
        field_simp; ring
      _ ≤ ((2 * (m : ℝ)) * ∑ x ∈ A, g S (x : ZMod (3 ^ (101 * h)))) / (2 * (m : ℝ)) :=
        div_le_div_of_nonneg_right h2 (by positivity)
      _ = ∑ x ∈ A, g S (x : ZMod (3 ^ (101 * h))) := mul_div_cancel_left₀ _ (by positivity)
  -- For each x ∈ A, coarseProjLe kills the 3^m * ζ * 2^{-S} shift!
  have hproj_kill : ∀ x : ℕ,
      coarseProjLe hle_proj
        ((x : ZMod (3 ^ (m + K'))) - 3 ^ m * ζ * ((2 : ZMod (3 ^ (m + K')))⁻¹) ^ S) =
      (x : ZMod (3 ^ (101 * h))) := by
    intro x
    rw [map_sub, map_mul, map_mul, map_pow, map_natCast, map_ofNat]
    have h3m_zero : (3 : ZMod (3 ^ (101 * h))) ^ m = 0 := by
      have hdvd : 3 ^ (101 * h) ∣ 3 ^ m := pow_dvd_pow 3 (by
        have : h ≤ h ^ 2 := Nat.le_self_pow (by decide) h; dsimp only [m]; nlinarith)
      simpa using (ZMod.natCast_eq_zero_iff (3 ^ m) (3 ^ (101 * h))).mpr hdvd
    rw [h3m_zero, zero_mul, zero_mul, sub_zero]
  -- Apply minorant upper bound term-by-term and sum over x ∈ A
  have hsum_ub : ∑ x ∈ A, g S (x : ZMod (3 ^ (101 * h))) ≤
      (3 : ℝ) ^ (m + K') * (1 / 2 : ℝ) ^ S *
        (((A ×ˢ wordShell m S).filter (fun p =>
          realBackOffset p.2 ≤ ((m : ℕ) : ℝ) ^ D ∧
          backPoint (m + K') p.2 =
            (p.1 : ZMod _) - 3 ^ m * ζ * ((2 : ZMod _)⁻¹) ^ S)).card : ℝ) := by
    have hcard_sum : (((A ×ˢ wordShell m S).filter (fun p =>
          realBackOffset p.2 ≤ ((m : ℕ) : ℝ) ^ D ∧
          backPoint (m + K') p.2 =
            (p.1 : ZMod _) - 3 ^ m * ζ * ((2 : ZMod _)⁻¹) ^ S)).card : ℝ) =
        ∑ x ∈ A, (((wordShell m S).filter (fun w =>
          realBackOffset w ≤ ((m : ℕ) : ℝ) ^ D ∧
          backPoint (m + K') w =
            (x : ZMod _) - 3 ^ m * ζ * ((2 : ZMod _)⁻¹) ^ S)).card : ℝ) := by
      norm_cast
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
    rw [hcard_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← hproj_kill x]
    exact hg_ub S ((x : ZMod (3 ^ (m + K'))) - 3 ^ m * ζ * ((2 : ZMod (3 ^ (m + K')))⁻¹) ^ S)
  refine ⟨S, hS_bounds.1, hS_bounds.2, ?_⟩
  have hcomb := le_trans hS_avg hsum_ub
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hmul := mul_le_mul_of_nonneg_right hcomb h2S_pos.le
  have hcancel : (1 / 2 : ℝ) ^ S * (2 : ℝ) ^ S = 1 := by rw [← mul_pow]; norm_num
  have hlhs : (β₀ / (8 * (m : ℝ))) * (A.card : ℝ) * (2 : ℝ) ^ S =
      β₀ / (8 * (m : ℝ)) * (2 : ℝ) ^ S * (A.card : ℝ) := by ring
  have hrhs : (3 : ℝ) ^ (m + K') * (1 / 2 : ℝ) ^ S *
      (((A ×ˢ wordShell m S).filter (fun p =>
        realBackOffset p.2 ≤ ((m : ℕ) : ℝ) ^ D ∧
        backPoint (m + K') p.2 =
          (p.1 : ZMod _) - 3 ^ m * ζ * ((2 : ZMod _)⁻¹) ^ S)).card : ℝ) * (2 : ℝ) ^ S =
      (3 : ℝ) ^ (m + K') *
        (((A ×ˢ wordShell m S).filter (fun p =>
          realBackOffset p.2 ≤ ((m : ℕ) : ℝ) ^ D ∧
          backPoint (m + K') p.2 =
            (p.1 : ZMod _) - 3 ^ m * ζ * ((2 : ZMod _)⁻¹) ^ S)).card : ℝ) := by
    calc
      (3 : ℝ) ^ (m + K') * (1 / 2 : ℝ) ^ S * _ * (2 : ℝ) ^ S
          = (3 : ℝ) ^ (m + K') * ((1 / 2 : ℝ) ^ S * (2 : ℝ) ^ S) * _ := by ring
      _ = (3 : ℝ) ^ (m + K') * _ := by rw [hcancel, mul_one]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- **Headline Theorem 4 (`TrilinearLiftCore` B4 — Lift Multiplicity Bound):**
For fixed `(m, S, D, z)`, at most `m^D + 1` pairs `(x₀, w)` with `w ∈ wordShell m S`,
`backOffset w ≤ m^D * 2^S`, and `3^m * z + backOffset w = 2^S * x₀` can hit the same `z`. -/
theorem theorem_lift_multiplicity {m S D : ℕ} (z : ℕ) (P : Finset (ℕ × List ℕ))
    (hP : ∀ p ∈ P, p.2 ∈ wordShell m S ∧ backOffset p.2 ≤ m ^ D * 2 ^ S ∧
      3 ^ m * z + backOffset p.2 = 2 ^ S * p.1) :
    P.card ≤ m ^ D + 1 := by
  set x_min : ℕ := (3 ^ m * z) / 2 ^ S
  have h2S : 0 < 2 ^ S := by positivity
  have hmaps : Set.MapsTo Prod.fst (P : Set (ℕ × List ℕ)) (Finset.Icc x_min (x_min + m ^ D) : Set ℕ) := by
    intro p hp
    rcases hP p hp with ⟨_, hbo, heq⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have hlo : x_min ≤ p.1 := by
      dsimp only [x_min]
      exact Nat.div_le_of_le_mul (by omega)
    have hhi : p.1 ≤ x_min + m ^ D := by
      have hdiv_mod : 3 ^ m * z = 2 ^ S * x_min + (3 ^ m * z) % 2 ^ S :=
        (Nat.div_add_mod (3 ^ m * z) (2 ^ S)).symm
      have hrem : (3 ^ m * z) % 2 ^ S < 2 ^ S := Nat.mod_lt _ h2S
      have hlt : 2 ^ S * p.1 < 2 ^ S * (x_min + m ^ D + 1) := by
        have : 2 ^ S * p.1 ≤ 3 ^ m * z + m ^ D * 2 ^ S := by omega
        calc
          2 ^ S * p.1 ≤ 2 ^ S * x_min + (3 ^ m * z) % 2 ^ S + m ^ D * 2 ^ S := by linarith
          _ < 2 ^ S * x_min + 2 ^ S + m ^ D * 2 ^ S := by omega
          _ = 2 ^ S * (x_min + m ^ D + 1) := by ring
      have hlt2 : p.1 < x_min + m ^ D + 1 := lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
      omega
    exact ⟨hlo, hhi⟩
  have hinj : Set.InjOn Prod.fst (P : Set (ℕ × List ℕ)) := by
    intro p hp q hq hfsteq
    rcases hP p hp with ⟨hwp, _, heqp⟩
    rcases hP q hq with ⟨hwq, _, heqq⟩
    have hbo_eq : backOffset p.2 = backOffset q.2 := by
      have : 3 ^ m * z + backOffset p.2 = 3 ^ m * z + backOffset q.2 := by
        rw [heqp, heqq, hfsteq]
      omega
    have hw_eq : p.2 = q.2 := backOffset_inj_on_shell hwp hwq hbo_eq
    exact Prod.ext hfsteq hw_eq
  calc
    P.card ≤ (Finset.Icc x_min (x_min + m ^ D)).card :=
      Finset.card_le_card_of_injOn Prod.fst hmaps hinj
    _ = m ^ D + 1 := by rw [Nat.card_Icc]; omega

private lemma backOffset_le_of_realBackOffset_le {m S D : ℕ} {w : List ℕ}
    (hw : w ∈ wordShell m S) (hbo : realBackOffset w ≤ ((m : ℕ) : ℝ) ^ D) :
    backOffset w ≤ m ^ D * 2 ^ S := by
  have hsum : w.sum = S := (mem_wordShell.mp hw).2.2
  have h2S : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hcancel : (1 / 2 : ℝ) ^ S * (2 : ℝ) ^ S = 1 := by rw [← mul_pow]; norm_num
  have hmul : (backOffset w : ℝ) ≤ ((m : ℕ) : ℝ) ^ D * (2 : ℝ) ^ S := by
    have h1 := mul_le_mul_of_nonneg_right hbo h2S.le
    unfold realBackOffset at h1
    rw [hsum, mul_assoc, hcancel, mul_one] at h1
    exact h1
  exact_mod_cast hmul

private lemma three_pow_lt_two_pow_of_shell {m S : ℕ} (hm : 1 ≤ m) (hS : 9 * m ≤ 5 * S) :
    3 ^ m < 2 ^ S := by
  have hpow5 : (3 ^ m) ^ 5 < (2 ^ S) ^ 5 := by
    rw [← pow_mul, ← pow_mul]
    have h1 : 3 ^ (m * 5) = 243 ^ m := by rw [mul_comm, pow_mul]; norm_num
    have h2 : 2 ^ (9 * m) = 512 ^ m := by rw [pow_mul]; norm_num
    have h3 : 243 ^ m < 512 ^ m := Nat.pow_lt_pow_left (by norm_num) (by omega)
    have h4 : 2 ^ (9 * m) ≤ 2 ^ (S * 5) := Nat.pow_le_pow_right (by decide) (by omega)
    linarith
  exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) hpow5

/-- **Headline Theorem 5 (`TrilinearLiftCore` Deliverable — Full Assembled Lift on Frozen `Collatz.iter`):**
Combines `B1–B4` with `K' = K + 1`, `ζ = y`, `x₀ > m^D + y` (`operator-atlas` guard), and
`3 ∣ Q`, `z ≠ 1, 2, 4` (`adversarial-falsifier` Cycle 2 guards):
for every `(I3)` coalescing cylinder `(L, K, r, y)` of length `H ≥ 2` (`1 ≤ L`, `1 ≤ K`, `K + 1 ≤ √m`)
and every finite set `A ⊂ Basin(1)` of integers coprime to `3` with `x₀ > m^D + y`, there exist
`S ∈ [9m/5, 3m]` and a family `P ⊆ A ×ˢ wordShell m S` of cardinality
`≥ β₀ / (8m) · (2^S / 3^(m + K + 1)) · |A|` such that:
1. Every `(x₀, w) ∈ P` produces an exact `Q ≥ 3` with `3 ∣ Q`, `3^m (3^K Q + y) + backOffset w = 2^S x₀`;
2. Every `n = 2^L Q + r + j` (`j < H`) hits `3^K Q + y` at step `L + K`, hits `1` at the **same
   exact first hitting time** `t_first`, and satisfies `n % 6 = (r + j) % 6`;
3. Each target `z` arises from at most `m^D + 1` pairs in `P`;
4. Every block satisfies the `B2` pointwise AP equidistribution bound for every `d > 0` coprime to `6`. -/
theorem theorem_trilinear_lift_core_assembled :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ (D h₀ : ℕ), 1 ≤ D ∧ 2 ≤ h₀ ∧
      ∀ h : ℕ, h₀ ≤ h →
      ∀ (H L K r y : ℕ), 1 ≤ L → 1 ≤ K → ((K + 1 : ℕ) : ℝ) ≤ Real.sqrt ((101 * h ^ 2 : ℕ) : ℝ) →
      (∀ q j : ℕ, j < H →
        K_plus L ((2 ^ L * q + r + j : ℕ) : ℤ) = K ∧
        T_plus^[L] ((2 ^ L * q + r + j : ℕ) : ℤ) = ((3 ^ K * q + y : ℕ) : ℤ)) →
      ∀ A : Finset ℕ,
        (∀ x₀ ∈ A, ¬ 3 ∣ x₀ ∧ (101 * h ^ 2) ^ D + y < x₀ ∧ ∃ t, Collatz.iter t x₀ = 1) →
        ∃ (S : ℕ) (P : Finset (ℕ × List ℕ)),
          9 * (101 * h ^ 2) ≤ 5 * S ∧ S ≤ 3 * (101 * h ^ 2) ∧
          β₀ / (8 * (101 * h ^ 2 : ℕ)) * 2 ^ S * (A.card : ℝ) ≤
            3 ^ (101 * h ^ 2 + K + 1) * (P.card : ℝ) ∧
          (∀ p ∈ P,
            ∃ Q : ℕ, 3 ∣ Q ∧ 3 ≤ Q ∧
              3 ^ (101 * h ^ 2) * (3 ^ K * Q + y) + backOffset p.2 = 2 ^ S * p.1 ∧
              (∃ t_first : ℕ, ∀ j < H,
                Collatz.iter (L + K) (2 ^ L * Q + r + j) = 3 ^ K * Q + y ∧
                Collatz.iter t_first (2 ^ L * Q + r + j) = 1 ∧
                (∀ s < t_first, Collatz.iter s (2 ^ L * Q + r + j) ≠ 1) ∧
                (2 ^ L * Q + r + j) % 6 = (r + j) % 6)) ∧
          (∀ z : ℕ, (P.filter (fun p => 3 ^ (101 * h ^ 2) * z + backOffset p.2 = 2 ^ S * p.1)).card ≤
            (101 * h ^ 2) ^ D + 1) ∧
          (∀ d a ν : ℕ, 0 < d → Nat.Coprime d 6 →
            H / d ≤ ((Finset.range H).filter (fun i => (a + 6 * i) % d = ν % d)).card ∧
            ((Finset.range H).filter (fun i => (a + 6 * i) % d = ν % d)).card ≤ H / d + 1) := by
  obtain ⟨β₀, hβ₀, D, h₀, hD1, hh₀2, hB3⟩ := theorem_exists_shell_with_top_residue
  refine ⟨β₀, hβ₀, D, h₀, hD1, hh₀2, fun h hh H L K r y hL hK hK_sqrt hcyl A hA => ?_⟩
  set m : ℕ := 101 * h ^ 2
  have hm1 : 1 ≤ m := by dsimp only [m]; nlinarith
  obtain ⟨S, hS_lo, hS_hi, hS_card⟩ := hB3 h hh (K + 1) hK_sqrt (y : ZMod (3 ^ (m + (K + 1)))) A
    (fun x hx => (hA x hx).1)
  set P : Finset (ℕ × List ℕ) :=
    (A ×ˢ wordShell m S).filter (fun p =>
      realBackOffset p.2 ≤ ((m : ℕ) : ℝ) ^ D ∧
      backPoint (m + (K + 1)) p.2 =
        (p.1 : ZMod _) - 3 ^ m * (y : ZMod _) * ((2 : ZMod _)⁻¹) ^ S)
  refine ⟨S, P, hS_lo, hS_hi, ?_, fun p hp => ?_, fun z => ?_, fun d a ν hd hcop =>
    theorem_block_ap_count d H a hd hcop ν⟩
  · have hadd : m + (K + 1) = m + K + 1 := by omega
    rwa [hadd] at hS_card
  · -- Extract exact Q with 3 ∣ Q, 3 ≤ Q, and apply B1!
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hxA, hw⟩, hbo_r, hbp⟩
    have hbo : backOffset p.2 ≤ m ^ D * 2 ^ S := backOffset_le_of_realBackOffset_le hw hbo_r
    have h3m_lt_2S : 3 ^ m < 2 ^ S := three_pow_lt_two_pow_of_shell hm1 hS_lo
    rcases hA p.1 hxA with ⟨_, hx_gt, hx_basin⟩
    have hlt_diff : 3 ^ m * y + backOffset p.2 < 2 ^ S * p.1 := by
      have h1 : 3 ^ m * y ≤ 2 ^ S * y := Nat.mul_le_mul_right y h3m_lt_2S.le
      have h2 : m ^ D * 2 ^ S + 2 ^ S * y < 2 ^ S * p.1 := by
        calc
          m ^ D * 2 ^ S + 2 ^ S * y = 2 ^ S * (m ^ D + y) := by ring
          _ < 2 ^ S * p.1 := Nat.mul_lt_mul_of_pos_left hx_gt (by positivity)
      omega
    -- Multiply backPoint equation by 2^S in ZMod (3^(m + (K + 1)))
    have hsum_w : p.2.sum = S := (mem_wordShell.mp hw).2.2
    have hmod_eq : ((3 ^ m * y + backOffset p.2 : ℕ) : ZMod (3 ^ (m + (K + 1)))) =
        ((2 ^ S * p.1 : ℕ) : ZMod (3 ^ (m + (K + 1)))) := by
      have hmul := congrArg ((2 : ZMod (3 ^ (m + (K + 1)))) ^ S * ·) hbp
      have hbo_z : (2 : ZMod (3 ^ (m + (K + 1)))) ^ S * backPoint (m + (K + 1)) p.2 =
          (backOffset p.2 : ZMod (3 ^ (m + (K + 1)))) := by
        rw [← hsum_w]; exact two_pow_mul_backPoint (m + (K + 1)) p.2
      have hcancel : (2 : ZMod (3 ^ (m + (K + 1)))) ^ S *
          ((2 : ZMod (3 ^ (m + (K + 1))))⁻¹) ^ S = 1 := by
        rw [← mul_pow, Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence.two_mul_inv_zmod_three_pow,
            one_pow]
      rw [hbo_z, mul_sub] at hmul
      have hrhs_simp : (2 : ZMod (3 ^ (m + (K + 1)))) ^ S *
          (3 ^ m * (y : ZMod (3 ^ (m + (K + 1)))) * ((2 : ZMod (3 ^ (m + (K + 1))))⁻¹) ^ S) =
          3 ^ m * (y : ZMod (3 ^ (m + (K + 1)))) := by
        calc
          _ = 3 ^ m * (y : ZMod (3 ^ (m + (K + 1)))) *
              ((2 : ZMod (3 ^ (m + (K + 1)))) ^ S * ((2 : ZMod (3 ^ (m + (K + 1))))⁻¹) ^ S) := by ring
          _ = 3 ^ m * (y : ZMod (3 ^ (m + (K + 1)))) := by rw [hcancel, mul_one]
      rw [hrhs_simp] at hmul
      push_cast
      linear_combination hmul
    have hdvd : 3 ^ (m + (K + 1)) ∣ (2 ^ S * p.1 - (3 ^ m * y + backOffset p.2)) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hlt_diff.le, hmod_eq, sub_self]
    rcases hdvd with ⟨q_top, hq_top⟩
    have hq_pos : 1 ≤ q_top := by
      by_contra h0
      have hq0 : q_top = 0 := by omega
      rw [hq0, mul_zero] at hq_top
      omega
    set Q : ℕ := 3 * q_top
    have h3Q : 3 ∣ Q := ⟨q_top, rfl⟩
    have hQ3 : 3 ≤ Q := by dsimp only [Q]; omega
    have heq_back : 3 ^ m * (3 ^ K * Q + y) + backOffset p.2 = 2 ^ S * p.1 := by
      have hpow : 3 ^ (m + (K + 1)) * q_top = 3 ^ m * (3 ^ K * Q) := by
        dsimp only [Q]; rw [pow_add, pow_succ]; ring
      have hdist : 3 ^ m * (3 ^ K * Q + y) = 3 ^ m * (3 ^ K * Q) + 3 ^ m * y := by ring
      omega
    have hz_ge9 : 9 ≤ 3 ^ K * Q + y := by
      have h3K : 3 ≤ 3 ^ K := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK
      nlinarith
    have hx1 : 1 ≤ p.1 := by omega
    obtain ⟨hB1_arr, hB1_first, hB1_mod6⟩ := theorem_trilinear_lift_block_reaches_one
      hw hcyl hx1 hx_basin (by omega) heq_back
    obtain ⟨t_first, ht_first⟩ := hB1_first (by omega)
    exact ⟨Q, h3Q, hQ3, heq_back, t_first, fun j hj =>
      ⟨(hB1_arr j hj).1, (ht_first j hj).1, (ht_first j hj).2, hB1_mod6 hL h3Q j hj⟩⟩
  · -- Multiplicity bound B4
    refine theorem_lift_multiplicity (S := S) z _ fun p hp => ?_
    rw [Finset.mem_filter] at hp
    have hpP := hp.1
    rw [Finset.mem_filter, Finset.mem_product] at hpP
    exact ⟨hpP.1.2, backOffset_le_of_realBackOffset_le hpP.1.2 hpP.2.1, hp.2⟩

/-! ============================================================================================
## SECTION 3 — ITERATED BASIN-DENSITY CHAIN (`D1–D2`: `π_Collatz(X) ≥ X · exp(-C (ln ln X)²)`)
============================================================================================ -/

/-- **Headline Theorem 6 (`DensityChain` D1 — One-Lift Dyadic Density Transfer):**
From any subset `A ⊆ (N/2, N]` of integers coprime to `3` in `Basin(1)` with `4 * (101 h²)^D ≤ N`
(`h ≥ h₀`), lifts to a new dyadic window `(N'/2, N']` (`(2^S / 3^m) * N / 4 ≤ N' ≤ (2^S / 3^m) * N`,
`m = 101 h²`, `9m ≤ 5S ≤ 15m`) with a subset `B ⊆ (N'/2, N']` of integers coprime to `3` in
`Basin(1)` satisfying `c * |A| / N ≤ m^(D + 1) * |B| / N'`. -/
theorem theorem_basin_density_lift_step :
    ∃ (c : ℝ) (D h₀ : ℕ), 0 < c ∧ 1 ≤ D ∧ 2 ≤ h₀ ∧
      ∀ h : ℕ, h₀ ≤ h → ∀ N : ℕ, 4 * (101 * h ^ 2) ^ D ≤ N →
      ∀ A : Finset ℕ, (∀ x ∈ A, N / 2 < x ∧ x ≤ N ∧ ¬ 3 ∣ x ∧ ∃ t, Collatz.iter t x = 1) →
        ∃ (S N' : ℕ) (B : Finset ℕ),
          9 * (101 * h ^ 2) ≤ 5 * S ∧ S ≤ 3 * (101 * h ^ 2) ∧
          2 ^ S * N ≤ 4 * 3 ^ (101 * h ^ 2) * N' ∧ 3 ^ (101 * h ^ 2) * N' ≤ 2 ^ S * N ∧
          (∀ n ∈ B, N' / 2 < n ∧ n ≤ N' ∧ ¬ 3 ∣ n ∧ ∃ t, Collatz.iter t n = 1) ∧
          c * (A.card : ℝ) / (N : ℝ) ≤
            ((101 * h ^ 2 : ℕ) : ℝ) ^ (D + 1) * (B.card : ℝ) / (N' : ℝ) := by
  obtain ⟨β₀, hβ₀, D, h₀, hD1, hh₀2, hB3⟩ := theorem_exists_shell_with_top_residue
  refine ⟨β₀ / 96, D, h₀, by positivity, hD1, hh₀2, fun h hh N hN A hA => ?_⟩
  set m : ℕ := 101 * h ^ 2
  have hm1 : 1 ≤ m := by dsimp only [m]; nlinarith
  have h1_sqrt : (1 : ℝ) ≤ Real.sqrt ((m : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm1)
  obtain ⟨S, hS_lo, hS_hi, hS_card⟩ := hB3 h hh 1 h1_sqrt (1 : ZMod (3 ^ (m + 1))) A
    (fun x hx => (hA x hx).2.2.1)
  set P : Finset (ℕ × List ℕ) :=
    (A ×ˢ wordShell m S).filter (fun p =>
      realBackOffset p.2 ≤ ((m : ℕ) : ℝ) ^ D ∧
      backPoint (m + 1) p.2 =
        (p.1 : ZMod _) - 3 ^ m * (1 : ZMod _) * ((2 : ZMod _)⁻¹) ^ S)
  have h3m_lt_2S : 3 ^ m < 2 ^ S := three_pow_lt_two_pow_of_shell hm1 hS_lo
  have hN_ge4 : 4 ≤ N := by
    have : 1 ≤ m ^ D := one_le_pow₀ hm1
    omega
  set N_hi : ℕ := (2 ^ S * N) / 3 ^ m
  set N_lo : ℕ := N_hi / 2
  have hNhi_ge4 : 4 ≤ N_hi := by
    dsimp only [N_hi]
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    calc
      4 * 3 ^ m ≤ N * 2 ^ S := Nat.mul_le_mul hN_ge4 h3m_lt_2S.le
      _ = 2 ^ S * N := mul_comm _ _
  have hNhi_bounds : 2 ^ S * N ≤ 4 * 3 ^ m * N_hi ∧ 3 ^ m * N_hi ≤ 2 ^ S * N := by
    refine ⟨?_, Nat.mul_div_le (2 ^ S * N) (3 ^ m)⟩
    have hlt : 2 ^ S * N < 3 ^ m * (N_hi + 1) := by
      have := Nat.lt_mul_div_succ (2 ^ S * N) (by positivity : 0 < 3 ^ m)
      dsimp only [N_hi]; linarith
    have h1 : N_hi + 1 ≤ 4 * N_hi := by omega
    have h2 : 3 ^ m * (N_hi + 1) ≤ 4 * 3 ^ m * N_hi := by
      calc 3 ^ m * (N_hi + 1) ≤ 3 ^ m * (4 * N_hi) := Nat.mul_le_mul_left _ h1
        _ = 4 * 3 ^ m * N_hi := by ring
    omega
  have hNlo_bounds : 2 ^ S * N ≤ 4 * 3 ^ m * N_lo ∧ 3 ^ m * N_lo ≤ 2 ^ S * N := by
    have hle : N_lo ≤ N_hi := Nat.div_le_self N_hi 2
    refine ⟨?_, le_trans (Nat.mul_le_mul_left _ hle) hNhi_bounds.2⟩
    have hlt : 2 ^ S * N < 3 ^ m * (N_hi + 1) := by
      have := Nat.lt_mul_div_succ (2 ^ S * N) (by positivity : 0 < 3 ^ m)
      dsimp only [N_hi]; linarith
    have h4lo : N_hi + 1 ≤ 4 * N_lo := by dsimp only [N_lo]; omega
    nlinarith
  -- Map each p ∈ P to its lifted target n(p) = (2^S * p.1 - backOffset p.2) / 3^m
  let liftVal : ℕ × List ℕ → ℕ := fun p => (2 ^ S * p.1 - backOffset p.2) / 3 ^ m
  have hP_prop : ∀ p ∈ P,
      3 ^ m * liftVal p + backOffset p.2 = 2 ^ S * p.1 ∧
      N_lo / 2 < liftVal p ∧ liftVal p ≤ N_hi ∧
      ¬ 3 ∣ liftVal p ∧ ∃ t, Collatz.iter t (liftVal p) = 1 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hxA, hw⟩, hbo_r, hbp⟩
    have hbo : backOffset p.2 ≤ m ^ D * 2 ^ S := backOffset_le_of_realBackOffset_le hw hbo_r
    rcases hA p.1 hxA with ⟨hx_lo, hx_hi, _, hx_basin⟩
    have h4diff : 2 ^ S * N < 4 * (2 ^ S * p.1 - backOffset p.2) := by
      have h4x : 2 * N + 2 ≤ 4 * p.1 := by omega
      have hsub_le : 4 * (m ^ D * 2 ^ S) ≤ 2 ^ S * N := by
        calc 4 * (m ^ D * 2 ^ S) = 2 ^ S * (4 * m ^ D) := by ring
          _ ≤ 2 ^ S * N := Nat.mul_le_mul_left _ hN
      have h2Sp : backOffset p.2 ≤ 2 ^ S * p.1 := by
        have : m ^ D ≤ p.1 := by omega
        calc backOffset p.2 ≤ m ^ D * 2 ^ S := hbo
          _ = 2 ^ S * m ^ D := by ring
          _ ≤ 2 ^ S * p.1 := Nat.mul_le_mul_left _ this
      have hmul4 : 4 * (2 ^ S * p.1) ≥ 2 ^ S * (2 * N + 2) := by
        calc 4 * (2 ^ S * p.1) = 2 ^ S * (4 * p.1) := by ring
          _ ≥ 2 ^ S * (2 * N + 2) := Nat.mul_le_mul_left _ h4x
      have hdist : 2 ^ S * (2 * N + 2) = 2 * (2 ^ S * N) + 2 * 2 ^ S := by ring
      have h2S_pos : 0 < 2 ^ S := by positivity
      omega
    have h3m_add_lt : 3 ^ m + backOffset p.2 ≤ 2 ^ S * p.1 := by
      have h1 : 4 * 3 ^ m < 2 ^ S * N := by nlinarith
      omega
    have hsum_w : p.2.sum = S := (mem_wordShell.mp hw).2.2
    have hmod_eq : ((3 ^ m + backOffset p.2 : ℕ) : ZMod (3 ^ (m + 1))) =
        ((2 ^ S * p.1 : ℕ) : ZMod (3 ^ (m + 1))) := by
      have hmul := congrArg ((2 : ZMod (3 ^ (m + 1))) ^ S * ·) hbp
      have hbo_z : (2 : ZMod (3 ^ (m + 1))) ^ S * backPoint (m + 1) p.2 =
          (backOffset p.2 : ZMod (3 ^ (m + 1))) := by
        rw [← hsum_w]; exact two_pow_mul_backPoint (m + 1) p.2
      have hcancel : (2 : ZMod (3 ^ (m + 1))) ^ S * ((2 : ZMod (3 ^ (m + 1)))⁻¹) ^ S = 1 := by
        rw [← mul_pow, Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence.two_mul_inv_zmod_three_pow,
            one_pow]
      rw [hbo_z, mul_sub] at hmul
      have hrhs_simp : (2 : ZMod (3 ^ (m + 1))) ^ S *
          (3 ^ m * (1 : ZMod (3 ^ (m + 1))) * ((2 : ZMod (3 ^ (m + 1)))⁻¹) ^ S) =
          3 ^ m := by
        calc
          _ = 3 ^ m * ((2 : ZMod (3 ^ (m + 1))) ^ S * ((2 : ZMod (3 ^ (m + 1)))⁻¹) ^ S) := by ring
          _ = 3 ^ m := by rw [hcancel, mul_one]
      rw [hrhs_simp] at hmul
      push_cast
      linear_combination hmul
    have hdvd : 3 ^ (m + 1) ∣ (2 ^ S * p.1 - (3 ^ m + backOffset p.2)) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h3m_add_lt, hmod_eq, sub_self]
    rcases hdvd with ⟨q, hq⟩
    have hdiff_eq : 2 ^ S * p.1 - backOffset p.2 = 3 ^ m * (3 * q + 1) := by
      have hpow : 3 ^ (m + 1) * q = 3 ^ m * (3 * q) := by rw [pow_succ]; ring
      have hdist : 3 ^ m * (3 * q + 1) = 3 ^ m * (3 * q) + 3 ^ m := by ring
      omega
    have hval_eq : liftVal p = 3 * q + 1 := by
      dsimp only [liftVal]
      rw [hdiff_eq, Nat.mul_div_cancel_left _ (by positivity)]
    have heq_back : 3 ^ m * liftVal p + backOffset p.2 = 2 ^ S * p.1 := by
      rw [hval_eq]; omega
    have hlo_n : N_lo / 2 < liftVal p := by
      have h1 : 4 * (3 ^ m * liftVal p) > 2 ^ S * N := by rw [hval_eq, ← hdiff_eq]; exact h4diff
      have h2 : 3 ^ m * N_hi ≤ 2 ^ S * N := hNhi_bounds.2
      have h3 : N_hi < 4 * liftVal p := by nlinarith
      have h4 : 4 * (N_lo / 2) ≤ N_hi := by dsimp only [N_lo]; omega
      omega
    have hhi_n : liftVal p ≤ N_hi := by
      dsimp only [N_hi]
      apply Nat.le_div_iff_mul_le (by positivity) |>.mpr
      have : 3 ^ m * liftVal p ≤ 2 ^ S * p.1 := by omega
      exact le_trans (by rw [mul_comm]; exact this) (Nat.mul_le_mul_left _ hx_hi)
    have hnot3 : ¬ 3 ∣ liftVal p := by rw [hval_eq]; omega
    have hreach : ∃ t, Collatz.iter t (liftVal p) = 1 := by
      have hstep : Collatz.iter (S + m) (liftVal p) = p.1 :=
        collatz_iter_of_wordShell_backward hw (by rw [hval_eq]; omega) (by omega) heq_back
      rcases hx_basin with ⟨t₀, ht₀⟩
      exact ⟨(S + m) + t₀, by rw [iter_add_w294, hstep, ht₀]⟩
    exact ⟨heq_back, hlo_n, hhi_n, hnot3, hreach⟩
  -- Image B_all = P.image liftVal, partitioned into B_lo (≤ N_lo) and B_hi (> N_lo)
  set B_all : Finset ℕ := P.image liftVal
  set B_lo : Finset ℕ := B_all.filter (fun n => n ≤ N_lo)
  set B_hi : Finset ℕ := B_all.filter (fun n => ¬ n ≤ N_lo)
  have hP_le_Ball : P.card ≤ (2 * m ^ D) * B_all.card := by
    have hfiber : P.card = ∑ z ∈ B_all, (P.filter (fun p => liftVal p = z)).card :=
      Finset.card_eq_sum_card_image liftVal P
    rw [hfiber]
    calc
      ∑ z ∈ B_all, (P.filter (fun p => liftVal p = z)).card
          ≤ ∑ _z ∈ B_all, (2 * m ^ D) := by
            refine Finset.sum_le_sum fun z _ => ?_
            have hmult : (P.filter (fun p => liftVal p = z)).card ≤ m ^ D + 1 := by
              refine theorem_lift_multiplicity (S := S) z _ fun p hp => ?_
              rw [Finset.mem_filter] at hp
              have hpp := hP_prop p hp.1
              have hpP := hp.1
              rw [Finset.mem_filter, Finset.mem_product] at hpP
              exact ⟨hpP.1.2, backOffset_le_of_realBackOffset_le hpP.1.2 hpP.2.1,
                by rw [← hp.2]; exact hpp.1⟩
            have hmD1 : 1 ≤ m ^ D := one_le_pow₀ hm1
            omega
      _ = (2 * m ^ D) * B_all.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hpart : B_lo.card + B_hi.card = B_all.card :=
    Finset.card_filter_add_card_filter_not (s := B_all) (fun n => n ≤ N_lo)
  -- Helper to finish once (N', B) is chosen with B_all.card ≤ 2 * B.card
  have hfinish : ∀ (N' : ℕ) (B : Finset ℕ),
      2 ^ S * N ≤ 4 * 3 ^ m * N' → 3 ^ m * N' ≤ 2 ^ S * N →
      (∀ n ∈ B, N' / 2 < n ∧ n ≤ N' ∧ ¬ 3 ∣ n ∧ ∃ t, Collatz.iter t n = 1) →
      B_all.card ≤ 2 * B.card →
      ∃ (S' N'' : ℕ) (B' : Finset ℕ),
        9 * m ≤ 5 * S' ∧ S' ≤ 3 * m ∧
        2 ^ S' * N ≤ 4 * 3 ^ m * N'' ∧ 3 ^ m * N'' ≤ 2 ^ S' * N ∧
        (∀ n ∈ B', N'' / 2 < n ∧ n ≤ N'' ∧ ¬ 3 ∣ n ∧ ∃ t, Collatz.iter t n = 1) ∧
        (β₀ / 96) * (A.card : ℝ) / (N : ℝ) ≤
          ((m : ℕ) : ℝ) ^ (D + 1) * (B'.card : ℝ) / (N'' : ℝ) := by
    intro N' B hN'_lo hN'_hi hB_prop hB_half
    refine ⟨S, N', B, hS_lo, hS_hi, hN'_lo, hN'_hi, hB_prop, ?_⟩
    have hP_le_4B : (P.card : ℝ) ≤ 4 * ((m : ℕ) : ℝ) ^ D * (B.card : ℝ) := by
      have hnat : P.card ≤ 4 * m ^ D * B.card := by
        calc P.card ≤ (2 * m ^ D) * B_all.card := hP_le_Ball
          _ ≤ (2 * m ^ D) * (2 * B.card) := Nat.mul_le_mul_left _ hB_half
          _ = 4 * m ^ D * B.card := by ring
      exact_mod_cast hnat
    have hmain_r : β₀ / (8 * (m : ℝ)) * (2 : ℝ) ^ S * (A.card : ℝ) ≤
        (3 : ℝ) ^ (m + 1) * (4 * ((m : ℕ) : ℝ) ^ D * (B.card : ℝ)) :=
      le_trans hS_card (mul_le_mul_of_nonneg_left hP_le_4B (by positivity))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN'_pos : (0 : ℝ) < (N' : ℝ) := by
      have hpos : 0 < 4 * 3 ^ m * N' := lt_of_lt_of_le (by positivity) hN'_lo
      have : 0 < N' := by
        by_contra h0
        have hN'0 : N' = 0 := by omega
        rw [hN'0, mul_zero] at hpos; omega
      exact_mod_cast this
    have h3N'_le : (3 : ℝ) ^ m * (N' : ℝ) ≤ (2 : ℝ) ^ S * (N : ℝ) := by exact_mod_cast hN'_hi
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have h2SN_pos : (0 : ℝ) < (2 : ℝ) ^ S * (N : ℝ) := by positivity
    -- Clear denominators: show (β₀/96) * A.card * N' ≤ m^(D+1) * B.card * N
    rw [div_le_div_iff₀ hN_pos hN'_pos]
    have hstep1 : (β₀ / 96) * (A.card : ℝ) * ((2 : ℝ) ^ S * (N : ℝ)) ≤
        ((m : ℕ) : ℝ) ^ (D + 1) * (B.card : ℝ) * ((3 : ℝ) ^ m * (N : ℝ)) := by
      have h12 : (β₀ / 96) * (2 : ℝ) ^ S * (A.card : ℝ) ≤
          (3 : ℝ) ^ m * ((m : ℕ) : ℝ) ^ (D + 1) * (B.card : ℝ) := by
        have hmul_m := mul_le_mul_of_nonneg_right hmain_r hm_pos_r.le
        have hlhs : β₀ / (8 * (m : ℝ)) * (2 : ℝ) ^ S * (A.card : ℝ) * (m : ℝ) =
            12 * ((β₀ / 96) * (2 : ℝ) ^ S * (A.card : ℝ)) := by field_simp; ring
        have hrhs : (3 : ℝ) ^ (m + 1) * (4 * ((m : ℕ) : ℝ) ^ D * (B.card : ℝ)) * (m : ℝ) =
            12 * ((3 : ℝ) ^ m * ((m : ℕ) : ℝ) ^ (D + 1) * (B.card : ℝ)) := by
          rw [pow_succ, pow_succ]; ring
        linarith
      nlinarith
    have hstep2 : (β₀ / 96) * (A.card : ℝ) * ((3 : ℝ) ^ m * (N' : ℝ)) ≤
        ((m : ℕ) : ℝ) ^ (D + 1) * (B.card : ℝ) * ((3 : ℝ) ^ m * (N : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_left h3N'_le (by positivity)) hstep1
    have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    nlinarith
  by_cases hcmp : B_hi.card ≤ B_lo.card
  · refine hfinish N_lo B_lo hNlo_bounds.1 hNlo_bounds.2 (fun n hn => ?_) (by omega)
    rw [Finset.mem_filter, Finset.mem_image] at hn
    rcases hn with ⟨⟨p, hp, rfl⟩, hle⟩
    rcases hP_prop p hp with ⟨_, hlo, _, hnot3, hreach⟩
    exact ⟨hlo, hle, hnot3, hreach⟩
  · refine hfinish N_hi B_hi hNhi_bounds.1 hNhi_bounds.2 (fun n hn => ?_) (by omega)
    rw [Finset.mem_filter, Finset.mem_image] at hn
    rcases hn with ⟨⟨p, hp, rfl⟩, hgt⟩
    rcases hP_prop p hp with ⟨_, _, hhi, hnot3, hreach⟩
    exact ⟨by dsimp only [N_lo] at hgt; omega, hhi, hnot3, hreach⟩

private lemma four_pow_reaches_one (i : ℕ) : Collatz.iter (2 * i) (4 ^ i) = 1 := by
  induction i with
  | zero => simp [Collatz.iter]
  | succ i ih =>
    have h2 : Collatz.iter 2 (4 ^ (i + 1)) = 4 ^ i := by
      have h4 : 4 ^ (i + 1) = 4 * 4 ^ i := by rw [pow_succ']
      have he1 : (4 * 4 ^ i) % 2 = 0 := by omega
      have he2 : (2 * 4 ^ i) % 2 = 0 := by omega
      rw [h4]
      simp [Collatz.iter, Collatz.step, he1, he2, show 4 * 4 ^ i / 2 = 2 * 4 ^ i by omega,
        show 2 * 4 ^ i / 2 = 4 ^ i by omega]
    rw [show 2 * (i + 1) = 2 + 2 * i by omega, iter_add_w294, h2, ih]

private lemma not_three_dvd_four_pow (i : ℕ) : ¬ 3 ∣ 4 ^ i := by
  intro hd
  have h1 : 3 ∣ 4 := Nat.prime_three.dvd_of_dvd_pow hd
  omega

private lemma sixteen_mul_pow_le_two_pow (D : ℕ) :
    ∃ M : ℕ, ∀ g : ℕ, M ≤ g → 16 * g ^ D ≤ 2 ^ g := by
  refine ⟨(2 * D + 1) * (4 * D + 8), fun g hg => ?_⟩
  set q : ℕ := g / (2 * D + 1)
  have hq_ge : 4 * D + 8 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hg_lt : g < (2 * D + 1) * (q + 1) := Nat.lt_mul_div_succ g (by omega)
  have hq_2q : q < 2 ^ q := Nat.lt_two_pow_self
  have hg_le_sq : g ≤ (2 ^ q) ^ 2 := by
    have h1 : g ≤ (4 * D + 2) * q := by nlinarith
    have h2 : 4 * D + 2 ≤ 2 ^ q := by omega
    calc
      g ≤ (4 * D + 2) * q := h1
      _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul h2 hq_2q.le
      _ = (2 ^ q) ^ 2 := by ring
  have h16 : 16 ≤ 2 ^ q := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    16 * g ^ D ≤ 2 ^ q * ((2 ^ q) ^ 2) ^ D := Nat.mul_le_mul h16 (Nat.pow_le_pow_left hg_le_sq D)
    _ = 2 ^ ((2 * D + 1) * q) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le g (2 * D + 1))

private lemma two_pow_shell_le_three_pow_mul_two_pow {m S : ℕ} (hS : S ≤ 3 * m) :
    2 ^ S ≤ 3 ^ m * 2 ^ (2 * m) := by
  have hsq : (2 ^ S) ^ 2 ≤ (3 ^ m * 2 ^ (2 * m)) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    have h1 : 2 ^ (S * 2) ≤ 2 ^ (6 * m) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (6 * m) = 64 ^ m := by rw [pow_mul]; norm_num
    have h3 : 3 ^ (m * 2) * 2 ^ (2 * m * 2) = 144 ^ m := by
      rw [show m * 2 = 2 * m by ring, show 2 * m * 2 = 4 * m by ring, pow_mul, pow_mul, ← mul_pow]
      norm_num
    have h4 : 64 ^ m ≤ 144 ^ m := Nat.pow_le_pow_left (by norm_num) m
    linarith
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq

private lemma two_pow_fifth_mul_three_pow_le {m S : ℕ} (hS : 9 * m ≤ 5 * S) :
    2 ^ (m / 5) * 3 ^ m ≤ 2 ^ S := by
  have hpow5 : (2 ^ (m / 5) * 3 ^ m) ^ 5 ≤ (2 ^ S) ^ 5 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    have h5m : m / 5 * 5 ≤ m := Nat.div_mul_le_self m 5
    have h1 : 2 ^ (m / 5 * 5) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h5m
    have h2 : 2 ^ m * 3 ^ (m * 5) = 486 ^ m := by
      rw [show m * 5 = 5 * m by ring, pow_mul, ← mul_pow]; norm_num
    have h3 : 2 ^ (9 * m) = 512 ^ m := by rw [pow_mul]; norm_num
    have h4 : 486 ^ m ≤ 512 ^ m := Nat.pow_le_pow_left (by norm_num) m
    have h5 : 2 ^ (9 * m) ≤ 2 ^ (S * 5) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      2 ^ (m / 5 * 5) * 3 ^ (m * 5) ≤ 2 ^ m * 3 ^ (m * 5) := Nat.mul_le_mul_right _ h1
      _ = 486 ^ m := h2
      _ ≤ 512 ^ m := h4
      _ = 2 ^ (9 * m) := h3.symm
      _ ≤ 2 ^ (S * 5) := h5
  exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (Nat.zero_le _) hpow5

/-- **Headline Theorem 7 (`DensityChain` D2 — Unconditional `π_Collatz(X) ≥ X · exp(-C (ln ln X)²)` on Frozen `Collatz.iter`):**
Iterating `D1` via strong induction on the dyadic gap `G = ⌊log₂(X / N)⌋` from a single explicit
power-of-4 seed `{4^i}` proves unconditionally that there exist `C > 0` and `X₀ ≥ 16` such that
for ALL `X ≥ X₀`,
`X · exp(-C · (ln ln X)²) ≤ #{n ∈ [1, X] : ∃ t, Collatz.iter t n = 1}`.
This strictly supersedes Wave 288A Theorem 3 Tier 2 (`X · exp(-C₁ exp(C₂ √(ln ln X)))`). -/
theorem theorem_basin_one_density_exp_loglog_sq :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (X : ℝ) * Real.exp (-C * (Real.log (Real.log (X : ℝ))) ^ 2) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ t, Collatz.iter t n = 1)).card : ℝ) := by
  obtain ⟨c_raw, D, h₀, hc_raw, hD1, hh₀2, hD1_step⟩ := theorem_basin_density_lift_step
  set c : ℝ := min c_raw 1
  have hc_pos : 0 < c := lt_min hc_raw zero_lt_one
  have hc_le1 : c ≤ 1 := min_le_right _ _
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ratio_pos : (0 : ℝ) < Real.log (80 / 79 : ℝ) := Real.log_pos (by norm_num)
  set h_min : ℕ := max h₀ 10
  set G_star : ℕ := max 1000 (1010 * (h_min + 1) ^ 2)
  set K_ind : ℝ :=
    max ((G_star : ℝ) / Real.log 2)
      ((Real.log (1 / c) / Real.log 2 + ((D + 1 : ℕ) : ℝ)) / Real.log (80 / 79 : ℝ)) + 1
  have hK_pos : 0 < K_ind := by
    have : 0 ≤ max ((G_star : ℝ) / Real.log 2)
        ((Real.log (1 / c) / Real.log 2 + ((D + 1 : ℕ) : ℝ)) / Real.log (80 / 79 : ℝ)) :=
      le_trans (by positivity) (le_max_left _ _)
    linarith
  -- Core strong induction on dyadic gap G = ⌊log₂(X / N)⌋
  have hind : ∀ G : ℕ, ∀ (N X : ℕ) (A : Finset ℕ),
      1 ≤ N → 4 * G ^ D ≤ N → N * 2 ^ G ≤ X → X < N * 2 ^ (G + 1) →
      (∀ x ∈ A, N / 2 < x ∧ x ≤ N ∧ ¬ 3 ∣ x ∧ ∃ t, Collatz.iter t x = 1) →
      ((A.card : ℝ) / (N : ℝ)) * (X : ℝ) * Real.exp (-K_ind * (Real.log ((G : ℝ) + 2)) ^ 2) ≤
        (((Finset.Icc 1 X).filter (fun n => ∃ t, Collatz.iter t n = 1)).card : ℝ) := by
    intro G
    induction G using Nat.strong_induction_on with
    | ind G ih =>
      intro N X A hN1 hNG hNX_lo hNX_hi hA
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      by_cases hG_small : G < G_star
      · -- Base case: G < G_star ⇒ A ⊆ Basin ∩ [1, X] and X ≤ N * 2^G_star
        have hsub : A ⊆ (Finset.Icc 1 X).filter (fun n => ∃ t, Collatz.iter t n = 1) := by
          intro x hx
          rcases hA x hx with ⟨hx_lo, hx_hi, _, hx_bas⟩
          rw [Finset.mem_filter, Finset.mem_Icc]
          have hNX : N ≤ X := le_trans (Nat.le_mul_of_pos_right N (by positivity)) hNX_lo
          exact ⟨⟨by omega, le_trans hx_hi hNX⟩, hx_bas⟩
        have hcard_le : (A.card : ℝ) ≤
            (((Finset.Icc 1 X).filter (fun n => ∃ t, Collatz.iter t n = 1)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hX_le : (X : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ G_star := by
          have hnat : X ≤ N * 2 ^ G_star :=
            le_trans hNX_hi.le (Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by decide) (by omega)))
          exact_mod_cast hnat
        have hlogG_ge : Real.log 2 ≤ Real.log ((G : ℝ) + 2) :=
          Real.log_le_log (by norm_num) (by linarith)
        have hexp_le : Real.exp (-K_ind * (Real.log ((G : ℝ) + 2)) ^ 2) ≤ ((2 : ℝ) ^ G_star)⁻¹ := by
          have hK_ge : (G_star : ℝ) / Real.log 2 ≤ K_ind := by
            have := le_max_left ((G_star : ℝ) / Real.log 2)
              ((Real.log (1 / c) / Real.log 2 + ((D + 1 : ℕ) : ℝ)) / Real.log (80 / 79 : ℝ))
            linarith
          have h1 : (G_star : ℝ) * Real.log 2 ≤ K_ind * (Real.log ((G : ℝ) + 2)) ^ 2 := by
            have hsq : (Real.log 2) ^ 2 ≤ (Real.log ((G : ℝ) + 2)) ^ 2 :=
              sq_le_sq' (by linarith) hlogG_ge
            calc
              (G_star : ℝ) * Real.log 2 = ((G_star : ℝ) / Real.log 2) * (Real.log 2) ^ 2 := by
                rw [sq, ← mul_assoc, div_mul_cancel₀ _ hlog2_pos.ne']
              _ ≤ K_ind * (Real.log 2) ^ 2 := mul_le_mul_of_nonneg_right hK_ge (by positivity)
              _ ≤ K_ind * (Real.log ((G : ℝ) + 2)) ^ 2 := mul_le_mul_of_nonneg_left hsq hK_pos.le
          have h2 : ((2 : ℝ) ^ G_star)⁻¹ = Real.exp (-(G_star : ℝ) * Real.log 2) := by
            rw [show -(G_star : ℝ) * Real.log 2 = -(Real.log 2 * (G_star : ℝ)) by ring,
                Real.exp_neg, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
          rw [h2]
          exact Real.exp_le_exp.mpr (by linarith)
        calc
          ((A.card : ℝ) / (N : ℝ)) * (X : ℝ) * Real.exp (-K_ind * (Real.log ((G : ℝ) + 2)) ^ 2)
              ≤ ((A.card : ℝ) / (N : ℝ)) * ((N : ℝ) * (2 : ℝ) ^ G_star) * ((2 : ℝ) ^ G_star)⁻¹ := by
                have h1 := mul_le_mul_of_nonneg_left hX_le (by positivity : 0 ≤ (A.card : ℝ) / (N : ℝ))
                exact mul_le_mul h1 hexp_le (by positivity) (by positivity)
          _ = (A.card : ℝ) := by
                have h2G_ne : (2 : ℝ) ^ G_star ≠ 0 := by positivity
                rw [mul_assoc, mul_assoc, mul_inv_cancel₀ h2G_ne, mul_one, div_mul_cancel₀ _ hN_pos.ne']
          _ ≤ _ := hcard_le
      · -- Inductive step: G ≥ G_star
        have hG_ge : G_star ≤ G := Nat.le_of_not_lt hG_small
        set h : ℕ := Nat.sqrt (G / 202)
        have hh_ge_min : h_min + 1 ≤ h := by
          dsimp only [h]
          apply Nat.le_sqrt.mpr
          have hG_m : 1010 * (h_min + 1) ^ 2 ≤ G := le_trans (le_max_right _ _) hG_ge
          have hdiv : 5 * (h_min + 1) ^ 2 ≤ G / 202 :=
            (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
          have hsq_eq : (h_min + 1) * (h_min + 1) = (h_min + 1) ^ 2 := by ring
          omega
        have hh_ge_h0 : h₀ ≤ h := le_trans (le_max_left h₀ 10) (by omega)
        have hh_ge_10 : 10 ≤ h := le_trans (le_max_right h₀ 10) (by omega)
        set m : ℕ := 101 * h ^ 2
        have hm_le_half : 2 * m ≤ G := by
          have hsq : h ^ 2 ≤ G / 202 := by simpa [sq] using Nat.sqrt_le (G / 202)
          have hmul : 202 * (G / 202) ≤ G := Nat.mul_div_le G 202
          dsimp only [m]; omega
        have hm_ge_quarter : G ≤ 4 * m := by
          have hlt : G / 202 < (h + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (G / 202)
          have hG_le : G ≤ 202 * (G / 202) + 201 := by
            have := Nat.div_add_mod G 202
            have := Nat.mod_lt G (by norm_num : 0 < 202)
            omega
          have hsq_gap : 100 * (h + 1) ^ 2 ≤ 121 * h ^ 2 := by
            have h1 : 100 * (h + 1) ^ 2 = 100 * h ^ 2 + 200 * h + 100 := by ring
            have h2 : 10 * h ≤ h ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right h hh_ge_10
            omega
          have hG1000 : 1000 ≤ G := le_trans (le_max_left _ _) hG_ge
          dsimp only [m]
          have h202 : G ≤ 202 * ((h + 1) ^ 2 - 1) + 201 := by omega
          have hsub : 202 * ((h + 1) ^ 2 - 1) + 201 ≤ 202 * (h + 1) ^ 2 := by omega
          omega
        have h4mD_le_N : 4 * m ^ D ≤ N :=
          le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega : m ≤ G) D)) hNG
        obtain ⟨S, N', B, hS_lo, hS_hi, hN'_lo, hN'_hi, hB, hdens⟩ :=
          hD1_step h hh_ge_h0 N h4mD_le_N A hA
        have hm_ge10 : 10 ≤ m := by
          have h100 : 100 ≤ h ^ 2 := by rw [sq]; exact Nat.mul_le_mul hh_ge_10 hh_ge_10
          dsimp only [m]; omega
        -- Lower bound on growth: 2^(m / 5) * N ≤ 4 * N'
        have hgrowth_lo : 2 ^ (m / 5) * N ≤ 4 * N' := by
          have h1 := two_pow_fifth_mul_three_pow_le hS_lo
          have h2 : 3 ^ m * (2 ^ (m / 5) * N) ≤ 3 ^ m * (4 * N') := by
            calc
              3 ^ m * (2 ^ (m / 5) * N) = (2 ^ (m / 5) * 3 ^ m) * N := by ring
              _ ≤ 2 ^ S * N := Nat.mul_le_mul_right N h1
              _ ≤ 4 * 3 ^ m * N' := hN'_lo
              _ = 3 ^ m * (4 * N') := by ring
          exact le_of_mul_le_mul_left h2 (by positivity : 0 < 3 ^ m)
        -- N ≤ N' (since m / 5 ≥ 2 ⇒ 4 * N ≤ 2^(m/5) * N ≤ 4 * N')
        have hN_le_N' : N ≤ N' := by
          have h4 : 4 ≤ 2 ^ (m / 5) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (m / 5) := Nat.pow_le_pow_right (by decide) (by omega)
          have h4N : 4 * N ≤ 4 * N' := le_trans (Nat.mul_le_mul_right N h4) hgrowth_lo
          omega
        have hN'1 : 1 ≤ N' := le_trans hN1 hN_le_N'
        -- N' ≤ X (since N' ≤ 2^(2m) * N ≤ 2^G * N ≤ X)
        have hN'_le_X : N' ≤ X := by
          have h1 := two_pow_shell_le_three_pow_mul_two_pow hS_hi
          have h2 : 3 ^ m * N' ≤ 3 ^ m * (2 ^ (2 * m) * N) := by
            calc
              3 ^ m * N' ≤ 2 ^ S * N := hN'_hi
              _ ≤ (3 ^ m * 2 ^ (2 * m)) * N := Nat.mul_le_mul_right N h1
              _ = 3 ^ m * (2 ^ (2 * m) * N) := by ring
          have h3 : N' ≤ 2 ^ (2 * m) * N := le_of_mul_le_mul_left h2 (by positivity : 0 < 3 ^ m)
          have h4 : 2 ^ (2 * m) * N ≤ N * 2 ^ G := by
            rw [mul_comm]
            exact Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by decide) hm_le_half)
          exact le_trans h3 (le_trans h4 hNX_lo)
        -- New dyadic gap G' = Nat.log 2 (X / N')
        set G' : ℕ := Nat.log 2 (X / N')
        have hXN'_pos : 0 < X / N' := Nat.div_pos hN'_le_X hN'1
        have hG'_lo : N' * 2 ^ G' ≤ X := by
          have h1 : 2 ^ G' ≤ X / N' := Nat.pow_log_le_self 2 (by omega)
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hN'1).mp h1
        have hG'_hi : X < N' * 2 ^ (G' + 1) := by
          have h1 : X / N' < 2 ^ (G' + 1) := Nat.lt_pow_succ_log_self (by decide) (X / N')
          have h2 : X < N' * (X / N' + 1) := Nat.lt_mul_div_succ X hN'1
          have h3 : X / N' + 1 ≤ 2 ^ (G' + 1) := by omega
          exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left N' h3)
        -- Contraction: 40 * G' ≤ 39 * G (so G' < G)
        have hG'_bound : m / 5 + G' < G + 3 := by
          have hpow_lt : 2 ^ (m / 5 + G') < 2 ^ (G + 3) := by
            have hmul : N * 2 ^ (m / 5 + G') < N * 2 ^ (G + 3) := by
              calc
                N * 2 ^ (m / 5 + G') = (2 ^ (m / 5) * N) * 2 ^ G' := by rw [pow_add]; ring
                _ ≤ (4 * N') * 2 ^ G' := Nat.mul_le_mul_right _ hgrowth_lo
                _ = 4 * (N' * 2 ^ G') := by ring
                _ ≤ 4 * X := Nat.mul_le_mul_left 4 hG'_lo
                _ < 4 * (N * 2 ^ (G + 1)) := Nat.mul_lt_mul_of_pos_left hNX_hi (by decide)
                _ = N * 2 ^ (G + 3) := by rw [show G + 3 = (G + 1) + 2 by omega, pow_add]; ring
            exact lt_of_mul_lt_mul_left hmul (Nat.zero_le _)
          by_contra hge
          have hle : 2 ^ (G + 3) ≤ 2 ^ (m / 5 + G') := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hG1000 : 1000 ≤ G := le_trans (le_max_left _ _) hG_ge
        have hG'_lt : G' < G := by omega
        have hG'_contr : ((G' : ℝ) + 2) ≤ (79 / 80 : ℝ) * ((G : ℝ) + 2) := by
          have hnat : 80 * (G' + 2) ≤ 79 * (G + 2) := by omega
          have hcast : (80 : ℝ) * ((G' : ℝ) + 2) ≤ 79 * ((G : ℝ) + 2) := by exact_mod_cast hnat
          linarith
        have h4G'D_le_N' : 4 * G' ^ D ≤ N' :=
          le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hG'_lt.le D))
            (le_trans hNG hN_le_N')
        -- Apply strong IH at G' < G
        have hIH := ih G' hG'_lt N' X B hN'1 h4G'D_le_N' hG'_lo hG'_hi hB
        -- Compare log factors
        have hlogG_ge : Real.log 2 ≤ Real.log ((G : ℝ) + 2) :=
          Real.log_le_log (by norm_num) (by linarith)
        have hlogG'_ge : Real.log 2 ≤ Real.log ((G' : ℝ) + 2) :=
          Real.log_le_log (by norm_num) (by linarith)
        have hlog_step : Real.log ((G' : ℝ) + 2) + Real.log (80 / 79 : ℝ) ≤ Real.log ((G : ℝ) + 2) := by
          have hpos1 : (0 : ℝ) < (G' : ℝ) + 2 := by positivity
          have hpos2 : (0 : ℝ) < (80 / 79 : ℝ) := by norm_num
          rw [← Real.log_mul hpos1.ne' hpos2.ne']
          exact Real.log_le_log (by positivity) (by linarith)
        have hsq_diff : Real.log (80 / 79 : ℝ) * Real.log ((G : ℝ) + 2) ≤
            (Real.log ((G : ℝ) + 2)) ^ 2 - (Real.log ((G' : ℝ) + 2)) ^ 2 := by
          have h1 : Real.log (80 / 79 : ℝ) ≤ Real.log ((G : ℝ) + 2) - Real.log ((G' : ℝ) + 2) := by linarith
          have h2 : Real.log ((G : ℝ) + 2) ≤ Real.log ((G : ℝ) + 2) + Real.log ((G' : ℝ) + 2) := by linarith
          have hfac : (Real.log ((G : ℝ) + 2)) ^ 2 - (Real.log ((G' : ℝ) + 2)) ^ 2 =
              (Real.log ((G : ℝ) + 2) - Real.log ((G' : ℝ) + 2)) *
                (Real.log ((G : ℝ) + 2) + Real.log ((G' : ℝ) + 2)) := by ring
          rw [hfac]
          exact mul_le_mul h1 h2 (le_trans hlog2_pos.le hlogG_ge) (le_trans hlog_ratio_pos.le h1)
        have hK_step : Real.log (1 / c) + ((D + 1 : ℕ) : ℝ) * Real.log ((G : ℝ) + 2) ≤
            K_ind * ((Real.log ((G : ℝ) + 2)) ^ 2 - (Real.log ((G' : ℝ) + 2)) ^ 2) := by
          have hK_ge : (Real.log (1 / c) / Real.log 2 + ((D + 1 : ℕ) : ℝ)) / Real.log (80 / 79 : ℝ) ≤ K_ind := by
            have := le_max_right ((G_star : ℝ) / Real.log 2)
              ((Real.log (1 / c) / Real.log 2 + ((D + 1 : ℕ) : ℝ)) / Real.log (80 / 79 : ℝ))
            linarith
          have hlogc_nn : 0 ≤ Real.log (1 / c) := Real.log_nonneg ((one_le_div hc_pos).mpr hc_le1)
          have h1 : Real.log (1 / c) ≤ (Real.log (1 / c) / Real.log 2) * Real.log ((G : ℝ) + 2) := by
            calc
              Real.log (1 / c) = (Real.log (1 / c) / Real.log 2) * Real.log 2 := by field_simp
              _ ≤ (Real.log (1 / c) / Real.log 2) * Real.log ((G : ℝ) + 2) :=
                mul_le_mul_of_nonneg_left hlogG_ge (by positivity)
          have h2 : (Real.log (1 / c) / Real.log 2 + ((D + 1 : ℕ) : ℝ)) * Real.log ((G : ℝ) + 2) ≤
              K_ind * (Real.log (80 / 79 : ℝ) * Real.log ((G : ℝ) + 2)) := by
            have hmul := mul_le_mul_of_nonneg_right hK_ge hlog_ratio_pos.le
            rw [div_mul_cancel₀ _ hlog_ratio_pos.ne'] at hmul
            have := mul_le_mul_of_nonneg_right hmul (le_trans hlog2_pos.le hlogG_ge)
            linarith
          have h3 := mul_le_mul_of_nonneg_left hsq_diff hK_pos.le
          linarith
        have hdens_c : c * (A.card : ℝ) / (N : ℝ) ≤
            ((G : ℝ) + 2) ^ (D + 1) * ((B.card : ℝ) / (N' : ℝ)) := by
          have hc_le : c ≤ c_raw := min_le_left _ _
          have hm_le_G2 : ((m : ℕ) : ℝ) ≤ (G : ℝ) + 2 := by exact_mod_cast (by omega : m ≤ G + 2)
          have h1 : c * (A.card : ℝ) / (N : ℝ) ≤ c_raw * (A.card : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (by positivity)) hN_pos.le
          have h2 : ((m : ℕ) : ℝ) ^ (D + 1) * (B.card : ℝ) / (N' : ℝ) =
              ((m : ℕ) : ℝ) ^ (D + 1) * ((B.card : ℝ) / (N' : ℝ)) := by ring
          have h3 : ((m : ℕ) : ℝ) ^ (D + 1) ≤ ((G : ℝ) + 2) ^ (D + 1) :=
            pow_le_pow_left₀ (by positivity) hm_le_G2 (D + 1)
          calc
            c * (A.card : ℝ) / (N : ℝ) ≤ c_raw * (A.card : ℝ) / (N : ℝ) := h1
            _ ≤ ((m : ℕ) : ℝ) ^ (D + 1) * (B.card : ℝ) / (N' : ℝ) := hdens
            _ = ((m : ℕ) : ℝ) ^ (D + 1) * ((B.card : ℝ) / (N' : ℝ)) := h2
            _ ≤ ((G : ℝ) + 2) ^ (D + 1) * ((B.card : ℝ) / (N' : ℝ)) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
        have hexp_ratio : Real.exp (-K_ind * (Real.log ((G : ℝ) + 2)) ^ 2) ≤
            (c / ((G : ℝ) + 2) ^ (D + 1)) * Real.exp (-K_ind * (Real.log ((G' : ℝ) + 2)) ^ 2) := by
          have hpos_G2 : (0 : ℝ) < (G : ℝ) + 2 := by positivity
          have hc_div_eq : c / ((G : ℝ) + 2) ^ (D + 1) =
              Real.exp (-(Real.log (1 / c) + ((D + 1 : ℕ) : ℝ) * Real.log ((G : ℝ) + 2))) := by
            rw [Real.exp_neg, Real.exp_add, Real.exp_log (by positivity : 0 < 1 / c),
                mul_comm ((D + 1 : ℕ) : ℝ), ← Real.rpow_def_of_pos hpos_G2, Real.rpow_natCast]
            have hc_ne : c ≠ 0 := hc_pos.ne'
            have hG_ne : ((G : ℝ) + 2) ^ (D + 1) ≠ 0 := by positivity
            field_simp
          rw [hc_div_eq, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have hstep_dens : ((A.card : ℝ) / (N : ℝ)) * (c / ((G : ℝ) + 2) ^ (D + 1)) ≤
            (B.card : ℝ) / (N' : ℝ) := by
          have hpos_pow : (0 : ℝ) < ((G : ℝ) + 2) ^ (D + 1) := by positivity
          rw [show ((A.card : ℝ) / (N : ℝ)) * (c / ((G : ℝ) + 2) ^ (D + 1)) =
            (c * (A.card : ℝ) / (N : ℝ)) / ((G : ℝ) + 2) ^ (D + 1) by ring]
          exact (div_le_iff₀' hpos_pow).mpr hdens_c
        calc
          ((A.card : ℝ) / (N : ℝ)) * (X : ℝ) * Real.exp (-K_ind * (Real.log ((G : ℝ) + 2)) ^ 2)
              ≤ ((A.card : ℝ) / (N : ℝ)) * (X : ℝ) *
                  ((c / ((G : ℝ) + 2) ^ (D + 1)) * Real.exp (-K_ind * (Real.log ((G' : ℝ) + 2)) ^ 2)) :=
                mul_le_mul_of_nonneg_left hexp_ratio (by positivity)
          _ = (((A.card : ℝ) / (N : ℝ)) * (c / ((G : ℝ) + 2) ^ (D + 1))) * (X : ℝ) *
                Real.exp (-K_ind * (Real.log ((G' : ℝ) + 2)) ^ 2) := by ring
          _ ≤ ((B.card : ℝ) / (N' : ℝ)) * (X : ℝ) *
                Real.exp (-K_ind * (Real.log ((G' : ℝ) + 2)) ^ 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep_dens (by positivity)) (by positivity)
          _ ≤ _ := hIH
  -- Instantiate from single power-of-4 seed A₀ = {4^i} for all large X ≥ X₀!
  obtain ⟨M_pow, hM_pow⟩ := sixteen_mul_pow_le_two_pow D
  set X₀ : ℕ := max 16 (2 ^ (max M_pow 16))
  set C_final : ℝ := Real.log 16 + 2 * (D : ℝ) + 4 * K_ind + 1
  refine ⟨C_final, X₀, by positivity, le_max_left _ _, fun X hX => ?_⟩
  have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX
  set G₀ : ℕ := Nat.log 2 X
  have hG0_ge : max M_pow 16 ≤ G₀ := by
    have hpow : 2 ^ (max M_pow 16) ≤ X := le_trans (le_max_right _ _) hX
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hpow
  have hG0_geM : M_pow ≤ G₀ := le_trans (le_max_left _ _) hG0_ge
  have hG0_ge16 : 16 ≤ G₀ := le_trans (le_max_right _ _) hG0_ge
  set i₀ : ℕ := Nat.log 4 (4 * G₀ ^ D) + 1
  set N₀ : ℕ := 4 ^ i₀
  have hN0_gt : 4 * G₀ ^ D < N₀ := Nat.lt_pow_succ_log_self (by decide) (4 * G₀ ^ D)
  have hN0_le_16 : N₀ ≤ 16 * G₀ ^ D := by
    dsimp only [N₀, i₀]
    rw [pow_succ]
    have hpos : 4 * G₀ ^ D ≠ 0 := by positivity
    have hle : 4 ^ Nat.log 4 (4 * G₀ ^ D) ≤ 4 * G₀ ^ D := Nat.pow_log_le_self 4 hpos
    linarith
  have hN0_le_X : N₀ ≤ X := by
    have h2G0 : 2 ^ G₀ ≤ X := Nat.pow_log_le_self 2 (by omega)
    exact le_trans hN0_le_16 (le_trans (hM_pow G₀ hG0_geM) h2G0)
  have hN0_pos : 1 ≤ N₀ := one_le_pow₀ (by decide)
  set G : ℕ := Nat.log 2 (X / N₀)
  have hG_le_G0 : G ≤ G₀ := Nat.log_mono_right (Nat.div_le_self X N₀)
  have hG_lo : N₀ * 2 ^ G ≤ X := by
    have h1 : 2 ^ G ≤ X / N₀ := Nat.pow_log_le_self 2 (by have := Nat.div_pos hN0_le_X hN0_pos; omega)
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hN0_pos).mp h1
  have hG_hi : X < N₀ * 2 ^ (G + 1) := by
    have h1 : X / N₀ < 2 ^ (G + 1) := Nat.lt_pow_succ_log_self (by decide) (X / N₀)
    have h2 : X < N₀ * (X / N₀ + 1) := Nat.lt_mul_div_succ X hN0_pos
    exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left N₀ (by omega))
  have h4GD_le_N0 : 4 * G ^ D ≤ N₀ :=
    le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hG_le_G0 D)) hN0_gt.le
  have hA0 : ∀ x ∈ ({N₀} : Finset ℕ), N₀ / 2 < x ∧ x ≤ N₀ ∧ ¬ 3 ∣ x ∧ ∃ t, Collatz.iter t x = 1 := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact ⟨by omega, le_rfl, not_three_dvd_four_pow i₀, ⟨2 * i₀, four_pow_reaches_one i₀⟩⟩
  have hres := hind G N₀ X {N₀} hN0_pos h4GD_le_N0 hG_lo hG_hi hA0
  simp only [Finset.card_singleton, Nat.cast_one] at hres
  refine le_trans ?_ hres
  -- Show X * exp(-C_final * (log (log X))^2) ≤ (1 / N₀) * X * exp(-K_ind * (log (G + 2))^2)
  have hX_r : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h2
    push_cast at h2; linarith
  have hG0_le_2logX : (G₀ : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hpow : (2 : ℝ) ^ G₀ ≤ (X : ℝ) := by exact_mod_cast (Nat.pow_log_le_self 2 (by omega) : 2 ^ G₀ ≤ X)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    nlinarith
  have hlogX_ge_e : Real.exp 1 ≤ Real.log (X : ℝ) := by
    have h2_16 : (2 : ℝ) ^ 16 ≤ (X : ℝ) := by
      have hnat : 2 ^ 16 ≤ X := le_trans (Nat.pow_le_pow_right (by decide) hG0_ge16) (Nat.pow_log_le_self 2 (by omega))
      exact_mod_cast hnat
    have hlog := Real.log_le_log (by positivity) h2_16
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith [Real.exp_one_lt_d9]
  have hloglogX_ge1 : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos 1) hlogX_ge_e
    rwa [Real.log_exp] at this
  have hG2_le_4logX : (G : ℝ) + 2 ≤ 4 * Real.log (X : ℝ) := by
    have hG_r : (G : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG_le_G0
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hlog_4logX : Real.log (4 * Real.log (X : ℝ)) ≤ 2 * Real.log (Real.log (X : ℝ)) := by
    rw [Real.log_mul (by norm_num) (by linarith [Real.exp_pos 1])]
    have hlog4_le : Real.log 4 ≤ Real.log (Real.log (X : ℝ)) := by
      -- Since 2^16 ≤ X, log X ≥ 8 > 4 ⇒ log (log X) ≥ log 4!
      have h2_16 : (2 : ℝ) ^ 16 ≤ (X : ℝ) := by
        have hnat : 2 ^ 16 ≤ X := le_trans (Nat.pow_le_pow_right (by decide) hG0_ge16) (Nat.pow_log_le_self 2 (by omega))
        exact_mod_cast hnat
      have hlog := Real.log_le_log (by positivity) h2_16
      rw [Real.log_pow] at hlog
      push_cast at hlog
      have hlogX_ge4 : (4 : ℝ) ≤ Real.log (X : ℝ) := by linarith
      exact Real.log_le_log (by norm_num) hlogX_ge4
    linarith
  have hlogG2 : Real.log ((G : ℝ) + 2) ≤ 2 * Real.log (Real.log (X : ℝ)) :=
    le_trans (Real.log_le_log (by positivity) hG2_le_4logX) hlog_4logX
  have hlogN0 : Real.log (N₀ : ℝ) ≤ Real.log 16 + 2 * (D : ℝ) * Real.log (Real.log (X : ℝ)) := by
    have h4logX_pos : (0 : ℝ) < 4 * Real.log (X : ℝ) := by linarith [Real.exp_pos 1]
    have hN0_r : (N₀ : ℝ) ≤ 16 * (4 * Real.log (X : ℝ)) ^ D := by
      have h1 : (N₀ : ℝ) ≤ 16 * (G₀ : ℝ) ^ D := by exact_mod_cast hN0_le_16
      have h2 : (G₀ : ℝ) ≤ 4 * Real.log (X : ℝ) := by linarith [Real.exp_pos 1]
      exact le_trans h1 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 D) (by norm_num))
    calc
      Real.log (N₀ : ℝ) ≤ Real.log (16 * (4 * Real.log (X : ℝ)) ^ D) :=
        Real.log_le_log (by exact_mod_cast hN0_pos) hN0_r
      _ = Real.log 16 + (D : ℝ) * Real.log (4 * Real.log (X : ℝ)) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero D h4logX_pos.ne'), Real.log_pow]
      _ ≤ Real.log 16 + (D : ℝ) * (2 * Real.log (Real.log (X : ℝ))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_4logX (Nat.cast_nonneg D))
      _ = Real.log 16 + 2 * (D : ℝ) * Real.log (Real.log (X : ℝ)) := by ring
  have hsq_ll : (1 : ℝ) ≤ (Real.log (Real.log (X : ℝ))) ^ 2 := by nlinarith
  have hll_le_sq : Real.log (Real.log (X : ℝ)) ≤ (Real.log (Real.log (X : ℝ))) ^ 2 := by nlinarith
  have hlogG2_sq : (Real.log ((G : ℝ) + 2)) ^ 2 ≤ 4 * (Real.log (Real.log (X : ℝ))) ^ 2 := by
    have hnn : 0 ≤ Real.log ((G : ℝ) + 2) := Real.log_nonneg (by linarith)
    nlinarith
  have hexp_final : Real.exp (-C_final * (Real.log (Real.log (X : ℝ))) ^ 2) ≤
      (1 / (N₀ : ℝ)) * Real.exp (-K_ind * (Real.log ((G : ℝ) + 2)) ^ 2) := by
    have hinvN0 : (1 / (N₀ : ℝ)) = Real.exp (-Real.log (N₀ : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log (by exact_mod_cast hN0_pos), one_div]
    rw [hinvN0, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlog16_nn : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    have h1 : Real.log (N₀ : ℝ) ≤ (Real.log 16 + 2 * (D : ℝ)) * (Real.log (Real.log (X : ℝ))) ^ 2 := by
      calc
        Real.log (N₀ : ℝ) ≤ Real.log 16 + 2 * (D : ℝ) * Real.log (Real.log (X : ℝ)) := hlogN0
        _ ≤ Real.log 16 * (Real.log (Real.log (X : ℝ))) ^ 2 +
            2 * (D : ℝ) * (Real.log (Real.log (X : ℝ))) ^ 2 := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hll_le_sq (by positivity))
          nlinarith
        _ = (Real.log 16 + 2 * (D : ℝ)) * (Real.log (Real.log (X : ℝ))) ^ 2 := by ring
    have h2 : K_ind * (Real.log ((G : ℝ) + 2)) ^ 2 ≤ 4 * K_ind * (Real.log (Real.log (X : ℝ))) ^ 2 := by
      nlinarith
    dsimp only [C_final]
    nlinarith
  calc
    (X : ℝ) * Real.exp (-C_final * (Real.log (Real.log (X : ℝ))) ^ 2)
        ≤ (X : ℝ) * ((1 / (N₀ : ℝ)) * Real.exp (-K_ind * (Real.log ((G : ℝ) + 2)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_final (by positivity)
    _ = (1 / (N₀ : ℝ)) * (X : ℝ) * Real.exp (-K_ind * (Real.log ((G : ℝ) + 2)) ^ 2) := by ring

end Collatz.Wave294.DensityChainAndTrilinearLiftCore

#print axioms Collatz.Wave294.DensityChainAndTrilinearLiftCore.theorem_trilinear_lift_block_reaches_one
#print axioms Collatz.Wave294.DensityChainAndTrilinearLiftCore.theorem_block_ap_count
#print axioms Collatz.Wave294.DensityChainAndTrilinearLiftCore.theorem_exists_shell_with_top_residue
#print axioms Collatz.Wave294.DensityChainAndTrilinearLiftCore.theorem_lift_multiplicity
#print axioms Collatz.Wave294.DensityChainAndTrilinearLiftCore.theorem_trilinear_lift_core_assembled
#print axioms Collatz.Wave294.DensityChainAndTrilinearLiftCore.theorem_basin_density_lift_step
#print axioms Collatz.Wave294.DensityChainAndTrilinearLiftCore.theorem_basin_one_density_exp_loglog_sq
