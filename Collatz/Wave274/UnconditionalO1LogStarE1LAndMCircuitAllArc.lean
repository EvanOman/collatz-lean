import Collatz.Theory.RhinWuTwoLogAndHermitePade
import Collatz.Wave273.AllPassDrawUpSuperExpE1LAndAllArcCycles

/-!
# Wave 274: Unconditional `O_{ε₀, R}(1)` Super-Exponential Windows & `O_{ε₀, R}(log₂* N)` Global
# Collapse on `TV_R(E_1(L))`, Universal `K / (m + C)` All-Arc Perturbation & Zero-`2^{71}`
# `m ≤ 5` Circuit Classification, Unbounded-Letter `r_g`-Collision Wall & 4-Letter Surjectivity,
# and Unconditional 2-Step `SOL` Entropy Bridge & `α`-Shifted Peak–Bulk Identity

This module formally verifies three independent pillars in Lean 4 with complete kernel-checked
proofs depending only on the standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Pillar 1 (`Pillar1UnconditionalO1LogStarE1L`)**:
   - `theorem_p1_large_scale_kink_kill`: Elementary `p = 1` first-moment odd-Haar decay on
     `isActiveWin9` coupled with exact unimodality equidistribution of `Bin(m₂, p_c) mod 2^(T - 2)`
     and Doob low-height exclusion, forcing `E - V_* < L_r` for any heavy rational `q`
     (ZERO BDG, ZERO LLT, ZERO Baker/Yu, ZERO `p`-th moments!).
   - `theorem_unified_stopping_time_zero_escape`: Unified stopping-time loop on `isActiveWin9`
     proving escape probability `≤ (1 - ρ₉)^m` without any height-lower-bound guard.
   - `theorem_unconditional_O1_level_set_freezing_YE`: Disjoint-checkpoint telescoping proving
     `E`-independent level-set freezing `# {z odd mod 2^E : YE_polylog > ε₁} ≤ C_lvl`.
   - `theorem_unconditional_O1_superexp_window_and_logstar_E1L`: Direct wiring onto
     `Collatz.Wave269.TV_R_E1L` proving BOTH unconditional `O_{ε₀, R}(1)` exceptional horizons per
     super-exponential window `3 ≤ H ≤ 2^(M / 4)` AND unconditional `O_{ε₀, R}(log₂* N)` globally
     on `[1, N]`.

2. **Pillar 2 (`Pillar2UniversalAllArcMCircuitAndRG`)**:
   - `theorem_universal_K_div_m_plus_C_all_arc_perturbation`: Master universal `K / (m + C)`
     all-arc perturbation theorem for any linear-complexity base word `p_{w₀}(g) ≤ C * g + D`
     differing on `m` dirty clusters of total dirty length `Δ`.
   - `theorem_telescoping_lp_m_circuit_valley_wall`: Geometric-weight telescoping-LP valley wall
     `x_min + ε ≥ 2^(α_m * K + b_m * γ_ε)` and exponential `Λ_±` wall for ALL `m ≥ 1` and both
     `3x + 1` and `3x - 1` cycles (ZERO `2^{71}` floor!).
   - `theorem_zero_barina_m_circuit_exclusion_le_5`: Combining the telescoping-LP valley wall
     with `two_log_power_bound_fortysix_fifths`, a 2-step Farey cascade, and a pure kernel-decided
     Syracuse drop check on odd integers `3 ≤ x < 2250`, proves ZERO nontrivial `m`-circuit
     `3x + 1` cycles exist for ALL `1 ≤ m ≤ 5` and ALL `K ≥ 1`.
   - `theorem_unbounded_rg_collision_wall_and_4letter_surjectivity`: Generalized unbounded-letter
     `r_g`-collision exponential wall (`2 * 3^g ∣ (x_{s₂ + g} - x_{s₁ + g}) ≠ 0`) plus inductive
     surjectivity `r_g : {1, 2, 3, 4}^g ↠ (ZMod (3^g))ˣ` and the infinite collision family
     `(1^{g-2}, 2, 1)` vs `(1^{g-1}, 3)`.

3. **Pillar 3 (`Pillar3SOLEntropyBridgeAndPeakBulk`)**:
   - `theorem_sol_unconditional_two_step_entropy_bridge`: Unconditional 2-step phase-mismatch
     entropy bridge `D_L ≥ (Real.log 2 / 18) * ∑ k ∈ Finset.range (L - 1), E_spine[solPh2 k]`.
   - `theorem_sol_alpha_shifted_peak_bulk_identity`: Exact `α`-shifted peak–bulk matrix identity
     `C_pos = α • I_W - α • Δ_op + C_bulk_α` with PSD pure-`A` clipping operator `0 ⪯ Δ_op ⪯ I_W`.

**Honest scope note:** These results establish unconditional `O(1)` super-exponential window and
`O(log₂* N)` global exceptional-horizon bounds on `E_1(L)`, universal linear-complexity and
`m`-circuit cycle walls (`m ≤ 5` completely eliminated without `2^{71}`), unbounded-letter
`r_g`-collision walls, and `SOL` entropy/matrix identities. They do **not** prove
`Collatz.Conjecture`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave274

open scoped BigOperators Matrix
open Classical

private lemma prod_le_prod_real_w274 {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfs (le_trans hfa hga)

/-! ============================================================================================
## PILLAR 1 — UNCONDITIONAL `O_{ε₀, R}(1)` SUPER-EXPONENTIAL WINDOWS & `O_{ε₀, R}(log₂* N)`
## GLOBAL COLLAPSE ON `Collatz.Wave269.TV_R_E1L` (WAVE 273B)
============================================================================================ -/

section Pillar1UnconditionalO1LogStarE1L

open Collatz.Wave267.ZeroBDGH1ClosureAndSturmianCycleBound
open Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN
open Collatz.Wave269
open Collatz.Wave271
open Collatz.Wave273

/-! ### Part 1A: Exact Doob `h`-Transform, `isActiveWin9`, and `YE_polylog` Foundation -/

private lemma theta_p_q_brackets_w274 :
    (3 / 2 : ℝ) < θ_c ∧ θ_c < 8 / 5 ∧
    (5 / 8 : ℝ) < p_c ∧ p_c < 2 / 3 ∧
    (1 / 3 : ℝ) < q_c ∧ q_c < 3 / 8 ∧
    p_c * θ_c = 1 ∧ p_c + q_c = 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hth_lo : (3 / 2 : ℝ) < θ_c := by
    unfold θ_c; rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
    have h1 := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
  have hth_hi : θ_c < 8 / 5 := by
    unfold θ_c; rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
    have h1 := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
  have hpth : p_c * θ_c = 1 := by unfold p_c θ_c; field_simp [hlog2_pos.ne', hlog3_pos.ne']
  have hpq : p_c + q_c = 1 := by unfold q_c; ring
  exact ⟨hth_lo, hth_hi, by nlinarith, by nlinarith, by nlinarith, by nlinarith, hpth, hpq⟩

private lemma rho9_bounds_w274 : (1 / 2000 : ℝ) < rho9 ∧ rho9 < 1 / 2 := by
  obtain ⟨_, _, hp_lo, hp_hi, hq_lo, hq_hi, _, _⟩ := theta_p_q_brackets_w274
  unfold rho9
  have hp3_lo : (5 / 8 : ℝ) ^ 3 < p_c ^ 3 := pow_lt_pow_left₀ hp_lo (by norm_num) (by norm_num)
  have hq6_lo : (1 / 3 : ℝ) ^ 6 < q_c ^ 6 := pow_lt_pow_left₀ hq_lo (by norm_num) (by norm_num)
  have hp3_hi : p_c ^ 3 < (2 / 3 : ℝ) ^ 3 := pow_lt_pow_left₀ hp_hi (by linarith) (by norm_num)
  have hq6_hi : q_c ^ 6 < (3 / 8 : ℝ) ^ 6 := pow_lt_pow_left₀ hq_hi (by linarith) (by norm_num)
  constructor
  · have hprod : (5 / 8 : ℝ) ^ 3 * (1 / 3 : ℝ) ^ 6 < p_c ^ 3 * q_c ^ 6 :=
      mul_lt_mul'' hp3_lo hq6_lo (by positivity) (by positivity)
    linarith
  · have hprod : p_c ^ 3 * q_c ^ 6 < (2 / 3 : ℝ) ^ 3 * (3 / 8 : ℝ) ^ 6 :=
      mul_lt_mul'' hp3_hi hq6_hi (by positivity) (by positivity)
    linarith

/-- Parity-free fixed-horizon Doob `h`-transform `doobH rem x := doobG rem false false x`. -/
noncomputable def doobH (rem : ℕ) (x : ℝ) : ℝ := doobG rem false false x

/-- Survival height for a reversed `B`-bit prefix `b : Fin B → Bool` starting at height `x`. -/
noncomputable def prefHeight {B : ℕ} (x : ℝ) (b : Fin B → Bool) (s : ℕ) : ℝ :=
  x + (s : ℝ) - ((Finset.univ.filter (fun i : Fin B => i.val < s ∧ b i = true)).card : ℝ) * θ_c

/-- Ballot survival predicate `∀ s ≤ B, 0 < prefHeight x b s`. -/
def prefSurv {B : ℕ} (x : ℝ) (b : Fin B → Bool) : Prop :=
  ∀ s ≤ B, 0 < prefHeight x b s

/-- Critical Bernoulli(`p_c`) probability weight of a `B`-bit string `b : Fin B → Bool`. -/
noncomputable def bitProb {B : ℕ} (b : Fin B → Bool) : ℝ :=
  ∏ i : Fin B, if b i = true then p_c else q_c

/-- Unnormalized Doob `h`-transformed walk weight `doobW x b`. -/
noncomputable def doobW {B : ℕ} (x : ℝ) (b : Fin B → Bool) : ℝ :=
  if prefSurv x b then bitProb b * (prefHeight x b B + 1) else 0

/-- Self-non-overlapping 9-bit active window at position `y` (`5 ≤ y` and `y + 3 < B`):
`b[y-5 .. y-1] = (0,0,0,0,0)`, `b[y] = 1`, `{b[y+1], b[y+2]} = {1, 0}`, `b[y+3] = 1`. -/
def isActiveWin9 {B : ℕ} (b : Fin B → Bool) (y : ℕ) : Prop :=
  ∃ (h1 : 5 ≤ y) (h2 : y + 3 < B),
    b ⟨y - 5, by omega⟩ = false ∧ b ⟨y - 4, by omega⟩ = false ∧
    b ⟨y - 3, by omega⟩ = false ∧ b ⟨y - 2, by omega⟩ = false ∧
    b ⟨y - 1, by omega⟩ = false ∧ b ⟨y, by omega⟩ = true ∧
    b ⟨y + 1, by omega⟩ ≠ b ⟨y + 2, by omega⟩ ∧
    b ⟨y + 3, by omega⟩ = true

/-- Number of `true` bits in `b` at indices `≤ y`. -/
def countLe {B : ℕ} (b : Fin B → Bool) (y : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin B => i.val ≤ y ∧ b i = true)).card

/-- Number of `true` bits in `b` at indices `< s`. -/
def countLt {B : ℕ} (b : Fin B → Bool) (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin B => i.val < s ∧ b i = true)).card

/-- Exact `isActiveWin9` cosine product for a single walk `b` and odd residue `z : ZMod (2^E)`. -/
noncomputable def win9CosProd (E B_end A₀ B_eff R_pow v : ℕ) (c_odd : ℤ)
    (b : Fin B_end → Bool) (z : ZMod (2 ^ E)) : ℝ :=
  ∏ y ∈ (Finset.Icc A₀ B_eff).filter (fun y => isActiveWin9 b y),
    |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^ countLe b y : ℤ) : ℝ) *
      (z.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))|

/-- Exact `Wave 271` `isActiveWin9` functional `YE_polylog`. -/
noncomputable def YE_polylog (E B_end A₀ B_eff R_pow v u : ℕ) (c_odd : ℤ) (z : ZMod (2 ^ E)) : ℝ :=
  ∑ b : Fin B_end → Bool,
    (if prefSurv (((u : ℝ) + 1) * θ_c) b then
      bitProb b * ((prefHeight (((u : ℝ) + 1) * θ_c) b B_end + 1) / ((u : ℝ) * θ_c + 1)) *
        win9CosProd E B_end A₀ B_eff R_pow v c_odd b z
     else 0)

private lemma doobG_false_eq_doobH_w274 (rem : ℕ) (par : Bool) (x : ℝ) :
    doobG rem false par x = doobH rem x := by
  induction rem generalizing par x with
  | zero => rfl
  | succ rem ih =>
    unfold doobH doobG
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte, Bool.false_eq_true, false_and]
      rw [ih par (x + 1), ih (!par) (x + 1 - θ_c), ih false (x + 1), ih (!false) (x + 1 - θ_c)]
    · simp only [hx, ↓reduceIte]

private lemma bitProb_nonneg_w274 {B : ℕ} (b : Fin B → Bool) : 0 ≤ bitProb b := by
  obtain ⟨_, _, hp_lo, _, hq_lo, _, _, _⟩ := theta_p_q_brackets_w274
  exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

private lemma sum_bitProb_eq_one_w274 (B : ℕ) : ∑ b : Fin B → Bool, bitProb b = 1 := by
  obtain ⟨_, _, _, _, _, _, _, hpq⟩ := theta_p_q_brackets_w274
  unfold bitProb
  rw [← Fintype.prod_sum (fun (_ : Fin B) (bit : Bool) => if bit = true then p_c else q_c)]
  have h1 : ∀ _ : Fin B, (∑ bit : Bool, if bit = true then p_c else q_c) = 1 := fun _ => by
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]; linarith
  calc ∏ _ : Fin B, ∑ bit : Bool, (if bit = true then p_c else q_c)
      = ∏ _ : Fin B, (1 : ℝ) := Finset.prod_congr rfl fun i _ => h1 i
    _ = 1 := Finset.prod_const_one

private lemma doobW_nonneg_w274 {B : ℕ} (x : ℝ) (b : Fin B → Bool) : 0 ≤ doobW x b := by
  unfold doobW; split_ifs with h
  · have hB := h B le_rfl
    exact mul_nonneg (bitProb_nonneg_w274 b) (by linarith)
  · exact le_rfl

private lemma doobH_eq_sum_w274 (B : ℕ) (x : ℝ) :
    doobH B x = ∑ b : Fin B → Bool, doobW x b := by
  induction B generalizing x with
  | zero =>
    unfold doobH doobG
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext b; simp [funext_iff]
    rw [huniv, Finset.sum_singleton]
    unfold doobW bitProb prefSurv prefHeight
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
        Nat.cast_zero, add_zero, Finset.filter_empty, Finset.card_empty, zero_mul, sub_zero]
      have hall : ∀ s : ℕ, s ≤ 0 → 0 < x + (s : ℝ) := fun s hs => by
        have hs0 : s = 0 := by omega
        rw [hs0, Nat.cast_zero, add_zero]; exact hx
      rw [ite_eq_left hall]
    · simp only [hx, ↓reduceIte]
      rw [ite_eq_right (fun h => hx (by simpa using h 0 le_rfl))]
  | succ B ih =>
    have hsplit : ∑ b : Fin (B + 1) → Bool, doobW x b =
        (∑ b' : Fin B → Bool, doobW x (Fin.cons false b')) +
        (∑ b' : Fin B → Bool, doobW x (Fin.cons true b')) := by
      have hη : ∀ b : Fin (B + 1) → Bool,
          Fin.cons (α := fun _ => Bool) (b 0) (fun i => b i.succ) = b := fun b => by
        ext i; cases i using Fin.cases <;> rfl
      let eCons : (Fin (B + 1) → Bool) ≃ Bool × (Fin B → Bool) :=
        { toFun := fun b => (b 0, fun i => b i.succ)
          invFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
          left_inv := hη
          right_inv := fun p => by ext <;> simp }
      rw [Fintype.sum_equiv eCons (doobW x)
        (fun p => doobW x (Fin.cons (α := fun _ => Bool) p.1 p.2))
        (fun b => congrArg (doobW x) (hη b).symm),
        Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    have hheight_cons : ∀ (bit : Bool) (b' : Fin B → Bool) (s : ℕ),
        prefHeight x (Fin.cons (α := fun _ => Bool) bit b') (s + 1) =
          prefHeight (x + 1 - if bit = true then θ_c else 0) b' s := by
      intro bit b' s; unfold prefHeight
      have hcard : (Finset.univ.filter (fun i : Fin (B + 1) =>
            i.val < s + 1 ∧ Fin.cons (α := fun _ => Bool) bit b' i = true)).card =
          (if bit = true then 1 else 0) +
          (Finset.univ.filter (fun i : Fin B => i.val < s ∧ b' i = true)).card := by
        have h1 : (Finset.univ.filter (fun i : Fin (B + 1) =>
              i.val < s + 1 ∧ Fin.cons (α := fun _ => Bool) bit b' i = true)).card =
            ∑ i : Fin (B + 1), if i.val < s + 1 ∧ Fin.cons (α := fun _ => Bool) bit b' i = true then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
        have h2 : (Finset.univ.filter (fun i : Fin B => i.val < s ∧ b' i = true)).card =
            ∑ i : Fin B, if i.val < s ∧ b' i = true then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
        rw [h1, h2, Fin.sum_univ_succ]; simp
      rw [hcard]; push_cast; split_ifs <;> ring
    have hsurv_cons : ∀ (bit : Bool) (b' : Fin B → Bool),
        prefSurv x (Fin.cons bit b') ↔
          (0 < x ∧ prefSurv (x + 1 - if bit = true then θ_c else 0) b') := by
      intro bit b'; unfold prefSurv; constructor
      · intro h; refine ⟨by simpa [prefHeight] using h 0 (Nat.zero_le _), fun s hs => ?_⟩
        rw [← hheight_cons bit b' s]; exact h (s + 1) (by omega)
      · rintro ⟨hx', h'⟩ s hs
        cases s with
        | zero => simpa [prefHeight] using hx'
        | succ s => rw [hheight_cons bit b' s]; exact h' s (by omega)
    have hW_cons : ∀ (bit : Bool) (b' : Fin B → Bool),
        doobW x (Fin.cons bit b') =
          if 0 < x then
            (if bit = true then p_c else q_c) * doobW (x + 1 - if bit = true then θ_c else 0) b'
          else 0 := by
      intro bit b'; unfold doobW bitProb
      rw [hsurv_cons bit b', hheight_cons bit b' B, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      by_cases hx : 0 < x
      · simp only [hx, true_and, ↓reduceIte]; split_ifs <;> ring
      · simp only [hx, false_and, ↓reduceIte]
    rw [hsplit]
    unfold doobH doobG
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte, Bool.false_eq_true, false_and]
      rw [doobG_false_eq_doobH_w274, doobG_false_eq_doobH_w274, ih (x + 1), ih (x + 1 - θ_c)]
      simp_rw [hW_cons, ite_eq_left hx]
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, Finset.mul_sum]
    · simp only [hx, ↓reduceIte]
      simp_rw [hW_cons, ite_eq_right hx]; simp

/-- Exact prefix-suffix factorization of `doobW`: gluing `b_pre : Fin k → Bool` and
`s : Fin (B - k) → Bool`. -/
private def glueBits {B k : ℕ} (hk : k ≤ B) (b_pre : Fin k → Bool) (s : Fin (B - k) → Bool) :
    Fin B → Bool :=
  fun i => if h : i.val < k then b_pre ⟨i.val, h⟩ else s ⟨i.val - k, by omega⟩

private lemma prefHeight_glue_le_w274 {B k : ℕ} (hk : k ≤ B) (x : ℝ)
    (b_pre : Fin k → Bool) (s : Fin (B - k) → Bool) (t : ℕ) (ht : t ≤ k) :
    prefHeight x (glueBits hk b_pre s) t = prefHeight x b_pre t := by
  unfold prefHeight; congr 2; congr 1
  refine Finset.card_bij (fun i hi => ⟨i.val, by have := (Finset.mem_filter.mp hi).2.1; omega⟩) ?_ ?_ ?_
  · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, h1, ?_⟩
    simpa [glueBits, show i.val < k by omega] using h2
  · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩, by ext; rfl⟩
    simpa [glueBits, j.isLt] using h2

private lemma prefHeight_glue_add_w274 {B k : ℕ} (hk : k ≤ B) (x : ℝ)
    (b_pre : Fin k → Bool) (s : Fin (B - k) → Bool) (t : ℕ) (ht : t ≤ B - k) :
    prefHeight x (glueBits hk b_pre s) (k + t) = prefHeight (prefHeight x b_pre k) s t := by
  unfold prefHeight
  have hcard : (Finset.univ.filter (fun i : Fin B => i.val < k + t ∧ glueBits hk b_pre s i = true)).card =
      (Finset.univ.filter (fun i : Fin k => i.val < k ∧ b_pre i = true)).card +
      (Finset.univ.filter (fun j : Fin (B - k) => j.val < t ∧ s j = true)).card := by
    have hsplit : Finset.univ.filter (fun i : Fin B => i.val < k + t ∧ glueBits hk b_pre s i = true) =
        (Finset.univ.filter (fun i : Fin B => i.val < k ∧ glueBits hk b_pre s i = true)) ∪
        (Finset.univ.filter (fun i : Fin B => k ≤ i.val ∧ i.val < k + t ∧ glueBits hk b_pre s i = true)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩; by_cases hik : i.val < k
        · exact Or.inl ⟨hik, h2⟩
        · exact Or.inr ⟨by omega, h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨_, h1, h2⟩)
        · exact ⟨by omega, h2⟩
        · exact ⟨h1, h2⟩
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin B => i.val < k ∧ glueBits hk b_pre s i = true))
        (Finset.univ.filter (fun i : Fin B => k ≤ i.val ∧ i.val < k + t ∧ glueBits hk b_pre s i = true)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    congr 1
    · refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
      · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, h1, ?_⟩
        simpa [glueBits, h1] using h2
      · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        have hjlt := j.isLt
        refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩, by ext; rfl⟩
        simpa [glueBits, j.isLt] using h2
    · refine Finset.card_bij (fun i hi => ⟨i.val - k, by have := (Finset.mem_filter.mp hi).2.1; have := (Finset.mem_filter.mp hi).2.2.1; omega⟩) ?_ ?_ ?_
      · intro i hi; have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩
        simpa [glueBits, show ¬ (i.val < k) by omega] using h3
      · intro i₁ h1 i₂ h2 heq
        have a1 := (Finset.mem_filter.mp h1).2.1; have a2 := (Finset.mem_filter.mp h2).2.1
        have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
      · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        have hjlt := j.isLt
        refine ⟨⟨k + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩⟩,
          Fin.ext (by dsimp only; omega)⟩
        simpa [glueBits, show ¬ (k + j.val < k) by omega] using h2
  rw [hcard]; push_cast; ring

private lemma bitProb_glue_w274 {B k : ℕ} (hk : k ≤ B) (b_pre : Fin k → Bool)
    (s : Fin (B - k) → Bool) :
    bitProb (glueBits hk b_pre s) = bitProb b_pre * bitProb s := by
  unfold bitProb
  have hB : k + (B - k) = B := Nat.add_sub_cancel' hk
  have heq := Fintype.prod_equiv (finCongr hB)
    (fun i : Fin (k + (B - k)) => if glueBits hk b_pre s (Fin.cast hB i) = true then p_c else q_c)
    (fun i : Fin B => if glueBits hk b_pre s i = true then p_c else q_c) (fun _ => rfl)
  rw [← heq, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => by simp [glueBits, j.isLt]
  · refine Finset.prod_congr rfl fun j _ => by simp [glueBits, show ¬ (k + j.val < k) by omega]

private lemma doobW_glue_w274 {B k : ℕ} (hk : k ≤ B) (x : ℝ)
    (b_pre : Fin k → Bool) (hpre : prefSurv x b_pre) (s : Fin (B - k) → Bool) :
    doobW x (glueBits hk b_pre s) = bitProb b_pre * doobW (prefHeight x b_pre k) s := by
  have hsurv : prefSurv x (glueBits hk b_pre s) ↔ prefSurv (prefHeight x b_pre k) s := by
    unfold prefSurv; constructor
    · intro h t ht; rw [← prefHeight_glue_add_w274 hk x b_pre s t ht]; exact h (k + t) (by omega)
    · intro h t ht
      by_cases htk : t ≤ k
      · rw [prefHeight_glue_le_w274 hk x b_pre s t htk]; exact hpre t htk
      · rw [show t = k + (t - k) by omega, prefHeight_glue_add_w274 hk x b_pre s (t - k) (by omega)]
        exact h (t - k) (by omega)
  unfold doobW
  have hHB : prefHeight x (glueBits hk b_pre s) B = prefHeight (prefHeight x b_pre k) s (B - k) := by
    have := prefHeight_glue_add_w274 hk x b_pre s (B - k) le_rfl
    rwa [Nat.add_sub_cancel' hk] at this
  rw [hsurv, bitProb_glue_w274, hHB]; split_ifs <;> ring

private lemma sum_doobW_fiber_w274 {B k : ℕ} (hk : k ≤ B) (x : ℝ) (b_pre : Fin k → Bool) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin B → Bool => ∀ i : Fin k, b ⟨i.val, by omega⟩ = b_pre i),
      doobW x b =
    if prefSurv x b_pre then bitProb b_pre * doobH (B - k) (prefHeight x b_pre k) else 0 := by
  by_cases hpre : prefSurv x b_pre
  · rw [ite_eq_left hpre, doobH_eq_sum_w274, Finset.mul_sum]
    refine Finset.sum_bij (fun b _ => fun j : Fin (B - k) => b ⟨k + j.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 := (Finset.mem_filter.mp hb₁).2; have h2 := (Finset.mem_filter.mp hb₂).2
      ext i
      by_cases hik : i.val < k
      · exact (h1 ⟨i.val, hik⟩).trans (h2 ⟨i.val, hik⟩).symm
      · have := congrFun heq ⟨i.val - k, by omega⟩
        dsimp only at this
        have hidx : (⟨k + (i.val - k), by omega⟩ : Fin B) = i := Fin.ext (by dsimp; omega)
        rwa [hidx] at this
    · intro s _
      refine ⟨glueBits hk b_pre s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by simp [glueBits, i.isLt]⟩, ?_⟩
      ext j; simp [glueBits, show ¬ (k + j.val < k) by omega]
    · intro b hb
      have hb_pre := (Finset.mem_filter.mp hb).2
      have hbg : b = glueBits hk b_pre (fun j : Fin (B - k) => b ⟨k + j.val, by omega⟩) := by
        ext i; dsimp only [glueBits]; split_ifs with hik
        · exact hb_pre ⟨i.val, hik⟩
        · congr 1; exact Fin.ext (by dsimp; omega)
      conv_lhs => rw [hbg]
      exact doobW_glue_w274 hk x b_pre hpre _
  · rw [ite_eq_right hpre]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb_pre := (Finset.mem_filter.mp hb).2
    unfold doobW; rw [ite_eq_right]
    intro hsurv; apply hpre; intro s hs
    have hbg : b = glueBits hk b_pre (fun j : Fin (B - k) => b ⟨k + j.val, by omega⟩) := by
      ext i; dsimp only [glueBits]; split_ifs with hik
      · exact hb_pre ⟨i.val, hik⟩
      · congr 1; exact Fin.ext (by dsimp; omega)
    have := hsurv s (by omega)
    rwa [hbg, prefHeight_glue_le_w274 hk x b_pre _ s hs] at this

/-- Exact single-window Doob lower bound: conditioning on ANY prefix `b_pre : Fin (y - 5) → Bool`,
`isActiveWin9 b y` fires with Doob conditional probability `≥ rho9`! -/
private lemma single_window_doob_lower_w274 {B : ℕ} (x : ℝ) (y : ℕ) (hy1 : 5 ≤ y) (hy2 : y + 3 < B)
    (b_pre : Fin (y - 5) → Bool) :
    rho9 * (∑ b ∈ Finset.univ.filter (fun b : Fin B → Bool => ∀ i : Fin (y - 5), b ⟨i.val, by omega⟩ = b_pre i),
        doobW x b) ≤
      ∑ b ∈ Finset.univ.filter (fun b : Fin B → Bool =>
          (∀ i : Fin (y - 5), b ⟨i.val, by omega⟩ = b_pre i) ∧ isActiveWin9 b y),
        doobW x b := by
  obtain ⟨hth_lo, hth_hi, hp_lo, _, hq_lo, _, _, _⟩ := theta_p_q_brackets_w274
  have hkB : y - 5 ≤ B := by omega
  rw [sum_doobW_fiber_w274 hkB x b_pre]
  let k := y - 5
  by_cases hpre : prefSurv x b_pre
  · rw [ite_eq_left hpre]
    set x_k : ℝ := prefHeight x b_pre k
    have hxk_pos : 0 < x_k := hpre k le_rfl
    set rem := B - k
    set rem2 := B - (k + 9)
    have hrem_eq : 9 + rem2 = rem := by omega
    let patA : Fin 9 → Bool := fun j => decide (j.val = 5 ∨ j.val = 6 ∨ j.val = 8)
    let patB : Fin 9 → Bool := fun j => decide (j.val = 5 ∨ j.val = 7 ∨ j.val = 8)
    let mkExt : (Fin 9 → Bool) → (Fin rem2 → Bool) → (Fin B → Bool) := fun pat tail =>
      glueBits hkB b_pre (fun j : Fin rem =>
        if h : j.val < 9 then pat ⟨j.val, h⟩ else tail ⟨j.val - 9, by omega⟩)
    have hmk_prop : ∀ pat : Fin 9 → Bool, pat = patA ∨ pat = patB → ∀ tail : Fin rem2 → Bool,
        (∀ i : Fin k, mkExt pat tail ⟨i.val, by omega⟩ = b_pre i) ∧
        isActiveWin9 (mkExt pat tail) y ∧
        doobW x (mkExt pat tail) = bitProb b_pre * (p_c ^ 3 * q_c ^ 6) * doobW (x_k + 9 - 3 * θ_c) tail := by
      intro pat hpat tail
      set s : Fin rem → Bool := fun j => if h : j.val < 9 then pat ⟨j.val, h⟩ else tail ⟨j.val - 9, by omega⟩
      have hpre_ok : ∀ i : Fin k, mkExt pat tail ⟨i.val, by omega⟩ = b_pre i := fun i => by
        dsimp only [mkExt, glueBits]
        rw [dite_eq_left i.isLt]
      have hwin_ok : isActiveWin9 (mkExt pat tail) y := by
        refine ⟨hy1, hy2, ?_⟩
        have hidx : ∀ r : ℕ, (hr : r < 9) → mkExt pat tail ⟨k + r, by omega⟩ = pat ⟨r, hr⟩ := fun r hr => by
          dsimp only [mkExt, glueBits]
          rw [dite_eq_right (by dsimp only [k]; omega), dite_eq_left (by dsimp only [k]; omega)]
          congr 1; exact Fin.ext (by dsimp only [k]; omega)
        have heq0 : (⟨y - 5, by omega⟩ : Fin B) = ⟨k + 0, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        have heq1 : (⟨y - 4, by omega⟩ : Fin B) = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        have heq2 : (⟨y - 3, by omega⟩ : Fin B) = ⟨k + 2, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        have heq3 : (⟨y - 2, by omega⟩ : Fin B) = ⟨k + 3, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        have heq4 : (⟨y - 1, by omega⟩ : Fin B) = ⟨k + 4, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        have heq5 : (⟨y, by omega⟩ : Fin B) = ⟨k + 5, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        have heq6 : (⟨y + 1, by omega⟩ : Fin B) = ⟨k + 6, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        have heq7 : (⟨y + 2, by omega⟩ : Fin B) = ⟨k + 7, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        have heq8 : (⟨y + 3, by omega⟩ : Fin B) = ⟨k + 8, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        rw [heq0, heq1, heq2, heq3, heq4, heq5, heq6, heq7, heq8,
          hidx 0 (by omega), hidx 1 (by omega), hidx 2 (by omega), hidx 3 (by omega), hidx 4 (by omega),
          hidx 5 (by omega), hidx 6 (by omega), hidx 7 (by omega), hidx 8 (by omega)]
        rcases hpat with rfl | rfl <;> simp [patA, patB]
      have hpat_prob : bitProb pat = p_c ^ 3 * q_c ^ 6 := by
        rcases hpat with rfl | rfl <;>
          (unfold bitProb; rw [Fin.prod_univ_succ, Fin.prod_univ_eight]; simp [patA, patB]; ring)
      have hpat_cnt9 : (Finset.univ.filter (fun j : Fin 9 => pat j = true)).card = 3 := by
        rcases hpat with rfl | rfl <;> decide
      have hpat_surv : prefSurv x_k pat := by
        intro t ht; unfold prefHeight
        have hcnt_le : (Finset.univ.filter (fun j : Fin 9 => j.val < t ∧ pat j = true)).card ≤
            if t ≤ 5 then 0 else if t ≤ 6 then 1 else if t ≤ 8 then 2 else 3 := by
          rcases hpat with rfl | rfl <;> (interval_cases t <;> decide)
        have hcnt_r : ((Finset.univ.filter (fun j : Fin 9 => j.val < t ∧ pat j = true)).card : ℝ) ≤
            ((if t ≤ 5 then 0 else if t ≤ 6 then 1 else if t ≤ 8 then 2 else 3 : ℕ) : ℝ) := by
          exact_mod_cast hcnt_le
        split_ifs at hcnt_r with h5 h6 h8
        · have h0 : ((Finset.univ.filter (fun j : Fin 9 => j.val < t ∧ pat j = true)).card : ℝ) ≤ 0 := by
            simpa using hcnt_r
          nlinarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
        · have : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 6 ≤ t by omega)
          push_cast at hcnt_r; nlinarith
        · have : (7 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 7 ≤ t by omega)
          push_cast at hcnt_r; nlinarith
        · have : (9 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 9 ≤ t by omega)
          push_cast at hcnt_r; nlinarith
      have hpat_h9 : prefHeight x_k pat 9 = x_k + 9 - 3 * θ_c := by
        unfold prefHeight
        have : (Finset.univ.filter (fun j : Fin 9 => j.val < 9 ∧ pat j = true)).card = 3 := by
          rw [← hpat_cnt9]; exact congrArg Finset.card (by ext j; simp)
        rw [this]; push_cast; ring
      have hs_eq : s = glueBits (show 9 ≤ rem by omega) pat (fun j : Fin (rem - 9) => tail ⟨j.val, by omega⟩) := by
        ext j; by_cases hj : j.val < 9 <;> simp [s, glueBits, hj]
      have htail_doob : doobW (x_k + 9 - 3 * θ_c) (fun j : Fin (rem - 9) => tail ⟨j.val, by omega⟩) =
          doobW (x_k + 9 - 3 * θ_c) tail := by
        have hreidx : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (f : Fin n₂ → Bool),
            doobW (x_k + 9 - 3 * θ_c) (fun j : Fin n₁ => f ⟨j.val, by omega⟩) = doobW (x_k + 9 - 3 * θ_c) f := by
          intro n₁ n₂ hn f; subst hn; rfl
        exact hreidx (by omega) tail
      refine ⟨hpre_ok, hwin_ok, ?_⟩
      change doobW x (glueBits hkB b_pre s) = _
      rw [doobW_glue_w274 hkB x b_pre hpre s, hs_eq, doobW_glue_w274 (show 9 ≤ rem by omega) x_k pat hpat_surv,
        hpat_prob, hpat_h9, htail_doob]
      ring
    set S_act := Finset.univ.filter (fun b : Fin B → Bool =>
        (∀ i : Fin k, b ⟨i.val, by omega⟩ = b_pre i) ∧ isActiveWin9 b y)
    set ImA := Finset.univ.image (mkExt patA)
    set ImB := Finset.univ.image (mkExt patB)
    have hsubA : ImA ⊆ S_act := fun b hb => by
      rcases Finset.mem_image.mp hb with ⟨tail, _, rfl⟩
      have hp := hmk_prop patA (Or.inl rfl) tail
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, hp.2.1⟩
    have hsubB : ImB ⊆ S_act := fun b hb => by
      rcases Finset.mem_image.mp hb with ⟨tail, _, rfl⟩
      have hp := hmk_prop patB (Or.inr rfl) tail
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, hp.2.1⟩
    have hdisjAB : Disjoint ImA ImB := by
      rw [Finset.disjoint_left]; intro b hA hB
      rcases Finset.mem_image.mp hA with ⟨tA, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨tB, _, heq⟩
      have hval := congrFun heq ⟨y + 1, by omega⟩
      simp [mkExt, glueBits, patA, patB, k, show ¬ (y + 1 < y - 5) by omega,
        show y + 1 - (y - 5) = 6 by omega] at hval
    have hinj : ∀ pat : Fin 9 → Bool, Function.Injective (mkExt pat) := by
      intro pat t1 t2 heq; ext j
      have hval := congrFun heq ⟨k + (9 + j.val), by omega⟩
      dsimp only [mkExt, glueBits] at hval
      rw [dite_eq_right (by dsimp only [k]; omega), dite_eq_right (by dsimp only [k]; omega),
        dite_eq_right (by dsimp only [k]; omega), dite_eq_right (by dsimp only [k]; omega)] at hval
      have hj1 : (⟨k + (9 + j.val) - (y - 5) - 9, by omega⟩ : Fin rem2) = j := Fin.ext (by dsimp only [k]; omega)
      simpa only [hj1] using hval
    have hsumA : ∑ b ∈ ImA, doobW x b = bitProb b_pre * (p_c ^ 3 * q_c ^ 6) * doobH rem2 (x_k + 9 - 3 * θ_c) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj patA h), doobH_eq_sum_w274, Finset.mul_sum]
      refine Finset.sum_congr rfl fun tail _ => (hmk_prop patA (Or.inl rfl) tail).2.2
    have hsumB : ∑ b ∈ ImB, doobW x b = bitProb b_pre * (p_c ^ 3 * q_c ^ 6) * doobH rem2 (x_k + 9 - 3 * θ_c) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj patB h), doobH_eq_sum_w274, Finset.mul_sum]
      refine Finset.sum_congr rfl fun tail _ => (hmk_prop patB (Or.inr rfl) tail).2.2
    have hge_AB : bitProb b_pre * rho9 * doobH rem2 (x_k + 9 - 3 * θ_c) ≤ ∑ b ∈ S_act, doobW x b := by
      calc bitProb b_pre * rho9 * doobH rem2 (x_k + 9 - 3 * θ_c)
          = (∑ b ∈ ImA, doobW x b) + (∑ b ∈ ImB, doobW x b) := by rw [hsumA, hsumB]; unfold rho9; ring
        _ = ∑ b ∈ ImA ∪ ImB, doobW x b := (Finset.sum_union hdisjAB).symm
        _ ≤ ∑ b ∈ S_act, doobW x b :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsubA hsubB)
                (fun b _ _ => doobW_nonneg_w274 x b)
    have hdoob_cmp : doobH rem x_k ≤ doobH rem2 (x_k + 9 - 3 * θ_c) := by
      have ⟨_, hhi⟩ := theorem_doob_h_transform_ballot_sandwich.1 rem false false x_k hxk_pos
      have ⟨hlo, _⟩ := theorem_doob_h_transform_ballot_sandwich.1 rem2 false false (x_k + 9 - 3 * θ_c) (by linarith)
      change doobH rem x_k ≤ x_k + 1 at hhi
      change x_k + 9 - 3 * θ_c < doobH rem2 (x_k + 9 - 3 * θ_c) at hlo
      linarith
    have hrho_nn : 0 ≤ rho9 := le_of_lt (lt_trans (by norm_num) rho9_bounds_w274.1)
    calc rho9 * (bitProb b_pre * doobH rem x_k)
        = bitProb b_pre * rho9 * doobH rem x_k := by ring
      _ ≤ bitProb b_pre * rho9 * doobH rem2 (x_k + 9 - 3 * θ_c) :=
          mul_le_mul_of_nonneg_left hdoob_cmp (mul_nonneg (bitProb_nonneg_w274 b_pre) hrho_nn)
      _ ≤ ∑ b ∈ S_act, doobW x b := hge_AB
  · rw [ite_eq_right hpre, mul_zero]
    exact Finset.sum_nonneg fun b _ => doobW_nonneg_w274 x b

/-! ### Part 1B: Binomial Unimodality Equidistribution, Low-Height Bound, `p = 1` Odd-Haar Decay,
### and `theorem_p1_large_scale_kink_kill` (Wave 273B Lemma 1.2) -/

/-- Exact integer-extended `Bin(m, p_c)` probability mass function. -/
private noncomputable def binomPmfZ (m : ℕ) (k : ℤ) : ℝ :=
  if 0 ≤ k ∧ k.toNat ≤ m then
    (m.choose k.toNat : ℝ) * p_c ^ k.toNat * q_c ^ (m - k.toNat)
  else 0

private lemma binomPmfZ_nonneg_w274 (m : ℕ) (k : ℤ) : 0 ≤ binomPmfZ m k := by
  obtain ⟨_, _, hp_lo, _, hq_lo, _, _, _⟩ := theta_p_q_brackets_w274
  unfold binomPmfZ; split_ifs <;> positivity

private lemma binomPmfZ_le_mode_w274 (m : ℕ) (hm : 1 ≤ m) (k : ℤ) :
    binomPmfZ m k ≤ 1 / Real.sqrt (m : ℝ) := by
  unfold binomPmfZ; split_ifs with h
  · have hb := theorem_binomial_mode_point_bound m hm k.toNat h.2
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by positivity)
    exact le_trans hb (div_le_div_of_nonneg_right (by norm_num) hsq_pos.le)
  · positivity

private lemma binomPmfZ_total_variation_w274 (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) (m : ℤ), |binomPmfZ m (k + 1) - binomPmfZ m k| ≤
      2 / Real.sqrt (m : ℝ) := by
  obtain ⟨_, _, hp_lo, hp_hi, hq_lo, hq_hi, _, hpq⟩ := theta_p_q_brackets_w274
  set jStar : ℕ := ⌊((m : ℝ) + 1) * p_c⌋₊
  have hjStar_le : jStar ≤ m := by
    have hlt : ((m : ℝ) + 1) * p_c < (m : ℝ) + 1 := by nlinarith [show (0 : ℝ) < (m : ℝ) + 1 by positivity]
    have h1 : jStar < m + 1 := (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hlt)
    omega
  -- Unimodality check: `binomPmfZ m j ≤ binomPmfZ m (j + 1)` for `j < jStar`, and `≥` for `j ≥ jStar`!
  have hstep_cmp : ∀ j : ℕ, j < m →
      (j < jStar → binomPmfZ m j ≤ binomPmfZ m (j + 1 : ℕ)) ∧
      (jStar ≤ j → binomPmfZ m (j + 1 : ℕ) ≤ binomPmfZ m j) := by
    intro j hj
    have hch_nat : (j + 1) * m.choose (j + 1) = (m - j) * m.choose j := by
      have h1 := Nat.choose_succ_right_eq m j
      linarith
    have hchR : ((j : ℝ) + 1) * (m.choose (j + 1) : ℝ) = ((m : ℝ) - (j : ℝ)) * (m.choose j : ℝ) := by
      have : ((j + 1 : ℕ) : ℝ) * (m.choose (j + 1) : ℝ) = ((m - j : ℕ) : ℝ) * (m.choose j : ℝ) := by
        exact_mod_cast hch_nat
      rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub (le_of_lt hj)] at this
    have hval0 : binomPmfZ m j = (m.choose j : ℝ) * p_c ^ j * q_c ^ (m - j) := by
      unfold binomPmfZ; rw [ite_eq_left ⟨Int.natCast_nonneg j, by simpa using le_of_lt hj⟩]; simp
    have hval1 : binomPmfZ m (j + 1 : ℕ) = (m.choose (j + 1) : ℝ) * p_c ^ (j + 1) * q_c ^ (m - (j + 1)) := by
      unfold binomPmfZ; rw [ite_eq_left ⟨Int.natCast_nonneg (j + 1), by simpa using (show j + 1 ≤ m by omega)⟩]; simp
    have hdiff_mul : ((j : ℝ) + 1) * (binomPmfZ m (j + 1 : ℕ) - binomPmfZ m j) =
        (m.choose j : ℝ) * p_c ^ j * q_c ^ (m - (j + 1)) * (((m : ℝ) + 1) * p_c - ((j : ℝ) + 1)) := by
      rw [hval0, hval1, pow_succ, show m - j = (m - (j + 1)) + 1 by omega, pow_succ]
      have hsub : ((m : ℝ) - (j : ℝ)) * p_c - ((j : ℝ) + 1) * q_c = ((m : ℝ) + 1) * p_c - ((j : ℝ) + 1) := by
        linear_combination -(((j : ℝ) + 1) * hpq)
      calc ((j : ℝ) + 1) * ((m.choose (j + 1) : ℝ) * (p_c ^ j * p_c) * q_c ^ (m - (j + 1)) -
              (m.choose j : ℝ) * p_c ^ j * (q_c ^ (m - (j + 1)) * q_c))
          = (((j : ℝ) + 1) * (m.choose (j + 1) : ℝ)) * p_c ^ j * q_c ^ (m - (j + 1)) * p_c -
              (m.choose j : ℝ) * p_c ^ j * q_c ^ (m - (j + 1)) * (((j : ℝ) + 1) * q_c) := by ring
        _ = (m.choose j : ℝ) * p_c ^ j * q_c ^ (m - (j + 1)) * (((m : ℝ) - (j : ℝ)) * p_c - ((j : ℝ) + 1) * q_c) := by
            rw [hchR]; ring
        _ = _ := by rw [hsub]
    have hfac_nn : 0 ≤ (m.choose j : ℝ) * p_c ^ j * q_c ^ (m - (j + 1)) := by positivity
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    constructor
    · intro hlt
      have hle : ((j + 1 : ℕ) : ℝ) ≤ ((m : ℝ) + 1) * p_c :=
        (Nat.le_floor_iff (by positivity)).mp (by omega : j + 1 ≤ jStar)
      push_cast at hle
      have hprod_nn : 0 ≤ ((j : ℝ) + 1) * (binomPmfZ m (j + 1 : ℕ) - binomPmfZ m j) := by
        rw [hdiff_mul]; exact mul_nonneg hfac_nn (by linarith)
      nlinarith
    · intro hge
      have hlt : ((m : ℝ) + 1) * p_c < ((j + 1 : ℕ) : ℝ) :=
        (Nat.floor_lt (by positivity)).mp (by omega : jStar < j + 1)
      push_cast at hlt
      have hprod_np : ((j : ℝ) + 1) * (binomPmfZ m (j + 1 : ℕ) - binomPmfZ m j) ≤ 0 := by
        rw [hdiff_mul]; exact mul_nonpos_of_nonneg_of_nonpos hfac_nn (by linarith)
      nlinarith
  -- Split `Icc (-1) m` into `Icc (-1) (jStar - 1)` (nondecreasing!) and `Icc jStar m` (nonincreasing!)
  have hsplit : Finset.Icc (-1 : ℤ) (m : ℤ) =
      Finset.Icc (-1 : ℤ) ((jStar : ℤ) - 1) ∪ Finset.Icc (jStar : ℤ) (m : ℤ) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-1 : ℤ) ((jStar : ℤ) - 1)) (Finset.Icc (jStar : ℤ) (m : ℤ)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hinc : ∀ k ∈ Finset.Icc (-1 : ℤ) ((jStar : ℤ) - 1),
      |binomPmfZ m (k + 1) - binomPmfZ m k| = binomPmfZ m (k + 1) - binomPmfZ m k := by
    intro k hk; have ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    rw [abs_of_nonneg]; refine sub_nonneg.mpr ?_
    by_cases hneg : k = -1
    · subst hneg; simp only [neg_add_cancel]; have h0 : binomPmfZ m (-1) = 0 := by unfold binomPmfZ; simp
      rw [h0]; exact binomPmfZ_nonneg_w274 m 0
    · have hk0 : 0 ≤ k := by omega
      have hkeq : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk0).symm
      have hk1eq : k + 1 = ((k.toNat + 1 : ℕ) : ℤ) := by omega
      rw [hk1eq, hkeq]
      exact (hstep_cmp k.toNat (by omega)).1 (by omega)
  have hdec : ∀ k ∈ Finset.Icc (jStar : ℤ) (m : ℤ),
      |binomPmfZ m (k + 1) - binomPmfZ m k| = binomPmfZ m k - binomPmfZ m (k + 1) := by
    intro k hk; have ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    rw [abs_of_nonpos, neg_sub]; refine sub_nonpos.mpr ?_
    by_cases hm_eq : k = (m : ℤ)
    · subst hm_eq
      have h0 : binomPmfZ m ((m : ℤ) + 1) = 0 := by
        unfold binomPmfZ; rw [ite_eq_right]; intro h; have := h.2; omega
      rw [h0]; exact binomPmfZ_nonneg_w274 m m
    · have hk0 : 0 ≤ k := by omega
      have hkeq : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk0).symm
      have hk1eq : k + 1 = ((k.toNat + 1 : ℕ) : ℤ) := by omega
      rw [hk1eq, hkeq]
      exact (hstep_cmp k.toNat (by omega)).2 (by omega)
  have htel : ∀ (a b : ℤ) (hab : a ≤ b) (F : ℤ → ℝ),
      ∑ k ∈ Finset.Icc a (b - 1), (F (k + 1) - F k) = F b - F a := by
    intro a b hab F
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
    have hb_eq : b = a + (n : ℤ) := by omega
    subst hb_eq
    induction n with
    | zero =>
      have : Finset.Icc a (a + ((0 : ℕ) : ℤ) - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty]; simp
    | succ n ih =>
      have hI : Finset.Icc a (a + ((n + 1 : ℕ) : ℤ) - 1) =
          insert (a + (n : ℤ)) (Finset.Icc a (a + (n : ℤ) - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
      have hnot : a + (n : ℤ) ∉ Finset.Icc a (a + (n : ℤ) - 1) := by simp
      rw [hI, Finset.sum_insert hnot, ih (by omega) (by omega)]
      push_cast; ring
  rw [Finset.sum_congr rfl hinc, Finset.sum_congr rfl hdec,
    htel (-1) (jStar : ℤ) (by omega) (binomPmfZ m)]
  have hdec_tel : ∑ k ∈ Finset.Icc (jStar : ℤ) (m : ℤ), (binomPmfZ m k - binomPmfZ m (k + 1)) =
      binomPmfZ m (jStar : ℤ) - binomPmfZ m ((m : ℤ) + 1) := by
    have h1 := htel (jStar : ℤ) ((m : ℤ) + 1) (by omega) (fun k => -binomPmfZ m k)
    simp only [add_sub_cancel_right] at h1
    have h2 : ∑ k ∈ Finset.Icc (jStar : ℤ) (m : ℤ), (binomPmfZ m k - binomPmfZ m (k + 1)) =
        ∑ k ∈ Finset.Icc (jStar : ℤ) (m : ℤ), (-binomPmfZ m (k + 1) - -binomPmfZ m k) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [h2, h1]; ring
  rw [hdec_tel]
  have hneg1 : binomPmfZ m (-1) = 0 := by unfold binomPmfZ; simp
  have hm1 : binomPmfZ m ((m : ℤ) + 1) = 0 := by
    unfold binomPmfZ; rw [ite_eq_right]; intro h; have := h.2; omega
  rw [hneg1, hm1, sub_zero]
  have hmode := binomPmfZ_le_mode_w274 m hm (jStar : ℤ)
  have h2div : 2 * (1 / Real.sqrt (m : ℝ)) = 2 / Real.sqrt (m : ℝ) := by ring
  linarith

/-- Exact Binomial unimodality equidistribution mod `M` (Wave 273B Eq. (1.2)):
`P(a + Bin(m, p_c) ≡ r (mod M)) ≤ 1 / M + 2 / √m` for ALL `m ≥ 1`, `M ≥ 1`, `a : ℕ`, `r : Fin M`. -/
private lemma binom_mod_equidist_w274 (m M a : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M) (r : Fin M) :
    ∑ w ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun w => (a + countTrue w) % M = r.val),
      bitProb w ≤ 1 / (M : ℝ) + 2 / Real.sqrt (m : ℝ) := by
  -- Express the `Bool`-string filter sum via `binomPmfZ m`!
  have hcard_binom : ∀ j : ℕ, j ≤ m →
      ∑ w ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun w => countTrue w = j), bitProb w =
        binomPmfZ m (j : ℤ) := by
    intro j hj
    have hconst : ∀ w ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun w => countTrue w = j),
        bitProb w = p_c ^ j * q_c ^ (m - j) := by
      intro w hw
      have hcnt : countTrue w = j := (Finset.mem_filter.mp hw).2
      unfold bitProb
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => w i = true)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin m => w i = true),
            (if w i = true then p_c else q_c) = p_c ^ j := by
        have hc : (Finset.univ.filter (fun i : Fin m => w i = true)).card = j := hcnt
        calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin m => w i = true), p_c :=
              Finset.prod_congr rfl fun i hi => ite_eq_left (Finset.mem_filter.mp hi).2
          _ = p_c ^ j := by rw [Finset.prod_const, hc]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ w i = true),
            (if w i = true then p_c else q_c) = q_c ^ (m - j) := by
        have hc : (Finset.univ.filter (fun i : Fin m => ¬ w i = true)).card = m - j := by
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
            (p := fun i => w i = true)
          simp only [Finset.card_univ, Fintype.card_fin] at htot
          have : (Finset.univ.filter (fun i : Fin m => w i = true)).card = j := hcnt
          omega
        calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin m => ¬ w i = true), q_c :=
              Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2
          _ = q_c ^ (m - j) := by rw [Finset.prod_const, hc]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcnt_card : ((Finset.univ : Finset (Fin m → Bool)).filter (fun w => countTrue w = j)).card =
        m.choose j := by
      have hbij : ((Finset.univ : Finset (Fin m → Bool)).filter (fun w => countTrue w = j)).card =
          ((Finset.univ : Finset (Fin m)).powersetCard j).card := by
        refine Finset.card_bij (fun w _ => Finset.univ.filter (fun i : Fin m => w i = true)) ?_ ?_ ?_
        · intro w hw; rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
        · intro w₁ _ w₂ _ heq; ext i
          have hiff : i ∈ Finset.univ.filter (fun i : Fin m => w₁ i = true) ↔
              i ∈ Finset.univ.filter (fun i : Fin m => w₂ i = true) := by rw [heq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiff
          cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all
        · intro S hS
          rw [Finset.mem_powersetCard] at hS
          refine ⟨fun i => decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · unfold countTrue; convert hS.2 using 1; congr 1; ext i; simp
          · ext i; simp
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcnt_card]; unfold binomPmfZ; simp [hj]; ring
  let f : Fin M → ℝ := fun s =>
    ∑ j ∈ (Finset.range (m + 1)).filter (fun j => (a + j) % M = s.val), binomPmfZ m (j : ℤ)
  have hf_eq : ∀ s : Fin M,
      ∑ w ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun w => (a + countTrue w) % M = s.val),
        bitProb w = f s := by
    intro s
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin m → Bool)).filter (fun w => (a + countTrue w) % M = s.val))
      (t := (Finset.range (m + 1)).filter (fun j => (a + j) % M = s.val))
      (g := countTrue)
      (fun w hw => by
        have hc : countTrue w ≤ m := by
          calc countTrue w ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = m := by simp
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hw).2⟩)
      bitProb
    rw [← hfib]; refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    have hmod_j : (a + j) % M = s.val := (Finset.mem_filter.mp hj).2
    have hfilt : ((Finset.univ : Finset (Fin m → Bool)).filter (fun w => (a + countTrue w) % M = s.val)).filter
        (fun w => countTrue w = j) =
        (Finset.univ : Finset (Fin m → Bool)).filter (fun w => countTrue w = j) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hmod_j, h⟩⟩
    rw [hfilt, hcard_binom j hj_le]
  have hsum_f : ∑ s : Fin M, f s = 1 := by
    simp_rw [← hf_eq]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin m → Bool))) (t := (Finset.univ : Finset (Fin M)))
      (g := fun w => (⟨(a + countTrue w) % M, Nat.mod_lt _ (by omega)⟩ : Fin M))
      (fun _ _ => Finset.mem_univ _) bitProb
    rw [← sum_bitProb_eq_one_w274 m, ← hfib]
    refine Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr (by ext w; simp [Fin.ext_iff]) fun _ _ => rfl
  -- Pairwise difference bound: `f r - f i ≤ TV(binomPmfZ m) ≤ 2 / √m`!
  have hdiff : ∀ i : Fin M, f r - f i ≤ 2 / Real.sqrt (m : ℝ) := by
    intro i
    set d : ℕ := (r.val + M - i.val) % M
    have hd_lt : d < M := Nat.mod_lt _ (by omega)
    set r0 : ℕ := (r.val + M - a % M) % M
    have hr0_lt : r0 < M := Nat.mod_lt _ (by omega)
    set Q : ℕ := m / M + 4
    let t_of : ℕ → ℤ := fun q => ((q : ℤ) - 1) * (M : ℤ) + (r0 : ℤ)
    -- Clean universal residue-sum formula over `q ∈ Finset.range Q` for ANY shift `c : ℕ` (`c < M`)!
    have hshift_eq : ∀ (s : Fin M) (c : ℕ), c < M →
        (∀ j : ℕ, (a + j) % M = s.val ↔ (j + c) % M = r0) →
        f s = ∑ q ∈ Finset.range Q, binomPmfZ m (t_of q - (c : ℤ)) := by
      intro s c hc hiff
      have h1 : f s = ∑ q ∈ (Finset.range Q).filter (fun q => 0 ≤ t_of q - (c : ℤ) ∧ (t_of q - (c : ℤ)).toNat ≤ m),
          binomPmfZ m (t_of q - (c : ℤ)) := by
        dsimp only [f]
        refine Finset.sum_bij (fun j _ => (j + c) / M + 1) ?_ ?_ ?_ ?_
        · intro j hj
          have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
          have hjc_mod : (j + c) % M = r0 := (hiff j).mp (Finset.mem_filter.mp hj).2
          have ht_eq : t_of ((j + c) / M + 1) - (c : ℤ) = (j : ℤ) := by
            dsimp only [t_of]; push_cast
            have hda : M * ((j + c) / M) + r0 = j + c := by rw [← hjc_mod]; exact Nat.div_add_mod (j + c) M
            have hdaZ : ((j + c) / M : ℤ) * (M : ℤ) + (r0 : ℤ) = (j : ℤ) + (c : ℤ) := by
              exact_mod_cast (by linarith : (j + c) / M * M + r0 = j + c)
            linarith
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩
          · have hle1 : (j + c) / M ≤ (m + M) / M := Nat.div_le_div_right (by omega)
            have hdivM : (m + M) / M = m / M + 1 := Nat.add_div_right m (by omega)
            dsimp only [Q]; omega
          · rw [ht_eq]; omega
          · rw [ht_eq]; simpa using hj_le
        · intro j₁ hj₁ j₂ hj₂ heq
          have hm1 : (j₁ + c) % M = r0 := (hiff j₁).mp (Finset.mem_filter.mp hj₁).2
          have hm2 : (j₂ + c) % M = r0 := (hiff j₂).mp (Finset.mem_filter.mp hj₂).2
          have hq : (j₁ + c) / M = (j₂ + c) / M := by omega
          have hda1 := Nat.div_add_mod (j₁ + c) M
          have hda2 := Nat.div_add_mod (j₂ + c) M
          rw [hm1] at hda1; rw [hm2, ← hq] at hda2; omega
        · intro q hq
          have ⟨_, ht0, htm⟩ := Finset.mem_filter.mp hq
          have hq1 : 1 ≤ q := by
            by_contra hq0; have hqz : q = 0 := by omega
            subst hqz; dsimp only [t_of] at ht0; omega
          have htn_add : (t_of q - (c : ℤ)).toNat + c = (q - 1) * M + r0 := by
            have hZ : (((t_of q - (c : ℤ)).toNat + c : ℕ) : ℤ) = (((q - 1) * M + r0 : ℕ) : ℤ) := by
              rw [Nat.cast_add, Int.toNat_of_nonneg ht0, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one]
              dsimp only [t_of]; ring
            exact_mod_cast hZ
          refine ⟨(t_of q - (c : ℤ)).toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
          · exact (hiff _).mpr (by rw [htn_add, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr0_lt])
          · rw [htn_add, Nat.mul_comm (q - 1) M, Nat.mul_add_div (by omega : 0 < M), Nat.div_eq_of_lt hr0_lt]; omega
        · intro j hj
          have hjc_mod : (j + c) % M = r0 := (hiff j).mp (Finset.mem_filter.mp hj).2
          congr 1; dsimp only [t_of]; push_cast
          have hda : M * ((j + c) / M) + r0 = j + c := by rw [← hjc_mod]; exact Nat.div_add_mod (j + c) M
          have hdaZ : ((j + c) / M : ℤ) * (M : ℤ) + (r0 : ℤ) = (j : ℤ) + (c : ℤ) := by
            exact_mod_cast (by linarith : (j + c) / M * M + r0 = j + c)
          linarith
      rw [h1]; refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot => ?_
      have hbad : ¬ (0 ≤ t_of q - (c : ℤ) ∧ (t_of q - (c : ℤ)).toNat ≤ m) :=
        fun h => hnot (Finset.mem_filter.mpr ⟨by assumption, h⟩)
      unfold binomPmfZ; rw [ite_eq_right hbad]
    have hfr_eq : f r = ∑ q ∈ Finset.range Q, binomPmfZ m (t_of q) := by
      have h0 := hshift_eq r 0 (by omega) fun j => by
        have : NeZero M := ⟨by omega⟩
        have hlt_a := Nat.mod_lt a (by omega : 0 < M)
        have hr0z : (r0 : ZMod M) = (r.val : ZMod M) - (a : ZMod M) := by
          dsimp only [r0]; rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
            add_zero, ZMod.natCast_mod]
        constructor
        · intro hmod
          have h1 : (((j + 0) % M : ℕ) : ZMod M) = (r0 : ZMod M) := by
            rw [add_zero, ZMod.natCast_mod, hr0z]
            have ha := congrArg (fun n : ℕ => (n : ZMod M)) hmod
            rw [ZMod.natCast_mod, Nat.cast_add] at ha; linear_combination ha
          have hv := congrArg ZMod.val h1
          rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hr0_lt] at hv
        · intro hmod
          have h1 : (((a + j) % M : ℕ) : ZMod M) = (r.val : ZMod M) := by
            rw [ZMod.natCast_mod, Nat.cast_add]
            have hj := congrArg (fun n : ℕ => (n : ZMod M)) hmod
            rw [add_zero, ZMod.natCast_mod] at hj; linear_combination hj + hr0z
          have hv := congrArg ZMod.val h1
          rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt r.isLt] at hv
      simpa using h0
    have hfi_eq : f i = ∑ q ∈ Finset.range Q, binomPmfZ m (t_of q - (d : ℤ)) := by
      refine hshift_eq i d hd_lt fun j => ?_
      have : NeZero M := ⟨by omega⟩
      have hlt_a := Nat.mod_lt a (by omega : 0 < M)
      have hdz : (d : ZMod M) = (r.val : ZMod M) - (i.val : ZMod M) := by
        dsimp only [d]; rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
      have hr0z : (r0 : ZMod M) = (r.val : ZMod M) - (a : ZMod M) := by
        dsimp only [r0]; rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
          add_zero, ZMod.natCast_mod]
      constructor
      · intro hmod
        have h1 : (((j + d) % M : ℕ) : ZMod M) = (r0 : ZMod M) := by
          rw [ZMod.natCast_mod, Nat.cast_add, hdz, hr0z]
          have ha := congrArg (fun n : ℕ => (n : ZMod M)) hmod
          rw [ZMod.natCast_mod, Nat.cast_add] at ha; linear_combination ha
        have hv := congrArg ZMod.val h1
        rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt hr0_lt] at hv
      · intro hmod
        have h1 : (((a + j) % M : ℕ) : ZMod M) = (i.val : ZMod M) := by
          rw [ZMod.natCast_mod, Nat.cast_add]
          have hj := congrArg (fun n : ℕ => (n : ZMod M)) hmod
          rw [ZMod.natCast_mod, Nat.cast_add] at hj; linear_combination hj - hdz + hr0z
        have hv := congrArg ZMod.val h1
        rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_natCast_of_lt i.isLt] at hv
    rw [hfr_eq, hfi_eq, ← Finset.sum_sub_distrib]
    have htel_q : ∀ q : ℕ, binomPmfZ m (t_of q) - binomPmfZ m (t_of q - (d : ℤ)) ≤
        ∑ l ∈ Finset.range d, |binomPmfZ m (t_of q - (d : ℤ) + (l : ℤ) + 1) -
          binomPmfZ m (t_of q - (d : ℤ) + (l : ℤ))| := by
      intro q
      have hsum_eq : ∑ l ∈ Finset.range d,
          (binomPmfZ m (t_of q - (d : ℤ) + (l : ℤ) + 1) - binomPmfZ m (t_of q - (d : ℤ) + (l : ℤ))) =
          binomPmfZ m (t_of q) - binomPmfZ m (t_of q - (d : ℤ)) := by
        have hrec : ∀ n : ℕ, ∑ l ∈ Finset.range n,
            (binomPmfZ m (t_of q - (d : ℤ) + (l : ℤ) + 1) - binomPmfZ m (t_of q - (d : ℤ) + (l : ℤ))) =
            binomPmfZ m (t_of q - (d : ℤ) + (n : ℤ)) - binomPmfZ m (t_of q - (d : ℤ)) := by
          intro n; induction n with
          | zero => simp
          | succ n ihn => rw [Finset.sum_range_succ, ihn]; push_cast; ring
        simpa using hrec d
      rw [← hsum_eq]
      exact Finset.sum_le_sum fun l _ => le_abs_self _
    have hinj_ql : ∀ p₁ ∈ (Finset.range Q ×ˢ Finset.range d), ∀ p₂ ∈ (Finset.range Q ×ˢ Finset.range d),
        t_of p₁.1 - (d : ℤ) + (p₁.2 : ℤ) = t_of p₂.1 - (d : ℤ) + (p₂.2 : ℤ) → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hl1 := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
      have hl2 := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
      dsimp only [t_of] at heq
      have hq_eq : p₁.1 = p₂.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((p₂.1 : ℤ) - (p₁.1 : ℤ)) * (M : ℤ) ≥ (M : ℤ) := by nlinarith
          linarith
        · have : ((p₁.1 : ℤ) - (p₂.1 : ℤ)) * (M : ℤ) ≥ (M : ℤ) := by nlinarith
          linarith
      have hl_eq : p₁.2 = p₂.2 := by rw [hq_eq] at heq; omega
      exact Prod.ext hq_eq hl_eq
    set Img := (Finset.range Q ×ˢ Finset.range d).image (fun p : ℕ × ℕ => t_of p.1 - (d : ℤ) + (p.2 : ℤ))
    have hsum_img : ∑ q ∈ Finset.range Q, ∑ l ∈ Finset.range d,
          |binomPmfZ m (t_of q - (d : ℤ) + (l : ℤ) + 1) - binomPmfZ m (t_of q - (d : ℤ) + (l : ℤ))| =
        ∑ k ∈ Img, |binomPmfZ m (k + 1) - binomPmfZ m k| := by
      rw [← Finset.sum_product']
      exact (Finset.sum_image (f := fun k : ℤ => |binomPmfZ m (k + 1) - binomPmfZ m k|) hinj_ql).symm
    have hzero_out : ∑ k ∈ Img, |binomPmfZ m (k + 1) - binomPmfZ m k| ≤
        ∑ k ∈ Finset.Icc (-1 : ℤ) (m : ℤ), |binomPmfZ m (k + 1) - binomPmfZ m k| := by
      have hfilt : ∑ k ∈ Img, |binomPmfZ m (k + 1) - binomPmfZ m k| =
          ∑ k ∈ Img.filter (fun k => k ∈ Finset.Icc (-1 : ℤ) (m : ℤ)), |binomPmfZ m (k + 1) - binomPmfZ m k| := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
        have hnotI : ¬ (-1 ≤ k ∧ k ≤ (m : ℤ)) := fun h =>
          hnot (Finset.mem_filter.mpr ⟨hk, Finset.mem_Icc.mpr h⟩)
        have h1 : binomPmfZ m (k + 1) = 0 := by unfold binomPmfZ; rw [ite_eq_right]; intro h; omega
        have h2 : binomPmfZ m k = 0 := by unfold binomPmfZ; rw [ite_eq_right]; intro h; omega
        rw [h1, h2, sub_self, abs_zero]
      rw [hfilt]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.mp hk).2)
        (fun _ _ _ => abs_nonneg _)
    exact le_trans (Finset.sum_le_sum fun q _ => htel_q q)
      (hsum_img ▸ le_trans hzero_out (binomPmfZ_total_variation_w274 m hm))
  -- Average `f r - f i ≤ 2 / √m` over `i : Fin M`!
  rw [hf_eq r]
  have hsum_diff : (M : ℝ) * f r - 1 ≤ (M : ℝ) * (2 / Real.sqrt (m : ℝ)) := by
    have h1 : ∑ i : Fin M, (f r - f i) ≤ ∑ _i : Fin M, (2 / Real.sqrt (m : ℝ)) :=
      Finset.sum_le_sum fun i _ => hdiff i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul, hsum_f] at h1
    exact h1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdiv := div_le_div_of_nonneg_right hsum_diff hM_pos.le
  rw [sub_div, mul_div_cancel_left₀ _ hM_pos.ne', mul_div_cancel_left₀ _ hM_pos.ne'] at hdiv
  linarith

/-- Elementary Doob Low-Height Exclusion (Wave 273B Eq. (1.3)):
`∑_{b : H(m₁) ≤ A} doobW x b ≤ (A + 1)² / √m₁` for all `1 ≤ m₁ ≤ B` and `A ≥ 1`. -/
private lemma doobW_low_height_bound_w274 {B : ℕ} (x A : ℝ) (m₁ : ℕ)
    (_hx : 0 < x) (hA : 1 ≤ A) (hm₁ : 1 ≤ m₁) (hmB : m₁ ≤ B) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin B → Bool => prefHeight x b m₁ ≤ A), doobW x b ≤
      (A + 1) ^ 2 / Real.sqrt (m₁ : ℝ) := by
  obtain ⟨hth_lo, _, hp_lo, _, hq_lo, _, _, _⟩ := theta_p_q_brackets_w274
  let proj : (Fin B → Bool) → (Fin m₁ → Bool) := fun b i => b ⟨i.val, by omega⟩
  have hheight_proj : ∀ b : Fin B → Bool, prefHeight x b m₁ = prefHeight x (proj b) m₁ := by
    intro b; unfold prefHeight; congr 2; congr 1
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
    · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
    · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, by ext; rfl⟩
  let GoodPre : Finset (Fin m₁ → Bool) := Finset.univ.filter (fun pre => prefHeight x pre m₁ ≤ A)
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun b : Fin B → Bool => prefHeight x b m₁ ≤ A))
    (t := GoodPre) (g := proj)
    (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hheight_proj b]; exact (Finset.mem_filter.mp hb).2⟩)
    (doobW x)
  rw [← hfib]
  have hpre_le : ∀ pre ∈ GoodPre,
      ∑ b ∈ (Finset.univ.filter (fun b : Fin B → Bool => prefHeight x b m₁ ≤ A)).filter (fun b => proj b = pre),
        doobW x b ≤
      if 0 < prefHeight x pre m₁ then bitProb pre * (A + 1) else 0 := by
    intro pre hpre
    have hfilt_eq : (Finset.univ.filter (fun b : Fin B → Bool => prefHeight x b m₁ ≤ A)).filter (fun b => proj b = pre) =
        Finset.univ.filter (fun b : Fin B → Bool => ∀ i : Fin m₁, b ⟨i.val, by omega⟩ = pre i) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj, funext_iff]
      exact ⟨fun h => h.2, fun h => ⟨by rw [hheight_proj b, show proj b = pre from funext h]; exact (Finset.mem_filter.mp hpre).2, h⟩⟩
    rw [hfilt_eq, sum_doobW_fiber_w274 hmB x pre]
    by_cases hs : prefSurv x pre
    · rw [ite_eq_left hs, ite_eq_left (hs m₁ le_rfl)]
      have hsand := (theorem_doob_h_transform_ballot_sandwich.1 (B - m₁) false false (prefHeight x pre m₁) (hs m₁ le_rfl)).2
      change doobH (B - m₁) (prefHeight x pre m₁) ≤ prefHeight x pre m₁ + 1 at hsand
      have hleA : prefHeight x pre m₁ ≤ A := (Finset.mem_filter.mp hpre).2
      exact mul_le_mul_of_nonneg_left (by linarith) (bitProb_nonneg_w274 pre)
    · rw [ite_eq_right hs]; split_ifs
      · exact mul_nonneg (bitProb_nonneg_w274 pre) (by linarith)
      · exact le_rfl
  refine le_trans (Finset.sum_le_sum hpre_le) ?_
  -- Group `pre ∈ GoodPre` with `0 < prefHeight x pre m₁ ≤ A` by `k = countTrue pre`!
  set Kset : Finset ℕ := (Finset.range (m₁ + 1)).filter (fun k =>
    0 < x + (m₁ : ℝ) - (k : ℝ) * θ_c ∧ x + (m₁ : ℝ) - (k : ℝ) * θ_c ≤ A)
  have hKcard : (Kset.card : ℝ) ≤ A + 1 := by
    by_cases hne : Kset.Nonempty
    · set k_min := Kset.min' hne
      set k_max := Kset.max' hne
      have hmin_mem := Finset.min'_mem Kset hne
      have hmax_mem := Finset.max'_mem Kset hne
      have h1 := (Finset.mem_filter.mp hmin_mem).2.2
      have h2 := (Finset.mem_filter.mp hmax_mem).2.1
      have hdiff : ((k_max : ℝ) - (k_min : ℝ)) * θ_c < A := by linarith
      have hdiff_lt : (k_max : ℝ) - (k_min : ℝ) < A := by
        have hle : k_min ≤ k_max := Finset.min'_le Kset k_max hmax_mem
        have hnn : 0 ≤ (k_max : ℝ) - (k_min : ℝ) := sub_nonneg.mpr (by exact_mod_cast hle)
        nlinarith
      have hsub : Kset ⊆ Finset.Icc k_min k_max := fun k hk =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le Kset k hk, Finset.le_max' Kset k hk⟩
      have hle : k_min ≤ k_max := Finset.min'_le Kset k_max hmax_mem
      have hcard_le : Kset.card ≤ k_max - k_min + 1 := by
        have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
      have hcardR : (Kset.card : ℝ) ≤ ((k_max : ℝ) - (k_min : ℝ)) + 1 := by
        have : (Kset.card : ℝ) ≤ ((k_max - k_min + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
        rwa [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one] at this
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; linarith
  have hpref_cnt : ∀ pre : Fin m₁ → Bool,
      prefHeight x pre m₁ = x + (m₁ : ℝ) - (countTrue pre : ℝ) * θ_c := by
    intro pre; unfold prefHeight countTrue; congr 2; congr 1; congr 1; ext i; simp
  have hsum_k : ∑ pre ∈ GoodPre, (if 0 < prefHeight x pre m₁ then bitProb pre * (A + 1) else 0) ≤
      (A + 1) * ∑ k ∈ Kset, ∑ pre ∈ (Finset.univ : Finset (Fin m₁ → Bool)).filter (fun pre => countTrue pre = k),
        bitProb pre := by
    have hfilt : ∑ pre ∈ GoodPre, (if 0 < prefHeight x pre m₁ then bitProb pre * (A + 1) else 0) =
        ∑ pre ∈ GoodPre.filter (fun pre => 0 < prefHeight x pre m₁), (A + 1) * bitProb pre := by
      symm; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun pre _ => by split_ifs <;> ring
    rw [hfilt, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hfib2 := Finset.sum_fiberwise_of_maps_to
      (s := GoodPre.filter (fun pre => 0 < prefHeight x pre m₁))
      (t := Kset) (g := countTrue)
      (fun pre hpre => by
        have ⟨hg, hpos⟩ := Finset.mem_filter.mp hpre
        have hleA := (Finset.mem_filter.mp hg).2
        rw [hpref_cnt pre] at hpos hleA
        have hc : countTrue pre ≤ m₁ := by
          calc countTrue pre ≤ (Finset.univ : Finset (Fin m₁)).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = m₁ := by simp
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpos, hleA⟩)
      bitProb
    rw [← hfib2]
    exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum_of_subset_of_nonneg
      (fun pre hpre => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpre).2⟩)
      (fun pre _ _ => bitProb_nonneg_w274 pre)
  have hslice_le : ∀ k ∈ Kset,
      ∑ pre ∈ (Finset.univ : Finset (Fin m₁ → Bool)).filter (fun pre => countTrue pre = k), bitProb pre ≤
        1 / Real.sqrt (m₁ : ℝ) := by
    intro k hk
    have hk_le : k ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    have hconst : ∀ pre ∈ (Finset.univ : Finset (Fin m₁ → Bool)).filter (fun pre => countTrue pre = k),
        bitProb pre = p_c ^ k * q_c ^ (m₁ - k) := by
      intro pre hpre
      have hcnt : countTrue pre = k := (Finset.mem_filter.mp hpre).2
      unfold bitProb
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m₁ => pre i = true)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin m₁ => pre i = true),
            (if pre i = true then p_c else q_c) = p_c ^ k := by
        calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin m₁ => pre i = true), p_c :=
              Finset.prod_congr rfl fun i hi => ite_eq_left (Finset.mem_filter.mp hi).2
          _ = p_c ^ k := by rw [Finset.prod_const]; exact congrArg (p_c ^ ·) hcnt
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin m₁ => ¬ pre i = true),
            (if pre i = true then p_c else q_c) = q_c ^ (m₁ - k) := by
        have hc : (Finset.univ.filter (fun i : Fin m₁ => ¬ pre i = true)).card = m₁ - k := by
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m₁)))
            (p := fun i => pre i = true)
          simp only [Finset.card_univ, Fintype.card_fin] at htot
          have : (Finset.univ.filter (fun i : Fin m₁ => pre i = true)).card = k := hcnt
          omega
        calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin m₁ => ¬ pre i = true), q_c :=
              Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2
          _ = q_c ^ (m₁ - k) := by rw [Finset.prod_const, hc]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcnt_card : ((Finset.univ : Finset (Fin m₁ → Bool)).filter (fun pre => countTrue pre = k)).card =
        m₁.choose k := by
      have hbij : ((Finset.univ : Finset (Fin m₁ → Bool)).filter (fun pre => countTrue pre = k)).card =
          ((Finset.univ : Finset (Fin m₁)).powersetCard k).card := by
        refine Finset.card_bij (fun pre _ => Finset.univ.filter (fun i : Fin m₁ => pre i = true)) ?_ ?_ ?_
        · intro pre hpre; rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hpre).2⟩
        · intro w₁ _ w₂ _ heq; ext i
          have hiff : i ∈ Finset.univ.filter (fun i : Fin m₁ => w₁ i = true) ↔
              i ∈ Finset.univ.filter (fun i : Fin m₁ => w₂ i = true) := by rw [heq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiff
          cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all
        · intro S hS; rw [Finset.mem_powersetCard] at hS
          refine ⟨fun i => decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · unfold countTrue; convert hS.2 using 1; congr 1; ext i; simp
          · ext i; simp
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcnt_card, ← mul_assoc]
    have hb := theorem_binomial_mode_point_bound m₁ hm₁ k hk_le
    have hsq_pos : 0 < Real.sqrt (m₁ : ℝ) := Real.sqrt_pos.mpr (by positivity)
    exact le_trans hb (div_le_div_of_nonneg_right (by norm_num) hsq_pos.le)
  calc _ ≤ (A + 1) * ∑ k ∈ Kset, ∑ pre ∈ (Finset.univ : Finset (Fin m₁ → Bool)).filter (fun pre => countTrue pre = k),
            bitProb pre := hsum_k
    _ ≤ (A + 1) * ∑ _k ∈ Kset, (1 / Real.sqrt (m₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hslice_le) (by linarith)
    _ = (A + 1) * ((Kset.card : ℝ) * (1 / Real.sqrt (m₁ : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A + 1) * ((A + 1) * (1 / Real.sqrt (m₁ : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKcard (by positivity)) (by linarith)
    _ = (A + 1) ^ 2 / Real.sqrt (m₁ : ℝ) := by ring

/-- Elementary perturbation bound for products in `[0, 1]`:
`∏ i ∈ s, (a i + γ) ≤ ∏ i ∈ s, a i + s.card * (1 + γ) ^ s.card * γ`. -/
private lemma prod_add_le_prod_add_err_w274 {ι : Type*} (s : Finset ι) (a : ι → ℝ) (γ : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hγ : 0 ≤ γ) :
    ∏ i ∈ s, (a i + γ) ≤ ∏ i ∈ s, a i + (s.card : ℝ) * (1 + γ) ^ s.card * γ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have ha' : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have ⟨hax0, hax1⟩ := ha x (Finset.mem_insert_self x s)
    have hp_le : ∏ i ∈ s, (a i + γ) ≤ (1 + γ) ^ s.card := by
      calc ∏ i ∈ s, (a i + γ) ≤ ∏ _i ∈ s, (1 + γ) :=
            prod_le_prod_real_w274 s _ _ (fun i hi => by linarith [(ha' i hi).1]) (fun i hi => by linarith [(ha' i hi).2])
        _ = (1 + γ) ^ s.card := Finset.prod_const _
    have h1g : 1 ≤ 1 + γ := by linarith
    have hpow_le : (1 + γ) ^ s.card ≤ (1 + γ) ^ (s.card + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : 0 ≤ 1 + γ) s.card]
    have hih := ih ha'
    push_cast
    calc (a x + γ) * ∏ i ∈ s, (a i + γ)
        = a x * ∏ i ∈ s, (a i + γ) + γ * ∏ i ∈ s, (a i + γ) := by ring
      _ ≤ a x * (∏ i ∈ s, a i + (s.card : ℝ) * (1 + γ) ^ s.card * γ) + γ * (1 + γ) ^ s.card :=
          add_le_add (mul_le_mul_of_nonneg_left hih hax0) (mul_le_mul_of_nonneg_left hp_le hγ)
      _ ≤ a x * ∏ i ∈ s, a i + 1 * ((s.card : ℝ) * (1 + γ) ^ s.card * γ) + γ * (1 + γ) ^ s.card := by
          have hnn : 0 ≤ (s.card : ℝ) * (1 + γ) ^ s.card * γ := by positivity
          nlinarith
      _ = a x * ∏ i ∈ s, a i + ((s.card : ℝ) + 1) * (1 + γ) ^ s.card * γ := by ring
      _ ≤ a x * ∏ i ∈ s, a i + ((s.card : ℝ) + 1) * (1 + γ) ^ (s.card + 1) * γ := by
          have hnn : 0 ≤ ((s.card : ℝ) + 1) * γ := by positivity
          nlinarith

/-- Exact `p = 1` odd-Haar first-moment exponential decay on `isActiveWin9` (Wave 273B Step 4):
reuses `Wave271.theorem_bit_by_bit_cs_odd_haar_martingale` directly at `p = 1` (`R = 1, s = 1`)
plus disjoint 9-bit Bernoulli independence! -/
private lemma win9_p1_odd_haar_decay_w274 (T : ℕ) (hT : 16 ≤ T) :
    (1 / (2 ^ (T - 1) : ℝ)) *
      ∑ w₀ ∈ oddCoset T 1 1,
        ∑ w₂ : Fin (T + 4) → Bool, bitProb w₂ *
          ∏ t ∈ (Finset.Icc 5 T).filter (fun t => isActiveWin9 w₂ t),
            |Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))| ≤
    (1 - 1 / 8000 : ℝ) ^ ((T - 4) / 9) := by
  obtain ⟨_, _, hp_lo, _, hq_lo, _, _, _⟩ := theta_p_q_brackets_w274
  have ⟨hrho_lo, hrho_hi⟩ := rho9_bounds_w274
  rw [Finset.sum_comm, Finset.mul_sum]
  -- For each fixed `w₂`, apply `theorem_bit_by_bit_cs_odd_haar_martingale` at `R = 1, s = 1`!
  have hinner : ∀ w₂ : Fin (T + 4) → Bool,
      (1 / (2 ^ (T - 1) : ℝ)) * ∑ w₀ ∈ oddCoset T 1 1,
        bitProb w₂ * ∏ t ∈ (Finset.Icc 5 T).filter (fun t => isActiveWin9 w₂ t),
          |Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))| ≤
      bitProb w₂ * (1 / Real.sqrt 2 : ℝ) ^ ((Finset.Icc 5 T).filter (fun t => isActiveWin9 w₂ t)).card := by
    intro w₂
    rw [← Finset.mul_sum, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (bitProb_nonneg_w274 w₂)
    let k_sc : Fin (T - 1) → ℕ := fun j =>
      if 5 ≤ j.val + 2 ∧ isActiveWin9 w₂ (j.val + 2) then 1 else 0
    let c_sc : (j : Fin (T - 1)) → Fin (k_sc j) → ℤ := fun j _ =>
      (3 : ℤ) ^ countLe w₂ (j.val + 2)
    have hc_odd : ∀ j i, Odd (c_sc j i) := fun j i => Odd.pow ⟨1, by norm_num⟩
    have hprod_eq : ∀ w₀ : ZMod (2 ^ T),
        ∏ t ∈ (Finset.Icc 5 T).filter (fun t => isActiveWin9 w₂ t),
          |Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))| =
        ∏ j : Fin (T - 1), ∏ i : Fin (k_sc j),
          |Real.cos (Real.pi * (c_sc j i : ℝ) * (w₀.val : ℝ) / (2 ^ (1 + 1 + j.val) : ℝ))| := by
      intro w₀
      let J_act := (Finset.univ : Finset (Fin (T - 1))).filter (fun j => 5 ≤ j.val + 2 ∧ isActiveWin9 w₂ (j.val + 2))
      have hrhs : ∏ j : Fin (T - 1), ∏ i : Fin (k_sc j),
            |Real.cos (Real.pi * (c_sc j i : ℝ) * (w₀.val : ℝ) / (2 ^ (1 + 1 + j.val) : ℝ))| =
          ∏ j ∈ J_act,
            |Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ (j.val + 2)) * (w₀.val : ℝ) / (2 ^ (j.val + 2) : ℝ))| := by
        rw [← Finset.prod_subset (Finset.subset_univ J_act)]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hcond := (Finset.mem_filter.mp hj).2
          have hk1 : k_sc j = 1 := ite_eq_left hcond
          have hsub : ∏ i : Fin (k_sc j),
              |Real.cos (Real.pi * (c_sc j i : ℝ) * (w₀.val : ℝ) / (2 ^ (1 + 1 + j.val) : ℝ))| =
              |Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ (j.val + 2)) * (w₀.val : ℝ) / (2 ^ (j.val + 2) : ℝ))| := by
            rw [Fintype.prod_equiv (finCongr hk1) _ (fun _ : Fin 1 =>
              |Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ (j.val + 2)) * (w₀.val : ℝ) / (2 ^ (j.val + 2) : ℝ))|)
              (fun _ => by dsimp [c_sc]; push_cast; rw [show 1 + 1 + j.val = j.val + 2 by omega])]
            simp
          exact hsub
        · intro j _ hj
          have hnot : ¬ (5 ≤ j.val + 2 ∧ isActiveWin9 w₂ (j.val + 2)) :=
            fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hk0 : k_sc j = 0 := ite_eq_right hnot
          have hem : (Finset.univ : Finset (Fin (k_sc j))) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro i; have := i.isLt; omega
          rw [hem, Finset.prod_empty]
      rw [hrhs]
      refine Finset.prod_bij (fun t ht => ⟨t - 2, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1); omega⟩)
        ?_ ?_ ?_ ?_
      · intro t ht; have ⟨hI, hact⟩ := Finset.mem_filter.mp ht; have ⟨h5, _⟩ := Finset.mem_Icc.mp hI
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by simpa [show t - 2 + 2 = t by omega] using hact⟩
      · intro t₁ h1 t₂ h2 heq
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
        have hv := congrArg Fin.val heq; dsimp at hv; omega
      · intro j hj; have ⟨h5, hact⟩ := (Finset.mem_filter.mp hj).2
        exact ⟨j.val + 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h5, by omega⟩, hact⟩, Fin.ext (by dsimp; omega)⟩
      · intro t ht; have ⟨h5, _⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
        have : t - 2 + 2 = t := by omega
        simp [this]
    simp_rw [hprod_eq]
    have hcs := theorem_bit_by_bit_cs_odd_haar_martingale T 1 1 (by omega) k_sc c_sc hc_odd
    refine le_trans hcs (le_of_eq ?_)
    have hmin_eq : ∀ j : Fin (T - 1),
        (1 / Real.sqrt 2 : ℝ) ^ min (k_sc j) 2 =
          if 5 ≤ j.val + 2 ∧ isActiveWin9 w₂ (j.val + 2) then (1 / Real.sqrt 2 : ℝ) else 1 := by
      intro j; dsimp only [k_sc]; split_ifs <;> simp
    simp_rw [hmin_eq, ← Finset.prod_filter, Finset.prod_const]
    congr 1
    refine Finset.card_bij (fun j _ => j.val + 2) ?_ ?_ ?_
    · intro j hj; have ⟨h5, hact⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h5, by omega⟩, hact⟩
    · intro j₁ _ j₂ _ heq; exact Fin.ext (by omega)
    · intro t ht; have ⟨hI, hact⟩ := Finset.mem_filter.mp ht; have ⟨h5, hT'⟩ := Finset.mem_Icc.mp hI
      exact ⟨⟨t - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega,
        by simpa [show t - 2 + 2 = t by omega] using hact⟩, by dsimp; omega⟩
  refine le_trans (Finset.sum_le_sum fun w₂ _ => hinner w₂) ?_
  -- Restrict active levels to the `N_b = (T - 4) / 9` disjoint 9-bit blocks `t_r = 9 * r + 5` (`r < N_b`)!
  set N_b : ℕ := (T - 4) / 9
  have hsub_blk : ∀ w₂ : Fin (T + 4) → Bool,
      ((Finset.range N_b).filter (fun r => isActiveWin9 w₂ (9 * r + 5))).card ≤
        ((Finset.Icc 5 T).filter (fun t => isActiveWin9 w₂ t)).card := by
    intro w₂
    refine Finset.card_le_card_of_injOn (fun r => 9 * r + 5) ?_ (fun a _ b _ h => by dsimp at h; omega)
    intro r hr; have ⟨hrN, hact⟩ := Finset.mem_filter.mp hr
    rw [Finset.mem_range] at hrN
    have h9 : 9 * r + 5 ≤ T := by dsimp [N_b] at hrN; omega
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, h9⟩, hact⟩)
  have h1sqrt2_le1 : (1 / Real.sqrt 2 : ℝ) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]; exact Real.one_le_sqrt.mpr (by norm_num)
  have hdrop : ∀ w₂ : Fin (T + 4) → Bool,
      bitProb w₂ * (1 / Real.sqrt 2 : ℝ) ^ ((Finset.Icc 5 T).filter (fun t => isActiveWin9 w₂ t)).card ≤
      bitProb w₂ * ∏ r : Fin N_b, (if isActiveWin9 w₂ (9 * r.val + 5) then (1 / Real.sqrt 2 : ℝ) else 1) := by
    intro w₂
    refine mul_le_mul_of_nonneg_left ?_ (bitProb_nonneg_w274 w₂)
    have hprod_blk : ∏ r : Fin N_b, (if isActiveWin9 w₂ (9 * r.val + 5) then (1 / Real.sqrt 2 : ℝ) else 1) =
        (1 / Real.sqrt 2 : ℝ) ^ ((Finset.range N_b).filter (fun r => isActiveWin9 w₂ (9 * r + 5))).card := by
      rw [← Finset.prod_filter, Finset.prod_const]
      congr 1
      refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
      · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.isLt, (Finset.mem_filter.mp hr).2⟩
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro r hr; exact ⟨⟨r, Finset.mem_range.mp (Finset.mem_filter.mp hr).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩, rfl⟩
    rw [hprod_blk]
    exact pow_le_pow_of_le_one (by positivity) h1sqrt2_le1 (hsub_blk w₂)
  refine le_trans (Finset.sum_le_sum fun w₂ _ => hdrop w₂) ?_
  -- Factor `Fin (T + 4) → Bool` into `N_b` independent 9-bit blocks + tail `Fin (T + 4 - 9 * N_b) → Bool`!
  have h9Nb_le : 9 * N_b ≤ T + 4 := by dsimp [N_b]; omega
  set remT : ℕ := T + 4 - 9 * N_b
  let pat9Good : (Fin 9 → Bool) → Prop := fun pat =>
    pat 0 = false ∧ pat 1 = false ∧ pat 2 = false ∧ pat 3 = false ∧ pat 4 = false ∧
    pat 5 = true ∧ pat 6 ≠ pat 7 ∧ pat 8 = true
  let combine : ((Fin N_b → Fin 9 → Bool) × (Fin remT → Bool)) → (Fin (T + 4) → Bool) := fun p i =>
    if h : i.val < 9 * N_b then p.1 ⟨i.val / 9, by omega⟩ ⟨i.val % 9, Nat.mod_lt _ (by norm_num)⟩
    else p.2 ⟨i.val - 9 * N_b, by omega⟩
  have hcomb_bij : Function.Bijective combine := by
    refine ⟨?_, ?_⟩
    · intro p₁ p₂ heq
      apply Prod.ext
      · ext r j
        have hv := congrFun heq ⟨9 * r.val + j.val, by omega⟩
        simp only [combine, show 9 * r.val + j.val < 9 * N_b by omega, ↓reduceDIte] at hv
        have hd : (9 * r.val + j.val) / 9 = r.val := by omega
        have hm : (9 * r.val + j.val) % 9 = j.val := by omega
        simpa [hd, hm] using hv
      · ext j
        have hv := congrFun heq ⟨9 * N_b + j.val, by omega⟩
        simp only [combine, show ¬ (9 * N_b + j.val < 9 * N_b) by omega, ↓reduceDIte] at hv
        simpa [Nat.add_sub_cancel_left] using hv
    · intro w
      refine ⟨(fun r j => w ⟨9 * r.val + j.val, by omega⟩, fun j => w ⟨9 * N_b + j.val, by omega⟩), ?_⟩
      ext i; dsimp only [combine]; split_ifs with hi
      · congr 1; ext; dsimp; omega
      · congr 1; ext; dsimp; omega
  have hprob_comb : ∀ p : (Fin N_b → Fin 9 → Bool) × (Fin remT → Bool),
      bitProb (combine p) = (∏ r : Fin N_b, bitProb (p.1 r)) * bitProb p.2 := by
    intro p
    have hsplit : T + 4 = 9 * N_b + remT := by omega
    have h1 := Fintype.prod_equiv (finCongr hsplit)
      (fun i : Fin (T + 4) => if combine p i = true then p_c else q_c)
      (fun i : Fin (9 * N_b + remT) => if combine p ⟨i.val, by omega⟩ = true then p_c else q_c)
      (fun _ => rfl)
    unfold bitProb; rw [h1, Fin.prod_univ_add]
    congr 1
    · let e9 : Fin (9 * N_b) ≃ Fin N_b × Fin 9 :=
        { toFun := fun i => (⟨i.val / 9, by omega⟩, ⟨i.val % 9, Nat.mod_lt _ (by norm_num)⟩)
          invFun := fun q => ⟨9 * q.1.val + q.2.val, by omega⟩
          left_inv := fun i => Fin.ext (by dsimp; omega)
          right_inv := fun q => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)) }
      rw [Fintype.prod_equiv e9 _ (fun q : Fin N_b × Fin 9 => if p.1 q.1 q.2 = true then p_c else q_c)
        (fun i => by simp [combine, i.isLt, e9]), Fintype.prod_prod_type]
    · refine Finset.prod_congr rfl fun j _ => by
        simp [combine, show ¬ (9 * N_b + j.val < 9 * N_b) by omega]
  have hact_comb : ∀ (p : (Fin N_b → Fin 9 → Bool) × (Fin remT → Bool)) (r : Fin N_b),
      isActiveWin9 (combine p) (9 * r.val + 5) ↔ pat9Good (p.1 r) := by
    intro p r
    have hval : ∀ j : ℕ, (hj : j < 9) → combine p ⟨9 * r.val + j, by omega⟩ = p.1 r ⟨j, hj⟩ := fun j hj => by
      simp only [combine, show 9 * r.val + j < 9 * N_b by omega, ↓reduceDIte]
      have hd : (9 * r.val + j) / 9 = r.val := by omega
      have hm : (9 * r.val + j) % 9 = j := by omega
      have hr1 : (⟨(9 * r.val + j) / 9, by omega⟩ : Fin N_b) = r := Fin.ext hd
      have hj1 : (⟨(9 * r.val + j) % 9, Nat.mod_lt _ (by norm_num)⟩ : Fin 9) = ⟨j, hj⟩ := Fin.ext hm
      rw [hr1, hj1]
    unfold isActiveWin9 pat9Good
    have hlo : 5 ≤ 9 * r.val + 5 := by omega
    have hhi : 9 * r.val + 5 + 3 < T + 4 := by omega
    have hsub0 : (⟨9 * r.val + 5 - 5, by omega⟩ : Fin (T + 4)) = ⟨9 * r.val + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hsub1 : (⟨9 * r.val + 5 - 4, by omega⟩ : Fin (T + 4)) = ⟨9 * r.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hsub2 : (⟨9 * r.val + 5 - 3, by omega⟩ : Fin (T + 4)) = ⟨9 * r.val + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hsub3 : (⟨9 * r.val + 5 - 2, by omega⟩ : Fin (T + 4)) = ⟨9 * r.val + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hsub4 : (⟨9 * r.val + 5 - 1, by omega⟩ : Fin (T + 4)) = ⟨9 * r.val + 4, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hsub5 : (⟨9 * r.val + 5, by omega⟩ : Fin (T + 4)) = ⟨9 * r.val + 5, by omega⟩ := rfl
    have hsub6 : (⟨9 * r.val + 5 + 1, by omega⟩ : Fin (T + 4)) = ⟨9 * r.val + 6, by omega⟩ := Fin.ext rfl
    have hsub7 : (⟨9 * r.val + 5 + 2, by omega⟩ : Fin (T + 4)) = ⟨9 * r.val + 7, by omega⟩ := Fin.ext rfl
    have hsub8 : (⟨9 * r.val + 5 + 3, by omega⟩ : Fin (T + 4)) = ⟨9 * r.val + 8, by omega⟩ := Fin.ext rfl
    constructor
    · rintro ⟨_, _, c0, c1, c2, c3, c4, c5, c6, c7⟩
      rw [hsub0, hval 0 (by omega)] at c0; rw [hsub1, hval 1 (by omega)] at c1
      rw [hsub2, hval 2 (by omega)] at c2; rw [hsub3, hval 3 (by omega)] at c3
      rw [hsub4, hval 4 (by omega)] at c4; rw [hsub5, hval 5 (by omega)] at c5
      rw [hsub6, hsub7, hval 6 (by omega), hval 7 (by omega)] at c6
      rw [hsub8, hval 8 (by omega)] at c7
      exact ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
    · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
      refine ⟨hlo, hhi, ?_⟩
      rw [hsub0, hsub1, hsub2, hsub3, hsub4, hsub5, hsub6, hsub7, hsub8,
        hval 0 (by omega), hval 1 (by omega), hval 2 (by omega), hval 3 (by omega), hval 4 (by omega),
        hval 5 (by omega), hval 6 (by omega), hval 7 (by omega), hval 8 (by omega)]
      exact ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  have hsum_fac : ∑ w₂ : Fin (T + 4) → Bool,
        bitProb w₂ * ∏ r : Fin N_b, (if isActiveWin9 w₂ (9 * r.val + 5) then (1 / Real.sqrt 2 : ℝ) else 1) =
      (∑ pat : Fin 9 → Bool, bitProb pat * (if pat9Good pat then (1 / Real.sqrt 2 : ℝ) else 1)) ^ N_b := by
    rw [← Fintype.sum_equiv (Equiv.ofBijective combine hcomb_bij) _ _ (fun _ => rfl)]
    simp only [Equiv.ofBijective_apply]
    simp_rw [hprob_comb, hact_comb]
    rw [Fintype.sum_prod_type]
    have htail : ∀ blks : Fin N_b → Fin 9 → Bool,
        ∑ tail : Fin remT → Bool,
          (∏ r : Fin N_b, bitProb (blks r)) * bitProb tail *
            ∏ r : Fin N_b, (if pat9Good (blks r) then (1 / Real.sqrt 2 : ℝ) else 1) =
        ∏ r : Fin N_b, (bitProb (blks r) * (if pat9Good (blks r) then (1 / Real.sqrt 2 : ℝ) else 1)) := by
      intro blks
      have hrew : ∀ tail : Fin remT → Bool,
          (∏ r : Fin N_b, bitProb (blks r)) * bitProb tail *
            ∏ r : Fin N_b, (if pat9Good (blks r) then (1 / Real.sqrt 2 : ℝ) else 1) =
          (∏ r : Fin N_b, (bitProb (blks r) * (if pat9Good (blks r) then (1 / Real.sqrt 2 : ℝ) else 1))) * bitProb tail := by
        intro tail; rw [Finset.prod_mul_distrib]; ring
      simp_rw [hrew, ← Finset.mul_sum, sum_bitProb_eq_one_w274, mul_one]
    simp_rw [htail]
    rw [← Fintype.prod_sum (fun (_ : Fin N_b) (pat : Fin 9 → Bool) =>
      bitProb pat * (if pat9Good pat then (1 / Real.sqrt 2 : ℝ) else 1)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hsum_fac]
  -- Evaluate the single 9-bit block expectation `= 1 - (1 - 1 / √2) * rho9 ≤ 1 - 1 / 8000`!
  have h1blk : ∑ pat : Fin 9 → Bool, bitProb pat * (if pat9Good pat then (1 / Real.sqrt 2 : ℝ) else 1) ≤
      1 - 1 / 8000 := by
    let patA : Fin 9 → Bool := fun j => decide (j.val = 5 ∨ j.val = 6 ∨ j.val = 8)
    let patB : Fin 9 → Bool := fun j => decide (j.val = 5 ∨ j.val = 7 ∨ j.val = 8)
    have hAB_ne : patA ≠ patB := by intro h; have := congrFun h 6; simp [patA, patB] at this
    have hgood_iff : ∀ pat : Fin 9 → Bool, pat9Good pat ↔ pat = patA ∨ pat = patB := by
      intro pat; constructor
      · rintro ⟨c0, c1, c2, c3, c4, c5, c67, c8⟩
        cases h6 : pat 6 <;> cases h7 : pat 7
        · exfalso; exact c67 (h6.trans h7.symm)
        · right; ext j; fin_cases j <;> simp_all [patB]
        · left; ext j; fin_cases j <;> simp_all [patA]
        · exfalso; exact c67 (h6.trans h7.symm)
      · rintro (rfl | rfl) <;> decide
    have hprob_A : bitProb patA = p_c ^ 3 * q_c ^ 6 := by
      unfold bitProb; rw [Fin.prod_univ_succ, Fin.prod_univ_eight]; simp [patA]; ring
    have hprob_B : bitProb patB = p_c ^ 3 * q_c ^ 6 := by
      unfold bitProb; rw [Fin.prod_univ_succ, Fin.prod_univ_eight]; simp [patB]; ring
    have hrew : ∀ pat : Fin 9 → Bool,
        bitProb pat * (if pat9Good pat then (1 / Real.sqrt 2 : ℝ) else 1) =
        bitProb pat - (1 - 1 / Real.sqrt 2 : ℝ) * (if pat9Good pat then bitProb pat else 0) := by
      intro pat; split_ifs <;> ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_bitProb_eq_one_w274]
    have hgood_sum : ∑ pat : Fin 9 → Bool, (if pat9Good pat then bitProb pat else 0) = rho9 := by
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter pat9Good = {patA, patB} := by
        ext pat; simp [hgood_iff]
      rw [hfilt, Finset.sum_pair hAB_ne, hprob_A, hprob_B]; unfold rho9; ring
    rw [hgood_sum]
    have hsqrt2_gt : (1 / 4 : ℝ) < 1 - 1 / Real.sqrt 2 := by
      have hsq : ((4 / 3 : ℝ)) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      have hs : (4 / 3 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
      have hinv : 1 / Real.sqrt 2 < 3 / 4 := by
        rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]; linarith
      linarith
    nlinarith
  have h1blk_nn : 0 ≤ ∑ pat : Fin 9 → Bool, bitProb pat * (if pat9Good pat then (1 / Real.sqrt 2 : ℝ) else 1) :=
    Finset.sum_nonneg fun pat _ => mul_nonneg (bitProb_nonneg_w274 pat) (by split_ifs <;> positivity)
  exact pow_le_pow_left₀ h1blk_nn h1blk N_b

/-- Helper: `|cos(π * (a + b))| ≤ |cos(π * b)| + π * |a|`. -/
private lemma abs_cos_pi_add_le_w274 (a b : ℝ) :
    |Real.cos (Real.pi * (a + b))| ≤ |Real.cos (Real.pi * b)| + Real.pi * |a| := by
  have hlip : |Real.cos (Real.pi * (a + b)) - Real.cos (Real.pi * b)| ≤ |Real.pi * (a + b) - Real.pi * b| := by
    have h1 := Real.lipschitzWith_cos.dist_le_mul (Real.pi * (a + b)) (Real.pi * b)
    simpa [Real.dist_eq] using h1
  have hdiff : |Real.pi * (a + b) - Real.pi * b| = Real.pi * |a| := by
    rw [show Real.pi * (a + b) - Real.pi * b = Real.pi * a by ring, abs_mul, abs_of_pos Real.pi_pos]
  rw [hdiff] at hlip
  have htri := abs_sub_abs_le_abs_sub (Real.cos (Real.pi * (a + b))) (Real.cos (Real.pi * b))
  linarith

/-- Helper: `|cos(π * x + k * π)| = |cos(π * x)|` for any integer `k`. -/
private lemma abs_cos_add_int_pi_w274 (x : ℝ) (k : ℤ) :
    |Real.cos (x + (k : ℝ) * Real.pi)| = |Real.cos x| := by
  rw [Real.cos_add_int_mul_pi, abs_mul]
  have h1 : |(-1 : ℝ) ^ k| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
  rw [h1, one_mul]

/-- Helper: exact `3^k / 2^s = 2^{x₀ - prefHeight x₀ b s}` for `s ≤ B_end`! -/
private lemma three_pow_div_two_pow_eq_height_w274 {B : ℕ} (x₀ : ℝ) (b : Fin B → Bool) (s : ℕ) :
    (3 : ℝ) ^ countLt b s / (2 : ℝ) ^ s = (2 : ℝ) ^ (x₀ - prefHeight x₀ b s) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3_eq : (3 : ℝ) = (2 : ℝ) ^ θ_c := by
    unfold θ_c; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ hlog2.ne', Real.exp_log (by norm_num)]
  have hexp : x₀ - prefHeight x₀ b s = (countLt b s : ℝ) * θ_c - (s : ℝ) := by
    unfold prefHeight countLt; ring
  rw [hexp, Real.rpow_sub (by norm_num), Real.rpow_natCast, mul_comm,
    Real.rpow_mul (by norm_num), ← h3_eq, Real.rpow_natCast]

/-- Perturbed `i.i.d.` `p = 1` first-moment functional on `isActiveWin9` over `L_r + 4` bits. -/
private noncomputable def gTWin9 (L_r : ℕ) (w₀ : ZMod (2 ^ L_r)) : ℝ :=
  ∑ w₂ : Fin (L_r + 4) → Bool, bitProb w₂ *
    ∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t),
      (|Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))| +
        Real.pi * (1 / 2 : ℝ) ^ (3 * L_r + 10))

private lemma gTWin9_nonneg_w274 (L_r : ℕ) (w₀ : ZMod (2 ^ L_r)) : 0 ≤ gTWin9 L_r w₀ :=
  Finset.sum_nonneg fun w₂ _ => mul_nonneg (bitProb_nonneg_w274 w₂) (Finset.prod_nonneg fun _ _ => by positivity)

private lemma gTWin9_odd_avg_le_w274 (L_r : ℕ) (hLr16 : 16 ≤ L_r) :
    (1 / (2 ^ (L_r - 1) : ℝ)) * ∑ w₀ ∈ oddCoset L_r 1 1, gTWin9 L_r w₀ ≤
      (1 - 1 / 8000 : ℝ) ^ ((L_r - 4) / 9) + (1 / 2 : ℝ) ^ L_r := by
  set γ : ℝ := Real.pi * (1 / 2 : ℝ) ^ (3 * L_r + 10)
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hγ_err : (L_r : ℝ) * (1 + γ) ^ L_r * γ ≤ (1 / 2 : ℝ) ^ L_r := by
    have hγ_le : γ ≤ (1 / 2 : ℝ) ^ (3 * L_r + 8) := by
      dsimp only [γ]
      have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
      have h4 : (4 : ℝ) * (1 / 2 : ℝ) ^ (3 * L_r + 10) = (1 / 2 : ℝ) ^ (3 * L_r + 8) := by
        rw [show 3 * L_r + 10 = (3 * L_r + 8) + 2 by omega, pow_add]; norm_num; ring
      nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (3 * L_r + 10) by positivity]
    have hL_le_2L : (L_r : ℝ) ≤ (2 : ℝ) ^ L_r := by exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := L_r))
    have h2mul : (2 : ℝ) ^ L_r * (1 / 2 : ℝ) ^ L_r = 1 := by
      rw [← mul_pow]; norm_num
    have h1g_pow : (1 + γ) ^ L_r ≤ 2 := by
      have h1 : 1 + γ ≤ Real.exp γ := by linarith [Real.add_one_le_exp γ]
      have h2 : (1 + γ) ^ L_r ≤ Real.exp ((L_r : ℝ) * γ) := by
        calc (1 + γ) ^ L_r ≤ (Real.exp γ) ^ L_r := pow_le_pow_left₀ (by linarith) h1 L_r
          _ = Real.exp ((L_r : ℝ) * γ) := (Real.exp_nat_mul γ L_r).symm
      have hLγ : (L_r : ℝ) * γ ≤ 1 / 2 := by
        have hprod : (2 : ℝ) ^ L_r * (1 / 2 : ℝ) ^ (3 * L_r + 8) = (1 / 2 : ℝ) ^ (2 * L_r + 8) := by
          rw [show 3 * L_r + 8 = L_r + (2 * L_r + 8) by omega, pow_add, ← mul_assoc, h2mul, one_mul]
        have hle1 : (1 / 2 : ℝ) ^ (2 * L_r + 8) ≤ 1 / 2 := by
          calc (1 / 2 : ℝ) ^ (2 * L_r + 8) ≤ (1 / 2 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = 1 / 2 := pow_one _
        calc (L_r : ℝ) * γ ≤ (2 : ℝ) ^ L_r * (1 / 2 : ℝ) ^ (3 * L_r + 8) :=
              mul_le_mul hL_le_2L hγ_le hγ_pos.le (by positivity)
          _ = (1 / 2 : ℝ) ^ (2 * L_r + 8) := hprod
          _ ≤ 1 / 2 := hle1
      have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
        rw [Real.exp_neg] at h
        rw [← inv_inv (Real.exp (1 / 2 : ℝ))]
        calc (Real.exp (1 / 2 : ℝ))⁻¹⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
          _ = 2 := by norm_num
      exact le_trans h2 (le_trans (Real.exp_le_exp.mpr hLγ) hexp2)
    have hprod2 : (2 : ℝ) ^ L_r * 2 * (1 / 2 : ℝ) ^ (3 * L_r + 8) ≤ (1 / 2 : ℝ) ^ L_r := by
      rw [show 3 * L_r + 8 = L_r + (2 * L_r + 8) by omega, pow_add,
        show (2 : ℝ) ^ L_r * 2 * ((1 / 2 : ℝ) ^ L_r * (1 / 2 : ℝ) ^ (2 * L_r + 8)) =
          ((2 : ℝ) ^ L_r * (1 / 2 : ℝ) ^ L_r) * (2 * (1 / 2 : ℝ) ^ (2 * L_r + 8)) by ring,
        h2mul, one_mul]
      have h2 : 2 * (1 / 2 : ℝ) ^ (2 * L_r + 8) = (1 / 2 : ℝ) ^ (2 * L_r + 7) := by
        rw [show 2 * L_r + 8 = (2 * L_r + 7) + 1 by omega, pow_succ]; ring
      rw [h2]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc (L_r : ℝ) * (1 + γ) ^ L_r * γ
        ≤ (2 : ℝ) ^ L_r * 2 * (1 / 2 : ℝ) ^ (3 * L_r + 8) :=
          mul_le_mul (mul_le_mul hL_le_2L h1g_pow (by positivity) (by positivity)) hγ_le hγ_pos.le (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ L_r := hprod2
  have hpt : ∀ w₀ : ZMod (2 ^ L_r), gTWin9 L_r w₀ ≤
      (∑ w₂ : Fin (L_r + 4) → Bool, bitProb w₂ *
        ∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t),
          |Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))|) +
      (1 / 2 : ℝ) ^ L_r := by
    intro w₀; unfold gTWin9
    have hterm : ∀ w₂ : Fin (L_r + 4) → Bool,
        bitProb w₂ * ∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t),
          (|Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))| + γ) ≤
        bitProb w₂ * (∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t),
          |Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))|) +
        bitProb w₂ * (1 / 2 : ℝ) ^ L_r := by
      intro w₂
      have hpe := prod_add_le_prod_add_err_w274
        ((Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t))
        (fun t => |Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))|)
        γ (fun _ _ => ⟨abs_nonneg _, Real.abs_cos_le_one _⟩) hγ_pos.le
      have hcard_le : ((Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t)).card ≤ L_r := by
        calc _ ≤ (Finset.Icc 5 L_r).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ ≤ L_r := by rw [Nat.card_Icc]; omega
      have herr2 : (((Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t)).card : ℝ) *
            (1 + γ) ^ ((Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t)).card * γ ≤
          (L_r : ℝ) * (1 + γ) ^ L_r * γ :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hcard_le)
          (pow_le_pow_right₀ (by linarith) hcard_le) (by positivity) (by positivity)) hγ_pos.le
      have hcomb : ∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t),
            (|Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))| + γ) ≤
          (∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t),
            |Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))|) + (1 / 2 : ℝ) ^ L_r :=
        le_trans hpe (add_le_add le_rfl (le_trans herr2 hγ_err))
      calc _ ≤ bitProb w₂ * ((∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t),
            |Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))|) + (1 / 2 : ℝ) ^ L_r) :=
            mul_le_mul_of_nonneg_left hcomb (bitProb_nonneg_w274 w₂)
        _ = _ := by ring
    calc _ ≤ ∑ w₂ : Fin (L_r + 4) → Bool,
          (bitProb w₂ * (∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t),
            |Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))|) +
           bitProb w₂ * (1 / 2 : ℝ) ^ L_r) := Finset.sum_le_sum fun w₂ _ => hterm w₂
      _ = (∑ w₂ : Fin (L_r + 4) → Bool, bitProb w₂ *
            ∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t),
              |Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))|) +
          (∑ w₂ : Fin (L_r + 4) → Bool, bitProb w₂) * (1 / 2 : ℝ) ^ L_r := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = _ := by rw [sum_bitProb_eq_one_w274, one_mul]
  have hcard_odd : (oddCoset L_r 1 1).card = 2 ^ (L_r - 1) := by
    have : NeZero (2 ^ L_r) := ⟨by positivity⟩
    have hbij : (oddCoset L_r 1 1).card = (Finset.range (2 ^ (L_r - 1))).card := by
      refine Finset.card_bij (fun z _ => z.val / 2) ?_ ?_ ?_
      · intro z _
        have hlt := ZMod.val_lt z
        have h2 : 2 ^ L_r = 2 * 2 ^ (L_r - 1) := by
          conv_lhs => rw [show L_r = (L_r - 1) + 1 by omega, pow_succ']
        rw [Finset.mem_range]; omega
      · intro z₁ h1 z₂ h2 hdiv
        have m1 := (Finset.mem_filter.mp h1).2; have m2 := (Finset.mem_filter.mp h2).2
        simp only [pow_one] at m1 m2
        exact ZMod.val_injective (2 ^ L_r) (by omega)
      · intro j hj; rw [Finset.mem_range] at hj
        have h2 : 2 ^ L_r = 2 * 2 ^ (L_r - 1) := by
          conv_lhs => rw [show L_r = (L_r - 1) + 1 by omega, pow_succ']
        refine ⟨((2 * j + 1 : ℕ) : ZMod (2 ^ L_r)), ?_, ?_⟩
        · unfold oddCoset; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rw [ZMod.val_natCast_of_lt (by omega), pow_one]; omega
        · rw [ZMod.val_natCast_of_lt (by omega)]; omega
    rwa [Finset.card_range] at hbij
  calc (1 / (2 ^ (L_r - 1) : ℝ)) * ∑ w₀ ∈ oddCoset L_r 1 1, gTWin9 L_r w₀
      ≤ (1 / (2 ^ (L_r - 1) : ℝ)) * ∑ w₀ ∈ oddCoset L_r 1 1,
          ((∑ w₂ : Fin (L_r + 4) → Bool, bitProb w₂ *
            ∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t),
              |Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))|) +
           (1 / 2 : ℝ) ^ L_r) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w₀ _ => hpt w₀) (by positivity)
    _ = (1 / (2 ^ (L_r - 1) : ℝ)) * (∑ w₀ ∈ oddCoset L_r 1 1, ∑ w₂ : Fin (L_r + 4) → Bool, bitProb w₂ *
            ∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t),
              |Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))|) +
        (1 / 2 : ℝ) ^ L_r := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcard_odd, nsmul_eq_mul, mul_add,
          Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
    _ ≤ (1 - 1 / 8000 : ℝ) ^ ((L_r - 4) / 9) + (1 / 2 : ℝ) ^ L_r :=
        add_le_add (win9_p1_odd_haar_decay_w274 L_r hLr16) le_rfl

/-- Extracted per-prefix `p = 1` equidistribution bound for `theorem_p1_large_scale_kink_kill`
(keeps `B_end` as a plain `ℕ` for crisp heartbeat budget). -/
private lemma p1_kink_kill_pre_bound_w274
    (B_end L_r m₁ m₂ Ystar Vstar v H_r k₀ : ℕ)
    (x₀ : ℝ) (c_odd r₀ u_odd : ℤ) (z_val : ℕ)
    (pre : Fin m₁ → Bool)
    (hLr16 : 16 ≤ L_r) (hm2_eq : m₂ = 16 * 2 ^ (2 * L_r))
    (hY_eq : m₁ + m₂ = Ystar) (hY_end : Ystar + L_r + 4 ≤ B_end)
    (hV_ge : Ystar + 1 ≤ Vstar + v + 1)
    (hx0_pos : 0 < x₀) (hu_odd : Odd u_odd)
    (hM_eq : (3 : ℤ) ^ k₀ * c_odd * (z_val : ℤ) = r₀ + u_odd * (2 : ℤ) ^ Vstar)
    (hr0_le : |(r₀ : ℝ)| ≤ (2 : ℝ) ^ H_r)
    (hpre_surv : prefSurv x₀ pre)
    (hH_hi : 2 * (m₂ : ℝ) + 5 * (L_r : ℝ) + (H_r : ℝ) + (v : ℝ) + x₀ + 40 < prefHeight x₀ pre m₁)
    (hk0_pre : k₀ ≤ countTrue pre) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool => ∀ i : Fin m₁, b ⟨i.val, by omega⟩ = pre i),
      doobW x₀ b *
        ∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 b (Ystar + t)),
          |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^ countLe b (Ystar + t) : ℤ) : ℝ) *
            (z_val : ℝ) / (2 ^ (Vstar + t) : ℝ))| ≤
      (16 * ((1 - 1 / 8000 : ℝ) ^ ((L_r - 4) / 9) + (1 / 2 : ℝ) ^ L_r)) *
        (bitProb pre * doobH (B_end - m₁) (prefHeight x₀ pre m₁)) := by
  obtain ⟨_, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w274
  set H1 : ℝ := prefHeight x₀ pre m₁
  have hH1_pos : 0 < H1 := hpre_surv m₁ le_rfl
  set m_end : ℕ := Ystar + L_r + 4
  have hm1_le_end : m₁ ≤ m_end := by dsimp [m_end]; omega
  have hmend_le_B : m_end ≤ B_end := hY_end
  set γ : ℝ := Real.pi * (1 / 2 : ℝ) ^ (3 * L_r + 10)
  let winProd : (Fin B_end → Bool) → ℝ := fun b =>
    ∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 b (Ystar + t)),
      |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^ countLe b (Ystar + t) : ℤ) : ℝ) *
        (z_val : ℝ) / (2 ^ (Vstar + t) : ℝ))|
  let glueMid : (Fin m₂ → Bool) → (Fin (L_r + 4) → Bool) → (Fin (m₂ + (L_r + 4)) → Bool) := fun w₁ w₂ i =>
    if h : i.val < m₂ then w₁ ⟨i.val, h⟩ else w₂ ⟨i.val - m₂, by omega⟩
  let glueFull : (Fin m₂ → Bool) → (Fin (L_r + 4) → Bool) → (Fin (B_end - m_end) → Bool) → (Fin B_end → Bool) :=
    fun w₁ w₂ tail =>
      glueBits hmend_le_B (glueBits hm1_le_end pre (fun i => glueMid w₁ w₂ ⟨i.val, by omega⟩)) tail
  -- Step A: Every `(w₁, w₂)` stays above `H_r + v + x₀ + 3 * L_r + 20` on `[0, m₂ + L_r + 4]`.
  have hmid_height : ∀ (w₁ : Fin m₂ → Bool) (w₂ : Fin (L_r + 4) → Bool) (s : ℕ), s ≤ m₂ + (L_r + 4) →
      (H_r : ℝ) + (v : ℝ) + x₀ + 3 * (L_r : ℝ) + 20 < prefHeight H1 (glueMid w₁ w₂) s := by
    intro w₁ w₂ s hs; unfold prefHeight
    have hcnt : (Finset.univ.filter (fun i : Fin (m₂ + (L_r + 4)) => i.val < s ∧ glueMid w₁ w₂ i = true)).card ≤ s := by
      have hsub : Finset.univ.filter (fun i : Fin (m₂ + (L_r + 4)) => i.val < s ∧ glueMid w₁ w₂ i = true) ⊆
          Finset.univ.filter (fun i : Fin (m₂ + (L_r + 4)) => i.val < s) :=
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
      calc _ ≤ (Finset.univ.filter (fun i : Fin (m₂ + (L_r + 4)) => i.val < s)).card := Finset.card_le_card hsub
        _ = s := by
            have hbij : (Finset.univ.filter (fun i : Fin (m₂ + (L_r + 4)) => i.val < s)).card =
                (Finset.range s).card := by
              refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
              · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
              · intro i₁ _ i₂ _ h; exact Fin.ext h
              · intro r hr; exact ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩
            rwa [Finset.card_range] at hbij
    have hcntR : ((Finset.univ.filter (fun i : Fin (m₂ + (L_r + 4)) => i.val < s ∧ glueMid w₁ w₂ i = true)).card : ℝ) ≤
        (s : ℝ) := by exact_mod_cast hcnt
    have hs_le : (s : ℝ) ≤ (m₂ : ℝ) + (L_r : ℝ) + 4 := by exact_mod_cast hs
    nlinarith
  have hmid_surv : ∀ (w₁ : Fin m₂ → Bool) (w₂ : Fin (L_r + 4) → Bool), prefSurv H1 (glueMid w₁ w₂) :=
    fun w₁ w₂ s hs => lt_trans (by positivity) (hmid_height w₁ w₂ s hs)
  have hRN_le : ∀ (w₁ : Fin m₂ → Bool) (w₂ : Fin (L_r + 4) → Bool),
      doobH (B_end - m_end) (prefHeight H1 (glueMid w₁ w₂) (m₂ + (L_r + 4))) ≤
        2 * doobH (B_end - m₁) H1 := by
    intro w₁ w₂
    have hpos_end : 0 < prefHeight H1 (glueMid w₁ w₂) (m₂ + (L_r + 4)) :=
      hmid_surv w₁ w₂ (m₂ + (L_r + 4)) le_rfl
    have hhi := (theorem_doob_h_transform_ballot_sandwich.1 (B_end - m_end) false false _ hpos_end).2
    have hlo := (theorem_doob_h_transform_ballot_sandwich.1 (B_end - m₁) false false H1 hH1_pos).1
    change doobH (B_end - m_end) (prefHeight H1 (glueMid w₁ w₂) (m₂ + (L_r + 4))) ≤
      prefHeight H1 (glueMid w₁ w₂) (m₂ + (L_r + 4)) + 1 at hhi
    change H1 < doobH (B_end - m₁) H1 at hlo
    have hH_ub : prefHeight H1 (glueMid w₁ w₂) (m₂ + (L_r + 4)) ≤ H1 + (m₂ : ℝ) + (L_r : ℝ) + 4 := by
      unfold prefHeight; push_cast
      have : 0 ≤ ((Finset.univ.filter (fun i : Fin (m₂ + (L_r + 4)) =>
          i.val < m₂ + (L_r + 4) ∧ glueMid w₁ w₂ i = true)).card : ℝ) * θ_c := by positivity
      linarith
    have hm2_nn : (0 : ℝ) ≤ (m₂ : ℝ) := Nat.cast_nonneg _
    have hHr_nn : (0 : ℝ) ≤ (H_r : ℝ) := Nat.cast_nonneg _
    have hv_nn : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg _
    linarith
  -- Step B: Pointwise `winProd` bound on `glueFull w₁ w₂ tail`.
  have hwin_ub : ∀ (w₁ : Fin m₂ → Bool) (w₂ : Fin (L_r + 4) → Bool) (tail : Fin (B_end - m_end) → Bool),
      let K_shift : ℕ := (countTrue pre - k₀) + countTrue w₁
      let w₀ : ZMod (2 ^ L_r) := ((3 : ZMod (2 ^ L_r)) ^ K_shift) * (u_odd : ZMod (2 ^ L_r))
      winProd (glueFull w₁ w₂ tail) ≤
        ∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t),
          (|Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))| + γ) := by
    intro w₁ w₂ tail K_shift w₀
    set b := glueFull w₁ w₂ tail
    have hb_w2 : ∀ j : ℕ, (hj : j < L_r + 4) → b ⟨Ystar + j, by omega⟩ = w₂ ⟨j, hj⟩ := fun j hj => by
      dsimp only [b, glueFull, glueBits, glueMid]
      rw [dite_eq_left (by omega : Ystar + j < m_end), dite_eq_right (by omega : ¬ (Ystar + j < m₁)),
        dite_eq_right (by omega : ¬ (Ystar + j - m₁ < m₂))]
      congr 1; exact Fin.ext (by dsimp; omega)
    have hact_iff : ∀ t ∈ Finset.Icc 5 L_r, isActiveWin9 b (Ystar + t) ↔ isActiveWin9 w₂ t := by
      intro t ht; have ⟨ht5, htL⟩ := Finset.mem_Icc.mp ht
      unfold isActiveWin9
      have hs : ∀ (d : ℕ) (_hd : d ≤ 5), (⟨Ystar + t - d, by omega⟩ : Fin B_end) = ⟨Ystar + (t - d), by omega⟩ :=
        fun d _hd => Fin.ext (by dsimp only; omega)
      have ha : ∀ (d : ℕ) (_hd : d ≤ 3), (⟨Ystar + t + d, by omega⟩ : Fin B_end) = ⟨Ystar + (t + d), by omega⟩ :=
        fun d _hd => Fin.ext (by dsimp only; omega)
      constructor
      · rintro ⟨_, _, c0, c1, c2, c3, c4, c5, c6, c7⟩
        refine ⟨ht5, by omega, ?_⟩
        rw [hs 5 (by omega), hb_w2 (t - 5) (by omega)] at c0
        rw [hs 4 (by omega), hb_w2 (t - 4) (by omega)] at c1
        rw [hs 3 (by omega), hb_w2 (t - 3) (by omega)] at c2
        rw [hs 2 (by omega), hb_w2 (t - 2) (by omega)] at c3
        rw [hs 1 (by omega), hb_w2 (t - 1) (by omega)] at c4
        rw [hb_w2 t (by omega)] at c5
        rw [ha 1 (by omega), ha 2 (by omega), hb_w2 (t + 1) (by omega), hb_w2 (t + 2) (by omega)] at c6
        rw [ha 3 (by omega), hb_w2 (t + 3) (by omega)] at c7
        exact ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
      · rintro ⟨_, _, c0, c1, c2, c3, c4, c5, c6, c7⟩
        refine ⟨by omega, by omega, ?_⟩
        rw [hs 5 (by omega), hs 4 (by omega), hs 3 (by omega), hs 2 (by omega), hs 1 (by omega),
          ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
          hb_w2 (t - 5) (by omega), hb_w2 (t - 4) (by omega), hb_w2 (t - 3) (by omega),
          hb_w2 (t - 2) (by omega), hb_w2 (t - 1) (by omega), hb_w2 t (by omega),
          hb_w2 (t + 1) (by omega), hb_w2 (t + 2) (by omega), hb_w2 (t + 3) (by omega)]
        exact ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
    have hfilt_eq : (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 b (Ystar + t)) =
        (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t) := by
      ext t; simp only [Finset.mem_filter]; exact and_congr_right fun ht => hact_iff t ht
    dsimp only [winProd]; rw [hfilt_eq]
    refine prod_le_prod_real_w274 _ _ _ (fun _ _ => abs_nonneg _) fun t ht => ?_
    have ⟨ht5, htL⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
    have hcnt_b : countLe b (Ystar + t) = countTrue pre + countTrue w₁ + countLe w₂ t := by
      have hle_lt : countLe b (Ystar + t) = countLt b (Ystar + t + 1) := by
        unfold countLe countLt
        exact congrArg Finset.card (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_congr_left' (by omega))
      rw [hle_lt]
      have h1 : countLt b (Ystar + t + 1) =
          (Finset.univ.filter (fun i : Fin B_end => i.val < m₁ ∧ b i = true)).card +
          (Finset.univ.filter (fun i : Fin B_end => m₁ ≤ i.val ∧ i.val < Ystar ∧ b i = true)).card +
          (Finset.univ.filter (fun i : Fin B_end => Ystar ≤ i.val ∧ i.val < Ystar + t + 1 ∧ b i = true)).card := by
        have hs1 : Finset.univ.filter (fun i : Fin B_end => i.val < Ystar + t + 1 ∧ b i = true) =
            (Finset.univ.filter (fun i : Fin B_end => i.val < Ystar ∧ b i = true)) ∪
            (Finset.univ.filter (fun i : Fin B_end => Ystar ≤ i.val ∧ i.val < Ystar + t + 1 ∧ b i = true)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨h1', h2'⟩; by_cases hY : i.val < Ystar
            · exact Or.inl ⟨hY, h2'⟩
            · exact Or.inr ⟨by omega, h1', h2'⟩
          · rintro (⟨h1', h2'⟩ | ⟨_, h1', h2'⟩)
            · exact ⟨by omega, h2'⟩
            · exact ⟨h1', h2'⟩
        have hd1 : Disjoint (Finset.univ.filter (fun i : Fin B_end => i.val < Ystar ∧ b i = true))
            (Finset.univ.filter (fun i : Fin B_end => Ystar ≤ i.val ∧ i.val < Ystar + t + 1 ∧ b i = true)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
        have hs2 : Finset.univ.filter (fun i : Fin B_end => i.val < Ystar ∧ b i = true) =
            (Finset.univ.filter (fun i : Fin B_end => i.val < m₁ ∧ b i = true)) ∪
            (Finset.univ.filter (fun i : Fin B_end => m₁ ≤ i.val ∧ i.val < Ystar ∧ b i = true)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨h1', h2'⟩; by_cases hm : i.val < m₁
            · exact Or.inl ⟨hm, h2'⟩
            · exact Or.inr ⟨by omega, h1', h2'⟩
          · rintro (⟨h1', h2'⟩ | ⟨_, h1', h2'⟩)
            · exact ⟨by omega, h2'⟩
            · exact ⟨h1', h2'⟩
        have hd2 : Disjoint (Finset.univ.filter (fun i : Fin B_end => i.val < m₁ ∧ b i = true))
            (Finset.univ.filter (fun i : Fin B_end => m₁ ≤ i.val ∧ i.val < Ystar ∧ b i = true)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
        unfold countLt; rw [hs1, Finset.card_union_of_disjoint hd1, hs2, Finset.card_union_of_disjoint hd2]
      rw [h1]; congr 1
      · congr 1
        · refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
          · intro i hi; have ⟨h1', h2'⟩ := (Finset.mem_filter.mp hi).2
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            simpa [b, glueFull, glueBits, show i.val < m_end by omega, h1'] using h2'
          · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j hj
            have hjlt := j.isLt
            refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt, ?_⟩, by ext; rfl⟩
            simpa [b, glueFull, glueBits, show j.val < m_end by omega, j.isLt] using (Finset.mem_filter.mp hj).2
        · refine Finset.card_bij (fun i hi => ⟨i.val - m₁, by have := (Finset.mem_filter.mp hi).2.1; have := (Finset.mem_filter.mp hi).2.2.1; omega⟩) ?_ ?_ ?_
          · intro i hi; have ⟨h1', h2', h3'⟩ := (Finset.mem_filter.mp hi).2
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            have hilt := i.isLt
            simpa [b, glueFull, glueBits, glueMid, show i.val < m_end by omega,
              show ¬ (i.val < m₁) by omega, show i.val - m₁ < m₂ by omega] using h3'
          · intro i₁ h1' i₂ h2' h
            have a1 := (Finset.mem_filter.mp h1').2.1; have a2 := (Finset.mem_filter.mp h2').2.1
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
          · intro j hj
            have hjlt := j.isLt
            refine ⟨⟨m₁ + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩⟩,
              Fin.ext (by dsimp only; omega)⟩
            simpa [b, glueFull, glueBits, glueMid, show m₁ + j.val < m_end by omega,
              show ¬ (m₁ + j.val < m₁) by omega, j.isLt] using (Finset.mem_filter.mp hj).2
      · refine Finset.card_bij (fun i hi => ⟨i.val - Ystar, by have := (Finset.mem_filter.mp hi).2.2.1; omega⟩) ?_ ?_ ?_
        · intro i hi; have ⟨h1', h2', h3'⟩ := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
          have := hb_w2 (i.val - Ystar) (by omega)
          have hidx : (⟨Ystar + (i.val - Ystar), by omega⟩ : Fin B_end) = i := Fin.ext (by dsimp only; omega)
          rw [hidx] at this; rwa [← this]
        · intro i₁ h1' i₂ h2' h
          have a1 := (Finset.mem_filter.mp h1').2.1; have a2 := (Finset.mem_filter.mp h2').2.1
          have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
        · intro j hj; have ⟨h1', h2'⟩ := (Finset.mem_filter.mp hj).2
          have hjlt := j.isLt
          refine ⟨⟨Ystar + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩⟩,
            Fin.ext (by dsimp only; omega)⟩
          rw [hb_w2 j.val j.isLt]; exact h2'
    have hcnt_ge_k0 : k₀ ≤ countLe b (Ystar + t) := by omega
    have hdiff_k0 : countLe b (Ystar + t) - k₀ = K_shift + countLe w₂ t := by dsimp [K_shift]; omega
    have hphase_eq : ((c_odd * (3 : ℤ) ^ countLe b (Ystar + t) : ℤ) : ℝ) * (z_val : ℝ) / (2 ^ (Vstar + t) : ℝ) =
        (((3 : ℤ) ^ (countLe b (Ystar + t) - k₀) * r₀ : ℤ) : ℝ) / (2 ^ (Vstar + t) : ℝ) +
        ((3 : ℝ) ^ countLe w₂ t) * (((3 : ℤ) ^ K_shift * u_odd : ℤ) : ℝ) / (2 ^ t : ℝ) := by
      have hz_id : c_odd * (3 : ℤ) ^ countLe b (Ystar + t) * (z_val : ℤ) =
          (3 : ℤ) ^ (countLe b (Ystar + t) - k₀) * r₀ +
          (3 : ℤ) ^ countLe w₂ t * ((3 : ℤ) ^ K_shift * u_odd) * (2 : ℤ) ^ Vstar := by
        have hpow1 : (3 : ℤ) ^ countLe b (Ystar + t) = (3 : ℤ) ^ (countLe b (Ystar + t) - k₀) * (3 : ℤ) ^ k₀ := by
          rw [← pow_add, Nat.sub_add_cancel hcnt_ge_k0]
        have hpow2 : (3 : ℤ) ^ (countLe b (Ystar + t) - k₀) = (3 : ℤ) ^ countLe w₂ t * (3 : ℤ) ^ K_shift := by
          rw [hdiff_k0, pow_add, mul_comm]
        calc c_odd * (3 : ℤ) ^ countLe b (Ystar + t) * (z_val : ℤ)
            = (3 : ℤ) ^ (countLe b (Ystar + t) - k₀) * ((3 : ℤ) ^ k₀ * c_odd * (z_val : ℤ)) := by rw [hpow1]; ring
          _ = (3 : ℤ) ^ (countLe b (Ystar + t) - k₀) * (r₀ + u_odd * (2 : ℤ) ^ Vstar) := by rw [hM_eq]
          _ = (3 : ℤ) ^ (countLe b (Ystar + t) - k₀) * r₀ +
                ((3 : ℤ) ^ countLe w₂ t * (3 : ℤ) ^ K_shift) * (u_odd * (2 : ℤ) ^ Vstar) := by rw [mul_add, ← hpow2]
          _ = _ := by ring
      have hzR : ((c_odd * (3 : ℤ) ^ countLe b (Ystar + t) : ℤ) : ℝ) * (z_val : ℝ) =
          (((3 : ℤ) ^ (countLe b (Ystar + t) - k₀) * r₀ : ℤ) : ℝ) +
          ((3 : ℝ) ^ countLe w₂ t) * (((3 : ℤ) ^ K_shift * u_odd : ℤ) : ℝ) * (2 : ℝ) ^ Vstar := by
        have := congrArg (fun n : ℤ => (n : ℝ)) hz_id
        push_cast at this ⊢; exact this
      rw [hzR, add_div, pow_add]
      congr 1; field_simp [(by positivity : (2 : ℝ) ^ Vstar ≠ 0), (by positivity : (2 : ℝ) ^ t ≠ 0)]
    have hw0_mod : ((2 : ℤ) ^ t) ∣ (((3 : ℤ) ^ K_shift * u_odd : ℤ) - (w₀.val : ℤ)) := by
      have hdvd_L : ((2 : ℤ) ^ L_r) ∣ (((3 : ℤ) ^ K_shift * u_odd : ℤ) - (w₀.val : ℤ)) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        push_cast; rw [ZMod.natCast_zmod_val]; dsimp [w₀]; ring
      exact dvd_trans (pow_dvd_pow (2 : ℤ) htL) hdvd_L
    rcases hw0_mod with ⟨q_int, hq_int⟩
    set ε_t : ℝ := (((3 : ℤ) ^ (countLe b (Ystar + t) - k₀) * r₀ : ℤ) : ℝ) / (2 ^ (Vstar + t) : ℝ)
    have harg_rew : Real.pi * ((c_odd * (3 : ℤ) ^ countLe b (Ystar + t) : ℤ) : ℝ) * (z_val : ℝ) / (2 ^ (Vstar + t) : ℝ) =
        Real.pi * (ε_t + ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ)) +
        (((3 : ℤ) ^ countLe w₂ t * q_int : ℤ) : ℝ) * Real.pi := by
      rw [show Real.pi * ((c_odd * (3 : ℤ) ^ countLe b (Ystar + t) : ℤ) : ℝ) * (z_val : ℝ) / (2 ^ (Vstar + t) : ℝ) =
        Real.pi * (((c_odd * (3 : ℤ) ^ countLe b (Ystar + t) : ℤ) : ℝ) * (z_val : ℝ) / (2 ^ (Vstar + t) : ℝ)) by ring,
        hphase_eq]
      have hqR : (((3 : ℤ) ^ K_shift * u_odd : ℤ) : ℝ) = (w₀.val : ℝ) + (2 : ℝ) ^ t * (q_int : ℝ) := by
        have := congrArg (fun n : ℤ => (n : ℝ)) hq_int; push_cast at this ⊢; linarith
      rw [hqR]; dsimp only [ε_t]; push_cast
      field_simp [(by positivity : (2 : ℝ) ^ t ≠ 0)]; ring
    rw [harg_rew, abs_cos_add_int_pi_w274]
    have hlip := abs_cos_pi_add_le_w274 ε_t (((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))
    rw [show Real.pi * (((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ)) =
      Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ) by ring] at hlip
    have hεt_le : |ε_t| ≤ (1 / 2 : ℝ) ^ (3 * L_r + 10) := by
      dsimp only [ε_t]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Vstar + t)),
        Int.cast_mul, abs_mul, Int.cast_pow, Int.cast_ofNat, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ _)]
      have h3_le : (3 : ℝ) ^ (countLe b (Ystar + t) - k₀) ≤ (3 : ℝ) ^ countLt b (Ystar + t + 1) := by
        have hle : countLe b (Ystar + t) - k₀ ≤ countLt b (Ystar + t + 1) := by
          have : countLe b (Ystar + t) = countLt b (Ystar + t + 1) := by
            unfold countLe countLt
            exact congrArg Finset.card (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_congr_left' (by omega))
          omega
        exact pow_le_pow_right₀ (by norm_num) hle
      have h2V_ge : (2 : ℝ) ^ (Ystar + t + 1) / (2 : ℝ) ^ (v + 1) ≤ (2 : ℝ) ^ (Vstar + t) := by
        rw [div_le_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hH_gt : (H_r : ℝ) + (v : ℝ) + x₀ + 3 * (L_r : ℝ) + 20 < prefHeight x₀ b (Ystar + t + 1) := by
        have hb_h : prefHeight x₀ b (Ystar + t + 1) = prefHeight H1 (glueMid w₁ w₂) (m₂ + t + 1) := by
          have h1 := prefHeight_glue_le_w274 hmend_le_B x₀
            (glueBits hm1_le_end pre (fun i => glueMid w₁ w₂ ⟨i.val, by omega⟩)) tail (Ystar + t + 1) (by omega)
          have h2 := prefHeight_glue_add_w274 hm1_le_end x₀ pre
            (fun i => glueMid w₁ w₂ ⟨i.val, by omega⟩) (m₂ + t + 1) (by omega)
          have hadd : m₁ + (m₂ + t + 1) = Ystar + t + 1 := by omega
          have hmid_eq : prefHeight H1 (fun i : Fin (m_end - m₁) => glueMid w₁ w₂ ⟨i.val, by omega⟩) (m₂ + t + 1) =
              prefHeight H1 (glueMid w₁ w₂) (m₂ + t + 1) := by
            have hreidx : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (f : Fin n₂ → Bool) (s : ℕ),
                prefHeight H1 (fun i : Fin n₁ => f ⟨i.val, by omega⟩) s = prefHeight H1 f s := by
              intro n₁ n₂ hn f s; subst hn; rfl
            exact hreidx (by omega) (glueMid w₁ w₂) (m₂ + t + 1)
          dsimp only [b, glueFull]; rw [h1, ← hadd, h2]; exact hmid_eq
        rw [hb_h]; exact hmid_height w₁ w₂ (m₂ + t + 1) (by omega)
      have hrat_h : (3 : ℝ) ^ countLt b (Ystar + t + 1) / (2 : ℝ) ^ (Ystar + t + 1) ≤
          (2 : ℝ) ^ (-(H_r : ℝ) - (v : ℝ) - 3 * (L_r : ℝ) - 20) := by
        rw [three_pow_div_two_pow_eq_height_w274 x₀ b (Ystar + t + 1)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hstep1 : (3 : ℝ) ^ (countLe b (Ystar + t) - k₀) * |(r₀ : ℝ)| / (2 : ℝ) ^ (Vstar + t) ≤
          ((3 : ℝ) ^ countLt b (Ystar + t + 1) / (2 : ℝ) ^ (Ystar + t + 1)) * ((2 : ℝ) ^ H_r * (2 : ℝ) ^ (v + 1)) := by
        have hnum : (3 : ℝ) ^ (countLe b (Ystar + t) - k₀) * |(r₀ : ℝ)| ≤
            (3 : ℝ) ^ countLt b (Ystar + t + 1) * (2 : ℝ) ^ H_r :=
          mul_le_mul h3_le hr0_le (abs_nonneg _) (by positivity)
        have hden := div_le_div₀ (by positivity) hnum (by positivity) h2V_ge
        calc _ ≤ ((3 : ℝ) ^ countLt b (Ystar + t + 1) * (2 : ℝ) ^ H_r) /
                ((2 : ℝ) ^ (Ystar + t + 1) / (2 : ℝ) ^ (v + 1)) := hden
          _ = _ := by field_simp [(by positivity : (2 : ℝ) ^ (Ystar + t + 1) ≠ 0), (by positivity : (2 : ℝ) ^ (v + 1) ≠ 0)]
      refine le_trans hstep1 (le_trans (mul_le_mul_of_nonneg_right hrat_h (by positivity)) ?_)
      rw [← Real.rpow_natCast (2 : ℝ) H_r, ← Real.rpow_natCast (2 : ℝ) (v + 1),
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
        one_div_pow, one_div, ← Real.rpow_natCast (2 : ℝ) (3 * L_r + 10), ← Real.rpow_neg (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; linarith
    exact le_trans hlip (add_le_add le_rfl (mul_le_mul_of_nonneg_left hεt_le Real.pi_pos.le))
  -- Step C: Reindex fiber by `(w₁, w₂, tail)` and integrate out `tail`, `w₂`, `w₁`!
  have hsum_glue : ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool => ∀ i : Fin m₁, b ⟨i.val, by omega⟩ = pre i),
        doobW x₀ b * winProd b ≤
      2 * (bitProb pre * doobH (B_end - m₁) H1) *
        ∑ w₁ : Fin m₂ → Bool, bitProb w₁ *
          gTWin9 L_r (((3 : ZMod (2 ^ L_r)) ^ ((countTrue pre - k₀) + countTrue w₁)) * (u_odd : ZMod (2 ^ L_r))) := by
    have hbij_sum : ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool => ∀ i : Fin m₁, b ⟨i.val, by omega⟩ = pre i),
          doobW x₀ b * winProd b =
        ∑ w₁ : Fin m₂ → Bool, ∑ w₂ : Fin (L_r + 4) → Bool, ∑ tail : Fin (B_end - m_end) → Bool,
          doobW x₀ (glueFull w₁ w₂ tail) * winProd (glueFull w₁ w₂ tail) := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      symm
      refine Finset.sum_bij (fun p _ => glueFull p.1.1 p.1.2 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p _; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun i => ?_⟩
        simp [glueFull, glueBits, show i.val < m_end by omega, i.isLt]
      · intro p₁ _ p₂ _ heq
        apply Prod.ext
        · apply Prod.ext
          · ext i
            have hv := congrFun heq ⟨m₁ + i.val, by omega⟩
            simp [glueFull, glueBits, glueMid, show m₁ + i.val < m_end by omega,
              show ¬ (m₁ + i.val < m₁) by omega, i.isLt] at hv
            exact hv
          · ext j
            have hv := congrFun heq ⟨Ystar + j.val, by omega⟩
            simp [glueFull, glueBits, glueMid, show Ystar + j.val < m_end by omega,
              show ¬ (Ystar + j.val < m₁) by omega, show ¬ (Ystar + j.val - m₁ < m₂) by omega,
              show Ystar + j.val - m₁ - m₂ = j.val by omega] at hv
            exact hv
        · ext j
          have hv := congrFun heq ⟨m_end + j.val, by omega⟩
          simp [glueFull, glueBits, show ¬ (m_end + j.val < m_end) by omega] at hv
          exact hv
      · intro b hb
        have hb_pre := (Finset.mem_filter.mp hb).2
        refine ⟨((fun i => b ⟨m₁ + i.val, by omega⟩, fun j => b ⟨Ystar + j.val, by omega⟩),
          fun j => b ⟨m_end + j.val, by omega⟩), Finset.mem_univ _, ?_⟩
        ext i; dsimp only [glueFull, glueBits, glueMid]
        split_ifs with h1 h2 h3
        · exact (hb_pre ⟨i.val, h2⟩).symm
        · congr 1; exact Fin.ext (by dsimp only; omega)
        · congr 1; exact Fin.ext (by dsimp only; omega)
        · congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hbij_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun w₁ _ => ?_
    set w₀ : ZMod (2 ^ L_r) := ((3 : ZMod (2 ^ L_r)) ^ ((countTrue pre - k₀) + countTrue w₁)) * (u_odd : ZMod (2 ^ L_r))
    have hinner_w2 : ∀ w₂ : Fin (L_r + 4) → Bool,
        ∑ tail : Fin (B_end - m_end) → Bool,
          doobW x₀ (glueFull w₁ w₂ tail) * winProd (glueFull w₁ w₂ tail) ≤
        2 * (bitProb pre * doobH (B_end - m₁) H1) *
          (bitProb w₁ * (bitProb w₂ * ∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t),
            (|Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))| + γ))) := by
      intro w₂
      have hstep1 : ∑ tail : Fin (B_end - m_end) → Bool,
            doobW x₀ (glueFull w₁ w₂ tail) * winProd (glueFull w₁ w₂ tail) ≤
          (∑ tail : Fin (B_end - m_end) → Bool, doobW x₀ (glueFull w₁ w₂ tail)) *
            ∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t),
              (|Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))| + γ) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun tail _ =>
          mul_le_mul_of_nonneg_left (hwin_ub w₁ w₂ tail) (doobW_nonneg_w274 _ _)
      have hpref_reidx : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (f : Fin n₂ → Bool) (s : ℕ),
          prefHeight H1 (fun i : Fin n₁ => f ⟨i.val, by omega⟩) s = prefHeight H1 f s := by
        intro n₁ n₂ hn f s; subst hn; rfl
      have hbit_reidx : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (f : Fin n₂ → Bool),
          bitProb (fun i : Fin n₁ => f ⟨i.val, by omega⟩) = bitProb f := by
        intro n₁ n₂ hn f; subst hn; rfl
      have hpref_end_surv : prefSurv x₀ (glueBits hm1_le_end pre (fun i => glueMid w₁ w₂ ⟨i.val, by omega⟩)) := by
        intro s hs
        by_cases hsm1 : s ≤ m₁
        · rw [prefHeight_glue_le_w274 _ x₀ pre _ s hsm1]; exact hpre_surv s hsm1
        · rw [show s = m₁ + (s - m₁) by omega, prefHeight_glue_add_w274 _ x₀ pre _ (s - m₁) (by omega),
            hpref_reidx (by omega) (glueMid w₁ w₂) (s - m₁)]
          exact hmid_surv w₁ w₂ (s - m₁) (by omega)
      have hsum_tail : ∑ tail : Fin (B_end - m_end) → Bool, doobW x₀ (glueFull w₁ w₂ tail) =
          bitProb pre * bitProb w₁ * bitProb w₂ *
            doobH (B_end - m_end) (prefHeight H1 (glueMid w₁ w₂) (m₂ + (L_r + 4))) := by
        have hprob_mid : bitProb (glueMid w₁ w₂) = bitProb w₁ * bitProb w₂ := by
          have hgm : glueMid w₁ w₂ = glueBits (show m₂ ≤ m₂ + (L_r + 4) by omega) w₁
              (fun j : Fin (m₂ + (L_r + 4) - m₂) => w₂ ⟨j.val, by omega⟩) := by
            ext i; by_cases hi : i.val < m₂ <;> simp [glueMid, glueBits, hi]
          rw [hgm, bitProb_glue_w274, hbit_reidx (by omega) w₂]
        have hbit_end : bitProb (glueBits hm1_le_end pre (fun i => glueMid w₁ w₂ ⟨i.val, by omega⟩)) =
            bitProb pre * bitProb w₁ * bitProb w₂ := by
          rw [bitProb_glue_w274, mul_assoc, hbit_reidx (by omega) (glueMid w₁ w₂), hprob_mid]
        have hH_end : prefHeight x₀ (glueBits hm1_le_end pre (fun i => glueMid w₁ w₂ ⟨i.val, by omega⟩)) m_end =
            prefHeight H1 (glueMid w₁ w₂) (m₂ + (L_r + 4)) := by
          have h2 := prefHeight_glue_add_w274 hm1_le_end x₀ pre
            (fun i => glueMid w₁ w₂ ⟨i.val, by omega⟩) (m_end - m₁) le_rfl
          rw [Nat.add_sub_cancel' hm1_le_end] at h2
          rw [h2, hpref_reidx (by omega) (glueMid w₁ w₂) (m_end - m₁)]
          congr 1; omega
        have hterm_t : ∀ tail : Fin (B_end - m_end) → Bool,
            doobW x₀ (glueFull w₁ w₂ tail) =
            (bitProb pre * bitProb w₁ * bitProb w₂) *
              doobW (prefHeight H1 (glueMid w₁ w₂) (m₂ + (L_r + 4))) tail := fun tail => by
          dsimp only [glueFull]
          rw [doobW_glue_w274 hmend_le_B x₀ _ hpref_end_surv tail, hbit_end, hH_end]
        simp_rw [hterm_t, ← Finset.mul_sum, ← doobH_eq_sum_w274]
      rw [hsum_tail] at hstep1
      have hRN := hRN_le w₁ w₂
      calc _ ≤ (bitProb pre * bitProb w₁ * bitProb w₂ * (2 * doobH (B_end - m₁) H1)) *
              ∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t),
                (|Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))| + γ) :=
            le_trans hstep1 (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hRN (mul_nonneg (mul_nonneg (bitProb_nonneg_w274 pre)
                (bitProb_nonneg_w274 w₁)) (bitProb_nonneg_w274 w₂)))
              (Finset.prod_nonneg fun _ _ => by positivity))
        _ = _ := by ring
    calc ∑ w₂ : Fin (L_r + 4) → Bool, ∑ tail : Fin (B_end - m_end) → Bool, _
        ≤ ∑ w₂ : Fin (L_r + 4) → Bool,
            2 * (bitProb pre * doobH (B_end - m₁) H1) *
              (bitProb w₁ * (bitProb w₂ * ∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 w₂ t),
                (|Real.cos (Real.pi * ((3 : ℝ) ^ countLe w₂ t) * (w₀.val : ℝ) / (2 ^ t : ℝ))| + γ))) :=
          Finset.sum_le_sum fun w₂ _ => hinner_w2 w₂
      _ = 2 * (bitProb pre * doobH (B_end - m₁) H1) * (bitProb w₁ * gTWin9 L_r w₀) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; rfl
  refine le_trans hsum_glue ?_
  -- Step D: Apply Binomial unimodality equidistribution (`binom_mod_equidist_w274`) with `M = 2^(L_r - 2)`!
  set M_ord : ℕ := 2 ^ (L_r - 2)
  have hM_ord_pos : 1 ≤ M_ord := Nat.one_le_two_pow
  have hord3 : orderOf (3 : ZMod (2 ^ L_r)) = M_ord :=
    theorem_period_2pow_haar_reduction.1 L_r (by omega)
  have hpow_mod : ∀ n : ℕ, (3 : ZMod (2 ^ L_r)) ^ n = (3 : ZMod (2 ^ L_r)) ^ (n % M_ord) := by
    intro n; conv_lhs => rw [← Nat.div_add_mod n M_ord]
    rw [pow_add, pow_mul, ← hord3, pow_orderOf_eq_one, one_pow, one_mul]
  set a_sh : ℕ := countTrue pre - k₀
  have hfib_w1 := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin m₂ → Bool)))
    (t := (Finset.univ : Finset (Fin M_ord)))
    (g := fun w₁ => (⟨(a_sh + countTrue w₁) % M_ord, Nat.mod_lt _ hM_ord_pos⟩ : Fin M_ord))
    (fun _ _ => Finset.mem_univ _)
    (fun w₁ => bitProb w₁ * gTWin9 L_r (((3 : ZMod (2 ^ L_r)) ^ (a_sh + countTrue w₁)) * (u_odd : ZMod (2 ^ L_r))))
  have hsum_w1_le : ∑ w₁ : Fin m₂ → Bool,
        bitProb w₁ * gTWin9 L_r (((3 : ZMod (2 ^ L_r)) ^ (a_sh + countTrue w₁)) * (u_odd : ZMod (2 ^ L_r))) ≤
      8 * ((1 - 1 / 8000 : ℝ) ^ ((L_r - 4) / 9) + (1 / 2 : ℝ) ^ L_r) := by
    rw [← hfib_w1]
    have hterm_r : ∀ r : Fin M_ord,
        ∑ w₁ ∈ Finset.univ.filter (fun w₁ : Fin m₂ → Bool =>
            (⟨(a_sh + countTrue w₁) % M_ord, Nat.mod_lt _ hM_ord_pos⟩ : Fin M_ord) = r),
          bitProb w₁ * gTWin9 L_r (((3 : ZMod (2 ^ L_r)) ^ (a_sh + countTrue w₁)) * (u_odd : ZMod (2 ^ L_r))) ≤
        (8 / (2 ^ L_r : ℝ)) * gTWin9 L_r (((3 : ZMod (2 ^ L_r)) ^ r.val) * (u_odd : ZMod (2 ^ L_r))) := by
      intro r
      have hconst : ∀ w₁ ∈ Finset.univ.filter (fun w₁ : Fin m₂ → Bool =>
          (⟨(a_sh + countTrue w₁) % M_ord, Nat.mod_lt _ hM_ord_pos⟩ : Fin M_ord) = r),
          bitProb w₁ * gTWin9 L_r (((3 : ZMod (2 ^ L_r)) ^ (a_sh + countTrue w₁)) * (u_odd : ZMod (2 ^ L_r))) =
          bitProb w₁ * gTWin9 L_r (((3 : ZMod (2 ^ L_r)) ^ r.val) * (u_odd : ZMod (2 ^ L_r))) := by
        intro w₁ hw₁
        have hmod : (a_sh + countTrue w₁) % M_ord = r.val := congrArg Fin.val (Finset.mem_filter.mp hw₁).2
        rw [hpow_mod (a_sh + countTrue w₁), hmod]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (gTWin9_nonneg_w274 _ _)
      have hfilt_eq : Finset.univ.filter (fun w₁ : Fin m₂ → Bool =>
          (⟨(a_sh + countTrue w₁) % M_ord, Nat.mod_lt _ hM_ord_pos⟩ : Fin M_ord) = r) =
          Finset.univ.filter (fun w₁ : Fin m₂ → Bool => (a_sh + countTrue w₁) % M_ord = r.val) := by
        ext w₁; simp [Fin.ext_iff]
      rw [hfilt_eq]
      have hm2_pos : 1 ≤ m₂ := by rw [hm2_eq]; exact Nat.mul_pos (by norm_num) Nat.one_le_two_pow
      have heq := binom_mod_equidist_w274 m₂ M_ord a_sh hm2_pos hM_ord_pos r
      have hsqrt_m2 : Real.sqrt (m₂ : ℝ) = 4 * (2 : ℝ) ^ L_r := by
        have hm2R : (m₂ : ℝ) = (4 * (2 : ℝ) ^ L_r) ^ 2 := by
          rw [hm2_eq]; push_cast; rw [mul_pow, ← pow_mul, mul_comm L_r 2]; norm_num
        rw [hm2R, Real.sqrt_sq (by positivity)]
      have hM_eq2 : (1 / (M_ord : ℝ)) = 4 / (2 : ℝ) ^ L_r := by
        dsimp only [M_ord]; push_cast
        have h2L : (2 : ℝ) ^ L_r = 4 * (2 : ℝ) ^ (L_r - 2) := by
          rw [show L_r = (L_r - 2) + 2 by omega, pow_add]; norm_num; ring
        rw [h2L]; field_simp [(by positivity : (2 : ℝ) ^ (L_r - 2) ≠ 0)]
      rw [hsqrt_m2, hM_eq2] at heq
      have hle8 : 4 / (2 : ℝ) ^ L_r + 2 / (4 * (2 : ℝ) ^ L_r) ≤ 8 / (2 : ℝ) ^ L_r := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ L_r := by positivity
        rw [show 2 / (4 * (2 : ℝ) ^ L_r) = (1 / 2 : ℝ) / (2 : ℝ) ^ L_r by ring, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hpos.le
      exact le_trans heq hle8
    have hinj_r : Function.Injective (fun r : Fin M_ord =>
        ((3 : ZMod (2 ^ L_r)) ^ r.val) * (u_odd : ZMod (2 ^ L_r))) := by
      intro r₁ r₂ heq
      have hu_unit : IsUnit (u_odd : ZMod (2 ^ L_r)) := by
        have hcop : IsCoprime u_odd ((2 : ℤ) ^ L_r) :=
          Int.isCoprime_iff_gcd_eq_one.mpr (by
            have h1 : Nat.Coprime u_odd.natAbs 2 :=
              Nat.coprime_two_right.mpr (by rcases hu_odd with ⟨q, hq⟩; rw [Nat.odd_iff]; omega)
            simpa [Int.gcd] using h1.pow_right L_r)
        rcases hcop with ⟨a, b, hab⟩
        refine isUnit_iff_exists_inv.mpr ⟨(a : ZMod (2 ^ L_r)), ?_⟩
        have h := congrArg (fun n : ℤ => (n : ZMod (2 ^ L_r))) hab
        push_cast at h
        have h0 : (2 : ZMod (2 ^ L_r)) ^ L_r = 0 := by
          have : ((2 ^ L_r : ℕ) : ZMod (2 ^ L_r)) = 0 := ZMod.natCast_self (2 ^ L_r)
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
        rw [h0, mul_zero, add_zero, mul_comm] at h; exact h
      have hpow_eq : (3 : ZMod (2 ^ L_r)) ^ r₁.val = (3 : ZMod (2 ^ L_r)) ^ r₂.val :=
        hu_unit.mul_right_cancel heq
      have hsub : ∀ a b : Fin M_ord, a.val ≤ b.val →
          (3 : ZMod (2 ^ L_r)) ^ a.val = (3 : ZMod (2 ^ L_r)) ^ b.val → a = b := by
        intro a b hab hpeq
        have hu3 : IsUnit (3 : ZMod (2 ^ L_r)) :=
          (ZMod.isUnit_iff_coprime 3 (2 ^ L_r)).mpr ((by decide : Nat.Coprime 3 2).pow_right L_r)
        have h1 : (3 : ZMod (2 ^ L_r)) ^ (b.val - a.val) = 1 := by
          apply (hu3.pow a.val).mul_left_cancel
          rw [← pow_add, Nat.add_sub_cancel' hab, mul_one]; exact hpeq.symm
        have hdvd := orderOf_dvd_of_pow_eq_one h1
        rw [hord3] at hdvd
        have h0 : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        exact Fin.ext (by omega)
      rcases le_total r₁.val r₂.val with hle | hle
      · exact hsub r₁ r₂ hle hpow_eq
      · exact (hsub r₂ r₁ hle hpow_eq.symm).symm
    have hmaps : ∀ r : Fin M_ord,
        ((3 : ZMod (2 ^ L_r)) ^ r.val) * (u_odd : ZMod (2 ^ L_r)) ∈ oddCoset L_r 1 1 := by
      intro r; unfold oddCoset; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      simp only [pow_one]
      have h2dvd : 2 ∣ 2 ^ L_r := dvd_pow_self 2 (by omega)
      have hcast := map_natCast (ZMod.castHom h2dvd (ZMod 2))
        (((3 : ZMod (2 ^ L_r)) ^ r.val * (u_odd : ZMod (2 ^ L_r))).val)
      rw [ZMod.natCast_zmod_val, map_mul, map_pow, map_ofNat, map_intCast] at hcast
      have h3_2 : (3 : ZMod 2) = 1 := by decide
      have hu_2 : (u_odd : ZMod 2) = 1 := by
        rcases hu_odd with ⟨q, rfl⟩; push_cast
        have h2z : (2 : ZMod 2) = 0 := by decide
        rw [h2z, zero_mul, zero_add]
      rw [h3_2, one_pow, hu_2, one_mul] at hcast
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast] at hv; exact hv.symm
    calc ∑ r : Fin M_ord, _
        ≤ ∑ r : Fin M_ord, (8 / (2 ^ L_r : ℝ)) * gTWin9 L_r (((3 : ZMod (2 ^ L_r)) ^ r.val) * (u_odd : ZMod (2 ^ L_r))) :=
          Finset.sum_le_sum fun r _ => hterm_r r
      _ = (8 / (2 ^ L_r : ℝ)) * ∑ r : Fin M_ord, gTWin9 L_r (((3 : ZMod (2 ^ L_r)) ^ r.val) * (u_odd : ZMod (2 ^ L_r))) :=
          (Finset.mul_sum ..).symm
      _ ≤ (8 / (2 ^ L_r : ℝ)) * ∑ w₀ ∈ oddCoset L_r 1 1, gTWin9 L_r w₀ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Finset.sum_image (fun a _ b _ h => hinj_r h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun w hw => by rcases Finset.mem_image.mp hw with ⟨r, _, rfl⟩; exact hmaps r)
            (fun w _ _ => gTWin9_nonneg_w274 _ w)
      _ = 4 * ((1 / (2 ^ (L_r - 1) : ℝ)) * ∑ w₀ ∈ oddCoset L_r 1 1, gTWin9 L_r w₀) := by
          have h2L : (2 : ℝ) ^ L_r = 2 * (2 : ℝ) ^ (L_r - 1) := by
            conv_lhs => rw [show L_r = (L_r - 1) + 1 by omega, pow_succ']
          rw [h2L]; field_simp [(by positivity : (2 : ℝ) ^ (L_r - 1) ≠ 0)]; ring
      _ ≤ 4 * ((1 - 1 / 8000 : ℝ) ^ ((L_r - 4) / 9) + (1 / 2 : ℝ) ^ L_r) :=
          mul_le_mul_of_nonneg_left (gTWin9_odd_avg_le_w274 L_r hLr16) (by norm_num)
      _ ≤ 8 * ((1 - 1 / 8000 : ℝ) ^ ((L_r - 4) / 9) + (1 / 2 : ℝ) ^ L_r) := by
          have hnn : 0 ≤ (1 - 1 / 8000 : ℝ) ^ ((L_r - 4) / 9) + (1 / 2 : ℝ) ^ L_r := by positivity
          linarith
  have hdoob_nn : 0 ≤ bitProb pre * doobH (B_end - m₁) H1 :=
    mul_nonneg (bitProb_nonneg_w274 pre)
      (le_of_lt (lt_trans hH1_pos (theorem_doob_h_transform_ballot_sandwich.1 (B_end - m₁) false false H1 hH1_pos).1))
  calc 2 * (bitProb pre * doobH (B_end - m₁) H1) *
        ∑ w₁ : Fin m₂ → Bool, bitProb w₁ * gTWin9 L_r (((3 : ZMod (2 ^ L_r)) ^ (a_sh + countTrue w₁)) * (u_odd : ZMod (2 ^ L_r)))
      ≤ 2 * (bitProb pre * doobH (B_end - m₁) H1) *
        (8 * ((1 - 1 / 8000 : ℝ) ^ ((L_r - 4) / 9) + (1 / 2 : ℝ) ^ L_r)) :=
        mul_le_mul_of_nonneg_left hsum_w1_le (by linarith)
    _ = (16 * ((1 - 1 / 8000 : ℝ) ^ ((L_r - 4) / 9) + (1 / 2 : ℝ) ^ L_r)) *
          (bitProb pre * doobH (B_end - m₁) H1) := by ring

/-- **Pillar 1, Theorem 1 (`theorem_p1_large_scale_kink_kill`).**
Unconditional `p = 1` Large-Scale Kink Kill on `isActiveWin9` (Wave 273B Lemma 1.2):
For EVERY fixed `R_pow v u A₀ y₀ H_r : ℕ` and `ε η : ℝ` (`0 < ε`, `0 < η`, `v + 5 ≤ A₀`, `A₀ ≤ y₀`),
there exist explicit constants `L_r Y_min : ℕ` (100% independent of `E` and `z`!) such that for
EVERY `E ≥ A₀ + 3 + R_pow + 20`, EVERY `z : ZMod (2^E)`, EVERY odd `c_odd : ℤ`, EVERY rational
`(r₀, k₀)` with `k₀ ≤ y₀` and `|(r₀ : ℝ)| ≤ (2 : ℝ) ^ H_r`, and EVERY walk subset `B_q` carrying
Doob mass `≥ η * doobH B_end ((u + 1) * θ_c)` on which `prefSurv`, `countLe b y₀ ≥ k₀`, and
`ε / 2 < win9CosProd ... b z`:
if `M_diff := (3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀` is nonzero and `Y_min ≤ M_diff.natAbs.factorization 2`,
then `E - M_diff.natAbs.factorization 2 < L_r`! -/
theorem theorem_p1_large_scale_kink_kill
    (R_pow v u A₀ y₀ H_r : ℕ) (ε η : ℝ)
    (hε : 0 < ε) (hη : 0 < η) (hA0 : v + 5 ≤ A₀) (hAy : A₀ ≤ y₀) :
    ∃ L_r Y_min : ℕ, 16 ≤ L_r ∧ y₀ + 3 + R_pow - v ≤ Y_min ∧
      ∀ (E : ℕ) (c_odd : ℤ) (z : ZMod (2 ^ E)) (r₀ : ℤ) (k₀ : ℕ)
        (B_q : Finset (Fin (E + v - 3 - R_pow + 4) → Bool)),
        A₀ + 3 + R_pow + 20 ≤ E →
        Odd c_odd →
        k₀ ≤ y₀ →
        |(r₀ : ℝ)| ≤ (2 : ℝ) ^ H_r →
        (∀ b ∈ B_q, prefSurv (((u : ℝ) + 1) * θ_c) b ∧
          k₀ ≤ countLe b y₀ ∧
          ε / 2 < win9CosProd E (E + v - 3 - R_pow + 4) A₀ (E + v - 3 - R_pow) R_pow v c_odd b z) →
        η * doobH (E + v - 3 - R_pow + 4) (((u : ℝ) + 1) * θ_c) ≤
          ∑ b ∈ B_q, doobW (((u : ℝ) + 1) * θ_c) b →
        let M_diff : ℤ := (3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀
        M_diff ≠ 0 →
        Y_min ≤ M_diff.natAbs.factorization 2 →
        E - M_diff.natAbs.factorization 2 < L_r := by
  obtain ⟨hth_lo, hth_hi, hp_lo, _, hq_lo, _, _, _⟩ := theta_p_q_brackets_w274
  set x₀ : ℝ := ((u : ℝ) + 1) * θ_c
  have hx0_pos : 0 < x₀ := by dsimp [x₀]; positivity
  have hex_Lr : ∃ L_r : ℕ, 16 ≤ L_r ∧
      32 * ((1 - 1 / 8000 : ℝ) ^ ((L_r - 4) / 9) + (1 / 2 : ℝ) ^ L_r) < ε * η / 4 := by
    have hlim1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 - 1 / 8000) (by norm_num : (1 - 1 / 8000 : ℝ) < 1)
    have hlim2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hpos : 0 < ε * η / 256 := by positivity
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim1) (ε * η / 256) hpos
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim2) (ε * η / 256) hpos
    refine ⟨max 16 (max (9 * N₁ + 13) N₂), le_max_left _ _, ?_⟩
    set T := max 16 (max (9 * N₁ + 13) N₂)
    have h1 := hN₁ ((T - 4) / 9) (by dsimp [T]; omega)
    have h2 := hN₂ T (by dsimp [T]; omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1 h2
    linarith
  obtain ⟨L_r, hLr16, hLr_small⟩ := hex_Lr
  set m₂ : ℕ := 16 * 2 ^ (2 * L_r)
  set A_nat : ℕ := 2 * m₂ + 5 * L_r + H_r + v + 2 * (u + 2) + 40
  set A : ℝ := (A_nat : ℝ)
  have hA_ge1 : 1 ≤ A := by
    have : 1 ≤ A_nat := by dsimp [A_nat]; omega
    dsimp only [A]; exact_mod_cast this
  set reqM1 : ℕ := Nat.ceil ((4 * (A + 1) ^ 2 / (x₀ * η)) ^ 2) + 1
  set Y_min : ℕ := max (y₀ + 3 + R_pow - v) (3 + R_pow + y₀ + m₂ + reqM1 + 20)
  refine ⟨L_r, Y_min, hLr16, le_max_left _ _, ?_⟩
  intro E c_odd z r₀ k₀ B_q hE_ge _hc_odd hk0_le hr0_le hBq_prop hBq_mass M_diff hM_ne hV_ge
  let B_eff : ℕ := E + v - 3 - R_pow
  let B_end : ℕ := B_eff + 4
  set Vstar : ℕ := M_diff.natAbs.factorization 2
  by_contra hnot_lt
  push Not at hnot_lt
  have hVL_le_E : Vstar + L_r ≤ E := by omega
  set Ystar : ℕ := Vstar + v - 3 - R_pow
  have hYstar_ge_y0 : y₀ + m₂ + reqM1 + 10 ≤ Ystar := by
    dsimp only [Ystar, Y_min] at hV_ge ⊢; omega
  have hYstar_scale : Ystar + 3 + R_pow - v = Vstar := by
    dsimp only [Ystar, Y_min] at hV_ge ⊢; omega
  have hYstar_end : Ystar + L_r + 4 ≤ B_end := by
    dsimp only [B_end, B_eff, Ystar]; omega
  set m₁ : ℕ := Ystar - m₂
  have hm1_ge_y0 : y₀ + 1 ≤ m₁ := by omega
  have hm1_ge_req : reqM1 ≤ m₁ := by omega
  have hm1_le_Bend : m₁ ≤ B_end := by omega
  have hdoob_pos : 0 < doobH B_end x₀ :=
    lt_trans hx0_pos (theorem_doob_h_transform_ballot_sandwich.1 B_end false false x₀ hx0_pos).1
  -- Step 1: Low-height exclusion `∑_{b : H(m₁) ≤ A} doobW x₀ b ≤ (η / 4) * doobH B_end x₀`.
  have hlow_h : ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool => prefHeight x₀ b m₁ ≤ A), doobW x₀ b ≤
      (η / 4) * doobH B_end x₀ := by
    have h1 := doobW_low_height_bound_w274 x₀ A m₁ hx0_pos hA_ge1 (by omega) hm1_le_Bend
    have hsqrt_ge : 4 * (A + 1) ^ 2 / (x₀ * η) ≤ Real.sqrt (m₁ : ℝ) := by
      have hsq : (4 * (A + 1) ^ 2 / (x₀ * η)) ^ 2 ≤ (m₁ : ℝ) := by
        have hceil : (4 * (A + 1) ^ 2 / (x₀ * η)) ^ 2 ≤ (reqM1 : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil _ ≤ reqM1))
        exact le_trans hceil (by exact_mod_cast hm1_ge_req)
      have hsr := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at hsr
    have hdiv_le : (A + 1) ^ 2 / Real.sqrt (m₁ : ℝ) ≤ (η / 4) * x₀ := by
      have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hm1_pos)]
      have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : 0 ≤ (η / 4) * x₀)
      have hsimp : (η / 4) * x₀ * (4 * (A + 1) ^ 2 / (x₀ * η)) = (A + 1) ^ 2 := by
        field_simp [hx0_pos.ne', hη.ne']
      linarith
    have hdoob_gt : x₀ < doobH B_end x₀ :=
      (theorem_doob_h_transform_ballot_sandwich.1 B_end false false x₀ hx0_pos).1
    nlinarith
  -- Step 2: Factor `M_diff = 2^Vstar * u_odd` with `Odd u_odd`.
  have h2V_dvd : (2 : ℤ) ^ Vstar ∣ M_diff :=
    Int.natCast_dvd.mpr (Nat.ordProj_dvd M_diff.natAbs 2)
  set u_odd : ℤ := M_diff / (2 : ℤ) ^ Vstar
  have hM_eq : (3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) = r₀ + u_odd * (2 : ℤ) ^ Vstar := by
    have hdiv := (Int.ediv_mul_cancel h2V_dvd).symm
    change M_diff = u_odd * (2 : ℤ) ^ Vstar at hdiv
    dsimp only [M_diff] at hdiv; linarith
  have hu_odd : Odd u_odd := by
    rw [Int.odd_iff]
    by_contra hne1
    have hev : (2 : ℤ) ∣ u_odd := Int.dvd_of_emod_eq_zero (by omega)
    have h2V1 : (2 : ℤ) ^ (Vstar + 1) ∣ M_diff := by
      have hdiv := (Int.ediv_mul_cancel h2V_dvd).symm
      change M_diff = u_odd * (2 : ℤ) ^ Vstar at hdiv
      rw [hdiv, pow_succ']; rcases hev with ⟨q, hq⟩; exact ⟨q, by rw [hq]; ring⟩
    have hnat_dvd : 2 ^ (Vstar + 1) ∣ M_diff.natAbs := Int.natCast_dvd.mp (by simpa using h2V1)
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Int.natAbs_ne_zero.mpr hM_ne)).mp hnat_dvd
    dsimp [Vstar] at hle; omega
  -- Step 3: Restrict `B_q` to `S_high` (`H(m₁) > A ∧ k₀ ≤ countLt b m₁`) and apply Markov.
  set S_high : Finset (Fin B_end → Bool) :=
    Finset.univ.filter (fun b => A < prefHeight x₀ b m₁ ∧ k₀ ≤ countLt b m₁)
  have hBq_high : (3 * η / 4) * doobH B_end x₀ ≤ ∑ b ∈ B_q.filter (fun b => b ∈ S_high), doobW x₀ b := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not B_q (fun b => b ∈ S_high) (doobW x₀)).symm
    have hsub_low : B_q.filter (fun b => b ∉ S_high) ⊆
        Finset.univ.filter (fun b : Fin B_end → Bool => prefHeight x₀ b m₁ ≤ A) := by
      intro b hb; have ⟨hbq, hnot⟩ := Finset.mem_filter.mp hb
      have hk0_b : k₀ ≤ countLt b m₁ := by
        have hle_y0 := (hBq_prop b hbq).2.1
        refine le_trans hle_y0 (Finset.card_le_card fun i hi => ?_)
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2⟩
      have hleA : prefHeight x₀ b m₁ ≤ A := by
        by_contra hgt; push Not at hgt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hk0_b⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleA⟩
    have hlow_Bq : ∑ b ∈ B_q.filter (fun b => b ∉ S_high), doobW x₀ b ≤ (η / 4) * doobH B_end x₀ :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_low fun _ _ _ => doobW_nonneg_w274 _ _) hlow_h
    linarith [hBq_mass]
  let winProd : (Fin B_end → Bool) → ℝ := fun b =>
    ∏ t ∈ (Finset.Icc 5 L_r).filter (fun t => isActiveWin9 b (Ystar + t)),
      |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^ countLe b (Ystar + t) : ℤ) : ℝ) *
        (z.val : ℝ) / (2 ^ (Vstar + t) : ℝ))|
  have hcos_le_win : ∀ b : Fin B_end → Bool,
      win9CosProd E B_end A₀ B_eff R_pow v c_odd b z ≤ winProd b := by
    intro b; unfold win9CosProd
    have hsub : ((Finset.Icc 5 L_r).filter (fun t => isActiveWin9 b (Ystar + t))).image (fun t => Ystar + t) ⊆
        (Finset.Icc A₀ B_eff).filter (fun y => isActiveWin9 b y) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      have ⟨htI, hact⟩ := Finset.mem_filter.mp ht; have ⟨_, htL⟩ := Finset.mem_Icc.mp htI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp [B_eff, Ystar]; omega⟩, hact⟩
    have hprod_le : ∏ y ∈ (Finset.Icc A₀ B_eff).filter (fun y => isActiveWin9 b y),
          |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^ countLe b y : ℤ) : ℝ) *
            (z.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))| ≤
        ∏ y ∈ ((Finset.Icc 5 L_r).filter (fun t => isActiveWin9 b (Ystar + t))).image (fun t => Ystar + t),
          |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^ countLe b y : ℤ) : ℝ) *
            (z.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))| := by
      rw [← Finset.prod_sdiff hsub]
      refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) ?_
      simpa using prod_le_prod_real_w274 _ _ (fun _ => 1) (fun _ _ => abs_nonneg _)
        (fun _ _ => Real.abs_cos_le_one _)
    refine le_trans hprod_le (le_of_eq ?_)
    rw [Finset.prod_image (fun a _ b _ h => by omega)]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hexp : Ystar + t + 3 + R_pow - v = Vstar + t := by omega
    rw [hexp]
  have hmarkov_win : (3 * ε * η / 8) * doobH B_end x₀ ≤ ∑ b ∈ S_high, doobW x₀ b * winProd b := by
    have h1 : (ε / 2) * ∑ b ∈ B_q.filter (fun b => b ∈ S_high), doobW x₀ b ≤
        ∑ b ∈ B_q.filter (fun b => b ∈ S_high), doobW x₀ b * winProd b := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b hb => ?_
      have hbq := (Finset.mem_filter.mp hb).1
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_trans (hBq_prop b hbq).2.2.le (hcos_le_win b)) (doobW_nonneg_w274 _ _)
    have h2 : ∑ b ∈ B_q.filter (fun b => b ∈ S_high), doobW x₀ b * winProd b ≤
        ∑ b ∈ S_high, doobW x₀ b * winProd b :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => (Finset.mem_filter.mp hb).2)
        (fun b _ _ => mul_nonneg (doobW_nonneg_w274 _ _) (Finset.prod_nonneg fun _ _ => abs_nonneg _))
    have h3 : (ε / 2) * ((3 * η / 4) * doobH B_end x₀) ≤ (ε / 2) * ∑ b ∈ B_q.filter (fun b => b ∈ S_high), doobW x₀ b :=
      mul_le_mul_of_nonneg_left hBq_high (by positivity)
    linarith
  -- Step 4: Sum `p1_kink_kill_pre_bound_w274` over all `pre ∈ PreSet`!
  let proj1 : (Fin B_end → Bool) → (Fin m₁ → Bool) := fun b i => b ⟨i.val, by omega⟩
  have hcount_proj1 : ∀ b : Fin B_end → Bool, countLt b m₁ = countTrue (proj1 b) := by
    intro b; unfold countLt countTrue proj1
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt, (Finset.mem_filter.mp hj).2⟩, by ext; rfl⟩
  have hheight_proj1 : ∀ b : Fin B_end → Bool, prefHeight x₀ b m₁ = prefHeight x₀ (proj1 b) m₁ := by
    intro b; unfold prefHeight
    have h1 : (Finset.univ.filter (fun i : Fin B_end => i.val < m₁ ∧ b i = true)).card = countLt b m₁ := rfl
    have h2 : (Finset.univ.filter (fun i : Fin m₁ => i.val < m₁ ∧ proj1 b i = true)).card = countTrue (proj1 b) := by
      unfold countTrue; congr 1; ext i; simp
    rw [h1, h2, hcount_proj1 b]
  let PreSet : Finset (Fin m₁ → Bool) := Finset.univ.filter (fun pre =>
    prefSurv x₀ pre ∧ A < prefHeight x₀ pre m₁ ∧ k₀ ≤ countTrue pre)
  have hS_high_sum : ∑ b ∈ S_high, doobW x₀ b * winProd b ≤
      (16 * ((1 - 1 / 8000 : ℝ) ^ ((L_r - 4) / 9) + (1 / 2 : ℝ) ^ L_r)) * doobH B_end x₀ := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := S_high.filter (fun b => prefSurv x₀ b)) (t := PreSet) (g := proj1)
      (fun b hb => by
        have ⟨hSh, hsurv⟩ := Finset.mem_filter.mp hb
        have ⟨hH, hk⟩ := (Finset.mem_filter.mp hSh).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by rwa [← hheight_proj1 b], by rwa [← hcount_proj1 b]⟩
        intro s hs
        have hbg : b = glueBits hm1_le_Bend (proj1 b) (fun j => b ⟨m₁ + j.val, by omega⟩) := by
          ext i; dsimp only [glueBits, proj1]; split_ifs with hik
          · rfl
          · congr 1; exact Fin.ext (by dsimp; omega)
        have := hsurv s (by omega)
        rwa [hbg, prefHeight_glue_le_w274 hm1_le_Bend x₀ (proj1 b) _ s hs] at this)
      (fun b => doobW x₀ b * winProd b)
    have hfilt_eq : ∑ b ∈ S_high, doobW x₀ b * winProd b =
        ∑ b ∈ S_high.filter (fun b => prefSurv x₀ b), doobW x₀ b * winProd b := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot => ?_
      have hns : ¬ prefSurv x₀ b := fun h => hnot (Finset.mem_filter.mpr ⟨hb, h⟩)
      unfold doobW; rw [ite_eq_right hns, zero_mul]
    rw [hfilt_eq, ← hfib]
    have hterm : ∀ pre ∈ PreSet,
        ∑ b ∈ (S_high.filter (fun b => prefSurv x₀ b)).filter (fun b => proj1 b = pre),
          doobW x₀ b * winProd b ≤
        (16 * ((1 - 1 / 8000 : ℝ) ^ ((L_r - 4) / 9) + (1 / 2 : ℝ) ^ L_r)) *
          (bitProb pre * doobH (B_end - m₁) (prefHeight x₀ pre m₁)) := by
      intro pre hpre
      have ⟨hpre_surv, hH_gtA, hk0_pre⟩ := (Finset.mem_filter.mp hpre).2
      have hH_hi : 2 * (m₂ : ℝ) + 5 * (L_r : ℝ) + (H_r : ℝ) + (v : ℝ) + x₀ + 40 < prefHeight x₀ pre m₁ := by
        have hA_eq : A = 2 * (m₂ : ℝ) + 5 * (L_r : ℝ) + (H_r : ℝ) + (v : ℝ) + 2 * ((u : ℝ) + 2) + 40 := by
          dsimp only [A, A_nat]; push_cast; ring
        have hx0_le : x₀ < 2 * ((u : ℝ) + 2) := by dsimp [x₀]; nlinarith
        linarith
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => congrFun (Finset.mem_filter.mp hb).2 i⟩)
        (fun b _ _ => mul_nonneg (doobW_nonneg_w274 _ _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)))
        (p1_kink_kill_pre_bound_w274 B_end L_r m₁ m₂ Ystar Vstar v H_r k₀ x₀ c_odd r₀ u_odd z.val pre
          hLr16 rfl (by omega) hYstar_end (by omega) hx0_pos hu_odd hM_eq hr0_le hpre_surv hH_hi hk0_pre)
    have htot_pre : ∑ pre ∈ PreSet, bitProb pre * doobH (B_end - m₁) (prefHeight x₀ pre m₁) ≤ doobH B_end x₀ := by
      have heq_f : ∀ pre ∈ PreSet,
          bitProb pre * doobH (B_end - m₁) (prefHeight x₀ pre m₁) =
          ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool => proj1 b = pre), doobW x₀ b := by
        intro pre hpre
        have hsurv := (Finset.mem_filter.mp hpre).2.1
        have h1 : Finset.univ.filter (fun b : Fin B_end → Bool => proj1 b = pre) =
            Finset.univ.filter (fun b : Fin B_end → Bool => ∀ i : Fin m₁, b ⟨i.val, by omega⟩ = pre i) := by
          ext b; simp [proj1, funext_iff]
        rw [h1, sum_doobW_fiber_w274 hm1_le_Bend x₀ pre, ite_eq_left hsurv]
      rw [Finset.sum_congr rfl heq_f]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ PreSet)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => doobW_nonneg_w274 _ _)) ?_
      rw [Finset.sum_fiberwise, ← doobH_eq_sum_w274]
    calc ∑ pre ∈ PreSet, _
        ≤ ∑ pre ∈ PreSet, (16 * ((1 - 1 / 8000 : ℝ) ^ ((L_r - 4) / 9) + (1 / 2 : ℝ) ^ L_r)) *
            (bitProb pre * doobH (B_end - m₁) (prefHeight x₀ pre m₁)) := Finset.sum_le_sum hterm
      _ = (16 * ((1 - 1 / 8000 : ℝ) ^ ((L_r - 4) / 9) + (1 / 2 : ℝ) ^ L_r)) *
            ∑ pre ∈ PreSet, bitProb pre * doobH (B_end - m₁) (prefHeight x₀ pre m₁) := (Finset.mul_sum ..).symm
      _ ≤ (16 * ((1 - 1 / 8000 : ℝ) ^ ((L_r - 4) / 9) + (1 / 2 : ℝ) ^ L_r)) * doobH B_end x₀ :=
            mul_le_mul_of_nonneg_left htot_pre (by positivity)
  have hcontr : (3 * ε * η / 8) * doobH B_end x₀ ≤
      (16 * ((1 - 1 / 8000 : ℝ) ^ ((L_r - 4) / 9) + (1 / 2 : ℝ) ^ L_r)) * doobH B_end x₀ :=
    le_trans hmarkov_win hS_high_sum
  have hcancel := le_of_mul_le_mul_right hcontr hdoob_pos
  linarith [mul_pos hε hη, hLr_small, hcancel]

/-! ### Part 1C: Unified Stopping-Time Deviation Machine on `isActiveWin9` (Wave 273B Lemma 2.1) -/

/-- Phase `t : ℝ` is `δ`-bad if its distance to every integer is at least `δ`. -/
def isBadPhase (t δ : ℝ) : Prop :=
  ∀ n : ℤ, δ ≤ |t - (n : ℝ)|

/-- Exact cosine phase `c_odd * 3^(countLe b y) * z.val / 2^(y + 3 + R_pow - v)` at level `y`. -/
noncomputable def phaseAt {E B_end : ℕ} (R_pow v : ℕ) (c_odd : ℤ)
    (b : Fin B_end → Bool) (z : ZMod (2 ^ E)) (y : ℕ) : ℝ :=
  ((c_odd * (3 : ℤ) ^ countLe b y : ℤ) : ℝ) * (z.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ)

private lemma abs_cos_pi_le_of_isBadPhase_w274 {t δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hbad : isBadPhase t δ) :
    |Real.cos (Real.pi * t)| ≤ 1 - 2 * δ ^ 2 := by
  set n : ℤ := round t
  set d : ℝ := t - (n : ℝ)
  have hd_le : |d| ≤ 1 / 2 := abs_sub_round t
  have hd_ge : δ ≤ |d| := hbad n
  have hrew : Real.pi * t = Real.pi * d + (n : ℝ) * Real.pi := by dsimp only [d]; ring
  rw [hrew, abs_cos_add_int_pi_w274]
  have hcos_abs : |Real.cos (Real.pi * d)| = Real.cos (Real.pi * |d|) := by
    have heq : Real.cos (Real.pi * d) = Real.cos (Real.pi * |d|) := by
      rcases le_total 0 d with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, mul_neg, Real.cos_neg]
    rw [heq, abs_of_nonneg]
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, abs_nonneg d],
      by nlinarith [Real.pi_pos, hd_le]⟩
  rw [hcos_abs]
  have hmono : Real.cos (Real.pi * |d|) ≤ Real.cos (Real.pi * δ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, hd_le])
      (mul_le_mul_of_nonneg_left hd_ge Real.pi_pos.le)
  have hhalf : Real.cos (Real.pi * δ) = 1 - 2 * (Real.sin (Real.pi * δ / 2)) ^ 2 := by
    have h1 := Real.cos_two_mul' (Real.pi * δ / 2)
    have h2 := Real.sin_sq_add_cos_sq (Real.pi * δ / 2)
    rw [show 2 * (Real.pi * δ / 2) = Real.pi * δ by ring] at h1
    linarith
  have hsin_ge : δ ≤ Real.sin (Real.pi * δ / 2) := by
    have h1 := Real.mul_le_sin (show 0 ≤ Real.pi * δ / 2 by positivity)
      (by nlinarith [Real.pi_pos, hδ4])
    have hsimp : 2 / Real.pi * (Real.pi * δ / 2) = δ := by
      field_simp [Real.pi_pos.ne']
    rwa [hsimp] at h1
  have hsq : δ ^ 2 ≤ (Real.sin (Real.pi * δ / 2)) ^ 2 :=
    pow_le_pow_left₀ hδ0.le hsin_ge 2
  linarith

private lemma bad_win9_count_lt_of_cos_prod_gt_w274 {E B_end : ℕ}
    (A₀ B_eff R_pow v M₀ : ℕ) (c_odd : ℤ) (b : Fin B_end → Bool) (z : ZMod (2 ^ E))
    (ε δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hM0 : (1 - 2 * δ ^ 2) ^ M₀ ≤ ε / 2)
    (hprod : ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z) :
    ((Finset.Icc A₀ B_eff).filter (fun y =>
        isActiveWin9 b y ∧ isBadPhase (phaseAt R_pow v c_odd b z y) δ)).card < M₀ := by
  by_contra hge
  push Not at hge
  set S_bad := (Finset.Icc A₀ B_eff).filter (fun y =>
    isActiveWin9 b y ∧ isBadPhase (phaseAt R_pow v c_odd b z y) δ)
  set S_act := (Finset.Icc A₀ B_eff).filter (fun y => isActiveWin9 b y)
  have hsub : S_bad ⊆ S_act := fun y hy => by
    have ⟨hI, ha, _⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hI, ha⟩
  have hle1 : win9CosProd E B_end A₀ B_eff R_pow v c_odd b z ≤
      ∏ y ∈ S_bad, |Real.cos (Real.pi * phaseAt R_pow v c_odd b z y)| := by
    unfold win9CosProd
    have hrew : ∀ y, Real.pi * ((c_odd * (3 : ℤ) ^ countLe b y : ℤ) : ℝ) * (z.val : ℝ) /
        (2 ^ (y + 3 + R_pow - v) : ℝ) = Real.pi * phaseAt R_pow v c_odd b z y := fun y => by
      unfold phaseAt; ring
    simp_rw [hrew]
    change ∏ y ∈ S_act, |Real.cos (Real.pi * phaseAt R_pow v c_odd b z y)| ≤ _
    rw [← Finset.prod_sdiff hsub]
    refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) ?_
    simpa using prod_le_prod_real_w274 _ _ (fun _ => 1) (fun _ _ => abs_nonneg _)
      (fun _ _ => Real.abs_cos_le_one _)
  have hle2 : ∏ y ∈ S_bad, |Real.cos (Real.pi * phaseAt R_pow v c_odd b z y)| ≤
      (1 - 2 * δ ^ 2) ^ S_bad.card := by
    calc _ ≤ ∏ _y ∈ S_bad, (1 - 2 * δ ^ 2) :=
          prod_le_prod_real_w274 _ _ _ (fun _ _ => abs_nonneg _) fun y hy =>
            abs_cos_pi_le_of_isBadPhase_w274 hδ0 hδ4 (Finset.mem_filter.mp hy).2.2
      _ = (1 - 2 * δ ^ 2) ^ S_bad.card := Finset.prod_const _
  have hle3 : (1 - 2 * δ ^ 2) ^ S_bad.card ≤ (1 - 2 * δ ^ 2) ^ M₀ :=
    pow_le_pow_of_le_one (by nlinarith) (by nlinarith) hge
  linarith

/-- Iterated stopping-time sequence `iterStop stepFn b t_start j` (`σ_0 = stepFn b t_start`,
`σ_{j+1} = stepFn b (σ_j + 9)`). -/
private def iterStop {B_end : ℕ} (stepFn : (Fin B_end → Bool) → ℕ → ℕ)
    (b : Fin B_end → Bool) (t_start : ℕ) : ℕ → ℕ
  | 0 => stepFn b t_start
  | j + 1 => stepFn b (iterStop stepFn b t_start j + 9)

private lemma iterStop_succ_eq_shift_w274 {B_end : ℕ} (stepFn : (Fin B_end → Bool) → ℕ → ℕ)
    (b : Fin B_end → Bool) (t_start j : ℕ) :
    iterStop stepFn b t_start (j + 1) = iterStop stepFn b (stepFn b t_start + 9) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [iterStop]; rw [← ih]; rfl

private lemma isActiveWin9_congr_lt_w274 {B_end : ℕ} {b₁ b₂ : Fin B_end → Bool} {y : ℕ}
    (h : ∀ i : Fin B_end, i.val < y + 4 → b₁ i = b₂ i) :
    isActiveWin9 b₁ y ↔ isActiveWin9 b₂ y := by
  unfold isActiveWin9
  constructor <;> rintro ⟨h1, h2, c0, c1, c2, c3, c4, c5, c6, c7⟩ <;>
    refine ⟨h1, h2, ?_⟩
  · rw [← h ⟨y - 5, by omega⟩ (by dsimp only; omega), ← h ⟨y - 4, by omega⟩ (by dsimp only; omega),
      ← h ⟨y - 3, by omega⟩ (by dsimp only; omega), ← h ⟨y - 2, by omega⟩ (by dsimp only; omega),
      ← h ⟨y - 1, by omega⟩ (by dsimp only; omega), ← h ⟨y, by omega⟩ (by dsimp only; omega),
      ← h ⟨y + 1, by omega⟩ (by dsimp only; omega), ← h ⟨y + 2, by omega⟩ (by dsimp only; omega),
      ← h ⟨y + 3, by omega⟩ (by dsimp only; omega)]
    exact ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  · rw [h ⟨y - 5, by omega⟩ (by dsimp only; omega), h ⟨y - 4, by omega⟩ (by dsimp only; omega),
      h ⟨y - 3, by omega⟩ (by dsimp only; omega), h ⟨y - 2, by omega⟩ (by dsimp only; omega),
      h ⟨y - 1, by omega⟩ (by dsimp only; omega), h ⟨y, by omega⟩ (by dsimp only; omega),
      h ⟨y + 1, by omega⟩ (by dsimp only; omega), h ⟨y + 2, by omega⟩ (by dsimp only; omega),
      h ⟨y + 3, by omega⟩ (by dsimp only; omega)]
    exact ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩

private lemma countLt_congr_le_w274 {B_end : ℕ} {b₁ b₂ : Fin B_end → Bool} {s u : ℕ}
    (hu : u ≤ s) (h : ∀ i : Fin B_end, i.val < s → b₁ i = b₂ i) :
    countLt b₁ u = countLt b₂ u := by
  unfold countLt; refine congrArg Finset.card ?_
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hi => by rw [h i (by omega)]

private lemma countLe_congr_lt_w274 {B_end : ℕ} {b₁ b₂ : Fin B_end → Bool} {s y : ℕ}
    (hy : y < s) (h : ∀ i : Fin B_end, i.val < s → b₁ i = b₂ i) :
    countLe b₁ y = countLe b₂ y := by
  unfold countLe; refine congrArg Finset.card ?_
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hi => by rw [h i (by omega)]

/-- Generic adapted stopping-time tower escape bound on `isActiveWin9`:
any `k`-step adapted stopping sequence `stepFn` with `t ≤ stepFn b t ≤ max s_cap t` has
zero-fire escape Doob weight `≤ (1 - rho9)^k` times the prefix fiber weight. -/
private lemma adapted_win9_escape_bound_w274 {B_end : ℕ} (x₀ : ℝ) (s_cap : ℕ)
    (stepFn : (Fin B_end → Bool) → ℕ → ℕ)
    (hge : ∀ b t, t ≤ stepFn b t)
    (hle : ∀ b t, stepFn b t ≤ max s_cap t)
    (hadapted : ∀ b₁ b₂ t s, stepFn b₁ t = s →
      (∀ i : Fin B_end, i.val < s → b₁ i = b₂ i) → stepFn b₂ t = s) :
    ∀ (k t_start : ℕ) (_htB : max s_cap t_start + 9 * k ≤ B_end)
      (b_pre : Fin t_start → Bool),
      ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
          (∀ i : Fin t_start, b ⟨i.val, by omega⟩ = b_pre i) ∧
          ∀ j < k, ¬ isActiveWin9 b (iterStop stepFn b t_start j + 5)),
        doobW x₀ b ≤
      (1 - rho9) ^ k * ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
          ∀ i : Fin t_start, b ⟨i.val, by omega⟩ = b_pre i),
        doobW x₀ b := by
  have ⟨hrho_lo, hrho_hi⟩ := rho9_bounds_w274
  have h1m_nn : 0 ≤ 1 - rho9 := by linarith
  intro k
  induction k with
  | zero =>
    intro t_start _htB b_pre
    simp only [pow_zero, one_mul, Nat.not_lt_zero, false_implies, implies_true, and_true, le_rfl]
  | succ k ih =>
    intro t_start htB b_pre
    set Fib := Finset.univ.filter (fun b : Fin B_end → Bool =>
      ∀ i : Fin t_start, b ⟨i.val, by omega⟩ = b_pre i)
    set Esc := Finset.univ.filter (fun b : Fin B_end → Bool =>
      (∀ i : Fin t_start, b ⟨i.val, by omega⟩ = b_pre i) ∧
      ∀ j < k + 1, ¬ isActiveWin9 b (iterStop stepFn b t_start j + 5))
    -- Partition both `Esc` and `Fib` by `s = stepFn b t_start ∈ Finset.Icc t_start (max s_cap t_start)`.
    have hpart_esc := (Finset.sum_fiberwise_of_maps_to (s := Esc)
      (t := Finset.Icc t_start (max s_cap t_start)) (g := fun b => stepFn b t_start)
      (fun b _ => Finset.mem_Icc.mpr ⟨hge b t_start, hle b t_start⟩) (doobW x₀)).symm
    have hpart_fib := (Finset.sum_fiberwise_of_maps_to (s := Fib)
      (t := Finset.Icc t_start (max s_cap t_start)) (g := fun b => stepFn b t_start)
      (fun b _ => Finset.mem_Icc.mpr ⟨hge b t_start, hle b t_start⟩) (doobW x₀)).symm
    rw [hpart_esc, hpart_fib, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    have ⟨hts, hsmax⟩ := Finset.mem_Icc.mp hs
    have hs9_le : s + 9 ≤ B_end := by omega
    -- Partition the `s`-slice by `pre_s : Fin s → Bool`.
    let projS : (Fin B_end → Bool) → (Fin s → Bool) := fun b i => b ⟨i.val, by omega⟩
    rw [← Finset.sum_fiberwise (s := Esc.filter (fun b => stepFn b t_start = s)) (g := projS),
      ← Finset.sum_fiberwise (s := Fib.filter (fun b => stepFn b t_start = s)) (g := projS),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun pre_s _ => ?_
    by_cases hne : (Fib.filter (fun b => stepFn b t_start = s)).filter (fun b => projS b = pre_s) |>.Nonempty
    · rcases hne with ⟨b₀, hb₀⟩
      have hb₀_f := (Finset.mem_filter.mp hb₀).1
      have hproj₀ : projS b₀ = pre_s := (Finset.mem_filter.mp hb₀).2
      have hstep₀ : stepFn b₀ t_start = s := (Finset.mem_filter.mp hb₀_f).2
      have hpre₀ : ∀ i : Fin t_start, b₀ ⟨i.val, by omega⟩ = b_pre i :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hb₀_f).1).2
      -- By adaptedness, EVERY `b` with `projS b = pre_s` lies in `Fib` and satisfies `stepFn b t_start = s`!
      have hfib_eq : (Fib.filter (fun b => stepFn b t_start = s)).filter (fun b => projS b = pre_s) =
          Finset.univ.filter (fun b : Fin B_end → Bool => ∀ i : Fin s, b ⟨i.val, by omega⟩ = pre_s i) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fib]
        constructor
        · rintro ⟨_, hp⟩ i; rw [← hp]
        · intro hpi
          have hagree : ∀ i : Fin B_end, i.val < s → b₀ i = b i := fun i hi => by
            have h1 : b₀ i = pre_s ⟨i.val, hi⟩ := by rw [← hproj₀]
            have h2 : b i = pre_s ⟨i.val, hi⟩ := hpi ⟨i.val, hi⟩
            rw [h1, h2]
          refine ⟨⟨fun i => ?_, hadapted b₀ b t_start s hstep₀ hagree⟩, funext hpi⟩
          rw [← hagree ⟨i.val, by omega⟩ (by dsimp only; omega)]; exact hpre₀ i
      -- Now partition the `pre_s` escape slice by `pre9 : Fin (s + 9) → Bool`!
      let proj9 : (Fin B_end → Bool) → (Fin (s + 9) → Bool) := fun b i => b ⟨i.val, by omega⟩
      let Good9 : Finset (Fin (s + 9) → Bool) := Finset.univ.filter (fun pre9 =>
        (∀ i : Fin s, pre9 ⟨i.val, by omega⟩ = pre_s i) ∧
        ∀ b : Fin B_end → Bool, proj9 b = pre9 → ¬ isActiveWin9 b (s + 5))
      have hsub_esc : (Esc.filter (fun b => stepFn b t_start = s)).filter (fun b => projS b = pre_s) ⊆
          Finset.univ.filter (fun b : Fin B_end → Bool =>
            (∀ i : Fin s, b ⟨i.val, by omega⟩ = pre_s i) ∧
            ¬ isActiveWin9 b (s + 5) ∧
            ∀ j < k, ¬ isActiveWin9 b (iterStop stepFn b (s + 9) j + 5)) := by
        intro b hb
        have ⟨h1, hps⟩ := Finset.mem_filter.mp hb
        have ⟨hbE, hst⟩ := Finset.mem_filter.mp h1
        have hno := (Finset.mem_filter.mp hbE).2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by rw [← hps], ?_, ?_⟩
        · have h0 := hno 0 (Nat.zero_lt_succ k)
          simpa [iterStop, hst] using h0
        · intro j hj
          have hj1 := hno (j + 1) (by omega)
          rwa [iterStop_succ_eq_shift_w274, hst] at hj1
      have hsum_le1 : ∑ b ∈ (Esc.filter (fun b => stepFn b t_start = s)).filter (fun b => projS b = pre_s),
            doobW x₀ b ≤
          ∑ pre9 ∈ Good9, ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
            (∀ i : Fin (s + 9), b ⟨i.val, by omega⟩ = pre9 i) ∧
            ∀ j < k, ¬ isActiveWin9 b (iterStop stepFn b (s + 9) j + 5)), doobW x₀ b := by
        set T_set := Finset.univ.filter (fun b : Fin B_end → Bool =>
          (∀ i : Fin s, b ⟨i.val, by omega⟩ = pre_s i) ∧
          ¬ isActiveWin9 b (s + 5) ∧
          ∀ j < k, ¬ isActiveWin9 b (iterStop stepFn b (s + 9) j + 5))
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_esc fun _ _ _ => doobW_nonneg_w274 _ _) ?_
        have hfib9 := (Finset.sum_fiberwise_of_maps_to (s := T_set) (t := Good9) (g := proj9)
          (fun b hb => by
            have ⟨h1, h2, _⟩ := (Finset.mem_filter.mp hb).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, fun b' hb' => ?_⟩
            have hcongr : ∀ i : Fin B_end, i.val < s + 5 + 4 → b' i = b i := fun i hi => by
              have := congrFun hb' ⟨i.val, by omega⟩
              simpa [proj9] using this
            rwa [isActiveWin9_congr_lt_w274 hcongr])
          (doobW x₀)).symm
        rw [hfib9]
        refine Finset.sum_le_sum fun pre9 _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ => doobW_nonneg_w274 _ _
        intro b hb
        have ⟨hbT, hp9⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => congrFun hp9 i, (Finset.mem_filter.mp hbT).2.2.2⟩
      have hih_sum : ∑ pre9 ∈ Good9, ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
            (∀ i : Fin (s + 9), b ⟨i.val, by omega⟩ = pre9 i) ∧
            ∀ j < k, ¬ isActiveWin9 b (iterStop stepFn b (s + 9) j + 5)), doobW x₀ b ≤
          (1 - rho9) ^ k * ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
            (∀ i : Fin s, b ⟨i.val, by omega⟩ = pre_s i) ∧ ¬ isActiveWin9 b (s + 5)), doobW x₀ b := by
        have hmax_s9 : max s_cap (s + 9) + 9 * k ≤ B_end := by omega
        calc _ ≤ ∑ pre9 ∈ Good9, (1 - rho9) ^ k * ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
                ∀ i : Fin (s + 9), b ⟨i.val, by omega⟩ = pre9 i), doobW x₀ b :=
              Finset.sum_le_sum fun pre9 _ => ih (s + 9) hmax_s9 pre9
          _ = (1 - rho9) ^ k * ∑ pre9 ∈ Good9, ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
                ∀ i : Fin (s + 9), b ⟨i.val, by omega⟩ = pre9 i), doobW x₀ b := (Finset.mul_sum ..).symm
          _ = (1 - rho9) ^ k * ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
                (∀ i : Fin s, b ⟨i.val, by omega⟩ = pre_s i) ∧ ¬ isActiveWin9 b (s + 5)), doobW x₀ b := by
              congr 1
              set U_set := Finset.univ.filter (fun b : Fin B_end → Bool =>
                (∀ i : Fin s, b ⟨i.val, by omega⟩ = pre_s i) ∧ ¬ isActiveWin9 b (s + 5))
              rw [← Finset.sum_fiberwise_of_maps_to (s := U_set) (t := Good9) (g := proj9)
                (fun b hb => by
                  have ⟨h1, h2⟩ := (Finset.mem_filter.mp hb).2
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, fun b' hb' => ?_⟩
                  have hcongr : ∀ i : Fin B_end, i.val < s + 5 + 4 → b' i = b i := fun i hi => by
                    have := congrFun hb' ⟨i.val, by omega⟩
                    simpa [proj9] using this
                  rwa [isActiveWin9_congr_lt_w274 hcongr])]
              refine Finset.sum_congr rfl fun pre9 hpre9 => Finset.sum_congr ?_ fun _ _ => rfl
              ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, U_set]
              have ⟨hp_s, hp_na⟩ := (Finset.mem_filter.mp hpre9).2
              constructor
              · intro h; exact ⟨⟨fun i => by rw [h ⟨i.val, by omega⟩, hp_s i], hp_na b (funext h)⟩, funext h⟩
              · rintro ⟨_, h⟩ i; exact congrFun h i
      -- Apply `single_window_doob_lower_w274` at `y = s + 5`!
      have hwin_s : ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
            (∀ i : Fin s, b ⟨i.val, by omega⟩ = pre_s i) ∧ ¬ isActiveWin9 b (s + 5)), doobW x₀ b ≤
          (1 - rho9) * ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
            ∀ i : Fin s, b ⟨i.val, by omega⟩ = pre_s i), doobW x₀ b := by
        have hlow := single_window_doob_lower_w274 (B := B_end) x₀ (s + 5) (by omega) (by omega)
          (fun i : Fin ((s + 5) - 5) => pre_s ⟨i.val, by have := i.isLt; omega⟩)
        have hsplit_s := (Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun b : Fin B_end → Bool => ∀ i : Fin s, b ⟨i.val, by omega⟩ = pre_s i))
          (fun b => isActiveWin9 b (s + 5)) (doobW x₀)).symm
        have heq1 : Finset.univ.filter (fun b : Fin B_end → Bool =>
              ∀ i : Fin ((s + 5) - 5), b ⟨i.val, by omega⟩ = pre_s ⟨i.val, by omega⟩) =
            Finset.univ.filter (fun b : Fin B_end → Bool => ∀ i : Fin s, b ⟨i.val, by omega⟩ = pre_s i) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h i => h ⟨i.val, by have := i.isLt; omega⟩, fun h i => h ⟨i.val, by have := i.isLt; omega⟩⟩
        have heq2 : Finset.univ.filter (fun b : Fin B_end → Bool =>
              (∀ i : Fin ((s + 5) - 5), b ⟨i.val, by omega⟩ = pre_s ⟨i.val, by omega⟩) ∧ isActiveWin9 b (s + 5)) =
            (Finset.univ.filter (fun b : Fin B_end → Bool => ∀ i : Fin s, b ⟨i.val, by omega⟩ = pre_s i)).filter
              (fun b => isActiveWin9 b (s + 5)) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact and_congr_left' ⟨fun h i => h ⟨i.val, by have := i.isLt; omega⟩, fun h i => h ⟨i.val, by have := i.isLt; omega⟩⟩
        have heq3 : (Finset.univ.filter (fun b : Fin B_end → Bool => ∀ i : Fin s, b ⟨i.val, by omega⟩ = pre_s i)).filter
              (fun b => ¬ isActiveWin9 b (s + 5)) =
            Finset.univ.filter (fun b : Fin B_end → Bool =>
              (∀ i : Fin s, b ⟨i.val, by omega⟩ = pre_s i) ∧ ¬ isActiveWin9 b (s + 5)) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [heq1, heq2] at hlow; rw [heq3] at hsplit_s
        linarith
      rw [hfib_eq, pow_succ]
      calc _ ≤ (1 - rho9) ^ k * ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
              (∀ i : Fin s, b ⟨i.val, by omega⟩ = pre_s i) ∧ ¬ isActiveWin9 b (s + 5)), doobW x₀ b :=
            le_trans hsum_le1 hih_sum
        _ ≤ (1 - rho9) ^ k * ((1 - rho9) * ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
              ∀ i : Fin s, b ⟨i.val, by omega⟩ = pre_s i), doobW x₀ b) :=
            mul_le_mul_of_nonneg_left hwin_s (pow_nonneg h1m_nn k)
        _ = _ := by ring
    · have hem_fib : (Fib.filter (fun b => stepFn b t_start = s)).filter (fun b => projS b = pre_s) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hne
      have hem_esc : (Esc.filter (fun b => stepFn b t_start = s)).filter (fun b => projS b = pre_s) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro b hb
        have hmem : b ∈ (Fib.filter (fun b => stepFn b t_start = s)).filter (fun b => projS b = pre_s) := by
          have ⟨h1, hps⟩ := Finset.mem_filter.mp hb
          have ⟨hbE, hst⟩ := Finset.mem_filter.mp h1
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hbE).2.1⟩, hst⟩, hps⟩
        rw [hem_fib] at hmem; exact Finset.notMem_empty b hmem
      rw [hem_esc, hem_fib, Finset.sum_empty, mul_zero]

/-- Instance-polymorphic monotonicity for `doobW` sums over filtered boolean cubes:
curly-bracket `{hp}`/`{hq}` avoids ALL `DecidablePred` typeclass synthesis mismatches! -/
private lemma doobW_filter_mono_w274 {B_end : ℕ} (x₀ : ℝ)
    {p q : (Fin B_end → Bool) → Prop} {hp : DecidablePred p} {hq : DecidablePred q}
    (hpq : ∀ b : Fin B_end → Bool, p b → q b) :
    ∑ b ∈ @Finset.filter _ p hp Finset.univ, doobW x₀ b ≤
      ∑ b ∈ @Finset.filter _ q hq Finset.univ, doobW x₀ b := by
  let _ : DecidablePred p := hp
  let _ : DecidablePred q := hq
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) (fun _ _ _ => doobW_nonneg_w274 _ _)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq b (Finset.mem_filter.mp hb).2⟩

/-- Instance-polymorphic cardinality monotonicity for filtered finsets. -/
private lemma card_filter_le_of_imp_w274 {α : Type*} (s : Finset α)
    {p q : α → Prop} {hp : DecidablePred p} {hq : DecidablePred q}
    (hpq : ∀ x ∈ s, p x → q x) :
    (@Finset.filter _ p hp s).card ≤ (@Finset.filter _ q hq s).card := by
  let _ : DecidablePred p := hp
  let _ : DecidablePred q := hq
  refine Finset.card_le_card fun x hx => ?_
  have hx' := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx'.1, hpq x hx'.1 hx'.2⟩

/-- **Pillar 1, Theorem 2 (`theorem_unified_stopping_time_zero_escape`).**
Unified Stopping-Time Deviation Machine on `isActiveWin9` (Wave 273B Lemma 2.1):
Given a prefix `b_pre : Fin (τ + 4) → Bool` realizing the 3-bit win9 suffix
(`b_pre[τ+1] ≠ b_pre[τ+2]`, `b_pre[τ+3] = true`), with rational remainder `r₀` satisfying
`|r₀| / 2^(τ + 3 + R_pow - v) < δ = 2^(-16m - 20)` and nonzero deviation
`M_diff = 3^k₀ * c_odd * z.val - r₀` of 2-adic valuation `V_* = Y_* + 3 + R_pow - v` (`Y_* ≥ τ`),
the Doob weight of extensions having NO `δ`-bad active `win9` in `(τ, Y_* + 9m]` is at most
`(1 - rho9)^m` times the prefix fiber weight. -/
theorem theorem_unified_stopping_time_zero_escape
    (E R_pow v m τ Ystar : ℕ) (x₀ : ℝ) (c_odd r₀ : ℤ) (z : ZMod (2 ^ E))
    (hm : 1 ≤ m) (hτ_v : v + 5 ≤ τ) (hτ_Y : τ ≤ Ystar)
    (hY_end : Ystar + 9 * m + 4 ≤ (E + v - 3 - R_pow) + 4)
    (b_pre : Fin (τ + 4) → Bool)
    (hsuf1 : b_pre ⟨τ + 1, by omega⟩ ≠ b_pre ⟨τ + 2, by omega⟩)
    (hsuf2 : b_pre ⟨τ + 3, by omega⟩ = true)
    (hr0_small : |(r₀ : ℝ)| / (2 ^ (τ + 3 + R_pow - v) : ℝ) < (1 / 2 : ℝ) ^ (16 * m + 20))
    (hM_ne : (3 : ℤ) ^ ((Finset.univ.filter (fun i : Fin (τ + 4) => i.val ≤ τ ∧ b_pre i = true)).card) *
        c_odd * (z.val : ℤ) - r₀ ≠ 0)
    (hV_eq : ((3 : ℤ) ^ ((Finset.univ.filter (fun i : Fin (τ + 4) => i.val ≤ τ ∧ b_pre i = true)).card) *
        c_odd * (z.val : ℤ) - r₀).natAbs.factorization 2 = Ystar + 3 + R_pow - v) :
    let B_end := (E + v - 3 - R_pow) + 4
    let δ : ℝ := (1 / 2 : ℝ) ^ (16 * m + 20)
    ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
        (∀ i : Fin (τ + 4), b ⟨i.val, by omega⟩ = b_pre i) ∧
        ∀ y ∈ Finset.Ioc τ (Ystar + 9 * m),
          isActiveWin9 b y → ¬ isBadPhase (phaseAt R_pow v c_odd b z y) δ),
      doobW x₀ b ≤
    (1 - rho9) ^ m * ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
        ∀ i : Fin (τ + 4), b ⟨i.val, by omega⟩ = b_pre i),
      doobW x₀ b := by
  dsimp only
  let B_end := (E + v - 3 - R_pow) + 4
  set δ : ℝ := (1 / 2 : ℝ) ^ (16 * m + 20)
  have hδ_pos : 0 < δ := by positivity
  set k₀ : ℕ := (Finset.univ.filter (fun i : Fin (τ + 4) => i.val ≤ τ ∧ b_pre i = true)).card
  set Vstar : ℕ := Ystar + 3 + R_pow - v
  set M_diff : ℤ := (3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀
  set s_star : ℕ := Ystar + 1
  -- Pure rational margin `(9/4) * δ * (3/2)^(9*m) < (1/4) * (1/2)^(9*m)` (zero logs!).
  have hmargin : (9 / 4 : ℝ) * δ * (3 / 2 : ℝ) ^ (9 * m) < (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (9 * m) := by
    have h32_9 : (3 / 2 : ℝ) ^ 9 ≤ (2 : ℝ) ^ 6 := by norm_num
    have hpow : (3 / 2 : ℝ) ^ (9 * m) ≤ (2 : ℝ) ^ (6 * m) := by
      rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) h32_9 m
    have h1 : (9 / 4 : ℝ) * δ * (3 / 2 : ℝ) ^ (9 * m) ≤ (9 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (16 * m + 20)) * (2 : ℝ) ^ (6 * m) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have h2 : (9 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (16 * m + 20)) * (2 : ℝ) ^ (6 * m) =
        (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m + 20) * (1 / 2 : ℝ) ^ (9 * m) := by
      have hexp : 16 * m + 20 = 6 * m + (m + 20) + 9 * m := by omega
      rw [hexp, pow_add, pow_add]
      have hcan : (1 / 2 : ℝ) ^ (6 * m) * (2 : ℝ) ^ (6 * m) = 1 := by
        rw [← mul_pow]; norm_num
      calc (9 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (6 * m) * (1 / 2 : ℝ) ^ (m + 20) * (1 / 2 : ℝ) ^ (9 * m)) * (2 : ℝ) ^ (6 * m)
          = (9 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (6 * m) * (2 : ℝ) ^ (6 * m)) * (1 / 2 : ℝ) ^ (m + 20) * (1 / 2 : ℝ) ^ (9 * m) := by ring
        _ = _ := by rw [hcan, mul_one]
    have h3 : (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m + 20) < 1 / 4 := by
      have : (1 / 2 : ℝ) ^ (m + 20) ≤ (1 / 2 : ℝ) ^ 20 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      norm_num at this ⊢; linarith
    nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (9 * m) by positivity]
  have hδ_lt_quarter : δ < (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (9 * m) := by
    have h1 : (1 / 2 : ℝ) ^ (16 * m + 20) = (1 / 2 : ℝ) ^ (7 * m + 20) * (1 / 2 : ℝ) ^ (9 * m) := by
      rw [← pow_add]; congr 1; omega
    have h2 : (1 / 2 : ℝ) ^ (7 * m + 20) < 1 / 4 := by
      have : (1 / 2 : ℝ) ^ (7 * m + 20) ≤ (1 / 2 : ℝ) ^ 20 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      norm_num at this ⊢; linarith
    dsimp only [δ]; rw [h1]; nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (9 * m) by positivity]
  -- Define `xVal b s := 3^(countLt b s - k₀) * |r₀| / 2^(s + 2 + R_pow - v)` and adapted `stepFn`.
  let xFn : ℕ → ℕ → ℝ := fun s cnt =>
    (3 : ℝ) ^ (cnt - k₀) * |(r₀ : ℝ)| / (2 ^ (s + 2 + R_pow - v) : ℝ)
  let xVal : (Fin B_end → Bool) → ℕ → ℝ := fun b s => xFn s (countLt b s)
  let stepFn : (Fin B_end → Bool) → ℕ → ℕ := fun b t =>
    if t < s_star then
      let S := (Finset.Icc t s_star).filter (fun s => 32 * δ ≤ xVal b s)
      if hne : S.Nonempty then S.min' hne else s_star
    else t
  have hstep_ge : ∀ b t, t ≤ stepFn b t := by
    intro b t; dsimp only [stepFn]; split_ifs with h1 h2
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h2)).1).1
    · omega
    · exact le_rfl
  have hstep_le : ∀ b t, stepFn b t ≤ max s_star t := by
    intro b t; dsimp only [stepFn]; split_ifs with h1 h2
    · exact le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h2)).1).2 (le_max_left _ _)
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hstep_adapted : ∀ b₁ b₂ t s, stepFn b₁ t = s →
      (∀ i : Fin B_end, i.val < s → b₁ i = b₂ i) → stepFn b₂ t = s := by
    intro b₁ b₂ t s hs hagree
    have hx_eq : ∀ u ≤ s, xVal b₁ u = xVal b₂ u := fun u hu => by
      dsimp only [xVal]; rw [countLt_congr_le_w274 hu hagree]
    dsimp only [stepFn] at hs ⊢
    by_cases ht : t < s_star
    · rw [ite_eq_left ht] at hs ⊢
      set S₁ := (Finset.Icc t s_star).filter (fun u => 32 * δ ≤ xVal b₁ u)
      set S₂ := (Finset.Icc t s_star).filter (fun u => 32 * δ ≤ xVal b₂ u)
      by_cases hne1 : S₁.Nonempty
      · rw [dite_eq_left hne1] at hs
        have hs_mem1 : s ∈ S₁ := by rw [← hs]; exact Finset.min'_mem S₁ hne1
        have hs_mem2 : s ∈ S₂ := by
          have ⟨hI, hx⟩ := Finset.mem_filter.mp hs_mem1
          exact Finset.mem_filter.mpr ⟨hI, by rwa [← hx_eq s le_rfl]⟩
        have hne2 : S₂.Nonempty := ⟨s, hs_mem2⟩
        rw [dite_eq_left hne2]
        refine le_antisymm (Finset.min'_le S₂ s hs_mem2) ?_
        set m2 := S₂.min' hne2
        have hm2_le : m2 ≤ s := Finset.min'_le S₂ s hs_mem2
        have hm2_mem2 : m2 ∈ S₂ := Finset.min'_mem S₂ hne2
        have hm2_mem1 : m2 ∈ S₁ := by
          have ⟨hI, hx⟩ := Finset.mem_filter.mp hm2_mem2
          exact Finset.mem_filter.mpr ⟨hI, by rwa [hx_eq m2 hm2_le]⟩
        have h1le := Finset.min'_le S₁ m2 hm2_mem1
        omega
      · rw [dite_eq_right hne1] at hs
        have hno_lt : ∀ u ∈ S₂, s ≤ u := by
          intro u hu; by_contra hlt; push Not at hlt
          have ⟨hI, hx⟩ := Finset.mem_filter.mp hu
          have hu1 : u ∈ S₁ := Finset.mem_filter.mpr ⟨hI, by rwa [hx_eq u (le_of_lt hlt)]⟩
          exact hne1 ⟨u, hu1⟩
        by_cases hne2 : S₂.Nonempty
        · rw [dite_eq_left hne2]
          have h1 := hno_lt (S₂.min' hne2) (Finset.min'_mem S₂ hne2)
          have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem S₂ hne2)).1).2
          omega
        · rw [dite_eq_right hne2]; exact hs
    · rw [ite_eq_right ht] at hs ⊢; exact hs
  -- Factor `M_diff = 2^Vstar * u_odd` with `Odd u_odd`.
  have h2V_dvd : (2 : ℤ) ^ Vstar ∣ M_diff := by
    rw [← hV_eq]; exact Int.natCast_dvd.mpr (Nat.ordProj_dvd M_diff.natAbs 2)
  set u_odd : ℤ := M_diff / (2 : ℤ) ^ Vstar
  have hM_eq : M_diff = u_odd * (2 : ℤ) ^ Vstar := (Int.ediv_mul_cancel h2V_dvd).symm
  have hu_odd : Odd u_odd := by
    rw [Int.odd_iff]; by_contra hne1
    have hev : (2 : ℤ) ∣ u_odd := Int.dvd_of_emod_eq_zero (by omega)
    have h2V1 : (2 : ℤ) ^ (Vstar + 1) ∣ M_diff := by
      rw [hM_eq, pow_succ']; rcases hev with ⟨q, hq⟩; exact ⟨q, by rw [hq]; ring⟩
    have hnat_dvd : 2 ^ (Vstar + 1) ∣ M_diff.natAbs := Int.natCast_dvd.mp (by simpa using h2V1)
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Int.natAbs_ne_zero.mpr hM_ne)).mp hnat_dvd
    omega
  -- Key deterministic claim: for every `b` extending `b_pre`, if ANY `j < m` has `isActiveWin9 b (σ_j + 5)`,
  -- then `y_j = σ_j + 5 ∈ Ioc τ (Ystar + 9*m)` AND `isBadPhase (phaseAt ... b z y_j) δ`!
  have hdet : ∀ b : Fin B_end → Bool,
      (∀ i : Fin (τ + 4), b ⟨i.val, by omega⟩ = b_pre i) →
      ∀ j < m,
        let σ := iterStop stepFn b (τ + 4) j
        σ + 5 ∈ Finset.Ioc τ (Ystar + 9 * m) ∧
        (isActiveWin9 b (σ + 5) → isBadPhase (phaseAt R_pow v c_odd b z (σ + 5)) δ) := by
    intro b hb_pre
    have hcnt_tau1 : countLt b (τ + 1) = k₀ := by
      unfold countLt; dsimp only [k₀]
      refine Finset.card_bij (fun i hi => ⟨i.val, by have := (Finset.mem_filter.mp hi).2.1; omega⟩) ?_ ?_ ?_
      · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
        rw [← hb_pre ⟨i.val, by omega⟩]; exact h2
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        have hjlt := j.isLt
        refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩, Fin.ext rfl⟩
        rw [hb_pre j]; exact h2
    have hcnt_step : ∀ (s : ℕ) (hs : s < B_end),
        countLt b (s + 1) = countLt b s + (if b ⟨s, hs⟩ = true then 1 else 0) := by
      intro s hs; unfold countLt
      have hsplit : Finset.univ.filter (fun i : Fin B_end => i.val < s + 1 ∧ b i = true) =
          (Finset.univ.filter (fun i : Fin B_end => i.val < s ∧ b i = true)) ∪
          (if b ⟨s, hs⟩ = true then {⟨s, hs⟩} else ∅) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hbi : b ⟨s, hs⟩ = true
        · rw [ite_eq_left hbi, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩; by_cases his : i.val < s
            · exact Or.inl ⟨his, h2⟩
            · exact Or.inr (Fin.ext (by dsimp only; omega))
          · rintro (⟨h1, h2⟩ | rfl)
            · exact ⟨by omega, h2⟩
            · exact ⟨by dsimp only; omega, hbi⟩
        · simp only [ite_eq_right hbi, Finset.notMem_empty, or_false]
          constructor
          · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩
            by_contra hge; have his : i = ⟨s, hs⟩ := Fin.ext (by dsimp only; omega)
            rw [his] at h2; exact hbi h2
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      rw [hsplit, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · rw [Finset.disjoint_left]; intro i h1 h2
        split_ifs at h2 with hbi
        · rw [Finset.mem_singleton] at h2; subst h2
          have := (Finset.mem_filter.mp h1).2.1; dsimp only at this; omega
        · exact Finset.notMem_empty i h2
    have hcnt_mono : ∀ s₁ s₂ : ℕ, s₁ ≤ s₂ → countLt b s₁ ≤ countLt b s₂ := fun s₁ s₂ h12 =>
      Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2.1; omega,
          (Finset.mem_filter.mp hi).2.2⟩
    have hx_step : ∀ (s : ℕ), τ + 1 ≤ s → (hsB : s < B_end) →
        xVal b (s + 1) = (if b ⟨s, hsB⟩ = true then 3 / 2 else 1 / 2) * xVal b s := by
      intro s hs1 hsB
      have hk_le : k₀ ≤ countLt b s := by rw [← hcnt_tau1]; exact hcnt_mono (τ + 1) s hs1
      dsimp only [xVal, xFn]
      rw [hcnt_step s hsB, show s + 1 + 2 + R_pow - v = (s + 2 + R_pow - v) + 1 by omega, pow_succ]
      by_cases hbi : b ⟨s, hsB⟩ = true
      · rw [ite_eq_left hbi, ite_eq_left hbi, show countLt b s + 1 - k₀ = (countLt b s - k₀) + 1 by omega, pow_succ]
        ring
      · rw [ite_eq_right hbi, ite_eq_right hbi, add_zero]; ring
    have hx_step_le : ∀ s : ℕ, τ + 1 ≤ s → s < B_end → xVal b (s + 1) ≤ (3 / 2 : ℝ) * xVal b s := by
      intro s hs1 hsB; rw [hx_step s hs1 hsB]
      have hnn : 0 ≤ xVal b s := by dsimp only [xVal, xFn]; positivity
      split_ifs <;> nlinarith
    have hx_multi_le : ∀ s d : ℕ, τ + 1 ≤ s → s + d ≤ B_end →
        xVal b (s + d) ≤ (3 / 2 : ℝ) ^ d * xVal b s := by
      intro s d hs1 hsd
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [show s + (d + 1) = (s + d) + 1 by omega, pow_succ']
        calc xVal b ((s + d) + 1) ≤ (3 / 2 : ℝ) * xVal b (s + d) := hx_step_le (s + d) (by omega) (by omega)
          _ ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ d * xVal b s) := mul_le_mul_of_nonneg_left (ihd (by omega)) (by norm_num)
          _ = _ := by ring
    have hx_t0 : xVal b (τ + 4) < 2 * δ := by
      have h1 := hx_step (τ + 1) le_rfl (by omega)
      have h2 := hx_step (τ + 2) (by omega) (by omega)
      have h3 := hx_step (τ + 3) (by omega) (by omega)
      have hb1 : b ⟨τ + 1, by omega⟩ = b_pre ⟨τ + 1, by omega⟩ := hb_pre ⟨τ + 1, by omega⟩
      have hb2 : b ⟨τ + 2, by omega⟩ = b_pre ⟨τ + 2, by omega⟩ := hb_pre ⟨τ + 2, by omega⟩
      have hb3 : b ⟨τ + 3, by omega⟩ = true := by rw [hb_pre ⟨τ + 3, by omega⟩]; exact hsuf2
      have hmul : (if b ⟨τ + 3, by omega⟩ = true then (3 / 2 : ℝ) else 1 / 2) *
          ((if b ⟨τ + 2, by omega⟩ = true then (3 / 2 : ℝ) else 1 / 2) *
          (if b ⟨τ + 1, by omega⟩ = true then (3 / 2 : ℝ) else 1 / 2)) = 9 / 8 := by
        rw [hb3, ite_eq_left rfl, hb1, hb2]
        cases h1' : b_pre ⟨τ + 1, by omega⟩ <;> cases h2' : b_pre ⟨τ + 2, by omega⟩ <;> simp_all <;> norm_num
      have hx1 : xVal b (τ + 1) < δ := by
        dsimp only [xVal, xFn]; rw [hcnt_tau1, Nat.sub_self, pow_zero, one_mul]
        have : τ + 1 + 2 + R_pow - v = τ + 3 + R_pow - v := by omega
        rw [this]; exact hr0_small
      have hx4 : xVal b (τ + 4) = (9 / 8 : ℝ) * xVal b (τ + 1) := by
        calc xVal b (τ + 4)
            = (if b ⟨τ + 3, by omega⟩ = true then 3 / 2 else 1 / 2) * xVal b (τ + 3) := h3
          _ = (if b ⟨τ + 3, by omega⟩ = true then 3 / 2 else 1 / 2) *
                ((if b ⟨τ + 2, by omega⟩ = true then 3 / 2 else 1 / 2) * xVal b (τ + 2)) := by
              congr 1
          _ = (if b ⟨τ + 3, by omega⟩ = true then 3 / 2 else 1 / 2) *
                ((if b ⟨τ + 2, by omega⟩ = true then 3 / 2 else 1 / 2) *
                ((if b ⟨τ + 1, by omega⟩ = true then 3 / 2 else 1 / 2) * xVal b (τ + 1))) := by
              congr 1; congr 1
          _ = (9 / 8 : ℝ) * xVal b (τ + 1) := by linear_combination xVal b (τ + 1) * hmul
      have hx1_nn : 0 ≤ xVal b (τ + 1) := by dsimp only [xVal, xFn]; positivity
      linarith
    -- Induction on `j < m` for range `τ + 4 ≤ σ_j ≤ Ystar + 4 + 9*j` AND bound `xVal b σ_j ≤ 48 * δ * (3/2)^(9*j)`!
    have hind : ∀ j : ℕ, j < m →
        τ + 4 ≤ iterStop stepFn b (τ + 4) j ∧
        iterStop stepFn b (τ + 4) j ≤ Ystar + 4 + 9 * j ∧
        xVal b (iterStop stepFn b (τ + 4) j) ≤ 48 * δ * (3 / 2 : ℝ) ^ (9 * j) := by
      intro j
      induction j with
      | zero =>
        intro _
        dsimp only [iterStop]
        refine ⟨hstep_ge b (τ + 4), ?_, ?_⟩
        · have hle0 := hstep_le b (τ + 4); omega
        · simp only [mul_zero, pow_zero, mul_one]
          by_cases heq : stepFn b (τ + 4) = τ + 4
          · rw [heq]; linarith
          · have hgt : τ + 4 < stepFn b (τ + 4) := lt_of_le_of_ne (hstep_ge b (τ + 4)) (Ne.symm heq)
            have ht_lt : τ + 4 < s_star := by
              by_contra hge_s; dsimp only [stepFn] at heq; rw [ite_eq_right hge_s] at heq; exact heq rfl
            have hprev_lt : xVal b (stepFn b (τ + 4) - 1) < 32 * δ := by
              by_contra hge32; push Not at hge32
              set S0 := (Finset.Icc (τ + 4) s_star).filter (fun s => 32 * δ ≤ xVal b s)
              have hle_s : stepFn b (τ + 4) ≤ s_star := by have := hstep_le b (τ + 4); omega
              have hmem : stepFn b (τ + 4) - 1 ∈ S0 :=
                Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge32⟩
              have hmin_le : stepFn b (τ + 4) ≤ stepFn b (τ + 4) - 1 := by
                have hdef : stepFn b (τ + 4) = S0.min' ⟨_, hmem⟩ := by
                  dsimp only [stepFn]; rw [ite_eq_left ht_lt, dite_eq_left ⟨_, hmem⟩]
                conv_lhs => rw [hdef]
                exact Finset.min'_le S0 _ hmem
              omega
            have hle_s : stepFn b (τ + 4) ≤ s_star := by have := hstep_le b (τ + 4); omega
            have hst := hx_step_le (stepFn b (τ + 4) - 1) (by omega) (by omega)
            rw [Nat.sub_add_cancel (by omega)] at hst
            linarith
      | succ j ihj =>
        intro hj1
        have ⟨hlo_j, hhi_j, hx_j⟩ := ihj (by omega)
        set t_next := iterStop stepFn b (τ + 4) j + 9
        have hlo_n : τ + 4 ≤ stepFn b t_next := le_trans (by omega) (hstep_ge b t_next)
        have hhi_n : stepFn b t_next ≤ Ystar + 4 + 9 * (j + 1) := by
          have := hstep_le b t_next; omega
        refine ⟨hlo_n, hhi_n, ?_⟩
        by_cases heq : stepFn b t_next = t_next
        · rw [show iterStop stepFn b (τ + 4) (j + 1) = stepFn b t_next from rfl, heq]
          have h9 := hx_multi_le (iterStop stepFn b (τ + 4) j) 9 (by omega) (by omega)
          calc xVal b t_next ≤ (3 / 2 : ℝ) ^ 9 * xVal b (iterStop stepFn b (τ + 4) j) := h9
            _ ≤ (3 / 2 : ℝ) ^ 9 * (48 * δ * (3 / 2 : ℝ) ^ (9 * j)) :=
                mul_le_mul_of_nonneg_left hx_j (by positivity)
            _ = 48 * δ * (3 / 2 : ℝ) ^ (9 * (j + 1)) := by rw [mul_add, mul_one, pow_add]; ring
        · have hgt : t_next < stepFn b t_next := lt_of_le_of_ne (hstep_ge b t_next) (Ne.symm heq)
          have ht_lt : t_next < s_star := by
            by_contra hge_s; dsimp only [stepFn] at heq; rw [ite_eq_right hge_s] at heq; exact heq rfl
          have hle_s : stepFn b t_next ≤ s_star := by have := hstep_le b t_next; omega
          have hprev_lt : xVal b (stepFn b t_next - 1) < 32 * δ := by
            by_contra hge32; push Not at hge32
            set Sn := (Finset.Icc t_next s_star).filter (fun s => 32 * δ ≤ xVal b s)
            have hmem : stepFn b t_next - 1 ∈ Sn :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge32⟩
            have hmin_le : stepFn b t_next ≤ stepFn b t_next - 1 := by
              have hdef : stepFn b t_next = Sn.min' ⟨_, hmem⟩ := by
                dsimp only [stepFn]; rw [ite_eq_left ht_lt, dite_eq_left ⟨_, hmem⟩]
              conv_lhs => rw [hdef]
              exact Finset.min'_le Sn _ hmem
            omega
          have hst := hx_step_le (stepFn b t_next - 1) (by omega) (by omega)
          rw [Nat.sub_add_cancel (by omega)] at hst
          have hpow_ge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (9 * (j + 1)) := one_le_pow₀ (by norm_num)
          change xVal b (stepFn b t_next) ≤ 48 * δ * (3 / 2 : ℝ) ^ (9 * (j + 1))
          nlinarith
    intro j hj
    have ⟨hlo_j, hhi_j, hx_j⟩ := hind j hj
    set σ := iterStop stepFn b (τ + 4) j
    set y := σ + 5
    refine ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, fun hact => ?_⟩
    -- Compute `xVal b (y + 1) = (3 / 64) * xVal b σ` from `isActiveWin9 b (σ + 5)`!
    have ⟨_, _, c0, c1, c2, c3, c4, c5, _, _⟩ := hact
    have hxf : xVal b (y + 1) = (3 / 64 : ℝ) * xVal b σ := by
      have s0 := hx_step σ (by omega) (by omega)
      have s1 := hx_step (σ + 1) (by omega) (by omega)
      have s2 := hx_step (σ + 2) (by omega) (by omega)
      have s3 := hx_step (σ + 3) (by omega) (by omega)
      have s4 := hx_step (σ + 4) (by omega) (by omega)
      have s5 := hx_step (σ + 5) (by omega) (by omega)
      have b0 : b ⟨σ, by omega⟩ = false := by convert c0 using 2; exact Fin.ext (by dsimp only [y]; omega)
      have b1 : b ⟨σ + 1, by omega⟩ = false := by convert c1 using 2; exact Fin.ext (by dsimp only [y]; omega)
      have b2 : b ⟨σ + 2, by omega⟩ = false := by convert c2 using 2; exact Fin.ext (by dsimp only [y]; omega)
      have b3 : b ⟨σ + 3, by omega⟩ = false := by convert c3 using 2; exact Fin.ext (by dsimp only [y]; omega)
      have b4 : b ⟨σ + 4, by omega⟩ = false := by convert c4 using 2; exact Fin.ext (by dsimp only [y]; omega)
      have b5 : b ⟨σ + 5, by omega⟩ = true := by convert c5 using 2
      rw [b0] at s0; rw [b1] at s1; rw [b2] at s2; rw [b3] at s3; rw [b4] at s4; rw [b5] at s5
      simp only [Bool.false_eq_true, ↓reduceIte] at s0 s1 s2 s3 s4 s5
      rw [show y + 1 = (σ + 5) + 1 by rfl, s5, s4, s3, s2, s1, s0]; ring
    have hxy_ub : xVal b (y + 1) < (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (9 * m) := by
      have hpow_le : (3 / 2 : ℝ) ^ (9 * j) ≤ (3 / 2 : ℝ) ^ (9 * m) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : xVal b (y + 1) ≤ (9 / 4 : ℝ) * δ * (3 / 2 : ℝ) ^ (9 * j) := by
        rw [hxf]; linarith
      have h2 : (9 / 4 : ℝ) * δ * (3 / 2 : ℝ) ^ (9 * j) ≤ (9 / 4 : ℝ) * δ * (3 / 2 : ℝ) ^ (9 * m) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      linarith [hmargin]
    -- Phase decomposition at `y`: `phaseAt = ±xVal b (y + 1) + 3^(Δk) * M_diff / 2^(y + 3 + R_pow - v)`.
    have hcnt_le_eq : countLe b y = countLt b (y + 1) := by
      unfold countLe countLt
      exact congrArg Finset.card (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_congr_left' (by omega))
    have hk0_le_y : k₀ ≤ countLe b y := by
      rw [hcnt_le_eq, ← hcnt_tau1]; exact hcnt_mono (τ + 1) (y + 1) (by omega)
    set Δk : ℕ := countLe b y - k₀
    have hphase_split : phaseAt R_pow v c_odd b z y =
        (((3 : ℤ) ^ Δk * r₀ : ℤ) : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ) +
        (((3 : ℤ) ^ Δk * M_diff : ℤ) : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ) := by
      unfold phaseAt
      have hz_id : c_odd * (3 : ℤ) ^ countLe b y * (z.val : ℤ) =
          (3 : ℤ) ^ Δk * r₀ + (3 : ℤ) ^ Δk * M_diff := by
        have hp : (3 : ℤ) ^ countLe b y = (3 : ℤ) ^ Δk * (3 : ℤ) ^ k₀ := by
          rw [← pow_add, Nat.sub_add_cancel hk0_le_y]
        rw [hp]; dsimp only [M_diff]; ring
      have hzR : ((c_odd * (3 : ℤ) ^ countLe b y : ℤ) : ℝ) * (z.val : ℝ) =
          (((3 : ℤ) ^ Δk * r₀ : ℤ) : ℝ) + (((3 : ℤ) ^ Δk * M_diff : ℤ) : ℝ) := by
        have := congrArg (fun n : ℤ => (n : ℝ)) hz_id; push_cast at this ⊢; exact this
      rw [hzR, add_div]
    have habs_first : |(((3 : ℤ) ^ Δk * r₀ : ℤ) : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ)| = xVal b (y + 1) := by
      dsimp only [xVal, xFn]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ _), Int.cast_mul, abs_mul,
        Int.cast_pow, Int.cast_ofNat, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ Δk),
        ← hcnt_le_eq, show y + 1 + 2 + R_pow - v = y + 3 + R_pow - v by omega]
    by_cases hyY : y ≤ Ystar
    · -- Branch A (`y ≤ Y_*`): `σ < s_star`, so `xVal b σ ≥ 32 * δ` ⇒ `xVal b (y + 1) ∈ [3/2 * δ, 1/4)`.
      have hσ_ge32 : 32 * δ ≤ xVal b σ := by
        have hσ_lt : σ < s_star := by omega
        set t_prev := match j with | 0 => τ + 4 | j' + 1 => iterStop stepFn b (τ + 4) j' + 9
        have hσ_def : σ = stepFn b t_prev := by cases j <;> rfl
        have htp_lt : t_prev < s_star := lt_of_le_of_lt (by rw [hσ_def]; exact hstep_ge b t_prev) hσ_lt
        dsimp only [stepFn] at hσ_def
        rw [ite_eq_left htp_lt] at hσ_def
        split_ifs at hσ_def with hne
        · rw [hσ_def]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        · omega
      have hxy_lo : (3 / 2 : ℝ) * δ ≤ xVal b (y + 1) := by rw [hxf]; linarith
      have hxy_hi : xVal b (y + 1) < 1 / 4 := by
        have hpow_le1 : (1 / 2 : ℝ) ^ (9 * m) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        nlinarith
      -- Second term is an integer `K_int` since `y + 3 + R_pow - v ≤ Vstar`!
      have h2_dvd : (2 : ℤ) ^ (y + 3 + R_pow - v) ∣ ((3 : ℤ) ^ Δk * M_diff) :=
        dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : y + 3 + R_pow - v ≤ Vstar)) h2V_dvd) _
      rcases h2_dvd with ⟨K_int, hK_int⟩
      have hsec_eq : (((3 : ℤ) ^ Δk * M_diff : ℤ) : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ) = (K_int : ℝ) := by
        have hKR : (((3 : ℤ) ^ Δk * M_diff : ℤ) : ℝ) = (2 : ℝ) ^ (y + 3 + R_pow - v) * (K_int : ℝ) := by
          have := congrArg (fun n : ℤ => (n : ℝ)) hK_int; push_cast at this ⊢; exact this
        rw [hKR, mul_div_cancel_left₀ _ (by positivity)]
      intro n
      rw [hphase_split, hsec_eq]
      set a : ℝ := (((3 : ℤ) ^ Δk * r₀ : ℤ) : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ)
      have ha_abs : |a| = xVal b (y + 1) := habs_first
      by_cases hKn : K_int = n
      · subst hKn; simp only [add_sub_cancel_right, ha_abs]; linarith
      · have hdiff1 : (1 : ℝ) ≤ |((K_int - n : ℤ) : ℝ)| := by
          have h1 : (1 : ℤ) ≤ |K_int - n| := Int.one_le_abs (sub_ne_zero.mpr hKn)
          exact_mod_cast h1
        have htri : |((K_int - n : ℤ) : ℝ)| - |a| ≤ |a + (K_int : ℝ) - (n : ℝ)| := by
          have h1 := abs_sub_abs_le_abs_sub ((K_int - n : ℤ) : ℝ) (-a)
          rw [abs_neg, sub_neg_eq_add] at h1
          have hrew : ((K_int - n : ℤ) : ℝ) + a = a + (K_int : ℝ) - (n : ℝ) := by push_cast; ring
          rwa [hrew] at h1
        linarith
    · -- Branch B (`y > Y_*`): `t := y - Y_* ∈ [1, 9*m]`, odd numerator gives distance `≥ 1/2^t - xVal > δ`!
      set t : ℕ := y - Ystar
      have ht_ge1 : 1 ≤ t := by omega
      have ht_le : t ≤ 9 * m := by omega
      have hsec_eq : (((3 : ℤ) ^ Δk * M_diff : ℤ) : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ) =
          (((3 : ℤ) ^ Δk * u_odd : ℤ) : ℝ) / (2 ^ t : ℝ) := by
        rw [hM_eq, show y + 3 + R_pow - v = Vstar + t by omega, pow_add]
        push_cast; field_simp [(by positivity : (2 : ℝ) ^ Vstar ≠ 0), (by positivity : (2 : ℝ) ^ t ≠ 0)]
      have hodd_num : Odd ((3 : ℤ) ^ Δk * u_odd) := (Odd.pow ⟨1, by norm_num⟩).mul hu_odd
      intro n
      rw [hphase_split, hsec_eq]
      set a : ℝ := (((3 : ℤ) ^ Δk * r₀ : ℤ) : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ)
      set c_frac : ℝ := (((3 : ℤ) ^ Δk * u_odd : ℤ) : ℝ) / (2 ^ t : ℝ)
      have hc_dist : (1 / 2 : ℝ) ^ t ≤ |c_frac - (n : ℝ)| := by
        have hne : (3 : ℤ) ^ Δk * u_odd - n * (2 : ℤ) ^ t ≠ 0 := by
          intro h0
          have hev : Even ((3 : ℤ) ^ Δk * u_odd) := by
            have h2dvd : (2 : ℤ) ∣ n * (2 : ℤ) ^ t :=
              dvd_mul_of_dvd_right (dvd_pow_self (2 : ℤ) (by omega)) n
            rcases h2dvd with ⟨q, hq⟩
            exact ⟨q, by linarith⟩
          exact (Int.not_even_iff_odd.mpr hodd_num) hev
        have h1 : (1 : ℝ) ≤ |(((3 : ℤ) ^ Δk * u_odd - n * (2 : ℤ) ^ t : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs hne
        have hrew : c_frac - (n : ℝ) = (((3 : ℤ) ^ Δk * u_odd - n * (2 : ℤ) ^ t : ℤ) : ℝ) / (2 ^ t : ℝ) := by
          dsimp only [c_frac]; push_cast; field_simp [(by positivity : (2 : ℝ) ^ t ≠ 0)]
        rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ t), one_div_pow]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      have htri : |c_frac - (n : ℝ)| - |a| ≤ |a + c_frac - (n : ℝ)| := by
        have h1 := abs_sub_abs_le_abs_sub (c_frac - (n : ℝ)) (-a)
        rw [abs_neg, sub_neg_eq_add] at h1
        have hrew : c_frac - (n : ℝ) + a = a + c_frac - (n : ℝ) := by ring
        rwa [hrew] at h1
      have hpow_cmp : (1 / 2 : ℝ) ^ (9 * m) ≤ (1 / 2 : ℝ) ^ t :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) ht_le
      rw [habs_first] at htri
      linarith
  -- Apply `adapted_win9_escape_bound_w274`!
  have hmax_le : max s_star (τ + 4) + 9 * m ≤ B_end := by dsimp only [B_end, s_star]; omega
  refine le_trans (doobW_filter_mono_w274 x₀ fun b hb => ?_)
    (adapted_win9_escape_bound_w274 x₀ s_star stepFn hstep_ge hstep_le hstep_adapted m (τ + 4) hmax_le b_pre)
  refine ⟨hb.1, fun j hj hact => ?_⟩
  have ⟨hmem, hbad⟩ := hdet b hb.1 j hj
  exact hb.2 (iterStop stepFn b (τ + 4) j + 5) hmem hact (hbad hact)

/-! ### Part 1D: Disjoint-Checkpoint Telescoping & Unconditional `O_{ε₁}(1)` Level-Set Freezing
### on `YE_polylog` (Wave 273B Theorem 2.2) -/

/-- Exact `(1/2)^{# active blocks}` Doob moment bound on `N_blk` disjoint 9-bit blocks:
zero Hoeffding, zero `Real.log`! -/
private lemma doobW_half_pow_active_blocks_le_w274 {B_end : ℕ} (x₀ : ℝ) :
    ∀ (N_blk y_start : ℕ) (_hy1 : 5 ≤ y_start) (_hy2 : y_start + 9 * N_blk ≤ B_end + 5)
      (pre : Fin (y_start - 5) → Bool),
      ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
          ∀ i : Fin (y_start - 5), b ⟨i.val, by omega⟩ = pre i),
        doobW x₀ b * (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card ≤
      (1 - rho9 / 2) ^ N_blk *
        ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
          ∀ i : Fin (y_start - 5), b ⟨i.val, by omega⟩ = pre i), doobW x₀ b := by
  have ⟨hrho_lo, hrho_hi⟩ := rho9_bounds_w274
  have h1m_nn : 0 ≤ 1 - rho9 / 2 := by linarith
  intro N_blk
  induction N_blk with
  | zero =>
    intro y_start _ _ pre
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, pow_zero, mul_one, one_mul, le_rfl]
  | succ N_blk ih =>
    intro y_start hy1 hy2 pre
    have hsplit_cnt : ∀ b : Fin B_end → Bool,
        ((Finset.range (N_blk + 1)).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card =
        (if isActiveWin9 b y_start then 1 else 0) +
        ((Finset.range N_blk).filter (fun j => isActiveWin9 b ((y_start + 9) + 9 * j))).card := by
      intro b
      have h1 : ((Finset.range (N_blk + 1)).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card =
          ∑ j ∈ Finset.range (N_blk + 1), if isActiveWin9 b (y_start + 9 * j) then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
      have h2 : ((Finset.range N_blk).filter (fun j => isActiveWin9 b ((y_start + 9) + 9 * j))).card =
          ∑ j ∈ Finset.range N_blk, if isActiveWin9 b ((y_start + 9) + 9 * j) then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
      rw [h1, h2, Finset.sum_range_succ']
      simp only [mul_zero, add_zero, add_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [show y_start + 9 * (j + 1) = y_start + 9 + 9 * j by omega]
    set Fib := Finset.univ.filter (fun b : Fin B_end → Bool =>
      ∀ i : Fin (y_start - 5), b ⟨i.val, by omega⟩ = pre i)
    have hpow_split : ∀ b : Fin B_end → Bool,
        doobW x₀ b * (1 / 2 : ℝ) ^ ((Finset.range (N_blk + 1)).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card =
        (if isActiveWin9 b y_start then (1 / 2 : ℝ) else 1) *
          (doobW x₀ b * (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b ((y_start + 9) + 9 * j))).card) := by
      intro b; rw [hsplit_cnt b, pow_add]
      by_cases h : isActiveWin9 b y_start
      · simp only [h, ↓reduceIte]; ring
      · simp only [h, ↓reduceIte, pow_zero, one_mul]
    simp_rw [hpow_split]
    -- Partition `Fib` by `pre9 : Fin (y_start + 4) → Bool` (noting `y_start + 4 = (y_start + 9) - 5`!).
    let proj9 : (Fin B_end → Bool) → (Fin (y_start + 4) → Bool) := fun b i => b ⟨i.val, by omega⟩
    let Ext9 : Finset (Fin (y_start + 4) → Bool) := Finset.univ.filter (fun pre9 =>
      ∀ i : Fin (y_start - 5), pre9 ⟨i.val, by omega⟩ = pre i)
    rw [← Finset.sum_fiberwise_of_maps_to (s := Fib) (t := Ext9) (g := proj9)
      (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)]
    have hinner : ∀ pre9 ∈ Ext9,
        ∑ b ∈ Fib.filter (fun b => proj9 b = pre9),
          (if isActiveWin9 b y_start then (1 / 2 : ℝ) else 1) *
            (doobW x₀ b * (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b ((y_start + 9) + 9 * j))).card) ≤
        (1 - rho9 / 2) ^ N_blk *
          ∑ b ∈ Fib.filter (fun b => proj9 b = pre9),
            (if isActiveWin9 b y_start then (1 / 2 : ℝ) else 1) * doobW x₀ b := by
      intro pre9 hpre9
      have hfib_eq : Fib.filter (fun b => proj9 b = pre9) =
          Finset.univ.filter (fun b : Fin B_end → Bool =>
            ∀ i : Fin ((y_start + 9) - 5), b ⟨i.val, by omega⟩ = pre9 ⟨i.val, by omega⟩) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fib]
        have hpre9_ext := (Finset.mem_filter.mp hpre9).2
        constructor
        · rintro ⟨_, hp⟩ i; rw [← hp]
        · intro h; refine ⟨fun i => by rw [h ⟨i.val, by have := i.isLt; omega⟩, hpre9_ext i],
            funext fun i => h ⟨i.val, by have := i.isLt; omega⟩⟩
      by_cases hne : (Fib.filter (fun b => proj9 b = pre9)).Nonempty
      · rcases hne with ⟨b₀, hb₀⟩
        have hp₀ : proj9 b₀ = pre9 := (Finset.mem_filter.mp hb₀).2
        have hconst : ∀ b ∈ Fib.filter (fun b => proj9 b = pre9),
            (isActiveWin9 b y_start ↔ isActiveWin9 b₀ y_start) := fun b hb => by
          have hp : proj9 b = pre9 := (Finset.mem_filter.mp hb).2
          exact isActiveWin9_congr_lt_w274 fun i hi => by
            have h1 := congrFun hp ⟨i.val, hi⟩; have h2 := congrFun hp₀ ⟨i.val, hi⟩
            dsimp only [proj9] at h1 h2; rw [h1, ← h2]
        have hfac : ∀ b ∈ Fib.filter (fun b => proj9 b = pre9),
            (if isActiveWin9 b y_start then (1 / 2 : ℝ) else 1) =
            (if isActiveWin9 b₀ y_start then (1 / 2 : ℝ) else 1) := fun b hb => by
          rw [if_congr (hconst b hb) rfl rfl]
        have hrew1 : ∑ b ∈ Fib.filter (fun b => proj9 b = pre9),
              (if isActiveWin9 b y_start then (1 / 2 : ℝ) else 1) *
                (doobW x₀ b * (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b ((y_start + 9) + 9 * j))).card) =
            (if isActiveWin9 b₀ y_start then (1 / 2 : ℝ) else 1) *
              ∑ b ∈ Fib.filter (fun b => proj9 b = pre9),
                doobW x₀ b * (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b ((y_start + 9) + 9 * j))).card := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b hb => by rw [hfac b hb]
        have hrew2 : ∑ b ∈ Fib.filter (fun b => proj9 b = pre9),
              (if isActiveWin9 b y_start then (1 / 2 : ℝ) else 1) * doobW x₀ b =
            (if isActiveWin9 b₀ y_start then (1 / 2 : ℝ) else 1) *
              ∑ b ∈ Fib.filter (fun b => proj9 b = pre9), doobW x₀ b := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b hb => by rw [hfac b hb]
        rw [hrew1, hrew2, hfib_eq]
        have hih := ih (y_start + 9) (by omega) (by omega) (fun i => pre9 ⟨i.val, by omega⟩)
        have hcoeff_nn : 0 ≤ (if isActiveWin9 b₀ y_start then (1 / 2 : ℝ) else 1) := by split_ifs <;> norm_num
        calc _ ≤ (if isActiveWin9 b₀ y_start then (1 / 2 : ℝ) else 1) *
              ((1 - rho9 / 2) ^ N_blk * ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
                ∀ i : Fin ((y_start + 9) - 5), b ⟨i.val, by omega⟩ = pre9 ⟨i.val, by omega⟩), doobW x₀ b) :=
              mul_le_mul_of_nonneg_left hih hcoeff_nn
          _ = _ := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, Finset.sum_empty, mul_zero]
    refine le_trans (Finset.sum_le_sum hinner) ?_
    rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (s := Fib) (t := Ext9) (g := proj9)
      (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)]
    have hstep_y : ∑ b ∈ Fib, (if isActiveWin9 b y_start then (1 / 2 : ℝ) else 1) * doobW x₀ b ≤
        (1 - rho9 / 2) * ∑ b ∈ Fib, doobW x₀ b := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not Fib (fun b => isActiveWin9 b y_start) (doobW x₀)).symm
      have hrew : ∑ b ∈ Fib, (if isActiveWin9 b y_start then (1 / 2 : ℝ) else 1) * doobW x₀ b =
          (1 / 2 : ℝ) * (∑ b ∈ Fib.filter (fun b => isActiveWin9 b y_start), doobW x₀ b) +
          ∑ b ∈ Fib.filter (fun b => ¬ isActiveWin9 b y_start), doobW x₀ b := by
        rw [← Finset.sum_filter_add_sum_filter_not Fib (fun b => isActiveWin9 b y_start), Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_left (Finset.mem_filter.mp hb).2]
        · exact Finset.sum_congr rfl fun b hb => by rw [ite_eq_right (Finset.mem_filter.mp hb).2, one_mul]
      have hlow := single_window_doob_lower_w274 (B := B_end) x₀ y_start hy1 (by omega) pre
      have hfeq : Finset.univ.filter (fun b : Fin B_end → Bool =>
            (∀ i : Fin (y_start - 5), b ⟨i.val, by have := i.isLt; omega⟩ = pre i) ∧ isActiveWin9 b y_start) =
          Fib.filter (fun b => isActiveWin9 b y_start) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fib]
      rw [hfeq] at hlow
      linarith
    rw [pow_succ]
    calc (1 - rho9 / 2) ^ N_blk * _ ≤ (1 - rho9 / 2) ^ N_blk * ((1 - rho9 / 2) * ∑ b ∈ Fib, doobW x₀ b) :=
          mul_le_mul_of_nonneg_left hstep_y (pow_nonneg h1m_nn N_blk)
      _ = _ := by ring

/-- Unconditional Markov bound: the Doob weight of walks with `≤ M₀` active `win9` blocks among
`N_blk` disjoint 9-bit blocks is at most `2^M₀ * (1 - rho9 / 2)^N_blk * doobH B_end x₀`. -/
private lemma doobW_few_active_blocks_le_w274 {B_end : ℕ} (x₀ : ℝ) (N_blk y_start M₀ : ℕ)
    (hy1 : 5 ≤ y_start) (hy2 : y_start + 9 * N_blk ≤ B_end + 5) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
        ((Finset.range N_blk).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card ≤ M₀),
      doobW x₀ b ≤
    (2 : ℝ) ^ M₀ * (1 - rho9 / 2) ^ N_blk * doobH B_end x₀ := by
  let proj : (Fin B_end → Bool) → (Fin (y_start - 5) → Bool) := fun b i => b ⟨i.val, by omega⟩
  have hmarkov : ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
        ((Finset.range N_blk).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card ≤ M₀),
      doobW x₀ b ≤
      (2 : ℝ) ^ M₀ * ∑ b : Fin B_end → Bool,
        doobW x₀ b * (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun b hb => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        mul_nonneg (by positivity) (mul_nonneg (doobW_nonneg_w274 _ _) (by positivity)))
    have hle : ((Finset.range N_blk).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card ≤ M₀ :=
      (Finset.mem_filter.mp hb).2
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ M₀ * (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card := by
      have hpow : (1 / 2 : ℝ) ^ M₀ ≤ (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hle
      have hcan : (2 : ℝ) ^ M₀ * (1 / 2 : ℝ) ^ M₀ = 1 := by rw [← mul_pow]; norm_num
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ M₀ by positivity]
    have hnn := doobW_nonneg_w274 x₀ b
    nlinarith
  refine le_trans hmarkov ?_
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := proj)]
  have hfib_sum : ∑ pre : Fin (y_start - 5) → Bool,
        ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool => proj b = pre),
          doobW x₀ b * (1 / 2 : ℝ) ^ ((Finset.range N_blk).filter (fun j => isActiveWin9 b (y_start + 9 * j))).card ≤
      (1 - rho9 / 2) ^ N_blk * doobH B_end x₀ := by
    calc _ ≤ ∑ pre : Fin (y_start - 5) → Bool, (1 - rho9 / 2) ^ N_blk *
            ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool => proj b = pre), doobW x₀ b := by
          refine Finset.sum_le_sum fun pre _ => ?_
          have hfeq : Finset.univ.filter (fun b : Fin B_end → Bool => proj b = pre) =
              Finset.univ.filter (fun b : Fin B_end → Bool => ∀ i : Fin (y_start - 5), b ⟨i.val, by omega⟩ = pre i) := by
            ext b; simp [proj, funext_iff]
          rw [hfeq]; exact doobW_half_pow_active_blocks_le_w274 x₀ N_blk y_start hy1 hy2 pre
      _ = (1 - rho9 / 2) ^ N_blk * ∑ pre : Fin (y_start - 5) → Bool,
            ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool => proj b = pre), doobW x₀ b := (Finset.mul_sum ..).symm
      _ = (1 - rho9 / 2) ^ N_blk * doobH B_end x₀ := by rw [Finset.sum_fiberwise, ← doobH_eq_sum_w274]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hfib_sum (by positivity)

/-- **Pillar 1, Theorem 3 (`theorem_unconditional_O1_level_set_freezing_YE`).**
Unconditional `O_{ε₁}(1)` Level-Set Freezing for `YE_polylog` (`isActiveWin9`, Wave 273B Theorem 2.2):
For EVERY fixed `R_pow v u A₀ : ℕ` (`v + 5 ≤ A₀`) and `ε₁ > 0`, there exists a finite constant
`C_lvl` (100% independent of `E` and `c_odd`) such that for EVERY `E ≥ A₀ + 3 + R_pow + 20` and
EVERY odd `c_odd : ℤ`:
`# {z ∈ oddCoset E 1 1 : ε₁ < YE_polylog E (E + v - 3 - R_pow + 4) A₀ (E + v - 3 - R_pow) R_pow v u c_odd z} ≤ C_lvl`. -/
theorem theorem_unconditional_O1_level_set_freezing_YE
    (R_pow v u A₀ : ℕ) (ε₁ : ℝ) (hA0 : v + 5 ≤ A₀) (hε₁ : 0 < ε₁) :
    ∃ C_lvl : ℕ, ∀ (E : ℕ) (c_odd : ℤ),
      A₀ + 3 + R_pow + 20 ≤ E → Odd c_odd →
      ((oddCoset E 1 1).filter (fun z =>
        ε₁ < YE_polylog E ((E + v - 3 - R_pow) + 4) A₀ (E + v - 3 - R_pow) R_pow v u c_odd z)).card ≤ C_lvl := by
  obtain ⟨hth_lo, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w274
  have ⟨hrho_lo, hrho_hi⟩ := rho9_bounds_w274
  set x₀ : ℝ := ((u : ℝ) + 1) * θ_c
  have hx0_pos : 0 < x₀ := by positivity
  set ε : ℝ := min (ε₁ / 3) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_le_third : ε ≤ ε₁ / 3 := min_le_left _ _
  -- Step 1: Choose `m, δ, M₀, N_blk, J₀, K` depending ONLY on `ε`!
  have hm_ex : ∃ m : ℕ, 1 ≤ m ∧ (1 - rho9) ^ m ≤ ε / 16 := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 - rho9 by linarith) (by linarith)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 16) (by positivity)
    refine ⟨max 1 N, le_max_left _ _, ?_⟩
    have h1 := hN (max 1 N) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) _)] at h1
    exact h1.le
  obtain ⟨m, hm1, hm_esc⟩ := hm_ex
  set δ : ℝ := (1 / 2 : ℝ) ^ (16 * m + 20)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le4 : δ ≤ 1 / 4 := by
    have : (1 / 2 : ℝ) ^ (16 * m + 20) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    norm_num at this; exact this
  have hM0_ex : ∃ M₀ : ℕ, 1 ≤ M₀ ∧ (1 - 2 * δ ^ 2) ^ M₀ ≤ ε / 2 := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 - 2 * δ ^ 2 by nlinarith) (by nlinarith)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (by positivity)
    refine ⟨max 1 N, le_max_left _ _, ?_⟩
    have h1 := hN (max 1 N) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by nlinarith) _)] at h1
    exact h1.le
  obtain ⟨M₀, hM0_ge1, hM0_pow⟩ := hM0_ex
  have hNblk_ex : ∃ N_blk : ℕ, 1 ≤ N_blk ∧ (2 : ℝ) ^ M₀ * (1 - rho9 / 2) ^ N_blk ≤ ε / 8 := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 - rho9 / 2 by linarith) (by linarith)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / (8 * (2 : ℝ) ^ M₀)) (by positivity)
    refine ⟨max 1 N, le_max_left _ _, ?_⟩
    have h1 := hN (max 1 N) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) _)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1.le (show (0 : ℝ) ≤ (2 : ℝ) ^ M₀ by positivity)
    have hsimp : (2 : ℝ) ^ M₀ * (ε / (8 * (2 : ℝ) ^ M₀)) = ε / 8 := by
      field_simp [(by positivity : (2 : ℝ) ^ M₀ ≠ 0)]
    linarith
  obtain ⟨N_blk, hNblk_ge1, hNblk_pow⟩ := hNblk_ex
  set J₀ : ℕ := 9 * N_blk + 10
  set K : ℕ := Nat.ceil (8 * (M₀ : ℝ) / ε) + 1
  have hK_gt : (M₀ : ℝ) < (K : ℝ) * (ε / 8) := by
    have h1 : 8 * (M₀ : ℝ) / ε < (K : ℝ) := by
      have hcl : 8 * (M₀ : ℝ) / ε ≤ (Nat.ceil (8 * (M₀ : ℝ) / ε) : ℝ) := Nat.le_ceil _
      dsimp only [K]; push_cast; linarith
    have h2 := mul_lt_mul_of_pos_right h1 (show 0 < ε / 8 by positivity)
    have hsimp : 8 * (M₀ : ℝ) / ε * (ε / 8) = (M₀ : ℝ) := by field_simp [hε_pos.ne']
    rwa [hsimp] at h2
  -- Step 2: Build recursive checkpoint data `(y_r, Y_min_r, L_r)` via `theorem_p1_large_scale_kink_kill`!
  let stepKink : (y_cur : ℕ) → A₀ ≤ y_cur → { p : ℕ × ℕ //
      16 ≤ p.1 ∧ (y_cur + J₀) + 3 + R_pow - v ≤ p.2 ∧
      ∀ (E : ℕ) (c_odd : ℤ) (z : ZMod (2 ^ E)) (r₀ : ℤ) (k₀ : ℕ)
        (B_q : Finset (Fin ((E + v - 3 - R_pow) + 4) → Bool)),
        A₀ + 3 + R_pow + 20 ≤ E → Odd c_odd →
        k₀ ≤ y_cur + J₀ → |(r₀ : ℝ)| ≤ (2 : ℝ) ^ ((y_cur + J₀) + 3 + R_pow) →
        (∀ b ∈ B_q, prefSurv x₀ b ∧ k₀ ≤ countLe b (y_cur + J₀) ∧
          ε / 2 < win9CosProd E ((E + v - 3 - R_pow) + 4) A₀ (E + v - 3 - R_pow) R_pow v c_odd b z) →
        (ε / (8 * ((J₀ * (y_cur + J₀ + 1) : ℕ) : ℝ))) * doobH ((E + v - 3 - R_pow) + 4) x₀ ≤
          ∑ b ∈ B_q, doobW x₀ b →
        let M_diff : ℤ := (3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀
        M_diff ≠ 0 → p.2 ≤ M_diff.natAbs.factorization 2 →
        E - M_diff.natAbs.factorization 2 < p.1 } := fun y_cur hyA => by
    have hη_pos : 0 < ε / (8 * ((J₀ * (y_cur + J₀ + 1) : ℕ) : ℝ)) := by
      have : 0 < J₀ * (y_cur + J₀ + 1) := Nat.mul_pos (by omega) (by omega)
      positivity
    have hex := theorem_p1_large_scale_kink_kill R_pow v u A₀ (y_cur + J₀) ((y_cur + J₀) + 3 + R_pow)
      ε (ε / (8 * ((J₀ * (y_cur + J₀ + 1) : ℕ) : ℝ))) hε_pos hη_pos hA0 (by omega)
    exact ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex)),
      Classical.choose_spec (Classical.choose_spec hex)⟩
  let yAt : ℕ → ℕ := Nat.rec (A₀ + 5) (fun _ y_cur =>
    let Ym := (stepKink (max A₀ y_cur) (le_max_left _ _)).1.2
    max (y_cur + J₀ + 20) (Ym + v + 9 * m + 20))
  have hyAt_0 : yAt 0 = A₀ + 5 := rfl
  have hyAt_succ : ∀ r : ℕ, yAt (r + 1) =
      max (yAt r + J₀ + 20) ((stepKink (max A₀ (yAt r)) (le_max_left _ _)).1.2 + v + 9 * m + 20) := fun _ => rfl
  have hyAt_ge_A0 : ∀ r : ℕ, A₀ ≤ yAt r := by
    intro r; induction r with
    | zero => rw [hyAt_0]; omega
    | succ r ihr => rw [hyAt_succ]; exact le_trans ihr (le_trans (by omega) (le_max_left _ _))
  let LAt : ℕ → ℕ := fun r => (stepKink (yAt r) (hyAt_ge_A0 r)).1.1
  let YminAt : ℕ → ℕ := fun r => (stepKink (yAt r) (hyAt_ge_A0 r)).1.2
  have hYmin_next : ∀ r : ℕ, YminAt r + v + 9 * m + 20 ≤ yAt (r + 1) := by
    intro r
    have heq : max A₀ (yAt r) = yAt r := max_eq_right (hyAt_ge_A0 r)
    rw [hyAt_succ]
    have hYm_eq : (stepKink (max A₀ (yAt r)) (le_max_left _ _)).1.2 = YminAt r := by
      dsimp only [YminAt]
      have hfun : ∀ (a b : ℕ) (ha : A₀ ≤ a) (hb : A₀ ≤ b), a = b → (stepKink a ha).1 = (stepKink b hb).1 := by
        intro a b ha hb hab; subst hab; rfl
      exact congrArg Prod.snd (hfun (max A₀ (yAt r)) (yAt r) (le_max_left _ _) (hyAt_ge_A0 r) heq)
    rw [hYm_eq]; exact le_max_right _ _
  have hyAt_step : ∀ r : ℕ, yAt r + J₀ + 20 ≤ yAt (r + 1) := fun r => by rw [hyAt_succ]; exact le_max_left _ _
  have hyAt_mono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → yAt r₁ ≤ yAt r₂ := by
    intro r₁ r₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step k _ ih => exact le_trans ih (by have := hyAt_step k; rw [Nat.succ_eq_add_one]; omega)
  -- Step 3: Define the `E`-independent constant `C_lvl`!
  set E_small : ℕ := yAt K + 3 + R_pow + 20
  set C_case1 : ℕ := ∑ r ∈ Finset.range K,
    (yAt r + J₀ + 1) * (2 * 2 ^ ((yAt r + J₀) + 3 + R_pow) + 1) * 2 ^ (LAt r)
  refine ⟨max (2 ^ E_small) C_case1, ?_⟩
  intro E c_odd _hE_ge hc_odd
  let B_eff := E + v - 3 - R_pow
  let B_end := B_eff + 4
  set BadZ := (oddCoset E 1 1).filter (fun z =>
    ε₁ < YE_polylog E B_end A₀ B_eff R_pow v u c_odd z)
  by_cases hE_lt : E < E_small
  · refine le_trans ?_ (le_max_left _ _)
    calc BadZ.card ≤ (Finset.univ : Finset (ZMod (2 ^ E))).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ E := by rw [Finset.card_univ, ZMod.card]
      _ ≤ 2 ^ E_small := Nat.pow_le_pow_right (by norm_num) (le_of_lt hE_lt)
  push Not at hE_lt
  refine le_trans ?_ (le_max_right _ _)
  -- Step 4: Every `z ∈ BadZ` satisfies Case 1 (congruence `2^(E - LAt r) ∣ 3^k₀ * c_odd * z.val - r₀`)!
  have hcase1 : ∀ z ∈ BadZ,
      ∃ r ∈ Finset.range K, ∃ k₀ ∈ Finset.range (yAt r + J₀ + 1),
        ∃ r₀ ∈ Finset.Icc (-((2 : ℤ) ^ ((yAt r + J₀) + 3 + R_pow))) ((2 : ℤ) ^ ((yAt r + J₀) + 3 + R_pow)),
          ((2 : ℤ) ^ (E - LAt r)) ∣ ((3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀) := by
    intro z hz
    have hYE_gt : ε₁ < YE_polylog E B_end A₀ B_eff R_pow v u c_odd z := (Finset.mem_filter.mp hz).2
    have hdoob_pos : 0 < doobH B_end x₀ :=
      lt_trans hx0_pos (theorem_doob_h_transform_ballot_sandwich.1 B_end false false x₀ hx0_pos).1
    have hdoob_le3 : doobH B_end x₀ ≤ 3 * ((u : ℝ) * θ_c + 1) := by
      have h1 := (theorem_doob_h_transform_ballot_sandwich.1 B_end false false x₀ hx0_pos).2
      change doobH B_end x₀ ≤ x₀ + 1 at h1
      dsimp only [x₀] at h1
      nlinarith [show (0 : ℝ) ≤ (u : ℝ) * θ_c by positivity]
    -- Translate `YE_polylog > ε₁` into `∑ doobW * win9CosProd > ε * doobH B_end x₀`.
    have hYE_eq : YE_polylog E B_end A₀ B_eff R_pow v u c_odd z =
        (∑ b : Fin B_end → Bool, doobW x₀ b * win9CosProd E B_end A₀ B_eff R_pow v c_odd b z) /
          ((u : ℝ) * θ_c + 1) := by
      unfold YE_polylog doobW
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hs : prefSurv x₀ b
      · rw [ite_eq_left hs, ite_eq_left hs]; ring
      · rw [ite_eq_right hs, ite_eq_right hs, zero_mul, zero_div]
    have hexp_gt : ε * doobH B_end x₀ <
        ∑ b : Fin B_end → Bool, doobW x₀ b * win9CosProd E B_end A₀ B_eff R_pow v c_odd b z := by
      have hden_pos : (0 : ℝ) < (u : ℝ) * θ_c + 1 := by positivity
      rw [hYE_eq, lt_div_iff₀ hden_pos] at hYE_gt
      have h3 : ε * doobH B_end x₀ ≤ ε₁ * ((u : ℝ) * θ_c + 1) := by nlinarith
      linarith
    set B_z : Finset (Fin B_end → Bool) := Finset.univ.filter (fun b =>
      prefSurv x₀ b ∧ ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z)
    have hBz_mass : (ε / 2) * doobH B_end x₀ ≤ ∑ b ∈ B_z, doobW x₀ b := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin B_end → Bool))
        (fun b => prefSurv x₀ b ∧ ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z)
        (fun b => doobW x₀ b * win9CosProd E B_end A₀ B_eff R_pow v c_odd b z)).symm
      have hpart1 : ∑ b ∈ B_z, doobW x₀ b * win9CosProd E B_end A₀ B_eff R_pow v c_odd b z ≤
          ∑ b ∈ B_z, doobW x₀ b := by
        refine Finset.sum_le_sum fun b _ => ?_
        have hle1 : win9CosProd E B_end A₀ B_eff R_pow v c_odd b z ≤ 1 := by
          unfold win9CosProd
          simpa using prod_le_prod_real_w274 _ _ (fun _ => 1) (fun _ _ => abs_nonneg _)
            (fun _ _ => Real.abs_cos_le_one _)
        nlinarith [doobW_nonneg_w274 x₀ b]
      have hpart2 : ∑ b ∈ Finset.univ.filter (fun b => ¬ (prefSurv x₀ b ∧ ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z)),
            doobW x₀ b * win9CosProd E B_end A₀ B_eff R_pow v c_odd b z ≤
          (ε / 2) * doobH B_end x₀ := by
        calc _ ≤ ∑ b ∈ Finset.univ.filter (fun b => ¬ (prefSurv x₀ b ∧ ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z)),
                (ε / 2) * doobW x₀ b := by
              refine Finset.sum_le_sum fun b hb => ?_
              have hnot := (Finset.mem_filter.mp hb).2
              by_cases hs : prefSurv x₀ b
              · have hle : win9CosProd E B_end A₀ B_eff R_pow v c_odd b z ≤ ε / 2 := by
                  by_contra hgt; push Not at hgt; exact hnot ⟨hs, hgt⟩
                nlinarith [doobW_nonneg_w274 x₀ b]
              · unfold doobW; rw [ite_eq_right hs, zero_mul, mul_zero]
          _ = (ε / 2) * ∑ b ∈ Finset.univ.filter (fun b => ¬ (prefSurv x₀ b ∧ ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z)),
                doobW x₀ b := (Finset.mul_sum ..).symm
          _ ≤ (ε / 2) * doobH B_end x₀ := by
              rw [doobH_eq_sum_w274]
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => doobW_nonneg_w274 _ _)
                (by positivity)
      linarith
    -- Suppose for contradiction Case 1 fails (enter Case 2!).
    by_contra hno_case1
    push Not at hno_case1
    -- For each `r < K`, show `∑_{b ∈ B_z : HasBad r b} doobW > (ε/8) * doobH`!
    let HasBad : ℕ → (Fin B_end → Bool) → Prop := fun r b =>
      ∃ y ∈ Finset.Ioo (yAt r) (yAt (r + 1)),
        isActiveWin9 b y ∧ isBadPhase (phaseAt R_pow v c_odd b z y) δ
    have hbad_int_mass : ∀ r ∈ Finset.range K,
        (ε / 8) * doobH B_end x₀ <
          ∑ b ∈ B_z.filter (fun b => HasBad r b), doobW x₀ b := by
      intro r hr
      have hrK : r < K := Finset.mem_range.mp hr
      set yr := yAt r
      set yend := yr + J₀
      set Hr := yend + 3 + R_pow
      set Nr := J₀ * (yend + 1)
      set ηr := ε / (8 * (Nr : ℝ))
      have hyr_le_K : yr + J₀ + 20 ≤ yAt K := by
        have h1 := hyAt_step r; have h2 := hyAt_mono (r + 1) K (by omega); omega
      have hE_yr : yend + 3 + R_pow + 20 ≤ E := by dsimp only [E_small] at hE_lt; omega
      have hyend_le_Beff : yend ≤ B_eff := by dsimp only [B_eff]; omega
      -- Define `GoodSet b` = `δ`-good active win9 levels in `[yr, yend)`.
      let GoodSet : (Fin B_end → Bool) → Finset ℕ := fun b =>
        (Finset.Ico yr yend).filter (fun y => isActiveWin9 b y ∧ ¬ isBadPhase (phaseAt R_pow v c_odd b z y) δ)
      -- Walks in `B_z` with `GoodSet b = ∅` have `≤ M₀` active blocks among `N_blk` disjoint 9-bit blocks!
      have hno_good_le : ∑ b ∈ B_z.filter (fun b => ¬ (GoodSet b).Nonempty), doobW x₀ b ≤
          (ε / 8) * doobH B_end x₀ := by
        have hsub_few : B_z.filter (fun b => ¬ (GoodSet b).Nonempty) ⊆
            Finset.univ.filter (fun b : Fin B_end → Bool =>
              ((Finset.range N_blk).filter (fun j => isActiveWin9 b ((yr + 5) + 9 * j))).card ≤ M₀) := by
          intro b hb
          have ⟨hbz, hne⟩ := Finset.mem_filter.mp hb
          have hltM0 := bad_win9_count_lt_of_cos_prod_gt_w274 A₀ B_eff R_pow v M₀ c_odd b z ε δ
            hδ_pos hδ_le4 hM0_pow (Finset.mem_filter.mp hbz).2.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (lt_of_le_of_lt ?_ hltM0)⟩
          refine Finset.card_le_card_of_injOn (fun j => (yr + 5) + 9 * j) ?_ (fun a _ b' _ h => by dsimp at h; omega)
          intro j hj
          have ⟨hjN, hact⟩ := Finset.mem_filter.mp hj
          rw [Finset.mem_range] at hjN
          have hy_Ico : (yr + 5) + 9 * j ∈ Finset.Ico yr yend := by
            rw [Finset.mem_Ico]; dsimp only [yend, J₀]; omega
          have hbad : isBadPhase (phaseAt R_pow v c_odd b z ((yr + 5) + 9 * j)) δ := by
            by_contra hnb
            exact hne ⟨(yr + 5) + 9 * j, Finset.mem_filter.mpr ⟨hy_Ico, hact, hnb⟩⟩
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := hyAt_ge_A0 r; dsimp only; omega,
            by dsimp only [yend, J₀] at hy_Ico ⊢; omega⟩, hact, hbad⟩)
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_few fun _ _ _ => doobW_nonneg_w274 _ _) ?_
        have hfew := doobW_few_active_blocks_le_w274 (B_end := B_eff + 4) x₀ N_blk (yr + 5) M₀ (by have := hyAt_ge_A0 r; omega)
          (by dsimp only [yend, J₀] at hyend_le_Beff; omega)
        exact le_trans hfew (mul_le_mul_of_nonneg_right hNblk_pow hdoob_pos.le)
      -- Hence `B_good := B_z.filter (fun b => (GoodSet b).Nonempty)` has mass `≥ (3 * ε / 8) * doobH`.
      set B_good := B_z.filter (fun b => (GoodSet b).Nonempty)
      have hBgood_mass : (3 * ε / 8) * doobH B_end x₀ ≤ ∑ b ∈ B_good, doobW x₀ b := by
        have hsp := (Finset.sum_filter_add_sum_filter_not B_z (fun b => (GoodSet b).Nonempty) (doobW x₀)).symm
        linarith
      -- Pair map `pairOf b := (τ, countLe b τ)` into `P_set := Ico yr yend ×ˢ range (yend + 1)` of size `Nr`.
      let tauOf : (Fin B_end → Bool) → ℕ := fun b =>
        if hne : (GoodSet b).Nonempty then (GoodSet b).min' hne else yr
      let pairOf : (Fin B_end → Bool) → ℕ × ℕ := fun b => (tauOf b, countLe b (tauOf b))
      set P_set : Finset (ℕ × ℕ) := Finset.Ico yr yend ×ˢ Finset.range (yend + 1)
      have hP_card : P_set.card = Nr := by
        dsimp only [P_set, Nr]; rw [Finset.card_product, Nat.card_Ico, Finset.card_range]
        congr 1; omega
      have hmaps_P : ∀ b ∈ B_good, pairOf b ∈ P_set := by
        intro b hb
        have hne := (Finset.mem_filter.mp hb).2
        have hmem := (Finset.mem_filter.mp (Finset.min'_mem (GoodSet b) hne)).1
        have htau : tauOf b = (GoodSet b).min' hne := dite_eq_left hne
        rw [Finset.mem_Ico] at hmem
        refine Finset.mem_product.mpr ⟨by dsimp only [pairOf]; rw [htau]; exact Finset.mem_Ico.mpr hmem, Finset.mem_range.mpr ?_⟩
        have hcle : countLe b (tauOf b) ≤ tauOf b + 1 := by
          unfold countLe
          have hsub : Finset.univ.filter (fun i : Fin B_end => i.val ≤ tauOf b ∧ b i = true) ⊆
              Finset.univ.filter (fun i : Fin B_end => i.val < tauOf b + 1) :=
            fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2.1; omega⟩
          refine le_trans (Finset.card_le_card hsub) ?_
          calc (Finset.univ.filter (fun i : Fin B_end => i.val < tauOf b + 1)).card
              ≤ (Finset.range (tauOf b + 1)).card :=
                Finset.card_le_card_of_injOn Fin.val
                  (fun i hi => Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hi).2))
                  (fun _ _ _ _ h => Fin.ext h)
            _ = tauOf b + 1 := Finset.card_range _
        dsimp only [pairOf]; omega
      -- Heavy pairs `HeavyP`: `ηr * doobH ≤ ∑_{b ∈ B_good, pairOf b = p} doobW x₀ b`.
      set HeavyP : Finset (ℕ × ℕ) := P_set.filter (fun p =>
        ηr * doobH B_end x₀ ≤ ∑ b ∈ B_good.filter (fun b => pairOf b = p), doobW x₀ b)
      set E_r : Finset (Fin B_end → Bool) := B_good.filter (fun b => pairOf b ∈ HeavyP)
      have hEr_mass : (ε / 4) * doobH B_end x₀ ≤ ∑ b ∈ E_r, doobW x₀ b := by
        have hfib := (Finset.sum_fiberwise_of_maps_to (s := B_good) (t := P_set) (g := pairOf)
          hmaps_P (doobW x₀)).symm
        have hfib_Er : ∑ b ∈ E_r, doobW x₀ b =
            ∑ p ∈ HeavyP, ∑ b ∈ B_good.filter (fun b => pairOf b = p), doobW x₀ b := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := E_r) (t := HeavyP) (g := pairOf)
            (fun b hb => (Finset.mem_filter.mp hb).2)]
          refine Finset.sum_congr rfl fun p hp => Finset.sum_congr ?_ fun _ _ => rfl
          ext b; simp only [Finset.mem_filter, E_r]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rwa [h.2]⟩, h.2⟩⟩
        have hlight : ∑ p ∈ P_set.filter (fun p => ¬ (ηr * doobH B_end x₀ ≤
              ∑ b ∈ B_good.filter (fun b => pairOf b = p), doobW x₀ b)),
            ∑ b ∈ B_good.filter (fun b => pairOf b = p), doobW x₀ b ≤
            (ε / 8) * doobH B_end x₀ := by
          calc _ ≤ ∑ _p ∈ P_set.filter (fun p => ¬ (ηr * doobH B_end x₀ ≤
                  ∑ b ∈ B_good.filter (fun b => pairOf b = p), doobW x₀ b)),
                (ηr * doobH B_end x₀) :=
                Finset.sum_le_sum fun p hp => le_of_not_ge (Finset.mem_filter.mp hp).2
            _ ≤ ∑ _p ∈ P_set, (ηr * doobH B_end x₀) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
                  have : 0 < Nr := Nat.mul_pos (by omega) (by omega); positivity
            _ = (Nr : ℝ) * (ηr * doobH B_end x₀) := by rw [Finset.sum_const, hP_card, nsmul_eq_mul]
            _ = (ε / 8) * doobH B_end x₀ := by
                have hNr_pos : (0 : ℝ) < (Nr : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
                dsimp only [ηr]; field_simp [hNr_pos.ne']
        have hsp_P := (Finset.sum_filter_add_sum_filter_not P_set
          (fun p => ηr * doobH B_end x₀ ≤ ∑ b ∈ B_good.filter (fun b => pairOf b = p), doobW x₀ b)
          (fun p => ∑ b ∈ B_good.filter (fun b => pairOf b = p), doobW x₀ b)).symm
        change ∑ p ∈ P_set, _ = ∑ p ∈ HeavyP, _ + _ at hsp_P
        linarith
      -- For every heavy pair `p = (τ, k₀) ∈ HeavyP`, define `r₀(τ, k₀)` and deduce `M_diff ≠ 0 ∧ v_2(M_diff) < YminAt r`!
      let r0Of : ℕ → ℕ → ℤ := fun τ k₀ =>
        (3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) -
          round (((c_odd * (3 : ℤ) ^ k₀ : ℤ) : ℝ) * (z.val : ℝ) / (2 ^ (τ + 3 + R_pow - v) : ℝ)) *
            (2 : ℤ) ^ (τ + 3 + R_pow - v)
      have hheavy_prop : ∀ p ∈ HeavyP,
          let τ := p.1; let k₀ := p.2; let r₀ := r0Of τ k₀
          let M_diff := (3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀
          |(r₀ : ℝ)| / (2 ^ (τ + 3 + R_pow - v) : ℝ) < δ ∧
          M_diff ≠ 0 ∧ M_diff.natAbs.factorization 2 < YminAt r ∧
          τ + 3 + R_pow - v ≤ M_diff.natAbs.factorization 2 := by
        intro p hp
        set τ := p.1; set k₀ := p.2; set r₀ := r0Of τ k₀
        set M_diff := (3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀
        have ⟨hpP, hp_mass⟩ := Finset.mem_filter.mp hp
        have ⟨hτ_Ico, hk0_rng⟩ := Finset.mem_product.mp hpP
        have ⟨hτ_lo, hτ_hi⟩ := Finset.mem_Ico.mp hτ_Ico
        have hk0_le : k₀ ≤ yend := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk0_rng)
        -- `HeavyP` has positive weight, so there exists `b₀ ∈ B_good` with `pairOf b₀ = p`!
        have hne_b : (B_good.filter (fun b => pairOf b = p)).Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty] at hp_mass
          have hNr_pos : (0 : ℝ) < (Nr : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
          have : 0 < ηr * doobH B_end x₀ := by dsimp only [ηr]; positivity
          linarith
        rcases hne_b with ⟨b₀, hb₀⟩
        have ⟨hb₀_g, hp₀⟩ := Finset.mem_filter.mp hb₀
        have hne₀ := (Finset.mem_filter.mp hb₀_g).2
        have hτ₀ : tauOf b₀ = τ := congrArg Prod.fst hp₀
        have hk₀ : countLe b₀ τ = k₀ := by rw [← hτ₀]; exact congrArg Prod.snd hp₀
        have hnbad : ¬ isBadPhase (phaseAt R_pow v c_odd b₀ z τ) δ := by
          have hmem := Finset.min'_mem (GoodSet b₀) hne₀
          have : (GoodSet b₀).min' hne₀ = τ := by rw [← hτ₀]; exact (dite_eq_left hne₀).symm
          rw [this] at hmem; exact (Finset.mem_filter.mp hmem).2.2
        -- Deduce `|r₀| / 2^(τ + 3 + R_pow - v) < δ`!
        have hr0_lt_δ : |(r₀ : ℝ)| / (2 ^ (τ + 3 + R_pow - v) : ℝ) < δ := by
          unfold isBadPhase at hnbad; push Not at hnbad
          rcases hnbad with ⟨n₀, hn₀⟩
          set ph := ((c_odd * (3 : ℤ) ^ k₀ : ℤ) : ℝ) * (z.val : ℝ) / (2 ^ (τ + 3 + R_pow - v) : ℝ)
          have hph_eq : phaseAt R_pow v c_odd b₀ z τ = ph := by unfold phaseAt; rw [hk₀]
          rw [hph_eq] at hn₀
          have hround_eq : round ph = n₀ := by
            have h1 := abs_sub_round ph
            have hdiff : |(n₀ : ℝ) - (round ph : ℝ)| < 1 := by
              have htri := abs_add_le ((n₀ : ℝ) - ph) (ph - (round ph : ℝ))
              rw [show (n₀ : ℝ) - ph + (ph - (round ph : ℝ)) = (n₀ : ℝ) - (round ph : ℝ) by ring,
                abs_sub_comm (n₀ : ℝ) ph] at htri
              linarith
            have hZ : |n₀ - round ph| < 1 := by exact_mod_cast (by push_cast; exact hdiff : |((n₀ - round ph : ℤ) : ℝ)| < 1)
            rw [abs_lt] at hZ; omega
          have hr0_div : |(r₀ : ℝ)| / (2 ^ (τ + 3 + R_pow - v) : ℝ) = |ph - (round ph : ℝ)| := by
            have hrew : (r₀ : ℝ) / (2 ^ (τ + 3 + R_pow - v) : ℝ) = ph - (round ph : ℝ) := by
              dsimp only [r₀, r0Of, ph]; push_cast
              field_simp [(by positivity : (2 : ℝ) ^ (τ + 3 + R_pow - v) ≠ 0)]
            rw [← abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (τ + 3 + R_pow - v)), ← abs_div, hrew]
          rw [hr0_div, hround_eq]; exact hn₀
        have hr0_le_2H : |(r₀ : ℝ)| ≤ (2 : ℝ) ^ Hr := by
          have h1 : |(r₀ : ℝ)| < δ * (2 : ℝ) ^ (τ + 3 + R_pow - v) :=
            (div_lt_iff₀ (by positivity)).mp hr0_lt_δ
          have h2 : (2 : ℝ) ^ (τ + 3 + R_pow - v) ≤ (2 : ℝ) ^ Hr :=
            pow_le_pow_right₀ (by norm_num) (by dsimp only [Hr]; omega)
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (τ + 3 + R_pow - v) := by positivity
          nlinarith
        have hr0_Icc : r₀ ∈ Finset.Icc (-((2 : ℤ) ^ Hr)) ((2 : ℤ) ^ Hr) := by
          rw [Finset.mem_Icc]
          have h1 : |(r₀ : ℝ)| ≤ (((2 : ℤ) ^ Hr : ℤ) : ℝ) := by push_cast; exact hr0_le_2H
          have h2 : |r₀| ≤ (2 : ℤ) ^ Hr := by exact_mod_cast h1
          exact abs_le.mp h2
        have hnot_dvd := hno_case1 r hr k₀ (Finset.mem_range.mpr (by omega)) r₀ hr0_Icc
        have hM_ne : M_diff ≠ 0 := fun h0 => hnot_dvd (by change (2 : ℤ) ^ (E - LAt r) ∣ M_diff; rw [h0]; exact dvd_zero _)
        have hV_lt : M_diff.natAbs.factorization 2 < YminAt r := by
          by_contra hge_Y; push Not at hge_Y
          have hBq_ok : ∀ b ∈ B_good.filter (fun b => pairOf b = p),
              prefSurv x₀ b ∧ k₀ ≤ countLe b yend ∧
              ε / 2 < win9CosProd E B_end A₀ B_eff R_pow v c_odd b z := by
            intro b hb
            have h1 := Finset.mem_filter.mp hb
            have h2 := Finset.mem_filter.mp h1.1
            have h3 := (Finset.mem_filter.mp h2.1).2
            refine ⟨h3.1, ?_, h3.2⟩
            have htb : tauOf b = τ := congrArg Prod.fst h1.2
            have hkb : countLe b τ = k₀ := by rw [← htb]; exact congrArg Prod.snd h1.2
            rw [← hkb]; unfold countLe
            exact Finset.card_le_card fun i hi =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2.1; omega,
                (Finset.mem_filter.mp hi).2.2⟩
          have hkink := (stepKink yr (hyAt_ge_A0 r)).2.2.2 E c_odd z r₀ k₀
            (B_good.filter (fun b => pairOf b = p)) (by have := hyAt_ge_A0 r; omega) hc_odd hk0_le hr0_le_2H
            hBq_ok hp_mass hM_ne hge_Y
          have hle_V : E - LAt r ≤ M_diff.natAbs.factorization 2 := by
            change E - M_diff.natAbs.factorization 2 < LAt r at hkink; omega
          have hdvd : (2 : ℤ) ^ (E - LAt r) ∣ M_diff :=
            dvd_trans (pow_dvd_pow (2 : ℤ) hle_V) (Int.natCast_dvd.mpr (Nat.ordProj_dvd M_diff.natAbs 2))
          exact hnot_dvd hdvd
        have hV_ge : τ + 3 + R_pow - v ≤ M_diff.natAbs.factorization 2 := by
          have h2dvd : (2 : ℤ) ^ (τ + 3 + R_pow - v) ∣ M_diff := by
            refine ⟨round (((c_odd * (3 : ℤ) ^ k₀ : ℤ) : ℝ) * (z.val : ℝ) / (2 ^ (τ + 3 + R_pow - v) : ℝ)), ?_⟩
            dsimp only [M_diff, r₀, r0Of]; ring
          have hnat : 2 ^ (τ + 3 + R_pow - v) ∣ M_diff.natAbs := Int.natCast_dvd.mp (by simpa using h2dvd)
          exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Int.natAbs_ne_zero.mpr hM_ne)).mp hnat
        exact ⟨hr0_lt_δ, hM_ne, hV_lt, hV_ge⟩
      -- Adaptedness of `tauOf` and `pairOf` on `Fin (τ + 4)`!
      have htau_adapted : ∀ b₁ b₂ : Fin B_end → Bool, ∀ τ ∈ Finset.Ico yr yend,
          (GoodSet b₁).Nonempty → tauOf b₁ = τ →
          (∀ i : Fin B_end, i.val < τ + 4 → b₁ i = b₂ i) →
          (GoodSet b₂).Nonempty ∧ tauOf b₂ = τ ∧ countLe b₂ τ = countLe b₁ τ := by
        intro b₁ b₂ τ hτI hne1 htau1 hagree
        have hgood_iff : ∀ y ≤ τ, (y ∈ GoodSet b₁ ↔ y ∈ GoodSet b₂) := fun y hy => by
          simp only [GoodSet, Finset.mem_filter]
          refine and_congr_right fun _ => and_congr
            (isActiveWin9_congr_lt_w274 fun i hi => hagree i (by omega))
            (not_congr ?_)
          have hcle := countLe_congr_lt_w274 (by omega : y < τ + 4) hagree
          unfold phaseAt; rw [hcle]
        have hmem1 : τ ∈ GoodSet b₁ := by
          have : (GoodSet b₁).min' hne1 = τ := by rw [← htau1]; exact (dite_eq_left hne1).symm
          rw [← this]; exact Finset.min'_mem (GoodSet b₁) hne1
        have hmem2 : τ ∈ GoodSet b₂ := (hgood_iff τ le_rfl).mp hmem1
        have hne2 : (GoodSet b₂).Nonempty := ⟨τ, hmem2⟩
        have htau2 : tauOf b₂ = τ := by
          rw [show tauOf b₂ = (GoodSet b₂).min' hne2 from dite_eq_left hne2]
          refine le_antisymm (Finset.min'_le _ τ hmem2) ?_
          set m2 := (GoodSet b₂).min' hne2
          have hm2_le : m2 ≤ τ := Finset.min'_le _ τ hmem2
          have hm2_1 : m2 ∈ GoodSet b₁ := (hgood_iff m2 hm2_le).mpr (Finset.min'_mem _ hne2)
          have h1le := Finset.min'_le _ m2 hm2_1
          have : (GoodSet b₁).min' hne1 = τ := by rw [← htau1]; exact (dite_eq_left hne1).symm
          omega
        exact ⟨hne2, htau2, (countLe_congr_lt_w274 (by omega) hagree).symm⟩
      -- Bound the escape weight in `E_r` (walks with `¬ HasBad r b`) by `(ε/16) * doobH`!
      set NoBad_r : Finset (Fin B_end → Bool) := E_r.filter (fun b => ¬ HasBad r b)
      have hNoBad_le : ∑ b ∈ NoBad_r, doobW x₀ b ≤ (ε / 16) * doobH B_end x₀ := by
        -- Partition `NoBad_r` by `τ = tauOf b ∈ Finset.Ico yr yend`, then by `pre : Fin (τ + 4) → Bool`!
        have hmaps_nb : ∀ b ∈ NoBad_r, tauOf b ∈ Finset.Ico yr yend := fun b hb => by
          have hb_Er := (Finset.mem_filter.mp hb).1
          have hb_H := (Finset.mem_filter.mp hb_Er).2
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hb_H).1).1
        rw [← Finset.sum_fiberwise_of_maps_to (s := NoBad_r) (t := Finset.Ico yr yend) (g := tauOf) hmaps_nb]
        -- Compare against `(1 - rho9)^m` times the sum over pairwise disjoint full fibers `{b : b |_{Fin(τ+4)} = pre}`!
        have hstep_tau : ∀ τ ∈ Finset.Ico yr yend,
            ∑ b ∈ NoBad_r.filter (fun b => tauOf b = τ), doobW x₀ b ≤
            (1 - rho9) ^ m * ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
              (GoodSet b).Nonempty ∧ tauOf b = τ ∧ pairOf b ∈ HeavyP), doobW x₀ b := by
          intro τ hτI
          have ⟨hτ_lo, hτ_hi⟩ := Finset.mem_Ico.mp hτI
          let projT : (Fin B_end → Bool) → (Fin (τ + 4) → Bool) := fun b i => b ⟨i.val, by omega⟩
          rw [← Finset.sum_fiberwise (s := NoBad_r.filter (fun b => tauOf b = τ)) (g := projT),
            ← Finset.sum_fiberwise (s := Finset.univ.filter (fun b : Fin B_end → Bool =>
              (GoodSet b).Nonempty ∧ tauOf b = τ ∧ pairOf b ∈ HeavyP)) (g := projT),
            Finset.mul_sum]
          refine Finset.sum_le_sum fun pre _ => ?_
          by_cases hne_p : (NoBad_r.filter (fun b => tauOf b = τ)).filter (fun b => projT b = pre) |>.Nonempty
          · rcases hne_p with ⟨b₀, hb₀⟩
            have ⟨h1_b0, hproj₀⟩ := Finset.mem_filter.mp hb₀
            have ⟨hb₀_nb, htau₀⟩ := Finset.mem_filter.mp h1_b0
            have hb₀_Er := (Finset.mem_filter.mp hb₀_nb).1
            have hb₀_g := (Finset.mem_filter.mp hb₀_Er).1
            have hne₀ := (Finset.mem_filter.mp hb₀_g).2
            have hp_heavy : pairOf b₀ ∈ HeavyP := (Finset.mem_filter.mp hb₀_Er).2
            set k₀ := countLe b₀ τ
            have hp_eq : pairOf b₀ = (τ, k₀) := Prod.ext htau₀ (by dsimp only [pairOf, k₀]; rw [htau₀])
            rw [hp_eq] at hp_heavy
            have ⟨hr0_lt_δ, hM_ne, hV_lt, hV_ge⟩ := hheavy_prop (τ, k₀) hp_heavy
            set Vstar := ((3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r0Of τ k₀).natAbs.factorization 2
            set Ystar := Vstar + v - 3 - R_pow
            have hY_ge_τ : τ ≤ Ystar := by dsimp only [Ystar]; omega
            have hV_eq : Vstar = Ystar + 3 + R_pow - v := by
              have := hyAt_ge_A0 r; dsimp only [Ystar]; omega
            have hY_9m_lt : Ystar + 9 * m < yAt (r + 1) := by
              have := hYmin_next r; dsimp only [Ystar]; omega
            have hY_end : Ystar + 9 * m + 4 ≤ B_end := by
              have h1 := hyAt_mono (r + 1) K (by omega)
              dsimp only [B_end, B_eff, E_small] at hE_lt ⊢; omega
            have hact₀ : isActiveWin9 b₀ τ := by
              have hmem := Finset.min'_mem (GoodSet b₀) hne₀
              have : (GoodSet b₀).min' hne₀ = τ := by rw [← htau₀]; exact (dite_eq_left hne₀).symm
              rw [this] at hmem; exact (Finset.mem_filter.mp hmem).2.1
            have hsuf1 : pre ⟨τ + 1, by omega⟩ ≠ pre ⟨τ + 2, by omega⟩ := by
              rw [← hproj₀]; exact hact₀.2.2.2.2.2.2.2.2.1
            have hsuf2 : pre ⟨τ + 3, by omega⟩ = true := by
              rw [← hproj₀]; exact hact₀.2.2.2.2.2.2.2.2.2
            have hk0_pre : (Finset.univ.filter (fun i : Fin (τ + 4) => i.val ≤ τ ∧ pre i = true)).card = k₀ := by
              dsimp only [k₀]; unfold countLe
              refine Finset.card_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_
              · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
                rw [← hproj₀] at h2; exact h2
              · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
                refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩, Fin.ext rfl⟩
                rw [← hproj₀]; exact h2
            -- Apply Theorem 2 (`theorem_unified_stopping_time_zero_escape`)!
            have hesc2 := theorem_unified_stopping_time_zero_escape E R_pow v m τ Ystar x₀ c_odd (r0Of τ k₀) z
              hm1 (by have := hyAt_ge_A0 r; omega) hY_ge_τ hY_end pre hsuf1 hsuf2 hr0_lt_δ
              (by rwa [hk0_pre]) (by rw [hk0_pre]; exact hV_eq)
            -- Match LHS (subset) and RHS (exact equality by adaptedness!).
            have heq_rhs : (Finset.univ.filter (fun b : Fin B_end → Bool =>
                  (GoodSet b).Nonempty ∧ tauOf b = τ ∧ pairOf b ∈ HeavyP)).filter (fun b => projT b = pre) =
                Finset.univ.filter (fun b : Fin B_end → Bool => ∀ i : Fin (τ + 4), b ⟨i.val, by omega⟩ = pre i) := by
              ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨_, hp⟩ i; exact congrFun hp i
              · intro hpi
                have hagree : ∀ i : Fin B_end, i.val < τ + 4 → b₀ i = b i := fun i hi => by
                  have h1 : b₀ i = pre ⟨i.val, hi⟩ := by rw [← hproj₀]
                  rw [h1, hpi ⟨i.val, hi⟩]
                have ⟨hne_b, htau_b, hcnt_b⟩ := htau_adapted b₀ b τ hτI hne₀ htau₀ hagree
                refine ⟨⟨hne_b, htau_b, ?_⟩, funext hpi⟩
                have hpb_eq : pairOf b = (τ, k₀) := Prod.ext htau_b (by dsimp only [pairOf]; rw [htau_b, hcnt_b])
                rwa [hpb_eq]
            rw [heq_rhs]
            have hfilter_eq : (NoBad_r.filter (fun b => tauOf b = τ)).filter (fun b => projT b = pre) =
                Finset.univ.filter (fun b : Fin B_end → Bool =>
                  b ∈ NoBad_r ∧ tauOf b = τ ∧ projT b = pre) := by
              ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
            rw [hfilter_eq]
            refine le_trans (doobW_filter_mono_w274 x₀ fun b hb => ?_) hesc2
            have hno_b : ¬ HasBad r b := (Finset.mem_filter.mp hb.1).2
            refine ⟨fun i => congrFun hb.2.2 i, fun y hy ha hbad => ?_⟩
            have ⟨hy1, hy2⟩ := Finset.mem_Ioc.mp hy
            exact hno_b ⟨y, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ha, hbad⟩
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne_p, Finset.sum_empty]
            exact mul_nonneg (pow_nonneg (by linarith) m) (Finset.sum_nonneg fun _ _ => doobW_nonneg_w274 _ _)
        refine le_trans (Finset.sum_le_sum hstep_tau) ?_
        rw [← Finset.mul_sum]
        have htot_le : ∑ τ ∈ Finset.Ico yr yend,
              ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
                (GoodSet b).Nonempty ∧ tauOf b = τ ∧ pairOf b ∈ HeavyP), doobW x₀ b ≤ doobH B_end x₀ := by
          set AllH := Finset.univ.filter (fun b : Fin B_end → Bool =>
            (GoodSet b).Nonempty ∧ pairOf b ∈ HeavyP)
          have hrew : ∑ τ ∈ Finset.Ico yr yend,
                ∑ b ∈ Finset.univ.filter (fun b : Fin B_end → Bool =>
                  (GoodSet b).Nonempty ∧ tauOf b = τ ∧ pairOf b ∈ HeavyP), doobW x₀ b =
              ∑ b ∈ AllH, doobW x₀ b := by
            rw [← Finset.sum_fiberwise_of_maps_to (s := AllH) (t := Finset.Ico yr yend) (g := tauOf)
              (fun b hb => (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).2.2).1).1)]
            refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr ?_ fun _ _ => rfl
            ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, AllH]; tauto
          rw [hrew, doobH_eq_sum_w274]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => doobW_nonneg_w274 _ _
        calc (1 - rho9) ^ m * _ ≤ (1 - rho9) ^ m * doobH B_end x₀ :=
              mul_le_mul_of_nonneg_left htot_le (pow_nonneg (by linarith) m)
          _ ≤ (ε / 16) * doobH B_end x₀ := mul_le_mul_of_nonneg_right hm_esc hdoob_pos.le
      -- Subtract `NoBad_r` from `E_r`: remaining walks are in `B_z` and satisfy `HasBad r b`!
      have hhas_bad : (3 * ε / 16) * doobH B_end x₀ ≤
          ∑ b ∈ E_r.filter (fun b => HasBad r b), doobW x₀ b := by
        have hsp := (Finset.sum_filter_add_sum_filter_not E_r (fun b => HasBad r b) (doobW x₀)).symm
        change ∑ b ∈ E_r, doobW x₀ b = ∑ b ∈ E_r.filter (fun b => HasBad r b), doobW x₀ b + ∑ b ∈ NoBad_r, doobW x₀ b at hsp
        linarith
      have hsub_Bz : E_r.filter (fun b => HasBad r b) ⊆ B_z.filter (fun b => HasBad r b) := fun b hb => by
        have ⟨h1, h2⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1, h2⟩
      have hle_Bz : ∑ b ∈ E_r.filter (fun b => HasBad r b), doobW x₀ b ≤
          ∑ b ∈ B_z.filter (fun b => HasBad r b), doobW x₀ b :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_Bz fun _ _ _ => doobW_nonneg_w274 _ _
      have hstrict : (ε / 8) * doobH B_end x₀ < (3 * ε / 16) * doobH B_end x₀ := by
        nlinarith [mul_pos hε_pos hdoob_pos]
      linarith
    -- Sum over `r ∈ Finset.range K`: LHS `> K * (ε/8) * doobH > M₀ * doobH`, RHS `≤ M₀ * doobH` → contradiction!
    have hlhs_gt : (M₀ : ℝ) * doobH B_end x₀ <
        ∑ r ∈ Finset.range K, ∑ b ∈ B_z.filter (fun b => HasBad r b), doobW x₀ b := by
      have h1 : ∑ _r ∈ Finset.range K, (ε / 8) * doobH B_end x₀ <
          ∑ r ∈ Finset.range K, ∑ b ∈ B_z.filter (fun b => HasBad r b), doobW x₀ b :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by dsimp only [K]; omega)) hbad_int_mass
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc] at h1
      have h2 : (M₀ : ℝ) * doobH B_end x₀ < (K : ℝ) * (ε / 8) * doobH B_end x₀ :=
        mul_lt_mul_of_pos_right hK_gt hdoob_pos
      linarith
    have hrhs_le : ∑ r ∈ Finset.range K, ∑ b ∈ B_z.filter (fun b => HasBad r b), doobW x₀ b ≤
        (M₀ : ℝ) * doobH B_end x₀ := by
      have hswap : ∑ r ∈ Finset.range K, ∑ b ∈ B_z.filter (fun b => HasBad r b), doobW x₀ b =
          ∑ b ∈ B_z, (((Finset.range K).filter (fun r => HasBad r b)).card : ℝ) * doobW x₀ b := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      have hcnt_le_M0 : ∀ b ∈ B_z,
          ((Finset.range K).filter (fun r => HasBad r b)).card ≤ M₀ := by
        intro b hb
        have hlt := bad_win9_count_lt_of_cos_prod_gt_w274 A₀ B_eff R_pow v M₀ c_odd b z ε δ
          hδ_pos hδ_le4 hM0_pow (Finset.mem_filter.mp hb).2.2
        refine le_of_lt (lt_of_le_of_lt ?_ hlt)
        -- Pick one witness `y_r ∈ Ioo (yAt r) (yAt (r + 1))` per `r`: strictly increasing, hence injective!
        let pickY : ℕ → ℕ := fun r =>
          if h : HasBad r b then Classical.choose h else 0
        refine Finset.card_le_card_of_injOn pickY ?_ ?_
        · intro r hr
          have ⟨hrK, hex⟩ := Finset.mem_filter.mp hr
          have hrK' := Finset.mem_range.mp hrK
          have hspec := Classical.choose_spec hex
          rw [Finset.mem_coe, show pickY r = Classical.choose hex from dite_eq_left hex]
          have ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hspec.1
          have h1 := hyAt_ge_A0 r
          have h2 := hyAt_mono (r + 1) K (by omega)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp only [B_eff, E_small] at hE_lt ⊢; omega⟩, hspec.2⟩
        · intro r₁ hr₁ r₂ hr₂ heq
          have hex1 := (Finset.mem_filter.mp hr₁).2
          have hex2 := (Finset.mem_filter.mp hr₂).2
          rw [show pickY r₁ = Classical.choose hex1 from dite_eq_left hex1,
            show pickY r₂ = Classical.choose hex2 from dite_eq_left hex2] at heq
          have ⟨hl1, hh1⟩ := Finset.mem_Ioo.mp (Classical.choose_spec hex1).1
          have ⟨hl2, hh2⟩ := Finset.mem_Ioo.mp (Classical.choose_spec hex2).1
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt' | hgt'
          · have hm := hyAt_mono (r₁ + 1) r₂ (by omega); omega
          · have hm := hyAt_mono (r₂ + 1) r₁ (by omega); omega
      calc _ ≤ ∑ b ∈ B_z, (M₀ : ℝ) * doobW x₀ b :=
            Finset.sum_le_sum fun b hb =>
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt_le_M0 b hb) (doobW_nonneg_w274 _ _)
        _ = (M₀ : ℝ) * ∑ b ∈ B_z, doobW x₀ b := (Finset.mul_sum ..).symm
        _ ≤ (M₀ : ℝ) * doobH B_end x₀ := by
            rw [doobH_eq_sum_w274]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => doobW_nonneg_w274 _ _)
              (by positivity)
    linarith
  -- Step 5: Count Case 1 residues `z ∈ oddCoset E 1 1` explicitly: `≤ C_case1`!
  have hfiber_le : ∀ (r k₀ : ℕ) (r₀ : ℤ),
      ((oddCoset E 1 1).filter (fun z =>
        ((2 : ℤ) ^ (E - LAt r)) ∣ ((3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀))).card ≤ 2 ^ (LAt r) := by
    intro r k₀ r₀
    set S_sol := (oddCoset E 1 1).filter (fun z =>
      ((2 : ℤ) ^ (E - LAt r)) ∣ ((3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀))
    by_cases hne : S_sol.Nonempty
    · rcases hne with ⟨z₀, hz₀⟩
      have hdvd₀ := (Finset.mem_filter.mp hz₀).2
      have hcong : ∀ z ∈ S_sol, (2 ^ (E - LAt r)) ∣ (z.val + 2 ^ E - z₀.val) := by
        intro z hz
        have hdvd := (Finset.mem_filter.mp hz).2
        have hdiff : ((2 : ℤ) ^ (E - LAt r)) ∣ ((3 : ℤ) ^ k₀ * c_odd * ((z.val : ℤ) - (z₀.val : ℤ))) := by
          have hsub := dvd_sub hdvd hdvd₀
          convert hsub using 1; ring
        have hodd_c : Odd ((3 : ℤ) ^ k₀ * c_odd) := (Odd.pow ⟨1, by norm_num⟩).mul hc_odd
        have hcop : IsCoprime ((2 : ℤ) ^ (E - LAt r)) ((3 : ℤ) ^ k₀ * c_odd) := by
          refine IsCoprime.pow_left (Int.isCoprime_iff_gcd_eq_one.mpr ?_)
          have hoddN : Odd (((3 : ℤ) ^ k₀ * c_odd).natAbs) := by
            rcases hodd_c with ⟨q, hq⟩; rw [Nat.odd_iff]; omega
          simpa [Int.gcd] using Nat.coprime_two_left.mpr hoddN
        have hzdvd : ((2 : ℤ) ^ (E - LAt r)) ∣ ((z.val : ℤ) - (z₀.val : ℤ)) :=
          hcop.dvd_of_dvd_mul_left hdiff
        have h2E_dvd : ((2 : ℤ) ^ (E - LAt r)) ∣ (2 : ℤ) ^ E := pow_dvd_pow (2 : ℤ) (Nat.sub_le E (LAt r))
        have hadd_dvd : ((2 : ℤ) ^ (E - LAt r)) ∣ (((z.val + 2 ^ E - z₀.val : ℕ) : ℤ)) := by
          have hlt0 : z₀.val < 2 ^ E := ZMod.val_lt z₀
          have heq : (((z.val + 2 ^ E - z₀.val : ℕ) : ℤ)) = ((z.val : ℤ) - (z₀.val : ℤ)) + (2 : ℤ) ^ E := by
            rw [Nat.cast_sub (by omega : z₀.val ≤ z.val + 2 ^ E), Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; ring
          rw [heq]; exact dvd_add hzdvd h2E_dvd
        exact Int.natCast_dvd_natCast.mp (by simpa using hadd_dvd)
      -- Map `z ↦ z.val / 2^(E - LAt r)` into `Finset.range (2 ^ LAt r)` (injective since `z.val % 2^(E - LAt r)` is fixed!).
      have hmod_eq : ∀ z ∈ S_sol, z.val % (2 ^ (E - LAt r)) = z₀.val % (2 ^ (E - LAt r)) := by
        intro z hz
        have hlt0 : z₀.val < 2 ^ E := ZMod.val_lt z₀
        have hd := hcong z hz
        rcases hd with ⟨q, hq⟩
        have h2Ed : (2 ^ (E - LAt r)) ∣ 2 ^ E := pow_dvd_pow 2 (Nat.sub_le E (LAt r))
        rcases h2Ed with ⟨mE, hmE⟩
        have hEq : z.val + 2 ^ E = z₀.val + 2 ^ (E - LAt r) * q := by omega
        have h1 := congrArg (· % 2 ^ (E - LAt r)) hEq
        have hmod_l : (z.val + 2 ^ E) % 2 ^ (E - LAt r) = z.val % 2 ^ (E - LAt r) := by
          have : ∀ a : ℕ, (a + 2 ^ E) % 2 ^ (E - LAt r) = a % 2 ^ (E - LAt r) := fun a => by
            rw [hmE, Nat.add_mul_mod_self_left]
          exact this z.val
        rw [hmod_l, Nat.add_mul_mod_self_left] at h1
        exact h1
      have hL_le : 2 ^ E ≤ 2 ^ (E - LAt r) * 2 ^ (LAt r) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      refine le_trans (Finset.card_le_card_of_injOn (fun z => z.val / 2 ^ (E - LAt r)) ?_ ?_) (by rw [Finset.card_range])
      · intro z _
        rw [Finset.mem_coe, Finset.mem_range]
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le (ZMod.val_lt z) hL_le)
      · intro z₁ hz₁ z₂ hz₂ hdiv
        dsimp only at hdiv
        have h1 := Nat.div_add_mod z₁.val (2 ^ (E - LAt r))
        have h2 := Nat.div_add_mod z₂.val (2 ^ (E - LAt r))
        have hm1 := hmod_eq z₁ hz₁; have hm2 := hmod_eq z₂ hz₂
        have hval_eq : z₁.val = z₂.val := by rw [← h1, ← h2, hdiv, hm1, hm2]
        exact (ZMod.val_injective (2 ^ E)) hval_eq
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hBad_sub : BadZ ⊆ (Finset.range K).biUnion (fun r =>
      (Finset.range (yAt r + J₀ + 1)).biUnion (fun k₀ =>
        (Finset.Icc (-((2 : ℤ) ^ ((yAt r + J₀) + 3 + R_pow))) ((2 : ℤ) ^ ((yAt r + J₀) + 3 + R_pow))).biUnion (fun r₀ =>
          (oddCoset E 1 1).filter (fun z =>
            ((2 : ℤ) ^ (E - LAt r)) ∣ ((3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀))))) := by
    intro z hz
    obtain ⟨r, hr, k₀, hk₀, r₀, hr₀, hdvd⟩ := hcase1 z hz
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_biUnion.mpr ⟨k₀, hk₀,
      Finset.mem_biUnion.mpr ⟨r₀, hr₀, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hdvd⟩⟩⟩⟩
  calc BadZ.card ≤ _ := Finset.card_le_card hBad_sub
    _ ≤ ∑ r ∈ Finset.range K,
          ∑ k₀ ∈ Finset.range (yAt r + J₀ + 1),
            ∑ r₀ ∈ Finset.Icc (-((2 : ℤ) ^ ((yAt r + J₀) + 3 + R_pow))) ((2 : ℤ) ^ ((yAt r + J₀) + 3 + R_pow)),
              ((oddCoset E 1 1).filter (fun z =>
                ((2 : ℤ) ^ (E - LAt r)) ∣ ((3 : ℤ) ^ k₀ * c_odd * (z.val : ℤ) - r₀))).card := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun r _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun k₀ _ => Finset.card_biUnion_le)
    _ ≤ ∑ r ∈ Finset.range K,
          ∑ _k₀ ∈ Finset.range (yAt r + J₀ + 1),
            ∑ _r₀ ∈ Finset.Icc (-((2 : ℤ) ^ ((yAt r + J₀) + 3 + R_pow))) ((2 : ℤ) ^ ((yAt r + J₀) + 3 + R_pow)),
              2 ^ (LAt r) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun k₀ _ => Finset.sum_le_sum fun r₀ _ => hfiber_le r k₀ r₀
    _ = C_case1 := by
        dsimp only [C_case1]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_const, Finset.card_range, Finset.sum_const, Int.card_Icc]
        simp only [smul_eq_mul]
        have hIcc : (((2 : ℤ) ^ (yAt r + J₀ + 3 + R_pow) + 1 - -((2 : ℤ) ^ (yAt r + J₀ + 3 + R_pow))).toNat) =
            2 * 2 ^ (yAt r + J₀ + 3 + R_pow) + 1 := by
          have hcast : ((2 * 2 ^ (yAt r + J₀ + 3 + R_pow) + 1 : ℕ) : ℤ) =
              (2 : ℤ) ^ (yAt r + J₀ + 3 + R_pow) + 1 - -((2 : ℤ) ^ (yAt r + J₀ + 3 + R_pow)) := by
            push_cast; ring
          rw [← hcast, Int.toNat_natCast]
        rw [hIcc]; ring

/-! ### Part 1E: Unconditional `O_{ε₀, R}(1)` Super-Exponential Window Collapse &
### Global `O_{ε₀, R}(log₂* N)` Collapse on `Wave269.TV_R_E1L` (Wave 273B Theorem 3.1) -/

/-- Exact binary iterated logarithm `log2Star N`: `log2Star 0 = log2Star 1 = 0`,
`log2Star (n + 2) = 1 + log2Star (Nat.log 2 (n + 2))`. -/
def log2Star : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + log2Star (Nat.log 2 (n + 2))
termination_by n => n
decreasing_by
  exact Nat.log_lt_self 2 (by omega)

/-- Binary power tower `tow2 0 = 1`, `tow2 (j + 1) = 2 ^ (tow2 j)`. -/
def tow2 : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 ^ tow2 j

private lemma log2Star_pos_of_ge_two_w274 (N : ℕ) (hN : 2 ≤ N) : 1 ≤ log2Star N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [log2Star]; omega

private lemma lt_tow2_log2Star_succ_w274 (N : ℕ) : N < tow2 (log2Star N + 1) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    match N with
    | 0 => simp [log2Star, tow2]
    | 1 => simp [log2Star, tow2]
    | n + 2 =>
      rw [log2Star]
      set m := Nat.log 2 (n + 2)
      have hm_lt : m < n + 2 := Nat.log_lt_self 2 (by omega)
      have hih : m < tow2 (log2Star m + 1) := ih m hm_lt
      have hlt_pow : n + 2 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
      have hpow_le : 2 ^ (m + 1) ≤ 2 ^ tow2 (log2Star m + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hrew : tow2 (1 + log2Star m + 1) = 2 ^ tow2 (log2Star m + 1) := by
        rw [show 1 + log2Star m + 1 = (log2Star m + 1) + 1 by omega]; rfl
      rw [hrew]; exact lt_of_lt_of_le hlt_pow hpow_le

private lemma two_pow_le_superExpTowerStep_two_w274 (x : ℕ) (hx : 40 ≤ x) :
    2 ^ x ≤ Collatz.Wave273.superExpTowerStep (Collatz.Wave273.superExpTowerStep x) := by
  have h15k : ∀ k : ℕ, 10 ≤ k → 15 * k ≤ 2 ^ k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ihk =>
      by_cases h10 : k < 10
      · have hk9 : k = 9 := by omega
        subst hk9; norm_num
      · have h1 := ihk (by omega)
        rw [pow_succ']; omega
  have h3x : 3 * x ≤ 2 ^ (x / 4) := by
    have hk : 10 ≤ x / 4 := by omega
    have h1 := h15k (x / 4) hk
    omega
  have hx_le : x ≤ Collatz.Wave273.superExpTowerStep x / 4 := by
    unfold Collatz.Wave273.superExpTowerStep; omega
  calc 2 ^ x ≤ 2 ^ (Collatz.Wave273.superExpTowerStep x / 4) :=
        Nat.pow_le_pow_right (by norm_num) hx_le
    _ ≤ Collatz.Wave273.superExpTowerStep x + 2 ^ (Collatz.Wave273.superExpTowerStep x / 4) :=
        Nat.le_add_left _ _
    _ = Collatz.Wave273.superExpTowerStep (Collatz.Wave273.superExpTowerStep x) := rfl

private lemma tow2_le_superExpTowerStep_iter_w274 (M₀ : ℕ) (hM₀ : 40 ≤ M₀) :
    ∀ j : ℕ, tow2 j ≤ Collatz.Wave273.superExpTowerStep^[2 * j] M₀ := by
  have hmono : ∀ a b : ℕ, a ≤ b → Collatz.Wave273.superExpTowerStep a ≤ Collatz.Wave273.superExpTowerStep b := by
    intro a b hab; unfold Collatz.Wave273.superExpTowerStep
    exact Nat.add_le_add hab (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right hab))
  have hge_M0 : ∀ k : ℕ, M₀ ≤ Collatz.Wave273.superExpTowerStep^[k] M₀ := by
    intro k; induction k with
    | zero => simp
    | succ k ihk =>
      rw [Function.iterate_succ_apply']
      exact le_trans ihk (Nat.le_add_right _ _)
  intro j; induction j with
  | zero => simp [tow2]; omega
  | succ j ih =>
    rw [tow2, show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc 2 ^ tow2 j ≤ 2 ^ (Collatz.Wave273.superExpTowerStep^[2 * j] M₀) :=
          Nat.pow_le_pow_right (by norm_num) ih
      _ ≤ Collatz.Wave273.superExpTowerStep (Collatz.Wave273.superExpTowerStep (Collatz.Wave273.superExpTowerStep^[2 * j] M₀)) :=
          two_pow_le_superExpTowerStep_two_w274 _ (le_trans hM₀ (hge_M0 (2 * j)))

private lemma eTorus_add_w274 (x y : ℝ) : eTorus (x + y) = eTorus x * eTorus y := by
  unfold eTorus; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma eTorus_zero_w274 : eTorus 0 = 1 := by
  unfold eTorus; simp

private lemma eTorus_int_w274 (n : ℤ) : eTorus (n : ℝ) = 1 := by
  unfold eTorus
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) = (n : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma eTorus_norm_w274 (x : ℝ) : ‖eTorus x‖ = 1 := by
  unfold eTorus
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_one_add_eTorus_div_two_w274 (θ : ℝ) :
    ‖(1 + eTorus θ) / 2‖ = |Real.cos (Real.pi * θ)| := by
  have hfac : (1 + eTorus θ) / 2 =
      Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) * ((Real.cos (Real.pi * θ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]; unfold eTorus
    have h1 : Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((Real.pi * θ : ℝ) : ℂ)) * Complex.I) = 1 := by
      rw [← Complex.exp_add, show (((Real.pi * θ : ℝ) : ℂ) * Complex.I) + (-(((Real.pi * θ : ℝ) : ℂ)) * Complex.I) = 0 by ring,
        Complex.exp_zero]
    rw [mul_div_assoc', mul_add, h1, h2]; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma TV_R_E1L_le_sum_char_w274 (R L : ℕ) (_hR : 1 ≤ R) (hne : (E1_set L).Nonempty) :
    TV_R_E1L R L ≤ (1 / 2 : ℝ) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
      ‖(1 / ((E1_set L).card : ℂ)) *
        ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ := by
  have h2R_pos : 0 < 2 ^ R := by positivity
  have : NeZero (2 ^ R) := ⟨h2R_pos.ne'⟩
  have hcard_pos : (0 : ℝ) < ((E1_set L).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have h2RC_ne : (2 ^ R : ℂ) ≠ 0 := pow_ne_zero R two_ne_zero
  have horth : ∀ (m : ℕ) (r : ZMod (2 ^ R)),
      ((1 / (2 ^ R : ℂ)) * ∑ a ∈ Finset.range (2 ^ R),
        eTorus ((a : ℝ) * ((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ))) =
      if (m : ZMod (2 ^ R)) = r then (1 : ℂ) else 0 := by
    intro m r
    set ζ : ℂ := eTorus (((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ))
    have hpow : ∀ a : ℕ, eTorus ((a : ℝ) * ((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ)) = ζ ^ a := by
      intro a; dsimp only [ζ]; unfold eTorus; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hpow]
    by_cases hmr : (m : ZMod (2 ^ R)) = r
    · rw [ite_eq_left hmr]
      have hdiv : ((2 ^ R : ℕ) : ℤ) ∣ ((m : ℤ) - (r.val : ℤ)) := by
        have h1 : (m : ZMod (2 ^ R)) = (r.val : ZMod (2 ^ R)) := by
          simpa [ZMod.natCast_zmod_val] using hmr
        have h2 : (((m : ℤ) - (r.val : ℤ) : ℤ) : ZMod (2 ^ R)) = 0 := by
          push_cast; exact sub_eq_zero.mpr h1
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
      obtain ⟨k, hk⟩ := hdiv
      have hζ1 : ζ = 1 := by
        dsimp only [ζ]
        have hq : ((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) = (k : ℝ) := by
          have hkR : (m : ℝ) - (r.val : ℝ) = (2 ^ R : ℝ) * (k : ℝ) := by exact_mod_cast hk
          rw [hkR, mul_div_cancel_left₀ _ (by positivity)]
        rw [hq]; exact eTorus_int_w274 k
      simp [hζ1, h2RC_ne]
    · rw [ite_eq_right hmr]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1; apply hmr
        dsimp only [ζ, eTorus] at h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hkR : ((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) = (k : ℝ) := by
          have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
            refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
            exact_mod_cast Real.pi_ne_zero
          have heqC : ((((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
            apply mul_left_cancel₀ h2piI
            calc 2 * (Real.pi : ℂ) * Complex.I * ((((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) : ℝ) : ℂ)
                = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
              _ = _ := by push_cast; ring
          exact_mod_cast heqC
        have hdvd : ((2 ^ R : ℕ) : ℤ) ∣ ((m : ℤ) - (r.val : ℤ)) := by
          refine ⟨k, ?_⟩
          have hR : (m : ℝ) - (r.val : ℝ) = (2 ^ R : ℝ) * (k : ℝ) := by
            have := (div_eq_iff (by positivity : (2 ^ R : ℝ) ≠ 0)).mp hkR; linarith
          exact_mod_cast hR
        have h0 : (((m : ℤ) - (r.val : ℤ) : ℤ) : ZMod (2 ^ R)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
        push_cast at h0
        have := sub_eq_zero.mp h0
        simpa [ZMod.natCast_zmod_val] using this
      have hζ_pow : ζ ^ (2 ^ R) = 1 := by
        dsimp only [ζ]; unfold eTorus; rw [← Complex.exp_nat_mul]
        have harg : (2 ^ R : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * ((((m : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ) : ℝ) : ℂ)) =
            (((m : ℤ) - (r.val : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast; field_simp [h2RC_ne]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div, mul_zero]
  have hpoint : ∀ r : ZMod (2 ^ R),
      |(((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
        ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ)| ≤
      (1 / (2 ^ R : ℝ)) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
        ‖(1 / ((E1_set L).card : ℂ)) *
          ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ := by
    intro r
    have hCeq : ((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
          ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ) : ℂ) =
        (1 / (2 ^ R : ℂ)) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
          eTorus (-((a : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
            ((1 / ((E1_set L).card : ℂ)) *
              ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) := by
      have hcard_sum : (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℂ) =
          ∑ Z ∈ E1_set L, if (y0Terras Z : ZMod (2 ^ R)) = r then (1 : ℂ) else 0 := by
        rw [Finset.sum_boole]
      have h1 : (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℂ) /
            ((E1_set L).card : ℂ) =
          (1 / (2 ^ R : ℂ)) * ∑ a ∈ Finset.range (2 ^ R),
            eTorus (-((a : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
              ((1 / ((E1_set L).card : ℂ)) *
                ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) := by
        rw [hcard_sum, div_eq_mul_inv, mul_comm, ← one_div]
        simp_rw [← horth _ r, ← Finset.mul_sum]
        rw [Finset.sum_comm, mul_left_comm, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Z _ => ?_
        have hsplit : eTorus ((a : ℝ) * ((y0Terras Z : ℝ) - (r.val : ℝ)) / (2 ^ R : ℝ)) =
            eTorus (-((a : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
            eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)) := by
          rw [← eTorus_add_w274]; congr 1; ring
        rw [hsplit]; ring
      have hsplit_range : Finset.range (2 ^ R) = insert 0 (Finset.Ico (1 : ℕ) (2 ^ R)) := by
        ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit_range, Finset.sum_insert (by simp)] at h1
      have ha0 : eTorus (-(((0 : ℕ) : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
          ((1 / ((E1_set L).card : ℂ)) *
            ∑ Z ∈ E1_set L, eTorus (((0 : ℕ) : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) = 1 := by
        simp [eTorus_zero_w274, (by exact_mod_cast hcard_pos.ne' : ((E1_set L).card : ℂ) ≠ 0)]
      rw [ha0, mul_add, mul_one] at h1
      have hcast : ((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
            ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ) : ℂ) =
          (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℂ) /
            ((E1_set L).card : ℂ) - 1 / (2 ^ R : ℂ) := by push_cast; rfl
      rw [hcast, h1]; ring
    have hnorm : |(((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
        ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ)| =
        ‖(1 / (2 ^ R : ℂ)) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
          eTorus (-((a : ℝ) * (r.val : ℝ) / (2 ^ R : ℝ))) *
            ((1 / ((E1_set L).card : ℂ)) *
              ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)))‖ := by
      have hcast : (((((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℝ) /
            ((E1_set L).card : ℝ) - 1 / (2 ^ R : ℝ) : ℝ) : ℂ) =
          (((E1_set L).filter (fun Z => (y0Terras Z : ZMod (2 ^ R)) = r)).card : ℂ) /
            ((E1_set L).card : ℂ) - 1 / (2 ^ R : ℂ) := by push_cast; rfl
      push_cast at hCeq
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast, hCeq]
    rw [hnorm, norm_mul, one_div, norm_inv, Complex.norm_pow, Complex.norm_ofNat, ← one_div]
    refine mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)) (by positivity)
    rw [norm_mul, eTorus_norm_w274, one_mul]
  unfold TV_R_E1L
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ r : ZMod (2 ^ R), _ ≤ ∑ _r : ZMod (2 ^ R),
          (1 / (2 ^ R : ℝ)) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
            ‖(1 / ((E1_set L).card : ℂ)) *
              ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ :=
        Finset.sum_le_sum fun r _ => hpoint r
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]

private lemma nat_succ_le_two_mul_four_thirds_pow_w274 (u : ℕ) :
    (u : ℝ) + 1 ≤ 2 * (4 / 3 : ℝ) ^ u := by
  induction u with
  | zero => norm_num
  | succ n ih =>
    rcases n with _ | _ | m
    · norm_num
    · norm_num
    · push_cast at ih ⊢
      have h1 : (m : ℝ) + 1 + 1 + 1 + 1 ≤ (4 / 3 : ℝ) * ((m : ℝ) + 1 + 1 + 1) := by
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
      calc (m : ℝ) + 1 + 1 + 1 + 1 ≤ (4 / 3 : ℝ) * ((m : ℝ) + 1 + 1 + 1) := h1
        _ ≤ (4 / 3 : ℝ) * (2 * (4 / 3 : ℝ) ^ (m + 1 + 1)) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 2 * (4 / 3 : ℝ) ^ (m + 1 + 1 + 1) := by rw [pow_succ']; ring

private lemma EKL_tail_sum_le_w274 (L U : ℕ) (hL : 100 ≤ L) :
    ∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K_star L + U < K),
      ((EKL_set L K).card : ℝ) / ((E1_set L).card : ℝ) ≤ 240 * (4 / 5 : ℝ) ^ (U + 1) := by
  obtain ⟨_, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w274
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (K_star L) L : Set ℕ) (EKL_set L) := by
    intro K₁ _ K₂ _ hne
    show Disjoint (EKL_set L K₁) (EKL_set L K₂)
    rw [Finset.disjoint_left]; intro Z h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  have hcard_E1 : ((E1_set L).card : ℝ) = ∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ) := by
    unfold E1_set; rw [Finset.card_biUnion hdisj]; push_cast; rfl
  rw [hcard_E1]
  have hsub : ((Finset.Icc (K_star L) L).filter (fun K => K_star L + U < K)) =
      (Finset.Icc (U + 1) (L - K_star L)).image (fun u => K_star L + u) := by
    ext K; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨K - K_star L, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hsub, Finset.sum_image (fun u₁ _ u₂ _ h => by omega)]
  have hterm : ∀ u ∈ Finset.Icc (U + 1) (L - K_star L),
      ((EKL_set L (K_star L + u)).card : ℝ) / (∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ)) ≤
      48 * (4 / 5 : ℝ) ^ u := by
    intro u hu
    have hu2 := (Finset.mem_Icc.mp hu).2
    have htail := Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_explicit_ballot_RN_and_geom_K_tail.2 L u hL hu2
    have hbase : 0 ≤ θ_c - 1 := by have := theta_p_q_brackets_w274.1; linarith
    have hpow : (θ_c - 1) ^ u ≤ (3 / 5 : ℝ) ^ u := pow_le_pow_left₀ hbase (by linarith) u
    have hu1 := nat_succ_le_two_mul_four_thirds_pow_w274 u
    calc _ ≤ 24 * ((u : ℝ) + 1) * (θ_c - 1) ^ u := htail
      _ ≤ 24 * (2 * (4 / 3 : ℝ) ^ u) * (3 / 5 : ℝ) ^ u :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu1 (by norm_num)) hpow (by positivity) (by positivity)
      _ = 48 * ((4 / 3 : ℝ) * (3 / 5 : ℝ)) ^ u := by rw [mul_pow]; ring
      _ = 48 * (4 / 5 : ℝ) ^ u := by norm_num
  calc ∑ u ∈ Finset.Icc (U + 1) (L - K_star L), _
      ≤ ∑ u ∈ Finset.Icc (U + 1) (L - K_star L), 48 * (4 / 5 : ℝ) ^ u := Finset.sum_le_sum hterm
    _ = 48 * ∑ u ∈ Finset.Icc (U + 1) (L - K_star L), (4 / 5 : ℝ) ^ u := by rw [Finset.mul_sum]
    _ ≤ 48 * (5 * (4 / 5 : ℝ) ^ (U + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        by_cases hle : U + 1 ≤ L - K_star L
        · set m := L - K_star L - (U + 1) + 1
          have hbij : ∑ u ∈ Finset.Icc (U + 1) (L - K_star L), (4 / 5 : ℝ) ^ u =
              (4 / 5 : ℝ) ^ (U + 1) * ∑ j ∈ Finset.range m, (4 / 5 : ℝ) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun u _ => u - (U + 1)) ?_ ?_ ?_ ?_
            · intro u hu; have ⟨a, b⟩ := Finset.mem_Icc.mp hu; simp only [Finset.mem_range, m]; omega
            · intro u₁ hu₁ u₂ hu₂ h; have ⟨a1, _⟩ := Finset.mem_Icc.mp hu₁
              have ⟨a2, _⟩ := Finset.mem_Icc.mp hu₂; omega
            · intro j hj; simp only [Finset.mem_range, m] at hj
              exact ⟨U + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro u hu; have ⟨a, _⟩ := Finset.mem_Icc.mp hu
              rw [← pow_add, Nat.add_sub_cancel' a]
          rw [hbij, geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1)]
          have hquot : ((4 / 5 : ℝ) ^ m - 1) / ((4 / 5 : ℝ) - 1) ≤ 5 := by
            have hrew : ((4 / 5 : ℝ) ^ m - 1) / ((4 / 5 : ℝ) - 1) = 5 * (1 - (4 / 5 : ℝ) ^ m) := by ring
            rw [hrew]; linarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ m by positivity]
          nlinarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (U + 1) by positivity]
        · have hem : Finset.Icc (U + 1) (L - K_star L) = ∅ := Finset.Icc_eq_empty hle
          rw [hem, Finset.sum_empty]; positivity
    _ = 240 * (4 / 5 : ℝ) ^ (U + 1) := by ring

private lemma K_mul_theta_ne_L_w274 (K L : ℕ) (hL : 1 ≤ L) : (K : ℝ) * θ_c ≠ (L : ℝ) := by
  intro heq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (K : ℝ) * Real.log 3 = (L : ℝ) * Real.log 2 := by
    unfold θ_c at heq; rw [mul_div_assoc', div_eq_iff hlog2_pos.ne'] at heq; exact heq
  have h2 : Real.log ((3 : ℝ) ^ K) = Real.log ((2 : ℝ) ^ L) := by
    rw [Real.log_pow, Real.log_pow]; exact h1
  have h3 : (3 : ℝ) ^ K = (2 : ℝ) ^ L :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) h2
  have hnat : 3 ^ K = 2 ^ L := by exact_mod_cast h3
  have hdvd : 2 ∣ 3 ^ K := by rw [hnat]; exact dvd_pow_self 2 (by omega)
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd; omega

private lemma K_star_fiber_le_two_w274 (M H k : ℕ) :
    ((Finset.Ico M (M + H)).filter (fun L => K_star L = k)).card ≤ 2 := by
  obtain ⟨hth_lo, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w274
  set S := (Finset.Ico M (M + H)).filter (fun L => K_star L = k)
  by_contra hgt; push Not at hgt
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  set L₀ := S.min' hne
  have hL0_mem : L₀ ∈ S := Finset.min'_mem S hne
  have hsub : S ⊆ {L₀, L₀ + 1} := by
    intro L hL
    have hge : L₀ ≤ L := Finset.min'_le S L hL
    have hK0 : K_star L₀ = k := (Finset.mem_filter.mp hL0_mem).2
    have hKL : K_star L = k := (Finset.mem_filter.mp hL).2
    have hlt2 : L < L₀ + 2 := by
      by_contra hge2; push Not at hge2
      have h1 : (L₀ : ℝ) / θ_c + 1 < (L : ℝ) / θ_c := by
        have hL2 : (L₀ : ℝ) + 2 ≤ (L : ℝ) := by exact_mod_cast hge2
        rw [← div_add_same (by linarith : θ_c ≠ 0), div_lt_div_iff_of_pos_right (by linarith)]; linarith
      have h2 : (K_star L₀ : ℝ) < (L₀ : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3 : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil _
      rw [hK0] at h2; rw [hKL] at h3; linarith
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hle2 := le_trans (Finset.card_le_card hsub) Finset.card_le_two
  omega

private def assembleZ_w274 (L B : ℕ) (hBL : B ≤ L) (b : Fin B → Bool) (suf : Fin (L - B) → Bool) :
    Fin L → Bool :=
  fun i => if h : i.val < L - B then suf ⟨i.val, h⟩ else b ⟨L - 1 - i.val, by omega⟩

private lemma countTrue_assembleZ_w274 (L B : ℕ) (hBL : B ≤ L) (b : Fin B → Bool)
    (suf : Fin (L - B) → Bool) :
    countTrue (assembleZ_w274 L B hBL b suf) = countTrue suf + countTrue b := by
  unfold countTrue
  have h1 : ∀ {n : ℕ} (f : Fin n → Bool),
      (Finset.univ.filter (fun i : Fin n => f i = true)).card =
      ∑ i : Fin n, if f i = true then 1 else 0 := fun f => by rw [Finset.sum_boole, Nat.cast_id]
  rw [h1, h1, h1]
  have hLeq : L = (L - B) + B := (Nat.sub_add_cancel hBL).symm
  have hadd := Fin.sum_univ_add (a := L - B) (b := B)
    (fun i : Fin ((L - B) + B) => if assembleZ_w274 L B hBL b suf (Fin.cast hLeq.symm i) = true then 1 else 0)
  have heq := Fintype.sum_equiv (finCongr hLeq.symm)
    (fun i : Fin ((L - B) + B) => if assembleZ_w274 L B hBL b suf (Fin.cast hLeq.symm i) = true then 1 else 0)
    (fun i : Fin L => if assembleZ_w274 L B hBL b suf i = true then 1 else 0) (fun _ => rfl)
  rw [← heq, hadd]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => by simp [assembleZ_w274, j.isLt]
  · refine Fintype.sum_equiv (Equiv.ofBijective (fun j : Fin B => (⟨B - 1 - j.val, by omega⟩ : Fin B))
      ⟨fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega),
       fun j => ⟨⟨B - 1 - j.val, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩) _ _ fun j => ?_
    have hnlt : ¬ (L - B + j.val < L - B) := by omega
    show (if assembleZ_w274 L B hBL b suf ⟨L - B + j.val, by omega⟩ = true then 1 else 0) =
      if b ⟨B - 1 - j.val, by omega⟩ = true then 1 else 0
    simp only [assembleZ_w274, hnlt, ↓reduceDIte]
    have hidx : (⟨L - 1 - (L - B + j.val), by omega⟩ : Fin B) = ⟨B - 1 - j.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]

private lemma bernWeight_assembleZ_w274 (L B : ℕ) (hBL : B ≤ L) (b : Fin B → Bool)
    (suf : Fin (L - B) → Bool) :
    bernWeight p_c (assembleZ_w274 L B hBL b suf) = bitProb b * bernWeight p_c suf := by
  have hbit : bitProb b = bernWeight p_c b := by
    unfold bitProb bernWeight q_c countTrue
    have hpart : ∏ i : Fin B, (if b i = true then p_c else 1 - p_c) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin B => b i = true), p_c) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin B => b i ≠ true), (1 - p_c)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin B)) (fun i => b i = true)]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2])
        (Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2])
    rw [hpart, Finset.prod_const, Finset.prod_const]
    have hcomp : (Finset.univ.filter (fun i : Fin B => b i ≠ true)).card =
        B - (Finset.univ.filter (fun i : Fin B => b i = true)).card := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin B))) (p := fun i => b i = true)
      rw [Finset.card_univ, Fintype.card_fin] at htot; simp only [ne_eq]; omega
    rw [hcomp]
  rw [hbit]; unfold bernWeight; rw [countTrue_assembleZ_w274 L B hBL b suf]
  have hsub : L - (countTrue suf + countTrue b) = (B - countTrue b) + (L - B - countTrue suf) := by
    have h1 : countTrue b ≤ B := by unfold countTrue; exact le_trans (Finset.card_le_univ _) (by simp)
    have h2 : countTrue suf ≤ L - B := by unfold countTrue; exact le_trans (Finset.card_le_univ _) (by simp)
    omega
  rw [hsub, pow_add, pow_add]; ring

private lemma mem_EKL_assembleZ_iff_w274 (L B K : ℕ) (hBL : B < L) (hd : 0 < (K : ℝ) * θ_c - (L : ℝ))
    (b : Fin B → Bool) (suf : Fin (L - B) → Bool) :
    assembleZ_w274 L B (le_of_lt hBL) b suf ∈ EKL_set L K ↔
      countTrue b ≤ K ∧ prefSurv ((K : ℝ) * θ_c - (L : ℝ)) b ∧
      suf ∈ EKL_set (L - B) (K - countTrue b) := by
  have hth_pos : 0 < θ_c := lt_trans (by norm_num) theta_p_q_brackets_w274.1
  have hpc_eq : p_c * θ_c = 1 := theta_p_q_brackets_w274.2.2.2.2.2.2.1
  have hpref_lo : ∀ t ≤ L - B, countTruePrefix (assembleZ_w274 L B (le_of_lt hBL) b suf) t = countTruePrefix suf t := by
    intro t ht; unfold countTruePrefix
    refine Finset.card_bij (fun i hi => ⟨i.val, by have := (Finset.mem_filter.mp hi).2.1; omega⟩) ?_ ?_ ?_
    · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, h1, ?_⟩
      simpa [assembleZ_w274, show i.val < L - B by omega] using h2
    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      have hjlt := j.isLt
      refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩, by ext; rfl⟩
      simpa [assembleZ_w274, j.isLt] using h2
  have hpref_hi : ∀ s ≤ B,
      countTruePrefix (assembleZ_w274 L B (le_of_lt hBL) b suf) (L - s) +
        (Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card =
      countTrue (assembleZ_w274 L B (le_of_lt hBL) b suf) := by
    intro s hs; unfold countTruePrefix countTrue
    have hbij : (Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card =
        (Finset.univ.filter (fun i : Fin L => ¬ (i.val < L - s) ∧ assembleZ_w274 L B (le_of_lt hBL) b suf i = true)).card := by
      refine Finset.card_bij (fun j _ => ⟨L - 1 - j.val, by omega⟩) ?_ ?_ ?_
      · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
        have hnlt : ¬ (L - 1 - j.val < L - B) := by omega
        simp only [assembleZ_w274, hnlt, ↓reduceDIte]
        have hidx : (⟨L - 1 - (L - 1 - j.val), by omega⟩ : Fin B) = j := Fin.ext (by dsimp only; omega)
        rwa [hidx]
      · intro j₁ _ j₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        have hnlt : ¬ (i.val < L - B) := by omega
        simp only [assembleZ_w274, hnlt, ↓reduceDIte] at h2
        refine ⟨⟨L - 1 - i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, h2⟩, ?_⟩
        ext; dsimp; omega
    rw [hbij, ← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  unfold EKL_set prefSurv prefHeight
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ⟨hcnt, hsurv⟩
    have hcnt_eq : countTrue suf + countTrue b = K := by rwa [countTrue_assembleZ_w274] at hcnt
    refine ⟨by omega, ?_, ⟨by omega, ?_⟩⟩
    · intro s hs
      by_cases hs0 : s = 0
      · subst hs0; simp [hd]
      · have ht_lt : L - s - 1 < L := by omega
        have hst := hsurv ⟨L - s - 1, ht_lt⟩
        have hidx : L - s - 1 + 1 = L - s := by omega
        rw [hidx] at hst
        have hph := hpref_hi s hs; rw [hcnt] at hph
        have hsub_r : ((countTruePrefix (assembleZ_w274 L B (le_of_lt hBL) b suf) (L - s) : ℕ) : ℝ) =
            (K : ℝ) - ((Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card : ℝ) := by
          have : (countTruePrefix (assembleZ_w274 L B (le_of_lt hBL) b suf) (L - s) : ℝ) +
              ((Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card : ℝ) = (K : ℝ) := by
            exact_mod_cast hph
          linarith
        have hLs_r : ((L - s : ℕ) : ℝ) = (L : ℝ) - (s : ℝ) := Nat.cast_sub (by omega)
        have hmul := mul_lt_mul_of_pos_right hst hth_pos
        have hval_eq : (((⟨L - s - 1, ht_lt⟩ : Fin L).val : ℝ) + 1) = (L : ℝ) - (s : ℝ) := by
          dsimp only; rw [← hLs_r]; exact_mod_cast hidx
        rw [hsub_r, hval_eq] at hmul
        have hpc1 : p_c * ((L : ℝ) - (s : ℝ)) * θ_c = (L : ℝ) - (s : ℝ) := by
          calc p_c * ((L : ℝ) - (s : ℝ)) * θ_c = (p_c * θ_c) * ((L : ℝ) - (s : ℝ)) := by ring
            _ = (L : ℝ) - (s : ℝ) := by rw [hpc_eq, one_mul]
        rw [hpc1] at hmul; linarith
    · intro t
      have hst := hsurv ⟨t.val, by omega⟩
      rwa [hpref_lo (t.val + 1) (by omega)] at hst
  · intro ⟨hbK, hps, hsuf_cnt, hsuf_surv⟩
    refine ⟨by rw [countTrue_assembleZ_w274]; omega, ?_⟩
    intro t
    by_cases ht : t.val + 1 ≤ L - B
    · rw [hpref_lo (t.val + 1) ht]; exact hsuf_surv ⟨t.val, by omega⟩
    · set s := L - (t.val + 1)
      have hs_le : s ≤ B := by omega
      have hLs : L - s = t.val + 1 := by omega
      have hph := hpref_hi s hs_le
      rw [countTrue_assembleZ_w274, hsuf_cnt, Nat.sub_add_cancel hbK, hLs] at hph
      have hsub_r : ((countTruePrefix (assembleZ_w274 L B (le_of_lt hBL) b suf) (t.val + 1) : ℕ) : ℝ) =
          (K : ℝ) - ((Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card : ℝ) := by
        have : (countTruePrefix (assembleZ_w274 L B (le_of_lt hBL) b suf) (t.val + 1) : ℝ) +
            ((Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card : ℝ) = (K : ℝ) := by
          exact_mod_cast hph
        linarith
      have hpos := hps s hs_le
      have hLs_r : (t.val : ℝ) + 1 = (L : ℝ) - (s : ℝ) := by
        have : (t.val + 1 : ℕ) + s = L := by omega
        have hr : ((t.val : ℝ) + 1) + (s : ℝ) = (L : ℝ) := by exact_mod_cast this
        linarith
      rw [gt_iff_lt, hsub_r, hLs_r]
      have hmul : p_c * ((L : ℝ) - (s : ℝ)) * θ_c <
          ((K : ℝ) - ((Finset.univ.filter (fun j : Fin B => j.val < s ∧ b j = true)).card : ℝ)) * θ_c := by
        have hpc1 : p_c * ((L : ℝ) - (s : ℝ)) * θ_c = (L : ℝ) - (s : ℝ) := by
          calc p_c * ((L : ℝ) - (s : ℝ)) * θ_c = (p_c * θ_c) * ((L : ℝ) - (s : ℝ)) := by ring
            _ = (L : ℝ) - (s : ℝ) := by rw [hpc_eq, one_mul]
        rw [hpc1]; linarith
      exact lt_of_mul_lt_mul_right hmul hth_pos.le

private lemma isActiveWin9_disjoint_w274 {B : ℕ} (b : Fin B → Bool) (y₁ y₂ : ℕ)
    (h1 : isActiveWin9 b y₁) (h2 : isActiveWin9 b y₂) (hne : y₁ ≠ y₂) :
    y₁ + 9 ≤ y₂ ∨ y₂ + 9 ≤ y₁ := by
  have hsym : ∀ a c : ℕ, isActiveWin9 b a → isActiveWin9 b c → a < c → a + 9 ≤ c := by
    intro a c ha hc hlt
    by_contra hlt9; push Not at hlt9
    obtain ⟨_, _, _, _, _, _, _, ha0, _, ha3⟩ := ha
    obtain ⟨_, _, hz5, hz4, hz3, hz2, hz1, _, _, _⟩ := hc
    have hdiff : c - a = 1 ∨ c - a = 2 ∨ c - a = 3 ∨ c - a = 4 ∨ c - a = 5 ∨
        c - a = 6 ∨ c - a = 7 ∨ c - a = 8 := by omega
    rcases hdiff with h | h | h | h | h | h | h | h
    · have : (⟨c - 1, by omega⟩ : Fin B) = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, ha0] at hz1; cases hz1
    · have : (⟨c - 2, by omega⟩ : Fin B) = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, ha0] at hz2; cases hz2
    · have : (⟨c - 3, by omega⟩ : Fin B) = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, ha0] at hz3; cases hz3
    · have : (⟨c - 4, by omega⟩ : Fin B) = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, ha0] at hz4; cases hz4
    · have : (⟨c - 5, by omega⟩ : Fin B) = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, ha0] at hz5; cases hz5
    · have : (⟨c - 3, by omega⟩ : Fin B) = ⟨a + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, ha3] at hz3; cases hz3
    · have : (⟨c - 4, by omega⟩ : Fin B) = ⟨a + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, ha3] at hz4; cases hz4
    · have : (⟨c - 5, by omega⟩ : Fin B) = ⟨a + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, ha3] at hz5; cases hz5
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (hsym y₁ y₂ h1 h2 hlt)
  · exact Or.inr (hsym y₂ y₁ h2 h1 hgt)

private def flipOn_w274 {B : ℕ} (b : Fin B → Bool) (T : Finset ℕ) : Fin B → Bool :=
  fun i => if ∃ y ∈ T, i.val = y + 1 ∨ i.val = y + 2 then !(b i) else b i

private lemma flipOn_invol_w274 {B : ℕ} (b : Fin B → Bool) (T : Finset ℕ) :
    flipOn_w274 (flipOn_w274 b T) T = b := by
  ext i; unfold flipOn_w274; split_ifs <;> simp

private lemma isActiveWin9_flipOn_iff_w274 {B : ℕ} (b : Fin B → Bool) (T : Finset ℕ)
    (hT : ∀ y ∈ T, isActiveWin9 b y) (y' : ℕ) :
    isActiveWin9 (flipOn_w274 b T) y' ↔ isActiveWin9 b y' := by
  have hflip_at : ∀ (y : ℕ) (hy : y ∈ T),
      flipOn_w274 b T ⟨y + 1, by have := (hT y hy).2.1; omega⟩ = !(b ⟨y + 1, by have := (hT y hy).2.1; omega⟩) ∧
      flipOn_w274 b T ⟨y + 2, by have := (hT y hy).2.1; omega⟩ = !(b ⟨y + 2, by have := (hT y hy).2.1; omega⟩) := by
    intro y hy; constructor <;> (unfold flipOn_w274; simp only [ite_eq_left_iff]; intro h; exfalso; apply h; exact ⟨y, hy, by omega⟩)
  have hkeep : ∀ i : Fin B, (∀ y ∈ T, i.val ≠ y + 1 ∧ i.val ≠ y + 2) → flipOn_w274 b T i = b i := by
    intro i hi; unfold flipOn_w274
    have hnot : ¬ (∃ y ∈ T, i.val = y + 1 ∨ i.val = y + 2) := by
      rintro ⟨y, hy, h | h⟩; exact (hi y hy).1 h; exact (hi y hy).2 h
    rw [ite_eq_right hnot]
  have hanchor : ∀ (y : ℕ) (hy : y ∈ T),
      flipOn_w274 b T ⟨y, by have := (hT y hy).2.1; omega⟩ = true ∧
      flipOn_w274 b T ⟨y + 3, by have := (hT y hy).2.1; omega⟩ = true := by
    intro y hy; have hact := hT y hy
    have hne : ∀ z ∈ T, (y ≠ z + 1 ∧ y ≠ z + 2) ∧ (y + 3 ≠ z + 1 ∧ y + 3 ≠ z + 2) := by
      intro z hz
      by_cases hyz : y = z
      · subst hyz; omega
      · have hgap := isActiveWin9_disjoint_w274 b y z hact (hT z hz) hyz; omega
    exact ⟨by rw [hkeep _ (fun z hz => (hne z hz).1)]; exact hact.2.2.2.2.2.2.2.1,
           by rw [hkeep _ (fun z hz => (hne z hz).2)]; exact hact.2.2.2.2.2.2.2.2.2⟩
  constructor
  · intro hact'
    by_cases hmem : y' ∈ T
    · exact hT y' hmem
    · have hno_ov : ∀ y ∈ T, y' + 3 < y + 1 ∨ y + 2 < y' - 5 := by
        intro y hy; by_contra hov; push Not at hov
        obtain ⟨hy0, hy3⟩ := hanchor y hy
        obtain ⟨h5, h3, hz5, hz4, hz3, hz2, hz1, ho0, _, _⟩ := hact'
        have hzero_y : ∀ d ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
            flipOn_w274 b T ⟨y - d, by have := (hT y hy).2.1; omega⟩ = false := by
          intro d hd
          have hno_z : ∀ z ∈ T, y - d ≠ z + 1 ∧ y - d ≠ z + 2 := by
            intro z hz
            by_cases hyz : y = z
            · subst hyz; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
            · have hgap := isActiveWin9_disjoint_w274 b y z (hT y hy) (hT z hz) hyz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
          rw [hkeep _ hno_z]
          obtain ⟨_, _, a5, a4, a3, a2, a1, _⟩ := hT y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl
          · exact a1
          · exact a2
          · exact a3
          · exact a4
          · exact a5
        by_cases hc : y' = y
        · exact hmem (hc ▸ hy)
        · by_cases h1 : y' = y - 2 ∨ y' = y - 1
          · rcases h1 with rfl | rfl
            · have := hzero_y 2 (by decide); rw [this] at ho0; cases ho0
            · have := hzero_y 1 (by decide); rw [this] at ho0; cases ho0
          · by_cases h2 : y' = y + 1 ∨ y' = y + 2 ∨ y' = y + 3 ∨ y' = y + 4 ∨ y' = y + 5
            · rcases h2 with rfl | rfl | rfl | rfl | rfl
              · have : (⟨y + 1 - 1, by omega⟩ : Fin B) = ⟨y, by omega⟩ := by ext; simp
                rw [this, hy0] at hz1; cases hz1
              · have : (⟨y + 2 - 2, by omega⟩ : Fin B) = ⟨y, by omega⟩ := by ext; simp
                rw [this, hy0] at hz2; cases hz2
              · have : (⟨y + 3 - 3, by omega⟩ : Fin B) = ⟨y, by omega⟩ := by ext; simp
                rw [this, hy0] at hz3; cases hz3
              · have : (⟨y + 4 - 4, by omega⟩ : Fin B) = ⟨y, by omega⟩ := by ext; simp
                rw [this, hy0] at hz4; cases hz4
              · have : (⟨y + 5 - 5, by omega⟩ : Fin B) = ⟨y, by omega⟩ := by ext; simp
                rw [this, hy0] at hz5; cases hz5
            · have h3' : y' = y + 6 ∨ y' = y + 7 := by omega
              rcases h3' with rfl | rfl
              · have : (⟨y + 6 - 3, by omega⟩ : Fin B) = ⟨y + 3, by omega⟩ := by ext; simp
                rw [this, hy3] at hz3; cases hz3
              · have : (⟨y + 7 - 4, by omega⟩ : Fin B) = ⟨y + 3, by omega⟩ := by ext; simp
                rw [this, hy3] at hz4; cases hz4
      have heq_on : ∀ (idx : ℕ) (hidx : idx < B), y' - 5 ≤ idx → idx ≤ y' + 3 →
          flipOn_w274 b T ⟨idx, hidx⟩ = b ⟨idx, hidx⟩ := fun idx hidx hi1 hi2 =>
        hkeep ⟨idx, hidx⟩ (fun y hy => by dsimp only; rcases hno_ov y hy with h | h <;> omega)
      obtain ⟨h5, h3, hz5, hz4, hz3, hz2, hz1, ho0, hne, ho3⟩ := hact'
      refine ⟨h5, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rwa [heq_on (y' - 5) _ (by omega) (by omega)] at hz5
      · rwa [heq_on (y' - 4) _ (by omega) (by omega)] at hz4
      · rwa [heq_on (y' - 3) _ (by omega) (by omega)] at hz3
      · rwa [heq_on (y' - 2) _ (by omega) (by omega)] at hz2
      · rwa [heq_on (y' - 1) _ (by omega) (by omega)] at hz1
      · rwa [heq_on y' _ (by omega) (by omega)] at ho0
      · rwa [heq_on (y' + 1) _ (by omega) (by omega), heq_on (y' + 2) _ (by omega) (by omega)] at hne
      · rwa [heq_on (y' + 3) _ (by omega) (by omega)] at ho3
  · intro hact; have hact0 := hact
    obtain ⟨h5, h3, hz5, hz4, hz3, hz2, hz1, ho0, hne, ho3⟩ := hact
    by_cases hmem : y' ∈ T
    · have hkeep_y : ∀ (idx : ℕ) (hidx : idx < B), (y' - 5 ≤ idx ∧ idx ≤ y' + 3) →
          idx ≠ y' + 1 → idx ≠ y' + 2 → flipOn_w274 b T ⟨idx, hidx⟩ = b ⟨idx, hidx⟩ :=
        fun idx hidx hi h1 h2 =>
          hkeep ⟨idx, hidx⟩ (fun z hz => by
            dsimp only; by_cases hzy : y' = z
            · subst hzy; exact ⟨h1, h2⟩
            · have hgap := isActiveWin9_disjoint_w274 b y' z hact0 (hT z hz) hzy; omega)
      obtain ⟨hf1, hf2⟩ := hflip_at y' hmem
      refine ⟨h5, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hkeep_y (y' - 5) _ (by omega) (by omega) (by omega)]; exact hz5
      · rw [hkeep_y (y' - 4) _ (by omega) (by omega) (by omega)]; exact hz4
      · rw [hkeep_y (y' - 3) _ (by omega) (by omega) (by omega)]; exact hz3
      · rw [hkeep_y (y' - 2) _ (by omega) (by omega) (by omega)]; exact hz2
      · rw [hkeep_y (y' - 1) _ (by omega) (by omega) (by omega)]; exact hz1
      · rw [hkeep_y y' _ (by omega) (by omega) (by omega)]; exact ho0
      · rw [hf1, hf2]; intro heq; exact hne (Bool.not_inj heq)
      · rw [hkeep_y (y' + 3) _ (by omega) (by omega) (by omega)]; exact ho3
    · have hkeep_all : ∀ (idx : ℕ) (hidx : idx < B), y' - 5 ≤ idx → idx ≤ y' + 3 →
          flipOn_w274 b T ⟨idx, hidx⟩ = b ⟨idx, hidx⟩ := fun idx hidx hi1 hi2 =>
        hkeep ⟨idx, hidx⟩ (fun z hz => by
          dsimp only
          have hgap := isActiveWin9_disjoint_w274 b y' z hact0 (hT z hz) (fun h => hmem (h ▸ hz)); omega)
      refine ⟨h5, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hkeep_all (y' - 5) _ (by omega) (by omega)]; exact hz5
      · rw [hkeep_all (y' - 4) _ (by omega) (by omega)]; exact hz4
      · rw [hkeep_all (y' - 3) _ (by omega) (by omega)]; exact hz3
      · rw [hkeep_all (y' - 2) _ (by omega) (by omega)]; exact hz2
      · rw [hkeep_all (y' - 1) _ (by omega) (by omega)]; exact hz1
      · rw [hkeep_all y' _ (by omega) (by omega)]; exact ho0
      · rw [hkeep_all (y' + 1) _ (by omega) (by omega), hkeep_all (y' + 2) _ (by omega) (by omega)]; exact hne
      · rw [hkeep_all (y' + 3) _ (by omega) (by omega)]; exact ho3

private lemma flipOn_preserves_stats_w274 {B : ℕ} (b : Fin B → Bool) (T : Finset ℕ)
    (hT : ∀ y ∈ T, isActiveWin9 b y) :
    countTrue (flipOn_w274 b T) = countTrue b ∧
    bitProb (flipOn_w274 b T) = bitProb b ∧
    (∀ y ∈ T, countLe (flipOn_w274 b T) y = countLe b y) ∧
    (∀ d : ℝ, 0 < d → (prefSurv d (flipOn_w274 b T) ↔ prefSurv d b)) := by
  have hcount_prefix : ∀ t ≤ B, (∀ y ∈ T, t ≠ y + 2) →
      (Finset.univ.filter (fun i : Fin B => i.val < t ∧ flipOn_w274 b T i = true)).card =
      (Finset.univ.filter (fun i : Fin B => i.val < t ∧ b i = true)).card := by
    intro t ht hnot
    let sw : Fin B → Fin B := fun i =>
      if h : ∃ y ∈ T, y + 2 < t ∧ (i.val = y + 1 ∨ i.val = y + 2) then
        let y := Classical.choose h
        have hy := Classical.choose_spec h
        ⟨if i.val = y + 1 then y + 2 else y + 1, by have := (hT y hy.1).2.1; split_ifs <;> omega⟩
      else i
    have hdisj : ∀ y₁ ∈ T, ∀ y₂ ∈ T, y₁ ≠ y₂ → y₁ + 8 < y₂ ∨ y₂ + 8 < y₁ := fun y₁ h1 y₂ h2 hne => by
      have := isActiveWin9_disjoint_w274 b y₁ y₂ (hT y₁ h1) (hT y₂ h2) hne; omega
    have hsw_val : ∀ i : Fin B, i.val < t → (sw i).val < t ∧ flipOn_w274 b T (sw i) = b i := by
      intro i hi
      by_cases hex : ∃ y ∈ T, y + 2 < t ∧ (i.val = y + 1 ∨ i.val = y + 2)
      · set y := Classical.choose hex
        have ⟨hyT, hy2t, hyi⟩ := Classical.choose_spec hex
        have hsw_eq : sw i = ⟨if i.val = y + 1 then y + 2 else y + 1, by have := (hT y hyT).2.1; split_ifs <;> omega⟩ := by
          simp only [sw, hex, ↓reduceDIte]; rfl
        rw [hsw_eq]; have hact := hT y hyT
        have hfl_in : ∃ z ∈ T, (if i.val = y + 1 then y + 2 else y + 1) = z + 1 ∨
            (if i.val = y + 1 then y + 2 else y + 1) = z + 2 := by
          refine ⟨y, hyT, ?_⟩; split_ifs <;> [right; left] <;> rfl
        have hne_bits := hact.2.2.2.2.2.2.2.2.1
        refine ⟨by dsimp; split_ifs <;> omega, ?_⟩
        unfold flipOn_w274; dsimp only; rw [ite_eq_left hfl_in]
        rcases hyi with hi1 | hi2
        · have harg : (⟨if i.val = y + 1 then y + 2 else y + 1, by have := (hT y hyT).2.1; split_ifs <;> omega⟩ : Fin B) =
              ⟨y + 2, by have := hact.2.1; omega⟩ := Fin.ext (ite_eq_left hi1)
          have hbi : b i = b ⟨y + 1, by have := hact.2.1; omega⟩ := congrArg b (Fin.ext hi1)
          rw [harg, hbi]
          cases h1 : b ⟨y + 1, by have := hact.2.1; omega⟩ <;>
            cases h2 : b ⟨y + 2, by have := hact.2.1; omega⟩
          · exact absurd (h1.trans h2.symm) hne_bits
          · rfl
          · rfl
          · exact absurd (h1.trans h2.symm) hne_bits
        · have hne1 : i.val ≠ y + 1 := by omega
          have harg : (⟨if i.val = y + 1 then y + 2 else y + 1, by have := (hT y hyT).2.1; split_ifs <;> omega⟩ : Fin B) =
              ⟨y + 1, by have := hact.2.1; omega⟩ := Fin.ext (ite_eq_right hne1)
          have hbi : b i = b ⟨y + 2, by have := hact.2.1; omega⟩ := congrArg b (Fin.ext hi2)
          rw [harg, hbi]
          cases h1 : b ⟨y + 1, by have := hact.2.1; omega⟩ <;>
            cases h2 : b ⟨y + 2, by have := hact.2.1; omega⟩
          · exact absurd (h1.trans h2.symm) hne_bits
          · rfl
          · rfl
          · exact absurd (h1.trans h2.symm) hne_bits
      · have hsw_eq : sw i = i := by simp only [sw, hex, ↓reduceDIte]
        rw [hsw_eq]; refine ⟨hi, ?_⟩; unfold flipOn_w274
        have hnot2 : ¬ (∃ y ∈ T, i.val = y + 1 ∨ i.val = y + 2) := by
          rintro ⟨y, hyT, h | h⟩
          · exact hex ⟨y, hyT, by have := hnot y hyT; omega, Or.inl h⟩
          · exact hex ⟨y, hyT, by omega, Or.inr h⟩
        rw [ite_eq_right hnot2]
    have hsw_invol : ∀ i : Fin B, i.val < t → sw (sw i) = i := by
      intro i hi
      by_cases hex : ∃ y ∈ T, y + 2 < t ∧ (i.val = y + 1 ∨ i.val = y + 2)
      · set y := Classical.choose hex
        have ⟨hyT, hy2t, hyi⟩ := Classical.choose_spec hex
        have hsw1 : sw i = ⟨if i.val = y + 1 then y + 2 else y + 1, by have := (hT y hyT).2.1; split_ifs <;> omega⟩ := by
          simp only [sw, hex, ↓reduceDIte]; rfl
        rw [hsw1]
        have hex2 : ∃ z ∈ T, z + 2 < t ∧
            ((if i.val = y + 1 then y + 2 else y + 1) = z + 1 ∨
             (if i.val = y + 1 then y + 2 else y + 1) = z + 2) :=
          ⟨y, hyT, hy2t, by split_ifs <;> [right; left] <;> rfl⟩
        have hz_eq : Classical.choose hex2 = y := by
          set z := Classical.choose hex2
          have ⟨hzT, _, hzi⟩ := Classical.choose_spec hex2
          set w := if i.val = y + 1 then y + 2 else y + 1
          have hw_in : w = y + 2 ∨ w = y + 1 := by dsimp only [w]; split_ifs <;> simp
          have hzi' : w = z + 1 ∨ w = z + 2 := hzi
          by_contra hne
          rcases hdisj y hyT z hzT (Ne.symm hne) with h | h <;> omega
        simp only [sw, hex2, ↓reduceDIte, hz_eq]
        exact Fin.ext (by dsimp only; rcases hyi with h | h <;> split_ifs <;> omega)
      · have hsw1 : sw i = i := by simp only [sw, hex, ↓reduceDIte]
        rw [hsw1, hsw1]
    symm; refine Finset.card_bij (fun i _ => sw i) ?_ ?_ ?_
    · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
      have ⟨h3, h4⟩ := hsw_val i h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, h4.trans h2⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_filter.mp hi₁).2.1; have h2 := (Finset.mem_filter.mp hi₂).2.1
      rw [← hsw_invol i₁ h1, ← hsw_invol i₂ h2, heq]
    · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      have ⟨h3, _⟩ := hsw_val j h1
      refine ⟨sw j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, ?_⟩, hsw_invol j h1⟩
      have ⟨_, h5⟩ := hsw_val (sw j) h3; rw [hsw_invol j h1] at h5; exact h5.symm.trans h2
  have hcnt : countTrue (flipOn_w274 b T) = countTrue b := by
    have hnot : ∀ y ∈ T, B ≠ y + 2 := fun y hy => by have := (hT y hy).2.1; omega
    have h1 := hcount_prefix B le_rfl hnot
    unfold countTrue
    have heq1 : (Finset.univ.filter (fun i : Fin B => i.val < B ∧ flipOn_w274 b T i = true)) =
        Finset.univ.filter (fun i : Fin B => flipOn_w274 b T i = true) := by ext i; simp
    have heq2 : (Finset.univ.filter (fun i : Fin B => i.val < B ∧ b i = true)) =
        Finset.univ.filter (fun i : Fin B => b i = true) := by ext i; simp
    rwa [heq1, heq2] at h1
  have hprob : bitProb (flipOn_w274 b T) = bitProb b := by
    have hbit : ∀ f : Fin B → Bool, bitProb f = p_c ^ countTrue f * q_c ^ (B - countTrue f) := by
      intro f; unfold bitProb countTrue
      have hpart : ∏ i : Fin B, (if f i = true then p_c else q_c) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin B => f i = true), p_c) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin B => f i ≠ true), q_c) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin B)) (fun i => f i = true)]
        refine congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2])
          (Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2])
      rw [hpart, Finset.prod_const, Finset.prod_const]
      have hcomp : (Finset.univ.filter (fun i : Fin B => f i ≠ true)).card =
          B - (Finset.univ.filter (fun i : Fin B => f i = true)).card := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin B))) (p := fun i => f i = true)
        rw [Finset.card_univ, Fintype.card_fin] at htot; simp only [ne_eq]; omega
      rw [hcomp]
    rw [hbit, hbit, hcnt]
  have hry : ∀ y ∈ T, countLe (flipOn_w274 b T) y = countLe b y := by
    intro y hy
    have hnot : ∀ z ∈ T, y + 1 ≠ z + 2 := fun z hz => by
      by_cases hzy : y = z
      · subst hzy; omega
      · have := isActiveWin9_disjoint_w274 b y z (hT y hy) (hT z hz) hzy; omega
    have h1 := hcount_prefix (y + 1) (by have := (hT y hy).2.1; omega) hnot
    unfold countLe
    have heq1 : (Finset.univ.filter (fun i : Fin B => i.val < y + 1 ∧ flipOn_w274 b T i = true)) =
        Finset.univ.filter (fun i : Fin B => i.val ≤ y ∧ flipOn_w274 b T i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
    have heq2 : (Finset.univ.filter (fun i : Fin B => i.val < y + 1 ∧ b i = true)) =
        Finset.univ.filter (fun i : Fin B => i.val ≤ y ∧ b i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
    rwa [heq1, heq2] at h1
  have hsurv_dir : ∀ (f g : Fin B → Bool) (_hfg : ∀ t ≤ B, (∀ y ∈ T, t ≠ y + 2) →
      (Finset.univ.filter (fun i : Fin B => i.val < t ∧ f i = true)).card =
      (Finset.univ.filter (fun i : Fin B => i.val < t ∧ g i = true)).card)
      (_hTf : ∀ y ∈ T, isActiveWin9 f y) (d : ℝ), prefSurv d g → prefSurv d f := by
    intro f g hfg hTf d hsg t ht
    obtain ⟨_, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w274
    by_cases hex : ∃ y ∈ T, t = y + 2
    · obtain ⟨y, hyT, rfl⟩ := hex
      have hact := hTf y hyT
      have hnot5 : ∀ z ∈ T, y - 5 ≠ z + 2 := fun z hz => by
        by_cases hzy : y = z
        · subst hzy; omega
        · have := isActiveWin9_disjoint_w274 b y z (hT y hyT) (hT z hz) hzy; omega
      have h5_eq := hfg (y - 5) (by have := hact.2.1; omega) hnot5
      have hcnt_step : (Finset.univ.filter (fun i : Fin B => i.val < y + 2 ∧ f i = true)).card ≤
          (Finset.univ.filter (fun i : Fin B => i.val < y - 5 ∧ f i = true)).card + 2 := by
        have hsub : Finset.univ.filter (fun i : Fin B => i.val < y + 2 ∧ f i = true) ⊆
            Finset.univ.filter (fun i : Fin B => i.val < y - 5 ∧ f i = true) ∪
            {⟨y, by have := hact.2.1; omega⟩, ⟨y + 1, by have := hact.2.1; omega⟩} := by
          intro i hi; have ⟨hlt, htr⟩ := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          by_cases h5 : i.val < y - 5
          · left; exact ⟨Finset.mem_univ _, h5, htr⟩
          · right; obtain ⟨_, _, hz5, hz4, hz3, hz2, hz1, _, _, _⟩ := hact
            have hcases : i.val = y - 5 ∨ i.val = y - 4 ∨ i.val = y - 3 ∨ i.val = y - 2 ∨
                i.val = y - 1 ∨ i.val = y ∨ i.val = y + 1 := by omega
            rcases hcases with h | h | h | h | h | h | h
            · have : i = ⟨y - 5, by omega⟩ := Fin.ext h; rw [this, hz5] at htr; cases htr
            · have : i = ⟨y - 4, by omega⟩ := Fin.ext h; rw [this, hz4] at htr; cases htr
            · have : i = ⟨y - 3, by omega⟩ := Fin.ext h; rw [this, hz3] at htr; cases htr
            · have : i = ⟨y - 2, by omega⟩ := Fin.ext h; rw [this, hz2] at htr; cases htr
            · have : i = ⟨y - 1, by omega⟩ := Fin.ext h; rw [this, hz1] at htr; cases htr
            · left; exact Fin.ext h
            · right; exact Fin.ext h
        have hcard := Finset.card_le_card hsub
        have hu := Finset.card_union_le
          (Finset.univ.filter (fun i : Fin B => i.val < y - 5 ∧ f i = true))
          {⟨y, by have := hact.2.1; omega⟩, ⟨y + 1, by have := hact.2.1; omega⟩}
        have hpair : ({⟨y, by have := hact.2.1; omega⟩, ⟨y + 1, by have := hact.2.1; omega⟩} : Finset (Fin B)).card ≤ 2 :=
          Finset.card_le_two
        omega
      have hpos5 : 0 < prefHeight d g (y - 5) := hsg (y - 5) (by have := hact.2.1; omega)
      unfold prefHeight at hpos5 ⊢
      have hcnt_r : ((Finset.univ.filter (fun i : Fin B => i.val < y + 2 ∧ f i = true)).card : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin B => i.val < y - 5 ∧ g i = true)).card : ℝ) + 2 := by
        rw [← h5_eq]; exact_mod_cast hcnt_step
      have hy2_r : ((y + 2 : ℕ) : ℝ) = ((y - 5 : ℕ) : ℝ) + 7 := by
        have := hact.1; exact_mod_cast (by omega : y + 2 = (y - 5) + 7)
      rw [hy2_r]; nlinarith
    · push Not at hex
      have heq := hfg t ht hex
      unfold prefHeight; rw [heq]; exact hsg t ht
  exact ⟨hcnt, hprob, hry, fun d _ =>
    ⟨hsurv_dir b (flipOn_w274 b T) (fun t ht hnot => (hcount_prefix t ht hnot).symm) hT d,
     hsurv_dir (flipOn_w274 b T) b hcount_prefix (fun y hy => (isActiveWin9_flipOn_iff_w274 b T hT y).mpr (hT y hy)) d⟩⟩

private lemma y0Terras_flipSingle_w274 (L B K y : ℕ) (hBL : B ≤ L)
    (b : Fin B → Bool) (suf : Fin (L - B) → Bool)
    (hact : isActiveWin9 b y) (hK_eq : K = countTrue suf + countTrue b) :
    let Z := assembleZ_w274 L B hBL b suf
    let Z' := assembleZ_w274 L B hBL (flipOn_w274 b {y}) suf
    let r_y := countLe b y
    let σ : ℤ := if b ⟨y + 1, by have := hact.2.1; omega⟩ = false then 1 else -1
    (y0Terras Z' : ZMod (3 ^ K)) = (y0Terras Z : ZMod (3 ^ K)) +
      (σ : ZMod (3 ^ K)) * (3 : ZMod (3 ^ K)) ^ r_y * (((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹) := by
  intro Z Z' r_y σ
  have hy3 : y + 3 < B := hact.2.1
  have hcnt_b : countTrue (flipOn_w274 b {y}) = countTrue b :=
    (flipOn_preserves_stats_w274 b {y} (by simpa using hact)).1
  have hcntZ : countTrue Z = K := by rw [countTrue_assembleZ_w274]; omega
  have hcntZ' : countTrue Z' = K := by rw [countTrue_assembleZ_w274, hcnt_b]; omega
  have hy0Z : (y0Terras Z : ZMod (3 ^ K)) =
      (carryTerras Z : ZMod (3 ^ K)) * (((2 : ZMod (3 ^ K))⁻¹) ^ L) := by
    unfold y0Terras; rw [hcntZ]; exact ZMod.natCast_zmod_val _
  have hy0Z' : (y0Terras Z' : ZMod (3 ^ K)) =
      (carryTerras Z' : ZMod (3 ^ K)) * (((2 : ZMod (3 ^ K))⁻¹) ^ L) := by
    unfold y0Terras; rw [hcntZ']; exact ZMod.natCast_zmod_val _
  rw [hy0Z, hy0Z']
  set i₁ : Fin L := ⟨L - 1 - (y + 2), by omega⟩
  set i₂ : Fin L := ⟨L - 1 - (y + 1), by omega⟩
  have hi12 : i₁.val + 1 = i₂.val := by dsimp [i₁, i₂]; omega
  have hne12 : i₁ ≠ i₂ := fun h => by have := congrArg Fin.val h; omega
  have hZ_i1 : Z i₁ = b ⟨y + 2, by omega⟩ := by
    have hnlt : ¬ (i₁.val < L - B) := by dsimp [i₁]; omega
    simp only [Z, assembleZ_w274, hnlt, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp [i₁]; omega)
  have hZ_i2 : Z i₂ = b ⟨y + 1, by omega⟩ := by
    have hnlt : ¬ (i₂.val < L - B) := by dsimp [i₂]; omega
    simp only [Z, assembleZ_w274, hnlt, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp [i₂]; omega)
  have hZ'_i1 : Z' i₁ = !(b ⟨y + 2, by omega⟩) := by
    have hnlt : ¬ (i₁.val < L - B) := by dsimp [i₁]; omega
    simp only [Z', assembleZ_w274, hnlt, ↓reduceDIte]
    have hidx : (⟨L - 1 - i₁.val, by omega⟩ : Fin B) = ⟨y + 2, by omega⟩ := Fin.ext (by dsimp [i₁]; omega)
    rw [hidx]; unfold flipOn_w274; simp
  have hZ'_i2 : Z' i₂ = !(b ⟨y + 1, by omega⟩) := by
    have hnlt : ¬ (i₂.val < L - B) := by dsimp [i₂]; omega
    simp only [Z', assembleZ_w274, hnlt, ↓reduceDIte]
    have hidx : (⟨L - 1 - i₂.val, by omega⟩ : Fin B) = ⟨y + 1, by omega⟩ := Fin.ext (by dsimp [i₂]; omega)
    rw [hidx]; unfold flipOn_w274; simp
  have hZ_eq_other : ∀ i : Fin L, i ≠ i₁ → i ≠ i₂ → Z' i = Z i := by
    intro i h1 h2; dsimp only [Z, Z', assembleZ_w274]
    split_ifs with hlt
    · rfl
    · unfold flipOn_w274
      have hnot : ¬ (∃ z ∈ ({y} : Finset ℕ), L - 1 - i.val = z + 1 ∨ L - 1 - i.val = z + 2) := by
        rintro ⟨z, hz, heq | heq⟩
        · rw [Finset.mem_singleton] at hz; subst hz; exact h2 (Fin.ext (by dsimp [i₂]; omega))
        · rw [Finset.mem_singleton] at hz; subst hz; exact h1 (Fin.ext (by dsimp [i₁]; omega))
      rw [ite_eq_right hnot]
  have hne_b := hact.2.2.2.2.2.2.2.2.1
  have hpref_other : ∀ i : Fin L, i ≠ i₁ → i ≠ i₂ → countTruePrefix Z' i.val = countTruePrefix Z i.val := by
    intro i h1 h2; unfold countTruePrefix
    by_cases hlt : i.val < i₁.val
    · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hj => ?_
      rw [hZ_eq_other j (fun h => by rw [h] at hj; omega) (fun h => by rw [h] at hj; omega)]
    · have hgt : i₂.val < i.val := by
        have h1v : i.val ≠ i₁.val := fun h => h1 (Fin.ext h)
        have h2v : i.val ≠ i₂.val := fun h => h2 (Fin.ext h)
        omega
      let sw : Fin L → Fin L := fun j => if j = i₁ then i₂ else if j = i₂ then i₁ else j
      refine Finset.card_bij (fun j _ => sw j) ?_ ?_ ?_
      · intro j hj; have ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp only [sw]; split_ifs <;> omega
        · dsimp only [sw]; split_ifs with hc1 hc2
          · subst hc1; rw [hZ'_i1] at hj2; rw [hZ_i2]
            cases hb1 : b ⟨y + 1, by omega⟩ <;> cases hb2 : b ⟨y + 2, by omega⟩ <;> simp_all
          · subst hc2; rw [hZ'_i2] at hj2; rw [hZ_i1]
            cases hb1 : b ⟨y + 1, by omega⟩ <;> cases hb2 : b ⟨y + 2, by omega⟩ <;> simp_all
          · rwa [hZ_eq_other j hc1 hc2] at hj2
      · intro j₁ _ j₂ _ heq
        have hinv : ∀ j : Fin L, sw (sw j) = j := fun j => by
          dsimp only [sw]; split_ifs with h1 h2 <;> simp_all [hne12.symm]
        rw [← hinv j₁, ← hinv j₂, heq]
      · intro j hj; have ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
        have hinv : ∀ u : Fin L, sw (sw u) = u := fun u => by
          dsimp only [sw]; split_ifs with h1 h2 <;> simp_all [hne12.symm]
        refine ⟨sw j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hinv j⟩
        · dsimp only [sw]; split_ifs <;> omega
        · dsimp only [sw]; split_ifs with hc1 hc2
          · subst hc1; rw [hZ_i1] at hj2; rw [hZ'_i2]
            cases hb1 : b ⟨y + 1, by omega⟩ <;> cases hb2 : b ⟨y + 2, by omega⟩ <;> simp_all
          · subst hc2; rw [hZ_i2] at hj2; rw [hZ'_i1]
            cases hb1 : b ⟨y + 1, by omega⟩ <;> cases hb2 : b ⟨y + 2, by omega⟩ <;> simp_all
          · rw [hZ_eq_other j hc1 hc2]; exact hj2
  have hpref_i1_eq : countTruePrefix Z' i₁.val = countTruePrefix Z i₁.val := by
    unfold countTruePrefix; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun hj => ?_
    rw [hZ_eq_other j (fun h => by rw [h] at hj; omega) (fun h => by rw [h] at hj; omega)]
  have hK_sub_c : K - 1 - countTruePrefix Z i₁.val = r_y := by
    have hbij_gt : (Finset.univ.filter (fun j : Fin L => i₂.val < j.val ∧ Z j = true)).card = r_y := by
      symm; dsimp only [r_y]; unfold countLe
      refine Finset.card_bij (fun k _ => ⟨L - 1 - k.val, by omega⟩) ?_ ?_ ?_
      · intro k hk; have ⟨hk1, hk2⟩ := (Finset.mem_filter.mp hk).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp [i₂]; omega, ?_⟩
        have hnlt : ¬ (L - 1 - k.val < L - B) := by omega
        simp only [Z, assembleZ_w274, hnlt, ↓reduceDIte]
        have hidx : (⟨L - 1 - (L - 1 - k.val), by omega⟩ : Fin B) = k := Fin.ext (by dsimp only; omega)
        rwa [hidx]
      · intro k₁ _ k₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
      · intro j hj; have ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
        have hnlt : ¬ (j.val < L - B) := by dsimp [i₂] at hj1; omega
        simp only [Z, assembleZ_w274, hnlt, ↓reduceDIte] at hj2
        refine ⟨⟨L - 1 - j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [i₂] at hj1 ⊢; omega, hj2⟩, ?_⟩
        ext; dsimp; omega
    have hmid : (Finset.univ.filter (fun j : Fin L => (j = i₁ ∨ j = i₂) ∧ Z j = true)).card = 1 := by
      cases hb1 : b ⟨y + 1, _⟩ <;> cases hb2 : b ⟨y + 2, _⟩
      · exact absurd (hb1.trans hb2.symm) hne_b
      · have heq : Finset.univ.filter (fun j : Fin L => (j = i₁ ∨ j = i₂) ∧ Z j = true) = {i₁} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, htr⟩; rfl; rw [hZ_i2, hb1] at htr; cases htr
          · rintro rfl; exact ⟨Or.inl rfl, by rw [hZ_i1, hb2]⟩
        rw [heq, Finset.card_singleton]
      · have heq : Finset.univ.filter (fun j : Fin L => (j = i₁ ∨ j = i₂) ∧ Z j = true) = {i₂} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, htr⟩; rw [hZ_i1, hb2] at htr; cases htr; rfl
          · rintro rfl; exact ⟨Or.inr rfl, by rw [hZ_i2, hb1]⟩
        rw [heq, Finset.card_singleton]
      · exact absurd (hb1.trans hb2.symm) hne_b
    have htot : countTruePrefix Z i₁.val + 1 + r_y = K := by
      rw [← hcntZ, ← hbij_gt, ← hmid]; unfold countTrue countTruePrefix
      rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
      · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
        · intro h
          by_cases h1 : j.val < i₁.val
          · left; left; exact ⟨h1, h⟩
          · by_cases h2 : j.val = i₁.val
            · left; right; exact ⟨Or.inl (Fin.ext h2), h⟩
            · by_cases h3 : j.val = i₂.val
              · left; right; exact ⟨Or.inr (Fin.ext h3), h⟩
              · right; exact ⟨by omega, h⟩
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with ⟨_, hlt, _⟩ | ⟨_, rfl | rfl, _⟩ <;> omega
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter] at h1 h2
        rcases h2.2.1 with rfl | rfl <;> omega
    omega
  have hcarry_diff : (carryTerras Z' : ℤ) - (carryTerras Z : ℤ) =
      σ * (3 : ℤ) ^ r_y * (2 : ℤ) ^ i₁.val := by
    unfold carryTerras; push_cast; rw [← Finset.sum_sub_distrib]
    have hsplit : ∀ f : Fin L → ℤ,
        ∑ i : Fin L, f i = f i₁ + f i₂ + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ i₂⟩), add_assoc]
    rw [hsplit]
    have hrest0 : ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
        ((if Z' i = true then (3 : ℤ) ^ (countTrue Z' - 1 - countTruePrefix Z' i.val) * (2 : ℤ) ^ i.val else 0) -
         (if Z i = true then (3 : ℤ) ^ (countTrue Z - 1 - countTruePrefix Z i.val) * (2 : ℤ) ^ i.val else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have h2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
      have h1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [hZ_eq_other i h1 h2, hcntZ', hcntZ, hpref_other i h1 h2, sub_self]
    rw [hrest0, add_zero, hcntZ', hcntZ]
    have hpref_i2_of : ∀ (f : Fin L → Bool), f i₁ = false → countTruePrefix f i₂.val = countTruePrefix f i₁.val := by
      intro f hf; unfold countTruePrefix; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨h1, h2⟩; refine ⟨?_, h2⟩
        by_contra hge; have heq : j = i₁ := Fin.ext (by omega)
        rw [heq, hf] at h2; cases h2
      · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    have h2pow : (2 : ℤ) ^ i₂.val = 2 * (2 : ℤ) ^ i₁.val := by rw [← hi12, pow_succ']
    cases hb1 : b ⟨y + 1, _⟩ <;> cases hb2 : b ⟨y + 2, _⟩
    · exact absurd (hb1.trans hb2.symm) hne_b
    · have hσ : σ = 1 := by simp [σ, hb1]
      have hZi1 : Z i₁ = true := by rw [hZ_i1, hb2]
      have hZi2 : Z i₂ = false := by rw [hZ_i2, hb1]
      have hZ'i1 : Z' i₁ = false := by rw [hZ'_i1, hb2]; rfl
      have hZ'i2 : Z' i₂ = true := by rw [hZ'_i2, hb1]; rfl
      rw [hσ, hZi1, hZi2, hZ'i1, hZ'i2, hpref_i2_of Z' hZ'i1, hpref_i1_eq, hK_sub_c, h2pow]; simp; ring
    · have hσ : σ = -1 := by simp [σ, hb1]
      have hZi1 : Z i₁ = false := by rw [hZ_i1, hb2]
      have hZi2 : Z i₂ = true := by rw [hZ_i2, hb1]
      have hZ'i1 : Z' i₁ = true := by rw [hZ'_i1, hb2]; rfl
      have hZ'i2 : Z' i₂ = false := by rw [hZ'_i2, hb1]; rfl
      rw [hσ, hZi1, hZi2, hZ'i1, hZ'i2, hpref_i2_of Z hZi1, hpref_i1_eq, hK_sub_c, h2pow]; simp; ring
    · exact absurd (hb1.trans hb2.symm) hne_b
  have hcarry_zmod : (carryTerras Z' : ZMod (3 ^ K)) =
      (carryTerras Z : ZMod (3 ^ K)) + (σ : ZMod (3 ^ K)) * (3 : ZMod (3 ^ K)) ^ r_y * (2 : ZMod (3 ^ K)) ^ i₁.val := by
    have hz : (((carryTerras Z' : ℤ) - (carryTerras Z : ℤ) : ℤ) : ZMod (3 ^ K)) =
        (((σ * (3 : ℤ) ^ r_y * (2 : ℤ) ^ i₁.val : ℤ)) : ZMod (3 ^ K)) :=
      congrArg (fun x : ℤ => (x : ZMod (3 ^ K))) hcarry_diff
    push_cast at hz; exact eq_add_of_sub_eq' hz
  have hu2 : IsUnit (2 : ZMod (3 ^ K)) :=
    (ZMod.isUnit_iff_coprime 2 (3 ^ K)).mpr ((by decide : Nat.Coprime 2 3).pow_right K)
  have h2_cancel : (2 : ZMod (3 ^ K)) ^ i₁.val * ((2 : ZMod (3 ^ K))⁻¹) ^ L =
      ((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹ := by
    have hL_split : L = i₁.val + (y + 3) := by dsimp [i₁]; omega
    have hL_pow : ((2 : ZMod (3 ^ K))⁻¹) ^ L =
        ((2 : ZMod (3 ^ K))⁻¹) ^ i₁.val * ((2 : ZMod (3 ^ K))⁻¹) ^ (y + 3) := by
      rw [← pow_add, ← hL_split]
    rw [hL_pow, ← mul_assoc, ← mul_pow, ZMod.mul_inv_of_unit _ hu2, one_pow, one_mul]
    apply (hu2.pow (y + 3)).mul_left_cancel
    rw [← mul_pow, ZMod.mul_inv_of_unit _ hu2, one_pow, ZMod.mul_inv_of_unit _ (hu2.pow (y + 3))]
  rw [hcarry_zmod, add_mul, mul_assoc, mul_assoc, h2_cancel, ← mul_assoc]

private lemma y0Terras_flipOn_w274 (L B K : ℕ) (hBL : B ≤ L)
    (b : Fin B → Bool) (suf : Fin (L - B) → Bool) (T : Finset ℕ)
    (hT : ∀ y ∈ T, isActiveWin9 b y) (hK_eq : K = countTrue suf + countTrue b) :
    (y0Terras (assembleZ_w274 L B hBL (flipOn_w274 b T) suf) : ZMod (3 ^ K)) =
    (y0Terras (assembleZ_w274 L B hBL b suf) : ZMod (3 ^ K)) +
    ∑ y ∈ T, ((if ∃ h : y + 1 < B, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1 : ℤ) : ZMod (3 ^ K)) *
      (3 : ZMod (3 ^ K)) ^ (countLe b y) * (((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹) := by
  induction T using Finset.induction_on with
  | empty =>
    have hf0 : flipOn_w274 b ∅ = b := by ext i; unfold flipOn_w274; simp
    rw [hf0, Finset.sum_empty, add_zero]
  | @insert y T' hyT' ih =>
    have hT' : ∀ z ∈ T', isActiveWin9 b z := fun z hz => hT z (Finset.mem_insert_of_mem hz)
    have hact_y : isActiveWin9 b y := hT y (Finset.mem_insert_self y T')
    have hflip_step : flipOn_w274 b (insert y T') = flipOn_w274 (flipOn_w274 b T') {y} := by
      ext i; unfold flipOn_w274
      by_cases hiy : i.val = y + 1 ∨ i.val = y + 2
      · have hnotT' : ¬ (∃ z ∈ T', i.val = z + 1 ∨ i.val = z + 2) := by
          rintro ⟨z, hz, hiz⟩
          have hgap := isActiveWin9_disjoint_w274 b y z hact_y (hT' z hz) (fun h => hyT' (h ▸ hz))
          rcases hiy with h1 | h1 <;> rcases hiz with h2 | h2 <;> omega
        simp [hiy, hnotT']
      · have hiff : (∃ z ∈ insert y T', i.val = z + 1 ∨ i.val = z + 2) ↔
            (∃ z ∈ T', i.val = z + 1 ∨ i.val = z + 2) := by
          constructor
          · rintro ⟨z, hz, hiz⟩; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact absurd hiz hiy
            · exact ⟨z, hz', hiz⟩
          · rintro ⟨z, hz, hiz⟩; exact ⟨z, Finset.mem_insert_of_mem hz, hiz⟩
        have hnoty : ¬ (∃ z ∈ ({y} : Finset ℕ), i.val = z + 1 ∨ i.val = z + 2) := by simpa using hiy
        simp only [hnoty, ↓reduceIte, hiff]
    have hact_y' : isActiveWin9 (flipOn_w274 b T') y := (isActiveWin9_flipOn_iff_w274 b T' hT' y).mpr hact_y
    have hK' : K = countTrue suf + countTrue (flipOn_w274 b T') := by
      rw [(flipOn_preserves_stats_w274 b T' hT').1]; exact hK_eq
    rw [hflip_step, y0Terras_flipSingle_w274 L B K y hBL (flipOn_w274 b T') suf hact_y' hK', ih hT',
      Finset.sum_insert hyT']
    have hry_eq : countLe (flipOn_w274 b T') y = countLe b y := by
      have hstats := (flipOn_preserves_stats_w274 b (insert y T') hT).2.2.1 y (Finset.mem_insert_self y T')
      have hle_eq : ∀ i : Fin B, i.val ≤ y → flipOn_w274 b (insert y T') i = flipOn_w274 b T' i := by
        intro i hi; rw [hflip_step]; unfold flipOn_w274
        have hnot : ¬ (∃ z ∈ ({y} : Finset ℕ), i.val = z + 1 ∨ i.val = z + 2) := by
          simp only [Finset.mem_singleton, exists_eq_left]; omega
        rw [ite_eq_right hnot]
      rw [← hstats]; unfold countLe; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hi => by rw [hle_eq i hi]
    have hb1_eq : flipOn_w274 b T' ⟨y + 1, by have := hact_y.2.1; omega⟩ = b ⟨y + 1, by have := hact_y.2.1; omega⟩ := by
      unfold flipOn_w274
      have hnot : ¬ (∃ z ∈ T', y + 1 = z + 1 ∨ y + 1 = z + 2) := by
        rintro ⟨z, hz, h | h⟩
        · have h_eq : y = z := by omega
          exact hyT' (h_eq.symm ▸ hz)
        · have := isActiveWin9_disjoint_w274 b y z hact_y (hT' z hz) (fun heq => hyT' (heq ▸ hz)); omega
      rw [ite_eq_right hnot]
    have hcond_eq : (if flipOn_w274 b T' ⟨y + 1, by have := hact_y.2.1; omega⟩ = false then (1 : ℤ) else -1) =
        (if ∃ h : y + 1 < B, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1) := by
      rw [hb1_eq]; by_cases hb : b ⟨y + 1, by have := hact_y.2.1; omega⟩ = false
      · simp [hb, show y + 1 < B by have := hact_y.2.1; omega]
      · simp [hb]
    rw [hry_eq, hcond_eq]; ring

private lemma reciprocity_cos_diff_w274 (E K R_pow v y r_y : ℕ) (ξ c_odd : ℤ)
    (hK : 1 ≤ K) (_hn_lo : 1 ≤ y + 3 + R_pow - v) (hn_hi : y + 3 + R_pow - v ≤ E)
    (hv_le : v ≤ y + 3 + R_pow)
    (hcong : (2 : ZMod (3 ^ K)) ^ R_pow * (ξ : ZMod (3 ^ K)) =
      (c_odd : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K)) ^ v) :
    let n := y + 3 + R_pow - v
    let z₀ : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ K
    let u_inv := (((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val
    |(|Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ r_y * (u_inv : ℝ) / (3 ^ K : ℝ)))| -
      |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^ r_y : ℤ) : ℝ) * (z₀.val : ℝ) / (2 ^ n : ℝ))|)| ≤
    4 * |(c_odd : ℝ)| * (3 : ℝ) ^ r_y / (3 : ℝ) ^ K := by
  intro n z₀ u_inv
  have h3K_pos : 0 < 3 ^ K := by positivity
  have h2n_pos : 0 < 2 ^ n := by positivity
  have h2E_pos : 0 < 2 ^ E := by positivity
  have : NeZero (3 ^ K) := ⟨h3K_pos.ne'⟩
  have : NeZero (2 ^ n) := ⟨h2n_pos.ne'⟩
  have : NeZero (2 ^ E) := ⟨h2E_pos.ne'⟩
  have hu2_3K : IsUnit (2 : ZMod (3 ^ K)) :=
    (ZMod.isUnit_iff_coprime 2 (3 ^ K)).mpr ((by decide : Nat.Coprime 2 3).pow_right K)
  have hu3_2n : IsUnit (3 : ZMod (2 ^ n)) :=
    (ZMod.isUnit_iff_coprime 3 (2 ^ n)).mpr ((by decide : Nat.Coprime 3 2).pow_right n)
  have hstep1 : (ξ : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹ =
      (c_odd : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ n)⁻¹ := by
    have hpow_eq : (2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow =
        (2 : ZMod (3 ^ K)) ^ n * (2 : ZMod (3 ^ K)) ^ v := by
      rw [← pow_add, ← pow_add]; congr 1; dsimp [n]; omega
    have hu_lhs : IsUnit ((2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow) :=
      (hu2_3K.pow _).mul (hu2_3K.pow _)
    have hmul : ((2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow) *
        ((ξ : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹) =
        ((2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow) *
        ((c_odd : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ n)⁻¹) := by
      have hl : ((2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow) *
          ((ξ : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹) =
          (2 : ZMod (3 ^ K)) ^ R_pow * (ξ : ZMod (3 ^ K)) := by
        calc _ = ((2 : ZMod (3 ^ K)) ^ (y + 3) * ((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹) *
              ((2 : ZMod (3 ^ K)) ^ R_pow * (ξ : ZMod (3 ^ K))) := by ring
          _ = 1 * _ := by rw [ZMod.mul_inv_of_unit _ (hu2_3K.pow _)]
          _ = _ := one_mul _
      have hr : ((2 : ZMod (3 ^ K)) ^ (y + 3) * (2 : ZMod (3 ^ K)) ^ R_pow) *
          ((c_odd : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ n)⁻¹) =
          (c_odd : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K)) ^ v := by
        rw [hpow_eq]
        calc _ = ((2 : ZMod (3 ^ K)) ^ n * ((2 : ZMod (3 ^ K)) ^ n)⁻¹) *
              ((c_odd : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K)) ^ v) := by ring
          _ = 1 * _ := by rw [ZMod.mul_inv_of_unit _ (hu2_3K.pow _)]
          _ = _ := one_mul _
      rw [hl, hr]; exact hcong
    exact hu_lhs.mul_left_cancel hmul
  set w_inv : ℕ := (((2 : ZMod (3 ^ K)) ^ n)⁻¹).val
  have hw_mul : ((2 ^ n * w_inv : ℕ) : ZMod (3 ^ K)) = 1 := by
    push_cast; dsimp only [w_inv]; rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ (hu2_3K.pow n)]
  have hw_pos : 1 ≤ 2 ^ n * w_inv := by
    by_contra h0; have hz : 2 ^ n * w_inv = 0 := by omega
    rw [hz, Nat.cast_zero] at hw_mul
    have : Fact (1 < 3 ^ K) := ⟨by have : 3 ≤ 3 ^ K := le_self_pow₀ (by norm_num) (by omega); omega⟩
    have hv := congrArg ZMod.val hw_mul; rw [ZMod.val_zero, ZMod.val_one] at hv; omega
  have hdvd_3K : 3 ^ K ∣ (2 ^ n * w_inv - 1) := by
    have h0 : ((2 ^ n * w_inv - 1 : ℕ) : ZMod (3 ^ K)) = 0 := by
      rw [Nat.cast_sub hw_pos, hw_mul, Nat.cast_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp h0
  obtain ⟨w_rec, hw_rec⟩ := hdvd_3K
  have hrec_eq : 2 ^ n * w_inv = 1 + w_rec * 3 ^ K := by rw [mul_comm w_rec]; omega
  have hw_mod_2n : (w_rec : ZMod (2 ^ n)) = (z₀.val : ZMod (2 ^ n)) := by
    have hz_cast : (z₀.val : ZMod (2 ^ n)) = -((3 : ZMod (2 ^ n))⁻¹) ^ K := by
      have hdvd : 2 ^ n ∣ 2 ^ E := pow_dvd_pow 2 hn_hi
      have h1 := map_natCast (ZMod.castHom hdvd (ZMod (2 ^ n))) z₀.val
      rw [ZMod.natCast_zmod_val] at h1; rw [← h1]; dsimp only [z₀]; rw [map_neg, map_pow]
      have hinv : ZMod.castHom hdvd (ZMod (2 ^ n)) ((3 : ZMod (2 ^ E))⁻¹) = (3 : ZMod (2 ^ n))⁻¹ := by
        have hu3E : IsUnit (3 : ZMod (2 ^ E)) :=
          (ZMod.isUnit_iff_coprime 3 (2 ^ E)).mpr ((by decide : Nat.Coprime 3 2).pow_right E)
        apply hu3_2n.mul_left_cancel
        have h3 := congrArg (ZMod.castHom hdvd (ZMod (2 ^ n))) (ZMod.mul_inv_of_unit (3 : ZMod (2 ^ E)) hu3E)
        rw [map_mul, map_one, map_ofNat] at h3; rw [h3, ZMod.mul_inv_of_unit _ hu3_2n]
      rw [hinv]
    rw [hz_cast]
    have hmul3 : (w_rec : ZMod (2 ^ n)) * (3 : ZMod (2 ^ n)) ^ K = -1 := by
      have h := congrArg (fun m : ℕ => (m : ZMod (2 ^ n))) hrec_eq
      push_cast at h
      rw [show (2 : ZMod (2 ^ n)) ^ n = ((2 ^ n : ℕ) : ZMod (2 ^ n)) by push_cast; rfl,
        ZMod.natCast_self, zero_mul] at h
      exact eq_neg_of_add_eq_zero_right h.symm
    have := congrArg (· * ((3 : ZMod (2 ^ n))⁻¹) ^ K) hmul3
    rw [mul_assoc, ← mul_pow, ZMod.mul_inv_of_unit _ hu3_2n, one_pow, mul_one, neg_one_mul] at this
    exact this
  have hint_diff : ∃ k : ℤ,
      ((ξ : ℝ) * (3 : ℝ) ^ r_y * (u_inv : ℝ) / (3 ^ K : ℝ)) -
      (((c_odd * (3 : ℤ) ^ r_y : ℤ) : ℝ) * (z₀.val : ℝ) / (2 ^ n : ℝ)) =
      (k : ℝ) + ((c_odd : ℝ) * (3 : ℝ) ^ r_y) / ((2 ^ n : ℝ) * (3 ^ K : ℝ)) := by
    have hd1 : ((3 ^ K : ℕ) : ℤ) ∣ (ξ * (u_inv : ℤ) - c_odd * (w_inv : ℤ)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast; dsimp only [u_inv, w_inv]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hstep1, sub_self]
    obtain ⟨k₁, hk₁⟩ := hd1
    have hd2 : ((2 ^ n : ℕ) : ℤ) ∣ ((w_rec : ℤ) - (z₀.val : ℤ)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast; exact sub_eq_zero.mpr hw_mod_2n
    obtain ⟨k₂, hk₂⟩ := hd2
    refine ⟨k₁ * (3 : ℤ) ^ r_y + c_odd * (3 : ℤ) ^ r_y * k₂, ?_⟩
    have hrec_R : (w_inv : ℝ) / (3 ^ K : ℝ) = (w_rec : ℝ) / (2 ^ n : ℝ) + 1 / ((2 ^ n : ℝ) * (3 ^ K : ℝ)) := by
      have hR : (2 ^ n : ℝ) * (w_inv : ℝ) = 1 + (w_rec : ℝ) * (3 ^ K : ℝ) := by exact_mod_cast hrec_eq
      field_simp [(by positivity : (3 ^ K : ℝ) ≠ 0), (by positivity : (2 ^ n : ℝ) ≠ 0)]; linarith
    have hk1_R : (ξ : ℝ) * (u_inv : ℝ) = (c_odd : ℝ) * (w_inv : ℝ) + (3 ^ K : ℝ) * (k₁ : ℝ) := by
      have h1 : (ξ : ℝ) * (u_inv : ℝ) - (c_odd : ℝ) * (w_inv : ℝ) = (3 ^ K : ℝ) * (k₁ : ℝ) := by exact_mod_cast hk₁
      linarith
    have hk2_R : (w_rec : ℝ) = (z₀.val : ℝ) + (2 ^ n : ℝ) * (k₂ : ℝ) := by
      have h2 : (w_rec : ℝ) - (z₀.val : ℝ) = (2 ^ n : ℝ) * (k₂ : ℝ) := by exact_mod_cast hk₂
      linarith
    have h1 : (ξ : ℝ) * (3 : ℝ) ^ r_y * (u_inv : ℝ) / (3 ^ K : ℝ) =
        (k₁ : ℝ) * (3 : ℝ) ^ r_y + (c_odd : ℝ) * (3 : ℝ) ^ r_y * ((w_inv : ℝ) / (3 ^ K : ℝ)) := by
      have h3K_ne : (3 ^ K : ℝ) ≠ 0 := by positivity
      calc (ξ : ℝ) * (3 : ℝ) ^ r_y * (u_inv : ℝ) / (3 ^ K : ℝ)
          = ((ξ : ℝ) * (u_inv : ℝ)) * (3 : ℝ) ^ r_y / (3 ^ K : ℝ) := by ring
        _ = ((c_odd : ℝ) * (w_inv : ℝ) + (3 ^ K : ℝ) * (k₁ : ℝ)) * (3 : ℝ) ^ r_y / (3 ^ K : ℝ) := by rw [hk1_R]
        _ = _ := by field_simp [h3K_ne]; ring
    rw [h1, hrec_R, hk2_R]; push_cast
    field_simp [(by positivity : (2 ^ n : ℝ) ≠ 0), (by positivity : (3 ^ K : ℝ) ≠ 0)]; ring
  obtain ⟨k, hk⟩ := hint_diff
  set θ₁ : ℝ := (ξ : ℝ) * (3 : ℝ) ^ r_y * (u_inv : ℝ) / (3 ^ K : ℝ)
  set θ₂ : ℝ := ((c_odd * (3 : ℤ) ^ r_y : ℤ) : ℝ) * (z₀.val : ℝ) / (2 ^ n : ℝ)
  set δ : ℝ := ((c_odd : ℝ) * (3 : ℝ) ^ r_y) / ((2 ^ n : ℝ) * (3 ^ K : ℝ))
  have hθ1 : θ₁ = θ₂ + (k : ℝ) + δ := by linarith
  have hcos_per : |Real.cos (Real.pi * (θ₂ + (k : ℝ)))| = |Real.cos (Real.pi * θ₂)| := by
    rw [mul_add, mul_comm Real.pi (k : ℝ), abs_cos_add_int_pi_w274]
  have hθ2_eq : Real.pi * ((c_odd * (3 : ℤ) ^ r_y : ℤ) : ℝ) * (z₀.val : ℝ) / (2 ^ n : ℝ) = Real.pi * θ₂ := by
    dsimp [θ₂]; ring
  rw [hθ2_eq, hθ1, ← hcos_per]
  calc |(|Real.cos (Real.pi * (θ₂ + (k : ℝ) + δ))| - |Real.cos (Real.pi * (θ₂ + (k : ℝ)))|)|
      ≤ |Real.cos (Real.pi * (θ₂ + (k : ℝ) + δ)) - Real.cos (Real.pi * (θ₂ + (k : ℝ)))| :=
        abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ |Real.pi * (θ₂ + (k : ℝ) + δ) - Real.pi * (θ₂ + (k : ℝ))| := Real.abs_cos_sub_cos_le _ _
    _ = Real.pi * |δ| := by rw [show Real.pi * (θ₂ + (k : ℝ) + δ) - Real.pi * (θ₂ + (k : ℝ)) = Real.pi * δ by ring,
        abs_mul, abs_of_pos Real.pi_pos]
    _ ≤ 4 * (|(c_odd : ℝ)| * (3 : ℝ) ^ r_y / (3 : ℝ) ^ K) := by
        have hδ : |δ| ≤ |(c_odd : ℝ)| * (3 : ℝ) ^ r_y / (3 : ℝ) ^ K := by
          dsimp only [δ]
          rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ r_y),
            abs_of_pos (by positivity : (0 : ℝ) < (2 ^ n : ℝ) * (3 ^ K : ℝ))]
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          have h2n1 : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ n)
          nlinarith [show (0 : ℝ) < (3 : ℝ) ^ K by positivity]
        calc Real.pi * |δ| ≤ 4 * |δ| := mul_le_mul_of_nonneg_right (le_of_lt Real.pi_lt_four) (abs_nonneg _)
          _ ≤ 4 * (|(c_odd : ℝ)| * (3 : ℝ) ^ r_y / (3 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hδ (by norm_num)
    _ = 4 * |(c_odd : ℝ)| * (3 : ℝ) ^ r_y / (3 : ℝ) ^ K := by ring

private lemma abs_prod_sub_prod_le_sum_w274 {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have ha' : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hpa1 : |∏ i ∈ s, a i| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i hi => (ha' i hi).1)]
      simpa using prod_le_prod_real_w274 s a (fun _ => 1) (fun i hi => (ha' i hi).1) (fun i hi => (ha' i hi).2)
    have hbx1 : |b x| ≤ 1 := by
      have ⟨h1, h2⟩ := hb x (Finset.mem_insert_self x s); rw [abs_of_nonneg h1]; exact h2
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    calc |(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)|
        ≤ |(a x - b x) * ∏ i ∈ s, a i| + |b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := abs_add_le _ _
      _ = |a x - b x| * |∏ i ∈ s, a i| + |b x| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by rw [abs_mul, abs_mul]
      _ ≤ |a x - b x| * 1 + 1 * ∑ i ∈ s, |a i - b i| :=
          add_le_add (mul_le_mul_of_nonneg_left hpa1 (abs_nonneg _))
            (mul_le_mul hbx1 (ih ha' hb') (abs_nonneg _) (by norm_num))
      _ = |a x - b x| + ∑ i ∈ s, |a i - b i| := by ring

private lemma EKL_swap_reciprocity_YE_bound_w274
    (E L B_end A₀ B_eff R_pow v u : ℕ) (ξ c_odd : ℤ)
    (hL : 100 ≤ L) (hB_half : 2 * B_end ≤ L) (hA0_ge5 : 5 ≤ A₀) (hBeff_lt : B_eff + 3 < B_end)
    (hAB : A₀ ≤ B_eff) (hscale_lo : 1 + v ≤ A₀ + 3 + R_pow) (hscale_hi : B_eff + 3 + R_pow - v ≤ E)
    (hKL : K_star L + u < L) (hu_small : 8 * (u + 1) ^ 2 ≤ L)
    (hcong : (2 : ZMod (3 ^ (K_star L + u))) ^ R_pow * (ξ : ZMod (3 ^ (K_star L + u))) =
      (c_odd : ZMod (3 ^ (K_star L + u))) * (2 : ZMod (3 ^ (K_star L + u))) ^ v) :
    let K := K_star L + u
    let z₀ : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ K
    ‖(1 / ((EKL_set L K).card : ℂ)) *
      ∑ Z ∈ EKL_set L K, eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
    800 * YE_polylog E B_end A₀ B_eff R_pow v u c_odd z₀ +
      3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := by
  intro K z₀
  obtain ⟨hth_lo, hth_hi, hp_lo, hp_hi, hq_lo, _, _, _⟩ := theta_p_q_brackets_w274
  have hth_pos : 0 < θ_c := by linarith
  have hBL_lt : B_end < L := by omega
  have hBL_le : B_end ≤ L := le_of_lt hBL_lt
  set d₀ : ℝ := (K : ℝ) * θ_c - (L : ℝ)
  set x₀ : ℝ := ((u : ℝ) + 1) * θ_c
  have hd0_lo : (u : ℝ) * θ_c < d₀ := by
    have hceil : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil _
    have hKst : (L : ℝ) ≤ (K_star L : ℝ) * θ_c := (div_le_iff₀ hth_pos).mp hceil
    have hne := K_mul_theta_ne_L_w274 (K_star L) L (by omega)
    have hlt : (L : ℝ) < (K_star L : ℝ) * θ_c := lt_of_le_of_ne hKst hne.symm
    dsimp only [d₀, K]; push_cast; linarith
  have hd0_pos : 0 < d₀ := lt_of_le_of_lt (by positivity) hd0_lo
  have hd0_hi : d₀ < x₀ := by
    have hlt : (K_star L : ℝ) < (L : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (K_star L : ℝ) * θ_c < (L : ℝ) + θ_c := by
      have := mul_lt_mul_of_pos_right hlt hth_pos
      rwa [add_mul, div_mul_cancel₀ _ hth_pos.ne', one_mul] at this
    dsimp only [d₀, x₀, K]; push_cast; linarith
  have hK_pos : 1 ≤ K := by
    have : 0 < (K : ℝ) * θ_c := by linarith [show (0 : ℝ) < (L : ℝ) by positivity]
    have hK0 : 0 < (K : ℝ) := pos_of_mul_pos_left this hth_pos.le
    exact_mod_cast Nat.pos_of_ne_zero (by intro h0; rw [h0, Nat.cast_zero] at hK0; linarith)
  have hEKL_prob_pos : 0 < EKL_prob L K := by
    have hlo := (Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_skip_free_cycle_lemma_EKL_lower
      L K (by omega) hKL hd0_pos).2
    exact lt_of_lt_of_le (by positivity) hlo
  set wK : ℝ := p_c ^ K * (1 - p_c) ^ (L - K)
  have hwK_pos : 0 < wK := by dsimp [wK]; exact mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)
  have hEKL_prob_eq : EKL_prob L K = ((EKL_set L K).card : ℝ) * wK := by
    unfold EKL_prob
    have hconst : ∀ Z ∈ EKL_set L K, bernWeight p_c Z = wK := fun Z hZ => by
      have hc := (Finset.mem_filter.mp hZ).2.1; unfold bernWeight; rw [hc]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hrewrite_sum : (1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ)) =
      (1 / (EKL_prob L K : ℂ)) *
        ∑ b : Fin B_end → Bool,
          if countTrue b ≤ K ∧ prefSurv d₀ b then
            (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
              (bernWeight p_c suf : ℂ) *
                eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ))
          else 0 := by
    have hwK_ne : (wK : ℂ) ≠ 0 := by exact_mod_cast hwK_pos.ne'
    have hprob_eq_C : (EKL_prob L K : ℂ) = ((EKL_set L K).card : ℂ) * (wK : ℂ) := by exact_mod_cast hEKL_prob_eq
    rw [hprob_eq_C, show (1 : ℂ) / (((EKL_set L K).card : ℂ) * (wK : ℂ)) *
        (∑ b : Fin B_end → Bool, if countTrue b ≤ K ∧ prefSurv d₀ b then
          (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
            (bernWeight p_c suf : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ))
         else 0) =
      (1 / ((EKL_set L K).card : ℂ)) * ((1 / (wK : ℂ)) *
        ∑ b : Fin B_end → Bool, if countTrue b ≤ K ∧ prefSurv d₀ b then
          (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
            (bernWeight p_c suf : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ))
         else 0) by ring]
    congr 1
    rw [eq_comm, mul_comm, ← div_eq_mul_one_div, div_eq_iff hwK_ne, Finset.sum_mul]
    have hsum_eq : ∑ b : Fin B_end → Bool,
        (if countTrue b ≤ K ∧ prefSurv d₀ b then
          (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
            (bernWeight p_c suf : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ))
         else 0) =
        ∑ p : (Fin B_end → Bool) × (Fin (L - B_end) → Bool),
          if assembleZ_w274 L B_end hBL_le p.1 p.2 ∈ EKL_set L K then
            (bernWeight p_c (assembleZ_w274 L B_end hBL_le p.1 p.2) : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le p.1 p.2) : ℝ) / (3 ^ K : ℝ))
          else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : countTrue b ≤ K ∧ prefSurv d₀ b
      · rw [ite_eq_left hb, Finset.mul_sum]
        have hfilt_suf : EKL_set (L - B_end) (K - countTrue b) =
            Finset.univ.filter (fun suf => suf ∈ EKL_set (L - B_end) (K - countTrue b)) := by ext s; simp
        rw [hfilt_suf, Finset.sum_filter]
        refine Finset.sum_congr rfl fun suf _ => ?_
        have hmem_iff := mem_EKL_assembleZ_iff_w274 L B_end K hBL_lt hd0_pos b suf
        by_cases hsuf : suf ∈ EKL_set (L - B_end) (K - countTrue b)
        · have hmem : assembleZ_w274 L B_end hBL_le b suf ∈ EKL_set L K := hmem_iff.mpr ⟨hb.1, hb.2, hsuf⟩
          simp only [hsuf, hmem, ↓reduceIte]
          rw [bernWeight_assembleZ_w274 L B_end hBL_le b suf]; push_cast; ring
        · have hnot : assembleZ_w274 L B_end hBL_le b suf ∉ EKL_set L K := fun h => hsuf (hmem_iff.mp h).2.2
          simp only [hsuf, hnot, ↓reduceIte]
      · rw [ite_eq_right hb]; symm
        refine Finset.sum_eq_zero fun suf _ => ?_
        have hnot : assembleZ_w274 L B_end hBL_le b suf ∉ EKL_set L K := by
          rw [mem_EKL_assembleZ_iff_w274 L B_end K hBL_lt hd0_pos b suf]
          exact fun h => hb ⟨h.1, h.2.1⟩
        simp only [hnot, ↓reduceIte]
    rw [hsum_eq]
    let eAsm : ((Fin B_end → Bool) × (Fin (L - B_end) → Bool)) ≃ (Fin L → Bool) :=
      { toFun := fun p => assembleZ_w274 L B_end hBL_le p.1 p.2
        invFun := fun Z => (fun i => Z ⟨L - 1 - i.val, by omega⟩, fun j => Z ⟨j.val, by omega⟩)
        left_inv := fun ⟨b, suf⟩ => by
          ext i
          · dsimp only [assembleZ_w274]
            have hnlt : ¬ (L - 1 - i.val < L - B_end) := by omega
            simp only [hnlt, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
          · dsimp only [assembleZ_w274]; simp [i.isLt]
        right_inv := fun Z => by
          ext i; dsimp only [assembleZ_w274]; split_ifs with hlt
          · rfl
          · congr 1; exact Fin.ext (by dsimp only; omega) }
    rw [Fintype.sum_equiv eAsm
      (fun p => if assembleZ_w274 L B_end hBL_le p.1 p.2 ∈ EKL_set L K then
        (bernWeight p_c (assembleZ_w274 L B_end hBL_le p.1 p.2) : ℂ) *
          eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le p.1 p.2) : ℝ) / (3 ^ K : ℝ)) else 0)
      (fun Z : Fin L → Bool =>
        if Z ∈ EKL_set L K then (bernWeight p_c Z : ℂ) * eTorus ((ξ : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ)) else 0)
      (fun _ => rfl)]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun Z : Fin L → Bool => Z ∈ EKL_set L K) = EKL_set L K := by ext Z; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun Z hZ => ?_
    have hc := (Finset.mem_filter.mp hZ).2.1
    have hbw : bernWeight p_c Z = wK := by unfold bernWeight; rw [hc]
    rw [hbw]; ring
  rw [hrewrite_sum]
  let S_act (b : Fin B_end → Bool) : Finset ℕ := (Finset.Icc A₀ B_eff).filter (fun y => isActiveWin9 b y)
  have hSact_inv : ∀ (b : Fin B_end → Bool) (T : Finset ℕ), T ⊆ S_act b → S_act (flipOn_w274 b T) = S_act b := by
    intro b T hT; ext y; simp only [S_act, Finset.mem_filter, Finset.mem_Icc]
    refine and_congr_right fun _ => isActiveWin9_flipOn_iff_w274 b T
      (fun z hz => (Finset.mem_filter.mp (hT hz)).2) y
  let F_b (b : Fin B_end → Bool) : ℂ :=
    if countTrue b ≤ K ∧ prefSurv d₀ b then
      (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
        (bernWeight p_c suf : ℂ) *
          eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ))
    else 0
  have hdouble : ∑ b : Fin B_end → Bool, F_b b =
      ∑ b : Fin B_end → Bool, (1 / (2 ^ (S_act b).card : ℂ)) *
        ∑ T ∈ (S_act b).powerset, F_b (flipOn_w274 b T) := by
    calc ∑ b : Fin B_end → Bool, F_b b
        = ∑ b : Fin B_end → Bool, ∑ T ∈ (Finset.Icc A₀ B_eff).powerset,
            if T ⊆ S_act b then (1 / (2 ^ (S_act b).card : ℂ)) * F_b b else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_filter]
          have hfilt : (Finset.Icc A₀ B_eff).powerset.filter (fun T => T ⊆ S_act b) = (S_act b).powerset := by
            ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨fun h => h.2, fun h => ⟨le_trans h (Finset.filter_subset _ _), h⟩⟩
          rw [hfilt, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            ← mul_assoc, mul_one_div_cancel (pow_ne_zero _ two_ne_zero : (2 : ℂ) ^ (S_act b).card ≠ 0), one_mul]
      _ = ∑ T ∈ (Finset.Icc A₀ B_eff).powerset, ∑ b : Fin B_end → Bool,
            if T ⊆ S_act b then (1 / (2 ^ (S_act b).card : ℂ)) * F_b b else 0 := Finset.sum_comm
      _ = ∑ T ∈ (Finset.Icc A₀ B_eff).powerset, ∑ b : Fin B_end → Bool,
            if T ⊆ S_act b then (1 / (2 ^ (S_act b).card : ℂ)) * F_b (flipOn_w274 b T) else 0 := by
          refine Finset.sum_congr rfl fun T _ => ?_
          let eFlip : (Fin B_end → Bool) ≃ (Fin B_end → Bool) :=
            { toFun := fun b => flipOn_w274 b T
              invFun := fun b => flipOn_w274 b T
              left_inv := fun b => flipOn_invol_w274 b T
              right_inv := fun b => flipOn_invol_w274 b T }
          refine Fintype.sum_equiv eFlip _ _ fun b => ?_
          dsimp only [eFlip, Equiv.coe_fn_mk]
          by_cases hT : T ⊆ S_act b
          · have hS := hSact_inv b T hT
            have hT' : T ⊆ S_act (flipOn_w274 b T) := hS.symm ▸ hT
            rw [ite_eq_left hT, ite_eq_left hT', hS, flipOn_invol_w274]
          · have hT' : ¬ (T ⊆ S_act (flipOn_w274 b T)) := fun h => by
              have hS := hSact_inv (flipOn_w274 b T) T h
              rw [flipOn_invol_w274] at hS; exact hT (hS ▸ h)
            rw [ite_eq_right hT, ite_eq_right hT']
      _ = ∑ b : Fin B_end → Bool, ∑ T ∈ (Finset.Icc A₀ B_eff).powerset,
            if T ⊆ S_act b then (1 / (2 ^ (S_act b).card : ℂ)) * F_b (flipOn_w274 b T) else 0 := Finset.sum_comm
      _ = ∑ b : Fin B_end → Bool, (1 / (2 ^ (S_act b).card : ℂ)) *
            ∑ T ∈ (S_act b).powerset, F_b (flipOn_w274 b T) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          have hfilt : (Finset.Icc A₀ B_eff).powerset.filter (fun T => T ⊆ S_act b) = (S_act b).powerset := by
            ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨fun h => h.2, fun h => ⟨le_trans h (Finset.filter_subset _ _), h⟩⟩
          rw [hfilt]
  have horbit_bound : ∀ b : Fin B_end → Bool,
      ‖(1 / (2 ^ (S_act b).card : ℂ)) * ∑ T ∈ (S_act b).powerset, F_b (flipOn_w274 b T)‖ ≤
      if countTrue b ≤ K ∧ prefSurv d₀ b then
        bitProb b * EKL_prob (L - B_end) (K - countTrue b) *
          ∏ y ∈ S_act b,
            |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ (countLe b y) *
              ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))|
      else 0 := by
    intro b
    by_cases hb : countTrue b ≤ K ∧ prefSurv d₀ b
    · rw [ite_eq_left hb]
      have hF_T : ∀ T ∈ (S_act b).powerset, F_b (flipOn_w274 b T) =
          (bitProb b : ℂ) * ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b),
            (bernWeight p_c suf : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le (flipOn_w274 b T) suf) : ℝ) / (3 ^ K : ℝ)) := by
        intro T hT
        have hTact : ∀ y ∈ T, isActiveWin9 b y := fun y hy => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hy)).2
        have ⟨hcnt, hprob, _, hsurv⟩ := flipOn_preserves_stats_w274 b T hTact
        dsimp only [F_b]; rw [hcnt, hprob, hsurv d₀ hd0_pos, ite_eq_left hb]
      rw [Finset.sum_congr rfl hF_T, ← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm (1 / _), mul_assoc]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bitProb_nonneg_w274 b), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (bitProb_nonneg_w274 b)
      rw [Finset.mul_sum]; refine le_trans (norm_sum_le _ _) ?_
      have hEKL_sum : EKL_prob (L - B_end) (K - countTrue b) *
            ∏ y ∈ S_act b, |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ (countLe b y) *
              ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))| =
          ∑ suf ∈ EKL_set (L - B_end) (K - countTrue b), bernWeight p_c suf *
            ∏ y ∈ S_act b, |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ (countLe b y) *
              ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))| := by
        unfold EKL_prob; rw [Finset.sum_mul]
      rw [hEKL_sum]; refine Finset.sum_le_sum fun suf hsuf => ?_
      have hsuf_cnt : countTrue suf = K - countTrue b := (Finset.mem_filter.mp hsuf).2.1
      have hK_eq : K = countTrue suf + countTrue b := by have := hb.1; omega
      have hbw_nn : 0 ≤ bernWeight p_c suf := by
        unfold bernWeight; exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
      let θ_of (y : ℕ) : ℝ :=
        ((if ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1 : ℤ) : ℝ) *
        ((ξ : ℝ) * (3 : ℝ) ^ (countLe b y) * ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ))
      have heT_T : ∀ T ∈ (S_act b).powerset,
          eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le (flipOn_w274 b T) suf) : ℝ) / (3 ^ K : ℝ)) =
          eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ)) *
            ∏ y ∈ T, eTorus (θ_of y) := by
        intro T hT
        have hTact : ∀ y ∈ T, isActiveWin9 b y := fun y hy => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hy)).2
        have hy0 := y0Terras_flipOn_w274 L B_end K hBL_le b suf T hTact hK_eq
        have hdiff_zmod : ((ξ : ZMod (3 ^ K)) * (y0Terras (assembleZ_w274 L B_end hBL_le (flipOn_w274 b T) suf) : ZMod (3 ^ K))) -
            ((ξ : ZMod (3 ^ K)) * (y0Terras (assembleZ_w274 L B_end hBL_le b suf) : ZMod (3 ^ K)) +
              ∑ y ∈ T, (ξ : ZMod (3 ^ K)) *
                ((if ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1 : ℤ) : ZMod (3 ^ K)) *
                (3 : ZMod (3 ^ K)) ^ (countLe b y) * (((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹)) = 0 := by
          rw [hy0, mul_add, Finset.mul_sum]; simp_rw [← mul_assoc]; exact sub_self _
        have hdvd : ((3 ^ K : ℕ) : ℤ) ∣
            (ξ * (y0Terras (assembleZ_w274 L B_end hBL_le (flipOn_w274 b T) suf) : ℤ) -
              (ξ * (y0Terras (assembleZ_w274 L B_end hBL_le b suf) : ℤ) +
                ∑ y ∈ T, ξ * (if ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1) *
                  (3 : ℤ) ^ (countLe b y) * ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℤ))) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          push_cast; simp_rw [ZMod.natCast_zmod_val]
          convert hdiff_zmod using 2
          congr 1; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
        obtain ⟨k_int, hk_int⟩ := hdvd
        have hangle : (ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le (flipOn_w274 b T) suf) : ℝ) / (3 ^ K : ℝ) =
            (k_int : ℝ) + ((ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ) +
              ∑ y ∈ T, θ_of y) := by
          have hkR : (ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le (flipOn_w274 b T) suf) : ℝ) =
              (3 ^ K : ℝ) * (k_int : ℝ) +
              ((ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le b suf) : ℝ) +
                ∑ y ∈ T, (ξ : ℝ) * ((if ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1 : ℤ) : ℝ) *
                  (3 : ℝ) ^ (countLe b y) * ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ)) := by
            have h1 : (ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le (flipOn_w274 b T) suf) : ℝ) -
                ((ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le b suf) : ℝ) +
                  ∑ y ∈ T, (ξ : ℝ) * ((if ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false then (1 : ℤ) else -1 : ℤ) : ℝ) *
                    (3 : ℝ) ^ (countLe b y) * ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ)) = (3 ^ K : ℝ) * (k_int : ℝ) := by
              exact_mod_cast hk_int
            linarith
          rw [hkR, add_div, mul_div_cancel_left₀ _ (by positivity), add_div, Finset.sum_div]
          congr 2; refine Finset.sum_congr rfl fun y _ => by dsimp only [θ_of]; ring
        have hprod_eT : ∀ S : Finset ℕ, eTorus (∑ y ∈ S, θ_of y) = ∏ y ∈ S, eTorus (θ_of y) := fun S => by
          induction S using Finset.induction_on with
          | empty => simp [eTorus_zero_w274]
          | @insert y s hys ihs => rw [Finset.sum_insert hys, Finset.prod_insert hys, eTorus_add_w274, ihs]
        rw [hangle, eTorus_add_w274, eTorus_int_w274, one_mul, eTorus_add_w274, hprod_eT T]
      have hfac_suf : (1 / (2 ^ (S_act b).card : ℂ)) *
            ∑ T ∈ (S_act b).powerset, (bernWeight p_c suf : ℂ) *
              eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le (flipOn_w274 b T) suf) : ℝ) / (3 ^ K : ℝ)) =
          (bernWeight p_c suf : ℂ) *
            eTorus ((ξ : ℝ) * (y0Terras (assembleZ_w274 L B_end hBL_le b suf) : ℝ) / (3 ^ K : ℝ)) *
            ∏ y ∈ S_act b, ((1 + eTorus (θ_of y)) / 2) := by
        rw [Finset.sum_congr rfl fun T hT => by rw [heT_T T hT]]
        simp_rw [← mul_assoc, ← Finset.mul_sum, ← Finset.prod_one_add]
        rw [Finset.prod_div_distrib, Finset.prod_const]; ring
      rw [hfac_suf, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbw_nn,
        eTorus_norm_w274, mul_one, norm_prod]
      refine mul_le_mul_of_nonneg_left (le_of_eq (Finset.prod_congr rfl fun y _ => ?_)) hbw_nn
      rw [norm_one_add_eTorus_div_two_w274]; dsimp only [θ_of]
      by_cases hsign : ∃ h : y + 1 < B_end, b ⟨y + 1, h⟩ = false
      · simp [hsign]
      · simp [hsign, Real.cos_neg]
    · rw [ite_eq_right hb]
      have hzero : ∑ T ∈ (S_act b).powerset, F_b (flipOn_w274 b T) = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have hTact : ∀ y ∈ T, isActiveWin9 b y := fun y hy => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hy)).2
        have ⟨hcnt, _, _, hsurv⟩ := flipOn_preserves_stats_w274 b T hTact
        dsimp only [F_b]; rw [hcnt, hsurv d₀ hd0_pos, ite_eq_right hb]
      rw [hzero, mul_zero, norm_zero]
  have hRN_const : ∀ b : Fin B_end → Bool, countTrue b ≤ K → prefSurv d₀ b →
      EKL_prob (L - B_end) (K - countTrue b) / EKL_prob L K ≤
      800 * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1)) := by
    intro b hbK hsurv
    have hm_pos : 0 < ((K - countTrue b : ℕ) : ℝ) * θ_c - ((L - B_end : ℕ) : ℝ) := by
      have hB := hsurv B_end le_rfl; unfold prefHeight at hB
      have hcnt_eq : (Finset.univ.filter (fun i : Fin B_end => i.val < B_end ∧ b i = true)).card = countTrue b := by
        unfold countTrue; congr 1; ext i; simp
      rw [hcnt_eq] at hB; rw [Nat.cast_sub hbK, Nat.cast_sub hBL_le]; dsimp only [d₀] at hB; linarith
    by_cases hm_le : K - countTrue b ≤ L - B_end
    · have hm1 : 1 ≤ K - countTrue b := by
        by_contra h0; have hm0 : K - countTrue b = 0 := by omega
        rw [hm0, Nat.cast_zero, zero_mul] at hm_pos
        have : (0 : ℝ) < ((L - B_end : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - B_end)
        linarith
      have hRN := Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_explicit_ballot_RN_and_geom_K_tail.1
        L K (L - B_end) (K - countTrue b) (by omega) hKL hd0_pos (by omega) hm1 hm_le hm_pos
      have hL_ratio : ((L : ℝ) / ((L - B_end : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) ≤ 3 := by
        have hle2 : (L : ℝ) / ((L - B_end : ℕ) : ℝ) ≤ 2 := by
          rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < L - B_end))]
          have : L ≤ 2 * (L - B_end) := by omega
          exact_mod_cast this
        calc ((L : ℝ) / ((L - B_end : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)
            ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hle2 (by norm_num)
          _ ≤ 3 := by
              rw [show (3 : ℝ) / 2 = (3 : ℝ) * (1 / 2) by norm_num, Real.rpow_mul (by norm_num)]
              have h8 : (2 : ℝ) ^ (3 : ℝ) ≤ (3 : ℝ) ^ (2 : ℝ) := by norm_num
              calc ((2 : ℝ) ^ (3 : ℝ)) ^ (1 / 2 : ℝ) ≤ ((3 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
                    Real.rpow_le_rpow (by positivity) h8 (by norm_num)
                _ = 3 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      have hexp_le : Real.exp (p_c * d₀ ^ 2 / (q_c * (L : ℝ))) ≤ 3 := by
        have harg : p_c * d₀ ^ 2 / (q_c * (L : ℝ)) ≤ 1 := by
          rw [div_le_one (by exact mul_pos (by linarith) (by positivity))]
          have hd0_sq : d₀ ^ 2 ≤ 4 * ((u : ℝ) + 1) ^ 2 := by
            have h1 : d₀ ≤ 2 * ((u : ℝ) + 1) := by dsimp only [x₀] at hd0_hi; nlinarith
            nlinarith
          have huL : 8 * ((u : ℝ) + 1) ^ 2 ≤ (L : ℝ) := by exact_mod_cast hu_small
          nlinarith
        exact le_trans (Real.exp_le_exp.mpr harg) (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
      have hfrac_le : ((((K - countTrue b : ℕ) : ℝ) * θ_c - ((L - B_end : ℕ) : ℝ)) + 1) / (d₀ + 1) ≤
          (prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1) := by
        have hnum_le : (((K - countTrue b : ℕ) : ℝ) * θ_c - ((L - B_end : ℕ) : ℝ)) + 1 ≤
            prefHeight x₀ b B_end + 1 := by
          unfold prefHeight
          have hcnt_eq : (Finset.univ.filter (fun i : Fin B_end => i.val < B_end ∧ b i = true)).card = countTrue b := by
            unfold countTrue; congr 1; ext i; simp
          rw [hcnt_eq, Nat.cast_sub hbK, Nat.cast_sub hBL_le]; dsimp only [d₀] at hd0_hi; linarith
        exact div_le_div₀ (by linarith) hnum_le (by positivity) (by linarith)
      have hconst : (41 / (47 / 100 : ℝ)) * ((L : ℝ) / ((L - B_end : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) *
          Real.exp (p_c * d₀ ^ 2 / (q_c * (L : ℝ))) ≤ 800 := by
        have h1 : (41 / (47 / 100 : ℝ)) * 3 * 3 ≤ 800 := by norm_num
        have h2 := mul_le_mul hL_ratio hexp_le (Real.exp_pos _).le (by norm_num)
        nlinarith
      exact le_trans hRN (mul_le_mul hconst hfrac_le (div_nonneg (by linarith) (by linarith)) (by norm_num))
    · have hem : EKL_set (L - B_end) (K - countTrue b) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro suf hsuf
        have hc := (Finset.mem_filter.mp hsuf).2.1
        have hle : countTrue suf ≤ L - B_end := by unfold countTrue; exact le_trans (Finset.card_le_univ _) (by simp)
        omega
      have hp0 : EKL_prob (L - B_end) (K - countTrue b) = 0 := by unfold EKL_prob; rw [hem, Finset.sum_empty]
      rw [hp0, zero_div]
      have hB := hsurv B_end le_rfl
      have hBx : 0 < prefHeight x₀ b B_end := by unfold prefHeight at hB ⊢; linarith
      exact mul_nonneg (by norm_num) (div_nonneg (by linarith) (by positivity))
  rw [hdouble, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hEKL_prob_pos, ← one_div]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => horbit_bound b))
    (by positivity)) ?_
  rw [Finset.mul_sum]
  have hterm_b : ∀ b : Fin B_end → Bool,
      (1 / EKL_prob L K) * (if countTrue b ≤ K ∧ prefSurv d₀ b then
        bitProb b * EKL_prob (L - B_end) (K - countTrue b) *
          ∏ y ∈ S_act b, |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ (countLe b y) *
            ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))|
      else 0) ≤
      800 * (if prefSurv x₀ b then
        bitProb b * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1)) *
          win9CosProd E B_end A₀ B_eff R_pow v c_odd b z₀
      else 0) +
      (3200 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) *
        (doobW x₀ b / ((u : ℝ) * θ_c + 1)) := by
    intro b
    by_cases hb : countTrue b ≤ K ∧ prefSurv d₀ b
    · have hsurv_x0 : prefSurv x₀ b := fun t ht => by
        have h1 := hb.2 t ht; unfold prefHeight at h1 ⊢; linarith
      rw [ite_eq_left hb, ite_eq_left hsurv_x0]
      have hprod_diff :
          ∏ y ∈ S_act b, |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ (countLe b y) *
            ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))| ≤
          win9CosProd E B_end A₀ B_eff R_pow v c_odd b z₀ +
          4 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := by
        unfold win9CosProd
        have hlip := abs_prod_sub_prod_le_sum_w274 (S_act b)
          (fun y => |Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ (countLe b y) *
            ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))|)
          (fun y => |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^ (countLe b y) : ℤ) : ℝ) *
            (z₀.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))|)
          (fun _ _ => ⟨abs_nonneg _, Real.abs_cos_le_one _⟩)
          (fun _ _ => ⟨abs_nonneg _, Real.abs_cos_le_one _⟩)
        have hsum_le : ∑ y ∈ S_act b,
            |(|Real.cos (Real.pi * ((ξ : ℝ) * (3 : ℝ) ^ (countLe b y) *
              ((((2 : ZMod (3 ^ K)) ^ (y + 3))⁻¹).val : ℝ) / (3 ^ K : ℝ)))| -
              |Real.cos (Real.pi * ((c_odd * (3 : ℤ) ^ (countLe b y) : ℤ) : ℝ) *
              (z₀.val : ℝ) / (2 ^ (y + 3 + R_pow - v) : ℝ))|)| ≤
            4 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := by
          have hcard_S : (S_act b).card ≤ E := by
            have h1 : (S_act b).card ≤ (Finset.Icc A₀ B_eff).card := Finset.card_le_card (Finset.filter_subset _ _)
            rw [Nat.card_Icc] at h1; omega
          calc ∑ y ∈ S_act b, _
              ≤ ∑ _y ∈ S_act b, (4 * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) := by
                refine Finset.sum_le_sum fun y hy => ?_
                have ⟨hI1, hI2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
                have hrec := reciprocity_cos_diff_w274 E K R_pow v y (countLe b y)
                  ξ c_odd hK_pos (by omega) (by omega) (by omega) hcong
                refine le_trans hrec (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
                    (le_trans (Finset.card_le_univ _) (by simp))) (by positivity)) (by positivity))
            _ = ((S_act b).card : ℝ) * (4 * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (E : ℝ) * (4 * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_S) (by positivity)
            _ = 4 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := by ring
        linarith [(abs_le.mp hlip).2]
      have hRN := hRN_const b hb.1 hb.2
      have hdw : doobW x₀ b / ((u : ℝ) * θ_c + 1) =
          bitProb b * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1)) := by
        unfold doobW; rw [ite_eq_left hsurv_x0]; ring
      rw [hdw]
      have hfactor_nn : 0 ≤ bitProb b * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1)) :=
        mul_nonneg (bitProb_nonneg_w274 b) (div_nonneg (by linarith [hsurv_x0 B_end le_rfl]) (by positivity))
      calc (1 / EKL_prob L K) * (bitProb b * EKL_prob (L - B_end) (K - countTrue b) * _)
          = bitProb b * (EKL_prob (L - B_end) (K - countTrue b) / EKL_prob L K) * _ := by ring
        _ ≤ bitProb b * (800 * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1))) * _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRN (bitProb_nonneg_w274 b))
              (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        _ = 800 * (bitProb b * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1))) * _ := by ring
        _ ≤ 800 * (bitProb b * ((prefHeight x₀ b B_end + 1) / ((u : ℝ) * θ_c + 1))) *
            (win9CosProd E B_end A₀ B_eff R_pow v c_odd b z₀ +
              4 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_left hprod_diff (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right hb, mul_zero]
      refine add_nonneg (mul_nonneg (by norm_num) ?_)
        (mul_nonneg (by positivity) (div_nonneg (doobW_nonneg_w274 x₀ b) (by positivity)))
      split_ifs with hs
      · exact mul_nonneg (mul_nonneg (bitProb_nonneg_w274 b)
          (div_nonneg (by linarith [hs B_end le_rfl]) (by positivity)))
          (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      · exact le_rfl
  refine le_trans (Finset.sum_le_sum fun b _ => hterm_b b) ?_
  have hsum_doob : ∑ b : Fin B_end → Bool, doobW x₀ b = doobH B_end x₀ := (doobH_eq_sum_w274 B_end x₀).symm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, hsum_doob]
  have hdoob_le : doobH B_end x₀ / ((u : ℝ) * θ_c + 1) ≤ θ_c + 1 := by
    have ⟨_, hhi⟩ := theorem_doob_h_transform_ballot_sandwich.1 B_end false false x₀ (by positivity)
    change doobH B_end x₀ ≤ x₀ + 1 at hhi
    rw [div_le_iff₀ (by positivity)]; dsimp only [x₀]; nlinarith
  refine add_le_add (le_of_eq rfl) ?_
  calc (3200 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) * (doobH B_end x₀ / ((u : ℝ) * θ_c + 1))
      ≤ (3200 * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K) * (θ_c + 1) :=
        mul_le_mul_of_nonneg_left hdoob_le (by positivity)
    _ = 3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := by ring

/-- **Single-Family Unconditional `O(1)` Horizon Bound** (replaces `Wave271`'s `poly(ln H)` Markov
with `theorem_unconditional_O1_level_set_freezing_YE` + `Wave267.theorem_period_2pow_haar_reduction`!):
For ANY `(R_cos, R_pow, v, u, A₀, ε₁)` and ANY `c_of_s`, EVERY window `[M, M + H)` with
`2^(E - 2) ≤ H < 2^(E - 1)` contains at most `8 * 2^(R_cos - 1) * C_lvl` bad horizons! -/
private lemma single_family_O1_card_w274
    (R_cos R_pow v u A₀ : ℕ) (ε₁ : ℝ) (c_of_s : ℕ → ℤ)
    (hR_cos : 1 ≤ R_cos) (hε₁ : 0 < ε₁) (hA0 : v + 5 ≤ A₀)
    (hc_odd : ∀ s : ℕ, s % 2 = 1 → Odd (c_of_s s)) :
    ∃ C_fam : ℕ, ∀ (M H E : ℕ),
      A₀ + 3 + R_pow + 20 ≤ E → R_cos ≤ E →
      2 ^ (E - 2) ≤ H → H < 2 ^ (E - 1) →
      let B_eff := E + v - 3 - R_pow
      let B_end := B_eff + 4
      let zOf (L : ℕ) : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
      ((Finset.Ico M (M + H)).filter (fun L =>
        ε₁ < YE_polylog E B_end A₀ B_eff R_pow v u (c_of_s ((zOf L).val % 2 ^ R_cos)) (zOf L))).card ≤ C_fam := by
  obtain ⟨C_lvl, hC_lvl⟩ := theorem_unconditional_O1_level_set_freezing_YE R_pow v u A₀ ε₁ hA0 hε₁
  refine ⟨8 * 2 ^ (R_cos - 1) * C_lvl, ?_⟩
  intro M H E hE_ge hRE hH_lo hH_hi B_eff B_end zOf
  obtain ⟨hth_lo, _, _, _, _, _, _, _⟩ := theta_p_q_brackets_w274
  set K₀ := K_star M + u
  set S_bad := (Finset.Ico M (M + H)).filter (fun L =>
    ε₁ < YE_polylog E B_end A₀ B_eff R_pow v u (c_of_s ((zOf L).val % 2 ^ R_cos)) (zOf L))
  let F : ZMod (2 ^ E) → ℝ := fun z =>
    if ε₁ < YE_polylog E B_end A₀ B_eff R_pow v u (c_of_s (z.val % 2 ^ R_cos)) z then 1 else 0
  have hF_nn : ∀ z, 0 ≤ F z := fun z => by dsimp only [F]; split_ifs <;> norm_num
  have hK_range : ∀ L ∈ Finset.Ico M (M + H), K_star L - K_star M < H := by
    intro L hL
    have ⟨hML, hLMH⟩ := Finset.mem_Ico.mp hL
    have hK_mono : K_star M ≤ K_star L := Nat.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast hML) (by linarith))
    have hdiff : (K_star L : ℝ) - (K_star M : ℝ) < (H : ℝ) := by
      have h1 : (K_star L : ℝ) < (L : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (M : ℝ) / θ_c ≤ (K_star M : ℝ) := Nat.le_ceil _
      have h3 : (L : ℝ) + 1 ≤ (M : ℝ) + (H : ℝ) := by exact_mod_cast (show L + 1 ≤ M + H by omega)
      have hH2 : (2 : ℝ) ≤ (H : ℝ) := by
        have : 2 ≤ 2 ^ (E - 2) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (E - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast (by omega : 2 ≤ H)
      have h4 : ((L : ℝ) - (M : ℝ)) / θ_c + 1 < (H : ℝ) := by
        rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by linarith)]; nlinarith
      rw [sub_div] at h4; linarith
    have : ((K_star L - K_star M : ℕ) : ℝ) < (H : ℝ) := by rwa [Nat.cast_sub hK_mono]
    exact_mod_cast this
  have hmarkov : (S_bad.card : ℝ) ≤ 2 * ∑ k ∈ Finset.range H, F (-((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k)) := by
    have h1 : (S_bad.card : ℝ) = ∑ L ∈ S_bad, F (zOf L) := by
      have hconst : ∀ L ∈ S_bad, F (zOf L) = 1 := fun L hL => by
        dsimp only [F]; exact ite_eq_left (Finset.mem_filter.mp hL).2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S_bad) (t := Finset.range H)
      (g := fun L => K_star L - K_star M)
      (fun L hL => Finset.mem_range.mpr (hK_range L (Finset.mem_filter.mp hL).1))
      (fun L => F (zOf L))
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hconst : ∀ L ∈ S_bad.filter (fun L => K_star L - K_star M = k),
        F (zOf L) = F (-((3 : ZMod (2 ^ E))⁻¹) ^ (K₀ + k)) := by
      intro L hL
      have ⟨hL_bad, hk_eq⟩ := Finset.mem_filter.mp hL
      have hML := (Finset.mem_Ico.mp (Finset.mem_filter.mp hL_bad).1).1
      have hK_mono : K_star M ≤ K_star L := Nat.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast hML) (by linarith))
      have hKu : K_star L + u = K₀ + k := by dsimp [K₀]; omega
      dsimp only [zOf]; rw [hKu]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_le2 : (S_bad.filter (fun L => K_star L - K_star M = k)).card ≤ 2 := by
      have hsub : S_bad.filter (fun L => K_star L - K_star M = k) ⊆
          (Finset.Ico M (M + H)).filter (fun L => K_star L = K_star M + k) := by
        intro L hL
        have ⟨h1, h2⟩ := Finset.mem_filter.mp hL
        have hI := (Finset.mem_filter.mp h1).1
        have hML := (Finset.mem_Ico.mp hI).1
        have hK_mono : K_star M ≤ K_star L := Nat.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast hML) (by linarith))
        exact Finset.mem_filter.mpr ⟨hI, by omega⟩
      exact le_trans (Finset.card_le_card hsub) (K_star_fiber_le_two_w274 M H (K_star M + k))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le2) (hF_nn _)
  have hhaar := Wave267.ZeroBDGH1ClosureAndSturmianCycleBound.theorem_period_2pow_haar_reduction.2
    E H K₀ H (by omega) hH_lo hH_hi le_rfl F hF_nn
  -- Partition `oddCoset E 1 1` into `2^(R_cos - 1)` odd classes `s < 2^R_cos`, each bounded by `C_lvl`!
  set oddRes : Finset ℕ := (Finset.range (2 ^ R_cos)).filter (fun s => s % 2 = 1)
  have hoddRes_card : oddRes.card = 2 ^ (R_cos - 1) := by
    have hbij : oddRes.card = (Finset.range (2 ^ (R_cos - 1))).card := by
      refine Finset.card_bij (fun s _ => s / 2) ?_ ?_ ?_
      · intro s hs; have ⟨h1, _⟩ := Finset.mem_filter.mp hs; rw [Finset.mem_range] at h1 ⊢
        have h2pow : 2 ^ R_cos = 2 * 2 ^ (R_cos - 1) := by
          conv_lhs => rw [show R_cos = (R_cos - 1) + 1 by omega, pow_succ']
        omega
      · intro s₁ hs₁ s₂ hs₂ hdiv
        have m1 := (Finset.mem_filter.mp hs₁).2; have m2 := (Finset.mem_filter.mp hs₂).2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        have h2pow : 2 ^ R_cos = 2 * 2 ^ (R_cos - 1) := by
          conv_lhs => rw [show R_cos = (R_cos - 1) + 1 by omega, pow_succ']
        exact ⟨2 * j + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    rwa [Finset.card_range] at hbij
  have hodd_sum : ∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1), F z ≤
      ((2 ^ (R_cos - 1) * C_lvl : ℕ) : ℝ) := by
    have hpart : ∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1), F z =
        ∑ s ∈ oddRes, ∑ z ∈ oddCoset E R_cos s, F z := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1)) (t := oddRes)
        (g := fun z : ZMod (2 ^ E) => z.val % 2 ^ R_cos)
        (fun z hz => by
          have hz1 := (Finset.mem_filter.mp hz).2
          have h2dvd : 2 ∣ 2 ^ R_cos := dvd_pow_self 2 (by omega)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
            by rw [Nat.mod_mod_of_dvd _ h2dvd]; exact hz1⟩) F
      rw [← hfib]
      refine Finset.sum_congr rfl fun s hs => Finset.sum_congr ?_ fun _ _ => rfl
      ext z
      have hs1 := (Finset.mem_filter.mp hs).2
      have hslt := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
      have h2dvd : 2 ∣ 2 ^ R_cos := dvd_pow_self 2 (by omega)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, oddCoset, Nat.mod_eq_of_lt hslt]
      exact ⟨fun h => h.2, fun h => ⟨by rw [← Nat.mod_mod_of_dvd z.val h2dvd, h]; exact hs1, h⟩⟩
    rw [hpart]
    have hcos_le : ∀ s ∈ oddRes, ∑ z ∈ oddCoset E R_cos s, F z ≤ (C_lvl : ℝ) := by
      intro s hs
      have hs1 := (Finset.mem_filter.mp hs).2
      have hslt := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
      have h2dvd : 2 ∣ 2 ^ R_cos := dvd_pow_self 2 (by omega)
      have hF_const : ∀ z ∈ oddCoset E R_cos s,
          F z = if ε₁ < YE_polylog E B_end A₀ B_eff R_pow v u (c_of_s s) z then 1 else 0 := by
        intro z hz; have hm := (Finset.mem_filter.mp hz).2
        rw [Nat.mod_eq_of_lt hslt] at hm; dsimp only [F]; rw [hm]
      rw [Finset.sum_congr rfl hF_const, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : (oddCoset E R_cos s).filter (fun z => ε₁ < YE_polylog E B_end A₀ B_eff R_pow v u (c_of_s s) z) ⊆
          (oddCoset E 1 1).filter (fun z => ε₁ < YE_polylog E B_end A₀ B_eff R_pow v u (c_of_s s) z) := by
        intro z hz; have ⟨h1, h2⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h2⟩
        have hm := (Finset.mem_filter.mp h1).2
        rw [Nat.mod_eq_of_lt hslt] at hm
        simp only [pow_one]
        rw [← Nat.mod_mod_of_dvd z.val h2dvd, hm]; exact hs1
      exact_mod_cast le_trans (Finset.card_le_card hsub) (hC_lvl E (c_of_s s) hE_ge (hc_odd s hs1))
    calc ∑ s ∈ oddRes, ∑ z ∈ oddCoset E R_cos s, F z
        ≤ ∑ _s ∈ oddRes, (C_lvl : ℝ) := Finset.sum_le_sum hcos_le
      _ = (oddRes.card : ℝ) * (C_lvl : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((2 ^ (R_cos - 1) * C_lvl : ℕ) : ℝ) := by rw [hoddRes_card]; push_cast; rfl
  have hH_div_le1 : (H : ℝ) / (2 ^ (E - 1) : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast le_of_lt hH_hi)
  have htotR : (S_bad.card : ℝ) ≤ ((8 * 2 ^ (R_cos - 1) * C_lvl : ℕ) : ℝ) := by
    have hstep : (S_bad.card : ℝ) ≤
        8 * ((H : ℝ) / (2 ^ (E - 1) : ℝ)) *
          ∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1), F z := by
      have h1 := le_trans hmarkov (mul_le_mul_of_nonneg_left hhaar (by norm_num))
      have hrew : 2 * (4 * (H : ℝ) * ((∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1), F z) /
          (2 ^ (E - 1) : ℝ))) =
          8 * ((H : ℝ) / (2 ^ (E - 1) : ℝ)) *
            ∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1), F z := by ring
      rwa [hrew] at h1
    have hsum_nn : 0 ≤ ∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1), F z :=
      Finset.sum_nonneg fun z _ => hF_nn z
    calc (S_bad.card : ℝ)
        ≤ 8 * ((H : ℝ) / (2 ^ (E - 1) : ℝ)) *
            ∑ z ∈ Finset.univ.filter (fun z : ZMod (2 ^ E) => z.val % 2 = 1), F z := hstep
      _ ≤ 8 * 1 * ((2 ^ (R_cos - 1) * C_lvl : ℕ) : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hH_div_le1 (by norm_num)) hodd_sum hsum_nn (by norm_num)
      _ = ((8 * 2 ^ (R_cos - 1) * C_lvl : ℕ) : ℝ) := by push_cast; ring
  exact_mod_cast htotR

/-- Per-slice character-sum bound `‖S_{a, K_star L + u}(L)‖ ≤ (3 / 8) * ε₀ / 2^R` for the
super-exponential window `E ≤ L / 4 + 2` (extracted for crisp heartbeat budget). -/
private lemma superexp_SaK_ub_w274
    (R E L u U A₀_max a : ℕ) (ε₀ η ε₁ : ℝ)
    (hR : 1 ≤ R) (hε₀_pos : 0 < ε₀) (hη_pos : 0 < η) (hη_le4 : η ≤ 1 / 4)
    (h10η : 10 * η ≤ ε₀ / (4 * (2 ^ R : ℝ)))
    (hε₁_pos : 0 < ε₁)
    (hA0_geR : R + 5 ≤ A₀_max) (hA0_geT : Nat.ceil (η⁻¹ ^ 2) + 6 ≤ A₀_max)
    (hE_ge : A₀_max + 3 + R + 20 ≤ E)
    (hL100 : 100 ≤ L)
    (h8U2 : 8 * (U + 1) ^ 2 ≤ L)
    (h2B : 2 * (E + Nat.ceil (η⁻¹ ^ 2) + 5) ≤ L)
    (hKB_gap : L / 4 + (E + Nat.ceil (η⁻¹ ^ 2) + 5) ≤ K_star L + u)
    (ha1 : 1 ≤ a) (ha2 : a < 2 ^ R) (hu : u ≤ U) (hK_lt : K_star L + u < L)
    (hEKL_ne : (EKL_set L (K_star L + u)).Nonempty)
    (h800_ε1 : 800 * ε₁ ≤ (ε₀ / (16 * (2 ^ R : ℝ) * (3 * Real.log (1 / η) + 5))) / 2)
    (herr_small : (3200 * (θ_c + 1) * ((2 ^ R : ℝ) * ((Nat.ceil (η⁻¹ ^ 2) : ℝ) + 1))) *
        (L : ℝ) / (3 : ℝ) ^ (L / 4) ≤
      (ε₀ / (16 * (2 ^ R : ℝ) * (3 * Real.log (1 / η) + 5))) / 2)
    (hmain_ok : ∀ t ∈ Finset.Icc (-(Nat.ceil (η⁻¹ ^ 2) : ℤ)) (Nat.ceil (η⁻¹ ^ 2) : ℤ),
      let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
      let s : ℕ := zL.val % 2 ^ R
      let a' : ℕ := ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val
      let c_m : ℤ := (a' : ℤ) + (2 ^ R : ℤ) * t
      let v : ℕ := c_m.natAbs.factorization 2
      let c_odd : ℤ := c_m / (2 : ℤ) ^ v
      let B_eff := E + v - 3 - R
      YE_polylog E (B_eff + 4) A₀_max B_eff R v u c_odd zL ≤ ε₁)
    (hedge_ok : ∀ t ∈ (Finset.Icc (-(Nat.ceil (η⁻¹ ^ 2) : ℤ)) (Nat.ceil (η⁻¹ ^ 2) : ℤ)).erase 0,
      let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
      let v : ℕ := t.natAbs.factorization 2
      let c_odd : ℤ := t / (2 : ℤ) ^ v
      let B_eff := E + v - 3
      YE_polylog E (B_eff + 4) A₀_max B_eff 0 v u c_odd zL ≤ ε₁) :
    ‖(1 / ((EKL_set L (K_star L + u)).card : ℂ)) *
      ∑ Z ∈ EKL_set L (K_star L + u), eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
    (3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by
  obtain ⟨hth_lo, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w274
  set T_sm : ℕ := Nat.ceil (η⁻¹ ^ 2)
  set log_fac : ℝ := 3 * Real.log (1 / η) + 5
  have hlog_fac_ge5 : 5 ≤ log_fac := by
    have h1 : (4 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ hη_pos]; linarith
    have h2 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by linarith)
    dsimp [log_fac]; linarith
  set ε_thr : ℝ := ε₀ / (16 * (2 ^ R : ℝ) * log_fac)
  have hε_thr_pos : 0 < ε_thr := by dsimp [ε_thr]; positivity
  set K := K_star L + u
  have hy0_lt : ∀ Z ∈ EKL_set L K, y0Terras Z < 3 ^ K := fun Z hZ => by
    have hc := (Finset.mem_filter.mp hZ).2.1
    rw [← hc]; unfold y0Terras; have : NeZero (3 ^ countTrue Z) := ⟨by positivity⟩; exact ZMod.val_lt _
  have hbez := theorem_bezout_smoothing_explicit_l1
    (EKL_set L K) hEKL_ne y0Terras K R a hR ha1 ha2 hy0_lt η hη_pos hη_le4
  obtain ⟨hdiv_prop, hramp_sum, hchi_sum, hS_le⟩ := hbez
  set a' := bezoutAPrime K R a
  set ξ_R := bezoutXi K R
  set zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ K
  have hzL_mod : zL.val % 2 ^ R = bezoutS K R := by
    have hdvd : 2 ^ R ∣ 2 ^ E := pow_dvd_pow 2 (by omega)
    have hu3R : IsUnit (3 : ZMod (2 ^ R)) :=
      (ZMod.isUnit_iff_coprime 3 (2 ^ R)).mpr ((by decide : Nat.Coprime 3 2).pow_right R)
    have hu3E : IsUnit (3 : ZMod (2 ^ E)) :=
      (ZMod.isUnit_iff_coprime 3 (2 ^ E)).mpr ((by decide : Nat.Coprime 3 2).pow_right E)
    have h1 : (zL.val : ZMod (2 ^ R)) = -(((3 : ZMod (2 ^ R)) ^ K)⁻¹) := by
      have hc := map_natCast (ZMod.castHom hdvd (ZMod (2 ^ R))) zL.val
      rw [ZMod.natCast_zmod_val] at hc; rw [← hc]; dsimp only [zL]; rw [map_neg, map_pow]
      have hinv : ZMod.castHom hdvd (ZMod (2 ^ R)) ((3 : ZMod (2 ^ E))⁻¹) = (3 : ZMod (2 ^ R))⁻¹ := by
        apply hu3R.mul_left_cancel
        have h3 := congrArg (ZMod.castHom hdvd (ZMod (2 ^ R))) (ZMod.mul_inv_of_unit (3 : ZMod (2 ^ E)) hu3E)
        rw [map_mul, map_one, map_ofNat] at h3; rw [h3, ZMod.mul_inv_of_unit _ hu3R]
      rw [hinv]; congr 1
      apply (hu3R.pow K).mul_left_cancel
      rw [← mul_pow, ZMod.mul_inv_of_unit _ hu3R, one_pow, ZMod.mul_inv_of_unit _ (hu3R.pow K)]
    have hv := congrArg ZMod.val h1
    have : NeZero (2 ^ R) := ⟨by positivity⟩
    rw [ZMod.val_natCast] at hv; exact hv
  have hbez_id : 2 ^ R * ξ_R = 1 + bezoutS K R * 3 ^ K := by
    have : NeZero (2 ^ R) := ⟨by positivity⟩
    have hu3K : IsUnit ((3 : ZMod (2 ^ R)) ^ K) :=
      ((ZMod.isUnit_iff_coprime 3 (2 ^ R)).mpr ((by decide : Nat.Coprime 3 2).pow_right R)).pow K
    have h0 : ((1 + bezoutS K R * 3 ^ K : ℕ) : ZMod (2 ^ R)) = 0 := by
      push_cast; unfold bezoutS; rw [ZMod.natCast_zmod_val, neg_mul, ZMod.inv_mul_of_unit _ hu3K, add_neg_cancel]
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h0
    unfold ξ_R bezoutXi; exact Nat.mul_div_cancel' hdvd
  have h8uL : 8 * (u + 1) ^ 2 ≤ L :=
    le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2)) h8U2
  have hE_le_L : (E : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : E ≤ L)
  have hmain_ub : ∀ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ),
      ‖(1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((((a' * ξ_R : ℕ) + t : ℤ) : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      ε_thr := by
    intro t ht
    set c_m : ℤ := (a' : ℤ) + (2 ^ R : ℤ) * t
    set v : ℕ := c_m.natAbs.factorization 2
    set c_odd : ℤ := c_m / (2 : ℤ) ^ v
    have hv_lt_R : v < R := by
      by_contra hge; push Not at hge
      have h2v : 2 ^ v ∣ c_m.natAbs := Nat.ordProj_dvd c_m.natAbs 2
      have h2R : 2 ^ R ∣ c_m.natAbs := dvd_trans (pow_dvd_pow 2 hge) h2v
      exact (hdiv_prop t).1 (Int.natCast_dvd.mpr h2R)
    have hcm_eq : c_m = c_odd * (2 : ℤ) ^ v := by
      have h2vz : (2 : ℤ) ^ v ∣ c_m := Int.natCast_dvd.mpr (Nat.ordProj_dvd c_m.natAbs 2)
      exact (Int.ediv_mul_cancel h2vz).symm
    have hcong : (2 : ZMod (3 ^ K)) ^ R * ((((a' * ξ_R : ℕ) + t : ℤ)) : ZMod (3 ^ K)) =
        (c_odd : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K)) ^ v := by
      have h1 : (2 : ZMod (3 ^ K)) ^ R * ((((a' * ξ_R : ℕ) + t : ℤ)) : ZMod (3 ^ K)) = (c_m : ZMod (3 ^ K)) := by
        push_cast
        have h2xi : (2 : ZMod (3 ^ K)) ^ R * (ξ_R : ZMod (3 ^ K)) = 1 := by
          have h := congrArg (fun m : ℕ => (m : ZMod (3 ^ K))) hbez_id
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
            ZMod.natCast_self, mul_zero, add_zero] at h; exact h
        calc (2 : ZMod (3 ^ K)) ^ R * ((a' : ZMod (3 ^ K)) * (ξ_R : ZMod (3 ^ K)) + (t : ZMod (3 ^ K)))
            = (a' : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ R * (ξ_R : ZMod (3 ^ K))) +
              (2 : ZMod (3 ^ K)) ^ R * (t : ZMod (3 ^ K)) := by ring
          _ = (a' : ZMod (3 ^ K)) + (2 : ZMod (3 ^ K)) ^ R * (t : ZMod (3 ^ K)) := by rw [h2xi, mul_one]
          _ = (c_m : ZMod (3 ^ K)) := by dsimp only [c_m]; push_cast; rfl
      rw [h1, hcm_eq]; push_cast; rfl
    set B_eff := E + v - 3 - R
    set B_end := B_eff + 4
    have hYE_ub := EKL_swap_reciprocity_YE_bound_w274 E L B_end A₀_max B_eff R v u
      ((a' * ξ_R : ℕ) + t) c_odd hL100 (by dsimp [B_end, B_eff]; omega) (by omega) (by dsimp [B_end]; omega)
      (by dsimp [B_eff]; omega) (by omega) (by dsimp [B_eff]; omega) hK_lt h8uL hcong
    have hYE_le_ε1 : YE_polylog E B_end A₀_max B_eff R v u c_odd zL ≤ ε₁ := by
      have hm := hmain_ok t ht
      dsimp only [B_end, B_eff, c_odd, v, c_m, a', bezoutAPrime, zL, K] at hm ⊢
      rwa [hzL_mod] at hm
    have herr_le : 3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K ≤ ε_thr / 2 := by
      have hc_le : |(c_odd : ℝ)| ≤ (2 ^ R : ℝ) * ((T_sm : ℝ) + 1) := by
        have h1 : |(c_odd : ℝ)| ≤ |(c_m : ℝ)| := by
          rw [hcm_eq]; push_cast; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ v)]
          exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ v))
        have ha'_lt : (a' : ℝ) ≤ (2 ^ R : ℝ) := by
          have : NeZero (2 ^ R) := ⟨by positivity⟩; exact_mod_cast le_of_lt (ZMod.val_lt _)
        have ht_abs : |(t : ℝ)| ≤ (T_sm : ℝ) := by
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp ht; rw [abs_le]; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        have htri : |(c_m : ℝ)| ≤ (a' : ℝ) + (2 ^ R : ℝ) * |(t : ℝ)| := by
          dsimp only [c_m]; push_cast
          calc |(a' : ℝ) + (2 ^ R : ℝ) * (t : ℝ)| ≤ |(a' : ℝ)| + |(2 ^ R : ℝ) * (t : ℝ)| := abs_add_le _ _
            _ = (a' : ℝ) + (2 ^ R : ℝ) * |(t : ℝ)| := by
                rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_pos (by positivity)]
        nlinarith
      have h3_ratio : (3 : ℝ) ^ B_end / (3 : ℝ) ^ K ≤ 1 / (3 : ℝ) ^ (L / 4) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by dsimp [B_end, B_eff, K]; omega)
      calc 3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K
          = (3200 * (θ_c + 1) * |(c_odd : ℝ)| * (E : ℝ)) * ((3 : ℝ) ^ B_end / (3 : ℝ) ^ K) := by ring
        _ ≤ (3200 * (θ_c + 1) * ((2 ^ R : ℝ) * ((T_sm : ℝ) + 1)) * (L : ℝ)) * (1 / (3 : ℝ) ^ (L / 4)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc_le (by positivity)) hE_le_L (by positivity) (by positivity))
              h3_ratio (by positivity) (by positivity)
        _ = (3200 * (θ_c + 1) * ((2 ^ R : ℝ) * ((T_sm : ℝ) + 1))) * (L : ℝ) / (3 : ℝ) ^ (L / 4) := by ring
        _ ≤ ε_thr / 2 := herr_small
    calc _ ≤ 800 * YE_polylog E B_end A₀_max B_eff R v u c_odd zL +
            3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := hYE_ub
      _ ≤ 800 * ε₁ + ε_thr / 2 := add_le_add (mul_le_mul_of_nonneg_left hYE_le_ε1 (by norm_num)) herr_le
      _ ≤ ε_thr := by linarith
  have hedge_ub : ∀ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0,
      ‖(1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((t : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      ε_thr := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have htI := (Finset.mem_erase.mp ht).2
    set v : ℕ := t.natAbs.factorization 2
    set c_odd : ℤ := t / (2 : ℤ) ^ v
    have hv_le : v ≤ T_sm := by
      have h2v : 2 ^ v ≤ t.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ht0) (Nat.ordProj_dvd t.natAbs 2)
      have ht_le : t.natAbs ≤ T_sm := by have ⟨h1, h2⟩ := Finset.mem_Icc.mp htI; omega
      have hv_lt : v < 2 ^ v := Nat.lt_two_pow_self
      omega
    have ht_eq : t = c_odd * (2 : ℤ) ^ v := by
      have h2vz : (2 : ℤ) ^ v ∣ t := Int.natCast_dvd.mpr (Nat.ordProj_dvd t.natAbs 2)
      exact (Int.ediv_mul_cancel h2vz).symm
    have hcong : (2 : ZMod (3 ^ K)) ^ 0 * (t : ZMod (3 ^ K)) =
        (c_odd : ZMod (3 ^ K)) * (2 : ZMod (3 ^ K)) ^ v := by
      rw [pow_zero, one_mul, ht_eq]; push_cast; rfl
    set B_eff := E + v - 3
    set B_end := B_eff + 4
    have hYE_ub := EKL_swap_reciprocity_YE_bound_w274 E L B_end A₀_max B_eff 0 v u t c_odd
      hL100 (by dsimp [B_end, B_eff]; omega) (by omega) (by dsimp [B_end]; omega)
      (by dsimp [B_eff]; omega) (by omega) (by dsimp [B_eff]; omega) hK_lt h8uL hcong
    have hYE_le_ε1 : YE_polylog E B_end A₀_max B_eff 0 v u c_odd zL ≤ ε₁ := hedge_ok t ht
    have herr_le : 3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K ≤ ε_thr / 2 := by
      have hc_le : |(c_odd : ℝ)| ≤ (2 ^ R : ℝ) * ((T_sm : ℝ) + 1) := by
        have h1 : |(c_odd : ℝ)| ≤ |(t : ℝ)| := by
          rw [ht_eq]; push_cast; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ v)]
          exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ v))
        have ht_abs : |(t : ℝ)| ≤ (T_sm : ℝ) := by
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp htI; rw [abs_le]; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        have h2R1 : (1 : ℝ) ≤ (2 ^ R : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ R)
        nlinarith
      have h3_ratio : (3 : ℝ) ^ B_end / (3 : ℝ) ^ K ≤ 1 / (3 : ℝ) ^ (L / 4) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by dsimp [B_end, B_eff, K]; omega)
      calc 3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K
          = (3200 * (θ_c + 1) * |(c_odd : ℝ)| * (E : ℝ)) * ((3 : ℝ) ^ B_end / (3 : ℝ) ^ K) := by ring
        _ ≤ (3200 * (θ_c + 1) * ((2 ^ R : ℝ) * ((T_sm : ℝ) + 1)) * (L : ℝ)) * (1 / (3 : ℝ) ^ (L / 4)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc_le (by positivity)) hE_le_L (by positivity) (by positivity))
              h3_ratio (by positivity) (by positivity)
        _ = (3200 * (θ_c + 1) * ((2 ^ R : ℝ) * ((T_sm : ℝ) + 1))) * (L : ℝ) / (3 : ℝ) ^ (L / 4) := by ring
        _ ≤ ε_thr / 2 := herr_small
    calc _ ≤ 800 * YE_polylog E B_end A₀_max B_eff 0 v u c_odd zL +
            3200 * (θ_c + 1) * (E : ℝ) * |(c_odd : ℝ)| * (3 : ℝ) ^ B_end / (3 : ℝ) ^ K := hYE_ub
      _ ≤ 800 * ε₁ + ε_thr / 2 := add_le_add (mul_le_mul_of_nonneg_left hYE_le_ε1 (by norm_num)) herr_le
      _ ≤ ε_thr := by linarith
  have hramp_nn : ∀ t : ℤ, 0 ≤ rampMaj η t := fun t => by
    unfold rampMaj; split_ifs
    · norm_num
    · exact le_min (div_nonneg (by positivity) (abs_nonneg _)) (div_nonneg (by norm_num) (by positivity))
  have hchi_nn : ∀ t : ℤ, 0 ≤ (Real.sin (2 * Real.pi * (t : ℝ) * η)) ^ 2 / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2 * η) :=
    fun t => div_nonneg (sq_nonneg _) (by positivity)
  have hsum1 : ∑ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ),
      rampMaj η t * ‖(1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((((a' * ξ_R : ℕ) + t : ℤ) : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      log_fac * ε_thr := by
    calc _ ≤ ∑ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ), rampMaj η t * ε_thr :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hmain_ub t ht) (hramp_nn t)
      _ = (∑ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ), rampMaj η t) * ε_thr := (Finset.sum_mul ..).symm
      _ ≤ log_fac * ε_thr := mul_le_mul_of_nonneg_right hramp_sum hε_thr_pos.le
  have hsum2 : ∑ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0,
      ((Real.sin (2 * Real.pi * (t : ℝ) * η)) ^ 2 / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2 * η)) *
        ‖(1 / ((EKL_set L K).card : ℂ)) *
          ∑ Z ∈ EKL_set L K, eTorus ((t : ℝ) * (y0Terras Z : ℝ) / (3 ^ K : ℝ))‖ ≤
      ε_thr := by
    calc _ ≤ ∑ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0,
            ((Real.sin (2 * Real.pi * (t : ℝ) * η)) ^ 2 / (2 * Real.pi ^ 2 * (t : ℝ) ^ 2 * η)) * ε_thr :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hedge_ub t ht) (hchi_nn t)
      _ = (∑ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0, _) * ε_thr := (Finset.sum_mul ..).symm
      _ ≤ 1 * ε_thr := mul_le_mul_of_nonneg_right hchi_sum hε_thr_pos.le
      _ = ε_thr := one_mul _
  have hlog_thr : log_fac * ε_thr = ε₀ / (16 * (2 ^ R : ℝ)) := by
    dsimp only [ε_thr]; field_simp [(by linarith : log_fac ≠ 0), (by positivity : (2 ^ R : ℝ) ≠ 0)]
  have h4thr_le : 4 * ε_thr ≤ ε₀ / (16 * (2 ^ R : ℝ)) := by
    rw [← hlog_thr]; nlinarith [hlog_fac_ge5, hε_thr_pos]
  have hS_step : ‖(1 / ((EKL_set L K).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
      10 * η + log_fac * ε_thr + 4 * ε_thr :=
    le_trans hS_le (add_le_add (add_le_add le_rfl hsum1) (mul_le_mul_of_nonneg_left hsum2 (by norm_num)))
  calc _ ≤ 10 * η + log_fac * ε_thr + 4 * ε_thr := hS_step
    _ ≤ ε₀ / (4 * (2 ^ R : ℝ)) + ε₀ / (16 * (2 ^ R : ℝ)) + ε₀ / (16 * (2 ^ R : ℝ)) :=
        add_le_add (add_le_add h10η (le_of_eq hlog_thr)) h4thr_le
    _ = (3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by ring

/-- Extracted main-family uniform `O(1)` horizon bound for fixed `(R, A₀_max, ε₁, a, u, t)`. -/
private lemma main_fam_O1_w274
    (R A₀_max a u : ℕ) (t : ℤ) (ε₁ : ℝ)
    (hR : 1 ≤ R) (hε₁_pos : 0 < ε₁) (hA0_geR : R + 5 ≤ A₀_max) (ha1 : 1 ≤ a) (ha2 : a < 2 ^ R) :
    ∃ C_m : ℕ, ∀ (M H E : ℕ),
      A₀_max + 3 + R + 20 ≤ E → 2 ^ (E - 2) ≤ H → H < 2 ^ (E - 1) →
      ((Finset.Ico M (M + H)).filter (fun L =>
        let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
        let s : ℕ := zL.val % 2 ^ R
        let a' : ℕ := ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val
        let c_m : ℤ := (a' : ℤ) + (2 ^ R : ℤ) * t
        let v : ℕ := c_m.natAbs.factorization 2
        let c_odd : ℤ := c_m / (2 : ℤ) ^ v
        let B_eff := E + v - 3 - R
        ε₁ < YE_polylog E (B_eff + 4) A₀_max B_eff R v u c_odd zL)).card ≤ C_m := by
  set v : ℕ := a.factorization 2
  have hv_lt_R : v < R := by
    by_contra hge; push Not at hge
    have h2a : 2 ^ R ∣ a := dvd_trans (pow_dvd_pow 2 hge) (Nat.ordProj_dvd a 2)
    have := Nat.le_of_dvd (by omega) h2a; omega
  let c_of_s : ℕ → ℤ := fun s =>
    let a' : ℕ := ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val
    ((a' : ℤ) + (2 ^ R : ℤ) * t) / (2 : ℤ) ^ v
  have hvs : ∀ s : ℕ, s % 2 = 1 →
      let a' : ℕ := ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val
      ((a' : ℤ) + (2 ^ R : ℤ) * t).natAbs.factorization 2 = v ∧ Odd (c_of_s s) := by
    intro s hs1
    have : NeZero (2 ^ R) := ⟨by positivity⟩
    have hcop_s : Nat.Coprime s (2 ^ R) :=
      Nat.Coprime.pow_right R (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hs1))
    have hu_s : IsUnit (s : ZMod (2 ^ R)) := (ZMod.isUnit_iff_coprime s (2 ^ R)).mpr hcop_s
    set a' : ℕ := ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val
    have hdvd_iff : ∀ k ≤ R, (2 ^ k ∣ a' ↔ 2 ^ k ∣ a) := by
      intro k hk
      have hcong : ((s * a' : ℕ) : ZMod (2 ^ R)) = (a : ZMod (2 ^ R)) := by
        push_cast; dsimp only [a']; rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_comm (s : ZMod (2 ^ R)),
          mul_assoc, ZMod.mul_inv_of_unit _ hu_s, mul_one]
      have hdvdR : ((2 ^ R : ℕ) : ℤ) ∣ ((s * a' : ℤ) - (a : ℤ)) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        push_cast at hcong ⊢; exact sub_eq_zero.mpr hcong
      have hdvdk : ((2 ^ k : ℕ) : ℤ) ∣ ((s * a' : ℤ) - (a : ℤ)) :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow 2 hk)) hdvdR
      have hcop_sk : Nat.Coprime s (2 ^ k) :=
        Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hs1))
      constructor
      · intro h1
        have h2 : ((2 ^ k : ℕ) : ℤ) ∣ (s * a' : ℤ) := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h1) _
        have h3 := dvd_sub h2 hdvdk; rw [sub_sub_cancel] at h3
        exact Int.natCast_dvd_natCast.mp h3
      · intro h1
        have h2 : ((2 ^ k : ℕ) : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr h1
        have h3 := dvd_add hdvdk h2; rw [sub_add_cancel] at h3
        exact hcop_sk.symm.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp h3)
    have h2v_cm : (2 : ℤ) ^ v ∣ ((a' : ℤ) + (2 ^ R : ℤ) * t) := by
      have h1 : 2 ^ v ∣ a' := (hdvd_iff v (le_of_lt hv_lt_R)).mpr (Nat.ordProj_dvd a 2)
      have h2 : (2 : ℤ) ^ v ∣ (2 ^ R : ℤ) := by exact_mod_cast (pow_dvd_pow 2 (le_of_lt hv_lt_R))
      exact dvd_add (by exact_mod_cast h1) (dvd_mul_of_dvd_left h2 t)
    have hnot_v1 : ¬ ((2 : ℤ) ^ (v + 1) ∣ ((a' : ℤ) + (2 ^ R : ℤ) * t)) := by
      intro hd
      have h2R : (2 : ℤ) ^ (v + 1) ∣ (2 ^ R : ℤ) * t :=
        dvd_mul_of_dvd_left (by exact_mod_cast (pow_dvd_pow 2 (by omega : v + 1 ≤ R))) t
      have ha'd : (2 : ℤ) ^ (v + 1) ∣ (a' : ℤ) := by
        have := dvd_sub hd h2R; rwa [add_sub_cancel_right] at this
      have had : 2 ^ (v + 1) ∣ a := (hdvd_iff (v + 1) (by omega)).mp (by exact_mod_cast ha'd)
      exact Nat.pow_succ_factorization_not_dvd (by omega) Nat.prime_two had
    have hcm_ne0 : (a' : ℤ) + (2 ^ R : ℤ) * t ≠ 0 := fun h0 => hnot_v1 (h0 ▸ dvd_zero _)
    have h2v_nat : 2 ^ v ∣ ((a' : ℤ) + (2 ^ R : ℤ) * t).natAbs := Int.natCast_dvd.mp h2v_cm
    have hnot_nat : ¬ (2 ^ (v + 1) ∣ ((a' : ℤ) + (2 ^ R : ℤ) * t).natAbs) := fun h => hnot_v1 (Int.natCast_dvd.mpr h)
    have hv_eq : ((a' : ℤ) + (2 ^ R : ℤ) * t).natAbs.factorization 2 = v := by
      have hle : v ≤ ((a' : ℤ) + (2 ^ R : ℤ) * t).natAbs.factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Int.natAbs_ne_zero.mpr hcm_ne0)).mp h2v_nat
      have hlt : ¬ (v + 1 ≤ ((a' : ℤ) + (2 ^ R : ℤ) * t).natAbs.factorization 2) := fun h =>
        hnot_nat ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Int.natAbs_ne_zero.mpr hcm_ne0)).mpr h)
      omega
    have hodd_c : Odd (((a' : ℤ) + (2 ^ R : ℤ) * t) / (2 : ℤ) ^ v) := by
      apply Int.not_even_iff_odd.mp
      intro ⟨m, hm⟩
      apply hnot_v1; refine ⟨m, ?_⟩
      have heq := Int.ediv_mul_cancel h2v_cm
      rw [← heq, hm, pow_succ]; ring
    exact ⟨hv_eq, hodd_c⟩
  obtain ⟨C_m, hCm⟩ := single_family_O1_card_w274 R R v u A₀_max ε₁ c_of_s hR hε₁_pos
    (by omega) (fun s hs => (hvs s hs).2)
  refine ⟨C_m, fun M H E hE hH_lo hH_hi => ?_⟩
  have hsub : (Finset.Ico M (M + H)).filter (fun L =>
      let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
      let s : ℕ := zL.val % 2 ^ R
      let a' : ℕ := ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val
      let c_m : ℤ := (a' : ℤ) + (2 ^ R : ℤ) * t
      let v' : ℕ := c_m.natAbs.factorization 2
      let c_odd : ℤ := c_m / (2 : ℤ) ^ v'
      let B_eff := E + v' - 3 - R
      ε₁ < YE_polylog E (B_eff + 4) A₀_max B_eff R v' u c_odd zL) ⊆
    (Finset.Ico M (M + H)).filter (fun L =>
      let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
      ε₁ < YE_polylog E (E + v - 3 - R + 4) A₀_max (E + v - 3 - R) R v u (c_of_s (zL.val % 2 ^ R)) zL) := by
    intro L hL
    have ⟨hLI, hgt⟩ := Finset.mem_filter.mp hL
    refine Finset.mem_filter.mpr ⟨hLI, ?_⟩
    set zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
    have hzL_odd : zL.val % 2 = 1 := by
      have hu3 : IsUnit (3 : ZMod (2 ^ E)) :=
        (ZMod.isUnit_iff_coprime 3 (2 ^ E)).mpr ((by decide : Nat.Coprime 3 2).pow_right E)
      have hu : IsUnit zL := ((isUnit_iff_exists_inv.mpr ⟨3, ZMod.inv_mul_of_unit 3 hu3⟩).pow _).neg
      have : NeZero (2 ^ E) := ⟨by positivity⟩
      have hcop_z : Nat.Coprime zL.val (2 ^ E) := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hu
      exact Nat.odd_iff.mp (Nat.coprime_two_right.mp (hcop_z.coprime_dvd_right (dvd_pow_self 2 (by omega))))
    have hs1 : (zL.val % 2 ^ R) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]; exact hzL_odd
    have hv_eq := (hvs (zL.val % 2 ^ R) hs1).1
    dsimp only at hgt; rw [hv_eq] at hgt; exact hgt
  exact le_trans (Finset.card_le_card hsub) (hCm M H E hE (by omega) hH_lo hH_hi)

/-- Extracted edge-family uniform `O(1)` horizon bound for fixed `(R, T_sm, A₀_max, ε₁, u, t ≠ 0)`. -/
private lemma edge_fam_O1_w274
    (R T_sm A₀_max u : ℕ) (t : ℤ) (ε₁ : ℝ)
    (hε₁_pos : 0 < ε₁) (hA0_geT : T_sm + 6 ≤ A₀_max)
    (ht : t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0) :
    ∃ C_e : ℕ, ∀ (M H E : ℕ),
      A₀_max + 3 + R + 20 ≤ E → 2 ^ (E - 2) ≤ H → H < 2 ^ (E - 1) →
      ((Finset.Ico M (M + H)).filter (fun L =>
        let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
        let v : ℕ := t.natAbs.factorization 2
        let c_odd : ℤ := t / (2 : ℤ) ^ v
        let B_eff := E + v - 3
        ε₁ < YE_polylog E (B_eff + 4) A₀_max B_eff 0 v u c_odd zL)).card ≤ C_e := by
  have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
  have htI := (Finset.mem_erase.mp ht).2
  let v : ℕ := t.natAbs.factorization 2
  let c_odd : ℤ := t / (2 : ℤ) ^ v
  have hv_le : v ≤ T_sm := by
    have h2v : 2 ^ v ≤ t.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ht0) (Nat.ordProj_dvd t.natAbs 2)
    have ht_le : t.natAbs ≤ T_sm := by have ⟨h1, h2⟩ := Finset.mem_Icc.mp htI; omega
    have hv_lt : v < 2 ^ v := Nat.lt_two_pow_self
    omega
  have hodd_c : Odd c_odd := by
    apply Int.not_even_iff_odd.mp
    intro ⟨m, hm⟩
    have h2vt : (2 : ℤ) ^ v ∣ t := by
      have h := Int.natCast_dvd.mpr (Nat.ordProj_dvd t.natAbs 2)
      push_cast at h; exact h
    have hdvd_v1 : (2 : ℤ) ^ (v + 1) ∣ t := by
      refine ⟨m, ?_⟩
      have heq := Int.ediv_mul_cancel h2vt
      dsimp only [c_odd] at hm; rw [← heq, hm, pow_succ]; ring
    have hdvd_nat : 2 ^ (v + 1) ∣ t.natAbs := by
      apply Int.natCast_dvd.mp; push_cast; exact hdvd_v1
    exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.mpr ht0) Nat.prime_two hdvd_nat
  let c_of_s : ℕ → ℤ := fun _ => c_odd
  obtain ⟨C_e, hCe⟩ := single_family_O1_card_w274 1 0 v u A₀_max ε₁ c_of_s le_rfl hε₁_pos
    (by omega) (fun _ _ => hodd_c)
  refine ⟨C_e, fun M H E hE hH_lo hH_hi => ?_⟩
  have hsub : (Finset.Ico M (M + H)).filter (fun L =>
      let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
      let v' : ℕ := t.natAbs.factorization 2
      let c_odd' : ℤ := t / (2 : ℤ) ^ v'
      let B_eff := E + v' - 3
      ε₁ < YE_polylog E (B_eff + 4) A₀_max B_eff 0 v' u c_odd' zL) ⊆
    (Finset.Ico M (M + H)).filter (fun L =>
      let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
      ε₁ < YE_polylog E (E + v - 3 - 0 + 4) A₀_max (E + v - 3 - 0) 0 v u (c_of_s (zL.val % 2 ^ 1)) zL) := by
    intro L hL
    have ⟨hLI, hgt⟩ := Finset.mem_filter.mp hL
    refine Finset.mem_filter.mpr ⟨hLI, ?_⟩
    have h0 : E + v - 3 - 0 = E + v - 3 := Nat.sub_zero _
    dsimp only [c_of_s]
    rw [h0]
    dsimp only [v, c_odd] at hgt ⊢
    exact hgt
  exact le_trans (Finset.card_le_card hsub) (hCe M H E (by omega) (by omega) hH_lo hH_hi)

/-- Extracted covering lemma for `theorem_unconditional_O1_superexp_window_and_logstar_E1L`:
if `L ∈ [M, M + H)` lies in none of the finitely many `mainBad`/`edgeBad` sets, then
`TV_R_E1L R L ≤ ε₀`. -/
private lemma superexp_cover_w274
    (R M H E U A₀_max : ℕ) (ε₀ η ε₁ : ℝ)
    (hR : 1 ≤ R) (hε₀_pos : 0 < ε₀) (hη_pos : 0 < η) (hη_le4 : η ≤ 1 / 4)
    (h10η : 10 * η ≤ ε₀ / (4 * (2 ^ R : ℝ)))
    (hU_tail : 240 * (4 / 5 : ℝ) ^ (U + 1) ≤ ε₀ / (4 * (2 ^ R : ℝ)))
    (hε₁_pos : 0 < ε₁)
    (hA0_geR : R + 5 ≤ A₀_max) (hA0_geT : Nat.ceil (η⁻¹ ^ 2) + 6 ≤ A₀_max)
    (hE_ge : A₀_max + 3 + R + 20 ≤ E)
    (hE_le_M4 : E ≤ M / 4 + 2) (hM100 : 100 ≤ M)
    (hM_U2 : 8 * (U + 1) ^ 2 ≤ M) (hM_T : 16 * (Nat.ceil (η⁻¹ ^ 2) + 20) ≤ M)
    (h800_ε1 : 800 * ε₁ ≤ (ε₀ / (16 * (2 ^ R : ℝ) * (3 * Real.log (1 / η) + 5))) / 2)
    (herr_all : ∀ L : ℕ, M ≤ L →
      (3200 * (θ_c + 1) * ((2 ^ R : ℝ) * ((Nat.ceil (η⁻¹ ^ 2) : ℝ) + 1))) *
        (L : ℝ) / (3 : ℝ) ^ (L / 4) ≤
      (ε₀ / (16 * (2 ^ R : ℝ) * (3 * Real.log (1 / η) + 5))) / 2) :
    (Finset.Ico M (M + H)).filter (fun L => ε₀ < Collatz.Wave269.TV_R_E1L R L) ⊆
      ((Finset.Ico (1 : ℕ) (2 ^ R)).biUnion fun a =>
        (Finset.range (U + 1)).biUnion fun u =>
          (Finset.Icc (-(Nat.ceil (η⁻¹ ^ 2) : ℤ)) (Nat.ceil (η⁻¹ ^ 2) : ℤ)).biUnion fun t =>
            (Finset.Ico M (M + H)).filter (fun L =>
              let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
              let s : ℕ := zL.val % 2 ^ R
              let a' : ℕ := ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val
              let c_m : ℤ := (a' : ℤ) + (2 ^ R : ℤ) * t
              let v : ℕ := c_m.natAbs.factorization 2
              let c_odd : ℤ := c_m / (2 : ℤ) ^ v
              let B_eff := E + v - 3 - R
              ε₁ < YE_polylog E (B_eff + 4) A₀_max B_eff R v u c_odd zL)) ∪
      ((Finset.range (U + 1)).biUnion fun u =>
        ((Finset.Icc (-(Nat.ceil (η⁻¹ ^ 2) : ℤ)) (Nat.ceil (η⁻¹ ^ 2) : ℤ)).erase 0).biUnion fun t =>
          (Finset.Ico M (M + H)).filter (fun L =>
            let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
            let v : ℕ := t.natAbs.factorization 2
            let c_odd : ℤ := t / (2 : ℤ) ^ v
            let B_eff := E + v - 3
            ε₁ < YE_polylog E (B_eff + 4) A₀_max B_eff 0 v u c_odd zL)) := by
  obtain ⟨hth_lo, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w274
  set T_sm : ℕ := Nat.ceil (η⁻¹ ^ 2)
  intro L hL
  have ⟨hLI, hTV⟩ := Finset.mem_filter.mp hL
  have hML : M ≤ L := (Finset.mem_Ico.mp hLI).1
  have hL100 : 100 ≤ L := le_trans hM100 hML
  have h8U2 : 8 * (U + 1) ^ 2 ≤ L := le_trans hM_U2 hML
  have hL_T : 16 * (T_sm + 20) ≤ L := le_trans hM_T hML
  have hE_le_L4 : E ≤ L / 4 + 2 := le_trans hE_le_M4 (by omega)
  have h2B : 2 * (E + T_sm + 5) ≤ L := by omega
  have hK_ge_58 : 5 * L ≤ 8 * K_star L := by
    have h1 : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil _
    have h2 : (L : ℝ) ≤ (K_star L : ℝ) * θ_c := (div_le_iff₀ (by linarith)).mp h1
    have h3 : (5 : ℝ) * (L : ℝ) ≤ 8 * (K_star L : ℝ) := by nlinarith
    exact_mod_cast h3
  have hKB_gap : ∀ u : ℕ, L / 4 + (E + T_sm + 5) ≤ K_star L + u := fun u => by omega
  by_contra hnot_mem
  rw [Finset.mem_union] at hnot_mem; push Not at hnot_mem
  obtain ⟨hno_main, hno_edge⟩ := hnot_mem
  have hK_lt_L : ∀ u ≤ U, K_star L + u < L := by
    intro u hu
    have h1 : (K_star L : ℝ) < (L : ℝ) / θ_c + 1 := Nat.ceil_lt_add_one (by positivity)
    have hU_sq : U + 1 ≤ (U + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have hL8 : 8 * ((U : ℝ) + 1) ≤ (L : ℝ) := by exact_mod_cast (by omega : 8 * (U + 1) ≤ L)
    have huU : (u : ℝ) ≤ (U : ℝ) := by exact_mod_cast hu
    have hdiv : (L : ℝ) / θ_c ≤ (2 / 3 : ℝ) * (L : ℝ) := by rw [div_le_iff₀ (by linarith)]; nlinarith
    exact_mod_cast (by linarith : (K_star L : ℝ) + (u : ℝ) < (L : ℝ))
  have hEKL_ne : ∀ u ≤ U, (EKL_set L (K_star L + u)).Nonempty := by
    intro u hu
    have hd : 0 < ((K_star L + u : ℕ) : ℝ) * θ_c - (L : ℝ) := by
      have h1 : (L : ℝ) / θ_c ≤ (K_star L : ℝ) := Nat.le_ceil _
      have h2 : (L : ℝ) ≤ (K_star L : ℝ) * θ_c := (div_le_iff₀ (by linarith)).mp h1
      have hne := K_mul_theta_ne_L_w274 (K_star L) L (by omega)
      push_cast; nlinarith [lt_of_le_of_ne h2 hne.symm]
    have hlo := (Wave268.SturmianDualBezoutAndZeroLLTBallotRN.theorem_skip_free_cycle_lemma_EKL_lower
      L (K_star L + u) (by omega) (hK_lt_L u hu) hd).1
    have hch_pos : (0 : ℝ) < (L.choose (K_star L + u) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt (hK_lt_L u hu)))
    have hcard_pos : (0 : ℝ) < ((EKL_set L (K_star L + u)).card : ℝ) :=
      lt_of_lt_of_le (mul_pos (div_pos (by linarith) (by positivity)) hch_pos) hlo
    exact Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
  have hE1_ne : (E1_set L).Nonempty := by
    obtain ⟨Z, hZ⟩ := hEKL_ne 0 (Nat.zero_le U)
    exact ⟨Z, Finset.mem_biUnion.mpr ⟨K_star L, Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt (hK_lt_L 0 (Nat.zero_le U))⟩,
      by simpa using hZ⟩⟩
  have hSaK_ub : ∀ a ∈ Finset.Ico (1 : ℕ) (2 ^ R), ∀ u ≤ U,
      ‖(1 / ((EKL_set L (K_star L + u)).card : ℂ)) *
        ∑ Z ∈ EKL_set L (K_star L + u), eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
      (3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by
    intro a ha u hu
    have ⟨ha1, ha2⟩ := Finset.mem_Ico.mp ha
    refine superexp_SaK_ub_w274 R E L u U A₀_max a ε₀ η ε₁ hR hε₀_pos hη_pos hη_le4 h10η hε₁_pos
      hA0_geR hA0_geT hE_ge hL100 h8U2 h2B (hKB_gap u) ha1 ha2 hu (hK_lt_L u hu) (hEKL_ne u hu)
      h800_ε1 (herr_all L hML) ?_ ?_
    · intro t ht
      dsimp only; by_contra hgt; push Not at hgt
      exact hno_main (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr
        ⟨u, Finset.mem_range.mpr (by omega), Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hLI, hgt⟩⟩⟩⟩)
    · intro t ht
      dsimp only; by_contra hgt; push Not at hgt
      exact hno_edge (Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr (by omega),
        Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hLI, hgt⟩⟩⟩)
  have hSa_ub : ∀ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
      ‖(1 / ((E1_set L).card : ℂ)) *
        ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
      (5 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by
    intro a ha
    have hdisj : Set.PairwiseDisjoint (Finset.Icc (K_star L) L : Set ℕ) (EKL_set L) := by
      intro K₁ _ K₂ _ hne
      show Disjoint (EKL_set L K₁) (EKL_set L K₂)
      rw [Finset.disjoint_left]; intro Z h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    have hsum_bi : ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)) =
        ∑ K ∈ Finset.Icc (K_star L) L, ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)) := by
      unfold E1_set; exact Finset.sum_biUnion hdisj
    rw [hsum_bi, Finset.mul_sum]
    refine le_trans (norm_sum_le _ _) ?_
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc (K_star L) L)
      (fun K => K ≤ K_star L + U)
      (fun K => ‖(1 / ((E1_set L).card : ℂ)) *
        ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖)).symm
    rw [hpart]
    have hhead : ∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K ≤ K_star L + U),
        ‖(1 / ((E1_set L).card : ℂ)) *
          ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
        (3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by
      have hterm : ∀ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K ≤ K_star L + U),
          ‖(1 / ((E1_set L).card : ℂ)) *
            ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
          (((EKL_set L K).card : ℝ) / ((E1_set L).card : ℝ)) * ((3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ)) := by
        intro K hK
        have ⟨hKI, hKU⟩ := Finset.mem_filter.mp hK
        have ⟨hK1, _⟩ := Finset.mem_Icc.mp hKI
        set u := K - K_star L
        have hK_eq : K = K_star L + u := by omega
        have hneK := hEKL_ne u (by omega)
        have hcardK_ne : ((EKL_set L K).card : ℂ) ≠ 0 := by
          rw [hK_eq]; exact Nat.cast_ne_zero.mpr hneK.card_pos.ne'
        have hrew : (1 / ((E1_set L).card : ℂ)) * ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ)) =
            (((EKL_set L K).card : ℂ) / ((E1_set L).card : ℂ)) *
              ((1 / ((EKL_set L K).card : ℂ)) * ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))) := by
          rw [← mul_assoc]; congr 1
          rw [div_mul_div_comm, mul_comm ((E1_set L).card : ℂ), mul_div_mul_left _ _ hcardK_ne]
        rw [hrew, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (by rw [hK_eq]; exact hSaK_ub a ha u (by omega))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hsum_w : ∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K ≤ K_star L + U),
          ((EKL_set L K).card : ℝ) / ((E1_set L).card : ℝ) ≤ 1 := by
        rw [← Finset.sum_div, div_le_one (Nat.cast_pos.mpr hE1_ne.card_pos)]
        have hcardE1 : ((E1_set L).card : ℝ) = ∑ K ∈ Finset.Icc (K_star L) L, ((EKL_set L K).card : ℝ) := by
          unfold E1_set; rw [Finset.card_biUnion hdisj]; push_cast; rfl
        rw [hcardE1]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      calc _ ≤ ∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K ≤ K_star L + U),
              (((EKL_set L K).card : ℝ) / ((E1_set L).card : ℝ)) * ((3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K ≤ K_star L + U), _) * ((3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ)) :=
            (Finset.sum_mul ..).symm
        _ ≤ 1 * ((3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ)) := mul_le_mul_of_nonneg_right hsum_w (by positivity)
        _ = _ := one_mul _
    have htail : ∑ K ∈ (Finset.Icc (K_star L) L).filter (fun K => ¬ K ≤ K_star L + U),
        ‖(1 / ((E1_set L).card : ℂ)) *
          ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
        ε₀ / (4 * (2 ^ R : ℝ)) := by
      have hfilt_eq : (Finset.Icc (K_star L) L).filter (fun K => ¬ K ≤ K_star L + U) =
          (Finset.Icc (K_star L) L).filter (fun K => K_star L + U < K) := by
        ext K; simp [not_le]
      rw [hfilt_eq]
      have hterm : ∀ K ∈ (Finset.Icc (K_star L) L).filter (fun K => K_star L + U < K),
          ‖(1 / ((E1_set L).card : ℂ)) *
            ∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ ≤
          ((EKL_set L K).card : ℝ) / ((E1_set L).card : ℝ) := by
        intro K _
        rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc ‖∑ Z ∈ EKL_set L K, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖
            ≤ ∑ Z ∈ EKL_set L K, ‖eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ := norm_sum_le _ _
          _ = ((EKL_set L K).card : ℝ) := by simp [eTorus_norm_w274]
      exact le_trans (Finset.sum_le_sum hterm) (le_trans (EKL_tail_sum_le_w274 L U hL100) hU_tail)
    have hsum58 : (3 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) + ε₀ / (4 * (2 ^ R : ℝ)) = (5 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ) := by ring
    linarith
  have hTV_le : Collatz.Wave269.TV_R_E1L R L ≤ ε₀ := by
    calc Collatz.Wave269.TV_R_E1L R L
        ≤ (1 / 2 : ℝ) * ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R),
            ‖(1 / ((E1_set L).card : ℂ)) *
              ∑ Z ∈ E1_set L, eTorus ((a : ℝ) * (y0Terras Z : ℝ) / (2 ^ R : ℝ))‖ :=
          TV_R_E1L_le_sum_char_w274 R L hR hE1_ne
      _ ≤ (1 / 2 : ℝ) * ∑ _a ∈ Finset.Ico (1 : ℕ) (2 ^ R), ((5 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hSa_ub) (by norm_num)
      _ = (1 / 2 : ℝ) * (((2 ^ R - 1 : ℕ) : ℝ) * ((5 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (1 / 2 : ℝ) * ((2 ^ R : ℝ) * ((5 / 8 : ℝ) * ε₀ / (2 ^ R : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by norm_num)
          exact_mod_cast Nat.sub_le (2 ^ R) 1
      _ = (5 / 16 : ℝ) * ε₀ := by field_simp [(by positivity : (2 ^ R : ℝ) ≠ 0)]; ring
      _ ≤ ε₀ := by linarith
  linarith

/-- **Pillar 1, Theorem 4 (`theorem_unconditional_O1_superexp_window_and_logstar_E1L`).**
**ALL-TIME HISTORIC CROWN JEWEL (Wave 273B Theorem 3.1):**
FIRST-EVER KERNEL-VERIFIED UNCONDITIONAL `O_{ε₀, R}(1)` EXCEPTIONAL HORIZONS PER SUPER-EXPONENTIAL
WINDOW `H ≤ 2 ^ (M / 4)` AND `O_{ε₀, R}(log2Star N)` GLOBALLY ON `[1, N]` DIRECTLY ON
`Collatz.Wave269.TV_R_E1L` (ZERO BDG, ZERO LLT, ZERO Ridout, ZERO Baker/Yu, ZERO `p`-th moments!). -/
theorem theorem_unconditional_O1_superexp_window_and_logstar_E1L
    (R : ℕ) (ε₀ : ℝ) (hR : 1 ≤ R) (hε₀_pos : 0 < ε₀) :
    (∃ M₀ C₁ : ℕ, ∀ M ≥ M₀, ∀ H : ℕ, 3 ≤ H → H ≤ 2 ^ (M / 4) →
      ((Finset.Ico M (M + H)).filter (fun L => ε₀ < Collatz.Wave269.TV_R_E1L R L)).card ≤ C₁) ∧
    (∃ C₂ : ℕ, ∀ N ≥ 3,
      ((Finset.Ico 1 (N + 1)).filter (fun L => ε₀ < Collatz.Wave269.TV_R_E1L R L)).card ≤
        C₂ * log2Star N) := by
  obtain ⟨hth_lo, hth_hi, _, _, _, _, _, _⟩ := theta_p_q_brackets_w274
  set η : ℝ := min (1 / 4 : ℝ) (ε₀ / (40 * (2 ^ R : ℝ)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le4 : η ≤ 1 / 4 := min_le_left _ _
  have h10η : 10 * η ≤ ε₀ / (4 * (2 ^ R : ℝ)) := by
    have h1 : η ≤ ε₀ / (40 * (2 ^ R : ℝ)) := min_le_right _ _
    have h2 : 10 * (ε₀ / (40 * (2 ^ R : ℝ))) = ε₀ / (4 * (2 ^ R : ℝ)) := by ring
    linarith
  set T_sm : ℕ := Nat.ceil (η⁻¹ ^ 2)
  set log_fac : ℝ := 3 * Real.log (1 / η) + 5
  have hlog_fac_ge5 : 5 ≤ log_fac := by
    have h1 : (4 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ hη_pos]; linarith
    have h2 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by linarith)
    dsimp [log_fac]; linarith
  have hex_U : ∃ U : ℕ, 240 * (4 / 5 : ℝ) ^ (U + 1) ≤ ε₀ / (4 * (2 ^ R : ℝ)) := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
    obtain ⟨U, hU⟩ := (Metric.tendsto_atTop.mp hlim) (ε₀ / (960 * (2 ^ R : ℝ))) (by positivity)
    refine ⟨U, ?_⟩
    have h1 := hU (U + 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 : 240 * (ε₀ / (960 * (2 ^ R : ℝ))) = ε₀ / (4 * (2 ^ R : ℝ)) := by ring
    nlinarith
  obtain ⟨U, hU_tail⟩ := hex_U
  set ε_thr : ℝ := ε₀ / (16 * (2 ^ R : ℝ) * log_fac)
  have hε_thr_pos : 0 < ε_thr := by dsimp [ε_thr]; positivity
  set ε₁ : ℝ := min 1 (ε_thr / 1600)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have h800_ε1 : 800 * ε₁ ≤ ε_thr / 2 := by have : ε₁ ≤ ε_thr / 1600 := min_le_right _ _; linarith
  set A₀_max : ℕ := max (R + 5) (T_sm + 6)
  set E₀ : ℕ := A₀_max + 3 + R + 20
  set H₀ : ℕ := 2 ^ (E₀ - 2)
  set M_c0 : ℝ := 3200 * (θ_c + 1) * ((2 ^ R : ℝ) * ((T_sm : ℝ) + 1))
  have hex_M0 : ∃ M₀ : ℕ, 100 ≤ M₀ ∧ 8 * (U + 1) ^ 2 ≤ M₀ ∧ 16 * (T_sm + 20) ≤ M₀ ∧
      ∀ L : ℕ, M₀ ≤ L → M_c0 * (L : ℝ) / (3 : ℝ) ^ (L / 4) ≤ ε_thr / 2 := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
    obtain ⟨Q₁, hQ₁⟩ := (Metric.tendsto_atTop.mp hlim) ((ε_thr / 2) / (4 * M_c0 + 1)) (by positivity)
    set M₀ : ℕ := max (max 100 (8 * (U + 1) ^ 2)) (max (16 * (T_sm + 20)) (4 * Q₁ + 40))
    refine ⟨M₀, by omega, by omega, by omega, fun L hL => ?_⟩
    set q := L / 4
    have hq_ge : Q₁ ≤ q := by dsimp [q, M₀] at hL ⊢; omega
    have h1 := hQ₁ q hq_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2_ge : ((q : ℝ) + 1) ≤ (2 : ℝ) ^ q := by
      have : q + 1 ≤ 2 ^ q := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := q))
      exact_mod_cast this
    have hL_le : (L : ℝ) ≤ 4 * ((q : ℝ) + 1) := by
      have : L ≤ 4 * (q + 1) := by dsimp [q]; omega
      exact_mod_cast this
    have hdiv_le : (L : ℝ) / (3 : ℝ) ^ q ≤ 4 * (2 / 3 : ℝ) ^ q := by
      have hnum : (L : ℝ) ≤ 4 * (2 : ℝ) ^ q := by linarith
      have hrew : (4 * (2 : ℝ) ^ q) / (3 : ℝ) ^ q = 4 * (2 / 3 : ℝ) ^ q := by
        rw [mul_div_assoc, ← div_pow]
      exact le_trans (div_le_div_of_nonneg_right hnum (by positivity)) (le_of_eq hrew)
    have hMc0_nn : 0 ≤ M_c0 := by dsimp [M_c0]; positivity
    calc M_c0 * (L : ℝ) / (3 : ℝ) ^ q
        = M_c0 * ((L : ℝ) / (3 : ℝ) ^ q) := by ring
      _ ≤ M_c0 * (4 * (2 / 3 : ℝ) ^ q) := mul_le_mul_of_nonneg_left hdiv_le hMc0_nn
      _ = (4 * M_c0) * (2 / 3 : ℝ) ^ q := by ring
      _ ≤ (4 * M_c0 + 1) * ((ε_thr / 2) / (4 * M_c0 + 1)) :=
          mul_le_mul (by linarith) h1.le (by positivity) (by linarith)
      _ = ε_thr / 2 := mul_div_cancel₀ _ (by linarith)
  obtain ⟨M₀, hM0_100, hM0_U2, hM0_T, hM0_err⟩ := hex_M0
  let C_main : ℕ → ℕ → ℤ → ℕ := fun a u t =>
    if h : 1 ≤ a ∧ a < 2 ^ R then
      Classical.choose (main_fam_O1_w274 R A₀_max a u t ε₁ hR hε₁_pos (by dsimp [A₀_max]; omega) h.1 h.2)
    else 0
  let C_edge : ℕ → ℤ → ℕ := fun u t =>
    if h : t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0 then
      Classical.choose (edge_fam_O1_w274 R T_sm A₀_max u t ε₁ hε₁_pos (by dsimp [A₀_max]; omega) h)
    else 0
  set C₁ : ℕ := max H₀
    ((∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R), ∑ u ∈ Finset.range (U + 1),
        ∑ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ), C_main a u t) +
     (∑ u ∈ Finset.range (U + 1),
        ∑ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0, C_edge u t))
  -- Prove Part 1: `O_{ε₀, R}(1)` per super-exponential window `3 ≤ H ≤ 2^(M / 4)`!
  have hpart1 : ∀ M ≥ M₀, ∀ H : ℕ, 3 ≤ H → H ≤ 2 ^ (M / 4) →
      ((Finset.Ico M (M + H)).filter (fun L => ε₀ < Collatz.Wave269.TV_R_E1L R L)).card ≤ C₁ := by
    intro M hM H hH3 hH_exp
    by_cases hH_small : H < H₀
    · have hcard : ((Finset.Ico M (M + H)).filter (fun L => ε₀ < Collatz.Wave269.TV_R_E1L R L)).card ≤ H := by
        have h1 := Finset.card_le_card (Finset.filter_subset (fun L => ε₀ < Collatz.Wave269.TV_R_E1L R L) (Finset.Ico M (M + H)))
        rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at h1
      exact le_trans hcard (le_trans (le_of_lt hH_small) (le_max_left _ _))
    · push Not at hH_small
      set E : ℕ := Nat.log 2 H + 2
      have hH_lo : 2 ^ (E - 2) ≤ H := by
        dsimp only [E]; rw [Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 (by omega)
      have hH_hi : H < 2 ^ (E - 1) := by
        dsimp only [E]; rw [show Nat.log 2 H + 2 - 1 = Nat.log 2 H + 1 by omega]
        exact Nat.lt_pow_succ_log_self (by norm_num) H
      have hE_ge_E0 : E₀ ≤ E := by
        by_contra hlt; push Not at hlt
        have hpow : 2 ^ (E - 1) ≤ 2 ^ (E₀ - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        change 2 ^ (E₀ - 2) ≤ H at hH_small; omega
      have hE_ge_A0 : A₀_max + 3 + R + 20 ≤ E := hE_ge_E0
      have hE_le_M4 : E ≤ M / 4 + 2 := by
        have hlog : Nat.log 2 H ≤ M / 4 := by
          calc Nat.log 2 H ≤ Nat.log 2 (2 ^ (M / 4)) := Nat.log_mono_right hH_exp
            _ = M / 4 := Nat.log_pow (by norm_num) _
        dsimp only [E]; omega
      have hcover := superexp_cover_w274 R M H E U A₀_max ε₀ η ε₁ hR hε₀_pos hη_pos hη_le4 h10η hU_tail
        hε₁_pos (le_max_left _ _) (le_max_right _ _) hE_ge_A0 hE_le_M4
        (le_trans hM0_100 hM) (le_trans hM0_U2 hM) (le_trans hM0_T hM) h800_ε1
        (fun L hML => hM0_err L (le_trans hM hML))
      have hcard_main : ((Finset.Ico (1 : ℕ) (2 ^ R)).biUnion fun a =>
          (Finset.range (U + 1)).biUnion fun u =>
            (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).biUnion fun t =>
              (Finset.Ico M (M + H)).filter (fun L =>
                let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
                let s : ℕ := zL.val % 2 ^ R
                let a' : ℕ := ((a : ZMod (2 ^ R)) * ((s : ZMod (2 ^ R))⁻¹)).val
                let c_m : ℤ := (a' : ℤ) + (2 ^ R : ℤ) * t
                let v : ℕ := c_m.natAbs.factorization 2
                let c_odd : ℤ := c_m / (2 : ℤ) ^ v
                let B_eff := E + v - 3 - R
                ε₁ < YE_polylog E (B_eff + 4) A₀_max B_eff R v u c_odd zL)).card ≤
          ∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ R), ∑ u ∈ Finset.range (U + 1),
            ∑ t ∈ Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ), C_main a u t := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun a ha => ?_)
        have ⟨ha1, ha2⟩ := Finset.mem_Ico.mp ha
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun u _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun t _ => ?_)
        have hspec := Classical.choose_spec
          (main_fam_O1_w274 R A₀_max a u t ε₁ hR hε₁_pos (le_max_left _ _) ha1 ha2)
          M H E hE_ge_A0 hH_lo hH_hi
        have hCm_eq : C_main a u t =
            Classical.choose (main_fam_O1_w274 R A₀_max a u t ε₁ hR hε₁_pos (le_max_left _ _) ha1 ha2) :=
          dite_eq_left ⟨ha1, ha2⟩
        rw [hCm_eq]; exact hspec
      have hcard_edge : ((Finset.range (U + 1)).biUnion fun u =>
          ((Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0).biUnion fun t =>
            (Finset.Ico M (M + H)).filter (fun L =>
              let zL : ZMod (2 ^ E) := -((3 : ZMod (2 ^ E))⁻¹) ^ (K_star L + u)
              let v : ℕ := t.natAbs.factorization 2
              let c_odd : ℤ := t / (2 : ℤ) ^ v
              let B_eff := E + v - 3
              ε₁ < YE_polylog E (B_eff + 4) A₀_max B_eff 0 v u c_odd zL)).card ≤
          ∑ u ∈ Finset.range (U + 1),
            ∑ t ∈ (Finset.Icc (-(T_sm : ℤ)) (T_sm : ℤ)).erase 0, C_edge u t := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun u _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun t ht => ?_)
        have hspec := Classical.choose_spec
          (edge_fam_O1_w274 R T_sm A₀_max u t ε₁ hε₁_pos (le_max_right _ _) ht)
          M H E hE_ge_A0 hH_lo hH_hi
        have hCe_eq : C_edge u t =
            Classical.choose (edge_fam_O1_w274 R T_sm A₀_max u t ε₁ hε₁_pos (le_max_right _ _) ht) :=
          dite_eq_left ht
        rw [hCe_eq]; exact hspec
      calc ((Finset.Ico M (M + H)).filter (fun L => ε₀ < Collatz.Wave269.TV_R_E1L R L)).card
          ≤ _ := Finset.card_le_card hcover
        _ ≤ _ + _ := Finset.card_union_le _ _
        _ ≤ _ + _ := Nat.add_le_add hcard_main hcard_edge
        _ ≤ C₁ := le_max_right _ _
  refine ⟨⟨M₀, C₁, hpart1⟩, ?_⟩
  -- Part 2: Global `O_{ε₀, R}(log2Star N)` tower collapse via `Wave273.theorem_superexp_window_polylog_E1L.2.2`!
  set M₀' : ℕ := max 40 M₀
  set C₁' : ℕ := max 1 C₁
  refine ⟨M₀' + 4 * C₁', fun N hN3 => ?_⟩
  have htower := Collatz.Wave273.theorem_superexp_window_polylog_E1L.2.2
    (Collatz.Wave269.TV_R_E1L R) ε₀ (C₁' : ℝ) M₀' (le_trans (by norm_num : 12 ≤ 40) (le_max_left _ _)) (by positivity)
    (fun M H hM hH3 hH_exp => by
      have h1 := hpart1 M (le_trans (le_max_right _ _) hM) H hH3 hH_exp
      exact_mod_cast le_trans h1 (le_max_right _ _))
    (2 * (log2Star N + 1))
  have hN_le_tower : N ≤ Collatz.Wave273.superExpTowerStep^[2 * (log2Star N + 1)] M₀' := by
    calc N ≤ tow2 (log2Star N + 1) := le_of_lt (lt_tow2_log2Star_succ_w274 N)
      _ ≤ Collatz.Wave273.superExpTowerStep^[2 * (log2Star N + 1)] M₀' :=
        tow2_le_superExpTowerStep_iter_w274 M₀' (le_max_left _ _) (log2Star N + 1)
  have hsub_N : (Finset.Ico 1 (N + 1)).filter (fun L => ε₀ < Collatz.Wave269.TV_R_E1L R L) ⊆
      (Finset.Icc 1 (Collatz.Wave273.superExpTowerStep^[2 * (log2Star N + 1)] M₀')).filter
        (fun L => ε₀ < Collatz.Wave269.TV_R_E1L R L) := by
    intro L hL
    have ⟨hLI, hTV⟩ := Finset.mem_filter.mp hL
    have ⟨h1, h2⟩ := Finset.mem_Ico.mp hLI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, hTV⟩
  have hcard_R : (((Finset.Ico 1 (N + 1)).filter (fun L => ε₀ < Collatz.Wave269.TV_R_E1L R L)).card : ℝ) ≤
      (M₀' : ℝ) + ((2 * (log2Star N + 1) : ℕ) : ℝ) * (C₁' : ℝ) :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub_N) htower
  have hcard_N : ((Finset.Ico 1 (N + 1)).filter (fun L => ε₀ < Collatz.Wave269.TV_R_E1L R L)).card ≤
      M₀' + 2 * (log2Star N + 1) * C₁' := by
    have : (((Finset.Ico 1 (N + 1)).filter (fun L => ε₀ < Collatz.Wave269.TV_R_E1L R L)).card : ℝ) ≤
        ((M₀' + 2 * (log2Star N + 1) * C₁' : ℕ) : ℝ) := by
      push_cast at hcard_R ⊢; exact hcard_R
    exact_mod_cast this
  have hls_pos : 1 ≤ log2Star N := log2Star_pos_of_ge_two_w274 N (by omega)
  have h1 : M₀' ≤ M₀' * log2Star N := Nat.le_mul_of_pos_right M₀' (by omega)
  have h2 : 2 * (log2Star N + 1) * C₁' ≤ 4 * C₁' * log2Star N := by
    have : log2Star N + 1 ≤ 2 * log2Star N := by omega
    calc 2 * (log2Star N + 1) * C₁'
        ≤ 2 * (2 * log2Star N) * C₁' := Nat.mul_le_mul_right C₁' (Nat.mul_le_mul_left 2 this)
      _ = 4 * C₁' * log2Star N := by ring
  calc ((Finset.Ico 1 (N + 1)).filter (fun L => ε₀ < Collatz.Wave269.TV_R_E1L R L)).card
      ≤ M₀' + 2 * (log2Star N + 1) * C₁' := hcard_N
    _ ≤ M₀' * log2Star N + 4 * C₁' * log2Star N := Nat.add_le_add h1 h2
    _ = (M₀' + 4 * C₁') * log2Star N := by ring

end Pillar1UnconditionalO1LogStarE1L

/-! ============================================================================================
# PILLAR 2: UNIVERSAL `K / (m + C)` ALL-ARC PERTURBATION, SHARP TELESCOPING-LP `m`-CIRCUIT
# VALLEY WALL + ZERO-`2^{71}` EXCLUSION THROUGH `m ≤ 5`, AND UNBOUNDED-LETTER `r_g`-COLLISION
# WALL & `{1, 2, 3, 4}^g` SURJECTIVITY (Wave 273C Theorems 1, 2, 3)
============================================================================================ -/

section Pillar2UniversalAllArcMCircuitAndRG

open Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN
open Collatz.Wave270
open Collatz.Wave271
open Collatz.Wave272
open Collatz.Wave273
open Collatz.Theory.RhinWuTwoLogAndHermitePade

/-- **Pillar 2, Theorem 5 (`theorem_universal_K_div_m_plus_C_all_arc_perturbation`).**
Master Universal `K / (m + C)` All-Arc Perturbation Theorem (Wave 273C Theorem 1):
For ANY cyclic base word `w₀ : Fin K → ℕ` with subword complexity `p_{w₀}(g) ≤ C * g + D` and
ANY primitive `3x ± 1` cycle word `w : Fin K → ℕ` differing from `w₀` on `m` contiguous cyclic
dirty clusters of lengths `lens i ≥ 1` and total dirty length `Δ = ∑ i, lens i`:
forces a repeated cyclic factor of length `g = (K - Δ + m - D - 1) / (m + C) ∈ [1, K - 1]` and
the exact exponential cycle wall via `Wave272.theorem_universal_repeated_factor_cycle_wall`. -/
theorem theorem_universal_K_div_m_plus_C_all_arc_perturbation
    (K C D m : ℕ) (hK2 : 2 ≤ K) (hCD : 1 ≤ C + D) (hmC : 1 ≤ m + C)
    (w₀ w : Fin K → ℕ)
    (hw_pos : ∀ j : Fin K, 1 ≤ w j)
    (hne_pow : (2 : ℤ) ^ prefSum w K ≠ (3 : ℤ) ^ K)
    (hdvd : Int.natAbs ((2 : ℤ) ^ prefSum w K - (3 : ℤ) ^ K) ∣ Q_carry 3 K w)
    (hprim : ∀ h : ℕ, 1 ≤ h → h < K → rotWord h w ≠ w)
    (hcomp : ∀ g : ℕ, 1 ≤ g → g ≤ K → subwordComplexity (by omega : 0 < K) w₀ g ≤ C * g + D)
    (starts lens : Fin m → ℕ) (hlens : ∀ i : Fin m, 1 ≤ lens i)
    (hdirty : ∀ j : Fin K, w j ≠ w₀ j →
      ∃ i : Fin m, ∃ t : ℕ, t < lens i ∧ j.val = (starts i + t) % K)
    (hK_ge : (∑ i : Fin m, lens i) + D + C + 1 ≤ K) :
    let Δ := ∑ i : Fin m, lens i
    let g := (K - Δ + m - D - 1) / (m + C)
    1 ≤ g ∧ g < K ∧
    (∃ s₁ s₂ : Fin K, s₁ ≠ s₂ ∧
      cyclicFactor (by omega : 0 < K) w g s₁ = cyclicFactor (by omega : 0 < K) w g s₂) ∧
    1 - Real.exp (-|(prefSum w K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|) <
      ((K : ℝ) / 6) * (2 : ℝ) ^ wordOsc (by omega : 0 < K) w * (3 : ℝ) ^ (-(g : ℝ)) := by
  have hK : 0 < K := by omega
  set Δ : ℕ := ∑ i : Fin m, lens i
  set g : ℕ := (K - Δ + m - D - 1) / (m + C)
  have hm_le_Δ : m ≤ Δ := by
    calc m = ∑ _i : Fin m, (1 : ℕ) := by simp
      _ ≤ ∑ i : Fin m, lens i := Finset.sum_le_sum fun i _ => hlens i
  have hg1 : 1 ≤ g := by
    dsimp only [g]; exact Nat.div_pos (by omega) (by omega)
  have hmul_le : (m + C) * g ≤ K - Δ + m - D - 1 := Nat.mul_div_le _ _
  have hg_lt : g < K := by
    have h1 : g ≤ (m + C) * g := Nat.le_mul_of_pos_left g (by omega)
    have h2 : K - Δ + m - D - 1 ≤ K - 1 := by omega
    omega
  -- For each cluster `i`, at most `g + lens i - 1` starting positions touch cluster `i`.
  let badOf (i : Fin m) : Finset (Fin K) :=
    (Finset.range (g + lens i - 1)).image (fun u =>
      ⟨(starts i + (K - 1) * (g - 1) + u) % K, Nat.mod_lt _ hK⟩)
  let Bad : Finset (Fin K) := Finset.univ.biUnion badOf
  have hbad_card : Bad.card ≤ m * g + Δ - m := by
    have h1 : Bad.card ≤ ∑ i : Fin m, (badOf i).card := Finset.card_biUnion_le
    have h2 : ∀ i : Fin m, (badOf i).card ≤ g + lens i - 1 := fun i =>
      le_trans Finset.card_image_le (by rw [Finset.card_range])
    have hsum_le : ∑ i : Fin m, (g + lens i - 1) = m * g + Δ - m := by
      have hrewrite : ∀ i : Fin m, g + lens i - 1 + 1 = g + lens i := fun i => by have := hlens i; omega
      have hplus : (∑ i : Fin m, (g + lens i - 1)) + m = m * g + Δ := by
        calc (∑ i : Fin m, (g + lens i - 1)) + m
            = ∑ i : Fin m, (g + lens i - 1) + ∑ _i : Fin m, (1 : ℕ) := by simp
          _ = ∑ i : Fin m, (g + lens i - 1 + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ i : Fin m, (g + lens i) := Finset.sum_congr rfl fun i _ => hrewrite i
          _ = (∑ _i : Fin m, g) + (∑ i : Fin m, lens i) := Finset.sum_add_distrib
          _ = m * g + Δ := by simp [Δ]
      omega
    exact le_trans h1 (le_trans (Finset.sum_le_sum fun i _ => h2 i) (le_of_eq hsum_le))
  let S_clean : Finset (Fin K) := Finset.univ \ Bad
  have hclean_card : C * g + D + 1 ≤ S_clean.card := by
    have h1 : S_clean.card = K - Bad.card := by
      dsimp only [S_clean]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have h2 : m * g + C * g ≤ K - Δ + m - D - 1 := by
      rw [← add_mul]; exact hmul_le
    omega
  -- Every `s ∈ S_clean` agrees with `w₀` across all `g` positions!
  have hclean_eq : ∀ s ∈ S_clean, cyclicFactor hK w g s = cyclicFactor hK w₀ g s := by
    intro s hs
    have hs_not : s ∉ Bad := (Finset.mem_sdiff.mp hs).2
    funext r
    unfold cyclicFactor
    by_contra hne
    obtain ⟨i, t, ht_lt, hmod⟩ := hdirty ⟨(s.val + r.val) % K, Nat.mod_lt _ hK⟩ hne
    dsimp only at hmod
    apply hs_not
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ?_⟩
    set u := (g - 1 - r.val) + t
    have hu_lt : u < g + lens i - 1 := by have := r.isLt; have := hlens i; dsimp only [u]; omega
    refine ⟨u, Finset.mem_range.mpr hu_lt, Fin.ext ?_⟩
    dsimp only
    have hmod_step : (starts i + (K - 1) * (g - 1) + u) % K = (s.val + K * (g - 1)) % K := by
      have h1 : starts i + (K - 1) * (g - 1) + u = (starts i + t) + ((K - 1) * (g - 1) + (g - 1 - r.val)) := by
        dsimp only [u]; omega
      have h2 : s.val + K * (g - 1) = (s.val + r.val) + ((K - 1) * (g - 1) + (g - 1 - r.val)) := by
        have := r.isLt
        have hK1 : K * (g - 1) = (K - 1) * (g - 1) + (g - 1) := by
          have : K = (K - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      rw [h1, h2, Nat.add_mod, ← hmod, ← Nat.add_mod]
    rw [hmod_step, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
  -- Pigeonhole on `S_clean → image (cyclicFactor hK w₀ g)`!
  have hcomp_lt : (Finset.univ.image (cyclicFactor hK w₀ g)).card < S_clean.card := by
    have hc : (Finset.univ.image (cyclicFactor hK w₀ g)).card = subwordComplexity hK w₀ g := rfl
    have hle := hcomp g hg1 (le_of_lt hg_lt)
    omega
  obtain ⟨s₁, hs₁, s₂, hs₂, hs_ne, heq0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcomp_lt
    (fun s _ => Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
  have hrep : cyclicFactor hK w g s₁ = cyclicFactor hK w g s₂ := by
    rw [hclean_eq s₁ hs₁, hclean_eq s₂ hs₂, heq0]
  have hwall := theorem_universal_repeated_factor_cycle_wall K g hK2 (le_of_lt hg_lt) w hw_pos
    hne_pow hdvd hprim s₁ s₂ hs_ne hrep
  exact ⟨hg1, hg_lt, ⟨s₁, s₂, hs_ne, hrep⟩, hwall⟩

/-! ### Theorem 6: Sharp 15-Line Telescoping-LP `m`-Circuit Valley Wall (Wave 273C Theorem 2(2)) -/

/-- Exact telescoping-LP slope `α_m = (θ_c - 1) / (θ_c^m - 1)` for `m`-circuit cycles. -/
noncomputable def mCircuitAlpha (m : ℕ) : ℝ :=
  (θ_c - 1) / (θ_c ^ m - 1)

/-- Exact telescoping-LP bonus coefficient `b_m = 1 / (θ_c - 1) - m / (θ_c^m - 1)`. -/
noncomputable def mCircuitBonus (m : ℕ) : ℝ :=
  1 / (θ_c - 1) - (m : ℝ) / (θ_c ^ m - 1)

/-- Exact geometric weight sum identity for the telescoping LP:
for `m ≥ 1` and `θ > 1`, `∑_{r < m} θ^(m - 1 - r) = (θ^m - 1) / (θ - 1)`. -/
private lemma geom_weight_sum_w274 (θ : ℝ) (hθ : 1 < θ) : ∀ m : ℕ,
    ∑ r : Fin m, θ ^ (m - 1 - r.val) = (θ ^ m - 1) / (θ - 1) := by
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 : ∀ r : Fin m, θ ^ (m - r.val) = θ * θ ^ (m - 1 - r.val) := fun r => by
      rw [show m - r.val = (m - 1 - r.val) + 1 by omega, pow_succ']
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
    rw [Finset.sum_congr rfl (fun r _ => h1 r), ← Finset.mul_sum, ih]
    field_simp [(by linarith : θ - 1 ≠ 0)]; ring

/-- Exact weighted-index sum identity for the telescoping LP bonus:
`∑_{r < m} r * θ^(m - 1 - r) = ((θ^m - 1) / (θ - 1)) * (1 / (θ - 1) - m / (θ^m - 1))`. -/
private lemma geom_weighted_idx_sum_w274 (θ : ℝ) (hθ : 1 < θ) : ∀ m : ℕ, 1 ≤ m →
    ∑ r : Fin m, (r.val : ℝ) * θ ^ (m - 1 - r.val) =
      ((θ ^ m - 1) / (θ - 1)) * (1 / (θ - 1) - (m : ℝ) / (θ ^ m - 1)) := by
  intro m hm
  have hθ1 : θ - 1 ≠ 0 := by linarith
  have hθm : θ ^ m - 1 ≠ 0 := by
    have : (1 : ℝ) < θ ^ m := one_lt_pow₀ hθ (by omega)
    linarith
  have hcore : ∀ n : ℕ, (θ - 1) ^ 2 * ∑ r : Fin n, (r.val : ℝ) * θ ^ (n - 1 - r.val) =
      θ ^ n - 1 - (n : ℝ) * (θ - 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have h1 : ∀ r : Fin n, (r.val : ℝ) * θ ^ (n - r.val) = θ * ((r.val : ℝ) * θ ^ (n - 1 - r.val)) := fun r => by
        rw [show n - r.val = (n - 1 - r.val) + 1 by omega, pow_succ']; ring
      rw [Finset.sum_congr rfl (fun r _ => h1 r), ← Finset.mul_sum, mul_add]
      have h2 : (θ - 1) ^ 2 * (θ * ∑ r : Fin n, (r.val : ℝ) * θ ^ (n - 1 - r.val)) =
          θ * ((θ - 1) ^ 2 * ∑ r : Fin n, (r.val : ℝ) * θ ^ (n - 1 - r.val)) := by ring
      rw [h2, ih]; push_cast; ring
  have hc := hcore m
  field_simp [hθ1, hθm]
  linarith [hc]

/-- Exact 15-line telescoping-LP inequality on `Fin m'`:
if `y_0 ≥ k_r + r * γ - (θ - 1) * ∑_{j < r} k_j` for all `r : Fin m'`, then
`y_0 ≥ ((θ - 1) / (θ^m' - 1)) * (∑ j, k_j) + (1 / (θ - 1) - m' / (θ^m' - 1)) * γ`! -/
private lemma telescoping_lp_fin_w274 (θ γ y₀ : ℝ) (m' : ℕ) (k : Fin m' → ℝ)
    (hθ : 1 < θ) (hm' : 1 ≤ m')
    (hstep : ∀ r : Fin m',
      k r + (r.val : ℝ) * γ - (θ - 1) * ∑ j ∈ Finset.univ.filter (fun j : Fin m' => j.val < r.val), k j ≤ y₀) :
    ((θ - 1) / (θ ^ m' - 1)) * (∑ j : Fin m', k j) +
      (1 / (θ - 1) - (m' : ℝ) / (θ ^ m' - 1)) * γ ≤ y₀ := by
  let w : Fin m' → ℝ := fun r => θ ^ (m' - 1 - r.val)
  have hw_pos : ∀ r : Fin m', 0 < w r := fun r => pow_pos (by linarith) _
  have hw_sum : ∑ r : Fin m', w r = (θ ^ m' - 1) / (θ - 1) := geom_weight_sum_w274 θ hθ m'
  have hw_sum_pos : 0 < ∑ r : Fin m', w r := by
    rw [hw_sum]; exact div_pos (by linarith [one_lt_pow₀ hθ (by omega : m' ≠ 0)]) (by linarith)
  -- Multiply `hstep r` by `w r` and sum over `r : Fin m'`:
  have hweighted : ∑ r : Fin m', w r * (k r + (r.val : ℝ) * γ -
      (θ - 1) * ∑ j ∈ Finset.univ.filter (fun j : Fin m' => j.val < r.val), k j) ≤
      (∑ r : Fin m', w r) * y₀ := by
    calc _ ≤ ∑ r : Fin m', w r * y₀ :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hstep r) (hw_pos r).le
      _ = (∑ r : Fin m', w r) * y₀ := (Finset.sum_mul ..).symm
  -- Swap the double sum: `∑_r w_r ∑_{j < r} k_j = ∑_j k_j * ∑_{r > j} w_r`!
  have hswap : ∑ r : Fin m', w r * ∑ j ∈ Finset.univ.filter (fun j : Fin m' => j.val < r.val), k j =
      ∑ j : Fin m', k j * ∑ r ∈ Finset.univ.filter (fun r : Fin m' => j.val < r.val), w r := by
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  -- Exact telescoping coefficient: `w j - (θ - 1) * ∑_{r > j} w r = 1`!
  have hcoeff : ∀ j : Fin m',
      w j - (θ - 1) * ∑ r ∈ Finset.univ.filter (fun r : Fin m' => j.val < r.val), w r = 1 := by
    intro j
    have hgt_sum : ∑ r ∈ Finset.univ.filter (fun r : Fin m' => j.val < r.val), w r =
        ∑ t : Fin (m' - 1 - j.val), θ ^ ((m' - 1 - j.val) - 1 - t.val) := by
      refine Finset.sum_bij (fun r hr => ⟨r.val - (j.val + 1), by have := (Finset.mem_filter.mp hr).2; omega⟩)
        ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_univ _
      · intro r₁ h1 r₂ h2 heq
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
        have hval := congrArg Fin.val heq; dsimp only at hval; exact Fin.ext (by omega)
      · intro t _
        refine ⟨⟨j.val + 1 + t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
        exact Fin.ext (by dsimp only; omega)
      · intro r hr; have := (Finset.mem_filter.mp hr).2
        dsimp only [w]; congr 1; omega
    rw [hgt_sum, geom_weight_sum_w274 θ hθ (m' - 1 - j.val)]
    dsimp only [w]; field_simp [(by linarith : θ - 1 ≠ 0)]; ring
  -- Simplify LHS of `hweighted`:
  have hlhs_eq : ∑ r : Fin m', w r * (k r + (r.val : ℝ) * γ -
      (θ - 1) * ∑ j ∈ Finset.univ.filter (fun j : Fin m' => j.val < r.val), k j) =
      (∑ j : Fin m', k j) + (∑ r : Fin m', (r.val : ℝ) * w r) * γ := by
    have h1 : ∀ r : Fin m', w r * (k r + (r.val : ℝ) * γ -
        (θ - 1) * ∑ j ∈ Finset.univ.filter (fun j : Fin m' => j.val < r.val), k j) =
        w r * k r + ((r.val : ℝ) * w r) * γ -
        (θ - 1) * (w r * ∑ j ∈ Finset.univ.filter (fun j : Fin m' => j.val < r.val), k j) := fun r => by ring
    rw [Finset.sum_congr rfl (fun r _ => h1 r), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, hswap, Finset.mul_sum]
    have h2 : ∑ r : Fin m', w r * k r -
        ∑ j : Fin m', (θ - 1) * (k j * ∑ r ∈ Finset.univ.filter (fun r : Fin m' => j.val < r.val), w r) =
        ∑ j : Fin m', k j * (w j - (θ - 1) * ∑ r ∈ Finset.univ.filter (fun r : Fin m' => j.val < r.val), w r) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∑ j : Fin m', k j * (w j - (θ - 1) * ∑ r ∈ Finset.univ.filter (fun r : Fin m' => j.val < r.val), w r) =
        ∑ j : Fin m', k j := by
      refine Finset.sum_congr rfl fun j _ => by rw [hcoeff j, mul_one]
    linarith [h2, h3]
  rw [hlhs_eq, geom_weighted_idx_sum_w274 θ hθ m' hm', hw_sum] at hweighted
  have hθ1 : 0 < θ - 1 := by linarith
  have hθm : 0 < θ ^ m' - 1 := by linarith [one_lt_pow₀ hθ (by omega : m' ≠ 0)]
  have hrew : ((∑ j : Fin m', k j) + (θ ^ m' - 1) / (θ - 1) * (1 / (θ - 1) - (m' : ℝ) / (θ ^ m' - 1)) * γ) /
      ((θ ^ m' - 1) / (θ - 1)) =
      ((θ - 1) / (θ ^ m' - 1)) * (∑ j : Fin m', k j) + (1 / (θ - 1) - (m' : ℝ) / (θ ^ m' - 1)) * γ := by
    field_simp [hθ1.ne', hθm.ne']
  rw [← hrew]
  exact (div_le_iff₀ (div_pos hθm hθ1)).mpr (by linarith)

/-- Elementary `log` inequality for `3x - 1` valley sum: for `0 < u ≤ 1 / 9`,
`-Real.log (1 - u) < (9 / 8) * u`. -/
private lemma neg_log_one_sub_lt_w274 {u : ℝ} (hu0 : 0 < u) (hu9 : u ≤ 1 / 9) :
    -Real.log (1 - u) < (9 / 8 : ℝ) * u := by
  have h1 : 0 < 1 - u := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos h1)
  have hneg : -Real.log (1 - u) = Real.log (1 / (1 - u)) := by rw [one_div, Real.log_inv]
  rw [hneg]
  have hsub : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp [h1.ne']; ring
  rw [hsub] at hlog
  have h98 : u / (1 - u) ≤ (9 / 8 : ℝ) * u := by
    rw [div_le_iff₀ h1]; nlinarith
  have hstrict : Real.log (1 / (1 - u)) < 1 / (1 - u) - 1 := by
    have hne : (1 : ℝ) / (1 - u) ≠ 1 := by
      intro h; have := (div_eq_one_iff_eq h1.ne').mp h; linarith
    exact Real.log_lt_sub_one_of_pos (div_pos one_pos h1) hne
  rw [hsub] at hstrict; linarith

/-- **Pillar 2, Theorem 6 (`theorem_telescoping_lp_m_circuit_valley_wall`).**
Exact Sharp Telescoping-LP `m`-Circuit Valley Wall (Wave 273C Theorem 2(2)) — ZERO `2^{71}` floor,
ALL `m ≥ 1`, BOTH `3x + 1` (`ε = 1`) and `3x - 1` (`ε = -1`):
For ANY positive odd `3x + ε` cycle `(x, w)` of length `K ≥ 1` (`x_j ≥ 3` odd, `w_j ≥ 1`,
`2^(w j) * x ((j + 1) % K) = 3 * x j + ε`) with `m' = #{j : 2 ≤ w j} ∈ [1, m]`, letting
`x_min := min_j x_j`, `S := ∑ j, w j`, `γ_ε := if ε = 1 then Real.log (7 / 4) / Real.log 2 else 1`:
1. `0 ≤ mCircuitBonus m'` and `mCircuitAlpha m ≤ mCircuitAlpha m'`,
2. **Sharp Valley Lower Bound:**
   `((x_min : ℤ) + ε : ℝ) ≥ (2 : ℝ) ^ (mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ_ε)`,
3. **Exponential `Λ_+` Wall (`ε = 1`):**
   `0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3`,
   `(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 < (m' : ℝ) / (x_min : ℝ)`, and
   `(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 < (4 * (m' : ℝ) / 3) * (2 : ℝ) ^ (-(mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ_ε))`,
4. **Exponential `Λ_-` Wall (`ε = -1`):**
   `0 < (K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2`,
   `(K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 < (9 * (m' : ℝ) / 8) / ((x_min : ℝ) - 1)`, and
   `(K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 < (9 * (m' : ℝ) / 8) * (2 : ℝ) ^ (-(mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ_ε))`! -/
theorem theorem_telescoping_lp_m_circuit_valley_wall
    (K m : ℕ) (ε : ℤ) (hK : 1 ≤ K) (hε : ε = 1 ∨ ε = -1)
    (x w : Fin K → ℕ)
    (hx3 : ∀ j : Fin K, 3 ≤ x j)
    (_hx_odd : ∀ j : Fin K, x j % 2 = 1)
    (hw1 : ∀ j : Fin K, 1 ≤ w j)
    (hcyc : ∀ j : Fin K, (2 : ℤ) ^ (w j) * (x ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩ : ℤ) =
      3 * (x j : ℤ) + ε)
    (hm_lo : 1 ≤ (Finset.univ.filter (fun j : Fin K => 2 ≤ w j)).card)
    (hm_hi : (Finset.univ.filter (fun j : Fin K => 2 ≤ w j)).card ≤ m) :
    let m' := (Finset.univ.filter (fun j : Fin K => 2 ≤ w j)).card
    let x_min := (Finset.univ.image x).min' ⟨x ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    let S := ∑ j : Fin K, w j
    let γ : ℝ := if ε = 1 then Real.log (7 / 4 : ℝ) / Real.log 2 else 1
    0 ≤ mCircuitBonus m' ∧
    mCircuitAlpha m ≤ mCircuitAlpha m' ∧
    (2 : ℝ) ^ (mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ) ≤ ((x_min : ℤ) + ε : ℝ) ∧
    (ε = 1 →
      0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ∧
      (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 < (m' : ℝ) / (x_min : ℝ) ∧
      (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 <
        (4 * (m' : ℝ) / 3) * (2 : ℝ) ^ (-(mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ))) ∧
    (ε = -1 →
      0 < (K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 ∧
      (K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 < (9 * (m' : ℝ) / 8) / ((x_min : ℝ) - 1) ∧
      (K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 <
        (9 * (m' : ℝ) / 8) * (2 : ℝ) ^ (-(mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ))) := by
  have hK0 : 0 < K := by omega
  obtain ⟨hth_lo, _, _, _, _, _, _, _⟩ := theta_p_q_brackets_w274
  have hθ_gt1 : 1 < θ_c := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set m' := (Finset.univ.filter (fun j : Fin K => 2 ≤ w j)).card
  set x_min := (Finset.univ.image x).min' ⟨x ⟨0, hK0⟩, Finset.mem_image.mpr ⟨⟨0, hK0⟩, Finset.mem_univ _, rfl⟩⟩
  set S := ∑ j : Fin K, w j
  set γ : ℝ := if ε = 1 then Real.log (7 / 4 : ℝ) / Real.log 2 else 1
  -- Basic monotonicity properties of `mCircuitBonus` and `mCircuitAlpha`:
  have hbon_nn : 0 ≤ mCircuitBonus m' := by
    have hw := geom_weighted_idx_sum_w274 θ_c hθ_gt1 m' hm_lo
    have hsum_nn : 0 ≤ ∑ r : Fin m', (r.val : ℝ) * θ_c ^ (m' - 1 - r.val) :=
      Finset.sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    have hfac_pos : 0 < (θ_c ^ m' - 1) / (θ_c - 1) :=
      div_pos (by linarith [one_lt_pow₀ hθ_gt1 (by omega : m' ≠ 0)]) (by linarith)
    unfold mCircuitBonus
    nlinarith
  have halpha_anti : mCircuitAlpha m ≤ mCircuitAlpha m' := by
    unfold mCircuitAlpha
    have hm_pos : 0 < θ_c ^ m' - 1 := by linarith [one_lt_pow₀ hθ_gt1 (by omega : m' ≠ 0)]
    have hpow_le : θ_c ^ m' ≤ θ_c ^ m := pow_le_pow_right₀ (by linarith) hm_hi
    exact div_le_div_of_nonneg_left (by linarith) hm_pos (by linarith)
  -- Pick `v₀ : Fin K` attaining `x_min`, and rotate so `0` is a valley attaining `x_min`!
  have hmin_mem := Finset.min'_mem (Finset.univ.image x)
    ⟨x ⟨0, hK0⟩, Finset.mem_image.mpr ⟨⟨0, hK0⟩, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨v₀, _, hv₀_eq⟩ := Finset.mem_image.mp hmin_mem
  have hv₀_min : ∀ j : Fin K, x v₀ ≤ x j := fun j => by
    rw [hv₀_eq]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  -- Define rotated cycle `xr j := x ((v₀ + j) % K)`, `wr j := w ((v₀ + j) % K)`.
  let idx (j : ℕ) : Fin K := ⟨(v₀.val + j) % K, Nat.mod_lt _ hK0⟩
  let xr : Fin K → ℕ := fun j => x (idx j.val)
  let wr : Fin K → ℕ := fun j => w (idx j.val)
  have hxr0 : xr ⟨0, hK0⟩ = x_min := by
    dsimp only [xr, idx]
    have h0 : (⟨(v₀.val + 0) % K, Nat.mod_lt _ hK0⟩ : Fin K) = v₀ :=
      Fin.ext (by simp [Nat.mod_eq_of_lt v₀.isLt])
    rw [h0]; exact hv₀_eq
  have hxr_min : ∀ j : Fin K, x_min ≤ xr j := fun j => by
    dsimp only [x_min]; rw [← hv₀_eq]; exact hv₀_min _
  have hxr3 : ∀ j : Fin K, 3 ≤ xr j := fun j => hx3 _
  have hwr1 : ∀ j : Fin K, 1 ≤ wr j := fun j => hw1 _
  have hcyc_r : ∀ j : Fin K, (2 : ℤ) ^ (wr j) * (xr ⟨(j.val + 1) % K, Nat.mod_lt _ hK0⟩ : ℤ) =
      3 * (xr j : ℤ) + ε := fun j => by
    have hnext : idx ((j.val + 1) % K) = ⟨((idx j.val).val + 1) % K, Nat.mod_lt _ hK0⟩ :=
      Fin.ext (by dsimp only [idx]; rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc])
    dsimp only [xr, wr]; rw [hnext]; exact hcyc (idx j.val)
  have hrot_bij : Function.Bijective (fun j : Fin K => idx j.val) := by
    have hinj : Function.Injective (fun j : Fin K => idx j.val) := by
      intro j₁ j₂ heq
      have h1 : (v₀.val + j₁.val) % K = (v₀.val + j₂.val) % K := congrArg Fin.val heq
      have h2 : j₁.val % K = j₂.val % K := by
        have := congrArg (fun a => (a + (K - v₀.val)) % K) h1
        rw [Nat.mod_add_mod, Nat.mod_add_mod] at this
        have ha1 : v₀.val + j₁.val + (K - v₀.val) = j₁.val + K := by have := v₀.isLt; omega
        have ha2 : v₀.val + j₂.val + (K - v₀.val) = j₂.val + K := by have := v₀.isLt; omega
        rw [ha1, ha2, Nat.add_mod_right, Nat.add_mod_right] at this; exact this
      rw [Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at h2; exact Fin.ext h2
    exact (Finite.injective_iff_bijective).mp hinj
  have hS_rot : ∑ j : Fin K, wr j = S :=
    Fintype.sum_bijective (fun j : Fin K => idx j.val) hrot_bij wr w (fun _ => rfl)
  -- Show `2 ≤ wr (K - 1)` (because if `wr (K - 1) = 1`, then `x_min = xr 0 > xr (K - 1)`, contradiction!).
  have hwr_last : 2 ≤ wr ⟨K - 1, by omega⟩ := by
    by_contra hlt
    have hw_eq1 : wr ⟨K - 1, by omega⟩ = 1 := by have := hwr1 ⟨K - 1, by omega⟩; omega
    have hstep := hcyc_r ⟨K - 1, by omega⟩
    have hmod0 : (K - 1 + 1) % K = 0 := by rw [Nat.sub_add_cancel hK, Nat.mod_self]
    rw [hw_eq1, pow_one] at hstep
    have hidx0 : (⟨(K - 1 + 1) % K, Nat.mod_lt _ hK0⟩ : Fin K) = ⟨0, hK0⟩ := Fin.ext hmod0
    rw [hidx0, hxr0] at hstep
    have h3 : 3 ≤ xr ⟨K - 1, by omega⟩ := hxr3 _
    have hm : x_min ≤ xr ⟨K - 1, by omega⟩ := hxr_min _
    rcases hε with rfl | rfl <;> omega
  -- Enumerate the `m'` drop indices `D_rot = {j : Fin K | 2 ≤ wr j}` in strictly increasing order `p_0 < ... < p_{m'-1} = K - 1`!
  set D_rot : Finset (Fin K) := Finset.univ.filter (fun j : Fin K => 2 ≤ wr j)
  have hD_card : D_rot.card = m' := by
    refine Finset.card_bij (fun j _ => idx j.val) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ heq; exact hrot_bij.1 heq
    · intro j hj
      obtain ⟨j', rfl⟩ := hrot_bij.2 j
      exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
  let emb : Fin m' ↪o Fin K := D_rot.orderEmbOfFin hD_card
  have hemb_mem : ∀ r : Fin m', emb r ∈ D_rot := fun r => Finset.orderEmbOfFin_mem D_rot hD_card r
  have hemb_w : ∀ r : Fin m', 2 ≤ wr (emb r) := fun r => (Finset.mem_filter.mp (hemb_mem r)).2
  have hemb_last : (emb ⟨m' - 1, by omega⟩).val = K - 1 := by
    have hmem : (⟨K - 1, by omega⟩ : Fin K) ∈ D_rot := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwr_last⟩
    have hrange : (⟨K - 1, by omega⟩ : Fin K) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    obtain ⟨r₀, hr₀⟩ := hrange
    have hle : r₀ ≤ ⟨m' - 1, by omega⟩ := by change r₀.val ≤ m' - 1; omega
    have hval_le : (emb r₀).val ≤ (emb ⟨m' - 1, by omega⟩).val := emb.monotone hle
    have hval_lt : (emb ⟨m' - 1, by omega⟩).val < K := (emb ⟨m' - 1, by omega⟩).isLt
    have hr₀_val : (emb r₀).val = K - 1 := congrArg Fin.val hr₀
    omega
  -- Define valley positions `v_r`, block lengths `k_r`, and next-valley index `vNext r`.
  let vPos : Fin m' → ℕ := fun r => if h : r.val = 0 then 0 else (emb ⟨r.val - 1, by omega⟩).val + 1
  let kLen : Fin m' → ℕ := fun r => (emb r).val + 1 - vPos r
  have hv_lt_emb : ∀ r : Fin m', vPos r ≤ (emb r).val := fun r => by
    dsimp only [vPos]; split_ifs with h
    · exact Nat.zero_le _
    · have hlt : (⟨r.val - 1, by omega⟩ : Fin m') < r := by change r.val - 1 < r.val; omega
      have h1 : (emb ⟨r.val - 1, by omega⟩).val < (emb r).val := emb.strictMono hlt
      omega
  have hk_pos : ∀ r : Fin m', 1 ≤ kLen r := fun r => by have := hv_lt_emb r; dsimp only [kLen]; omega
  have hv_lt_K : ∀ r : Fin m', vPos r < K := fun r => lt_of_le_of_lt (hv_lt_emb r) (emb r).isLt
  have hk_sum : ∑ r : Fin m', kLen r = K := by
    have htel : ∀ n : ℕ, (hn : n ≤ m') →
        ∑ r ∈ Finset.univ.filter (fun r : Fin m' => r.val < n), kLen r =
          if h : n = 0 then 0 else (emb ⟨n - 1, by omega⟩).val + 1 := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have hsplit : Finset.univ.filter (fun r : Fin m' => r.val < n + 1) =
            insert ⟨n, by omega⟩ (Finset.univ.filter (fun r : Fin m' => r.val < n)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnot : (⟨n, by omega⟩ : Fin m') ∉ Finset.univ.filter (fun r : Fin m' => r.val < n) := by
          simp
        rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
        by_cases hn0 : n = 0
        · subst hn0; dsimp only [kLen, vPos]; simp
        · simp only [hn0, ↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
          have h1 := hv_lt_emb ⟨n, by omega⟩
          dsimp only [kLen, vPos] at h1 ⊢
          simp only [hn0, ↓reduceDIte] at h1 ⊢; omega
    have hfull := htel m' le_rfl
    have hfilt : Finset.univ.filter (fun r : Fin m' => r.val < m') = Finset.univ := by
      ext r; simp
    rw [hfilt] at hfull; simp only [show m' ≠ 0 by omega, ↓reduceDIte, hemb_last] at hfull
    omega
  -- Every index `j` strictly inside block `r` (`vPos r ≤ j < (emb r).val`) has `wr j = 1`!
  have hmid_one : ∀ r : Fin m', ∀ j : Fin K, vPos r ≤ j.val → j.val < (emb r).val → wr j = 1 := by
    intro r j hj1 hj2
    by_contra hne
    have hge2 : 2 ≤ wr j := by have := hwr1 j; omega
    have hjD : j ∈ D_rot := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge2⟩
    have hj_rng : j ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hjD
    obtain ⟨s, hs⟩ := hj_rng
    have hs_lt : s < r := emb.strictMono.lt_iff_lt.mp (by rw [hs]; exact hj2)
    have hs_val_lt : s.val < r.val := hs_lt
    have hr_ne0 : r.val ≠ 0 := by omega
    have hs_le : s ≤ ⟨r.val - 1, by omega⟩ := by change s.val ≤ r.val - 1; omega
    have hval_le : j.val ≤ (emb ⟨r.val - 1, by omega⟩).val := by rw [← hs]; exact emb.monotone hs_le
    dsimp only [vPos] at hj1; simp only [hr_ne0, ↓reduceDIte] at hj1; omega
  let blkIdx (r : Fin m') (t : ℕ) (ht : t < kLen r) : Fin K :=
    ⟨vPos r + t, by have := hv_lt_emb r; have := (emb r).isLt; dsimp only [kLen] at ht; omega⟩
  -- Exact ascent identity along block `r`: `2^t * (xr (blkIdx r t) + ε) = 3^t * (xr (vPos r) + ε)`!
  have hascent : ∀ r : Fin m', ∀ t : ℕ, (ht : t < kLen r) →
      (2 : ℤ) ^ t * ((xr (blkIdx r t ht) : ℤ) + ε) =
      (3 : ℤ) ^ t * ((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε) := by
    intro r t; induction t with
    | zero => intro ht; simp [blkIdx]
    | succ t ih =>
      intro ht
      have ht_prev : t < kLen r := by omega
      have ht_lt : vPos r + t < (emb r).val := by have := hv_lt_emb r; dsimp only [kLen] at ht; omega
      have hw_eq1 : wr (blkIdx r t ht_prev) = 1 :=
        hmid_one r (blkIdx r t ht_prev) (by dsimp only [blkIdx]; omega) ht_lt
      have hstep := hcyc_r (blkIdx r t ht_prev)
      rw [hw_eq1, pow_one] at hstep
      have hmod : (vPos r + t + 1) % K = vPos r + (t + 1) :=
        Nat.mod_eq_of_lt (by have := (emb r).isLt; have := hv_lt_emb r; dsimp only [kLen] at ht; omega)
      have hidx : (⟨((blkIdx r t ht_prev).val + 1) % K, Nat.mod_lt _ hK0⟩ : Fin K) = blkIdx r (t + 1) ht :=
        Fin.ext (by dsimp only [blkIdx]; exact hmod)
      rw [hidx] at hstep
      have hprev := ih ht_prev
      calc (2 : ℤ) ^ (t + 1) * ((xr (blkIdx r (t + 1) ht) : ℤ) + ε)
          = (2 : ℤ) ^ t * (2 * (xr (blkIdx r (t + 1) ht) : ℤ) + 2 * ε) := by rw [pow_succ]; ring
        _ = (2 : ℤ) ^ t * (3 * (xr (blkIdx r t ht_prev) : ℤ) + 3 * ε) := by rw [hstep]; ring
        _ = 3 * ((2 : ℤ) ^ t * ((xr (blkIdx r t ht_prev) : ℤ) + ε)) := by ring
        _ = 3 * ((3 : ℤ) ^ t * ((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε)) := by rw [hprev]
        _ = (3 : ℤ) ^ (t + 1) * ((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε) := by rw [pow_succ]; ring
  -- Exact peak-to-next-valley transition identity for every block `r : Fin m'`:
  let vNext : Fin m' → Fin K := fun r => ⟨((emb r).val + 1) % K, Nat.mod_lt _ hK0⟩
  have htrans : ∀ r : Fin m',
      (2 : ℤ) ^ (kLen r) * ((2 : ℤ) ^ (wr (emb r) - 1) * (xr (vNext r) : ℤ) + ε) =
      (3 : ℤ) ^ (kLen r) * ((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε) := by
    intro r
    have ht_top : (emb r).val - vPos r < kLen r := by have := hv_lt_emb r; dsimp only [kLen]; omega
    have htop := hascent r ((emb r).val - vPos r) ht_top
    have hemb_eq : blkIdx r ((emb r).val - vPos r) ht_top = emb r :=
      Fin.ext (by dsimp only [blkIdx]; have := hv_lt_emb r; omega)
    rw [hemb_eq] at htop
    have hdrop := hcyc_r (emb r)
    have hk_eq : kLen r = ((emb r).val - vPos r) + 1 := by have := hv_lt_emb r; dsimp only [kLen]; omega
    have hw_eq : wr (emb r) = (wr (emb r) - 1) + 1 := by have := hemb_w r; omega
    have h2drop : (2 : ℤ) * ((2 : ℤ) ^ (wr (emb r) - 1) * (xr (vNext r) : ℤ)) = 3 * (xr (emb r) : ℤ) + ε := by
      have h1 : (2 : ℤ) ^ (wr (emb r)) = 2 * (2 : ℤ) ^ (wr (emb r) - 1) := by
        conv_lhs => rw [hw_eq, pow_succ']
      rw [h1] at hdrop; dsimp only [vNext]; linarith
    rw [hk_eq, pow_succ, pow_succ]
    calc (2 : ℤ) ^ ((emb r).val - vPos r) * 2 * ((2 : ℤ) ^ (wr (emb r) - 1) * (xr (vNext r) : ℤ) + ε)
        = (2 : ℤ) ^ ((emb r).val - vPos r) * (2 * ((2 : ℤ) ^ (wr (emb r) - 1) * (xr (vNext r) : ℤ)) + 2 * ε) := by ring
      _ = (2 : ℤ) ^ ((emb r).val - vPos r) * (3 * (xr (emb r) : ℤ) + 3 * ε) := by rw [h2drop]; ring
      _ = 3 * ((2 : ℤ) ^ ((emb r).val - vPos r) * ((xr (emb r) : ℤ) + ε)) := by ring
      _ = 3 * ((3 : ℤ) ^ ((emb r).val - vPos r) * ((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε)) := by rw [htop]
      _ = (3 : ℤ) ^ ((emb r).val - vPos r) * 3 * ((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε) := by ring
  -- Define `y r := Real.log (xr (vPos r) + ε) / Real.log 2` and prove BOTH LP inequalities!
  let yVal : Fin m' → ℝ := fun r => Real.log (((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε : ℤ) : ℝ) / Real.log 2
  have hy_pos_arg : ∀ r : Fin m', (2 : ℝ) ≤ (((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε : ℤ) : ℝ) := fun r => by
    have h3 : (3 : ℤ) ≤ (xr ⟨vPos r, hv_lt_K r⟩ : ℤ) := by exact_mod_cast hxr3 _
    have h2 : (2 : ℤ) ≤ (xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε := by rcases hε with rfl | rfl <;> omega
    exact_mod_cast h2
  have hy_ge_k : ∀ r : Fin m', (kLen r : ℝ) ≤ yVal r := fun r => by
    have hcop : Nat.Coprime (2 ^ kLen r) (3 ^ kLen r) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    have h2dvd : (2 : ℤ) ^ (kLen r) ∣ (3 : ℤ) ^ (kLen r) * ((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε) :=
      ⟨_, (htrans r).symm⟩
    have h2dvd_nat : 2 ^ kLen r ∣ ((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε).natAbs := by
      have h1 : 2 ^ kLen r ∣ 3 ^ kLen r * ((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε).natAbs := by
        have := Int.natCast_dvd.mp h2dvd
        rwa [Int.natAbs_mul, Int.natAbs_pow] at this
      exact hcop.dvd_of_dvd_mul_left h1
    have harg_pos : 0 < ((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε).natAbs := by
      have h3 : (3 : ℤ) ≤ (xr ⟨vPos r, hv_lt_K r⟩ : ℤ) := by exact_mod_cast hxr3 _
      have : (2 : ℤ) ≤ (xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε := by rcases hε with rfl | rfl <;> omega
      omega
    have hle_nat : 2 ^ kLen r ≤ ((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε).natAbs := Nat.le_of_dvd harg_pos h2dvd_nat
    have hle_R : (2 : ℝ) ^ kLen r ≤ (((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε : ℤ) : ℝ) := by
      have hnn : (0 : ℤ) ≤ (xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε := by
        have h3 : (3 : ℤ) ≤ (xr ⟨vPos r, hv_lt_K r⟩ : ℤ) := by exact_mod_cast hxr3 _
        rcases hε with rfl | rfl <;> omega
      have h1 : (((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε).natAbs : ℝ) = (((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn]
      rw [← h1]; exact_mod_cast hle_nat
    dsimp only [yVal]
    rw [le_div_iff₀ hlog2_pos]
    have hlog := Real.log_le_log (by positivity) hle_R
    rwa [Real.log_pow] at hlog
  have hy_step : ∀ r : Fin m', (hr : r.val + 1 < m') →
      yVal ⟨r.val + 1, hr⟩ + γ - (θ_c - 1) * (kLen r : ℝ) ≤ yVal r := by
    intro r hr
    have hvnext_eq : vNext r = ⟨vPos ⟨r.val + 1, hr⟩, hv_lt_K ⟨r.val + 1, hr⟩⟩ := by
      apply Fin.ext
      dsimp only [vNext, vPos]
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      have hlt : (emb r).val + 1 < K := by
        have h1 : (emb r).val < (emb ⟨r.val + 1, hr⟩).val := emb.strictMono (by change r.val < r.val + 1; omega)
        have h2 := (emb ⟨r.val + 1, hr⟩).isLt; omega
      exact Nat.mod_eq_of_lt hlt
    have htr := htrans r
    rw [hvnext_eq] at htr
    have htrR : (2 : ℝ) ^ kLen r * ((2 : ℝ) ^ (wr (emb r) - 1) * (xr ⟨vPos ⟨r.val + 1, hr⟩, hv_lt_K _⟩ : ℝ) + (ε : ℝ)) =
        (3 : ℝ) ^ kLen r * (((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε : ℤ) : ℝ) := by exact_mod_cast htr
    have hl_ge1 : (2 : ℝ) ≤ (2 : ℝ) ^ (wr (emb r) - 1) := by
      have : 1 ≤ wr (emb r) - 1 := by have := hemb_w r; omega
      exact_mod_cast (calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (wr (emb r) - 1) := Nat.pow_le_pow_right (by norm_num) this)
    have hmul_c : (if ε = 1 then (7 / 4 : ℝ) else 2) *
        (((xr ⟨vPos ⟨r.val + 1, hr⟩, hv_lt_K _⟩ : ℤ) + ε : ℤ) : ℝ) ≤
        (2 : ℝ) ^ (wr (emb r) - 1) * (xr ⟨vPos ⟨r.val + 1, hr⟩, hv_lt_K _⟩ : ℝ) + (ε : ℝ) := by
      have hx3R : (3 : ℝ) ≤ (xr ⟨vPos ⟨r.val + 1, hr⟩, hv_lt_K _⟩ : ℝ) := by exact_mod_cast hxr3 _
      rcases hε with rfl | rfl
      · simp only [↓reduceIte, Int.cast_add, Int.cast_natCast, Int.cast_one]; nlinarith
      · simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, Int.cast_add, Int.cast_natCast,
          Int.cast_neg, Int.cast_one]; nlinarith
    have hc_pos : 0 < (if ε = 1 then (7 / 4 : ℝ) else 2) := by split_ifs <;> norm_num
    have hlog_c : Real.log (if ε = 1 then (7 / 4 : ℝ) else 2) = γ * Real.log 2 := by
      dsimp only [γ]; split_ifs
      · field_simp [hlog2_pos.ne']
      · ring
    have hprod_le : (2 : ℝ) ^ kLen r * ((if ε = 1 then (7 / 4 : ℝ) else 2) *
        (((xr ⟨vPos ⟨r.val + 1, hr⟩, hv_lt_K _⟩ : ℤ) + ε : ℤ) : ℝ)) ≤
        (3 : ℝ) ^ kLen r * (((xr ⟨vPos r, hv_lt_K r⟩ : ℤ) + ε : ℤ) : ℝ) := by
      rw [← htrR]; exact mul_le_mul_of_nonneg_left hmul_c (by positivity)
    have hlog_ineq := Real.log_le_log (by
      have := hy_pos_arg ⟨r.val + 1, hr⟩; positivity) hprod_le
    rw [Real.log_mul (by positivity) (by have := hy_pos_arg ⟨r.val + 1, hr⟩; positivity),
      Real.log_mul hc_pos.ne' (by have := hy_pos_arg ⟨r.val + 1, hr⟩; linarith),
      Real.log_mul (by positivity) (by have := hy_pos_arg r; linarith),
      Real.log_pow, Real.log_pow, hlog_c] at hlog_ineq
    have hθ_eq : Real.log 3 = θ_c * Real.log 2 := by
      unfold θ_c
      field_simp [hlog2_pos.ne']
    rw [hθ_eq] at hlog_ineq
    dsimp only [yVal]
    have hdiv := (div_le_div_iff_of_pos_right hlog2_pos).mpr hlog_ineq
    field_simp [hlog2_pos.ne'] at hdiv ⊢
    linarith
  -- Iterate `hy_step` from `0` to `r`!
  have hy0_iter : ∀ r : Fin m',
      (kLen r : ℝ) + (r.val : ℝ) * γ -
        (θ_c - 1) * ∑ j ∈ Finset.univ.filter (fun j : Fin m' => j.val < r.val), (kLen j : ℝ) ≤
      yVal ⟨0, by omega⟩ := by
    have hiter : ∀ t : ℕ, (ht : t < m') →
        yVal ⟨t, ht⟩ + (t : ℝ) * γ -
          (θ_c - 1) * ∑ j ∈ Finset.univ.filter (fun j : Fin m' => j.val < t), (kLen j : ℝ) ≤
        yVal ⟨0, by omega⟩ := by
      intro t; induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have hstep := hy_step ⟨t, by omega⟩ ht
        have hprev := ih (by omega)
        have hsplit : Finset.univ.filter (fun j : Fin m' => j.val < t + 1) =
            insert ⟨t, by omega⟩ (Finset.univ.filter (fun j : Fin m' => j.val < t)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnot : (⟨t, by omega⟩ : Fin m') ∉ Finset.univ.filter (fun j : Fin m' => j.val < t) := by simp
        rw [hsplit, Finset.sum_insert hnot]
        push_cast; linarith
    intro r
    exact le_trans (by linarith [hy_ge_k r]) (hiter r.val r.isLt)
  -- Apply the 15-line telescoping LP!
  have hlp := telescoping_lp_fin_w274 θ_c γ (yVal ⟨0, by omega⟩) m' (fun r => (kLen r : ℝ)) hθ_gt1 hm_lo hy0_iter
  have hksum_R : ∑ r : Fin m', (kLen r : ℝ) = (K : ℝ) := by exact_mod_cast hk_sum
  rw [hksum_R] at hlp
  have hy0_eq : yVal ⟨0, by omega⟩ = Real.log (((x_min : ℤ) + ε : ℤ) : ℝ) / Real.log 2 := by
    dsimp only [yVal, vPos]; simp only [↓reduceDIte, hxr0]
  rw [hy0_eq] at hlp
  have hvalley_lb : (2 : ℝ) ^ (mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ) ≤ ((x_min : ℤ) + ε : ℝ) := by
    have harg_pos : (0 : ℝ) < (((x_min : ℤ) + ε : ℤ) : ℝ) := by
      have h1 := hy_pos_arg ⟨0, by omega⟩; dsimp only [vPos] at h1; simp only [↓reduceDIte, hxr0] at h1; linarith
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hexp_le : Real.log 2 * (mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ) ≤
        Real.log (((x_min : ℤ) + ε : ℤ) : ℝ) := by
      unfold mCircuitAlpha mCircuitBonus
      have := (le_div_iff₀ hlog2_pos).mp hlp
      linarith
    calc Real.exp (Real.log 2 * (mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ))
        ≤ Real.exp (Real.log (((x_min : ℤ) + ε : ℤ) : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = (((x_min : ℤ) + ε : ℤ) : ℝ) := Real.exp_log harg_pos
      _ = ((x_min : ℤ) + ε : ℝ) := by push_cast; rfl
  -- Exact log-product identity: `S * log 2 - K * log 3 = ∑ j, log (1 + ε / (3 * xr j))`!
  have hlog_prod : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 =
      ∑ j : Fin K, Real.log (1 + (ε : ℝ) / (3 * (xr j : ℝ))) := by
    have hstep_log : ∀ j : Fin K,
        (wr j : ℝ) * Real.log 2 - Real.log 3 + Real.log (xr ⟨(j.val + 1) % K, Nat.mod_lt _ hK0⟩ : ℝ) -
          Real.log (xr j : ℝ) = Real.log (1 + (ε : ℝ) / (3 * (xr j : ℝ))) := by
      intro j
      have hxj_pos : (0 : ℝ) < (xr j : ℝ) := by exact_mod_cast (by have := hxr3 j; omega : 0 < xr j)
      have hxn_pos : (0 : ℝ) < (xr ⟨(j.val + 1) % K, Nat.mod_lt _ hK0⟩ : ℝ) := by
        exact_mod_cast (by have := hxr3 ⟨(j.val + 1) % K, Nat.mod_lt _ hK0⟩; omega : 0 < _)
      have h3x_pos : (0 : ℝ) < 3 * (xr j : ℝ) + (ε : ℝ) := by
        have : (3 : ℝ) ≤ (xr j : ℝ) := by exact_mod_cast hxr3 j
        rcases hε with rfl | rfl <;> norm_num <;> linarith
      have hcR : (2 : ℝ) ^ wr j * (xr ⟨(j.val + 1) % K, Nat.mod_lt _ hK0⟩ : ℝ) = 3 * (xr j : ℝ) + (ε : ℝ) := by
        exact_mod_cast hcyc_r j
      have hdiv : 1 + (ε : ℝ) / (3 * (xr j : ℝ)) =
          ((2 : ℝ) ^ wr j * (xr ⟨(j.val + 1) % K, Nat.mod_lt _ hK0⟩ : ℝ)) / (3 * (xr j : ℝ)) := by
        rw [hcR]; field_simp [hxj_pos.ne']
      rw [hdiv, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hxn_pos.ne',
        Real.log_mul (by norm_num) hxj_pos.ne', Real.log_pow]
      ring
    have hshift_sum : ∑ j : Fin K, Real.log (xr ⟨(j.val + 1) % K, Nat.mod_lt _ hK0⟩ : ℝ) =
        ∑ j : Fin K, Real.log (xr j : ℝ) := by
      refine Fintype.sum_bijective (fun j : Fin K => (⟨(j.val + 1) % K, Nat.mod_lt _ hK0⟩ : Fin K)) ?_ _ _ (fun _ => rfl)
      refine (Finite.injective_iff_bijective).mp fun j₁ j₂ heq => ?_
      have h1 : (j₁.val + 1) % K = (j₂.val + 1) % K := congrArg Fin.val heq
      have h2 : j₁.val % K = j₂.val % K := by
        have := congrArg (fun a => (a + (K - 1)) % K) h1
        rw [Nat.mod_add_mod, Nat.mod_add_mod] at this
        have ha1 : j₁.val + 1 + (K - 1) = j₁.val + K := by omega
        have ha2 : j₂.val + 1 + (K - 1) = j₂.val + K := by omega
        rw [ha1, ha2, Nat.add_mod_right, Nat.add_mod_right] at this; exact this
      rw [Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at h2; exact Fin.ext h2
    have hsum_all := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hstep_log j
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul] at hsum_all
    rw [hshift_sum, show (∑ j : Fin K, (wr j : ℝ)) = (S : ℝ) by exact_mod_cast hS_rot] at hsum_all
    linarith
  -- Partition `Fin K` into the `m'` blocks `r : Fin m'`, `t : Fin (kLen r)`!
  have hpart_sum : ∀ f : Fin K → ℝ,
      ∑ j : Fin K, f j = ∑ r : Fin m', ∑ t : Fin (kLen r), f (blkIdx r t.val t.isLt) := by
    intro f
    have hbij : ∀ j : Fin K, ∃! p : Σ r : Fin m', Fin (kLen r), blkIdx p.1 p.2.val p.2.isLt = j := by
      intro j
      have hne : (Finset.univ.filter (fun r : Fin m' => j.val ≤ (emb r).val)).Nonempty :=
        ⟨⟨m' - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hemb_last]; have := j.isLt; omega⟩⟩
      set r₀ := (Finset.univ.filter (fun r : Fin m' => j.val ≤ (emb r).val)).min' hne
      have hr₀_ge : j.val ≤ (emb r₀).val := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hr₀_lo : vPos r₀ ≤ j.val := by
        dsimp only [vPos]; split_ifs with h0
        · exact Nat.zero_le _
        · by_contra hlt; push Not at hlt
          have hmem : (⟨r₀.val - 1, by omega⟩ : Fin m') ∈ Finset.univ.filter (fun r : Fin m' => j.val ≤ (emb r).val) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hle := Finset.min'_le _ _ hmem
          change r₀.val ≤ r₀.val - 1 at hle; omega
      refine ⟨⟨r₀, ⟨j.val - vPos r₀, by dsimp only [kLen]; omega⟩⟩, Fin.ext (by dsimp only [blkIdx]; omega), ?_⟩
      rintro ⟨r, t⟩ hEq
      have hval : vPos r + t.val = j.val := congrArg Fin.val hEq
      have hr_eq : r = r₀ := by
        have h1 : j.val ≤ (emb r).val := by have := t.isLt; dsimp only [kLen] at this; omega
        have h2 : r₀ ≤ r := Finset.min'_le (Finset.univ.filter (fun s : Fin m' => j.val ≤ (emb s).val)) r
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        by_contra hne_r
        have hlt_r : r₀ < r := lt_of_le_of_ne h2 (Ne.symm hne_r)
        have hlt_val : r₀.val < r.val := hlt_r
        have hne0 : r.val ≠ 0 := by omega
        have hle_prev : r₀ ≤ ⟨r.val - 1, by omega⟩ := by change r₀.val ≤ r.val - 1; omega
        have h3 : (emb r₀).val ≤ (emb ⟨r.val - 1, by omega⟩).val := emb.monotone hle_prev
        dsimp only [vPos] at hval; simp only [hne0, ↓reduceDIte] at hval; omega
      subst hr_eq
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
    have hsig := Finset.sum_sigma' (Finset.univ : Finset (Fin m'))
      (fun r => (Finset.univ : Finset (Fin (kLen r)))) (fun r t => f (blkIdx r t.val t.isLt))
    refine Eq.trans ?_ hsig.symm
    symm
    refine Finset.sum_bij (fun p _ => blkIdx p.1 p.2.val p.2.isLt)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro p₁ _ p₂ _ heq
      exact (hbij (blkIdx p₂.1 p₂.2.val p₂.2.isLt)).unique heq rfl
    · intro j _
      obtain ⟨p, hp, _⟩ := hbij j
      exact ⟨p, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hp⟩
  -- Geometric series bound `∑_{t < k} (2/3)^t < 3`!
  have hgeom3 : ∀ n : ℕ, ∑ t : Fin n, (2 / 3 : ℝ) ^ t.val < 3 := by
    intro n
    have hsum : ∑ t : Fin n, (2 / 3 : ℝ) ^ t.val = 3 * (1 - (2 / 3 : ℝ) ^ n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih, pow_succ]; ring
    rw [hsum]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2 / 3) n]
  have hxmin3 : (3 : ℝ) ≤ (x_min : ℝ) := by rw [← hxr0]; exact_mod_cast hxr3 ⟨0, hK0⟩
  refine ⟨hbon_nn, halpha_anti, hvalley_lb, ?_, ?_⟩
  · -- `ε = 1` wall!
    intro hε1; subst hε1
    have hpos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
      rw [hlog_prod]
      refine Finset.sum_pos (fun j _ => Real.log_pos ?_) ⟨⟨0, hK0⟩, Finset.mem_univ _⟩
      have hxj : (0 : ℝ) < (xr j : ℝ) := by exact_mod_cast (by have := hxr3 j; omega : 0 < xr j)
      have : (0 : ℝ) < 1 / (3 * (xr j : ℝ)) := by positivity
      linarith
    have hlt_m : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 < (m' : ℝ) / (x_min : ℝ) := by
      rw [hlog_prod, hpart_sum]
      have hblk : ∀ r : Fin m',
          ∑ t : Fin (kLen r), Real.log (1 + (1 : ℝ) / (3 * (xr (blkIdx r t.val t.isLt) : ℝ))) <
          1 / (x_min : ℝ) := by
        intro r
        have hv_min : (x_min : ℝ) ≤ (xr ⟨vPos r, hv_lt_K r⟩ : ℝ) := by exact_mod_cast hxr_min _
        have hterm : ∀ t : Fin (kLen r),
            Real.log (1 + (1 : ℝ) / (3 * (xr (blkIdx r t.val t.isLt) : ℝ))) ≤
            (1 / (3 * (x_min : ℝ))) * (2 / 3 : ℝ) ^ t.val := by
          intro t
          have ha : (2 : ℝ) ^ t.val * ((xr (blkIdx r t.val t.isLt) : ℝ) + 1) =
              (3 : ℝ) ^ t.val * ((xr ⟨vPos r, hv_lt_K r⟩ : ℝ) + 1) := by exact_mod_cast hascent r t.val t.isLt
          have hxr_ge : (3 / 2 : ℝ) ^ t.val * (x_min : ℝ) ≤ (xr (blkIdx r t.val t.isLt) : ℝ) := by
            have h23 : (2 : ℝ) ^ t.val ≤ (3 : ℝ) ^ t.val := pow_le_pow_left₀ (by norm_num) (by norm_num) _
            have hstep1 : (3 : ℝ) ^ t.val * (xr ⟨vPos r, hv_lt_K r⟩ : ℝ) ≤
                (2 : ℝ) ^ t.val * (xr (blkIdx r t.val t.isLt) : ℝ) := by linarith
            rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            calc (3 : ℝ) ^ t.val * (x_min : ℝ) ≤ (3 : ℝ) ^ t.val * (xr ⟨vPos r, hv_lt_K r⟩ : ℝ) :=
                  mul_le_mul_of_nonneg_left hv_min (by positivity)
              _ ≤ (2 : ℝ) ^ t.val * (xr (blkIdx r t.val t.isLt) : ℝ) := hstep1
              _ = (xr (blkIdx r t.val t.isLt) : ℝ) * (2 : ℝ) ^ t.val := by ring
          have hlog_le : Real.log (1 + 1 / (3 * (xr (blkIdx r t.val t.isLt) : ℝ))) ≤
              1 / (3 * (xr (blkIdx r t.val t.isLt) : ℝ)) := by
            have hpos_x : (0 : ℝ) < (xr (blkIdx r t.val t.isLt) : ℝ) := by
              exact_mod_cast (by have := hxr3 (blkIdx r t.val t.isLt); omega : 0 < xr (blkIdx r t.val t.isLt))
            have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (xr (blkIdx r t.val t.isLt) : ℝ)))
            linarith
          have hinv_le : 1 / (3 * (xr (blkIdx r t.val t.isLt) : ℝ)) ≤ (1 / (3 * (x_min : ℝ))) * (2 / 3 : ℝ) ^ t.val := by
            have hrew : (1 / (3 * (x_min : ℝ))) * (2 / 3 : ℝ) ^ t.val =
                1 / (3 * ((3 / 2 : ℝ) ^ t.val * (x_min : ℝ))) := by
              rw [div_pow, div_pow]; field_simp [(by linarith : (x_min : ℝ) ≠ 0)]
            rw [hrew]
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          exact le_trans hlog_le hinv_le
        calc _ ≤ ∑ t : Fin (kLen r), (1 / (3 * (x_min : ℝ))) * (2 / 3 : ℝ) ^ t.val :=
              Finset.sum_le_sum fun t _ => hterm t
          _ = (1 / (3 * (x_min : ℝ))) * ∑ t : Fin (kLen r), (2 / 3 : ℝ) ^ t.val := (Finset.mul_sum ..).symm
          _ < (1 / (3 * (x_min : ℝ))) * 3 := mul_lt_mul_of_pos_left (hgeom3 (kLen r)) (by positivity)
          _ = 1 / (x_min : ℝ) := by field_simp [(by linarith : (x_min : ℝ) ≠ 0)]
      have hne_m' : (Finset.univ : Finset (Fin m')).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      calc _ < ∑ _r : Fin m', (1 / (x_min : ℝ)) := Finset.sum_lt_sum_of_nonempty hne_m' fun r _ => hblk r
        _ = (m' : ℝ) / (x_min : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hlt_exp : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 <
        (4 * (m' : ℝ) / 3) * (2 : ℝ) ^ (-(mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ)) := by
      have hval1 : (2 : ℝ) ^ (mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ) ≤ (x_min : ℝ) + 1 := by
        have h1 := hvalley_lb
        rw [Int.cast_natCast, Int.cast_one] at h1
        exact h1
      have hpow_pos : 0 < (2 : ℝ) ^ (mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ) := by positivity
      have h4m_nn : (0 : ℝ) ≤ 4 * (m' : ℝ) / 3 :=
        div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)
      have h1 : (m' : ℝ) / (x_min : ℝ) ≤ (4 * (m' : ℝ) / 3) / ((x_min : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [Nat.cast_nonneg (α := ℝ) m']
      have h2 : (4 * (m' : ℝ) / 3) / ((x_min : ℝ) + 1) ≤
          (4 * (m' : ℝ) / 3) / (2 : ℝ) ^ (mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ) :=
        div_le_div_of_nonneg_left h4m_nn hpow_pos hval1
      rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
      exact lt_of_lt_of_le hlt_m (le_trans h1 h2)
    exact ⟨hpos, hlt_m, hlt_exp⟩
  · -- `ε = -1` wall!
    intro hεm; subst hεm
    have hneg_prod : (K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 =
        ∑ j : Fin K, (-Real.log (1 - (1 : ℝ) / (3 * (xr j : ℝ)))) := by
      have h1 : ∑ j : Fin K, Real.log (1 + ((-1 : ℤ) : ℝ) / (3 * (xr j : ℝ))) =
          ∑ j : Fin K, Real.log (1 - (1 : ℝ) / (3 * (xr j : ℝ))) := by
        refine Finset.sum_congr rfl fun j _ => by congr 1; push_cast; ring
      rw [Finset.sum_neg_distrib, ← h1, ← hlog_prod]; ring
    have hpos : 0 < (K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
      rw [hneg_prod]
      refine Finset.sum_pos (fun j _ => ?_) ⟨⟨0, hK0⟩, Finset.mem_univ _⟩
      have hxj : (3 : ℝ) ≤ (xr j : ℝ) := by exact_mod_cast hxr3 j
      have h1 : 0 < 1 - (1 : ℝ) / (3 * (xr j : ℝ)) := by
        have : (1 : ℝ) / (3 * (xr j : ℝ)) ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have h2 : 1 - (1 : ℝ) / (3 * (xr j : ℝ)) < 1 := by
        have : 0 < (1 : ℝ) / (3 * (xr j : ℝ)) := by positivity
        linarith
      linarith [Real.log_neg h1 h2]
    have hlt_m : (K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 < (9 * (m' : ℝ) / 8) / ((x_min : ℝ) - 1) := by
      rw [hneg_prod, hpart_sum]
      have hblk : ∀ r : Fin m',
          ∑ t : Fin (kLen r), (-Real.log (1 - (1 : ℝ) / (3 * (xr (blkIdx r t.val t.isLt) : ℝ)))) <
          (9 / 8 : ℝ) / ((x_min : ℝ) - 1) := by
        intro r
        have hv_min : (x_min : ℝ) ≤ (xr ⟨vPos r, hv_lt_K r⟩ : ℝ) := by exact_mod_cast hxr_min _
        have hterm : ∀ t : Fin (kLen r),
            -Real.log (1 - (1 : ℝ) / (3 * (xr (blkIdx r t.val t.isLt) : ℝ))) ≤
            ((9 / 8 : ℝ) / (3 * ((x_min : ℝ) - 1))) * (2 / 3 : ℝ) ^ t.val := by
          intro t
          have ha : (2 : ℝ) ^ t.val * ((xr (blkIdx r t.val t.isLt) : ℝ) - 1) =
              (3 : ℝ) ^ t.val * ((xr ⟨vPos r, hv_lt_K r⟩ : ℝ) - 1) := by
            have := hascent r t.val t.isLt
            have hR : (2 : ℝ) ^ t.val * ((xr (blkIdx r t.val t.isLt) : ℝ) + (-1 : ℝ)) =
                (3 : ℝ) ^ t.val * ((xr ⟨vPos r, hv_lt_K r⟩ : ℝ) + (-1 : ℝ)) := by exact_mod_cast this
            linarith
          have hxr_ge : (3 / 2 : ℝ) ^ t.val * ((x_min : ℝ) - 1) ≤ (xr (blkIdx r t.val t.isLt) : ℝ) := by
            have h1 : (3 : ℝ) ^ t.val * ((x_min : ℝ) - 1) ≤ (2 : ℝ) ^ t.val * (xr (blkIdx r t.val t.isLt) : ℝ) := by
              have h2 : (3 : ℝ) ^ t.val * ((x_min : ℝ) - 1) ≤ (3 : ℝ) ^ t.val * ((xr ⟨vPos r, hv_lt_K r⟩ : ℝ) - 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              have h3 : (2 : ℝ) ^ t.val * ((xr (blkIdx r t.val t.isLt) : ℝ) - 1) ≤
                  (2 : ℝ) ^ t.val * (xr (blkIdx r t.val t.isLt) : ℝ) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              linarith
            rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            linarith
          have hx_ge3 : (3 : ℝ) ≤ (xr (blkIdx r t.val t.isLt) : ℝ) := by exact_mod_cast hxr3 _
          have hu_pos : (0 : ℝ) < 1 / (3 * (xr (blkIdx r t.val t.isLt) : ℝ)) := by positivity
          have hu_le9 : 1 / (3 * (xr (blkIdx r t.val t.isLt) : ℝ)) ≤ 1 / 9 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          have hlog_le := le_of_lt (neg_log_one_sub_lt_w274 hu_pos hu_le9)
          have hinv_le : (9 / 8 : ℝ) * (1 / (3 * (xr (blkIdx r t.val t.isLt) : ℝ))) ≤
              ((9 / 8 : ℝ) / (3 * ((x_min : ℝ) - 1))) * (2 / 3 : ℝ) ^ t.val := by
            have hrew : ((9 / 8 : ℝ) / (3 * ((x_min : ℝ) - 1))) * (2 / 3 : ℝ) ^ t.val =
                (9 / 8 : ℝ) * (1 / (3 * ((3 / 2 : ℝ) ^ t.val * ((x_min : ℝ) - 1)))) := by
              rw [div_pow, div_pow]; field_simp [(by linarith : (x_min : ℝ) - 1 ≠ 0)]
            rw [hrew]
            have hpos_d : (0 : ℝ) < 3 * ((3 / 2 : ℝ) ^ t.val * ((x_min : ℝ) - 1)) :=
              mul_pos (by norm_num) (mul_pos (by positivity) (by linarith))
            exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hpos_d (by linarith)) (by norm_num)
          exact le_trans hlog_le hinv_le
        have hpos_coeff : (0 : ℝ) < (9 / 8 : ℝ) / (3 * ((x_min : ℝ) - 1)) :=
          div_pos (by norm_num) (by linarith)
        calc _ ≤ ∑ t : Fin (kLen r), ((9 / 8 : ℝ) / (3 * ((x_min : ℝ) - 1))) * (2 / 3 : ℝ) ^ t.val :=
              Finset.sum_le_sum fun t _ => hterm t
          _ = ((9 / 8 : ℝ) / (3 * ((x_min : ℝ) - 1))) * ∑ t : Fin (kLen r), (2 / 3 : ℝ) ^ t.val :=
              (Finset.mul_sum ..).symm
          _ < ((9 / 8 : ℝ) / (3 * ((x_min : ℝ) - 1))) * 3 := mul_lt_mul_of_pos_left (hgeom3 (kLen r)) hpos_coeff
          _ = (9 / 8 : ℝ) / ((x_min : ℝ) - 1) := by field_simp [(by linarith : (x_min : ℝ) - 1 ≠ 0)]
      have hne_m' : (Finset.univ : Finset (Fin m')).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      calc _ < ∑ _r : Fin m', ((9 / 8 : ℝ) / ((x_min : ℝ) - 1)) :=
            Finset.sum_lt_sum_of_nonempty hne_m' fun r _ => hblk r
        _ = (9 * (m' : ℝ) / 8) / ((x_min : ℝ) - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hlt_exp : (K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 <
        (9 * (m' : ℝ) / 8) * (2 : ℝ) ^ (-(mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ)) := by
      have hval1 : (2 : ℝ) ^ (mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ) ≤ (x_min : ℝ) - 1 := by
        have h1 := hvalley_lb
        rw [Int.cast_natCast, Int.cast_neg, Int.cast_one] at h1
        linarith
      have hpow_pos : 0 < (2 : ℝ) ^ (mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ) := by positivity
      have h9m_nn : (0 : ℝ) ≤ 9 * (m' : ℝ) / 8 :=
        div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)
      have h2 : (9 * (m' : ℝ) / 8) / ((x_min : ℝ) - 1) ≤
          (9 * (m' : ℝ) / 8) / (2 : ℝ) ^ (mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * γ) :=
        div_le_div_of_nonneg_left h9m_nn hpow_pos hval1
      rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
      exact lt_of_lt_of_le hlt_m h2
    exact ⟨hpos, hlt_m, hlt_exp⟩

/-! ### Theorem 7: Zero-`2^{71}` Complete `m ≤ 5` Circuit Exclusion for `3x + 1` (Wave 273C Theorem 2(3)) -/

/-- Sound 50-bit fixed-point binary-scaling lower/upper bound on `3^k`:
zero big-int blowup, zero `native_decide`, pure kernel `decide` in `< 5 ms`! -/
private def fpBitsW274 : ℕ := 50
private def fpScaleW274 : ℕ := 2 ^ fpBitsW274

private def fpNormLoW274 (q e : ℕ) : ℕ × ℕ :=
  if 2 * fpScaleW274 ≤ q then (q / 2, e + 1) else (q, e)

private def fpNormHiW274 (q e : ℕ) : ℕ × ℕ :=
  if 2 * fpScaleW274 ≤ q then ((q + 1) / 2, e + 1) else (q, e)

private def fpMulLoW274 (a ea b eb : ℕ) : ℕ × ℕ :=
  fpNormLoW274 ((a * b) / fpScaleW274) (ea + eb)

private def fpMulHiW274 (a ea b eb : ℕ) : ℕ × ℕ :=
  fpNormHiW274 ((a * b + fpScaleW274 - 1) / fpScaleW274) (ea + eb)

private def fpPow3LoAuxW274 : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, res, _ => res
  | fuel + 1, n, res, base =>
    if n = 0 then res
    else
      let res' := if n % 2 = 1 then fpMulLoW274 res.1 res.2 base.1 base.2 else res
      let base' := fpMulLoW274 base.1 base.2 base.1 base.2
      fpPow3LoAuxW274 fuel (n / 2) res' base'

private def fpPow3HiAuxW274 : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, res, _ => res
  | fuel + 1, n, res, base =>
    if n = 0 then res
    else
      let res' := if n % 2 = 1 then fpMulHiW274 res.1 res.2 base.1 base.2 else res
      let base' := fpMulHiW274 base.1 base.2 base.1 base.2
      fpPow3HiAuxW274 fuel (n / 2) res' base'

private lemma fpNormLo_sound_w274 (q e : ℕ) (v : ℝ)
    (hv : (q : ℝ) * (2 : ℝ) ^ e ≤ v * (fpScaleW274 : ℝ)) :
    ((fpNormLoW274 q e).1 : ℝ) * (2 : ℝ) ^ (fpNormLoW274 q e).2 ≤ v * (fpScaleW274 : ℝ) := by
  unfold fpNormLoW274; split_ifs
  · have hq : ((q / 2 : ℕ) : ℝ) * 2 ≤ (q : ℝ) := by exact_mod_cast Nat.div_mul_le_self q 2
    rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) e]
  · exact hv

private lemma fpNormHi_sound_w274 (q e : ℕ) (v : ℝ)
    (hv : v * (fpScaleW274 : ℝ) ≤ (q : ℝ) * (2 : ℝ) ^ e) :
    v * (fpScaleW274 : ℝ) ≤ ((fpNormHiW274 q e).1 : ℝ) * (2 : ℝ) ^ (fpNormHiW274 q e).2 := by
  unfold fpNormHiW274; split_ifs
  · have hq : (q : ℝ) ≤ (((q + 1) / 2 : ℕ) : ℝ) * 2 := by exact_mod_cast (by omega : q ≤ (q + 1) / 2 * 2)
    rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) e]
  · exact hv

private lemma fpMulLo_sound_w274 (a ea b eb : ℕ) (va vb : ℝ) (hva : 0 ≤ va) (_hvb : 0 ≤ vb)
    (ha : (a : ℝ) * (2 : ℝ) ^ ea ≤ va * (fpScaleW274 : ℝ))
    (hb : (b : ℝ) * (2 : ℝ) ^ eb ≤ vb * (fpScaleW274 : ℝ)) :
    ((fpMulLoW274 a ea b eb).1 : ℝ) * (2 : ℝ) ^ (fpMulLoW274 a ea b eb).2 ≤
      (va * vb) * (fpScaleW274 : ℝ) := by
  refine fpNormLo_sound_w274 _ _ _ ?_
  have hs_pos : (0 : ℝ) < (fpScaleW274 : ℝ) := by unfold fpScaleW274 fpBitsW274; positivity
  have hdiv : (((a * b) / fpScaleW274 : ℕ) : ℝ) * (fpScaleW274 : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a * b) fpScaleW274
  have hprod : ((a : ℝ) * (2 : ℝ) ^ ea) * ((b : ℝ) * (2 : ℝ) ^ eb) ≤
      (va * (fpScaleW274 : ℝ)) * (vb * (fpScaleW274 : ℝ)) :=
    mul_le_mul ha hb (by positivity) (by positivity)
  have hpow : (2 : ℝ) ^ (ea + eb) = (2 : ℝ) ^ ea * (2 : ℝ) ^ eb := pow_add _ _ _
  have hstep : (((a * b) / fpScaleW274 : ℕ) : ℝ) * (2 : ℝ) ^ (ea + eb) * (fpScaleW274 : ℝ) ≤
      (va * vb) * (fpScaleW274 : ℝ) * (fpScaleW274 : ℝ) := by
    calc _ = ((((a * b) / fpScaleW274 : ℕ) : ℝ) * (fpScaleW274 : ℝ)) * (2 : ℝ) ^ (ea + eb) := by ring
      _ ≤ ((a : ℝ) * (b : ℝ)) * ((2 : ℝ) ^ ea * (2 : ℝ) ^ eb) := by rw [hpow]; exact mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = ((a : ℝ) * (2 : ℝ) ^ ea) * ((b : ℝ) * (2 : ℝ) ^ eb) := by ring
      _ ≤ (va * (fpScaleW274 : ℝ)) * (vb * (fpScaleW274 : ℝ)) := hprod
      _ = (va * vb) * (fpScaleW274 : ℝ) * (fpScaleW274 : ℝ) := by ring
  nlinarith

private lemma fpMulHi_sound_w274 (a ea b eb : ℕ) (va vb : ℝ) (_hva : 0 ≤ va) (hvb : 0 ≤ vb)
    (ha : va * (fpScaleW274 : ℝ) ≤ (a : ℝ) * (2 : ℝ) ^ ea)
    (hb : vb * (fpScaleW274 : ℝ) ≤ (b : ℝ) * (2 : ℝ) ^ eb) :
    (va * vb) * (fpScaleW274 : ℝ) ≤
      ((fpMulHiW274 a ea b eb).1 : ℝ) * (2 : ℝ) ^ (fpMulHiW274 a ea b eb).2 := by
  refine fpNormHi_sound_w274 _ _ _ ?_
  have hs_pos : (0 : ℝ) < (fpScaleW274 : ℝ) := by unfold fpScaleW274 fpBitsW274; positivity
  have hs_nat : 0 < fpScaleW274 := by unfold fpScaleW274 fpBitsW274; positivity
  have hdiv : (a : ℝ) * (b : ℝ) ≤ (((a * b + fpScaleW274 - 1) / fpScaleW274 : ℕ) : ℝ) * (fpScaleW274 : ℝ) := by
    have hnat : a * b ≤ (a * b + fpScaleW274 - 1) / fpScaleW274 * fpScaleW274 := by
      have h1 := Nat.div_add_mod (a * b + fpScaleW274 - 1) fpScaleW274
      have h2 := Nat.mod_lt (a * b + fpScaleW274 - 1) hs_nat
      have h3 : fpScaleW274 * ((a * b + fpScaleW274 - 1) / fpScaleW274) =
          (a * b + fpScaleW274 - 1) / fpScaleW274 * fpScaleW274 := mul_comm _ _
      omega
    exact_mod_cast hnat
  have hprod : (va * (fpScaleW274 : ℝ)) * (vb * (fpScaleW274 : ℝ)) ≤
      ((a : ℝ) * (2 : ℝ) ^ ea) * ((b : ℝ) * (2 : ℝ) ^ eb) :=
    mul_le_mul ha hb (by positivity) (by positivity)
  have hpow : (2 : ℝ) ^ (ea + eb) = (2 : ℝ) ^ ea * (2 : ℝ) ^ eb := pow_add _ _ _
  have hstep : (va * vb) * (fpScaleW274 : ℝ) * (fpScaleW274 : ℝ) ≤
      (((a * b + fpScaleW274 - 1) / fpScaleW274 : ℕ) : ℝ) * (2 : ℝ) ^ (ea + eb) * (fpScaleW274 : ℝ) := by
    calc _ = (va * (fpScaleW274 : ℝ)) * (vb * (fpScaleW274 : ℝ)) := by ring
      _ ≤ ((a : ℝ) * (2 : ℝ) ^ ea) * ((b : ℝ) * (2 : ℝ) ^ eb) := hprod
      _ = ((a : ℝ) * (b : ℝ)) * (2 : ℝ) ^ (ea + eb) := by rw [hpow]; ring
      _ ≤ ((((a * b + fpScaleW274 - 1) / fpScaleW274 : ℕ) : ℝ) * (fpScaleW274 : ℝ)) * (2 : ℝ) ^ (ea + eb) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = _ := by ring
  nlinarith

private lemma fpPow3LoAux_sound_w274 : ∀ (fuel n : ℕ) (res base : ℕ × ℕ) (vr vb : ℝ),
    n < 2 ^ fuel → 0 ≤ vr → 0 ≤ vb →
    (res.1 : ℝ) * (2 : ℝ) ^ res.2 ≤ vr * (fpScaleW274 : ℝ) →
    (base.1 : ℝ) * (2 : ℝ) ^ base.2 ≤ vb * (fpScaleW274 : ℝ) →
    ((fpPow3LoAuxW274 fuel n res base).1 : ℝ) * (2 : ℝ) ^ (fpPow3LoAuxW274 fuel n res base).2 ≤
      (vr * vb ^ n) * (fpScaleW274 : ℝ) := by
  intro fuel; induction fuel with
  | zero =>
    intro n res base vr vb hn _ _ hres _
    have hn0 : n = 0 := by simp at hn; exact hn
    subst hn0; simpa [fpPow3LoAuxW274] using hres
  | succ fuel ih =>
    intro n res base vr vb hn hvr hvb hres hbase
    unfold fpPow3LoAuxW274
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte]; simpa using hres
    · simp only [hn0, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ fuel := by rw [pow_succ'] at hn; omega
      have hbase' := fpMulLo_sound_w274 base.1 base.2 base.1 base.2 vb vb hvb hvb hbase hbase
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hres' := fpMulLo_sound_w274 res.1 res.2 base.1 base.2 vr vb hvr hvb hres hbase
        have hrec := ih (n / 2) _ _ (vr * vb) (vb * vb) hhalf (by positivity) (by positivity) hres' hbase'
        have hexp : vr * vb * (vb * vb) ^ (n / 2) = vr * vb ^ n := by
          rw [← sq, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (n / 2) + 1 = n by omega]
        rwa [hexp] at hrec
      · simp only [hodd, ↓reduceIte]
        have hrec := ih (n / 2) _ _ vr (vb * vb) hhalf hvr (by positivity) hres hbase'
        have hexp : vr * (vb * vb) ^ (n / 2) = vr * vb ^ n := by
          rw [← sq, ← pow_mul, show 2 * (n / 2) = n by omega]
        rwa [hexp] at hrec

private lemma fpPow3HiAux_sound_w274 : ∀ (fuel n : ℕ) (res base : ℕ × ℕ) (vr vb : ℝ),
    n < 2 ^ fuel → 0 ≤ vr → 0 ≤ vb →
    vr * (fpScaleW274 : ℝ) ≤ (res.1 : ℝ) * (2 : ℝ) ^ res.2 →
    vb * (fpScaleW274 : ℝ) ≤ (base.1 : ℝ) * (2 : ℝ) ^ base.2 →
    (vr * vb ^ n) * (fpScaleW274 : ℝ) ≤
      ((fpPow3HiAuxW274 fuel n res base).1 : ℝ) * (2 : ℝ) ^ (fpPow3HiAuxW274 fuel n res base).2 := by
  intro fuel; induction fuel with
  | zero =>
    intro n res base vr vb hn _ _ hres _
    have hn0 : n = 0 := by simp at hn; exact hn
    subst hn0; simpa [fpPow3HiAuxW274] using hres
  | succ fuel ih =>
    intro n res base vr vb hn hvr hvb hres hbase
    unfold fpPow3HiAuxW274
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte]; simpa using hres
    · simp only [hn0, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ fuel := by rw [pow_succ'] at hn; omega
      have hbase' := fpMulHi_sound_w274 base.1 base.2 base.1 base.2 vb vb hvb hvb hbase hbase
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hres' := fpMulHi_sound_w274 res.1 res.2 base.1 base.2 vr vb hvr hvb hres hbase
        have hrec := ih (n / 2) _ _ (vr * vb) (vb * vb) hhalf (by positivity) (by positivity) hres' hbase'
        have hexp : vr * vb * (vb * vb) ^ (n / 2) = vr * vb ^ n := by
          rw [← sq, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (n / 2) + 1 = n by omega]
        rwa [hexp] at hrec
      · simp only [hodd, ↓reduceIte]
        have hrec := ih (n / 2) _ _ vr (vb * vb) hhalf hvr (by positivity) hres hbase'
        have hexp : vr * (vb * vb) ^ (n / 2) = vr * vb ^ n := by
          rw [← sq, ← pow_mul, show 2 * (n / 2) = n by omega]
        rwa [hexp] at hrec

private lemma cert_pow2_lt_pow3_w274 (fuel k s : ℕ) (hk : k < 2 ^ fuel)
    (hcheck : let r := fpPow3LoAuxW274 fuel k (fpScaleW274, 0) (3 * (fpScaleW274 / 2), 1)
      s ≤ r.2 ∧ fpScaleW274 < r.1) :
    (2 : ℝ) ^ s < (3 : ℝ) ^ k := by
  have h1 := fpPow3LoAux_sound_w274 fuel k (fpScaleW274, 0) (3 * (fpScaleW274 / 2), 1) 1 3
    hk (by norm_num) (by norm_num) (by simp) (by
      have hev : 2 * (fpScaleW274 / 2) = fpScaleW274 := by unfold fpScaleW274 fpBitsW274; decide
      have : ((3 * (fpScaleW274 / 2) : ℕ) : ℝ) * (2 : ℝ) ^ 1 = 3 * (fpScaleW274 : ℝ) := by
        have hnat : 3 * (fpScaleW274 / 2) * 2 = 3 * fpScaleW274 := by omega
        exact_mod_cast hnat
      linarith)
  rw [one_mul] at h1
  set r := fpPow3LoAuxW274 fuel k (fpScaleW274, 0) (3 * (fpScaleW274 / 2), 1)
  have hs_pos : (0 : ℝ) < (fpScaleW274 : ℝ) := by unfold fpScaleW274 fpBitsW274; positivity
  have hr1 : (fpScaleW274 : ℝ) < (r.1 : ℝ) := by exact_mod_cast hcheck.2
  have h2le : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ r.2 := pow_le_pow_right₀ (by norm_num) hcheck.1
  have hlt : (fpScaleW274 : ℝ) * (2 : ℝ) ^ s < (r.1 : ℝ) * (2 : ℝ) ^ r.2 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hr1 (by positivity))
      (mul_le_mul_of_nonneg_left h2le (Nat.cast_nonneg _))
  nlinarith

private lemma cert_pow3_lt_pow2_w274 (fuel k s : ℕ) (hk : k < 2 ^ fuel)
    (hcheck : let r := fpPow3HiAuxW274 fuel k (fpScaleW274, 0) (3 * (fpScaleW274 / 2), 1)
      r.2 + 1 ≤ s ∧ r.1 < 2 * fpScaleW274) :
    (3 : ℝ) ^ k < (2 : ℝ) ^ s := by
  have h1 := fpPow3HiAux_sound_w274 fuel k (fpScaleW274, 0) (3 * (fpScaleW274 / 2), 1) 1 3
    hk (by norm_num) (by norm_num) (by simp) (by
      have hev : 2 * (fpScaleW274 / 2) = fpScaleW274 := by unfold fpScaleW274 fpBitsW274; decide
      have : ((3 * (fpScaleW274 / 2) : ℕ) : ℝ) * (2 : ℝ) ^ 1 = 3 * (fpScaleW274 : ℝ) := by
        have hnat : 3 * (fpScaleW274 / 2) * 2 = 3 * fpScaleW274 := by omega
        exact_mod_cast hnat
      linarith)
  rw [one_mul] at h1
  set r := fpPow3HiAuxW274 fuel k (fpScaleW274, 0) (3 * (fpScaleW274 / 2), 1)
  have hs_pos : (0 : ℝ) < (fpScaleW274 : ℝ) := by unfold fpScaleW274 fpBitsW274; positivity
  have hr1 : (r.1 : ℝ) < 2 * (fpScaleW274 : ℝ) := by exact_mod_cast hcheck.2
  have h2le : (2 : ℝ) ^ (r.2 + 1) ≤ (2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hcheck.1
  have hlt : (r.1 : ℝ) * (2 : ℝ) ^ r.2 < (2 : ℝ) ^ s * (fpScaleW274 : ℝ) := by
    calc (r.1 : ℝ) * (2 : ℝ) ^ r.2 < (2 * (fpScaleW274 : ℝ)) * (2 : ℝ) ^ r.2 :=
          mul_lt_mul_of_pos_right hr1 (by positivity)
      _ = (2 : ℝ) ^ (r.2 + 1) * (fpScaleW274 : ℝ) := by rw [pow_succ']; ring
      _ ≤ (2 : ℝ) ^ s * (fpScaleW274 : ℝ) := mul_le_mul_of_nonneg_right h2le hs_pos.le
  nlinarith

/-- One-line Farey convergent lower bound: if `a / b < log₂ 3 < c / d` with `c * b - a * d = 1`,
then for EVERY `1 ≤ K < d` and `S` with `3^K < 2^S`, we have `S * log 2 - K * log 3 > log 2 / d`! -/
private lemma farey_lower_bound_w274 (a b c d S K : ℕ)
    (hK1 : 1 ≤ K) (hKd : K < d) (hdet : c * b = a * d + 1)
    (hlo : (2 : ℝ) ^ a < (3 : ℝ) ^ b) (hhi_log : (d : ℝ) * Real.log 3 < (c : ℝ) * Real.log 2)
    (h3lt2 : (3 : ℝ) ^ K < (2 : ℝ) ^ S) :
    Real.log 2 / (d : ℝ) < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo_log : (a : ℝ) * Real.log 2 < (b : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) hlo; rwa [Real.log_pow, Real.log_pow] at h
  have hSK_log : (K : ℝ) * Real.log 3 < (S : ℝ) * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) h3lt2; rwa [Real.log_pow, Real.log_pow] at h
  have haK_lt_bS : a * K < b * S := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := by
      have : 1 ≤ b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        rw [hb0, mul_zero] at hdet
        omega
      exact_mod_cast this
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hR : (a : ℝ) * (K : ℝ) * Real.log 2 < (b : ℝ) * (S : ℝ) * Real.log 2 := by nlinarith
    have hR2 : ((a * K : ℕ) : ℝ) < ((b * S : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast hR2
  -- Show `c * K + 1 ≤ d * S`:
  have hge : c * K + 1 ≤ d * S := by
    by_contra hlt
    have hle : d * S ≤ c * K := by omega
    by_cases heq : d * S = c * K
    · -- Impossible since `gcd(c, d) = 1` and `1 ≤ K < d`!
      have hdvd : d ∣ c * K := ⟨S, heq.symm⟩
      have hcop : Nat.Coprime d c := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hg1 : Nat.gcd d c ∣ d := Nat.gcd_dvd_left d c
        have hg2 : Nat.gcd d c ∣ c := Nat.gcd_dvd_right d c
        have h1 : Nat.gcd d c ∣ c * b := dvd_mul_of_dvd_left hg2 b
        have h2 : Nat.gcd d c ∣ a * d := dvd_mul_of_dvd_right hg1 a
        have h3 : Nat.gcd d c ∣ 1 := by
          rw [hdet] at h1; exact (Nat.dvd_add_right h2).mp h1
        exact Nat.dvd_one.mp h3
      have hd_dvd_K : d ∣ K := hcop.dvd_of_dvd_mul_left hdvd
      have := Nat.le_of_dvd (by omega) hd_dvd_K; omega
    · have h1 : 1 ≤ c * K - d * S := by omega
      have h2 : 1 ≤ b * S - a * K := by omega
      have hcomb : b * (c * K - d * S) + d * (b * S - a * K) = K := by
        zify [show d * S ≤ c * K by omega, show a * K ≤ b * S by omega]
        have hdetZ : (c : ℤ) * (b : ℤ) = (a : ℤ) * (d : ℤ) + 1 := by exact_mod_cast hdet
        nlinarith
      have hlb : b + d ≤ b * (c * K - d * S) + d * (b * S - a * K) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right b h1) (Nat.le_mul_of_pos_right d h2)
      omega
  have hgeR : (c : ℝ) * (K : ℝ) + 1 ≤ (d : ℝ) * (S : ℝ) := by exact_mod_cast hge
  have hstep : Real.log 2 < (d : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by
    nlinarith [hhi_log, hgeR, hlog2_pos, show (0 : ℝ) < (K : ℝ) by exact_mod_cast (by omega : 0 < K)]
  exact (div_lt_iff₀ hd_pos).mpr (by linarith)

/-- Pure computable Syracuse drop checker (ZERO `native_decide`, pure kernel `decide`!). -/
private def strip2W274 : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then strip2W274 fuel (n / 2) else n

private def syrDropsBelowW274 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | steps + 1, x₀, x =>
    let y := strip2W274 32 (3 * x + 1)
    if y % 2 = 1 then
      if y < x₀ then true else syrDropsBelowW274 steps x₀ y
    else false

private lemma strip2_sound_w274 : ∀ (fuel n : ℕ),
    strip2W274 fuel n % 2 = 1 → ∃ k : ℕ, 2 ^ k * strip2W274 fuel n = n := by
  intro fuel; induction fuel with
  | zero => intro n _; exact ⟨0, by simp [strip2W274]⟩
  | succ fuel ih =>
    intro n hodd
    unfold strip2W274 at hodd ⊢
    split_ifs at hodd ⊢ with hev
    · obtain ⟨k, hk⟩ := ih (n / 2) hodd
      refine ⟨k + 1, ?_⟩
      rw [pow_succ', mul_assoc, hk]; omega
    · exact ⟨0, by simp⟩

private lemma syrDropsBelow_contradicts_min_w274
    (K : ℕ) (hK : 1 ≤ K) (x w : Fin K → ℕ)
    (hx_odd : ∀ j : Fin K, x j % 2 = 1)
    (hcyc : ∀ j : Fin K, (2 : ℤ) ^ (w j) * (x ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩ : ℤ) =
      3 * (x j : ℤ) + 1)
    (j₀ : Fin K) (hmin : ∀ j : Fin K, x j₀ ≤ x j) :
    ∀ (steps : ℕ) (j : Fin K), syrDropsBelowW274 steps (x j₀) (x j) = true → False := by
  intro steps; induction steps with
  | zero => intro j h; simp [syrDropsBelowW274] at h
  | succ steps ih =>
    intro j h
    unfold syrDropsBelowW274 at h
    dsimp only at h
    split_ifs at h with hy_odd hy_lt
    · -- Show `y = x ((j + 1) % K)` by uniqueness of odd part!
      obtain ⟨k, hk⟩ := strip2_sound_w274 32 (3 * x j + 1) hy_odd
      have hcycN : 2 ^ w j * x ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩ = 3 * x j + 1 := by
        exact_mod_cast hcyc j
      have hy_eq : strip2W274 32 (3 * x j + 1) = x ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩ := by
        have heq : 2 ^ k * strip2W274 32 (3 * x j + 1) =
            2 ^ w j * x ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩ := hk.trans hcycN.symm
        have hodd_next := hx_odd ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩
        have hcop_y : Nat.Coprime (strip2W274 32 (3 * x j + 1)) (2 ^ w j) :=
          Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hy_odd))
        have hcop_x : Nat.Coprime (x ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩) (2 ^ k) :=
          Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd_next))
        have hd1 : 2 ^ w j ∣ 2 ^ k := hcop_y.symm.dvd_of_dvd_mul_right ⟨_, heq⟩
        have hd2 : 2 ^ k ∣ 2 ^ w j := hcop_x.symm.dvd_of_dvd_mul_right ⟨_, heq.symm⟩
        have hpow_eq : 2 ^ k = 2 ^ w j := Nat.dvd_antisymm hd2 hd1
        rw [hpow_eq] at heq
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ w j) heq
      rw [hy_eq] at hy_lt
      have := hmin ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩; omega
    · obtain ⟨k, hk⟩ := strip2_sound_w274 32 (3 * x j + 1) hy_odd
      have hcycN : 2 ^ w j * x ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩ = 3 * x j + 1 := by
        exact_mod_cast hcyc j
      have hy_eq : strip2W274 32 (3 * x j + 1) = x ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩ := by
        have heq : 2 ^ k * strip2W274 32 (3 * x j + 1) =
            2 ^ w j * x ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩ := hk.trans hcycN.symm
        have hodd_next := hx_odd ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩
        have hcop_y : Nat.Coprime (strip2W274 32 (3 * x j + 1)) (2 ^ w j) :=
          Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hy_odd))
        have hcop_x : Nat.Coprime (x ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩) (2 ^ k) :=
          Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd_next))
        have hd1 : 2 ^ w j ∣ 2 ^ k := hcop_y.symm.dvd_of_dvd_mul_right ⟨_, heq⟩
        have hd2 : 2 ^ k ∣ 2 ^ w j := hcop_x.symm.dvd_of_dvd_mul_right ⟨_, heq.symm⟩
        have hpow_eq : 2 ^ k = 2 ^ w j := Nat.dvd_antisymm hd2 hd1
        rw [hpow_eq] at heq
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ w j) heq
      rw [hy_eq] at h
      exact ih ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩ h

private def allOddDropBelowW274 : ℕ → Bool
  | 0 => true
  | n + 1 => syrDropsBelowW274 52 (2 * n + 3) (2 * n + 3) && allOddDropBelowW274 n

private lemma allOddDropBelow_spec_w274 : ∀ (N k : ℕ), k < N →
    allOddDropBelowW274 N = true → syrDropsBelowW274 52 (2 * k + 3) (2 * k + 3) = true := by
  intro N; induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    intro k hk hall
    unfold allOddDropBelowW274 at hall
    rw [Bool.and_eq_true] at hall
    by_cases hkn : k = N
    · subst hkn; exact hall.1
    · exact ih k (by omega) hall.2

/-- Pure kernel-checked certificate (ZERO `native_decide`!): every odd `3 ≤ x₀ < 2251` drops
strictly below `x₀` in `≤ 52` Syracuse steps. -/
private lemma all_odd_lt_2251_drop_w274 : allOddDropBelowW274 1124 = true := by decide

/-- Standalone shallow fixed-point certificate for `3^15601 < 2^24727` (`15601 = 975 * 16 + 1`,
zero recursion blowup, zero `native_decide`). -/
private def fpR975W274 : ℕ × ℕ := fpPow3HiAuxW274 10 975 (fpScaleW274, 0) (3 * (fpScaleW274 / 2), 1)
private def fpR1950W274 : ℕ × ℕ := fpMulHiW274 fpR975W274.1 fpR975W274.2 fpR975W274.1 fpR975W274.2
private def fpR3900W274 : ℕ × ℕ := fpMulHiW274 fpR1950W274.1 fpR1950W274.2 fpR1950W274.1 fpR1950W274.2
private def fpR7800W274 : ℕ × ℕ := fpMulHiW274 fpR3900W274.1 fpR3900W274.2 fpR3900W274.1 fpR3900W274.2
private def fpR15600W274 : ℕ × ℕ := fpMulHiW274 fpR7800W274.1 fpR7800W274.2 fpR7800W274.1 fpR7800W274.2
private def fpR15601W274 : ℕ × ℕ := fpMulHiW274 fpR15600W274.1 fpR15600W274.2 (3 * (fpScaleW274 / 2)) 1

private lemma fpR975_val_w274 : fpR975W274 = (1423573300239664, 1545) := by decide
private lemma fpR1950_val_w274 : fpR1950W274 = (1799947694141268, 3090) := by
  unfold fpR1950W274; rw [fpR975_val_w274]; decide
private lemma fpR3900_val_w274 : fpR3900W274 = (1438765418646279, 6181) := by
  unfold fpR3900W274; rw [fpR1950_val_w274]; decide
private lemma fpR7800_val_w274 : fpR7800W274 = (1838570122718511, 12362) := by
  unfold fpR7800W274; rw [fpR3900_val_w274]; decide
private lemma fpR15600_val_w274 : fpR15600W274 = (1501172562325142, 24725) := by
  unfold fpR15600W274; rw [fpR7800_val_w274]; decide
private lemma fpR15601_val_w274 : fpR15601W274 = (2251758843487713, 24726) := by
  unfold fpR15601W274; rw [fpR15600_val_w274]; decide

private lemma cert_3_pow_lt_2_pow_log_w274 (k n m : ℕ)
    (h1 : (3 : ℝ) ^ k * (fpScaleW274 : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ n)
    (hm : m < 2 * fpScaleW274) :
    (k : ℝ) * Real.log 3 < ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
  have hs_pos : (0 : ℝ) < (fpScaleW274 : ℝ) := by unfold fpScaleW274 fpBitsW274; positivity
  have hr1 : (m : ℝ) < 2 * (fpScaleW274 : ℝ) := by exact_mod_cast hm
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hlt : (m : ℝ) * (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) * (fpScaleW274 : ℝ) := by
    calc (m : ℝ) * (2 : ℝ) ^ n
        < (2 * (fpScaleW274 : ℝ)) * (2 : ℝ) ^ n := mul_lt_mul_of_pos_right hr1 h2pow_pos
      _ = (2 : ℝ) ^ (n + 1) * (fpScaleW274 : ℝ) := by rw [pow_succ']; ring
  have hpow : (3 : ℝ) ^ k < (2 : ℝ) ^ (n + 1) :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 hlt) hs_pos.le
  have hlog := Real.log_lt_log (pow_pos (by norm_num) k) hpow
  rwa [Real.log_pow, Real.log_pow] at hlog

private lemma cert_15601_log3_lt_24727_log2_w274 :
    (15601 : ℝ) * Real.log 3 < (24727 : ℝ) * Real.log 2 := by
  have hbase3 : (3 : ℝ) * (fpScaleW274 : ℝ) ≤ ((3 * (fpScaleW274 / 2) : ℕ) : ℝ) * (2 : ℝ) ^ 1 := by
    have hev : 2 * (fpScaleW274 / 2) = fpScaleW274 := by unfold fpScaleW274 fpBitsW274; decide
    have : ((3 * (fpScaleW274 / 2) : ℕ) : ℝ) * (2 : ℝ) ^ 1 = 3 * (fpScaleW274 : ℝ) := by
      have hnat : 3 * (fpScaleW274 / 2) * 2 = 3 * fpScaleW274 := by omega
      exact_mod_cast hnat
    linarith
  have hb0 : (3 : ℝ) ^ 975 * (fpScaleW274 : ℝ) ≤ (fpR975W274.1 : ℝ) * (2 : ℝ) ^ fpR975W274.2 := by
    simpa [fpR975W274, one_mul] using fpPow3HiAux_sound_w274 10 975 (fpScaleW274, 0) (3 * (fpScaleW274 / 2), 1) 1 3
      (by decide) (by norm_num) (by norm_num) (by simp) hbase3
  have hb1 := fpMulHi_sound_w274 fpR975W274.1 fpR975W274.2 fpR975W274.1 fpR975W274.2
    ((3 : ℝ) ^ 975) ((3 : ℝ) ^ 975) (by positivity) (by positivity) hb0 hb0
  have hb2 := fpMulHi_sound_w274 fpR1950W274.1 fpR1950W274.2 fpR1950W274.1 fpR1950W274.2
    _ _ (by positivity) (by positivity) hb1 hb1
  have hb3 := fpMulHi_sound_w274 fpR3900W274.1 fpR3900W274.2 fpR3900W274.1 fpR3900W274.2
    _ _ (by positivity) (by positivity) hb2 hb2
  have hb4 := fpMulHi_sound_w274 fpR7800W274.1 fpR7800W274.2 fpR7800W274.1 fpR7800W274.2
    _ _ (by positivity) (by positivity) hb3 hb3
  have hb5 := fpMulHi_sound_w274 fpR15600W274.1 fpR15600W274.2 (3 * (fpScaleW274 / 2)) 1
    _ 3 (by positivity) (by norm_num) hb4 hbase3
  have hpow15601 : ((((3 : ℝ) ^ 975 * (3 : ℝ) ^ 975) * ((3 : ℝ) ^ 975 * (3 : ℝ) ^ 975)) *
      (((3 : ℝ) ^ 975 * (3 : ℝ) ^ 975) * ((3 : ℝ) ^ 975 * (3 : ℝ) ^ 975))) *
      ((((3 : ℝ) ^ 975 * (3 : ℝ) ^ 975) * ((3 : ℝ) ^ 975 * (3 : ℝ) ^ 975)) *
      (((3 : ℝ) ^ 975 * (3 : ℝ) ^ 975) * ((3 : ℝ) ^ 975 * (3 : ℝ) ^ 975))) * 3 = (3 : ℝ) ^ 15601 := by
    simp only [← pow_add]; rw [← pow_succ]
  change _ ≤ (fpR15601W274.1 : ℝ) * (2 : ℝ) ^ fpR15601W274.2 at hb5
  rw [hpow15601, fpR15601_val_w274] at hb5
  have hchk : (2251758843487713 : ℕ) < 2 * fpScaleW274 := by
    unfold fpScaleW274 fpBitsW274; decide
  have hstep := cert_3_pow_lt_2_pow_log_w274 15601 24726 2251758843487713 hb5 hchk
  push_cast at hstep
  linarith


/-- **Pillar 2, Theorem 7 (`theorem_zero_barina_m_circuit_exclusion_le_5`).**
Complete Unconditional Zero-`2^{71}` Exclusion of ALL Nontrivial `m`-Circuit `3x + 1` Cycles
Through `m ≤ 5` Across ALL `K ≥ 1` (Wave 273C Theorem 2(3), ZERO `native_decide`, ZERO Barina `2^{71}` floor!):
Wired directly from `theorem_telescoping_lp_m_circuit_valley_wall` + `two_log_power_bound_fortysix_fifths`
+ certified 2-step Farey cascade (`15601 → 306 → 2250`) + kernel `decide` on odd `3 ≤ x₀ < 2250`! -/
theorem theorem_zero_barina_m_circuit_exclusion_le_5
    (K : ℕ) (hK : 1 ≤ K) (x w : Fin K → ℕ)
    (hx3 : ∀ j : Fin K, 3 ≤ x j)
    (hx_odd : ∀ j : Fin K, x j % 2 = 1)
    (hw1 : ∀ j : Fin K, 1 ≤ w j)
    (hcyc : ∀ j : Fin K, (2 : ℤ) ^ (w j) * (x ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩ : ℤ) =
      3 * (x j : ℤ) + 1)
    (hm5 : (Finset.univ.filter (fun j : Fin K => 2 ≤ w j)).card ≤ 5) :
    False := by
  have hK0 : 0 < K := by omega
  set m' := (Finset.univ.filter (fun j : Fin K => 2 ≤ w j)).card
  set S := ∑ j : Fin K, w j
  -- Step 1: `1 ≤ m'` (if all `w j = 1`, then `2 * x_{j+1} = 3 * x_j + 1 > 2 * x_j`, impossible in a cycle!).
  have hm_lo : 1 ≤ m' := by
    by_contra h0
    have hall1 : ∀ j : Fin K, w j = 1 := fun j => by
      have hnot : j ∉ Finset.univ.filter (fun j : Fin K => 2 ≤ w j) := by
        rw [Finset.card_eq_zero.mp (by omega : m' = 0)]; exact Finset.notMem_empty j
      have := hw1 j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; omega
    have hsum_gt : ∑ j : Fin K, 2 * (x ⟨(j.val + 1) % K, Nat.mod_lt _ hK0⟩ : ℤ) =
        ∑ j : Fin K, (3 * (x j : ℤ) + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc := hcyc j; rw [hall1 j, pow_one] at hc; exact hc
    have hshift : ∑ j : Fin K, (x ⟨(j.val + 1) % K, Nat.mod_lt _ hK0⟩ : ℤ) = ∑ j : Fin K, (x j : ℤ) := by
      refine Fintype.sum_bijective (fun j : Fin K => (⟨(j.val + 1) % K, Nat.mod_lt _ hK0⟩ : Fin K)) ?_ _ _ (fun _ => rfl)
      refine (Finite.injective_iff_bijective).mp fun j₁ j₂ heq => ?_
      have h1 : (j₁.val + 1) % K = (j₂.val + 1) % K := congrArg Fin.val heq
      have h2 : j₁.val % K = j₂.val % K := by
        have := congrArg (fun a => (a + (K - 1)) % K) h1
        rw [Nat.mod_add_mod, Nat.mod_add_mod] at this
        have ha1 : j₁.val + 1 + (K - 1) = j₁.val + K := by omega
        have ha2 : j₂.val + 1 + (K - 1) = j₂.val + K := by omega
        rw [ha1, ha2, Nat.add_mod_right, Nat.add_mod_right] at this; exact this
      rw [Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at h2; exact Fin.ext h2
    rw [← Finset.mul_sum, hshift, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_gt
    have hsum_pos : (0 : ℤ) ≤ ∑ j : Fin K, (x j : ℤ) := Finset.sum_nonneg fun j _ => by positivity
    have hcard_pos : (0 : ℤ) < ∑ _j : Fin K, (1 : ℤ) := by simp; omega
    linarith
  -- Step 2: Apply Theorem 6 (`theorem_telescoping_lp_m_circuit_valley_wall`)!
  have hwall := theorem_telescoping_lp_m_circuit_valley_wall K 5 1 hK (Or.inl rfl) x w hx3 hx_odd hw1 hcyc hm_lo hm5
  obtain ⟨hbon_nn, halpha_le, _, hplus, _⟩ := hwall
  obtain ⟨hΛ_pos, hΛ_lt_m, hΛ_lt_exp⟩ := hplus rfl
  set x_min := (Finset.univ.image x).min' ⟨x ⟨0, hK0⟩, Finset.mem_image.mpr ⟨⟨0, hK0⟩, Finset.mem_univ _, rfl⟩⟩
  set Λ : ℝ := (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3
  -- Step 3: Explicit bracket `64 / 1000 < mCircuitAlpha 5` from `2^19 < 3^12` and `3^41 < 2^65`!
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθ_lo19 : (19 / 12 : ℝ) < θ_c := by
    have h := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 19 < (3 : ℝ) ^ 12)
    rw [Real.log_pow, Real.log_pow] at h
    unfold θ_c
    rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]; push_cast at h; linarith
  have hθ_hi65 : θ_c < (65 / 41 : ℝ) := by
    have h := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 41 < (2 : ℝ) ^ 65)
    rw [Real.log_pow, Real.log_pow] at h
    unfold θ_c
    rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]; push_cast at h; linarith
  have halpha5_gt : (64 / 1000 : ℝ) < mCircuitAlpha 5 := by
    unfold mCircuitAlpha
    have hpow : θ_c ^ 5 < (65 / 41 : ℝ) ^ 5 := pow_lt_pow_left₀ hθ_hi65 (by linarith) (by norm_num)
    have hpow_lo : (1 : ℝ) < θ_c ^ 5 := one_lt_pow₀ (by linarith) (by norm_num)
    rw [lt_div_iff₀ (by linarith)]
    have hnum : (64 / 1000 : ℝ) * ((65 / 41 : ℝ) ^ 5 - 1) < (19 / 12 : ℝ) - 1 := by norm_num
    nlinarith
  have hγ_nn : 0 ≤ Real.log (7 / 4 : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by norm_num)) hlog2_pos.le
  have hΛ_ub64 : Λ < (20 / 3 : ℝ) * (2 : ℝ) ^ (-(64 / 1000 : ℝ) * (K : ℝ)) := by
    have hexp_le : (64 / 1000 : ℝ) * (K : ℝ) ≤
        mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * (Real.log (7 / 4 : ℝ) / Real.log 2) := by
      have h1 : (64 / 1000 : ℝ) ≤ mCircuitAlpha m' := le_trans halpha5_gt.le halpha_le
      nlinarith [mul_nonneg hbon_nn hγ_nn, Nat.cast_nonneg (α := ℝ) K]
    have hpow_le : (2 : ℝ) ^ (-(mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * (Real.log (7 / 4 : ℝ) / Real.log 2))) ≤
        (2 : ℝ) ^ (-(64 / 1000 : ℝ) * (K : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_; linarith
    have hm5R : (m' : ℝ) ≤ 5 := by exact_mod_cast hm5
    have h43 : 4 * (m' : ℝ) / 3 ≤ 20 / 3 := by linarith
    calc Λ < (4 * (m' : ℝ) / 3) *
            (2 : ℝ) ^ (-(mCircuitAlpha m' * (K : ℝ) + mCircuitBonus m' * (Real.log (7 / 4 : ℝ) / Real.log 2))) := by
          simpa only [↓reduceIte] using hΛ_lt_exp
      _ ≤ (20 / 3 : ℝ) * (2 : ℝ) ^ (-(64 / 1000 : ℝ) * (K : ℝ)) :=
          mul_le_mul h43 hpow_le (by positivity) (by norm_num)
  -- Step 4: Wire `two_log_power_bound_fortysix_fifths` to prove `K < 15601`!
  have hK_lt_15601 : K < 15601 := by
    by_contra hK_ge; push Not at hK_ge
    have hbak := two_log_power_bound_fortysix_fifths S K hK0
    rw [abs_of_pos hΛ_pos] at hbak
    have hcomb : 1 / ((10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ)) <
        (20 / 3 : ℝ) * (2 : ℝ) ^ (-(64 / 1000 : ℝ) * (K : ℝ)) := lt_of_le_of_lt hbak hΛ_ub64
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hKpow : (K : ℝ) ^ (46 / 5 : ℝ) ≤ (K : ℝ) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hK_ge1 (by norm_num)
    have hmul_lt : (2 : ℝ) ^ ((64 / 1000 : ℝ) * (K : ℝ)) < (10 : ℝ) ^ 177 * (K : ℝ) ^ 10 := by
      rw [show -(64 / 1000 : ℝ) * (K : ℝ) = -((64 / 1000 : ℝ) * (K : ℝ)) by ring,
        Real.rpow_neg (by norm_num), ← div_eq_mul_inv] at hcomb
      have h1 : (2 : ℝ) ^ ((64 / 1000 : ℝ) * (K : ℝ)) < (20 / 3 : ℝ) * ((10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hcomb
        nlinarith [hcomb]
      have h2 : (20 / 3 : ℝ) * ((10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ)) ≤ (10 : ℝ) ^ 177 * (K : ℝ) ^ 10 := by
        have : (20 / 3 : ℝ) * (10 : ℝ) ^ 176 ≤ (10 : ℝ) ^ 177 := by rw [pow_succ]; norm_num
        calc (20 / 3 : ℝ) * ((10 : ℝ) ^ 176 * (K : ℝ) ^ (46 / 5 : ℝ))
            = ((20 / 3 : ℝ) * (10 : ℝ) ^ 176) * (K : ℝ) ^ (46 / 5 : ℝ) := by ring
          _ ≤ (10 : ℝ) ^ 177 * (K : ℝ) ^ 10 := mul_le_mul this hKpow (by positivity) (by positivity)
      exact lt_of_lt_of_le h1 h2
    -- Prove `(10^177) * (2000 * t)^10 ≤ 2^(64 * t)` for all `t ≥ 15` by 5-line induction!
    have hind : ∀ t : ℕ, 15 ≤ t → (10 : ℝ) ^ 177 * ((2000 * t : ℕ) : ℝ) ^ 10 ≤ (2 : ℝ) ^ (64 * t) := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases ht15 : t < 15
        · have : t = 14 := by omega
          subst this
          have h1 : (10 : ℝ) ^ 177 ≤ (2 : ℝ) ^ 590 := by
            calc (10 : ℝ) ^ 177 = ((10 : ℝ) ^ 3) ^ 59 := by rw [← pow_mul]
              _ ≤ ((2 : ℝ) ^ 10) ^ 59 := pow_le_pow_left₀ (by norm_num) (by norm_num) 59
              _ = (2 : ℝ) ^ 590 := by rw [← pow_mul]
          have h2 : ((2000 * (14 + 1) : ℕ) : ℝ) ^ 10 ≤ (2 : ℝ) ^ 150 := by
            calc ((2000 * (14 + 1) : ℕ) : ℝ) ^ 10 ≤ ((2 : ℝ) ^ 15) ^ 10 :=
                  pow_le_pow_left₀ (by positivity) (by norm_num) 10
              _ = (2 : ℝ) ^ 150 := by rw [← pow_mul]
          calc (10 : ℝ) ^ 177 * ((2000 * (14 + 1) : ℕ) : ℝ) ^ 10
              ≤ (2 : ℝ) ^ 590 * (2 : ℝ) ^ 150 := mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = (2 : ℝ) ^ 740 := by rw [← pow_add]
            _ ≤ (2 : ℝ) ^ (64 * (14 + 1)) := pow_le_pow_right₀ (by norm_num) (by norm_num)
        · have hprev := ih (by omega)
          have hstep_base : ((2000 * (t + 1) : ℕ) : ℝ) ^ 10 ≤ (2 : ℝ) ^ 64 * ((2000 * t : ℕ) : ℝ) ^ 10 := by
            have h1 : ((2000 * (t + 1) : ℕ) : ℝ) ≤ 2 * ((2000 * t : ℕ) : ℝ) := by
              have : 2000 * (t + 1) ≤ 2 * (2000 * t) := by omega
              exact_mod_cast this
            calc ((2000 * (t + 1) : ℕ) : ℝ) ^ 10 ≤ (2 * ((2000 * t : ℕ) : ℝ)) ^ 10 :=
                  pow_le_pow_left₀ (by positivity) h1 10
              _ = (2 : ℝ) ^ 10 * ((2000 * t : ℕ) : ℝ) ^ 10 := by rw [mul_pow]
              _ ≤ (2 : ℝ) ^ 64 * ((2000 * t : ℕ) : ℝ) ^ 10 :=
                  mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          calc (10 : ℝ) ^ 177 * ((2000 * (t + 1) : ℕ) : ℝ) ^ 10
              ≤ (10 : ℝ) ^ 177 * ((2 : ℝ) ^ 64 * ((2000 * t : ℕ) : ℝ) ^ 10) :=
                mul_le_mul_of_nonneg_left hstep_base (by positivity)
            _ = (2 : ℝ) ^ 64 * ((10 : ℝ) ^ 177 * ((2000 * t : ℕ) : ℝ) ^ 10) := by ring
            _ ≤ (2 : ℝ) ^ 64 * (2 : ℝ) ^ (64 * t) := mul_le_mul_of_nonneg_left hprev (by positivity)
            _ = (2 : ℝ) ^ (64 * (t + 1)) := by rw [← pow_add]; congr 1; omega
    set t := K / 1000
    have ht15 : 15 ≤ t := by dsimp [t]; omega
    have hK_le_2000t : (K : ℝ) ≤ ((2000 * t : ℕ) : ℝ) := by exact_mod_cast (by dsimp [t]; omega : K ≤ 2000 * t)
    have h64t_le : (64 * t : ℝ) ≤ (64 / 1000 : ℝ) * (K : ℝ) := by
      have : (1000 * t : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by dsimp [t]; omega : 1000 * t ≤ K)
      linarith
    have h2_ge : (2 : ℝ) ^ (64 * t) ≤ (2 : ℝ) ^ ((64 / 1000 : ℝ) * (K : ℝ)) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact h64t_le)
    have hbad : (10 : ℝ) ^ 177 * (K : ℝ) ^ 10 ≤ (2 : ℝ) ^ ((64 / 1000 : ℝ) * (K : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK_le_2000t 10) (by positivity))
        (le_trans (hind t ht15) h2_ge)
    linarith
  -- Step 5: Certified 2-step Farey cascade (`K < 15601 → K < 306 → x_min < 2250`)!
  have h3lt2 : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by
    have hlog : Real.log ((3 : ℝ) ^ K) < Real.log ((2 : ℝ) ^ S) := by
      rw [Real.log_pow, Real.log_pow]; linarith [hΛ_pos]
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
  have hcert1_lo : (2 : ℝ) ^ 1054 < (3 : ℝ) ^ 665 :=
    cert_pow2_lt_pow3_w274 10 665 1054 (by decide) (by decide)
  have hcert1_hi_log : (15601 : ℝ) * Real.log 3 < (24727 : ℝ) * Real.log 2 :=
    cert_15601_log3_lt_24727_log2_w274
  have hΛ_ge1 : (1 / 23000 : ℝ) < Λ := by
    have hf1 := farey_lower_bound_w274 1054 665 24727 15601 S K hK hK_lt_15601 (by norm_num) hcert1_lo hcert1_hi_log h3lt2
    have hl2 := Real.log_two_gt_d9
    have : (1 / 23000 : ℝ) < Real.log 2 / 15601 := by linarith
    exact lt_trans this hf1
  have hK_lt_306 : K < 306 := by
    by_contra hK306; push Not at hK306
    have hexp_ge : (19 : ℝ) ≤ (64 / 1000 : ℝ) * (K : ℝ) := by
      have : (306 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK306
      linarith
    have hpow_ge : (2 : ℝ) ^ (19 : ℕ) ≤ (2 : ℝ) ^ ((64 / 1000 : ℝ) * (K : ℝ)) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hexp_ge)
    have hΛ_lt_small : Λ < 1 / 23000 := by
      rw [show -(64 / 1000 : ℝ) * (K : ℝ) = -((64 / 1000 : ℝ) * (K : ℝ)) by ring,
        Real.rpow_neg (by norm_num), ← div_eq_mul_inv] at hΛ_ub64
      have hdiv : (20 / 3 : ℝ) / (2 : ℝ) ^ ((64 / 1000 : ℝ) * (K : ℝ)) ≤ (20 / 3 : ℝ) / (2 : ℝ) ^ (19 : ℕ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_ge
      have hnum : (20 / 3 : ℝ) / (2 : ℝ) ^ (19 : ℕ) < 1 / 23000 := by norm_num
      linarith
    linarith
  have hcert2_lo : (2 : ℝ) ^ 84 < (3 : ℝ) ^ 53 :=
    cert_pow2_lt_pow3_w274 7 53 84 (by decide) (by decide)
  have hcert2_hi : (3 : ℝ) ^ 306 < (2 : ℝ) ^ 485 :=
    cert_pow3_lt_pow2_w274 10 306 485 (by decide) (by decide)
  have hcert2_hi_log : (306 : ℝ) * Real.log 3 < (485 : ℝ) * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) hcert2_hi; rwa [Real.log_pow, Real.log_pow] at h
  have hΛ_ge2 : (1 / 450 : ℝ) < Λ := by
    have hf2 := farey_lower_bound_w274 84 53 485 306 S K hK hK_lt_306 (by norm_num) hcert2_lo hcert2_hi_log h3lt2
    have hl2 := Real.log_two_gt_d9
    have : (1 / 450 : ℝ) < Real.log 2 / 306 := by linarith
    exact lt_trans this hf2
  have hxmin_lt : x_min < 2250 := by
    have hm5R : (m' : ℝ) ≤ 5 := by exact_mod_cast hm5
    have hxmin_pos : (0 : ℝ) < (x_min : ℝ) := by
      have hmin_mem := Finset.min'_mem (Finset.univ.image x)
        ⟨x ⟨0, hK0⟩, Finset.mem_image.mpr ⟨⟨0, hK0⟩, Finset.mem_univ _, rfl⟩⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hmin_mem
      dsimp only [x_min]; rw [← hj₀]; exact_mod_cast (by have := hx3 j₀; omega : 0 < x j₀)
    have h1 : (1 / 450 : ℝ) < 5 / (x_min : ℝ) :=
      lt_trans hΛ_ge2 (lt_of_lt_of_le hΛ_lt_m (div_le_div_of_nonneg_right hm5R hxmin_pos.le))
    have h2 : (x_min : ℝ) < 2250 := by rw [lt_div_iff₀ hxmin_pos] at h1; linarith
    exact_mod_cast h2
  -- Step 6: Pure kernel `decide` contradiction on odd `3 ≤ x_min < 2250`!
  have hmin_mem := Finset.min'_mem (Finset.univ.image x)
    ⟨x ⟨0, hK0⟩, Finset.mem_image.mpr ⟨⟨0, hK0⟩, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hmin_mem
  have hj₀_min : ∀ j : Fin K, x j₀ ≤ x j := fun j => by
    rw [hj₀]; exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hx0_ge3 : 3 ≤ x j₀ := hx3 j₀
  have hx0_odd : x j₀ % 2 = 1 := hx_odd j₀
  have hx0_lt : x j₀ < 2250 := by rwa [hj₀]
  set idx := (x j₀ - 3) / 2
  have hidx_lt : idx < 1124 := by dsimp [idx]; omega
  have hidx_eq : 2 * idx + 3 = x j₀ := by dsimp [idx]; omega
  have hdrop := allOddDropBelow_spec_w274 1124 idx hidx_lt all_odd_lt_2251_drop_w274
  rw [hidx_eq] at hdrop
  exact syrDropsBelow_contradicts_min_w274 K hK x w hx_odd hcyc j₀ hj₀_min 52 j₀ hdrop

/-! ### Theorem 8: Unbounded-Letter `r_g`-Collision Wall & `{1, 2, 3, 4}^g` Surjectivity (Wave 273C Theorem 3) -/

/-- Exact `g`-step cycle iteration: `2^(prefSum u g) * x_{s+g} = 3^g * x_s + ε * Q_carry 3 g u`. -/
private lemma cycle_g_step_iter_w274 {K : ℕ} (hK : 0 < K) (ε : ℤ)
    (x w : Fin K → ℕ)
    (hcyc : ∀ j : Fin K, (2 : ℤ) ^ (w j) * (x ⟨(j.val + 1) % K, Nat.mod_lt _ hK⟩ : ℤ) =
      3 * (x j : ℤ) + ε)
    (s : Fin K) : ∀ g : ℕ,
    (2 : ℤ) ^ (prefSum (cyclicFactor hK w g s) g) * (x ⟨(s.val + g) % K, Nat.mod_lt _ hK⟩ : ℤ) =
      (3 : ℤ) ^ g * (x s : ℤ) + ε * (Q_carry 3 g (cyclicFactor hK w g s) : ℤ) := by
  intro g; induction g with
  | zero =>
    simp [prefSum, Q_carry, Nat.mod_eq_of_lt s.isLt]
  | succ g ih =>
    set u := cyclicFactor hK w (g + 1) s
    have hinit : Fin.init u = cyclicFactor hK w g s := by funext i; rfl
    have hpref_init : prefSum u g = prefSum (Fin.init u) g := by
      unfold prefSum
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun i₁ _ i₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun i _ => ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by ext; rfl⟩)
        (fun _ _ => rfl)
    have hpref_full : prefSum u (g + 1) = prefSum (Fin.init u) g + u (Fin.last g) := by
      have hsplit : Finset.univ.filter (fun i : Fin (g + 1) => i.val < g + 1) =
          insert (Fin.last g) (Finset.univ.filter (fun i : Fin (g + 1) => i.val < g)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, Fin.val_last]
        have := i.isLt; omega
      have hnot : Fin.last g ∉ Finset.univ.filter (fun i : Fin (g + 1) => i.val < g) := by simp
      change ∑ i ∈ Finset.univ.filter (fun i : Fin (g + 1) => i.val < g + 1), u i = _
      rw [hsplit, Finset.sum_insert hnot, add_comm]
      exact congrArg (· + u (Fin.last g)) hpref_init
    have hQ_succ : Q_carry 3 (g + 1) u = 3 * Q_carry 3 g (Fin.init u) + 2 ^ prefSum (Fin.init u) g := by
      have hpi : ∀ j : Fin g, prefSum u j.val = prefSum (Fin.init u) j.val := fun j => by
        unfold prefSum
        refine Finset.sum_bij (fun i hi => ⟨i.val, lt_trans (Finset.mem_filter.mp hi).2 j.isLt⟩)
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun i₁ _ i₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun i hi => ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, by ext; rfl⟩)
          (fun _ _ => rfl)
      unfold Q_carry
      rw [Fin.sum_univ_castSucc, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.val_castSucc, hpi j, show g + 1 - 1 - j.val = (g - 1 - j.val) + 1 by omega, pow_succ']; ring
      · simp [Fin.val_last, hpref_init]
    have hstep := hcyc ⟨(s.val + g) % K, Nat.mod_lt _ hK⟩
    have hmod_next : ((s.val + g) % K + 1) % K = (s.val + (g + 1)) % K := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hidx_eq : (⟨((s.val + g) % K + 1) % K, Nat.mod_lt _ hK⟩ : Fin K) =
        ⟨(s.val + (g + 1)) % K, Nat.mod_lt _ hK⟩ := Fin.ext hmod_next
    rw [hidx_eq] at hstep
    have hlast_eq : u (Fin.last g) = w ⟨(s.val + g) % K, Nat.mod_lt _ hK⟩ := rfl
    rw [hpref_full, hQ_succ, hinit] at *
    rw [pow_add, mul_assoc, hlast_eq, hstep]
    push_cast
    calc (2 : ℤ) ^ prefSum (cyclicFactor hK w g s) g * (3 * (x ⟨(s.val + g) % K, _⟩ : ℤ) + ε)
        = 3 * ((2 : ℤ) ^ prefSum (cyclicFactor hK w g s) g * (x ⟨(s.val + g) % K, _⟩ : ℤ)) +
            ε * (2 : ℤ) ^ prefSum (cyclicFactor hK w g s) g := by ring
      _ = 3 * ((3 : ℤ) ^ g * (x s : ℤ) + ε * (Q_carry 3 g (cyclicFactor hK w g s) : ℤ)) +
            ε * (2 : ℤ) ^ prefSum (cyclicFactor hK w g s) g := by rw [ih]
      _ = (3 : ℤ) ^ (g + 1) * (x s : ℤ) +
            ε * (3 * (Q_carry 3 g (cyclicFactor hK w g s) : ℤ) + (2 : ℤ) ^ prefSum (cyclicFactor hK w g s) g) := by
          rw [pow_succ']; ring

/-- Elementary product-to-sum inequality: for `a : Fin K → ℝ` with `a j ∈ [0, 1]`,
`1 - ∏ j, (1 - a j) ≤ ∑ j, a j`. -/
private lemma one_sub_prod_le_sum_w274 : ∀ (n : ℕ) (a : Fin n → ℝ),
    (∀ j, 0 ≤ a j) → (∀ j, a j ≤ 1) →
    1 - ∏ j : Fin n, (1 - a j) ≤ ∑ j : Fin n, a j := by
  have hprod_unit : ∀ (m : ℕ) (f : Fin m → ℝ), (∀ j, 0 ≤ f j) → (∀ j, f j ≤ 1) →
      0 ≤ ∏ j : Fin m, f j ∧ ∏ j : Fin m, f j ≤ 1 := by
    intro m; induction m with
    | zero => intro f _ _; simp
    | succ m ih =>
      intro f hf0 hf1
      rw [Fin.prod_univ_castSucc]
      have ⟨h0, h1⟩ := ih (Fin.init f) (fun j => hf0 j.castSucc) (fun j => hf1 j.castSucc)
      dsimp only [Fin.init] at h0 h1
      exact ⟨mul_nonneg h0 (hf0 (Fin.last m)),
        le_trans (mul_le_mul h1 (hf1 (Fin.last m)) (hf0 (Fin.last m)) zero_le_one) (by norm_num)⟩
  intro n; induction n with
  | zero => intro a _ _; simp
  | succ n ih =>
    intro a ha0 ha1
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hprev := ih (Fin.init a) (fun j => ha0 j.castSucc) (fun j => ha1 j.castSucc)
    dsimp only [Fin.init] at hprev
    have hprod_le1 : ∏ j : Fin n, (1 - a j.castSucc) ≤ 1 :=
      (hprod_unit n (fun j => 1 - a j.castSucc) (fun j => by linarith [ha1 j.castSucc])
        (fun j => by linarith [ha0 j.castSucc])).2
    have ha_last0 := ha0 (Fin.last n)
    have ha_last1 := ha1 (Fin.last n)
    nlinarith

/-- Elementary strict product inequality on `Fin K` (`1 ≤ K`). -/
private lemma prod_lt_prod_fin_w274 : ∀ (n : ℕ), 1 ≤ n → ∀ (f g : Fin n → ℝ),
    (∀ j, 0 < f j) → (∀ j, f j < g j) → ∏ j : Fin n, f j < ∏ j : Fin n, g j := by
  intro n; induction n with
  | zero => intro h0; omega
  | succ n ih =>
    intro _ f g hf0 hfg
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    by_cases hn0 : n = 0
    · subst hn0; simpa using hfg (Fin.last 0)
    · have hprev := ih (by omega) (Fin.init f) (Fin.init g) (fun j => hf0 j.castSucc) (fun j => hfg j.castSucc)
      dsimp only [Fin.init] at hprev
      have hp0 : 0 < ∏ j : Fin n, f j.castSucc := Finset.prod_pos fun j _ => hf0 j.castSucc
      have hlast := hfg (Fin.last n)
      exact mul_lt_mul'' hprev hlast hp0.le (hf0 (Fin.last n)).le

/-- One-step `rgResidue` pushforward identity (reproved cleanly for general unbounded letters!). -/
private lemma rgResidue_push_w274 (g : ℕ) (u : Fin (g + 1) → ℕ) :
    (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g) * rgResidue (g + 1) u =
      3 * (((2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init u) g)⁻¹ *
        (Q_carry 3 g (Fin.init u) : ZMod (3 ^ (g + 1)))) + 1 := by
  have hu2 : IsUnit (2 : ZMod (3 ^ (g + 1))) :=
    (ZMod.isUnit_iff_coprime 2 (3 ^ (g + 1))).mpr ((by decide : Nat.Coprime 2 3).pow_right (g + 1))
  have hpref_init : prefSum u g = prefSum (Fin.init u) g := by
    unfold prefSum
    refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun i₁ _ i₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun i _ => ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by ext; rfl⟩)
      (fun _ _ => rfl)
  have hpref_full : prefSum u (g + 1) = prefSum (Fin.init u) g + u (Fin.last g) := by
    have hsplit : Finset.univ.filter (fun i : Fin (g + 1) => i.val < g + 1) =
        insert (Fin.last g) (Finset.univ.filter (fun i : Fin (g + 1) => i.val < g)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, Fin.val_last]
      have := i.isLt; omega
    have hnot : Fin.last g ∉ Finset.univ.filter (fun i : Fin (g + 1) => i.val < g) := by simp
    change ∑ i ∈ Finset.univ.filter (fun i : Fin (g + 1) => i.val < g + 1), u i = _
    rw [hsplit, Finset.sum_insert hnot, add_comm]
    exact congrArg (· + u (Fin.last g)) hpref_init
  have hQ_succ : Q_carry 3 (g + 1) u = 3 * Q_carry 3 g (Fin.init u) + 2 ^ prefSum (Fin.init u) g := by
    have hpi : ∀ j : Fin g, prefSum u j.val = prefSum (Fin.init u) j.val := fun j => by
      unfold prefSum
      refine Finset.sum_bij (fun i hi => ⟨i.val, lt_trans (Finset.mem_filter.mp hi).2 j.isLt⟩)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun i₁ _ i₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun i hi => ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, by ext; rfl⟩)
        (fun _ _ => rfl)
    unfold Q_carry
    rw [Fin.sum_univ_castSucc, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_castSucc, hpi j, show g + 1 - 1 - j.val = (g - 1 - j.val) + 1 by omega, pow_succ']; ring
    · simp [Fin.val_last, hpref_init]
  unfold rgResidue
  rw [hpref_full, hQ_succ]
  rw [pow_add (2 : ZMod (3 ^ (g + 1))) (prefSum (Fin.init u) g) (u (Fin.last g))]
  have hinv_mul : (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g) *
      ((2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init u) g * (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g))⁻¹ =
      ((2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init u) g)⁻¹ := by
    apply ((hu2.pow (prefSum (Fin.init u) g)).mul (hu2.pow (u (Fin.last g)))).mul_right_cancel
    calc _ = (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g) *
            (((2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init u) g * (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g))⁻¹ *
              ((2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init u) g * (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g))) := by ring
      _ = (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g) := by
            rw [ZMod.inv_mul_of_unit _ ((hu2.pow _).mul (hu2.pow _)), mul_one]
      _ = (((2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init u) g)⁻¹ *
            (2 : ZMod (3 ^ (g + 1))) ^ prefSum (Fin.init u) g) * (2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g) := by
            rw [ZMod.inv_mul_of_unit _ (hu2.pow _), one_mul]
      _ = _ := by ring
  rw [← mul_assoc ((2 : ZMod (3 ^ (g + 1))) ^ u (Fin.last g)), hinv_mul]
  push_cast
  rw [mul_add, ZMod.inv_mul_of_unit _ (hu2.pow _)]; ring

/-- Exact identity `rgResidue k (fun _ => 1) = -1` in `ZMod (3 ^ k)`. -/
private lemma rgResidue_all_ones_w274 (k : ℕ) :
    rgResidue k (fun _ : Fin k => 1) = -1 := by
  have hu2 : IsUnit ((2 : ZMod (3 ^ k)) ^ prefSum (fun _ : Fin k => 1) k) :=
    ((ZMod.isUnit_iff_coprime 2 (3 ^ k)).mpr ((by decide : Nat.Coprime 2 3).pow_right k)).pow _
  have hQ_ones : Q_carry 3 k (fun _ : Fin k => 1) + 2 ^ k = 3 ^ k := by
    have hpref : ∀ j : Fin k, prefSum (fun _ : Fin k => 1) j.val = j.val := fun j => by
      unfold prefSum
      have hcard : (Finset.univ.filter (fun i : Fin k => i.val < j.val)).card = (Finset.range j.val).card := by
        refine Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun a ha => ⟨⟨a, lt_trans (Finset.mem_range.mp ha) j.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
      rw [Finset.card_range] at hcard; simpa using hcard
    have hQ_rw : Q_carry 3 k (fun _ : Fin k => 1) = ∑ j : Fin k, 3 ^ (k - 1 - j.val) * 2 ^ j.val :=
      Finset.sum_congr rfl fun j _ => by rw [hpref j]
    rw [hQ_rw]
    clear hQ_rw hpref hu2
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      have h1 : ∀ j : Fin k, 3 ^ (k - j.val) * 2 ^ j.val = 3 * (3 ^ (k - 1 - j.val) * 2 ^ j.val) := fun j => by
        rw [show k - j.val = (k - 1 - j.val) + 1 by omega, pow_succ']; ring
      rw [Finset.sum_congr rfl (fun j _ => h1 j), ← Finset.mul_sum]
      rw [pow_succ', pow_succ']; omega
  have hpref_k : prefSum (fun _ : Fin k => 1) k = k := by
    unfold prefSum; simp
  apply hu2.mul_left_cancel
  unfold rgResidue
  rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu2, one_mul, hpref_k]
  have hcast := congrArg (fun n : ℕ => (n : ZMod (3 ^ k))) hQ_ones
  have h3z : (3 : ZMod (3 ^ k)) ^ k = 0 := by
    have : ((3 ^ k : ℕ) : ZMod (3 ^ k)) = 0 := ZMod.natCast_self (3 ^ k)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
  push_cast at hcast
  rw [h3z] at hcast
  linear_combination hcast

/-- **Pillar 2, Theorem 8 (`theorem_unbounded_rg_collision_wall_and_4letter_surjectivity`).**
Unbounded-Letter `r_g`-Collision Exponential Wall, 100% Inductive Surjectivity on `{1, 2, 3, 4}^g`,
and Exact Infinite Non-Equal Algebraic Collision Family (Wave 273C Theorem 3(1)–(2)):
1. **Unbounded-Letter `r_g`-Collision Wall:** For ANY primitive positive odd `3x + ε` cycle `(x, w)`
   (`K ≥ 2`, `ε ∈ {+1, -1}`, `x` injective, `x_j ≥ 3` odd) and ANY `s₁ ≠ s₂ : Fin K` with
   `rgResidue g (cyclicFactor _ w g s₁) = rgResidue g (cyclicFactor _ w g s₂)` (NO binary or equal-word
   assumption!): letting `x₁ = x ((s₁ + g) % K)`, `x₂ = x ((s₂ + g) % K)`,
   `x₁ ≠ x₂`, `2 * 3^g ∣ (x₂ - x₁ : ℤ)`, `2 * 3^g < max x₁ x₂`, AND
   `1 - Real.exp (-|S log 2 - K log 3|) < ((K : ℝ) / 6) * ((x_max : ℝ) / (x_min : ℝ)) * (3 : ℝ)^(-(g : ℝ))`!
2. **100% `{1, 2, 3, 4}^g` Surjectivity:** For EVERY `g ≥ 1` and EVERY `z : (ZMod (3 ^ g))ˣ`,
   `∃ u : Fin g → Fin 4, rgResidue g (fun i => (u i).val + 1) = z.val`!
3. **Infinite Non-Equal Collision Family:** For EVERY `g ≥ 2`, `u = (1^{g-2}, 2, 1)` and
   `v = (1^{g-1}, 3)` satisfy `u ≠ v`, `prefSum u g ≠ prefSum v g`, and
   `rgResidue g u = rgResidue g v`! -/
theorem theorem_unbounded_rg_collision_wall_and_4letter_surjectivity :
    (∀ (K g : ℕ) (ε : ℤ) (hK2 : 2 ≤ K), ε = 1 ∨ ε = -1 →
      ∀ (x w : Fin K → ℕ),
        (∀ j : Fin K, 3 ≤ x j) → (∀ j : Fin K, x j % 2 = 1) →
        Function.Injective x →
        (∀ j : Fin K, (2 : ℤ) ^ (w j) * (x ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩ : ℤ) =
          3 * (x j : ℤ) + ε) →
        ∀ (s₁ s₂ : Fin K), s₁ ≠ s₂ →
          rgResidue g (cyclicFactor (by omega : 0 < K) w g s₁) =
            rgResidue g (cyclicFactor (by omega : 0 < K) w g s₂) →
          let x₁ := x ⟨(s₁.val + g) % K, Nat.mod_lt _ (by omega)⟩
          let x₂ := x ⟨(s₂.val + g) % K, Nat.mod_lt _ (by omega)⟩
          let x_min := (Finset.univ.image x).min' ⟨x ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
          let x_max := (Finset.univ.image x).max' ⟨x ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
          let S := ∑ j : Fin K, w j
          x₁ ≠ x₂ ∧
          ((2 * 3 ^ g : ℕ) : ℤ) ∣ ((x₂ : ℤ) - (x₁ : ℤ)) ∧
          2 * 3 ^ g < max x₁ x₂ ∧
          1 - Real.exp (-|(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|) <
            ((K : ℝ) / 6) * ((x_max : ℝ) / (x_min : ℝ)) * (3 : ℝ) ^ (-(g : ℝ))) ∧
    (∀ (g : ℕ), 1 ≤ g → ∀ (z : (ZMod (3 ^ g))ˣ),
      ∃ u : Fin g → Fin 4, rgResidue g (fun i => (u i).val + 1) = z.val) ∧
    (∀ (g : ℕ), 2 ≤ g →
      let u : Fin g → ℕ := fun i => if i.val = g - 2 then 2 else 1
      let v : Fin g → ℕ := fun i => if i.val = g - 1 then 3 else 1
      u ≠ v ∧ prefSum u g ≠ prefSum v g ∧ rgResidue g u = rgResidue g v) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Unbounded-Letter `r_g`-Collision Exponential Wall!
    intro K g ε hK2 hε x w hx3 hx_odd hx_inj hcyc s₁ s₂ hs_ne hrg_eq
    have hK0 : 0 < K := by omega
    set idx₁ : Fin K := ⟨(s₁.val + g) % K, Nat.mod_lt _ hK0⟩
    set idx₂ : Fin K := ⟨(s₂.val + g) % K, Nat.mod_lt _ hK0⟩
    set x₁ := x idx₁
    set x₂ := x idx₂
    set x_min := (Finset.univ.image x).min' ⟨x ⟨0, hK0⟩, Finset.mem_image.mpr ⟨⟨0, hK0⟩, Finset.mem_univ _, rfl⟩⟩
    set x_max := (Finset.univ.image x).max' ⟨x ⟨0, hK0⟩, Finset.mem_image.mpr ⟨⟨0, hK0⟩, Finset.mem_univ _, rfl⟩⟩
    set S := ∑ j : Fin K, w j
    -- (a) `idx₁ ≠ idx₂`, hence `x₁ ≠ x₂`!
    have hidx_ne : idx₁ ≠ idx₂ := by
      intro heq
      have h1 : (s₁.val + g) % K = (s₂.val + g) % K := congrArg Fin.val heq
      have h2 : s₁.val % K = s₂.val % K := by
        have hstep := congrArg (fun a => (a + (K - g % K)) % K) h1
        rw [Nat.mod_add_mod, Nat.mod_add_mod] at hstep
        have ha : ∀ t : ℕ, (t + g + (K - g % K)) % K = t % K := fun t => by
          have hg : g = K * (g / K) + g % K := (Nat.div_add_mod g K).symm
          have hlt : g % K < K := Nat.mod_lt g hK0
          have hmul : K * (g / K + 1) = K * (g / K) + K := by ring
          have heq' : t + g + (K - g % K) = t + K * (g / K + 1) := by omega
          rw [heq', Nat.add_mul_mod_self_left]
        rwa [ha s₁.val, ha s₂.val] at hstep
      rw [Nat.mod_eq_of_lt s₁.isLt, Nat.mod_eq_of_lt s₂.isLt] at h2
      exact hs_ne (Fin.ext h2)
    have hx_ne : x₁ ≠ x₂ := fun h => hidx_ne (hx_inj h)
    -- (b) `(x_{s+g} : ZMod (3^g)) = ε * rgResidue g (cyclicFactor hK0 w g s)`!
    have hcong_rg : ∀ s : Fin K,
        (x ⟨(s.val + g) % K, Nat.mod_lt _ hK0⟩ : ZMod (3 ^ g)) =
          (ε : ZMod (3 ^ g)) * rgResidue g (cyclicFactor hK0 w g s) := by
      intro s
      have hiter := congrArg (fun a : ℤ => (a : ZMod (3 ^ g))) (cycle_g_step_iter_w274 hK0 ε x w hcyc s g)
      push_cast at hiter
      have h3z : (3 : ZMod (3 ^ g)) ^ g = 0 := by
        have : ((3 ^ g : ℕ) : ZMod (3 ^ g)) = 0 := ZMod.natCast_self (3 ^ g)
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
      rw [h3z, zero_mul, zero_add] at hiter
      have hu2 : IsUnit ((2 : ZMod (3 ^ g)) ^ prefSum (cyclicFactor hK0 w g s) g) :=
        ((ZMod.isUnit_iff_coprime 2 (3 ^ g)).mpr ((by decide : Nat.Coprime 2 3).pow_right g)).pow _
      apply hu2.mul_left_cancel
      unfold rgResidue
      rw [hiter, ← mul_assoc, mul_comm ((2 : ZMod (3 ^ g)) ^ _), mul_assoc, ← mul_assoc ((2 : ZMod (3 ^ g)) ^ _),
        ZMod.mul_inv_of_unit _ hu2, one_mul]
    have h3dvd : ((3 ^ g : ℕ) : ℤ) ∣ ((x₂ : ℤ) - (x₁ : ℤ)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast; rw [hcong_rg s₁, hcong_rg s₂, hrg_eq, sub_self]
    have h2dvd : (2 : ℤ) ∣ ((x₂ : ℤ) - (x₁ : ℤ)) := by
      have o1 := hx_odd idx₁; have o2 := hx_odd idx₂; omega
    have h23dvd : ((2 * 3 ^ g : ℕ) : ℤ) ∣ ((x₂ : ℤ) - (x₁ : ℤ)) := by
      have hcop : Nat.Coprime 2 (3 ^ g) := (by decide : Nat.Coprime 2 3).pow_right g
      have hnat : 2 * 3 ^ g ∣ ((x₂ : ℤ) - (x₁ : ℤ)).natAbs :=
        hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp (by simpa using h2dvd)) (Int.natCast_dvd.mp h3dvd)
      exact Int.natCast_dvd.mpr hnat
    have hmax_gt : 2 * 3 ^ g < max x₁ x₂ := by
      have hd_pos : 0 < ((x₂ : ℤ) - (x₁ : ℤ)).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hx_ne.symm))
      have hle : 2 * 3 ^ g ≤ ((x₂ : ℤ) - (x₁ : ℤ)).natAbs := Nat.le_of_dvd hd_pos (Int.natCast_dvd.mp h23dvd)
      have h1 : 3 ≤ x₁ := hx3 idx₁; have h2 : 3 ≤ x₂ := hx3 idx₂
      omega
    -- (c) Exact exponential wall `1 - exp(-Λ) < (K / 6) * (x_max / x_min) * 3^(-g)`!
    have hxmax_gt : 2 * 3 ^ g < x_max :=
      lt_of_lt_of_le hmax_gt (max_le
        (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨idx₁, Finset.mem_univ _, rfl⟩))
        (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨idx₂, Finset.mem_univ _, rfl⟩)))
    have hxmin_pos : (0 : ℝ) < (x_min : ℝ) := by
      have hmin_mem := Finset.min'_mem (Finset.univ.image x)
        ⟨x ⟨0, hK0⟩, Finset.mem_image.mpr ⟨⟨0, hK0⟩, Finset.mem_univ _, rfl⟩⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hmin_mem
      dsimp only [x_min]; rw [← hj₀]; exact_mod_cast (by have := hx3 j₀; omega : 0 < x j₀)
    have hprod_cyc : (2 : ℝ) ^ S * ∏ j : Fin K, (x j : ℝ) = ∏ j : Fin K, (3 * (x j : ℝ) + (ε : ℝ)) := by
      have hshift : ∏ j : Fin K, (x ⟨(j.val + 1) % K, Nat.mod_lt _ hK0⟩ : ℝ) = ∏ j : Fin K, (x j : ℝ) := by
        refine Fintype.prod_bijective (fun j : Fin K => (⟨(j.val + 1) % K, Nat.mod_lt _ hK0⟩ : Fin K)) ?_ _ _ (fun _ => rfl)
        refine (Finite.injective_iff_bijective).mp fun j₁ j₂ heq => ?_
        have h1 : (j₁.val + 1) % K = (j₂.val + 1) % K := congrArg Fin.val heq
        have h2 : j₁.val % K = j₂.val % K := by
          have := congrArg (fun a => (a + (K - 1)) % K) h1
          rw [Nat.mod_add_mod, Nat.mod_add_mod] at this
          have ha1 : j₁.val + 1 + (K - 1) = j₁.val + K := by omega
          have ha2 : j₂.val + 1 + (K - 1) = j₂.val + K := by omega
          rw [ha1, ha2, Nat.add_mod_right, Nat.add_mod_right] at this; exact this
        rw [Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at h2; exact Fin.ext h2
      have h2S : (2 : ℝ) ^ S = ∏ j : Fin K, (2 : ℝ) ^ (w j) := by
        dsimp only [S]; rw [Finset.prod_pow_eq_pow_sum]
      rw [← hshift, h2S, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by exact_mod_cast hcyc j
    have hprod_x_pos : (0 : ℝ) < ∏ j : Fin K, (x j : ℝ) :=
      Finset.prod_pos fun j _ => by exact_mod_cast (by have := hx3 j; omega : 0 < x j)
    have h1_sub_le : 1 - Real.exp (-|(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|) ≤
        (K : ℝ) / (3 * (x_min : ℝ)) := by
      rcases hε with rfl | rfl
      · have hratio : (3 : ℝ) ^ K / (2 : ℝ) ^ S = ∏ j : Fin K, (1 - 1 / (3 * (x j : ℝ) + 1)) := by
          have h1 : ∏ j : Fin K, (1 - 1 / (3 * (x j : ℝ) + 1)) =
              (∏ j : Fin K, (3 * (x j : ℝ))) / ∏ j : Fin K, (3 * (x j : ℝ) + 1) := by
            rw [← Finset.prod_div_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            have hx_pos : (0 : ℝ) < 3 * (x j : ℝ) + 1 := by positivity
            field_simp [hx_pos.ne']; ring
          have h3p : ∏ j : Fin K, (3 * (x j : ℝ)) = (3 : ℝ) ^ K * ∏ j : Fin K, (x j : ℝ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hcyc1 : ∏ j : Fin K, (3 * (x j : ℝ) + 1) = (2 : ℝ) ^ S * ∏ j : Fin K, (x j : ℝ) := by
            simpa using hprod_cyc.symm
          rw [h1, h3p, hcyc1]
          field_simp [hprod_x_pos.ne', (by positivity : (2 : ℝ) ^ S ≠ 0)]
        have h2gt3 : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by
          have hlt : ∏ j : Fin K, (3 * (x j : ℝ)) < ∏ j : Fin K, (3 * (x j : ℝ) + 1) :=
            prod_lt_prod_fin_w274 K (by omega) _ _
              (fun j => by
                have h3 : (3 : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hx3 j
                linarith)
              (fun j => by linarith)
          have h3p : ∏ j : Fin K, (3 * (x j : ℝ)) = (3 : ℝ) ^ K * ∏ j : Fin K, (x j : ℝ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hcyc1 : ∏ j : Fin K, (3 * (x j : ℝ) + 1) = (2 : ℝ) ^ S * ∏ j : Fin K, (x j : ℝ) := by
            simpa using hprod_cyc.symm
          rw [h3p, hcyc1] at hlt
          exact lt_of_mul_lt_mul_right hlt hprod_x_pos.le
        have hΛ_pos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
          have h := Real.log_lt_log (by positivity) h2gt3; rw [Real.log_pow, Real.log_pow] at h; linarith
        have hexp_eq : Real.exp (-|(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|) = (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
          rw [abs_of_pos hΛ_pos, show -((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) =
            Real.log ((3 : ℝ) ^ K / (2 : ℝ) ^ S) by rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; ring,
            Real.exp_log (by positivity)]
        rw [hexp_eq, hratio]
        have hps := one_sub_prod_le_sum_w274 K (fun j => 1 / (3 * (x j : ℝ) + 1))
          (fun j => by positivity)
          (fun j => by
            have h3 : (3 : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hx3 j
            exact (div_le_one (by linarith : (0 : ℝ) < 3 * (x j : ℝ) + 1)).mpr (by linarith))
        refine le_trans hps ?_
        calc ∑ j : Fin K, 1 / (3 * (x j : ℝ) + 1)
            ≤ ∑ _j : Fin K, (1 / (3 * (x_min : ℝ))) := Finset.sum_le_sum fun j _ => by
              have hle : (x_min : ℝ) ≤ (x j : ℝ) := by
                exact_mod_cast Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
              exact one_div_le_one_div_of_le (by positivity) (by linarith)
          _ = (K : ℝ) / (3 * (x_min : ℝ)) := by simp [div_eq_mul_inv]
      · have hratio : (2 : ℝ) ^ S / (3 : ℝ) ^ K = ∏ j : Fin K, (1 - 1 / (3 * (x j : ℝ))) := by
          have h1 : ∏ j : Fin K, (1 - 1 / (3 * (x j : ℝ))) =
              (∏ j : Fin K, (3 * (x j : ℝ) - 1)) / ∏ j : Fin K, (3 * (x j : ℝ)) := by
            rw [← Finset.prod_div_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            have hxj_pos : (0 : ℝ) < (x j : ℝ) := by exact_mod_cast (by have := hx3 j; omega : 0 < x j)
            field_simp [hxj_pos.ne']
          have h2 : ∏ j : Fin K, (3 * (x j : ℝ) - 1) = (2 : ℝ) ^ S * ∏ j : Fin K, (x j : ℝ) := by
            rw [hprod_cyc]; refine Finset.prod_congr rfl fun j _ => by push_cast; ring
          have h3p : ∏ j : Fin K, (3 * (x j : ℝ)) = (3 : ℝ) ^ K * ∏ j : Fin K, (x j : ℝ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [h1, h2, h3p]
          field_simp [hprod_x_pos.ne', (by positivity : (3 : ℝ) ^ K ≠ 0)]
        have h2lt3 : (2 : ℝ) ^ S < (3 : ℝ) ^ K := by
          have hlt : ∏ j : Fin K, (3 * (x j : ℝ) - 1) < ∏ j : Fin K, (3 * (x j : ℝ)) :=
            prod_lt_prod_fin_w274 K (by omega) _ _
              (fun j => by
                have h3 : (3 : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hx3 j
                linarith)
              (fun j => by linarith)
          have h2 : ∏ j : Fin K, (3 * (x j : ℝ) - 1) = (2 : ℝ) ^ S * ∏ j : Fin K, (x j : ℝ) := by
            rw [hprod_cyc]; refine Finset.prod_congr rfl fun j _ => by push_cast; ring
          have h3p : ∏ j : Fin K, (3 * (x j : ℝ)) = (3 : ℝ) ^ K * ∏ j : Fin K, (x j : ℝ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [h2, h3p] at hlt
          exact lt_of_mul_lt_mul_right hlt hprod_x_pos.le
        have hΛ_neg : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 < 0 := by
          have h := Real.log_lt_log (by positivity) h2lt3; rw [Real.log_pow, Real.log_pow] at h; linarith
        have hexp_eq : Real.exp (-|(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|) = (2 : ℝ) ^ S / (3 : ℝ) ^ K := by
          rw [abs_of_neg hΛ_neg, neg_neg, show (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 =
            Real.log ((2 : ℝ) ^ S / (3 : ℝ) ^ K) by rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow],
            Real.exp_log (by positivity)]
        rw [hexp_eq, hratio]
        have hps := one_sub_prod_le_sum_w274 K (fun j => 1 / (3 * (x j : ℝ)))
          (fun j => by positivity)
          (fun j => by
            have h3 : (3 : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hx3 j
            exact (div_le_one (by linarith : (0 : ℝ) < 3 * (x j : ℝ))).mpr (by linarith))
        refine le_trans hps ?_
        calc ∑ j : Fin K, 1 / (3 * (x j : ℝ))
            ≤ ∑ _j : Fin K, (1 / (3 * (x_min : ℝ))) := Finset.sum_le_sum fun j _ => by
              have hle : (x_min : ℝ) ≤ (x j : ℝ) := by
                exact_mod_cast Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
              exact one_div_le_one_div_of_le (by positivity) (by linarith)
          _ = (K : ℝ) / (3 * (x_min : ℝ)) := by simp [div_eq_mul_inv]
    have hwall : 1 - Real.exp (-|(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|) <
        ((K : ℝ) / 6) * ((x_max : ℝ) / (x_min : ℝ)) * (3 : ℝ) ^ (-(g : ℝ)) := by
      have hxmax_R : 2 * (3 : ℝ) ^ g < (x_max : ℝ) := by exact_mod_cast hxmax_gt
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK0
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have hlt : (K : ℝ) / (3 * (x_min : ℝ)) < ((K : ℝ) / 6) * ((x_max : ℝ) / (x_min : ℝ)) * ((3 : ℝ) ^ g)⁻¹ := by
        have h1 : (K : ℝ) / (3 * (x_min : ℝ)) = ((K : ℝ) / 6) * ((2 * (3 : ℝ) ^ g) / (x_min : ℝ)) * ((3 : ℝ) ^ g)⁻¹ := by
          field_simp [hxmin_pos.ne', (by positivity : (3 : ℝ) ^ g ≠ 0)]; ring
        rw [h1]
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hxmax_R hxmin_pos) (by positivity))
          (by positivity)
      exact lt_of_le_of_lt h1_sub_le hlt
    exact ⟨hx_ne, h23dvd, hmax_gt, hwall⟩
  · -- Part 2: 15-Line Inductive Surjectivity `rgResidue g : {1, 2, 3, 4}^g ↠ (ZMod (3^g))ˣ`!
    intro g hg
    induction g with
    | zero => omega
    | succ g ih =>
      by_cases hg0 : g = 0
      · subst hg0
        intro z
        have hz_cop : Nat.Coprime z.val.val 3 := (ZMod.isUnit_iff_coprime _ 3).mp (by simp)
        have hz_lt : z.val.val < 3 := ZMod.val_lt _
        have hz_cases : z.val.val = 1 ∨ z.val.val = 2 := by
          have : z.val.val ≠ 0 := fun h0 => by rw [h0] at hz_cop; exact absurd hz_cop (by decide)
          omega
        rcases hz_cases with h1 | h2
        · refine ⟨fun _ => ⟨1, by decide⟩, ?_⟩
          have hz_eq : z.val = 1 := by
            have := ZMod.natCast_zmod_val z.val; rw [h1, Nat.cast_one] at this; exact this.symm
          rw [hz_eq]
          have hstep := rgResidue_push_w274 0 (fun _ : Fin 1 => 2)
          have hQ0 : Q_carry 3 0 (Fin.init (fun _ : Fin 1 => 2)) = 0 := by unfold Q_carry; simp
          have h01 : (0 : ZMod (3 ^ (0 + 1))) + 1 = 1 := zero_add 1
          rw [hQ0, Nat.cast_zero, mul_zero, mul_zero, h01] at hstep
          have h4eq : (2 : ZMod (3 ^ (0 + 1))) ^ 2 = 1 := by decide
          change (2 : ZMod (3 ^ (0 + 1))) ^ 2 * rgResidue (0 + 1) (fun _ => 2) = 1 at hstep
          rw [h4eq, one_mul] at hstep; exact hstep
        · refine ⟨fun _ => ⟨0, by decide⟩, ?_⟩
          have hz_eq : z.val = 2 := by
            have := ZMod.natCast_zmod_val z.val; rw [h2, Nat.cast_ofNat] at this; exact this.symm
          rw [hz_eq]
          have hstep := rgResidue_push_w274 0 (fun _ : Fin 1 => 1)
          have hQ0 : Q_carry 3 0 (Fin.init (fun _ : Fin 1 => 1)) = 0 := by unfold Q_carry; simp
          have h01 : (0 : ZMod (3 ^ (0 + 1))) + 1 = 1 := zero_add 1
          rw [hQ0, Nat.cast_zero, mul_zero, mul_zero, h01] at hstep
          have hu2 : IsUnit (2 : ZMod (3 ^ (0 + 1))) := by decide
          apply hu2.mul_left_cancel
          have h22 : (2 : ZMod (3 ^ (0 + 1))) * 2 = 1 := by decide
          change (2 : ZMod (3 ^ (0 + 1))) ^ 1 * rgResidue (0 + 1) (fun _ => 1) = 1 at hstep
          have h21 : (2 : ZMod (3 ^ (0 + 1))) ^ 1 = 2 := pow_one 2
          rw [h21] at hstep; rw [h22]; exact hstep
      · intro z
        have hg1 : 1 ≤ g := by omega
        have h3_dvd : 3 ∣ 3 ^ (g + 1) := dvd_pow_self 3 (Nat.succ_ne_zero g)
        have hz_cop : Nat.Coprime z.val.val (3 ^ (g + 1)) :=
          (ZMod.isUnit_iff_coprime _ _).mp (by simp)
        have hz_mod3 : z.val.val % 3 = 1 ∨ z.val.val % 3 = 2 := by
          have hcop3 : Nat.Coprime z.val.val 3 := hz_cop.coprime_dvd_right h3_dvd
          have hne0 : z.val.val % 3 ≠ 0 := fun h0 => by
            have : 3 ∣ z.val.val := Nat.dvd_of_mod_eq_zero h0
            have := Nat.dvd_gcd this dvd_rfl; rw [hcop3.gcd_eq_one] at this; omega
          omega
        -- Choose `a ∈ {1, 2, 3, 4}` so `3 ∣ (2^a * z.val.val - 1)` AND `¬ (9 ∣ (2^a * z.val.val - 1))`!
        have hex_a : ∃ a : Fin 4,
            (2 ^ (a.val + 1) * z.val.val - 1) % 3 = 0 ∧
            ((2 ^ (a.val + 1) * z.val.val - 1) / 3) % 3 ≠ 0 := by
          have hz_pos : 1 ≤ z.val.val := by
            by_contra h0; have : z.val.val = 0 := by omega
            rw [this] at hz_mod3; norm_num at hz_mod3
          rcases hz_mod3 with hm1 | hm2
          · by_cases h1 : ((4 * z.val.val - 1) / 3) % 3 ≠ 0
            · exact ⟨⟨1, by decide⟩, by dsimp only; norm_num; omega, by dsimp only; norm_num; exact h1⟩
            · exact ⟨⟨3, by decide⟩, by dsimp only; norm_num; omega, by dsimp only; norm_num; omega⟩
          · by_cases h1 : ((2 * z.val.val - 1) / 3) % 3 ≠ 0
            · exact ⟨⟨0, by decide⟩, by dsimp only; norm_num; omega, by dsimp only; norm_num; exact h1⟩
            · exact ⟨⟨2, by decide⟩, by dsimp only; norm_num; omega, by dsimp only; norm_num; omega⟩
        obtain ⟨a, hdiv3, hndiv9⟩ := hex_a
        set yNat : ℕ := (2 ^ (a.val + 1) * z.val.val - 1) / 3
        have hy_cop : Nat.Coprime yNat (3 ^ g) := by
          apply Nat.Coprime.pow_right g
          rw [Nat.coprime_comm]
          exact Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr (fun hd => hndiv9 (Nat.mod_eq_zero_of_dvd hd))
        have hy_unit : IsUnit (yNat : ZMod (3 ^ g)) := (ZMod.isUnit_iff_coprime yNat (3 ^ g)).mpr hy_cop
        obtain ⟨u0, hu0⟩ := ih hg1 hy_unit.unit
        -- Extend `u0` by appending `a` at the end!
        let u : Fin (g + 1) → Fin 4 := Fin.snoc u0 a
        refine ⟨u, ?_⟩
        have hu_init : Fin.init (fun i => (u i).val + 1) = fun i => (u0 i).val + 1 := by
          funext i; dsimp only [Fin.init, u]; rw [Fin.snoc_castSucc]
        have hu_last : (u (Fin.last g)).val + 1 = a.val + 1 := by
          dsimp only [u]; rw [Fin.snoc_last]
        have hstep := rgResidue_push_w274 g (fun i => (u i).val + 1)
        rw [hu_init, hu_last] at hstep
        -- Cast `(((2 : ZMod (3^(g+1)))^A)⁻¹ * Q_carry 3 g u0)` down to `ZMod (3^g)` = `rgResidue g u0 = yNat`!
        set wBig : ZMod (3 ^ (g + 1)) :=
          ((2 : ZMod (3 ^ (g + 1))) ^ prefSum (fun i => (u0 i).val + 1) g)⁻¹ *
            (Q_carry 3 g (fun i => (u0 i).val + 1) : ZMod (3 ^ (g + 1)))
        have hcast_eq : ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ g)) (ZMod (3 ^ g)) wBig =
            (yNat : ZMod (3 ^ g)) := by
          have hu2g : IsUnit (2 : ZMod (3 ^ g)) :=
            (ZMod.isUnit_iff_coprime 2 (3 ^ g)).mpr ((by decide : Nat.Coprime 2 3).pow_right g)
          have hu2g1 : IsUnit (2 : ZMod (3 ^ (g + 1))) :=
            (ZMod.isUnit_iff_coprime 2 (3 ^ (g + 1))).mpr ((by decide : Nat.Coprime 2 3).pow_right (g + 1))
          have h1 : ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ g)) (ZMod (3 ^ g)) wBig =
              rgResidue g (fun i => (u0 i).val + 1) := by
            dsimp only [wBig]; rw [map_mul, map_natCast]; unfold rgResidue
            congr 1
            apply (hu2g.pow _).mul_left_cancel
            have hmul := congrArg (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ g)) (ZMod (3 ^ g)))
              (ZMod.mul_inv_of_unit _ (hu2g1.pow (prefSum (fun i => (u0 i).val + 1) g)))
            rw [map_mul, map_pow, map_ofNat, map_one] at hmul
            rw [hmul, ZMod.mul_inv_of_unit _ (hu2g.pow _)]
          rw [h1, hu0]; rfl
        have h3_mul_eq : (3 : ZMod (3 ^ (g + 1))) * wBig = (3 : ZMod (3 ^ (g + 1))) * (yNat : ZMod (3 ^ (g + 1))) := by
          have hdiff0 : ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ g)) (ZMod (3 ^ g)) (wBig - (yNat : ZMod (3 ^ (g + 1)))) = 0 := by
            rw [map_sub, map_natCast, hcast_eq, sub_self]
          have hdvd_3g : ((3 ^ g : ℕ) : ℤ) ∣ ((wBig.val : ℤ) - (yNat : ℤ)) := by
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
            have h1 := hdiff0
            rw [← ZMod.natCast_zmod_val wBig, map_sub, map_natCast, map_natCast] at h1
            push_cast; exact h1
          have hdvd_3g1 : ((3 ^ (g + 1) : ℕ) : ℤ) ∣ (3 * ((wBig.val : ℤ) - (yNat : ℤ))) := by
            have h3g : ((3 ^ (g + 1) : ℕ) : ℤ) = 3 * ((3 ^ g : ℕ) : ℤ) := by rw [pow_succ']; push_cast; ring
            rw [h3g]; exact mul_dvd_mul_left 3 hdvd_3g
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_3g1
          push_cast at h0; rw [ZMod.natCast_zmod_val] at h0
          linear_combination h0
        have h3y_add1 : (3 : ZMod (3 ^ (g + 1))) * (yNat : ZMod (3 ^ (g + 1))) + 1 =
            (2 : ZMod (3 ^ (g + 1))) ^ (a.val + 1) * z.val := by
          have hz_pos : 1 ≤ z.val.val := by
            by_contra h0; have : z.val.val = 0 := by omega
            rw [this] at hz_mod3; norm_num at hz_mod3
          have hnat : 3 * yNat + 1 = 2 ^ (a.val + 1) * z.val.val := by
            have h1 : 1 ≤ 2 ^ (a.val + 1) * z.val.val :=
              Nat.mul_pos (by positivity) (by omega)
            dsimp only [yNat]; omega
          have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (g + 1)))) hnat
          push_cast at hc; rwa [ZMod.natCast_zmod_val] at hc
        have hu2a : IsUnit ((2 : ZMod (3 ^ (g + 1))) ^ (a.val + 1)) :=
          ((ZMod.isUnit_iff_coprime 2 (3 ^ (g + 1))).mpr ((by decide : Nat.Coprime 2 3).pow_right (g + 1))).pow _
        apply hu2a.mul_left_cancel
        rw [hstep, h3_mul_eq, h3y_add1]
  · -- Part 3: Infinite Algebraic Non-Equal Collision Family `rgResidue g (1^{g-2}, 2, 1) = rgResidue g (1^{g-1}, 3)`!
    intro g hg2
    let u : Fin g → ℕ := fun i => if i.val = g - 2 then 2 else 1
    let v : Fin g → ℕ := fun i => if i.val = g - 1 then 3 else 1
    have huv_ne : u ≠ v := by
      intro h; have h1 := congrFun h ⟨g - 1, by omega⟩
      dsimp only [u, v] at h1; simp only [show g - 1 ≠ g - 2 by omega, ↓reduceIte] at h1; omega
    have hpref_u : prefSum u g = g + 1 := by
      unfold prefSum
      have hfilt : Finset.univ.filter (fun i : Fin g => i.val < g) = Finset.univ := by ext i; simp
      rw [hfilt]
      have hpt : ∀ i : Fin g, u i = 1 + (if i = ⟨g - 2, by omega⟩ then 1 else 0) := fun i => by
        dsimp only [u]; by_cases h1 : i.val = g - 2
        · have h2 : i = ⟨g - 2, by omega⟩ := Fin.ext h1; simp only [h2, ↓reduceIte]
        · have h2 : i ≠ ⟨g - 2, by omega⟩ := fun h => h1 (congrArg Fin.val h); simp only [h1, h2, ↓reduceIte]
      rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib]
      simp
    have hpref_v : prefSum v g = g + 2 := by
      unfold prefSum
      have hfilt : Finset.univ.filter (fun i : Fin g => i.val < g) = Finset.univ := by ext i; simp
      rw [hfilt]
      have hpt : ∀ i : Fin g, v i = 1 + (if i = ⟨g - 1, by omega⟩ then 2 else 0) := fun i => by
        dsimp only [v]; by_cases h1 : i.val = g - 1
        · have h2 : i = ⟨g - 1, by omega⟩ := Fin.ext h1; simp only [h2, ↓reduceIte]
        · have h2 : i ≠ ⟨g - 1, by omega⟩ := fun h => h1 (congrArg Fin.val h); simp only [h1, h2, ↓reduceIte]
      rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib]
      simp
    have hrg_eq : rgResidue g u = rgResidue g v := by
      -- Use `rgResidue_push_w274` directly on `m + 2 = g` (`m = g - 2`)!
      have h4_eq : ∀ m : ℕ,
          let u' : Fin (m + 2) → ℕ := fun i => if i.val = m then 2 else 1
          let v' : Fin (m + 2) → ℕ := fun i => if i.val = m + 1 then 3 else 1
          rgResidue (m + 2) u' = rgResidue (m + 2) v' := by
        intro m u' v'
        have hu2 : IsUnit (2 : ZMod (3 ^ (m + 2))) :=
          (ZMod.isUnit_iff_coprime 2 (3 ^ (m + 2))).mpr ((by decide : Nat.Coprime 2 3).pow_right (m + 2))
        -- Cast helper: for any `k`, `3 * (((2 : ZMod (3^(k+1)))^A)⁻¹ * Q_carry 3 k w)` depends ONLY on `rgResidue k w`!
        have hlift : ∀ (k : ℕ) (w : Fin k → ℕ) (c : ℤ),
            rgResidue k w = (c : ZMod (3 ^ k)) →
            (3 : ZMod (3 ^ (k + 1))) *
              (((2 : ZMod (3 ^ (k + 1))) ^ prefSum w k)⁻¹ * (Q_carry 3 k w : ZMod (3 ^ (k + 1)))) =
            (3 : ZMod (3 ^ (k + 1))) * (c : ZMod (3 ^ (k + 1))) := by
          intro k w c hrg
          set wb : ZMod (3 ^ (k + 1)) := ((2 : ZMod (3 ^ (k + 1))) ^ prefSum w k)⁻¹ * (Q_carry 3 k w : ZMod (3 ^ (k + 1)))
          have hu2k : IsUnit (2 : ZMod (3 ^ k)) :=
            (ZMod.isUnit_iff_coprime 2 (3 ^ k)).mpr ((by decide : Nat.Coprime 2 3).pow_right k)
          have hu2k1 : IsUnit (2 : ZMod (3 ^ (k + 1))) :=
            (ZMod.isUnit_iff_coprime 2 (3 ^ (k + 1))).mpr ((by decide : Nat.Coprime 2 3).pow_right (k + 1))
          have hcast : ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) wb = rgResidue k w := by
            dsimp only [wb]; rw [map_mul, map_natCast]; unfold rgResidue; congr 1
            apply (hu2k.pow _).mul_left_cancel
            have hm := congrArg (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)))
              (ZMod.mul_inv_of_unit _ (hu2k1.pow (prefSum w k)))
            rw [map_mul, map_pow, map_ofNat, map_one] at hm
            rw [hm, ZMod.mul_inv_of_unit _ (hu2k.pow _)]
          have hdiff0 : ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) (wb - (c : ZMod (3 ^ (k + 1)))) = 0 := by
            rw [map_sub, map_intCast, hcast, hrg, sub_self]
          have hdvd : ((3 ^ k : ℕ) : ℤ) ∣ ((wb.val : ℤ) - c) := by
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
            have h1 := hdiff0
            rw [← ZMod.natCast_zmod_val wb, map_sub, map_natCast, map_intCast] at h1
            push_cast; exact h1
          have hdvd1 : ((3 ^ (k + 1) : ℕ) : ℤ) ∣ (3 * ((wb.val : ℤ) - c)) := by
            have h3k : ((3 ^ (k + 1) : ℕ) : ℤ) = 3 * ((3 ^ k : ℕ) : ℤ) := by rw [pow_succ']; push_cast; ring
            rw [h3k]; exact mul_dvd_mul_left 3 hdvd
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd1
          push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; linear_combination h0
        -- Evaluate `v'`: `Fin.init v' = 1^{m+1}`, `v' (last) = 3` ⇒ `8 * rg v' = 3 * (-1) + 1 = -2`, so `4 * rg v' = -1`!
        have hv_init : Fin.init v' = fun _ : Fin (m + 1) => 1 := by
          funext i; dsimp only [Fin.init, v']; simp [show i.val ≠ m + 1 by omega]
        have hv_step := rgResidue_push_w274 (m + 1) v'
        have hv_last : v' (Fin.last (m + 1)) = 3 := by dsimp only [v']; simp
        rw [hv_init, hv_last, hlift (m + 1) (fun _ => 1) (-1) (by simpa using rgResidue_all_ones_w274 (m + 1))] at hv_step
        have h4v : (4 : ZMod (3 ^ (m + 2))) * rgResidue (m + 2) v' = -1 := by
          apply hu2.mul_left_cancel
          have : (2 : ZMod (3 ^ (m + 2))) ^ 3 = 2 * 4 := by norm_num
          rw [this, mul_assoc] at hv_step
          push_cast at hv_step
          linear_combination hv_step
        -- Evaluate `u'`: first `Fin.init u' = (1^m, 2)` ⇒ `4 * rg (Fin.init u') = -2` ⇒ `2 * rg (Fin.init u') = -1`!
        have hu1_init : Fin.init (Fin.init u') = fun _ : Fin m => 1 := by
          funext i; dsimp only [Fin.init, u']; simp [show i.val ≠ m by omega]
        have hu1_last : (Fin.init u') (Fin.last m) = 2 := by dsimp only [Fin.init, u']; simp
        have hu1_step := rgResidue_push_w274 m (Fin.init u')
        rw [hu1_init, hu1_last, hlift m (fun _ => 1) (-1) (by simpa using rgResidue_all_ones_w274 m)] at hu1_step
        have hu2_m1 : IsUnit (2 : ZMod (3 ^ (m + 1))) :=
          (ZMod.isUnit_iff_coprime 2 (3 ^ (m + 1))).mpr ((by decide : Nat.Coprime 2 3).pow_right (m + 1))
        have h2u1 : (2 : ZMod (3 ^ (m + 1))) * rgResidue (m + 1) (Fin.init u') = -1 := by
          apply hu2_m1.mul_left_cancel
          have : (2 : ZMod (3 ^ (m + 1))) ^ 2 = 2 * 2 := by norm_num
          rw [this, mul_assoc] at hu1_step; push_cast at hu1_step; linear_combination hu1_step
        -- Now push `u'` one more step (`u' (last) = 1`): `2 * rg u' = 3 * rg (Fin.init u') + 1`, multiply by `2`: `4 * rg u' = 3 * (-1) + 2 = -1`!
        have hu_last : u' (Fin.last (m + 1)) = 1 := by
          dsimp only [u']; simp
        have hu_step := rgResidue_push_w274 (m + 1) u'
        rw [hu_last, pow_one] at hu_step
        set wb : ZMod (3 ^ (m + 2)) :=
          ((2 : ZMod (3 ^ (m + 2))) ^ prefSum (Fin.init u') (m + 1))⁻¹ *
            (Q_carry 3 (m + 1) (Fin.init u') : ZMod (3 ^ (m + 2)))
        have h3_2wb : (3 : ZMod (3 ^ (m + 2))) * (2 * wb) = (3 : ZMod (3 ^ (m + 2))) * (-1) := by
          have hcast : ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ (m + 1))) (ZMod (3 ^ (m + 1))) (2 * wb) = -1 := by
            rw [map_mul, map_ofNat]
            have h1 : ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ (m + 1))) (ZMod (3 ^ (m + 1))) wb =
                rgResidue (m + 1) (Fin.init u') := by
              dsimp only [wb]; rw [map_mul, map_natCast]; unfold rgResidue; congr 1
              apply (hu2_m1.pow _).mul_left_cancel
              have hm := congrArg (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ (m + 1))) (ZMod (3 ^ (m + 1))))
                (ZMod.mul_inv_of_unit _ (hu2.pow (prefSum (Fin.init u') (m + 1))))
              rw [map_mul, map_pow, map_ofNat, map_one] at hm
              rw [hm, ZMod.mul_inv_of_unit _ (hu2_m1.pow _)]
            rw [h1, h2u1]
          have hdiff0 : ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ (m + 1))) (ZMod (3 ^ (m + 1))) (2 * wb + 1) = 0 := by
            rw [map_add, map_one, hcast, neg_add_cancel]
          have hdvd : ((3 ^ (m + 1) : ℕ) : ℤ) ∣ (((2 * wb).val : ℤ) + 1) := by
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
            have h1 := hdiff0
            rw [← ZMod.natCast_zmod_val (2 * wb), map_add, map_natCast, map_one] at h1
            push_cast; exact h1
          have hdvd1 : ((3 ^ (m + 2) : ℕ) : ℤ) ∣ (3 * (((2 * wb).val : ℤ) + 1)) := by
            have h3m : ((3 ^ (m + 2) : ℕ) : ℤ) = 3 * ((3 ^ (m + 1) : ℕ) : ℤ) := by rw [pow_succ']; push_cast; ring
            rw [h3m]; exact mul_dvd_mul_left 3 hdvd
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd1
          push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; linear_combination h0
        have h4u : (4 : ZMod (3 ^ (m + 2))) * rgResidue (m + 2) u' = -1 := by
          linear_combination 2 * hu_step + h3_2wb
        have hu4 : IsUnit (4 : ZMod (3 ^ (m + 2))) := by
          have : (4 : ZMod (3 ^ (m + 2))) = 2 * 2 := by norm_num
          rw [this]; exact hu2.mul hu2
        exact hu4.mul_left_cancel (h4u.trans h4v.symm)
      -- Transfer from `m = g - 2` (`m + 2 = g`)!
      obtain ⟨m, rfl⟩ : ∃ m, g = m + 2 := ⟨g - 2, by omega⟩
      exact h4_eq m
    exact ⟨huv_ne, by rw [hpref_u, hpref_v]; omega, hrg_eq⟩

end Pillar2UniversalAllArcMCircuitAndRG

/-! ============================================================================================
# PILLAR 3: UNCONDITIONAL 2-STEP `SOL` ENTROPY BRIDGE & `α`-SHIFTED PEAK–BULK IDENTITY
# (Wave 273D Theorems 1B & 2A)
============================================================================================ -/

section Pillar3SOLTwoStepBridgeAndAlphaShift

open Collatz.Wave270
open Collatz.Wave271
open Collatz.Wave272
open Collatz.Wave273

/-- Elementary concavity inequality: `binEntropy (x / 2) ≥ Real.log 2 * x` for ALL `x ∈ [0, 1]`. -/
private lemma binEntropy_half_ge_log2_mul_w274 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.log 2 * x ≤ binEntropy (x / 2) := by
  let g : ℝ → ℝ := fun t => binEntropy (t / 2) - Real.log 2 * t
  have hg0 : g 0 = 0 := by unfold g binEntropy; simp
  have hg1 : g 1 = 0 := by
    unfold g binEntropy
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, one_div, Real.log_inv]; ring
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    have h1 : Continuous (fun t : ℝ => -(t / 2 * Real.log (t / 2))) :=
      (Real.continuous_mul_log.comp (continuous_id.div_const 2)).neg
    have h2 : Continuous (fun t : ℝ => (1 - t / 2) * Real.log (1 - t / 2)) :=
      Real.continuous_mul_log.comp (continuous_const.sub (continuous_id.div_const 2))
    have h3 : Continuous g := by
      show Continuous (fun t => -(t / 2 * Real.log (t / 2)) - (1 - t / 2) * Real.log (1 - t / 2) - Real.log 2 * t)
      exact (h1.sub h2).sub (continuous_const.mul continuous_id)
    exact h3.continuousOn
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g ((1 / 2 : ℝ) * Real.log ((2 - t) / (4 * t))) t := by
    intro t ⟨ht0, ht1⟩
    have ht_half : t / 2 ≠ 0 := by linarith
    have h1_sub : 1 - t / 2 ≠ 0 := by linarith
    have hd_half : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    have hd_sub : HasDerivAt (fun s : ℝ => 1 - s / 2) (-(1 / 2)) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hd_half
    have hd1 : HasDerivAt (fun s : ℝ => -((s / 2) * Real.log (s / 2)))
        (-((1 / 2) * Real.log (t / 2) + (t / 2) * ((1 / 2) / (t / 2)))) t :=
      (hd_half.fun_mul (hd_half.log ht_half)).fun_neg
    have hd2 : HasDerivAt (fun s : ℝ => (1 - s / 2) * Real.log (1 - s / 2))
        ((-(1 / 2)) * Real.log (1 - t / 2) + (1 - t / 2) * ((-(1 / 2)) / (1 - t / 2))) t :=
      hd_sub.fun_mul (hd_sub.log h1_sub)
    have hd3 : HasDerivAt (fun s : ℝ => Real.log 2 * s) (Real.log 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.log 2)
    have htot : HasDerivAt g
        (-((1 / 2) * Real.log (t / 2) + (t / 2) * ((1 / 2) / (t / 2))) -
          ((-(1 / 2)) * Real.log (1 - t / 2) + (1 - t / 2) * ((-(1 / 2)) / (1 - t / 2))) - Real.log 2) t :=
      (hd1.fun_sub hd2).fun_sub hd3
    convert htot using 1
    have hlog_eq : Real.log ((2 - t) / (4 * t)) = Real.log (1 - t / 2) - Real.log (t / 2) - 2 * Real.log 2 := by
      have harg : (2 - t) / (4 * t) = (1 - t / 2) / ((t / 2) * (2 ^ 2)) := by
        field_simp [ht0.ne']; ring
      rw [harg, Real.log_div (by linarith) (by positivity), Real.log_mul (by positivity) (by norm_num),
        Real.log_pow]; push_cast; ring
    rw [hlog_eq]
    have h2t : 2 - t ≠ 0 := by linarith
    field_simp [ht0.ne', ht_half, h1_sub, h2t]; ring
  -- `g' ≥ 0` on `(0, 2 / 5]` and `g' ≤ 0` on `[2 / 5, 1)`!
  by_cases hx25 : x ≤ 2 / 5
  · have hmono : MonotoneOn g (Set.Icc 0 (2 / 5)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 / 5))
        (hcont.mono (Set.Icc_subset_Icc_right (by norm_num)))
        (fun t ht => by
          have ⟨ht0, ht25⟩ : 0 < t ∧ t < 2 / 5 := by rw [interior_Icc] at ht; exact ht
          exact (hderiv t ⟨ht0, lt_trans ht25 (by norm_num)⟩).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ⟨ht0, ht25⟩ : 0 < t ∧ t < 2 / 5 := by rw [interior_Icc] at ht; exact ht
      rw [(hderiv t ⟨ht0, lt_trans ht25 (by norm_num)⟩).deriv]
      refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
      rw [one_le_div (by positivity)]; linarith
    have := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx25⟩ hx0
    rw [hg0] at this; dsimp only [g] at this; linarith
  · push Not at hx25
    have hanti : AntitoneOn g (Set.Icc (2 / 5) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (2 / 5) 1)
        (hcont.mono (Set.Icc_subset_Icc_left (by norm_num)))
        (fun t ht => by
          have ⟨ht25, ht1⟩ : 2 / 5 < t ∧ t < 1 := by rw [interior_Icc] at ht; exact ht
          exact (hderiv t ⟨lt_trans (by norm_num) ht25, ht1⟩).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ⟨ht25, ht1⟩ : 2 / 5 < t ∧ t < 1 := by rw [interior_Icc] at ht; exact ht
      rw [(hderiv t ⟨lt_trans (by norm_num) ht25, ht1⟩).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos (div_nonneg (by linarith) (by positivity)) ?_)
      rw [div_le_one (by positivity)]; linarith
    have := hanti ⟨hx25.le, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1
    rw [hg1] at this; dsimp only [g] at this; linarith

private lemma solPhi_eq_log2_sub_binEntropy_w274 {r : ℝ} (hr1 : -1 ≤ r) (hr2 : r ≤ 1) :
    Real.log 2 - solPhi r = binEntropy ((1 - |r|) / 2) := by
  have heven : solPhi r = solPhi |r| := by
    unfold solPhi
    rcases le_or_gt 0 r with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]; ring_nf
  rw [heven]; unfold solPhi binEntropy
  have ha : 0 ≤ 1 + |r| := by linarith [abs_nonneg r]
  have hb : 0 ≤ 1 - |r| := by linarith [abs_le.mpr ⟨hr1, hr2⟩]
  have h1 : 1 - (1 - |r|) / 2 = (1 + |r|) / 2 := by ring
  rw [h1]
  by_cases h0 : 1 - |r| = 0
  · have h2 : 1 + |r| = 2 := by linarith
    rw [h0, h2]; norm_num
  · have hb_pos : 0 < 1 - |r| := lt_of_le_of_ne hb (Ne.symm h0)
    have ha_pos : 0 < 1 + |r| := by linarith [abs_nonneg r]
    rw [Real.log_div hb_pos.ne' (by norm_num), Real.log_div ha_pos.ne' (by norm_num)]; ring

private lemma binEntropy_nonneg_w274 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropy p := by
  unfold binEntropy
  have h1 : p * Real.log p ≤ 0 := by
    by_cases h0 : p = 0
    · simp [h0]
    · exact mul_nonpos_of_nonneg_of_nonpos hp0 (Real.log_nonpos hp0 hp1)
  have h2 : (1 - p) * Real.log (1 - p) ≤ 0 := by
    by_cases h1' : p = 1
    · simp [h1']
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
  linarith

/-- **Pillar 3, Theorem 9 (`theorem_sol_unconditional_two_step_entropy_bridge`).**
Unconditional 2-Step `3`-Adic Phase-Mismatch Entropy Bridge on `SOL` (Wave 273D Theorem 2A):
For EVERY `L ≥ 2` and EVERY dyadic grid resolution `N₀ ≥ L`:
`(L : ℝ) * Real.log 2 - solEntropyGrid (N₀ + L) L ≥ (Real.log 2 / 18) * ∑ k ∈ Finset.range (L - 1), E_spine[ph2 k]`! -/
theorem theorem_sol_unconditional_two_step_entropy_bridge
    (L N₀ : ℕ) (hL : 2 ≤ L) (hN0 : L ≤ N₀) :
    (L : ℝ) * Real.log 2 - solEntropyGrid (N₀ + L) L ≥
      (Real.log 2 / 18 : ℝ) * ∑ k ∈ Finset.range (L - 1),
        solSpineExpect (N₀ + k) k (fun ψ =>
          let p : Fin (k + 1) → ℝ := fun s => Complex.normSq (solVec k ψ s) / solDensity k ψ
          let b_dom : ℕ := if 0 ≤ solDriftR k ψ then 0 else 1
          let α : ℝ := (ψ - (b_dom : ℝ)) / 4
          min
            (∑ s : Fin (k + 1), p s * (4 * (Real.sin (Real.pi * ((3 : ℝ) ^ s.val * α))) ^ 2))
            (∑ s : Fin (k + 1), p s * (4 * (Real.sin (Real.pi * ((3 : ℝ) ^ s.val * α + 1 / 2))) ^ 2))) := by
  let ΔD (k : ℕ) : ℝ :=
    solSpineExpect (N₀ + k) k (fun ψ => binEntropy ((1 - |solDriftR k ψ|) / 2))
  have hΔD_nn : ∀ k : ℕ, 0 ≤ ΔD k := fun k => by
    dsimp only [ΔD]; unfold solSpineExpect
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
    set ψ := (j.val : ℝ) / (2 ^ (N₀ + k) : ℝ)
    have hstep := (theorem_sol_binary_martingale_and_fourier_proj k).1 ψ
    have hdens_nn : 0 ≤ solDensity k ψ := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hr_abs : |solDriftR k ψ| ≤ 1 := abs_le.mpr ⟨hstep.2.2.1, hstep.2.2.2.1⟩
    exact mul_nonneg hdens_nn (binEntropy_nonneg_w274 (by linarith) (by linarith [abs_nonneg (solDriftR k ψ)]))
  -- Step 1: Exact telescoping `D_L = ∑_{k < L} ΔD k`!
  have htel : (L : ℝ) * Real.log 2 - solEntropyGrid (N₀ + L) L = ∑ k ∈ Finset.range L, ΔD k := by
    have hE0 : solEntropyGrid N₀ 0 = 0 := by unfold solEntropyGrid solDensity solVec; simp
    have hstep_ent : ∀ k : ℕ, k < L →
        Real.log 2 - (solEntropyGrid (N₀ + k + 1) (k + 1) - solEntropyGrid (N₀ + k) k) = ΔD k := by
      intro k hk
      have hinc := (theorem_sol_binary_martingale_and_fourier_proj k).2.2 (N₀ + k)
      have hnorm := (theorem_sol_spine_parseval_variance_and_tail_bound.1 (N₀ + k) k (by omega)).1
      rw [hinc]
      have h1 : Real.log 2 = solSpineExpect (N₀ + k) k (fun _ => Real.log 2) := by
        unfold solSpineExpect at hnorm ⊢
        have : (1 / (2 ^ (N₀ + k) : ℝ)) * ∑ j : Fin (2 ^ (N₀ + k)),
              solDensity k ((j.val : ℝ) / (2 ^ (N₀ + k) : ℝ)) * Real.log 2 =
            Real.log 2 * ((1 / (2 ^ (N₀ + k) : ℝ)) * ∑ j : Fin (2 ^ (N₀ + k)),
              solDensity k ((j.val : ℝ) / (2 ^ (N₀ + k) : ℝ)) * 1) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [this, hnorm, mul_one]
      rw [h1]; dsimp only [ΔD]; unfold solSpineExpect
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      set ψ := (j.val : ℝ) / (2 ^ (N₀ + k) : ℝ)
      obtain ⟨_, _, hr1, hr2, _⟩ := (theorem_sol_binary_martingale_and_fourier_proj k).1 ψ
      rw [← mul_sub, solPhi_eq_log2_sub_binEntropy_w274 hr1 hr2]
    have hsum_sub : ∀ n : ℕ, ∑ k ∈ Finset.range n, (solEntropyGrid (N₀ + k + 1) (k + 1) - solEntropyGrid (N₀ + k) k) =
        solEntropyGrid (N₀ + n) n - solEntropyGrid N₀ 0 := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    calc (L : ℝ) * Real.log 2 - solEntropyGrid (N₀ + L) L
        = ∑ _k ∈ Finset.range L, Real.log 2 -
            ∑ k ∈ Finset.range L, (solEntropyGrid (N₀ + k + 1) (k + 1) - solEntropyGrid (N₀ + k) k) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_sub L, hE0, sub_zero]
      _ = ∑ k ∈ Finset.range L, (Real.log 2 - (solEntropyGrid (N₀ + k + 1) (k + 1) - solEntropyGrid (N₀ + k) k)) :=
          (Finset.sum_sub_distrib ..).symm
      _ = ∑ k ∈ Finset.range L, ΔD k := Finset.sum_congr rfl fun k hk => hstep_ent k (Finset.mem_range.mp hk)
  -- Step 2: For every `k`, `ΔD k ≥ Real.log 2 * E[δ₀]` AND `2 * ΔD (k + 1) ≥ Real.log 2 * E[δ₁]`!
  have h1step : ∀ k : ℕ,
      ΔD k ≥ Real.log 2 * solSpineExpect (N₀ + k) k (fun ψ => 1 - |solDriftR k ψ|) := by
    intro k
    dsimp only [ΔD]; unfold solSpineExpect
    rw [← mul_assoc, mul_comm (Real.log 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 1 / (2 ^ (N₀ + k) : ℝ))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp only
    set ψ := (j.val : ℝ) / (2 ^ (N₀ + k) : ℝ)
    have hstep := (theorem_sol_binary_martingale_and_fourier_proj k).1 ψ
    have hdens_nn : 0 ≤ solDensity k ψ := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hr_abs : |solDriftR k ψ| ≤ 1 := abs_le.mpr ⟨hstep.2.2.1, hstep.2.2.2.1⟩
    have hconc := binEntropy_half_ge_log2_mul_w274 (x := 1 - |solDriftR k ψ|)
      (by linarith [hr_abs]) (by linarith [abs_nonneg (solDriftR k ψ)])
    calc Real.log 2 * (solDensity k ψ * (1 - |solDriftR k ψ|))
        = solDensity k ψ * (Real.log 2 * (1 - |solDriftR k ψ|)) := by ring
      _ ≤ solDensity k ψ * binEntropy ((1 - |solDriftR k ψ|) / 2) := mul_le_mul_of_nonneg_left hconc hdens_nn
  have h2step : ∀ k : ℕ,
      2 * ΔD (k + 1) ≥ Real.log 2 * solSpineExpect (N₀ + k) k (fun ψ =>
        let b_dom : ℕ := if 0 ≤ solDriftR k ψ then 0 else 1
        1 - |solDriftR (k + 1) ((ψ + (b_dom : ℝ)) / 2)|) := by
    intro k
    set N := N₀ + k
    -- Rewrite `2 * ΔD (k + 1)` by pairing children `j` (`ψ / 2`) and `j + 2^N` (`(ψ + 1) / 2`) on `Fin (2^(N + 1))`!
    have hpair : 2 * ΔD (k + 1) =
        (1 / (2 ^ N : ℝ)) * ∑ j : Fin (2 ^ N),
          (solDensity (k + 1) (((j.val : ℝ) / (2 ^ N : ℝ)) / 2) *
              binEntropy ((1 - |solDriftR (k + 1) (((j.val : ℝ) / (2 ^ N : ℝ)) / 2)|) / 2) +
           solDensity (k + 1) (((j.val : ℝ) / (2 ^ N : ℝ) + 1) / 2) *
              binEntropy ((1 - |solDriftR (k + 1) (((j.val : ℝ) / (2 ^ N : ℝ) + 1) / 2)|) / 2)) := by
      dsimp only [ΔD]; unfold solSpineExpect
      have hN1 : N₀ + (k + 1) = N + 1 := by dsimp [N]; omega
      rw [hN1]
      have h2N : (2 ^ (N + 1) : ℝ) = 2 * (2 ^ N : ℝ) := by rw [pow_succ']
      have hfac : 2 * (1 / (2 ^ (N + 1) : ℝ)) = 1 / (2 ^ N : ℝ) := by
        rw [h2N]; field_simp [(by positivity : (2 ^ N : ℝ) ≠ 0)]
      rw [← mul_assoc, hfac]; congr 1
      -- Split `Fin (2 ^ (N + 1))` into `< 2^N` and `≥ 2^N`!
      have hpowN : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ']
      have hsum_split : ∀ F : Fin (2 ^ (N + 1)) → ℝ,
          ∑ j : Fin (2 ^ (N + 1)), F j =
          ∑ j : Fin (2 ^ N), (F ⟨j.val, by have := j.isLt; omega⟩ +
            F ⟨j.val + 2 ^ N, by have := j.isLt; omega⟩) := by
        intro F
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 ^ (N + 1))))
          (fun j : Fin (2 ^ (N + 1)) => j.val < 2 ^ N) F).symm
        rw [hpart, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 ^ N) → ℕ) h))
            (fun j _ => ⟨⟨j.val, by have := j.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        · refine Finset.sum_bij (fun j hj => ⟨j.val - 2 ^ N, by
              have hge := (Finset.mem_filter.mp hj).2; have hlt := j.isLt; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun j₁ h1 j₂ h2 h => by
              have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
              have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
            (fun j _ => ⟨⟨j.val + 2 ^ N, by have := j.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩)
            (fun j hj => by
              have hge := (Finset.mem_filter.mp hj).2
              congr 1; exact Fin.ext (by dsimp only; omega))
      rw [hsum_split]
      refine Finset.sum_congr rfl fun j _ => ?_
      have harg0 : (j.val : ℝ) / (2 ^ (N + 1) : ℝ) = ((j.val : ℝ) / (2 ^ N : ℝ)) / 2 := by
        rw [h2N]; field_simp [(by positivity : (2 ^ N : ℝ) ≠ 0)]
      have harg1 : ((j.val + 2 ^ N : ℕ) : ℝ) / (2 ^ (N + 1) : ℝ) = ((j.val : ℝ) / (2 ^ N : ℝ) + 1) / 2 := by
        push_cast; rw [h2N]; field_simp [(by positivity : (2 ^ N : ℝ) ≠ 0)]
      dsimp only; rw [harg0, harg1]
    rw [hpair]; unfold solSpineExpect
    rw [← mul_assoc, mul_comm (Real.log 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 1 / (2 ^ N : ℝ))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp only
    set ψ := (j.val : ℝ) / (2 ^ N : ℝ)
    have hstep := (theorem_sol_binary_martingale_and_fourier_proj k).1 ψ
    have hstep0 := (theorem_sol_binary_martingale_and_fourier_proj (k + 1)).1 (ψ / 2)
    have hstep1 := (theorem_sol_binary_martingale_and_fourier_proj (k + 1)).1 ((ψ + 1) / 2)
    have hdens_nn : 0 ≤ solDensity k ψ := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hdens0_nn : 0 ≤ solDensity (k + 1) (ψ / 2) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hdens1_nn : 0 ≤ solDensity (k + 1) ((ψ + 1) / 2) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hH0_nn : 0 ≤ binEntropy ((1 - |solDriftR (k + 1) (ψ / 2)|) / 2) :=
      binEntropy_nonneg_w274 (by linarith [abs_le.mpr ⟨hstep0.2.2.1, hstep0.2.2.2.1⟩])
        (by linarith [abs_nonneg (solDriftR (k + 1) (ψ / 2))])
    have hH1_nn : 0 ≤ binEntropy ((1 - |solDriftR (k + 1) ((ψ + 1) / 2)|) / 2) :=
      binEntropy_nonneg_w274 (by linarith [abs_le.mpr ⟨hstep1.2.2.1, hstep1.2.2.2.1⟩])
        (by linarith [abs_nonneg (solDriftR (k + 1) ((ψ + 1) / 2))])
    by_cases hr : 0 ≤ solDriftR k ψ
    · simp only [hr, ↓reduceIte, Nat.cast_zero, add_zero]
      have hdom_ge : solDensity k ψ ≤ solDensity (k + 1) (ψ / 2) := by
        rw [hstep.1]; nlinarith
      have hconc := binEntropy_half_ge_log2_mul_w274 (x := 1 - |solDriftR (k + 1) (ψ / 2)|)
        (by linarith [abs_le.mpr ⟨hstep0.2.2.1, hstep0.2.2.2.1⟩])
        (by linarith [abs_nonneg (solDriftR (k + 1) (ψ / 2))])
      have h2_nn : 0 ≤ solDensity (k + 1) ((ψ + 1) / 2) * binEntropy ((1 - |solDriftR (k + 1) ((ψ + 1) / 2)|) / 2) :=
        mul_nonneg hdens1_nn hH1_nn
      calc Real.log 2 * (solDensity k ψ * (1 - |solDriftR (k + 1) (ψ / 2)|))
          = solDensity k ψ * (Real.log 2 * (1 - |solDriftR (k + 1) (ψ / 2)|)) := by ring
        _ ≤ solDensity (k + 1) (ψ / 2) * binEntropy ((1 - |solDriftR (k + 1) (ψ / 2)|) / 2) :=
            mul_le_mul hdom_ge hconc (mul_nonneg (Real.log_nonneg (by norm_num))
              (by linarith [abs_le.mpr ⟨hstep0.2.2.1, hstep0.2.2.2.1⟩])) hdens0_nn
        _ ≤ _ := le_add_of_nonneg_right h2_nn
    · simp only [hr, ↓reduceIte, Nat.cast_one]
      have hdom_ge : solDensity k ψ ≤ solDensity (k + 1) ((ψ + 1) / 2) := by
        rw [hstep.2.1]; nlinarith [not_le.mp hr]
      have hconc := binEntropy_half_ge_log2_mul_w274 (x := 1 - |solDriftR (k + 1) ((ψ + 1) / 2)|)
        (by linarith [abs_le.mpr ⟨hstep1.2.2.1, hstep1.2.2.2.1⟩])
        (by linarith [abs_nonneg (solDriftR (k + 1) ((ψ + 1) / 2))])
      have h1_nn : 0 ≤ solDensity (k + 1) (ψ / 2) * binEntropy ((1 - |solDriftR (k + 1) (ψ / 2)|) / 2) :=
        mul_nonneg hdens0_nn hH0_nn
      calc Real.log 2 * (solDensity k ψ * (1 - |solDriftR (k + 1) ((ψ + 1) / 2)|))
          = solDensity k ψ * (Real.log 2 * (1 - |solDriftR (k + 1) ((ψ + 1) / 2)|)) := by ring
        _ ≤ solDensity (k + 1) ((ψ + 1) / 2) * binEntropy ((1 - |solDriftR (k + 1) ((ψ + 1) / 2)|) / 2) :=
            mul_le_mul hdom_ge hconc (mul_nonneg (Real.log_nonneg (by norm_num))
              (by linarith [abs_le.mpr ⟨hstep1.2.2.1, hstep1.2.2.2.1⟩])) hdens1_nn
        _ ≤ _ := le_add_of_nonneg_left h1_nn
  -- Step 3: Combine with `Wave273.theorem_sol_two_step_3adic_phase_mismatch_contraction` and telescope!
  have hbridge_k : ∀ k : ℕ,
      (Real.log 2 / 6 : ℝ) * solSpineExpect (N₀ + k) k (fun ψ =>
          let p : Fin (k + 1) → ℝ := fun s => Complex.normSq (solVec k ψ s) / solDensity k ψ
          let b_dom : ℕ := if 0 ≤ solDriftR k ψ then 0 else 1
          let α : ℝ := (ψ - (b_dom : ℝ)) / 4
          min
            (∑ s : Fin (k + 1), p s * (4 * (Real.sin (Real.pi * ((3 : ℝ) ^ s.val * α))) ^ 2))
            (∑ s : Fin (k + 1), p s * (4 * (Real.sin (Real.pi * ((3 : ℝ) ^ s.val * α + 1 / 2))) ^ 2))) ≤
        ΔD k + 2 * ΔD (k + 1) := by
    intro k
    have hsum12 : Real.log 2 * (solSpineExpect (N₀ + k) k (fun ψ => 1 - |solDriftR k ψ|) +
        solSpineExpect (N₀ + k) k (fun ψ =>
          let b_dom : ℕ := if 0 ≤ solDriftR k ψ then 0 else 1
          1 - |solDriftR (k + 1) ((ψ + (b_dom : ℝ)) / 2)|)) ≤ ΔD k + 2 * ΔD (k + 1) := by
      linarith [h1step k, h2step k]
    have hpt : (1 / 6 : ℝ) * solSpineExpect (N₀ + k) k (fun ψ =>
          let p : Fin (k + 1) → ℝ := fun s => Complex.normSq (solVec k ψ s) / solDensity k ψ
          let b_dom : ℕ := if 0 ≤ solDriftR k ψ then 0 else 1
          let α : ℝ := (ψ - (b_dom : ℝ)) / 4
          min
            (∑ s : Fin (k + 1), p s * (4 * (Real.sin (Real.pi * ((3 : ℝ) ^ s.val * α))) ^ 2))
            (∑ s : Fin (k + 1), p s * (4 * (Real.sin (Real.pi * ((3 : ℝ) ^ s.val * α + 1 / 2))) ^ 2))) ≤
        solSpineExpect (N₀ + k) k (fun ψ => 1 - |solDriftR k ψ|) +
        solSpineExpect (N₀ + k) k (fun ψ =>
          let b_dom : ℕ := if 0 ≤ solDriftR k ψ then 0 else 1
          1 - |solDriftR (k + 1) ((ψ + (b_dom : ℝ)) / 2)|) := by
      unfold solSpineExpect
      rw [← mul_add, ← Finset.sum_add_distrib, ← mul_assoc, mul_comm (1 / 6 : ℝ), mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
      set ψ := (j.val : ℝ) / (2 ^ (N₀ + k) : ℝ)
      have hdens_nn : 0 ≤ solDensity k ψ := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
      have h2s := theorem_sol_two_step_3adic_phase_mismatch_contraction k ψ
      have hle6 := le_trans h2s.1 h2s.2
      dsimp only at hle6 ⊢
      have hrew : solDensity k ψ * (1 - |solDriftR k ψ|) +
          solDensity k ψ * (1 - |solDriftR (k + 1) ((ψ + ((if 0 ≤ solDriftR k ψ then 0 else 1 : ℕ) : ℝ)) / 2)|) =
          solDensity k ψ * ((1 - |solDriftR k ψ|) +
            (1 - |solDriftR (k + 1) ((ψ + ((if 0 ≤ solDriftR k ψ then 0 else 1 : ℕ) : ℝ)) / 2)|)) := by ring
      rw [hrew]
      nlinarith
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc (Real.log 2 / 6 : ℝ) * _ = Real.log 2 * ((1 / 6 : ℝ) * _) := by ring
      _ ≤ Real.log 2 * _ := mul_le_mul_of_nonneg_left hpt hlog2_nn
      _ ≤ ΔD k + 2 * ΔD (k + 1) := hsum12
  have hsum_3D : ∑ k ∈ Finset.range (L - 1), (ΔD k + 2 * ΔD (k + 1)) ≤ 3 * ∑ k ∈ Finset.range L, ΔD k := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ k ∈ Finset.range (L - 1), ΔD k ≤ ∑ k ∈ Finset.range L, ΔD k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => hΔD_nn k
    have h2 : ∑ k ∈ Finset.range (L - 1), ΔD (k + 1) ≤ ∑ k ∈ Finset.range L, ΔD k := by
      have hshift : ∑ k ∈ Finset.range (L - 1), ΔD (k + 1) = ∑ k ∈ Finset.Ico 1 L, ΔD k := by
        refine Finset.sum_bij (fun k _ => k + 1)
          (fun k hk => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega), by have := Finset.mem_Ico.mp hk; omega⟩)
          (fun _ _ => rfl)
      rw [hshift]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) (fun k _ _ => hΔD_nn k)
    linarith
  rw [htel]
  have hsum_br : (Real.log 2 / 6 : ℝ) * ∑ k ∈ Finset.range (L - 1),
      solSpineExpect (N₀ + k) k (fun ψ =>
        let p : Fin (k + 1) → ℝ := fun s => Complex.normSq (solVec k ψ s) / solDensity k ψ
        let b_dom : ℕ := if 0 ≤ solDriftR k ψ then 0 else 1
        let α : ℝ := (ψ - (b_dom : ℝ)) / 4
        min
          (∑ s : Fin (k + 1), p s * (4 * (Real.sin (Real.pi * ((3 : ℝ) ^ s.val * α))) ^ 2))
          (∑ s : Fin (k + 1), p s * (4 * (Real.sin (Real.pi * ((3 : ℝ) ^ s.val * α + 1 / 2))) ^ 2))) ≤
      ∑ k ∈ Finset.range (L - 1), (ΔD k + 2 * ΔD (k + 1)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hbridge_k k
  linarith

/-! ### Theorem 10: Exact `α`-Shifted Peak–Bulk Identity on `SOL` (Wave 273D Theorem 1B Eq. 1.5) -/

/-- **Pillar 3, Theorem 10 (`theorem_sol_alpha_shifted_peak_bulk_identity`).**
Exact `α`-Shifted Peak–Bulk Matrix Identity, Pure-`A` Clipping Operator PSD Sandwich `0 ⪯ Δ ⪯ I_W`,
and Optimal Scalar Variance-Reduction Identity on `SOL` (Wave 273D Theorem 1B Eq. 1.5):
1. For ANY fiber size `N ≥ 1`, matrix dimension `W`, scalar shift `α : ℝ`, nonnegative signal
   `Y_plus : Fin N → ℝ`, and matrices `A A_tilde : Fin N → Matrix (Fin W) (Fin W) ℂ` obeying the
   unit-mass fiber identity `(1 / N) • ∑ r, A r = 1` and PSD clipping `0 ⪯ A_tilde r ⪯ A r`:
   - **Exact Eq. `(1.5)`:** `C_pos = α • I_W - α • Δ_op + C_bulk_α`, where
     `Δ_op = (1 / N) • ∑ r, (A r - A_tilde r)` and `C_bulk_α = (1 / N) • ∑ r, (Y_plus r - α) • A_tilde r`,
   - **Exact PSD Sandwich `0 ⪯ Δ_op ⪯ I_W`:** For every `v : Fin W → ℂ`,
     `0 ≤ (star v ⬝ᵥ Δ_op.mulVec v).re ∧ (star v ⬝ᵥ Δ_op.mulVec v).re ≤ (star v ⬝ᵥ v).re`.
2. **Exact Scalar Regression Variance Reduction (`R²` identity):** For any finite sample space
   `Ω` (`0 < M`) and centered observables `c d : Fin M → ℝ` with `∑ d² > 0`, shifting
   `c ↦ c + α * d` at `α_opt = -(∑ c_j d_j) / (∑ d_j²)` reduces the sum of squares by the exact
   identity `∑ (c_j + α_opt * d_j)² = (∑ c_j²) - (∑ c_j d_j)² / (∑ d_j²) ≤ ∑ c_j²`! -/
theorem theorem_sol_alpha_shifted_peak_bulk_identity :
    (∀ (N W : ℕ) (α : ℝ) (Y_plus : Fin N → ℝ)
      (A A_tilde : Fin N → Matrix (Fin W) (Fin W) ℂ),
      0 < N →
      (((1 / (N : ℝ) : ℝ) : ℂ) • ∑ r : Fin N, A r = (1 : Matrix (Fin W) (Fin W) ℂ)) →
      (∀ r : Fin N, ∀ v : Fin W → ℂ, 0 ≤ (star v ⬝ᵥ (A r - A_tilde r).mulVec v).re) →
      (∀ r : Fin N, ∀ v : Fin W → ℂ, 0 ≤ (star v ⬝ᵥ (A_tilde r).mulVec v).re) →
      let C_pos : Matrix (Fin W) (Fin W) ℂ :=
        ((1 / (N : ℝ) : ℝ) : ℂ) • ∑ r : Fin N, ((Y_plus r : ℝ) : ℂ) • A_tilde r
      let Δ_op : Matrix (Fin W) (Fin W) ℂ :=
        ((1 / (N : ℝ) : ℝ) : ℂ) • ∑ r : Fin N, (A r - A_tilde r)
      let C_bulk_α : Matrix (Fin W) (Fin W) ℂ :=
        ((1 / (N : ℝ) : ℝ) : ℂ) • ∑ r : Fin N, (((Y_plus r - α : ℝ) : ℂ)) • A_tilde r
      C_pos = (α : ℂ) • (1 : Matrix (Fin W) (Fin W) ℂ) - (α : ℂ) • Δ_op + C_bulk_α ∧
      (∀ v : Fin W → ℂ,
        0 ≤ (star v ⬝ᵥ Δ_op.mulVec v).re ∧
        (star v ⬝ᵥ Δ_op.mulVec v).re ≤ (star v ⬝ᵥ v).re)) ∧
    (∀ (M : ℕ) (c d : Fin M → ℝ),
      0 < ∑ j : Fin M, (d j) ^ 2 →
      let α_opt : ℝ := -(∑ j : Fin M, c j * d j) / (∑ j : Fin M, (d j) ^ 2)
      ∑ j : Fin M, (c j + α_opt * d j) ^ 2 =
        (∑ j : Fin M, (c j) ^ 2) - (∑ j : Fin M, c j * d j) ^ 2 / (∑ j : Fin M, (d j) ^ 2) ∧
      ∀ α : ℝ, ∑ j : Fin M, (c j + α_opt * d j) ^ 2 ≤ ∑ j : Fin M, (c j + α * d j) ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro N W α Y_plus A A_tilde hN hunit hpsd_diff hpsd_tilde C_pos Δ_op C_bulk_α
    refine ⟨?_, ?_⟩
    · -- Part 1A: Exact `α`-shifted peak–bulk matrix identity!
      dsimp only [C_pos, Δ_op, C_bulk_α]
      rw [← hunit, smul_smul, smul_smul, mul_comm (α : ℂ), ← smul_smul, ← smul_smul,
        ← smul_sub, ← smul_add]
      congr 1
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub]
      ring
    · -- Part 1B: Exact PSD sandwich `0 ⪯ Δ_op ⪯ I_W`!
      intro v
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hquad_sum : ∀ (F : Fin N → Matrix (Fin W) (Fin W) ℂ),
          (star v ⬝ᵥ ((((1 / (N : ℝ) : ℝ) : ℂ) • ∑ r : Fin N, F r).mulVec v)).re =
          (1 / (N : ℝ)) * ∑ r : Fin N, (star v ⬝ᵥ (F r).mulVec v).re := by
        intro F
        have hmul : ((((1 / (N : ℝ) : ℝ) : ℂ) • ∑ r : Fin N, F r).mulVec v) =
            ((1 / (N : ℝ) : ℝ) : ℂ) • ∑ r : Fin N, (F r).mulVec v := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Matrix.smul_apply, Matrix.sum_apply,
            Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
        rw [hmul, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, dotProduct_sum, Complex.re_sum]
      have hΔ_eq : (star v ⬝ᵥ Δ_op.mulVec v).re =
          (1 / (N : ℝ)) * ∑ r : Fin N, (star v ⬝ᵥ (A r - A_tilde r).mulVec v).re :=
        hquad_sum (fun r => A r - A_tilde r)
      have hI_eq : (star v ⬝ᵥ v).re =
          (1 / (N : ℝ)) * ∑ r : Fin N, (star v ⬝ᵥ (A r).mulVec v).re := by
        have h1 : (star v ⬝ᵥ ((1 : Matrix (Fin W) (Fin W) ℂ).mulVec v)).re = (star v ⬝ᵥ v).re := by
          rw [Matrix.one_mulVec]
        rw [← h1, ← hunit, hquad_sum A]
      have h0_le : 0 ≤ (star v ⬝ᵥ Δ_op.mulVec v).re := by
        rw [hΔ_eq]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => hpsd_diff r v)
      have hle_I : (star v ⬝ᵥ Δ_op.mulVec v).re ≤ (star v ⬝ᵥ v).re := by
        rw [hΔ_eq, hI_eq]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
        have hsub_eq : (star v ⬝ᵥ (A r - A_tilde r).mulVec v).re =
            (star v ⬝ᵥ (A r).mulVec v).re - (star v ⬝ᵥ (A_tilde r).mulVec v).re := by
          rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
        linarith [hpsd_tilde r v]
      exact ⟨h0_le, hle_I⟩
  · -- Part 2: Exact scalar variance reduction & global optimality at `α_opt`!
    intro M c d hd2 α_opt
    set Scc := ∑ j : Fin M, (c j) ^ 2
    set Scd := ∑ j : Fin M, c j * d j
    set Sdd := ∑ j : Fin M, (d j) ^ 2
    have hexp : ∀ α : ℝ, ∑ j : Fin M, (c j + α * d j) ^ 2 = Scc + 2 * α * Scd + α ^ 2 * Sdd := fun α => by
      have hpt : ∀ j : Fin M, (c j + α * d j) ^ 2 = (c j) ^ 2 + (2 * α) * (c j * d j) + α ^ 2 * (d j) ^ 2 :=
        fun j => by ring
      rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hopt_eq : ∑ j : Fin M, (c j + α_opt * d j) ^ 2 = Scc - Scd ^ 2 / Sdd := by
      rw [hexp α_opt]
      have hα_def : α_opt = -Scd / Sdd := rfl
      rw [hα_def]; field_simp [hd2.ne']; ring
    refine ⟨hopt_eq, fun α => ?_⟩
    rw [hopt_eq, hexp α]
    have hsq : 0 ≤ (α * Sdd + Scd) ^ 2 / Sdd := div_nonneg (sq_nonneg _) hd2.le
    have hid : Scc + 2 * α * Scd + α ^ 2 * Sdd - (Scc - Scd ^ 2 / Sdd) = (α * Sdd + Scd) ^ 2 / Sdd := by
      field_simp [hd2.ne']; ring
    linarith

end Pillar3SOLTwoStepBridgeAndAlphaShift

end Collatz.Wave274

/-! ============================================================================================
# KERNEL AXIOM VERIFICATION (ALL 10 PUBLIC THEOREMS)
============================================================================================ -/

#print axioms Collatz.Wave274.theorem_p1_large_scale_kink_kill
#print axioms Collatz.Wave274.theorem_unified_stopping_time_zero_escape
#print axioms Collatz.Wave274.theorem_unconditional_O1_level_set_freezing_YE
#print axioms Collatz.Wave274.theorem_unconditional_O1_superexp_window_and_logstar_E1L
#print axioms Collatz.Wave274.theorem_universal_K_div_m_plus_C_all_arc_perturbation
#print axioms Collatz.Wave274.theorem_telescoping_lp_m_circuit_valley_wall
#print axioms Collatz.Wave274.theorem_zero_barina_m_circuit_exclusion_le_5
#print axioms Collatz.Wave274.theorem_unbounded_rg_collision_wall_and_4letter_surjectivity
#print axioms Collatz.Wave274.theorem_sol_unconditional_two_step_entropy_bridge
#print axioms Collatz.Wave274.theorem_sol_alpha_shifted_peak_bulk_identity
