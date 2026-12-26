import Collatz.Wave271.PolyLogE1LCleanArcCyclesAndHeisenbergSpine

/-!
# Wave 272: Repeated-Factor Cycle Walls & Deterministic Linear-Swap-Shell Exclusion, Periodic-Residue Divergence Dichotomy & Universal `3`-Adic Criticality, and Unconditional Super-Logarithmic `SOL` Entropy Deficit

This module formally verifies three independent pillars in Lean 4 with complete kernel-checked
proofs depending only on the standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Pillar 1 (`Pillar1RepeatedFactorCycles`)**:
   - Exact 1-line Repeated-Factor Orbit-Subtraction Identity (`2^{A_g(u)} (x_{s₂+g} - x_{s₁+g}) = 3^g (x_{s₂} - x_{s₁}) ≠ 0`)
     valid for BOTH `3x + 1` and `3x - 1` primitive positive cycle words;
   - Zero-Sturmian-reference Universal Repeated-Factor Exponential Wall
     `1 - exp(-Λ) < (K / 6) * 2^(osc w) * 3^(-g)` (both `3x + 1` and `3x - 1`);
   - Unconditional Maximal Subword Complexity `p_w(g) = K` wired directly to
     `two_log_power_bound_fortysix_fifths` (zero `2^{71}` floor);
   - `100%` Zero-Exception Deterministic Linear-Swap-Shell Exclusion for all `η < 19 / 1000`
     and sufficiently large `K ≥ K₀(η)`.

2. **Pillar 2 (`Pillar2PeriodicRCWAAnd3Adic`)**:
   - Unconditional Periodic-Residue Divergence Dichotomy for ALL `M`-periodic RCWA maps:
     any eventually-periodic-residue divergent orbit forces integer reduced multiplier (`R ∣ P`,
     i.e. reduced denominator `C = 1`) and produces a positive-density arithmetic progression
     `{m₀ + q * M * R | q : ℕ}` on which `inf_t T^t(n) ≥ c₀ * (n - m₀)`;
   - Immediate non-existence of eventually-periodic-residue divergent orbits for all `M`-periodic
     `3x + d(n)` maps with odd `d(n)` (both compressed `(3n + d(n))/2` and uncompressed `3n + d(n)` forms);
   - Exact Universal `(ZMod (3^k))ˣ` backward-tree column-sum law `3^(α - 1) / (2^α - 1)` for all
     `k ≥ 1, α > 0`, yielding `λ_PF^{(k)}(1) = 1` and exact identity with Tao's `3`-adic Syracuse
     Markov transition kernel.

3. **Pillar 3 (`Pillar3SuperlogSOLAndFairCoin`)**:
   - Exact Pointwise 1-Step Spine Variance Identity `p₀ V(0) + p₁ V(1) = V + 1/4 - c₁² / (4 p₀ p₁) ≤ V + 1/4`
     (plus `|c₂| ≤ V + 1/4` and the exact `α`-tilted master identity) for every unit vector `u` and `φ : ℝ`;
   - First Unconditional Super-Logarithmic `SOL` Entropy Deficit
     `L * log 2 - H_L ≥ (1 / 8) * ((log (4 L + 4))² - (log 4)²) ≥ (1 / 8) * (log L)²`
     via convexity of `y ↦ H_bin(1 / y)` on `[4, ∞)`, Wave 271's Discrete Heisenberg bound, and `E_spine[V_k] ≤ k / 4`;
   - Exact Log-`k`-Free Binomial Square Bound `(2^(-k) C(k, s))² ≤ (1 / k) exp(-4 (s - k/2)² / k)`
     for all `k ≥ 1, s ≤ k`, plus the exact 2-step `Q_k` cancellation identity, `r_k² ≥ (1 / 4) Q_k²`,
     closed-form `Term I` sum identity, and Fair-Coin Martingale Lyapunov lower bound `E[r_k²] ≥ c > 0 → γ_Lyap ≥ c / 2`.

**Honest scope note:** These results establish unconditional quantitative obstructions for cycles
with repeated factors and bounded-oscillation linear-swap shells, periodic-residue rigidity for
RCWA maps and exact `3`-adic backward-tree criticality, and unconditional super-logarithmic
entropy-deficit / variance / martingale identities for the `SOL` operator. They do **not** prove
`Collatz.Conjecture`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave272

open scoped BigOperators
open Classical

/-! ============================================================================================
## PILLAR 1 — 1-LINE REPEATED-FACTOR ORBIT-SUBTRACTION IDENTITY, UNIVERSAL WALL,
## MAXIMAL SUBWORD COMPLEXITY `p_w(g) = K`, & `100%` DETERMINISTIC LINEAR-SWAP-SHELL EXCLUSION
============================================================================================ -/

section Pillar1RepeatedFactorCycles

open Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN
open Collatz.Wave271

/-- Cyclic factor of length `g` starting at position `s : Fin K` in word `w : Fin K → ℕ`. -/
def cyclicFactor {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ) (g : ℕ) (s : Fin K) : Fin g → ℕ :=
  fun i => w ⟨(s.val + i.val) % K, Nat.mod_lt _ hK⟩

/-- Cyclic subword complexity `p_w(g) = #{w[s .. s + g) : s ∈ Fin K}`. -/
noncomputable def subwordComplexity {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ) (g : ℕ) : ℕ :=
  (Finset.univ.image (cyclicFactor hK w g)).card

/-- Prefix-deviation oscillation `osc(w) = max_i prefDev(i) - min_i prefDev(i)`. -/
noncomputable def wordOsc {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun i : Fin K => prefDev w (prefSum w K) i.val) -
  Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun i : Fin K => prefDev w (prefSum w K) i.val)

/-- Membership in the bounded-oscillation signed linear-swap shell `S_swap(K, S; η)`. -/
def InLinearSwapShell (K S : ℕ) (η : ℝ) (w : Fin K → ℕ) : Prop :=
  prefSum w K = S ∧
  (∀ j : Fin K, 1 ≤ w j) ∧
  ∃ δ : Fin K → ℤ,
    (∀ j : Fin K, δ j = -1 ∨ δ j = 0 ∨ δ j = 1) ∧
    (∀ j : Fin K, (prefSum w j.val : ℤ) = (sturmPrefix K S j.val : ℤ) + δ j) ∧
    ((Finset.univ.filter (fun j : Fin K => δ j ≠ 0)).card : ℝ) ≤ η * (K : ℝ)

private lemma prefSum_zero_w272 {K : ℕ} (w : Fin K → ℕ) : prefSum w 0 = 0 := by
  unfold prefSum; simp

private lemma prefSum_succ_w272 {K : ℕ} (w : Fin K → ℕ) (i : ℕ) (hi : i < K) :
    prefSum w (i + 1) = prefSum w i + w ⟨i, hi⟩ := by
  unfold prefSum
  have hsplit : Finset.univ.filter (fun j : Fin K => j.val < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin K => j.val < i)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm]

private lemma prefSum_mono_w272 {K : ℕ} (w : Fin K → ℕ) {i j : ℕ} (hij : i ≤ j) :
    prefSum w i ≤ prefSum w j := by
  unfold prefSum
  exact Finset.sum_le_sum_of_subset (fun k hk =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hk).2 hij⟩)

private lemma prefSum_strict_step_w272 {K : ℕ} (w : Fin K → ℕ) (hw : ∀ j : Fin K, 1 ≤ w j)
    {g j : ℕ} (hgj : g < j) (hjK : j < K) :
    prefSum w g + 1 ≤ prefSum w j := by
  have h1 : prefSum w g + 1 ≤ prefSum w (g + 1) := by
    rw [prefSum_succ_w272 w g (by omega)]; exact Nat.add_le_add_left (hw ⟨g, by omega⟩) _
  exact le_trans h1 (prefSum_mono_w272 w (by omega))

private lemma prefSum_rotWord_w272 {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ) (s i : ℕ) (hi : i ≤ K) :
    prefSum (rotWord s w) i + prefSum w (s % K) =
      if s % K + i ≤ K then prefSum w (s % K + i)
      else prefSum w K + prefSum w (s % K + i - K) := by
  induction i with
  | zero =>
    rw [prefSum_zero_w272, zero_add, ite_eq_left (by have := Nat.mod_lt s hK; omega), add_zero]
  | succ n ih =>
    have ihn := ih (by omega)
    rw [prefSum_succ_w272 _ n (by omega)]
    have hrot : rotWord s w ⟨n, by omega⟩ = w ⟨(n + s) % K, Nat.mod_lt _ hK⟩ := rfl
    rw [hrot]
    have hmod_eq : (n + s) % K = (s % K + n) % K := by
      rw [Nat.add_comm]; simp [Nat.add_mod]
    by_cases h1 : s % K + (n + 1) ≤ K
    · have h0 : s % K + n ≤ K := by omega
      have hlt : s % K + n < K := by omega
      rw [ite_eq_left h0] at ihn
      rw [ite_eq_left h1]
      have hw_eq : w ⟨(n + s) % K, Nat.mod_lt _ hK⟩ = w ⟨s % K + n, hlt⟩ := by
        congr 1; exact Fin.ext (by dsimp only; rw [hmod_eq, Nat.mod_eq_of_lt hlt])
      rw [hw_eq, show s % K + (n + 1) = (s % K + n) + 1 by omega, prefSum_succ_w272 w (s % K + n) hlt]
      omega
    · rw [ite_eq_right h1]
      by_cases h0 : s % K + n ≤ K
      · have heqK : s % K + n = K := by omega
        rw [ite_eq_left h0, heqK] at ihn
        have hw_eq : w ⟨(n + s) % K, Nat.mod_lt _ hK⟩ = w ⟨0, hK⟩ := by
          congr 1; exact Fin.ext (by dsimp only; rw [hmod_eq, heqK, Nat.mod_self])
        rw [hw_eq, show s % K + (n + 1) - K = 1 by omega,
          show (1 : ℕ) = 0 + 1 by rfl, prefSum_succ_w272 w 0 hK, prefSum_zero_w272]
        omega
      · rw [ite_eq_right h0] at ihn
        have hlt2 : s % K + n - K < K := by have := Nat.mod_lt s hK; omega
        have hw_eq : w ⟨(n + s) % K, Nat.mod_lt _ hK⟩ = w ⟨s % K + n - K, hlt2⟩ := by
          have hrew : (s % K + n) % K = s % K + n - K := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : K ≤ s % K + n)]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          congr 1; exact Fin.ext (by dsimp only; rw [hmod_eq, hrew])
        rw [hw_eq, show s % K + (n + 1) - K = (s % K + n - K) + 1 by omega,
          prefSum_succ_w272 w (s % K + n - K) hlt2]
        omega

private lemma prefSum_rotWord_full_w272 {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ) (s : ℕ) :
    prefSum (rotWord s w) K = prefSum w K := by
  have h := prefSum_rotWord_w272 hK w s K le_rfl
  by_cases h0 : s % K = 0
  · have hle : s % K + K ≤ K := by omega
    rw [ite_eq_left hle, h0, prefSum_zero_w272, add_zero, zero_add] at h; exact h
  · have hgt : ¬ (s % K + K ≤ K) := by omega
    rw [ite_eq_right hgt, Nat.add_sub_cancel] at h; omega

private lemma Q_carry_shift_telescope_w272 {K : ℕ} (hK : 0 < K) (u : Fin K → ℕ) (h : ℕ) (hh : h ≤ K) :
    ((2 : ℤ) ^ prefSum u h) * (Q_carry 3 K (rotWord h u) : ℤ) -
      (3 : ℤ) ^ h * (Q_carry 3 K u : ℤ) =
    ((2 : ℤ) ^ prefSum u K - (3 : ℤ) ^ K) * (Q_carry 3 h (prefixWord h hh u) : ℤ) := by
  by_cases hlt : h < K
  · have hmod : h % K = h := Nat.mod_eq_of_lt hlt
    have hpref_eq : ∀ j : Fin h, prefSum (prefixWord h hh u) j.val = prefSum u j.val := by
      intro j
      unfold prefSum prefixWord
      refine Finset.sum_bij (fun i _ => ⟨i.val, lt_of_lt_of_le i.isLt hh⟩) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro i hi
        have hlt_i := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.val, lt_trans hlt_i j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_i⟩, by ext; rfl⟩
      · intro i _; rfl
    have hsum_u : (Q_carry 3 K u : ℤ) =
        (∑ j : Fin h, (3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum u j.val) +
        (∑ t : Fin (K - h), (3 : ℤ) ^ (K - 1 - (h + t.val)) * (2 : ℤ) ^ prefSum u (h + t.val)) := by
      unfold Q_carry; push_cast
      have hK_eq : K = h + (K - h) := (Nat.add_sub_cancel' hh).symm
      have h1 := Fin.sum_univ_add (a := h) (b := K - h)
        (fun x : Fin (h + (K - h)) =>
          (3 : ℤ) ^ (K - 1 - (Fin.cast hK_eq.symm x).val) * (2 : ℤ) ^ prefSum u (Fin.cast hK_eq.symm x).val)
      have h2 := Fintype.sum_equiv (finCongr hK_eq.symm)
        (fun x : Fin (h + (K - h)) =>
          (3 : ℤ) ^ (K - 1 - (Fin.cast hK_eq.symm x).val) * (2 : ℤ) ^ prefSum u (Fin.cast hK_eq.symm x).val)
        (fun j : Fin K => (3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum u j.val) (fun _ => rfl)
      rw [← h2, h1]; rfl
    have hsum_rot : (Q_carry 3 K (rotWord h u) : ℤ) =
        (∑ t : Fin (K - h), (3 : ℤ) ^ (K - 1 - t.val) * (2 : ℤ) ^ prefSum (rotWord h u) t.val) +
        (∑ j : Fin h, (3 : ℤ) ^ (K - 1 - (K - h + j.val)) * (2 : ℤ) ^ prefSum (rotWord h u) (K - h + j.val)) := by
      unfold Q_carry; push_cast
      have hK_eq : K = (K - h) + h := (Nat.sub_add_cancel hh).symm
      have h1 := Fin.sum_univ_add (a := K - h) (b := h)
        (fun x : Fin ((K - h) + h) =>
          (3 : ℤ) ^ (K - 1 - (Fin.cast hK_eq.symm x).val) *
            (2 : ℤ) ^ prefSum (rotWord h u) (Fin.cast hK_eq.symm x).val)
      have h2 := Fintype.sum_equiv (finCongr hK_eq.symm)
        (fun x : Fin ((K - h) + h) =>
          (3 : ℤ) ^ (K - 1 - (Fin.cast hK_eq.symm x).val) *
            (2 : ℤ) ^ prefSum (rotWord h u) (Fin.cast hK_eq.symm x).val)
        (fun j : Fin K => (3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum (rotWord h u) j.val) (fun _ => rfl)
      rw [← h2, h1]; rfl
    have hcancel_mid : (2 : ℤ) ^ prefSum u h *
        (∑ t : Fin (K - h), (3 : ℤ) ^ (K - 1 - t.val) * (2 : ℤ) ^ prefSum (rotWord h u) t.val) =
        (3 : ℤ) ^ h *
        (∑ t : Fin (K - h), (3 : ℤ) ^ (K - 1 - (h + t.val)) * (2 : ℤ) ^ prefSum u (h + t.val)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hp := prefSum_rotWord_w272 hK u h t.val (by omega)
      rw [hmod, ite_eq_left (by omega : h + t.val ≤ K)] at hp
      have hpow2 : (2 : ℤ) ^ prefSum u h * (2 : ℤ) ^ prefSum (rotWord h u) t.val =
          (2 : ℤ) ^ prefSum u (h + t.val) := by rw [← pow_add, add_comm, hp]
      have hpow3 : (3 : ℤ) ^ h * (3 : ℤ) ^ (K - 1 - (h + t.val)) = (3 : ℤ) ^ (K - 1 - t.val) := by
        rw [← pow_add, show h + (K - 1 - (h + t.val)) = K - 1 - t.val by omega]
      calc (2 : ℤ) ^ prefSum u h * ((3 : ℤ) ^ (K - 1 - t.val) * (2 : ℤ) ^ prefSum (rotWord h u) t.val)
          = (3 : ℤ) ^ (K - 1 - t.val) * ((2 : ℤ) ^ prefSum u h * (2 : ℤ) ^ prefSum (rotWord h u) t.val) := by ring
        _ = (3 : ℤ) ^ (K - 1 - t.val) * (2 : ℤ) ^ prefSum u (h + t.val) := by rw [hpow2]
        _ = ((3 : ℤ) ^ h * (3 : ℤ) ^ (K - 1 - (h + t.val))) * (2 : ℤ) ^ prefSum u (h + t.val) := by rw [hpow3]
        _ = _ := by ring
    have hwrap_hi : (2 : ℤ) ^ prefSum u h *
        (∑ j : Fin h, (3 : ℤ) ^ (K - 1 - (K - h + j.val)) * (2 : ℤ) ^ prefSum (rotWord h u) (K - h + j.val)) =
        (2 : ℤ) ^ prefSum u K * (Q_carry 3 h (prefixWord h hh u) : ℤ) := by
      unfold Q_carry; push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp := prefSum_rotWord_w272 hK u h (K - h + j.val) (by omega)
      rw [hmod] at hp
      by_cases hj0 : j.val = 0
      · have hle : h + (K - h + j.val) ≤ K := by omega
        rw [ite_eq_left hle, show h + (K - h + j.val) = K by omega] at hp
        rw [hpref_eq j, hj0, prefSum_zero_w272, pow_zero, mul_one,
          show K - 1 - (K - h + 0) = h - 1 - 0 by omega]
        rw [hj0] at hp
        calc (2 : ℤ) ^ prefSum u h * ((3 : ℤ) ^ (h - 1 - 0) * (2 : ℤ) ^ prefSum (rotWord h u) (K - h + 0))
            = (3 : ℤ) ^ (h - 1 - 0) * ((2 : ℤ) ^ prefSum (rotWord h u) (K - h + 0) * (2 : ℤ) ^ prefSum u h) := by ring
          _ = (3 : ℤ) ^ (h - 1 - 0) * (2 : ℤ) ^ prefSum u K := by rw [← pow_add, hp]
          _ = _ := by ring
      · have hgt : ¬ (h + (K - h + j.val) ≤ K) := by omega
        rw [ite_eq_right hgt, show h + (K - h + j.val) - K = j.val by omega] at hp
        rw [hpref_eq j, show K - 1 - (K - h + j.val) = h - 1 - j.val by omega]
        calc (2 : ℤ) ^ prefSum u h * ((3 : ℤ) ^ (h - 1 - j.val) * (2 : ℤ) ^ prefSum (rotWord h u) (K - h + j.val))
            = (3 : ℤ) ^ (h - 1 - j.val) * ((2 : ℤ) ^ prefSum (rotWord h u) (K - h + j.val) * (2 : ℤ) ^ prefSum u h) := by ring
          _ = (3 : ℤ) ^ (h - 1 - j.val) * ((2 : ℤ) ^ prefSum u K * (2 : ℤ) ^ prefSum u j.val) := by
              rw [← pow_add, hp, pow_add]
          _ = _ := by ring
    have hwrap_lo : (3 : ℤ) ^ h *
        (∑ j : Fin h, (3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum u j.val) =
        (3 : ℤ) ^ K * (Q_carry 3 h (prefixWord h hh u) : ℤ) := by
      unfold Q_carry; push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpref_eq j]
      have hpow3 : (3 : ℤ) ^ h * (3 : ℤ) ^ (K - 1 - j.val) = (3 : ℤ) ^ K * (3 : ℤ) ^ (h - 1 - j.val) := by
        rw [← pow_add, ← pow_add, show h + (K - 1 - j.val) = K + (h - 1 - j.val) by omega]
      calc (3 : ℤ) ^ h * ((3 : ℤ) ^ (K - 1 - j.val) * (2 : ℤ) ^ prefSum u j.val)
          = ((3 : ℤ) ^ h * (3 : ℤ) ^ (K - 1 - j.val)) * (2 : ℤ) ^ prefSum u j.val := by ring
        _ = ((3 : ℤ) ^ K * (3 : ℤ) ^ (h - 1 - j.val)) * (2 : ℤ) ^ prefSum u j.val := by rw [hpow3]
        _ = _ := by ring
    rw [hsum_rot, hsum_u, mul_add, mul_add, hcancel_mid, hwrap_hi, hwrap_lo]; ring
  · have heq : h = K := by omega
    subst heq
    have hrotK : rotWord h u = u := by
      ext j; unfold rotWord; congr 1; ext; simp [Nat.mod_eq_of_lt j.isLt]
    have hprefK : prefixWord h hh u = u := by ext j; rfl
    rw [hrotK, hprefK]; ring

private lemma Q_carry_odd_w272 {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ)
    (hw_pos : ∀ j : Fin K, 1 ≤ w j) (t : ℕ) :
    Odd (Q_carry 3 K (rotWord t w)) := by
  unfold Q_carry
  have hsplit : ∑ j : Fin K, 3 ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord t w) j.val =
      3 ^ (K - 1) + ∑ j ∈ (Finset.univ : Finset (Fin K)).erase ⟨0, hK⟩,
        3 ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord t w) j.val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hK⟩ : Fin K))]
    simp [prefSum_zero_w272]
  rw [hsplit]
  have hodd3 : Odd (3 ^ (K - 1)) := Odd.pow ⟨1, by norm_num⟩
  have heven_sum : Even (∑ j ∈ (Finset.univ : Finset (Fin K)).erase ⟨0, hK⟩,
      3 ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord t w) j.val) := by
    have hdvd2 : 2 ∣ ∑ j ∈ (Finset.univ : Finset (Fin K)).erase ⟨0, hK⟩,
        3 ^ (K - 1 - j.val) * 2 ^ prefSum (rotWord t w) j.val := by
      refine Finset.dvd_sum fun j hj => ?_
      have hj0 : 0 < j.val := by
        have hne : j ≠ ⟨0, hK⟩ := (Finset.mem_erase.mp hj).1
        by_contra h0; exact hne (Fin.ext (by dsimp only; omega))
      have hpref1 : 1 ≤ prefSum (rotWord t w) j.val := by
        have h1 := prefSum_strict_step_w272 (rotWord t w) (fun i => hw_pos _) hj0 j.isLt
        rw [prefSum_zero_w272] at h1; omega
      exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
    rcases hdvd2 with ⟨m, hm⟩; exact ⟨m, by omega⟩
  rcases hodd3 with ⟨a, ha⟩; rcases heven_sum with ⟨b, hb⟩
  exact ⟨a + b, by omega⟩

private lemma prefSum_pos_of_pos_w272 {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ)
    (hw_pos : ∀ j : Fin K, 1 ≤ w j) : 1 ≤ prefSum w K := by
  have h1 := prefSum_succ_w272 w 0 hK
  rw [prefSum_zero_w272, zero_add] at h1
  have h2 := prefSum_mono_w272 w (show 1 ≤ K by omega)
  have h0 := hw_pos ⟨0, hK⟩
  omega

private lemma cycle_denom_odd_w272 {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ)
    (hw_pos : ∀ j : Fin K, 1 ≤ w j) :
    Odd (Int.natAbs ((2 : ℤ) ^ prefSum w K - (3 : ℤ) ^ K)) := by
  have hS1 : 1 ≤ prefSum w K := prefSum_pos_of_pos_w272 hK w hw_pos
  have h2even : Even (2 ^ prefSum w K) := Even.pow_of_ne_zero ⟨1, rfl⟩ (by omega)
  have h3odd : Odd (3 ^ K) := Odd.pow ⟨1, by norm_num⟩
  rcases h2even with ⟨a, ha⟩; rcases h3odd with ⟨b, hb⟩
  rcases le_or_gt (3 ^ K) (2 ^ prefSum w K) with hle | hlt
  · have hnat : Int.natAbs ((2 : ℤ) ^ prefSum w K - (3 : ℤ) ^ K) = 2 ^ prefSum w K - 3 ^ K := by
      have hsub : (2 : ℤ) ^ prefSum w K - (3 : ℤ) ^ K = ((2 ^ prefSum w K - 3 ^ K : ℕ) : ℤ) := by
        rw [Nat.cast_sub hle]; push_cast; rfl
      rw [hsub, Int.natAbs_natCast]
    rw [hnat]; exact ⟨a - b - 1, by omega⟩
  · have hnat : Int.natAbs ((2 : ℤ) ^ prefSum w K - (3 : ℤ) ^ K) = 3 ^ K - 2 ^ prefSum w K := by
      have hsub : (3 : ℤ) ^ K - (2 : ℤ) ^ prefSum w K = ((3 ^ K - 2 ^ prefSum w K : ℕ) : ℤ) := by
        rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; rfl
      rw [← Int.natAbs_neg, show -((2 : ℤ) ^ prefSum w K - (3 : ℤ) ^ K) = (3 : ℤ) ^ K - (2 : ℤ) ^ prefSum w K by ring,
        hsub, Int.natAbs_natCast]
    rw [hnat]; exact ⟨b - a, by omega⟩

private lemma dvd_Q_carry_rotWord_both_w272 {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ)
    (hw_pos : ∀ j : Fin K, 1 ≤ w j)
    (hdvd : Int.natAbs ((2 : ℤ) ^ prefSum w K - (3 : ℤ) ^ K) ∣ Q_carry 3 K w) (s : ℕ) :
    Int.natAbs ((2 : ℤ) ^ prefSum w K - (3 : ℤ) ^ K) ∣ Q_carry 3 K (rotWord s w) := by
  set D := Int.natAbs ((2 : ℤ) ^ prefSum w K - (3 : ℤ) ^ K)
  have hD_odd : Odd D := cycle_denom_odd_w272 hK w hw_pos
  have hcop : Nat.Coprime D (2 ^ prefSum w (s % K)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hD_odd)
  have htel := Q_carry_shift_telescope_w272 hK w (s % K) (le_of_lt (Nat.mod_lt s hK))
  have hrot_mod : rotWord (s % K) w = rotWord s w := by
    ext j; unfold rotWord; congr 1; exact Fin.ext (by dsimp only; simp [Nat.add_mod])
  rw [hrot_mod] at htel
  have hD_dvd_diff : (D : ℤ) ∣ ((2 : ℤ) ^ prefSum w K - (3 : ℤ) ^ K) := Int.natAbs_dvd.mpr dvd_rfl
  have hD_dvd_z : (D : ℤ) ∣ ((2 : ℤ) ^ prefSum w (s % K) * (Q_carry 3 K (rotWord s w) : ℤ)) := by
    have hdvd_z : (D : ℤ) ∣ (Q_carry 3 K w : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
    have h1 : (D : ℤ) ∣ ((2 : ℤ) ^ prefSum w (s % K) * (Q_carry 3 K (rotWord s w) : ℤ) -
        (3 : ℤ) ^ (s % K) * (Q_carry 3 K w : ℤ)) := by
      rw [htel]; exact dvd_mul_of_dvd_left hD_dvd_diff _
    have h2 : (D : ℤ) ∣ ((3 : ℤ) ^ (s % K) * (Q_carry 3 K w : ℤ)) := dvd_mul_of_dvd_right hdvd_z _
    have := dvd_add h1 h2; rwa [sub_add_cancel] at this
  have hD_dvd_nat : D ∣ (2 ^ prefSum w (s % K) * Q_carry 3 K (rotWord s w)) :=
    Int.natCast_dvd_natCast.mp (by exact_mod_cast hD_dvd_z)
  exact hcop.dvd_of_dvd_mul_left hD_dvd_nat

private lemma Q_carry_rot_ne_of_primitive_both_w272 {K : ℕ} (hK : 0 < K) (u : Fin K → ℕ)
    (hu_pos : ∀ j : Fin K, 1 ≤ u j)
    (hprim : ∀ h : ℕ, 1 ≤ h → h < K → rotWord h u ≠ u)
    (h : ℕ) (hh1 : 1 ≤ h) (hhK : h < K) :
    Q_carry 3 K (rotWord h u) ≠ Q_carry 3 K u := by
  intro heq
  set S := prefSum u K
  have hQ_odd : ∀ t : ℕ, Odd (Q_carry 3 K (rotWord t u)) := Q_carry_odd_w272 hK u hu_pos
  have hstep1 : ∀ t : ℕ,
      (2 : ℤ) ^ u ⟨t % K, Nat.mod_lt t hK⟩ * (Q_carry 3 K (rotWord (t + 1) u) : ℤ) =
        3 * (Q_carry 3 K (rotWord t u) : ℤ) + ((2 : ℤ) ^ S - (3 : ℤ) ^ K) := by
    intro t
    have htel := Q_carry_shift_telescope_w272 hK (rotWord t u) 1 (by omega)
    have hpref1 : prefSum (rotWord t u) 1 = u ⟨t % K, Nat.mod_lt t hK⟩ := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, prefSum_succ_w272 _ 0 hK, prefSum_zero_w272, zero_add]
      unfold rotWord; simp
    have hQ1 : Q_carry 3 1 (prefixWord 1 (by omega) (rotWord t u)) = 1 := by
      unfold Q_carry; rw [Fin.sum_univ_one]; simp [prefSum_zero_w272]
    have hrot_add : rotWord 1 (rotWord t u) = rotWord (t + 1) u := by
      ext j; unfold rotWord; congr 1
      exact Fin.ext (by dsimp only; rw [Nat.mod_add_mod, show j.val + 1 + t = j.val + (t + 1) by omega])
    have hfull := prefSum_rotWord_full_w272 hK u t
    rw [hpref1, hQ1, hrot_add, hfull] at htel
    linear_combination htel
  have hv2_of_eq : ∀ (a b x y : ℕ), Odd x → Odd y → 2 ^ a * x = 2 ^ b * y → a = b := by
    intro a b x y hx hy heq_mul
    have hv1 : (2 ^ a * x).factorization 2 = a := by
      rw [Nat.factorization_mul (by positivity) (by rcases hx with ⟨m, hm⟩; omega), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by rcases hx with ⟨m, hm⟩; omega), add_zero]
    have hv2 : (2 ^ b * y).factorization 2 = b := by
      rw [Nat.factorization_mul (by positivity) (by rcases hy with ⟨m, hm⟩; omega), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by rcases hy with ⟨m, hm⟩; omega), add_zero]
    have := congrArg (fun n => n.factorization 2) heq_mul
    rwa [hv1, hv2] at this
  have hper : ∀ t : ℕ, Q_carry 3 K (rotWord (h + t) u) = Q_carry 3 K (rotWord t u) ∧
      u ⟨(h + t) % K, Nat.mod_lt _ hK⟩ = u ⟨t % K, Nat.mod_lt _ hK⟩ := by
    intro t
    induction t with
    | zero =>
      have hrot0 : rotWord 0 u = u := by
        ext j; unfold rotWord; congr 1; ext; simp [Nat.mod_eq_of_lt j.isLt]
      have hq : Q_carry 3 K (rotWord (h + 0) u) = Q_carry 3 K (rotWord 0 u) := by
        rw [Nat.add_zero, hrot0, heq]
      refine ⟨hq, ?_⟩
      have hs1 := hstep1 h; have hs0 := hstep1 0
      rw [hrot0] at hs0
      have hprod_z : (2 : ℤ) ^ u ⟨h % K, Nat.mod_lt h hK⟩ * (Q_carry 3 K (rotWord (h + 1) u) : ℤ) =
          (2 : ℤ) ^ u ⟨0 % K, Nat.mod_lt 0 hK⟩ * (Q_carry 3 K (rotWord 1 u) : ℤ) := by linarith
      have hprod_nat : 2 ^ u ⟨h % K, Nat.mod_lt h hK⟩ * Q_carry 3 K (rotWord (h + 1) u) =
          2 ^ u ⟨0 % K, Nat.mod_lt 0 hK⟩ * Q_carry 3 K (rotWord 1 u) := by exact_mod_cast hprod_z
      simpa using hv2_of_eq _ _ _ _ (hQ_odd (h + 1)) (hQ_odd 1) hprod_nat
    | succ t iht =>
      have hs1 := hstep1 (h + t); have hs2 := hstep1 t
      rw [iht.1, iht.2] at hs1
      have hq_succ : Q_carry 3 K (rotWord (h + (t + 1)) u) = Q_carry 3 K (rotWord (t + 1) u) := by
        have hmul_z : (2 : ℤ) ^ u ⟨t % K, Nat.mod_lt t hK⟩ * (Q_carry 3 K (rotWord (h + t + 1) u) : ℤ) =
            (2 : ℤ) ^ u ⟨t % K, Nat.mod_lt t hK⟩ * (Q_carry 3 K (rotWord (t + 1) u) : ℤ) := by linarith
        have hmul_nat : 2 ^ u ⟨t % K, Nat.mod_lt t hK⟩ * Q_carry 3 K (rotWord (h + t + 1) u) =
            2 ^ u ⟨t % K, Nat.mod_lt t hK⟩ * Q_carry 3 K (rotWord (t + 1) u) := by exact_mod_cast hmul_z
        simpa [Nat.add_assoc] using
          Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ u ⟨t % K, Nat.mod_lt t hK⟩) hmul_nat
      refine ⟨hq_succ, ?_⟩
      have hs3 := hstep1 (h + (t + 1)); have hs4 := hstep1 (t + 1)
      rw [hq_succ] at hs3
      have hprod_z : (2 : ℤ) ^ u ⟨(h + (t + 1)) % K, Nat.mod_lt _ hK⟩ *
            (Q_carry 3 K (rotWord (h + (t + 1) + 1) u) : ℤ) =
          (2 : ℤ) ^ u ⟨(t + 1) % K, Nat.mod_lt _ hK⟩ *
            (Q_carry 3 K (rotWord (t + 1 + 1) u) : ℤ) := by linarith
      have hprod_nat : 2 ^ u ⟨(h + (t + 1)) % K, Nat.mod_lt _ hK⟩ *
            Q_carry 3 K (rotWord (h + (t + 1) + 1) u) =
          2 ^ u ⟨(t + 1) % K, Nat.mod_lt _ hK⟩ *
            Q_carry 3 K (rotWord (t + 1 + 1) u) := by exact_mod_cast hprod_z
      exact hv2_of_eq _ _ _ _ (hQ_odd (h + (t + 1) + 1)) (hQ_odd (t + 1 + 1)) hprod_nat
  apply hprim h hh1 hhK
  ext j; unfold rotWord
  have := (hper j.val).2
  simpa [Nat.add_comm, Nat.mod_eq_of_lt j.isLt] using this

private lemma prim_rotWord_w272 {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ) (s : ℕ)
    (hprim : ∀ h : ℕ, 1 ≤ h → h < K → rotWord h w ≠ w) :
    ∀ h : ℕ, 1 ≤ h → h < K → rotWord h (rotWord s w) ≠ rotWord s w := by
  intro h hh1 hhK heq_rot
  apply hprim h hh1 hhK
  ext j
  have hval := congrFun heq_rot ⟨(j.val + K - s % K) % K, Nat.mod_lt _ hK⟩
  unfold rotWord at hval ⊢
  have hs_lt : s % K < K := Nat.mod_lt s hK
  have hidx1 : (((j.val + K - s % K) % K + h) % K + s) % K = (j.val + h) % K := by
    have h1 : (((j.val + K - s % K) % K + h) % K + s) % K =
        (j.val + K - s % K + h + s % K) % K := by simp only [Nat.add_mod, Nat.mod_mod]
    rw [h1, show j.val + K - s % K + h + s % K = (j.val + h) + K by omega, Nat.add_mod_right]
  have hidx2 : ((j.val + K - s % K) % K + s) % K = j.val := by
    have h1 : ((j.val + K - s % K) % K + s) % K = (j.val + K - s % K + s % K) % K := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [h1, show j.val + K - s % K + s % K = j.val + K by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]
  have hw1 : w ⟨(((j.val + K - s % K) % K + h) % K + s) % K, Nat.mod_lt _ hK⟩ =
      w ⟨(j.val + h) % K, Nat.mod_lt _ hK⟩ := by congr 1; exact Fin.ext hidx1
  have hw2 : w ⟨((j.val + K - s % K) % K + s) % K, Nat.mod_lt _ hK⟩ = w j := by
    congr 1; exact Fin.ext hidx2
  rw [hw1, hw2] at hval; exact hval

/-- **Pillar 1, Theorem 1 (`theorem_repeated_factor_orbit_subtraction`).**
1-Line Repeated-Factor Orbit-Subtraction Identity (Wave 271C Theorem 1(1), BOTH `3x + 1` and `3x - 1`!):
For ANY primitive positive cycle word `w : Fin K → ℕ` (`2^S ≠ 3^K`, `D = |2^S - 3^K| ∣ Q_carry 3 K w`)
and ANY two distinct positions `s₁ ≠ s₂` sharing the same length-`g` cyclic factor (`g ≤ K`),
letting `x t := Q_carry 3 K (rotWord t w) / D` and `A_g := prefSum (rotWord s₁.val w) g`:
1. `(2 : ℤ)^A_g * (x (s₂ + g) - x (s₁ + g)) = (3 : ℤ)^g * (x s₂ - x s₁)`,
2. `x s₂ ≠ x s₁` and `x (s₂ + g) ≠ x (s₁ + g)`,
3. `(2 : ℤ)^(A_g + 1) ∣ (x s₂ - x s₁)` and `(2 * (3 : ℤ)^g) ∣ (x (s₂ + g) - x (s₁ + g))`,
4. `2 * 3^g < max (x (s₁ + g)) (x (s₂ + g))`! -/
theorem theorem_repeated_factor_orbit_subtraction
    (K g : ℕ) (hK : 0 < K) (hg : g ≤ K) (w : Fin K → ℕ)
    (hw_pos : ∀ j : Fin K, 1 ≤ w j)
    (hne_pow : (2 : ℤ) ^ prefSum w K ≠ (3 : ℤ) ^ K)
    (hdvd : Int.natAbs ((2 : ℤ) ^ prefSum w K - (3 : ℤ) ^ K) ∣ Q_carry 3 K w)
    (hprim : ∀ h : ℕ, 1 ≤ h → h < K → rotWord h w ≠ w)
    (s₁ s₂ : Fin K) (hs_ne : s₁ ≠ s₂)
    (hrep : cyclicFactor hK w g s₁ = cyclicFactor hK w g s₂) :
    let D := Int.natAbs ((2 : ℤ) ^ prefSum w K - (3 : ℤ) ^ K)
    let x : ℕ → ℕ := fun t => Q_carry 3 K (rotWord t w) / D
    let A_g := prefSum (rotWord s₁.val w) g
    (2 : ℤ) ^ A_g * ((x (s₂.val + g) : ℤ) - (x (s₁.val + g) : ℤ)) =
      (3 : ℤ) ^ g * ((x s₂.val : ℤ) - (x s₁.val : ℤ)) ∧
    (x s₂.val : ℤ) ≠ (x s₁.val : ℤ) ∧
    (x (s₂.val + g) : ℤ) ≠ (x (s₁.val + g) : ℤ) ∧
    (2 : ℤ) ^ (A_g + 1) ∣ ((x s₂.val : ℤ) - (x s₁.val : ℤ)) ∧
    (2 * (3 : ℤ) ^ g) ∣ ((x (s₂.val + g) : ℤ) - (x (s₁.val + g) : ℤ)) ∧
    2 * 3 ^ g < max (x (s₁.val + g)) (x (s₂.val + g)) := by
  intro D x A_g
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne_pow)
  have hD_dvd : ∀ t : ℕ, D ∣ Q_carry 3 K (rotWord t w) :=
    dvd_Q_carry_rotWord_both_w272 hK w hw_pos hdvd
  have hDx : ∀ t : ℕ, D * x t = Q_carry 3 K (rotWord t w) :=
    fun t => Nat.mul_div_cancel' (hD_dvd t)
  have hQ_odd : ∀ t : ℕ, Odd (Q_carry 3 K (rotWord t w)) := Q_carry_odd_w272 hK w hw_pos
  have hx_odd : ∀ t : ℕ, Odd (x t) := by
    intro t
    have hmul : Odd (D * x t) := by rw [hDx t]; exact hQ_odd t
    exact (Nat.odd_mul.mp hmul).2
  have hx_pos : ∀ t : ℕ, 1 ≤ x t := by
    intro t; rcases hx_odd t with ⟨m, hm⟩; omega
  have hpref_agree : prefixWord g hg (rotWord s₁.val w) = prefixWord g hg (rotWord s₂.val w) := by
    ext i
    have hi := congrFun hrep i
    unfold cyclicFactor at hi
    unfold prefixWord rotWord
    simpa [Nat.add_comm] using hi
  have hAg_eq : prefSum (rotWord s₂.val w) g = A_g := by
    dsimp only [A_g]; unfold prefSum
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjg : j.val < g := (Finset.mem_filter.mp hj).2
    have h1 := congrFun hpref_agree ⟨j.val, hjg⟩
    unfold prefixWord at h1
    exact h1.symm
  have htel1 := Q_carry_shift_telescope_w272 hK (rotWord s₁.val w) g hg
  have htel2 := Q_carry_shift_telescope_w272 hK (rotWord s₂.val w) g hg
  have hrot_add : ∀ s : ℕ, rotWord g (rotWord s w) = rotWord (s + g) w := by
    intro s; ext j; unfold rotWord; congr 1
    exact Fin.ext (by dsimp only; rw [Nat.mod_add_mod, show j.val + g + s = j.val + (s + g) by omega])
  rw [hrot_add s₁.val, prefSum_rotWord_full_w272 hK w s₁.val] at htel1
  rw [hrot_add s₂.val, prefSum_rotWord_full_w272 hK w s₂.val, hAg_eq, ← hpref_agree] at htel2
  have hsub_Q : (2 : ℤ) ^ A_g * ((Q_carry 3 K (rotWord (s₂.val + g) w) : ℤ) -
        (Q_carry 3 K (rotWord (s₁.val + g) w) : ℤ)) =
      (3 : ℤ) ^ g * ((Q_carry 3 K (rotWord s₂.val w) : ℤ) -
        (Q_carry 3 K (rotWord s₁.val w) : ℤ)) := by
    linear_combination htel2 - htel1
  have hDx_z : ∀ t : ℕ, (Q_carry 3 K (rotWord t w) : ℤ) = (D : ℤ) * (x t : ℤ) :=
    fun t => by exact_mod_cast (hDx t).symm
  rw [hDx_z (s₂.val + g), hDx_z (s₁.val + g), hDx_z s₂.val, hDx_z s₁.val] at hsub_Q
  have hid : (2 : ℤ) ^ A_g * ((x (s₂.val + g) : ℤ) - (x (s₁.val + g) : ℤ)) =
      (3 : ℤ) ^ g * ((x s₂.val : ℤ) - (x s₁.val : ℤ)) := by
    refine mul_left_cancel₀ (by exact_mod_cast hD_pos.ne' : (D : ℤ) ≠ 0) ?_
    linear_combination hsub_Q
  have hx_ne : (x s₂.val : ℤ) ≠ (x s₁.val : ℤ) := by
    intro heq
    have hq_eq : Q_carry 3 K (rotWord s₂.val w) = Q_carry 3 K (rotWord s₁.val w) := by
      have : x s₂.val = x s₁.val := by exact_mod_cast heq
      rw [← hDx s₂.val, ← hDx s₁.val, this]
    set h := (s₂.val + K - s₁.val) % K
    have hh1 : 1 ≤ h := by
      by_contra h0
      have hmod0 : (s₂.val + K - s₁.val) % K = 0 := by omega
      have hlt1 := s₁.isLt; have hlt2 := s₂.isLt
      have hval_eq : s₂.val = s₁.val := by
        by_cases hle : s₁.val ≤ s₂.val
        · have : s₂.val + K - s₁.val = K + (s₂.val - s₁.val) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod0; omega
        · have : s₂.val + K - s₁.val < K := by omega
          rw [Nat.mod_eq_of_lt this] at hmod0; omega
      exact hs_ne (Fin.ext hval_eq.symm)
    have hhK : h < K := Nat.mod_lt _ hK
    have hrot_h : rotWord h (rotWord s₁.val w) = rotWord s₂.val w := by
      ext j; unfold rotWord; congr 1; apply Fin.ext; dsimp only
      have h1 : ((j.val + h) % K + s₁.val) % K = (j.val + (s₂.val + K - s₁.val) + s₁.val) % K := by
        simp only [h, Nat.add_mod, Nat.mod_mod]
      have hlt1 := s₁.isLt
      rw [h1, show j.val + (s₂.val + K - s₁.val) + s₁.val = (j.val + s₂.val) + K by omega,
        Nat.add_mod_right]
    rw [← hrot_h] at hq_eq
    exact Q_carry_rot_ne_of_primitive_both_w272 hK (rotWord s₁.val w) (fun j => hw_pos _)
      (prim_rotWord_w272 hK w s₁.val hprim) h hh1 hhK hq_eq
  have hxg_ne : (x (s₂.val + g) : ℤ) ≠ (x (s₁.val + g) : ℤ) := by
    intro heq
    rw [heq, sub_self, mul_zero] at hid
    have h3ne : (3 : ℤ) ^ g ≠ 0 := by positivity
    have hsub0 : (x s₂.val : ℤ) - (x s₁.val : ℤ) = 0 := by
      rcases mul_eq_zero.mp hid.symm with h | h
      · exact absurd h h3ne
      · exact h
    exact hx_ne (sub_eq_zero.mp hsub0)
  have h2dvd_diff : ∀ t₁ t₂ : ℕ, (2 : ℤ) ∣ ((x t₂ : ℤ) - (x t₁ : ℤ)) := by
    intro t₁ t₂
    rcases hx_odd t₁ with ⟨a, ha⟩; rcases hx_odd t₂ with ⟨b, hb⟩
    refine ⟨(b : ℤ) - (a : ℤ), ?_⟩; omega
  have h2Ag_dvd : (2 : ℤ) ^ (A_g + 1) ∣ ((x s₂.val : ℤ) - (x s₁.val : ℤ)) := by
    rcases h2dvd_diff (s₁.val + g) (s₂.val + g) with ⟨m, hm⟩
    have hdvd_rhs : (2 : ℤ) ^ (A_g + 1) ∣ (3 : ℤ) ^ g * ((x s₂.val : ℤ) - (x s₁.val : ℤ)) := by
      rw [← hid, hm, pow_succ]; exact ⟨m, by ring⟩
    have hcop : IsCoprime ((2 : ℤ) ^ (A_g + 1)) ((3 : ℤ) ^ g) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_two_left.mpr (Odd.pow ⟨1, by norm_num⟩)).pow_left _)
    exact hcop.dvd_of_dvd_mul_left hdvd_rhs
  have h23g_dvd : (2 * (3 : ℤ) ^ g) ∣ ((x (s₂.val + g) : ℤ) - (x (s₁.val + g) : ℤ)) := by
    rcases h2dvd_diff s₁.val s₂.val with ⟨m, hm⟩
    have hdvd_lhs : (2 * (3 : ℤ) ^ g) ∣ (2 : ℤ) ^ A_g * ((x (s₂.val + g) : ℤ) - (x (s₁.val + g) : ℤ)) := by
      rw [hid, hm]; exact ⟨m, by ring⟩
    have h3g_dvd : (3 : ℤ) ^ g ∣ ((x (s₂.val + g) : ℤ) - (x (s₁.val + g) : ℤ)) := by
      have hcop : IsCoprime ((3 : ℤ) ^ g) ((2 : ℤ) ^ A_g) :=
        Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_two_right.mpr (Odd.pow ⟨1, by norm_num⟩)).pow_right _)
      have h1 : (3 : ℤ) ^ g ∣ (2 : ℤ) ^ A_g * ((x (s₂.val + g) : ℤ) - (x (s₁.val + g) : ℤ)) :=
        dvd_trans (dvd_mul_left _ _) hdvd_lhs
      exact hcop.dvd_of_dvd_mul_left h1
    have h2_dvd := h2dvd_diff (s₁.val + g) (s₂.val + g)
    have hcop23 : IsCoprime (2 : ℤ) ((3 : ℤ) ^ g) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr (Odd.pow ⟨1, by norm_num⟩))
    exact hcop23.mul_dvd h2_dvd h3g_dvd
  have hmax_gt : 2 * 3 ^ g < max (x (s₁.val + g)) (x (s₂.val + g)) := by
    have habs_ge : 2 * 3 ^ g ≤ Int.natAbs ((x (s₂.val + g) : ℤ) - (x (s₁.val + g) : ℤ)) := by
      have hne0 : (x (s₂.val + g) : ℤ) - (x (s₁.val + g) : ℤ) ≠ 0 := sub_ne_zero.mpr hxg_ne
      have hdvd_nat : 2 * 3 ^ g ∣ Int.natAbs ((x (s₂.val + g) : ℤ) - (x (s₁.val + g) : ℤ)) := by
        have h1 : (((2 * 3 ^ g : ℕ) : ℤ)) ∣ ((x (s₂.val + g) : ℤ) - (x (s₁.val + g) : ℤ)) := by
          push_cast; exact h23g_dvd
        exact Int.natCast_dvd.mp h1
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) hdvd_nat
    have hx1 := hx_pos (s₁.val + g)
    have hx2 := hx_pos (s₂.val + g)
    have habs_lt : Int.natAbs ((x (s₂.val + g) : ℤ) - (x (s₁.val + g) : ℤ)) <
        max (x (s₁.val + g)) (x (s₂.val + g)) := by
      omega
    omega
  exact ⟨hid, hx_ne, hxg_ne, h2Ag_dvd, h23g_dvd, hmax_gt⟩

private lemma wordOsc_nonneg_w272 {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ) :
    0 ≤ wordOsc hK w := by
  unfold wordOsc
  have h1 := Finset.le_sup' (f := fun i : Fin K => prefDev w (prefSum w K) i.val) (Finset.mem_univ (⟨0, hK⟩ : Fin K))
  have h2 := Finset.inf'_le (f := fun i : Fin K => prefDev w (prefSum w K) i.val) (Finset.mem_univ (⟨0, hK⟩ : Fin K))
  linarith

private lemma prefDev_sub_le_wordOsc_w272 {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ) (i j : Fin K) :
    prefDev w (prefSum w K) i.val - prefDev w (prefSum w K) j.val ≤ wordOsc hK w := by
  unfold wordOsc
  have h1 := Finset.le_sup' (f := fun m : Fin K => prefDev w (prefSum w K) m.val) (Finset.mem_univ i)
  have h2 := Finset.inf'_le (f := fun m : Fin K => prefDev w (prefSum w K) m.val) (Finset.mem_univ j)
  linarith

private lemma prefSum_rotWord_le_osc_w272 {K : ℕ} (hK : 0 < K) (w : Fin K → ℕ) (s : ℕ) (j : Fin K) :
    (prefSum (rotWord s w) j.val : ℝ) ≤ (j.val : ℝ) * (prefSum w K : ℝ) / (K : ℝ) + wordOsc hK w := by
  set S := prefSum w K
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hdev : ∀ m : Fin K, prefDev w S m.val - prefDev w S (s % K) ≤ wordOsc hK w :=
    fun m => prefDev_sub_le_wordOsc_w272 hK w m ⟨s % K, Nat.mod_lt s hK⟩
  have hp := prefSum_rotWord_w272 hK w s j.val (le_of_lt j.isLt)
  by_cases hle : s % K + j.val ≤ K
  · rw [ite_eq_left hle] at hp
    by_cases heqK : s % K + j.val = K
    · rw [heqK] at hp
      have h0 := hdev ⟨0, hK⟩
      unfold prefDev at h0; rw [prefSum_zero_w272] at h0; simp at h0
      have hpR : (prefSum (rotWord s w) j.val : ℝ) + (prefSum w (s % K) : ℝ) = (S : ℝ) := by
        exact_mod_cast hp
      have hK_eq : ((s % K : ℕ) : ℝ) + (j.val : ℝ) = (K : ℝ) := by exact_mod_cast heqK
      have hdiv : ((s % K : ℕ) : ℝ) * (S : ℝ) / (K : ℝ) + (j.val : ℝ) * (S : ℝ) / (K : ℝ) = (S : ℝ) := by
        rw [← add_div, ← add_mul, hK_eq, mul_div_cancel_left₀ _ hK_pos.ne']
      linarith
    · have hltK : s % K + j.val < K := by omega
      have hd := hdev ⟨s % K + j.val, hltK⟩
      unfold prefDev at hd
      have hpR : (prefSum (rotWord s w) j.val : ℝ) + (prefSum w (s % K) : ℝ) =
          (prefSum w (s % K + j.val) : ℝ) := by exact_mod_cast hp
      have hadd_r : ((s % K + j.val : ℕ) : ℝ) = ((s % K : ℕ) : ℝ) + (j.val : ℝ) := by push_cast; rfl
      rw [hadd_r] at hd; ring_nf at hd ⊢; linarith
  · rw [ite_eq_right hle] at hp
    have hlt2 : s % K + j.val - K < K := by have := Nat.mod_lt s hK; omega
    have hd := hdev ⟨s % K + j.val - K, hlt2⟩
    unfold prefDev at hd
    have hpR : (prefSum (rotWord s w) j.val : ℝ) + (prefSum w (s % K) : ℝ) =
        (S : ℝ) + (prefSum w (s % K + j.val - K) : ℝ) := by exact_mod_cast hp
    have hsub_r : ((s % K + j.val - K : ℕ) : ℝ) = ((s % K : ℕ) : ℝ) + (j.val : ℝ) - (K : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    rw [hsub_r] at hd
    have hdiv : (((s % K : ℕ) : ℝ) + (j.val : ℝ) - (K : ℝ)) * (S : ℝ) / (K : ℝ) =
        ((s % K : ℕ) : ℝ) * (S : ℝ) / (K : ℝ) + (j.val : ℝ) * (S : ℝ) / (K : ℝ) - (S : ℝ) := by
      field_simp [hK_pos.ne']
    rw [hdiv] at hd; linarith

private lemma Q_carry_upper_both_w272 {K : ℕ} (hK2 : 2 ≤ K) (w : Fin K → ℕ)
    (hne_pow : (2 : ℤ) ^ prefSum w K ≠ (3 : ℤ) ^ K) (s : ℕ) :
    (Q_carry 3 K (rotWord s w) : ℝ) <
      ((K : ℝ) / 3) * (2 : ℝ) ^ wordOsc (by omega : 0 < K) w *
        max ((2 : ℝ) ^ prefSum w K) ((3 : ℝ) ^ K) := by
  have hK : 0 < K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set S := prefSum w K
  set osc := wordOsc hK w
  have hosc_nn : 0 ≤ osc := wordOsc_nonneg_w272 hK w
  have hpow_ne_nat : 2 ^ S ≠ 3 ^ K := by
    intro h; exact hne_pow (by exact_mod_cast h)
  rcases lt_or_gt_of_ne hpow_ne_nat with h2lt3 | h3lt2
  · -- `3x - 1` case: `2^S < 3^K`, `max = 3^K`.
    have hmax : max ((2 : ℝ) ^ S) ((3 : ℝ) ^ K) = (3 : ℝ) ^ K :=
      max_eq_right (le_of_lt (by exact_mod_cast h2lt3))
    rw [hmax]
    have h2SK_lt3 : (2 : ℝ) ^ ((S : ℝ) / (K : ℝ)) < 3 := by
      have h1 : (2 : ℝ) ^ S < (3 : ℝ) ^ K := by exact_mod_cast h2lt3
      have h2 : ((2 : ℝ) ^ S) ^ (1 / (K : ℝ)) < ((3 : ℝ) ^ K) ^ (1 / (K : ℝ)) :=
        Real.rpow_lt_rpow (by positivity) h1 (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_one_div_cancel hK_pos.ne', Real.rpow_one] at h2
      simpa [div_eq_mul_inv] using h2
    have hterm_le : ∀ j : Fin K,
        (3 : ℝ) ^ (K - 1 - j.val) * (2 : ℝ) ^ prefSum (rotWord s w) j.val ≤
          (1 / 3 : ℝ) * (2 : ℝ) ^ osc * (3 : ℝ) ^ K := by
      intro j
      have h2le : (2 : ℝ) ^ prefSum (rotWord s w) j.val ≤
          (2 : ℝ) ^ osc * ((2 : ℝ) ^ ((S : ℝ) / (K : ℝ))) ^ j.val := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast ((2 : ℝ) ^ ((S : ℝ) / (K : ℝ))),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        have hpu := prefSum_rotWord_le_osc_w272 hK w s j
        have hrew : osc + (S : ℝ) / (K : ℝ) * (j.val : ℝ) = (j.val : ℝ) * (S : ℝ) / (K : ℝ) + osc := by ring
        rw [hrew]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hpu
      have hpow_le : ((2 : ℝ) ^ ((S : ℝ) / (K : ℝ))) ^ j.val ≤ (3 : ℝ) ^ j.val :=
        pow_le_pow_left₀ (by positivity) h2SK_lt3.le j.val
      have h3comb : (3 : ℝ) ^ (K - 1 - j.val) * (3 : ℝ) ^ j.val = (1 / 3 : ℝ) * (3 : ℝ) ^ K := by
        rw [← pow_add, show K - 1 - j.val + j.val = K - 1 by omega]
        have hK1 : (3 : ℝ) ^ K = 3 * (3 : ℝ) ^ (K - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        linarith
      calc (3 : ℝ) ^ (K - 1 - j.val) * (2 : ℝ) ^ prefSum (rotWord s w) j.val
          ≤ (3 : ℝ) ^ (K - 1 - j.val) * ((2 : ℝ) ^ osc * ((2 : ℝ) ^ ((S : ℝ) / (K : ℝ))) ^ j.val) :=
            mul_le_mul_of_nonneg_left h2le (by positivity)
        _ ≤ (3 : ℝ) ^ (K - 1 - j.val) * ((2 : ℝ) ^ osc * (3 : ℝ) ^ j.val) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ osc * ((3 : ℝ) ^ (K - 1 - j.val) * (3 : ℝ) ^ j.val) := by ring
        _ = (1 / 3 : ℝ) * (2 : ℝ) ^ osc * (3 : ℝ) ^ K := by rw [h3comb]; ring
    have hterm_lt1 : (3 : ℝ) ^ (K - 1 - (⟨1, by omega⟩ : Fin K).val) *
          (2 : ℝ) ^ prefSum (rotWord s w) (⟨1, by omega⟩ : Fin K).val <
        (1 / 3 : ℝ) * (2 : ℝ) ^ osc * (3 : ℝ) ^ K := by
      have h2le : (2 : ℝ) ^ prefSum (rotWord s w) 1 ≤
          (2 : ℝ) ^ osc * (2 : ℝ) ^ ((S : ℝ) / (K : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
        have hpu := prefSum_rotWord_le_osc_w272 hK w s ⟨1, by omega⟩
        simp only [Nat.cast_one, one_mul] at hpu
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hpu])
      have h3comb : (3 : ℝ) ^ (K - 1 - 1) * 3 = (1 / 3 : ℝ) * (3 : ℝ) ^ K := by
        have hK2' : (3 : ℝ) ^ K = 9 * (3 : ℝ) ^ (K - 2) := by
          have : (3 : ℝ) ^ K = (3 : ℝ) ^ (K - 2 + 2) := by congr 1; omega
          rw [this, pow_add]; ring
        have : K - 1 - 1 = K - 2 := by omega
        rw [this]; linarith
      calc (3 : ℝ) ^ (K - 1 - 1) * (2 : ℝ) ^ prefSum (rotWord s w) 1
          ≤ (3 : ℝ) ^ (K - 1 - 1) * ((2 : ℝ) ^ osc * (2 : ℝ) ^ ((S : ℝ) / (K : ℝ))) :=
            mul_le_mul_of_nonneg_left h2le (by positivity)
        _ < (3 : ℝ) ^ (K - 1 - 1) * ((2 : ℝ) ^ osc * 3) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h2SK_lt3 (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ osc * ((3 : ℝ) ^ (K - 1 - 1) * 3) := by ring
        _ = (1 / 3 : ℝ) * (2 : ℝ) ^ osc * (3 : ℝ) ^ K := by rw [h3comb]; ring
    unfold Q_carry; push_cast
    calc ∑ j : Fin K, (3 : ℝ) ^ (K - 1 - j.val) * (2 : ℝ) ^ prefSum (rotWord s w) j.val
        < ∑ _j : Fin K, (1 / 3 : ℝ) * (2 : ℝ) ^ osc * (3 : ℝ) ^ K :=
          Finset.sum_lt_sum (fun j _ => hterm_le j) ⟨⟨1, by omega⟩, Finset.mem_univ _, hterm_lt1⟩
      _ = ((K : ℝ) / 3) * (2 : ℝ) ^ osc * (3 : ℝ) ^ K := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · -- `3x + 1` case: `3^K < 2^S`, `max = 2^S`.
    have hmax : max ((2 : ℝ) ^ S) ((3 : ℝ) ^ K) = (2 : ℝ) ^ S :=
      max_eq_left (le_of_lt (by exact_mod_cast h3lt2))
    rw [hmax]
    have h3_lt_2SK : (3 : ℝ) < (2 : ℝ) ^ ((S : ℝ) / (K : ℝ)) := by
      have h1 : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast h3lt2
      have h2 : ((3 : ℝ) ^ K) ^ (1 / (K : ℝ)) < ((2 : ℝ) ^ S) ^ (1 / (K : ℝ)) :=
        Real.rpow_lt_rpow (by positivity) h1 (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_one_div_cancel hK_pos.ne', Real.rpow_one] at h2
      simpa [div_eq_mul_inv] using h2
    have hterm_lt : ∀ j : Fin K,
        (3 : ℝ) ^ (K - 1 - j.val) * (2 : ℝ) ^ prefSum (rotWord s w) j.val <
          (1 / 3 : ℝ) * (2 : ℝ) ^ osc * (2 : ℝ) ^ S := by
      intro j
      have h2le : (2 : ℝ) ^ prefSum (rotWord s w) j.val ≤
          (2 : ℝ) ^ osc * (2 : ℝ) ^ ((j.val : ℝ) * (S : ℝ) / (K : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
        have hpu := prefSum_rotWord_le_osc_w272 hK w s j
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hpu])
      have h3lt : (3 : ℝ) ^ (K - 1 - j.val) <
          (1 / 3 : ℝ) * (2 : ℝ) ^ (((K - j.val : ℕ) : ℝ) * (S : ℝ) / (K : ℝ)) := by
        have h3pow : (3 : ℝ) ^ (K - j.val) < (2 : ℝ) ^ (((K - j.val : ℕ) : ℝ) * (S : ℝ) / (K : ℝ)) := by
          have hpos_exp : 0 < K - j.val := by omega
          have h1 : (3 : ℝ) ^ (K - j.val) < ((2 : ℝ) ^ ((S : ℝ) / (K : ℝ))) ^ (K - j.val) :=
            pow_lt_pow_left₀ h3_lt_2SK (by norm_num) hpos_exp.ne'
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((S : ℝ) / (K : ℝ))), ← Real.rpow_mul (by norm_num)] at h1
          have hexp : (S : ℝ) / (K : ℝ) * ((K - j.val : ℕ) : ℝ) =
              ((K - j.val : ℕ) : ℝ) * (S : ℝ) / (K : ℝ) := by ring
          rwa [hexp] at h1
        have hsplit : (3 : ℝ) ^ (K - j.val) = 3 * (3 : ℝ) ^ (K - 1 - j.val) := by
          rw [← pow_succ', show (K - 1 - j.val) + 1 = K - j.val by omega]
        rw [hsplit] at h3pow; linarith
      have hprod_2S : (2 : ℝ) ^ (((K - j.val : ℕ) : ℝ) * (S : ℝ) / (K : ℝ)) *
          (2 : ℝ) ^ ((j.val : ℝ) * (S : ℝ) / (K : ℝ)) = (2 : ℝ) ^ S := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
        congr 1; rw [Nat.cast_sub (le_of_lt j.isLt)]; field_simp [hK_pos.ne']; ring
      calc (3 : ℝ) ^ (K - 1 - j.val) * (2 : ℝ) ^ prefSum (rotWord s w) j.val
          ≤ (3 : ℝ) ^ (K - 1 - j.val) * ((2 : ℝ) ^ osc * (2 : ℝ) ^ ((j.val : ℝ) * (S : ℝ) / (K : ℝ))) :=
            mul_le_mul_of_nonneg_left h2le (by positivity)
        _ < ((1 / 3 : ℝ) * (2 : ℝ) ^ (((K - j.val : ℕ) : ℝ) * (S : ℝ) / (K : ℝ))) *
            ((2 : ℝ) ^ osc * (2 : ℝ) ^ ((j.val : ℝ) * (S : ℝ) / (K : ℝ))) :=
            mul_lt_mul_of_pos_right h3lt (by positivity)
        _ = (1 / 3 : ℝ) * (2 : ℝ) ^ osc *
            ((2 : ℝ) ^ (((K - j.val : ℕ) : ℝ) * (S : ℝ) / (K : ℝ)) *
              (2 : ℝ) ^ ((j.val : ℝ) * (S : ℝ) / (K : ℝ))) := by ring
        _ = (1 / 3 : ℝ) * (2 : ℝ) ^ osc * (2 : ℝ) ^ S := by rw [hprod_2S]
    unfold Q_carry; push_cast
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    calc ∑ j : Fin K, (3 : ℝ) ^ (K - 1 - j.val) * (2 : ℝ) ^ prefSum (rotWord s w) j.val
        < ∑ _j : Fin K, (1 / 3 : ℝ) * (2 : ℝ) ^ osc * (2 : ℝ) ^ S :=
          Finset.sum_lt_sum_of_nonempty hne fun j _ => hterm_lt j
      _ = ((K : ℝ) / 3) * (2 : ℝ) ^ osc * (2 : ℝ) ^ S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Pillar 1, Theorem 2 (`theorem_universal_repeated_factor_cycle_wall`).**
Zero-Sturmian-reference Universal Repeated-Factor Exponential Cycle Wall (BOTH `3x + 1` and `3x - 1`!):
For ANY primitive positive cycle word `w : Fin K → ℕ` (`K ≥ 2`, `2^S ≠ 3^K`,
`|2^S - 3^K| ∣ Q_carry 3 K w`) containing ANY repeated cyclic factor of length `g ≤ K` at two
distinct positions `s₁ ≠ s₂`, letting `Λ = |S log 2 - K log 3|`:
`1 - Real.exp (-Λ) < ((K : ℝ) / 6) * (2 : ℝ)^(wordOsc hK w) * (3 : ℝ)^(-(g : ℝ))`! -/
theorem theorem_universal_repeated_factor_cycle_wall
    (K g : ℕ) (hK2 : 2 ≤ K) (hg : g ≤ K) (w : Fin K → ℕ)
    (hw_pos : ∀ j : Fin K, 1 ≤ w j)
    (hne_pow : (2 : ℤ) ^ prefSum w K ≠ (3 : ℤ) ^ K)
    (hdvd : Int.natAbs ((2 : ℤ) ^ prefSum w K - (3 : ℤ) ^ K) ∣ Q_carry 3 K w)
    (hprim : ∀ h : ℕ, 1 ≤ h → h < K → rotWord h w ≠ w)
    (s₁ s₂ : Fin K) (hs_ne : s₁ ≠ s₂)
    (hrep : cyclicFactor (by omega : 0 < K) w g s₁ = cyclicFactor (by omega : 0 < K) w g s₂) :
    1 - Real.exp (-|(prefSum w K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|) <
      ((K : ℝ) / 6) * (2 : ℝ) ^ wordOsc (by omega : 0 < K) w * (3 : ℝ) ^ (-(g : ℝ)) := by
  have hK : 0 < K := by omega
  set S := prefSum w K
  set D := Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K)
  set osc := wordOsc hK w
  have hsub := theorem_repeated_factor_orbit_subtraction K g hK hg w hw_pos hne_pow hdvd hprim s₁ s₂ hs_ne hrep
  have hmax_gt : 2 * 3 ^ g < max (Q_carry 3 K (rotWord (s₁.val + g) w) / D)
      (Q_carry 3 K (rotWord (s₂.val + g) w) / D) := hsub.2.2.2.2.2
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne_pow)
  have hD_dvd : ∀ t : ℕ, D ∣ Q_carry 3 K (rotWord t w) :=
    dvd_Q_carry_rotWord_both_w272 hK w hw_pos hdvd
  have hQ_max_gt : D * (2 * 3 ^ g) < max (Q_carry 3 K (rotWord (s₁.val + g) w))
      (Q_carry 3 K (rotWord (s₂.val + g) w)) := by
    have hmul : D * (2 * 3 ^ g) < D * max (Q_carry 3 K (rotWord (s₁.val + g) w) / D)
        (Q_carry 3 K (rotWord (s₂.val + g) w) / D) := Nat.mul_lt_mul_of_pos_left hmax_gt hD_pos
    rw [← Nat.mul_max_mul_left, Nat.mul_div_cancel' (hD_dvd _), Nat.mul_div_cancel' (hD_dvd _)] at hmul
    exact hmul
  have hQ_ub : (max (Q_carry 3 K (rotWord (s₁.val + g) w)) (Q_carry 3 K (rotWord (s₂.val + g) w)) : ℝ) <
      ((K : ℝ) / 3) * (2 : ℝ) ^ osc * max ((2 : ℝ) ^ S) ((3 : ℝ) ^ K) :=
    max_lt (Q_carry_upper_both_w272 hK2 w hne_pow (s₁.val + g))
      (Q_carry_upper_both_w272 hK2 w hne_pow (s₂.val + g))
  have hD_mul_lt : (D : ℝ) * (2 * (3 : ℝ) ^ g) <
      ((K : ℝ) / 3) * (2 : ℝ) ^ osc * max ((2 : ℝ) ^ S) ((3 : ℝ) ^ K) := by
    have h1 : (D : ℝ) * (2 * (3 : ℝ) ^ g) <
        (max (Q_carry 3 K (rotWord (s₁.val + g) w)) (Q_carry 3 K (rotWord (s₂.val + g) w)) : ℝ) := by
      exact_mod_cast hQ_max_gt
    exact lt_trans h1 hQ_ub
  have hlhs_eq : 1 - Real.exp (-|(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|) =
      (D : ℝ) / max ((2 : ℝ) ^ S) ((3 : ℝ) ^ K) := by
    have hpow_ne : 2 ^ S ≠ 3 ^ K := fun h => hne_pow (by exact_mod_cast h)
    rcases lt_or_gt_of_ne hpow_ne with h2lt3 | h3lt2
    · have hlog_neg : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 < 0 := by
        have h1 := Real.log_lt_log (by positivity) (by exact_mod_cast h2lt3 : (2 : ℝ) ^ S < (3 : ℝ) ^ K)
        rw [Real.log_pow, Real.log_pow] at h1; linarith
      rw [abs_of_neg hlog_neg, neg_neg,
        show (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 = Real.log ((2 : ℝ) ^ S / (3 : ℝ) ^ K) by
          rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow],
        Real.exp_log (by positivity),
        max_eq_right (le_of_lt (by exact_mod_cast h2lt3 : (2 : ℝ) ^ S < (3 : ℝ) ^ K))]
      have hD_val : (D : ℝ) = (3 : ℝ) ^ K - (2 : ℝ) ^ S := by
        have h1 : ((D : ℕ) : ℤ) = (3 : ℤ) ^ K - (2 : ℤ) ^ S := by
          dsimp only [D]; rw [← Int.natAbs_neg, Int.natAbs_of_nonneg]
          · ring
          · have : (2 : ℤ) ^ S < (3 : ℤ) ^ K := by exact_mod_cast h2lt3
            linarith
        exact_mod_cast h1
      rw [hD_val]; field_simp [(by positivity : (3 : ℝ) ^ K ≠ 0)]
    · have hlog_pos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
        have h1 := Real.log_lt_log (by positivity) (by exact_mod_cast h3lt2 : (3 : ℝ) ^ K < (2 : ℝ) ^ S)
        rw [Real.log_pow, Real.log_pow] at h1; linarith
      rw [abs_of_pos hlog_pos,
        show -((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) = Real.log ((3 : ℝ) ^ K / (2 : ℝ) ^ S) by
          rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; ring,
        Real.exp_log (by positivity),
        max_eq_left (le_of_lt (by exact_mod_cast h3lt2 : (3 : ℝ) ^ K < (2 : ℝ) ^ S))]
      have hD_val : (D : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
        have h1 : ((D : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ K := by
          dsimp only [D]; rw [Int.natAbs_of_nonneg]
          have : (3 : ℤ) ^ K < (2 : ℤ) ^ S := by exact_mod_cast h3lt2
          linarith
        exact_mod_cast h1
      rw [hD_val]; field_simp [(by positivity : (2 : ℝ) ^ S ≠ 0)]
  rw [hlhs_eq, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hM_pos : 0 < max ((2 : ℝ) ^ S) ((3 : ℝ) ^ K) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h3g_pos : (0 : ℝ) < (3 : ℝ) ^ g := by positivity
  rw [div_lt_iff₀ hM_pos]
  calc (D : ℝ) = (D : ℝ) * (2 * (3 : ℝ) ^ g) / (2 * (3 : ℝ) ^ g) := by
        field_simp [h3g_pos.ne']
    _ < (((K : ℝ) / 3) * (2 : ℝ) ^ osc * max ((2 : ℝ) ^ S) ((3 : ℝ) ^ K)) / (2 * (3 : ℝ) ^ g) :=
        div_lt_div_of_pos_right hD_mul_lt (by positivity)
    _ = ((K : ℝ) / 6) * (2 : ℝ) ^ osc * ((3 : ℝ) ^ g)⁻¹ * max ((2 : ℝ) ^ S) ((3 : ℝ) ^ K) := by
        field_simp [h3g_pos.ne']; ring

/-- **Pillar 1, Theorem 3 (`theorem_maximal_subword_complexity_unconditional`).**
Unconditional Maximal Subword Complexity `p_w(g) = K` (Wave 271C Theorem 1(2), ZERO `2^{71}` floor!):
Wired directly to `two_log_power_bound_fortysix_fifths`, EVERY primitive positive `3x ± 1` cycle
word `w : Fin K → ℕ` (`K ≥ 2`) has `K` pairwise distinct cyclic factors of length `g`
(`Function.Injective (cyclicFactor hK w g)` AND `subwordComplexity hK w g = K`) whenever
`(g : ℝ) ≥ (51 / 5 : ℝ) * (Real.log K / Real.log 3) + wordOsc hK w * (Real.log 2 / Real.log 3) + 371`! -/
theorem theorem_maximal_subword_complexity_unconditional
    (K g : ℕ) (hK2 : 2 ≤ K) (w : Fin K → ℕ)
    (hw_pos : ∀ j : Fin K, 1 ≤ w j)
    (hne_pow : (2 : ℤ) ^ prefSum w K ≠ (3 : ℤ) ^ K)
    (hdvd : Int.natAbs ((2 : ℤ) ^ prefSum w K - (3 : ℤ) ^ K) ∣ Q_carry 3 K w)
    (hprim : ∀ h : ℕ, 1 ≤ h → h < K → rotWord h w ≠ w)
    (hg_lo : (51 / 5 : ℝ) * (Real.log (K : ℝ) / Real.log 3) +
      wordOsc (by omega : 0 < K) w * (Real.log 2 / Real.log 3) + 371 ≤ (g : ℝ)) :
    Function.Injective (cyclicFactor (by omega : 0 < K) w g) ∧
    subwordComplexity (by omega : 0 < K) w g = K := by
  have hK : 0 < K := by omega
  have hinj : Function.Injective (cyclicFactor hK w g) := by
    intro s₁ s₂ hrep
    by_contra hs_ne
    by_cases hgK : g ≤ K
    · set S := prefSum w K
      set Λ : ℝ := |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hwall := theorem_universal_repeated_factor_cycle_wall K g hK2 hgK w hw_pos hne_pow hdvd hprim s₁ s₂ hs_ne hrep
      have h2log := Collatz.Theory.RhinWuTwoLogAndHermitePade.two_log_power_bound_fortysix_fifths S K (by omega)
      have hΛ_pos : 0 < Λ := by
        dsimp only [Λ]
        exact lt_of_lt_of_le (by positivity) h2log
      have h1mexp_ge : 1 / (2 * (10 : ℝ) ^ 176 * (K : ℝ) ^ ((46 : ℝ) / 5)) ≤ 1 - Real.exp (-Λ) := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
        have hKpow1 : (1 : ℝ) ≤ (K : ℝ) ^ ((46 : ℝ) / 5) := Real.one_le_rpow hK1 (by norm_num)
        by_cases hΛ1 : 1 ≤ Λ
        · have hexp_le : Real.exp (-Λ) ≤ 1 / 2 := by
            calc Real.exp (-Λ) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
              _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
              _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
              _ = 1 / 2 := by norm_num
          have hsmall : 1 / (2 * (10 : ℝ) ^ 176 * (K : ℝ) ^ ((46 : ℝ) / 5)) ≤ 1 / 2 := by
            refine one_div_le_one_div_of_le (by norm_num) ?_
            have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ 176 := by norm_num
            nlinarith
          linarith
        · push Not at hΛ1
          have hexp_ge : 1 + Λ ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
          have hinv : Real.exp (-Λ) ≤ 1 / (1 + Λ) := by
            rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) hexp_ge
          have hfrac : Λ / 2 ≤ 1 - 1 / (1 + Λ) := by
            rw [show 1 - 1 / (1 + Λ) = Λ / (1 + Λ) by field_simp [(by linarith : 1 + Λ ≠ 0)]; ring]
            exact div_le_div_of_nonneg_left hΛ_pos.le (by linarith) (by linarith)
          have hhalf : 1 / (2 * (10 : ℝ) ^ 176 * (K : ℝ) ^ ((46 : ℝ) / 5)) ≤ Λ / 2 := by
            have : 1 / (2 * (10 : ℝ) ^ 176 * (K : ℝ) ^ ((46 : ℝ) / 5)) =
                (1 / ((10 : ℝ) ^ 176 * (K : ℝ) ^ ((46 : ℝ) / 5))) / 2 := by ring
            rw [this]; linarith
          linarith
      have h3g_lt : (3 : ℝ) ^ (g : ℝ) <
          (10 : ℝ) ^ 176 * (K : ℝ) ^ ((51 : ℝ) / 5) * (2 : ℝ) ^ wordOsc hK w := by
        have hlt := lt_of_le_of_lt h1mexp_ge hwall
        rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv] at hlt
        have hmul := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hlt
        have hK_comb : (K : ℝ) * (K : ℝ) ^ ((46 : ℝ) / 5) = (K : ℝ) ^ ((51 : ℝ) / 5) := by
          have h1 : (K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ ((46 : ℝ) / 5) = (K : ℝ) ^ ((51 : ℝ) / 5) := by
            rw [← Real.rpow_add hK_pos]; congr 1; norm_num
          rwa [Real.rpow_one] at h1
        have hrew : ((K : ℝ) / 6) * (2 : ℝ) ^ wordOsc hK w *
            (2 * (10 : ℝ) ^ 176 * (K : ℝ) ^ ((46 : ℝ) / 5)) =
            (1 / 3 : ℝ) * ((10 : ℝ) ^ 176 * ((K : ℝ) * (K : ℝ) ^ ((46 : ℝ) / 5)) *
              (2 : ℝ) ^ wordOsc hK w) := by ring
        rw [one_mul, hrew, hK_comb] at hmul
        nlinarith [show (0 : ℝ) < (10 : ℝ) ^ 176 * (K : ℝ) ^ ((51 : ℝ) / 5) * (2 : ℝ) ^ wordOsc hK w by positivity]
      have hlog_lt := Real.log_lt_log (by positivity) h3g_lt
      rw [Real.log_rpow (by norm_num),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_rpow hK_pos, Real.log_rpow (by norm_num)] at hlog_lt
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have h10_lt : 3 * Real.log 10 < 10 * Real.log 2 := by
        have h := Real.log_lt_log (by positivity) (by norm_num : (10 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (10 : ℕ))
        rw [Real.log_pow, Real.log_pow] at h; push_cast at h; exact h
      have h2_lt_3 : 19 * Real.log 2 < 12 * Real.log 3 := by
        have h := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (19 : ℕ) < (3 : ℝ) ^ (12 : ℕ))
        rw [Real.log_pow, Real.log_pow] at h; push_cast at h; exact h
      have h176_lt : ((176 : ℕ) : ℝ) * Real.log 10 < 371 * Real.log 3 := by
        push_cast; linarith
      have hg_mul : (51 / 5 : ℝ) * Real.log (K : ℝ) + wordOsc hK w * Real.log 2 + 371 * Real.log 3 ≤
          (g : ℝ) * Real.log 3 := by
        have h1 := mul_le_mul_of_nonneg_right hg_lo hlog3_pos.le
        have hrew : ((51 / 5 : ℝ) * (Real.log (K : ℝ) / Real.log 3) +
            wordOsc hK w * (Real.log 2 / Real.log 3) + 371) * Real.log 3 =
            (51 / 5 : ℝ) * Real.log (K : ℝ) + wordOsc hK w * Real.log 2 + 371 * Real.log 3 := by
          field_simp [hlog3_pos.ne']
        rwa [hrew] at h1
      linarith
    · -- `g > K`: repeated factor of length `g > K` forces `rotWord h w = w`, contradicting primitivity!
      have hKg : K < g := by omega
      set h := (s₂.val + K - s₁.val) % K
      have hh1 : 1 ≤ h := by
        by_contra h0
        have hmod0 : (s₂.val + K - s₁.val) % K = 0 := by omega
        have hlt1 := s₁.isLt; have hlt2 := s₂.isLt
        have hval_eq : s₂.val = s₁.val := by
          by_cases hle : s₁.val ≤ s₂.val
          · have : s₂.val + K - s₁.val = K + (s₂.val - s₁.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod0; omega
          · have : s₂.val + K - s₁.val < K := by omega
            rw [Nat.mod_eq_of_lt this] at hmod0; omega
        exact hs_ne (Fin.ext hval_eq.symm)
      have hhK : h < K := Nat.mod_lt _ hK
      have hrot_eq : rotWord h (rotWord s₁.val w) = rotWord s₁.val w := by
        ext j
        have hjg : j.val < g := lt_trans j.isLt hKg
        have hrep_j := congrFun hrep ⟨j.val, hjg⟩
        unfold cyclicFactor at hrep_j
        unfold rotWord
        have h1 : ((j.val + h) % K + s₁.val) % K = (s₂.val + j.val) % K := by
          have ha : ((j.val + h) % K + s₁.val) % K = (j.val + (s₂.val + K - s₁.val) + s₁.val) % K := by
            simp only [h, Nat.add_mod, Nat.mod_mod]
          have hlt1 := s₁.isLt
          rw [ha, show j.val + (s₂.val + K - s₁.val) + s₁.val = (s₂.val + j.val) + K by omega,
            Nat.add_mod_right]
        have h2 : (j.val + s₁.val) % K = (s₁.val + j.val) % K := by rw [Nat.add_comm]
        have hw1 : w ⟨((j.val + h) % K + s₁.val) % K, Nat.mod_lt _ hK⟩ =
            w ⟨(s₂.val + j.val) % K, Nat.mod_lt _ hK⟩ := by congr 1; exact Fin.ext h1
        have hw2 : w ⟨(j.val + s₁.val) % K, Nat.mod_lt _ hK⟩ =
            w ⟨(s₁.val + j.val) % K, Nat.mod_lt _ hK⟩ := by congr 1; exact Fin.ext h2
        rw [hw1, hw2]; exact hrep_j.symm
      exact prim_rotWord_w272 hK w s₁.val hprim h hh1 hhK hrot_eq
  refine ⟨hinj, ?_⟩
  unfold subwordComplexity
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-! ### Part 1D: `100%` Zero-Exception Deterministic Linear-Swap-Shell Exclusion (Theorem 4) -/

/-- Monotone `{0, 1}` step-function counting: `sturmWord K S` has `≤ g + 1` distinct cyclic
factors of length `g` (for BOTH coprime and non-coprime `(K, S)`!). -/
private lemma sturmWord_subwordComplexity_le_w272 (K S g : ℕ) (hK : 0 < K) :
    subwordComplexity hK (sturmWord K S) g ≤ g + 1 := by
  -- Express `cyclicFactor hK (sturmWord K S) g s` purely as a function of `r = (s * S) % K ∈ Fin K`.
  let baseFac : ℕ → (Fin g → ℕ) := fun r i =>
    ((r + (i.val + 1) * S) / K) - ((r + i.val * S) / K)
  have hfac_eq : ∀ s : Fin K, cyclicFactor hK (sturmWord K S) g s = baseFac ((s.val * S) % K) := by
    intro s; ext i
    unfold cyclicFactor sturmWord sturmPrefix baseFac; dsimp only
    have hstep : ∀ n : ℕ, ((n + 1) * S) / K - (n * S) / K =
        ((n % K + 1) * S) / K - ((n % K) * S) / K := by
      intro n
      have hq := Nat.div_add_mod n K
      have h1 : n * S = K * ((n / K) * S) + (n % K) * S := by nlinarith
      have h2 : (n + 1) * S = K * ((n / K) * S) + (n % K + 1) * S := by nlinarith
      rw [h1, h2, Nat.mul_add_div hK, Nat.mul_add_div hK]; omega
    rw [← hstep (s.val + i.val)]
    have hq := Nat.div_add_mod (s.val * S) K
    have h1 : (s.val + i.val) * S = K * ((s.val * S) / K) + ((s.val * S) % K + i.val * S) := by nlinarith
    have h2 : (s.val + i.val + 1) * S = K * ((s.val * S) / K) + ((s.val * S) % K + (i.val + 1) * S) := by nlinarith
    rw [h1, h2, Nat.mul_add_div hK, Nat.mul_add_div hK]; omega
  -- `baseFac r` is uniquely determined by the monotone boolean vector `v r j := (r + (j + 1) * S) / K`.
  let prefVec : ℕ → (Fin g → ℕ) := fun r j => (r + (j.val + 1) * S) / K
  have hbase_from_vec : ∀ r₁ r₂ : ℕ, r₁ < K → r₂ < K → prefVec r₁ = prefVec r₂ → baseFac r₁ = baseFac r₂ := by
    intro r₁ r₂ hr1 hr2 hveq; ext i
    dsimp only [baseFac]
    have hhi : (r₁ + (i.val + 1) * S) / K = (r₂ + (i.val + 1) * S) / K := congrFun hveq i
    have hlo : (r₁ + i.val * S) / K = (r₂ + i.val * S) / K := by
      cases hi0 : i.val with
      | zero => simp [Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2]
      | succ m =>
        have := congrFun hveq ⟨m, by omega⟩
        simpa [prefVec, hi0] using this
    rw [hhi, hlo]
  -- Count `card (image prefVec (range K)) ≤ 1 + #{r < K - 1 | prefVec (r + 1) ≠ prefVec r}`.
  have hjump_card : ∀ n : ℕ, 1 ≤ n →
      ((Finset.range n).image prefVec).card ≤
        1 + ((Finset.range (n - 1)).filter (fun r => prefVec (r + 1) ≠ prefVec r)).card := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m =>
        have hih := ih (by omega)
        have hrew1 : Finset.range (m + 2) = insert (m + 1) (Finset.range (m + 1)) := Finset.range_add_one
        have hrew2 : Finset.range (m + 2 - 1) = insert m (Finset.range m) := by
          simpa using (Finset.range_add_one (n := m))
        rw [hrew1, Finset.image_insert, hrew2, Finset.filter_insert]
        by_cases hneq : prefVec (m + 1) ≠ prefVec m
        · rw [ite_eq_left hneq]
          have hcard_rhs : (insert m ((Finset.range m).filter (fun r => prefVec (r + 1) ≠ prefVec r))).card =
              ((Finset.range m).filter (fun r => prefVec (r + 1) ≠ prefVec r)).card + 1 :=
            Finset.card_insert_of_notMem (by simp)
          have h1 := Finset.card_insert_le (prefVec (m + 1)) ((Finset.range (m + 1)).image prefVec)
          rw [hcard_rhs]; simp only [Nat.add_sub_cancel] at hih; omega
        · push Not at hneq
          rw [ite_eq_right (not_not.mpr hneq)]
          have hmem : prefVec (m + 1) ∈ (Finset.range (m + 1)).image prefVec := by
            rw [hneq]; exact Finset.mem_image_of_mem prefVec (Finset.mem_range.mpr (by omega))
          rw [Finset.insert_eq_of_mem hmem]; exact hih
  -- Each coordinate `j : Fin g` can jump at most once on `0 ≤ r < K - 1`!
  have hcoord_jump : ∀ j : Fin g,
      ((Finset.range (K - 1)).filter (fun r => prefVec (r + 1) j ≠ prefVec r j)).card ≤ 1 := by
    intro j
    rw [Finset.card_le_one]
    intro r₁ hr₁ r₂ hr₂
    have ⟨hr1_lt, hne1⟩ := Finset.mem_filter.mp hr₁
    have ⟨hr2_lt, hne2⟩ := Finset.mem_filter.mp hr₂
    rw [Finset.mem_range] at hr1_lt hr2_lt
    -- For `r < K - 1`, `prefVec (r + 1) j ≠ prefVec r j ↔ (r + (j + 1) * S) % K = K - 1`.
    have hchar : ∀ r < K - 1, prefVec (r + 1) j ≠ prefVec r j → (r + (j.val + 1) * S) % K = K - 1 := by
      intro r _ hne
      dsimp only [prefVec] at hne
      have hdiv := Nat.div_add_mod (r + (j.val + 1) * S) K
      have hmod_lt := Nat.mod_lt (r + (j.val + 1) * S) hK
      by_contra hne_K1
      have hle : (r + (j.val + 1) * S) % K + 1 < K := by omega
      have hrew : r + 1 + (j.val + 1) * S =
          K * ((r + (j.val + 1) * S) / K) + ((r + (j.val + 1) * S) % K + 1) := by omega
      rw [hrew, Nat.mul_add_div hK, Nat.div_eq_of_lt hle, add_zero] at hne
      exact hne rfl
    have hc1 := hchar r₁ hr1_lt hne1
    have hc2 := hchar r₂ hr2_lt hne2
    -- Since `0 ≤ r₁, r₂ < K` and `r₁ + c ≡ r₂ + c (mod K)`, we have `r₁ = r₂`.
    have hmod_eq : (r₁ + (j.val + 1) * S) % K = (r₂ + (j.val + 1) * S) % K := hc1.trans hc2.symm
    have hz : ((r₁ : ZMod K) + (((j.val + 1) * S : ℕ) : ZMod K)) =
        ((r₂ : ZMod K) + (((j.val + 1) * S : ℕ) : ZMod K)) := by
      have : (((r₁ + (j.val + 1) * S : ℕ) : ZMod K)) = (((r₂ + (j.val + 1) * S : ℕ) : ZMod K)) := by
        rw [ZMod.natCast_eq_natCast_iff']; exact hmod_eq
      simpa using this
    have hz' : (r₁ : ZMod K) = (r₂ : ZMod K) := add_right_cancel hz
    have hv := congrArg ZMod.val hz'
    have : NeZero K := ⟨by omega⟩
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  have htot_jumps : ((Finset.range (K - 1)).filter (fun r => prefVec (r + 1) ≠ prefVec r)).card ≤ g := by
    have hsub : (Finset.range (K - 1)).filter (fun r => prefVec (r + 1) ≠ prefVec r) ⊆
        Finset.univ.biUnion (fun j : Fin g =>
          (Finset.range (K - 1)).filter (fun r => prefVec (r + 1) j ≠ prefVec r j)) := by
      intro r hr
      have ⟨hr_lt, hne⟩ := Finset.mem_filter.mp hr
      have ⟨j, hj⟩ : ∃ j : Fin g, prefVec (r + 1) j ≠ prefVec r j := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hr_lt, hj⟩⟩
    calc _ ≤ (Finset.univ.biUnion (fun j : Fin g =>
              (Finset.range (K - 1)).filter (fun r => prefVec (r + 1) j ≠ prefVec r j))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ j : Fin g, ((Finset.range (K - 1)).filter (fun r => prefVec (r + 1) j ≠ prefVec r j)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin g, 1 := Finset.sum_le_sum fun j _ => hcoord_jump j
      _ = g := by simp
  have hvec_card : ((Finset.range K).image prefVec).card ≤ g + 1 :=
    le_trans (hjump_card K hK) (by omega)
  -- Finally, `image (cyclicFactor w₀ g) univ` has card ≤ `image baseFac (range K)` ≤ `image prefVec (range K)`.
  have hsub_base : Finset.univ.image (cyclicFactor hK (sturmWord K S) g) ⊆
      (Finset.range K).image baseFac := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨s, _, rfl⟩
    rw [hfac_eq s]
    exact Finset.mem_image.mpr ⟨(s.val * S) % K, Finset.mem_range.mpr (Nat.mod_lt _ hK), rfl⟩
  have hbase_le_vec : ((Finset.range K).image baseFac).card ≤ ((Finset.range K).image prefVec).card := by
    let pick : (Fin g → ℕ) → (Fin g → ℕ) := fun v =>
      if h : ∃ r ∈ Finset.range K, prefVec r = v then baseFac (Classical.choose h) else fun _ => 0
    have hsub2 : (Finset.range K).image baseFac ⊆ ((Finset.range K).image prefVec).image pick := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
      refine Finset.mem_image.mpr ⟨prefVec r, Finset.mem_image_of_mem prefVec hr, ?_⟩
      have hex : ∃ r' ∈ Finset.range K, prefVec r' = prefVec r := ⟨r, hr, rfl⟩
      dsimp only [pick]; rw [dite_eq_left hex]
      have hch := Classical.choose_spec hex
      exact hbase_from_vec _ _ (Finset.mem_range.mp hch.1) (Finset.mem_range.mp hr) hch.2
    exact le_trans (Finset.card_le_card hsub2) Finset.card_image_le
  unfold subwordComplexity
  exact le_trans (Finset.card_le_card hsub_base) (le_trans hbase_le_vec hvec_card)

private lemma signed_support_generating_w272 (n : ℕ) (t : ℝ) :
    ∑ f : Fin n → Fin 3, t ^ ((Finset.univ.filter (fun i : Fin n => f i ≠ 0)).card) =
      (1 + 2 * t) ^ n := by
  induction n with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0 → Fin 3)) = {Fin.elim0} := by
      ext f; simp [funext_iff]
    rw [huniv, Finset.sum_singleton]; simp
  | succ n ih =>
    let e : (Fin (n + 1) → Fin 3) ≃ Fin 3 × (Fin n → Fin 3) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons (α := fun _ => Fin 3) p.1 p.2
        left_inv := fun f => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun p => by ext <;> simp }
    have hbi := Fintype.sum_equiv e
      (fun f : Fin (n + 1) → Fin 3 => t ^ ((Finset.univ.filter (fun i : Fin (n + 1) => f i ≠ 0)).card))
      (fun p : Fin 3 × (Fin n → Fin 3) =>
        (if p.1 ≠ 0 then t else 1) * t ^ ((Finset.univ.filter (fun i : Fin n => p.2 i ≠ 0)).card))
      (fun f => by
        have hcard : (Finset.univ.filter (fun i : Fin (n + 1) => f i ≠ 0)).card =
            (if f 0 ≠ 0 then 1 else 0) + (Finset.univ.filter (fun i : Fin n => f i.succ ≠ 0)).card := by
          have h1 : (Finset.univ.filter (fun i : Fin (n + 1) => f i ≠ 0)).card =
              ∑ i : Fin (n + 1), if f i ≠ 0 then 1 else 0 := by rw [Finset.sum_boole, Nat.cast_id]
          have h2 : (Finset.univ.filter (fun i : Fin n => f i.succ ≠ 0)).card =
              ∑ i : Fin n, if f i.succ ≠ 0 then 1 else 0 := by rw [Finset.sum_boole, Nat.cast_id]
          rw [h1, h2, Fin.sum_univ_succ]
        rw [hcard, pow_add]
        dsimp only [e, Equiv.coe_fn_mk]; split_ifs <;> simp)
    rw [hbi, Fintype.sum_prod_type]
    have hinner : ∀ c : Fin 3,
        ∑ g : Fin n → Fin 3,
          (if c ≠ 0 then t else 1) * t ^ ((Finset.univ.filter (fun i : Fin n => g i ≠ 0)).card) =
        (if c ≠ 0 then t else 1) * (1 + 2 * t) ^ n := fun c => by
      rw [← Finset.mul_sum, ih]
    simp_rw [hinner]
    rw [Fin.sum_univ_three]
    have h0 : ¬ ((0 : Fin 3) ≠ 0) := not_not.mpr rfl
    have h1 : (1 : Fin 3) ≠ 0 := by decide
    have h2 : (2 : Fin 3) ≠ 0 := by decide
    rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left h2, pow_succ]; ring

private lemma signed_support_box_card_le_w272 (n k₀ : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((Finset.univ.filter (fun f : Fin n → Fin 3 =>
        (Finset.univ.filter (fun i : Fin n => f i ≠ 0)).card ≤ k₀)).card : ℝ) ≤
      (1 + 2 * t) ^ n / t ^ k₀ := by
  set B := Finset.univ.filter (fun f : Fin n → Fin 3 =>
    (Finset.univ.filter (fun i : Fin n => f i ≠ 0)).card ≤ k₀)
  have h1 : (B.card : ℝ) * t ^ k₀ ≤
      ∑ f ∈ B, t ^ ((Finset.univ.filter (fun i : Fin n => f i ≠ 0)).card) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun f hf => ?_
    have hle := (Finset.mem_filter.mp hf).2
    exact pow_le_pow_of_le_one ht0.le ht1 hle
  have h2 : ∑ f ∈ B, t ^ ((Finset.univ.filter (fun i : Fin n => f i ≠ 0)).card) ≤
      ∑ f : Fin n → Fin 3, t ^ ((Finset.univ.filter (fun i : Fin n => f i ≠ 0)).card) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => pow_nonneg ht0.le _
  rw [signed_support_generating_w272 n t] at h2
  rw [le_div_iff₀ (pow_pos ht0 k₀)]
  exact le_trans h1 h2

private lemma linear_swap_factor_from_pair_w272
    (K S g : ℕ) (hK : 0 < K) (w : Fin K → ℕ) (δ : Fin K → ℤ)
    (hS_eq : prefSum w K = S)
    (hδ_val : ∀ j : Fin K, δ j = -1 ∨ δ j = 0 ∨ δ j = 1)
    (hδ_ps : ∀ j : Fin K, (prefSum w j.val : ℤ) = (sturmPrefix K S j.val : ℤ) + δ j)
    (s₁ s₂ : Fin K)
    (hst : cyclicFactor hK (sturmWord K S) g s₁ = cyclicFactor hK (sturmWord K S) g s₂)
    (hwd : (fun i : Fin (g + 1) =>
        let d := δ ⟨(s₁.val + i.val) % K, Nat.mod_lt _ hK⟩
        if d = 0 then (0 : Fin 3) else if d = 1 then 1 else 2) =
      (fun i : Fin (g + 1) =>
        let d := δ ⟨(s₂.val + i.val) % K, Nat.mod_lt _ hK⟩
        if d = 0 then (0 : Fin 3) else if d = 1 then 1 else 2)) :
    cyclicFactor hK w g s₁ = cyclicFactor hK w g s₂ := by
  have hδ0 : δ ⟨0, hK⟩ = 0 := by
    have h0 := hδ_ps ⟨0, hK⟩
    simp [prefSum_zero_w272, sturmPrefix] at h0; exact h0.symm
  have hδ_eq : ∀ i : Fin (g + 1),
      δ ⟨(s₁.val + i.val) % K, Nat.mod_lt _ hK⟩ = δ ⟨(s₂.val + i.val) % K, Nat.mod_lt _ hK⟩ := by
    intro i
    have hi := congrFun hwd i
    dsimp only at hi
    rcases hδ_val ⟨(s₁.val + i.val) % K, Nat.mod_lt _ hK⟩ with h1 | h1 | h1 <;>
    rcases hδ_val ⟨(s₂.val + i.val) % K, Nat.mod_lt _ hK⟩ with h2 | h2 | h2 <;>
    simp [h1, h2] at hi ⊢
  have hletter : ∀ m : Fin K,
      (w m : ℤ) = (sturmWord K S m : ℤ) + δ ⟨(m.val + 1) % K, Nat.mod_lt _ hK⟩ - δ m := by
    intro m
    have hps_m := hδ_ps m
    have hsucc := prefSum_succ_w272 w m.val m.isLt
    have hst_m : (sturmWord K S m : ℤ) = (sturmPrefix K S (m.val + 1) : ℤ) - (sturmPrefix K S m.val : ℤ) := by
      unfold sturmWord sturmPrefix
      have hle : m.val * S / K ≤ (m.val + 1) * S / K :=
        Nat.div_le_div_right (Nat.mul_le_mul_right S (by omega))
      rw [Nat.cast_sub hle]
    by_cases hlast : m.val + 1 < K
    · have hps_m1 := hδ_ps ⟨m.val + 1, hlast⟩
      have hmod : (⟨(m.val + 1) % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨m.val + 1, hlast⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlast)
      rw [hmod]
      have hsucc_z : (prefSum w (m.val + 1) : ℤ) = (prefSum w m.val : ℤ) + (w m : ℤ) := by exact_mod_cast hsucc
      linarith
    · have hKeq : m.val + 1 = K := by omega
      have hmod : (⟨(m.val + 1) % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨0, hK⟩ :=
        Fin.ext (by dsimp only; rw [hKeq, Nat.mod_self])
      rw [hmod, hδ0]
      have hstK : sturmPrefix K S K = S := by unfold sturmPrefix; exact Nat.mul_div_cancel_left S hK
      have hsucc_K : S = prefSum w m.val + w m := by
        rw [← hS_eq]; have h1 := hsucc; rw [hKeq] at h1; exact h1
      have hsucc_z : (S : ℤ) = (prefSum w m.val : ℤ) + (w m : ℤ) := by exact_mod_cast hsucc_K
      rw [hKeq, hstK] at hst_m; linarith
  ext i
  have hst_i := congrFun hst i
  unfold cyclicFactor at hst_i ⊢
  have hl1 := hletter ⟨(s₁.val + i.val) % K, Nat.mod_lt _ hK⟩
  have hl2 := hletter ⟨(s₂.val + i.val) % K, Nat.mod_lt _ hK⟩
  have hidx1 : ((s₁.val + i.val) % K + 1) % K = (s₁.val + (i.val + 1)) % K := by
    rw [Nat.mod_add_mod, Nat.add_assoc]
  have hidx2 : ((s₂.val + i.val) % K + 1) % K = (s₂.val + (i.val + 1)) % K := by
    rw [Nat.mod_add_mod, Nat.add_assoc]
  have hδa := hδ_eq ⟨i.val, by omega⟩
  have hδb := hδ_eq ⟨i.val + 1, by omega⟩
  have hd1 : δ ⟨((s₁.val + i.val) % K + 1) % K, Nat.mod_lt _ hK⟩ =
      δ ⟨(s₁.val + (i.val + 1)) % K, Nat.mod_lt _ hK⟩ := by congr 1; exact Fin.ext hidx1
  have hd2 : δ ⟨((s₂.val + i.val) % K + 1) % K, Nat.mod_lt _ hK⟩ =
      δ ⟨(s₂.val + (i.val + 1)) % K, Nat.mod_lt _ hK⟩ := by congr 1; exact Fin.ext hidx2
  dsimp only at hl1 hl2
  rw [hd1] at hl1; rw [hd2] at hl2
  have hst_z : (sturmWord K S ⟨(s₁.val + i.val) % K, Nat.mod_lt _ hK⟩ : ℤ) =
      (sturmWord K S ⟨(s₂.val + i.val) % K, Nat.mod_lt _ hK⟩ : ℤ) := by exact_mod_cast hst_i
  have hw_z : (w ⟨(s₁.val + i.val) % K, Nat.mod_lt _ hK⟩ : ℤ) =
      (w ⟨(s₂.val + i.val) % K, Nat.mod_lt _ hK⟩ : ℤ) := by linarith
  exact_mod_cast hw_z

/-- **Pillar 1, Corollary 4 (`corollary_deterministic_linear_swap_shell_exclusion`).**
`100%` ZERO-EXCEPTION Deterministic Linear-Swap-Shell Exclusion (Wave 271C Theorem 1(3)):
For EVERY swap density `0 ≤ η < 19 / 1000`, there exists `K₀ : ℕ` such that for ALL `K ≥ K₀`,
ALL `S : ℕ`, and ALL words `w ∈ S_swap(K, S; η)` (INCLUDING 100% of Delone linear-swap words!),
`w` CANNOT generate a primitive positive `3x + 1` or `3x - 1` cycle! -/
theorem corollary_deterministic_linear_swap_shell_exclusion
    (η : ℝ) (hη0 : 0 ≤ η) (hη_lt : η < 19 / 1000) :
    ∃ K₀ : ℕ, ∀ (K S : ℕ) (w : Fin K → ℕ), K₀ ≤ K →
      InLinearSwapShell K S η w →
      (2 : ℤ) ^ S ≠ (3 : ℤ) ^ K →
      (∀ h : ℕ, 1 ≤ h → h < K → rotWord h w ≠ w) →
      ¬ (Int.natAbs ((2 : ℤ) ^ S - (3 : ℤ) ^ K) ∣ Q_carry 3 K w) := by
  -- Fixed Chernoff parameter `t = 19 / 1962` for `p = 19 / 1000`, base `B = (1000/981)*(1962/19)^(19/1000)`.
  set p : ℝ := 19 / 1000
  set t : ℝ := 19 / 1962
  set B : ℝ := (1000 / 981 : ℝ) * (1962 / 19 : ℝ) ^ p
  have ht0 : 0 < t := by dsimp [t]; norm_num
  have ht1 : t ≤ 1 := by dsimp [t]; norm_num
  have h12t : 1 + 2 * t = 1000 / 981 := by dsimp [t]; norm_num
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  -- Key numerical inequality: `(51 / 5) * log B < log 3`, giving strict exponent gap `τ > 0`!
  have hlogB_lt : (51 / 5 : ℝ) * Real.log B < Real.log 3 := by
    have hlogB_eq : Real.log B = Real.log (1000 / 981 : ℝ) + p * Real.log (1962 / 19 : ℝ) := by
      dsimp only [B]
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by norm_num)]
    have h1 : Real.log (1000 / 981 : ℝ) ≤ 19 / 981 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000 / 981)
      linarith
    have h2 : Real.log (1962 / 19 : ℝ) ≤ 5 * Real.log 2 + Real.log 3 + 8 / 100 := by
      have hlt : (1962 / 19 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) * 3 * (108 / 100 : ℝ) := by norm_num
      have hlog_le := Real.log_le_log (by norm_num) hlt
      rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by norm_num),
        Real.log_pow] at hlog_le
      have h108 : Real.log (108 / 100 : ℝ) ≤ 8 / 100 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 108 / 100)
        linarith
      push_cast at hlog_le; linarith
    have hlog2_lt : Real.log 2 < 693148 / 1000000 := by linarith [Real.log_two_lt_d9]
    have hlog2_gt : (693147 / 1000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog3_gt : (19 / 12 : ℝ) * Real.log 2 < Real.log 3 := by
      have h := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (19 : ℕ) < (3 : ℝ) ^ (12 : ℕ))
      rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
    rw [hlogB_eq]; dsimp only [p]; linarith
  set τ : ℝ := 1 - (51 / 5 : ℝ) * Real.log B / Real.log 3
  have hτ_pos : 0 < τ := by
    dsimp only [τ]; rw [sub_pos, div_lt_one hlog3_pos]; exact hlogB_lt
  set gap : ℝ := (p - η) / p
  have hgap_pos : 0 < gap := by
    have hη_p : η < 19 / 1000 := hη_lt
    dsimp [gap, p]; exact div_pos (by linarith) (by norm_num)
  -- Compute explicit `K₀`: for `K ≥ K₀`, `(g + 1) * B^(g + 1) < gap * K`.
  have hB_ge1 : 1 ≤ B := by
    dsimp only [B]
    have h1 : (1 : ℝ) ≤ 1000 / 981 := by norm_num
    have h2 : (1 : ℝ) ≤ (1962 / 19 : ℝ) ^ p := Real.one_le_rpow (by norm_num) (by dsimp [p]; norm_num)
    nlinarith
  set C_g : ℝ := B ^ (376 : ℝ) * (12 + 376)
  have hCg_pos : 0 < C_g := by dsimp [C_g]; positivity
  set C_pow : ℝ := C_g * (2 / τ + 1) / gap
  have hCpow_pos : 0 < C_pow := by dsimp [C_pow]; positivity
  refine ⟨max 3 (Nat.ceil ((C_pow + 1) ^ (2 / τ)) + 1), ?_⟩
  intro K S w hK_ge hshell hne_pow hprim hdvd
  have hK2 : 2 ≤ K := by have : 3 ≤ K := le_trans (le_max_left _ _) hK_ge; omega
  have hK : 0 < K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rcases hshell with ⟨hS_eq, hw_pos, δ, hδ_val, hδ_ps, hδ_supp⟩
  -- Step 1: Show `wordOsc hK w ≤ 3`.
  have hosc_le3 : wordOsc hK w ≤ 3 := by
    have hdev_bounds : ∀ j : Fin K, -2 < prefDev w S j.val ∧ prefDev w S j.val ≤ 1 := by
      intro j; unfold prefDev
      have hps_r : (prefSum w j.val : ℝ) = (sturmPrefix K S j.val : ℝ) + (δ j : ℝ) := by
        exact_mod_cast hδ_ps j
      rw [hps_r]
      have hst_hi : (sturmPrefix K S j.val : ℝ) ≤ (j.val : ℝ) * (S : ℝ) / (K : ℝ) := by
        unfold sturmPrefix; rw [le_div_iff₀ hK_pos]; exact_mod_cast Nat.div_mul_le_self (j.val * S) K
      have hst_lo : (j.val : ℝ) * (S : ℝ) / (K : ℝ) - 1 < (sturmPrefix K S j.val : ℝ) := by
        unfold sturmPrefix
        have hnat : j.val * S < (j.val * S / K + 1) * K := by
          have := Nat.div_add_mod (j.val * S) K
          have := Nat.mod_lt (j.val * S) hK; nlinarith
        have hr : (j.val : ℝ) * (S : ℝ) < ((j.val * S / K : ℕ) : ℝ) * (K : ℝ) + (K : ℝ) := by
          have : ((j.val * S : ℕ) : ℝ) < (((j.val * S / K + 1) * K : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at this; linarith
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_pos]; linarith
      have hδ_r : -1 ≤ (δ j : ℝ) ∧ (δ j : ℝ) ≤ 1 := by
        rcases hδ_val j with h | h | h <;> rw [h] <;> norm_num
      constructor <;> linarith
    unfold wordOsc; rw [hS_eq]
    have hsup : Finset.sup' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun i : Fin K => prefDev w S i.val) ≤ 1 :=
      Finset.sup'_le _ _ fun i _ => (hdev_bounds i).2
    have hinf : -2 ≤ Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun i : Fin K => prefDev w S i.val) :=
      Finset.le_inf' _ _ fun i _ => le_of_lt (hdev_bounds i).1
    linarith
  -- Step 2: Set `g = ceil((51/5) log_3 K + 3 log_3 2 + 371)` so `theorem_maximal_subword_complexity_unconditional` applies.
  set g_real : ℝ := (51 / 5 : ℝ) * (Real.log (K : ℝ) / Real.log 3) + 3 * (Real.log 2 / Real.log 3) + 371
  set g : ℕ := Nat.ceil g_real
  have hg_ge : g_real ≤ (g : ℝ) := Nat.le_ceil g_real
  have hg_lt : (g : ℝ) < g_real + 1 := by
    have hgr_nn : 0 ≤ g_real := by
      dsimp only [g_real]
      have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    exact Nat.ceil_lt_add_one hgr_nn
  have hinj := (theorem_maximal_subword_complexity_unconditional K g hK2 w hw_pos
    (by rwa [hS_eq]) (by rwa [hS_eq]) hprim (by
      have hlog2_nn : 0 ≤ Real.log 2 / Real.log 3 := div_nonneg (Real.log_nonneg (by norm_num)) hlog3_pos.le
      have hmul : wordOsc hK w * (Real.log 2 / Real.log 3) ≤ 3 * (Real.log 2 / Real.log 3) :=
        mul_le_mul_of_nonneg_right hosc_le3 hlog2_nn
      dsimp only [g_real] at hg_ge; linarith)).1
  -- Step 3: Markov on the window support count `Z(s) = #{i : Fin (g + 1) | δ (s + i mod K) ≠ 0}`.
  set k₀ : ℕ := Nat.floor (p * ((g + 1 : ℕ) : ℝ))
  let winDelta : Fin K → (Fin (g + 1) → Fin 3) := fun s i =>
    let d := δ ⟨(s.val + i.val) % K, Nat.mod_lt _ hK⟩
    if d = 0 then 0 else if d = 1 then 1 else 2
  let Z : Fin K → ℕ := fun s => (Finset.univ.filter (fun i : Fin (g + 1) => winDelta s i ≠ 0)).card
  let G : Finset (Fin K) := Finset.univ.filter (fun s : Fin K => Z s ≤ k₀)
  have hwin_nz : ∀ (s : Fin K) (i : Fin (g + 1)),
      winDelta s i ≠ 0 ↔ δ ⟨(s.val + i.val) % K, Nat.mod_lt _ hK⟩ ≠ 0 := by
    intro s i; dsimp only [winDelta]
    by_cases h0 : δ ⟨(s.val + i.val) % K, Nat.mod_lt _ hK⟩ = 0
    · simp [h0]
    · by_cases h1 : δ ⟨(s.val + i.val) % K, Nat.mod_lt _ hK⟩ = 1
      · simp [h1]
      · simp [h0, h1, show (2 : Fin 3) ≠ 0 by decide]
  have hsum_Z : (∑ s : Fin K, Z s : ℕ) = (g + 1) * (Finset.univ.filter (fun j : Fin K => δ j ≠ 0)).card := by
    have hZ_eq : ∀ s : Fin K, Z s = ∑ i : Fin (g + 1), if δ ⟨(s.val + i.val) % K, Nat.mod_lt _ hK⟩ ≠ 0 then 1 else 0 := by
      intro s; dsimp only [Z]
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => by simp [hwin_nz s i]
    simp_rw [hZ_eq]; rw [Finset.sum_comm]
    have hshift : ∀ i : Fin (g + 1),
        (∑ s : Fin K, if δ ⟨(s.val + i.val) % K, Nat.mod_lt _ hK⟩ ≠ 0 then 1 else 0) =
        (Finset.univ.filter (fun j : Fin K => δ j ≠ 0)).card := by
      intro i
      rw [Finset.card_filter]
      refine Finset.sum_bij (fun s _ => ⟨(s.val + i.val) % K, Nat.mod_lt _ hK⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro s₁ _ s₂ _ heq
        have hmod := congrArg Fin.val heq; dsimp only at hmod
        have : NeZero K := ⟨by omega⟩
        have hz : ((s₁.val : ZMod K) + (i.val : ZMod K)) = ((s₂.val : ZMod K) + (i.val : ZMod K)) := by
          have : (((s₁.val + i.val : ℕ) : ZMod K)) = (((s₂.val + i.val : ℕ) : ZMod K)) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact hmod
          simpa using this
        have hv := congrArg ZMod.val (add_right_cancel hz)
        rw [ZMod.val_natCast_of_lt s₁.isLt, ZMod.val_natCast_of_lt s₂.isLt] at hv
        exact Fin.ext hv
      · intro j _
        set s_val := (j.val + K - i.val % K) % K
        refine ⟨⟨s_val, Nat.mod_lt _ hK⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp only [s_val]
        have him : i.val % K < K := Nat.mod_lt _ hK
        have h1 : ((j.val + K - i.val % K) % K + i.val) % K =
            (j.val + K - i.val % K + i.val % K) % K := by simp only [Nat.add_mod, Nat.mod_mod]
        rw [h1, show j.val + K - i.val % K + i.val % K = j.val + K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      · intro _ _; rfl
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hG_card_ge : gap * (K : ℝ) ≤ (G.card : ℝ) := by
    set B_bad := Finset.univ.filter (fun s : Fin K => ¬ Z s ≤ k₀)
    have hdisj : Disjoint G B_bad := by
      rw [Finset.disjoint_left]; intro s h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : G ∪ B_bad = Finset.univ := by
      ext s; simp only [G, B_bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hcard_add : G.card + B_bad.card = K := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hbad_lb : (B_bad.card : ℝ) * (p * ((g + 1 : ℕ) : ℝ)) ≤ (∑ s : Fin K, (Z s : ℝ)) := by
      have h1 : (B_bad.card : ℝ) * (p * ((g + 1 : ℕ) : ℝ)) ≤ ∑ s ∈ B_bad, (Z s : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun s hs => ?_
        have hgt : k₀ + 1 ≤ Z s := by have := (Finset.mem_filter.mp hs).2; omega
        have hfl : p * ((g + 1 : ℕ) : ℝ) < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hZ : ((k₀ + 1 : ℕ) : ℝ) ≤ (Z s : ℝ) := by exact_mod_cast hgt
        push_cast at hZ; linarith
      exact le_trans h1 (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _)
    have hsum_ub : (∑ s : Fin K, (Z s : ℝ)) ≤ ((g + 1 : ℕ) : ℝ) * (η * (K : ℝ)) := by
      have hcast : (∑ s : Fin K, (Z s : ℝ)) = ((g + 1 : ℕ) : ℝ) *
          ((Finset.univ.filter (fun j : Fin K => δ j ≠ 0)).card : ℝ) := by
        exact_mod_cast hsum_Z
      rw [hcast]; exact mul_le_mul_of_nonneg_left hδ_supp (by positivity)
    have hg1_pos : (0 : ℝ) < ((g + 1 : ℕ) : ℝ) := by positivity
    have hbad_le : (B_bad.card : ℝ) * p ≤ η * (K : ℝ) := by nlinarith
    have hcard_r : (G.card : ℝ) + (B_bad.card : ℝ) = (K : ℝ) := by exact_mod_cast hcard_add
    dsimp only [gap]; rw [div_mul_eq_mul_div, div_le_iff₀ (by dsimp [p]; norm_num : 0 < p)]
    nlinarith
  -- Step 4: Injection `s ↦ (cyclicFactor w₀ g s, winDelta s)` on `G` determines `cyclicFactor w g s`!
  have hw_from_pair : ∀ s₁ s₂ : Fin K,
      cyclicFactor hK (sturmWord K S) g s₁ = cyclicFactor hK (sturmWord K S) g s₂ →
      winDelta s₁ = winDelta s₂ →
      cyclicFactor hK w g s₁ = cyclicFactor hK w g s₂ := fun s₁ s₂ hst hwd =>
    linear_swap_factor_from_pair_w272 K S g hK w δ hS_eq hδ_val hδ_ps s₁ s₂ hst hwd
  -- Step 5: Upper bound on image size over `G`: `≤ (g + 1) * B^(g + 1) < gap * K ≤ |G|`, contradiction!
  set ImSturm := Finset.univ.image (cyclicFactor hK (sturmWord K S) g)
  set ImDelta := Finset.univ.filter (fun f : Fin (g + 1) → Fin 3 =>
    (Finset.univ.filter (fun i : Fin (g + 1) => f i ≠ 0)).card ≤ k₀)
  have hmaps : ∀ s ∈ G, (cyclicFactor hK (sturmWord K S) g s, winDelta s) ∈ ImSturm ×ˢ ImDelta := by
    intro s hs
    rw [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ s),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩⟩
  have hIm_card : ((ImSturm ×ˢ ImDelta).card : ℝ) < (G.card : ℝ) := by
    rw [Finset.card_product, Nat.cast_mul]
    have hst_card : (ImSturm.card : ℝ) ≤ ((g + 1 : ℕ) : ℝ) := by
      exact_mod_cast sturmWord_subwordComplexity_le_w272 K S g hK
    have hdel_card : (ImDelta.card : ℝ) ≤ B ^ (g + 1) := by
      have h1 := signed_support_box_card_le_w272 (g + 1) k₀ t ht0 ht1
      have hk0_le : (k₀ : ℝ) ≤ p * ((g + 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
      have ht_pow : t ^ (p * ((g + 1 : ℕ) : ℝ)) ≤ t ^ k₀ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hk0_le
      have hB_eq : B ^ (g + 1) = (1 + 2 * t) ^ (g + 1) / t ^ (p * ((g + 1 : ℕ) : ℝ)) := by
        dsimp only [B]; rw [h12t, mul_pow]
        have hpow_t : ((1962 / 19 : ℝ) ^ p) ^ (g + 1) = (t ^ (p * ((g + 1 : ℕ) : ℝ)))⁻¹ := by
          have htinv : (1962 / 19 : ℝ) = t⁻¹ := by dsimp [t]; norm_num
          rw [← Real.rpow_natCast ((1962 / 19 : ℝ) ^ p), ← Real.rpow_mul (by norm_num),
            htinv, Real.inv_rpow ht0.le]
        rw [hpow_t, ← div_eq_mul_inv]
      rw [hB_eq]
      exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos ht0 _) ht_pow)
    -- Bound `(g + 1) * B^(g + 1) < gap * K`.
    have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
    have hlog2_le_log3 : Real.log 2 / Real.log 3 ≤ 1 := by
      rw [div_le_one hlog3_pos]; exact Real.log_le_log (by norm_num) (by norm_num)
    have hg1_lt_exp : ((g + 1 : ℕ) : ℝ) ≤ (51 / 5 : ℝ) * (Real.log (K : ℝ) / Real.log 3) + 376 := by
      push_cast; dsimp only [g_real] at hg_lt; linarith
    have hB_pow_le : B ^ (g + 1) ≤ B ^ (376 : ℝ) * (K : ℝ) ^ (1 - τ) := by
      have h1 : B ^ (g + 1) ≤ B ^ ((51 / 5 : ℝ) * (Real.log (K : ℝ) / Real.log 3) + (376 : ℝ)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hB_ge1 hg1_lt_exp
      rw [Real.rpow_add hB_pos] at h1
      have hK_eq : B ^ ((51 / 5 : ℝ) * (Real.log (K : ℝ) / Real.log 3)) = (K : ℝ) ^ (1 - τ) := by
        rw [Real.rpow_def_of_pos hB_pos, Real.rpow_def_of_pos hK_pos]
        congr 1; dsimp only [τ]; field_simp [hlog3_pos.ne']; ring
      rw [hK_eq, mul_comm] at h1; exact h1
    have hg1_le_log : ((g + 1 : ℕ) : ℝ) ≤ (12 + 376) * (Real.log (K : ℝ) + 1) := by
      have h1 : (51 / 5 : ℝ) * (Real.log (K : ℝ) / Real.log 3) ≤ 12 * Real.log (K : ℝ) := by
        have hlog3_gt1 : 1 < Real.log 3 := by
          have := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ))
          rw [Real.log_pow, Real.log_pow] at this; push_cast at this; linarith [Real.log_two_gt_d9]
        have : Real.log (K : ℝ) / Real.log 3 ≤ Real.log (K : ℝ) := div_le_self hlogK_pos.le hlog3_gt1.le
        linarith
      linarith
    have hlogK_le_rpow : Real.log (K : ℝ) ≤ (2 / τ) * (K : ℝ) ^ (τ / 2) := by
      have h1 : Real.log ((K : ℝ) ^ (τ / 2)) ≤ (K : ℝ) ^ (τ / 2) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hK_pos (τ / 2))]
      rw [Real.log_rpow hK_pos] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / τ by positivity)
      have hcancel : (2 / τ) * (τ / 2 * Real.log (K : ℝ)) = Real.log (K : ℝ) := by
        field_simp [hτ_pos.ne']
      rwa [hcancel] at hmul
    have hK_half_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ (τ / 2) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ K)) (by positivity)
    have hK_half_gt : C_pow < (K : ℝ) ^ (τ / 2) := by
      have hK_ceil : (C_pow + 1) ^ (2 / τ) < (K : ℝ) := by
        have h1 : Nat.ceil ((C_pow + 1) ^ (2 / τ)) + 1 ≤ K := le_trans (le_max_right _ _) hK_ge
        have h2 : (C_pow + 1) ^ (2 / τ) ≤ (Nat.ceil ((C_pow + 1) ^ (2 / τ)) : ℝ) := Nat.le_ceil _
        have h3 : ((Nat.ceil ((C_pow + 1) ^ (2 / τ)) : ℝ)) + 1 ≤ (K : ℝ) := by exact_mod_cast h1
        linarith
      have hpow_lt : ((C_pow + 1) ^ (2 / τ)) ^ (τ / 2) < (K : ℝ) ^ (τ / 2) :=
        Real.rpow_lt_rpow (by positivity) hK_ceil (by positivity)
      rw [← Real.rpow_mul (by positivity),
        show (2 / τ) * (τ / 2) = 1 by field_simp [hτ_pos.ne'], Real.rpow_one] at hpow_lt
      linarith
    have hprod_lt : ((g + 1 : ℕ) : ℝ) * B ^ (g + 1) < gap * (K : ℝ) := by
      have hK_split : (K : ℝ) ^ (τ / 2) * (K : ℝ) ^ (τ / 2) * (K : ℝ) ^ (1 - τ) = (K : ℝ) := by
        rw [← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos]
        have : τ / 2 + τ / 2 + (1 - τ) = 1 := by ring
        rw [this, Real.rpow_one]
      calc ((g + 1 : ℕ) : ℝ) * B ^ (g + 1)
          ≤ ((12 + 376) * (Real.log (K : ℝ) + 1)) * (B ^ (376 : ℝ) * (K : ℝ) ^ (1 - τ)) :=
            mul_le_mul hg1_le_log hB_pow_le (by positivity) (by positivity)
        _ = C_g * (Real.log (K : ℝ) + 1) * (K : ℝ) ^ (1 - τ) := by dsimp only [C_g]; ring
        _ ≤ C_g * ((2 / τ + 1) * (K : ℝ) ^ (τ / 2)) * (K : ℝ) ^ (1 - τ) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCg_pos.le) (by positivity)
            linarith
        _ = (gap * C_pow) * (K : ℝ) ^ (τ / 2) * (K : ℝ) ^ (1 - τ) := by
            dsimp only [C_pow]; field_simp [hgap_pos.ne']
        _ < (gap * (K : ℝ) ^ (τ / 2)) * (K : ℝ) ^ (τ / 2) * (K : ℝ) ^ (1 - τ) := by
            have h1 := mul_lt_mul_of_pos_left hK_half_gt hgap_pos
            have h2 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hK_pos (τ / 2))
            exact mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hK_pos (1 - τ))
        _ = gap * ((K : ℝ) ^ (τ / 2) * (K : ℝ) ^ (τ / 2) * (K : ℝ) ^ (1 - τ)) := by ring
        _ = gap * (K : ℝ) := by rw [hK_split]
    have hprod_le : (ImSturm.card : ℝ) * (ImDelta.card : ℝ) ≤ ((g + 1 : ℕ) : ℝ) * B ^ (g + 1) :=
      mul_le_mul hst_card hdel_card (Nat.cast_nonneg _) (by positivity)
    linarith
  have hcard_lt : (ImSturm ×ˢ ImDelta).card < G.card := by exact_mod_cast hIm_card
  obtain ⟨s₁, _, s₂, _, hs_ne, heq_pair⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  have hfac_eq := hw_from_pair s₁ s₂ (congrArg Prod.fst heq_pair) (congrArg Prod.snd heq_pair)
  exact hs_ne (hinj hfac_eq)

end Pillar1RepeatedFactorCycles

/-! ============================================================================================
## PILLAR 2 — PERIODIC-RESIDUE DIVERGENCE DICHOTOMY FOR `M`-PERIODIC RCWA MAPS &
## UNIVERSAL `(ZMod (3^k))ˣ` BACKWARD-TREE CRITICALITY + TAO-MEASURE IDENTITY
============================================================================================ -/

section Pillar2PeriodicRCWAAnd3Adic

/-- **Pillar 2, Theorem 5 (`theorem_periodic_rcwa_eventually_periodic_divergence_ap`).**
Unconditional Periodic-Residue Divergence Dichotomy (Wave 271D Theorem 1.2(1)):
For ANY `M`-periodic RCWA map `T : ℕ → ℕ` (`(c r) * T(n) = (a r) * n + b r` for `n % M = r`,
with `1 ≤ a r`, `1 ≤ c r`), if an orbit `T^[t] m` diverges to `∞` and its residue sequence
`(T^[t] m) % M` is eventually periodic of period `L ≥ 1` from `t₀`, then letting
`r i := ⟨(T^[t₀ + i] m) % M, _⟩`, `P := ∏ i : Fin L, a (r i)`, `R := ∏ i : Fin L, c (r i)`:
1. `R ∣ P` (equivalently, reduced period denominator `C = R / Nat.gcd P R = 1` and `A = P / R ≥ 1`);
2. For EVERY `q, k : ℕ` and EVERY `i : Fin L`, the shifted AP `{m₀ + q * M * R}` satisfies the
   exact affine orbit identity
   `(T^[k * L + i.val] (m₀ + q * M * R) : ℝ) = (T^[t₀ + k * L + i.val] m : ℝ) + ((∏_{j<i} a(r_j)) / (∏_{j<i} c(r_j))) * A^k * (q * M * R)`;
3. Setting `c₀ := min_{i : Fin L} ((∏_{j<i} a(r_j)) / (∏_{j<i} c(r_j))) > 0`, EVERY `q, t : ℕ`
   satisfies `c₀ * ((q * M * R : ℕ) : ℝ) ≤ (T^[t] (m₀ + q * M * R) : ℝ)` (so `inf_t T^t(n) ≥ c₀ * (n - m₀)`
   on a positive-density AP of density `1 / (M * R) > 0`)! -/
theorem theorem_periodic_rcwa_eventually_periodic_divergence_ap
    (M : ℕ) (hM : 1 ≤ M)
    (a c : Fin M → ℕ) (b : Fin M → ℤ)
    (ha_pos : ∀ r : Fin M, 1 ≤ a r) (hc_pos : ∀ r : Fin M, 1 ≤ c r)
    (T : ℕ → ℕ)
    (hRCWA : ∀ n : ℕ,
      let r : Fin M := ⟨n % M, Nat.mod_lt n (by omega)⟩
      (c r : ℤ) * (T n : ℤ) = (a r : ℤ) * (n : ℤ) + b r)
    (m t₀ L : ℕ) (hL : 1 ≤ L)
    (hdiv : ∀ B : ℕ, ∃ N : ℕ, ∀ t ≥ N, B ≤ T^[t] m)
    (hper : ∀ t ≥ t₀, (T^[t + L] m) % M = (T^[t] m) % M) :
    let m₀ := T^[t₀] m
    let r : Fin L → Fin M := fun i => ⟨(T^[t₀ + i.val] m) % M, Nat.mod_lt _ (by omega)⟩
    let P : ℕ := ∏ i : Fin L, a (r i)
    let R : ℕ := ∏ i : Fin L, c (r i)
    let A : ℕ := P / R
    let prefRatio : Fin L → ℝ := fun i =>
      (∏ j : Fin i.val, (a (r ⟨j.val, lt_trans j.isLt i.isLt⟩) : ℝ)) /
      (∏ j : Fin i.val, (c (r ⟨j.val, lt_trans j.isLt i.isLt⟩) : ℝ))
    let c₀ : ℝ := Finset.inf' Finset.univ ⟨⟨0, hL⟩, Finset.mem_univ _⟩ prefRatio
    R ∣ P ∧ R / Nat.gcd P R = 1 ∧ 1 ≤ A ∧ 0 < c₀ ∧
    (∀ (q k : ℕ) (i : Fin L),
      (T^[k * L + i.val] (m₀ + q * M * R) : ℝ) =
        (T^[t₀ + k * L + i.val] m : ℝ) + prefRatio i * (A : ℝ) ^ k * ((q * M * R : ℕ) : ℝ)) ∧
    (∀ (q t : ℕ), c₀ * ((q * M * R : ℕ) : ℝ) ≤ (T^[t] (m₀ + q * M * R) : ℝ)) := by
  intro m₀ r P R A prefRatio c₀
  have hM_pos : 0 < M := by omega
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => ha_pos (r i)
  have hR_pos : 0 < R := Finset.prod_pos fun i _ => hc_pos (r i)
  -- Periodicity of `(T^[t₀ + k * L + i] m) % M = (r i).val` for all `k` and `i < L`.
  have hper_k : ∀ (k : ℕ) (i : Fin L), (T^[t₀ + k * L + i.val] m) % M = (r i).val := by
    intro k i
    induction k with
    | zero => simp [r]
    | succ k ih =>
      have hrew : t₀ + (k + 1) * L + i.val = (t₀ + k * L + i.val) + L := by ring
      rw [hrew, hper _ (by omega)]; exact ih
  -- Step 1: Compose `L` affine steps along `r` to get `∃ Q, ∀ k, R * m_{k+1} = P * m_k + Q`.
  have hcomp : ∀ (len : ℕ) (hlen : len ≤ L),
      ∃ Q : ℤ, ∀ k : ℕ,
        ((∏ j : Fin len, c (r ⟨j.val, lt_of_lt_of_le j.isLt hlen⟩) : ℕ) : ℤ) *
            (T^[t₀ + k * L + len] m : ℤ) =
          ((∏ j : Fin len, a (r ⟨j.val, lt_of_lt_of_le j.isLt hlen⟩) : ℕ) : ℤ) *
            (T^[t₀ + k * L] m : ℤ) + Q := by
    intro len hlen
    induction len with
    | zero => exact ⟨0, fun k => by simp⟩
    | succ len ih =>
      obtain ⟨Q, hQ⟩ := ih (by omega)
      let i_last : Fin L := ⟨len, hlen⟩
      let R_len : ℕ := ∏ j : Fin len, c (r ⟨j.val, by omega⟩)
      refine ⟨(a (r i_last) : ℤ) * Q + (R_len : ℤ) * b (r i_last), fun k => ?_⟩
      have hstep := hRCWA (T^[t₀ + k * L + len] m)
      have hmod : (⟨(T^[t₀ + k * L + len] m) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = r i_last :=
        Fin.ext (hper_k k i_last)
      dsimp only at hstep; rw [hmod] at hstep
      have hiter : T (T^[t₀ + k * L + len] m) = T^[t₀ + k * L + (len + 1)] m := by
        rw [show t₀ + k * L + (len + 1) = (t₀ + k * L + len) + 1 by omega, Function.iterate_succ_apply']
      rw [hiter] at hstep
      have hprod_c : (∏ j : Fin (len + 1), c (r ⟨j.val, lt_of_lt_of_le j.isLt hlen⟩)) =
          R_len * c (r i_last) := by
        rw [Fin.prod_univ_castSucc]; rfl
      have hprod_a : (∏ j : Fin (len + 1), a (r ⟨j.val, lt_of_lt_of_le j.isLt hlen⟩)) =
          (∏ j : Fin len, a (r ⟨j.val, by omega⟩)) * a (r i_last) := by
        rw [Fin.prod_univ_castSucc]; rfl
      rw [hprod_c, hprod_a, Nat.cast_mul, Nat.cast_mul]
      have hQk := hQ k
      linear_combination (a (r i_last) : ℤ) * hQk + (R_len : ℤ) * hstep
  obtain ⟨Q, hQ⟩ := hcomp L le_rfl
  have hQ' : ∀ k : ℕ, (R : ℤ) * (T^[t₀ + (k + 1) * L] m : ℤ) =
      (P : ℤ) * (T^[t₀ + k * L] m : ℤ) + Q := by
    intro k
    have h1 := hQ k
    have hrew : t₀ + k * L + L = t₀ + (k + 1) * L := by ring
    rwa [hrew] at h1
  -- Step 2: Subtract consecutive steps `k + 1` and `k` to prove `C = R / gcd(P, R) = 1`, i.e., `R ∣ P`!
  set g := Nat.gcd P R
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left R hP_pos
  set A_red := P / g
  set C_red := R / g
  have hP_eq : P = g * A_red := (Nat.mul_div_cancel' (Nat.gcd_dvd_left P R)).symm
  have hR_eq : R = g * C_red := (Nat.mul_div_cancel' (Nat.gcd_dvd_right P R)).symm
  have hcop : Nat.Coprime A_red C_red := Nat.coprime_div_gcd_div_gcd hg_pos
  set Δ : ℕ → ℤ := fun k => (T^[t₀ + (k + 1) * L] m : ℤ) - (T^[t₀ + k * L] m : ℤ)
  have hΔ_rec : ∀ k : ℕ, (C_red : ℤ) * Δ (k + 1) = (A_red : ℤ) * Δ k := by
    intro k
    have h1 := hQ' (k + 1); have h2 := hQ' k
    refine mul_left_cancel₀ (by exact_mod_cast hg_pos.ne' : (g : ℤ) ≠ 0) ?_
    have hPg : (g : ℤ) * (A_red : ℤ) = (P : ℤ) := by exact_mod_cast hP_eq.symm
    have hRg : (g : ℤ) * (C_red : ℤ) = (R : ℤ) := by exact_mod_cast hR_eq.symm
    dsimp only [Δ]; linear_combination h1 - h2 + hRg * Δ (k + 1) - hPg * Δ k
  have hΔ_pow : ∀ k : ℕ, (C_red : ℤ) ^ k * Δ k = (A_red : ℤ) ^ k * Δ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc (C_red : ℤ) ^ (k + 1) * Δ (k + 1)
          = (C_red : ℤ) ^ k * ((C_red : ℤ) * Δ (k + 1)) := by rw [pow_succ]; ring
        _ = (C_red : ℤ) ^ k * ((A_red : ℤ) * Δ k) := by rw [hΔ_rec k]
        _ = (A_red : ℤ) * ((C_red : ℤ) ^ k * Δ k) := by ring
        _ = (A_red : ℤ) * ((A_red : ℤ) ^ k * Δ 0) := by rw [ih]
        _ = (A_red : ℤ) ^ (k + 1) * Δ 0 := by rw [pow_succ]; ring
  have hC_pos : 0 < C_red := by nlinarith only [hR_pos, hR_eq]
  have hΔ0_ne : Δ 0 ≠ 0 := by
    intro h0
    have hconst : ∀ k : ℕ, T^[t₀ + k * L] m = m₀ := by
      intro k
      induction k with
      | zero => simp [m₀]
      | succ k ih =>
        have hp := hΔ_pow k
        rw [h0, mul_zero] at hp
        have hΔk : Δ k = 0 := by
          rcases mul_eq_zero.mp hp with hc | hd
          · exact absurd hc (by positivity)
          · exact hd
        have heq_z : (T^[t₀ + (k + 1) * L] m : ℤ) = (T^[t₀ + k * L] m : ℤ) := sub_eq_zero.mp hΔk
        have heq_n : T^[t₀ + (k + 1) * L] m = T^[t₀ + k * L] m := by exact_mod_cast heq_z
        exact heq_n.trans ih
    obtain ⟨N, hN⟩ := hdiv (m₀ + 1)
    have hge := hN (t₀ + N * L) (by nlinarith)
    rw [hconst N] at hge; omega
  have hC_eq1 : C_red = 1 := by
    by_contra hne1
    have hC2 : 2 ≤ C_red := by omega
    set k := Int.natAbs (Δ 0) + 1
    have hdvd_z : (C_red : ℤ) ^ k ∣ (A_red : ℤ) ^ k * Δ 0 := ⟨Δ k, (hΔ_pow k).symm⟩
    have hcop_pow : IsCoprime ((C_red : ℤ) ^ k) ((A_red : ℤ) ^ k) :=
      Nat.isCoprime_iff_coprime.mpr ((hcop.symm.pow_left k).pow_right k)
    have hdvd_Δ0 : (C_red : ℤ) ^ k ∣ Δ 0 := hcop_pow.dvd_of_dvd_mul_left hdvd_z
    have hdvd_nat : C_red ^ k ∣ Int.natAbs (Δ 0) := Int.natCast_dvd.mp (by simpa using hdvd_Δ0)
    have hle : C_red ^ k ≤ Int.natAbs (Δ 0) := Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ0_ne) hdvd_nat
    have hgt : Int.natAbs (Δ 0) < 2 ^ k := Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_two_pow_self)
    have hpow_le : 2 ^ k ≤ C_red ^ k := Nat.pow_le_pow_left hC2 k
    omega
  have hR_dvd_P : R ∣ P := by
    have hRg : R = g := by rw [hR_eq, hC_eq1, mul_one]
    rw [hRg]; exact Nat.gcd_dvd_left P R
  have hA_pos : 1 ≤ A := Nat.div_pos (Nat.le_of_dvd hP_pos hR_dvd_P) hR_pos
  have hAR_eq : A * R = P := Nat.div_mul_cancel hR_dvd_P
  -- Step 3: Exact affine AP induction on `(k, i)`.
  have hc0_pos : 0 < c₀ := by
    have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    change 0 < Finset.univ.inf' hne prefRatio
    rw [Finset.lt_inf'_iff]
    intro i _
    dsimp only [prefRatio]
    exact div_pos (Finset.prod_pos fun j _ => Nat.cast_pos.mpr (ha_pos _))
      (Finset.prod_pos fun j _ => Nat.cast_pos.mpr (hc_pos _))
  -- Prove the exact integer formula for `T^[k * L + i] (m₀ + q * M * R)` for ALL `k : ℕ` and `i ≤ L`.
  have hAP_step : ∀ (q k : ℕ),
      T^[k * L] (m₀ + q * M * R) = T^[t₀ + k * L] m + A ^ k * q * M * R ∧
      ∀ (i : ℕ) (hi : i ≤ L),
        T^[k * L + i] (m₀ + q * M * R) =
          T^[t₀ + k * L + i] m +
            (∏ j : Fin i, a (r ⟨j.val, by omega⟩)) *
            (∏ j : Fin (L - i), c (r ⟨i + j.val, by omega⟩)) * A ^ k * q * M := by
    intro q k
    -- Helper: given the `i = 0` start, prove the `0 ≤ i ≤ L` loop.
    have hloop : ∀ (k : ℕ),
        T^[k * L] (m₀ + q * M * R) = T^[t₀ + k * L] m + A ^ k * q * M * R →
        ∀ (i : ℕ) (hi : i ≤ L),
          T^[k * L + i] (m₀ + q * M * R) =
            T^[t₀ + k * L + i] m +
              (∏ j : Fin i, a (r ⟨j.val, by omega⟩)) *
              (∏ j : Fin (L - i), c (r ⟨i + j.val, by omega⟩)) * A ^ k * q * M := by
      intro k hbase i hi
      induction i with
      | zero =>
        simp only [add_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Nat.sub_zero, zero_add]
        have hR_eq_prod : (∏ j : Fin L, c (r ⟨j.val, j.isLt⟩)) = R := rfl
        rw [hR_eq_prod]; rw [hbase]; ring
      | succ i ihi =>
        have hprev := ihi (by omega)
        have hmod_eq : (T^[k * L + i] (m₀ + q * M * R)) % M = (r ⟨i, hi⟩).val := by
          rw [hprev, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod]
          exact hper_k k ⟨i, hi⟩
        have hstep_x := hRCWA (T^[k * L + i] (m₀ + q * M * R))
        have hstep_m := hRCWA (T^[t₀ + k * L + i] m)
        have hrx : (⟨(T^[k * L + i] (m₀ + q * M * R)) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = r ⟨i, hi⟩ :=
          Fin.ext hmod_eq
        have hrm : (⟨(T^[t₀ + k * L + i] m) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = r ⟨i, hi⟩ :=
          Fin.ext (hper_k k ⟨i, hi⟩)
        dsimp only at hstep_x hstep_m
        rw [hrx] at hstep_x; rw [hrm] at hstep_m
        have hix : T (T^[k * L + i] (m₀ + q * M * R)) = T^[k * L + (i + 1)] (m₀ + q * M * R) := by
          rw [show k * L + (i + 1) = (k * L + i) + 1 by omega, Function.iterate_succ_apply']
        have him : T (T^[t₀ + k * L + i] m) = T^[t₀ + k * L + (i + 1)] m := by
          rw [show t₀ + k * L + (i + 1) = (t₀ + k * L + i) + 1 by omega, Function.iterate_succ_apply']
        rw [hix] at hstep_x; rw [him] at hstep_m
        have hprod_c_split : (∏ j : Fin (L - i), c (r ⟨i + j.val, by omega⟩)) =
            c (r ⟨i, hi⟩) * (∏ j : Fin (L - (i + 1)), c (r ⟨i + 1 + j.val, by omega⟩)) := by
          have hsub : L - i = (L - (i + 1)) + 1 := by omega
          have h1 := Fintype.prod_equiv (finCongr hsub)
            (fun j : Fin (L - i) => c (r ⟨i + j.val, by omega⟩))
            (fun j : Fin ((L - (i + 1)) + 1) => c (r ⟨i + j.val, by omega⟩))
            (fun _ => rfl)
          rw [h1, Fin.prod_univ_succ]
          congr 1
          refine Finset.prod_congr rfl fun j _ => by congr 2; ext; simp; omega
        have hprod_a_succ : (∏ j : Fin (i + 1), a (r ⟨j.val, by omega⟩)) =
            (∏ j : Fin i, a (r ⟨j.val, by omega⟩)) * a (r ⟨i, hi⟩) := by
          rw [Fin.prod_univ_castSucc]; rfl
        have hdiff : (c (r ⟨i, hi⟩) : ℤ) * ((T^[k * L + (i + 1)] (m₀ + q * M * R) : ℤ) -
            (T^[t₀ + k * L + (i + 1)] m : ℤ)) =
            (c (r ⟨i, hi⟩) : ℤ) * (((∏ j : Fin (i + 1), a (r ⟨j.val, by omega⟩)) *
              (∏ j : Fin (L - (i + 1)), c (r ⟨i + 1 + j.val, by omega⟩)) * A ^ k * q * M : ℕ) : ℤ) := by
          have hprev_z : (T^[k * L + i] (m₀ + q * M * R) : ℤ) - (T^[t₀ + k * L + i] m : ℤ) =
              (((∏ j : Fin i, a (r ⟨j.val, by omega⟩)) *
                (∏ j : Fin (L - i), c (r ⟨i + j.val, by omega⟩)) * A ^ k * q * M : ℕ) : ℤ) := by
            rw [hprev]; push_cast; ring
          rw [hprod_c_split] at hprev_z
          rw [hprod_a_succ]
          simp only [Nat.cast_mul, Nat.cast_pow] at hprev_z ⊢
          linear_combination hstep_x - hstep_m + (a (r ⟨i, hi⟩) : ℤ) * hprev_z
        have hcancel := mul_left_cancel₀ (by have := hc_pos (r ⟨i, hi⟩); omega : (c (r ⟨i, hi⟩) : ℤ) ≠ 0) hdiff
        have hres_z : (T^[k * L + (i + 1)] (m₀ + q * M * R) : ℤ) =
            (T^[t₀ + k * L + (i + 1)] m : ℤ) +
              (((∏ j : Fin (i + 1), a (r ⟨j.val, by omega⟩)) *
                (∏ j : Fin (L - (i + 1)), c (r ⟨i + 1 + j.val, by omega⟩)) * A ^ k * q * M : ℕ) : ℤ) := by
          linarith
        exact_mod_cast hres_z
    have hbase_all : ∀ k : ℕ, T^[k * L] (m₀ + q * M * R) = T^[t₀ + k * L] m + A ^ k * q * M * R := by
      intro k
      induction k with
      | zero => simp [m₀]
      | succ k ihk =>
        have hL_step := hloop k ihk L le_rfl
        have hrew1 : k * L + L = (k + 1) * L := by ring
        have hrew2 : t₀ + k * L + L = t₀ + (k + 1) * L := by ring
        rw [hrew1, hrew2] at hL_step
        have hprod_empty : (∏ j : Fin (L - L), c (r ⟨L + j.val, by omega⟩)) = 1 :=
          Finset.prod_eq_one fun j _ => absurd j.isLt (by omega)
        have hprod_P : (∏ j : Fin L, a (r ⟨j.val, j.isLt⟩)) = P := rfl
        rw [hprod_empty, mul_one, hprod_P, ← hAR_eq] at hL_step
        rw [hL_step, pow_succ]; ring
    exact ⟨hbase_all k, hloop k (hbase_all k)⟩
  have hAP_real : ∀ (q k : ℕ) (i : Fin L),
      (T^[k * L + i.val] (m₀ + q * M * R) : ℝ) =
        (T^[t₀ + k * L + i.val] m : ℝ) + prefRatio i * (A : ℝ) ^ k * ((q * M * R : ℕ) : ℝ) := by
    intro q k i
    have hnat := (hAP_step q k).2 i.val (le_of_lt i.isLt)
    have hR_split : (R : ℝ) =
        (∏ j : Fin i.val, (c (r ⟨j.val, lt_trans j.isLt i.isLt⟩) : ℝ)) *
        (∏ j : Fin (L - i.val), (c (r ⟨i.val + j.val, by omega⟩) : ℝ)) := by
      have hL_eq : L = i.val + (L - i.val) := (Nat.add_sub_cancel' (le_of_lt i.isLt)).symm
      have h1 := Fintype.prod_equiv (finCongr hL_eq)
        (fun j : Fin L => (c (r j) : ℝ))
        (fun j : Fin (i.val + (L - i.val)) => (c (r (Fin.cast hL_eq.symm j)) : ℝ))
        (fun _ => rfl)
      have h2 : (R : ℝ) = ∏ j : Fin L, (c (r j) : ℝ) := by dsimp only [R]; push_cast; rfl
      rw [h2, h1, Fin.prod_univ_add]
      rfl
    have hden_ne : (∏ j : Fin i.val, (c (r ⟨j.val, lt_trans j.isLt i.isLt⟩) : ℝ)) ≠ 0 :=
      (Finset.prod_pos fun j _ => Nat.cast_pos.mpr (hc_pos _)).ne'
    have hr : (T^[k * L + i.val] (m₀ + q * M * R) : ℝ) =
        (T^[t₀ + k * L + i.val] m : ℝ) +
          (∏ j : Fin i.val, (a (r ⟨j.val, lt_trans j.isLt i.isLt⟩) : ℝ)) *
          (∏ j : Fin (L - i.val), (c (r ⟨i.val + j.val, by omega⟩) : ℝ)) *
          (A : ℝ) ^ k * (q : ℝ) * (M : ℝ) := by
      exact_mod_cast hnat
    rw [hr]; dsimp only [prefRatio]
    push_cast; rw [hR_split]; field_simp [hden_ne]
  have hinf_lb : ∀ (q t : ℕ), c₀ * ((q * M * R : ℕ) : ℝ) ≤ (T^[t] (m₀ + q * M * R) : ℝ) := by
    intro q t
    set k := t / L
    set i : Fin L := ⟨t % L, Nat.mod_lt t (by omega)⟩
    have ht_eq : t = k * L + i.val := by
      dsimp only [k, i]; linarith [Nat.div_add_mod t L]
    rw [ht_eq, hAP_real q k i]
    have hc0_le : c₀ ≤ prefRatio i := Finset.inf'_le prefRatio (Finset.mem_univ i)
    have hAk_ge1 : (1 : ℝ) ≤ (A : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hA_pos)
    have h1 : c₀ * ((q * M * R : ℕ) : ℝ) ≤ prefRatio i * (A : ℝ) ^ k * ((q * M * R : ℕ) : ℝ) := by
      have hpr_pos : 0 < prefRatio i := lt_of_lt_of_le hc0_pos hc0_le
      have h2 : c₀ ≤ prefRatio i * (A : ℝ) ^ k :=
        le_trans hc0_le (le_mul_of_one_le_right hpr_pos.le hAk_ge1)
      exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
    linarith [Nat.cast_nonneg (α := ℝ) (T^[t₀ + k * L + i.val] m)]
  exact ⟨hR_dvd_P, hC_eq1, hA_pos, hc0_pos, hAP_real, hinf_lb⟩

/-- **Pillar 2, Corollary 6 (`corollary_periodic_3x_plus_d_no_eventually_periodic_divergence`).**
For ANY `M`-periodic `3x + d(n)` map (`2 ∣ M`) with odd `d(n)`:
1. (Compressed form: `T(n) = (3n + d(n)) / 2` on odd, `n / 2` on even): ZERO eventually-periodic-residue
   divergent orbits exist!
2. (Uncompressed form: `T(n) = 3n + d(n)` on odd, `n / 2` on even): ZERO eventually-periodic-residue
   divergent orbits exist! -/
theorem corollary_periodic_3x_plus_d_no_eventually_periodic_divergence
    (M : ℕ) (hM : 1 ≤ M) (hM_even : 2 ∣ M)
    (d : Fin M → ℤ) (hd_odd : ∀ r : Fin M, Odd (d r)) :
    (∀ (T : ℕ → ℕ),
      (∀ n : ℕ, (Even n → 2 * T n = n) ∧
        (Odd n → 2 * (T n : ℤ) = 3 * (n : ℤ) + d ⟨n % M, Nat.mod_lt n (by omega)⟩)) →
      ∀ (m t₀ L : ℕ), 1 ≤ L →
        (∀ B : ℕ, ∃ N : ℕ, ∀ t ≥ N, B ≤ T^[t] m) →
        ¬ (∀ t ≥ t₀, (T^[t + L] m) % M = (T^[t] m) % M)) ∧
    (∀ (T : ℕ → ℕ),
      (∀ n : ℕ, (Even n → 2 * T n = n) ∧
        (Odd n → (T n : ℤ) = 3 * (n : ℤ) + d ⟨n % M, Nat.mod_lt n (by omega)⟩)) →
      ∀ (m t₀ L : ℕ), 1 ≤ L →
        (∀ B : ℕ, ∃ N : ℕ, ∀ t ≥ N, B ≤ T^[t] m) →
        ¬ (∀ t ≥ t₀, (T^[t + L] m) % M = (T^[t] m) % M)) := by
  have hmod2 : ∀ n : ℕ, (n % M) % 2 = n % 2 := fun n => Nat.mod_mod_of_dvd n hM_even
  constructor
  · -- Part 1: Compressed `3x + d(n)` map: `a_r ∈ {1, 3}` (always odd), `c_r = 2` (always even)!
    intro T hT m t₀ L hL hdiv hper
    let a : Fin M → ℕ := fun r => if r.val % 2 = 0 then 1 else 3
    let c : Fin M → ℕ := fun _ => 2
    let b : Fin M → ℤ := fun r => if r.val % 2 = 0 then 0 else d r
    have hRCWA : ∀ n : ℕ,
        let r : Fin M := ⟨n % M, Nat.mod_lt n (by omega)⟩
        (c r : ℤ) * (T n : ℤ) = (a r : ℤ) * (n : ℤ) + b r := by
      intro n; dsimp only [a, c, b]
      rw [hmod2 n]
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte, Nat.cast_one, one_mul, add_zero]
        exact_mod_cast (hT n).1 (Nat.even_iff.mpr hev)
      · simp only [hev, ↓reduceIte, Nat.cast_ofNat]
        exact (hT n).2 (Nat.odd_iff.mpr (by omega))
    have hR_dvd_P := (theorem_periodic_rcwa_eventually_periodic_divergence_ap M hM a c b
      (fun r => by dsimp [a]; split_ifs <;> omega) (fun _ => by dsimp [c]; omega)
      T hRCWA m t₀ L hL hdiv hper).1
    have hR_even : 2 ∣ ∏ _i : Fin L, (2 : ℕ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact dvd_pow_self 2 (by omega)
    have hP_odd : Odd (∏ i : Fin L, a ⟨(T^[t₀ + i.val] m) % M, Nat.mod_lt _ (by omega)⟩) := by
      have hodd_each : ∀ i : Fin L, Odd (a ⟨(T^[t₀ + i.val] m) % M, Nat.mod_lt _ (by omega)⟩) := by
        intro i; dsimp only [a]; split_ifs
        · exact ⟨0, by norm_num⟩
        · exact ⟨1, by norm_num⟩
      have hprod_odd : ∀ (s : Finset (Fin L)),
          Odd (∏ i ∈ s, a ⟨(T^[t₀ + i.val] m) % M, Nat.mod_lt _ (by omega)⟩) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih => rw [Finset.prod_insert hx]; exact (hodd_each x).mul ih
      exact hprod_odd Finset.univ
    have h2dvd_P : 2 ∣ ∏ i : Fin L, a ⟨(T^[t₀ + i.val] m) % M, Nat.mod_lt _ (by omega)⟩ :=
      dvd_trans hR_even hR_dvd_P
    rcases hP_odd with ⟨u, hu⟩; rcases h2dvd_P with ⟨v, hv⟩; omega
  · -- Part 2: Uncompressed `3x + d(n)` map: every odd step yields an even integer, so `2 ∣ R` while `P` is odd!
    intro T hT m t₀ L hL hdiv hper
    let a : Fin M → ℕ := fun r => if r.val % 2 = 0 then 1 else 3
    let c : Fin M → ℕ := fun r => if r.val % 2 = 0 then 2 else 1
    let b : Fin M → ℤ := fun r => if r.val % 2 = 0 then 0 else d r
    have hRCWA : ∀ n : ℕ,
        let r : Fin M := ⟨n % M, Nat.mod_lt n (by omega)⟩
        (c r : ℤ) * (T n : ℤ) = (a r : ℤ) * (n : ℤ) + b r := by
      intro n; dsimp only [a, c, b]
      rw [hmod2 n]
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte, Nat.cast_one, one_mul, add_zero]
        exact_mod_cast (hT n).1 (Nat.even_iff.mpr hev)
      · simp only [hev, ↓reduceIte, Nat.cast_one, one_mul, Nat.cast_ofNat]
        exact (hT n).2 (Nat.odd_iff.mpr (by omega))
    have hR_dvd_P := (theorem_periodic_rcwa_eventually_periodic_divergence_ap M hM a c b
      (fun r => by dsimp [a]; split_ifs <;> omega) (fun r => by dsimp [c]; split_ifs <;> omega)
      T hRCWA m t₀ L hL hdiv hper).1
    -- At least one step `i ∈ Fin L` is even (if `T^[t₀] m` is odd, `T^[t₀ + 1] m` is even!).
    have hex_even : ∃ i : Fin L, (T^[t₀ + i.val] m) % M % 2 = 0 := by
      by_cases h0 : (T^[t₀] m) % 2 = 0
      · exact ⟨⟨0, hL⟩, by rw [add_zero, hmod2]; exact h0⟩
      · have hodd0 : Odd (T^[t₀] m) := Nat.odd_iff.mpr (by omega)
        have hstep0 := (hT (T^[t₀] m)).2 hodd0
        have hev1 : Even (T (T^[t₀] m)) := by
          rcases hodd0 with ⟨u, hu⟩
          rcases hd_odd ⟨(T^[t₀] m) % M, Nat.mod_lt _ (by omega)⟩ with ⟨v, hv⟩
          have hz : (T (T^[t₀] m) : ℤ) = 2 * (3 * (u : ℤ) + v + 2) := by omega
          have h2z : (2 : ℤ) ∣ (T (T^[t₀] m) : ℤ) := ⟨3 * (u : ℤ) + v + 2, hz⟩
          have h2n : 2 ∣ T (T^[t₀] m) := Int.natCast_dvd_natCast.mp h2z
          rcases h2n with ⟨w, hw⟩; exact ⟨w, by omega⟩
        have ht1 : T (T^[t₀] m) = T^[t₀ + 1] m := (Function.iterate_succ_apply' T t₀ m).symm
        rw [ht1] at hev1
        by_cases hL1 : L = 1
        · subst hL1
          have hper0 := hper t₀ le_rfl
          have hmod_eq : (T^[t₀ + 1] m) % 2 = (T^[t₀] m) % 2 := by
            rw [← hmod2, hper0, hmod2]
          have := Nat.even_iff.mp hev1; omega
        · exact ⟨⟨1, by omega⟩, by rw [hmod2]; exact Nat.even_iff.mp hev1⟩
    obtain ⟨i₀, hi₀⟩ := hex_even
    have hR_even : 2 ∣ ∏ i : Fin L, c ⟨(T^[t₀ + i.val] m) % M, Nat.mod_lt _ (by omega)⟩ := by
      have hci : c ⟨(T^[t₀ + i₀.val] m) % M, Nat.mod_lt _ (by omega)⟩ = 2 := by
        dsimp only [c]; rw [ite_eq_left hi₀]
      rw [← hci]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)
    have hP_odd : Odd (∏ i : Fin L, a ⟨(T^[t₀ + i.val] m) % M, Nat.mod_lt _ (by omega)⟩) := by
      have hodd_each : ∀ i : Fin L, Odd (a ⟨(T^[t₀ + i.val] m) % M, Nat.mod_lt _ (by omega)⟩) := by
        intro i; dsimp only [a]; split_ifs
        · exact ⟨0, by norm_num⟩
        · exact ⟨1, by norm_num⟩
      have hprod_odd : ∀ (s : Finset (Fin L)),
          Odd (∏ i ∈ s, a ⟨(T^[t₀ + i.val] m) % M, Nat.mod_lt _ (by omega)⟩) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih => rw [Finset.prod_insert hx]; exact (hodd_each x).mul ih
      exact hprod_odd Finset.univ
    have h2dvd_P : 2 ∣ ∏ i : Fin L, a ⟨(T^[t₀ + i.val] m) % M, Nat.mod_lt _ (by omega)⟩ :=
      dvd_trans hR_even hR_dvd_P
    rcases hP_odd with ⟨u, hu⟩; rcases h2dvd_P with ⟨v, hv⟩; omega

/-! ### Part 2C: Universal `(ZMod (3^k))ˣ` Backward-Tree Criticality & Tao-Measure Identity (Theorem 7) -/

/-- Exact `(r, s)` entry of the `3`-adic backward-tree transfer operator `L_α^{(k)}` on `(ZMod (3^k))ˣ`. -/
noncomputable def backwardTreeKernel (k : ℕ) (α : ℝ) (r s : (ZMod (3 ^ k))ˣ) : ℝ :=
  (1 / 3 : ℝ) * ∑ j : Fin 3,
    ∑' a : ℕ,
      if (2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k)) % 3 = 1 ∧
         (((2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k) - 1) / 3 : ℕ) : ZMod (3 ^ k)) = s.val
      then (3 / (2 : ℝ) ^ (a + 1)) ^ α
      else 0

/-- Exact Tao `3`-adic Syracuse Markov transition kernel `P_k(s → r)` on `(ZMod (3^k))ˣ`. -/
noncomputable def taoSyracuseKernel (k : ℕ) (s r : (ZMod (3 ^ k))ˣ) : ℝ :=
  ∑' a : ℕ,
    if ((2 : ZMod (3 ^ k)) ^ (a + 1)) * r.val = (3 : ZMod (3 ^ k)) * s.val + 1
    then (1 / 2 : ℝ) ^ (a + 1)
    else 0

private lemma backwardTree_cond_iff_mod_3k1 (k : ℕ) (hk : 1 ≤ k) (r s : (ZMod (3 ^ k))ˣ)
    (j : Fin 3) (a : ℕ) :
    ((2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k)) % 3 = 1 ∧
      (((2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k) - 1) / 3 : ℕ) : ZMod (3 ^ k)) = s.val) ↔
    ((2 : ZMod (3 ^ (k + 1))) ^ (a + 1)) * ((r.val.val + j.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
      ((3 * s.val.val + 1 : ℕ) : ZMod (3 ^ (k + 1))) := by
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
  set m := r.val.val + j.val * 3 ^ k
  set X := 2 ^ (a + 1) * m
  have hX_pos : 1 ≤ X := by
    have hr_ne0 : r.val.val ≠ 0 := by
      intro h0
      have hr0 : r.val = 0 := by
        apply ZMod.val_injective (3 ^ k); rw [h0, ZMod.val_zero]
      have h10 : (1 : ZMod (3 ^ k)) = 0 := by
        calc (1 : ZMod (3 ^ k)) = r.val * r.inv := r.val_inv.symm
          _ = 0 * r.inv := by rw [hr0]
          _ = 0 := zero_mul _
      have hcard : 1 < 3 ^ k := by
        calc 1 < 3 ^ 1 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have : Nontrivial (ZMod (3 ^ k)) := ZMod.nontrivial_iff.mpr (by omega)
      exact one_ne_zero h10
    have : 1 ≤ m := by omega
    exact Nat.mul_pos (by positivity) this
  have hcastX : ((2 : ZMod (3 ^ (k + 1))) ^ (a + 1)) * ((m : ℕ) : ZMod (3 ^ (k + 1))) =
      ((X : ℕ) : ZMod (3 ^ (k + 1))) := by dsimp [X]; push_cast; rfl
  rw [hcastX, ZMod.natCast_eq_natCast_iff]
  constructor
  · rintro ⟨hmod3, hdiv_eq⟩
    have hX_eq : X = 3 * ((X - 1) / 3) + 1 := by omega
    have hmod_3k : (X - 1) / 3 ≡ s.val.val [MOD 3 ^ k] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]; exact hdiv_eq
    have hmul3 : 3 * ((X - 1) / 3) ≡ 3 * s.val.val [MOD 3 * 3 ^ k] :=
      Nat.ModEq.mul_left' 3 hmod_3k
    rw [show 3 * 3 ^ k = 3 ^ (k + 1) by rw [pow_succ']] at hmul3
    rw [hX_eq]; exact hmul3.add_right 1
  · intro hmodeq
    have h3_dvd : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
    have hmod3 : X % 3 = 1 := by
      have h1 := hmodeq.of_dvd h3_dvd
      change X % 3 = (3 * s.val.val + 1) % 3 at h1
      rw [h1]; omega
    refine ⟨hmod3, ?_⟩
    have hX_eq : X = 3 * ((X - 1) / 3) + 1 := by omega
    rw [hX_eq] at hmodeq
    have hcancel1 : 3 * ((X - 1) / 3) ≡ 3 * s.val.val [MOD 3 * 3 ^ k] := by
      rw [show 3 * 3 ^ k = 3 ^ (k + 1) by rw [pow_succ']]
      exact Nat.ModEq.add_right_cancel' 1 hmodeq
    have hcancel3 : (X - 1) / 3 ≡ s.val.val [MOD 3 ^ k] :=
      Nat.ModEq.mul_left_cancel' (by norm_num : 3 ≠ 0) hcancel1
    rw [← ZMod.natCast_eq_natCast_iff] at hcancel3
    rwa [ZMod.natCast_zmod_val] at hcancel3

private lemma summable_backwardTree_geom_w272 (α : ℝ) (hα : 0 < α) :
    Summable (fun a : ℕ => (3 / (2 : ℝ) ^ (a + 1)) ^ α) := by
  have hrew : (fun a : ℕ => (3 / (2 : ℝ) ^ (a + 1)) ^ α) =
      (fun a : ℕ => ((3 : ℝ) ^ α * (2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ a) := by
    ext a
    rw [Real.div_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast (2 : ℝ) (a + 1), div_eq_mul_inv,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) a, ← Real.rpow_mul (by norm_num),
      mul_assoc, ← Real.rpow_add (by norm_num)]
    congr 2; push_cast; ring
  rw [hrew]
  have hr_lt1 : (2 : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
  exact (summable_geometric_of_lt_one (by positivity) hr_lt1).mul_left _

/-- **Pillar 2, Theorem 7 (`theorem_universal_3adic_backward_tree_column_sum`).**
Exact Universal `(ZMod (3^k))ˣ` Backward-Tree Criticality & Tao-Measure Identity (Wave 271D Theorem 2.1):
For EVERY `k ≥ 1` and EVERY real `α > 0`:
1. Every entry `backwardTreeKernel k α r s` is nonnegative (`0 ≤ backwardTreeKernel k α r s`);
2. EVERY column sum `∑ r : (ZMod (3^k))ˣ, backwardTreeKernel k α r s` equals
   `(3 : ℝ)^(α - 1) / ((2 : ℝ)^α - 1)` identically;
3. At `α = 1`, every column sum equals `1` identically (`λ_PF^{(k)}(1) = 1`), AND for EVERY
   `r, s : (ZMod (3^k))ˣ`, `backwardTreeKernel k 1 r s = taoSyracuseKernel k s r`
   (identifying `(L_1^{(k)})^T` identically with Tao's `3`-adic Syracuse Markov kernel)! -/
theorem theorem_universal_3adic_backward_tree_column_sum
    (k : ℕ) (hk : 1 ≤ k) :
    (∀ (α : ℝ) (r s : (ZMod (3 ^ k))ˣ), 0 < α → 0 ≤ backwardTreeKernel k α r s) ∧
    (∀ (α : ℝ) (s : (ZMod (3 ^ k))ˣ), 0 < α →
      ∑ r : (ZMod (3 ^ k))ˣ, backwardTreeKernel k α r s =
        (3 : ℝ) ^ (α - 1) / ((2 : ℝ) ^ α - 1)) ∧
    (∀ (r s : (ZMod (3 ^ k))ˣ), backwardTreeKernel k 1 r s = taoSyracuseKernel k s r) ∧
    (∀ (s : (ZMod (3 ^ k))ˣ), ∑ r : (ZMod (3 ^ k))ˣ, taoSyracuseKernel k s r = 1) := by
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
  have hnonneg : ∀ (α : ℝ) (r s : (ZMod (3 ^ k))ˣ), 0 < α → 0 ≤ backwardTreeKernel k α r s := by
    intro α r s _
    unfold backwardTreeKernel
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => tsum_nonneg fun a => ?_)
    split_ifs <;> positivity
  have hsumm_term : ∀ (α : ℝ) (r s : (ZMod (3 ^ k))ˣ) (j : Fin 3), 0 < α →
      Summable (fun a : ℕ =>
        if (2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k)) % 3 = 1 ∧
           (((2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k) - 1) / 3 : ℕ) : ZMod (3 ^ k)) = s.val
        then (3 / (2 : ℝ) ^ (a + 1)) ^ α else 0) := by
    intro α r s j hα
    refine Summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity) (fun a => ?_)
      (summable_backwardTree_geom_w272 α hα)
    split_ifs <;> [exact le_rfl; positivity]
  have hcol_sum : ∀ (α : ℝ) (s : (ZMod (3 ^ k))ˣ), 0 < α →
      ∑ r : (ZMod (3 ^ k))ˣ, backwardTreeKernel k α r s =
        (3 : ℝ) ^ (α - 1) / ((2 : ℝ) ^ α - 1) := by
    intro α s hα
    unfold backwardTreeKernel
    rw [← Finset.mul_sum]
    have hswap1 : ∑ r : (ZMod (3 ^ k))ˣ, ∑ j : Fin 3,
        (∑' a : ℕ,
          if (2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k)) % 3 = 1 ∧
             (((2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k) - 1) / 3 : ℕ) : ZMod (3 ^ k)) = s.val
          then (3 / (2 : ℝ) ^ (a + 1)) ^ α else 0) =
        ∑' a : ℕ, ∑ r : (ZMod (3 ^ k))ˣ, ∑ j : Fin 3,
          if (2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k)) % 3 = 1 ∧
             (((2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k) - 1) / 3 : ℕ) : ZMod (3 ^ k)) = s.val
          then (3 / (2 : ℝ) ^ (a + 1)) ^ α else 0 := by
      have hinner : ∀ r : (ZMod (3 ^ k))ˣ,
          (∑ j : Fin 3, ∑' a : ℕ,
            if (2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k)) % 3 = 1 ∧
               (((2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k) - 1) / 3 : ℕ) : ZMod (3 ^ k)) = s.val
            then (3 / (2 : ℝ) ^ (a + 1)) ^ α else 0) =
          ∑' a : ℕ, ∑ j : Fin 3,
            if (2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k)) % 3 = 1 ∧
               (((2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k) - 1) / 3 : ℕ) : ZMod (3 ^ k)) = s.val
            then (3 / (2 : ℝ) ^ (a + 1)) ^ α else 0 := fun r =>
        (Summable.tsum_finsetSum fun j _ => hsumm_term α r s j hα).symm
      simp_rw [hinner]
      exact (Summable.tsum_finsetSum fun r _ =>
        summable_sum fun j _ => hsumm_term α r s j hα).symm
    rw [hswap1]
    -- For each `a : ℕ`, there is a UNIQUE `(r, j) : (ZMod (3^k))ˣ × Fin 3` matching `2^(a+1) * m = 3*s + 1` in `ZMod (3^(k+1))`!
    have huniq_a : ∀ a : ℕ,
        (∑ r : (ZMod (3 ^ k))ˣ, ∑ j : Fin 3,
          if (2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k)) % 3 = 1 ∧
             (((2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k) - 1) / 3 : ℕ) : ZMod (3 ^ k)) = s.val
          then (3 / (2 : ℝ) ^ (a + 1)) ^ α else 0) =
        (3 / (2 : ℝ) ^ (a + 1)) ^ α := by
      intro a
      simp_rw [backwardTree_cond_iff_mod_3k1 k hk _ s _ a]
      -- Construct the unique target `m_target ∈ (ZMod (3^(k+1)))ˣ`.
      have h2unit : IsUnit ((2 : ZMod (3 ^ (k + 1))) ^ (a + 1)) :=
        ((ZMod.isUnit_iff_coprime 2 (3 ^ (k + 1))).mpr
          (Nat.coprime_two_left.mpr (Odd.pow ⟨1, by norm_num⟩))).pow (a + 1)
      obtain ⟨u2, hu2⟩ := h2unit
      set target : ZMod (3 ^ (k + 1)) := u2.inv * ((3 * s.val.val + 1 : ℕ) : ZMod (3 ^ (k + 1)))
      have htarget_unit : IsUnit target := by
        refine IsUnit.mul (isUnit_iff_exists_inv.mpr ⟨u2.val, u2.inv_val⟩) ?_
        rw [ZMod.isUnit_iff_coprime]
        refine Nat.Coprime.pow_right (k + 1) ?_
        exact Nat.coprime_comm.mp (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega))
      have htarget_lt : target.val < 3 ^ (k + 1) := ZMod.val_lt target
      set r0_nat : ℕ := target.val % 3 ^ k
      set j0_nat : ℕ := target.val / 3 ^ k
      have hj0_lt : j0_nat < 3 := by
        dsimp only [j0_nat]; rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ'] using htarget_lt
      have hr0_unit : IsUnit ((r0_nat : ℕ) : ZMod (3 ^ k)) := by
        rw [ZMod.isUnit_iff_coprime]
        have hcop_t : Nat.Coprime target.val (3 ^ (k + 1)) := by
          have h1 := (ZMod.isUnit_iff_coprime target.val (3 ^ (k + 1))).mp (by rwa [ZMod.natCast_zmod_val])
          exact h1
        have hnot3 : ¬ (3 ∣ target.val) := by
          intro h3; have := Nat.dvd_gcd h3 (dvd_pow_self 3 (by omega : k + 1 ≠ 0))
          rw [hcop_t.gcd_eq_one] at this; omega
        have hnot3_r0 : ¬ (3 ∣ r0_nat) := by
          intro h3; apply hnot3
          have hdiv := Nat.div_add_mod target.val (3 ^ k)
          have h3k : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
          rw [← hdiv]; exact dvd_add (dvd_mul_of_dvd_left h3k _) h3
        exact Nat.Coprime.pow_right k (Nat.coprime_comm.mp (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3_r0))
      let r0 : (ZMod (3 ^ k))ˣ := hr0_unit.unit
      let j0 : Fin 3 := ⟨j0_nat, hj0_lt⟩
      have hr0_val : r0.val.val = r0_nat := by
        have h1 : r0.val = ((r0_nat : ℕ) : ZMod (3 ^ k)) := rfl
        rw [h1, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by positivity))]
      have hcomb0 : r0.val.val + j0.val * 3 ^ k = target.val := by
        rw [hr0_val]; dsimp only [r0_nat, j0, j0_nat]
        linarith [Nat.div_add_mod target.val (3 ^ k)]
      have hpair_iff : ∀ (r : (ZMod (3 ^ k))ˣ) (j : Fin 3),
          ((2 : ZMod (3 ^ (k + 1))) ^ (a + 1)) * ((r.val.val + j.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
            ((3 * s.val.val + 1 : ℕ) : ZMod (3 ^ (k + 1))) ↔ (r = r0 ∧ j = j0) := by
        intro r j; constructor
        · intro heq
          have hm_eq : ((r.val.val + j.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) = target := by
            calc ((r.val.val + j.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))
                = u2.inv * (u2.val * ((r.val.val + j.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) := by
                    rw [← mul_assoc, u2.inv_val, one_mul]
              _ = u2.inv * ((3 * s.val.val + 1 : ℕ) : ZMod (3 ^ (k + 1))) := by rw [hu2, heq]
          have hlt_m : r.val.val + j.val * 3 ^ k < 3 ^ (k + 1) := by
            have hrlt := ZMod.val_lt r.val; have hjlt := j.isLt
            rw [pow_succ]; nlinarith
          have hval_m : r.val.val + j.val * 3 ^ k = target.val := by
            have := congrArg ZMod.val hm_eq
            rwa [ZMod.val_natCast_of_lt hlt_m] at this
          have hr_eq : r.val.val = r0.val.val := by
            rw [hr0_val]; dsimp only [r0_nat]; rw [← hval_m, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (ZMod.val_lt r.val)]
          have hj_eq : j.val = j0.val := by
            dsimp only [j0, j0_nat]; rw [← hval_m, Nat.add_mul_div_right _ _ (by positivity),
              Nat.div_eq_of_lt (ZMod.val_lt r.val), zero_add]
          exact ⟨Units.ext (ZMod.val_injective (3 ^ k) hr_eq), Fin.ext hj_eq⟩
        · rintro ⟨rfl, rfl⟩
          rw [hcomb0, ZMod.natCast_zmod_val]
          dsimp only [target]
          rw [← hu2, ← mul_assoc, u2.val_inv, one_mul]
      simp_rw [hpair_iff]
      rw [← Fintype.sum_prod_type']
      have hrew : (∑ p : (ZMod (3 ^ k))ˣ × Fin 3, if p.1 = r0 ∧ p.2 = j0 then (3 / (2 : ℝ) ^ (a + 1)) ^ α else 0) =
          ∑ p : (ZMod (3 ^ k))ˣ × Fin 3, if p = (r0, j0) then (3 / (2 : ℝ) ^ (a + 1)) ^ α else 0 := by
        refine Finset.sum_congr rfl fun p _ => by simp [Prod.ext_iff]
      rw [hrew, Finset.sum_ite_eq' Finset.univ (r0, j0)]; simp
    simp_rw [huniq_a]
    -- Evaluate `(1 / 3) * ∑' a : ℕ, (3 / 2^(a + 1))^α = 3^(α - 1) / (2^α - 1)`.
    have hgeom : ∑' a : ℕ, (3 / (2 : ℝ) ^ (a + 1)) ^ α =
        (3 : ℝ) ^ α * ((2 : ℝ) ^ (-α) / (1 - (2 : ℝ) ^ (-α))) := by
      have hrew : (fun a : ℕ => (3 / (2 : ℝ) ^ (a + 1)) ^ α) =
          (fun a : ℕ => ((3 : ℝ) ^ α * (2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ a) := by
        ext a
        rw [Real.div_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast (2 : ℝ) (a + 1), div_eq_mul_inv,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) a, ← Real.rpow_mul (by norm_num),
          mul_assoc, ← Real.rpow_add (by norm_num)]
        congr 2; push_cast; ring
      rw [hrew, tsum_mul_left,
        tsum_geometric_of_lt_one (by positivity) (by
          rw [Real.rpow_neg (by norm_num)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα))]
      ring
    rw [hgeom]
    have h2a_gt1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    have h2neg : (2 : ℝ) ^ (-α) = ((2 : ℝ) ^ α)⁻¹ := Real.rpow_neg (by norm_num) α
    have h3sub : (3 : ℝ) ^ (α - 1) = (1 / 3 : ℝ) * (3 : ℝ) ^ α := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
    rw [h3sub, h2neg]
    have h2ne : (2 : ℝ) ^ α ≠ 0 := by positivity
    have h2sub_ne : (2 : ℝ) ^ α - 1 ≠ 0 := by linarith
    have h1sub_ne : 1 - ((2 : ℝ) ^ α)⁻¹ ≠ 0 := by
      intro h0
      have : ((2 : ℝ) ^ α)⁻¹ = 1 := by linarith
      have : (2 : ℝ) ^ α = 1 := inv_eq_one.mp this
      linarith
    field_simp [h2ne, h2sub_ne, h1sub_ne]
  -- Part 3: Exact identity `backwardTreeKernel k 1 r s = taoSyracuseKernel k s r`!
  have htao_id : ∀ (r s : (ZMod (3 ^ k))ˣ), backwardTreeKernel k 1 r s = taoSyracuseKernel k s r := by
    intro r s
    unfold backwardTreeKernel taoSyracuseKernel
    rw [← (Summable.tsum_finsetSum fun j _ => hsumm_term 1 r s j (by norm_num))]
    rw [← tsum_mul_left]
    refine tsum_congr fun a => ?_
    simp_rw [backwardTree_cond_iff_mod_3k1 k hk r s _ a, Real.rpow_one]
    by_cases hmod_k : ((2 : ZMod (3 ^ k)) ^ (a + 1)) * r.val = (3 : ZMod (3 ^ k)) * s.val + 1
    · rw [ite_eq_left hmod_k]
      -- There is a UNIQUE `j₀ : Fin 3` lifting `2^(a+1) * r ≡ 3*s + 1 (mod 3^k)` to `mod 3^(k+1)`!
      have hdiv_3k : 3 ^ k ∣ (2 ^ (a + 1) * r.val.val + 3 ^ (k + 1) - (3 * s.val.val + 1) % 3 ^ (k + 1)) := by
        have hmod_nat : 2 ^ (a + 1) * r.val.val ≡ 3 * s.val.val + 1 [MOD 3 ^ k] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          simpa using hmod_k
        have hmod_nat2 : (3 * s.val.val + 1) % 3 ^ (k + 1) ≡ 3 * s.val.val + 1 [MOD 3 ^ k] :=
          (Nat.mod_modEq _ _).of_dvd (Nat.pow_dvd_pow 3 (by omega))
        have hdiff_mod : 2 ^ (a + 1) * r.val.val % 3 ^ k = ((3 * s.val.val + 1) % 3 ^ (k + 1)) % 3 ^ k :=
          hmod_nat.trans hmod_nat2.symm
        have hle_lt : (3 * s.val.val + 1) % 3 ^ (k + 1) < 3 ^ (k + 1) := Nat.mod_lt _ (by positivity)
        have h3k_dvd : 3 ^ k ∣ 3 ^ (k + 1) := Nat.pow_dvd_pow 3 (by omega)
        have hzero_z : (((2 ^ (a + 1) * r.val.val + 3 ^ (k + 1) - (3 * s.val.val + 1) % 3 ^ (k + 1) : ℕ) : ZMod (3 ^ k))) = 0 := by
          have h3k1_0 : ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h3k_dvd
          rw [Nat.cast_sub (by omega), Nat.cast_add, h3k1_0, add_zero]
          have : (((2 ^ (a + 1) * r.val.val : ℕ) : ZMod (3 ^ k))) =
              ((((3 * s.val.val + 1) % 3 ^ (k + 1) : ℕ) : ZMod (3 ^ k))) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact hdiff_mod
          rw [this, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hzero_z
      -- Existence and uniqueness of `j₀ : Fin 3`.
      have hlift_iff : ∀ j : Fin 3,
          ((2 : ZMod (3 ^ (k + 1))) ^ (a + 1)) * ((r.val.val + j.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
            ((3 * s.val.val + 1 : ℕ) : ZMod (3 ^ (k + 1))) ↔
          (((2 ^ (a + 1) * j.val : ℕ) : ZMod 3) +
            (((2 ^ (a + 1) * r.val.val + 3 ^ (k + 1) - (3 * s.val.val + 1) % 3 ^ (k + 1)) / 3 ^ k : ℕ) : ZMod 3) = 0) := by
        intro j
        set rem := (2 ^ (a + 1) * r.val.val + 3 ^ (k + 1) - (3 * s.val.val + 1) % 3 ^ (k + 1)) / 3 ^ k
        have hrem_eq : rem * 3 ^ k = 2 ^ (a + 1) * r.val.val + 3 ^ (k + 1) - (3 * s.val.val + 1) % 3 ^ (k + 1) :=
          Nat.div_mul_cancel hdiv_3k
        have hlt_mod : (3 * s.val.val + 1) % 3 ^ (k + 1) < 3 ^ (k + 1) := Nat.mod_lt _ (by positivity)
        have hLHS_cast : ((2 : ZMod (3 ^ (k + 1))) ^ (a + 1)) * ((r.val.val + j.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
            ((2 ^ (a + 1) * r.val.val + (2 ^ (a + 1) * j.val) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
          push_cast; ring
        have h3k1_0 : ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1))) = 0 := ZMod.natCast_self (3 ^ (k + 1))
        rw [hLHS_cast]
        constructor
        · intro heq
          have hmod_eq : 2 ^ (a + 1) * r.val.val + (2 ^ (a + 1) * j.val) * 3 ^ k ≡
              (3 * s.val.val + 1) % 3 ^ (k + 1) [MOD 3 ^ (k + 1)] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            have h1 : (((3 * s.val.val + 1) % 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1))) =
                ((3 * s.val.val + 1 : ℕ) : ZMod (3 ^ (k + 1))) := by
              rw [ZMod.natCast_eq_natCast_iff']; exact Nat.mod_mod _ _
            rw [h1]; exact heq
          have hdvd_sum : 3 ^ (k + 1) ∣ (2 ^ (a + 1) * j.val + rem) * 3 ^ k := by
            have heq_n : (2 ^ (a + 1) * j.val + rem) * 3 ^ k + (3 * s.val.val + 1) % 3 ^ (k + 1) =
                (2 ^ (a + 1) * r.val.val + (2 ^ (a + 1) * j.val) * 3 ^ k) + 3 ^ (k + 1) := by
              rw [add_mul, hrem_eq]; omega
            have hz : ((((2 ^ (a + 1) * j.val + rem) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) = 0 := by
              have hz1 : (((2 ^ (a + 1) * j.val + rem) * 3 ^ k + (3 * s.val.val + 1) % 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1))) =
                  (((2 ^ (a + 1) * r.val.val + (2 ^ (a + 1) * j.val) * 3 ^ k) + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1))) := by
                rw [heq_n]
              rw [Nat.cast_add, Nat.cast_add, h3k1_0, add_zero] at hz1
              have hz2 : (((2 ^ (a + 1) * r.val.val + (2 ^ (a + 1) * j.val) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
                  ((((3 * s.val.val + 1) % 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1)))) := by
                rw [ZMod.natCast_eq_natCast_iff]; exact hmod_eq
              linear_combination hz1 + hz2
            exact (ZMod.natCast_eq_zero_iff _ _).mp hz
          rw [pow_succ'] at hdvd_sum
          have h3dvd : 3 ∣ (2 ^ (a + 1) * j.val + rem) :=
            (mul_dvd_mul_iff_right (by positivity : 3 ^ k ≠ 0)).mp hdvd_sum
          have := (ZMod.natCast_eq_zero_iff _ 3).mpr h3dvd
          simpa using this
        · intro hz3
          have h3dvd : 3 ∣ (2 ^ (a + 1) * j.val + rem) :=
            (ZMod.natCast_eq_zero_iff _ 3).mp (by simpa using hz3)
          have hdvd_3k1 : 3 ^ (k + 1) ∣ (2 ^ (a + 1) * j.val + rem) * 3 ^ k := by
            rw [pow_succ']
            exact mul_dvd_mul_right h3dvd (3 ^ k)
          have heq_n : (2 ^ (a + 1) * j.val + rem) * 3 ^ k + (3 * s.val.val + 1) % 3 ^ (k + 1) =
              (2 ^ (a + 1) * r.val.val + (2 ^ (a + 1) * j.val) * 3 ^ k) + 3 ^ (k + 1) := by
            rw [add_mul, hrem_eq]; omega
          have hz1 : (((2 ^ (a + 1) * j.val + rem) * 3 ^ k + (3 * s.val.val + 1) % 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1))) =
              (((2 ^ (a + 1) * r.val.val + (2 ^ (a + 1) * j.val) * 3 ^ k) + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1))) := by
            rw [heq_n]
          have hz0 : ((((2 ^ (a + 1) * j.val + rem) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_3k1
          have h1 : (((3 * s.val.val + 1) % 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1))) =
              ((3 * s.val.val + 1 : ℕ) : ZMod (3 ^ (k + 1))) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact Nat.mod_mod _ _
          rw [Nat.cast_add, Nat.cast_add, hz0, zero_add, h3k1_0, add_zero, h1] at hz1
          exact hz1.symm
      simp_rw [hlift_iff]
      set rem := (2 ^ (a + 1) * r.val.val + 3 ^ (k + 1) - (3 * s.val.val + 1) % 3 ^ (k + 1)) / 3 ^ k
      have h2unit3 : IsUnit ((2 : ZMod 3) ^ (a + 1)) :=
        ((ZMod.isUnit_iff_coprime 2 3).mpr (by decide)).pow (a + 1)
      obtain ⟨u3, hu3⟩ := h2unit3
      set j0_z : ZMod 3 := -(u3.inv * (rem : ZMod 3))
      let j0 : Fin 3 := ⟨j0_z.val, ZMod.val_lt j0_z⟩
      have hj_iff : ∀ j : Fin 3,
          (((2 ^ (a + 1) * j.val : ℕ) : ZMod 3) + (rem : ZMod 3) = 0) ↔ j = j0 := by
        intro j
        have hlhs : (((2 ^ (a + 1) * j.val : ℕ) : ZMod 3)) = u3.val * (j.val : ZMod 3) := by
          rw [hu3]; push_cast; rfl
        rw [hlhs]
        constructor
        · intro h0
          have h1 : (j.val : ZMod 3) = j0_z := by
            dsimp only [j0_z]
            calc (j.val : ZMod 3) = u3.inv * (u3.val * (j.val : ZMod 3)) := by
                    rw [← mul_assoc, u3.inv_val, one_mul]
              _ = u3.inv * (-(rem : ZMod 3)) := by
                    have : u3.val * (j.val : ZMod 3) = -(rem : ZMod 3) := eq_neg_of_add_eq_zero_left h0
                    rw [this]
              _ = -(u3.inv * (rem : ZMod 3)) := by ring
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_natCast_of_lt j.isLt] at hv
          exact Fin.ext hv
        · rintro rfl
          have hv : ((j0.val : ℕ) : ZMod 3) = j0_z := ZMod.natCast_zmod_val j0_z
          rw [hv]; dsimp only [j0_z]
          rw [mul_neg, ← mul_assoc, u3.val_inv, one_mul, neg_add_cancel]
      simp_rw [hj_iff, Finset.sum_ite_eq' Finset.univ j0]
      simp only [Finset.mem_univ, ↓reduceIte, one_div, inv_pow]; ring
    · rw [ite_eq_right hmod_k]
      have hzero : ∀ j : Fin 3,
          ¬ (((2 : ZMod (3 ^ (k + 1))) ^ (a + 1)) * ((r.val.val + j.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
            ((3 * s.val.val + 1 : ℕ) : ZMod (3 ^ (k + 1)))) := by
        intro j heq
        apply hmod_k
        have hmodeq1 : 2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k) ≡ 3 * s.val.val + 1 [MOD 3 ^ (k + 1)] := by
          rw [← ZMod.natCast_eq_natCast_iff]; simpa [Nat.cast_mul, Nat.cast_pow] using heq
        have hmodeq2 : 2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k) ≡ 3 * s.val.val + 1 [MOD 3 ^ k] :=
          hmodeq1.of_dvd (Nat.pow_dvd_pow 3 (by omega))
        have hcast2 : (((2 ^ (a + 1) * (r.val.val + j.val * 3 ^ k) : ℕ) : ZMod (3 ^ k))) =
            ((3 * s.val.val + 1 : ℕ) : ZMod (3 ^ k)) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodeq2
        have h3k0 : ((3 ^ k : ℕ) : ZMod (3 ^ k)) = 0 := ZMod.natCast_self (3 ^ k)
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, h3k0, mul_zero, add_zero,
          Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast2
        simpa using hcast2
      have hsum0 : ∑ j : Fin 3,
          (if ((2 : ZMod (3 ^ (k + 1))) ^ (a + 1)) * ((r.val.val + j.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
              ((3 * s.val.val + 1 : ℕ) : ZMod (3 ^ (k + 1)))
            then 3 / (2 : ℝ) ^ (a + 1) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right (hzero j)
      rw [hsum0, mul_zero]
  have htao_sum : ∀ s : (ZMod (3 ^ k))ˣ, ∑ r : (ZMod (3 ^ k))ˣ, taoSyracuseKernel k s r = 1 := by
    intro s
    have h1 : ∑ r : (ZMod (3 ^ k))ˣ, taoSyracuseKernel k s r =
        ∑ r : (ZMod (3 ^ k))ˣ, backwardTreeKernel k 1 r s :=
      Finset.sum_congr rfl fun r _ => (htao_id r s).symm
    rw [h1, hcol_sum 1 s (by norm_num)]
    norm_num
  exact ⟨hnonneg, hcol_sum, htao_id, htao_sum⟩

end Pillar2PeriodicRCWAAnd3Adic

/-! ============================================================================================
## PILLAR 3 — POINTWISE 1-STEP SPINE VARIANCE IDENTITY, UNCONDITIONAL `(1/8)(ln L)²`
## SUPER-LOGARITHMIC `SOL` ENTROPY DEFICIT, LOG-`k`-FREE BINOMIAL BOUND, & 2-STEP `Q_k` / FAIR-COIN
============================================================================================ -/

section Pillar3SuperlogSOLAndFairCoin

open Collatz.Wave270
open Collatz.Wave271

/-- Binary Shannon entropy `H_bin(p) = -p log p - (1 - p) log (1 - p)`. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p) - (1 - p) * Real.log (1 - p)

/-- 2-step denominator-free cross-correlation `Q_k(φ) = (1 + r_{k-1}(4 φ)) * r_k(2 φ)`. -/
noncomputable def solQ2Step (k : ℕ) (φ : ℝ) : ℝ :=
  (1 + solDriftR (k - 1) (4 * φ)) * solDriftR k (2 * φ)

/-- Exact `2^N`-dyadic-grid Lebesgue average of `-log f_L(φ)`. -/
noncomputable def solLyapGrid (N L : ℕ) : ℝ :=
  (1 / (2 ^ N : ℝ)) *
    ∑ j : Fin (2 ^ N), (-Real.log (solDensity L ((j.val : ℝ) / (2 ^ N : ℝ))))

/-- Exact `2^N`-dyadic-grid Lebesgue average of `r_k(ψ)²`. -/
noncomputable def solLebR2Grid (N k : ℕ) : ℝ :=
  (1 / (2 ^ N : ℝ)) *
    ∑ j : Fin (2 ^ N), (solDriftR k ((j.val : ℝ) / (2 ^ N : ℝ))) ^ 2

/-- **Pillar 3, Theorem 8 (`theorem_sol_one_step_pointwise_variance_identity`).**
Exact Pointwise 1-Step Spine Variance Identity (Wave 271B Theorem 1(1)):
For EVERY `k : ℕ`, EVERY unit vector `u : Fin (k + 1) → ℂ` (`∑ |u_s|² = 1`), and EVERY `φ : ℝ`:
letting `r = Re⟨u, S_φ u⟩`, `p₀ = (1 + r) / 2`, `p₁ = (1 - r) / 2`, `μ = ∑ s |u_s|²`,
`V = ∑ (s - μ)² |u_s|²`, centered overlap moments `c₁, c₂`, and normalized children `u^{(0)}, u^{(1)}`
with means `μ₀, μ₁` and variances `V₀, V₁`:
1. `0 < p₀` and `0 < p₁` automatically (for every finite-support unit vector!),
2. `|c₂| ≤ V + 1 / 4`,
3. `μ₀ = μ + 1 / 2 + c₁ / (2 * p₀)`, `μ₁ = μ + 1 / 2 - c₁ / (2 * p₁)`,
4. `p₀ * V₀ = (1 / 2) * (V + 1 / 4) + (1 / 2) * c₂ - c₁² / (4 * p₀)` and
   `p₁ * V₁ = (1 / 2) * (V + 1 / 4) - (1 / 2) * c₂ - c₁² / (4 * p₁)`,
5. `p₀ * V₀ + p₁ * V₁ = V + 1 / 4 - c₁² / (4 * p₀ * p₁) ≤ V + 1 / 4`,
6. For EVERY `α : ℝ`, the exact `α`-tilted master identity:
   `p₀^(1+α) * V₀ + p₁^(1+α) * V₁ = (p₀^(1+α) + p₁^(1+α)) * (V + 1/4) + ((p₀^α - p₁^α) / 2) * (c₂ - r * (V + 1/4)) - (c₁² / 4) * (p₀^(α-1) + p₁^(α-1))`! -/
theorem theorem_sol_one_step_pointwise_variance_identity
    (k : ℕ) (u : Fin (k + 1) → ℂ) (φ : ℝ)
    (hunit : ∑ s : Fin (k + 1), Complex.normSq (u s) = 1) :
    let a : Fin (k + 2) → ℂ := fun s => if h : s.val < k + 1 then u ⟨s.val, h⟩ else 0
    let b : Fin (k + 2) → ℂ := fun s =>
      if h : 0 < s.val then eTorusW270 (-((3 : ℝ) ^ (s.val - 1)) * φ) * u ⟨s.val - 1, by omega⟩ else 0
    let w0 : Fin (k + 2) → ℂ := fun s => (a s + b s) / 2
    let w1 : Fin (k + 2) → ℂ := fun s => (a s - b s) / 2
    let μ : ℝ := ∑ s : Fin (k + 1), (s.val : ℝ) * Complex.normSq (u s)
    let V : ℝ := ∑ s : Fin (k + 1), ((s.val : ℝ) - μ) ^ 2 * Complex.normSq (u s)
    let r : ℝ := ∑ s : Fin k, (star (u ⟨s.val + 1, by omega⟩) *
      (eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * u ⟨s.val, by omega⟩)).re
    let c₁ : ℝ := ∑ s : Fin k, ((s.val + 1 : ℝ) - 1 / 2 - μ) * (star (u ⟨s.val + 1, by omega⟩) *
      (eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * u ⟨s.val, by omega⟩)).re
    let c₂ : ℝ := ∑ s : Fin k, ((s.val + 1 : ℝ) - 1 / 2 - μ) ^ 2 * (star (u ⟨s.val + 1, by omega⟩) *
      (eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * u ⟨s.val, by omega⟩)).re
    let p₀ : ℝ := (1 + r) / 2
    let p₁ : ℝ := (1 - r) / 2
    let μ₀ : ℝ := (∑ s : Fin (k + 2), (s.val : ℝ) * Complex.normSq (w0 s)) / p₀
    let μ₁ : ℝ := (∑ s : Fin (k + 2), (s.val : ℝ) * Complex.normSq (w1 s)) / p₁
    let V₀ : ℝ := (∑ s : Fin (k + 2), ((s.val : ℝ) - μ₀) ^ 2 * Complex.normSq (w0 s)) / p₀
    let V₁ : ℝ := (∑ s : Fin (k + 2), ((s.val : ℝ) - μ₁) ^ 2 * Complex.normSq (w1 s)) / p₁
    0 < p₀ ∧ 0 < p₁ ∧
    |c₂| ≤ V + 1 / 4 ∧
    μ₀ = μ + 1 / 2 + c₁ / (2 * p₀) ∧
    μ₁ = μ + 1 / 2 - c₁ / (2 * p₁) ∧
    p₀ * V₀ = (1 / 2 : ℝ) * (V + 1 / 4) + (1 / 2 : ℝ) * c₂ - c₁ ^ 2 / (4 * p₀) ∧
    p₁ * V₁ = (1 / 2 : ℝ) * (V + 1 / 4) - (1 / 2 : ℝ) * c₂ - c₁ ^ 2 / (4 * p₁) ∧
    p₀ * V₀ + p₁ * V₁ = V + 1 / 4 - c₁ ^ 2 / (4 * p₀ * p₁) ∧
    p₀ * V₀ + p₁ * V₁ ≤ V + 1 / 4 ∧
    (∀ α : ℝ,
      p₀ ^ (1 + α) * V₀ + p₁ ^ (1 + α) * V₁ =
        (p₀ ^ (1 + α) + p₁ ^ (1 + α)) * (V + 1 / 4) +
        ((p₀ ^ α - p₁ ^ α) / 2) * (c₂ - r * (V + 1 / 4)) -
        (c₁ ^ 2 / 4) * (p₀ ^ (α - 1) + p₁ ^ (α - 1))) := by
  intro a b w0 w1 μ V r c₁ c₂ p₀ p₁ μ₀ μ₁ V₀ V₁
  have hnorm_e : ∀ x : ℝ, Complex.normSq (eTorusW270 x) = 1 := fun x => by
    unfold eTorusW270
    have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  have ha_sum : ∀ f : ℕ → ℝ, ∑ s : Fin (k + 2), f s.val * Complex.normSq (a s) =
      ∑ s : Fin (k + 1), f s.val * Complex.normSq (u s) := by
    intro f
    rw [Fin.sum_univ_castSucc]
    have hl : a (Fin.last (k + 1)) = 0 := by dsimp [a]; simp
    rw [hl, map_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun s _ => by dsimp [a]; simp [s.isLt]
  have hb_sum : ∀ f : ℕ → ℝ, ∑ s : Fin (k + 2), f s.val * Complex.normSq (b s) =
      ∑ s : Fin (k + 1), f (s.val + 1) * Complex.normSq (u s) := by
    intro f
    rw [Fin.sum_univ_succ]
    have h0 : b 0 = 0 := by dsimp [b]
    rw [h0, map_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun s _ => by
      have hbe : b s.succ = eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * u s := by dsimp [b]
      rw [hbe, map_mul, hnorm_e, one_mul]; simp
  have hcross_sum : ∀ f : ℕ → ℝ, ∑ s : Fin (k + 2), f s.val * (star (a s) * b s).re =
      ∑ s : Fin k, f (s.val + 1) * (star (u ⟨s.val + 1, by omega⟩) *
        (eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * u ⟨s.val, by omega⟩)).re := by
    intro f
    rw [Fin.sum_univ_succ]
    have h0 : b 0 = 0 := by dsimp [b]
    rw [h0, mul_zero, Complex.zero_re, mul_zero, zero_add, Fin.sum_univ_castSucc]
    have hl : a (Fin.last k).succ = 0 := by dsimp [a]; simp
    rw [hl, star_zero, zero_mul, Complex.zero_re, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun s _ => by
      have hae : a s.castSucc.succ = u ⟨s.val + 1, by omega⟩ := by
        dsimp [a]
        have hlt : s.val + 1 < k + 1 := by omega
        exact dite_eq_left hlt
      have hbe : b s.castSucc.succ = eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * u ⟨s.val, by omega⟩ := by
        dsimp [b]
      rw [hae, hbe]; rfl
  have hnorm_w : ∀ (s : Fin (k + 2)),
      Complex.normSq (w0 s) = (1 / 4 : ℝ) * (Complex.normSq (a s) + Complex.normSq (b s) + 2 * (star (a s) * b s).re) ∧
      Complex.normSq (w1 s) = (1 / 4 : ℝ) * (Complex.normSq (a s) + Complex.normSq (b s) - 2 * (star (a s) * b s).re) := by
    intro s
    have h4 : Complex.normSq (2 : ℂ) = 4 := by norm_num
    constructor
    · dsimp only [w0]; rw [map_div₀, h4]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    · dsimp only [w1]; rw [map_div₀, h4]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  -- Norm sums of `w0, w1` equal `p₀, p₁`.
  have hw0_mass : ∑ s : Fin (k + 2), Complex.normSq (w0 s) = p₀ := by
    have h1 : ∑ s : Fin (k + 2), Complex.normSq (w0 s) =
        (1 / 4 : ℝ) * ((∑ s : Fin (k + 2), 1 * Complex.normSq (a s)) +
          (∑ s : Fin (k + 2), 1 * Complex.normSq (b s)) +
          2 * (∑ s : Fin (k + 2), 1 * (star (a s) * b s).re)) := by
      simp_rw [(hnorm_w _).1, one_mul, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, ha_sum (fun _ => 1), hb_sum (fun _ => 1), hcross_sum (fun _ => 1)]
    simp only [one_mul]
    rw [hunit]; dsimp only [p₀, r]; ring
  have hw1_mass : ∑ s : Fin (k + 2), Complex.normSq (w1 s) = p₁ := by
    have h1 : ∑ s : Fin (k + 2), Complex.normSq (w1 s) =
        (1 / 4 : ℝ) * ((∑ s : Fin (k + 2), 1 * Complex.normSq (a s)) +
          (∑ s : Fin (k + 2), 1 * Complex.normSq (b s)) -
          2 * (∑ s : Fin (k + 2), 1 * (star (a s) * b s).re)) := by
      simp_rw [(hnorm_w _).2, one_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, ha_sum (fun _ => 1), hb_sum (fun _ => 1), hcross_sum (fun _ => 1)]
    simp only [one_mul]
    rw [hunit]; dsimp only [p₁, r]; ring
  -- Automatic strict positivity `0 < p₀` and `0 < p₁` for every finite-support unit vector!
  have hp0_pos : 0 < p₀ := by
    have hnn : 0 ≤ p₀ := hw0_mass ▸ Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
    rw [h0] at hw0_mass
    have hall0 : ∀ s : Fin (k + 2), w0 s = 0 := fun s =>
      Complex.normSq_eq_zero.mp (le_antisymm (by
        have hle := Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (w0 j)) (Finset.mem_univ s)
        linarith) (Complex.normSq_nonneg _))
    have hu0 : ∀ i : ℕ, (hi : i < k + 1) → u ⟨i, hi⟩ = 0 := by
      intro i
      induction i with
      | zero =>
        intro hi
        have h := hall0 ⟨0, by omega⟩
        dsimp only [w0, a, b] at h; simp [hi] at h; exact h
      | succ i ih =>
        intro hi
        have h := hall0 ⟨i + 1, by omega⟩
        dsimp only [w0, a, b] at h
        have hprev : u ⟨i, by omega⟩ = 0 := ih (by omega)
        simp [hi, hprev] at h; exact h
    have hsum0 : ∑ s : Fin (k + 1), Complex.normSq (u s) = 0 :=
      Finset.sum_eq_zero fun s _ => by rw [hu0 s.val s.isLt, map_zero]
    linarith
  have hp1_pos : 0 < p₁ := by
    have hnn : 0 ≤ p₁ := hw1_mass ▸ Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
    rw [h0] at hw1_mass
    have hall0 : ∀ s : Fin (k + 2), w1 s = 0 := fun s =>
      Complex.normSq_eq_zero.mp (le_antisymm (by
        have hle := Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (w1 j)) (Finset.mem_univ s)
        linarith) (Complex.normSq_nonneg _))
    have hu0 : ∀ i : ℕ, (hi : i < k + 1) → u ⟨i, hi⟩ = 0 := by
      intro i
      induction i with
      | zero =>
        intro hi
        have h := hall0 ⟨0, by omega⟩
        dsimp only [w1, a, b] at h; simp [hi] at h; exact h
      | succ i ih =>
        intro hi
        have h := hall0 ⟨i + 1, by omega⟩
        dsimp only [w1, a, b] at h
        have hprev : u ⟨i, by omega⟩ = 0 := ih (by omega)
        simp [hi, hprev] at h; exact h
    have hsum0 : ∑ s : Fin (k + 1), Complex.normSq (u s) = 0 :=
      Finset.sum_eq_zero fun s _ => by rw [hu0 s.val s.isLt, map_zero]
    linarith
  -- Centered moments of `a` and `b` relative to `μ + 1/2`.
  have hZa_1 : ∑ s : Fin (k + 1), ((s.val : ℝ) - (μ + 1 / 2)) * Complex.normSq (u s) = -(1 / 2 : ℝ) := by
    have hrew : ∀ s : Fin (k + 1), ((s.val : ℝ) - (μ + 1 / 2)) * Complex.normSq (u s) =
        (s.val : ℝ) * Complex.normSq (u s) - (μ + 1 / 2) * Complex.normSq (u s) := fun _ => by ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hunit]; dsimp [μ]; ring
  have hZb_1 : ∑ s : Fin (k + 1), (((s.val + 1 : ℕ) : ℝ) - (μ + 1 / 2)) * Complex.normSq (u s) = 1 / 2 := by
    have hrew : ∀ s : Fin (k + 1), (((s.val + 1 : ℕ) : ℝ) - (μ + 1 / 2)) * Complex.normSq (u s) =
        (s.val : ℝ) * Complex.normSq (u s) + (1 / 2 - μ) * Complex.normSq (u s) := fun _ => by push_cast; ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hunit]; dsimp [μ]; ring
  have hZa_2 : ∑ s : Fin (k + 1), ((s.val : ℝ) - (μ + 1 / 2)) ^ 2 * Complex.normSq (u s) = V + 1 / 4 := by
    have hmean0 : ∑ s : Fin (k + 1), ((s.val : ℝ) - μ) * Complex.normSq (u s) = 0 := by
      have hrew : ∀ s : Fin (k + 1), ((s.val : ℝ) - μ) * Complex.normSq (u s) =
          (s.val : ℝ) * Complex.normSq (u s) - μ * Complex.normSq (u s) := fun _ => by ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hunit]; dsimp [μ]; ring
    have hrew : ∀ s : Fin (k + 1), ((s.val : ℝ) - (μ + 1 / 2)) ^ 2 * Complex.normSq (u s) =
        ((s.val : ℝ) - μ) ^ 2 * Complex.normSq (u s) -
        ((s.val : ℝ) - μ) * Complex.normSq (u s) + (1 / 4 : ℝ) * Complex.normSq (u s) := fun _ => by ring
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean0, hunit]
    dsimp [V]; ring
  have hZb_2 : ∑ s : Fin (k + 1), (((s.val + 1 : ℕ) : ℝ) - (μ + 1 / 2)) ^ 2 * Complex.normSq (u s) = V + 1 / 4 := by
    have hmean0 : ∑ s : Fin (k + 1), ((s.val : ℝ) - μ) * Complex.normSq (u s) = 0 := by
      have hrew : ∀ s : Fin (k + 1), ((s.val : ℝ) - μ) * Complex.normSq (u s) =
          (s.val : ℝ) * Complex.normSq (u s) - μ * Complex.normSq (u s) := fun _ => by ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hunit]; dsimp [μ]; ring
    have hrew : ∀ s : Fin (k + 1), (((s.val + 1 : ℕ) : ℝ) - (μ + 1 / 2)) ^ 2 * Complex.normSq (u s) =
        ((s.val : ℝ) - μ) ^ 2 * Complex.normSq (u s) +
        ((s.val : ℝ) - μ) * Complex.normSq (u s) + (1 / 4 : ℝ) * Complex.normSq (u s) := fun _ => by push_cast; ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hmean0, hunit]
    dsimp [V]; ring
  -- Bound `|c₂| ≤ V + 1/4` by AM-GM!
  have hc2_le : |c₂| ≤ V + 1 / 4 := by
    have hre_le : ∀ s : Fin k,
        |(star (u ⟨s.val + 1, by omega⟩) *
          (eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * u ⟨s.val, by omega⟩)).re| ≤
        (1 / 2 : ℝ) * (Complex.normSq (u ⟨s.val + 1, by omega⟩) + Complex.normSq (u ⟨s.val, by omega⟩)) := by
      intro s
      have h1 : |(star (u ⟨s.val + 1, by omega⟩) *
            (eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * u ⟨s.val, by omega⟩)).re| ≤
          ‖u ⟨s.val + 1, by omega⟩‖ * ‖u ⟨s.val, by omega⟩‖ := by
        calc _ ≤ ‖star (u ⟨s.val + 1, by omega⟩) *
                (eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * u ⟨s.val, by omega⟩)‖ := Complex.abs_re_le_norm _
          _ = ‖u ⟨s.val + 1, by omega⟩‖ * ‖u ⟨s.val, by omega⟩‖ := by
              rw [norm_mul, norm_mul, norm_star]
              have hne : ‖eTorusW270 (-((3 : ℝ) ^ s.val) * φ)‖ = 1 := by
                have h := hnorm_e (-((3 : ℝ) ^ s.val) * φ)
                rw [Complex.normSq_eq_norm_sq] at h
                nlinarith [norm_nonneg (eTorusW270 (-((3 : ℝ) ^ s.val) * φ))]
              rw [hne, one_mul]
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      nlinarith [sq_nonneg (‖u ⟨s.val + 1, by omega⟩‖ - ‖u ⟨s.val, by omega⟩‖)]
    have hsum1 : ∑ s : Fin k, ((s.val + 1 : ℝ) - 1 / 2 - μ) ^ 2 * Complex.normSq (u ⟨s.val + 1, by omega⟩) ≤
        V + 1 / 4 := by
      rw [← hZa_2, Fin.sum_univ_succ]
      have h0_nn : 0 ≤ (((0 : Fin (k + 1)).val : ℝ) - (μ + 1 / 2)) ^ 2 * Complex.normSq (u 0) :=
        mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
      have htail : ∑ s : Fin k, (((s.succ).val : ℝ) - (μ + 1 / 2)) ^ 2 * Complex.normSq (u s.succ) =
          ∑ s : Fin k, ((s.val + 1 : ℝ) - 1 / 2 - μ) ^ 2 * Complex.normSq (u ⟨s.val + 1, by omega⟩) :=
        Finset.sum_congr rfl fun s _ => by
          have hs_eq : s.succ = ⟨s.val + 1, by omega⟩ := rfl
          rw [hs_eq]; simp only [Nat.cast_add, Nat.cast_one]; ring
      linarith
    have hsum2 : ∑ s : Fin k, ((s.val + 1 : ℝ) - 1 / 2 - μ) ^ 2 * Complex.normSq (u ⟨s.val, by omega⟩) ≤
        V + 1 / 4 := by
      rw [← hZb_2, Fin.sum_univ_castSucc]
      have hl_nn : 0 ≤ (((((Fin.last k).val + 1 : ℕ) : ℝ)) - (μ + 1 / 2)) ^ 2 * Complex.normSq (u (Fin.last k)) :=
        mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
      have hhead : ∑ s : Fin k, ((((s.castSucc).val + 1 : ℕ) : ℝ) - (μ + 1 / 2)) ^ 2 * Complex.normSq (u s.castSucc) =
          ∑ s : Fin k, ((s.val + 1 : ℝ) - 1 / 2 - μ) ^ 2 * Complex.normSq (u ⟨s.val, by omega⟩) :=
        Finset.sum_congr rfl fun s _ => by
          have hs_eq : s.castSucc = ⟨s.val, by omega⟩ := rfl
          rw [hs_eq]; simp only [Nat.cast_add, Nat.cast_one]; ring
      linarith
    dsimp only [c₂]
    calc |∑ s : Fin k, ((s.val + 1 : ℝ) - 1 / 2 - μ) ^ 2 * (star (u ⟨s.val + 1, by omega⟩) *
            (eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * u ⟨s.val, by omega⟩)).re|
        ≤ ∑ s : Fin k, |((s.val + 1 : ℝ) - 1 / 2 - μ) ^ 2 * (star (u ⟨s.val + 1, by omega⟩) *
            (eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * u ⟨s.val, by omega⟩)).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Fin k, ((s.val + 1 : ℝ) - 1 / 2 - μ) ^ 2 *
            ((1 / 2 : ℝ) * (Complex.normSq (u ⟨s.val + 1, by omega⟩) + Complex.normSq (u ⟨s.val, by omega⟩))) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hre_le s) (sq_nonneg _)
      _ = (1 / 2 : ℝ) * ((∑ s : Fin k, ((s.val + 1 : ℝ) - 1 / 2 - μ) ^ 2 * Complex.normSq (u ⟨s.val + 1, by omega⟩)) +
            (∑ s : Fin k, ((s.val + 1 : ℝ) - 1 / 2 - μ) ^ 2 * Complex.normSq (u ⟨s.val, by omega⟩))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ V + 1 / 4 := by linarith
  -- Compute centered 1st and 2nd moments of `w0` and `w1` around `μ + 1/2`.
  have hw0_m1 : ∑ s : Fin (k + 2), ((s.val : ℝ) - (μ + 1 / 2)) * Complex.normSq (w0 s) = c₁ / 2 := by
    let f : ℕ → ℝ := fun n => (n : ℝ) - (μ + 1 / 2)
    have h1 : ∑ s : Fin (k + 2), f s.val * Complex.normSq (w0 s) =
        (1 / 4 : ℝ) * ((∑ s : Fin (k + 2), f s.val * Complex.normSq (a s)) +
          (∑ s : Fin (k + 2), f s.val * Complex.normSq (b s)) +
          2 * (∑ s : Fin (k + 2), f s.val * (star (a s) * b s).re)) := by
      have hterm : ∀ s : Fin (k + 2), f s.val * Complex.normSq (w0 s) =
          (1 / 4 : ℝ) * (f s.val * Complex.normSq (a s) + f s.val * Complex.normSq (b s) +
            2 * (f s.val * (star (a s) * b s).re)) := fun s => by rw [(hnorm_w s).1]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ s : Fin (k + 2), ((s.val : ℝ) - (μ + 1 / 2)) * Complex.normSq (w0 s)) =
        ∑ s : Fin (k + 2), f s.val * Complex.normSq (w0 s) from rfl, h1, ha_sum f, hb_sum f, hcross_sum f]
    have hc1_eq : ∑ s : Fin k, f (s.val + 1) * (star (u ⟨s.val + 1, by omega⟩) *
        (eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * u ⟨s.val, by omega⟩)).re = c₁ :=
      Finset.sum_congr rfl fun s _ => by dsimp only [f]; push_cast; ring
    rw [show (∑ s : Fin (k + 1), f s.val * Complex.normSq (u s)) = -(1 / 2 : ℝ) from hZa_1,
      show (∑ s : Fin (k + 1), f (s.val + 1) * Complex.normSq (u s)) = 1 / 2 from hZb_1, hc1_eq]
    ring
  have hw1_m1 : ∑ s : Fin (k + 2), ((s.val : ℝ) - (μ + 1 / 2)) * Complex.normSq (w1 s) = -(c₁ / 2) := by
    let f : ℕ → ℝ := fun n => (n : ℝ) - (μ + 1 / 2)
    have h1 : ∑ s : Fin (k + 2), f s.val * Complex.normSq (w1 s) =
        (1 / 4 : ℝ) * ((∑ s : Fin (k + 2), f s.val * Complex.normSq (a s)) +
          (∑ s : Fin (k + 2), f s.val * Complex.normSq (b s)) -
          2 * (∑ s : Fin (k + 2), f s.val * (star (a s) * b s).re)) := by
      have hterm : ∀ s : Fin (k + 2), f s.val * Complex.normSq (w1 s) =
          (1 / 4 : ℝ) * (f s.val * Complex.normSq (a s) + f s.val * Complex.normSq (b s) -
            2 * (f s.val * (star (a s) * b s).re)) := fun s => by rw [(hnorm_w s).2]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ s : Fin (k + 2), ((s.val : ℝ) - (μ + 1 / 2)) * Complex.normSq (w1 s)) =
        ∑ s : Fin (k + 2), f s.val * Complex.normSq (w1 s) from rfl, h1, ha_sum f, hb_sum f, hcross_sum f]
    have hc1_eq : ∑ s : Fin k, f (s.val + 1) * (star (u ⟨s.val + 1, by omega⟩) *
        (eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * u ⟨s.val, by omega⟩)).re = c₁ :=
      Finset.sum_congr rfl fun s _ => by dsimp only [f]; push_cast; ring
    rw [show (∑ s : Fin (k + 1), f s.val * Complex.normSq (u s)) = -(1 / 2 : ℝ) from hZa_1,
      show (∑ s : Fin (k + 1), f (s.val + 1) * Complex.normSq (u s)) = 1 / 2 from hZb_1, hc1_eq]
    ring
  have hw0_m2 : ∑ s : Fin (k + 2), ((s.val : ℝ) - (μ + 1 / 2)) ^ 2 * Complex.normSq (w0 s) =
      (1 / 2 : ℝ) * (V + 1 / 4) + (1 / 2 : ℝ) * c₂ := by
    let f : ℕ → ℝ := fun n => ((n : ℝ) - (μ + 1 / 2)) ^ 2
    have h1 : ∑ s : Fin (k + 2), f s.val * Complex.normSq (w0 s) =
        (1 / 4 : ℝ) * ((∑ s : Fin (k + 2), f s.val * Complex.normSq (a s)) +
          (∑ s : Fin (k + 2), f s.val * Complex.normSq (b s)) +
          2 * (∑ s : Fin (k + 2), f s.val * (star (a s) * b s).re)) := by
      have hterm : ∀ s : Fin (k + 2), f s.val * Complex.normSq (w0 s) =
          (1 / 4 : ℝ) * (f s.val * Complex.normSq (a s) + f s.val * Complex.normSq (b s) +
            2 * (f s.val * (star (a s) * b s).re)) := fun s => by rw [(hnorm_w s).1]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ s : Fin (k + 2), ((s.val : ℝ) - (μ + 1 / 2)) ^ 2 * Complex.normSq (w0 s)) =
        ∑ s : Fin (k + 2), f s.val * Complex.normSq (w0 s) from rfl, h1, ha_sum f, hb_sum f, hcross_sum f]
    have hc2_eq : ∑ s : Fin k, f (s.val + 1) * (star (u ⟨s.val + 1, by omega⟩) *
        (eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * u ⟨s.val, by omega⟩)).re = c₂ :=
      Finset.sum_congr rfl fun s _ => by dsimp only [f]; push_cast; ring
    rw [show (∑ s : Fin (k + 1), f s.val * Complex.normSq (u s)) = V + 1 / 4 from hZa_2,
      show (∑ s : Fin (k + 1), f (s.val + 1) * Complex.normSq (u s)) = V + 1 / 4 from hZb_2, hc2_eq]
    ring
  have hw1_m2 : ∑ s : Fin (k + 2), ((s.val : ℝ) - (μ + 1 / 2)) ^ 2 * Complex.normSq (w1 s) =
      (1 / 2 : ℝ) * (V + 1 / 4) - (1 / 2 : ℝ) * c₂ := by
    let f : ℕ → ℝ := fun n => ((n : ℝ) - (μ + 1 / 2)) ^ 2
    have h1 : ∑ s : Fin (k + 2), f s.val * Complex.normSq (w1 s) =
        (1 / 4 : ℝ) * ((∑ s : Fin (k + 2), f s.val * Complex.normSq (a s)) +
          (∑ s : Fin (k + 2), f s.val * Complex.normSq (b s)) -
          2 * (∑ s : Fin (k + 2), f s.val * (star (a s) * b s).re)) := by
      have hterm : ∀ s : Fin (k + 2), f s.val * Complex.normSq (w1 s) =
          (1 / 4 : ℝ) * (f s.val * Complex.normSq (a s) + f s.val * Complex.normSq (b s) -
            2 * (f s.val * (star (a s) * b s).re)) := fun s => by rw [(hnorm_w s).2]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ s : Fin (k + 2), ((s.val : ℝ) - (μ + 1 / 2)) ^ 2 * Complex.normSq (w1 s)) =
        ∑ s : Fin (k + 2), f s.val * Complex.normSq (w1 s) from rfl, h1, ha_sum f, hb_sum f, hcross_sum f]
    have hc2_eq : ∑ s : Fin k, f (s.val + 1) * (star (u ⟨s.val + 1, by omega⟩) *
        (eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * u ⟨s.val, by omega⟩)).re = c₂ :=
      Finset.sum_congr rfl fun s _ => by dsimp only [f]; push_cast; ring
    rw [show (∑ s : Fin (k + 1), f s.val * Complex.normSq (u s)) = V + 1 / 4 from hZa_2,
      show (∑ s : Fin (k + 1), f (s.val + 1) * Complex.normSq (u s)) = V + 1 / 4 from hZb_2, hc2_eq]
    ring
  -- Deduce `μ₀, μ₁` and `p₀ V₀, p₁ V₁`.
  have hμ0 : μ₀ = μ + 1 / 2 + c₁ / (2 * p₀) := by
    have hsplit : ∑ s : Fin (k + 2), (s.val : ℝ) * Complex.normSq (w0 s) =
        (μ + 1 / 2) * p₀ + c₁ / 2 := by
      rw [← hw0_mass, ← hw0_m1, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    dsimp only [μ₀]; rw [hsplit]; field_simp [hp0_pos.ne']
  have hμ1 : μ₁ = μ + 1 / 2 - c₁ / (2 * p₁) := by
    have hsplit : ∑ s : Fin (k + 2), (s.val : ℝ) * Complex.normSq (w1 s) =
        (μ + 1 / 2) * p₁ - c₁ / 2 := by
      have hneg : (μ + 1 / 2) * p₁ - c₁ / 2 = (μ + 1 / 2) * p₁ + -(c₁ / 2) := by ring
      rw [hneg, ← hw1_mass, ← hw1_m1, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    dsimp only [μ₁]; rw [hsplit]; field_simp [hp1_pos.ne']
  have hpV0 : p₀ * V₀ = (1 / 2 : ℝ) * (V + 1 / 4) + (1 / 2 : ℝ) * c₂ - c₁ ^ 2 / (4 * p₀) := by
    dsimp only [V₀]; rw [mul_div_cancel₀ _ hp0_pos.ne']
    have hshift : ∑ s : Fin (k + 2), ((s.val : ℝ) - μ₀) ^ 2 * Complex.normSq (w0 s) =
        (∑ s : Fin (k + 2), ((s.val : ℝ) - (μ + 1 / 2)) ^ 2 * Complex.normSq (w0 s)) -
        2 * (μ₀ - (μ + 1 / 2)) * (∑ s : Fin (k + 2), ((s.val : ℝ) - (μ + 1 / 2)) * Complex.normSq (w0 s)) +
        (μ₀ - (μ + 1 / 2)) ^ 2 * (∑ s : Fin (k + 2), Complex.normSq (w0 s)) := by
      have hrew : ∀ s : Fin (k + 2), ((s.val : ℝ) - μ₀) ^ 2 * Complex.normSq (w0 s) =
          ((s.val : ℝ) - (μ + 1 / 2)) ^ 2 * Complex.normSq (w0 s) -
          2 * (μ₀ - (μ + 1 / 2)) * (((s.val : ℝ) - (μ + 1 / 2)) * Complex.normSq (w0 s)) +
          (μ₀ - (μ + 1 / 2)) ^ 2 * Complex.normSq (w0 s) := fun _ => by ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hshift, hw0_m2, hw0_m1, hw0_mass, hμ0]
    field_simp [hp0_pos.ne']; ring
  have hpV1 : p₁ * V₁ = (1 / 2 : ℝ) * (V + 1 / 4) - (1 / 2 : ℝ) * c₂ - c₁ ^ 2 / (4 * p₁) := by
    dsimp only [V₁]; rw [mul_div_cancel₀ _ hp1_pos.ne']
    have hshift : ∑ s : Fin (k + 2), ((s.val : ℝ) - μ₁) ^ 2 * Complex.normSq (w1 s) =
        (∑ s : Fin (k + 2), ((s.val : ℝ) - (μ + 1 / 2)) ^ 2 * Complex.normSq (w1 s)) -
        2 * (μ₁ - (μ + 1 / 2)) * (∑ s : Fin (k + 2), ((s.val : ℝ) - (μ + 1 / 2)) * Complex.normSq (w1 s)) +
        (μ₁ - (μ + 1 / 2)) ^ 2 * (∑ s : Fin (k + 2), Complex.normSq (w1 s)) := by
      have hrew : ∀ s : Fin (k + 2), ((s.val : ℝ) - μ₁) ^ 2 * Complex.normSq (w1 s) =
          ((s.val : ℝ) - (μ + 1 / 2)) ^ 2 * Complex.normSq (w1 s) -
          2 * (μ₁ - (μ + 1 / 2)) * (((s.val : ℝ) - (μ + 1 / 2)) * Complex.normSq (w1 s)) +
          (μ₁ - (μ + 1 / 2)) ^ 2 * Complex.normSq (w1 s) := fun _ => by ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hshift, hw1_m2, hw1_m1, hw1_mass, hμ1]
    field_simp [hp1_pos.ne']; ring
  have hsum_unw : p₀ * V₀ + p₁ * V₁ = V + 1 / 4 - c₁ ^ 2 / (4 * p₀ * p₁) := by
    rw [hpV0, hpV1]
    have hp_sum : p₀ + p₁ = 1 := by dsimp [p₀, p₁]; ring
    field_simp [hp0_pos.ne', hp1_pos.ne']
    linear_combination -(c₁ ^ 2) * hp_sum
  have hsum_le : p₀ * V₀ + p₁ * V₁ ≤ V + 1 / 4 := by
    rw [hsum_unw]
    have hnn : 0 ≤ c₁ ^ 2 / (4 * p₀ * p₁) := div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have htilted : ∀ α : ℝ,
      p₀ ^ (1 + α) * V₀ + p₁ ^ (1 + α) * V₁ =
        (p₀ ^ (1 + α) + p₁ ^ (1 + α)) * (V + 1 / 4) +
        ((p₀ ^ α - p₁ ^ α) / 2) * (c₂ - r * (V + 1 / 4)) -
        (c₁ ^ 2 / 4) * (p₀ ^ (α - 1) + p₁ ^ (α - 1)) := by
    intro α
    have hp0_add : p₀ ^ (1 + α) = p₀ ^ α * p₀ := by
      rw [add_comm, Real.rpow_add hp0_pos, Real.rpow_one]
    have hp1_add : p₁ ^ (1 + α) = p₁ ^ α * p₁ := by
      rw [add_comm, Real.rpow_add hp1_pos, Real.rpow_one]
    have hp0_sub : p₀ ^ (α - 1) = p₀ ^ α / p₀ := by
      rw [Real.rpow_sub hp0_pos, Real.rpow_one]
    have hp1_sub : p₁ ^ (α - 1) = p₁ ^ α / p₁ := by
      rw [Real.rpow_sub hp1_pos, Real.rpow_one]
    rw [hp0_add, hp1_add, mul_assoc, hpV0, mul_assoc, hpV1, hp0_sub, hp1_sub]
    have h12 : (1 / 2 : ℝ) - p₀ = -(r / 2) ∧ (1 / 2 : ℝ) - p₁ = r / 2 := by
      dsimp [p₀, p₁]; constructor <;> ring
    field_simp [hp0_pos.ne', hp1_pos.ne']
    dsimp only [p₀, p₁]; ring
  exact ⟨hp0_pos, hp1_pos, hc2_le, hμ0, hμ1, hpV0, hpV1, hsum_unw, hsum_le, htilted⟩

/-! ### Part 3B: First Unconditional Super-Logarithmic `SOL` Entropy Deficit (Theorem 9) -/

private lemma solPhi_eq_log2_sub_binEntropy_w272 {r : ℝ} (hr1 : -1 ≤ r) (hr2 : r ≤ 1) :
    Real.log 2 - solPhi r = binEntropy ((1 - |r|) / 2) := by
  have heven : solPhi r = solPhi |r| := by
    unfold solPhi
    rcases le_or_gt 0 r with hnn | hlt
    · rw [abs_of_nonneg hnn]
    · rw [abs_of_neg hlt]; ring
  rw [heven]; unfold solPhi binEntropy
  set p := (1 - |r|) / 2
  have h1p : 1 - p = (1 + |r|) / 2 := by dsimp [p]; ring
  have h2p : 2 * p = 1 - |r| := by dsimp [p]; ring
  have h21p : 2 * (1 - p) = 1 + |r| := by rw [h1p]; ring
  have hp0 : 0 ≤ p := by dsimp [p]; linarith [abs_le.mpr ⟨hr1, hr2⟩]
  have h1p0 : 0 < 1 - p := by rw [h1p]; linarith [abs_nonneg r]
  have hlog1 : (1 + |r|) * Real.log (1 + |r|) = 2 * (1 - p) * Real.log 2 + 2 * (1 - p) * Real.log (1 - p) := by
    rw [← h21p, Real.log_mul (by norm_num) h1p0.ne']; ring
  have hlog2 : (1 - |r|) * Real.log (1 - |r|) = 2 * p * Real.log 2 + 2 * p * Real.log p := by
    by_cases hpz : p = 0
    · rw [← h2p, hpz]; simp
    · rw [← h2p, Real.log_mul (by norm_num) hpz]; ring
  rw [hlog1, hlog2]; ring

private lemma binEntropy_mono_on_half_w272 {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) :
    binEntropy p ≤ binEntropy q := by
  by_cases heq : p = q
  · rw [heq]
  · have hlt : p < q := lt_of_le_of_ne hpq heq
    have hderiv : ∀ x ∈ Set.Icc p q, HasDerivAt binEntropy (Real.log ((1 - x) / x)) x := by
      intro x ⟨hx1, hx2⟩
      have hx_pos : 0 < x := lt_of_lt_of_le hp0 hx1
      have h1mx_pos : 0 < 1 - x := by linarith
      have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
        have h := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx_pos.ne')
        convert h using 1; field_simp [hx_pos.ne']
      have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - x) + 1)) x := by
        have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
        have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
          simpa [Function.comp_def] using (Real.hasDerivAt_log h1mx_pos.ne').comp x hlin
        have h := hlin.fun_mul hlog
        convert h using 1; field_simp [h1mx_pos.ne']; ring
      have hd := hd1.fun_neg.fun_sub hd2
      have hfun : binEntropy = fun t => -(t * Real.log t) - (1 - t) * Real.log (1 - t) := rfl
      rw [hfun]
      convert hd using 1
      rw [Real.log_div h1mx_pos.ne' hx_pos.ne']; ring
    have hcont : ContinuousOn binEntropy (Set.Icc p q) := fun x hx =>
      (hderiv x hx).continuousAt.continuousWithinAt
    obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := exists_hasDerivAt_eq_slope binEntropy _ hlt hcont
      (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
    have hc_pos : 0 < c := lt_trans hp0 hc1
    have hratio : 1 ≤ (1 - c) / c := by rw [one_le_div hc_pos]; linarith
    have hslope_nn : 0 ≤ (binEntropy q - binEntropy p) / (q - p) :=
      hmv ▸ Real.log_nonneg hratio
    have hdiff_nn : 0 ≤ binEntropy q - binEntropy p :=
      (div_nonneg_iff.mp hslope_nn).elim (fun h => h.1) (fun h => by linarith)
    linarith

private lemma binEntropy_inv_tangent_w272 {y y₀ : ℝ} (hy : 4 ≤ y) (hy0 : 4 ≤ y₀) :
    binEntropy (1 / y) ≥ binEntropy (1 / y₀) + (-(Real.log (y₀ - 1) / y₀ ^ 2)) * (y - y₀) := by
  let f : ℝ → ℝ := fun t => binEntropy (1 / t)
  let f' : ℝ → ℝ := fun t => -(Real.log (t - 1) / t ^ 2)
  have hf_eq : ∀ t : ℝ, 4 ≤ t → f t = Real.log t - ((t - 1) / t) * Real.log (t - 1) := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have ht1_pos : 0 < t - 1 := by linarith
    dsimp only [f]; unfold binEntropy
    have h1m : 1 - 1 / t = (t - 1) / t := by field_simp [ht_pos.ne']
    rw [h1m, one_div, Real.log_inv, Real.log_div ht1_pos.ne' ht_pos.ne']
    field_simp [ht_pos.ne']; ring
  have hderiv1 : ∀ t : ℝ, 4 ≤ t → HasDerivAt f (f' t) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have ht1_pos : 0 < t - 1 := by linarith
    let g : ℝ → ℝ := fun x => Real.log x - ((x - 1) / x) * Real.log (x - 1)
    have hgf : f =ᶠ[nhds t] g := by
      have hopen : Set.Ioi (3 : ℝ) ∈ nhds t := Ioi_mem_nhds (by linarith)
      filter_upwards [hopen] with x hx
      have hx_pos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      have hx1_pos : 0 < x - 1 := by linarith [Set.mem_Ioi.mp hx]
      dsimp only [f, g]; unfold binEntropy
      have h1m : 1 - 1 / x = (x - 1) / x := by field_simp [hx_pos.ne']
      rw [h1m, one_div, Real.log_inv, Real.log_div hx1_pos.ne' hx_pos.ne']
      field_simp [hx_pos.ne']; ring
    have hd_log : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have hd_frac : HasDerivAt (fun x : ℝ => (x - 1) / x) (1 / t ^ 2) t := by
      have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
        simpa using (hasDerivAt_id' t).fun_sub (hasDerivAt_const t (1 : ℝ))
      have h := h1.fun_div (hasDerivAt_id' t) ht_pos.ne'
      convert h using 1; field_simp [ht_pos.ne']; ring
    have hd_log1 : HasDerivAt (fun x : ℝ => Real.log (x - 1)) (t - 1)⁻¹ t := by
      have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
        simpa using (hasDerivAt_id' t).fun_sub (hasDerivAt_const t (1 : ℝ))
      simpa [Function.comp_def] using (Real.hasDerivAt_log ht1_pos.ne').comp t h1
    have hdg : HasDerivAt g (f' t) t := by
      have h := hd_log.fun_sub (hd_frac.fun_mul hd_log1)
      convert h using 1
      dsimp only [f']; field_simp [ht_pos.ne', ht1_pos.ne']; ring
    exact hdg.congr_of_eventuallyEq hgf
  have hderiv2 : ∀ t : ℝ, 4 ≤ t →
      HasDerivAt f' ((2 * (t - 1) * Real.log (t - 1) - t) / (t ^ 3 * (t - 1))) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have ht1_pos : 0 < t - 1 := by linarith
    have hd_num : HasDerivAt (fun x : ℝ => Real.log (x - 1)) (t - 1)⁻¹ t := by
      have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
        simpa using (hasDerivAt_id' t).fun_sub (hasDerivAt_const t (1 : ℝ))
      simpa [Function.comp_def] using (Real.hasDerivAt_log ht1_pos.ne').comp t h1
    have hd_den : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have h := (hd_num.fun_div hd_den (by positivity)).fun_neg
    convert h using 1
    field_simp [ht_pos.ne', ht1_pos.ne']; ring
  have hf'_mono : MonotoneOn f' (Set.Ici 4) := by
    have hlog3_gt1 : 1 < Real.log 3 := by
      have h := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ))
      rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith [Real.log_two_gt_d9]
    refine monotoneOn_of_deriv_nonneg (convex_Ici 4)
      (fun t ht => (hderiv2 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv2 t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht4 : 4 ≤ t := interior_subset ht
    rw [(hderiv2 t ht4).deriv]
    have hlog_ge : 1 < Real.log (t - 1) :=
      lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (by linarith))
    refine div_nonneg ?_ (mul_nonneg (pow_nonneg (by linarith) 3) (by linarith))
    nlinarith
  -- Apply MVT on `[y₀, y]` or `[y, y₀]` using monotonicity of `f'`.
  change f y₀ + f' y₀ * (y - y₀) ≤ f y
  rcases lt_trichotomy y₀ y with hlt | heq | hgt
  · have hcont : ContinuousOn f (Set.Icc y₀ y) := fun t ht =>
      (hderiv1 t (le_trans hy0 ht.1)).continuousAt.continuousWithinAt
    obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
      (fun t ht => hderiv1 t (le_trans hy0 ht.1.le))
    have hmono : f' y₀ ≤ f' c := hf'_mono hy0 (le_trans hy0 hc1.le) hc1.le
    rw [hmv, le_div_iff₀ (by linarith)] at hmono
    linarith
  · subst heq; simp
  · have hcont : ContinuousOn f (Set.Icc y y₀) := fun t ht =>
      (hderiv1 t (le_trans hy ht.1)).continuousAt.continuousWithinAt
    obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont
      (fun t ht => hderiv1 t (le_trans hy ht.1.le))
    have hmono : f' c ≤ f' y₀ := hf'_mono (le_trans hy hc1.le) hy0 hc2.le
    rw [hmv, div_le_iff₀ (by linarith)] at hmono
    linarith

private lemma log_div_self_integral_step_w272 (k : ℕ) :
    (1 / 8 : ℝ) * ((Real.log (4 * ((k + 1 : ℕ) : ℝ) + 4)) ^ 2 - (Real.log (4 * (k : ℝ) + 4)) ^ 2) ≤
      Real.log (4 * (k : ℝ) + 4) / (4 * (k : ℝ) + 4) := by
  let g : ℝ → ℝ := fun x => (1 / 8 : ℝ) * (Real.log (4 * x + 4)) ^ 2
  let g' : ℝ → ℝ := fun x => Real.log (4 * x + 4) / (4 * x + 4)
  have hderiv : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt g (g' x) x := by
    intro x ⟨hx1, _⟩
    have hx_nn : 0 ≤ x := le_trans (Nat.cast_nonneg k) hx1
    have h4x_pos : 0 < 4 * x + 4 := by linarith
    have hlin : HasDerivAt (fun t : ℝ => 4 * t + 4) 4 x := by
      simpa using ((hasDerivAt_id' x).const_mul (4 : ℝ)).fun_add (hasDerivAt_const x (4 : ℝ))
    have hlog : HasDerivAt (fun t : ℝ => Real.log (4 * t + 4)) (4 / (4 * x + 4)) x := by
      have h := (Real.hasDerivAt_log h4x_pos.ne').comp x hlin
      simpa [Function.comp_def, div_eq_inv_mul] using h
    have hsq : HasDerivAt (fun t : ℝ => (Real.log (4 * t + 4)) ^ 2)
        (2 * Real.log (4 * x + 4) * (4 / (4 * x + 4))) x := by
      have h := (hasDerivAt_pow 2 (Real.log (4 * x + 4))).comp x hlog
      simpa [Function.comp_def] using h
    have h := hsq.const_mul (1 / 8 : ℝ)
    convert h using 1; dsimp only [g']; ring
  have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn g (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont
    (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
  have hsub1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  rw [hsub1, div_one] at hmv
  -- Show `g' c ≤ g' k` because `u ↦ log u / u` is decreasing on `[4, ∞)`.
  have hanti : AntitoneOn (fun u : ℝ => Real.log u / u) (Set.Ici 4) := by
    have hlog4_gt1 : 1 < Real.log 4 := by
      have h : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_gt_d9]
    have hd : ∀ u : ℝ, 4 ≤ u → HasDerivAt (fun t : ℝ => Real.log t / t) ((1 - Real.log u) / u ^ 2) u := by
      intro u hu
      have hu_pos : 0 < u := by linarith
      have h := (Real.hasDerivAt_log hu_pos.ne').fun_div (hasDerivAt_id' u) hu_pos.ne'
      convert h using 1; field_simp [hu_pos.ne']
    refine antitoneOn_of_deriv_nonpos (convex_Ici 4)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    have hu4 : 4 ≤ u := interior_subset hu
    rw [(hd u hu4).deriv]
    have hlog_ge : 1 < Real.log u := lt_of_lt_of_le hlog4_gt1 (Real.log_le_log (by norm_num) hu4)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg u)
  have hle_slope : g' c ≤ g' (k : ℝ) :=
    hanti (show (4 : ℝ) ≤ 4 * (k : ℝ) + 4 by linarith [Nat.cast_nonneg (α := ℝ) k])
      (show (4 : ℝ) ≤ 4 * c + 4 by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
  have heq : (1 / 8 : ℝ) * ((Real.log (4 * ((k + 1 : ℕ) : ℝ) + 4)) ^ 2 - (Real.log (4 * (k : ℝ) + 4)) ^ 2) =
      g ((k + 1 : ℕ) : ℝ) - g (k : ℝ) := by dsimp [g]; ring
  rw [heq, ← hmv]; exact hle_slope

private lemma sum_range_sub_w272 (F : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (F (k + 1) - F k) = F n - F 0 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Pillar 3, Theorem 9 (`theorem_sol_unconditional_superlog_entropy_deficit`).**
First Unconditional Super-Logarithmic `SOL` Entropy Deficit (Wave 271B Theorem 1(3)):
For EVERY `L ≥ 1` and EVERY dyadic resolution `N₀ ≥ L`,
`L * Real.log 2 - solEntropyGrid (N₀ + L) L ≥ (1 / 8) * ((Real.log (4 * L + 4))² - (Real.log 4)²) ≥ (1 / 8) * (Real.log L)²`!
(Unconditionally beating the trivial `L^∞` bound `(1/2) log(π L)` by a full `log L` factor!) -/
theorem theorem_sol_unconditional_superlog_entropy_deficit
    (L N₀ : ℕ) (hL : 1 ≤ L) (hN0 : L ≤ N₀) :
    (L : ℝ) * Real.log 2 - solEntropyGrid (N₀ + L) L ≥
      (1 / 8 : ℝ) * ((Real.log (4 * (L : ℝ) + 4)) ^ 2 - (Real.log 4) ^ 2) ∧
    (1 / 8 : ℝ) * ((Real.log (4 * (L : ℝ) + 4)) ^ 2 - (Real.log 4) ^ 2) ≥
      (1 / 8 : ℝ) * (Real.log (L : ℝ)) ^ 2 := by
  -- Step 1: Telescope `L * log 2 - solEntropyGrid (N₀ + L) L = ∑_{k < L} E_spine[H_bin((1 - |r_k|)/2)]`.
  have hE0 : solEntropyGrid N₀ 0 = 0 := by
    unfold solEntropyGrid solDensity solVec
    simp
  have hstep_ent : ∀ k : ℕ, k < L →
      Real.log 2 - (solEntropyGrid (N₀ + k + 1) (k + 1) - solEntropyGrid (N₀ + k) k) =
        solSpineExpect (N₀ + k) k (fun ψ => binEntropy ((1 - |solDriftR k ψ|) / 2)) := by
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
    rw [h1]; unfold solSpineExpect
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    set ψ := (j.val : ℝ) / (2 ^ (N₀ + k) : ℝ)
    obtain ⟨_, _, hr1, hr2, _⟩ := (theorem_sol_binary_martingale_and_fourier_proj k).1 ψ
    rw [← mul_sub, solPhi_eq_log2_sub_binEntropy_w272 hr1 hr2]
  have hstep_lb : ∀ k : ℕ, k < L →
      (1 / 8 : ℝ) * ((Real.log (4 * ((k + 1 : ℕ) : ℝ) + 4)) ^ 2 - (Real.log (4 * (k : ℝ) + 4)) ^ 2) ≤
        solSpineExpect (N₀ + k) k (fun ψ => binEntropy ((1 - |solDriftR k ψ|) / 2)) := by
    intro k hk
    have hparseval := theorem_sol_spine_parseval_variance_and_tail_bound.1 (N₀ + k) k (by omega)
    set y₀ : ℝ := 4 * (k : ℝ) + 4
    have hy0_ge4 : 4 ≤ y₀ := by dsimp [y₀]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpw : ∀ ψ : ℝ,
        binEntropy (1 / y₀) + (-(Real.log (y₀ - 1) / y₀ ^ 2)) * ((16 * solVar k ψ + 4) - y₀) ≤
          binEntropy ((1 - |solDriftR k ψ|) / 2) := by
      intro ψ
      have hheis : 1 / (8 * solVar k ψ + 2) ≤ 1 - |solDriftR k ψ| := by
        have h := theorem_sol_discrete_heisenberg_spine_lower_bound.1 k (ψ / 2)
        simpa [show 2 * (ψ / 2) = ψ by ring] using h
      have hV_nn : 0 ≤ solVar k ψ := by
        unfold solVar; split_ifs
        · exact le_rfl
        · exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
            (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      have hy_ge4 : 4 ≤ 16 * solVar k ψ + 4 := by linarith
      have hp_le_q : 1 / (16 * solVar k ψ + 4) ≤ (1 - |solDriftR k ψ|) / 2 := by
        have : 1 / (16 * solVar k ψ + 4) = (1 / (8 * solVar k ψ + 2)) / 2 := by
          field_simp [(by linarith : 8 * solVar k ψ + 2 ≠ 0)]; ring
        rw [this]; linarith
      have hq_le_half : (1 - |solDriftR k ψ|) / 2 ≤ 1 / 2 := by linarith [abs_nonneg (solDriftR k ψ)]
      have hmono := binEntropy_mono_on_half_w272 (by positivity : 0 < 1 / (16 * solVar k ψ + 4)) hp_le_q hq_le_half
      have htan := binEntropy_inv_tangent_w272 hy_ge4 hy0_ge4
      linarith
    have hexp_ge : binEntropy (1 / y₀) ≤
        solSpineExpect (N₀ + k) k (fun ψ => binEntropy ((1 - |solDriftR k ψ|) / 2)) := by
      have hlin : solSpineExpect (N₀ + k) k (fun ψ =>
            binEntropy (1 / y₀) + (-(Real.log (y₀ - 1) / y₀ ^ 2)) * ((16 * solVar k ψ + 4) - y₀)) =
          binEntropy (1 / y₀) + (-(Real.log (y₀ - 1) / y₀ ^ 2)) *
            (16 * solSpineExpect (N₀ + k) k (solVar k) + 4 - y₀) := by
        unfold solSpineExpect at hparseval ⊢
        have h1 : (1 / (2 ^ (N₀ + k) : ℝ)) * ∑ j : Fin (2 ^ (N₀ + k)),
            solDensity k ((j.val : ℝ) / (2 ^ (N₀ + k) : ℝ)) *
              (binEntropy (1 / y₀) + (-(Real.log (y₀ - 1) / y₀ ^ 2)) *
                ((16 * solVar k ((j.val : ℝ) / (2 ^ (N₀ + k) : ℝ)) + 4) - y₀)) =
            (binEntropy (1 / y₀) + (-(Real.log (y₀ - 1) / y₀ ^ 2)) * (4 - y₀)) *
              ((1 / (2 ^ (N₀ + k) : ℝ)) * ∑ j : Fin (2 ^ (N₀ + k)),
                solDensity k ((j.val : ℝ) / (2 ^ (N₀ + k) : ℝ)) * 1) +
            (-(Real.log (y₀ - 1) / y₀ ^ 2)) * 16 *
              ((1 / (2 ^ (N₀ + k) : ℝ)) * ∑ j : Fin (2 ^ (N₀ + k)),
                solDensity k ((j.val : ℝ) / (2 ^ (N₀ + k) : ℝ)) *
                  solVar k ((j.val : ℝ) / (2 ^ (N₀ + k) : ℝ))) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, hparseval.1, mul_one]; ring
      have hslope_neg : -(Real.log (y₀ - 1) / y₀ ^ 2) ≤ 0 := by
        have hlog_nn : 0 ≤ Real.log (y₀ - 1) := Real.log_nonneg (by linarith)
        have : 0 ≤ Real.log (y₀ - 1) / y₀ ^ 2 := div_nonneg hlog_nn (sq_nonneg _)
        linarith
      have hvar_diff : 16 * solSpineExpect (N₀ + k) k (solVar k) + 4 - y₀ ≤ 0 := by
        dsimp only [y₀]; linarith [hparseval.2]
      have hprod_nn : 0 ≤ (-(Real.log (y₀ - 1) / y₀ ^ 2)) * (16 * solSpineExpect (N₀ + k) k (solVar k) + 4 - y₀) :=
        mul_nonneg_of_nonpos_of_nonpos hslope_neg hvar_diff
      have hmono_exp : solSpineExpect (N₀ + k) k (fun ψ =>
            binEntropy (1 / y₀) + (-(Real.log (y₀ - 1) / y₀ ^ 2)) * ((16 * solVar k ψ + 4) - y₀)) ≤
          solSpineExpect (N₀ + k) k (fun ψ => binEntropy ((1 - |solDriftR k ψ|) / 2)) := by
        unfold solSpineExpect
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hpw _) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)) (by positivity)
      linarith
    have hH_ge_log : Real.log y₀ / y₀ ≤ binEntropy (1 / y₀) := by
      unfold binEntropy
      have hy0_pos : 0 < y₀ := by linarith
      have h1m : 1 - 1 / y₀ = (y₀ - 1) / y₀ := by field_simp [hy0_pos.ne']
      rw [h1m, one_div, Real.log_inv]
      have hneg_log : Real.log ((y₀ - 1) / y₀) ≤ 0 :=
        Real.log_nonpos (div_nonneg (by linarith) hy0_pos.le) (by rw [div_le_one hy0_pos]; linarith)
      have hcoef : 0 ≤ (y₀ - 1) / y₀ := div_nonneg (by linarith) hy0_pos.le
      have hterm : 0 ≤ -(((y₀ - 1) / y₀) * Real.log ((y₀ - 1) / y₀)) := by
        nlinarith
      have hrew : -((y₀⁻¹) * (-Real.log y₀)) = Real.log y₀ / y₀ := by ring
      linarith
    exact le_trans (log_div_self_integral_step_w272 k) (le_trans hH_ge_log hexp_ge)
  -- Telescope over `k = 0, ..., L - 1`.
  have htel_lhs : (L : ℝ) * Real.log 2 - solEntropyGrid (N₀ + L) L =
      ∑ k ∈ Finset.range L, (Real.log 2 - (solEntropyGrid (N₀ + k + 1) (k + 1) - solEntropyGrid (N₀ + k) k)) := by
    have hsum_diff : ∑ k ∈ Finset.range L, (solEntropyGrid (N₀ + k + 1) (k + 1) - solEntropyGrid (N₀ + k) k) =
        solEntropyGrid (N₀ + L) L - solEntropyGrid N₀ 0 := by
      simpa [Nat.add_assoc] using sum_range_sub_w272 (fun k => solEntropyGrid (N₀ + k) k) L
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_diff, hE0, sub_zero]
  have htel_rhs : ∑ k ∈ Finset.range L,
      (1 / 8 : ℝ) * ((Real.log (4 * ((k + 1 : ℕ) : ℝ) + 4)) ^ 2 - (Real.log (4 * (k : ℝ) + 4)) ^ 2) =
      (1 / 8 : ℝ) * ((Real.log (4 * (L : ℝ) + 4)) ^ 2 - (Real.log 4) ^ 2) := by
    rw [← Finset.mul_sum]
    congr 1
    have h := sum_range_sub_w272 (fun k => (Real.log (4 * (k : ℝ) + 4)) ^ 2) L
    simpa using h
  have hmain : (1 / 8 : ℝ) * ((Real.log (4 * (L : ℝ) + 4)) ^ 2 - (Real.log 4) ^ 2) ≤
      (L : ℝ) * Real.log 2 - solEntropyGrid (N₀ + L) L := by
    rw [htel_lhs, ← htel_rhs]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [hstep_ent k (Finset.mem_range.mp hk)]
    exact hstep_lb k (Finset.mem_range.mp hk)
  refine ⟨hmain, ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog_ge : Real.log 4 + Real.log (L : ℝ) ≤ Real.log (4 * (L : ℝ) + 4) := by
    rw [← Real.log_mul (by norm_num) hL_pos.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hsq_ge : (Real.log 4 + Real.log (L : ℝ)) ^ 2 ≤ (Real.log (4 * (L : ℝ) + 4)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hlog_ge 2
  nlinarith

/-! ### Part 3C: Log-`k`-Free Binomial Square Bound, Exact 2-Step `Q_k`, & Fair-Coin Martingale (Theorem 10) -/

private lemma exp_neg_ge_taylor3_w272 {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ≤ Real.exp (-t) := fun t _ => by
    linarith [Real.add_one_le_exp (-t)]
  have h2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    intro t ht
    let g : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
    have hd : ∀ x : ℝ, HasDerivAt g (Real.exp (-x) - (1 - x)) x := by
      intro x
      have hlin : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) x x := by
        have h := (hasDerivAt_pow 2 x).div_const 2
        convert h using 1; ring
      have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-x)) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).fun_neg
      have h := (hlin.fun_add hsq).fun_sub hexp
      convert h using 1; ring
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hd x).deriv]; linarith [h1 x (interior_subset hx)])
    have hg0 : g 0 = 0 := by dsimp [g]; simp
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [g] at this hg0; linarith
  let h : ℝ → ℝ := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
  have hdh : ∀ x : ℝ, HasDerivAt h (1 - x + x ^ 2 / 2 - Real.exp (-x)) x := by
    intro x
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-x)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).fun_neg
    have hpoly : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2 - u ^ 3 / 6) (-1 + x - x ^ 2 / 2) x := by
      have h1' : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      have h2' : HasDerivAt (fun u : ℝ => u ^ 2 / 2) x x := by
        have h := (hasDerivAt_pow 2 x).div_const 2; convert h using 1; ring
      have h3' : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (x ^ 2 / 2) x := by
        have h := (hasDerivAt_pow 3 x).div_const 6; convert h using 1; ring
      have h := (h1'.fun_add h2').fun_sub h3'
      convert h using 1
    have h' := hexp.fun_sub hpoly
    convert h' using 1; ring
  have hmono : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hdh x).continuousAt.continuousWithinAt)
      (fun x _ => (hdh x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hdh x).deriv]; linarith [h2 x (interior_subset hx)])
  have hh0 : h 0 = 0 := by dsimp [h]; simp
  have := hmono (Set.mem_Ici.mpr le_rfl) hy hy
  dsimp [h] at this hh0; linarith

private lemma mul_choose_succ_w272 (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ (n + 1) (k + 1), mul_add, ih (k + 1)]
      have h2 := ih k
      have hstep : (k + 2) * Nat.choose (n + 1) (k + 1) =
          (k + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) := by ring
      rw [hstep, h2, Nat.choose_succ_succ n k]; ring

private lemma central_binom_sq_le_w272 (m : ℕ) :
    ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 ≤ 1 / (3 * (m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hrec_nat : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
      have h1 := mul_choose_succ_w272 (2 * m + 1) m
      have h2 := mul_choose_succ_w272 (2 * m) m
      have h3 : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        have hs := Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)
        have hsub : 2 * m + 1 - (m + 1) = m := by omega
        rw [hsub] at hs; exact hs.symm
      rw [← h3] at h1
      have h6 : (m + 1) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) =
          (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by
        calc (m + 1) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1))
            = (2 * m + 2) * ((m + 1) * Nat.choose (2 * m + 1) (m + 1)) := by rw [h1]; ring
          _ = (2 * m + 2) * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [h2]
          _ = (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by ring
      simpa [mul_add] using Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h6
    have hrec : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) := by
      have hR : ((m : ℝ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast hrec_nat
      rw [pow_succ]
      have hne1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hne2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      have hne4 : (4 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hne2, hne4]
      linear_combination 2 * hR
    rw [hrec, mul_pow]
    have hstep : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (1 / (3 * (m : ℝ) + 1)) ≤
        1 / (3 * ((m + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact le_trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) hstep

private lemma log_one_sub_div_one_add_le_w272 {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    Real.log ((1 - w) / (1 + w)) ≤ -2 * w - (2 / 3 : ℝ) * w ^ 3 := by
  let g : ℝ → ℝ := fun x => -2 * x - (2 / 3 : ℝ) * x ^ 3 - Real.log ((1 - x) / (1 + x))
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) w, HasDerivAt g (2 * x ^ 4 / (1 - x ^ 2)) x := by
    intro x ⟨hx0, hxw⟩
    have h1mx : 0 < 1 - x := by linarith
    have h1px : 0 < 1 + x := by linarith
    have hd1 : HasDerivAt (fun u : ℝ => -2 * u - (2 / 3 : ℝ) * u ^ 3) (-2 - 2 * x ^ 2) x := by
      have ha : HasDerivAt (fun u : ℝ => -2 * u) (-2) x := by
        simpa using (hasDerivAt_id' x).const_mul (-2 : ℝ)
      have hb : HasDerivAt (fun u : ℝ => (2 / 3 : ℝ) * u ^ 3) (2 * x ^ 2) x := by
        have h := (hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ)
        convert h using 1; ring
      exact ha.fun_sub hb
    have hd2 : HasDerivAt (fun u : ℝ => Real.log ((1 - u) / (1 + u))) (-(2 / (1 - x ^ 2))) x := by
      have hnum : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      have hden : HasDerivAt (fun u : ℝ => 1 + u) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
      have hquot : HasDerivAt (fun u : ℝ => (1 - u) / (1 + u)) (-2 / (1 + x) ^ 2) x := by
        have h := hnum.fun_div hden h1px.ne'
        convert h using 1; field_simp [h1px.ne']; ring
      have h := (Real.hasDerivAt_log (div_pos h1mx h1px).ne').comp x hquot
      have hval : ((1 - x) / (1 + x))⁻¹ * (-2 / (1 + x) ^ 2) = -(2 / (1 - x ^ 2)) := by
        have hne : 1 - x ^ 2 ≠ 0 := by nlinarith
        field_simp [h1mx.ne', h1px.ne', hne]; ring
      have hcomp : (fun u : ℝ => Real.log ((1 - u) / (1 + u))) = Real.log ∘ fun u => (1 - u) / (1 + u) := rfl
      rw [hcomp, ← hval]; exact h
    have h := hd1.fun_sub hd2
    convert h using 1
    have hne : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp [hne]; ring
  by_cases hwz : w = 0
  · subst hwz; simp
  · have hw_pos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hwz)
    have hcont : ContinuousOn g (Set.Icc 0 w) := fun x hx =>
      (hd x hx).continuousAt.continuousWithinAt
    obtain ⟨c, ⟨hc1, hc2⟩, hmv⟩ := exists_hasDerivAt_eq_slope g _ hw_pos hcont
      (fun x hx => hd x (Set.Ioo_subset_Icc_self hx))
    have hg0 : g 0 = 0 := by dsimp [g]; simp
    have hslope_nn : 0 ≤ (g w - g 0) / (w - 0) :=
      hmv ▸ div_nonneg (by positivity) (by nlinarith)
    have hgw_nn : 0 ≤ g w := by
      rw [hg0, sub_zero, sub_zero] at hslope_nn
      exact (div_nonneg_iff.mp hslope_nn).elim (fun h => h.1) (fun h => by linarith)
    dsimp [g] at hgw_nn; linarith

private lemma binom_sq_gaussian_small_k_w272 (k s : ℕ) (hk1 : 1 ≤ k) (hk15 : k ≤ 15) (hs : s ≤ k) :
    ((2 : ℝ) ^ (-(k : ℤ)) * (Nat.choose k s : ℝ)) ^ 2 ≤
      (1 / (k : ℝ)) * Real.exp (-4 * ((s : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ)) := by
  -- Fast quarter-integer certificate using `exp (1 / 4) ≤ 9 / 7` (from 4-term Taylor at `1/4`).
  have hexp_qtr : Real.exp (1 / 4 : ℝ) ≤ 9 / 7 := by
    have hinv := exp_neg_ge_taylor3_w272 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.exp_neg] at hinv
    rw [← inv_inv (Real.exp (1 / 4 : ℝ))]
    calc (Real.exp (1 / 4 : ℝ))⁻¹⁻¹ ≤ (7 / 9 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 9 / 7 := by norm_num
  -- Symmetry reduces to `2 * s ≤ k`; check all 68 pairs via fast 1-digit base `decide`!
  have hcert : (List.range 16).all (fun k =>
      if k = 0 then true
      else (List.range (k / 2 + 1)).all (fun s =>
        let d := k - 2 * s
        let m := (4 * d * d + k - 1) / k
        decide (k * (Nat.choose k s) ^ 2 * 9 ^ m ≤ 4 ^ k * 7 ^ m))) = true := by
    decide
  have hsym : ∃ t : ℕ, 2 * t ≤ k ∧ Nat.choose k s = Nat.choose k t ∧
      ((s : ℝ) - (k : ℝ) / 2) ^ 2 = ((t : ℝ) - (k : ℝ) / 2) ^ 2 := by
    by_cases hle : 2 * s ≤ k
    · exact ⟨s, hle, rfl, rfl⟩
    · refine ⟨k - s, by omega, (Nat.choose_symm hs).symm, ?_⟩
      rw [Nat.cast_sub hs]; ring
  obtain ⟨t, ht_le, hch_eq, hsq_eq⟩ := hsym
  have hk_mem : k ∈ List.range 16 := List.mem_range.mpr (by omega)
  have ht_mem : t ∈ List.range (k / 2 + 1) := List.mem_range.mpr (by omega)
  have hstep1 := List.all_eq_true.mp hcert k hk_mem
  have hk_ne0 : k ≠ 0 := by omega
  rw [ite_eq_right hk_ne0] at hstep1
  have hstep2 := List.all_eq_true.mp hstep1 t ht_mem
  set d := k - 2 * t
  set m := (4 * d * d + k - 1) / k
  have hnat : k * (Nat.choose k t) ^ 2 * 9 ^ m ≤ 4 ^ k * 7 ^ m := of_decide_eq_true hstep2
  have hm_ge : 4 * ((t : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ) ≤ (m : ℝ) / 4 := by
    have hmul : 4 * d * d ≤ m * k := by
      dsimp only [m]
      have hdiv := Nat.div_add_mod (4 * d * d + k - 1) k
      have hmod := Nat.mod_lt (4 * d * d + k - 1) (by omega : 0 < k)
      have hsub_add : 4 * d * d + k - 1 + 1 = 4 * d * d + k := by omega
      nlinarith
    have hR : 4 * (d : ℝ) ^ 2 ≤ (m : ℝ) * (k : ℝ) := by
      have : (4 * d * d : ℝ) ≤ (m : ℝ) * (k : ℝ) := by exact_mod_cast hmul
      linarith
    have hd_eq : (d : ℝ) = (k : ℝ) - 2 * (t : ℝ) := by
      dsimp only [d]; rw [Nat.cast_sub ht_le]; push_cast; ring
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    rw [div_le_div_iff₀ hk_pos (by norm_num)]
    have hsq_d : 4 * ((t : ℝ) - (k : ℝ) / 2) ^ 2 = (d : ℝ) ^ 2 := by rw [hd_eq]; ring
    rw [hsq_d]; linarith
  have hexp_ub : Real.exp (4 * ((t : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ)) ≤ (9 / 7 : ℝ) ^ m := by
    calc Real.exp (4 * ((t : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ))
        ≤ Real.exp ((m : ℝ) * (1 / 4 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (1 / 4 : ℝ)) ^ m := Real.exp_nat_mul _ m
      _ ≤ (9 / 7 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hexp_qtr m
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hlhs_eq : ((2 : ℝ) ^ (-(k : ℤ)) * (Nat.choose k s : ℝ)) ^ 2 =
      (Nat.choose k t : ℝ) ^ 2 / (4 : ℝ) ^ k := by
    rw [hch_eq, mul_pow, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num; ring
  have hrat : (k : ℝ) * ((Nat.choose k t : ℝ) ^ 2 / (4 : ℝ) ^ k) * (9 / 7 : ℝ) ^ m ≤ 1 := by
    have hrew : (k : ℝ) * ((Nat.choose k t : ℝ) ^ 2 / (4 : ℝ) ^ k) * (9 / 7 : ℝ) ^ m =
        ((k : ℝ) * (Nat.choose k t : ℝ) ^ 2 * (9 : ℝ) ^ m) / ((4 : ℝ) ^ k * (7 : ℝ) ^ m) := by
      rw [div_pow]; ring
    rw [hrew, div_le_one (by positivity)]
    have hR : (k : ℝ) * (Nat.choose k t : ℝ) ^ 2 * (9 : ℝ) ^ m ≤ (4 : ℝ) ^ k * (7 : ℝ) ^ m := by
      exact_mod_cast hnat
    linarith
  have hprod_le1 : (k : ℝ) * ((Nat.choose k t : ℝ) ^ 2 / (4 : ℝ) ^ k) *
      Real.exp (4 * ((t : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hexp_ub (by positivity)) hrat
  rw [hlhs_eq, hsq_eq, one_div_mul_eq_div, le_div_iff₀ hk_pos]
  have hexp_neg : -4 * ((t : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ) =
      -(4 * ((t : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ)) := by ring
  rw [hexp_neg, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  linarith

private lemma binom_sq_gaussian_all_w272 (k s : ℕ) (hk1 : 1 ≤ k) (hs : s ≤ k) :
    ((2 : ℝ) ^ (-(k : ℤ)) * (Nat.choose k s : ℝ)) ^ 2 ≤
      (1 / (k : ℝ)) * Real.exp (-4 * ((s : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ)) := by
  by_cases hk15 : k ≤ 15
  · exact binom_sq_gaussian_small_k_w272 k s hk1 hk15 hs
  · have hk16 : 16 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    -- By symmetry `s ↔ k - s`, reduce to `k / 2 ≤ s`.
    suffices hright : ∀ t : ℕ, k / 2 ≤ t → t ≤ k →
        (k : ℝ) * ((Nat.choose k t : ℝ) / (2 : ℝ) ^ k) ^ 2 *
          Real.exp (4 * ((t : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ)) ≤ 1 by
      have hsym : ∃ t : ℕ, k / 2 ≤ t ∧ t ≤ k ∧ Nat.choose k s = Nat.choose k t ∧
          ((s : ℝ) - (k : ℝ) / 2) ^ 2 = ((t : ℝ) - (k : ℝ) / 2) ^ 2 := by
        by_cases hge : k / 2 ≤ s
        · exact ⟨s, hge, hs, rfl, rfl⟩
        · refine ⟨k - s, by omega, by omega, (Nat.choose_symm hs).symm, ?_⟩
          rw [Nat.cast_sub hs]; ring
      obtain ⟨t, ht1, ht2, hch, hsq⟩ := hsym
      have hmain := hright t ht1 ht2
      have hlhs_eq : ((2 : ℝ) ^ (-(k : ℤ)) * (Nat.choose k s : ℝ)) ^ 2 =
          ((Nat.choose k t : ℝ) / (2 : ℝ) ^ k) ^ 2 := by
        rw [hch, zpow_neg, zpow_natCast, inv_mul_eq_div]
      rw [hlhs_eq, hsq, one_div_mul_eq_div, le_div_iff₀ hk_pos]
      have hexp_eq : -4 * ((t : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ) =
          -(4 * ((t : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ)) := by ring
      rw [hexp_eq, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
      linarith
    -- Define `F t = k * (C(k, t) / 2^k)^2 * exp(4 * (t - k/2)^2 / k)` for `k/2 ≤ t ≤ k`.
    let F : ℕ → ℝ := fun t =>
      (k : ℝ) * ((Nat.choose k t : ℝ) / (2 : ℝ) ^ k) ^ 2 *
        Real.exp (4 * ((t : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ))
    set s₀ := k / 2
    -- Step 1: Center bound `F s₀ ≤ (2 / 3) * exp (1 / k)`.
    have hF_center : F s₀ ≤ (2 / 3 : ℝ) * Real.exp (1 / (k : ℝ)) := by
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hs0 : s₀ = m := by dsimp [s₀]; omega
        have hm1 : 1 ≤ m := by omega
        dsimp only [F]; rw [hs0]
        have hzero : 4 * ((m : ℝ) - ((2 * m : ℕ) : ℝ) / 2) ^ 2 / ((2 * m : ℕ) : ℝ) = 0 := by
          push_cast; ring
        rw [hzero, Real.exp_zero, mul_one]
        have hpow : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
          rw [pow_mul]; norm_num
        rw [hpow]
        have hc := central_binom_sq_le_w272 m
        have h1 : ((2 * m : ℕ) : ℝ) * (1 / (3 * (m : ℝ) + 1)) ≤ 2 / 3 := by
          push_cast; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hexp_ge1 : (1 : ℝ) ≤ Real.exp (1 / ((2 * m : ℕ) : ℝ)) :=
          Real.one_le_exp (by positivity)
        calc ((2 * m : ℕ) : ℝ) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2
            ≤ ((2 * m : ℕ) : ℝ) * (1 / (3 * (m : ℝ) + 1)) := mul_le_mul_of_nonneg_left hc (by positivity)
          _ ≤ 2 / 3 := h1
          _ ≤ (2 / 3 : ℝ) * Real.exp (1 / ((2 * m : ℕ) : ℝ)) := by nlinarith
      · have hs0 : s₀ = m := by dsimp [s₀]; omega
        dsimp only [F]; rw [hs0]
        have hch_eq : 2 * Nat.choose (2 * m + 1) m = Nat.choose (2 * (m + 1)) (m + 1) := by
          have h1 := Nat.choose_succ_succ (2 * m + 1) m
          have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
            have hs' := Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)
            have hsub : 2 * m + 1 - (m + 1) = m := by omega
            rw [hsub] at hs'; exact hs'.symm
          rw [hsym, ← two_mul] at h1
          simpa [mul_add] using h1.symm
        have hprob_eq : (Nat.choose (2 * m + 1) m : ℝ) / (2 : ℝ) ^ (2 * m + 1) =
            (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) := by
          have hR : 2 * (Nat.choose (2 * m + 1) m : ℝ) = (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) := by
            exact_mod_cast hch_eq
          have hpow : (4 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ (2 * m + 1) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← pow_succ']
            ring
          rw [hpow, ← hR]; field_simp [(by positivity : (2 : ℝ) ^ (2 * m + 1) ≠ 0)]
        rw [hprob_eq]
        have hc := central_binom_sq_le_w272 (m + 1)
        have harg : 4 * ((m : ℝ) - ((2 * m + 1 : ℕ) : ℝ) / 2) ^ 2 / ((2 * m + 1 : ℕ) : ℝ) =
            1 / ((2 * m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [harg]
        have h1 : ((2 * m + 1 : ℕ) : ℝ) * (1 / (3 * ((m + 1 : ℕ) : ℝ) + 1)) ≤ 2 / 3 := by
          push_cast; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        calc ((2 * m + 1 : ℕ) : ℝ) * ((Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) ^ 2 *
              Real.exp (1 / ((2 * m + 1 : ℕ) : ℝ))
            ≤ ((2 * m + 1 : ℕ) : ℝ) * (1 / (3 * ((m + 1 : ℕ) : ℝ) + 1)) *
              Real.exp (1 / ((2 * m + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (Real.exp_pos _).le
          _ ≤ (2 / 3 : ℝ) * Real.exp (1 / ((2 * m + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    -- Step 2: Step-ratio identity `F(j+1) ≤ F(j) * exp(4 * w_j / k - (4/3) * w_j^3)` for `s₀ ≤ j < k`.
    have hstep_ratio : ∀ j : ℕ, s₀ ≤ j → j < k →
        let w : ℝ := (2 * (j : ℝ) + 1 - (k : ℝ)) / ((k : ℝ) + 1)
        F (j + 1) ≤ F j * Real.exp (4 * w / (k : ℝ) - (4 / 3 : ℝ) * w ^ 3) := by
      intro j hj1 hj2 w
      have hkj_pos : (0 : ℝ) < (k : ℝ) - (j : ℝ) := by
        have : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hj2; linarith
      have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hw0 : 0 ≤ w := by
        dsimp only [w]; refine div_nonneg ?_ (by positivity)
        have : k ≤ 2 * j + 1 := by dsimp [s₀] at hj1; omega
        have : (k : ℝ) ≤ 2 * (j : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hw1 : w < 1 := by
        dsimp only [w]; rw [div_lt_one (by positivity)]
        have : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hj2; linarith
      have hratio_ch : (Nat.choose k (j + 1) : ℝ) = ((k : ℝ) - (j : ℝ)) / ((j : ℝ) + 1) * (Nat.choose k j : ℝ) := by
        have hnat : (j + 1) * Nat.choose k (j + 1) = (k - j) * Nat.choose k j := by
          have h := Nat.choose_succ_right_eq k j
          linarith
        have hR : ((j : ℝ) + 1) * (Nat.choose k (j + 1) : ℝ) = ((k : ℝ) - (j : ℝ)) * (Nat.choose k j : ℝ) := by
          have : ((j + 1 : ℕ) : ℝ) * (Nat.choose k (j + 1) : ℝ) = ((k - j : ℕ) : ℝ) * (Nat.choose k j : ℝ) := by
            exact_mod_cast hnat
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (le_of_lt hj2)] at this; exact this
        rw [div_mul_eq_mul_div, eq_div_iff hj1_pos.ne']; linarith
      have hfrac_w : ((k : ℝ) - (j : ℝ)) / ((j : ℝ) + 1) = (1 - w) / (1 + w) := by
        dsimp only [w]
        have hne1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hne2 : 1 + (2 * (j : ℝ) + 1 - (k : ℝ)) / ((k : ℝ) + 1) ≠ 0 := by
          rw [show 1 + (2 * (j : ℝ) + 1 - (k : ℝ)) / ((k : ℝ) + 1) = (2 * ((j : ℝ) + 1)) / ((k : ℝ) + 1) by
            field_simp [hne1]; ring]
          positivity
        rw [div_eq_div_iff hj1_pos.ne' hne2]
        field_simp [hne1]; ring
      have hlog_bound := log_one_sub_div_one_add_le_w272 hw0 hw1
      have hsq_exp : ((1 - w) / (1 + w)) ^ 2 ≤ Real.exp (-4 * w - (4 / 3 : ℝ) * w ^ 3) := by
        have hpos : 0 < (1 - w) / (1 + w) := div_pos (by linarith) (by linarith)
        rw [← Real.exp_log hpos, ← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by push_cast; linarith)
      have hF_rew : F (j + 1) = F j * (((1 - w) / (1 + w)) ^ 2 *
          Real.exp (4 * (2 * (j : ℝ) + 1 - (k : ℝ)) / (k : ℝ))) := by
        dsimp only [F]; rw [hratio_ch, hfrac_w]
        have hexp_diff : 4 * (((j + 1 : ℕ) : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ) =
            4 * ((j : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ) + 4 * (2 * (j : ℝ) + 1 - (k : ℝ)) / (k : ℝ) := by
          push_cast; field_simp [hk_pos.ne']; ring
        rw [hexp_diff, Real.exp_add]; ring
      have hF_nn : 0 ≤ F j := by dsimp [F]; positivity
      rw [hF_rew]
      refine mul_le_mul_of_nonneg_left ?_ hF_nn
      calc ((1 - w) / (1 + w)) ^ 2 * Real.exp (4 * (2 * (j : ℝ) + 1 - (k : ℝ)) / (k : ℝ))
          ≤ Real.exp (-4 * w - (4 / 3 : ℝ) * w ^ 3) *
              Real.exp (4 * (2 * (j : ℝ) + 1 - (k : ℝ)) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hsq_exp (Real.exp_pos _).le
        _ = Real.exp (4 * w / (k : ℝ) - (4 / 3 : ℝ) * w ^ 3) := by
            rw [← Real.exp_add]; congr 1
            dsimp only [w]; field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring
    -- Step 3: Telescope the coarse bound `F t ≤ F s₀ * exp(4 * (t - k/2)^2 / (k * (k + 1)))`
    -- for all `t` in the inner region `w(t - 1)^2 < 3 / k`, and show `F` decreases for `w^2 ≥ 3 / k`!
    have hF_coarse : ∀ t : ℕ, s₀ ≤ t → t ≤ k →
        F t ≤ F s₀ * Real.exp (4 * ((t : ℝ) - (k : ℝ) / 2) ^ 2 / ((k : ℝ) * ((k : ℝ) + 1))) := by
      intro t ht1 ht2
      induction t with
      | zero => omega
      | succ j ih =>
        by_cases hj : s₀ ≤ j
        · have hih := ih hj (by omega)
          have hst := hstep_ratio j hj (by omega)
          set w := (2 * (j : ℝ) + 1 - (k : ℝ)) / ((k : ℝ) + 1)
          have hw_nn : 0 ≤ w := by
            dsimp only [w]; refine div_nonneg ?_ (by positivity)
            have : k ≤ 2 * j + 1 := by dsimp [s₀] at hj; omega
            have : (k : ℝ) ≤ 2 * (j : ℝ) + 1 := by exact_mod_cast this
            linarith
          have hst' : F (j + 1) ≤ F j * Real.exp (4 * w / (k : ℝ)) := by
            have hex : Real.exp (4 * w / (k : ℝ) - (4 / 3 : ℝ) * w ^ 3) ≤ Real.exp (4 * w / (k : ℝ)) :=
              Real.exp_le_exp.mpr (by nlinarith [pow_nonneg hw_nn 3])
            exact le_trans hst (mul_le_mul_of_nonneg_left hex (by dsimp [F]; positivity))
          have hadd_exp : 4 * ((j : ℝ) - (k : ℝ) / 2) ^ 2 / ((k : ℝ) * ((k : ℝ) + 1)) + 4 * w / (k : ℝ) =
              4 * (((j + 1 : ℕ) : ℝ) - (k : ℝ) / 2) ^ 2 / ((k : ℝ) * ((k : ℝ) + 1)) := by
            dsimp only [w]; push_cast; field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring
          calc F (j + 1) ≤ F j * Real.exp (4 * w / (k : ℝ)) := hst'
            _ ≤ (F s₀ * Real.exp (4 * ((j : ℝ) - (k : ℝ) / 2) ^ 2 / ((k : ℝ) * ((k : ℝ) + 1)))) *
                Real.exp (4 * w / (k : ℝ)) := mul_le_mul_of_nonneg_right hih (Real.exp_pos _).le
            _ = F s₀ * Real.exp (4 * (((j + 1 : ℕ) : ℝ) - (k : ℝ) / 2) ^ 2 / ((k : ℝ) * ((k : ℝ) + 1))) := by
                rw [mul_assoc, ← Real.exp_add, hadd_exp]
        · have heq : j + 1 = s₀ := by omega
          rw [heq]
          exact le_mul_of_one_le_right (by dsimp [F]; positivity) (Real.one_le_exp (by positivity))
    -- Step 4: Inductively prove `F t ≤ 1` for all `s₀ ≤ t ≤ k`!
    intro t ht1 ht2
    induction t with
    | zero => omega
    | succ j ih =>
      by_cases hjs0 : j < s₀
      · have heq : j + 1 = s₀ := by omega
        rw [heq]
        have hle : 1 / (k : ℝ) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith [show (16 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk16]
        have hinv := exp_neg_ge_taylor3_w272 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [Real.exp_neg] at hinv
        have h32 : Real.exp (1 / 3) ≤ 3 / 2 := by
          rw [← inv_inv (Real.exp (1 / 3))]
          calc (Real.exp (1 / 3))⁻¹⁻¹ ≤ (2 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
            _ = 3 / 2 := by norm_num
        have h1 := hF_center
        have h2 := le_trans (Real.exp_le_exp.mpr hle) h32
        nlinarith
      · have hj_ge : s₀ ≤ j := by omega
        set w := (2 * (j : ℝ) + 1 - (k : ℝ)) / ((k : ℝ) + 1)
        by_cases houter : 3 / (k : ℝ) ≤ w ^ 2
        · -- Outer region `w^2 ≥ 3 / k`: `F (j + 1) ≤ F j ≤ 1`!
          have hst := hstep_ratio j hj_ge (by omega)
          have hw_nn : 0 ≤ w := by
            dsimp only [w]; refine div_nonneg ?_ (by positivity)
            have : k ≤ 2 * j + 1 := by dsimp [s₀] at hj_ge; omega
            have : (k : ℝ) ≤ 2 * (j : ℝ) + 1 := by exact_mod_cast this
            linarith
          have hexp_le1 : Real.exp (4 * w / (k : ℝ) - (4 / 3 : ℝ) * w ^ 3) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have h1 : 4 * w / (k : ℝ) - (4 / 3 : ℝ) * w ^ 3 = (4 / 3 : ℝ) * w * (3 / (k : ℝ) - w ^ 2) := by ring
            rw [h1]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          have hFj_le1 : F j ≤ 1 := ih hj_ge (by omega)
          have hFj_nn : 0 ≤ F j := by dsimp [F]; positivity
          calc F (j + 1) ≤ F j * Real.exp (4 * w / (k : ℝ) - (4 / 3 : ℝ) * w ^ 3) := hst
            _ ≤ F j * 1 := mul_le_mul_of_nonneg_left hexp_le1 hFj_nn
            _ = F j := mul_one _
            _ ≤ 1 := hFj_le1
        · -- Inner region `w^2 < 3 / k`: coarse bound gives `F (j + 1) ≤ (2/3) * exp (1/3) ≤ 1`!
          push Not at houter
          have hk16R : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
          have hw_nn : 0 ≤ w := by
            dsimp only [w]; refine div_nonneg ?_ (by positivity)
            have : k ≤ 2 * j + 1 := by dsimp [s₀] at hj_ge; omega
            have : (k : ℝ) ≤ 2 * (j : ℝ) + 1 := by exact_mod_cast this
            linarith
          have hw_le_half : w ≤ 1 / 2 := by
            have hsq : w ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
              have : 3 / (k : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
              linarith
            nlinarith
          have hdiff_eq : 2 * (((j + 1 : ℕ) : ℝ) - (k : ℝ) / 2) = 1 + ((k : ℝ) + 1) * w := by
            dsimp only [w]; push_cast; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
          have hexp_le : 1 / (k : ℝ) + 4 * (((j + 1 : ℕ) : ℝ) - (k : ℝ) / 2) ^ 2 / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 / 3 := by
            have hsq_eq : 4 * (((j + 1 : ℕ) : ℝ) - (k : ℝ) / 2) ^ 2 = (1 + ((k : ℝ) + 1) * w) ^ 2 := by
              rw [← hdiff_eq]; ring
            rw [hsq_eq]
            have hnum : (1 + ((k : ℝ) + 1) * w) ^ 2 ≤ 1 + ((k : ℝ) + 1) + 3 * ((k : ℝ) + 1) ^ 2 / (k : ℝ) := by
              have h1 : 2 * ((k : ℝ) + 1) * w ≤ (k : ℝ) + 1 := by nlinarith
              have h2 : ((k : ℝ) + 1) ^ 2 * w ^ 2 ≤ ((k : ℝ) + 1) ^ 2 * (3 / (k : ℝ)) :=
                mul_le_mul_of_nonneg_left houter.le (sq_nonneg _)
              have h3 : ((k : ℝ) + 1) ^ 2 * (3 / (k : ℝ)) = 3 * ((k : ℝ) + 1) ^ 2 / (k : ℝ) := by ring
              have h4 : (1 + ((k : ℝ) + 1) * w) ^ 2 =
                  1 + 2 * ((k : ℝ) + 1) * w + ((k : ℝ) + 1) ^ 2 * w ^ 2 := by ring
              linarith
            have hdiv1 : (1 + ((k : ℝ) + 1) + 3 * ((k : ℝ) + 1) ^ 2 / (k : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) =
                1 / ((k : ℝ) * ((k : ℝ) + 1)) + 1 / (k : ℝ) + 3 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 := by
              field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
            have hle1 : (1 + ((k : ℝ) + 1) * w) ^ 2 / ((k : ℝ) * ((k : ℝ) + 1)) ≤
                1 / ((k : ℝ) * ((k : ℝ) + 1)) + 1 / (k : ℝ) + 3 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 := by
              rw [← hdiv1]; exact div_le_div_of_nonneg_right hnum (by positivity)
            have hterm1 : 1 / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 / 272 :=
              one_div_le_one_div_of_le (by norm_num) (by nlinarith)
            have hterm2 : 1 / (k : ℝ) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hk16R
            have hterm3 : 3 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 ≤ 51 / 256 := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) (by norm_num)]; nlinarith
            linarith
          have hinv := exp_neg_ge_taylor3_w272 (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [Real.exp_neg] at hinv
          have h32 : Real.exp (1 / 3) ≤ 3 / 2 := by
            rw [← inv_inv (Real.exp (1 / 3))]
            calc (Real.exp (1 / 3))⁻¹⁻¹ ≤ (2 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
              _ = 3 / 2 := by norm_num
          calc F (j + 1) ≤ F s₀ * Real.exp (4 * (((j + 1 : ℕ) : ℝ) - (k : ℝ) / 2) ^ 2 / ((k : ℝ) * ((k : ℝ) + 1))) :=
                hF_coarse (j + 1) ht1 ht2
            _ ≤ ((2 / 3 : ℝ) * Real.exp (1 / (k : ℝ))) *
                Real.exp (4 * (((j + 1 : ℕ) : ℝ) - (k : ℝ) / 2) ^ 2 / ((k : ℝ) * ((k : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_right hF_center (Real.exp_pos _).le
            _ = (2 / 3 : ℝ) * Real.exp (1 / (k : ℝ) +
                4 * (((j + 1 : ℕ) : ℝ) - (k : ℝ) / 2) ^ 2 / ((k : ℝ) * ((k : ℝ) + 1))) := by
                rw [mul_assoc, ← Real.exp_add]
            _ ≤ (2 / 3 : ℝ) * Real.exp (1 / 3) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
            _ ≤ (2 / 3 : ℝ) * (3 / 2) := mul_le_mul_of_nonneg_left h32 (by norm_num)
            _ = 1 := by norm_num

private lemma solVec_zero_coord_w272 (k : ℕ) (φ : ℝ) :
    solVec k φ ⟨0, Nat.succ_pos k⟩ = (((1 / Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ) := by
  induction k generalizing φ with
  | zero => simp [solVec]
  | succ k ih =>
    simp only [solVec, solStepU, Nat.succ_pos, ↓reduceDIte, lt_self_iff_false, add_zero]
    rw [ih (2 * φ), ← Complex.ofReal_mul, pow_succ']

private lemma solDensity_pos_w272 (k : ℕ) (φ : ℝ) : 0 < solDensity k φ := by
  unfold solDensity
  have hle : Complex.normSq (solVec k φ ⟨0, Nat.succ_pos k⟩) ≤
      ∑ s : Fin (k + 1), Complex.normSq (solVec k φ s) :=
    Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ _)
  rw [solVec_zero_coord_w272, Complex.normSq_ofReal] at hle
  have hpos : 0 < ((1 / Real.sqrt 2 : ℝ) ^ k) * ((1 / Real.sqrt 2 : ℝ) ^ k) := by positivity
  linarith

private lemma abs_solDriftR_lt_one_w272 (k : ℕ) (ψ : ℝ) : |solDriftR k ψ| < 1 := by
  obtain ⟨hp, hm, _, _, _⟩ := (theorem_sol_binary_martingale_and_fourier_proj k).1 ψ
  have hf_pos := solDensity_pos_w272 k ψ
  have hp_pos := solDensity_pos_w272 (k + 1) (ψ / 2)
  have hm_pos := solDensity_pos_w272 (k + 1) ((ψ + 1) / 2)
  rw [hp] at hp_pos; rw [hm] at hm_pos
  have h1 : 0 < 1 + solDriftR k ψ := pos_of_mul_pos_right hp_pos hf_pos.le
  have h2 : 0 < 1 - solDriftR k ψ := pos_of_mul_pos_right hm_pos hf_pos.le
  rw [abs_lt]; constructor <;> linarith

private lemma solLyapGrid_step_ge_w272 (N k : ℕ) :
    solLyapGrid (N + 1) (k + 1) - solLyapGrid N k ≥ (1 / 2 : ℝ) * solLebR2Grid N k := by
  unfold solLyapGrid solLebR2Grid
  have hpow : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by rw [pow_succ]; ring
  have hpair : ∑ j : Fin (2 ^ (N + 1)),
      (-Real.log (solDensity (k + 1) ((j.val : ℝ) / (2 ^ (N + 1) : ℝ)))) =
      ∑ m : Fin (2 ^ N),
        ((-Real.log (solDensity (k + 1) (((m.val : ℝ) / (2 ^ N : ℝ)) / 2))) +
         (-Real.log (solDensity (k + 1) ((((m.val : ℝ) / (2 ^ N : ℝ)) + 1) / 2)))) := by
    rw [Finset.sum_add_distrib]
    have h1 := Fin.sum_univ_add (a := 2 ^ N) (b := 2 ^ N)
      (fun x : Fin (2 ^ N + 2 ^ N) =>
        -Real.log (solDensity (k + 1) (((Fin.cast hpow.symm x).val : ℝ) / (2 ^ (N + 1) : ℝ))))
    have h2 : ∑ x : Fin (2 ^ N + 2 ^ N),
        -Real.log (solDensity (k + 1) (((Fin.cast hpow.symm x).val : ℝ) / (2 ^ (N + 1) : ℝ))) =
        ∑ j : Fin (2 ^ (N + 1)),
          -Real.log (solDensity (k + 1) ((j.val : ℝ) / (2 ^ (N + 1) : ℝ))) :=
      Fintype.sum_equiv (finCongr hpow.symm) _ _ (fun _ => rfl)
    rw [← h2, h1]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun m _ => ?_
      have harg : (((Fin.cast hpow.symm (Fin.castAdd (2 ^ N) m)).val : ℝ) / (2 ^ (N + 1) : ℝ)) =
          ((m.val : ℝ) / (2 ^ N : ℝ)) / 2 := by
        simp only [Fin.val_cast, Fin.val_castAdd, pow_succ]; ring
      rw [harg]
    · refine Finset.sum_congr rfl fun m _ => ?_
      have harg : (((Fin.cast hpow.symm (Fin.natAdd (2 ^ N) m)).val : ℝ) / (2 ^ (N + 1) : ℝ)) =
          (((m.val : ℝ) / (2 ^ N : ℝ)) + 1) / 2 := by
        simp only [Fin.val_cast, Fin.val_natAdd, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [harg]
  have hpw : ∀ m : Fin (2 ^ N),
      (1 / 2 : ℝ) * (solDriftR k ((m.val : ℝ) / (2 ^ N : ℝ))) ^ 2 ≤
        (1 / 2 : ℝ) * ((-Real.log (solDensity (k + 1) (((m.val : ℝ) / (2 ^ N : ℝ)) / 2))) +
          (-Real.log (solDensity (k + 1) ((((m.val : ℝ) / (2 ^ N : ℝ)) + 1) / 2)))) -
        (-Real.log (solDensity k ((m.val : ℝ) / (2 ^ N : ℝ)))) := by
    intro m
    set ψ := (m.val : ℝ) / (2 ^ N : ℝ)
    obtain ⟨hp, hm, _, _, _⟩ := (theorem_sol_binary_martingale_and_fourier_proj k).1 ψ
    have hf_pos := solDensity_pos_w272 k ψ
    have hr_lt := abs_solDriftR_lt_one_w272 k ψ
    have h1p_pos : 0 < 1 + solDriftR k ψ := by linarith [(abs_lt.mp hr_lt).1]
    have h1m_pos : 0 < 1 - solDriftR k ψ := by linarith [(abs_lt.mp hr_lt).2]
    have h1mr2_pos : 0 < 1 - (solDriftR k ψ) ^ 2 := by nlinarith
    rw [hp, hm, Real.log_mul hf_pos.ne' h1p_pos.ne', Real.log_mul hf_pos.ne' h1m_pos.ne']
    have hlog_prod : Real.log (1 + solDriftR k ψ) + Real.log (1 - solDriftR k ψ) =
        Real.log (1 - (solDriftR k ψ) ^ 2) := by
      rw [← Real.log_mul h1p_pos.ne' h1m_pos.ne']; congr 1; ring
    have hlog_le : Real.log (1 - (solDriftR k ψ) ^ 2) ≤ -((solDriftR k ψ) ^ 2) := by
      have h1 : 1 - (solDriftR k ψ) ^ 2 ≤ Real.exp (-((solDriftR k ψ) ^ 2)) := by
        linarith [Real.add_one_le_exp (-((solDriftR k ψ) ^ 2))]
      calc Real.log (1 - (solDriftR k ψ) ^ 2)
          ≤ Real.log (Real.exp (-((solDriftR k ψ) ^ 2))) := Real.log_le_log h1mr2_pos h1
        _ = -((solDriftR k ψ) ^ 2) := Real.log_exp _
    linarith
  rw [ge_iff_le, hpair]
  have h2pow : (1 / (2 ^ (N + 1) : ℝ)) = (1 / (2 ^ N : ℝ)) * (1 / 2) := by rw [pow_succ]; ring
  rw [h2pow]
  have hsum_le : ∑ m : Fin (2 ^ N), (1 / 2 : ℝ) * (solDriftR k ((m.val : ℝ) / (2 ^ N : ℝ))) ^ 2 ≤
      ∑ m : Fin (2 ^ N),
        ((1 / 2 : ℝ) * ((-Real.log (solDensity (k + 1) (((m.val : ℝ) / (2 ^ N : ℝ)) / 2))) +
          (-Real.log (solDensity (k + 1) ((((m.val : ℝ) / (2 ^ N : ℝ)) + 1) / 2)))) -
        (-Real.log (solDensity k ((m.val : ℝ) / (2 ^ N : ℝ))))) :=
    Finset.sum_le_sum fun m _ => hpw m
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (2 ^ N : ℝ))
  linarith

/-- **Pillar 3, Theorem 10 (`theorem_sol_logk_free_binomial_bound_and_fair_coin_2step_Qk`).**
Combines the Log-`k`-Free Binomial Square Bound, the exact 2-step `Q_k` cancellation identity
& `Term I` sum law, and the Fair-Coin Martingale Lyapunov lower bound (Wave 271B Theorems 1(4) & 3):
1. For EVERY `k ≥ 1` and `s ≤ k`:
   `((2 : ℝ)^(-(k : ℤ)) * (Nat.choose k s : ℝ))² ≤ (1 / (k : ℝ)) * Real.exp (-4 * ((s : ℝ) - (k : ℝ) / 2)² / (k : ℝ))`;
2. For EVERY `k ≥ 1` and `φ : ℝ`:
   - Denominator-free 2-step identity:
     `solQ2Step k φ * solDensity (k - 1) (4 * φ) = ∑ s : Fin k, (star (solVec k (2 * φ) ⟨s.val + 1, _⟩) * (eTorusW270 (-(3 : ℝ)^s.val * φ) * solVec k (2 * φ) ⟨s.val, _⟩)).re`,
   - Universal lower bound: `(1 / 4 : ℝ) * (solQ2Step k φ)² ≤ (solDriftR k (2 * φ))²`,
   - Exact closed-form `Term I` sum identity:
     `(1 / 2 : ℝ) * (solDensity (k - 1) φ / solDensity k (φ / 2) + solDensity (k - 1) φ / solDensity k ((φ + 1) / 2)) = 1 / (1 - (solDriftR (k - 1) φ)²) ≥ 1`;
3. Exact Fair-Coin Martingale Lyapunov lower bound: for EVERY `L ≥ 1`, `N₀ : ℕ`, and `c : ℝ`,
   `(1 / (L : ℝ)) * solLyapGrid (N₀ + L) L ≥ (1 / 2) * ((1 / (L : ℝ)) * ∑ k ∈ Finset.range L, solLebR2Grid (N₀ + k) k)`
   (so if `∀ k < L, c ≤ solLebR2Grid (N₀ + k) k`, then `(1 / (L : ℝ)) * solLyapGrid (N₀ + L) L ≥ c / 2`)! -/
theorem theorem_sol_logk_free_binomial_bound_and_fair_coin_2step_Qk :
    (∀ (k s : ℕ), 1 ≤ k → s ≤ k →
      ((2 : ℝ) ^ (-(k : ℤ)) * (Nat.choose k s : ℝ)) ^ 2 ≤
        (1 / (k : ℝ)) * Real.exp (-4 * ((s : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ))) ∧
    (∀ (k : ℕ) (φ : ℝ), 1 ≤ k →
      solQ2Step k φ * solDensity (k - 1) (4 * φ) =
        (∑ s : Fin k,
          (star (solVec k (2 * φ) ⟨s.val + 1, by omega⟩) *
            (eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * solVec k (2 * φ) ⟨s.val, by omega⟩)).re) ∧
      (1 / 4 : ℝ) * (solQ2Step k φ) ^ 2 ≤ (solDriftR k (2 * φ)) ^ 2 ∧
      (1 / 2 : ℝ) * (solDensity (k - 1) φ / solDensity k (φ / 2) +
          solDensity (k - 1) φ / solDensity k ((φ + 1) / 2)) =
        1 / (1 - (solDriftR (k - 1) φ) ^ 2) ∧
      1 ≤ 1 / (1 - (solDriftR (k - 1) φ) ^ 2)) ∧
    (∀ (L N₀ : ℕ) (c : ℝ), 1 ≤ L →
      (1 / (L : ℝ)) * solLyapGrid (N₀ + L) L ≥
        (1 / 2 : ℝ) * ((1 / (L : ℝ)) * ∑ k ∈ Finset.range L, solLebR2Grid (N₀ + k) k) ∧
      ((∀ k < L, c ≤ solLebR2Grid (N₀ + k) k) →
        (1 / (L : ℝ)) * solLyapGrid (N₀ + L) L ≥ c / 2)) := by
  refine ⟨binom_sq_gaussian_all_w272, ?_, ?_⟩
  · intro k φ hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    have hf_m1 : 0 < solDensity (m + 1) (2 * φ) := solDensity_pos_w272 (m + 1) (2 * φ)
    have hf_m : 0 < solDensity m (4 * φ) := solDensity_pos_w272 m (4 * φ)
    obtain ⟨hp_step, hm_step, hr_lo, hr_hi, _⟩ := (theorem_sol_binary_martingale_and_fourier_proj m).1 (4 * φ)
    have h42 : (4 * φ) / 2 = 2 * φ := by ring
    rw [h42] at hp_step
    have hQ_id : solQ2Step (m + 1) φ * solDensity (m + 1 - 1) (4 * φ) =
        ∑ s : Fin (m + 1),
          (star (solVec (m + 1) (2 * φ) ⟨s.val + 1, by omega⟩) *
            (eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * solVec (m + 1) (2 * φ) ⟨s.val, by omega⟩)).re := by
      unfold solQ2Step; rw [hsub]
      have hr_def : solDriftR (m + 1) (2 * φ) * solDensity (m + 1) (2 * φ) =
          ∑ s : Fin (m + 1),
            (star (solVec (m + 1) (2 * φ) ⟨s.val + 1, by omega⟩) *
              (eTorusW270 (-((3 : ℝ) ^ s.val) * φ) * solVec (m + 1) (2 * φ) ⟨s.val, by omega⟩)).re := by
        unfold solDriftR; rw [ite_eq_right hf_m1.ne', div_mul_cancel₀ _ hf_m1.ne']
        refine Finset.sum_congr rfl fun s _ => by rw [show (2 * φ) / 2 = φ by ring]
      rw [← hr_def, hp_step]; ring
    have hQ_sq : (1 / 4 : ℝ) * (solQ2Step (m + 1) φ) ^ 2 ≤ (solDriftR (m + 1) (2 * φ)) ^ 2 := by
      unfold solQ2Step; rw [hsub, mul_pow]
      have hle4 : (1 + solDriftR m (4 * φ)) ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg (solDriftR (m + 1) (2 * φ))]
    obtain ⟨hp_φ, hm_φ, _, _, _⟩ := (theorem_sol_binary_martingale_and_fourier_proj m).1 φ
    have hrm_lt := abs_solDriftR_lt_one_w272 m φ
    have h1p_pos : 0 < 1 + solDriftR m φ := by linarith [(abs_lt.mp hrm_lt).1]
    have h1m_pos : 0 < 1 - solDriftR m φ := by linarith [(abs_lt.mp hrm_lt).2]
    have hfm_pos : 0 < solDensity m φ := solDensity_pos_w272 m φ
    have hterm1_id : (1 / 2 : ℝ) * (solDensity (m + 1 - 1) φ / solDensity (m + 1) (φ / 2) +
        solDensity (m + 1 - 1) φ / solDensity (m + 1) ((φ + 1) / 2)) =
        1 / (1 - (solDriftR (m + 1 - 1) φ) ^ 2) := by
      rw [hsub, hp_φ, hm_φ]
      have h1 : solDensity m φ / (solDensity m φ * (1 + solDriftR m φ)) = 1 / (1 + solDriftR m φ) := by
        field_simp [hfm_pos.ne', h1p_pos.ne']
      have h2 : solDensity m φ / (solDensity m φ * (1 - solDriftR m φ)) = 1 / (1 - solDriftR m φ) := by
        field_simp [hfm_pos.ne', h1m_pos.ne']
      rw [h1, h2]
      have hne : 1 - (solDriftR m φ) ^ 2 ≠ 0 := by nlinarith
      field_simp [h1p_pos.ne', h1m_pos.ne', hne]; ring
    have hterm1_ge1 : 1 ≤ 1 / (1 - (solDriftR (m + 1 - 1) φ) ^ 2) := by
      rw [hsub, one_le_div (by nlinarith)]
      linarith [sq_nonneg (solDriftR m φ)]
    exact ⟨hQ_id, hQ_sq, hterm1_id, hterm1_ge1⟩
  · intro L N₀ c hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hLyap0 : solLyapGrid N₀ 0 = 0 := by
      unfold solLyapGrid solDensity solVec; simp
    have htel : solLyapGrid (N₀ + L) L ≥ (1 / 2 : ℝ) * ∑ k ∈ Finset.range L, solLebR2Grid (N₀ + k) k := by
      have hsum_diff : ∑ k ∈ Finset.range L, (solLyapGrid (N₀ + k + 1) (k + 1) - solLyapGrid (N₀ + k) k) =
          solLyapGrid (N₀ + L) L - solLyapGrid N₀ 0 := by
        simpa [Nat.add_assoc] using sum_range_sub_w272 (fun k => solLyapGrid (N₀ + k) k) L
      have h1 : ∑ k ∈ Finset.range L, ((1 / 2 : ℝ) * solLebR2Grid (N₀ + k) k) ≤
          ∑ k ∈ Finset.range L, (solLyapGrid (N₀ + k + 1) (k + 1) - solLyapGrid (N₀ + k) k) :=
        Finset.sum_le_sum fun k _ => solLyapGrid_step_ge_w272 (N₀ + k) k
      rw [← Finset.mul_sum, hsum_diff, hLyap0, sub_zero] at h1
      exact h1
    have havg : (1 / (L : ℝ)) * solLyapGrid (N₀ + L) L ≥
        (1 / 2 : ℝ) * ((1 / (L : ℝ)) * ∑ k ∈ Finset.range L, solLebR2Grid (N₀ + k) k) := by
      have h1 := mul_le_mul_of_nonneg_left htel (by positivity : 0 ≤ 1 / (L : ℝ))
      linarith
    refine ⟨havg, fun hc => ?_⟩
    have hsum_ge : (L : ℝ) * c ≤ ∑ k ∈ Finset.range L, solLebR2Grid (N₀ + k) k := by
      calc (L : ℝ) * c = ∑ _k ∈ Finset.range L, c := by simp
        _ ≤ ∑ k ∈ Finset.range L, solLebR2Grid (N₀ + k) k :=
            Finset.sum_le_sum fun k hk => hc k (Finset.mem_range.mp hk)
    have havg_r2 : c ≤ (1 / (L : ℝ)) * ∑ k ∈ Finset.range L, solLebR2Grid (N₀ + k) k := by
      rw [one_div_mul_eq_div, le_div_iff₀ hL_pos]; linarith
    linarith

end Pillar3SuperlogSOLAndFairCoin

end Collatz.Wave272

#print axioms Collatz.Wave272.theorem_repeated_factor_orbit_subtraction
#print axioms Collatz.Wave272.theorem_universal_repeated_factor_cycle_wall
#print axioms Collatz.Wave272.theorem_maximal_subword_complexity_unconditional
#print axioms Collatz.Wave272.corollary_deterministic_linear_swap_shell_exclusion
#print axioms Collatz.Wave272.theorem_periodic_rcwa_eventually_periodic_divergence_ap
#print axioms Collatz.Wave272.corollary_periodic_3x_plus_d_no_eventually_periodic_divergence
#print axioms Collatz.Wave272.theorem_universal_3adic_backward_tree_column_sum
#print axioms Collatz.Wave272.theorem_sol_one_step_pointwise_variance_identity
#print axioms Collatz.Wave272.theorem_sol_unconditional_superlog_entropy_deficit
#print axioms Collatz.Wave272.theorem_sol_logk_free_binomial_bound_and_fair_coin_2step_Qk
