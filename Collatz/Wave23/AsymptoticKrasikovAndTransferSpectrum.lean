import Collatz.Wave22.KrasikovThirteenAndComparativeLP
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Wave 23C — General `p n + 1` Krasikov–Lagarias Uniqueness of `p = 3`, Transfer-Operator Spectral Characterization & Explicit All-`k` Gap Law `1 - α*(k) ≥ 1 / (32 · 7^{k-2})`

This module attacks the asymptotic Krasikov–Lagarias (2003) question (`lim_{k → ∞} α*(k) = 1` vs `< β < 1`)
and develops the general odd-multiplier `p n + 1` difference-inequality LP theory across three pillars,
with strictly targeted imports (zero monolithic `import Mathlib`), zero `sorry` / `admit` /
`native_decide` / custom `axiom`, and zero warnings:

1. **Pillar 1 — General Odd-Multiplier `p n + 1` Krasikov–Lagarias LP & Uniqueness of `p = 3`:**
   Defines `stepP`, `iterP`, `ReachesOneP`, `HasKrasikovPDualCert p k α` for every odd `p ≥ 3`,
   proves exact equivalences with Wave 21A (`p = 3`) and Wave 22A (`p = 5`), exact `p^k` even-doubling
   and odd-`p`-tuple identities, zero-floor-loss discrete Abel soundness (`(2u + p - 2)/p < (2/p)u`),
   the universal characteristic ceiling `charFuncP p α = (1 + p^(α - 1)) / 2^α ≤ 1 → ¬ HasKrasikovPDualCert p k α`,
   sharp explicit all-`k` ceilings for `p = 5` (`< 163/250`), `p = 7` (`< 3/8`), `p = 9` (`< 13/50`),
   `p = 11` (`< 1/5`), `p = 13` (`< 4/25`), the uniform monotone ceiling `< 163/250` for all odd `p ≥ 5`,
   the closed-form asymptotic ceilings `4 / p` and `2 / log₂ p` (`→ 0` as `p → ∞`), and **uniqueness of
   `p = 3`** (`krasikovP_three_unique_unit_ceiling`).

2. **Pillar 2 — Exact Nonlinear Transfer Operator `T_k(α)`, Threshold `α*(k)`, Policy Minimax & Structural Rigidity:**
   Proves the exact equivalence `HasKrasikovDualCert k α ↔ ∃ Q ≥ 0, ∀ a ∈ R_k, Q a < transferOp k α Q a`,
   the randomized policy upper envelope `transferOp k α Q ≤ policyOp k α s Q` (with Tao's `3`-adic linear
   operator `taoAvgOp` as the exact `avg`-linearization of `T_k(1)`), Collatz–Wielandt policy weak duality,
   exact Hölder/subadditivity downward closure on `(0, ∞)` yielding `HasKrasikovDualCert k α ↔ α < alphaStar k`
   and monotone convergence `alphaStar k → L ∈ [43/50, 1]`, impossibility of `×2`-invariant and reflection-symmetric
   dual weights (`α ≥ 0`), active-maximizer asymmetry `Q(3^k - a*) < 2^{-α} Q(a*)`, the 3-step inactive chain
   oscillation lower bound `2^{3α} Q(7) < Q(56 % 3^k)`, and exact `3^j`-periodicity collapse
   (`krasikov_periodic_dual_cert_iff`).

3. **Pillar 3 — Exact `L^1` Conservation Identity, Top-Digit Flatness & Explicit All-`k` Finite-Level Gap Law:**
   Proves the exact `L^1` conservation identity relating pointwise dual slack and top-digit oscillation
   to `(charFuncP 3 α - 1) · ∑ Q`, deduces the sharp top-digit `L^1` flatness bound
   `Osc_k(Q) < 1 - (2^α - 1) / 3^{α - 1}` (attained with ratio `1.000` on the optimal eigenvector `Q_k*`),
   and propagates the `L^1` `3`-adic shift seminorm `Ω_m(Q)` from `m = k - 1` down to `m = 1` to prove
   the explicit all-`k` quantitative gap law **`∀ k ≥ 2, alphaStar k ≤ 1 - 1 / (32 · 7^{k - 2})`**.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option quotPrecheck false

namespace Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum

open Collatz
open Collatz.Wave19.KrasikovLagariasLPAndReachOne81
open Collatz.Wave21.KrasikovBeyond84AndPrimalWall
open Collatz.Wave22.KrasikovThirteenAndComparativeLP

/-! ## Section 1: Pillar 1 — General Odd-Multiplier `p n + 1` Krasikov–Lagarias LP & Uniqueness of `p = 3` -/

section GeneralOddMultiplierP

open scoped Classical

/-- One step of the general odd-multiplier `p n + 1` Collatz-type map (`n / 2` if even, `p * n + 1` if odd). -/
def stepP (p n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else p * n + 1

/-- `t`-fold iteration of `stepP p`. -/
def iterP (p : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => iterP p t (stepP p n)

/-- `n` reaches `1` under `stepP p`. -/
def ReachesOneP (p n : ℕ) : Prop :=
  ∃ t : ℕ, iterP p t n = 1

/-- Odd elements of `[1, N]` with `n % M = r` reaching `1` under `p n + 1`. -/
noncomputable def oddReachP (p M r N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % M = r ∧ ReachesOneP p n)).card

/-- Even elements of `[1, N]` with `n % M = r` reaching `1` under `p n + 1`. -/
noncomputable def evenReachP (p M r N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => n % 2 = 0 ∧ n % M = r ∧ ReachesOneP p n)).card

/-- All elements of `[1, N]` with `n % M = r` reaching `1` under `p n + 1`. -/
noncomputable def allReachP (p M r N : ℕ) : ℕ :=
  oddReachP p M r N + evenReachP p M r N

/-- Residue classes `a < p^k` not divisible by `p`. -/
def nonMultPSet (p k : ℕ) : Finset ℕ :=
  (Finset.range (p ^ k)).filter (fun a => a % p ≠ 0)

/-- Sum of `allReachP p (p^k) a N` over `a ∈ nonMultPSet p k`. -/
noncomputable def nonMultPReachCount (p k N : ℕ) : ℕ :=
  ∑ a ∈ nonMultPSet p k, allReachP p (p ^ k) a N

/-- Modular inverse of `2` modulo `p^k` for odd `p`: `(p^k + 1) / 2`. -/
def inv2StepP (p k : ℕ) : ℕ := (p ^ k + 1) / 2

/-- Recursive minimum of `Q (r + j * M1)` over `0 ≤ j < m`. -/
def dualMinPAux (Q : ℕ → ℕ) (r M1 : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => Q r
  | m + 2 => min (dualMinPAux Q r M1 (m + 1)) (Q (r + (m + 1) * M1))

/-- `p`-lift minimum `min_{0 ≤ j < p} Q (r + j * p^(k-1))` for the `p^k` Krasikov–Lagarias LP. -/
def dualMinP (p k : ℕ) (Q : ℕ → ℕ) (r : ℕ) : ℕ :=
  dualMinPAux Q r (p ^ (k - 1)) p

/-- Active `p n + 1` odd-branching coefficient `dualMP p k Q a`. -/
def dualMP (p k : ℕ) (Q : ℕ → ℕ) (a : ℕ) : ℕ :=
  let ta := (2 * a) % p ^ k
  if ta % p = 1 ∧ ((ta - 1) / p) % p ≠ 0 then
    dualMinP p k Q ((ta - 1) / p)
  else 0

/-- Existence of a valid `p^k` Krasikov–Lagarias dual certificate at real exponent `α` for `p n + 1`. -/
def HasKrasikovPDualCert (p k : ℕ) (α : ℝ) : Prop :=
  ∃ (Q : ℕ → ℕ) (D A B E : ℕ),
    0 < D ∧ 0 < E ∧
    (A : ℝ) / (D : ℝ) ≤ ((p : ℝ) / 2) ^ α ∧
    (B : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-α) ∧
    ∀ a ∈ nonMultPSet p k, D * Q a + E ≤ A * dualMP p k Q a + B * Q ((2 * a) % p ^ k)

/-- Universal uniform-primal characteristic function `f_p(α) = (1 + p^(α - 1)) / 2^α`. -/
noncomputable def charFuncP (p : ℕ) (α : ℝ) : ℝ :=
  (1 + (p : ℝ) ^ (α - 1)) / (2 : ℝ) ^ α

private theorem dualMinPAux_le (Q : ℕ → ℕ) (r M1 : ℕ) :
    ∀ {m j : ℕ}, 1 ≤ m → j < m → dualMinPAux Q r M1 m ≤ Q (r + j * M1)
  | 0, _, hm, _ => by omega
  | 1, j, _, hj => by
    have hj0 : j = 0 := by omega
    subst hj0; simp [dualMinPAux]
  | m + 2, j, _, hj => by
    unfold dualMinPAux
    by_cases hjm : j = m + 1
    · subst hjm; exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (dualMinPAux_le Q r M1 (by omega) (by omega))

private theorem dualMinP_le {p k : ℕ} (hp : 1 ≤ p) (Q : ℕ → ℕ) (r : ℕ) {j : ℕ} (hj : j < p) :
    dualMinP p k Q r ≤ Q (r + j * p ^ (k - 1)) :=
  dualMinPAux_le Q r (p ^ (k - 1)) hp hj

private theorem dualMinP_three_eq (k : ℕ) (Q : ℕ → ℕ) (r : ℕ) :
    dualMinP 3 k Q r = dualMin k Q r := by
  simp [dualMinP, dualMinPAux, dualMin, min_assoc]

private theorem dualMP_three_eq (k : ℕ) (Q : ℕ → ℕ) (a : ℕ) :
    dualMP 3 k Q a = dualM k Q a := by
  unfold dualMP dualM
  simp [dualMinP_three_eq]

private theorem dualMinP_five_eq (k : ℕ) (Q : ℕ → ℕ) (r : ℕ) :
    dualMinP 5 k Q r = dualMin5 k Q r := by
  simp [dualMinP, dualMinPAux, dualMin5, min_assoc]

private theorem dualMP_five_eq (k : ℕ) (Q : ℕ → ℕ) (a : ℕ) :
    dualMP 5 k Q a = dualM5 k Q a := by
  unfold dualMP dualM5
  simp [dualMinP_five_eq]

/-- Exact equivalence between the general `p = 3` LP definition and Wave 21A's `HasKrasikovDualCert`. -/
theorem krasikovP_three_iff_standard (k : ℕ) (α : ℝ) :
    HasKrasikovPDualCert 3 k α ↔ HasKrasikovDualCert k α := by
  unfold HasKrasikovPDualCert HasKrasikovDualCert nonMultPSet nonMult3Set
  simp only [dualMP_three_eq]
  norm_num

/-- Exact equivalence between the general `p = 5` LP definition and Wave 22A's `HasKrasikov5DualCert`. -/
theorem krasikovP_five_iff_five (k : ℕ) (α : ℝ) :
    HasKrasikovPDualCert 5 k α ↔ HasKrasikov5DualCert k α := by
  unfold HasKrasikovPDualCert HasKrasikov5DualCert nonMultPSet nonMult5Set
  simp only [dualMP_five_eq]
  norm_num

private theorem odd_pow_odd {p : ℕ} (hp : p % 2 = 1) (k : ℕ) : p ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp]

private theorem two_mul_inv2StepP {p : ℕ} (hp : p % 2 = 1) (k : ℕ) :
    2 * inv2StepP p k = p ^ k + 1 := by
  unfold inv2StepP
  have hodd := odd_pow_odd hp k
  omega

private theorem two_mul_inv2StepP_mod {p : ℕ} (hp : p % 2 = 1) (k n : ℕ) :
    (2 * (inv2StepP p k * n % p ^ k)) % p ^ k = n % p ^ k := by
  have h1 : 2 * (inv2StepP p k * n % p ^ k) ≡ 2 * (inv2StepP p k * n) [MOD p ^ k] :=
    Nat.ModEq.mul_left 2 (Nat.mod_modEq _ _)
  have h2 : 2 * (inv2StepP p k * n) = p ^ k * n + n := by
    have := two_mul_inv2StepP hp k
    calc 2 * (inv2StepP p k * n) = (2 * inv2StepP p k) * n := by ring
      _ = (p ^ k + 1) * n := by rw [this]
      _ = p ^ k * n + n := by ring
  change (2 * (inv2StepP p k * n % p ^ k)) % p ^ k = n % p ^ k
  rw [show (2 * (inv2StepP p k * n % p ^ k)) % p ^ k = (2 * (inv2StepP p k * n)) % p ^ k from h1,
    h2, Nat.mul_add_mod]

private theorem inv2StepP_mul_two_mod {p : ℕ} (hp : p % 2 = 1) (k n : ℕ) :
    (inv2StepP p k * ((2 * n) % p ^ k)) % p ^ k = n % p ^ k := by
  have h1 : inv2StepP p k * ((2 * n) % p ^ k) ≡ inv2StepP p k * (2 * n) [MOD p ^ k] :=
    Nat.ModEq.mul_left (inv2StepP p k) (Nat.mod_modEq _ _)
  have h2 : inv2StepP p k * (2 * n) = p ^ k * n + n := by
    have := two_mul_inv2StepP hp k
    calc inv2StepP p k * (2 * n) = (2 * inv2StepP p k) * n := by ring
      _ = (p ^ k + 1) * n := by rw [this]
      _ = p ^ k * n + n := by ring
  rw [show (inv2StepP p k * ((2 * n) % p ^ k)) % p ^ k = (inv2StepP p k * (2 * n)) % p ^ k from h1,
    h2, Nat.mul_add_mod]

private theorem reachesOneP_of_step {p n : ℕ} (h : ReachesOneP p (stepP p n)) : ReachesOneP p n := by
  rcases h with ⟨t, ht⟩
  exact ⟨t + 1, ht⟩

private theorem reachesOneP_step_of_ne_one {p n : ℕ} (hne : n ≠ 1) (h : ReachesOneP p n) :
    ReachesOneP p (stepP p n) := by
  rcases h with ⟨t, ht⟩
  cases t with
  | zero => exact False.elim (hne ht)
  | succ t' => exact ⟨t', ht⟩

private theorem reachesOneP_even_iff (p n : ℕ) : ReachesOneP p (2 * n) ↔ ReachesOneP p n := by
  constructor
  · intro h
    have hstep := reachesOneP_step_of_ne_one (by omega) h
    unfold stepP at hstep
    simpa using hstep
  · intro h
    apply reachesOneP_of_step
    unfold stepP
    simpa using h

private theorem reachesOneP_of_odd_img {p n : ℕ} (ho : n % 2 = 1) (h : ReachesOneP p (p * n + 1)) :
    ReachesOneP p n := by
  apply reachesOneP_of_step
  unfold stepP
  simpa [ho] using h

private theorem reachesOneP_odd_iff_of_ne_one {p n : ℕ} (ho : n % 2 = 1) (hne : n ≠ 1) :
    ReachesOneP p (p * n + 1) ↔ ReachesOneP p n := by
  constructor
  · exact reachesOneP_of_odd_img ho
  · intro h
    have hstep := reachesOneP_step_of_ne_one hne h
    unfold stepP at hstep
    simpa [ho] using hstep

private theorem allReachP_eq_card (p M r N : ℕ) :
    allReachP p M r N = ((Finset.Icc 1 N).filter (fun n => n % M = r ∧ ReachesOneP p n)).card := by
  classical
  unfold allReachP oddReachP evenReachP
  set S1 := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % M = r ∧ ReachesOneP p n)
  set S0 := (Finset.Icc 1 N).filter (fun n => n % 2 = 0 ∧ n % M = r ∧ ReachesOneP p n)
  set S := (Finset.Icc 1 N).filter (fun n => n % M = r ∧ ReachesOneP p n)
  have hd : Disjoint S1 S0 := by
    rw [Finset.disjoint_left]; intro n h1 h0; simp only [S1, S0, Finset.mem_filter] at h1 h0; omega
  have hu : S1 ∪ S0 = S := by
    ext n; simp only [S1, S0, S, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hI, _, hm, hR⟩ | ⟨hI, _, hm, hR⟩) <;> exact ⟨hI, hm, hR⟩
    · rintro ⟨hI, hm, hR⟩
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · exact Or.inr ⟨hI, h0, hm, hR⟩
      · exact Or.inl ⟨hI, h1, hm, hR⟩
  rw [← Finset.card_union_of_disjoint hd, hu]

private theorem allReachP_zero (p M r : ℕ) : allReachP p M r 0 = 0 := by
  classical rw [allReachP_eq_card]; simp

private theorem allReachP_succ_sub (p M r u : ℕ) (hu : 1 ≤ u) :
    (allReachP p M r u : ℝ) - (allReachP p M r (u - 1) : ℝ) =
      if u % M = r ∧ ReachesOneP p u then 1 else 0 := by
  classical
  rw [allReachP_eq_card, allReachP_eq_card]
  have hIcc : Finset.Icc 1 u = insert u (Finset.Icc 1 (u - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : u ∉ Finset.Icc 1 (u - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · have hnm : u ∉ (Finset.Icc 1 (u - 1)).filter (fun n => n % M = r ∧ ReachesOneP p n) :=
      fun hm => hnotmem (Finset.mem_filter.mp hm).1
    rw [Finset.card_insert_of_notMem hnm]; push_cast; ring
  · ring

private theorem allReachP_diff_nonneg (p M r u : ℕ) :
    0 ≤ (allReachP p M r u : ℝ) - (allReachP p M r (u - 1) : ℝ) := by
  cases u with
  | zero => simp [allReachP_zero]
  | succ u' => rw [allReachP_succ_sub p M r (u' + 1) (Nat.succ_pos _)]; split_ifs <;> norm_num

private theorem two_mul_mod_ne_zero_of_odd {p k a : ℕ} (hp_odd : p % 2 = 1)
    (hk : 1 ≤ k) (ha : a % p ≠ 0) : ((2 * a) % p ^ k) % p ≠ 0 := by
  have hpow : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hm : ((2 * a) % p ^ k) % p = (2 * a) % p := by
    rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
  rw [hm]
  intro h0
  have hdvd : p ∣ 2 * a := Nat.dvd_of_mod_eq_zero h0
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm]
    exact (Nat.prime_two.coprime_iff_not_dvd).mpr (fun h => by omega)
  have hdvd_a : p ∣ a := hcop.dvd_of_dvd_mul_left hdvd
  exact ha (Nat.mod_eq_zero_of_dvd hdvd_a)

private theorem inv2_mul_mod_ne_zero_of_odd {p k c : ℕ} (hp_odd : p % 2 = 1)
    (hk : 1 ≤ k) (hc : c % p ≠ 0) : ((inv2StepP p k * c) % p ^ k) % p ≠ 0 := by
  intro h0
  have hpow : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have h2a := two_mul_inv2StepP_mod hp_odd k c
  have h1 : (2 * ((inv2StepP p k * c) % p ^ k)) % p = 0 := by
    rw [Nat.mul_mod, h0]; simp
  have h2 : ((2 * ((inv2StepP p k * c) % p ^ k)) % p ^ k) % p =
      (2 * ((inv2StepP p k * c) % p ^ k)) % p := by
    rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
  have h3 : (c % p ^ k) % p = c % p := by
    rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
  rw [h2a, h3] at h2
  exact hc (by omega)

/-- **Exact `p^k` Even-Doubling Difference Identity on `p n + 1`:**
for every odd `p ≥ 3`, `evenReachP p (p^k) ((2 * a) % p^k) N = allReachP p (p^k) a (N / 2)`. -/
theorem krasikovP_even_doubling_eq {p : ℕ} (hp_odd : p % 2 = 1) (k a N : ℕ) (ha : a < p ^ k) :
    evenReachP p (p ^ k) ((2 * a) % p ^ k) N = allReachP p (p ^ k) a (N / 2) := by
  classical
  rw [allReachP_eq_card]; unfold evenReachP
  refine Finset.card_bij (fun m _ => m / 2) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    rcases hm with ⟨⟨hm1, hmN⟩, hm2, hmp, hR⟩
    have hm_eq : 2 * (m / 2) = m := by omega
    have hmod : (m / 2) % p ^ k = a := by
      have h1 : (2 * (m / 2)) % p ^ k = (2 * a) % p ^ k := by rw [hm_eq]; exact hmp
      have h2 := congrArg (fun z => (inv2StepP p k * z) % p ^ k) h1
      rw [inv2StepP_mul_two_mod hp_odd, inv2StepP_mul_two_mod hp_odd, Nat.mod_eq_of_lt ha] at h2
      exact h2
    refine ⟨⟨by omega, by omega⟩, hmod, ?_⟩
    rw [← hm_eq] at hR; exact (reachesOneP_even_iff p (m / 2)).mp hR
  · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_filter] at hm₁ hm₂; omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, hnm, hR⟩
    refine ⟨2 * n, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, by omega,
      show (2 * n) % p ^ k = (2 * a) % p ^ k by
        rw [Nat.mul_mod, hnm, ← Nat.mod_eq_of_lt ha, ← Nat.mul_mod, Nat.mod_eq_of_lt ha],
      (reachesOneP_even_iff p n).mpr hR⟩

private theorem oddReachP_tuple_union {p : ℕ} (hp3 : 3 ≤ p) (k r N : ℕ) (hk : 1 ≤ k) (hr : r < p ^ (k - 1)) :
    ∑ j ∈ Finset.range p, oddReachP p (p ^ k) (r + j * p ^ (k - 1)) N =
      ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % p ^ (k - 1) = r ∧ ReachesOneP p n)).card := by
  classical
  have hp_pos : 0 < p := by omega
  have hpow : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  set M1 := p ^ (k - 1)
  have hM1_pos : 0 < M1 := Nat.pow_pos hp_pos
  unfold oddReachP
  set S : ℕ → Finset ℕ := fun j =>
    (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % p ^ k = r + j * M1 ∧ ReachesOneP p n)
  set St := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % M1 = r ∧ ReachesOneP p n)
  have hpw : (Finset.range p : Set ℕ).PairwiseDisjoint S := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [S, Finset.mem_filter] at h1 h2
    have : j₁ * M1 = j₂ * M1 := by omega
    exact hne (Nat.eq_of_mul_eq_mul_right hM1_pos this)
  have hbi : (∑ j ∈ Finset.range p, (S j).card) = ((Finset.range p).biUnion S).card :=
    (Finset.card_biUnion hpw).symm
  have hunion : (Finset.range p).biUnion S = St := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_range, S, St, Finset.mem_filter]
    have hmod_rel : (n % p ^ k) % M1 = n % M1 := by
      rw [hpow, mul_comm p M1]; exact Nat.mod_mul_right_mod n M1 p
    constructor
    · rintro ⟨j, _, hI, ho, hm, hR⟩
      refine ⟨hI, ho, ?_, hR⟩
      rw [← hmod_rel, hm, mul_comm j M1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · rintro ⟨hI, ho, hm, hR⟩
      refine ⟨(n % p ^ k) / M1, ?_, hI, ho, ?_, hR⟩
      · have hlt : n % p ^ k < M1 * p := by rw [mul_comm, ← hpow]; exact Nat.mod_lt _ (Nat.pow_pos hp_pos)
        exact Nat.div_lt_of_lt_mul hlt
      · have hd := Nat.div_add_mod (n % p ^ k) M1
        rw [hmod_rel, hm] at hd; linarith
  rw [hbi, hunion]

/-- **Unconditional `p^k` Odd-`p`-Tuple Inequality on `p n + 1`:**
for every odd `p ≥ 3`, `k ≥ 1`, and `r < p^(k-1)`,
`evenReachP p (p^k) (p * r + 1) (p * N + 1) ≤ ∑_{j < p} oddReachP p (p^k) (r + j * p^(k-1)) N`. -/
theorem krasikovP_odd_tuple_sum_le {p : ℕ} (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    (k r N : ℕ) (hk : 1 ≤ k) (hr : r < p ^ (k - 1)) :
    evenReachP p (p ^ k) (p * r + 1) (p * N + 1) ≤
      ∑ j ∈ Finset.range p, oddReachP p (p ^ k) (r + j * p ^ (k - 1)) N := by
  classical
  rw [oddReachP_tuple_union hp3 k r N hk hr]
  have hp_pos : 0 < p := by omega
  have hpow : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  set M1 := p ^ (k - 1)
  have hM1_pos : 0 < M1 := Nat.pow_pos hp_pos
  unfold evenReachP
  set Eset := (Finset.Icc 1 (p * N + 1)).filter
    (fun m => m % 2 = 0 ∧ m % p ^ k = p * r + 1 ∧ ReachesOneP p m)
  set St := (Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ n % M1 = r ∧ ReachesOneP p n)
  refine Finset.card_le_card_of_injOn (fun m => (m - 1) / p) ?_ ?_
  · intro m hm
    simp only [Finset.mem_coe, Eset, St, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    rcases hm with ⟨⟨hm1, hmN⟩, hm2, hmp, hR⟩
    have hm_modp : m % p = 1 := by
      have h1 : (m % p ^ k) % p = m % p := by rw [hpow]; exact Nat.mod_mul_right_mod m p M1
      rw [← h1, hmp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hm_ge : p + 1 ≤ m := by
      have hdiv := Nat.div_add_mod m p
      rw [hm_modp] at hdiv
      have hq : 1 ≤ m / p := by
        by_cases h0 : m / p = 0
        · rw [h0, mul_zero, zero_add] at hdiv; omega
        · exact Nat.pos_of_ne_zero h0
      have hmul : p * 1 ≤ p * (m / p) := Nat.mul_le_mul_left p hq
      omega
    have hm_sub_mod : (m - 1) % p = 0 := by
      have hdiv := Nat.div_add_mod m p
      rw [hm_modp] at hdiv
      have hsub : m - 1 = p * (m / p) := by omega
      rw [hsub, Nat.mul_mod_right]
    have hm_eq : p * ((m - 1) / p) + 1 = m := by
      have := Nat.div_add_mod (m - 1) p
      rw [hm_sub_mod, add_zero] at this
      omega
    have hq_ge1 : 1 ≤ (m - 1) / p := by nlinarith
    have hq_leN : (m - 1) / p ≤ N := by nlinarith
    have hodd : ((m - 1) / p) % 2 = 1 := by
      have hmod2 := congrArg (· % 2) hm_eq
      rw [Nat.add_mod, Nat.mul_mod, hp_odd, one_mul, hm2] at hmod2
      omega
    have hmod : ((m - 1) / p) % M1 = r := by
      have h1 : p * ((m - 1) / p) % (p * M1) = p * (((m - 1) / p) % M1) :=
        Nat.mul_mod_mul_left p ((m - 1) / p) M1
      have h2 : (m - 1) % p ^ k = p * r := by
        have hlt : p * r + 1 < p ^ k := by rw [hpow]; nlinarith
        have hd := Nat.div_add_mod m (p ^ k)
        rw [hmp] at hd
        have hrew : m - 1 = p ^ k * (m / p ^ k) + p * r := by omega
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [← hpow, show p * ((m - 1) / p) = m - 1 by omega, h2] at h1
      exact Nat.eq_of_mul_eq_mul_left hp_pos h1.symm
    refine ⟨⟨hq_ge1, hq_leN⟩, hodd, hmod, ?_⟩
    rw [← hm_eq] at hR
    exact reachesOneP_of_odd_img hodd hR
  · intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_coe, Eset, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
    have hm1_modp : m₁ % p = 1 := by
      have h1 := Nat.mod_mul_right_mod m₁ p M1
      rw [← hpow, hm₁.2.2.1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h1; exact h1.symm
    have hm2_modp : m₂ % p = 1 := by
      have h1 := Nat.mod_mul_right_mod m₂ p M1
      rw [← hpow, hm₂.2.2.1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h1; exact h1.symm
    have he1 : p * ((m₁ - 1) / p) + 1 = m₁ := by
      have hdiv := Nat.div_add_mod m₁ p; rw [hm1_modp] at hdiv
      have hsub : m₁ - 1 = p * (m₁ / p) := by omega
      rw [hsub, Nat.mul_div_cancel_left _ hp_pos]; omega
    have he2 : p * ((m₂ - 1) / p) + 1 = m₂ := by
      have hdiv := Nat.div_add_mod m₂ p; rw [hm2_modp] at hdiv
      have hsub : m₂ - 1 = p * (m₂ / p) := by omega
      rw [hsub, Nat.mul_div_cancel_left _ hp_pos]; omega
    dsimp only at heq
    rw [← he1, ← he2, heq]

/-- **Exact `p^k` Odd-`p`-Tuple Equality on `p n + 1`:**
whenever `p + 1` reaches `1` under `stepP p` (e.g. `p = 3, 5, 7`), the inequality in
`krasikovP_odd_tuple_sum_le` is an exact equality for every `k ≥ 1`, `r < p^(k-1)`, and `N`. -/
theorem krasikovP_odd_tuple_sum_eq {p : ℕ} (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    (h1_cyc : ReachesOneP p (p + 1)) (k r N : ℕ) (hk : 1 ≤ k) (hr : r < p ^ (k - 1)) :
    evenReachP p (p ^ k) (p * r + 1) (p * N + 1) =
      ∑ j ∈ Finset.range p, oddReachP p (p ^ k) (r + j * p ^ (k - 1)) N := by
  classical
  apply le_antisymm (krasikovP_odd_tuple_sum_le hp3 hp_odd k r N hk hr)
  rw [oddReachP_tuple_union hp3 k r N hk hr]
  have hp_pos : 0 < p := by omega
  have hpow : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  set M1 := p ^ (k - 1)
  unfold evenReachP
  refine Finset.card_le_card_of_injOn (fun n => p * n + 1) ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    rcases hn with ⟨⟨hn1, hnN⟩, ho, hmod, hR⟩
    have hm_even : (p * n + 1) % 2 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hp_odd, ho]
    have hmp : (p * n + 1) % p ^ k = p * r + 1 := by
      have hd := Nat.div_add_mod n M1
      rw [hmod] at hd
      have hrew : p * n + 1 = p ^ k * (n / M1) + (p * r + 1) := by rw [hpow]; nlinarith
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [hpow]; nlinarith)]
    have hR' : ReachesOneP p (p * n + 1) := by
      by_cases hne : n = 1
      · subst hne; simpa using h1_cyc
      · exact (reachesOneP_odd_iff_of_ne_one ho hne).mpr hR
    exact ⟨⟨by nlinarith, by nlinarith⟩, hm_even, hmp, hR'⟩
  · intro n₁ _ n₂ _ heq
    dsimp only at heq
    exact Nat.eq_of_mul_eq_mul_left hp_pos (by omega)

private theorem krasikovP_dual_weighted_ineq {p : ℕ} (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    (k : ℕ) (hk : 2 ≤ k) (Q : ℕ → ℕ) (N : ℕ) :
    (∑ a ∈ nonMultPSet p k, dualMP p k Q a * allReachP p (p ^ k) a ((p * N + 1) / 2)) +
    (∑ a ∈ nonMultPSet p k, Q ((2 * a) % p ^ k) * allReachP p (p ^ k) a (N / 2)) ≤
    ∑ a ∈ nonMultPSet p k, Q a * allReachP p (p ^ k) a N := by
  have hp_pos : 0 < p := by omega
  set M := p ^ k
  set M1 := p ^ (k - 1)
  have hpow : M = p * M1 := by
    dsimp only [M, M1]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hM1_pos : 0 < M1 := Nat.pow_pos hp_pos
  have hpow2 : M1 = p * p ^ (k - 2) := by
    dsimp only [M1]; conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have heven :
      ∑ a ∈ nonMultPSet p k, Q ((2 * a) % M) * allReachP p M a (N / 2) =
        ∑ b ∈ nonMultPSet p k, Q b * evenReachP p M b N := by
    refine Finset.sum_bij (fun a _ => (2 * a) % M) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range] at ha ⊢
      exact ⟨Nat.mod_lt _ (Nat.pow_pos hp_pos),
        two_mul_mod_ne_zero_of_odd hp_odd (by omega) ha.2⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      have h := congrArg (fun z => (inv2StepP p k * z) % M) heq
      rw [inv2StepP_mul_two_mod hp_odd, inv2StepP_mul_two_mod hp_odd,
        Nat.mod_eq_of_lt ha₁.1, Nat.mod_eq_of_lt ha₂.1] at h
      exact h
    · intro b hb
      simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range] at hb
      set a := (inv2StepP p k * b) % M
      have h2a : (2 * a) % M = b := by
        dsimp only [a]; rw [two_mul_inv2StepP_mod hp_odd, Nat.mod_eq_of_lt hb.1]
      have ha_mem : a ∈ nonMultPSet p k := by
        simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt _ (Nat.pow_pos hp_pos),
          inv2_mul_mod_ne_zero_of_odd hp_odd (by omega) hb.2⟩
      exact ⟨a, ha_mem, h2a⟩
    · intro a ha
      simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range] at ha
      rw [krasikovP_even_doubling_eq hp_odd k a N ha.1]
  have hodd :
      ∑ a ∈ nonMultPSet p k, dualMP p k Q a * allReachP p M a ((p * N + 1) / 2) ≤
        ∑ b ∈ nonMultPSet p k, Q b * oddReachP p M b N := by
    set Sact := (nonMultPSet p k).filter
      (fun a => ((2 * a) % M) % p = 1 ∧ (((2 * a) % M - 1) / p) % p ≠ 0)
    have hfilt :
        ∑ a ∈ nonMultPSet p k, dualMP p k Q a * allReachP p M a ((p * N + 1) / 2) =
          ∑ a ∈ Sact, dualMinP p k Q (((2 * a) % M - 1) / p) * allReachP p M a ((p * N + 1) / 2) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ => ?_
      unfold dualMP; dsimp only [M]; split_ifs <;> simp
    rw [hfilt]
    have hbij :
        ∑ a ∈ Sact, dualMinP p k Q (((2 * a) % M - 1) / p) * allReachP p M a ((p * N + 1) / 2) ≤
          ∑ r ∈ nonMultPSet p (k - 1), dualMinP p k Q r *
            (∑ j ∈ Finset.range p, oddReachP p M (r + j * M1) N) := by
      have hstep1 :
          ∑ a ∈ Sact, dualMinP p k Q (((2 * a) % M - 1) / p) * allReachP p M a ((p * N + 1) / 2) ≤
          ∑ a ∈ Sact, dualMinP p k Q (((2 * a) % M - 1) / p) *
            (∑ j ∈ Finset.range p, oddReachP p M ((((2 * a) % M - 1) / p) + j * M1) N) := by
        apply Finset.sum_le_sum; intro a ha
        simp only [Sact, nonMultPSet, Finset.mem_filter, Finset.mem_range] at ha
        set r := ((2 * a) % M - 1) / p
        have hpr : p * r + 1 = (2 * a) % M := by
          have hd := Nat.div_add_mod ((2 * a) % M) p
          rw [ha.2.1] at hd
          have hsub : (2 * a) % M - 1 = p * ((2 * a) % M / p) := by omega
          dsimp only [r]; rw [hsub, Nat.mul_div_cancel_left _ hp_pos]; omega
        have hrlt : r < M1 := by
          have : (2 * a) % M < p * M1 := by rw [← hpow]; exact Nat.mod_lt _ (Nat.pow_pos hp_pos)
          nlinarith
        have h1 := krasikovP_even_doubling_eq hp_odd k a (p * N + 1) ha.1.1
        rw [← hpr] at h1
        have h2 := krasikovP_odd_tuple_sum_le hp3 hp_odd k r N (by omega) hrlt
        rw [← h1]
        exact Nat.mul_le_mul_left _ h2
      refine le_trans hstep1 (le_of_eq ?_)
      refine Finset.sum_bij (fun a _ => ((2 * a) % M - 1) / p) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Sact, nonMultPSet, Finset.mem_filter, Finset.mem_range] at ha ⊢
        have hlt : (2 * a) % M < p * M1 := by rw [← hpow]; exact Nat.mod_lt _ (Nat.pow_pos hp_pos)
        exact ⟨Nat.div_lt_of_lt_mul (by dsimp only [M1] at hlt; omega), ha.2.2⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Sact, nonMultPSet, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
        have hpr1 : p * (((2 * a₁) % M - 1) / p) + 1 = (2 * a₁) % M := by
          have hd := Nat.div_add_mod ((2 * a₁) % M) p; rw [ha₁.2.1] at hd
          have hsub : (2 * a₁) % M - 1 = p * ((2 * a₁) % M / p) := by omega
          rw [hsub, Nat.mul_div_cancel_left _ hp_pos]; omega
        have hpr2 : p * (((2 * a₂) % M - 1) / p) + 1 = (2 * a₂) % M := by
          have hd := Nat.div_add_mod ((2 * a₂) % M) p; rw [ha₂.2.1] at hd
          have hsub : (2 * a₂) % M - 1 = p * ((2 * a₂) % M / p) := by omega
          rw [hsub, Nat.mul_div_cancel_left _ hp_pos]; omega
        have hta : (2 * a₁) % M = (2 * a₂) % M := by rw [← hpr1, ← hpr2, heq]
        have h := congrArg (fun z => (inv2StepP p k * z) % M) hta
        rw [inv2StepP_mul_two_mod hp_odd, inv2StepP_mul_two_mod hp_odd,
          Nat.mod_eq_of_lt ha₁.1.1, Nat.mod_eq_of_lt ha₂.1.1] at h
        exact h
      · intro r hr
        simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range] at hr
        set a := (inv2StepP p k * (p * r + 1)) % M
        have hr_M1 : r < M1 := hr.1
        have hpr_lt : p * r + 1 < M := by rw [hpow]; nlinarith
        have h2a : (2 * a) % M = p * r + 1 := by
          dsimp only [a]; rw [two_mul_inv2StepP_mod hp_odd, Nat.mod_eq_of_lt hpr_lt]
        have hpr_modp : (p * r + 1) % p = 1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have ha_mem : a ∈ Sact := by
          simp only [Sact, nonMultPSet, Finset.mem_filter, Finset.mem_range]
          refine ⟨⟨Nat.mod_lt _ (Nat.pow_pos hp_pos), ?_⟩, ?_, ?_⟩
          · exact inv2_mul_mod_ne_zero_of_odd hp_odd (by omega) (by omega)
          · rw [h2a]; exact hpr_modp
          · rw [h2a, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hp_pos]; exact hr.2
        exact ⟨a, ha_mem, by rw [h2a, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hp_pos]⟩
      · intro _ _; rfl
    refine le_trans hbij ?_
    have hle_sum :
        ∑ r ∈ nonMultPSet p (k - 1), dualMinP p k Q r * (∑ j ∈ Finset.range p, oddReachP p M (r + j * M1) N) ≤
        ∑ r ∈ nonMultPSet p (k - 1), ∑ j ∈ Finset.range p, Q (r + j * M1) * oddReachP p M (r + j * M1) N := by
      apply Finset.sum_le_sum; intro r _
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j hj
      exact Nat.mul_le_mul_right _ (dualMinP_le (by omega) Q r (Finset.mem_range.mp hj))
    refine le_trans hle_sum (le_of_eq ?_)
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun x _ => x.1 + x.2 * M1) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_product, nonMultPSet, Finset.mem_filter, Finset.mem_range] at hx ⊢
      refine ⟨by dsimp only [M, M1] at hpow ⊢; rw [hpow]; nlinarith, ?_⟩
      rw [hpow2, show x.1 + x.2 * (p * p ^ (k - 2)) = x.1 + p * (x.2 * p ^ (k - 2)) by ring,
        Nat.add_mul_mod_self_left]; exact hx.1.2
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_product, nonMultPSet, Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
      have h1 : x₁.1 = x₂.1 := by
        have := congrArg (· % M1) heq
        rw [mul_comm x₁.2 M1, mul_comm x₂.2 M1, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hx₁.1.1, Nat.mod_eq_of_lt hx₂.1.1] at this
        exact this
      exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_right hM1_pos (by linarith))
    · intro b hb
      simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range] at hb
      refine ⟨(b % M1, b / M1), ?_, by have := Nat.div_add_mod b M1; linarith⟩
      simp only [Finset.mem_product, nonMultPSet, Finset.mem_filter, Finset.mem_range]
      have hm : (b % M1) % p = b % p := by rw [hpow2]; exact Nat.mod_mul_right_mod _ _ _
      have hltp : b < M1 * p := by rw [mul_comm, ← hpow]; exact hb.1
      exact ⟨⟨Nat.mod_lt _ hM1_pos, by omega⟩, Nat.div_lt_of_lt_mul hltp⟩
    · intro _ _; rfl
  have hall_eq :
      ∑ b ∈ nonMultPSet p k, Q b * allReachP p M b N =
        (∑ b ∈ nonMultPSet p k, Q b * oddReachP p M b N) + (∑ b ∈ nonMultPSet p k, Q b * evenReachP p M b N) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_; unfold allReachP; ring
  rw [hall_eq, heven]; omega

private theorem abel_sum_monotoneP (N : ℕ) (W : ℕ → ℝ) (F : ℕ → ℝ) (hF0 : F 0 = 0)
    (f : ℕ → ℕ) (g : ℕ → ℕ)
    (hf_le : ∀ x ∈ Finset.Icc 1 N, f x ≤ f N)
    (hg : ∀ u ∈ Finset.Icc 1 (f N), 1 ≤ g u ∧ g u ≤ N ∧ ∀ x ∈ Finset.Icc 1 N, u ≤ f x ↔ g u ≤ x) :
    ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * F (f x) =
      (∑ u ∈ Finset.Icc 1 (f N), (F u - F (u - 1)) * W (g u)) - W (N + 1) * F (f N) := by
  have hF_tele : ∀ m : ℕ, F m = ∑ u ∈ Finset.Icc 1 m, (F u - F (u - 1)) := by
    intro m
    induction m with
    | zero => simp [hF0]
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnm, Nat.add_sub_cancel, ← ih]; ring
  have hW_tele : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      ∑ x ∈ Finset.Icc a b, (W x - W (x + 1)) = W a - W (b + 1) := by
    intro a b ha hab
    induction b with
    | zero => omega
    | succ n ih =>
      by_cases hle : a ≤ n
      · have hIcc : Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : n + 1 ∉ Finset.Icc a n := by simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnm, ih hle]; ring
      · have heq : a = n + 1 := by omega
        subst heq; simp
  have h1 :
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * F (f x) =
        ∑ x ∈ Finset.Icc 1 N, ∑ u ∈ Finset.Icc 1 (f N),
          if u ≤ f x then (W x - W (x + 1)) * (F u - F (u - 1)) else 0 := by
    apply Finset.sum_congr rfl; intro x hx
    rw [hF_tele (f x), Finset.mul_sum]
    have hsub : Finset.Icc 1 (f x) = (Finset.Icc 1 (f N)).filter (fun u => u ≤ f x) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_filter]
      have := hf_le x hx; omega
    rw [hsub, Finset.sum_filter]
  rw [h1, Finset.sum_comm]
  have h2 :
      ∑ u ∈ Finset.Icc 1 (f N), ∑ x ∈ Finset.Icc 1 N,
        (if u ≤ f x then (W x - W (x + 1)) * (F u - F (u - 1)) else 0) =
      ∑ u ∈ Finset.Icc 1 (f N), (F u - F (u - 1)) * (W (g u) - W (N + 1)) := by
    apply Finset.sum_congr rfl; intro u hu
    rcases hg u hu with ⟨hg1, hgN, hgiff⟩
    have hfilt :
        ∑ x ∈ Finset.Icc 1 N, (if u ≤ f x then (W x - W (x + 1)) * (F u - F (u - 1)) else 0) =
        ∑ x ∈ Finset.Icc (g u) N, (W x - W (x + 1)) * (F u - F (u - 1)) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hx, hle⟩; exact ⟨(hgiff x (Finset.mem_Icc.mpr hx)).mp hle, hx.2⟩
      · rintro ⟨hgx, hxN⟩
        have hx : x ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hxN⟩
        exact ⟨⟨by omega, hxN⟩, (hgiff x hx).mpr hgx⟩
    rw [hfilt, ← Finset.sum_mul, hW_tele (g u) N hg1 hgN]; ring
  rw [h2]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hF_tele (f N)]
  ring

private theorem rpow_lower_AP {p A D pe qe : ℕ} (hp : 0 < p) (hq : 0 < qe) (hD : 0 < D)
    (hA : A ^ qe * 2 ^ pe ≤ D ^ qe * p ^ pe) :
    (A : ℝ) / (D : ℝ) ≤ ((p : ℝ) / 2) ^ ((pe : ℝ) / (qe : ℝ)) := by
  have hqR : (0 : ℝ) < qe := by exact_mod_cast hq
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
  rw [div_pow, ← Real.rpow_natCast (((p : ℝ) / 2) ^ ((pe : ℝ) / (qe : ℝ))) qe,
    ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (ne_of_gt hqR),
    Real.rpow_natCast, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hAR : (A : ℝ) ^ qe * (2 : ℝ) ^ pe ≤ (D : ℝ) ^ qe * (p : ℝ) ^ pe := by exact_mod_cast hA
  linarith

private theorem rpow_lower_BP {B D pe qe : ℕ} (hq : 0 < qe) (hD : 0 < D)
    (hB : B ^ qe * 2 ^ pe ≤ D ^ qe) :
    (B : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-((pe : ℝ) / (qe : ℝ))) := by
  have hqR : (0 : ℝ) < qe := by exact_mod_cast hq
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
  rw [div_pow, inv_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((pe : ℝ) / (qe : ℝ))) qe,
    ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (ne_of_gt hqR),
    Real.rpow_natCast, div_le_iff₀ (by positivity), inv_eq_one_div,
    one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  have hBR : (B : ℝ) ^ qe * (2 : ℝ) ^ pe ≤ (D : ℝ) ^ qe := by exact_mod_cast hB
  exact hBR

private theorem rpow_upper_AP {p A D pe qe : ℕ} (hp : 0 < p) (hq : 0 < qe) (hD : 0 < D)
    (hA : D ^ qe * p ^ pe ≤ A ^ qe * 2 ^ pe) :
    ((p : ℝ) / 2) ^ ((pe : ℝ) / (qe : ℝ)) ≤ (A : ℝ) / (D : ℝ) := by
  have hqR : (0 : ℝ) < qe := by exact_mod_cast hq
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
  rw [div_pow, ← Real.rpow_natCast (((p : ℝ) / 2) ^ ((pe : ℝ) / (qe : ℝ))) qe,
    ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (ne_of_gt hqR),
    Real.rpow_natCast, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hAR : (D : ℝ) ^ qe * (p : ℝ) ^ pe ≤ (A : ℝ) ^ qe * (2 : ℝ) ^ pe := by exact_mod_cast hA
  linarith

private theorem rpow_upper_BP {B D pe qe : ℕ} (hq : 0 < qe) (hD : 0 < D)
    (hB : D ^ qe ≤ B ^ qe * 2 ^ pe) :
    (2 : ℝ) ^ (-((pe : ℝ) / (qe : ℝ))) ≤ (B : ℝ) / (D : ℝ) := by
  have hqR : (0 : ℝ) < qe := by exact_mod_cast hq
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
  rw [div_pow, inv_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((pe : ℝ) / (qe : ℝ))) qe,
    ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (ne_of_gt hqR),
    Real.rpow_natCast, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hBR : (D : ℝ) ^ qe ≤ (B : ℝ) ^ qe * (2 : ℝ) ^ pe := by exact_mod_cast hB
  exact hBR

/-- **Zero-Floor-Loss General `p n + 1` Abel Soundness Theorem:**
for EVERY odd `p ≥ 3` and EVERY level `k ≥ 2`, any verified integer `p^k` dual certificate at rational
exponent `pe / qe > 0` yields an explicit power-law lower bound
`nonMultPReachCount p k N ≥ c · N^(pe / qe)` for ALL `N ≥ 2`, with zero floor loss because the
Galois inverse `g(u) = (2 * u + p - 2) / p` satisfies `g(u) = (2 * u - 1) / p < (2 / p) * u` on
every active class `(2 * u) % p = 1`. -/
theorem krasikovP_power_lower_bound_of_dual_cert
    {p k pe qe D A B E Qmax : ℕ} {Q : ℕ → ℕ}
    (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1) (hk : 2 ≤ k)
    (hpe : 0 < pe) (hqe : 0 < qe) (hD : 0 < D) (hE : 0 < E) (hQmax : 0 < Qmax)
    (hA : A ^ qe * 2 ^ pe ≤ D ^ qe * p ^ pe)
    (hB : B ^ qe * 2 ^ pe ≤ D ^ qe)
    (hQ_le : ∀ a ∈ nonMultPSet p k, Q a ≤ Qmax)
    (hdual : ∀ a ∈ nonMultPSet p k, D * Q a + E ≤ A * dualMP p k Q a + B * Q ((2 * a) % p ^ k)) :
    ∀ N : ℕ, 2 ≤ N →
      ((E : ℝ) / ((D : ℝ) * (Qmax : ℝ) * (2 : ℝ) ^ ((pe : ℝ) / (qe : ℝ)))) *
        (N : ℝ) ^ ((pe : ℝ) / (qe : ℝ)) ≤
      (nonMultPReachCount p k N : ℝ) := by
  intro N hN2
  have hp_pos : 0 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp_pos
  set M := p ^ k
  set α : ℝ := (pe : ℝ) / (qe : ℝ)
  have hα_pos : 0 < α := by positivity
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have hQmaxR : (0 : ℝ) < Qmax := by exact_mod_cast hQmax
  have hA_real : (A : ℝ) / (D : ℝ) ≤ ((p : ℝ) / 2) ^ α := rpow_lower_AP hp_pos hqe hD hA
  have hB_real : (B : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-α) := rpow_lower_BP hqe hD hB
  set W : ℕ → ℝ := fun n => (n : ℝ) ^ (-α)
  have hW_anti : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → W n ≤ W m := by
    intro m n hm hmn
    unfold W
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hnR : (0 : ℝ) < n := by exact_mod_cast (le_trans hm hmn)
    rw [Real.rpow_neg (le_of_lt hmR), Real.rpow_neg (le_of_lt hnR)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (le_of_lt hmR) (by exact_mod_cast hmn) (le_of_lt hα_pos))
  have hW_step :
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) *
        ((∑ a ∈ nonMultPSet p k, (dualMP p k Q a : ℝ) * (allReachP p M a ((p * x + 1) / 2) : ℝ)) +
         (∑ a ∈ nonMultPSet p k, (Q ((2 * a) % M) : ℝ) * (allReachP p M a (x / 2) : ℝ))) ≤
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) *
        (∑ a ∈ nonMultPSet p k, (Q a : ℝ) * (allReachP p M a x : ℝ)) := by
    apply Finset.sum_le_sum; intro x hx
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
    have hnn : 0 ≤ W x - W (x + 1) := sub_nonneg.mpr (hW_anti hx1 (Nat.le_succ x))
    have hineq :
        (∑ a ∈ nonMultPSet p k, (dualMP p k Q a : ℝ) * (allReachP p M a ((p * x + 1) / 2) : ℝ)) +
        (∑ a ∈ nonMultPSet p k, (Q ((2 * a) % M) : ℝ) * (allReachP p M a (x / 2) : ℝ)) ≤
        ∑ a ∈ nonMultPSet p k, (Q a : ℝ) * (allReachP p M a x : ℝ) := by
      exact_mod_cast krasikovP_dual_weighted_ineq hp3 hp_odd k hk Q x
    exact mul_le_mul_of_nonneg_left hineq hnn
  have hgalois : ∀ u x : ℕ, 1 ≤ u → (u ≤ (p * x + 1) / 2 ↔ (2 * u + p - 2) / p ≤ x) := by
    intro u x hu1
    have h1 : u ≤ (p * x + 1) / 2 ↔ 2 * u ≤ p * x + 1 := by
      rw [Nat.le_div_iff_mul_le (by decide)]; constructor <;> intro h <;> omega
    have h2 : (2 * u + p - 2) / p ≤ x ↔ 2 * u + p - 2 < p * (x + 1) := by
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp_pos, mul_comm x.succ p]
    rw [h1, h2]
    have hexp : p * (x + 1) = p * x + p := by ring
    rw [hexp]; omega
  have habel_1 : ∀ a ∈ nonMultPSet p k,
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * (allReachP p M a ((p * x + 1) / 2) : ℝ) =
        (∑ u ∈ Finset.Icc 1 ((p * N + 1) / 2),
          ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W ((2 * u + p - 2) / p)) -
        W (N + 1) * (allReachP p M a ((p * N + 1) / 2) : ℝ) := by
    intro a _
    refine abel_sum_monotoneP N W (fun m => (allReachP p M a m : ℝ))
      (by simp [allReachP_zero]) (fun x => (p * x + 1) / 2) (fun u => (2 * u + p - 2) / p) ?_ ?_
    · intro x hx; have hxN := (Finset.mem_Icc.mp hx).2
      exact Nat.div_le_div_right (by nlinarith)
    · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨hu1, huN⟩
      refine ⟨?_, (hgalois u N hu1).mp huN, fun x _ => hgalois u x hu1⟩
      rw [Nat.le_div_iff_mul_le hp_pos]; omega
  have habel_2 : ∀ a ∈ nonMultPSet p k,
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * (allReachP p M a (x / 2) : ℝ) =
        (∑ u ∈ Finset.Icc 1 (N / 2),
          ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W (2 * u)) -
        W (N + 1) * (allReachP p M a (N / 2) : ℝ) := by
    intro a _
    refine abel_sum_monotoneP N W (fun m => (allReachP p M a m : ℝ))
      (by simp [allReachP_zero]) (fun x => x / 2) (fun u => 2 * u) ?_ ?_
    · intro x hx; have := (Finset.mem_Icc.mp hx).2; omega
    · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨hu1, huN⟩
      exact ⟨by omega, by omega, fun x _ => by omega⟩
  have habel_0 : ∀ a ∈ nonMultPSet p k,
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * (allReachP p M a x : ℝ) =
        (∑ u ∈ Finset.Icc 1 N,
          ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W u) -
        W (N + 1) * (allReachP p M a N : ℝ) := by
    intro a _
    refine abel_sum_monotoneP N W (fun m => (allReachP p M a m : ℝ))
      (by simp [allReachP_zero]) (fun x => x) (fun u => u)
      (fun _ hx => (Finset.mem_Icc.mp hx).2)
      (fun u hu => let ⟨h1, h2⟩ := Finset.mem_Icc.mp hu; ⟨h1, h2, fun _ _ => Iff.rfl⟩)
  have hLHS_rw :
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) *
        ((∑ a ∈ nonMultPSet p k, (dualMP p k Q a : ℝ) * (allReachP p M a ((p * x + 1) / 2) : ℝ)) +
         (∑ a ∈ nonMultPSet p k, (Q ((2 * a) % M) : ℝ) * (allReachP p M a (x / 2) : ℝ))) =
      (∑ a ∈ nonMultPSet p k, (dualMP p k Q a : ℝ) *
        ∑ u ∈ Finset.Icc 1 ((p * N + 1) / 2),
          ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W ((2 * u + p - 2) / p)) +
      (∑ a ∈ nonMultPSet p k, (Q ((2 * a) % M) : ℝ) *
        ∑ u ∈ Finset.Icc 1 (N / 2),
          ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W (2 * u)) -
      W (N + 1) *
        ((∑ a ∈ nonMultPSet p k, (dualMP p k Q a : ℝ) * (allReachP p M a ((p * N + 1) / 2) : ℝ)) +
         (∑ a ∈ nonMultPSet p k, (Q ((2 * a) % M) : ℝ) * (allReachP p M a (N / 2) : ℝ))) := by
    have hsplit :
        ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) *
          ((∑ a ∈ nonMultPSet p k, (dualMP p k Q a : ℝ) * (allReachP p M a ((p * x + 1) / 2) : ℝ)) +
           (∑ a ∈ nonMultPSet p k, (Q ((2 * a) % M) : ℝ) * (allReachP p M a (x / 2) : ℝ))) =
        (∑ a ∈ nonMultPSet p k, (dualMP p k Q a : ℝ) *
          ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * (allReachP p M a ((p * x + 1) / 2) : ℝ)) +
        (∑ a ∈ nonMultPSet p k, (Q ((2 * a) % M) : ℝ) *
          ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * (allReachP p M a (x / 2) : ℝ)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]
    have h1 := Finset.sum_congr rfl (fun a ha => congrArg ((dualMP p k Q a : ℝ) * ·) (habel_1 a ha))
    have h2 := Finset.sum_congr rfl (fun a ha => congrArg ((Q ((2 * a) % M) : ℝ) * ·) (habel_2 a ha))
    rw [h1, h2]; simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have ha1 : ∑ a ∈ nonMultPSet p k, (dualMP p k Q a : ℝ) * (W (N + 1) * (allReachP p M a ((p * N + 1) / 2) : ℝ)) =
        W (N + 1) * ∑ a ∈ nonMultPSet p k, (dualMP p k Q a : ℝ) * (allReachP p M a ((p * N + 1) / 2) : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have ha2 : ∑ a ∈ nonMultPSet p k, (Q ((2 * a) % M) : ℝ) * (W (N + 1) * (allReachP p M a (N / 2) : ℝ)) =
        W (N + 1) * ∑ a ∈ nonMultPSet p k, (Q ((2 * a) % M) : ℝ) * (allReachP p M a (N / 2) : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [ha1, ha2]; ring
  have hRHS_rw :
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) *
        (∑ a ∈ nonMultPSet p k, (Q a : ℝ) * (allReachP p M a x : ℝ)) =
      (∑ a ∈ nonMultPSet p k, (Q a : ℝ) *
        ∑ u ∈ Finset.Icc 1 N, ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W u) -
      W (N + 1) * (∑ a ∈ nonMultPSet p k, (Q a : ℝ) * (allReachP p M a N : ℝ)) := by
    have hsplit :
        ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) *
          (∑ a ∈ nonMultPSet p k, (Q a : ℝ) * (allReachP p M a x : ℝ)) =
        ∑ a ∈ nonMultPSet p k, (Q a : ℝ) *
          ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * (allReachP p M a x : ℝ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]
    have h0 := Finset.sum_congr rfl (fun a ha => congrArg ((Q a : ℝ) * ·) (habel_0 a ha))
    rw [h0]; simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  have hbdry :
      W (N + 1) *
        ((∑ a ∈ nonMultPSet p k, (dualMP p k Q a : ℝ) * (allReachP p M a ((p * N + 1) / 2) : ℝ)) +
         (∑ a ∈ nonMultPSet p k, (Q ((2 * a) % M) : ℝ) * (allReachP p M a (N / 2) : ℝ))) ≤
      W (N + 1) * (∑ a ∈ nonMultPSet p k, (Q a : ℝ) * (allReachP p M a N : ℝ)) := by
    have hWnn : 0 ≤ W (N + 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hineqN :
        (∑ a ∈ nonMultPSet p k, (dualMP p k Q a : ℝ) * (allReachP p M a ((p * N + 1) / 2) : ℝ)) +
        (∑ a ∈ nonMultPSet p k, (Q ((2 * a) % M) : ℝ) * (allReachP p M a (N / 2) : ℝ)) ≤
        ∑ a ∈ nonMultPSet p k, (Q a : ℝ) * (allReachP p M a N : ℝ) := by
      exact_mod_cast krasikovP_dual_weighted_ineq hp3 hp_odd k hk Q N
    exact mul_le_mul_of_nonneg_left hineqN hWnn
  have hdrop :
      ∑ a ∈ nonMultPSet p k, (dualMP p k Q a : ℝ) *
        ∑ u ∈ Finset.Icc 1 (N / 2),
          ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W ((2 * u + p - 2) / p) ≤
      ∑ a ∈ nonMultPSet p k, (dualMP p k Q a : ℝ) *
        ∑ u ∈ Finset.Icc 1 ((p * N + 1) / 2),
          ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W ((2 * u + p - 2) / p) := by
    apply Finset.sum_le_sum; intro a _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨h1, le_trans h2 (Nat.div_le_div_right (by nlinarith))⟩
    · intro u _ _; exact mul_nonneg (allReachP_diff_nonneg p M a u) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsplit_RHS : ∀ a ∈ nonMultPSet p k,
      ∑ u ∈ Finset.Icc 1 N, ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W u =
        (∑ u ∈ Finset.Icc 1 (N / 2), ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W u) +
        (∑ u ∈ Finset.Icc (N / 2 + 1) N, ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W u) := by
    intro a _
    have hu : Finset.Icc 1 (N / 2) ∪ Finset.Icc (N / 2 + 1) N = Finset.Icc 1 N := by
      ext u; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hd : Disjoint (Finset.Icc 1 (N / 2)) (Finset.Icc (N / 2 + 1) N) := by
      rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [← hu, Finset.sum_union hd]
  have hbracket : ∀ a ∈ nonMultPSet p k, ∀ u ∈ Finset.Icc 1 (N / 2),
      ((E : ℝ) / (D : ℝ)) * (((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W u) ≤
      ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) *
        ((dualMP p k Q a : ℝ) * W ((2 * u + p - 2) / p) + (Q ((2 * a) % M) : ℝ) * W (2 * u) - (Q a : ℝ) * W u) := by
    intro a ha u hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    rw [allReachP_succ_sub p M a u hu1]
    split_ifs with hcond
    · rw [one_mul, one_mul]
      have huR : (0 : ℝ) < u := by exact_mod_cast hu1
      have hW_pos : 0 < W u := Real.rpow_pos_of_pos huR _
      have hB_W : ((B : ℝ) / (D : ℝ)) * W u ≤ W (2 * u) := by
        have h2u : W (2 * u) = (2 : ℝ) ^ (-α) * W u := by
          unfold W; push_cast; rw [Real.mul_rpow (by norm_num) (le_of_lt huR)]
        rw [h2u]; exact mul_le_mul_of_nonneg_right hB_real (le_of_lt hW_pos)
      have hA_W : (dualMP p k Q a : ℝ) * (((A : ℝ) / (D : ℝ)) * W u) ≤
          (dualMP p k Q a : ℝ) * W ((2 * u + p - 2) / p) := by
        by_cases hact : ((2 * a) % M) % p = 1 ∧ (((2 * a) % M - 1) / p) % p ≠ 0
        · have hu_modp : (2 * u) % p = 1 := by
            have hpow : M = p * p ^ (k - 1) := by
              dsimp only [M]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
            have hm1 : (u % M) % p = u % p := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
            have hm2 : ((2 * a) % M) % p = (2 * a) % p := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
            rw [hcond.1] at hm1
            rw [Nat.mul_mod, ← hm1, ← Nat.mul_mod, ← hm2]; exact hact.1
          have hdiv_eq : (2 * u + p - 2) / p = (2 * u) / p := by
            have hd := Nat.div_add_mod (2 * u) p
            rw [hu_modp] at hd
            set q := (2 * u) / p
            have hrew : 2 * u + p - 2 = (p - 1) + p * q := by rw [← hd]; omega
            rw [hrew, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt (by omega), zero_add]
          have hq_pos : 1 ≤ (2 * u + p - 2) / p := by
            rw [hdiv_eq]
            have hd := Nat.div_add_mod (2 * u) p
            rw [hu_modp] at hd
            by_cases h0 : (2 * u) / p = 0
            · rw [h0, mul_zero, zero_add] at hd; omega
            · exact Nat.pos_of_ne_zero h0
          have hq_le : p * ((2 * u + p - 2) / p) ≤ 2 * u := by
            rw [hdiv_eq]; exact Nat.mul_div_le (2 * u) p
          have hW_le : ((p : ℝ) / 2) ^ α * W u ≤ W ((2 * u + p - 2) / p) := by
            unfold W
            have hqR : (0 : ℝ) < ((2 * u + p - 2) / p : ℕ) := by exact_mod_cast hq_pos
            have hle_real : (((2 * u + p - 2) / p : ℕ) : ℝ) ≤ (2 : ℝ) / (p : ℝ) * (u : ℝ) := by
              have hR : (p : ℝ) * (((2 * u + p - 2) / p : ℕ) : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast hq_le
              rw [div_mul_eq_mul_div, le_div_iff₀ hpR]; linarith
            have hinv : ((2 : ℝ) / (p : ℝ) * (u : ℝ)) ^ (-α) ≤ (((2 * u + p - 2) / p : ℕ) : ℝ) ^ (-α) := by
              rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hqR)]
              exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (le_of_lt hqR) hle_real (le_of_lt hα_pos))
            have heq : ((p : ℝ) / 2) ^ α * (u : ℝ) ^ (-α) = ((2 : ℝ) / (p : ℝ) * (u : ℝ)) ^ (-α) := by
              rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 / p) (le_of_lt huR),
                Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 / p),
                Real.div_rpow (by norm_num) (le_of_lt hpR),
                Real.div_rpow (le_of_lt hpR) (by norm_num), inv_div]
            rw [heq]; exact hinv
          exact mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hA_real (le_of_lt hW_pos)) hW_le)
            (Nat.cast_nonneg _)
        · have h0 : dualMP p k Q a = 0 := by unfold dualMP; dsimp only [M] at hact; simp only [hact, ↓reduceIte]
          rw [h0]; simp
      have hdualR : (Q a : ℝ) + (E : ℝ) / (D : ℝ) ≤
          ((A : ℝ) / (D : ℝ)) * (dualMP p k Q a : ℝ) + ((B : ℝ) / (D : ℝ)) * (Q ((2 * a) % M) : ℝ) := by
        have hnat : (D : ℝ) * (Q a : ℝ) + (E : ℝ) ≤
            (A : ℝ) * (dualMP p k Q a : ℝ) + (B : ℝ) * (Q ((2 * a) % M) : ℝ) := by exact_mod_cast hdual a ha
        have h1 := (div_le_div_iff_of_pos_right hDR).mpr hnat
        have hL : ((D : ℝ) * (Q a : ℝ) + (E : ℝ)) / (D : ℝ) = (Q a : ℝ) + (E : ℝ) / (D : ℝ) := by
          have := ne_of_gt hDR; field_simp
        have hR : ((A : ℝ) * (dualMP p k Q a : ℝ) + (B : ℝ) * (Q ((2 * a) % M) : ℝ)) / (D : ℝ) =
            ((A : ℝ) / (D : ℝ)) * (dualMP p k Q a : ℝ) + ((B : ℝ) / (D : ℝ)) * (Q ((2 * a) % M) : ℝ) := by
          have := ne_of_gt hDR; field_simp
        linarith
      have hmulW := mul_le_mul_of_nonneg_right hdualR (le_of_lt hW_pos)
      have hBmul := mul_le_mul_of_nonneg_left hB_W (Nat.cast_nonneg (Q ((2 * a) % M)))
      linarith
    · simp
  have hbulk_ge :
      (E : ℝ) / (D : ℝ) ≤
        ∑ a ∈ nonMultPSet p k, ∑ u ∈ Finset.Icc 1 (N / 2),
          ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) *
            ((dualMP p k Q a : ℝ) * W ((2 * u + p - 2) / p) + (Q ((2 * a) % M) : ℝ) * W (2 * u) - (Q a : ℝ) * W u) := by
    have hsum_le := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun u hu => hbracket a ha u hu
    have h1lt : 1 < p ^ k := calc 1 < 3 ^ 2 := by decide
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
    have h1_mem_a : 1 ∈ nonMultPSet p k := by
      simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨h1lt, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
    have h1_mem_u : 1 ∈ Finset.Icc 1 (N / 2) := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
    have hterm1 : (E : ℝ) / (D : ℝ) =
        ((E : ℝ) / (D : ℝ)) * (((allReachP p M 1 1 : ℝ) - (allReachP p M 1 0 : ℝ)) * W 1) := by
      rw [allReachP_succ_sub p M 1 1 (le_refl 1)]
      have h1m : 1 % M = 1 := Nat.mod_eq_of_lt h1lt
      simp only [h1m, show ReachesOneP p 1 from ⟨0, rfl⟩, and_self, ↓reduceIte]; unfold W; simp
    have hnn : ∀ a ∈ nonMultPSet p k, ∀ u ∈ Finset.Icc 1 (N / 2),
        0 ≤ ((E : ℝ) / (D : ℝ)) * (((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W u) := fun a _ u _ =>
      mul_nonneg (by positivity) (mul_nonneg (allReachP_diff_nonneg p M a u) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hsingle_u :
        ((E : ℝ) / (D : ℝ)) * (((allReachP p M 1 1 : ℝ) - (allReachP p M 1 0 : ℝ)) * W 1) ≤
        ∑ u ∈ Finset.Icc 1 (N / 2),
          ((E : ℝ) / (D : ℝ)) * (((allReachP p M 1 u : ℝ) - (allReachP p M 1 (u - 1) : ℝ)) * W u) :=
      Finset.single_le_sum (f := fun u => ((E : ℝ) / (D : ℝ)) * (((allReachP p M 1 u : ℝ) - (allReachP p M 1 (u - 1) : ℝ)) * W u))
        (hnn 1 h1_mem_a) h1_mem_u
    have hsingle_a :
        (∑ u ∈ Finset.Icc 1 (N / 2),
          ((E : ℝ) / (D : ℝ)) * (((allReachP p M 1 u : ℝ) - (allReachP p M 1 (u - 1) : ℝ)) * W u)) ≤
        ∑ a ∈ nonMultPSet p k, ∑ u ∈ Finset.Icc 1 (N / 2),
          ((E : ℝ) / (D : ℝ)) * (((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W u) :=
      Finset.single_le_sum (fun a ha => Finset.sum_nonneg (hnn a ha)) h1_mem_a
    linarith
  have hbulk_le_tail :
      ∑ a ∈ nonMultPSet p k, ∑ u ∈ Finset.Icc 1 (N / 2),
        ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) *
          ((dualMP p k Q a : ℝ) * W ((2 * u + p - 2) / p) + (Q ((2 * a) % M) : ℝ) * W (2 * u) - (Q a : ℝ) * W u) ≤
      ∑ a ∈ nonMultPSet p k, (Q a : ℝ) *
        ∑ u ∈ Finset.Icc (N / 2 + 1) N,
          ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W u := by
    rw [hLHS_rw, hRHS_rw] at hW_step
    have h1 :
        (∑ a ∈ nonMultPSet p k, (dualMP p k Q a : ℝ) *
          ∑ u ∈ Finset.Icc 1 (N / 2), ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W ((2 * u + p - 2) / p)) +
        (∑ a ∈ nonMultPSet p k, (Q ((2 * a) % M) : ℝ) *
          ∑ u ∈ Finset.Icc 1 (N / 2), ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W (2 * u)) ≤
        ∑ a ∈ nonMultPSet p k, (Q a : ℝ) *
          ((∑ u ∈ Finset.Icc 1 (N / 2), ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W u) +
           (∑ u ∈ Finset.Icc (N / 2 + 1) N, ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W u)) := by
      have := Finset.sum_congr rfl (fun a ha => congrArg ((Q a : ℝ) * ·) (hsplit_RHS a ha))
      rw [← this]; linarith
    simp_rw [mul_add, Finset.sum_add_distrib] at h1
    have hrew :
        ∑ a ∈ nonMultPSet p k, ∑ u ∈ Finset.Icc 1 (N / 2),
          ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) *
            ((dualMP p k Q a : ℝ) * W ((2 * u + p - 2) / p) + (Q ((2 * a) % M) : ℝ) * W (2 * u) - (Q a : ℝ) * W u) =
        (∑ a ∈ nonMultPSet p k, (dualMP p k Q a : ℝ) *
          ∑ u ∈ Finset.Icc 1 (N / 2), ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W ((2 * u + p - 2) / p)) +
        (∑ a ∈ nonMultPSet p k, (Q ((2 * a) % M) : ℝ) *
          ∑ u ∈ Finset.Icc 1 (N / 2), ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W (2 * u)) -
        (∑ a ∈ nonMultPSet p k, (Q a : ℝ) *
          ∑ u ∈ Finset.Icc 1 (N / 2), ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W u) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have htail_le :
      ∑ a ∈ nonMultPSet p k, (Q a : ℝ) *
        ∑ u ∈ Finset.Icc (N / 2 + 1) N,
          ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W u ≤
      (Qmax : ℝ) * (2 : ℝ) ^ α * (N : ℝ) ^ (-α) * (nonMultPReachCount p k N : ℝ) := by
    unfold nonMultPReachCount; rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro a ha
    have hQa : (Q a : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast hQ_le a ha
    have hW_half : ∀ u ∈ Finset.Icc (N / 2 + 1) N, W u ≤ (2 : ℝ) ^ α * (N : ℝ) ^ (-α) := by
      intro u hu
      have hu_ge : (N : ℝ) / 2 ≤ (u : ℝ) := by
        have hnat : N ≤ 2 * u := by have := (Finset.mem_Icc.mp hu).1; omega
        have hR : (N : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast hnat
        linarith
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have huR : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by have := (Finset.mem_Icc.mp hu).1; omega)
      unfold W
      rw [Real.rpow_neg (le_of_lt huR), Real.rpow_neg (le_of_lt hNpos)]
      have hdiv : ((N : ℝ) / 2) ^ (-α) = (2 : ℝ) ^ α * ((N : ℝ) ^ α)⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow (le_of_lt hNpos) (by norm_num), inv_div, div_eq_mul_inv]
      rw [← hdiv, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hu_ge (le_of_lt hα_pos))
    have hinner :
        ∑ u ∈ Finset.Icc (N / 2 + 1) N, ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W u ≤
        ((2 : ℝ) ^ α * (N : ℝ) ^ (-α)) * (allReachP p M a N : ℝ) := by
      have h1 :
          ∑ u ∈ Finset.Icc (N / 2 + 1) N, ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * W u ≤
          ∑ u ∈ Finset.Icc (N / 2 + 1) N, ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) * ((2 : ℝ) ^ α * (N : ℝ) ^ (-α)) :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hW_half u hu) (allReachP_diff_nonneg p M a u)
      have htele :
          ∑ u ∈ Finset.Icc (N / 2 + 1) N, ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) =
          (allReachP p M a N : ℝ) - (allReachP p M a (N / 2) : ℝ) := by
        have hgo : ∀ m : ℕ, N / 2 ≤ m →
            ∑ u ∈ Finset.Icc (N / 2 + 1) m, ((allReachP p M a u : ℝ) - (allReachP p M a (u - 1) : ℝ)) =
            (allReachP p M a m : ℝ) - (allReachP p M a (N / 2) : ℝ) := by
          intro m hm
          induction m with
          | zero => have : N / 2 = 0 := by omega
                    rw [this]; simp
          | succ m ih =>
            by_cases hlt : N / 2 ≤ m
            · have hIcc : Finset.Icc (N / 2 + 1) (m + 1) = insert (m + 1) (Finset.Icc (N / 2 + 1) m) := by
                ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnm : m + 1 ∉ Finset.Icc (N / 2 + 1) m := by simp only [Finset.mem_Icc]; omega
              rw [hIcc, Finset.sum_insert hnm, Nat.add_sub_cancel, ih hlt]; ring
            · have : N / 2 = m + 1 := by omega
              rw [this]; simp
        exact hgo N (by omega)
      rw [← Finset.sum_mul, htele] at h1
      have hnn : 0 ≤ (allReachP p M a (N / 2) : ℝ) := Nat.cast_nonneg _
      have hWpos : 0 ≤ (2 : ℝ) ^ α * (N : ℝ) ^ (-α) := by positivity
      nlinarith
    have hmul := mul_le_mul hQa hinner
      (Finset.sum_nonneg fun u _ => mul_nonneg (allReachP_diff_nonneg p M a u) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (le_of_lt hQmaxR)
    linarith
  have hcomb : (E : ℝ) / (D : ℝ) ≤ (Qmax : ℝ) * (2 : ℝ) ^ α * (N : ℝ) ^ (-α) * (nonMultPReachCount p k N : ℝ) :=
    le_trans hbulk_ge (le_trans hbulk_le_tail htail_le)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ α := by positivity
  have hcancel : (N : ℝ) ^ (-α) * (N : ℝ) ^ α = 1 := by
    rw [← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt hNpow_pos)
  have hrew : (Qmax : ℝ) * (2 : ℝ) ^ α * (N : ℝ) ^ (-α) * (nonMultPReachCount p k N : ℝ) * (N : ℝ) ^ α =
      ((Qmax : ℝ) * (2 : ℝ) ^ α) * (nonMultPReachCount p k N : ℝ) * ((N : ℝ) ^ (-α) * (N : ℝ) ^ α) := by ring
  rw [hrew, hcancel, mul_one] at hmul
  have hdiv_eq : ((E : ℝ) / ((D : ℝ) * (Qmax : ℝ) * (2 : ℝ) ^ α)) * (N : ℝ) ^ α =
      ((E : ℝ) / (D : ℝ) * (N : ℝ) ^ α) / ((Qmax : ℝ) * (2 : ℝ) ^ α) := by
    have hne1 : (D : ℝ) ≠ 0 := ne_of_gt hDR
    have hne2 : (Qmax : ℝ) ≠ 0 := ne_of_gt hQmaxR
    have hne3 : (2 : ℝ) ^ α ≠ 0 := ne_of_gt (by positivity)
    field_simp
  rw [hdiv_eq, div_le_iff₀ (by positivity)]
  linarith

/-- **General `p^k` Primal Weak-Duality Theorem:**
any nonnegative primal witness `(v, s)` with positive total mass on `nonMultPSet p k` satisfying the
`p`-tuple covering and contraction inequalities rules out `HasKrasikovPDualCert p k α`. -/
theorem krasikovP_weak_duality {p k : ℕ} {α : ℝ}
    (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1) (hk : 2 ≤ k)
    {v : ℕ → ℝ} {s : ℕ → ℕ → ℝ}
    (hv_nn : ∀ c ∈ nonMultPSet p k, 0 ≤ v c)
    (hv_pos : 0 < ∑ c ∈ nonMultPSet p k, v c)
    (hs_nn : ∀ r ∈ nonMultPSet p (k - 1), ∀ j < p, 0 ≤ s r j)
    (hs_cov : ∀ r ∈ nonMultPSet p (k - 1),
      v ((inv2StepP p k * (p * r + 1)) % p ^ k) ≤ ∑ j ∈ Finset.range p, s r j)
    (hprimal : ∀ c ∈ nonMultPSet p k,
      ((p : ℝ) / 2) ^ α * s (c % p ^ (k - 1)) (c / p ^ (k - 1)) +
        (2 : ℝ) ^ (-α) * v ((inv2StepP p k * c) % p ^ k) ≤ v c) :
    ¬ HasKrasikovPDualCert p k α := by
  rintro ⟨Q, D, A, B, E, hD, hE, hA, hB, hdual⟩
  have hp_pos : 0 < p := by omega
  set M := p ^ k
  set M1 := p ^ (k - 1)
  have hpow : M = p * M1 := by
    dsimp only [M, M1]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpow2 : M1 = p * p ^ (k - 2) := by
    dsimp only [M1]; conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have hM1_pos : 0 < M1 := Nat.pow_pos hp_pos
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have hsum_dual :
      (∑ a ∈ nonMultPSet p k, v a * (Q a : ℝ)) + ((E : ℝ) / (D : ℝ)) * (∑ a ∈ nonMultPSet p k, v a) ≤
      ((p : ℝ) / 2) ^ α * (∑ a ∈ nonMultPSet p k, v a * (dualMP p k Q a : ℝ)) +
      (2 : ℝ) ^ (-α) * (∑ a ∈ nonMultPSet p k, v a * (Q ((2 * a) % M) : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro a ha
    have hnat : (D : ℝ) * (Q a : ℝ) + (E : ℝ) ≤
        (A : ℝ) * (dualMP p k Q a : ℝ) + (B : ℝ) * (Q ((2 * a) % M) : ℝ) := by exact_mod_cast hdual a ha
    have hdiv : (Q a : ℝ) + (E : ℝ) / (D : ℝ) ≤
        ((A : ℝ) / (D : ℝ)) * (dualMP p k Q a : ℝ) + ((B : ℝ) / (D : ℝ)) * (Q ((2 * a) % M) : ℝ) := by
      have h1 := (div_le_div_iff_of_pos_right hDR).mpr hnat
      have hne := ne_of_gt hDR
      have hL : ((D : ℝ) * (Q a : ℝ) + (E : ℝ)) / (D : ℝ) = (Q a : ℝ) + (E : ℝ) / (D : ℝ) := by field_simp
      have hR : ((A : ℝ) * (dualMP p k Q a : ℝ) + (B : ℝ) * (Q ((2 * a) % M) : ℝ)) / (D : ℝ) =
          ((A : ℝ) / (D : ℝ)) * (dualMP p k Q a : ℝ) + ((B : ℝ) / (D : ℝ)) * (Q ((2 * a) % M) : ℝ) := by field_simp
      linarith
    have h1 := mul_le_mul_of_nonneg_left hdiv (hv_nn a ha)
    have h2 : ((A : ℝ) / (D : ℝ)) * (dualMP p k Q a : ℝ) ≤ ((p : ℝ) / 2) ^ α * (dualMP p k Q a : ℝ) :=
      mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
    have h3 : ((B : ℝ) / (D : ℝ)) * (Q ((2 * a) % M) : ℝ) ≤ (2 : ℝ) ^ (-α) * (Q ((2 * a) % M) : ℝ) :=
      mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (hv_nn a ha)
    linarith
  have hB_eq :
      ∑ a ∈ nonMultPSet p k, v a * (Q ((2 * a) % M) : ℝ) =
        ∑ c ∈ nonMultPSet p k, v ((inv2StepP p k * c) % M) * (Q c : ℝ) := by
    refine Finset.sum_bij (fun a _ => (2 * a) % M) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range] at ha ⊢
      exact ⟨Nat.mod_lt _ (Nat.pow_pos hp_pos),
        two_mul_mod_ne_zero_of_odd hp_odd (by omega) ha.2⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      have h := congrArg (fun z => (inv2StepP p k * z) % M) heq
      rw [inv2StepP_mul_two_mod hp_odd, inv2StepP_mul_two_mod hp_odd,
        Nat.mod_eq_of_lt ha₁.1, Nat.mod_eq_of_lt ha₂.1] at h
      exact h
    · intro c hc
      simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range] at hc
      set a := (inv2StepP p k * c) % M
      have h2a : (2 * a) % M = c := by
        dsimp only [a]; rw [two_mul_inv2StepP_mod hp_odd, Nat.mod_eq_of_lt hc.1]
      have ha_mem : a ∈ nonMultPSet p k := by
        simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt _ (Nat.pow_pos hp_pos),
          inv2_mul_mod_ne_zero_of_odd hp_odd (by omega) hc.2⟩
      exact ⟨a, ha_mem, h2a⟩
    · intro a ha
      simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range] at ha
      rw [inv2StepP_mul_two_mod hp_odd, Nat.mod_eq_of_lt ha.1]
  have hA_le :
      ∑ a ∈ nonMultPSet p k, v a * (dualMP p k Q a : ℝ) ≤
        ∑ c ∈ nonMultPSet p k, s (c % M1) (c / M1) * (Q c : ℝ) := by
    set Sact := (nonMultPSet p k).filter
      (fun a => ((2 * a) % M) % p = 1 ∧ (((2 * a) % M - 1) / p) % p ≠ 0)
    have hfilt :
        ∑ a ∈ nonMultPSet p k, v a * (dualMP p k Q a : ℝ) =
          ∑ a ∈ Sact, v a * (dualMinP p k Q (((2 * a) % M - 1) / p) : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ => ?_
      unfold dualMP; dsimp only [M]; split_ifs <;> simp
    rw [hfilt]
    have hbij :
        ∑ a ∈ Sact, v a * (dualMinP p k Q (((2 * a) % M - 1) / p) : ℝ) =
          ∑ r ∈ nonMultPSet p (k - 1), v ((inv2StepP p k * (p * r + 1)) % M) * (dualMinP p k Q r : ℝ) := by
      refine Finset.sum_bij (fun a _ => ((2 * a) % M - 1) / p) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Sact, nonMultPSet, Finset.mem_filter, Finset.mem_range] at ha ⊢
        have hlt : (2 * a) % M < p * M1 := by rw [← hpow]; exact Nat.mod_lt _ (Nat.pow_pos hp_pos)
        exact ⟨Nat.div_lt_of_lt_mul (by dsimp only [M1] at hlt; omega), ha.2.2⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Sact, nonMultPSet, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
        have hpr1 : p * (((2 * a₁) % M - 1) / p) + 1 = (2 * a₁) % M := by
          have hd := Nat.div_add_mod ((2 * a₁) % M) p; rw [ha₁.2.1] at hd
          have hsub : (2 * a₁) % M - 1 = p * ((2 * a₁) % M / p) := by omega
          rw [hsub, Nat.mul_div_cancel_left _ hp_pos]; omega
        have hpr2 : p * (((2 * a₂) % M - 1) / p) + 1 = (2 * a₂) % M := by
          have hd := Nat.div_add_mod ((2 * a₂) % M) p; rw [ha₂.2.1] at hd
          have hsub : (2 * a₂) % M - 1 = p * ((2 * a₂) % M / p) := by omega
          rw [hsub, Nat.mul_div_cancel_left _ hp_pos]; omega
        have hta : (2 * a₁) % M = (2 * a₂) % M := by rw [← hpr1, ← hpr2, heq]
        have h := congrArg (fun z => (inv2StepP p k * z) % M) hta
        rw [inv2StepP_mul_two_mod hp_odd, inv2StepP_mul_two_mod hp_odd,
          Nat.mod_eq_of_lt ha₁.1.1, Nat.mod_eq_of_lt ha₂.1.1] at h
        exact h
      · intro r hr
        simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range] at hr
        set a := (inv2StepP p k * (p * r + 1)) % M
        have hr_M1 : r < M1 := hr.1
        have hpr_lt : p * r + 1 < M := by rw [hpow]; nlinarith
        have h2a : (2 * a) % M = p * r + 1 := by
          dsimp only [a]; rw [two_mul_inv2StepP_mod hp_odd, Nat.mod_eq_of_lt hpr_lt]
        have hpr_modp : (p * r + 1) % p = 1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have ha_mem : a ∈ Sact := by
          simp only [Sact, nonMultPSet, Finset.mem_filter, Finset.mem_range]
          refine ⟨⟨Nat.mod_lt _ (Nat.pow_pos hp_pos),
            inv2_mul_mod_ne_zero_of_odd hp_odd (by omega) (by omega)⟩,
            by rw [h2a]; exact hpr_modp,
            by rw [h2a, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hp_pos]; exact hr.2⟩
        exact ⟨a, ha_mem, by rw [h2a, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hp_pos]⟩
      · intro a ha
        simp only [Sact, nonMultPSet, Finset.mem_filter, Finset.mem_range] at ha
        have hpr : p * (((2 * a) % M - 1) / p) + 1 = (2 * a) % M := by
          have hd := Nat.div_add_mod ((2 * a) % M) p; rw [ha.2.1] at hd
          have hsub : (2 * a) % M - 1 = p * ((2 * a) % M / p) := by omega
          rw [hsub, Nat.mul_div_cancel_left _ hp_pos]; omega
        rw [hpr, inv2StepP_mul_two_mod hp_odd, Nat.mod_eq_of_lt ha.1.1]
    rw [hbij]
    have hcov_le :
        ∑ r ∈ nonMultPSet p (k - 1), v ((inv2StepP p k * (p * r + 1)) % M) * (dualMinP p k Q r : ℝ) ≤
        ∑ r ∈ nonMultPSet p (k - 1), ∑ j ∈ Finset.range p, s r j * (Q (r + j * M1) : ℝ) := by
      apply Finset.sum_le_sum; intro r hr
      have h1 := mul_le_mul_of_nonneg_right (hs_cov r hr) (Nat.cast_nonneg (dualMinP p k Q r))
      rw [Finset.sum_mul] at h1
      refine le_trans h1 (Finset.sum_le_sum fun j hj => ?_)
      have hjp : j < p := Finset.mem_range.mp hj
      have hmin : (dualMinP p k Q r : ℝ) ≤ (Q (r + j * M1) : ℝ) := by
        exact_mod_cast dualMinP_le (by omega) Q r hjp
      exact mul_le_mul_of_nonneg_left hmin (hs_nn r hr j hjp)
    refine le_trans hcov_le (le_of_eq ?_)
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun x _ => x.1 + x.2 * M1) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_product, nonMultPSet, Finset.mem_filter, Finset.mem_range] at hx ⊢
      refine ⟨by dsimp only [M, M1] at hpow ⊢; rw [hpow]; nlinarith, ?_⟩
      rw [hpow2, show x.1 + x.2 * (p * p ^ (k - 2)) = x.1 + p * (x.2 * p ^ (k - 2)) by ring,
        Nat.add_mul_mod_self_left]; exact hx.1.2
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_product, nonMultPSet, Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
      have h1 : x₁.1 = x₂.1 := by
        have := congrArg (· % M1) heq
        rw [mul_comm x₁.2 M1, mul_comm x₂.2 M1, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hx₁.1.1, Nat.mod_eq_of_lt hx₂.1.1] at this
        exact this
      exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_right hM1_pos (by linarith))
    · intro c hc
      simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range] at hc
      refine ⟨(c % M1, c / M1), ?_, by have := Nat.div_add_mod c M1; linarith⟩
      simp only [Finset.mem_product, nonMultPSet, Finset.mem_filter, Finset.mem_range]
      have hm : (c % M1) % p = c % p := by rw [hpow2]; exact Nat.mod_mul_right_mod _ _ _
      have hltp : c < M1 * p := by rw [mul_comm, ← hpow]; exact hc.1
      exact ⟨⟨Nat.mod_lt _ hM1_pos, by omega⟩, Nat.div_lt_of_lt_mul hltp⟩
    · intro x hx
      simp only [Finset.mem_product, nonMultPSet, Finset.mem_filter, Finset.mem_range] at hx
      have hm : (x.1 + x.2 * M1) % M1 = x.1 := by
        rw [mul_comm x.2 M1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      have hd : (x.1 + x.2 * M1) / M1 = x.2 := by
        rw [mul_comm x.2 M1, Nat.add_mul_div_left _ _ hM1_pos, Nat.div_eq_of_lt hx.1.1, zero_add]
      rw [hm, hd]
  have hprimal_sum :
      ((p : ℝ) / 2) ^ α * (∑ c ∈ nonMultPSet p k, s (c % M1) (c / M1) * (Q c : ℝ)) +
      (2 : ℝ) ^ (-α) * (∑ c ∈ nonMultPSet p k, v ((inv2StepP p k * c) % M) * (Q c : ℝ)) ≤
      ∑ c ∈ nonMultPSet p k, v c * (Q c : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro c hc
    have h := mul_le_mul_of_nonneg_right (hprimal c hc) (Nat.cast_nonneg (Q c))
    linarith
  have hstrict : 0 < ((E : ℝ) / (D : ℝ)) * (∑ a ∈ nonMultPSet p k, v a) := mul_pos (div_pos hER hDR) hv_pos
  have hpR : (0 : ℝ) ≤ (p : ℝ) / 2 := by positivity
  have hA_mul := mul_le_mul_of_nonneg_left hA_le (Real.rpow_nonneg hpR α)
  rw [hB_eq] at hsum_dual
  linarith

private theorem charFuncP_eq_sum {p : ℕ} (hp : 0 < p) (α : ℝ) :
    charFuncP p α = ((p : ℝ) / 2) ^ α * ((1 : ℝ) / (p : ℝ)) + (2 : ℝ) ^ (-α) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ α := by positivity
  unfold charFuncP
  rw [Real.div_rpow (le_of_lt hpR) (by norm_num), Real.rpow_neg (by norm_num),
    Real.rpow_sub hpR, Real.rpow_one]
  field_simp; ring

/-- **Universal All-`k`, All-`p` Characteristic Ceiling:**
for EVERY odd `p ≥ 3`, EVERY level `k ≥ 2`, and EVERY real `α` satisfying
`charFuncP p α = (1 + p^(α - 1)) / 2^α ≤ 1` (equivalently `1 + p^(α - 1) ≤ 2^α`),
the uniform primal witness `(v ≡ 1, s ≡ 1/p)` rules out `HasKrasikovPDualCert p k α`. -/
theorem krasikovP_universal_primal_ceiling {p k : ℕ} {α : ℝ}
    (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1) (hk : 2 ≤ k)
    (hchar : charFuncP p α ≤ 1) :
    ¬ HasKrasikovPDualCert p k α := by
  have hp_pos : 0 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp_pos
  apply krasikovP_weak_duality hp3 hp_odd hk (v := fun _ => (1 : ℝ)) (s := fun _ _ => (1 : ℝ) / (p : ℝ))
  · intro _ _; norm_num
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1lt : 1 < p ^ k := calc 1 < 3 ^ 2 := by decide
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
    have h1_mem : 1 ∈ nonMultPSet p k := by
      simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨h1lt, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
    exact_mod_cast Finset.card_pos.mpr ⟨1, h1_mem⟩
  · intro _ _ _ _; positivity
  · intro _ _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hpR)]
  · intro _ _
    rw [mul_one, ← charFuncP_eq_sum hp_pos α]
    exact hchar

private theorem rpow_convex_combP {a x y t : ℝ} (ha : 0 < a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a ^ ((1 - t) * x + t * y) ≤ (1 - t) * a ^ x + t * a ^ y := by
  set u := a ^ x
  set w := a ^ y
  have hu : 0 < u := Real.rpow_pos_of_pos ha x
  have hw : 0 < w := Real.rpow_pos_of_pos ha y
  set m := (1 - t) * u + t * w
  have hm : 0 < m := by
    dsimp only [m]
    by_cases ht : t = 0
    · subst ht; linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have h1 : 0 ≤ (1 - t) * u := mul_nonneg (by linarith) (le_of_lt hu)
      have h2 : 0 < t * w := mul_pos ht_pos hw
      linarith
  have h1 : Real.log (u / m) ≤ u / m - 1 := Real.log_le_sub_one_of_pos (div_pos hu hm)
  have h2 : Real.log (w / m) ≤ w / m - 1 := Real.log_le_sub_one_of_pos (div_pos hw hm)
  have hcomb : (1 - t) * Real.log (u / m) + t * Real.log (w / m) ≤ 0 := by
    have hsum : (1 - t) * (u / m - 1) + t * (w / m - 1) = 0 := by
      have hm_ne : m ≠ 0 := ne_of_gt hm
      have hmul : (1 - t) * (u / m - 1) + t * (w / m - 1) = (((1 - t) * u + t * w) - m) / m := by
        field_simp; ring
      rw [hmul]; dsimp only [m]; simp
    nlinarith
  have hexp : Real.exp ((1 - t) * Real.log (u / m) + t * Real.log (w / m)) ≤ 1 := by
    calc Real.exp ((1 - t) * Real.log (u / m) + t * Real.log (w / m))
        ≤ Real.exp 0 := Real.exp_le_exp.mpr hcomb
      _ = 1 := Real.exp_zero
  have hlhs : Real.exp ((1 - t) * Real.log (u / m) + t * Real.log (w / m)) = a ^ ((1 - t) * x + t * y) / m := by
    rw [Real.log_div (ne_of_gt hu) (ne_of_gt hm), Real.log_div (ne_of_gt hw) (ne_of_gt hm),
      Real.log_rpow ha x, Real.log_rpow ha y]
    have harg : (1 - t) * (x * Real.log a - Real.log m) + t * (y * Real.log a - Real.log m) =
        ((1 - t) * x + t * y) * Real.log a - Real.log m := by ring
    rw [harg, Real.exp_sub, Real.exp_log hm, Real.rpow_def_of_pos ha, mul_comm]
  rw [hlhs, div_le_one hm] at hexp
  exact hexp

private theorem krasikovP_no_dual_cert_of_rational_gt_one {p k pe qe : ℕ}
    (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1) (hk : 2 ≤ k) (hqe : 0 < qe) (hgt : qe < pe) :
    ¬ HasKrasikovPDualCert p k ((pe : ℝ) / (qe : ℝ)) := by
  rintro ⟨Q, D, A, B, E, hD, hE, hA, hB, hdual⟩
  have hp_pos : 0 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp_pos
  have hqR : (0 : ℝ) < qe := by exact_mod_cast hqe
  have hpe : 0 < pe := by omega
  have hA_nat : A ^ qe * 2 ^ pe ≤ D ^ qe * p ^ pe := by
    have h1 := pow_le_pow_left₀ (by positivity) hA qe
    rw [div_pow, ← Real.rpow_natCast (((p : ℝ) / 2) ^ ((pe : ℝ) / (qe : ℝ))) qe,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ) / 2),
      div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast, div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)] at h1
    have hR : (A : ℝ) ^ qe * (2 : ℝ) ^ pe ≤ (D : ℝ) ^ qe * (p : ℝ) ^ pe := by linarith
    exact_mod_cast hR
  have hB_nat : B ^ qe * 2 ^ pe ≤ D ^ qe := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hB
    have h1 := pow_le_pow_left₀ (by positivity) hB qe
    rw [div_pow, inv_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((pe : ℝ) / (qe : ℝ))) qe,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul] at h1
    exact_mod_cast h1
  set Qmax : ℕ := (∑ a ∈ nonMultPSet p k, Q a) + 1
  have hQ_le : ∀ a ∈ nonMultPSet p k, Q a ≤ Qmax := fun a ha =>
    le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha) (Nat.le_succ _)
  have hlb := krasikovP_power_lower_bound_of_dual_cert hp3 hp_odd hk hpe hqe hD hE (Nat.succ_pos _)
    hA_nat hB_nat hQ_le hdual
  set c : ℝ := (E : ℝ) / ((D : ℝ) * (Qmax : ℝ) * (2 : ℝ) ^ ((pe : ℝ) / (qe : ℝ)))
  have hc : 0 < c := by dsimp only [c]; positivity
  have hupper : ∀ N : ℕ, nonMultPReachCount p k N ≤ N := by
    intro N; classical
    unfold nonMultPReachCount
    simp_rw [allReachP_eq_card]
    set S : ℕ → Finset ℕ := fun a => (Finset.Icc 1 N).filter (fun n => n % p ^ k = a ∧ ReachesOneP p n)
    have hpw : (nonMultPSet p k : Set ℕ).PairwiseDisjoint S := by
      intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
      simp only [S, Finset.mem_filter] at h1 h2; exact hne (by omega)
    rw [← Finset.card_biUnion hpw]
    calc ((nonMultPSet p k).biUnion S).card ≤ (Finset.Icc 1 N).card := by
          apply Finset.card_le_card; intro n hn
          simp only [Finset.mem_biUnion, S, Finset.mem_filter] at hn; exact hn.choose_spec.2.1
      _ = N := by simp
  set N : ℕ := Nat.ceil (c⁻¹ ^ qe) + 2
  have hN2 : 2 ≤ N := by omega
  have hbound : c * (N : ℝ) ^ ((pe : ℝ) / (qe : ℝ)) ≤ (N : ℝ) :=
    le_trans (hlb N hN2) (by exact_mod_cast hupper N)
  have hpow_bound := pow_le_pow_left₀ (by positivity) hbound qe
  rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((pe : ℝ) / (qe : ℝ))) qe, ← Real.rpow_mul (Nat.cast_nonneg N),
    div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast] at hpow_bound
  have hN_gt : c⁻¹ ^ qe < (N : ℝ) := by
    have hc1 := Nat.le_ceil (c⁻¹ ^ qe); dsimp only [N]; push_cast; linarith
  have hNp_ge : (N : ℝ) ^ (qe + 1) ≤ (N : ℝ) ^ pe :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ N by omega)) hgt
  have hmul : c ^ qe * (N : ℝ) ^ (qe + 1) ≤ (N : ℝ) ^ qe :=
    le_trans (mul_le_mul_of_nonneg_left hNp_ge (by positivity)) hpow_bound
  have hN1 : (1 : ℝ) < c ^ qe * (N : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left hN_gt (show (0 : ℝ) < c ^ qe by positivity)
    have hinv : c ^ qe * c⁻¹ ^ qe = 1 := by rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hc), one_pow]
    linarith
  have hcontra : (N : ℝ) ^ qe < c ^ qe * (N : ℝ) ^ (qe + 1) := by
    rw [pow_succ']
    have := mul_lt_mul_of_pos_right hN1 (show (0 : ℝ) < (N : ℝ) ^ qe by positivity)
    linarith
  linarith

private theorem krasikovP_no_dual_cert_gt_one {p k : ℕ} {α : ℝ}
    (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1) (hk : 2 ≤ k) (hgt : 1 < α) :
    ¬ HasKrasikovPDualCert p k α := by
  rintro ⟨Q, D, A, B, E, hD, hE, hA_r, hB_r, hdual⟩
  have hp_pos : 0 < p := by omega
  have hp_ge2 : (1 : ℝ) ≤ (p : ℝ) / 2 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  set Qmax : ℕ := (∑ a ∈ nonMultPSet p k, Q a) + 1
  have hQmax_pos : (0 : ℝ) < Qmax := by exact_mod_cast Nat.succ_pos (∑ a ∈ nonMultPSet p k, Q a)
  have hQ_le : ∀ a ∈ nonMultPSet p k, (Q a : ℝ) ≤ (Qmax : ℝ) := fun a ha => by
    exact_mod_cast le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha) (Nat.le_succ _)
  set qe : ℕ := Nat.ceil ((2 : ℝ) * (D : ℝ) * (Qmax : ℝ) / (E : ℝ)) + 2
  have hq_pos : 0 < qe := by omega
  have hqR : (0 : ℝ) < qe := by exact_mod_cast hq_pos
  set pe : ℕ := Nat.floor ((qe : ℝ) * α) + 1
  have hα_pos : 0 < α := by linarith
  have hα_lt : α < (pe : ℝ) / (qe : ℝ) := by
    rw [lt_div_iff₀ hqR]; have := Nat.lt_floor_add_one ((qe : ℝ) * α); dsimp only [pe]; push_cast; linarith
  have hα_le : (pe : ℝ) / (qe : ℝ) ≤ α + 1 / (qe : ℝ) := by
    rw [div_le_iff₀ hqR]; have hfl := Nat.floor_le (show 0 ≤ (qe : ℝ) * α by positivity)
    dsimp only [pe]; push_cast
    have : (α + 1 / (qe : ℝ)) * (qe : ℝ) = (qe : ℝ) * α + 1 := by field_simp
    linarith
  have hp_gt_q : qe < pe := by
    have h1 : (qe : ℝ) < (pe : ℝ) := by have := (lt_div_iff₀ hqR).mp hα_lt; nlinarith
    exact_mod_cast h1
  set δ : ℝ := (pe : ℝ) / (qe : ℝ) - α
  have hδ0 : 0 ≤ δ := by linarith
  have hδ_le_invq : δ ≤ 1 / (qe : ℝ) := by dsimp only [δ]; linarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h2negδ : 1 - δ ≤ (2 : ℝ) ^ (-δ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hexp := Real.add_one_le_exp (Real.log 2 * (-δ))
    have hmul : -δ ≤ Real.log 2 * (-δ) := by nlinarith
    linarith
  have h2negα_le1 : (2 : ℝ) ^ (-α) ≤ 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (le_of_lt hα_pos))
  have h2neg_pq : (2 : ℝ) ^ (-α) - δ ≤ (2 : ℝ) ^ (-((pe : ℝ) / (qe : ℝ))) := by
    have hsplit : (2 : ℝ) ^ (-((pe : ℝ) / (qe : ℝ))) = (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-δ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; dsimp only [δ]; ring
    rw [hsplit]
    have h2pos : 0 ≤ (2 : ℝ) ^ (-α) := Real.rpow_nonneg (by norm_num) _
    have h1 := mul_le_mul_of_nonneg_left h2negδ h2pos
    nlinarith
  have hδ_bound : δ * (Qmax : ℝ) ≤ (E : ℝ) / ((2 : ℝ) * (D : ℝ)) := by
    have hq_ge : (2 : ℝ) * (D : ℝ) * (Qmax : ℝ) / (E : ℝ) ≤ (qe : ℝ) := by
      have hc := Nat.le_ceil ((2 : ℝ) * (D : ℝ) * (Qmax : ℝ) / (E : ℝ)); dsimp only [qe]; push_cast; linarith
    have hinv : 1 / (qe : ℝ) ≤ (E : ℝ) / ((2 : ℝ) * (D : ℝ) * (Qmax : ℝ)) := by
      rw [div_le_div_iff₀ hqR (by positivity), one_mul]
      have := (div_le_iff₀ hER).mp hq_ge; linarith
    have h1 := mul_le_mul_of_nonneg_right hδ_le_invq (le_of_lt hQmax_pos)
    have h2 := mul_le_mul_of_nonneg_right hinv (le_of_lt hQmax_pos)
    have h3 : ((E : ℝ) / ((2 : ℝ) * (D : ℝ) * (Qmax : ℝ))) * (Qmax : ℝ) = (E : ℝ) / ((2 : ℝ) * (D : ℝ)) := by
      have hne : (Qmax : ℝ) ≠ 0 := ne_of_gt hQmax_pos; field_simp
    linarith
  set K : ℕ := 4 * Qmax + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK_pos
  set D' : ℕ := K * D
  set A' : ℕ := K * A
  set B' : ℕ := Nat.floor ((D' : ℝ) * (2 : ℝ) ^ (-((pe : ℝ) / (qe : ℝ))))
  set E' : ℕ := 1
  have hD'_pos : 0 < D' := Nat.mul_pos hK_pos hD
  have hD'R : (0 : ℝ) < D' := by exact_mod_cast hD'_pos
  have hA'_le : (A' : ℝ) / (D' : ℝ) ≤ ((p : ℝ) / 2) ^ ((pe : ℝ) / (qe : ℝ)) := by
    have heq : (A' : ℝ) / (D' : ℝ) = (A : ℝ) / (D : ℝ) := by dsimp only [A', D']; push_cast; field_simp
    rw [heq]; exact le_trans hA_r (Real.rpow_le_rpow_of_exponent_le hp_ge2 (le_of_lt hα_lt))
  have hB'_le : (B' : ℝ) / (D' : ℝ) ≤ (2 : ℝ) ^ (-((pe : ℝ) / (qe : ℝ))) := by
    rw [div_le_iff₀ hD'R]
    have hfl := Nat.floor_le (show 0 ≤ (D' : ℝ) * (2 : ℝ) ^ (-((pe : ℝ) / (qe : ℝ))) by positivity)
    dsimp only [B']; linarith
  have hB'_ge : (D' : ℝ) * ((2 : ℝ) ^ (-α) - δ) - 1 ≤ (B' : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((D' : ℝ) * (2 : ℝ) ^ (-((pe : ℝ) / (qe : ℝ))))
    have h1 := mul_le_mul_of_nonneg_left h2neg_pq (le_of_lt hD'R)
    dsimp only [B']; linarith
  have hdual' : ∀ a ∈ nonMultPSet p k,
      D' * Q a + E' ≤ A' * dualMP p k Q a + B' * Q ((2 * a) % p ^ k) := by
    intro a ha
    have h2a_mem : (2 * a) % p ^ k ∈ nonMultPSet p k := by
      simp only [nonMultPSet, Finset.mem_filter, Finset.mem_range] at ha ⊢
      exact ⟨Nat.mod_lt _ (Nat.pow_pos hp_pos),
        two_mul_mod_ne_zero_of_odd hp_odd (by omega) ha.2⟩
    have hQ2a_le : (Q ((2 * a) % p ^ k) : ℝ) ≤ (Qmax : ℝ) := hQ_le _ h2a_mem
    have hdual_R : (D' : ℝ) * (Q a : ℝ) + (K : ℝ) * (E : ℝ) ≤
        (A' : ℝ) * (dualMP p k Q a : ℝ) + (K : ℝ) * (B : ℝ) * (Q ((2 * a) % p ^ k) : ℝ) := by
      have h0 : (D : ℝ) * (Q a : ℝ) + (E : ℝ) ≤
          (A : ℝ) * (dualMP p k Q a : ℝ) + (B : ℝ) * (Q ((2 * a) % p ^ k) : ℝ) := by exact_mod_cast hdual a ha
      have h1 := mul_le_mul_of_nonneg_left h0 (le_of_lt hKR)
      dsimp only [D', A']; push_cast; linarith
    have hKB_le : (K : ℝ) * (B : ℝ) ≤ (D' : ℝ) * (2 : ℝ) ^ (-α) := by
      have hB_mul : (B : ℝ) ≤ (D : ℝ) * (2 : ℝ) ^ (-α) := by
        have := (div_le_iff₀ hDR).mp hB_r; linarith
      have := mul_le_mul_of_nonneg_left hB_mul (le_of_lt hKR)
      dsimp only [D']; push_cast; linarith
    have hdiff : ((K : ℝ) * (B : ℝ) - (B' : ℝ)) * (Q ((2 * a) % p ^ k) : ℝ) ≤
        ((D' : ℝ) * δ + 1) * (Qmax : ℝ) := by
      have h1 : (K : ℝ) * (B : ℝ) - (B' : ℝ) ≤ (D' : ℝ) * δ + 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (Q ((2 * a) % p ^ k)))
      have h3 := mul_le_mul_of_nonneg_left hQ2a_le (show 0 ≤ (D' : ℝ) * δ + 1 by positivity)
      linarith
    have hDδ : (D' : ℝ) * δ * (Qmax : ℝ) ≤ (K : ℝ) * (E : ℝ) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hδ_bound (le_of_lt hD'R)
      have h2 : (D' : ℝ) * ((E : ℝ) / ((2 : ℝ) * (D : ℝ))) = (K : ℝ) * (E : ℝ) / 2 := by
        dsimp only [D']; push_cast; have := ne_of_gt hDR; field_simp
      linarith
    have hQmax_le : (Qmax : ℝ) + 1 ≤ (K : ℝ) * (E : ℝ) / 2 := by
      have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
      have hQ1 : (1 : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast (show 1 ≤ Qmax by omega)
      have hK_eq : (K : ℝ) = 4 * (Qmax : ℝ) + 1 := by dsimp only [K]; push_cast; ring
      nlinarith
    have hreal : ((D' * Q a + E' : ℕ) : ℝ) ≤ ((A' * dualMP p k Q a + B' * Q ((2 * a) % p ^ k) : ℕ) : ℝ) := by
      dsimp only [E']; push_cast; linarith
    exact_mod_cast hreal
  exact krasikovP_no_dual_cert_of_rational_gt_one hp3 hp_odd hk hq_pos hp_gt_q
    ⟨Q, D', A', B', E', hD'_pos, Nat.one_pos, hA'_le, hB'_le, hdual'⟩

/-- **All-`k` Ray Ceiling from a Single Characteristic Point `α₀ ≤ 1`:**
if `α₀ ≤ 1` satisfies `charFuncP p α₀ ≤ 1`, then for EVERY `k ≥ 2` and EVERY real `α ≥ α₀`
(combining convexity on `[α₀, 1]` with rational-slack Abel soundness on `(1, ∞)`),
`¬ HasKrasikovPDualCert p k α`. -/
theorem krasikovP_all_k_ceiling_ge {p k : ℕ} {α₀ α : ℝ}
    (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1) (hk : 2 ≤ k)
    (hα₀_le1 : α₀ ≤ 1) (hchar0 : charFuncP p α₀ ≤ 1) (hα : α₀ ≤ α) :
    ¬ HasKrasikovPDualCert p k α := by
  have hp_pos : 0 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp_pos
  by_cases hle1 : α ≤ 1
  · apply krasikovP_universal_primal_ceiling hp3 hp_odd hk
    rw [charFuncP_eq_sum hp_pos α]
    rw [charFuncP_eq_sum hp_pos α₀] at hchar0
    have hchar1 : ((p : ℝ) / 2) ^ (1 : ℝ) * ((1 : ℝ) / (p : ℝ)) + (2 : ℝ) ^ (-(1 : ℝ)) = 1 := by
      rw [Real.rpow_one, Real.rpow_neg_one]; field_simp; ring
    by_cases heq : α₀ = 1
    · have : α = 1 := by linarith
      rw [this, hchar1]
    · have hlt : α₀ < 1 := lt_of_le_of_ne hα₀_le1 heq
      set t : ℝ := (α - α₀) / (1 - α₀)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hα_eq : α = (1 - t) * α₀ + t * 1 := by
        dsimp only [t]; have hne : (1 : ℝ) - α₀ ≠ 0 := by linarith
        field_simp; ring
      have hconvA : ((p : ℝ) / 2) ^ α ≤ (1 - t) * ((p : ℝ) / 2) ^ α₀ + t * ((p : ℝ) / 2) ^ (1 : ℝ) := by
        rw [hα_eq]; exact rpow_convex_combP (by positivity) ht0 ht1
      have h2neg : ∀ x : ℝ, (2 : ℝ) ^ (-x) = ((1 : ℝ) / 2) ^ x := fun x => by
        rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num)]
      have hconvB : (2 : ℝ) ^ (-α) ≤ (1 - t) * (2 : ℝ) ^ (-α₀) + t * (2 : ℝ) ^ (-(1 : ℝ)) := by
        rw [h2neg α, h2neg α₀, h2neg 1, hα_eq]
        exact rpow_convex_combP (by norm_num) ht0 ht1
      have hinv_nn : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ) := by positivity
      have hA_mul := mul_le_mul_of_nonneg_right hconvA hinv_nn
      have hcomb : (1 - t) * (((p : ℝ) / 2) ^ α₀ * ((1 : ℝ) / (p : ℝ)) + (2 : ℝ) ^ (-α₀)) +
          t * (((p : ℝ) / 2) ^ (1 : ℝ) * ((1 : ℝ) / (p : ℝ)) + (2 : ℝ) ^ (-(1 : ℝ))) ≤ 1 := by
        nlinarith
      have hexp :
          ((1 - t) * ((p : ℝ) / 2) ^ α₀ + t * ((p : ℝ) / 2) ^ (1 : ℝ)) * ((1 : ℝ) / (p : ℝ)) +
          ((1 - t) * (2 : ℝ) ^ (-α₀) + t * (2 : ℝ) ^ (-(1 : ℝ))) =
          (1 - t) * (((p : ℝ) / 2) ^ α₀ * ((1 : ℝ) / (p : ℝ)) + (2 : ℝ) ^ (-α₀)) +
          t * (((p : ℝ) / 2) ^ (1 : ℝ) * ((1 : ℝ) / (p : ℝ)) + (2 : ℝ) ^ (-(1 : ℝ))) := by ring
      exact le_trans (add_le_add hA_mul hconvB) (by rw [hexp]; exact hcomb)
  · exact krasikovP_no_dual_cert_gt_one hp3 hp_odd hk (by linarith)

private theorem charFuncP_le_one_of_int_bounds {p pe qe D A B : ℕ}
    (hp : 0 < p) (hq : 0 < qe) (hD : 0 < D)
    (hA : D ^ qe * p ^ pe ≤ A ^ qe * 2 ^ pe)
    (hB : D ^ qe ≤ B ^ qe * 2 ^ pe)
    (hsum : A + p * B ≤ p * D) :
    charFuncP p ((pe : ℝ) / (qe : ℝ)) ≤ 1 := by
  rw [charFuncP_eq_sum hp]
  have hAr := rpow_upper_AP hp hq hD hA
  have hBr := rpow_upper_BP hq hD hB
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hsumR : (A : ℝ) + (p : ℝ) * (B : ℝ) ≤ (p : ℝ) * (D : ℝ) := by exact_mod_cast hsum
  have hmul : ((p : ℝ) / 2) ^ ((pe : ℝ) / (qe : ℝ)) * ((1 : ℝ) / (p : ℝ)) ≤
      ((A : ℝ) / (D : ℝ)) * ((1 : ℝ) / (p : ℝ)) :=
    mul_le_mul_of_nonneg_right hAr (by positivity)
  have hfrac : ((A : ℝ) / (D : ℝ)) * ((1 : ℝ) / (p : ℝ)) + (B : ℝ) / (D : ℝ) ≤ 1 := by
    have hne1 : (p : ℝ) ≠ 0 := ne_of_gt hpR
    have hne2 : (D : ℝ) ≠ 0 := ne_of_gt hDR
    have heq : ((A : ℝ) / (D : ℝ)) * ((1 : ℝ) / (p : ℝ)) + (B : ℝ) / (D : ℝ) =
        ((A : ℝ) + (p : ℝ) * (B : ℝ)) / ((p : ℝ) * (D : ℝ)) := by field_simp
    rw [heq, div_le_one (by positivity)]; exact hsumR
  linarith

/-- Sharp all-`k` universal ceiling for `p = 5`: `α < 163 / 250 = 0.652` (exact root `β_5 ≈ 0.6509`). -/
theorem krasikovP_ceiling_p5 {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : (163 : ℝ) / 250 ≤ α) :
    ¬ HasKrasikovPDualCert 5 k α :=
  krasikovP_all_k_ceiling_ge (by decide) (by decide) hk (by norm_num)
    (charFuncP_le_one_of_int_bounds (p := 5) (pe := 163) (qe := 250) (D := 5000) (A := 9088) (B := 3182)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide))
    hα

/-- Sharp all-`k` universal ceiling for `p = 7`: `α < 3 / 8 = 0.375` (exact root `β_7 ≈ 0.3735`). -/
theorem krasikovP_ceiling_p7 {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : (3 : ℝ) / 8 ≤ α) :
    ¬ HasKrasikovPDualCert 7 k α :=
  krasikovP_all_k_ceiling_ge (by decide) (by decide) hk (by norm_num)
    (charFuncP_le_one_of_int_bounds (p := 7) (pe := 3) (qe := 8) (D := 5000) (A := 7999) (B := 3856)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide))
    hα

/-- Sharp all-`k` universal ceiling for `p = 9`: `α < 13 / 50 = 0.26` (exact root `β_9 ≈ 0.2581`). -/
theorem krasikovP_ceiling_p9 {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : (13 : ℝ) / 50 ≤ α) :
    ¬ HasKrasikovPDualCert 9 k α :=
  krasikovP_all_k_ceiling_ge (by decide) (by decide) hk (by norm_num)
    (charFuncP_le_one_of_int_bounds (p := 9) (pe := 13) (qe := 50) (D := 5000) (A := 7393) (B := 4176)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide))
    hα

/-- Sharp all-`k` universal ceiling for `p = 11`: `α < 1 / 5 = 0.20` (exact root `β_11 ≈ 0.1959`). -/
theorem krasikovP_ceiling_p11 {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : (1 : ℝ) / 5 ≤ α) :
    ¬ HasKrasikovPDualCert 11 k α :=
  krasikovP_all_k_ceiling_ge (by decide) (by decide) hk (by norm_num)
    (charFuncP_le_one_of_int_bounds (p := 11) (pe := 1) (qe := 5) (D := 500) (A := 704) (B := 436)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide))
    hα

/-- Sharp all-`k` universal ceiling for `p = 13`: `α < 4 / 25 = 0.16` (exact root `β_13 ≈ 0.1572`). -/
theorem krasikovP_ceiling_p13 {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : (4 : ℝ) / 25 ≤ α) :
    ¬ HasKrasikovPDualCert 13 k α :=
  krasikovP_all_k_ceiling_ge (by decide) (by decide) hk (by norm_num)
    (charFuncP_le_one_of_int_bounds (p := 13) (pe := 4) (qe := 25) (D := 500) (A := 675) (B := 448)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide))
    hα

private theorem charFuncP_anti_p {p₁ p₂ : ℕ} {α : ℝ} (hp1 : 1 ≤ p₁) (hle : p₁ ≤ p₂) (hα : α ≤ 1) :
    charFuncP p₂ α ≤ charFuncP p₁ α := by
  unfold charFuncP
  have h1 : (0 : ℝ) < p₁ := by exact_mod_cast hp1
  have h2 : (p₁ : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hle
  have h2pos : (0 : ℝ) < p₂ := lt_of_lt_of_le h1 h2
  have hpow : (p₂ : ℝ) ^ (α - 1) ≤ (p₁ : ℝ) ^ (α - 1) := by
    have hneg : 0 ≤ 1 - α := by linarith
    have hrew1 : (p₁ : ℝ) ^ (α - 1) = ((p₁ : ℝ) ^ (1 - α))⁻¹ := by
      rw [← Real.rpow_neg (le_of_lt h1)]; congr 1; ring
    have hrew2 : (p₂ : ℝ) ^ (α - 1) = ((p₂ : ℝ) ^ (1 - α))⁻¹ := by
      rw [← Real.rpow_neg (le_of_lt h2pos)]; congr 1; ring
    rw [hrew1, hrew2]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1 _) (Real.rpow_le_rpow (le_of_lt h1) h2 hneg)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Uniform Monotone All-`p ≥ 5`, All-`k ≥ 2` Ceiling:**
for EVERY odd `p ≥ 5`, EVERY level `k ≥ 2`, and EVERY `α ≥ 163 / 250 = 0.652`,
`¬ HasKrasikovPDualCert p k α`. -/
theorem krasikovP_all_p_ge5_uniform_ceiling {p k : ℕ} {α : ℝ}
    (hp5 : 5 ≤ p) (hp_odd : p % 2 = 1) (hk : 2 ≤ k) (hα : (163 : ℝ) / 250 ≤ α) :
    ¬ HasKrasikovPDualCert p k α := by
  have h5 : charFuncP 5 ((163 : ℝ) / 250) ≤ 1 :=
    charFuncP_le_one_of_int_bounds (p := 5) (pe := 163) (qe := 250) (D := 5000) (A := 9088) (B := 3182)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  exact krasikovP_all_k_ceiling_ge (by omega) hp_odd hk (by norm_num)
    (le_trans (charFuncP_anti_p (by decide) hp5 (by norm_num)) h5) hα

/-- **Closed-Form `O(1 / p)` Asymptotic Universal Ceiling (`β_p ≤ 4 / p → 0` as `p → ∞`):**
for EVERY odd `p ≥ 5`, EVERY level `k ≥ 2`, and EVERY real `α ≥ 4 / (p : ℝ)`,
`¬ HasKrasikovPDualCert p k α`. -/
theorem krasikovP_asymptotic_inv_p_ceiling {p k : ℕ} {α : ℝ}
    (hp5 : 5 ≤ p) (hp_odd : p % 2 = 1) (hk : 2 ≤ k) (hα : (4 : ℝ) / (p : ℝ) ≤ α) :
    ¬ HasKrasikovPDualCert p k α := by
  by_cases hlt11 : p < 11
  · have hcases : p = 5 ∨ p = 7 ∨ p = 9 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact krasikovP_ceiling_p5 hk (by norm_num at hα ⊢; linarith)
    · exact krasikovP_ceiling_p7 hk (by norm_num at hα ⊢; linarith)
    · exact krasikovP_ceiling_p9 hk (by norm_num at hα ⊢; linarith)
  · have hp11 : 11 ≤ p := by omega
    have hpR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have h4p_le1 : (4 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
    apply krasikovP_all_k_ceiling_ge (by omega) hp_odd hk h4p_le1 _ hα
    -- Prove `charFuncP p (4 / p) ≤ 1`, i.e., `1 + p^(4/p - 1) ≤ 2^(4/p)`:
    unfold charFuncP
    rw [div_le_one (by positivity)]
    have hlogp : Real.log (p : ℝ) ≤ 4 * Real.log 2 + (p : ℝ) / 16 - 1 := by
      have h1 : Real.log ((p : ℝ) / 16) ≤ (p : ℝ) / 16 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (ne_of_gt hp_pos) (by norm_num)] at h1
      have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    have h4logp : 4 * Real.log (p : ℝ) / (p : ℝ) ≤ 1 := by
      rw [div_le_one hp_pos]
      have hlog2_lt := Real.log_two_lt_d9
      nlinarith
    have hp_rpow : (p : ℝ) ^ ((4 : ℝ) / (p : ℝ)) ≤ 4 * Real.log 2 := by
      rw [Real.rpow_def_of_pos hp_pos]
      have harg : Real.log (p : ℝ) * ((4 : ℝ) / (p : ℝ)) = 4 * Real.log (p : ℝ) / (p : ℝ) := by ring
      rw [harg]
      calc Real.exp (4 * Real.log (p : ℝ) / (p : ℝ))
          ≤ Real.exp 1 := Real.exp_le_exp.mpr h4logp
        _ ≤ 4 * Real.log 2 := by linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
    have hleft : (p : ℝ) ^ ((4 : ℝ) / (p : ℝ) - 1) ≤ (4 : ℝ) / (p : ℝ) * Real.log 2 := by
      rw [Real.rpow_sub hp_pos, Real.rpow_one, div_le_iff₀ hp_pos]
      have : (4 : ℝ) / (p : ℝ) * Real.log 2 * (p : ℝ) = 4 * Real.log 2 := by
        have := ne_of_gt hp_pos; field_simp
      linarith
    have hright : 1 + (4 : ℝ) / (p : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ ((4 : ℝ) / (p : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hcomm : Real.log 2 * ((4 : ℝ) / (p : ℝ)) = (4 : ℝ) / (p : ℝ) * Real.log 2 := by ring
      rw [hcomm]
      linarith [Real.add_one_le_exp ((4 : ℝ) / (p : ℝ) * Real.log 2)]
    linarith

/-- **Closed-Form `2 / log₂ p` Asymptotic Ceiling & Vanishing Limit `β_p → 0`:**
for every odd `p ≥ 5`, `4 / p ≤ 2 / log₂ p` and therefore no `p^k` LP (`k ≥ 2`) can reach
`2 / log₂ p`; consequently, for every `ε > 0`, all sufficiently large odd `p` have `α*_p(k) < ε`
for every level `k ≥ 2`. -/
theorem krasikovP_asymptotic_log_ceiling :
    (∀ p k : ℕ, 5 ≤ p → p % 2 = 1 → 2 ≤ k →
      ∀ α : ℝ, 2 * Real.log 2 / Real.log (p : ℝ) ≤ α → ¬ HasKrasikovPDualCert p k α) ∧
    (∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p % 2 = 1 →
      ∀ k : ℕ, 2 ≤ k → ∀ α : ℝ, ε ≤ α → ¬ HasKrasikovPDualCert p k α) := by
  constructor
  · intro p k hp5 hp_odd hk α hα
    apply krasikovP_asymptotic_inv_p_ceiling hp5 hp_odd hk
    have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hlogp_le : Real.log (p : ℝ) ≤ (p : ℝ) * Real.log 2 / 2 := by
      have h1 : Real.log ((p : ℝ) / 4) ≤ (p : ℝ) / 4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (ne_of_gt hp_pos) (by norm_num)] at h1
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have hlog2_gt := Real.log_two_gt_d9
      have hlog2_lt := Real.log_two_lt_d9
      nlinarith
    have h4p_le : (4 : ℝ) / (p : ℝ) ≤ 2 * Real.log 2 / Real.log (p : ℝ) := by
      rw [div_le_div_iff₀ hp_pos hlogp_pos]
      linarith
    linarith
  · intro ε hε
    refine ⟨max 5 (Nat.ceil (4 / ε) + 1), ?_⟩
    intro p hp hp_odd k hk α hα
    have hp5 : 5 ≤ p := le_trans (le_max_left _ _) hp
    have hp_ge : 4 / ε ≤ (p : ℝ) := by
      have h1 : Nat.ceil (4 / ε) + 1 ≤ p := le_trans (le_max_right _ _) hp
      have h2 := Nat.le_ceil (4 / ε)
      have h3 : (Nat.ceil (4 / ε) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
      linarith
    have h4p_le : (4 : ℝ) / (p : ℝ) ≤ ε := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      rw [div_le_iff₀ hp_pos]
      have := (div_le_iff₀ hε).mp hp_ge
      linarith
    exact krasikovP_asymptotic_inv_p_ceiling hp5 hp_odd hk (le_trans h4p_le hα)

/-- **Uniqueness of `p = 3` Among All Odd Multipliers `p ≥ 3`:**
1. The uniform characteristic function `charFuncP p α = (1 + p^(α-1)) / 2^α` stays strictly above `1`
   on all of `(-∞, 1)` **if and only if** `p = 3` (where `charFuncP 3 α ≥ 1 + ((1 - α)/2) · log(4/3)`).
2. Every odd `p ≥ 5` is uniformly capped below `163 / 250 = 0.652` across ALL levels `k ≥ 2` (and
   below `4 / p → 0`), whereas `p = 3` already certifies `43 / 50 = 0.86 > 163 / 250` at `k = 13`. -/
theorem krasikovP_three_unique_unit_ceiling :
    (∀ p : ℕ, 3 ≤ p → p % 2 = 1 →
      ((∀ α : ℝ, α < 1 → 1 < charFuncP p α) ↔ p = 3)) ∧
    HasKrasikovPDualCert 3 13 ((43 : ℝ) / 50) ∧
    ((163 : ℝ) / 250 < (43 : ℝ) / 50) ∧
    (∀ p k : ℕ, 5 ≤ p → p % 2 = 1 → 2 ≤ k →
      ∀ α : ℝ, (163 : ℝ) / 250 ≤ α → ¬ HasKrasikovPDualCert p k α) := by
  refine ⟨?_, (krasikovP_three_iff_standard 13 _).mpr krasikov_lagarias_has_dual_cert_13_86,
    by norm_num, fun p k hp5 hp_odd hk α hα => krasikovP_all_p_ge5_uniform_ceiling hp5 hp_odd hk hα⟩
  intro p hp3 hp_odd
  constructor
  · intro hall
    by_contra hne
    have hp5 : 5 ≤ p := by omega
    have h1 := hall ((163 : ℝ) / 250) (by norm_num)
    have h5 : charFuncP 5 ((163 : ℝ) / 250) ≤ 1 :=
      charFuncP_le_one_of_int_bounds (p := 5) (pe := 163) (qe := 250) (D := 5000) (A := 9088) (B := 3182)
        (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    have hle := le_trans (charFuncP_anti_p (by decide) hp5 (by norm_num)) h5
    linarith
  · rintro rfl α hα
    rw [charFuncP_eq_sum (by decide) α]
    set t : ℝ := 1 - α
    have ht : 0 < t := by linarith
    have hA : (1 : ℝ) / 2 * (1 + t * Real.log ((2 : ℝ) / 3)) ≤
        ((3 : ℝ) / 2) ^ α * ((1 : ℝ) / 3) := by
      have hrew : ((3 : ℝ) / 2) ^ α * ((1 : ℝ) / 3) = (1 : ℝ) / 2 * Real.exp (t * Real.log ((2 : ℝ) / 3)) := by
        have h1 : ((3 : ℝ) / 2) ^ α = ((3 : ℝ) / 2) ^ (1 : ℝ) * ((2 : ℝ) / 3) ^ t := by
          have hinv : ((2 : ℝ) / 3) ^ t = ((3 : ℝ) / 2) ^ (-t) := by
            rw [Real.rpow_neg (by norm_num), Real.div_rpow (by norm_num) (by norm_num),
              Real.div_rpow (by norm_num) (by norm_num), inv_div]
          rw [hinv, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2)]
          congr 1; dsimp only [t]; ring
        rw [h1, Real.rpow_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2 / 3), mul_comm (Real.log _)]
        ring
      rw [hrew]
      have hexp := Real.add_one_le_exp (t * Real.log ((2 : ℝ) / 3))
      linarith
    have hB : (1 : ℝ) / 2 * (1 + t * Real.log 2) ≤ (2 : ℝ) ^ (-α) := by
      have hrew : (2 : ℝ) ^ (-α) = (1 : ℝ) / 2 * Real.exp (t * Real.log 2) := by
        have h1 : (2 : ℝ) ^ (-α) = (2 : ℝ) ^ (-(1 : ℝ)) * (2 : ℝ) ^ t := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; dsimp only [t]; ring
        rw [h1, Real.rpow_neg_one, one_div, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          mul_comm (Real.log 2)]
      rw [hrew]
      have hexp := Real.add_one_le_exp (t * Real.log 2)
      linarith
    have hlog_sum : Real.log ((2 : ℝ) / 3) + Real.log 2 = Real.log ((4 : ℝ) / 3) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hlog43 : 0 < Real.log ((4 : ℝ) / 3) := Real.log_pos (by norm_num)
    have hcomb : 1 + (t / 2) * Real.log ((4 : ℝ) / 3) ≤
        ((3 : ℝ) / 2) ^ α * ((1 : ℝ) / 3) + (2 : ℝ) ^ (-α) := by
      have hsum : (1 : ℝ) / 2 * (1 + t * Real.log ((2 : ℝ) / 3)) + (1 : ℝ) / 2 * (1 + t * Real.log 2) =
          1 + (t / 2) * (Real.log ((2 : ℝ) / 3) + Real.log 2) := by ring
      rw [hlog_sum] at hsum; linarith
    have hpos : 0 < (t / 2) * Real.log ((4 : ℝ) / 3) := by positivity
    linarith

end GeneralOddMultiplierP

/-! ## Section 2: Pillar 2 — Exact Nonlinear Transfer Operator `T_k(α)`, Threshold `α*(k)`, Policy Minimax & Structural Rigidity -/

section TransferOperatorAndRigidity

/-- Real-valued triple-lift minimum on `nonMult3Set k`. -/
noncomputable def dualMinReal (k : ℕ) (Q : ℕ → ℝ) (r : ℕ) : ℝ :=
  min (Q r) (min (Q (r + 3 ^ (k - 1))) (Q (r + 2 * 3 ^ (k - 1))))

/-- Real-valued active odd-branching coefficient `dualMReal k Q a`. -/
noncomputable def dualMReal (k : ℕ) (Q : ℕ → ℝ) (a : ℕ) : ℝ :=
  if ((2 * a) % 3 ^ k) % 3 = 1 ∧ (((2 * a) % 3 ^ k - 1) / 3) % 3 ≠ 0 then
    dualMinReal k Q (((2 * a) % 3 ^ k - 1) / 3)
  else 0

/-- Exact finite `3^k` nonlinear (concave, monotone, positively homogeneous) Krasikov–Lagarias
transfer operator `(T_k(α) Q)(a) = (3/2)^α * dualMReal k Q a + 2^(-α) * Q ((2*a) % 3^k)`. -/
noncomputable def transferOp (k : ℕ) (α : ℝ) (Q : ℕ → ℝ) (a : ℕ) : ℝ :=
  ((3 : ℝ) / 2) ^ α * dualMReal k Q a + (2 : ℝ) ^ (-α) * Q ((2 * a) % 3 ^ k)

/-- Linear policy transfer operator `M_{k, s}(α)` for a randomized policy `s : ℕ → ℕ → ℝ`
(`s r j ≥ 0`, `s r 0 + s r 1 + s r 2 = 1`). -/
noncomputable def policyOp (k : ℕ) (α : ℝ) (s : ℕ → ℕ → ℝ) (Q : ℕ → ℝ) (a : ℕ) : ℝ :=
  ((3 : ℝ) / 2) ^ α *
    (if ((2 * a) % 3 ^ k) % 3 = 1 ∧ (((2 * a) % 3 ^ k - 1) / 3) % 3 ≠ 0 then
      s (((2 * a) % 3 ^ k - 1) / 3) 0 * Q (((2 * a) % 3 ^ k - 1) / 3) +
      s (((2 * a) % 3 ^ k - 1) / 3) 1 * Q (((2 * a) % 3 ^ k - 1) / 3 + 3 ^ (k - 1)) +
      s (((2 * a) % 3 ^ k - 1) / 3) 2 * Q (((2 * a) % 3 ^ k - 1) / 3 + 2 * 3 ^ (k - 1))
    else 0) +
  (2 : ℝ) ^ (-α) * Q ((2 * a) % 3 ^ k)

/-- Exact transpose (adjoint) linear operator `M_{k, s}(α)^T` acting on primal vectors `v : ℕ → ℝ`. -/
noncomputable def policyAdjointOp (k : ℕ) (α : ℝ) (s : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (c : ℕ) : ℝ :=
  ((3 : ℝ) / 2) ^ α * (s (c % 3 ^ (k - 1)) (c / 3 ^ (k - 1)) * v ((inv2Step k * (3 * (c % 3 ^ (k - 1)) + 1)) % 3 ^ k)) +
    (2 : ℝ) ^ (-α) * v ((inv2Step k * c) % 3 ^ k)

/-- Tao's `3`-adic linear Syracuse transfer operator `L_k = M_{k, 1/3}(1)` (the exact `avg`-linearization
of `transferOp k 1`). -/
noncomputable def taoAvgOp (k : ℕ) (Q : ℕ → ℝ) (a : ℕ) : ℝ :=
  policyOp k 1 (fun _ _ => (1 : ℝ) / 3) Q a

/-- Exact Krasikov–Lagarias level-`k` optimal LP exponent `α*(k) := sSup {α | HasKrasikovDualCert k α}`. -/
noncomputable def alphaStar (k : ℕ) : ℝ :=
  sSup {α : ℝ | HasKrasikovDualCert k α}

private theorem three_pow_odd23 (k : ℕ) : 3 ^ k % 2 = 1 :=
  odd_pow_odd (by decide) k

private theorem two_mul_inv2Step23 (k : ℕ) : 2 * inv2Step k = 3 ^ k + 1 := by
  unfold inv2Step; have := three_pow_odd23 k; omega

private theorem two_mul_inv2Step23_mod (k n : ℕ) :
    (2 * (inv2Step k * n % 3 ^ k)) % 3 ^ k = n % 3 ^ k := by
  have h : inv2Step k = inv2StepP 3 k := rfl
  rw [h]; exact two_mul_inv2StepP_mod (by decide) k n

private theorem inv2Step23_mul_two_mod (k n : ℕ) :
    (inv2Step k * ((2 * n) % 3 ^ k)) % 3 ^ k = n % 3 ^ k := by
  have h : inv2Step k = inv2StepP 3 k := rfl
  rw [h]; exact inv2StepP_mul_two_mod (by decide) k n

private theorem nonMult3Set_nonempty {k : ℕ} (hk : 2 ≤ k) : (nonMult3Set k).Nonempty := by
  refine ⟨1, ?_⟩
  simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
  have h1 : 1 < 3 ^ k := calc 1 < 3 ^ 2 := by decide
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  exact ⟨h1, by decide⟩

private theorem two_mul_mem_nonMult3 {k a : ℕ} (hk : 1 ≤ k) (ha : a ∈ nonMult3Set k) :
    (2 * a) % 3 ^ k ∈ nonMult3Set k := by
  simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
  exact ⟨Nat.mod_lt _ (by positivity), two_mul_mod_ne_zero_of_odd (by decide) hk ha.2⟩

private theorem inv2_mul_mem_nonMult3 {k c : ℕ} (hk : 1 ≤ k) (hc : c ∈ nonMult3Set k) :
    (inv2Step k * c) % 3 ^ k ∈ nonMult3Set k := by
  simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hc ⊢
  have h : inv2Step k = inv2StepP 3 k := rfl
  rw [h]
  exact ⟨Nat.mod_lt _ (by positivity), inv2_mul_mod_ne_zero_of_odd (by decide) hk hc.2⟩

private theorem lift_mem_nonMult3 {k r j : ℕ} (hk : 2 ≤ k) (hr : r ∈ nonMult3Set (k - 1)) (hj : j < 3) :
    r + j * 3 ^ (k - 1) ∈ nonMult3Set k := by
  simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr ⊢
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpow2 : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  refine ⟨by rw [hpow]; nlinarith, ?_⟩
  rw [hpow2, show r + j * (3 * 3 ^ (k - 2)) = r + 3 * (j * 3 ^ (k - 2)) by ring,
    Nat.add_mul_mod_self_left]
  exact hr.2

private theorem dualMinReal_le (k : ℕ) (Q : ℕ → ℝ) (r : ℕ) {j : ℕ} (hj : j < 3) :
    dualMinReal k Q r ≤ Q (r + j * 3 ^ (k - 1)) := by
  unfold dualMinReal
  interval_cases j
  · simp
  · simp
  · exact le_trans (min_le_right (Q r) _) (min_le_right (Q (r + 3 ^ (k - 1))) (Q (r + 2 * 3 ^ (k - 1))))

private theorem dualMinReal_natCast (k : ℕ) (Q : ℕ → ℕ) (r : ℕ) :
    dualMinReal k (fun x => (Q x : ℝ)) r = (dualMin k Q r : ℝ) := by
  unfold dualMinReal dualMin
  simp [Nat.cast_min]

private theorem dualMReal_natCast (k : ℕ) (Q : ℕ → ℕ) (a : ℕ) :
    dualMReal k (fun x => (Q x : ℝ)) a = (dualM k Q a : ℝ) := by
  unfold dualMReal dualM
  split_ifs
  · exact dualMinReal_natCast k Q _
  · simp

private theorem sum_two_mul_nonMult3 {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ a ∈ nonMult3Set k, f ((2 * a) % 3 ^ k) = ∑ a ∈ nonMult3Set k, f a := by
  refine Finset.sum_bij (fun a _ => (2 * a) % 3 ^ k) ?_ ?_ ?_ ?_
  · intro a ha; exact two_mul_mem_nonMult3 hk ha
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    have h := congrArg (fun z => (inv2Step k * z) % 3 ^ k) heq
    rw [inv2Step23_mul_two_mod, inv2Step23_mul_two_mod, Nat.mod_eq_of_lt ha₁.1, Nat.mod_eq_of_lt ha₂.1] at h
    exact h
  · intro b hb
    refine ⟨(inv2Step k * b) % 3 ^ k, inv2_mul_mem_nonMult3 hk hb, ?_⟩
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hb
    rw [two_mul_inv2Step23_mod, Nat.mod_eq_of_lt hb.1]
  · intro _ _; rfl

private theorem sum_lifts_nonMult3 {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    ∑ r ∈ nonMult3Set (k - 1), ∑ j ∈ Finset.range 3, f (r + j * 3 ^ (k - 1)) =
      ∑ a ∈ nonMult3Set k, f a := by
  set M1 := 3 ^ (k - 1)
  have hM1_pos : 0 < M1 := by positivity
  have hpow : 3 ^ k = 3 * M1 := by
    dsimp only [M1]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpow2 : M1 = 3 * 3 ^ (k - 2) := by
    dsimp only [M1]; conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun x _ => x.1 + x.2 * M1) ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_product.mp hx with ⟨hr, hj⟩
    exact lift_mem_nonMult3 hk hr (Finset.mem_range.mp hj)
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_product, nonMult3Set, Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    have h1 : x₁.1 = x₂.1 := by
      have := congrArg (· % M1) heq
      rw [mul_comm x₁.2 M1, mul_comm x₂.2 M1, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx₁.1.1, Nat.mod_eq_of_lt hx₂.1.1] at this
      exact this
    exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_right hM1_pos (by linarith))
  · intro a ha
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
    refine ⟨(a % M1, a / M1), ?_, by have := Nat.div_add_mod a M1; linarith⟩
    simp only [Finset.mem_product, nonMult3Set, Finset.mem_filter, Finset.mem_range]
    have hm : (a % M1) % 3 = a % 3 := by rw [hpow2]; exact Nat.mod_mul_right_mod _ _ _
    have hlt3 : a < M1 * 3 := by rw [mul_comm, ← hpow]; exact ha.1
    exact ⟨⟨Nat.mod_lt _ hM1_pos, by omega⟩, Nat.div_lt_of_lt_mul hlt3⟩
  · intro _ _; rfl

private theorem sum_active_nonMult3 {k : ℕ} (hk : 2 ≤ k) (g : ℕ → ℝ) :
    ∑ a ∈ nonMult3Set k,
        (if ((2 * a) % 3 ^ k) % 3 = 1 ∧ (((2 * a) % 3 ^ k - 1) / 3) % 3 ≠ 0
         then g (((2 * a) % 3 ^ k - 1) / 3) else 0) =
      ∑ r ∈ nonMult3Set (k - 1), g r := by
  set M := 3 ^ k
  set M1 := 3 ^ (k - 1)
  have hpow : M = 3 * M1 := by
    dsimp only [M, M1]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ => ((2 * a) % M - 1) / 3) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, nonMult3Set, Finset.mem_range] at ha ⊢
    have hlt : (2 * a) % M < 3 * M1 := by rw [← hpow]; exact Nat.mod_lt _ (by positivity)
    exact ⟨by dsimp only [M1] at hlt; omega, ha.2.2⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter, nonMult3Set, Finset.mem_range] at ha₁ ha₂
    have hta : (2 * a₁) % M = (2 * a₂) % M := by omega
    have h := congrArg (fun z => (inv2Step k * z) % M) hta
    rw [inv2Step23_mul_two_mod, inv2Step23_mul_two_mod, Nat.mod_eq_of_lt ha₁.1.1, Nat.mod_eq_of_lt ha₂.1.1] at h
    exact h
  · intro r hr
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr
    set a := (inv2Step k * (3 * r + 1)) % M
    have hr_M1 : r < M1 := hr.1
    have h3r_lt : 3 * r + 1 < M := by rw [hpow]; omega
    have h2a : (2 * a) % M = 3 * r + 1 := by
      dsimp only [a]; rw [two_mul_inv2Step23_mod, Nat.mod_eq_of_lt h3r_lt]
    have ha_mem : a ∈ (nonMult3Set k).filter (fun a => ((2 * a) % M) % 3 = 1 ∧ (((2 * a) % M - 1) / 3) % 3 ≠ 0) := by
      simp only [Finset.mem_filter, nonMult3Set, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt _ (by positivity), ?_⟩, by rw [h2a]; omega, by rw [h2a]; omega⟩
      have h : inv2Step k = inv2StepP 3 k := rfl
      dsimp only [a]; rw [h]
      exact inv2_mul_mod_ne_zero_of_odd (by decide) (by omega) (by omega)
    exact ⟨a, ha_mem, by rw [h2a]; omega⟩
  · intro _ _; rfl

/-- **Exact Transfer-Operator Equivalence (`HasKrasikovDualCert k α ↔ ∃ Q ≥ 0, T_k(α) Q > Q`):**
for EVERY `k ≥ 2` and EVERY real `α`, a `ℕ`-valued Krasikov–Lagarias dual certificate `(Q, D, A, B, E)`
exists if and only if there is a nonnegative real vector `Q` strictly sub-invariant under `transferOp k α`. -/
theorem krasikov_dual_cert_iff_transferOp {k : ℕ} (hk : 2 ≤ k) (α : ℝ) :
    HasKrasikovDualCert k α ↔
      ∃ Q : ℕ → ℝ, (∀ a ∈ nonMult3Set k, 0 ≤ Q a) ∧
        (∀ a ∈ nonMult3Set k, Q a < transferOp k α Q a) := by
  constructor
  · rintro ⟨Q, D, A, B, E, hD, hE, hA, hB, hdual⟩
    refine ⟨fun a => (Q a : ℝ), fun a _ => Nat.cast_nonneg _, fun a ha => ?_⟩
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hER : (0 : ℝ) < E := by exact_mod_cast hE
    have hnat : (D : ℝ) * (Q a : ℝ) + (E : ℝ) ≤
        (A : ℝ) * (dualM k Q a : ℝ) + (B : ℝ) * (Q ((2 * a) % 3 ^ k) : ℝ) := by exact_mod_cast hdual a ha
    have hdiv : (Q a : ℝ) + (E : ℝ) / (D : ℝ) ≤
        ((A : ℝ) / (D : ℝ)) * (dualM k Q a : ℝ) + ((B : ℝ) / (D : ℝ)) * (Q ((2 * a) % 3 ^ k) : ℝ) := by
      have h1 := (div_le_div_iff_of_pos_right hDR).mpr hnat
      have hne := ne_of_gt hDR
      have hL : ((D : ℝ) * (Q a : ℝ) + (E : ℝ)) / (D : ℝ) = (Q a : ℝ) + (E : ℝ) / (D : ℝ) := by field_simp
      have hR : ((A : ℝ) * (dualM k Q a : ℝ) + (B : ℝ) * (Q ((2 * a) % 3 ^ k) : ℝ)) / (D : ℝ) =
          ((A : ℝ) / (D : ℝ)) * (dualM k Q a : ℝ) + ((B : ℝ) / (D : ℝ)) * (Q ((2 * a) % 3 ^ k) : ℝ) := by field_simp
      linarith
    have h1 := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (dualM k Q a))
    have h2 := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (Q ((2 * a) % 3 ^ k)))
    have hpos : 0 < (E : ℝ) / (D : ℝ) := div_pos hER hDR
    unfold transferOp
    rw [dualMReal_natCast]
    linarith
  · rintro ⟨Q, hQ_nn, hstrict⟩
    have hne : (nonMult3Set k).Nonempty := nonMult3Set_nonempty hk
    set ε : ℝ := (nonMult3Set k).inf' hne (fun a => transferOp k α Q a - Q a)
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro a ha; linarith [hstrict a ha]
    have hε_le : ∀ a ∈ nonMult3Set k, ε ≤ transferOp k α Q a - Q a :=
      fun a ha => Finset.inf'_le (fun x => transferOp k α Q x - Q x) ha
    set C : ℝ := 1 + ((3 : ℝ) / 2) ^ α + (2 : ℝ) ^ (-α)
    have hC_ge1 : 1 ≤ C := by
      dsimp only [C]
      have h1 : (0 : ℝ) ≤ ((3 : ℝ) / 2) ^ α := by positivity
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-α) := by positivity
      linarith
    have hC_pos : 0 < C := by linarith
    set N : ℕ := Nat.ceil (4 * C / ε) + 1
    have hN_ge : 4 * C / ε ≤ (N : ℝ) := by
      have := Nat.le_ceil (4 * C / ε); dsimp only [N]; push_cast; linarith
    have hN_pos : (0 : ℝ) < N := by
      have : 0 < 4 * C / ε := by positivity
      linarith
    have hNε : 4 * C ≤ (N : ℝ) * ε := by
      have := (div_le_iff₀ hε_pos).mp hN_ge; linarith
    set Qnat : ℕ → ℕ := fun a => Nat.floor ((N : ℝ) * Q a)
    have hQnat_le : ∀ a ∈ nonMult3Set k, (Qnat a : ℝ) ≤ (N : ℝ) * Q a := fun a ha =>
      Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (hQ_nn a ha))
    have hQnat_ge : ∀ a ∈ nonMult3Set k, (N : ℝ) * Q a - 1 ≤ (Qnat a : ℝ) := fun a _ => by
      have := Nat.lt_floor_add_one ((N : ℝ) * Q a); dsimp only [Qnat]; linarith
    have hdualM_ge : ∀ a ∈ nonMult3Set k,
        (N : ℝ) * dualMReal k Q a - 1 ≤ (dualM k Qnat a : ℝ) := by
      intro a _
      rw [← dualMReal_natCast]
      unfold dualMReal
      split_ifs with hact
      · set r := ((2 * a) % 3 ^ k - 1) / 3
        have hr_mem : r ∈ nonMult3Set (k - 1) := by
          simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
          have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          have hlt : (2 * a) % 3 ^ k < 3 * 3 ^ (k - 1) := by rw [← hpow]; exact Nat.mod_lt _ (by positivity)
          exact ⟨by omega, hact.2⟩
        unfold dualMinReal
        have h0 : (N : ℝ) * dualMinReal k Q r - 1 ≤ (Qnat r : ℝ) := by
          have h1 := hQnat_ge r (by simpa using lift_mem_nonMult3 hk hr_mem (by decide : 0 < 3))
          have h2 : dualMinReal k Q r ≤ Q r := min_le_left _ _
          have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hN_pos)
          linarith
        have h1 : (N : ℝ) * dualMinReal k Q r - 1 ≤ (Qnat (r + 3 ^ (k - 1)) : ℝ) := by
          have ha1 := hQnat_ge (r + 3 ^ (k - 1)) (by simpa using lift_mem_nonMult3 hk hr_mem (by decide : 1 < 3))
          have h2 : dualMinReal k Q r ≤ Q (r + 3 ^ (k - 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
          have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hN_pos)
          linarith
        have h2 : (N : ℝ) * dualMinReal k Q r - 1 ≤ (Qnat (r + 2 * 3 ^ (k - 1)) : ℝ) := by
          have ha2 := hQnat_ge (r + 2 * 3 ^ (k - 1)) (lift_mem_nonMult3 hk hr_mem (by decide : 2 < 3))
          have h2' : dualMinReal k Q r ≤ Q (r + 2 * 3 ^ (k - 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
          have h3 := mul_le_mul_of_nonneg_left h2' (le_of_lt hN_pos)
          linarith
        exact le_min h0 (le_min h1 h2)
      · linarith
    have hmargin : ∀ a ∈ nonMult3Set k,
        (Qnat a : ℝ) + 3 ≤ ((3 : ℝ) / 2) ^ α * (dualM k Qnat a : ℝ) + (2 : ℝ) ^ (-α) * (Qnat ((2 * a) % 3 ^ k) : ℝ) := by
      intro a ha
      have h2a_mem : (2 * a) % 3 ^ k ∈ nonMult3Set k := two_mul_mem_nonMult3 (by omega) ha
      have h1 := hQnat_le a ha
      have h2 := hdualM_ge a ha
      have h3 := hQnat_ge ((2 * a) % 3 ^ k) h2a_mem
      have h4 := hε_le a ha
      have h5 := mul_le_mul_of_nonneg_left h4 (le_of_lt hN_pos)
      have hA_nn : (0 : ℝ) ≤ ((3 : ℝ) / 2) ^ α := by positivity
      have hB_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-α) := by positivity
      have hmA := mul_le_mul_of_nonneg_left h2 hA_nn
      have hmB := mul_le_mul_of_nonneg_left h3 hB_nn
      unfold transferOp at h5
      dsimp only [C] at hNε hC_ge1
      linarith
    set M_Q : ℕ := (∑ a ∈ nonMult3Set k, Qnat a) + 1
    set D : ℕ := M_Q + 1
    set A : ℕ := Nat.floor ((D : ℝ) * ((3 : ℝ) / 2) ^ α)
    set B : ℕ := Nat.floor ((D : ℝ) * (2 : ℝ) ^ (-α))
    have hD_pos : 0 < D := Nat.succ_pos _
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD_pos
    have hQnat_le_D : ∀ a ∈ nonMult3Set k, (Qnat a : ℝ) ≤ (D : ℝ) := fun a ha => by
      have h1 : Qnat a ≤ M_Q := le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha) (Nat.le_succ _)
      have h2 : Qnat a ≤ D := le_trans h1 (Nat.le_succ _)
      exact_mod_cast h2
    have hdualM_le_D : ∀ a ∈ nonMult3Set k, (dualM k Qnat a : ℝ) ≤ (D : ℝ) := by
      intro a _
      unfold dualM
      split_ifs with hact
      · set r := ((2 * a) % 3 ^ k - 1) / 3
        have hr_mem : r ∈ nonMult3Set (k - 1) := by
          simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
          have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          have hlt : (2 * a) % 3 ^ k < 3 * 3 ^ (k - 1) := by rw [← hpow]; exact Nat.mod_lt _ (by positivity)
          exact ⟨by omega, hact.2⟩
        have hmin_le : dualMin k Qnat r ≤ Qnat r := min_le_left _ _
        have hrm : r ∈ nonMult3Set k := by simpa using lift_mem_nonMult3 hk hr_mem (by decide : 0 < 3)
        exact le_trans (by exact_mod_cast hmin_le) (hQnat_le_D r hrm)
      · simp
    refine ⟨Qnat, D, A, B, 1, hD_pos, Nat.one_pos, ?_, ?_, ?_⟩
    · rw [div_le_iff₀ hDR]
      have := Nat.floor_le (show 0 ≤ (D : ℝ) * ((3 : ℝ) / 2) ^ α by positivity)
      dsimp only [A]; linarith
    · rw [div_le_iff₀ hDR]
      have := Nat.floor_le (show 0 ≤ (D : ℝ) * (2 : ℝ) ^ (-α) by positivity)
      dsimp only [B]; linarith
    · intro a ha
      have h2a_mem : (2 * a) % 3 ^ k ∈ nonMult3Set k := two_mul_mem_nonMult3 (by omega) ha
      have hA_ge : (D : ℝ) * ((3 : ℝ) / 2) ^ α - 1 ≤ (A : ℝ) := by
        have := Nat.lt_floor_add_one ((D : ℝ) * ((3 : ℝ) / 2) ^ α); dsimp only [A]; linarith
      have hB_ge : (D : ℝ) * (2 : ℝ) ^ (-α) - 1 ≤ (B : ℝ) := by
        have := Nat.lt_floor_add_one ((D : ℝ) * (2 : ℝ) ^ (-α)); dsimp only [B]; linarith
      have hm := mul_le_mul_of_nonneg_left (hmargin a ha) (le_of_lt hDR)
      have hmA := mul_le_mul_of_nonneg_right hA_ge (Nat.cast_nonneg (dualM k Qnat a))
      have hmB := mul_le_mul_of_nonneg_right hB_ge (Nat.cast_nonneg (Qnat ((2 * a) % 3 ^ k)))
      have hDM := hdualM_le_D a ha
      have hQ2 := hQnat_le_D ((2 * a) % 3 ^ k) h2a_mem
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
      have hreal : ((D * Qnat a + 1 : ℕ) : ℝ) ≤ ((A * dualM k Qnat a + B * Qnat ((2 * a) % 3 ^ k) : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hreal

/-- **Randomized Policy Upper Envelope & Deterministic Argmin Attainment:**
for every randomized policy `s` (`s r j ≥ 0`, `s r 0 + s r 1 + s r 2 = 1`),
`transferOp k α Q a ≤ policyOp k α s Q a` pointwise, and there exists a deterministic
policy `s*` (taking values in `{0, 1}`) attaining exact equality everywhere. -/
theorem transferOp_le_policyOp {k : ℕ} (α : ℝ) (Q : ℕ → ℝ) :
    (∀ (s : ℕ → ℕ → ℝ),
      (∀ r j, j < 3 → 0 ≤ s r j) → (∀ r, s r 0 + s r 1 + s r 2 = 1) →
      ∀ a : ℕ, transferOp k α Q a ≤ policyOp k α s Q a) ∧
    (∃ s : ℕ → ℕ → ℝ,
      (∀ r j, j < 3 → 0 ≤ s r j) ∧ (∀ r, s r 0 + s r 1 + s r 2 = 1) ∧
      ∀ a : ℕ, transferOp k α Q a = policyOp k α s Q a) := by
  constructor
  · intro s hs_nn hs_sum a
    unfold transferOp policyOp dualMReal
    have hA_nn : (0 : ℝ) ≤ ((3 : ℝ) / 2) ^ α := by positivity
    split_ifs with hact
    · set r := ((2 * a) % 3 ^ k - 1) / 3
      set M1 := 3 ^ (k - 1)
      have h0 : dualMinReal k Q r ≤ Q r := min_le_left _ _
      have h1 : dualMinReal k Q r ≤ Q (r + M1) := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : dualMinReal k Q r ≤ Q (r + 2 * M1) := le_trans (min_le_right _ _) (min_le_right _ _)
      have hcomb : dualMinReal k Q r ≤ s r 0 * Q r + s r 1 * Q (r + M1) + s r 2 * Q (r + 2 * M1) := by
        have m0 := mul_le_mul_of_nonneg_left h0 (hs_nn r 0 (by decide))
        have m1 := mul_le_mul_of_nonneg_left h1 (hs_nn r 1 (by decide))
        have m2 := mul_le_mul_of_nonneg_left h2 (hs_nn r 2 (by decide))
        have hs1 := hs_sum r
        have hrew : (s r 0 + s r 1 + s r 2) * dualMinReal k Q r = dualMinReal k Q r := by rw [hs1, one_mul]
        linarith
      have hm := mul_le_mul_of_nonneg_left hcomb hA_nn
      linarith
    · exact le_refl _
  · set M1 := 3 ^ (k - 1)
    let pick : ℕ → ℕ := fun r =>
      if Q r ≤ Q (r + M1) ∧ Q r ≤ Q (r + 2 * M1) then 0
      else if Q (r + M1) ≤ Q (r + 2 * M1) then 1
      else 2
    let s : ℕ → ℕ → ℝ := fun r j => if pick r = j then 1 else 0
    refine ⟨s, ?_, ?_, ?_⟩
    · intro r j _; dsimp only [s]; split_ifs <;> norm_num
    · intro r
      dsimp only [s, pick]
      by_cases hc0 : Q r ≤ Q (r + M1) ∧ Q r ≤ Q (r + 2 * M1)
      · simp [hc0]
      · by_cases hc1 : Q (r + M1) ≤ Q (r + 2 * M1)
        · simp [hc0, hc1]
        · simp [hc0, hc1]
    · intro a
      unfold transferOp policyOp dualMReal
      split_ifs with hact
      · congr 1; congr 1
        set r := ((2 * a) % 3 ^ k - 1) / 3
        unfold dualMinReal
        dsimp only [s, pick, M1]
        by_cases hc0 : Q r ≤ Q (r + 3 ^ (k - 1)) ∧ Q r ≤ Q (r + 2 * 3 ^ (k - 1))
        · simp only [hc0, and_self, ↓reduceIte, zero_ne_one, OfNat.zero_ne_ofNat, one_mul, zero_mul, add_zero]
          exact min_eq_left (le_min hc0.1 hc0.2)
        · by_cases hc1 : Q (r + 3 ^ (k - 1)) ≤ Q (r + 2 * 3 ^ (k - 1))
          · have hlt : Q (r + 3 ^ (k - 1)) < Q r := by
              by_contra hge; exact hc0 ⟨not_lt.mp hge, le_trans (not_lt.mp hge) hc1⟩
            simp only [hc0, hc1, ↓reduceIte, one_ne_zero, OfNat.one_ne_ofNat, one_mul, zero_mul, zero_add, add_zero]
            rw [min_eq_left hc1, min_eq_right (le_of_lt hlt)]
          · have hlt1 : Q (r + 2 * 3 ^ (k - 1)) < Q (r + 3 ^ (k - 1)) := not_le.mp hc1
            have hlt0 : Q (r + 2 * 3 ^ (k - 1)) < Q r := by
              by_contra hge; exact hc0 ⟨le_trans (not_lt.mp hge) (le_of_lt hlt1), not_lt.mp hge⟩
            simp only [hc0, hc1, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_mul, zero_mul, zero_add]
            rw [min_eq_right (le_of_lt hlt1), min_eq_right (le_of_lt hlt0)]
      · rfl

/-- **Tao's `3`-Adic Linear Operator as Exact `avg`-Linearization of `T_k(1)`:**
`transferOp k 1 Q a ≤ taoAvgOp k Q a` pointwise for every `Q`, and `taoAvgOp k` strictly conserves
total `L^1` mass `∑_{a ∈ R_k} taoAvgOp k Q a = ∑_{a ∈ R_k} Q a`. -/
theorem transferOp_one_le_taoAvgOp {k : ℕ} (hk : 2 ≤ k) (Q : ℕ → ℝ) :
    (∀ a : ℕ, transferOp k 1 Q a ≤ taoAvgOp k Q a) ∧
    (∑ a ∈ nonMult3Set k, taoAvgOp k Q a = ∑ a ∈ nonMult3Set k, Q a) := by
  constructor
  · exact (transferOp_le_policyOp (k := k) 1 Q).1 (fun _ _ => (1 : ℝ) / 3)
      (fun _ _ _ => by norm_num) (fun _ => by norm_num)
  · unfold taoAvgOp policyOp
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA : ((3 : ℝ) / 2) ^ (1 : ℝ) = (3 : ℝ) / 2 := Real.rpow_one _
    have hB : (2 : ℝ) ^ (-(1 : ℝ)) = (1 : ℝ) / 2 := by rw [Real.rpow_neg_one, one_div]
    rw [hA, hB, sum_two_mul_nonMult3 (by omega) Q]
    have hact_sum :
        ∑ a ∈ nonMult3Set k,
          (if ((2 * a) % 3 ^ k) % 3 = 1 ∧ (((2 * a) % 3 ^ k - 1) / 3) % 3 ≠ 0 then
            (1 : ℝ) / 3 * Q (((2 * a) % 3 ^ k - 1) / 3) +
            (1 : ℝ) / 3 * Q (((2 * a) % 3 ^ k - 1) / 3 + 3 ^ (k - 1)) +
            (1 : ℝ) / 3 * Q (((2 * a) % 3 ^ k - 1) / 3 + 2 * 3 ^ (k - 1))
          else 0) =
        ((1 : ℝ) / 3) * ∑ a ∈ nonMult3Set k, Q a := by
      rw [sum_active_nonMult3 hk (fun r =>
        (1 : ℝ) / 3 * Q r + (1 : ℝ) / 3 * Q (r + 3 ^ (k - 1)) + (1 : ℝ) / 3 * Q (r + 2 * 3 ^ (k - 1)))]
      rw [← sum_lifts_nonMult3 hk Q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.zero_mul, Nat.one_mul, add_zero]
      ring
    rw [hact_sum]; ring

/-- **Collatz–Wielandt Minimax Policy Weak Duality:**
for any randomized policy `s` (`s r j ≥ 0`, `∑_{j < 3} s r j = 1`) and any nonnegative primal
vector `v` with positive total mass on `nonMult3Set k`, if `(M_{k, s}(α))^T v ≤ v` everywhere on
`nonMult3Set k`, then `¬ HasKrasikovDualCert k α`. -/
theorem collatz_wielandt_policy_weak_duality {k : ℕ} {α : ℝ} (hk : 2 ≤ k)
    {s : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hs_nn : ∀ r ∈ nonMult3Set (k - 1), ∀ j < 3, 0 ≤ s r j)
    (hs_sum : ∀ r ∈ nonMult3Set (k - 1), s r 0 + s r 1 + s r 2 = 1)
    (hv_nn : ∀ c ∈ nonMult3Set k, 0 ≤ v c)
    (hv_pos : 0 < ∑ c ∈ nonMult3Set k, v c)
    (hsub : ∀ c ∈ nonMult3Set k, policyAdjointOp k α s v c ≤ v c) :
    ¬ HasKrasikovDualCert k α := by
  set s' : ℕ → ℕ → ℝ := fun r j => s r j * v ((inv2Step k * (3 * r + 1)) % 3 ^ k)
  apply krasikov_dual_cert_weak_duality hk hv_nn hv_pos (s := s')
  · intro r hr j hj
    have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hmem : (inv2Step k * (3 * r + 1)) % 3 ^ k ∈ nonMult3Set k := by
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr ⊢
      have h : inv2Step k = inv2StepP 3 k := rfl
      rw [h]
      exact ⟨Nat.mod_lt _ (by positivity), inv2_mul_mod_ne_zero_of_odd (by decide) (by omega) (by omega)⟩
    exact mul_nonneg (hs_nn r hr j hj) (hv_nn _ hmem)
  · intro r hr
    dsimp only [s']
    have h := hs_sum r hr
    have heq : s r 0 * v ((inv2Step k * (3 * r + 1)) % 3 ^ k) +
        s r 1 * v ((inv2Step k * (3 * r + 1)) % 3 ^ k) +
        s r 2 * v ((inv2Step k * (3 * r + 1)) % 3 ^ k) =
        (s r 0 + s r 1 + s r 2) * v ((inv2Step k * (3 * r + 1)) % 3 ^ k) := by ring
    rw [heq, h, one_mul]
  · intro c hc
    exact hsub c hc

private theorem rpow_add_le_add_rpow {x y θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (x + y) ^ θ ≤ x ^ θ + y ^ θ := by
  by_cases hxy : x + y = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0; simp [Real.zero_rpow (ne_of_gt hθ0)]
  · have hpos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy)
    have hpow_pos : 0 < (x + y) ^ θ := Real.rpow_pos_of_pos hpos θ
    have hu_le : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≤ u ^ θ := by
      intro u hu0 hu1
      by_cases hu : u = 0
      · subst hu; simp [Real.zero_rpow (ne_of_gt hθ0)]
      · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
        calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
          _ ≤ u ^ θ := Real.rpow_le_rpow_of_exponent_ge hup hu1 hθ1
    have h1 := hu_le (x / (x + y)) (div_nonneg hx (le_of_lt hpos)) ((div_le_one hpos).mpr (by linarith))
    have h2 := hu_le (y / (x + y)) (div_nonneg hy (le_of_lt hpos)) ((div_le_one hpos).mpr (by linarith))
    rw [Real.div_rpow hx (le_of_lt hpos) θ] at h1
    rw [Real.div_rpow hy (le_of_lt hpos) θ] at h2
    have hsum1 : x / (x + y) + y / (x + y) = 1 := by
      rw [← add_div, div_self (ne_of_gt hpos)]
    have hsum2 : (1 : ℝ) ≤ (x ^ θ + y ^ θ) / (x + y) ^ θ := by
      rw [add_div]; linarith
    exact (one_le_div hpow_pos).mp hsum2

/-- **Exact Hölder / Subadditivity Downward Closure in `α` on `(0, ∞)`:**
if `0 < α₁ ≤ α₂` and `HasKrasikovDualCert k α₂`, then `Q'(a) := Q(a)^(α₁ / α₂)` strictly
satisfies `Q' < transferOp k α₁ Q'`, hence `HasKrasikovDualCert k α₁`. -/
theorem krasikov_dual_cert_downward_closed {k : ℕ} {α₁ α₂ : ℝ} (hk : 2 ≤ k)
    (h1 : 0 < α₁) (hle : α₁ ≤ α₂) (hcert : HasKrasikovDualCert k α₂) :
    HasKrasikovDualCert k α₁ := by
  rw [krasikov_dual_cert_iff_transferOp hk] at hcert ⊢
  rcases hcert with ⟨Q, hQ_nn, hstrict⟩
  have h2 : 0 < α₂ := lt_of_lt_of_le h1 hle
  set θ : ℝ := α₁ / α₂
  have hθ0 : 0 < θ := div_pos h1 h2
  have hθ1 : θ ≤ 1 := (div_le_one h2).mpr hle
  have hθα : α₂ * θ = α₁ := by dsimp only [θ]; field_simp
  refine ⟨fun a => (Q a) ^ θ, fun a ha => Real.rpow_nonneg (hQ_nn a ha) θ, ?_⟩
  intro a ha
  have h2a_mem : (2 * a) % 3 ^ k ∈ nonMult3Set k := two_mul_mem_nonMult3 (by omega) ha
  have hstep : (Q a) ^ θ < (transferOp k α₂ Q a) ^ θ :=
    Real.rpow_lt_rpow (hQ_nn a ha) (hstrict a ha) hθ0
  have hdM_nn : 0 ≤ dualMReal k Q a := by
    unfold dualMReal
    split_ifs with hact
    · set r := ((2 * a) % 3 ^ k - 1) / 3
      have hr_mem : r ∈ nonMult3Set (k - 1) := by
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
        have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hlt : (2 * a) % 3 ^ k < 3 * 3 ^ (k - 1) := by rw [← hpow]; exact Nat.mod_lt _ (by positivity)
        exact ⟨by omega, hact.2⟩
      unfold dualMinReal
      exact le_min (hQ_nn _ (by simpa using lift_mem_nonMult3 hk hr_mem (by decide : 0 < 3)))
        (le_min (hQ_nn _ (by simpa using lift_mem_nonMult3 hk hr_mem (by decide : 1 < 3)))
          (hQ_nn _ (lift_mem_nonMult3 hk hr_mem (by decide : 2 < 3))))
    · exact le_refl 0
  have hdM_rpow : (dualMReal k Q a) ^ θ = dualMReal k (fun x => (Q x) ^ θ) a := by
    unfold dualMReal
    split_ifs with hact
    · set r := ((2 * a) % 3 ^ k - 1) / 3
      have hr_mem : r ∈ nonMult3Set (k - 1) := by
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
        have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hlt : (2 * a) % 3 ^ k < 3 * 3 ^ (k - 1) := by rw [← hpow]; exact Nat.mod_lt _ (by positivity)
        exact ⟨by omega, hact.2⟩
      unfold dualMinReal
      have h0 := hQ_nn _ (by simpa using lift_mem_nonMult3 hk hr_mem (by decide : 0 < 3))
      have h1' := hQ_nn _ (by simpa using lift_mem_nonMult3 hk hr_mem (by decide : 1 < 3))
      have h2' := hQ_nn _ (lift_mem_nonMult3 hk hr_mem (by decide : 2 < 3))
      have hmin_rpow : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (min x y) ^ θ = min (x ^ θ) (y ^ θ) := by
        intro x y hx hy
        rcases le_total x y with hxy | hyx
        · rw [min_eq_left hxy, min_eq_left (Real.rpow_le_rpow hx hxy (le_of_lt hθ0))]
        · rw [min_eq_right hyx, min_eq_right (Real.rpow_le_rpow hy hyx (le_of_lt hθ0))]
      rw [hmin_rpow _ _ h0 (le_min h1' h2'), hmin_rpow _ _ h1' h2']
    · exact Real.zero_rpow (ne_of_gt hθ0)
  have hsub : (transferOp k α₂ Q a) ^ θ ≤ transferOp k α₁ (fun x => (Q x) ^ θ) a := by
    unfold transferOp
    have ht1 : 0 ≤ ((3 : ℝ) / 2) ^ α₂ * dualMReal k Q a := mul_nonneg (by positivity) hdM_nn
    have ht2 : 0 ≤ (2 : ℝ) ^ (-α₂) * Q ((2 * a) % 3 ^ k) := mul_nonneg (by positivity) (hQ_nn _ h2a_mem)
    calc (((3 : ℝ) / 2) ^ α₂ * dualMReal k Q a + (2 : ℝ) ^ (-α₂) * Q ((2 * a) % 3 ^ k)) ^ θ
        ≤ (((3 : ℝ) / 2) ^ α₂ * dualMReal k Q a) ^ θ + ((2 : ℝ) ^ (-α₂) * Q ((2 * a) % 3 ^ k)) ^ θ :=
          rpow_add_le_add_rpow ht1 ht2 hθ0 hθ1
      _ = (((3 : ℝ) / 2) ^ α₂) ^ θ * (dualMReal k Q a) ^ θ + ((2 : ℝ) ^ (-α₂)) ^ θ * (Q ((2 * a) % 3 ^ k)) ^ θ := by
          rw [Real.mul_rpow (by positivity) hdM_nn, Real.mul_rpow (by positivity) (hQ_nn _ h2a_mem)]
      _ = ((3 : ℝ) / 2) ^ α₁ * dualMReal k (fun x => (Q x) ^ θ) a + (2 : ℝ) ^ (-α₁) * (Q ((2 * a) % 3 ^ k)) ^ θ := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2), hθα,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show -α₂ * θ = -α₁ by linarith, hdM_rpow]
  exact lt_of_lt_of_le hstep hsub

private theorem krasikov_dual_cert_open_right {k : ℕ} {α : ℝ} (hk : 2 ≤ k)
    (hcert : HasKrasikovDualCert k α) :
    ∃ δ : ℝ, 0 < δ ∧ HasKrasikovDualCert k (α + δ) := by
  rw [krasikov_dual_cert_iff_transferOp hk] at hcert
  rcases hcert with ⟨Q, hQ_nn, hstrict⟩
  have hne : (nonMult3Set k).Nonempty := nonMult3Set_nonempty hk
  set ε : ℝ := (nonMult3Set k).inf' hne (fun a => transferOp k α Q a - Q a)
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]; intro a ha; linarith [hstrict a ha]
  set M_Q : ℝ := (∑ a ∈ nonMult3Set k, Q a) + 1
  have hMQ_pos : 0 < M_Q := by
    have hnn : 0 ≤ ∑ a ∈ nonMult3Set k, Q a := Finset.sum_nonneg hQ_nn
    linarith
  set δ : ℝ := ε / (2 * (2 : ℝ) ^ (-α) * M_Q)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, (krasikov_dual_cert_iff_transferOp hk (α + δ)).mpr ⟨Q, hQ_nn, ?_⟩⟩
  intro a ha
  have h2a_mem : (2 * a) % 3 ^ k ∈ nonMult3Set k := two_mul_mem_nonMult3 (by omega) ha
  have hQ2_le : Q ((2 * a) % 3 ^ k) ≤ M_Q := by
    have h1 := Finset.single_le_sum hQ_nn h2a_mem
    dsimp only [M_Q]; linarith
  have hε_a : ε ≤ transferOp k α Q a - Q a :=
    Finset.inf'_le (fun x => transferOp k α Q x - Q x) ha
  have hA_le : ((3 : ℝ) / 2) ^ α ≤ ((3 : ℝ) / 2) ^ (α + δ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2negδ : 1 - δ ≤ (2 : ℝ) ^ (-δ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hexp := Real.add_one_le_exp (Real.log 2 * (-δ))
    have hmul : -δ ≤ Real.log 2 * (-δ) := by nlinarith
    linarith
  have hB_ge : (2 : ℝ) ^ (-α) * (1 - δ) ≤ (2 : ℝ) ^ (-(α + δ)) := by
    have hsplit : (2 : ℝ) ^ (-(α + δ)) = (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-δ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left h2negδ (by positivity)
  have hdM_nn : 0 ≤ dualMReal k Q a := by
    unfold dualMReal
    split_ifs with hact
    · set r := ((2 * a) % 3 ^ k - 1) / 3
      have hr_mem : r ∈ nonMult3Set (k - 1) := by
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
        have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hlt : (2 * a) % 3 ^ k < 3 * 3 ^ (k - 1) := by rw [← hpow]; exact Nat.mod_lt _ (by positivity)
        exact ⟨by omega, hact.2⟩
      unfold dualMinReal
      exact le_min (hQ_nn _ (by simpa using lift_mem_nonMult3 hk hr_mem (by decide : 0 < 3)))
        (le_min (hQ_nn _ (by simpa using lift_mem_nonMult3 hk hr_mem (by decide : 1 < 3)))
          (hQ_nn _ (lift_mem_nonMult3 hk hr_mem (by decide : 2 < 3))))
    · exact le_refl 0
  have hmA := mul_le_mul_of_nonneg_right hA_le hdM_nn
  have hmB := mul_le_mul_of_nonneg_right hB_ge (hQ_nn _ h2a_mem)
  have hloss : (2 : ℝ) ^ (-α) * δ * Q ((2 * a) % 3 ^ k) ≤ ε / 2 := by
    have h1 : (2 : ℝ) ^ (-α) * δ * Q ((2 * a) % 3 ^ k) ≤ (2 : ℝ) ^ (-α) * δ * M_Q :=
      mul_le_mul_of_nonneg_left hQ2_le (by positivity)
    have h2 : (2 : ℝ) ^ (-α) * δ * M_Q = ε / 2 := by
      dsimp only [δ]
      have hne1 : (2 : ℝ) ^ (-α) ≠ 0 := ne_of_gt (by positivity)
      have hne2 : M_Q ≠ 0 := ne_of_gt hMQ_pos
      field_simp
    linarith
  unfold transferOp at hε_a ⊢
  linarith

private theorem hasDualCert_k2_43 : HasKrasikovDualCert 2 ((43 : ℝ) / 100) :=
  krasikov_lp_bracket_table_k2_to_k8.1.1

private theorem alphaStar_set_nonempty {k : ℕ} (hk : 2 ≤ k) :
    {α : ℝ | HasKrasikovDualCert k α}.Nonempty :=
  ⟨(43 : ℝ) / 100, krasikov_dual_cert_lift_mono (by decide) hk hasDualCert_k2_43⟩

private theorem alphaStar_set_bddAbove {k : ℕ} (hk : 2 ≤ k) :
    BddAbove {α : ℝ | HasKrasikovDualCert k α} :=
  ⟨1, fun α hα => by
    by_contra hgt
    exact krasikov_lp_all_k_strictly_below_one_real hk (le_of_lt (not_le.mp hgt)) hα⟩

/-- **Exact Open-Interval Threshold Characterization `HasKrasikovDualCert k α ↔ α < alphaStar k`:**
for every `k ≥ 2` and every `α > 0`, `HasKrasikovDualCert k α` holds if and only if `α < alphaStar k`;
furthermore `alphaStar` is monotone nondecreasing in `k ≥ 2` and converges to a limit `L ∈ [43/50, 1]`. -/
theorem krasikov_dual_cert_iff_lt_alphaStar :
    (∀ k : ℕ, 2 ≤ k → ∀ α : ℝ, 0 < α → (HasKrasikovDualCert k α ↔ α < alphaStar k)) ∧
    (∀ k₁ k₂ : ℕ, 2 ≤ k₁ → k₁ ≤ k₂ → alphaStar k₁ ≤ alphaStar k₂) ∧
    (∃ L : ℝ, (43 : ℝ) / 50 ≤ L ∧ L ≤ 1 ∧ Filter.Tendsto alphaStar Filter.atTop (nhds L)) := by
  have hiff : ∀ k : ℕ, 2 ≤ k → ∀ α : ℝ, 0 < α → (HasKrasikovDualCert k α ↔ α < alphaStar k) := by
    intro k hk α hα
    constructor
    · intro hcert
      rcases krasikov_dual_cert_open_right hk hcert with ⟨δ, hδ, hcert'⟩
      have hle : α + δ ≤ alphaStar k := le_csSup (alphaStar_set_bddAbove hk) hcert'
      linarith
    · intro hlt
      rcases exists_lt_of_lt_csSup (alphaStar_set_nonempty hk) hlt with ⟨β, hβ, hαβ⟩
      exact krasikov_dual_cert_downward_closed hk hα (le_of_lt hαβ) hβ
  have hmono : ∀ k₁ k₂ : ℕ, 2 ≤ k₁ → k₁ ≤ k₂ → alphaStar k₁ ≤ alphaStar k₂ := by
    intro k₁ k₂ hk₁ hle
    exact csSup_le_csSup (alphaStar_set_bddAbove (le_trans hk₁ hle)) (alphaStar_set_nonempty hk₁)
      (fun α hα => krasikov_dual_cert_lift_mono hk₁ hle hα)
  refine ⟨hiff, hmono, ?_⟩
  let seq : ℕ → ℝ := fun n => alphaStar (n + 2)
  have hseq_mono : Monotone seq := fun m n hmn => hmono (m + 2) (n + 2) (by omega) (by omega)
  have hseq_bdd : BddAbove (Set.range seq) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact csSup_le (alphaStar_set_nonempty (by omega))
      (fun α hα => by by_contra hgt; exact krasikov_lp_all_k_strictly_below_one_real (by omega) (le_of_lt (not_le.mp hgt)) hα)
  set L : ℝ := ⨆ n, seq n
  have hL_ge : (43 : ℝ) / 50 ≤ L := by
    have h13 : (43 : ℝ) / 50 < alphaStar 13 :=
      (hiff 13 (by decide) ((43 : ℝ) / 50) (by norm_num)).mp krasikov_lagarias_has_dual_cert_13_86
    have hle : seq 11 ≤ L := le_ciSup hseq_bdd 11
    dsimp only [seq] at hle
    linarith
  have hL_le : L ≤ 1 := by
    apply ciSup_le; intro n
    exact csSup_le (alphaStar_set_nonempty (by omega))
      (fun α hα => by by_contra hgt; exact krasikov_lp_all_k_strictly_below_one_real (by omega) (le_of_lt (not_le.mp hgt)) hα)
  have htend_seq : Filter.Tendsto seq Filter.atTop (nhds L) :=
    tendsto_atTop_ciSup hseq_mono hseq_bdd
  have htend : Filter.Tendsto alphaStar Filter.atTop (nhds L) := by
    have hshift : Filter.Tendsto (fun n => alphaStar (n + 2)) Filter.atTop (nhds L) := htend_seq
    exact (Filter.tendsto_add_atTop_iff_nat 2).mp hshift
  exact ⟨L, hL_ge, hL_le, htend⟩

/-- **Anti-Constancy & `×2`-Invariance Impossibility:**
NO `×2`-invariant weight function `Q ((2 * a) % 3^k) = Q a` (in particular, NO constant weight `Q`)
can be a valid Krasikov–Lagarias dual certificate at ANY level `k ≥ 2` and ANY exponent `α ≥ 0`. -/
theorem krasikov_no_x2_invariant_dual_cert {k : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : 0 ≤ α)
    {Q : ℕ → ℕ} {D A B E : ℕ} (hD : 0 < D) (hE : 0 < E)
    (hB : (B : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-α))
    (hinv : ∀ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) = Q a)
    (hdual : ∀ a ∈ nonMult3Set k, D * Q a + E ≤ A * dualM k Q a + B * Q ((2 * a) % 3 ^ k)) :
    False := by
  have h1lt : 1 < 3 ^ k := calc 1 < 3 ^ 2 := by decide
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  have h2lt : 2 < 3 ^ k := calc 2 < 3 ^ 2 := by decide
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  have h1_mem : 1 ∈ nonMult3Set k := by
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]; exact ⟨h1lt, by decide⟩
  have hinact : dualM k Q 1 = 0 := by
    unfold dualM
    rw [show (2 * 1) % 3 ^ k = 2 by rw [Nat.mod_eq_of_lt h2lt]]
    simp
  have hd1 := hdual 1 h1_mem
  rw [hinact, hinv 1 h1_mem, mul_zero, zero_add] at hd1
  have hB_le_D : B ≤ D := by
    have h2neg : (2 : ℝ) ^ (-α) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hα)
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hR : (B : ℝ) ≤ (D : ℝ) := by
      have := (div_le_iff₀ hDR).mp (le_trans hB h2neg); linarith
    exact_mod_cast hR
  have hmul : B * Q 1 ≤ D * Q 1 := Nat.mul_le_mul_right (Q 1) hB_le_D
  omega

private theorem dualM_eq_zero_of_mod3_eq1 {k : ℕ} (hk : 2 ≤ k) (Q : ℕ → ℕ) {a : ℕ}
    (ha : a % 3 = 1) : dualM k Q a = 0 := by
  unfold dualM
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hm : ((2 * a) % 3 ^ k) % 3 = 2 := by
    rw [hpow, Nat.mod_mul_right_mod]; omega
  simp [hm]

private theorem dualM_eq_zero_of_mod9_eq5 {k : ℕ} (hk : 2 ≤ k) (Q : ℕ → ℕ) {a : ℕ}
    (ha : a % 9 = 5) : dualM k Q a = 0 := by
  unfold dualM
  have hpow : 3 ^ k = 9 * 3 ^ (k - 2) := by
    have h1 : 3 ^ k = 3 ^ 2 * 3 ^ (k - 2) := by rw [← pow_add, show 2 + (k - 2) = k by omega]
    simpa using h1
  have hm9 : ((2 * a) % 3 ^ k) % 9 = 1 := by
    rw [hpow, Nat.mod_mul_right_mod]; omega
  have hr_mod3 : (((2 * a) % 3 ^ k - 1) / 3) % 3 = 0 := by omega
  simp [hr_mod3]

/-- **Active-Maximizer Rigidity & Reflection-Asymmetry Quantitative Lower Bound:**
for EVERY `k ≥ 2`, EVERY `α ≥ 0`, and EVERY dual certificate `(Q, D, A, B, E)`:
every maximizer `a* ∈ nonMult3Set k` of `Q` MUST be active (`a* % 9 = 2 ∨ a* % 9 = 8`),
satisfies `0 < Q a*`, and its reflection `3^k - a* ∈ nonMult3Set k` satisfies the strict
asymmetry bound `(Q (3^k - a*) : ℝ) < (2 : ℝ) ^ (-α) * (Q a* : ℝ)`. -/
theorem krasikov_dual_max_active_and_asymmetry {k : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : 0 ≤ α)
    {Q : ℕ → ℕ} {D A B E : ℕ} (hD : 0 < D) (hE : 0 < E)
    (hB : (B : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-α))
    (hdual : ∀ a ∈ nonMult3Set k, D * Q a + E ≤ A * dualM k Q a + B * Q ((2 * a) % 3 ^ k))
    {aStar : ℕ} (haStar : aStar ∈ nonMult3Set k) (hmax : ∀ a ∈ nonMult3Set k, Q a ≤ Q aStar) :
    (aStar % 9 = 2 ∨ aStar % 9 = 8) ∧
    0 < Q aStar ∧
    3 ^ k - aStar ∈ nonMult3Set k ∧
    (Q (3 ^ k - aStar) : ℝ) < (2 : ℝ) ^ (-α) * (Q aStar : ℝ) := by
  have hB_le_D : B ≤ D := by
    have h2neg : (2 : ℝ) ^ (-α) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hα)
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hR : (B : ℝ) ≤ (D : ℝ) := by
      have := (div_le_iff₀ hDR).mp (le_trans hB h2neg); linarith
    exact_mod_cast hR
  have hnot_inact : dualM k Q aStar ≠ 0 := by
    intro h0
    have hd := hdual aStar haStar
    rw [h0, mul_zero, zero_add] at hd
    have h2a_le : Q ((2 * aStar) % 3 ^ k) ≤ Q aStar := hmax _ (two_mul_mem_nonMult3 (by omega) haStar)
    have hmul : B * Q ((2 * aStar) % 3 ^ k) ≤ D * Q aStar := Nat.mul_le_mul hB_le_D h2a_le
    omega
  have haStar_mod3 : aStar % 3 ≠ 0 := (Finset.mem_filter.mp haStar).2
  have haStar_ne1 : aStar % 3 ≠ 1 := fun h1 => hnot_inact (dualM_eq_zero_of_mod3_eq1 hk Q h1)
  have haStar_ne5 : aStar % 9 ≠ 5 := fun h5 => hnot_inact (dualM_eq_zero_of_mod9_eq5 hk Q h5)
  have hact9 : aStar % 9 = 2 ∨ aStar % 9 = 8 := by omega
  have hQmax_pos : 0 < Q aStar := by
    by_contra h0
    have hQ0 : Q aStar = 0 := by omega
    have h1lt : 1 < 3 ^ k := calc 1 < 3 ^ 2 := by decide
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    have h1_mem : 1 ∈ nonMult3Set k := by
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]; exact ⟨h1lt, by decide⟩
    have hd1 := hdual 1 h1_mem
    have hin1 : dualM k Q 1 = 0 := dualM_eq_zero_of_mod3_eq1 hk Q (by decide)
    have h2le : Q ((2 * 1) % 3 ^ k) ≤ 0 := by rw [← hQ0]; exact hmax _ (two_mul_mem_nonMult3 (by omega) h1_mem)
    rw [hin1, mul_zero, zero_add] at hd1
    have : Q ((2 * 1) % 3 ^ k) = 0 := by omega
    rw [this, mul_zero] at hd1; omega
  have haStar_lt : aStar < 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp haStar).1
  have haStar_pos : 0 < aStar := by omega
  have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have hrefl_mem : 3 ^ k - aStar ∈ nonMult3Set k := by
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
    rcases h3dvd with ⟨q, hq⟩
    exact ⟨by omega, by omega⟩
  have hrefl_mod3 : (3 ^ k - aStar) % 3 = 1 := by
    rcases h3dvd with ⟨q, hq⟩; omega
  have hrefl_inact : dualM k Q (3 ^ k - aStar) = 0 := dualM_eq_zero_of_mod3_eq1 hk Q hrefl_mod3
  have hd_refl := hdual (3 ^ k - aStar) hrefl_mem
  rw [hrefl_inact, mul_zero, zero_add] at hd_refl
  have h2r_le : Q ((2 * (3 ^ k - aStar)) % 3 ^ k) ≤ Q aStar :=
    hmax _ (two_mul_mem_nonMult3 (by omega) hrefl_mem)
  have hd_refl' : D * Q (3 ^ k - aStar) + E ≤ B * Q aStar :=
    le_trans hd_refl (Nat.mul_le_mul_left B h2r_le)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have hB_mul : (B : ℝ) ≤ (D : ℝ) * (2 : ℝ) ^ (-α) := by
    have := (div_le_iff₀ hDR).mp hB; linarith
  have hR : (D : ℝ) * (Q (3 ^ k - aStar) : ℝ) + (E : ℝ) ≤ (B : ℝ) * (Q aStar : ℝ) := by exact_mod_cast hd_refl'
  have hR2 : (B : ℝ) * (Q aStar : ℝ) ≤ (D : ℝ) * (2 : ℝ) ^ (-α) * (Q aStar : ℝ) :=
    mul_le_mul_of_nonneg_right hB_mul (Nat.cast_nonneg _)
  have hasym : (Q (3 ^ k - aStar) : ℝ) < (2 : ℝ) ^ (-α) * (Q aStar : ℝ) := by
    have hlt : (D : ℝ) * (Q (3 ^ k - aStar) : ℝ) < (D : ℝ) * ((2 : ℝ) ^ (-α) * (Q aStar : ℝ)) := by linarith
    exact lt_of_mul_lt_mul_left hlt (le_of_lt hDR)
  exact ⟨hact9, hQmax_pos, hrefl_mem, hasym⟩

/-- **Reflection-Symmetry Impossibility:**
NO reflection-symmetric weight function `∀ a ∈ nonMult3Set k, Q (3^k - a) = Q a` can be a valid
Krasikov–Lagarias dual certificate at ANY level `k ≥ 2` and ANY exponent `α ≥ 0`. -/
theorem krasikov_no_symmetric_dual_cert {k : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : 0 ≤ α)
    {Q : ℕ → ℕ} {D A B E : ℕ} (hD : 0 < D) (hE : 0 < E)
    (hB : (B : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-α))
    (hsym : ∀ a ∈ nonMult3Set k, Q (3 ^ k - a) = Q a)
    (hdual : ∀ a ∈ nonMult3Set k, D * Q a + E ≤ A * dualM k Q a + B * Q ((2 * a) % 3 ^ k)) :
    False := by
  obtain ⟨aStar, haStar, hmax⟩ := Finset.exists_max_image (nonMult3Set k) Q (nonMult3Set_nonempty hk)
  rcases krasikov_dual_max_active_and_asymmetry hk hα hD hE hB hdual haStar hmax with ⟨_, hpos, _, hasym⟩
  rw [hsym aStar haStar] at hasym
  have h2neg : (2 : ℝ) ^ (-α) ≤ 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hα)
  have hQpos : (0 : ℝ) < (Q aStar : ℝ) := by exact_mod_cast hpos
  nlinarith

/-- **Quantitative 3-Step Dynamic-Range / Oscillation Lower Bound:**
along the universal 3-step inactive `×2`-chain `7 → 14 → 28 → 56 (mod 3^k)`, EVERY dual certificate
`(Q, D, A, B, E)` at `k ≥ 2` and `α ≥ 0` satisfies `(2 : ℝ) ^ (3 * α) * Q 7 < Q (56 % 3^k)`
(and hence `Qmax / Qmin > 2^(3α)` whenever `Q` is strictly positive on `nonMult3Set k`). -/
theorem krasikov_dual_three_step_oscillation {k : ℕ} {α : ℝ} (hk : 2 ≤ k)
    {Q : ℕ → ℕ} {D A B E : ℕ} (hD : 0 < D) (hE : 0 < E)
    (hB : (B : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-α))
    (hdual : ∀ a ∈ nonMult3Set k, D * Q a + E ≤ A * dualM k Q a + B * Q ((2 * a) % 3 ^ k)) :
    (2 : ℝ) ^ (3 * α) * (Q 7 : ℝ) < (Q (56 % 3 ^ k) : ℝ) := by
  have hpow9 : 3 ^ k = 9 * 3 ^ (k - 2) := by
    have h1 : 3 ^ k = 3 ^ 2 * 3 ^ (k - 2) := by rw [← pow_add, show 2 + (k - 2) = k by omega]
    simpa using h1
  have h9le : 9 ≤ 3 ^ k := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have hinact_step : ∀ a ∈ nonMult3Set k, dualM k Q a = 0 →
      (2 : ℝ) ^ α * (Q a : ℝ) < (Q ((2 * a) % 3 ^ k) : ℝ) := by
    intro a ha hin
    have hd := hdual a ha
    rw [hin, mul_zero, zero_add] at hd
    have hR : (D : ℝ) * (Q a : ℝ) + (E : ℝ) ≤ (B : ℝ) * (Q ((2 * a) % 3 ^ k) : ℝ) := by exact_mod_cast hd
    have hB_mul : (B : ℝ) ≤ (D : ℝ) * (2 : ℝ) ^ (-α) := by
      have := (div_le_iff₀ hDR).mp hB; linarith
    have hR2 : (D : ℝ) * (Q a : ℝ) < (D : ℝ) * ((2 : ℝ) ^ (-α) * (Q ((2 * a) % 3 ^ k) : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hB_mul (Nat.cast_nonneg (Q ((2 * a) % 3 ^ k)))
      linarith
    have hlt : (Q a : ℝ) < (2 : ℝ) ^ (-α) * (Q ((2 * a) % 3 ^ k) : ℝ) :=
      lt_of_mul_lt_mul_left hR2 (le_of_lt hDR)
    have hmul := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < (2 : ℝ) ^ α by positivity)
    have hcancel : (2 : ℝ) ^ α * ((2 : ℝ) ^ (-α) * (Q ((2 * a) % 3 ^ k) : ℝ)) = (Q ((2 * a) % 3 ^ k) : ℝ) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
    linarith
  have ha0 : 7 ∈ nonMult3Set k := by
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, by decide⟩
  set a1 := (2 * 7) % 3 ^ k
  set a2 := (2 * a1) % 3 ^ k
  have ha1 : a1 ∈ nonMult3Set k := two_mul_mem_nonMult3 (by omega) ha0
  have ha2 : a2 ∈ nonMult3Set k := two_mul_mem_nonMult3 (by omega) ha1
  have ha1_mod9 : a1 % 9 = 5 := by
    dsimp only [a1]; rw [hpow9, Nat.mod_mul_right_mod]
  have ha2_mod3 : a2 % 3 = 1 := by
    have ha2_mod9 : a2 % 9 = 1 := by
      dsimp only [a2]; rw [hpow9, Nat.mod_mul_right_mod, Nat.mul_mod, ha1_mod9]
    omega
  have h1 : (2 : ℝ) ^ α * (Q 7 : ℝ) < (Q a1 : ℝ) :=
    hinact_step 7 ha0 (dualM_eq_zero_of_mod3_eq1 hk Q (by decide))
  have h2 : (2 : ℝ) ^ α * (Q a1 : ℝ) < (Q a2 : ℝ) :=
    hinact_step a1 ha1 (dualM_eq_zero_of_mod9_eq5 hk Q ha1_mod9)
  have h3 : (2 : ℝ) ^ α * (Q a2 : ℝ) < (Q ((2 * a2) % 3 ^ k) : ℝ) :=
    hinact_step a2 ha2 (dualM_eq_zero_of_mod3_eq1 hk Q ha2_mod3)
  have ha3_eq : (2 * a2) % 3 ^ k = 56 % 3 ^ k := by
    dsimp only [a2, a1]
    have hmod1 : 2 * ((2 * 7) % 3 ^ k) ≡ 2 * (2 * 7) [MOD 3 ^ k] := Nat.ModEq.mul_left 2 (Nat.mod_modEq _ _)
    have hmod2 : 2 * ((2 * ((2 * 7) % 3 ^ k)) % 3 ^ k) ≡ 2 * (2 * (2 * 7)) [MOD 3 ^ k] :=
      Nat.ModEq.mul_left 2 ((Nat.mod_modEq _ _).trans hmod1)
    exact hmod2
  rw [ha3_eq] at h3
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := by positivity
  have h12 : (2 : ℝ) ^ α * ((2 : ℝ) ^ α * (Q 7 : ℝ)) < (Q a2 : ℝ) :=
    lt_trans (mul_lt_mul_of_pos_left h1 h2pos) h2
  have h123 : (2 : ℝ) ^ α * ((2 : ℝ) ^ α * ((2 : ℝ) ^ α * (Q 7 : ℝ))) < (Q (56 % 3 ^ k) : ℝ) :=
    lt_trans (mul_lt_mul_of_pos_left h12 h2pos) h3
  have hpow3 : (2 : ℝ) ^ (3 * α) = (2 : ℝ) ^ α * ((2 : ℝ) ^ α * (2 : ℝ) ^ α) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [hpow3]
  linarith

private theorem periodic_dual_step_iff {k : ℕ} (hk : 2 ≤ k) {Q : ℕ → ℕ} {D A B E : ℕ}
    (hper : ∀ x : ℕ, Q (x % 3 ^ k) = Q x) :
    (∀ a ∈ nonMult3Set (k + 1), D * Q a + E ≤ A * dualM (k + 1) Q a + B * Q ((2 * a) % 3 ^ (k + 1))) ↔
    (∀ a ∈ nonMult3Set k, D * Q a + E ≤ A * dualM k Q a + B * Q ((2 * a) % 3 ^ k)) := by
  have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := by rw [pow_succ]
  have hpow_k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpow_k2 : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  constructor
  · intro hhi a ha
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
    by_cases hact : ((2 * a) % 3 ^ k) % 3 = 1 ∧ (((2 * a) % 3 ^ k - 1) / 3) % 3 ≠ 0
    · set r := ((2 * a) % 3 ^ k - 1) / 3
      have h3r : 3 * r + 1 = (2 * a) % 3 ^ k := by dsimp only [r]; omega
      have hr_lt : r < 3 ^ (k - 1) := by
        have hlt : (2 * a) % 3 ^ k < 3 * 3 ^ (k - 1) := by rw [← hpow_k]; exact Nat.mod_lt _ (by positivity)
        dsimp only [r]; omega
      have hM_eq : dualM k Q a = dualMin k Q r := by
        unfold dualM; dsimp only [r] at hact ⊢; simp [hact.1, hact.2]
      rw [hM_eq]
      have hbranch : ∀ m < 3, D * Q a + E ≤ A * Q (r + m * 3 ^ (k - 1)) + B * Q ((2 * a) % 3 ^ k) := by
        intro m hm
        set rm := r + m * 3 ^ (k - 1)
        have hrm_lt : rm < 3 ^ k := by dsimp only [rm]; rw [hpow_k]; nlinarith
        have hrm_mod3 : rm % 3 ≠ 0 := by
          dsimp only [rm]
          rw [hpow_k2, show r + m * (3 * 3 ^ (k - 2)) = r + 3 * (m * 3 ^ (k - 2)) by ring,
            Nat.add_mul_mod_self_left]
          exact hact.2
        set b := (inv2Step (k + 1) * (3 * rm + 1)) % 3 ^ (k + 1)
        have h3rm_lt : 3 * rm + 1 < 3 ^ (k + 1) := by rw [pow_succ']; nlinarith
        have h2b : (2 * b) % 3 ^ (k + 1) = 3 * rm + 1 := by
          dsimp only [b]; rw [two_mul_inv2Step23_mod, Nat.mod_eq_of_lt h3rm_lt]
        have h2b_modk : (2 * b) % 3 ^ k = (2 * a) % 3 ^ k := by
          have h1 : ((2 * b) % 3 ^ (k + 1)) % 3 ^ k = (2 * b) % 3 ^ k := by
            rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
          rw [← h1, h2b]
          have hrew : 3 * rm + 1 = (3 * r + 1) + 3 ^ k * m := by dsimp only [rm]; rw [hpow_k]; ring
          rw [hrew, Nat.add_mul_mod_self_left, h3r, Nat.mod_mod]
        have hb_modk : b % 3 ^ k = a := by
          have h := congrArg (fun z => (inv2Step k * z) % 3 ^ k) h2b_modk
          rw [inv2Step23_mul_two_mod, inv2Step23_mul_two_mod, Nat.mod_eq_of_lt ha.1] at h
          exact h
        have hb_mem : b ∈ nonMult3Set (k + 1) := by
          simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
          refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
          have h1 : (b % 3 ^ k) % 3 = b % 3 := by rw [hpow_k]; exact Nat.mod_mul_right_mod _ _ _
          rw [← h1, hb_modk]; exact ha.2
        have hb_ineq := hhi b hb_mem
        have hQb : Q b = Q a := by rw [← hper b, hb_modk]
        have hQ2b : Q ((2 * b) % 3 ^ (k + 1)) = Q ((2 * a) % 3 ^ k) := by
          rw [← hper ((2 * b) % 3 ^ (k + 1))]
          have h1 : ((2 * b) % 3 ^ (k + 1)) % 3 ^ k = (2 * b) % 3 ^ k := by
            rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
          rw [h1, h2b_modk]
        have hMb : dualM (k + 1) Q b = Q rm := by
          unfold dualM
          have h1 : (2 * b % 3 ^ (k + 1)) % 3 = 1 := by rw [h2b]; omega
          have h2 : (2 * b % 3 ^ (k + 1) - 1) / 3 = rm := by rw [h2b]; omega
          have hactb : (2 * b % 3 ^ (k + 1)) % 3 = 1 ∧ ((2 * b % 3 ^ (k + 1) - 1) / 3) % 3 ≠ 0 :=
            ⟨h1, by rw [h2]; exact hrm_mod3⟩
          rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hactb)), h2]
          unfold dualMin
          simp only [Nat.add_sub_cancel]
          have h1' : Q (rm + 3 ^ k) = Q rm := by
            rw [← hper (rm + 3 ^ k), Nat.add_mod_right, hper]
          have h2' : Q (rm + 2 * 3 ^ k) = Q rm := by
            rw [← hper (rm + 2 * 3 ^ k), mul_comm 2 (3 ^ k), Nat.add_mul_mod_self_left, hper]
          rw [h1', h2', min_self, min_self]
        rw [hQb, hQ2b, hMb] at hb_ineq
        exact hb_ineq
      have h0 := hbranch 0 (by decide)
      have h1 := hbranch 1 (by decide)
      have h2 := hbranch 2 (by decide)
      simp only [Nat.zero_mul, add_zero, Nat.one_mul] at h0 h1
      unfold dualMin
      rcases le_total (Q (r + 3 ^ (k - 1))) (Q (r + 2 * 3 ^ (k - 1))) with hle1 | hle1
      · rw [min_eq_left hle1]
        rcases le_total (Q r) (Q (r + 3 ^ (k - 1))) with hle0 | hle0
        · rw [min_eq_left hle0]; exact h0
        · rw [min_eq_right hle0]; exact h1
      · rw [min_eq_right hle1]
        rcases le_total (Q r) (Q (r + 2 * 3 ^ (k - 1))) with hle0 | hle0
        · rw [min_eq_left hle0]; exact h0
        · rw [min_eq_right hle0]; exact h2
    · have hM_zero : dualM k Q a = 0 := by unfold dualM; simp only [hact, ↓reduceIte]
      have ha_mem_hi : a ∈ nonMult3Set (k + 1) := by
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
        exact ⟨lt_trans ha.1 (by rw [hpow]; omega), ha.2⟩
      have hhi_a := hhi a ha_mem_hi
      have hQ2a : Q ((2 * a) % 3 ^ (k + 1)) = Q ((2 * a) % 3 ^ k) := by
        rw [← hper ((2 * a) % 3 ^ (k + 1)), hpow, Nat.mod_mul_right_mod, hper]
      have hM_hi_zero : dualM (k + 1) Q a = 0 := by
        unfold dualM
        have hnot : ¬(((2 * a) % 3 ^ (k + 1)) % 3 = 1 ∧ (((2 * a) % 3 ^ (k + 1) - 1) / 3) % 3 ≠ 0) := by
          intro ⟨hm1, hrne⟩
          have h9 : 3 ^ k = 9 * 3 ^ (k - 2) := by
            have h1 : 3 ^ k = 3 ^ 2 * 3 ^ (k - 2) := by rw [← pow_add, show 2 + (k - 2) = k by omega]
            simpa using h1
          have h9hi : 3 ^ (k + 1) = 9 * 3 ^ (k - 1) := by
            have h1 : 3 ^ (k + 1) = 3 ^ 2 * 3 ^ (k - 1) := by rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
            simpa using h1
          have hmod9 : ((2 * a) % 3 ^ (k + 1)) % 9 = ((2 * a) % 3 ^ k) % 9 := by
            rw [h9hi, h9, Nat.mod_mul_right_mod, Nat.mod_mul_right_mod]
          exact hact ⟨by omega, by omega⟩
        simp only [hnot, ↓reduceIte]
      rw [hM_hi_zero, hQ2a] at hhi_a
      rw [hM_zero]
      exact hhi_a
  · intro hlo a ha
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
    set a0 := a % 3 ^ k
    have ha0_mem : a0 ∈ nonMult3Set k := by
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
      have hm : a0 % 3 = a % 3 := by dsimp only [a0]; rw [hpow_k]; exact Nat.mod_mul_right_mod _ _ _
      exact ⟨Nat.mod_lt _ (by positivity), by omega⟩
    have hlo_a0 := hlo a0 ha0_mem
    have hQa : Q a = Q a0 := (hper a).symm
    have h2a_mod_eq : (2 * a) % 3 ^ k = (2 * a0) % 3 ^ k := by
      dsimp only [a0]; symm; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hQ2a : Q ((2 * a) % 3 ^ (k + 1)) = Q ((2 * a0) % 3 ^ k) := by
      rw [← hper ((2 * a) % 3 ^ (k + 1)), hpow, Nat.mod_mul_right_mod, h2a_mod_eq, hper]
    have hM_le : dualM k Q a0 ≤ dualM (k + 1) Q a := by
      have h9 : 3 ^ k = 9 * 3 ^ (k - 2) := by
        have h1 : 3 ^ k = 3 ^ 2 * 3 ^ (k - 2) := by rw [← pow_add, show 2 + (k - 2) = k by omega]
        simpa using h1
      have h9hi : 3 ^ (k + 1) = 9 * 3 ^ (k - 1) := by
        have h1 : 3 ^ (k + 1) = 3 ^ 2 * 3 ^ (k - 1) := by rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
        simpa using h1
      have h2mod : ((2 * a) % 3 ^ (k + 1)) % 3 ^ k = (2 * a0) % 3 ^ k := by
        rw [hpow, Nat.mod_mul_right_mod, h2a_mod_eq]
      have h2mod9 : ((2 * a) % 3 ^ (k + 1)) % 9 = ((2 * a0) % 3 ^ k) % 9 := by
        have h1 : (((2 * a) % 3 ^ (k + 1)) % 3 ^ k) % 9 = ((2 * a) % 3 ^ (k + 1)) % 9 := by
          rw [h9]; exact Nat.mod_mul_right_mod _ _ _
        have h2 : (((2 * a0) % 3 ^ k) % 9) = ((2 * a) % 3 ^ (k + 1)) % 9 := by rw [← h2mod, h1]
        exact h2.symm
      unfold dualM
      by_cases hact : ((2 * a0) % 3 ^ k) % 3 = 1 ∧ (((2 * a0) % 3 ^ k - 1) / 3) % 3 ≠ 0
      · have hact_hi : ((2 * a) % 3 ^ (k + 1)) % 3 = 1 ∧ (((2 * a) % 3 ^ (k + 1) - 1) / 3) % 3 ≠ 0 :=
          ⟨by omega, by omega⟩
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hact)),
          ite_eq_left_iff.mpr (fun hn => False.elim (hn hact_hi))]
        set r := ((2 * a0) % 3 ^ k - 1) / 3
        set R := ((2 * a) % 3 ^ (k + 1) - 1) / 3
        have hR_mod : R % 3 ^ (k - 1) = r := by
          have h1 : 3 * r + 1 = (2 * a0) % 3 ^ k := by dsimp only [r]; omega
          have h2 : 3 * R + 1 = (2 * a) % 3 ^ (k + 1) := by dsimp only [R]; omega
          have h3 : (3 * R) % (3 * 3 ^ (k - 1)) = 3 * r := by
            have hlt : 3 * r + 1 < 3 ^ k := by rw [h1]; exact Nat.mod_lt _ (by positivity)
            have hd := Nat.div_add_mod ((2 * a) % 3 ^ (k + 1)) (3 ^ k)
            rw [h2mod, ← h1, ← h2] at hd
            have hrew : 3 * R = 3 ^ k * ((3 * R + 1) / 3 ^ k) + 3 * r := by omega
            rw [← hpow_k, hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [Nat.mul_mod_mul_left] at h3
          exact Nat.eq_of_mul_eq_mul_left (by decide) h3
        have hR_lt : R < 3 ^ k := by
          have hlt : (2 * a) % 3 ^ (k + 1) < 3 * 3 ^ k := by rw [← pow_succ']; exact Nat.mod_lt _ (by positivity)
          dsimp only [R]; omega
        have hR_eq : R = r + (R / 3 ^ (k - 1)) * 3 ^ (k - 1) := by
          have := Nat.div_add_mod R (3 ^ (k - 1)); rw [hR_mod] at this; linarith
        have hq_lt : R / 3 ^ (k - 1) < 3 := by
          have : R < 3 ^ (k - 1) * 3 := by rw [mul_comm, ← hpow_k]; exact hR_lt
          exact Nat.div_lt_of_lt_mul this
        unfold dualMin
        simp only [Nat.add_sub_cancel]
        have h1 : Q (R + 3 ^ k) = Q R := by rw [← hper (R + 3 ^ k), Nat.add_mod_right, hper]
        have h2 : Q (R + 2 * 3 ^ k) = Q R := by
          rw [← hper (R + 2 * 3 ^ k), mul_comm 2 (3 ^ k), Nat.add_mul_mod_self_left, hper]
        rw [h1, h2, min_self, min_self, hR_eq]
        set q := R / 3 ^ (k - 1)
        interval_cases q
        · simp
        · simp
        · exact le_trans (min_le_right (Q r) _) (min_le_right (Q (r + 3 ^ (k - 1))) (Q (r + 2 * 3 ^ (k - 1))))
      · simp only [hact, ↓reduceIte]; exact Nat.zero_le _
    rw [hQa, hQ2a]
    exact le_trans hlo_a0 (Nat.add_le_add_right (Nat.mul_le_mul_left A hM_le) _)

/-- **Exact `3^j`-Periodicity Collapse Theorem (`krasikov_periodic_dual_cert_iff`):**
for ANY `2 ≤ j ≤ k` and ANY `3^j`-periodic weight function `Q` (`∀ x, Q (x % 3^j) = Q x`),
`(Q, D, A, B, E)` satisfies the level-`k` Krasikov–Lagarias dual inequalities **if and only if**
it satisfies the level-`j` dual inequalities! -/
theorem krasikov_periodic_dual_cert_iff {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k)
    {Q : ℕ → ℕ} {D A B E : ℕ} (hper : ∀ x : ℕ, Q (x % 3 ^ j) = Q x) :
    (∀ a ∈ nonMult3Set k, D * Q a + E ≤ A * dualM k Q a + B * Q ((2 * a) % 3 ^ k)) ↔
    (∀ a ∈ nonMult3Set j, D * Q a + E ≤ A * dualM j Q a + B * Q ((2 * a) % 3 ^ j)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : j = k + 1
    · subst heq; exact Iff.rfl
    · have hle : j ≤ k := by omega
      have hper_k : ∀ x : ℕ, Q (x % 3 ^ k) = Q x := by
        intro x
        have hdvd : 3 ^ j ∣ 3 ^ k := Nat.pow_dvd_pow 3 hle
        rcases hdvd with ⟨q, hq⟩
        rw [← hper (x % 3 ^ k), hq, Nat.mod_mul_right_mod, hper]
      exact (periodic_dual_step_iff (by omega) hper_k).trans (ih hle)

/-- **`3^j`-Periodic Weight Ceiling (Genuine Higher-Digit Dependence Required):**
NO `3^j`-periodic weight function at ANY level `k ≥ j` can ever certify an exponent exceeding
`alphaStar j` — in particular, NO `mod 3^8`-periodic weight can EVER reach `81 / 100 = 0.81`
at ANY level `k ≥ 8`! -/
theorem krasikov_periodic_weight_ceiling :
    (∀ j k : ℕ, 2 ≤ j → j ≤ k → ∀ α : ℝ,
      (∃ (Q : ℕ → ℕ) (D A B E : ℕ),
        (∀ x : ℕ, Q (x % 3 ^ j) = Q x) ∧
        0 < D ∧ 0 < E ∧
        (A : ℝ) / (D : ℝ) ≤ ((3 : ℝ) / 2) ^ α ∧
        (B : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-α) ∧
        ∀ a ∈ nonMult3Set k, D * Q a + E ≤ A * dualM k Q a + B * Q ((2 * a) % 3 ^ k)) →
      HasKrasikovDualCert j α) ∧
    (∀ k : ℕ, 8 ≤ k → ∀ α : ℝ, (81 : ℝ) / 100 ≤ α →
      ¬ ∃ (Q : ℕ → ℕ) (D A B E : ℕ),
        (∀ x : ℕ, Q (x % 3 ^ 8) = Q x) ∧
        0 < D ∧ 0 < E ∧
        (A : ℝ) / (D : ℝ) ≤ ((3 : ℝ) / 2) ^ α ∧
        (B : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-α) ∧
        ∀ a ∈ nonMult3Set k, D * Q a + E ≤ A * dualM k Q a + B * Q ((2 * a) % 3 ^ k)) := by
  have hgen : ∀ j k : ℕ, 2 ≤ j → j ≤ k → ∀ α : ℝ,
      (∃ (Q : ℕ → ℕ) (D A B E : ℕ),
        (∀ x : ℕ, Q (x % 3 ^ j) = Q x) ∧
        0 < D ∧ 0 < E ∧
        (A : ℝ) / (D : ℝ) ≤ ((3 : ℝ) / 2) ^ α ∧
        (B : ℝ) / (D : ℝ) ≤ (2 : ℝ) ^ (-α) ∧
        ∀ a ∈ nonMult3Set k, D * Q a + E ≤ A * dualM k Q a + B * Q ((2 * a) % 3 ^ k)) →
      HasKrasikovDualCert j α := by
    rintro j k hj hjk α ⟨Q, D, A, B, E, hper, hD, hE, hA, hB, hdual⟩
    exact ⟨Q, D, A, B, E, hD, hE, hA, hB, (krasikov_periodic_dual_cert_iff hj hjk hper).mp hdual⟩
  refine ⟨hgen, ?_⟩
  intro k hk α hα hex
  exact krasikov_lp_ceiling_k8 α hα (hgen 8 k (by decide) hk α hex)

end TransferOperatorAndRigidity

/-! ## Section 3: Pillar 3 — Exact `L^1` Conservation Identity, Top-Digit Flatness & Explicit All-`k` Gap Law `1 - α*(k) ≥ 1 / (32 · 7^{k - 2})` -/

section ConservationAndExplicitGap

/-- Normalized top-digit `L^1` oscillation of `Q` on `nonMult3Set k`:
`Osc_k(Q) = (∑_{r ∈ R_{k-1}} ∑_{j < 3} (Q(r + j·3^{k-1}) - dualMinReal k Q r)) / (∑_{a ∈ R_k} Q a)`. -/
noncomputable def topDigitOsc (k : ℕ) (Q : ℕ → ℝ) : ℝ :=
  (∑ r ∈ nonMult3Set (k - 1), ∑ j ∈ Finset.range 3, (Q (r + j * 3 ^ (k - 1)) - dualMinReal k Q r)) /
    (∑ a ∈ nonMult3Set k, Q a)

/-- **Exact `L^1` Conservation Identity for `transferOp k α`:**
for EVERY `k ≥ 2`, EVERY `α : ℝ`, and EVERY weight vector `Q : ℕ → ℝ`:
`(∑_{a ∈ R_k} (T_k(α) Q a - Q a)) + ((3/2)^α / 3) * (∑_{r ∈ R_{k-1}} ∑_{j<3} (Q(r + j·3^{k-1}) - dualMinReal k Q r))`
`= (charFuncP 3 α - 1) * (∑_{a ∈ R_k} Q a)`. -/
theorem krasikov_dual_conservation_identity {k : ℕ} (hk : 2 ≤ k) (α : ℝ) (Q : ℕ → ℝ) :
    (∑ a ∈ nonMult3Set k, (transferOp k α Q a - Q a)) +
    (((3 : ℝ) / 2) ^ α / 3) *
      (∑ r ∈ nonMult3Set (k - 1), ∑ j ∈ Finset.range 3, (Q (r + j * 3 ^ (k - 1)) - dualMinReal k Q r)) =
    (charFuncP 3 α - 1) * (∑ a ∈ nonMult3Set k, Q a) := by
  have hT_sum :
      ∑ a ∈ nonMult3Set k, (transferOp k α Q a - Q a) =
        ((3 : ℝ) / 2) ^ α * (∑ r ∈ nonMult3Set (k - 1), dualMinReal k Q r) +
        ((2 : ℝ) ^ (-α) - 1) * (∑ a ∈ nonMult3Set k, Q a) := by
    unfold transferOp
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_two_mul_nonMult3 (by omega) Q]
    have hdM : ∑ a ∈ nonMult3Set k, dualMReal k Q a = ∑ r ∈ nonMult3Set (k - 1), dualMinReal k Q r :=
      sum_active_nonMult3 hk (dualMinReal k Q)
    rw [hdM]; ring
  have hosc_sum :
      ∑ r ∈ nonMult3Set (k - 1), ∑ j ∈ Finset.range 3, (Q (r + j * 3 ^ (k - 1)) - dualMinReal k Q r) =
        (∑ a ∈ nonMult3Set k, Q a) - 3 * (∑ r ∈ nonMult3Set (k - 1), dualMinReal k Q r) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [sum_lifts_nonMult3 hk Q, ← Finset.mul_sum]
    norm_num
  rw [hT_sum, hosc_sum, charFuncP_eq_sum (by decide) α]
  push_cast
  ring

/-- **Sharp Top-Digit `L^1` Flatness Bound:**
for EVERY `k ≥ 2`, EVERY `α ∈ (0, 1)`, and EVERY strictly sub-invariant nonnegative `Q`
(in particular every Krasikov–Lagarias dual certificate), `∑_{a ∈ R_k} Q a > 0` and
`topDigitOsc k Q < 1 - ((2 : ℝ) ^ α - 1) / (3 : ℝ) ^ (α - 1)` (attained with ratio `1.000`
on the optimal eigenvector `Q_k*`, and vanishing linearly as `O(1 - α)` as `α → 1⁻`). -/
theorem krasikov_dual_top_digit_oscillation_bound {k : ℕ} {α : ℝ} (hk : 2 ≤ k)
    {Q : ℕ → ℝ} (hQ_nn : ∀ a ∈ nonMult3Set k, 0 ≤ Q a)
    (hstrict : ∀ a ∈ nonMult3Set k, Q a < transferOp k α Q a) :
    0 < ∑ a ∈ nonMult3Set k, Q a ∧
    topDigitOsc k Q < 1 - ((2 : ℝ) ^ α - 1) / (3 : ℝ) ^ (α - 1) := by
  have hS_pos : 0 < ∑ a ∈ nonMult3Set k, Q a := by
    by_contra hle
    have hS0 : ∑ a ∈ nonMult3Set k, Q a = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg hQ_nn)
    have hQ0 : ∀ a ∈ nonMult3Set k, Q a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hQ_nn).mp hS0
    have h1lt : 1 < 3 ^ k := calc 1 < 3 ^ 2 := by decide
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    have h1_mem : 1 ∈ nonMult3Set k := by
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]; exact ⟨h1lt, by decide⟩
    have h2_mem : (2 * 1) % 3 ^ k ∈ nonMult3Set k := two_mul_mem_nonMult3 (by omega) h1_mem
    have hstr := hstrict 1 h1_mem
    unfold transferOp dualMReal at hstr
    have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hm : ((2 * 1) % 3 ^ k) % 3 = 2 := by rw [hpow, Nat.mod_mul_right_mod]
    simp only [hm, OfNat.ofNat_ne_one, false_and, ↓reduceIte, mul_zero, zero_add] at hstr
    rw [hQ0 1 h1_mem, hQ0 _ h2_mem, mul_zero] at hstr
    exact lt_irrefl 0 hstr
  refine ⟨hS_pos, ?_⟩
  have hcons := krasikov_dual_conservation_identity hk α Q
  have hsig_pos : 0 < ∑ a ∈ nonMult3Set k, (transferOp k α Q a - Q a) :=
    Finset.sum_pos (fun a ha => sub_pos.mpr (hstrict a ha)) (nonMult3Set_nonempty hk)
  have hA_pos : (0 : ℝ) < ((3 : ℝ) / 2) ^ α / 3 := by positivity
  have hosc_lt :
      (((3 : ℝ) / 2) ^ α / 3) *
        (∑ r ∈ nonMult3Set (k - 1), ∑ j ∈ Finset.range 3, (Q (r + j * 3 ^ (k - 1)) - dualMinReal k Q r)) <
      (charFuncP 3 α - 1) * (∑ a ∈ nonMult3Set k, Q a) := by linarith
  unfold topDigitOsc
  have hdiv :
      (∑ r ∈ nonMult3Set (k - 1), ∑ j ∈ Finset.range 3, (Q (r + j * 3 ^ (k - 1)) - dualMinReal k Q r)) /
        (∑ a ∈ nonMult3Set k, Q a) <
      (charFuncP 3 α - 1) / (((3 : ℝ) / 2) ^ α / 3) := by
    rw [div_lt_div_iff₀ hS_pos hA_pos]; linarith
  have hrhs_eq :
      (charFuncP 3 α - 1) / (((3 : ℝ) / 2) ^ α / 3) =
        1 - ((2 : ℝ) ^ α - 1) / (3 : ℝ) ^ (α - 1) := by
    unfold charFuncP
    have h2p : (0 : ℝ) < (2 : ℝ) ^ α := by positivity
    have h3p : (0 : ℝ) < (3 : ℝ) ^ α := by positivity
    have h3m : (3 : ℝ) ^ (α - 1) = (3 : ℝ) ^ α / 3 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
    have h32 : ((3 : ℝ) / 2) ^ α = (3 : ℝ) ^ α / (2 : ℝ) ^ α :=
      Real.div_rpow (by norm_num) (by norm_num) α
    push_cast
    rw [h3m, h32]
    field_simp
    ring
  rw [← hrhs_eq]
  exact hdiv

private theorem charFuncP_three_sub_one_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    charFuncP 3 α - 1 ≤ (1 - α) / 3 := by
  rw [charFuncP_eq_sum (by decide) α]
  have hconvA : ((3 : ℝ) / 2) ^ α ≤ (1 - α) * ((3 : ℝ) / 2) ^ (0 : ℝ) + α * ((3 : ℝ) / 2) ^ (1 : ℝ) := by
    have harg : α = (1 - α) * 0 + α * 1 := by ring
    conv_lhs => rw [harg]
    exact rpow_convex_combP (by norm_num) h0 h1
  have hconvB : (2 : ℝ) ^ (-α) ≤ (1 - α) * ((1 : ℝ) / 2) ^ (0 : ℝ) + α * ((1 : ℝ) / 2) ^ (1 : ℝ) := by
    have h2n : (2 : ℝ) ^ (-α) = ((1 : ℝ) / 2) ^ α := by
      rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num)]
    rw [h2n]
    have harg : α = (1 - α) * 0 + α * 1 := by ring
    conv_lhs => rw [harg]
    exact rpow_convex_combP (by norm_num) h0 h1
  rw [Real.rpow_zero, Real.rpow_one] at hconvA hconvB
  push_cast
  linarith

private theorem shift_add_mem_nonMult3 {k s a : ℕ} (hk : 2 ≤ k) (hs : 3 ∣ s) (ha : a ∈ nonMult3Set k) :
    (a + s) % 3 ^ k ∈ nonMult3Set k := by
  simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hm : ((a + s) % 3 ^ k) % 3 = (a + s) % 3 := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
  rcases hs with ⟨q, rfl⟩
  exact ⟨Nat.mod_lt _ (by positivity), by rw [hm, Nat.add_mul_mod_self_left]; exact ha.2⟩

private theorem sum_shift_nonMult3 {k s : ℕ} (hk : 2 ≤ k) (hs : 3 ∣ s) (f : ℕ → ℝ) :
    ∑ a ∈ nonMult3Set k, f ((a + s) % 3 ^ k) = ∑ a ∈ nonMult3Set k, f a := by
  set M := 3 ^ k
  have hM_pos : 0 < M := by positivity
  set s' := (M - s % M) % M
  have hs'_dvd : 3 ∣ s' := by
    have h3M : 3 ∣ M := dvd_pow_self 3 (by omega)
    rcases h3M with ⟨qM, hqM⟩; rcases hs with ⟨qs, rfl⟩
    have hmod : (3 * qs) % (3 * qM) = 3 * (qs % qM) := Nat.mul_mod_mul_left 3 qs qM
    dsimp only [s', M] at *; rw [hqM, hmod]
    have hsub : 3 * qM - 3 * (qs % qM) = 3 * (qM - qs % qM) := by omega
    rw [hsub, Nat.mul_mod_mul_left]; exact dvd_mul_right 3 _
  have hss' : (s + s') % M = 0 := by
    have hlt : s % M < M := Nat.mod_lt s hM_pos
    have hrew : s % M + (M - s % M) = M := by omega
    calc (s + s') % M
        = (s % M + s' % M) % M := Nat.add_mod s s' M
      _ = (s % M % M + (M - s % M) % M) % M := by dsimp only [s']; rw [Nat.mod_mod, Nat.mod_mod]
      _ = (s % M + (M - s % M)) % M := (Nat.add_mod (s % M) (M - s % M) M).symm
      _ = M % M := by rw [hrew]
      _ = 0 := Nat.mod_self M
  refine Finset.sum_bij (fun a _ => (a + s) % M) ?_ ?_ ?_ ?_
  · intro a ha; exact shift_add_mem_nonMult3 hk hs ha
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    have h := congrArg (fun z => (z + s') % M) heq
    have hcan : ∀ x < M, ((x + s) % M + s') % M = x := fun x hx => by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.add_mod, hss', add_zero, Nat.mod_mod,
        Nat.mod_eq_of_lt hx]
    rw [hcan a₁ ha₁.1, hcan a₂ ha₂.1] at h
    exact h
  · intro b hb
    refine ⟨(b + s') % M, shift_add_mem_nonMult3 hk hs'_dvd hb, ?_⟩
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hb
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm s' s, Nat.add_mod, hss',
      add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hb.1]
  · intro _ _; rfl

private theorem triple_cycle_abs_le_two_osc (a b c : ℝ) :
    |b - a| + |c - b| + |a - c| ≤ 2 * ((a - min a (min b c)) + (b - min a (min b c)) + (c - min a (min b c))) := by
  set m := min a (min b c)
  have hma : m ≤ a := min_le_left _ _
  have hmb : m ≤ b := le_trans (min_le_right _ _) (min_le_left _ _)
  have hmc : m ≤ c := le_trans (min_le_right _ _) (min_le_right _ _)
  have h1 : |b - a| ≤ (b - m) + (a - m) := by
    rw [abs_le]; constructor <;> linarith
  have h2 : |c - b| ≤ (c - m) + (b - m) := by
    rw [abs_le]; constructor <;> linarith
  have h3 : |a - c| ≤ (a - m) + (c - m) := by
    rw [abs_le]; constructor <;> linarith
  linarith

private theorem rpow_three_fourths_bounds :
    ((2 : ℝ) / 3) ^ ((3 : ℝ) / 4) ≤ (3 : ℝ) / 4 ∧
    (2 : ℝ) ^ (-((3 : ℝ) / 4)) ≤ (5 : ℝ) / 8 := by
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    rw [← Real.rpow_natCast (((2 : ℝ) / 3) ^ ((3 : ℝ) / 4)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
      show ((3 : ℝ) / 4) * (4 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  · rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    rw [inv_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 4)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((3 : ℝ) / 4) * (4 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num

/-- **Explicit All-`k` Quantitative Finite-Level Gap Law (`1 - α*(k) ≥ 1 / (32 · 7^{k - 2})`):**
via the exact `L^1` conservation identity and `3`-adic digit-descent propagation of the shift seminorm
`Ω_m(Q) = ∑_{x ∈ R_k} |Q((x + 3^m) % 3^k) - Q x|` from `m = k - 1` down to `m = 1` (comparing active
`a ≡ 2 (mod 9)` against inactive `a + 3 ≡ 5 (mod 9)`), NO level-`k` Krasikov–Lagarias dual certificate
can exist for any `α ≥ 1 - 1 / (32 · 7^{k - 2})`. -/
theorem krasikov_lp_all_k_explicit_gap_below_one {k : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (hα : 1 - 1 / (32 * (7 : ℝ) ^ (k - 2)) ≤ α) :
    ¬ HasKrasikovDualCert k α := by
  by_cases hge1 : 1 ≤ α
  · exact krasikov_lp_all_k_strictly_below_one_real hk hge1
  · intro hcert
    have hlt1 : α < 1 := not_le.mp hge1
    have h7_ge1 : (1 : ℝ) ≤ (7 : ℝ) ^ (k - 2) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 7)
    have hα_ge34 : (3 : ℝ) / 4 ≤ α := by
      have h1 : (1 : ℝ) / (32 * (7 : ℝ) ^ (k - 2)) ≤ 1 / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hα_nn : 0 ≤ α := by linarith
    -- Bounds on `(2/3)^α ≤ 3/4` and `2^(-α) ≤ 5/8`:
    have h23_le : ((2 : ℝ) / 3) ^ α ≤ (3 : ℝ) / 4 :=
      le_trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα_ge34)
        rpow_three_fourths_bounds.1
    have h32_ge : (4 : ℝ) / 3 ≤ ((3 : ℝ) / 2) ^ α := by
      have hinv : ((2 : ℝ) / 3) ^ α = (((3 : ℝ) / 2) ^ α)⁻¹ := by
        rw [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2), inv_div]
      rw [hinv] at h23_le
      have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (((3 : ℝ) / 2) ^ α)⁻¹) h23_le
      rw [inv_inv] at h1; norm_num at h1; exact h1
    have h2neg_le : (2 : ℝ) ^ (-α) ≤ (5 : ℝ) / 8 := by
      have h1 : (2 : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-((3 : ℝ) / 4)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_ge34)
      exact le_trans h1 rpow_three_fourths_bounds.2
    have h2neg_ge : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (-α) := by
      rw [Real.rpow_neg (by norm_num), one_div]
      have h1 : (2 : ℝ) ^ α ≤ 2 := by
        calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hlt1)
          _ = 2 := Real.rpow_one 2
      exact inv_anti₀ (by positivity) h1
    -- Extract strictly sub-invariant nonnegative `Q : ℕ → ℝ`
    rcases (krasikov_dual_cert_iff_transferOp hk α).mp hcert with ⟨Q, hQ_nn, hstrict⟩
    set M := 3 ^ k
    set M1 := 3 ^ (k - 1)
    have hpow : M = 3 * M1 := by
      dsimp only [M, M1]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hpow2 : M1 = 3 * 3 ^ (k - 2) := by
      dsimp only [M1]; conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    set S : ℝ := ∑ a ∈ nonMult3Set k, Q a
    have hS_pos : 0 < S := (krasikov_dual_top_digit_oscillation_bound hk hQ_nn hstrict).1
    set Δ : ℝ := charFuncP 3 α - 1
    have hΔ_le : Δ ≤ (1 - α) / 3 := charFuncP_three_sub_one_le hα_nn (le_of_lt hlt1)
    set σ : ℕ → ℝ := fun a => transferOp k α Q a - Q a
    have hσ_pos : ∀ a ∈ nonMult3Set k, 0 < σ a := fun a ha => sub_pos.mpr (hstrict a ha)
    have hσ_nn : ∀ a ∈ nonMult3Set k, 0 ≤ σ a := fun a ha => le_of_lt (hσ_pos a ha)
    set oscL1 : ℝ := ∑ r ∈ nonMult3Set (k - 1), ∑ j ∈ Finset.range 3, (Q (r + j * M1) - dualMinReal k Q r)
    have hosc_nn : 0 ≤ oscL1 := by
      apply Finset.sum_nonneg; intro r _
      apply Finset.sum_nonneg; intro j hj
      have hj3 : j < 3 := Finset.mem_range.mp hj
      linarith [dualMinReal_le k Q r hj3]
    have hcons : (∑ a ∈ nonMult3Set k, σ a) + (((3 : ℝ) / 2) ^ α / 3) * oscL1 = Δ * S :=
      krasikov_dual_conservation_identity hk α Q
    have hσ_sum_le : ∑ a ∈ nonMult3Set k, σ a ≤ Δ * S := by
      have : 0 ≤ (((3 : ℝ) / 2) ^ α / 3) * oscL1 := mul_nonneg (by positivity) hosc_nn
      linarith
    have hΔS_nn : 0 ≤ Δ * S := le_trans (Finset.sum_nonneg hσ_nn) hσ_sum_le
    have hosc_le : oscL1 ≤ (9 : ℝ) / 4 * (Δ * S) := by
      have h1 : (((3 : ℝ) / 2) ^ α / 3) * oscL1 ≤ Δ * S := by
        have := Finset.sum_nonneg hσ_nn; linarith
      have h2 : (4 : ℝ) / 9 * oscL1 ≤ (((3 : ℝ) / 2) ^ α / 3) * oscL1 :=
        mul_le_mul_of_nonneg_right (by linarith) hosc_nn
      linarith
    -- Define the `L^1` shift seminorm `Ω m := ∑_{x ∈ R_k} |Q((x + 3^m) % 3^k) - Q x|`:
    let Ω : ℕ → ℝ := fun m => ∑ x ∈ nonMult3Set k, |Q ((x + 3 ^ m) % M) - Q x|
    have hΩ_nn : ∀ m, 0 ≤ Ω m := fun m => Finset.sum_nonneg fun _ _ => abs_nonneg _
    -- Useful helper: `∑ |Q((x + 2*3^m) % M) - Q x| ≤ 2 * Ω m`
    have hΩ_two : ∀ m, 1 ≤ m →
        ∑ x ∈ nonMult3Set k, |Q ((x + 2 * 3 ^ m) % M) - Q x| ≤ 2 * Ω m := by
      intro m hm
      have h3m : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
      have htri : ∑ x ∈ nonMult3Set k, |Q ((x + 2 * 3 ^ m) % M) - Q x| ≤
          (∑ x ∈ nonMult3Set k, |Q (((x + 3 ^ m) % M + 3 ^ m) % M) - Q ((x + 3 ^ m) % M)|) +
          (∑ x ∈ nonMult3Set k, |Q ((x + 3 ^ m) % M) - Q x|) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro x _
        have hmod : ((x + 3 ^ m) % M + 3 ^ m) % M = (x + 2 * 3 ^ m) % M := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ring
        rw [hmod]
        calc |Q ((x + 2 * 3 ^ m) % M) - Q x|
            = |(Q ((x + 2 * 3 ^ m) % M) - Q ((x + 3 ^ m) % M)) + (Q ((x + 3 ^ m) % M) - Q x)| := by ring_nf
          _ ≤ |Q ((x + 2 * 3 ^ m) % M) - Q ((x + 3 ^ m) % M)| + |Q ((x + 3 ^ m) % M) - Q x| := abs_add_le _ _
      rw [sum_shift_nonMult3 hk h3m (fun y => |Q ((y + 3 ^ m) % M) - Q y|)] at htri
      dsimp only [Ω]; linarith
    -- Useful helper: `∑ |Q((x + M - 3^m) % M) - Q x| = Ω m` for `3^m ≤ M`
    have hΩ_neg : ∀ m, 1 ≤ m → 3 ^ m ≤ M →
        ∑ x ∈ nonMult3Set k, |Q ((x + (M - 3 ^ m)) % M) - Q x| = Ω m := by
      intro m hm hle
      have h3m : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
      have h3M : 3 ∣ M := dvd_pow_self 3 (by omega)
      have h3sub : 3 ∣ M - 3 ^ m := Nat.dvd_sub h3M h3m
      calc ∑ x ∈ nonMult3Set k, |Q ((x + (M - 3 ^ m)) % M) - Q x|
          = ∑ x ∈ nonMult3Set k, |Q (((x + 3 ^ m) % M + (M - 3 ^ m)) % M) - Q ((x + 3 ^ m) % M)| :=
            (sum_shift_nonMult3 hk h3m (fun y => |Q ((y + (M - 3 ^ m)) % M) - Q y|)).symm
        _ = ∑ x ∈ nonMult3Set k, |Q x - Q ((x + 3 ^ m) % M)| := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx_lt : x < M := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
            have hcan : ((x + 3 ^ m) % M + (M - 3 ^ m)) % M = x := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc,
                show 3 ^ m + (M - 3 ^ m) = M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx_lt]
            rw [hcan]
        _ = Ω m := by
            dsimp only [Ω]
            exact Finset.sum_congr rfl fun x _ => abs_sub_comm _ _
    -- Base case: `Ω (k - 1) ≤ (9 / 2) * (Δ * S)`
    have hBase : Ω (k - 1) ≤ (9 : ℝ) / 2 * (Δ * S) := by
      have h1 : Ω (k - 1) ≤ 2 * oscL1 := by
        dsimp only [Ω, oscL1]
        rw [← sum_lifts_nonMult3 hk (fun x => |Q ((x + M1) % M) - Q x|)]
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro r hr
        have hr_lt : r < M1 := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.zero_mul, Nat.one_mul, add_zero]
        have hm0 : (r + M1) % M = r + M1 := Nat.mod_eq_of_lt (by rw [hpow]; omega)
        have hm1 : (r + M1 + M1) % M = r + 2 * M1 := by
          rw [show r + M1 + M1 = r + 2 * M1 by ring, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
        have hm2 : (r + 2 * M1 + M1) % M = r := by
          rw [show r + 2 * M1 + M1 = r + M by rw [hpow]; ring, Nat.add_mod_right,
            Nat.mod_eq_of_lt (lt_trans hr_lt (by rw [hpow]; omega))]
        rw [hm0, hm1, hm2]
        exact triple_cycle_abs_le_two_osc (Q r) (Q (r + M1)) (Q (r + 2 * M1))
      linarith
    -- Inductive digit-descent step: for `2 ≤ m ≤ k - 1`, `Ω (m - 1) ≤ 7 * Ω m + 9 * (Δ * S)`
    have hStep : ∀ m : ℕ, 2 ≤ m → m ≤ k - 1 → Ω (m - 1) ≤ 7 * Ω m + 9 * (Δ * S) := by
      intro m hm2 hmk
      have h3m_le_M1 : 3 ^ m ≤ M1 := Nat.pow_le_pow_right (by decide) hmk
      have h3m_le_M : 3 ^ m ≤ M := le_trans h3m_le_M1 (by rw [hpow]; omega)
      have h3m1_le_M1 : 3 ^ (m - 1) ≤ M1 := Nat.pow_le_pow_right (by decide) (by omega)
      set s_r : ℕ := 3 ^ (m - 1) + (M1 - 3 ^ m)
      have h3sr : 3 ∣ s_r := by
        have h1 : 3 ∣ 3 ^ (m - 1) := dvd_pow_self 3 (by omega)
        have h2 : 3 ∣ M1 := dvd_pow_self 3 (by omega)
        have h3 : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
        exact Nat.dvd_add h1 (Nat.dvd_sub h2 h3)
      have h3m_dvd : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
      have h3M_dvd : 3 ∣ M := dvd_pow_self 3 (by omega)
      -- Step A: bound `∑_{r ∈ R_{k-1}} |dualMinReal k Q ((r + s_r) % M1) - dualMinReal k Q r|`
      set Sact := (nonMult3Set k).filter (fun a => ((2 * a) % M) % 3 = 1 ∧ (((2 * a) % M - 1) / 3) % 3 ≠ 0)
      have hact_shift : ∀ a ∈ Sact,
          let a' := (a + (M - 3 ^ m)) % M
          let r := ((2 * a) % M - 1) / 3
          a' ∈ Sact ∧ ((2 * a') % M - 1) / 3 = (r + s_r) % M1 := by
        intro a ha
        simp only [Sact, nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
        set a' := (a + (M - 3 ^ m)) % M
        set r := ((2 * a) % M - 1) / 3
        have h3r : 3 * r + 1 = (2 * a) % M := by dsimp only [r]; omega
        have hr_lt : r < M1 := by
          have : (2 * a) % M < 3 * M1 := by rw [← hpow]; exact Nat.mod_lt _ (by positivity)
          dsimp only [r]; omega
        have h3m_eq : 3 * 3 ^ (m - 1) = 3 ^ m := by
          conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        have h2a'_mod : (2 * a') % M = 3 * ((r + s_r) % M1) + 1 := by
          have h1 : (2 * a') % M = (2 * a + 2 * (M - 3 ^ m)) % M := by
            dsimp only [a']; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_add]
          have h2 : (2 * a + 2 * (M - 3 ^ m)) % M = ((2 * a) % M + 2 * (M - 3 ^ m)) % M := by
            symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1, h2, ← h3r]
          have h3sr_eq : 3 * s_r = M - 2 * 3 ^ m := by
            dsimp only [s_r]; rw [mul_add, h3m_eq, Nat.mul_sub_left_distrib, ← hpow]; omega
          have hcong : (3 * r + 1 + 2 * (M - 3 ^ m)) % M = (3 * (r + s_r) + 1) % M := by
            have hadd : 3 * r + 1 + 2 * (M - 3 ^ m) = (3 * (r + s_r) + 1) + M := by omega
            rw [hadd, Nat.add_mod_right]
          rw [hcong]
          have hd := Nat.div_add_mod (r + s_r) M1
          have hrew : 3 * (r + s_r) + 1 = M * ((r + s_r) / M1) + (3 * ((r + s_r) % M1) + 1) := by
            rw [hpow]; linarith
          have hlt : 3 * ((r + s_r) % M1) + 1 < M := by
            have := Nat.mod_lt (r + s_r) (show 0 < M1 by positivity)
            rw [hpow]; omega
          rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        have hr'_mod3 : ((r + s_r) % M1) % 3 ≠ 0 := by
          have hm1 : ((r + s_r) % M1) % 3 = (r + s_r) % 3 := by rw [hpow2]; exact Nat.mod_mul_right_mod _ _ _
          rcases h3sr with ⟨q, hq⟩
          rw [hm1, hq, Nat.add_mul_mod_self_left]; exact ha.2.2
        have ha'_mem : a' ∈ Sact := by
          simp only [Sact, nonMult3Set, Finset.mem_filter, Finset.mem_range]
          have hmem : a' ∈ nonMult3Set k :=
            shift_add_mem_nonMult3 hk (Nat.dvd_sub h3M_dvd h3m_dvd) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha.1.1, ha.1.2⟩)
          simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hmem
          refine ⟨hmem, by rw [h2a'_mod]; omega, ?_⟩
          rw [h2a'_mod, show (3 * ((r + s_r) % M1) + 1 - 1) / 3 = (r + s_r) % M1 by omega]
          exact hr'_mod3
        exact ⟨ha'_mem, by rw [h2a'_mod]; omega⟩
      have hmin_sum :
          ∑ r ∈ nonMult3Set (k - 1), |dualMinReal k Q ((r + s_r) % M1) - dualMinReal k Q r| ≤
            (27 : ℝ) / 16 * Ω m + (3 : ℝ) / 2 * (Δ * S) := by
        have hbij :
            ∑ r ∈ nonMult3Set (k - 1), |dualMinReal k Q ((r + s_r) % M1) - dualMinReal k Q r| =
            ∑ a ∈ Sact, |dualMReal k Q ((a + (M - 3 ^ m)) % M) - dualMReal k Q a| := by
          symm
          have h1 := sum_active_nonMult3 hk (fun r => |dualMinReal k Q ((r + s_r) % M1) - dualMinReal k Q r|)
          rw [← Finset.sum_filter] at h1
          rw [← h1]
          refine Finset.sum_congr rfl fun a ha => ?_
          rcases hact_shift a ha with ⟨ha'_mem, hr'_eq⟩
          have ha_act := (Finset.mem_filter.mp ha).2
          have ha'_act := (Finset.mem_filter.mp ha'_mem).2
          dsimp only [M] at ha_act ha'_act hr'_eq ⊢
          unfold dualMReal
          rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn ha_act)),
            ite_eq_left_iff.mpr (fun hn => False.elim (hn ha'_act)), hr'_eq]
        rw [hbij]
        have hpt : ∀ a ∈ Sact,
            ((3 : ℝ) / 2) ^ α * |dualMReal k Q ((a + (M - 3 ^ m)) % M) - dualMReal k Q a| ≤
              |Q ((a + (M - 3 ^ m)) % M) - Q a| +
              (2 : ℝ) ^ (-α) * |Q ((2 * ((a + (M - 3 ^ m)) % M)) % M) - Q ((2 * a) % M)| +
              (σ ((a + (M - 3 ^ m)) % M) + σ a) := by
          intro a ha
          set a' := (a + (M - 3 ^ m)) % M
          have ha_mem : a ∈ nonMult3Set k := (Finset.mem_filter.mp ha).1
          have ha'_mem : a' ∈ nonMult3Set k := (Finset.mem_filter.mp (hact_shift a ha).1).1
          have hrel : ((3 : ℝ) / 2) ^ α * (dualMReal k Q a' - dualMReal k Q a) =
              (Q a' - Q a) - (2 : ℝ) ^ (-α) * (Q ((2 * a') % M) - Q ((2 * a) % M)) + (σ a' - σ a) := by
            dsimp only [σ]; unfold transferOp; ring
          have hposA : (0 : ℝ) < ((3 : ℝ) / 2) ^ α := by positivity
          have hposB : (0 : ℝ) < (2 : ℝ) ^ (-α) := by positivity
          rw [← abs_of_pos hposA, ← abs_mul, hrel]
          have h1 := abs_add_le ((Q a' - Q a) - (2 : ℝ) ^ (-α) * (Q ((2 * a') % M) - Q ((2 * a) % M))) (σ a' - σ a)
          have h2 := abs_sub (Q a' - Q a) ((2 : ℝ) ^ (-α) * (Q ((2 * a') % M) - Q ((2 * a) % M)))
          have h3 : |(2 : ℝ) ^ (-α) * (Q ((2 * a') % M) - Q ((2 * a) % M))| =
              (2 : ℝ) ^ (-α) * |Q ((2 * a') % M) - Q ((2 * a) % M)| := by
            rw [abs_mul, abs_of_pos hposB]
          have h4 : |σ a' - σ a| ≤ σ a' + σ a := by
            have := hσ_nn a ha_mem; have := hσ_nn a' ha'_mem
            rw [abs_le]; constructor <;> linarith
          linarith
        have hsum_A :
            ((3 : ℝ) / 2) ^ α * ∑ a ∈ Sact, |dualMReal k Q ((a + (M - 3 ^ m)) % M) - dualMReal k Q a| ≤
              (∑ a ∈ nonMult3Set k, |Q ((a + (M - 3 ^ m)) % M) - Q a|) +
              (2 : ℝ) ^ (-α) * (∑ a ∈ nonMult3Set k, |Q ((2 * ((a + (M - 3 ^ m)) % M)) % M) - Q ((2 * a) % M)|) +
              ((∑ a ∈ nonMult3Set k, σ ((a + (M - 3 ^ m)) % M)) + ∑ a ∈ nonMult3Set k, σ a) := by
          rw [Finset.mul_sum]
          refine le_trans (Finset.sum_le_sum hpt) ?_
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hsub : Sact ⊆ nonMult3Set k := Finset.filter_subset _ _
          have hle1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => |Q ((a + (M - 3 ^ m)) % M) - Q a|)
            hsub (fun _ _ _ => abs_nonneg _)
          have hle2 := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun a => |Q ((2 * ((a + (M - 3 ^ m)) % M)) % M) - Q ((2 * a) % M)|)
            hsub (fun _ _ _ => abs_nonneg _)
          have hle3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => σ ((a + (M - 3 ^ m)) % M)) hsub
            (fun a ha _ => hσ_nn _ (shift_add_mem_nonMult3 hk (Nat.dvd_sub h3M_dvd h3m_dvd) ha))
          have hle4 := Finset.sum_le_sum_of_subset_of_nonneg (f := σ) hsub (fun a ha _ => hσ_nn a ha)
          have hBnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-α) := by positivity
          have hm2 := mul_le_mul_of_nonneg_left hle2 hBnn
          linarith
        have h2_term :
            ∑ a ∈ nonMult3Set k, |Q ((2 * ((a + (M - 3 ^ m)) % M)) % M) - Q ((2 * a) % M)| ≤ 2 * Ω m := by
          have hrew :
              ∑ a ∈ nonMult3Set k, |Q ((2 * ((a + (M - 3 ^ m)) % M)) % M) - Q ((2 * a) % M)| =
              ∑ b ∈ nonMult3Set k, |Q ((b + 2 * (M - 3 ^ m)) % M) - Q b| := by
            rw [← sum_two_mul_nonMult3 (by omega) (fun b => |Q ((b + 2 * (M - 3 ^ m)) % M) - Q b|)]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hmod : (2 * ((a + (M - 3 ^ m)) % M)) % M = ((2 * a) % M + 2 * (M - 3 ^ m)) % M := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_add]
              symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [hmod]
          rw [hrew]
          have h2shift :
              ∑ b ∈ nonMult3Set k, |Q ((b + 2 * (M - 3 ^ m)) % M) - Q b| =
              ∑ b ∈ nonMult3Set k, |Q ((b + 2 * 3 ^ m) % M) - Q b| := by
            have h3_2m : 3 ∣ 2 * 3 ^ m := dvd_mul_of_dvd_right h3m_dvd 2
            calc ∑ b ∈ nonMult3Set k, |Q ((b + 2 * (M - 3 ^ m)) % M) - Q b|
                = ∑ b ∈ nonMult3Set k, |Q (((b + 2 * 3 ^ m) % M + 2 * (M - 3 ^ m)) % M) - Q ((b + 2 * 3 ^ m) % M)| :=
                  (sum_shift_nonMult3 hk h3_2m (fun y => |Q ((y + 2 * (M - 3 ^ m)) % M) - Q y|)).symm
              _ = ∑ b ∈ nonMult3Set k, |Q b - Q ((b + 2 * 3 ^ m) % M)| := by
                  refine Finset.sum_congr rfl fun b hb => ?_
                  have hb_lt : b < M := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
                  have hcan : ((b + 2 * 3 ^ m) % M + 2 * (M - 3 ^ m)) % M = b := by
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc,
                      show 2 * 3 ^ m + 2 * (M - 3 ^ m) = M * 2 by omega,
                      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt]
                  rw [hcan]
              _ = ∑ b ∈ nonMult3Set k, |Q ((b + 2 * 3 ^ m) % M) - Q b| :=
                  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
          rw [h2shift]
          exact hΩ_two m (by omega)
        rw [hΩ_neg m (by omega) h3m_le_M,
          sum_shift_nonMult3 hk (Nat.dvd_sub h3M_dvd h3m_dvd) σ] at hsum_A
        have hB_mul : (2 : ℝ) ^ (-α) * ∑ a ∈ nonMult3Set k, |Q ((2 * ((a + (M - 3 ^ m)) % M)) % M) - Q ((2 * a) % M)| ≤
            ((5 : ℝ) / 8) * (2 * Ω m) := by
          have h1 := mul_le_mul_of_nonneg_left h2_term (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-α))
          have h2 := mul_le_mul_of_nonneg_right h2neg_le (show 0 ≤ 2 * Ω m by linarith [hΩ_nn m])
          linarith
        have hRHS_bound : ((3 : ℝ) / 2) ^ α * ∑ a ∈ Sact, |dualMReal k Q ((a + (M - 3 ^ m)) % M) - dualMReal k Q a| ≤
            (9 : ℝ) / 4 * Ω m + 2 * (Δ * S) := by linarith
        have hLHS_ge : (4 : ℝ) / 3 * ∑ a ∈ Sact, |dualMReal k Q ((a + (M - 3 ^ m)) % M) - dualMReal k Q a| ≤
            ((3 : ℝ) / 2) ^ α * ∑ a ∈ Sact, |dualMReal k Q ((a + (M - 3 ^ m)) % M) - dualMReal k Q a| :=
          mul_le_mul_of_nonneg_right h32_ge (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        linarith
      -- Step B: lift from `R_{k-1}` to `R_k` with `s_r' := 3^(m-1) + (M - 3^m)` (which agrees with `s_r` mod `M1`)
      have hsr'_shift : ∑ x ∈ nonMult3Set k, |Q ((x + (3 ^ (m - 1) + (M - 3 ^ m))) % M) - Q x| ≤
          2 * oscL1 + 3 * ∑ r ∈ nonMult3Set (k - 1), |dualMinReal k Q ((r + s_r) % M1) - dualMinReal k Q r| := by
        set s_r' := 3 ^ (m - 1) + (M - 3 ^ m)
        have h3sr' : 3 ∣ s_r' :=
          Nat.dvd_add (dvd_pow_self 3 (by omega)) (Nat.dvd_sub h3M_dvd h3m_dvd)
        have hsr'_mod : ∀ r : ℕ, (r + s_r') % M1 = (r + s_r) % M1 := fun r => by
          dsimp only [s_r', s_r]
          have hrew : r + (3 ^ (m - 1) + (M - 3 ^ m)) = (r + (3 ^ (m - 1) + (M1 - 3 ^ m))) + M1 * 2 := by
            rw [hpow]; omega
          rw [hrew, Nat.add_mul_mod_self_left]
        have htri : ∑ x ∈ nonMult3Set k, |Q ((x + s_r') % M) - Q x| ≤
            (∑ x ∈ nonMult3Set k, (Q ((x + s_r') % M) - dualMinReal k Q (((x + s_r') % M) % M1))) +
            (∑ x ∈ nonMult3Set k, |dualMinReal k Q (((x + s_r') % M) % M1) - dualMinReal k Q (x % M1)|) +
            (∑ x ∈ nonMult3Set k, (Q x - dualMinReal k Q (x % M1))) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro x hx
          have hmin_le : ∀ y ∈ nonMult3Set k, dualMinReal k Q (y % M1) ≤ Q y := by
            intro y hy
            have hy_lt : y < M := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
            have hy_eq : y = y % M1 + (y / M1) * M1 := by have := Nat.div_add_mod y M1; linarith
            have hq_lt : y / M1 < 3 := by
              have : y < M1 * 3 := by rw [mul_comm, ← hpow]; exact hy_lt
              exact Nat.div_lt_of_lt_mul this
            conv_rhs => rw [hy_eq]
            exact dualMinReal_le k Q (y % M1) hq_lt
          have h1 := hmin_le x hx
          have h2 := hmin_le ((x + s_r') % M) (shift_add_mem_nonMult3 hk h3sr' hx)
          have hsplit : Q ((x + s_r') % M) - Q x =
              (Q ((x + s_r') % M) - dualMinReal k Q (((x + s_r') % M) % M1)) +
              (dualMinReal k Q (((x + s_r') % M) % M1) - dualMinReal k Q (x % M1)) -
              (Q x - dualMinReal k Q (x % M1)) := by ring
          rw [hsplit]
          have ha1 := abs_sub ((Q ((x + s_r') % M) - dualMinReal k Q (((x + s_r') % M) % M1)) +
            (dualMinReal k Q (((x + s_r') % M) % M1) - dualMinReal k Q (x % M1)))
            (Q x - dualMinReal k Q (x % M1))
          have ha2 := abs_add_le (Q ((x + s_r') % M) - dualMinReal k Q (((x + s_r') % M) % M1))
            (dualMinReal k Q (((x + s_r') % M) % M1) - dualMinReal k Q (x % M1))
          rw [abs_of_nonneg (sub_nonneg.mpr h1)] at ha1
          rw [abs_of_nonneg (sub_nonneg.mpr h2)] at ha2
          linarith
        have hosc_eq : ∑ x ∈ nonMult3Set k, (Q x - dualMinReal k Q (x % M1)) = oscL1 := by
          rw [← sum_lifts_nonMult3 hk (fun x => Q x - dualMinReal k Q (x % M1))]
          dsimp only [oscL1]
          refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun j _ => ?_
          have hr_lt : r < M1 := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
          rw [mul_comm j M1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
        have hmid_eq :
            ∑ x ∈ nonMult3Set k, |dualMinReal k Q (((x + s_r') % M) % M1) - dualMinReal k Q (x % M1)| =
              3 * ∑ r ∈ nonMult3Set (k - 1), |dualMinReal k Q ((r + s_r) % M1) - dualMinReal k Q r| := by
          rw [← sum_lifts_nonMult3 hk]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_lt : r < M1 := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
          have hmod_M : ∀ j : ℕ, (((r + j * M1 + s_r') % M) % M1) = (r + s_r) % M1 := fun j => by
            have h1 : ((r + j * M1 + s_r') % M) % M1 = (r + j * M1 + s_r') % M1 := by
              rw [hpow, mul_comm 3 M1]; exact Nat.mod_mul_right_mod _ _ _
            rw [h1, show r + j * M1 + s_r' = (r + s_r') + M1 * j by ring, Nat.add_mul_mod_self_left, hsr'_mod]
          have hmod_r : ∀ j : ℕ, (r + j * M1) % M1 = r := fun j => by
            rw [mul_comm j M1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
          have hcongr : ∑ j ∈ Finset.range 3, |dualMinReal k Q (((r + j * M1 + s_r') % M) % M1) - dualMinReal k Q ((r + j * M1) % M1)| =
              ∑ _j ∈ Finset.range 3, |dualMinReal k Q ((r + s_r) % M1) - dualMinReal k Q r| :=
            Finset.sum_congr rfl fun j _ => by rw [hmod_M j, hmod_r j]
          rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
        rw [sum_shift_nonMult3 hk h3sr' (fun y => Q y - dualMinReal k Q (y % M1)), hosc_eq, hmid_eq] at htri
        linarith
      have hfinal_m : Ω (m - 1) ≤
          (∑ x ∈ nonMult3Set k, |Q ((x + (3 ^ (m - 1) + (M - 3 ^ m))) % M) - Q x|) + Ω m := by
        set s_r' := 3 ^ (m - 1) + (M - 3 ^ m)
        have h3sr' : 3 ∣ s_r' :=
          Nat.dvd_add (dvd_pow_self 3 (by omega)) (Nat.dvd_sub h3M_dvd h3m_dvd)
        have htri : Ω (m - 1) ≤
            (∑ x ∈ nonMult3Set k, |Q (((x + s_r') % M + 3 ^ m) % M) - Q ((x + s_r') % M)|) +
            (∑ x ∈ nonMult3Set k, |Q ((x + s_r') % M) - Q x|) := by
          dsimp only [Ω]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro x _
          have hmod : ((x + s_r') % M + 3 ^ m) % M = (x + 3 ^ (m - 1)) % M := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hrew : x + s_r' + 3 ^ m = (x + 3 ^ (m - 1)) + M := by dsimp only [s_r']; omega
            rw [hrew, Nat.add_mod_right]
          rw [hmod]
          calc |Q ((x + 3 ^ (m - 1)) % M) - Q x|
              = |(Q ((x + 3 ^ (m - 1)) % M) - Q ((x + s_r') % M)) + (Q ((x + s_r') % M) - Q x)| := by ring_nf
            _ ≤ |Q ((x + 3 ^ (m - 1)) % M) - Q ((x + s_r') % M)| + |Q ((x + s_r') % M) - Q x| := abs_add_le _ _
        rw [sum_shift_nonMult3 hk h3sr' (fun y => |Q ((y + 3 ^ m) % M) - Q y|)] at htri
        dsimp only [Ω] at htri ⊢
        linarith
      have hΩm_nn := hΩ_nn m
      linarith
    -- Solve recursion by induction on `t`: `Ω (k - 1 - t) ≤ (6 * 7^t - 3/2) * (Δ * S)` for `t ≤ k - 2`
    have hRec : ∀ t : ℕ, t ≤ k - 2 → Ω (k - 1 - t) ≤ (6 * (7 : ℝ) ^ t - (3 : ℝ) / 2) * (Δ * S) := by
      intro t ht
      induction t with
      | zero =>
        simp only [Nat.sub_zero, pow_zero, mul_one]
        linarith
      | succ t ih =>
        have hstep_t := hStep (k - 1 - t) (by omega) (by omega)
        have hsub_eq : k - 1 - t - 1 = k - 1 - (t + 1) := by omega
        rw [hsub_eq] at hstep_t
        have hih := ih (by omega)
        have hpow_succ : (7 : ℝ) ^ (t + 1) = 7 * (7 : ℝ) ^ t := by rw [pow_succ']
        rw [hpow_succ]
        linarith
    have hΩ1 : Ω 1 ≤ (6 * (7 : ℝ) ^ (k - 2) - (3 : ℝ) / 2) * (Δ * S) := by
      have h := hRec (k - 2) (le_refl _)
      rwa [show k - 1 - (k - 2) = 1 by omega] at h
    -- Final step at `m = 1`: compare active `a ≡ 2 (mod 9)` vs inactive `a + 3 ≡ 5 (mod 9)`!
    set S2 := (nonMult3Set k).filter (fun a => a % 9 = 2)
    have hpow9 : M = 9 * 3 ^ (k - 2) := by
      dsimp only [M]
      have h1 : 3 ^ k = 3 ^ 2 * 3 ^ (k - 2) := by rw [← pow_add, show 2 + (k - 2) = k by omega]
      simpa using h1
    have hS2_bij :
        ∑ a ∈ S2, dualMReal k Q a = ∑ r ∈ (nonMult3Set (k - 1)).filter (fun r => r % 3 = 1), dualMinReal k Q r := by
      refine Finset.sum_bij (fun a _ => ((2 * a) % M - 1) / 3) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [S2, nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
        have hm9 : ((2 * a) % M) % 9 = 4 := by rw [hpow9, Nat.mod_mul_right_mod]; omega
        have hlt : (2 * a) % M < 3 * M1 := by rw [← hpow]; exact Nat.mod_lt _ (by positivity)
        exact ⟨⟨by dsimp only [M1] at hlt; omega, by omega⟩, by omega⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [S2, nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
        have hm1 : ((2 * a₁) % M) % 9 = 4 := by rw [hpow9, Nat.mod_mul_right_mod]; omega
        have hm2 : ((2 * a₂) % M) % 9 = 4 := by rw [hpow9, Nat.mod_mul_right_mod]; omega
        have hta : (2 * a₁) % M = (2 * a₂) % M := by omega
        have h := congrArg (fun z => (inv2Step k * z) % M) hta
        rw [inv2Step23_mul_two_mod, inv2Step23_mul_two_mod, Nat.mod_eq_of_lt ha₁.1.1, Nat.mod_eq_of_lt ha₂.1.1] at h
        exact h
      · intro r hr
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr
        set a := (inv2Step k * (3 * r + 1)) % M
        have hr_M1 : r < M1 := hr.1.1
        have h3r_lt : 3 * r + 1 < M := by rw [hpow]; omega
        have h2a : (2 * a) % M = 3 * r + 1 := by
          dsimp only [a]; rw [two_mul_inv2Step23_mod, Nat.mod_eq_of_lt h3r_lt]
        have ha_mod9 : a % 9 = 2 := by
          have h1 : ((2 * a) % M) % 9 = (2 * a) % 9 := by rw [hpow9]; exact Nat.mod_mul_right_mod _ _ _
          rw [h2a] at h1; omega
        have ha_mem : a ∈ S2 := by
          simp only [S2, nonMult3Set, Finset.mem_filter, Finset.mem_range]
          exact ⟨⟨Nat.mod_lt _ (by positivity), by omega⟩, ha_mod9⟩
        exact ⟨a, ha_mem, by rw [h2a]; omega⟩
      · intro a ha
        simp only [S2, nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
        have hm9 : ((2 * a) % M) % 9 = 4 := by rw [hpow9, Nat.mod_mul_right_mod]; omega
        have hact : ((2 * a) % 3 ^ k) % 3 = 1 ∧ (((2 * a) % 3 ^ k - 1) / 3) % 3 ≠ 0 := by
          dsimp only [M] at hm9; exact ⟨by omega, by omega⟩
        unfold dualMReal; rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hact))]
    have hS2_bound :
        ((3 : ℝ) / 2) ^ α * ∑ a ∈ S2, dualMReal k Q a ≤ (9 : ℝ) / 4 * Ω 1 + 2 * (Δ * S) := by
      have hpt : ∀ a ∈ S2,
          ((3 : ℝ) / 2) ^ α * dualMReal k Q a ≤
            |Q ((a + 3) % M) - Q a| + (2 : ℝ) ^ (-α) * |Q ((2 * ((a + 3) % M)) % M) - Q ((2 * a) % M)| +
            (σ ((a + 3) % M) + σ a) := by
        intro a ha
        have ha_mem : a ∈ nonMult3Set k := (Finset.mem_filter.mp ha).1
        have ha_mod9 : a % 9 = 2 := (Finset.mem_filter.mp ha).2
        have ha'_mem : (a + 3) % M ∈ nonMult3Set k := shift_add_mem_nonMult3 hk (dvd_refl 3) ha_mem
        have ha'_mod9 : ((a + 3) % M) % 9 = 5 := by rw [hpow9, Nat.mod_mul_right_mod]; omega
        have hinact : dualMReal k Q ((a + 3) % M) = 0 := by
          unfold dualMReal
          set x := (2 * ((a + 3) % M)) % 3 ^ k
          have hm9 : x % 9 = 1 := by
            have h1 : ((2 * ((a + 3) % M)) % M) % 9 = (2 * ((a + 3) % M)) % 9 := by
              rw [hpow9]; exact Nat.mod_mul_right_mod _ _ _
            dsimp only [x, M] at h1 ⊢
            rw [h1, Nat.mul_mod, ha'_mod9]
          have hr0 : ((x - 1) / 3) % 3 = 0 := by omega
          simp [x, hr0]
        have hrel : ((3 : ℝ) / 2) ^ α * dualMReal k Q a =
            (Q a - Q ((a + 3) % M)) + (2 : ℝ) ^ (-α) * (Q ((2 * ((a + 3) % M)) % M) - Q ((2 * a) % M)) +
            (σ a - σ ((a + 3) % M)) := by
          dsimp only [σ]; unfold transferOp; rw [hinact]; ring
        have h1 : Q a - Q ((a + 3) % M) ≤ |Q ((a + 3) % M) - Q a| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have h2 : Q ((2 * ((a + 3) % M)) % M) - Q ((2 * a) % M) ≤ |Q ((2 * ((a + 3) % M)) % M) - Q ((2 * a) % M)| :=
          le_abs_self _
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-α))
        have h4 := hσ_nn _ ha'_mem
        linarith
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum hpt) ?_
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsub : S2 ⊆ nonMult3Set k := Finset.filter_subset _ _
      have hle1 : ∑ a ∈ S2, |Q ((a + 3) % M) - Q a| ≤ Ω 1 := by
        dsimp only [Ω]; rw [pow_one]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      have hle2 : ∑ a ∈ S2, |Q ((2 * ((a + 3) % M)) % M) - Q ((2 * a) % M)| ≤ 2 * Ω 1 := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)) ?_
        have hrew : ∑ a ∈ nonMult3Set k, |Q ((2 * ((a + 3) % M)) % M) - Q ((2 * a) % M)| =
            ∑ b ∈ nonMult3Set k, |Q ((b + 2 * 3 ^ 1) % M) - Q b| := by
          rw [← sum_two_mul_nonMult3 (by omega) (fun b => |Q ((b + 2 * 3 ^ 1) % M) - Q b|)]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hmod : (2 * ((a + 3) % M)) % M = ((2 * a) % M + 2 * 3 ^ 1) % M := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_add, pow_one]
            symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hmod]
        rw [hrew]; exact hΩ_two 1 (le_refl 1)
      have hle3 : ∑ a ∈ S2, σ ((a + 3) % M) ≤ ∑ a ∈ nonMult3Set k, σ a := by
        rw [← sum_shift_nonMult3 hk (dvd_refl 3) σ]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a ha _ => hσ_nn _ (shift_add_mem_nonMult3 hk (dvd_refl 3) ha))
      have hle4 : ∑ a ∈ S2, σ a ≤ ∑ a ∈ nonMult3Set k, σ a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a ha _ => hσ_nn a ha)
      have hB_mul : (2 : ℝ) ^ (-α) * ∑ a ∈ S2, |Q ((2 * ((a + 3) % M)) % M) - Q ((2 * a) % M)| ≤
          ((5 : ℝ) / 8) * (2 * Ω 1) := by
        have h1 := mul_le_mul_of_nonneg_left hle2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-α))
        have h2 := mul_le_mul_of_nonneg_right h2neg_le (show 0 ≤ 2 * Ω 1 by linarith [hΩ_nn 1])
        linarith
      linarith
    -- Relate `∑_{r % 3 = 1} dualMinReal k Q r` to `∑_{x % 3 = 1} Q x`
    set S_mod1 : ℝ := ∑ x ∈ (nonMult3Set k).filter (fun x => x % 3 = 1), Q x
    have hS_mod1_upper : S_mod1 ≤ (81 : ℝ) / 16 * Ω 1 + (27 : ℝ) / 4 * (Δ * S) := by
      have hsum_dmin_nn : 0 ≤ ∑ r ∈ (nonMult3Set (k - 1)).filter (fun r => r % 3 = 1), dualMinReal k Q r := by
        apply Finset.sum_nonneg; intro r hr
        have hr_mem : r ∈ nonMult3Set (k - 1) := (Finset.mem_filter.mp hr).1
        unfold dualMinReal
        exact le_min (hQ_nn _ (by simpa using lift_mem_nonMult3 hk hr_mem (by decide : 0 < 3)))
          (le_min (hQ_nn _ (by simpa using lift_mem_nonMult3 hk hr_mem (by decide : 1 < 3)))
            (hQ_nn _ (lift_mem_nonMult3 hk hr_mem (by decide : 2 < 3))))
      have hdmin_le : ∑ r ∈ (nonMult3Set (k - 1)).filter (fun r => r % 3 = 1), dualMinReal k Q r ≤
          (27 : ℝ) / 16 * Ω 1 + (3 : ℝ) / 2 * (Δ * S) := by
        rw [hS2_bij] at hS2_bound
        have h1 := mul_le_mul_of_nonneg_right h32_ge hsum_dmin_nn
        linarith
      have hlift_mod1 : S_mod1 =
          ∑ r ∈ (nonMult3Set (k - 1)).filter (fun r => r % 3 = 1), ∑ j ∈ Finset.range 3, Q (r + j * M1) := by
        dsimp only [S_mod1]
        rw [Finset.sum_filter, ← sum_lifts_nonMult3 hk (fun x => if x % 3 = 1 then Q x else 0),
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with hr1
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hm : (r + j * 3 ^ (k - 1)) % 3 = r % 3 := by
            dsimp only [M1] at hpow2
            rw [hpow2, show r + j * (3 * 3 ^ (k - 2)) = r + 3 * (j * 3 ^ (k - 2)) by ring,
              Nat.add_mul_mod_self_left]
          simp [hm, hr1]; rfl
        · apply Finset.sum_eq_zero; intro j _
          have hm : (r + j * 3 ^ (k - 1)) % 3 = r % 3 := by
            dsimp only [M1] at hpow2
            rw [hpow2, show r + j * (3 * 3 ^ (k - 2)) = r + 3 * (j * 3 ^ (k - 2)) by ring,
              Nat.add_mul_mod_self_left]
          simp [hm, hr1]
      have hdiff_le :
          S_mod1 - 3 * ∑ r ∈ (nonMult3Set (k - 1)).filter (fun r => r % 3 = 1), dualMinReal k Q r ≤ oscL1 := by
        rw [hlift_mod1, Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hrew :
            ∑ r ∈ (nonMult3Set (k - 1)).filter (fun r => r % 3 = 1),
              ((∑ j ∈ Finset.range 3, Q (r + j * M1)) - 3 * dualMinReal k Q r) =
            ∑ r ∈ (nonMult3Set (k - 1)).filter (fun r => r % 3 = 1),
              ∑ j ∈ Finset.range 3, (Q (r + j * M1) - dualMinReal k Q r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
        rw [hrew]
        dsimp only [oscL1]
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro r _ _
        apply Finset.sum_nonneg; intro j hj
        have hj3 : j < 3 := Finset.mem_range.mp hj
        linarith [dualMinReal_le k Q r hj3]
      linarith
    -- Lower bound on `S_mod1` from `x % 3 = 1` being inactive: `S_mod1 ≥ (1/3) * S - (2/3) * (Δ * S)`
    have hS_mod1_lower : (1 : ℝ) / 3 * S - (2 : ℝ) / 3 * (Δ * S) ≤ S_mod1 := by
      set S_mod2 : ℝ := ∑ x ∈ (nonMult3Set k).filter (fun x => x % 3 = 2), Q x
      have hS_split : S_mod1 + S_mod2 = S := by
        dsimp only [S_mod1, S_mod2, S]
        rw [← Finset.sum_filter_add_sum_filter_not (nonMult3Set k) (fun x => x % 3 = 1)]
        congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext x; simp only [Finset.mem_filter, nonMult3Set, Finset.mem_range]; omega
      have h12_eq : S_mod1 + ∑ x ∈ (nonMult3Set k).filter (fun x => x % 3 = 1), σ x = (2 : ℝ) ^ (-α) * S_mod2 := by
        dsimp only [S_mod1, S_mod2]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        have hpt : ∑ x ∈ (nonMult3Set k).filter (fun x => x % 3 = 1), (Q x + σ x) =
            ∑ x ∈ (nonMult3Set k).filter (fun x => x % 3 = 1), (2 : ℝ) ^ (-α) * Q ((2 * x) % M) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx1 : x % 3 = 1 := (Finset.mem_filter.mp hx).2
          have hin : dualMReal k Q x = 0 := by
            unfold dualMReal
            have hm : ((2 * x) % 3 ^ k) % 3 = 2 := by
              dsimp only [M] at hpow; rw [hpow, Nat.mod_mul_right_mod]; omega
            simp [hm]
          dsimp only [σ]; unfold transferOp; rw [hin]; ring
        rw [hpt]
        refine Finset.sum_bij (fun x _ => (2 * x) % M) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, nonMult3Set, Finset.mem_range] at hx ⊢
          have hm : ((2 * x) % M) % 3 = 2 := by rw [hpow, Nat.mod_mul_right_mod]; omega
          exact ⟨⟨Nat.mod_lt _ (by positivity), by omega⟩, hm⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [Finset.mem_filter, nonMult3Set, Finset.mem_range] at hx₁ hx₂
          have h := congrArg (fun z => (inv2Step k * z) % M) heq
          rw [inv2Step23_mul_two_mod, inv2Step23_mul_two_mod, Nat.mod_eq_of_lt hx₁.1.1, Nat.mod_eq_of_lt hx₂.1.1] at h
          exact h
        · intro y hy
          simp only [Finset.mem_filter, nonMult3Set, Finset.mem_range] at hy
          set x := (inv2Step k * y) % M
          have h2x : (2 * x) % M = y := by dsimp only [x]; rw [two_mul_inv2Step23_mod, Nat.mod_eq_of_lt hy.1.1]
          have hx1 : x % 3 = 1 := by
            have hm : ((2 * x) % M) % 3 = (2 * x) % 3 := by rw [hpow]; exact Nat.mod_mul_right_mod _ _ _
            rw [h2x, hy.2] at hm; omega
          exact ⟨x, by simp only [Finset.mem_filter, nonMult3Set, Finset.mem_range]; exact ⟨⟨Nat.mod_lt _ (by positivity), by omega⟩, hx1⟩, h2x⟩
        · intro _ _; rfl
      have hS2_nn : 0 ≤ S_mod2 := Finset.sum_nonneg fun x hx => hQ_nn x (Finset.mem_filter.mp hx).1
      have hσ1_le : ∑ x ∈ (nonMult3Set k).filter (fun x => x % 3 = 1), σ x ≤ Δ * S :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x hx _ => hσ_nn x hx)) hσ_sum_le
      have h2m := mul_le_mul_of_nonneg_right h2neg_ge hS2_nn
      linarith
    -- Final algebraic contradiction!
    have hcomb : (1 : ℝ) / 3 * S ≤ (243 : ℝ) / 8 * (7 : ℝ) ^ (k - 2) * (Δ * S) := by
      have h1 : (1 : ℝ) / 3 * S ≤ (81 : ℝ) / 16 * Ω 1 + (89 : ℝ) / 12 * (Δ * S) := by linarith
      have h2 : (81 : ℝ) / 16 * Ω 1 ≤ (81 : ℝ) / 16 * ((6 * (7 : ℝ) ^ (k - 2) - (3 : ℝ) / 2) * (Δ * S)) :=
        mul_le_mul_of_nonneg_left hΩ1 (by norm_num)
      linarith
    have hcomb2 : (1 : ℝ) / 3 * S ≤ (243 : ℝ) / 8 * (7 : ℝ) ^ (k - 2) * (((1 - α) / 3) * S) := by
      have hΔm := mul_le_mul_of_nonneg_right hΔ_le (le_of_lt hS_pos)
      have hpos : (0 : ℝ) ≤ (243 : ℝ) / 8 * (7 : ℝ) ^ (k - 2) := by positivity
      have := mul_le_mul_of_nonneg_left hΔm hpos
      linarith
    have h1_le : (1 : ℝ) ≤ (243 : ℝ) / 8 * (7 : ℝ) ^ (k - 2) * (1 - α) := by
      have hrew : (243 : ℝ) / 8 * (7 : ℝ) ^ (k - 2) * (((1 - α) / 3) * S) =
          ((243 : ℝ) / 8 * (7 : ℝ) ^ (k - 2) * (1 - α)) * ((1 : ℝ) / 3 * S) := by ring
      rw [hrew] at hcomb2
      have hS3 : (0 : ℝ) < (1 : ℝ) / 3 * S := by positivity
      exact le_of_mul_le_mul_right (by linarith) hS3
    have hgap_ub : 1 - α ≤ 1 / (32 * (7 : ℝ) ^ (k - 2)) := by linarith
    have hprod_le : (243 : ℝ) / 8 * (7 : ℝ) ^ (k - 2) * (1 - α) ≤ 243 / 256 := by
      have hpos : (0 : ℝ) ≤ (243 : ℝ) / 8 * (7 : ℝ) ^ (k - 2) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hgap_ub hpos
      have hne : (7 : ℝ) ^ (k - 2) ≠ 0 := ne_of_gt (by positivity)
      have heq : (243 : ℝ) / 8 * (7 : ℝ) ^ (k - 2) * (1 / (32 * (7 : ℝ) ^ (k - 2))) = 243 / 256 := by
        field_simp; norm_num
      linarith
    linarith

/-- **Master Wave 23C Asymptotic Frontier & General `p n + 1` Synthesis Theorem:**
combines all three pillars into one unified statement:
1. `alphaStar k` is monotone nondecreasing for `k ≥ 2`, converges to a limit `L ∈ [43/50, 1]`,
   and satisfies the explicit finite-level gap `alphaStar k ≤ 1 - 1 / (32 · 7^{k - 2})` for EVERY `k ≥ 2`;
2. Exact two-sided brackets for `k = 2..8` plus the `k = 13` record `43 / 50 < alphaStar 13`;
3. `p = 3` is the unique odd multiplier `p ≥ 3` escaping the uniform primal ceiling, while EVERY
   odd `p ≥ 5` is capped below `min (163 / 250) (4 / p) → 0` across ALL levels `k ≥ 2`. -/
theorem alphaStar_explicit_gap_and_frontier_synthesis :
    (∀ k : ℕ, 2 ≤ k → alphaStar k ≤ 1 - 1 / (32 * (7 : ℝ) ^ (k - 2))) ∧
    (∃ L : ℝ, (43 : ℝ) / 50 ≤ L ∧ L ≤ 1 ∧ Filter.Tendsto alphaStar Filter.atTop (nhds L)) ∧
    ((43 : ℝ) / 50 < alphaStar 13) ∧
    (∀ p : ℕ, 3 ≤ p → p % 2 = 1 → ((∀ α : ℝ, α < 1 → 1 < charFuncP p α) ↔ p = 3)) ∧
    (∀ p k : ℕ, 5 ≤ p → p % 2 = 1 → 2 ≤ k →
      ∀ α : ℝ, min ((163 : ℝ) / 250) ((4 : ℝ) / (p : ℝ)) ≤ α → ¬ HasKrasikovPDualCert p k α) := by
  refine ⟨?_, krasikov_dual_cert_iff_lt_alphaStar.2.2,
    (krasikov_dual_cert_iff_lt_alphaStar.1 13 (by decide) ((43 : ℝ) / 50) (by norm_num)).mp
      krasikov_lagarias_has_dual_cert_13_86,
    krasikovP_three_unique_unit_ceiling.1, ?_⟩
  · intro k hk
    apply csSup_le (alphaStar_set_nonempty hk)
    intro α hα
    by_contra hgt
    exact krasikov_lp_all_k_explicit_gap_below_one hk (le_of_lt (not_le.mp hgt)) hα
  · intro p k hp5 hp_odd hk α hα
    rcases le_total ((163 : ℝ) / 250) ((4 : ℝ) / (p : ℝ)) with hmin | hmin
    · rw [min_eq_left hmin] at hα
      exact krasikovP_all_p_ge5_uniform_ceiling hp5 hp_odd hk hα
    · rw [min_eq_right hmin] at hα
      exact krasikovP_asymptotic_inv_p_ceiling hp5 hp_odd hk hα

end ConservationAndExplicitGap

end Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum

/-! ## Axiom Audit for Every Public Theorem -/

#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_three_iff_standard
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_five_iff_five
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_even_doubling_eq
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_odd_tuple_sum_le
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_odd_tuple_sum_eq
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_power_lower_bound_of_dual_cert
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_weak_duality
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_universal_primal_ceiling
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_all_k_ceiling_ge
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_ceiling_p5
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_ceiling_p7
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_ceiling_p9
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_ceiling_p11
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_ceiling_p13
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_all_p_ge5_uniform_ceiling
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_asymptotic_inv_p_ceiling
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_asymptotic_log_ceiling
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikovP_three_unique_unit_ceiling
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikov_dual_cert_iff_transferOp
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.transferOp_le_policyOp
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.transferOp_one_le_taoAvgOp
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.collatz_wielandt_policy_weak_duality
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikov_dual_cert_downward_closed
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikov_dual_cert_iff_lt_alphaStar
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikov_no_x2_invariant_dual_cert
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikov_dual_max_active_and_asymmetry
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikov_no_symmetric_dual_cert
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikov_dual_three_step_oscillation
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikov_periodic_dual_cert_iff
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikov_periodic_weight_ceiling
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikov_dual_conservation_identity
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikov_dual_top_digit_oscillation_bound
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.krasikov_lp_all_k_explicit_gap_below_one
#print axioms Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum.alphaStar_explicit_gap_and_frontier_synthesis
