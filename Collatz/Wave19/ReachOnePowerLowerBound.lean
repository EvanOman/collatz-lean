import Collatz.Wave18.SeventyFourPinningAndEscapeDecay

/-!
# Wave 19B — Applegate–Lagarias (1995) Power-Law Lower Bound on the Frozen `Collatz.iter` Reach-1 Set (`π_1(N) ≥ c · N^{39/50}`, hence `N^{77/100}` and `N^{3/4}`) & `5n + 1` Multi-Tree Control-Map Barrier

This module delivers two orthogonal kernel-verified pillars on top of Wave 18D
(`Collatz.Wave18.SeventyFourPinningAndEscapeDecay`), with strictly targeted imports (zero
monolithic `import Mathlib`), zero `sorry` / `admit` / `native_decide` / custom `axiom`,
zero measure theory, and zero warnings:

## Pillar 1 — Applegate–Lagarias (1995) Power-Law Lower Bound Directly on Frozen `Collatz.iter`
- **`syracuse_back_step_props` & `syracuse_backward_tree_disjoint`:** Exact Syracuse backward-step
  `backStep a u = (2^a * u - 1) / 3` preserves oddness, `≥ 5`, `syr (backStep a u) = u`,
  `syrVal (backStep a u) = a`, `Collatz.iter (a + 1) (backStep a u) = u`, strict multiplicative
  bound `3 * v < 2^a * u` (zero additive error), exact distance increment `syrDist v = syrDist u + 1`,
  and 100% pairwise disjointness of child subtrees `InBackTree (backStep a u)` inside `InBackTree u`.
- **`reach_tree_lower_bound_of_dp_cert`:** General strong-induction soundness theorem on the
  finite cardinality `backTreeCount u x` (no `U_0 > 5` threshold, no leaf explosion, no circularity
  on `a = 1` contracting steps): any verified balanced-ternary-tree (`TTree`) bottom-up DP
  certificate mod `3^k` yields an explicit power-law lower bound `backTreeCount u x ≥ c · (x / u)^α`
  for EVERY odd `u ≥ 5` with `3 ∤ u` and `SyrReachesOne u`.
- **`collatz_reaches_one_odd_tree_lower_bound_78` & `collatz_reaches_one_odd_tree_lower_bound`:**
  Instantiated via a pure-kernel `k = 7` (`mod 2187`, `a_max = 16`, `B = 10000`) ternary-tree DP
  certificate achieving **`α = 39 / 50 = 0.78`** (and hence `77 / 100 = 0.77` and `3 / 4 = 0.75`)
  on every odd `u ≥ 5` with `3 ∤ u` and `SyrReachesOne u`.
- **`collatz_reaches_one_power_lower_bound_78`, `collatz_reaches_one_power_lower_bound_77`, &
  `collatz_reaches_one_power_lower_bound`:** Evaluating at `u = 5` (`syr 5 = 1`) proves directly
  on frozen `Collatz.iter`:
  - `∃ c > 0, ∀ N ≥ 1, (reachOneCount N : ℝ) ≥ c * (N : ℝ) ^ (39 / 50)` and
    `∃ C > 0, ∀ N ≥ 1, C * (reachOneCount N) ^ 50 ≥ N ^ 39` (plus odd-only versions);
  - `∃ c > 0, ∀ N ≥ 1, (reachOneCount N : ℝ) ≥ c * (N : ℝ) ^ (77 / 100)` and
    `∃ C > 0, ∀ N ≥ 1, C * (reachOneCount N) ^ 100 ≥ N ^ 77`;
  - `∃ c > 0, ∀ N ≥ 1, (reachOneCount N : ℝ) ≥ c * (N : ℝ) ^ (3 / 4)` and
    `∃ C > 0, ∀ N ≥ 1, C * (reachOneCount N) ^ 4 ≥ N ^ 3` (plus odd-only versions).

## Pillar 2 — Red-Team Control-Map Barrier on `5n + 1`: Coexisting Disjoint Power-Law Trees
- **`five_n_plus_one_three_disjoint_cycles`:** Certifies directly in Lean that `1`, `13`, and `17`
  lie on three pairwise-disjoint `5n + 1` Syracuse cycles `{1, 3}`, `{13, 33, 83}`, and
  `{17, 43, 27}`, whose basins `Basin5 1`, `Basin5 13`, and `Basin5 17` are 100% pairwise disjoint,
  with verified non-cycle backward-tree roots `19`, `211`, and `691`.
- **`five_n_plus_one_tree_power_lower_bound` & `five_n_plus_one_three_disjoint_power_trees`:**
  A pure-kernel `mod 25` (`k = 2`, `a_max = 20`, `B = 10000`) backward-tree certificate proves that
  ALL THREE pairwise-disjoint `5n + 1` basins `Basin5 1`, `Basin5 13`, and `Basin5 17`
  simultaneously satisfy power-law lower bounds `≥ c · N^(1 / 4)` (and exact `C * count^4 ≥ N`).
- **`sublinear_reach_one_barrier_on_five_n_plus_one`:** Sharp epistemic calibration showing that a
  sub-linear reach-1 power-law lower bound coexists with multiple nontrivial cycles on `5n + 1`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave19.ReachOnePowerLowerBound

open Collatz
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay

/-! ## Section 0: Elementary `Collatz.iter`, `twoVal`, and `syrC` Helpers -/

section BasicHelpers

private theorem iter_add_19b (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add]; exact ih (Collatz.step n)

private theorem iter_halve_19b (a y : ℕ) :
    Collatz.iter a (2 ^ a * y) = y := by
  induction a with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    have hstep : Collatz.step (2 ^ (a + 1) * y) = 2 ^ a * y := by
      unfold Collatz.step
      have hev : (2 ^ (a + 1) * y) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      simp only [hev, ↓reduceIte]
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
    show Collatz.iter a (Collatz.step (2 ^ (a + 1) * y)) = y
    rw [hstep]
    exact ih

private theorem twoVal_of_odd_19b {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private theorem twoVal_two_mul_19b {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private theorem twoVal_spec_19b {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm_pos : 0 < m := by omega
      have hm_lt : m < n := by omega
      have htv : twoVal n = twoVal m + 1 := by rw [hm]; exact twoVal_two_mul_19b hm_pos
      have hdiv : n / 2 ^ twoVal n = m / 2 ^ twoVal m := by
        rw [htv, pow_succ', hm, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
      obtain ⟨h1, h2⟩ := ih m hm_lt hm_pos
      refine ⟨?_, ?_⟩
      · rw [hdiv, htv, pow_succ', mul_assoc, h1, ← hm]
      · rw [hdiv]; exact h2
    · have hodd : n % 2 = 1 := by omega
      rw [twoVal_of_odd_19b hodd, pow_zero, one_mul, Nat.div_one]
      exact ⟨rfl, hodd⟩

private theorem twoVal_unique_19b {n a y : ℕ} (hy : y % 2 = 1) (heq : 2 ^ a * y = n) :
    twoVal n = a ∧ n / 2 ^ a = y := by
  have hval : ∀ k : ℕ, twoVal (2 ^ k * y) = k := by
    intro k
    induction k with
    | zero => simp [twoVal_of_odd_19b hy]
    | succ k ih =>
      have hy_pos : 0 < y := by omega
      rw [pow_succ', mul_assoc, twoVal_two_mul_19b (by positivity), ih]
  rw [← heq]
  refine ⟨hval a, Nat.mul_div_right y (by positivity)⟩

private theorem syrC_spec_19b {c x : ℕ} :
    2 ^ syrCVal c x * syrC c x = c * x + 1 ∧ (syrC c x) % 2 = 1 :=
  twoVal_spec_19b (Nat.succ_pos (c * x))

private theorem syrCIter_add_19b (c a b x : ℕ) :
    syrCIter c (a + b) x = syrCIter c b (syrCIter c a x) := by
  induction a generalizing x with
  | zero => simp [syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syrC c x)

private theorem syrCIter_succ_right_19b (c d x : ℕ) :
    syrCIter c (d + 1) x = syrC c (syrCIter c d x) := by
  rw [syrCIter_add_19b]
  rfl

private theorem syrIter_add_19b (a b x : ℕ) :
    syrIter (a + b) x = syrIter b (syrIter a x) :=
  syrCIter_add_19b 3 a b x

private theorem syrIter_succ_right_19b (d x : ℕ) :
    syrIter (d + 1) x = syr (syrIter d x) :=
  syrCIter_succ_right_19b 3 d x

private theorem syr5Iter_add_19b (a b x : ℕ) :
    syr5Iter (a + b) x = syr5Iter b (syr5Iter a x) :=
  syrCIter_add_19b 5 a b x

private theorem syr5Iter_succ_right_19b (d x : ℕ) :
    syr5Iter (d + 1) x = syr5 (syr5Iter d x) :=
  syrCIter_succ_right_19b 5 d x

private theorem syrC_eval_19b {c x a y : ℕ} (hy : y % 2 = 1) (heq : 2 ^ a * y = c * x + 1) :
    syrC c x = y := by
  have h := twoVal_unique_19b hy heq
  show (c * x + 1) / 2 ^ twoVal (c * x + 1) = y
  rw [h.1]
  exact h.2

private theorem syr_collatz_iter_19b {x : ℕ} (hx : x % 2 = 1) :
    Collatz.iter (syrVal x + 1) x = syr x := by
  rw [Nat.add_comm, iter_add_19b]
  have h1 : Collatz.iter 1 x = 3 * x + 1 := by
    simp [Collatz.iter, Collatz.step, hx]
  rw [h1, ← (syrC_spec_19b (c := 3) (x := x)).1]
  exact iter_halve_19b (syrVal x) (syr x)

private theorem syr_one_19b : syr 1 = 1 :=
  syrC_eval_19b (a := 2) (by decide) (by decide)

private theorem syrIter_one_19b (k : ℕ) : syrIter k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show syrIter k (syr 1) = 1
    rw [syr_one_19b]
    exact ih

private theorem syr_five_19b : syr 5 = 1 :=
  syrC_eval_19b (a := 4) (by decide) (by decide)

/-- Real power helper: from `w^q * (2^a)^p ≤ B^q * c^p` and `c * v ≤ 2^a * u`,
deduce `(w / B) * (x / u)^(p / q) ≤ (x / v)^(p / q)`. -/
private theorem rpow_step_bound {c a w B p q u v x : ℕ}
    (hc : 0 < c) (hq : 0 < q) (hB : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (hw : w ^ q * (2 ^ a) ^ p ≤ B ^ q * c ^ p)
    (hstep : c * v ≤ 2 ^ a * u) :
    ((w : ℝ) / (B : ℝ)) * ((x : ℝ) / (u : ℝ)) ^ ((p : ℝ) / (q : ℝ)) ≤
      ((x : ℝ) / (v : ℝ)) ^ ((p : ℝ) / (q : ℝ)) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have h2aR : (0 : ℝ) < (2 ^ a : ℕ) := by positivity
  have hα : (0 : ℝ) ≤ (p : ℝ) / (q : ℝ) := by positivity
  have hratio_step : ((c : ℝ) / ((2 ^ a : ℕ) : ℝ)) * ((x : ℝ) / (u : ℝ)) ≤ (x : ℝ) / (v : ℝ) := by
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have hst : (c : ℝ) * (v : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) * (u : ℝ) := by exact_mod_cast hstep
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hvR]
    calc
      (c : ℝ) * (x : ℝ) * (v : ℝ) = (x : ℝ) * ((c : ℝ) * (v : ℝ)) := by ring
      _ ≤ (x : ℝ) * (((2 ^ a : ℕ) : ℝ) * (u : ℝ)) :=
        mul_le_mul_of_nonneg_left hst hx0
      _ = (x : ℝ) * (((2 ^ a : ℕ) : ℝ) * (u : ℝ)) := rfl
  have hpow_step :
      ((c : ℝ) / ((2 ^ a : ℕ) : ℝ)) ^ ((p : ℝ) / (q : ℝ)) *
        ((x : ℝ) / (u : ℝ)) ^ ((p : ℝ) / (q : ℝ)) ≤
      ((x : ℝ) / (v : ℝ)) ^ ((p : ℝ) / (q : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hratio_step hα
  have hw_le : (w : ℝ) / (B : ℝ) ≤ ((c : ℝ) / ((2 ^ a : ℕ) : ℝ)) ^ ((p : ℝ) / (q : ℝ)) := by
    apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hq) (by positivity)
    rw [div_pow, ← Real.rpow_natCast (((c : ℝ) / ((2 ^ a : ℕ) : ℝ)) ^ ((p : ℝ) / (q : ℝ))) q,
      ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (ne_of_gt hqR),
      Real.rpow_natCast, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hwR : (w : ℝ) ^ q * (((2 ^ a : ℕ) : ℝ)) ^ p ≤ (B : ℝ) ^ q * (c : ℝ) ^ p := by
      exact_mod_cast hw
    simpa [mul_comm] using hwR
  exact le_trans (mul_le_mul_of_nonneg_right hw_le (by positivity)) hpow_step

/-- Convert a real power-law lower bound `c * N^(p/q) ≤ count` into an exact natural-number
inequality `C * count^q ≥ N^p`. -/
private theorem nat_power_lower_of_real {p q : ℕ} (hq : 0 < q) {f : ℕ → ℕ} {N₀ : ℕ}
    (h : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ N₀ → c * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (f N : ℝ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ N₀ → N ^ p ≤ C * (f N) ^ q := by
  rcases h with ⟨c, hc, hf⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set C : ℕ := Nat.ceil (c⁻¹ ^ q) + 1
  refine ⟨C, Nat.succ_pos _, ?_⟩
  intro N hN
  have h1 : c * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (f N : ℝ) := hf N hN
  have h2 : (c * (N : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q ≤ (f N : ℝ) ^ q :=
    pow_le_pow_left₀ (by positivity) h1 q
  have hNpow : ((N : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (N : ℝ) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
      div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast]
  rw [mul_pow, hNpow] at h2
  have hC : c⁻¹ ^ q ≤ (C : ℝ) := by
    have hceil : c⁻¹ ^ q ≤ (Nat.ceil (c⁻¹ ^ q) : ℝ) := Nat.le_ceil _
    dsimp only [C]
    push_cast
    linarith
  have hCmul : (1 : ℝ) ≤ (C : ℝ) * c ^ q := by
    have hinv : c⁻¹ ^ q * c ^ q = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hc), one_pow]
    calc
      (1 : ℝ) = c⁻¹ ^ q * c ^ q := hinv.symm
      _ ≤ (C : ℝ) * c ^ q := mul_le_mul_of_nonneg_right hC (by positivity)
  have hreal : ((N ^ p : ℕ) : ℝ) ≤ ((C * (f N) ^ q : ℕ) : ℝ) := by
    push_cast
    calc
      (N : ℝ) ^ p = 1 * (N : ℝ) ^ p := (one_mul _).symm
      _ ≤ ((C : ℝ) * c ^ q) * (N : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right hCmul (by positivity)
      _ = (C : ℝ) * (c ^ q * (N : ℝ) ^ p) := by ring
      _ ≤ (C : ℝ) * (f N : ℝ) ^ q :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
  exact_mod_cast hreal

end BasicHelpers

/-! ## Section 1: Pillar 1 — Exact `3n + 1` Syracuse Backward-Tree & Disjointness -/

section SyracuseBackwardTree

/-- Exact canonical reach-1 predicate on frozen `Collatz.iter`. -/
def ReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, Collatz.iter k n = 1

/-- Syracuse reach-1 predicate on odd integers. -/
def SyrReachesOne (u : ℕ) : Prop :=
  ∃ k : ℕ, syrIter k u = 1

/-- Single backward Syracuse step `v = (2^a * u - 1) / 3`. -/
def backStep (a u : ℕ) : ℕ :=
  (2 ^ a * u - 1) / 3

/-- Membership of `w` in the Syracuse backward tree rooted at `u`. -/
def InBackTree (u w : ℕ) : Prop :=
  ∃ d : ℕ, syrIter d w = u

/-- Finite set of odd integers `w ∈ Icc 1 x` in the backward tree rooted at `u`. -/
noncomputable def backTreeSet (u x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 x).filter (fun w => w % 2 = 1 ∧ InBackTree u w)

/-- Count of odd integers `1 ≤ w ≤ x` in the backward tree rooted at `u`. -/
noncomputable def backTreeCount (u x : ℕ) : ℕ :=
  (backTreeSet u x).card

/-- Total count of integers `1 ≤ n ≤ N` reaching `1` under frozen `Collatz.iter`. -/
noncomputable def reachOneCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter ReachesOne).card

/-- Count of odd integers `1 ≤ n ≤ N` reaching `1` under frozen `Collatz.iter`. -/
noncomputable def reachOneOddCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => n % 2 = 1 ∧ ReachesOne n)).card

private theorem syrReachesOne_to_reachesOne {x : ℕ} (hx : x % 2 = 1) (h : SyrReachesOne x) :
    ReachesOne x := by
  rcases h with ⟨k, hk⟩
  induction k generalizing x with
  | zero =>
    have hx1 : x = 1 := hk
    exact ⟨0, hx1⟩
  | succ k ih =>
    have hstep : syrIter k (syr x) = 1 := hk
    obtain ⟨m, hm⟩ := ih (syrC_spec_19b (c := 3) (x := x)).2 hstep
    refine ⟨syrVal x + 1 + m, ?_⟩
    rw [iter_add_19b, syr_collatz_iter_19b hx, hm]

private noncomputable def syrDist (u : ℕ) : ℕ := by
  classical
  exact if h : SyrReachesOne u then Nat.find h else 0

private theorem syrDist_spec {u : ℕ} (h : SyrReachesOne u) :
    syrIter (syrDist u) u = 1 := by
  classical
  simp only [syrDist, h, ↓reduceDIte]
  exact Nat.find_spec h

private theorem syrDist_le {u k : ℕ} (hk : syrIter k u = 1) :
    syrDist u ≤ k := by
  classical
  have h : SyrReachesOne u := ⟨k, hk⟩
  simp only [syrDist, h, ↓reduceDIte]
  exact Nat.find_min' h hk

private theorem syrDist_of_syrIter {u w d : ℕ} (hu1 : 1 < u) (hu : SyrReachesOne u)
    (hd : syrIter d w = u) :
    syrDist w = d + syrDist u := by
  have hreach : syrIter (d + syrDist u) w = 1 := by
    rw [syrIter_add_19b, hd]
    exact syrDist_spec hu
  have hle : syrDist w ≤ d + syrDist u := syrDist_le hreach
  have hw : SyrReachesOne w := ⟨d + syrDist u, hreach⟩
  have hd_le : d ≤ syrDist w := by
    by_contra hlt
    push Not at hlt
    have hsplit : syrDist w + (d - syrDist w) = d := by omega
    have hu_eq : u = 1 := by
      calc
        u = syrIter d w := hd.symm
        _ = syrIter (syrDist w + (d - syrDist w)) w := by rw [hsplit]
        _ = syrIter (d - syrDist w) (syrIter (syrDist w) w) := syrIter_add_19b _ _ w
        _ = syrIter (d - syrDist w) 1 := by rw [syrDist_spec hw]
        _ = 1 := syrIter_one_19b _
    omega
  have he : syrIter (syrDist w - d) u = 1 := by
    have hsplit : d + (syrDist w - d) = syrDist w := by omega
    calc
      syrIter (syrDist w - d) u = syrIter (syrDist w - d) (syrIter d w) := by rw [hd]
      _ = syrIter (d + (syrDist w - d)) w := (syrIter_add_19b _ _ w).symm
      _ = syrIter (syrDist w) w := by rw [hsplit]
      _ = 1 := syrDist_spec hw
  have hge : syrDist u ≤ syrDist w - d := syrDist_le he
  omega

/-- Exact arithmetic, Syracuse, and frozen `Collatz.iter` properties of `backStep a u`. -/
theorem syracuse_back_step_props {a u : ℕ} (hu_odd : u % 2 = 1) (hu5 : 5 ≤ u)
    (ha : 1 ≤ a) (hdvd : (2 ^ a * u - 1) % 3 = 0) :
    let v := backStep a u
    3 * v = 2 ^ a * u - 1 ∧
    v % 2 = 1 ∧
    3 ≤ v ∧
    (v % 3 ≠ 0 → 5 ≤ v) ∧
    syrVal v = a ∧
    syr v = u ∧
    Collatz.iter (a + 1) v = u ∧
    (ReachesOne u → ReachesOne v) ∧
    (SyrReachesOne u → SyrReachesOne v) ∧
    3 * v < 2 ^ a * u := by
  dsimp only
  have h2a_ge : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  have hprod_ge : 10 ≤ 2 ^ a * u := by nlinarith
  have h3v : 3 * backStep a u = 2 ^ a * u - 1 := by
    unfold backStep
    omega
  have h2a_even : (2 ^ a * u) % 2 = 0 := by
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    rcases this with ⟨k, hk⟩
    rw [hk, mul_assoc]
    exact Nat.mul_mod_right 2 _
  have hv_odd : backStep a u % 2 = 1 := by omega
  have hv3 : 3 ≤ backStep a u := by omega
  have hv5 : backStep a u % 3 ≠ 0 → 5 ≤ backStep a u := by omega
  have h3v1 : 2 ^ a * u = 3 * backStep a u + 1 := by omega
  have huniq : twoVal (3 * backStep a u + 1) = a ∧ (3 * backStep a u + 1) / 2 ^ a = u :=
    twoVal_unique_19b hu_odd h3v1
  have hsyrVal : syrVal (backStep a u) = a := huniq.1
  have hsyr : syr (backStep a u) = u := by
    show (3 * backStep a u + 1) / 2 ^ syrVal (backStep a u) = u
    rw [hsyrVal]
    exact huniq.2
  have hiter : Collatz.iter (a + 1) (backStep a u) = u := by
    have h := syr_collatz_iter_19b hv_odd
    rw [hsyrVal, hsyr] at h
    exact h
  have hreach : ReachesOne u → ReachesOne (backStep a u) := by
    rintro ⟨k, hk⟩
    refine ⟨a + 1 + k, ?_⟩
    rw [iter_add_19b, hiter, hk]
  have hsyrReach : SyrReachesOne u → SyrReachesOne (backStep a u) := by
    rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    show syrIter k (syr (backStep a u)) = 1
    rw [hsyr, hk]
  have hstrict : 3 * backStep a u < 2 ^ a * u := by omega
  exact ⟨h3v, hv_odd, hv3, hv5, hsyrVal, hsyr, hiter, hreach, hsyrReach, hstrict⟩

/-- Exact backward-tree disjointness and strict cardinality monotonicity for `3n + 1`. -/
theorem syracuse_backward_tree_disjoint {u : ℕ} (hu_odd : u % 2 = 1) (hu5 : 5 ≤ u)
    (hu_reach : SyrReachesOne u) :
    (∀ a, 1 ≤ a → (2 ^ a * u - 1) % 3 = 0 →
      (∀ w, InBackTree (backStep a u) w → InBackTree u w) ∧
      ¬ InBackTree (backStep a u) u) ∧
    (∀ a₁ a₂ w, 1 ≤ a₁ → 1 ≤ a₂ →
      (2 ^ a₁ * u - 1) % 3 = 0 → (2 ^ a₂ * u - 1) % 3 = 0 →
      InBackTree (backStep a₁ u) w → InBackTree (backStep a₂ u) w → a₁ = a₂) ∧
    (∀ x, u ≤ x → ∀ A : Finset ℕ,
      (∀ a ∈ A, 1 ≤ a ∧ (2 ^ a * u - 1) % 3 = 0) →
      (∀ a ∈ A, backTreeCount (backStep a u) x < backTreeCount u x) ∧
      (∑ a ∈ A, backTreeCount (backStep a u) x) ≤ backTreeCount u x) := by
  have hu1 : 1 < u := by omega
  have hsub_and_not :
      ∀ a, 1 ≤ a → (2 ^ a * u - 1) % 3 = 0 →
        (∀ w, InBackTree (backStep a u) w → InBackTree u w) ∧
        ¬ InBackTree (backStep a u) u := by
    intro a ha hdvd
    have hprops := syracuse_back_step_props hu_odd hu5 ha hdvd
    have hsyr_v : syr (backStep a u) = u := hprops.2.2.2.2.2.1
    have hv1 : 1 < backStep a u := by have := hprops.2.2.1; omega
    have hv_reach : SyrReachesOne (backStep a u) := hprops.2.2.2.2.2.2.2.2.1 hu_reach
    have hdist_v : syrDist (backStep a u) = 1 + syrDist u :=
      syrDist_of_syrIter hu1 hu_reach (show syrIter 1 (backStep a u) = u by simpa [syrIter, syrCIter] using hsyr_v)
    refine ⟨?_, ?_⟩
    · rintro w ⟨d, hd⟩
      refine ⟨d + 1, ?_⟩
      rw [syrIter_succ_right_19b, hd, hsyr_v]
    · rintro ⟨d, hd⟩
      have hdist_u : syrDist u = d + syrDist (backStep a u) :=
        syrDist_of_syrIter hv1 hv_reach hd
      omega
  have hdisj :
      ∀ a₁ a₂ w, 1 ≤ a₁ → 1 ≤ a₂ →
        (2 ^ a₁ * u - 1) % 3 = 0 → (2 ^ a₂ * u - 1) % 3 = 0 →
        InBackTree (backStep a₁ u) w → InBackTree (backStep a₂ u) w → a₁ = a₂ := by
    intro a₁ a₂ w ha₁ ha₂ hd₁ hd₂ hw₁ hw₂
    have hp₁ := syracuse_back_step_props hu_odd hu5 ha₁ hd₁
    have hp₂ := syracuse_back_step_props hu_odd hu5 ha₂ hd₂
    have hv₁_1 : 1 < backStep a₁ u := by have := hp₁.2.2.1; omega
    have hv₂_1 : 1 < backStep a₂ u := by have := hp₂.2.2.1; omega
    have hv₁_r : SyrReachesOne (backStep a₁ u) := hp₁.2.2.2.2.2.2.2.2.1 hu_reach
    have hv₂_r : SyrReachesOne (backStep a₂ u) := hp₂.2.2.2.2.2.2.2.2.1 hu_reach
    have hs₁ : syr (backStep a₁ u) = u := hp₁.2.2.2.2.2.1
    have hs₂ : syr (backStep a₂ u) = u := hp₂.2.2.2.2.2.1
    have hdist₁ : syrDist (backStep a₁ u) = 1 + syrDist u :=
      syrDist_of_syrIter hu1 hu_reach (show syrIter 1 (backStep a₁ u) = u by simpa [syrIter, syrCIter] using hs₁)
    have hdist₂ : syrDist (backStep a₂ u) = 1 + syrDist u :=
      syrDist_of_syrIter hu1 hu_reach (show syrIter 1 (backStep a₂ u) = u by simpa [syrIter, syrCIter] using hs₂)
    rcases hw₁ with ⟨d₁, hdw₁⟩
    rcases hw₂ with ⟨d₂, hdw₂⟩
    have hw_dist₁ : syrDist w = d₁ + syrDist (backStep a₁ u) :=
      syrDist_of_syrIter hv₁_1 hv₁_r hdw₁
    have hw_dist₂ : syrDist w = d₂ + syrDist (backStep a₂ u) :=
      syrDist_of_syrIter hv₂_1 hv₂_r hdw₂
    have hd_eq : d₁ = d₂ := by omega
    have hv_eq : backStep a₁ u = backStep a₂ u := by
      rw [← hdw₁, hd_eq, hdw₂]
    have hval₁ : syrVal (backStep a₁ u) = a₁ := hp₁.2.2.2.2.1
    have hval₂ : syrVal (backStep a₂ u) = a₂ := hp₂.2.2.2.2.1
    rw [← hval₁, hv_eq, hval₂]
  refine ⟨hsub_and_not, hdisj, ?_⟩
  intro x hux A hA
  classical
  have hsub_fin : ∀ a ∈ A, backTreeSet (backStep a u) x ⊆ backTreeSet u x := by
    intro a ha w hw
    rcases hA a ha with ⟨ha1, hdvd⟩
    simp only [backTreeSet, Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.1, (hsub_and_not a ha1 hdvd).1 w hw.2.2⟩
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases hA a ha with ⟨ha1, hdvd⟩
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub_fin a ha, ?_⟩
    intro heq
    have hu_in : u ∈ backTreeSet u x := by
      simp only [backTreeSet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hux⟩, hu_odd, ⟨0, rfl⟩⟩
    rw [← heq] at hu_in
    simp only [backTreeSet, Finset.mem_filter] at hu_in
    exact (hsub_and_not a ha1 hdvd).2 hu_in.2.2
  · have hpw : (A : Set ℕ).PairwiseDisjoint (fun a => backTreeSet (backStep a u) x) := by
      intro a₁ ha₁ a₂ ha₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases hA a₁ ha₁ with ⟨h1, hd1⟩
      rcases hA a₂ ha₂ with ⟨h2, hd2⟩
      simp only [backTreeSet, Finset.mem_filter] at hw₁ hw₂
      exact hne (hdisj a₁ a₂ w h1 h2 hd1 hd2 hw₁.2.2 hw₂.2.2)
    calc
      ∑ a ∈ A, backTreeCount (backStep a u) x
          = (A.biUnion (fun a => backTreeSet (backStep a u) x)).card :=
        (Finset.card_biUnion hpw).symm
      _ ≤ (backTreeSet u x).card := by
        apply Finset.card_le_card
        rw [Finset.biUnion_subset]
        exact hsub_fin

end SyracuseBackwardTree

/-! ## Section 2: Balanced Ternary-Tree (`TTree`) Bottom-Up DP & General Soundness -/

section TernaryTreeDP

/-- Balanced ternary tree storing residue-class weights in LSD-first base-3 order. -/
inductive TTree where
  | leaf (v : ℕ)
  | node (c0 c1 c2 : TTree)

/-- Lookup in a depth-`d` ternary tree (ignores digits above `3^d` automatically). -/
def TTree.get : ℕ → TTree → ℕ → ℕ
  | 0, .leaf v, _ => v
  | d + 1, .node c0 c1 c2, r =>
    match r % 3 with
    | 0 => c0.get d (r / 3)
    | 1 => c1.get d (r / 3)
    | _ => c2.get d (r / 3)
  | _, _, _ => 0

/-- Collapse a depth-`(d + 1)` ternary tree to depth `d` by taking `min` over the 3 lifts. -/
def TTree.collapse : ℕ → TTree → TTree
  | 0, .node (.leaf v0) (.leaf v1) (.leaf v2) => .leaf (min v0 (min v1 v2))
  | d + 1, .node c0 c1 c2 =>
    .node (c0.collapse d) (c1.collapse d) (c2.collapse d)
  | _, t => t

/-- Well-formedness predicate for a full depth-`d` ternary tree. -/
def TTree.WF : ℕ → TTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node c0 c1 c2 => c0.WF d ∧ c1.WF d ∧ c2.WF d
  | _, _ => False

/-- Check a boolean predicate on every leaf of a depth-`d` tree, reconstructing `r = b + p3 * q`. -/
def TTree.allLeaves (P : ℕ → ℕ → Bool) : ℕ → TTree → ℕ → ℕ → Bool
  | 0, .leaf v, r, _ => P r v
  | d + 1, .node c0 c1 c2, r, p3 =>
    c0.allLeaves P d r (3 * p3) &&
    c1.allLeaves P d (r + p3) (3 * p3) &&
    c2.allLeaves P d (r + 2 * p3) (3 * p3)
  | _, _, _, _ => false

/-- Pair of depth-`d` ternary trees indexing `r mod 3^(d + 1)` with `3 ∤ r` (`r % 3 ∈ {1, 2}`). -/
abbrev TTable := TTree × TTree

/-- Lookup in a `TTable` of precision `3^(d + 1)`. -/
def TTable.get (d : ℕ) (t : TTable) (r : ℕ) : ℕ :=
  match r % 3 with
  | 1 => t.1.get d (r / 3)
  | 2 => t.2.get d (r / 3)
  | _ => 0

/-- Collapse a `TTable` from precision `3^(d + 2)` to `3^(d + 1)`. -/
def TTable.collapse (d : ℕ) (t : TTable) : TTable :=
  (t.1.collapse d, t.2.collapse d)

/-- Well-formedness of a `TTable` at depth `d`. -/
def TTable.WF (d : ℕ) (t : TTable) : Prop :=
  t.1.WF d ∧ t.2.WF d

/-- Check `P r v` across all `2 * 3^d` classes `r < 3^(d + 1)` with `3 ∤ r`. -/
def TTable.allNonMult3 (P : ℕ → ℕ → Bool) (d : ℕ) (t : TTable) : Bool :=
  t.1.allLeaves P d 1 3 && t.2.allLeaves P d 2 3

private theorem TTree.get_mod (d : ℕ) (t : TTree) (r : ℕ) :
    t.get d (r % 3 ^ d) = t.get d r := by
  induction d generalizing t r with
  | zero =>
    cases t <;> rfl
  | succ d ih =>
    cases t with
    | leaf _ => rfl
    | node c0 c1 c2 =>
      have hmod3 : (r % 3 ^ (d + 1)) % 3 = r % 3 := by
        rw [pow_succ']
        exact Nat.mod_mul_right_mod r 3 (3 ^ d)
      have hdiv3 : (r % 3 ^ (d + 1)) / 3 = (r / 3) % 3 ^ d := by
        rw [pow_succ', mul_comm 3 (3 ^ d), Nat.mod_mul_left_div_self]
      simp only [TTree.get, hmod3, hdiv3]
      cases r % 3 with
      | zero => exact ih c0 (r / 3)
      | succ m =>
        cases m with
        | zero => exact ih c1 (r / 3)
        | succ _ => exact ih c2 (r / 3)

private theorem TTable.get_mod (d : ℕ) (t : TTable) (r : ℕ) :
    t.get d (r % 3 ^ (d + 1)) = t.get d r := by
  have hmod3 : (r % 3 ^ (d + 1)) % 3 = r % 3 := by
    rw [pow_succ']
    exact Nat.mod_mul_right_mod r 3 (3 ^ d)
  have hdiv3 : (r % 3 ^ (d + 1)) / 3 = (r / 3) % 3 ^ d := by
    rw [pow_succ', mul_comm 3 (3 ^ d), Nat.mod_mul_left_div_self]
  simp only [TTable.get, hmod3, hdiv3]
  cases r % 3 with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => exact TTree.get_mod d t.1 (r / 3)
    | succ k =>
      cases k with
      | zero => exact TTree.get_mod d t.2 (r / 3)
      | succ _ => rfl

private theorem TTree.collapse_wf (d : ℕ) (t : TTree) (hwf : t.WF (d + 1)) :
    (t.collapse d).WF d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf _ => exact False.elim hwf
    | node c0 c1 c2 =>
      rcases hwf with ⟨h0, h1, h2⟩
      cases c0 with
      | node _ _ _ => exact False.elim h0
      | leaf _ =>
        cases c1 with
        | node _ _ _ => exact False.elim h1
        | leaf _ =>
          cases c2 with
          | node _ _ _ => exact False.elim h2
          | leaf _ => trivial
  | succ d ih =>
    cases t with
    | leaf _ => exact False.elim hwf
    | node c0 c1 c2 =>
      rcases hwf with ⟨h0, h1, h2⟩
      exact ⟨ih c0 h0, ih c1 h1, ih c2 h2⟩

private theorem TTree.collapse_le (d : ℕ) (t : TTree) (hwf : t.WF (d + 1)) (r : ℕ) :
    (t.collapse d).get d r ≤ t.get (d + 1) r := by
  induction d generalizing t r with
  | zero =>
    cases t with
    | leaf _ => exact False.elim hwf
    | node c0 c1 c2 =>
      rcases hwf with ⟨h0, h1, h2⟩
      cases c0 with
      | node _ _ _ => exact False.elim h0
      | leaf v0 =>
        cases c1 with
        | node _ _ _ => exact False.elim h1
        | leaf v1 =>
          cases c2 with
          | node _ _ _ => exact False.elim h2
          | leaf v2 =>
            simp only [TTree.collapse, TTree.get]
            cases r % 3 with
            | zero => exact min_le_left _ _
            | succ m =>
              cases m with
              | zero => exact le_trans (min_le_right _ _) (min_le_left _ _)
              | succ _ => exact le_trans (min_le_right _ _) (min_le_right _ _)
  | succ d ih =>
    cases t with
    | leaf _ => exact False.elim hwf
    | node c0 c1 c2 =>
      rcases hwf with ⟨h0, h1, h2⟩
      simp only [TTree.collapse, TTree.get]
      cases r % 3 with
      | zero => exact ih c0 h0 (r / 3)
      | succ m =>
        cases m with
        | zero => exact ih c1 h1 (r / 3)
        | succ _ => exact ih c2 h2 (r / 3)

private theorem TTable.collapse_wf (d : ℕ) (t : TTable) (hwf : t.WF (d + 1)) :
    (t.collapse d).WF d :=
  ⟨t.1.collapse_wf d hwf.1, t.2.collapse_wf d hwf.2⟩

private theorem TTable.collapse_le (d : ℕ) (t : TTable) (hwf : t.WF (d + 1)) (r : ℕ) :
    (t.collapse d).get d r ≤ t.get (d + 1) r := by
  simp only [TTable.collapse, TTable.get]
  cases r % 3 with
  | zero => exact le_refl 0
  | succ m =>
    cases m with
    | zero => exact t.1.collapse_le d hwf.1 (r / 3)
    | succ k =>
      cases k with
      | zero => exact t.2.collapse_le d hwf.2 (r / 3)
      | succ _ => exact le_refl 0

private theorem TTree.allLeaves_wf (P : ℕ → ℕ → Bool) (d : ℕ) (t : TTree) (b p3 : ℕ)
    (h : t.allLeaves P d b p3 = true) : t.WF d := by
  induction d generalizing t b p3 with
  | zero =>
    cases t with
    | leaf _ => trivial
    | node _ _ _ => simp [TTree.allLeaves] at h
  | succ d ih =>
    cases t with
    | leaf _ => simp [TTree.allLeaves] at h
    | node c0 c1 c2 =>
      simp only [TTree.allLeaves, Bool.and_eq_true] at h
      exact ⟨ih c0 _ _ h.1.1, ih c1 _ _ h.1.2, ih c2 _ _ h.2⟩

private theorem TTree.allLeaves_spec (P : ℕ → ℕ → Bool) (d : ℕ) (t : TTree) (b p3 : ℕ)
    (h : t.allLeaves P d b p3 = true) :
    ∀ q < 3 ^ d, P (b + p3 * q) (t.get d q) = true := by
  induction d generalizing t b p3 with
  | zero =>
    intro q hq
    cases t with
    | node _ _ _ => simp [TTree.allLeaves] at h
    | leaf v =>
      have hq0 : q = 0 := by omega
      subst hq0
      simpa [TTree.allLeaves, TTree.get] using h
  | succ d ih =>
    intro q hq
    cases t with
    | leaf _ => simp [TTree.allLeaves] at h
    | node c0 c1 c2 =>
      simp only [TTree.allLeaves, Bool.and_eq_true] at h
      have hdiv : q / 3 < 3 ^ d := by
        rw [pow_succ'] at hq
        omega
      have hrem : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hrem with hr0 | hr1 | hr2
      · have hq_eq : b + p3 * q = b + 3 * p3 * (q / 3) := by
          have := Nat.div_add_mod q 3
          nlinarith
        have hget : (TTree.node c0 c1 c2).get (d + 1) q = c0.get d (q / 3) := by
          simp [TTree.get, hr0]
        rw [hq_eq, hget]
        exact ih c0 b (3 * p3) h.1.1 (q / 3) hdiv
      · have hq_eq : b + p3 * q = (b + p3) + 3 * p3 * (q / 3) := by
          have := Nat.div_add_mod q 3
          nlinarith
        have hget : (TTree.node c0 c1 c2).get (d + 1) q = c1.get d (q / 3) := by
          simp [TTree.get, hr1]
        rw [hq_eq, hget]
        exact ih c1 (b + p3) (3 * p3) h.1.2 (q / 3) hdiv
      · have hq_eq : b + p3 * q = (b + 2 * p3) + 3 * p3 * (q / 3) := by
          have := Nat.div_add_mod q 3
          nlinarith
        have hget : (TTree.node c0 c1 c2).get (d + 1) q = c2.get d (q / 3) := by
          simp [TTree.get, hr2]
        rw [hq_eq, hget]
        exact ih c2 (b + 2 * p3) (3 * p3) h.2 (q / 3) hdiv

private theorem TTable.allNonMult3_wf (P : ℕ → ℕ → Bool) (d : ℕ) (t : TTable)
    (h : t.allNonMult3 P d = true) : t.WF d := by
  simp only [TTable.allNonMult3, Bool.and_eq_true] at h
  exact ⟨t.1.allLeaves_wf P d 1 3 h.1, t.2.allLeaves_wf P d 2 3 h.2⟩

private theorem TTable.allNonMult3_spec (P : ℕ → ℕ → Bool) (d : ℕ) (t : TTable)
    (h : t.allNonMult3 P d = true) :
    ∀ r < 3 ^ (d + 1), r % 3 ≠ 0 → P r (t.get d r) = true := by
  intro r hr hne
  simp only [TTable.allNonMult3, Bool.and_eq_true] at h
  have hdiv : r / 3 < 3 ^ d := by
    rw [pow_succ'] at hr
    omega
  have hrem : r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hrem with hr1 | hr2
  · have hr_eq : 1 + 3 * (r / 3) = r := by omega
    have hget : t.get d r = t.1.get d (r / 3) := by simp [TTable.get, hr1]
    rw [hget]
    simpa [hr_eq] using t.1.allLeaves_spec P d 1 3 h.1 (r / 3) hdiv
  · have hr_eq : 2 + 3 * (r / 3) = r := by omega
    have hget : t.get d r = t.2.get d (r / 3) := by simp [TTable.get, hr2]
    rw [hget]
    simpa [hr_eq] using t.2.allLeaves_spec P d 2 3 h.2 (r / 3) hdiv

/-- Fast `2^a` lookup for `1 ≤ a ≤ 16`. -/
def pow2Fast : ℕ → ℕ
  | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256
  | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192 | 14 => 16384
  | 15 => 32768 | 16 => 65536 | _ => 0

private theorem pow2Fast_eq {a : ℕ} (ha1 : 1 ≤ a) (ha16 : a ≤ 16) :
    pow2Fast a = 2 ^ a := by
  interval_cases a <;> decide

/-- One-step weighted child sum over a list of candidate exponents `a`. -/
def stepSum3List (w : ℕ → ℕ) (d : ℕ) (prev : TTable) (r : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest =>
    let acc := stepSum3List w d prev r rest
    let num := pow2Fast a * r - 1
    if num % 3 = 0 then
      let ch := num / 3
      if ch % 3 ≠ 0 then acc + w a * prev.get d ch
      else acc
    else acc

/-- One-step weighted child sum for `3n + 1` over parity-matched exponents in `[1..16]`. -/
def stepSum3 (w : ℕ → ℕ) (d : ℕ) (prev : TTable) (r : ℕ) : ℕ :=
  match r % 3 with
  | 1 => stepSum3List w d prev r [2, 4, 6, 8, 10, 12, 14, 16]
  | 2 => stepSum3List w d prev r [1, 3, 5, 7, 9, 11, 13, 15]
  | _ => 0

private theorem stepSum3List_mod_eq (w : ℕ → ℕ) (d : ℕ) (prev : TTable) {u : ℕ}
    (hu3 : u % 3 ≠ 0) (L : List ℕ) (hL : ∀ a ∈ L, 1 ≤ a ∧ a ≤ 16) :
    stepSum3List w d prev u L = stepSum3List w d prev (u % 3 ^ (d + 2)) L := by
  set r := u % 3 ^ (d + 2)
  have h3dvd : 3 ∣ 3 ^ (d + 2) := dvd_pow_self 3 (by omega)
  have hr_mod3 : r % 3 = u % 3 := by
    have : (u % 3 ^ (d + 2)) % 3 = u % 3 := by
      rw [pow_succ']
      exact Nat.mod_mul_right_mod u 3 (3 ^ (d + 1))
    exact this
  have hr_pos : 1 ≤ r := by omega
  have hu_split : u = 3 ^ (d + 2) * (u / 3 ^ (d + 2)) + r := by
    simpa [r] using (Nat.div_add_mod u (3 ^ (d + 2))).symm
  induction L with
  | nil => rfl
  | cons a rest ih =>
    have ha := hL a (by simp)
    have hrest : ∀ b ∈ rest, 1 ≤ b ∧ b ≤ 16 := fun b hb => hL b (by simp [hb])
    have ih' := ih hrest
    have hpow : pow2Fast a = 2 ^ a := pow2Fast_eq ha.1 ha.2
    have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    have h2ar : 1 ≤ 2 ^ a * r := by nlinarith
    have hnum_eq : 2 ^ a * u - 1 = 3 ^ (d + 2) * (2 ^ a * (u / 3 ^ (d + 2))) + (2 ^ a * r - 1) := by
      have h1 : 2 ^ a * u = 3 ^ (d + 2) * (2 ^ a * (u / 3 ^ (d + 2))) + 2 ^ a * r := by
        conv_lhs => rw [hu_split]
        ring
      omega
    have h3_eq : 3 ^ (d + 2) = 3 * 3 ^ (d + 1) := by rw [pow_succ']
    have hmod3_num : (2 ^ a * u - 1) % 3 = (2 ^ a * r - 1) % 3 := by
      rw [hnum_eq, h3_eq, mul_assoc, Nat.mul_add_mod]
    have hdiv3_num :
        (2 ^ a * u - 1) / 3 = 3 ^ (d + 1) * (2 ^ a * (u / 3 ^ (d + 2))) + (2 ^ a * r - 1) / 3 := by
      rw [hnum_eq, h3_eq, mul_assoc, Nat.mul_add_div (by decide : 0 < 3)]
    have hch_mod3 : ((2 ^ a * u - 1) / 3) % 3 = ((2 ^ a * r - 1) / 3) % 3 := by
      rw [hdiv3_num, pow_succ', mul_assoc, Nat.mul_add_mod]
    have hch_get : prev.get d ((2 ^ a * u - 1) / 3) = prev.get d ((2 ^ a * r - 1) / 3) := by
      rw [← TTable.get_mod d prev ((2 ^ a * u - 1) / 3),
        ← TTable.get_mod d prev ((2 ^ a * r - 1) / 3),
        hdiv3_num, Nat.mul_add_mod]
    simp only [stepSum3List, hpow, hmod3_num, hch_mod3, hch_get, ih']

private theorem stepSum3_mod_eq (w : ℕ → ℕ) (d : ℕ) (prev : TTable) {u : ℕ}
    (hu3 : u % 3 ≠ 0) :
    stepSum3 w d prev u = stepSum3 w d prev (u % 3 ^ (d + 2)) := by
  have hmod3 : (u % 3 ^ (d + 2)) % 3 = u % 3 := by
    rw [pow_succ']
    exact Nat.mod_mul_right_mod u 3 (3 ^ (d + 1))
  simp only [stepSum3, hmod3]
  cases u % 3 with
  | zero => rfl
  | succ m =>
    cases m with
    | zero =>
      exact stepSum3List_mod_eq w d prev hu3 [2, 4, 6, 8, 10, 12, 14, 16] (by decide)
    | succ k =>
      cases k with
      | zero =>
        exact stepSum3List_mod_eq w d prev hu3 [1, 3, 5, 7, 9, 11, 13, 15] (by decide)
      | succ _ => rfl

/-- Summation lemma linking `stepSum3List` directly to a disjoint finset sum of child subtrees. -/
private theorem stepSum3List_le_backTreeCount
    {p q B d u x : ℕ} {Cnorm : ℝ} {w : ℕ → ℕ} {prev : TTable}
    (hq : 0 < q) (hB : 0 < B) (hC : 0 < Cnorm)
    (hu_odd : u % 2 = 1) (hu5 : 5 ≤ u) (hu_reach : SyrReachesOne u) (hux : u ≤ x)
    (L : List ℕ) (hL_nodup : L.Nodup) (hL_range : ∀ a ∈ L, 1 ≤ a ∧ a ≤ 16)
    (hw : ∀ a ∈ L, w a ^ q * (2 ^ a) ^ p ≤ B ^ q * 3 ^ p)
    (hchild : ∀ a ∈ L, (2 ^ a * u - 1) % 3 = 0 → backStep a u % 3 ≠ 0 →
      ((prev.get d (backStep a u) : ℝ) / Cnorm) *
        ((x : ℝ) / (backStep a u : ℝ)) ^ ((p : ℝ) / (q : ℝ)) ≤
        (backTreeCount (backStep a u) x : ℝ)) :
    ((stepSum3List w d prev u L : ℝ) / ((B : ℝ) * Cnorm)) *
      ((x : ℝ) / (u : ℝ)) ^ ((p : ℝ) / (q : ℝ)) ≤
      (backTreeCount u x : ℝ) := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  set A : Finset ℕ :=
    L.toFinset.filter (fun a => (2 ^ a * u - 1) % 3 = 0 ∧ backStep a u % 3 ≠ 0)
  have hsum_le :
      ((stepSum3List w d prev u L : ℝ) / ((B : ℝ) * Cnorm)) *
        ((x : ℝ) / (u : ℝ)) ^ ((p : ℝ) / (q : ℝ)) ≤
      ∑ a ∈ A, (backTreeCount (backStep a u) x : ℝ) := by
    clear hux hu_reach
    induction L with
    | nil =>
      simp [A, stepSum3List]
    | cons a rest ih =>
      rw [List.nodup_cons] at hL_nodup
      rcases hL_nodup with ⟨ha_not_in, hrest_nodup⟩
      have ha_rng := hL_range a (by simp)
      have hrest_rng : ∀ b ∈ rest, 1 ≤ b ∧ b ≤ 16 := fun b hb => hL_range b (by simp [hb])
      have hrest_w : ∀ b ∈ rest, w b ^ q * (2 ^ b) ^ p ≤ B ^ q * 3 ^ p :=
        fun b hb => hw b (by simp [hb])
      have hrest_ch : ∀ b ∈ rest, (2 ^ b * u - 1) % 3 = 0 → backStep b u % 3 ≠ 0 →
          ((prev.get d (backStep b u) : ℝ) / Cnorm) *
            ((x : ℝ) / (backStep b u : ℝ)) ^ ((p : ℝ) / (q : ℝ)) ≤
            (backTreeCount (backStep b u) x : ℝ) :=
        fun b hb => hchild b (by simp [hb])
      have ih' := ih hrest_nodup hrest_rng hrest_w hrest_ch
      have hpow : pow2Fast a = 2 ^ a := pow2Fast_eq ha_rng.1 ha_rng.2
      set Arest : Finset ℕ :=
        rest.toFinset.filter (fun b => (2 ^ b * u - 1) % 3 = 0 ∧ backStep b u % 3 ≠ 0)
      have ha_not_Arest : a ∉ Arest := by
        simp [Arest, ha_not_in]
      by_cases hcond : (2 ^ a * u - 1) % 3 = 0 ∧ backStep a u % 3 ≠ 0
      · have hA_eq : A = insert a Arest := by
          ext b
          simp only [A, Arest, Finset.mem_filter, List.mem_toFinset, List.mem_cons,
            Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hb, hc⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hb, hc⟩
          · rintro (rfl | ⟨hb, hc⟩)
            · exact ⟨Or.inl rfl, hcond⟩
            · exact ⟨Or.inr hb, hc⟩
        rw [hA_eq, Finset.sum_insert ha_not_Arest]
        have hstep_eq :
            stepSum3List w d prev u (a :: rest) =
              stepSum3List w d prev u rest + w a * prev.get d (backStep a u) := by
          simp only [stepSum3List, hpow, hcond.1, ↓reduceIte]
          change (if backStep a u % 3 ≠ 0 then
              stepSum3List w d prev u rest + w a * prev.get d (backStep a u)
            else stepSum3List w d prev u rest) = _
          simp [hcond.2]
        rw [hstep_eq]
        have hprops := syracuse_back_step_props hu_odd hu5 ha_rng.1 hcond.1
        have hv_pos : 0 < backStep a u := by have := hprops.2.2.1; omega
        have h3v_le : 3 * backStep a u ≤ 2 ^ a * u := Nat.le_of_lt hprops.2.2.2.2.2.2.2.2.2
        have hterm_step :
            ((w a : ℝ) / (B : ℝ)) * ((x : ℝ) / (u : ℝ)) ^ ((p : ℝ) / (q : ℝ)) ≤
              ((x : ℝ) / (backStep a u : ℝ)) ^ ((p : ℝ) / (q : ℝ)) :=
          rpow_step_bound (by decide) hq hB (by omega) hv_pos (hw a (by simp)) h3v_le
        have hterm :
            (((w a * prev.get d (backStep a u) : ℕ) : ℝ) / ((B : ℝ) * Cnorm)) *
              ((x : ℝ) / (u : ℝ)) ^ ((p : ℝ) / (q : ℝ)) ≤
            (backTreeCount (backStep a u) x : ℝ) := by
          calc
            (((w a * prev.get d (backStep a u) : ℕ) : ℝ) / ((B : ℝ) * Cnorm)) *
                ((x : ℝ) / (u : ℝ)) ^ ((p : ℝ) / (q : ℝ))
                = ((prev.get d (backStep a u) : ℝ) / Cnorm) *
                    (((w a : ℝ) / (B : ℝ)) * ((x : ℝ) / (u : ℝ)) ^ ((p : ℝ) / (q : ℝ))) := by
                  push_cast; ring
            _ ≤ ((prev.get d (backStep a u) : ℝ) / Cnorm) *
                  ((x : ℝ) / (backStep a u : ℝ)) ^ ((p : ℝ) / (q : ℝ)) :=
                mul_le_mul_of_nonneg_left hterm_step (by positivity)
            _ ≤ (backTreeCount (backStep a u) x : ℝ) :=
                hchild a (by simp) hcond.1 hcond.2
        have hsplit :
            (((stepSum3List w d prev u rest + w a * prev.get d (backStep a u) : ℕ) : ℝ) /
                ((B : ℝ) * Cnorm)) * ((x : ℝ) / (u : ℝ)) ^ ((p : ℝ) / (q : ℝ)) =
            ((stepSum3List w d prev u rest : ℝ) / ((B : ℝ) * Cnorm)) *
                ((x : ℝ) / (u : ℝ)) ^ ((p : ℝ) / (q : ℝ)) +
            (((w a * prev.get d (backStep a u) : ℕ) : ℝ) / ((B : ℝ) * Cnorm)) *
                ((x : ℝ) / (u : ℝ)) ^ ((p : ℝ) / (q : ℝ)) := by
          push_cast; ring
        rw [hsplit]
        linarith
      · have hA_eq : A = Arest := by
          ext b
          simp only [A, Arest, Finset.mem_filter, List.mem_toFinset, List.mem_cons]
          constructor
          · rintro ⟨rfl | hb, hc⟩
            · exact False.elim (hcond hc)
            · exact ⟨hb, hc⟩
          · rintro ⟨hb, hc⟩
            exact ⟨Or.inr hb, hc⟩
        rw [hA_eq]
        have hstep_eq :
            stepSum3List w d prev u (a :: rest) = stepSum3List w d prev u rest := by
          simp only [stepSum3List, hpow]
          by_cases hdvd : (2 ^ a * u - 1) % 3 = 0
          · have hch0 : ¬ (backStep a u % 3 ≠ 0) := fun hc => hcond ⟨hdvd, hc⟩
            simp only [hdvd, ↓reduceIte]
            change (if backStep a u % 3 ≠ 0 then _ else _) = _
            simp [hch0]
          · simp [hdvd]
        rw [hstep_eq]
        exact ih'
  have hA_valid : ∀ a ∈ A, 1 ≤ a ∧ (2 ^ a * u - 1) % 3 = 0 := by
    intro a ha
    simp only [A, Finset.mem_filter, List.mem_toFinset] at ha
    exact ⟨(hL_range a ha.1).1, ha.2.1⟩
  have hdisj_sum :
      ∑ a ∈ A, backTreeCount (backStep a u) x ≤ backTreeCount u x :=
    ((syracuse_backward_tree_disjoint hu_odd hu5 hu_reach).2.2 x hux A hA_valid).2
  have hdisj_sumR :
      ∑ a ∈ A, (backTreeCount (backStep a u) x : ℝ) ≤ (backTreeCount u x : ℝ) := by
    exact_mod_cast hdisj_sum
  exact le_trans hsum_le hdisj_sumR

private theorem stepSum3_le_backTreeCount
    {p q B d u x : ℕ} {Cnorm : ℝ} {w : ℕ → ℕ} {prev : TTable}
    (hq : 0 < q) (hB : 0 < B) (hC : 0 < Cnorm)
    (hu_odd : u % 2 = 1) (hu5 : 5 ≤ u) (hu3 : u % 3 ≠ 0)
    (hu_reach : SyrReachesOne u) (hux : u ≤ x)
    (hw : ∀ a, 1 ≤ a → a ≤ 16 → w a ^ q * (2 ^ a) ^ p ≤ B ^ q * 3 ^ p)
    (hchild : ∀ a, 1 ≤ a → a ≤ 16 → (2 ^ a * u - 1) % 3 = 0 → backStep a u % 3 ≠ 0 →
      ((prev.get d (backStep a u) : ℝ) / Cnorm) *
        ((x : ℝ) / (backStep a u : ℝ)) ^ ((p : ℝ) / (q : ℝ)) ≤
        (backTreeCount (backStep a u) x : ℝ)) :
    ((stepSum3 w d prev u : ℝ) / ((B : ℝ) * Cnorm)) *
      ((x : ℝ) / (u : ℝ)) ^ ((p : ℝ) / (q : ℝ)) ≤
      (backTreeCount u x : ℝ) := by
  have hrem : u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases hrem with hr1 | hr2
  · simp only [stepSum3, hr1]
    exact stepSum3List_le_backTreeCount hq hB hC hu_odd hu5 hu_reach hux
      [2, 4, 6, 8, 10, 12, 14, 16] (by decide) (by decide)
      (fun a ha => hw a (by fin_cases ha <;> decide) (by fin_cases ha <;> decide))
      (fun a ha => hchild a (by fin_cases ha <;> decide) (by fin_cases ha <;> decide))
  · simp only [stepSum3, hr2]
    exact stepSum3List_le_backTreeCount hq hB hC hu_odd hu5 hu_reach hux
      [1, 3, 5, 7, 9, 11, 13, 15] (by decide) (by decide)
      (fun a ha => hw a (by fin_cases ha <;> decide) (by fin_cases ha <;> decide))
      (fun a ha => hchild a (by fin_cases ha <;> decide) (by fin_cases ha <;> decide))

/-- General Applegate–Lagarias bottom-up DP soundness theorem on the Syracuse backward tree:
any verified `k`-level ternary-tree DP certificate (`k ≥ 2`, `a_max = 16`) implies a uniform
power-law lower bound `backTreeCount u x ≥ (c(u) / Cnorm) * (x / u)^(p / q)` for EVERY odd
`u ≥ 5` with `3 ∤ u`, `SyrReachesOne u`, and `x ≥ u`. -/
theorem reach_tree_lower_bound_of_dp_cert
    {k p q B cMin cMax : ℕ} {w : ℕ → ℕ} {cTable : TTable} {dp : ℕ → TTable}
    (hk : 2 ≤ k) (hq : 0 < q) (hB : 0 < B) (hcMax : 0 < cMax)
    (hw : ∀ a, 1 ≤ a → a ≤ 16 → w a ^ q * (2 ^ a) ^ p ≤ B ^ q * 3 ^ p)
    (hc_bound : ∀ r, r % 3 ≠ 0 → cMin ≤ cTable.get (k - 1) r ∧ cTable.get (k - 1) r ≤ cMax)
    (hdp0 : ∀ r, r % 3 ≠ 0 → (dp 0).get 0 r ≤ cTable.get (k - 1) r)
    (hdp_step : ∀ d, d + 1 ≤ k - 2 → ∀ r, r % 3 ≠ 0 →
      (dp (d + 1)).get (d + 1) r ≤ cTable.get (k - 1) r ∨
      B * (dp (d + 1)).get (d + 1) r ≤ stepSum3 w d (dp d) r)
    (hroot : ∀ r, r % 3 ≠ 0 → B * cTable.get (k - 1) r ≤ stepSum3 w (k - 2) (dp (k - 2)) r) :
    let M : ℝ := ((2 ^ 16 : ℕ) : ℝ) / 3
    let α : ℝ := (p : ℝ) / (q : ℝ)
    let Cnorm : ℝ := (cMax : ℝ) * (M ^ (k - 1)) ^ α
    0 < Cnorm ∧
    ∀ u x : ℕ, u % 2 = 1 → 5 ≤ u → u % 3 ≠ 0 → SyrReachesOne u → u ≤ x →
      ((cTable.get (k - 1) u : ℝ) / Cnorm) * ((x : ℝ) / (u : ℝ)) ^ α ≤
        (backTreeCount u x : ℝ) := by
  dsimp only
  set M : ℝ := ((2 ^ 16 : ℕ) : ℝ) / 3
  set α : ℝ := (p : ℝ) / (q : ℝ)
  set Cnorm : ℝ := (cMax : ℝ) * (M ^ (k - 1)) ^ α
  have hM_ge1 : (1 : ℝ) ≤ M := by norm_num [M]
  have hM_pos : (0 : ℝ) < M := by positivity
  have hα_nn : (0 : ℝ) ≤ α := by positivity
  have hC_pos : 0 < Cnorm := by
    have : (0 : ℝ) < cMax := by exact_mod_cast hcMax
    positivity
  refine ⟨hC_pos, ?_⟩
  intro u x
  -- Fix x and induct strongly on s = backTreeCount u x!
  suffices hstrong : ∀ s : ℕ, ∀ u : ℕ,
      u % 2 = 1 → 5 ≤ u → u % 3 ≠ 0 → SyrReachesOne u → u ≤ x →
      backTreeCount u x = s →
      ((cTable.get (k - 1) u : ℝ) / Cnorm) * ((x : ℝ) / (u : ℝ)) ^ α ≤
        (backTreeCount u x : ℝ) by
    intro hu_odd hu5 hu3 hu_r hux
    exact hstrong (backTreeCount u x) u hu_odd hu5 hu3 hu_r hux rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro u hu_odd hu5 hu3 hu_r hux hcard
    by_cases hbase : (x : ℝ) < M ^ (k - 1) * (u : ℝ)
    · -- Base case: x / u < M^(k - 1), and u ∈ backTreeSet u x gives count ≥ 1!
      have hcnt1 : 1 ≤ backTreeCount u x := by
        classical
        have hu_in : u ∈ backTreeSet u x := by
          simp only [backTreeSet, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, hux⟩, hu_odd, ⟨0, rfl⟩⟩
        exact Finset.card_pos.mpr ⟨u, hu_in⟩
      have hc_le : (cTable.get (k - 1) u : ℝ) ≤ (cMax : ℝ) := by
        exact_mod_cast (hc_bound u hu3).2
      have hxu_le : (x : ℝ) / (u : ℝ) ≤ M ^ (k - 1) := by
        have huR : (0 : ℝ) < u := by positivity
        rw [div_le_iff₀ huR]
        exact le_of_lt hbase
      have hrpow_le : ((x : ℝ) / (u : ℝ)) ^ α ≤ (M ^ (k - 1)) ^ α :=
        Real.rpow_le_rpow (by positivity) hxu_le hα_nn
      calc
        ((cTable.get (k - 1) u : ℝ) / Cnorm) * ((x : ℝ) / (u : ℝ)) ^ α
            ≤ ((cMax : ℝ) / Cnorm) * (M ^ (k - 1)) ^ α := by
              apply mul_le_mul (div_le_div_of_nonneg_right hc_le (le_of_lt hC_pos)) hrpow_le
                (by positivity) (by positivity)
        _ = 1 := by
              have hcMaxR : (cMax : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hcMax
              have hMp : (M ^ (k - 1)) ^ α ≠ 0 := ne_of_gt (by positivity)
              dsimp only [Cnorm]
              field_simp
        _ ≤ (backTreeCount u x : ℝ) := by exact_mod_cast hcnt1
    · -- Inductive case: M^(k - 1) * u ≤ x.
      push Not at hbase
      -- Inner induction on d = 0 .. k - 2 for any node v strictly inside the outer IH (card < s).
      have hinner : ∀ d, d ≤ k - 2 → ∀ v : ℕ,
          v % 2 = 1 → 5 ≤ v → v % 3 ≠ 0 → SyrReachesOne v →
          backTreeCount v x < s →
          M ^ d * (v : ℝ) ≤ (x : ℝ) →
          (((dp d).get d v : ℝ) / Cnorm) * ((x : ℝ) / (v : ℝ)) ^ α ≤
            (backTreeCount v x : ℝ) := by
        intro d
        induction d with
        | zero =>
          intro _ v hv_odd hv5 hv3 hv_r hlt hMv
          have hvx : v ≤ x := by
            have : (v : ℝ) ≤ (x : ℝ) := by simpa using hMv
            exact_mod_cast this
          have hih := ih (backTreeCount v x) hlt v hv_odd hv5 hv3 hv_r hvx rfl
          have hle : ((dp 0).get 0 v : ℝ) ≤ (cTable.get (k - 1) v : ℝ) := by
            exact_mod_cast hdp0 v hv3
          calc
            (((dp 0).get 0 v : ℝ) / Cnorm) * ((x : ℝ) / (v : ℝ)) ^ α
                ≤ ((cTable.get (k - 1) v : ℝ) / Cnorm) * ((x : ℝ) / (v : ℝ)) ^ α :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right hle (le_of_lt hC_pos)) (by positivity)
            _ ≤ (backTreeCount v x : ℝ) := hih
        | succ d ih_d =>
          intro hd_le v hv_odd hv5 hv3 hv_r hlt hMv
          have hvx : v ≤ x := by
            have h1 : (1 : ℝ) ≤ M ^ (d + 1) := one_le_pow₀ hM_ge1
            have h2 : (v : ℝ) ≤ (x : ℝ) := le_trans (by nlinarith) hMv
            exact_mod_cast h2
          rcases hdp_step d hd_le v hv3 with hstop | hexp
          · have hih := ih (backTreeCount v x) hlt v hv_odd hv5 hv3 hv_r hvx rfl
            have hle : ((dp (d + 1)).get (d + 1) v : ℝ) ≤ (cTable.get (k - 1) v : ℝ) := by
              exact_mod_cast hstop
            calc
              (((dp (d + 1)).get (d + 1) v : ℝ) / Cnorm) * ((x : ℝ) / (v : ℝ)) ^ α
                  ≤ ((cTable.get (k - 1) v : ℝ) / Cnorm) * ((x : ℝ) / (v : ℝ)) ^ α :=
                    mul_le_mul_of_nonneg_right
                      (div_le_div_of_nonneg_right hle (le_of_lt hC_pos)) (by positivity)
              _ ≤ (backTreeCount v x : ℝ) := hih
          · have hBR : (0 : ℝ) < B := by exact_mod_cast hB
            have hexpR : ((dp (d + 1)).get (d + 1) v : ℝ) ≤
                (stepSum3 w d (dp d) v : ℝ) / (B : ℝ) := by
              rw [le_div_iff₀ hBR, mul_comm]
              exact_mod_cast hexp
            have hstep_bound :
                ((stepSum3 w d (dp d) v : ℝ) / ((B : ℝ) * Cnorm)) *
                  ((x : ℝ) / (v : ℝ)) ^ α ≤ (backTreeCount v x : ℝ) := by
              refine stepSum3_le_backTreeCount hq hB hC_pos hv_odd hv5 hv3 hv_r hvx hw ?_
              intro a ha1 ha16 hdvd hch3
              have hprops := syracuse_back_step_props hv_odd hv5 ha1 hdvd
              have hva_odd : backStep a v % 2 = 1 := hprops.2.1
              have hva5 : 5 ≤ backStep a v := hprops.2.2.2.1 hch3
              have hva_r : SyrReachesOne (backStep a v) :=
                hprops.2.2.2.2.2.2.2.2.1 hv_r
              have hcard_lt : backTreeCount (backStep a v) x < s := by
                have hlt1 : backTreeCount (backStep a v) x < backTreeCount v x :=
                  ((syracuse_backward_tree_disjoint hv_odd hv5 hv_r).2.2 x hvx {a}
                    (by intro b hb; rw [Finset.mem_singleton.mp hb]; exact ⟨ha1, hdvd⟩)).1
                    a (Finset.mem_singleton_self a)
                omega
              have hva_le_Mv : (backStep a v : ℝ) ≤ M * (v : ℝ) := by
                have h3va : 3 * backStep a v < 2 ^ a * v := hprops.2.2.2.2.2.2.2.2.2
                have h2a_le : 2 ^ a ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) ha16
                have hmul : 3 * backStep a v ≤ 2 ^ 16 * v := by nlinarith
                have hmulR : (3 : ℝ) * (backStep a v : ℝ) ≤ ((2 ^ 16 : ℕ) : ℝ) * (v : ℝ) := by
                  exact_mod_cast hmul
                dsimp only [M]
                rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
                linarith
              have hMva : M ^ d * (backStep a v : ℝ) ≤ (x : ℝ) := by
                calc
                  M ^ d * (backStep a v : ℝ) ≤ M ^ d * (M * (v : ℝ)) :=
                    mul_le_mul_of_nonneg_left hva_le_Mv (by positivity)
                  _ = M ^ (d + 1) * (v : ℝ) := by rw [pow_succ]; ring
                  _ ≤ (x : ℝ) := hMv
              exact ih_d (by omega) (backStep a v) hva_odd hva5 hch3 hva_r hcard_lt hMva
            calc
              (((dp (d + 1)).get (d + 1) v : ℝ) / Cnorm) * ((x : ℝ) / (v : ℝ)) ^ α
                  ≤ (((stepSum3 w d (dp d) v : ℝ) / (B : ℝ)) / Cnorm) *
                      ((x : ℝ) / (v : ℝ)) ^ α :=
                    mul_le_mul_of_nonneg_right
                      (div_le_div_of_nonneg_right hexpR (le_of_lt hC_pos)) (by positivity)
              _ = ((stepSum3 w d (dp d) v : ℝ) / ((B : ℝ) * Cnorm)) *
                    ((x : ℝ) / (v : ℝ)) ^ α := by rw [div_div]
              _ ≤ (backTreeCount v x : ℝ) := hstep_bound
      -- Root step at u: every valid child v_a has STRICTLY smaller backTreeCount (< s)!
      have hBR : (0 : ℝ) < B := by exact_mod_cast hB
      have hrootR : (cTable.get (k - 1) u : ℝ) ≤
          (stepSum3 w (k - 2) (dp (k - 2)) u : ℝ) / (B : ℝ) := by
        rw [le_div_iff₀ hBR, mul_comm]
        exact_mod_cast hroot u hu3
      have hroot_step :
          ((stepSum3 w (k - 2) (dp (k - 2)) u : ℝ) / ((B : ℝ) * Cnorm)) *
            ((x : ℝ) / (u : ℝ)) ^ α ≤ (backTreeCount u x : ℝ) := by
        refine stepSum3_le_backTreeCount hq hB hC_pos hu_odd hu5 hu3 hu_r hux hw ?_
        intro a ha1 ha16 hdvd hch3
        have hprops := syracuse_back_step_props hu_odd hu5 ha1 hdvd
        have hva_odd : backStep a u % 2 = 1 := hprops.2.1
        have hva5 : 5 ≤ backStep a u := hprops.2.2.2.1 hch3
        have hva_r : SyrReachesOne (backStep a u) := hprops.2.2.2.2.2.2.2.2.1 hu_r
        have hcard_lt : backTreeCount (backStep a u) x < s := by
          rw [← hcard]
          exact ((syracuse_backward_tree_disjoint hu_odd hu5 hu_r).2.2 x hux {a}
            (by intro b hb; rw [Finset.mem_singleton.mp hb]; exact ⟨ha1, hdvd⟩)).1
            a (Finset.mem_singleton_self a)
        have hva_le_Mu : (backStep a u : ℝ) ≤ M * (u : ℝ) := by
          have h3va : 3 * backStep a u < 2 ^ a * u := hprops.2.2.2.2.2.2.2.2.2
          have h2a_le : 2 ^ a ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) ha16
          have hmul : 3 * backStep a u ≤ 2 ^ 16 * u := by nlinarith
          have hmulR : (3 : ℝ) * (backStep a u : ℝ) ≤ ((2 ^ 16 : ℕ) : ℝ) * (u : ℝ) := by
            exact_mod_cast hmul
          dsimp only [M]
          rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
          linarith
        have hMva : M ^ (k - 2) * (backStep a u : ℝ) ≤ (x : ℝ) := by
          have hk_eq : (k - 2) + 1 = k - 1 := by omega
          calc
            M ^ (k - 2) * (backStep a u : ℝ) ≤ M ^ (k - 2) * (M * (u : ℝ)) :=
              mul_le_mul_of_nonneg_left hva_le_Mu (by positivity)
            _ = M ^ ((k - 2) + 1) * (u : ℝ) := by rw [pow_succ]; ring
            _ = M ^ (k - 1) * (u : ℝ) := by rw [hk_eq]
            _ ≤ (x : ℝ) := hbase
        exact hinner (k - 2) (le_refl _) (backStep a u) hva_odd hva5 hch3 hva_r hcard_lt hMva
      calc
        ((cTable.get (k - 1) u : ℝ) / Cnorm) * ((x : ℝ) / (u : ℝ)) ^ α
            ≤ (((stepSum3 w (k - 2) (dp (k - 2)) u : ℝ) / (B : ℝ)) / Cnorm) *
                ((x : ℝ) / (u : ℝ)) ^ α :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hrootR (le_of_lt hC_pos)) (by positivity)
        _ = ((stepSum3 w (k - 2) (dp (k - 2)) u : ℝ) / ((B : ℝ) * Cnorm)) *
              ((x : ℝ) / (u : ℝ)) ^ α := by rw [div_div]
        _ ≤ (backTreeCount u x : ℝ) := hroot_step

/-! ### Concrete `k = 7` (`mod 2187`) Certificate for `α = 39 / 50 = 0.78` -/

private def w3Cert : ℕ → ℕ
  | 1 => 13719
  | 2 => 7990
  | 3 => 4653
  | 4 => 2709
  | 5 => 1578
  | 6 => 919
  | 7 => 535
  | 8 => 311
  | 9 => 181
  | 10 => 105
  | 11 => 61
  | 12 => 35
  | 13 => 20
  | 14 => 12
  | 15 => 7
  | 16 => 4
  | _ => 0

private def c3_c1_0 : TTree := .node (.node (.node (.node (.node (.leaf 4339) (.leaf 4771) (.leaf 4133)) (.node (.leaf 4815) (.leaf 4267) (.leaf 4199)) (.node (.leaf 4364) (.leaf 3705) (.leaf 4035))) (.node (.node (.leaf 4394) (.leaf 4232) (.leaf 3926)) (.node (.leaf 6403) (.leaf 4790) (.leaf 5166)) (.node (.leaf 3991) (.leaf 5251) (.leaf 4368))) (.node (.node (.leaf 3078) (.leaf 2928) (.leaf 3090)) (.node (.leaf 3304) (.leaf 3241) (.leaf 3321)) (.node (.leaf 3359) (.leaf 3791) (.leaf 3543)))) (.node (.node (.node (.leaf 3950) (.leaf 4079) (.leaf 4047)) (.node (.leaf 5416) (.leaf 6458) (.leaf 5262)) (.node (.leaf 5492) (.leaf 4459) (.leaf 5638))) (.node (.node (.leaf 4511) (.leaf 4682) (.leaf 4774)) (.node (.leaf 4176) (.leaf 5073) (.leaf 4227)) (.node (.leaf 3834) (.leaf 4275) (.leaf 4337))) (.node (.node (.leaf 6167) (.leaf 7565) (.leaf 5537)) (.node (.leaf 6946) (.leaf 8548) (.leaf 7097)) (.node (.leaf 5481) (.leaf 4997) (.leaf 5342)))) (.node (.node (.node (.leaf 2653) (.leaf 2678) (.leaf 2681)) (.node (.leaf 3273) (.leaf 3076) (.leaf 3624)) (.node (.leaf 2812) (.leaf 2828) (.leaf 3115))) (.node (.node (.leaf 3450) (.leaf 2730) (.leaf 3069)) (.node (.leaf 3608) (.leaf 3376) (.leaf 4163)) (.node (.leaf 2835) (.leaf 2749) (.leaf 2932))) (.node (.node (.leaf 2846) (.leaf 2833) (.leaf 2996)) (.node (.leaf 2687) (.leaf 2869) (.leaf 2740)) (.node (.leaf 3395) (.leaf 2856) (.leaf 2808))))) (.node (.node (.node (.node (.leaf 5968) (.leaf 5671) (.leaf 5941)) (.node (.leaf 8563) (.leaf 6540) (.leaf 7515)) (.node (.leaf 10187) (.leaf 8327) (.leaf 8144))) (.node (.node (.leaf 11215) (.leaf 10559) (.leaf 9613)) (.node (.leaf 11111) (.leaf 9232) (.leaf 7877)) (.node (.leaf 8377) (.leaf 7593) (.leaf 7965))) (.node (.node (.leaf 5844) (.leaf 6036) (.leaf 6936)) (.node (.leaf 6251) (.leaf 5527) (.leaf 5209)) (.node (.leaf 7507) (.leaf 5801) (.leaf 6146)))) (.node (.node (.node (.leaf 4590) (.leaf 3963) (.leaf 4210)) (.node (.leaf 4051) (.leaf 4294) (.leaf 4185)) (.node (.leaf 4070) (.leaf 4912) (.leaf 4078))) (.node (.node (.leaf 6288) (.leaf 6356) (.leaf 5671)) (.node (.leaf 6508) (.leaf 7719) (.leaf 5850)) (.node (.leaf 7161) (.leaf 9958) (.leaf 8077))) (.node (.node (.leaf 4583) (.leaf 4539) (.leaf 5000)) (.node (.leaf 6060) (.leaf 7295) (.leaf 6174)) (.node (.leaf 5969) (.leaf 5674) (.leaf 6276)))) (.node (.node (.node (.leaf 3872) (.leaf 3634) (.leaf 3858)) (.node (.leaf 4506) (.leaf 4218) (.leaf 3984)) (.node (.leaf 4416) (.leaf 4374) (.leaf 5356))) (.node (.node (.leaf 4097) (.leaf 4388) (.leaf 3981)) (.node (.leaf 4601) (.leaf 4509) (.leaf 4579)) (.node (.leaf 4772) (.leaf 4747) (.leaf 5587))) (.node (.node (.leaf 4177) (.leaf 5415) (.leaf 4677)) (.node (.leaf 4399) (.leaf 3977) (.leaf 4347)) (.node (.leaf 5323) (.leaf 5770) (.leaf 6737))))) (.node (.node (.node (.node (.leaf 3321) (.leaf 3574) (.leaf 3644)) (.node (.leaf 4644) (.leaf 5576) (.leaf 4405)) (.node (.leaf 4204) (.leaf 3718) (.leaf 5138))) (.node (.node (.leaf 3138) (.leaf 3063) (.leaf 2812)) (.node (.leaf 2915) (.leaf 2717) (.leaf 2606)) (.node (.leaf 3004) (.leaf 2893) (.leaf 3419))) (.node (.node (.leaf 3499) (.leaf 4240) (.leaf 3568)) (.node (.leaf 2567) (.leaf 2672) (.leaf 2665)) (.node (.leaf 3543) (.leaf 3889) (.leaf 3035)))) (.node (.node (.node (.leaf 3013) (.leaf 3107) (.leaf 3189)) (.node (.leaf 2816) (.leaf 2861) (.leaf 2849)) (.node (.leaf 3304) (.leaf 2834) (.leaf 2942))) (.node (.node (.leaf 2839) (.leaf 2919) (.leaf 3375)) (.node (.leaf 2645) (.leaf 2796) (.leaf 2886)) (.node (.leaf 2602) (.leaf 2613) (.leaf 2617))) (.node (.node (.leaf 3722) (.leaf 3356) (.leaf 4177)) (.node (.leaf 3129) (.leaf 2838) (.leaf 2973)) (.node (.leaf 2763) (.leaf 3094) (.leaf 3410)))) (.node (.node (.node (.leaf 2488) (.leaf 2540) (.leaf 2271)) (.node (.leaf 2557) (.leaf 2450) (.leaf 2787)) (.node (.leaf 2459) (.leaf 2806) (.leaf 2630))) (.node (.node (.leaf 4129) (.leaf 3612) (.leaf 3501)) (.node (.leaf 2958) (.leaf 3012) (.leaf 3077)) (.node (.leaf 3529) (.leaf 2895) (.leaf 3192))) (.node (.node (.leaf 3252) (.leaf 2717) (.leaf 2933)) (.node (.leaf 3315) (.leaf 3477) (.leaf 2838)) (.node (.leaf 2643) (.leaf 3091) (.leaf 2860)))))
private def c3_c1_1 : TTree := .node (.node (.node (.node (.node (.leaf 3077) (.leaf 4198) (.leaf 3479)) (.node (.leaf 3151) (.leaf 2936) (.leaf 3198)) (.node (.leaf 4027) (.leaf 4280) (.leaf 4971))) (.node (.node (.leaf 2484) (.leaf 3113) (.leaf 2396)) (.node (.leaf 2352) (.leaf 2661) (.leaf 2564)) (.node (.leaf 2215) (.leaf 2548) (.leaf 2375))) (.node (.node (.leaf 3319) (.leaf 2563) (.leaf 3133)) (.node (.leaf 3489) (.leaf 3243) (.leaf 3987)) (.node (.leaf 2417) (.leaf 2319) (.leaf 2511)))) (.node (.node (.node (.leaf 2992) (.leaf 2809) (.leaf 3159)) (.node (.leaf 2604) (.leaf 2370) (.leaf 2631)) (.node (.leaf 2422) (.leaf 2488) (.leaf 2113))) (.node (.node (.leaf 2330) (.leaf 2507) (.leaf 2365)) (.node (.leaf 2186) (.leaf 2217) (.leaf 2208)) (.node (.leaf 2479) (.leaf 2379) (.leaf 2855))) (.node (.node (.leaf 2763) (.leaf 3239) (.leaf 2504)) (.node (.leaf 3943) (.leaf 3205) (.leaf 2918)) (.node (.leaf 2644) (.leaf 2956) (.leaf 2445)))) (.node (.node (.node (.leaf 2146) (.leaf 1918) (.leaf 1899)) (.node (.leaf 1750) (.leaf 1979) (.leaf 1846)) (.node (.leaf 1947) (.leaf 2004) (.leaf 1915))) (.node (.node (.leaf 1753) (.leaf 1772) (.leaf 1690)) (.node (.leaf 1785) (.leaf 1863) (.leaf 1806)) (.node (.leaf 2122) (.leaf 1750) (.leaf 1785))) (.node (.node (.leaf 2486) (.leaf 2137) (.leaf 2126)) (.node (.leaf 2455) (.leaf 2696) (.leaf 2263)) (.node (.leaf 1940) (.leaf 2508) (.leaf 2079))))) (.node (.node (.node (.node (.leaf 5788) (.leaf 5997) (.leaf 6327)) (.node (.leaf 5785) (.leaf 5186) (.leaf 6170)) (.node (.leaf 5712) (.leaf 5663) (.leaf 6978))) (.node (.node (.leaf 6694) (.leaf 7932) (.leaf 8604)) (.node (.leaf 8596) (.leaf 8860) (.leaf 10882)) (.node (.leaf 6197) (.leaf 6071) (.leaf 5984))) (.node (.node (.leaf 9328) (.leaf 8206) (.leaf 11468)) (.node (.leaf 7757) (.leaf 8625) (.leaf 8860)) (.node (.leaf 10700) (.leaf 11694) (.leaf 15308)))) (.node (.node (.node (.leaf 3992) (.leaf 4529) (.leaf 4203)) (.node (.leaf 6423) (.leaf 5039) (.leaf 5214)) (.node (.leaf 5259) (.leaf 5765) (.leaf 4879))) (.node (.node (.leaf 15319) (.leaf 10543) (.leaf 12017)) (.node (.leaf 8281) (.leaf 11667) (.leaf 14739)) (.node (.leaf 5777) (.leaf 7017) (.leaf 7274))) (.node (.node (.leaf 8036) (.leaf 7422) (.leaf 8219)) (.node (.leaf 14933) (.leaf 10950) (.leaf 11537)) (.node (.leaf 9451) (.leaf 8485) (.leaf 12030)))) (.node (.node (.node (.leaf 4753) (.leaf 3815) (.leaf 3514)) (.node (.leaf 3377) (.leaf 3552) (.leaf 3673)) (.node (.leaf 4573) (.leaf 5866) (.leaf 4342))) (.node (.node (.leaf 3499) (.leaf 3397) (.leaf 3065)) (.node (.leaf 2701) (.leaf 2738) (.leaf 2619)) (.node (.leaf 3047) (.leaf 2970) (.leaf 2802))) (.node (.node (.leaf 3311) (.leaf 3626) (.leaf 4256)) (.node (.leaf 3993) (.leaf 4506) (.leaf 3962)) (.node (.leaf 3673) (.leaf 3685) (.leaf 3583))))) (.node (.node (.node (.node (.leaf 5103) (.leaf 4322) (.leaf 4250)) (.node (.leaf 4349) (.leaf 4653) (.leaf 4125)) (.node (.leaf 4394) (.leaf 4198) (.leaf 4417))) (.node (.node (.leaf 10148) (.leaf 8290) (.leaf 7712)) (.node (.leaf 6233) (.leaf 6535) (.leaf 6976)) (.node (.leaf 6039) (.leaf 6680) (.leaf 7820))) (.node (.node (.leaf 5541) (.leaf 6214) (.leaf 6114)) (.node (.leaf 5223) (.leaf 5180) (.leaf 4622)) (.node (.leaf 6024) (.leaf 6097) (.leaf 7071)))) (.node (.node (.node (.leaf 4358) (.leaf 5102) (.leaf 4269)) (.node (.leaf 3743) (.leaf 3708) (.leaf 3526)) (.node (.leaf 3976) (.leaf 4212) (.leaf 4052))) (.node (.node (.leaf 4224) (.leaf 4922) (.leaf 4099)) (.node (.leaf 3916) (.leaf 4018) (.leaf 4202)) (.node (.leaf 4513) (.leaf 4360) (.leaf 4271))) (.node (.node (.leaf 5421) (.leaf 6349) (.leaf 4858)) (.node (.leaf 4547) (.leaf 3851) (.leaf 5115)) (.node (.leaf 4178) (.leaf 4287) (.leaf 3913)))) (.node (.node (.node (.leaf 7559) (.leaf 8467) (.leaf 8446)) (.node (.leaf 10946) (.leaf 11282) (.leaf 13663)) (.node (.leaf 8319) (.leaf 11642) (.leaf 9438))) (.node (.node (.leaf 6189) (.leaf 6271) (.leaf 7884)) (.node (.leaf 7002) (.leaf 6634) (.leaf 6055)) (.node (.leaf 5427) (.leaf 6495) (.leaf 5943))) (.node (.node (.leaf 5929) (.leaf 5901) (.leaf 5764)) (.node (.leaf 8143) (.leaf 8680) (.leaf 6595)) (.node (.leaf 8152) (.leaf 10242) (.leaf 8418)))))
private def c3_c1_2 : TTree := .node (.node (.node (.node (.node (.leaf 1338) (.leaf 1381) (.leaf 1370)) (.node (.leaf 2188) (.leaf 1782) (.leaf 1834)) (.node (.leaf 1910) (.leaf 1860) (.leaf 1510))) (.node (.node (.leaf 1414) (.leaf 1718) (.leaf 1432)) (.node (.leaf 1448) (.leaf 1469) (.leaf 1299)) (.node (.leaf 1528) (.leaf 1586) (.leaf 1617))) (.node (.node (.leaf 1857) (.leaf 1693) (.leaf 1810)) (.node (.leaf 1876) (.leaf 2089) (.leaf 2564)) (.node (.leaf 2354) (.leaf 2897) (.leaf 2405)))) (.node (.node (.node (.leaf 1168) (.leaf 924) (.leaf 1039)) (.node (.leaf 1143) (.leaf 1410) (.leaf 1222)) (.node (.leaf 993) (.leaf 959) (.leaf 931))) (.node (.node (.leaf 910) (.leaf 972) (.leaf 928)) (.node (.leaf 967) (.leaf 950) (.leaf 1149)) (.node (.leaf 963) (.leaf 959) (.leaf 1014))) (.node (.node (.leaf 906) (.leaf 907) (.leaf 898)) (.node (.leaf 1226) (.leaf 1107) (.leaf 1040)) (.node (.leaf 952) (.leaf 957) (.leaf 1054)))) (.node (.node (.node (.leaf 1631) (.leaf 1445) (.leaf 1422)) (.node (.leaf 1255) (.leaf 1366) (.leaf 1478)) (.node (.leaf 1470) (.leaf 1616) (.leaf 1400))) (.node (.node (.leaf 1352) (.leaf 1779) (.leaf 1480)) (.node (.leaf 1330) (.leaf 1488) (.leaf 1434)) (.node (.leaf 2170) (.leaf 1623) (.leaf 1750))) (.node (.node (.leaf 992) (.leaf 1046) (.leaf 1042)) (.node (.leaf 1125) (.leaf 1119) (.leaf 1097)) (.node (.leaf 1137) (.leaf 1284) (.leaf 1200))))) (.node (.node (.node (.node (.leaf 1312) (.leaf 1231) (.leaf 1308)) (.node (.leaf 1430) (.leaf 1350) (.leaf 1527)) (.node (.leaf 1815) (.leaf 1497) (.leaf 1482))) (.node (.node (.leaf 1560) (.leaf 1529) (.leaf 1552)) (.node (.leaf 1609) (.leaf 1894) (.leaf 1618)) (.node (.leaf 1389) (.leaf 1487) (.leaf 1349))) (.node (.node (.leaf 1805) (.leaf 1956) (.leaf 2284)) (.node (.leaf 1586) (.leaf 1416) (.leaf 1836)) (.node (.leaf 1491) (.leaf 1348) (.leaf 1474)))) (.node (.node (.node (.leaf 1981) (.leaf 2046) (.leaf 2352)) (.node (.leaf 1874) (.leaf 1766) (.leaf 2119)) (.node (.leaf 2084) (.leaf 2546) (.leaf 1967))) (.node (.node (.leaf 3454) (.leaf 2823) (.leaf 2761)) (.node (.leaf 2014) (.leaf 2023) (.leaf 1923)) (.node (.leaf 2903) (.leaf 2217) (.leaf 2548))) (.node (.node (.leaf 3580) (.leaf 3260) (.leaf 3802)) (.node (.leaf 2670) (.leaf 3767) (.leaf 3130)) (.node (.leaf 2840) (.leaf 2574) (.leaf 2701)))) (.node (.node (.node (.leaf 1373) (.leaf 1455) (.leaf 1418)) (.node (.leaf 1665) (.leaf 1382) (.leaf 1379)) (.node (.leaf 1555) (.leaf 1343) (.leaf 1426))) (.node (.node (.leaf 2427) (.leaf 3375) (.leaf 2737)) (.node (.leaf 1922) (.leaf 2131) (.leaf 2154)) (.node (.leaf 2206) (.leaf 2616) (.leaf 1982))) (.node (.node (.leaf 1538) (.leaf 1695) (.leaf 1553)) (.node (.leaf 2093) (.leaf 2054) (.leaf 2473)) (.node (.leaf 2023) (.leaf 1923) (.leaf 2127))))) (.node (.node (.node (.node (.leaf 1063) (.leaf 1037) (.leaf 951)) (.node (.leaf 920) (.leaf 883) (.leaf 987)) (.node (.leaf 1158) (.leaf 1017) (.leaf 979))) (.node (.node (.leaf 869) (.leaf 904) (.leaf 902)) (.node (.leaf 1317) (.leaf 1028) (.leaf 1200)) (.node (.leaf 1184) (.leaf 1436) (.leaf 1208))) (.node (.node (.leaf 1211) (.leaf 1235) (.leaf 1125)) (.node (.leaf 1493) (.leaf 1574) (.leaf 1890)) (.node (.leaf 1425) (.leaf 1260) (.leaf 1741)))) (.node (.node (.node (.leaf 1261) (.leaf 1137) (.leaf 1416)) (.node (.leaf 961) (.leaf 1007) (.leaf 1060)) (.node (.leaf 1155) (.leaf 936) (.leaf 1048))) (.node (.node (.leaf 1118) (.leaf 958) (.leaf 996)) (.node (.leaf 1080) (.leaf 1020) (.leaf 1052)) (.node (.leaf 952) (.leaf 968) (.leaf 964))) (.node (.node (.leaf 988) (.leaf 1143) (.leaf 961)) (.node (.leaf 977) (.leaf 895) (.leaf 946)) (.node (.leaf 881) (.leaf 884) (.leaf 885)))) (.node (.node (.node (.leaf 866) (.leaf 830) (.leaf 944)) (.node (.leaf 951) (.leaf 891) (.leaf 833)) (.node (.leaf 843) (.leaf 861) (.leaf 769))) (.node (.node (.leaf 1196) (.leaf 981) (.leaf 1082)) (.node (.leaf 1186) (.leaf 1400) (.leaf 1224)) (.node (.leaf 1002) (.leaf 1021) (.leaf 1043))) (.node (.node (.leaf 921) (.leaf 994) (.leaf 1102)) (.node (.leaf 962) (.leaf 1124) (.leaf 1178)) (.node (.leaf 896) (.leaf 1048) (.leaf 969)))))
private def c3_c2_0 : TTree := .node (.node (.node (.node (.node (.leaf 7451) (.leaf 7098) (.leaf 8194)) (.node (.leaf 6362) (.leaf 7494) (.leaf 6929)) (.node (.leaf 8268) (.leaf 7211) (.leaf 7327))) (.node (.node (.leaf 5565) (.leaf 5675) (.leaf 5704)) (.node (.leaf 5286) (.leaf 5307) (.leaf 5029)) (.node (.leaf 6511) (.leaf 5770) (.leaf 6085))) (.node (.node (.leaf 7546) (.leaf 6742) (.leaf 7268)) (.node (.leaf 9018) (.leaf 6855) (.leaf 7501)) (.node (.leaf 10996) (.leaf 8871) (.leaf 8225)))) (.node (.node (.node (.leaf 5797) (.leaf 6196) (.leaf 7149)) (.node (.leaf 5925) (.leaf 5271) (.leaf 4689)) (.node (.leaf 4721) (.leaf 4869) (.leaf 5036))) (.node (.node (.leaf 4558) (.leaf 4605) (.leaf 4599)) (.node (.leaf 4857) (.leaf 4830) (.leaf 5350)) (.node (.leaf 5621) (.leaf 6223) (.leaf 5282))) (.node (.node (.leaf 4927) (.leaf 4615) (.leaf 4706)) (.node (.leaf 4888) (.leaf 5146) (.leaf 4865)) (.node (.leaf 4905) (.leaf 5831) (.leaf 4822)))) (.node (.node (.node (.leaf 6783) (.leaf 6950) (.leaf 7006)) (.node (.leaf 7658) (.leaf 9432) (.leaf 9684)) (.node (.leaf 9301) (.leaf 9037) (.leaf 11091))) (.node (.node (.leaf 14679) (.leaf 11928) (.leaf 12186)) (.node (.leaf 10590) (.leaf 9508) (.leaf 12991)) (.node (.leaf 8581) (.leaf 9412) (.leaf 9173))) (.node (.node (.leaf 7747) (.leaf 8198) (.leaf 8041)) (.node (.leaf 7342) (.leaf 6584) (.leaf 7448)) (.node (.leaf 7173) (.leaf 7259) (.leaf 8713))))) (.node (.node (.node (.node (.leaf 4803) (.leaf 4543) (.leaf 4957)) (.node (.leaf 4876) (.leaf 5795) (.leaf 5013)) (.node (.leaf 4487) (.leaf 4469) (.leaf 4495))) (.node (.node (.leaf 5174) (.leaf 5477) (.leaf 5336)) (.node (.leaf 4868) (.leaf 5674) (.leaf 5053)) (.node (.leaf 4837) (.leaf 4892) (.leaf 4913))) (.node (.node (.leaf 4875) (.leaf 5375) (.leaf 5107)) (.node (.leaf 6393) (.leaf 7174) (.leaf 5765)) (.node (.leaf 5314) (.leaf 4745) (.leaf 5857)))) (.node (.node (.node (.leaf 5705) (.leaf 6259) (.leaf 6139)) (.node (.leaf 6385) (.leaf 7221) (.leaf 8824)) (.node (.leaf 7977) (.leaf 7567) (.leaf 9578))) (.node (.node (.leaf 4589) (.leaf 4410) (.leaf 4577)) (.node (.leaf 6010) (.leaf 6128) (.leaf 7282)) (.node (.leaf 6679) (.leaf 6085) (.leaf 5213))) (.node (.node (.leaf 5390) (.leaf 4830) (.leaf 5260)) (.node (.leaf 4968) (.leaf 5160) (.leaf 5872)) (.node (.leaf 5007) (.leaf 4477) (.leaf 4666)))) (.node (.node (.node (.leaf 5172) (.leaf 5080) (.leaf 5284)) (.node (.leaf 7091) (.leaf 6012) (.leaf 6202)) (.node (.leaf 4972) (.leaf 6061) (.leaf 5482))) (.node (.node (.leaf 4273) (.leaf 3901) (.leaf 4362)) (.node (.leaf 4820) (.leaf 4223) (.leaf 4515)) (.node (.leaf 4391) (.leaf 4786) (.leaf 4207))) (.node (.node (.leaf 5970) (.leaf 5693) (.leaf 4873)) (.node (.leaf 5585) (.leaf 5037) (.leaf 4667)) (.node (.leaf 5309) (.leaf 4539) (.leaf 4912))))) (.node (.node (.node (.node (.leaf 10249) (.leaf 10202) (.leaf 9739)) (.node (.leaf 14299) (.leaf 17492) (.leaf 13985)) (.node (.leaf 14704) (.leaf 12906) (.leaf 11230))) (.node (.node (.leaf 9492) (.leaf 10735) (.leaf 8946)) (.node (.leaf 10037) (.leaf 11911) (.leaf 10366)) (.node (.leaf 9963) (.leaf 12893) (.leaf 10555))) (.node (.node (.leaf 19258) (.leaf 16509) (.leaf 18132)) (.node (.leaf 13039) (.leaf 14386) (.leaf 13679)) (.node (.leaf 19079) (.leaf 13526) (.leaf 15854)))) (.node (.node (.node (.leaf 7744) (.leaf 7903) (.leaf 7864)) (.node (.leaf 7037) (.leaf 6837) (.leaf 7536)) (.node (.leaf 8152) (.leaf 8196) (.leaf 9595))) (.node (.node (.leaf 6649) (.leaf 6626) (.leaf 6240)) (.node (.leaf 7512) (.leaf 7584) (.leaf 9199)) (.node (.leaf 7739) (.leaf 6843) (.leaf 7243))) (.node (.node (.leaf 6830) (.leaf 7556) (.leaf 7467)) (.node (.leaf 7174) (.leaf 8032) (.leaf 9301)) (.node (.leaf 9909) (.leaf 9142) (.leaf 11571)))) (.node (.node (.node (.leaf 7883) (.leaf 7229) (.leaf 6806)) (.node (.leaf 8436) (.leaf 6990) (.leaf 7003)) (.node (.leaf 6956) (.leaf 7186) (.leaf 7374))) (.node (.node (.leaf 12526) (.leaf 10407) (.leaf 10602)) (.node (.leaf 7870) (.leaf 8587) (.leaf 7794)) (.node (.leaf 9745) (.leaf 10251) (.leaf 10777))) (.node (.node (.leaf 10799) (.leaf 9738) (.leaf 10915)) (.node (.leaf 17100) (.leaf 12297) (.leaf 13870)) (.node (.leaf 11176) (.leaf 10046) (.leaf 13255)))))
private def c3_c2_1 : TTree := .node (.node (.node (.node (.node (.leaf 3475) (.leaf 3460) (.leaf 3303)) (.node (.leaf 5932) (.leaf 4743) (.leaf 4849)) (.node (.leaf 3808) (.leaf 4986) (.leaf 4376))) (.node (.node (.leaf 3403) (.leaf 4039) (.leaf 3515)) (.node (.leaf 4372) (.leaf 3579) (.leaf 3378)) (.node (.leaf 3219) (.leaf 3640) (.leaf 3033))) (.node (.node (.leaf 6470) (.leaf 4587) (.leaf 5376)) (.node (.leaf 6149) (.leaf 6531) (.leaf 5598)) (.node (.leaf 4422) (.leaf 4878) (.leaf 4638)))) (.node (.node (.node (.leaf 2254) (.leaf 2246) (.leaf 2116)) (.node (.leaf 2571) (.leaf 3119) (.leaf 2547)) (.node (.leaf 2456) (.leaf 2624) (.leaf 2320))) (.node (.node (.leaf 2432) (.leaf 2723) (.leaf 3153)) (.node (.leaf 3100) (.leaf 3924) (.leaf 3360)) (.node (.leaf 2316) (.leaf 2562) (.leaf 2531))) (.node (.node (.leaf 2680) (.leaf 2667) (.leaf 2626)) (.node (.leaf 2555) (.leaf 2386) (.leaf 2318)) (.node (.leaf 2764) (.leaf 2779) (.leaf 3253)))) (.node (.node (.node (.leaf 3661) (.leaf 3302) (.leaf 3700)) (.node (.leaf 4169) (.leaf 4703) (.leaf 5798)) (.node (.leaf 4494) (.leaf 3789) (.leaf 3406))) (.node (.node (.leaf 2358) (.leaf 2436) (.leaf 2500)) (.node (.leaf 2307) (.leaf 2672) (.leaf 2451)) (.node (.leaf 2860) (.leaf 2370) (.leaf 2374))) (.node (.node (.leaf 3529) (.leaf 3595) (.leaf 4248)) (.node (.leaf 2643) (.leaf 2668) (.leaf 2912)) (.node (.leaf 3304) (.leaf 3476) (.leaf 3654))))) (.node (.node (.node (.node (.leaf 2299) (.leaf 2355) (.leaf 2374)) (.node (.leaf 3197) (.leaf 3282) (.leaf 2595)) (.node (.leaf 3760) (.leaf 3153) (.leaf 3063))) (.node (.node (.leaf 3590) (.leaf 3223) (.leaf 4404)) (.node (.leaf 3191) (.leaf 3110) (.leaf 2909)) (.node (.leaf 4977) (.leaf 4044) (.leaf 4132))) (.node (.node (.leaf 2431) (.leaf 2460) (.leaf 2953)) (.node (.leaf 2725) (.leaf 2626) (.leaf 2779)) (.node (.leaf 2488) (.leaf 2232) (.leaf 2524)))) (.node (.node (.node (.leaf 2557) (.leaf 2284) (.leaf 2463)) (.node (.leaf 2323) (.leaf 2542) (.leaf 3057)) (.node (.leaf 2788) (.leaf 3727) (.leaf 3006))) (.node (.node (.leaf 2802) (.leaf 2443) (.leaf 2483)) (.node (.leaf 2777) (.leaf 2525) (.leaf 2405)) (.node (.leaf 2155) (.leaf 2539) (.leaf 2347))) (.node (.node (.leaf 1923) (.leaf 1933) (.leaf 1886)) (.node (.leaf 1704) (.leaf 1791) (.leaf 1798)) (.node (.leaf 2207) (.leaf 1955) (.leaf 2062)))) (.node (.node (.node (.leaf 2007) (.leaf 1785) (.leaf 1588)) (.node (.leaf 1649) (.leaf 1706) (.leaf 1599)) (.node (.leaf 1964) (.leaf 2100) (.leaf 2423))) (.node (.node (.leaf 1903) (.leaf 2107) (.leaf 1787)) (.node (.leaf 1557) (.leaf 1543) (.leaf 1559)) (.node (.leaf 1645) (.leaf 1635) (.leaf 1811))) (.node (.node (.leaf 1563) (.leaf 1594) (.leaf 1669)) (.node (.leaf 1647) (.leaf 1655) (.leaf 1743)) (.node (.leaf 1661) (.leaf 1975) (.leaf 1633))))) (.node (.node (.node (.node (.leaf 1753) (.leaf 1856) (.leaf 1808)) (.node (.leaf 1921) (.leaf 1711) (.leaf 1647)) (.node (.leaf 1663) (.leaf 1636) (.leaf 1656))) (.node (.node (.leaf 2166) (.leaf 2432) (.leaf 1953)) (.node (.leaf 1607) (.leaf 1985) (.leaf 1801)) (.node (.leaf 1652) (.leaf 1821) (.leaf 1730))) (.node (.node (.leaf 1537) (.leaf 1678) (.leaf 1624)) (.node (.leaf 1697) (.leaf 1652) (.leaf 1963)) (.node (.leaf 1519) (.leaf 1513) (.leaf 1521)))) (.node (.node (.node (.leaf 1825) (.leaf 1635) (.leaf 1781)) (.node (.leaf 1748) (.leaf 1989) (.leaf 1682)) (.node (.leaf 1581) (.leaf 1696) (.leaf 1516))) (.node (.node (.leaf 2703) (.leaf 2564) (.leaf 3246)) (.node (.leaf 2080) (.leaf 1933) (.leaf 2121)) (.node (.leaf 2164) (.leaf 2447) (.leaf 2990))) (.node (.node (.leaf 1493) (.leaf 1549) (.leaf 1553)) (.node (.leaf 2466) (.leaf 2034) (.leaf 2075)) (.node (.leaf 2263) (.leaf 2061) (.leaf 1765)))) (.node (.node (.node (.leaf 2404) (.leaf 2038) (.leaf 2102)) (.node (.leaf 2054) (.leaf 1858) (.leaf 1685)) (.node (.leaf 1753) (.leaf 1722) (.leaf 1791))) (.node (.node (.leaf 1488) (.leaf 1622) (.leaf 1426)) (.node (.leaf 1478) (.leaf 1448) (.leaf 1322)) (.node (.leaf 1634) (.leaf 1431) (.leaf 1531))) (.node (.node (.leaf 1930) (.leaf 1652) (.leaf 2024)) (.node (.leaf 1582) (.leaf 1893) (.leaf 1707)) (.node (.leaf 1800) (.leaf 1538) (.leaf 1665)))))
private def c3_c2_2 : TTree := .node (.node (.node (.node (.node (.leaf 5284) (.leaf 5973) (.leaf 7209)) (.node (.leaf 7348) (.leaf 6916) (.leaf 8535)) (.node (.leaf 5411) (.leaf 5491) (.leaf 5041))) (.node (.node (.leaf 5570) (.leaf 5993) (.leaf 6846)) (.node (.leaf 5699) (.leaf 5381) (.leaf 4402)) (.node (.leaf 3983) (.leaf 4151) (.leaf 4312))) (.node (.node (.leaf 4266) (.leaf 4115) (.leaf 5346)) (.node (.leaf 4376) (.leaf 3804) (.leaf 4079)) (.node (.leaf 4039) (.leaf 4403) (.leaf 4569)))) (.node (.node (.node (.leaf 3199) (.leaf 3065) (.leaf 3101)) (.node (.leaf 3010) (.leaf 2901) (.leaf 3042)) (.node (.leaf 3005) (.leaf 3643) (.leaf 3064))) (.node (.node (.leaf 3685) (.leaf 3261) (.leaf 3293)) (.node (.leaf 3441) (.leaf 3344) (.leaf 3289)) (.node (.leaf 3004) (.leaf 3170) (.leaf 3398))) (.node (.node (.leaf 4629) (.leaf 4216) (.leaf 3886)) (.node (.leaf 4269) (.leaf 3650) (.leaf 3669)) (.node (.leaf 4307) (.leaf 3331) (.leaf 3570)))) (.node (.node (.node (.leaf 5139) (.leaf 5424) (.leaf 4824)) (.node (.leaf 4272) (.leaf 4159) (.leaf 3628)) (.node (.leaf 4471) (.leaf 4518) (.leaf 4070))) (.node (.node (.leaf 5503) (.leaf 6771) (.leaf 5010)) (.node (.leaf 4745) (.leaf 4300) (.leaf 5562)) (.node (.leaf 5077) (.leaf 4541) (.leaf 4200))) (.node (.node (.leaf 4002) (.leaf 4061) (.leaf 4306)) (.node (.leaf 4087) (.leaf 4258) (.leaf 4903)) (.node (.leaf 3754) (.leaf 3793) (.leaf 3808))))) (.node (.node (.node (.node (.leaf 6900) (.leaf 6724) (.leaf 7215)) (.node (.leaf 7253) (.leaf 7039) (.leaf 8452)) (.node (.leaf 7487) (.leaf 7750) (.leaf 7334))) (.node (.node (.leaf 7483) (.leaf 7331) (.leaf 8760)) (.node (.leaf 7232) (.leaf 6828) (.leaf 6958)) (.node (.leaf 6428) (.leaf 6055) (.leaf 6366))) (.node (.node (.leaf 6613) (.leaf 7807) (.leaf 8783)) (.node (.leaf 9309) (.leaf 8341) (.leaf 10901)) (.node (.leaf 7361) (.leaf 7174) (.leaf 6720)))) (.node (.node (.node (.leaf 8761) (.leaf 7297) (.leaf 7421)) (.node (.leaf 7208) (.leaf 7544) (.leaf 7584)) (.node (.leaf 7468) (.leaf 7083) (.leaf 7989))) (.node (.node (.leaf 8894) (.leaf 8968) (.leaf 7936)) (.node (.leaf 9516) (.leaf 10498) (.leaf 10671)) (.node (.leaf 10468) (.leaf 10343) (.leaf 12141))) (.node (.node (.leaf 17425) (.leaf 13242) (.leaf 14235)) (.node (.leaf 11471) (.leaf 10369) (.leaf 13428)) (.node (.leaf 10702) (.leaf 11978) (.leaf 11221)))) (.node (.node (.node (.leaf 11391) (.leaf 12023) (.leaf 10397)) (.node (.leaf 10626) (.leaf 13536) (.leaf 10768)) (.node (.leaf 11152) (.leaf 9318) (.leaf 10204))) (.node (.node (.leaf 12980) (.leaf 14502) (.leaf 14538)) (.node (.leaf 19990) (.leaf 14285) (.leaf 16205)) (.node (.leaf 18795) (.leaf 23461) (.leaf 19372))) (.node (.node (.leaf 14904) (.leaf 13981) (.leaf 11323)) (.node (.leaf 10180) (.leaf 9896) (.leaf 10131)) (.node (.leaf 17585) (.leaf 13996) (.leaf 14453))))) (.node (.node (.node (.node (.leaf 9939) (.leaf 10864) (.leaf 10299)) (.node (.leaf 9725) (.leaf 9810) (.leaf 11982)) (.node (.leaf 9935) (.leaf 10596) (.leaf 8907))) (.node (.node (.leaf 14810) (.leaf 13319) (.leaf 15214)) (.node (.leaf 16016) (.leaf 19692) (.leaf 14090)) (.node (.leaf 20080) (.leaf 18373) (.leaf 26286))) (.node (.node (.leaf 11494) (.leaf 14774) (.leaf 13621)) (.node (.leaf 10426) (.leaf 10641) (.leaf 10276)) (.node (.leaf 14760) (.leaf 18686) (.leaf 15214)))) (.node (.node (.node (.leaf 4702) (.leaf 4639) (.leaf 4498)) (.node (.leaf 6010) (.leaf 5264) (.leaf 5834)) (.node (.leaf 5101) (.leaf 5232) (.leaf 4812))) (.node (.node (.leaf 8162) (.leaf 6035) (.leaf 6552)) (.node (.leaf 10072) (.leaf 7853) (.leaf 7456)) (.node (.leaf 5800) (.leaf 6308) (.leaf 6099))) (.node (.node (.leaf 7738) (.leaf 6857) (.leaf 6804)) (.node (.leaf 5685) (.leaf 7309) (.leaf 6227)) (.node (.leaf 6328) (.leaf 6308) (.leaf 6153)))) (.node (.node (.node (.leaf 6854) (.leaf 7217) (.leaf 7778)) (.node (.leaf 9899) (.leaf 9031) (.leaf 8378)) (.node (.leaf 11030) (.leaf 8954) (.leaf 8653))) (.node (.node (.leaf 18802) (.leaf 25641) (.leaf 19810)) (.node (.leaf 13799) (.leaf 14112) (.leaf 12743)) (.node (.leaf 14570) (.leaf 16228) (.leaf 20657))) (.node (.node (.leaf 26303) (.leaf 20635) (.leaf 18103)) (.node (.leaf 12049) (.leaf 9920) (.leaf 12490)) (.node (.leaf 14219) (.leaf 25308) (.leaf 20033)))))

private def c3_c1 : TTree := .node c3_c1_0 c3_c1_1 c3_c1_2
private def c3_c2 : TTree := .node c3_c2_0 c3_c2_1 c3_c2_2
private def c3Table : TTable := (c3_c1, c3_c2)

private def base3_5 : TTable := c3Table.collapse 5
private def base3_4 : TTable := base3_5.collapse 4
private def base3_3 : TTable := base3_4.collapse 3
private def base3_2 : TTable := base3_3.collapse 2
private def base3_1 : TTable := base3_2.collapse 1
private def base3_0 : TTable := base3_1.collapse 0

private def dp3_0 : TTable := (.leaf 769, .leaf 1322)
private def dp3_1 : TTable := (.node (.leaf 2271) (.leaf 1690) (.leaf 769), .node (.leaf 3901) (.leaf 1322) (.leaf 2901))
private def dp3_2 : TTable := (.node (.node (.leaf 2653) (.leaf 3634) (.leaf 2271)) (.node (.leaf 1690) (.leaf 2619) (.leaf 3526)) (.node (.leaf 898) (.leaf 1231) (.leaf 769)), .node (.node (.leaf 4558) (.leaf 3901) (.leaf 6240)) (.node (.leaf 2116) (.leaf 1543) (.leaf 1322)) (.node (.leaf 2901) (.leaf 6055) (.leaf 4498)))
private def dp3_3 : TTable := (.node (.node (.node (.leaf 2928) (.leaf 3834) (.leaf 2653)) (.node (.leaf 5209) (.leaf 3963) (.leaf 3634)) (.node (.leaf 2567) (.leaf 2602) (.leaf 2271))) (.node (.node (.leaf 2215) (.leaf 2113) (.leaf 1690)) (.node (.leaf 5186) (.leaf 3992) (.leaf 2619)) (.node (.leaf 4125) (.leaf 3526) (.leaf 5427))) (.node (.node (.leaf 1299) (.leaf 898) (.leaf 992)) (.node (.leaf 1231) (.leaf 1766) (.leaf 1343)) (.node (.leaf 869) (.leaf 881) (.leaf 769))), .node (.node (.node (.leaf 5029) (.leaf 4558) (.leaf 6584)) (.node (.leaf 4469) (.leaf 4410) (.leaf 3901)) (.node (.leaf 8946) (.leaf 6240) (.leaf 6806))) (.node (.node (.leaf 3033) (.leaf 2116) (.leaf 2307)) (.node (.leaf 2232) (.leaf 1704) (.leaf 1543)) (.node (.leaf 1513) (.leaf 1493) (.leaf 1322))) (.node (.node (.leaf 3804) (.leaf 2901) (.leaf 3628)) (.node (.leaf 6055) (.leaf 7083) (.leaf 9318)) (.node (.leaf 8907) (.leaf 4498) (.leaf 6854))))
private def dp3_4 : TTable := (.node (.node (.node (.node (.leaf 3705) (.leaf 3926) (.leaf 2928)) (.node (.leaf 3950) (.leaf 3834) (.leaf 4997)) (.node (.leaf 2653) (.leaf 2730) (.leaf 2687))) (.node (.node (.leaf 5671) (.leaf 7593) (.leaf 5209)) (.node (.leaf 3963) (.leaf 5671) (.leaf 4539)) (.node (.leaf 3634) (.leaf 3981) (.leaf 3977))) (.node (.node (.leaf 3321) (.leaf 2606) (.leaf 2570)) (.node (.leaf 2816) (.leaf 2602) (.leaf 2763)) (.node (.leaf 2271) (.leaf 2895) (.leaf 2643)))) (.node (.node (.node (.leaf 2936) (.leaf 2215) (.leaf 2319)) (.node (.leaf 2113) (.leaf 2186) (.leaf 2445)) (.node (.leaf 1750) (.leaf 1690) (.leaf 1940))) (.node (.node (.leaf 5186) (.leaf 5984) (.leaf 7757)) (.node (.leaf 3992) (.leaf 5777) (.leaf 7422)) (.node (.leaf 3377) (.leaf 2619) (.leaf 3311))) (.node (.node (.leaf 4125) (.leaf 6039) (.leaf 4622)) (.node (.leaf 3526) (.leaf 3916) (.leaf 3851)) (.node (.leaf 7559) (.leaf 5427) (.leaf 5770)))) (.node (.node (.node (.leaf 1338) (.leaf 1299) (.leaf 1693)) (.node (.leaf 924) (.leaf 910) (.leaf 898)) (.node (.leaf 1255) (.leaf 1330) (.leaf 992))) (.node (.node (.leaf 1231) (.leaf 1349) (.leaf 1348)) (.node (.leaf 1766) (.leaf 1923) (.leaf 2574)) (.node (.leaf 1343) (.leaf 1922) (.leaf 1538))) (.node (.node (.leaf 883) (.leaf 870) (.leaf 1125)) (.node (.leaf 936) (.leaf 952) (.leaf 881)) (.node (.leaf 769) (.leaf 981) (.leaf 896)))), .node (.node (.node (.node (.leaf 6362) (.leaf 5029) (.leaf 6742)) (.node (.leaf 4689) (.leaf 4558) (.leaf 4615)) (.node (.leaf 6783) (.leaf 8581) (.leaf 6584))) (.node (.node (.leaf 4469) (.leaf 4837) (.leaf 4745)) (.node (.leaf 5705) (.leaf 4415) (.leaf 4477)) (.node (.leaf 4972) (.leaf 3901) (.leaf 4539))) (.node (.node (.leaf 9739) (.leaf 8946) (.leaf 13039)) (.node (.leaf 6837) (.leaf 6240) (.leaf 6830)) (.node (.leaf 6806) (.leaf 7794) (.leaf 9738)))) (.node (.node (.node (.leaf 3303) (.leaf 3033) (.leaf 4422)) (.node (.leaf 2116) (.leaf 2316) (.leaf 2318)) (.node (.leaf 3302) (.leaf 2307) (.leaf 2643))) (.node (.node (.leaf 2299) (.leaf 2909) (.leaf 2232)) (.node (.leaf 2284) (.leaf 2155) (.leaf 1704)) (.node (.leaf 1588) (.leaf 1543) (.leaf 1563))) (.node (.node (.leaf 1636) (.leaf 1607) (.leaf 1513)) (.node (.leaf 1516) (.leaf 1933) (.leaf 1495)) (.node (.leaf 1685) (.leaf 1322) (.leaf 1538)))) (.node (.node (.node (.leaf 5041) (.leaf 3983) (.leaf 3804)) (.node (.leaf 2901) (.leaf 3004) (.leaf 3331)) (.node (.leaf 3628) (.leaf 4200) (.leaf 3754))) (.node (.node (.leaf 6724) (.leaf 6055) (.leaf 6613)) (.node (.leaf 7083) (.leaf 7936) (.leaf 10369)) (.node (.leaf 9318) (.leaf 12980) (.leaf 9908))) (.node (.node (.leaf 8907) (.leaf 13319) (.leaf 10276)) (.node (.leaf 4498) (.leaf 5800) (.leaf 5685)) (.node (.leaf 6854) (.leaf 12743) (.leaf 9920)))))
private def dp3_5 : TTable := (.node (.node (.node (.node (.node (.leaf 4133) (.leaf 4199) (.leaf 3705)) (.node (.leaf 3926) (.leaf 4790) (.leaf 3991)) (.node (.leaf 2933) (.leaf 3241) (.leaf 3359))) (.node (.node (.leaf 3950) (.leaf 5262) (.leaf 4459)) (.node (.leaf 4511) (.leaf 4176) (.leaf 3834)) (.node (.leaf 5537) (.leaf 6946) (.leaf 4997))) (.node (.node (.leaf 2653) (.leaf 3076) (.leaf 2812)) (.node (.leaf 2730) (.leaf 3376) (.leaf 2749)) (.node (.leaf 2833) (.leaf 2687) (.leaf 2808)))) (.node (.node (.node (.leaf 5671) (.leaf 6540) (.leaf 8144)) (.node (.leaf 9613) (.leaf 7892) (.leaf 7593)) (.node (.leaf 5844) (.leaf 5209) (.leaf 5801))) (.node (.node (.leaf 3963) (.leaf 4051) (.leaf 4070)) (.node (.leaf 5671) (.leaf 5850) (.leaf 7161)) (.node (.leaf 4539) (.leaf 6060) (.leaf 5674))) (.node (.node (.leaf 3634) (.leaf 3984) (.leaf 4374)) (.node (.leaf 3981) (.leaf 4509) (.leaf 4747)) (.node (.leaf 4177) (.leaf 3981) (.leaf 5323)))) (.node (.node (.node (.leaf 3321) (.leaf 4405) (.leaf 3718)) (.node (.leaf 2812) (.leaf 2606) (.leaf 2893)) (.node (.leaf 3499) (.leaf 2572) (.leaf 3035))) (.node (.node (.leaf 3013) (.leaf 2816) (.leaf 2834)) (.node (.leaf 2839) (.leaf 2645) (.leaf 2602)) (.node (.leaf 3356) (.leaf 2838) (.leaf 2763))) (.node (.node (.leaf 2271) (.leaf 2450) (.leaf 2459)) (.node (.leaf 3501) (.leaf 2958) (.leaf 2895)) (.node (.leaf 2722) (.leaf 2840) (.leaf 2643))))) (.node (.node (.node (.node (.leaf 3077) (.leaf 2936) (.leaf 4027)) (.node (.leaf 2396) (.leaf 2352) (.leaf 2215)) (.node (.leaf 2568) (.leaf 3243) (.leaf 2322))) (.node (.node (.leaf 2809) (.leaf 2370) (.leaf 2113)) (.node (.leaf 2330) (.leaf 2186) (.leaf 2379)) (.node (.leaf 2504) (.leaf 2921) (.leaf 2448))) (.node (.node (.leaf 1899) (.leaf 1750) (.leaf 1915)) (.node (.leaf 1690) (.leaf 1785) (.leaf 1750)) (.node (.leaf 2126) (.leaf 2263) (.leaf 1940)))) (.node (.node (.node (.leaf 5788) (.leaf 5186) (.leaf 5663)) (.node (.leaf 6694) (.leaf 8596) (.leaf 5984)) (.node (.leaf 8206) (.leaf 7761) (.leaf 10700))) (.node (.node (.leaf 3992) (.leaf 5039) (.leaf 4879)) (.node (.leaf 10543) (.leaf 8281) (.leaf 5788)) (.node (.leaf 7422) (.leaf 10950) (.leaf 8485))) (.node (.node (.leaf 3514) (.leaf 3377) (.leaf 4344)) (.node (.leaf 3065) (.leaf 2619) (.leaf 2802)) (.node (.leaf 3311) (.leaf 3962) (.leaf 3583)))) (.node (.node (.node (.leaf 4250) (.leaf 4125) (.leaf 4198)) (.node (.leaf 7712) (.leaf 6233) (.leaf 6039)) (.node (.leaf 5541) (.leaf 4622) (.leaf 6024))) (.node (.node (.leaf 4269) (.leaf 3526) (.leaf 3976)) (.node (.leaf 4099) (.leaf 3916) (.leaf 4271)) (.node (.leaf 4865) (.leaf 3851) (.leaf 3913))) (.node (.node (.leaf 7572) (.leaf 10946) (.leaf 8319)) (.node (.leaf 6189) (.leaf 6055) (.leaf 5427)) (.node (.leaf 5774) (.leaf 6595) (.leaf 8156))))) (.node (.node (.node (.node (.leaf 1338) (.leaf 1782) (.leaf 1510)) (.node (.leaf 1414) (.leaf 1299) (.leaf 1528)) (.node (.leaf 1693) (.leaf 1876) (.leaf 2354))) (.node (.node (.leaf 924) (.leaf 1143) (.leaf 931)) (.node (.leaf 910) (.leaf 950) (.leaf 959)) (.node (.leaf 898) (.leaf 1040) (.leaf 952))) (.node (.node (.leaf 1422) (.leaf 1255) (.leaf 1400)) (.node (.leaf 1352) (.leaf 1330) (.leaf 1623)) (.node (.leaf 993) (.leaf 1097) (.leaf 1137)))) (.node (.node (.node (.leaf 1231) (.leaf 1350) (.leaf 1482)) (.node (.leaf 1529) (.leaf 1609) (.leaf 1349)) (.node (.leaf 1805) (.leaf 1416) (.leaf 1349))) (.node (.node (.leaf 1981) (.leaf 1766) (.leaf 1967)) (.node (.leaf 2761) (.leaf 1923) (.leaf 2217)) (.node (.leaf 3260) (.leaf 2675) (.leaf 2574))) (.node (.node (.leaf 1373) (.leaf 1379) (.leaf 1343)) (.node (.leaf 2427) (.leaf 1922) (.leaf 1982)) (.node (.leaf 1538) (.leaf 2054) (.leaf 1923)))) (.node (.node (.node (.leaf 951) (.leaf 883) (.leaf 979)) (.node (.leaf 870) (.leaf 1028) (.leaf 1184)) (.node (.leaf 1125) (.leaf 1493) (.leaf 1260))) (.node (.node (.leaf 1137) (.leaf 961) (.leaf 936)) (.node (.leaf 958) (.leaf 1020) (.leaf 952)) (.node (.leaf 961) (.leaf 895) (.leaf 881))) (.node (.node (.leaf 830) (.leaf 833) (.leaf 769)) (.node (.leaf 981) (.leaf 1186) (.leaf 1002)) (.node (.leaf 922) (.leaf 962) (.leaf 896))))), .node (.node (.node (.node (.node (.leaf 7098) (.leaf 6362) (.leaf 7211)) (.node (.leaf 5565) (.leaf 5038) (.leaf 5770)) (.node (.leaf 6742) (.leaf 6855) (.leaf 8225))) (.node (.node (.leaf 5797) (.leaf 4689) (.leaf 4721)) (.node (.leaf 4558) (.leaf 4830) (.leaf 5282)) (.node (.leaf 4615) (.leaf 4865) (.leaf 4822))) (.node (.node (.leaf 6783) (.leaf 7658) (.leaf 9037)) (.node (.leaf 11928) (.leaf 9508) (.leaf 8581)) (.node (.leaf 7747) (.leaf 6584) (.leaf 7173)))) (.node (.node (.node (.leaf 4543) (.leaf 4876) (.leaf 4469)) (.node (.leaf 5174) (.leaf 4868) (.leaf 4837)) (.node (.leaf 4875) (.leaf 5765) (.leaf 4745))) (.node (.node (.leaf 5705) (.leaf 6385) (.leaf 7567)) (.node (.leaf 4417) (.leaf 6010) (.leaf 5213)) (.node (.leaf 4830) (.leaf 4968) (.leaf 4477))) (.node (.node (.leaf 5080) (.leaf 6012) (.leaf 4972)) (.node (.leaf 3901) (.leaf 4223) (.leaf 4207)) (.node (.leaf 4877) (.leaf 4675) (.leaf 4539)))) (.node (.node (.node (.leaf 9739) (.leaf 13985) (.leaf 11230)) (.node (.leaf 8946) (.leaf 10037) (.leaf 9963)) (.node (.leaf 16509) (.leaf 13039) (.leaf 13552))) (.node (.node (.leaf 7744) (.leaf 6837) (.leaf 8152)) (.node (.leaf 6240) (.leaf 7512) (.leaf 6843)) (.node (.leaf 6838) (.leaf 7174) (.leaf 9142))) (.node (.node (.leaf 6806) (.leaf 6990) (.leaf 6956)) (.node (.leaf 10407) (.leaf 7794) (.leaf 9745)) (.node (.leaf 9738) (.leaf 12297) (.leaf 10046))))) (.node (.node (.node (.node (.leaf 3303) (.leaf 4743) (.leaf 3808)) (.node (.leaf 3403) (.leaf 3378) (.leaf 3033)) (.node (.leaf 4595) (.leaf 5598) (.leaf 4422))) (.node (.node (.leaf 2116) (.leaf 2547) (.leaf 2320)) (.node (.leaf 2432) (.leaf 3100) (.leaf 2318)) (.node (.leaf 2626) (.leaf 2318) (.leaf 2764))) (.node (.node (.leaf 3302) (.leaf 4169) (.leaf 3406)) (.node (.leaf 2358) (.leaf 2307) (.leaf 2370)) (.node (.leaf 3529) (.leaf 2643) (.leaf 3304)))) (.node (.node (.node (.leaf 2299) (.leaf 2595) (.leaf 3063)) (.node (.leaf 3223) (.leaf 2909) (.leaf 4044)) (.node (.leaf 2431) (.leaf 2626) (.leaf 2232))) (.node (.node (.leaf 2284) (.leaf 2323) (.leaf 2788)) (.node (.leaf 2443) (.leaf 2405) (.leaf 2155)) (.node (.leaf 1886) (.leaf 1707) (.leaf 1955))) (.node (.node (.leaf 1588) (.leaf 1599) (.leaf 1964)) (.node (.leaf 1787) (.leaf 1543) (.leaf 1635)) (.node (.leaf 1563) (.leaf 1647) (.leaf 1633)))) (.node (.node (.node (.leaf 1753) (.leaf 1647) (.leaf 1636)) (.node (.leaf 1953) (.leaf 1607) (.leaf 1652)) (.node (.leaf 1537) (.leaf 1652) (.leaf 1513))) (.node (.node (.leaf 1635) (.leaf 1682) (.leaf 1516)) (.node (.leaf 2564) (.leaf 1933) (.leaf 2164)) (.node (.leaf 1495) (.leaf 2034) (.leaf 1765))) (.node (.node (.leaf 2038) (.leaf 1685) (.leaf 1722)) (.node (.leaf 1426) (.leaf 1322) (.leaf 1431)) (.node (.leaf 1653) (.leaf 1584) (.leaf 1538))))) (.node (.node (.node (.node (.leaf 5284) (.leaf 6916) (.leaf 5041)) (.node (.leaf 5570) (.leaf 4410) (.leaf 3988)) (.node (.leaf 4115) (.leaf 3804) (.leaf 4039))) (.node (.node (.leaf 3065) (.leaf 2901) (.leaf 3005)) (.node (.leaf 3261) (.leaf 3289) (.leaf 3004)) (.node (.leaf 3886) (.leaf 3650) (.leaf 3331))) (.node (.node (.leaf 4824) (.leaf 3628) (.leaf 4070)) (.node (.leaf 5017) (.leaf 4300) (.leaf 4205)) (.node (.leaf 4002) (.leaf 4087) (.leaf 3754)))) (.node (.node (.node (.leaf 6724) (.leaf 7039) (.leaf 7334)) (.node (.leaf 7331) (.leaf 6828) (.leaf 6055)) (.node (.leaf 6613) (.leaf 8354) (.leaf 6720))) (.node (.node (.leaf 7297) (.leaf 7208) (.leaf 7083)) (.node (.leaf 7936) (.leaf 9516) (.leaf 10343)) (.node (.leaf 13242) (.leaf 10369) (.leaf 10702))) (.node (.node (.leaf 10397) (.leaf 10626) (.leaf 9318)) (.node (.leaf 13002) (.leaf 14285) (.leaf 18795)) (.node (.leaf 11323) (.leaf 9915) (.leaf 14004)))) (.node (.node (.node (.leaf 9939) (.leaf 9725) (.leaf 8907)) (.node (.leaf 13327) (.leaf 14090) (.leaf 18373)) (.node (.leaf 11494) (.leaf 10276) (.leaf 14760))) (.node (.node (.leaf 4498) (.leaf 5264) (.leaf 4812)) (.node (.leaf 6035) (.leaf 7460) (.leaf 5800)) (.node (.leaf 6804) (.leaf 5685) (.leaf 6153))) (.node (.node (.leaf 6854) (.leaf 8378) (.leaf 8653)) (.node (.leaf 18802) (.leaf 12743) (.leaf 14570)) (.node (.leaf 18103) (.leaf 9939) (.leaf 14219))))))

private def dp3 : ℕ → TTable
  | 0 => dp3_0
  | 1 => dp3_1
  | 2 => dp3_2
  | 3 => dp3_3
  | 4 => dp3_4
  | _ => dp3_5

private def rootPred3 (r v : ℕ) : Bool :=
  decide (10000 * v ≤ stepSum3 w3Cert 5 dp3_5 r)

private theorem w3Cert_bounds :
    ∀ a ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
      w3Cert a ^ 50 * (2 ^ a) ^ 39 ≤ 10000 ^ 50 * 3 ^ 39 := by decide

private theorem c3Table_range :
    c3Table.allNonMult3 (fun _ v => decide (769 ≤ v ∧ v ≤ 26303)) 6 = true := by decide

private theorem dp3_0_ok :
    dp3_0.allNonMult3 (fun r v => decide (v ≤ base3_0.get 0 r)) 0 = true := by decide

private theorem dp3_1_ok :
    dp3_1.allNonMult3 (fun r v => decide (v ≤ base3_1.get 1 r ∨ 10000 * v ≤ stepSum3 w3Cert 0 dp3_0 r)) 1 = true := by decide

private theorem dp3_2_ok :
    dp3_2.allNonMult3 (fun r v => decide (v ≤ base3_2.get 2 r ∨ 10000 * v ≤ stepSum3 w3Cert 1 dp3_1 r)) 2 = true := by decide

private theorem dp3_3_ok :
    dp3_3.allNonMult3 (fun r v => decide (v ≤ base3_3.get 3 r ∨ 10000 * v ≤ stepSum3 w3Cert 2 dp3_2 r)) 3 = true := by decide

private theorem dp3_4_ok :
    dp3_4.allNonMult3 (fun r v => decide (v ≤ base3_4.get 4 r ∨ 10000 * v ≤ stepSum3 w3Cert 3 dp3_3 r)) 4 = true := by decide

private theorem dp3_5_ok :
    dp3_5.allNonMult3 (fun r v => decide (v ≤ base3_5.get 5 r ∨ 10000 * v ≤ stepSum3 w3Cert 4 dp3_4 r)) 5 = true := by decide

private theorem c3_root_10 : c3_c1_0.allLeaves rootPred3 5 1 9 = true := by decide
private theorem c3_root_11 : c3_c1_1.allLeaves rootPred3 5 4 9 = true := by decide
private theorem c3_root_12 : c3_c1_2.allLeaves rootPred3 5 7 9 = true := by decide
private theorem c3_root_20 : c3_c2_0.allLeaves rootPred3 5 2 9 = true := by decide
private theorem c3_root_21 : c3_c2_1.allLeaves rootPred3 5 5 9 = true := by decide
private theorem c3_root_22 : c3_c2_2.allLeaves rootPred3 5 8 9 = true := by decide

private theorem c3Table_dp_root_ok :
    c3Table.allNonMult3 rootPred3 6 = true := by
  simp [c3Table, TTable.allNonMult3, c3_c1, c3_c2, TTree.allLeaves,
    c3_root_10, c3_root_11, c3_root_12, c3_root_20, c3_root_21, c3_root_22]

private theorem c3Table_wf : c3Table.WF 6 :=
  c3Table.allNonMult3_wf _ 6 c3Table_range

private theorem base3_le_c3 :
    (∀ r, base3_5.get 5 r ≤ c3Table.get 6 r) ∧
    (∀ r, base3_4.get 4 r ≤ c3Table.get 6 r) ∧
    (∀ r, base3_3.get 3 r ≤ c3Table.get 6 r) ∧
    (∀ r, base3_2.get 2 r ≤ c3Table.get 6 r) ∧
    (∀ r, base3_1.get 1 r ≤ c3Table.get 6 r) ∧
    (∀ r, base3_0.get 0 r ≤ c3Table.get 6 r) := by
  have hwf5 : base3_5.WF 5 := c3Table.collapse_wf 5 c3Table_wf
  have hwf4 : base3_4.WF 4 := base3_5.collapse_wf 4 hwf5
  have hwf3 : base3_3.WF 3 := base3_4.collapse_wf 3 hwf4
  have hwf2 : base3_2.WF 2 := base3_3.collapse_wf 2 hwf3
  have hwf1 : base3_1.WF 1 := base3_2.collapse_wf 1 hwf2
  have h5 : ∀ r, base3_5.get 5 r ≤ c3Table.get 6 r := fun r => c3Table.collapse_le 5 c3Table_wf r
  have h4 : ∀ r, base3_4.get 4 r ≤ c3Table.get 6 r := fun r =>
    le_trans (base3_5.collapse_le 4 hwf5 r) (h5 r)
  have h3 : ∀ r, base3_3.get 3 r ≤ c3Table.get 6 r := fun r =>
    le_trans (base3_4.collapse_le 3 hwf4 r) (h4 r)
  have h2 : ∀ r, base3_2.get 2 r ≤ c3Table.get 6 r := fun r =>
    le_trans (base3_3.collapse_le 2 hwf3 r) (h3 r)
  have h1 : ∀ r, base3_1.get 1 r ≤ c3Table.get 6 r := fun r =>
    le_trans (base3_2.collapse_le 1 hwf2 r) (h2 r)
  have h0 : ∀ r, base3_0.get 0 r ≤ c3Table.get 6 r := fun r =>
    le_trans (base3_1.collapse_le 0 hwf1 r) (h1 r)
  exact ⟨h5, h4, h3, h2, h1, h0⟩

private theorem dp3_cert_verified :
    (∀ a, 1 ≤ a → a ≤ 16 → w3Cert a ^ 50 * (2 ^ a) ^ 39 ≤ 10000 ^ 50 * 3 ^ 39) ∧
    (∀ r, r % 3 ≠ 0 → 769 ≤ c3Table.get 6 r ∧ c3Table.get 6 r ≤ 26303) ∧
    (∀ r, r % 3 ≠ 0 → (dp3 0).get 0 r ≤ c3Table.get 6 r) ∧
    (∀ d, d + 1 ≤ 5 → ∀ r, r % 3 ≠ 0 →
      (dp3 (d + 1)).get (d + 1) r ≤ c3Table.get 6 r ∨
      10000 * (dp3 (d + 1)).get (d + 1) r ≤ stepSum3 w3Cert d (dp3 d) r) ∧
    (∀ r, r % 3 ≠ 0 → 10000 * c3Table.get 6 r ≤ stepSum3 w3Cert 5 (dp3 5) r) := by
  have hw : ∀ a, 1 ≤ a → a ≤ 16 → w3Cert a ^ 50 * (2 ^ a) ^ 39 ≤ 10000 ^ 50 * 3 ^ 39 := by
    intro a ha1 ha16
    apply w3Cert_bounds a
    interval_cases a <;> decide
  have hc_rng : ∀ r, r % 3 ≠ 0 → 769 ≤ c3Table.get 6 r ∧ c3Table.get 6 r ≤ 26303 := by
    intro r hr3
    rw [← c3Table.get_mod 6 r]
    have hlt : r % 3 ^ 7 < 3 ^ 7 := Nat.mod_lt r (by decide)
    have hm3 : (r % 3 ^ 7) % 3 ≠ 0 := by
      have : (r % 3 ^ 7) % 3 = r % 3 := by
        show (r % (3 * 3 ^ 6)) % 3 = r % 3
        exact Nat.mod_mul_right_mod r 3 (3 ^ 6)
      omega
    have h := c3Table.allNonMult3_spec _ 6 c3Table_range (r % 3 ^ 7) hlt hm3
    exact of_decide_eq_true h
  have hdp0 : ∀ r, r % 3 ≠ 0 → (dp3 0).get 0 r ≤ c3Table.get 6 r := by
    intro r hr3
    have hlt : r % 3 ^ 1 < 3 ^ 1 := Nat.mod_lt r (by decide)
    have hm3 : (r % 3 ^ 1) % 3 ≠ 0 := by simpa using hr3
    have h := of_decide_eq_true (dp3_0.allNonMult3_spec _ 0 dp3_0_ok (r % 3 ^ 1) hlt hm3)
    rw [show dp3 0 = dp3_0 from rfl, ← dp3_0.get_mod 0 r]
    calc
      dp3_0.get 0 (r % 3 ^ 1) ≤ base3_0.get 0 (r % 3 ^ 1) := h
      _ = base3_0.get 0 r := base3_0.get_mod 0 r
      _ ≤ c3Table.get 6 r := base3_le_c3.2.2.2.2.2 r
  have hdp_step : ∀ d, d + 1 ≤ 5 → ∀ r, r % 3 ≠ 0 →
      (dp3 (d + 1)).get (d + 1) r ≤ c3Table.get 6 r ∨
      10000 * (dp3 (d + 1)).get (d + 1) r ≤ stepSum3 w3Cert d (dp3 d) r := by
    intro d hd r hr3
    have hstep_helper : ∀ (cur base prev : TTable),
        (∀ u, base.get (d + 1) u ≤ c3Table.get 6 u) →
        cur.allNonMult3
          (fun m v => decide (v ≤ base.get (d + 1) m ∨ 10000 * v ≤ stepSum3 w3Cert d prev m))
          (d + 1) = true →
        cur.get (d + 1) r ≤ c3Table.get 6 r ∨
        10000 * cur.get (d + 1) r ≤ stepSum3 w3Cert d prev r := by
      intro cur base prev hbase hok
      have hlt : r % 3 ^ (d + 2) < 3 ^ (d + 2) := Nat.mod_lt r (by positivity)
      have hm3 : (r % 3 ^ (d + 2)) % 3 ≠ 0 := by
        have : (r % 3 ^ (d + 2)) % 3 = r % 3 := by
          rw [pow_succ']
          exact Nat.mod_mul_right_mod r 3 (3 ^ (d + 1))
        omega
      have h := of_decide_eq_true (cur.allNonMult3_spec _ (d + 1) hok (r % 3 ^ (d + 2)) hlt hm3)
      rw [← cur.get_mod (d + 1) r, stepSum3_mod_eq w3Cert d prev hr3]
      rcases h with hb | hs
      · left
        exact le_trans hb (by rw [base.get_mod (d + 1) r]; exact hbase r)
      · right
        exact hs
    have hd4 : d ≤ 4 := by omega
    interval_cases d
    · exact hstep_helper dp3_1 base3_1 dp3_0 base3_le_c3.2.2.2.2.1 dp3_1_ok
    · exact hstep_helper dp3_2 base3_2 dp3_1 base3_le_c3.2.2.2.1 dp3_2_ok
    · exact hstep_helper dp3_3 base3_3 dp3_2 base3_le_c3.2.2.1 dp3_3_ok
    · exact hstep_helper dp3_4 base3_4 dp3_3 base3_le_c3.2.1 dp3_4_ok
    · exact hstep_helper dp3_5 base3_5 dp3_4 base3_le_c3.1 dp3_5_ok
  have hroot : ∀ r, r % 3 ≠ 0 → 10000 * c3Table.get 6 r ≤ stepSum3 w3Cert 5 (dp3 5) r := by
    intro r hr3
    have hlt : r % 3 ^ 7 < 3 ^ 7 := Nat.mod_lt r (by decide)
    have hm3 : (r % 3 ^ 7) % 3 ≠ 0 := by
      have : (r % 3 ^ 7) % 3 = r % 3 := by
        show (r % (3 * 3 ^ 6)) % 3 = r % 3
        exact Nat.mod_mul_right_mod r 3 (3 ^ 6)
      omega
    have h := of_decide_eq_true (c3Table.allNonMult3_spec rootPred3 6 c3Table_dp_root_ok (r % 3 ^ 7) hlt hm3)
    rw [← c3Table.get_mod 6 r, show dp3 5 = dp3_5 from rfl, stepSum3_mod_eq w3Cert 5 dp3_5 hr3]
    exact h
  exact ⟨hw, hc_rng, hdp0, hdp_step, hroot⟩

end TernaryTreeDP

/-! ## Section 3: Pillar 1 Main Theorems — `N^{39/50}`, `N^{77/100}`, and `N^{3/4}` Lower Bounds -/

section Pillar1Main

/-- Explicit positive tree constant from the `k = 7` (`mod 2187`) DP certificate for `α = 39 / 50`. -/
noncomputable def cTree78 : ℝ :=
  (769 : ℝ) / ((26303 : ℝ) * ((((2 ^ 16 : ℕ) : ℝ) / 3) ^ 6) ^ ((39 : ℝ) / 50))

private theorem cTree78_pos : 0 < cTree78 := by
  unfold cTree78
  positivity

/-- Uniform backward-tree lower bound with exponent `α = 39 / 50 = 0.78`:
for EVERY odd `u ≥ 5` with `3 ∤ u` and `SyrReachesOne u`, and EVERY `x ≥ u`,
`backTreeCount u x ≥ cTree78 * (x / u)^(39 / 50)`. -/
theorem collatz_reaches_one_odd_tree_lower_bound_78 :
    0 < cTree78 ∧
    ∀ u x : ℕ, u % 2 = 1 → 5 ≤ u → u % 3 ≠ 0 → SyrReachesOne u → u ≤ x →
      cTree78 * ((x : ℝ) / (u : ℝ)) ^ ((39 : ℝ) / 50) ≤ (backTreeCount u x : ℝ) := by
  refine ⟨cTree78_pos, ?_⟩
  rcases dp3_cert_verified with ⟨hw, hc_rng, hdp0, hdp_step, hroot⟩
  have hmain := reach_tree_lower_bound_of_dp_cert (k := 7) (p := 39) (q := 50)
    (B := 10000) (cMin := 769) (cMax := 26303) (w := w3Cert) (cTable := c3Table) (dp := dp3)
    (by decide) (by decide) (by decide) (by decide) hw hc_rng hdp0 hdp_step hroot
  intro u x hu_odd hu5 hu3 hu_r hux
  have h1 := hmain.2 u x hu_odd hu5 hu3 hu_r hux
  have hmin : (769 : ℝ) ≤ (c3Table.get 6 u : ℝ) := by
    exact_mod_cast (hc_rng u hu3).1
  have hCpos : 0 < (26303 : ℝ) * ((((2 ^ 16 : ℕ) : ℝ) / 3) ^ 6) ^ ((39 : ℝ) / 50) := by
    positivity
  calc
    cTree78 * ((x : ℝ) / (u : ℝ)) ^ ((39 : ℝ) / 50)
        ≤ ((c3Table.get 6 u : ℝ) /
            ((26303 : ℝ) * ((((2 ^ 16 : ℕ) : ℝ) / 3) ^ 6) ^ ((39 : ℝ) / 50))) *
          ((x : ℝ) / (u : ℝ)) ^ ((39 : ℝ) / 50) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmin (le_of_lt hCpos)) (by positivity)
    _ ≤ (backTreeCount u x : ℝ) := h1

/-- Uniform backward-tree lower bound at the iconic exponent `α = 3 / 4 = 0.75`. -/
theorem collatz_reaches_one_odd_tree_lower_bound :
    0 < cTree78 ∧
    ∀ u x : ℕ, u % 2 = 1 → 5 ≤ u → u % 3 ≠ 0 → SyrReachesOne u → u ≤ x →
      cTree78 * ((x : ℝ) / (u : ℝ)) ^ ((3 : ℝ) / 4) ≤ (backTreeCount u x : ℝ) := by
  refine ⟨cTree78_pos, ?_⟩
  intro u x hu_odd hu5 hu3 hu_r hux
  have hge1 : (1 : ℝ) ≤ (x : ℝ) / (u : ℝ) := by
    rw [one_le_div (by positivity : (0 : ℝ) < u)]
    exact_mod_cast hux
  have hexp : ((x : ℝ) / (u : ℝ)) ^ ((3 : ℝ) / 4) ≤ ((x : ℝ) / (u : ℝ)) ^ ((39 : ℝ) / 50) :=
    Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_left hexp (le_of_lt cTree78_pos))
    (collatz_reaches_one_odd_tree_lower_bound_78.2 u x hu_odd hu5 hu3 hu_r hux)

private theorem backTreeCount_five_le_reachOneOdd (N : ℕ) :
    backTreeCount 5 N ≤ reachOneOddCount N := by
  classical
  apply Finset.card_le_card
  intro w hw
  simp only [backTreeSet, Finset.mem_filter] at hw
  simp only [Finset.mem_filter]
  refine ⟨hw.1, hw.2.1, ?_⟩
  rcases hw.2.2 with ⟨d, hd⟩
  apply syrReachesOne_to_reachesOne hw.2.1
  refine ⟨d + 1, ?_⟩
  rw [syrIter_succ_right_19b, hd, syr_five_19b]

private theorem reachOneOdd_le_reachOne (N : ℕ) :
    reachOneOddCount N ≤ reachOneCount N := by
  classical
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.2⟩

private theorem one_le_reachOneOdd {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ reachOneOddCount N := by
  classical
  apply Finset.card_pos.mpr
  refine ⟨1, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨le_refl 1, hN⟩, by decide, ⟨0, rfl⟩⟩

private theorem reachOne_power_from_tree78 {p q : ℕ} (hq : 0 < q)
    (hα : (p : ℝ) / (q : ℝ) ≤ (39 : ℝ) / 50) :
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (reachOneCount N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 1 → N ^ p ≤ C * (reachOneCount N) ^ q) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (reachOneOddCount N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 1 → N ^ p ≤ C * (reachOneOddCount N) ^ q) := by
  set c0 : ℝ := min (cTree78 / (5 : ℝ) ^ ((39 : ℝ) / 50)) ((1 : ℝ) / (4 : ℝ) ^ ((39 : ℝ) / 50))
  have hc0 : 0 < c0 := by
    apply lt_min
    · exact div_pos cTree78_pos (by positivity)
    · positivity
  have hodd : ∀ N : ℕ, N ≥ 1 → c0 * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (reachOneOddCount N : ℝ) := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hpow_le : (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (N : ℝ) ^ ((39 : ℝ) / 50) :=
      Real.rpow_le_rpow_of_exponent_le hN1 hα
    by_cases hN5 : 5 ≤ N
    · have htree := collatz_reaches_one_odd_tree_lower_bound_78.2 5 N
        (by decide) (by decide) (by decide) ⟨1, syr_five_19b⟩ hN5
      have hcnt : (backTreeCount 5 N : ℝ) ≤ (reachOneOddCount N : ℝ) := by
        exact_mod_cast backTreeCount_five_le_reachOneOdd N
      have hdiv : ((N : ℝ) / (5 : ℝ)) ^ ((39 : ℝ) / 50) =
          (N : ℝ) ^ ((39 : ℝ) / 50) / (5 : ℝ) ^ ((39 : ℝ) / 50) :=
        Real.div_rpow (Nat.cast_nonneg N) (by norm_num) _
      have hc0_le : c0 ≤ cTree78 / (5 : ℝ) ^ ((39 : ℝ) / 50) := min_le_left _ _
      calc
        c0 * (N : ℝ) ^ ((p : ℝ) / (q : ℝ))
            ≤ (cTree78 / (5 : ℝ) ^ ((39 : ℝ) / 50)) * (N : ℝ) ^ ((39 : ℝ) / 50) :=
          mul_le_mul hc0_le hpow_le (by positivity)
            (le_of_lt (div_pos cTree78_pos (by positivity)))
        _ = cTree78 * ((N : ℝ) / (5 : ℝ)) ^ ((39 : ℝ) / 50) := by rw [hdiv]; ring
        _ ≤ (backTreeCount 5 N : ℝ) := htree
        _ ≤ (reachOneOddCount N : ℝ) := hcnt
    · have hN4 : (N : ℝ) ≤ 4 := by exact_mod_cast (show N ≤ 4 by omega)
      have hcnt1 : (1 : ℝ) ≤ (reachOneOddCount N : ℝ) := by
        exact_mod_cast one_le_reachOneOdd hN
      have hpow4 : (N : ℝ) ^ ((39 : ℝ) / 50) ≤ (4 : ℝ) ^ ((39 : ℝ) / 50) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hN4 (by norm_num)
      have hc0_le : c0 ≤ (1 : ℝ) / (4 : ℝ) ^ ((39 : ℝ) / 50) := min_le_right _ _
      calc
        c0 * (N : ℝ) ^ ((p : ℝ) / (q : ℝ))
            ≤ ((1 : ℝ) / (4 : ℝ) ^ ((39 : ℝ) / 50)) * (4 : ℝ) ^ ((39 : ℝ) / 50) :=
          mul_le_mul hc0_le (le_trans hpow_le hpow4) (by positivity) (by positivity)
        _ = 1 := by
          have h4p : (4 : ℝ) ^ ((39 : ℝ) / 50) ≠ 0 := ne_of_gt (by positivity)
          field_simp
        _ ≤ (reachOneOddCount N : ℝ) := hcnt1
  have hall : ∀ N : ℕ, N ≥ 1 → c0 * (N : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (reachOneCount N : ℝ) := by
    intro N hN
    exact le_trans (hodd N hN) (by exact_mod_cast reachOneOdd_le_reachOne N)
  refine ⟨⟨c0, hc0, hall⟩, nat_power_lower_of_real hq ⟨c0, hc0, hall⟩,
    ⟨c0, hc0, hodd⟩, nat_power_lower_of_real hq ⟨c0, hc0, hodd⟩⟩

/-- Landmark Applegate–Lagarias power-law lower bound at **`α = 39 / 50 = 0.78`** directly on
frozen `Collatz.iter` (both total and odd counts, real and exact integer forms). -/
theorem collatz_reaches_one_power_lower_bound_78 :
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((39 : ℝ) / 50) ≤ (reachOneCount N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 1 → N ^ 39 ≤ C * (reachOneCount N) ^ 50) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((39 : ℝ) / 50) ≤ (reachOneOddCount N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 1 → N ^ 39 ≤ C * (reachOneOddCount N) ^ 50) :=
  reachOne_power_from_tree78 (by decide) (le_refl _)

/-- Applegate–Lagarias power-law lower bound at **`α = 77 / 100 = 0.77`** directly on
frozen `Collatz.iter`. -/
theorem collatz_reaches_one_power_lower_bound_77 :
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((77 : ℝ) / 100) ≤ (reachOneCount N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 1 → N ^ 77 ≤ C * (reachOneCount N) ^ 100) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((77 : ℝ) / 100) ≤ (reachOneOddCount N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 1 → N ^ 77 ≤ C * (reachOneOddCount N) ^ 100) :=
  reachOne_power_from_tree78 (by decide) (by norm_num)

/-- Iconic Applegate–Lagarias power-law lower bound at **`α = 3 / 4 = 0.75`** directly on
frozen `Collatz.iter`: `π_1(N) ≥ c · N^{3/4}` and `C · π_1(N)^4 ≥ N^3` for all `N ≥ 1`. -/
theorem collatz_reaches_one_power_lower_bound :
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (reachOneCount N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 1 → N ^ 3 ≤ C * (reachOneCount N) ^ 4) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (reachOneOddCount N : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, N ≥ 1 → N ^ 3 ≤ C * (reachOneOddCount N) ^ 4) :=
  reachOne_power_from_tree78 (by decide) (by norm_num)

end Pillar1Main

/-! ## Section 4: Pillar 2 — `5n + 1` Three Disjoint Cycles & Simultaneous Power-Law Trees -/

section FiveNPlusOneBarrier

/-- First `5n + 1` Syracuse cycle `{1, 3}`. -/
def InCycle5_1 (x : ℕ) : Prop := x = 1 ∨ x = 3

/-- Second `5n + 1` Syracuse cycle `{13, 33, 83}`. -/
def InCycle5_13 (x : ℕ) : Prop := x = 13 ∨ x = 33 ∨ x = 83

/-- Third `5n + 1` Syracuse cycle `{17, 43, 27}`. -/
def InCycle5_17 (x : ℕ) : Prop := x = 17 ∨ x = 43 ∨ x = 27

/-- Basin of odd integers eventually hitting `target` under `syr5Iter`. -/
def Basin5 (target w : ℕ) : Prop :=
  w % 2 = 1 ∧ ∃ k : ℕ, syr5Iter k w = target

/-- Count of odd integers `1 ≤ w ≤ N` in `Basin5 target`. -/
noncomputable def basin5Count (target N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (Basin5 target)).card

/-- Single backward `5n + 1` Syracuse step `v = (2^a * u - 1) / 5`. -/
def backStep5 (a u : ℕ) : ℕ :=
  (2 ^ a * u - 1) / 5

/-- Membership of `w` in the `5n + 1` backward tree rooted at `u`. -/
def InBackTree5 (u w : ℕ) : Prop :=
  ∃ d : ℕ, syr5Iter d w = u

/-- Finite set of odd integers `1 ≤ w ≤ x` in the `5n + 1` backward tree rooted at `u`. -/
noncomputable def backTree5Set (u x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 x).filter (fun w => w % 2 = 1 ∧ InBackTree5 u w)

/-- Count of odd integers `1 ≤ w ≤ x` in the `5n + 1` backward tree rooted at `u`. -/
noncomputable def backTree5Count (u x : ℕ) : ℕ :=
  (backTree5Set u x).card

private theorem syr5_cycle1_steps : syr5 1 = 3 ∧ syr5 3 = 1 :=
  ⟨syrC_eval_19b (a := 1) (by decide) (by decide),
   syrC_eval_19b (a := 4) (by decide) (by decide)⟩

private theorem syr5_cycle13_steps : syr5 13 = 33 ∧ syr5 33 = 83 ∧ syr5 83 = 13 :=
  ⟨syrC_eval_19b (a := 1) (by decide) (by decide),
   syrC_eval_19b (a := 1) (by decide) (by decide),
   syrC_eval_19b (a := 5) (by decide) (by decide)⟩

private theorem syr5_cycle17_steps : syr5 17 = 43 ∧ syr5 43 = 27 ∧ syr5 27 = 17 :=
  ⟨syrC_eval_19b (a := 1) (by decide) (by decide),
   syrC_eval_19b (a := 3) (by decide) (by decide),
   syrC_eval_19b (a := 3) (by decide) (by decide)⟩

private theorem syr5_roots_steps : syr5 19 = 3 ∧ syr5 211 = 33 ∧ syr5 691 = 27 :=
  ⟨syrC_eval_19b (a := 5) (by decide) (by decide),
   syrC_eval_19b (a := 5) (by decide) (by decide),
   syrC_eval_19b (a := 7) (by decide) (by decide)⟩

private theorem inCycle5_1_inv (x : ℕ) (hx : InCycle5_1 x) : InCycle5_1 (syr5 x) := by
  rcases hx with rfl | rfl
  · exact Or.inr syr5_cycle1_steps.1
  · exact Or.inl syr5_cycle1_steps.2

private theorem inCycle5_13_inv (x : ℕ) (hx : InCycle5_13 x) : InCycle5_13 (syr5 x) := by
  rcases hx with rfl | rfl | rfl
  · exact Or.inr (Or.inl syr5_cycle13_steps.1)
  · exact Or.inr (Or.inr syr5_cycle13_steps.2.1)
  · exact Or.inl syr5_cycle13_steps.2.2

private theorem inCycle5_17_inv (x : ℕ) (hx : InCycle5_17 x) : InCycle5_17 (syr5 x) := by
  rcases hx with rfl | rfl | rfl
  · exact Or.inr (Or.inl syr5_cycle17_steps.1)
  · exact Or.inr (Or.inr syr5_cycle17_steps.2.1)
  · exact Or.inl syr5_cycle17_steps.2.2

private theorem syr5Iter_inv {C : ℕ → Prop} (hinv : ∀ x, C x → C (syr5 x)) :
    ∀ k x, C x → C (syr5Iter k x)
  | 0, _, hx => hx
  | k + 1, x, hx => syr5Iter_inv hinv k (syr5 x) (hinv x hx)

/-- Direct certification of three pairwise-disjoint `5n + 1` cycles `{1, 3}`, `{13, 33, 83}`,
and `{17, 43, 27}`, their pairwise-disjoint basins, and verified non-cycle tree roots `19`,
`211`, and `691`. -/
theorem five_n_plus_one_three_disjoint_cycles :
    (syr5 1 = 3 ∧ syr5 3 = 1) ∧
    (syr5 13 = 33 ∧ syr5 33 = 83 ∧ syr5 83 = 13) ∧
    (syr5 17 = 43 ∧ syr5 43 = 27 ∧ syr5 27 = 17) ∧
    (∀ k, InCycle5_1 (syr5Iter k 1)) ∧
    (∀ k, InCycle5_13 (syr5Iter k 13)) ∧
    (∀ k, InCycle5_17 (syr5Iter k 17)) ∧
    (∀ w, ¬ (Basin5 1 w ∧ Basin5 13 w) ∧
          ¬ (Basin5 1 w ∧ Basin5 17 w) ∧
          ¬ (Basin5 13 w ∧ Basin5 17 w)) ∧
    (syr5 19 = 3 ∧ ¬ InCycle5_1 19) ∧
    (syr5 211 = 33 ∧ ¬ InCycle5_13 211) ∧
    (syr5 691 = 27 ∧ ¬ InCycle5_17 691) := by
  have h1 : ∀ k, InCycle5_1 (syr5Iter k 1) := fun k => syr5Iter_inv inCycle5_1_inv k 1 (Or.inl rfl)
  have h13 : ∀ k, InCycle5_13 (syr5Iter k 13) := fun k =>
    syr5Iter_inv inCycle5_13_inv k 13 (Or.inl rfl)
  have h17 : ∀ k, InCycle5_17 (syr5Iter k 17) := fun k =>
    syr5Iter_inv inCycle5_17_inv k 17 (Or.inl rfl)
  have hdisj :
      ∀ w, ¬ (Basin5 1 w ∧ Basin5 13 w) ∧
           ¬ (Basin5 1 w ∧ Basin5 17 w) ∧
           ¬ (Basin5 13 w ∧ Basin5 17 w) := by
    intro w
    have hsep : ∀ {t₁ t₂ : ℕ} {C₁ C₂ : ℕ → Prop},
        (∀ k, C₁ (syr5Iter k t₁)) → (∀ k, C₂ (syr5Iter k t₂)) →
        (¬ C₁ t₂) → (¬ C₂ t₁) → ¬ (Basin5 t₁ w ∧ Basin5 t₂ w) := by
      intro t₁ t₂ C₁ C₂ hC₁ hC₂ hnot1 hnot2
      rintro ⟨⟨_, k₁, hk₁⟩, ⟨_, k₂, hk₂⟩⟩
      by_cases hle : k₁ ≤ k₂
      · have heq : syr5Iter (k₂ - k₁) t₁ = t₂ := by
          rw [← hk₁, ← syr5Iter_add_19b, Nat.add_sub_of_le hle, hk₂]
        exact hnot1 (heq ▸ hC₁ (k₂ - k₁))
      · have hle' : k₂ ≤ k₁ := by omega
        have heq : syr5Iter (k₁ - k₂) t₂ = t₁ := by
          rw [← hk₂, ← syr5Iter_add_19b, Nat.add_sub_of_le hle', hk₁]
        exact hnot2 (heq ▸ hC₂ (k₁ - k₂))
    refine ⟨hsep h1 h13 (by simp [InCycle5_1]) (by simp [InCycle5_13]),
      hsep h1 h17 (by simp [InCycle5_1]) (by simp [InCycle5_17]),
      hsep h13 h17 (by simp [InCycle5_13]) (by simp [InCycle5_17])⟩
  refine ⟨syr5_cycle1_steps, syr5_cycle13_steps, syr5_cycle17_steps, h1, h13, h17, hdisj,
    ⟨syr5_roots_steps.1, by simp [InCycle5_1]⟩,
    ⟨syr5_roots_steps.2.1, by simp [InCycle5_13]⟩,
    ⟨syr5_roots_steps.2.2, by simp [InCycle5_17]⟩⟩

private theorem backStep5_props {a u : ℕ} (hu_odd : u % 2 = 1) (hu1 : 1 ≤ u)
    (ha : 1 ≤ a) (hdvd : (2 ^ a * u - 1) % 5 = 0) :
    let v := backStep5 a u
    5 * v = 2 ^ a * u - 1 ∧
    v % 2 = 1 ∧
    1 ≤ v ∧
    syr5Val v = a ∧
    syr5 v = u ∧
    5 * v < 2 ^ a * u := by
  dsimp only
  have h2a_ge : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  have hprod : 2 ≤ 2 ^ a * u := by nlinarith
  have h5v : 5 * backStep5 a u = 2 ^ a * u - 1 := by
    unfold backStep5
    omega
  have h2a_even : (2 ^ a * u) % 2 = 0 := by
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    rcases this with ⟨k, hk⟩
    rw [hk, mul_assoc]
    exact Nat.mul_mod_right 2 _
  have hv_odd : backStep5 a u % 2 = 1 := by omega
  have hv1 : 1 ≤ backStep5 a u := by omega
  have h5v1 : 2 ^ a * u = 5 * backStep5 a u + 1 := by omega
  have huniq : twoVal (5 * backStep5 a u + 1) = a ∧ (5 * backStep5 a u + 1) / 2 ^ a = u :=
    twoVal_unique_19b hu_odd h5v1
  have hsyr5Val : syr5Val (backStep5 a u) = a := huniq.1
  have hsyr5 : syr5 (backStep5 a u) = u := by
    show (5 * backStep5 a u + 1) / 2 ^ syr5Val (backStep5 a u) = u
    rw [hsyr5Val]
    exact huniq.2
  exact ⟨h5v, hv_odd, hv1, hsyr5Val, hsyr5, by omega⟩

private noncomputable def distC5 (C : ℕ → Prop) (u : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, C (syr5Iter k u) then Nat.find h else 0

private theorem distC5_of_iter {C : ℕ → Prop} (hinv : ∀ x, C x → C (syr5 x))
    {u w d : ℕ} (hu_not : ¬ C u) (hu_r : ∃ k, C (syr5Iter k u)) (hd : syr5Iter d w = u) :
    ¬ C w ∧ (∃ k, C (syr5Iter k w)) ∧ distC5 C w = d + distC5 C u := by
  classical
  have hw_not : ¬ C w := fun hCw => hu_not (hd ▸ syr5Iter_inv hinv d w hCw)
  have hdu_spec : C (syr5Iter (distC5 C u) u) := by
    simp only [distC5, hu_r, ↓reduceDIte]
    exact Nat.find_spec hu_r
  have hw_r_wit : C (syr5Iter (d + distC5 C u) w) := by
    rw [syr5Iter_add_19b, hd]
    exact hdu_spec
  have hw_r : ∃ k, C (syr5Iter k w) := ⟨d + distC5 C u, hw_r_wit⟩
  have hle : distC5 C w ≤ d + distC5 C u := by
    simp only [distC5, hw_r, ↓reduceDIte]
    exact Nat.find_min' hw_r hw_r_wit
  have hdw_spec : C (syr5Iter (distC5 C w) w) := by
    simp only [distC5, hw_r, ↓reduceDIte]
    exact Nat.find_spec hw_r
  have hd_le : d ≤ distC5 C w := by
    by_contra hlt
    push Not at hlt
    have hsplit : distC5 C w + (d - distC5 C w) = d := by omega
    have hCu : C u := by
      have : syr5Iter (d - distC5 C w) (syr5Iter (distC5 C w) w) = u := by
        rw [← syr5Iter_add_19b, hsplit, hd]
      rw [← this]
      exact syr5Iter_inv hinv _ _ hdw_spec
    exact hu_not hCu
  have hge : distC5 C u ≤ distC5 C w - d := by
    have hsplit : d + (distC5 C w - d) = distC5 C w := by omega
    have hCu' : C (syr5Iter (distC5 C w - d) u) := by
      rw [← hd, ← syr5Iter_add_19b, hsplit]
      exact hdw_spec
    simp only [distC5, hu_r, ↓reduceDIte]
    exact Nat.find_min' hu_r hCu'
  exact ⟨hw_not, hw_r, by omega⟩

private theorem backTree5_disjoint {C : ℕ → Prop} (hinv : ∀ x, C x → C (syr5 x))
    {u x : ℕ} (hu_odd : u % 2 = 1) (hu1 : 1 ≤ u) (hu_not : ¬ C u)
    (hu_r : ∃ k, C (syr5Iter k u)) (hux : u ≤ x)
    (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a ∧ (2 ^ a * u - 1) % 5 = 0) :
    (∀ a ∈ A, backTree5Count (backStep5 a u) x < backTree5Count u x) ∧
    (∑ a ∈ A, backTree5Count (backStep5 a u) x) ≤ backTree5Count u x := by
  classical
  have hsub_and_not : ∀ a ∈ A,
      (∀ w, InBackTree5 (backStep5 a u) w → InBackTree5 u w) ∧
      ¬ InBackTree5 (backStep5 a u) u := by
    intro a ha
    rcases hA a ha with ⟨ha1, hdvd⟩
    have hp := backStep5_props hu_odd hu1 ha1 hdvd
    have hsyr_v : syr5 (backStep5 a u) = u := hp.2.2.2.2.1
    have hv_info := distC5_of_iter hinv hu_not hu_r
      (show syr5Iter 1 (backStep5 a u) = u by simpa [syr5Iter, syrCIter] using hsyr_v)
    refine ⟨?_, ?_⟩
    · rintro w ⟨d, hd⟩
      refine ⟨d + 1, ?_⟩
      rw [syr5Iter_succ_right_19b, hd, hsyr_v]
    · rintro ⟨d, hd⟩
      have hu_info := distC5_of_iter hinv hv_info.1 hv_info.2.1 hd
      omega
  have hsub_fin : ∀ a ∈ A, backTree5Set (backStep5 a u) x ⊆ backTree5Set u x := by
    intro a ha w hw
    simp only [backTree5Set, Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.1, (hsub_and_not a ha).1 w hw.2.2⟩
  refine ⟨?_, ?_⟩
  · intro a ha
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub_fin a ha, ?_⟩
    intro heq
    have hu_in : u ∈ backTree5Set u x := by
      simp only [backTree5Set, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hu1, hux⟩, hu_odd, ⟨0, rfl⟩⟩
    rw [← heq] at hu_in
    simp only [backTree5Set, Finset.mem_filter] at hu_in
    exact (hsub_and_not a ha).2 hu_in.2.2
  · have hpw : (A : Set ℕ).PairwiseDisjoint (fun a => backTree5Set (backStep5 a u) x) := by
      intro a₁ ha₁ a₂ ha₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases hA a₁ ha₁ with ⟨h1, hd1⟩
      rcases hA a₂ ha₂ with ⟨h2, hd2⟩
      have hp₁ := backStep5_props hu_odd hu1 h1 hd1
      have hp₂ := backStep5_props hu_odd hu1 h2 hd2
      have hv₁ := distC5_of_iter hinv hu_not hu_r
        (show syr5Iter 1 (backStep5 a₁ u) = u by simpa [syr5Iter, syrCIter] using hp₁.2.2.2.2.1)
      have hv₂ := distC5_of_iter hinv hu_not hu_r
        (show syr5Iter 1 (backStep5 a₂ u) = u by simpa [syr5Iter, syrCIter] using hp₂.2.2.2.2.1)
      simp only [backTree5Set, Finset.mem_filter] at hw₁ hw₂
      rcases hw₁.2.2 with ⟨d₁, hdw₁⟩
      rcases hw₂.2.2 with ⟨d₂, hdw₂⟩
      have hdw1_info := distC5_of_iter hinv hv₁.1 hv₁.2.1 hdw₁
      have hdw2_info := distC5_of_iter hinv hv₂.1 hv₂.2.1 hdw₂
      have hd_eq : d₁ = d₂ := by omega
      have hv_eq : backStep5 a₁ u = backStep5 a₂ u := by rw [← hdw₁, hd_eq, hdw₂]
      exact hne (by rw [← hp₁.2.2.2.1, hv_eq, hp₂.2.2.2.1])
    calc
      ∑ a ∈ A, backTree5Count (backStep5 a u) x
          = (A.biUnion (fun a => backTree5Set (backStep5 a u) x)).card :=
        (Finset.card_biUnion hpw).symm
      _ ≤ (backTree5Set u x).card := by
        apply Finset.card_le_card
        rw [Finset.biUnion_subset]
        exact hsub_fin

/-! ### Concrete `k = 2` (`mod 25`) Certificate for `5n + 1` (`β = 1 / 4 = 0.25`) -/

private def w5Cert : ℕ → ℕ
  | 1 => 12574
  | 2 => 10573
  | 3 => 8891
  | 4 => 7476
  | 5 => 6287
  | 6 => 5286
  | 7 => 4445
  | 8 => 3738
  | 9 => 3143
  | 10 => 2643
  | 11 => 2222
  | 12 => 1869
  | 13 => 1571
  | 14 => 1321
  | 15 => 1111
  | 16 => 934
  | 17 => 785
  | 18 => 660
  | 19 => 555
  | 20 => 467
  | _ => 0

private def c5Cert : ℕ → ℕ
  | 1 => 992
  | 2 => 1180
  | 3 => 1311
  | 4 => 1403
  | 6 => 843
  | 7 => 927
  | 8 => 1668
  | 9 => 953
  | 11 => 496
  | 12 => 1003
  | 13 => 834
  | 14 => 1102
  | 16 => 780
  | 17 => 801
  | 18 => 1133
  | 19 => 701
  | 21 => 674
  | 22 => 590
  | 23 => 1418
  | 24 => 1192
  | _ => 0

private def base5Cert : ℕ → ℕ
  | 1 => 496
  | 2 => 590
  | 3 => 834
  | 4 => 701
  | _ => 0

private def stepSum5List (r : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest =>
    let acc := stepSum5List r rest
    let num := 2 ^ a * r - 1
    if num % 5 = 0 then
      let ch := num / 5
      if ch % 5 ≠ 0 then acc + w5Cert a * base5Cert (ch % 5)
      else acc
    else acc

private def stepSum5 (r : ℕ) : ℕ :=
  stepSum5List r [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]

private theorem w5Cert_bounds :
    ∀ a ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20],
      w5Cert a ^ 4 * (2 ^ a) ^ 1 ≤ 10000 ^ 4 * 5 ^ 1 := by decide

private theorem c5Cert_range :
    ∀ r ∈ List.range 25, r % 5 ≠ 0 → 496 ≤ c5Cert r ∧ c5Cert r ≤ 1668 := by decide

private theorem base5Cert_le_c5Cert :
    ∀ r ∈ List.range 25, r % 5 ≠ 0 → base5Cert (r % 5) ≤ c5Cert r := by decide

private theorem stepSum5_cert_ok :
    ∀ r ∈ List.range 25, r % 5 ≠ 0 → 10000 * c5Cert r ≤ stepSum5 r := by decide

private theorem stepSum5List_mod25 {u : ℕ} (hu5 : u % 5 ≠ 0) (L : List ℕ)
    (hL : ∀ a ∈ L, 1 ≤ a) :
    stepSum5List u L = stepSum5List (u % 25) L := by
  set r := u % 25
  have hr_mod5 : r % 5 = u % 5 := by
    have : (u % 25) % 5 = u % 5 := by
      show (u % (5 * 5)) % 5 = u % 5
      exact Nat.mod_mul_right_mod u 5 5
    exact this
  have hr_pos : 1 ≤ r := by omega
  have hu_split : u = 25 * (u / 25) + r := by
    simpa [r] using (Nat.div_add_mod u 25).symm
  induction L with
  | nil => rfl
  | cons a rest ih =>
    have ha := hL a (by simp)
    have ih' := ih (fun b hb => hL b (by simp [hb]))
    have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    have h2ar : 1 ≤ 2 ^ a * r := by nlinarith
    have hnum_eq : 2 ^ a * u - 1 = 25 * (2 ^ a * (u / 25)) + (2 ^ a * r - 1) := by
      have h1 : 2 ^ a * u = 25 * (2 ^ a * (u / 25)) + 2 ^ a * r := by
        conv_lhs => rw [hu_split]
        ring
      omega
    have hmod5 : (2 ^ a * u - 1) % 5 = (2 ^ a * r - 1) % 5 := by
      rw [hnum_eq, show (25 : ℕ) * (2 ^ a * (u / 25)) = 5 * (5 * (2 ^ a * (u / 25))) by ring,
        Nat.mul_add_mod]
    have hdiv5 : (2 ^ a * u - 1) / 5 = 5 * (2 ^ a * (u / 25)) + (2 ^ a * r - 1) / 5 := by
      rw [hnum_eq, show (25 : ℕ) * (2 ^ a * (u / 25)) = 5 * (5 * (2 ^ a * (u / 25))) by ring,
        Nat.mul_add_div (by decide : 0 < 5)]
    have hch_mod5 : ((2 ^ a * u - 1) / 5) % 5 = ((2 ^ a * r - 1) / 5) % 5 := by
      rw [hdiv5, Nat.mul_add_mod]
    simp only [stepSum5List, hmod5, hch_mod5, ih']

/-- Explicit positive tree constant from the `mod 25` certificate for `5n + 1` (`β = 1 / 4`). -/
noncomputable def c5Tree : ℝ :=
  (496 : ℝ) / ((1668 : ℝ) * (((2 ^ 20 : ℕ) : ℝ) / 5) ^ ((1 : ℝ) / 4))

private theorem c5Tree_pos : 0 < c5Tree := by
  unfold c5Tree
  positivity

/-- Power-law lower bound `≥ c5Tree · (x / u)^(1 / 4)` for EVERY `5n + 1` backward tree rooted
at an odd `u ≥ 1` (`5 ∤ u`) outside a forward-invariant cycle `C` that reaches `C`. -/
theorem five_n_plus_one_tree_power_lower_bound {C : ℕ → Prop} (hinv : ∀ x, C x → C (syr5 x)) :
    0 < c5Tree ∧
    ∀ u x : ℕ, u % 2 = 1 → 1 ≤ u → u % 5 ≠ 0 → ¬ C u → (∃ k, C (syr5Iter k u)) → u ≤ x →
      c5Tree * ((x : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 4) ≤ (backTree5Count u x : ℝ) := by
  refine ⟨c5Tree_pos, ?_⟩
  set M5 : ℝ := ((2 ^ 20 : ℕ) : ℝ) / 5
  set C5norm : ℝ := (1668 : ℝ) * M5 ^ ((1 : ℝ) / 4)
  have hC5_pos : 0 < C5norm := by positivity
  intro u x hu_odd hu1 hu5 hu_not hu_r hux
  suffices hstrong : ∀ s : ℕ, ∀ u : ℕ,
      u % 2 = 1 → 1 ≤ u → u % 5 ≠ 0 → ¬ C u → (∃ k, C (syr5Iter k u)) → u ≤ x →
      backTree5Count u x = s →
      ((c5Cert (u % 25) : ℝ) / C5norm) * ((x : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 4) ≤
        (backTree5Count u x : ℝ) by
    have h1 := hstrong (backTree5Count u x) u hu_odd hu1 hu5 hu_not hu_r hux rfl
    have hmod5 : (u % 25) % 5 ≠ 0 := by
      have : (u % 25) % 5 = u % 5 := by
        show (u % (5 * 5)) % 5 = u % 5
        exact Nat.mod_mul_right_mod u 5 5
      omega
    have hmin : (496 : ℝ) ≤ (c5Cert (u % 25) : ℝ) := by
      exact_mod_cast (c5Cert_range (u % 25) (List.mem_range.mpr (Nat.mod_lt u (by decide))) hmod5).1
    exact le_trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmin (le_of_lt hC5_pos)) (by positivity))
      h1
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro u hu_odd hu1 hu5 hu_not hu_r hux hcard
    have hmod5 : (u % 25) % 5 ≠ 0 := by
      have : (u % 25) % 5 = u % 5 := by
        show (u % (5 * 5)) % 5 = u % 5
        exact Nat.mod_mul_right_mod u 5 5
      omega
    have hu_in_25 : u % 25 ∈ List.range 25 := List.mem_range.mpr (Nat.mod_lt u (by decide))
    by_cases hbase : (x : ℝ) < M5 * (u : ℝ)
    · have hcnt1 : 1 ≤ backTree5Count u x := by
        classical
        have hu_in : u ∈ backTree5Set u x := by
          simp only [backTree5Set, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hu1, hux⟩, hu_odd, ⟨0, rfl⟩⟩
        exact Finset.card_pos.mpr ⟨u, hu_in⟩
      have hc_le : (c5Cert (u % 25) : ℝ) ≤ 1668 := by
        exact_mod_cast (c5Cert_range (u % 25) hu_in_25 hmod5).2
      have hxu_le : (x : ℝ) / (u : ℝ) ≤ M5 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < u)]
        exact le_of_lt hbase
      have hrpow_le : ((x : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 4) ≤ M5 ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) hxu_le (by norm_num)
      calc
        ((c5Cert (u % 25) : ℝ) / C5norm) * ((x : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 4)
            ≤ ((1668 : ℝ) / C5norm) * M5 ^ ((1 : ℝ) / 4) :=
          mul_le_mul (div_le_div_of_nonneg_right hc_le (le_of_lt hC5_pos)) hrpow_le
            (by positivity) (by positivity)
        _ = 1 := by
          have hM5p : M5 ^ ((1 : ℝ) / 4) ≠ 0 := ne_of_gt (by positivity)
          dsimp only [C5norm]
          field_simp
        _ ≤ (backTree5Count u x : ℝ) := by exact_mod_cast hcnt1
    · push Not at hbase
      have hcert : 10000 * c5Cert (u % 25) ≤ stepSum5 u := by
        unfold stepSum5
        rw [stepSum5List_mod25 hu5 _ (by decide)]
        exact stepSum5_cert_ok (u % 25) hu_in_25 hmod5
      have hcertR : (c5Cert (u % 25) : ℝ) ≤ (stepSum5 u : ℝ) / 10000 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10000), mul_comm]
        exact_mod_cast hcert
      -- Bound stepSum5 u via pairwise-disjoint children backStep5 a u (a = 1..20)
      have hchild : ∀ a ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20],
          (2 ^ a * u - 1) % 5 = 0 → backStep5 a u % 5 ≠ 0 →
          (((w5Cert a * base5Cert (backStep5 a u % 5) : ℕ) : ℝ) / (10000 * C5norm)) *
            ((x : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 4) ≤
          (backTree5Count (backStep5 a u) x : ℝ) := by
        intro a ha hdvd hch5
        have ha1 : 1 ≤ a := by fin_cases ha <;> decide
        have ha20 : a ≤ 20 := by fin_cases ha <;> decide
        have hp := backStep5_props hu_odd hu1 ha1 hdvd
        have hv_info := distC5_of_iter hinv hu_not hu_r
          (show syr5Iter 1 (backStep5 a u) = u by simpa [syr5Iter, syrCIter] using hp.2.2.2.2.1)
        have hvx : backStep5 a u ≤ x := by
          have h5va : 5 * backStep5 a u < 2 ^ a * u := hp.2.2.2.2.2
          have h2a_le : 2 ^ a ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) ha20
          have hmul : 5 * backStep5 a u ≤ 2 ^ 20 * u := by nlinarith
          have hmulR : (5 : ℝ) * (backStep5 a u : ℝ) ≤ ((2 ^ 20 : ℕ) : ℝ) * (u : ℝ) := by
            exact_mod_cast hmul
          have hva_le : (backStep5 a u : ℝ) ≤ M5 * (u : ℝ) := by
            dsimp only [M5]
            rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
            linarith
          exact_mod_cast le_trans hva_le hbase
        have hlt : backTree5Count (backStep5 a u) x < s := by
          rw [← hcard]
          exact (backTree5_disjoint hinv hu_odd hu1 hu_not hu_r hux {a}
            (by intro b hb; rw [Finset.mem_singleton.mp hb]; exact ⟨ha1, hdvd⟩)).1
            a (Finset.mem_singleton_self a)
        have hih := ih (backTree5Count (backStep5 a u) x) hlt (backStep5 a u)
          hp.2.1 hp.2.2.1 hch5 hv_info.1 hv_info.2.1 hvx rfl
        have hch25_mod5 : ((backStep5 a u % 25) % 5) = backStep5 a u % 5 := by
          show ((backStep5 a u % (5 * 5)) % 5) = backStep5 a u % 5
          exact Nat.mod_mul_right_mod _ 5 5
        have hbase_le : (base5Cert (backStep5 a u % 5) : ℝ) ≤ (c5Cert (backStep5 a u % 25) : ℝ) := by
          rw [← hch25_mod5]
          exact_mod_cast base5Cert_le_c5Cert (backStep5 a u % 25)
            (List.mem_range.mpr (Nat.mod_lt _ (by decide))) (by omega)
        have hstep_r :
            ((w5Cert a : ℝ) / 10000) * ((x : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 4) ≤
              ((x : ℝ) / (backStep5 a u : ℝ)) ^ ((1 : ℝ) / 4) :=
          rpow_step_bound (by decide) (by decide) (by decide) hu1 hp.2.2.1
            (w5Cert_bounds a ha) (Nat.le_of_lt hp.2.2.2.2.2)
        calc
          (((w5Cert a * base5Cert (backStep5 a u % 5) : ℕ) : ℝ) / (10000 * C5norm)) *
              ((x : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 4)
              = ((base5Cert (backStep5 a u % 5) : ℝ) / C5norm) *
                  (((w5Cert a : ℝ) / 10000) * ((x : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 4)) := by
                push_cast; ring
          _ ≤ ((c5Cert (backStep5 a u % 25) : ℝ) / C5norm) *
                ((x : ℝ) / (backStep5 a u : ℝ)) ^ ((1 : ℝ) / 4) :=
              mul_le_mul (div_le_div_of_nonneg_right hbase_le (le_of_lt hC5_pos)) hstep_r
                (by positivity) (by positivity)
          _ ≤ (backTree5Count (backStep5 a u) x : ℝ) := hih
      -- Sum over L = [1..20]
      have hsum_L : ∀ L : List ℕ, L.Nodup →
          (∀ a ∈ L, a ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]) →
          ((stepSum5List u L : ℝ) / (10000 * C5norm)) * ((x : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 4) ≤
            ∑ a ∈ L.toFinset.filter (fun a => (2 ^ a * u - 1) % 5 = 0 ∧ backStep5 a u % 5 ≠ 0),
              (backTree5Count (backStep5 a u) x : ℝ) := by
        intro L hnd hsub
        induction L with
        | nil => simp [stepSum5List]
        | cons a rest ihL =>
          rw [List.nodup_cons] at hnd
          have ihL' := ihL hnd.2 (fun b hb => hsub b (by simp [hb]))
          set Arest := rest.toFinset.filter (fun b => (2 ^ b * u - 1) % 5 = 0 ∧ backStep5 b u % 5 ≠ 0)
          have ha_not : a ∉ Arest := by simp [Arest, hnd.1]
          by_cases hc : (2 ^ a * u - 1) % 5 = 0 ∧ backStep5 a u % 5 ≠ 0
          · have hAeq :
                (a :: rest).toFinset.filter (fun b => (2 ^ b * u - 1) % 5 = 0 ∧ backStep5 b u % 5 ≠ 0) =
                insert a Arest := by
              ext b
              simp only [Arest, Finset.mem_filter, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hb, h⟩; exact Or.inl rfl; exact Or.inr ⟨hb, h⟩
              · rintro (rfl | ⟨hb, h⟩); exact ⟨Or.inl rfl, hc⟩; exact ⟨Or.inr hb, h⟩
            rw [hAeq, Finset.sum_insert ha_not]
            have hsteq :
                stepSum5List u (a :: rest) =
                  stepSum5List u rest + w5Cert a * base5Cert (backStep5 a u % 5) := by
              simp only [stepSum5List, hc.1, ↓reduceIte]
              change (if backStep5 a u % 5 ≠ 0 then
                  stepSum5List u rest + w5Cert a * base5Cert (backStep5 a u % 5)
                else stepSum5List u rest) = _
              simp [hc.2]
            rw [hsteq]
            have hterm := hchild a (hsub a (by simp)) hc.1 hc.2
            have hsplit :
                (((stepSum5List u rest + w5Cert a * base5Cert (backStep5 a u % 5) : ℕ) : ℝ) /
                    (10000 * C5norm)) * ((x : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 4) =
                ((stepSum5List u rest : ℝ) / (10000 * C5norm)) *
                    ((x : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 4) +
                (((w5Cert a * base5Cert (backStep5 a u % 5) : ℕ) : ℝ) / (10000 * C5norm)) *
                    ((x : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 4) := by
              push_cast; ring
            rw [hsplit]
            linarith
          · have hAeq :
                (a :: rest).toFinset.filter (fun b => (2 ^ b * u - 1) % 5 = 0 ∧ backStep5 b u % 5 ≠ 0) =
                Arest := by
              ext b
              simp only [Arest, Finset.mem_filter, List.mem_toFinset, List.mem_cons]
              constructor
              · rintro ⟨rfl | hb, h⟩; exact False.elim (hc h); exact ⟨hb, h⟩
              · rintro ⟨hb, h⟩; exact ⟨Or.inr hb, h⟩
            rw [hAeq]
            have hsteq : stepSum5List u (a :: rest) = stepSum5List u rest := by
              simp only [stepSum5List]
              by_cases hdvd : (2 ^ a * u - 1) % 5 = 0
              · have hch0 : ¬ (backStep5 a u % 5 ≠ 0) := fun h => hc ⟨hdvd, h⟩
                simp only [hdvd, ↓reduceIte]
                change (if backStep5 a u % 5 ≠ 0 then _ else _) = _
                simp [hch0]
              · simp [hdvd]
            rw [hsteq]
            exact ihL'
      set L20 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      set A20 := L20.toFinset.filter (fun a => (2 ^ a * u - 1) % 5 = 0 ∧ backStep5 a u % 5 ≠ 0)
      have hA20_valid : ∀ a ∈ A20, 1 ≤ a ∧ (2 ^ a * u - 1) % 5 = 0 := by
        intro a ha
        simp only [A20, L20, Finset.mem_filter, List.mem_toFinset] at ha
        have hmem := ha.1
        exact ⟨by fin_cases hmem <;> decide, ha.2.1⟩
      have hdisj_sum :
          ∑ a ∈ A20, (backTree5Count (backStep5 a u) x : ℝ) ≤ (backTree5Count u x : ℝ) := by
        exact_mod_cast (backTree5_disjoint hinv hu_odd hu1 hu_not hu_r hux A20 hA20_valid).2
      calc
        ((c5Cert (u % 25) : ℝ) / C5norm) * ((x : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 4)
            ≤ (((stepSum5 u : ℝ) / 10000) / C5norm) * ((x : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hcertR (le_of_lt hC5_pos)) (by positivity)
        _ = ((stepSum5List u L20 : ℝ) / (10000 * C5norm)) * ((x : ℝ) / (u : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [div_div]; rfl
        _ ≤ ∑ a ∈ A20, (backTree5Count (backStep5 a u) x : ℝ) :=
          hsum_L L20 (by decide) (fun _ ha => ha)
        _ ≤ (backTree5Count u x : ℝ) := hdisj_sum

private theorem basin5_lower_from_root {C : ℕ → Prop} (hinv : ∀ x, C x → C (syr5 x))
    {target root : ℕ} (ht_odd : target % 2 = 1) (ht1 : 1 ≤ target)
    (hroot_odd : root % 2 = 1) (hroot1 : 1 ≤ root) (hroot5 : root % 5 ≠ 0)
    (hroot_not : ¬ C root) (hroot_r : ∃ k, C (syr5Iter k root))
    (hroot_hit : ∃ m, syr5Iter m root = target) :
    ∃ c : ℝ, 0 < c ∧ ∀ N ≥ target, c * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (basin5Count target N : ℝ) := by
  set c0 : ℝ := min (c5Tree / (root : ℝ) ^ ((1 : ℝ) / 4)) ((1 : ℝ) / (root : ℝ) ^ ((1 : ℝ) / 4))
  have hc0 : 0 < c0 := by
    apply lt_min
    · exact div_pos c5Tree_pos (by positivity)
    · positivity
  refine ⟨c0, hc0, ?_⟩
  intro N hN
  by_cases hNr : root ≤ N
  · have htree := (five_n_plus_one_tree_power_lower_bound hinv).2 root N
      hroot_odd hroot1 hroot5 hroot_not hroot_r hNr
    have hsub : backTree5Count root N ≤ basin5Count target N := by
      classical
      apply Finset.card_le_card
      intro w hw
      simp only [backTree5Set, Finset.mem_filter] at hw
      simp only [Finset.mem_filter]
      refine ⟨hw.1, hw.2.1, ?_⟩
      rcases hw.2.2 with ⟨d, hd⟩
      rcases hroot_hit with ⟨m, hm⟩
      refine ⟨d + m, ?_⟩
      rw [syr5Iter_add_19b, hd, hm]
    have hdiv : ((N : ℝ) / (root : ℝ)) ^ ((1 : ℝ) / 4) =
        (N : ℝ) ^ ((1 : ℝ) / 4) / (root : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.div_rpow (Nat.cast_nonneg N) (Nat.cast_nonneg root) _
    calc
      c0 * (N : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (c5Tree / (root : ℝ) ^ ((1 : ℝ) / 4)) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = c5Tree * ((N : ℝ) / (root : ℝ)) ^ ((1 : ℝ) / 4) := by rw [hdiv]; ring
      _ ≤ (backTree5Count root N : ℝ) := htree
      _ ≤ (basin5Count target N : ℝ) := by exact_mod_cast hsub
  · have hN_le : (N : ℝ) ≤ (root : ℝ) := by exact_mod_cast (show N ≤ root by omega)
    have hcnt1 : (1 : ℝ) ≤ (basin5Count target N : ℝ) := by
      classical
      have : 1 ≤ basin5Count target N := by
        apply Finset.card_pos.mpr
        refine ⟨target, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨ht1, hN⟩, ht_odd, ⟨0, rfl⟩⟩
      exact_mod_cast this
    have hpow : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (root : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (by norm_num)
    calc
      c0 * (N : ℝ) ^ ((1 : ℝ) / 4)
          ≤ ((1 : ℝ) / (root : ℝ) ^ ((1 : ℝ) / 4)) * (root : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_le_mul (min_le_right _ _) hpow (by positivity) (by positivity)
      _ = 1 := by
        have hrp : (root : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := ne_of_gt (by positivity)
        field_simp
      _ ≤ (basin5Count target N : ℝ) := hcnt1

/-- All three pairwise-disjoint `5n + 1` basins `Basin5 1`, `Basin5 13`, and `Basin5 17`
simultaneously satisfy power-law lower bounds `≥ c · N^(1 / 4)` (and exact `C * count^4 ≥ N`). -/
theorem five_n_plus_one_three_disjoint_power_trees :
    (∀ w, ¬ (Basin5 1 w ∧ Basin5 13 w) ∧
          ¬ (Basin5 1 w ∧ Basin5 17 w) ∧
          ¬ (Basin5 13 w ∧ Basin5 17 w)) ∧
    (∃ c : ℝ, 0 < c ∧
      (∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (basin5Count 1 N : ℝ)) ∧
      (∀ N : ℕ, N ≥ 13 → c * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (basin5Count 13 N : ℝ)) ∧
      (∀ N : ℕ, N ≥ 17 → c * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (basin5Count 17 N : ℝ))) ∧
    (∃ C : ℕ, 0 < C ∧
      (∀ N : ℕ, N ≥ 1 → N ≤ C * (basin5Count 1 N) ^ 4) ∧
      (∀ N : ℕ, N ≥ 13 → N ≤ C * (basin5Count 13 N) ^ 4) ∧
      (∀ N : ℕ, N ≥ 17 → N ≤ C * (basin5Count 17 N) ^ 4)) := by
  have h1 := basin5_lower_from_root inCycle5_1_inv (target := 1) (root := 19)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [InCycle5_1])
    ⟨1, by show InCycle5_1 (syr5 19); rw [syr5_roots_steps.1]; exact Or.inr rfl⟩
    ⟨2, by show syr5 (syr5 19) = 1; rw [syr5_roots_steps.1, syr5_cycle1_steps.2]⟩
  have h13 := basin5_lower_from_root inCycle5_13_inv (target := 13) (root := 211)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [InCycle5_13])
    ⟨1, by show InCycle5_13 (syr5 211); rw [syr5_roots_steps.2.1]; exact Or.inr (Or.inl rfl)⟩
    ⟨3, by
      show syr5 (syr5 (syr5 211)) = 13
      rw [syr5_roots_steps.2.1, syr5_cycle13_steps.2.1, syr5_cycle13_steps.2.2]⟩
  have h17 := basin5_lower_from_root inCycle5_17_inv (target := 17) (root := 691)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [InCycle5_17])
    ⟨1, by show InCycle5_17 (syr5 691); rw [syr5_roots_steps.2.2]; exact Or.inr (Or.inr rfl)⟩
    ⟨2, by show syr5 (syr5 691) = 17; rw [syr5_roots_steps.2.2, syr5_cycle17_steps.2.2]⟩
  rcases h1 with ⟨c1, hc1, hb1⟩
  rcases h13 with ⟨c13, hc13, hb13⟩
  rcases h17 with ⟨c17, hc17, hb17⟩
  set c := min c1 (min c13 c17)
  have hc : 0 < c := lt_min hc1 (lt_min hc13 hc17)
  have hb1' : ∀ N : ℕ, N ≥ 1 → c * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (basin5Count 1 N : ℝ) := fun N hN =>
    le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (hb1 N hN)
  have hb13' : ∀ N : ℕ, N ≥ 13 → c * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (basin5Count 13 N : ℝ) := fun N hN =>
    le_trans (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) (by positivity))
      (hb13 N hN)
  have hb17' : ∀ N : ℕ, N ≥ 17 → c * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (basin5Count 17 N : ℝ) := fun N hN =>
    le_trans (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) (by positivity))
      (hb17 N hN)
  rcases nat_power_lower_of_real (p := 1) (q := 4) (by decide) ⟨c, hc, hb1'⟩ with ⟨C1, hC1, hN1⟩
  rcases nat_power_lower_of_real (p := 1) (q := 4) (by decide) ⟨c, hc, hb13'⟩ with ⟨C13, hC13, hN13⟩
  rcases nat_power_lower_of_real (p := 1) (q := 4) (by decide) ⟨c, hc, hb17'⟩ with ⟨C17, hC17, hN17⟩
  set C := max C1 (max C13 C17)
  have hC : 0 < C := lt_of_lt_of_le hC1 (le_max_left _ _)
  refine ⟨five_n_plus_one_three_disjoint_cycles.2.2.2.2.2.2.1,
    ⟨c, hc, hb1', hb13', hb17'⟩,
    ⟨C, hC, ?_, ?_, ?_⟩⟩
  · intro N hN
    have h1' := hN1 N hN
    simp only [pow_one] at h1'
    exact le_trans h1' (Nat.mul_le_mul_right _ (le_max_left _ _))
  · intro N hN
    have h13' := hN13 N hN
    simp only [pow_one] at h13'
    exact le_trans h13' (Nat.mul_le_mul_right _ (le_trans (le_max_left _ _) (le_max_right _ _)))
  · intro N hN
    have h17' := hN17 N hN
    simp only [pow_one] at h17'
    exact le_trans h17' (Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Count of odd integers `1 ≤ w ≤ N` outside the `5n + 1` reach-1 basin `Basin5 1`. -/
noncomputable def nonBasin5OneCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun w => w % 2 = 1 ∧ ¬ Basin5 1 w)).card

/-- Sharp epistemic barrier theorem: a sub-linear reach-1 power-law lower bound coexists with
multiple nontrivial cycles on `5n + 1` — even while `3n + 1` reaches `1` on `≥ c · N^(39/50) ≥ c · N^(3/4)`,
on `5n + 1` the reach-1 basin `Basin5 1` simultaneously obeys `≥ c₅ · N^(1/4)` alongside two
pairwise-disjoint nontrivial-cycle basins `Basin5 13` and `Basin5 17` whose union contributes
at least `2 c₅ · N^(1/4)` non-reach-1 odd integers in `Icc 1 N`. -/
theorem sublinear_reach_one_barrier_on_five_n_plus_one :
    (∃ c₃ : ℝ, 0 < c₃ ∧
      ∀ N : ℕ, N ≥ 1 → c₃ * (N : ℝ) ^ ((39 : ℝ) / 50) ≤ (reachOneCount N : ℝ) ∧
               c₃ * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (reachOneCount N : ℝ)) ∧
    (∃ c₅ : ℝ, 0 < c₅ ∧ ∀ N : ℕ, N ≥ 17 →
      c₅ * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (basin5Count 1 N : ℝ) ∧
      2 * c₅ * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (nonBasin5OneCount N : ℝ)) := by
  classical
  rcases collatz_reaches_one_power_lower_bound_78.1 with ⟨c₃, hc₃, h3⟩
  rcases five_n_plus_one_three_disjoint_power_trees with ⟨hdisj, ⟨c₅, hc₅, hb1, hb13, hb17⟩, _⟩
  refine ⟨⟨c₃, hc₃, ?_⟩, ⟨c₅, hc₅, ?_⟩⟩
  · intro N hN
    have h78 := h3 N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hexp : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) ^ ((39 : ℝ) / 50) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    exact ⟨h78, le_trans (mul_le_mul_of_nonneg_left hexp (le_of_lt hc₃)) h78⟩
  · intro N hN
    refine ⟨hb1 N (by omega), ?_⟩
    set S13 := (Finset.Icc 1 N).filter (Basin5 13)
    set S17 := (Finset.Icc 1 N).filter (Basin5 17)
    set Snon1 := (Finset.Icc 1 N).filter (fun w => w % 2 = 1 ∧ ¬ Basin5 1 w)
    have hdisj_13_17 : Disjoint S13 S17 := by
      rw [Finset.disjoint_left]
      intro w hw13 hw17
      simp only [S13, S17, Finset.mem_filter] at hw13 hw17
      exact (hdisj w).2.2 ⟨hw13.2, hw17.2⟩
    have hunion_sub : S13 ∪ S17 ⊆ Snon1 := by
      intro w hw
      simp only [S13, S17, Snon1, Finset.mem_union, Finset.mem_filter] at hw ⊢
      rcases hw with ⟨hI, hB13⟩ | ⟨hI, hB17⟩
      · exact ⟨hI, hB13.1, fun hB1 => (hdisj w).1 ⟨hB1, hB13⟩⟩
      · exact ⟨hI, hB17.1, fun hB1 => (hdisj w).2.1 ⟨hB1, hB17⟩⟩
    have hcard_le : basin5Count 13 N + basin5Count 17 N ≤ nonBasin5OneCount N := by
      have hnon1_eq : Snon1.card = nonBasin5OneCount N := by
        unfold nonBasin5OneCount
        congr 1
      have h13_eq : basin5Count 13 N = S13.card := by
        unfold basin5Count
        congr 1
      have h17_eq : basin5Count 17 N = S17.card := by
        unfold basin5Count
        congr 1
      calc
        basin5Count 13 N + basin5Count 17 N = S13.card + S17.card := by rw [h13_eq, h17_eq]
        _ = (S13 ∪ S17).card := (Finset.card_union_of_disjoint hdisj_13_17).symm
        _ ≤ Snon1.card := Finset.card_le_card hunion_sub
        _ = nonBasin5OneCount N := hnon1_eq
    have hcard_leR : (basin5Count 13 N : ℝ) + (basin5Count 17 N : ℝ) ≤ (nonBasin5OneCount N : ℝ) := by
      exact_mod_cast hcard_le
    have h13 := hb13 N (by omega)
    have h17 := hb17 N hN
    linarith

end FiveNPlusOneBarrier

end Collatz.Wave19.ReachOnePowerLowerBound

/-! ## Axiom Audit of All Public Theorems -/

#print axioms Collatz.Wave19.ReachOnePowerLowerBound.syracuse_back_step_props
#print axioms Collatz.Wave19.ReachOnePowerLowerBound.syracuse_backward_tree_disjoint
#print axioms Collatz.Wave19.ReachOnePowerLowerBound.reach_tree_lower_bound_of_dp_cert
#print axioms Collatz.Wave19.ReachOnePowerLowerBound.collatz_reaches_one_odd_tree_lower_bound_78
#print axioms Collatz.Wave19.ReachOnePowerLowerBound.collatz_reaches_one_odd_tree_lower_bound
#print axioms Collatz.Wave19.ReachOnePowerLowerBound.collatz_reaches_one_power_lower_bound_78
#print axioms Collatz.Wave19.ReachOnePowerLowerBound.collatz_reaches_one_power_lower_bound_77
#print axioms Collatz.Wave19.ReachOnePowerLowerBound.collatz_reaches_one_power_lower_bound
#print axioms Collatz.Wave19.ReachOnePowerLowerBound.five_n_plus_one_three_disjoint_cycles
#print axioms Collatz.Wave19.ReachOnePowerLowerBound.five_n_plus_one_tree_power_lower_bound
#print axioms Collatz.Wave19.ReachOnePowerLowerBound.five_n_plus_one_three_disjoint_power_trees
#print axioms Collatz.Wave19.ReachOnePowerLowerBound.sublinear_reach_one_barrier_on_five_n_plus_one
