import Collatz.Wave14.DilationInvarianceAndAutomaticity

/-!
# Theory Track T14C: Cobham's 1969 Theorem via Hansel's Syndetic-Gap & Kronecker-Overlap Proof

This file formalizes **Cobham's 1969 Theorem** (`cobham_theorem`): if `p, k ≥ 2` are
multiplicatively independent (`MultIndep p k`) and `u : ℕ → α` is simultaneously `p`-automatic
and `k`-automatic, then `u` is ultimately periodic (`UltimatelyPeriodic u`).

We then instantiate Wave 14G (`Collatz/Wave14/DilationInvarianceAndAutomaticity.lean`) to obtain
**100% unconditional, zero-hypothesis** versions of:
* `conjecture_iff_kAutomatic_unconditional`: `∀ k ≥ 2, Collatz.Conjecture ↔ IsKAutomatic k collatzInd`
* `minus_basins_not_kAutomatic_unconditional`: `∀ k ≥ 2, ¬ IsKAutomatic k (minusInd 1) ∧ ¬ IsKAutomatic k (minusInd 5) ∧ ¬ IsKAutomatic k (minusInd 17)`
* `plus5_basins_not_kAutomatic_unconditional`: `∀ k ≥ 2, ¬ IsKAutomatic k (plus5Ind 1) ∧ ¬ IsKAutomatic k (plus5Ind 19) ∧ ¬ IsKAutomatic k (plus5Ind 23)`
* `t17_not_kAutomatic_unconditional`: `∀ k ≥ 2, ¬ IsKAutomatic k f17`

## Proof Architecture (Elementary Hansel 1982 + Linear Recurrence + Kronecker Overlap)

1. **Section 1 (Closure & MSD-State Automaton):** Affine-progression closure
   (`isKAutomatic_comp_affine`), product/pi closure, and the canonical MSD-state signature
   `msdState k u m : kKernel k u → α`, which has finite range, is right-congruent on aligned
   `k^a`-blocks, and is itself `p`-automatic when `u` is `p`-automatic.
2. **Section 2 (Kronecker Density):** For `MultIndep p k`, `log p / log k` is irrational, so
   Dirichlet pigeonhole yields `a, b ≥ 1` with `0 < a * (log p / log k) - b < ε`, giving full
   density of `{p^a / k^b : a, b ≥ 1}` in `(0, ∞)`.
3. **Section 3 (Hansel's Syndeticity Theorem):** Any infinite set `P : ℕ → Bool` that is both
   `p`-automatic and `k`-automatic is **syndetic** (bounded gaps): unbounded gaps create a
   periodic tower of all-false `k`-blocks `[A * (k^d)^t, B * (k^d)^t)`, while infinitude creates
   a periodic tower of `true`-hitting `p`-blocks `[C * (p^e)^u, D * (p^e)^u)` with `D/C < B/A`,
   which Kronecker density nests inside each other for an immediate contradiction.
4. **Section 4 (Linear Recurrence, Morse–Hedlund, and Overlap Periodicity):**
   * Applying syndeticity to the bi-automatic pair-state sequence `m ↦ (msdState k u m, msdState k u (m+1))`
     yields **linear recurrence**: there exists a single constant `C ≥ 1` such that every
     infinitely-occurring factor of length `L ≥ 1` occurs inside every interval of length `C * L`.
   * If `¬ UltimatelyPeriodic u`, Morse–Hedlund gives for every `P ≥ 1` a right-special factor of
     length `P` whose two distinct `(P + 1)`-extensions both occur infinitely often.
   * Kronecker density with `1 < p^b / k^a < 1 + 1 / (3 * C * R)` plus finite-state pigeonhole on
     `Q_p × Q_k × Q_k` produces `P ≥ 1` and an interval `[x, x + L)` of length `L ≥ C * (P + 1)`
     on which `u (x + i + P) = u (x + i)` for all `i < L`.
5. **Section 5 (`cobham_theorem`):** Both infinitely-occurring `(P + 1)`-extensions of the
   right-special `P`-factor must occur inside `[x, x + L)`, where `u (y + P) = u y` forces their
   final letters to be equal — contradiction!
6. **Section 6:** Unconditional instantiations of all four Wave 14G theorems.
-/

namespace Collatz.Theory.CobhamTheorem

open scoped Classical
open Collatz.Wave14.DilationInvariance

/-! ## Section 1: Closure Properties of `IsKAutomatic` & MSD-State Automaton -/

/-- Post-composition preserves `k`-automaticity. -/
theorem isKAutomatic_comp_left {α β : Type} {k : ℕ} {u : ℕ → α} (Φ : α → β)
    (hauto : IsKAutomatic k u) : IsKAutomatic k (fun n => Φ (u n)) := by
  refine (hauto.image (fun g => fun n => Φ (g n))).subset ?_
  rintro _ ⟨a, r, hr, rfl⟩
  exact ⟨fun n => u (k ^ a * n + r), ⟨a, r, hr, rfl⟩, rfl⟩

/-- Restricting a `k`-automatic sequence (`k ≥ 1`) to any arithmetic progression `A * n + B`
preserves `k`-automaticity. -/
theorem isKAutomatic_comp_affine {α : Type} {k : ℕ} (hk : 1 ≤ k) (A B : ℕ) {u : ℕ → α}
    (hauto : IsKAutomatic k u) : IsKAutomatic k (fun n => u (A * n + B)) := by
  have hS : ((kKernel k u) ×ˢ (Finset.range (A + B + 1) : Set ℕ)).Finite :=
    hauto.prod (Finset.finite_toSet _)
  refine (hS.image (fun p : (ℕ → α) × ℕ => fun n => p.1 (A * n + p.2))).subset ?_
  rintro _ ⟨a, s, hs, rfl⟩
  have hka_pos : 0 < k ^ a := Nat.pow_pos (by omega)
  set c := (A * s + B) / k ^ a
  set r := (A * s + B) % k ^ a
  have hr_lt : r < k ^ a := Nat.mod_lt _ hka_pos
  have hdiv : k ^ a * c + r = A * s + B := Nat.div_add_mod (A * s + B) (k ^ a)
  have hc_lt : c < A + B + 1 := by
    rw [Nat.div_lt_iff_lt_mul hka_pos]
    have h1 : A * s ≤ A * k ^ a := Nat.mul_le_mul_left A (le_of_lt hs)
    have h2 : B ≤ B * k ^ a := Nat.le_mul_of_pos_right B hka_pos
    have h3 : (A + B + 1) * k ^ a = A * k ^ a + B * k ^ a + k ^ a := by ring
    omega
  refine ⟨(fun n => u (k ^ a * n + r), c),
    ⟨⟨a, r, hr_lt, rfl⟩, Finset.mem_coe.mpr (Finset.mem_range.mpr hc_lt)⟩, ?_⟩
  ext n
  dsimp only
  congr 1
  have h4 : k ^ a * (A * n + c) + r = A * (k ^ a * n) + (k ^ a * c + r) := by ring
  rw [h4, hdiv]
  ring

/-- Pairwise product of `k`-automatic sequences is `k`-automatic. -/
theorem isKAutomatic_prod {α β : Type} {k : ℕ} {f : ℕ → α} {g : ℕ → β}
    (hf : IsKAutomatic k f) (hg : IsKAutomatic k g) :
    IsKAutomatic k (fun n => (f n, g n)) := by
  refine ((hf.prod hg).image (fun p : (ℕ → α) × (ℕ → β) => fun n => (p.1 n, p.2 n))).subset ?_
  rintro _ ⟨a, r, hr, rfl⟩
  exact ⟨(fun n => f (k ^ a * n + r), fun n => g (k ^ a * n + r)),
    ⟨⟨a, r, hr, rfl⟩, ⟨a, r, hr, rfl⟩⟩, rfl⟩

/-- Finite dependent/indexed product of `k`-automatic sequences is `k`-automatic. -/
theorem isKAutomatic_pi {ι α : Type} [Fintype ι] {k : ℕ} {F : ι → ℕ → α}
    (hF : ∀ i : ι, IsKAutomatic k (F i)) :
    IsKAutomatic k (fun n i => F i n) := by
  have hpi : (Set.univ.pi (fun i : ι => kKernel k (F i))).Finite :=
    Set.Finite.pi (fun i => hF i)
  refine (hpi.image (fun H : ι → ℕ → α => fun n i => H i n)).subset ?_
  rintro _ ⟨a, r, hr, rfl⟩
  refine ⟨fun i n => F i (k ^ a * n + r), fun i _ => ⟨a, r, hr, rfl⟩, rfl⟩

/-- Canonical MSD-state signature of `m : ℕ` for a `k`-automatic sequence `u`:
maps each kernel section `g ∈ kKernel k u` to `g m`. -/
def msdState {α : Type} (k : ℕ) (u : ℕ → α) (m : ℕ) : ↥(kKernel k u) → α :=
  fun g => g.1 m

theorem mem_kKernel_self {α : Type} (k : ℕ) (u : ℕ → α) : u ∈ kKernel k u :=
  ⟨0, 0, by simp, by ext n; simp⟩

theorem eq_of_msdState_eq {α : Type} {k : ℕ} {u : ℕ → α} {m₁ m₂ : ℕ}
    (h : msdState k u m₁ = msdState k u m₂) : u m₁ = u m₂ :=
  congrFun h ⟨u, mem_kKernel_self k u⟩

theorem finite_range_msdState {α : Type} {k : ℕ} (hk : 2 ≤ k) {u : ℕ → α}
    (hauto : IsKAutomatic k u) : (Set.range (msdState k u)).Finite := by
  have : Fintype ↥(kKernel k u) := hauto.fintype
  have hrange : (Set.range u).Finite := finite_range_of_isKAutomatic hk hauto
  have hpi : (Set.univ.pi (fun _ : ↥(kKernel k u) => Set.range u)).Finite :=
    Set.Finite.pi (fun _ => hrange)
  refine hpi.subset ?_
  rintro _ ⟨m, rfl⟩ ⟨g, a, r, hr, rfl⟩ _
  exact ⟨k ^ a * m + r, rfl⟩

/-- Right congruence of `msdState` on aligned `k^a`-blocks. -/
theorem msdState_block_eq {α : Type} {k : ℕ} {u : ℕ → α} {m₁ m₂ : ℕ}
    (h : msdState k u m₁ = msdState k u m₂) (a r : ℕ) (hr : r < k ^ a) :
    msdState k u (m₁ * k ^ a + r) = msdState k u (m₂ * k ^ a + r) := by
  funext ⟨g, hg⟩
  have hg' : (fun n => g (k ^ a * n + r)) ∈ kKernel k u :=
    kKernel_section_subset hg ⟨a, r, hr, rfl⟩
  have hval := congrFun h ⟨fun n => g (k ^ a * n + r), hg'⟩
  simpa [msdState, mul_comm] using hval

/-- Equal MSD states produce identical aligned `k^a`-blocks in `u`. -/
theorem val_block_eq_of_msdState_eq {α : Type} {k : ℕ} {u : ℕ → α} {m₁ m₂ : ℕ}
    (h : msdState k u m₁ = msdState k u m₂) (a r : ℕ) (hr : r < k ^ a) :
    u (m₁ * k ^ a + r) = u (m₂ * k ^ a + r) :=
  eq_of_msdState_eq (msdState_block_eq h a r hr)

/-- Deterministic one-digit MSD transition on `msdState`. -/
def msdStep {α : Type} (k : ℕ) (u : ℕ → α) (q : ↥(kKernel k u) → α)
    (d : ℕ) (hd : d < k) : ↥(kKernel k u) → α :=
  fun g => q ⟨fun n => g.1 (k * n + d),
    kKernel_section_subset g.2 ⟨1, d, by simpa using hd, by ext n; simp⟩⟩

theorem msdState_mul_add {α : Type} {k : ℕ} {u : ℕ → α} (m d : ℕ) (hd : d < k) :
    msdState k u (k * m + d) = msdStep k u (msdState k u m) d hd := by
  funext g
  rfl

/-- If `u` is `p`-automatic (`p ≥ 1`) and `k`-automatic, then `msdState k u` is `p`-automatic. -/
theorem isKAutomatic_msdState {α : Type} {p k : ℕ} (hp1 : 1 ≤ p) {u : ℕ → α}
    (hp : IsKAutomatic p u) (hk : IsKAutomatic k u) :
    IsKAutomatic p (msdState k u) := by
  have : Fintype ↥(kKernel k u) := hk.fintype
  refine isKAutomatic_pi (F := fun (g : ↥(kKernel k u)) => g.1) (fun ⟨g, hg⟩ => ?_)
  obtain ⟨a, r, -, rfl⟩ := hg
  exact isKAutomatic_comp_affine hp1 (k ^ a) r hp

/-! ## Section 2: Kronecker Density for Multiplicatively Independent Bases -/

theorem multIndep_pow {p k e d : ℕ} (hind : MultIndep p k) (he : 1 ≤ e) (hd : 1 ≤ d) :
    MultIndep (p ^ e) (k ^ d) := by
  refine ⟨?_, ?_, fun i j hi hj heq => ?_⟩
  · calc 2 ≤ p ^ 1 := by simpa using hind.1
      _ ≤ p ^ e := Nat.pow_le_pow_right (by have := hind.1; omega) he
  · calc 2 ≤ k ^ 1 := by simpa using hind.2.1
      _ ≤ k ^ d := Nat.pow_le_pow_right (by have := hind.2.1; omega) hd
  · rw [← pow_mul, ← pow_mul] at heq
    exact hind.2.2 (e * i) (d * j) (Nat.mul_pos he hi) (Nat.mul_pos hd hj) heq

private theorem multIndep_log_ratio_ne_int {p k : ℕ} (hind : MultIndep p k)
    {a : ℕ} (ha : 1 ≤ a) (b : ℤ) :
    (a : ℝ) * (Real.log p / Real.log k) ≠ (b : ℝ) := by
  intro heq
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := hind.1; omega : 1 < p)
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := hind.2.1; omega : 1 < k)
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlk : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  have hpos : (0 : ℝ) < (a : ℝ) * (Real.log p / Real.log k) :=
    mul_pos (by exact_mod_cast ha) (div_pos hlp hlk)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb_int_pos : 0 < b := by exact_mod_cast hb_pos
  set b' : ℕ := b.toNat
  have hb'_eq : (b' : ℤ) = b := Int.toNat_of_nonneg (le_of_lt hb_int_pos)
  have hb'_ge : 1 ≤ b' := by omega
  have hb'_cast : (b' : ℝ) = (b : ℝ) := by exact_mod_cast hb'_eq
  have hmul : (a : ℝ) * Real.log (p : ℝ) = (b' : ℝ) * Real.log (k : ℝ) := by
    rw [hb'_cast, ← heq]
    field_simp [hlk.ne']
  have hlog_eq : Real.log ((p : ℝ) ^ a) = Real.log ((k : ℝ) ^ b') := by
    rw [Real.log_pow, Real.log_pow, hmul]
  have hpow_eq : (p : ℝ) ^ a = (k : ℝ) ^ b' := by
    have hpa : 0 < (p : ℝ) ^ a := pow_pos (by linarith) a
    have hkb : 0 < (k : ℝ) ^ b' := pow_pos (by linarith) b'
    exact Real.log_injOn_pos hpa hkb hlog_eq
  have hnat : p ^ a = k ^ b' := by exact_mod_cast hpow_eq
  exact hind.2.2 a b' ha hb'_ge hnat

/-- For `MultIndep p k` and any `ε > 0`, Dirichlet pigeonhole produces `a, b ≥ 1` with
`0 < a * (log p / log k) - b < ε`. -/
theorem kronecker_small_pos_linear_comb {p k : ℕ} (hind : MultIndep p k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      0 < (a : ℝ) * (Real.log p / Real.log k) - (b : ℝ) ∧
      (a : ℝ) * (Real.log p / Real.log k) - (b : ℝ) < ε := by
  set θ : ℝ := Real.log p / Real.log k
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := hind.1; omega : 1 < p)
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := hind.2.1; omega : 1 < k)
  have hθ : 0 < θ := div_pos (Real.log_pos hp1) (Real.log_pos hk1)
  set ε' : ℝ := min ε (min θ 1)
  have hε' : 0 < ε' := lt_min hε (lt_min hθ zero_lt_one)
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt hε'
  set M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h1M : 1 / (M : ℝ) < ε' := by
    simpa [M] using hN_lt
  -- Map j : Fin (M + 1) to the bucket ⌊M * fract (j * θ)⌋₊ : Fin M
  let bucket : Fin (M + 1) → Fin M := fun j =>
    ⟨⌊(M : ℝ) * Int.fract ((j.1 : ℝ) * θ)⌋₊, by
      have hfr_lt : Int.fract ((j.1 : ℝ) * θ) < 1 := Int.fract_lt_one _
      have hmul : (M : ℝ) * Int.fract ((j.1 : ℝ) * θ) < (M : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg (le_of_lt hM_pos) (Int.fract_nonneg _))).mpr hmul⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨j₁, j₂, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hpair : ∃ u v : ℕ, u < v ∧
      ⌊(M : ℝ) * Int.fract ((u : ℝ) * θ)⌋₊ = ⌊(M : ℝ) * Int.fract ((v : ℝ) * θ)⌋₊ := by
    have hval : ⌊(M : ℝ) * Int.fract ((j₁.1 : ℝ) * θ)⌋₊ =
        ⌊(M : ℝ) * Int.fract ((j₂.1 : ℝ) * θ)⌋₊ := congrArg Fin.val hbeq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j₁.1, j₂.1, hlt, hval⟩
    · exact ⟨j₂.1, j₁.1, hgt, hval.symm⟩
  obtain ⟨u, v, huv, hfl_eq⟩ := hpair
  set c : ℕ := ⌊(M : ℝ) * Int.fract ((u : ℝ) * θ)⌋₊
  have hu_ge : (c : ℝ) ≤ (M : ℝ) * Int.fract ((u : ℝ) * θ) :=
    Nat.floor_le (mul_nonneg (le_of_lt hM_pos) (Int.fract_nonneg _))
  have hu_lt : (M : ℝ) * Int.fract ((u : ℝ) * θ) < (c : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hv_ge : (c : ℝ) ≤ (M : ℝ) * Int.fract ((v : ℝ) * θ) := by
    rw [hfl_eq]; exact Nat.floor_le (mul_nonneg (le_of_lt hM_pos) (Int.fract_nonneg _))
  have hv_lt : (M : ℝ) * Int.fract ((v : ℝ) * θ) < (c : ℝ) + 1 := by
    rw [hfl_eq]; exact Nat.lt_floor_add_one _
  set d : ℕ := v - u
  have hd : 1 ≤ d := by omega
  set e : ℤ := ⌊(v : ℝ) * θ⌋ - ⌊(u : ℝ) * θ⌋
  have hdiff_eq : (d : ℝ) * θ - (e : ℝ) =
      Int.fract ((v : ℝ) * θ) - Int.fract ((u : ℝ) * θ) := by
    have hdv : (d : ℝ) = (v : ℝ) - (u : ℝ) := by
      have : (u + d : ℕ) = v := by omega
      have hcast : ((u + d : ℕ) : ℝ) = (v : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    simp only [Int.fract, e, Int.cast_sub]
    rw [hdv]
    ring
  have hdiff_ne : (d : ℝ) * θ - (e : ℝ) ≠ 0 := by
    intro h0
    exact multIndep_log_ratio_ne_int hind hd e (sub_eq_zero.mp h0)
  have hdiff_lt : (d : ℝ) * θ - (e : ℝ) < 1 / (M : ℝ) := by
    rw [hdiff_eq, lt_div_iff₀ hM_pos]
    nlinarith
  have hdiff_gt : -(1 / (M : ℝ)) < (d : ℝ) * θ - (e : ℝ) := by
    rw [hdiff_eq, neg_lt, lt_div_iff₀ hM_pos]
    nlinarith
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_θ : ε' ≤ θ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε'_le_one : ε' ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  rcases lt_or_gt_of_ne hdiff_ne with hneg | hpos
  · -- Negative case: flip using m = ⌊1 / δ⌋₊
    set δ : ℝ := (e : ℝ) - (d : ℝ) * θ
    have hδ_pos : 0 < δ := by linarith
    have hδ_lt : δ < 1 / (M : ℝ) := by linarith
    have hδ_lt1 : δ < 1 := lt_of_lt_of_le (lt_trans hδ_lt h1M) hε'_le_one
    set m : ℕ := ⌊1 / δ⌋₊
    have hm_ge1 : 1 ≤ m := by
      have h1 : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
      exact Nat.le_floor (by simpa using h1)
    have hm_le : (m : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
    have hm_lt : 1 / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ)
    have hmδ_le : (m : ℝ) * δ ≤ 1 := (le_div_iff₀ hδ_pos).mp hm_le
    have hmδ_gt : 1 < ((m : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp hm_lt
    set a : ℕ := m * d
    have ha : 1 ≤ a := Nat.mul_pos hm_ge1 hd
    set bZ : ℤ := (m : ℤ) * e - 1
    have hval_eq : (a : ℝ) * θ - (bZ : ℝ) = 1 - (m : ℝ) * δ := by
      simp only [a, bZ, δ, Nat.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one]
      ring
    have hval_ne : (a : ℝ) * θ - (bZ : ℝ) ≠ 0 := by
      intro h0
      exact multIndep_log_ratio_ne_int hind ha bZ (sub_eq_zero.mp h0)
    have hval_pos : 0 < (a : ℝ) * θ - (bZ : ℝ) := by
      rw [hval_eq]
      have hne1 : 1 - (m : ℝ) * δ ≠ 0 := by rwa [← hval_eq]
      have hnn : 0 ≤ 1 - (m : ℝ) * δ := by linarith
      exact lt_of_le_of_ne hnn hne1.symm
    have hval_lt : (a : ℝ) * θ - (bZ : ℝ) < ε' := by
      rw [hval_eq]
      have : 1 - (m : ℝ) * δ < δ := by nlinarith
      exact lt_trans this (lt_trans hδ_lt h1M)
    have hbZ_pos : (0 : ℝ) < (bZ : ℝ) := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have : θ ≤ (a : ℝ) * θ := le_mul_of_one_le_left (le_of_lt hθ) ha1
      linarith
    have hbZ_int : 0 < bZ := by exact_mod_cast hbZ_pos
    set b : ℕ := bZ.toNat
    have hb_cast : (b : ℝ) = (bZ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt hbZ_int)
    exact ⟨a, b, ha, by omega, by rw [hb_cast]; exact hval_pos,
      by rw [hb_cast]; exact lt_of_lt_of_le hval_lt hε'_le_ε⟩
  · -- Positive case directly
    have hval_lt : (d : ℝ) * θ - (e : ℝ) < ε' := lt_trans hdiff_lt h1M
    have he_pos : (0 : ℝ) < (e : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have : θ ≤ (d : ℝ) * θ := le_mul_of_one_le_left (le_of_lt hθ) hd1
      linarith
    have he_int : 0 < e := by exact_mod_cast he_pos
    set b : ℕ := e.toNat
    have hb_cast : (b : ℝ) = (e : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt he_int)
    exact ⟨d, b, hd, by omega, by rw [hb_cast]; exact hpos,
      by rw [hb_cast]; exact lt_of_lt_of_le hval_lt hε'_le_ε⟩

/-- **Kronecker Density:** For `MultIndep p k` and any `0 < α < β`, there exist `a, b ≥ 1`
with `α < p^a / k^b < β`. -/
theorem kronecker_density_pow_ratio {p k : ℕ} (hind : MultIndep p k)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      α < (p : ℝ) ^ a / (k : ℝ) ^ b ∧ (p : ℝ) ^ a / (k : ℝ) ^ b < β := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := hind.1; omega : 1 < p)
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := hind.2.1; omega : 1 < k)
  have hlk : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  set x : ℝ := Real.log α / Real.log k
  set y : ℝ := Real.log β / Real.log k
  have hxy : x < y := div_lt_div_of_pos_right (Real.log_lt_log hα hαβ) hlk
  obtain ⟨a₀, b₀, ha₀, hb₀, hη_pos, hη_lt⟩ := kronecker_small_pos_linear_comb hind (sub_pos.mpr hxy)
  set η : ℝ := (a₀ : ℝ) * (Real.log p / Real.log k) - (b₀ : ℝ)
  set c : ℕ := max 1 (⌊-x⌋₊ + 1)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hxc_pos : 0 < x + (c : ℝ) := by
    have h1 : -x < (⌊-x⌋₊ + 1 : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one (-x)
    have h2 : (⌊-x⌋₊ + 1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast le_max_right 1 (⌊-x⌋₊ + 1)
    linarith
  set m : ℕ := ⌊(x + (c : ℝ)) / η⌋₊ + 1
  have hm1 : 1 ≤ m := by omega
  have hm_gt : (x + (c : ℝ)) / η < (m : ℝ) := by
    simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((x + (c : ℝ)) / η)
  have hm_le : (m : ℝ) ≤ (x + (c : ℝ)) / η + 1 := by
    have hfl : (⌊(x + (c : ℝ)) / η⌋₊ : ℝ) ≤ (x + (c : ℝ)) / η :=
      Nat.floor_le (div_nonneg (le_of_lt hxc_pos) (le_of_lt hη_pos))
    simpa [m, Nat.cast_add, Nat.cast_one] using add_le_add_right hfl 1
  have hmη_gt : x + (c : ℝ) < (m : ℝ) * η := (div_lt_iff₀ hη_pos).mp hm_gt
  have hmη_lt : (m : ℝ) * η < y + (c : ℝ) := by
    have h1 : (m : ℝ) * η ≤ x + (c : ℝ) + η := by
      have := mul_le_mul_of_nonneg_right hm_le (le_of_lt hη_pos)
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hη_pos.ne'] at this
    linarith
  set a : ℕ := m * a₀
  set b : ℕ := m * b₀ + c
  have ha : 1 ≤ a := Nat.mul_pos hm1 ha₀
  have hb : 1 ≤ b := by omega
  have hlog_eq : Real.log ((p : ℝ) ^ a / (k : ℝ) ^ b) = ((m : ℝ) * η - (c : ℝ)) * Real.log k := by
    have hpa : (p : ℝ) ^ a ≠ 0 := pow_ne_zero a (by linarith)
    have hkb : (k : ℝ) ^ b ≠ 0 := pow_ne_zero b (by linarith)
    rw [Real.log_div hpa hkb, Real.log_pow, Real.log_pow]
    simp only [a, b, η, Nat.cast_mul, Nat.cast_add]
    field_simp [hlk.ne']
    ring
  have hlog_gt : Real.log α < Real.log ((p : ℝ) ^ a / (k : ℝ) ^ b) := by
    rw [hlog_eq]
    have h1 : x * Real.log k < ((m : ℝ) * η - (c : ℝ)) * Real.log k :=
      mul_lt_mul_of_pos_right (by linarith) hlk
    rwa [show x * Real.log k = Real.log α by dsimp [x]; exact div_mul_cancel₀ _ hlk.ne'] at h1
  have hlog_lt : Real.log ((p : ℝ) ^ a / (k : ℝ) ^ b) < Real.log β := by
    rw [hlog_eq]
    have h1 : ((m : ℝ) * η - (c : ℝ)) * Real.log k < y * Real.log k :=
      mul_lt_mul_of_pos_right (by linarith) hlk
    rwa [show y * Real.log k = Real.log β by dsimp [y]; exact div_mul_cancel₀ _ hlk.ne'] at h1
  have hrat_pos : 0 < (p : ℝ) ^ a / (k : ℝ) ^ b :=
    div_pos (pow_pos (by linarith) a) (pow_pos (by linarith) b)
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · rw [← Real.exp_log hα, ← Real.exp_log hrat_pos]
    exact Real.exp_lt_exp.mpr hlog_gt
  · rw [← Real.exp_log hrat_pos, ← Real.exp_log (lt_trans hα hαβ)]
    exact Real.exp_lt_exp.mpr hlog_lt

/-! ## Section 3: Hansel's Syndeticity Theorem for Bi-Automatic Infinite Sets -/

/-- Set of MSD states reached inside the aligned `k^a`-block `[m * k^a, (m + 1) * k^a)`. -/
private def reachSet {α : Type} (k : ℕ) (u : ℕ → α) (m a : ℕ) : Set (↥(kKernel k u) → α) :=
  {q | ∃ r < k ^ a, msdState k u (m * k ^ a + r) = q}

private theorem reachSet_subset_range {α : Type} (k : ℕ) (u : ℕ → α) (m a : ℕ) :
    reachSet k u m a ⊆ Set.range (msdState k u) := by
  rintro q ⟨r, -, rfl⟩
  exact ⟨m * k ^ a + r, rfl⟩

private theorem reachSet_succ_eq {α : Type} {k : ℕ} (hk : 1 ≤ k) (u : ℕ → α) (m a : ℕ) :
    reachSet k u m (a + 1) =
      {q | ∃ q' ∈ reachSet k u m a, ∃ (d : ℕ) (hd : d < k), msdStep k u q' d hd = q} := by
  ext q
  constructor
  · rintro ⟨r', hr', rfl⟩
    have hk_pos : 0 < k := by omega
    set r := r' / k
    set d := r' % k
    have hd : d < k := Nat.mod_lt r' hk_pos
    have hr : r < k ^ a := by
      rw [Nat.div_lt_iff_lt_mul hk_pos]
      simpa [pow_succ, mul_comm] using hr'
    have hdiv : k * r + d = r' := Nat.div_add_mod r' k
    refine ⟨msdState k u (m * k ^ a + r), ⟨r, hr, rfl⟩, d, hd, ?_⟩
    rw [← msdState_mul_add _ d hd]
    congr 1
    calc k * (m * k ^ a + r) + d = m * (k ^ a * k) + (k * r + d) := by ring
      _ = m * k ^ (a + 1) + r' := by rw [pow_succ, hdiv]
  · rintro ⟨_, ⟨r, hr, rfl⟩, d, hd, rfl⟩
    refine ⟨k * r + d, ?_, ?_⟩
    · have hmul : k * r + k ≤ k * k ^ a := by
        calc k * r + k = k * (r + 1) := by ring
          _ ≤ k * k ^ a := Nat.mul_le_mul_left k hr
      rw [pow_succ']
      omega
    · rw [← msdState_mul_add _ d hd]
      congr 1
      rw [pow_succ']
      ring

private theorem reachSet_add_eq {α : Type} {k : ℕ} (hk : 1 ≤ k) (u : ℕ → α) (m : ℕ)
    {a₁ a₂ : ℕ} (heq : reachSet k u m a₁ = reachSet k u m a₂) (s : ℕ) :
    reachSet k u m (a₁ + s) = reachSet k u m (a₂ + s) := by
  induction s with
  | zero => simpa using heq
  | succ s ih =>
    rw [← add_assoc, ← add_assoc, reachSet_succ_eq hk, reachSet_succ_eq hk, ih]

private theorem reachSet_periodic {α : Type} {k : ℕ} (hk : 1 ≤ k) (u : ℕ → α) (m : ℕ)
    {a₁ d : ℕ} (heq : reachSet k u m a₁ = reachSet k u m (a₁ + d)) :
    ∀ t : ℕ, reachSet k u m (a₁ + t * d) = reachSet k u m a₁ := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : a₁ + (t + 1) * d = (a₁ + d) + t * d := by ring
    rw [h1, ← reachSet_add_eq hk u m heq (t * d), ih]

/-- **Hansel's Syndeticity Theorem (Part A):**
If `MultIndep p k` and `P : ℕ → Bool` is both `p`-automatic and `k`-automatic with
`{n | P n = true}` infinite, then `{n | P n = true}` is syndetic (bounded gaps). -/
theorem syndetic_of_biAutomatic {p k : ℕ} (hind : MultIndep p k) {P : ℕ → Bool}
    (hp : IsKAutomatic p P) (hk : IsKAutomatic k P) (hinf : {n : ℕ | P n = true}.Infinite) :
    ∃ G : ℕ, 0 < G ∧ ∀ x : ℕ, ∃ n : ℕ, x ≤ n ∧ n < x + G ∧ P n = true := by
  by_contra hnot
  push Not at hnot
  have hgap : ∀ G : ℕ, 0 < G → ∃ x : ℕ, ∀ n : ℕ, x ≤ n → n < x + G → P n = false := by
    intro G hG
    obtain ⟨x, hx⟩ := hnot G hG
    refine ⟨x, fun n h1 h2 => ?_⟩
    have := hx n h1 h2
    cases hPn : P n <;> simp_all
  -- Step 1 (Base k): extract a periodic tower of all-false k-blocks [A * (k^d)^t, B * (k^d)^t)
  have hQk_fin : (Set.range (msdState k P)).Finite := finite_range_msdState hind.2.1 hk
  let rep : ↥(Set.range (msdState k P)) → ℕ := fun q => Classical.choose q.2
  have hrep : ∀ q : ↥(Set.range (msdState k P)), msdState k P (rep q) = q.1 :=
    fun q => Classical.choose_spec q.2
  have hFk_fin : (Set.range rep).Finite := by
    have : Fintype ↥(Set.range (msdState k P)) := hQk_fin.fintype
    exact Set.finite_range rep
  have hbase_k : ∀ a : ℕ, ∃ m₀ ∈ Set.range rep, ∀ r < k ^ a, P (m₀ * k ^ a + r) = false := by
    intro a
    have hka_pos : 0 < k ^ a := Nat.pow_pos (by have := hind.2.1; omega)
    obtain ⟨x, hx⟩ := hgap (2 * k ^ a) (by omega)
    set m := x / k ^ a + 1
    have hxm : x < m * k ^ a := by
      dsimp [m]
      have hdiv := Nat.div_add_mod x (k ^ a)
      have hmod := Nat.mod_lt x hka_pos
      have : (x / k ^ a + 1) * k ^ a = k ^ a * (x / k ^ a) + k ^ a := by ring
      omega
    have hm2 : (m + 1) * k ^ a ≤ x + 2 * k ^ a := by
      dsimp [m]
      have hle : x / k ^ a * k ^ a ≤ x := Nat.div_mul_le_self x (k ^ a)
      have : (x / k ^ a + 1 + 1) * k ^ a = x / k ^ a * k ^ a + 2 * k ^ a := by ring
      omega
    let q : ↥(Set.range (msdState k P)) := ⟨msdState k P m, ⟨m, rfl⟩⟩
    refine ⟨rep q, ⟨q, rfl⟩, fun r hr => ?_⟩
    rw [val_block_eq_of_msdState_eq (hrep q) a r hr]
    exact hx (m * k ^ a + r) (by omega) (by
      have : m * k ^ a + r < (m + 1) * k ^ a := by
        have : (m + 1) * k ^ a = m * k ^ a + k ^ a := by ring
        omega
      omega)
  -- Pigeonhole on m₀ ∈ Set.range rep over all a : ℕ
  let pickM : ℕ → ↥(Set.range rep) := fun a =>
    ⟨Classical.choose (hbase_k a), (Classical.choose_spec (hbase_k a)).1⟩
  have : Fintype ↥(Set.range rep) := hFk_fin.fintype
  obtain ⟨⟨m₀, hm₀_mem⟩, hm₀_inf⟩ := Finite.exists_infinite_fiber pickM
  have hm₀_set_inf : (pickM ⁻¹' {⟨m₀, hm₀_mem⟩}).Infinite := Set.infinite_coe_iff.mp hm₀_inf
  have hm₀_false : ∀ a ∈ pickM ⁻¹' {⟨m₀, hm₀_mem⟩}, ∀ r < k ^ a, P (m₀ * k ^ a + r) = false := by
    intro a ha
    have heq : Classical.choose (hbase_k a) = m₀ := congrArg Subtype.val ha
    rw [← heq]
    exact (Classical.choose_spec (hbase_k a)).2
  set Sk : Set ℕ := {a : ℕ | ∀ r < k ^ a, P (m₀ * k ^ a + r) = false}
  have hSk_inf : Sk.Infinite := hm₀_set_inf.mono (fun a ha => hm₀_false a ha)
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra hm0
    have hm0' : m₀ = 0 := by omega
    subst hm0'
    obtain ⟨n, hn⟩ := hinf.nonempty
    obtain ⟨a, haSk, hna⟩ := hSk_inf.exists_gt n
    have hn_lt : n < k ^ a := lt_trans hna (Nat.lt_pow_self (by have := hind.2.1; omega : 1 < k))
    have hfalse := haSk n hn_lt
    simp only [zero_mul, zero_add] at hfalse
    have htrue : P n = true := hn
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  -- Subset-automaton pigeonhole on reachSet k P m₀ over Sk
  have hPk_fin : (Set.powerset (Set.range (msdState k P))).Finite := hQk_fin.powerset
  have hSk_pair : ∃ a₁ a₂ : ℕ, a₁ ∈ Sk ∧ a₂ ∈ Sk ∧ a₁ < a₂ ∧
      reachSet k P m₀ a₁ = reachSet k P m₀ a₂ := by
    let f : ↥Sk → ↥(Set.powerset (Set.range (msdState k P))) :=
      fun a => ⟨reachSet k P m₀ a.1, reachSet_subset_range k P m₀ a.1⟩
    have : Fintype ↥(Set.powerset (Set.range (msdState k P))) := hPk_fin.fintype
    have : Infinite ↥Sk := hSk_inf.to_subtype
    obtain ⟨⟨a₁, h1⟩, ⟨a₂, h2⟩, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hreq : reachSet k P m₀ a₁ = reachSet k P m₀ a₂ := congrArg Subtype.val heq
    have hne' : a₁ ≠ a₂ := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact ⟨a₁, a₂, h1, h2, hlt, hreq⟩
    · exact ⟨a₂, a₁, h2, h1, hgt, hreq.symm⟩
  obtain ⟨a₁, a₂, ha₁Sk, -, ha₁₂, hreq_k⟩ := hSk_pair
  set d : ℕ := a₂ - a₁
  have hd_pos : 1 ≤ d := by omega
  have hper_k : ∀ t : ℕ, reachSet k P m₀ (a₁ + t * d) = reachSet k P m₀ a₁ :=
    reachSet_periodic (by have := hind.2.1; omega) P m₀ (by
      rwa [show a₁ + d = a₂ by omega])
  set A : ℕ := m₀ * k ^ a₁
  set B : ℕ := (m₀ + 1) * k ^ a₁
  set k' : ℕ := k ^ d
  have hA_pos : 0 < A := Nat.mul_pos (by omega) (Nat.pow_pos (by have := hind.2.1; omega))
  have hAB : A < B := by
    have hka1 : 0 < k ^ a₁ := Nat.pow_pos (by have := hind.2.1; omega)
    dsimp [A, B]; rw [add_mul, one_mul]; omega
  have hfalse_tower : ∀ t n : ℕ, A * k' ^ t ≤ n → n < B * k' ^ t → P n = false := by
    intro t n hn1 hn2
    have hA_eq : A * k' ^ t = m₀ * k ^ (a₁ + t * d) := by
      dsimp [A, k']; rw [pow_add, ← pow_mul, mul_comm d t, mul_assoc]
    have hB_eq : B * k' ^ t = m₀ * k ^ (a₁ + t * d) + k ^ (a₁ + t * d) := by
      dsimp [B, k']; rw [pow_add, ← pow_mul, mul_comm d t]; ring
    set r := n - m₀ * k ^ (a₁ + t * d)
    have hr_lt : r < k ^ (a₁ + t * d) := by omega
    have hn_eq : n = m₀ * k ^ (a₁ + t * d) + r := by omega
    have hmem : msdState k P n ∈ reachSet k P m₀ a₁ := by
      rw [← hper_k t]
      exact ⟨r, hr_lt, by rw [← hn_eq]⟩
    obtain ⟨r₁, hr₁, hst_eq⟩ := hmem
    rw [← eq_of_msdState_eq hst_eq]
    exact ha₁Sk r₁ hr₁
  -- Step 2 (Base p): extract a periodic tower of true-hitting p-blocks [C * (p^e)^u, D * (p^e)^u)
  set L : ℕ := A + 2
  have hL_ge : 1 ≤ L := by omega
  have hratio_bound : ∀ r : ℕ, p ^ (L - 1) ≤ r → A * (r + 1) < B * r := by
    intro r hr
    have hpL : A < p ^ (L - 1) := by
      have : L - 1 = A + 1 := by omega
      rw [this]
      exact lt_trans (Nat.lt_succ_self A) (Nat.lt_pow_self (by have := hind.1; omega : 1 < p))
    have hBA : 1 ≤ B - A := by omega
    have h1 : A < r := lt_of_lt_of_le hpL hr
    have h2 : A * (r + 1) = A * r + A := by ring
    have h3 : B * r = A * r + (B - A) * r := by
      rw [← add_mul, Nat.add_sub_of_le (le_of_lt hAB)]
    have h4 : r ≤ (B - A) * r := Nat.le_mul_of_pos_left r hBA
    omega
  set Tbig : Set ℕ := {n : ℕ | p ^ L ≤ n ∧ P n = true}
  have hTbig_inf : Tbig.Infinite := by
    have hdiff : ({n : ℕ | P n = true} \ Set.Iio (p ^ L)).Infinite :=
      hinf.sdiff (Set.finite_Iio (p ^ L))
    refine hdiff.mono ?_
    rintro n ⟨hPn, hge⟩
    exact ⟨not_lt.mp hge, hPn⟩
  have hprefix : ∀ n : ℕ, p ^ L ≤ n →
      ∃ r s : ℕ, p ^ (L - 1) ≤ r ∧ r < p ^ L ∧ r * p ^ s ≤ n ∧ n < (r + 1) * p ^ s := by
    intro n hn
    have hp1 : 1 < p := by have := hind.1; omega
    set e := Nat.log p n
    have he_ge : L ≤ e := Nat.le_log_of_pow_le hp1 hn
    have hn0 : n ≠ 0 := by
      have : 0 < p ^ L := Nat.pow_pos (by omega)
      omega
    have hpow_le : p ^ e ≤ n := Nat.pow_log_le_self p hn0
    have hpow_lt : n < p ^ (e + 1) := Nat.lt_pow_succ_log_self hp1 n
    set s := e - (L - 1)
    have hs_eq : (L - 1) + s = e := by omega
    have hs_eq2 : L + s = e + 1 := by omega
    have hps_pos : 0 < p ^ s := Nat.pow_pos (by omega)
    set r := n / p ^ s
    refine ⟨r, s, ?_, ?_, ?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le hps_pos, ← pow_add, hs_eq]
      exact hpow_le
    · rw [Nat.div_lt_iff_lt_mul hps_pos, ← pow_add, hs_eq2]
      exact hpow_lt
    · exact Nat.div_mul_le_self n (p ^ s)
    · have hdiv := Nat.div_add_mod n (p ^ s)
      have hmod := Nat.mod_lt n hps_pos
      have : (r + 1) * p ^ s = p ^ s * (n / p ^ s) + p ^ s := by dsimp [r]; ring
      omega
  -- Pigeonhole on r ∈ [p^(L-1), p^L) over Tbig
  let pickR : ↥Tbig → ↥(Finset.Ico (p ^ (L - 1)) (p ^ L) : Set ℕ) := fun n =>
    ⟨Classical.choose (hprefix n.1 n.2.1), by
      obtain ⟨s, hr1, hr2, -, -⟩ := Classical.choose_spec (hprefix n.1 n.2.1)
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hr1, hr2⟩)⟩
  have : Infinite ↥Tbig := hTbig_inf.to_subtype
  have : Fintype ↥(Finset.Ico (p ^ (L - 1)) (p ^ L) : Set ℕ) :=
    (Finset.finite_toSet _).fintype
  obtain ⟨⟨r₀, hr₀_mem⟩, hr₀_inf⟩ := Finite.exists_infinite_fiber pickR
  have hr₀_set_inf : (pickR ⁻¹' {⟨r₀, hr₀_mem⟩}).Infinite := Set.infinite_coe_iff.mp hr₀_inf
  have hr₀_ge : p ^ (L - 1) ≤ r₀ := (Finset.mem_Ico.mp (Finset.mem_coe.mp hr₀_mem)).1
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (Nat.pow_pos (by have := hind.1; omega)) hr₀_ge
  set Sp : Set ℕ := {s : ℕ | ∃ j < p ^ s, P (r₀ * p ^ s + j) = true}
  have hSp_inf : Sp.Infinite := by
    by_contra hSp_fin
    rw [Set.not_infinite] at hSp_fin
    -- Every n in pickR ⁻¹' {r₀} lies in [r₀ * p^s, (r₀+1) * p^s) for some s ∈ Sp,
    -- which would make pickR ⁻¹' {r₀} finite!
    have hsub : Subtype.val '' (pickR ⁻¹' {⟨r₀, hr₀_mem⟩}) ⊆
        ⋃ s ∈ Sp, Set.Iio ((r₀ + 1) * p ^ s) := by
      rintro _ ⟨⟨n, hnL, hPn⟩, hfib, rfl⟩
      have heq : Classical.choose (hprefix n hnL) = r₀ := congrArg Subtype.val hfib
      obtain ⟨s, -, -, hle, hlt⟩ := Classical.choose_spec (hprefix n hnL)
      rw [heq] at hle hlt
      have hsSp : s ∈ Sp := by
        refine ⟨n - r₀ * p ^ s, ?_, ?_⟩
        · have : (r₀ + 1) * p ^ s = r₀ * p ^ s + p ^ s := by ring
          omega
        · rw [show r₀ * p ^ s + (n - r₀ * p ^ s) = n by omega]
          exact hPn
      exact Set.mem_biUnion hsSp hlt
    have hunion_fin : (⋃ s ∈ Sp, Set.Iio ((r₀ + 1) * p ^ s)).Finite :=
      hSp_fin.biUnion (fun s _ => Set.finite_Iio _)
    have himg_inf : (Subtype.val '' (pickR ⁻¹' {⟨r₀, hr₀_mem⟩})).Infinite :=
      hr₀_set_inf.image (Subtype.val_injective.injOn)
    exact himg_inf (hunion_fin.subset hsub)
  -- Subset-automaton pigeonhole on reachSet p P r₀ over Sp
  have hQp_fin : (Set.range (msdState p P)).Finite := finite_range_msdState hind.1 hp
  have hPp_fin : (Set.powerset (Set.range (msdState p P))).Finite := hQp_fin.powerset
  have hSp_pair : ∃ s₁ s₂ : ℕ, s₁ ∈ Sp ∧ s₂ ∈ Sp ∧ s₁ < s₂ ∧
      reachSet p P r₀ s₁ = reachSet p P r₀ s₂ := by
    let f : ↥Sp → ↥(Set.powerset (Set.range (msdState p P))) :=
      fun s => ⟨reachSet p P r₀ s.1, reachSet_subset_range p P r₀ s.1⟩
    have : Fintype ↥(Set.powerset (Set.range (msdState p P))) := hPp_fin.fintype
    have : Infinite ↥Sp := hSp_inf.to_subtype
    obtain ⟨⟨s₁, h1⟩, ⟨s₂, h2⟩, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hreq : reachSet p P r₀ s₁ = reachSet p P r₀ s₂ := congrArg Subtype.val heq
    have hne' : s₁ ≠ s₂ := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact ⟨s₁, s₂, h1, h2, hlt, hreq⟩
    · exact ⟨s₂, s₁, h2, h1, hgt, hreq.symm⟩
  obtain ⟨s₁, s₂, hs₁Sp, -, hs₁₂, hreq_p⟩ := hSp_pair
  set e : ℕ := s₂ - s₁
  have he_pos : 1 ≤ e := by omega
  have hper_p : ∀ u : ℕ, reachSet p P r₀ (s₁ + u * e) = reachSet p P r₀ s₁ :=
    reachSet_periodic (by have := hind.1; omega) P r₀ (by
      rwa [show s₁ + e = s₂ by omega])
  set C : ℕ := r₀ * p ^ s₁
  set D : ℕ := (r₀ + 1) * p ^ s₁
  set p' : ℕ := p ^ e
  have hC_pos : 0 < C := Nat.mul_pos hr₀_pos (Nat.pow_pos (by have := hind.1; omega))
  have hD_pos : 0 < D := Nat.mul_pos (by omega) (Nat.pow_pos (by have := hind.1; omega))
  have htrue_tower : ∀ u : ℕ, ∃ n : ℕ, C * p' ^ u ≤ n ∧ n < D * p' ^ u ∧ P n = true := by
    intro u
    obtain ⟨j₁, hj₁, hPj₁⟩ := hs₁Sp
    have hmem : msdState p P (r₀ * p ^ s₁ + j₁) ∈ reachSet p P r₀ (s₁ + u * e) := by
      rw [hper_p u]
      exact ⟨j₁, hj₁, rfl⟩
    obtain ⟨j, hj, hst_eq⟩ := hmem
    refine ⟨r₀ * p ^ (s₁ + u * e) + j, ?_, ?_, ?_⟩
    · have hC_eq : C * p' ^ u = r₀ * p ^ (s₁ + u * e) := by
        dsimp [C, p']; rw [pow_add, ← pow_mul, mul_comm e u, mul_assoc]
      omega
    · have hD_eq : D * p' ^ u = r₀ * p ^ (s₁ + u * e) + p ^ (s₁ + u * e) := by
        dsimp [D, p']; rw [pow_add, ← pow_mul, mul_comm e u]; ring
      omega
    · rw [eq_of_msdState_eq hst_eq]
      exact hPj₁
  -- Step 3 (Kronecker density): nest [C * p'^u, D * p'^u) inside [A * k'^t, B * k'^t)
  have hind' : MultIndep p' k' := multIndep_pow hind he_pos hd_pos
  have hAC_pos : (0 : ℝ) < (A : ℝ) / (C : ℝ) := div_pos (by exact_mod_cast hA_pos) (by exact_mod_cast hC_pos)
  have hAC_lt_BD : (A : ℝ) / (C : ℝ) < (B : ℝ) / (D : ℝ) := by
    rw [div_lt_div_iff₀ (by exact_mod_cast hC_pos) (by exact_mod_cast hD_pos)]
    have hnat : A * D < B * C := by
      dsimp [C, D]
      have h1 := hratio_bound r₀ hr₀_ge
      have hps : 0 < p ^ s₁ := Nat.pow_pos (by have := hind.1; omega)
      calc A * ((r₀ + 1) * p ^ s₁) = (A * (r₀ + 1)) * p ^ s₁ := by ring
        _ < (B * r₀) * p ^ s₁ := Nat.mul_lt_mul_of_pos_right h1 hps
        _ = B * (r₀ * p ^ s₁) := by ring
    exact_mod_cast hnat
  obtain ⟨u, t, -, -, hlow, hhigh⟩ := kronecker_density_pow_ratio hind' hAC_pos hAC_lt_BD
  have hkt_pos : (0 : ℝ) < (k' : ℝ) ^ t := pow_pos (by exact_mod_cast (by have := hind'.2.1; omega : 0 < k')) t
  have hlow_nat : A * k' ^ t < C * p' ^ u := by
    have h1 : (A : ℝ) * (k' : ℝ) ^ t < (C : ℝ) * (p' : ℝ) ^ u := by
      have := (div_lt_div_iff₀ (by exact_mod_cast hC_pos : (0 : ℝ) < C) hkt_pos).mp hlow
      linarith
    exact_mod_cast h1
  have hhigh_nat : D * p' ^ u < B * k' ^ t := by
    have h1 : (D : ℝ) * (p' : ℝ) ^ u < (B : ℝ) * (k' : ℝ) ^ t := by
      have := (div_lt_div_iff₀ hkt_pos (by exact_mod_cast hD_pos : (0 : ℝ) < D)).mp hhigh
      linarith
    exact_mod_cast h1
  obtain ⟨n, hn1, hn2, htrue⟩ := htrue_tower u
  have hfalse : P n = false := hfalse_tower t n (by omega) (by omega)
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

/-! ## Section 4: Linear Recurrence, Morse–Hedlund, and Overlap Periodicity -/

/-- **Linear Recurrence of Bi-Automatic Sequences:**
There is a single constant `C ≥ 1` such that every infinitely-occurring factor of length `L ≥ 1`
in a `(p, k)`-automatic sequence (`MultIndep p k`) occurs inside every interval `[x, x + C * L)`. -/
theorem linear_recurrence_of_biAutomatic {α : Type} {p k : ℕ} (hind : MultIndep p k)
    {u : ℕ → α} (hp : IsKAutomatic p u) (hk : IsKAutomatic k u) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L → ∀ a : ℕ,
      {b : ℕ | ∀ i < L, u (b + i) = u (a + i)}.Infinite →
      ∀ x : ℕ, ∃ b : ℕ, x ≤ b ∧ b + L ≤ x + C * L ∧ ∀ i < L, u (b + i) = u (a + i) := by
  let pairState : ℕ → (↥(kKernel k u) → α) × (↥(kKernel k u) → α) :=
    fun m => (msdState k u m, msdState k u (m + 1))
  have hp_msd : IsKAutomatic p (msdState k u) := isKAutomatic_msdState (by have := hind.1; omega) hp hk
  have hk_msd : IsKAutomatic k (msdState k u) := isKAutomatic_msdState (by have := hind.2.1; omega) hk hk
  have hp_pair : IsKAutomatic p pairState :=
    isKAutomatic_prod hp_msd (by
      have := isKAutomatic_comp_affine (by have := hind.1; omega) 1 1 hp_msd
      simpa [one_mul] using this)
  have hk_pair : IsKAutomatic k pairState :=
    isKAutomatic_prod hk_msd (by
      have := isKAutomatic_comp_affine (by have := hind.2.1; omega) 1 1 hk_msd
      simpa [one_mul] using this)
  have hR_fin : (Set.range pairState).Finite := finite_range_of_isKAutomatic hind.2.1 hk_pair
  -- For each pair-state q occurring infinitely often, get its syndeticity gap G_q
  let gapOf : ↥(Set.range pairState) → ℕ := fun q =>
    if h : {m : ℕ | pairState m = q.1}.Infinite then
      Classical.choose (syndetic_of_biAutomatic hind
        (isKAutomatic_comp_left (fun s => decide (s = q.1)) hp_pair)
        (isKAutomatic_comp_left (fun s => decide (s = q.1)) hk_pair)
        (by simpa [decide_eq_true_eq] using h))
    else 1
  have hgapOf : ∀ q : ↥(Set.range pairState), {m : ℕ | pairState m = q.1}.Infinite →
      ∀ m₀ : ℕ, ∃ m : ℕ, m₀ ≤ m ∧ m < m₀ + gapOf q ∧ pairState m = q.1 := by
    intro q hq m₀
    dsimp [gapOf]
    simp only [hq, ↓reduceDIte]
    have hspec := Classical.choose_spec (syndetic_of_biAutomatic hind
      (isKAutomatic_comp_left (fun s => decide (s = q.1)) hp_pair)
      (isKAutomatic_comp_left (fun s => decide (s = q.1)) hk_pair)
      (by simpa [decide_eq_true_eq] using hq))
    obtain ⟨m, hm1, hm2, hdec⟩ := hspec.2 m₀
    exact ⟨m, hm1, hm2, by simpa [decide_eq_true_eq] using hdec⟩
  have : Fintype ↥(Set.range pairState) := hR_fin.fintype
  set Gstar : ℕ := Finset.univ.sup gapOf + 1
  set C : ℕ := k * (Gstar + 3)
  have hC : 1 ≤ C := Nat.mul_pos (by have := hind.2.1; omega) (by omega)
  refine ⟨C, hC, fun L hL a hSw x => ?_⟩
  have hk1 : 1 < k := by have := hind.2.1; omega
  set e : ℕ := Nat.log k L + 1
  have hL_lt : L < k ^ e := Nat.lt_pow_succ_log_self hk1 L
  have hke_le : k ^ e ≤ k * L := by
    have hpow_le : k ^ Nat.log k L ≤ L := Nat.pow_log_le_self k (by omega)
    calc k ^ e = k * k ^ Nat.log k L := by rw [pow_succ']
      _ ≤ k * L := Nat.mul_le_mul_left k hpow_le
  have hke_pos : 0 < k ^ e := Nat.pow_pos (by omega)
  -- Pigeonhole on (pairState (b / k^e), b % k^e) over b ∈ Sw
  set Sw : Set ℕ := {b : ℕ | ∀ i < L, u (b + i) = u (a + i)}
  let tag : ↥Sw → ↥(Set.range pairState) × Fin (k ^ e) := fun b =>
    (⟨pairState (b.1 / k ^ e), ⟨b.1 / k ^ e, rfl⟩⟩, ⟨b.1 % k ^ e, Nat.mod_lt b.1 hke_pos⟩)
  have : Infinite ↥Sw := hSw.to_subtype
  obtain ⟨⟨q, ⟨r₀, hr₀⟩⟩, hfib_inf⟩ := Finite.exists_infinite_fiber tag
  have hfib_set_inf : (tag ⁻¹' {(q, ⟨r₀, hr₀⟩)}).Infinite := Set.infinite_coe_iff.mp hfib_inf
  -- Pick one witness b₁ in the fiber
  obtain ⟨⟨b₁, hb₁_mem⟩, hb₁_fib⟩ := hfib_set_inf.nonempty
  have hb₁_pair : pairState (b₁ / k ^ e) = q.1 := by
    have := congrArg (fun p => p.1.1) hb₁_fib; simpa [tag] using this
  have hb₁_mod : b₁ % k ^ e = r₀ := by
    have := congrArg (fun p => p.2.1) hb₁_fib; simpa [tag] using this
  set m₁ := b₁ / k ^ e
  have hb₁_eq : b₁ = m₁ * k ^ e + r₀ := by
    have := Nat.div_add_mod b₁ (k ^ e)
    rw [hb₁_mod] at this
    dsimp [m₁]; linarith
  -- Show {m | pairState m = q.1} is infinite (b ↦ b / k^e is injective on the fiber)
  have hq_inf : {m : ℕ | pairState m = q.1}.Infinite := by
    let divMap : ↥Sw → ℕ := fun b => b.1 / k ^ e
    have hinj : Set.InjOn divMap (tag ⁻¹' {(q, ⟨r₀, hr₀⟩)}) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hmod1 : x₁.1 % k ^ e = r₀ := by
        have := congrArg (fun p => p.2.1) hx₁; simpa [tag] using this
      have hmod2 : x₂.1 % k ^ e = r₀ := by
        have := congrArg (fun p => p.2.1) hx₂; simpa [tag] using this
      have hd1 := Nat.div_add_mod x₁.1 (k ^ e)
      have hd2 := Nat.div_add_mod x₂.1 (k ^ e)
      have hdiv_eq : x₁.1 / k ^ e = x₂.1 / k ^ e := heq
      apply Subtype.ext
      rw [← hd1, ← hd2, hdiv_eq, hmod1, hmod2]
    have himg_inf : (divMap '' (tag ⁻¹' {(q, ⟨r₀, hr₀⟩)})).Infinite := hfib_set_inf.image hinj
    refine himg_inf.mono ?_
    rintro _ ⟨b, hb, rfl⟩
    have := congrArg (fun p => p.1.1) hb
    simpa [tag, divMap] using this
  -- Use syndeticity of q in pairState
  set m₀ := x / k ^ e + 1
  have hxm₀ : x < m₀ * k ^ e := by
    dsimp [m₀]
    have hdiv := Nat.div_add_mod x (k ^ e)
    have hmod := Nat.mod_lt x hke_pos
    have : (x / k ^ e + 1) * k ^ e = k ^ e * (x / k ^ e) + k ^ e := by ring
    omega
  have hm₀x : m₀ * k ^ e ≤ x + k ^ e := by
    dsimp [m₀]
    have hle := Nat.div_mul_le_self x (k ^ e)
    have : (x / k ^ e + 1) * k ^ e = x / k ^ e * k ^ e + k ^ e := by ring
    omega
  obtain ⟨m, hm1, hm2, hm_pair⟩ := hgapOf q hq_inf m₀
  have hgap_le : gapOf q ≤ Gstar := by
    have : gapOf q ≤ Finset.univ.sup gapOf := Finset.le_sup (Finset.mem_univ q)
    omega
  set b := m * k ^ e + r₀
  refine ⟨b, ?_, ?_, ?_⟩
  · have : m₀ * k ^ e ≤ m * k ^ e := Nat.mul_le_mul_right (k ^ e) hm1
    omega
  · have hm_lt : m < m₀ + Gstar := lt_of_lt_of_le hm2 (Nat.add_le_add_left hgap_le m₀)
    have h1 : m * k ^ e ≤ (m₀ + Gstar) * k ^ e := Nat.mul_le_mul_right (k ^ e) (le_of_lt hm_lt)
    have h2 : (m₀ + Gstar) * k ^ e = m₀ * k ^ e + Gstar * k ^ e := by ring
    have h3 : (Gstar + 3) * k ^ e ≤ (Gstar + 3) * (k * L) := Nat.mul_le_mul_left _ hke_le
    have h4 : (Gstar + 3) * (k * L) = C * L := by dsimp [C]; ring
    have h5 : m₀ * k ^ e + Gstar * k ^ e + k ^ e + k ^ e ≤ x + (Gstar + 3) * k ^ e := by
      have : (Gstar + 3) * k ^ e = Gstar * k ^ e + 3 * k ^ e := by ring
      omega
    dsimp [b]; omega
  · intro i hi
    have hmsd0 : msdState k u m = msdState k u m₁ := by
      have h1 := congrArg Prod.fst hm_pair
      have h2 := congrArg Prod.fst hb₁_pair
      exact h1.trans h2.symm
    have hmsd1 : msdState k u (m + 1) = msdState k u (m₁ + 1) := by
      have h1 := congrArg Prod.snd hm_pair
      have h2 := congrArg Prod.snd hb₁_pair
      exact h1.trans h2.symm
    have hmatch : u (m * k ^ e + r₀ + i) = u (m₁ * k ^ e + r₀ + i) := by
      by_cases hri : r₀ + i < k ^ e
      · rw [add_assoc, add_assoc]
        exact val_block_eq_of_msdState_eq hmsd0 e (r₀ + i) hri
      · set j := r₀ + i - k ^ e
        have hj : j < k ^ e := by omega
        have harg1 : m * k ^ e + r₀ + i = (m + 1) * k ^ e + j := by
          have : (m + 1) * k ^ e = m * k ^ e + k ^ e := by ring
          omega
        have harg2 : m₁ * k ^ e + r₀ + i = (m₁ + 1) * k ^ e + j := by
          have : (m₁ + 1) * k ^ e = m₁ * k ^ e + k ^ e := by ring
          omega
        rw [harg1, harg2]
        exact val_block_eq_of_msdState_eq hmsd1 e j hj
    rw [show b + i = m * k ^ e + r₀ + i by rfl, hmatch, ← hb₁_eq]
    exact hb₁_mem i hi

/-- **Morse–Hedlund Right-Special Factor Lemma:**
If `u : ℕ → α` has finite range and is NOT ultimately periodic, then for every `P ≥ 1` there
exist positions `a₁, a₂` sharing a `P`-factor (`∀ i < P, u (a₁ + i) = u (a₂ + i)`) whose next
letters differ (`u (a₁ + P) ≠ u (a₂ + P)`), such that both `(P + 1)`-factors occur infinitely
often in `u`. -/
theorem exists_right_special_of_not_ultimatelyPeriodic {α : Type} {u : ℕ → α}
    (hfin : (Set.range u).Finite) (hnot : ¬ UltimatelyPeriodic u) (P : ℕ) (hP : 1 ≤ P) :
    ∃ a₁ a₂ : ℕ, (∀ i < P, u (a₁ + i) = u (a₂ + i)) ∧ u (a₁ + P) ≠ u (a₂ + P) ∧
      {b : ℕ | ∀ i < P + 1, u (b + i) = u (a₁ + i)}.Infinite ∧
      {b : ℕ | ∀ i < P + 1, u (b + i) = u (a₂ + i)}.Infinite := by
  let wordP : ℕ → (Fin P → α) := fun n i => u (n + i.1)
  let wordP1 : ℕ → (Fin (P + 1) → α) := fun n i => u (n + i.1)
  have hwordP_fin : (Set.range wordP).Finite := by
    have hpi : (Set.univ.pi (fun _ : Fin P => Set.range u)).Finite := Set.Finite.pi (fun _ => hfin)
    exact hpi.subset (by rintro _ ⟨n, rfl⟩ i _; exact ⟨n + i.1, rfl⟩)
  have hwordP1_fin : (Set.range wordP1).Finite := by
    have hpi : (Set.univ.pi (fun _ : Fin (P + 1) => Set.range u)).Finite :=
      Set.Finite.pi (fun _ => hfin)
    exact hpi.subset (by rintro _ ⟨n, rfl⟩ i _; exact ⟨n + i.1, rfl⟩)
  -- Threshold N₀ above which every (P + 1)-word occurs infinitely often
  have : Fintype ↥(Set.range wordP1) := hwordP1_fin.fintype
  let finBound : ↥(Set.range wordP1) → ℕ := fun w =>
    if h : {n : ℕ | wordP1 n = w.1}.Finite then
      h.toFinset.sup id + 1
    else 0
  set N₀ : ℕ := Finset.univ.sup finBound
  have hinf_above : ∀ n : ℕ, N₀ ≤ n → {b : ℕ | wordP1 b = wordP1 n}.Infinite := by
    intro n hn
    by_contra hnotinf
    rw [Set.not_infinite] at hnotinf
    let w : ↥(Set.range wordP1) := ⟨wordP1 n, ⟨n, rfl⟩⟩
    have hle1 : finBound w ≤ N₀ := Finset.le_sup (Finset.mem_univ w)
    have hle2 : n ≤ hnotinf.toFinset.sup id :=
      Finset.le_sup (f := id) (hnotinf.mem_toFinset.mpr rfl)
    have hfb : finBound w = hnotinf.toFinset.sup id + 1 := by
      dsimp [finBound, w]
      simp only [hnotinf, ↓reduceDIte]
    omega
  -- Prove there exist a₁, a₂ ≥ N₀ with wordP a₁ = wordP a₂ and u (a₁ + P) ≠ u (a₂ + P)
  have hex : ∃ a₁ a₂ : ℕ, N₀ ≤ a₁ ∧ N₀ ≤ a₂ ∧ wordP a₁ = wordP a₂ ∧ u (a₁ + P) ≠ u (a₂ + P) := by
    by_contra hall
    push Not at hall
    have hstep : ∀ n₁ n₂ : ℕ, N₀ ≤ n₁ → N₀ ≤ n₂ →
        wordP n₁ = wordP n₂ → wordP (n₁ + 1) = wordP (n₂ + 1) := by
      intro n₁ n₂ h1 h2 heq
      funext ⟨i, hi⟩
      dsimp [wordP]
      by_cases hi1 : i + 1 < P
      · have h := congrFun heq ⟨i + 1, hi1⟩
        dsimp [wordP] at h
        rw [show n₁ + 1 + i = n₁ + (i + 1) by omega, show n₂ + 1 + i = n₂ + (i + 1) by omega]
        exact h
      · have hlast := hall n₁ n₂ h1 h2 heq
        rw [show n₁ + 1 + i = n₁ + P by omega, show n₂ + 1 + i = n₂ + P by omega]
        exact hlast
    have : Fintype ↥(Set.range wordP) := hwordP_fin.fintype
    let seq : ℕ → ↥(Set.range wordP) := fun n => ⟨wordP (N₀ + n), ⟨N₀ + n, rfl⟩⟩
    obtain ⟨m₁, m₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
    have hpair : ∃ n₁ n₂ : ℕ, n₁ < n₂ ∧ wordP (N₀ + n₁) = wordP (N₀ + n₂) := by
      have heq' : wordP (N₀ + m₁) = wordP (N₀ + m₂) := congrArg Subtype.val heq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨m₁, m₂, hlt, heq'⟩
      · exact ⟨m₂, m₁, hgt, heq'.symm⟩
    obtain ⟨n₁, n₂, hn12, hweq⟩ := hpair
    set N := N₀ + n₁
    set Q := n₂ - n₁
    have hQ : 0 < Q := by omega
    have hbase : wordP N = wordP (N + Q) := by
      rwa [show N + Q = N₀ + n₂ by omega]
    have hind_w : ∀ t : ℕ, wordP (N + t) = wordP (N + t + Q) := by
      intro t
      induction t with
      | zero => simpa using hbase
      | succ t ih =>
        have hnext := hstep (N + t) (N + t + Q) (by omega) (by omega) ih
        rw [show N + (t + 1) = N + t + 1 by omega,
            show N + t + 1 + Q = N + t + Q + 1 by omega]
        exact hnext
    apply hnot
    refine ⟨N, Q, hQ, fun n hn => ?_⟩
    have h1 := congrFun (hind_w (n - N)) ⟨0, hP⟩
    simp only [wordP, add_zero] at h1
    rw [show N + (n - N) = n by omega] at h1
    exact h1.symm
  obtain ⟨a₁, a₂, ha₁, ha₂, hweq, hne⟩ := hex
  have hinf_conv : ∀ a : ℕ, {b : ℕ | wordP1 b = wordP1 a}.Infinite →
      {b : ℕ | ∀ i < P + 1, u (b + i) = u (a + i)}.Infinite := by
    intro a h
    refine h.mono fun b hb i hi => ?_
    exact congrFun hb ⟨i, hi⟩
  refine ⟨a₁, a₂, fun i hi => congrFun hweq ⟨i, hi⟩, hne,
    hinf_conv a₁ (hinf_above a₁ ha₁), hinf_conv a₂ (hinf_above a₂ ha₂)⟩

/-- **Kronecker Overlap Periodicity Lemma:**
For any `(p, k)`-automatic sequence (`MultIndep p k`) and any `C ≥ 1`, there exist a positive
period `P ≥ 1`, a starting position `x`, and a length `L ≥ C * (P + 1)` such that
`u (x + i + P) = u (x + i)` for all `i < L`. -/
theorem exists_overlap_period {α : Type} {p k : ℕ} (hind : MultIndep p k)
    {u : ℕ → α} (hp : IsKAutomatic p u) (hk : IsKAutomatic k u) (C : ℕ) (hC : 1 ≤ C) :
    ∃ P x L : ℕ, 1 ≤ P ∧ C * (P + 1) ≤ L ∧ ∀ i < L, u (x + i + P) = u (x + i) := by
  have hQp_fin : (Set.range (msdState p u)).Finite := finite_range_msdState hind.1 hp
  have hQk_fin : (Set.range (msdState k u)).Finite := finite_range_msdState hind.2.1 hk
  have : Fintype ↥(Set.range (msdState p u)) := hQp_fin.fintype
  have : Fintype ↥(Set.range (msdState k u)) := hQk_fin.fintype
  let Ttype := ↥(Set.range (msdState p u)) × ↥(Set.range (msdState k u)) × ↥(Set.range (msdState k u))
  set R : ℕ := Fintype.card Ttype
  have hR_pos : 1 ≤ R := by
    have hne : Nonempty Ttype :=
      ⟨(⟨msdState p u 0, ⟨0, rfl⟩⟩, ⟨msdState k u 0, ⟨0, rfl⟩⟩, ⟨msdState k u 0, ⟨0, rfl⟩⟩)⟩
    exact Fintype.card_pos
  set denom : ℕ := 3 * C * R
  have hdenom_pos : 0 < denom := by positivity
  set ε : ℝ := 1 / (denom : ℝ)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨b, a, hb, ha, hgt1, hlt1⟩ :=
    kronecker_density_pow_ratio hind zero_lt_one (by linarith : (1 : ℝ) < 1 + ε)
  have hka_pos_R : (0 : ℝ) < (k : ℝ) ^ a :=
    pow_pos (by exact_mod_cast (by have := hind.2.1; omega : 0 < k)) a
  have hka_lt_pb : k ^ a < p ^ b := by
    have h1 : (k : ℝ) ^ a < (p : ℝ) ^ b := (one_lt_div hka_pos_R).mp hgt1
    exact_mod_cast h1
  have hdiff_bound : denom * (p ^ b - k ^ a) < k ^ a := by
    have h1 : (p : ℝ) ^ b < (1 + ε) * (k : ℝ) ^ a := (div_lt_iff₀ hka_pos_R).mp hlt1
    have h2 : (p : ℝ) ^ b - (k : ℝ) ^ a < ε * (k : ℝ) ^ a := by linarith
    have h3 : (denom : ℝ) * ((p : ℝ) ^ b - (k : ℝ) ^ a) < (k : ℝ) ^ a := by
      have h4 := mul_lt_mul_of_pos_left h2 (by exact_mod_cast hdenom_pos : (0 : ℝ) < denom)
      have h5 : (denom : ℝ) * (ε * (k : ℝ) ^ a) = (k : ℝ) ^ a := by
        dsimp [ε]
        field_simp [(by exact_mod_cast hdenom_pos.ne' : (denom : ℝ) ≠ 0)]
      linarith
    have hsub : ((p ^ b - k ^ a : ℕ) : ℝ) = (p : ℝ) ^ b - (k : ℝ) ^ a := by
      rw [Nat.cast_sub (le_of_lt hka_lt_pb), Nat.cast_pow, Nat.cast_pow]
    have hcast : ((denom * (p ^ b - k ^ a) : ℕ) : ℝ) < ((k ^ a : ℕ) : ℝ) := by
      simpa [Nat.cast_mul, hsub, Nat.cast_pow] using h3
    exact_mod_cast hcast
  -- Pigeonhole on n : Fin (R + 1) mapped to Ttype
  let T : Fin (R + 1) → Ttype := fun n =>
    (⟨msdState p u n.1, ⟨n.1, rfl⟩⟩,
     ⟨msdState k u n.1, ⟨n.1, rfl⟩⟩,
     ⟨msdState k u (n.1 + 1), ⟨n.1 + 1, rfl⟩⟩)
  have hcard : Fintype.card Ttype < Fintype.card (Fin (R + 1)) := by
    simp [R]
  obtain ⟨u₁, u₂, hne, hTeq⟩ := Fintype.exists_ne_map_eq_of_card_lt T hcard
  have hpair : ∃ n₁ n₂ : ℕ, n₁ < n₂ ∧ n₂ ≤ R ∧
      msdState p u n₁ = msdState p u n₂ ∧
      msdState k u n₁ = msdState k u n₂ ∧
      msdState k u (n₁ + 1) = msdState k u (n₂ + 1) := by
    have hp_eq : msdState p u u₁.1 = msdState p u u₂.1 := congrArg (fun t => t.1.1) hTeq
    have hk0_eq : msdState k u u₁.1 = msdState k u u₂.1 := congrArg (fun t => t.2.1.1) hTeq
    have hk1_eq : msdState k u (u₁.1 + 1) = msdState k u (u₂.1 + 1) :=
      congrArg (fun t => t.2.2.1) hTeq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨u₁.1, u₂.1, hlt, by omega, hp_eq, hk0_eq, hk1_eq⟩
    · exact ⟨u₂.1, u₁.1, hgt, by omega, hp_eq.symm, hk0_eq.symm, hk1_eq.symm⟩
  obtain ⟨n₁, n₂, hn12, hn2R, hp_eq, hk0_eq, hk1_eq⟩ := hpair
  set Δ := p ^ b - k ^ a
  have hΔ_pos : 1 ≤ Δ := by omega
  set P := (n₂ - n₁) * Δ
  set δ₁ := n₁ * Δ
  set δ₂ := n₂ * Δ
  set x := n₂ * k ^ a + δ₁
  have hP_pos : 1 ≤ P := Nat.mul_pos (by omega) hΔ_pos
  have hP_le : P ≤ R * Δ := Nat.mul_le_mul_right Δ (by omega)
  have hδ₁_lt : δ₁ < k ^ a := by
    have h1 : δ₁ ≤ R * Δ := Nat.mul_le_mul_right Δ (by omega)
    have h2 : R * Δ ≤ denom * Δ := Nat.mul_le_mul_right Δ (by
      dsimp [denom]
      have : 1 ≤ 3 * C := by omega
      exact Nat.le_mul_of_pos_left R this)
    omega
  have hL_ge : C * (P + 1) ≤ k ^ a := by
    have h1 : P + 1 ≤ 3 * P := by omega
    have h2 : C * (P + 1) ≤ C * (3 * P) := Nat.mul_le_mul_left C h1
    have h3 : C * (3 * P) = (3 * C) * P := by ring
    have h4 : (3 * C) * P ≤ (3 * C) * (R * Δ) := Nat.mul_le_mul_left (3 * C) hP_le
    have h5 : (3 * C) * (R * Δ) = denom * Δ := by dsimp [denom]; ring
    omega
  refine ⟨P, x, k ^ a, hP_pos, hL_ge, fun i hi => ?_⟩
  have hδ₂_eq : δ₁ + P = δ₂ := by
    dsimp [δ₁, δ₂, P]
    rw [← add_mul, Nat.add_sub_of_le (le_of_lt hn12)]
  have hpb_eq : k ^ a + Δ = p ^ b := Nat.add_sub_of_le (le_of_lt hka_lt_pb)
  have hn1_pb : n₁ * p ^ b = n₁ * k ^ a + δ₁ := by
    dsimp [δ₁]; rw [← mul_add, hpb_eq]
  have hn2_pb : n₂ * p ^ b = n₂ * k ^ a + δ₂ := by
    dsimp [δ₂]; rw [← mul_add, hpb_eq]
  have hstep_p : u (n₂ * p ^ b + i) = u (n₁ * p ^ b + i) :=
    (val_block_eq_of_msdState_eq hp_eq b i (lt_trans hi hka_lt_pb)).symm
  have hstep_k : u (n₁ * k ^ a + δ₁ + i) = u (n₂ * k ^ a + δ₁ + i) := by
    by_cases hdi : δ₁ + i < k ^ a
    · rw [add_assoc, add_assoc]
      exact val_block_eq_of_msdState_eq hk0_eq a (δ₁ + i) hdi
    · set j := δ₁ + i - k ^ a
      have hj : j < k ^ a := by omega
      have harg1 : n₁ * k ^ a + δ₁ + i = (n₁ + 1) * k ^ a + j := by
        have : (n₁ + 1) * k ^ a = n₁ * k ^ a + k ^ a := by ring
        omega
      have harg2 : n₂ * k ^ a + δ₁ + i = (n₂ + 1) * k ^ a + j := by
        have : (n₂ + 1) * k ^ a = n₂ * k ^ a + k ^ a := by ring
        omega
      rw [harg1, harg2]
      exact val_block_eq_of_msdState_eq hk1_eq a j hj
  have harg_lhs : x + i + P = n₂ * p ^ b + i := by
    rw [hn2_pb, ← hδ₂_eq]; dsimp [x]; ring
  have harg_rhs : x + i = n₂ * k ^ a + δ₁ + i := rfl
  rw [harg_lhs, hstep_p, hn1_pb, hstep_k, ← harg_rhs]

/-! ## Section 5: Cobham's 1969 Theorem (`cobham_theorem`) -/

/-- **Cobham's 1969 Theorem (General Form):**
For ANY two multiplicatively independent integer bases `p, k ≥ 2`, every sequence `u : ℕ → α`
that is simultaneously `p`-automatic and `k`-automatic is ultimately periodic. -/
theorem cobham_theorem_general (p k : ℕ) : CobhamTheorem p k := by
  intro hind α u hp hk
  by_contra hnot
  obtain ⟨C, hC, hlin⟩ := linear_recurrence_of_biAutomatic hind hp hk
  obtain ⟨P, x, L, hP, hCL, hper⟩ := exists_overlap_period hind hp hk C hC
  have hfin : (Set.range u).Finite := finite_range_of_isKAutomatic hind.2.1 hk
  obtain ⟨a₁, a₂, hpre, hne, hinf₁, hinf₂⟩ :=
    exists_right_special_of_not_ultimatelyPeriodic hfin hnot P hP
  obtain ⟨b₁, hb₁_ge, hb₁_le, hb₁_eq⟩ := hlin (P + 1) (by omega) a₁ hinf₁ x
  obtain ⟨b₂, hb₂_ge, hb₂_le, hb₂_eq⟩ := hlin (P + 1) (by omega) a₂ hinf₂ x
  have hb₁_lt : b₁ - x < L := by omega
  have hb₂_lt : b₂ - x < L := by omega
  have hper1 : u (b₁ + P) = u b₁ := by
    have h1 := hper (b₁ - x) hb₁_lt
    rwa [show x + (b₁ - x) = b₁ by omega] at h1
  have hper2 : u (b₂ + P) = u b₂ := by
    have h2 := hper (b₂ - x) hb₂_lt
    rwa [show x + (b₂ - x) = b₂ by omega] at h2
  have heq_final : u (a₁ + P) = u (a₂ + P) := by
    calc u (a₁ + P) = u (b₁ + P) := (hb₁_eq P (by omega)).symm
      _ = u b₁ := hper1
      _ = u a₁ := by simpa using hb₁_eq 0 (by omega)
      _ = u a₂ := by simpa using hpre 0 (by omega)
      _ = u b₂ := by simpa using (hb₂_eq 0 (by omega)).symm
      _ = u (b₂ + P) := hper2.symm
      _ = u (a₂ + P) := hb₂_eq P (by omega)
  exact hne heq_final

/-- **Cobham's 1969 Theorem (Explicitly Typed Signature):**
Matches the signature requested by Theory Track T14C. -/
theorem cobham_theorem (p k : ℕ) (_hp : 2 ≤ p) (_hk : 2 ≤ k) (_hind : MultIndep p k) :
    CobhamTheorem p k :=
  cobham_theorem_general p k

/-! ## Section 6: 100% Unconditional Instantiations of All Wave 14G Theorems! -/

/-- **UNCONDITIONAL (`3n + 1` / `Collatz.Conjecture` across ALL bases `k ≥ 2`):**
For EVERY integer base `k ≥ 2` (including powers of `2`), `Collatz.Conjecture` holds if and
only if the Collatz root-basin indicator `collatzInd` is `k`-automatic! -/
theorem conjecture_iff_kAutomatic_unconditional {k : ℕ} (hk : 2 ≤ k) :
    Collatz.Conjecture ↔ IsKAutomatic k collatzInd :=
  conjecture_iff_kAutomatic_all_bases hk
    (fun _ => cobham_theorem_general 2 k)
    (cobham_theorem_general 3 2)

/-- **UNCONDITIONAL (`3n - 1` basins across ALL bases `k ≥ 2`):**
For EVERY integer base `k ≥ 2`, no deterministic finite automaton recognizes `minusBasin 1`,
`minusBasin 5`, or `minusBasin 17`. -/
theorem minus_basins_not_kAutomatic_unconditional {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsKAutomatic k (minusInd 1) ∧
    ¬ IsKAutomatic k (minusInd 5) ∧
    ¬ IsKAutomatic k (minusInd 17) :=
  ⟨minus_basins_not_kAutomatic_all_bases (Or.inl rfl) hk
      (fun _ => cobham_theorem_general 2 k) (cobham_theorem_general 3 2),
   minus_basins_not_kAutomatic_all_bases (Or.inr (Or.inl rfl)) hk
      (fun _ => cobham_theorem_general 2 k) (cobham_theorem_general 3 2),
   minus_basins_not_kAutomatic_all_bases (Or.inr (Or.inr rfl)) hk
      (fun _ => cobham_theorem_general 2 k) (cobham_theorem_general 3 2)⟩

/-- **UNCONDITIONAL (`3n + 5` basins across ALL bases `k ≥ 2`):**
For EVERY integer base `k ≥ 2`, no deterministic finite automaton recognizes `basinD 5 1`,
`basinD 5 19`, or `basinD 5 23`. -/
theorem plus5_basins_not_kAutomatic_unconditional {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsKAutomatic k (plus5Ind 1) ∧
    ¬ IsKAutomatic k (plus5Ind 19) ∧
    ¬ IsKAutomatic k (plus5Ind 23) :=
  ⟨plus5_basins_not_kAutomatic_all_bases (Or.inl rfl) hk
      (fun _ => cobham_theorem_general 2 k) (cobham_theorem_general 3 2),
   plus5_basins_not_kAutomatic_all_bases (Or.inr (Or.inl rfl)) hk
      (fun _ => cobham_theorem_general 2 k) (cobham_theorem_general 3 2),
   plus5_basins_not_kAutomatic_all_bases (Or.inr (Or.inr rfl)) hk
      (fun _ => cobham_theorem_general 2 k) (cobham_theorem_general 3 2)⟩

/-- **UNCONDITIONAL (`T₁₇` Theorem 1 across ALL bases `k ≥ 2`):**
For EVERY integer base `k ≥ 2`, the `5`-basin indicator `f17` of `T₁₇` is NOT `k`-automatic. -/
theorem t17_not_kAutomatic_unconditional {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsKAutomatic k f17 :=
  t17_not_kAutomatic hk
    (fun _ => cobham_theorem_general 2 k)
    (cobham_theorem_general 3 2)

end Collatz.Theory.CobhamTheorem

/-! ## Section 7: Axiom Audit (`#print axioms` on EVERY public theorem/lemma) -/

#print axioms Collatz.Theory.CobhamTheorem.isKAutomatic_comp_left
#print axioms Collatz.Theory.CobhamTheorem.isKAutomatic_comp_affine
#print axioms Collatz.Theory.CobhamTheorem.isKAutomatic_prod
#print axioms Collatz.Theory.CobhamTheorem.isKAutomatic_pi
#print axioms Collatz.Theory.CobhamTheorem.mem_kKernel_self
#print axioms Collatz.Theory.CobhamTheorem.eq_of_msdState_eq
#print axioms Collatz.Theory.CobhamTheorem.finite_range_msdState
#print axioms Collatz.Theory.CobhamTheorem.msdState_block_eq
#print axioms Collatz.Theory.CobhamTheorem.val_block_eq_of_msdState_eq
#print axioms Collatz.Theory.CobhamTheorem.msdState_mul_add
#print axioms Collatz.Theory.CobhamTheorem.isKAutomatic_msdState
#print axioms Collatz.Theory.CobhamTheorem.multIndep_pow
#print axioms Collatz.Theory.CobhamTheorem.kronecker_small_pos_linear_comb
#print axioms Collatz.Theory.CobhamTheorem.kronecker_density_pow_ratio
#print axioms Collatz.Theory.CobhamTheorem.syndetic_of_biAutomatic
#print axioms Collatz.Theory.CobhamTheorem.linear_recurrence_of_biAutomatic
#print axioms Collatz.Theory.CobhamTheorem.exists_right_special_of_not_ultimatelyPeriodic
#print axioms Collatz.Theory.CobhamTheorem.exists_overlap_period
#print axioms Collatz.Theory.CobhamTheorem.cobham_theorem_general
#print axioms Collatz.Theory.CobhamTheorem.cobham_theorem
#print axioms Collatz.Theory.CobhamTheorem.conjecture_iff_kAutomatic_unconditional
#print axioms Collatz.Theory.CobhamTheorem.minus_basins_not_kAutomatic_unconditional
#print axioms Collatz.Theory.CobhamTheorem.plus5_basins_not_kAutomatic_unconditional
#print axioms Collatz.Theory.CobhamTheorem.t17_not_kAutomatic_unconditional
