import Collatz.Theory.PrimeCancellationPadeAndPairWall

/-!
# Theory Track T17: the three-logarithm bound with exponent `63600000 n³ H`, cap-free

For `Λ = m log 2 + log e - k log 3 - log d` with `m < 2^n` and `1 ≤ d, e ≤ 2^H`, T15 proved
`|Λ| ≥ 2^(-42000000 n⁸ H³)` above a threshold, and T16 lowered the threshold inside a
two-logarithm window.  This file replaces the exponent by

`E₁₇(n, H) = 63600000 n³ H`

and removes the upper cap on the level, with all hypotheses discharged.

* Section 1 (`schwarzExponentFib`, `card_le_of_rows_mem_span`, `det_spanned_modes_le`,
  `det_exp_polynomial_fibered_add_error_le`): a rank-keyed Schwarz lemma.  All frequencies of
  the rows `x^a y^b exp(c (λ x + μ y))` lie on one line, so the Taylor modes of weight `< T`
  span at most `J T` dimensions (`J > a + b`), not `T (T + 1) / 2`.  The vanishing order of the
  interpolation determinant becomes `Σ_T (N - J T)`, about `N² / (2 J)`, where the keyed lemma
  of T14 gives about `N^(3/2)`.
* Section 2 (`collatz_det_liouville`, `three_log_collatz_fibered_of_det`,
  `three_log_collatz_fibered_of_zero_estimate`): the analytic side with exact row sums over
  the monomial grid, two independent radii, exponential degrees centred at `h₀` (`L = 2 h₀`)
  and the Liouville bound `d^(R₂ Σ l)`.
* Section 3 (`abox`, `zero_estimate_box`, `threeLogZeroEstimate_collatz_box`): T15's planar
  zero estimate on a short box `ν × ν₂ × ν` with a free line bound.
* Section 4 (`line_card_le_of_level`, `line_card_le_abox_of_level`): at most `B ν` points of
  the box on a line under `NoSmallRelation k m A` with `4 ν² < B (A + 1)`; the level drops by
  the factor `B`.
* Section 5 (`schwarzExponentFib_balanced`, `fibered_budget`): the budget in bits.
* Section 6 (`three_log_baker_fibered_engine`, `three_log_baker_sharp_of_noSmallRelation`): the
  engine in free parameters and the instance `h₀ = 2n`, `K = 10600000 n² H`,
  `ν₂ = (640 n)²`, `ν = H ν₂`, `B = 32 n`, level `A = 20971520000 n³ H²`.
* Section 7 (`three_log_baker_sharp`, `three_log_baker_global_unconditional`,
  `three_log_all_m_global`, `three_log_all_m_uniform`): the sharp-window theorem, the cap-free
  theorem with the piecewise threshold `globalThreshold`, and the statements valid for every
  `m` with no threshold.
* Section 8 (`t17_first_bit_length`, `t17_bit_loss_wall`, `t17_gap_to_floor`,
  `t17_exponent_vs_t15_at_295`, `three_log_baker_sharp_of_t16_hypotheses`): the benchmarks.

Limits.  For `H = 4` the first admissible bit length is `128` (T16: `295`), where
`E₁₇ ≈ 2^48.9`; at `(n, H) = (295, 4)` it is `2^52.5` against `2^96.96`.  The bound is still
`|Λ| ≥ 2^(-2^48)` at best and says nothing at the floor `2^71` (`t17_gap_to_floor`).  The
cap-free theorem pays for the missing window above level `10^3500` with the threshold
`4 A¹⁰ (H + 3)`.  Below the threshold only the Liouville bound and T14's Padé bound are
available.  No Feldman polynomials are used, and the zero estimate still carries the factor
`L` of the eliminant and the pair-counting constant `Θ ≈ 2 ν √ν₂`.
-/

namespace Collatz.Theory.SharperThreeLogBaker

open Finset
open Collatz.Theory.SymmetricPadeAndThreeVarDet Collatz.Theory.ThreeLogZeroEstimateAndBaker

open private sum_trunc_le_sum from Collatz.Theory.SymmetricPadeAndThreeVarDet

open private coeff_zero_of_forall_eval₂ abs_cross_le from
  Collatz.Theory.ThreeLogZeroEstimateAndBaker

/-! ## Section 1: the fibered Schwarz lemma -/

section FiberedSchwarz

open Filter
open scoped Topology

/-- The Schwarz exponent of an `n × n` interpolation determinant whose modes of weight below
`T` span at most `J T` dimensions. -/
def schwarzExponentFib (J n W : ℕ) : ℕ := ∑ T ∈ Finset.Icc 1 W, (n - J * T)

/-- Closed form of the fibered Schwarz exponent while `J W ≤ n`. -/
theorem schwarzExponentFib_closed {J n W : ℕ} (h : J * W ≤ n) :
    2 * schwarzExponentFib J n W + J * (W * (W + 1)) = 2 * (W * n) := by
  induction W with
  | zero => simp [schwarzExponentFib]
  | succ W ih =>
    have h' : J * W ≤ n := (Nat.mul_le_mul_left J (Nat.le_succ W)).trans h
    have ih' := ih h'
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
    have e : n - J * (W + 1) = c := by omega
    rw [schwarzExponentFib] at ih' ⊢
    rw [Finset.sum_Icc_succ_top (by omega), e]
    zify at ih' hc ⊢
    linear_combination ih' - 2 * hc

/-- In a matrix with nonzero determinant, at most `d` rows lie in a subspace spanned by `d`
vectors. -/
theorem card_le_of_rows_mem_span {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hdet : A.det ≠ 0)
    (g : Fin d → Fin n → ℝ) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, A i ∈ Submodule.span ℝ (Set.range g)) : S.card ≤ d := by
  have hli : LinearIndependent ℝ (fun i : S => A i.1) :=
    (Matrix.linearIndependent_rows_of_det_ne_zero hdet).comp Subtype.val Subtype.val_injective
  have h1 := linearIndependent_iff_card_eq_finrank_span.mp hli
  have h2 : (Set.range fun i : S => A i.1).finrank ℝ ≤ (Set.range g).finrank ℝ :=
    Submodule.finrank_mono (Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact hS i.1 i.2))
  have h3 := finrank_range_le_card (R := ℝ) g
  rw [Fintype.card_coe] at h1
  rw [Fintype.card_fin] at h3
  omega

/-- **Rank form of the Schwarz counting lemma.** If every entry of row `i` is at most `q ^ e i`
and, for each `T ≤ W`, the rows with `e i < T` lie in a space spanned by `N T` vectors, then
the determinant gains `q ^ ∑_{T=1}^{W} (n - N T)`. -/
theorem det_spanned_modes_le {n W : ℕ} (N : ℕ → ℕ) (e : Fin n → ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hA : ∀ i j, |A i j| ≤ q ^ e i)
    (hspan : ∀ T, T ≤ W → ∃ g : Fin (N T) → Fin n → ℝ,
      ∀ i, e i < T → A i ∈ Submodule.span ℝ (Set.range g)) :
    |A.det| ≤ n.factorial * q ^ (∑ T ∈ Icc 1 W, (n - N T)) := by
  classical
  by_cases hdet : A.det = 0
  · rw [hdet, abs_zero]
    positivity
  · have hcount : ∀ T, T ≤ W → (univ.filter fun i => e i < T).card ≤ N T := by
      intro T hT
      obtain ⟨g, hg⟩ := hspan T hT
      exact card_le_of_rows_mem_span hdet g _ fun i hi => hg i (mem_filter.mp hi).2
    calc
      |A.det| ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i, |A (σ i) i| := by
        rw [Matrix.det_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        apply sum_congr rfl
        intro σ _
        change (AbsoluteValue.abs : AbsoluteValue ℝ ℝ) _ = _
        rw [AbsoluteValue.map_units_int_smul, map_prod]
        rfl
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), q ^ (∑ i, e i) := by
        apply sum_le_sum
        intro σ _
        rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hA (σ i) i)
      _ ≤ n.factorial * q ^ (∑ T ∈ Icc 1 W, (n - N T)) := by
        simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq'
          (sum_trunc_le_sum e N hcount)) (by positivity)

/-- **Rank-keyed Schwarz lemma, finite form.** Each row is a finite combination of modes of
size `q ^ e`; modes of weight below `W` are of the shape `v x` with `wt x` their weight, and
the shapes of weight below `T` span at most `N T` dimensions. -/
theorem det_spanned_mode_sums_le {n W : ℕ} {P κ : Type*} [Fintype κ] (wt : P → ℕ) (N : ℕ → ℕ)
    (v : P → Fin n → ℝ)
    (hspan : ∀ T, T ≤ W → ∃ g : Fin (N T) → Fin n → ℝ,
      ∀ x : P, wt x < T → v x ∈ Submodule.span ℝ (Set.range g))
    (c : Fin n → κ → ℝ) (e : Fin n → κ → ℕ) (u : Fin n → κ → Fin n → ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : ∀ i k j, |u i k j| ≤ q ^ e i k)
    (hv : ∀ i k, e i k < W → ∃ x : P, wt x = e i k ∧ u i k = v x) :
    |(Matrix.of fun i j => ∑ k, c i k * u i k j).det| ≤
      (n.factorial * q ^ (∑ T ∈ Icc 1 W, (n - N T))) * ∏ i, ∑ k, |c i k| := by
  classical
  let row (i : Fin n) (k : κ) (j : Fin n) := c i k * u i k j
  let D := (Matrix.detRowAlternating (n := Fin n) (R := ℝ)).toMultilinearMap
  have hexpand : (Matrix.of fun i j => ∑ k, c i k * u i k j).det =
      ∑ r : Fin n → κ, (Matrix.of fun i j => row i (r i) j).det := by
    convert D.map_sum row using 1
    · change Matrix.det _ = Matrix.det _
      congr 1
      ext i j
      simp [row]
    · rfl
  rw [hexpand]
  calc
    _ ≤ ∑ r : Fin n → κ, |(Matrix.of fun i j => row i (r i) j).det| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin n → κ, (n.factorial * q ^ (∑ T ∈ Icc 1 W, (n - N T))) *
          ∏ i, |c i (r i)| := by
      apply sum_le_sum
      intro r _
      change |(Matrix.of fun i j => c i (r i) * (Matrix.of fun i j => u i (r i) j) i j).det| ≤ _
      rw [Matrix.det_mul_column, abs_mul, Finset.abs_prod, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine det_spanned_modes_le N (fun i => e i (r i)) _ hq hq' (fun i j => hu i (r i) j) ?_
      intro T hT
      obtain ⟨g, hg⟩ := hspan T hT
      refine ⟨g, fun i hlt => ?_⟩
      obtain ⟨x, hx, hux⟩ := hv i (r i) (lt_of_lt_of_le hlt hT)
      change u i (r i) ∈ _
      rw [hux]
      exact hg x (hx ▸ hlt)
    _ = _ := by rw [← mul_sum, Fintype.prod_sum]

/-- **Rank-keyed Schwarz lemma for absolutely convergent row series**, with an entrywise
perturbation of relative size `q ^ W`. -/
theorem det_spanned_series_add_error_le {n W : ℕ} {P κ : Type*} (wt : P → ℕ) (N : ℕ → ℕ)
    (v : P → Fin n → ℝ)
    (hspan : ∀ T, T ≤ W → ∃ g : Fin (N T) → Fin n → ℝ,
      ∀ x : P, wt x < T → v x ∈ Submodule.span ℝ (Set.range g))
    (c : Fin n → κ → ℝ) (p : Fin n → κ → P) (u : Fin n → κ → Fin n → ℝ)
    (H B : Fin n → ℝ) (F E : Matrix (Fin n) (Fin n) ℝ) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hB : ∀ i, 0 ≤ B i)
    (hu : ∀ i k j, |u i k j| ≤ q ^ wt (p i k))
    (hv : ∀ i k, u i k = v (p i k))
    (hF : ∀ i j, HasSum (fun k => c i k * u i k j) (F i j))
    (hH : ∀ i, HasSum (fun k => |c i k|) (H i))
    (hE : ∀ i j, |E i j| ≤ B i * q ^ W) :
    |(F + E).det| ≤
      (n.factorial * q ^ (∑ T ∈ Icc 1 W, (n - N T))) * ∏ i, (H i + B i) := by
  classical
  let Pm (s : Finset κ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => ∑ k ∈ s, c i k * u i k j
  have hP : Tendsto Pm atTop (𝓝 F) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact hF i j
  have hcont : Continuous fun A : Matrix (Fin n) (Fin n) ℝ => |(A + E).det| :=
    (continuous_id.add continuous_const).matrix_det.abs
  refine le_of_tendsto' (hcont.continuousAt.tendsto.comp hP) fun s => ?_
  let coeff (i : Fin n) : Option s → ℝ
    | none => B i
    | some k => c i k
  let deg (i : Fin n) : Option s → ℕ
    | none => W
    | some k => wt (p i k)
  let shape (i : Fin n) : Option s → Fin n → ℝ
    | none => fun j => E i j / B i
    | some k => u i k
  have hu' (i k j) : |shape i k j| ≤ q ^ deg i k := by
    cases k with
    | none =>
      change |E i j / B i| ≤ q ^ W
      rcases (hB i).eq_or_lt with h | h
      · simp [← h, hq]
      · rw [abs_div, abs_of_pos h, div_le_iff₀ h, mul_comm]
        exact hE i j
    | some k => exact hu i k j
  have havg := det_spanned_mode_sums_le wt N v hspan coeff deg shape hq hq' hu'
    (by intro i k hk; cases k with
        | none => exact (Nat.lt_irrefl W hk).elim
        | some k => exact ⟨p i k, rfl, hv i k⟩)
  have hrec (i j) : B i * (E i j / B i) = E i j := by
    rcases (hB i).eq_or_lt with h | h
    · have hz := hE i j
      simp [← h] at hz ⊢
      exact hz.symm
    · field_simp
  have hmat : (Matrix.of fun i j => ∑ k, coeff i k * shape i k j) = Pm s + E := by
    ext i j
    rw [Matrix.of_apply, Fintype.sum_option]
    change B i * (E i j / B i) + (∑ k : s, c i k * u i k j) =
      (∑ k ∈ s, c i k * u i k j) + E i j
    rw [hrec, Finset.sum_coe_sort s (fun k => c i k * u i k j)]
    exact add_comm _ _
  rw [hmat] at havg
  apply havg.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun k _ => abs_nonneg _)
  intro i _
  rw [Fintype.sum_option]
  change |B i| + ∑ k : s, |c i k| ≤ H i + B i
  rw [abs_of_nonneg (hB i), add_comm, Finset.sum_coe_sort s (fun k => |c i k|)]
  exact add_le_add_left (sum_le_hasSum _ (fun _ _ => abs_nonneg _) (hH i)) _


/-- A mode `X^a Y^b Ω^k` of the fibered expansion lies in the span of the `J T` monomials
`Y^p Ω^i`, `p < J`, `i < T`, as soon as `X` is a combination of `Ω` and `Y`, `a + b < J` and
`a + b + k < T`. -/
theorem fiber_mode_mem_span {n J T : ℕ} (X Y Ω : Fin n → ℝ) {α β : ℝ}
    (hX : ∀ j, X j = α * Ω j + β * Y j) {a b k : ℕ} (hab : a + b < J) (hT : a + b + k < T) :
    (fun j => X j ^ a * Y j ^ b * Ω j ^ k) ∈ Submodule.span ℝ (Set.range
      fun idx : Fin (J * T) => fun j =>
        Y j ^ ((finProdFinEquiv.symm idx).1 : ℕ) * Ω j ^ ((finProdFinEquiv.symm idx).2 : ℕ)) := by
  have heq : (fun j => X j ^ a * Y j ^ b * Ω j ^ k) =
      ∑ i ∈ range (a + 1), ((a.choose i : ℝ) * α ^ i * β ^ (a - i)) •
        (fun j => Y j ^ (a - i + b) * Ω j ^ (k + i)) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hX j, add_pow, Finset.sum_mul, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [heq]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hi' : i ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hi)
  refine ⟨finProdFinEquiv (⟨a - i + b, by omega⟩, ⟨k + i, by omega⟩), ?_⟩
  simp

/-- **Fibered Schwarz lemma for exponential polynomials in two variables.** All frequencies
lie on one line: row `i` is `x^a y^b exp (c_i (λ x + μ y))` with `a + b < J`. Then the modes of
weight below `T` span at most `J T` dimensions (instead of `T (T + 1) / 2`), and the
interpolation determinant gains `q ^ schwarzExponentFib J n W`. The radii of the two variables
are independent. -/
theorem det_exp_polynomial_fibered_add_error_le {n W J : ℕ} (a b : Fin n → ℕ)
    (hJ : ∀ i, a i + b i < J) (c B : Fin n → ℝ) {lam mu : ℝ} (hlam : lam ≠ 0)
    (x y : Fin n → ℝ) (E : Matrix (Fin n) (Fin n) ℝ) {q R₁ R₂ : ℝ}
    (hq : 0 < q) (hq' : q ≤ 1) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hx : ∀ j, |x j| ≤ q * R₁) (hy : ∀ j, |y j| ≤ q * R₂) (hB : ∀ i, 0 ≤ B i)
    (hE : ∀ i j, |E i j| ≤ B i * q ^ W) :
    |(Matrix.of fun i j =>
        x j ^ a i * y j ^ b i * Real.exp (c i * (lam * x j + mu * y j)) + E i j).det| ≤
      (n.factorial * q ^ schwarzExponentFib J n W) *
        ∏ i, (R₁ ^ a i * R₂ ^ b i * Real.exp (|c i| * (|lam| * R₁ + |mu| * R₂)) + B i) := by
  have hM : 0 < |lam| * R₁ + |mu| * R₂ :=
    add_pos_of_pos_of_nonneg (mul_pos (abs_pos.mpr hlam) hR₁) (mul_nonneg (abs_nonneg _) hR₂.le)
  set M := |lam| * R₁ + |mu| * R₂ with hMdef
  let X (j : Fin n) := x j / R₁
  let Y (j : Fin n) := y j / R₂
  let Ω (j : Fin n) := (lam * x j + mu * y j) / M
  have hXq (j) : |X j| ≤ q := by
    rw [show |X j| = |x j| / R₁ by simp [X, abs_div, abs_of_pos hR₁], div_le_iff₀ hR₁]
    exact hx j
  have hYq (j) : |Y j| ≤ q := by
    rw [show |Y j| = |y j| / R₂ by simp [Y, abs_div, abs_of_pos hR₂], div_le_iff₀ hR₂]
    exact hy j
  have hΩq (j) : |Ω j| ≤ q := by
    rw [show |Ω j| = |lam * x j + mu * y j| / M by simp [Ω, abs_div, abs_of_pos hM],
      div_le_iff₀ hM]
    calc |lam * x j + mu * y j| ≤ |lam * x j| + |mu * y j| := abs_add_le _ _
      _ = |lam| * |x j| + |mu| * |y j| := by rw [abs_mul, abs_mul]
      _ ≤ |lam| * (q * R₁) + |mu| * (q * R₂) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _))
      _ = q * M := by rw [hMdef]; ring
  have hXΩ (j) : X j = M / (lam * R₁) * Ω j + -(mu * R₂ / (lam * R₁)) * Y j := by
    simp only [X, Y, Ω]
    field_simp
    ring
  let wt (p : ℕ × ℕ × ℕ) : ℕ := p.1 + p.2.1 + p.2.2 + if p.1 + p.2.1 < J then 0 else W
  let v (p : ℕ × ℕ × ℕ) (j : Fin n) : ℝ := X j ^ p.1 * Y j ^ p.2.1 * Ω j ^ p.2.2
  let cf (i : Fin n) (k : ℕ) : ℝ := R₁ ^ a i * R₂ ^ b i * ((c i * M) ^ k / k.factorial)
  have hexp (z : ℝ) : HasSum (fun k : ℕ => z ^ k / k.factorial) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have hspan : ∀ T, T ≤ W → ∃ g : Fin (J * T) → Fin n → ℝ,
      ∀ p : ℕ × ℕ × ℕ, wt p < T → v p ∈ Submodule.span ℝ (Set.range g) := by
    intro T hT
    refine ⟨fun idx : Fin (J * T) => fun j =>
        Y j ^ ((finProdFinEquiv.symm idx).1 : ℕ) * Ω j ^ ((finProdFinEquiv.symm idx).2 : ℕ),
      fun p hp => ?_⟩
    have hpJ : p.1 + p.2.1 < J := by
      by_contra hcon
      simp only [wt] at hp
      split_ifs at hp
      omega
    have hpT : p.1 + p.2.1 + p.2.2 < T := by
      simp only [wt] at hp
      split_ifs at hp
      omega
    exact fiber_mode_mem_span X Y Ω hXΩ hpJ hpT
  have hu (i : Fin n) (k : ℕ) (j : Fin n) :
      |X j ^ a i * Y j ^ b i * Ω j ^ k| ≤ q ^ wt (a i, b i, k) := by
    have hw : wt (a i, b i, k) = a i + b i + k := by simp [wt, hJ i]
    rw [hw, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, pow_add, pow_add]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hXq j) _)
      (pow_le_pow_left₀ (abs_nonneg _) (hYq j) _) (by positivity) (by positivity))
      (pow_le_pow_left₀ (abs_nonneg _) (hΩq j) _) (by positivity) (by positivity)
  have hF (i j : Fin n) : HasSum (fun k : ℕ => cf i k * (X j ^ a i * Y j ^ b i * Ω j ^ k))
      (x j ^ a i * y j ^ b i * Real.exp (c i * (lam * x j + mu * y j))) := by
    apply ((hexp (c i * (lam * x j + mu * y j))).mul_left (x j ^ a i * y j ^ b i)).congr_fun
    intro k
    simp only [cf, X, Y, Ω, div_pow, mul_pow]
    field_simp
  have hH (i : Fin n) : HasSum (fun k : ℕ => |cf i k|)
      (R₁ ^ a i * R₂ ^ b i * Real.exp (|c i| * M)) := by
    apply ((hexp (|c i| * M)).mul_left (R₁ ^ a i * R₂ ^ b i)).congr_fun
    intro k
    simp [cf, abs_div, abs_mul, abs_pow, abs_of_pos hR₁, abs_of_pos hR₂, abs_of_pos hM]
  exact det_spanned_series_add_error_le (P := ℕ × ℕ × ℕ) (κ := ℕ) wt (fun T => J * T) v hspan cf
    (fun i k => (a i, b i, k)) (fun i k j => X j ^ a i * Y j ^ b i * Ω j ^ k)
    (fun i => R₁ ^ a i * R₂ ^ b i * Real.exp (|c i| * M)) B
    (Matrix.of fun i j => x j ^ a i * y j ^ b i * Real.exp (c i * (lam * x j + mu * y j))) E
    hq.le hq' hB hu (fun _ _ => rfl) hF hH hE

end FiberedSchwarz

/-! ## Section 2: the Collatz three-logarithm determinant with the fibered Schwarz lemma -/

section Analytic

/-- **Liouville bound with row denominators.** Row `i` of the Collatz three-logarithm matrix
becomes integral after multiplication by `d ^ (R₂ l_i)`, so a nonzero determinant is at least
`d ^ (-R₂ ∑ l_i)`: the exponent is the sum of the `l_i`, not `L` times the number of rows. -/
theorem collatz_det_liouville {N R₂ k m d e : ℕ} (hd : 0 < d) (a b l r s t : Fin N → ℕ)
    (hs : ∀ c, s c ≤ R₂)
    (hnz : (threeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t).det ≠ 0) :
    1 ≤ |(threeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t).det| *
      (d : ℚ) ^ (R₂ * ∑ i, l i) := by
  have hd' : (d : ℚ) ≠ 0 := by positivity
  have hbase := det_liouville_of_column_denominators (threeLogMatrix 3 ((e : ℚ) / d) 2
      (-(k : ℤ)) 1 m a b l r s t).transpose
    (fun i => d ^ (R₂ * l i)) (fun i => pow_pos hd _) ?_ (by rwa [Matrix.det_transpose])
  · rw [Matrix.det_transpose] at hbase
    have e1 : ∏ c : Fin N, (((d ^ (R₂ * l c) : ℕ) : ℚ)) = (d : ℚ) ^ (R₂ * ∑ i, l i) := by
      push_cast
      rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    rwa [e1] at hbase
  · intro c i
    refine ⟨((r c : ℤ) * m + t c * k) ^ a i * ((s c : ℤ) * m - t c) ^ b i *
      ((3 : ℤ) ^ r c * (e : ℤ) ^ s c * 2 ^ t c) ^ l i * ((d : ℤ) ^ (R₂ - s c)) ^ l i, ?_⟩
    have hsplit : (d : ℚ) ^ (R₂ * l i) =
        ((d : ℚ) ^ s c) ^ l i * ((d : ℚ) ^ (R₂ - s c)) ^ l i := by
      rw [← mul_pow, ← pow_add, Nat.add_sub_cancel' (hs c), pow_mul]
    have hY : ((3 : ℚ) ^ r c * ((e : ℚ) / d) ^ s c * 2 ^ t c) ^ l i * (d : ℚ) ^ (R₂ * l i) =
        ((3 : ℚ) ^ r c * (e : ℚ) ^ s c * 2 ^ t c) ^ l i * ((d : ℚ) ^ (R₂ - s c)) ^ l i := by
      rw [hsplit, ← mul_assoc, ← mul_pow, div_pow]
      congr 2
      field_simp
    simp only [Matrix.transpose_apply, threeLogMatrix, Matrix.of_apply]
    push_cast
    rw [mul_assoc, hY]
    ring

/-- A zero estimate yields a nonvanishing square interpolation determinant whose rows are
exactly the monomials of the grid `[0, K₁) × [0, K₂) × [0, L)`. -/
theorem threeLog_minor_grid {α₁ α₂ α₃ : ℚ} {b₁ b₂ b₃ : ℤ} {K₁ K₂ L R₁ R₂ R₃ : ℕ}
    (hz : ThreeLogZeroEstimate α₁ α₂ α₃ b₁ b₂ b₃ K₁ K₂ L R₁ R₂ R₃) :
    ∃ (φ : Fin (K₁ * (K₂ * L)) ≃ Fin K₁ × Fin K₂ × Fin L)
      (r s t : Fin (K₁ * (K₂ * L)) → ℕ),
      (∀ c, r c ≤ R₁) ∧ (∀ c, s c ≤ R₂) ∧ (∀ c, t c ≤ R₃) ∧
      (threeLogMatrix α₁ α₂ α₃ b₁ b₂ b₃ (fun i => ((φ i).1 : ℕ)) (fun i => ((φ i).2.1 : ℕ))
        (fun i => ((φ i).2.2 : ℕ)) r s t).det ≠ 0 := by
  classical
  let A : Matrix (Fin K₁ × Fin K₂ × Fin L) (Fin (R₁ + 1) × Fin (R₂ + 1) × Fin (R₃ + 1)) ℚ :=
    Matrix.of fun i c => (((c.1 : ℕ) : ℚ) * b₃ - (c.2.2 : ℕ) * b₁) ^ (i.1 : ℕ) *
      (((c.2.1 : ℕ) : ℚ) * b₃ - (c.2.2 : ℕ) * b₂) ^ (i.2.1 : ℕ) *
      (α₁ ^ (c.1 : ℕ) * α₂ ^ (c.2.1 : ℕ) * α₃ ^ (c.2.2 : ℕ)) ^ (i.2.2 : ℕ)
  have hind : LinearIndependent ℚ A.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 := hz g (fun r s t => by
      have h := congrFun hg (r, s, t)
      simpa [Matrix.row, A] using h)
    intro i
    exact congrFun hg0 i
  obtain ⟨e, he⟩ :=
    Collatz.Theory.InterpolationDeterminantTwoLogs.exists_nonzero_column_minor A hind
  let φ : Fin (K₁ * (K₂ * L)) ≃ Fin K₁ × Fin K₂ × Fin L :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
  refine ⟨φ, fun c => (e (φ c)).1, fun c => (e (φ c)).2.1, fun c => (e (φ c)).2.2,
    fun c => Nat.lt_succ_iff.mp (e (φ c)).1.isLt, fun c => Nat.lt_succ_iff.mp (e (φ c)).2.1.isLt,
    fun c => Nat.lt_succ_iff.mp (e (φ c)).2.2.isLt, ?_⟩
  rw [← Matrix.det_submatrix_equiv_self φ] at he
  exact he

/-- Sum of the first degrees over the rows of a full grid. -/
theorem sum_grid_fst {K₁ K₂ L : ℕ} (φ : Fin (K₁ * (K₂ * L)) ≃ Fin K₁ × Fin K₂ × Fin L) :
    ∑ i, ((φ i).1 : ℕ) = K₂ * L * K₁.choose 2 := by
  rw [Equiv.sum_comp φ (fun x => (x.1 : ℕ)), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => i) K₁, Finset.sum_range_id,
    Nat.choose_two_right]

/-- Sum of the second degrees over the rows of a full grid. -/
theorem sum_grid_snd {K₁ K₂ L : ℕ} (φ : Fin (K₁ * (K₂ * L)) ≃ Fin K₁ × Fin K₂ × Fin L) :
    ∑ i, ((φ i).2.1 : ℕ) = K₁ * L * K₂.choose 2 := by
  rw [Equiv.sum_comp φ (fun x => (x.2.1 : ℕ)), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => i) K₂, Finset.sum_range_id,
    Nat.choose_two_right]
  ring

/-- Sum of the exponential degrees over the rows of a full grid. -/
theorem sum_grid_thd {K₁ K₂ L : ℕ} (φ : Fin (K₁ * (K₂ * L)) ≃ Fin K₁ × Fin K₂ × Fin L) :
    ∑ i, ((φ i).2.2 : ℕ) = K₁ * K₂ * L.choose 2 := by
  rw [Equiv.sum_comp φ (fun x => (x.2.2 : ℕ)), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) L, Finset.sum_range_id, Nat.choose_two_right]
  ring

/-- Centred exponential degrees: `∑_{l < 2 h} |l - h| = h²`, half of `∑ l`. -/
theorem sum_range_abs_centered (h : ℕ) :
    ∑ l ∈ range (2 * h), |(l : ℝ) - h| = (h : ℝ) ^ 2 := by
  rw [two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib]
  have hterm : ∀ x ∈ range h, |(x : ℝ) - h| + |((h + x : ℕ) : ℝ) - h| = h := by
    intro x hx
    have hx' : (x : ℝ) ≤ h := by exact_mod_cast (mem_range.mp hx).le
    rw [abs_of_nonpos (by linarith), Nat.cast_add, add_sub_cancel_left,
      abs_of_nonneg (Nat.cast_nonneg x)]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_range, nsmul_eq_mul]
  ring

/-- Sum of the centred exponential degrees over the rows of a full grid with `L = 2 h₀`. -/
theorem sum_grid_centered {K₁ K₂ h₀ : ℕ}
    (φ : Fin (K₁ * (K₂ * (2 * h₀))) ≃ Fin K₁ × Fin K₂ × Fin (2 * h₀)) :
    ∑ i, |(((φ i).2.2 : ℕ) : ℝ) - h₀| = ((K₁ * K₂ * h₀ ^ 2 : ℕ) : ℝ) := by
  rw [Equiv.sum_comp φ (fun x => |((x.2.2 : ℕ) : ℝ) - h₀|), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun l => |(l : ℝ) - h₀|) (2 * h₀), sum_range_abs_centered]
  push_cast
  ring

/-- **Conditional three-logarithm lower bound, fibered form.** For
`Λ = m log 2 + log e - k log 3 - log d`: if one interpolation determinant with row degrees
`a + b < J`, `l ≤ 2 h₀` and column exponents `r ≤ R₁`, `s ≤ R₂`, `t ≤ R₃` is nonzero and the
budget holds, then `|Λ| > q^W m / (2 h₀ R₃)`. Against T14's `three_log_of_nonvanishing_det`:
the Schwarz exponent is the fibered one, the two radii are independent, the exponential
degrees are centred at `h₀`, and all row costs enter through their sums over the rows. -/
theorem three_log_collatz_fibered_of_det {N J h₀ R₁ R₂ R₃ W k m d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (hm : 0 < m)
    (a b l r s t : Fin N → ℕ) (hJ : ∀ i, a i + b i < J) (hl : ∀ i, l i ≤ 2 * h₀)
    (hr : ∀ c, r c ≤ R₁) (hs : ∀ c, s c ≤ R₂) (ht : ∀ c, t c ≤ R₃)
    {q Rad₁ Rad₂ : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hRad₁ : 0 < Rad₁) (hRad₂ : 0 < Rad₂)
    (hu : (R₁ : ℝ) * m + R₃ * k ≤ q * Rad₁) (hv : (R₂ : ℝ) * m + R₃ ≤ q * Rad₂)
    (hnz : (threeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t).det ≠ 0)
    (hbudget : (N.factorial : ℝ) * q ^ schwarzExponentFib J N W *
        (∏ i, (2 * (Rad₁ ^ a i * Rad₂ ^ b i * Real.exp (|(l i : ℝ) - h₀| *
          ((Real.log 3 * Rad₁ + |Real.log ((e : ℝ) / d)| * Rad₂) / m))))) *
        ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * N) * (d : ℝ) ^ (R₂ * ∑ i, l i) < 1) :
    q ^ W * m < 2 * h₀ * R₃ *
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  classical
  by_contra! h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hed : (0 : ℝ) < (e : ℝ) / d := div_pos heR hdR
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set Λ : ℝ := (m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d with hΛ
  have hloged : Real.log ((e : ℝ) / d) = Real.log e - Real.log d :=
    Real.log_div heR.ne' hdR.ne'
  let lam : ℝ := Real.log 3 / m
  let mu : ℝ := Real.log ((e : ℝ) / d) / m
  let x (c : Fin N) : ℝ := (r c : ℝ) * m + t c * k
  let y (c : Fin N) : ℝ := (s c : ℝ) * m - t c
  let cc (i : Fin N) : ℝ := (l i : ℝ) - h₀
  let Yc (c : Fin N) : ℝ := (3 : ℝ) ^ r c * ((e : ℝ) / d) ^ s c * 2 ^ t c
  let w (i c : Fin N) : ℝ := cc i * t c * Λ / m
  set X₀ : ℝ := (Real.log 3 * Rad₁ + |Real.log ((e : ℝ) / d)| * Rad₂) / m with hX₀def
  have hX₀ : |lam| * Rad₁ + |mu| * Rad₂ = X₀ := by
    simp only [lam, mu, hX₀def]
    rw [abs_div, abs_div, abs_of_pos hl3, abs_of_pos hmR]
    ring
  let B (i : Fin N) : ℝ := Rad₁ ^ a i * Rad₂ ^ b i * Real.exp (|cc i| * X₀)
  have hYpos (c) : 0 < Yc c := by positivity
  have hkey (i c : Fin N) : Yc c ^ l i =
      Yc c ^ h₀ * (Real.exp (cc i * (lam * x c + mu * y c)) * Real.exp (w i c)) := by
    have hlogY : Real.log (Yc c) = lam * x c + mu * y c + t c * Λ / m := by
      simp only [Yc, lam, mu, x, y]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
        hΛ, hloged]
      field_simp
      ring
    have hpow (n : ℕ) : Yc c ^ n = Real.exp (n * Real.log (Yc c)) := by
      rw [Real.exp_nat_mul, Real.exp_log (hYpos c)]
    rw [hpow (l i), hpow h₀, ← Real.exp_add, ← Real.exp_add, hlogY]
    congr 1
    simp only [w, cc]
    field_simp
    ring
  have hqW : q ^ W ≤ 1 := pow_le_one₀ hq.le hq'
  have hxq (c) : |x c| ≤ q * Rad₁ := by
    have h1 : (r c : ℝ) ≤ R₁ := by exact_mod_cast hr c
    have h2 : (t c : ℝ) ≤ R₃ := by exact_mod_cast ht c
    have h3 : (0 : ℝ) ≤ x c := by positivity
    have h4 : x c ≤ R₁ * m + R₃ * k :=
      add_le_add (mul_le_mul_of_nonneg_right h1 hmR.le)
        (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg k))
    rw [abs_of_nonneg h3]
    linarith
  have hyq (c) : |y c| ≤ q * Rad₂ := by
    have h1 : (s c : ℝ) ≤ R₂ := by exact_mod_cast hs c
    have h2 : (t c : ℝ) ≤ R₃ := by exact_mod_cast ht c
    have h3 : (s c : ℝ) * m ≤ R₂ * m := mul_le_mul_of_nonneg_right h1 hmR.le
    have h4 : (0 : ℝ) ≤ (s c : ℝ) * m := by positivity
    have h5 : (0 : ℝ) ≤ t c := Nat.cast_nonneg _
    have h6 : (0 : ℝ) ≤ (R₂ : ℝ) * m := by positivity
    rw [abs_le]
    constructor <;> simp only [y] <;> linarith
  have hcc (i) : |cc i| ≤ h₀ := by
    have h1 : (l i : ℝ) ≤ 2 * h₀ := by exact_mod_cast hl i
    have h2 : (0 : ℝ) ≤ l i := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> simp only [cc] <;> linarith
  have hw (i c) : 2 * |w i c| ≤ q ^ W := by
    have ht' : (t c : ℝ) ≤ R₃ := by exact_mod_cast ht c
    have h1 : |cc i| * t c ≤ h₀ * R₃ := mul_le_mul (hcc i) ht' (by positivity) (by positivity)
    have h2 : |cc i| * t c * |Λ| ≤ h₀ * R₃ * |Λ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    change 2 * |cc i * t c * Λ / m| ≤ q ^ W
    rw [abs_div, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos hmR, ← mul_div_assoc,
      div_le_iff₀ hmR]
    linarith
  have hB (i) : 0 ≤ B i := by positivity
  let E : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i c =>
    x c ^ a i * y c ^ b i * Real.exp (cc i * (lam * x c + mu * y c)) * (Real.exp (w i c) - 1)
  have hE (i c) : |E i c| ≤ B i * q ^ W := by
    have hx1 : |x c| ≤ Rad₁ := (hxq c).trans (mul_le_of_le_one_left hRad₁.le hq')
    have hy1 : |y c| ≤ Rad₂ := (hyq c).trans (mul_le_of_le_one_left hRad₂.le hq')
    have hv' : |w i c| ≤ 1 := by linarith [hw i c, abs_nonneg (w i c)]
    have he' : |Real.exp (w i c) - 1| ≤ q ^ W := (Real.abs_exp_sub_one_le hv').trans (hw i c)
    have harg : cc i * (lam * x c + mu * y c) ≤ |cc i| * X₀ := by
      rw [← hX₀]
      calc cc i * (lam * x c + mu * y c) ≤ |cc i * (lam * x c + mu * y c)| := le_abs_self _
        _ = |cc i| * |lam * x c + mu * y c| := abs_mul _ _
        _ ≤ |cc i| * (|lam| * Rad₁ + |mu| * Rad₂) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |lam * x c + mu * y c| ≤ |lam * x c| + |mu * y c| := abs_add_le _ _
            _ = |lam| * |x c| + |mu| * |y c| := by rw [abs_mul, abs_mul]
            _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hy1 (abs_nonneg _))
    change |x c ^ a i * y c ^ b i * Real.exp (cc i * (lam * x c + mu * y c)) *
      (Real.exp (w i c) - 1)| ≤ _
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx1 _)
      (pow_le_pow_left₀ (abs_nonneg _) hy1 _) (by positivity) (by positivity))
      (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (by positivity)) he' (abs_nonneg _)
      (by positivity)
  have heval := det_exp_polynomial_fibered_add_error_le (W := W) (J := J) a b hJ cc B
    (lam := lam) (mu := mu) (div_ne_zero hl3.ne' hmR.ne') x y E hq hq' hRad₁ hRad₂ hxq hyq hB hE
  rw [hX₀] at heval
  have hentry (i c) : (((threeLogMatrix 3 ((e : ℚ) / d) 2
      (-(k : ℤ)) 1 m a b l r s t) i c : ℚ) : ℝ) =
      Yc c ^ h₀ * (x c ^ a i * y c ^ b i * Real.exp (cc i * (lam * x c + mu * y c)) + E i c) := by
    have h1 : (((threeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t) i c : ℚ) : ℝ) =
        x c ^ a i * y c ^ b i * Yc c ^ l i := by
      simp [threeLogMatrix, x, y, Yc]
    rw [h1, hkey i c]
    change _ = Yc c ^ h₀ * (_ + x c ^ a i * y c ^ b i *
      Real.exp (cc i * (lam * x c + mu * y c)) * (Real.exp (w i c) - 1))
    ring
  have hdet : (((threeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t).det : ℚ) : ℝ) =
      (∏ c, Yc c ^ h₀) * (Matrix.of fun i c =>
      x c ^ a i * y c ^ b i * Real.exp (cc i * (lam * x c + mu * y c)) + E i c).det := by
    rw [← Matrix.det_mul_row]
    have hmap : (((threeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t).det : ℚ) : ℝ) =
        ((threeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t).map
        (Rat.castHom ℝ)).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    rw [hmap]
    congr 1
    ext i c
    exact hentry i c
  have hliou : (1 : ℝ) ≤
      |(((threeLogMatrix 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m a b l r s t).det : ℚ) : ℝ)| *
      (d : ℝ) ^ (R₂ * ∑ i, l i) := by
    exact_mod_cast collatz_det_liouville (k := k) (m := m) (e := e) hd a b l r s t hs hnz
  have hY (c) : Yc c ^ h₀ ≤ ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ h₀ := by
    apply pow_le_pow_left₀ (hYpos c).le
    have h1 : (3 : ℝ) ^ r c ≤ 3 ^ R₁ := pow_le_pow_right₀ (by norm_num) (hr c)
    have h3 : (2 : ℝ) ^ t c ≤ 2 ^ R₃ := pow_le_pow_right₀ (by norm_num) (ht c)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have h2 : ((e : ℝ) / d) ^ s c ≤ (e : ℝ) ^ R₂ :=
      (pow_le_pow_left₀ hed.le (div_le_self heR.le hd1) _).trans (pow_le_pow_right₀ he1 (hs c))
    exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
      (by positivity)
  have hYprod : ∏ c, Yc c ^ h₀ ≤ ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * N) := by
    calc ∏ c, Yc c ^ h₀ ≤ ∏ _c : Fin N, ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ h₀ :=
          Finset.prod_le_prod₀ (fun c _ => (pow_pos (hYpos c) _).le) (fun c _ => hY c)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hYprod0 : (0 : ℝ) ≤ ∏ c, Yc c ^ h₀ :=
    Finset.prod_nonneg fun c _ => (pow_pos (hYpos c) _).le
  have hrow : ∏ i, (Rad₁ ^ a i * Rad₂ ^ b i * Real.exp (|cc i| * X₀) + B i) =
      ∏ i, (2 * (Rad₁ ^ a i * Rad₂ ^ b i * Real.exp (|(l i : ℝ) - h₀| * X₀))) :=
    Finset.prod_congr rfl fun i _ => by simp only [B, cc]; ring
  rw [hrow] at heval
  rw [hdet, abs_mul, abs_of_nonneg hYprod0] at hliou
  have hD0 : (0 : ℝ) ≤ (d : ℝ) ^ (R₂ * ∑ i, l i) := by positivity
  have hfin := hliou.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hYprod heval (abs_nonneg _) (by positivity)) hD0)
  have hreorder : ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * N) *
      ((N.factorial : ℝ) * q ^ schwarzExponentFib J N W *
        ∏ i, (2 * (Rad₁ ^ a i * Rad₂ ^ b i * Real.exp (|(l i : ℝ) - h₀| * X₀)))) *
      (d : ℝ) ^ (R₂ * ∑ i, l i) =
      (N.factorial : ℝ) * q ^ schwarzExponentFib J N W *
        (∏ i, (2 * (Rad₁ ^ a i * Rad₂ ^ b i * Real.exp (|(l i : ℝ) - h₀| * X₀)))) *
        ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * N) * (d : ℝ) ^ (R₂ * ∑ i, l i) := by
    ring
  rw [hreorder] at hfin
  exact absurd hbudget (not_lt.mpr hfin)

/-- **Three-logarithm lower bound from the zero estimate, fibered form.** The rows are all
monomials `u^a v^b Y^l`, `a < K₁`, `b < K₂`, `l < 2 h₀`, so the row sums are explicit: the
degree cost is `Rad₁^(K₁-1) Rad₂^(K₂-1)` per **two** rows and the exponential cost `h₀ / 2`
(not `2 h₀`) frequencies per row. -/
theorem three_log_collatz_fibered_of_zero_estimate {K₁ K₂ h₀ J R₁ R₂ R₃ W k m d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (hm : 0 < m) (hJ : K₁ + K₂ ≤ J + 1)
    {q Rad₁ Rad₂ : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hRad₁ : 0 < Rad₁) (hRad₂ : 0 < Rad₂)
    (hu : (R₁ : ℝ) * m + R₃ * k ≤ q * Rad₁) (hv : (R₂ : ℝ) * m + R₃ ≤ q * Rad₂)
    (hz : ThreeLogZeroEstimate 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m K₁ K₂ (2 * h₀) R₁ R₂ R₃)
    (hbudget : ((K₁ * (K₂ * (2 * h₀))).factorial : ℝ) *
        q ^ schwarzExponentFib J (K₁ * (K₂ * (2 * h₀))) W *
        (2 ^ (K₁ * (K₂ * (2 * h₀))) * Rad₁ ^ (K₂ * (2 * h₀) * K₁.choose 2) *
          Rad₂ ^ (K₁ * (2 * h₀) * K₂.choose 2) *
          Real.exp (((K₁ * K₂ * h₀ ^ 2 : ℕ) : ℝ) *
            ((Real.log 3 * Rad₁ + |Real.log ((e : ℝ) / d)| * Rad₂) / m))) *
        ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * (K₁ * (K₂ * (2 * h₀)))) *
        (d : ℝ) ^ (R₂ * (K₁ * K₂ * (2 * h₀).choose 2)) < 1) :
    q ^ W * m < 2 * h₀ * R₃ *
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  obtain ⟨φ, r, s, t, hr, hs, ht, hnz⟩ := threeLog_minor_grid hz
  refine three_log_collatz_fibered_of_det (J := J) (h₀ := h₀) (W := W) hd he hm
    (fun i => ((φ i).1 : ℕ)) (fun i => ((φ i).2.1 : ℕ)) (fun i => ((φ i).2.2 : ℕ)) r s t
    (fun i => by have := (φ i).1.isLt; have := (φ i).2.1.isLt; omega)
    (fun i => (φ i).2.2.isLt.le) hr hs ht hq hq' hRad₁ hRad₂ hu hv hnz ?_
  have hprod : ∏ i, (2 * (Rad₁ ^ ((φ i).1 : ℕ) * Rad₂ ^ ((φ i).2.1 : ℕ) *
      Real.exp (|(((φ i).2.2 : ℕ) : ℝ) - h₀| *
        ((Real.log 3 * Rad₁ + |Real.log ((e : ℝ) / d)| * Rad₂) / m)))) =
      2 ^ (K₁ * (K₂ * (2 * h₀))) * Rad₁ ^ (K₂ * (2 * h₀) * K₁.choose 2) *
        Rad₂ ^ (K₁ * (2 * h₀) * K₂.choose 2) *
        Real.exp (((K₁ * K₂ * h₀ ^ 2 : ℕ) : ℝ) *
          ((Real.log 3 * Rad₁ + |Real.log ((e : ℝ) / d)| * Rad₂) / m)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, ← Real.exp_sum, ← Finset.sum_mul, sum_grid_fst, sum_grid_snd,
      sum_grid_centered]
    ring
  rw [hprod, sum_grid_thd]
  exact hbudget

end Analytic

/-! ## Section 3: the zero estimate on boxes that are short in the `s`-direction -/

section ZeroEstimateBox

open Polynomial

local notation "𝔓" => Polynomial (Polynomial ℚ)

/-- The box `[0, ν) × [0, ν₂) × [0, ν)`: short in the direction of the large-height number. -/
def abox (ν ν₂ : ℕ) : Finset (ℕ × ℕ × ℕ) := range ν ×ˢ range ν₂ ×ˢ range ν

/-- The box of differences of `abox`. -/
def adbox (ν ν₂ : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Icc (-(ν : ℤ)) ν ×ˢ Icc (-(ν₂ : ℤ)) ν₂ ×ˢ Icc (-(ν : ℤ)) ν

theorem mem_abox {ν ν₂ : ℕ} {z : ℕ × ℕ × ℕ} :
    z ∈ abox ν ν₂ ↔ z.1 < ν ∧ z.2.1 < ν₂ ∧ z.2.2 < ν := by
  simp [abox]

theorem card_abox (ν ν₂ : ℕ) : (abox ν ν₂).card = ν * ν₂ * ν := by
  simp [abox]; ring

theorem card_adbox (ν ν₂ : ℕ) :
    (adbox ν ν₂).card = (2 * ν + 1) * (2 * ν₂ + 1) * (2 * ν + 1) := by
  have h (a : ℕ) : (Icc (-(a : ℤ)) a).card = 2 * a + 1 := by
    rw [Int.card_Icc]; omega
  simp only [adbox, card_product, h]; ring

theorem abox_subset_box {ν ν₂ : ℕ} (h : ν₂ ≤ ν) : abox ν ν₂ ⊆ box ν := by
  intro z hz
  rw [mem_abox] at hz
  rw [mem_box]
  omega

theorem adbox_subset_dbox {ν ν₂ : ℕ} (h : ν₂ ≤ ν) : adbox ν ν₂ ⊆ dbox ν := by
  intro z hz
  simp only [adbox, dbox, mem_product, mem_Icc] at hz ⊢
  omega

/-- T15's line bound restricted to the short box: under `NoSmallRelation k m (2 ν²)` a line
along a nonzero difference vector contains at most `ν` projected points. -/
theorem line_card_le_abox {k m ν ν₂ : ℕ} (hν₂ : ν₂ ≤ ν)
    (hND : NoSmallRelation k m (2 * ν ^ 2)) {z₀ : ℕ × ℕ × ℕ} (hz₀ : z₀ ∈ abox ν ν₂)
    {δ : ℤ × ℤ × ℤ} (hδ : δ ∈ adbox ν ν₂) (hδ0 : δ ≠ 0) :
    (((abox ν ν₂).image (pt k m ν)).filter fun q =>
      (q.1 - (pt k m ν z₀).1) * (ptZ k m ν δ).2 =
        (q.2 - (pt k m ν z₀).2) * (ptZ k m ν δ).1).card ≤ ν :=
  (card_le_card (filter_subset_filter _ (image_subset_image (abox_subset_box hν₂)))).trans
    (line_card_le hND (abox_subset_box hν₂ hz₀) (adbox_subset_dbox hν₂ hδ) hδ0)

/-- **Zero estimate on a short box.** T15's `zero_estimate_core` on the box
`[0, ν) × [0, ν₂) × [0, ν)`, `ν₂ ≤ ν ≤ m`, with the number `lam` of points on a line left as a
parameter: a polynomial of degrees below `K₁`, `K₂`, `L` vanishing at all points with
`r ≤ R₁`, `s ≤ R₂`, `t ≤ R₃` is zero as soon as
`L (2 K₁ + K₂ - 3) (lam + 1 + Θ) < ν² ν₂` with `(2 ν + 1)² (2 ν₂ + 1) ≤ 2 Θ²`. -/
theorem zero_estimate_box {α₁ α₂ α₃ : ℚ} (hα₁ : 0 < α₁) (hα₁' : α₁ ≠ 1) (hα₂ : α₂ ≠ 0)
    (hα₃ : α₃ ≠ 0) {k m ν ν₂ K₁ K₂ L R₁ R₂ R₃ Θ lam : ℕ} (hν : ν ≤ m) (hν₂ : ν₂ ≤ ν)
    (hR₁ : ν + L ≤ R₁ + 2) (hR₂ : ν₂ ≤ R₂ + 1) (hR₃ : ν ≤ R₃ + 1)
    (hΘ : (2 * ν + 1) * (2 * ν₂ + 1) * (2 * ν + 1) ≤ 2 * Θ ^ 2)
    (hline : ∀ z₀ ∈ abox ν ν₂, ∀ δ ∈ adbox ν ν₂, δ ≠ 0 →
      (((abox ν ν₂).image (pt k m ν)).filter fun q =>
        (q.1 - (pt k m ν z₀).1) * (ptZ k m ν δ).2 =
          (q.2 - (pt k m ν z₀).2) * (ptZ k m ν δ).1).card ≤ lam)
    (hcount : L * ((K₁ - 1) + ((K₁ - 1) + (K₂ - 1))) * (lam + 1 + Θ) < ν * ν₂ * ν)
    (g : Fin K₁ × Fin K₂ × Fin L → ℚ)
    (hg : ∀ r s t : ℕ, r ≤ R₁ → s ≤ R₂ → t ≤ R₃ →
      ∑ i, g i * (((r : ℚ) * m + t * k) ^ (i.1 : ℕ) * ((s : ℚ) * m - t) ^ (i.2.1 : ℕ) *
        (α₁ ^ r * α₂ ^ s * α₃ ^ t) ^ (i.2.2 : ℕ)) = 0) : g = 0 := by
  classical
  by_contra hg0
  obtain ⟨⟨a₀, b₀, l₀⟩, hne⟩ : ∃ i, g i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg0 (funext hcon)
  have hν0 : 0 < ν := by
    rcases Nat.eq_zero_or_pos ν with h | h
    · rw [h] at hcount; simp at hcount
    · exact h
  have hm0 : (m : ℚ) ≠ 0 := by
    have : 0 < m := lt_of_lt_of_le hν0 hν
    positivity
  let c₁ : ℚ := (k : ℚ) + m * ν
  let lin : 𝔓 := C (C (m : ℚ) * X) - C (C c₁) * X
  let F (l : Fin L) : 𝔓 :=
    ∑ a : Fin K₁, ∑ b : Fin K₂, C (C (g (a, b, l))) * lin ^ (a : ℕ) * X ^ (b : ℕ)
  have hFev (l : Fin L) (x y : ℚ) : (F l).evalEval x y =
      ∑ a : Fin K₁, ∑ b : Fin K₂, g (a, b, l) * (m * x - c₁ * y) ^ (a : ℕ) * y ^ (b : ℕ) := by
    simp only [F, lin, evalEval_finsetSum, evalEval_mul, evalEval_pow, evalEval_sub, evalEval_C,
      evalEval_X, eval_mul, eval_C, eval_X]
  have hF : F l₀ ≠ 0 := by
    intro h0
    apply hne
    refine coeff_zero_of_forall_eval₂ (fun a b => g (a, b, l₀)) (fun u v => ?_) a₀ b₀
    have h1 := hFev l₀ ((u + c₁ * v) / m) v
    have e : (m : ℚ) * ((u + c₁ * v) / m) - c₁ * v = u := by field_simp; ring
    rw [h0, evalEval_zero, e] at h1
    exact h1.symm
  have hlin : lin.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  have hB (l : Fin L) : (F l).natDegree ≤ (K₁ - 1) + (K₂ - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun a _ =>
      natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    have h1 : (C (C (g (a, b, l))) * lin ^ (a : ℕ)).natDegree ≤ (a : ℕ) :=
      (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le _ hlin).trans (by simp))
    have h2 := natDegree_mul_le_of_le h1 (natDegree_X_pow_le (R := ℚ[X]) (b : ℕ))
    have := a.isLt
    have := b.isLt
    omega
  have hslin : (Bivariate.swap lin).natDegree ≤ 1 := by
    have e : Bivariate.swap lin = C (C (m : ℚ)) * X - C (C c₁) * C X := by
      simp [lin, Bivariate.swap_C, Bivariate.swap_Y]
    rw [e]
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      (by rw [← C_mul, natDegree_C]; exact Nat.zero_le _))
  have hA (l : Fin L) : degX (F l) ≤ K₁ - 1 := by
    have e : Bivariate.swap (F l) = ∑ a : Fin K₁, ∑ b : Fin K₂,
        C (C (g (a, b, l))) * Bivariate.swap lin ^ (a : ℕ) * C (X ^ (b : ℕ)) := by
      simp only [F, map_sum, map_mul, map_pow, Bivariate.swap_C_C, Bivariate.swap_Y]
    rw [degX, e]
    refine natDegree_sum_le_of_forall_le _ _ fun a _ =>
      natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    have h1 : (C (C (g (a, b, l))) * Bivariate.swap lin ^ (a : ℕ)).natDegree ≤ (a : ℕ) :=
      (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le _ hslin).trans (by simp))
    have h2 := (natDegree_mul_C_le (C (C (g (a, b, l))) * Bivariate.swap lin ^ (a : ℕ))
      (X ^ (b : ℕ))).trans h1
    have := a.isLt
    omega
  obtain ⟨D, hD, hDA, hDB, hDvan⟩ := exists_eliminant F ⟨l₀, hF⟩ α₁
    (fun i j h => Fin.ext (pow_right_injective₀ hα₁ hα₁' h)) hA hB
  let S₀ := (abox ν ν₂).image (pt k m ν)
  let Δ := ((adbox ν ν₂).erase 0).image (ptZ k m ν)
  have hsub := abox_subset_box hν₂
  have hptinj : Set.InjOn (pt k m ν) (abox ν ν₂ : Set (ℕ × ℕ × ℕ)) := fun z hz z' hz' h =>
    pt_fst_injOn hν (hsub hz) (hsub hz') (congrArg Prod.fst h)
  have hcard : S₀.card = ν * ν₂ * ν := by rw [card_image_of_injOn hptinj, card_abox]
  have hinj : Set.InjOn Prod.fst (S₀ : Set (ℚ × ℚ)) := by
    intro p hp q hq h
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (mem_coe.mp hp)
    obtain ⟨z', hz', rfl⟩ := mem_image.mp (mem_coe.mp hq)
    rw [pt_fst_injOn hν (hsub hz) (hsub hz') h]
  have hz : ∀ p ∈ S₀, D.evalEval p.1 p.2 = 0 := by
    intro p hp
    obtain ⟨⟨r, s, t⟩, hz', rfl⟩ := mem_image.mp hp
    have hz : r < ν ∧ s < ν₂ ∧ t < ν := mem_abox.mp hz'
    refine hDvan _ _ (α₁ ^ r * α₂ ^ s * α₃ ^ t)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hα₁.ne') (pow_ne_zero _ hα₂)) (pow_ne_zero _ hα₃))
      fun i => ?_
    have hi := i.isLt
    have h0 := hg (r + i) s t (by omega) (by omega) (by omega)
    have e1 : (m : ℚ) * ((pt k m ν (r, s, t)).1 + ((i : ℕ) : ℚ)) - c₁ * (pt k m ν (r, s, t)).2 =
        ((r + (i : ℕ) : ℕ) : ℚ) * m + t * k := by
      simp only [pt, ptZ, c₁]; push_cast; ring
    have e2 : (pt k m ν (r, s, t)).2 = (s : ℚ) * m - t := by simp [pt, ptZ]
    have e3 : α₁ ^ (i : ℕ) * (α₁ ^ r * α₂ ^ s * α₃ ^ t) = α₁ ^ (r + (i : ℕ)) * α₂ ^ s * α₃ ^ t := by
      rw [pow_add]; ring
    rw [← h0, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hFev, e1, e2, e3, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun l _ => by ring
  have hΔ : ∀ p ∈ S₀, ∀ q ∈ S₀, p ≠ q → q - p ∈ Δ := by
    intro p hp q hq hpq
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
    obtain ⟨z', hz', rfl⟩ := mem_image.mp hq
    rw [mem_abox] at hz hz'
    refine mem_image.mpr ⟨((z'.1 : ℤ) - z.1, (z'.2.1 : ℤ) - z.2.1, (z'.2.2 : ℤ) - z.2.2),
      mem_erase.mpr ⟨?_, ?_⟩, ?_⟩
    · intro h0
      apply hpq
      have h1 := congrArg Prod.fst h0
      have h2 := congrArg (fun w : ℤ × ℤ × ℤ => w.2.1) h0
      have h3 := congrArg (fun w : ℤ × ℤ × ℤ => w.2.2) h0
      simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
      have : z = z' := Prod.ext (by omega) (Prod.ext (by omega) (by omega))
      rw [this]
    · simp only [adbox, mem_product, mem_Icc]
      omega
    · ext <;> simp [pt, ptZ] <;> ring
  have hΔc : Δ.card ≤ 2 * Θ ^ 2 :=
    card_image_le.trans ((card_erase_le.trans (card_adbox ν ν₂).le).trans hΘ)
  have hline' : ∀ p ∈ S₀, ∀ σ ∈ Δ,
      (S₀.filter fun q => (q.1 - p.1) * σ.2 = (q.2 - p.2) * σ.1).card ≤ lam := by
    intro p hp σ hσ
    obtain ⟨z₀, hz₀, rfl⟩ := mem_image.mp hp
    obtain ⟨δ, hδ, rfl⟩ := mem_image.mp hσ
    rw [mem_erase] at hδ
    exact hline z₀ hz₀ δ hδ.2 hδ.1
  have h1 := planar_zero_estimate D hD hinj hΔ hΔc hline' (T := S₀) subset_rfl hz
  have h2 : (degX D + D.natDegree) * (lam + 1 + Θ) ≤
      L * ((K₁ - 1) + ((K₁ - 1) + (K₂ - 1))) * (lam + 1 + Θ) :=
    Nat.mul_le_mul_right _ (by rw [mul_add]; exact add_le_add hDA hDB)
  omega

/-- **T14's `ThreeLogZeroEstimate` on a short box**, for the Collatz triple `(3, e/d, 2)`,
`b = (-k, 1, m)`. -/
theorem threeLogZeroEstimate_collatz_box {d e k m ν ν₂ K₁ K₂ L R₁ R₂ R₃ Θ lam : ℕ}
    (hd : 0 < d) (he : 0 < e) (hν : ν ≤ m) (hν₂ : ν₂ ≤ ν)
    (hR₁ : ν + L ≤ R₁ + 2) (hR₂ : ν₂ ≤ R₂ + 1) (hR₃ : ν ≤ R₃ + 1)
    (hΘ : (2 * ν + 1) * (2 * ν₂ + 1) * (2 * ν + 1) ≤ 2 * Θ ^ 2)
    (hline : ∀ z₀ ∈ abox ν ν₂, ∀ δ ∈ adbox ν ν₂, δ ≠ 0 →
      (((abox ν ν₂).image (pt k m ν)).filter fun q =>
        (q.1 - (pt k m ν z₀).1) * (ptZ k m ν δ).2 =
          (q.2 - (pt k m ν z₀).2) * (ptZ k m ν δ).1).card ≤ lam)
    (hcount : L * ((K₁ - 1) + ((K₁ - 1) + (K₂ - 1))) * (lam + 1 + Θ) < ν * ν₂ * ν) :
    ThreeLogZeroEstimate 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m K₁ K₂ L R₁ R₂ R₃ := by
  intro g hg
  have hed : (e : ℚ) / d ≠ 0 :=
    div_ne_zero (by exact_mod_cast he.ne') (by exact_mod_cast hd.ne')
  refine zero_estimate_box (α₁ := 3) (α₂ := (e : ℚ) / d) (α₃ := 2) (by norm_num)
    (by norm_num) hed (by norm_num) hν hν₂ hR₁ hR₂ hR₃ hΘ hline hcount g ?_
  intro r s t hr hs ht
  have h := hg ⟨r, by omega⟩ ⟨s, by omega⟩ ⟨t, by omega⟩
  simpa using h

end ZeroEstimateBox

/-! ## Section 4: lines under a weaker non-degeneracy level -/

section Buckets

/-- The coordinate of `c` at the position where `w` is largest in absolute value. -/
private def sel (w₁ w₂ w₃ c₁ c₂ c₃ : ℤ) : ℤ :=
  if |w₂| ≤ |w₁| ∧ |w₃| ≤ |w₁| then c₁ else if |w₃| ≤ |w₂| then c₂ else c₃

private theorem sel_sub (w₁ w₂ w₃ c₁ c₂ c₃ c₁' c₂' c₃' : ℤ) :
    sel w₁ w₂ w₃ (c₁ - c₁') (c₂ - c₂') (c₃ - c₃') =
      sel w₁ w₂ w₃ c₁ c₂ c₃ - sel w₁ w₂ w₃ c₁' c₂' c₃' := by
  unfold sel
  split_ifs <;> rfl

private theorem abs_le_of_mul_eq {a b x y : ℤ} (h : a * y = b * x) (hxy : |x| ≤ |y|)
    (hy : y ≠ 0) : |a| ≤ |b| := by
  have h1 : |a| * |y| = |b| * |x| := by rw [← abs_mul, ← abs_mul, h]
  have h2 : |b| * |x| ≤ |b| * |y| := mul_le_mul_of_nonneg_left hxy (abs_nonneg _)
  exact le_of_mul_le_mul_right (by linarith) (abs_pos.mpr hy)

/-- If `d` is proportional to `w ≠ 0`, the coordinate of `d` at the largest coordinate of `w`
bounds all of `d`. -/
private theorem all_small_of_sel {w₁ w₂ w₃ d₁ d₂ d₃ A : ℤ}
    (h12 : d₁ * w₂ = d₂ * w₁) (h13 : d₁ * w₃ = d₃ * w₁) (h23 : d₂ * w₃ = d₃ * w₂)
    (hw : w₁ ≠ 0 ∨ w₂ ≠ 0 ∨ w₃ ≠ 0) (hs : |sel w₁ w₂ w₃ d₁ d₂ d₃| ≤ A) :
    |d₁| ≤ A ∧ |d₂| ≤ A ∧ |d₃| ≤ A := by
  unfold sel at hs
  split_ifs at hs with h1 h2
  · have hw1 : w₁ ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at h1
      have e2 := abs_nonpos_iff.mp h1.1
      have e3 := abs_nonpos_iff.mp h1.2
      tauto
    exact ⟨hs, (abs_le_of_mul_eq h12.symm h1.1 hw1).trans hs,
      (abs_le_of_mul_eq h13.symm h1.2 hw1).trans hs⟩
  · have h21 : |w₁| ≤ |w₂| := by
      by_contra hcon
      exact h1 ⟨(not_le.mp hcon).le, h2.trans (not_le.mp hcon).le⟩
    have hw2 : w₂ ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at h2 h21
      have e1 := abs_nonpos_iff.mp h21
      have e3 := abs_nonpos_iff.mp h2
      tauto
    exact ⟨(abs_le_of_mul_eq h12 h21 hw2).trans hs, hs,
      (abs_le_of_mul_eq h23.symm h2 hw2).trans hs⟩
  · have h32 : |w₂| ≤ |w₃| := (not_le.mp h2).le
    have h31 : |w₁| ≤ |w₃| := by
      by_contra hcon
      exact h1 ⟨h32.trans (not_le.mp hcon).le, (not_le.mp hcon).le⟩
    have hw3 : w₃ ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at h2
      exact absurd (abs_nonneg w₂) h2
    exact ⟨(abs_le_of_mul_eq h13 h31 hw3).trans hs, (abs_le_of_mul_eq h23 h32 hw3).trans hs, hs⟩

private theorem bucket_close {a b D : ℤ} (hD : 0 < D) (h : a / D = b / D) : |a - b| < D := by
  have ha := Int.emod_add_mul_ediv a D
  have hb := Int.emod_add_mul_ediv b D
  have ha0 := Int.emod_nonneg a hD.ne'
  have hb0 := Int.emod_nonneg b hD.ne'
  have ha1 := Int.emod_lt_of_pos a hD
  have hb1 := Int.emod_lt_of_pos b hD
  rw [h] at ha
  rw [abs_lt]
  constructor <;> linarith

/-- **Lines under a weak non-degeneracy level.** If there is no relation `a k + b = c m` with
coefficients up to `A` and `4 ν² < B (A + 1)`, a line along a nonzero difference vector
contains at most `B ν` projected points of the box `[0, ν)³`. T15's `line_card_le` is the case
`A = 2 ν²`, `B = 1` (up to a unit); here the level may be lowered by any factor `B` at the
price of `B` times more points per line. -/
theorem line_card_le_of_level {k m ν A B : ℕ} (hνm : ν < m) (hND : NoSmallRelation k m A)
    (hB : 4 * ν ^ 2 < B * (A + 1))
    {z₀ : ℕ × ℕ × ℕ} (hz₀ : z₀ ∈ box ν) {δ : ℤ × ℤ × ℤ} (hδ : δ ∈ dbox ν) (hδ0 : δ ≠ 0) :
    (((box ν).image (pt k m ν)).filter fun q =>
      (q.1 - (pt k m ν z₀).1) * (ptZ k m ν δ).2 =
        (q.2 - (pt k m ν z₀).2) * (ptZ k m ν δ).1).card ≤ B * ν := by
  classical
  obtain ⟨δ₁, δ₂, δ₃⟩ := δ
  simp only [dbox, mem_product, mem_Icc] at hδ
  obtain ⟨hd1, hd2, hd3⟩ := hδ
  rw [mem_box] at hz₀
  let Z := (box ν).filter fun z : ℕ × ℕ × ℕ =>
    ((pt k m ν z).1 - (pt k m ν z₀).1) * (ptZ k m ν (δ₁, δ₂, δ₃)).2 =
      ((pt k m ν z).2 - (pt k m ν z₀).2) * (ptZ k m ν (δ₁, δ₂, δ₃)).1
  have hsub : (((box ν).image (pt k m ν)).filter fun q =>
      (q.1 - (pt k m ν z₀).1) * (ptZ k m ν (δ₁, δ₂, δ₃)).2 =
        (q.2 - (pt k m ν z₀).2) * (ptZ k m ν (δ₁, δ₂, δ₃)).1) ⊆ Z.image (pt k m ν) := by
    intro q hq
    rw [mem_filter, mem_image] at hq
    obtain ⟨⟨z, hz, rfl⟩, hcol⟩ := hq
    exact mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, hcol⟩, rfl⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  have hrel : ∀ z ∈ Z, ∀ z' ∈ Z,
      (((z.2.1 : ℤ) - z'.2.1) * δ₃ - ((z.2.2 : ℤ) - z'.2.2) * δ₂) * k +
        -(((z.2.2 : ℤ) - z'.2.2) * δ₁ - ((z.1 : ℤ) - z'.1) * δ₃) =
        (((z.1 : ℤ) - z'.1) * δ₂ - ((z.2.1 : ℤ) - z'.2.1) * δ₁) * m := by
    intro z hz z' hz'
    have hc := (mem_filter.mp hz).2
    have hc' := (mem_filter.mp hz').2
    have hq : ((((((z.2.1 : ℤ) - z'.2.1) * δ₃ - ((z.2.2 : ℤ) - z'.2.2) * δ₂) * k +
        -(((z.2.2 : ℤ) - z'.2.2) * δ₁ - ((z.1 : ℤ) - z'.1) * δ₃) : ℤ) : ℚ)) =
        (((((z.1 : ℤ) - z'.1) * δ₂ - ((z.2.1 : ℤ) - z'.2.1) * δ₁) * m : ℤ) : ℚ) := by
      simp only [pt, ptZ] at hc hc'
      push_cast at hc hc' ⊢
      linear_combination (-1 : ℚ) * hc + hc'
    exact_mod_cast hq
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = δ₁ + k * δ₂ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = m * δ₂ - δ₃ := ⟨_, rfl⟩
  have hw : Q ≠ 0 ∨ Q * k - P * m ≠ 0 ∨ P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hQ0, -, hP0⟩ := hcon
    have hδ₂ : δ₂ = 0 := by
      by_contra h2
      have h3 : (m : ℤ) ≤ |(m : ℤ) * δ₂| := by
        rw [abs_mul, Nat.abs_cast]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs h2)
      have h4 : (m : ℤ) * δ₂ = δ₃ := by linarith
      rw [h4] at h3
      have h5 : |δ₃| ≤ ν := abs_le.mpr hd3
      have h6 : (ν : ℤ) < m := by exact_mod_cast hνm
      linarith
    have hδ₃ : δ₃ = 0 := by rw [hδ₂] at hQ; linarith
    have hδ₁ : δ₁ = 0 := by rw [hδ₂] at hP; linarith
    exact hδ0 (by rw [hδ₁, hδ₂, hδ₃]; rfl)
  let cz (z : ℕ × ℕ × ℕ) : ℤ := sel Q (Q * k - P * m) P
    (((z.2.1 : ℤ) - z₀.2.1) * δ₃ - ((z.2.2 : ℤ) - z₀.2.2) * δ₂)
    (((z.2.2 : ℤ) - z₀.2.2) * δ₁ - ((z.1 : ℤ) - z₀.1) * δ₃)
    (((z.1 : ℤ) - z₀.1) * δ₂ - ((z.2.1 : ℤ) - z₀.2.1) * δ₁)
  let ψ (z : ℕ × ℕ × ℕ) : ℕ := if δ₁ ≠ 0 then z.1 else if δ₂ ≠ 0 then z.2.1 else z.2.2
  have hbd (a a₀ : ℕ) (ha : a < ν) (ha₀ : a₀ < ν) : |(a : ℤ) - a₀| ≤ ν := by
    rw [abs_le]; constructor <;> omega
  have hcz (z : ℕ × ℕ × ℕ) (hz : z ∈ box ν) : |cz z| ≤ 2 * (ν : ℤ) ^ 2 := by
    rw [mem_box] at hz
    simp only [cz, sel]
    split_ifs
    · exact abs_cross_le (hbd _ _ hz.2.1 hz₀.2.1) (abs_le.mpr hd3)
        (hbd _ _ hz.2.2 hz₀.2.2) (abs_le.mpr hd2)
    · exact abs_cross_le (hbd _ _ hz.2.2 hz₀.2.2) (abs_le.mpr hd1)
        (hbd _ _ hz.1 hz₀.1) (abs_le.mpr hd3)
    · exact abs_cross_le (hbd _ _ hz.1 hz₀.1) (abs_le.mpr hd2)
        (hbd _ _ hz.2.1 hz₀.2.1) (abs_le.mpr hd1)
  have hA1 : (0 : ℤ) < (A : ℤ) + 1 := by positivity
  calc Z.card ≤ ((Icc (0 : ℤ) ((B : ℤ) - 1)) ×ˢ range ν).card := by
        apply card_le_card_of_injOn
          (fun z => ((cz z + 2 * (ν : ℤ) ^ 2) / ((A : ℤ) + 1), ψ z))
        · intro z hz
          have hzb := (mem_filter.mp hz).1
          have h1 := abs_le.mp (hcz z hzb)
          rw [mem_coe, mem_product, mem_Icc, mem_range]
          refine ⟨⟨Int.ediv_nonneg (by linarith) hA1.le, ?_⟩, ?_⟩
          · have h2 : (cz z + 2 * (ν : ℤ) ^ 2) / ((A : ℤ) + 1) < B :=
              Int.ediv_lt_of_lt_mul hA1 (by
                have h3 : ((4 * ν ^ 2 : ℕ) : ℤ) < ((B * (A + 1) : ℕ) : ℤ) := by exact_mod_cast hB
                push_cast at h3
                linarith)
            change (cz z + 2 * (ν : ℤ) ^ 2) / ((A : ℤ) + 1) ≤ (B : ℤ) - 1
            omega
          · rw [mem_box] at hzb
            simp only [ψ]
            split_ifs <;> omega
        · intro z hz z' hz' he
          simp only [Prod.mk.injEq] at he
          obtain ⟨heb, heψ⟩ := he
          have hr := hrel z hz z' hz'
          have hclose := bucket_close hA1 heb
          have hsel : cz z - cz z' = sel Q (Q * k - P * m) P
              (((z.2.1 : ℤ) - z'.2.1) * δ₃ - ((z.2.2 : ℤ) - z'.2.2) * δ₂)
              (((z.2.2 : ℤ) - z'.2.2) * δ₁ - ((z.1 : ℤ) - z'.1) * δ₃)
              (((z.1 : ℤ) - z'.1) * δ₂ - ((z.2.1 : ℤ) - z'.2.1) * δ₁) := by
            simp only [cz]
            rw [← sel_sub]
            congr 1 <;> ring
          have hs : |sel Q (Q * k - P * m) P
              (((z.2.1 : ℤ) - z'.2.1) * δ₃ - ((z.2.2 : ℤ) - z'.2.2) * δ₂)
              (((z.2.2 : ℤ) - z'.2.2) * δ₁ - ((z.1 : ℤ) - z'.1) * δ₃)
              (((z.1 : ℤ) - z'.1) * δ₂ - ((z.2.1 : ℤ) - z'.2.1) * δ₁)| ≤ A := by
            rw [← hsel]
            have e : cz z + 2 * (ν : ℤ) ^ 2 - (cz z' + 2 * (ν : ℤ) ^ 2) = cz z - cz z' := by ring
            rw [e] at hclose
            omega
          have h13 : (((z.2.1 : ℤ) - z'.2.1) * δ₃ - ((z.2.2 : ℤ) - z'.2.2) * δ₂) * P =
              (((z.1 : ℤ) - z'.1) * δ₂ - ((z.2.1 : ℤ) - z'.2.1) * δ₁) * Q := by
            rw [hP, hQ]
            linear_combination δ₂ * hr
          have h12 : (((z.2.1 : ℤ) - z'.2.1) * δ₃ - ((z.2.2 : ℤ) - z'.2.2) * δ₂) *
              (Q * k - P * m) =
              (((z.2.2 : ℤ) - z'.2.2) * δ₁ - ((z.1 : ℤ) - z'.1) * δ₃) * Q := by
            linear_combination Q * hr - (m : ℤ) * h13
          have h23 : (((z.2.2 : ℤ) - z'.2.2) * δ₁ - ((z.1 : ℤ) - z'.1) * δ₃) * P =
              (((z.1 : ℤ) - z'.1) * δ₂ - ((z.2.1 : ℤ) - z'.2.1) * δ₁) * (Q * k - P * m) := by
            linear_combination (-P) * hr + (k : ℤ) * h13
          obtain ⟨s1, s2, s3⟩ := all_small_of_sel h12 h13 h23 hw hs
          obtain ⟨e1, e2, e3⟩ := hND _ _ _ s1 (by rwa [abs_neg]) s3 hr
          have e2' := neg_eq_zero.mp e2
          have hzb := mem_box.mp (mem_filter.mp hz).1
          have hzb' := mem_box.mp (mem_filter.mp hz').1
          have hcancel {a b d : ℤ} (hd : d ≠ 0) (h : (a - b) * d = 0) : a = b :=
            sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hd)
          simp only [ψ] at heψ
          split_ifs at heψ with hδ₁ hδ₂
          · have he' : (z.1 : ℤ) = z'.1 := by exact_mod_cast heψ
            have a1 : (z.2.2 : ℤ) = z'.2.2 := hcancel hδ₁ (by
              rw [he'] at e2'; linear_combination e2')
            have a2 : (z.2.1 : ℤ) = z'.2.1 := hcancel hδ₁ (by
              rw [he'] at e3; linear_combination -e3)
            exact Prod.ext heψ (Prod.ext (by exact_mod_cast a2) (by exact_mod_cast a1))
          · have he' : (z.2.1 : ℤ) = z'.2.1 := by exact_mod_cast heψ
            have a1 : (z.2.2 : ℤ) = z'.2.2 := hcancel hδ₂ (by
              rw [he'] at e1; linear_combination -e1)
            have a2 : (z.1 : ℤ) = z'.1 := hcancel hδ₂ (by
              rw [he'] at e3; linear_combination e3)
            exact Prod.ext (by exact_mod_cast a2) (Prod.ext heψ (by exact_mod_cast a1))
          · have hδ₁' : δ₁ = 0 := not_not.mp hδ₁
            have hδ₂' : δ₂ = 0 := not_not.mp hδ₂
            have hδ₃ : δ₃ ≠ 0 := by
              intro h0
              exact hδ0 (by rw [hδ₁', hδ₂', h0]; rfl)
            have he' : (z.2.2 : ℤ) = z'.2.2 := by exact_mod_cast heψ
            have a1 : (z.2.1 : ℤ) = z'.2.1 := hcancel hδ₃ (by
              rw [he'] at e1; linear_combination e1)
            have a2 : (z.1 : ℤ) = z'.1 := hcancel hδ₃ (by
              rw [he'] at e2'; linear_combination -e2')
            exact Prod.ext (by exact_mod_cast a2) (Prod.ext (by exact_mod_cast a1) heψ)
    _ = B * ν := by
        rw [card_product, Int.card_Icc, card_range]
        congr 1
        omega

/-- The weak-level line bound on the short box. -/
theorem line_card_le_abox_of_level {k m ν ν₂ A B : ℕ} (hν₂ : ν₂ ≤ ν) (hνm : ν < m)
    (hND : NoSmallRelation k m A) (hB : 4 * ν ^ 2 < B * (A + 1))
    {z₀ : ℕ × ℕ × ℕ} (hz₀ : z₀ ∈ abox ν ν₂) {δ : ℤ × ℤ × ℤ} (hδ : δ ∈ adbox ν ν₂)
    (hδ0 : δ ≠ 0) :
    (((abox ν ν₂).image (pt k m ν)).filter fun q =>
      (q.1 - (pt k m ν z₀).1) * (ptZ k m ν δ).2 =
        (q.2 - (pt k m ν z₀).2) * (ptZ k m ν δ).1).card ≤ B * ν :=
  (card_le_card (filter_subset_filter _ (image_subset_image (abox_subset_box hν₂)))).trans
    (line_card_le_of_level hνm hND hB (abox_subset_box hν₂ hz₀) (adbox_subset_dbox hν₂ hδ) hδ0)

end Buckets

/-! ## Section 5: the analytic budget in bit form -/

section Budget

/-- `2 C(K, 2) = K (K - 1)`. -/
theorem two_mul_choose_two (K : ℕ) : 2 * K.choose 2 = K * (K - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self K).two_dvd]

/-- The fibered Schwarz exponent on a balanced grid: with `J = 2K` directions, `N = 2K W` rows
and vanishing order `W` it equals `K W (W - 1)`, i.e. `(W - 1) / 2` per row. -/
theorem schwarzExponentFib_balanced (K W : ℕ) :
    schwarzExponentFib (2 * K) (2 * K * (W + 1)) (W + 1) = K * (W + 1) * W := by
  have h := schwarzExponentFib_closed (J := 2 * K) (n := 2 * K * (W + 1)) (W := W + 1) le_rfl
  have e : 2 * ((W + 1) * (2 * K * (W + 1))) =
      2 * (K * (W + 1) * W) + 2 * K * ((W + 1) * (W + 1 + 1)) := by ring
  rw [e] at h
  omega

/-- `exp |log (e / d)| ≤ 2^H` for `1 ≤ d, e ≤ 2^H`. -/
theorem exp_abs_log_div_le {d e H : ℕ} (hd : 0 < d) (he : 0 < e) (hdH : d ≤ 2 ^ H)
    (heH : e ≤ 2 ^ H) : Real.exp |Real.log ((e : ℝ) / d)| ≤ 2 ^ H := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hd2 : (d : ℝ) ≤ 2 ^ H := by exact_mod_cast hdH
  have he2 : (e : ℝ) ≤ 2 ^ H := by exact_mod_cast heH
  have hpos : (0 : ℝ) < e / d := by positivity
  rcases abs_cases (Real.log ((e : ℝ) / d)) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h, Real.exp_log hpos]
    exact (div_le_self (by positivity) hdR).trans he2
  · rw [h, Real.exp_neg, Real.exp_log hpos, inv_div]
    exact (div_le_self (by positivity) heR).trans hd2

/-- **The analytic budget of the fibered determinant, in bits.** With `K₁ = K₂ = K`,
`L = 2 h₀`, `J = 2K`, `W = K h₀`, `q = 1/8`, radii `8 m (R₁ + R₃)` and `8 m (R₂ + 1)`, the
budget of `three_log_collatz_fibered_of_zero_estimate` holds as soon as, per pair of rows,
`2n + 6 + (2n + p)(K - 1) + h₀ (16 R₁ + 15 R₃) + h₀ H (12 R₂ + 8) ≤ 3 K h₀`,
where `K² · 2h₀ ≤ 2^n`, `m ≤ 2^n`, `d, e ≤ 2^H` and `64 (R₁ + R₃)(R₂ + 1) ≤ 2^p`. -/
theorem fibered_budget {d e m n H K h₀ R₁ R₂ R₃ p : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hm0 : 0 < m) (hmn : m ≤ 2 ^ n) (hK : 1 ≤ K)
    (hh : 1 ≤ h₀) (hN : K * (K * (2 * h₀)) ≤ 2 ^ n)
    (hP : 64 * ((R₁ + R₃) * (R₂ + 1)) ≤ 2 ^ p)
    (hlt : 2 * n + 6 + (2 * n + p) * (K - 1) + h₀ * (16 * R₁ + 15 * R₃) +
      h₀ * H * (12 * R₂ + 8) ≤ 3 * (K * h₀)) :
    ((K * (K * (2 * h₀))).factorial : ℝ) *
        (1 / 8) ^ schwarzExponentFib (2 * K) (K * (K * (2 * h₀))) (K * h₀) *
        (2 ^ (K * (K * (2 * h₀))) *
          (8 * (m : ℝ) * ((R₁ + R₃ : ℕ) : ℝ)) ^ (K * (2 * h₀) * K.choose 2) *
          (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ)) ^ (K * (2 * h₀) * K.choose 2) *
          Real.exp (((K * K * h₀ ^ 2 : ℕ) : ℝ) *
            ((Real.log 3 * (8 * (m : ℝ) * ((R₁ + R₃ : ℕ) : ℝ)) +
              |Real.log ((e : ℝ) / d)| * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ))) / m))) *
        ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * (K * (K * (2 * h₀)))) *
        (d : ℝ) ^ (R₂ * (K * K * (2 * h₀).choose 2)) < 1 := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hlt
  obtain ⟨W', hW'⟩ : ∃ W', (K' + 1) * h₀ = W' + 1 :=
    ⟨(K' + 1) * h₀ - 1, by have := Nat.mul_pos (Nat.succ_pos K') hh; omega⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (K' + 1) * (W' + 1) := ⟨_, rfl⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmle : (m : ℝ) ≤ 2 ^ n := by exact_mod_cast hmn
  -- the shapes of the exponents
  have eN : (K' + 1) * ((K' + 1) * (2 * h₀)) = 2 * M := by rw [hM, ← hW']; ring
  have eS : schwarzExponentFib (2 * (K' + 1)) ((K' + 1) * ((K' + 1) * (2 * h₀)))
      ((K' + 1) * h₀) = M * W' := by
    rw [show (K' + 1) * ((K' + 1) * (2 * h₀)) = 2 * (K' + 1) * ((K' + 1) * h₀) by ring, hW',
      schwarzExponentFib_balanced, hM]
  have eC : (K' + 1) * (2 * h₀) * (K' + 1).choose 2 = M * K' := by
    have h2 := two_mul_choose_two (K' + 1)
    rw [Nat.add_sub_cancel] at h2
    calc (K' + 1) * (2 * h₀) * (K' + 1).choose 2
        = (K' + 1) * h₀ * (2 * (K' + 1).choose 2) := by ring
      _ = (W' + 1) * ((K' + 1) * K') := by rw [h2, hW']
      _ = M * K' := by rw [hM]; ring
  have eE : (K' + 1) * (K' + 1) * h₀ ^ 2 = M * h₀ := by rw [hM, ← hW']; ring
  have eD : (K' + 1) * (K' + 1) * (2 * h₀).choose 2 ≤ 2 * (M * h₀) := by
    have h2 := two_mul_choose_two (2 * h₀)
    have h4 : 2 * h₀ * (2 * h₀ - 1) ≤ 2 * (2 * h₀ * h₀) := by
      calc 2 * h₀ * (2 * h₀ - 1) ≤ 2 * h₀ * (2 * h₀) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 2 * (2 * h₀ * h₀) := by ring
    have h3 : (2 * h₀).choose 2 ≤ 2 * h₀ * h₀ := by omega
    calc (K' + 1) * (K' + 1) * (2 * h₀).choose 2
        ≤ (K' + 1) * (K' + 1) * (2 * h₀ * h₀) := Nat.mul_le_mul_left _ h3
      _ = 2 * (M * h₀) := by rw [hM, ← hW']; ring
  rw [eN] at hN
  rw [eS, eN, eC, eE]
  -- the factors
  have hA : ((2 * M).factorial : ℝ) ≤ 2 ^ (n * (2 * M)) := by
    have h1 : (2 * M).factorial ≤ 2 ^ (n * (2 * M)) := by
      rw [pow_mul]
      exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hN _)
    exact_mod_cast h1
  have hP' : (64 : ℝ) * (((R₁ + R₃ : ℕ) : ℝ) * ((R₂ + 1 : ℕ) : ℝ)) ≤ 2 ^ p := by
    exact_mod_cast hP
  have hRR : (8 * (m : ℝ) * ((R₁ + R₃ : ℕ) : ℝ)) * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ)) ≤
      2 ^ (2 * n + p) := by
    have hm2 : (m : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := pow_le_pow_left₀ hmR.le hmle 2
    calc (8 * (m : ℝ) * ((R₁ + R₃ : ℕ) : ℝ)) * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ))
        = (m : ℝ) ^ 2 * (64 * (((R₁ + R₃ : ℕ) : ℝ) * ((R₂ + 1 : ℕ) : ℝ))) := by ring
      _ ≤ (2 ^ n) ^ 2 * 2 ^ p := mul_le_mul hm2 hP' (by positivity) (by positivity)
      _ = 2 ^ (2 * n + p) := by rw [pow_add, pow_mul']
  have hRad : (8 * (m : ℝ) * ((R₁ + R₃ : ℕ) : ℝ)) ^ (M * K') *
      (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ)) ^ (M * K') ≤ 2 ^ ((2 * n + p) * (M * K')) := by
    rw [← mul_pow, pow_mul (2 : ℝ) (2 * n + p)]
    exact pow_le_pow_left₀ (by positivity) hRR _
  have hExp : Real.exp (((M * h₀ : ℕ) : ℝ) *
      ((Real.log 3 * (8 * (m : ℝ) * ((R₁ + R₃ : ℕ) : ℝ)) +
        |Real.log ((e : ℝ) / d)| * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ))) / m)) ≤
      3 ^ (8 * (M * h₀ * (R₁ + R₃))) * 2 ^ (H * (8 * (M * h₀ * (R₂ + 1)))) := by
    have harg : ((M * h₀ : ℕ) : ℝ) *
        ((Real.log 3 * (8 * (m : ℝ) * ((R₁ + R₃ : ℕ) : ℝ)) +
          |Real.log ((e : ℝ) / d)| * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ))) / m) =
        ((8 * (M * h₀ * (R₁ + R₃)) : ℕ) : ℝ) * Real.log 3 +
          ((8 * (M * h₀ * (R₂ + 1)) : ℕ) : ℝ) * |Real.log ((e : ℝ) / d)| := by
      push_cast
      field_simp
    rw [harg, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [pow_mul (2 : ℝ) H]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_abs_log_div_le hd he hdH heH) _
  have hCol : ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * (2 * M)) ≤
      3 ^ (R₁ * (h₀ * (2 * M))) * 2 ^ ((H * R₂ + R₃) * (h₀ * (2 * M))) := by
    have he2 : (e : ℝ) ≤ 2 ^ H := by exact_mod_cast heH
    have h1 : (3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃ ≤ 3 ^ R₁ * 2 ^ (H * R₂ + R₃) := by
      rw [pow_add, pow_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) he2 _) (by positivity)) (by positivity)
    calc ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * (2 * M))
        ≤ (3 ^ R₁ * 2 ^ (H * R₂ + R₃)) ^ (h₀ * (2 * M)) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = 3 ^ (R₁ * (h₀ * (2 * M))) * 2 ^ ((H * R₂ + R₃) * (h₀ * (2 * M))) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
  have hD : (d : ℝ) ^ (R₂ * ((K' + 1) * (K' + 1) * (2 * h₀).choose 2)) ≤
      2 ^ (H * (R₂ * (2 * (M * h₀)))) := by
    have hd2 : (d : ℝ) ≤ 2 ^ H := by exact_mod_cast hdH
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    calc (d : ℝ) ^ (R₂ * ((K' + 1) * (K' + 1) * (2 * h₀).choose 2))
        ≤ (d : ℝ) ^ (R₂ * (2 * (M * h₀))) :=
          pow_le_pow_right₀ hd1 (Nat.mul_le_mul_left _ eD)
      _ ≤ (2 ^ H) ^ (R₂ * (2 * (M * h₀))) := pow_le_pow_left₀ (by positivity) hd2 _
      _ = 2 ^ (H * (R₂ * (2 * (M * h₀)))) := by rw [← pow_mul]
  have h3 : (3 : ℝ) ^ (8 * (M * h₀ * (R₁ + R₃))) * 3 ^ (R₁ * (h₀ * (2 * M))) ≤
      2 ^ (16 * (M * h₀ * R₁) + 13 * (M * h₀ * R₃)) := by
    have e1 : 8 * (M * h₀ * (R₁ + R₃)) + R₁ * (h₀ * (2 * M)) =
        10 * (M * h₀ * R₁) + 8 * (M * h₀ * R₃) := by ring
    rw [← pow_add, e1, pow_add, pow_add, pow_mul (3 : ℝ) 10, pow_mul (3 : ℝ) 8,
      pow_mul (2 : ℝ) 16, pow_mul (2 : ℝ) 13]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) _)
      (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by positivity) (by positivity)
  have hB : 2 ^ (2 * M) * (8 * (m : ℝ) * ((R₁ + R₃ : ℕ) : ℝ)) ^ (M * K') *
      (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ)) ^ (M * K') *
      Real.exp (((M * h₀ : ℕ) : ℝ) *
        ((Real.log 3 * (8 * (m : ℝ) * ((R₁ + R₃ : ℕ) : ℝ)) +
          |Real.log ((e : ℝ) / d)| * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ))) / m)) ≤
      2 ^ (2 * M) * 2 ^ ((2 * n + p) * (M * K')) *
        (3 ^ (8 * (M * h₀ * (R₁ + R₃))) * 2 ^ (H * (8 * (M * h₀ * (R₂ + 1))))) := by
    rw [mul_assoc ((2 : ℝ) ^ (2 * M))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hRad (by positivity)) hExp
      (Real.exp_pos _).le (by positivity)
  -- the total
  obtain ⟨X, hX⟩ : ∃ X, X = n * (2 * M) + 2 * M + (2 * n + p) * (M * K') +
      H * (8 * (M * h₀ * (R₂ + 1))) + (H * R₂ + R₃) * (h₀ * (2 * M)) +
      H * (R₂ * (2 * (M * h₀))) + (16 * (M * h₀ * R₁) + 13 * (M * h₀ * R₃)) := ⟨_, rfl⟩
  have hXY : X < 3 * (M * W') := by
    have hM0 : 0 < M := by rw [hM]; positivity
    have h1 := Nat.mul_le_mul_left M hlt
    rw [hW'] at h1
    have e2 : X + 4 * M = M * (2 * n + 6 + (2 * n + p) * K' + h₀ * (16 * R₁ + 15 * R₃) +
        h₀ * H * (12 * R₂ + 8)) := by rw [hX]; ring
    have e3 : M * (3 * (W' + 1)) = 3 * (M * W') + 3 * M := by ring
    omega
  have h8 : ((1 : ℝ) / 8) ^ (M * W') = (1 / 2) ^ (3 * (M * W')) := by
    rw [pow_mul (1 / 2 : ℝ) 3]; norm_num
  calc ((2 * M).factorial : ℝ) * (1 / 8) ^ (M * W') *
        (2 ^ (2 * M) * (8 * (m : ℝ) * ((R₁ + R₃ : ℕ) : ℝ)) ^ (M * K') *
          (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ)) ^ (M * K') *
          Real.exp (((M * h₀ : ℕ) : ℝ) *
            ((Real.log 3 * (8 * (m : ℝ) * ((R₁ + R₃ : ℕ) : ℝ)) +
              |Real.log ((e : ℝ) / d)| * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ))) / m))) *
        ((3 : ℝ) ^ R₁ * (e : ℝ) ^ R₂ * 2 ^ R₃) ^ (h₀ * (2 * M)) *
        (d : ℝ) ^ (R₂ * ((K' + 1) * (K' + 1) * (2 * h₀).choose 2))
      ≤ 2 ^ (n * (2 * M)) * (1 / 8) ^ (M * W') *
        (2 ^ (2 * M) * 2 ^ ((2 * n + p) * (M * K')) *
          (3 ^ (8 * (M * h₀ * (R₁ + R₃))) * 2 ^ (H * (8 * (M * h₀ * (R₂ + 1)))))) *
        (3 ^ (R₁ * (h₀ * (2 * M))) * 2 ^ ((H * R₂ + R₃) * (h₀ * (2 * M)))) *
        2 ^ (H * (R₂ * (2 * (M * h₀)))) :=
        mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hA (by positivity)) hB
          (by positivity) (by positivity)) hCol (by positivity) (by positivity)) hD
          (by positivity) (by positivity)
    _ = (3 ^ (8 * (M * h₀ * (R₁ + R₃))) * 3 ^ (R₁ * (h₀ * (2 * M)))) *
        (2 ^ (n * (2 * M)) * 2 ^ (2 * M) * 2 ^ ((2 * n + p) * (M * K')) *
          2 ^ (H * (8 * (M * h₀ * (R₂ + 1)))) * 2 ^ ((H * R₂ + R₃) * (h₀ * (2 * M))) *
          2 ^ (H * (R₂ * (2 * (M * h₀))))) * (1 / 2) ^ (3 * (M * W')) := by
        rw [h8]; ring
    _ ≤ 2 ^ (16 * (M * h₀ * R₁) + 13 * (M * h₀ * R₃)) *
        (2 ^ (n * (2 * M)) * 2 ^ (2 * M) * 2 ^ ((2 * n + p) * (M * K')) *
          2 ^ (H * (8 * (M * h₀ * (R₂ + 1)))) * 2 ^ ((H * R₂ + R₃) * (h₀ * (2 * M))) *
          2 ^ (H * (R₂ * (2 * (M * h₀))))) * (1 / 2) ^ (3 * (M * W')) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity))
          (by positivity)
    _ = 2 ^ X * (1 / 2) ^ (3 * (M * W')) := by
        rw [hX, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]; ring
    _ < 1 := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
        exact pow_lt_pow_right₀ (by norm_num) hXY

end Budget

/-! ## Section 6: the three-logarithm bound with exponent `63600000 n³ H` -/

section Sharp

open Collatz.Theory.PrimeCancellationPadeAndPairWall

open private form_facts mono_le from Collatz.Theory.ThreeLogZeroEstimateAndBaker

/-- Pair counting on the short box `ν × σ² × ν`: `Θ = (2ν + 1)(σ + 1)` is admissible. -/
theorem theta_short_box (ν σ : ℕ) :
    (2 * ν + 1) * (2 * σ ^ 2 + 1) * (2 * ν + 1) ≤ 2 * ((2 * ν + 1) * (σ + 1)) ^ 2 := by
  have h : 2 * σ ^ 2 + 1 ≤ 2 * (σ + 1) ^ 2 := by
    calc 2 * σ ^ 2 + 1 ≤ 2 * σ ^ 2 + (4 * σ + 2) := by omega
      _ = 2 * (σ + 1) ^ 2 := by ring
  calc (2 * ν + 1) * (2 * σ ^ 2 + 1) * (2 * ν + 1)
      = (2 * ν + 1) ^ 2 * (2 * σ ^ 2 + 1) := by ring
    _ ≤ (2 * ν + 1) ^ 2 * (2 * (σ + 1) ^ 2) := Nat.mul_le_mul_left _ h
    _ = 2 * ((2 * ν + 1) * (σ + 1)) ^ 2 := by ring

/-- **The engine.** Parameters: `K` (both polynomial degrees), `2 h₀` (number of exponential
frequencies, centred), a short box `ν × ν₂ × ν`, pair-counting constant `Θ`, line bound `B ν`
from non-degeneracy at level `A` (`4 ν² < B (A + 1)`), and `p` with
`64 (2ν + 2h₀) ν₂ ≤ 2^p`.  If the zero-estimate count
`2h₀ · 3(K - 1) · (B ν + 1 + Θ) < ν² ν₂` and the budget
`2n + 6 + (2n + p)(K - 1) + h₀ (31 ν + 32 h₀) + 12 h₀ H ν₂ ≤ 3 K h₀` hold, then
`|m log 2 + log e - k log 3 - log d| ≥ 2^(-3 K h₀)`. -/
theorem three_log_baker_fibered_engine {d e k m n H K h₀ ν ν₂ Θ B A p : ℕ}
    (hd : 0 < d) (he : 0 < e) (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H)
    (hmn : m < 2 ^ n) (hK : 1 ≤ K) (hh : 1 ≤ h₀) (hν₂ : 1 ≤ ν₂) (hνν : ν₂ ≤ ν)
    (hνm : ν < m) (h3H : 3 * (H + 1) ≤ m) (hfin : 2 * h₀ * ν ≤ m)
    (hN : K * (K * (2 * h₀)) ≤ 2 ^ n) (hP : 64 * ((2 * ν + 2 * h₀) * ν₂) ≤ 2 ^ p)
    (hΘ : (2 * ν + 1) * (2 * ν₂ + 1) * (2 * ν + 1) ≤ 2 * Θ ^ 2)
    (hB : 4 * ν ^ 2 < B * (A + 1))
    (hND : |(m : ℝ) * Real.log 2 - k * Real.log 3| < H + 1 → NoSmallRelation k m A)
    (hcount : 2 * h₀ * ((K - 1) + ((K - 1) + (K - 1))) * (B * ν + 1 + Θ) < ν * ν₂ * ν)
    (hlt : 2 * n + 6 + (2 * n + p) * (K - 1) + h₀ * (31 * ν + 32 * h₀) + 12 * h₀ * H * ν₂ ≤
      3 * (K * h₀)) :
    (1 / 2 : ℝ) ^ (3 * (K * h₀)) ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  rcases lt_or_ge |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| 1
    with hsmall | hbig
  swap
  · exact (pow_le_one₀ (by norm_num) (by norm_num)).trans hbig
  obtain ⟨hform, hkm, -⟩ := form_facts hd he hdH heH hH h3H hsmall
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨R₁, hR₁⟩ : ∃ x : ℕ, x + 2 = ν + 2 * h₀ := ⟨ν + 2 * h₀ - 2, by omega⟩
  obtain ⟨R₂, hR₂⟩ : ∃ x : ℕ, x + 1 = ν₂ := ⟨ν₂ - 1, by omega⟩
  obtain ⟨R₃, hR₃⟩ : ∃ x : ℕ, x + 1 = ν := ⟨ν - 1, by omega⟩
  have hNDA := hND hform
  have hz : ThreeLogZeroEstimate 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m K K (2 * h₀) R₁ R₂ R₃ :=
    threeLogZeroEstimate_collatz_box (ν := ν) (ν₂ := ν₂) (Θ := Θ) (lam := B * ν) hd he hνm.le
      hνν (by omega) (by omega) (by omega) hΘ
      (fun z₀ hz₀ δ hδ hδ0 => line_card_le_abox_of_level hνν hνm hNDA hB hz₀ hδ hδ0) hcount
  -- the radii
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hR₃m : (R₃ : ℝ) ≤ m := by exact_mod_cast (show R₃ ≤ m by omega)
  have hR₁0 : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg _
  have hR₂0 : (0 : ℝ) ≤ R₂ := Nat.cast_nonneg _
  have hR₃0 : (0 : ℝ) ≤ R₃ := Nat.cast_nonneg _
  have hu : (R₁ : ℝ) * m + R₃ * k ≤ 1 / 8 * (8 * (m : ℝ) * ((R₁ + R₃ : ℕ) : ℝ)) := by
    have h1 : (R₃ : ℝ) * k ≤ R₃ * m := mul_le_mul_of_nonneg_left hk' hR₃0
    push_cast
    linarith
  have hv : (R₂ : ℝ) * m + R₃ ≤ 1 / 8 * (8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ)) := by
    push_cast
    linarith
  have hRad₁ : (0 : ℝ) < 8 * (m : ℝ) * ((R₁ + R₃ : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((R₁ + R₃ : ℕ) : ℝ) := by exact_mod_cast (show 0 < R₁ + R₃ by omega)
    positivity
  have hRad₂ : (0 : ℝ) < 8 * (m : ℝ) * ((R₂ + 1 : ℕ) : ℝ) := by positivity
  -- the budget
  have hP' : 64 * ((R₁ + R₃) * (R₂ + 1)) ≤ 2 ^ p := by
    refine le_trans ?_ hP
    rw [hR₂]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have hlt' : 2 * n + 6 + (2 * n + p) * (K - 1) + h₀ * (16 * R₁ + 15 * R₃) +
      h₀ * H * (12 * R₂ + 8) ≤ 3 * (K * h₀) := by
    have h1 : h₀ * (16 * R₁ + 15 * R₃) ≤ h₀ * (31 * ν + 32 * h₀) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : h₀ * H * (12 * R₂ + 8) ≤ h₀ * H * (12 * ν₂) := Nat.mul_le_mul_left _ (by omega)
    have h3 : h₀ * H * (12 * ν₂) = 12 * h₀ * H * ν₂ := by ring
    omega
  have hbudget := fibered_budget (R₁ := R₁) (R₂ := R₂) (R₃ := R₃) hd he hdH heH hm0 hmn.le hK
    hh hN hP' hlt'
  have hfinal := three_log_collatz_fibered_of_zero_estimate (K₁ := K) (K₂ := K) (h₀ := h₀)
    (J := 2 * K) (R₁ := R₁) (R₂ := R₂) (R₃ := R₃) (W := K * h₀) (k := k) hd he hm0 (by omega)
    (q := 1 / 8) (by norm_num) (by norm_num) hRad₁ hRad₂ hu hv hz hbudget
  -- conclusion
  have hc : (2 * (h₀ : ℝ) * R₃) ≤ m := by
    exact_mod_cast (show 2 * h₀ * R₃ ≤ m from (Nat.mul_le_mul_left _ (by omega)).trans hfin)
  have hres : (1 / 8 : ℝ) ^ (K * h₀) <
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
    have h1 := mul_le_mul_of_nonneg_right hc
      (abs_nonneg ((m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d))
    have h2 := lt_of_lt_of_le hfinal h1
    rw [mul_comm ((1 / 8 : ℝ) ^ (K * h₀))] at h2
    exact lt_of_mul_lt_mul_left h2 hmR.le
  rw [pow_mul, show ((1 : ℝ) / 2) ^ 3 = 1 / 8 by norm_num]
  exact hres.le

/-- The non-degeneracy level of the sharp bound: `A = 20971520000 n³ H²`. -/
def sharpLevel (n H : ℕ) : ℕ := 20971520000 * n ^ 3 * H ^ 2

/-- The exponent of the sharp bound: `E₁₇(n, H) = 63600000 n³ H`. -/
def sharpExponent (n H : ℕ) : ℕ := 63600000 * n ^ 3 * H

/-- The level is positive. -/
theorem sharpLevel_pos {n H : ℕ} (hn : 1 ≤ n) (hH : 1 ≤ H) : 20971520000 ≤ sharpLevel n H := by
  unfold sharpLevel
  calc 20971520000 = 20971520000 * 1 * 1 := by norm_num
    _ ≤ 20971520000 * n ^ 3 * H ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hn)) (Nat.one_le_pow _ _ hH)

private theorem sharp_thr_facts {m n H : ℕ} (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : 82 * sharpLevel n H ^ 2 * (H + 3) < m) :
    85 ≤ n ∧ 82 * 20971520000 ^ 2 * n ^ 6 * H ^ 5 < m := by
  have hT : 82 * 20971520000 ^ 2 * n ^ 6 * H ^ 5 < m := by
    refine lt_of_le_of_lt ?_ hthr
    unfold sharpLevel
    calc 82 * 20971520000 ^ 2 * n ^ 6 * H ^ 5
        = 82 * (20971520000 * n ^ 3 * H ^ 2) ^ 2 * H := by ring
      _ ≤ 82 * (20971520000 * n ^ 3 * H ^ 2) ^ 2 * (H + 3) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_, hT⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero, Nat.lt_one_iff] at hmn
    omega
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  by_contra hcon
  have h1 : (2 : ℕ) ^ n ≤ 2 ^ 84 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : (2 : ℕ) ^ 84 ≤ 82 * 20971520000 ^ 2 * 1 ^ 6 * 4 ^ 5 := by norm_num
  have h3 : 82 * 20971520000 ^ 2 * 1 ^ 6 * 4 ^ 5 ≤ 82 * 20971520000 ^ 2 * n ^ 6 * H ^ 5 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn1 6))
      (Nat.pow_le_pow_left hH 5)
  omega

/-- **The sharp bound from a non-degeneracy hypothesis.** Let `d, e ≥ 1` be at most `2^H`,
`H ≥ 4`, `m < 2^n`, `m > 82 A² (H + 3)` with `A = 20971520000 n³ H²`, and suppose there is
no integer relation `a k + b = c m` with `|a|, |b|, |c| ≤ A` (needed only when
`|m log 2 - k log 3| < H + 1`).  Then
`|m log 2 + log e - k log 3 - log d| ≥ 2^(-63600000 n³ H)`.
Parameters: `h₀ = 2n`, `K = 10600000 n² H`, box `ν × ν₂ × ν` with `ν₂ = (640 n)²`,
`ν = H ν₂`, line bound `32 n ν`. -/
theorem three_log_baker_sharp_of_noSmallRelation {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : 82 * sharpLevel n H ^ 2 * (H + 3) < m)
    (hND : |(m : ℝ) * Real.log 2 - k * Real.log 3| < H + 1 →
      NoSmallRelation k m (sharpLevel n H)) :
    (1 / 2 : ℝ) ^ sharpExponent n H ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  obtain ⟨hn85, hT⟩ := sharp_thr_facts hH hmn hthr
  have hn1 : 1 ≤ n := by omega
  have hH1 : 1 ≤ H := by omega
  have hT' : ∀ c a b : ℕ, c ≤ 82 * 20971520000 ^ 2 → a ≤ 6 → b ≤ 5 → c * n ^ a * H ^ b < m :=
    fun c a b hc ha hb => lt_of_le_of_lt (mono_le hn1 hH1 hc ha hb) hT
  obtain ⟨σ, hσ⟩ : ∃ x : ℕ, x = 640 * n := ⟨_, rfl⟩
  obtain ⟨ν₂, hν₂⟩ : ∃ x : ℕ, x = 409600 * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ x : ℕ, x = 409600 * n ^ 2 * H := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x : ℕ, x = 10600000 * n ^ 2 * H := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ x : ℕ, x = (2 * n + 2) / 3 := ⟨_, rfl⟩
  have hp1 : 2 * n ≤ 3 * p := by omega
  have hp2 : 3 * p ≤ 2 * n + 2 := by omega
  -- monomials
  have hn2 : 0 < n ^ 2 := pow_pos hn1 2
  have hX2 : 1 ≤ n ^ 2 * H := Nat.mul_pos hn2 hH1
  have hX2n : n ≤ n ^ 2 * H := by
    calc n = 1 * n ^ 1 * H ^ 0 := by ring
      _ ≤ 1 * n ^ 2 * H ^ 1 := mono_le hn1 hH1 le_rfl (by norm_num) (by norm_num)
      _ = n ^ 2 * H := by ring
  have hX2nn : n ^ 2 ≤ n ^ 2 * H := Nat.le_mul_of_pos_right _ hH1
  have hX3 : 85 * (n ^ 2 * H) ≤ n ^ 3 * H := by
    calc 85 * (n ^ 2 * H) ≤ n * (n ^ 2 * H) := Nat.mul_le_mul_right _ hn85
      _ = n ^ 3 * H := by ring
  have hexpo : sharpExponent n H = 3 * (K * (2 * n)) := by rw [sharpExponent, hK]; ring
  rw [hexpo]
  refine three_log_baker_fibered_engine (ν := ν) (ν₂ := ν₂) (Θ := (2 * ν + 1) * (σ + 1))
    (B := 32 * n) (A := sharpLevel n H) (p := p) hd he hdH heH hH hmn ?_ (by omega) ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ hND ?_ ?_
  · rw [hK]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hn2) hH1
  · rw [hν₂]
    exact Nat.mul_pos (by norm_num) hn2
  · rw [hν, hν₂]
    exact Nat.le_mul_of_pos_right _ hH1
  · have h := hT' 409600 2 1 (by norm_num) (by norm_num) (by norm_num)
    rw [pow_one] at h
    rw [hν]
    exact h
  · have h := hT' 6 0 1 (by norm_num) (by norm_num) (by norm_num)
    rw [pow_zero, pow_one] at h
    omega
  · have h := hT' 1638400 3 1 (by norm_num) (by norm_num) (by norm_num)
    have e : 2 * (2 * n) * ν = 1638400 * n ^ 3 * H ^ 1 := by rw [hν]; ring
    omega
  · have e : K * (K * (2 * (2 * n))) = 449440000000000 * n ^ 5 * H ^ 2 := by rw [hK]; ring
    rw [e]
    exact ((hT' _ 5 2 (by norm_num) (by norm_num) (by norm_num)).trans hmn).le
  · -- `64 (2ν + 4n) ν₂ ≤ 2^p` from `P³ ≤ thr² < 2^(2n) ≤ 2^(3p)`
    have hPle : 64 * ((2 * ν + 2 * (2 * n)) * ν₂) ≤ 21474941337600 * n ^ 4 * H := by
      have h1 : 2 * ν + 2 * (2 * n) ≤ 819204 * (n ^ 2 * H) := by
        have e : 2 * ν = 819200 * (n ^ 2 * H) := by rw [hν]; ring
        omega
      calc 64 * ((2 * ν + 2 * (2 * n)) * ν₂)
          ≤ 64 * ((819204 * (n ^ 2 * H)) * ν₂) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
        _ = 21474941337600 * n ^ 4 * H := by rw [hν₂]; ring
    have hP3 : (21474941337600 * n ^ 4 * H) ^ 3 ≤
        (82 * 20971520000 ^ 2 * n ^ 6 * H ^ 5) ^ 2 := by
      calc (21474941337600 * n ^ 4 * H) ^ 3 = 21474941337600 ^ 3 * n ^ 12 * H ^ 3 := by ring
        _ ≤ (82 * 20971520000 ^ 2) ^ 2 * n ^ 12 * H ^ 10 :=
          mono_le hn1 hH1 (by norm_num) le_rfl (by norm_num)
        _ = (82 * 20971520000 ^ 2 * n ^ 6 * H ^ 5) ^ 2 := by ring
    have h2 : (82 * 20971520000 ^ 2 * n ^ 6 * H ^ 5) ^ 2 < (2 ^ p) ^ 3 := by
      calc (82 * 20971520000 ^ 2 * n ^ 6 * H ^ 5) ^ 2 < (2 ^ n) ^ 2 :=
            Nat.pow_lt_pow_left (hT.trans hmn) (by norm_num)
        _ = 2 ^ (2 * n) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (3 * p) := Nat.pow_le_pow_right (by norm_num) hp1
        _ = (2 ^ p) ^ 3 := by rw [← pow_mul, mul_comm]
    have h3 : (64 * ((2 * ν + 2 * (2 * n)) * ν₂)) ^ 3 < (2 ^ p) ^ 3 :=
      lt_of_le_of_lt ((Nat.pow_le_pow_left hPle 3).trans hP3) h2
    exact (lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h3).le
  · have e : ν₂ = σ ^ 2 := by rw [hν₂, hσ]; ring
    rw [e]
    exact theta_short_box ν σ
  · have e : 32 * n * (sharpLevel n H + 1) = 4 * ν ^ 2 + 32 * n := by
      rw [hν, sharpLevel]; ring
    omega
  · -- the zero-estimate count
    have e : 32 * n * ν + 1 + (2 * ν + 1) * (σ + 1) =
        537395200 * (n ^ 3 * H) + 819200 * (n ^ 2 * H) + 640 * n + 2 := by
      rw [hν, hσ]; ring
    have h1 : 32 * n * ν + 1 + (2 * ν + 1) * (σ + 1) ≤ 538215042 * (n ^ 3 * H) := by omega
    have hpos : 0 < n ^ 6 * H ^ 2 := Nat.mul_pos (pow_pos hn1 6) (pow_pos hH1 2)
    calc 2 * (2 * n) * ((K - 1) + ((K - 1) + (K - 1))) * (32 * n * ν + 1 + (2 * ν + 1) * (σ + 1))
        ≤ 2 * (2 * n) * (3 * K) * (538215042 * (n ^ 3 * H)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) h1
      _ = 68460953342400000 * (n ^ 6 * H ^ 2) := by rw [hK]; ring
      _ < 68719476736000000 * (n ^ 6 * H ^ 2) := Nat.mul_lt_mul_of_pos_right (by norm_num) hpos
      _ = ν * ν₂ * ν := by rw [hν, hν₂]; ring
  · -- the budget
    have hpK : 3 * ((2 * n + p) * (K - 1)) ≤ (8 * n + 2) * K := by
      calc 3 * ((2 * n + p) * (K - 1)) = (3 * (2 * n + p)) * (K - 1) := by ring
        _ ≤ (8 * n + 2) * K := Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
    have e1 : (8 * n + 2) * K = 84800000 * (n ^ 3 * H) + 21200000 * (n ^ 2 * H) := by
      rw [hK]; ring
    have e2 : 2 * n * (31 * ν + 32 * (2 * n)) + 12 * (2 * n) * H * ν₂ =
        35225600 * (n ^ 3 * H) + 128 * n ^ 2 := by rw [hν, hν₂]; ring
    have e3 : 3 * (K * (2 * n)) = 63600000 * (n ^ 3 * H) := by rw [hK]; ring
    omega

end Sharp

/-! ## Section 7: windows, the cap-free theorem and the all-`m` theorem -/

section Global

open Collatz.Theory.PrimeCancellationPadeAndPairWall

open private mono_le gap_aux from Collatz.Theory.ThreeLogZeroEstimateAndBaker

private theorem bit_length_pos {m n : ℕ} (hm : 0 < m) (hmn : m < 2 ^ n) : 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp only [pow_zero, Nat.lt_one_iff] at hmn
    omega
  · exact h

private theorem pow_two_le_pow_ten {A : ℕ} (hA : 3 ≤ A) : 82 * A ^ 2 ≤ 4 * A ^ 10 := by
  have h8 : 3 ^ 8 ≤ A ^ 8 := Nat.pow_le_pow_left hA 8
  calc 82 * A ^ 2 ≤ (4 * 3 ^ 8) * A ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ (4 * A ^ 8) * A ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h8)
    _ = 4 * A ^ 10 := by ring

/-- **The sharp bound inside a two-logarithm window.** Let `1 / (c K)` be a window through
`N` with `c ≥ 82`, the level `A = 20971520000 n³ H²` at most `N`, and `m > c A² (H + 3)`.
Then `|Λ| ≥ 2^(-63600000 n³ H)`. -/
theorem three_log_baker_sharp_of_window {c N d e k m n H : ℕ} (hw : TwoLogWindow c N)
    (hc : 82 ≤ c) (hd : 0 < d) (he : 0 < e) (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H)
    (hmn : m < 2 ^ n) (hlevel : sharpLevel n H ≤ N)
    (hthr : c * sharpLevel n H ^ 2 * (H + 3) < m) :
    (1 / 2 : ℝ) ^ sharpExponent n H ≤
        |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  have hn1 : 1 ≤ n := bit_length_pos (by omega) hmn
  have hA := sharpLevel_pos hn1 (show 1 ≤ H by omega)
  have hthr' : 82 * sharpLevel n H ^ 2 * (H + 3) < m :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)) hthr
  exact three_log_baker_sharp_of_noSmallRelation hd he hdH heH hH hmn hthr'
    (fun hform => noSmallRelation_of_window hw (by omega) (by omega) hlevel hthr hform)

/-- **The sharp three-logarithm bound (Target A).** For `d, e ≤ 2^H`, `H ≥ 4`, `m < 2^n`,
level `20971520000 n³ H² ≤ 10^105` and `m > 82 (20971520000 n³ H²)² (H + 3)`:
`|m log 2 + log e - k log 3 - log d| ≥ 2^(-63600000 n³ H)`.
T15/T16 have exponent `42000000 n⁸ H³` and threshold `656 · 450⁸ n²⁴ H⁹`. -/
theorem three_log_baker_sharp {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hlevel : sharpLevel n H ≤ 10 ^ 105)
    (hthr : 82 * sharpLevel n H ^ 2 * (H + 3) < m) :
    (1 / 2 : ℝ) ^ sharpExponent n H ≤
        |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| :=
  three_log_baker_sharp_of_window twoLogWindow_sharp le_rfl hd he hdH heH hH hmn hlevel hthr

/-- The sharp bound in the large window: level at most `10^3500`, `m > 12000 A² (H + 3)`. -/
theorem three_log_baker_sharp_large {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hlevel : sharpLevel n H ≤ 10 ^ 3500)
    (hthr : 12000 * sharpLevel n H ^ 2 * (H + 3) < m) :
    (1 / 2 : ℝ) ^ sharpExponent n H ≤
        |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| :=
  three_log_baker_sharp_of_window twoLogWindow_large (by norm_num) hd he hdH heH hH hmn hlevel
    hthr

/-- The sharp bound at every height, with no window: `m > 4 A¹⁰ (H + 3)`. -/
theorem three_log_baker_sharp_all_heights {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : 4 * sharpLevel n H ^ 10 * (H + 3) < m) :
    (1 / 2 : ℝ) ^ sharpExponent n H ≤
        |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  have hn1 : 1 ≤ n := bit_length_pos (by omega) hmn
  have hA := sharpLevel_pos hn1 (show 1 ≤ H by omega)
  have hthr' : 82 * sharpLevel n H ^ 2 * (H + 3) < m :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (pow_two_le_pow_ten (by omega))) hthr
  exact three_log_baker_sharp_of_noSmallRelation hd he hdH heH hH hmn hthr'
    (fun hform => noSmallRelation_of_form_bounded (by omega) hthr hform)

/-- The threshold of the cap-free theorem: the best available non-degeneracy source at the
level `A = sharpLevel n H`. -/
def globalThreshold (n H : ℕ) : ℕ :=
  if sharpLevel n H ≤ 10 ^ 105 then 82 * sharpLevel n H ^ 2 * (H + 3)
  else if sharpLevel n H ≤ 10 ^ 3500 then 12000 * sharpLevel n H ^ 2 * (H + 3)
  else 4 * sharpLevel n H ^ 10 * (H + 3)

/-- Inside the sharp window the global threshold is `82 A² (H + 3)`. -/
theorem globalThreshold_of_sharp_window {n H : ℕ} (h : sharpLevel n H ≤ 10 ^ 105) :
    globalThreshold n H = 82 * sharpLevel n H ^ 2 * (H + 3) := by
  unfold globalThreshold
  split_ifs
  rfl

/-- The global threshold is never below the sharp one. -/
theorem globalThreshold_ge (n H : ℕ) :
    82 * sharpLevel n H ^ 2 * (H + 3) ≤ globalThreshold n H := by
  unfold globalThreshold
  split_ifs with h1 h2
  · exact le_rfl
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  · have h3 : 3 ≤ sharpLevel n H := by
      clear h2
      have h10 : 10 ^ 1 ≤ 10 ^ 105 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      omega
    exact Nat.mul_le_mul_right _ (pow_two_le_pow_ten h3)

/-- **Cap-free global unconditional three-logarithm theorem (Target B).** For all `n`, `H ≥ 4`,
`d, e ≤ 2^H`, `m < 2^n` with `m > globalThreshold n H` and every `k`:
`|m log 2 + log e - k log 3 - log d| ≥ 2^(-63600000 n³ H)`.
There is no upper bound on `n` or `H`: the threshold is `82 A² (H + 3)` for levels
`A ≤ 10^105`, `12000 A² (H + 3)` for `A ≤ 10^3500` and `4 A¹⁰ (H + 3)` beyond. -/
theorem three_log_baker_global_unconditional {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : globalThreshold n H < m) :
    (1 / 2 : ℝ) ^ sharpExponent n H ≤
        |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  unfold globalThreshold at hthr
  split_ifs at hthr with h1 h2
  · exact three_log_baker_sharp hd he hdH heH hH hmn h1 hthr
  · exact three_log_baker_sharp_large hd he hdH heH hH hmn h2 hthr
  · exact three_log_baker_sharp_all_heights hd he hdH heH hH hmn hthr

/-- The cap-free theorem in closed form: `n = ⌊log₂ m⌋ + 1`, `H = ⌈log₂ max(d, e)⌉ + 4`. -/
theorem three_log_baker_global_log {d e k m : ℕ} (hd : 0 < d) (he : 0 < e)
    (hthr : globalThreshold (Nat.log 2 m + 1) (Nat.clog 2 (max d e) + 4) < m) :
    (1 / 2 : ℝ) ^ sharpExponent (Nat.log 2 m + 1) (Nat.clog 2 (max d e) + 4) ≤
        |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  have h1 : max d e ≤ 2 ^ (Nat.clog 2 (max d e) + 4) :=
    (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact three_log_baker_global_unconditional hd he ((le_max_left _ _).trans h1)
    ((le_max_right _ _).trans h1) (by omega) (Nat.lt_pow_succ_log_self (by norm_num) m) hthr

/-- Above the global threshold the linear form never vanishes: `3^k d ≠ 2^m e`. -/
theorem collatz_ne_of_global_threshold {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : globalThreshold n H < m) : 3 ^ k * d ≠ 2 ^ m * e := by
  intro heq
  have h := three_log_baker_global_unconditional (k := k) hd he hdH heH hH hmn hthr
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have h2 : (k : ℝ) * Real.log 3 + Real.log d = m * Real.log 2 + Real.log e := by
    have h3 : ((3 ^ k * d : ℕ) : ℝ) = ((2 ^ m * e : ℕ) : ℝ) := by rw [heq]
    push_cast at h3
    have h4 := congrArg Real.log h3
    rwa [Real.log_mul (by positivity) hdR, Real.log_mul (by positivity) heR, Real.log_pow,
      Real.log_pow] at h4
  have h4 : (m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d = 0 := by linarith
  rw [h4, abs_zero] at h
  exact absurd h (not_le.mpr (by positivity))

/-- **S-unit gap form.** Above the global threshold, `3^k d` and `2^m e` differ by at least a
`2^(-63600000 n³ H)` fraction of the smaller one. -/
theorem three_log_sunit_gap_global {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : globalThreshold n H < m) :
    min ((3 : ℝ) ^ k * d) ((2 : ℝ) ^ m * e) ≤
      2 ^ sharpExponent n H * |(3 : ℝ) ^ k * d - (2 : ℝ) ^ m * e| := by
  have h := three_log_baker_global_unconditional (k := k) hd he hdH heH hH hmn hthr
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have ha : (0 : ℝ) < 3 ^ k * d := by positivity
  have hb : (0 : ℝ) < 2 ^ m * e := by positivity
  have hΛ : (m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d =
      Real.log (2 ^ m * e) - Real.log (3 ^ k * d) := by
    rw [Real.log_mul (by positivity) heR.ne', Real.log_mul (by positivity) hdR.ne',
      Real.log_pow, Real.log_pow]
    ring
  rw [hΛ] at h
  have h5 := gap_aux ha hb h
  have hpow : (2 : ℝ) ^ sharpExponent n H * (1 / 2) ^ sharpExponent n H = 1 := by
    rw [← mul_pow]; norm_num
  calc min ((3 : ℝ) ^ k * d) ((2 : ℝ) ^ m * e)
      = 2 ^ sharpExponent n H * (min ((3 : ℝ) ^ k * d) ((2 : ℝ) ^ m * e) *
          (1 / 2) ^ sharpExponent n H) := by rw [mul_left_comm, hpow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

set_option maxRecDepth 8000 in
/-- **Comparison with T14's two-sided Padé bound** `|Λ|⁷ ≥ 1 / (2^400 X⁶)`,
`X = max (3^k d) (2^m e)`: above the sharp threshold the bound `2^(-63600000 n³ H)` is
strictly stronger. -/
theorem three_log_sharp_beats_two_sided {d e k m n H : ℕ} (he : 0 < e) (hn : 1 ≤ n)
    (hH : 1 ≤ H) (hthr : 82 * sharpLevel n H ^ 2 * (H + 3) < m) :
    1 / (2 ^ 400 * ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ^ 6) <
        ((1 / 2 : ℝ) ^ sharpExponent n H) ^ 7 := by
  have h1 : sharpExponent n H * 7 ≤ 82 * sharpLevel n H ^ 2 * (H + 3) := by
    unfold sharpExponent sharpLevel
    calc 63600000 * n ^ 3 * H * 7 = 445200000 * n ^ 3 * H ^ 1 := by ring
      _ ≤ 82 * 20971520000 ^ 2 * n ^ 6 * H ^ 5 :=
        mono_le hn hH (by norm_num) (by norm_num) (by norm_num)
      _ = 82 * (20971520000 * n ^ 3 * H ^ 2) ^ 2 * H := by ring
      _ ≤ 82 * (20971520000 * n ^ 3 * H ^ 2) ^ 2 * (H + 3) := Nat.mul_le_mul_left _ (by omega)
  have hX : (2 : ℝ) ^ m ≤ ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) := by
    have h : 2 ^ m ≤ max (3 ^ k * d) (2 ^ m * e) :=
      (Nat.le_mul_of_pos_right _ he).trans (le_max_right _ _)
    calc (2 : ℝ) ^ m = ((2 ^ m : ℕ) : ℝ) := by norm_cast
      _ ≤ _ := Nat.cast_le.mpr h
  have h2 : (2 : ℝ) ^ (sharpExponent n H * 7) <
      2 ^ 400 * ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ^ 6 := by
    calc (2 : ℝ) ^ (sharpExponent n H * 7) < 2 ^ (400 + m * 6) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      _ = 2 ^ 400 * ((2 : ℝ) ^ m) ^ 6 := by rw [pow_add, pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hX 6) (by positivity)
  rw [← pow_mul, one_div_pow]
  exact one_div_lt_one_div_of_lt (by positivity) h2

private theorem log_gap_lower {a b : ℝ} (ha : 0 < a) (hab : a + 1 ≤ b) :
    1 / b ≤ Real.log b - Real.log a := by
  have hb : 0 < b := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h1
  have h2 : 1 / b ≤ 1 - a / b := by
    rw [div_le_iff₀ hb, sub_mul, div_mul_cancel₀ _ hb.ne']
    linarith
  linarith

/-- **Liouville bound, every `m`.** For all `m, k` and `d, e ≥ 1` with `3^k d ≠ 2^m e`:
`|m log 2 + log e - k log 3 - log d| ≥ 1 / max (3^k d) (2^m e)`. -/
theorem three_log_liouville_all {d e k m : ℕ} (hd : 0 < d) (he : 0 < e)
    (hne : 3 ^ k * d ≠ 2 ^ m * e) : 1 / ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ≤
        |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have ha : (0 : ℝ) < ((3 ^ k * d : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (pow_pos (by norm_num) k) hd)
  have hb : (0 : ℝ) < ((2 ^ m * e : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (pow_pos (by norm_num) m) he)
  have hΛ : (m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d =
      Real.log ((2 ^ m * e : ℕ) : ℝ) - Real.log ((3 ^ k * d : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity) heR.ne', Real.log_mul (by positivity) hdR.ne',
      Real.log_pow, Real.log_pow]
    ring
  rw [hΛ]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h1 : ((3 ^ k * d : ℕ) : ℝ) + 1 ≤ ((2 ^ m * e : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt h
    rw [max_eq_right h.le]
    exact (log_gap_lower ha h1).trans (le_abs_self _)
  · have h1 : ((2 ^ m * e : ℕ) : ℝ) + 1 ≤ ((3 ^ k * d : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt h
    rw [max_eq_left h.le, abs_sub_comm]
    exact (log_gap_lower hb h1).trans (le_abs_self _)

/-- **A bit-form bound for every `m`, no threshold.** For `d, e ≤ 2^H` and `3^k d ≠ 2^m e`:
`|Λ| ≥ 2^(-(m + H + 2))`. -/
theorem three_log_all_m_bits {d e k m H : ℕ} (hd : 0 < d) (he : 0 < e) (hdH : d ≤ 2 ^ H)
    (heH : e ≤ 2 ^ H) (hne : 3 ^ k * d ≠ 2 ^ m * e) :
    (1 / 2 : ℝ) ^ (m + H + 2) ≤
        |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  rcases lt_or_ge |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| 1
      with hsmall | hbig
  swap
  · exact (pow_le_one₀ (by norm_num) (by norm_num)).trans hbig
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hd2 : (d : ℝ) ≤ 2 ^ H := by exact_mod_cast hdH
  have he2 : (e : ℝ) ≤ 2 ^ H := by exact_mod_cast heH
  have hXpos : (0 : ℝ) < ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.mul_pos (pow_pos (by norm_num) k) hd)
      (le_max_left _ _))
  have hX : ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ≤ 2 ^ (m + H + 2) := by
    rw [Nat.cast_max]
    apply max_le
    · push_cast
      have h1 : Real.log ((3 : ℝ) ^ k * d) < Real.log ((2 : ℝ) ^ m * e) + 1 := by
        rw [Real.log_mul (by positivity) hdR.ne', Real.log_mul (by positivity) heR.ne',
          Real.log_pow, Real.log_pow]
        have := (abs_lt.mp hsmall).1
        linarith
      have h2 : (3 : ℝ) ^ k * d < (2 : ℝ) ^ m * e * Real.exp 1 := by
        have h := Real.exp_lt_exp.mpr h1
        rwa [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)] at h
      have h3 : Real.exp 1 ≤ 4 := by
        have := Real.exp_one_lt_d9
        linarith
      calc (3 : ℝ) ^ k * d ≤ (2 : ℝ) ^ m * e * Real.exp 1 := h2.le
        _ ≤ 2 ^ m * 2 ^ H * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left he2 (by positivity)) h3 (Real.exp_pos _).le
            (by positivity)
        _ = 2 ^ (m + H + 2) := by rw [pow_add, pow_add]; norm_num
    · push_cast
      calc (2 : ℝ) ^ m * e ≤ 2 ^ m * 2 ^ H := mul_le_mul_of_nonneg_left he2 (by positivity)
        _ = 2 ^ (m + H) := by rw [pow_add]
        _ ≤ 2 ^ (m + H + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine le_trans ?_ (three_log_liouville_all hd he hne)
  rw [one_div_pow]
  exact one_div_le_one_div_of_le hXpos hX

/-- **All-`m` global three-logarithm theorem (Target B).** For every `m`, `k`, and
`d, e ≥ 1` with `d, e ≤ 2^H`, `H ≥ 4`, `m < 2^n` and `3^k d ≠ 2^m e`, with no threshold:

* `|Λ| ≥ 2^(-63600000 n³ H)` if `m > globalThreshold n H`, and `|Λ| ≥ 2^(-(m + H + 2))`
  otherwise;
* `|Λ|⁷ ≥ 1 / (2^400 X⁶)` whenever `X = max (3^k d) (2^m e) > 2^400 max(d, e)⁷` (T14);
* `|Λ| ≥ 1 / X` always. -/
theorem three_log_all_m_global {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e) (hdH : d ≤ 2 ^ H)
    (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n) (hne : 3 ^ k * d ≠ 2 ^ m * e) :
    (1 / 2 : ℝ) ^ (if globalThreshold n H < m then sharpExponent n H else m + H + 2) ≤
        |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| ∧
      (2 ^ 400 * (max d e) ^ 7 < max (3 ^ k * d) (2 ^ m * e) →
        1 / (2 ^ 400 * ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ^ 6) ≤
            |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| ^ 7) ∧
      1 / ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ≤
          |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  refine ⟨?_, fun h => inhomogeneous_three_log_two_sided hd he hne h,
    three_log_liouville_all hd he hne⟩
  split_ifs with h
  · exact three_log_baker_global_unconditional hd he hdH heH hH hmn h
  · exact three_log_all_m_bits hd he hdH heH hne

/-- **One exponent for every `m`.** With no threshold and no cap:
`|Λ| ≥ 2^(-(63600000 n³ H + globalThreshold n H + H + 2))`. -/
theorem three_log_all_m_uniform {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e) (hdH : d ≤ 2 ^ H)
    (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n) (hne : 3 ^ k * d ≠ 2 ^ m * e) :
    (1 / 2 : ℝ) ^ (sharpExponent n H + globalThreshold n H + H + 2) ≤
        |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  refine le_trans ?_ (three_log_all_m_global hd he hdH heH hH hmn hne).1
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  split_ifs with h <;> omega

end Global

/-! ## Section 8: honest benchmarks -/

section Benchmarks

open private mono_le from Collatz.Theory.ThreeLogZeroEstimateAndBaker

/-- **First admissible bit length, `H = 4`.** The sharp threshold leaves room for an `m < 2^n`
only from `n = 128` on (T16: `295`, T15: `1740`), and the level at `n = 128` is inside the sharp
window. -/
theorem t17_first_bit_length :
    (∀ n < 128, 2 ^ n ≤ 82 * (20971520000 * n ^ 3 * 4 ^ 2) ^ 2 * (4 + 3) + 1) ∧
      82 * (20971520000 * 128 ^ 3 * 4 ^ 2) ^ 2 * (4 + 3) + 1 < 2 ^ 128 ∧
      20971520000 * 128 ^ 3 * 4 ^ 2 ≤ 10 ^ 105 := by
  decide +kernel

/-- **The bit-loss wall of the sharp bound.** Every admissible instance has `n ≥ 128`,
exponent `63600000 n³ H > 2^48` and `m > 2^127`: the bound is never better than
`|Λ| ≥ 2^(-2^48)`. -/
theorem t17_bit_loss_wall {m n H : ℕ} (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : 82 * sharpLevel n H ^ 2 * (H + 3) < m) :
    128 ≤ n ∧ 2 ^ 48 < sharpExponent n H ∧ 2 ^ 127 < m := by
  have hmono : ∀ n', n' ≤ n → 82 * (20971520000 * n' ^ 3 * 4 ^ 2) ^ 2 * (4 + 3) ≤
      82 * sharpLevel n H ^ 2 * (H + 3) := by
    intro n' hn'
    unfold sharpLevel
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn' 3))
        (Nat.pow_le_pow_left hH 2)) 2)) (by omega)
  have hn : 128 ≤ n := by
    by_contra hlt
    have h1 := t17_first_bit_length.1 n (by omega)
    have h2 := hmono n le_rfl
    omega
  refine ⟨hn, ?_, ?_⟩
  · unfold sharpExponent
    calc 2 ^ 48 < 63600000 * 128 ^ 3 * 4 := by norm_num
      _ ≤ 63600000 * n ^ 3 * H :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 3)) hH
  · calc 2 ^ 127 < 82 * (20971520000 * 128 ^ 3 * 4 ^ 2) ^ 2 * (4 + 3) := by norm_num
      _ ≤ 82 * sharpLevel n H ^ 2 * (H + 3) := hmono 128 hn
      _ < m := hthr

/-- **The gap to the Collatz floor.** For every admissible instance (`n ≥ 128`, `H ≥ 4`) and
every floor `2^F` with `F ≤ 2^48` (in particular `F = 71`), the sharp lower bound is below
`1 / 2^F`, hence below every cycle gap `m / 2^F` with `m ≥ 1`. -/
theorem t17_gap_to_floor {n H F m : ℕ} (hn : 128 ≤ n) (hH : 4 ≤ H) (hF : F ≤ 2 ^ 48)
    (hm : 1 ≤ m) : (1 / 2 : ℝ) ^ sharpExponent n H < (m : ℝ) / 2 ^ F := by
  have hE : F < sharpExponent n H := by
    unfold sharpExponent
    calc F ≤ 2 ^ 48 := hF
      _ < 63600000 * 128 ^ 3 * 4 := by norm_num
      _ ≤ 63600000 * n ^ 3 * H :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 3)) hH
  have h1 : (1 / 2 : ℝ) ^ sharpExponent n H < 1 / 2 ^ F := by
    rw [one_div_pow]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) hE)
  have h2 : (1 : ℝ) / 2 ^ F ≤ (m : ℝ) / 2 ^ F :=
    div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  exact lt_of_lt_of_le h1 h2

/-- **The exponents at `(n, H) = (295, 4)`,** T16's first admissible point:
`2^52 < E₁₇ < 2^53` against `E₁₅ > 2^96`, a factor above `10^13`. -/
theorem t17_exponent_vs_t15_at_295 :
    2 ^ 52 < sharpExponent 295 4 ∧ sharpExponent 295 4 < 2 ^ 53 ∧
      2 ^ 96 < 42000000 * 295 ^ 8 * 4 ^ 3 ∧
      10 ^ 13 * sharpExponent 295 4 < 42000000 * 295 ^ 8 * 4 ^ 3 := by
  unfold sharpExponent
  norm_num

/-- The sharp exponent is below T15's for all `n ≥ 2` and all `H`. -/
theorem sharpExponent_le_t15 {n H : ℕ} (hn : 2 ≤ n) :
    sharpExponent n H ≤ 42000000 * n ^ 8 * H ^ 3 := by
  unfold sharpExponent
  have h1 : 2 ^ 5 * n ^ 3 ≤ n ^ 8 := by
    calc 2 ^ 5 * n ^ 3 ≤ n ^ 5 * n ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 5)
      _ = n ^ 8 := by ring
  have h2 : H ≤ H ^ 3 := Nat.le_self_pow (by norm_num) H
  calc 63600000 * n ^ 3 * H ≤ (42000000 * 2 ^ 5) * n ^ 3 * H :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    _ = 42000000 * (2 ^ 5 * n ^ 3) * H := by ring
    _ ≤ 42000000 * n ^ 8 * H ^ 3 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2

/-- The sharp threshold and level are below T16's for all `n, H ≥ 1`. -/
theorem sharp_threshold_le_t16 {n H : ℕ} (hn : 1 ≤ n) (hH : 1 ≤ H) :
    82 * sharpLevel n H ^ 2 * (H + 3) ≤ 656 * 450 ^ 8 * n ^ 24 * H ^ 9 ∧
      sharpLevel n H ≤ 2 * (450 * n ^ 3 * H) ^ 4 := by
  unfold sharpLevel
  constructor
  · calc 82 * (20971520000 * n ^ 3 * H ^ 2) ^ 2 * (H + 3)
        ≤ 82 * (20971520000 * n ^ 3 * H ^ 2) ^ 2 * (4 * H) := Nat.mul_le_mul_left _ (by omega)
      _ = 328 * 20971520000 ^ 2 * n ^ 6 * H ^ 5 := by ring
      _ ≤ 656 * 450 ^ 8 * n ^ 24 * H ^ 9 :=
        mono_le hn hH (by norm_num) (by norm_num) (by norm_num)
  · calc 20971520000 * n ^ 3 * H ^ 2 ≤ 2 * 450 ^ 4 * n ^ 12 * H ^ 4 :=
        mono_le hn hH (by norm_num) (by norm_num) (by norm_num)
      _ = 2 * (450 * n ^ 3 * H) ^ 4 := by ring

/-- **T17 on T16's hypotheses.** Every instance of T16's `three_log_baker_window_sharp`
(level `2 (450 n³ H)⁴ ≤ 10^105`, `m > 656 · 450⁸ n²⁴ H⁹`) satisfies the sharp bound: the
exponent `42000000 n⁸ H³` becomes `63600000 n³ H` on the same range. -/
theorem three_log_baker_sharp_of_t16_hypotheses {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hlevel : 2 * (450 * n ^ 3 * H) ^ 4 ≤ 10 ^ 105)
    (hthr : 656 * 450 ^ 8 * n ^ 24 * H ^ 9 < m) :
    (1 / 2 : ℝ) ^ sharpExponent n H ≤
        |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp only [pow_zero, Nat.lt_one_iff] at hmn
      omega
    · exact h
  obtain ⟨h1, h2⟩ := sharp_threshold_le_t16 hn1 (show 1 ≤ H by omega)
  exact three_log_baker_sharp hd he hdH heH hH hmn (h2.trans hlevel) (lt_of_le_of_lt h1 hthr)

end Benchmarks

end Collatz.Theory.SharperThreeLogBaker

/-! ## Axiom audit: every public theorem depends only on `propext`, `Classical.choice`,
`Quot.sound`. -/

#print axioms Collatz.Theory.SharperThreeLogBaker.schwarzExponentFib_closed
#print axioms Collatz.Theory.SharperThreeLogBaker.card_le_of_rows_mem_span
#print axioms Collatz.Theory.SharperThreeLogBaker.det_spanned_modes_le
#print axioms Collatz.Theory.SharperThreeLogBaker.det_spanned_mode_sums_le
#print axioms Collatz.Theory.SharperThreeLogBaker.det_spanned_series_add_error_le
#print axioms Collatz.Theory.SharperThreeLogBaker.fiber_mode_mem_span
#print axioms Collatz.Theory.SharperThreeLogBaker.det_exp_polynomial_fibered_add_error_le
#print axioms Collatz.Theory.SharperThreeLogBaker.collatz_det_liouville
#print axioms Collatz.Theory.SharperThreeLogBaker.threeLog_minor_grid
#print axioms Collatz.Theory.SharperThreeLogBaker.sum_grid_fst
#print axioms Collatz.Theory.SharperThreeLogBaker.sum_grid_snd
#print axioms Collatz.Theory.SharperThreeLogBaker.sum_grid_thd
#print axioms Collatz.Theory.SharperThreeLogBaker.sum_range_abs_centered
#print axioms Collatz.Theory.SharperThreeLogBaker.sum_grid_centered
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_collatz_fibered_of_det
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_collatz_fibered_of_zero_estimate
#print axioms Collatz.Theory.SharperThreeLogBaker.mem_abox
#print axioms Collatz.Theory.SharperThreeLogBaker.card_abox
#print axioms Collatz.Theory.SharperThreeLogBaker.card_adbox
#print axioms Collatz.Theory.SharperThreeLogBaker.abox_subset_box
#print axioms Collatz.Theory.SharperThreeLogBaker.adbox_subset_dbox
#print axioms Collatz.Theory.SharperThreeLogBaker.line_card_le_abox
#print axioms Collatz.Theory.SharperThreeLogBaker.zero_estimate_box
#print axioms Collatz.Theory.SharperThreeLogBaker.threeLogZeroEstimate_collatz_box
#print axioms Collatz.Theory.SharperThreeLogBaker.line_card_le_of_level
#print axioms Collatz.Theory.SharperThreeLogBaker.line_card_le_abox_of_level
#print axioms Collatz.Theory.SharperThreeLogBaker.two_mul_choose_two
#print axioms Collatz.Theory.SharperThreeLogBaker.schwarzExponentFib_balanced
#print axioms Collatz.Theory.SharperThreeLogBaker.exp_abs_log_div_le
#print axioms Collatz.Theory.SharperThreeLogBaker.fibered_budget
#print axioms Collatz.Theory.SharperThreeLogBaker.theta_short_box
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_baker_fibered_engine
#print axioms Collatz.Theory.SharperThreeLogBaker.sharpLevel_pos
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_baker_sharp_of_noSmallRelation
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_baker_sharp_of_window
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_baker_sharp
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_baker_sharp_large
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_baker_sharp_all_heights
#print axioms Collatz.Theory.SharperThreeLogBaker.globalThreshold_of_sharp_window
#print axioms Collatz.Theory.SharperThreeLogBaker.globalThreshold_ge
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_baker_global_unconditional
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_baker_global_log
#print axioms Collatz.Theory.SharperThreeLogBaker.collatz_ne_of_global_threshold
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_sunit_gap_global
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_sharp_beats_two_sided
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_liouville_all
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_all_m_bits
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_all_m_global
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_all_m_uniform
#print axioms Collatz.Theory.SharperThreeLogBaker.t17_first_bit_length
#print axioms Collatz.Theory.SharperThreeLogBaker.t17_bit_loss_wall
#print axioms Collatz.Theory.SharperThreeLogBaker.t17_gap_to_floor
#print axioms Collatz.Theory.SharperThreeLogBaker.t17_exponent_vs_t15_at_295
#print axioms Collatz.Theory.SharperThreeLogBaker.sharpExponent_le_t15
#print axioms Collatz.Theory.SharperThreeLogBaker.sharp_threshold_le_t16
#print axioms Collatz.Theory.SharperThreeLogBaker.three_log_baker_sharp_of_t16_hypotheses
