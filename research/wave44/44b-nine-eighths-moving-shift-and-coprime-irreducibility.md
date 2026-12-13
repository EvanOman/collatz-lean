# Wave 44B — Exact `9/8` Moving-Shift `{∞, 2, 3}` Valuations, `K_{8/9} ∩ ℤ = {0, 1, 8, 9}` Tail Reduction, & Coprime Binomial Irreducibility

`Collatz.Conjecture` remains **open**. Every theorem in `Collatz/Wave44/NineEighthsMovingShiftAndCoprimeIrreducibility.lean` is kernel-verified in Lean `v4.36.0` + Mathlib4 `v4.36.0` with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms**, and **zero warnings** (all 25 public theorems/lemmas strictly `⊆ [propext, Classical.choice, Quot.sound]`).

---

## Summary of the Three Pillars

### Pillar 1 — Exact `9/8` Uniform Moving-Shift Mismatch-Block `{∞, 2, 3}` Valuations & Conditional Subspace-Theorem `R(T) / log T → ∞` Reduction

For any positive integral `9/8` orbit `8 u_{n+1} = 9 u_n + b_n` (`b_n ∈ {0, 1}`, `u_0 ≥ 1`) and any `0 ≤ i < j < T` (`L = T - j`, mismatch digit `ε_r = b_{j+r} - b_{i+r} ∈ {-1, 0, 1}`):

1. **Exact Subtracted Moving-Shift Recurrence (`nine_eighths_moving_shift_recurrence`):**
   - In `ℚ`:
     `9 (u_j - u_i) + ∑_{r < L} (b_{j+r} - b_{i+r}) (8/9)^r = 9 (8/9)^L (u_T - u_{i+L})`.
   - In cleared `ℤ`:
     `9^{L+1} (u_j - u_i) + ∑_{r < L} (b_{j+r} - b_{i+r}) 8^r 9^{L-r} = 9 · 8^L (u_T - u_{i+L})`.
   - Accompanying orbit growth (`nine_eighths_orbit_growth_and_strictMono`): `u` is strictly increasing with `u_n + 1 ≤ (9/8)^n (u_0 + 1)`.

2. **Exact Three-Place `{∞, 2, 3}` Bounds for Any Nonzero Mismatch Block `x_k = ∑_{r=s_k}^{t_k} ε_r (8/9)^r` (`s_k ≤ t_k < L`, `ε_{s_k} ≠ 0`, `ε_{t_k} ≠ 0`):**
   - **Archimedean (`mismatchBlock_archimedean_bound`, `mismatchBlock_alternating_two_sided_bound`):**
     `|x_k| ≤ 9 (8/9)^{s_k}` unconditionally, and for every alternating-sign cluster (`IsAlternatingSignCluster`), the exact two-sided bound `(1/9)(8/9)^{s_k} ≤ |x_k| ≤ (8/9)^{s_k}`.
   - **Exact `2`-adic valuation (`mismatchBlock_exact_two_adic_valuation`):**
     `2^{3 s_k} ∣ clearedBlockZ`, `¬ 2^{3 s_k + 1} ∣ clearedBlockZ`, `multiplicity 2 (9^L x_k).num.natAbs = 3 s_k`, `padicValRat 2 x_k = 3 s_k`, and `|x_k|_2 = 8^{-s_k}`.
   - **Exact `3`-adic valuation (`mismatchBlock_exact_three_adic_valuation`):**
     `3^{2(L - t_k)} ∣ clearedBlockZ`, `¬ 3^{2(L - t_k) + 1} ∣ clearedBlockZ`, `multiplicity 3 (9^L x_k).num.natAbs = 2(L - t_k)`, `padicValRat 3 x_k = -2 t_k`, and `|x_k|_3 = 9^{t_k}`.

3. **Exact `{∞, 2, 3}` Adelic Product & Height Bound (`moving_shift_adelic_product_and_height_bound`):**
   Across any `d` pairwise disjoint nonzero-endpoint mismatch blocks `[s_k, t_k] ⊆ [0, L)` covering all mismatches outside total matching length `G = L - ∑_{k < d} (t_k - s_k + 1)`, with coordinate `0` evaluated via `X = 9(u_j - u_i)` at `{∞, 3}` and `X + ∑_k x_k = 9(8/9)^L (u_T - u_{i+L})` at `{2}`:
   - Every `8^{s_k}` cancels identically against `|x_k|_2 = 8^{-s_k}`, and `(9/8)^j · 8^{-L} = (9/8)^T · 9^{-L}` combines with `∏_k 9^{t_k - s_k + 1} = 9^{L - G}` to yield the exact bound:
     `movingShiftAdelicProduct ≤ (u_0 + 1) · (9/8)^T · 9^{-G}`.
   - Every coordinate of the cleared integer vector `(9^{L+1}(u_j - u_i), clearedBlockZ_k)` has absolute value `≤ 18 (u_0 + 1) 9^T`.

4. **Conditional Subspace-Theorem `R(T) / log T → ∞` Reduction (`padicSubspaceProduct_implies_gap_consequence`, `padic_subspace_implies_runCount_div_log_tendsto_top`):**
   - Takes explicit zero-axiom `Prop` hypotheses (`PadicSubspaceProductLowerBound` and `PadicSubspaceConsequence`, proving the former implies the latter via the exact adelic product bound).
   - Via a dyadic-interval `[2^k, 2^{k+1})` pigeonhole argument at shift `(i, j) = (2^k, 2^k + 1)` (where `G ≥ T'/2 - (d_max + 1)` while `log(9/8)/log 9 < 1/4`), proves unconditionally that `PadicSubspaceConsequence b` implies `(runCount b T : ℝ) / Real.log T → +∞`, excluding every `O(log T)`-run binary word.

---

### Pillar 2 — Complete `K_{8/9} ∩ ℤ = {0, 1, 8, 9}` Tail-Reduction Equivalence

Building on Wave 37A's `cantorEightNinths` (`ℤ_[2]`) and Wave 42A's `realizesPairedCollatz_iff_realizesNineEighths`:

- **`mem_cantorEightNinths_iff_hasSum`:** Exact equivalence between `cantorEightNinths` and `{z : ℤ_[2] | ∃ b : ℕ → Bool, HasSum (fun n => if b n then (8/9)^n else 0) z}`.
- **`cantor_eight_ninths_trivial_integer_witnesses`:** Explicit `HasSum` certificates for all four trivial integers `{0, 1, 8, 9} ⊆ K_{8/9} ∩ ℤ` (`all false`, `n == 0`, `!(n == 0)` summing to `8`, and `all true` summing to `9`).
- **`cantor_eight_ninths_complementation` & `cantor_eight_ninths_int_tail_shift`:** Public `z ↦ 9 - z` bit-complementation (`b ↦ !b`) and exact integer tail-shift `z' = 9 (z - b_0) / 8` with `8 ∣ z - b_0` and shifted witness `n ↦ b (n + 1)`.
- **`cantor_eight_ninths_nontrivial_int_iff_nine_eighths_and_paired_collatz`:** Full equivalence:
  `(∃ z ∈ K_{8/9} ∩ ℤ \ {0, 1, 8, 9}) ↔ (∃ b, RealizesNineEighths b) ↔ (∃ b, RealizesPairedCollatz b)` (anchored directly to frozen `Collatz.iter`), together with the negated characterization `K_{8/9} ∩ ℤ = {0, 1, 8, 9} ↔ ∀ b, ¬ RealizesPairedCollatz b`.

---

### Pillar 3 — Unconditional Coprime Binomial Irreducibility `c_K Y^m - 1 ∈ ℚ[Y]` & Sparse-Box Support Non-Annihilation

1. **Elementary Irreducibility Over `ℚ` (`coprime_binomial_irreducible`, `coprime_signature_binomial_irreducible`):**
   - For any `m ≥ 1` and integers `A, B : ℤ` with `Nat.Coprime m (Nat.gcd A.natAbs B.natAbs)`, `C (2^A 3^B) * X^m - 1 ∈ ℚ[X]` is unconditionally irreducible over `ℚ`.
   - Proof requires zero Galois theory: if monic `f₁ · g₁ = X^m - c⁻¹` with `1 ≤ h = deg f₁ < m`, complex splitting gives `|f₁(0)|^m = (c⁻¹)^h = 2^{-A h} 3^{-B h}` in `ℚ`, so taking `padicValRat 2` and `padicValRat 3` forces `m ∣ A h` and `m ∣ B h`, hence `m ∣ gcd(|A|, |B|) · h`, hence `m ∣ h`, contradicting `1 ≤ h < m`.
   - For any coprime Collatz signature `Nat.Coprime K S`, `C (2^S 3^{-K}) * X^m - 1` is irreducible over `ℚ` for **every** `m ≥ 1`.

2. **Exact Non-Annihilation Under `B`-Span `< K` (`b_span_no_lattice_collision`, `b_span_support_non_annihilation_domain`, `coprime_binomial_isCoprime_of_span_lt`, `coprime_binomial_isCoprime_mv_specialization`):**
   - Any support `S` with `|B(u) - B(v)| < K` admits no nonzero lattice difference `q · w` with `|w_B| ≥ K` (in particular `(S_sig, -K)`).
   - Over any integral domain `R` with `[Algebra ℚ R]`, `C c * X^m - 1` cannot divide any nonzero `G ∈ R[X]` whose support span is `< m`.
   - Over `ℚ`, combining irreducibility and non-divisibility yields **`IsCoprime F_K G`** both univariately and for every nonvanishing specialization `G_y ∈ ℚ[Y_1]` of a multivariate `G ∈ ℚ[Y_1, …, Y_d]` with `Y_1`-span `< m`.

3. **Zero-Axiom Coprime `redDenom` Reductions (`coprime_sparse_lag_redDenom_reduction`, `coprime_unequal_power_redDenom_reduction`):**
   - Unites Wave 43B's `sparse_lag_exact_identity` / `sparse_lag_unconditional_nonvanishing` and `unequal_power_telescoping_identity` / `unequal_power_internal_boundary_nonzero` with `coprime_signature_binomial_irreducible` to discharge both irreducibility and nonvanishing automatically, deducing `(cycD 3 a : ℝ)^{1 - ε} ≤ (redDenom 3 a : ℝ)` under explicit zero-axiom Grieve–Wang gcd hypotheses (`GrieveWangSparseLagBound` / `GrieveWangUnequalPowerBound`).

---

## Independent Verification (`scripts/wave44_44b.py`)

Running `python3 scripts/wave44_44b.py` exits with code `0` and verifies:
- **Pillar 1:** 1,024 length-10 binary words, 17,408 mismatch blocks (exact `{∞, 2, 3}` valuations), 510 alternating-sign clusters (two-sided bounds), and 14,336 full moving-shift adelic product + cleared integer height checks.
- **Pillar 2:** 20 `2`-adic depths (`mod 8^20`) for `{0, 1, 8, 9}`, exclusion of `{2..7}`, and exact complementation + tail-shift transitions along `u = (63, 71, 80, 90)`.
- **Pillar 3:** 2,873 coprime irreducible `(m, A, B)` triples, 595 reducible control triples (`gcd > 1`), and 17 coprime ceiling-signature `B`-span `< K` non-collision boxes.
