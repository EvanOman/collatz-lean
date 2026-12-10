# Theory Track T18: Sharper 3D Zero Estimate (`n³ H → n² H`) and Feldman Binomial Normalization

- **Lean module:** [`Collatz/Theory/SharperZeroEstimateAndFeldman.lean`](../../Collatz/Theory/SharperZeroEstimateAndFeldman.lean) (`99` public `theorem`/`lemma` declarations, `23` public definitions, `34` private declarations, `6,891` lines; imports only `Collatz.Theory.SharperThreeLogBaker` and `Mathlib.RingTheory.Ideal.KrullsHeightTheorem`, no monolithic `import Mathlib`).
- **Certificate script:** [`scripts/theory_t18.py`](../../scripts/theory_t18.py) (pure standard library, exact `int`/`Fraction` arithmetic; `48` checks, all passing, in `0.29 s` and `12.8 MB`).
- **Verification:** `lake env lean Collatz/Theory/SharperZeroEstimateAndFeldman.lean` under `MemoryMax=12G` exits `0` with `0` errors and `0` warnings in `53.49 s` (peak RSS `8,114,848 kB` = `7.74 GiB`). Zero `sorry`, `admit`, `native_decide`, or custom axioms; the kernel bit-length certificate uses `decide +kernel`. All `99` EOF `#print axioms` lines are strictly subsets of `[propext, Classical.choice, Quot.sound]`.
- **Frozen statement:** `sha256sum Collatz/Statement.lean = 9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f` (unchanged). Only the three T18 files were created; `lake build` was never run.
- **Theorem count:** `Collatz/Theory/` goes from `1,027` to `1,126` public `theorem`/`lemma` declarations.
- **Not registered:** track rules forbid editing `Collatz.lean`, so the module is not yet imported there until a maintainer adds `import Collatz.Theory.SharperZeroEstimateAndFeldman`.

Throughout, `Λ = m log 2 + log e − k log 3 − log d` with `m < 2^n`, `1 ≤ d, e ≤ 2^H`, `H ≥ 4`, and unrestricted `k : ℕ`. This track directly answers Open PR Target #5 in `docs/STATUS.md`, collapsing the unconditional three-logarithm Baker exponent from T17's `E₁₇(n, H) = 63,600,000 n³ H` down to **`E₁₈(n, H) = 1,980,000 n² H`**.

---

## 0. Headline Numbers (T15 → T16 → T17 → T18)

| Quantity | T15 | T16 | T17 | **T18** |
| --- | --- | --- | --- | --- |
| Exponent `E(n, H)` in `\|Λ\| ≥ 2^(−E)` | `42,000,000 n⁸ H³` | `42,000,000 n⁸ H³` | `63,600,000 n³ H` | **`1,980,000 n² H`** |
| Degree in `(n, H)` | `(8, 3)` | `(8, 3)` | `(3, 1)` | **`(2, 1)`** |
| Level `A(n, H)` | `2 (450 n³ H)⁴` | `2 (450 n³ H)⁴` | `20,971,520,000 n³ H²` | **`7,728,400 n H²`** |
| Threshold on `m` (sharp window) | `8192 · 450⁴⁰ n¹²⁰ H⁴¹` | `656 · 450⁸ n²⁴ H⁹` | `82 A₁₇² (H + 3)` | **`82 A₁₈² (H + 3)`** |
| Threshold degree in `(n, H)` | `(120, 41)` | `(24, 9)` | `(6, 5)` | **`(2, 5)`** |
| First admissible `n` for `H = 4` | `1740` | `295` | `128` | **`76`** |
| `log₂ E` at `(n, H) = (295, 4)` | `96.96` | `96.96` | `52.53` | **`39.32`** |
| `log₂ E` at `(n, H) = (128, 4)` | — | — | `48.92` | **`36.91`** |
| `log₂ E` at its own first admissible point (`H = 4`) | — | `96.96` | `48.92` | **`35.41`** |
| Upper cap on the level | none | `10^105` or `10^3500` | none | **none** (`three_log_baker_t18_global_unconditional`) |

Exact benchmark comparisons (proved in `t18_exponent_vs_t17_benchmarks` and verified in `scripts/theory_t18.py`):

- **Universal dominance over T17:** For every `n, H ≥ 1`, `E₁₈(n, H) < E₁₇(n, H)` by a factor `32.12 · n` (`sharpExponentT18_lt_t17`), and `sharpLevelT18 n H < sharpLevel n H` by a factor `2713.5 · n²` (`sharpLevelT18_lt_t17`). On T17's exact sharp-window hypotheses, `three_log_baker_t18_beats_t17` delivers both `|Λ| ≥ 2^(−E₁₈)` and `2^(−E₁₇) < 2^(−E₁₈)`.
- At `(n, H) = (128, 4)` (T17's first admissible point):
  `E₁₈(128, 4) = 129,761,280,000 ≈ 2^36.91` vs. `E₁₇(128, 4) = 533,515,468,800,000 ≈ 2^48.92` — a **`4,111×`** reduction (`2^12.01`).
- At `(n, H) = (295, 4)` (T16's first admissible point):
  `E₁₈(295, 4) = 689,238,000,000 ≈ 2^39.32` vs. `E₁₇(295, 4) = 6,531,052,200,000,000 ≈ 2^52.53` (**`9,475×`** smaller than T17) and **`2.236 × 10¹⁷×`** (`2^57.63`) smaller than `E₁₅(295, 4) ≈ 2^96.96`.
- At T18's own first admissible point `(n, H) = (76, 4)` (`t18_first_bit_length`, proved via `decide +kernel`):
  `E₁₈(76, 4) = 45,745,920,000 ≈ 2^35.41`, threshold `50,694,194,403,589,488,640,000 ≈ 2^75.42`, and `sharpLevelT18(76, 4) = 9,397,734,400 ≪ 10^105`.
- **Honest gap to the `2^71` Collatz verification floor (`t18_bit_loss_wall`, `t18_gap_to_floor`):**
  Even at its best admissible point `(76, 4)`, T18 gives `|Λ| ≥ 2^(−2^35.41)`. Every admissible T18 instance satisfies `n ≥ 76` (for `H = 4`), `m > 2^62`, and `E₁₈(n, H) > 2^35`, while `E₁₈(n, H) ≥ 1,980,000 > 71` for *all* `n, H ≥ 1`. At `F = 71`, the exponent `E₁₈(76, 4)` exceeds `71` by a factor of `644,308,732 ≈ 2^29.26`. `t18_gap_to_floor` formally proves `(1/2)^(E₁₈ n H) < (1/2)^F` for every `F ≤ 2^35` (including `F = 71`). **This track does not change any circuit count or cycle exclusion.**

First admissible bit lengths across heights (`scripts/theory_t18.py` §E):

| `H` | `4` | `8` | `16` | `64` | `256` |
| --- | --- | --- | --- | --- | --- |
| T17 first `n` (`log₂ E₁₇`) | `128` (`48.92`) | `133` (`50.08`) | `138` (`51.24`) | `149` (`53.58`) | `159` (`55.86`) |
| **T18 first `n` (`log₂ E₁₈`)** | **`76` (`35.41`)** | **`81` (`36.59`)** | **`86` (`37.76`)** | **`96` (`40.08`)** | **`106` (`42.37`)** |

For `H = 4`, the sharp window `sharpLevelT18 n 4 ≤ 10^105` covers every `n ≤ 8.08 × 10⁹⁵` (up from `1.4 × 10³¹` in T17).

---

## 1. Architecture and Main Theorems

### Pillar 1A: Reusable Feldman Binomial Basis API (Section 1, `20` public theorems)

We formalize the shifted binomial polynomials over `ℚ` and `ℝ`:

`feldmanPoly k = (k! )⁻¹ · ∏_{j=1}^k (X + j) ∈ ℚ[X]`, `feldmanEval k z = (∏_{j=1}^k (z + j)) / k!`.

| Theorem | Statement |
| --- | --- |
| `feldmanPoly_natDegree`, `feldmanPoly_leadingCoeff`, `feldmanPoly_coeff_nonneg` | `deg Δ(z; k) = k`, leading coefficient `1 / k!`, and every coefficient `c_{k,j} ≥ 0` |
| `feldman_eval_nat_eq_choose` | For `n : ℕ`, `Δ(n; k) = Nat.choose (n + k) k` |
| `feldman_eval_int_mem_int` | For every `z : ℤ`, `∃ m : ℤ, Δ(z; k) = m` (integrality on all of `ℤ`) |
| `feldman_eval_abs_le`, `feldman_eval_int_abs_le_two_pow` | `\|Δ(z; k)\| ≤ (\|z\| + k)^k / k!` for all `z : ℝ`, and `\|Δ(z; k)\| ≤ 2^(\|z\| + k)` for `z : ℤ` |
| `feldman_majorant_bound` | `Δ(R; k) ≤ (2 (R + K) / K)^k · e^K` for `k ≤ K`, `R ≥ 0` (the Stirling-normalized majorant that eliminates T17's `p` penalty!) |
| `feldman_chu_vandermonde` | Exact shift identity `Δ(z + w; k) = ∑_{j=0}^k Δ(z; k − j) · (∏_{i=0}^{j-1} (w + i)) / j!` |
| `feldman_lcm_clear_den` | For all `k, r : ℕ` and `z : ℤ`, `(lcm(1..k))^r · (1/r!) (d^r/dz^r Δ)(z; k) ∈ ℤ` (exact Hasse-derivative clearing!) |
| `feldman_lcm_clear_den_three_pow` | Same clearing with an integer multiplier `M ≤ 3^(k r)`, wired directly to T8's `lcm_range_le_three_pow` |
| `feldman_lcm_clear_den_285` | Same clearing with `M ≤ (57/20)^(k r) = 2.85^(k r)` (`k ≥ 100`), wired directly to T11's `lcm_range_le_285_pow` |
| `feldman_cauchy_derivative_bound` | Exact size bound `\|(1/r!) Δ^(r)(z; k)\| ≤ (k choose r) · (\|z\| + k)^(k − r) / (k − r)!` |

**Why Feldman normalization slashes the leading constant:**
In T17, replacing monomials `u^a v^b` bounded `Rad₁^a Rad₂^b` with `Rad₁ ~ 8 m R₁`, paying `log₂(Rad₁ Rad₂) ≈ 2n + p` bits per unit degree, where `p = ⌊(2n + 2)/3⌋` absorbed the extra factor `64 (R₁ + R₃)(R₂ + 1)` and inflated the radii cost to `44.5%` of the budget. With Feldman polynomials `Δ(u; a) Δ(v; b)` and `feldman_majorant_bound`, the `1 / a!` and `1 / b!` denominators divide `Rad₁` and `Rad₂` by `K` directly! Whenever

`30 · 64 · (R₁ + 2 (R₃ / 3) + 1) · (R₂ + 2) ≤ 4 K²`,

the factor `(R₁ + 2 (R₃ / 3))(R₂ + 1)` **cancels completely** against `K²`, collapsing the radii charge from `(2n + p)(K − 1)` down to **`(2n + 2)(K − 1)`** (a `33%` cut in the per-degree radii term and elimination of the asymptotic `p`-penalty!). Moreover, since `feldmanPoly_coeff_nonneg` gives `c_{k, j} ≥ 0`, the absolute-value majorant series `∑ |c_{a,j₁}| R₁^{j₁}` equals `feldmanEval a R₁` *exactly* with zero loss!

### Pillar 1B: 3D Tri-Homogeneous Bézout Zero Estimate on `ℙ¹ × ℙ¹ × ℙ¹` (Section 2, `49` public theorems)

T17's §2.1 identified why bivariate eliminants on `(u, v)` were stuck at `E ~ n³ H`: eliminating `Y` between `P(u, v, Y)` and a shifted copy produced a planar curve of degree `O(L K)`, forcing `L · K · Θ < ν² ν₂` with `Θ ~ ν √ν₂`, which locked `K ~ n² H` and `E ~ K h₀ ~ n³ H`.

T18 bypasses bivariate eliminants completely by proving a **genuine 3D Philippon–Nesterenko–Bézout zero estimate** directly in the tri-graded coordinate ring `TriS = MvPolynomial (Fin 6) ℚ` of `ℙ¹ × ℙ¹ × ℙ¹` (with homogeneous coordinates `(X₀:X₁, Y₀:Y₁, Z₀:Z₁)` for `(u, v, Y)`), using Mathlib's `KrullsHeightTheorem` and **exact finite-difference Hilbert-dimension telescoping**:

1. **Tri-graded algebra & quotient dimension (`qDim`):**
   We define `IsTriHomog (d₁, d₂, d₃) F`, `IsTriHomogIdeal I`, and `qDim I d = Module.finrank ℚ (triSub d ⧸ (I ∩ triSub d))`, proving `finrank_triSub : finrank (triSub (d₁, d₂, d₃)) = (d₁ + 1)(d₂ + 1)(d₃ + 1)`, `qDim_sup_singleton_prime`, `minimalPrime_isTriHomog`, and `sum_qDim_le_of_incomparable` (for pairwise-incomparable tri-homogeneous ideals `Iᵢ` containing `J`, `∑ qDim Iᵢ d ≤ qDim J d` when the Chinese-remainder-style intersection satisfies a non-containment condition — here via prime ideals and Krull's principal ideal theorem!).
2. **Exact 3D Bézout slope (`qDim_span_pair_le`, `bezout_tri_good`, `bezout_tri_hit`):**
   For an irreducible tri-homogeneous polynomial `P` of tridegree `(a, b, c)` and any tri-homogeneous `Q` of tridegree `(D₁, D₂, D₃)` with `Q ∉ (P)`, the exact sequence `0 → TriS / (P) → TriS / (P) → TriS / (P, Q) → 0` yields the exact closed-form second difference:
   `qDim (P, Q) (c₀ + (M + 1) D) − qDim (P, Q) (c₀ + M D) ≤ 2 (a D₂ D₃ + b D₁ D₃ + c D₁ D₂)`.
   Summing over all irreducible factors `P_k` of `F` of total tridegree `(D₁, D₂, D₃)` gives the exact 3D Bézout bound **`≤ 6 D₁ D₂ D₃`** on the number of minimal primes of height `2` (`bezout_tri_hit`) and on the total number of isolated rational points (`bezout_tri_good`, via `three_le_height_ptIdeal` and `card_le_qDim`)!
3. **Shift-invariance obstruction for surfaces and curves (`surface_shift_invariant_collinear`, `no_shift_invariant_curve`, `exp_poly_vanish_nat`):**
   Under the group action `triShift (σ₁, σ₂, λ)` of `𝔾_a × 𝔾_a × 𝔾_m`, an irreducible surface `V(P)` stabilized by two shifts with `0 < λ, λ' ≠ 1` must have collinear additive shifts `σ₁' σ₂ = σ₂' σ₁` (so its orbit lies in a single affine plane, bounded by `line_card_uv_le_of_level` from `NoSmallRelation k m A`!). And an irreducible curve `V(𝔮)` (`𝔮 ⊇ (P, Q)`) cannot be stabilized by *any* shift with `(σ₁, σ₂) ≠ (0, 0)` and `0 < λ ≠ 1` (`no_shift_invariant_curve`, proved via exponential-polynomial non-vanishing `exp_poly_vanish_nat`).
4. **3-Sumset zero estimate (`zero_estimate_3d_sharp`, `threeLogZeroEstimate_collatz_3d`):**
   Splitting `[0, R₁] × [0, R₂] × [0, R₃]` into a 3-fold sumset `S₁ + S₂ + S₃` with box sizes `(λ₁, λ₂, λ₃)`, `(μ₁, μ₂, μ₃)`, `(ν₁, ν₂, ν₃)`:
   - **(Z1 — No 2D surface stabilizer):** `((K₁ − 1) + (K₂ − 1) + (L − 1)) · (B · λ_max) < λ₁ λ₂ λ₃` (with `4 λ_max² < B (A + 1)`),
   - **(Z2 — No 1D curve stabilizer):** `6 (K₁ − 1)(K₂ − 1)(L − 1) < min(K₁ − 1, K₂ − 1, L − 1) · (μ₁ μ₂ μ₃)`,
   - **(Z3 — 0D Bézout bound):** `6 (K₁ − 1)(K₂ − 1)(L − 1) < ν₁ ν₂ ν₃`.

   **Key degree collapse:** In `(Z3)`, `6 K² L < ν₁ ν₂ ν₃` gives `K ~ n H` (with `L = 4 n`, `ν₁ ~ n H`, `ν₂ ~ n`, `ν₃ ~ n H`) instead of `K ~ n² H`! And because `λ_max ~ n H` instead of `ν ~ n² H`, the required non-degeneracy level `A ~ 4 λ_max² / B` collapses from `O(n³ H²)` down to **`O(n H²)`** — cutting the threshold on `m` from degree `(6, 5)` all the way down to **`(2, 5)`**!

5. **Two-log fallback when `NoMultRelation` fails (`two_log_fallback_of_mult_relation`):**
   If `3^{δ₁} (e/d)^{δ₂} 2^{δ₃} = 1` for some nonzero `δ ∈ rdbox μ₁ μ₂ μ₃`, then `δ₂ ≠ 0` (since `log 3 / log 2 ∉ ℚ`), eliminating `log(e/d)` to produce a two-logarithm form `δ₂ Λ = S' log 2 − K' log 3` with `K' < 2^(2n)`. T13's `two_log_power_bound_nine` immediately yields `|Λ| ≥ 2^(−(19 n + 2)) ≥ 2^(−E₁₈)`, making `NoMultRelation` completely unconditional!

### Pillar 2: T18 Unconditional Baker Theorems, T17 Comparison, and Honest Walls (Sections 3–4, `30` public theorems)

| Theorem | Statement |
| --- | --- |
| `det_exp_feldman_fibered_add_error_le` | Rank-keyed fibered Schwarz bound directly on Feldman-basis rows `Δ(x; aᵢ) Δ(y; bᵢ) exp(cᵢ (λ x + μ y))` |
| `feldman_collatz_det_liouville`, `feldman_minor_grid` | Exact integer denominator clearing `d^(R₂ ∑ lᵢ)` and upper-triangular change-of-basis nonvanishing minor |
| `feldman_budget` | Exact 17-scaled (`3¹⁷ ≤ 2²⁷`, `4 e² < 30`, `q = 1/8`) Feldman analytic budget |
| `three_log_baker_t18_engine` | Master parametric engine combining 2-log fallback, 3D Bézout zero estimate, and Feldman Schwarz budget |
| `three_log_baker_t18_of_noSmallRelation` | Instantiated with `h₀ = 2n`, `K = 330,000 n H`, `B = n`, `A = 7,728,400 n H²`, `E₁₈ = 1,980,000 n² H` |
| `three_log_baker_t18_of_window` | Works with any `TwoLogWindow c N` (`c ≥ 82`) |
| `three_log_baker_t18_sharp` | Sharp window (`sharpLevelT18 n H ≤ 10^105`, `m > 82 A₁₈² (H + 3)`) ⟹ `(1/2)^(1,980,000 n² H) ≤ \|Λ\|` |
| `three_log_baker_t18_large`, `three_log_baker_t18_all_heights` | `10^3500` window (`12000 A₁₈² (H + 3)`) and window-free branch (`4 A₁₈¹⁰ (H + 3)`) |
| `three_log_baker_t18_global_unconditional`, `three_log_baker_t18_global_log` | Cap-free (all `n, H ≥ 4`) unconditional 3-log Baker theorem with `E₁₈ = 1,980,000 n² H` |
| `collatz_ne_of_global_threshold_t18`, `three_log_sunit_gap_t18` | Nonvanishing `3^k d ≠ 2^m e` and `S`-unit gap `min(3^k d, 2^m e) ≤ 2^(E₁₈) · \|3^k d − 2^m e\|` |
| `three_log_t18_beats_two_sided` | Above the T18 sharp threshold, `(2^(−E₁₈))^7 > 1 / (2^400 X^6)` (beats T14's two-sided Padé bound) |
| `three_log_all_m_t18`, `three_log_all_m_t18_uniform` | Threshold-free all-`m` 3-regime theorem matching T17's clean API |
| `sharpExponentT18_lt_t17`, `sharpLevelT18_lt_t17`, `three_log_baker_t18_beats_t17` | Explicit proof that T18 strictly beats T17 on T17's exact domain |
| `t18_first_bit_length`, `t18_bit_loss_wall`, `t18_gap_to_floor`, `t18_exponent_vs_t17_benchmarks` | First admissible `n = 76` at `H = 4`, exact ratios vs. T17, and formal proof of the remaining `> 2^35` gap to `F = 71` |

---

## 2. Exact Parameter Selection and Budget Breakdown (`scripts/theory_t18.py` §C–D)

We set `h₀ = 2n` (`L = 4n`), `K = 330,000 n H`, `B = n`, and choose the three sumset boxes with `12 ∣ Cᵢ` (`νᵢ = Cᵢ · …`, `μᵢ = (Cᵢ / 6) · …`, `λᵢ = (Cᵢ / 12) · …`):

- `C₁ = 10,920` (`ν₁ = 10,920 n H`, `μ₁ = 1,820 n H`, `λ₁ = 910 n H`, `R₁ = 13,650 n H − 3`),
- `C₂ = 14,520` (`ν₂ = 14,520 n`, `μ₂ = 2,420 n`, `λ₂ = 1,210 n`, `R₂ = 18,150 n − 3`),
- `C₃ = 16,680` (`ν₃ = 16,680 n H`, `μ₃ = 2,780 n H`, `λ₃ = 1,390 n H`, `R₃ = 20,850 n H − 3`, with `3 ∣ R₃`).

Then:
- `lamMax = λ₃ = 1,390 n H`, giving `sharpLevelT18 n H = 4 · 1,390² n H² = 7,728,400 n H²`,
- `sharpExponentT18 n H = 3 K h₀ = 3 · (330,000 n H) · (2 n) = 1,980,000 n² H`,
- Using `3 k ≤ 2 m` (proved from `|m log 2 − k log 3| < H + 1` and `m ≥ 27 (H + 1)` in `three_k_le_two_m`), the `u`-radius sharpens from `8 m (R₁ + R₃)` to `8 m (R₁ + 2 (R₃ / 3))`,
- Exact `17`-scaled analytic budget (`3¹⁷ ≤ 2²⁷`, `4 e² < 30`):
  `RHS = 33,660,000 n² H`, `LHS ≤ 33,418,800 n² H + 11,220,323 n H`, slack `241,200 n² H > 11,220,323 n H` for all `n ≥ 63` (and the threshold already forces `n ≥ 63`).

Cost per pair of rows at `(n, H) = (76, 4)` in units of `1/1000` of the Schwarz gain:

| Component | Share (`‰`) |
| --- | --- |
| Powers of `3` (`exp + col`, `3¹⁷ ≤ 2²⁷`) | `397` |
| Feldman radii (`(2n + 2)(K − 1)`, `p`-free!) | `337` |
| Powers of `2^H` (`exp + col + Liouville`) | `219` |
| Column powers of `2` (`2 h₀ R₃`) | `42` |
| Factorial `N!`, `2^N`, and `exp(2)` | `< 1` |
| **Total used** | **`997 / 1000`** |

---

## 3. Honest Limits and Next Directions

1. **Still far from the `2^71` Collatz floor.** `E₁₈(76, 4) = 45,745,920,000 ≈ 2^35.41` is `6.44 × 10⁸×` above `71` (`t18_gap_to_floor`). Nothing in this track moves any circuit count or excludes any nontrivial Collatz cycle.
2. **Degree `(2, 1)`, one power of `n` above Matveev `(1, 1)`.** T18 removes the `n³ → n²` factor via 3D Bézout and eliminates the radii `p`-penalty via Feldman polynomials. Reaching Matveev's `O(n H)` (i.e., `O(log m · log max(d, e))`) requires dropping `h₀` from `O(n)` to `O(1)` (or switching from interpolation determinants with `N! ≤ 2^(n N)` to Baker/Matveev auxiliary functions with Siegel's lemma + extrapolation, where `K ~ H` and `L ~ n` decouple differently).
3. **Threshold remains (`82 A₁₈² (H + 3) ~ n² H⁵`).** While dramatically smaller than T17's `n⁶ H⁵` threshold (lowering the first admissible `n` from `128` to `76`), the polynomial bound still requires `m > globalThresholdT18 n H`. Above `sharpLevelT18 n H > 10^3500`, the window-free branch reverts to `4 A₁₈¹⁰ (H + 3)` (degree `(10, 21)`, down from `(30, 21)` in T17).
4. **Core registration.** A maintainer can wire `import Collatz.Theory.SharperZeroEstimateAndFeldman` into `Collatz.lean` and update `docs/STATUS.md` Target #5 when ready.
