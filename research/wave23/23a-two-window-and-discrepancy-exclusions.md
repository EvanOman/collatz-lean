# Wave 23A — Beyond-50% Linear-Density, Two-Window, and Bounded-Discrepancy Cycle Exclusions (and the Sharp `0 < |R| < D` Ceiling)

## Status & Verification

- **Counterexample to `Collatz.Conjecture` found: NO.** Nothing here proves or refutes `Collatz.Conjecture`. Every exclusion applies to explicit, exponentially large classes of flat circuit words anchored at straddling Christoffel words; every such class has asymptotic density zero among all words of its signature.
- **Lean module:** `Collatz/Wave23/TwoWindowAndDiscrepancyExclusions.lean` — **43 public theorems, 5 public definitions**.
- **Single-file build (`systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean`):** **113.1 s** wall (`1:53.08`), **7.34 GiB** peak RSS (`7,695,588` KiB), **0 errors, 0 warnings**.
- **Axiom audit:** Zero `sorry`, `admit`, `native_decide`, or custom `axiom`. EOF `#print axioms` executed on all 43 public theorems: every theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (40 use all three, 1 uses `[propext, Quot.sound]`, 2 use `[propext]`).
- **Import discipline:** Single targeted import `Collatz.Wave20.ConvergentSwapAndDensityObstruction` (no monolithic `import Mathlib`).
- **Companion script:** `scripts/wave23_23a.py` — stdlib `int` / `Fraction` exact verification only; **3,687 exact assertions** passing in **0.06 s** (`< 30 MiB` RAM).
- **Repo integration:** Not registered in `Collatz.lean` (read-only boundary for this track).

---

## Headline Gains over Wave 20B

Wave 20B (`Collatz/Wave20/ConvergentSwapAndDensityObstruction.lean`) bounded arbitrary flat rearrangements of a single prefix window `X` via the coarse estimate `4^α · 9^β ≤ 4^K(X) = 2^(2·K(X))`, capping the window at `K(X) ≤ K(v)/2`. Because `K(v) < K`, Wave 20B remained strictly below `50%` of all odd steps at every convergent (`29.2%` at `q_13`, `28.4%` at `q_19`, `47.0%` at `q_21`, `≥ 2^525,853,757` words at `q_21`).

Wave 23A pushes the `0 < |R| < D` residue mechanism **strictly past `50%` of all odd steps** (already at `q_13` and `q_19`, and reaching **`89.5%–94.0%` at `q_21`** and **`93.6%–98.2%` at `q_15`**), resolves Wave 20B's open problem on **two-window rewrites and arbitrary distant two-swap neighbours**, and proves the **exact theoretical ceiling of the `u`-form `0 < |R| < D` mechanism**:

| Convergent | `K = q_n` | `K(v)/K` | Wave 20B (`K(v)/2`) | 23A 1-Win (`20/21 K(v)`) | 23A 2-Win (`40/41 K(v)`) | 23A `B=1` Discrepancy (`K(v)-250`) |
|---|---:|---:|---:|---:|---:|---:|
| `q_13` | `190,537` | `58.36%` | `29.18%` (`2^9,447`) | **`55.58%`** (`≥ 2^17,995`) | **`56.94%`** (`≥ 2^18,432`) | **`58.23%`** (`≥ 2^18,852`) |
| `q_15` | `10,781,274` | `98.23%` | `49.12%` | **`93.55%`** (`≥ 2^1,713,933`) | **`95.84%`** (`≥ 2^1,755,734`) | **`98.23%`** (`≥ 2^1,799,587`) |
| `q_19` | `397,573,379` | `56.76%` | `28.38%` (`2^19,171,329`) | **`54.05%`** (`≥ 2^36,516,818`) | **`55.37%`** (`≥ 2^37,407,470`) | **`56.76%`** (`≥ 2^38,342,616`) |
| `q_21` | `6,586,818,670` | `93.96%` | `46.98%` (`2^525,853,757`) | **`89.49%`** (`≥ 2^1,001,626,204`) | **`91.67%`** (`≥ 2^1,026,056,108`) | **`93.96%`** (`≥ 2^1,051,707,471`) |

At `q_21`, Wave 23A nearly **doubles** Wave 20B's certified cardinality exponent from `2^525,853,757` to **`≥ 2^1,001,626,204`** (single prefix window), **`≥ 2^1,026,056,108`** (two-window), and **`≥ 2^1,051,707,471`** (`B = 1` bounded discrepancy), breaking the `2^(10^9)` mark across all three classes.

---

## Core Mathematical Mechanism

### 1. Two-Window Reduced Residue `redTwo` and Universal Non-Vanishing

Let `(u, v)` be a `StandardPair [⟨1,1⟩] [⟨2,1⟩]` and split `u ++ v = X ++ M ++ Y` into a prefix window `X`, fixed middle `M`, and suffix window `Y`. Replacing `X ↦ X'` and `Y ↦ Y'` (preserving `S(X') = S(X)` and `K(Y') = K(Y)`) yields `w₁ = X' ++ M ++ Y'` with exact jump (`two_window_defectZ_jump`):
```
defectZ w₁ - defectZ (u ++ v) = 3^(K(M) + K(Y)) · Δ_X + 2^(S(X) + S(M)) · Δ_Y
```
Multiplying the `u`-form Christoffel identity by `8 · 2^S(Y)` converts `2^S(Y) · 2^(S(X)+S(M)) = 2^S = D + 3^K`, making every non-`D` term divisible by `3^(K(M) + K(Y))` (`two_window_redTwo_exact`). Cancelling `3^(K(M) + K(Y))` (coprime to `D`) gives a single reduced residue (`two_window_reduced_dvd`):
```
redTwo u X X' Y Y' :=
  6 · 2^S(Y) · 3^(K(X) + K(u) - 1) + 8 · D(u) · (2^S(Y) · Δ_X + 3^K(X) · Δ_Y)
```
**Universal non-vanishing (`straddling_pair_cutDenZ_u_gt_one`, `redTwo_ne_zero`).**
Every straddling pair (`3^K < 2^S`, `2^S(v) < 3^K(v)`) with `4 ≤ K` has `1 < cutDenZ u` (since `S(u) ≥ 3` forces `2^S(u) - 3^K(u) ≢ 1 (mod 8)`). Consequently `redTwo ≡ 6 · 2^S(Y) · 3^(K(X)+K(u)-1) (mod D(u))` cannot vanish because `gcd(D(u), 6) = 1`. The same `{2, 3}`-coprimality argument proves `redA ≠ 0` and `redC ≠ 0` whenever `1 < cutDenZ u`.

### 2. Sharp Flat-Window Exponent and Beyond-50% Exclusions

For any flat word `X'` with `α` circuits `(1,1)` and `β` circuits `(2,1)` (`K(X) = α + 2β`), the exact algebraic identity
```
3^α · (4^α · 9^β) = 4^α · 3^K(X)
```
replaces Wave 20B's loose `4^K(X)` bound by `(4/3)^α · 3^K(X)`. On straddling pairs with `K ≥ 79,335`, unimodularity gives `2^S < 2 · 3^K` (`straddling_pair_two_pow_lt_two_mul_three_pow`) and hence `200 · S ≤ 317 · K` (`straddling_pair_slope_bound`), so `100 · α ≤ 17 · K(X) + 200` on every prefix or suffix. Combining this with `4^34 ≤ 3^43` yields (`flat_defect_weight_sharp_exp`):
```
4^α · 9^β ≤ 9 · 3^((209 · K(X)) / 200)   (exponent 1.045 · K(X) vs sharp 1.044496 · K(X))
```
Because `redTwo_size` separates `2^S(Y) · |Δ_X|` and `3^K(X) · |Δ_Y|`, the `(4/3)^α` overhead acts only on **`max(K(X), K(Y))`**, not `K(X) + K(Y)`. Combined with tightened Padé/T13 gap bounds `2^S ≤ 3^(K(v)/9) · D` (all `K ≥ 79,335`) and `2^S ≤ 3^(K(v)/500) · D` (`100,000 ≤ K(v)`), this gives three flagships:

- **`christoffel_two_window_no_cycle` (All `K`, unconditional):** `6 · (K(X) + K(Y)) ≤ 5 · K(v)` (`83.33%` of `K(v)`, zero `K` threshold).
- **`christoffel_95pct_window_no_cycle` (`100,000 ≤ K(v)`):** `21 · K(X) ≤ 20 · K(v)` (`95.24%` of `K(v)`).
- **`christoffel_sharp_two_window_no_cycle` (`100,000 ≤ K(v)`):** `41 · K(X) ≤ 20 · K(v)` and `41 · K(Y) ≤ 20 · K(v)` (`97.56%` of `K(v)`).

### 3. Bounded-Discrepancy (`L^∞`) Rearrangements and Global Two-Swap Exclusion

Under `PrefixDiscrepancyLe K S B w` (`S(p) · K ≤ K(p) · S + B · K` for every prefix `p`), every summand `2^S(p) · 3^K(r)` of `flatDefectWeight w` is bounded by `2^(B + 1) · 3^K(w) / 9` (`bounded_discrepancy_flatDefectWeight_le`), eliminating the `(4/3)^α` exponential overhead completely:
```
9 · flatDefectWeight X' ≤ countTwoOne X' · 2^(B + 1) · 3^K(X')
```
This yields `christoffel_bounded_discrepancy_no_cycle` and `christoffel_bounded_discrepancy_of_gap`, excluding every `B`-bounded-discrepancy two-window rewrite with
```
(K^9 + 1) · (4 + 32 · K · 2^(B + 1)) < 3^(K(v) - (K(X) + K(Y))),
```
quantifying the exact linear tradeoff `K(X) + K(Y) ≤ K(v) - 10 · log_3 K - B · log_3 2 - O(1)`.

For `B = 1`, every straddling pair below slope `5/3` is a `StandardPair [⟨1,1⟩,⟨2,1⟩] [⟨2,1⟩] u v`, i.e., a word over the blocks `A = [(1,1),(2,1)]` and `B = [(2,1)]`. Independently flipping any subset of `A`-blocks to `[(2,1),(1,1)]` only lowers the midpoint height (`3K ≤ 2S`), preserving `PrefixDiscrepancyLe K S 1` and generating `2^(countOneOne X)` distinct excluded words up to `K(v) - 250` (`block_flip_bounded_discrepancy_large`).

**Global two-swap exclusion (`christoffel_two_swap_no_cycle`).** For ANY two disjoint adjacent swaps anywhere in `u ++ v` (`u ++ v = p ++ [c₁, c₂] ++ q ++ [d₁, d₂] ++ r`), splitting on whether the inner gap `q` satisfies `K(u) + L ≤ K(q)` (handled by `redTwo`) or `K(q) < K(u) + L` (handled by `redA`/`redB`/`redC` on the interior window `[c₁, c₂] ++ q ++ [d₁, d₂]`) closes ALL disjoint two-swap neighbours whenever `2000 · 2^S < D · 3^L` and `K(u) + 3 · L + 6 ≤ K(v)` — certified at `q_13`, `q_15`, `q_19`, and `q_21` (`wave23a_two_swap_convergent_witnesses`).

---

## Sharp Theoretical Ceiling of the `0 < |R| < D` Mechanism (`wave23a_residue_bound_wall`)

1. **Exact extremal flat defect (`flatDefectWeight_extremal_max`, `flatDefectWeight_le_extremal_max`):**
   Every flat word of counts `(α, β)` satisfies `flatDefectWeight w ≤ 4^α · (9^β - 8^β)`, attained with equality by `X_max = (1,1)^α ++ (2,1)^β`. On slope `log_2 3`, this gives the sharp arbitrary-flat ceilings:
   - Single window: `ρ_max,1 = 1 / (1 + (2 log_2 3 - 3) log_3(4/3)) ≈ 0.957399 · K(v)` (our Lean bound reaches `20/21 = 0.952381 · K(v)`, within `0.5%` of optimal).
   - Balanced two-window: `ρ_max,2 = 1 / (1 + ½ (2 log_2 3 - 3) log_3(4/3)) ≈ 0.978236 · K(v)` (our Lean bound reaches `40/41 = 0.975610 · K(v)`, within `0.27%` of optimal).
2. **Hard `K(v)` wall — impossibility of `100%` whole-word exclusion via `|redTwo| < D` (`redB_window_ceiling_wall`, `redTwo_window_ceiling_wall`, `wave23a_residue_bound_wall`):**
   Whenever `K(X) + K(Y) ≥ K(v)` (equivalently, the fixed middle block satisfies `K(M) ≤ K(u)`), the leading term of `redTwo` alone exceeds `3^K > D` (since `2^S < 2 · 3^K` and `3^K(Y) ≤ 2 · 2^S(Y)`), so `D < redTwo u X X Y Y` even at zero perturbation (`X' = X`, `Y' = Y`), and similarly `D < redB u [] X X` for `K(X) ≥ K(v)`. Because `K(u) ≥ 1`, the `u`-form `0 < |R| < D` mechanism can **never** reach `100%` of `K` (it always requires a fixed complementary arc of length strictly greater than `K(u)`).
3. **Explicit discrepancy-deletion breach below `K(v)`:**
   On the `(29, 46)` straddling pair (`K(u) = 17, K(v) = 12`) with prefix `K(X) = 8 < K(v)`:
   `redB u [] X X = 1,694,577,218,886 < D = 1,738,366,812,781 < 1,843,735,768,326 = redB u [] X X_max`.

---

## Wave 17F Acceptance Tests (Tests 8, 9, 10) & Frozen `Collatz.iter` Anchoring

- **Frozen `Collatz.iter` anchoring (`wave23a_classes_anchored_to_frozen_iter`):** Links every class (`WideWindowClass`, `SharpTwoWindowClass`, `BoundedDiscrepancyClass B`) and all rotations/powers directly to `¬ (CircuitPath x w x ∧ Collatz.iter (circuitTicks w) x = x)`.
- **Test 8 (Sign-Only Non-Vacuity) & Test 10 (Convergent Witnesses):**
  `wave23a_convergent_witnesses_q13_q15_q19_q21` certifies positive-sign (`3^K < 2^S`), `K ≥ 190,537` exponential families across all three classes at `q_13`, `q_15`, `q_19`, and `q_21` (with `scripts/wave23_23a.py` also certifying Stern–Brocot paths across all odd convergents `q_5, q_7, q_9, q_11, q_13, q_15, q_17, q_19, q_21`). `wave23a_two_swap_convergent_witnesses` certifies the global two-swap criterion at `q_13, q_15, q_19, q_21`.
- **Test 9 (Hypothesis Deletion / Necessity):**
  1. `wave23a_anchor_deletion_witness`: weakening `StandardPair` to `FlatWord` admits a certified coprime `3n + 5` cycle through `29` on `((1,1)(2,1))^4` violating `two_window_dcycle_offset_bound` (`30,536,304,615 > 786,432,000`).
  2. `wave23a_window_cap_deletion_witness`: deleting `K(X) + K(Y) < K(v)` on the `(17, 27)` straddling pair admits a certified coprime `3n + 71515` cycle through `12,672,571` on a whole-word flat rearrangement AND gives `D < redB`.
  3. `wave23a_discrepancy_deletion_witness`: deleting the discrepancy cap on the `(29, 46)` straddling pair (`K(X) = 8 < K(v) = 12`) flips `redB < D` to `D < redB`.

---

## Theorem Inventory (43 Public Theorems, 5 Public Definitions)

| Section | Public Definitions & Theorems |
|---|---|
| Two-window identity & caps | `redTwo`, `two_window_defectZ_jump`, `two_window_redTwo_exact`, `two_window_reduced_dvd`, `straddling_pair_cutDenZ_u_gt_one`, `redTwo_ne_zero`, `redA_ne_zero_of_cutDenZ_u_gt_one`, `redC_ne_zero_of_cutDenZ_u_gt_one`, `redTwo_size`, `two_window_common_divisor_cap`, `two_window_no_cycle_of_size`, `two_window_dcycle_offset_bound` |
| Sharp flat windows (>50%) | `straddling_pair_two_pow_lt_two_mul_three_pow`, `christoffel_suffix_two_pow_le`, `straddling_pair_slope_bound`, `flat_defect_weight_sharp_exp`, `straddling_pair_gap_sharp`, **`christoffel_two_window_no_cycle`**, **`christoffel_95pct_window_no_cycle`**, **`christoffel_sharp_two_window_no_cycle`** |
| Bounded discrepancy & two-swap | `PrefixDiscrepancyLe`, `bounded_discrepancy_flatDefectWeight_le`, **`christoffel_bounded_discrepancy_no_cycle`**, `christoffel_bounded_discrepancy_of_gap`, **`christoffel_two_swap_no_cycle`** |
| Classes, rotations, `Collatz.iter`, cardinality | `WideWindowClass`, `SharpTwoWindowClass`, `BoundedDiscrepancyClass`, `wide_window_class_no_cycle`, `sharp_two_window_class_no_cycle`, `bounded_discrepancy_class_no_cycle`, `wide_window_class_no_cycle_rotations`, `sharp_two_window_class_no_cycle_rotations`, `bounded_discrepancy_class_no_cycle_rotations`, `wave23a_classes_anchored_to_frozen_iter`, `wide_window_class_large`, `sharp_two_window_class_large`, `block_flip_bounded_discrepancy_large` |
| Sharp `|R| < D` wall | `flatDefectWeight_extremal_max`, `flatDefectWeight_le_extremal_max`, `redB_window_ceiling_wall`, `redTwo_window_ceiling_wall`, **`wave23a_residue_bound_wall`** |
| Wave 17F Tests 8–10 | `wave23a_convergent_witnesses_q13_q15_q19_q21`, `wave23a_two_swap_convergent_witnesses`, `wave23a_anchor_deletion_witness`, `wave23a_window_cap_deletion_witness`, `wave23a_discrepancy_deletion_witness` |
