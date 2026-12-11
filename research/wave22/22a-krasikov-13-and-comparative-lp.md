# Wave 22A — Krasikov–Lagarias `k = 13` (`α = 43/50 = 0.86`) World Record, `k = 2..8` Primal Ceiling Ladder & Comparative `3n - 1` / `5n + 1` LP Frontier

## Summary

Wave 22A delivers **27 kernel-verified public theorems** in `Collatz/Wave22/KrasikovThirteenAndComparativeLP.lean`, backed by a zero-import packed certificate core (`Collatz/Wave22/Krasikov13Core.lean`), **36 pure-core verification shards** (`Collatz/Wave22/Krasikov13Shards/Shard00.lean`–`Shard35.lean`), and pure-Python exact `int`/`Fraction` verification in `scripts/wave22_22a.py` (**2.41 s** wall time, **73.8 MiB** peak RSS):

- **`Collatz/Wave22/Krasikov13Core.lean`:** Zero-import Lean 4 core module storing all `1,062,882` packed 18-bit dual-LP weights modulo `3^13 = 1,594,323` in 18 hoisted depth-7 ternary trees (`39,366` leaf chunks × `27` slots), compiled in **42.78 s** wall time and **1.70 GiB** peak RSS, zero warnings.
- **`Collatz/Wave22/Krasikov13Shards/Shard00.lean`–`Shard35.lean`:** 36 pure-core shards (importing only `Collatz.Wave22.Krasikov13Core`, zero Mathlib imports, zero `native_decide`), each verified via `decide +kernel` under `MemoryMax=12G` in **9.0 s – 22.3 s** wall time (**7.2 s – 20.0 s** Lean kernel time) and **1.26 – 2.46 GiB** peak RSS, zero warnings.
- **`Collatz/Wave22/KrasikovThirteenAndComparativeLP.lean`:** Master synthesis module verified via `lake build` under `MemoryMax=12G` in **202.99 s** wall time and **4.63 GiB** peak RSS (`4,850,592 KB`), exit status `0`, zero warnings, zero `sorry` / `admit` / `native_decide` / custom `axiom`, strictly targeted imports (zero monolithic `import Mathlib`), and all **27/27** public theorems audited via EOF `#print axioms` as strictly a subset of `[propext, Classical.choice, Quot.sound]`.

Wave 22A advances both sides of the Krasikov–Lagarias difference-inequality LP frontier across four coordinated pillars:

1. **Pillar 1 — New Reach-1 Power-Law World Record (`α = 43/50 = 0.86` at Level `k = 13`) Directly on Frozen `Collatz.iter`:**
   Certifies all `1,062,882` non-multiple-of-3 classes modulo `3^13 = 1,594,323` with `D = 1,000,000`, `A_eff = 1,415,000 ≤ 1,417,223`, `B = 550,952`, `E = 100,008`, `Qmax = 260,000 < 2^18`, proving **`krasikov_lagarias_reach_one_86`**:
   $$\exists c > 0,\ \forall N \ge 1,\quad c \cdot N^{43/50} \le \pi_1(N) \qquad \text{(both total and odd-only, plus integer } N^{43} \le C \cdot \pi_1(N)^{50}\text{)}.$$
2. **Pillar 2 — Structural LP Monotonicity / Projection, Real Universal `< 1` Wall & Tight `k = 2..8` Bracket Table:**
   Proves exact dual lifting (`krasikov_dual_cert_lift_succ`, `krasikov_dual_cert_lift_mono`: `α*(k) ≤ α*(k+1)`), exact primal projection (`krasikov_primal_witness_project_succ`, `krasikov_primal_ceiling_downward`), upgrades Wave 21A's rational `< 1` wall to **every real `α ≥ 1`** at **every level `k ≥ 2`** (`krasikov_lp_all_k_strictly_below_one_real`), and kernel-certifies 17 deterministic integer primal witnesses for `k = 6, 7, 8` (`< 77/100, < 79/100, < 81/100`), pinning the complete `0.01`-wide two-sided bracket table for **`k = 2..8`** (`krasikov_lp_bracket_table_k2_to_k8`).
3. **Pillar 3A — `3n - 1` Mirror Barrier at `α = 43/50 = 0.86` (Zero Extra Shards):**
   Proves via the reflection `a ↦ 3^13 - a` (`krasikov_minus_cert13_reflected_verified`) and a shifted `K = 12` Abel-summation kernel (`W12(n) = (n + 12)^{-43/50}`) that the **exact same `43/50 = 0.86` power-law lower bound holds on `iterMinus` individually for the pure nontrivial 5-cycle basin `basin{5}` (`krasikov_lagarias_minus_basin5_86`), individually for the pure nontrivial 18-cycle basin `basin{17}` (`krasikov_lagarias_minus_basin17_86`), and for the finite-basin union `{1, 5, 17}` (`krasikov_lagarias_minus_finite_basins_86`)** — formally sealing `0.86` reach-1 power laws as sign-blind to nontrivial cycles.
4. **Pillar 3B — `5n + 1` Quantitative LP Separation & Universal `< 163/250 = 0.652` Ceiling:**
   Formalizes the exact `5^k` difference-inequality LP on `step5` / `iter5` (`krasikov5_even_doubling_eq`, `krasikov5_odd_quintuple_sum_eq`, `krasikov5_power_lower_bound_of_dual_cert`), proves **`krasikov5_lp_all_k_universal_ceiling`** (`∀ k ≥ 2, ∀ α ≥ 163/250, ¬ HasKrasikov5DualCert k α`, exact uniform primal root `β_5 ≈ 0.650919`), certifies two-sided `0.01`-wide brackets for `k = 2, 3, 4` (`[0.25, 0.26]`, `[0.29, 0.30]`, `[0.33, 0.34]`), proves **`krasikov5_reach_one_38`** (`π_1^{(5)}(N) ≥ c · N^{19/50}` directly on `iter5` from `k = 5`), and combines all four pillars in **`krasikov_comparative_3n1_vs_5n1_separation`**: `3n + 1` already surpasses `5n + 1`'s all-`k` universal ceiling at `k = 4` (`17/25 = 0.68 > 163/250 = 0.652`) and reaches `43/50 = 0.86` at `k = 13`.

---

## Pillar 1 — Level `k = 13` (`α = 43/50 = 0.86`) Dual-LP Certificate

### Parameters and Shard Architecture

At `k = 13` (`M = 3^{13} = 1,594,323`, `|R_{13}| = 2 · 3^{12} = 1,062,882` non-multiple-of-3 residue classes) and `α = 43/50 = 0.86`:

- Exact integer parameters (`D = 1,000,000`):
  - `A_eff = 1,415,000 < A_true = 1,417,223`, with `1417223^{50} · 2^{43} ≤ 1000000^{50} · 3^{43}` (`(3/2)^{0.86} ≈ 1.41722359`);
  - `B = 550,952`, with `550952^{50} · 2^{43} ≤ 1000000^{50}` (`2^{-0.86} ≈ 0.55095264`);
  - `E = 100,008 > 0`, `Q_a ∈ [661, 260,000]`, `Qmax = 260,000 < 2^{18} = 262,144`.
- **Intentional dual-purpose `A_eff` margin (`1,415,000 < 1,417,223`):** Sacrificing `0.002223` of slack on `A` while keeping `E = 100,008 > 0` makes the **same** 1,062,882-class `k = 13` table simultaneously certify BOTH `3n + 1` (`Collatz.iter`, via `A_eff ≤ A_true ≤ (3/2)^{43/50}`) AND the reflected `3n - 1` map (`iterMinus`, where the shifted weight `W12(u) = (u + 12)^{-43/50}` satisfies `W12((2u+3)/3) ≥ 1.415 · W12(u)` for all `u ≥ 3547`), requiring **zero extra shards** for Pillar 3A.
- **36 Pure-Core Shards:** The 18 hoisted depth-7 subtrees `sub13_{b}_{d0}_{d1}` (`b ∈ {1, 2}`, `d0, d1 ∈ {0, 1, 2}`) are split by half-index (`[0, 12]` and `[13, 26]` of the 27 packed 18-bit slots) into 36 independent shard files (`Shard00.lean`–`Shard35.lean`). Each shard imports only `Collatz.Wave22.Krasikov13Core` and proves its `29,524`–`31,986` inequalities with a single `decide +kernel` in `9.0 s – 22.3 s` wall time and `1.26 – 2.46 GiB` RAM.

---

## Pillar 2 — Complete `3n + 1` LP Table (`k = 2..13`), Structural Lifting & Primal Ceilings

### Structural Theorems

1. **Exact Dual Weight Lifting (`krasikov_dual_cert_lift_succ`, `krasikov_dual_cert_lift_mono`):**
   Given any `HasKrasikovDualCert k α` with weight function `Q` on `R_k`, setting `Q'(a) := Q (a % 3^k)` on `R_{k+1}` preserves `(D, A, B, E)` identically because `dualM (k + 1) Q' a = Q' ((2a % 3^{k+1} - 1)/3 % 3^k) ≥ dualM k Q (a % 3^k)` (a single class in `R_k` vs the minimum over three lifts). By induction, `k ≤ k' → HasKrasikovDualCert k α → HasKrasikovDualCert k' α`.
2. **Exact Primal Witness Projection (`krasikov_primal_witness_project_succ`):**
   Given any primal witness `(v', s')` at level `k + 1` (`k ≥ 2`), summing over the three lifts modulo `3^k` via
   $$v(c) = \sum_{j=0}^{2} v'(c + j \cdot 3^k), \qquad s(r, j) = \sum_{m=0}^{2} s'(r + j \cdot 3^{k-1}, m)$$
   yields an exact primal witness `(v, s)` at level `k` for the same real exponent `α`.
3. **Real Universal All-`k` Ceiling (`krasikov_lp_all_k_strictly_below_one_real`):**
   For every `k ≥ 2` and every **real** `α ≥ 1`, `¬ HasKrasikovDualCert k α`. Values `α ∈ [1, 2]` are ruled out by Wave 21A's uniform primal witness `(v ≡ 1, s ≡ 1/3)`; values `α > 2` are perturbed downward by `δ < E / (2 D Qmax)` to a rational `p/q > 1` whose dual certificate contradicts Wave 19F's soundness bound `c · N^{p/q} ≤ N`.

### `3n + 1` Krasikov–Lagarias LP Bracket Table (`k = 2..13`)

| Level `k` | Modulus `3^k` | `\|R_k\|` | Certified Dual Lower | Exact LP `α*(k)` | Certified Primal Upper Ceiling |
|---:|---:|---:|---:|---:|---|
| 2 | 9 | 6 | `43/100 = 0.43` | `0.4365883` | `11/25 = 0.44` (Wave 21A) |
| 3 | 27 | 18 | `61/100 = 0.61` | `0.6112620` | `31/50 = 0.62` (Wave 21A) |
| 4 | 81 | 54 | `17/25 = 0.68` | `0.6891088` | `69/100 = 0.69` (Wave 21A) |
| 5 | 243 | 162 | `73/100 = 0.73` | `0.7335797` | `37/50 = 0.74` (Wave 21A) |
| **6** | **729** | **486** | **`19/25 = 0.76`** | **`0.7608187`** | **`77/100 = 0.77` (Wave 22A, 5 sub-intervals)** |
| **7** | **2,187** | **1,458** | **`39/50 = 0.78`** | **`0.7825686`** | **`79/100 = 0.79` (Wave 22A, 5 sub-intervals)** |
| **8** | **6,561** | **4,374** | **`4/5 = 0.80`** | **`0.8031967`** | **`81/100 = 0.81` (Wave 22A, 7 sub-intervals)** |
| 9 | 19,683 | 13,122 | `81/100 = 0.81` | `0.8168309` | `< 1` (all-`k` real wall) |
| 10 | 59,049 | 39,366 | `41/50 = 0.82` | `0.8295461` | `< 1` (all-`k` real wall) |
| 11 | 177,147 | 118,098 | `21/25 = 0.84` (Wave 19F) | `0.8417564` | `< 1` (all-`k` real wall) |
| 12 | 531,441 | 354,294 | `17/20 = 0.85` (Wave 21A) | `0.8531360` | `< 1` (all-`k` real wall) |
| **13** | **1,594,323** | **1,062,882** | **`43/50 = 0.86` (Wave 22A)** | **`0.8630056`** | **`< 1` (all-`k` real wall)** |

---

## Pillar 3A — `3n - 1` Mirror Barrier at `α = 43/50 = 0.86`

On `stepMinus(n) = n/2` (even) or `3n - 1` (odd), the map has three known disjoint finite cycles: `{1, 2}`, `{5, 14, 7, 20, 10}`, and `{17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272, 136, 68, 34}`.

1. **Zero-Shard Reflection (`krasikov_minus_cert13_reflected_verified`):**
   Defining `QMinus13(a) := getQ13 (3^13 - a)` reflects the `3n + 1` odd-branching congruence `2a ≡ 3r + 1 (mod 3^13)` directly onto the `3n - 1` odd-branching congruence `2a' ≡ 3r' - 1 (mod 3^13)` (`a' = 3^13 - a`, `r' = 3^12 - r`), so `dualMMinus 13 QMinus13 a = dualM 13 getQ13 (3^13 - a)` identically on `R_{13}`.
2. **Shifted `K = 12` Abel Summation & Basin Separation:**
   For `3n - 1`, the inverse odd-predecessor Galois index is `u ↦ (2u + 3)/3`, which exceeds `(2/3)u` by `+1` at small `u`. Using the shifted weight `W12(n) = (n + 12)^{-43/50}`:
   - Every tail term `u ≥ 3547` is **strictly nonnegative** (`1.415 ≤ ((3u + 36)/(2u + 37))^{43/50}`, verified at the threshold `u = 3547` by exact integer 50th powers).
   - Every `u ∈ [1, 3546]` is kernel-classified into `{1, 5, 17}` via a strong-induction packed 2-bit table (`basinTree13`, max descent `101` steps).
   - Summing over `[1, 3546]` gives kernel-certified strictly positive finite-sum margins for BOTH pure nontrivial cycle basins individually (with exact `loW12`/`hiW12` bounds up to `cut` and bucketed loss upper bounds on `(cut, 3546]`):
     - **`basin{5}`** (disjoint from `{1}`): exact margin `+176.80` (certified `≥ 1` via `cut = 70`), yielding `krasikov_lagarias_minus_basin5_86` (`≥ c · N^{43/50}` for all `N ≥ 5`);
     - **`basin{17}`** (disjoint from `{1}` and `{5}`): exact margin `+105.44` (certified `≥ 1` via `cut = 200`), yielding `krasikov_lagarias_minus_basin17_86` (`≥ c · N^{43/50}` for all `N ≥ 17`);
     - **Finite-basin union `{1, 5, 17}`:** `krasikov_lagarias_minus_finite_basins_86` (`≥ c · N^{43/50}` for all `N ≥ 1`).

This formally seals the elimination-filter barrier: even a `0.86` Krasikov–Lagarias power law cannot distinguish the trivial cycle `{1}` from pure nontrivial cycle basins `{5}` or `{17}` (nor rule out nontrivial cycles on `3n + 1`).

---

## Pillar 3B — `5n + 1` Quantitative LP Separation & Universal `< 163/250 = 0.652` Ceiling

On `step5(n) = n/2` (even) or `5n + 1` (odd), every active odd-branching class `a ∈ R_k^{(5)}` (`5 ∤ a`, `2a ≡ 5r + 1 (mod 5^k)`, `5 ∤ r`) branches into **five** lifted classes `r + j · 5^{k-1}` (`j ∈ {0, 1, 2, 3, 4}`), giving the exact `5^k` difference identities `krasikov5_even_doubling_eq` and `krasikov5_odd_quintuple_sum_eq`, and the zero-floor-loss Abel index `(2u + 3)/5 = (2u - 1)/5 < (2/5)u` for active `u ≡ 3 (mod 5)` (`krasikov5_power_lower_bound_of_dual_cert`).

### Universal All-`k` Ceiling for `5n + 1`

Evaluating the uniform primal witness `v(c) ≡ 1`, `s(r, j) ≡ 1/5` at every level `k ≥ 2` produces the scalar convexity function
$$f_5(\alpha) = \frac{1}{5}\left(\frac{5}{2}\right)^{\alpha} + 2^{-\alpha},$$
which satisfies `f_5(1) = 1/2 + 1/2 = 1` and has unique root `β_5 ≈ 0.6509186` in `(0, 1)`. At `α = 163/250 = 0.652`, exact 250th-power bounds give `(5/2)^{163/250} ≤ 181743/100000` and `2^{-163/250} ≤ 63640/100000`, with
$$181743 + 5 \cdot 63640 = 499943 \le 500000 \implies f_5(163/250) \le 1.$$
By convexity on `[163/250, 1]` and rational-slack Abel soundness on `(1, ∞)`, **`krasikov5_lp_all_k_universal_ceiling`** proves that **NO level `k ≥ 2` of the `5^k` Krasikov–Lagarias LP can ever reach `α = 163/250 = 0.652`**.

### `5n + 1` Krasikov–Lagarias LP Bracket Table (`k = 2..6`)

| Level `k` | Modulus `5^k` | `\|R_k^{(5)}\|` | Certified Dual Lower | Exact LP `α*_5(k)` | Certified Primal Upper Ceiling |
|---:|---:|---:|---:|---:|---|
| 2 | 25 | 20 | `1/4 = 0.25` | `0.2577952` | `13/50 = 0.26` (Wave 22A, 6 sub-intervals) |
| 3 | 125 | 100 | `29/100 = 0.29` | `0.2975487` | `3/10 = 0.30` (Wave 22A, 6 sub-intervals) |
| 4 | 625 | 500 | `33/100 = 0.33` | `0.3332366` | `17/50 = 0.34` (Wave 22A, 5 sub-intervals) |
| **5** | **3,125** | **2,500** | **`19/50 = 0.38` (on `iter5`!)** | **`0.3809093`** | **`163/250 = 0.652` (all-`k` universal wall)** |
| 6 | 15,625 | 12,500 | — | `0.4105763` | `163/250 = 0.652` (all-`k` universal wall) |

### Master Quantitative Comparative Separation

**`krasikov_comparative_3n1_vs_5n1_separation`** certifies the clean quantitative phase separation between `3n ± 1` and `5n + 1`:
$$\frac{163}{250} = 0.652 \;<\; \frac{17}{25} = 0.68 \;\;(\text{achieved by } 3n+1 \text{ at } k = 4) \;<\; \frac{43}{50} = 0.86 \;\;(\text{achieved by } 3n+1 \text{ and } 3n-1 \text{ basins } \{5\}, \{17\} \text{ at } k = 13) \;<\; 1.$$

---

## Complete Index of Public Theorems & Axiom Audit (27 / 27)

Every public theorem in `Collatz.Wave22.KrasikovThirteenAndComparativeLP` is audited at EOF via `#print axioms` and depends strictly on `[propext, Classical.choice, Quot.sound]`:

| # | Pillar | Theorem | Summary |
|---:|---|---|---|
| 1 | 1 | `krasikov_lagarias_cert13_verified` | All `1,062,882` classes mod `3^13` verified (`α = 43/50`) |
| 2 | 1 | `krasikov_lagarias_has_dual_cert_13_86` | `HasKrasikovDualCert 13 (43/50)` |
| 3 | 1 | `krasikov_lagarias_nonMult3_lower_86` | `nonMult3ReachCount 13 N ≥ c · N^(43/50)` |
| 4 | 1 | `krasikov_lagarias_reach_one_86` | Flagship `0.86` reach-1 lower bound on frozen `Collatz.iter` (total + odd, real + integer) |
| 5 | 2 | `krasikov_dual_cert_lift_succ` | Exact weight lifting `HasKrasikovDualCert k α → HasKrasikovDualCert (k+1) α` |
| 6 | 2 | `krasikov_dual_cert_lift_mono` | Monotonicity `k ≤ k' → HasKrasikovDualCert k α → HasKrasikovDualCert k' α` |
| 7 | 2 | `krasikov_primal_ceiling_downward` | Downward ceiling transfer from level `k'` to `k ≤ k'` |
| 8 | 2 | `krasikov_primal_witness_project_succ` | Exact primal witness projection from `k+1` to `k` |
| 9 | 2 | `krasikov_lp_all_k_strictly_below_one_real` | Universal real ceiling `∀ k ≥ 2, ∀ α ≥ 1, ¬ HasKrasikovDualCert k α` |
| 10 | 2 | `krasikov_lp_ceiling_k6` | Certified primal ceiling `α ≥ 77/100` impossible at `k = 6` |
| 11 | 2 | `krasikov_lp_ceiling_k7` | Certified primal ceiling `α ≥ 79/100` impossible at `k = 7` |
| 12 | 2 | `krasikov_lp_ceiling_k8` | Certified primal ceiling `α ≥ 81/100` impossible at `k = 8` |
| 13 | 2 | `krasikov_lp_bracket_table_k2_to_k8` | Complete `0.01`-wide two-sided `3n+1` bracket table (`k = 2..8`) |
| 14 | 3A | `krasikov_minus_cert13_reflected_verified` | Reflected `k = 13` certificate for `3n - 1` (`0` extra shards) |
| 15 | 3A | `krasikov_lagarias_minus_basin5_86` | Pure nontrivial 5-cycle `basin{5}` disjoint from `1`, size `≥ c · N^(43/50)` |
| 16 | 3A | `krasikov_lagarias_minus_basin17_86` | Pure nontrivial 18-cycle `basin{17}` disjoint from `1, 5`, size `≥ c · N^(43/50)` |
| 17 | 3A | `krasikov_lagarias_minus_finite_basins_86` | Finite-basin union `{1, 5, 17}` size `≥ c · N^(43/50)` for all `N ≥ 1` |
| 18 | 3B | `krasikov5_even_doubling_eq` | Exact `5^k` even-doubling identity on `5n + 1` |
| 19 | 3B | `krasikov5_odd_quintuple_sum_eq` | Exact `5^k` odd-quintuple-sum identity on `5n + 1` |
| 20 | 3B | `krasikov5_power_lower_bound_of_dual_cert` | Zero-floor-loss `5n + 1` Abel soundness theorem |
| 21 | 3B | `krasikov5_lp_all_k_universal_ceiling` | Universal `5n + 1` ceiling `∀ k ≥ 2, ∀ α ≥ 163/250, ¬ HasKrasikov5DualCert k α` |
| 22 | 3B | `krasikov5_lp_ceiling_k2` | Certified `5n + 1` ceiling `α ≥ 13/50` impossible at `k = 2` |
| 23 | 3B | `krasikov5_lp_ceiling_k3` | Certified `5n + 1` ceiling `α ≥ 3/10` impossible at `k = 3` |
| 24 | 3B | `krasikov5_lp_ceiling_k4` | Certified `5n + 1` ceiling `α ≥ 17/50` impossible at `k = 4` |
| 25 | 3B | `krasikov5_reach_one_38` | Certified `5n + 1` reach-1 lower bound `π_1^{(5)}(N) ≥ c · N^(19/50)` on `iter5` |
| 26 | 3B | `krasikov5_lp_bracket_table_k2_to_k5` | Complete `5n + 1` bracket table (`k = 2..5` + universal `< 163/250`) |
| 27 | 3B | `krasikov_comparative_3n1_vs_5n1_separation` | Master `3n + 1` vs `3n - 1` vs `5n + 1` quantitative comparative barrier |
