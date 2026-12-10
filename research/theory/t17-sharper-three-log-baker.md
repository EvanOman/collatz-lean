# Theory Track T17: the Three-Logarithm Exponent `63600000 n³ H`, Cap-Free

- **Lean module:** [`Collatz/Theory/SharperThreeLogBaker.lean`](../../Collatz/Theory/SharperThreeLogBaker.lean) (`56` public theorems, `6` public definitions, `9` private declarations, `2,124` lines; imports `Collatz.Theory.PrimeCancellationPadeAndPairWall` only, no `import Mathlib`).
- **Certificate script:** [`scripts/theory_t17.py`](../../scripts/theory_t17.py) (pure standard library, exact `int`/`Fraction` only; `38` checks, all passing, in `0.04 s` and `13 MB`).
- **Verification:** `lake env lean Collatz/Theory/SharperThreeLogBaker.lean` exits `0` with `0` errors and `0` warnings in `22 s` (peak RSS `7,362,452 kB` = `7.02 GiB`, almost all of it the import). No `sorry`, `admit`, `native_decide` or custom axiom; the one kernel certificate uses `decide +kernel`. All `56` EOF `#print axioms` lines are subsets of `[propext, Classical.choice, Quot.sound]`.
- **Frozen statement:** `sha256sum Collatz/Statement.lean = 9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f` (unchanged). Only the three T17 files were created; `lake build` was never run.
- **Theorem count:** `Collatz/Theory/` goes from `952` to `1,008` public `theorem`/`lemma` declarations.
- **Not registered:** the track rules forbid editing `Collatz.lean`, so the module is not yet imported there. `scripts/ci_audit.py` will flag this until a maintainer adds `import Collatz.Theory.SharperThreeLogBaker`.

Throughout, `Λ = m log 2 + log e − k log 3 − log d` with `m < 2^n` and `1 ≤ d, e ≤ 2^H`, `H ≥ 4`; `k` is unrestricted. `E₁₅(n, H) = 42000000 n⁸ H³` is the exponent of T15/T16 and `E₁₇(n, H) = 63600000 n³ H` the new one.

---

## 0. The numbers that were asked for

| Quantity | T15 | T16 | **T17** |
| --- | --- | --- | --- |
| Exponent `E(n, H)` in `\|Λ\| ≥ 2^(−E)` | `42000000 n⁸ H³` | `42000000 n⁸ H³` | **`63600000 n³ H`** |
| Degree in `(n, H)` | `(8, 3)` | `(8, 3)` | **`(3, 1)`** |
| Threshold on `m` | `8192 · 450⁴⁰ n¹²⁰ H⁴¹` | `656 · 450⁸ n²⁴ H⁹` | **`82 A² (H + 3)`**, `A = 20971520000 n³ H²` |
| First admissible `n` for `H = 4` | `1740` | `295` | **`128`** |
| `log₂ E` at `(n, H) = (295, 4)` | `96.96` | `96.96` | **`52.53`** |
| `log₂ E` at its own first admissible point, `H = 4` | — | `96.96` | **`48.92`** |
| Upper cap on the level | none | `10^105` or `10^3500` | **none** (`three_log_baker_global_unconditional`) |

- `E₁₇(295, 4) = 6,531,052,200,000,000` and `E₁₅(295, 4) = 154,171,959,484,537,050,000,000,000,000`. The ratio is `23,605,991,004,716 ≈ 2.4 · 10¹³` (`t17_exponent_vs_t15_at_295`).
- `E₁₇(128, 4) = 533,515,468,800,000 = 2^48.92`, and every admissible instance has `n ≥ 128`, `E₁₇ > 2^48` and `m > 2^127` (`t17_bit_loss_wall`).
- **Gap to the Collatz floor.** The bound is `|Λ| ≥ 2^(−2^48.92)` at best. A cycle argument at the floor `2^71` needs a bit loss of the order of `71`. The exponent is too large by a factor `7.5 · 10¹²` (`2^42.77`), and `E₁₇(n, H) ≥ 63600000 > 71` for all `n, H ≥ 1`, so no choice of parameters reaches the floor. `t17_gap_to_floor` states this for every floor `2^F` with `F ≤ 2^48`. This track does not move any circuit count.

---

## 1. Results

### Target A: the exponent

| Theorem | Statement |
| --- | --- |
| `three_log_baker_sharp` | `d, e ≤ 2^H`, `4 ≤ H`, `m < 2^n`, `sharpLevel n H ≤ 10^105`, `82 · sharpLevel n H ^ 2 · (H + 3) < m` ⟹ `(1/2)^(sharpExponent n H) ≤ \|Λ\|` |
| `three_log_baker_sharp_of_t16_hypotheses` | T16's own hypotheses (`2 (450 n³ H)⁴ ≤ 10^105`, `m > 656 · 450⁸ n²⁴ H⁹`) ⟹ the same conclusion |
| `three_log_baker_sharp_of_window` | any window `TwoLogWindow c N`, `c ≥ 82`, level `≤ N`, `m > c A² (H + 3)` |
| `three_log_baker_sharp_of_noSmallRelation` | the non-degeneracy `NoSmallRelation k m A` as a hypothesis, `m > 82 A² (H + 3)` |
| `three_log_baker_fibered_engine` | free parameters `(K, h₀, ν, ν₂, Θ, B, A, p)`, two numerical inequalities, conclusion `2^(−3 K h₀)` |
| `sharp_threshold_le_t16`, `sharpExponent_le_t15` | threshold and level below T16's for all `n, H ≥ 1`; exponent below T15's for `n ≥ 2` |
| `three_log_sharp_beats_two_sided` | above the threshold the bound is strictly stronger than T14's `\|Λ\|⁷ ≥ 1 / (2^400 X⁶)` |

Here `sharpLevel n H = 20971520000 n³ H²` and `sharpExponent n H = 63600000 n³ H`.

First admissible bit lengths and exponents for other heights (script §D):

| `H` | `4` | `8` | `16` | `64` | `256` |
| --- | --- | --- | --- | --- | --- |
| first `n` | `128` | `133` | `138` | `149` | `159` |
| `log₂ E₁₇` there | `48.92` | `50.08` | `51.24` | `53.58` | `55.86` |

For `H = 4` the sharp window `10^105` covers every `n ≤ 1.4 · 10³¹`.

### Target B: cap-free and all-`m`

| Theorem | Statement |
| --- | --- |
| `three_log_baker_global_unconditional` | `d, e ≤ 2^H`, `4 ≤ H`, `m < 2^n`, `globalThreshold n H < m` ⟹ `(1/2)^(sharpExponent n H) ≤ \|Λ\|`. No cap on `n` or `H`. |
| `three_log_baker_global_log` | the same with `n = Nat.log 2 m + 1`, `H = Nat.clog 2 (max d e) + 4` |
| `collatz_ne_of_global_threshold`, `three_log_sunit_gap_global` | above the threshold `3^k d ≠ 2^m e`, and `min(3^k d, 2^m e) ≤ 2^E₁₇ · \|3^k d − 2^m e\|` |
| `three_log_liouville_all` | every `m, k`, `d, e ≥ 1`, `3^k d ≠ 2^m e` ⟹ `1 / X ≤ \|Λ\|`, `X = max(3^k d, 2^m e)` |
| `three_log_all_m_bits` | the same with `d, e ≤ 2^H` ⟹ `(1/2)^(m + H + 2) ≤ \|Λ\|` |
| `three_log_all_m_global` | every `m`, no threshold: the three regimes in one statement (below) |
| `three_log_all_m_uniform` | every `m`: `(1/2)^(E₁₇ + globalThreshold n H + H + 2) ≤ \|Λ\|` |

`globalThreshold n H` is `82 A² (H + 3)` if `A ≤ 10^105`, `12000 A² (H + 3)` if `A ≤ 10^3500`, and `4 A¹⁰ (H + 3)` otherwise, with `A = sharpLevel n H`. It is never below the sharp threshold (`globalThreshold_ge`) and equals it inside the sharp window (`globalThreshold_of_sharp_window`).

`three_log_all_m_global` proves, for every `m` and `k` with `3^k d ≠ 2^m e`:

1. `|Λ| ≥ 2^(−E₁₇)` if `m > globalThreshold n H`, and `|Λ| ≥ 2^(−(m + H + 2))` otherwise;
2. `|Λ|⁷ ≥ 1 / (2^400 X⁶)` whenever `X > 2^400 max(d, e)⁷` (T14's `inhomogeneous_three_log_two_sided`);
3. `|Λ| ≥ 1 / X` always.

A single `min` of the three bounds would be a trivial statement, because the Liouville bound `1 / X` alone already holds everywhere. The regime form keeps the information.

---

## 2. How it works

### 2.1 Which combination gives the reduction (script §A)

The script keeps leading-order degrees of the method as monomials `n^a H^b`. Gain per row is `K √L` for the keyed Schwarz lemma of T14 and `K L / 2` for the rank-keyed one. Cost per row is `L (ν + H ν₂) + K n`. The zero estimate needs `L · K · Θ < ν² ν₂` with `Θ ≈ 2 ν √ν₂`.

| Design | `L` | `ν` | `K` | `E` |
| --- | --- | --- | --- | --- |
| T15 baseline (keyed Schwarz, cubic box) | `n²` | `n⁶ H²` | `n⁷ H³` | `n⁸ H³` |
| short box only | `n²` | `n⁶ H` | `n⁷ H` | `n⁸ H` |
| rank-keyed Schwarz only | `n` | `n² H²` | `n² H³` | `n³ H³` |
| **T17: rank-keyed Schwarz + short box** | `n` | `n² H` | `n² H` | **`n³ H`** |
| hypothetical: T17 + `Θ = O(ν)` | `n` | `n H` | `n H` | `n² H` |
| hypothetical: T17 + eliminant without the factor `L` | `n` | `n H` | `n H` | `n² H` |

This is bookkeeping, not a proof; the first four rows match what the Lean proofs need, the last two are not proved. In the terms of the track prompt:

- **(ii) the analytic side gives the whole power of `n`.** The rank-keyed Schwarz lemma removes `n⁵`.
- **The short box gives the whole power of `H`.** It balances the `H`-carrying costs (`e/d` in the exponential, the columns, and the Liouville factor) against the `H`-free ones and removes `H²`.
- **(i) a sharper zero estimate is the next factor of `n`.** Either `Θ = O(ν)` or an eliminant without the factor `L` would give `n² H`. Neither is done here.
- **(iii) binomial normalisation changes only the constant.** It acts on the term `K n` (radii). At `(128, 4)` that term is `44.5%` of the budget (script §C), so the saving would be real but would not change a degree.

### 2.2 The rank-keyed Schwarz lemma (Section 1)

T14 bounds an interpolation determinant by counting, for each `T`, the Taylor modes of weight `< T`; there are `T (T + 1) / 2` of them for two variables. The Collatz rows are `x^a y^b exp(c (λ x + μ y))`: every frequency lies on the one line `λ x + μ y`. With `Ω = λ x + μ y` and `x = (Ω − μ y) / λ`, every mode of weight `< T` is a combination of `y^p Ω^i` with `p < J`, `i < T` (`fiber_mode_mem_span`), where `J > a + b`. The modes span at most `J T` dimensions.

`card_le_of_rows_mem_span` is the linear-algebra step: a nonsingular matrix has at most `d` rows in a `d`-dimensional subspace. `det_spanned_modes_le` and its two successors redo T14's expansion with a rank bound in place of a count. The vanishing order of the determinant becomes

`schwarzExponentFib J N W = Σ_{T=1..W} (N − J T)`, with `2 S + J W (W + 1) = 2 W N` when `J W ≤ N`.

On the balanced grid `J = 2K`, `N = 2 K W` this is `K W (W − 1)`, i.e. `(W − 1)/2` per row (`schwarzExponentFib_balanced`). T14's exponent is about `√(2N)` per row. With `W = K h₀` the gain is of order `K L` instead of `K √L`.

### 2.3 Analytic costs (Section 2)

`three_log_collatz_fibered_of_zero_estimate` charges exact row sums instead of the worst row:

- two independent radii, `Rad₁^(K₂ L C(K₁, 2)) · Rad₂^(K₁ L C(K₂, 2))`;
- exponential degrees centred at `h₀` (`L = 2 h₀`), so the exponential costs `Σ |l − h₀| = K₁ K₂ h₀²` frequencies in total, half of `h₀` per row, at the price of a column factor `(3^R₁ e^R₂ 2^R₃)^(h₀ N)`;
- the Liouville factor `d^(R₂ Σ l)` (`collatz_det_liouville`) instead of `(d^R₂)^(L N)`.

### 2.4 Short box and weak level (Sections 3 and 4)

`zero_estimate_box` is T15's planar zero estimate on `[0, ν) × [0, ν₂) × [0, ν)` with the number `lam` of box points on a line left as a hypothesis. `line_card_le_of_level` supplies `lam = B ν` from `NoSmallRelation k m A` with `4 ν² < B (A + 1)`: the dominant cross-product coordinate is split into `B` classes of width `A + 1`, and two points in one class give a relation of size at most `A`. T15 needs level `2 ν²` for `lam = ν`; the level drops by the factor `B`. Since `Θ ≈ 2 ν σ` with `σ = √ν₂`, any `B` well below `σ` is free in the count.

### 2.5 Budget and constants (Sections 5 and 6, script §B–C)

`fibered_budget` turns the budget into one inequality per pair of rows, in bits:

`2n + 6 + (2n + p)(K − 1) + h₀ (16 R₁ + 15 R₃) + h₀ H (12 R₂ + 8) ≤ 3 K h₀`,

with `q = 1/8`, radii `8 m (R₁ + R₃)` and `8 m (R₂ + 1)`, `64 (R₁ + R₃)(R₂ + 1) ≤ 2^p`, `3^10 ≤ 2^16` and `3^8 ≤ 2^13`. The engine `three_log_baker_fibered_engine` combines it with the zero-estimate count `2h₀ · 3(K − 1) · (B ν + 1 + Θ) < ν² ν₂`.

The instance is `h₀ = 2n`, `σ = 640 n`, `ν₂ = σ²`, `ν = H σ²`, `K = 10600000 n² H`, `B = 32 n`, `Θ = (2ν + 1)(σ + 1)`, `p = ⌊(2n + 2)/3⌋`, `A = 20971520000 n³ H²`. Then `E₁₇ = 3 K h₀ = 63600000 n³ H`. The two binding constant inequalities are

- budget: `(10 · 10600000 − 258 · 640²) n ≥ 2 · 10600000 + 408`, true for `n ≥ 66` (the threshold forces `n ≥ 85`);
- count: `12 · 10600000 · 538215042 < 640⁶`.

The script finds `10592605` as the smallest admissible `K`-constant for `σ = 640 n`, and `638` as the smallest admissible `σ`-constant with `B = 32 n`; the chosen values are round numbers just above. At `(128, 4)` the budget is used to `99.9%`: radii `44.5%`, powers of `3` `37.3%`, powers of `2^H` `15.4%`, column powers of `2` `2.5%`.

The exponent `p = ⌊(2n + 2)/3⌋` comes from `(64 (R₁ + R₃)(R₂ + 1))³ ≤ thr² < 2^(2n)`. This is the best exponent that follows from the threshold by degree comparison, and it is why the constant is `6.36 · 10⁷` and not the `3.66 · 10⁷` that the same design gives when `p` is negligible against `n` (script §B).

### 2.6 Cap-free and all-`m` (Section 7)

The non-degeneracy is the only place where a window enters. Inside a window `1/(c K)` through `N` it costs `m > c A² (H + 3)` (T16's `noSmallRelation_of_window`); with no window it costs `m > 4 A¹⁰ (H + 3)` (T15's `noSmallRelation_of_form_bounded`). `globalThreshold` picks the best source available at the level, and `three_log_baker_global_unconditional` is the case split. The Liouville bound is `log b − log a ≥ (b − a)/b ≥ 1/b` for integers `a < b`.

---

## 3. Limits

1. **Still far from any floor.** See §0: the best instance is `2^(−2^48.92)`. `t17_gap_to_floor` is the formal statement. Nothing here changes a circuit count or a cycle exclusion.
2. **A threshold remains.** The bound needs `m > 82 A² (H + 3) ≈ 3.6 · 10²² n⁶ H⁴ (H + 3)`. Below it only items 2 and 3 of `three_log_all_m_global` and the bit form `2^(−(m + H + 2))` apply; these are exponential in `n`, not polynomial.
3. **The cap-free theorem is not uniform in the threshold.** Above level `10^3500` the threshold is `4 A¹⁰ (H + 3)`, of degree `(30, 21)` in `(n, H)`. No window `1/(c K)` beyond `10^3500` is available in the repository; with one, `three_log_baker_sharp_of_window` applies directly.
4. **`three_log_all_m_uniform` is weak.** Its exponent contains `globalThreshold n H` itself. It is uniform and unconditional, and that is all.
5. **Degree `(3, 1)`, not `(1, 1)`.** Matveev-type theorems have shape `C · log m · log max(d, e)`, i.e. degree `(1, 1)`. Two powers of `n` remain. The model of §2.1 attributes one to the zero estimate (factor `L` in the eliminant, or `Θ ≈ 2 ν √ν₂`); the other needs a different auxiliary construction. The literature constant is not checked here.
6. **`H ≥ 4`** is inherited from T15's `form_facts`.
7. **No Feldman polynomials**, and the constant `63600000` is `1.7` times what the design gives asymptotically (§2.5).
8. **The model of §2.1 is heuristic.** The proved statements are the Lean theorems; the two "hypothetical" rows are targets, not results.

---

## 4. Wiring formulas

All statements are in namespace `Collatz.Theory.SharperThreeLogBaker`, with `Λ' = (m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d`, the same expression as in T14, T15 and T16.

1. **Sharp window.** `0 < d`, `0 < e`, `d ≤ 2^H`, `e ≤ 2^H`, `4 ≤ H`, `m < 2^n`, `sharpLevel n H ≤ 10^105`, `82 * sharpLevel n H ^ 2 * (H + 3) < m` ⟹ `(1/2)^(sharpExponent n H) ≤ |Λ'|` (`three_log_baker_sharp`).
2. **Drop-in for T16.** Replace `three_log_baker_window_sharp` by `three_log_baker_sharp_of_t16_hypotheses`: same hypotheses, exponent `sharpExponent n H`.
3. **Cap-free.** Same as 1 without the level hypothesis and with `globalThreshold n H < m` (`three_log_baker_global_unconditional`); closed form `three_log_baker_global_log`.
4. **Regime switch.** `three_log_all_m_global` needs only `3 ^ k * d ≠ 2 ^ m * e` and returns the three bounds; above the threshold the non-vanishing is free (`collatz_ne_of_global_threshold`).
5. **Moving shift.** `min (3^k d) (2^m e) ≤ 2^(sharpExponent n H) * |3^k d − 2^m e|` over `ℝ` (`three_log_sunit_gap_global`).
6. **Other parameters.** `three_log_baker_fibered_engine` takes `(K, h₀, ν, ν₂, Θ, B, A, p)` with `1 ≤ ν₂ ≤ ν < m`, `3 (H + 1) ≤ m`, `2 h₀ ν ≤ m`, `K² · 2h₀ ≤ 2^n`, `64 (2ν + 2h₀) ν₂ ≤ 2^p`, `(2ν + 1)² (2ν₂ + 1) ≤ 2 Θ²`, `4 ν² < B (A + 1)`, `NoSmallRelation k m A`, the count and the budget of §2.5, and returns `(1/2)^(3 * (K * h₀)) ≤ |Λ'|`.
7. **Pieces.** `det_exp_polynomial_fibered_add_error_le` (rank-keyed Schwarz bound for any rows with frequencies on one line), `threeLogZeroEstimate_collatz_box` (zero estimate with a free line bound), `line_card_le_abox_of_level` (line bound from a weak level), `fibered_budget` (budget in bits).

---

## 5. Suggested next steps

1. **Zero estimate.** Remove the factor `L` from the eliminant, or bring `Θ` down to `O(ν)`. By §2.1 either gives degree `(2, 1)`. The line bound of Section 4 already accepts any `lam`; the pair-counting step in `zero_estimate_box` is the place to change.
2. **Binomial normalisation.** Replace the monomials `x^a y^b` by binomial polynomials to cut the radii term (`44.5%` of the budget). This lowers the constant, and with it the first admissible `n`.
3. **A window beyond `10^3500`.** Any `TwoLogWindow c N` with larger `N` plugs into `three_log_baker_sharp_of_window` and removes the `A¹⁰` branch of `globalThreshold` up to `N`.
4. **Threshold.** The level `A ≈ 4 ν² / B` is quadratic in `ν`. A zero estimate that needs non-degeneracy only at level `O(ν)` would bring the threshold from degree `(6, 5)` to about `(4, 3)`.
5. **Core reconciliation.** Register the module in `Collatz.lean`, and consider replacing the T16 instance in Wave 16D's `t16_three_log_bit_loss_wall` family by the T17 wall (`n ≥ 128`, `E > 2^48`).
