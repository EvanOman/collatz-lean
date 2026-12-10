# Wave 21E — Exact Independence & Moments (`E = 2K`, `Var = 2K`) of Syracuse Valuations, Two-Sided Exponential Drift Concentration (`(3/4)^K` vs. `(5/4)^K`), and Almost-All Bounded Peak Glides (`≤ n^{1+ε}`) Before Dropping Below `n^{4/5}` on Frozen `Collatz.iter`

## Summary

Wave 21E delivers **12 kernel-verified public theorems** in `Collatz/Wave21/SyracuseConcentrationAndBoundedGlides.lean`, backed by pure-Python exact `int`/`Fraction` verification in `scripts/wave21_21e.py` (**0.27 s** wall time, **12.25 MiB** peak RSS):

- **`Collatz/Wave21/SyracuseConcentrationAndBoundedGlides.lean`:** Verified via single-file `lake env lean` under `MemoryMax=12G` in **74.49 s** wall time and **7.42 GiB** peak RSS (`7,784,568 KB`), exit status `0`, zero warnings, zero `sorry` / `admit` / `native_decide` / custom `axiom`, strictly targeted pre-built import (`import Collatz.Wave19.TaoSyracuseMarkovAndLogDensity`, zero monolithic `import Mathlib`), and all **12/12** public theorems audited via EOF `#print axioms` as `[propext, Classical.choice, Quot.sound]`.

Built directly on frozen `Collatz.Statement` (`Collatz.iter`), Wave 18D (`Collatz.Wave18.SeventyFourPinningAndEscapeDecay`), Wave 19A (`Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes`), and Wave 19E (`Collatz.Wave19.TaoSyracuseMarkovAndLogDensity`), Wave 21E proves three orthogonal milestones with zero measure theory and pure finite sums:

1. **Pillar 1 — Exact Lagarias–Weiss (1992) Independence, Mean `2K`, Variance `2K`, Upper-Tail Chernoff & Two-Sided Exponential Concentration (`3n + 1` & `5n + 1`):**
   - `syracuse_valuations_exact_joint_and_pairwise_indep`: Exact geometric cylinder measure `geomProb pat = 2^{-pat.sum}` matching exact odd-residue densities on `Finset.range (2^M)` for every odd multiplier `c`, exact product factorization `geomProb (pat₁ ++ pat₂) = geomProb pat₁ * geomProb pat₂`, finite-modulus prefix/suffix independence, exact conditional single-step marginal `2^{-a}`, exact pairwise independence at arbitrary steps `i < k`, and exact truncated single-step marginal count `syrShortCount c i (M - a)`.
   - `syracuse_valuation_sum_exact_pmf`: Exact negative-binomial PMF directly on odd classes mod `2^{M + 1}`: `#{j < 2^M : syrCValSum c (2j + 1) K = S} = C(S - 1, K - 1) * 2^{M - S}` for all `1 ≤ K ≤ S ≤ M`.
   - `syracuse_exact_moments_mean_and_variance`: Exact finite-modulus mean and variance identities directly on `Fin (2^M)`, closed-form exponential tails `≤ 2K · (3/4)^M` and `≤ M^2 · (3/4)^M` for all `M ≥ 8(K + 1)`, and exact convergence `E[S_K] → 2K`, `Var(S_K) → 2K`.
   - `syracuse_upper_tail_chernoff_bound`: Missing upper-tail companion to Wave 18D/19A (`syrLongCount c K M = 2^M - syrShortCount c K M = ∑_{j < K} C(M, j)`), general rational-slope exponential decay `≤ ρ^K` (`a / b > 2`), sharp analytical `a = 2b + 1` family (`exp(-K / (4(b + 1)))`), and concrete `5/2` certificate (`≤ (24/25)^K`).
   - `syracuse_two_sided_concentration`: Two-sided exponential concentration of `syrCValSum c (2j + 1) K` in `((2 - δ)K, (2 + δ)K)` for every rational `δ = p / q ∈ (0, 1)` on both `3n + 1` and `5n + 1`, with concrete `2 · (24/25)^K` certificate at `δ = 1/2`.

2. **Pillar 2 — Exact Two-Sided Trajectory Drift Law of Large Numbers (`(3/4)^K` vs. `(5/4)^K`) on `{1, ..., N}`:**
   - `syracuse_general_affine_and_carry`: Exact affine decomposition `2^{S_K} · syrCIter c K n = c^K · n + syrCCarry c n K` and uniform carry upper bound `(c - 2) · syrCCarry c n K ≤ 2^{S_K - K} (c^K - 2^K)` for every odd `c ≥ 3`.
   - `syracuse_two_sided_drift_lln_3n1`: For every `b ≥ 2` (`δ = 1/b`), at scale `r = ⌊(log₂ N - 1) / (2b + 1)⌋`, `K = b · r`, all but `O(N^{1 - η})` odd integers `n ∈ {1, ..., N}` satisfy both the affine and pure-power two-sided drift inequalities `(3^K / 2^{(2b + 1) r}) · n ≤ syrIter K n ≤ (3^K / 2^{(2b - 1) r}) · n`.
   - `syracuse_two_sided_drift_separation_3n1_vs_5n1`: At scale `r = ⌊(log₂ N - 1) / 35⌋`, `K = 17 · r` (`b = 17`), `1 - O(N^{-η})` of all odd integers `n ∈ {1, ..., N}` simultaneously satisfy exponential decay `(3/5)^K · n < syrIter K n < (4/5)^K · n` on `3n + 1` AND exponential growth `(6/5)^K · n < syr5Iter K n < (3/2)^K · n` on `5n + 1`.

3. **Pillar 3 — Almost-All Bounded Peak Glides (`≤ n^{1 + ε}`) Before Dropping Below `n^{4/5}` (Sharp Almost-All Converse to Wave 19D's `unbounded_collatz_glide_ratio`):**
   - `syrIter_intermediate_iter_bound`: Every intermediate frozen `Collatz.iter t n` between consecutive odd Syracuse iterates `x_j = syrIter j n` satisfies `Collatz.iter t n ≤ 3 · x_j + 1`, plus exact deterministic growth envelope `2^j · (syrIter j n + 1) ≤ 3^j · (n + 1)`.
   - `almost_all_korec_4_5_with_peak_6_5`: Explicit power-saving bound for ALL `N ≥ 1` (covering BOTH even and odd `n ∈ Icc 1 N`):
     $$\text{boundedPeakBadCount}\; 4\; 5\; 6\; 5\; N \;\le\; 12 \cdot N^{24999/25000}.$$
   - `almost_all_bounded_glide_arbitrary_eps` & `almost_all_bounded_glide_before_korec_drop`: For EVERY peak exponent `a / b > 1` (`0 < b < a`) and EVERY Korec exponent `p / q > log₂(3)/2` (`0 < q`, `3^q < 2^{2p}`), the exceptional set failing `DropsWithBoundedPeak p q a b n` directly on frozen `Collatz.iter` obeys an explicit power-saving bound `≤ C · N^{1 - η}`, has natural density `0` (`HasNatDensityZero`), and has logarithmic density `0` (`HasLogDensityZero`).

---

## Pillar 1 — Exact Independence, Moments & Two-Sided Concentration

### 1. Exact Negative-Binomial PMF & Algebraic Moment Identities

Using `2^{S + 1}`-periodicity of `syrCValSum c n K ≤ S` (`card_short_sum_lift_21e`) and Wave 18D's exact binomial identity `syrShortCount c K S = ∑_{s=K}^S C(s - 1, K - 1) 2^{S - s}`, taking the finite difference `S` minus `S - 1` yields the exact odd-residue PMF for every odd multiplier `c` and `1 ≤ K ≤ S ≤ M`:
$$\#\{j < 2^M : S_K(2j + 1) = S\} = \binom{S - 1}{K - 1} 2^{M - S}.$$

Applying the binomial absorption identities `S · C(S - 1, K - 1) = K · C(S, K)` and `S(S + 1) · C(S - 1, K - 1) = K(K + 1) · C(S + 1, K + 1)` together with the Pascal tail identity `Q(K + 1, M + 1) = Q(K, M) + C(M, K) / 2^{M + 1}` (where `Q(K, M) = 2^{-M} ∑_{j < K} C(M, j)`) gives exact closed-form finite-modulus moments on `Fin (2^M)` with zero approximation:
$$\text{syrTruncMean}(c, K, M) = 2K \bigl(1 - Q(K + 1, M + 1)\bigr),$$
$$\text{syrTruncVar}(c, K, M) = 2K - 2K \cdot Q(K + 1, M + 1) - K (M + 1 - 2K) \frac{\binom{M}{K}}{2^M}.$$
For every `M ≥ 8(K + 1)`, evaluating the upper-tail parameter Chernoff bound at `s = 1/4` (`4 · (5/8)^8 ≤ (3/4)^8`) certifies:
$$0 \le 2K - \text{syrTruncMean}(c, K, M) \le 2K \cdot \left(\frac{3}{4}\right)^M, \qquad 0 \le 2K - \text{syrTruncVar}(c, K, M) \le M^2 \cdot \left(\frac{3}{4}\right)^M.$$

### 2. Symmetric Upper-Tail Chernoff Duality

On `Finset.range (2^M)`, the upper tail `S_K(2j + 1) ≥ M` has exact density `Q(K, M - 1)`. For any `s ∈ (0, 1]`, `s^{K - 1} ∑_{j < K} C(M - 1, j) ≤ (1 + s)^{M - 1}` and `2s / (1 + s) ≤ 1` directly yield the exact mirror of Wave 18D/19A's lower-tail bound without losing a factor of `2`:
$$\frac{\text{syrLongCount}(c, K, M)}{2^M} \le \frac{\text{syrUpperCount}(c, K, M)}{2^M} = Q(K, M - 1) \le \frac{((1 + s)/2)^M}{s^K}.$$

- **General slope `a / b > 2`:** Optimal `s = b / (a - b) ∈ (0, 1)` gives strict log-convexity decay `ρ^K` (`0 < ρ < 1`).
- **Sharp analytical family `a = 2b + 1` (`b ≥ 1`):** Setting `s = b / (b + 1)` yields `R = (1 - 1/(2(b + 1))) (1 + 1/(4b(b + 1)))^b ≤ exp(-1 / (4(b + 1)))`, so `(upperFrac)^b ≤ exp(-K / (4(b + 1)))`.
- **Concrete two-sided `δ = 1/2` certificate:** At `3/2` (`t = 2`, `R = 27/32 < (24/25)^2`) and `5/2` (`s = 2/3`, `R = 3125/3456 < (24/25)^2`), the two-sided failure fraction outside `(3K/2, 5K/2)` is `≤ 2 · (24/25)^K`.

---

## Pillar 2 — Two-Sided Trajectory Drift LLN & `3n + 1` vs. `5n + 1` Separation

For every odd multiplier `c ≥ 3` and odd `n`, induction gives the exact affine carry bound `(c - 2) · syrCCarry c n K ≤ 2^{S_K - K} (c^K - 2^K)`, whence:
$$\frac{c^K}{2^{S_K}} n \le \text{syrCIter}\; c\; K\; n \le \frac{c^K}{2^{S_K}} n + \left(\frac{c}{2}\right)^K.$$

At scale `r = ⌊(log₂ N - 1) / (2b + 1)⌋`, `K = b · r`, `M_lo = (2b - 1) r`, `M_hi = (2b + 1) r`:
- Both `S_K ≤ M_lo` and `S_K > M_hi` are `2^{M + 1}`-periodic with `2^{M_hi + 1} ≤ N`, so each fails on `O(N^{1 - η})` odd integers `n ∈ {1, ..., N}`.
- Whenever `M_lo < S_K ≤ M_hi` and `n ≥ 2 · 2^{(b - 1) r}` (dropping at most `2^{(b - 1) r} ≤ N^{1/2}` small odd integers), `S_K ≥ M_lo + 1` splits `(c^K / 2^{S_K}) n + (c / 2)^K` into two halves each `≤ (1/2) (c^K / 2^{M_lo}) n`, absorbing the carry cleanly into the pure-power bound `(c^K / 2^{M_hi}) n < syrCIter c K n ≤ (c^K / 2^{M_lo}) n`.
- Specializing to `b = 17` (`r = ⌊(log₂ N - 1) / 35⌋`, `K = 17 r`), the four exact inequalities `2^{35} < 5^{17}`, `15^{17} < 2^{67}`, `2 · 24^{17} < 25^{17}`, and `10^{17} < 3^{17} · 2^{33}` certify simultaneous `1 - O(N^{-η})` separation on `{1, ..., N}`:
  $$\left(\frac{3}{5}\right)^K n < \text{syrIter}\; K\; n < \left(\frac{4}{5}\right)^K n \qquad \text{and} \qquad \left(\frac{6}{5}\right)^K n < \text{syr5Iter}\; K\; n < \left(\frac{3}{2}\right)^K n.$$

---

## Pillar 3 — Almost-All Bounded Peak Glides Before Dropping Below `n^{4/5}`

While Wave 19D proved `unbounded_collatz_glide_ratio` (Mersenne starts `2^m - 1` climb arbitrarily high before dropping), Wave 21E proves the sharp almost-all converse directly on frozen `Collatz.iter`:

1. **Intermediate Step Control:** Every single Syracuse step satisfies `Collatz.iter u x ≤ 3x + 1` for all `u ≤ syrVal x + 1`, and `2^j (syrIter j n + 1) ≤ 3^j (n + 1)` deterministically for all odd `n` and `j ≥ 0`.
2. **Two-Regime Peak Control (`0 ≤ j < K`):** For odd `n ∈ [2^{L/2}, X]` (`L = ⌊log₂ X⌋`):
   - **Deterministic small-`j` regime (`0 ≤ j < j₀ = ⌊((a - b)(L / 2) - 3b) / b⌋`):** `6^b · (3/2)^{b j} ≤ 2^{3b + bj} ≤ n^{a - b}` guarantees `(3 · syrIter j n + 1)^b ≤ n^a` with **zero exceptions**.
   - **Chernoff-bounded medium/large-`j` regime (`j₀ ≤ j < K`):** Choosing `b_K ≥ 3` ensures `(8j)/5 ≤ M` (`2^{(8j)/5 + 1} ≤ X`) for every `j < K`. Whenever `syrValSum n j > ⌊8j / 5⌋`, `3^j ≤ 2^{S_j}` and `(3/2)^j ≤ 2^{L/2} ≤ n` force `syrIter j n < 2n`, hence `3 · syrIter j n + 1 ≤ 6n ≤ n^{a/b}`. Union-bounding Wave 19A's `8/5` Chernoff bound (`≤ (24/25)^j`) over `j ∈ [j₀, K)` gives total exceptional count `≤ 25 · (24/25)^{j₀} · X = O(X^{1 - η})`.
3. **Even-to-Odd Dyadic Lifting:** For any `n = 2^v m` (`m` odd), the first `v` Collatz steps are strictly decreasing halvings (`≤ n ≤ n^{a/b}`), so `DropsWithBoundedPeak p q a b m` implies `DropsWithBoundedPeak p q a b n`. Summing the odd bound over `j = 0, ..., ⌊log₂ N⌋` lifts to ALL `n ∈ {1, ..., N}` with factor `4`.
4. **Concrete `4/5` Drop with `6/5` Peak:** At `(p, q, a, b) = (4, 5, 6, 5)` (`b_K = 64`, `L ≥ 20,321`, `j₀ ≥ L / 11`), the peak union bound `25 · (24/25)^{j₀}` is exponentially smaller than `X^{-1/25000}`, preserving Wave 19A's exact exponent `24999 / 25000` with explicit constant `C = 12` for every `N ≥ 1`.

---

## Theorem & Verification Audit

| # | Public Theorem | Pillar | Axioms |
|---:|---|---|---|
| 1 | `syracuse_valuations_exact_joint_and_pairwise_indep` | Pillar 1 | `[propext, Classical.choice, Quot.sound]` |
| 2 | `syracuse_valuation_sum_exact_pmf` | Pillar 1 | `[propext, Classical.choice, Quot.sound]` |
| 3 | `syracuse_exact_moments_mean_and_variance` | Pillar 1 | `[propext, Classical.choice, Quot.sound]` |
| 4 | `syracuse_upper_tail_chernoff_bound` | Pillar 1 | `[propext, Classical.choice, Quot.sound]` |
| 5 | `syracuse_two_sided_concentration` | Pillar 1 | `[propext, Classical.choice, Quot.sound]` |
| 6 | `syracuse_general_affine_and_carry` | Pillar 2 | `[propext, Classical.choice, Quot.sound]` |
| 7 | `syracuse_two_sided_drift_lln_3n1` | Pillar 2 | `[propext, Classical.choice, Quot.sound]` |
| 8 | `syracuse_two_sided_drift_separation_3n1_vs_5n1` | Pillar 2 | `[propext, Classical.choice, Quot.sound]` |
| 9 | `syrIter_intermediate_iter_bound` | Pillar 3 | `[propext, Classical.choice, Quot.sound]` |
| 10 | `almost_all_korec_4_5_with_peak_6_5` | Pillar 3 | `[propext, Classical.choice, Quot.sound]` |
| 11 | `almost_all_bounded_glide_arbitrary_eps` | Pillar 3 | `[propext, Classical.choice, Quot.sound]` |
| 12 | `almost_all_bounded_glide_before_korec_drop` | Pillar 3 | `[propext, Classical.choice, Quot.sound]` |

### Verification Commands & Resource Metrics
- **Python exact verification:** `timeout 30 /usr/bin/time -v python3 scripts/wave21_21e.py` — exit `0`, **0.27 s** wall time, **12.25 MiB** (`12,544 KB`) peak RSS.
- **Lean single-file kernel verification:** `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean Collatz/Wave21/SyracuseConcentrationAndBoundedGlides.lean` — exit `0`, **74.49 s** wall time, **7.42 GiB** (`7,784,568 KB`) peak RSS, zero warnings, 12/12 public theorems audited cleanly.
