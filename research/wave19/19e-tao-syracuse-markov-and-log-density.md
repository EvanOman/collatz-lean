# Wave 19E — Tao (2022)'s Exact `3`-Adic Syracuse Markov Chain (`m`-Step Nilpotent Mixing & Stationary Measure `μ_m` on `ℤ / 3^m ℤ`) + Exact Logarithmic-Density Calculus & Scaling Invariance

## Summary

Wave 19E delivers **15 kernel-verified public theorems** in `Collatz/Wave19/TaoSyracuseMarkovAndLogDensity.lean` (2,466 lines; verified via single-file `lake env lean` under a 12 GiB memory cap in **40.17 s** wall time, **7.13 GiB** peak RSS, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms, and all 15/15 public theorems audited via `#print axioms` as exact subsets of `[propext, Classical.choice, Quot.sound]`), backed by exact `int`/`Fraction` verification in `scripts/wave19_19e.py` (**0.53 s** wall time, **13.1 MiB** peak RSS).

Built directly on Wave 18D (`Collatz.Wave18.SeventyFourPinningAndEscapeDecay`) and Wave 19A (`Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes`) using a single targeted import (zero monolithic `import Mathlib`, zero measure theory, pure finite sums over `ℚ` and `ℝ`), Wave 19E establishes two completely orthogonal pillars:

1. **Pillar 1 — Tao (2022)'s Exact `3`-Adic Syracuse Markov Chain on `ℤ / 3^m ℤ`:**
   - **Exact `3`-adic forgetfulness (`syr_mod_three_pow_forgetful`):** For every `m ≥ 1`, `K ≥ m`, and odd `n`, `2 ^ (syrValSum n K) * syrIter K n ≡ syrCarry n K [MOD 3 ^ m]`, `¬ (3 ∣ syrIter K n)`, and any two odd integers with equal valuation prefixes `syrValVec n₁ K = syrValVec n₂ K` satisfy `syrIter K n₁ ≡ syrIter K n₂ [MOD 3 ^ m]`, completely independent of `n₁, n₂ mod 3^m`.
   - **Exact finite-sum rational Markov operator `P_m` (`two_pow_ord3_modEq`, `syr_markov_stochastic`):** Using the exact multiplicative period `ord3 m = 2 * 3 ^ (m - 1)` (`2 ^ ord3 m ≡ 1 [MOD 3 ^ m]`), the infinite geometric transition series collapses to the exact finite rational sum `syrTransProb m x y : ℚ` on `Fin (3 ^ m)`, proven stochastic (`≥ 0`, row sums `= 1`) with zero mass on multiples of `3`.
   - **Exact `m`-step nilpotent mixing & unique stationary measure `μ_m` (`tao_syracuse_markov_m_step_mixing`):** For every `m ≥ 1` and EVERY distribution `ν : Fin (3 ^ m) → ℚ` with `∑ x, ν x = 1`, `syrMarkovIter m m ν = taoMu m` (and `syrMarkovIter m K ν = taoMu m` for all `K ≥ m`), establishing `taoMu m` as the unique stationary distribution of `P_m`.
   - **Closed-form `μ_1`, `μ_2` & strict non-uniformity (`tao_stationary_measure_mod_3_and_9_explicit`):**
     - `m = 1` (`mod 3`): `taoMu 1 = (0, 1/3, 2/3)` (exact `2 : 1` bias; 1-step mixing).
     - `m = 2` (`mod 9`): `taoMu 2 = (0, 8/63, 16/63, 0, 11/63, 4/63, 0, 2/63, 22/63)` — all six unit classes in `(ℤ / 9 ℤ)^×` have distinct probabilities, with an `11 : 1` ratio between `8 mod 9` (`22/63`) and `7 mod 9` (`2/63`), proving rigorously why Syracuse orbits break `mod 9` equidistribution.
   - **Finite-`N` convergence on actual odd integers (`syracuse_odd_density_converges_to_tao_mu`, `syracuse_one_step_two_thirds_mod_three`):** For every `m ≥ 1`, `r : Fin (3 ^ m)`, and `ε > 0`, the empirical fraction of odd `n ∈ Icc 1 N` with `syrIter m n % 3 ^ m = r.val` converges to `(taoMu m r : ℝ)`. In particular, at `m = 1`, the odd natural densities of `{n : syr n % 3 = r}` are exactly `0, 1/3, 2/3` for `r = 0, 1, 2`.
   - **Exact `5n + 1` comparison (`five_n_plus_one_stationary_measure_mod_5`):** On `syr5`, 1-step forgetfulness yields the exact `8 : 4 : 2 : 1` geometric stationary distribution `(0, 1/15, 2/15, 8/15, 4/15)` on `ℤ / 5 ℤ`, with finite-`N` odd natural density convergence certified for all `r : Fin 5`.

2. **Pillar 2 — Exact Logarithmic-Density Calculus, Tao Scaling Invariance & Lifting Terras–Korec:**
   - **Elementary harmonic bounds (`harmonic_growth_bounds`):** Purely via dyadic block grouping, `1 + k / 2 ≤ harmonic (2 ^ k)`, explicit divergence `harmonic N → ∞`, doubling shift `harmonic (2 * N) - harmonic N ≤ 1`, and general multiplicative shift `harmonic (c * N) - harmonic N ≤ harmonic c` (`c ≥ 1`).
   - **Finite Abel summation & density lift (`abel_partial_summation_logWeight`, `natural_density_zero_implies_log_density_zero`):** Exact identity `logWeight P N = A(N) / N + ∑_{n=1}^{N-1} A(n) / (n (n + 1))` immediately yields `HasNatDensityZero P → HasLogDensityZero P`.
   - **Terras–Korec lifted to logarithmic density (`terras_and_korec_log_density_zero`):** Directly on frozen `Collatz.iter`, both `{n : ¬ HasFiniteStoppingTime n}` and every Korec exceptional set `{n : ¬ DropsBelowPower p q n}` (`0 < q`, `3 ^ q < 2 ^ (2 * p)`) have `HasLogDensityZero`.
   - **Multiplicative scaling invariance & `Collatz.iter` stability (`log_density_multiplicative_scaling_invariance`, `log_density_zero_even_preimage`, `log_density_zero_collatz_step_preimage`):** Exact dilation identity `logWeight (fun m => c ∣ m ∧ P (m / c)) (c * N) = (1 / c) * logWeight P N`, bidirectional invariance `HasLogDensityZero P ↔ HasLogDensityZero (fun m => c ∣ m ∧ P (m / c))`, and exact backward stability `HasLogDensityZero P → ∀ k, HasLogDensityZero (fun n => P (Collatz.iter k n))`.

---

## Pillar 1 — Tao (2022)'s Exact `3`-Adic Syracuse Markov Chain

### Proof Architecture

1. **Modular Lift & `m`-Step Nilpotent Collapse:**
   Using `2 ^ ord3 m ≡ 1 [MOD 3 ^ m]` (proved by induction via `(1 + 3^(k+1) q)^3 ≡ 1 [MOD 3^(k+2)]`), each valuation `a ∈ Icc 1 (ord3 m)` acts deterministically on `Fin (3 ^ m)` via
   $$\mathrm{stepMap}\ m\ a\ x \;=\; 2^{\mathrm{ord3}(m) - a} (3 x + 1) \bmod 3^m,$$
   with probability weight `stepW m a = 2^(ord3 m - a) / (2^(ord3 m) - 1)`. Because multiplication by `3` gains one `3`-adic digit at every step,
   $$x_1 \equiv x_2 \pmod{3^j} \;\Longrightarrow\; \mathrm{stepMap}\ m\ a\ x_1 \equiv \mathrm{stepMap}\ m\ a\ x_2 \pmod{3^{\min(m, j + 1)}}.$$
   Inducting on `k` via linearity of `syrMarkovIter m k` proves `x₁ ≡ x₂ [MOD 3^(m - k)] → syrMarkovIter m k (δ_{x₁}) = syrMarkovIter m k (δ_{x₂})`. At `k = m`, `3^0 = 1` erases the initial state completely, forcing every probability distribution `ν` to collapse to `taoMu m` in exactly `m` steps.

2. **Exact Closed-Form Stationary Measures (`m = 1, 2` and `5n + 1` Control):**

| Residue `r` | `taoMu 1` (`mod 3`) | `taoMu 2` (`mod 9`) | `syr5Mu` (`5n + 1 mod 5`) |
| ---: | :---: | :---: | :---: |
| `0` | `0` | `0` | `0` |
| `1` | `1 / 3` | `8 / 63` | `1 / 15` |
| `2` | `2 / 3` | `16 / 63` | `2 / 15` |
| `3` | — | `0` | `8 / 15` |
| `4` | — | `11 / 63` | `4 / 15` |
| `5` | — | `4 / 63` | — |
| `6` | — | `0` | — |
| `7` | — | `2 / 63` | — |
| `8` | — | `22 / 63` | — |

   Notice the exact `mod 3` marginal check on `taoMu 2`: `(8 + 11 + 2) / 63 = 21 / 63 = 1 / 3` on `r ≡ 1 (mod 3)`, and `(16 + 4 + 22) / 63 = 42 / 63 = 2 / 3` on `r ≡ 2 (mod 3)`. In `scripts/wave19_19e.py`, empirical odd-integer distributions up to `N = 100,000` match `taoMu 1`, `taoMu 2`, and `syr5Mu` to max error `6.7 × 10⁻⁵`, `3.6 × 10⁻⁴`, and `3.3 × 10⁻⁵`, respectively.

3. **Finite-`N` Convergence via `(b, q)` Product Factorization:**
   Unfolding `taoMu m r` expresses it as `∑_{b : Fin m → Fin L, evalVec m b x₀ = r} ∏_i stepW m (b i + 1)`. Parameterizing bounded `m`-step valuation vectors by `(b, q) : (Fin m → Fin L) × (Fin m → Fin T)` with `a_i = q_i * L + b_i + 1` (sum `≤ M = m * T * L`), Wave 18D's `syracuse_prefix_residue_count` implies every full block of `2^M` odd integers contains exactly `2^(M - S(b, q))` integers realizing `(b, q)`. Factoring the sum over `q` via `Fintype.prod_sum` and finite geometric sums sandwiches every `2^M`-block count in `[α · taoMu m r · 2^M, (α · taoMu m r + (1 - α)) · 2^M]` where `α = (1 - 2^(-T L))^m ≥ 1 - m / 2^(T L)`. Choosing `T` so `1 - α ≤ ε / 2` and `N` large enough that `2^M / oddCount N < ε / 2` gives uniform convergence to `taoMu m r`.

### Pillar 1 Formalized Theorems

| Theorem | Exact Mathematical Statement |
| :--- | :--- |
| `syr_mod_three_pow_forgetful` | For `m ≥ 1`, `K ≥ m`, odd `n`: `2^(syrValSum n K) * syrIter K n ≡ syrCarry n K [MOD 3^m]`, `¬ (3 ∣ syrIter K n)`, and equal `syrValVec · K` implies `syrIter K n₁ ≡ syrIter K n₂ [MOD 3^m]`. |
| `two_pow_ord3_modEq` | For `m ≥ 1`: `2 ^ ord3 m ≡ 1 [MOD 3 ^ m]` and `2 ^ ord3 m % 3 ^ m = 1`, where `ord3 m = 2 * 3 ^ (m - 1)`. |
| `syr_markov_stochastic` | For `m ≥ 1`, `x : Fin (3 ^ m)`: `0 ≤ syrTransProb m x y`, `∑ y, syrTransProb m x y = 1`, and `3 ∣ y.val → syrTransProb m x y = 0`. |
| `tao_syracuse_markov_m_step_mixing` | For `m ≥ 1`: `taoMu m` is a probability distribution supported off `3 ∣ y`, `syrMarkovIter m m ν = taoMu m` for every `ν` with `∑ ν = 1`, `syrMarkovStep m (taoMu m) = taoMu m`, uniqueness of stationary distribution, and `syrMarkovIter m K ν = taoMu m` for all `K ≥ m`. |
| `tao_stationary_measure_mod_3_and_9_explicit` | Exact `taoMu 1 = (0, 1/3, 2/3)`, exact `taoMu 2 = (0, 8/63, 16/63, 0, 11/63, 4/63, 0, 2/63, 22/63)`, and strict non-uniformity on `(ℤ / 9 ℤ)^×` (`7` vs. `8`). |
| `syracuse_odd_density_converges_to_tao_mu` | For every `m ≥ 1`, `r : Fin (3 ^ m)`, `ε > 0`, `∃ N₀, ∀ N ≥ N₀, |syrOddResidueCount m r N / oddCount N - taoMu m r| < ε`. |
| `syracuse_one_step_two_thirds_mod_three` | Concrete `m = 1` corollary: exact count `0` on `0 mod 3`, odd natural density `1 / 3` on `1 mod 3`, and odd natural density `2 / 3` on `2 mod 3`. |
| `five_n_plus_one_stationary_measure_mod_5` | For `syr5`: `¬ (5 ∣ syr5 n)`, `(2^(syr5Val n) * syr5 n) % 5 = 1`, exact `syr5Mu = (0, 1/15, 2/15, 8/15, 4/15)` summing to `1`, `0` count on `0 mod 5`, and finite-`N` odd density convergence for all `r : Fin 5`. |

---

## Pillar 2 — Exact Logarithmic-Density Calculus & Tao Scaling Invariance

### Proof Architecture

1. **Why Logarithmic Density Matters for Collatz:**
   Natural density is distorted under the Collatz map's multiplicative rescalings (`n ↦ n / 2` and `n ↦ 3n + 1`), whereas harmonic weight `∑_{n ∈ E} 1/n` scales cleanly under every dilation `n ↦ c · n` (`logWeight (c ∣ m ∧ P (m/c)) (c * N) = (1 / c) * logWeight P N`) while the denominator `harmonic (c * N)` shifts by at most `harmonic c = O(1)` (negligible compared to `harmonic N → ∞`).
2. **Exact `Collatz.iter` Backward Stability:**
   Splitting `{n ∈ Icc 1 N : P (Collatz.step n)}` into even `n = 2m` (handled directly by `c = 2` dilation invariance) and odd `n` mapped injectively via `n ↦ 3n + 1` (with `1/n ≤ 4 / (3n + 1)` for `n ≥ 1`, yielding `logWeight (odd) N ≤ 4 * logWeight P (3 * N + 1)` and `harmonic (3 * N + 1) ≤ harmonic N + harmonic 4`) proves `HasLogDensityZero P → HasLogDensityZero (fun n => P (Collatz.step n))`, and induction immediately yields stability under every iterate `Collatz.iter k`.

### Pillar 2 Formalized Theorems

| Theorem | Exact Mathematical Statement |
| :--- | :--- |
| `harmonic_growth_bounds` | `1 + k / 2 ≤ harmonic (2 ^ k)`, explicit divergence `∀ B, ∃ N₀, ∀ N ≥ N₀, B ≤ harmonic N`, `harmonic (2 * N) - harmonic N ≤ 1`, and `∀ c ≥ 1, harmonic (c * N) - harmonic N ≤ harmonic c`. |
| `abel_partial_summation_logWeight` | For `N ≥ 1`: `logWeight P N = A(N) / N + ∑_{n=1}^{N-1} A(n) / (n * (n + 1))`. |
| `natural_density_zero_implies_log_density_zero` | `HasNatDensityZero P → HasLogDensityZero P`. |
| `terras_and_korec_log_density_zero` | Both `fun n => ¬ HasFiniteStoppingTime n` and `fun n => ¬ DropsBelowPower p q n` (`0 < q`, `3 ^ q < 2 ^ (2 * p)`) satisfy `HasLogDensityZero`. |
| `log_density_multiplicative_scaling_invariance` | For `c ≥ 1`: `logWeight (fun m => c ∣ m ∧ P (m / c)) (c * N) = (1 / c) * logWeight P N` and `HasLogDensityZero P ↔ HasLogDensityZero (fun m => c ∣ m ∧ P (m / c))`. |
| `log_density_zero_even_preimage` | `HasLogDensityZero P → HasLogDensityZero (fun m => m % 2 = 0 ∧ P (m / 2))`. |
| `log_density_zero_collatz_step_preimage` | `HasLogDensityZero P → HasLogDensityZero (fun n => P (Collatz.step n)) ∧ ∀ k, HasLogDensityZero (fun n => P (Collatz.iter k n))`. |

---

## Verification & Hygiene Audit

- **Lean kernel check:** `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean Collatz/Wave19/TaoSyracuseMarkovAndLogDensity.lean` → **exit 0**, **40.17 s** wall time, **7.13 GiB** peak RSS (`7,479,060 KiB`), **0 errors**, **0 warnings**.
- **Axiom audit (`#print axioms` on all 15/15 public theorems):** Every single public theorem depends strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).
- **Python exact verification:** `timeout 30 python3 scripts/wave19_19e.py` → **exit 0**, **0.53 s** wall time, **13.1 MiB** peak RSS (`13,432 KiB`).
- **Immutability & hygiene:** Zero edits to `Collatz/Statement.lean`, `Collatz.lean`, `research/LEDGER.md`, or any existing module; zero `sorry`, `admit`, `axiom`, or `native_decide`; zero local paths or private strings.
