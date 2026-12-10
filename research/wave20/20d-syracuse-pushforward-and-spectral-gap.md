# Wave 20D — Uniform Pointwise Spectral Gap (`≤ 1 / √3`) & Monotone Primitive Decay for Tao's `ℤ₃` Measure + Exact Syracuse Cylinder AP Bijection, Pushforward Multiplicity Law & Korec Entropy Wall

## Summary

Wave 20D delivers **9 kernel-verified public theorems** in `Collatz/Wave20/SyracusePushforwardAndSpectralGap.lean` (verified via single-file `lake env lean` under a 12 GiB memory cap in **47.05 s** wall time, **7.18 GiB** (`7,528,512` KiB) peak RSS, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms, and all 9/9 public theorems audited via EOF `#print axioms` as exact subsets of `[propext, Classical.choice, Quot.sound]`), backed by exact `int`/`Fraction` verification in `scripts/wave20_20d.py` (**0.06 s** wall time, **12.25 MiB** (`12,544` KiB) peak RSS).

Importing only already-built `Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes` (transitively providing `Collatz.Wave18.SeventyFourPinningAndEscapeDecay`) plus two targeted Mathlib modules (`Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`, `Mathlib.Algebra.Field.GeomSum`), the module establishes two self-contained pillars:

1. **Pillar 1 — Uniform Pointwise Spectral Gap (`≤ 1 / √3` for All `m ≥ 1`, `3^m ∤ ξ`), Monotone Primitive Decay & Strict Primitive Drops at `m ≥ 2` (`≤ 1 / 7`) and `m ≥ 3` (`≤ 1 / 15`):**
   - **Exact rational pullback `taoMu` & Fourier bridge (`tao_fourier_sq_norm_eq`, `tao_fourier_projection_and_recursion`):** Defines `taoMu` recursively on `Fin (3 ^ m)` via `liftMap3` (matching Wave 20A identically), proves projective consistency on `ℤ₃`, unit probability mass, `L^2` decay `≤ (5/9)^m`, `fourierSqNorm m ξ = (fourierCos m ξ)^2 + (fourierSin m ξ)^2 = ‖fourierMu m ξ‖^2`, conjugate symmetry `fourierSqNorm m (3^m - ξ % 3^m) = fourierSqNorm m ξ`, projection compatibility `fourierMu (m + 1) (3 * ξ) = fourierMu m ξ`, and Tao (2022) Eq. (6.1).
   - **Monotone primitive Fourier decay (`tao_fourier_primitive_monotone_decay`):** Because `3 ∤ ξ → 3 ∤ inv2 (m + 1) a * ξ`, the triangle inequality applied to Tao Eq. (6.1) propagates any uniform primitive upper bound `∀ η, 3 ∤ η → ‖fourierMu m₀ η‖ ≤ B` (or `fourierSqNorm m₀ η ≤ C`) monotonically to **every** level `m ≥ m₀` and **every** primitive frequency `3 ∤ ξ`.
   - **Exact sharp uniform spectral gap (`tao_fourier_uniform_one_over_sqrt_three`):** Combining `fourierSqNorm 1 η = 1 / 3` (`3 ∤ η`), `tao_fourier_primitive_monotone_decay`, and projection compatibility `fourierMu (m + 1) (3 * ξ) = fourierMu m ξ` yields for **every `m ≥ 1`** and **every `ξ : ℕ`** with `¬ (3 ^ m ∣ ξ)`:
     $$\mathrm{fourierSqNorm}(m, \xi) \le \frac{1}{3}, \qquad \left\|\widehat{\mu}_m(\xi)\right\| \le \frac{1}{\sqrt{3}} \approx 0.577350,$$
     and proves this global bound is **exact and sharp** at every level `m ≥ 1`, attained at `ξ = 3 ^ (m - 1)` where `fourierSqNorm m (3 ^ (m - 1)) = 1 / 3`.
   - **Strict primitive drops below `1 / √3` at `m ≥ 2` and `m ≥ 3` (`tao_fourier_m2_and_m3_strict_primitive_drop`):** Using purely algebraic trigonometric reductions from `cos(3θ) = 4 cos³θ - 3 cos θ` and `cos(π/3) = 1/2` (zero `π` bounds, zero calculus):
     - At `m = 2` (`mod 9`), `c = cos(π/9)` satisfies `8 c³ - 6 c - 1 = 0`, reducing `fourierSqNorm 2 ξ` for the three conjugate-pair representatives `ξ ∈ {1, 2, 4}` to exact quadratics in `c`: `(67 + 12c - 64c²)/441`, `(15 - 32c + 40c²)/441`, and `(23 + 20c + 24c²)/441`, certifying **`fourierSqNorm m ξ ≤ 1 / 7`** (`< 1 / 3`) for **all `m ≥ 2`** and **all `3 ∤ ξ`**.
     - At `m = 3` (`mod 27`), `u = cos(π/27)` satisfies `4 u³ - 3 u = c`, pinning `e3 3 1` within `1 / 40000` of `(97304/100000, 23062/100000)` and verifying via pure integer arithmetic (`decide`) a 14-point table of `e3 3 k` (`k ≤ 13`, extended to `14..26` by conjugation) to within `3 / 1000`, certifying **`fourierSqNorm m ξ ≤ 1 / 15`** (`< 1 / 7 < 1 / 3`) for **all `m ≥ 3`** and **all `3 ∤ ξ`**.

2. **Pillar 2 — Exact Syracuse Cylinder AP Bijection, Exact `3`-Adic Pushforward Multiplicity Law & Korec Cylinder-Entropy Conservation Wall:**
   - **Exact cylinder AP pushforward & mod-`2^M` bijection (`syr_cylinder_ap_bijection`, `syr_cylinder_image_mod_two_pow_bijection`):** For every positive valuation pattern `pat` (`K = pat.length`, `S = pat.sum`), proves that on the unique odd residue `r_pat < 2^(S+1)` realizing `pat`, for **every `t : ℕ`**:
     $$\mathrm{syrIter}\; K\; (r_{\mathrm{pat}} + 2^{S+1} t) \;=\; \mathrm{syrIter}\; K\; r_{\mathrm{pat}} + 2 \cdot 3^K t,$$
     so the image residue mod `3^K` is constant across the entire cylinder, and `t ↦ ((syrIter K (r_pat + 2^(S+1)*t) - 1) / 2) % 2^M` is a **bijection** on `Fin (2^M)` for every `M ≥ 1`.
   - **Exact `3`-adic pushforward multiplicity law & `L^2` collision bound (`syr_pushforward_exact_multiplicity`):** Partitioning odd integers `2j + 1 < 2^(M+1)` by last-step valuation `a` and `K`-step cylinder `pat` (using `syracuse_prefix_residue_count` on `pat ++ [a]` vs. `pat`) yields the exact finite pullback recurrence
     $$\rho_{K+1, M}(y) \;=\; \sum_{a = 1}^{M} \mathbf{1}_{2^a y \equiv 1 \pmod 3}\, 2^{-a}\, \rho_{K, M-a}\!\left(\mathrm{pullbackPre}_3(K, a, y)\right).$$
     Induction on `K` plus finite geometric summation modulo `ord3 (K + 1)` proves `0 ≤ taoMu K r - syrPushforwardDensity K M r` pointwise for all `K, M, r`. Summing over `r : Fin (3^K)` gives exact total deficit `1 - syrShortCount 3 K M / 2^M`, bounded via `add_pow` by `2^K * (3/4)^M → 0`, proving pointwise exponential convergence `syrPushforwardDensity K M r → taoMu K r` as `M → ∞` and the exact `L^2` pushforward collision inequality `∑ r, (syrPushforwardDensity K M r)^2 ≤ (5/9)^K`.
   - **Korec cylinder-entropy conservation wall (`korec_cylinder_entropy_wall`):** Proves in pure exact arithmetic that whenever `2^S ≤ N`, `S ≤ 2 * K`, and `2^(2p) ≤ 3^q` (`p/q ≤ log₂(3)/2`), we have `(2^S)^q * N^p ≤ (3^K * N)^q` and `(N : ℝ)^p ≤ ((3^K / 2^S) * N)^q`, and strictly **`n^p < (syrIter K n)^q`** for every odd `n ≥ N` on every typical fitting `2`-adic cylinder (`K ≥ 1`, `q ≥ 1`). Thus beating Korec's `log₂(3)/2` barrier strictly requires `3`-adic pooling / Tao renewal rather than finer `2`-adic cylinders.

---

## Exact Numerical Verification (`scripts/wave20_20d.py`)

### Pillar 1 — Primitive vs. Global Fourier Decay on `ℤ / 3^m ℤ`

| Level `m` | Modulus `3^m` | `max_{3^m \nmid ξ} ‖\widehat{μ}_m(ξ)‖^2` | Attained at `ξ = 3^{m-1}` | `max_{3 \nmid ξ} ‖\widehat{μ}_m(ξ)‖^2` | Certified Uniform Primitive Bound (all `m' ≥ m`) |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `1` | `3` | `1/3` (`0.33333333`) | `1/3` (`ξ = 1`) | `1/3` (`0.33333333`) | `≤ 1 / 3` (sharp) |
| `2` | `9` | `1/3` (`0.33333333`) | `1/3` (`ξ = 3`) | `0.14282627` (`ξ = 4, 5`) | **`≤ 1 / 7`** (`0.14285714`) |
| `3` | `27` | `1/3` (`0.33333333`) | `1/3` (`ξ = 9`) | `0.06362342` (`ξ = 8, 19`) | **`≤ 1 / 15`** (`0.06666667`) |
| `4` | `81` | `1/3` (`0.33333333`) | `1/3` (`ξ = 27`) | `0.03132860` (`ξ = 16, 65`) | `≤ 1 / 15` (monotone from `m = 3`) |

Exact `m = 2` (`mod 9`) weights: `taoMu 2 = (0, 8/63, 16/63, 0, 11/63, 4/63, 0, 2/63, 22/63)`, with primitive squared norms `0.04934896` (`ξ = 1, 8`), `0.04592001` (`ξ = 2, 7`), and `0.14282627` (`ξ = 4, 5`).

### Pillar 2 — Pushforward Density Convergence & `L^2` Bound (`K = 1, 2, 3`)

| `K` | `M` | Tail Mass `1 - syrShortCount / 2^M` | `max_r (taoMu K r - ρ_{K,M}(r))` | `∑_r ρ_{K,M}(r)^2` | `(5 / 9)^K` Bound |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `1` | `9` | `0.001953` | `0.001302` | `0.553822` | `0.555556` |
| `2` | `10` | `0.010742` | `0.002015` | `0.234550` | `0.308642` |
| `3` | `11` | `0.032715` | `0.002381` | `0.092539` | `0.171468` |

---

## Complete Theorem Inventory (`Collatz/Wave20/SyracusePushforwardAndSpectralGap.lean`)

| # | Public Theorem | Mathematical Content |
| ---: | :--- | :--- |
| 1 | `tao_fourier_sq_norm_eq` | `(fourierMu m ξ).re = fourierCos m ξ`, `.im = fourierSin m ξ`, `‖fourierMu m ξ‖^2 = fourierSqNorm m ξ`, mod-`3^m` periodicity, and conjugate symmetry. |
| 2 | `tao_fourier_projection_and_recursion` | `fourierMu (m + 1) (3 * ξ) = fourierMu m ξ`, `fourierMu m 0 = 1`, and Tao (2022) Eq. (6.1) recursion. |
| 3 | `tao_fourier_primitive_monotone_decay` | One-step, all-level (`m ≥ m₀`), and squared-norm monotone propagation of uniform primitive bounds on `3 ∤ ξ`. |
| 4 | `tao_fourier_uniform_one_over_sqrt_three` | Uniform spectral gap `fourierSqNorm m ξ ≤ 1 / 3` (`‖fourierMu m ξ‖ ≤ 1 / √3`) for all `m ≥ 1`, `3^m ∤ ξ`, plus exact sharpness at `ξ = 3^(m - 1)`. |
| 5 | `tao_fourier_m2_and_m3_strict_primitive_drop` | Strict primitive drops: `fourierSqNorm m ξ ≤ 1 / 7` for all `m ≥ 2, 3 ∤ ξ`, and `fourierSqNorm m ξ ≤ 1 / 15` for all `m ≥ 3, 3 ∤ ξ`. |
| 6 | `syr_cylinder_ap_bijection` | Exact AP pushforward `syrIter K (r_pat + 2^(S+1)*t) = syrIter K r_pat + 2 * 3^K * t` and mod-`3^K` constancy on every positive cylinder `pat`. |
| 7 | `syr_cylinder_image_mod_two_pow_bijection` | Exact bijection of `t ↦ ((syrIter K (r_pat + 2^(S+1)*t) - 1) / 2) % 2^M` on `Fin (2^M)` for every `M ≥ 1`. |
| 8 | `syr_pushforward_exact_multiplicity` | Exact pullback recurrence for `syrPushforwardDensityQ`, nonnegative sandwich & total deficit `= 1 - syrShortCount 3 K M / 2^M ≤ 2^K * (3/4)^M`, convergence to `taoMu K`, and `L^2` collision bound `≤ (5/9)^K`. |
| 9 | `korec_cylinder_entropy_wall` | Exact `ℕ` conservation `(2^S)^q * N^p ≤ (3^K * N)^q`, real scaling bound, and strict Syracuse lower bound `n^p < (syrIter K n)^q` on every typical fitting `2`-adic cylinder for `p/q ≤ log₂(3)/2`. |

---

## Proof Audit & Hygiene Verification

- **Lean verification:** `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean Collatz/Wave20/SyracusePushforwardAndSpectralGap.lean` exited `0` in **47.05 s** wall time (`44.40 s` user, `2.86 s` sys) and **7.18 GiB** (`7,528,512` KiB) peak RSS with **zero errors** and **zero warnings**.
- **Axiom audit:** All 9/9 public theorems print `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`; zero `sorry`, `admit`, `native_decide`, or custom `axiom`.
- **Script verification:** `timeout 30 python3 scripts/wave20_20d.py` exited `0` in **0.06 s** and **12.25 MiB** peak RSS.
- **Public-repo hygiene:** Only the three owned Wave 20D files created; zero edits to existing or frozen files; zero local paths, personal metadata, or internal strings.
