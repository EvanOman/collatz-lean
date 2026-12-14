# Wave 65B Autopsy — Continents 31A/B/C Kills, Minimal-Signature Inversion (`Continent 32A`, `Sector Lemma`, `F7` Sub-`ℓ²` Barrier), & Flat-Corridor Disproof Census (`Continent 32B`, `Test 59`)

> **Epistemic Status:** **Continents `31A/B/C` & `32A` (`E1–E4`) `KILLED`; Meta-Barrier `Theorem M` extended with `F7` (Sub-`ℓ²` Detection `≥ 2^{0.475 S}`); Flat-Corridor `Q(A) mod D` bias refuted across `49` sets (`K ≤ 41`) & exact expected cycle count past `2^{71}` calibrated at `10^{-1.72 × 10^9}` (`≲ 10^{-3.3 × 10^9}` with Corridor Lemma)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 59** in [`docs/STATUS.md`](../../docs/STATUS.md).

Conventions: Terras map `T`, word `A` of length `S` with `K` ones, `Q(A) = ∑_j 3^{K-1-j} 2^{i_j}`, `D = 2^S - 3^K`, `x_A = Q/D`, `𝔟(A) := |D| / gcd(Q(A), |D|)`. Tags: `[P]` proved, `[C]` computed, `[R]` cited, `[H]` heuristic.

---

## 1. Part 1 — Continents `31A/B/C`: All **`KILLED`**

- **`31A` — Algebraic Correspondence `Γ: (2y - x)(2y - 3x - 1) = 0 ⊂ ℙ^1 × ℙ^1` & Arakelov / Canonical Heights (`[P]`):** `Γ^S` splits over `ℚ` into `2^S` affine graphs `f_A(x) = (3^K x + Q)/2^S`; `Δ ∩ Γ_A = {x_A, ∞}` (no positive-dimensional intersection); arithmetic intersection `⟨Δ, Γ_A⟩ = h(x_A) = log x_A + log 𝔟(A)` simply restates `𝔟(A)`; Call–Silverman/Yuan–Zhang heights degenerate because both branches have degree `1` (non-polarizable); and `x ↦ -x` is an arithmetic surface isomorphism carrying `Γ_{3x+1}` to `Γ_{3x-1}` (`F5a + F1`).
- **`31B` — Real-Algebraic Positivstellensatz / Moment-SOS (`[P][C]`):** For fixed `A`, `V_A(ℝ) = {x_A}` is a single positive real point whenever `D > 0` (`(5, 8)`: all 56 words have `x_A ∈ [16.2, 130]`; `(41, 65)` `B = 1` flat words have `x_A ∈ [1110, 2170]`). Since `{x_i ≥ 1} ∩ V_A(ℝ) ≠ ∅` and integrality is not semialgebraic, no Positivstellensatz/SOS refutation exists at any degree.
- **`31C` — Non-Commutative Geometry / Bost–Connes / `L^2`-Betti on `(ℕ_{>0}, T)` (`[P]`):** Graph invariants stable under finite edge edits die to `F2/F3` (`5 ↔ 11`, planted cycles); unstable ones are `β_0, H_1`, or the invariant-measure simplex (`F6` circular); `L^2`-Betti / Benjamini–Schramm limits assign mass `0` to any single cycle (`F4`); `+1` breaks Bost–Connes `ℚ^×_+` symmetry, and KMS conformal measures depend only on local backward-tree data (`F3`).

---

## 2. Part 2 — Continent `32A`: Inverting `#2 ∧ #4`, `Sector Lemma`, & Meta-Barrier `F7`

- **Sector Lemma (`[P]`):** For every `d` coprime to `6`, both branches preserve `𝒮_d = {m/d : gcd(m, d) = 1}` (on which `T` acts as `m ↦ (3m + d)/2`). Every word's rational cycle lies in the rotation-invariant sector `d = 𝔟(A) ∣ D`; a Collatz cycle is `𝔟(A) = 1`, i.e., vanishing of the complete cohomology obstruction `[A] = Q mod D ∈ H^1(⟨f_A⟩, ℤ[1/6]) ≅ ℤ/D`.

Four directly invented `#2 ∧ #4` candidates all die cleanly:
1. **`E1` — Global Discriminant Inequality (Permanent Fact `[P][C]`):** For `V = ∏_{i < j} (x_i - x_j)`, `v_2(x_i - x_j) = lcp(i, j)` (common future parity prefix) and `v_3(x_i - x_j) ≥` odd steps in common past suffix, giving `∑_{i<j} [lcp(i,j) log 2 + v_3(x_i - x_j) log 3] ≤ ∑_{i<j} log|x_i - x_j|`. Saturated on `{1, 2}` (`0 = 0`), yet the `{2, 3}`-content stays near `2.8` bits/pair (`0.86 / 2.35 / 2.70 / 2.82` across `{5}, {17}, {187}, K=41`), leaving `~68` bits/pair slack at `x_min > 2^{71}` (and holding on `3n - 1` and `3n + d`).
2. **`E2` — Distinct-Integer Packing (Permanent Fact `[P]`):** Exact `∑_odd ln(1 + 1/(3 x_i)) = Λ` gives `Λ ≤ 1/(3 x_min) + (1/6) ln(1 + 2(K - 1)/x_min)` — genuinely fails in sector `d` (`#3`), yet beats `K/(3 x_min)` only when `K ≳ x_min` (`K/x_min ≈ 3 × 10^{-11}` at the first live pair) and is `F3`-uniform.
3. **`E3` — All-Ones CVP (`[P]`):** `ℤ^K / M_A ℤ^K ≅ ℤ/D` restates `Q ≡ 0 (mod D)` (`‖𝟙‖ = √K` vs Gaussian `λ_1 ≈ 0.73 √K`; `F3` pigeonholes at `0.079` bits/odd-step).
4. **`E4` — Meta-Barrier Row `F7` (Sub-`ℓ²` Detection, `[P]`):** For `F(a) = ∑_A e(a Q(A)/D)` over `C` words (`C/D ≈ 2^{-0.05 S}`), `r(0) = C/D + (1/D) ∑_{a≠0} F(a)` and Parseval forces `∑_{a≠0} |F(a)|^2 ≥ C(D - C)`, so **`RMS(|F(a)|) ≥ √C ≈ 2^{0.475 S}`**. Every termwise bound (large sieve, circle method, spectral gap, height inequality) misses certifying `r(0) = 0` by at least **`2^{0.475 S}`**.

**Amended Minimal Signature (`K ≥ K_0`):** Drop "Archimedean sign" for large `K` (sign asymmetry is a small-`K` coin flip: `(7, 11-)` `22%` hit `{17}`, `(5, 8+)` `54%` missed); clause `#2` becomes **"controls the class `Q(A) mod D` beyond the `2^{0.475 S}` `ℓ²` barrier (`F7`)"**.

---

## 3. Part 3 — Continent `32B`: Flat-Corridor Bias Test & Exact Expected Cycle Count Past `2^{71}`

- **Flat-Corridor `Q(A) mod D` Bias Test (`[C]`, `49` exact/DP-sampled sets up to `(41, 65)`, `max_s |k_s - (K/S)s| ≤ B`):** **Zero bias in either direction.** Across all 46 sets with `K ≥ 8`, `χ^2_{15} ∈ [2.2, 26.0]`, `Q ≡ 0` never occurs, per-prime hit rates match `1/p`, and `2n · min|r|/D ∈ [0.02, 8.6]` (`Exp(1)`). At `(41, 65)` (`D = 19·29·17021·44835377399`), `gcd > 1` is `0.0867 / 0.0848 / 0.0845 / 0.0808 / 0.0847` across `all / B = 2.5 / 2.0 / 1.5 / 1.0` vs uniform `0.0854`, while flattening slashes word count (`N_flat/N_all = 0.0078` at `B = 1.5`, `10^{-5}` at `B = 1.0`).
- **Exact Expected Cycle Count Past `x_min > 2^{71}` (`[C, H]`):** `E(K, S) = C(S, K)/(S D)` gives:
  - Semiconvergent `(72,057,431,991, 114,208,327,604)` (`x_min < 2^{71.884}`): **`log_{10} E = -1.7205 × 10^9`**.
  - Convergent `(137,528,045,312, 217,976,794,617)` (`x_min < 2^{75.433}`): **`log_{10} E = -3.2838 × 10^9`**.
  - Adding the `Corridor Lemma` tilted-transfer entropy cap (`≤ 0.899` bits/step vs `0.94996` free) doubles the first-pair exponent to `≈ -3.4 × 10^9`, giving total expected cycles **`≈ 10^{-3.3 × 10^9}`**.
  - For i.i.d. divergence, Cramér `(3/2)^γ + (1/2)^γ = 2` solves uniquely to `γ = 1` (`P(sup ≥ 2^h x) ≈ 2^{-h}`, model probability `0`).
- **Large-`K` MITM Small-`d` Construction (`[C]`):** At `(41, 65+)`, `8` middle-block splits (`7.5s`) give `318` hits vs `305` expected (exact birthday rate), yielding verified 65-step cycles down to **`3n + 17021`** (`{9378571: 300, 493609: 12, 323399: 5, 17021: 1}`, e.g. `3n + 323399` at `x = 665,399,119`, `gcd(x, d) = 1`); at `(53, 84-)`, `2` hits vs `2.6` expected (best `d = 61,538,347,321`).
- **Sole remaining disproof loophole (`F4`):** An algebraic correlation between `Q(A)` and `D` on a density-zero set of non-periodic words — directly tested by Wave 66's Sector Census.
