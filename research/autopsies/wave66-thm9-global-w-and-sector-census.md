# Wave 66 Synthesis & Autopsy — `Theorem 9` Stage-2 Certification, Global Multi-Triangle Attack on `W` (`F5b` Sealed), & The Calibrated Sector Census (`Test 60`)

> **Epistemic Status:** **`Theorem 9` (`CSR ⟸ Deep-Chain Budget W`) `STAGE-2 CERTIFIED` (`j ≍ L / log L`, appended to [`csr-continuation-equidistribution.md`](../theorems/csr-continuation-equidistribution.md) §8.6); Global Vandermonde / Siegel / Roth–Dyson attacks on `W` `KILLED` (`W` sealed as unbounded-rank `F5b`); Calibrated Sector Census (`434/434` gates passed, `3.97 × 10^{23}` exact transfer-matrix words + `1.33M` exhaustive + `322k` coprime MITM hits + `4,329` aperiodic necklaces) closes the `F4` disproof loophole empirically** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 60** in [`docs/STATUS.md`](../../docs/STATUS.md).
> **Companion Executable Gauntlet:** [`scripts/gauntlet_wave66_sector_census.py`](../../scripts/gauntlet_wave66_sector_census.py) (`16.1s` 4-process / `31.2s` serial, pure Python 3 stdlib, `434/434` gates passed).

---

## 1. Mission 1A — `Theorem 9` (`CSR ⟸ W`): **`STAGE-2 CERTIFIED` (`j ≍ L / log L`)**

Zero fatal leaks; four errata (`E9-1/2/3/4`) repaired and absorbed directly into [`research/theorems/csr-continuation-equidistribution.md`](../theorems/csr-continuation-equidistribution.md) §8.6:
- **Exact sub-Gaussian MGF for upward strip exit (`[P][C]`):** `f_{m+1} - f_m = 2λ - G_m ≤ 2λ - 2 = 1.16993` is bounded above; `ψ_+(t) = ln 𝔼[e^{t(2λ - G)}]` satisfies `ψ_+''(t) = 2q e^{-t}/(1 - q e^{-t})^2 ≤ σ^2 = 2q/α^2 = 1.85429` for ALL `t ≥ 0` (grid sup `0.99928`), giving Doob exit bound `exp(-α(F - j - 2λ)^2/(q L))` (`1.387` bits/`j` at `F = j + 3 + ⌈0.75√((j + 8ω)L)⌉`, beating `1.0624` bits/`j`).
- **Certified range:** `j(2 t_0 + 8ω + 4) ≤ 4.5 × 10^{-9} L` (`j ≤ 5.6 × 10^{-10} L / (ω + 3/4)`, reaching `j ≍ L / log L` with `𝓑 = ∅`; linear `j = ε_0 L` is not certified without re-opening `ω` bookkeeping in Theorem 7).

---

## 2. Mission 1B — Global Multi-Triangle Attack on `W`: **`KILLED` (`F5b` Unbounded-Rank Sealed)**

All three global non-pairwise routes fail cleanly (`[P]`):
1. **Vandermonde Discriminant `V = ∏_{i < j} (X_j - X_i)`:** Because `X_i ∈ ℤ`, `V` factors over `ℚ` into pairwise cofactors `≥ 1` separately — collapsing identically to the conjunction of pairwise Separation/Repulsion (strictly weaker; stacked column satisfies all of it; discriminants only gain on Galois conjugates).
2. **Siegel / Bombieri–Vaaler / Roth–Dyson:** Every triangle `W` cares about (`t_0 ≤ d ≤ log_3 |c| + ψ`) is a Minkowski-allowed "small solution" with height `L` below the Roth threshold `h(c)/δ ≈ 25 j^2/c_1` precisely when `j ≫ √L`; net auxiliary-polynomial exponent `∑ r_i(λ d_i - C log_2 |c|) ≤ 0`; no height gaps exist across `[L - O(F), L + F]`; linear forms `∑ a_i(X_i - c)` gain only `3^{D_min}`.
3. **Subspace / Geometry of Numbers:** A `W`-violating chain is a point `x = (c, X_1, ..., X_k)` with constant Subspace exponent `δ ≈ 1/8 - 3.1 j/L` in dimension `k + 1` where `k ≥ 0.079 L / (1.956 j + ψ + 2) → ∞`. Quantitative Subspace puts solutions into `2^{O(k^2)} δ^{-7k}` subspaces with super-exponential thresholds, whereas `W` needs linear-in-`k` effective thresholds (`F5b`). Vertical `CSR` work stays paused.

---

## 3. Mission 2 — The Calibrated Sector Census (`434/434` Gates Passed, `[C]`)

Direct exact-arithmetic test of the sole remaining disproof loophole (`F4` correlation between `Q(A)` and `D`) in [`scripts/gauntlet_wave66_sector_census.py`](../../scripts/gauntlet_wave66_sector_census.py):
- **`2A` Exhaustive (`20` critical pairs `K = 5..15`, `1,332,945` words, periodic removed):** `gcd > 1`: `7,697` vs `7,544.1` (`z = +1.76`); pooled sector `χ^2 = 34.77 / 32 df` (`p = 0.34`); `𝔟 = 1`: `1` vs `1.63` (`3n - 1` cycle `{17}` at `(7, 11)`).
- **`2A′` Exact Transfer Matrix (`m ≤ 600`, `K = 5..53`, `224` cells, `3.97 × 10^{23}` words):** Exact bias `ε_m = m · #{A : m ∣ Q(A)} / C(S, K) - 1` decays geometrically **`|ε_m| ≤ m (3/4)^K`** on every coprime pair `K ≥ 12` (`p = 5` slowest `ρ ≈ 0.74`; `(41, 65)`: `ε_19 = -1.8×10^{-9}`, `ε_551 = -9.8×10^{-8}`; `(53, 84)`: `ε_11 = +2.2×10^{-13}`).
- **`2B` Exact MITM (`K = 35..53`, both signs, `34` coprime runs, `322,379` verified hits):** Hit rate `322,379` vs `321,866` (`z = +0.90`), pooled `χ^2 = 52.28 / 48 df` (`p = 0.31`), cofactor primes `p = 0.59`, 7-seed deep tail `230` vs `215.7` (`z = +0.97`). At `(41, 65+)` mod `p_max = 44,835,377,399`: `229` vs `228.8` (`19: 7/11.6`, `29: 9/7.5`, `551: 0/0.42`); at `(53, 84-)` mod `p_max = 657,030,219,467`: `23` vs `20.8` (`11: 5/2.1`). *(Non-coprime `gcd(K, S) > 1` fixed-middle MITM deviations `> 5σ` are proved `[P]` to be a fixed-middle `Φ_2` artifact — exhaustive primitive counts match Poisson cleanly.)*
- **`2C` Structured Aperiodic Words (`4,329` distinct necklaces across Sturmian, Beatty/Fibonacci, Thue–Morse, Rudin–Shapiro, paperfolding, Toeplitz at `K = 41, 53, 306, 665`):** `0` hits of `Q ≡ 0`, no family exceeds `|z| = 1.7` (`(41, 65)`: `72/58.9`; `(53, 84)`: `77/73.9`; `(306, 485)`: `0/1.5`; `(665, 1054)`: `45/39.6`).

**Calibrated Verdict:** The `F4` disproof loophole is **calibrated-closed** across all `1.33M` exhaustive words, `3.97 × 10^{23}` exact transfer-matrix words, `322k` coprime MITM hits down to `𝔟 ≈ |D|/2^{47}`, and six aperiodic families. The Wave 65B `10^{-1.72 × 10^9}` (`≲ 10^{-3.3 × 10^9}` with Corridor Lemma) cycle prior stands unchallenged.
