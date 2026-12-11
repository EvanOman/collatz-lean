# Wave 26B — Global-Integrality Divergent-Orbit Obstructions, Slow-vs-Exponential Dichotomy & Carry-Coupled Mahler Shadows

**Lean module:** `Collatz/Wave26/GlobalIntegralityAndCarryDivergence.lean`  
**Verification script:** `scripts/wave26_26b.py` (`0.095s`, exact `int` / `Fraction`)  
**Build & Audit:** `28.4s` under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`; **11 public theorems**, **0 errors**, **0 warnings**, **0 `sorry`/`admit`/`native_decide`/custom axioms**; every public theorem audited strictly within `[propext, Classical.choice, Quot.sound]`.

---

## Executive Summary

Wave 26B directly attacks Wave 25R's **Test 15 (Aperiodic Integrality Gate)** on frozen `Collatz.iter` (`Collatz/Statement.lean`) across three tightly coupled pillars:

1. **Pillar 1 — Exact Slow (`c_∞ = ∞`) vs. Exponential (`c_∞ < ∞`) Divergence Dichotomy (Closing Wave 25R Audit #2A):**
   Every divergent odd orbit (`IsDivergentOrbit x₀`, with **zero** `c_∞ < ∞` assumption) obeys the exact logarithmic identity
   $$\frac{S_K}{K} + \frac{\log x_K}{K \log 2} = \log_2 3 + \frac{\log(\mathrm{syrScaled}\ x_0\ K)}{K \log 2}$$
   with **`(1 / K) · log (syrScaled x₀ K) → 0`** even when `c_∞ = ∞`! This produces an exhaustive, exact dichotomy:
   - **Sub-exponential / slow branch** (which automatically contains **every** `c_∞ = ∞` orbit): `lim inf (log x_K) / K = 0` and **`lim sup S_K / K = log₂ 3`** (cannot stay bounded below `log₂ 3`). Moreover, `log(x_K) / K → 0` holds **if and only if** `S_K / K → log₂ 3` exactly — squeezing every polynomially bounded divergent orbit (`x_K ≤ C · (K + 1)^d`, e.g., Wave 25R's `2K + 1` model) onto the zero-measure critical line `S_K / K = log₂ 3`.
   - **Exponential branch** (`c · (1 + δ)^K ≤ x_K` eventually): automatically implies `∑ 1 / x_j < ∞`, finite `c_∞ ∈ (x₀, ∞)`, and activates the entire Wave 24C Mahler-`3/2` shadow theory (`2^{a_K} T_{K+1} = 3 T_K - 1`, `1 < T_K`, `¬ T_K → 1`).

2. **Pillar 2 — Global-Integrality Expanding-Block Locks & Unconditional Test-15 Refutation of Linear-Gap Aperiodic Shadows:**
   For **every** odd `x₀`, **every** `K, L`, and **every** nonempty expanding valuation block `p` (`2^{S(p)} < 3^{K(p)}`, `D := 3^{K(p)} - 2^{S(p)} > 0`, `C := patCarry p > 0`), repeating `p` `L` consecutive times starting at step `K` unconditionally locks
   $$2^{L \cdot S(p)} \cdot \bigl(D \cdot x_{K + L \cdot K(p)} + C\bigr) = 3^{L \cdot K(p)} \cdot (D \cdot x_K + C),$$
   forcing the exact `2`-adic divisibility **`2^{L · S(p) + 1} ∣ (D · x_K + C)`** (the extra `+1` comes from `D, x, C` all being odd!). Combining this with the exact unconditional ceiling `2^K (x_K + 1) ≤ 3^K (x₀ + 1)` yields universal linear caps on **all** integer orbits (`1000 L ≤ 586 K` for `p = [1]`; `1000 L ≤ 196 K` for `p = [1, 2]`; `(L · S(p)) / K ≤ log₂ 3 - 1 + ε` in general), which collapse all the way to **sublinear `o(K)`** along any critical-slope (`S_K / K → log₂ 3`) divergent orbit.
   - **Direct Test-15 Victory (`wave26b_kills_linear_gap_aperiodic_shadows`):** We construct the concrete aperiodic shadow sequence `linGapSeq` (`2` on even non-powers-of-`4`, `1` otherwise), verify that it satisfies **all five** Wave 24C `aperSeq` shadow properties (values in `{1, 2}`, strict non-eventual-periodicity, uniform sub-`log₂ 3` drift `2(S(K+r) - S(K)) ≤ 3r + 1`, bounded Mahler tail `1 < T_K ≤ 20` obeying `2^{a_K} T_{K+1} = 3 T_K - 1`, and unique finite-horizon `2`-adic realizability at every `K`), and prove **unconditionally for every odd `x₀` and every shift `K₀`** (with zero `c_∞ < ∞` assumption) that NO integer orbit of frozen `Collatz.iter` can realize `linGapSeq`.

3. **Pillar 3 — Exact `S_K`-Cancelling MSB-Carry Law, `c_∞ < ∞ ↔ Bounded Carry Discrepancy` & Honest `aperSeq` Wall:**
   Bridging Wave 22B's exact bit-length conservation directly to Syracuse at `T_K = S_K + K` gives
   $$\mathrm{bitLen}(x_K) + S_K = \mathrm{bitLen}(x_0) + K + M_K,$$
   where `M_K = syrMsbCount x₀ K` counts MSB-carry odd steps among `x_0, ..., x_{K-1}`. Substituting `log₂ x_K = K log₂ 3 - S_K + log₂(syrScaled x₀ K)` **cancels `S_K` identically to zero**:
   $$K (\log_2 3 - 1) + \log_2(\mathrm{syrScaled}\ x_0\ K) - \mathrm{bitLen}(x_0) < M_K \le K (\log_2 3 - 1) + \log_2(\mathrm{syrScaled}\ x_0\ K) - \mathrm{bitLen}(x_0) + 1.$$
   Three immediate corollaries follow:
   - **Universal Exact MSB-Carry Density on EVERY Divergent Orbit (zero `c_∞ < ∞` or drift assumption):** `M_K / K → log₂ 3 - 1 ≈ 58.49625%`, independent of `S_K / K`! Also `M_K + K - S_K → +∞`, so eventually `S_K < K + M_K`.
   - **`O(1)` Bounded Discrepancy & Mahler-Tail Coupling when `c_∞ < ∞`:** For every `K`, `-1 < M_K - K (log₂ 3 - 1) < log₂(syrCInfty x₀) - bitLen(x₀) + 1`.
   - **Exact IFF Equivalence:** `Summable (syrTerm x₀) ↔ BddAbove (Set.range (fun K => M_K - K · (log₂ 3 - 1)))`, whereas `c_∞ = ∞` forces `M_K - K · (log₂ 3 - 1) → +∞`!
   - **Honest Test-15 Wall on `aperSeq` (`wave26b_honest_wall`):** Proves rigorously that Wave 24C's `aperSeq` has no `[1]`-run of length `4`, maximal `[1, 2]`- and `[2, 1]`-runs bounded by `L ≤ 2 · Nat.sqrt K + 2`, and for all `K ≥ 6000` satisfies both `1000 * L < 195 * K` and `8^L · 2^{aperSum K} < 3^K` — cleanly demarcating why sublinear-gap aperiodic shadows like `aperSeq` require a deeper global-integrality mechanism beyond single-block `2^{L S(p)}` divisibility.

---

## Theorem Inventory (`Collatz.Wave26.GlobalIntegralityAndCarryDivergence`)

| # | Public Theorem | Pillar | Key Content |
|---|---|---|---|
| 1 | `divergent_euler_product_subexponential` | 1 | Exact `S_K/K + log(x_K)/(K log 2) = log₂ 3 + log(syrScaled)/(K log 2)`, `syrScaled ≤ (1+ε)^K` eventually, and `log(syrScaled x₀ K) / K → 0` (no `c_∞ < ∞`!) |
| 2 | `divergent_slow_vs_exponential_dichotomy` | 1 | `c_∞ = ∞` forces `lim inf (log x_K)/K = 0` & `lim sup S_K/K = log₂ 3`; `log(x_K)/K → 0 ↔ S_K/K → log₂ 3`; exponential growth forces `c_∞ < ∞` + full Mahler shadow theory; exhaustive dichotomy |
| 3 | `divergent_poly_bounded_forces_critical_slope` | 1 | `x_K ≤ C(K+1)^d` forces `log(x_K)/K → 0`, `S_K/K → log₂ 3`, and eventually `p₁ K < q₁ S_K` & `q₂ S_K < p₂ K` for every rational bracket around `log₂ 3` |
| 4 | `syr_unconditional_growth_ceiling` | 2 | Unconditional `2^K (x_K + 1) ≤ 3^K (x₀ + 1)` for all odd `x₀` and all `K` |
| 5 | `divergent_expanding_block_run_lower_bound` | 2 | Exact affine lock `2^{L S(p)} (D x_{K+L K(p)} + C) = 3^{L K(p)} (D x_K + C)`, sharp `2^{L S(p)+1} ∣ (D x_K + C)`, and `2^{L S(p)+K+1} ≤ (D(x₀+1)+C) 3^K` |
| 6 | `divergent_periodic_run_linear_cap` | 2 | Universal linear caps: `p = [1]` ⇒ `1000 L ≤ 586 K`; `p = [1, 2]` ⇒ `1000 L ≤ 196 K`; general expanding `p` ⇒ `L S(p) ≤ (log₂ 3 - 1 + ε) K` |
| 7 | `slow_divergent_expanding_run_sublinear` | 2 | Actual-`S_K` coupled block lock + collapse from `O(K)` to sublinear `L ≤ ε K` along any critical-slope (`S_K / K → log₂ 3`) divergent orbit |
| 8 | `wave26b_kills_linear_gap_aperiodic_shadows` | 2 | Direct Test-15 victory: `linGapSeq` passes all 5 `aperSeq` shadow axioms yet is unconditionally impossible on frozen `Collatz.iter` for every odd `x₀` and every shift `K₀` |
| 9 | `syr_collatz_counts_and_bitLen_conservation` | 3 | Exact bridge `oddCount = K`, `evenCount = S_K`, `syrMsbCount = #{j < K : isMsbCarryStep x_j}`, and `bitLen(x_K) + S_K = bitLen(x₀) + K + M_K` |
| 10 | `divergent_bitLen_msb_carry_and_mahler_coupling` | 3 | Exact `S_K`-cancelling two-sided identity, universal `M_K / K → log₂ 3 - 1` on every divergent orbit, `O(1)` Mahler-coupled bound when `c_∞ < ∞`, and exact `Summable (syrTerm x₀) ↔ BddAbove (M_K - K(log₂ 3 - 1))` |
| 11 | `wave26b_honest_wall` | 3 | Honest `aperSeq` wall: no `[1]^4` run, all `[1, 2]` / `[2, 1]` runs satisfy `L ≤ 2 √K + 2`, and for all `K ≥ 6000`, `1000 L < 195 K` and `8^L · 2^{aperSum K} < 3^K` |

---

## Test-15 Frontier Assessment

| Shadow Family | Satisfies All 5 Wave 24C Local/Archimedean Shadow Axioms? | Status after Wave 26B |
|---|---|---|
| Eventually periodic expanding sequences (`p^∞`) | No (periodic) | Ruled out unconditionally (Wave 24C) |
| **Linear-gap aperiodic shadows (`linGapSeq`, `L_m = Ω(K_m)`)** | **Yes** (`{1, 2}`, strictly aperiodic, `2(S(K+r)-S(K)) ≤ 3r+1`, `1 < T_K ≤ 20`, exact `3n-1` recurrence, finite-horizon `2`-adic realizable) | **REFUTED UNCONDITIONALLY on frozen `Collatz.iter` (Wave 26B Pillar 2)** |
| Slow / critical-slope divergent orbits with ANY linear expanding block (`L = Ω(K)`) | N/A (even when `c_∞ = ∞`) | **REFUTED UNCONDITIONALLY (Wave 26B Pillars 1–2: `S_K / K → log₂ 3` forces `L = o(K)`)** |
| Sublinear-gap aperiodic shadows (`aperSeq`, `L ≈ 2 √K`) | **Yes** | **Open frontier (`wave26b_honest_wall`):** `8^L · 2^{aperSum K} < 3^K` for all `K ≥ 6000`, so ruling out `aperSeq` requires a multi-scale or Diophantine global-integrality mechanism beyond single-block `2^{L S(p)}` divisibility |
