# Wave 64 Autopsy — Occupation-Measure `CSR` Kill (`Erratum E7-4`, `Barrier Theorem 2.2`, `Deep-Chain Budget W`) & Continent 29 `d = 3` Matrix Closure (`Test 57`)

> **Epistemic Status:** **Occupation-Measure `CSR` from pairwise/`c`-free inputs `KILLED` (`Erratum E7-4`, `9/9` Gate-0 2D DP failures, capped at `O(√(L log L))`); `Theorem 9` (`Deep-Chain Budget W(c, L; t_0)`) isolated as the sharpest near-necessary conditional reduction past `√L`; Continent 29 `d = 3` matrix interpretations `CLOSED` (`0` genuine uniform strict survivors across `2.06 × 10^{14}` exhaustive UT Arctic + `1.07 × 10^9` exhaustive UT Natural + `5,000` general rank-deficient `3×3` candidates)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 57** in [`docs/STATUS.md`](../../docs/STATUS.md).
> **Companion Executable Gauntlet:** [`scripts/gauntlet_wave64_occupation_csr_and_d3_sat.py`](../../scripts/gauntlet_wave64_occupation_csr_and_d3_sat.py) & [`research/experiments/wave64-occupation-csr-and-d3-sat.md`](../experiments/wave64-occupation-csr-and-d3-sat.md) (`17.97s`).

---

## 1. Horizontal Wedge Separation & Exact Packing (`[P][C]`)

Set `m := M_0 + 3`, `ε = 2^{-m}`. A black triangle `X = r_0 2^{n_0}` (`D = v_3(X - c)`, apex `J_min = log_3(|r_0|/ε)`, depth `d = D - J_min`) is the wedge `{b_X < f ≤ R_X(J), J ≤ D}` with `R_X(J) = b_X + λ(J - J_min)` in meander coordinates `f = n + λ J - L`.

- **Sharp Horizontal Separation (`[P][C]`):** For two distinct-triangle black cells `(n_1, J), (n_2, J)` (`Δ = n_2 - n_1 > 0`) with residual heights `ρ_i = D_i - J ≥ 0`,
  $$2^\Delta \;\ge\; 2^{M_0 + 3} \cdot 3^{\min(\rho_1, \rho_2)} \quad\Longleftrightarrow\quad \Delta \;\ge\; \lambda \min(\rho_1, \rho_2) + M_0 + 3$$
  (`0` violations in `71,014` same-row distinct-triangle pairs; `1,435` within `2×` of equality).
- **Unified Pairwise Margin-Disjointness (`[P]`):** For any `X ≠ X'` at `D_∧ = min(D, D')`, `min(R_X(D_∧), R_{X'}(D_∧)) ≤ max(b_X, b_{X'}) - (M_0 + 2)`, unifying horizontal separation and Repulsion (`α(M_0 + 2) ≈ 6.31` rows).
- **No `c`-free density lemma (`[P][C]`):** Because separation depends on *residual* height `min(ρ_1, ρ_2)` (not width below `J`), a real-arithmetic picket fence of wedges all topping at `J` packs a single row to black fraction `w/(w + M_0 + 3) → 1` (`0.926` measured on real `c`, costing `log_2 |c| ≈` total span), and mixed-depth Sierpiński filling packs 2D area to `1 - Θ((M_0 / λ d_max)^{0.415})`.

---

## 2. Occupation-Measure `CSR` Kill (`Erratum E7-4`, `Barrier Theorem 2.2`, & Exact 2D DP)

- **Erratum `E7-4` (`[P][C]`):** Wave 63's `E7-3` narrow-wedge observation does **not** survive the exponential moment: an `O(d/√L)` capture probability costs only `O(log L)` in the exponent while captured walks gain `r_w · d/2`.
- **Barrier Theorem (Stacked Column, `[P][C]`):** Stacking compliant depth-`d` wedges with common left wall `b` and `g = ⌈α(M_0 + 2)⌉ = 7` row gaps satisfies single-triangle `H(ψ)`, Separation, and Repulsion, yet yields
  $$\sup_x \mathbb{E}_{Q_x}\!\left[(1 - \gamma)^{N_{\mathrm{good}}}\right] \;\ge\; \exp\!\left(-\frac{N}{d/2}\,(a \ln d + C)\right) \qquad (a \le 3/2),$$
  capping ANY pairwise/`c`-free occupation-measure argument at **`j = O(√(L log L))`** (only `√log` over Stage-2 certified `Master Theorem 7` — banned incrementalism).
- **Real-arithmetic realization (`[P][C]`):** The stacked column is realized by an explicit real integer `c` (built at `L = 1600` with `5` wedges of depth `40` and `3` of depth `80`, dropping the per-step rate from `0.359 → 0.017`, at `log_3 |c| ≈ 482–506`). Thus **no `c`-free gap principle exists**; any proof past `√(L log L)` must use `|c| ≤ 2^{3.1 j + …}` simultaneously across `k ≥ L / (C(j + ψ))` triangles (`F5b`).
- **Exact Gate-0 2D DP Fast-Kill (`[C]`, `L ∈ {96, 144, 192}`):**
  - On standard bulk `[K/4, K/2]`, **`9/9` `(L, j)` pairs blow past `T_pars = 2^{-(1/2 + κ) j}`** under a single `k = 1` LLL odd `c ≤ 2^{3j}` (`L = 192, j = 27`: `U_modal = 0.909`, **`26,880×` above `T_pars`**, `U_sup = 0.9988`, `MaxHF11 = 82.5%`!).
  - Even on `3×` wider bulk `[K/8, 7K/8]`, `j ∈ {⌊L/8⌋, ⌊2√L⌋}` blows past `T_pars` on **`6/6`** (`432×` above random at `L = 192, j = 27`), governed by the exact linear capacity law `j < 0.459 N` (`18/18` DP rows matched).

---

## 3. Sharpest Conditional Reduction Past `√L` (`Theorem 9` — Deep-Chain Budget `W`)

Call a set of triangles a **chain** if they are black along one admissible skeleton path in the bulk strip (`2m ∈ [K/4, K/2]`, `0 ≤ f ≤ F ≍ √(j L)`).

> **`W(c, L; t_0)` (Deep-Chain Budget):** Every chain satisfies $\sum_{X \in \mathrm{chain},\, d(X) \ge t_0} (d(X)/2 + 1) \le N/2$.

- **Theorem 9 (Stage-1 Conditional Reduction, `[P]`):** If `W(c, L; t_0)` holds for all `|c| ≤ 2^{3.1 j + 1.05 ω + 1}` with `t_0 = c_1 L / j`, then `N_w + N_u ≥ (N/2)/(t_0/2 + 2) - 1` + `Lemma C′` recovers the Theorem 7 asymptotic for every `j ≤ ε_0 L` for which `W` holds.
- **Hierarchy (`[P]`):** `H(ψ) ⟹ W` at `t_0 > d_max` (`Theorem 7`); `H_sum ⟹ W` at `t_0 ≥ 2ψ` (`Theorem 8`); `W` is strictly weaker than `H_sum` by a factor `L/j` in budget, yet **near-necessary** (failure of `W` via an aligned column triggers Barrier Theorem 2.2). Because `W` still requires unbounded-rank `k ≥ L/(C(j + ψ))` (`F5b`), vertical `CSR` work past `√L` is **paused** unless a genuine `k`-fold Diophantine input emerges.

---

## 4. Continent 29 Closure — Exhaustive Pruned `d = 3` Natural & Arctic Matrix Interpretations (`[C]`)

Applying Wave 63's exact prunings (`rank(M_◁) < 3`, arctic strictness restricted to the 5 boundary/dynamic rules, `-1` / `-19/11` / `-17` shadowing filters) to the 11-rule Yolcu–Aaronson–Heule SRS yields **`0` genuine uniform rule-removal survivors** across all four regimes:
- **`3×3` UT Arctic `{-∞, 0, 1}` (100% exhaustive bitmask over `3^{30} = 2.059 × 10^{14}` tuples):** `1,042,846` `weak11`, **`0` uniform strict**.
- **`3×3` UT Natural `{0, 1}` (100% exhaustive over `2^{30} = 1.074 × 10^9` tuples × all active `u, w ∈ {0, 1, 2}^3`):** `7,531` `weak11`, **`0` uniform strict**.
- **`3×3` UT Natural `{0, 1, 2}` active-`D_0` (100% exhaustive):** `99,825` `weak11`, **`0` uniform strict**.
- **`5,000` general non-UT `3×3` rank-deficient (`rank(M_◁) < 3`) hill-climb + repair:** `4` Natural + `3` Arctic `weak11`, **`0` uniform strict** (`92.7%` Natural / `97.5%` Arctic killed by shadowing alone; `/2 → /ft` fails `95.3%`).

**Continent 29 is now CLOSED.**
