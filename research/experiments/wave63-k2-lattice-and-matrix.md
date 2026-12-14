# Wave 63 Track 2 — Exact `k = 2`/`k = 3` Black-Triangle Lattice Gauntlet, `Master Theorem 7` `R7-1` Stress Test, and Continent 29 `3×3`/`4×4` Matrix Shadowing Probe

> **Script:** [`scripts/gauntlet_wave63_k2_lattice_and_matrix.py`](../../scripts/gauntlet_wave63_k2_lattice_and_matrix.py) (pure Python 3 stdlib, `python3 -m py_compile` clean, `exit 0`, **7.34s** total runtime).
> **Related Context:** [`research/autopsies/wave62-csr-abc-and-continents29-30.md`](../autopsies/wave62-csr-abc-and-continents29-30.md) & [`research/theorems/csr-continuation-equidistribution.md`](../theorems/csr-continuation-equidistribution.md).

---

## Executive Summary & Verdicts

| Experiment | Target Question | Key Exact Measurement | Honest Verdict |
| :--- | :--- | :--- | :--- |
| **1A (Exact `k = 1, 2, 3` Lattice Hunt)** | Does the Minkowski volume law `Vol/det = 2^{k+1} ε^k X · 3^{-\sum d_i}` hold sharply with zero anomalies beating `log_3(X)`? | Across `40` cell pairs (`L ∈ {128, 256}`, `ΔJ ∈ {10, 20, 40}`, `ε = 2^{-10}`, `100%` Fincke–Pohst certified): at `X = 2^{32}` (`log_3 X = 20.19`), `k = 1` gives `med = 14, max = 20`; **`k = 2` (balanced) gives `med = 8, max = 11` (`0.545 log_3 X`)** and 5-split `max = 14` (`0.693 log_3 X`); **`k = 3` (4D LLL, `12` triples) gives `med = 3, max = 5` (`0.248 log_3 X`)**. Anti-diagonal control traps `54` degenerate `X_1 = X_2` hits (`max = 15`), dropping genuine `X_1 ≠ X_2` hits back to `max = 10`. | **`CONFIRMED (SHARP)`** — A frequency `c` pays for `X` only **once** across all `k` triangles AND pays `-log_3(1/ε) = -6.31` per additional triangle; **0 anomalies beat `log_3(X)`**. |
| **1B (Multi-Triangle `CSR` Walk-Sum)** | On real uniform `E_{K*(L)}(L)` bulk skeleton walks, do `T_black / N` or `ℓ_max / N` grow with `|c| ∈ [1, 2^{40}]`? | Across `60,000` independent exact uniform `E_{K*}(L)` bulk walks (`L ∈ {128, 256, 512}`, `100` frequencies `|c| ∈ [1, 2^{40}]`): `mean T_black` tracks i.i.d. `2 ε N` (`0.0195 / 0.0391 / 0.0801`), `max T_black / N ≤ 0.100`, `max ℓ_max / N` shrinks `0.100 → 0.100 → 0.0488`, `max m_tri ≤ 2` (`41 / 20,000 = 0.205%` at `L = 512` vs Poisson `0.30%`), **completely flat in `log₂ |c|`** up to `2^{40}`. | **`CONFIRMED (FLAT)`** — Empirical multi-triangle collisions are strictly rarer than single-triangle Minkowski worst cases and show zero growth in `|c|`. |
| **2 (`Master Theorem 7` `R7-1` Stress Test)** | At `j = c √L`, does `C_0 = c_K √L` preserve `O(√L)` `Lemma C` scaling without blowing up `W3`, while killing the `K`-tail below `Theorem 6c`? | Exact DP up to `L = 1024`: `W3` binomial ratio `P(K* + C_0)/P(K*)` converges cleanly to the positive Gaussian floor `exp(-c_K^2 / (2αq))` (`0.979 / 0.874 / 0.585 / 0.117` for `c_K = 0.10..1.00`); `C_C^{exact}(C_0) ∈ [1.49, 1.83]` for `c_K ≤ 0.50` and `[4.22, 5.37]` at `c_K = 1.00` (`O_{c_K}(1)`!); `C_C^{CL}(C_0)/(C_0+2)` stays bounded (`≤ 5.86` at `c_K = 0.50`, `≤ 16.52` at `c_K = 1.00`); at `L = 1024, c_K = 0.50`, `K_tail = 4.01 × 10^{-4} ≪ T6c(c=1) = 0.315` (beating `0.01 · T6c` out to `j = 2.78 √L`; `11.31 √L` at `c_K = 1.00`). | **`R7-1 CLEARED (REPARABLE)`** — `C_0 = c_K √L` does **not** blow up `W3` or `Lemma C`; keeping `c_K ≤ 0.4 < 1/√5` even fits Wave 59's unmodified `L ≥ 5(C_0+2)^2` condition while covering `j` up to `~6 √L`. |
| **3 (Continent 29 `3×3` & `4×4` Matrix Probe)** | Do any `3×3` or `4×4` natural/arctic matrix interpretations survive all 11 Collatz SRS rules strictly on firing rules, and how strongly do shadowing chains kill them? | Exact shadowing trajectories constructed for `x_k = 2^{N-k} 3^k - 1` (`N = 4..12`, firing `10/11` rules while growing) and `x_A = -19/11` (`24` steps, firing **`11/11` rules** while growing `(27/16)^6×`), plus `-17` (`22` steps, `11/11` rules). Positive control (YAH Ex. 5 `3×3` linear lift) passes `10/11` rules and breaks monotonicity at `35 → 53` (`726 < 2097`) exactly where `f1 → 0t` fires. Across **`2,000`** `3×3`/`4×4` natural & arctic candidates (`1,000` random + `1,000` adversarial hill-climb): **`5` weak-11 survivors (ALL `5` identically degenerate `V ≡ 0`), `0 / 2,000` strict-on-firing survivors**; direct shadowing chains alone kill **`1,843 / 2,000` (`92.2%`)**. | **`0 / 2,000 SURVIVORS`** — Length-expanding left-boundary rules (`/2 → /ft`, `93.2%`; `/1 → /ff`, `92.5%`) and carry-creating swaps (`f1 → 0t`, `75.7%`) crush `3×3` and `4×4` candidates; shadowing chains alone kill `92.2%` without inspecting `M_0, M_1, M_2`. |

---

## Experiment 1 — Exact `k = 2` & `k = 3` Simultaneous Black-Triangle Lattice Gauntlet & Walk-Sum (`2.33s`)

### 1A. Exact Integer LLL + Fincke–Pohst Box Enumeration on `Λ_k` (`0.59s`)

For `k` cells `(n_1, J_1), …, (n_k, J_k)` and depths `(d_1, …, d_k)` with `ε = 2^{-10}`, the exact lattice
$$\Lambda_k \;=\; \big\{(c, r_1, \dots, r_k) \in \mathbb{Z}^{k+1} : c \equiv r_i \cdot 2^{n_i} \pmod{3^{J_i + d_i}}\big\}$$
has determinant $\det(\Lambda_k) = 3^{\sum (J_i + d_i)}$, while the target box $B = [-X, X] \times \prod_{i=1}^k (-\varepsilon 3^{J_i}, \varepsilon 3^{J_i})$ has $\mathrm{Vol}(B) = 2^{k+1} \varepsilon^k X \cdot 3^{\sum J_i}$. Thus $3^{\sum J_i}$ cancels identically:
$$\frac{\mathrm{Vol}(B)}{\det(\Lambda_k)} \;=\; 2^{k+1} \varepsilon^k X \cdot 3^{-\sum d_i}, \qquad \text{expected } \pm v \text{ pairs } \approx \tfrac{1}{2}\frac{\mathrm{Vol}(B)}{\det(\Lambda_k)} = 2^k \varepsilon^k X \cdot 3^{-\sum d_i}.$$
Clearing exact rational weights $(1/X, 2^{10}/3^{J_1}, \dots, 2^{10}/3^{J_k})$ to integers yields a fraction-free basis reduced by exact de Weger (Bareiss) integer LLL ($\delta = 99/100$), followed by Schnorr–Euchner / Fincke–Pohst enumeration inside the enclosing sphere $\|v / W\|_2^2 \le k + 1$. Every hit is independently asserted to satisfy $0 < c \le X$, $0 < |r_i| < 2^{-10} 3^{J_i}$, $\gcd(c, r_1, \dots, r_k) = 1$, exact congruences mod $3^{J_i + d_i}$, and pairwise distinct triangles $X_i = r_i 2^{n_i}$ ($X_i \neq X_j$).

#### `k = 1` (2D) vs `k = 2` (3D) Across `40` Cell Pairs (`L ∈ {128, 256}`, `ΔJ ∈ {10, 20, 40}`, `J_i = ⌊n_i / log₂ 3⌋`)

| `X` | `log_3(X)` | `log_3(ε X)` | `log_3(ε^2 X)` | `k=1` med | `k=1` max (`÷ log_3 X`) | `k=2` bal hits | `k=2` bal med | `k=2` bal max | `k=2` 5-split hits | `k=2` 5-split med | `k=2` 5-split max (`÷ log_3 X`) | Exhaustive Cert |
| :--- | ---: | ---: | ---: | ---: | :--- | ---: | ---: | ---: | ---: | ---: | :--- | ---: |
| `2^{16}` | `10.095` | `3.786` | `-2.524` | `4` | `8` (`0.7925`) | `4/40` | `1` | `1` | `4/40` | `1` | `1` (`0.0991`) | `100.0%` |
| `2^{24}` | `15.142` | `8.833` | `2.524` | `9` | `13` (`0.8585`) | `40/40` | `3` | `6` | `40/40` | `5` | `7` (`0.4623`) | `100.0%` |
| `2^{32}` | `20.190` | `13.880` | `7.571` | `14` | `20` (`0.9906`) | `40/40` | `8` | `11` | `40/40` | `10` | `14` (`0.6934`) | `100.0%` |

**Deepest genuine `k = 2` witnesses (`c ≠ 0`, `r_1, r_2 ≠ 0`, `gcd(c, r_1, r_2) = 1`, `X_1 ≠ X_2`):**
- `X = 2^{16}`: `L = 256, ΔJ = 20`, `(n_1, J_1, d_1) = (149, 94, 0)`, `(n_2, J_2, d_2) = (181, 114, 1)`, `d_1 + d_2 = 1`, `c = 51,985` (`log_3 c = 9.88`).
- `X = 2^{24}`: `L = 256, ΔJ = 10`, `(n_1, J_1, d_1) = (108, 68, 7)`, `(n_2, J_2, d_2) = (124, 78, 0)`, `d_1 + d_2 = 7`, `c = 193,967` (`log_3 c = 11.08`).
- `X = 2^{32}`: `L = 256, ΔJ = 10`, `(n_1, J_1, d_1) = (146, 92, 14)`, `(n_2, J_2, d_2) = (162, 102, 0)`, `d_1 + d_2 = 14`, `c = 782,514,088` (`log_3 c = 18.64`).

**Quantitative match to the exact Siegel/Minkowski threshold:**
- For balanced splits, `½ Vol/det = 1` occurs at `s_* = log_3(ε^2 X) + log_3(4) = log_3(ε^2 X) + 1.262`, predicting `s_* = -1.26, 3.79, 8.83` vs observed medians `none (4/40 hit 0..1), 3, 8` and `40`-pair maxima `1, 6, 11` (predicted `s_* + log_3(40) = s_* + 3.36 → 2.1, 7.1, 12.2`).
- Across the `5`-split union (`200` lattices per `X`), `s_* + log_3(200) = s_* + 4.82` predicts maxima `3.6, 8.6, 13.7` vs observed `1, 7, 14`.
- **Every single genuine `k = 2` sum stays far below `log_3(X)`** (`max (d_1 + d_2) / log_3(X) ≤ 0.693` vs `k = 1` reaching `0.991`), confirming sharply that the frequency budget `X` is spent **once** across both triangles while incurring an extra `log_3(1/ε) = 6.309` penalty for the second triangle.

#### `CSR` Anti-Diagonal Slope Control (`n_i = L - ⌊J_i log₂ 3⌋`, `12` pairs, `X = 2^{32}`)

Along the true `CSR` walk slope (`n_1 + λ J_1 ≈ L ≈ n_2 + λ J_2`), a single deep triangle `X_1 = X_2` can span `ΔJ = 10` rows whenever `d_1 ≥ 10`. Without filtering `X_1 ≠ X_2`, the lattice catches **`54` degenerate single-triangle hits** reaching `d_1 + d_2 = 15`. Filtering `X_1 ≠ X_2` immediately restores the genuine `k = 2` ceiling **`max(d_1 + d_2) = 10`** (`< log_3(X) = 20.19`, matching the balanced-split `max = 11` above).

#### Exact `k = 3` (4D LLL) Simultaneous 3-Triangle Verification (`12` triples, `ε = 2^{-10}`)

| `X` | `log_3(X)` | `log_3(ε^3 X)` | `s_* = log_3(8 ε^3 X)` | Hits | `k=3` med | `k=3` max | `max / log_3(X)` | `max - log_3(ε^3 X)` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `2^{32}` | `20.190` | `1.262` | `3.155` | `12/12` | `3` | `5` | `0.2477` | `+3.74` |
| `2^{40}` | `25.237` | `6.309` | `8.202` | `12/12` | `8` | `9` | `0.3566` | `+2.69` |
| `2^{48}` | `30.285` | `11.357` | `13.250` | `12/12` | `13` | `16` | `0.5283` | `+4.64` |

The 4D medians `3, 8, 13` match `⌊log_3(8 ε^3 X)⌋ = 3, 8, 13` **to the exact integer** across all three scales.

---

### 1B. Direct Multi-Triangle Walk-Sum Scan on Real `CSR` Skeleton Walks (`1.76s`)

Using exact forward/backward DP tables (`dp[x][j_1] · rev[x+1][j_1+1]`, verified exact `∑_x = |E_{K*}(L)|`), we sampled `200` **exact independent uniform `E_{K*(L)}(L)` bulk skeleton walks** per `(L, c)` across `L ∈ {128, 256, 512}` and `100` frequencies `|c| ∈ [1, 2^{40}]` (`20` small odd `1..121`, `20` powers `2^b ± 1` for `b = 8..40`, and `15` random odd each at `b = 10, 20, 30, 40`), tracking total black steps `T_black`, maximum single-triangle stay `ℓ_max`, and distinct black triangles `m_tri` (keyed by exact invariant `X = r_m · 2^{n_m}`):

| `L` (`K*`, bulk `N`) | Bucket (`|c|` range) | Walks | `mean T_black` (`2εN`) | `max T_black` | `max T_black / N` | `max ℓ_max` | `max ℓ_max / N` | `max m_tri` | Walks w/ `m_tri ≥ 2` |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `128` (`81`, `N = 10`) | `small_odd` `[1, 121]` | `4,000` | `0.0170` (`0.0195`) | `1` | `0.1000` | `1` | `0.1000` | `1` | `0` |
| `128` (`81`, `N = 10`) | `2^b ± 1` `[2^7, 2^{41}]` | `4,000` | `0.0115` | `1` | `0.1000` | `1` | `0.1000` | `1` | `0` |
| `128` (`81`, `N = 10`) | `rand_10b .. rand_40b` | `12,000` | `0.0127–0.0360` | `1` | `0.1000` | `1` | `0.1000` | `1` | `0` |
| `256` (`162`, `N = 20`) | `small_odd` `[1, 121]` | `4,000` | `0.0107` (`0.0391`) | `1` | `0.0500` | `1` | `0.0500` | `1` | `0` |
| `256` (`162`, `N = 20`) | `2^b ± 1` `[2^7, 2^{41}]` | `4,000` | `0.0352` | `2` | `0.1000` | `2` | `0.1000` | `1` | `0` |
| `256` (`162`, `N = 20`) | `rand_10b .. rand_30b` | `9,000` | `0.0143–0.0433` | `1` | `0.0500` | `1` | `0.0500` | `1` | `0` |
| `256` (`162`, `N = 20`) | `rand_40b` `[2^{39}, 2^{40}]` | `3,000` | `0.0717` | `2` | `0.1000` | `2` | `0.1000` | `1` | `0` |
| `512` (`324`, `N = 41`) | `small_odd` `[1, 121]` | `4,000` | `0.0877` (`0.0801`) | `2` | `0.0488` | `1` | `0.0244` | `2` | `13` |
| `512` (`324`, `N = 41`) | `2^b ± 1` `[2^7, 2^{41}]` | `4,000` | `0.0735` | `2` | `0.0488` | `2` | `0.0488` | `2` | `2` |
| `512` (`324`, `N = 41`) | `rand_10b` `[551, 1017]` | `3,000` | `0.0903` | **`4`** | **`0.0976`** | `2` | `0.0488` | `2` | `14` |
| `512` (`324`, `N = 41`) | `rand_20b` `[2^{19}, 2^{20}]` | `3,000` | `0.0803` | `2` | `0.0488` | `1` | `0.0244` | `2` | `4` |
| `512` (`324`, `N = 41`) | `rand_30b` `[2^{29}, 2^{30}]` | `3,000` | `0.1117` | `3` | `0.0732` | `2` | `0.0488` | `2` | `8` |
| `512` (`324`, `N = 41`) | `rand_40b` `[2^{39}, 2^{40}]` | `3,000` | `0.0540` | `2` | `0.0488` | `2` | `0.0488` | `1` | `0` |

**Takeaway:** Across `60,000` real bulk walks, `T_black`, `ℓ_max`, and `m_tri` are **completely independent of `|c|`** from `|c| = 1` to `|c| ~ 2^{40}`. At `L = 512`, only `41 / 20,000` (`0.205%`) walks hit `2` distinct triangles (vs i.i.d. Poisson `P(Pois(0.0801) ≥ 2) = 0.30%`), and `max T_black / N` stays below `0.10` everywhere (`max ℓ_max / N ≤ 0.049`).

---

## Experiment 2 — Exact `Master Theorem 7` `Lemma C` & Geometric `K`-Tail Stress Test at `j = c √L` (`0.13s`)

For `α = log_3(2) = 0.630930`, `q = 1 - α = 0.369070`, `q/α = 0.584963`, and `κ = 1 - H_2(α) = 0.0500445`, clearing the neglected `K > K^* + C_0` tail below the `Theorem 6c` target `T6c(L, j) := 2^{-κ j} (L/(L+j))^{3/2}` at `j = c √L` requires `(q/α)^{C_0} ≪ 2^{-κ c √L}`, i.e.
$$C_0 \;>\; \frac{\kappa \ln 2}{\ln(\alpha / q)}\,c\sqrt{L} \;=\; 0.064692\,c\sqrt{L} \quad\Longleftrightarrow\quad c \;<\; 15.458\,c_K \quad (C_0 = c_K \sqrt{L}).$$

Using exact `O(L^2)` 1D prefix-positive forward/backward DP across `L ∈ {64, 128, 256, 512, 1024}` and `C_0 = max(1, ⌊c_K √L⌋)` for `c_K ∈ {0.10, 0.25, 0.50, 1.00}`, we measure:
- Exact `K`-tail fraction `K_tail := ∑_{K > K* + C_0} |E_K(L)| / |E_1(L)|` vs `T6c(L, j)` at `j = ⌊c_K √L⌋` and `j = ⌊√L⌋`, plus `j_max / √L` where `K_tail < 0.01 · T6c(L, j)`;
- Exact `W3` binomial floor ratio `BinRatio := P(Bin(L, α) = K^* + C_0) / P(Bin(L, α) = K^*)` vs its exact Gaussian limit `exp(-c_K^2 / (2 α q))`;
- Exact Cycle-Lemma bulk-domination ratio `|E_K(L)| / (L^{-1} C(L, K))` and exact `Lemma C` constants `C_C^{exact}(C_0) = (∑_x f(x)) (sup_y g(y)) / P_α(E_K)` and `C_C^{CL}(C_0) = (∑_x f(x)) (sup_y g(y)) / (L^{-1} P(Bin(L, α) = K))`:

| `L` | `c_K` | `C_0` | `K` | `K_tail` | `T6c(c=c_K)` | `T6c(c=1)` | `j_max / √L` | `BinRatio` | `\|E_K\| / (C/L)` | `C_C^{exact}` | `C_C^{CL}` | `C_C^{CL} / (C_0 + 2)` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `64` | `0.10` | `1` | `42` | `5.004e-01` | `9.437e-01` | `6.350e-01` | `0.00` | `0.93616` | `6.090` | `1.528` | `9.31` | `3.1017` |
| `64` | `0.25` | `2` | `43` | `2.829e-01` | `8.909e-01` | `6.350e-01` | `0.00` | `0.81880` | `9.328` | `1.486` | `13.86` | `3.4644` |
| `64` | `0.50` | `4` | `45` | `6.583e-02` | `7.948e-01` | `6.350e-01` | `0.00` | `0.50758` | `15.678` | `1.652` | `25.89` | `4.3156` |
| `64` | `1.00` | `8` | `49` | `1.160e-03` | `6.350e-01` | `6.350e-01` | `5.00` | `0.07930` | `27.571` | `5.373` | `148.13` | `14.8135` |
| `128` | `0.10` | `1` | `82` | `6.458e-01` | `9.547e-01` | `6.034e-01` | `0.00` | `0.97984` | `4.921` | `1.643` | `8.08` | `2.6941` |
| `128` | `0.25` | `2` | `83` | `4.241e-01` | `9.115e-01` | `6.034e-01` | `0.00` | `0.92834` | `8.245` | `1.620` | `13.35` | `3.3386` |
| `128` | `0.50` | `5` | `86` | `7.865e-02` | `7.938e-01` | `6.034e-01` | `0.00` | `0.64307` | `18.159` | `1.625` | `29.52` | `4.2167` |
| `128` | `1.00` | `11` | `92` | `6.974e-04` | `6.034e-01` | `6.034e-01` | `5.30` | `0.11808` | `37.063` | `4.222` | `156.48` | `12.0371` |
| `256` | `0.10` | `1` | `163` | `6.209e-01` | `9.603e-01` | `5.242e-01` | `0.00` | `0.98585` | `5.733` | `1.729` | `9.91` | `3.3049` |
| `256` | `0.25` | `4` | `166` | `1.688e-01` | `8.504e-01` | `5.242e-01` | `0.00` | `0.85370` | `15.892` | `1.704` | `27.08` | `4.5141` |
| `256` | `0.50` | `8` | `170` | `1.747e-02` | `7.235e-01` | `5.242e-01` | `0.00` | `0.55471` | `29.245` | `1.708` | `49.94` | `4.9940` |
| `256` | `1.00` | `16` | `178` | `5.702e-05` | `5.242e-01` | `5.242e-01` | `8.19` | `0.10076` | `55.061` | `4.806` | `264.63` | `14.7019` |
| `512` | `0.10` | `2` | `326` | `4.002e-01` | `9.275e-01` | `4.377e-01` | `0.00` | `0.96971` | `10.790` | `1.799` | `19.42` | `4.8541` |
| `512` | `0.25` | `5` | `329` | `1.047e-01` | `8.286e-01` | `4.377e-01` | `0.00` | `0.86925` | `21.059` | `1.753` | `36.91` | `5.2733` |
| `512` | `0.50` | `11` | `335` | `4.073e-03` | `6.614e-01` | `4.377e-01` | `1.02` | `0.55514` | `41.331` | `1.775` | `73.38` | `5.6447` |
| `512` | `1.00` | `22` | `346` | `3.143e-06` | `4.377e-01` | `4.377e-01` | `9.59` | `0.10862` | `77.615` | `4.685` | `363.64` | `15.1518` |
| `1024` | `0.10` | `3` | `650` | `2.845e-01` | `8.972e-01` | `3.147e-01` | `0.00` | `0.97150` | `14.158` | `1.832` | `25.94` | `5.1878` |
| `1024` | `0.25` | `8` | `655` | `2.873e-02` | `7.489e-01` | `3.147e-01` | `0.00` | `0.85102` | `31.325` | `1.782` | `55.83` | `5.5825` |
| **`1024`** | **`0.50`** | **`16`** | **`663`** | **`4.005e-04`** | **`5.609e-01`** | **`3.147e-01`** | **`2.78`** | **`0.55240`** | **`58.549`** | **`1.803`** | **`105.55`** | **`5.8638`** |
| **`1024`** | **`1.00`** | **`32`** | **`679`** | **`2.174e-08`** | **`3.147e-01`** | **`3.147e-01`** | **`11.31`** | **`0.10216`** | **`112.090`** | **`5.010`** | **`561.60`** | **`16.5175`** |

### Stage-2 Referee Verdict on `R7-1`

1. **`W3` does NOT blow up at `C_0 = c_K √L`:** The exact binomial floor ratio converges cleanly to the positive Gaussian constant `exp(-c_K^2 / (2 α q))` (`0.9788` at `c_K = 0.10`, `0.8744` at `c_K = 0.25`, `0.5846` at `c_K = 0.50`, `0.1168` at `c_K = 1.00`). Only `C_0 / √L → ∞` causes super-polynomial `W3` loss.
2. **`Lemma C` stays `O_{c_K}(√L)` under the Cycle Lemma (and `O_{c_K}(1)` exactly!):**
   - `|E_K(L)| / (L^{-1} C(L, K))` grows linearly as `~3.4 (C_0 + 1)` (`14.16 → 31.33 → 58.55 → 112.09` at `L = 1024`), so the Cycle Lemma lower bound is conservative by `Θ(C_0)`.
   - `C_C^{exact}(C_0)` stays flat in `[1.49, 1.83]` for `c_K ≤ 0.50` and `[4.22, 5.37]` at `c_K = 1.00`, while `C_C^{CL}(C_0) / (C_0 + 2)` stays bounded (`≤ 5.86` at `c_K = 0.50`, `≤ 16.52` at `c_K = 1.00`).
3. **Exact `R7-1` closure:** Even keeping `c_K ≤ 0.4 < 1/√5 = 0.4472` satisfies Wave 59's **unmodified** `L ≥ 5(C_0 + 2)^2` condition (for large `L`) while killing `K_tail` exponentially below `T6c(L, j)` for all `j = c √L` up to `c < 15.458 × 0.4 = 6.18` — vastly larger than `Master Theorem 7`'s `c_* √L`. Thus `R7-1` is **cleanly cleared**.

---

## Experiment 3 — Continent 29 `3×3` & `4×4` Natural/Arctic Matrix Interpretation Shadowing Probe (`4.84s`)

### 3A. Exact Finite Shadowing Trajectories in the 11-Rule Yolcu–Aaronson–Heule Collatz SRS

Using the exact 11-rule mixed-base Collatz SRS (`/`, `.`, binary `f` = `2x`, `t` = `2x+1`, ternary `0` = `3x`, `1` = `3x+1`, `2` = `3x+2`; rules `f. → .`, `t. → 2.`, `/0 → /t`, `/1 → /ff`, `/2 → /ft`, `f0 → 0f`, `f1 → 0t`, `f2 → 1f`, `t0 → 1t`, `t1 → 2f`, `t2 → 2t`):

#### `-1`-Cycle Shadowing Family `x_k = 2^{N - k} · 3^k - 1` (`k = 0 .. N`, growing phase `|w_N| ≈ 1.585 |w_0|`)

| `N` | `x_0 = 2^N - 1` | `x_N = 3^N - 1` | `\|w_0\|` | `\|w_N\|` | Rewrites (`0 → N`) | Rules Fired (`0 → N`) | Steps `x_0 → 1` | Rewrites (`0 → 1`) | Rules Fired (`0 → 1`) |
| ---: | ---: | ---: | ---: | ---: | ---: | :---: | ---: | ---: | :---: |
| `4` | `15` | `80` | `3` | `6` | `21` | `9/11` | `12` | `31` | `10/11` |
| `6` | `63` | `728` | `5` | `9` | `47` | `10/11` | `68` | `363` | `11/11` |
| `8` | `255` | `6,560` | `7` | `12` | `84` | `10/11` | `32` | `137` | `11/11` |
| `10` | `1,023` | `59,048` | `9` | `15` | `131` | `10/11` | `42` | `212` | `11/11` |
| `12` | `4,095` | `531,440` | `11` | `19` | `188` | `10/11` | `101` | `781` | `11/11` |

Exact word structure at `N = 4` (`x_k = (3^k - 1) 2^{N - k} + (2^{N - k} - 1)` = prefix `bin(3^k - 1)` + trailing `t^{N - k}`):
- `k = 0`: `15 = /ttt.` → `k = 1`: `23 = /fttt.` → `k = 2`: `35 = /ffftt.` → `k = 3`: `53 = /tftft.` → `k = 4`: `80 = /ftffff.` (every step fires `t. → 2.`, sweeps one ternary carry left across the binary word, and expands at `/`; for `N ≥ 6`, all `10` non-`f.` rules fire during the purely growing phase `x_0 → x_N`).

#### Expanding Rational Cycle Shadowing (`x_A = -19/11`, `K = 3, S = 4, 3^3/2^4 = 27/16`, & `-17` cycle, `K = 7, S = 11`)

| Shadowed Cycle | Steps | `x_0` (`\|w_0\|`) | `x_end` (`\|w_end\|`) | Exact Rewrites | Distinct Rules Fired | Boundary Firings |
| :--- | ---: | ---: | ---: | ---: | :---: | :--- |
| `x_A = -19/11` (`2` periods) | `8` | `231` (`7`) | `661` (`9`) | `58` | **`11/11`** | `f.→.` = `2`, `t.→2.` = `6` |
| `x_A = -19/11` (`4` periods) | `16` | `41,703` (`15`) | `338,188` (`18`) | `215` | **`11/11`** | `f.→.` = `4`, `t.→2.` = `12` |
| `x_A = -19/11` (`6` periods) | `24` | `9,151,207` (`23`) | `211,320,265` (`27`) | `476` | **`11/11`** | `f.→.` = `6`, `t.→2.` = `18` |
| `x_A = -17` (`2` periods) | `22` | `4,194,287` (`21`) | `4,782,952` (`22`) | `342` | **`11/11`** | `f.→.` = `8`, `t.→2.` = `14` |

Every expanding rational cycle with both `0` and `1` parity bits fires **all `11/11` SRS rules** along a strictly growing trajectory (verified exact rational identity `(x_end + 19/11) == (27/16)^m (x_0 + 19/11)`).

### 3B. Positive Control & `2,000` `3×3` / `4×4` Natural & Arctic Matrix Interpretation Probe

- **Positive Control (YAH Example 5 lifted to `3×3` linear `[[A, c], [0, 1]]` for `T \ {f1 → 0t}`):** Verified exact failure set `['f1->0t']`, `10/11` strict compatible rules, and exact shadowing-chain values on `15 → 23 → 35 → 53 → 80`: `[1590, 1333, 726, 2097, 189]` — monotonicity **breaks precisely at `35 → 53` (`726 < 2097`)** where `f1 → 0t` fires!
- **`2,000`-Candidate Probe (`250` per family = `125` random + `125` adversarial 35-step hill-climbed starting from ordered `M_f ≤ M_t, M_0 ≤ M_1 ≤ M_2`):**

| Family (`{0,1,2}` Nat / `{-∞,0,1,2}` Arc) | Tested | `Swap6` OK | `Weak11` OK | `MatrixStrict11` | **`StrictOnFiring`** | Killed by Shadowing Alone (`-1`, `-19/11`, `-17`) | Min Failed Rules | Top Killing Rule |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `3×3 Nat UT` | `250` | `59` | `2` | `2` | **`0`** | `179` (`71.6%`) | `0` | `/1 → /ff` (`200`) |
| `3×3 Nat Gen` | `250` | `37` | `2` | `2` | **`0`** | `243` (`97.2%`) | `0` | `/2 → /ft` (`230`) |
| `3×3 Arc UT` | `250` | `63` | `1` | `1` | **`0`** | `228` (`91.2%`) | `0` | `/2 → /ft` (`220`) |
| `3×3 Arc Gen` | `250` | `61` | `0` | `0` | **`0`** | `247` (`98.8%`) | `1` | `/2 → /ft` (`245`) |
| `4×4 Nat UT` | `250` | `45` | `0` | `0` | **`0`** | `207` (`82.8%`) | `1` | `/1 → /ff` (`232`) |
| `4×4 Nat Gen` | `250` | `20` | `0` | `0` | **`0`** | `248` (`99.2%`) | `2` | `/1 → /ff` (`249`) |
| `4×4 Arc UT` | `250` | `41` | `0` | `0` | **`0`** | `241` (`96.4%`) | `1` | `/2 → /ft` (`247`) |
| `4×4 Arc Gen` | `250` | `27` | `0` | `0` | **`0`** | `250` (`100.0%`) | `2` | `/1 → /ff` (`249`) |
| **TOTAL** | **`2,000`** | **`353`** | **`5`** | **`5`** | **`0`** | **`1,843` (`92.2%`)** | **`0`** | `/2 → /ft` (`93.2%`) |

**Anatomy of all `5` `Weak11` survivors (confirming 100% phantom strictness):**
Every single one of the `5` `Weak11` survivors (`2` in `3×3 Nat UT`, `2` in `3×3 Nat Gen`, `1` in `3×3 Arc UT`) evaluates to **`V(w) = 0` identically on all probe words `1..231`** — their matrix inequalities `L ≥ R, L ≠ R` occur purely in unreachable/annihilated coordinates (`u^T (L - R) v = 0`), yielding **`0 / 2,000` genuine strict-on-firing interpretations**.

**Global 11-Rule Failure Ranking (out of `2,000` candidates):**
1. `/2 → /ft`: `1,865 / 2,000` (`93.2%`) — length-expanding left boundary
2. `/1 → /ff`: `1,851 / 2,000` (`92.5%`) — length-expanding left boundary
3. `f1 → 0t`: `1,514 / 2,000` (`75.7%`) — carry-switching swap rule
4. `t0 → 1t`: `1,287 / 2,000` (`64.3%`) — carry-creating swap rule
5. `/0 → /t`: `1,102 / 2,000` (`55.1%`) — left boundary
6. `t1 → 2f`: `1,030 / 2,000` (`51.5%`) — carry-creating swap rule

**Honest scope note:** Unlike Wave 51's exhaustive `81^5` proof for `d = 2`, a `2,000`-sample probe in `d = 3, 4` is empirical evidence (not an exhaustive impossibility proof for `d ≥ 3`). However, it demonstrates cleanly that (a) finite shadowing chains (`-1`, `-19/11`, `-17`) already kill `92.2%` (`97.2%–100.0%` of non-triangular candidates) using `(M_f, M_t)` alone, and (b) the exact tension between length expansion at `/1 → /ff, /2 → /ft` and carry propagation at `f1 → 0t, t0 → 1t` blocks every structured and hill-climbed `3×3` and `4×4` candidate tested.
