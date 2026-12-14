# Wave 64 Track 2 — Exact Gate-0 Fast-Kill Test for Occupation-Measure `CSR` & Continent 29 Pruned `d = 3` Natural/Arctic Matrix Interpretation Exhaustive Search

> **Script:** [`scripts/gauntlet_wave64_occupation_csr_and_d3_sat.py`](../../scripts/gauntlet_wave64_occupation_csr_and_d3_sat.py) (pure Python 3 stdlib, `python3 -m py_compile` clean, `exit 0`, **17.97s** total runtime: `7.76s` Exp 1 + `10.21s` Exp 2).
> **Related Context:** [`research/theorems/csr-continuation-equidistribution.md`](../theorems/csr-continuation-equidistribution.md) & [`research/experiments/wave63-k2-lattice-and-matrix.md`](wave63-k2-lattice-and-matrix.md).

---

## Executive Summary & Verdicts

| Experiment | Target Question | Key Exact Measurement | Honest Verdict |
| :--- | :--- | :--- | :--- |
| **1 (Occupation-Measure `CSR` Gate-0 Fast-Kill, Exact 2D DP, `L ≤ 192`)** | Does `U_K^{exact}(c)` stay `≪ 2^{-(1/2+κ)j}` for LLL-crafted adversarial odd `c ≤ 2^{3j}` at `j ∈ {⌊√L⌋, ⌊L/8⌋, ⌊2√L⌋}`, confirming the `O(j/√L)` narrow-wedge occupation-measure route past `√L`? | On `[K/4, K/2]` (`N = ⌊K/8⌋`): **`9/9` blow past `2^{-(1/2+κ)j}`** (`k1_early`: `U_modal = 0.199–0.987`, `U_sup = 0.206–1.000`, up to **`99.94×` above random** and **`26,880×` above `T_parseval`**; `E[T_black] = 4.62–10.54`, `max_walk = 15/15`, `max_hfrac11 = 50.9%–55.1%`, and `k1_prelow` reaches **`82.5%` single-row black fraction** and `U_sup = 0.9988`!). On `3×` wider bulk `[K/8, 7K/8]` (`N_wide = 3⌊K/8⌋`, where random `c` clears `T_parseval` by `40×–120×`): **`3/3` clear at `j = ⌊√L⌋`**, yet **`6/6` blow past `T_parseval` at `j ∈ {⌊L/8⌋, ⌊2√L⌋}`** (`L = 192, j = 27`: `Adv = 3.47e-4` [`sup = 7.97e-4`, `432×` above random] vs `T_pars = 3.38e-5`), matching the exact single-wedge capacity law `j < 0.459 N` (`0.109 L` on `[K/8, 7K/8]`, `0.036 L` on `[K/4, K/2]`) **`18/18` (`100%`)**. | **`FAILS GATE-0 AT j ∈ {⌊L/8⌋, ⌊2√L⌋}` (NAIVE `O(j/√L)` WEDGE HOPE KILLED)** — A single `k = 1` Minkowski wedge has horizontal width `λ d ≈ 3 j - 11 ≫ √(d/2)`, trapping `Θ(1)` of `Q_x` walks (`51%–82.5%` row black fraction!) and destroying `d/2 ≈ 0.946 j` steps. However, `k = 2, 3` adversaries are strictly weaker than `k = 1`, leaving a **narrow linear-scale window `j < c_* L` (`c_* ≤ 0.11–0.14`)** ONLY if a proof replaces `L2` with `O(1)` per-white-step gain, widens the bulk window, and bounds `∑ d(X_i)` (`H_sum`). |
| **2 (Continent 29 Pruned `d = 3` Natural & Arctic Exhaustive + General Search)** | Does ANY genuine non-degenerate `3×3` natural or arctic matrix interpretation survive all 11 YAH Collatz SRS rules and uniformly strictly orient at least one allowed rule? | **2A (`3×3` UT Natural `{0,1}`, `100%` exhaustive over `2^{30} = 1.074 × 10^9` matrix tuples × all active `u, w ∈ {0,1,2}^3`):** `27,969` swap+boundary active tuples, `7,531` `weak11` (`229,862` `(M,u,w)` triples), `492` degenerate finite-prefix-only indicators (`1_{|w|≥1}`), **`0` uniform rule-removal survivors** (`0.48s`). **2B (`3×3` UT Arctic `{-∞,0,1}`, `100%` exhaustive bitmask over `3^{30} = 2.059 × 10^{14}` tuples, std `e_0^T, e_2`):** `1,042,846` `weak11`, `87,878` short-context strict candidates, **`0` uniform rule-removal survivors** (`4.13s`). **2C (Extended UT `{0,1,2}` / `{-∞,0,1,2}`):** `99,825` active-`D_0` `weak11` (`100%` exhaustive for Natural `{0,1,2}`), **`0` uniform strict survivors**. **2D (`5,000` general non-UT `3×3` hill-climb enforcing `rank(M_◁) < 3`):** `7` `weak11`, **`0` uniform strict survivors**, `4,755/5,000` (`95.1%`) killed by shadowing chains alone. | **`0` GENUINE SURVIVORS (`d = 3` UT EXHAUSTIVELY KILLED; GENERAL `d = 3` STRONGLY REFUTED)** — Exhaustively ruled out across `2.06 × 10^{14}` `3×3` UT Arctic `{-∞,0,1}`, `1.07 × 10^9` `3×3` UT Natural `{0,1}`, and `154,166` active-`D_0` `3×3` UT Natural `{0,1,2}`, with `0 / 5,000` general rank-deficient `3×3` survivors. |

---

## Experiment 1 — Exact Gate-0 Fast-Kill Test for Occupation-Measure `CSR` (`7.76s`)

### 1.1 Exact Model & Self-Check Diagnostics

- **Critical-slope skeleton walk `Q_x`:** `α = 1 / log_2 3 = 0.630930`, `q = 1 - α = 0.369070`, `κ = 1 - H_2(α) = 0.0500445`, `P(G = g) = (g - 1) α^2 q^{g-2}` truncated cleanly at `g ≤ 32` and renormalized (omitted tail `1.9 × 10^{-13}`).
- **Exact phase-doubling factor:** At `(n, J)` and step `G`, `θ(n, J) = (c · 2^{-n} mod 3^J) / 3^J` and
  $$g_{\mathrm{exact}}(n, J, G) \;=\; \left|\frac{1}{G - 1}\sum_{r=0}^{G-2} e\!\left(2^r \theta(n, J)\right)\right|.$$
  For an ideal uniform-phase white step, `𝔼_{G, θ}[g_exact(θ, G)] = 0.73367 = 2^{-0.4468}` per step (matching `Theorem 5`'s empirical full-walk rate `0.3155 × 0.4468 ≈ 0.141` bits/`L`).
- **Conservative `L2` indicator bounds** (pointwise `g_exact ≤ g_L2` asserted across the entire DP with zero violations):
  - Standard `(M_0 = 8, ε = 2^{-11})`: `γ = 3.3616 × 10^{-7}`, `P(4 ≤ G ≤ 8) = 0.30304`, white per-step drop `1.0187 × 10^{-7}`.
  - Sharper `(M_0 = 6, ε = 2^{-7})`: `γ = 1.2047 × 10^{-4}`, `P(4 ≤ G ≤ 6) = 0.27964`, white per-step drop `3.3689 × 10^{-5}`.
- **Exact 2D backward DP band `|f_m| ≤ 4√L`:** Maximum modal escape mass across all `(L, j, c)` runs is **`1.585 × 10^{-11}`** (`≪ 10^{-3}`), with conservative boundary value `1.0` outside the band.
- **Adversarial frequency suite per `(L, j)` (`X = 2^{3j}`):** `13` adversarial odd frequencies — `(a)` 3 `k = 1` deep LLL hits (`k1_early` at `J_start` along `f_m = 0`, `k1_mid` at midpoint of `[K/4, K/2]` along `f_m = 0`, and `k1_prelow` at `J_start - 4, f_0 = -√L` testing worst-case expanding wedge sweep), `(b)` `k = 2` (`k2_stack`) and `k = 3` (`k3_stack`) simultaneous distinct-triangle LLL hits along `f_m = 0`, `(c)` `c ∈ {1, 3, 5, 7, 19, 55, 2^{3j} - 1, 2^{3j} + 1}` — benchmarked against `10` matched random odd `c ∈ [1, X]`.

### 1.2 Standard Bulk Window `2m ∈ [K/4, K/2]` (`N = ⌊K/8⌋`)

| `L` | `j` (`tag`) | `N` | `T_pars = 2^{-(1/2+κ)j}` | `U_white` | `RandMed` | `AdvMax (modal)` | `AdvSup (|f_0|≤2√L)` | Worst Adv (`LLL`) | `𝔼[T_b11]` (Rand) | `MaxW11` | `AvgHF11` | `MaxHF11` | Clears `T_pars`? |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- | :--- | :---: | ---: | ---: | :---: |
| `96` | `9` (`⌊√L⌋`) | `7` | `3.23e-02` | `1.14e-01` | `1.25e-01` | **`6.84e-01`** | `6.85e-01` | `k1_early (d=10)` | `4.623` (`0.000`) | `6/7` | `0.2195` | `0.4390` | **NO (BLOW)** |
| `96` | `12` (`⌊L/8⌋`) | `7` | `1.03e-02` | `1.14e-01` | `1.17e-01` | **`9.79e-01`** | `9.79e-01` | `k1_early (d=16)` | `4.616` (`0.000`) | `7/7` | `0.2509` | `0.4878` | **NO (BLOW)** |
| `96` | `19` (`⌊2√L⌋`) | `7` | `7.14e-04` | `1.14e-01` | `1.05e-01` | **`9.87e-01`** | `1.00e+00` | `k1_early (d=29)` | `5.325` (`0.001`) | `7/7` | `0.3171` | `0.5366` | **NO (BLOW)** |
| `144` | `12` (`⌊√L⌋`) | `11` | `1.03e-02` | `3.32e-02` | `3.76e-02` | **`5.11e-01`** | `5.21e-01` | `k1_early (d=17)` | `6.648` (`0.000`) | `9/11` | `0.2672` | `0.5306` | **NO (BLOW)** |
| `144` | `18` (`⌊L/8⌋`) | `11` | `1.05e-03` | `3.32e-02` | `2.89e-02` | **`9.72e-01`** | `9.98e-01` | `k1_early (d=31)` | `8.556` (`0.000`) | `11/11` | `0.4267` | `0.5510` | **NO (BLOW)** |
| `144` | `24` (`⌊2√L⌋`) | `11` | `1.06e-04` | `3.32e-02` | `3.13e-02` | **`9.57e-01`** | `9.97e-01` | `k1_early (d=40)` | `7.513` (`0.000`) | `11/11` | `0.3265` | `0.5306` | **NO (BLOW)** |
| `192` | `13` (`⌊√L⌋`) | `15` | `7.04e-03` | `9.61e-03` | `9.51e-03` | **`1.99e-01`** | `2.06e-01` | `k1_early (d=18)` | `6.908` (`0.004`) | `10/15` | `0.1906` | `0.5088` | **NO (BLOW)** |
| `192` | `24` (`⌊L/8⌋`) | `15` | `1.06e-04` | `9.61e-03` | `9.37e-03` | **`9.37e-01`** | `9.99e-01` | `k1_early (d=39)` | `10.543` (`0.006`) | `15/15` | `0.3591` | `0.5263` | **NO (BLOW)** |
| `192` | `27` (`⌊2√L⌋`) | `15` | `3.38e-05` | `9.61e-03` | `1.06e-02` | **`9.09e-01`** | `9.91e-01` | `k1_early (d=44)` | `8.823` (`0.000`) | `15/15` | `0.3380` | `0.5088` | **NO (BLOW)** |

*(At `ε = 2^{-7}` for `k1_early` at `L = 192`: `j = 13` gives `E[T_b7] = 9.38/15`, `MaxHF7 = 0.5789`, `L2_shp_drop = 1.89e-4`; `j = 24` gives `E[T_b7] = 13.81/15`, `MaxW7 = 15/15`, `MaxHF7 = 0.6140`, `L2_shp_drop = 4.00e-5`; `j = 27` gives `E[T_b7] = 13.22/15`, `MaxW7 = 15/15`, `MaxHF7 = 0.5789`, `L2_shp_drop = 6.00e-5`.)*

### 1.3 Wider-Bulk Diagnostic `2m ∈ [K/8, 7K/8]` (`N_wide = 3 ⌊K/8⌋`) — Separating Window Length from Adversarial Wedge Blow-Up

Because `N = ⌊K/8⌋ ≈ 0.0789 L` has white-walk capacity only `2^{-0.0353 L}`, we also ran the exact 2D DP on `3×` as many bulk steps `2m ∈ [K/8, 7K/8]` (`N_wide = 21, 33, 45`), where both `U_white` and random `c` clear `T_parseval` by **`40×–120×`**:

| `L` | `j` (`tag`) | `N_w` | `T_pars` | `T_L1 = 2^{-(1+κ)j}` | `U_whiteW` | `RandU` | `AdvLLL_M` | `AdvLLL_S` | `E[Tb11]` | `MaxW` | `AvgHF11` | `MaxHF11` | Clears `T_pars`? |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: | ---: | ---: | :---: |
| `96` | `9` (`⌊√L⌋`) | `21` | `3.23e-02` | `1.43e-03` | `1.50e-03` | `2.47e-03` | `5.58e-03` | `1.54e-02` | `3.75` | `14/21` | `0.0790` | `0.4390` | **YES** |
| `96` | `12` (`⌊L/8⌋`) | `21` | `1.03e-02` | `1.61e-04` | `1.50e-03` | `1.25e-03` | **`1.49e-02`** | `2.13e-02` | `4.76` | `16/21` | `0.1382` | `0.5122` | **NO (BLOW)** |
| `96` | `19` (`⌊2√L⌋`) | `21` | `7.14e-04` | `9.87e-07` | `1.50e-03` | `1.12e-03` | **`1.18e-01`** | `1.53e-01` | `9.75` | `17/21` | `0.3136` | `0.5366` | **NO (BLOW)** |
| `144` | `12` (`⌊√L⌋`) | `33` | `1.03e-02` | `1.61e-04` | `3.64e-05` | `5.40e-05` | `5.94e-04` | `6.46e-04` | `5.48` | `18/33` | `0.0921` | `0.5306` | **YES** |
| `144` | `18` (`⌊L/8⌋`) | `33` | `1.05e-03` | `2.04e-06` | `3.64e-05` | `2.69e-05` | **`7.53e-03`** | `9.54e-03` | `11.54` | `27/33` | `0.2331` | `0.5510` | **NO (BLOW)** |
| `144` | `24` (`⌊2√L⌋`) | `33` | `1.06e-04` | `2.59e-08` | `3.64e-05` | `4.85e-05` | **`1.51e-02`** | `1.81e-02` | `11.56` | `26/33` | `0.2690` | `0.5306` | **NO (BLOW)** |
| `192` | `13` (`⌊√L⌋`) | `45` | `7.04e-03` | `7.78e-05` | `8.86e-07` | `6.85e-07` | `1.02e-05` | `1.97e-05` | `5.17` | `21/45` | `0.0659` | `0.5088` | **YES** |
| `192` | `24` (`⌊L/8⌋`) | `45` | `1.06e-04` | `2.59e-08` | `8.86e-07` | `1.23e-06` | **`1.93e-04`** | `4.86e-04` | `11.16` | `31/45` | `0.1801` | `0.5263` | **NO (BLOW)** |
| `192` | `27` (`⌊2√L⌋`) | `45` | `3.38e-05` | `2.92e-09` | `8.86e-07` | `8.04e-07` | **`3.47e-04`** | `7.97e-04` | `11.02` | `34/45` | `0.2039` | `0.5088` | **NO (BLOW)** |

### 1.4 Head-to-Head Adversarial Class Breakdown at `L = 192` (`[K/4, K/2]`, `N = 15`)

| `j` (`tag`) | Class | LLL Depth Meta | `U_modal` | `U_sup` | `U_modal / RandMed` | `𝔼[T_b11]` | `MaxW11` | `AvgHF11` | `MaxHF11` |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | :---: | ---: | ---: |
| `13` (`⌊√L⌋`) | `k1_early` | `d=18@J34` | `1.990e-01` | `2.062e-01` | `20.93×` | `6.908` | `10/15` | `0.1906` | `0.5088` |
| `13` (`⌊√L⌋`) | `k1_mid` | `d=17@J48` | `6.877e-02` | `1.653e-01` | `7.23×` | `6.581` | `9/15` | `0.1743` | `0.4912` |
| `13` (`⌊√L⌋`) | `k1_prelow` | `d=17@J30` | `2.362e-02` | `8.272e-02` | `2.48×` | `4.041` | `6/15` | `0.1450` | `0.4737` |
| `13` (`⌊√L⌋`) | `k2_stack` | `sd=13(e2^-11)` | `8.431e-02` | `1.193e-01` | `8.86×` | `5.004` | `8/15` | `0.0585` | `0.2105` |
| `13` (`⌊√L⌋`) | `k3_stack` | `sd=6(e2^-11)` | `2.320e-02` | `5.438e-02` | `2.44×` | `2.747` | `5/15` | `0.0211` | `0.1053` |
| `13` (`⌊√L⌋`) | `small_7` / `2^{3j}-1` | struct / edge | `1.422e-02` | `1.929e-02` | `1.50×` | `0.000` | `2/15` | `0.0000` | `0.0000` |
| `24` (`⌊L/8⌋`) | **`k1_early`** | **`d=39@J34`** | **`9.367e-01`** | `9.367e-01` | **`99.94×`** | `10.543` | **`15/15`** | `0.3591` | `0.5263` |
| `24` (`⌊L/8⌋`) | **`k1_prelow`** | **`d=37@J30`** | `3.401e-01` | **`9.988e-01`** | `36.29×` | **`12.352`** | `14/15` | **`0.5673`** | **`0.8246`** |
| `24` (`⌊L/8⌋`) | `k2_stack` / `k3_stack` | `sd=14` / `sd=21` | `8.174e-02` | `1.326e-01` | `8.72×` | `5.702` | `9/15` | `0.0760` | `0.2456` |
| `27` (`⌊2√L⌋`) | **`k1_early`** | **`d=44@J34`** | **`9.086e-01`** | `9.086e-01` | **`86.02×`** | `8.823` | **`15/15`** | `0.3380` | `0.5088` |
| `27` (`⌊2√L⌋`) | **`k1_prelow`** | **`d=45@J30`** | `5.938e-01` | **`9.912e-01`** | `56.21×` | **`12.013`** | `14/15` | **`0.4901`** | **`0.7544`** |
| `27` (`⌊2√L⌋`) | `k2_stack` / `k3_stack` | `sd=14` / `sd=21` | `9.616e-02` | `1.335e-01` | `9.10×` | `6.369` | `9/15` | `0.0877` | `0.2632` |

### 1.5 Exact Analytical Explanation & Gate-0 Verdict

1. **Why the Naive `O(j/√L)` Narrow-Wedge Hypothesis Fails Gate-0:**
   - By `Lemma T`, a single `k = 1` Minkowski triangle at `|c| ≤ X = 2^{3j}` has depth `d ≈ (3j - 11)/log_2 3 ≈ 1.893 j - 6.9` and horizontal wedge width `W_wedge = λ d ≈ 3 j - 11` over `t = d/2 ≈ 0.946 j` skeleton steps.
   - Because `W_wedge ≈ 3 j ≫ √(d/2) ≈ √j`, a random walk starting inside the wedge stays trapped for all `d/2` steps with probability **`Θ(1)`** (NOT `O(j/√L)`!). At `j ≥ √L`, `W_wedge ≥ 3√L` already covers **`50.9%–82.5%`** of the entire `|f_m| ≤ 2√L` band (`k1_early` covers the upper half `f ≥ 0`; `k1_prelow` sweeps across `[-√L, +2√L]` and reaches `MaxHF11 = 82.46%` and `U_sup = 0.9988`).
   - Thus a single `k = 1` wedge imposes a hard lower bound `sup_x U_K^{exact}(c) ≥ c_0 · 2^{-0.4468 (N - 0.946 j)}`. Clearing `2^{-(1/2 + κ) j} = 2^{-0.550045 j}` requires
     $$0.4468\,(N - 0.946 j) \;>\; 0.550045 j \quad\Longleftrightarrow\quad j \;<\; 0.459\,N.$$
   - This single formula predicts `j < 0.0363 L` on `[K/4, K/2]` (`3.5, 5.2, 7.0` → **`9/9` FAIL**, observed **`9/9` FAIL**) and `j < 0.109 L` on `[K/8, 7K/8]` (`10.5, 15.7, 20.9` → **`j = ⌊√L⌋` PASSES `3/3`**, **`j = ⌊L/8⌋, ⌊2√L⌋` FAIL `6/6`** → observed **`9/9` EXACT MATCH**!).
2. **Exact Strategic Takeaway for Wave 64+:**
   - **Killed:** Occupation-measure `CSR` on `[K/4, K/2]` past `j = 0.036 L`, any `O(j/√L)` narrow-wedge escape claim at `j ≥ √L`, and any conservative `L2`-indicator proof (`10^{-7}` to `3 × 10^{-5}` per step cannot clear `T_parseval` at any `L ≤ 192`).
   - **What survives:** Because `k = 2` and `k = 3` simultaneous LLL hits are strictly weaker than `k = 1` (paying `-log_3(1/ε)` per extra triangle), a single triangle only costs `0.946 j` steps. Thus a **linear-scale `CSR` window `j < c_* L`** (`c_* ≈ 0.109` on `[K/8, 7K/8]`, up to `0.145` on full `[2, K]`) remains mathematically consistent with `U_K^{exact}`, **provided** one uses a wider bulk window (`N = Ω(L)`), sharp `O(1)` per-white-step cancellation (beyond `L2`), and a multi-triangle sum-of-depths bound (`H_sum`) rather than a narrow-wedge horizontal escape argument.

---

## Experiment 2 — Continent 29 Pruned `d = 3` Natural & Arctic Matrix Interpretation Search (`10.21s`)

Using the exact 11-rule Yolcu–Aaronson–Heule Collatz SRS (`f.→., t.→2., /0→/t, /1→/ff, /2→/ft, f0→0f, f1→0t, f2→1f, t0→1t, t1→2f, t2→2t`) and exact shadowing trajectories (`-1` at `N = 10`: `|w|: 9 → 15`; `-19/11` `4` periods: `15 → 18`; `-17` `2` periods: `21 → 22`), we distinguish:
- **`Weak11`:** all 11 rules weakly oriented (`L ≥ R` entrywise),
- **`Finite-Prefix / Degenerate Strict Only`:** `V(◁w▷)` decreases on isolated short words (e.g., the trivial indicator `V(◁w▷) = 1_{|w|≥1}` with `M_a = [[0,0,1],[0,0,0],[0,0,1]]`, `u = [1,0,0]`, `v = [0,0,1]^T`, which drops ONLY at the terminal step `◁f▷ → ◁▷` (`1 → 0`) and is identically `1 → 1` on every `|p| ≥ 1` context!),
- **`Genuine Uniform Rule-Removal Strict`:** at least one allowed rule strictly decreases `V` (with finite LHS in arctic) across all genuinely reachable Collatz SRS firing contexts (`ff→f, tf→t, ftf→ft, ttf→tt` for `f.→.`; `t→2, ft→f2, tt→t2, tft→tf2` for `t.→2.`; `0t→tt, 0tf→ttf, 0ft→tft, 0tt→ttt` for `/0→/t`; `1f→fff, 1ff→ffff, 1ft→ffft, 1tf→fftf` for `/1→/ff`; `2→ft, 2f→ftf, 2t→ftt, 2ft→ftft` for `/2→/ft`; plus the 6 swap rules for Natural).

### 2.1 Exact Upper-Triangular `3×3` Exhaustive & Extended Search Results (`2A–2C`)

For any upper-triangular `3×3` interpretation that does not collapse identically to `d ≤ 2` (already killed in Wave 51), `u_0` and `w_2` must be active (`u_0 > 0, w_2 > 0` in Natural; `u_0 > -∞, w_2 > -∞` in Arctic). Because UT diagonals and superdiagonals decouple completely, exact diagonal/superdiagonal propagation plus 64-bit `c`-corner bitmasking explores the entire bounded UT spaces with **100% mathematical completeness**:

| Suite | Search Space | Coverage | Valid Diags (`D_0`, `D_2`) | Swap/Boundary Active Tuples | `Weak11` Matrix Tuples | Degenerate / Short-Ctx Strict | **Genuine Uniform Rule-Removal** | Runtime |
| :--- | :--- | :--- | :---: | ---: | ---: | ---: | :---: | ---: |
| **2A: `3×3` UT Natural `{0, 1}`** | `2^{30} = 1.074 × 10^9` mats × active `u, w ∈ {0,1,2}^3` | **100% EXHAUSTIVE** | `14` (`9`, `4`) | `27,969` | `7,531` (`229,862` `(M,u,w)`) | `492` | **`0`** | `0.48s` |
| **2B: `3×3` UT Arctic `{-∞, 0, 1}`** | `3^{30} = 2.059 × 10^{14}` mats (std `e_0^T, e_2`) | **100% EXHAUSTIVE** | `47` (`29`, `13`) | `3,379,661` `(a,b)` | `1,042,846` | `87,878` | **`0`** | `4.13s` |
| **2C-i: `3×3` UT Natural `{0, 1, 2}`** | Active-`D_0` (`f_0` or `t_0 > 0`), std `e_0^T, e_2` | **100% EXHAUSTIVE** | `47` (`2` act, `13`) | `154,166` `(a,b)` | `99,825` | — | **`0`** | `1.91s` |
| **2C-ii: `3×3` UT Arctic `{-∞,0,1,2}`** | Active-`D_0`, std `e_0^T, e_2` | Pruned sample | `106` (`4` act, `27`) | `50` `(a,b)` | `0` | `0` | **`0`** | (incl.) |

**Structural Mechanism Behind `0` Survivors in `2A–2C`:**
- On every UT diagonal `i`, the 4 swap inequalities `(f_i z1_i)(t_i z0_i) ≥ (z0_i t_i)(z1_i f_i)` and `(f_i z2_i)(t_i z1_i) ≥ (z1_i f_i)(z2_i t_i)` force equality `f_i = t_i` and `z0_i = z1_i = z2_i` whenever all 5 entries are active, leaving only `2` active `D_0` tuples in `3×3` UT Arctic `{-∞, 0, 1}` (`(0,0,0,0,0)` and `(0,0,1,1,1)`) and `1` active `D_0` tuple in Natural `{0, 1}` (`(1,1,1,1,1)`).
- Any positive diagonal growth (`f_2 = t_2 = 1` in Arctic) triggers an immediate algebraic contradiction across `◁2 ≥ ◁ft`, `t▷ ≥ 2▷`, `◁0 ≥ ◁t`, and `f0 ≥ 0f` (`c_f + 1 ≥ c_0 + 1 ≥ c_t + 1 ≥ c_2 + 1 ≥ c_f + 2`), while `d0_f = d0_t = 0` (`-∞` in Arctic) kills coordinate `0` after one letter, producing only finite-prefix-only trivial indicators (`492` in Natural `{0,1}`, `87,878` short-context candidates in Arctic `{-∞,0,1}`) that fail uniform context strictness.

### 2.2 `5,000`-Sample General (Non-UT) `3×3` Rank-Deficient Hill-Climbing + Constraint-Repair Search (`2D`)

Explicitly enforcing `rank(M_◁) < 3` (via row-vector left boundary `v_◁ = e_1^T M_◁`) and targeting strict orientation of `{t.→2., f.→., /2→/ft}` via 24-step coordinate-descent + boundary repair across `5,000` trials (`3.69s`):

| Semiring Family | Samples | `Swap6` OK | `Weak11` OK | `Finite-Prefix Only` | **Genuine Uniform Strict** | Killed by Shadowing Alone (`-1, -19/11, -17`) | Min Failed Rules | Top Killing Rule |
| :--- | ---: | ---: | ---: | ---: | :---: | ---: | ---: | :--- |
| `3×3` General Natural `{0, 1, 2}` | `2,500` | `424` | `4` | `0` | **`0`** | `2,318` (`92.7%`) | `0` | `/2 → /ft` (`2,323`) |
| `3×3` General Arctic `{-∞, 0, 1, 2}` | `2,500` | `744` | `3` | `1` | **`0`** | `2,437` (`97.5%`) | `0` | `/2 → /ft` (`2,442`) |
| **TOTAL** | **`5,000`** | **`1,168`** | **`7`** | **`1`** | **`0`** | **`4,755` (`95.1%`)** | **`0`** | **`/2 → /ft` (`95.3%`)** |

### 2.3 Definitive Computational Verdict on `d = 3`

1. **Exhaustively proved dead (bounded UT `d = 3`):** Zero genuine step-1 rule-removal matrix interpretations exist in the **entire `2^{30} = 1.074 × 10^9` `3×3` UT Natural `{0, 1}`** space (with arbitrary active `u, w ∈ {0, 1, 2}^3`), the **entire `3^{30} = 2.059 × 10^{14}` `3×3` UT Arctic `{-∞, 0, 1}`** space (standard `e_0^T, e_2`), and the **entire active-`D_0` `3×3` UT Natural `{0, 1, 2}`** space.
2. **Strongly refuted (general non-UT `d = 3`):** `0 / 5,000` rank-deficient (`rank(M_◁) < 3`) general `3×3` Natural `{0,1,2}` and Arctic `{-∞,0,1,2}` candidates survive uniform strictness (with `95.1%` killed immediately by the `-1`, `-19/11`, and `-17` shadowing chains alone).
3. **Honest scope note:** General non-UT `3×3` matrices over unbounded `ℕ` (or arbitrary `{-∞, 0, 1, 2, ...}` with non-standard `u, v`) remain outside finite enumeration, so `2D` is strong empirical refutation rather than a full algebraic impossibility proof for general `d = 3`; however, `2A`, `2B`, and `2C-i` are **100% exhaustive computational certificates** for their stated bounded UT families.
