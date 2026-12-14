# Wave 65A — Rank-`(k + 1)` Chain-Aligned Falsification of `Deep-Chain Budget W(c, L; t_0)` & Prime-Factorization Orbit/Cycle Dynamics

> **Script:** [`scripts/gauntlet_wave65_deep_chain_w_and_prime_dynamics.py`](../../scripts/gauntlet_wave65_deep_chain_w_and_prime_dynamics.py) (pure Python 3 stdlib, `python3 -m py_compile` clean, `exit 0`, **9.45s** total runtime: `7.63s` Exp 1 + `1.82s` Exp 2).
> **Related Context:** [`research/autopsies/wave64-occupation-csr-kill-and-d3-sat.md`](../autopsies/wave64-occupation-csr-kill-and-d3-sat.md) & [`research/experiments/wave63-k2-lattice-and-matrix.md`](wave63-k2-lattice-and-matrix.md).

---

## Executive Summary & Verdicts

| Experiment | Target Question | Key Exact Measurement | Honest Verdict |
| :--- | :--- | :--- | :--- |
| **1 (Rank-`(k+1)` Chain-Aligned & Stacked-Column LLL Falsification of `W`, `k = 4, 5, 6`)** | Does any chain-aligned `CSR` meander path (`n_i = L - ⌊J_i log_2 3⌋`, `ΔJ ≥ 14`) or stacked column (`b_X` constant, vertical gap `g = 7`) beat Minkowski pays-once `∑ d_i ≤ log_3(2^{k+1} ε^k |c|) + O(1) < log_3 |c|` at `k ∈ {4, 5, 6}`? | Across **`135` chain-aligned instances** (`15` chains × `k ∈ {4,5,6}` × `X ∈ {2^{40}, 2^{56}, 2^{72}}`, `L ∈ {192, 256, 384}`, `ε = 2^{-10}`, `132/135 = 97.8%` exhaustively certified): `0/30` hits when `Pays1 < 0`, `105/105` hits when `Pays1 > 0`. Median planted sum `med(∑ d_i)` matches `⌊Pays1⌋` within `±1` on **`7/7` hitting rows** (`max(∑ d_i - Pays1) = +3.01`), while **every** genuine hit obeys `∑ d_i^{true} - log_3|c| ≤ -14.61` (`k=4`), `-20.84` (`k=5`), `-25.34` (`k=6`), and even full apex-to-top wedge depth obeys `∑ d_wedge - log_3|c| ≤ -9.78`. Across **`54` LLL stacked-column instances** (`g = 7`): `40` hits, **`max(∑ d_i - Pays1) = +0.75`**, **`max(∑ d_i^{true} - log_3|c|) = -17.86`**. Across **`9` explicit bottom-up real-arithmetic stacked columns** (`b_span ∈ [0.99, 2.25]` bits): `∑ d_i / log_3|c| ∈ [0.285, 0.583]`. | **`PAYS-ONCE CONFIRMED 145/145` (`W` SURVIVES FALSIFICATION WITH MARGIN `L/j`)** — ZERO chain-aligned or stacked-column adversaries beat pays-once (`∑ d_i ≤ log_3|c| - 5.68 k + O(1)`). Column alignment gives zero discount. `Deep-Chain Budget W(c, L; t_0)` holds empirically with wide margin; the remaining barrier past `√L` is purely **proof-theoretic** (`F5b`: proving unbounded-rank `k`-fold Diophantine non-conspiracy). |
| **2 (Prime-Factorization & Cycle-Radical Dynamics: `3n+1` vs `3n-1` vs `3n+5` vs `5n+1`)** | Do prime-factorization statistics (`ω`, `rad`, `P^+`, prime inheritance) along orbits or `ABC`-style cycle radicals (`q_cyc`) reveal any structural asymmetry separating `3n+1` from `3n-1`, `3n+5`, `5n+1`, or random integers? | Across **`100` matched odd starts** in `[2^{26}, 2^{27}]` (`≤ 60` pre-cycle steps, `20,539` exact factorizations): `3n+1` matches exact scale-matched coprime random `Rand(6)*` to **3–4 digits** (`ω`: `1.999` vs `1.997`; `rad_rat`: `0.9805` vs `0.9767`; `P^+_rat`: `0.7365` vs `0.7325`) and is indistinguishable from `3n-1` (`ω = 2.021`, `rad_rat = 0.9775`, `P^+_rat = 0.7305`). `5n+1` matches `Rand(10)*` to 3–4 digits (`2.834` vs `2.845`; `0.9867` vs `0.9863`; `0.6676` vs `0.6647`). 1-step `gcd(x_t, x_{t+1}) = 1` identically for `3n±1`, `5n+1` (`1.939` for `3n+5` from invariant ideal `5ℤ ≅ (3n+1)`). 2-step prime inheritance matches the exact modular law `2^{v_1} ≡ -a (mod p)` (blind to `b = ±1`). On all `12` real integer cycles + `97` rational cycles at `(5,8), (7,11), (12,19)`, `q_cyc` decays like `(log 3)/log(x̄) → 0` and tracks random non-cycle lists (`0.2583` vs `0.2684` on `3n-1 {17}`; `0.1490` vs `0.1646` on `3n+5 {187}`; `0.0747` vs `0.0761` at `(12,19)`). | **`FAST-KILL / FULL UNIVERSALITY COLLAPSE`** — Prime-factorization and cycle-radical statistics collapse completely to Erdős–Kac / Dickman–Golomb universality plus elementary local congruences (`gcd(x, 2a) = 1`, `gcd(x_t, a x_t ± 1) = 1`, `2^{v_1} ≡ -a mod p`). **Zero** non-trivial `3n+1` vs `3n-1` asymmetry detected; do not open a prime-factorization proof track. |

---

## Experiment 1 — Rank-`(k + 1)` Chain-Aligned & Stacked-Column Falsification of `Deep-Chain Budget W` (`7.63s`)

### 1.1 Exact Lattice Formulation & Verification Criteria

For `k ∈ {4, 5, 6}` cells `(n_1, J_1), ..., (n_k, J_k)` and target depths `(d_1, ..., d_k)` (`S = ∑_{i=1}^k d_i`), we form the exact `(k+1)`-dimensional scaled congruence lattice
$$\Lambda_k \;=\; \left\{\,(c, r_1, \dots, r_k) \in \mathbb{Z}^{k+1} \;:\; c \equiv r_i \cdot 2^{n_i} \pmod{3^{J_i + d_i}}\ \ \forall\, i = 1, \dots, k\,\right\},$$
and search the exact box `0 < |c| ≤ X`, `0 < |r_i| < ε · 3^{J_i}` (`ε = 2^{-10}`) via de Weger's exact fraction-free integer LLL (`δ = 99/100`) followed by Schnorr–Euchner / Fincke–Pohst enumeration (`R^2 = (k + 1) · 1.0001`, node cap `2,000–2,500`).

Every accepted hit is independently asserted to satisfy:
1. `0 < c ≤ X`, `r_i ≠ 0`, and `|r_i| · 2^{10} < 3^{J_i}` for all `i = 1, ..., k`;
2. exact modular congruence `(r_i · 2^{n_i} - c) ≡ 0 (mod 3^{J_i + d_i})` for all `i`;
3. **strict pairwise distinctness of triangles:** `X_i = r_i · 2^{n_i}` are all `k` pairwise distinct (eliminating single-triangle anti-diagonal degeneracy);
4. any common factor coprime to `3` is divided out so `|c|` is strictly minimized.

For each hit we measure three exact depth quantities against the Minkowski guaranteed threshold `MinkG = log_3(ε^k X) = log_3 X - 6.3093 k`, the unit-volume Gauss/pays-once prediction `Pays1 = log_3(2^{k+1} ε^k X) = log_3 X - 6.3093 k + 0.6309(k + 1)`, and `log_3 |c|`:
- **`sum_d`:** planted lattice depth sum `∑_{i=1}^k d_i` (probed on balanced splits plus a skewed split `(S+1, 0, ..., 0)` at the upper frontier),
- **`sum_d_true`:** exact `3`-adic excess `∑_{i=1}^k (v_3(r_i · 2^{n_i} - c) - J_i) ≥ sum_d`,
- **`sum_d_wedge`:** exact full wedge depth down to each triangle's true apex `J_{min,i} = log_3(|r_i|/ε)`, i.e., `∑_{i=1}^k (v_3(r_i · 2^{n_i} - c) - J_{min,i})`.

### 1.2 Chain-Aligned `CSR` Meander Paths (`1A`, `15` Chains per `(k, X)`)

For each `k ∈ {4, 5, 6}`, `15` strictly admissible `CSR` meander chains (`5` each at `L ∈ {192, 256, 384}`, `ΔJ ∈ [14, 40]`, `n_i = L - ⌊J_i log_2 3⌋` so `f_i = n_i + λ J_i - L ∈ [0, 1)`) were tested across `X ∈ {2^{40}, 2^{56}, 2^{72}}`:

| `k` | `X` | `log_3 X` | `MinkG` | `Pays1` | Hits | `med(∑ d)` | `max(∑ d)` | `max(∑ d_true)` | `max(∑ d_wedge)` | `maxS - Pays1` | `maxS / log_3 X` | `max(T - log_3|c|)` | `max(W - log_3|c|)` | Cert |
| :---: | :---: | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `4` | `2^{40}` | `25.24` | `0.00` | `+3.15` | `15/15` | `3` | `5` | `7` | `12.47` | `+1.85` | `0.198` | **`-14.61`** | **`-9.78`** | `15/15` |
| `4` | `2^{56}` | `35.33` | `+10.09` | `+13.25` | `15/15` | `13` | `15` | `18` | `21.62` | `+1.75` | `0.425` | **`-15.24`** | **`-11.66`** | `15/15` |
| `4` | `2^{72}` | `45.43` | `+20.19` | `+23.34` | `15/15` | `22` | `25` | `27` | `32.27` | `+1.66` | `0.550` | **`-16.90`** | **`-11.18`** | `13/15` |
| `5` | `2^{40}` | `25.24` | `-6.31` | `-2.52` | **`0/15`** | — | — | — | — | — | — | — | — | `15/15` |
| `5` | `2^{56}` | `35.33` | `+3.79` | `+7.57` | `15/15` | `7` | `9` | `14` | `23.57` | `+1.43` | `0.255` | **`-20.93`** | **`-11.36`** | `15/15` |
| `5` | `2^{72}` | `45.43` | `+13.88` | `+17.67` | `15/15` | `17` | `18` | `24` | `30.32` | `+0.33` | `0.396` | **`-20.84`** | **`-14.51`** | `14/15` |
| `6` | `2^{40}` | `25.24` | `-12.62` | `-8.20` | **`0/15`** | — | — | — | — | — | — | — | — | `15/15` |
| `6` | `2^{56}` | `35.33` | `-2.52` | `+1.89` | `15/15` | `1` | `4` | `9` | `16.11` | `+2.11` | `0.113` | **`-25.90`** | **`-19.01`** | `15/15` |
| `6` | `2^{72}` | `45.43` | `+7.57` | `+11.99` | `15/15` | `12` | `15` | `19` | `25.77` | `+3.01` | `0.330` | **`-25.34`** | **`-18.10`** | `15/15` |

**Deepest verified chain-aligned witnesses per `(k, X)`:**
- `k = 4, X = 2^{40}` (`L=256, J_1=40, ΔJ=32`): `sum_d = 2`, `sum_d_true = 7`, `sum_d_wedge = 10.31`, `log_3|c| = 23.80`, `v_3(c) = 0`.
- `k = 4, X = 2^{56}` (`L=384, J_1=60, ΔJ=40`): `sum_d = 13`, `sum_d_true = 18`, `sum_d_wedge = 21.62`, `log_3|c| = 34.63`, `v_3(c) = 0`.
- `k = 4, X = 2^{72}` (`L=256, J_1=44, ΔJ=22`): `sum_d = 23`, `sum_d_true = 27`, `sum_d_wedge = 31.08`, `log_3|c| = 44.71`, `v_3(c) = 0`.
- `k = 5, X = 2^{56}` (`L=384, J_1=36, ΔJ=14`): `sum_d = 7`, `sum_d_true = 14`, `sum_d_wedge = 23.57`, `log_3|c| = 34.93`, `v_3(c) = 0`.
- `k = 5, X = 2^{72}` (`L=384, J_1=52, ΔJ=22`): `sum_d = 18`, `sum_d_true = 24`, `sum_d_wedge = 30.32`, `log_3|c| = 44.84`, `v_3(c) = 0`.
- `k = 6, X = 2^{56}` (`L=256, J_1=24, ΔJ=14`): `sum_d = 2`, `sum_d_true = 9`, `sum_d_wedge = 16.11`, `log_3|c| = 35.12`, `v_3(c) = 1`.
- `k = 6, X = 2^{72}` (`L=384, J_1=40, ΔJ=24`): `sum_d = 15`, `sum_d_true = 19`, `sum_d_wedge = 24.26`, `log_3|c| = 44.34`, `v_3(c) = 0`.

### 1.3 Real-Arithmetic Stacked Columns (`b_X` Constant, Vertical Gap `g = 7` Rows, `1B`)

We tested the Barrier Theorem 2.2 stacked-column geometry (`J_{i+1} = J_i + d_i + 7`, `n_i = L - ⌊J_i log_2 3⌋`) in two complementary ways:

1. **Optimal Rank-`(k+1)` LLL Stacked-Column Search (`1B-i`, `6` column seeds `(L, J_1)` per `(k, X)`):**

| `k` | `X` | `Pays1` | Hits | `max(∑ d)` | `max(∑ d_true)` | `max(∑ d_wedge)` | `maxS - Pays1` | `max(T - log_3|c|)` | `b_span` (bits) |
| :---: | :---: | ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `4` | `2^{40}` | `+3.15` | `6/6` | `3` | `5` | `9.49` | `-0.15` | **`-19.28`** | `2.96` |
| `4` | `2^{56}` | `+13.25` | `6/6` | `14` | `16` | `21.47` | `+0.75` | **`-17.86`** | `2.33` |
| `4` | `2^{72}` | `+23.34` | `6/6` | `24` | `25` | `30.93` | `+0.66` | **`-18.96`** | `5.69` |
| `5` | `2^{40}` | `-2.52` | **`0/6`** | — | — | — | — | — | — |
| `5` | `2^{56}` | `+7.57` | `6/6` | `8` | `9` | `12.95` | `+0.43` | **`-25.07`** | `1.37` |
| `5` | `2^{72}` | `+17.67` | `6/6` | `17` | `19` | `25.17` | `-0.67` | **`-24.71`** | `5.13` |
| `6` | `2^{40}` | `-8.20` | **`0/6`** | — | — | — | — | — | — |
| `6` | `2^{56}` | `+1.89` | `4/6` | `1` | `2` | `7.15` | `-0.89` | **`-31.75`** | `1.38` |
| `6` | `2^{72}` | `+11.99` | `6/6` | `12` | `12` | `19.14` | `+0.01` | **`-32.49`** | `3.98` |

2. **Explicit Bottom-Up Real-Arithmetic Stacked Columns (`1B-ii`, `L = 384, J_1 = 20, g = 7`, exact constant `b_X` within `1–2.25` bits):** Because `3^7 = 2187 > 1024 = 1/ε`, lifting `c_i ≡ r_i 2^{n_i} (mod 3^{D_i})` bottom-up always admits a strictly distinct `X_i ≠ X_{i-1}` inside `|r_i| < ε 3^{J_i}`, realizing exact aligned columns at cost `log_3 |c| ≈ D_k = J_1 + k d + 7(k - 1)`:

| `k` | `d` | `∑ d_i` | `D_k` | Exact `log_3 |c|` | `∑ d_i / log_3 |c|` | `b_span` (bits) | Verified |
| :---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `4` | `4 / 8 / 12` | `16 / 32 / 48` | `57 / 73 / 89` | `56.20 / 72.93 / 87.47` | `0.285 / 0.439 / 0.549` | `0.99 / 1.10 / 1.70` | `EXACT OK` |
| `5` | `4 / 8 / 12` | `20 / 40 / 60` | `68 / 88 / 108` | `67.97 / 87.93 / 106.51` | `0.294 / 0.455 / 0.563` | `2.25 / 1.37 / 2.19` | `EXACT OK` |
| `6` | `4 / 8 / 12` | `24 / 48 / 72` | `79 / 103 / 127` | `77.89 / 102.95 / 123.60` | `0.308 / 0.466 / 0.583` | `2.25 / 1.37 / 2.19` | `EXACT OK` |

### 1.4 Verdict for Experiment 1

**EVERY single chain-aligned (`105/105`) and stacked-column (`40/40`) LLL adversary at `k = 4, 5, 6` strictly obeys Minkowski pays-once** — not merely `∑ d_i ≤ log_3 |c| + O(1)`, but the full per-wedge penalty
$$\sum_{i=1}^k d_i^{\mathrm{true}} \;\le\; \log_3 |c| - 5.68\,k + O(1),$$
with zero column-alignment discount (`column max(∑ d - Pays1) = +0.75` vs `chain +3.01`) and `0/42` sub-threshold leaks across `k ∈ {5, 6}, X = 2^{40}`. Consequently, **`Deep-Chain Budget W(c, L; t_0)` is empirically true with full `L/j` margin**; the obstruction past `√L` remains purely the open Diophantine proof obligation (`F5b`).

---

## Experiment 2 — Wild Exploratory Probe: Prime-Factorization & Cycle-Radical Dynamics (`1.82s`)

### 2.1 Exact Prime-Factorization Orbit Dynamics (`2A-i`)

Using deterministic Miller–Rabin + batched Brent Pollard–rho (exact across all integers encountered, up to `70` bits), we tracked **`100` matched random odd starts `x_0 ∈ [2^{26}, 2^{27}]`** for up to `60` Syracuse steps `T_{a,b}(x) = (a x + b) / 2^{v_2(a x + b)}` (halting upon cycle detection) across `3n + 1`, `3n - 1`, `3n + 5`, and `5n + 1`. All post-start states `t ≥ 1` with `x_t > 1` are compared against exact scale-distribution-matched random coprime controls `Rand(6)*` (`gcd(x, 6) = 1`, matching `3n + 1`'s empirical `x_t` scales) and `Rand(10)*` (`gcd(x, 10) = 1`, matching `5n + 1`'s empirical `x_t` scales).

Note the exact coprimality shift in Erdős–Kac: excluding `{2, 3}` shifts `𝔼[ω(x)]` by `-(1/2 + 1/3) = -0.8333` relative to `EK_raw = log log x + 0.2615`, while excluding `{2, 5}` (`5n + 1`) shifts it by `-(1/2 + 1/5) = -0.7000`.

| Map / Control | Active Steps | Cycled (`/100`) | `mean(log x)` | Max Bits | `mean(ω)` | `EK_raw` | `EK_cop` | `ω - EK_cop` | `mean(log rad / log x)` | `mean(log P^+ / log x)` | `mean gcd_1` | `rad2_rat` |
| :--- | ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`3n + 1`** | `5,016` | `49` | `11.947` | `32` | `1.999` | `2.635` | `1.801` | `+0.198` | `0.9805` | `0.7365` | **`1.000`** | `0.9805` |
| **`3n - 1`** | `4,573` | `67` | `12.436` | `35` | `2.021` | `2.673` | `1.840` | `+0.180` | `0.9775` | `0.7305` | **`1.000`** | `0.9776` |
| **`3n + 5`** | `4,950` | `65` | `11.712` | `31` | `1.992` | `2.626` | `1.792` | `+0.200` | `0.9740` | `0.7328` | **`1.939`** | `0.9558` |
| `Rand(6)*` | `2,508` | — | `11.948` | `33` | `1.997` | `2.639` | `1.805` | `+0.192` | `0.9767` | `0.7325` | `3.298` | `0.9674` |
| **`5n + 1`** | `6,000` | `0` | `25.324` | `70` | `2.834` | `3.456` | `2.756` | `+0.078` | `0.9867` | `0.6676` | **`1.000`** | `0.9867` |
| `Rand(10)*` | `3,000` | — | `25.262` | `70` | `2.845` | `3.454` | `2.754` | `+0.092` | `0.9863` | `0.6647` | `3.300` | `0.9813` |

*(Finite-scale `log P^+ / log x` approaches Dickman–Golomb `0.6243` from above as `log x → ∞` because `{2, 3}` or `{2, 5}` are excluded: `~0.733` at `log x ≈ 12`, `~0.666` at `log x ≈ 25.3`, identically in orbits and matched random controls.)*

### 2.2 Exact 1-Step & 2-Step Prime-Inheritance Correlations (`2A-ii`)

| Map | 1-step `p=5` | `p=7` | `p=11` | `p=13` | 2-step `p=5` | `p=7` | `p=11` | `p=13` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`3n + 1`** | `0.0000` | `0.0000` | `0.0000` | `0.0000` | **`0.5181`** | **`0.2703`** | `0.1364` | **`0.0000`** |
| **`3n - 1`** | `0.0000` | `0.0000` | `0.0000` | `0.0000` | **`0.5355`** | **`0.2792`** | `0.1128` | **`0.0030`** |
| **`3n + 5`** | **`1.0000`** | `0.0000` | `0.0000` | `0.0000` | **`1.0000`** | `0.2670` | `0.0954` | `0.0000` |
| **`5n + 1`** | `0.0000` | `0.0000` | `0.0000` | `0.0000` | `0.0000` | **`0.5599`** | **`0.0019`** | **`0.1320`** |
| Indep (`1/p`) | `0.2000` | `0.1429` | `0.0909` | `0.0769` | `0.2000` | `0.1429` | `0.0909` | `0.0769` |

**Exact Elementary Mechanism (Zero Mystery):**
1. **1-step:** `gcd(x_t, a x_t ± 1) = 1` forces `P(p | x_{t+1} | p | x_t) = 0` identically for `3n ± 1` and `5n + 1` (and explains the tiny `+0.005–0.013` bump in `rad2_rat` over random pairs). For `3n + 5`, `5 | x_t ⟹ 5 | (3 x_t + 5)` traps `~23.5%` of orbit states forever in the invariant ideal `5ℤ ≅ (3n + 1)`, yielding `P(5 | x_{t+1} | 5 | x_t) = 1.0000` and `mean gcd_1 = 1.939`.
2. **2-step:** When `p | x_t` (`p ∤ 2 a b`), `x_{t+2} ∝ a(a x_t + b) + b · 2^{v_1} ≡ b (a + 2^{v_1}) (mod p)`, so `p | x_{t+2}` iff `2^{v_1} ≡ -a (mod p)`. Under `v_1 ~ Geo(1/2)`, this gives `P(p | x_{t+2} | p | x_t) = 2^{\mathrm{ord}_p(2) - r_p} / (2^{\mathrm{ord}_p(2)} - 1)` when `-a ≡ 2^{r_p} (mod p)`:
   - For `a = 3` (`3n + 1` AND `3n - 1` identically!): `p = 5 ↦ 8/15 = 0.5333`, `p = 7 ↦ 2/7 = 0.2857`, `p = 11 ↦ 128/1023 = 0.1251`, `p = 13 ↦ 4/4095 = 0.0010` — matching every measured cell!
   - For `a = 5` (`5n + 1`): `p = 7 ↦ 4/7 = 0.5714`, `p = 11 ↦ 2/1023 = 0.0020`, `p = 13 ↦ 512/4095 = 0.1250` — exact match!
   - Crucially, the formula is **100% independent of the sign of `b = ±1`** (`3n + 1` vs `3n - 1`).

### 2.3 Exact Cycle-Radical (`ABC`-Style) Signatures on Real & Rational Cycles (`2B`)

For each cycle `(x_0, ..., x_{K-1})` with total `2`-adic valuation `S`, `D = |2^S - a^K|`, and `P = ∏_{i=0}^{K-1} x_i`, we compute exact `log(rad P) / log P`, `q_cyc(6) = log(2^S) / log(rad(6 · |D| · P))`, and the standard `ABC` quality `q_ABC = log(2^S) / log(rad(2 a · |D|))`, benchmarked against `200` matched random non-cycle integer lists (`gcd(x, 2a) = 1`, same `K` and element scales):

| Map | Seed | `K` | `S` | `|D|` | `log P` | `log(rad P)` | `log(rad P) / log P` | `Rand r/P` | `q_cyc(6)` | `Rand q_cyc(6)` | `q_ABC` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3n + 1` | `1` | `1` | `2` | `1` | `0.00` | `0.00` | — | — | `0.7737` | — | `0.774` |
| `3n - 1` | `1` | `1` | `1` | `1` | `0.00` | `0.00` | — | — | `0.3869` | — | `0.387` |
| `3n - 1` | `5` | `2` | `3` | `1` | `3.56` | `3.56` | `1.0000` | `0.8615` | `0.3889` | `0.3519` | `1.161` |
| `3n - 1` | `17` | `7` | `11` | `139` | `26.01` | `22.79` | `0.8762` | `0.8205` | `0.2583` | `0.2684` | `1.134` |
| `3n + 5` | `1` | `1` | `3` | `5` | `0.00` | `0.00` | — | — | `0.6114` | — | `0.611` |
| `3n + 5` | `5` | `1` | `2` | `1` | `1.61` | `1.61` | `1.0000` | `0.9375` | `0.4076` | `0.3355` | `0.774` |
| `3n + 5` | `19` | `3` | `5` | `5` | `10.27` | `8.32` | `0.8105` | `0.8968` | `0.2956` | `0.2936` | `1.019` |
| `3n + 5` | `23` | `3` | `5` | `5` | `10.11` | `10.11` | `1.0000` | `0.8792` | `0.2564` | `0.3032` | `1.019` |
| `3n + 5` | `187` | `17` | `27` | `5,077,565` | `117.46` | `112.66` | `0.9592` | `0.8280` | `0.1490` | `0.1646` | `1.086` |
| `5n + 1` | `1` | `2` | `5` | `7` | `1.10` | `1.10` | `1.0000` | `1.0000` | `0.9272` | `0.9272` | `0.816` |
| `5n + 1` | `13` | `3` | `7` | `3` | `10.48` | `10.48` | `1.0000` | `0.8595` | `0.4342` | `0.4949` | `1.427` |
| `5n + 1` | `17` | `3` | `7` | `3` | `9.89` | `7.69` | `0.7778` | `0.8248` | `0.5786` | `0.5444` | `1.427` |

**Rational `3n + 1` cycles `Q(A)/D` (`2B-ii`, reduced numerators `p_m = Q_m / gcd(Q_m, |D|)`):**

| `(K, S)` | `|D|` | Necklaces Tested | Integer Cycles | `med(r/P)` | `[min, max]` | `Rand r/P` | `med(q_cyc6)` | `max(q_cyc6)` | `Rand q_cyc6` |
| :---: | ---: | :---: | :---: | ---: | :---: | ---: | ---: | ---: | ---: |
| `(5, 8)` | `13` | `all (7)` | `0` | `1.0000` | `[0.9049, 1.0000]` | `0.9022` | `0.1604` | `0.1713` | `0.1750` |
| `(7, 11)` | `139` | `all (30)` | `1` (`3n-1 {17}`) | `0.9533` | `[0.7190, 1.0000]` | `0.9269` | `0.1189` | `0.2583` (`{17}`) | `0.1183` |
| `(12, 19)` | `7,153` | `sample (60)` | `0` | `0.9352` | `[0.8431, 1.0000]` | `0.9257` | `0.0747` | `0.1015` | `0.0761` |

*(At `(7, 11)`, the unique integer cycle `{17}` attains `max(q_cyc6) = 0.2583` solely because dividing out `|D| = 139` shrinks all `7` numerators `Q_m` by `139×`; its `r/P = 0.8762` is completely typical of random integers of the same size `~40`, matching `Rand q_cyc6 = 0.2684`.)*

### 2.4 Verdict for Experiment 2

**Clean fast-kill (`Erdős–Kac / Dickman–Golomb universality`).** Along active orbits and across all known real and rational cycles:
- `ω(x_t)`, `log(rad x_t) / log x_t`, and `log(P^+(x_t)) / log x_t` match scale-matched coprime random integers to `3–4` significant digits and show **zero** distinction between `3n + 1` and `3n - 1`.
- Every observed prime-inheritance correlation is a trivial local congruence (`gcd(x_t, a x_t ± 1) = 1`, invariant ideal `5ℤ` in `3n + 5`, and 2-step `2^{v_1} ≡ -a (mod p)`), all blind to `b = +1` vs `b = -1`.
- `q_cyc = log(2^S) / log(rad(6 · |D| · ∏ x_i))` decays as `(log 3) / log(x̄) → 0` and exhibits zero `ABC`-radical smoothness anomaly in `∏ x_i` (if anything, cycle products are slightly *more* squarefree than independent lists because adjacent terms are coprime).
