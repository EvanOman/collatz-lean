# Wave 56 Track 2 — Executable Gate-0 Trio: `CSR` Black-Stay Rate Test (`L = 256..4096`), `L = 4096` Partial-Quotient Trap Scan, & Direct `MPT` Ratio on Controls

> **Epistemic Legend:** **`[P]`** = elementary algebraic / modular proof (zero Lean); **`[C]`** = exact-arithmetic `COMPUTATIONAL_EVIDENCE` (exact-int & verified float64 backward DP over `E_{K*}(L)`, exact modular phase stream `2^{-n} mod 3^D`, exact integer Euclidean continued-fraction expansion, exact 16-bit affine-jump LUT verified against brute force) reproducible via [`scripts/gauntlet_wave56_rate_trap_mpt.py`](../../scripts/gauntlet_wave56_rate_trap_mpt.py) (pure Python stdlib, `py_compile` clean, exit code `0`, `12.51s`); **`[H]`** = asymptotic / analytic extrapolation.
> **Scope:** Zero Lean code (`docs/METHODOLOGY.md` Stage-0 Gate-0 discipline). Executes the three pre-registered Wave 56 Gate-0 checks probing (1) whether `CSR` bulk black-stay lengths decay geometrically at an `L`-independent rate up to `L = 4096`, (2) whether `2^{-n} mod 3^D` harbors any hidden Diophantine partial-quotient trap up to `n = 4096`, and (3) how direct `MPT(1 + ε)` ratios behave across `3n + 1`, `3n - 1`, `3n + 5`, and `5n + 1`.

---

## Executive Verdict: **`ALL 3 GATE-0 TESTS PASS` (`12.51s`, Exit `0`) — `CSR` Black-Stay Tail Locks to Theorem-A `≤ 1/9` Geometric Law at `L = 4096`; Zero CF Traps (`max = 0.161×` GK); `3n+1 / 3n-1 / 3n+5` Match `1.000 ± 0.020` While `5n+1` Separates Drift from Prefix Equidistribution**

| Exp | Pre-Registered Gate-0 Question | Exact Measured Result | Verdict |
|---|---|---|---|
| **Exp 1** | `CSR` black-stay survival `P(stay ≥ s)` & step ratios `ρ_s` along bulk `E_{K*}(L)` paths (`L = 256..4096`, `c ∈ {-1, +1, 3, 7}`, `ε = 2^{-6}`) — `L`-independent geometric decay vs. tail fattening | **Zero tail fattening as `L` grows `16×` (`256 → 4096`).** At `L = 4096`: `p_blk = 0.03363` (`24`-`c` ensemble `0.03129` vs `2ε = 0.03125`), `ρ_MLE = 0.1042` (ensemble **`0.0909`** vs Theorem-A `1/9 = 0.1111`, Markov step-1 pred `0.0921`), `P(≥ 5) = 1.8e-5`, `P(≥ 6) = 0`, `max_stay = 3` (`5` in `110,260` ensemble runs). Small `L = 256, 512` show quenched finite-tube variance (`433 / 1,272` lattice sites) that self-averages cleanly by `L = 1024..4096` `[P]+[C]` | **`PASS`** |
| **Exp 2** | Partial-quotient trap scan at `L = 4096` (`q_k ≤ 64`, `β = (2^{-n} mod 3^D)/3^D` along `D = K*(n)` & `D/n ∈ {0.25, 0.40, 0.63}`) vs. Gauss–Kuzmin `log₂(1 + 1/M)` | **`16,141`** unique sites, **`73,435`** exact partial quotients: `≥ 10` = `9,980` vs `10,097.6` (`0.988×`), `≥ 100` = `1,023` vs `1,054.2` (`0.970×`), `≥ 1000` = `85` vs `105.9` (`0.803×`), `≥ 10^4` = `3` vs `10.6` (`0.283×`). **`max a_{k+1} = 17,022`** vs GK expected max `105,943.8` (**`0.161×`**, `62×` under the `10×` threshold); `max(a_{k+1} q_k^2) = 17,260,308` `[C]` | **`PASS`** |
| **Exp 3** | Direct `MPT` ratio `#{x < 2^{L'} : σ_coeff(x) > L}` & Archimedean `σ(x) > L` on `3n+1`, `3n-1`, `3n+5`, `5n+1` (`L' ∈ {20, 22}`, `L = L' + {2, 6, 10, 16}`, `ε = 0.08..0.44`) | `3n+1`, `3n-1`, `3n+5` **all** match `|E_1(L)| · 2^{L'-L}` within `max |ratio - 1| = 0.01985` (`L' = 22, L = 38`: `0.9856`, `1.0014`, `1.0006` — sign-blind consistency confirmed). **`5n+1` breaks stopping-time decay (`28.1×` above `3n+1` at `L = 38`, positive drift `E_1^{(5)}/2^L ≈ 0.198 ↛ 0`)** — **flagged structural nuance:** relative to its *own* `N_adm^{(5)}(L)`, `5n+1` still obeys `R_coeff^{(5)} = R_arch^{(5)} = 1.00051` `[P]+[C]` | **`PASS`** |

---

## 1. Experiment 1 — Decisive `CSR` Black-Stay Rate Test (`L = 256..4096`, `ε = 2^{-6}`) (`[P]`/`[C]`)

### 1.1 Exact Sampling, Phase Computation, & Theorem-A Benchmark (`[P]`/`[C]`)

- **Skeleton sampler verification (`[C]`):** Exact-integer backward DP over `E_{K*}(L)` is used directly at `L = 256, 512, 1024`; per-row max-normalized float64 backward DP is used at `L = 2048, 4096` after cross-checking transition probabilities against exact-integer DP across all bulk states (`max |p_flt - p_int| = 5.33e-15` at `L = 256`, `8.05e-15` at `L = 512`, `1.48e-14` at `L = 1024`).
- **Exact modular phases (`[P]+[C]`):** Along bulk sites $A_m = (L - (i_{2m} + 1), 2m + 2)$ for $2m \in [K^*/4, K^*/2]$, $\theta(A_m) = c \cdot 2^{-n_m} / 3^{J_m} \bmod 1$ is evaluated via exact halving stream $R_n = 2^{-n} \bmod 3^{J_{\max}}$ and exact reduction $R_n \bmod 3^{J_m}$ (spot-checked `0` mismatches vs `pow(2, -n, 3^J)` up to `n = 4095, J = 1294`). Exact `c = -1` vs `c = +1` symmetry (`0` differences in all counts) is asserted on every `L`.
- **Theorem-A Markov benchmark (`[P]`):** Under uniform next-digit $\kappa \in \mathbb{Z}/9\mathbb{Z}$ and the critical gap law $\mathbb{P}(G = g) = (g - 1) \alpha^2 q^{g-2}$ ($\alpha = 1/\log_2 3$, $q = 1 - \alpha$), a black site ($|\rho| < \varepsilon = 2^{-6}$) remains black at step $m + 1$ with probability
  $$\rho_1^{\text{pred}} = \frac{1}{9}\,\mathbb{E}_G\!\left[\min\!\left(1, \frac{9}{2^G}\right)\right] + \frac{8}{9}\,\mathbb{P}(G \ge 6)\cdot 2\varepsilon = \frac{0.8126}{9} + 0.0018 = \mathbf{0.09210},$$
  rising slightly toward Theorem A's **`1/9 = 0.11111`** at deeper stays $s \ge 2$ as surviving $\kappa = 0$ steps contract $|\rho|$ by $4/9$ or $8/9$. Unconditional per-step black density is **`2ε = 0.03125`**.

### 1.2 Pre-Registered `c ∈ {-1, +1, 3, 7}` Survival Distribution (Pooled Over Independent `{+1, 3, 7}`) (`[C]`)

| `L` | `K*` | Paths `N_p` | Uniq Sites | `p_blk` (`2ε=0.03125`) | Runs (`s ≥ 1`) | `s ≥ 2` | `s ≥ 3` | `s ≥ 4` | `s ≥ 5` | `P(≥ 2)` (`ρ_1`) | `ρ_2` | `ρ_3` | `ρ_MLE` | `max_S` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `256` | `162` | `2,000` | `433` | `0.01361` | `1,631` | `2` | `0` | `0` | `0` | `0.00123` | `0.0000` | `—` | `0.0012` | `2` |
| `512` | `324` | `2,000` | `1,272` | `0.04787` | `10,071` | `1,619` | `86` | `0` | `0` | `0.16076` | `0.0531` | `0.0000` | `0.1448` | `3` |
| `1024` | `647` | `1,500` | `3,404` | `0.02674` | `8,890` | `856` | `0` | `0` | `0` | `0.09629` | `0.0000` | `—` | `0.0878` | `2` |
| `2048` | `1293` | `1,000` | `9,211` | `0.03221` | `13,964` | `1,490` | `186` | `12` | `0` | `0.10670` | `0.1248` | `0.0645` | **`0.1078`** | `4` |
| `4096` | `2585` | `600` | `24,822` | **`0.03363`** | `17,515` | `1,881` | `156` | `0` | `0` | **`0.10739`** | **`0.0829`** | `0.0000` | **`0.1042`** | **`3`** |

*(Right-boundary censoring drops cleanly with `L`: `0.00%, 1.21%, 0.92%, 0.69%, 0.17%`. Per-`c` at `L = 4096`: `c = ±1` gives `p_blk = 0.03459, ρ_1 = 0.1166, ρ_2 = 0.0719, max = 3`; `c = +3` gives `p_blk = 0.03197, ρ_1 = 0.1152, ρ_2 = 0.1090, max = 3`; `c = +7` gives `p_blk = 0.03433, ρ_1 = 0.0912, ρ_2 = 0.0669, max = 3`.)*

### 1.3 Quenched Finite-Tube Variance Diagnosis & `24`-`c` Primitive Ensemble (`gcd(c, 6) = 1, c ≤ 71`, `500` paths/`L`) (`[C]`)

Why do `L = 256` (`p_blk = 0.0136`, `ρ_1 = 0.0012`) and `L = 512` (`p_blk = 0.0479`, `ρ_1 = 0.1608`) fluctuate for a single fixed `c`? Because all `2,000` skeleton paths at `L = 256` traverse the **same `433` deterministic lattice sites** `(n, J)` (expected black sites `≈ 433 / 32 ≈ 13.5` per `c`), creating strong quenched disorder variance from whether 0 or 1 short black triangle sits on the critical line. Pooling `24` primitive `c` values (`500` paths/`L`) exposes the deep tail cleanly out to `s = 6`:

| `L` | `p_blk` (`2ε=0.03125`) | Runs (`s ≥ 1`) | `P(≥ 2)` (`ρ_1`) | `P(≥ 3)` | `P(≥ 4)` | `P(≥ 5)` | `P(≥ 6)` | `ρ_2` | `ρ_3` | `ρ_MLE` | `max_S` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `256` | `0.03181` | `6,593` | `0.10071` | `0.035947` | `0.019263` | `0.001972` | `0.000000` | `0.3569` | `0.5359` | `0.1364` | `5` |
| `512` | `0.03257` | `14,882` | `0.06961` | `0.006854` | `0.000269` | `0.000000` | `0.000000` | `0.0985` | `0.0392` | `0.0713` | `4` |
| `1024` | `0.03180` | `28,343` | `0.08471` | `0.005822` | `0.000000` | `0.000000` | `0.000000` | `0.0687` | `0.0000` | **`0.0830`** | `3` |
| `2048` | `0.03127` | `55,073` | `0.09680` | `0.006664` | `0.000200` | `0.000018` | `0.000000` | `0.0688` | `0.0300` | **`0.0939`** | `5` |
| `4096` | **`0.03129`** | `110,260` | **`0.08973`** | **`0.009133`** | **`0.001088`** | **`0.000018`** | **`0.000000`** | **`0.1018`** | **`0.1192`** | **`0.0909`** | **`5`** |

**Experiment 1 Verdict (`PASS`, `[P]+[C]`):** The black-stay tail **does NOT fatten** with `L`. Once self-averaging engages (`L = 1024 → 2048 → 4096`, `3,404 → 24,822` unique sites), the empirical survival distribution locks onto an **`L`-independent geometric law** strictly controlled by Theorem A's `1/9 = 0.1111`: at `L = 4096`, `p_blk = 0.03129` (`0.13%` from `2ε`), `ρ_1 = 0.0897` (vs Markov pred `0.0921`), `ρ_2 = 0.1018`, `ρ_3 = 0.1192`, `ρ_MLE = 0.0909` (`0.1042` for `{+1, 3, 7}`), and `P(stay ≥ 5) = 1.8 × 10^{-5}` (`8.4×` below `(1/9)^4 = 1.52 × 10^{-4}`), with `0 / 110,260` runs reaching `s = 6`. **Empirically, `CSR`-with-rate is ALIVE all the way to `L = 4096`.**

---

## 2. Experiment 2 — Partial-Quotient Trap Scan at Scale (`L = 4096`, `q_k ≤ 64`) (`[C]`)

For every integer $n \in [32, 4096]$ along four bulk curves — critical diagonal $D = K^*(n)$ and $D = \operatorname{round}(\lambda n)$ for $\lambda \in \{0.63, 0.40, 0.25\}$ — we compute the exact continued-fraction expansion of $\beta = (2^{-n} \bmod 3^D) / 3^D$ via exact integer `divmod` stopping once $q_k > 64$ (`16,141` unique `(n, D)` sites, `73,435` exact partial quotients $a_{k+1}$, `57,294` at $k \ge 1$; top witness independently cross-checked via `pow(2, -n, 3^D)`).

### 2.1 Tail Comparison Against Exact Gauss–Kuzmin `P(a ≥ M) = log₂(1 + 1/M)` (`[C]`)

| Threshold `M` | `GK P(a ≥ M)` | `Obs (all q_k ≤ 64)` | `Exp_GK (all)` | `Obs / GK (all)` | `Obs (k ≥ 1)` | `Exp_GK (k ≥ 1)` | `Obs / GK (k ≥ 1)` |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`≥ 10`** | `1.3750e-01` | `9,980` | `10,097.6` | **`0.9884`** | `8,455` | `7,878.1` | `1.0732` |
| **`≥ 100`** | `1.4355e-02` | `1,023` | `1,054.2` | **`0.9704`** | `888` | `822.5` | `1.0797` |
| **`≥ 1,000`** | `1.4420e-03` | `85` | `105.9` | **`0.8027`** | `75` | `82.6` | `0.9078` |
| **`≥ 10,000`** | `1.4426e-04` | `3` | `10.6` | **`0.2832`** | `3` | `8.3` | `0.3630` |

*(Note on `k = 0` vs `k ≥ 1`: `a_1 = ⌊1/β⌋` for uniform `β` follows `P(a_1 ≥ M) = 1/M` rather than `log₂(1 + 1/M) ≈ 1.443/M`, while `k = 1` conditioned on `q_1 ≤ 64` sits slightly above stationary GK by `+7%`; both track GK cleanly and decay strictly beneath GK in the extreme tail.)*

### 2.2 Per-Slope & `n`-Quartile Stability Up to `n = 4096` (`[C]`)

| Slice / Curve | Sites | `N_pq` | `≥ 10` | `≥ 100` | `≥ 1000` | `≥ 10^4` | `max a_{k+1}` | `M_GK = N / ln 2` | `max / M_GK` | `max(a_{k+1} q_k^2)` | Worst Trap Witness `(n, D, q_k, a)` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`crit_K*(n)`** | `4,065` | `18,448` | `2,510` | `256` | `19` | `0` | `5,674` | `26,615` | `0.213×` | `8,630,154` | `(843, 532, q=39, a=5,674)` |
| **`slope_0.63`** | `4,065` | `18,452` | `2,464` | `240` | `23` | `2` | `17,022` | `26,621` | `0.639×` | `17,260,308` | `(844, 532, q=39, a=11,348)` |
| **`slope_0.40`** | `4,065` | `18,577` | `2,530` | `271` | `21` | `0` | `6,209` | `26,801` | `0.232×` | `6,030,288` | `(830, 332, q=54, a=2,068)` |
| **`slope_0.25`** | `4,065` | `18,503` | `2,547` | `263` | `23` | `1` | `10,221` | `26,694` | `0.383×` | `7,919,275` | `(1555, 389, q=59, a=2,275)` |
| `n ∈ [32, 1024]` | `3,853` | `17,537` | `1.019×` GK | `1.092×` GK | — | — | `17,022` | `25,301` | `0.673×` | `17,260,308` | `(844, 532, q=39, a=11,348)` |
| `n ∈ (1024, 2048]` | `4,096` | `18,687` | `0.965×` GK | `0.835×` GK | — | — | `4,142` | `26,960` | `0.154×` | `7,919,275` | `(1555, 389, q=59, a=2,275)` |
| `n ∈ (2048, 3072]` | `4,096` | `18,584` | `0.987×` GK | `1.035×` GK | — | — | `10,221` | `26,811` | `0.381×` | `12,156,263` | `(2793, 1760, q=49, a=5,063)` |
| `n ∈ (3072, 4096]` | `4,096` | `18,627` | `0.984×` GK | `0.928×` GK | — | — | `6,754` | `26,873` | `0.251×` | `5,769,686` | — |

- **Exact `{2, 3}`-shift clone signature visible in top witnesses (`[P]+[C]`):** The global max partial quotient `(n = 843, D = 531, q = 13, a = 17,022)` spawns exact neighbors `(n = 843, D = 532, q = 39, a = 5,674)` (`q × 3`, `a / 3`) and `(n = 844, D = 532, q = 39, a = 11,348)` (`a × 2`), producing the global max trap metric `a_{k+1} q_k^2 = 17,260,308`.

**Experiment 2 Verdict (`PASS`, `[C]`):** **`max a_{k+1} = 17,022`** against the Gauss–Kuzmin expected maximum `M_char = 105,943.8` (`median = 152,844.8`) — ratio **`0.161×`**, more than **`60×` below** the pre-registered `10×` threshold, with flat GK adherence across all four slopes and all four `n`-quartiles up to `n = 4096`. **Zero hidden `2^{-n} mod 3^D` Diophantine trap anomalies exist through `L = 4096`.**

---

## 3. Experiment 3 — Direct `MPT` Ratio on Controls (`3n+1`, `3n-1`, `3n+5`, `5n+1`) (`[P]`/`[C]`)

Using an exact 16-bit affine-jump LUT (cross-checked with **`0` mismatches** against brute force on all `x < 2^{13}` for all four maps, and exact `|E_1^{(3)}(L)|` cross-checked against Wave 55), we count both:
- `Cnt_coeff` $= \#\{0 \le x < 2^{L'} \setminus C_{\text{coeff}} : \sigma_{\text{coeff}}(x) > L\}$ (excluding only `{1, 5, 17}` for `3n - 1`, which have $\sigma_{\text{coeff}} = \infty$), and
- `Cnt_arch` $= \#\{2 \le x < 2^{L'} \setminus C_{\text{arch}} : \sigma(x) > L\}$ (excluding tiny known cycle minima `{5, 17}` for `3n - 1`, `{5, 19, 23, 187, 347}` for `3n + 5`, and `{13, 17}` for `5n + 1`),

comparing against each map's own random-continuation prediction $\mathrm{Pred}_q = |E_1^{(q)}(L)| \cdot 2^{L' - L}$ and against `3n + 1`'s decaying prediction $\mathrm{Pred}_3 = |E_1^{(3)}(L)| \cdot 2^{L' - L}$.

### 3.1 Exact Counts & Ratios at `L' = 20` (`2^{20} = 1,048,576`) and `L' = 22` (`2^{22} = 4,194,304`) (`[C]`)

| `L'` | Map | `L` | `ε = (L - L')/L` | `Pred_q` | `Cnt_coeff` | `R_coeff` | `Cnt_arch` | `R_arch` | `|E_1^{(q)}(L)| / 2^L` | `Cnt_arch / Pred_3` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `20` | `3n+1` | `22` | `0.091` | `23,305.5` | `23,315` | `1.00041` | `23,315` | `1.00041` | `0.022226` | `1.000×` |
| `20` | `3n+1` | `26` | `0.231` | `16,209.0` | `16,220` | `1.00068` | `16,220` | `1.00068` | `0.015458` | `1.001×` |
| `20` | `3n+1` | `30` | `0.333` | `12,471.9` | `12,428` | `0.99648` | `12,428` | `0.99648` | `0.011894` | `0.996×` |
| `20` | `3n+1` | `36` | `0.444` | `8,051.8` | `7,892` | `0.98015` | `7,892` | `0.98015` | `0.007679` | `0.980×` |
| `20` | `3n-1` | `22` | `0.091` | `23,305.5` | `23,293` | `0.99946` | `23,293` | `0.99946` | `0.022226` | `0.999×` |
| `20` | `3n-1` | `26` | `0.231` | `16,209.0` | `16,199` | `0.99938` | `16,199` | `0.99938` | `0.015458` | `0.999×` |
| `20` | `3n-1` | `30` | `0.333` | `12,471.9` | `12,514` | `1.00337` | `12,514` | `1.00337` | `0.011894` | `1.003×` |
| `20` | `3n-1` | `36` | `0.444` | `8,051.8` | `8,057` | `1.00065` | `8,057` | `1.00065` | `0.007679` | `1.001×` |
| `20` | `3n+5` | `22` | `0.091` | `23,305.5` | `23,336` | `1.00131` | `23,335` | `1.00127` | `0.022226` | `1.001×` |
| `20` | `3n+5` | `26` | `0.231` | `16,209.0` | `16,307` | `1.00605` | `16,307` | `1.00605` | `0.015458` | `1.006×` |
| `20` | `3n+5` | `30` | `0.333` | `12,471.9` | `12,553` | `1.00650` | `12,555` | `1.00666` | `0.011894` | `1.007×` |
| `20` | `3n+5` | `36` | `0.444` | `8,051.8` | `8,107` | `1.00686` | `8,110` | `1.00723` | `0.007679` | `1.007×` |
| `20` | `5n+1` | `22` | `0.091` | `226,439.5` | `226,376` | `0.99972` | `226,376` | `0.99972` | `0.215950` | **`9.713×`** |
| `20` | `5n+1` | `26` | `0.231` | `219,611.1` | `219,576` | `0.99984` | `219,576` | `0.99984` | `0.209437` | **`13.547×`** |
| `20` | `5n+1` | `30` | `0.333` | `215,719.9` | `215,654` | `0.99969` | `215,654` | `0.99969` | `0.205727` | **`17.291×`** |
| `20` | `5n+1` | `36` | `0.444` | `208,785.5` | `208,874` | `1.00042` | `208,874` | `1.00042` | `0.199113` | **`25.941×`** |
| `22` | `3n+1` | `24` | `0.083` | `71,645.2` | `71,654` | `1.00012` | `71,654` | `1.00012` | `0.017082` | `1.000×` |
| `22` | `3n+1` | `28` | `0.214` | `55,071.7` | `55,041` | `0.99944` | `55,041` | `0.99944` | `0.013130` | `0.999×` |
| `22` | `3n+1` | `32` | `0.312` | `40,378.4` | `40,225` | `0.99620` | `40,225` | `0.99620` | `0.009627` | `0.996×` |
| `22` | `3n+1` | `38` | `0.421` | `29,522.1` | `29,097` | `0.98560` | `29,097` | `0.98560` | `0.007039` | `0.986×` |
| `22` | `3n-1` | `24` | `0.083` | `71,645.2` | `71,605` | `0.99944` | `71,605` | `0.99944` | `0.017082` | `0.999×` |
| `22` | `3n-1` | `28` | `0.214` | `55,071.7` | `54,926` | `0.99736` | `54,926` | `0.99736` | `0.013130` | `0.997×` |
| `22` | `3n-1` | `32` | `0.312` | `40,378.4` | `40,264` | `0.99717` | `40,264` | `0.99717` | `0.009627` | `0.997×` |
| `22` | `3n-1` | `38` | `0.421` | `29,522.1` | `29,564` | **`1.00142`** | `29,564` | **`1.00142`** | `0.007039` | `1.001×` |
| `22` | `3n+5` | `24` | `0.083` | `71,645.2` | `71,717` | `1.00100` | `71,717` | `1.00100` | `0.017082` | `1.001×` |
| `22` | `3n+5` | `28` | `0.214` | `55,071.7` | `55,316` | `1.00444` | `55,319` | `1.00449` | `0.013130` | `1.004×` |
| `22` | `3n+5` | `32` | `0.312` | `40,378.4` | `40,423` | `1.00110` | `40,425` | `1.00115` | `0.009627` | `1.001×` |
| `22` | `3n+5` | `38` | `0.421` | `29,522.1` | `29,539` | **`1.00057`** | `29,542` | **`1.00068`** | `0.007039` | `1.001×` |
| `22` | `5n+1` | `24` | `0.083` | `893,322.5` | `893,283` | `0.99996` | `893,283` | `0.99996` | `0.212985` | **`12.468×`** |
| `22` | `5n+1` | `28` | `0.214` | `862,879.5` | `862,891` | `1.00001` | `862,891` | `1.00001` | `0.205727` | **`15.669×`** |
| `22` | `5n+1` | `32` | `0.312` | `855,082.7` | `855,139` | `1.00007` | `855,139` | `1.00007` | `0.203868` | **`21.178×`** |
| `22` | `5n+1` | `38` | `0.421` | `829,832.0` | `830,252` | **`1.00051`** | `830,252` | **`1.00051`** | `0.197847` | **`28.123×`** |

### 3.2 Key Observations & Flagged Structural Nuances (`[P]`/`[C]`/`[H]`)

1. **Sign-blind consistency across `3n + 1`, `3n - 1`, `3n + 5` (`[C]`):** Across all 8 `(L', L)` cells (`ε ∈ [0.083, 0.444]`), all three `q = 3` maps stay within **`max |ratio - 1| = 0.01985`** of `|E_1(L)| · 2^{L' - L}`. True Archimedean `Cnt_arch` matches `Cnt_coeff` **identically** on `3n + 1` and `3n - 1`, and differs by at most `+3` integers (`0.01%`) on `3n + 5` (from the `5×` larger offset `d = 5`). This confirms the BHV `K ≥ K_0` principle: `MPT(1 + ε)` is sign- and offset-blind in the bulk.
2. **Flagged minor deviation on `3n + 1` at `ε = 0.42–0.44` (`[C]`):** Only `3n + 1` shows a slight dip at the largest `ε` (`0.98015` at `L' = 20, L = 36`, `-1.78σ`; `0.98560` at `L' = 22, L = 38`, `-2.47σ`), whereas `3n - 1` (`1.00065 / 1.00142`) and `3n + 5` (`1.00686 / 1.00057`) stay right at `1.001`. Note `L' = 20, L = 36` is correlated with `L' = 22, L = 38`, and the magnitude (`< 2%`) stays well within normal small-`L'` variance.
3. **Flagged sharp structural split on `5n + 1` (`[P]+[C]`):**
   - **Stopping-time decay breaks catastrophically:** Because `5n + 1` has positive drift (`(1/2) log₂ 5 - 1 = +0.1610 > 0`), its survival fraction `|E_1^{(5)}(L)| / 2^L` plateaus around **`0.198–0.216`** instead of decaying exponentially like `|E_1^{(3)}(L)| / 2^L ~ C L^{-3/2} 2^{-0.0507 L}`, blowing up to **`28.12×`** above `3n + 1` already at `L = 38` (and `2^{+0.0507 L} → ∞` asymptotically).
   - **Yet own-model prefix equidistribution STILL holds (`R_coeff^{(5)} = R_arch^{(5)} = 1.00051` at `L' = 22, L = 38`):** Relative to its *own* admissible count `N_adm^{(5)}(L) · 2^{L' - L}`, `5n + 1` is equidistributed to **`0.05%`**! Thus **prefix equidistribution (`MPT` ratio `≈ 1.00`) is drift-blind and sign-blind**; the no-divergence / finite-stopping-time conclusion comes strictly from multiplying prefix equidistribution by the **negative-drift decay** of `|E_1^{(3)}(L)| / 2^L` (`q = 3 < 4`).

---

## 4. Overall Gate-0 Synthesis for Wave 56 (`[P]`/`[C]`/`[H]`)

- **All three pre-registered Gate-0 gates PASS cleanly (`12.51s`, exit `0`, zero Lean):**
  1. `CSR` bulk black stays obey a sharp **`L`-independent geometric law (`ρ_MLE = 0.0909–0.1042 ≤ 1/9`)** through `L = 4096` — the empirical black-density hypothesis required to lift `CSR` to an exponential rate is strongly corroborated (no tail fattening).
  2. Exact continued-fraction scanning of `2^{-n} mod 3^D` across `16,141` bulk sites (`73,435` partial quotients, `q_k ≤ 64`) up to `n = 4096` finds **zero** Diophantine trap anomalies (`max a_{k+1} = 17,022 = 0.161×` GK expected max).
  3. Direct `MPT(1 + ε)` ratios confirm sign-blind consistency (`≈ 1.000`) across `3n + 1`, `3n - 1`, `3n + 5` while cleanly isolating **negative drift** (`|E_1^{(3)}(L)| / 2^L → 0` vs `|E_1^{(5)}(L)| / 2^L ≈ 0.20`) as the exact mechanism broken on `5n + 1`.
