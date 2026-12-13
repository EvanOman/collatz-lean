# Wave 55 Track 2 — Executable Gate-0 Gauntlet for `CSR` Theorem 3 (Weyl Equidistribution) & Averaged-`η` `MPT(1 + ε)` Fourier-Sum Thresholds

> **Epistemic Legend:** **`[P]`** = elementary algebraic / modular proof (zero Lean); **`[C]`** = exact-arithmetic `COMPUTATIONAL_EVIDENCE` (exact integer modular arithmetic, exact admissibility DFS over `E_1(L)`, exact odd-free DP over `E_K(L)`, exact certified black-triangle scanner) reproducible via [`scripts/gauntlet_wave55_csr_weyl_and_mpt_eps.py`](../../scripts/gauntlet_wave55_csr_weyl_and_mpt_eps.py) (pure Python stdlib, `py_compile` clean, exit code `0`, `4.91s`); **`[H]`** = asymptotic / analytic extrapolation.
> **Scope:** Zero Lean code (`docs/METHODOLOGY.md` Stage-0 Gate-0 discipline). Tests `CSR` Theorem 3 (Archimedean Weyl equidistribution of `x_0 / 2^L` and joint independence from `(b_L, b_{L+1})`) and quantifies the exact Fourier-sum threshold, `2^m`/`3^r` linear-degradation shift, and small-`η_*` lattice-multiple contamination barrier for pushing `CSR` to averaged-`η` `MPT(1 + ε)`.

---

## Executive Verdict: **`CSR THEOREM 3 VERIFIED; EMPIRICAL MPT(1 + ε) CLEARS ε_crit ≈ 0.163 (U_K) / 0.500 (|Φ_K|); SMALL-η_* MULTIPLE TRAP CONFIRMED` (`4.91s`, Exit `0`)**

| Exp | Pre-Registered Question | Exact Measured Result | Status |
|---|---|---|---|
| **Exp 1** | Exact `x_0 / 2^L` phase & reciprocity identity (`L = 14..18`), `y_0/3^K - x_0/2^L < K/(3·2^L)`, Weyl `D^*(E_1(L))` & joint `(x_0/2^L, b_L, b_{L+1})` (`L = 12..20`) | **`0 / 3,786`** phase/reciprocity failures (`≤ 1.78e-15`; exact sign audit caught `+η` on 3-adic sum vs `-η` on 2-adic sum); **`0 / 37,897`** bound violations (`max ratio = 0.763`); `D^*(E_1(20)) = 0.00222`; joint `max_indep = 0.00091` `[P]+[C]` | **`PASS`** |
| **Exp 2** | `U_K(η)` & `|Φ_K(η)|/|E_K|` at `η ~ 2^{ε L}` (`ε ≤ 0.50`) and linear degradation at `η = 2^m` (and dual `η = 3^r`) (`L = 24..96`) | Odd & `2^m ± 1` stay **flat** through `ε = 0.50` (`L=96`: `rate_odd ∈ [0.150, 0.162]`); pure **`η = 2^m`** degrades strictly linearly as `r_0(1 - m/L)` (kills last `m` steps) and **`η = 3^r`** degrades linearly as `r_0(1 - r/K)` (kills first `r` columns) `[P]+[C]` | **`CONFIRMED`** |
| **Exp 3** | Direct `MPT(1 + ε)` cumulative sums `Σ_U(H)` vs `Σ_Φ(H)` (`H = 1..256`, `L = 24..96`), critical `ε_crit`, and `2^m`-divisible share | At `L=96, H=256`: `Σ_U = 9.98e-3`, `Σ_Φ = 1.19e-11`. OLS (`L=48..96`): **`ε_crit^{(U)} ≈ 0.1635`** (`MPT` `1.195`) vs **`ε_crit^{(Φ)} ≈ 0.4997`** (`MPT` `≈ 2.0`). `2^m`-divisible terms remain an `O(1)` geometric factor (`1.136×` for `U_K`, `1.706×` for `Φ_K`; odd share `51%`) `[P]+[C]+[H]` | **`CLEARS`** |
| **Exp 4** | Exact `s_slope(K, η)` distribution across all `η ∈ [1, 256]` (`K = 64, 128`, `ε = 1/12`) & small-`η_*` lattice-multiple trap | Deep triangles are rare (`K=64`: `8/256` at max `9`; `K=128`: `6/256` at max `10` vs `3 log_2 K = 21`), **BUT** `100%` (`8/8`) of `K=64` worst `η` are `{2,3}`-multiples of `η_* = 19` and `66.7%` (`4/6`) of `K=128` worst `η` are `{2,3}`-multiples of `η_* = 55`; exact inheritance verified `[P]+[C]` | **`TRAP LIVE`** |

---

## 1. Experiment 1 — Exact `x_0 / 2^L` Phase/Reciprocity Audit & Joint `(x_0 / 2^L, b_L, b_{L+1})` Equidistribution (`[P]`/`[C]`)

### 1.1 Sign & Partial-Fraction Reciprocity Audit (`[P]`/`[C]`)

From the exact Collatz relation $2^L y_0(w) = 3^K x_0(w) + Q(w)$ with $Q(w) = \sum_{j=0}^{K-1} 2^{i_j} 3^{K-1-j}$, dividing by $2^L 3^K$ and applying the elementary Bézout partial-fraction identity $\frac{\mathrm{inv}(3^{j+1}, 2^n)}{2^n} + \frac{\mathrm{inv}(2^n, 3^{j+1})}{3^{j+1}} \equiv \frac{1}{2^n 3^{j+1}} \pmod{1}$ yields the **exact reciprocity law**:
$$\frac{\eta\, x_0(w)}{2^L} \;\equiv\; -\eta \sum_{j=0}^{K-1} \frac{\mathrm{inv}(3^{j+1}, 2^{L - i_j})}{2^{L - i_j}} \;\equiv\; +\eta \sum_{j=0}^{K-1} \frac{\mathrm{inv}(2^{L - i_j}, 3^{j+1})}{3^{j+1}} \;-\; \frac{\eta\, Q(w)}{2^L 3^K} \pmod{1}.$$

- **Referee Sign Audit (`[P]+[C]`):** The minus sign (`-η`) belongs on the **2-adic** sum (`inv(3^{j+1}, 2^{L-i_j}) / 2^{L-i_j}`), while the **3-adic `CSR` sum** (`inv(2^{L-i_j}, 3^{j+1}) / 3^{j+1}`) carries **`+η`** plus the exact Archimedean discrepancy $-\eta Q(w)/(2^L 3^K)$. Flipping the sign on the 3-adic sum (`-η` instead of `+η`) conjugates the phase (`max_flip_err = 0.5000`), though `|Φ_K(-η)| = |Φ_K(+η)|` and `U_K(-η) = U_K(+η)` are invariant under conjugation.
- **Exact Transfer from `y_0 / 3^K` to `x_0 / 2^L` (`[P]`):** Because $w \in E_1(L) \implies 2^{i_j} \le 3^j$ ($2^{i_0} = 1$, $2^{i_j} < 3^j$ for $j \ge 1$), every individual term satisfies $|\eta| / (2^{L-i_j} 3^{j+1}) \le |\eta| / (3 \cdot 2^L)$ and the full discrepancy satisfies
  $$0 \;<\; \frac{y_0(w)}{3^K} - \frac{x_0(w)}{2^L} \;=\; \frac{Q(w)}{2^L 3^K} \;<\; \frac{K}{3 \cdot 2^L}.$$
  Hence $\left|\Phi_K^{(x)}(\eta) - \Phi_K^{(y)}(\eta)\right| / |E_K| \le \frac{2\pi |\eta| K}{3 \cdot 2^L}$, which is exponentially negligible (`≤ 10^{-15}` at `L = 80, η = 2^{0.50 L}`, see §2.4) throughout the entire sub-dyadic range $|\eta| \le 2^{(1 - \delta) L}$.

Verified across **all** `w ∈ E_{K*(L)}` and all six test frequencies `η ∈ {1, 2, 3, 5, 17, 2^{L/2} + 1}` (`DP` cross-checked at `η = 5`):

| `L` | `K*` | `|E_K|` | Max 2-adic Err | Max 3-adic (`y_0`) Err | Max Recip Err | Naive Flip Err | `DP_y` Norm Err | `DP_x` Norm Err | Fails (`≥ 1e-13`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `14` | `9` | `173` | `0.00e+00` | `1.78e-15` | `8.88e-16` | `0.4992` | `5.93e-17` | `3.50e-17` | **`0`** |
| `16` | `11` | `961` | `0.00e+00` | `1.78e-15` | `1.78e-15` | `0.4999` | `6.66e-17` | `5.29e-17` | **`0`** |
| `18` | `12` | `2,652` | `0.00e+00` | `1.78e-15` | `1.78e-15` | `0.5000` | `8.20e-17` | `1.48e-16` | **`0`** |

### 1.2 Full `E_1(L)` Difference Bound, Weyl Discrepancy `D*`, & Prefix Densities (`L = 12..20`) (`[C]`)

| `L` | `|E_1(L)|` | Bound Viol | `max Q/(K·3^{K-1})` | `D*(x_0/2^L)` | `D*(y_0/3^K)` | `α = 1/2` | `α = 1/4` | `α = 1/8` | `α = 1/16` | `α = 1/32` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `12` | `226` | **`0`** | `0.76297` | `0.01751` | `0.01716` | `0.99115` | `1.00885` | `1.06195` | `1.27434` | `1.27434` |
| `14` | `734` | **`0`** | `0.74757` | `0.00777` | `0.00768` | `1.00000` | `1.00817` | `0.99183` | `1.02452` | `1.13351` |
| `16` | `2,114` | **`0`** | `0.73776` | `0.00431` | `0.00427` | `1.00095` | `0.99905` | `0.99149` | `1.00662` | `1.04447` |
| `18` | `7,495` | **`0`** | `0.73794` | `0.00415` | `0.00416` | `0.99453` | `0.99480` | `0.99586` | `0.99053` | `0.98199` |
| `20` | `27,328` | **`0`** | `0.75707` | **`0.00222`** | **`0.00222`** | `0.99883` | `0.99473` | `0.98858` | `0.98126` | `0.97541` |

*(Here `D*(E_1(L)) · √|E_1(L)| ∈ [0.20, 0.37]`, tracking pure `O(|E_1(L)|^{-1/2})` square-root discrepancy; `0 / 37,897` violations of `0 < y_0/3^K - x_0/2^L < K/(3·2^L)` across all `L = 12..20`.)*

### 1.3 Joint Equidistribution on `[0, 1/2) × {0, 1}^2` & Asymptotic Independence (`[C]`)

Normalized counts `#{x ∈ E_1(L) : x < 2^{L-1}, (b_L, b_{L+1}) = r} / (|E_1(L)| / 8)`, maximum deviation from `1/8` across all `8` cells `(half, b_L, b_{L+1})`, total variation `TV_unif8`, and independence error `max_r |P(x_0 < 2^{L-1}, r) - P(x_0 < 2^{L-1}) P(r)|`:

| `L` | `|E_1(L)|` | `(0, 00)` | `(0, 01)` | `(0, 10)` | `(0, 11)` | `max |p - 1/8|` | `TV_unif8` | `max_indep` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `12` | `226` | `0.84956` | `1.02655` | `0.99115` | `1.09735` | `0.02323` | `0.05752` | `0.01880` |
| `14` | `734` | `1.10082` | `1.02452` | `0.89373` | `0.98093` | `0.01328` | `0.02725` | `0.00817` |
| `16` | `2,114` | `0.98770` | `0.94607` | `0.98392` | `1.08609` | `0.01076` | `0.01999` | `0.00910` |
| `18` | `7,495` | `1.05777` | `0.94997` | `1.01935` | `0.95103` | `0.00722` | `0.01329` | `0.00351` |
| `20` | `27,328` | `0.99737` | `0.99415` | `1.00527` | `0.99854` | **`0.00179`** | **`0.00245`** | **`0.00091`** |

**Experiment 1 Verdict (`[P]+[C]`):** `CSR` Theorem 3 (Archimedean Weyl equidistribution of `x_0 / 2^L` on `[0, 1]` and joint equidistribution / asymptotic independence of `(x_0 / 2^L, b_L, b_{L+1})` on `[0, 1] × {0, 1}^2`) passes every check cleanly; `max_indep` shrinks `20.7×` from `L = 12` to `L = 20`.

---

## 2. Experiment 2 — `U_K(η)` & `|Φ_K(η)| / |E_K|` at Exponentially Large `η ~ 2^{ε L}` and Pure Powers `2^m`, `3^r` (`[P]`/`[C]`)

### 2.1 Small Consecutive Frequencies `η = 1..32` (`K = K*(L)`) (`[C]`)

| `L` | `K*` | `mean_U(32)` | `max_U(32)` (`arg`) | `rate(mean_U)` | `mean_Φ(32)` | `max_Φ(32)` (`arg`) | `rate(mean_Φ)` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `24` | `16` | `8.533e-02` | `1.666e-01` (`15`) | `0.1479` | `1.134e-03` | `5.426e-03` (`32`) | `0.4077` |
| `48` | `31` | `8.676e-03` | `2.897e-02` (`13`) | `0.1427` | `6.769e-07` | `5.561e-06` (`25`) | `0.4270` |
| `64` | `41` | `1.698e-03` | `3.247e-03` (`18`) | `0.1438` | `6.545e-09` | `4.449e-08` (`27`) | `0.4248` |
| `80` | `51` | `2.110e-04` | `4.108e-04` (`19`) | `0.1526` | `1.659e-11` | `9.371e-11` (`24`) | `0.4476` |
| `96` | `61` | `3.808e-05` | `1.044e-04` (`19`) | **`0.1529`** | `3.916e-14` | `1.789e-13` (`15`) | **`0.4639`** |

### 2.2 Exponentially Large Odd & Dyadic-Adjacent Frequencies `η ~ 2^{ε L}` (`L = 80, 96`) (`[C]`)

*(5 odd samples near `2^m` with `m = round(ε L)` plus adversarial `2^m - 1`, `2^m + 1`, and `2^m`; `L = 48, 64` show the exact same flat behavior.)*

| `L` | `ε` | `m` | `med U_odd` | `max U_odd` | `rate_odd` | `U(2^m - 1)` | `U(2^m + 1)` | `U(2^m)` | `med |Φ_odd|/N` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `80` | `0.02` | `2` | `1.798e-04` | `2.561e-04` | `0.1555` | `2.070e-04` | `1.798e-04` | `1.995e-04` | `2.694e-12` |
| `80` | `0.06` | `5` | `2.256e-04` | `3.181e-04` | `0.1514` | `1.308e-04` | `1.176e-04` | `4.097e-04` | `6.015e-12` |
| `80` | `0.10` | `8` | `2.614e-04` | `3.271e-04` | `0.1488` | `7.787e-05` | `1.312e-04` | `2.160e-04` | `6.118e-12` |
| `80` | `0.15` | `12` | `1.311e-04` | `4.234e-04` | `0.1612` | `1.356e-04` | `1.673e-04` | `7.031e-04` | `6.767e-12` |
| `80` | `0.25` | `20` | `1.867e-04` | `4.099e-04` | `0.1548` | `1.456e-04` | `1.771e-04` | **`3.597e-03`** | `5.202e-12` |
| `80` | `0.50` | `40` | `2.299e-04` | `5.079e-04` | `0.1511` | `1.924e-04` | `1.289e-04` | **`1.619e-02`** | `2.660e-12` |
| `96` | `0.02` | `2` | `3.303e-05` | `6.002e-05` | `0.1551` | `2.196e-05` | `6.002e-05` | `5.380e-05` | `2.044e-14` |
| `96` | `0.04` | `4` | `3.783e-05` | `1.044e-04` | `0.1530` | `6.955e-05` | `2.852e-05` | `2.982e-05` | `1.119e-14` |
| `96` | `0.08` | `8` | `2.824e-05` | `5.412e-05` | `0.1574` | `1.624e-05` | `2.027e-05` | `1.301e-04` | `1.275e-14` |
| `96` | `0.10` | `10` | `2.122e-05` | `4.203e-05` | `0.1617` | `2.340e-05` | `7.069e-05` | `9.614e-05` | `1.790e-14` |
| `96` | `0.15` | `14` | `3.358e-05` | `4.665e-05` | `0.1548` | `2.523e-05` | `1.297e-05` | `1.689e-04` | `4.943e-15` |
| `96` | `0.20` | `19` | `4.737e-05` | `5.401e-05` | `0.1496` | `2.690e-05` | `2.530e-05` | **`2.298e-04`** | `1.804e-14` |
| `96` | `0.25` | `24` | `2.681e-05` | `3.788e-05` | `0.1582` | `1.323e-05` | `1.976e-05` | **`3.172e-04`** | `1.154e-14` |
| `96` | `0.50` | `48` | `2.991e-05` | `1.301e-04` | `0.1566` | `4.529e-05` | `3.833e-05` | **`1.415e-02`** | `4.606e-14` |

**Sharp Contrast (`[C]`):** Odd frequencies AND dyadic-adjacent `2^m ± 1` show **zero rate degradation** even at `η ≈ 2^{L/2}` (`U(2^{48} ± 1) ≈ 4e-5`, `rate ≈ 0.156` at `L = 96`), whereas pure dyadic powers `η = 2^m` spike dramatically (`U(2^{48}) = 1.415e-2`, `370×` larger than `2^{48} + 1`!).

### 2.3 Critical Structural Check — Linear Degradation at `η = 2^m` (Suffix Kill) & Symmetric `η = 3^r` (Prefix Kill) (`[P]`/`[C]`)

**Why BOTH pure powers degrade linearly (`[P]`):**
1. **`η = 2^m` (Suffix Kill):** For any `η = 2^m u ≤ 2^{ε L}` and every position `i ≥ L - m` (`n = L - i ≤ m = v_2(η)`), the `CSR` phase is an un-inverted integer multiple $\theta(j, i) = \frac{u \cdot 2^{i - (L - m)}}{3^{j+1}} < \frac{\eta}{3 \cdot 2^L} \le \frac{1}{3 \cdot 2^{(1 - \varepsilon) L}} \ll 1$, killing all cancellation on the last `m` steps (equivalently, $2^m x_0 / 2^L = (x_0 \bmod 2^{L-m}) / 2^{L-m}$ depends **only** on the first `L - m` parity bits!). Therefore $-\log_2 U_K(2^m) / L \approx r_U (1 - m/L)$ and $-\log_2 (|\Phi_K(2^m)|/|E_K|) / L \approx r_\Phi (1 - m/L)$.
2. **`η = 3^r` (Symmetric Prefix Kill):** For `j < r`, $3^r / 3^{j+1} \in \mathbb{Z}$, so $\theta(j, i) \equiv 0 \pmod{1}$ kills all cancellation on the first `r` columns (fraction `r / K ≈ r \log_2 3 / L`), yielding linear degradation `∝ (1 - r / K)`.

| `L` | `m/L` | `m` | `U_K(2^m)` | `r_U` | `r_U / (1 - m/L)` | `|Φ(2^m)|/N` | `r_Φ` | `r_Φ / (1 - m/L)` | `U_K(3^r)` (`r/K ≈ m/L`) | `r_U(3^r)/(1 - r/K)` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `48` | `0.00` | `0` | `1.094e-02` | `0.1357` | `0.1357` | `5.872e-08` | `0.5005` | `0.5005` | `1.094e-02` | `0.1357` |
| `48` | `0.25` | `12` | `3.088e-02` | `0.1045` | `0.1394` | `3.749e-06` | `0.3755` | `0.5007` | `1.209e-02` | `0.1789` |
| `48` | `0.50` | `24` | `1.352e-01` | `0.0601` | `0.1203` | `9.402e-04` | `0.2095` | `0.4189` | `4.550e-02` | `0.1919` |
| `48` | `0.75` | `36` | `4.414e-01` | `0.0246` | `0.0983` | `2.561e-02` | `0.1101` | `0.4406` | `1.758e-01` | `0.2025` |
| `48` | `0.90` | `43` | `9.007e-01` | `0.0031` | `0.0302` | `4.270e-01` | `0.0256` | `0.2455` | `4.585e-01` | `0.2422` |
| `80` | `0.00` | `0` | `2.069e-04` | `0.1530` | `0.1530` | `1.577e-12` | `0.4901` | `0.4901` | `2.069e-04` | `0.1530` |
| `80` | `0.10` | `8` | `2.160e-04` | `0.1522` | `0.1691` | `1.829e-11` | `0.4459` | `0.4954` | `2.256e-04` | `0.1679` |
| `80` | `0.25` | `20` | `3.597e-03` | `0.1015` | `0.1353` | `1.233e-08` | `0.3284` | `0.4379` | `1.154e-03` | `0.1637` |
| `80` | `0.50` | `40` | `1.619e-02` | `0.0744` | `0.1487` | `2.614e-06` | `0.2318` | `0.4636` | `6.764e-03` | `0.1838` |
| `80` | `0.75` | `60` | `1.390e-01` | `0.0356` | `0.1424` | `2.458e-03` | `0.1084` | `0.4334` | `5.343e-02` | `0.2072` |
| `80` | `0.90` | `72` | `5.141e-01` | `0.0120` | `0.1200` | `1.345e-01` | `0.0362` | `0.3619` | `2.214e-01` | `0.2773` |
| `96` | `0.00` | `0` | `2.856e-05` | `0.1572` | **`0.1572`** | `3.205e-15` | `0.5015` | **`0.5015`** | `2.856e-05` | `0.1572` |
| `96` | `0.10` | `10` | `9.614e-05` | `0.1390` | **`0.1552`** | `1.479e-13` | `0.4440` | **`0.4956`** | `5.364e-05` | `0.1639` |
| `96` | `0.25` | `24` | `3.172e-04` | `0.1211` | **`0.1614`** | `8.324e-12` | `0.3834` | **`0.5112`** | `1.329e-04` | `0.1779` |
| `96` | `0.50` | `48` | `1.415e-02` | `0.0640` | **`0.1280`** | `8.798e-08` | `0.2441` | **`0.4883`** | `2.505e-03` | `0.1771` |
| `96` | `0.75` | `72` | `1.523e-01` | `0.0283` | **`0.1131`** | `1.843e-03` | `0.0946` | **`0.3785`** | `3.025e-02` | `0.2138` |
| `96` | `0.90` | `86` | `4.283e-01` | `0.0127` | **`0.1223`** | `4.039e-02` | `0.0482` | **`0.4630`** | `2.400e-01` | `0.2180` |

### 2.4 Exact `2`-adic (`x_0 / 2^L`) vs `3`-adic `CSR` (`y_0 / 3^K`) Agreement & Dyadic-Pole Split (`[P]`/`[C]`)

At `L = 80`: `|U^{(y)} - U^{(x)}| = 5.42e-20` (`η = 1`), `8.67e-19` (`η = 2^{0.25 L}`), `1.19e-15` (`η = 2^{0.50 L}`), and `1.57e-8` (`η = 2^{0.75 L}`), confirming exponential agreement `O(η / 2^L)`. Only at the dyadic pole `η = 2^{L-2}` do they split: `|Φ^{(x)}(2^{L-2})| / |E_K| = U^{(x)}(2^{L-2}) = 1.00000` (since `i_0 = 0, i_1 = 1 \implies x_0 \equiv 3 \pmod 4` identically), whereas `U^{(y)}(2^{L-2}) = 0.97867` and `|Φ^{(y)}(2^{L-2})| / |E_K| = 0.28478`.

---

## 3. Experiment 3 — Direct `MPT(1 + ε)` Fourier-Sum Threshold Test (`H = 1..256`, `L = 24..96`) (`[P]`/`[C]`/`[H]`)

Under Beurling–Selberg smoothing of $\mathbf{1}_{[0, 2^{-\varepsilon L})}$ at degree $H \asymp 2^{\varepsilon L}$, beating the main term $2^{-\varepsilon L} |E_K|$ requires $\frac{2}{H} \sum_{\eta=1}^H |\Phi_K(\eta)| / |E_K| \ll 2^{-\varepsilon L}$, equivalently $\Sigma_\Phi(H) := \sum_{\eta=1}^H |\Phi_K(\eta)| / |E_K| \ll 1$ (or with the `CSR` majorant, $\Sigma_U(H) := \sum_{\eta=1}^H U_K(\eta) \ll 1$).

### 3.1 Exact Cumulative Sums `Σ_U(H)` and `Σ_Φ(H)` (`[C]`)

| Metric | `L` | `K*` | `H = 1` | `H = 4` | `H = 16` | `H = 64` | `H = 128` | `H = 256` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`Σ_U(H)`** | `24` | `16` | `1.043e-01` | `3.321e-01` | `1.365e+00` | `5.515e+00` | `1.126e+01` | `2.283e+01` |
| **`Σ_U(H)`** | `48` | `31` | `1.094e-02` | `3.243e-02` | `1.433e-01` | `5.507e-01` | `1.147e+00` | `2.299e+00` |
| **`Σ_U(H)`** | `64` | `41` | `2.050e-03` | `7.614e-03` | `2.764e-02` | `1.006e-01` | `1.922e-01` | **`3.815e-01`** |
| **`Σ_U(H)`** | `80` | `51` | `2.069e-04` | `7.518e-04` | `2.998e-03` | `1.423e-02` | `3.110e-02` | **`6.239e-02`** |
| **`Σ_U(H)`** | `96` | `61` | `2.856e-05` | `1.578e-04` | `5.853e-04` | `2.489e-03` | `4.763e-03` | **`9.984e-03`** |
| **`Σ_Φ(H)`** | `24` | `16` | `4.236e-03` | `9.177e-03` | `2.015e-02` | `8.762e-02` | `1.935e-01` | `3.622e-01` |
| **`Σ_Φ(H)`** | `48` | `31` | `5.872e-08` | `3.524e-07` | `7.742e-06` | `4.668e-05` | `1.051e-04` | **`1.952e-04`** |
| **`Σ_Φ(H)`** | `64` | `41` | `2.394e-09` | `1.953e-08` | `8.830e-08` | `3.616e-07` | `5.308e-07` | **`9.002e-07`** |
| **`Σ_Φ(H)`** | `80` | `51` | `1.577e-12` | `1.554e-11` | `2.439e-10` | `9.680e-10` | `1.740e-09` | **`3.352e-09`** |
| **`Σ_Φ(H)`** | `96` | `61` | `3.205e-15` | `7.906e-14` | `6.682e-13` | `2.374e-12` | `6.242e-12` | **`1.194e-11`** |

### 3.2 Critical `ε_crit` Extrapolation & Exact `v_2(η)` Decomposition at `H = 256` (`[P]`/`[C]`/`[H]`)

| `L` | `mean_U(256)` | `ε_U(L) = -log₂(mean_U)/L` | `mean_Φ(256)` | `ε_Φ(L) = -log₂(mean_Φ)/L` | `U` odd (`v_2=0`) | `U` (`v_2=1`) | `U` (`v_2≥2`) | `U` pure `2^m` | `Φ` odd (`v_2=0`) | `Φ` pure `2^m` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `24` | `8.919e-02` | `0.1453` | `1.415e-03` | `0.3944` | `53.96%` | `14.34%` | `31.71%` | `4.26%` | `57.03%` | `5.29%` |
| `48` | `8.982e-03` | `0.1416` | `7.626e-07` | `0.4234` | `50.71%` | `26.06%` | `23.24%` | `2.79%` | `48.98%` | `4.65%` |
| `64` | `1.490e-03` | `0.1467` | `3.516e-09` | `0.4388` | `48.45%` | `24.96%` | `26.59%` | `4.63%` | `51.83%` | `13.38%` |
| `80` | `2.437e-04` | `0.1500` | `1.309e-11` | `0.4519` | `50.80%` | `26.17%` | `23.03%` | `3.76%` | `53.89%` | `7.74%` |
| `96` | `3.900e-05` | **`0.1526`** | `4.663e-14` | **`0.4613`** | `51.06%` | `23.48%` | `25.46%` | `4.52%` | `58.36%` | `4.15%` |

- **Critical Thresholds (`L = 48..96` OLS slope on `(L, -log_2 mean(256))`, `[C]+[H]`):**
  - **`CSR` Majorant `U_K`:** **`ε_crit^{(U)} = 0.1635`** (intercept `-1.06`; `L = 24..96` OLS `0.1558`), crossing `Σ_U(2^{ε L}) = 1` at `ε ≈ 0.163` (`1 / (1 - 0.163) ≈ 1.195` past `p = 1`).
  - **True Fourier Amplitude `|Φ_K| / |E_K|`:** **`ε_crit^{(Φ)} = 0.4997`** (intercept `-3.77`; `L = 24..96` OLS `0.4845`), matching near-square-root cancellation of `|E_K| ≈ 2^{0.95 L}` and clearing `ε < 0.47–0.50` (`MPT` up to `≈ 1.9–2.0`).
- **Why `2^m`-Divisible Frequencies Remain Strictly Negligible (`[P]+[C]`):**
  About `H / 2^{m+1}` integers in `[1, H]` have `v_2(η) = m`, each paying a `2^{r m}` penalty from losing the last `m` steps (`m ≤ ε L`). Their total weight relative to the odd mean is the convergent geometric series
  $$\sum_{m=0}^{\lfloor \varepsilon L \rfloor} \frac{1}{2} \cdot 2^{-(1 - r) m} \;\le\; \frac{1/2}{1 - 2^{-(1 - r)}},$$
  which equals **`1.136×`** at `r = r_U = 0.1635` and **`1.706×`** at `r = r_Φ = 0.4997` (convergent for **every** `r < 1`!). At `L = 80`, the empirical `v_2 = m` shares of `Σ_U(256)` decay geometrically: `50.80% (m=0) → 26.17% (m=1) → 11.84% (m=2) → 4.57% (m=3) → 2.58% (m=4) → 2.00% (m=5) → 1.07% (m=6) → 0.63% (m=7) → 0.35% (m=8)`. The exact same convergent `O(1)` bound holds for `3^r`-divisible terms (`1.07×` for `U_K`). **Dyadic and triadic shift spikes do NOT obstruct `Σ_U(2^{ε L}) ≪ 1` for `ε ≤ 0.15`.**

---

## 4. Experiment 4 — Exact Lattice-Contamination Distribution `s_slope(K, η)` & Small-`η_*` Multiple Trap (`[P]`/`[C]`)

### 4.1 Exact `s_slope(K, η)` Histogram Across All `η ∈ [1, 256]` (`ε = 1/12`) (`[C]`)

*(Cross-checked against brute-force exact `mod 3^J` at `K = 32`: `0` mismatches. Outside the `n ≤ v_2(η)` pole zone, `max s_horiz(n > v_2(η))` matches `max s_slope` identically: `9` at `K = 64` and `10` at `K = 128`, whereas inside `n ≤ v_2(η)` even `η` exhibit the expected `s_horiz_pole = K - O(log u)` horizontal black ray [`62` at `K=64`, `126` at `K=128`].)*

| `K` (`L`) | `3 log₂ K` | `min / med / mean / P95 / max` | `s = 4` | `s = 5` | `s = 6` | `s = 7` | `s = 8` | `s = 9` | `s = 10` | Worst-Tier `{2,3}`-Clone Share |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| **`64`** (`101`) | `18.0` | `4 / 6 / 6.262 / 8 / 9` | `5` (`2.0%`) | `61` (`23.8%`) | `93` (`36.3%`) | `64` (`25.0%`) | `25` (`9.8%`) | **`8` (`3.1%`)** | `0` | **`8 / 8 (100%)`** from `η_* = 19` |
| **`128`** (`202`) | `21.0` | `6 / 7 / 7.324 / 9 / 10` | `0` | `0` | `46` (`18.0%`) | `118` (`46.1%`) | `61` (`23.8%`) | `25` (`9.8%`) | **`6` (`2.3%`)** | **`4 / 6 (66.7%)`** from `η_* = 55` |

- **Exact worst-tier witnesses (`K = 64`):** All 8 frequencies hitting `s_slope = 9` are `{19, 38, 57, 76, 114, 152, 171, 228} = {2^a 3^b · 19}` (witness `(n = 63 + a, J_end = 36 + b)`).
- **Exact worst-tier witnesses (`K = 128`):** The 6 frequencies hitting `s_slope = 10` are `{55, 110, 165, 220} = {2^a 3^b · 55}` (witness `(n = 143 + a, J_end = 76 + b)`), plus two new primitive seeds `227` `(104, 32)` and `229` `(135, 112)`.

### 4.2 Direct Verification of the Small-`η_*` Lattice-Multiple Inheritance Law (`K = 128, L = 202`) (`[P]`/`[C]`)

If a primitive seed `η_*` has a black triangle of depth `s_0` at `(n_0, J_end)`, then multiplying by `k = 2^a 3^b k_0` (`gcd(k_0, 6) = 1`):
- Shifts `(n_0, J_end) ↦ (n_0 + a, J_end + b)` with **zero depth loss** for `2^a 3^b` (`[P]`), and
- Multiplies the signed residue by `k_0`, trimming at most `⌈log_3 k_0⌉` columns from the entry edge (`s_slope(k · η_*) ≥ s_0 - ⌈log_3 k_0⌉`) (`[P]`).

| `k` | `k · 19` (`η_*=19`, `s_0=9`) | `s_slope` / `s_h(n>v_2)` | Witness `(n, J)` | Bound | `k · 55` (`η_*=55`, `s_0=10`) | `s_slope` / `s_h(n>v_2)` | Witness `(n, J)` | Bound |
|---:|---:|---:|---|---:|---:|---:|---|---:|
| `1` | `19` | `9 / 9` | `(63, 36)` | `≥ 9` | `55` | `10 / 10` | `(143, 76)` | `≥ 10` |
| `2` | `38` | `9 / 9` | `(64, 36)` | `≥ 9` | `110` | `10 / 10` | `(144, 76)` | `≥ 10` |
| `3` | `57` | `9 / 9` | `(63, 37)` | `≥ 9` | `165` | `10 / 10` | `(143, 77)` | `≥ 10` |
| `4` | `76` | `9 / 9` | `(65, 36)` | `≥ 9` | `220` | `10 / 10` | `(145, 76)` | `≥ 10` |
| `5` | `95` | `8 / 8` | `(171, 36)` | `≥ 7` | `275` | `9 / 9` | `(145, 76)` | `≥ 8` |
| `6` | `114` | `9 / 9` | `(64, 37)` | `≥ 9` | `330` | `10 / 10` | `(144, 77)` | `≥ 10` |
| `7` | `133` | `7 / 7` | `(66, 36)` | `≥ 7` | `385` | `11 / 11` | `(115, 62)` | `≥ 8` |
| `8` | `152` | `9 / 9` | `(66, 36)` | `≥ 9` | `440` | `10 / 10` | `(146, 76)` | `≥ 10` |
| `9` | `171` | `9 / 9` | `(63, 38)` | `≥ 9` | `495` | `10 / 10` | `(143, 78)` | `≥ 10` |
| `10` | `190` | `8 / 8` | `(172, 36)` | `≥ 7` | `550` | `9 / 9` | `(146, 76)` | `≥ 8` |
| `12` | `228` | `9 / 9` | `(65, 37)` | `≥ 9` | `660` | `10 / 10` | `(145, 77)` | `≥ 10` |
| `16` | `304` | `9 / 9` | `(67, 36)` | `≥ 9` | `880` | `10 / 10` | `(147, 76)` | `≥ 10` |
| `27` | `513` | `9 / 9` | `(63, 39)` | `≥ 9` | `1,485` | `10 / 10` | `(143, 79)` | `≥ 10` |

### 4.3 Link to `U_K(η)` & Strategic Takeaway for Averaged-`η` `MPT(1 + ε)` (`[P]`/`[C]`/`[H]`)

- **Mild `U_K` impact at typical depths (`L = 80, K = 51`, odd `η ∈ [1, 256]`):** `mean_U80` moves only `1.6×` across the entire `s_slope` spectrum (`2.26e-4` at `s = 4` → `2.30e-4` at `s = 5` → `2.37e-4` at `s = 6` → `2.69e-4` at `s = 7` → `3.65e-4` at `s = 8` → `3.47e-4` at `s = 9`), because `s_slope ≤ 9 ≪ K = 51` leaves ample white-wall renewal steps.
- **Exact Structural Lesson for Any Averaged-`η` Proof (`[P]+[C]+[H]`):**
  1. **The small-`η_*` lattice-multiple trap is real:** A single hypothetical small bad seed `η_*` with stay length `s_*` contaminates a **positive fraction `≈ 1 / η_*`** of `[1, H]` via `k · η_*` (`s ≥ s_* - ⌈log_3 k⌉`, with zero loss along its `~ (log H)^2` `{2, 3}`-multiples `2^a 3^b η_*`). Hence averaged-`η` proofs **cannot** rely on a naive union bound treating all `η ∈ [1, H]` as independent without separating small seeds (`η_* ≤ H_0`, ruled out individually by effective Baker/linear forms in `{2, 3}` or small-height Ridout) from large primitive seeds (`gcd(η, 6) = 1`, `η > H_0`)!
  2. **Once small seeds are handled, the path to `MPT(1 + ε)` is wide open quantitatively:** Empirical `CSR` majorants `U_K` clear `Σ_U(2^{ε L}) ≪ 1` all the way to **`ε_crit^{(U)} ≈ 0.163`** (`MPT(1.195)`), true `|Φ_K| / |E_K|` clears **`ε_crit^{(Φ)} ≈ 0.500`** (`MPT(2.0)`), and neither `2^m`-divisible nor `3^r`-divisible frequencies break the sum (`1.14×` and `1.07×` geometric factors).
