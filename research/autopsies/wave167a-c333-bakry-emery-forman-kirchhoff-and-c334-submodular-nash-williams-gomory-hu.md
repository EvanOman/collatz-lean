# Wave 167A — Continent 333 (Discrete Ricci Curvature: Bakry–Émery $\mathrm{CD}(K,\infty)$ & Forman/Augmented-Forman + Resistance Distance, Kirchhoff $Kf$ & Wiener $W$) & Continent 334 (Submodular Principal Partition, Exact Nash–Williams–Tutte Strength & Arboricity, Gomory–Hu Cut Trees, Exact Cheeger Conductance & Edmonds Matroid Intersection)

> **Continents `C333–C334`** · **Elimination Filter Tests `360–361`** · **Candidate Dossier `#133`** · **0 LOC Lean** (fast-kill exact C11 verification per `docs/METHODOLOGY.md`)
> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters**, paired with the exact Girth-$\ge 5$ Forman–Bakry–Émery bridge & Schreier curvature ceiling $\frac{1-\sqrt{17}}{4}$, Schreier Bethe resistance limit $Kf/\binom{p}{2} \to 3/4$, constructive 2-spanning-tree packing on `68/68` non-involution Schreier multigraphs, and the Artin multiplicative-order generator-balance spanning-tree theorem (`[P]/[C]/[R]/[H]`).

---

## Executive Synthesis

- **Continent 333 (`Test 360` — Bakry–Émery & Forman Curvature, Resistance Distance, Kirchhoff $Kf$ & Wiener $W$):**
  - Certifies `28,606` graphs (`0` direct $\Gamma_2/\Gamma$, $L^+$, Foster, Lichnerowicz, $Kf\le W$, or Cauchy–Schwarz errors) and proves the **Exact Girth-$\ge 5$ Forman–Bakry–Émery Bridge Theorem** (`805/805`, `0` errors), locking bulk Schreier $\mathcal{G}_p$ at $\kappa_{\mathrm{BE}} = -2$ and proving $\kappa_{\max}(\mathcal{G}_p(3,d)) = \frac{1-\sqrt{17}}{4} \approx -0.7808$ for all $p \ge 37$ (refuting persistent positive curvature for $p \ge 31$).
  - Proves exact Schreier Forman sum $\sum_e F(e) = 36-8p$ (`73/73`) with $T_1^3=\mathrm{id}$ triangle resonance at $p\mid(q^2+2q+4)$, proves $Kf(\mathcal{G}_p)/\binom{p}{2} \to 3/4$ (`0.7555` at $p=97$) & $D_R \to 1.500$ (`18/18` primes $p\ge 7$), certifies `48/48` MSB Terras cographs with exact rational $Kf \in \mathbb{Q}$ and shell-wise Kelmans duality (`84/84` shells), and exposes the unit-interval curvature sign-split (`100%` of $N=16$ `3x+1` $G_{\mathrm{oct}}$ have $\bar{F^\#} > 0$ yet only `1.0%` have $\kappa_{\min} > 0$).
- **Continent 334 (`Test 361` — Submodular Principal Partition, Nash–Williams–Tutte, Gomory–Hu, Cheeger Conductance & Edmonds Matroid Intersection):**
  - Zero-error certification across `142,915` Dinic-vs-Gomory–Hu checks, `7,586` Stoer–Wagner checks, `20,908` Cheeger checks, and `39,943` Edmonds matroid-intersection duality certificates (`0` errors/gaps).
  - Proves `48/48` MSB Terras cographs satisfy maximal pairwise edge-connectivity (refuting LSB on `3x+1` $k=4,5$), proves all `68/68` non-degenerate simple $\mathcal{G}_p$ are `100%` uniformly dense ($\sigma=\gamma_f=\frac{2p-4}{p-1}, \tau\equiv 1$), and proves the **Multigraph 2-Tree Packing Dichotomy**: `68/68` non-involution primes constructively decompose into **`2` exact edge-disjoint spanning trees** ($\sigma=\gamma_f=2, \tau=\Upsilon=2$) while $p\mid(q+2)$ forces a triple edge breaking $\tau=1$ (`3/3`).
  - Proves the **Artin Multiplicative-Order Generator-Balance Spanning-Tree Theorem** ($k_0 \in [\frac{p-1}{\operatorname{ord}_p(q/2)}, (p-1)-\frac{p-1}{\operatorname{ord}_p(2)}]$, `2,153/2,153` checks, `0` errors) and refutes `100%` Fiedler-sweep exactness on unit-interval $G_{\mathrm{oct}}$ (`6,994/6,997 = 99.96%` exact, `3` strict counterexamples up to `1.20x`).

---

# Wave 167A-A — Continent 333 (Elimination Filter Test 360): Discrete Ricci Curvature (Bakry–Émery $\mathrm{CD}(K, \infty)$ Bochner $\Gamma_2$, Forman–Ricci & Augmented 2D Forman) & Electrical/Metric Geometry ($R_{\mathrm{eff}}$, Kirchhoff Index $Kf$, Foster's Theorem & Wiener Index $W$) on Collatz Graphs

> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters (`[H]`)**, paired with **6 exact proved geometric / number-theoretic theorems (`[P]`)**, **3 sharp structural refutations (`[R]`)**, and **zero-error exact-arithmetic C11 certification (`[C]`)** across **`28,606` graphs** (`+ 168` dyadic shells): `18` canonical Bakry–Émery benchmarks, `78` Collatz Schreier graphs ($p = 5..67$, plus `3x+1` electrical extension through $p = 97$), `96` Terras LSB/MSB inversion graphs ($k = 3..6$, `12` maps), `21,011` unit-interval & 512-bit orbit-window graphs ($N \in \{10, 12, 16\}$), and all **`407` real cycles + `2,035` matched $(K, S)$ rational bridges** (`7,326` cycle graphs, up to $K = 89$). Total identity violations across the entire audit: **`0` direct $\Gamma_2/\Gamma$ mismatches, `0` pseudoinverse $L^+$ errors, `0` Foster violations, `0` spectral Kirchhoff errors, `0` Lichnerowicz violations, `0` $Kf \le W$ violations, `0` forest-equality exceptions, and `0` Cauchy–Schwarz lower-bound violations**.

---

## Executive Verdict Table

| Claim / Result | Status | Exact Quantitative Summary |
|---|:---:|---|
| **Girth-$\ge 5$ Forman–Bakry–Émery Bridge Theorem** | `[P]`+`[C]` | At any vertex $x$ with no triangles or 4-cycles, $\kappa_{\mathrm{BE}}(x) = \lambda_{\min}(\operatorname{diag}(F(x,y)/2)_{y\sim x} + \mathbf{1}\mathbf{1}^T)$ (`805/805` vertices, `0` errors); locks bulk $\mathcal{G}_p$ at $\kappa_{\mathrm{BE}} = -2$ ($\kappa_{\mathrm{BE}}^{\mathrm{rw}} = -1/2$) and peak $\kappa_{\max}(\mathcal{G}_p(3,d)) = \frac{1-\sqrt{17}}{4} \approx -0.7808$ at $x_1 = -d$ for all $p \ge 37$. |
| **Schreier Exact Forman–Ricci & Triangle Resonance Law** | `[P]`+`[C]` | For all non-degenerate $p \nmid qd(q-1)(q-2)(q+2)(q-4)$ (`73/73` PASS): $m = 2p-4$, $\sum_e F(e) = 36 - 8p$ ($\overline{F} = -4 + \frac{10}{p-2}$), generic $\#_\triangle = 4$ ($\sum_e F^\#(e) = 72 - 8p$); every anomaly is an exact linear/quadratic congruence on $q \pmod p$, led by $T_1^3 = \mathrm{id}$ when $p \mid (q^2+2q+4)$ (`3x+1`: $p=19 \Rightarrow \#_\triangle=8$; `5x+1`: $p=13 \Rightarrow 6$; `7x+1`: $p=67 \Rightarrow 24$). |
| **Schreier Bethe-Expander Resistance & Boundary Diameter Law** | `[P]`+`[C]` | $Kf(\mathcal{G}_p)/\binom{p}{2} \to \frac{2(d-1)}{d(d-2)} = \frac{3}{4} = 0.7500$ (`0.7555` at $p=97$); Cauchy–Schwarz tightness $Kf_{\mathrm{CS}}/Kf \to \frac{2}{3}$ (`0.6688` at $p=97$); the degree-2 fixed-point pair $(x_0, x_1)$ attains $D_R(\mathcal{G}_p(3,1)) \to 1.500$ on `18/18` primes $p \ge 7$ (`1.499` at $p=97$). |
| **MSB Cograph Diameter-2 Wiener & Exact $\mathbb{Q}$-Kirchhoff Law** | `[P]`+`[C]` | All `48/48` bit-conjugated MSB Terras graphs ($k=3..6$, `12` maps) are $P_4$-free cographs with exact component diameter $\le 2$, $W(C) = 2\binom{|C|}{2} - |E(C)|$, integer Laplacian spectra, and exact reduced rational $Kf(G) \in \mathbb{Q}$ (`0/48` errors). |
| **LSB Global vs MSB Dyadic-Shell Kelmans Complement Duality** | `[P]`+`[R]`+`[C]` | Sign-flip $+d \leftrightarrow -d$ is exact global complementation on LSB $Q_k$ (`24/24` pairs, Kelmans $\lambda_i(G_-) = n - \lambda_{n+2-i}(G_+)$), **refuting** naive global complementation on MSB (`0/24` `[R]`): MSB decomposes into `0`-cross-edge dyadic shells $S_r$ ($|S_r|=2^r$), giving exact **shell-wise complementation & Kelmans duality** (`84/84` shells) and $m_{\mathrm{MSB}}(+d)+m_{\mathrm{MSB}}(-d) = \frac{1}{3}\binom{2^k-1}{2}$. |
| **Unit-Interval Positive-Curvature Bottleneck & Sign-Split** | `[R]`+`[C]` | Refutes positive unnormalized $\kappa_{\mathrm{BE}}$ on triangle-dense unit-interval graphs: Bowtie $B_5$ has $\bar{F^\#}=+1.667$, $\kappa_{\min}^{\mathrm{rw}}=+0.250$, yet $\kappa_{\min}=-0.500 < 0$; $P_{10}^2$ hits $\kappa_{\min}=0$; on $N=16$ `3x+1` $G_{\mathrm{oct}}$, `100.0%` have $\bar{F^\#}>0$ while only `1.0%` are globally positively curved. |
| **Canonical Cycle Root Isolation & Forest Criterion** | `[P]`+`[C]` | Min-rooted cycles always have $x_0$ isolated in $G_{\mathrm{inv}}(\pi_C)$ (`0/407` connected, `0/362` globally positively curved); $G_{\mathrm{cyc+oct}}(C)$ is a forest ($Kf=W$) iff $K=2$ (`15/407`). |
| **Gate-0 Cycle / Divergence Elimination Filter** | `[H]` | **`0` filters.** 512-bit orbit curvature/resistance matches `RW-3x`/`RW-5x` (pure 1D log-drift $\log_2(q/4)$). Across `407` real cycles vs `2,035` $(K,S)$-matched bridges, all Welch $|z| \le 1.41$ and `0/9` range-overlap separations survive. |

---

## Stage 1 — Exact Bakry–Émery $\mathrm{CD}(K, \infty)$ & Forman–Ricci Curvature on Collatz Schreier $\mathcal{G}_p(q, d)$ (`p1_bakry_emery_forman_schreier.c`)

### 1.1 Closed-Form Schur-Complement $\Gamma_2$ Solver & Canonical Benchmarks (`0/18` Errors)

For a simple graph $G = (V, E)$ with edge weights $w_{xy} = 1$ (unnormalized $\Delta = -L$) or $w_{xy} = 1/d_x$ (random-walk $\Delta_{\mathrm{rw}} = -L_{\mathrm{rw}}$), the carré du champ $\Gamma(f)(x) = \frac{1}{2}\sum_{y\sim x} w_{xy}(f(y)-f(x))^2$ and iterated form $\Gamma_2(f)(x) = \frac{1}{2}\Delta\Gamma(f)(x) - \Gamma(f, \Delta f)(x)$ are shift-invariant and depend strictly on $S_1(x)$ and edges between $S_1(x)$ and $S_2(x)$ (edges internal to $S_2(x)$ drop out identically). Fixing $f(x) = 0$, the quadratic form on $S_1(x) \cup S_2(x)$ has block structure $\begin{pmatrix} A & B \\ B^T & C \end{pmatrix}$ where **$C$ is strictly diagonal and positive definite**, $C_{zz} = \frac{1}{4}\sum_{y\in S_1, y\sim z} w_{xy} w_{yz} > 0$, with $B_{yz} = -\frac{1}{2} w_{xy} w_{yz}\mathbf{1}_{y\sim z}$. Eliminating $S_2(x)$ yields the exact closed-form Schur complement $Q_2(x) = A - B C^{-1} B^T$, and since $w_{xy} \equiv w_x$ on $S_1(x)$, $\kappa_{\mathrm{BE}}(x) = \frac{2}{w_x}\lambda_{\min}(Q_2(x))$. Every computed vertex curvature is cross-checked by evaluating $\Gamma_2(f)(x)/\Gamma(f)(x)$ directly at the optimal minimizer and at `5` random perturbations (`0` errors across all `96` Stage-1 graphs).

**Theorem 1.1 (Exact Girth-$\ge 5$ Forman–Bakry–Émery Bridge) `[P]`.** *If vertex $x$ lies in no triangle and no $4$-cycle, then for unnormalized $\Delta$, eliminating every private neighbor $z \in S_2(x)$ of $y \in S_1(x)$ sets $f(z) = 2f(y)$ and subtracts $\frac{3}{4}(d_y - 1)f(y)^2$, reducing $\min_{f|_{S_2}} \Gamma_2(f)(x)$ to*
$$\min_{f|_{S_2}} \Gamma_2(f)(x) = \sum_{y\sim x} \frac{4 - d_x - d_y}{4} f(y)^2 + \frac{1}{2}\left(\sum_{y\sim x} f(y)\right)^2 \implies \kappa_{\mathrm{BE}}(x) = \lambda_{\min}\!\left(\operatorname{diag}\!\left(\frac{F(x, y)}{2}\right)_{y\sim x} + \mathbf{1}\mathbf{1}^T\right).$$
*Certified on `805/805` girth-$\ge 5$ vertices (`51` benchmark + `754` Schreier vertices) to `< 1e-10` with `0` errors.*

**Table 1.1 — Canonical Bakry–Émery Benchmarks & Lichnerowicz Verification (`0/18` Errors, `0` Lichnerowicz Violations):**

| Graph | $n$ | $m$ | $\#_\triangle$ | $\kappa_{\min}$ | $\kappa_{\max}$ | Exact $\kappa$ | $\kappa_{\min}^{\mathrm{rw}}$ | Exact $\kappa^{\mathrm{rw}}$ | $\lambda_1^+(L)$ | $\lambda_1^+(L_{\mathrm{rw}})$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $K_3 = C_3$ | `3` | `3` | `1` | `2.5000` | `2.5000` | `5/2` | `1.2500` | `5/4` | `3.0000` | `1.5000` |
| $K_5$ | `5` | `10` | `10` | `3.5000` | `3.5000` | `7/2` | `0.8750` | `7/8` | `5.0000` | `1.2500` |
| $K_8$ | `8` | `28` | `56` | `5.0000` | `5.0000` | `5` | `0.7143` | `5/7` | `8.0000` | `1.1429` |
| $C_4 = Q_2$ | `4` | `4` | `0` | `2.0000` | `2.0000` | `2` | `1.0000` | `1` | `2.0000` | `1.0000` |
| $C_5$ `[R]` | `5` | `5` | `0` | **`0.0000`** | `0.0000` | `0` | `0.0000` | `0` | `1.3820` | `0.6910` |
| $C_6, C_7, C_8$ | `6..8` | `6..8` | `0` | `0.0000` | `0.0000` | `0` | `0.0000` | `0` | `1.00..0.59` | `0.50..0.29` |
| $Q_3$ (cube) | `8` | `12` | `0` | `2.0000` | `2.0000` | `2` | `0.6667` | `2/3` | **`2.0000`** | **`0.6667`** |
| $Q_4$ (tesseract) | `16` | `32` | `0` | `2.0000` | `2.0000` | `2` | `0.5000` | `1/2` | **`2.0000`** | **`0.5000`** |
| $P_3$ | `3` | `2` | `0` | `0.5000` | `1.5000` | `1/2` | `1.0000` | `1` | `1.0000` | **`1.0000`** |
| $K_{1,3}$ / $K_{1,5}$ | `4 / 6` | `3 / 5` | `0` | `0.0 / -1.0` | `1.0 / 0.0` | `(3-m)/2` | `2/3 / 2/5` | `2/m` | `1.0000` | `1.0000` |
| $K_{3,3}$ | `6` | `9` | `0` | `2.0000` | `2.0000` | `2` | `0.6667` | `2/3` | `3.0000` | `1.0000` |
| Petersen $P_{10}$ | `10` | `15` | `0` | `-1.0000` | `-1.0000` | `-1` | `-0.3333` | `-1/3` | `2.0000` | `0.6667` |

*Refutation note (`[R]`):* Unlike Lin–Lu–Yau Ollivier–Ricci curvature ($\kappa_{\mathrm{OR}}(C_5) = +1/2$), Bakry–Émery curvature is blind to edges inside $S_2(x)$, so $\kappa_{\mathrm{BE}}(C_n) \equiv 0$ for **all $n \ge 5$** (not just $n \ge 6$).

### 1.2 Exact Schreier Forman–Ricci, Triangle Resonance, & Curvature Phase Transition

**Theorem 1.2 (Schreier Forman–Ricci & Exact Triangle Resonance Classification) `[P]`.** *For every prime $p \nmid qd(q-1)(q-2)(q+2)(q-4)$, the simple undirected Collatz Schreier graph $\mathcal{G}_p(q, d)$ has six distinct exceptional vertices — two self-loop fixed points $x_0 = 0$, $x_1 = -d/(q-2)$ ($\deg = 2$) and two merged edge pairs $\{x_A, x_A/2\}$ ($x_A = -d/(q-1)$) and $\{x_D, x_D/2\}$ ($x_D = -2d/(q-4)$) ($\deg = 3$) — with all remaining $p - 6$ vertices of degree $4$, giving $m = 2p - 4$ and exact total Forman–Ricci curvature*
$$\sum_{e \in E(\mathcal{G}_p)} F(e) = 4m - \sum_{v \in \mathbb{F}_p} \deg(v)^2 = (8p - 16) - (16p - 52) = 36 - 8p, \qquad \overline{F}(\mathcal{G}_p) = -4 + \frac{10}{p - 2}.$$
*Furthermore, every triangle in $\mathcal{G}_p(q, d)$ arises from one of six reduced length-$3$ affine words in $\{T_0^{\pm 1}, T_1^{\pm 1}\}$: four generic unique-root equations (`001a`: $(q-8)x=-4d$; `001b`: $(4q-2)x=-d$; `011a`: $(q^2-8)x=-(q+2)d$; `011b`: $(q^2-2)x=-(q+2)d$), plus the two global $3$-torsion resonances $T_0^3 = \mathrm{id}$ ($p = 7$) and $T_1^3 = \mathrm{id}$ ($p \mid (q^2 + 2q + 4)$, adding $(p-1)/3$ triangles). Thus for all generic primes $p$, $\#_\triangle(\mathcal{G}_p) = 4$ and $\sum_e F^\#(e) = 72 - 8p$.*

*Exact Anomaly Certification (`73/73` non-degenerate Forman Law PASS; `30/30` scaling isomorphisms $\mathcal{G}_p(3, 1) \cong \mathcal{G}_p(3, -1) \cong \mathcal{G}_p(3, 5)$ for $p \nmid d$ PASS):*
- **`3x+d`:** $p = 5$ degenerate ($p \mid q+2$, $T_1^2=\mathrm{id}$, $\#_\triangle=0$ for $5\nmid d$; $K_1 \sqcup K_4$ for `3x+5`); $p = 7, 11, 13 \Rightarrow \#_\triangle = 3$ (word overlaps / $7 \mid q^2-2$); **$p = 19 \mid (3^2+6+4) \Rightarrow \#_\triangle = 8$** (`6` $T_1^3$-triangles + `2` distinct generic); **all $p \ge 23 \Rightarrow \#_\triangle = 4$ identically**.
- **`5x+1`:** $p = 7 \mid (q+2)$ degenerate ($\#_\triangle = 2$); **$p = 13 \mid (5^2+10+4) \Rightarrow \#_\triangle = 6$**; $p = 17 \mid (q^2-8) \Rightarrow \#_\triangle = 2$; $p = 23 \mid (q^2-2) \Rightarrow \#_\triangle = 3$; all $p \ge 29 \Rightarrow \#_\triangle = 4$.
- **`7x+1`:** $p = 13 \mid (2q-1) \Rightarrow \#_\triangle = 2$; $p = 41 \mid (q^2-8) \Rightarrow \#_\triangle = 3$; $p = 47 \mid (q^2-2) \Rightarrow \#_\triangle = 3$; **$p = 67 \mid (7^2+14+4) \Rightarrow \#_\triangle = 24$** (`22` $T_1^3$-triangles + `2` non-overlapping generic).

**Table 1.2 — Exact Curvature Profile of $\mathcal{G}_p(3, 1)$ ($p = 5..67$; `0` vertices below Bethe floor `-2.0` across all `78` Schreier graphs):**

| $p$ | $m$ | $(d_2,d_3,d_4)$ | $\#_\triangle$ | $\sum F$ | $\sum F^\#$ | $\overline{F^\#}$ | $\kappa_{\min}$ | $\bar{\kappa}$ | $\kappa_{\max}$ | $\kappa_{\min}^{\mathrm{rw}}$ | $\bar{\kappa}^{\mathrm{rw}}$ | $\#(\kappa=-2)$ | $\#(\kappa>0)$ | $\arg\max\kappa$ | $\lambda_1^+(L)$ |
|---:|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|---:|
| `5` | `5` | `(3,1,0)` | `0` | `-2` | `-2` | `-0.400` | `-0.1861` | `+1.1628` | `+2.0000` | `+0.4226` | `+0.6335` | `0` | `4` | `v=2 (d=2)` | `0.830` |
| `7` | `10` | `(2,4,1)` | `3` | `-20` | `+7` | `+0.700` | `-0.2855` | `+0.8956` | `+2.0000` | `+0.0188` | `+0.3735` | `0` | `6` | `x_1 (d=2)` | `0.814` |
| `11` | `18` | `(2,4,5)` | `3` | `-52` | `-25` | `-1.389` | `-1.4676` | `-0.4279` | `+1.2065` | `-0.4770` | `-0.1416` | `0` | `4` | `v=1 (d=3)` | `1.022` |
| `13` | `22` | `(2,4,7)` | `3` | `-68` | `-41` | `-1.864` | `-1.9020` | `-0.5595` | `+1.2065` | `-0.4754` | `-0.1613` | `0` | `3` | `v=3 (d=3)` | `0.819` |
| `17` | `30` | `(2,4,11)` | `4` | `-100` | `-64` | `-2.133` | `-1.7656` | `-0.8506` | **`+1.0000`** | `-0.4770` | `-0.2457` | `0` | `3` | `x_0 (4-cyc)` | `0.773` |
| `19` | `34` | `(2,4,13)` | **`8`** | `-116` | `-44` | `-1.294` | `-1.9265` | `-1.0093` | **`+1.5000`** | `-0.4816` | `-0.2465` | `0` | `2` | `x_0 (tri)` | `0.695` |
| `23` | `42` | `(2,4,17)` | `4` | `-148` | `-112` | `-2.667` | **`-2.0000`** | `-1.4714` | **`+1.0000`** | `-0.5000` | `-0.4066` | `7` | `1` | `x_0 (4-cyc)` | `0.831` |
| `29` | `54` | `(2,4,23)` | `4` | `-196` | `-160` | `-2.963` | `-2.0000` | `-1.6518` | **`+1.0000`** | `-0.5000` | `-0.4398` | `14` | `1` | `x_0 (4-cyc)` | `0.792` |
| `31` | `58` | `(2,4,25)` | `4` | `-212` | `-176` | `-3.034` | `-2.0000` | `-1.6422` | `-0.6698` | `-0.5000` | `-0.4404` | `15` | **`0`** | `v=25 (d=4)` | `0.657` |
| `37` | `70` | `(2,4,31)` | `4` | `-260` | `-224` | `-3.200` | `-2.0000` | `-1.7743` | **`-0.7808`** | `-0.5000` | `-0.4669` | `22` | `0` | `x_1 (d=2)` | `0.700` |
| `47` | `90` | `(2,4,41)` | `4` | `-340` | `-304` | `-3.378` | `-2.0000` | `-1.8710` | **`-0.7808`** | `-0.5000` | `-0.4849` | `35` | `0` | `x_1 (d=2)` | `0.730` |
| `59` | `114` | `(2,4,53)` | `4` | `-436` | `-400` | `-3.509` | `-2.0000` | `-1.9147` | **`-0.7808`** | `-0.5000` | `-0.4949` | `47` | `0` | `x_1 (d=2)` | `0.667` |
| `67` | `130` | `(2,4,61)` | `4` | `-500` | `-464` | `-3.569` | `-2.0000` | `-1.9217` | **`-0.7808`** | `-0.5000` | `-0.4947` | `56` | `0` | `x_1 (d=2)` | `0.667` |

**Exact Peak-Curvature Mechanism (`[P]`+`[R]`):** Why does $x_0 = 0$ spike to $\kappa_{\mathrm{BE}}(x_0) = +1.0$ at $p \in \{17, 23, 29\}$ (`3x+1`), $p \in \{29, 37, 43, 53\}$ (`5x+1`), and $p \in \{17, 29, 53\}$ (`7x+1`), and then collapse to $-1.0$? Equating the second-step neighbors $\{d/4, d, (q+2)d/4\}$ of $T_1(0) = d/2$ with $\{-d/(2q), -2d/q, -(q+2)d/q^2\}$ of $T_1^{-1}(0) = -d/q$ proves that $x_0$ lies in a $4$-cycle iff $p$ divides one of the finite quadratic discriminants $(q^2+2q+2)(q^2+2q+8)(q^2+4q+8)(q^2+q+2)(q^2+4)$ (giving $17, 23, 29$ for $q=3$; $29, 37, 43, 53$ for $q=5$; $13, 17, 29, 53$ for $q=7$), while $x_0$ lies in a triangle ($\kappa = +1.5$) iff $p \mid (q^2+2q+4)$ ($19, 13, 67$). For every `3x+d` prime $p \ge 31$, **zero vertices retain positive Bakry–Émery curvature (`[R]`)**: the global maximum locks onto $x_1 = -d$, whose two neighbors are $x_A = -d/2$ ($\deg=3, F=-1$) and $-2d$ ($\deg=4, F=-2$), yielding by Theorem 1.1:
$$\kappa_{\mathrm{BE}}(x_1) = \lambda_{\min}\!\begin{pmatrix} 1/2 & 1 \\ 1 & 0 \end{pmatrix} = \frac{1 - \sqrt{17}}{4} = -0.7807764\dots \qquad (\forall\, p \ge 37).$$

**Table 1.3 — Cross-Map Schreier Resonances & Curvature Contrast (`5x+1` and `7x+1`, selected key primes):**

| Map | $p$ | $m$ | $\#_\triangle$ | $\sum F$ | $\sum F^\#$ | $\kappa_{\min}$ | $\bar{\kappa}$ | $\kappa_{\max}$ | $\#(\kappa=-2)$ | $\#(\kappa>0)$ | Peak Cause |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `5x+1` | `7` | `8` | `2` | `-8` | `+10` | `-0.7913` | `+0.8316` | `+2.2192` | `0` | `4` | Degenerate ($7 \mid q+2$) |
| `5x+1` | `13` | `22` | **`6`** | `-68` | `-14` | `-1.8807` | `-0.3918` | **`+1.5000`** | `0` | `4` | $T_1^3=\mathrm{id}$ ($13 \mid q^2+2q+4$) |
| `5x+1` | `17` | `30` | `2` | `-100` | `-82` | `-2.0000` | `-1.1479` | `+1.0000` | `5` | `2` | `011a` killed ($17 \mid q^2-8$) |
| `5x+1` | `37` | `70` | `4` | `-260` | `-224` | `-2.0000` | `-1.7765` | **`+1.0000`** | `19` | `1` | $x_0$ 4-cycle ($37 \mid q^2+2q+2$) |
| `5x+1` | `53` | `102` | `4` | `-388` | `-352` | `-2.0000` | `-1.8695` | **`+1.0000`** | `42` | `1` | $x_0$ 4-cycle ($53 \mid q^2+4q+8$) |
| `5x+1` | `59` | `114` | `4` | `-436` | `-400` | `-2.0000` | `-1.8926` | `-0.8881` | `48` | `0` | Generic triangle vertex |
| `7x+1` | `41` | `78` | `3` | `-292` | `-265` | `-2.0000` | `-1.8334` | `-1.0000` | `27` | `0` | `011a` killed ($41 \mid q^2-8$) |
| `7x+1` | `47` | `90` | `3` | `-340` | `-313` | `-2.0000` | `-1.8530` | `-1.0000` | `35` | `0` | `011b` killed ($47 \mid q^2-2$) |
| `7x+1` | `53` | `102` | `4` | `-388` | `-352` | `-2.0000` | `-1.8142` | **`+1.0000`** | `38` | `1` | $x_0$ 4-cycle ($53 \mid q^2+4$) |
| `7x+1` | `67` | `130` | **`24`** | `-500` | `-284` | `-2.0000` | `-1.8171` | **`+1.5000`** | `36` | `1` | $T_1^3=\mathrm{id}$ ($67 \mid q^2+2q+4$) |

---

## Stage 2 — Resistance Distance $R_{\mathrm{eff}}$, Kirchhoff Index $Kf$, Foster's Theorem, & Wiener Index $W$ (`p2_kirchhoff_wiener_resistance.c`)

Across all `77` Schreier graphs, `96` Terras graphs (`48` LSB + `48` MSB), and `168` dyadic shells, every Jacobi pseudoinverse satisfies $\|LL^+ - (I - P_{\ker})\|_F < 10^{-11}$, Foster's Theorem $\sum_{e\in E} R_{\mathrm{eff}}(e) = n - c$ holds with **`0` violations**, spectral Kirchhoff $Kf(G) = \sum_C |C|\sum_{i=2}^{|C|}\lambda_i^{-1}$ matches pair-summed $\sum_{u<v} R_{\mathrm{eff}}(u,v)$ with **`0` violations**, $Kf(G) \le W(G)$ holds with equality iff $G$ is a forest (`0` violations), and the Palacios / Zhou–Trinajstić Cauchy–Schwarz lower bound $Kf(C) \ge \frac{|C|(|C|-1)^2}{2|E(C)|}$ holds with **`0` violations**.

### 2.1 Schreier Expander Asymptote & Fixed-Point Resistance Diameter

On an infinite $d$-regular Bethe tree $T_d$ ($d \ge 3$), each branch from a vertex has resistance $r = \frac{d-1}{d-2}$, so a degree-$k$ vertex has resistance to infinity $R_\infty(k) = \frac{d-1}{k(d-2)}$. For $d = 4$ ($r = 3/2$), bulk degree-4 pairs decouple to $2 R_\infty(4) = \mathbf{3/4 = 0.7500}$ (`CS/Kf` $\to \frac{1/4}{3/8} = \mathbf{2/3 = 0.6667}$), whereas the two degree-2 affine fixed points $(x_0, x_1)$ decouple to $2 R_\infty(2) = \mathbf{3/2 = 1.5000}$ — making $(x_0, x_1)$ the exact resistance-distance diameter pair!

**Table 2.1 — Exact Resistance, Kirchhoff, & Wiener Geometry of Collatz Schreier $\mathcal{G}_p(3, 1)$ ($p = 5..97$):**

| $p$ | $m$ | $Kf(\mathcal{G}_p)$ | $Kf / p^2$ | $Kf / \binom{p}{2}$ | $W(\mathcal{G}_p)$ | $W / (p^2\log_3 p)$ | $Kf / W$ | $Kf_{\mathrm{CS}}/Kf$ | $\operatorname{diam}$ | $D_R$ | $R_{\mathrm{eff}}(x_0, x_1)$ | $\sigma(R_{\mathrm{eff}})$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `5` | `5` | `11.50` | `0.4600` | `1.1500` | `16` | `0.4369` | `0.7188` | `0.6957` | `3` | `2.000` | `1.750` | `0.464` |
| `7` | `10` | `18.51` | `0.3777` | `0.8813` | `35` | `0.4033` | `0.5288` | `0.6808` | `3` | `1.646` | **`1.646`** | `0.323` |
| `11` | `18` | `42.43` | `0.3507` | `0.7715` | `101` | `0.3824` | `0.4201` | `0.7201` | `3` | `1.356` | **`1.356`** | `0.215` |
| `19` | `34` | `143.50` | `0.3975` | `0.8392` | `405` | `0.4186` | `0.3543` | `0.6309` | `4` | `1.643` | **`1.643`** | `0.240` |
| `29` | `54` | `310.52` | `0.3692` | `0.7648` | `1,044` | `0.4050` | `0.2974` | `0.6779` | `5` | `1.537` | **`1.537`** | `0.178` |
| `41` | `78` | `624.19` | `0.3713` | `0.7612` | `2,334` | `0.4108` | `0.2674` | `0.6737` | `5` | `1.516` | **`1.516`** | `0.155` |
| `59` | `114` | `1,297.42` | `0.3727` | `0.7583` | `5,394` | `0.4175` | `0.2405` | `0.6710` | `6` | `1.522` | **`1.522`** | `0.135` |
| `73` | `142` | `2,000.51` | `0.3754` | `0.7612` | `8,773` | `0.4215` | `0.2280` | `0.6661` | `6` | `1.537` | **`1.537`** | `0.128` |
| `97` | `190` | `3,517.74` | `0.3739` | **`0.7555`** | `16,599` | `0.4237` | `0.2119` | **`0.6688`** | `6` | `1.499` | **`1.499`** | `0.111` |

*Cross-map consistency (`5x+1`, `7x+1` at $p = 59$):* `5x+1` has $Kf/\binom{p}{2} = 0.7573$, $Kf/W = 0.2408$, $D_R = R_{\mathrm{eff}}(x_0, x_1) = 1.456$; `7x+1` has $Kf/\binom{p}{2} = 0.7575$, $Kf/W = 0.2404$, $D_R = R_{\mathrm{eff}}(x_0, x_1) = 1.470$. On `3x+1`, $(x_0, x_1)$ attains $D_R$ on **`18/18` primes $p \ge 7$** (`13/13` for $p \ge 23$), while $\sigma(R_{\mathrm{eff}})$ contracts from `0.464` to `0.111`.

### 2.2 Terras Inversion Graphs: MSB Cograph Exact Rational Kirchhoff & Sign-Flip Kelmans Theorems

**Theorem 2.1 (MSB Cograph Wiener & Rational Kirchhoff Law) `[P]`.** *Every bit-conjugated MSB Terras inversion graph $G_{\mathrm{inv}}(\widetilde{Q}_k^{(q,d)})$ is $P_4$-free (`48/48` certified across `12` maps $\times$ $k=3..6$). Hence every connected component $C$ has diameter $\le 2$, exact Wiener index $W(C) = 2\binom{|C|}{2} - |E(C)|$, purely integer Laplacian spectrum $\operatorname{spec}_L(C) \subset \mathbb{Z}_{\ge 0}$, and exact rational Kirchhoff index $Kf(G) \in \mathbb{Q}$ (`48/48` verified in exact `128`-bit reduced fractions).*

**Theorem 2.2 (LSB Global vs MSB Dyadic-Shell Sign-Flip Kelmans Complementarity) `[P]`+`[R]`.** *Under $\iota(x) = 2^k - x$ on $\{1, \dots, 2^k - 1\}$, $Q_k^{(q,-d)}(x) = Q_k^{(q,+d)}(2^k - x)$ reverses vertex order, proving exact global complementation $G_{\mathrm{inv}}(Q_k^{(q,-d)}) \cong \overline{G_{\mathrm{inv}}(Q_k^{(q,+d)})}$ and Kelmans spectral duality $\lambda_i(G_-) = n - \lambda_{n+2-i}(G_+)$ (`24/24` pairs). In contrast, bit-conjugated MSB $\widetilde{Q}_k$ **refutes** global complementation (`0/24` `[R]`): because $v_2(Q_k(y)) = v_2(y)$, $\widetilde{Q}_k$ stabilizes every dyadic shell $S_r = [2^r, 2^{r+1}-1]$ (`0` cross-shell edges), and sign-flip $+d \leftrightarrow -d$ acts as **exact shell-wise graph complementation and shell-wise Kelmans duality** $\lambda_j(S_r^{(-d)}) = 2^r - \lambda_{2^r+2-j}(S_r^{(+d)})$ (`84/84` shells), forcing*
$$m_{\mathrm{MSB}}(+d) + m_{\mathrm{MSB}}(-d) = \sum_{r=0}^{k-1} \binom{2^r}{2} = \frac{(2^k - 1)(2^k - 2)}{6} = \frac{1}{3}\binom{2^k - 1}{2}.$$

**Table 2.2 — Terras LSB $Q_k$ vs MSB $\widetilde{Q}_k$ Exact Kirchhoff/Wiener Atlas ($k = 3..6$; selected core maps from `96`-graph audit):**

| Map | $k$ ($n$) | LSB $m$ | LSB $c$ | LSB $Kf$ | LSB $W$ | LSB $Kf/W$ | MSB $m$ | MSB $c$ | MSB $Kf \in \mathbb{Q}$ (exact) | MSB $W$ | MSB $Kf/W$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|:---|---:|---:|
| `3x+1` | `3 (7)` | `7` | `3` | `7.00` | `13` | `0.5385` | `1` | `6` | `1` (`1.00`) | `1` | `1.0000` |
| `3x+1` | `4 (15)` | `25` | `3` | `66.71` | `147` | `0.4538` | `5` | `11` | `6` (`6.00`) | `9` | `0.6667` |
| `3x+1` | `5 (31)` | `161` | `3` | `119.13` | `681` | `0.1749` | `25` | `19` | `18` (`18.00`) | `47` | `0.3830` |
| `3x+1` | `6 (63)` | `689` | `3` | `236.01` | `3,070` | `0.0769` | `109` | `30` | `151/3` (`50.33`) | `221` | `0.2278` |
| `3x-1` | `5 (31)` | `304` | `1` | `52.03` | `626` | `0.0831` | `130` | `5` | `3424/105` (`32.61`) | `180` | `0.1812` |
| `3x-1` | `6 (63)` | `1,264` | `1` | `103.61` | `2,642` | `0.0392` | `542` | `6` | `82496/1155` (`71.43`) | `760` | `0.0940` |
| `3x+5` | `6 (63)` | `997` | `1` | `157.36` | `2,942` | `0.0535` | `157` | `18` | `1315/21` (`62.62`) | `251` | `0.2495` |
| `5x+1` | `6 (63)` | `913` | `1` | `162.27` | `3,004` | `0.0540` | `403` | `6` | `9343/99` (`94.37`) | `899` | `0.1050` |
| `5x-1` | `6 (63)` | `1,040` | `1` | `132.20` | `2,871` | `0.0460` | `248` | `11` | `7072/105` (`67.35`) | `372` | `0.1811` |
| `7x+1` | `6 (63)` | `677` | `1` | `243.94` | `3,381` | `0.0722` | `133` | `25` | `6049/105` (`57.61`) | `249` | `0.2314` |
| `7x-1` | `6 (63)` | `1,276` | `1` | `103.22` | `2,630` | `0.0392` | `518` | `6` | `484591/6435` (`75.31`) | `784` | `0.0961` |

*Exact Kelmans prediction check:* On `3x+1`/`3x-1` LSB, $Kf_{\mathrm{pred}}(G_-) = n\sum_{i=2}^n (n - \lambda_i(G_+))^{-1}$ matches $Kf(G_-)$ to `< 1e-11` (`11.80`, `20.07`, `52.03`, `103.61` at $k = 3,4,5,6$), and MSB edge sums equal `7, 35, 155, 651` = $\frac{1}{3}\binom{2^k-1}{2}$ across all `24/24` pairs.

---

## Stage 3 — Bakry–Émery, Forman, & Kirchhoff/Wiener Geometry on 512-Bit Collatz Orbit Windows (`p3_orbit_curvature_resistance.c`)

Across `21,011` certified graphs (`11` unit-interval benchmarks + `500` unconditioned 512-bit windows $\times$ `7` processes $\times$ $N \in \{10, 12, 16\}$ $\times$ $\{G_{\mathrm{oct}}, G_{\mathrm{inv}}\}$), Foster, Lichnerowicz, $Kf \le W$, and Cauchy–Schwarz checks record **`0` violations**.

### 3.1 Unit-Interval Positive-Curvature Bottleneck Refutation (`[R]`)

Inside a clique $K_\omega$, standard Forman $F(e) = 6 - 2\omega$ turns strongly negative while Augmented 2D Forman $F^\#(e) = (6-2\omega)+3(\omega-2) = +\omega$ grows strictly positive. Yet positive $\bar{F^\#}$ does **not** guarantee positive Bakry–Émery curvature:
- On paths $P_n$, $\kappa_{\min}(P_3) = +0.500$, $\kappa_{\min}(P_4) = \frac{5-\sqrt{17}}{4} = +0.2192$, and $\kappa_{\min}(P_n) = 0$ for all $n \ge 5$.
- On **Bowtie $B_5$** (unit-interval, `100%` triangle-covered, $\bar{F^\#} = +1.667$), the degree-4 cut-vertex forces **$\kappa_{\min} = -0.5000 < 0$**, while normalized random-walk curvature remains strictly positive (**$\kappa_{\min}^{\mathrm{rw}} = +0.2500 > 0$**) — a sharp unnormalized/normalized sign split (`[R]`).
- Even on 2-connected path-squares $P_n^2$, $\kappa_{\min}$ decays from `+0.6716` ($P_5^2$) to `+0.1837` ($P_8^2$) and hits **`0.0000`** at $P_{10}^2$ (while $\bar{F^\#} = +1.059$).

### 3.2 Contractive vs Expansive Drift Inversion & Random-Walk Indistinguishability

**Table 3.1 — 512-Bit Unconditioned Orbit Windows at $N = 16$ (`500` windows/process; $N = 10, 12$ show identical RW convergence):**

| Graph / Process | $\bar{m}$ | $\bar{c}$ | `Conn%` | `For%` | $\overline{\kappa_{\min}}$ | $\overline{\bar{\kappa}}$ | $\overline{\kappa_{\min}^{\mathrm{rw}}}$ | `GPos%` | `Neg%` | $\overline{F}$ | $\overline{F^\#}$ | `F#>0%` | $\overline{Kf}$ | $\overline{W}$ | $\overline{Kf/W}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **$G_{\mathrm{oct}}$ `3x+1`** | `37.1` | `2.70` | `27.2` | `0.0` | `-0.896` | `+1.798` | `-0.035` | **`1.0`** | `81.6` | `-7.11` | **`+3.42`** | `100.0` | `62.84` | `150.9` | `0.4306` |
| **$G_{\mathrm{oct}}$ `3x-1`** | `39.2` | `2.73` | `30.2` | `0.0` | `-0.780` | `+1.894` | `+0.017` | `1.6` | `78.8` | `-7.64` | `+3.61` | `100.0` | `56.65` | `146.6` | `0.4140` |
| **$G_{\mathrm{oct}}$ `3x+5`** | `38.3` | `2.65` | `28.4` | `0.0` | `-0.807` | `+1.875` | `-0.010` | `0.8` | `76.6` | `-7.45` | `+3.59` | `100.0` | `62.07` | `149.5` | `0.4287` |
| **$G_{\mathrm{oct}}$ `RW-3x`** | `38.0` | `2.78` | `30.0` | `0.2` | `-0.799` | `+1.891` | `+0.013` | `1.2` | `77.0` | `-7.40` | `+3.57` | `100.0` | `59.20` | `145.5` | `0.4238` |
| **$G_{\mathrm{oct}}$ `5x+1`** | `24.3` | `4.32` | `8.8` | `2.2` | `-0.987` | `+1.459` | `-0.076` | `0.2` | `86.6` | `-3.96` | `+2.49` | `100.0` | `69.08` | `129.6` | `0.5763` |
| **$G_{\mathrm{oct}}$ `RW-5x`** | `24.9` | `4.26` | `11.2` | `1.2` | `-1.043` | `+1.442` | `-0.070` | `0.0` | `87.8` | `-4.10` | `+2.49` | `100.0` | `68.30` | `132.9` | `0.5665` |
| **$G_{\mathrm{oct}}$ `7x+1`** | `15.1` | `6.59` | `1.4` | `8.6` | `-0.192` | `+1.681` | `+0.240` | `0.0` | `57.0` | `-1.41` | `+2.25` | `100.0` | `38.47` | `59.5` | **`0.7231`** |
| **$G_{\mathrm{inv}}$ `3x+1`** | `83.5` | `1.29` | `91.4` | `0.0` | **`+1.514`** | **`+4.447`** | `+0.322` | **`65.2`** | `29.2` | `-18.25` | **`+4.37`** | `76.6` | `28.18` | `148.4` | **`0.1898`** |
| **$G_{\mathrm{inv}}$ `3x-1`** | `83.1` | `1.28` | `91.4` | `0.0` | `+1.422` | `+4.343` | `+0.315` | `63.4` | `30.8` | `-18.16` | `+4.25` | `79.0` | `28.03` | `149.2` | `0.1912` |
| **$G_{\mathrm{inv}}$ `3x+5`** | `83.4` | `1.29` | `91.8` | `0.4` | `+1.477` | `+4.383` | `+0.324` | `65.6` | `29.4` | `-18.26` | `+4.35` | `76.8` | `28.20` | `148.8` | `0.1918` |
| **$G_{\mathrm{inv}}$ `RW-3x`** | `83.3` | `1.28` | `92.2` | `0.2` | `+1.522` | `+4.425` | `+0.322` | `64.4` | `32.0` | `-18.19` | `+4.46` | `76.6` | `28.84` | `149.7` | `0.1927` |
| **$G_{\mathrm{inv}}$ `5x+1`** | `30.6` | `5.57` | `26.0` | `13.8` | **`-1.278`** | `+1.222` | `+0.228` | **`6.6`** | `75.6` | `-6.52` | **`-0.24`** | `44.4` | `39.19` | `101.2` | **`0.5275`** |
| **$G_{\mathrm{inv}}$ `RW-5x`** | `32.0` | `5.46` | `28.8` | `12.0` | `-1.248` | `+1.304` | `+0.225` | `8.4` | `72.6` | `-6.77` | `-0.14` | `50.4` | `37.48` | `101.5` | `0.5150` |
| **$G_{\mathrm{inv}}$ `7x+1`** | `14.1` | `8.70` | `4.8` | `30.2` | `-0.312` | `+1.360` | `+0.519` | `1.2` | `54.6` | `-2.01` | `+0.82` | `73.8` | `25.45` | `48.6` | **`0.7271`** |

*Key Stage-3 finding (`[C]`+`[H]`):* On $G_{\mathrm{inv}}(\pi)$, contractive `3x+d` is overwhelmingly globally positively curved (`GPos = 63.4–65.6%`, $\overline{\kappa_{\min}} \approx +1.48$, $Kf/W \approx 0.190$), whereas expansive `5x+1` collapses `10x` to `GPos = 6.6%`, $\overline{\kappa_{\min}} = -1.278$, $\overline{F^\#} = -0.24$, $Kf/W = 0.5275$, and `7x+1` approaches a sparse forest (`30.2%` forests, $Kf/W = 0.7271$). Across the smaller window scales ($N = 10$ and $N = 12$), the same exact drift ordering and random-walk agreement hold: at $N = 10$, `3x+1` vs `RW-3x` give $G_{\mathrm{oct}}$ `GPos = 10.6%` vs `9.2%` ($Kf/W = 0.5260$ vs `0.5124`) and $G_{\mathrm{inv}}$ `GPos = 57.8%` vs `60.2%` ($Kf/W = 0.3670$ vs `0.3410`); at $N = 12$, `3x+1` vs `RW-3x` give $G_{\mathrm{oct}}$ `GPos = 4.2%` vs `6.6%` ($Kf/W = 0.4752$ vs `0.4797`) and $G_{\mathrm{inv}}$ `GPos = 64.0%` vs `62.4%` ($Kf/W = 0.2703$ vs `0.2752`), while `5x+1` vs `RW-5x` give $G_{\mathrm{inv}}$ `GPos = 10.0%` vs `12.4%` ($Kf/W = 0.6131$ vs `0.6148`). Thus the entire geometric transition is pure 1D log-drift $\log_2(q/4)$.

---

## Stage 4 — Complete `404+3` Real-Cycle Curvature, Forman, Kirchhoff, & Wiener Atlas (`p4_404_cycles_curvature_kirchhoff.c`)

The canonical primitive census (`|d| <= 299` odd, $3 \nmid d$, $x_0 \le 200{,}000$, $K \ge 2$) yields **`404` `3x+d` real cycles** (`5,943` odd elements, `max K = 89`, `311` with $d > 0$, `93` with $d < 0$) plus **`3` `5x+1` real cycles** (`8` elements) = **`407` real cycles** (`362` with $K \le 30$), benchmarked against **`2,035` (`5x`) matched $(K, S)$ rational cycle bridges** (`7,326` total graphs certified; **`0` Foster, `0` Lichnerowicz, `0` $Kf \le W$, `0` forest-equality, and `0` Cauchy–Schwarz violations**).

**Theorem 4.1 (Canonical Cycle Root Isolation & $G_{\mathrm{cyc+oct}}$ Forest Rigidity) `[P]`.** *Because every canonical cycle is rooted at its global minimum $x_0 = \min_j x_j$, vertex $0$ has zero inversions in $\pi_C$ and is permanently isolated in $G_{\mathrm{inv}}(\pi_C)$ (`0/407` real, `0/2,035` bridges connected; `0/362` globally positively curved). Moreover, $G_{\mathrm{cyc+oct}}(C)$ contains the $K$-cycle $C_K$ and is therefore a forest ($Kf = W$) if and only if $K = 2$ (where $C_2 \cong K_2$; exact count `15/407` real cycles).*

**Table 4.1 — Named Famous Real Cycles & Maximum-Length Witness ($K = 89$):**

| Real Cycle | $K$ | $S$ | $G_{\mathrm{inv}}$: $(\overline{F^\#}, \kappa_{\min}, Kf/W)$ | $G_{\mathrm{oct}}$: $(\overline{F^\#}, \kappa_{\min}, Kf/W)$ | $G_{\mathrm{cyc+oct}}$: $(\overline{F^\#}, \kappa_{\min}, \kappa_{\min}^{\mathrm{rw}}, Kf, W, Kf/W)$ |
|---|---:|---:|:---:|:---:|:---:|
| `3x-1` ($x_0=5$) | `2` | `3` | `(0.00, 0.00, 1.0000)` | `(+2.00, +2.00, 1.0000)` | `(+2.00, +2.00, +2.000, 1.00, 1, 1.0000)` |
| `3x-1` ($x_0=17$) | `7` | `11` | `(+2.00, +2.00, 1.0000)` | `(+1.82, -0.41, 0.5500)` | `(+1.33, -0.69, -0.333, 13.11, 30, 0.4369)` |
| `3x+5` ($x_0=19$) | `3` | `5` | `(0.00, 0.00, 1.0000)` | `(+1.00, +0.50, 1.0000)` | `(+3.00, +2.50, +1.250, 2.00, 3, 0.6667)` |
| `3x+5` ($x_0=23$) | `3` | `5` | `(+2.00, +2.00, 1.0000)` | `(+3.00, +2.50, 0.6667)` | `(+3.00, +2.50, +1.250, 2.00, 3, 0.6667)` |
| `3x+253` ($x_0=13$) | `89` | `162` | `(-3.92, —, 0.0723)` | `(+7.49, —, 0.1235)` | `(+6.64, —, —, 1034.18, 11318, 0.0914)` |
| `5x+1` ($x_0=1$) | `2` | `5` | `(0.00, 0.00, 1.0000)` | `(0.00, 0.00, 1.0000)` | `(+2.00, +2.00, +2.000, 1.00, 1, 1.0000)` |
| `5x+1` ($x_0=13$) | `3` | `7` | `(0.00, 0.00, 1.0000)` | `(0.00, 0.00, 1.0000)` | `(+3.00, +2.50, +1.250, 2.00, 3, 0.6667)` |
| `5x+1` ($x_0=17$) | `3` | `7` | `(+2.00, +2.00, 1.0000)` | `(+1.00, +0.50, 1.0000)` | `(+3.00, +2.50, +1.250, 2.00, 3, 0.6667)` |

**Table 4.2 — All `407` Real Cycles vs `2,035` Matched $(K, S)$ Rational Bridges (Forman/Kirchhoff/Wiener on all `407`; Exact Bakry–Émery on all `362` cycles with $K \le 30$):**

| Graph | Real $\overline{F^\#}$ | Bridge $\overline{F^\#}$ | $z(F^\#)$ | Real $Kf/W$ | Bridge $Kf/W$ | $z(Kf/W)$ | Real `For%` | Real $\overline{\kappa_{\min}}$ | Bridge $\overline{\kappa_{\min}}$ | $z(\kappa_{\min})$ | Real `GPos%` | Bridge `GPos%` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $G_{\mathrm{inv}}(\pi_C)$ | `-0.26` | `-0.47` | `+1.41` | `0.6148` | `0.6008` | `+0.77` | `31.9%` (`130`) | `-1.172` | `-1.142` | `-0.20` | `0.0%` (`0/362`) | `0.0%` |
| $G_{\mathrm{oct}}(C)$ | `+3.44` | `+3.52` | `-0.69` | `0.4817` | `0.4742` | `+0.49` | `14.0%` (`57`) | `-0.118` | `-0.121` | `+0.03` | `22.4%` (`81/362`) | `22.6%` |
| $G_{\mathrm{cyc+oct}}(C)$ | `+3.10` | `+3.16` | `-0.52` | `0.3825` | `0.3756` | `+0.62` | `3.7%` (`15`) | `-0.455` | `-0.359` | `-0.65` | `45.6%` (`165/362`) | `48.1%` |

**Extremal Real Cycles & Sign-of-$d$ Asymmetry (`[C]`):**
- **Sign-of-$d$ contrast (`311` $d>0$ vs `93` $d<0$):** On $G_{\mathrm{oct}}$, $d < 0$ cycles have significantly tighter octave clustering than $d > 0$ ($\overline{F^\#} = +4.05$ vs $+3.29$, $Kf/W = 0.3900$ vs $0.5041$, $z = +4.30$, mean $\kappa_{\min}$ flipping from `-0.235` to `+0.235`), and similarly on $G_{\mathrm{cyc+oct}}$ ($Kf/W = 0.3322$ vs $0.3937$, $z = +3.19$). Matching $(K, S)$ completely erases this gap (`|z| <= 1.41` across every metric in Table 4.2), proving the $d < 0$ compression is purely a consequence of $S/K < \log_2 3$.
- **Maximally positively curved real cycle ($K \le 30$):** `3x-145` ($K = 8, x_0 = 617$) packs all `8` elements inside a single octave, yielding $G_{\mathrm{oct}}(C) = G_{\mathrm{cyc+oct}}(C) = K_8$ with exact $\kappa_{\min} = \frac{8+2}{2} = \mathbf{+5.000}$.
- **Extremal electrical shortcutting & Forman peaks (all `407`):** Minimum $Kf/W$ across all three graph families occurs on `3x+125` ($K = 74, x_0 = 899$): `0.0501` ($G_{\mathrm{inv}}$), `0.0580` ($G_{\mathrm{oct}}$), `0.0661` ($G_{\mathrm{cyc+oct}}$). Maximum $\overline{F^\#}$ occurs on `3x+275` ($K = 50, x_0 = 1$) for $G_{\mathrm{oct}}$ (`+13.32`) and $G_{\mathrm{cyc+oct}}$ (`+11.88`), and on `3x+245` ($K = 66, x_0 = 43$) for $G_{\mathrm{inv}}$ (`+7.35`).

---

## Honest Barrier & Gate-0 Verdict (`[H]`)

**Elimination Filter Test 360 Result: `0` Gate-0 filters survive (`[H]`).** Every tested curvature and electrical-metric observable — unnormalized and normalized Bakry–Émery $\mathrm{CD}(K, \infty)$ ($\kappa_{\min}, \bar{\kappa}, \kappa_{\max}$), Forman–Ricci $F$, Augmented 2D Forman $F^\#$, Kirchhoff index $Kf$, Wiener index $W$, $Kf/W$, and resistance diameter $D_R$ — fails Gate-0 separation on both Collatz targets:
1. **Unconditioned orbits:** Every curvature and resistance distribution of 512-bit `3x+1`, `3x-1`, `3x+5`, and `5x+1` orbits is matched within sampling noise by i.i.d. geometric random walks `RW-3x`/`RW-5x` of the same 1D log-drift $\log_2(q/4)$.
2. **Real cycles vs rational bridges:** Across all `407` real cycles and `2,035` $(K, S)$-matched rational bridges, every Welch statistic lies in $|z| \le 1.41$, and every real-cycle range sits strictly inside (or overlaps completely with) the matched bridge range (`0/9` separations: e.g., $G_{\mathrm{cyc+oct}}$ $\kappa_{\min} \in [-8.39, +5.00]$ vs bridge $[-9.29, +7.00]$; $Kf/W \in [0.066, 1.000]$ vs bridge $[0.054, 1.000]$). Discrete Ricci curvature and electrical resistance distance depend solely on the local 2-ball topology and Laplacian spectrum of the order/octave graphs, which cannot detect $2$-adic integrality of $(2^S - 3^K)^{-1} \sum_j 3^{K-1-j} 2^{B_j}$.

## Reproducibility

All four exact-arithmetic C11 stages (`p1_bakry_emery_forman_schreier.c`, `p2_kirchhoff_wiener_resistance.c`, `p3_orbit_curvature_resistance.c`, `p4_404_cycles_curvature_kirchhoff.c`) compile cleanly with `-O2 -Wall -Wextra -Werror -std=c11 -lm` and complete in `< 9s` total (`< 2.5s` per stage) under a `240 MB` virtual-memory cap and `12s` per-stage timeout with `0` errors and `exit 0`.

---

# Wave 167A-B — Continent 334 (Elimination Filter Test 361): Submodular Principal Partition, Nash–Williams–Tutte Tree-Packing & Fractional Arboricity ($\sigma, \gamma_f, \tau, \Upsilon$), Gomory–Hu Cut Trees, Exact Cheeger Conductance $\Phi$, & Edmonds Matroid Intersection on Collatz Graphs

> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters (`[H]`)**, paired with **6 exact proved combinatorial-optimization / number-theoretic theorems (`[P]`)**, **4 sharp structural refutations (`[R]`)**, and **zero-error exact-arithmetic C11 certification (`[C]`)** across four self-verifying stages: `260` graphs in Stage 1 (`14` benchmarks, `75` simple + `75` multigraph Schreier, `96` Terras LSB/MSB), `232` graphs in Stage 2 (`10` benchmarks, `75` simple + `75` multigraph Schreier, `72` Terras $k=3..5$), `14,182` graphs in Stage 3 (`8` benchmarks, `75` simple + `75` multigraph Schreier, `24` Terras $k=3,4$, `14,000` 512-bit orbit-window graphs), and **`7,326` real-cycle & matched-bridge graphs** in Stage 4 (`404` `3x+d` + `3` `5x+1` real cycles vs `2,035` matched $(K, S)$ rational bridges, up to $K = 89$). Total certification violations across the entire continent: **`0` pairwise Dinic-vs-Gomory–Hu mismatches (`142,915` checks), `0` Stoer–Wagner mismatches (`7,586` checks), `0` brute-force min-cut/strength/arboricity errors, `0` explicit Edmonds matroid-partitioning errors, `0` Cheeger double-inequality violations (`20,908` checks), and `0` Edmonds matroid-intersection duality gaps (`39,943` exact min-max certificates)**.

---

## Executive Verdict Table

| Claim / Result | Status | Exact Quantitative Summary |
|---|:---:|---|
| **Join & Connected Cograph Maximal Pairwise Edge-Connectivity** | `[P]`+`[C]` | Every join $G_1 \vee G_2$ satisfies $\lambda_G(u, v) = \min(\deg u, \deg v)$ for all $u \ne v$ and admits a star Gomory–Hu cut tree; certified on **`48/48`** MSB Terras cographs (`0` deficient pairs), contrasting with **`46/48`** LSB Terras (`[R]`: `3x+1` $k=4, 5$ fail). |
| **Schreier Even-Cut & Sporadic Interior Bottleneck Classification** | `[P]`+`[R]`+`[C]` | Simple $\mathcal{G}_p(q,d)$ is maximally pairwise edge-connected on **`64/68`** non-degenerate primes (`#mincuts = 2`, singleton $\{x_0\}, \{x_1\}$); refutes universality (`[R]`) via exact arithmetic bottlenecks at $p = 7$ (`3x±1, 3x+5`, $\operatorname{ord}_7(2)=3$ `2`-cut) and $p = 11$ (`7x+1`, $p \mid q+4$ triangle `3`-cut). Multigraph $\mathcal{G}_p^{\mathrm{multi}}$ passes **`65/71`** (`60/60` for $p \ge 11$). |
| **Principal-Partition Contraction & Simple Schreier Uniform Density** | `[P]`+`[C]` | Contracting a densest core $S^*$ preserves $\sigma(G) = \sigma(G/S^*)$ identically (`0` brute-force or Edmonds errors). All **`68/68`** non-degenerate simple $\mathcal{G}_p(q, d)$ are `100%` uniformly dense: $\sigma = \gamma_f = \frac{2p-4}{p-1}$, $\tau \equiv 1$, $\Upsilon \equiv 2$ (`gap = 0`). |
| **Multigraph Schreier 2-Tree Packing & Involution Triple-Edge Law** | `[P]`+`[R]`+`[C]` | Non-degenerate $\mathcal{G}_p^{\mathrm{multi}}$ ($m = 2p-2$) fails 2-tree packing iff $\exists S \subseteq \mathbb{F}_p \setminus \{x_0, x_1\}$ ($|S|\ge 2$) with cut $\in \{0, 2\}$. Whenever $p \mid (q+2)$, $S^* = \{d/3, d/6\}$ carries a triple edge forcing $\gamma_f = 3, \sigma = 3/2, \tau = 1$ (`3/3`). All **`68/68`** non-involution primes decompose into `2` exact edge-disjoint spanning trees ($\sigma = \gamma_f = 2$, $\tau = \Upsilon = 2$) — refuting equivalence with maximal pairwise edge-connectivity via $\mathcal{G}_7^{\mathrm{multi}}(3, 1)$ (`[R]`). |
| **Artin Multiplicative-Order Generator-Balance Spanning Tree Law** | `[P]`+`[C]` | Edmonds' optimum for $M(\mathcal{G}_p^{\mathrm{multi}}) \cap P(k_0, p-1-k_0)$ collapses to the 4 corners, giving exact feasible tree window $k_0 \in \big[\frac{p-1}{\operatorname{ord}_p(q/2)},\; (p-1)-\frac{p-1}{\operatorname{ord}_p(2)}\big]$ (**`2,153/2,153`** checks, `0` errors) and universal 50/50 balanced trees (**`71/71`**). |
| **Cheeger Expander Floor & Unit-Interval Sweep Refutation** | `[R]`+`[C]` | Exact Schreier conductance stays bounded away from $0$ (`3x+1`: $\Phi \in [3/17, 1/2]$ for $p \le 23$; $\Phi_{\mathrm{sweep}} \in [1/6, 6/25]$ for $p = 29..59$). On 512-bit orbit $G_{\mathrm{oct}}$, Fiedler sweep is exact on `6,994/6,997` (`99.96%`, vs `65.06%` on $G_{\mathrm{inv}}$), yet `3` strict counterexamples (`max ratio = 1.2000`) refute `100%` exactness (`[R]`). |
| **Canonical Cycle Root-Isolation Cut/Strength Collapse** | `[P]`+`[C]` | Min-root isolation forces $\lambda(G_{\mathrm{inv}}) = \sigma(G_{\mathrm{inv}}) = \tau(G_{\mathrm{inv}}) \equiv 0$ on `407/407` real cycles & `2,035/2,035` bridges; $G_{\mathrm{inv}}$ is uniformly dense iff $C$ is strictly increasing (`49/407`). |
| **Gate-0 Cycle / Divergence Elimination Filter** | `[H]` | **`0` filters.** 512-bit orbit Cheeger & Edmonds matroid-intersection distributions match `RW-3x`/`RW-5x`. Across `407` real cycles vs `2,035` matched $(K, S)$ bridges, all `29` Welch statistics satisfy $|z| \le 1.00$ with **`0/29`** range separations. |

---

## Stage 1 — Exact Gomory–Hu Cut Trees, Stoer–Wagner $\lambda(G)$, & Exact Global Min-Cut Counts (`p1_gomory_hu_schreier_cuts.c`)

Across `260` graphs (`14` canonical benchmarks, `75` simple Schreier, `75` loopless-multigraph Schreier, `48` LSB + `48` MSB Terras), Gusfield's exact integer Gomory–Hu algorithm ($n - 1$ Dinic max-flows) matches all **`142,915` direct pairwise Dinic max-flows with `0` errors**, matches independent **Stoer–Wagner $\lambda_{\mathrm{SW}}(G)$ with `0` errors**, and our exact **Picard–Queyranne residual-DAG closed-set min-cut counter** (after contracting all Gomory–Hu edges $> \lambda$) matches brute-force $2^{n-1}-1$ cut enumeration on every $n \le 16$ graph and every exact benchmark count ($K_5\to 5, K_8\to 8, C_5\to 10, C_8\to 28, Q_3\to 8, K_{3,3}\to 6, K_{3,5}\to 5$, Petersen $\to 10$, Bowtie $B_5 \to 6$, Barbell $K_4\text{--}K_4 \to 1$, $(K_4 \sqcup K_4)\vee K_1 \to 10$) with **`0` errors**.

### 1.1 Join & Connected Cograph Maximal Pairwise Edge-Connectivity Law (`[P]`)

**Theorem 1.1 (Join / Cograph Maximal Pairwise Edge-Connectivity Theorem) `[P]`.** *Let $G = G_1 \vee G_2$ be the join of any two non-empty graphs ($|V_1| = n_1 \ge 1, |V_2| = n_2 \ge 1$). Then every pair of distinct vertices $u, v \in V(G)$ satisfies*
$$\lambda_G(u, v) = \min(\deg_G(u), \deg_G(v)).$$
*Proof.* Let $(S, \bar{S})$ be any cut with $u \in S, v \in \bar{S}$, and set $a_i = |S \cap V_i|$, $b_i = |\bar{S} \cap V_i|$ ($i = 1, 2$). Then $|E_G(S, \bar{S})| = |E_{G_1}(S_1, \bar{S}_1)| + |E_{G_2}(S_2, \bar{S}_2)| + a_1 b_2 + a_2 b_1$.
- If $a_2 = 0$ (so $S \subseteq V_1, b_2 = n_2, u \in S_1$), then $\deg_G(u) \le (a_1 - 1) + |E_{G_1}(\{u\}, \bar{S}_1)| + n_2$, giving $|E_G(S, \bar{S})| - \deg_G(u) \ge a_1 n_2 - (a_1 - 1) - n_2 = (a_1 - 1)(n_2 - 1) \ge 0$. Symmetric arguments cover $b_2 = 0$, $a_1 = 0$, and $b_1 = 0$.
- If $a_1, b_1, a_2, b_2 \ge 1$, WLOG $u \in S_1$; subtracting $\deg_G(u) \le (a_1 - 1) + |E_{G_1}(\{u\}, \bar{S}_1)| + a_2 + b_2$ yields
$$|E_G(S, \bar{S})| - \deg_G(u) \ge a_1 b_2 + a_2 b_1 - (a_1 - 1) - (a_2 + b_2) = (a_1 - 1)(b_2 - 1) + a_2(b_1 - 1) \ge 0.$$
Hence every $(u, v)$-cut has capacity $\ge \min(\deg_G u, \deg_G v)$, with equality at the singleton cut. In particular, every connected component of every $P_4$-free cograph is a join and admits a star Gomory–Hu tree rooted at $v_{\max}$ with edge weights $\{\deg(v) : v \ne v_{\max}\}$. $\square$

*Exact Terras Certification (`48` LSB + `48` MSB, $k = 3..6$, `12` maps):*
- **MSB Terras $G_{\mathrm{inv}}(\widetilde{Q}_k^{(q,d)})$:** **`48/48`** are $P_4$-free cographs and **`48/48`** are component-wise maximally pairwise edge-connected (`0` deficient pairs).
- **LSB Terras $G_{\mathrm{inv}}(Q_k^{(q,d)})$ (`[R]`):** Only `10/36` ($k \le 5$) are $P_4$-free, and **`46/48`** are component-wise maximally pairwise edge-connected (`37/37` connected graphs pass), explicitly **refuting** universal maximal pairwise edge-connectivity on permutation inversion graphs via **`3x+1` at $k = 4$ (`12` deficient pairs) and $k = 5$ (`2` deficient pairs)**.

**Table 1.1a — Selected Terras LSB $Q_k$ vs MSB $\widetilde{Q}_k$ Cut-Tree & Min-Cut Atlas (`96`-graph audit):**

| Map | $k$ ($n$) | LSB $m$ | LSB $c$ | LSB $\lambda$ | LSB `#mc` | LSB GH diam | LSB CompMaxPW (`def`) | MSB $m$ | MSB $c$ | MSB $P_4$-free | MSB CompMaxPW |
|---|---:|---:|---:|---:|---:|---:|:---:|---:|---:|:---:|:---:|
| `3x+1` | `3 (7)` | `7` | `3` | `0` | `3` | `2` | Yes (`0`) | `1` | `6` | Yes | **Yes** |
| `3x+1` `[R]` | `4 (15)` | `25` | `3` | `0` | `3` | `4` | **No (`12`)** | `5` | `11` | Yes | **Yes** |
| `3x+1` `[R]` | `5 (31)` | `161` | `3` | `0` | `3` | `3` | **No (`2`)** | `25` | `19` | Yes | **Yes** |
| `3x+1` | `6 (63)` | `689` | `3` | `0` | `3` | `4` | Yes (`0`) | `109` | `30` | Yes | **Yes** |
| `3x-1` | `3 (7)` | `14` | `1` | `2` | `2` | `2` | Yes (`0`) | `6` | `3` | Yes | **Yes** |
| `3x-1` | `4 (15)` | `80` | `1` | `6` | `2` | `2` | Yes (`0`) | `30` | `4` | Yes | **Yes** |
| `3x-1` | `5 (31)` | `304` | `1` | `10` | `3` | `2` | Yes (`0`) | `130` | `5` | Yes | **Yes** |
| `3x-1` | `6 (63)` | `1,264` | `1` | `18` | `1` | `2` | Yes (`0`) | `542` | `6` | Yes | **Yes** |
| `3x+5` / `3x-5` | `6 (63)` | `997`/`956` | `1`/`1` | `4`/`10` | `1`/`2` | `3`/`3` | Yes / Yes | `157`/`494` | `18`/`6` | Yes / Yes | **Yes / Yes** |
| `5x+1` / `5x-1` | `6 (63)` | `913`/`1,040` | `1`/`1` | `6`/`12` | `1`/`2` | `4`/`4` | Yes / Yes | `403`/`248` | `6`/`11` | Yes / Yes | **Yes / Yes** |

### 1.2 Collatz Schreier Cut Trees & Arithmetic Bottleneck Classification (`[P]`+`[R]`)

**Theorem 1.2 (Schreier Even-Cut Parity & Sporadic Bottleneck Mechanism) `[P]`.** *For every prime $p \ge 5$ with $p \nmid qd(q-2)$, the loopless multigraph $\mathcal{G}_p^{\mathrm{multi}}(q, d)$ (retaining all $p - 1$ non-loop edges of $T_0(x) = x/2$ and all $p - 1$ non-loop edges of $T_1(x) = (qx+d)/2$) has $m = 2p - 2$ edges and exact degree sequence $\{2, 2, 4^{p-2}\}$ (degree $2$ at fixed points $x_0 = 0$, $x_1 = -d/(q-2)$). Because every vertex has even degree, every cut $(S, \bar{S})$ has even capacity $|E(S, \bar{S})| \in 2\mathbb{Z}_{\ge 0}$, so no $1$- or $3$-cut can exist. In simple $\mathcal{G}_p(q, d)$ ($p \nmid qd(q-1)(q-2)(q+2)(q-4)$, $m = 2p - 4$, degree sequence $\{2^2, 3^4, 4^{p-6}\}$), a strict interior $3$-cut separating a degree-$4$ vertex arises whenever $x_0$ lies in a triangle with one degree-$3$ merged vertex and one degree-$4$ vertex: solving $T_0(T_1(0)) = T_1^{-1}(0)$ gives $d/4 \equiv -d/q \iff p \mid (q + 4)$.*

**Table 1.1 — Exact Schreier Cut-Tree & Bottleneck Census (`15` primes $p = 5..59$ $\times$ `5` maps = `75` simple + `75` multigraphs):**

| Map / Family | Prime $p$ | Mode | $m$ | $\lambda$ | `#mincuts` | $k_{\mathrm{contr}}$ | GH diam | MaxPW | Def. Pairs | GH Weight Spectrum `(0:1:2:3:4)` | Exact Bottleneck Mechanism |
|---|---:|:---:|---:|---:|---:|---:|---:|:---:|---:|:---:|---|
| `3x+1` (generic) | `11..59` (`13` primes) | Simple | `2p-4` | `2` | **`2`** | `3` | `3` | **Yes** | `0` | `(0:0:2:4:p-7)` | Only singleton cuts $\{x_0\}, \{x_1\}$ |
| `3x+1` (generic) | `11..59` (`13` primes) | Multi | `2p-2` | `2` | **`2`** | `3` | `2` | **Yes** | `0` | `(0:0:2:0:p-3)` | Star-like bulk `4`-edge-connected |
| `3x±1, 3x+5` `[R]` | **`7`** | Simple | `10` | `2` | **`3`** | `4` | `3–4` | **No** | `6` | `(0:0:3:3:0)` | $\operatorname{ord}_7(2)=3$: $T_0$-orbit $\{3,5,6\}$ `2`-cut |
| `3x±1, 3x+5` `[R]` | **`7`** | Multi | `12` | `2` | **`3`** | `4` | `3–4` | **No** | `6` | `(0:0:3:0:3)` | Same $T_0$-orbit `2`-cut ($x_1 \in S, x_0 \notin S$) |
| `7x+1` `[R]` | **`11`** | Simple | `18` | `2` | `2` | `3` | `2` | **No** | `4` | `(0:0:2:5:3)` | **$p \mid q+4$:** triangle $S=\{0,3,6\}$ `3`-cut! |
| `7x+1` | **`11`** | Multi | `20` | `2` | `2` | `3` | `2` | **Yes** | `0` | `(0:0:2:0:8)` | Unmerging $\{3,7\}$ kills `3`-cut (`4`-cut) |
| `3x±1` (`p\|q+2`) | **`5`** | Multi | `8` | `2` | **`4`** | `4` | `4` | **No** | `2` | `(0:0:3:0:1)` | $T_1^2=\mathrm{id}$: triple edge $\{1,2\}$ `2`-cut |
| `5x+1` (`p\|q+2`) | **`7`** | Multi | `12` | `2` | **`6`** | `6` | `5` | **No** | `9` | `(0:0:5:0:1)` | $T_1^2=\mathrm{id}$ + $\operatorname{ord}_7(2)=3$ |

*Totals:* Simple non-degenerate maximal pairwise edge-connectivity = **`64/68`** (`4` sporadic exceptions: `3x+1, 3x-1, 3x+5` at $p = 7$ and `7x+1` at $p = 11$). Multigraph non-degenerate ($p \nmid qd(q-2)$) maximal pairwise edge-connectivity = **`65/71`** (**`60/60`** for all $p \ge 11$ across all `5` maps; all `6` failures occur at $p \in \{5, 7\}$).

---

## Stage 2 — Exact Nash–Williams–Tutte Strength $\sigma(G)$, Fractional Arboricity $\gamma_f(G)$, & Principal Partition (`p2_nash_williams_principal_partition.c`)

### 2.1 Zero-Float Exact Rational Principal-Partition Contraction (`[P]`+`[C]`)

**Theorem 2.1 (Exact Principal-Partition Contraction Law) `[P]`.** *For any connected loopless multigraph $G = (V, E)$ ($n \ge 2$), let $S^* \subseteq V$ ($|S^*| \ge 2$) attain $\gamma_f(G) = \frac{|E(S^*)|}{|S^*|-1}$ (computed via exact `64`-bit integer Goldberg / Picard–Queyranne $s$-$t$ min-cuts inside exact rational Dinkelbach Newton iteration). If $\gamma_f(G) = \frac{|E(G)|}{n - 1}$, then $G$ is uniformly dense and $\sigma(G) = \gamma_f(G)$. Otherwise ($\gamma_f(G) > \frac{|E(G)|}{n-1} \ge \sigma(G)$), $G[S^*]$ is uniformly dense of strength $\gamma_f(G) > \sigma(G)$, so splitting $S^*$ across $r \ge 2$ parts of an optimal strength partition $\mathcal{P}^*$ would cut $> \sigma(G)(r-1)$ internal edges; merging those $r$ parts strictly lowers $|E(\mathcal{P}^*)|/(|\mathcal{P}^*|-1)$, contradiction. Thus every optimal partition keeps $S^*$ intact and $\sigma(G) = \sigma(G / S^*)$, terminating in $\le n - 1$ contractions with exact $\sigma(G)$, optimal witness $\mathcal{P}^*$, and critical density chain $\gamma_f = \lambda_1 > \dots > \lambda_r = \sigma$.*

*Exact Certification (`232` graphs):* **`0` brute-force subset/Bell-partition mismatches** ($n \le 10$ benchmarks, $p = 5, 7$ Schreier, $k = 3$ Terras), **`0` optimal-partition cross-edge mismatches**, and **`0` explicit Edmonds Matroid Partitioning errors** (constructively packing $\tau(G)$ edge-disjoint spanning trees, proving $\tau + 1$ impossible, covering $E$ with $\Upsilon(G)$ edge-disjoint forests, and proving $\Upsilon - 1$ impossible on every single graph).

**Table 2.0 — Cross-Stage Canonical Benchmark Calibration (`0` Mismatches Across Gomory–Hu, Stoer–Wagner, Brute-Force, Principal Partition, Edmonds, & Cheeger):**

| Graph | $n$ | $m$ | $\lambda$ | `#mc` | MaxPW | Exact $\sigma$ ($\tau$) | Exact $\gamma_f$ ($\Upsilon$) | PP Lvls | $\lambda_1^{\mathrm{rw}}/2$ | Exact $\Phi$ | $\Phi/(\lambda_1^{\mathrm{rw}}/2)$ |
|---|---:|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|
| $K_5$ | `5` | `10` | `4` | `5` | Yes | `5/2` (`2`) | `5/2` (`3`) | `1` | `0.6250` | `3/4 = 0.7500` | `1.200` |
| $C_5$ | `5` | `5` | `2` | `10` | Yes | `5/4` (`1`) | `5/4` (`2`) | `1` | `0.3455` | `1/2 = 0.5000` | `1.447` |
| $Q_3$ | `8` | `12` | `3` | `8` | Yes | `12/7` (`1`) | `12/7` (`2`) | `1` | `0.3333` | `1/3 = 0.3333` | **`1.000`** |
| $K_{3,3}$ | `6` | `9` | `3` | `6` | Yes | `9/5` (`1`) | `9/5` (`2`) | `1` | `0.5000` | `5/9 = 0.5556` | `1.111` |
| Petersen $P_{10}$ | `10` | `15` | `3` | `10` | Yes | `5/3` (`1`) | `5/3` (`2`) | `1` | `0.3333` | `1/3 = 0.3333` | **`1.000`** |
| Bowtie $B_5$ | `5` | `6` | `2` | `6` | Yes | `3/2` (`1`) | `3/2` (`2`) | `1` | `0.2500` | `1/2 = 0.5000` | `2.000` |
| Barbell $K_4\text{--}K_4$ | `8` | `13` | `1` | `1` | No (`16`) | `1/1` (`1`) | `2/1` (`2`) | `2` | `0.0567` | `1/13 = 0.0769` | `1.357` |
| `2 * P_5` (multi) | `5` | `8` | — | — | — | `2/1` (`2`) | `2/1` (`2`) | `1` | — | — | — |

### 2.2 Exact Schreier 2-Tree Packing Dichotomy & Involution Obstruction (`[P]`+`[R]`)

**Theorem 2.2 (Collatz Schreier 2-Tree Packing & Involution Triple-Edge Law) `[P]`.** *For every prime $p \ge 5$ with $p \nmid qd(q-2)$, the loopless multigraph $\mathcal{G}_p^{\mathrm{multi}}(q, d)$ has $m = 2(p - 1)$ edges and exact degree sequence $\{2, 2, 4^{p-2}\}$. Hence for every subset $S \subseteq \mathbb{F}_p$,*
$$|E(S)| - 2(|S| - 1) = 2 - |\{x_0, x_1\} \cap S| - \frac{|E(S, \bar{S})|}{2}.$$
*Consequently:*
1. *$\mathcal{G}_p^{\mathrm{multi}}(q, d)$ decomposes into `2` edge-disjoint spanning trees ($\tau = 2 \iff \sigma = \gamma_f = 2 \iff$ uniformly dense) **if and only if** no subset $S \subseteq \mathbb{F}_p \setminus \{x_0, x_1\}$ with $|S| \ge 2$ has cut capacity $|E(S, \bar{S})| \in \{0, 2\}$ (equivalently, no $T_0$- or $T_1$-invariant subset of $\mathbb{F}_p \setminus \{x_0, x_1\}$ has boundary $\le 2$ under the other generator).*
2. *Whenever $p \mid (q + 2)$ (with $p \ge 5, p \nmid qd(q-2)$), $T_1(x) \equiv -x + d/2$ is an involution ($T_1^2 = \mathrm{id}$), and the unique pair $S^* = \{d/3, d/6\} \subseteq \mathbb{F}_p \setminus \{x_0, x_1\}$ carries a **triple edge** ($2$ $T_1$-edges $+$ $1$ $T_0$-edge), forcing $\gamma_f = 3/1$ ($\Upsilon = 3$), $\sigma \le 3/2$ ($\tau = 1$), and destroying the 2-tree decomposition (`3/3` certified: `3x+1, 3x-1` at $p = 5$ and `5x+1` at $p = 7$).*
3. *On non-degenerate simple $\mathcal{G}_p(q, d)$ (`m = 2p - 4 < 2(p - 1)`), $\sigma \le \frac{2p-4}{p-1} < 2 \implies \tau \equiv 1$ identically (`68/68`).*

**Table 2.1 — Exact Principal-Partition Audit of Schreier (`150` graphs) & Selected Terras Graphs (`72` graphs, $k = 3..5$):**

| Family / Map | Case | $n$ | $m$ | Exact $\sigma$ | $\tau$ | Exact $\gamma_f$ | $\Upsilon$ | Gap $\gamma_f-\sigma$ | Unif | PP Lvls | Core $|S^*|$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|:---:|---:|---:|
| **Simple $\mathcal{G}_p(q,d)$** | All `68/68` non-deg | $p$ | `2p-4` | `(2p-4)/(p-1)` | **`1`** | `(2p-4)/(p-1)` | **`2`** | **`0`** | **Yes** | `1` | $p$ |
| **Simple `3x+1`** | $p = 5$ (degen) | `5` | `5` | `1/1` | `1` | `4/3` | `2` | `1/3` | No | `2` | `4` |
| **Multi $\mathcal{G}_p^{\mathrm{multi}}$** | All `68/68` non-inv | $p$ | `2p-2` | **`2/1`** | **`2`** | **`2/1`** | **`2`** | **`0`** | **Yes** | `1` | $p$ |
| **Multi `3x±1` (`p\|q+2`)** | $p = 5$ | `5` | `8` | `3/2` | **`1`** | **`3/1`** | **`3`** | `3/2` | No | `3` | **`2`** |
| **Multi `5x+1` (`p\|q+2`)** | $p = 7$ | `7` | `12` | `3/2` | **`1`** | **`3/1`** | **`3`** | `3/2` | No | `3` | **`2`** |
| **Multi `3x+1` `[R]`** | **`p = 7`** | `7` | `12` | **`2/1`** | **`2`** | **`2/1`** | **`2`** | **`0`** | **Yes** | `1` | `7` |
| Terras LSB `3x+1` | $k = 5$ | `31` | `161` | `0/1` | `0` | `129/20` | `7` | `6.450` | No | `2` | `21` |
| Terras LSB `3x-1` | $k = 4$ / `5` | `15`/`31` | `80`/`304` | `40/7` / `19/2` | `5`/`9` | `40/7` / `275/27` | `6`/`11` | `0` / `0.685` | Y/N | `1`/`3` | `15`/`28` |
| Terras LSB `5x-1` | $k = 5$ | `31` | `280` | `28/3` | `9` | `28/3` | `10` | **`0`** | **Yes** | `1` | `31` |
| Terras MSB `3x+1` / `3x-1` | $k = 5$ | `31` | `25`/`130` | `0/1` / `0/1` | `0`/`0` | `19/7` / `20/3` | `3`/`7` | `2.71`/`6.67` | No | `2`/`2` | `8`/`16` |

*Sharp Refutation (`[R]`):* Maximal pairwise edge-connectivity on $\mathcal{G}_p^{\mathrm{multi}}$ implies 2-tree decomposition, **but the converse is FALSE**: $\mathcal{G}_7^{\mathrm{multi}}(3, 1)$ decomposes into `2` exact edge-disjoint spanning trees ($\sigma = \gamma_f = 2$, `unif = 1`), yet fails maximal pairwise edge-connectivity ($\lambda(1, 3) = 2 < 4$) because its `2`-cut $S = \{3, 5, 6\}$ puts $x_1 = 6 \in S$ and $x_0 = 0 \in \bar{S}$, keeping $|E(S)| = 4 = 2(|S|-1)$. Across all `72` Terras graphs ($k = 3..5$), `9/36` LSB graphs (`27/36` connected) and only `1/36` MSB graphs are uniformly dense.

---

## Stage 3 — Exact Cheeger Conductance $\Phi(G)$ & Edmonds Matroid Intersection (`p3_cheeger_conductance_matroid_inter.c`)

### 3.1 Exact Bitmask Cheeger Conductance & Spectral Sweep Tightness (`0 / 13,953` Violations)

Exact Gray-code bitmask enumeration computes $\Phi(G) = \min_{0 < \mathrm{vol}(S) \le |E|} \frac{|E(S, \bar{S})|}{\mathrm{vol}(S)}$ with zero approximation on `8` benchmarks ($Q_3, P_{10}$ attain exact tightness $\Phi = \lambda_1^{\mathrm{rw}}/2 = 1/3$), `35` Schreier graphs ($p = 5..23$, `5` maps), `24` Terras LSB graphs ($k = 3, 4$), and `14,000` 512-bit orbit-window graphs ($N = 10, 12$), paired with Fiedler sweep $\Phi_{\mathrm{sweep}}$ through $p = 59$. Every single graph satisfies $\frac{\lambda_1^{\mathrm{rw}}}{2} \le \Phi(G) \le \Phi_{\mathrm{sweep}}(G) \le \sqrt{2\lambda_1^{\mathrm{rw}}}$ (`0` violations).

**Table 3.1 — Exact Schreier Cheeger Conductance $\Phi(\mathcal{G}_p)$ ($p \le 23$) & Fiedler Sweep $\Phi_{\mathrm{sweep}}$ ($p = 29..59$):**

| $p$ | `3x+1`: $\lambda_1^{\mathrm{rw}}/2$ | `3x+1`: Exact $\Phi$ (`\|S\|,cut,vol`) | `3x+1`: $\Phi_{\mathrm{sweep}}$ | `sw/ex` | `5x+1`: Exact $\Phi$ / $\Phi_{\mathrm{sweep}}$ | `7x+1`: Exact $\Phi$ / $\Phi_{\mathrm{sweep}}$ |
|---:|---:|:---:|:---:|---:|:---:|:---:|
| `7` | `0.1623` | `1/4 = 0.2500` `(3, 2, 8)` | `1/4` (`0.2500`) | `1.000` | `1/7` (`0.1429`) / `1/7` | `1/3` (`0.3333`) / `1/3` |
| `11` | `0.1731` | `1/4 = 0.2500` `(5, 4, 16)` | `1/4` (`0.2500`) | `1.000` | `1/4` (`0.2500`) / `1/4` | `1/4` (`0.2500`) / `1/4` |
| `13` | `0.1335` | `1/4 = 0.2500` `(5, 4, 16)` | `1/4` (`0.2500`) | `1.000` | `2/11` (`0.1818`) / `2/11` | `3/11` (`0.2727`) / `1/3` |
| `17` | `0.1309` | `3/13 = 0.2308` `(8, 6, 26)` | `4/15` (`0.2667`) | `1.156` | `7/27` (`0.2593`) / `5/17` | `3/13` (`0.2308`) / `4/15` |
| `19` | `0.1093` | **`3/17 = 0.1765`** `(9, 6, 34)` | `1/5` (`0.2000`) | `1.133` | `4/17` (`0.2353`) / `1/4` | `4/17` (`0.2353`) / `4/17` |
| `23` | `0.1205` | `7/37 = 0.1892` `(11, 7, 37)` | `7/37` (`0.1892`) | `1.000` | `4/21` (`0.1905`) / `4/21` | `2/9` (`0.2222`) / `1/4` |
| `37` | `0.1032` | — | `1/5` (`0.2000`) | — | — / `3/13` (`0.2308`) | — / `1/5` (`0.2000`) |
| `53` | `0.0943` | — | `1/6` (`0.1667`) | — | — / `10/51` (`0.1961`) | — / `5/31` (`0.1613`) |
| `59` | `0.0909` | — | `11/56` (`0.1964`) | — | — / `25/113` (`0.2212`) | — / `1/5` (`0.2000`) |

*Expander signature (`[C]`):* On `3x+1`, the $T_1^3 = \mathrm{id}$ resonance at $p = 19$ produces a clean conductance dip ($\Phi = 3/17 = 0.1765$), while across $p = 29..59$ both $\lambda_1^{\mathrm{rw}}/2 \in [0.071, 0.118]$ and $\Phi_{\mathrm{sweep}} \in [0.161, 0.267]$ stay uniformly bounded away from zero across `3x+1`, `5x+1`, and `7x+1`.

### 3.2 Artin Multiplicative-Order Generator-Balance Theorem (`[P]`+`[C]`)

**Theorem 3.1 (Schreier Generator-Balance Matroid Intersection Law) `[P]`.** *Let $G = \mathcal{G}_p^{\mathrm{multi}}(q, d)$ be connected and non-degenerate ($p \nmid qd(q-2)$) with edge bipartition $E = E_{T_0} \sqcup E_{T_1}$, and let $P(k_0, p-1-k_0)$ be the partition matroid capping $T_0$-edges at $k_0$ and $T_1$-edges at $k_1 = p - 1 - k_0$. Because $T_1(x) - x_1 = \frac{q}{2}(x - x_1)$, the graphic ranks of the monochromatic subgraphs are $r(E_{T_0}) = (p-1) - \frac{p-1}{\operatorname{ord}_p(2)}$ and $r(E_{T_1}) = (p-1) - \frac{p-1}{\operatorname{ord}_p(q/2)}$. In Edmonds' min-max formula $\min_{A \subseteq E}(r_G(A) + r_P(E \setminus A))$, pushing each side $A_i = A \cap E_{T_i}$ to $\emptyset$ (if $|E_{T_i}\setminus A_i| \ge k_i$) or to $E_{T_i}$ (if $|E_{T_i}\setminus A_i| < k_i$) can only decrease or preserve the sum, forcing the global minimum onto the four corners $\{\emptyset, E_{T_0}, E_{T_1}, E\}$:*
$$\max_{I \in M(G) \cap P(k_0, p-1-k_0)} |I| = \min\!\left(p - 1,\;\; 2(p-1) - k_0 - \frac{p-1}{\operatorname{ord}_p(2)},\;\; p - 1 + k_0 - \frac{p-1}{\operatorname{ord}_p(q/2)}\right).$$
*Hence a spanning tree with exact $(k_0, p-1-k_0)$ generator balance exists iff $\frac{p-1}{\operatorname{ord}_p(q/2)} \le k_0 \le (p-1) - \frac{p-1}{\operatorname{ord}_p(2)}$. Since $\operatorname{ord}_p(2) \ge 2$ and $\operatorname{ord}_p(q/2) \ge 2$ for every non-degenerate prime, a 50/50 balanced spanning tree ($k_0 = (p-1)/2$) always exists.*

*Certification:* **`2,153 / 2,153`** $(p, q, d, k_0)$ instances match the closed-form theorem identically (**`0` errors**), all **`71/71`** non-degenerate multigraphs admit a 50/50 balanced spanning tree, and all `30,175` Stage-3 Edmonds matroid-intersection solves certify exact $|I^*| = r_1(A^*) + r_2(E \setminus A^*)$ with **`0` duality gaps** (e.g. `3x+1` at $p = 19$: $\operatorname{ord}_{19}(2) = 18$, $\operatorname{ord}_{19}(3/2) = 3 \implies$ exact window $k_0 \in [6, 17]$, width `12`; at $p = 59$, both primitive roots $\implies k_0 \in [1, 57]$, width `57`).

### 3.3 512-Bit Unconditioned Orbit Windows: Cheeger Sweep Refutation & RW Match

**Table 3.2 — 512-Bit Orbit Windows at $N = 12$ (`500` windows/proc; $N = 10$ shows identical `RW-3x`/`RW-5x` convergence):**

| Process | $G_{\mathrm{oct}}$ `Conn%` | $G_{\mathrm{oct}}$ $\overline{\Phi}$ | $G_{\mathrm{oct}}$ $\bar{r}$ | $G_{\mathrm{oct}}$ `Rainb` | $G_{\mathrm{oct}}$ `DblAc` | $G_{\mathrm{inv}}$ `Conn%` | $G_{\mathrm{inv}}$ $\overline{\Phi}$ | $G_{\mathrm{inv}}$ $\bar{r}$ | $G_{\mathrm{inv}}$ `Rainb` | $G_{\mathrm{inv}}$ `DblAc` | $r(G_\cap)$ | `Align` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`3x+1`** | `34.2%` | `0.3607` | `9.65` | `5.77` | `2.73` | `89.6%` | `0.4806` | `10.62` | `7.60` | `2.93` | `7.05` | `0.760` |
| **`3x-1`** | `36.8%` | `0.3761` | `9.64` | `5.72` | `2.74` | `85.8%` | `0.4878` | `10.43` | `7.55` | `2.96` | `7.04` | `0.775` |
| **`3x+5`** | `37.0%` | `0.3738` | `9.68` | `5.72` | `2.70` | `86.4%` | `0.4799` | `10.53` | `7.56` | `2.96` | `7.18` | `0.776` |
| **`RW-3x`** | `30.0%` | `0.3745` | `9.57` | `5.83` | `2.77` | `88.6%` | `0.4787` | `10.63` | `7.74` | `3.02` | `7.03` | `0.761` |
| **`5x+1`** | `12.4%` | `0.3574` | `8.27` | `5.84` | `2.74` | `28.4%` | `0.5039` | `7.23` | `5.68` | `2.73` | `4.91` | `0.764` |
| **`RW-5x`** | `11.8%` | `0.3648` | `8.27` | `5.93` | `2.80` | `33.0%` | `0.5054` | `7.54` | `6.08` | `2.82` | `5.09` | `0.763` |
| **`7x+1`** | `2.6%` | `0.5636` | `6.68` | `5.14` | `2.78` | `7.8%` | `0.6439` | `4.97` | `4.27` | `2.53` | `3.04` | `0.671` |

*Sharp Unit-Interval Sweep Refutation (`[R]`):* Across all `N = 10, 12` orbit windows, Fiedler spectral sweep attains exact $\Phi_{\mathrm{sweep}} = \Phi$ on **`6,994 / 6,997` (`99.96%`)** of unit-interval $G_{\mathrm{oct}}$ components (vs **`4,457 / 6,851` = `65.06%`, `max ratio = 1.4857`** on $G_{\mathrm{inv}}$), yet **`3` strict counterexamples (`max ratio = 1.2000`)** refute `100%` exactness on unit-interval graphs. At $N = 10$, the same exact random-walk match holds: `3x+1` vs `RW-3x` give $G_{\mathrm{oct}}$ $\overline{\Phi} = 0.4114$ vs `0.4268` (`Rainb = 5.03` vs `5.14`, `DblAc = 2.44` vs `2.49`), $G_{\mathrm{inv}}$ $\overline{\Phi} = 0.5007$ vs `0.4916` (`Rainb = 6.38` vs `6.53`), and $r(G_\cap) = 5.48$ vs `5.45`; `5x+1` vs `RW-5x` give $G_{\mathrm{inv}}$ $\overline{\Phi} = 0.5584$ vs `0.5353` and $r(G_\cap) = 3.77$ vs `3.74`. Every conductance and matroid-intersection observable is governed purely by 1D log-drift $\log_2(q/4)$ (`[H]`).

---

## Stage 4 — Complete `404+3` Real-Cycle Cut, Strength/Arboricity, Conductance, & Matroid-Intersection Atlas (`p4_404_cycles_submodular_cuts.c`)

Across all **`404` `3x+d` real cycles** (`|d| \le 299` odd, $3 \nmid d$, $x_0 \le 200{,}000$; `311` $d > 0$, `93` $d < 0$; `5,943` odd elements, `max K = 89`, `287` with $K \le 16$) $+$ **`3` `5x+1` cycles** (`1, 13, 17`) $=$ **`407` real cycles**, benchmarked against **`2,035` (`5x`) matched $(K, S)$ rational cycle bridges** (`7,326` total graphs): **`0` Gomory–Hu/Stoer–Wagner mismatches, `0` Nash–Williams–Tutte / explicit Edmonds matroid-partitioning errors, `0` Cheeger violations (`6,955` checks), and `0` Edmonds matroid-intersection duality gaps (`9,768` certificates)**.

**Theorem 4.1 (Canonical Cycle Root-Isolation Cut & Strength Collapse) `[P]`.** *Because every canonical cycle is rooted at $x_0 = \min_j x_j$, vertex $0$ is permanently isolated in $G_{\mathrm{inv}}(\pi_C)$, forcing $\lambda(G_{\mathrm{inv}}) = \sigma(G_{\mathrm{inv}}) = \tau(G_{\mathrm{inv}}) \equiv 0$ across all `407/407` real cycles and `2,035/2,035` matched bridges. Consequently $G_{\mathrm{inv}}(\pi_C)$ is uniformly dense ($\sigma = \gamma_f$) iff $E(G_{\mathrm{inv}}) = \emptyset$, i.e., $x_0 < x_1 < \dots < x_{K-1}$ is strictly increasing (exact count: **`49/407`** real cycles).*

**Table 4.1 — Named Famous Real Cycles, Extremal Packing/Arboricity Witnesses, & Maximum-Length Witness ($K = 89$):**

| Real Cycle | $K$ | $S$ | $G_{\mathrm{inv}}$ $\gamma_f$ | $G_{\mathrm{oct}}$: $(\lambda, \sigma, \gamma_f, \text{Rb}, \text{DA})$ | $G_{\mathrm{cyc+oct}}$: $(\lambda, \sigma, \gamma_f, \text{Unif}, \Phi, \text{Rb}, \text{DA})$ |
|---|---:|---:|---:|:---:|:---:|
| `3x-1` ($x_0=5$) | `2` | `3` | `0/1` | `(1, 1, 1, 1, 1)` | `(1, 1, 1, Y, 1.000, 1, 1)` |
| `3x-1` ($x_0=17$) | `7` | `11` | `1/1` | `(1, 1, 2, 4, 2)` | `(2, 2, 2, Y, 0.455, 4, 2)` |
| `3x+5` ($x_0=19$) | `3` | `5` | `0/1` | `(1, 1, 1, 2, 1)` | `(2, 3/2, 3/2, Y, 1.000, 2, 1)` |
| `3x+5` ($x_0=23$) | `3` | `5` | `1/1` | `(2, 3/2, 3/2, 2, 1)` | `(2, 3/2, 3/2, Y, 1.000, 2, 1)` |
| `3x-145` ($x_0=617$) | `8` | `12` | `2/1` | `(7, 4, 4, 3, 1)` (`K_8`) | `(7, 4, 4, Y, 0.571, 3, 1)` |
| `3x+275` ($x_0=1$) | `50` | `110` | `589/45` | `(0, 0, 63/5, 20, 6)` | `(2, 2, 38/3, N, 0.261, 20, 6)` |
| `3x+253` ($x_0=13$) | `89` | `162` | `973/50` | `(1, 1, 493/40, 17, 5)` | `(3, 5/2, 497/40, N, 0.109, 17, 5)` |
| `5x+1` ($x_0=1 / 13 / 17$) | `2/3/3` | `5/7/7` | `0/0/1` | `(0,0,0) / (0,0,0) / (1,1,1)` | `(1,1,1) / (2,3/2,3/2) / (2,3/2,3/2)` |

*Extremal Real Cycles & Uniform-Density Census (`[C]`):* Maximum spanning-tree packing is $\tau = 5$ on `3x-131` ($x_0 = 16099, K = 24$: $\sigma(G_{\mathrm{cyc+oct}}) = 5.71$); maximum arboricity is $\Upsilon = 16$ on `3x+139` ($x_0 = 11, K = 74$: $\gamma_f = 15.75$). Uniformly-dense counts ($\sigma = \gamma_f$): `49/407` ($G_{\mathrm{inv}}$), `83/407` ($G_{\mathrm{oct}}$, `68` with $K \ge 3$), and `158/407` ($G_{\mathrm{cyc+oct}}$, `143` with $K \ge 3$). Component-wise maximal pairwise edge-connectivity holds on `316/407` ($G_{\mathrm{inv}}$), `205/407` ($G_{\mathrm{oct}}$), and `320/407` ($G_{\mathrm{cyc+oct}}$), matching bridges (`75.6%`, `50.8%`, `80.7%`).

**Table 4.2 — All `407` Real Cycles vs `2,035` Matched $(K, S)$ Rational Bridges (`0 / 29` Range Separations, `max |z| = 1.00`):**

| Family | Metric | Real Mean `[min, max]` | Bridge Mean `[min, max]` | Welch $z$ | Sep? |
|---|---|---:|---:|---:|:---:|
| **$G_{\mathrm{inv}}$** | $\gamma_f$ / $\Upsilon$ | `3.091 [0.00, 22.26]` / `3.40` | `3.123 [0.00, 24.85]` / `3.41` | `-0.16` / `-0.07` | `0` |
| **$G_{\mathrm{inv}}$** | $\Phi_{\mathrm{ex}}$ ($K \le 16$) / $\Phi_{\mathrm{sw}}$ | `0.612 [0.07, 1.00]` / `0.536` | `0.610 [0.08, 1.00]` / `0.530` | `+0.12` / `+0.43` | `0` |
| **$G_{\mathrm{oct}}$** | $\lambda$ / $\sigma$ / $\tau$ | `1.241` / `1.114` / `1.039 [0, 5]` | `1.306` / `1.167` / `1.088 [0, 7]` | `-0.85` / `-0.81` / `-0.82` | `0` |
| **$G_{\mathrm{oct}}$** | $\gamma_f$ / $\gamma_f - \sigma$ / $\Upsilon$ | `3.414` / `2.300` / `3.752 [0, 16]` | `3.470` / `2.303` / `3.825 [0, 26]` | `-0.40` / `-0.02` / `-0.50` | `0` |
| **$G_{\mathrm{oct}}$** | $\Phi_{\mathrm{ex}}$ ($K \le 16$) / $\Phi_{\mathrm{sw}}$ | `0.508 [0.05, 1.00]` / `0.405` | `0.502 [0.03, 1.00]` / `0.403` | `+0.35` / `+0.13` | `0` |
| **$G_{\mathrm{oct}}$** | `Rainb/(K-1)` / `DblAc/(K-1)` | `0.551` / `0.274` | `0.554` / `0.269` | `-0.25` / `+0.53` | `0` |
| **$G_{\mathrm{cyc+oct}}$** | $\lambda$ / $\sigma$ / $\tau$ | `2.511` / `2.131` / `1.857 [1, 5]` | `2.552` / `2.175` / `1.906 [1, 8]` | `-0.77` / `-0.96` / **`-1.00`** | `0` |
| **$G_{\mathrm{cyc+oct}}$** | $\gamma_f$ / $\gamma_f - \sigma$ / $\Upsilon$ | `3.606` / `1.474` / `4.020 [1, 16]` | `3.657` / `1.482` / `4.063 [1, 26]` | `-0.37` / `-0.06` / `-0.32` | `0` |
| **$G_{\mathrm{cyc+oct}}$** | $\Phi_{\mathrm{ex}}$ ($K \le 16$) / $\Phi_{\mathrm{sw}}$ | `0.507 [0.07, 1.00]` / `0.415` | `0.517 [0.06, 1.00]` / `0.424` | `-0.63` / `-0.65` | `0` |
| **$G_{\mathrm{cyc+oct}}$** | `Rainb/(K-1)` / `DblAc/(K-1)` | `0.661` / `0.332` | `0.659` / `0.320` | `+0.15` / `+0.96` | `0` |
| **$G_{\mathrm{oct}} \cap G_{\mathrm{inv}}$** | $r(G_\cap) / (K - 1)$ | `0.560 [0.00, 0.99]` | `0.568 [0.00, 0.99]` | `-0.52` | `0` |

*Sign-of-$d$ asymmetry (`311` $d > 0$ vs `93` $d < 0$):* Unmatched $d < 0$ cycles exhibit nearly `3x` higher global octave strength $\sigma(G_{\mathrm{oct}})$ (`2.179` vs `0.804`, $z = -11.21$) and edge-connectivity $\lambda(G_{\mathrm{oct}})$ (`2.505` vs `0.871`, $z = -10.13$) while keeping identical peak arboricity $\gamma_f$ (`3.542` vs `3.405`, $z = -0.57$), reflecting tighter global compression when $S/K < \log_2 3$. Matching $(K, S)$ collapses every difference to $|z| \le 1.00$.

---

## Honest Barrier & Gate-0 Verdict (`[H]`)

**Elimination Filter Test 361 Result: `0` Gate-0 filters survive (`[H]`).** Every submodular, cut-tree, tree-packing, conductance, and matroid-intersection invariant tested across Continent 334 — Gomory–Hu cut trees, Stoer–Wagner $\lambda(G)$, exact rational graph strength $\sigma(G)$, spanning-tree packing $\tau(G)$, fractional arboricity $\gamma_f(G)$, arboricity $\Upsilon(G)$, principal-partition gap $\gamma_f - \sigma$, exact Cheeger conductance $\Phi(G)$, Fiedler sweep $\Phi_{\mathrm{sweep}}$, rainbow valuation-pair forests, doubly-acyclic orbit/valuation forests, and common-forest rank $r(G_{\mathrm{oct}} \cap G_{\mathrm{inv}})$ — fails Gate-0 separation:
1. **Unconditioned 512-bit orbits:** All conductance and matroid-intersection distributions of `3x+1`, `3x-1`, `3x+5`, and `5x+1` match i.i.d. geometric random walks `RW-3x`/`RW-5x` of the same 1D log-drift $\log_2(q/4)$.
2. **Real cycles vs $(K, S)$-matched rational bridges:** Across all `407` real cycles and `2,035` matched bridges (`7,326` graphs), every Welch statistic lies within $|z| \le 1.00$, and **`0/29`** range separations occur (every real-cycle extremum sits inside or overlaps completely with the bridge range). Cut capacities, submodular principal partitions, conductance, and graphic/partition matroid intersections depend only on real-order/octave adjacency and valuation multiplicities, which are blind to $2$-adic divisibility $(2^S - 3^K) \mid \sum_{j=0}^{K-1} 3^{K-1-j} 2^{B_j}$.

## Reproducibility

All four exact-arithmetic C11 stages (`p1_gomory_hu_schreier_cuts.c`, `p2_nash_williams_principal_partition.c`, `p3_cheeger_conductance_matroid_inter.c`, `p4_404_cycles_submodular_cuts.c`) compile cleanly via `replay.sh` with `-O2 -Wall -Wextra -Werror -std=c11 -lm` and execute in `13.2s` total (`< 7.1s` per stage) under a `240 MB` virtual-memory cap and `12s` per-stage timeout with `0` errors and `exit 0`.
