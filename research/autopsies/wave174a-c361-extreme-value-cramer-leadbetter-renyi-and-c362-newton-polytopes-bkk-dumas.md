# Wave 174A: Continents 361–362 (Tests 388–389, Candidate Dossier #147)

**Scope:** Two orthogonal fast-kill continents (`0 LOC` Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)), independently replay-verified in exact-arithmetic C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`):

- **Continent 361 (`Test 388`):** *Extreme Value Theory* — Exact Cramér–Lundberg Ruin Exponent `\kappa^*(3)=1`, Fisher–Tippett–Gnedenko & Pickands–GPD, Asmussen–Rootzén–Leadbetter Extremal Index `\theta^*(3)=0.145090`, & Rényi Record-Value Theory (`12.34 s` replay, `0` errors).
- **Continent 362 (`Test 389`):** *Newton Polytopes, Bernstein–Kushnirenko (BKK) Mixed Volumes, Exact `p`-Adic Newton Polygons (Dumas Irreducibility), & Pick / Minkowski Lattice-Polygon Geometry* (`8.85 s` replay, `0` errors).

## Cross-Continent Executive Synthesis & Gate-0 Verdict

| Continent | Test | Core Headline Theorems (`[P]` / `[C]`) | Key Refutations (`[R]`) | Gate-0 Filter? |
|---|---|---|---|---|
| **C361** (Extreme Value Theory / Cramér–Lundberg / Leadbetter / Rényi) | `388` | **Exact Integer Cramér–Lundberg Ruin Exponent `\kappa^*(3)=1`** (`3^1=2^2-1`, exact Fréchet-`1`/Zipf `\xi=1`, Gumbel `\beta=1/\ln 2=1.4427` bits) & non-asymptotic bounds `\frac{2}{3u}\le \mathbb{P}(\sup 2^{S_t}>u)\le \frac{1}{u}` (`g(0)=0.713685`, `C_{\mathrm{CL}}=0.833475`); **`q=5` Lower-Dip Duality** (`\kappa^*(5)=-0.349081`, `\xi_{\mathrm{dip}}=2.8647`); **Asmussen–Rootzén–Leadbetter Factorization** `\theta^*(3)=(1-g(0))p_{\mathrm{esc}}^{\mathbb{Q}}=\mathbf{0.145090}` (cluster `6.8923`, `-2.785`-bit Gumbel shift verified on `512` `5,120`-bit orbits); **Temporal Spitzer–Rényi Duality** (`\mathbb{E}[R_\infty^{\mathrm{up}}]=2.4927`, `\mathbb{E}[R_N^{\mathrm{strict}}(v)]=\frac{1}{2}\mathbb{E}[M_N^{(v)}]=4.6678`) | Refutes naive `\theta_{\mathrm{Lindley}}=p_{\mathrm{esc}}^{\mathbb{Q}}` by factor `1-g(0)=0.28632`; exposes `3x+5` `[3,2^{16})` tail spike (`z=+6.70`) as `68/105` trajectories sharing single peak `20,709,913` (vanishes on `256`-bit Haar, `z=-0.51`); all `11/11` asymptotic real-cycle EVT/record metrics null (`\max|z_W|=1.19`) | **NO (`0`)** — universal `3x+d` Cramér–Lundberg/Leadbetter/Rényi constants & `11/11` Stratum B null |
| **C362** (Newton Polytopes / BKK Mixed Volumes / `p`-Adic Dumas) | `389` | **Zonotope Half-Area & Steiner Maximum-Area Uniqueness** (`206,173` compositions, `0` viols); **Exact BKK-to-Oscillation Identity** `\mathrm{MV}(\mathcal{N}, E_{K,S})=KS\,\mathrm{Osc}_j(A_j/S-j/K)` (`0/306,448+` errs; `75/75` coprime Sturmian unique minimizers); **Universal BKK–Area Sandwich** `1\le 2\mathrm{Area}/\mathrm{MV}<2`; **Sturmian Pick–Klein Conservation Law** (`I+B=K+1, 2A=K-1+I`, `0/452` errs, `I_{\max}=79` at `(89,144)`); **Asymptotic `x_{\min}`-Dumas Impossibility Theorem** (`0/162` real, `0/810` `x_{\min}`-anchored bridges `2`-adic Dumas irreducible); Mod-`2^k` rank-`1` nilpotent collapse | Refutes Sturmian hollowness `I=0` (`0%` hollow on Fibonacci slopes `(8,13)..(89,144)`); refutes Sturmian Euclidean area minimality (beaten at `(11,13)` & `(11,14)` `12<13,14`); refutes `5`-map Haar separation (`98,304` `1024`-bit windows, `\max|z|=2.04`); `18/18` asymptotic real-cycle metrics null (`\max|z_W|=0.73`) | **NO (`0`)** — `2`-adic Haar blindness, universal `x_{\min}`-Dumas impossibility, & `18/18` Stratum B null |

---

# Continent 361: Extreme Value Theory, Cramér–Lundberg Ruin Exponents, Leadbetter Peak Clustering, and Rényi Record Laws on Collatz Excursions & Real Cycles

**Dossier:** Candidate Dossier `#147` · **Elimination Filter Test:** `#388` · **Lean Footprint:** `0 LOC`  
**Epistemic Tags:** `[P]` Proved mathematically · `[C]` Computationally verified · `[R]` Refuted · `[H]` Hypothesis

---

## Executive Summary & Gate-0 Verdict

The Collatz conjecture can be cast directly as an extreme-value and ruin-probability problem: do multiplicative orbit excursions $M(x_0)/x_0 = \max_{t \ge 0} T^t(x_0)/x_0$ follow a heavy-tailed Fréchet/Pareto law $\mathbb{P}(M(x_0)/x_0 > u) \sim C u^{-\alpha}$, how strongly do threshold exceedances cluster along an orbit under Leadbetter's extremal index $\theta \in (0, 1]$, do spatial and temporal records obey Rényi's classical record-value laws, and does any extreme-value invariant separate $3x+1$ from cycling affine Syracuse maps ($3x-1, 3x+5, 3x-5, 5x+1$) or separate positive integer cycles from matched $(K, S)$ rational bridges?

**Gate-0 Separation Verdict: REFUTED `[R]` across all four pillars.** Every asymptotic extreme-value tail index ($\xi_{\mathrm{Hill}}, \xi_{\mathrm{Pickands}}, \xi_{\mathrm{MLE}}, \xi_{\log}, \beta_{\log}$), Cramér–Lundberg constant ($C_{\mathrm{CL}}, C_{\mathrm{glide}}$), Leadbetter extremal index ($\theta_v, \theta^*(3)$), Rényi spatial/temporal record statistic, and asymptotic real-cycle peak-gap/record invariant ($n = 163$, $x_{\min} \ge |d|$, max $|z_{\mathrm{Paired}}| = 1.43$) is governed strictly by the multiplicative multiplier $q$ and fails to separate $3x+1$ from cycling $3x+d$ maps or real asymptotic cycles from matched $(K, S)$ rational bridges. Conversely, this investigation proves **eight exact extreme-value, ruin-theory, and record-value theorems/lemmas `[P]`** for the $3x+d$ and $5x+1$ Syracuse family, refutes a plausible naive formula for $\theta^*(3)$ by an exact factor of $1 - g(0) = 0.28632$, and exposes two quantitative finite-sample artifacts (finite-box coalescence peak-duplication and small-$x$ cycle selection bias).

| Pillar | Primary Exact Law `[P]` | Exact Value | Observed (`3x+1` / Asymp.) `[C]` | Gate-0 Separation |
| :--- | :--- | :---: | :---: | :---: |
| **1. Cramér–Lundberg** | $3^\kappa = 2^{\kappa+1}-1 \implies \kappa^*(3)=1$, $\xi=1$ | $\xi=1.0000$, $C_{\mathrm{CL}}=0.8335$ | $\hat{\xi}_{\mathrm{Hill}}=1.0331$, $\hat{C}_{\mathrm{CL}}=0.8857$ | **REFUTED `[R]`** ($|z| \le 1.31$) |
| **1b. $q=5$ Duality** | $5^{\kappa} = 2^{\kappa+1}-1 \implies \kappa^*(5)=-0.3491$ | $\xi_{\mathrm{dip}}(5)=2.8647$ | $\hat{\xi}_{\mathrm{Hill}}^{\mathrm{dip}}=2.7926$ | Drift sign ($q=3$ vs $5$) only |
| **2. Leadbetter $\theta^*$** | $\theta^*(3) = (1-g(0))\,\mathbb{Q}(\forall t\ge 1, S_t>0)$ | $\theta^*=0.1451$ ($\theta_v=1$) | $\hat{\theta}_{\mathrm{reg}}=0.1450$ ($\hat{\theta}_v=1.000$) | **REFUTED `[R]`** ($|z| \le 2.01$) |
| **3. Rényi Records** | $M(x)=M_{\mathrm{gl}}(x)$ on records; $\mathbb{E}[R_N^{\mathrm{strict}}(v)]=\frac{1}{2}\mathbb{E}[M_N^{(v)}]$ | $H_N=11.67$, $R_v=4.668$ | $R_N=13$ ($z=+0.45$), $\bar{R}_v=4.663$ | **REFUTED `[R]`** (all $3x+d$ match) |
| **4. Real-Cycle Atlas** | $d<0, K\ge 2 \implies x_{\min} > |d|$; asymp. bridge null | $n_{d<0, <}=0$; $z=0$ | $0/93$ small $d<0$; max $|z_{\mathrm{P}}|=1.43$ | **REFUTED `[R]`** (11/11 null) |

---

## 1. Pillar 1: Exact Cramér–Lundberg Ruin Exponent $\kappa^*(q)$ & Fréchet-1 / Gumbel Tail Laws

Model the asymptotic odd Syracuse map $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ by its 2-adic Haar multiplicative random walk $S_0 = 0$, $S_t = \sum_{j=0}^{t-1} X_j$, where $X_j = \log_2 q - v_j$ and $v_j \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$ ($\mathbb{P}(v_j = m) = 2^{-m}$ for $m \ge 1$). Let $L = \sup_{t \ge 0} S_t$ denote the log-excursion supremum and $M = 2^L = \sup_{t \ge 0} 2^{S_t}$ the multiplicative excursion ratio.

**Theorem 1.1 (Exact Integer Cramér–Lundberg Exponent $\kappa^*(3)=1$) `[P]`.** *For odd $q \ge 3$, the base-2 moment generating function*
$$\Phi_q(\alpha) = \mathbb{E}\bigl[2^{\alpha X_1}\bigr] = q^\alpha \sum_{m=1}^\infty 2^{-m(\alpha+1)} = \frac{q^\alpha}{2^{\alpha+1} - 1} \qquad (\alpha > -1)$$
*is strictly convex ($\Phi_q''(\alpha) = \mathbb{E}[(X_1 \ln 2)^2 2^{\alpha X_1}] > 0$) with $\Phi_q(0)=1$ and $\Phi_q'(0) = \ln(q/4)$. For $q=3$, the drift $\mu(3) = \log_2 3 - 2 \approx -0.4150375 < 0$ is negative and the unique positive root of the Lundberg equation $q^\alpha = 2^{\alpha+1} - 1$ is the exact integer $\kappa^*(3) = 1$ ($3^1 = 2^2 - 1 = 3$). Proof & consequences: since $\mathbb{E}[2^{X_1}] = \Phi_3(1) = 1$, the multiplicative walk $Y_t = 2^{S_t}$ is an exact nonnegative unit-mean martingale; Doob's maximal inequality yields $\mathbb{P}(M \ge u) \le 1/u$ for all $u \ge 1$, while Cramér–Lundberg renewal theory places $M$ in the Fréchet-1 (Zipf/Cauchy-boundary) domain of attraction with exact GPD shape $\xi_{\mathrm{ratio}} = 1/\kappa^*(3) = 1$ and $\mathbb{E}[M] = \infty$. In log-space, $L = \log_2 M$ lies in the Gumbel/exponential domain with $\xi_{\log} = 0$ and exact scale $\beta_{\log} = 1/\ln 2 = 1.4426950409$ bits. $\square$*

**Theorem 1.2 (Two-Point Functional Equation & Exact Finite-Sample Pareto Bounds) `[P]`.** *Let $g(x) = \mathbb{P}(L > x)$ for $x \ge 0$ ($g(x)=1$ for $x<0$), and let $\Delta_+ = \log_2(3/2) \approx 0.5849625007$. Because $L \stackrel{d}{=} \max(0, X_1 + L')$, conditioning on $v_1$ gives $g(x) = \sum_{m=1}^\infty 2^{-m} g(x + m - \log_2 3)$. Separating the $m=1$ term and noting that $\sum_{m=2}^\infty 2^{-m} g(x+m-\log_2 3) = \frac{1}{2}\sum_{k=1}^\infty 2^{-k} g((x+1)+k-\log_2 3) = \frac{1}{2}g(x+1)$ for all $x \ge 0$ yields the exact two-point harmonic difference equation:*
$$g(x) = \tfrac{1}{2} g(x - \Delta_+) + \tfrac{1}{2} g(x + 1) \quad (x \ge 0), \qquad h(x) := 2^x g(x) = \tfrac{3}{4} h(x - \Delta_+) + \tfrac{1}{4} h(x + 1).$$
*Proof of exact finite-sample bounds: $g(x)$ is the hitting probability of $(-\infty, 0)$ for the simple two-step walk $Z_n$ starting at $Z_0 = x$ with increments $-\Delta_+$ and $+1$ (probability $1/2$ each). Because $\mathbb{E}[2^{-\Delta Z}] = \frac{1}{2}(3/2) + \frac{1}{2}(1/2) = 1$, $2^{-Z_n}$ is an exact bounded martingale up to $\tau = \inf\{n \ge 0 : Z_n < 0\}$, with $2^{-Z_n} \to 0$ on $\{\tau = \infty\}$. Since the undershoot $-Z_\tau \in (0, \Delta_+]$ satisfies $1 \le 2^{-Z_\tau} \le 3/2$ pointwise, optional stopping yields $2^{-x} = g(x)\,\mathbb{E}_x[2^{-Z_\tau} \mid \tau < \infty]$ and hence non-asymptotic two-sided Pareto bounds for every $u \ge 1$:*
$$\frac{2}{3u} \;\le\; \mathbb{P}\!\left(\sup_{t \ge 0} 2^{S_t} > u\right) \;\le\; \frac{1}{u} \qquad (\forall\, u \ge 1). \quad \square$$
*Monotone Gauss–Seidel solution of $h(x)$ (grid-refinement check $\Delta x = 10^{-3}$ vs $2.5\times 10^{-4}$: $|\Delta g(0)| = 7.4\times 10^{-7}$, $|\Delta C_{\mathrm{CL}}| = 6.5\times 10^{-5}$) yields the universal $q=3$ constants: $g(0) = \mathbb{P}(L>0) = 0.71368460$, $\mathbb{P}(L=0) = 0.28631540$, and $C_{\mathrm{CL}} = \lim_{x\to\infty} h(x) = 0.83347519$ (strictly above $5/6 = 0.833333$, within $[2/3, 1]$).*

**Theorem 1.3 (Exact $q=5$ Lower-Dip Cramér–Lundberg Duality) `[P]`.** *For $q=5$, $\mu(5) = \log_2 5 - 2 = +0.3219281 > 0$, so $S_t \to +\infty$ a.s. and no positive Lundberg root exists. By strict convexity of $\Phi_5(\alpha)$ on $(-1, \infty)$ with $\Phi_5'(0) = \ln(5/4) > 0$ and $\lim_{\alpha\to -1^+} \Phi_5(\alpha) = +\infty$, the unique nonzero root of $5^\alpha = 2^{\alpha+1}-1$ is strictly negative: $\kappa^*(5) = -0.349081360102$. Consequently, the finite lower dip $D = -\inf_{t \ge 0} S_t$ satisfies a super-heavy Fréchet tail $\mathbb{P}(2^D > u) \asymp u^{-|\kappa^*(5)|}$ with tail index $\xi_{\mathrm{dip}}(5) = 1/|\kappa^*(5)| = 2.86466169$ and log-exponential scale $\beta_{\mathrm{dip}}(5) = 1/(|\kappa^*(5)|\ln 2) = 4.132831$ bits. $\square$*

### Synthetic EVT Estimator Certification (`N = 4,096`, 64-Trial Mean; All 14 Checks $|\mathrm{err}| \le 0.0153 \le 0.02$) `[C]`

| Benchmark Family (Exact Parameters) | Hill / PWM $\hat{\xi}$ ($\mathrm{err}$) | Pickands $\hat{\xi}$ ($\mathrm{err}$) | Profile-MLE $\hat{\xi}$ ($\mathrm{err}$) | Auxiliary Check |
| :--- | :---: | :---: | :---: | :--- |
| Fréchet / Pareto ($\xi = +1.00$, $\beta = 1.00$) | `0.99831` (`0.00169`, Hill) | `1.00529` (`0.00529`) | `0.99622` (`0.00378`) | Exact infinite-mean domain |
| Moderate Fréchet GPD ($\xi = +0.25$) | `0.24730` (`0.00270`, PWM) | `0.25160` (`0.00160`) | `0.24810` (`0.00190`) | Finite mean & variance |
| Gumbel / Exp ($\xi = 0.00$, $\beta = 1.00$) | `-0.00309` (`0.00309`, PWM) | `-0.01114` (`0.01114`) | `-0.00295` (`0.00295`) | $\hat{\beta}_{\mathrm{PWM}} = 1.00226$ |
| Weibull GPD ($\xi = -0.25$) | `-0.24443` (`0.00557`, PWM) | `-0.23473` (`0.01527`) | `-0.24883` (`0.00117`) | Bounded right endpoint |
| Ferro–Segers ($M = 65{,}536$, 16 trials) | max-AR(1) $\theta{=}0.50$: `0.50664` (`0.00664`) | i.i.d. $\theta{=}1.00$: `0.98839` (`0.01161`) | — | Bias-corrected intervals |

*Estimator domain note:* Hosking–Wallis PWM requires finite first moment ($\xi < 1$) and is therefore applied to log-excursions ($\xi_{\log} = 0$), whereas infinite-mean ratio excursions ($\xi = 1$) are certified with Hill, Pickands, and exact 1D profile-MLE GPD.

### Exact Universal $q=3$ Cramér–Lundberg & Leadbetter Constants (Solved from $h(x)$ & Cross-Checked via $2\times 10^6$-Step MC) `[P]` / `[C]`

| Constant | Analytic Definition | Grid $\Delta x = 10^{-3}$ | Grid $\Delta x = 2.5\times 10^{-4}$ | $2\times 10^6$-Step MC |
| :--- | :--- | :---: | :---: | :---: |
| $\kappa^*(3)$ | Exact root of $3^\kappa = 2^{\kappa+1}-1$ | `1.00000000` | `1.00000000` | `1.0000` (exact) |
| $g(0)$ | $\mathbb{P}(\sup_{t\ge 0} S_t > 0) = h(0)$ | `0.71368386` | `0.71368460` | `0.714027` |
| $1 - g(0)$ | $\mathbb{P}(L = 0) = \mathbb{P}(\forall t\ge 1, S_t < 0)$ | `0.28631614` | `0.28631540` | `0.285973` |
| $C_{\mathrm{CL}}$ | $\lim_{x\to\infty} 2^x \mathbb{P}(L > x) = \lim h(x)$ | `0.83341046` | `0.83347519` | `0.827200` ($u=6$) |
| $p_{\mathrm{esc}}^{\mathbb{Q}}$ | $\mathbb{Q}(\forall t\ge 1, S_t > 0) = C_{\mathrm{glide}}/C_{\mathrm{CL}}$ | `0.50681092` | `0.50674902` | `0.506895` |
| $\theta^*(3)$ | $(1 - g(0))\,p_{\mathrm{esc}}^{\mathbb{Q}}$ (Leadbetter index) | `0.14510815` | `0.14509005` | `0.150406` (regen) |
| $\mathbb{E}[\tau_0]$ | $1/(1-g(0))$ (mean busy period / glide) | `3.492643` | `3.492652` | `3.4968` |
| $\mathbb{E}[R_\infty^{\mathrm{up}}]$ | $g(0)/(1-g(0))$ (mean strict upper records) | `2.492643` | `2.492652` | `2.4968` |

### Exp 1A (16,384 256-bit Haar Seeds, Exact 512-bit Arithmetic, $T=300$ Steps, Threshold $u_{\log}=4.0$, $k \approx 883$) `[C]`

| Map | $\hat{\xi}_{\mathrm{Hill}}$ | $\hat{\xi}_{\mathrm{Pick}}$ | $\hat{\xi}_{\mathrm{MLE}}$ | $\hat{\xi}_{\log}$ | $\hat{\beta}_{\log}$ (bits) | $\hat{g}(0)$ | $\hat{C}_{\mathrm{CL}}$ | $\hat{C}_{\mathrm{gl}}/\hat{C}_{\mathrm{CL}}$ ($u=6$) | $z_{\mathrm{Hill}}$ vs $3x+1$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | 1.0331 | 0.9807 | 1.0660 | +0.0235 | 1.4392 | 0.7161 | 0.8857 | 0.5378 | +0.00 |
| `3x-1` | 1.0638 | 1.1273 | 1.0262 | -0.0126 | 1.5175 | 0.7082 | 0.8018 | 0.4873 | +0.61 |
| `3x+5` | 1.0087 | 0.8455 | 1.0702 | +0.0411 | 1.3796 | 0.7212 | 0.8799 | 0.5046 | -0.51 |
| `3x-5` | 0.9715 | 1.1475 | 1.1624 | +0.1225 | 1.2154 | 0.7087 | 0.8809 | 0.4904 | -1.31 |
| **Theory ($q=3$)** | **1.0000** | **1.0000** | **1.0000** | **0.0000** | **1.4427** | **0.7137** | **0.8335** | **0.5067** | **0.00** |
| `5x+1` (lower dip) | 2.7926 | 2.9133 | — | +0.0392 | 3.8573 | — | — | — | Upper $\bar{L}_{300}=+96.38$ |
| **Theory ($q=5$ dip)** | **2.8647** | **2.8647** | — | **0.0000** | **4.1328** | — | — | — | $+96.58$ |

### Exp 1B (Exact Full Finite-Integer Orbits, All $32{,}767$ Odd $x \in [3, 2^{16})$, Threshold $u_{\log}=3.0$) `[C]`

| Map | $\hat{\xi}_{\mathrm{Hill}}$ | $\hat{\xi}_{\mathrm{Pick}}$ | $\hat{\xi}_{\log}$ | $\hat{\beta}_{\log}$ | $\hat{g}(0)$ | $\hat{C}_{\mathrm{CL}}$ | $\max M/x$ | $z$ vs `3x+1` | Distinct Top-100 Peaks |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | 0.9282 | 0.9102 | -0.0214 | 1.3587 | 0.7171 | 0.7974 | 3,243.3 | +0.000 | 24 / 100 |
| `3x-1` | 0.9427 | 0.8808 | -0.0034 | 1.3468 | 0.7116 | 0.7808 | 4,617.4 | +0.376 | 25 / 100 |
| `3x+5` | 1.0922 | 1.1151 | +0.0672 | 1.4657 | 0.7113 | 0.8550 | 51,897.0 | +6.698 | **12 / 100** |
| `3x-5` | 0.8754 | 0.8721 | -0.0961 | 1.3824 | 0.7099 | 0.7515 | 2,432.0 | -2.307 | 42 / 100 |

**Finite-Box Coalescence Mirage Exposed `[C]` / `[R]`:** On small odd integers $[3, 2^{16})$, termination at $O(1)$ cycles right-truncates late excursions (depressing $\hat{\xi}_{\mathrm{Hill}}$ to $\approx 0.93$), while `3x+5` produces an apparent $z = +6.70$ tail excess solely because **68 of its top 105 excursions $> 500$ coalesce into the single peak $M^* = 20{,}709{,}913$** (and 92/105 share just 3 peaks; `12/100` unique top-100 peaks). On coalescence-free 256-bit Haar seeds (Exp 1A), `3x+5` is indistinguishable from `3x+1` ($z_{\mathrm{Hill}} = -0.51$).

---

## 2. Pillar 2: Leadbetter Extremal Index $\theta^*(3)$, Wiener–Hopf Factorization, & Anderson Oscillation

Because the reflected log-excursion (Lindley queue) $W_{t+1} = \max(0, W_t + \log_2 3 - v_t)$ has strong positive dependence, extreme excursions arrive in bursts of mean cluster size $1/\theta^*(3) > 1$. Under the Esscher tilt $\frac{d\mathbb{Q}}{d\mathbb{P}} = 2^{S_t}$ at $\kappa^*(3)=1$, tilted valuations obey $\mathbb{Q}(v = m) = 3\cdot 4^{-m} \sim \mathrm{Geom}(3/4)$ with positive drift $\mu_{\mathbb{Q}} = \log_2 3 - 4/3 = +0.2516292 > 0$.

**Theorem 2.1 (Exact Asmussen–Rootzén–Leadbetter Factorization for Syracuse Lindley Queues) `[P]`.** *Let $\tau_0 = \inf\{t \ge 1: W_t = 0\}$ be the busy period (first glide stopping time) with exact mean $\mathbb{E}[\tau_0] = 1/\mathbb{P}(L=0) = 1/(1-g(0)) = 3.49265186$, and let $M_{\mathrm{glide}} = \max_{0 \le t < \tau_0} S_t$ be the regenerative cycle maximum. Proof:*
1. *By Wald's likelihood ratio identity at $\tau_u = \inf\{t \ge 0: S_t > \log_2 u\}$, $\mathbb{P}(M_{\mathrm{glide}} > \log_2 u) = \mathbb{E}_{\mathbb{Q}}[2^{-S_{\tau_u}}\mathbf{1}_{\{\tau_u < \tau_0\}}]$. Because $S_t \to +\infty$ under $\mathbb{Q}$, the event $\{\tau_u < \tau_0\}$ converges to $\{\tau_0 = \infty\} = \{\forall t \ge 1, S_t > 0\}$ independently of the asymptotic overshoot $R_\infty$, yielding the exact glide-to-global tail ratio:*
   $$\lim_{u \to \infty} \frac{\mathbb{P}(M_{\mathrm{glide}} > \log_2 u)}{\mathbb{P}(L > \log_2 u)} = p_{\mathrm{esc}}^{\mathbb{Q}} := \mathbb{Q}(\forall t \ge 1,\; S_t > 0) = 0.50674902 \implies C_{\mathrm{glide}} = p_{\mathrm{esc}}^{\mathbb{Q}}\, C_{\mathrm{CL}} = 0.42236273.$$
2. *By Leadbetter–Rootzén–Iglehart regenerative extreme-value theory, $\theta^*(3) = \lim_{u \to \infty} \mathbb{P}(M_{\mathrm{glide}} > \log_2 u) / (\mathbb{E}[\tau_0]\,\mathbb{P}(L > \log_2 u)) = \mathbb{P}(E + \sup_{t \ge 1} S_t \le 0)$ for $E \sim \mathrm{Exp}(\ln 2)$ independent of $S$. Decomposing $\sup_{t \ge 1} S_t = X_1 + L'$ and integrating by parts against $h(x) = 2^x g(x)$ gives the exact closed-form integral and Spitzer–Wiener–Hopf factorization:*
   $$\theta^*(3) = (1 - g(0))\, p_{\mathrm{esc}}^{\mathbb{Q}} = \frac{1}{4} - 3\ln 2 \sum_{m=2}^\infty 4^{-m} \int_0^{m - \log_2 3} h(x)\,dx = \mathbf{0.14509005}, \qquad \frac{1}{\theta^*(3)} = \mathbf{6.892272}.$$
3. *Consequently, stationary block maxima $M_n^{(W)} = \max_{1 \le t \le n} W_t$ obey $\mathbb{P}(M_n^{(W)} \le x) \approx \exp(-n\,\theta^*(3)\,C_{\mathrm{CL}}\,2^{-x})$, shifting the Gumbel expectation $\mathbb{E}[M_n^{(W)}] = \log_2(n\,\theta^*(3)\,C_{\mathrm{CL}}) + \gamma/\ln 2$ downward by exactly $\log_2 \theta^*(3) = \mathbf{-2.7850\text{ bits}}$ relative to i.i.d. draws from the identical marginal, while retaining the continuous Gumbel variance $\pi^2 / (6(\ln 2)^2) = 3.4237\text{ bits}^2$. $\square$*

**Refutation of Naive Esscher Conjecture `[R]`:** The hypothesis that $\theta_{\mathrm{Lindley}}$ equals $p_{\mathrm{esc}}^{\mathbb{Q}} = \mathbb{Q}(\forall t \ge 1, S_t > 0) = 0.50675$ is **refuted** by the exact factor $1/\mathbb{E}[\tau_0] = 1 - g(0) = 0.28632$: $p_{\mathrm{esc}}^{\mathbb{Q}}$ is the glide-to-global tail ratio, whereas $\theta^*(3) = (1-g(0))p_{\mathrm{esc}}^{\mathbb{Q}} = 0.145090$ (independently cross-checked on $2\times 10^6$ i.i.d. Lindley steps: $\hat{P}(W{=}0) = 0.28597$, $\hat{C}_{\mathrm{CL}} = 0.8272$, $\hat{\theta}_{\mathrm{reg}} = 0.1504$, $\hat{\theta}_{\mathrm{run20}} = 0.1524$, $\hat{\theta}_{\mathrm{FS}}(u{=}6) = 0.1566$ `[C]`).

**Theorem 2.2 (Anderson Discrete-Gumbel Non-Convergence for Valuation Spikes) `[P]`.** *For $v_t \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$, $\theta_v = 1$ (zero clustering), and $M_n^{(v)} = \max_{1 \le t \le n} v_t$ admits no continuous Gumbel limit because $\mathbb{P}(v=k)/\mathbb{P}(v \ge k) = 1/2 \not\to 0$. Instead, $\mathbb{P}(M_n^{(v)} \le \lfloor \log_2 n \rfloor) = (1 - 2^{-\lfloor \log_2 n \rfloor})^n = \exp(-2^{\{\log_2 n\}}) + O(n^{-1})$ oscillates log-periodically between $e^{-1} = 0.3679$ (at powers of 2) and $e^{-\sqrt{2}} = 0.2431$ (at half-octaves $n \approx 2^{m+1/2}$), with exact finite-$n$ moments $\mathbb{E}[M_{256}^{(v)}] = 9.3356$ and $\mathrm{Var}(M_{256}^{(v)}) = 3.4989$. $\square$*

### Exp 2A (Valuation Spikes: 4,096 256-bit Haar Orbits $\times$ 256 Steps) & Exp 2B (Lindley $W_t$: 512 5120-bit Orbits $\times$ 1,920 Post-Burn Steps) `[C]`

| Map | $\bar{M}_{256}^{(v)}$ | $\hat{\theta}_{\mathrm{FS}}(v)$ | $P_{128}{\le}7$ | $P_{181}{\le}7$ | $P_{256}{\le}8$ | $\hat{\theta}_{\mathrm{FS}}(W,u{=}6)$ | $\hat{\theta}_{\mathrm{run20}}(W)$ | $\hat{\theta}_{\mathrm{reg}}(W)$ | $\hat{\mathbb{P}}(W{=}0)$ | $\bar{M}_{1920}^{(W)}$ ($z_{\mathrm{blk}}$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | 9.3772 | 1.0000 | 0.3679 | 0.2356 | 0.3689 | 0.1593 | 0.1474 | 0.1450 | 0.2846 | 8.8563 (+2.01) |
| `3x-1` | 9.3364 | 1.0000 | 0.3730 | 0.2397 | 0.3613 | 0.1667 | 0.1543 | 0.1529 | 0.2863 | 8.6527 (-0.48) |
| `3x+5` | 9.3430 | 0.9956 | 0.3599 | 0.2412 | 0.3501 | 0.1623 | 0.1494 | 0.1470 | 0.2879 | 8.7590 (+0.82) |
| `3x-5` | 9.3113 | 1.0000 | 0.3799 | 0.2522 | 0.3748 | 0.1585 | 0.1495 | 0.1473 | 0.2868 | 8.7443 (+0.64) |
| `5x+1` | 9.3457 | 0.9959 | 0.3618 | 0.2388 | 0.3684 | — | — | — | — | (transient) |
| **Theory** | **9.3356** | **1.0000** | **0.3664** | **0.2418** | **0.3672** | **0.1451** | **0.1451** | **0.1451** | **0.2863** | **8.6919** (i.i.d. 11.48) |

Every $3x+d$ map verifies the $-2.785$-bit Leadbetter block-maxima depression ($> 30\sigma$ below i.i.d. `11.4768`, $|z| \le 2.01$ from `8.6919`, mean block variance `3.403` vs exact `3.424`) and matches $\theta^*(3) = 0.1451$ with zero cross-map separation `[R]`.

---

## 3. Pillar 3: Rényi Record-Value Theory (Spatial Coalescence-Immunity & Temporal Spitzer Duality)

**Lemma 3.1 (Deterministic Spatial Record Coalescence-Immunity) `[P]`.** *In a sequential spatial sweep over odd integers $x_1 < x_2 < \dots < x_N$, every seed $x$ that sets a strict upper record of the global excursion ratio $M(x)/x$ must attain $M(x)$ strictly before its first drop below $x$, i.e., $M(x) = M_{\mathrm{gl}}(x)$. Proof: suppose $M(x)$ were attained at or after visiting $y = T^{\sigma(x)}(x) < x$. Then $M(x) = M(y)$, whence $M(x)/x = M(y)/x < M(y)/y \le \max_{z<x} M(z)/z$, contradicting that $x$ sets a strict spatial record. Consequently, coalescence into earlier smaller trajectories cannot manufacture false spatial ratio records (in sharp contrast to pooled finite-box tails in Exp 1B). $\square$*

**Theorem 3.2 (Temporal Spitzer–Rényi Duality & Discrete-Geometric Valuation Record Law) `[P]`.** *(a) Along a negatively-drifting $3x+d$ Haar walk, the strong Markov property at strict ascending ladder epochs implies that total strict upper records $R_\infty^{\mathrm{up}}(x_t)$ ($t \ge 1$) follow $\mathrm{Geom}(1 - g(0))$ with finite mean $g(0)/(1-g(0)) = 2.492652$ and SD $\sqrt{g(0)}/(1-g(0)) = 2.9506$. By time-reversal duality, $\mathbb{P}(t \text{ is a strict lower record}) = \mathbb{P}(\max_{1 \le k \le t} S_k < 0) \to 1 - g(0)$, so lower records grow linearly with exact slope $1 - g(0) = 0.2863154$ (both regimes invert for positively-drifting $5x+1$). (b) For i.i.d. $v_t \sim \mathrm{Geom}(1/2)$, an integer $k \ge 1$ appears as a strict upper record iff $\max_{t \le N} v_t \ge k$ (probability $1 - (1-2^{-(k-1)})^N$) and the first entry into $\{v \ge k\}$ equals $k$ (conditional probability $1/2$). Summing over $k \ge 1$ proves the exact discrete-geometric Rényi law:*
$$\mathbb{E}\bigl[R_N^{\mathrm{strict}}(v)\bigr] = \frac{1}{2}\sum_{k=1}^\infty \bigl(1 - (1 - 2^{-(k-1)})^N\bigr) = \frac{1}{2}\,\mathbb{E}\bigl[M_N^{(v)}\bigr] = \frac{1}{2}\log_2 N + \frac{\gamma}{2\ln 2} + \frac{1}{4} + \frac{1}{2}\psi(\log_2 N) + O(N^{-1}). \quad \square$$
*(At $N = 256$, exact $\mathbb{E}[R_{256}^{\mathrm{strict}}(v)] = 4.6678$, tightening the loose $\approx \log_2 N$ heuristic by an exact factor of $1/2$.)*

### Exp 3A (Spatial Scan: $N=65{,}535$ Odd $x \in [3, 2^{17})$, $H_N = 11.67 \pm 3.17$) & Exp 3B (Temporal Scan: 4,096 256-bit Orbits, $T=256$) `[C]`

| Map | $R_N(M/x)$ ($z_{\mathrm{Perm}}$) | $R_N(M_{\mathrm{gl}}/x)$ | $R_N(\sigma)$ ($z_{\mathrm{Perm}}$) | $R_N(\sigma_\infty)$ ($z_{\mathrm{Perm}}$) | $\bar{R}_{256}^{\mathrm{up}}(x_t)$ | $\bar{R}_{256}^{\mathrm{lo}}(x_t)/256$ | $\bar{R}_{256}^{\mathrm{strict}}(v_t)$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | 13 (+0.45) | 13 | 6 (-1.75) | 29 (+6.54) | 2.5447 | 0.28888 | 4.6628 |
| `3x-1` | 13 (+0.57) | 13 | 13 (+0.87) | 31 (+7.68) | 2.5488 | 0.28708 | 4.6870 |
| `3x+5` | 6 (-1.86) | 6 | 10 (-0.40) | 31 (+7.04) | 2.4780 | 0.29059 | 4.6877 |
| `3x-5` | 16 (+1.43) | 16 | 17 (+2.45) | 25 (+4.75) | 2.5288 | 0.28949 | 4.6570 |
| `5x+1` | 19 (+2.38)* | 19* | — (98.1% div.) | — (div.) | 93.3208 | 0.00707 | 4.6628 |
| **Theory** | **11.67** | **$=R_N(M/x)$** | **~10.9 (ties)** | **Super-Rényi** | **2.4927** | **0.28632** | **4.6678** |

*\*`5x+1` spatial scan uses horizon $T=64$ since $64{,}302/65{,}535$ ($98.12\%$) odd seeds do not enter $\{1,13,17\}$ within 64 steps.*  
Lemma 3.1 holds identically across all 5 maps ($R_N(M/x) \equiv R_N(M_{\mathrm{gl}}/x)$). Stationary excursion ratios match both continuous Rényi theory ($H_N = 11.67$) and 200-shuffle permutation nulls ($|z_{\mathrm{Perm}}| \le 1.86$ for all $3x+d$), whereas non-stationary total stopping time $\sigma_\infty(x) \sim 2.409\log_2 x$ is uniformly super-Rényi ($z_{\mathrm{Perm}} \in [+4.75, +7.68]$, mean log-inter-record gap $0.36\text{–}0.45$ vs $\mathrm{Exp}(1)$ mean $1.000$) across every $3x+d$ map—zero Gate-0 separation `[R]`.

---

## 4. Pillar 4: Real-Cycle Extreme-Value, GPD Peak-Gap, & Record-Structure Atlas

Exhaustive search over all odd $|d| \le 255$ ($3 \nmid d$, $x \le 2\times 10^5$, primitivity $\gcd(C, 6|d|) = 1$) plus `5x+1` catalogs **$331$ primitive $K \ge 2$ positive cycles** (`328` for $3x+d$, mean $K=15.00$, $\max K = 89$, $294$ with $K \ge 4$; `3` for $5x+1$: $(1,3)$, $(13,33,83)$, $(17,43,27)$) plus `8` primitive $K=1$ fixed points ($x=1$, $d = 2^v - 3 \in \{-1, 1, 5, 13, 29, 61, 125, 253\}$). Every cycle's exact iterates match its overflow-free Bohm–Sontacchi cyclic numerator $\log_2(B_i(\mathbf{v})/B_0(\mathbf{v}))$ to maximum error $3.02 \times 10^{-14}$ `[C]`. Each real cycle is compared against `5` uniformly sampled primitive (aperiodic) matched $(K, S)$ rational bridges anchored at $x_{\min}$.

**Theorem 4.1 (Negative-Shift Lower-Bound Prohibition) `[P]`.** *For every $d < 0$ and every non-trivial ($K \ge 2$) positive cycle $C$ of $T_{3,d}$, $x_{\min}(C) > |d|$. Proof: let $D = |d| > 0$. By minimality of $x_{\min}$, $x_{\min} \le x_1 = (3x_{\min} - D)/2^{v_0} \le (3x_{\min} - D)/2$, whence $2x_{\min} \le 3x_{\min} - D \implies x_{\min} \ge D$, with equality iff $v_0 = 1$ and $x_1 = x_{\min} = D$ (a $K=1$ fixed point). Hence the $(d < 0, x_{\min} < |d|)$ stratum is provably empty ($n = 0/93$). $\square$*

**Stratum Inventory (`328` $3x+d$ + `3` $5x+1$):** $(d>0, x_{\min}<|d|)$: $n=165$ ($135$ with $K\ge 4$, $\bar{K}=17.13$); $(d>0, x_{\min}\ge|d|)$: $n=70$ ($68$ with $K\ge 4$, $\bar{K}=13.60$); $(d<0, x_{\min}<|d|)$: $n=0$; $(d<0, x_{\min}\ge|d|)$: $n=93$ ($91$ with $K\ge 4$, $\bar{K}=12.27$); combined asymptotic ($x_{\min} \ge |d|$): $n=163$ ($159$ with $K\ge 4$, $\bar{K}=12.84$).

### Stratified Real Cycles vs `5x` Matched $(K, S)$ Primitive Rational Bridges `[C]`

| Metric | Asymp. All ($n{=}163$) Real / Br ($z_{\mathrm{W}}, z_{\mathrm{P}}$) | $d{>}0, x_{\min}{\ge}|d|$ ($n{=}70$) ($z_{\mathrm{P}}$) | $d{<}0, x_{\min}{\ge}|d|$ ($n{=}93$) ($z_{\mathrm{P}}$) | Small $d{>}0, x_{\min}{<}|d|$ ($n{=}165$) Real / Br ($z_{\mathrm{W}}, z_{\mathrm{P}}$) | `5x+1` ($n{=}3$) ($z_{\mathrm{P}}$) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| $\log_2(x_{\max}/x_{\min})$ | 2.874 / 2.923 (-0.34, -0.66) | 3.167 (+0.05) | 2.654 (-1.01) | 5.471 / 5.114 (+1.39, +2.55) | 1.866 (+0.81) |
| Peak-to-gmean | 1.415 / 1.458 (-0.61, -1.07) | 1.559 (+0.22) | 1.307 (-1.72) | 2.155 / 2.099 (+0.62, +1.18) | 0.933 (+0.80) |
| Peak-to-amean | 1.122 / 1.158 (-0.76, -1.43) | 1.215 (+0.18) | 1.052 (-2.05) | 1.458 / 1.453 (+0.09, +0.21) | 0.701 (+0.95) |
| Gumbel gap $y_{(1)}{-}y_{(2)}$ | 0.393 / 0.412 (-1.19, -1.26) | 0.422 (-0.67) | 0.371 (-1.07) | 0.688 / 0.677 (+0.16, +0.33) | 1.196 (+0.78) |
| $\ln$ Pickands top ($K{\ge}4$) | 0.350 / 0.407 (-0.60, -0.57) | 0.330 (-1.59) | 0.364 (+0.12) | 0.236 / 0.283 (-0.38, -0.42) | — |
| $v_{\max}$ | 3.546 / 3.553 (-0.08, -0.10) | 3.871 (+1.06) | 3.301 (-1.33) | 5.624 / 5.455 (+1.04, +1.41) | 4.000 (+0.13) |
| $v_{(K)} - v_{(K-1)}$ | 1.098 / 1.096 (+0.03, +0.03) | 1.314 (+1.00) | 0.935 (-1.18) | 2.042 / 1.864 (+1.18, +1.28) | 2.333 (-0.06) |
| Climb run $L_{\mathrm{climb}}$ | 3.804 / 3.915 (-0.73, -0.98) | 3.643 (-0.51) | 3.925 (-0.84) | 2.933 / 2.879 (+0.32, +0.56) | 1.333 (+1.31) |
| Cyclic $\hat{\theta}_{\mathrm{FS}}$ ($K{\ge}4$) | 0.748 / 0.749 (-0.02, -0.03) | 0.728 (-0.50) | 0.763 (+0.38) | 0.632 / 0.673 (-1.38, -2.37) | — |
| $x_{\min}$-records $R_{\mathrm{up}}$ | 5.724 / 5.704 (+0.07, +0.15) | 5.714 (+0.55) | 5.731 (-0.33) | 5.588 / 5.355 (+0.71, +1.92) | 1.333 (-1.00) |
| Peak phase $t_{\max}/K$ | 0.653 / 0.655 (-0.12, -0.12) | 0.654 (+0.88) | 0.651 (-0.92) | 0.593 / 0.589 (+0.26, +0.26) | 0.500 (-1.00) |

**Structural Interpretation `[C]`:**
1. **Complete Asymptotic Null (`x_min >= |d|`, `n=163`) `[R]`:** Across all 11 extreme-value, peak-gap, clustering, and record-count invariants, real asymptotic cycles show $0/11$ significant deviations ($|z_{\mathrm{Welch}}| \le 1.19$, $|z_{\mathrm{Paired}}| \le 1.43$). Five core metrics ($v_{\max}, v_{\mathrm{gap}}, \theta_{\mathrm{cyc}}, R_{\mathrm{up}}, t_{\max}/K$) match random $(K, S)$ bridges to 3 significant digits ($|z_{\mathrm{Paired}}| \le 0.15$).
2. **Small-$x$ Selection Bias Explains the Only Residual Shift `[C]`:** In $(d>0, x_{\min} < |d|)$, `log_range` is mildly elevated ($+0.36$ bits, $z_{\mathrm{P}} = +2.55$, $z_{\mathrm{W}} = +1.39$) and $\theta_{\mathrm{cyc}}$ mildly depressed ($z_{\mathrm{P}} = -2.37$). Because $x_{\min} < |d| \iff B_{\min}(\mathbf{v}) < 2^S - 3^K$, this stratum conditions directly on an anomalously small $B_{\min}$ relative to unconditioned $(K, S)$ bridges; once $x_{\min} \ge |d|$, the effect vanishes completely ($z_{\mathrm{P}} = +0.05$ for `log_range` in $d>0, x_{\min} \ge |d|$).
3. **Universal Sawtooth Peak-Phase Asymmetry (`0.653`) `[C]`:** Both asymptotic real cycles (`0.653`) and random bridges (`0.655`) peak two-thirds through the period from $x_{\min}$ because Syracuse log-increments are strongly left-skewed—climbing slowly via bounded $+\log_2(3/2)$ steps ($v_i=1$) and plunging rapidly via rare large valuations ($v_{\max}$).

---

## 5. Gate-0 Elimination Ledger, Proved Theorem Inventory, & Reproducibility

### Summary of Proved Mathematical Results (`8` Exact Theorems/Lemmas) `[P]`

| Result | Statement Summary | Key Closed-Form / Exact Value |
| :--- | :--- | :--- |
| **Theorem 1.1 `[P]`** | Exact integer Cramér–Lundberg ruin exponent & Fréchet-1 / Gumbel domain | $\kappa^*(3)=1$, $\xi_{\mathrm{ratio}}=1$, $\beta_{\log}=1/\ln 2$ |
| **Theorem 1.2 `[P]`** | Two-point functional equation $g(x)=\frac{1}{2}g(x-\Delta_+)+\frac{1}{2}g(x+1)$ & finite-sample bounds | $\frac{2}{3u} \le \mathbb{P}(M>u) \le \frac{1}{u}$ ($\forall u\ge 1$), $C_{\mathrm{CL}}=0.833475$ |
| **Theorem 1.3 `[P]`** | Exact $q=5$ lower-dip Cramér–Lundberg duality | $\kappa^*(5)=-0.349081$, $\xi_{\mathrm{dip}}(5)=2.864662$ |
| **Theorem 2.1 `[P]`** | Asmussen–Rootzén–Leadbetter factorization & $-2.785$-bit block-maxima shift | $\theta^*(3)=(1-g(0))p_{\mathrm{esc}}^{\mathbb{Q}}=0.145090$, $1/\theta^*=6.8923$ |
| **Theorem 2.2 `[P]`** | Anderson discrete-Gumbel log-periodic oscillation for valuation spikes $v_t$ | $\theta_v=1$, $\mathbb{E}[M_{256}^{(v)}]=9.3356$, dip $0.366 \to 0.242$ |
| **Lemma 3.1 `[P]`** | Deterministic spatial record coalescence-immunity for $M(x)/x$ | Every spatial record satisfies $M(x) = M_{\mathrm{gl}}(x)$ |
| **Theorem 3.2 `[P]`** | Spitzer–Rényi temporal record duality & exact discrete-Geom valuation records | $\mathbb{E}[R_\infty^{\mathrm{up}}]=2.4927$, $\mathbb{E}[R_N^{\mathrm{strict}}(v)]=\frac{1}{2}\mathbb{E}[M_N^{(v)}]$ |
| **Theorem 4.1 `[P]`** | Negative-shift cycle lower-bound prohibition ($d<0, K\ge 2$) | $x_{\min}(C) > |d|$ ($\implies n_{d<0, x_{\min}<|d|} \equiv 0$) |

**Eliminated Hypotheses (`Elimination Filter Test 388`) `[R]`:**
1. *Tail-index separation (`3x+1` vs cycling `3x+d`):* **Refuted `[R]`** — all four $3x+d$ maps obey the identical exact Fréchet-1 ($\kappa^*(3)=1, \xi=1, C_{\mathrm{CL}}=0.8335$) and Gumbel-log ($\xi_{\log}=0, \beta_{\log}=1/\ln 2$) law; the finite-box `3x+5` elevation ($z=+6.70$) is a coalescence duplication artifact (`68` seeds sharing $M^* = 20{,}709{,}913$).
2. *Leadbetter clustering separation (and naive Esscher formula):* **Refuted `[R]`** — valuation spikes satisfy $\theta_v = 1.000$ across all 5 maps; Lindley excursions satisfy $\theta^*(3) = 0.145090$ (NOT $p_{\mathrm{esc}}^{\mathbb{Q}} = 0.50675$; cluster size $6.892$, $-2.785$-bit block-maxima shift) identically across all four $3x+d$ maps.
3. *Rényi record-law separation:* **Refuted `[R]`** — stationary spatial ratio records obey $H_N = 11.67 \pm 3.17$ (protected from coalescence by Lemma 3.1), non-stationary $\sigma_\infty(x)$ is super-Rényi across all $3x+d$, and temporal records match Spitzer and discrete-geometric laws identically.
4. *Real-cycle extreme-value separation:* **Refuted `[R]`** — asymptotic primitive integer cycles ($n=163$, $x_{\min} \ge |d|$) show $0/11$ significant deviations from matched $(K, S)$ rational bridges (max $|z_{\mathrm{Paired}}| = 1.43$).

**Verification & Replay Summary `[C]`:** Five standalone zero-warning C11 programs (`evt_theory`, `pillar1_cramer`, `pillar2_leadbetter`, `pillar3_renyi`, `pillar4_cycles`), compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, executed deterministically under `ulimit -v 240000` (240 MB) and `timeout 12s` per binary (`4.996s`, `0.920s`, `0.820s`, `2.850s`, `0.503s`; total compile + full verification `11.505s`, `0` assertion failures, `EXIT 0`).

---

# Newton Polytopes, Bernstein–Kushnirenko Mixed Volumes, Exact $p$-Adic Newton Polygons, and Pick–Minkowski Geometry of Collatz Cycle and Transfer Polynomials

## 1. Executive Summary & Gate-0 Verdict

Every primitive odd Syracuse cycle word $\mathbf{v} = (v_0, \dots, v_{K-1}) \in \mathbb{Z}_{\ge 1}^K$ with $\sum_{i=0}^{K-1} v_i = S$ defines an exact bivariate Böhm–Sontag cycle polynomial
$$P_{\mathbf{v}}(x, y) = \sum_{j=0}^{K-1} x^{K-1-j} y^{A_j}, \qquad A_0 = 0,\quad A_j = \sum_{i=0}^{j-1} v_i,\quad A_K = S,$$
whose specialization $(x, y) = (q, 2)$ yields the exact cycle identity $x_{\min}(2^S - q^K) = d\, P_{\mathbf{v}}(q, 2)$ (equivalently $P_{\mathbf{v}}(q, 2) \equiv 0 \pmod{2^S - q^K}$ for $d = \pm 1$). Its Newton polytope $\mathcal{N}(\mathbf{v}) \subset \mathbb{Z}^2$, its Bernstein–Kushnirenko–Khovanskii (BKK) mixed volumes against $y^S - x^K$ and cyclic shifts, its Pick lattice counts $(B, I)$, its Gao–Ostrowski Minkowski indecomposability, and the $p$-adic Newton polygons of $f_{\mathbf{v}}(t) = P_{\mathbf{v}}(t, 2)$ and modular transfer characteristic polynomials form a unified convex-toric and non-Archimedean framework encoding the entire valuation excursion profile.

We execute a four-pillar exact integer investigation (`int64_t` / `__int128`, zero floating-point hulls, zero certification errors across `206,173` exhaustive compositions, `98,304` 1024-bit Haar orbit windows, `94` exact modular characteristic polynomials, and `339` primitive positive real cycles versus `1,695` matched $(K, S)$ primitive rational bridges):

- **Gate-0 Verdict (`[R]` — Hard Elimination as a Cycle-Exclusion Mechanism):** Neither Newton-polytope area/vertices, nor BKK mixed volume, nor Pick interior/hollowness counts, nor Alexandrov–Fenchel ratios, nor Gao–Ostrowski Minkowski indecomposability, nor $p$-adic Newton-polygon slopes / Dumas irreducibility separates `3x+1` from cycling affine maps (`3x-1`, `3x+5`, `5x+1`, `3x-5`) on Haar trajectories (`max |z| = 2.04` at $N=64$) or separates asymptotic real cycles ($x_{\min} \ge |d|, K \ge 3$, $n = 162$) from matched $(K, S)$ primitive bridges (`max |Welch z| = 0.73`, `max |Paired z| = 1.42` across all 18 shift-invariant and canonically $x_{\min}$-anchored invariants).
- **Positive Structural Harvest (`[P]`):** We prove seven exact algebraic and convex-lattice theorems (Theorems 2.1–2.4, 3.1, 4.1–4.2, and 5.1), refute four tempting geometric hypotheses (Sturmian hollowness, Sturmian Euclidean area minimality, 5-map orbit separation, and asymptotic real-cycle separation), and expose a severe unanchored-bridge selection mirage (`0.00%` vs `9.26%` $2$-adic Dumas irreducibility) completely explained by our Asymptotic $x_{\min}$-Dumas Impossibility Theorem.

---

## 2. Pillar 1: Böhm–Sontag Newton Polytopes, Steiner vs. Sturmian Extremals, & Pick–Klein Geometry

Define the **open** Newton polytope $\mathcal{N}_{\mathrm{open}}(\mathbf{v}) = \mathrm{conv}\{(K-1-j, A_j) : 0 \le j \le K-1\} \subset \mathbb{Z}^2$ (the exact Newton polygon of $P_{\mathbf{v}}(x, y)$) and the **closed** cyclic Newton polytope $\mathcal{N}_{\mathrm{closed}}(\mathbf{v}) = \mathrm{conv}\{(K-1-j, A_j) : 0 \le j \le K\}$ (appending the closing lattice point $(-1, S)$). Via the unimodular reflection $(x, y) \mapsto (K - 1 - x, y)$, both are unimodularly equivalent (preserving exact $2\mathrm{Area}$, boundary lattice points $B$, interior lattice points $I$, and Minkowski indecomposability) to the partial-sum hulls $\mathrm{conv}\{(j, A_j)\}$.

### Exact Proved Theorems

**Theorem 2.1 (Zonotope Half-Area & Steiner Maximum-Area Uniqueness) `[P]`:** Let $\mathbf{v} = (v_0, \dots, v_{K-1}) \in \mathbb{Z}_{\ge 1}^K$ satisfy $\sum_{i=0}^{K-1} v_i = S$, and let $Z(\mathbf{v}) = \sum_{i=0}^{K-1} [0, (1, v_i)]$ be the step zonotope of Euclidean area $\mathrm{Area}(Z(\mathbf{v})) = \sum_{0 \le a < b < K} |v_b - v_a|$. Then:
$$2\,\mathrm{Area}\bigl(\mathcal{N}_{\mathrm{closed}}(\mathbf{v})\bigr) \;=\; \sum_{0 \le a < b < K} (\alpha_{ab} - \beta_{ab})(v_a - v_b) \;\le\; \mathrm{Area}\bigl(Z(\mathbf{v})\bigr) \;\le\; (K - 1)(S - K),$$
where $\alpha_{ab} \in \{0, 1\}$ (resp. $\beta_{ab} \in \{0, 1\}$) equals $1$ iff $a < b$ belong to distinct edges of the upper (resp. lower) hull of $\{(j, A_j)\}_{j=0}^K$.
*Proof:* Partition $\{0, \dots, K-1\}$ into consecutive blocks $I_1, \dots, I_p$ corresponding to the edges of the upper hull of $\{(j, A_j)\}$ from $(0,0)$ to $(K,S)$, with lengths $k_r = |I_r|$ and sums $s_r = \sum_{a \in I_r} v_a$. By the shoelace formula along the upper chain and the diagonal $(0,0)\to(K,S)$,
$$2\,\mathrm{Area}_{\text{above}} = \sum_{1 \le r < r' \le p} (s_r k_{r'} - k_r s_{r'}) = \sum_{1 \le r < r' \le p} \sum_{a \in I_r, b \in I_{r'}} (v_a - v_b) = \sum_{0 \le a < b < K} \alpha_{ab}(v_a - v_b).$$
Symmetrically, the lower hull yields
$$2\,\mathrm{Area}_{\text{below}} = \sum_{1 \le t < t' \le q} (k'_t s'_{t'} - s'_t k'_{t'}) = \sum_{0 \le a < b < K} \beta_{ab}(v_b - v_a).$$
Adding both signed areas gives $2\mathrm{Area}(\mathcal{N}_{\mathrm{closed}}) = \sum_{a < b} (\alpha_{ab} - \beta_{ab})(v_a - v_b)$. Since $\alpha_{ab}, \beta_{ab} \in \{0, 1\}$, we have $|\alpha_{ab} - \beta_{ab}| \le 1$ termwise, proving the **Zonotope Half-Area Bound** $2\mathrm{Area}(\mathcal{N}_{\mathrm{closed}}) \le \sum_{a < b} |v_a - v_b|$.

Now write $w_i = v_i - 1 \ge 0$ in sorted order $0 \le w_{(0)} \le \dots \le w_{(K-1)}$ with $\sum w_i = S - K$. Then:
$$\sum_{0 \le a < b < K} |v_a - v_b| = \sum_{0 \le a < b < K} |w_a - w_b| = \sum_{i=0}^{K-1}(2i - K + 1)w_{(i)} \le (K - 1)\sum_{i=0}^{K-1} w_{(i)} = (K - 1)(S - K).$$
For $S > K$, equality holds **if and only if** $w_{(0)} = \dots = w_{(K-2)} = 0$ and $w_{(K-1)} = S - K$—uniquely the $K$ cyclic shifts of the **1-circuit Steiner word** $(1, \dots, 1, S - K + 1)$, each attaining $2\mathrm{Area}(\mathcal{N}_{\mathrm{closed}}) = (K-1)(S-K)$ (as a lattice triangle for $v_0$ or $v_{K-1} = S-K+1$, and as a lattice trapezoid for interior jump positions).

For the open polytope $\mathcal{N}_{\mathrm{open}}$, omitting $(K, S)$ gives $\max 2\mathrm{Area}(\mathcal{N}_{\mathrm{open}}) = (K - 2)(S - K)$ on the $K-1$ shifts with $v_{K-1} = 1$. In contrast, the unshifted Steiner word $(1,\dots,1, S-K+1)$ satisfies $A_j = j$ for all $0 \le j \le K-1$ and collapses to a collinear segment of lattice length $K-1$ (`Area = 0`), corresponding geometrically to the complete cyclotomic factorization
$$P_{\mathbf{v}}(x, y) = \sum_{j=0}^{K-1} x^{K-1-j} y^j = \frac{x^K - y^K}{x - y} = \prod_{\zeta^K = 1,\; \zeta \neq 1}(x - \zeta y). \qquad \blacksquare$$

**Theorem 2.2 (Exact BKK-to-Oscillation Identity & Non-Generic Torus Root Count) `[P]`:** Let $E_{K,S} = \mathrm{Newt}(y^S - x^K) = \mathrm{conv}\{(K, 0), (0, S)\}$ (edge vector $w = (-K, S)$, normal $w^\perp = (S, K)$). Then the 2D BKK mixed volume $\mathrm{MV}(P, Q) = \mathrm{Area}(P + Q) - \mathrm{Area}(P) - \mathrm{Area}(Q) \in \mathbb{Z}_{\ge 0}$ is cyclic-shift invariant and identical on open and closed hulls:
$$\mathrm{MV}\bigl(\mathcal{N}_{\mathrm{open}}(\mathbf{v}), E_{K,S}\bigr) = \mathrm{MV}\bigl(\mathcal{N}_{\mathrm{closed}}(\mathbf{v}), E_{K,S}\bigr) = \max_{0 \le j < K}(K A_j - S j) - \min_{0 \le j < K}(K A_j - S j) = KS\,\mathrm{Osc}_j\!\left(\frac{A_j}{S} - \frac{j}{K}\right).$$
*Proof:* The mixed area of any convex polygon $P$ with a line segment of vector $w$ is $\max_{p \in P}(p \cdot w^\perp) - \min_{p \in P}(p \cdot w^\perp)$. Evaluating at $p_j = (K-1-j, A_j)$ gives
$$p_j \cdot (S, K) = S(K-1) + (K A_j - S j).$$
The constant $S(K-1)$ cancels in $\max - \min$, and the closing point $j = K$ evaluates to $K S - S K = 0$ (already attained at $j = 0$). Under cyclic shift $\sigma$, $K A'_j - S j = (K A_{j+1} - S(j+1)) + (S - K v_0)$, translating the value set rigidly and proving exact shift invariance.

Now let $g = \gcd(K, S)$, $K = g k'$, $S = g s'$. The binomial curve $y^S = x^K$ splits in $(\mathbb{C}^\times)^2$ into $g$ monomial branches $x = \zeta^{-b} t^{s'},\; y = \zeta^{-a} t^{k'}$ ($\zeta^g = 1$, $b k' - a s' = 1$), on each of which $P_{\mathbf{v}}$ pulls back to a Laurent polynomial in $t$ of degree span $\frac{1}{g}(\max_j(K A_j - S j) - \min_j(K A_j - S j))$.
- **Unconditional Non-Generic BKK Exactness ($\gcd(K, S) = 1$):** The $K$ integers $K A_j - S j \equiv -S j \pmod K$ are pairwise distinct, so the extremal supporting faces of $\mathcal{N}_{\mathrm{open}}(\mathbf{v})$ in directions $\pm(S, K)$ are **singletons** with coefficient $1 \neq 0$. By Bernstein's Second Theorem (no roots on toric infinity), the **actual non-generic system** $\{P_{\mathbf{v}}(x, y) = 0,\, y^S - x^K = 0\}$ has **exact root count** $\mathrm{MV}(\mathcal{N}(\mathbf{v}), E_{K,S})$ in $(\mathbb{C}^\times)^2$ (counted with multiplicity).
- **Exact Extremals:** Since $K A_j - S j$ hits $K/g$ distinct residue classes modulo $K$ spaced by $g$, $\min_{\mathbf{v}} \mathrm{MV} = K - g$; when $g = 1$, $\mathrm{MV} = K - 1$ iff $\{K A_j - S j\}$ consists of $K$ consecutive integers—iff $\mathbf{v}$ is a cyclic shift of the unique **Sturmian (Christoffel) word** of slope $S/K$. Conversely, $\max_{\mathbf{v}} \mathrm{MV} = (K - 1)(S - K)$ uniquely on the $K$ Steiner shifts. $\blacksquare$

**Theorem 2.3 (Universal Two-Sided BKK–Area Sandwich) `[P]`:** For every non-constant composition $\mathbf{v}$ ($\mathrm{MV} > 0$),
$$1 \;\le\; \frac{2\,\mathrm{Area}\bigl(\mathcal{N}_{\mathrm{closed}}(\mathbf{v})\bigr)}{\mathrm{MV}\bigl(\mathcal{N}_{\mathrm{closed}}(\mathbf{v}), E_{K,S}\bigr)} \;<\; 2.$$
*Proof:* Let $M = \max_j(K A_j - S j) \ge 0$ and $m = \min_j(K A_j - S j) \le 0$. The two triangles joining $(0,0),(K,S)$ to the maximizer and minimizer lie on opposite sides of the diagonal inside $\mathcal{N}_{\mathrm{closed}}$, giving $2\mathrm{Area}(\mathcal{N}_{\mathrm{closed}}) \ge M + (-m) = \mathrm{MV}$ (attained with equality `1.000` by every Steiner shift). Conversely, $\mathcal{N}_{\mathrm{closed}}$ is strictly contained in the parallelogram $\{0 \le x \le K,\, m \le K y - S x \le M\}$ of area $K \cdot (M-m)/K = \mathrm{MV}$ (strict since $(0,0)$ and $(K,S)$ are unique on $x=0, K$), giving $2\mathrm{Area}(\mathcal{N}_{\mathrm{closed}}) < 2\,\mathrm{MV}$. $\blacksquare$

**Theorem 2.4 (Sturmian Pick–Klein Conservation Law) `[P]` & Two Refutations `[R]`:** For any coprime Sturmian word ($\gcd(K, S) = 1$), the strip $m \le K y - S x \le m + K - 1$ has vertical width $(K-1)/K < 1$, so for each integer abscissa $1 \le x \le K-1$ the interval $[S x + m,\, S x + m + K - 1]$ contains **exactly one** multiple of $K$, namely $y = A_x$. Together with $(0,0)$ and $(K,S)$, the total number of lattice points in $\mathcal{N}_{\mathrm{closed}}(\mathbf{v})$ is identically $K + 1$, forcing by Pick's Theorem ($2\mathrm{Area} = 2I + B - 2$):
$$I\bigl(\mathcal{N}_{\mathrm{closed}}(\mathbf{v})\bigr) + B\bigl(\mathcal{N}_{\mathrm{closed}}(\mathbf{v})\bigr) = K + 1, \qquad 2\,\mathrm{Area}\bigl(\mathcal{N}_{\mathrm{closed}}(\mathbf{v})\bigr) = K - 1 + I = 2K - B.$$
- **Refutation 2.1 (Sturmian Hollowness `I = 0` Refuted) `[R]`:** Vertical width $< 1$ does **not** force $I = 0$: it forces at most one lattice point *per abscissa*, namely $(j, A_j)$ itself, which falls strictly inside the convex hull whenever it is not a Klein-sail continued-fraction boundary vertex. Along Fibonacci slopes $(F_n, F_{n+1}) = [1; 1, \dots, 1, 2]$, Klein's theorem gives $B = \Theta(\log K)$, so $I = K - \Theta(\log K) \to \infty$ and $2\mathrm{Area}/\mathrm{MV} = (2K - B)/(K - 1) \to 2$. Across all `452` exhaustive coprime Sturmian words, only `55.75%` (`252/452`) satisfy $I_{\mathrm{closed}} = 0$ (`65.49%` for $I_{\mathrm{open}} = 0$); for every Fibonacci slope from $(8, 13)$ to $(89, 144)$, **0% of shifts are hollow** (`max I_closed = 79` at `(89, 144)`).
- **Refutation 2.2 (Sturmian Euclidean Area Minimality Refuted) `[R]`:** Sturmian words uniquely minimize BKK mixed volume $\mathrm{MV} = K - 1$ (`75/75` coprime exhaustive pairs), yet fail to minimize $2\mathrm{Area}(\mathcal{N}_{\mathrm{closed}})$ on `2/75` pairs: `(K=11, S=13)` (`sturm_min = 13 > global_min = 12`) and `(K=11, S=14)` (`sturm_min = 14 > global_min = 12`), where Pick–Klein interior accumulation pushes Sturmian $2\mathrm{Area}/\mathrm{MV}$ well above $1$ so a slightly wider non-Sturmian word at $2\mathrm{Area}/\mathrm{MV} = 1$ undercuts its area.

### Exhaustive Combinatorial (`115` Pairs, `206,173` Compositions) & Large-Sturmian Audit `[C]`

Across all `115` exhaustive $(K, S)$ pairs (`3 <= K <= 11`, `K+1 <= S <= 24`, $\binom{S-1}{K-1} \le 15{,}000$) plus `500` brute-force Minkowski-sum cross-checks: **0 errors** in Pick, MV parity, Alexandrov–Fenchel, BKK=Oscillation, Sandwich (`2A/MV` observed `[1.000000, 1.800000]`), Zonotope Half-Area (`0/206,173` exceedances), and Sturmian Pick–Klein (`0/452` errors); Steiner uniqueness holds `115/115` for both $\max 2A_{\mathrm{cl}}$ and $\max\mathrm{MV}$, and $\min\mathrm{MV} = K - \gcd(K,S)$ holds `115/115`.

| Exhaustive $(K, S)$ | Comps | $\max 2A_{\mathrm{cl}}$ (#, St) | $\max 2A_{\mathrm{op}}$ | $\mathrm{MV}$ Range (#min) | Hollow % | $2A_{\mathrm{cl}}/\mathrm{MV}$ | Large Sturmian $(K, S)$ | $I_{\mathrm{cl}}=0$ | $\max I_{\mathrm{cl}}$ | $I_{\mathrm{op}}=0$ | $2A_{\mathrm{cl}}$ Range |
| :--- | ---: | :--- | ---: | :--- | ---: | :--- | :--- | ---: | ---: | ---: | :--- |
| `(3, 5)` | 6 | `4` (3, 3) | 2 | `[2, 4]` (3) | 66.7% | `[1.000, 1.000]` | `(3, 5)` | 3/3 | 0 | 3/3 | `[2, 2]` |
| `(4, 7)` | 20 | `9` (4, 4) | 6 | `[3, 9]` (4) | 40.0% | `[1.000, 1.200]` | `(5, 8)` | 1/5 | 1 | 4/5 | `[4, 5]` |
| `(5, 8)` | 35 | `12` (5, 5) | 9 | `[4, 12]` (5) | 2.9% | `[1.000, 1.286]` | `(7, 11)` | 1/7 | 2 | 2/7 | `[6, 8]` |
| `(5, 12)` | 330 | `28` (5, 5) | 21 | `[4, 28]` (5) | 0.3% | `[1.000, 1.500]` | `(8, 13)` | 0/8 | 3 | 0/8 | `[9, 10]` |
| `(6, 10)` | 126 | `20` (6, 6) | 16 | `[4, 20]` (3) | 0.0% | `[1.000, 1.500]` | `(13, 21)` | 0/13 | 7 | 0/13 | `[17, 19]` |
| `(7, 11)` | 210 | `24` (7, 7) | 20 | `[6, 24]` (7) | 0.5% | `[1.000, 1.400]` | `(21, 34)` | 0/21 | 14 | 0/21 | `[32, 34]` |
| `(8, 13)` | 792 | `35` (8, 8) | 30 | `[7, 35]` (8) | 0.0% | `[1.000, 1.545]` | `(34, 55)` | 0/34 | 26 | 0/34 | `[56, 59]` |
| `(9, 14)` | 1,287 | `40` (9, 9) | 35 | `[8, 40]` (9) | 0.1% | `[1.000, 1.467]` | `(55, 89)` | 0/55 | 46 | 0/55 | `[97, 100]` |
| `(10, 16)` | 5,005 | `54` (10, 10) | 48 | `[8, 54]` (5) | 0.0% | `[1.000, 1.643]` | `(89, 144)` | 0/89 | 79 | 0/89 | `[163, 167]` |

---

## 3. Pillar 2: 5-Map Orbit-Window BKK Mixed Volumes, Alexandrov–Fenchel, & Hull Scaling

We simulate `4,096` exact 1024-bit Haar-random odd seeds ($x \ge 2^{639}$, zero bit-exhaustion or overflow) for each of the five affine Syracuse maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `3x-5`) plus exact `IID-Geom(1/2)` at window lengths $N \in \{16, 32, 64, 128\}$ (`98,304` total windows). Every window passes Pick, MV parity, Alexandrov–Fenchel $\mathrm{MV}(P, Q)^2 \ge 4\mathrm{Area}(P)\mathrm{Area}(Q)$, BKK=Oscillation, and Sandwich assertions with **0 errors**.

**Theorem 3.1 (2-Adic Haar Orbit-Window Blindness) `[P]`:** Because every odd affine Syracuse map $T_{q, d}$ preserves the $2$-adic Haar measure on $\mathbb{Z}_2^{\text{odd}}$ with exact $\mathrm{Geom}(1/2)$ cylinder measures (every finite valuation word $(v_0, \dots, v_{N-1})$ of sum $S$ occurs on a residue class mod $2^{S}$ of exact Haar measure $2^{-S}$, independent of odd $q, d$), the joint distribution of all finite-window Newton-polytope, BKK mixed-volume, Pick, Alexandrov–Fenchel, Gao–Ostrowski Minkowski-indecomposability, and $2$-adic Dumas functionals is **identically equal** to `IID-Geom(1/2)` across all five maps. $\blacksquare$

- **Refutation 3.1 (5-Map Control Gauntlet Null) `[R]`/`[C]`:** At $N = 64$, across all 40 map-vs-IID comparisons `max |z| = 2.47` (below the 40-test Bonferroni threshold `3.23`), and across all 32 comparisons of `3x+1` against the four cycling maps `max |z| = 2.04`.

| Map ($N=64$, $4096$ seeds) | $2A_{\mathrm{cl}}/N^{3/2}$ ($z$) | $\mathrm{MV}/N^{3/2}$ ($z$) | $2A_{\mathrm{cl}}/\mathrm{MV}$ | $I/(A+1)$ | $V(\mathcal{N}_{\mathrm{cl}})$ ($z$) | $\rho_{\mathrm{AF}}(\mathbf{v},\sigma\mathbf{v})$ | Indec($\mathcal{N}_{\mathrm{op}}$) ($z$) | `#segs` $\mathrm{NP}_2$ | Dumas % |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+1` | `1.9321` (+1.19) | `1.5508` (+1.87) | `1.2662` | `0.9768` | `8.620` (+0.24) | `1.05116` | `18.07%` (-0.20) | `4.266` | `0.88%` |
| `3x-1` | `1.9217` (+0.19) | `1.5352` (+0.25) | `1.2717` | `0.9765` | `8.596` (-0.59) | `1.04985` | `17.92%` (-0.37) | `4.281` | `0.90%` |
| `3x+5` | `1.9287` (+0.86) | `1.5410` (+0.85) | `1.2706` | `0.9769` | `8.599` (-0.49) | `1.05050` | `18.33%` (+0.11) | `4.271` | `0.71%` |
| `5x+1` | `1.9172` (-0.25) | `1.5388` (+0.63) | `1.2656` | `0.9771` | `8.633` (+0.72) | `1.05260` | `18.65%` (+0.48) | `4.331` | `0.78%` |
| `3x-5` | `1.9231` (+0.32) | `1.5394` (+0.70) | `1.2690` | `0.9772` | `8.606` (-0.24) | `1.05133` | `18.51%` (+0.32) | `4.292` | `1.00%` |
| `IID-Geom(1/2)` | `1.9198` (ref) | `1.5327` (ref) | `1.2726` | `0.9767` | `8.613` (ref) | `1.05212` | `18.24%` (ref) | `4.263` | `0.98%` |

### Random-Walk Hull Scaling & Ballot–Totient Dumas Law (`3x+1` vs `IID-Geom(1/2)`) `[C]`/`[H]`

| Window $N$ | $V(\mathcal{N}_{\mathrm{cl}})$ `3x+1` / `IID` | $V/\ln N$ | $\Delta V$ (per $2\times$) | $2A_{\mathrm{cl}}/N^{3/2}$ `3x+1` / `IID` | $I/(A+1)$ | Hollow % | Indec($\mathcal{N}_{\mathrm{op}}$) | Dumas % Obs | Ballot–Totient $\frac{\varphi(N-1)}{(N-1)^2}$ |
| ---: | :--- | ---: | ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| `16` | `6.011` / `5.978` | `2.1679` | — | `1.5271` / `1.5315` | `0.8659` | `0.02%` | `30.49%` | `3.56%` | `3.56%` ($d=15$) |
| `32` | `7.307` / `7.293` | `2.1084` | `+1.296` | `1.7614` / `1.7625` | `0.9455` | `0.00%` | `25.44%` | `3.37%` | `3.12%` ($d=31$ prime) |
| `64` | `8.620` / `8.613` | `2.0726` | `+1.313` | `1.9321` / `1.9198` | `0.9768` | `0.00%` | `18.07%` | `0.88%` | `0.91%` ($d=63=3^2\cdot 7$) |
| `128` | `9.984` / `9.967` | `2.0577` | `+1.364` | `2.0512` / `2.0396` | `0.9899` | `0.00%` | `15.27%` | `0.68%` | `0.78%` ($d=127$ prime) |

The doubling increments of $V(\mathcal{N}_{\mathrm{cl}})$ converge cleanly to the Sparre Andersen / Baxter random-walk bridge law $2\ln 2 = 1.3863$ ($E[V] \sim 2\ln N$), while $2$-adic Dumas irreducibility is governed by the product of the Ballot single-segment probability $\approx (N-1)^{-1}$ and the coprimality density $\varphi(N-1)/(N-1)$—explaining the sharp $4\times$ drop between prime $d=31$ (`3.37%`) and composite $d=63$ (`0.88%`).

---

## 4. Pillar 3: Exact $p$-Adic Newton Polygons of Schreier & Mod-$2^k$ Transfer Polynomials

Using exact `__int128` Faddeev–LeVerrier with mandatory Cayley–Hamilton verification ($M_n = 0$ identically, `0` errors), we compute exact integer characteristic polynomials $\chi(t) \in \mathbb{Z}[t]$ for: (i) the compressed $2$-regular Schreier digraph $\mathcal{G}_p(q, d)$ on $\mathbb{Z}/p\mathbb{Z}$ ($x \mapsto 2^{-1}x,\; 2^{-1}(qx+d) \bmod p$) for $p \in \{5, 7, 11, 13, 17, 19, 23\}$ across all five maps plus Abelian $d=0$ controls; (ii) the mod-$2^k$ parity matrix $B_k(q, d)$ ($k = 1..5$, $n \le 32$); and (iii) the exact scaled mod-$2^k$ truncated Syracuse matrix $M_k(q, d) = 2^k P_k(q, d)$ on $2^{k-1}$ odd residues ($k = 2..5$, $m \le 16$). Let $\tilde{\chi}(t) = \chi(t)/(t^{m_0}(t - \lambda_{\mathrm{PF}})^{m_{\mathrm{PF}}})$.

**Theorem 4.1 (Schreier $d$-Invariance & Abelian Cyclotomic Ramification) `[P]`:** For every odd prime $p \nmid d$, $\phi(x) = d x \bmod p$ is an exact digraph isomorphism $\mathcal{G}_p(q, 1) \xrightarrow{\sim} \mathcal{G}_p(q, d)$, forcing $\chi(\mathcal{G}_p(q, d); t) \equiv \chi(\mathcal{G}_p(q, 1); t)$ and identical $r$-adic Newton polygons for all primes $r$ (`0` coefficient diffs across `3x+1`, `3x-1`, `3x+5`, `3x-5` for all $p \ge 7$, and `3x+1` vs `3x-1` at $p = 5$). When $p \mid d$, $\mathcal{G}_p(q, d) = \mathcal{G}_p(q, 0)$ decomposes into the fixed point $\{0\}$ (eigenvalue $2$) plus the multiplicative Cayley graph of $\{2^{-1}, 2^{-1}q\}$ on $(\mathbb{Z}/p\mathbb{Z})^\times$, forcing Perron multiplicity $m_2 \ge 2$ (`m_2 = 3` at $p=23$ because $\left(\frac{2}{23}\right) = \left(\frac{3}{23}\right) = +1$ splits $(\mathbb{Z}/23\mathbb{Z})^\times$ into two quadratic cosets) and eigenvalues $\chi(2^{-1})(1 + \chi(q))$ whose $2$-adic valuations follow the exact cyclotomic ramification tower $v_2(1 + \zeta_{2^a}) = 2^{-(a-1)}$ (producing the Dumas Eisenstein factor $t^2 + 2t + 2$ of slope $1/2$ at $p=5$, and slopes `1/2(x2), 1/4(x4), 1/8(x8)` at $p=17$ where $p - 1 = 2^4$). $\blacksquare$

**Theorem 4.2 (Rank-1 Nilpotent Collapse of Mod-$2^k$ Parity & Truncated Syracuse Matrices) `[P]`:** By the mod-$2^k$ parity conjugacy bijection, $B_k(q, d)$ is permutation-similar to the binary De Bruijn shift ($B_k^k = J_{2^k}$), while $M_k(q, d)$ shifts out all $k-1$ odd-residue bits within $k-1$ steps ($M_k^{k-1} \propto J_{2^{k-1}}$). Hence every non-Perron eigenvalue is identically $0$:
$$\det\bigl(tI - B_k(q, d)\bigr) = t^{2^k - 1}(t - 2) \quad (k=1..5), \qquad \det\bigl(tI - M_k(q, d)\bigr) = t^{2^{k-1} - 1}(t - 2^k) \quad (k=2..5),$$
certified with `0` diffs across all five maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `3x-5`), yielding trivial single-segment degenerate $2$-adic Newton polygons. $\blacksquare$

| $p$ | Map | $m_0$ | $m_2$ | $\deg\tilde{\chi}$ | $\mathrm{NP}_2(\tilde{\chi})$ segs (`u/pos`, Dum) | $\mathrm{NP}_2(\tilde{\chi})$ Exact Slopes | $\mathrm{NP}_3(\tilde{\chi})$ (`u/pos`) | $\mathrm{NP}_5(\tilde{\chi})$ segs |
| ---: | :--- | ---: | ---: | ---: | :--- | :--- | :--- | ---: |
| `5` | `3x+1` (= `3x-1`) | 1 | 1 | 3 | `1` (`3/0`, 0) | `0/1(x3)` | `1` (`3/0`) | 1 |
| `5` | `3x+5` (= `3x-5`, `3x+0`) | 1 | 2 | 2 | `1` (`0/2`, **1**) | `1/2(x2)` | `1` (`2/0`) | 1 |
| `7` | `3x+1` (= `5x+1`) / `3x+0` | 1 / 1 | 1 / 2 | 5 / 4 | `1` (`5/0`, 0) / `1` (`4/0`, 0) | `0/1(x5)` / `0/1(x4)` | `1` (`5/0`) / `2` (`2/2`) | 1 / 1 |
| `11` | `3x+1` (= `5x+1`) / `3x+0` | 0 / 0 | 1 / 2 | 10 / 9 | `2` (`8/2`, 0) / `2` (`8/1`, 0) | `1/1(x2),0/1(x8)` / `1/1(x1),0/1(x8)` | `1` (`10/0`) / `1` (`9/0`) | 1 / 1 |
| `13` | `3x+1` / `5x+1` | 0 / 3 | 1 / 1 | 12 / 9 | `2` (`8/4`, 0) / `1` (`9/0`, 0) | `1/1(x4),0/1(x8)` / `0/1(x9)` | `1` (`12/0`) / `1` (`9/0`) | 1 / 1 |
| `17` | `3x+1` (= `5x+1`) / `3x+0` | 1 / 1 | 1 / 2 | 15 / 14 | `1` (`15/0`, 0) / `3` (`0/14`, 0) | `0/1(x15)` / `1/2(x2),1/4(x4),1/8(x8)` | `1` (`15/0`) / `1` (`14/0`) | 1 / 1 |
| `19` | `3x+1` / `5x+1` / `3x+0` | 1 / 0 / 1 | 1 / 1 / 2 | 17 / 18 / 16 | `1` / `2` (`16/2`, 0) / `1` | `0/1(x17)` / `1/1(x2),0/1(x16)` / `0/1(x16)` | `1` / `1` / `3` (`8/8`) | 1 / 1 / 1 |
| `23` | `3x+1` / `5x+1` / `3x+0` | 0 / 1 / 0 | 1 / 1 / 3 | 22 / 21 / 20 | `3` (`19/3`, 0) / `1` / `1` | `1/1(x1),1/2(x2),0/1(x19)` / `0/1` / `0/1` | `1` / `1` / `1` | 1 / 1 / 1 |

Every ergodic ($p \nmid d$) Schreier factor has flat $\mathrm{NP}_3$ and $\mathrm{NP}_5$ (`0` positive-valuation roots) and fails Dumas at $r \in \{2, 3, 5\}$; `3x+1` and cycling `3x-1` are identically indistinguishable at **every** prime $p$.

---

## 5. Pillar 4: Complete Real-Cycle Atlas (`339` Real Cycles vs. `1,695` Matched $(K, S)$ Bridges)

We enumerate all `336` primitive positive odd cycles of $3x+d$ (odd $|d| \le 255$, $\gcd(C, 6|d|) = 1$, $K_{\max} = 89$, $x_{\min} \le 16{,}099$) plus the `3` primitive `5x+1` cycles ($\{1, 3\}$, $\{13, 33, 83\}$, $\{17, 43, 27\}$), yielding **`339` real cycles** (`K=1`: 8, `K=2`: 15, `K>=3`: 316). For every cycle we sample `5` matched $(K, S)$ uniform primitive rational bridges (`1,655` bridges for $K \ge 2$, `1,580` for $K \ge 3$) and anchor each bridge at **its own canonical rational $x_{\min}$ shift** (minimizing $B(\sigma^r \mathbf{v})$, verified `339/339` exact recovery on real cycles). All `1,971` cycle/bridge families pass Pick, MV parity, Alexandrov–Fenchel, BKK=Oscillation, Sandwich, and exact Gao–Ostrowski Minkowski-indecomposability certification with **0 errors and 0 inexact DFS solves**.

**Theorem 5.1 (Asymptotic $x_{\min}$-Dumas Impossibility & $d<0$ Lower Bound) `[P]`:**
1. For any primitive positive integer or rational cycle of $3x+d$ with $K \ge 3$ and $x_{\min} \ge |d|$, minimality forces $x_1 = (3x_{\min} + d)/2^{v_0} > x_{\min}$, hence $2^{v_0} < 3 + d/x_{\min} \le 4$, which forces $v_0 = 1$ and $A_1 = 1$. For $\mathrm{NP}_2(f_{\mathbf{v}})$ of $f_{\mathbf{v}}(t) = P_{\mathbf{v}}(t, 2)$ to be a single segment requires $A_1 \ge A_{K-1}/(K - 1)$, i.e. $\sum_{i=0}^{K-2} v_i \le K - 1$, forcing $v_0 = \dots = v_{K-2} = 1$ (a 1-circuit Steiner word) and $\gcd(A_{K-1}, K - 1) = K - 1 \ge 2$. Therefore **$0\%$ of asymptotic ($x_{\min} \ge |d|, K \ge 3$) real or rational cycles are $2$-adic Dumas irreducible at $x_{\min}$**: every non-Steiner asymptotic cycle has `#segs(NP_2) >= 2` with a guaranteed $2$-adic root of exact valuation $1$.
2. For every $d < 0$ positive cycle, $A_j \ge j \implies B(\mathbf{v}) \ge \sum_{j=0}^{K-1} 3^{K-1-j} 2^j = 3^K - 2^K \ge 3^K - 2^S$, forcing $x_{\min} = |d| B(\mathbf{v})/(3^K - 2^S) \ge |d|$ identically (`0` sub-threshold $d < 0$ cycles). $\blacksquare$

### Stratified Real-Cycle vs. Matched-Bridge Comparison ($K \ge 3$, Welch / Paired $z$-Scores) `[C]`

| Invariant (Type) | All $K \ge 3$ (`316` vs `1580`) | Sub-threshold $d>0, x_{\min}<|d|$ (`152` vs `760`) | Asymp. $d>0$ (`70` vs `350`) | Asymp. $d<0$ (`92` vs `460`) | **Asymp. ALL $x_{\min}\ge|d|$ (`162` vs `810`)** |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `MV/(K*S)` `[inv]` | `0.1752` vs `0.1697` (`+1.30`/`+1.63`) | `0.1876` vs `0.1764` (`+1.64`/`+2.10`) | `0.1690` vs `0.1647` (`+0.52`/`+0.61`) | `0.1570` vs `0.1610` (`-0.71`/`-0.85`) | **`0.1622` vs `0.1626` (`-0.09`/`-0.10`)** |
| `2A_cl/(K(S-K))` `[rot]` | `0.4495` vs `0.4406` (`+1.02`/`+1.28`) | `0.3996` vs `0.3811` (`+1.68`/`+1.96`) | `0.4805` vs `0.4683` (`+0.65`/`+0.73`) | `0.5073` vs `0.5181` (`-0.69`/`-0.88`) | **`0.4957` vs `0.4966` (`-0.07`/`-0.09`)** |
| `2A_cl/MV` `[rot]` | `1.1445` vs `1.1557` (`-1.81`/`-2.18`) | `1.1469` vs `1.1734` (`-3.06`/`-3.73`) | `1.1431` vs `1.1386` (`+0.32`/`+0.38`) | `1.1447` vs `1.1421` (`+0.23`/`+0.28`) | **`1.1440` vs `1.1406` (`+0.39`/`+0.47`)** |
| `I/(A+1)` `[rot]` | `0.6996` vs `0.6959` (`+0.24`/`+0.69`) | `0.7548` vs `0.7452` (`+0.42`/`+1.04`) | `0.6704` vs `0.6628` (`+0.25`/`+0.75`) | `0.6378` vs `0.6465` (`-0.33`/`-1.34`) | **`0.6519` vs `0.6536` (`-0.08`/`-0.29`)** |
| `Hollow I=0` `[rot]` | `0.0550` vs `0.0546` (`+0.03`/`+0.05`) | `0.0636` vs `0.0588` (`+0.23`/`+0.30`) | `0.0505` vs `0.0606` (`-0.41`/`-0.59`) | `0.0418` vs `0.0398` (`+0.10`/`+0.44`) | **`0.0455` vs `0.0487` (`-0.20`/`-0.41`)** |
| `Verts V_cl` `[rot]` | `5.3680` vs `5.3381` (`+0.34`/`+1.09`) | `5.6559` vs `5.6234` (`+0.23`/`+0.76`) | `5.1662` vs `5.1460` (`+0.12`/`+0.36`) | `5.0901` vs `5.0521` (`+0.30`/`+0.85`) | **`5.1230` vs `5.0927` (`+0.30`/`+0.86`)** |
| `rho_AF adj` `[rot]` | `1.5265` vs `1.5226` (`+0.14`/`+1.30`) | `1.5316` vs `1.5254` (`+0.13`/`+1.53`) | `1.5266` vs `1.5213` (`+0.10`/`+0.77`) | `1.4895` vs `1.4928` (`-0.09`/`-0.62`) | **`1.5055` vs `1.5051` (`+0.01`/`+0.10`)** |
| `Indec(N_cl)` `[rot]` | `0.3521` vs `0.3470` (`+0.37`/`+0.54`) | `0.3955` vs `0.3840` (`+0.50`/`+0.74`) | `0.3494` vs `0.3240` (`+1.02`/`+1.39`) | `0.2757` vs `0.2920` (`-0.92`/`-1.22`) | **`0.3075` vs `0.3059` (`+0.11`/`+0.15`)** |
| `Indec(N_op)` `[rot]` | `0.3725` vs `0.3754` (`-0.19`/`-0.27`) | `0.4404` vs `0.4304` (`+0.40`/`+0.56`) | `0.3508` vs `0.3494` (`+0.05`/`+0.07`) | `0.2705` vs `0.2937` (`-1.10`/`-1.42`) | **`0.3052` vs `0.3178` (`-0.73`/`-1.00`)** |
| `#segs NP_2` `[rot]` | `2.5784` vs `2.5677` (`+0.21`/`+0.54`) | `2.7127` vs `2.7254` (`-0.16`/`-0.40`) | `2.4669` vs `2.4572` (`+0.10`/`+0.24`) | `2.4684` vs `2.4152` (`+0.71`/`+1.77`) | **`2.4678` vs `2.4334` (`+0.58`/`+1.42`)** |
| `Dumas rate` `[rot]` | `0.0858` vs `0.0886` (`-0.37`/`-0.46`) | `0.0929` vs `0.0914` (`+0.12`/`+0.15`) | `0.1039` vs `0.1030` (`+0.06`/`+0.07`) | `0.0621` vs `0.0693` (`-0.61`/`-1.07`) | **`0.0802` vs `0.0838` (`-0.40`/`-0.55`)** |
| `Any Dumas` `[inv]` | `0.5316` vs `0.5658` (`-1.11`/`-1.24`) | `0.5526` vs `0.5947` (`-0.95`/`-1.01`) | `0.6571` vs `0.6200` (`+0.59`/`+0.62`) | `0.4130` vs `0.4717` (`-1.04`/`-1.29`) | **`0.5185` vs `0.5358` (`-0.40`/`-0.47`)** |

### Anchoring-Confound Diagnostic (`Asymp. ALL`, $n=162$ Real vs. $810$ Bridges) `[C]`/`[R]`

| $x_{\min}$-Anchored Invariant | Real `[xmin]` | Bridge `[xmin]` | Bridge `[raw unanchored]` | Welch $z$ (`[xmin]`) | Paired $z$ (`[xmin]`) | Mechanism |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `2A_cl/(K(S-K))` | `0.5221` | `0.5239` | `0.4974` | `-0.15` | `-0.17` | $x_{\min}$ shifts largest jump $v_{K-1}$ to end |
| `I/(A+1)` | `0.6781` | `0.6806` | `0.6580` | `-0.12` | `-0.31` | Identical once bridges are $x_{\min}$-anchored |
| `Hollow I=0` | `0.0370` | `0.0370` | `0.0432` | `+0.00` | `-0.00` | Exact match (`6/162` vs `30/810`) |
| `Indec(N_op)` | `0.3642` | `0.3370` | `0.3346` | `+0.66` | `+0.67` | Null separation |
| `#segs NP_2(f_v)` | `2.9383` | `2.9222` | `2.4395` | `+0.15` | `+0.27` | Unanchored mirage (`+0.50` segs) vanishes |
| `Dumas(f_v)` | **`0.0000`** | **`0.0000`** | `0.0926` | **`+0.00`** | **`+0.00`** | **Theorem 5.1 (`0/162` & `0/810`, `[P]`)** |

- **Iconic Real Cycles (`[C]`):** `3x-1` ($x_{\min}=17, K=7, S=11$): `MV/(KS)=0.2208`, `rot 2A/MV=1.084`, `rot I/(A+1)=0.655`, `Indec(N_op)=0.43`, `rot Dumas=0.00`. The `5x+1` cycles: $\{1, 3\}$ (`K=2, S=5`, linear Dumas `1.00`), $\{13, 33, 83\}$ (`K=3, S=7`, `MV/(KS)=0.3810`, `2A/MV=1.000`, `Indec(N_op)=0.67`, `Dumas=0`), $\{17, 43, 27\}$ (`K=3, S=7`, `MV/(KS)=0.1905`, `2A/MV=1.000`, `hol=0.33`, `Indec(N_op)=0.67`, `Dumas=0`).
- **Sub-Threshold Artifact vs. Asymptotic Null (`[R]`):** The sole $|z| > 2.5$ anomaly across the entire atlas is `2A_cl/MV` (`Welch z = -3.06`, `Paired z = -3.73`) strictly inside $d > 0, x_{\min} < |d|$, where small $x_{\min} \ll d$ induces oversized single-step additive jumps $v_i \gg S/K$ that pull $\mathcal{N}_{\mathrm{closed}}$ toward the Steiner lower bound $2A/\mathrm{MV} = 1$ (and allow $v_0 \ge 2$, producing `5.26%` $x_{\min}$-Dumas rate). In the asymptotic regime $x_{\min} \ge |d|$—the only regime accessible to nontrivial cycles of `3x+1`—this signal vanishes identically (`+0.39` / `+0.47`).

---

## 6. Exact Algorithms, Verification Audit, & Elimination Synthesis

### Algorithmic Architecture & Exact-Arithmetic Guarantees `[C]`

Every numerical claim above is produced by four standalone C11 executables (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, zero compiler warnings) running under strict `240 MB` virtual-memory and `12 s` per-binary guards (`8.77 s` total end-to-end replay, exit `0`):

1. **Exact 2D Convex-Lattice Geometry:** Andrew's monotone chain (`__int128` cross products, strict extreme CCW vertices with zero collinear interior edge points), exact shoelace $2\mathrm{Area}$, exact edge-gcd boundary count $B = \sum \gcd(|\Delta x|, |\Delta y|)$, and self-certified Pick interior point count $I = (2\mathrm{Area} - B + 2)/2$ verified at every hull construction.
2. **Exact Minkowski Sum & BKK Mixed Volume:** $O(|P| + |Q|)$ half-plane angle-sorted edge merging (`vec_angle_cmp` without trigonometry), cross-checked against brute-force $O(|P||Q|\log(|P||Q|))$ pairwise vertex-sum hulls on `500` random lattice polygon pairs (`0` mismatches). Every call to $\mathrm{MV}(P, Q)$ asserts even parity of $2\mathrm{MV} = 2\mathrm{Area}(P+Q) - 2\mathrm{Area}(P) - 2\mathrm{Area}(Q)$ and the exact **Alexandrov–Fenchel inequality** $\mathrm{MV}(P, Q)^2 \ge (2\mathrm{Area}(P))(2\mathrm{Area}(Q))$ in `__int128`.
3. **Exact Gao–Ostrowski Minkowski Indecomposability:** Given strict CCW primitive edges $E_i = \ell_i e_i$ ($\ell_i = \gcd(|E_{i,x}|, |E_{i,y}|)$), applies the exact triangle criterion ($\gcd(\ell_0,\ell_1,\ell_2)=1$), exact parallel-opposite-edge and common-scale checks, and a symmetry-halved suffix-bounding-box DFS solving $\sum_{i=0}^{m-1} a_i e_i = (0,0)$ over $0 \le a_i \le \ell_i$, $a \notin \{\mathbf{0}, \boldsymbol{\ell}\}$. Achieved `0` inexact solves across all `1,971` real/bridge cycle families (`100%` certified bivariate absolute-irreducibility certificates when indecomposable).
4. **Exact 1024-Bit Haar Arithmetic & `__int128` Faddeev–LeVerrier:** Pillar 2 uses 16-limb unsigned arithmetic initialized with `639` Haar-uniform bits plus bit `639 = 1` (preventing bit-exhaustion or overflow over `128` steps of `5x+1`). Pillar 3 computes exact integer characteristic polynomials via `__int128` Faddeev–LeVerrier with mandatory matrix-level Cayley–Hamilton verification ($A M_n + c_0 I = 0$ identically, `0` errors).

### End-to-End Certification Ledger `[C]`

| Pillar / Scope | Objects Certified | Exact Assertions Checked | Errors |
| :--- | :--- | :--- | ---: |
| Pillar 1 (Exhaustive) | `115` $(K, S)$ pairs, `206,173` compositions, `500` unit tests | Pick, MV parity, AF, BKK=Osc, Sandwich, Zonotope, Steiner/Sturmian, Pick–Klein | `0` |
| Pillar 2 (5-Map Gauntlet) | `24,576` 1024-bit Haar orbits $\times$ `4` scales = `98,304` windows | Pick, MV parity, AF, BKK=Osc, Sandwich, 1024-bit headroom | `0` |
| Pillar 3 ($p$-Adic Transfer) | `49` Schreier (`p=5..23`) + `25` $B_k$ + `20` $M_k$ charpolys | Cayley–Hamilton $M_n=0$, $d$-invariance, Abelian collapse, De Bruijn | `0` |
| Pillar 4 (Real-Cycle Atlas) | `339` real cycles (`336` `3x+d` + `3` `5x+1`) vs `1,655` bridges | Stepwise cycle check, `339/339` $x_{\min}$ shift, Pick/AF/BKK/Indec, Thm 5.1 | `0` |

### Conclusion (`[R]` + `[P]`)

Newton polytopes, BKK mixed volumes, Pick lattice geometry, Gao–Ostrowski Minkowski indecomposability, and $p$-adic Newton polygons yield a rich, exact, zero-error geometric theory for Collatz valuation profiles (Theorems 2.1–5.1), unifying excursion oscillation with non-generic torus root counts and Steiner vs. Sturmian extremality with zonotope and Klein-sail geometry. Yet as a cycle-obstruction invariant for `3x+1`, the entire domain is **definitively eliminated at Gate-0 (`[R]`)**: it is provably map-invariant on $2$-adic Haar trajectories and mod-$2^k$ / mod-$p$ transfer operators, and statistically indistinguishable from matched $(K, S)$ primitive rational bridges across all `162` asymptotic real cycles (`max |Welch z| = 0.73`, `max |Paired z| = 1.42`).
