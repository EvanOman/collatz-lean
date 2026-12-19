# Wave 191A Autopsy & Candidate Dossier #181 — 430 CONTINENTS MILESTONE — Continents C429 & C430 (Elimination Filter Tests 456 & 457)

- **Status:** Both continents **KILLED (`[R]`, 0 LOC Lean)** under `docs/METHODOLOGY.md` Gate-0 fast-kill control falsification; independent strict-C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`) replay verified (`C429`: `5.50 s`, `0` discrepancies; `C430`: `5.41 s`, `0` discrepancies).
- **Part I — Continent C429 (Test 456):** Lévy Processes, $\alpha$-Stable Laws, Heavy-Tailed Extreme-Value Theory (Fréchet / Gumbel / Hill / Pickands) & Spitzer–Baxter Wiener–Hopf Fluctuation Theory.
- **Part II — Continent C430 (Test 457 — 430 Continents Milestone):** Symmetric Functions Beyond Plactic & Combinatorial Hopf Algebras — Schur, Jack, Hall–Littlewood, Kostka–Foulkes & Malvenuto–Reutenauer ($\mathrm{FQSym}$ / $\mathrm{QSym}$).

---

## Part I — Continent C429 (Test 456)

# Wave 191A-A (`C429`, Test `456`): Lévy Processes, $\alpha$-Stable Laws, Heavy-Tailed Extreme-Value Theory & Spitzer–Baxter Wiener–Hopf Fluctuation Theory on Collatz Trajectories and Cycles

**Continent:** `C429` — Lévy Processes, $\alpha$-Stable Laws, Heavy-Tailed Extreme-Value Theory (Fréchet / Gumbel / Weibull Domains, Hill & Pickands Tail-Index Estimators, Order-Statistic Spacings, L-Moments) & Spitzer–Baxter Wiener–Hopf Fluctuation Theory  
**Elimination Filter Entry:** **Test `456` — `KILLED` (`0` LOC Lean)**  
**Epistemic Legend:** `[P]` Proved mathematical theorem with complete proof below; `[C]` Exact / reproducible computational result (`0` self-test discrepancies across all three C11 instruments); `[R]` Refuted / killed obstruction mechanism; `[H]` Open structural observation.

---

## Executive Summary

1. **Verdict (`[R]`, Test `456` KILLED, `0` LOC Lean):** No heavy-tailed extreme-value tail index, $\alpha$-stable scaling exponent, Cramér–Lundberg constant, Spitzer–Baxter Wiener–Hopf ladder law, descending-ladder subordinator correlation, MSB carry-walk fluctuation, or cyclic Vervaat-excursion / order-statistic L-moment invariant can obstruct nontrivial `3x+1` cycles or divergent orbits without failing mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+13`, `5x+1`, `7x+1`, `SyncVM`, $\mathbb{F}_2[t]$) and null ensembles ($\mathcal{P}(\mathbf{v})$, $\mathcal{G}(L, S)$):
   - **Exact Bulk $d$-Invariance of Fréchet($\alpha=1$) Excursions (`[P1a]`, `[P1b]`, `[C]`):** Across all six `3x+d` maps (`d in {+1, -1, +5, -5, +7, +13}`), the multiplicative peak excursion $M(x) = \sup_{t \ge 0} T^t(x)/x$ sits identically in the **exact Fréchet($\alpha = 1$) Zipf domain of attraction** ($\hat{\alpha}_{\mathrm{Hill}} \in [0.963, 1.002]$, $\hat{\xi}_{\mathrm{Pickands}} \in [0.886, 1.077]$, log-excursion GPD $\hat{\xi}_E \in [-0.010, +0.042]$ [Gumbel], $\alpha$-stable CF slope $\hat{\alpha}_{\mathrm{CF}} \in [0.948, 1.066]$, Cramér–Lundberg constant $\hat{C}_{\mathrm{CL}}(64) \in [0.827, 0.881]$ vs exact theory $C_{\mathrm{CL}} = 0.831838$), completely indistinguishable from exact `IID(Geom(1/2))` and with **bit-exact identical** finite-depth $2$-adic excursion multisets across all `32,768` odd residues mod $2^{16}$ (`0` differences). By contrast, our positive-control correlated surrogate `SyncVM(p=0.25)` (identical $\mathrm{Geom}(1/2)$ marginal and drift) is instantaneously detected across every estimator ($\hat{\alpha}_H = 0.652$ vs exact $\kappa^*_{\mathrm{SyncVM}} = 0.6427$).
   - **Exact Wiener–Hopf & Sturmian MSB Carry Universality (`[P2a]`, `[P2b]`, `[P2c]`, `[C]`):** All six `3x+d` maps collapse identically onto the exact `IID(Geom(1/2))` Spitzer–Baxter ladder laws ($p_+ = 0.7137$, $\mathbb{E}[\tau_-] = 3.4927$, $\mathbb{E}[H_-] = 1.4496$, $\mathbb{E}[2^{-H_-}] = 0.49327$, $\mathbb{E}[2^{H_+}; \tau_+ < \infty] = 1.00000$, $\mathbb{E}[1/M] = 0.5930$, overshoot $\mathbb{E}[Y_{\sigma_u}/u] \to 1.2022$), with zero inter-ladder subordinator correlation ($|\rho| \le 0.0016$ over $>10^6$ pairs). The integer bit-length walk $B_n = \lfloor \log_2 x_n \rfloor - \lfloor \log_2 x_0 \rfloor$ exhibits a dramatic non-Markovian **Sturmian carry anti-correlation** ($\rho_1(c) = -\frac{2-\log_2 3}{\log_2 3 - 1} = -0.709511$, strictly `0` consecutive $(1,1)$ carry pairs in $3.1 \times 10^6$ pairs/map, $38\times$ hyperuniform variance collapse vs i.i.d.-carry Wiener–Hopf), yet this Sturmian lock is **100% $d$-blind in the bulk** (identical to 6 significant digits across all six `3x+d` maps).
   - **Real-Cycle Vervaat-Bridge & Order-Statistic Indistinguishability (`[P3]`, `[C]`, `[R]`):** Across **`413`** primitive real cycles ($L \ge 5$, $|d| \le 199$) spanning `3x+d`, `5x+d`, and `7x+d`, genuine Collatz-relevant **Stratum B** cycles ($x_{\min} \ge |d|$) are statistically indistinguishable from both fixed-multiset permutations $\mathcal{P}(\mathbf{v})$ and exact uniform primitive compositions $\mathcal{G}(L, S)$ across all `8` bit-exact rotation-invariant Vervaat-excursion, Rényi-spacing, Hosking L-moment, and cyclic log-orbit observables (**pooled `3x+d` Stratum B, $N = 120$: `max |Stouffer Z_P| = 0.94`, `max |Stouffer Z_G| = 1.13`**).

2. **Six Unconditional Proved Structural Theorems Discovered & Verified (`[P1a]`–`[P3]`):**
   - **`[P1a]` Uniqueness of $q = 3$ & Exact Lundberg–Fréchet($\alpha = 1$) Martingale Sandwich:** Among all odd multipliers $q \ge 3$, **$q = 3$ is the unique odd integer** with a finite positive Lundberg root, and that root is **exact**: $\kappa^*(3) = 1$ ($2^2 - 3^1 = 1$). Consequently $Y_n = \prod_{k=1}^n (3/2^{V_k})$ is an exact nonnegative martingale ($\mathbb{E}[Y_n] \equiv 1$), yielding the **non-asymptotic universal sandwich** $\frac{2}{3} u^{-1} \le \mathbb{P}(M_{\mathrm{RW}} > u) \le u^{-1}$ for every $u \ge 1$, Fréchet($\alpha = 1$) block maxima, and a totally skewed ($\beta = +1$) $\alpha = 1$ Cauchy–Lévy stable law for partial sums with $C_{\mathrm{CL}} N \ln N$ centering. Conversely, no $\mathbb{F}_2[t]$ polynomial analog admits a finite positive Lundberg root because $\deg Q \in \mathbb{Z}$ forbids $\log_2 q \in (1, 2)$.
   - **`[P1b]` Exact $2$-Adic Cylinder Tail Law & Scaling Conjugacy:** $\mathbf{V}_n^{(q,d)}(d x) = \mathbf{V}_n^{(q,1)}(x)$ for all $x \in \mathbb{Z}_2^\times$, proving exact i.i.d. $\mathrm{Geom}(1/2)$ finite-depth valuation law, unique climb cylinder $V_1 = \dots = V_m = 1 \iff x \equiv -d \pmod{2^{m+1}}$, and complete bulk $d$-invariance of excursion tails.
   - **`[P2a]` Exact Descending Ladder Decomposition & Factored Wiener–Hopf Kernel:** $H_- = (1 - \{\tau_- \log_2 q\}) + G_0$ with $G_0 \sim \mathrm{Geom}_0(1/2)$ strictly independent of $(\tau_-, V_1, \dots, V_{\tau_- - 1})$, yielding $\chi_-(z, \theta) = (2 - 2^{-\theta})^{-1} \mathbb{E}[z^{\tau_-} 2^{-\theta(1 - \{\tau_- \log_2 q\})}]$.
   - **`[P2b]` Exact Spitzer–Baxter Negative-Binomial & Hockey-Stick Formulas:** Closed-form exponentially convergent series for $p_+$, $\mathbb{E}[\tau_-]$, $\mathbb{E}[H_-]$, $\mathbb{E}[2^{-H_-}]$, $C_{\mathrm{CL}} = 0.831837568522\dots$, and $\mathbb{E}[1/M_{\mathrm{RW}}] = 0.592982600110\dots$ (verified against an independent 1D Barrier DP to $2.66 \times 10^{-15}$ and full two-variable Wiener–Hopf factorization to $3.05 \times 10^{-16}$).
   - **`[P2c]` Exact Sturmian MSB Carry Law:** High-altitude bit-length carries $c_k = \Delta B_k + V_k \in \{1, 2\}$ obey the irrational rotation $m_{k+1} = (m_k + \log_2 3) \bmod 1 + O(|d|/x_k)$, forbidding consecutive $(1,1)$ carry pairs identically, locking exact lag-1 autocorrelation $\rho_1(c) = -\frac{2 - \log_2 3}{\log_2 3 - 1} = -0.709511$, keeping $|B_n - S_n| < 1$ uniformly, and lifting $\kappa^*$ from $0.773584$ (i.i.d.-carry Wiener–Hopf) to exact $1.000000$ — 100% $d$-blind across all odd $d$.
   - **`[P3]` Exact Cyclic Vervaat-Excursion Rotation Invariance & Linear-System Orbit-Ratio Identity:** Bit-exact rotation invariance of canonical integer-scaled Vervaat excursions $\tilde{\widehat{W}}_k$ and all `8` EVT/L-moment/Rényi observables, plus exact $d$-free cyclic log-orbit range $\Delta_{\mathrm{orb}}(\mathbf{v}) = \log_2(\max_j C_j / \min_j C_j)$ verified to $4.26 \times 10^{-14}$ across all `413` primitive cycles.

---

## 1. Exact Cramér–Lundberg / Fréchet($\alpha=1$) Theorem & $2$-Adic Excursion Laws (`Instrument 1`)

Let $T_{q,d}(x) = (qx + d)/2^{v_2(qx+d)}$ be the accelerated odd Syracuse map (odd $q \ge 3$, odd $d \in \mathbb{Z}$), with multiplicative peak excursion $M(x) = \sup_{t \ge 0} T_{q,d}^t(x)/x$, log-excursion $E(x) = \log_2 M(x)$, and first-descent stopping time $\tau(x) = \inf\{t \ge 1 : T_{q,d}^t(x) < x\}$. Its exact i.i.d. random-walk surrogate is
$$S_0 = 0, \qquad S_n = \sum_{k=1}^n X_k, \qquad X_k = \log_2 q - V_k, \qquad V_k \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1/2) \text{ on } \mathbb{Z}_{\ge 1},$$
with multiplicative walk $Y_n = 2^{S_n} = \prod_{k=1}^n (q / 2^{V_k})$, $E_{\mathrm{RW}} = \sup_{n \ge 0} S_n$, and $M_{\mathrm{RW}} = 2^{E_{\mathrm{RW}}} = \sup_{n \ge 0} Y_n$.

### 1.1 Proved Theorems (`[P1a]`, `[P1b]`)

**Theorem `[P1a]` (Exact Lundberg–Fréchet($\alpha = 1$) Uniqueness of $q = 3$, Martingale Sandwich & Stable Domain of Attraction):**
1. For any real $q > 0$, the multiplicative Mellin/Lundberg transform $\Phi_q(\kappa) := \mathbb{E}[(q/2^V)^\kappa] = q^\kappa \sum_{v=1}^\infty 2^{-(\kappa+1)v}$ converges iff $\kappa > -1$, where
   $$\Phi_q(\kappa) = \frac{q^\kappa}{2^{\kappa+1} - 1}, \qquad \Phi_q(0) = 1, \qquad \Phi_q'(0) = (\ln 2)(\log_2 q - 2), \qquad \Phi_q''(\kappa) = (\ln 2)^2 \mathbb{E}[X^2 2^{\kappa X}] > 0.$$
   - For $q \ge 5$: $\mathbb{E}[X] = \log_2 q - 2 > 0$, so $S_n \to +\infty$ a.s., $M_{\mathrm{RW}} = +\infty$ a.s., and no root $\kappa > 0$ exists.
   - For $q \le 2$: $X \le 0$ a.s., so $M_{\mathrm{RW}} \equiv 1$ (degenerate).
   - For $2 < q < 4$: $\Phi_q'(0) < 0$ and $\Phi_q(\kappa) \sim \frac{1}{2}(q/2)^\kappa \to +\infty$ as $\kappa \to +\infty$, so by strict convexity there exists a **unique** positive Lundberg root $\kappa^*(q) > 0$ solving $2^{\kappa+1} - q^\kappa = 1$.
2. **Uniqueness of $q = 3$:** Among all odd integers $q \ge 3$, **$q = 3$ is the unique multiplier** in $(2, 4)$, and its unique positive Lundberg root is **EXACTLY $\kappa^*(3) = 1$** ($2^2 - 3^1 = 1$), with exact slope
   $$\Phi_3'(1) = \ln 3 - \frac{4}{3}\ln 2 = (\ln 2)\left(\log_2 3 - \frac{4}{3}\right) \approx 0.174416047922 > 0.$$
3. **Exact Martingale Non-Asymptotic Sandwich:** Because $\Phi_3(1) = 1$, $Y_n = \prod_{k=1}^n (3/2^{V_k})$ is an exact nonnegative martingale with $\mathbb{E}[Y_n] \equiv 1$ and $Y_n \to 0$ a.s. At the first-passage time $\sigma_u = \inf\{n \ge 0 : Y_n > u\}$ ($u \ge 1$), the only positive multiplicative step is $3/2$ (when $V_n = 1$), so $Y_{n \wedge \sigma_u} \le \frac{3}{2} u$ is uniformly integrable and $Y_{\sigma_u}/u \in (1, 3/2]$ deterministically on $\{\sigma_u < \infty\}$. By Optional Stopping:
   $$1 = \mathbb{E}[Y_{\sigma_u} \mathbf{1}_{\sigma_u < \infty}] = u \cdot \mathbb{P}(M_{\mathrm{RW}} > u) \cdot \mathbb{E}\!\left[\frac{Y_{\sigma_u}}{u} \,\middle|\, \sigma_u < \infty\right] \implies \frac{2}{3 u} \le \mathbb{P}(M_{\mathrm{RW}} > u) \le \frac{1}{u} \qquad \forall u \ge 1.$$
4. **Cramér–Lundberg / Fréchet($\alpha = 1$) / Cauchy–Lévy Stable Laws:** Since $\log_2 3 \notin \mathbb{Q}$, $X = \log_2 3 - V$ is non-arithmetic with $\mathbb{E}[|X| 2^X] < \infty$. By the Cramér–Lundberg / Kesten–Goldie renewal theorem (exact constant $C_{\mathrm{CL}} = 0.8318375685\dots$ proved in `[P2b]`):
   - $\mathbb{P}(M_{\mathrm{RW}} > u) \sim C_{\mathrm{CL}} u^{-1}$ ($u \to \infty$), so $\mathbb{E}[M_{\mathrm{RW}}] = \infty$;
   - Block maxima $B_m = \max_{1 \le i \le m} M_i$ satisfy $B_m / (C_{\mathrm{CL}} m) \xrightarrow{d} \mathrm{Fr\acute{e}chet}(\alpha = 1)$ (CDF $e^{-x^{-1}}$), equivalently $\ln B_m - \ln(C_{\mathrm{CL}} m) \xrightarrow{d} \mathrm{Gumbel}(0, 1)$;
   - Log-excursion $E_{\mathrm{RW}} = \log_2 M_{\mathrm{RW}}$ has exponential tail $C_{\mathrm{CL}} 2^{-y}$ (**Gumbel**, $\xi_E = 0$, scale $\sigma_E = 1/\ln 2$);
   - First-descent stopping time $\tau_-$ satisfies $\mathbb{P}(\tau_- > n) \le \mathbb{P}(S_n \ge 0) \le (\rho^*)^n$ where $\rho^* = \min_{\theta \ge 0} \Phi_3(\theta) = \Phi_3(\theta^*) = 0.9465045768\dots$ at $\theta^* = \log_2(\frac{\ln 3}{\ln(3/2)}) - 1 = 0.4380326593\dots$ (**Gumbel**, $\xi_\tau = 0$);
   - I.i.d. partial sums satisfy $\frac{\sum_{i=1}^N M_i - C_{\mathrm{CL}} N \ln N}{C_{\mathrm{CL}} N} \xrightarrow{d} S_1(\sigma = \pi/2, \beta = +1, \mu)$, a **totally skewed $\alpha = 1$ Cauchy–Lévy stable law** with $-\ln|\varphi(t)| = \frac{\pi}{2} C_{\mathrm{CL}} |t|^1$.
5. **Polynomial $\mathbb{F}_2[t]$ Dichotomy:** For $T_Q(P) = (Q(t) P(t) + 1)/t^{v_t(QP+1)}$ over $\mathbb{F}_2[t]$ ($Q(0)=1$, $P(0)=1$), $\deg Q \in \mathbb{Z}_{\ge 1}$ forces $X = \deg Q - V$ to be either nonpositive ($\deg Q = 1 \implies M \equiv 1$, degenerate), critical null-recurrent ($\deg Q = 2 \implies \mathbb{E}[X] = 0$, $\kappa^* = 0$), or supercritical ($\deg Q \ge 3 \implies \mathbb{E}[X] \ge 1 > 0$). Thus **no** $\mathbb{F}_2[t]$ polynomial Collatz map admits a finite positive Lundberg root. $\square$

**Theorem `[P1b]` (Exact $2$-Adic Cylinder Tail Law & Bulk $d$-Invariance):**
For every odd $q \ge 3$, odd $d \in \mathbb{Z}$, and $n \ge 1$:
1. **Exact Scaling Conjugacy:** Since $d \in \mathbb{Z}_2^\times$, $v_2(q(dx)+d) = v_2(qx+1)$ and $T_{q,d}(dx) = d\,T_{q,1}(x)$, so $\mathbf{V}_n^{(q,d)}(dx) = \mathbf{V}_n^{(q,1)}(x)$ for all $x \in \mathbb{Z}_2^\times$. Multiplication by $d$ preserves Haar measure on $\mathbb{Z}_2^\times$, and each single-step map $x \mapsto (qx+d)/2^v$ bijects $\{x \in \mathbb{Z}_2^\times : v_2(qx+d) = v\}$ linearly onto $\mathbb{Z}_2^\times$ with exact Haar measure $2^{-v}$. By induction, $(V_1(x), \dots, V_n(x)) \stackrel{d}{=} \mathrm{Geom}(1/2)^{\otimes n}$ identically for every odd $q \ge 3$ and every odd $d$.
2. **Exact Climb Cylinder:** For $q = 3$, $x_m + d = (3/2)^m (x_0 + d)$ on the climb $V_1 = \dots = V_m = 1$, which holds **if and only if** $x_0 \equiv -d \pmod{2^{m+1}}$ (exact unique odd residue class mod $2^{m+1}$, Haar measure $2^{-m}$), achieving exact multiplicative gain
   $$\frac{T_{3,d}^m(x_0)}{x_0} = \left(\frac{3}{2}\right)^m + \frac{d}{x_0}\left(\left(\frac{3}{2}\right)^m - 1\right).$$
3. **Bulk $d$-Invariance:** Because $\log_2(T_{q,d}^n(x)/x) = \sum_{k=1}^n (\log_2 q - V_k(x)) + \sum_{k=0}^{n-1} \log_2(1 + d/(q T_{q,d}^k(x)))$, every finite-depth $2$-adic excursion multiset mod $2^k$ is **identically $d$-invariant**, and every high-altitude excursion tail ($x_0 \gg |d|$) coincides with `IID(Geom(1/2))` up to $O(|d|/x_{\min})$. $\square$

### 1.2 Computational Verification (`[C]`, `0` Self-Test & `2`-Adic Discrepancies)

- **Section 1A Self-Tests (`0` errors):** Bisection verified $|\Phi_q(\kappa^*(q)) - 1| \le 2.22 \times 10^{-16}$ for $q \in \{2.2, 2.5, 3.0, 3.5, 3.9\}$ with $\kappa^*(3) = 1.000000000000$ (`0.00e+00` residual), $\Phi_3'(1) = 0.174416047922$, $\theta^* = 0.4380326593$, $\rho^* = 0.9465045768$, and exact renewal Lundberg root $\kappa^*_{\mathrm{SyncVM}} = 0.6426659377$ for `SyncVM(p=0.25)` (stationary Markov persistence $p_{\mathrm{rep}} = 0.25$ with exact $\mathrm{Geom}(1/2)$ marginal). Synthetic $N = 200,000$ calibration passed all three extreme-value domains cleanly: `Pareto(alpha=1)` (`Hill2k = 1.0112`, `Pickands = 0.9737`, `GPD_E_xi = -0.0159`, `BM_xi = 0.9944`, `CF_alpha = 0.9508`), `Exp(1)` (`Pickands = -0.1009`, Gumbel), `Uniform(0,1)` (`Pickands = -1.0235`, Weibull).
- **Section 1B Exact $2$-Adic Sweep (`k = 16`, `32,768` odd residues, `0` errors):** Across all six maps `3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+13`, the climb-cylinder identity $V_1 = \dots = V_m = 1 \iff x \equiv -d \pmod{2^{m+1}}$ held with `0` errors for all $m = 1 \dots 15$, and the sorted finite-depth $2$-adic excursion multisets across all `32,768` odd residues matched `3x+1` with **`0` differences** (`P(E > 0) = 0.691467`, `4 P(M >= 4) = 0.624390`, `16 P(M >= 16) = 0.436035`).

**Table 1C — High-Altitude Odd Ensemble (`N = 200,000`, random odd $x_0 \in [2^{44}, 2^{45})$, exact 128-bit arithmetic):**

| Map | $\hat{\alpha}_H(2\mathrm{k})$ | $\hat{\alpha}_H(5\mathrm{k})$ | $\hat{\xi}_P(M)$ | $\hat{\xi}_{\mathrm{GPD}}(E)$ | $\hat{\alpha}_{\mathrm{GPD}}(E)$ | $\hat{\xi}_{\mathrm{BM}}$ | $\hat{C}_{\mathrm{BM}}$ | $\hat{C}_{\mathrm{CL}}(16)$ | $\hat{C}_{\mathrm{CL}}(64)$ | $\hat{\alpha}_{\mathrm{CF}}$ | $\hat{\mathbb{E}}[\tau_-]$ | $\tau_{0.99}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 1.0313 | 1.0019 | 0.886 | -0.010 | 1.0084 | 0.922 | 0.7913 | 0.8412 | 0.8272 | 1.066 | 3.49 | 27 |
| `3x-1` | 1.0200 | 0.9921 | 0.961 | -0.007 | 1.0007 | 1.002 | 0.9000 | 0.8544 | 0.8413 | 0.988 | 3.49 | 27 |
| `3x+5` | 0.9751 | 0.9795 | 1.058 | +0.042 | 1.0607 | 1.059 | 0.8245 | 0.8594 | 0.8589 | 0.979 | 3.52 | 27 |
| `3x-5` | 1.0164 | 0.9960 | 1.040 | -0.000 | 1.0259 | 0.973 | 0.7930 | 0.8506 | 0.8387 | 1.024 | 3.49 | 27 |
| `3x+7` | 0.9803 | 0.9813 | 1.000 | +0.025 | 1.0177 | 0.968 | 0.8895 | 0.8546 | 0.8266 | 0.948 | 3.47 | 27 |
| `3x+13` | 0.9911 | 0.9625 | 1.077 | +0.004 | 0.9986 | 1.139 | 0.7956 | 0.8626 | 0.8810 | 0.968 | 3.53 | 27 |
| `IID(Geom(1/2))` | 0.9601 | 0.9687 | 1.000 | +0.020 | 0.9970 | 1.133 | 0.8603 | 0.8506 | 0.8464 | 0.917 | 3.49 | 27 |
| **Exact Theory** | **1.0000** | **1.0000** | **1.000** | **0.000** | **1.0000** | **1.000** | **0.8318** | **0.8318** | **0.8318** | **1.000** | **3.49** | **27** |
| `SyncVM(p=0.25)` | **0.6455** | **0.6523** | **1.624** | +0.030 | **0.6773** | **1.495** | 22.227 | 2.1988 | 3.5462 | **0.650** | **4.55** | **40** |

- **Non-$q=3$ Controls (`[C]`):**
  - `5x+1` ($H=30$, drift $+0.3219$/step): supercritical, $\hat{\mathbb{E}}[\max \log_2 M] = 11.980$, $\hat{\mathbb{P}}(T^{30} > x_0) = 0.8861$, $\hat{\mathbb{P}}(\text{ever} < x_0) = 0.6313$.
  - `7x+1` ($H=20$, drift $+0.8074$/step): supercritical, $\hat{\mathbb{E}}[\max \log_2 M] = 17.004$, $\hat{\mathbb{P}}(T^{20} > x_0) = 0.9890$, $\hat{\mathbb{P}}(\text{ever} < x_0) = 0.3974$.
  - `F2[t](t+1)` ($X = 1 - V \le 0$): **`0 / 200,000`** degree exceedances (exact $M \equiv 1$), $\hat{\mathbb{E}}[\tau_-] = 1.9940$ (exact theory `2.0000`).
  - `F2[t](t^2+t+1)` ($X = 2 - V$, critical $\mathbb{E}[X] = 0$, $H = 40$): null-recurrent, $\hat{\mathbb{E}}[\max \Delta\deg] = 6.232$, $\hat{\mathbb{P}}(\text{desc} \le 40) = 0.7991$.
- **Section 1D Moderate-Altitude Consecutive Odd Starts (`N = 200,000`, $x_0 = 1001, 1003, \dots, 400999$, shuffled blocks):** All six `3x+d` maps remain centered on $\alpha = 1$ with identical stopping-time distribution (`E[tau] = 3.48–3.50`, `tau_q99 = 27` for every map), with `3x+1` squarely in the middle (`Hill5k = 1.0167`, `Pickands = 0.981`, `GPD_xE = -0.006`, `GPD_aE = 1.0116`, `CF_alpha = 1.028`, `CCL_16 = 0.8060`) alongside `3x-1` (`Hill5k = 0.9549`, `Pickands = 0.950`), `3x+5` (`0.9696`, `1.199`), `3x-5` (`1.0884`, `0.884`), `3x+7` (`1.0082`, `1.018`), and `3x+13` (`0.9450`, `1.192`); slightly elevated inter-map scatter at $10^3$–$4\cdot 10^5$ arises from deterministic orbit coalescence (upstream ancestors sharing a single finite-window record peak) and floor truncation at $x \to 1$.

---

## 2. Exact Spitzer–Baxter Wiener–Hopf Factorization & Sturmian MSB Carry Walk (`Instrument 2`)

### 2.1 Proved Theorems (`[P2a]`, `[P2b]`, `[P2c]`)

**Theorem `[P2a]` (Exact Memoryless Descending Ladder Law & Factored Wiener–Hopf Kernel):**
For $X_k = \log_2 q - V_k$ ($V_k \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1/2)$, odd $q \ge 3$ with $q \in (2, 4)$, so $q = 3$), $\log_2 3 \notin \mathbb{Q}$ implies $\mathbb{P}(S_n = 0) = 0$ for all $n \ge 1$, so strict and weak ladder epochs coincide a.s. At the first descending ladder epoch $\tau_- = \inf\{n \ge 1 : S_n < 0\}$ (with $H_- := -S_{\tau_-} > 0$), writing $S_{n-1} = (n-1)\log_2 3 - s_{n-1} \ge 0$, the event $\{S_n < 0\}$ is equivalent to $V_n \ge V_{\min} := \lfloor n \log_2 3 \rfloor + 1 - s_{n-1} \ge 2$. By exact memorylessness of $\mathrm{Geom}(1/2)$, the excess $G_0 := V_n - V_{\min} \sim \mathrm{Geom}_0(1/2)$ ($\mathbb{P}(G_0 = k) = 2^{-(k+1)}$, $k \ge 0$) is **strictly independent** of $(\tau_-, V_1, \dots, V_{\tau_- - 1})$, yielding
$$H_- = \bigl(1 - \{\tau_- \log_2 3\}\bigr) + G_0, \qquad G_0 \perp\!\!\!\perp \tau_-.$$
Consequently, the descending Wiener–Hopf factor separates universally for $|z| \le 1$, $\mathrm{Re}(\theta) > -1$:
$$\chi_-(z, \theta) := \mathbb{E}[z^{\tau_-} 2^{-\theta H_-}] = \frac{1}{2 - 2^{-\theta}}\,\mathbb{E}\!\left[z^{\tau_-} 2^{-\theta(1 - \{\tau_- \log_2 3\})}\right],$$
with exact moments $\mathbb{E}[H_-] = 2 - \mathbb{E}[\{\tau_- \log_2 3\}] = (2 - \log_2 3)\,\mathbb{E}[\tau_-]$ (by Wald's identity) and $\mathbb{E}[2^{-H_-}] = \frac{1}{3}\,\mathbb{E}[2^{\{\tau_- \log_2 3\}}]$. $\square$

**Theorem `[P2b]` (Exact Spitzer–Baxter Negative-Binomial & Hockey-Stick Formulas for $q = 3$):**
Let $m_n := \lfloor n \log_2 3 \rfloor$. Because $W_n = \sum_{k=1}^n V_k \sim \mathrm{NegBin}(n, 1/2)$ and the Cramér-tilted measure $d\tilde{\mathbb{P}}/d\mathbb{P} = 2^{S_n}$ maps $\mathrm{Geom}(1/2) \mapsto \mathrm{Geom}(3/4)$ with positive drift $\tilde{\mathbb{E}}[X] = \log_2 3 - 4/3 > 0$:
1. $\mathbb{P}(S_n > 0) = \mathbb{P}(\mathrm{Bin}(m_n, 1/2) \ge n)$ and $\tilde{\mathbb{P}}(S_n < 0) = \mathbb{P}(\mathrm{Bin}(m_n, 3/4) < n)$, both decaying exponentially in $n$.
2. By Spitzer's exponential formula applied to $S_n$ under $\mathbb{P}$ and $-S_n$ under $\tilde{\mathbb{P}}$ (using $\mathbb{E}[2^{-H_-}] = \tilde{\mathbb{P}}(\tau_- < \infty)$):
   $$1 - p_+ = \mathbb{P}(M_{\mathrm{RW}} = 1) = \frac{1}{\mathbb{E}[\tau_-]} = \exp\!\left(-\sum_{n=1}^\infty \frac{1}{n}\,\mathbb{P}(S_n > 0)\right) = 0.286315396530\ldots,$$
   $$1 - \mathbb{E}[2^{-H_-}] = \exp\!\left(-\sum_{n=1}^\infty \frac{1}{n}\,\tilde{\mathbb{P}}(S_n < 0)\right) = 0.506734262190\ldots.$$
3. Evaluating the Wiener–Hopf factorization $1 - \Phi_3(\theta) = (1 - \hat{G}_+(\theta))(1 - \hat{G}_-(\theta))$ at $\theta = 1$ gives $\hat{G}_+(1) = \mathbb{E}[2^{H_+}; \tau_+ < \infty] = 1$ and $\tilde{\mu}_+ = \frac{\log_2 3 - 4/3}{1 - \mathbb{E}[2^{-H_-}]}$. Applying the Key Renewal Theorem to the ascending-ladder equation $\psi(y) = \int_0^y \psi(y-x)\,dG_+(x) + (p_+ - G_+(y))$ multiplied by $2^y$ yields the **exact Cramér–Lundberg constant**:
   $$C_{\mathrm{CL}} = \frac{(1 - p_+)\bigl(1 - \mathbb{E}[2^{-H_-}]\bigr)}{\ln 3 - \frac{4}{3}\ln 2} = \frac{\exp\!\left(-\sum_{n=1}^\infty \frac{1}{n}[\mathbb{P}(S_n > 0) + \tilde{\mathbb{P}}(S_n < 0)]\right)}{\ln 3 - \frac{4}{3}\ln 2} = 0.831837568522\ldots,$$
   and exact asymptotic overshoot $\mathbb{E}[2^{O_\infty}] = 1/C_{\mathrm{CL}} = 1.202157774356\ldots \in [1, 3/2]$.
4. **Exact Hockey-Stick Inverse-Maximum Identity:** In $\mathbb{E}[2^{-S_n} \mathbf{1}_{S_n > 0}] = 3^{-n} \sum_{s=n}^{m_n} \binom{s-1}{n-1} 2^s 2^{-s}$, the powers of $2$ cancel identically, yielding $3^{-n} \binom{m_n}{n}$ by the Hockey-Stick identity; Pollaczek–Spitzer therefore gives
   $$\mathbb{E}\!\left[\frac{1}{M_{\mathrm{RW}}}\right] = \exp\!\left(-\sum_{n=1}^\infty \frac{1}{n}\left[\mathbb{P}\!\left(\mathrm{Bin}(m_n, \tfrac{1}{2}) \ge n\right) - 3^{-n}\binom{m_n}{n}\right]\right) = 0.592982600110\ldots \quad \square$$

**Theorem `[P2c]` (Sturmian MSB Carry Anti-Correlation & Bulk $d$-Blindness):**
For any odd $3x+d$ trajectory at high altitude ($x_k \gg |d|$), write $x_k = 2^{b_k + m_k}$ with $b_k = \lfloor \log_2 x_k \rfloor$ and mantissa $m_k \in [0, 1)$. Then $m_{k+1} = (m_k + \alpha) \bmod 1 + O(|d|/x_k)$ with $\alpha := \log_2(3/2) \approx 0.5849625$, and the integer bit-length increment $\Delta B_{k+1} = b_{k+1} - b_k = c_{k+1} - V_{k+1}$ has MSB carry $c_{k+1} = 1 + \mathbf{1}_{m_k \ge 1 - \alpha} \in \{1, 2\}$. Because $\alpha > 1/2$, $1 - \alpha < \alpha$, so any step with $c_{k+1} = 1$ ($m_k \in [0, 1-\alpha)$) lands in $[\alpha, 1) \subset [1-\alpha, 1)$, forcing $c_{k+2} = 2$ deterministically:
$$\mathbb{P}(c_k = 1, c_{k+1} = 1) = 0, \qquad \rho_1^{\mathrm{Sturm}}(c) = -\frac{1 - \alpha}{\alpha} = -\frac{2 - \log_2 3}{\log_2 3 - 1} = -0.7095112914\ldots, \qquad |B_n - S_n| = |m_0 - m_n| < 1.$$
By contrast, replacing the Sturmian carry by an i.i.d. $\mathrm{Bern}(\alpha)$ carry (destroying irrational-rotation anti-correlation) inflates the variance of $\sum_{k=1}^L c_k$ from $O(1)$ to $L \alpha(1-\alpha)$ and lowers the Lundberg root strictly below $1$ to $\kappa^*_{\mathrm{iid\text{-}carry}} = 0.773584$. Crucially, the Sturmian carry law depends solely on $q = 3$ and is **100% $d$-blind in the bulk** ($O(|d|/x_k)$ error). $\square$

### 2.2 Computational Verification (`[C]`, `0` Self-Test Discrepancies)

- **Section 2A Exact Spitzer Series ($N = 600$) vs Independent Exact 1D Barrier DP (`0` errors):**
  - $\sum_{n=1}^{600} \mathbb{P}(\tau_- = n) = 0.999999999999999$ (`|1 - sum| = 7.77e-16`),
  - $\mathbb{E}[\tau_-]$: Spitzer `3.492651852186` vs DP `3.492651852186` (`diff = 2.66e-15`),
  - $\mathbb{E}[H_-]$: Spitzer `1.449581490583` vs DP `1.449581490583` (`diff = 8.88e-16`),
  - $\mathbb{E}[2^{-H_-}]$: Spitzer `0.493265737810` vs DP `0.493265737810` (`diff = 6.11e-16`),
  - Direct two-variable Wiener–Hopf factorization $1 - z\Phi_3(\theta) = (1 - \chi_+(z,\theta))(1 - \chi_-(z,\theta))$ verified at $(z, \theta) \in \{(0.5,0), (0.8,0.5), (0.9,1.0), (0.95,0.25)\}$ with max discrepancy **`3.05e-16`** (machine precision!).

**Table 2B — Empirical Wiener–Hopf Ladder, Ruin & Overshoot Statistics (`N = 200,000`, $x_0 \in [2^{44}, 2^{45})$):**

| Map | $\hat{p}_+$ | $\hat{\mathbb{E}}[\tau_-]$ | $\hat{\mathbb{E}}[H_-]$ | $\hat{\mathbb{E}}[2^{-H_-}]$ | $\hat{\mathbb{E}}[2^{H_+}; \tau_+<\infty]$ | $\hat{\mathbb{E}}[1/M]$ | $8\hat{\psi}(8)$ | $32\hat{\psi}(32)$ | $\hat{\mathbb{E}}[O_{16}]$ | $\hat{\mathbb{E}}[O_{64}]$ | $\hat{\mathbb{E}}[G_0]$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 0.7119 | 3.4732 | 1.4521 | 0.49243 | 0.99731 | 0.5938 | 0.8300 | 0.8414 | 1.1734 | 1.1969 | 1.002 |
| `3x-1` | 0.7146 | 3.4927 | 1.4496 | 0.49297 | 1.00166 | 0.5932 | 0.8229 | 0.8328 | 1.1725 | 1.1970 | 1.000 |
| `3x+5` | 0.7115 | 3.4911 | 1.4502 | 0.49380 | 0.99697 | 0.5938 | 0.8296 | 0.8290 | 1.1728 | 1.1933 | 1.002 |
| `3x-5` | 0.7163 | 3.4989 | 1.4479 | 0.49386 | 1.00366 | 0.5910 | 0.8372 | 0.8395 | 1.1723 | 1.1940 | 0.999 |
| `3x+7` | 0.7139 | 3.4890 | 1.4545 | 0.49214 | 1.00079 | 0.5933 | 0.8292 | 0.8475 | 1.1734 | 1.1895 | 1.004 |
| `3x+13` | 0.7143 | 3.4741 | 1.4451 | 0.49411 | 1.00011 | 0.5933 | 0.8217 | 0.8168 | 1.1728 | 1.1927 | 0.996 |
| `IID(Geom(1/2))` | 0.7127 | 3.5015 | 1.4460 | 0.49394 | 0.99848 | 0.5932 | 0.8340 | 0.8806 | 1.1751 | 1.1951 | 0.997 |
| **Exact Theory** | **0.7137** | **3.4927** | **1.4496** | **0.49327** | **1.00000** | **0.5930** | **0.8318** | **0.8318** | **1.2022** | **1.2022** | **1.000** |
| `SyncVM(p=0.25)` | 0.7245 | **4.5202** | 1.3870 | 0.50906 | 1.01731 | **0.5200** | **1.6628** | **2.7477** | 1.1716 | 1.2069 | 0.953 |

- **Additional Section 2B Verifications (`[C]`):**
  - Deterministic overshoot bound $Y_{\sigma_u}/u \le 3/2$: **`0` violations** across all ensembles.
  - Non-$q=3$ controls ($H = 40$): `5x+1` ($\hat{\mathbb{P}}(\tau_+ \le 40) = 0.9925$, $\hat{\mathbb{P}}(\tau_- \le 40) = 0.6378$, defective $\tau_-$), `7x+1` ($1.0000$, $0.3990$), and `F2[t](t+1)` (`0` ascending hits, $\hat{\mathbb{E}}[\tau_-] = 2.0010$, $\hat{\mathbb{E}}[H_-] = 1.9973$, exact `2.0000` pure $\mathrm{Geom}(1/2)$).
  - Iterated descending-ladder subordinator independence (lag-1 correlations across $>10^6$ consecutive ladder pairs): `3x+1` (`+0.00160` on $H_-$, `-0.00128` on $\Delta\tau_-$), `3x-1` (`+0.00087`, `+0.00039`), `IID(Geom(1/2))` (`+0.00082`, `+0.00060`).

**Table 2C — MSB Carry-Step Walk ($N = 100,000$ Benford-stationary 80-bit odd seeds, $L = 32$ steps, `3.1M` pairs/map):**

| Map | $\hat{\mathbb{E}}[c_k]$ | $\hat{\rho}_1(c)$ | $(1,1)$ pairs | $\max |B_n - S_n|$ | $\mathrm{Var}(\sum c_k)/L$ | $\hat{\mathbb{P}}(\max B \ge 5)$ |
|---|---:|---:|---:|---:|---:|---:|
| `3x+1` | 1.585061 | -0.710641 | **0** | **0.980450** | 0.006326 | 0.034290 |
| `3x-1` | 1.585060 | -0.710639 | **0** | **0.980450** | 0.006290 | 0.034250 |
| `3x+5` | 1.585060 | -0.710639 | **0** | **0.980450** | 0.006292 | 0.034230 |
| `3x-5` | 1.585060 | -0.710637 | **0** | **0.980450** | 0.006274 | 0.033580 |
| `3x+7` | 1.585060 | -0.710639 | **0** | **0.980450** | 0.006273 | 0.033480 |
| `3x+13` | 1.585060 | -0.710637 | **0** | **0.980450** | 0.006274 | 0.034220 |
| **Sturmian Theory** | **1.584963** | **-0.709511** | **0** | **< 1.000000** | **$O(1/L)$** | — |
| `IID-Carry WH` | 1.584804 | +0.001262 | **535,054** | **11.866162** | **0.242064** | **0.061930** |

---

## 3. Cyclic Vervaat-Excursion, Order-Statistic Spacings & L-Moment Geometry on Real Cycles (`Instrument 3`)

### 3.1 Proved Theorem (`[P3]`)

**Theorem `[P3]` (Exact Rotation-Invariance of Canonical Integer Vervaat Excursions & Cyclic Orbit-Ratio Identity):**
Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ be any primitive valuation vector ($L \ge 5$, $S = \sum_{i=0}^{L-1} v_i$) with scaled integer centered walk $\widehat{W}_j = \sum_{i=0}^{j-1} (S - L v_i) \in \mathbb{Z}$ ($\widehat{W}_0 = \widehat{W}_L = 0$).
1. **Canonical Vervaat Rotation Invariance:** Rotating $\mathbf{v}$ cyclically by $r$ maps $\widehat{W}_j \mapsto \widehat{W}_{(j+r)\bmod L} - \widehat{W}_r$, shifting $\arg\min_j \widehat{W}_j$ by $-r \pmod L$. Because $\mathbf{v}$ is primitive, all $L$ cyclic rotations are pairwise distinct; selecting the unique $j^* \in \arg\min_j \widehat{W}_j$ minimizing the rotated vector $(v_{j^*}, \dots, v_{(j^*+L-1)\bmod L})$ lexicographically produces a **bit-exact cyclic-rotation-invariant** nonnegative integer Vervaat excursion $\tilde{\widehat{W}}_k = \widehat{W}_{(j^*+k)\bmod L} - \widehat{W}_{j^*} \in \mathbb{Z}_{\ge 0}$ ($R_{\mathrm{int}} = \max_k \tilde{\widehat{W}}_k > 0$). Consequently, all `8` functionals — normalized range $R/\sqrt{L}$, Vervaat area $A_{\mathrm{Verv}} = \frac{1}{L R_{\mathrm{int}}} \sum_k \tilde{\widehat{W}}_k$, ascending record rate $N_{\mathrm{rec}}/L$, top-gap ratio $(y_{L-1} - y_{L-2})/R_{\mathrm{int}}$, upper-quartile Rényi spacing share $\frac{\sum_{i=i_0}^{L-2} (L-1-i)(y_{i+1}-y_i)}{\sum_k y_k}$ ($i_0 = \lfloor 3(L-1)/4 \rfloor$), Hosking L-skewness $\tau_3 = \ell_3/\ell_2$, L-kurtosis $\tau_4 = \ell_4/\ell_2$, and cyclic log-orbit range $\Delta_{\mathrm{orb}}(\mathbf{v})/\sqrt{L}$ — are **100% bit-exact rotation invariant**.
2. **Exact Cyclic Orbit-Ratio Identity & Stratum B Bridge:** Every periodic orbit of $T_{q,d}$ with valuation vector $\mathbf{v}$ solves $2^{v_j} x_{j+1} = q x_j + d$, giving the unique exact solution
   $$x_j(\mathbf{v}) = \frac{d}{2^S - q^L}\,C_j(\mathbf{v}), \qquad C_j(\mathbf{v}) = \sum_{r=0}^{L-1} q^{L-1-r} 2^{S_{j,r}}, \qquad S_{j,r} = \sum_{m=0}^{r-1} v_{(j+m)\bmod L}.$$
   In every ratio $x_j / x_i = C_j(\mathbf{v}) / C_i(\mathbf{v})$, the factor $d / (2^S - q^L)$ cancels identically, so $\Delta_{\mathrm{orb}}(\mathbf{v}) = \log_2(\max_j C_j / \min_j C_j)$ is $d$-free and defined on arbitrary null vectors. Because $\log_2(C_{j+1}/C_j) = (\log_2 q - v_j) + \log_2(1 + d/(q x_j))$, Stratum B cycles ($x_{\min} \ge |d|$, where $S/L \approx \log_2 q$ and $|d|/(q x_j) \le 1/q$) satisfy $\Delta_{\mathrm{orb}}(\mathbf{v}) \approx R(\mathbf{v})$.
3. **Empty Negative-$d$ Stratum A for `3x+d`:** Any positive cycle of $3x - |d|$ with $x_{\min} < |d|$ has either $3x_{\min} - |d| \le 0$ or $T(x_{\min}) \le (3x_{\min} - |d|)/2 < x_{\min}$, contradiction; hence Stratum A ($x_{\min} < |d|$) is mathematically empty for `3x+d, d < 0` (and impossible for nontrivial `3x+1`). $\square$

### 3.2 Stratified Real-Cycle Atlas & Stouffer $Z$-Score Battery (`[C]`, `[R]`)

**Atlas (`|d| <= 199`, $L \ge 5$, $\gcd(q, |d|) = \gcd(x_{\min}, |d|) = 1$):** **`413` primitive cycles** — `3x+d (d>0)`: `92` Stratum A, `41` Stratum B; `3x+d (d<0)`: **`0` Stratum A** (proved empty), `79` Stratum B; `5x+d`: `44` Stratum A, `95` Stratum B; `7x+d`: `14` Stratum A, `48` Stratum B.
- **Self-Tests (`0` errors):** Bit-exact cyclic-rotation invariance across **`6,430` rotations $\times$ `8` observables**: **`rot_err = 0`** (`0` ULP diffs). Exact cyclic linear-system orbit-ratio check $|\Delta_{\mathrm{orb}}(\mathbf{v}) - \log_2(x_{\max}/x_{\min})|$ across all **`413` cycles**: **`max|diff| = 4.26e-14, orb_err = 0`**. Exact L-moment symmetry self-test on uniform arithmetic progression: $|\tau_3|, |\tau_4| < 10^{-14}$.

**Table 3B — Stouffer $Z$-Scores (`200` $\mathcal{P}(\mathbf{v})$ permutations and `200` exact $\mathcal{G}(L, S)$ primitive compositions per cycle):**

| Observable | `3x+d` ($d>0$) Str A ($N=92$)<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ | `3x+d` ($d>0$) Str B ($N=41$)<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ | `3x+d` ($d<0$) Str B ($N=79$)<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ | **Pooled `3x+d` Str B ($N=120$)**<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ | `5x+d` Str B ($N=95$)<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ | `7x+d` Str B ($N=48$)<br>Obs / $Z_{\mathcal{P}}$ / $Z_{\mathcal{G}}$ |
|---|---|---|---|---|---|---|
| `R_norm` | `1.4085` / `+1.88` / `+2.11` | `0.9026` / `-1.23` / `+0.04` | `0.8032` / `-0.13` / `-0.21` | `0.8372` / **`-0.82`** / **`-0.15`** | `1.5421` / `+2.39` / `+0.41` | `1.5471` / `+1.14` / `-0.53` |
| `A_verv` | `0.5128` / `+1.59` / `+1.71` | `0.4980` / `-0.36` / `-0.21` | `0.5097` / `+0.99` / `+1.37` | `0.5057` / **`+0.60`** / **`+0.98`** | `0.5007` / `+0.16` / `+0.08` | `0.5004` / `-0.09` / `+0.10` |
| `Rec_rate` | `0.4227` / `+2.30` / `+1.70` | `0.4642` / `-1.13` / `+0.12` | `0.5044` / `+0.43` / `+0.08` | `0.4907` / **`-0.27`** / **`+0.13`** | `0.4709` / `+0.53` / `-0.48` | `0.5176` / `+0.52` / `+0.89` |
| `Top_gap` | `0.1259` / `-0.41` / `-0.37` | `0.1586` / `+0.30` / `+0.22` | `0.1485` / `-0.93` / `-0.73` | `0.1519` / **`-0.58`** / **`-0.46`** | `0.1508` / `-0.20` / `-0.09` | `0.2401` / `-0.36` / `-0.52` |
| `Renyi_Q4` | `0.0992` / `-2.44` / `-2.30` | `0.1171` / `+0.32` / `-0.02` | `0.1180` / `-0.61` / `-0.89` | `0.1177` / **`-0.30`** / **`-0.73`** | `0.1357` / `+0.32` / `+0.26` | `0.1264` / `+0.16` / `-0.36` |
| `L_skew` | `-0.0164` / `-1.67` / `-1.71` | `+0.0069` / `+0.61` / `+0.37` | `-0.0205` / `-1.30` / `-1.67` | `-0.0111` / **`-0.71`** / **`-1.13`** | `+0.0033` / `-0.09` / `+0.04` | `-0.0032` / `+0.10` / `-0.08` |
| `L_kurt` | `0.0657` / `-1.23` / `-0.98` | `0.0921` / `+0.36` / `+0.01` | `0.0791` / `-0.49` / `-0.35` | `0.0835` / **`-0.18`** / **`-0.28`** | `0.0807` / `-0.88` / `-0.74` | `0.0603` / `-1.00` / `-1.24` |
| `Orb_range` | `1.4848` / `+2.29` / `+2.61` | `0.9097` / `-1.37` / `-0.03` | `0.7963` / `-0.17` / `-0.26` | `0.8350` / **`-0.94`** / **`-0.23`** | `1.5431` / `+2.44` / `+0.37` | `1.5454` / `+1.01` / `-0.54` |
| **max `|Z|`** | `2.44` / `2.61` | **`1.37`** / **`0.37`** | **`1.30`** / **`1.67`** | **`0.94`** / **`1.13`** | `2.44` / `0.74` | **`1.14`** / **`1.24`** |

*(Remaining small-altitude Stratum A controls: `5x+d Str A (N=44)` has `max |Z_P| = 2.35`, `max |Z_G| = 2.21`; `7x+d Str A (N=14)` has `max |Z_P| = 3.07`, `max |Z_G| = 2.95` on `Top_gap`, below Bonferroni $z_{0.05/112} = 3.52$ and absent in Stratum B where `Z_P = -0.36, Z_G = -0.52`.)*

**Table 3C — Benchmark Primitive Cycle Profiles (`[C]`):**

| Map | $x_{\min}$ | $L$ | $S$ | Stratum | `R_norm` | `A_verv` | `Rec_rate` | `Top_gap` | `Renyi_Q4` | `L_skew` | `L_kurt` | `Orb_range` |
|---|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` | 17 | 7 | 11 | B | 0.9179 | 0.5294 | 0.7143 | 0.2353 | 0.0952 | -0.090 | +0.164 | 0.9148 |
| `3x+5` | 187 | 17 | 27 | B | 0.9416 | 0.6212 | 0.4706 | 0.0455 | 0.0316 | -0.180 | +0.099 | 0.9435 |
| `3x-113` | 769 | 44 | 69 | B | 0.7024 | 0.5634 | 0.2500 | 0.0049 | 0.0525 | -0.029 | +0.034 | 0.6891 |
| `3x+125` | 899 | 74 | 118 | B | 0.8923 | 0.5211 | 0.2027 | 0.0775 | 0.0546 | -0.072 | +0.077 | 0.8904 |
| `3x+143` | 7 | 80 | 140 | A | 1.4814 | 0.4585 | 0.2500 | 0.0377 | 0.0725 | +0.026 | -0.026 | 1.4116 |
| `5x+67` | 17 | 167 | 393 | A | 2.1092 | 0.5705 | 0.2216 | 0.0086 | 0.0297 | -0.164 | +0.037 | 2.1215 |
| `5x+141` | 3197 | 124 | 288 | B | 2.0046 | 0.5101 | 0.1855 | 0.0014 | 0.0385 | -0.031 | -0.028 | 2.0058 |
| `7x-47` | 247 | 15 | 42 | B | 2.0140 | 0.5385 | 0.3333 | 0.1282 | 0.0540 | -0.113 | +0.030 | 2.0079 |

- **Key Refutation (`[R]`):** On Stratum B ($x_{\min} \ge |d|$, the unique stratum where any nontrivial `3x+1` cycle could live), `Orb_range` tracks `R_norm` to within `< 1%` (`0.8350` vs `0.8372` on pooled `3x+d` Stratum B), and **zero** of the `8` Vervaat-excursion, Rényi-spacing, L-moment, or cyclic log-orbit observables deviate from either $\mathcal{P}(\mathbf{v})$ or $\mathcal{G}(L, S)$ (`max |Z_P| = 0.94`, `max |Z_G| = 1.13` across $N = 120$ Stratum B `3x+d` cycles). Mild `2.3–2.6 sigma` shifts in `3x+d` Stratum A ($x_{\min} < d$) are purely small-altitude $+d$ additive-boost artifacts that vanish completely once $x_{\min} \ge |d|$.

---

## 4. Fast-Kill Synthesis & Reproducibility (`Test 456`)

- **Kill-Switch Verdict (`[R]`):** Despite yielding a remarkably clean exact fluctuation theory for $q = 3$ — unique exact Lundberg root $\kappa^*(3) = 1$, exact martingale tail sandwich $\frac{2}{3} u^{-1} \le \mathbb{P}(M_{\mathrm{RW}} > u) \le u^{-1}$, exact Cramér–Lundberg constant $C_{\mathrm{CL}} = 0.8318375685\dots$, exact Hockey-Stick inverse-max moment $0.5929826001\dots$, and exact Sturmian MSB carry anti-correlation $\rho_1(c) = -0.709511$ — every single EVT, $\alpha$-stable, Wiener–Hopf, subordinator, MSB-carry, and cyclic Vervaat/L-moment invariant is **100% $d$-blind** in the bulk (`3x+1 == 3x-1 == 3x+5 == 3x-5 == 3x+7 == 3x+13 == IID(Geom(1/2))`) and **null-indistinguishable** on all Stratum B real cycles (`max |Z| <= 1.13`). **Elimination Filter Test `456` (`C429`) is closed as `KILLED` (`0` LOC Lean).**
- **Reproducibility (`[C]`):** Complete standalone C11 suite (`inst1_evt_frechet.c`, `inst2_wiener_hopf.c`, `inst3_cycle_evt.c`, compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed under `ulimit -v 240000` and `timeout 12s` per binary) runs end-to-end in **`5.497 s`** (`exit 0`, **`0` discrepancies** across all self-tests).

---

## Part II — Continent C430 (Test 457 — 430 Continents Milestone)

# Wave 191A-B (`C430`, Test `457` — 430 Continents Milestone): Symmetric Functions Beyond Plactic (Schur, Hall–Littlewood, Kostka–Foulkes & Jack $\alpha$) and the Malvenuto–Reutenauer ($\mathrm{FQSym}$ / $\mathrm{QSym}$) Combinatorial Hopf Algebra

**Continent:** `C430` — Symmetric Functions Beyond Plactic (Schur, Hall–Littlewood $P_\lambda(x; t)$, Kostka–Foulkes $K_{\lambda\mu}(t)$, Jack $J_\lambda^{(\alpha)}$) & Combinatorial Hopf Algebras ($\mathrm{FQSym}$ / $\mathrm{QSym}$)  
**Elimination Filter Entry:** **Test `457` — `KILLED` (`0` LOC Lean, Negative Barrier `[P][C][R]`)**  
**Epistemic Legend:** `[P]` Proved mathematical theorem with complete self-contained proof; `[C]` Exact / reproducible computation (`0` discrepancies across all three C11 instruments under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s`, total replay `5.365 s`, exit `0`); `[R]` Refuted / killed mechanism; `[H]` Structural interpretation / open note.

---

## Executive Summary

1. **Verdict (`[R]`, Test `457` KILLED, `0` LOC Lean):** No symmetric-function expansion (Schur $s_\lambda$, Hall–Littlewood $P_\lambda(x; t)$, Kostka–Foulkes $K_{\lambda\mu}(t)$, Jack $J_\lambda^{(\alpha)}$ for $\alpha \in \{1/2, 1, 2\}$) or combinatorial Hopf-algebra invariant in $\mathrm{FQSym}$ / $\mathrm{QSym}$ can obstruct nontrivial `3x+1` cycles or divergent orbits without failing mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+13`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$) and exact null ensembles ($\mathcal{P}(\mathbf{v})$, $\mathcal{G}(L, S)$, Haar-$S_N$, Haar-$\mathrm{Syl}_2(S_N)$):
   - **Prime-Affine Collatz Groups $A_p^{(q,d)} \le \mathrm{AGL}_1(\mathbb{F}_p)$ (`[P1a]`, `[C]`):** The Frobenius cycle-index symmetric function $Z(A_p^{(q,d)}; \mathbf{p})$, every Schur multiplicity $c_\lambda \in \mathbb{Z}_{\ge 0}$, every Jack $\alpha$-norm $\|Z\|_\alpha^2$, and every Hall–Littlewood $t$-norm $\|Z\|_t^2$ are **100% $d$-invariant** across all $d \in \mathbb{F}_p$ (verified exhaustively across `408` `(p, q, v, d)` cases for $p \in \{5, 7, 11, 13, 17, 19\}$, `0` errors).
   - **$2$-Adic Permutations $\Phi_k^{(q,d)} \in S_{2^k}$ (`[P1b]`, `[C]`):** Every $\Phi_k^{(q,d)}$ lies inside $\mathrm{Syl}_2(S_{2^k})$ with exact even-branch recursion $\Phi_k(2u) = 2\Phi_{k-1}(u)$, exact right-coset factorization $\Phi_k^{(q,d)} = \Phi_k^{(q,1)} \circ M_d^{-1}$, exact $d$-invariant odd-sector sign ($k \ge 3$), exact mod-4 fixed-point dichotomy, and exact $2$-core vanishing. Every elevated cycle-count and Jack-norm feature of `3x+1` at $k = 10$ ($\ell = 253$, $f = 68$, $\log_2 z_\mu = 1476.5$) is matched within `4%` by manifestly divergent `7x+1` ($\ell = 237$, $f = 54$, $\log_2 z_\mu = 1422.7$).
   - **High-Altitude Bulk $\mathrm{FQSym}_n$ / $\mathrm{QSym}_n$ Windows (`[P2a]`, `[P2b]`, `[C]`):** Every $qx+d$ bulk projection into $\mathrm{QSym}_n$ collapses onto an **exact symmetric hook-Schur combination** $\Psi_n^{(q)} \in \Lambda_n$ with zero asymmetry defect and zero non-hook Schur mass, while its full non-commutative generating series $\mathcal{F}_{\mathrm{RW}}^{(q)} \in \widehat{\mathrm{FQSym}}$ is **exact group-like** under $\Delta$ ($I_{\mathrm{primal}} \equiv 0$, $I_{\mathrm{dual}} > 0$) and **100% bulk $d$-blind** across all six `3x+d` maps (`1,440,000` empirical windows, `0` forbidden-pattern hits).
   - **Real Primitive Cycles ($L \ge 5, |d| \le 199$, `413` Cycles) (`[P3a]`, `[P3b]`, `[C]`, `[R]`):** Across `413` primitive cycles (`212` for `3x+d`, `139` for `5x+d`, `62` for `7x+d`), genuine Collatz-like **Stratum B** cycles ($x_{\min} \ge |d|$) are statistically indistinguishable from both cyclic permutation null $\mathcal{P}(\mathbf{v})$ and uniform composition null $\mathcal{G}(L, S)$ across all `8` bit-exact rotation-invariant symmetric/Hopf observables (`max |Stouffer Z| = 1.51` in `3x+d` Stratum B, `0/112` Bonferroni-significant tests across all `7` active strata).
2. **Six Unconditional Structural Theorems Proved & Independently Verified (`[P1a]`, `[P1b]`, `[P2a]`, `[P2b]`, `[P3a]`, `[P3b]`):**
   - Exact Frobenius characteristic, closed-form hook-Schur multiplicities, and closed-form Jack $\alpha$ / Hall–Littlewood $t$ norms of $A_p^{(q,d)}$ (`[P1a]`).
   - Exact Sylow-$2$ rigidity, even-branch recursion, mod-4 fixed-point dichotomy, right-coset sign law, $2$-core vanishing, and hook-character generating function of $\Phi_k^{(q,d)}$ (`[P1b]`).
   - Exact bulk hook-Schur collapse $\Psi_n^{(q)} = \sum_{k=0}^{n-1} (1-p_q)^k p_q^{n-1-k} s_{(n-k, 1^k)} \in \Lambda_n$ vs uniform-$S_n$ non-hook mass $1/12$ (`[P2a]`).
   - Exact group-like coproduct factorization $\Delta(F_{\mathrm{RW}, n}^{(q)}) = \sum_{j=0}^n F_{\mathrm{RW}, j}^{(q)} \otimes F_{\mathrm{RW}, n-j}^{(q)}$, exact rational support (`8/24` forbidden in $S_4$, `72/120` in $S_5$ for $q = 3$), and exact TV distances $3/8$ ($n=4$) and $3/5$ ($n=5$) to uniform $S_n$ (`[P2b]`).
   - Exact cyclic $\mathrm{QSym}_4$-symmetry identity $\Phi(F_{\mathrm{cyc}}^{(4)}) \in \Lambda_4$ with $c_{(2,2)} = (\#(010) - \#(100))/L$ (`[P3a]`), contrasted with genuine chiral $\mathrm{QSym}_5 \setminus \Lambda_5$ symmetry breaking on non-palindromic cycles (`[P3b]`).

---

## 1. Exact Symmetric-Function Engine, Prime-Affine Groups & $2$-Adic Permutations (`Instrument 1`)

### 1.1 Exact Symmetric-Function Self-Test (`[C]`, $n = 1..8$, `0` Discrepancies)

In `inst1_symfunc_groups.c`, we construct from first principles for all $n \in \{1, \dots, 8\}$ ($p(8) = 22$):
- Exact $S_n$ character tables $\chi^\lambda(\mu)$ via beta-number Murnaghan–Nakayama rim-hook stripping, verified against row/column orthogonality and the hook-length formula $f^\lambda = \chi^\lambda((1^n))$.
- Exact Kostka numbers $K_{\lambda\mu}$ and Kostka–Foulkes polynomials $K_{\lambda\mu}(t) = \sum_{T \in \mathrm{SSYT}(\lambda,\mu)} t^{\mathrm{charge}(T)}$ via direct SSYT enumeration and Lascoux–Schützenberger word charge, cross-verified against (i) $K_{\lambda\mu}(1) = K_{\lambda\mu}$, (ii) $K_{\lambda,(1^n)}(t) = \sum_{T' \in \mathrm{SYT}(\lambda')} t^{\mathrm{maj}(T')}$, and (iii) exact Hall–Littlewood orthogonality $\langle P_\mu(x; t), P_\nu(x; t) \rangle_t = \delta_{\mu\nu} / b_\mu(t)$ under $\langle p_\rho, p_\sigma \rangle_t = \delta_{\rho\sigma} z_\rho \prod_i (1 - t^{\rho_i})^{-1}$ at $t \in \{0.25, 0.50, 0.75\}$.
- Exact Jack symmetric functions $J_\lambda^{(\alpha)} = c_\lambda(\alpha) P_\lambda^{(\alpha)}$ ($\alpha \in \{1/2, 1, 2\}$) via Gram–Schmidt orthogonalization of $m_\lambda$ under $\langle p_\rho, p_\sigma \rangle_\alpha = \delta_{\rho\sigma} z_\rho \alpha^{\ell(\rho)}$, cross-verified against exact Stanley norm $j_\lambda(\alpha) = c_\lambda(\alpha) c'_\lambda(\alpha)$, dominance-order unitriangularity, Macdonald duality $\omega_\alpha(J_\lambda^{(\alpha)}) = \alpha^n J_{\lambda'}^{(1/\alpha)}$, and the Jack–Plancherel sum $\sum_{\lambda \vdash n} n! \alpha^n / j_\lambda(\alpha) = 1$.

**Table 1A — Symmetric-Function Engine Self-Test (`[C]`, `0` Errors across $n = 1..8$):**

| $n$ | $p(n)$ | MN Err | $K$ Err | $K_{\lambda,(1^n)}(t)$ Maj Err | HL Orth Max Err | Jack Orth Max Err | Jack Duality Max Err | Jack–Plancherel Err |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 | 0 | `0.000e+00` | `0.000e+00` | `0.000e+00` | `0.000e+00` |
| 2 | 2 | 0 | 0 | 0 | `2.220e-16` | `0.000e+00` | `0.000e+00` | `0.000e+00` |
| 3 | 3 | 0 | 0 | 0 | `3.553e-15` | `5.329e-16` | `1.332e-15` | `1.110e-16` |
| 4 | 5 | 0 | 0 | 0 | `3.553e-15` | `3.494e-15` | `2.368e-15` | `1.110e-16` |
| 5 | 7 | 0 | 0 | 0 | `1.243e-14` | `2.243e-14` | `8.438e-14` | `1.110e-16` |
| 6 | 11 | 0 | 0 | 0 | `5.151e-14` | `6.994e-13` | `4.637e-12` | `2.220e-16` |
| 7 | 15 | 0 | 0 | 0 | `5.684e-14` | `1.591e-11` | `6.261e-11` | `1.110e-16` |
| 8 | 22 | 0 | 0 | 0 | `1.172e-13` | `1.672e-11` | `5.545e-10` | `2.220e-16` |

### 1.2 Prime-Affine Collatz Groups $A_p^{(q,d)} \le \mathrm{AGL}_1(\mathbb{F}_p)$ (`[P1a]`, `[C]`)

**Theorem `[P1a]` (Exact Frobenius Characteristic, Schur Expansion, Jack/HL Norms & Complete $d$-Invariance of $A_p^{(q,d)}$):**  
Let $p$ be an odd prime with $p \nmid q$, let $v \ge 1$, let $a \equiv q 2^{-v} \pmod p$ have multiplicative order $m = \mathrm{ord}_p(a) \mid (p-1)$, and let $A_p^{(q,d)} = \langle T_0, T_v \rangle \le \mathrm{AGL}_1(\mathbb{F}_p)$ where $T_0(y) = y + 1$ and $T_v(y) = a y + d 2^{-v} \pmod p$. Then:
1. **Exact Subgroup & Complete $d$-Invariance:** For **every** $d \in \mathbb{F}_p$, $A_p^{(q,d)} = \{y \mapsto a^k y + c : k \in \mathbb{Z}/m\mathbb{Z},\ c \in \mathbb{F}_p\} \cong \mathbb{F}_p \rtimes C_m$ of order $p m$, identically independent of $d$. Moreover, even without $T_0$, the pure two-valuation group $\langle T_1, T_2 \rangle$ has commutator $[T_1, T_2](y) = y + d(2^{-1} - 2^{-2}) \pmod p$, which generates $\mathbb{F}_p^+$ for every $d \in \mathbb{F}_p^\times$ (yielding $\mathbb{F}_p \rtimes C_{\mathrm{lcm}(m_1, m_2)}$, 100% invariant for all $p \nmid d$, collapsing to $C_{\mathrm{lcm}(m_1, m_2)}$ at $p \mid d$).
2. **Exact Cycle-Index Frobenius Characteristic:**
   $$Z\bigl(A_p^{(q,d)}; \mathbf{p}\bigr) = \frac{1}{pm}\left(p_1^p + (p-1) p_p + p \sum_{\substack{r \mid m \\ r > 1}} \varphi(r)\, p_1 p_r^{(p-1)/r}\right),$$
   collapsing at $m = 1$ to $Z(C_p; \mathbf{p}) = \frac{1}{p}(p_1^p + (p-1)p_p)$.
3. **Exact Schur Multiplicities & Closed-Form Hook Formula:** Every Schur coefficient $c_\lambda = \langle Z(A_p^{(q,d)}), s_\lambda \rangle = \frac{1}{pm}\bigl(f^\lambda + (p-1)\chi^\lambda((p)) + p\sum_{r \mid m, r>1}\varphi(r)\chi^\lambda((r^{(p-1)/r}, 1))\bigr) \in \mathbb{Z}_{\ge 0}$, and for every hook partition $\lambda = (p-k, 1^k)$ ($0 \le k \le p-1$):
   $$c_{(p-k, 1^k)}\bigl(A_p^{(q,d)}\bigr) = \frac{1}{pm}\left(\binom{p-1}{k} + (-1)^k(p-1) + p \sum_{\substack{r \mid m,\, r > 1 \\ r \mid k}} \varphi(r)\,(-1)^{(r-1)(k/r)}\binom{(p-1)/r}{k/r}\right).$$
4. **Closed-Form Jack $\alpha$-Norm & Hall–Littlewood $t$-Norm (100% $d$-Invariant):**
   $$\bigl\|Z(A_p^{(q,d)})\bigr\|_\alpha^2 = \frac{1}{p^2 m^2}\left(p!\,\alpha^p + p(p-1)^2\alpha + p^2\sum_{\substack{r\mid m \\ r>1}}\varphi(r)^2\,r^{(p-1)/r}\left(\frac{p-1}{r}\right)!\,\alpha^{1+(p-1)/r}\right),$$
   $$\bigl\|Z(A_p^{(q,d)})\bigr\|_t^2 = \frac{1}{p^2 m^2}\left(\frac{p!}{(1-t)^p} + \frac{p(p-1)^2}{1-t^p} + p^2\sum_{\substack{r\mid m \\ r>1}}\frac{\varphi(r)^2\,r^{(p-1)/r}((p-1)/r)!}{(1-t)(1-t^r)^{(p-1)/r}}\right).$$

*Proof.* Since $T_0$ generates all translations $\mathbb{F}_p^+$, composing $T_0^{c - d 2^{-v}} \circ T_v$ yields $y \mapsto a y + c$ for every $c \in \mathbb{F}_p$, proving (1) and eliminating $d$ identically. In $\mathbb{F}_p \rtimes C_m$: $\alpha = 1, c = 0$ gives the identity ($p_1^p$); $\alpha = 1, c \neq 0$ gives $p - 1$ translations, each a $p$-cycle ($p_p$); each of the $\varphi(r)$ multipliers $\alpha \in C_m$ of order $r > 1$ together with any $c \in \mathbb{F}_p$ has the unique fixed point $y_* = c/(1-\alpha)$ and acts on $\mathbb{F}_p \setminus \{y_*\}$ as $(p-1)/r$ disjoint $r$-cycles ($p_1 p_r^{(p-1)/r}$), proving (2). By Frobenius reciprocity, $Z(G; \mathbf{p}) = \mathrm{ch}(\mathrm{Ind}_G^{S_p}(\mathbf{1}_G))$, so $c_\lambda = \dim(S^\lambda)^G \in \mathbb{Z}_{\ge 0}$. For a hook $(p-k, 1^k)$ and $\mu = (r^s, 1)$ with $rs = p-1$, stripping the $s$ rim hooks of size $r$ before the final $1$-box can never remove $(1,1)$ (which would leave $\emptyset$ and require size $tr + 1 > r$), so each $r$-hook is stripped purely from the arm (sign $+1$) or purely from the leg (sign $(-1)^{r-1}$); this succeeds iff $r \mid k$, in $\binom{s}{k/r}$ ways with sign $(-1)^{(r-1)(k/r)}$, proving (3). Applying $\langle p_\rho, p_\sigma \rangle_\alpha = \delta_{\rho\sigma} z_\rho \alpha^{\ell(\rho)}$ and $\langle p_\rho, p_\sigma \rangle_t = \delta_{\rho\sigma} z_\rho \prod_i (1 - t^{\rho_i})^{-1}$ directly to the pairwise distinct cycle types in (2) gives (4). $\square$

**Table 1B — Exhaustive Verification of `[P1a]` (`[C]`, `408` `(p, q, v, d)` BFS Group Checks, `0` Discrepancies):**

| $p$ | $q$ | $v$ | $m$ | $\|G\|$ | $d$ Checked | Cyc / Hook Err | $\langle T_1,T_2\rangle$ $d$-Inv | $\|Z\|_1^2$ | $\|Z\|_2^2$ | $\|Z\|_{1/2}^2$ | $\|Z\|_{t=0.5}^2$ |
|---:|---:|---:|---:|---:|:---:|:---:|:---:|---:|---:|---:|---:|
| 5 | 3 | 1 | 2 | 10 | `5/5` | `0 / 0` | `PASS` | `4.00` | `5.600e+01` | `6.875e-01` | `4.634e+01` |
| 5 | 3 | 2 | 4 | 20 | `5/5` | `0 / 0` | `PASS` | `2.00` | `1.800e+01` | `4.219e-01` | `1.372e+01` |
| 5 | 7 | 1 | 1 | 5 | `5/5` | `0 / 0` | `PASS` | `8.00` | `1.600e+02` | `1.750e+00` | `1.569e+02` |
| 7 | 3 | 1 | 6 | 42 | `7/7` | `0 / 0` | `PASS` | `7.00` | `4.060e+02` | `5.938e-01` | `3.788e+02` |
| 7 | 3 | 2 | 2 | 14 | `7/7` | `0 / 0` | `PASS` | `39.00` | `3.486e+03` | `1.594e+00` | `3.350e+03` |
| 11 | 3 | 1 | 10 | 110 | `11/11` | `0 / 0` | `PASS` | `3347.00` | `6.759e+06` | `3.656e+00` | `6.757e+06` |
| 13 | 3 | 1 | 4 | 52 | `13/13` | `0 / 0` | `PASS` | `2305869.00` | `1.887e+10` | `3.100e+02` | `1.887e+10` |
| 17 | 3 | 1 | 16 | 272 | `17/17` | `0 / 0` | `PASS` | `4807666781.00` | `6.301e+14` | `3.676e+04` | `6.301e+14` |
| 19 | 3 | 1 | 3 | 57 | `19/19` | `0 / 0` | `PASS` | `3.744e+13` | `1.963e+19` | `7.141e+07` | `1.963e+19` |

- **Explicit Full Schur Expansions (`[C]`, identical for all $d \in \mathbb{F}_p$):**
  - $p=5, q=3, v=1$ ($m=2$): $Z = s_{(5)} + s_{(3,2)} + s_{(2,2,1)} + s_{(1^5)}$ (`dim = 12 = 5!/10`).
  - $p=5, q=3, v=2$ ($m=4$): $Z = s_{(5)} + s_{(2,2,1)}$ (`dim = 6 = 5!/20`).
  - $p=7, q=3, v=1$ ($m=6$): $Z = s_{(7)} + s_{(4,3)} + s_{(4,2,1)} + s_{(4,1^3)} + s_{(3,2,2)} + s_{(3,1^4)} + s_{(2,2,2,1)}$ (`dim = 120 = 7!/42`).
  - $p=7, q=3, v=2$ ($m=2$): $Z = s_{(7)} + 2s_{(5,2)} + s_{(4,3)} + 3s_{(4,2,1)} + s_{(4,1^3)} + 3s_{(3,2,2)} + 2s_{(3,2,1,1)} + 3s_{(3,1^4)} + s_{(2,2,2,1)}$ (`dim = 360 = 7!/14`).

### 1.3 $2$-Adic Permutations $\Phi_k^{(q,d)} \in S_{2^k}$ and Odd Sector $\Phi_{k,\mathrm{odd}}^{(q,d)} \in S_{2^{k-1}}$ (`[P1b]`, `[C]`)

Let $\Phi_k^{(q,d)}(x) = \sum_{j=0}^{k-1} (T_{q,d}^j(x) \bmod 2)\, 2^j$ on $\mathbb{Z}/2^k\mathbb{Z}$, where $T_{q,d}(x) = x/2$ ($x$ even) and $(qx+d)/2$ ($x$ odd).

**Theorem `[P1b]` (Sylow-$2$ Cycle-Type Rigidity, Even-Branch Recursion, Mod-4 Fixed-Point Dichotomy & Character Laws):**  
For every odd $q \ge 3$, odd $d$, and $k \ge 1$:
1. **Sylow-$2$ Power-of-$2$ Rigidity:** Because $\Phi_k^{(q,d)}(x) \bmod 2^j = \Phi_j^{(q,d)}(x \bmod 2^j)$ for all $1 \le j \le k$, $\Phi_k^{(q,d)}$ acts as an automorphism of the depth-$k$ rooted binary tree, whose automorphism group $W_k \cong C_2 \wr \cdots \wr C_2$ has order $2^{2^k - 1} = 2^{v_2((2^k)!)}$ and is therefore a Sylow $2$-subgroup $\mathrm{Syl}_2(S_{2^k})$. Hence every cycle length of $\Phi_k^{(q,d)}$ and $\Phi_{k,\mathrm{odd}}^{(q,d)}$ is a power of $2$.
2. **Exact Even-Branch Recursion:** Since $T_{q,d}(2u) = u$, $\Phi_k^{(q,d)}(2u) = 2\,\Phi_{k-1}^{(q,d)}(u)$, giving the recursive cycle-type decomposition $\mu(\Phi_k^{(q,d)}) = (1) \sqcup \bigsqcup_{j=1}^k \mu(\Phi_{j,\mathrm{odd}}^{(q,d)})$.
3. **Right-Coset Shift & Sign Theorem:** Since $T_{q,d}^j(d x) \equiv d\,T_{q,1}^j(x) \pmod{2^{k-j}}$ and $d$ is odd, $\Phi_k^{(q,d)}(d x \bmod 2^k) = \Phi_k^{(q,1)}(x)$, i.e. $\Phi_k^{(q,d)} = \Phi_k^{(q,1)} \circ M_d^{-1}$. For all $k \ge 3$, $M_d|_{\mathrm{odd}}$ is an even permutation (as $(\mathbb{Z}/2^k\mathbb{Z})^\times = \langle -1, 5 \rangle$ acts on odd residues by $2^{k-2}$ transpositions and two $2^{k-2}$-cycles), whereas $\mathrm{sgn}(M_d|_{\mathrm{all}, k}) = \mathrm{sgn}(M_d|_{\mathrm{odd}, 2}) = (-1)^{(d-1)/2}$. Thus for all $k \ge 3$:
   $$\mathrm{sgn}\bigl(\Phi_{k,\mathrm{odd}}^{(q,d)}\bigr) = \mathrm{sgn}\bigl(\Phi_{k,\mathrm{odd}}^{(q,1)}\bigr) \quad (\text{100\% } d\text{-invariant}), \qquad \mathrm{sgn}\bigl(\Phi_k^{(q,d)}\bigr) = (-1)^{(d-1)/2}\,\mathrm{sgn}\bigl(\Phi_k^{(q,1)}\bigr).$$
4. **Mod-4 Fixed-Point Dichotomy, $2$-Core Vanishing & Hook Generating Function:** For odd $x$, $\mathrm{bit}_1(\Phi_k^{(q,d)}(x)) = \mathrm{bit}_1(x) \iff q + d \equiv 0 \pmod 4$. Therefore, whenever $q + d \equiv 2 \pmod 4$, $\Phi_{j,\mathrm{odd}}^{(q,d)}$ is fixed-point-free for all $j \ge 2$ and $f(\Phi_k^{(q,d)}) \equiv 2$ for all $k \ge 1$ (fixed points strictly $\{0, 2^{k-1}\}$). For every partition $\lambda \vdash N$ with $2$-core size $|\mathrm{core}_2(\lambda)| > f(\mu)$, Murnaghan–Nakayama yields $\chi^\lambda(\mu) = 0$; on all hook partitions $\lambda = (N-r, 1^r)$,
   $$\sum_{r=0}^{N-1} \chi^{(N-r, 1^r)}(\mu)\, z^r = (1 + z)^{f(\mu) - 1} \prod_{e \ge 1} \bigl(1 - z^{2^e}\bigr)^{m_{2^e}(\mu)}. \quad \square$$

**Computational Verification (`[C]`, `0` Errors across $k = 2..10$ and `9` Maps):**  
All seven structural checks (`Sylow-2 power-of-2`, `even-branch recursion`, `mod-4 fixed-point dichotomy`, `right-coset shift`, `sign invariance/flip`, `2-core vanishing`, and `hook-character GF`) pass with **`0` errors**.

**Table 1C — Exact $N = 8$ ($\Phi_{4,\mathrm{odd}} \in S_8$) and $k = 10$ ($\Phi_{10} \in S_{1024}$) Invariants vs Haar-$S_N$ & Haar-$\mathrm{Syl}_2(S_N)$ (`[C]`):**

| Source | $\mu(\Phi_{4,\mathrm{odd}})$ | $\sum_{\lambda\vdash 8} |\chi^\lambda|$ | $K_{(8),\mu}(0.5)$ | $\sum_\lambda K_{\lambda,\mu}(0.5)$ | $\Phi_{10}$: $\ell(\mu)$ | $\Phi_{10}$: $\max \mu_i$ | $\Phi_{10}$: $f$ | $\Phi_{10}$: $\log_2 z_\mu$ | $\Phi_{10}$: $\log_2(z_\mu 2^\ell)$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `(2,2,1,1,1,1)` | 52 | `0.00002` | `8.19182` | **253** | 64 | **68** | **1476.53** | **1729.53** |
| `7x+1` | `(4,2,1,1)` | 12 | `0.00781` | `5.33594` | **237** | 32 | **54** | **1422.71** | **1659.71** |
| `3x+5` | `(4,2,1,1)` | 12 | `0.00781` | `5.33594` | 149 | 32 | 8 | 892.71 | 1041.71 |
| `3x-1` | `(4,4)` | 20 | `0.06250` | `1.93750` | 136 | 32 | 2 | 912.77 | 1048.77 |
| `3x+9` | `(2,2,2,2)` | 76 | `0.00024` | `3.85425` | 123 | 128 | 6 | 733.73 | 856.73 |
| `3x-7` | `(2,2,2,2)` | 76 | `0.00024` | `3.85425` | 107 | 128 | 6 | 568.14 | 675.14 |
| `5x+1` | `(2,2,2,2)` | 76 | `0.00024` | `3.85425` | 95 | 128 | 2 | 501.92 | 596.92 |
| `3x-5` | `(4,4)` | 20 | `0.06250` | `1.93750` | 76 | 128 | 2 | 443.18 | 519.18 |
| `3x+7` | `(4,4)` | 20 | `0.06250` | `1.93750` | 18 | 256 | 2 | 82.59 | 100.59 |
| `Haar-S_1024` | — | — | — | — | `7.53 ± 2.4` | `633.2` | `1.00` | `35.56 ± 10.4` | `43.09 ± 12.6` |
| `Haar-Syl2` | — | — | — | — | `57.06 ± 32.6` | `120.5` | `0.94` | `346.64 ± 186.4` | `403.69 ± 218.9` |

- **Kill Mechanism (`[R]`):** All Collatz maps exceed Haar-$S_N$ and Haar-$\mathrm{Syl}_2(S_N)$ in $\ell(\mu)$ and $\log_2 z_\mu$ solely because of the recursive even-branch tower $\Phi_k(2u) = 2\Phi_{k-1}(u)$ (`[P1b](2)`), and `3x+1`'s large fixed-point and Jack-norm elevation is a $q + d \equiv 0 \pmod 4$ low-bit artifact replicated within `4%` by manifestly divergent `7x+1`.

---

## 2. Malvenuto–Reutenauer Hopf Algebra ($\mathrm{FQSym}$), $\mathrm{QSym}$ & Bulk Collatz Windows (`Instrument 2`)

### 2.1 Conventions & Exact Hopf-Algebra Self-Test (`[C]`, `0` Discrepancies)

In the fundamental basis $\{\mathbf{F}_\pi : \pi \in S_n\}$ of $\mathrm{FQSym} = \bigoplus_{n \ge 0} \mathrm{FQSym}_n$:
- **Product (shifted shuffle):** $\mathbf{F}_\alpha \cdot \mathbf{F}_\beta = \sum_{\gamma \in \alpha \shuffle \beta[p]} \mathbf{F}_\gamma$ ($\alpha \in S_p, \beta \in S_q$).
- **Coproduct (deconcatenation + standardization):** $\Delta(\mathbf{F}_\pi) = \sum_{j=0}^n \mathbf{F}_{\mathrm{std}(\pi_1\dots\pi_j)} \otimes \mathbf{F}_{\mathrm{std}(\pi_{j+1}\dots\pi_n)}$.
- **Canonical Hopf Morphism $\Phi: \mathrm{FQSym} \to \mathrm{QSym}$:** $\Phi(\mathbf{F}_\pi) = F_{n, \mathrm{Des}(\pi)}$ in Gessel's fundamental basis $\{F_{n, D} : D \subseteq [n-1]\}$, where $i \in \mathrm{Des}(\pi) \iff \pi(i) > \pi(i+1)$. (In the dual basis $\mathbf{G}_\pi = \mathbf{F}_{\pi^{-1}}$, the corresponding morphism uses $\mathrm{Des}(\pi^{-1})$ and value-splitting coproduct $\Delta^*$.)

**Exact Self-Test Verification in `inst2_fqsym_qsym.c` (`[C]`, `0` Errors):**
- Bialgebra axiom $\Delta(\mathbf{F}_\alpha \cdot \mathbf{F}_\beta) = \Delta(\mathbf{F}_\alpha)\cdot\Delta(\mathbf{F}_\beta)$ verified exhaustively across all `93` basis pairs with $p + q \le 5$: **`0` errors**.
- Hopf morphism $\Phi: \mathrm{FQSym} \to \mathrm{QSym}$ verified as both algebra morphism (`p+q <= 5`) and coalgebra morphism (`n = 1..5`): **`0` / `0` errors**.
- Antipode $S$ verified for both left and right axioms $m \circ (S \otimes \mathrm{id}) \circ \Delta = m \circ (\mathrm{id} \otimes S) \circ \Delta = \eta \circ \varepsilon$ across all `33` basis elements ($n = 1..4$): **`0` errors**.
- Hook-Schur identity $s_{(n-k, 1^k)} = \sum_{|D|=k} F_{n, D}$ and RSK uniform identity $\sum_{\pi \in S_n} F_{n, \mathrm{Des}(\pi)} = \sum_{\lambda \vdash n} f^\lambda s_\lambda$ verified for $n = 3, 4, 5$: **`0` errors**.

### 2.2 Bulk Hook-Schur Collapse & Group-Like Coproduct Factorization (`[P2a]`, `[P2b]`)

**Theorem `[P2a]` (Exact Bulk Hook-Schur Projection Theorem):**  
Let $U_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ on odd integers ($q \ge 3$ odd, $d$ odd), and let $p_q = 1 - 2^{-\lfloor \log_2 q \rfloor}$ ($p_3 = 1/2$, $p_5 = p_7 = 3/4$). For every high-altitude window $(X_t, \dots, X_{t+n-1})$ with $X_{t+r} > |d|$, the bulk $\mathrm{QSym}_n$ projection $\Phi(F_{\mathrm{emp}, n})$ converges almost surely under the $2$-adic Haar valuation law $v_t \stackrel{\mathrm{iid}}{\sim} \mathrm{Geom}(1/2)$ to the **purely symmetric, purely hook-supported Schur function**:
$$\Psi_n^{(q)} = \sum_{D \subseteq [n-1]} (1 - p_q)^{|D|} p_q^{n-1-|D|} F_{n, D} = \sum_{k=0}^{n-1} (1 - p_q)^k p_q^{n-1-k} s_{(n-k, 1^k)} \in \Lambda_n,$$
independently of $d$, with identically zero $\mathrm{QSym}_n \setminus \Lambda_n$ asymmetry defect and identically zero non-hook Schur coefficients ($c_\lambda = 0$ for every non-hook $\lambda \vdash n$). By contrast, uniform $S_n$ yields $\frac{1}{n!} p_1^n = \frac{1}{n!}\sum_{\lambda \vdash n} f^\lambda s_\lambda$, which carries strictly positive non-hook Schur coefficient sum $1/12$ at $n = 4$ ($c_{(2,2)} = 2/24$; fundamental mass $1/6$) and $1/12$ at $n = 5$ ($c_{(3,2)} + c_{(2,2,1)} = (5+5)/120$; fundamental mass $5/12$).

*Proof.* Since $q$ is odd and $2^{v_t}$ is even, $|2^{v_t} - q| \ge 1$; hence for $X_t > |d|$ ($|d|/X_t < 1$), $X_{t+1} > X_t \iff 2^{v_t} < q + d/X_t \iff 2^{v_t} < q \iff v_t \le \lfloor \log_2 q \rfloor$, independent of $d$. Under i.i.d. $\mathrm{Geom}(1/2)$ valuations, adjacent descent indicators $d_i = \mathbf{1}[v_{t+i-1} > \lfloor \log_2 q \rfloor]$ are i.i.d. $\mathrm{Bernoulli}(1 - p_q)$, giving $\mathbb{P}(\mathrm{Des} = D) = (1 - p_q)^{|D|} p_q^{n-1-|D|}$. Every hook SYT $T \in \mathrm{SYT}((n-k, 1^k))$ has $1$ at $(1,1)$ and is uniquely determined by the $k$-subset $L(T) \subseteq \{2,\dots,n\}$ placed strictly increasing down the leg; $i + 1$ lies strictly south of $i$ iff $i + 1 \in L(T)$, so $T \mapsto \mathrm{Des}(T) = \{x - 1 : x \in L(T)\}$ bijects $\mathrm{SYT}((n-k, 1^k))$ onto $\{D \subseteq [n-1] : |D| = k\}$. By Gessel's expansion $s_\lambda = \sum_{T \in \mathrm{SYT}(\lambda)} F_{n,\mathrm{Des}(T)}$, $s_{(n-k, 1^k)} = \sum_{|D|=k} F_{n, D}$, yielding the claimed identity. $\square$

**Theorem `[P2b]` (Exact Group-Like $\mathrm{FQSym}$ Coproduct, Rational Support & Bulk $d$-Blindness):**  
For every odd $q \ge 3$, let $F_{\mathrm{RW}, n}^{(q)} = \sum_{\pi \in S_n} \mathbb{P}(\mathrm{std}(0, S_1, \dots, S_{n-1}) = \pi)\,\mathbf{F}_\pi \in \mathrm{FQSym}_n$ with $S_k = \sum_{j=1}^k (\log_2 q - v_j)$, $v_j \stackrel{\mathrm{iid}}{\sim} \mathrm{Geom}(1/2)$. Then:
1. **Exact Group-Like Factorization:** The generating series $\mathcal{F}_{\mathrm{RW}}^{(q)} = \sum_{n \ge 0} F_{\mathrm{RW}, n}^{(q)} \in \widehat{\mathrm{FQSym}}$ is **exact group-like**:
   $$\Delta\bigl(F_{\mathrm{RW}, n}^{(q)}\bigr) = \sum_{j=0}^n F_{\mathrm{RW}, j}^{(q)} \otimes F_{\mathrm{RW}, n-j}^{(q)} \qquad (\forall n \ge 0).$$
   Thus every primal coproduct cut $\Delta_{j, n-j}$ has **identically zero** mutual information ($I_{\mathrm{primal}} \equiv 0$), whereas the dual value-splitting coproduct $\Delta^*_{2,2}$ (acting on $\mathbf{G}_\pi = \mathbf{F}_{\pi^{-1}}$) couples increments across the value cut and has strictly positive entanglement ($I^*_{2,2}(F_{\mathrm{RW}, 4}^{(3)}) = 0.011301$ bits, vs $0$ for uniform $S_4$).
2. **Exact Finite-State Rationality & Forbidden Patterns for $q = 3$:** At $n = 4$ and $n = 5$, all pairwise comparisons among $\{S_0, \dots, S_{n-1}\}$ depend solely on $\min(v_j, 4)$ (since $4\log_2 3 \approx 6.340 < 7 = 4 + 1 + 1 + 1$), making $F_{\mathrm{RW}, 4}^{(3)}$ and $F_{\mathrm{RW}, 5}^{(3)}$ exact dyadic rationals with **exactly `8/24` forbidden $S_4$ patterns** (`1342, 1423, 1432, 2143, 2314, 2413, 3124, 3214`) and **`72/120` forbidden $S_5$ patterns**, and exact total-variation distances $\mathrm{TV}(F_{\mathrm{RW}, 4}^{(3)}, \mathrm{Unif}(S_4)) = 3/8$ and $\mathrm{TV}(F_{\mathrm{RW}, 5}^{(3)}, \mathrm{Unif}(S_5)) = 3/5$.
3. **Complete Bulk $d$-Blindness:** For all high-altitude odd $qx+d$ trajectories ($X_t \gg |d|$), $\log_2 X_{t+1} - \log_2 X_t = \log_2 q - v_t + O(|d|/X_t)$ shares the exact same $d$-independent limit $F_{\mathrm{RW}, n}^{(q)}$.

*Proof.* Under deconcatenation at cut $(j, n-j)$, $\mathrm{std}(S_0, \dots, S_{j-1})$ depends solely on $(v_1, \dots, v_{j-1})$ and $\mathrm{std}(S_j, \dots, S_{n-1})$ depends solely on $(v_{j+1}, \dots, v_{n-1})$; the bridge increment $v_j$ is discarded by standardization on each side, so the two factors are independent and identically distributed to $F_{\mathrm{RW}, j}^{(q)}$ and $F_{\mathrm{RW}, n-j}^{(q)}$, proving (1). For $q = 3$, every single ascent adds $\log_2(3/2) \approx 0.585$ while descents step by $\log_2 3 - v \in \{-0.415, -1.415, \dots\}$; checking all $4^{n-1}$ states $v_j \in \{1, 2, 3, \ge 4\}$ exhaustively determines the exact dyadic weights and forbidden patterns in (2). Since $|d|/X_t \to 0$ cannot alter any strict inequality among finitely many real values $\sum (\log_2 q - v_j)$ (which are bounded away from $0$ by irrationality of $\log_2 q$), (3) follows. $\square$

**Table 2 — Empirical Bulk $\mathrm{FQSym}_n$ / $\mathrm{QSym}_n$ Verification (`[C]`, `240,000` High-Altitude Steps per Map):**

| Map | $[n=4]$ $\mathrm{QSym}_4$ Asym | $c_{(2,2)}$ | $\mathrm{TV}(\mathrm{RW}_3)$ | $\mathrm{TV}(\mathrm{Unif})$ | Forb$_4$ | $I_{\mathrm{prim}, 4}$ | $I_{\mathrm{dual}, 4}$ | $[n=5]$ $\mathrm{QSym}_5$ Asym | Non-Hook $\ell^1$ | $\mathrm{TV}(\mathrm{RW}_3)$ | Forb$_5$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`RW(q=3)` exact** | **`0`** | **`0.00000`** | **`0.00000`** | **`0.37500`** | **`0`** | **`0.000000`** | **`0.011301`** | **`0`** | **`0.00000`** | **`0.00000`** | **`0`** |
| `3x+1` | `0.00008` | `+0.00028` | `0.00394` | `0.37520` | **0** | `0.000000` | `0.011453` | `0.00019` | `0.00036` | `0.00529` | **0** |
| `3x-1` | `0.00015` | `-0.00007` | `0.00283` | `0.37504` | **0** | `0.000000` | `0.011159` | `0.00026` | `0.00015` | `0.00510` | **0** |
| `3x+5` | `0.00018` | `+0.00061` | `0.00313` | `0.37455` | **0** | `0.000001` | `0.011089` | `0.00076` | `0.00085` | `0.00604` | **0** |
| `3x-5` | `0.00023` | `+0.00023` | `0.00378` | `0.37498` | **0** | `0.000009` | `0.011823` | `0.00089` | `0.00006` | `0.00530` | **0** |
| `3x+7` | `0.00012` | `-0.00106` | `0.00220` | `0.37570` | **0** | `0.000006` | `0.011237` | `0.00075` | `0.00085` | `0.00400` | **0** |
| `3x+13` | `0.00008` | `-0.00029` | `0.00348` | `0.37583` | **0** | `0.000001` | `0.010973` | `0.00066` | `0.00072` | `0.00583` | **0** |
| `GeomRW(3)` | `0.00006` | `-0.00038` | `0.00210` | `0.37505` | **0** | `0.000000` | `0.011092` | `0.00144` | `0.00051` | `0.00500` | **0** |
| `5x+1` | `0.00011` | `+0.00075` | `0.40357` | `0.45187` | 26,063 | `0.000003` | `0.010544` | `0.00035` | `0.00060` | `0.50378` | 47,241 |
| `7x+1` | `0.00011` | `+0.00052` | `0.54274` | `0.52749` | 38,661 | `0.000000` | `0.013056` | `0.00041` | `0.00090` | `0.67010` | 65,512 |
| `F2[t]` | `0.00013` | **`+0.12611`** | `0.49910` | `0.58215` | 7,569 | **`0.074071`** | `0.018576` | **`0.10294`** | **`0.08410`** | `0.62500` | 19,020 |
| `IID(S_n)` | `0.00053` | `+0.08254` | `0.37442` | `0.00420` | 79,842 | `0.000006` | `0.000001` | `0.00131` | `0.08313` | `0.59928` | 143,827 |

- **Carry-Free Control Contrast (`[C]`):** Carry-free $\mathbb{F}_2[t]$ (in integer order, where a $v_t = 1$ ascent flips the second-highest bit $b_{m-1} \mapsto 1 \oplus b_{m-1}$ and deterministically forces the next step to descend) dramatically breaks both `[P2a]` and `[P2b]`: $c_{(2,2)} \approx +0.126$, primal coproduct entanglement $I_{\mathrm{prim}, 4} = 0.0741$ bits, and chiral $\mathrm{QSym}_5$ asymmetry `0.1029`. In contrast, all six `3x+d` maps collapse identically onto `GeomRW(3)` (`0` forbidden hits out of `1,440,000` windows).

---

## 3. Cyclic $\mathrm{FQSym}_n$ / $\mathrm{QSym}_n$, Hook-Schur & Jack/HL Atlas on Real Cycles (`Instrument 3`)

### 3.1 Exact Cyclic-Symmetry, Rotation-Invariance & Arrangement-Sensitivity Theorems (`[P3a]`, `[P3b]`)

For any primitive parity vector $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 5$, $S = \sum v_j$), the linear cycle equation defines the strictly positive, pairwise distinct normalized cyclic orbit $y_j(\mathbf{v}) = C_j(\mathbf{v}) / |2^S - q^L|$ (whose order agrees identically with $x_j = \frac{d}{2^S - q^L} C_j(\mathbf{v})$ whenever $d(2^S - q^L) > 0$). Define the cyclic Malvenuto–Reutenauer element $F_{\mathrm{cyc}}^{(n)}(\mathbf{v}) = \frac{1}{L}\sum_{j=0}^{L-1} \mathbf{F}_{\mathrm{std}(y_j, \dots, y_{j+n-1})} \in \mathrm{FQSym}_n$.

**Theorem `[P3a]` (Exact Cyclic $\mathrm{QSym}_4$-Symmetry & Rotation Invariance):**  
For **every** primitive cyclic sequence $(y_0, \dots, y_{L-1})$ ($L \ge 5$) with cyclic descent word $d_j = \mathbf{1}[y_{j+1} < y_j] \in \{0, 1\}$:
1. $F_{\mathrm{cyc}}^{(n)}(\mathbf{v})$ is **exact cyclic-rotation invariant** ($F_{\mathrm{cyc}}^{(n)}(\sigma^r \mathbf{v}) \equiv F_{\mathrm{cyc}}^{(n)}(\mathbf{v})$ for all $r \in \mathbb{Z}/L\mathbb{Z}$), while remaining **genuinely arrangement-sensitive** across non-cyclic permutations of $\mathbf{v}$.
2. The degree-$4$ Gessel projection $\Phi(F_{\mathrm{cyc}}^{(4)}) = \sum_{D \subseteq [3]} w_D F_{4, D}$ lies **identically inside the symmetric subalgebra $\Lambda_4$** (zero $\mathrm{QSym}_4 \setminus \Lambda_4$ asymmetry defect!), with exact non-hook Schur coefficient:
   $$c_{(2,2)}\bigl(\Phi(F_{\mathrm{cyc}}^{(4)})\bigr) = w_{\{2\}} - w_{\{1\}} = w_{\{1,3\}} - w_{\{1,2\}} = \frac{\#(010) - \#(100)}{L} = \frac{\#(101) - \#(110)}{L}.$$

*Proof.* Cyclic shifts of $\mathbf{v}$ cyclically permute the $L$ summands of $F_{\mathrm{cyc}}^{(n)}$, proving exact rotation invariance. In $\mathrm{QSym}_4$, $\Lambda_4 = \mathrm{span}\{s_{(4)}, s_{(3,1)}, s_{(2,2)}, s_{(2,1,1)}, s_{(1^4)}\}$ is cut out by the three linear equations $w_{\{1\}} = w_{\{3\}}$, $w_{\{1,2\}} = w_{\{2,3\}}$, and $w_{\{2\}} - w_{\{1\}} = w_{\{1,3\}} - w_{\{1,2\}}$ (since $s_{(2,2)} = F_{\{2\}} + F_{\{1,3\}}$ while hook Schurs are constant on fixed $|D|$). On any cyclic binary word $(d_0, \dots, d_{L-1})$, every maximal run of `0`s of length $\ge 2$ begins with `100` and ends with `001`, so $\#(100) \equiv \#(001) \implies w_{\{1\}} \equiv w_{\{3\}}$; by `0 <-> 1` duality, $\#(110) \equiv \#(011) \implies w_{\{1,2\}} \equiv w_{\{2,3\}}$. Finally, $\#(010) + \#(110) = \#(*10) = \#(10) = \#(10*) = \#(100) + \#(101)$, so $w_{\{2\}} - w_{\{1\}} \equiv w_{\{1,3\}} - w_{\{1,2\}} = c_{(2,2)}$ identically. $\square$

**Theorem `[P3b]` (Chiral $\mathrm{QSym}_5 \setminus \Lambda_5$ Symmetry Breaking on Non-Palindromic Cycles):**  
At degree $n = 5$, every symmetric function $w \in \Lambda_5 \subset \mathrm{QSym}_5$ satisfies $w_{\{2\}} = w_{\{3\}}$ (because $s_{(4,1)}$ weights $\{1\},\{2\},\{3\},\{4\}$ equally and $s_{(3,2)}$ weights $\{2\}$ and $\{3\}$ equally). On a non-palindromic cyclic descent word (e.g. `110100`, where $\#(0100) = 1 \neq 0 = \#(0010)$), $\Phi(F_{\mathrm{cyc}}^{(5)}) \notin \Lambda_5$ and $\|\Phi(F_{\mathrm{cyc}}^{(5)}) - \Pi_{\Lambda_5}(\Phi(F_{\mathrm{cyc}}^{(5)}))\|_2 > 0$ directly quantifies chiral time-reversal asymmetry. $\square$

### 3.2 Complete Real-Cycle Atlas & Stouffer $Z$-Score Battery (`[C]`, `[R]`)

Enumerating all primitive positive odd cycles ($L \ge 5, |d| \le 199, \gcd(x_{\min}, |d|) = 1$) yields **`413` primitive cycles**:
- `3x+d`: `92` Stratum A ($d>0$), `41` Stratum B ($d>0$), **`0` Stratum A ($d<0$, proved empty since $x < |d| \implies 3x - |d| < 2x \implies U(x) < x$)**, `79` Stratum B ($d<0$).
- `5x+d`: `44` Stratum A, `95` Stratum B.
- `7x+d`: `14` Stratum A, `48` Stratum B.

We extract `8` bit-exact rotation-invariant symmetric/Hopf observables:
1. `qsym5_asym`: $\|\Phi(F_{\mathrm{cyc}}^{(5)}) - \Pi_{\Lambda_5}(\Phi(F_{\mathrm{cyc}}^{(5)}))\|_2$;
2. `c22_nonhook`: $c_{(2,2)}(\Phi(F_{\mathrm{cyc}}^{(4)})) = (\#(010) - \#(100))/L$;
3. `tv_fqsym4_rw`: $\mathrm{TV}(F_{\mathrm{cyc}}^{(4)}, F_{\mathrm{RW}, 4}^{(q)})$;
4. `ent_fqsym4`: $H(F_{\mathrm{cyc}}^{(4)}) = -\sum_\pi p_\pi \log_2 p_\pi$;
5. `mi_coprod22`: $I(\Delta_{2,2}(F_{\mathrm{cyc}}^{(4)}))$;
6. `tv_fqsym5_rw`: $\mathrm{TV}(F_{\mathrm{cyc}}^{(5)}, F_{\mathrm{RW}, 5}^{(q)})$;
7. `ribbon_dom`: cyclic ribbon/run-length concentration $\frac{1}{L}\sum_i \rho_i^2$ of the cyclic descent-run partition $\rho \vdash L$;
8. `jack2_hl_rat`: normalized Jack ($\alpha = 2$) vs Hall–Littlewood ($t = 1/2$) inner-product log-ratio $\frac{1}{L}\ln\bigl(\|p_\rho\|_{\alpha=2}^2 / \|p_\rho\|_{t=1/2}^2\bigr) = \frac{1}{L}\sum_i \ln(2(1 - 2^{-\rho_i}))$.

**Self-Test Verification (`[C]`, `0` Discrepancies):**
- Exact integer vs $O(L)$ log-space cycle solver standardization: **`0` mismatches** across all `413` cycles (`max closure err = 1.236e-17`).
- Theorem `[P3a]` ($\mathrm{QSym}_4$ asymmetry $= 0$): **`0` errors** on all `413` real cycles (`max asym = 1.006e-16`) and all surrogates.
- Bit-exact cyclic-rotation invariance across all **`6,017` cyclic shifts** on all `413` cycles: **`0` errors** (`max diff = 5.551e-17`).
- Arrangement-sensitivity witness (`3x-1`, $x_{\min}=17, L=7, S=11$): real cycle gives `qsym5 = 0.1166, c22 = 0.0000, tv4 = 0.5000, ent4 = 2.8074, rdom = 2.1429`, whereas sorting the exact same valuation multiset $\mathbf{v}$ gives `qsym5 = 0.0000, c22 = -0.1429, tv4 = 0.6250, ent4 = 2.1281, rdom = 4.1429`.

**Table 3A — Stouffer $Z$-Scores (`ObsMean` / $Z_{\mathcal{P}(\mathbf{v})}$ / $Z_{\mathcal{G}(L,S)}$, `400` Null Draws Each) Across All Seven Active Strata (`[C]`, `[R]`):**

| Observable | `3x+d` ($d>0$) Str A ($N=92$) | `3x+d` ($d>0$) Str B ($N=41$) | `3x+d` ($d<0$) Str B ($N=79$) | `5x+d` Str A ($N=44$) | `5x+d` Str B ($N=95$) | `7x+d` Str A ($N=14$) | `7x+d` Str B ($N=48$) |
|---|---|---|---|---|---|---|---|
| `qsym5_asym` | `0.093` / `+1.41` / `+1.31` | `0.069` / `-0.77` / `-1.51` | `0.100` / `+0.16` / `+0.22` | `0.093` / `+0.23` / `-0.29` | `0.091` / `-0.40` / `+0.46` | `0.116` / `-0.58` / `-0.12` | `0.029` / `-0.50` / `+0.33` |
| `c22_nonhook` | `-0.006` / `-1.04` / `-0.96` | `+0.007` / `-0.13` / `-0.05` | `+0.014` / `+1.33` / `+1.36` | `+0.011` / `+0.69` / `+0.83` | `+0.006` / `+0.58` / `+0.63` | `+0.042` / `+0.52` / `+0.83` | `-0.004` / `-0.29` / `-0.26` |
| `tv_fqsym4_rw` | `0.471` / `-2.93` / `-3.23` | `0.493` / `-0.33` / `+0.25` | `0.505` / `+0.35` / `+0.20` | `0.521` / `+0.51` / `-0.68` | `0.497` / `-1.90` / `-0.05` | `0.652` / `-0.57` / `+0.25` | `0.722` / `-0.93` / `-1.04` |
| `ent_fqsym4` | `3.186` / `+0.64` / `+1.26` | `2.889` / `+0.87` / `+0.30` | `2.774` / `+0.65` / `+0.47` | `2.926` / `+1.87` / `+1.09` | `2.822` / `-0.37` / `+1.16` | `2.746` / `+0.12` / `+0.39` | `2.374` / `-0.38` / `+0.18` |
| `mi_coprod22` | `0.064` / `-1.26` / `-1.02` | `0.120` / `+0.23` / `+0.46` | `0.085` / `-0.58` / `-0.63` | `0.082` / `-0.08` / `-0.53` | `0.067` / `-1.36` / `-1.31` | `0.065` / `-1.04` / `-0.88` | `0.158` / `-0.79` / `-0.89` |
| `tv_fqsym5_rw` | `0.745` / `-2.08` / `-2.02` | `0.745` / `+0.55` / `+0.47` | `0.762` / `+0.14` / `+0.33` | `0.751` / `+0.86` / `-0.03` | `0.729` / `-1.42` / `+0.44` | `0.837` / `-0.04` / `+0.43` | `0.892` / `-1.23` / `-1.21` |
| `ribbon_dom` | `2.698` / `+0.94` / `+0.31` | `2.687` / `-1.03` / `-0.56` | `2.782` / `-0.84` / `-0.64` | `2.823` / `-1.51` / `-0.91` | `3.154` / `+1.33` / `-0.03` | `2.536` / `+0.30` / `-0.33` | `2.373` / `+1.05` / `+0.60` |
| `jack2_hl_rat` | `0.132` / `+0.83` / `+0.91` | `0.128` / `+0.54` / `+0.37` | `0.125` / `-1.01` / `-0.94` | `0.125` / `-0.10` / `-0.45` | `0.123` / `-1.11` / `-0.55` | `0.119` / `-0.90` / `-1.01` | `0.135` / `+0.09` / `+0.21` |

**Table 3B — Benchmark Real Cycle Profiles (`[C]`):**

| Map | $x_{\min}$ | $L$ | $S$ | Str | `qsym5` | $c_{(2,2)}$ | `tv4_rw` | `ent4` | `mi22` | `tv5_rw` | `rdom` | `jhl` |
|---|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` | 17 | 7 | 11 | B | `0.1166` | `+0.0000` | `0.5000` | `2.8074` | `0.1696` | `0.8437` | `2.1429` | `0.1379` |
| `3x+5` | 187 | 17 | 27 | B | `0.0832` | `+0.0000` | `0.3033` | `3.2639` | `0.0007` | `0.6250` | `3.0000` | `0.1286` |
| `3x-113` | 769 | 44 | 69 | B | `0.0000` | `+0.0455` | `0.2386` | `3.6775` | `0.0008` | `0.4645` | `2.2273` | `0.1220` |
| `3x+125` | 899 | 74 | 118 | B | `0.0110` | `-0.0135` | `0.2745` | `3.4193` | `0.0056` | `0.3796` | `3.6757` | `0.1215` |
| `3x+143` | 7 | 80 | 140 | A | `0.0354` | `+0.0125` | `0.3313` | `3.8401` | `0.0079` | `0.4813` | `3.6500` | `0.1167` |
| `5x+67` | 17 | 167 | 393 | A | `0.0259` | `-0.0180` | `0.1991` | `3.7684` | `0.0092` | `0.3562` | `3.2754` | `0.1287` |
| `5x+141` | 3197 | 124 | 288 | B | `0.0287` | `+0.0081` | `0.1215` | `3.4025` | `0.0092` | `0.2564` | `4.8871` | `0.1030` |
| `7x-47` | 247 | 15 | 42 | B | `0.1089` | `+0.0667` | `0.6301` | `3.5069` | `0.0280` | `0.8274` | `2.7333` | `0.1108` |

- **Statistical Kill (`[R]`):** Across all `112` tests (`7` active strata $\times$ `8` observables $\times$ `2` null ensembles, Bonferroni $\alpha = 0.05$ threshold $|Z| = 3.51$), **`0/112` tests clear Bonferroni significance**. In genuine Collatz-like **Stratum B**, every single observable sits squarely inside Gaussian noise (`max |Z| = 1.51` for `3x+d`, `1.90` for `5x+d`, `1.23` for `7x+d`). The mild negative dip of `tv_fqsym4_rw` in `3x+d (d>0)` Stratum A (`-2.93 / -3.23`) is purely a small-$x$ ($x_{\min} < d$) boundary artifact that vanishes completely in Stratum B (`-0.33 / +0.25` for $d > 0$, `+0.35 / +0.20` for $d < 0$).

---

## 4. Fast-Kill Synthesis & Reproducibility (`Test 457` — 430 Continents Milestone)

- **Negative Barrier Verdict (`[R]`):** Continent **`C430`** (Symmetric Functions Beyond Plactic — Schur, Hall–Littlewood, Kostka–Foulkes, Jack $\alpha$ — and the Malvenuto–Reutenauer $\mathrm{FQSym}$ / $\mathrm{QSym}$ Combinatorial Hopf Algebra) is **CLOSED / KILLED** (`Test 457`, **`0` LOC Lean**):
  1. Prime-affine Frobenius characteristics, Schur multiplicities, Jack $\alpha$-norms, and Hall–Littlewood $t$-norms are **100% $d$-invariant** (`[P1a]`).
  2. $2$-adic permutation cycle-index, character, Kostka–Foulkes, and Jack invariants are governed by Sylow-$2$ even-branch recursion and $q+d \pmod 4$, matching `3x+1` against divergent `7x+1` within `4%` (`[P1b]`).
  3. Bulk orbit windows collapse onto $d$-blind symmetric hook-Schur functions $\Psi_n^{(q)} \in \Lambda_n$ and group-like $\mathrm{FQSym}$ series (`[P2a]`, `[P2b]`).
  4. Real primitive cycles satisfy exact $\mathrm{QSym}_4$ symmetry (`[P3a]`) and show zero significant deviation from $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$ across all `8` rotation-invariant observables in Stratum B (`[C]`, `[R]`).
- **Reproducibility (`[C]`):** Complete standalone C11 suite (`inst1_symfunc_groups.c`, `inst2_fqsym_qsym.c`, `inst3_cycle_symfunc.c`, `replay.sh`), compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and executed under `ulimit -v 240000` and `timeout 12s` per binary, passes end-to-end in **`5.365 s`** (`exit 0`, **`0` discrepancies** across all self-tests).
