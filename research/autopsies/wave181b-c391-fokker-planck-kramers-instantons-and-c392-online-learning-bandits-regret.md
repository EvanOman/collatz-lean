# Wave 181B — Continent 391 (Fokker–Planck Equations, Kramers–Moyal Expansion, Eyring–Kramers Escape & Onsager–Machlup Instantons) & Continent 392 (Online Learning, Multi-Armed Bandits & No-Regret Optimization: Hedge/MWU, KL-UCB, Lai–Robbins & Swap Regret)

- **Scope:** Elimination Filter Tests **418–419** (Published Continents **391–392**; Candidate Dossier **#162**; fast-kill C11 verification, `0` LOC Lean per `docs/METHODOLOGY.md`).
- **Independent Replay Verification:** Both C11 suites compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings) and independently replayed under `ulimit -v 240000` and `timeout 12s` per binary (`EXIT 0`):
  - **Continent 391 (Test 418 — Fokker–Planck, Kramers–Moyal, Eyring–Kramers & Onsager–Machlup Instantons):** 4 instruments, `4.54 s` total, `6` proved theorem blocks (`Thm 1.1–4.2`, including exact Kramers–Moyal circle-of-convergence oscillation at $\beta_{\mathrm{exact}} = \ln 2$ with amplitude $1/(3\ln 2) = 0.480898$ & `44.87%` Pawula tail error $\beta_{\mathrm{FP}}/\ln 2 = 0.551291$, dyadic-resonance dominance `6.0x` above the smooth $+1/(3x\ln 2)$ well, exact 3-term delay–advance MFPT reduction giving `659.39x` Eyring–Kramers error at $L = 20$, universal $2$-adic doubly-stochasticity & exact zero bidirectional cycle affinity $\mathcal{A}(\mathcal{C}) \equiv 0$, **exact Collatz Escape Instanton** $u_{\mathrm{FW}}^* = \log_2 3 - 4/3 = 0.251629$ (`39.37%` slower than Gaussian OM) with $\mathrm{Geom}(3/4)$ tilt matched to `0.15%–2.3%` on `200k` `2^60` orbits, and exact cubic-circulation = multiset-skewness identity `5.33e-15`), rotation invariance `3.55e-15`, and `13/13` Stratum B null (`|Z| <= 1.46`).
  - **Continent 392 (Test 419 — Online Learning, Multi-Armed Bandits & No-Regret Optimization):** 4 instruments, `18.46 s` total, `5` proved theorem blocks (`Thm 1.1–4.1`, including exact Binomial-tail $2$-adic bandit law & sharp $d$-invariant Lai–Robbins phase transition `0.000e+00` err with KL-UCB/Thompson beating UCB1 by `27.8x–53.5x`, exact $\sqrt{T/\pi}$ zero-gap floor [`0.56413` vs `0.56419`] vs $O(1)$ AdaHedge collapse [`1.50–1.78` mistakes at $T = 10^5$] on mod-$4$ experts, universal $\frac{1}{\lambda}\ln T$ strongly-convex static regret vs $\Theta(T)$ dynamic-regret barrier, zero-sum residue game minimax value $V^* = 2^{-(k-1)}$ / rank $2^{k-2}$ with $O(1/T)$ OMWU beating MWU by `26x–266x` & `<= 9.71e-17` $d$-conjugacy, and exact cyclic hindsight-margin identity `5.551e-17`), rotation invariance `3.331e-16`, and `16/16` Stratum B null (`max |Z| = 0.91`).
- **Gate-0 Verdict:** **BOTH CONTINENTS CLOSED — STRUCTURALLY COMPLETE, GATE-0 NEGATIVE.** Neither Fokker–Planck/Kramers–Moyal expansions, Eyring–Kramers MFPTs, Schnakenberg currents, and Freidlin–Wentzell/Onsager–Machlup instantons nor Lai–Robbins bandit lower bounds, KL-UCB/Thompson/Hedge/Exp3/swap regret, OGD/ONS dynamic regret, and zero-sum self-play separate `3x+1` from cycling `q = 3` maps or obstruct nontrivial `3x+1` cycles.

---

# Part I — Continent 391 (Elimination Filter Test 418): Fokker–Planck Equations, Kramers–Moyal Expansion, Eyring–Kramers Escape & Onsager–Machlup Instantons

# Wave 181B-A — Continent C391 (Test 418): Fokker–Planck Equations, Kramers–Moyal Expansion, Eyring–Kramers Escape & Onsager–Machlup Instantons

**Target:** Odd-accelerated Syracuse dynamics $T_{q,d}(x) = (qx + d)/2^{v_2(qx+d)}$ for $q \in \{3, 5, 7\}$, odd $d \in \mathbb{Z}$, and the complete coprime real-cycle atlas ($|d| \le 199$).
**Epistemic tags:** `[P]` proved theorem, `[C]` exact/numerical computation, `[R]` refuted hypothesis, `[H]` heuristic. **Lean LOC:** `0` (fast-kill negative-barrier phase).

---

## Executive Summary & Elimination Verdict

We audit whether stochastic-PDE and non-equilibrium statistical-mechanics instruments—Kramers–Moyal expansions, Fokker–Planck PDEs, Eyring–Kramers mean first-passage times (MFPT), Schnakenberg network probability currents, and Freidlin–Wentzell / Onsager–Machlup instantons—produce any global obstruction to nontrivial `3x+1` cycles or divergent trajectories.

- **Five exact structural theorems `[P]`** characterize the full non-Gaussian jump physics and explain the sharp failure of 2nd-order Gaussian diffusion approximations (`44.87%` tail-exponent error, `39.37%` instanton-velocity error, oscillatory divergence of the Kramers–Moyal series right at $\beta = \ln 2$, universal $(q,d)$-independence of $2$-adic Schnakenberg fluxes, and exact realization of 100% of primitive cyclic compositions as integer cycles for $d = 2^S - 3^L$).
- **Four diffusion/action hypotheses refuted `[R]`**, including the Gaussian Onsager–Machlup climb speed (decisively falsified by real `2^{60}` peak trajectories, which lock onto the exact non-Gaussian $\mathrm{Geom}(3/4)$ Freidlin–Wentzell instanton to `1–2%`) and any cycle-filtering power of Fokker–Planck/action/current invariants in Stratum B ($x_{\min} \ge |d|$: max $|Z| = 1.46$ across 13 tests over 120 coprime cycles).
- **Elimination Verdict:** **NEGATIVE BARRIER `[P]` — ELIMINATE `C391` AS A GLOBAL OBSTRUCTION.** Every statistical-mechanics functional depends solely on the $d$-blind archimedean jump law or $(q,d)$-conjugate modular transitions and is provably blind to the Diophantine divisibility condition $(2^S - 3^L) \mid C(\mathbf{v})$ separating `3x+1` from `3x-1`, `3x+5`, and `3x+13`.

---

## 1. Exact Kramers–Moyal Expansion & Pawula-Theorem Breakdown

In log-altitude $y = \log_2 x$, the asymptotic ($y \to \infty$) Haar-measure Syracuse master equation for jump $\Delta = a - V$ ($a = \log_2 q$, $V \sim \mathrm{Geom}(1/2)$ on $\mathbb{Z}_{\ge 1}$) is
$$\partial_t P(y,t) = \sum_{v=1}^\infty 2^{-v} P(y + v - a, t) - P(y, t) = \sum_{n=1}^\infty \frac{(-1)^n}{n!} \partial_y^n \big[D^{(n)} P(y,t)\big], \qquad D^{(n)} = \mathbb{E}[(a - V)^n].$$

**Theorem 1.1 `[P]` (Exact Cumulants, Pawula Violation, & Circle-of-Convergence Divergence).**
The jump MGF $M(\theta) = \mathbb{E}[e^{\theta \Delta}] = e^{a\theta}/(2e^\theta - 1)$ ($\theta > -\ln 2$) has cumulants $\kappa_1 = \mu := \log_2 q - 2$ and $\kappa_k = (-1)^k \cdot 2\,\mathrm{Fubini}(k-1)$ for $k \ge 2$, yielding closed-form raw Kramers–Moyal coefficients:
$$D^{(1)} = \mu, \qquad D^{(2)} = \mu^2 + 2, \qquad D^{(3)} = \mu^3 + 6\mu - 6, \qquad D^{(4)} = \mu^4 + 12\mu^2 - 24\mu + 38 > 38 > 0.$$
Because $D^{(4)} > 0$, **Pawula's theorem** forbids any positivity-preserving truncation at finite order $N \ge 3$. Moreover, the closest singularity of $M(\theta)$ to $\theta = 0$ is a simple pole at $\theta = -\ln 2$ with residue $1/q$, so
$$D^{(n)} = (-1)^n \frac{n!}{q (\ln 2)^{n+1}} + O\!\left(\frac{n!}{((\ln 2)^2 + 4\pi^2)^{(n+1)/2}}\right).$$
For $q = 3$, the exact stationary Cramér–Lundberg root $M(\beta_{\mathrm{exact}}) = 1$ is $\beta_{\mathrm{exact}} = \ln 2$, which lies **strictly on the boundary of convergence** of the Kramers–Moyal series: the $n$-th term $\frac{D^{(n)}}{n!}(\ln 2)^n \to (-1)^n/(3\ln 2) \approx \pm 0.480898$ fails to vanish, so the series **diverges by oscillation** (its Cesàro/Abel sum equals $M(\ln 2) - 1 = 0$).

| $q$ | $D^{(1)}$ | $D^{(2)}$ | $D^{(3)}$ | $D^{(4)}$ | $\beta_{\mathrm{FP}} = -2D^{(1)}/D^{(2)}$ | $\beta_{\mathrm{BM}} = -2D^{(1)}/\sigma^2$ | $\beta_{\mathrm{exact}}$ | $\beta_{\mathrm{FP}}/\beta_{\mathrm{exact}}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3` | `-0.415037` | `2.172256` | `-8.561718` | `50.057646` | `+0.382126` | `+0.415037` | `+0.693147` | **`0.551291`** |
| `5` | `+0.321928` | `2.103638` | `-4.035068` | `31.528119` | `-0.306068` | `-0.321928` | `-0.241965` | `1.264928` |
| `7` | `+0.807355` | `2.651822` | `-0.629619` | `26.870217` | `-0.608906` | `-0.807355` | `-0.434256` | `1.402182` |

- **Exact Pawula Truncation Error `[C]`:** For $q = 3$, 2nd-order Fokker–Planck underestimates the true exponential tail decay by **`44.87%`** ($\beta_{\mathrm{FP}}/\ln 2 = 0.551291$; even central-variance Brownian diffusion gives `59.88%`) because strong negative skewness ($\gamma_1 = -3/\sqrt{2} \approx -2.121$) caps upward steps at $\log_2(3/2)$ while leaving downward jumps geometrically unbounded. Conversely, for supercritical $q \in \{5, 7\}$, Fokker–Planck *overestimates* downward-excursion decay by `26.5%` and `40.2%`.
- **Even/Odd Pawula Breakdown `[C]`:** Evaluating $F_N(\beta) = \sum_{n=1}^N \frac{D^{(n)}}{n!}\beta^n = 0$ on $\mathbb{R}_+$ for $q=3$ yields **zero real positive roots** for every odd order $N \in \{3, 5, 7, 9, 11\}$ ($F_N < 0$ everywhere on $\mathbb{R}_+$), while even orders creep slowly toward $\ln 2$ (`N=2: 0.551`, `N=4: 0.682`, `N=6: 0.747`, `N=8: 0.787`, `N=10: 0.815`, `N=12: 0.835` of $\ln 2$). At $n = 16$, $D^{(16)} = +3.543770\times 10^{15}$ matches the pole formula $(-1)^n n!/(3(\ln 2)^{n+1})$ to relative error `1.41e-16`, and the partial sums at $\beta = \ln 2$ oscillate indefinitely between `-0.24044917` and `+0.24044917` (Cesàro mean `0.0000000000`).

**Theorem 1.2 `[P]` (Dyadic-Resonance Dominance Over the Smooth $+d/(qx)$ Potential Well).**
Exhaustive evaluation over all $2^{19}$ odd integers $x \in [1, 2^{20})$ across dyadic octaves $k = \lfloor \log_2 x \rfloor \in [0, 19]$ proves that $D^{(1)}(k) - D^{(1)}_\infty$ is **not** governed solely by the smooth potential-well shift $\delta_{\mathrm{well}}(k) = \frac{d}{q\ln 2}\mathbb{E}_k[x^{-1}]$. Because the unique residue $x^* \in [2^k, 2^{k+1})$ with $qx^* + d \equiv 0 \pmod{2^k}$ has deterministic valuation $v_2(qx^* + d)$ differing from the truncated geometric tail mean $k + 1$, it injects an oscillatory $2$-adic resonance of period $\mathrm{ord}_q(2)$ and amplitude $O(2^{-k})$:
- For `3x+1`, $3x^* + 1 \in \{4\cdot 2^k, 5\cdot 2^k\}$ yields a **period-2 parity shift** $(-1)^{k+1} 2^{-(k-1)}$ that is **`6.0x` larger** than the smooth $+1/(3x\ln 2)$ well (`k=8`: `-1/128 + 0.001302 = -0.006511`; `k=9`: `+1/256 + 0.000651 = +0.004557`).
- `3x-1` exhibits exact sign-flipped resonance; `3x+5` shares the `3x-1` resonance phase ($5 \equiv -1 \pmod 3$) with $5\times$ smooth repulsion; `5x+1` shows period-4 oscillation with exact resonance cancellation at $k \equiv 0 \pmod 4$; `7x+1` shows period-3 oscillation ($\mathrm{ord}_7(2) = 3$).

| Octave $k$ | `3x+1` $\Delta D^{(1)}$ (well) | `3x-1` $\Delta D^{(1)}$ (well) | `3x+5` $\Delta D^{(1)}$ (well) | `5x+1` $\Delta D^{(1)}$ (well) | `7x+1` $\Delta D^{(1)}$ (well) |
|---:|---:|---:|---:|---:|---:|
| `4` | `-0.10434` (`+0.02082`) | `+0.10402` (`-0.02082`) | `+0.22538` (`+0.10409`) | `+0.01244` (`+0.01249`) | `+0.13389` (`+0.00892`) |
| `6` | `-0.02605` (`+0.00521`) | `+0.02603` (`-0.00521`) | `+0.05705` (`+0.02604`) | `+0.03437` (`+0.00313`) | `-0.06027` (`+0.00223`) |
| `8` | `-0.00651` (`+0.00130`) | `+0.00651` (`-0.00130`) | `+0.01431` (`+0.00651`) | `+0.00078` (`+0.00078`) | `+0.00837` (`+0.00056`) |
| `9` | `+0.00456` (`+0.00065`) | `-0.00456` (`-0.00065`) | `-0.00066` (`+0.00326`) | `-0.00742` (`+0.00039`) | `-0.00753` (`+0.00028`) |
| `12` | `-0.00041` (`+0.00008`) | `+0.00041` (`-0.00008`) | `+0.00090` (`+0.00041`) | `+0.00005` (`+0.00005`) | `-0.00094` (`+0.00004`) |
| `19` | `+0.000004` (`+0.000001`) | `-0.000004` (`-0.000001`) | `-0.000001` (`+0.000003`) | `+0.000004` (`+0.000000`) | `+0.000004` (`+0.000000`) |

---

## 2. Exact Eyring–Kramers MFPT & Schnakenberg Network Thermodynamics

### 2A. Exact Delay–Advance Master Equation vs Eyring–Kramers Fokker–Planck MFPT

**Theorem 2.1 `[P]` (Exact Three-Term Delay–Advance Reduction for Reflected MFPT).**
For the reflected Syracuse walk $Y_{t+1} = \max(0, Y_t + a - V_{t+1})$ ($a = \log_2 3$) absorbed at $[L, \infty)$, the infinite-sum backward master equation $\tau(y) = 1 + \sum_{v \ge 1} 2^{-v}\tau(\max(0, y+a-v))$ collapses identically—via the memoryless tail of $\mathrm{Geom}(1/2)$—to a finite three-term delay–advance functional equation in the bulk:
$$2\tau(y) - \tau(y - 1) - \tau(y + \log_2 3 - 1) = 1 \qquad (1 \le y < L),$$
with boundary equations $2\tau(y) - \tau(0) - \tau(y+a-1) = 2$ on $[0, 2-a]$ (giving $\tau(0) = 2 + \tau(\log_2(3/2))$ exactly) and $4\tau(y) - \tau(0) - 2\tau(y+a-1) - \tau(y+a-2) = 4$ on $(2-a, 1)$. The bulk characteristic equation $2 - e^{-\lambda} - e^{\lambda(a-1)} = 0$ has exact real roots $\lambda = 0$ and $\lambda = \ln 2$, enforcing Arrhenius scaling $\tau_{\mathrm{exact}}(0 \to L) \sim C_{\mathrm{exact}} \cdot 2^L$.

By contrast, exact integration of the 2nd-order Fokker–Planck Eyring–Kramers formula gives
$$\tau_{\mathrm{FP}}(0 \to L) = \frac{D^{(2)}}{2|D^{(1)}|^2}\big(e^{\beta_{\mathrm{FP}} L} - 1 - \beta_{\mathrm{FP}} L\big), \qquad C_{\mathrm{FP}} = 6.305309,$$
so $\tau_{\mathrm{exact}}/\tau_{\mathrm{FP}} \sim (C_{\mathrm{exact}}/C_{\mathrm{FP}}) \exp((\ln 2 - \beta_{\mathrm{FP}})L)$ with $\Delta\beta_{\mathrm{Kramers}} = 0.311021$ (`[P]`).

| Barrier $L$ | $\tau_{\mathrm{exact}}$ (`M=64`) | $\tau_{\mathrm{MC}}$ (continuous) | $\tau_{\mathrm{FP}}$ | $\tau_{\mathrm{exact}}/2^L$ | $\tau_{\mathrm{exact}}/\tau_{\mathrm{FP}}$ | $e^{(\ln 2 - \beta_{\mathrm{FP}})L}$ |
|---:|---:|---:|---:|---:|---:|---:|
| `2` | `22.31` | `22.32` | `2.42` | `5.576` | `9.23` | `1.86` |
| `6` | `502.95` | `498.99` | `41.67` | `7.859` | `12.07` | `6.46` |
| `10` | `8392.34` | `8374.40` | `257.51` | `8.196` | `32.59` | `22.43` |
| `12` | `33701.83` | `34140.91` | `583.04` | `8.228` | `57.80` | `41.77` |
| `15` | `269811.88` | `---` | `1903.06` | `8.234` | `141.78` | `106.20` |
| `20` | `8632680.62` | `---` | `13091.96` | **`8.233`** | **`659.39`** | `502.92` |

- **Computed Pre-Factor & Effective Potential `[C]`:** Banded elimination (`M=64`, verified against continuous-space Monte Carlo to `< 1.3%`) locks onto $C_{\mathrm{exact}} \approx 8.233$ ($C_{\mathrm{exact}}/C_{\mathrm{FP}} = 1.306$). At $L = 20$ bits, Fokker–Planck underpredicts escape times by **`659.4x`**. Direct simulation of the stationary reflected walk (`2e6` steps) yields floor atom $\pi(\{0\}) = 0.28691$ (Kac return time $\mathbb{E}_0[\tau_0^+] = 3.4854$) and effective potential $U_{\mathrm{exact}}(y) = -\ln P(y)$ with asymptotic slope $\approx 0.71\text{--}0.75$ (tracking $\ln 2 = 0.693$, nearly $2\times$ steeper than $\beta_{\mathrm{FP}} = 0.382$).

### 2B. Schnakenberg Network Thermodynamics on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ and $\mathbb{Z}/p\mathbb{Z}$

**Theorem 2.2 `[P]` (Exact $2$-Adic Doubly-Stochasticity, Universal $(q,d)$-Invariance, & Bidirectional Gradient Collapse).**
For **every** odd $q \ge 3$, odd $d$, and $k \ge 2$, the exact $2$-adic Syracuse Markov chain $P_{k,q,d}$ on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ ($N = 2^{k-1}$) satisfies:
1. **Doubly stochasticity:** $\sum_r P_{k,q,d}(r \to s) = 1$, giving exact uniform stationary measure $\pi_r = 2^{-(k-1)}$.
2. **Exact $d$-isomorphism:** $\phi_d(r) = d r \pmod{2^k}$ conjugates $P_{k,q,1}$ to $P_{k,q,d}$ identically (verified max error `0.00e+00` for `3x+1`, `3x-1`, `3x+5`).
3. **Exact $(q,d)$-universality of all edge-flux & bidirectional invariants:** Solving $(q^2 - 2^{v_r + v_s}) r \equiv -d(q + 2^{v_r}) \pmod{2^k}$ (always invertible since $q^2 - 2^{v_r+v_s}$ is odd) yields **exactly $\binom{k}{2}$ bidirectional pairs**, $k$ self-loops, exact one-way flux fraction $f_{\mathrm{1way}}(k) = 1 - \frac{k-1}{2^{k-1}-1}$, and exact $L^1$ solenoidal curl ratio $\rho_{\mathrm{curl}}(k) = 1 - 2^{-(k-2)}$—**identically across `3x+1`, `3x-1`, `3x+5`, `5x+1`, and `7x+1`**.
4. **Zero bidirectional cycle affinity & infinite total entropy production:** On every bidirectional edge $r \leftrightarrow s$, $P(r\to s)/P(s\to r) = 2^{v_s - v_r} = e^{\Phi(s) - \Phi(r)}$ ($\Phi(r) = v_r \ln 2$) is an exact potential difference, forcing **$\mathcal{A}(\mathcal{C}) \equiv 0$ around every bidirectional cycle**. All irreversible circulation lives on strictly one-way directed cycles ($\dot{S}_{\mathrm{tot}} = +\infty$; $\epsilon$-regularized $\dot{S}(\epsilon) \sim (1 - k 2^{-(k-1)})\ln(1/\epsilon)$).

| Space | Maps | $f_{\mathrm{1way}}$ | $\rho_{\mathrm{curl}}$ | $\eta_{\mathrm{Frob}}$ | bi-pairs | $\dot{S}_{\mathrm{bi}}$ | $\dot{S}(10^{-3})$ | $\dot{S}(10^{-6})$ | max aff | max 3-cyc aff |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $(\mathbb{Z}/2^4\mathbb{Z})^\times$ | all 5 (`3x±1,3x+5,5x+1,7x+1`) | `4/7 = 0.5714` | `3/4 = 0.7500` | `0.6030` | `6` | `0.1733` | `4.056` | `7.514` | `2 ln 2` | `0.0000` |
| $(\mathbb{Z}/2^5\mathbb{Z})^\times$ | all 5 | `11/15 = 0.7333` | `7/8 = 0.8750` | `0.6589` | `10` | `0.2004` | `5.956` | `10.711` | `3 ln 2` | `0.0000` |
| $(\mathbb{Z}/2^6\mathbb{Z})^\times$ | all 5 | `26/31 = 0.8387` | `15/16 = 0.9375` | `0.6840` | `15` | `0.1814` | `7.511` | `13.131` | `4 ln 2` | `0.0000` |
| $\mathbb{Z}/7\mathbb{Z}$ | `3x+1 == 3x-1 == 3x+5` / `5x+1` | `0.595` / `0.357` | `0.714` / `0.429` | `0.598` / `0.332` | `3` | `0.128` / `0.034` | `4.21` / `2.29` | `7.74` / `4.41` | `1.25` / `0.56` | `0.0000` |
| $\mathbb{Z}/11\mathbb{Z}$ | `3x+1` / `5x+1` / `7x+1` | `0.175`/`0.198`/`0.150` | `0.771`/`0.816`/`0.678` | `0.637`/`0.648`/`0.595` | `37` | `1.97`/`2.08`/`1.67` | `3.23`/`3.50`/`2.74` | `4.35`/`4.78`/`3.70` | `9 ln 2` | `20 ln 2` |
| $\mathbb{Z}/13\mathbb{Z}$ | `3x+1` / `5x+1` / `7x+1` | `0.166`/`0.146`/`0.161` | `0.844`/`0.787`/`0.834` | `0.657`/`0.644`/`0.654` | `56` | `2.77`/`2.56`/`2.63` | `3.97`/`3.62`/`3.80` | `5.08`/`4.59`/`4.87` | `11 ln 2` | `24 ln 2` |
| $\mathbb{Z}/17\mathbb{Z}$ | `3x+1` / `5x+1` / `7x+1` | `0.625` (all 3) | `0.893`/`0.914`/`0.904` | `0.670`/`0.683`/`0.675` | `24` | `0.70`/`0.78`/`0.76` | `5.70`/`5.79`/`5.77` | `9.77`/`9.86`/`9.84` | `7 ln 2` | `8–16 ln 2` |
| $\mathbb{Z}/19\mathbb{Z}$ | `3x+1` / `5x+1` / `7x+1` | `0.104`/`0.110`/`0.111` | `0.860`/`0.888`/`0.891` | `0.668`/`0.671`/`0.671` | `137` | `4.61`/`4.62`/`4.71` | `5.03`/`5.06`/`5.14` | `6.14`/`6.23`/`6.32` | `17 ln 2` | `36 ln 2` |

On $\mathbb{Z}/p\mathbb{Z}$ ($p \nmid q, p \nmid d$), exact doubly-stochasticity and $d$-isomorphism still hold (`[P]`, `3x+1 == 3x-1 == 3x+5` verified at $p=7$), while **$q$-universality breaks** and primitive-root primes ($p \in \{11, 13, 19\}$) sustain massive finite bidirectional 3-cycle affinities up to `36 ln 2 = 24.95` (`[C]`). At $p=7, q=7$, `7x+1` collapses to an i.i.d. reversible reset on $\{1,2,4\}$ ($\rho_{\mathrm{curl}} = 0$).

---

## 3. Exact Freidlin–Wentzell vs Onsager–Machlup Escape Instanton

**Theorem 3.1 `[P]` (Exact Collatz Escape Instanton & Violation of Onsager Time-Reversal Symmetry).**
The Legendre–Fenchel Lagrangian of $\Delta = a - V$ ($w := a - u > 1$) is exactly
$$\Lambda^*(u) = w \ln 2 + (w - 1)\ln(w - 1) - w \ln w \qquad (u < a - 1; \quad \Lambda^*(a-1) = \ln 2),$$
verified numerically against direct $\sup_\theta[\theta u - \Lambda(\theta)]$ to `1.11e-15`. Minimizing $S_{\mathrm{FW}}[\gamma] \ge H \cdot \Lambda^*(u)/u$ over constant-velocity paths $\gamma(t) = u t$ to height $H$ sets $\Lambda(\theta^*(u^*)) = 0 \implies \theta^* = \ln 2 \implies e^{\theta^*} = \frac{w^*}{2(w^*-1)} = 2 \implies w^* = 4/3$:
- **Exact FW Instanton `[P]`:** Optimal slope $u^*_{\mathrm{FW}} = \log_2 3 - \frac{4}{3} = 0.251629$ bits/odd-step, duration $T^*_{\mathrm{FW}}(H) = 3.97410\,H$, action $S^*_{\mathrm{FW}}(H) = H\ln 2$, and Cramér-tilted climb law $V_t \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Geom}(3/4)$ ($p_1 = 0.7500, p_2 = 0.1875, p_3 = 0.0469$).
- **Gaussian OM Instanton `[P]`:** Minimizing $\frac{1}{2D^{(2)}}\sum (\dot{\gamma}_t - D^{(1)})^2$ predicts time-reversed descent $u^*_{\mathrm{OM}} = |D^{(1)}| = 2 - \log_2 3 = 0.415038$ ($w^*_{\mathrm{OM}} = 1.169925$), $T^*_{\mathrm{OM}}(H) = 2.40942\,H$, and $S^*_{\mathrm{OM}}(H) = \beta_{\mathrm{FP}} H = 0.382126\,H$. True Collatz escapes are **`39.37%` slower** than Gaussian Onsager–Machlup predicts ($u^*_{\mathrm{FW}}/u^*_{\mathrm{OM}} = 0.606281$).

| Empirical Dataset (`x0 -> pk`, $H \ge 10$ bits) | $N_{\mathrm{traj}}$ | $\overline{H}$ | $\overline{T}$ | Pooled $\hat{u} = \overline{H}/\overline{T}$ | $\overline{v_2}$ | $\hat{p}(v=1)$ | $\hat{p}(v=2)$ | $\hat{p}(v=3)$ | $S_{\mathrm{FW}}^{\mathrm{macro}}/H$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Exact FW Instanton Theory `[P]`** | — | — | — | **`0.25163`** | **`1.33333`** | **`0.7500`** | **`0.1875`** | **`0.0469`** | **`0.6931`** |
| **Gaussian OM Theory `[R]`** | — | — | — | `0.41504` | `1.16993` | — | — | — | — |
| `3x+1`, `200k` rand odd $\in [2^{59}, 2^{60})$ | `144` | `11.48` | `46.69` | **`0.24583`** | **`1.33913`** | **`0.7455`** | **`0.1911`** | **`0.0470`** | `0.7413` |
| `3x-1`, `200k` rand odd $\in [2^{59}, 2^{60})$ | `166` | `11.52` | `45.42` | **`0.25366`** | **`1.33130`** | **`0.7507`** | **`0.1870`** | **`0.0480`** | `0.7298` |
| `3x+5`, `200k` rand odd $\in [2^{59}, 2^{60})$ | `161` | `11.25` | `48.97` | **`0.22969`** | **`1.35528`** | **`0.7349`** | **`0.2003`** | **`0.0467`** | `0.7426` |
| `3x+1`, all odd $\in [1, 2^{18}]$ | `84` | `11.25` | `37.55` | `0.29961` | `1.28535` | `0.7682` | `0.1880` | `0.0339` | `0.7329` |
| `3x-1`, all odd $\in [1, 2^{18}]$ | `91` | `10.90` | `39.64` | `0.27501` | `1.30995` | `0.7582` | `0.1927` | `0.0322` | `0.7326` |
| `3x+5`, all odd $\in [1, 2^{18}]$ | `120` | `11.22` | `42.52` | `0.26380` | `1.32118` | `0.7505` | `0.1832` | `0.0609` | `0.7256` |

- **Empirical Verdict `[C]`/`[R]`:** High-altitude deterministic peak ascents lock onto the exact FW $\mathrm{Geom}(3/4)$ instanton within `0.15–2.3%` on `3x+1` and `3x-1` (refuting Gaussian OM `[R]`). In `min -> pk` mode ($N \approx 620\text{--}639$), boundary conditioning on exact extrema raises $\hat{u}$ slightly to `0.286–0.291` at $H \ge 10$ and relaxes toward $0.2516$ at larger $H$ (`3x+5`, $H \ge 20$: $\hat{u} = 0.2405$, $S_{\mathrm{FW}}/H = 0.6937$).

---

## 4. Real-Cycle Action & Probability-Current Atlas (`3x+d`, $|d| \le 199$, plus `5x±1`, `7x±1`)

Scanning odd $x \le 250{,}000$ across all 200 odd $d \in [-199, 199]$ (and $x \le 300{,}000$ for `5x±1`, `7x±1`) discovers **266 coprime primitive cycles** after removing **710 scaled clones** ($\gcd(x_{\min}, |d|) > 1$, whose inclusion would replicate `3x-1` ($x_{\min}=17, L=7$) 100 times and fabricate a spurious $8\sigma$ artifact!). For `3x+d` ($L \ge 5$): **212 coprime cycles** (`Stratum A`: `92`; `Stratum B`: `120`; $d > 0$: `133`; $d < 0$: `79`; max $L = 80$).

**Theorem 4.1 `[P]` (Two Exact Cycle-Atlas Identities).**
1. **Cubic-Current Telescoping:** On any closed discrete bridge $\tilde{B}_t$ with jumps $\Delta_t = \bar{v} - v_t$, the cubic circulation $J_{\mathrm{asym}}(\mathbf{v}) = \frac{1}{L}\sum_t (\tilde{B}_t \tilde{B}_{t+1}^2 - \tilde{B}_t^2 \tilde{B}_{t+1})$ telescopes identically via $\sum (\tilde{B}_{t+1}^3 - \tilde{B}_t^3) = 0$ to $\frac{1}{3L}\sum_t (v_t - \bar{v})^3$ (a pure multiset skewness invariant, verified to `5.33e-15`). We therefore supplement $J_{\mathrm{asym}}$ with two strictly time-reversal-odd probability currents: height-weighted $J_{\mathrm{rev}}(\mathbf{v}) = \frac{1}{2L}\sum_t (\tilde{B}_t + \tilde{B}_{t+1})\Delta_t^2$ and valuation-space $J_{\mathrm{asym},2}(\mathbf{v}) = \frac{1}{L}\sum_t v_t v_{t+1}(v_{t+1} - v_t)$.
2. **Negative-$d$ Stratum A Exclusion:** For every odd $d < 0$, no positive cycle has $x_{\min} < |d|$, since $T(x_{\min}) \le (3x_{\min} - |d|)/2 < x_{\min}$ (`Stratum A & d < 0`: `0` cycles).

Exact integer bridge arithmetic $I_t = L^2 \tilde{B}_t$ guarantees strict rotation invariance across all 8 invariants and all 266 cycles (max error **`3.55e-15`** $< 10^{-14}$). Each cycle is compared against $M = 2000$ exact uniform $\mathrm{Geom}(1/2)$ bridges $\mathcal{G}(L,S)$ and $M = 2000$ multiset permutations $\mathcal{P}(\mathbf{v})$ (Stouffer $Z = \sum z_i / \sqrt{N}$):

| Invariant | Stratum A ($N=92$, $d>0$) vs $\mathcal{G}$ | Stratum A vs $\mathcal{P}$ | **Stratum B ($N=120$) vs $\mathcal{G}$** | **Stratum B vs $\mathcal{P}$** | Stratum B $d>0$ ($N=41$) vs $\mathcal{G}$ | Stratum B $d<0$ ($N=79$) vs $\mathcal{G}$ |
|---|---:|---:|---:|---:|---:|---:|
| `s_FW` (FW action/step) | `+0.68` | *exact multiset* | **`+0.38`** | *exact multiset* | `+0.94` | `-0.21` |
| `s_OM` (OM action/step) | `+1.19` | *exact multiset* | **`+0.92`** | *exact multiset* | `+1.80` | `-0.17` |
| `s_kin` (kinetic 2-step) | `+0.84` | `-0.40` | **`+1.04`** | **`+0.64`** | `+1.96` | `-0.13` |
| `I_inst` (instanton arc) | `+1.32` | `+0.84` | **`-0.22`** | **`-0.73`** | `-0.48` | `+0.08` |
| `J_asym` (cubic = skew/3) | `+1.24` | *exact multiset* | **`+1.46`** | *exact multiset* | `+2.61` | `-0.09` |
| `J_rev` (time-odd well) | `-2.38` | **`-2.78`** | **`-0.55`** | **`-0.22`** | `-0.07` | `-0.63` |
| `J_asym2` (time-odd $v$) | `+2.44` | `+1.61` | **`-0.48`** | **`-0.09`** | `-0.71` | `-0.07` |
| `TV_U` (potential TV) | `-0.81` | `-0.49` | **`-0.63`** | **`-0.65`** | `-1.56` | `+0.37` |

- **Null Result in Stratum B `[R]`:** In the asymptotic regime $x_{\min} \ge |d|$ (the sole regime applicable to any nontrivial `3x+1` cycle), **zero** of 13 invariant-null tests reach $|Z| = 1.5$ (max $|Z| = 1.46$). The weak `2.4–2.8σ` time-irreversible current in Stratum A ($J_{\mathrm{rev}}, J_{\mathrm{asym},2}$) is purely a low-altitude $+d/(3x_{\min})$ floor-bounce effect that vanishes identically in Stratum B ($Z = -0.22, -0.09$). For `5x+1` ($x_{\min} \in \{1, 13, 17\}$, $L \in \{2, 3\}$), `5x-1` ($x=1$), and `7x+1` ($x=1$), all cycles have $L \le 3$ and fall squarely within $\mathcal{G}(L,S)$ ($|z| \le 1.75$).

**Theorem 4.2 `[P]` (Complete Composition Realizability / Fokker–Planck Blindness Barrier).**
Whenever $d = 2^S - 3^L > 0$ (or $-(3^L - 2^S)$), the denominator of the rational cycle equation $x_0(\mathbf{v}) = d \cdot C(\mathbf{v})/(2^S - 3^L)$ cancels identically, so **100% of all primitive cyclic compositions** in $\mathcal{G}(L,S)$—including both time-reversed orientations $\mathbf{v}, \mathbf{v}^{\mathrm{rev}}$ with opposite signs of $J_{\mathrm{rev}}, J_{\mathrm{asym},2}$—occur as exact positive integer cycles of $T_{3,d}$ (verified explicitly at $(L,S)=(5,8), d=13$: all `7/7` primitive cyclic compositions occur as coprime Stratum B cycles at $x_{\min} \in \{211, 227, 251, 259, 283, 287, 319\}$). Consequently, no Fokker–Planck, Kramers–Moyal, Freidlin–Wentzell, Onsager–Machlup, or probability-current functional of $\mathbf{v}$ can ever exclude a valuation word from realizing an integer cycle without directly encoding the global divisibility $(2^S - 3^L) \mid C(\mathbf{v})$.

---

## 5. Summary of Refuted Hypotheses `[R]` & Structural Barrier Taxonomy

1. **H1 `[R]` — 2nd-Order Fokker–Planck Tail & Kramers Escape Fidelity:** Refuted analytically and numerically. Truncating at $N=2$ incurs a `44.87%` tail-exponent error ($\beta_{\mathrm{FP}}/\ln 2 = 0.5513$) and underpredicts barrier escape times by `659.4x` at $L=20$ (`[P]`/`[C]`); odd higher truncations ($N = 3,5,7,9,11$) have no real positive tail root at all.
2. **H2 `[R]` — Gaussian Onsager–Machlup Time-Reversed Escape Instanton:** Refuted both theoretically (`u*_FW / u*_OM = 0.6063`) and empirically on `200k` real `2^{60}` trajectories, whose climbs follow $\mathrm{Geom}(3/4)$ (`p1 = 0.746–0.751`, `mean_v2 = 1.331–1.339`, $\hat{u} = 0.246–0.254$) rather than Gaussian OM ($u^*_{\mathrm{OM}} = 0.4150$, $w^*_{\mathrm{OM}} = 1.1699$).
3. **H3 `[R]` — $2$-Adic or Modular Schnakenberg Current Separation Across `3x+d`:** Refuted by Theorem 2.2 (`[P]`). All edge-flux, curl-current, and bidirectional entropy-production invariants on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ are identically equal across all odd $(q,d)$, and $\mathbb{Z}/p\mathbb{Z}$ currents are identical across all $d$ with $p \nmid d$.
4. **H4 `[R]` — Cycle Action / Instanton / Probability-Current Obstruction in Stratum B:** Refuted across 120 coprime Stratum B cycles (`max |Z| = 1.46`) and explained structurally by Theorem 4.2 (`[P]`): for $d = 2^S - 3^L$, 100% of primitive cyclic compositions in $\mathcal{G}(L,S)$ realize exact integer cycles. *(Note on heuristics `[H]`: the smooth $+d/(qx)$ well predicts only the $O(x^{-1})$ floor-bounce asymmetry in Stratum A, not high-altitude cycle existence.)*

---

## Verdict

- **Continent `C391` (Test `418`) Status:** **ELIMINATED as a global Collatz proof route (Negative Barrier `[P]`).**
- **Net Scientific Yield:** Exact Kramers–Moyal pole divergence at $\beta = \ln 2$ (`[P]`), exact 3-term delay–advance MFPT reduction and $659\times$ Eyring–Kramers breakdown at $L=20$ (`[P]`/`[C]`), universal $(q,d)$-invariance and zero bidirectional cycle affinity on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ (`[P]`), empirical confirmation of the non-Gaussian $\mathrm{Geom}(3/4)$ Freidlin–Wentzell instanton over Gaussian Onsager–Machlup on `2^{60}` trajectories (`[P]`/`[C]`/`[R]`), and the exact Stratum B null + complete-composition realizability barrier (`[P]`/`[R]`).

## Reproducibility

Four standalone C11 programs (`inst1_km_pawula.c`, `inst2_kramers_current.c`, `inst3_instanton.c`, `inst4_cycle_atlas.c`) orchestrated by `replay.sh`:
- **Build:** `gcc -O2 -Wall -Wextra -Werror -std=c11 <src>.c -o <bin> -lm` (`0` warnings, `0` errors).
- **Resource envelope:** every binary executed under `ulimit -v 240000` and `timeout 12s`.
- **Verified runtimes (exit code `0`):** `inst1_km_pawula` `32 ms`, `inst2_kramers_current` `2382 ms`, `inst3_instanton` `279 ms`, `inst4_cycle_atlas` `1690 ms` (**total `4.39 s`**).
- **Invariance & precision checks:** closed-form vs direct KM moments `< 1e-12`; closed-form vs numerical $\Lambda^*(u)$ `1.11e-15`; exact $2$-adic $d$-conjugacy `0.00e+00`; rotation invariance across all 8 cycle invariants and 266 coprime cycles `3.55e-15`; cubic-current telescoping identity `5.33e-15`.

---

# Part II — Continent 392 (Elimination Filter Test 419): Online Learning, Multi-Armed Bandits & No-Regret Optimization

# Wave 181B-B — Continent C392 (Test 419): Online Learning, Multi-Armed Bandits & No-Regret Optimization

**Target:** Odd-accelerated Syracuse dynamics $T_{q,d}(x) = (qx + d)/2^{v_2(qx+d)}$ for $q \in \{3, 5, 7\}$, odd $d \in \mathbb{Z}$, and the complete coprime real-cycle atlas ($|d| \le 199$).
**Epistemic tags:** `[P]` proved theorem, `[C]` exact/numerical computation, `[R]` refuted hypothesis, `[H]` heuristic. **Lean LOC:** `0` (fast-kill negative-barrier phase).

---

## Executive Summary & Elimination Verdict

We audit whether online-learning, stochastic bandit, and no-regret optimization instruments—Lai–Robbins asymptotic bandit lower bounds, UCB1/KL-UCB/Thompson Sampling on $2$-adic and mod-$p$ residue arms, Hedge/MWU, AdaHedge, Exp3, Blum–Mansour swap regret, online convex optimization (OGD, Mirror Descent/EG, FTRL, ONS, dynamic path-length regret), zero-sum residue self-play, and rotation-invariant real-cycle regret functionals—yield any global obstruction to nontrivial `3x+1` cycles or divergent trajectories.

- **Five exact structural theorems `[P]`** characterize the complete online-learning geometry of Syracuse dynamics: (1) an exact closed-form Binomial-tail arm-mean law on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ with a sharp phase transition between $C_{\mathrm{LR}} = 0$ (where KL-UCB achieves exact $R_T \equiv K/2$) and $C_{\mathrm{LR}} \in (0,\infty)$, identically invariant to all odd $d$ (plus exact CRT degeneracy on $\mathbb{Z}/p\mathbb{Z}$); (2) an exact $\frac{1}{\sqrt{\pi}}\sqrt{T}$ zero-gap regret floor on blind valuation experts vs $O(1)$ constant-regret collapse on $2$-adic mod-4 experts; (3) a $(q,d)$-universal $\frac{1}{\lambda}\ln T$ strongly-convex static-regret slope alongside a linear $\Theta(T)$ dynamic-regret barrier; (4) exact minimax value $V^* = 2^{-(k-1)}$ and rank collapse $\mathrm{rank}(P_k^{(q,d)}) = 2^{k-2} = N/2$ in zero-sum residue prediction games; and (5) an exact combinatorial identity for cyclic hindsight margin plus the Complete Composition Realizability blindness barrier.
- **Four online-learning / regret hypotheses refuted `[R]`**, including any $d$-sensitivity of stochastic bandit difficulty, any cross-map adversarial or swap-regret separation on high-altitude orbits, sublinear dynamic-regret tracking of valuation streams, and any cycle-filtering signal in Stratum B ($x_{\min} \ge |d|$: max $|Z| = 0.91$ across all 16 invariant-null tests over 120 coprime cycles).
- **Elimination Verdict:** **NEGATIVE BARRIER `[P]` — ELIMINATE `C392` AS A GLOBAL OBSTRUCTION.** Every bandit, expert, OCO, self-play, and cyclic-regret functional depends exclusively on $d$-conjugate modular transitions or the $d$-blind archimedean jump law and cannot detect the global Diophantine divisibility $(2^S - 3^L) \mid C(\mathbf{v})$.

---

## 1. Exact Multi-Armed Bandits on Collatz Residue-Class Arms ($V_k$ & $\mathbb{Z}/p\mathbb{Z}$)

On $V_k = (\mathbb{Z}/2^k\mathbb{Z})^\times$ ($K = 2^{k-1}$ arms, $k \in \{3, 4, 5\}$), pulling arm $a \in V_k$ queries a fresh high-altitude odd integer $x \equiv a \pmod{2^k}$ and observes bounded contraction reward $r_H(x) = \mathbf{1}_{T^H(x) < x} \in \{0, 1\}$ (with $H = 1$ reducing for $q = 3$ to the one-step valuation indicator $r_{\mathrm{val}}(x) = \mathbf{1}_{v_2(3x+d) \ge 2}$). For large $x$, $T^H(x) < x \iff S_H(x) := \sum_{j=0}^{H-1} v_2(q T^j(x) + d) \ge S_{\min}(q, H) := \lceil H \log_2 q \rceil$.

**Theorem 1.1 `[P]` (Exact Binomial-Tail Arm-Mean Law, Sharp $C_{\mathrm{LR}}$ Phase Transition, & Universal $d$-Invariance).**
For every odd $q \ge 3$, odd $d \in \mathbb{Z}$, $k \ge 2$, and horizon $H \ge k - 1$:
1. **Binomial Stopping-Time Partition:** By the $2$-adic parity-vector bijection, as $a$ ranges over $V_k$, the number of Syracuse steps $\tau_k(a) \in \{0, 1, \dots, k-1\}$ completed before the $k - 1$ known parity bits are exhausted has exact multiplicity $\binom{k-1}{\tau}$—independent of both $q$ and $d$—leaving $R = H - \tau$ i.i.d. $\mathrm{Geom}(1/2)$ valuations on $\mathbb{Z}_{\ge 1}$. Setting $D := S_{\min}(q, H) - (k - 1)$, every arm in class $\tau$ has exact $2$-adic mean
   $$\mu_\tau^{(H)}(k; q, d) = \begin{cases} 1, & D \le H - \tau, \\ 2^{-(D-1)} \displaystyle\sum_{j=0}^{H-\tau-1} \binom{D-1}{j}, & D > H - \tau. \end{cases}$$
2. **Sharp Phase Transition:** When $\lceil H \log_2(q/2) \rceil < k$ ($D \le H$), the unique optimal arm $\tau = 0$ ($a^* \equiv -dq^{-1} \pmod{2^k}$) has $\mu^* = 1$ deterministically, so $\mathrm{KL}(\mu_\tau \| 1) = +\infty$ and **$C_{\mathrm{LR}} = 0$**. On $r_{\mathrm{val}}$ ($H = 1$), exact KL-UCB never re-pulls any $\mu_a = 0$ arm (since $U_a(t) = 1 - t^{-1/N_a} < 1 = U_{a^*}(t)$) and achieves **exact constant regret $R_T \equiv K/2$** for all $T \ge K$, whereas Hoeffding-based UCB1 still suffers $\Theta(K \ln T)$ regret. When $\lceil H \log_2(q/2) \rceil \ge k$ ($D > H$), every arm has $\mu_\tau \in (0, 1)$ strictly and exact finite **Lai–Robbins constant**
   $$C_{\mathrm{LR}}(k, H; q, d) = \sum_{\tau=1}^{k-1} \binom{k-1}{\tau} \frac{\mu_0 - \mu_\tau}{\mathrm{KL}(\mu_\tau \,\|\, \mu_0)} \in (0, \infty).$$
3. **Complete $d$-Invariance & CRT Degeneracy:** Multiplication $\phi_d(x) = dx$ conjugates $T_{q,1}$ to $T_{q,d}$ on $\mathbb{Z}_2^\times$, forcing $\mu_{da \bmod 2^k}^{(H)}(k; q, d) = \mu_a^{(H)}(k; q, 1)$ and $C_{\mathrm{LR}}(k, H; q, d) \equiv C_{\mathrm{LR}}(k, H; q, 1)$ identically across all odd $d$. On $\mathbb{Z}/p\mathbb{Z}$ ($p \nmid 2q$), CRT independence of $\mathbb{Z}/p\mathbb{Z}$ and $\mathbb{Z}_2$ forces all archimedean arm means to be identical ($\Delta_a \equiv 0$, $C_{\mathrm{LR}} = 0$).

Exact verification across all $k \in \{3, 4, 5\}$, $H \in \{1, 3, 5, 6, 8, 10\}$, and all five maps confirms zero error against both the Binomial-tail formula (`0.000e+00`) and $d$-conjugacy (`0.000e+00`) `[C]`:

| $(k, H)$ | $K$ | $S_{\min}(3,H)$ | `3x+1 == 3x-1 == 3x+5` ($\mu^*$, $C_{\mathrm{LR}}$) | `5x+1` ($\mu^*$, $C_{\mathrm{LR}}$) | `7x+1` ($\mu^*$, $C_{\mathrm{LR}}$) |
|---|---:|---:|---:|---:|---:|
| `(3, 1)` | `4` | `2` | `1.0000`, **`0.0000`** | `1.0000`, `0.0000` | `1.0000`, `0.0000` |
| `(3, 3)` | `4` | `5` | `1.0000`, **`0.0000`** | `0.6875`, `3.2468` | `0.3438`, `4.1299` |
| `(3, 5)` | `4` | `8` | `0.9688`, `2.0629` | `0.5000`, `4.9380` | `0.1938`, `5.3351` |
| `(3, 6)` | `4` | `10` | `0.9375`, **`2.8978`** | `0.5000`, `5.4126` | `0.2120`, `5.7765` |
| `(4, 8)` | `8` | `13` | `0.9805`, **`4.9859`** | `0.5000`, `12.2702` | `0.1796`, `12.9569` |
| `(5, 10)` | `16` | `16` | `0.9941`, **`7.9227`** | `0.5000`, `24.7082` | `0.1537`, `25.9317` |

Running exact **UCB1**, **KL-UCB** (safeguarded Newton solver to `1e-13`), and **Beta–Bernoulli Thompson Sampling** on real deterministic high-altitude Collatz arithmetic sequences $x_n = x_{\mathrm{base}} + a + n \cdot 2^k$ ($x_{\mathrm{base}} \approx 2^{50}$) yields `[C]`:

| Config / Map | $C_{\mathrm{LR}}$ | UCB1 $R(10^5)$ (`R/lnT`) | KL-UCB $R(10^5)$ (`R/lnT`) | Thompson $R(10^5)$ (`R/lnT`) | KL-UCB $R(10^3 \to 10^4 \to 10^5)/\ln T$ |
|---|---:|---:|---:|---:|---|
| `(3,1) 3x+1` | `0.0000` | `46.00` (`3.996`) | **`2.00`** (`0.174`) | `2.90` (`0.252`) | `0.290 -> 0.217 -> 0.174` (exact $O(1)$) |
| `(3,6) 3x+1` | `2.8978` | `285.41` (`24.791`) | **`32.63`** (`2.835`) | `19.30` (`1.676`) | `1.856 -> 2.502 -> 2.835` |
| `(3,6) 3x-1` | `2.8978` | `282.59` (`24.546`) | `25.45` (`2.211`) | `19.93` (`1.731`) | `1.485 -> 1.830 -> 2.211` |
| `(3,6) 3x+5` | `2.8978` | `280.67` (`24.379`) | `28.56` (`2.481`) | `18.70` (`1.624`) | `1.635 -> 2.196 -> 2.481` |
| `(3,6) 5x+1` | `5.4126` | `240.39` (`20.880`) | `59.20` (`5.142`) | `41.63` (`3.616`) | `3.410 -> 4.783 -> 5.142` |
| `(3,6) 7x+1` | `5.7765` | `408.43` (`35.476`) | `56.21` (`4.882`) | `42.55` (`3.695`) | `3.146 -> 4.161 -> 4.882` |
| `(4,8) 3x+1` | `4.9859` | `950.57` (`82.565`) | **`51.96`** (`4.513`) | `30.35` (`2.636`) | `2.932 -> 4.054 -> 4.513` |
| `(4,8) 5x+1` | `12.2702` | `537.05` (`46.648`) | `122.91` (`10.676`) | `87.80` (`7.627`) | `7.366 -> 9.503 -> 10.676` |
| `(4,8) 7x+1` | `12.9569` | `1029.08` (`89.385`) | `133.53` (`11.598`) | `94.03` (`8.168`) | `7.253 -> 9.870 -> 11.598` |
| `(5,10) 3x+1` | `7.9227` | `2282.69` (`198.272`) | **`82.08`** (`7.129`) | `42.69` (`3.708`) | `3.310 -> 5.840 -> 7.129` |
| `(5,10) 5x+1` | `24.7082` | `1086.04` (`94.332`) | `258.03` (`22.412`) | `195.20` (`16.955`) | `15.120 -> 19.908 -> 22.412` |

- **Hoeffding Variance Penalty & $2$-Adic Quasi-Periodicity `[C]`:** At `(5,10)` on `3x+1`, $\mu^* = 0.9941$ lies near the Bernoulli boundary where UCB1's variance-blind Hoeffding radius inflates regret **`27.8x` over KL-UCB** (`198.3` vs `7.13` per $\ln T$) and **`53.5x` over Thompson Sampling**. Replacing sequential $2$-adic quasi-periodic pulls with i.i.d. random pulls $x \equiv a \pmod{2^k}$ gives statistically matching `(3,6)` KL-UCB / Thompson slopes (`2.22–2.83` / `1.66–1.85` per $\ln T$).
- **$\mathbb{Z}/p\mathbb{Z}$ Arms ($p \in \{7, 11, 13, 17\}$) `[C]`:** Empirical $r_5$ means collapse to the CRT-degenerate constant across all arms (`[0.7715, 0.7755]` vs `0.7734` for $q=3$; `[0.2720, 0.2765]` vs `0.2744` for $q=5$; `[0.0805, 0.1005]` vs `0.0898` for $q=7$). Even for the modular self-loop reward $r_{\mathrm{stay}} = \mathbf{1}_{T(x) \equiv x \pmod p}$, $d$-conjugacy forces `3x+1 == 3x-1 == 3x+5` identically (`C_LR = 5.4922, 9.3450, 10.5877, 13.6535` at $p = 7, 11, 13, 17$), while half-range $r_{<p/2}$ always has deterministic optimal arm $a \equiv -dq^{-1} \pmod p$ ($\mu^* = 1, C_{\mathrm{LR}} = 0$).

---

## 2. Adversarial Experts (Hedge/MWU, AdaHedge, Exp3) & Blum–Mansour Swap Regret

Along high-altitude trajectories (concatenated random odd starts in $[2^{59}, 2^{60})$ while $x_t \in [2^{30}, 2^{110})$, $T = 10^5$) and transient low-altitude trajectories (`[1, N]`, stopping at $x \le 1$ or cycle entry), $K$ experts predict $y_t = \mathbf{1}_{v_2(qx_t+d) \ge 2} \in \{0, 1\}$ under 0–1 loss $\ell_t(i) = \mathbf{1}_{\hat{y}_{t,i} \neq y_t}$. We test **Suite A** ($K = 4$ blind experts: `Always v=1`, `Always v>=2`, `Repeat last`, `Flip last`) and **Suite B** ($K = 6$: adding $2$-adic mod-4 predictors `R0`: $\mathbf{1}_{x_t \equiv 1 \pmod 4}$ and `R1`: $\mathbf{1}_{x_t \equiv 3 \pmod 4}$).

**Theorem 2.1 `[P]` (Exact $\sqrt{T/\pi}$ Zero-Gap Floor on Blind Experts vs $O(1)$ Collapse on $2$-Adic Experts).**
1. Under the asymptotic i.i.d. $\mathrm{Bern}(1/2)$ law of $y_t$, every causal learner has expected loss $T/2$ on Suite A, while the paired anti-correlated losses of `(Always0, Always1)` and `(Repeat, Flip)` converge to independent Gaussians $(Z_0, -Z_0, Z_2, -Z_2) \cdot \frac{\sqrt{T}}{2}$. Since $\mathbb{E}[\max(|Z_0|, |Z_2|)] = \frac{2}{\sqrt{\pi}}$, **every causal algorithm obeys the exact zero-gap regret floor**
   $$\mathbb{E}[R_T^{\mathrm{ext}}] = \frac{1}{\sqrt{\pi}}\sqrt{T} + O(1) \approx 0.564190\,\sqrt{T} \qquad \text{(vs worst-case Hedge bound }\sqrt{\ln 2}\sqrt{T} \approx 0.832555\,\sqrt{T}\text{)}.$$
2. On Suite B, the unique oracle (`R0` when $qd \equiv 3 \pmod 4$, `R1` when $qd \equiv 1 \pmod 4$) achieves $L_T^* \equiv 0$, while every competing expert suffers gap $\Delta_i \ge 1/2$. Consequently, fixed-rate Hedge ($\eta = 1$) satisfies $R_T^{\mathrm{ext}} \le \frac{\ln K}{1 - e^{-1}} = 2.8345 = O(1)$ and scale-free **AdaHedge** achieves **$O(1)$ constant regret**, whereas minimax Hedge ($\eta = \sqrt{2\ln K / T}$) pays $\Theta(\sqrt{T})$ and bandit Exp3 pays $\Theta(\sqrt{KT\ln K})$.

Verification over `100` i.i.d. $\mathrm{Bern}(1/2)$ runs ($T = 10^4$) gives empirical Hedge $R_T^{\mathrm{ext}}/\sqrt{T} = 0.56413$ (matching $1/\sqrt{\pi} = 0.56419$ to `0.01%`), AdaHedge `0.57389`, and Blum–Mansour swap `0.56972` `[C]`.

| Stream ($T = 10^5$) | Suite A Hedge ext | Suite A AdaHedge | Suite A Exp3 | Suite A BM swap ($\varepsilon_{\mathrm{CE}}$) | Suite B Oracle ($L^*$) | Suite B Hedge$_{\mathrm{mm}}$ | Suite B Hedge$_{\eta=1}$ | Suite B AdaHedge | Suite B Exp3 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` (`2^60`) | `172.49` | `170.88` | `123.30` | `158.58` (`1.59e-3`) | `R0` (`0`) | `299.94` | `2.477` | **`1.772`** | `1764.40` |
| `3x-1` (`2^60`) | `237.33` | `173.30` | `371.90` | `260.23` (`2.60e-3`) | `R1` (`0`) | `299.94` | `2.477` | **`1.774`** | `1765.60` |
| `3x+5` (`2^60`) | `213.76` | `164.78` | `302.80` | `258.37` (`2.58e-3`) | `R0` (`0`) | `299.94` | `2.464` | **`1.755`** | `1760.00` |
| `5x+1` (`2^60`) | `174.07` | `221.03` | `214.70` | `154.10` (`1.54e-3`) | `R1` (`0`) | `299.94` | `2.495` | **`1.776`** | `1764.00` |
| `7x+1` (`2^60`) | `125.76` | `168.89` | `35.40` | `101.08` (`1.01e-3`) | `R0` (`0`) | `299.94` | `2.454` | **`1.500`** | `1754.40` |
| `3x+1` (`[1,N]`) | `270.35` | **`19.21`** | `1034.80` | `350.78` (`3.51e-3`) | — | — | — | — | — |
| `3x-1` (`[1,N]`) | `280.94` | **`12.92`** | `752.80` | `358.92` (`3.59e-3`) | — | — | — | — | — |
| `3x+5` (`[1,N]`) | `245.29` | **`42.45`** | `316.80` | `273.57` (`2.74e-3`) | — | — | — | — | — |

- **Cross-Map Indistinguishability `[C]`/`[R]`:** Across `40` independent `2^60` streams ($T = 10^4$, Suite A), every map matches pure i.i.d. $\mathrm{Bern}(1/2)$ (`0.5715 ± 0.1430` Hedge, `0.5459 ± 0.1256` AdaHedge, `0.5835 ± 0.2124` BM swap): `3x+1` (`0.5765 / 0.5513 / 0.5949`), `3x-1` (`0.5964 / 0.5538 / 0.6296`), `3x+5` (`0.5821 / 0.5883 / 0.5861`), `5x+1` (`0.5578 / 0.5549 / 0.5656`), `7x+1` (`0.5692 / 0.5412 / 0.5992`). Both $\varepsilon_{\mathrm{CE}}$ and $\varepsilon_{\mathrm{CCE}}$ decay at $O(T^{-1/2})$ to $\sim 1.0\text{--}2.6\times 10^{-3}$ at $T = 10^5$.
- **Low-Altitude `[1, N]` Fast-Rate Phenomenon `[C]`/`[H]`:** Conditioning on finite transient descent to `1` or short cycles creates a slight excess of $v_t \ge 2$ steps (positive stochastic gap $\Delta > 0$); AdaHedge automatically drops from $O(\sqrt{T})$ (`171`) to $O(\log T)$ (`12.9–42.5`), a purely low-altitude stopping-time artifact unrelated to global obstructions.

---

## 3. Online Convex Optimization & Zero-Sum Syracuse Residue Self-Play

### 3A. Strongly-Convex Drift Loss, Pinball OCO, Simplex Mirror Descent & Dynamic-Regret Barrier

On high-altitude valuation streams ($20$ streams $\times T = 10^5$, $\ln T = 11.5129$), we minimize the $\lambda$-strongly convex regularized drift loss $\ell_t(\theta) = \theta(\log_2 q - v_t) + \frac{\lambda}{2}\theta^2$ ($\lambda = 1$, $\theta \in [-2, 2]$), pinball quantile loss $\rho_\tau(v_t - \theta)$ ($\tau \in \{0.50, 0.75\}$), and linear losses on the 4-simplex $\Delta_4$ over four local Syracuse expansion witnesses ($c_0 = \mathbf{1}_{v_t=1}$, $c_1 = \mathbf{1}_{v_t+v_{t-1}<4}$, $c_2 = \mathbf{1}_{v_t+v_{t-1}+v_{t-2}<5}$, $c_3 = \mathrm{clip}((\log_2 q - v_t + 4)/8)$).

**Theorem 3.1 `[P]` (Universal Logarithmic Static Regret & Linear Dynamic-Regret Barrier).**
Under asymptotic i.i.d. $v_t \sim \mathrm{Geom}(1/2)$ ($\mathrm{Var}(v_t) = 2$), strongly-convex OGD/FTRL ($\eta_t = 1/(\lambda t)$) satisfies
$$\mathbb{E}[R_T^{\mathrm{static}}] = \frac{\mathrm{Var}(v_t)}{2\lambda}(\ln T + \gamma) + O(1) = \frac{1}{\lambda}\ln T + O(1),$$
with leading constant $1/\lambda = 1.0000$ **strictly independent of both $q$ and $d$**. Conversely, the per-step minimizers $u_t^* = \mathrm{clip}_{[-2,2]}((v_t - \log_2 q)/\lambda)$ jump by $\Theta(1)$ at every step, forcing **linear path length $P_T = \sum |u_{t+1}^* - u_t^*| = \Theta(T)$** and **linear dynamic regret $R_T^{\mathrm{dyn}} = \Theta(T)$** (Zinkevich's $D\sqrt{T(1+P_T)} = \Theta(T)$ is likewise linear): no causal learner can achieve $o(T)$ dynamic regret.

| Map ($T = 10^5$) | $\theta^*$ | OGD$_{\sqrt{t}}$ | OGD-SC (`R/lnT`) | ONS | Pinball$_{0.50}$ | Pinball$_{0.75}$ | $P_T/T$ | $R^{\mathrm{dyn}}/T$ | Zink$/T$ | $\Delta_4$: EG / OGD / FTRL |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `3x+1` | `+0.4140` | `162.71` | `12.45` (`1.082`) | `14.73` | `74.50` | `63.44` | `1.003` | `0.749` | `4.007` | `263.9 / 146.1 / 19.5` |
| `3x-1` | `+0.4156` | `162.34` | `11.46` (`0.995`) | `14.02` | `65.98` | `51.81` | `1.003` | `0.750` | `4.006` | `263.9 / 146.0 / 19.1` |
| `3x+5` | `+0.4156` | `160.00` | `11.78` (`1.023`) | `13.91` | `62.34` | `64.21` | `1.002` | `0.750` | `4.005` | `263.9 / 146.1 / 16.2` |
| `5x+1` | `-0.3218` | `160.81` | `13.29` (`1.154`) | `14.49` | `71.66` | `39.89` | `1.132` | `0.850` | `4.256` | `263.9 / 143.1 / 13.6` |
| `7x+1` | `-0.8073` | `163.95` | `12.02` (`1.044`) | `14.65` | `65.77` | `49.96` | `1.188` | `0.893` | `4.361` | `263.8 / 140.9 / 13.5` |
| `iid G(1/2)` | `+0.4140` | `160.34` | `11.30` (`0.981`) | `14.15` | `57.23` | `67.07` | `1.003` | `0.749` | `4.005` | `263.9 / 146.0 / 20.8` |

Both OGD-SC (`11.3–13.3`) and ONS (`13.9–14.7`) achieve $O(\log T)$ static regret (`11x` tighter than $O(\sqrt{T})$ OGD), and on $\Delta_4$ adaptive entropic FTRL (`13.5–20.8`) outperforms fixed-step projected OGD (`141–146`) and EG (`264`) by `7–19x`—with zero statistical separation among `3x+1`, `3x-1`, `3x+5`, and i.i.d. $\mathrm{Geom}(1/2)$ `[C]`.

### 3B. Zero-Sum Syracuse Residue Prediction Game & No-Regret Self-Play

In the zero-sum game with payoff matrix $A_{u,w} = P_k^{(q,d)}(u \to w)$ on $V_k$ ($N = 2^{k-1}$), Row chooses $u \in V_k$ to minimize prediction probability and Column chooses $w \in V_k$ to maximize it.

**Theorem 3.2 `[P]` (Exact Minimax Value $V^* = 2^{-(k-1)}$, Rank Collapse, & $d$-Conjugacy).**
For every $k \ge 2$ and all odd $q \ge 3, d \in \mathbb{Z}$:
1. Because $P_k^{(q,d)}$ is exactly doubly stochastic, uniform play $p^* = q^* = 2^{-(k-1)}\mathbf{1}$ is an exact Nash equilibrium with **minimax value $V^*(k; q, d) = 2^{-(k-1)}$** (verified doubly-stochastic error `0.000e+00`).
2. **Exact Rank Collapse:** The $2^{k-2}$ rows with $v_2(qu+d) = 1$ have mutually disjoint 2-element supports $\{w, w + 2^{k-1}\}$, and every row with $v_2(qu+d) = v \ge 2$ is a uniform average of $2^{v-1}$ such pairs; hence **$\mathrm{rank}(P_k^{(q,d)}) = 2^{k-2} = N/2$** identically, yielding a **$2^{k-2}$-dimensional Nash equilibrium polytope** for both players (not a singleton!).
3. Under $\phi_d(u) = du \bmod 2^k$, $P_k^{(q,d)}$ is exactly permutation-conjugate to $P_k^{(q,1)}$ (`0.000e+00` error), so $d$-conjugated self-play trajectories are bit-identical (`2.78e-17` and `9.71e-17` duality-gap difference at $k=4$ between `3x+1`, `3x-1`, and `3x+5`).

| $(k, \text{Map})$ | $V^*$ | MWU $\epsilon(10^2)$ | MWU $\epsilon(10^4)$ | OMWU $\epsilon(10^2)$ | OMWU $\epsilon(10^4)$ | OMWU slope | OMWU $\bar{v}(10^4)$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `k=3, 3x+1` | `0.2500` | `1.541e-1` | `5.049e-3` | `4.695e-3` | **`4.966e-5`** | `0.988` | `0.250000` |
| `k=4, 3x+1 / 3x+5 / 7x+1` | `0.1250` | `7.886e-2` | `1.098e-3` | `3.897e-3` | **`4.216e-5`** | `0.983` | `0.125000` |
| `k=4, 3x-1 / 5x+1` | `0.1250` | `8.078e-2` | `1.101e-2` | `3.967e-3` | **`4.216e-5`** | `0.987` | `0.125000` |
| `k=5, 3x+1` | `0.0625` | `3.901e-2` | `1.022e-2` | `5.995e-3` | **`3.841e-5`** | `1.097` | `0.062500` |
| `k=5, 5x+1` | `0.0625` | `3.929e-2` | `9.406e-3` | `4.013e-3` | **`3.841e-5`** | `1.010` | `0.062500` |

Optimistic MWU (OMWU) locks onto the exact **$O(1/T)$ fast rate** (`slope = 0.983–1.097`), beating standard MWU by **`26x–266x`** at $T = 10^4$ and converging to exact $V^* = 2^{-(k-1)}$ to 6 decimal places `[C]`. Under fixed mod-4 skewed initialization, `3x+1 == 3x+5 == 7x+1` and `3x-1 == 5x+1` identically.

---

## 4. Exact Real-Cycle Online-Learning, Regret & Adversary-Difficulty Atlas

Scanning odd $x \le 250{,}000$ across all 200 odd $d \in [-199, 199]$ (plus $x \le 300{,}000$ for `5x±1`, `7x±1`) yields **266 coprime primitive cycles** after removing **710 scaled clones** ($\gcd(x_{\min}, |d|) > 1$): for `3x+d` ($L \ge 5$), **212 coprime cycles** (`Stratum A`, $x_{\min} < |d|$: `92`, zero with $d < 0$; `Stratum B`, $x_{\min} \ge |d|$: `120` = `41` with $d > 0$ + `79` with $d < 0$; max $L = 80$), plus `5` coprime cycles across `5x±1, 7x±1`.

On every cycle $\mathbf{v} = (v_0, \dots, v_{L-1})$, we evaluate **8 strictly rotation-invariant invariants** averaged uniformly over all $L$ cyclic starting positions: Hedge loss `L_Hedge`, external regret `R_Hedge`, swap regret `R_swap`, swap-vs-external gap `G_swap = R_swap - R_Hedge`, Blum–Mansour swap regret `R_BM`, exact cyclic hindsight margin `Delta_exp`, and exact projected OGD MSE and Pinball/MAE regrets (`R_OGD_MSE`, `R_OGD_pin`) predicting unit-RMS normalized bridge $\hat{B}_{t+1}$ from $\hat{B}_t$ (using exact integer bridge $I_t = L^2\tilde{B}_t$ and exact weighted-median Pinball optimum).

**Theorem 4.1 `[P]` (Cyclic Best-Expert Margin Identity & Complete Composition Realizability Blindness Barrier).**
1. Because the $K = 4$ canonical cyclic predictors form two complementary pairs ($L_0 + L_1 = L_2 + L_3 = L$), the mean loss is identically $L/2$ and the hindsight advantage collapses to the exact combinatorial identity
   $$\Delta_{\mathrm{exp}}(\mathbf{v}) = \frac{1}{2} - \frac{1}{L}\min_{i \in [4]} L_i(\mathbf{v}) = \frac{1}{L}\max\!\left(\left|n_{\ge 2}(\mathbf{v}) - \frac{L}{2}\right|,\; \left|r(\mathbf{v}) - \frac{L}{2}\right|\right),$$
   where $n_{\ge 2}$ counts $v_t \ge 2$ and $r(\mathbf{v})$ counts cyclic runs (verified max error **`5.551e-17`** across all 266 cycles).
2. Whenever $d = 2^S - 3^L > 0$, the denominator of $x_0(\mathbf{v}) = d \cdot C(\mathbf{v}) / (2^S - 3^L)$ cancels identically, so **100% of primitive cyclic compositions** in $\mathcal{G}(L, S)$ occur as exact positive integer cycles of $T_{3,d}$—explicitly verified at $(L, S) = (5, 8), d = 13$, where all **`7/7`** primitive necklaces (`xmin in {211, 227, 251, 259, 283, 287, 319}`) appear as Stratum B coprime cycles spanning both `G_swap = 0.0000` (`Delta_exp = 0.3000`) and `G_swap = 0.0369` (`Delta_exp = 0.1000`) and the full OGD MSE/Pinball range (`0.0303–0.0941` / `0.0477–0.1716`). Thus **no** rotation-invariant online-learning or regret functional of $\mathbf{v}$ can exclude a valuation word without directly encoding $(2^S - 3^L) \mid C(\mathbf{v})$.

Strict rotation invariance is verified across all 8 invariants and all 266 coprime cycles to max error **`3.331e-16`** ($< 10^{-14}$). Comparing against $M = 1000$ exact matched uniform $\mathrm{Geom}(1/2)$ bridges $\mathcal{G}(L, S)$ and $M = 1000$ multiset permutations $\mathcal{P}(\mathbf{v})$ (`M_BM = 120` for $4\times 4$ Blum–Mansour) gives Stouffer $Z$-scores `[C]`:

| Invariant | Stratum A ($N=92$) vs $\mathcal{G}$ | Stratum A vs $\mathcal{P}$ | **Stratum B ($N=120$) vs $\mathcal{G}$** | **Stratum B vs $\mathcal{P}$** | Stratum B $d>0$ ($N=41$) vs $\mathcal{G}$ | Stratum B $d<0$ ($N=79$) vs $\mathcal{G}$ |
|---|---:|---:|---:|---:|---:|---:|
| `L_Hedge` | `+1.90` | `+1.54` | **`+0.08`** | **`+0.67`** | `-0.67` | `+0.58` |
| `R_Hedge` | `-0.18` | `+0.65` | **`-0.27`** | **`-0.39`** | `+0.22` | `-0.49` |
| `R_swap` | `-0.23` | `+0.35` | **`-0.23`** | **`-0.21`** | `+0.48` | `-0.63` |
| `G_swap` | `-0.05` | `-0.50` | **`+0.23`** | **`+0.32`** | `+0.21` | `+0.14` |
| `R_BM` | `-0.56` | `+0.20` | **`-0.35`** | **`-0.62`** | `+0.58` | `-0.85` |
| `Delta_exp` | `-1.19` | `-0.59` | **`-0.23`** | **`-0.91`** | `+0.48` | `-0.63` |
| `R_OGD_MSE` | `+1.78` | `+1.72` | **`-0.23`** | **`-0.52`** | `-0.80` | `+0.29` |
| `R_OGD_pin` | `+1.58` | `+1.64` | **`+0.04`** | **`-0.19`** | `-0.13` | `+0.15` |

- **Complete Null in Stratum B `[R]`:** Across all 16 Stratum B tests (vs $\mathcal{G}$ and vs $\mathcal{P}$), **every single $|Z| \le 0.91$** (and even split by sign of $d$, max $|Z| = 1.29$). The mild `+1.54` to `+1.90` elevation of `L_Hedge`, `R_OGD_MSE`, and `R_OGD_pin` in Stratum A is a low-altitude $+d/(3x_{\min})$ floor effect that vanishes identically in Stratum B. Landmark cycles (`3x-1` $x_{\min}=17, L=7$: `R_H=0.2329, G_sw=0.0042`; `3x+5` $x_{\min}=187, 347, L=17$: `R_H=0.1538/0.1199, G_sw=0.0000/0.0014`; `5x+1` $x_{\min}=13, 17, L=3$: `R_H=0.2411, G_sw=0.0800`) all sit squarely inside their matched null distributions.

---

## 5. Summary of Refuted Hypotheses `[R]`

1. **H1 `[R]` — Multi-Armed Bandit Difficulty Separation Across `3x+d`:** Refuted by Theorem 1.1 (`[P]`). Exact $2$-adic $d$-conjugacy makes the arm-mean multiset and Lai–Robbins constant $C_{\mathrm{LR}}(k, H; q, d)$ identically equal across `3x+1`, `3x-1`, and `3x+5`, while $\mathbb{Z}/p\mathbb{Z}$ archimedean arms are CRT-degenerate ($C_{\mathrm{LR}} = 0$).
2. **H2 `[R]` — Adversarial External or Swap-Regret Discrimination Along Orbits:** Refuted theoretically (Theorem 2.1 `[P]`) and empirically across 40 high-altitude streams (`[C]`): Hedge, AdaHedge, and Blum–Mansour all lock onto the i.i.d. $\mathrm{Bern}(1/2)$ zero-gap floor $\frac{1}{\sqrt{\pi}}\sqrt{T}$ identically across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`. Adding mod-4 experts collapses regret to $O(1)$ for AdaHedge purely as a function of $qd \bmod 4$.
3. **H3 `[R]` — Sublinear Dynamic Regret or Self-Play Separation on Syracuse Trajectories:** Refuted by Theorems 3.1 and 3.2 (`[P]`). Valuation streams have linear comparator path length $P_T = \Theta(T)$ and linear dynamic regret $R_T^{\mathrm{dyn}} = \Theta(T)$; zero-sum residue self-play has universal minimax value $V^* = 2^{-(k-1)}$, rank $2^{k-2}$, and exact $d$-conjugacy (`< 1e-16`).
4. **H4 `[R]` — Real-Cycle Online-Learning / Regret Obstruction in Stratum B:** Refuted across 120 coprime Stratum B cycles (`max |Z| = 0.91` across all 16 tests) and proved structurally impossible by Theorem 4.1 (`[P]`): all `7/7` primitive necklaces at $(L,S)=(5,8), d=13$ realize coprime Stratum B cycles.

---

## Verdict

- **Continent `C392` (Test `419`) Status:** **ELIMINATED as a global Collatz proof route (Negative Barrier `[P]`).**
- **Net Scientific Yield:** Exact Binomial-tail $2$-adic bandit law, sharp $C_{\mathrm{LR}} = 0$ vs $C_{\mathrm{LR}} > 0$ transition, `27.8x` UCB1 Hoeffding failure vs KL-UCB, and universal $d$-invariance (`[P]`/`[C]`); exact $\frac{1}{\sqrt{\pi}}\sqrt{T}$ blind-expert regret floor vs $O(1)$ AdaHedge collapse on mod-4 experts (`[P]`/`[C]`); universal $\frac{1}{\lambda}\ln T$ strongly-convex OCO slope, linear dynamic-regret barrier, exact rank-$2^{k-2}$ Nash polytope with $O(1/T)$ OMWU self-play (`[P]`/`[C]`); and an exact `3.33e-16` rotation-invariant real-cycle regret atlas establishing a complete Stratum B null (`max |Z| = 0.91`) plus the Complete Composition Realizability barrier (`[P]`/`[R]`).

## Reproducibility

Four standalone C11 programs (`inst1_bandits.c`, `inst2_hedge_swap.c`, `inst3_oco_selfplay.c`, `inst4_cycle_regret_atlas.c`) orchestrated by `replay.sh`:
- **Build:** `gcc -O2 -Wall -Wextra -Werror -std=c11 <src>.c -o <bin> -lm` (`0` warnings, `0` errors).
- **Resource envelope:** every binary executed under `ulimit -v 240000` and `timeout 12s`.
- **Verified runtimes (exit code `0`):** `inst1_bandits` `7445 ms`, `inst2_hedge_swap` `2490 ms`, `inst3_oco_selfplay` `687 ms`, `inst4_cycle_regret_atlas` `7712 ms` (**total `18.33 s`**).
- **Precision & invariance checks:** Binomial-tail arm-mean law `0.000e+00`; $2$-adic $d$-conjugacy `0.000e+00`; doubly-stochastic & matrix $d$-conjugacy `0.000e+00`; $d$-conjugated OMWU self-play gap diff `9.71e-17`; Theorem 4.1 `Delta_exp` identity `5.551e-17`; rotation invariance across all 8 cycle invariants and 266 coprime cycles **`3.331e-16`** (`< 1e-14`).
