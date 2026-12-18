# Wave 154A — Continent 281 (Step-Level Collatz–ABC Quality Spectrum $q_{\mathrm{abc}}(3x_t, 1, 2^{a_t} x_{t+1})$, Exact 5-Case Tate Collatz–Frey Szpiro Ratios, & Ultrametric Radical-Defect Covariance, Test 308) & Continent 282 (Engel, Pierce & Lüroth Series Expansions of Collatz Step Ratios: Four-Tier Asymptotic Hierarchy, Jacobsthal-Tower Engel Law vs. Exact 5-Term Pierce Collapse, & Sign-Conjugacy Swap, Test 309)

> **Wave:** 154A (Continents `281–282`, Elimination Filter Tests `308–309`, **Candidate Dossier `#107`**)  
> **Methodology:** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) (Stage-1 exact-arithmetic C11 & Python fast-kill + proof construction, `0` LOC Lean)  
> **Status:** Both sub-tracks independently replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero warnings, zero errors) and hygiene-clean.

---

## Part I — Continent 281 (Test 308): Step-Level Collatz–ABC Quality Spectrum, Collatz–Frey Szpiro Ratios, & Ultrametric Radical-Defect Covariance

# Wave 154A-A — Continent 281 (Elimination Filter Test 308): Step-Level Collatz–ABC Quality Spectrum, Canonical Collatz–Frey Elliptic Curves & Exact Tate Szpiro Ratios, Ultrametric Radical-Defect Covariance, and the `404`-Cycle Atlas

> **Epistemic Tag Legend:** Every mathematical or empirical assertion below is explicitly tagged:
> - `[P]` — Proved mathematically (complete, self-contained proof given).
> - `[C]` — Exact or certified finite computation (independently replayed with `0` warnings/errors under strict memory and time bounds).
> - `[R: ...]` — Cited external theorem or conjecture.
> - `[H]` — Heuristic, structural diagnosis, or global barrier assessment.

---

## Executive Summary & Headline Verdict

Continent 281 (Elimination Filter Test 308) opens a completely unexplored arithmetic-geometry front on the Collatz map $T_{q_0, d}(x) = (q_0 x + d)/2^{a}$ ($a = v_2(q_0 x + d)$): **step-level ABC quality** $q_{\mathrm{abc}}(x_t)$, **canonical Collatz–Frey elliptic curves** $E_{x_t}: y^2 = u(u-1)(u+3x_t)$ with exact Tate-algorithm conductors and Szpiro ratios $\sigma(E_{x_t})$, **radical-defect coprimality covariance** $\operatorname{Cov}(\delta_{\mathrm{rad}}^{(6)}(x_t), \delta_{\mathrm{rad}}^{(6)}(x_{t+1}))$, and **radical-monotone orbit rigidity**. Unlike global cycle-equation ABC bounds on $2^S - 3^K$ (Continent 241 / Wave 11), every invariant here acts locally on individual odd transitions $q_0 x_t + d = 2^{a_t} x_{t+1}$.

### Headline Theorems & Certified Records

| Pillar | Result | Status |
| :--- | :--- | :--- |
| **Pillar 1 (Exact $q_{\mathrm{abc}}$ Law)** | Exact identity $\log R(x_t) = 2\log C - D(x_t)$ with $D(x_t) > 0$ proves $q_{\mathrm{abc}}(x_t) > 1/2$ strictly for **all** odd $x_t \ge 1$ on `3x+1`, `3x-1`, and `5x+1`, with second-order expansion $q_{\mathrm{abc}}(x_t) = \frac{1}{2} + \frac{D(x_t)}{4\log C} + \frac{D(x_t)^2}{8(\log C)^2} + O((\log C)^{-3})$ and exact Haar mean $\mathbb{E}_{\mathrm{odd}}[D] = \log 2 + \frac{1}{2}\log 3 + 2\sum_{p \ge 5}\frac{\log p}{p(p-1)} = 1.693834$ (empirical `100k <= x < 5M`: `1.692948`). | `[P]` + `[C]` |
| **Pillar 1 (Census & Records)** | Exhaustive `x < 3M` (`x < 5M`) census of genuine $q_{\mathrm{abc}} > 1$ hits: **`49` (`56`)** on `3x+1` (max `1.245086` at `x = 2,722,815 = 3^8·5·83 -> 11·13^5`), **`70` (`85`)** on `3x-1` (max `1.443307` at `x = 170,667 -> 5^3`), **`6` (`7`)** on `3x+5` ($5 \nmid x$, max `1.412681` at `x = 3^10 -> 173`), **`43` (`49`)** on `5x+1` (max `1.449651` at `x = 4,141,875 -> 79`). **Zero** length-2 consecutive $q > 1$ chains exist below `5,000,000` on any of the four maps. | `[C]` |
| **Pillar 1 (Infinite $q > 1$ Families)** | Two explicit infinite families of `3x+1` hits with $q_{\mathrm{abc}} > 1$: **(i) Pell family** $3 b_k^2 + 1 = 4 a_k^2$ for **all** $k \equiv 3 \pmod 6$ (starting at `x = 225 -> 169`, $q = 1.092195$), and **(ii) Jacobsthal family** $x_m = (4^m - 1)/3 \to 1$ for **all** $m \equiv 0 \pmod 3$ (starting at `x = 21 -> 1`, $q = 1.112694$, the exact global smallest `3x+1` ABC hit). | `[P]` + `[C]` |
| **Pillar 1 (Cycle Rigidity)** | Unconditional Cycle-Radical Product Inequality forces every pure-$q > 1$ nontrivial `3x+1` cycle to satisfy geometric-mean $\operatorname{rad}(x_t)/\sqrt{x_t} < 2^{-1/2} e^{1/(6x_{\min})} < 0.731$, and bounds the $q > 1$ edge fraction unconditionally by $f_1 < (\log(3/2) + \frac{2}{3x_{\min}} + 2\overline{\delta}_{\mathrm{rad}})/\log(3x_{\min})$ (`< 1.7%` at bulk defect and $x_{\min} \ge 2^{71}$). Every odd square $x_t > 1$ has $a_t = 2$ and strictly descends ($x_{t+1} < x_t$), unconditionally killing pure-square cycles. | `[P]` |
| **Pillar 2 (Collatz–Frey Tate Law)** | Complete 5-case exact Tate-algorithm theorem for $E_{x_t}: y^2 = u(u-1)(u+3x_t)$: at $p = 2$, Kodaira type and $(v_2(\Delta_{\min}), v_2(N))$ depend **purely on $a_t$** (`a=1: III,(6,5)`, `a=2: I_1^*,(8,3)`, `a=3: III^*,(10,3)`, **`a=4: I_0,(0,0)` GOOD REDUCTION**, `a>=5: I_{2a-8},(2a-8,1)` semistable), and all odd $p \mid 3x_t x_{t+1}$ are semistable $I_{2v_p}$. Exact bridge $\sigma(E_{x_t}) = 4 q_{\mathrm{abc}}(x_t) + O(1/\log R)$ implies ABC forces $\sigma(E_{x_t}) \le 4 + \varepsilon$ (2 full units below Szpiro's $6 + \varepsilon$). Global max below `5M`: **$\sigma_{\max} = 4.384810$** at `x = 19,845 -> 3,721` ($a_t = 4$, good at $2$, $N = 6,405$). | `[P]` + `[C]` + `[R: Tate 1975, ABC]` |
| **Pillar 3 (Ultrametric Covariance)** | Exact closed-form Haar law for $\delta_{\mathrm{rad}}^{(6)}(x) = \sum_{p \ge 5}(v_p(x)-1)_+\log p$: $\operatorname{Cov}_{\mathrm{Haar}} = -\sum_{p \ge 5} (\frac{\log p}{p(p-1)})^2 = -0.009650$ on `3x+1`, `3x-1`, **AND `3x+5`** (empirical `-0.009596`, `-0.009913`, `-0.009847`), drops by `69%` to `-0.003174` on `5x+1` (empirical `-0.003184`), and flips **strongly positive** only at $p$-power shifts $r = v_p(d) \ge 2$: `3x+25` gives `+0.145767` (empirical `+0.145741`) and `3x+125` gives `+0.176851` (empirical `+0.176472`). Meanwhile on `3x+5`, Lag-1 $\operatorname{Cov}(v_5(x_t), v_5(x_{t+1})) = +19/80 = +0.237500$ (empirical `+0.237500`) and **Lag-2** $\operatorname{Cov}(\delta_{\mathrm{rad}}^{(6)}(x_t), \delta_{\mathrm{rad}}^{(6)}(x_{t+2}))$ resurrects to **`+0.073130`** via $a_0 \equiv 1 \pmod 4$! | `[P]` + `[C]` |
| **Pillar 3 (Radical-Monotone Runs)** | On `3x+1` ($x < 5\text{M}$), $\mathbb{P}(\operatorname{rad}(x_{t+1}) < \operatorname{rad}(x_t)) = \mathbf{0.466178}$ overall — splitting sharply into **`0.505439`** ($> 1/2$) on $3 \nmid x$ vs. **`0.387655`** ($< 1/2$) on $3 \mid x$. Longest strictly radical-increasing run: **`len = 21`** (`x = 2,796,201`); longest radical-decreasing run: **`len = 17`** (`x = 2,074,305`). | `[P]` + `[C]` |
| **Pillar 4 (`404`-Cycle Atlas & Barrier)** | Across all **`404` real primitive `3x ± d` cycles** (`5,943` edges, $\max x = 2{,}277{,}097$) plus `3` `5x+1` cycles (`8` edges): **`0 / 5,951` edges** achieve $q_{\mathrm{abc}} > 1.0$ (max `0.847335` on `3x+289`: `245 -> 1`, the sole cycle edge with $\sigma > 4.0$ at `4.015779`). **Honest Global Barrier (`[H]`):** Generic step-level quality $q_{\mathrm{abc}} \to 1/2$ ($\sigma \to 2$) sits a full factor of $2$ below the ABC wall $q = 1$, proving step-level ABC / Frey–Szpiro invariants cannot rule out bulk `3x+1` cycles or divergent orbits. | `[C]` + `[P]` + `[H]` |

### Five Celebrated Refutations & Corrections Discovered During Proof & Audit

Every initial conjecture was subjected to first-principles derivation and exhaustive computational verification; five subtle naive guesses were **refuted and replaced by exact laws**:

1. **Factor-of-2 Denominator Correction (`4 log C`, not `2 log C`):** Because $q_{\mathrm{abc}} = \frac{1}{2 - D/\log C} = \frac{1}{2} + \frac{D}{4\log C} + \frac{D^2}{8(\log C)^2} + \dots$, the second-order coefficient is $\frac{1}{4\log C}$, not $\frac{1}{2\log C}$.
2. **Exact Smallest `3x+1` and `3x-1` Witnesses:** On `3x+1`, the true smallest $q_{\mathrm{abc}} > 1$ witness is the Jacobsthal $m = 3$ step **`x = 21 -> 1`** ($C = 64, R = 42, q = 1.112694$), **not** the Pell $k = 3$ step `x = 225 -> 169` ($q = 1.092195$); moreover, the Jacobsthal family achieves $q > 1$ for **100% of all $m \equiv 0 \pmod 3$** ($m \ge 3$), not only prime powers $m = 3^r$ ($r \ge 2$). On `3x-1`, `x = 3 -> 1` has $C = \max(1, 9, 8) = 9$, $R = 6$, giving **$q = \frac{\log 9}{\log 6} = 1.226294$** (not $\frac{\log 8}{\log 6} = 1.1606$).
3. **Good Reduction at $a_t = 4$ & Complete $a_t$-Invariance of $E_{x_t}$:** At $a_t = 4$, $E_{x_t}: y^2 = u(u-1)(u+3x_t)$ reduces via $u' = 4X, y = 8Y + 4X$ to $Y^2 + XY = X^3 + 4x_{t+1} X^2 + x_{t+1} X$ with **odd minimal discriminant** $\Delta_{\min} = (3 x_t x_{t+1})^2$, yielding **Kodaira $I_0$ (good reduction, $v_2(N) = 0, v_2(\Delta_{\min}) = 0$)** — not multiplicative $v_2(N) = 1$! (For $x_t = 5$, $E_5$ is Cremona conductor `15`.) Furthermore, the 2-adic Tate reduction depends **solely on $a_t$**, with zero dependence on $x_{t+1} \bmod 4$.
4. **Ultrametric Anti-Locking Refutation on `3x+5` (and Lag-2 Resurrection!):** Although $5 \mid x_t \iff 5 \mid x_{t+1}$ is 100% locked on `3x+5`, the ultrametric strong triangle inequality forces $v_5(3x_t + 5) = 1$ whenever $v_5(x_t) \ge 2$. Hence the squarefull events $\{v_5(x_t) \ge 2\}$ and $\{v_5(x_{t+1}) \ge 2\}$ remain **100% mutually exclusive**, keeping Lag-1 $\operatorname{Cov}(\delta_{\mathrm{rad}}^{(6)}(x_t), \delta_{\mathrm{rad}}^{(6)}(x_{t+1})) = -0.009847$ **identically negative** to `3x+1`! The positive sign flip occurs instead in **(a)** Lag-1 valuation covariance $\operatorname{Cov}(v_5(x_t), v_5(x_{t+1})) = +19/80 = +0.237500$, **(b)** Lag-2 radical-defect covariance on `3x+5` (`+0.073130`, re-inflated whenever $a_0 \equiv 1 \pmod 4$), and **(c)** Lag-1 radical-defect covariance at $p$-power shifts $r = v_p(d) \ge 2$ (`3x+25`: `+0.145741`; `3x+125`: `+0.176472`).
5. **Sub-Threshold Diagonal Locking in the General $v_p(d) = r$ Formula:** Testing $r = 3$ (`3x+125`) empirically caught a missing diagonal term $\sum_{k=2}^{r-1}(k-1)^2 \frac{p-1}{p^{k+1}}$ (from $2 \le v_p(x_t) < r$, where $v_p(q_0 x_t + d) = v_p(x_t)$ is preserved verbatim), bringing theory (`+0.176851`) into 4-digit agreement with computation (`+0.176472`).

---

## Pillar 1 — Exact Step-Level Collatz–ABC Quality Spectrum, Records, Infinite Families & Cycle Rigidity

### 1.1 Exact Algebraic Identity & Second-Order Asymptotic Law (`[P]` + `[C]`)

For an odd integer $x_t \ge 1$ and affine odd map $q_0 x_t + d = 2^{a_t} x_{t+1}$ ($a_t = v_2(q_0 x_t + d) \ge 1$, $x_{t+1}$ odd, $\gcd(x_t, d) = 1$, $\gcd(q_0, 2d) = 1$), the three terms $(|d|, q_0 x_t, 2^{a_t} x_{t+1})$ form a primitive pairwise-coprime ABC triple with height $C := \max(|d|, q_0 x_t, 2^{a_t} x_{t+1})$, radical $R(x_t) := \operatorname{rad}(2 q_0 |d| x_t x_{t+1})$, and **step-level ABC quality**
$$q_{\mathrm{abc}}(x_t) := \frac{\log C}{\log R(x_t)}.$$

Define the ordinary radical defect $\delta_{\mathrm{rad}}(n) := \log(n / \operatorname{rad}(n)) = \sum_{p \mid n} (v_p(n) - 1)\log p \ge 0$, the coprime-to-6 radical defect $\delta_{\mathrm{rad}}^{(6)}(n) := \sum_{p \ge 5} (v_p(n) - 1)_+ \log p$, and the **$q_0$-absorbed radical defect** $\delta_{\mathrm{rad}}'(x_t) := v_{q_0}(x_t)\log q_0 + \sum_{p \nmid 2 q_0} (v_p(x_t) - 1)_+ \log p$ (when $q_0$ is prime).

**Theorem 1.1 (Exact Radical–Height Identity & Second-Order Law, `[P]`).**
*For every odd $x_t \ge 1$ with $\gcd(x_t, d) = 1$ and prime $q_0 \in \{3, 5\}$:*
1. *($q_0 x_t + 1$, covering `3x+1` and `5x+1`):* Since $q_0 \nmid x_{t+1}$ and $\gcd(x_t, x_{t+1}) = 1$, $R(x_t) = 2 q_0 \operatorname{rad}_{2q_0}(x_t)\operatorname{rad}(x_{t+1})$, giving the **exact identity**
   $$\log R(x_t) = 2 \log C - D(x_t), \qquad D(x_t) := (a_t - 1)\log 2 + \delta_{\mathrm{rad}}'(x_t) + \delta_{\mathrm{rad}}(x_{t+1}) + \log\Big(1 + \frac{1}{q_0 x_t}\Big) > 0.$$
   *Consequently, $q_{\mathrm{abc}}(x_t) = \dfrac{1}{2 - D(x_t)/\log C} > \dfrac{1}{2}$ **strictly for every odd $x_t \ge 1$**, with exact geometric series expansion*
   $$q_{\mathrm{abc}}(x_t) = \frac{1}{2} + \frac{D(x_t)}{4 \log C} + \frac{D(x_t)^2}{8 (\log C)^2} + O\Big(\frac{D(x_t)^3}{(\log C)^3}\Big)$$
   *and exact threshold criterion $q_{\mathrm{abc}}(x_t) > 1 \iff D(x_t) > \log C \iff 2 q_0 \operatorname{rad}_{2q_0}(x_t)\operatorname{rad}(x_{t+1}) < C$.*
2. *(`3x-1`):* With $C = 3 x_t$, the exact identity holds with $D_{3x-1}(x_t) = (a_t - 1)\log 2 + \delta_{\mathrm{rad}}'(x_t) + \delta_{\mathrm{rad}}(x_{t+1}) - \log\big(1 - \frac{1}{3 x_t}\big) > 0$, again forcing $q_{\mathrm{abc}}(x_t) > \frac{1}{2}$ for all odd $x_t \ge 1$.
3. *(`3x+5`, $\gcd(x_t, 5) = 1$):* The factor $5 = |d|$ enters $R(x_t)$ without dividing $x_t$ or $x_{t+1}$, inserting a constant penalty $-\log 5$:
   $$D_{3x+5}(x_t) = (a_t - 1)\log 2 - \log 5 + \delta_{\mathrm{rad}}'(x_t) + \delta_{\mathrm{rad}}(x_{t+1}) + \log\Big(1 + \frac{5}{3 x_t}\Big),$$
   *allowing $D_{3x+5}(x_t) < 0$ and $q_{\mathrm{abc}}(x_t) < \frac{1}{2}$ on positive density (`62.6%` of primitive steps).*
4. *(Exact Haar Expectations):* Since $\mathbb{E}[a_t - 1] = 1$, $\mathbb{E}[v_p(x)] = \frac{1}{p - 1}$, and $\mathbb{E}[(v_p(x) - 1)_+] = \sum_{k \ge 2}(k-1)(1 - \frac{1}{p})p^{-k} = \frac{1}{p(p - 1)}$ (identical for $x_t$ and $x_{t+1}$ at every odd $p \nmid q_0 |d|$ because $x \mapsto q_0 x + d$ is a bijection on $\mathbb{Z}_p$), the exact Haar expectations are:
   - **`3x+1`, `3x-1` (all odd):** $\mathbb{E}_{\mathrm{odd}}[D] = \log 2 + \frac{1}{2}\log 3 + 2\sum_{p \ge 5}\frac{\log p}{p(p-1)} = 1.69383431\dots$
   - **`3x+1`, `3x-1` ($3 \nmid x$):** $\mathbb{E}_{3\nmid x}[D] = \log 2 + 2\sum_{p \ge 5}\frac{\log p}{p(p-1)} = 1.14452817\dots$ (exact $p=3$ absorption shift $\frac{1}{2}\log 3 = 0.54930614\dots$).
   - **`5x+1` (all odd):** $\mathbb{E}_{\mathrm{odd}}[D_{5x+1}] = \log 2 + \frac{1}{4}\log 5 + 2\sum_{p \ge 3, p \ne 5}\frac{\log p}{p(p-1)} = 1.75216002\dots$
   - **`3x+5` ($5 \nmid x$):** $\mathbb{E}_{5\nmid x}[D_{3x+5}] = \log 2 - \log 5 + \frac{1}{2}\log 3 + 2\sum_{p \ge 7}\frac{\log p}{p(p-1)} = -0.07654759\dots$

*Proof.* Write $\log x_t = \log C - \log q_0 - \log(1 + \frac{d}{q_0 x_t})$ (for $d > 0$) and $\log x_{t+1} = \log C - a_t \log 2$. Then
$$\log R(x_t) = \log(2 q_0 \operatorname{rad}(|d|)) + (\log x_t - \delta_{\mathrm{rad}}'(x_t)) + (\log x_{t+1} - \delta_{\mathrm{rad}}(x_{t+1}))$$
and $\log(2 q_0) - \log q_0 = \log 2$ cancels $q_0$ identically, leaving $2\log C - D(x_t)$. The geometric expansion follows from $(2 - u)^{-1} = \frac{1}{2}\sum_{j \ge 0} (u/2)^j$ for $|u| < 2$. For $q_0 \nmid x_{t+1}$, $v_{q_0}(x_t)$ contributes $v_{q_0}(x_t)\log q_0$ to $\delta_{\mathrm{rad}}'(x_t)$ (absorbing the single factor of $q_0$ already present in $2q_0$), whose Haar mean on $\mathbb{N}_{\mathrm{odd}}$ is $\sum_{k \ge 1} k (1 - q_0^{-1}) q_0^{-k} = \frac{1}{q_0 - 1}$. $\blacksquare$

**Empirical Verification (`100,000 <= x < 5,000,000`, `[C]`):**

| Map | Haar $\mathbb{E}[D]$ | Empirical $\overline{D}$ | Empirical $\overline{D}_{3\nmid x}$ | Empirical $\overline{q}_{\mathrm{abc}}$ | 2nd-Order Pred. $\frac{1}{2} + \frac{D}{4\log C} + \frac{D^2}{8(\log C)^2}$ | Error |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`3x+1`** | `1.693834` | `1.692948` | `1.143763` | `0.5309381` | `0.5303212` | `-0.000617` |
| **`3x-1`** | `1.693834` | `1.693438` | `1.144259` | `0.5309502` | `0.5303320` | `-0.000618` |
| **`3x+5` ($5 \nmid x$)** | `-0.076548` | `-0.076550` | `-0.625781` | `0.5003675` | `0.5002206` | `-0.000147` |
| **`5x+1`** | `1.752160` | `1.751494` | `1.659798` | `0.5309822` | `0.5303707` | `-0.000612` |

*(The residual `-0.00089` between $\overline{D}$ and Haar $\mathbb{E}[D]$ equals the exact finite-$N$ prime-square cutoff $2\sum_{p > \sqrt{5\text{M}}} \frac{\log p}{p(p-1)} \approx 2/\sqrt{5\text{M}} \approx 0.00089$; the difference $\overline{D} - \overline{D}_{3\nmid x} = 0.549185$ matches $\frac{1}{2}\log 3 = 0.549306$ to `0.00012`.)*

---

### 1.2 Exhaustive `x < 3,000,000` & `x < 5,000,000` ABC-Hit Census (`[C]`)

Using an odd-only `uint16_t` SPF sieve up to `25,000,010` (`25 MB` RAM), every odd $x_t < 3{,}000{,}000$ and $< 5{,}000{,}000$ was evaluated **100% exactly** across all four maps:

| Map | Domain | Valid Triples | $q > 1.0$ | $q > 1.1$ | $q > 1.2$ | $q > 1.3$ | $q > 1.4$ | $q < 0.5$ | Smallest $q > 1$ Witness | Max Consec. $q > 1$ Chain |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- | :---: |
| **`3x+1`** | `< 3M` | `1,500,000` | `49` | `16` | `2` | `0` | `0` | `0` | `21 -> 1` (`a=6, q=1.112694`) | `1` (`0` len $\ge 2$) |
| **`3x+1`** | `< 5M` | `2,500,000` | **`56`** | **`16`** | **`2`** | **`0`** | **`0`** | **`0`** | `21 -> 1` (`a=6, q=1.112694`) | **`1`** (`0` len $\ge 2$) |
| **`3x-1`** | `< 3M` | `1,500,000` | `70` | `23` | `10` | `4` | `1` | `0` | `3 -> 1` (`a=3, q=1.226294`) | `1` (`0` len $\ge 2$) |
| **`3x-1`** | `< 5M` | `2,500,000` | **`85`** | **`25`** | **`10`** | **`4`** | **`1`** | **`0`** | `3 -> 1` (`a=3, q=1.226294`) | **`1`** (`0` len $\ge 2$) |
| **`3x+5`** ($5 \nmid x$) | `< 3M` | `1,200,000` | `6` | `4` | `2` | `1` | `1` | `751,439` | `9 -> 1` (`a=5, q=1.018975`) | `1` (`0` len $\ge 2$) |
| **`3x+5`** ($5 \nmid x$) | `< 5M` | `2,000,000` | **`7`** | **`5`** | **`2`** | **`1`** | **`1`** | **`1,252,398`** | `9 -> 1` (`a=5, q=1.018975`) | **`1`** (`0` len $\ge 2$) |
| **`5x+1`** | `< 3M` | `1,500,000` | `43` | `13` | `4` | `0` | `0` | `0` | `135 -> 169` (`a=2, q=1.092195`) | `1` (`0` len $\ge 2$) |
| **`5x+1`** | `< 5M` | `2,500,000` | **`49`** | **`16`** | **`7`** | **`1`** | **`1`** | **`0`** | `135 -> 169` (`a=2, q=1.092195`) | **`1`** (`0` len $\ge 2$) |

**Why `3x-1` Dramatically Outperforms `3x+1` in High-Quality Hits (`10` vs. `2` above $1.2$, `4` vs. `0` above $1.3$, `[P]` + `[C]`):**
Five of the top seven `3x-1` hits (`x = 19683 = 3^9`, `81 = 3^4`, `27 = 3^3`, `2187 = 3^7`, `3 = 3^1`) are **pure powers of `3`**. On `3x+1`, $3^{k+1} + 1 \equiv 2$ or $4 \pmod 8$, capping $a_t = v_2(3^{k+1}+1) \le 2$ for every $k \ge 0$. On `3x-1`, $3^{2m} - 1$ satisfies $v_2(3^{2m} - 1) = 3 + v_2(m) \ge 3$ (unbounded!) AND factors algebraically via $3^5 - 1 = 2 \cdot 11^2$, injecting $11^2$ into every $k \equiv 4 \pmod 5$ (producing `81 -> 121` at `1.311101` and `19683 -> 11^2·61` at `1.323545`)!

#### Top-15 Record Step-Level ABC Triples on `3x+1` (`x < 5,000,000`, identical to `< 3M`, `[C]`)

| Rank | $x_t$ | $x_{t+1}$ | $a_t$ | $C = 3x_t+1$ | $R(x_t)$ | $q_{\mathrm{abc}}$ | Prime Factorizations ($x_t \to x_{t+1}$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| 1 | `2,722,815` | `4,084,223` | `1` | `8,168,446` | `356,070` | **`1.245086`** | $3^8 \cdot 5 \cdot 83 \to 11 \cdot 13^5$ |
| 2 | `52,083` | `78,125` | `1` | `156,250` | `19,290` | **`1.211999`** | $3^4 \cdot 643 \to 5^7$ |
| 3 | `631,125` | `1,849` | `10` | `1,893,376` | `241,230` | `1.166246` | $3^3 \cdot 5^3 \cdot 11 \cdot 17 \to 43^2$ |
| 4 | `19,845` | `3,721` | `4` | `59,536` | `12,810` | `1.162440` | $3^4 \cdot 5 \cdot 7^2 \to 61^2$ *(Szpiro #1!)* |
| 5 | `161,109` | `59` | `13` | `483,328` | `78,234` | `1.161615` | $3^6 \cdot 13 \cdot 17 \to 59$ |
| 6 | `456,533` | `2,675` | `9` | `1,369,600` | `247,170` | `1.137882` | $7^3 \cdot 11^3 \to 5^2 \cdot 107$ |
| 7 | `87,381` | `1` | `18` | `262,144` | `58,254` | `1.137076` | $3^2 \cdot 7 \cdot 19 \cdot 73 \to 1$ *(Jacobsthal $m=9$)* |
| 8 | `19,521` | `14,641` | `2` | `58,564` | `15,906` | `1.134728` | $3^4 \cdot 241 \to 11^4$ |
| 9 | `9,375` | `14,063` | `1` | `28,126` | `8,610` | `1.130649` | $3 \cdot 5^5 \to 7^3 \cdot 41$ |
| 10 | `2,133` | `25` | `8` | `6,400` | `2,370` | `1.127841` | $3^3 \cdot 79 \to 5^2$ |
| 11 | `405` | `19` | `6` | `1,216` | `570` | `1.119403` | $3^4 \cdot 5 \to 19$ |
| 12 | `21` | `1` | `6` | `64` | `42` | `1.112694` | $3 \cdot 7 \to 1$ *(Smallest `3x+1` hit; Jacobsthal $m=3$)* |
| 13 | `347,733` | `4,075` | `8` | `1,043,200` | `259,170` | `1.111716` | $3^8 \cdot 53 \to 5^2 \cdot 163$ |
| 14 | `2,887,083` | `4,330,625` | `1` | `8,661,250` | `1,742,910` | `1.111565` | $3^5 \cdot 109^2 \to 5^4 \cdot 13^2 \cdot 41$ |
| 15 | `1,365,525` | `64,009` | `6` | `4,096,576` | `903,210` | `1.110251` | $3^3 \cdot 5^2 \cdot 7 \cdot 17^2 \to 11^2 \cdot 23^2$ |

*(Note: Rank 1 on `5x+1` `< 5M` is `x = 4,141,875 = 3·5^4·47^2 -> 79` at $q = 1.449651$, $a = 18$, which corresponds to the `3x+1` step `x = 6,903,125 = 5^5·47^2 -> 79` just above `5M`; Rank 1 on `3x+1` `2,722,815` also appears as Rank 3 on `5x+1` via `1,633,689 = 3^9·83 -> 11·13^5`!)*

#### Top-15 Record Step-Level ABC Triples on `3x-1` (`x < 5,000,000`, identical to `< 3M`, `[C]`)

| Rank | $x_t$ | $x_{t+1}$ | $a_t$ | $C = 3x_t$ | $R(x_t)$ | $q_{\mathrm{abc}}$ | Prime Factorizations ($x_t \to x_{t+1}$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| 1 | `170,667` | `125` | `12` | `512,001` | `9,030` | **`1.443307`** | $3^4 \cdot 7^2 \cdot 43 \to 5^3$ |
| 2 | `19,683` | `7,381` | `3` | `59,049` | `4,026` | **`1.323545`** | $3^9 \to 11^2 \cdot 61$ |
| 3 | `171` | `1` | `9` | `513` | `114` | **`1.317571`** | $3^2 \cdot 19 \to 1$ |
| 4 | `81` | `121` | `1` | `243` | `66` | **`1.311101`** | $3^4 \to 11^2$ |
| 5 | `27` | `5` | `4` | `81` | `30` | `1.292030` | $3^3 \to 5$ |
| 6 | `2,187` | `205` | `5` | `6,561` | `1,230` | `1.235303` | $3^7 \to 5 \cdot 41$ |
| 7 | `3` | `1` | `3` | `9` | `6` | `1.226294` | $3 \to 1$ *(Smallest `3x-1` hit)* |
| 8 | `4,779` | `7` | `11` | `14,337` | `2,478` | `1.224612` | $3^4 \cdot 59 \to 7$ |
| 9 | `87,723` | `257` | `10` | `263,169` | `29,298` | `1.213439` | $3^5 \cdot 19^2 \to 257$ |
| 10 | `45,927` | `34,445` | `2` | `137,781` | `17,430` | `1.211702` | $3^8 \cdot 7 \to 5 \cdot 83^2$ |
| 11 | `585,387` | `1,715` | `10` | `1,756,161` | `168,630` | `1.194690` | $3^6 \cdot 11 \cdot 73 \to 5 \cdot 7^3$ |
| 12 | `3,267` | `1,225` | `3` | `9,801` | `2,310` | `1.186603` | $3^3 \cdot 11^2 \to 5^2 \cdot 7^2$ |
| 13 | `112,047` | `84,035` | `2` | `336,141` | `46,410` | `1.184269` | $3 \cdot 13^3 \cdot 17 \to 5 \cdot 7^5$ |
| 14 | `1,092,267` | `25` | `17` | `3,276,801` | `330,990` | `1.180375` | $3^2 \cdot 11^2 \cdot 17 \cdot 59 \to 5^2$ |
| 15 | `60,075` | `11` | `14` | `180,225` | `29,370` | `1.176349` | $3^3 \cdot 5^2 \cdot 89 \to 11$ |

---

### 1.3 Two Infinite Families of Genuine `3x+1` ABC Hits ($q_{\mathrm{abc}} > 1$) (`[P]` + `[C]`)

**Theorem 1.2 (Infinite Pell $q > 1$ Family, `[P]`).**
*Define $(u_k, v_k)$ by $u_k + v_k \sqrt 3 = (2 + \sqrt 3)^k$ ($k \ge 1$), solving $u_k^2 - 3 v_k^2 = 1$. Then $u_k = 2 a_k$ is even and $3 \mid v_k$ if and only if $k \equiv 3 \pmod 6$. For every $k \equiv 3 \pmod 6$, setting $b_k := v_k$ (odd), the `3x+1` transition $x_t = b_k^2 \to x_{t+1} = a_k^2$ ($a_t = 2$, $C = 4 a_k^2 = 3 b_k^2 + 1$) satisfies $v_3(b_k) = v_3(k) \ge 1$ and*
$$R(b_k^2) = \operatorname{rad}(6 b_k a_k) \le \frac{2 a_k b_k}{3^{v_3(k) - 1}} < \frac{C}{3^{v_3(k) - 1/2}} \implies q_{\mathrm{abc}}(b_k^2) > 1 + \frac{(v_3(k) - \tfrac{1}{2})\log 3}{\log C - (v_3(k) - \tfrac{1}{2})\log 3} > 1.$$

*Proof.* Modulo $2$, $(u_k, v_k) \equiv (0, 1)$ for odd $k$ and $(1, 0)$ for even $k$. Modulo $3$, $u_{k+1} \equiv 2 u_k$, $v_{k+1} \equiv u_k + 2 v_k$ has period $6$ with $3 \mid v_k \iff 3 \mid k$; hence $2 \mid u_k$ and $3 \mid v_k \iff k \equiv 3 \pmod 6$. Writing $(2+\sqrt 3)^k = (2+\sqrt 3)^3 \cdots$ and applying binomial expansion mod $3^{v_3(k)+1}$ (standard LTE in $\mathbb{Z}[\sqrt 3]$ since $v_3(v_3) = 1$) gives $v_3(b_k) = v_3(k) \ge 1$. Because $3^{v_3(k)} \mid b_k$ and `3` is already in `6`, $\operatorname{rad}(6 b_k a_k) \le 2 a_k b_k / 3^{v_3(k) - 1}$. Finally, $(2 a_k b_k)^2 = 4 a_k^2 b_k^2 = C \cdot \frac{C - 1}{3} < \frac{C^2}{3}$, so $2 a_k b_k < C / \sqrt 3$, giving $R(b_k^2) < C / 3^{v_3(k) - 1/2} < C$. $\blacksquare$

*(By contrast, when $k \equiv 1, 5 \pmod 6$, $3 \nmid b_k$ so $6 a_k b_k \sim \sqrt 3\, C > C$, yielding $q < 1$ whenever $a_k b_k$ is squarefree — e.g. $k = 5: b_5 = 209, a_5 = 181, q = 0.955459 < 1$.)*

**Theorem 1.3 (Infinite Jacobsthal $q > 1$ Family, `[P]`).**
*For every integer $m \equiv 0 \pmod 3$ ($m \ge 3$), $x_m := \frac{4^m - 1}{3}$ is an odd positive integer mapping in one `3x+1` step to $x_{t+1} = 1$ ($a_t = 2m$, $C = 4^m$). By Lifting the Exponent at $p = 3$, $v_3(x_m) = v_3(4^m - 1) - 1 = v_3(m) \ge 1$, so*
$$R(x_m) = 2 \operatorname{rad}(x_m) \le \frac{2 x_m}{3^{v_3(m) - 1}} = \frac{2(4^m - 1)}{3^{v_3(m)}} < \frac{2}{3^{v_3(m)}} C \le \frac{2}{3} C < C,$$
*hence $q_{\mathrm{abc}}(x_m) > 1 + \dfrac{v_3(m)\log 3 - \log 2}{2m\log 2 - v_3(m)\log 3 + \log 2} > 1$ for **100% of all multiples of $3$**.* $\blacksquare$

**Certified Verification of Both Infinite Families (`[C]`):**

| Pell $k$ ($k \bmod 6$) | $v_3(b_k)$ | $b_k$ | Exact $q_{\mathrm{abc}}(b_k^2)$ | Proved Lower Bound | $\sigma(E_{b_k^2})$ | Jacobsthal $m$ | $v_3(x_m)$ | $x_m$ | Exact $q_{\mathrm{abc}}(x_m)$ | Proved Lower Bound | $\sigma(E_{x_m})$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `1` (`1`) | `0` | `1` | `0.773706` | — | `2.43621` | `2` | `0` | `5` | `0.815180` | — | `2.00000` |
| **`3` (`3`)** | `1` | `15` | **`1.092195`** | `1.092059` | `3.92175` | **`3`** | `1` | `21` | **`1.112694`** | `1.108026` | `2.95876` |
| `5` (`5`) | `0` | `209` | `0.955459` | — | `3.63774` | **`6`** | `1` | `1,365` | **`1.051277`** | `1.051245` | `3.50420` |
| **`9` (`3`)** | `2` | `40,545` | **`1.079721`** | `1.079721` | `4.17314` | **`9`** | `2` | `87,381` | **`1.137076`** | `1.137076` | `4.04294` |
| **`15` (`3`)** | `1` | `109,552,575` | **`1.060026`** | `1.014620` | `4.15696` | **`18`** | `2` | `22,906,492,245` | **`1.064142`** | `1.064142` | `4.02009` |
| **`21` (`3`)** | `1` | `296,011,017,105` | **`1.010291`** | `1.010291` | `3.98949` | **`27`** | `3` | $\approx 10^{15.78}$ | **`1.074731`** | `1.074731` | `4.13971` |

---

### 1.4 Unconditional Cycle-Radical Product Inequality, $q > 1$ Fraction Bound & Pure-Square Exclusion (`[P]`)

**Theorem 1.4 (Unconditional Cycle-Radical Product Identity & $q > 1$ Fraction Bound, `[P]`).**
*Let $\mathcal{C} = (x_0, \dots, x_{K-1})$ be any nontrivial `3x+1` cycle ($K \ge 2$, $S = \sum_{t=0}^{K-1} a_t$, $x_{\min} \ge 5$). Because every $x_t$ is an image of $T_{3,1}$, $3 \nmid x_t$ for all $t$, and telescoping $\prod_{t=0}^{K-1} \frac{C_t}{x_t} = 2^S$ yields the **exact cycle identity***
$$\sum_{t=0}^{K-1} D(x_t) = 2\sum_{t=0}^{K-1} \log C_t - \sum_{t=0}^{K-1} \log R(x_t) = (2 S - K)\log 2 - K\log 3 + 2\sum_{t=0}^{K-1} \delta_{\mathrm{rad}}(x_t).$$
*Since $S\log 2 = K\log 3 + \sum_{t=0}^{K-1}\log(1 + \frac{1}{3x_t}) < K\log 3 + \frac{K}{3x_{\min}}$, this unconditionally implies:*
1. *(Exact $q > 1$ Fraction Bound):* Let $f_1(\mathcal{C}) := \frac{1}{K}\#\{t : q_{\mathrm{abc}}(x_t) > 1\}$ and $\overline{\delta}_{\mathrm{rad}}(\mathcal{C}) := \frac{1}{K}\sum_{t=0}^{K-1} \delta_{\mathrm{rad}}(x_t)$. Since $q_{\mathrm{abc}}(x_t) > 1 \implies D(x_t) > \log C_t > \log(3x_{\min})$ and $D(x_t) > 0$ everywhere,
   $$f_1(\mathcal{C}) < \frac{\log(3/2) + \frac{2}{3 x_{\min}} + 2\,\overline{\delta}_{\mathrm{rad}}(\mathcal{C})}{\log(3 x_{\min})}.$$
   *At the bulk defect $\overline{\delta}_{\mathrm{rad}} \approx 0.2257$ and $x_{\min} \ge 2^{71}$ (`[R: Barina 2025]`), $f_1(\mathcal{C}) < 0.0170$ (`< 1.7%`).*
2. *(Unconditional Pure-$q > 1$ Compression Wall):* If $f_1(\mathcal{C}) = 1$ (every step has $q_{\mathrm{abc}}(x_t) > 1$), then $\sum \log R(x_t) < \sum \log C_t$ rearranges identically to
   $$\left(\prod_{t=0}^{K-1} \frac{\operatorname{rad}(x_t)}{x_t^{1/2}}\right)^{1/K} < \frac{1}{\sqrt 2}\, e^{\frac{1}{6 x_{\min}}} < 0.731.$$
   *In particular, NO pure-$q > 1$ cycle can have $\operatorname{rad}(x_t) \ge x_t^{1/2}$ on all nodes (excluding all squarefree cycles and all square-of-squarefree cycles unconditionally).*
3. *(Unconditional Pure-Square Obstruction):* For **every** odd square $x_t = m_t^2 > 1$, $m_t^2 \equiv 1 \pmod 8 \implies 3x_t + 1 \equiv 4 \pmod 8 \implies a_t = 2$ and $x_{t+1} = \frac{3x_t + 1}{4} < x_t$ strictly. Hence **no** odd square $> 1$ can be the minimum of any `3x+1` cycle, and **no** nontrivial cycle or divergent orbit can remain inside odd squares.
4. *(ABC-Conditional Pure-$3$-Full & Divergent Orbit Density, `[P]` + `[R: ABC]`):* If $x_t, x_{t+1}$ are both $3$-full ($\operatorname{rad}(n) \le n^{1/3}$), then $R(x_t) \le 6^{2/3} C^{2/3}$, forcing $q_{\mathrm{abc}}(x_t) \ge \frac{3}{2} - O(1/\log C)$, which admits only finitely many solutions under ABC. Likewise, along any divergent orbit $(x_t)$, ABC implies that for every fixed $\theta > 1$, $\#\{t : q_{\mathrm{abc}}(x_t) \ge \theta\} < \infty$, so the asymptotic density of $q_{\mathrm{abc}} \ge \theta$ steps is $0$. $\blacksquare$

---

## Pillar 2 — Canonical Collatz–Frey Elliptic Curves $E_{x_t}$ & Exact Tate Szpiro Ratios

### 2.1 Complete Exact Tate-Algorithm Minimal Discriminant & Conductor Theorem (`[P]` + `[C]` + `[R: Tate 1975]`)

For every odd $x_t \ge 1$ with $B := 3 x_t$ and $C := 3 x_t + 1 = 2^{a_t} x_{t+1}$, define the **canonical Collatz–Frey elliptic curve**
$$E_{x_t} : y^2 = u(u - 1)(u + 3 x_t) \;\cong\; y^2 = w(w + 1)(w + C) = w^3 + (C + 1) w^2 + C w \qquad (w = u - 1).$$
Its Weierstrass invariants are $b_2 = 4(C+1)$, $b_4 = 2C$, $b_6 = 0$, $b_8 = -C^2$, $c_4 = 16(C^2 - C + 1)$, and $\Delta(E_0) = 16 B^2 C^2 = 2^{4 + 2 a_t}(3 x_t x_{t+1})^2$.

**Theorem 2.1 (Complete Exact Tate Classification of $E_{x_t}$, `[P]`).**
1. *(All odd primes $p \ge 3$):* For every odd prime $p \mid B C = 3 x_t x_{t+1}$, either $p \mid C$ or $p \mid (C - 1)$, so $C^2 - C + 1 \equiv 1 \not\equiv 0 \pmod p$, hence $v_p(c_4) = 0$. Therefore $E_0$ is minimal at every odd prime $p \ge 3$, has good reduction at $p \nmid 3 x_t x_{t+1}$, and has **semistable multiplicative reduction of Kodaira type $I_{2 v_p(3 x_t x_{t+1})}$** at every odd prime $p \mid 3 x_t x_{t+1}$:
   $$v_p(\Delta_{\min}) = 2 v_p(3 x_t x_{t+1}), \qquad v_p(N) = \mathbf{1}_{p \mid 3 x_t x_{t+1}} \qquad (\forall \text{ odd } p \ge 3).$$
2. *(Exact 5-Case 2-adic Classification — Purely a Function of $a_t$!):* At $p = 2$, the minimal discriminant valuation $v_2(\Delta_{\min})$, conductor exponent $v_2(N)$, Kodaira fiber type, and Néron component count $m_2$ depend **solely on $a_t = v_2(3x_t + 1)$** (independent of $x_{t+1} \bmod 4$):

| Case | $2$-adic Model / Reduction | Kodaira Type | $m_2$ | $v_2(\Delta_{\min})$ | $v_2(N)$ | $|\Delta_{\min}(E_{x_t})|$ | Conductor $N(E_{x_t})$ |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **$a_t = 1$** | $E_0$ minimal, **additive** | `III` | `2` | `6` | `5` | $16 B^2 C^2$ | $16\, R(x_t)$ |
| **$a_t = 2$** | $E_0$ minimal, **additive** | `I_1^*` | `6` | `8` | `3` | $16 B^2 C^2$ | $4\, R(x_t)$ |
| **$a_t = 3$** | $E_0$ minimal, **additive** | `III^*` | `8` | `10` | `3` | $16 B^2 C^2$ | $4\, R(x_t)$ |
| **$a_t = 4$** | Scaled $u=2$, **GOOD reduction!** | **`I_0`** | **`1`** | **`0`** | **`0`** | $2^{-8} B^2 C^2 = (3 x_t x_{t+1})^2$ | $\frac{1}{2}\, R(x_t)$ |
| **$a_t \ge 5$** | Scaled $u=2$, **semistable mult.** | `I_{2a_t - 8}` | $2a_t - 8$ | $2a_t - 8$ | `1` | $2^{-8} B^2 C^2$ | $R(x_t)$ |

*Proof.* On $y^2 = w^3 + (C+1)w^2 + C w$, $(0,0)$ is singular mod $2$ and $2 \mid b_2$ (additive on $E_0$).
- **$a_t = 1$ ($v_2(C) = 1$):** $a_6 = 0 \equiv 0 \pmod 4$, but $v_2(b_8) = v_2(-C^2) = 2 < 3$, so Tate's algorithm terminates at Step 4: Kodaira `III`, $m_2 = 2$, $v_2(\Delta_{\min}) = 6$, and by Ogg's formula $v_2(N) = 6 + 1 - 2 = 5$.
- **$a_t \ge 2$ ($4 \mid C$):** $8 \mid b_8$, $8 \mid b_6 = 0$. Applying $y \mapsto y + w$ ($s = 1$) gives $(a_1', a_2', a_3', a_4', a_6') = (2, C, 0, C, 0)$, satisfying all Step 6 divisibilities, with Step-6 cubic $P(T) = T^3 + \frac{C}{2} T^2 + \frac{C}{4} T \equiv T^3 + \frac{C}{4} T \pmod 2$.
  - **$a_t = 2$ ($\frac{C}{4}$ odd):** $P(T) \equiv T(T+1)^2 \pmod 2$ has a double root at $T = 1$. Shifting $w \mapsto w + 2$ ($r = 2$) yields $a_1'' = 2, a_2'' = C+6 \equiv 2 \pmod 4, a_3'' = 4, a_4'' = 5C+12 \equiv 0 \pmod 8, a_6'' = 6C+8 = 8(3x_{t+1}+1) \equiv 0 \pmod{16}$. The Step-7 ($n=1$) quadratic $Y^2 + \frac{a_3''}{4}Y - \frac{a_6''}{16} \equiv Y^2 + Y - \frac{3x_{t+1}+1}{2} \pmod 2$ has nonzero $Y$-coefficient $1$, hence $2$ distinct roots over $\overline{\mathbb{F}}_2$: Kodaira `I_1^*`, $m_2 = 6$, $v_2(\Delta_{\min}) = 8$, $v_2(N) = 8 + 1 - 6 = 3$.
  - **$a_t \ge 3$ ($8 \mid C$):** $P(T) \equiv T^3 \pmod 2$ (triple root at $0$), Step-8 quadratic $Y^2 \pmod 2$ (double root at $0$). Step 9 checks $16 \mid a_4' = C$:
    - **$a_t = 3$ ($16 \nmid C$):** Terminates at Step 9: Kodaira `III^*`, $m_2 = 8$, $v_2(\Delta_{\min}) = 10$, $v_2(N) = 10 + 1 - 8 = 3$.
    - **$a_t \ge 4$ ($16 \mid C$):** Both $16 \mid a_4'$ and $64 \mid a_6' = 0$, so Step 11 scales down by $u = 2$ to the minimal model
      $$Y^2 + XY = X^3 + \frac{C}{4} X^2 + \frac{C}{16} X, \qquad b_2''' = 1 + C \equiv 1 \pmod 2, \quad v_2(\Delta''') = 2 a_t - 8.$$
      At $a_t = 4$, $v_2(\Delta''') = 0$ (**good reduction $I_0$**, $v_2(N) = 0$); at $a_t \ge 5$, $2 \nmid b_2'''$ and $v_2(\Delta''') = 2a_t - 8 \ge 2$ (**multiplicative $I_{2a_t-8}$**, $v_2(N) = 1$). $\blacksquare$

*(Independently verified by our exact Tate's algorithm implementation on `128 / 128` odd residues $x \in [1, 255]$ at $p = 2$, `95 / 95` odd prime divisors for $x \le 63$, `9 / 9` Cremona benchmark curves including `15a1` and `24a1`, and `180 / 180` universal $u \equiv 1 \pmod 4$ Frey triples `y^2 = w(w+u)(w+v)` `[C]`.)*

---

### 2.2 Exact Szpiro–ABC Bridge & Exhaustive `x < 5,000,000` Szpiro Atlas (`[P]` + `[C]`)

**Corollary 2.2 (Exact Factor-4 Szpiro–ABC Bridge, `[P]` + `[R: ABC]`).**
*Because $A = 1$ is fixed while $B = 3x_t \approx C$, $|\Delta_{\min}(E_{x_t})| = 2^{\kappa_\Delta/\log 2} B^2 C^2 \asymp C^4$ (NOT $C^6$!). Writing $\kappa_\Delta(a_t) = +4\log 2$ ($a_t \le 3$) or $-8\log 2$ ($a_t \ge 4$), and $\kappa_N(a_t) \in \{4, 2, 2, -1, 0\}\log 2$ for $a_t = 1, 2, 3, 4, \ge 5$, the exact Szpiro ratio $\sigma(E_{x_t}) := \frac{\log|\Delta_{\min}(E_{x_t})|}{\log N(E_{x_t})}$ satisfies*
$$\sigma(E_{x_t}) = \frac{4\log C + \kappa_\Delta(a_t) + 2\log(1 - 1/C)}{\log R(x_t) + \kappa_N(a_t)} = 4\, q_{\mathrm{abc}}(x_t) + \frac{\kappa_\Delta(a_t) - 4 q_{\mathrm{abc}}(x_t)\kappa_N(a_t)}{\log R(x_t)} + O\Big(\frac{1}{(\log R)^2}\Big).$$
*Consequently:*
- *Generically ($q_{\mathrm{abc}} \to \frac{1}{2}$), **$\sigma(E_{x_t}) \to 2$**.*
- *Under the ABC conjecture ($q_{\mathrm{abc}} \le 1 + \varepsilon$), every sufficiently large Collatz–Frey curve satisfies **$\sigma(E_{x_t}) \le 4 + \varepsilon$** — sitting **two full units below** Szpiro's universal conjecture $\sigma(E) < 6 + \varepsilon$!*

**Exhaustive `3x+1` Collatz–Frey Szpiro Atlas (`x < 3M`: `1.5M` curves; `x < 5M`: `2.5M` curves, `[C]`):**
- **Global range (`x < 5M`):** $\sigma_{\min} = 1.688758$ (`x = 7`), $\overline{\sigma} = 2.053942$ (vs. $\overline{4q} = 2.124792$), **$\sigma_{\max} = 4.384810$** at **`x = 19,845 -> 3,721`**.
- **Tail counts (`x < 3M` / `< 5M`):** $\sigma > 4.0$: **`11` / `12`**; $\sigma > 4.5$: **`0` / `0`**; $\sigma > 6.0$: **`0` / `0`**.

#### 2-adic Reduction Class Breakdown (`odd x < 5,000,000`, `[C]`)

| 2-adic Class | Count | $\overline{\sigma}$ | $\overline{4 q_{\mathrm{abc}}}$ | $\overline{\sigma - 4q}$ | $\max \sigma$ | $\arg\max x_t$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`a=1` (`III`, additive)** | `1,250,000` | `1.980745` | `2.072485` | `-0.091739` | `4.270892` | `2,722,815` |
| **`a=2` (`I_1^*`, additive)** | `625,000` | `2.116622` | `2.122551` | `-0.005929` | `4.220697` | `19,521` |
| **`a=3` (`III^*`, additive)** | `312,500` | `2.165332` | `2.173805` | `-0.008473` | `3.952183` | `3,549` |
| **`a=4` (`I_0`, GOOD at 2!)** | `156,250` | `2.081051` | `2.228938` | `-0.147887` | **`4.384810`** | **`19,845`** |
| **`a>=5` (`I_{2a-8}`, semistable)** | `156,250` | `2.138907` | `2.350044` | `-0.211137` | `4.217556` | `631,125` |

#### Top-10 Global Collatz–Frey Szpiro Records (`odd x < 5,000,000`, `[C]`)

| Rank | $x_t$ | $x_{t+1}$ | $a_t$ | $(v_2(\Delta_{\min}), v_2(N))$ | Conductor $N$ | $\sigma(E_{x_t})$ | $q_{\mathrm{abc}}$ | $\sigma - 4q$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **1** | **`19,845`** | `3,721` | **`4`** | **`(0, 0)` GOOD** | `6,405` | **`4.384810`** | `1.162440` | `-0.2650` |
| 2 | `2,722,815` | `4,084,223` | `1` | `(6, 5)` add | `5,697,120` | `4.270892` | `1.245086` | `-0.7095` |
| 3 | `19,521` | `14,641` | `2` | `(8, 3)` add | `63,624` | `4.220697` | `1.134728` | `-0.3182` |
| 4 | `631,125` | `1,849` | `10` | `(12, 1)` semi | `241,230` | `4.217556` | `1.166246` | `-0.4474` |
| 5 | `4,465,125` | `837,211` | `4` | `(0, 0)` GOOD | `1,870,365` | `4.161334` | `1.084285` | `-0.1758` |
| 6 | `161,109` | `59` | `13` | `(18, 1)` semi | `78,234` | `4.154319` | `1.161615` | `-0.4921` |
| 7 | `456,533` | `2,675` | `9` | `(10, 1)` semi | `247,170` | `4.104979` | `1.137882` | `-0.4465` |
| 8 | `87,381` | `1` | `18` | `(28, 1)` semi | `58,254` | `4.042938` | `1.137076` | `-0.5054` |
| 9 | `1,365,525` | `64,009` | `6` | `(4, 1)` semi | `903,210` | `4.036652` | `1.110251` | `-0.4044` |
| 10 | `943,041` | `707,281` | `2` | `(8, 3)` add | `5,336,232` | `4.015131` | `1.053301` | `-0.1981` |

*(Why does `x = 19,845` beat `x = 2,722,815` despite lower $q_{\mathrm{abc}}$? At $q > 1$, the additive conductor penalty $16 R$ at $a_t = 1$ inflicts $\sigma - 4q \approx -12\log 2 / \log R = -0.71$, whereas good reduction at $a_t = 4$ cuts $N = R/2$ and incurs only $-4\log 2 / \log R = -0.265$!)*

---

## Pillar 3 — Exact Radical-Defect Coprimality Covariance, Ultrametric Anti-Locking & Radical-Monotone Runs

### 3.1 Complete Ultrametric Coprimality Covariance Theorem (`[P]` + `[C]`)

Let $\delta_{\mathrm{rad}}^{(6)}(x) := \sum_{p \ge 5} X_p \log p$ where $X_p := (v_p(x) - 1)_+$, and $Y_p := (v_p(T_{q_0,d}(x)) - 1)_+$.

**Theorem 3.1 (Exact Haar Moments & General $p$-adic Ultrametric Covariance Law, `[P]`).**
*Under Haar measure on odd integers $\mathbb{Z}_2^\times \times \prod_{p \ge 3} \mathbb{Z}_p$:*
1. *(Exact Marginals):* For every prime $p \ge 5$, $\mathbb{E}[X_p] = \frac{1}{p(p-1)}$ and $\operatorname{Var}(X_p) = \frac{p^2 + p - 1}{p^2(p-1)^2}$, yielding
   $$\mu_{\mathrm{rad}}^{(6)} = \sum_{p \ge 5} \frac{\log p}{p(p - 1)} = 0.22569047\dots, \qquad \operatorname{Var}\big(\delta_{\mathrm{rad}}^{(6)}(x)\big) = \sum_{p \ge 5} \frac{p^2 + p - 1}{p^2(p - 1)^2}(\log p)^2 = 0.65659955\dots$$
2. *(Cross-Prime Independence):* Because $v_q(T_{q_0,d}(x)) = v_q(q_0 x + d)$ depends solely on $x \bmod q^k$ (never on $a_t$), CRT forces $\operatorname{Cov}(X_p, Y_q) = 0$ for all distinct primes $p \ne q \ge 5$, so $\operatorname{Cov}(\delta_{\mathrm{rad}}^{(6)}(x_t), \delta_{\mathrm{rad}}^{(6)}(x_{t+1})) = \sum_{p \ge 5} (\log p)^2 \operatorname{Cov}(X_p, Y_p)$ exactly.
3. *(Exact Per-Prime Covariance by $p$-adic Regime):*
   - **(a) Coprime regime ($p \nmid q_0 d$):** $p \mid x_t \implies p \nmid x_{t+1}$, so $X_p Y_p = 0$ identically and $\operatorname{Cov}(X_p, Y_p) = -\frac{1}{p^2(p-1)^2} < 0$.
   - **(b) Multiplier-absorbed regime ($p \mid q_0, p \nmid d$, e.g. $p = 5$ on `5x+1`):** $Y_p \equiv 0$ identically, so $\operatorname{Cov}(X_p, Y_p) = 0$ (removing the $p = 5$ negative term `-0.006476` and reducing $|\operatorname{Cov}|$ by **`69%`**!).
   - **(c) Shift-locked ultrametric regime ($p \nmid q_0, r := v_p(d) \ge 1$):** By the ultrametric triangle inequality on $q_0 x_t + d$:
     - For $k = v_p(x_t) < r$: $v_p(q_0 x_t + d) = k$, so $Y_p = X_p = (k-1)_+$ (**exact sub-threshold diagonal locking** for $2 \le k \le r-1$).
     - For $k = r$: $X_p = r - 1$ and $\mathbb{E}[Y_p \mid k = r] = (r - 1) + \frac{p}{(p-1)^2}$.
     - For $k > r$: $v_p(q_0 x_t + d) = r$ identically, capping $Y_p = r - 1$.
     Summing over $k \ge 0$ gives the **exact closed-form ultrametric law**:
     $$\operatorname{Cov}(X_p, Y_p) = \sum_{k=2}^{r-1} (k - 1)^2 \frac{p - 1}{p^{k+1}} + \frac{(r - 1)\big((r - 1)(p - 1) + 2\big)}{p^r (p - 1)} - \frac{1}{p^2(p - 1)^2}.$$
     *Crucially, at **$r = 1$** (`3x+5` at $p = 5$), BOTH positive terms vanish identically ($X_5 Y_5 = 0$ because $v_5(x_t) \ge 2 \implies v_5(3x_t+5) = 1 \implies Y_5 = 0$!), proving **Ultrametric Anti-Locking**: Lag-1 $\operatorname{Cov}(\delta_{\mathrm{rad}}^{(6)})$ on `3x+5` equals that of `3x+1` and `3x-1`! Only at $r \ge 2$ (`3x+25`, `3x+125`) does Lag-1 flip strongly positive.*
4. *(Contrast with Full Valuation $v_5$ & Lag-2 Resonance on `3x+5`):* On `3x+5`, $\operatorname{Cov}(v_5(x_t), v_5(x_{t+1})) = \frac{3}{10} - \frac{1}{16} = +\frac{19}{80} = +0.237500$ (vs. $-\frac{1}{16} = -0.062500$ on `3x+1`). Moreover, at **Lag 2** on `3x+5`, whenever $v_5(x_0) \ge 2$, step 1 forces $x_1 = 5 u_1$ with $u_1 \equiv 2^{-a_0} \pmod 5$, and step 2 produces $3x_1 + 5 = 5(3u_1 + 1)$, which re-inflates to $v_5(x_2) \ge 2$ **if and only if $a_0 \equiv 1 \pmod 4$** (probability $8/15 = 53.3\%$), yielding exact analytic 5-adic Lag-2 contribution $(\mathbb{E}[X_5 Z_5] - \frac{1}{400})(\log 5)^2 = +0.076414$ (total Lag-2 $\approx +0.07323$ after $p \ge 7$ terms)! $\blacksquare$

#### Exact Empirical Verification Across All Seven Map Regimes (`odd x < 5,000,000`, `[C]`)

| Map | Exact Haar Lag-1 Cov | Empirical Lag-1 Cov | Empirical $\rho_1$ | Empirical Lag-2 Cov | Empirical $\operatorname{Cov}(v_5(x_t), v_5(x_{t+1}))$ | Exact Theory $\operatorname{Cov}(v_5)$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`3x+1` (all odd)** | **`-0.009650`** | **`-0.009596`** | `-0.014774` | `-0.010132` | **`-0.062500`** | `-1/16 = -0.062500` |
| **`3x-1` (all odd)** | **`-0.009650`** | **`-0.009913`** | `-0.015198` | `-0.009303` | **`-0.062500`** | `-1/16 = -0.062500` |
| **`3x+5` (all odd, $r=1$)** | **`-0.009650`** | **`-0.009847`** | `-0.015097` | **`+0.073130`** | **`+0.237500`** | `+19/80 = +0.237500` |
| **`3x+5` ($5 \nmid x$ only)** | `-0.003174` | `-0.003449` | `-0.007386` | `-0.002794` | `0.000000` | `0` |
| **`5x+1` (all odd)** | **`-0.003174`** | **`-0.003184`** | `-0.005798` | `-0.003235` | `0.000000` | `0` |
| **`3x+25` (all odd, $r=2$)** | **`+0.145767`** | **`+0.145741`** | **`+0.224388`** | `+0.161520` | `+0.297499` | `+119/400 = +0.2975` |
| **`3x+125` (all odd, $r=3$)** | **`+0.176851`** | **`+0.176472`** | **`+0.270566`** | `+0.179448` | `+0.309499` | `+619/2000 = +0.3095` |

---

### 3.2 Radical-Monotone Orbits on `3x+1` (`[P]` + `[C]`)

Because $\gcd(x_t, x_{t+1}) = 1$, $\operatorname{rad}(x_{t+1}) = \operatorname{rad}(x_t)$ occurs **only** at the fixed point $x_t = 1 \to 1$ (`[P]`). Comparing $\operatorname{rad}(x_{t+1}) < \operatorname{rad}(x_t) \iff \delta_{\mathrm{rad}}(x_{t+1}) - \delta_{\mathrm{rad}}(x_t) > \log 3 - a_t \log 2$ across all `2,500,000` odd integers $x < 5{,}000{,}000$ (`[C]`):

- **All odd $x$ (`2,500,000` steps):** $\mathbb{P}(\operatorname{rad}(x_{t+1}) < \operatorname{rad}(x_t)) = \mathbf{0.466178}$ vs. $\mathbb{P}(\operatorname{rad}(x_{t+1}) > \operatorname{rad}(x_t)) = \mathbf{0.533822}$ (`1` equality at `x = 1`).
- **On $3 \nmid x$ (`1,666,667` steps):** $\mathbb{P}(\operatorname{rad}(x_{t+1}) < \operatorname{rad}(x_t)) = \mathbf{0.505439}$ (**strictly above `1/2`!**). *Mechanism (`[P]`):* Because the smallest nonzero jump of $\delta_{\mathrm{rad}}^{(6)}$ is $\log 5 = 1.6094 > \log(8/3) = 0.9808$, the symmetric jump distribution $F(u) = \mathbb{P}(\Delta_\delta > u)$ is nearly flat across $u \in \{\log(4/3), \log(3/2), \log(8/3)\}$, giving excess $\big(\frac{1}{2} - \frac{1}{4} - \frac{1}{8}\big) F(\log 5^-) = +\frac{1}{8} F(\log 5^-) > 0$!
- **On $3 \mid x$ (`833,333` steps):** $\mathbb{P}(\operatorname{rad}(x_{t+1}) < \operatorname{rad}(x_t)) = \mathbf{0.387655}$ (**dramatically below `1/2`!**). *Mechanism (`[P]`):* One-third of $3 \mid x$ satisfy $9 \mid x$, giving $\delta_{\mathrm{rad}}(x_t) \ge \log 3 = 1.0986 > \log(8/3)$ while $3 \nmid x_{t+1}$, flipping both $a_t = 2$ and $a_t = 3$ steps into radical increases.
- **Longest Consecutive Strictly Radical-Increasing Run (`x < 5M`, `[C]`):** **`len = 21`** starting at **`x = 2,796,201`** ($3^5 \cdot 37 \cdot 311$, $\operatorname{rad} = 34{,}521$) $\to$ `2,097,151` ($2^{21}-1 = 7^2 \cdot 127 \cdot 337$, $\operatorname{rad} = 299{,}593$) followed by `20` consecutive $a_t = 1$ Mersenne steps up to `6,973,568,801`! *(Remarkably, step 0 is an $x$-decreasing $a_t = 2$ step that STILL increases the radical by `8.7x`!)*
- **Longest Consecutive Strictly Radical-Decreasing Run (`x < 5M`, `[C]`):** **`len = 17`** starting at **`x = 2,074,305`** $\to 1{,}555{,}729 \to \dots \to 31$ (`18` consecutive squarefree odd nodes with $a_t \ge 2$).

---

## Pillar 4 — Complete `404`-Cycle (`5,943` Nodes) + `5x+1` Atlas & Honest Global Barrier

### 4.1 Complete `404`-Cycle (`5,943` Edges) + `5x+1` (`8` Edges) Audit (`[C]`)

Exhaustive enumeration of all primitive nontrivial cycles of $3x + d$ ($|d| \le 299$, $\gcd(|d|, 6) = 1$, $x_{\min} \le 200{,}000$, $K \ge 2$, $\gcd(x_t, |d|) = 1$) recovers the exact canonical benchmark: **`404` cycles, `5,943` nodes/edges, $\max x = 2{,}277{,}097$**. On every single cycle (`404 / 404`), the generalized **Global Cycle-Radical Product Identity**
$$\sum_{t=0}^{K-1} \log R(x_t) = 2\sum_{t=0}^{K-1} \log C_t - \left[(S - K)\log 2 - K\log\operatorname{rad}(|d|) + \sum_{t=0}^{K-1}\big(\delta_{\mathrm{rad}}'(x_t) + \delta_{\mathrm{rad}}(x_{t+1})\big) + \sum_{t=0}^{K-1}\operatorname{sgn}(d)\log\Big(1 + \frac{d}{3 x_t}\Big)\right]$$
holds to `< 1e-8`.

- **Aggregate `404`-Cycle Statistics (`5,943` edges):** $\overline{q}_{\mathrm{abc}} = 0.411712$, $\overline{\sigma} = 2.035134$, **`0 / 5,943` edges with $q > 1.0$**, **`0 / 5,943` with $q > 0.9$**, `5,732 / 5,943` (`96.45%`) with $q < 0.5$, and **`1 / 5,943` edge with $\sigma > 4.0$**.

#### Top-10 Cycle Edges by $q_{\mathrm{abc}}$ Across All `404` Cycles (`5,943` Edges, `[C]`)

| Rank | Map | $K$ | $x_{\min}$ | Edge $x_t \to x_{t+1}$ | $a_t$ | $C$ | $R$ | $q_{\mathrm{abc}}$ | Canonical $\sigma(E)$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **1** | **`3x+289`** | `14` | `1` | `245 -> 1` | `10` | `1,024` | `3,570` | **`0.847335`** | **`4.015779`** *(sole $\sigma > 4$)* |
| 2 | `3x+137` | `4` | `1` | `125 -> 1` | `9` | `512` | `4,110` | `0.749692` | `3.440052` |
| 3 | `3x+125` | `19` | `47` | `961 -> 47` | `6` | `3,008` | `43,710` | `0.749535` | `3.374971` |
| 4 | `3x+169` | `23` | `17` | `125 -> 17` | `5` | `544` | `6,630` | `0.715842` | `3.314601` |
| 5 | `3x-25` | `22` | `113` | `121 -> 169` | `1` | `363` | `4,290` | `0.704731` | `2.931339` |
| 6 | `3x+121` | `18` | `5` | `125 -> 31` | `4` | `496` | `10,230` | `0.672211` | `3.315413` |
| 7 | `3x+245` | `22` | `167` | `3,481 -> 167` | `6` | `10,688` | `2,069,130` | `0.637909` | `2.923711` |
| 8 | `3x+137` | `18` | `503` | `106,621 -> 625` | `9` | `320,000` | `438,212,310` | `0.637046` | `2.763978` |
| 9 | `3x+289` | `14` | `1` | `1 -> 73` | `2` | `292` | `7,446` | `0.636733` | `2.684615` |
| 10 | `3x+49` | `22` | `25` | `517 -> 25` | `6` | `1,600` | `108,570` | `0.636280` | `2.732806` |

*(Why does `3x+289` `245 -> 1` reach $\sigma = 4.0158 > 4 q_{\mathrm{abc}} = 3.389$? Because $A = 289 = 17^2$ is comparable to $C = 1024$ rather than fixed at $1$, restoring the factor $|d|^2 = 289^2$ in $|\Delta_{\min}| \propto (ABC)^2$!)*

#### Highest Mean-$q_{\mathrm{abc}}$ Cycles (`404` Atlas + `3` `5x+1` Controls, `[C]`)

| Map | Cycle ($K, S$) | $x_{\min}$ | $x_{\max}$ | $\overline{q}_{\mathrm{abc}}$ | $\max q_{\mathrm{abc}}$ | $\overline{\sigma}$ | $\#(q > 1)$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`5x+1` control** | `{17, 43, 27}` (`3, 7`) | `17` | `43` | **`0.679711`** | `0.787990` | `2.513752` | `0` |
| **`5x+1` control** | `{1, 3}` (`2, 5`) | `1` | `3` | `0.670991` | `0.815180` | `1.775455` | `0` |
| **`3x+137`** | $K=4, S=14$ | `1` | `125` | **`0.561042`** | `0.749692` | `2.683142` | `0` |
| **`3x-1`** | `{17..91}` (`7, 11`) | `17` | `91` | `0.556902` | `0.630665` | `1.937243` | `0` |
| **`5x+1` control** | `{13, 33, 83}` (`3, 7`) | `13` | `83` | `0.550207` | `0.649412` | `1.845869` | `0` |
| **`3x-1`** | `{5, 7}` (`2, 3`) | `5` | `7` | `0.537914` | `0.569377` | `1.932209` | `0` |
| **`3x+17`** | `{1, 5}` (`2, 7`) | `1` | `5` | `0.518210` | `0.555904` | `2.090956` | `0` |
| **`3x+5`** | `{19, 31, 49}` (`3, 5`) | `19` | `49` | `0.516686` | `0.605904` | `2.188204` | `0` |

---

### 4.2 Honest Global Barrier (`[H]`)

Continent 281 establishes exact arithmetic-geometric laws for step-level Collatz–ABC quality and Collatz–Frey elliptic curves, **and simultaneously proves a decisive negative barrier against using step-level ABC / Szpiro bounds to resolve the global Collatz Conjecture**:

1. **The Factor-of-Two Bulk Gap:** For density-1 odd integers (and on every single one of the `404` real primitive `3x ± d` cycles plus all `3` `5x+1` cycles), step-level ABC quality converges to **$q_{\mathrm{abc}}(x_t) \to \frac{1}{2}$** (with $\sigma(E_{x_t}) \to 2$), sitting a full factor of **$2$** below the $q = 1$ ABC wall (and a factor of **$3$** below Szpiro's $\sigma = 6$ wall). Even on an arbitrary hypothetical nontrivial `3x+1` cycle, Theorem 1.4 shows that unless the cycle achieves extreme radical compression ($\overline{\delta}_{\mathrm{rad}} \ge \frac{1}{2}\log x_{\min}$, i.e., geometric-mean $\operatorname{rad}(x_t) < 0.731 \sqrt{x_t}$), more than `98%` of its edges sit safely below $q = 1$ where the ABC conjecture imposes **zero** constraint.
2. **Zero Coupling Between Global Closure and Local Radicals:** Unlike the global cycle equation $2^S - 3^K = \dots$ (where $2^S$ and $3^K$ are pure prime powers with radical $6$), individual steps $3x_t + 1 = 2^{a_t} x_{t+1}$ involve generic odd integers $x_t, x_{t+1}$ whose coprime-to-6 radical defects are nearly uncorrelated ($\rho_1 = -0.0148$). Therefore, **Elimination Filter Test 308 verdict:** step-level ABC quality, Frey–Szpiro ratios, and radical-defect covariance produce sharp structural exclusions for extreme thin slices (pure-square cycles, pure-$q>1$ near-squarefree cycles, pure-$3$-full cycles under ABC) and cleanly diagnose ultrametric $p$-adic shift mechanics, **but cannot rule out bulk nontrivial `3x+1` cycles or divergent orbits**.

---

## Appendix — Self-Contained Reproducibility & Verification Summary

All computations were executed via four C11 binaries compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings, `0` errors) and two pure-Python verification scripts, each individually run under strict `240 MB` virtual-memory and `12 s` wall-clock limits (`exit 0`, total wall time `6.09 s`):

- **`p1_abc_spectrum.c`** (`25 MB` odd-only `uint16_t` SPF sieve to `25,000,010`): Exhaustive `x < 3M` & `x < 5M` censuses across `3x+1`, `3x-1`, `3x+5` ($5 \nmid x$), `5x+1`; second-order law verification; top-15 records; consecutive $q > 1$ chain search.
- **`p2_frey_szpiro.c`** (`15 MB` odd-only SPF sieve to `15,000,010`): Exact minimal discriminant, conductor, and Szpiro ratio across `1.5M` (`< 3M`) and `2.5M` (`< 5M`) Collatz–Frey curves, stratified by all five 2-adic reduction classes.
- **`p3_covariance_and_radruns.c`** (`25 MB` odd-only SPF sieve): Exact Haar prime sums ($5 \le p < 2\text{M}$), Lag-1 and Lag-2 covariances across `7` affine map regimes (`3x+1`, `3x-1`, `3x+5` all odd / $5 \nmid x$, `5x+1`, `3x+25`, `3x+125`), $v_5$ covariance, and radical-monotone probabilities/runs.
- **`p4_cycles_atlas.c`**: Full enumeration of `404` primitive `3x ± d` cycles (`5,943` edges, $\max x = 2{,}277{,}097$) + `3` `5x+1` cycles (`8` edges), `< 1e-8` cycle-radical product identity certification on all `404 / 404` cycles, and complete $q_{\mathrm{abc}}$ / $\sigma$ rankings.
- **`tate_verify.py` & `p5_families_and_tate.py`**: Exact Silverman IV.9 Tate's algorithm verifier (`9/9` Cremona benchmarks, `128/128` odd $x \in [1, 255]$ at $p = 2$, `95/95` odd primes $p \ge 3$ for $x \le 63$, `180/180` universal $u \equiv 1 \pmod 4$ Frey triples), Pell ($k \le 21$) and Jacobsthal ($m \le 27$) exact family certifications, and exact 5-adic Lag-2 analytic covariance verification (`+0.076414` 5-adic term).

---

## Part II — Continent 282 (Test 309): Engel, Pierce, & Lüroth Series Expansions of Collatz Step Ratios & Rational Cycle Coordinates

# Wave 154A-B — Continent 282 (Elimination Filter Test 309): Engel, Pierce (Alternating Engel), & Lüroth Series Expansions of Collatz Step Ratios — Exact Four-Tier Asymptotic Hierarchy ($O(1)$ vs. $\Theta(\log\log x)$ vs. $\Theta(\log x)$ vs. $\Theta(\sqrt{x})$), Jacobsthal-Tower & Interleaved Stabilization Laws, Two-Sided Pierce Stability, Mersenne Pure-Period Lüroth Families, Bounded-$L_{\mathrm{Engel}}$ / $B=4\to 5$ $L_{\mathrm{Pierce}}$ Rigidity, & `404`-Cycle Atlas

> **Status:** Complete (`[P]` mathematical proofs, `[C]` exact certified computations, `[R]` external references, `[H]` honest global barrier). Zero Lean LOC (`METHODOLOGY.md` fast-kill discipline). All four C11 binaries (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `0` warnings, `0` errors) and Python verification scripts pass `replay.sh` (`exit 0`, `4.22s` wall time) under strict per-process `(ulimit -v 240000 && timeout 12s ...)` budgets.
>
> **Scope & Prior-Art Orthogonality:** `100%` virgin Engel, Pierce (alternating Engel), and Lüroth series territory along the accelerated odd Syracuse map $T_{q,d}(x) = (qx + d)/2^{a(x)}$ ($a(x) = v_2(qx + d) \ge 1$) for `3x+1`, `3x-1`, `3x+5`, `5x+1`, and all **`404`** canonical primitive nontrivial positive $3x \pm d$ cycles (`5,943` edges). Directly extends Continent 272's greedy Fibonacci–Sylvester Egyptian-fraction cascade into a complete **Four-Tier Asymptotic Hierarchy** across all four classical unit-fraction / piecewise-linear series expansions of step ratios $r(x) := \min(x, T(x))/\max(x, T(x)) \in (0, 1)$.

---

## Executive Summary

| # | Headline Discovery / Theorem | Tag | Quantitative / Structural Summary |
|---|---|---|---|
| **1** | **Exact Four-Tier Asymptotic Hierarchy on `3x+1` Upward `a = 1` Steps** | `[P]`+`[C]` | Across the four classical series algorithms applied to $r(x) = \frac{2x}{3x+1}$ ($x \equiv 3 \pmod 4$), step-ratio complexity separates into **four strictly distinct asymptotic tiers**:<br>• **Tier 1 — Pierce:** **$O(1)$**, identically **$L_{\mathrm{Pierce}} \equiv 5$** for 100% of odd $x \equiv 3 \pmod 4$, $x \ge 7$.<br>• **Tier 2 — Greedy Egyptian (`C272`):** **$\Theta(\log\log x)$** (Sylvester double-exponential cascade).<br>• **Tier 3 — Engel:** **$\Theta(\log x)$** (exact Jacobsthal `4`-tower $\lfloor\log_4(3x+1)\rfloor$ + $\sim 0.92\ln(x-J_{k^*})$ tail, total $\approx 1.656\ln x$).<br>• **Tier 4 — Lüroth:** **$\Theta(\sqrt{x})$** (exact dyadic `2`-tower prefix + pseudorandom cycle with $\mathbb{E}[\mu+\pi] \approx 0.7\sqrt{q}$). |
| **2** | **Engel-Jacobsthal Tower & Exact `1`-Preimage / $\Delta_{\mathrm{tail}}=1$ IFF Law** | `[P]`+`[C]` | For $r = \frac{2x}{3x+1}$, Engel begins $[2, 4, \dots, 4]$ of length $k^* = \lfloor \log_4(3x+1)\rfloor$ with exact remainder $r_{k^*} = \frac{x - J_{k^*}}{3x+1}$ ($J_k = \frac{4^k-1}{3}$). It is a pure-`4` tower **iff** $x = J_{k^*}$ (`9/9` odd $x < 200\text{k}$, `0` errors). For genuine `a = 1` ($x \equiv 3 \pmod 4$), $x - J_{k^*} \equiv 2 \pmod 4$ forces $\Delta_{\mathrm{tail}} \ge 1$, with **$\Delta_{\mathrm{tail}}(x) = 1$ iff $x = J_{k^*} + 2 = \frac{4^{k^*}+5}{3}$** (`0/50,000` errors). Prime vs. composite $M = (3x+1)/2$ explains the post-tower slope (`1.049 ln u` on `56,166` primes vs. `0.955 ln u` on composites at $k = 10$). |
| **3** | **Exact 5-Term Pierce Identity & Universal Two-Sided Pierce Stability** | `[P]`+`[C]` | For **100%** of `3x+1` `a = 1` steps ($x \ge 7$): $\frac{2x}{3x+1} = [1, 2, 3, \frac{3x-1}{4}, \frac{3x+1}{2}]$ (`0/50,000` errors). **Surprising Refutation of Pierce Blowup:** Pierce **NEVER** suffers a $\Theta(\log x)$ blowup on *any* fixed-$a$ branch of `3x+1`, `3x-1`, `3x+5`, or `5x+1`! The alternating derivative $dr_k/dr_{k-1} = -p_k < 0$ converts approach-from-above into approach-from-below in one step via Shallit's identity $p_m \mapsto (p_m - 1, p_m)$, proving **$L_{\mathrm{Pierce}}(\frac{\alpha}{\beta} \pm \frac{\gamma}{q}) = O_{\alpha,\beta,\gamma}(1)$ from BOTH sides**. |
| **4** | **Interleaved Jacobsthal Stabilization & Sign-Conjugacy Swap** | `[P]`+`[C]` | On `3x+1` downward `a >= 2`, **Engel** stabilizes iff $x > J_{2\lfloor(a+1)/2\rfloor-1}$ (odd-index Jacobsthal $J_1, J_3, J_5, \dots$, `a=2` exact $[2,2,x]$) and **Pierce** stabilizes iff $x > J_{2\lfloor a/2\rfloor}$ (even-index Jacobsthal $J_2, J_4, J_6, \dots$, `a=2,3` exact $L=3$) — quadratic $\Theta(4^a)$ vs. C272's cubic $\Theta(8^a)$ Egyptian threshold (`0` errors, $a = 2..30$ up to $3.84\times 10^{17}$). On **`3x-1`**, Engel completely swaps (`a=1`: exact 4-term $[2,3,\frac{3x+1}{4},\frac{3x-1}{2}]$; `a >= 2`: pure-$(2^{2m-1}+1)$ tower $\Theta(\log x)$, pure-`3` iff $x = 3^k$ on `a=2`), while Pierce executes a constant-offset Case-A/B parity swap (`a=1`: $L \equiv 3$; `a=2,3`: mean $5$). |
| **5** | **Exact Lüroth Laws: Mersenne Pure-Period Family & Zero Fixed Points** | `[P]`+`[C]` | On `3x+1`: `a = 2` terminates `100.0%` (`6,249/6,249`) at $[2,2,x]$; `a = 1` ($x \ge 11$) begins with an exact dyadic `2`-tower (`0/12,498` errors). **Mersenne Pure-Period Theorem:** every $x = 2^k - 1$ ($k \ge 4$) on `3x+1` `a = 1` is purely periodic ($\mu = 0, \pi = k - 2$, cycle $[\overline{2,4,2^{k-4}}]$); every $x = 3\cdot 2^k - 1$ ($k \ge 3$) on `3x-1` `a = 2` is purely periodic ($\mu = 0, \pi = k$, cycle $[\overline{2,3,2^{k-2}}]$; `0` errors through $k = 60$). All period-1 orbits satisfy $(d^2 - d - 1) \mid q$, and **ZERO** odd step ratios across all $\mathbb{N}_{\mathrm{odd}}$ on all 4 maps are pure fixed points ($\mu = 0, \pi = 1$). |
| **6** | **Bounded-$L_{\mathrm{Engel}}$ Kill ($B \le 37$) vs. Sharp $B = 4 \to 5$ $L_{\mathrm{Pierce}}$ Transition** | `[P]`+`[C]`+`[R]` | On `3x+1`, pure $L_{\mathrm{Engel}} \le B$ unconditionally kills **all divergent orbits for EVERY $B \ge 1$** and forces $x_{\min} \le J_{B-1} + 2$ (sharp!) on any nontrivial cycle — killing all cycles for **$B \le 13$** with zero Barina ($J_{12}+2 = 5{,}592{,}407$, `2,796,203` odd integers verified directly) and **$B \le 37$** via Barina's $2^{71}$ bound (`[R: Barina 2025]`). Conversely, **Pierce** exhibits a razor-sharp transition: $L_{\mathrm{Pierce}} \le 4$ is unconditionally killed in 3 lines (zero Barina), whereas **$L_{\mathrm{Pierce}} \le 5$ survives completely** on the entire `{1, 2, 3}` shift. |
| **7** | **Canonical `404`-Cycle Atlas (`5,943` Edges) & $\log_2 3 - 1$ Expansions** | `[C]`+`[H]` | Exact `404` cycles (`5,943` edges) + `3` `5x+1` cycles (`8` edges) confirm the Engel Sign-Conjugacy Swap (`d > 0`: up `7.958` vs. down `7.195`; `d < 0`: up `8.331` vs. down **`11.712`**). Gate-0 refinement: `3x-1 {5,7}` has `max_Engel = 4, max_Pierce = 3` (and pure terminating Lüroth), while `{17..91}` has **`max_Engel = 6`** (refuting naive $\le 5$), `max_Pierce = 5`. Notably, the first **four** Pierce partial sums of $\log_2 3 - 1$ match the first four Collatz CF convergents (`1/1, 1/2, 3/5, 7/12`) consecutively before diverging at `117/200`. **Global Barrier (`[H]`):** step-ratio series lengths are purely local functions of $(x_t, a_t, d)$ and impose no global cycle obstruction once $L_{\mathrm{Engel}}$ grows harmlessly as $\frac{1}{2}\log_2 x_t$. |

---

## 0. Exact Definitions & Canonical Uniqueness Conventions

For any reduced rational $r = p/q \in (0, 1)$ ($\gcd(p, q) = 1$, $1 \le p < q$):

1. **Engel Expansion (`[P]`):** Set $r_0 = r$. While $r_{k-1} > 0$, define $e_k := \lceil 1/r_{k-1} \rceil = \lceil q_{k-1}/p_{k-1} \rceil \ge 2$ and $r_k := e_k r_{k-1} - 1 = (e_k p_{k-1} - q_{k-1})/q_{k-1}$ (reduced to lowest terms). Since $e_k p_{k-1} - q_{k-1} < p_{k-1}$, the numerator strictly decreases at every step, guaranteeing finite termination at length $L_{\mathrm{Engel}}(r) \le p$ with $2 \le e_1 \le e_2 \le \dots \le e_L$ and
   $$r = \sum_{k=1}^{L} \frac{1}{e_1 e_2 \cdots e_k}.$$
2. **Canonical Pierce (Alternating Engel) Expansion (`[P]`):** Set $r_0 = r$. While $r_{k-1} > 0$, define $p_k := \lfloor 1/r_{k-1} \rfloor = \lfloor q_{k-1}/p_{k-1} \rfloor \ge 1$ and $r_k := 1 - p_k r_{k-1} = (q_{k-1} \bmod p_{k-1})/q_{k-1}$. Because $r_{k-1} > \frac{1}{p_k + 1}$, we obtain $r_k = 1 - p_k r_{k-1} < \frac{1}{p_k + 1}$, so $1/r_k > p_k + 1$ strictly. Thus:
   - $p_{k+1} = \lfloor 1/r_k \rfloor \ge p_k + 1 > p_k$ holds **automatically** at every step;
   - at the final step $r_{L-1} = 1/p_L < 1/(p_{L-1}+1)$, we automatically have **$p_L \ge p_{L-1} + 2$** (when $L \ge 2$), which is precisely Shallit's uniqueness condition `[R: Shallit 1986]` eliminating the $[p_1,\dots,p_L] = [p_1,\dots,p_L-1,p_L]$ ambiguity.
   Hence every $r \in (0, 1)$ has a unique finite canonical Pierce expansion $r = \sum_{k=1}^{L} \frac{(-1)^{k-1}}{p_1 p_2 \cdots p_k}$ of length $L_{\mathrm{Pierce}}(r) \le p$.
3. **Lüroth Expansion (`[P]`):** For $y \in (0, 1)$, let $d = \lceil 1/y \rceil \ge 2$ and define the terminating Lüroth map
   $$T_{\mathrm{Lür}}(y) := (d - 1)(d y - 1) \in [0, 1), \qquad y = \frac{1}{d} + \frac{1}{d(d-1)} T_{\mathrm{Lür}}(y).$$
   For $y = p/q \in (0, 1)$, $T_{\mathrm{Lür}}(p/q) = \frac{(d-1)(dp - q)}{q} \in \{0, \frac{1}{q}, \dots, \frac{q-1}{q}\}$. Thus the orbit of $p/q$ lies in a finite set of size $q$ and either **terminates** at $0$ in $L$ steps ($\mu_{\mathrm{Lür}} = L, \pi_{\mathrm{Lür}} = 0$) or enters a positive **periodic cycle** of exact preperiod $\mu_{\mathrm{Lür}} \ge 0$ and period $\pi_{\mathrm{Lür}} \ge 1$.
4. **Collatz Step Ratio:** For any odd $x$ with $y = T_{q,d}(x) = (qx + d)/2^{a(x)} \ne x$, define
   $$r(x) := \frac{\min(x, y)}{\max(x, y)} \in (0, 1).$$
   On `3x+1`, upward `a = 1` steps ($x \equiv 3 \pmod 4$) give $r(x) = \frac{2x}{3x+1} < \frac{2}{3}$, while downward `a >= 2` steps give $r(x) = \frac{3x+1}{2^a x} > \frac{3}{2^a}$.

---

## Pillar 1 — Engel-Jacobsthal $\Theta(\log x)$ Tower, Exact 5-Term Pierce Collapse, Universal Two-Sided Pierce Stability, & Sign-Conjugacy Swap

### 1.1 The Engel-Jacobsthal Tower Theorem (`3x+1`, `a = 1`, `[P]` + `[C]`)

Define the **Jacobsthal 1-step odd preimages of `1`**:
$$J_k := \frac{4^k - 1}{3} \qquad (J_0 = 0,\; J_1 = 1,\; J_2 = 5,\; J_3 = 21,\; J_4 = 85,\; J_5 = 341,\; \dots),$$
satisfying $J_{k+1} = 4 J_k + 1$ and $3 J_k + 1 = 4^k$.

**Theorem 1 (Engel-Jacobsthal Tower & Exact Tail-1 Characterization, `[P]`):**
*Let $x \ge 1$ be any odd integer, $r = \frac{2x}{3x+1}$, and $k^*(x) := \max\{k \ge 1 : J_k \le x\} = \lfloor \log_4(3x + 1) \rfloor$. Then:*
1. *(Exact Pure-`4` Prefix):* *The first $k^*(x)$ Engel digits of $\frac{2x}{3x+1}$ are $[2, \underbrace{4, 4, \dots, 4}_{k^*-1}]$, with exact remainder*
   $$r_{k^*} = \frac{x - J_{k^*}}{3x + 1} \in \left[0, \frac{1}{4}\right).$$
2. *(Exact `1`-Preimage IFF):* *The Engel expansion of $\frac{2x}{3x+1}$ is the pure-`4` tower $[2, 4, \dots, 4]$ (length $k^*$) **if and only if** $x = J_{k^*}$ (equivalently $3x + 1 = 4^{k^*}$, i.e., $x$ is an odd 1-step preimage of `1` with even valuation $a(x) = 2k^*$).*
3. *(Forced Tail for Genuine `a = 1` Steps):* *Since $J_k \equiv 1 \pmod 4$ for all $k \ge 1$, every genuine `a = 1` odd integer ($x \equiv 3 \pmod 4$) satisfies $x - J_{k^*} \equiv 2 \pmod 4$, hence $x - J_{k^*} \ge 2$, $e_{k^*+1} \ge 5$, and*
   $$L_{\mathrm{Engel}}\!\left(\frac{2x}{3x+1}\right) = k^*(x) + \Delta_{\mathrm{tail}}(x) \ge \lfloor \log_4(3x+1) \rfloor + 1.$$
4. *(Exact $\Delta_{\mathrm{tail}} = 1$ IFF Characterization):* *Among genuine `a = 1` odd integers ($x \equiv 3 \pmod 4$), the minimum possible tail $\Delta_{\mathrm{tail}}(x) = 1$ occurs **if and only if** $x = J_{k^*} + 2 = \frac{4^{k^*} + 5}{3}$, with exact Engel expansion $[2, \underbrace{4,\dots,4}_{k^*-1}, \frac{3x+1}{2}]$.*
5. *(Sharp Upper Bound for Bounded $L_{\mathrm{Engel}}$):* *For every integer $B \ge 2$,*
   $$\max\left\{x \equiv 3 \pmod 4 : L_{\mathrm{Engel}}\!\left(\frac{2x}{3x+1}\right) \le B\right\} = J_{B-1} + 2 = \frac{4^{B-1} + 5}{3}.$$

*Proof.*
(1) Base $k = 1$: since $x \ge 1$, $\frac{3x+1}{2x} = \frac{3}{2} + \frac{1}{2x} \in (1.5, 2]$, so $e_1 = 2$ and $r_1 = \frac{4x - (3x+1)}{3x+1} = \frac{x - J_1}{3x+1}$. Inductive step: given $r_k = \frac{x - J_k}{3x+1} > 0$,
$$\frac{1}{r_k} = \frac{3x+1}{x - J_k} = 3 + \frac{3 J_k + 1}{x - J_k} = 3 + \frac{4^k}{x - J_k}.$$
Hence $e_{k+1} = \lceil 1/r_k \rceil = 4 \iff \frac{4^k}{x - J_k} \le 1 \iff x \ge J_k + 4^k = J_{k+1}$, and in that case $r_{k+1} = 4 r_k - 1 = \frac{x - (4J_k + 1)}{3x+1} = \frac{x - J_{k+1}}{3x+1}$.
(2) Termination at step $k^*$ holds iff $r_{k^*} = 0 \iff x = J_{k^*}$.
(3)–(4) For $x \equiv 3 \pmod 4$, $u := x - J_{k^*} \equiv 2 \pmod 4$, so $u \ge 2$ and $r_{k^*} > 0$. Termination at step $k^* + 1$ ($\Delta_{\mathrm{tail}} = 1$) holds iff $u \mid (3x+1) = 3u + 4^{k^*} \iff u \mid 4^{k^*}$. The unique power of $2$ congruent to $2 \pmod 4$ is $u = 2$, i.e., $x = J_{k^*} + 2$, where $r_{k^*} = \frac{2}{3x+1} = \frac{1}{(3x+1)/2}$.
(5) Every $x \equiv 3 \pmod 4$ with $x \ge J_B$ has $k^*(x) \ge B$ and $\Delta_{\mathrm{tail}}(x) \ge 1$, so $L_{\mathrm{Engel}} \ge B + 1$. Every $x \equiv 3 \pmod 4$ with $J_{B-1} + 2 < x < J_B$ has $k^*(x) = B - 1$ and $x \ne J_{B-1} + 2$, so $\Delta_{\mathrm{tail}}(x) \ge 2$ by (4), forcing $L_{\mathrm{Engel}} \ge B + 1$. Conversely $x = J_{B-1} + 2$ achieves $L_{\mathrm{Engel}} = B$. $\square$

**Post-Jacobsthal Tail Scaling & Prime/Composite Mechanism (`[C]`):**
Because $u = x - J_{k^*}$ varies periodically in $\log_4 x$, we average $\Delta_{\mathrm{tail}}(x)$ over complete $\log_4$-periods $(J_k, J_{k+1})$ (`p3_zero_barina_verify.c`, `p3_rigidity_and_constants.py`). Under the naive no-gcd Erdős–Rényi–Szüsz heuristic ($p_{n+1}/p_n \sim \operatorname{Unif}(0,1) \implies \mathbb{E}[-\ln(p_{n+1}/p_n)] = 1$), one would expect $\mathbb{E}[\Delta_{\mathrm{tail}}] \sim \ln u$ and total $L_{\mathrm{Engel}} \sim (1/\ln 4 + 1)\ln x \approx 1.72135 \ln x$. Exact computation uncovers a subtle arithmetic correction:

| Period $k$ | Exact $N$ | $\mathbb{E}[\Delta_{\mathrm{tail}}]$ | $\mathbb{E}[\Delta_{\mathrm{tail}}]/\mathbb{E}[\ln u]$ | $\mathbb{E}[L_{\mathrm{Engel}}]/\mathbb{E}[\ln x]$ | $\max \Delta_{\mathrm{tail}}$ | Prime $M = \frac{3x+1}{2}$ ($N_p$) | Composite $M$ |
|---:|---:|---:|---:|---:|---:|---|---|
| `7` | `4,096` | `8.7239` | `1.00227` | `1.66323` | `19` | `9.3706` (`1.0803 ln u`, `1,244`) | `8.4418` (`0.9684 ln u`) |
| `8` | `16,384` | `9.9785` | `0.98891` | `1.65851` | `24` | `10.6292` (`1.0572 ln u`, `4,380`) | `9.7410` (`0.9641 ln u`) |
| `9` | `65,536` | `11.2634` | `0.98142` | `1.65735` | `29` | `12.0482` (`1.0524 ln u`, `15,566`) | `11.0190` (`0.9594 ln u`) |
| `10` | `262,144` | `12.5416` | `0.97502` | `1.65592` | `31` | **`13.4696` (`1.0493 ln u`, `56,166`)** | **`12.2885` (`0.9548 ln u`)** |

*Diagnostic Mechanism:* On **prime** denominators $M = (3x+1)/2$, $\gcd(p_n, M) = 1$ at every step, and the period increment is `+1.419` ($k=8\to 9$) and `+1.421` ($k=9\to 10$), matching $\ln 4 = 1.3863$ cleanly. On **composite** $M$, whenever a prime factor $p \mid M$ divides an intermediate numerator $p_n$, both numerator and denominator cancel permanently by $p$, shaving **`-1.18` terms** at $k = 10$ and pulling the blended slope from $1.721\ln x$ down to **`1.656 ln x`** (while $\Delta_{\mathrm{tail}}$ unequivocally grows as **$\Theta(\log x)$**, NOT $O(1)$!).

---

### 1.2 Exact 5-Term Pierce Collapse & Universal Two-Sided Pierce Stability (`[P]` + `[C]`)

**Theorem 2 (Exact 5-Term Pierce Identity for `3x+1` Upward Steps, `[P]`):**
*For **100%** of odd integers $x \equiv 3 \pmod 4$ with $x \ge 7$, the canonical Pierce expansion of $\frac{2x}{3x+1}$ has **exact constant length $L_{\mathrm{Pierce}} \equiv 5$**:*
$$\frac{2x}{3x+1} = \frac{1}{1} - \frac{1}{1\cdot 2} + \frac{1}{1\cdot 2\cdot 3} - \frac{1}{1\cdot 2\cdot 3\cdot \frac{3x-1}{4}} + \frac{1}{1\cdot 2\cdot 3\cdot \frac{3x-1}{4}\cdot \frac{3x+1}{2}} = \left[1,\; 2,\; 3,\; \frac{3x-1}{4},\; \frac{3x+1}{2}\right].$$
*The unique smaller `a = 1` case is $x = 3$, where $\frac{6}{10} = \frac{3}{5} = [1, 2, 5]$ ($L_{\mathrm{Pierce}} = 3$).*

*Proof.* For $x \ge 7$:
- $1/r_0 = \frac{3x+1}{2x} \in (1.5, 2) \implies p_1 = 1,\; r_1 = 1 - \frac{2x}{3x+1} = \frac{x+1}{3x+1}$.
- $1/r_1 = \frac{3x+1}{x+1} = 3 - \frac{2}{x+1} \in (2, 3) \implies p_2 = 2,\; r_2 = 1 - \frac{2x+2}{3x+1} = \frac{x-1}{3x+1}$.
- $1/r_2 = \frac{3x+1}{x-1} = 3 + \frac{4}{x-1} \in (3, 4)$ (since $x \ge 7 > 5$) $\implies p_3 = 3,\; r_3 = 1 - \frac{3x-3}{3x+1} = \frac{4}{3x+1}$.
- Since $x \equiv 3 \pmod 4$, $M := \frac{3x+1}{2}$ is **odd**, so $r_3 = \frac{2}{M}$. Then $p_4 = \lfloor M/2 \rfloor = \frac{M-1}{2} = \frac{3x-1}{4}$ (which satisfies $p_4 \ge 5 > p_3 = 3$), leaving $r_4 = 1 - \frac{M-1}{M} = \frac{1}{M}$.
- Finally $p_5 = M = \frac{3x+1}{2}$ (with $p_5 - p_4 = \frac{3x+3}{4} \ge 6 \ge 2$) and $r_5 = 0$. $\square$

**Verified (`p1_engel_pierce.c`, `[C]`):** `0` exceptions and `0` reconstruction errors across all **`50,000`** `a = 1` odd steps with $3 \le x < 200{,}000$.

**Surprising Refutation & General Theorem — Why Pierce *Never* Blows Up on Fixed-$a$ Collatz Branches:**
Naively, one might expect Pierce to swap roles with Engel and blow up as $\Theta(\log x)$ on `3x+1` downward `a >= 2` or `3x-1` upward `a = 1` steps. **That conjecture is FALSE — and the true law is far stronger!**

**Theorem 3 (Universal Two-Sided Pierce Stability vs. One-Sided Engel Instability, `[P]`):**
*Let $\alpha/\beta \in (0, 1)$ be any fixed rational with canonical Pierce expansion $[p_1, \dots, p_m]$ ($P_k := \prod_{j=1}^k p_j$) and finite Engel expansion $[e_1, \dots, e_n]$ ($E_k := \prod_{j=1}^k e_j$). Fix $\gamma \in \mathbb{Z}_{>0}$, $\sigma \in \{+1, -1\}$, and let $r(q) := \frac{\alpha}{\beta} + \sigma \frac{\gamma}{q}$. Then for all sufficiently large $q$:*
1. *(Two-Sided Pierce Collapse):* *For **BOTH** signs $\sigma \in \{+1, -1\}$,*
   $$L_{\mathrm{Pierce}}(r(q)) \le \begin{cases} m + P_m \gamma & \text{if } (-1)^{m-1}\sigma = -1 \quad (\text{Case A: direct collapse}), \\ m + 1 + (p_m - 1) P_m \gamma & \text{if } (-1)^{m-1}\sigma = +1 \quad (\text{Case B: 1-step sign flip}) \end{cases} = O_{\alpha,\beta,\gamma}(1).$$
2. *(One-Sided Engel Dichotomy):* *If $\sigma = +1$ (approach from above), $r_n = E_n \gamma / q$ and **$L_{\mathrm{Engel}}(r(q)) \le n + E_n \gamma = O_{\alpha,\beta,\gamma}(1)$**. If $\sigma = -1$ (approach from below), $r_{n-1} = \frac{1}{e_n} - E_{n-1}\gamma/q < \frac{1}{e_n}$ forces the ceiling to jump $e_n \to e_n + 1$, trapping Engel into a **pure-$(e_n + 1)$ geometric tower** $r_{n+j} = \frac{1}{e_n} - (e_n+1)^{j+1} E_{n-1}\gamma/q$ and forcing*
   $$L_{\mathrm{Engel}}(r(q)) \ge \lfloor \log_{e_n + 1}(q / (e_n(e_n+1) E_{n-1}\gamma)) \rfloor + n = \Omega(\log q).$$

*Proof.*
(1) Since $r_{k-1}(\alpha/\beta)$ is never a unit fraction $1/t$ for $k < m$, for large $q$ the first $m - 1$ Pierce floors agree with $p_1, \dots, p_{m-1}$, yielding $r_{m-1} = \frac{1}{p_m} + (-1)^{m-1}\sigma P_{m-1}\gamma/q$ (because $\frac{dr_k}{dr_{k-1}} = -p_k$ flips sign at every step).
- In **Case A** ($(-1)^{m-1}\sigma = -1$), $r_{m-1} < 1/p_m \implies \lfloor 1/r_{m-1} \rfloor = p_m$, giving $r_m = 1 - p_m r_{m-1} = P_m \gamma / q$. Because the numerator is bounded by the constant $P_m \gamma$, Pierce terminates in at most $P_m \gamma$ more steps.
- In **Case B** ($(-1)^{m-1}\sigma = +1$), $r_{m-1} > 1/p_m$ drops the floor by $1$ to $p_m - 1$ (valid since $p_m \ge p_{m-1} + 2$ for $m \ge 2$ and $p_1 \ge 2$ for $m = 1$). Then $r_m = 1 - (p_m - 1)r_{m-1} = \frac{1}{p_m} - (p_m - 1)P_{m-1}\gamma/q$ **flips sign to Case A**! For large $q$, $p_{m+1} = p_m$ and $r_{m+1} = (p_m - 1)P_m \gamma / q$, again a constant numerator!
(2) In Engel, $\frac{dr_k}{dr_{k-1}} = +e_k > 0$ never flips sign. For $\sigma = +1$, $r_n = E_n \gamma / q$ collapses in $\le E_n\gamma$ steps. For $\sigma = -1$, $r_{n-1} < 1/e_n$ gives $e_n(r) = e_n + 1$, and $(e_n+1)(\frac{1}{e_n} - \delta) - 1 = \frac{1}{e_n} - (e_n+1)\delta$ remains below $1/e_n$, repeating until $(e_n+1)^{j+1} E_{n-1}\gamma / q \ge \frac{1}{e_n(e_n+1)}$. $\square$

---

### 1.3 Interleaved Jacobsthal Stabilization (`3x+1`, `a >= 2`) & Exact Sign-Conjugacy Mirror (`3x-1`, `3x+5`, `5x+1`)

**Theorem 4 (Interleaved Jacobsthal Stabilization Law on `3x+1` Downward Steps, `[P]`):**
*Let $a \ge 2$ and let $x > 1$ be odd with $a(x) = a$ and $T(x) = \frac{3x+1}{2^a} \ge 3$. Write $r = \frac{3x+1}{2^a x}$.*
1. *(Engel — Odd-Index Jacobsthal Threshold):* *Let $m = \lfloor (a+1)/2 \rfloor$, $e_1 = \frac{2^a + 2}{3}$ ($a$ even) or $\frac{2^a + 1}{3}$ ($a$ odd), $e_2 = 2^{a-1}$ ($a$ even) or $2^a$ ($a$ odd), and $c_a = \frac{2^{2m-1}+1}{3}$. Then the Engel expansion begins $[e_1, e_2]$ with remainder $r_2 = c_a / x$ **if and only if***
   $$x > X_{\mathrm{Engel}}(a) := J_{2m - 1} = \frac{4^{2m-1} - 1}{3} \qquad (J_1 = 1,\; J_3 = 21,\; J_3 = 21,\; J_5 = 341,\; J_5 = 341,\; \dots).$$
   *In particular, for **$a = 2$** ($c_2 = 1, X_{\mathrm{Engel}}(2) = 1$), $\frac{3x+1}{4x} = [2, 2, x]$ (**$L_{\mathrm{Engel}} \equiv 3$ for 100% of `a = 2`**); for **$a = 3, 4$** ($c_3 = c_4 = 3$, $x > 21$), $r_2 = 3/x \implies L_{\mathrm{Engel}} \in \{3, 4, 5\}$ by $x \bmod 3$ (exact asymptotic mean **`4`**).*
2. *(Pierce — Even-Index Jacobsthal Threshold):* *Let $m = \lfloor a/2 \rfloor$, $p_1 = J_m$ ($a$ even) or $2 J_m$ ($a$ odd), and $p_2 = 2^a$ ($a$ even) or $2^{a-1}$ ($a$ odd). Then the Pierce expansion begins $[p_1, p_2]$ with remainder $r_2 = J_m / x$ **if and only if***
   $$x > X_{\mathrm{Pierce}}(a) := J_{2m} = \frac{4^{2m} - 1}{3} \qquad (J_2 = 5,\; J_2 = 5,\; J_4 = 85,\; J_4 = 85,\; J_6 = 1365,\; \dots).$$
   *In particular, for **$a = 2$** ($\frac{3x+1}{4x} = [1, 4, x]$) and **$a = 3$** ($\frac{3x+1}{8x} = [2, 4, x]$), **$L_{\mathrm{Pierce}} \equiv 3$ for 100% of all steps** ($x \ge 9, 13$); for **$a = 4, 5$** ($r_2 = 5/x$, $x > 85$), $L_{\mathrm{Pierce}} \in \{3, 4, 5, 6\}$ with exact asymptotic mean **`22/5 = 4.4`**!*

*Proof.*
(1) For even $a = 2m$: $e_1 = (2^a+2)/3$, $r_1 = \frac{2x + e_1}{2^a x}$, $1/r_1 = 2^{a-1} - \frac{2^{a-1}e_1}{2x+e_1}$, so $e_2 = 2^{a-1} \iff 2x + e_1 > 2^{a-1}e_1 \iff x > \frac{(2^{2m-1}-1)(2^{2m-1}+1)}{3} = J_{2m-1}$, giving $r_2 = (e_1/2)/x = c_a/x$. For odd $a = 2m-1$: $e_1 = (2^a+1)/3 = c_a$, $r_1 = \frac{x+e_1}{2^a x}$, $e_2 = 2^a \iff x > (2^{2m-1}-1)\frac{2^{2m-1}+1}{3} = J_{2m-1}$, giving $r_2 = c_a/x$.
(2) For even $a = 2m$: $p_1 = J_m$, $r_1 = \frac{x - J_m}{2^a x}$, $1/r_1 = 2^a + \frac{2^a J_m}{x - J_m}$, so $p_2 = 2^a \iff x - J_m > 2^a J_m \iff x > (4^m+1)\frac{4^m-1}{3} = J_{2m}$, giving $r_2 = J_m/x$. For odd $a = 2m+1$: $p_1 = 2 J_m$, $r_1 = \frac{x - J_m}{2^{a-1}x}$, yielding the identical threshold $x > (4^m+1)J_m = J_{2m}$ and $r_2 = J_m/x$. $\square$

**Verified (`p3_rigidity_and_constants.py`, `[C]`):** Sharp threshold boundary checked on BOTH the smallest valid $x > X(a)$ and largest valid $x \le X(a)$ across **all $a = 2, 3, \dots, 30$** (up to $X_{\mathrm{Engel}}(30) = 9.608 \times 10^{16}$ and $X_{\mathrm{Pierce}}(30) = 3.843 \times 10^{17}$): **`0` Engel errors, `0` Pierce errors**! Notice that both Engel and Pierce stabilize **quadratically** ($\Theta(4^a)$), strictly faster than C272's **cubic** ($\Theta(8^a)$) greedy Egyptian threshold.

**Theorem 5 (Exact `3x-1` Sign-Conjugacy Mirror & `5x+1` Exact Laws, `[P]` + `[C]`):**
1. **`3x-1`, Upward `a = 1` ($x \equiv 1 \pmod 4$, $x \ge 5$):**
   $$\frac{2x}{3x-1} = \left[2,\; 3,\; \frac{3x+1}{4},\; \frac{3x-1}{2}\right]_{\mathrm{Engel}} \;\; (L_{\mathrm{Engel}} \equiv 4), \qquad \frac{2x}{3x-1} = \left[1,\; 3,\; \frac{3x-1}{2}\right]_{\mathrm{Pierce}} \;\; (L_{\mathrm{Pierce}} \equiv 3).$$
   *(`0/49,999` errors for $x < 200\text{k}$.)*
2. **`3x-1`, Downward `a >= 2`:** Since $\frac{3}{2^a}$ has 2-term Engel expansion $[e_1, 2^{2m-1}]$ for BOTH $a = 2m-1$ ($a \ge 3$) and $a = 2m$ ($a \ge 2$), $\frac{3x-1}{2^a x} = \frac{3}{2^a} - \frac{1}{2^a x}$ triggers a **pure-$(2^{2m-1}+1)$ Engel tower** (`3`-tower for `a=2`, `9`-tower for `a=3,4`, `33`-tower for `a=5,6`, `129`-tower for `a=7,8`) of length $\Theta(\log x)$. Specifically on `a = 2`, $r_{k+1} = \frac{x - 3^k}{2x}$, giving a **pure-`3` tower $[2, 3, \dots, 3]$ iff $x = 3^k$** (`0/25,000` errors)! Meanwhile Pierce stays $O_a(1)$ (`a = 2, 3`: $3 + L_{\mathrm{Pierce}}(3/x) \in \{4,5,6\}$, exact asymptotic mean **`5`**).
3. **`5x+1` Exact Laws:** Upward `a = 1` ($2/5 = [3, 5]$) and `a = 2` ($4/5 = [2, 2, 5]$) both trigger pure-`6` Engel towers ($\Theta(\log x)$) while Pierce collapses to $O(1)$ (`mean = 6.25` and `5.50`). Downward `a = 3` and `a = 4` ($x > 3$) collapse Engel identically to **$L_{\mathrm{Engel}} \equiv 3$**: $\frac{5x+1}{8x} = [2, 4, x]$ and $\frac{5x+1}{16x} = [4, 4, x]$ (`0` errors `< 50k`), while Pierce collapses to exact means `6.00` (`a=3`) and `4.00` (`a=4,5,6`).

### 1.4 Full 4-Map Certified Verification Table (`p1_engel_pierce.c`, `100,000` Odd Integers `3 <= x < 200,001`, `[C]`)

| Map | $a$ | Count $N$ | Engel `[min, mean, max]` | Pierce `[min, mean, max]` | Exact Mechanism |
|---|---:|---:|---|---|---|
| **`3x+1`** | `1` | `50,000` | `[2, 18.3339, 35]` | **`[3, 5.0000, 5]`** | Engel `4`-tower $\Theta(\log x)$ vs. Pierce exact `5` ($x \ge 7$) |
| **`3x+1`** | `2` | `24,999` | **`[3, 3.0000, 3]`** | **`[3, 3.0000, 3]`** | Both exact `3`: `[2,2,x]` & `[1,4,x]` |
| **`3x+1`** | `3` | `12,500` | `[3, 3.9999, 5]` | **`[3, 3.0000, 3]`** | Engel $2 + L(3/x)$ (mean `4`); Pierce exact `[2,4,x]` |
| **`3x+1`** | `4` | `6,250` | `[1, 3.9995, 5]` | `[1, 4.3992, 6]` | Engel mean `4`; Pierce $2 + L(5/x)$ (mean `22/5`) |
| **`3x-1`** | `1` | `49,999` | **`[4, 4.0000, 4]`** | **`[3, 3.0000, 3]`** | **Sign-Conjugacy Swap:** exact Engel `4`, Pierce `3` |
| **`3x-1`** | `2` | `25,000` | **`[4, 20.1523, 37]`** | `[3, 4.9999, 6]` | Engel **`3`-tower** $\Theta(\log x)$ vs. Pierce $3 + L(3/x)$ (`5`) |
| **`3x-1`** | `3` / `4` | `12,500` / `6,250` | **`13.669` / `13.612`** | `5.000` / `7.733` | Engel paired **`9`-tower** $\Theta(\log x)$ (`a=5,6`: `33`-tower `10.47`) |
| **`3x+5`** | `1` | `50,000` | `[2, 17.5173, 34]` | `[2, 5.9807, 10]` | Engel `4`-tower $\Theta(\log x)$ vs. Pierce $3 + L(10/M)$ |
| **`3x+5`** | `2` | `24,999` | `[3, 4.6001, 7]` | `[3, 4.4000, 6]` | Residual `5/x`: Engel mean `23/5`, Pierce mean `22/5` |
| **`5x+1`** | `1` / `2` | `49,999` / `25,000` | **`16.832` / `16.200`** | `6.250` / `5.500` | Both upward branches Engel **`6`-tower** vs. Pierce $O(1)$ |
| **`5x+1`** | `3` / `4` | `12,500` / `6,250` | **`3.0000` / `2.9997`** | `6.000` / `4.000` | Exact Engel `[2,4,x]` and `[4,4,x]` ($x > 3$) |

---

## Pillar 2 — Exact Lüroth Series Expansions: Dyadic `2`-Tower, Mersenne Pure-Period Theorem, Period-1 Law, & $\Theta(\sqrt{x})$ Scaling

Unlike Engel and Pierce (where the numerator decreases strictly at every step), the Lüroth map $T_{\mathrm{Lür}}(p/q) = \frac{(d-1)(dp-q)}{q}$ multiplies remainders by $d - 1$, turning $\{1, \dots, q-1\}$ into a chaotic expanding dynamical system with **polynomial $\Theta(\sqrt{q})$** generic preperiods and periods — punctuated by exact algebraic collapses and infinite pure-period families!

### 2.1 Exact Lüroth Structural Theorems (`[P]` + `[C]`)

**Theorem 6 (Exact Lüroth Laws on `3x+1`, `3x-1`, `3x+5`, & `5x+1`, `[P]`):**
1. *(100% `3x+1` `a = 2` Termination):* *For every odd $x > 1$ with $a(x) = 2$, $r = \frac{3x+1}{4x}$ has terminating Lüroth expansion $[2, 2, x]$ ($L = 3, \pi_{\mathrm{Lür}} = 0$). (Because $d_1 = d_2 = 2 \implies d_k - 1 = 1$, Lüroth coincides identically with Engel.)*
2. *(Exact `3x+1` `a = 1` Dyadic `2`-Tower):* *For every odd $x \equiv 3 \pmod 4$ with $x \ge 11$, setting $q = \frac{3x+1}{2}$, the Lüroth orbit of $x/q$ starts with $d_0 = 2 \to \frac{x-1}{2q}$, $d_1 = 4 \to \frac{q-8}{q}$, followed by exactly $m = \lfloor \log_2(q - 1) \rfloor - 3$ consecutive digits $d = 2$ obeying $y_{2+j} = 1 - \frac{8\cdot 2^j}{q}$ (`0/12,498` errors for $11 \le x < 50\text{k}$).*
3. *(Mersenne Pure-Period Theorem):* *For **every Mersenne number $x = 2^k - 1$ ($k \ge 4$)**, the `3x+1` `a = 1` step ratio $r = \frac{2^k - 1}{3\cdot 2^{k-1} - 1}$ is **exact purely periodic ($\mu_{\mathrm{Lür}} = 0$)** with exact period **$\pi_{\mathrm{Lür}} = k - 2$** and repeating cycle $[\overline{2,\; 4,\; \underbrace{2,\dots,2}_{k-4}}]$.*
4. *(`3x-1` `a = 2` Pure-Period Family):* *For **every $x = 3\cdot 2^k - 1$ ($k \ge 3$)**, the `3x-1` `a = 2` step ratio $r = \frac{9\cdot 2^{k-2} - 1}{3\cdot 2^k - 1}$ is **exact purely periodic ($\mu_{\mathrm{Lür}} = 0$)** with exact period **$\pi_{\mathrm{Lür}} = k$** and repeating cycle $[\overline{2,\; 3,\; \underbrace{2,\dots,2}_{k-2}}]$.*
5. *(Period-1 Divisibility & Universal Zero Pure-Fixed-Point Theorem):* *The fixed points of $T_{\mathrm{Lür}}$ in $(0, 1)$ are precisely $y_d = \frac{d-1}{d^2 - d - 1}$ ($d \ge 3$, always in lowest terms). Hence $\pi_{\mathrm{Lür}}(p/q) = 1 \implies (d^2 - d - 1) \mid q$ for some $d \ge 3$. Moreover, **ZERO** odd step ratios across **all $\mathbb{N}_{\mathrm{odd}}$** on `3x+1`, `3x-1`, `3x+5`, or `5x+1` are pure Lüroth fixed points ($\mu_{\mathrm{Lür}} = 0, \pi_{\mathrm{Lür}} = 1$).*

*Proof.*
(1)–(2) Direct algebra: $y_2 = 3(4\cdot \frac{x-1}{2q} - 1) = \frac{q - 8}{q}$. While $8\cdot 2^j < q/2$ (i.e., $16\cdot 2^j < q$), $y_{2+j} > 1/2 \implies d = 2 \implies y_{2+j+1} = 2y_{2+j} - 1 = 1 - \frac{8\cdot 2^{j+1}}{q}$.
(3) For $x = 2^k - 1$, $q = 3\cdot 2^{k-1} - 1$. At $j = k - 4$, $p_{k-2} = q - 8\cdot 2^{k-4} = 3\cdot 2^{k-1} - 1 - 2^{k-1} = 2^k - 1 = p_0$!
(4) For $x = 3\cdot 2^k - 1$, $p_0 = 9\cdot 2^{k-2} - 1$: $d_0 = 2 \to p_1 = 3\cdot 2^{k-1} - 1$; $d_1 = 3 \to p_2 = q - 3$; then $d = 2$ doubles the deficit until $p_k = q - 3\cdot 2^{k-2} = 9\cdot 2^{k-2} - 1 = p_0$!
(5) Solving $(d-1)(dy - 1) = y$ gives $y = \frac{d-1}{d^2-d-1}$ with $\gcd(d-1, d^2-d-1) = 1$ since $d^2-d-1 = d(d-1)-1$. For $d \ge 3$, $y_d \le 2/5$ strictly decreases ($2/5, 3/11, 4/19, \dots$). All upward ratios on `3x+1, 3x-1, 3x+5` and `5x+1 (a=2)` exceed $2/5$, and `5x+1 (a=1)` lies in $[3/8, 2/5)$ for $x \ge 3$ (disjoint from $\{y_d\}$; at $x=1$, $r=1/3 \notin \{y_d\}$). For any downward step $y/x = \frac{d-1}{d^2-d-1}$ (with $g = \gcd(x, y) \in \{1, 5\}$), $y = g(d-1)$ and $x = g(d^2-d-1)$ must both be odd, forcing $d$ even (so $d - 1 \ge 3$ is odd); substituting into $qx + c = 2^a y$ yields $(d-1) \mid (q - c) \in \{\pm 2, 4\}$, impossible for any odd $d - 1 \ge 3$. $\square$

**Exact Divisibility Boosts in Termination Rates (`[P]`+`[C]`):**
Because $T_{\mathrm{Lür}}$ produces small constant numerators at step 2 on several downward branches, exact divisibility spikes termination rates far above the `~4.5%` pseudorandom baseline:
- `3x+1`, `a = 2`: $y_2 = 1/x \implies$ **`100.0%`** termination (`6,249/6,249`, $L = 3$).
- `3x+1`, `a = 3`: $y_2 = 9/x \implies$ $9 \mid x$ (`11.1%`) gives instant $L = 3$ termination; total **`15.6%`**.
- `3x+5`, `a = 2`: $y_2 = 5/x \implies$ $5 \mid x$ (`20.0%`) gives instant $L = 3$ termination; total **`23.9%`**.
- `5x+1`, `a = 3` & `a = 4`: $y_2 = 3/x$ (`a=3`) and $y_3 = 3/x$ (`a=4`) $\implies$ $3 \mid x$ (`33.3%`) gives instant termination; totals **`36.3%`** and **`36.5%`**!

### 2.2 Certified Lüroth Scaling & 4-Map Summary (`p2_luroth.c`, `p3_zero_barina_verify.c`, `[C]`)

**Dyadic Scaling on `3x+1` `a = 1` (`12,498` steps):**

| Window $[x_{\mathrm{lo}}, x_{\mathrm{hi}})$ | $N$ | Term (`%`) | Mean $\mu_{\mathrm{per}}$ | Mean $\pi_{\mathrm{per}}$ | $(\mu+\pi)/\sqrt{q}$ | $\pi/\mu$ |
|---|---:|---:|---:|---:|---:|---:|
| `[100, 200)` | `25` | `9 (36.0%)` | `8.12` | `8.56` | `0.7837` | `1.054` |
| `[800, 1600)` | `200` | `17 (8.5%)` | `28.05` | `21.11` | `0.8219` | `0.753` |
| `[6400, 12800)` | `1,600` | `80 (5.0%)` | `72.06` | `53.82` | `0.7451` | `0.747` |
| `[25600, 51200)` | `6,400` | `223 (3.5%)` | **`126.76`** | **`100.49`** | **`0.6727`** | **`0.793`** |

*Summary across all 4 maps (`3 <= x < 50,000`):* `0` pure fixed points across all 4 maps; `100%` of all `260` period-1 occurrences (`< 30k`) satisfy $(d^2 - d - 1) \mid q$ (`0` errors); Mersenne (`k = 4..60`) and `3*2^k - 1` (`k = 3..60`) pure-period formulas hold with `0` errors. Across non-terminating branches, $\mu_{\mathrm{Lür}}$ and $\pi_{\mathrm{Lür}}$ both scale as **$\Theta(\sqrt{x})$** (`max mu = 1,090`, `max pi = 1,338` `< 50k`), confirming Lüroth as the **Polynomial Tier 4**!

---

## Pillar 3 — Bounded-$L_{\mathrm{Engel}}$ vs. Sharp $B = 4 \to 5$ $L_{\mathrm{Pierce}}$ Rigidity, Unified Four-Tier Comparison, & $\log_2 3 - 1$ Expansions

### 3.1 Unconditional Pure-Bounded-Length Orbit & Cycle Rigidity (`[P]` + `[C]` + `[R]`)

**Theorem 7 (Bounded-$L_{\mathrm{Engel}}$ Unconditional Divergence & Cycle Kill on `3x+1`, `[P]` + `[C]` + `[R: Barina 2025]`):**
*Fix any integer $B \ge 1$, and consider any odd `3x+1` trajectory $\{x_t\}_{t \ge 0}$ satisfying $L_{\mathrm{Engel}}(r(x_t)) \le B$ for every step $t \ge 0$.*
1. *(Universal All-$B$ Divergence Kill — Zero Barina):* **ZERO divergent `3x+1` orbits exist for ANY $B \ge 1$.** *More strongly, once $x_t > J_{B-1} + 2$, Theorem 1(5) strictly forbids $a(x_t) = 1$, forcing $a(x_t) \ge 2$ and strict descent $x_{t+1} < x_t$ until $x_t \le J_{B-1} + 2$; thereafter the orbit remains trapped in $[1, 2^{2B-3} + 3]$ forever.*
2. *(Sharp Cycle Bound):* *Every nontrivial `3x+1` cycle with $L_{\mathrm{Engel}} \le B$ everywhere has an upward minimum $x_{\min} < T(x_{\min})$, hence*
   $$x_{\min} \le J_{B-1} + 2 = \frac{4^{B-1} + 5}{3}, \qquad x_{\max} \le \frac{3(J_{B-1}+2)+1}{2} = 2^{2B-3} + 3.$$
3. *(Zero-Barina Elementary Kill for $B \le 13$):* *Direct verification (`p3_zero_barina_verify.c`) confirms that 100% of all `2,796,203` odd integers $3 \le x \le J_{12} + 2 = 5{,}592{,}407$ converge to `1` (max peak `439,600,764,977`), unconditionally ruling out all nontrivial `3x+1` cycles with $L_{\mathrm{Engel}} \le 13$ with zero external inputs.*
4. *(Barina-Extended Kill for $B \le 37$):* *Since $J_{36} + 2 = \frac{4^{36} + 5}{3} \approx 1.5741 \times 10^{21} < 2^{71} \approx 2.3612 \times 10^{21}$ (`[R: Barina 2025]`), **ZERO nontrivial `3x+1` cycles exist with $L_{\mathrm{Engel}}(r(x_t)) \le 37$ everywhere**!*

**Theorem 8 (Razor-Sharp $B = 4 \to 5$ Phase Transition for Bounded $L_{\mathrm{Pierce}}$ on `3x+1`, `[P]` + `[C]`):**
1. *($B \le 4$ — 3-Line Elementary Kill, Zero Barina):* *By Theorem 2, $x = 3$ is the **unique** `a = 1` odd integer with $L_{\mathrm{Pierce}}(2x/(3x+1)) \le 4$ (every $x \ge 7$ has $L_{\mathrm{Pierce}} = 5$). Since $3 \to 5 \to 1$, **ZERO nontrivial `3x+1` cycles and ZERO divergent orbits** satisfy $L_{\mathrm{Pierce}}(r(x_t)) \le 4$ everywhere. (Gate-0: `3x-1 {5, 7}` has pure $L_{\mathrm{Pierce}} \equiv 3 \le 4$, and `18/404` real cycles live in $L_{\mathrm{Pierce}} \le 4$.)*
2. *($B = 5$ — Complete Survival on the `{1, 2, 3}` Shift):* *By Theorems 2 and 4(2), **100%** of `a = 1` steps have $L_{\mathrm{Pierce}} \in \{3, 5\}$, and **100%** of `a = 2, 3` steps have $L_{\mathrm{Pierce}} \equiv 3$. Hence **every `{1, 2, 3}` trajectory of arbitrary length or height** — including arbitrarily long ascending chains $x_0 = 2^m - 1$ (verified on the 29-step climb from $2^{30}-1$: `max L_Pierce = 5` vs. `L_Engel in [27, 63]`) and every hypothetical `{1, 2, 3}` cycle of `3x+1` — satisfies $L_{\mathrm{Pierce}}(r(x_t)) \le 5$ at every single step!*

### 3.2 Unified Four-Tier Series Comparison Across All Four Maps (`p3_rigidity_and_constants.py`, `3 <= x < 20,000`, `[P]`+`[C]`)

| Map & Branch | Tier 1: **Pierce** (`mean` / asymp.) | Tier 2: **Egyptian `C272`** (`mean` / asymp.) | Tier 3: **Engel** (`mean` / asymp.) | Tier 4: **Lüroth** (`term%`, $\mu+\pi$ / asymp.) |
|---|---|---|---|---|
| **`3x+1` `a=1`** | **`5.000`** ($O(1)$, exact `5`) | `7.555` ($\Theta(\log\log x)$) | **`14.713`** ($\Theta(\log x)$, `4`-tower) | `5.9%`, **`122.0`** ($\Theta(\sqrt{x})$) |
| **`3x+1` `a=2`** | **`3.000`** ($O(1)$, `[1,4,x]`) | **`3.000`** ($O(1)$, `[2,4,4x]`) | **`3.000`** ($O(1)$, `[2,2,x]`) | **`100.0%`**, `L=3` ($O(1)$, `[2,2,x]`) |
| **`3x+1` `a=3`** | **`3.000`** ($O(1)$, `[2,4,x]`) | **`3.000`** ($O(1)$, $L=3$) | `3.999` ($O(1)$, mean `4`) | `17.0%`, `90.5` ($\Theta(\sqrt{x})$, `9\|x` term) |
| **`3x-1` `a=1`** | **`3.000`** ($O(1)$, exact `3`) | **`3.000`** ($O(1)$, exact `3`) | **`4.000`** ($O(1)$, exact `4`) | `6.4%`, `119.7` ($\Theta(\sqrt{x})$) |
| **`3x-1` `a=2`** | `4.999` ($O(1)$, mean `5`) | `6.807` ($\Theta(\log\log x)$) | **`16.145`** ($\Theta(\log x)$, `3`-tower) | `8.2%`, `84.8` ($\Theta(\sqrt{x})$) |
| **`3x-1` `a=3`** | `4.997` ($O(1)$, mean `5`) | `5.900` ($\Theta(\log\log x)$) | **`10.666`** ($\Theta(\log x)$, `9`-tower) | `9.3%`, `86.9` ($\Theta(\sqrt{x})$) |
| **`3x+5` `a=1`** | `5.977` ($O(1)$) | `7.338` ($\Theta(\log\log x)$) | **`13.814`** ($\Theta(\log x)$, `4`-tower) | `6.7%`, `118.4` ($\Theta(\sqrt{x})$) |
| **`3x+5` `a=2`** | `4.400` ($O(1)$, `22/5`) | `3.933` ($O(1)$, mod-5) | `4.601` ($O(1)$, `23/5`) | `24.8%`, `93.3` ($\Theta(\sqrt{x})$, `5\|x` term) |
| **`5x+1` `a=1`** | `6.248` ($O(1)$, `25/4`) | `6.939` ($\Theta(\log\log x)$) | **`13.287`** ($\Theta(\log x)$, `6`-tower) | `5.4%`, `138.7` ($\Theta(\sqrt{x})$) |
| **`5x+1` `a=2`** | `5.498` ($O(1)$, `11/2`) | `6.933` ($\Theta(\log\log x)$) | **`12.895`** ($\Theta(\log x)$, `6`-tower) | `6.0%`, `100.5` ($\Theta(\sqrt{x})$) |
| **`5x+1` `a=3`** | `5.998` ($O(1)$, `6`) | **`3.000`** ($O(1)$) | **`3.000`** ($O(1)$, `[2,4,x]`) | `37.4%`, `103.1` ($\Theta(\sqrt{x})$, `3\|x` term) |

### 3.3 Interval-Certified Series Expansions of $\alpha = \log_2 3 - 1$ vs. Collatz Convergent Cycles (`[C]`)

Using 450-digit exact interval arithmetic (`p3_rigidity_and_constants.py`, cross-certified against exact $2^{p+q}$ vs. $3^q$ inequalities):
- **Continued Fraction (benchmark):** $[0; 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55, \dots]$, with optimal Collatz convergent denominators $K \in \{1, 2, 5, 12, 41, 53, 306, 665, \dots\}$ ($p_n/q_n = 1/1, 1/2, 3/5, 7/12, 24/41, 31/53, \dots$).
- **Pierce($\log_2 3 - 1$):** $[1, 2, 5, 6, 10, 44, 99, 123, 545, 663, 1370, 1611, 2666, 2901, 4631, \dots]$.
  - Partial sums: **`1/1`, `1/2`, `3/5`, `7/12`**, `117/200`, `15443/26400`, ...
  - **Notable Alignment:** Because Pierce alternates upper/lower brackets just like CF, its **first FOUR partial sums match the first four Collatz CF convergents identically** (`1/1` = trivial `3x+1`, `1/2` = `3x-1 {5,7}`, `3/5` = `3x+13` $K=5$, `7/12` = Pythagorean comma $K=12$)! At step 5, Pierce's divisibility requirement ($q_{k-1} \mid q_k$) forces factorial denominator blowup (`200` vs. CF's `41`), terminating the alignment.
- **Engel($\log_2 3 - 1$):** $[2, 6, 52, 61, 80, 99, 107, 159, 449, 992, 7221, 24976, 85149, \dots]$.
  - Partial sums: **`1/2`, `7/12`**, `365/624`, `3711/6344`, ... (captures only the first two *lower* CF convergents before $e_3 = 52$ overshoots $24/41$ and $31/53$).
- **Lüroth($\log_2 3 - 1$):** $[2, 6, 11, 2, 2, 100, 6, 2, 4, 2, 3, 3, 2, 2, 3, 2, 2, 2, 2, 2, \dots]$ (typical $1/(d(d-1))$ Gauss–Kuzmin-like distribution).
- **Greedy Egyptian($\log_2 3 - 1$):** $[2, 12, 614, 1988496, 14207531351349, 5.51 \times 10^{26}, 3.93 \times 10^{53}, 5.05 \times 10^{107}, \dots]$ (double-exponential denominator explosion).

---

## Pillar 4 — Complete Canonical `404`-Cycle (`5,943` Edges) + `5x+1` Series Atlas & Honest Global Barrier

Generated from scratch (`p4_404_atlas.c`) and verified against the canonical catalog: **`404`** primitive nontrivial positive $3x \pm d$ cycles (`1 <= |d| <= 299`, odd $d$, $3 \nmid d$, $K \ge 2$, $x_{\min} \le 200{,}000$), totaling **`5,943`** edges ($\max x = 2{,}277{,}097$), plus the **`3`** known `5x+1` cycles (`8` edges).

### 4.1 Stratified `5,943`-Edge Atlas (`[C]`)

| Stratum | Edges $N$ | Engel `mean (max)` | Pierce `mean (max)` | Lüroth `term (%)` | Lüroth `mean mu / pi (per)` | Pure Per. ($\mu=0$) | Period-1 ($\pi=1$) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `d > 0`, up (`a = 1`) | `2,482` | **`7.958 (28)`** | `7.584 (17)` | `342 (13.8%)` | `34.74 / 28.32` | `149` | `43` |
| `d > 0`, up (`a >= 2`, $x < d$) | `276` | `6.130 (16)` | `4.391 (11)` | `90 (32.6%)` | `5.23 / 5.90` | `34` | `8` |
| `d > 0`, down (`a >= 2`) | `2,044` | **`7.195 (17)`** | `6.283 (16)` | `311 (15.2%)` | `28.71 / 25.27` | `112` | `38` |
| `d < 0`, up (`a = 1`) | `703` | **`8.331 (16)`** | `7.410 (13)` | `71 (10.1%)` | `60.70 / 53.67` | `20` | `2` |
| `d < 0`, down (`a >= 2`) | `438` | **`11.712 (24)`** | `9.128 (18)` | `29 (6.6%)` | `69.03 / 53.76` | `5` | `3` |
| **ALL `404` CYCLES** | **`5,943`** | **`7.932 (28)`** | **`7.081 (18)`** | **`843 (14.2%)`** | **`37.58 / 31.65`** | **`320`** | **`94`** |

**Key Findings & Surprising Refinement (`[C]`):**
1. **Exact Engel Sign-Conjugacy Swap Confirmed Across Real Cycles:** For $d > 0$, upward `a = 1` edges exceed downward `a >= 2` edges (`7.958` vs. `7.195`, max `28` vs. `17`); for $d < 0$, downward `a >= 2` edges surge by **`+3.381`** above upward `a = 1` (`11.712` vs. `8.331`, max `24` vs. `16`)! Meanwhile Pierce lengths on general $|d| \le 299$ reflect the residual numerator $4|d|$ (or $3|d|$), scaling only as $\sim \ln |d|$ (independent of $x$!) rather than $\ln x$.
2. **Exact Control Cycle Audit (Correcting Naive `<= 5` Assumption):**
   - `3x-1` `{5, 7}` ($K = 2$): both edges have `E = 4, P = 3, L_Lür = 4/0` (**pure $L_{\mathrm{Engel}} \le 4$, pure $L_{\mathrm{Pierce}} \le 3$, AND 100% pure terminating Lüroth**!).
   - `3x-1` `{17, 25, 37, 55, 41, 61, 91}` ($K = 7$): all five `a = 1` edges lock to `E = 4, P = 3`, while the two downward edges `55->41` (`E=6, P=5`) and `91->17` (`E=6, P=3`) lift `max_Engel` to **`6`** (refuting naive $\le 5$!) with `max_Pierce = 5`.
   - `3x+5` `K = 3`: `{19, 31, 49}` has `max_Engel = 5, max_Pierce = 7`, **100% pure terminating Lüroth**; `{23, 37, 29}` has `max_Engel = 6, max_Pierce = 5`.
   - `3x+5` `K = 17` (`xmin = 187, 347`): upward `a = 1` edges climb to `E = 16, 17` while Pierce remains flat at `P <= 8, 7`.
   - `5x+1` cycles (`8` edges): `{1, 3}` is `E = 1, P = 1, L_Lür = 1/0` (pure `1` everywhere); `{13, 33, 83}` has `E = [3, 7, 5], P = [4, 7, 5]`; `{17, 43, 27}` has `E = [5, 3, 3], P = [4, 6, 5]`.
3. **Pure Bounded-Length Census (`404` cycles):**
   - Pure $L_{\mathrm{Engel}} \le B$ for $B = 1..9$: `4, 5, 10, 18, 24, 34, 51, 79, 111 / 404` (`34/404` live in $B \le 6$, including both `3x-1` cycles).
   - Pure $L_{\mathrm{Pierce}} \le B$ for $B = 1..9$: `4, 6, 10, 18, 41, 58, 91, 127, 168 / 404` (nearly `2x` more cycles survive $L_{\mathrm{Pierce}} \le 5$ than $L_{\mathrm{Engel}} \le 5$: `41` vs. `24`!).
   - Pure terminating Lüroth cycles: **`9 / 404`** (including `3x-1 {5, 7}` and `3x+5 {19, 31, 49}`), plus `5x+1 {1, 3}`.
4. **Rational Cycle Coordinates $\{x_{\min} / |d|\}$ (`404` cycles):**
   - Folded ratio $\min(x_{\min}, |d|)/\max(x_{\min}, |d|)$: `mean L_Engel = 4.948 (max 13)`, `mean L_Pierce = 4.683 (max 11)`.
   - Fractional part $\{x_{\min}/|d|\}$ (`402` non-integer cycles): `mean L_Engel = 4.517`, `mean L_Pierce = 4.353` — matching typical small-denominator rationals with $|d| \le 299$ (zero anomalous collapse).

---

## Pillar 5 — Honest Global Barrier & Synthesis (`[P]` + `[C]` + `[H]`)

| Territory / Observable | Verdict | Scope & Honest Global Barrier |
|---|---|---|
| **Engel step-ratio length $L_{\mathrm{Engel}}(r(x_t))$** | **Unconditional bounded-$B$ kill (`[P][C][R]`), local barrier (`[H]`)** | Proves exact Jacobsthal `4`-tower $\Theta(\log x)$, sharp $x_{\min} \le J_{B-1}+2$ cycle bound, **all-$B$ divergence kill**, zero-Barina cycle kill for $B \le 13$, Barina cycle kill for $B \le 37$, and exact `3x-1` Sign-Conjugacy Swap. **Barrier (`[H]`):** $L_{\mathrm{Engel}}(r(x_t))$ is a purely local function of $(x_t, a_t, d)$ with no global cycle conservation law; any hypothetical large `3x+1` cycle (or divergent orbit) simply lets $L_{\mathrm{Engel}}$ grow harmlessly as $\approx 1.66 \ln x_t$ on every upward step. |
| **Pierce step-ratio length $L_{\mathrm{Pierce}}(r(x_t))$** | **Universal $O(1)$ stability (`[P][C]`), sharp $B = 4 \to 5$ wall (`[H]`)** | Proves exact 5-term `3x+1` `a=1` identity, exact 3-term `a=2,3` identity, and Universal Two-Sided Pierce Stability ($O_{\alpha,\beta,\gamma}(1)$ from *both* sides, refuting naive $\Theta(\log x)$ blowup!). Kills $L_{\mathrm{Pierce}} \le 4$ in 3 lines, **but $L_{\mathrm{Pierce}} \le 5$ imposes zero obstruction on the entire `{1, 2, 3}` shift**. |
| **Lüroth $(\mu_{\mathrm{Lür}}, \pi_{\mathrm{Lür}})$** | **Exact algebraic subfamilies (`[P][C]`), polynomial noise (`[H]`)** | Proves 100% `a=2` termination, exact `a=1` dyadic `2`-tower, infinite Mersenne ($2^k-1$) & $3\cdot 2^k - 1$ pure-period families, and universal zero pure-fixed-point theorem. **Barrier (`[H]`):** beyond its logarithmic prefix, $T_{\mathrm{Lür}}$ acts as a pseudorandom map on $\mathbb{Z}/q\mathbb{Z}$ with $\Theta(\sqrt{q})$ birthday-paradox periods uncoupled from Collatz global orbit dynamics. |

**Bottom Line (`[H]`):** Continent 282 (`Test 309`) completes the full classical series-expansion program begun in Continent 272, establishing the exact **Four-Tier Asymptotic Hierarchy** ($O(1)$ Pierce $\prec$ $\Theta(\log\log x)$ Egyptian $\prec$ $\Theta(\log x)$ Engel $\prec$ $\Theta(\sqrt{x})$ Lüroth), proving **eight self-contained exact theorems** (`Theorems 1–8`), refuting naive Pierce blowup via Two-Sided Alternating Stability, and cleanly sealing local step-ratio series expansions as standalone global engines for `Collatz.Conjecture`.
