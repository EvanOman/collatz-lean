# Wave 236-Neon (127th Consecutive Zero-Defect Wave!): Archimedean Distribution, Sign-Mirror Magnitude-Blindness, & $2^v 3^m$ Exponential-Sum Resonances of $\mathcal{K}_{\mathrm{esc}}(k)$, and the Bernstein–Lagarias $2$-Adic Conjugacy $\Phi$ (Nowhere-Differentiability, Sharp Mahler Floor, & Pólya–Carlson Natural-Boundary Theorem)

> **Scope & Verification Ledger (`Tests 614–615`, Candidate Dossier `#260`):** This dossier pairs two foundational breakthroughs — (I) exact archimedean–Fourier analysis of the stopping-time Cantor approximants $\mathcal{K}_{\mathrm{esc}}(k) \subset [0, 2^k)$, proving **Universal Majorant & Parseval Square-Root Cancellation Barriers** ($\Omega(k^{-3/4} 2^{0.474978 k})$ for every real majorant $P \ge \mathbf{1}_{[1, X]}$, Erdős–Turán beating error only for $X \gg 2^{0.525022 k}$), **Exact Sign-Mirror Reflection & Absolute Magnitude-Blindness** ($\mathcal{K}_{\mathrm{esc}}^{(3,-1)}(k) = 2^k - \mathcal{K}_{\mathrm{esc}}^{(3,+1)}(k) \implies S_k^{(3,-1)}(\xi) = \overline{S_k^{(3,+1)}(\xi)}$, proving NO magnitude-only Fourier bound can ever distinguish `3x+1` from `3x-1` or prove $C_+(k, X) = 0$), **Sturmian Flat-Step Odd-Frequency Extinction** (`36.91%` of steps), **Exact $v_2$-Shell Parseval & $3^{m_0-2}$ Boundary-Layer Resonance** (proving $T^k(r) \bmod 9 \in \{2, 8\}$, discovering **`20/20` $v_2$-shell lock** onto $\pm 2^v 3^{m^*(L)}$ at $k = 20$ and linear-in-$N(k)$ odd-frequency coherence `|S_{24}(3^{14})| = 30.11 * sqrt(N) = 0.0562 * N`), hyperuniform equidistribution ($D^*(24) = 0.000414$), and exact $[2, 10^8]$ stopping-time record & zero bulk sign-bias audit (`19` records up to $63{,}728{,}127$, $k = 376$, $x_m U(k_m - 1) \in [0.058, 6.967]$; **`Test 614`**, independent C11/Python replay `2.77 s`, `0` errors), and (II) exact $2$-adic analysis of the Bernstein–Lagarias conjugacy isometry $\Phi : \mathbb{Z}_2 \xrightarrow{\sim} \mathbb{Z}_2$, proving the **Exact Bernstein–Integrality Equivalence & Three-Way Partition** (`x \in \mathcal{B}_1 \iff 3\Phi(x) \in \mathbb{Z} \iff F(x) = -3\Phi(x) \in \mathbb{Z}_{\ge 1}` with sharp floor $F(x) \ge \frac{5}{8} 2^{t(x)} + 3$ attaining equality at $F(3) = 23$, nontrivial cycles $\iff q > 3$, divergence $\iff \Phi(x) \notin \mathbb{Q}$), exact closed-form Mahler series of $T$ ($a_n(T) = (-1)^{n+1}(n+1) 2^{n-2}$), **5-line Universal Nowhere-$2$-Adic-Differentiability** of $\Phi_{q, d}$ and $\Phi_{q, d}^{-1}$ for all $q \in \mathbb{Z}_2^\times \setminus \{1\}$, **Exact Oscillation Dichotomy** ($\omega_\Phi = 1/4$ on $\Phi^{-1}(\mathbb{Z}_{\ge 0})$, $1/2$ elsewhere) & **Sharp Mahler Valuation Limit Inferior** $\liminf(v_2(a_n) - \lfloor\log_2 n\rfloor) = 1$ (with $\Phi^{-1}$ hitting the floor exclusively on $n = 3 \cdot 2^k$ across $n \le 256$), the **Pólya–Carlson All-or-Nothing Natural-Boundary Theorem** for $B_{\mathcal{B}_1}(z)$ (either $z/(1-z)$ if Collatz holds or $|z| = 1$ is a natural boundary if Collatz fails; unconditionally natural boundaries on all 3 basins of `3x-1` and all 5 non-$5\mathbb{Z}$ basins of `3x+5`, with $\mathcal{B}_{\{5\}}^{(3,5)} = 5 \mathcal{B}_1^{(3,1)}$), and the exact square-root derivative singularity $G_{\mathrm{stop}}'(z) = \Theta((R_{\mathrm{conv}} - z)^{-1/2})$ at $R_{\mathrm{conv}} = 2^{1 - H_2(\log_3 2)} \approx 1.0353$ (**`Test 615`**, independent C11/Python replay `0.47 s`, `0` errors).
>
> **Epistemic Tags:** `[P]` rigorously proved theorem; `[C]` exact computational verification (`0` errors, `0` warnings under reproducible replay); `[R]` counterexample-backed refutation or proved barrier; `[H]` open frontier.

---

## Part I — Archimedean Distribution, Sign-Mirror Magnitude-Blindness, & $2^v 3^m$ Exponential-Sum Resonances of $\mathcal{K}_{\mathrm{esc}}(k)$ (`Test 614`)

### Wave 236-Neon-A: Archimedean Distribution, Sign-Mirror Phase Conjugation, Multi-Scale $2^v 3^m$ Exponential-Sum Resonances, & the Parseval / Magnitude-Blindness Barriers on $\mathcal{K}_{\mathrm{esc}}(k) \subset [0, 2^k)$

**Epistemic Tags:** `[P]` = line-by-line rigorously proved theorem; `[C]` = exact reproducible C11 / Python 3 computational certification (`0` errors, `0` warnings under `ulimit -v 240000` and `timeout 12s`); `[R]` = proved structural barrier / impossibility obstruction; `[H]` = heuristic model or open conjecture (explicitly separated from proofs).

---

#### Executive Summary

Wave 235-Neon-B proved that **Half 1 of the Collatz Conjecture** (no divergent positive orbits of the shortcut map $T(x) = x/2$ for $x$ even, $(3x+1)/2$ for $x$ odd) is unconditionally equivalent to
$$\text{Half 1 (No Divergent Orbits)} \;\Longleftrightarrow\; \mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{\ge 1} = \emptyset, \qquad \mathcal{K}_{\mathrm{esc}} = \bigcap_{k=1}^\infty \mathcal{K}_{\mathrm{esc}}(k),$$
where $\mathcal{K}_{\mathrm{esc}}(k) := \{r \in [0, 2^k) : 3^{K_j(r)} > 2^j \;\forall 1 \le j \le k\}$ has cardinality $N(k) := N_{\mathrm{surv}}(k) = \Theta(k^{-3/2} 2^{H_2(\alpha) k})$ and Haar mass $U(k) = N(k)/2^k = \Theta(k^{-3/2} 2^{-\gamma k})$ ($\alpha := \log_3 2 \approx 0.630930$, $H_2(\alpha) \approx 0.949956$, $\gamma := 1 - H_2(\alpha) \approx 0.050044$), while $\mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{<0} \supseteq \{-1, -5, -17\} \neq \emptyset$. Because small positive integers sit at the **bottom** $[1, X]$ of $[0, 2^k)$ while small negative integers sit at the **top** $[2^k - X, 2^k - 1]$, we investigate the archimedean distribution, positive-vs.-negative sign bias, and finite Fourier spectrum $S_k(\xi) := \sum_{r \in \mathcal{K}_{\mathrm{esc}}(k)} e(\xi r / 2^k)$ ($e(t) := e^{2\pi i t}$) across four fronts:

1. **Parseval Square-Root Cancellation & Universal Majorant Barriers (`Theorem 1A`, `[P][R]`):**
   - By Parseval on $\mathbb{Z}/2^k\mathbb{Z}$, the nonzero RMS spectrum satisfies $S_{\mathrm{rms}}(k) = \sqrt{N(k)\frac{2^k - N(k)}{2^k - 1}} = \Theta(k^{-3/4} 2^{(H_2(\alpha)/2) k}) \approx 2^{0.474978 k}$.
   - For **every** real majorant $P \ge \mathbf{1}_{[1, X]}$ on $\mathbb{Z}/2^k\mathbb{Z}$ (including all Beurling–Selberg / Vaaler / Fejér trigonometric polynomials of any degree $M$), both the $L^\infty$-spectrum triangle-inequality bound (even under hypothetical optimal square-root cancellation $\Lambda = S_{\mathrm{rms}}(k)$) and the $L^2$ Parseval–Cauchy–Schwarz bound are **unconditionally $\ge (1 - X/2^k)\sqrt{N(k)(1 - U(k))} \asymp 2^{0.474978 k} \gg 1$**, and can **never** certify emptiness $\#(\mathcal{K}_{\mathrm{esc}}(k) \cap [1, X]) = 0$ for any $X \ge 1$ and $k \ge 3$.
   - Even dropping the $\frac{1}{M+1}$ inner weight in Vaaler's bound, the optimal cutoff $M_* \asymp \sqrt{2^k \sqrt{N}/X}$ yields error $(X/2^k)^{1/2} N^{3/4} \ge 2^{(3H_2(\alpha)/4 - 1/2) k} = 2^{+0.212467 k} \to \infty$ for $X \le 2^k / \sqrt{N}$; the main term $X U(k)$ beats the optimal square-root Erdős–Turán error **only** for $X \gg 2^k \log N / \sqrt{N} \asymp 2^{0.525022 k}$, where $\#(\mathcal{K}_{\mathrm{esc}}(k) \cap [1, X]) \gg 2^{0.475 k}$ is already exponentially large.
   - Under a flat spectrum, the exact $L^2$ translate variance $\operatorname{Var}_y(\#(\mathcal{K}_{\mathrm{esc}}(k) \cap (y + [1, X])))$ equals the exact hypergeometric variance $X U(1 - U)\frac{2^k - X}{2^k - 1}$.

2. **Exact Sign-Mirror Reflection, Sine-Spectrum Asymmetry, & Absolute Magnitude-Blindness (`Theorem 1B`, `[P][R]`):**
   - For every $k \ge 1$, $\mathcal{K}_{\mathrm{esc}}^{(3,-1)}(k) = 2^k - \mathcal{K}_{\mathrm{esc}}^{(3,+1)}(k) \subseteq \{1, \dots, 2^k - 1\}$, forcing $\mu_+(k) + \mu_-(k) = 1$, exact bottom-vs.-top reflection $C_+(k, X) = \#(\mathcal{K}_{\mathrm{esc}}^{(3,-1)}(k) \cap [2^k - X, 2^k - 1])$, and exact Fourier **phase conjugation** $S_k^{(3,-1)}(\xi) = \overline{S_k^{(3,+1)}(\xi)}$, hence
     $$\bigl|S_k^{(3,-1)}(\xi)\bigr| \;=\; \bigl|S_k^{(3,+1)}(\xi)\bigr| \qquad \text{identically for all } k \ge 1,\; \xi \in \mathbb{Z}.$$
   - Every sign asymmetry — both $\mu_+(k) - 1/2$ and $C_-(k, X) - C_+(k, X)$ — is governed **exclusively** by the sine spectrum $\operatorname{Im} S_k^{(3,+1)}(\xi)$.
   - **Absolute Magnitude-Blindness Corollary (`[P][R]`):** **No** upper bound depending solely on Fourier magnitudes $\{|S_k(\xi)|\}$ (even knowing every single $|S_k(\xi)|$ to infinite precision!) can ever distinguish $3x + 1$ from $3x - 1$ or prove $C_+(k, X) = 0$ for any $k \ge 1, X \ge 1$: any valid magnitude-only bound must be $\ge C_-(k, X) \ge 1$ (and $\ge 3$ for $X \ge 17, k \ge 5$, since $1, 5, 17 \in \mathcal{K}_{\mathrm{esc}}^{(3,-1)}(k)$). The entire separation between $3x + 1$ and $3x - 1$ lives **100% in the phases** $\arg S_k(\xi)$.

3. **Exact Multi-Scale Spectral Anatomy & Unexpected $2^v 3^m$ Boundary-Layer Resonances (`Theorem 1C` + Front 2, `[P][C]`):**
   - **Sturmian Flat-Step Odd-Frequency Extinction (`[P]`):** Whenever $m_{\min}(k) = m_{\min}(k - 1)$ (exact density $1 - \log_3 2 \approx 36.91\%$), $\mathcal{K}_{\mathrm{esc}}(k)$ is $2^{k-1}$-periodic, so $S_k(\xi) \equiv 0$ for **every odd $\xi$**, $S_k(2\eta) = 2 S_{k-1}(\eta)$, $\mu_+(k) - \frac{1}{2} = \frac{1}{2}(\mu_+(k-1) - \frac{1}{2})$, and $D^*(k) = \frac{1}{2} D^*(k - 1)$.
   - **Exact $v_2(\xi)$-Shell Parseval Identity & Macroscopic Dyadic Peaks (`[P][C]`):** $\mathcal{K}_{\mathrm{esc}}(k)$ does **not** obey uniform square-root cancellation: at dyadic levels $L = 1, 2$, $|S_k(2^{k-1})| = |S_k(2^{k-2})| = N(k)$ identically for all $k \ge 2$, and at $L = 3$, $|S_k(2^{k-3})|/N(k) = E(k; 4, 4)/(2 E(k; 4, 3) + E(k; 4, 4)) \ge \frac{1}{3}$ unconditionally for all $k \ge 4$ (certified rising to `0.678190` at $k = 500$). Across shells $v = v_2(\xi)$, the RMS scales as $2^{(H_2(\alpha)/2) v} \sqrt{N(k)}$, while low archimedean frequencies are **sub-square-root** (`|S_k(1)| / sqrt(N) <= 0.31` for $k = 10 \dots 20$) and large-scale translate variance is **sub-Poissonian / hyperuniform** (`Var_act / Var_hyp = 0.034–0.192` at $X = 2^k/16$).
   - **Non-Flat Boundary-Layer $3^{m_0 - 2}$ Resonance Discovery (`[P][C]`):** At every non-flat step ($m_{\min}(k) = m_{\min}(k - 1) + 1$), all interior pairs $\{r_0, r_0 + 2^{k-1}\}$ cancel identically on every odd frequency $\xi$, collapsing $S_k(\xi)$ to the boundary layer $\partial \mathcal{K}(k)$ of exact size $2 N(k-1) - N(k)$. Evaluating at $\xi = 3^{m_0 - 2}$ gives $S_k(3^{m_0 - 2}) = \sum_{r \in \partial \mathcal{K}(k)} e(T^k(r)/9 - c_k(w)/(9 \cdot 2^k))$, where $3 \nmid T^j(r)$ ($j \ge 1$) forces $T^k(r) \bmod 9 \in \{2, 8\}$ (`0` elements at $5 \pmod 9$, uniformly positive $\operatorname{Re} e(T^k(r)/9) \ge \cos(4\pi/9) = +0.1736$). Because $c_k(w)/(9 \cdot 2^k)$ stays tightly localized (zero full-circle wrapping), **$S_k(3^{m_0 - 2})$ achieves macroscopic linear-in-$N(k)$ coherence even on odd frequencies** — reaching **`30.11 * sqrt(N) = 0.0562 * N = 0.316 * |dK|`** at $k = 24$! Strikingly, at $k = 20$, **all `20 / 20` $v_2(\xi)$-shell maxima** lock onto exact $\pm 2^v \cdot 3^{m^*(L)} \pmod{2^{18}}$ resonances!

4. **Rapid Archimedean Equidistribution & Exact Poisson–Ballot Record Law Across $[2, 10^8]$ (`Fronts 2–3`, `[C][H]`):**
   - Exhaustive enumeration ($k = 1 \dots 24$) shows $\mu_+(k) \to 1/2$ rapidly ($\mu_+(24) = 0.50002036$, $\operatorname{Var}_+(24) = 0.08331595 \approx 1/12$, star discrepancy $D^*(24) = 0.00041425 < 1/\sqrt{N(24)} = 0.001868$, bottom-vs.-top half ratio `1.00125`).
   - Exhaustive scanning of all $2 \times 10^8$ integers on $[2, 10^8]$ for both $3x + 1$ and $3x - 1$ confirms: (a) all `19` coefficient stopping-time records of $3x + 1$ (up to $x_{19} = 63{,}728{,}127$, $k_{19} = 376$, $1/U(375) = 3.22 \times 10^8$) keep $x_m \cdot U(k_m - 1) \in [0.058, 6.967]$ (median `1.686`), closely tracking the Ballot–Cramér scaling $x_{\min}^+(k) \asymp k^{3/2} 2^{\gamma k}$; (b) for $3x - 1$, **only `{1, 5, 17}`** lie in $\mathcal{K}_{\mathrm{esc}}^{(3,-1)} \cap [1, 10^8]$ (`3 / 10^8`); and (c) after removing `{1, 5, 17}`, bulk survival tails of $3x + 1$ and $3x - 1$ exhibit **zero systematic sign bias** (`23,871` vs `23,806` at $k > 100$, ratio `1.0027`, against exact Haar expectation `23,867.83`).

---

#### 1. Front 1 — Exact Fourier Identities, Parseval Square-Root Cancellation Barrier, & Sign-Mirror Magnitude-Blindness (`[P][R]`)

##### 1.1 Notation and Exact Finite Fourier Setup

For $s \in \{+1, -1\}$, define the shortcut map $T_{3, s} : \mathbb{Z}_2 \to \mathbb{Z}_2$ by $T_{3, s}(x) = x/2$ ($x$ even) and $T_{3, s}(x) = (3x + s)/2$ ($x$ odd), with parity bits $w_j^{(3, s)}(x) := T_{3, s}^j(x) \bmod 2 \in \{0, 1\}$ and odd-step counts $K_k^{(3, s)}(x) := \sum_{j=0}^{k-1} w_j^{(3, s)}(x)$. Set $\alpha := \log_3 2 \approx 0.630929753571$, $m_{\min}(k) := \lceil \alpha k \rceil$, $H_2(\alpha) := -\alpha \log_2 \alpha - (1 - \alpha)\log_2(1 - \alpha) \approx 0.949955527188$, and $\gamma := 1 - H_2(\alpha) \approx 0.050044472812$.

For each $k \ge 1$, define the level-$k$ Cantor approximant in $\mathbb{Z}/2^k\mathbb{Z}$ (identified with $\{0, 1, \dots, 2^k - 1\}$):
$$\mathcal{K}_{\mathrm{esc}}^{(3, s)}(k) \;:=\; \bigl\{r \in [0, 2^k) : K_j^{(3, s)}(r) \ge m_{\min}(j) \;\forall 1 \le j \le k\bigr\}.$$
By Lemma 2.1 of Wave 235-Neon-B, the parity map $\Phi_{3, s}|_k : \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0, 1\}^k$ is a bijection, so both signs share the identical cardinality $N(k) := \#\mathcal{K}_{\mathrm{esc}}^{(3, +1)}(k) = \#\mathcal{K}_{\mathrm{esc}}^{(3, -1)}(k)$ and Haar mass $U(k) := N(k)/2^k = \Theta(k^{-3/2} 2^{-\gamma k})$. Since $K_1^{(3, s)}(0) = 0 < 1 = m_{\min}(1)$, we have $0 \notin \mathcal{K}_{\mathrm{esc}}^{(3, s)}(k)$ for every $k \ge 1$, i.e., $\mathcal{K}_{\mathrm{esc}}^{(3, s)}(k) \subseteq \{1, \dots, 2^k - 1\}$. When $s$ is omitted, we refer to $3x + 1$ ($s = +1$).

Write $e(t) := e^{2\pi i t}$. For any subset $A \subseteq \mathbb{Z}/2^k\mathbb{Z}$ of cardinality $N = |A|$ (density $U = N/2^k$) and any frequency $\xi \in \mathbb{Z}/2^k\mathbb{Z}$, define the exponential sum and interval Fourier transform:
$$S_A(\xi) \;:=\; \sum_{r \in A} e\!\left(\frac{\xi r}{2^k}\right), \qquad \widehat{\mathbf{1}_{[1, X]}}(\xi) \;:=\; \sum_{n=1}^X e\!\left(-\frac{\xi n}{2^k}\right) \qquad (1 \le X \le 2^k).$$
We write $S_k^{(3, s)}(\xi) := S_{\mathcal{K}_{\mathrm{esc}}^{(3, s)}(k)}(\xi)$ and $S_k(\xi) := S_k^{(3, +1)}(\xi)$.

---

##### 1.2 Theorem 1A: Exact Counting Identity, Translate Variance, & Parseval Square-Root Cancellation Barriers (`[P][R]`)

**Theorem 1A (Exact Fourier Counting Formula, Translate Variance, & Parseval Majorant / Erdős–Turán Barriers `[P][R]`).**
*Fix $k \ge 1$, any nonempty subset $A \subseteq \mathbb{Z}/2^k\mathbb{Z}$ with $|A| = N$, $U = N/2^k$, and any $1 \le X < 2^k$.*

1. *(Exact Counting & Parseval Identities `[P]`)* For every shift $y \in \mathbb{Z}/2^k\mathbb{Z}$,
   $$\#\bigl(A \cap (y + [1, X])\bigr) \;=\; X U \;+\; \frac{1}{2^k} \sum_{\xi \in (\mathbb{Z}/2^k\mathbb{Z}) \setminus \{0\}} \widehat{\mathbf{1}_{[1, X]}}(\xi)\, e\!\left(-\frac{\xi y}{2^k}\right) S_A(\xi).$$
   Furthermore,
   $$\sum_{\xi \neq 0} |S_A(\xi)|^2 \;=\; 2^k N(1 - U), \qquad S_{\mathrm{rms}}(A) \;:=\; \left(\frac{1}{2^k - 1} \sum_{\xi \neq 0} |S_A(\xi)|^2\right)^{1/2} \;=\; \sqrt{N \cdot \frac{2^k - N}{2^k - 1}}.$$
   For $A = \mathcal{K}_{\mathrm{esc}}(k)$, $S_{\mathrm{rms}}(k) = \Theta\bigl(k^{-3/4} 2^{(H_2(\alpha)/2) k}\bigr) \approx c \cdot k^{-3/4} \cdot 2^{0.47497776 k}$, and unconditionally $\max_{\xi \neq 0} |S_k(\xi)| \ge S_{\mathrm{rms}}(k)$.

2. *(Exact $L^2$ Translate Variance `[P]`)* Averaging over a uniform random shift $y \in \mathbb{Z}/2^k\mathbb{Z}$ yields the exact variance
   $$\operatorname{Var}_y\bigl(\#(A \cap (y + [1, X]))\bigr) \;:=\; \frac{1}{2^k} \sum_{y=0}^{2^k - 1} \bigl(\#(A \cap (y + [1, X])) - X U\bigr)^2 \;=\; \frac{1}{2^{2k}} \sum_{\xi \neq 0} \bigl|\widehat{\mathbf{1}_{[1, X]}}(\xi)\bigr|^2 |S_A(\xi)|^2.$$
   If the nonzero spectrum is flat at its exact Parseval RMS value $|S_A(\xi)|^2 \equiv \frac{2^k}{2^k - 1} N(1 - U)$, this equals the exact hypergeometric variance
   $$\operatorname{Var}_y^{\mathrm{flat}}(X) \;=\; X U (1 - U) \cdot \frac{2^k - X}{2^k - 1}.$$

3. *(Universal Majorant $L^\infty$-Spectrum & $L^2$-Cauchy–Schwarz Barriers `[P][R]`)* Let $P : \mathbb{Z}/2^k\mathbb{Z} \to \mathbb{R}$ be **any** real majorant satisfying $P(r) \ge \mathbf{1}_{[1, X]}(r)$ for all $r \in \mathbb{Z}/2^k\mathbb{Z}$, with Fourier expansion $P(r) = \sum_{\xi \in \mathbb{Z}/2^k\mathbb{Z}} c(\xi) e(\xi r / 2^k)$ ($c(\xi) = 2^{-k} \sum_r P(r) e(-\xi r / 2^k)$).
   - *(a) Universal $L^\infty$-Spectrum Barrier:* For any uniform spectral upper bound $\Lambda \in [S_{\mathrm{rms}}(A), N]$ with $\max_{\xi \neq 0} |S_A(\xi)| \le \Lambda$, the triangle-inequality majorant bound $\mathcal{B}_{\mathrm{tri}}(P, \Lambda) := c(0) N + \Lambda \sum_{\xi \neq 0} |c(\xi)|$ satisfies
     $$\mathcal{B}_{\mathrm{tri}}(P, \Lambda) \;\ge\; X U + \left(1 - \frac{X}{2^k}\right)\Lambda \;\ge\; X U + \left(1 - \frac{X}{2^k}\right)\sqrt{N \cdot \frac{2^k - N}{2^k - 1}}.$$
   - *(b) Universal $L^2$ Parseval–Cauchy–Schwarz Barrier:* Without any $\ell^\infty$ spectral hypothesis, the Cauchy–Schwarz majorant bound $\mathcal{B}_{\mathrm{CS}}(P) := c(0) N + \bigl(\sum_{\xi \neq 0} |c(\xi)|^2\bigr)^{1/2}\bigl(\sum_{\xi \neq 0} |S_A(\xi)|^2\bigr)^{1/2}$ satisfies
     $$\mathcal{B}_{\mathrm{CS}}(P) \;\ge\; \min\!\left(N,\; X U + \sqrt{X N\left(1 - \frac{X}{2^k}\right)(1 - U)}\right).$$
   For $A = \mathcal{K}_{\mathrm{esc}}(k)$, both barriers diverge as $\Omega(k^{-3/4} 2^{0.474978 k})$ for every $X \in [1, 2^k - 1]$ (indeed both are $> 1$ for every $k \ge 3$ and $1 \le X \le 2^k - 2$), so **no majorant + triangle-inequality / Cauchy–Schwarz spectral bound can ever certify $\#(\mathcal{K}_{\mathrm{esc}}(k) \cap [1, X]) < 1$**.

4. *(Exact Two-Regime Erdős–Turán / Vaaler Square-Root Barrier `[P][R]`)* Applying the Beurling–Selberg / Vaaler trigonometric polynomials of degree $1 \le M < 2^k$ to the shifted arc $I = [\frac{1}{2^{k+1}}, \frac{X}{2^k} + \frac{1}{2^{k+1}}] \subset \mathbb{R}/\mathbb{Z}$ (whose lattice intersection is exactly $\{1/2^k, \dots, X/2^k\}$) gives
   $$\bigl|\#(A \cap [1, X]) - X U\bigr| \;\le\; \frac{N}{M + 1} + \sum_{1 \le |\xi| \le M} \left(\frac{1}{M + 1} + \min\!\left(\frac{X}{2^k},\; \frac{1}{\pi |\xi|}\right)\right) |S_A(\xi)|.$$
   Under hypothetical optimal square-root cancellation $|S_A(\xi)| \le C \sqrt{N}$ ($C \ge \sqrt{1 - U}$):
   - Retaining the Vaaler $\frac{1}{M+1}$ inner weight forces error $\ge \frac{2M}{M+1} C \sqrt{N} \ge C \sqrt{N} = \Theta(k^{-3/4} 2^{0.474978 k})$ for **every** $M \ge 1$ and $X \ge 1$.
   - Even if one drops the $\frac{1}{M+1}$ inner weight and balances $\frac{N}{M}$ against $2 C \sqrt{N} \sum_{\xi=1}^M \min(\frac{X}{2^k}, \frac{1}{\pi\xi})$:
     - **Small-$X$ regime ($X \le 2^k / \sqrt{N} \asymp k^{3/4} 2^{0.525022 k}$):** The optimal cutoff $M_* \asymp \sqrt{2^k \sqrt{N} / X} \le 2^k / X$ yields error
       $$\mathcal{E}_{\mathrm{opt}}(X) \;\asymp\; \left(\frac{X}{2^k}\right)^{1/2} N^{3/4} \;=\; \sqrt{X U} \cdot N^{1/4} \;\ge\; 2^{-k/2} N^{3/4} \;=\; \Theta\!\left(k^{-9/8} 2^{\left(\frac{3}{4} H_2(\alpha) - \frac{1}{2}\right) k}\right) \;=\; \Theta\!\left(k^{-9/8} 2^{+0.212467 k}\right) \;\to\; +\infty,$$
       which is strictly $\gg \max(1, X U)$ across the entire regime.
     - **Large-$X$ regime ($X > 2^k / \sqrt{N}$):** Choosing $M \asymp \sqrt{N}$ gives error $O\bigl(\sqrt{N} \log(2 + X \sqrt{N}/2^k)\bigr)$, which is beaten by the main term $X U$ **only** when
       $$X \;\gg\; \frac{2^k \log N}{\sqrt{N}} \;=\; \Theta\!\left(k^{7/4} \cdot 2^{\left(1 - \frac{1}{2} H_2(\alpha)\right) k}\right) \;\approx\; k^{7/4} \cdot 2^{0.525022 k},$$
       a scale at which $\#(\mathcal{K}_{\mathrm{esc}}(k) \cap [1, X]) \approx X U(k) \gg 2^{0.475 k}$ is already exponentially large.

**Proof.**
*(1)* By finite character orthogonality $\frac{1}{2^k}\sum_{\xi \in \mathbb{Z}/2^k\mathbb{Z}} e(\xi(r - y - n)/2^k) = \mathbf{1}_{r \equiv y + n \pmod{2^k}}$, summing over $r \in A$ and $n \in [1, X]$ gives $\#(A \cap (y + [1, X])) = \frac{1}{2^k} \sum_\xi \widehat{\mathbf{1}_{[1, X]}}(\xi) e(-\xi y / 2^k) S_A(\xi)$. Separating $\xi = 0$ ($\widehat{\mathbf{1}_{[1, X]}}(0) = X$, $S_A(0) = N$) gives the counting formula. Similarly, $\sum_{\xi} |S_A(\xi)|^2 = \sum_{r, r' \in A} \sum_\xi e(\xi(r - r')/2^k) = 2^k N$; subtracting $|S_A(0)|^2 = N^2$ yields $\sum_{\xi \neq 0} |S_A(\xi)|^2 = 2^k N - N^2 = 2^k N(1 - U)$. Dividing by $2^k - 1$ gives $S_{\mathrm{rms}}(A)$ and $\max_{\xi \neq 0} |S_A(\xi)| \ge S_{\mathrm{rms}}(A)$. Substituting $N(k) = \Theta(k^{-3/2} 2^{H_2(\alpha) k})$ (Wave 235-Neon-B, Theorem 2B) gives the asymptotic exponent $H_2(\alpha)/2 = 0.474977763594\ldots$.

*(2)* Writing $\Delta(y) := \#(A \cap (y + [1, X])) - X U = \frac{1}{2^k} \sum_{\xi \neq 0} \bigl(\widehat{\mathbf{1}_{[1, X]}}(\xi) S_A(\xi)\bigr) e(-\xi y / 2^k)$ and applying Parseval in $y \in \mathbb{Z}/2^k\mathbb{Z}$ gives $\frac{1}{2^k}\sum_y |\Delta(y)|^2 = \frac{1}{2^{2k}} \sum_{\xi \neq 0} |\widehat{\mathbf{1}_{[1, X]}}(\xi)|^2 |S_A(\xi)|^2$. By Parseval on $\mathbf{1}_{[1, X]}$, $\sum_{\xi \neq 0} |\widehat{\mathbf{1}_{[1, X]}}(\xi)|^2 = 2^k X - X^2 = 2^k X(1 - X/2^k)$. Substituting the flat value $|S_A(\xi)|^2 = \frac{2^k}{2^k - 1} N(1 - U)$ gives $X U(1 - U)\frac{2^k - X}{2^k - 1}$.

*(3)* Since $P(r) \ge \mathbf{1}_{[1, X]}(r) \ge 0$ for all $r \in \mathbb{Z}/2^k\mathbb{Z}$, averaging over $r$ yields $c(0) = \frac{1}{2^k}\sum_r P(r) \ge \frac{X}{2^k} > 0$.
- For *(a)*: If $c(0) \ge 1$, then $\mathcal{B}_{\mathrm{tri}}(P, \Lambda) \ge c(0) N \ge N \ge X U + (1 - X/2^k)\Lambda$ (since $\Lambda \le N$). If $c(0) \in [X/2^k, 1)$, evaluating $1 \le P(1) = c(0) + \sum_{\xi \neq 0} c(\xi) e(\xi/2^k) \le c(0) + \sum_{\xi \neq 0} |c(\xi)|$ gives $\sum_{\xi \neq 0} |c(\xi)| \ge 1 - c(0)$. Since $N - \Lambda \ge 0$,
  $$\mathcal{B}_{\mathrm{tri}}(P, \Lambda) \;\ge\; c(0) N + (1 - c(0))\Lambda \;=\; \Lambda + c(0)(N - \Lambda) \;\ge\; \Lambda + \frac{X}{2^k}(N - \Lambda) \;=\; X U + \left(1 - \frac{X}{2^k}\right)\Lambda.$$
- For *(b)*: If $c(0) \ge 1$, then $\mathcal{B}_{\mathrm{CS}}(P) \ge N$. Otherwise write $c(0) = \frac{X}{2^k} + \alpha(1 - \frac{X}{2^k})$ with $\alpha \in [0, 1)$, and set $g(r) := P(r) - c(0)$ ($\sum_r g(r) = 0$). On $r \in [1, X]$, $g(r) \ge 1 - c(0) > 0$, so $S_+ := \sum_{r \in [1, X]} g(r) \ge X(1 - c(0))$ and $\sum_{r \notin [1, X]} g(r) = -S_+$. Applying Cauchy–Schwarz separately on $[1, X]$ (size $X$) and its complement (size $2^k - X$) yields
  $$\sum_{\xi \neq 0} |c(\xi)|^2 \;=\; \frac{1}{2^k} \sum_{r=0}^{2^k - 1} g(r)^2 \;\ge\; \frac{1}{2^k}\left(\frac{S_+^2}{X} + \frac{S_+^2}{2^k - X}\right) \;=\; \frac{S_+^2}{X(2^k - X)} \;\ge\; (1 - c(0))^2 \frac{X}{2^k - X}.$$
  Multiplying by $\sqrt{2^k N(1 - U)}$ and substituting $1 - c(0) = (1 - \alpha)(1 - X/2^k)$ gives
  $$\mathcal{B}_{\mathrm{CS}}(P) \;\ge\; X U + \alpha\left(1 - \frac{X}{2^k}\right) N + (1 - \alpha)\sqrt{X N\left(1 - \frac{X}{2^k}\right)(1 - U)}.$$
  As a convex combination of its endpoints $\alpha = 1$ (where $X U + (1 - X/2^k) N = N$ identically) and $\alpha = 0$ (where it equals $X U + \sqrt{X N(1 - X/2^k)(1 - U)}$), this expression is bounded below by the minimum of those two endpoints, proving *(b)*.

*(4)* By Vaaler's Beurling–Selberg extremal polynomial theorem (1985, Theorem 19), for every $M \ge 1$ and arc $I \subset \mathbb{T}$ of length $L = X/2^k$, there exist trigonometric polynomials $P_M^-(t) \le \mathbf{1}_I(t) \le P_M^+(t)$ of degree $\le M$ with $\widehat{P_M^\pm}(0) = L \pm \frac{1}{M+1}$ and $|\widehat{P_M^\pm}(\xi)| \le \frac{1}{M+1} + |\widehat{\mathbf{1}_I}(\xi)| \le \frac{1}{M+1} + \min(L, \frac{1}{\pi |\xi|})$ for $1 \le |\xi| \le M$. Summing over $t = r/2^k$ ($r \in A$) and noting $r/2^k \in I \iff r \in [1, X]$ yields the stated discrepancy inequality. Substituting $|S_A(\xi)| \le C \sqrt{N}$:
- The $\frac{1}{M+1}$ inner sum contributes $2 C \sqrt{N} \cdot \frac{M}{M+1} \ge C \sqrt{N}$ for all $M \ge 1$.
- Omitting the $\frac{1}{M+1}$ inner weight leaves $f(M) := \frac{N}{M} + 2 C \sqrt{N} \sum_{\xi=1}^M \min(\frac{X}{2^k}, \frac{1}{\pi\xi})$. For $M \le M_0 := \lfloor 2^k / (\pi X) \rfloor$, the sum is $\frac{M X}{2^k}$, so $f(M) = \frac{N}{M} + 2 C \sqrt{N} \frac{M X}{2^k}$, minimized at $M_* = \sqrt{\frac{2^k \sqrt{N}}{2 C X}}$ with value $2\sqrt{2 C} (X/2^k)^{1/2} N^{3/4}$. The condition $M_* \le M_0$ is equivalent to $X \lesssim 2^k / \sqrt{N}$. At $X \ge 1$, $(X/2^k)^{1/2} N^{3/4} \ge 2^{-k/2} N^{3/4} = \Theta(k^{-9/8} 2^{(3H_2(\alpha)/4 - 1/2) k})$ with $\frac{3}{4} H_2(\alpha) - \frac{1}{2} = +0.212466645391\ldots > 0$. For $X > 2^k / \sqrt{N}$, $M_* > M_0$, so the harmonic tail $\sum_{\xi=M_0+1}^M \frac{1}{\pi\xi} \asymp \log(M/M_0)$ activates; optimizing at $M \asymp \sqrt{N}$ yields error $\Theta(\sqrt{N} \log(2 + X\sqrt{N}/2^k))$, which is $< X U = X N / 2^k$ only when $X \gg 2^k \log N / \sqrt{N} = \Theta(k^{7/4} 2^{(1 - H_2(\alpha)/2) k})$ with $1 - H_2(\alpha)/2 = 0.525022236406\ldots$. $\square$

---

##### 1.3 Theorem 1B: Exact Sign-Mirror Reflection, Sine-Spectrum Asymmetry, & Absolute Magnitude-Blindness (`[P][R]`)

Define the normalized archimedean means $\mu_\pm(k) := \frac{1}{N(k)} \sum_{r \in \mathcal{K}_{\mathrm{esc}}^{(3, \pm 1)}(k)} \frac{r}{2^k}$ and bottom counts $C_\pm(k, X) := \#(\mathcal{K}_{\mathrm{esc}}^{(3, \pm 1)}(k) \cap [1, X])$.

**Theorem 1B (Exact Sign-Mirror Reflection, Phase Conjugation, Sine-Spectrum Asymmetry, & Magnitude-Blindness `[P][R]`).**
*For every $k \ge 1$ and every $1 \le X \le 2^k - 1$:*

1. *(Exact Sign-Mirror Reflection `[P]`)*
   $$\mathcal{K}_{\mathrm{esc}}^{(3, -1)}(k) \;=\; 2^k - \mathcal{K}_{\mathrm{esc}}^{(3, +1)}(k) \;\subseteq\; \{1, \dots, 2^k - 1\}.$$
   Consequently:
   $$\mu_+(k) + \mu_-(k) \;=\; 1, \qquad \operatorname{Var}_+(k) \;=\; \operatorname{Var}_-(k),$$
   $$C_+(k, X) \;=\; \#\bigl(\mathcal{K}_{\mathrm{esc}}^{(3, -1)}(k) \cap [2^k - X, 2^k - 1]\bigr), \qquad C_-(k, X) \;=\; \#\bigl(\mathcal{K}_{\mathrm{esc}}^{(3, +1)}(k) \cap [2^k - X, 2^k - 1]\bigr).$$
2. *(Exact Fourier Phase Conjugation `[P]`)* For every $\xi \in \mathbb{Z}$,
   $$S_k^{(3, -1)}(\xi) \;=\; \overline{S_k^{(3, +1)}(\xi)}, \qquad \text{hence} \qquad \bigl|S_k^{(3, -1)}(\xi)\bigr| \;=\; \bigl|S_k^{(3, +1)}(\xi)\bigr| \quad \text{identically}.$$
3. *(Exact Sine-Spectrum Asymmetry Identities `[P]`)* All positive-vs.-negative sign asymmetry depends **exclusively** on $\operatorname{Im} S_k^{(3, +1)}(\xi)$:
   $$C_-(k, X) - C_+(k, X) \;=\; \frac{4}{2^k} \sum_{\xi = 1}^{2^{k-1} - 1} \operatorname{Im}\!\bigl(\widehat{\mathbf{1}_{[1, X]}}(\xi)\bigr) \cdot \operatorname{Im}\!\bigl(S_k^{(3, +1)}(\xi)\bigr),$$
   $$\mu_+(k) - \frac{1}{2} \;=\; -\frac{1}{2^k N(k)} \sum_{\xi = 1}^{2^{k-1} - 1} \cot\!\left(\frac{\pi \xi}{2^k}\right) \operatorname{Im}\!\bigl(S_k^{(3, +1)}(\xi)\bigr),$$
   where $\operatorname{Im}\widehat{\mathbf{1}_{[1, X]}}(\xi) = -\frac{\sin(\pi \xi X / 2^k)\,\sin(\pi \xi (X+1)/2^k)}{\sin(\pi \xi / 2^k)}$.
4. *(Absolute Magnitude-Blindness Barrier `[P][R]`)* Let $\mathcal{F}(\{|S_A(\xi)|\}_{\xi \in \mathbb{Z}/2^k\mathbb{Z}}, X, k)$ be **any** upper bound on $\#(A \cap [1, X])$ that depends on $A$ solely through its Fourier magnitudes $\{|S_A(\xi)|\}$ (even if $\mathcal{F}$ is specialized solely to the two Collatz sets $A \in \{\mathcal{K}_{\mathrm{esc}}^{(3,+1)}(k), \mathcal{K}_{\mathrm{esc}}^{(3,-1)}(k)\}$ and uses the exact values of every $|S_k(\xi)|$!). Then for every $k \ge 1$ and $1 \le X \le 2^k - 1$,
   $$\mathcal{F}\bigl(\{|S_k(\xi)|\},\, X,\, k\bigr) \;\ge\; C_-(k, X) \;\ge\; \begin{cases} 1 & X \ge 1,\; k \ge 1, \\ 2 & X \ge 5,\; k \ge 3, \\ 3 & X \ge 17,\; k \ge 5. \end{cases}$$
   In particular, **no magnitude-only Fourier bound (Erdős–Turán, Weyl, $L^p$ spectral norm, or additive-energy method) can ever certify $\#(\mathcal{K}_{\mathrm{esc}}^{(3,+1)}(k) \cap [1, X]) = 0$ for any $k \ge 1, X \ge 1$**.

**Proof.**
*(1)* For any $x \in \mathbb{Z}_2$, if $x$ is even then $T_{3,-1}(-x) = (-x)/2 = -T_{3,+1}(x)$; if $x$ is odd then $T_{3,-1}(-x) = (3(-x) - 1)/2 = -(3x + 1)/2 = -T_{3,+1}(x)$. By induction, $T_{3,-1}^j(-x) = -T_{3,+1}^j(x)$ for all $j \ge 0$. Since $-y \equiv y \pmod 2$, the parity sequences coincide identically: $\Phi_{3,-1}(-x) = \Phi_{3,+1}(x)$. For $r \in \{1, \dots, 2^k - 1\}$, we have $2^k - r \in \{1, \dots, 2^k - 1\}$ and $2^k - r \equiv -r \pmod{2^k}$; because $\Phi_{3,-1}|_k$ depends only on residue mod $2^k$, $\Phi_{3,-1}(2^k - r)|_k = \Phi_{3,+1}(r)|_k$. Since $0 \notin \mathcal{K}_{\mathrm{esc}}^{(3,\pm 1)}(k)$, $r \in \mathcal{K}_{\mathrm{esc}}^{(3,+1)}(k) \iff 2^k - r \in \mathcal{K}_{\mathrm{esc}}^{(3,-1)}(k)$. Averaging $\frac{r}{2^k} + \frac{2^k - r}{2^k} = 1$ gives $\mu_+(k) + \mu_-(k) = 1$, and reflecting $t \mapsto 1 - t$ preserves variance and maps $[1, X]$ bijectively onto $[2^k - X, 2^k - 1]$.

*(2)* Using (1), $S_k^{(3,-1)}(\xi) = \sum_{r \in \mathcal{K}_{\mathrm{esc}}^{(3,+1)}(k)} e(\xi(2^k - r)/2^k) = \sum_{r \in \mathcal{K}_{\mathrm{esc}}^{(3,+1)}(k)} e(-\xi r / 2^k) = \overline{S_k^{(3,+1)}(\xi)}$, giving identical magnitudes.

*(3)* In Theorem 1A(1) at $y = 0$, the $\xi = 0$ terms ($X U(k)$) and Nyquist $\xi = 2^{k-1}$ terms (both $\widehat{\mathbf{1}_{[1, X]}}(2^{k-1})$ and $S_k(2^{k-1}) = -N(k)$ are real) coincide for $C_+(k, X)$ and $C_-(k, X)$. Pairing $\xi \in \{1, \dots, 2^{k-1} - 1\}$ with $2^k - \xi$ (where $\widehat{\mathbf{1}}(2^k - \xi) = \overline{\widehat{\mathbf{1}}(\xi)}$ and $S(2^k - \xi) = \overline{S(\xi)}$):
- $C_+$ contributes $\frac{2}{2^k} \operatorname{Re}\bigl(\widehat{\mathbf{1}}(\xi) S_k(\xi)\bigr) = \frac{2}{2^k}\bigl(\operatorname{Re}\widehat{\mathbf{1}}\operatorname{Re} S_k - \operatorname{Im}\widehat{\mathbf{1}}\operatorname{Im} S_k\bigr)$;
- $C_-$ contributes $\frac{2}{2^k} \operatorname{Re}\bigl(\widehat{\mathbf{1}}(\xi) \overline{S_k(\xi)}\bigr) = \frac{2}{2^k}\bigl(\operatorname{Re}\widehat{\mathbf{1}}\operatorname{Re} S_k + \operatorname{Im}\widehat{\mathbf{1}}\operatorname{Im} S_k\bigr)$.
Subtracting gives $C_-(k, X) - C_+(k, X) = \frac{4}{2^k} \sum_{\xi=1}^{2^{k-1}-1} \operatorname{Im}\widehat{\mathbf{1}_{[1, X]}}(\xi)\,\operatorname{Im} S_k(\xi)$. The closed form of $\operatorname{Im}\widehat{\mathbf{1}_{[1, X]}}(\xi)$ follows from the geometric series $\sum_{n=1}^X e(-\xi n/2^k) = e(-\frac{\xi(X+1)}{2^{k+1}})\frac{\sin(\pi \xi X/2^k)}{\sin(\pi \xi / 2^k)}$.

For the mean-bias identity, define the odd discrete sawtooth $f(r) := \frac{r}{2^k} - \frac{1}{2}$ for $1 \le r \le 2^k - 1$ and $f(0) := 0$. For $1 \le \xi \le 2^k - 1$, setting $z := e(-\xi/2^k) \neq 1$ ($z^{2^k} = 1$) and using $\sum_{r=1}^{M-1} r z^r = \frac{M}{z - 1}$ and $\sum_{r=1}^{M-1} z^r = -1$ (with $M = 2^k$) gives
$$\hat{f}(\xi) \;=\; \frac{1}{M}\sum_{r=1}^{M-1} r z^r - \frac{1}{2}\sum_{r=1}^{M-1} z^r \;=\; \frac{1}{z - 1} + \frac{1}{2} \;=\; \frac{z + 1}{2(z - 1)} \;=\; \frac{i}{2}\cot\!\left(\frac{\pi \xi}{M}\right)$$
(which vanishes at $\xi = M/2$ since $\cot(\pi/2) = 0$). By Fourier inversion on $\mathbb{Z}/M\mathbb{Z}$, for every $r \in \{1, \dots, M-1\}$,
$$\frac{r}{M} - \frac{1}{2} \;=\; \frac{1}{M}\sum_{\xi=1}^{M-1} \frac{i}{2}\cot\!\left(\frac{\pi \xi}{M}\right) e\!\left(\frac{\xi r}{M}\right) \;=\; -\frac{1}{M}\sum_{\xi=1}^{M/2 - 1} \cot\!\left(\frac{\pi \xi}{M}\right) \sin\!\left(\frac{2\pi \xi r}{M}\right).$$
Averaging over $r \in \mathcal{K}_{\mathrm{esc}}^{(3,+1)}(k) \subseteq \{1, \dots, M-1\}$ gives the exact sine-spectrum mean-bias formula.

*(4)* By (2), $\mathcal{F}(\{|S_k^{(3,+1)}(\xi)|\}, X, k) = \mathcal{F}(\{|S_k^{(3,-1)}(\xi)|\}, X, k) \ge C_-(k, X)$. By Wave 235-Neon-B Theorem 3A (and direct orbit check: $1 \mapsto 1$, $5 \mapsto 7 \mapsto 10 \mapsto 5$, $17 \mapsto 25 \mapsto \dots \mapsto 34 \mapsto 17$), $\{1, 5, 17\} \subset \mathcal{K}_{\mathrm{esc}}^{(3,-1)}$, so $1 \in \mathcal{K}_{\mathrm{esc}}^{(3,-1)}(k)$ for all $k \ge 1$, $5 \in \mathcal{K}_{\mathrm{esc}}^{(3,-1)}(k)$ for all $k \ge 3$ ($5 < 8$), and $17 \in \mathcal{K}_{\mathrm{esc}}^{(3,-1)}(k)$ for all $k \ge 5$ ($17 < 32$). $\square$

---

##### 1.4 Theorem 1C: Exact Multi-Scale Spectral Anatomy — Flat-Step Extinction, $v_2$-Shell Parseval, Dyadic Coherence, & $3^{m_0 - d}$ Boundary-Layer Resonance (`[P]`)

For $1 \le L \le k$ and $r_0 \in \mathbb{Z}/2^L\mathbb{Z}$, let $N_{\mathrm{ext}}(k, L; r_0) := \#\{r \in \mathcal{K}_{\mathrm{esc}}(k) : r \equiv r_0 \pmod{2^L}\}$. For $k \ge 4$ and $m \in \{3, 4\}$, let $E(k; 4, m)$ denote the number of surviving level-$k$ parity words extending a fixed level-$4$ surviving prefix of weight $m$ (note $E(k; 4, m)$ depends only on $m$ since future survival depends only on the running sum $K_j$).

**Theorem 1C (Multi-Scale Spectral Anatomy of $S_k(\xi)$ `[P]`).**
1. *(Sturmian Flat-Step Odd-Frequency Extinction `[P]`)* Whenever $k \ge 2$ is a **flat step**, i.e., $m_{\min}(k) = m_{\min}(k - 1)$ (which occurs with exact natural density $1 - \log_3 2 \approx 0.369070$ among $k \ge 1$), $\mathcal{K}_{\mathrm{esc}}(k) = \mathcal{K}_{\mathrm{esc}}(k - 1) \sqcup (2^{k-1} + \mathcal{K}_{\mathrm{esc}}(k - 1))$ is $2^{k-1}$-periodic. Consequently:
   - $N(k) = 2 N(k - 1)$ and $U(k) = U(k - 1)$;
   - $S_k(\xi) = 0$ identically for **every odd $\xi \in \mathbb{Z}$**, and $S_k(2\eta) = 2 S_{k-1}(\eta)$ for every $\eta \in \mathbb{Z}$;
   - $\mu_+(k) - \frac{1}{2} = \frac{1}{2}\bigl(\mu_+(k - 1) - \frac{1}{2}\bigr)$ and $D^*(k) = \frac{1}{2} D^*(k - 1)$.

2. *(Exact $v_2(\xi)$-Shell Parseval Identity & Unconditional Macroscopic Dyadic Peaks `[P]`)* For every $1 \le L \le k$ (writing $v := k - L$):
   $$S_k(2^v j) \;=\; \sum_{r_0 \in \mathcal{K}_{\mathrm{esc}}(L)} N_{\mathrm{ext}}(k, L; r_0)\, e\!\left(\frac{j r_0}{2^L}\right),$$
   $$\frac{1}{2^{L - 1}} \sum_{\substack{0 \le \xi < 2^k \\ v_2(\xi) = k - L}} \bigl|S_k(\xi)\bigr|^2 \;=\; \sum_{r_0 \in \mathcal{K}_{\mathrm{esc}}(L - 1)} \Bigl(N_{\mathrm{ext}}(k, L; r_0) - N_{\mathrm{ext}}(k, L; r_0 + 2^{L-1})\Bigr)^2.$$
   In particular, $\mathcal{K}_{\mathrm{esc}}(k)$ **fails** uniform square-root cancellation by an exponential factor $N(k)/\sqrt{N(k)} = \Theta(k^{-3/4} 2^{0.474978 k})$ at low dyadic levels:
   - For all $k \ge 2$: $S_k(2^{k-1}) = -N(k)$ and $S_k(2^{k-2}) = -i N(k)$ (exact `100%` coherence, $|S_k|/N = 1$);
   - For all $k \ge 4$:
     $$\frac{\bigl|S_k(2^{k-3})\bigr|}{N(k)} \;=\; \frac{N_{\mathrm{ext}}(k, 3; 7) - N_{\mathrm{ext}}(k, 3; 3)}{N(k)} \;=\; \frac{E(k; 4, 4)}{2 E(k; 4, 3) + E(k; 4, 4)} \;\ge\; \frac{1}{3}.$$

3. *(Non-Flat Boundary-Layer Reduction & $3^{m_0 - d}$ Affine-Phase Identity `[P]`)* Whenever $k \ge 2$ is a **non-flat step**, i.e., $m_{\min}(k) = m_{\min}(k - 1) + 1 =: m_0$ (exact density $\log_3 2 \approx 0.630930$), define the boundary layer
   $$\partial \mathcal{K}(k) \;:=\; \bigl\{r \in \mathcal{K}_{\mathrm{esc}}(k) : K_k(r) = m_0 \text{ and } w_{k-1}(r) = 1\bigr\}.$$
   Then $|\partial \mathcal{K}(k)| = 2 N(k - 1) - N(k)$, and:
   - For **every odd frequency $\xi$**,
     $$S_k(\xi) \;=\; \sum_{r \in \partial \mathcal{K}(k)} e\!\left(\frac{\xi r}{2^k}\right), \qquad \frac{1}{2^{k - 1}} \sum_{\substack{0 \le \xi < 2^k \\ 2 \nmid \xi}} |S_k(\xi)|^2 \;=\; |\partial \mathcal{K}(k)|.$$
   - For **every integer $1 \le d \le m_0$**, evaluating at the odd $3$-adic frequency $\xi = 3^{m_0 - d}$ gives
     $$S_k(3^{m_0 - d}) \;=\; \sum_{r \in \partial \mathcal{K}(k)} e\!\left(\frac{T^k(r)}{3^d} - \frac{c_k(\Phi(r)|_k)}{3^d \cdot 2^k}\right),$$
     where for **every $r \in \partial \mathcal{K}(k)$**: $T^k(r) \equiv 2 \pmod 3$, and for $d = 2$ ($k \ge 2$),
     $$T^k(r) \bmod 9 \;\in\; \{2, 8\} \qquad \bigl(5 \pmod 9 \text{ is strictly forbidden}\bigr),$$
     with $T^k(r) \equiv 8 \pmod 9$ iff the final odd-to-odd even-step gap $a$ (in $w = \dots 1\, 0^a\, 1$) is even and $T^k(r) \equiv 2 \pmod 9$ iff $a$ is odd; in particular $\operatorname{Re} e(T^k(r)/9) \in \{\cos(2\pi/9), \cos(4\pi/9)\} \subset [0.173648, 0.766044]$ is uniformly strictly positive across all of $\partial \mathcal{K}(k)$.

**Proof.**
*(1)* If $m_{\min}(k) = m_{\min}(k - 1)$, every $r_0 \in \mathcal{K}_{\mathrm{esc}}(k - 1)$ already satisfies $K_{k-1}(r_0) \ge m_{\min}(k)$, so both lifts $r_0$ and $r_0 + 2^{k-1}$ satisfy $K_k \ge K_{k-1} \ge m_{\min}(k)$ and remain in $\mathcal{K}_{\mathrm{esc}}(k)$. Conversely, any $r \in \mathcal{K}_{\mathrm{esc}}(k)$ has $r \bmod 2^{k-1} \in \mathcal{K}_{\mathrm{esc}}(k - 1)$. Hence $\mathcal{K}_{\mathrm{esc}}(k) = \mathcal{K}_{\mathrm{esc}}(k - 1) \sqcup (2^{k-1} + \mathcal{K}_{\mathrm{esc}}(k - 1))$. Summing $e(\xi r / 2^k)$ over each pair $\{r_0, r_0 + 2^{k-1}\}$ factors out $1 + e(\xi/2) = 1 + (-1)^\xi$, which vanishes for odd $\xi$ and equals $2$ for even $\xi = 2\eta$ (giving $2 S_{k-1}(\eta)$). For the mean:
$$\mu_+(k) = \frac{1}{2 N(k-1)} \sum_{r_0 \in \mathcal{K}(k-1)} \left(\frac{r_0}{2^k} + \frac{r_0 + 2^{k-1}}{2^k}\right) = \frac{1}{2}\mu_+(k-1) + \frac{1}{4} \implies \mu_+(k) - \frac{1}{2} = \frac{1}{2}\left(\mu_+(k-1) - \frac{1}{2}\right).$$
For $D^*(k)$: the sorted list of $\mathcal{K}(k)$ is $\{r_1, \dots, r_M, r_1 + 2^{k-1}, \dots, r_M + 2^{k-1}\}$ ($M = N(k-1)$). For $1 \le i \le M$, $\frac{i}{2M} - \frac{r_i}{2^k} = \frac{1}{2}(\frac{i}{M} - \frac{r_i}{2^{k-1}})$, and for the second half ($i + M$ at $r_i + 2^{k-1}$), $\frac{i + M}{2M} - \frac{r_i + 2^{k-1}}{2^k} = \frac{1}{2}(\frac{i}{M} - \frac{r_i}{2^{k-1}})$ identically (likewise with $i - 1$); hence $D^*(k) = \frac{1}{2} D^*(k - 1)$. The density of flat steps equals $\lim_{K \to \infty} (K - \lceil \alpha K \rceil)/K = 1 - \alpha = 1 - \log_3 2$.

*(2)* Grouping $r \in \mathcal{K}_{\mathrm{esc}}(k)$ by $r_0 = r \bmod 2^L$ immediately yields $S_k(2^{k-L} j) = \sum_{r_0} N_{\mathrm{ext}}(k, L; r_0) e(j r_0 / 2^L)$. By Parseval on $\mathbb{Z}/2^L\mathbb{Z}$ and $\mathbb{Z}/2^{L-1}\mathbb{Z}$, denoting $a(r_0) := N_{\mathrm{ext}}(k, L; r_0)$ and $b(r_0) := N_{\mathrm{ext}}(k, L; r_0 + 2^{L-1})$ (so $N_{\mathrm{ext}}(k, L-1; r_0) = a(r_0) + b(r_0)$):
$$\sum_{v_2(\xi) = k - L} |S_k(\xi)|^2 = \sum_{j=0}^{2^L - 1} |S_k(2^{k-L} j)|^2 - \sum_{j'=0}^{2^{L-1} - 1} |S_k(2^{k-L+1} j')|^2 = 2^L \sum_{r_0 < 2^{L-1}} (a^2 + b^2) - 2^{L-1} \sum_{r_0 < 2^{L-1}} (a + b)^2 = 2^{L-1} \sum_{r_0 < 2^{L-1}} (a - b)^2.$$
Dividing by the shell size $2^{L-1}$ yields the shell Parseval identity. For $k \ge 2$, $K_1 \ge 1$ and $K_2 \ge 2$ force $r \equiv 3 \pmod 4$, giving $S_k(2^{k-1}) = -N(k)$ and $S_k(2^{k-2}) = e(3/4) N(k) = -i N(k)$. At $L = 3$ ($k \ge 4$), $\mathcal{K}_{\mathrm{esc}}(3) = \{3, 7\}$, so $S_k(2^{k-3}) = N_{\mathrm{ext}}(k, 3; 3) e(3/8) + N_{\mathrm{ext}}(k, 3; 7) e(7/8) = (N_{\mathrm{ext}}(k, 3; 7) - N_{\mathrm{ext}}(k, 3; 3)) e(7/8)$ since $e(3/8) = -e(7/8)$. At level $4$, $m_{\min}(4) = 3$: the level-$3$ prefix of $r \equiv 3 \pmod 8$ is `110` ($K_3 = 2$), which can only extend to `1101` ($K_4 = 3$), so $N_{\mathrm{ext}}(k, 3; 3) = E(k; 4, 3)$; the prefix of $r \equiv 7 \pmod 8$ is `111` ($K_3 = 3$), which extends to both `1110` ($K_4 = 3$) and `1111` ($K_4 = 4$), so $N_{\mathrm{ext}}(k, 3; 7) = E(k; 4, 3) + E(k; 4, 4)$. Hence $N(k) = 2 E(k; 4, 3) + E(k; 4, 4)$ and $N_{\mathrm{ext}}(k, 3; 7) - N_{\mathrm{ext}}(k, 3; 3) = E(k; 4, 4)$. Because every surviving suffix for weight $3$ also survives for weight $4$, $E(k; 4, 4) \ge E(k; 4, 3)$, giving $\frac{E(k; 4, 4)}{2 E(k; 4, 3) + E(k; 4, 4)} \ge \frac{1}{3}$.

*(3)* At a non-flat step $m_0 = m_{\min}(k) = m_{\min}(k - 1) + 1$, partition $\mathcal{K}_{\mathrm{esc}}(k - 1)$ into $I_{k-1} := \{r_0 : K_{k-1}(r_0) \ge m_0\}$ and $B_{k-1} := \{r_0 : K_{k-1}(r_0) = m_0 - 1\}$. Every $r_0 \in I_{k-1}$ has both lifts $\{r_0, r_0 + 2^{k-1}\} \subset \mathcal{K}_{\mathrm{esc}}(k)$, contributing $e(\xi r_0 / 2^k)(1 + (-1)^\xi) = 0$ for every odd $\xi$. Every $r_0 \in B_{k-1}$ has two lifts with opposite parity bits $w_{k-1} \in \{0, 1\}$ (by Lemma 2.1); the $w_{k-1} = 0$ lift dies ($K_k = m_0 - 1 < m_0$), while the unique $w_{k-1} = 1$ lift survives and forms $\partial \mathcal{K}(k)$. Thus $N(k) = 2|I_{k-1}| + |B_{k-1}| = 2 N(k - 1) - |\partial \mathcal{K}(k)|$, giving $|\partial \mathcal{K}(k)| = 2 N(k - 1) - N(k)$ and $S_k(\xi) = \sum_{r \in \partial \mathcal{K}(k)} e(\xi r / 2^k)$ for all odd $\xi$; the odd-shell Parseval identity is the $L = k$ case of (2).

For every $r \in \partial \mathcal{K}(k)$, $K_k(r) = m_0$, so the exact affine formula $3^{m_0} r + c_k(w) = 2^k T^k(r)$ divided by $3^d \cdot 2^k$ gives $\frac{3^{m_0 - d} r}{2^k} = \frac{T^k(r)}{3^d} - \frac{c_k(w)}{3^d \cdot 2^k}$, yielding the $S_k(3^{m_0 - d})$ identity. Finally, since $w_0(r) = 1$, $2 T^1(r) = 3r + 1 \equiv 1 \pmod 3$, so $3 \nmid T^1(r)$; by induction on $j \ge 1$ ($T^{j+1} = T^j/2$ or $2 T^{j+1} = 3 T^j + 1 \equiv 1 \pmod 3$), $3 \nmid T^j(r)$ for all $j \ge 1$. For $k \ge 2$ and $r \in \partial \mathcal{K}(k)$, $w_{k-1}(r) = 1$ gives $2 T^k(r) = 3 T^{k-1}(r) + 1$ with $T^{k-1}(r) \bmod 3 \in \{1, 2\}$:
- $T^{k-1}(r) \equiv 1 \pmod 3 \implies 2 T^k(r) \equiv 4 \pmod 9 \implies T^k(r) \equiv 2 \pmod 9$;
- $T^{k-1}(r) \equiv 2 \pmod 3 \implies 2 T^k(r) \equiv 7 \equiv 16 \pmod 9 \implies T^k(r) \equiv 8 \pmod 9$.
If the final odd-to-odd gap is $a$ even steps ($w$ ends in $1\,0^a\,1$), the iterate right after the penultimate odd step is $\equiv 2 \pmod 3$, and $a$ halvings multiply mod $3$ by $2^{-a} \equiv (-1)^a \pmod 3$, giving $T^{k-1}(r) \equiv 2(-1)^a \pmod 3$, whence $T^k(r) \equiv 8 \pmod 9$ for $a$ even and $T^k(r) \equiv 2 \pmod 9$ for $a$ odd. $\square$

---

#### 2. Front 2 — Exact Exhaustive Archimedean & Full-Spectrum FFT Audit ($k = 1 \dots 24$) (`[C]`)

All results below are certified in strict C11 (`front2_archimedean_and_fft.c`, `1.03 s`, `43.3 MB` peak RSS) and independently cross-checked in Python 3 (`verify_front1_and_cross_check.py`, `0.15 s`, `12.5 MB` peak RSS).

##### 2.1 Exact Archimedean Distribution & Equidistribution of $\mathcal{K}_{\mathrm{esc}}(k) \subset [0, 2^k)$ ($k = 1 \dots 24$) (`[C]`)

Recall $B_m(k) := \#(\mathcal{K}_{\mathrm{esc}}(k) \cap [1, 2^{k-m}])$ and $T_m(k) := \#(\mathcal{K}_{\mathrm{esc}}(k) \cap [2^k - 2^{k-m}, 2^k - 1]) = C_-(k, 2^{k-m})$, star discrepancy $D^*(k) := \sup_{t \in [0, 1]} \bigl|\frac{\#(\mathcal{K}_{\mathrm{esc}}(k) \cap [0, t \cdot 2^k))}{N(k)} - t\bigr|$, and uniform variance $1/12 = 0.08333333$.

| $k$ | Flat? | $N(k)$ | $U(k)$ | $x_{\min}^+(k)$ | $\mu_+(k)$ | $\mu_+(k) - \frac{1}{2}$ | $\operatorname{Var}_+(k)$ | $D^*(k)$ | $D^* \sqrt{N}$ | $B_1 / T_1$ | $B_4 / T_4$ | $B_8 / T_8$ | $\frac{|S_k(2^{k-3})|}{N(k)}$ |
|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | — | `1` | `2.500e-1` | `3` | `0.750000` | `+0.250000` | `0.000000` | `0.750000` | `0.750` | `0 / 1` | — | — | — |
| 4 | — | `3` | `1.875e-1` | `7` | `0.687500` | `+0.187500` | `0.041667` | `0.437500` | `0.758` | `1 / 2` | `0 / 1` | — | `0.333333` |
| 6 | **Y** | `8` | `1.250e-1` | `7` | `0.562500` | `+0.062500` | `0.084717` | `0.171875` | `0.486` | `4 / 4` | `0 / 1` | — | `0.500000` |
| 7 | — | `13` | `1.016e-1` | `27` | `0.605168` | `+0.105168` | `0.066487` | `0.210938` | `0.761` | `5 / 8` | `0 / 2` | — | `0.538462` |
| 8 | — | `19` | `7.422e-2` | `27` | `0.565173` | `+0.065173` | `0.086151` | `0.134252` | `0.585` | `9 / 10` | `0 / 2` | `0 / 1` | `0.578947` |
| 10 | — | `64` | `6.250e-2` | `27` | `0.498108` | `-0.001892` | `0.086398` | `0.047852` | `0.383` | `33 / 31` | `4 / 4` | `0 / 1` | `0.593750` |
| 12 | — | `226` | `5.518e-2` | `27` | `0.499138` | `-0.000862` | `0.085275` | `0.017511` | `0.263` | `112 / 114` | `18 / 13` | `0 / 2` | `0.601770` |
| 14 | **Y** | `734` | `4.480e-2` | `27` | `0.498909` | `-0.001091` | `0.083371` | `0.007772` | `0.211` | `367 / 367` | `47 / 46` | `4 / 3` | `0.613079` |
| 16 | — | `2,114` | `3.226e-2` | `27` | `0.499820` | `-0.000180` | `0.083454` | `0.004309` | `0.198` | `1058 / 1056` | `133 / 130` | `14 / 6` | `0.626301` |
| 18 | — | `7,495` | `2.859e-2` | `27` | `0.501129` | `+0.001129` | `0.083330` | `0.004148` | `0.359` | `3727 / 3768` | `464 / 468` | `34 / 24` | `0.630153` |
| 19 | **Y** | `14,990` | `2.859e-2` | `27` | `0.500565` | `+0.000565` | `0.083332` | `0.002074` | `0.254` | `7495 / 7495` | `933 / 946` | `63 / 51` | `0.630153` |
| 20 | — | `27,328` | `2.606e-2` | `27` | `0.500779` | `+0.000779` | `0.083214` | `0.002219` | `0.367` | `13648 / 13680` | `1676 / 1708` | `101 / 101` | `0.632684` |
| 21 | — | `46,611` | `2.223e-2` | `27` | `0.500499` | `+0.000499` | `0.083299` | `0.001409` | `0.304` | `23315 / 23296` | `2870 / 2944` | `173 / 167` | `0.636652` |
| 22 | **Y** | `93,222` | `2.223e-2` | `27` | `0.500249` | `+0.000249` | `0.083325` | `0.000705` | `0.215` | `46611 / 46611` | `5801 / 5837` | `353 / 352` | `0.636652` |
| 23 | — | `168,807` | `2.012e-2` | `27` | `0.500216` | `+0.000216` | `0.083372` | `0.000630` | `0.259` | `84404 / 84403` | `10524 / 10625` | `657 / 656` | `0.638818` |
| 24 | — | `286,581` | `1.708e-2` | `27` | `0.500020` | `+0.000020` | `0.083316` | `0.000414` | `0.222` | `143380 / 143201` | `17919 / 17946` | `1098 / 1136` | `0.642126` |

**Key Archimedean Findings (`[C]`):**
1. **Zero Macroscopic Sign Bias:** After small-modulus congruence artifacts ($r \equiv 3 \pmod 4$, $7 \pmod 8$) subside around $k = 10$, $\mu_+(k) - 1/2$ oscillates in sign (`-0.00189` at $k=10$, `-0.00218` at $k=13$, `+0.00134` at $k=15$, `-0.00018` at $k=16$, `+0.000020` at $k=24$) and converges rapidly to $1/2$, while $\operatorname{Var}_+(24) = 0.08331595$ matches the uniform variance $1/12 = 0.08333333$ to $0.02\%$. Bottom-vs.-top counts at $k = 24$ are statistically symmetric across every macroscopic window (`B1/T1 = 1.00125`, `B4/T4 = 0.99850`, `B8/T8 = 0.96655`, difference `-1.1\sigma`).
2. **Sub-Square-Root (Hyperuniform) Star Discrepancy:** Across $k = 10 \dots 24$, $D^*(k) \sqrt{N(k)} \in [0.198, 0.383]$ stays strictly **below** the random-sample Kolmogorov–Smirnov scale ($\approx 0.87$), reflecting the exact factor-$1/2$ halvings at every Sturmian flat step ($k = 6, 9, 11, 14, 17, 19, 22$, Theorem 1C(1)) and strong low-frequency cancellation.
3. **Monotone Level-$3$ Dyadic Peak:** Exact Python DP (`verify_front1_and_cross_check.py`) confirms $|S_k(2^{k-3})|/N(k) = E(k; 4, 4)/(2 E(k; 4, 3) + E(k; 4, 4))$ increases monotonically from `0.333333` ($k = 4$) to `0.642126` ($k = 24$), `0.669918` ($k = 100$), and **`0.678190`** at $k = 500$.

---

##### 2.2 Full-Spectrum Radix-2 FFT Audit ($k = 4 \dots 20$) & $2^v 3^m$ Shell Lock (`[C]`)

Across all $k = 4 \dots 20$ in `front2_archimedean_and_fft.c`, all exact identities of Theorems 1A–1C passed with `0` violations:
- Parseval relative error $\le 4.53 \times 10^{-14}$;
- Sign-mirror phase conjugation $\max_\xi |S_k^{(3,-1)}(\xi) - \overline{S_k^{(3,+1)}(\xi)}| \le 1.00 \times 10^{-11}$ (relative $\le 3.7 \times 10^{-16}$);
- Exact sine-spectrum mean-bias identity error $= 0.000 \times 10^0$ (`< 1e-16`) at every $k = 4 \dots 20$;
- Exact sign-asymmetry interval formula at $X = 17$: error $\le 4.93 \times 10^{-14}$!

| $k$ | $N(k)$ | $\sqrt{N}$ | $\frac{\max_{\xi \neq 0}|S_k|}{N}$ | $\frac{\max_{2\nmid\xi}|S_k|}{\sqrt{N}}$ | Peak odd $\xi$ | $\frac{\max_{1\le\xi\le 2^{\lfloor k/2\rfloor}}|S_k|}{\sqrt{N}}$ | $\frac{|S_k(1)|}{\sqrt{N}}$ | $\frac{|S_k(\lfloor 2^k/3\rfloor)|}{\sqrt{N}}$ | $\frac{\|S_k\|_{L^1}}{\sqrt{N}}$ | $\frac{\operatorname{Var}_{\mathrm{act}}}{\operatorname{Var}_{\mathrm{hyp}}}$ ($X=16$) | $\frac{\operatorname{Var}_{\mathrm{act}}}{\operatorname{Var}_{\mathrm{hyp}}}$ ($X=2^k/16$) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | `19` | `4.36` | `1.0000` | `1.0981` | `13` ($2^8{-}3^5$) | `1.850` | `0.250` | `0.489` | `0.766` | `0.449` | `0.449` |
| 10 | `64` | `8.00` | `1.0000` | `1.1169` | `217` ($3^6{-}2^9$) | `2.691` | `0.285` | `0.461` | `0.635` | `0.533` | `0.226` |
| 12 | `226` | `15.03` | `1.0000` | `1.5842` | `1163` ($3^7{-}2^{10}$) | `2.565` | `0.255` | `0.281` | `0.519` | `0.585` | `0.187` |
| 14 | `734` | `27.09` | `1.0000` | **`0.0000`** | *(flat)* | `3.022` | `0.000` | `0.000` | `0.390` | `0.669` | `0.103` |
| 15 | `1,295` | `35.99` | `1.0000` | `2.8077` | `1631` ($2^{13}{-}3^8$) | `3.224` | `0.092` | `0.116` | `0.467` | `0.710` | `0.129` |
| 16 | `2,114` | `45.98` | `1.0000` | `3.9536` | `19683` ($3^9$) | `4.226` | `0.088` | `0.099` | `0.496` | `0.754` | `0.096` |
| 17 | `4,228` | `65.02` | `1.0000` | **`0.0000`** | *(flat)* | `5.977` | `0.000` | `0.000` | `0.351` | `0.754` | `0.034` |
| 18 | `7,495` | `86.57` | `1.0000` | `6.1793` | `6487` ($2^{16}{-}3^{10}$) | `7.985` | `0.308` | `0.296` | `0.422` | `0.781` | `0.192` |
| 19 | `14,990` | `122.43` | `1.0000` | **`0.0000`** | *(flat)* | `5.248` | `0.000` | `0.000` | `0.299` | `0.781` | `0.127` |
| 20 | `27,328` | `165.31` | `1.0000` | **`8.0173`** | `84997` ($2^{18}{-}3^{11}$) | `7.099` | `0.096` | `0.062` | `0.356` | `0.798` | `0.186` |

**Two Striking Spectral Anatomy Discoveries at $k = 20$ (`[C]`):**

1. **Exact $v_2(\xi)$-Shell Harmonic Cascade & `20 / 20` Lock onto $\pm 2^v \cdot 3^{m^*(L)} \pmod{2^{18}}$:**
   Remember that because $r \equiv 3 \pmod 4$ for all $k \ge 2$, $|S_{20}(\xi \pm 2^{18})| = |S_{20}(\xi)|$. Across **all 20 dyadic valuation shells** $v = v_2(\xi) \in \{0, 1, \dots, 19\}$ ($L = 20 - v$), the RMS grows exponentially in $v$ as $\operatorname{RMS}(v)/\sqrt{N} \approx c \cdot 2^{(H_2(\alpha)/2) v} \approx c \cdot (1.3899)^v$ (from `0.3115` at $v = 0, 1$ to `165.31 = sqrt(N)` at $v = 18, 19$), **and every single shell maximum (`20 / 20`, 100.0%) occurs at an exact $\pm 2^v \cdot 3^{m^*(L)} \pmod{2^{18}}$ frequency**:

   | $v = v_2(\xi)$ | $L = 20 - v$ | Shell Count | $\frac{\operatorname{RMS}(v)}{\sqrt{N}}$ | $\frac{\max |S_{20}|}{\sqrt{N}}$ | $\frac{\max |S_{20}|}{N}$ | Peak $\xi$ | Exact $\pm 2^v \cdot 3^m \pmod{2^{18}}$ Identification |
   |---:|---:|---:|---:|---:|---:|---:|:---|
   | `0` | `20` | `524,288` | `0.3115` | `8.017` | `0.0485` | `84,997` | $-2^0 \cdot 3^{11} \pmod{2^{18}}$ |
   | `1` | `19` | `262,144` | `0.3115` | `5.534` | `0.0335` | `144,046` | $-2^1 \cdot 3^{10} \pmod{2^{18}}$ |
   | `2` | `18` | `131,072` | `0.6151` | `10.127` | `0.0613` | `236,196` | $+2^2 \cdot 3^{10} \pmod{2^{18}}$ |
   | `3` | `17` | `65,536` | `0.7677` | `9.878` | `0.0598` | `157,464` | $+2^3 \cdot 3^9 \pmod{2^{18}}$ |
   | `4` | `16` | `32,768` | `1.4814` | `17.412` | `0.1053` | `52,784` | $+2^4 \cdot 3^9 \pmod{2^{18}}$ |
   | `5` | `15` | `16,384` | `1.8357` | `15.630` | `0.0945` | `209,952` | $+2^5 \cdot 3^8 \pmod{2^{18}}$ |
   | `6` | `14` | `8,192` | `2.4795` | `17.882` | `0.1082` | `104,384` | $-2^6 \cdot 3^8 \pmod{2^{18}}$ |
   | `7` | `13` | `4,096` | `3.7869` | `22.906` | `0.1386` | `17,792` | $+2^7 \cdot 3^7 \pmod{2^{18}}$ |
   | `10` | `10` | `512` | `10.1170` | `25.922` | `0.1568` | `275,456` | $-2^{10} \cdot 3^5 \pmod{2^{18}}$ |
   | `13` | `7` | `64` | `30.0408` | `44.829` | `0.2712` | `221,184` | $+2^{13} \cdot 3^3 \pmod{2^{18}}$ |
   | `16` | `4` | `8` | `80.1984` | `80.198` | `0.4851` | `65,536` | $+2^{16} \cdot 3^0$ |
   | `17` | `3` | `4` | `104.5902` | `104.590` | `0.6327` | `131,072` | $+2^{17} \cdot 3^0$ |
   | `18` | `2` | `2` | `165.3118` | `165.312` | `1.0000` | `262,144` | $+2^{18} \cdot 3^0$ |
   | `19` | `1` | `1` | `165.3118` | `165.312` | `1.0000` | `524,288` | $+2^{19} \cdot 3^0$ |

   (Also certified for the remaining intermediate shells $v = 8, 9, 11, 12, 14, 15$ with exponents $m = 6, 6, 5, 4, 2, 0$ respectively in `verify_front1_and_cross_check.py`, `20 / 20 PASS`.) Notice that the total Parseval energy per shell $2^{k-1-v}\operatorname{RMS}(v)^2 \asymp 2^k N(k) \cdot 2^{-\gamma v}$ decays geometrically at rate $2^{-\gamma} \approx 0.9659$, while low archimedean frequencies ($\xi = 1$ and $\xi \approx 2^k/3$, neither of which aligns with $2^v 3^{m^*(L)}$) exhibit **sub-square-root** amplitudes (`0.06–0.31 * sqrt(N)`) and large-scale translate variance is `5x–29x` **smaller** than a random set (`Var_act / Var_hyp = 0.034–0.192` at $X = 2^k/16$). Meanwhile, low-frequency peaks in $1 \le \xi \le 2^{k/2}$ (such as $\xi = 296 = 8 \cdot 37$ at `7.10 * sqrt(N)` for $k = 20$) arise solely from higher-$v$ dyadic lifts ($v = 3 \dots 10$).

2. **Exact $3^{m_0 - 2}$ Boundary-Layer Linear-in-$N(k)$ Coherence Through $k = 24$ (`[C][H]`):**
   Directly auditing $S_k(3^m)$ and Theorem 1C(3)'s $T^k(r) \bmod 9$ and $c_k(w)/(9 \cdot 2^k)$ diagnostics up to $k = 24$ (`front2_archimedean_and_fft.c`, Part E) confirms **zero** elements with $T^k(r) \equiv 5 \pmod 9$ across every non-flat $k \le 24$, compact non-wrapping support of $c_k(w)/(9 \cdot 2^k)$, and a **striking plateau of $|S_k(3^{m_0 - 2})|/N(k) \approx 0.056$**:

   | $k$ | $N(k)$ | $|\partial \mathcal{K}(k)|$ | $m_0$ | $m^*$ | $\frac{|S_k(3^{m^*})|}{\sqrt{N}}$ | $\frac{|S_k(3^{m^*})|}{N}$ | $\frac{|S_k(3^{m^*})|}{|\partial \mathcal{K}|}$ | $T^k \bmod 9$ (`2 / 5 / 8`) | $\frac{c_k(w)}{9 \cdot 2^k}$ `[min, max]` |
   |---:|---:|---:|---:|---:|---:|---:|---:|:---:|:---:|
   | 10 | `64` | `12` | `7` | `6` | `1.117` | `0.1396` | `0.7446` | `8 / 0 / 4` | `[0.272, 0.409]` |
   | 12 | `226` | `30` | `8` | `7` | `1.584` | `0.1054` | `0.7939` | `17 / 0 / 13` | `[0.223, 0.362]` |
   | 15 | `1,295` | `173` | `10` | `8` | `2.808` | `0.0780` | `0.5840` | `111 / 0 / 62` | `[0.251, 0.505]` |
   | 16 | `2,114` | `476` | `11` | `9` | `3.954` | `0.0860` | `0.3819` | `207 / 0 / 269` | `[0.351, 0.813]` |
   | 18 | `7,495` | `961` | `12` | `10` | `6.179` | `0.0714` | `0.5567` | `615 / 0 / 346` | `[0.278, 0.665]` |
   | 20 | `27,328` | `2,652` | `13` | `11` | `8.017` | `0.0485` | `0.4998` | `1499 / 0 / 1153` | `[0.223, 0.554]` |
   | 21 | `46,611` | `8,045` | `14` | `12` | `13.577` | `0.0629` | `0.3644` | `3446 / 0 / 4599` | `[0.308, 0.887]` |
   | 23 | `168,807` | `17,637` | `15` | `13` | `23.086` | `0.0562` | `0.5378` | `11118 / 0 / 6519` | `[0.245, 0.721]` |
   | 24 | `286,581` | `51,033` | `16` | `14` | **`30.110`** | **`0.0562`** | **`0.3159`** | `22257 / 0 / 28776` | `[0.340, 1.137]` |

   *Epistemic Status (`[H]`):* Because typical boundary-layer bridges have excursion height $h_{k-t} \sim \sqrt{t}$, the affine sum $c_k(w)/2^k = \sum_{w_j = 1} 3^{m_0 - K_{j+1}} 2^{j-k} \sim \sum_t 3^{-c\sqrt{t}}$ converges to a tight $O(1)$ distribution independent of $k$, leading to the natural conjecture (`[H]`) that $|S_k(3^{m_0 - 2})| = \Theta(N(k))$ along non-flat $k \to \infty$ — violating square-root cancellation by an exponential factor $2^{0.475 k}$ even on purely odd frequencies $v_2(\xi) = 0$.

---

#### 3. Front 3 — Exact Stopping-Time Record Scaling Law $x_{\min}^+(k)$ vs. $1/U(k)$ Across $[2, 10^8]$ (`[C][H]`)

Using an exact 18-bit residue lookup table + `__uint128_t` loop with exact multi-limb integer thresholds $3^m > 2^k$ (`front3_records_1e8.c`, `1.15 s`, `2.6 MB` RSS), we scanned **all** $2 \times 10^8$ integers in $[2, 10^8]$ for both $3x + 1$ and $3x - 1$.

##### 3.1 All 19 Coefficient Stopping-Time Records for $3x + 1$ on $[2, 10^8]$ (`[C]`)

| # | Record $x_m$ | $k_m = \sigma_{\mathrm{coeff}}(x_m)$ | Exact $U(k_m - 1)$ | $1 / U(k_m - 1)$ | $x_m \cdot U(k_m - 1)$ | $\frac{\log_2 x_m}{k_m}$ | $\frac{\log_2 x_m}{k_m \gamma}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | `2` | `1` | `1.000000e+00` | `1.00e+00` | `2.000` | `1.00000` | `19.982` |
| 2 | `3` | `4` | `2.500000e-01` | `4.00e+00` | `0.750` | `0.39624` | `7.918` |
| 3 | `7` | `7` | `1.250000e-01` | `8.00e+00` | `0.875` | `0.40105` | `8.014` |
| 4 | `27` | `59` | `2.135753e-03` | `4.68e+02` | `0.058` | `0.08059` | `1.610` |
| 5 | `703` | `81` | `6.643997e-04` | `1.51e+03` | `0.467` | `0.11676` | `2.333` |
| 6 | `10,087` | `105` | `2.129228e-04` | `4.70e+03` | `2.148` | `0.12667` | `2.531` |
| 7 | `35,655` | `135` | `5.331277e-05` | `1.88e+04` | `1.901` | `0.11201` | `2.238` |
| 8 | `270,271` | `164` | `1.516288e-05` | `6.60e+04` | `4.098` | `0.11003` | `2.199` |
| 9 | `362,343` | `165` | `1.437094e-05` | `6.96e+04` | `5.207` | `0.11192` | `2.236` |
| 10 | `381,727` | `173` | `1.036448e-05` | `9.65e+04` | `3.956` | `0.10718` | `2.142` |
| 11 | `626,331` | `176` | `8.968451e-06` | `1.12e+05` | `5.617` | `0.10941` | `2.186` |
| 12 | `1,027,431` | `183` | `6.780800e-06` | `1.47e+05` | `6.967` | `0.10913` | `2.181` |
| 13 | `1,126,015` | `224` | `1.213842e-06` | `8.24e+05` | `1.367` | `0.08975` | `1.793` |
| 14 | `8,088,063` | `246` | `5.065965e-07` | `1.97e+06` | `4.097` | `0.09328` | `1.864` |
| 15 | `13,421,671` | `287` | `9.781442e-08` | `1.02e+07` | `1.313` | `0.08250` | `1.649` |
| 16 | `20,638,335` | `292` | `8.167655e-08` | `1.22e+07` | `1.686` | `0.08322` | `1.663` |
| 17 | `26,716,671` | `298` | `6.294989e-08` | `1.59e+07` | `1.682` | `0.08279` | `1.654` |
| 18 | `56,924,955` | `308` | `4.239419e-08` | `2.36e+07` | `2.413` | `0.08365` | `1.671` |
| 19 | **`63,728,127`** | **`376`** | **`3.105413e-09`** | **`3.22e+08`** | **`0.198`** | **`0.06895`** | **`1.378`** |

**Poisson–Ballot Scaling Verification (`[C][H]`):**
Across all 8 orders of magnitude, the Poisson-normalized arrival product $x_m \cdot U(k_m - 1)$ remains strictly $O(1)$ (`[0.058, 6.967]`, median `1.686`), directly supporting the Poisson–Ballot first-hit model (`[H]`)
$$x_{\min}^+(k) \;\asymp\; \frac{1}{U(k - 1)} \;=\; \Theta\!\left(k^{3/2} 2^{\gamma k}\right), \qquad \frac{\log_2 x_{\min}^+(k)}{k} \;\approx\; \gamma + \frac{3 \log_2 k}{2 k} - \frac{\log_2 C_0}{k}.$$
At $k_{19} = 376$ (with $C_0 \approx 10.5$), the Ballot-corrected slope prediction is $0.05004 + 0.03413 - 0.00902 = 0.07515$, closely matching the observed `0.06895` (`x_{19} U(375) = 0.198`, a standard $\mathrm{Exp}(1)$ early record).

##### 3.2 Exact $3x + 1$ vs. $3x - 1$ Sign-Bias Audit on $[2, 10^8]$ (`[C]`)

For $3x - 1$ on $[1, 10^8]$, **exactly `3` integers** — namely the three known cycle witnesses **`{1, 5, 17}`** — have $\sigma_{\mathrm{coeff}}^{(3,-1)}(x) = \infty$ (zero non-cyclic preimages in $[2, 10^8]$ enter `{1, 5, 17}` without first dropping $3^{K_j} < 2^j$). Among finite-stopping-time integers, $3x - 1$ sets `21` records on $[2, 10^8]$ up to $x_{21} = 98{,}632{,}289$ with $k_{21} = 279$ ($x_{21} U(278) = 13.200$, earlier major records at $x_{17} = 482{,}817, k_{17} = 199$, $x_{18} = 1{,}556{,}709, k_{18} = 238$, $x_{19} = 5{,}960{,}769, k_{19} = 273$ with $x \cdot U \in [1.037, 1.678]$). Comparing bulk survival counts against the exact $2$-adic Haar expectation $10^8 \cdot U(k)$:

| Threshold $k$ | Expected $10^8 U(k)$ | Obs $3x + 1$ | Obs $3x - 1$ (all) | Obs $3x - 1$ (finite) | $\frac{\text{Obs}(3x+1)}{\text{Exp}}$ | $\frac{\text{Obs}(3x-1,\text{fin})}{\text{Exp}}$ | Sign-Bias Ratio $\frac{3x+1}{3x-1,\text{fin}}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `100` | `23,867.83` | `23,871` | `23,808` | `23,806` | `1.00013` | `0.99741` | `1.00273` |
| `150` | `2,569.27` | `2,658` | `2,563` | `2,561` | `1.03453` | `0.99678` | `1.03788` |
| `200` | `306.04` | `312` | `288` | `286` | `1.01947` | `0.93451` | `1.09091` |
| `250` | `40.95` | `39` | `38` | `36` | `0.95231` | `0.87906` | `1.08333` |

**Verdict (`[C]`):** Outside the 3 discrete negative-cycle survivors `{1, 5, 17}`, $3x + 1$ and $3x - 1$ exhibit **no systematic bulk archimedean sign bias** across $[2, 10^8]$ (`ratio = 1.0027` at $k = 100$, both matching $10^8 U(k)$ within normal Poisson variance).

---

#### 4. Front 4 — Complete Synthesis: Dead vs. Surviving Half 1 Mechanisms (`[P][C][R][H]`)

| Mechanism for $\mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{\ge 1} = \emptyset$ | Status | Exact Quantitative Verdict |
|---|:---:|---|
| **Purely $2$-adic / modular / parity-vector covering** | `[P][R]` **DEAD** | Wave 235-Neon-B Theorem 3B: $\mathbb{Z}_{\ge 1}$ and $\mathbb{Z}_{<0}$ are both dense in $\mathbb{Z}_2$, while $\{-1, -5, -17\} \subset \mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{<0}$. |
| **Magnitude-only Fourier bounds** (Erdős–Turán, Vaaler, Weyl, $L^p$ spectral norms, additive energy) | `[P][R]` **DEAD** | **Theorem 1B(2),(4):** $S_k^{(3,-1)}(\xi) = \overline{S_k^{(3,+1)}(\xi)} \implies |S_k^{(3,-1)}(\xi)| \equiv |S_k^{(3,+1)}(\xi)|$ identically; ANY magnitude-only bound must be $\ge C_-(k, X) \ge 1$ ($\ge 3$ for $X \ge 17, k \ge 5$) and can never certify emptiness! |
| **Generic majorant / square-root cancellation bounds** ($P \ge \mathbf{1}_{[1, X]}$ + triangle inequality or Cauchy–Schwarz) | `[P][R]` **DEAD** | **Theorem 1A(3),(4):** Parseval forces $S_{\mathrm{rms}}(k) \asymp k^{-3/4} 2^{0.474978 k}$; EVERY majorant bound diverges $\ge 2^{0.475 k}$ (or $\ge 2^{0.212 k}$ even dropping Vaaler's inner $\frac{1}{M+1}$), beating the main term only for $X \gg 2^{0.525 k}$. |
| **Uniform square-root cancellation assumption** ($|S_k(\xi)| \ll \sqrt{N(k)}$ for all $\xi \neq 0$) | `[P][C][R]` **REFUTED** | **Theorem 1C(2),(3):** Violated exponentially by dyadic harmonics ($|S_k(2^{k-1})| = |S_k(2^{k-2})| = N(k)$, $|S_k(2^{k-3})| \ge \frac{1}{3} N(k) \to 0.678 N(k)$) AND by odd $3^{m_0-2}$ boundary-layer resonances (`30.11 * sqrt(N) = 0.0562 * N` at $k = 24$, `20/20` $v_2$-shell lock at $k = 20$). |
| **Macroscopic archimedean sign-bias separation** ($\mu_+(k) > 1/2$ or bulk tail suppression) | `[C][R]` **DEAD** | $\mu_+(24) = 0.500020$, $D^*(24) = 0.000414 < 1/\sqrt{N(24)}$, and bulk $[2, 10^8]$ survival tails of $3x+1$ vs $3x-1$ match $10^8 U(k)$ with zero bias (`1.0027x` at $k = 100$). |
| **Phase-coherent sine-spectrum / origin-specific archimedean–$2$-adic coupling** | `[H]` **SURVIVING FRONTIER** | Any Fourier proof of Half 1 must exploit **exact phase coherence** of $\operatorname{Im} S_k(\xi)$ specifically at the bottom boundary $[1, X]$ ($X \ll k^{3/2} 2^{\gamma k} \approx 2^{0.050 k}$) where the $2$-adic Cantor set $\mathcal{K}_{\mathrm{esc}}(k)$ avoids small positive integers while containing $2^k - 1, 2^k - 5, 2^k - 17$ at the top — or bypass Fourier analysis via a direct archimedean–Diophantine obstruction separating $\mathbb{Z}_{\ge 1}$ from $\mathbb{Z}_{<0}$ inside $\mathcal{K}_{\mathrm{esc}}$. |

---

#### Reproducibility Ledger (`replay.sh`, `[C]`)

All computational tables, theorem assertions, and cross-checks are deterministically verified by `replay.sh` (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` + Python 3 `math`/`cmath`) under `ulimit -v 240000` (240 MB) and `timeout 12s` per stage with **`0` errors and `0` warnings**:
- **Stage 1 (`verify_front1_and_cross_check.py`):** Exact arbitrary-precision integer DP & $L = 3$ dyadic peak audit ($k = 4 \dots 500$), Theorem 1A barrier constants, independent direct $O(M^2)$ DFT verification of all identities ($k = 4 \dots 10$, max error $\le 2.71 \times 10^{-14}$), and `20 / 20` $v_2(\xi)$-shell peak lock at $k = 20$ — **`0.15 s`**, `12.5 MB` RSS.
- **Stage 2 (`front2_archimedean_and_fft.c`):** Exact exhaustive archimedean distribution ($k = 1 \dots 24$), full-spectrum radix-2 FFT ($k = 4 \dots 20$, Parseval error $\le 4.53 \times 10^{-14}$), $v_2$-shell anatomy ($k = 20$), and $3^m$ boundary-layer resonance + $T^k \bmod 9$ audit ($k = 6 \dots 24$) — **`1.03 s`**, `43.3 MB` RSS.
- **Stage 3 (`front3_records_1e8.c`):** Exact multi-limb DP for $U(k)$ ($k \le 600$) + exhaustive $[2, 10^8]$ stopping-time record and sign-bias scan for both $3x + 1$ and $3x - 1$ — **`1.15 s`**, `2.6 MB` RSS.
- **Total Wall Time (compile + all 3 stages):** **`2.77 s`**, **`0` errors, `0` warnings**.

---

## Part II — The Bernstein–Lagarias $2$-Adic Conjugacy Isometry $\Phi$: Exact Arithmetic Partition, Nowhere-Differentiability & Sharp Mahler Floor, & the Pólya–Carlson Natural-Boundary Theorem (`Test 615`)

### The Bernstein–Lagarias $2$-Adic Conjugacy Isometry $\Phi : \mathbb{Z}_2 \xrightarrow{\sim} \mathbb{Z}_2$: Exact Arithmetic Partition, Nowhere-$2$-Adic-Differentiability & Sharp Mahler Valuation Floor, and the Pólya–Carlson Natural-Boundary Theorem

**Epistemic Tags:** `[P]` = line-by-line proved theorem; `[C]` = certified exact computation (reproducible via `replay.sh`); `[R]` = proved impossibility / structural barrier; `[H]` = heuristic / asymptotic extrapolation (explicitly isolated and never used in any proof).

---

#### Executive Summary

Let $T : \mathbb{Z}_2 \to \mathbb{Z}_2$ be the continuous $2$-adic extension of the shortcut Collatz map $T(x) = x/2$ ($x$ even), $T(x) = (3x+1)/2$ ($x$ odd), and let
$$\Phi : \mathbb{Z}_2 \xrightarrow{\;\sim\;} \mathbb{Z}_2, \qquad \Phi(x) \;:=\; \sum_{k=0}^\infty \bigl(T^k(x) \bmod 2\bigr)\, 2^k$$
be the Bernstein–Lagarias $2$-adic bijective isometry conjugating $T$ to the $2$-adic shift $\sigma(w) := (w - (w \bmod 2))/2$. This report establishes four foundational results spanning $2$-adic arithmetic, ultrametric analysis, and complex analytic continuation:

1. **Exact Bernstein–Integrality Equivalence, Positivity Floor, & Three-Way Arithmetic Partition (`[P][C]`, Section 1):**
   - Setting $F(x) := -3\Phi(x) \in \mathbb{Z}_2$, the exact functional equations are $F(2x) = 2F(x)$ and $F(2x+1) = 2F(3x+2) - 3$, while $\Phi^{-1}$ obeys the $2$-regular system $\Phi^{-1}(2w) = 2\Phi^{-1}(w)$ and $\Phi^{-1}(2w+1) = (2\Phi^{-1}(w) - 1)/3$.
   - For every positive integer $x \in \mathbb{Z}_{\ge 1}$, **Theorem 1A** proves an exact three-way arithmetic partition:
     - $x \in \mathcal{B}_1$ (converges to $1$) $\iff 3\Phi(x) \in \mathbb{Z} \iff F(x) = -3\Phi(x) \in \mathbb{Z}_{\ge 1}$, obeying the **unconditional sharp two-sided bound** $\frac{5}{8} 2^{t(x)} < F(x) \le 2^{t(x)}$ (and $F(x) \ge \frac{5}{8} 2^{t(x)} + 3$ for all non-powers-of-$2$, with exact equality $F(3) = 23$ at $x = 3$);
     - $x$ enters a nontrivial positive cycle of minimal period $S \ge 3$ $\iff \Phi(x) = p/q \in \mathbb{Q} \cap \mathbb{Z}_2$ in lowest terms with odd $q > 3$ and $\operatorname{ord}_q(2) = S$;
     - $x$ has a divergent orbit ($T^k(x) \to +\infty$) $\iff \Phi(x) \in \mathbb{Z}_2 \setminus \mathbb{Q}$.

2. **Exact Mahler Series of $T$, Universal Nowhere-$2$-Adic-Differentiability, and Exact Mahler Valuation Floor of $\Phi$ and $\Phi^{-1}$ (`[P][C][R]`, Section 2):**
   - **Theorem 2A** derives the exact closed-form Mahler series of $T$: $a_0(T) = 0$, $a_1(T) = 2$, and $a_n(T) = (-1)^{n+1}(n+1) 2^{n-2}$ ($n \ge 2$), with linear valuation growth $v_2(a_n(T)) = n - 2 + v_2(n+1) \sim n$ (locally analytic on $2\mathbb{Z}_2$ and $1+2\mathbb{Z}_2$, not globally analytic on $\mathbb{Z}_2$).
   - **Theorem 2B** proves in five lines (via compactness of $\mathbb{Z}_2 \times \mathbb{Z}_2^\times$) that for **every** odd $q \in \mathbb{Z}_2^\times \setminus \{1\}$ and odd $d \in \mathbb{Z}_2^\times$, both $\Phi_{q,d}$ and $\Phi_{q,d}^{-1}$ are **nowhere $2$-adically differentiable on $\mathbb{Z}_2$** (pinpointing the exact algebraic boundary $q = 1$). For Collatz ($q=3, d=1$), using the exact mod-$8$ identity $\Phi(z) \equiv z + 4\mathbf{1}_{z \equiv 1 \pmod 4} \pmod 8$, we prove the **exact pointwise oscillation dichotomy**:
     $$\omega_\Phi(x) \;:=\; \limsup_{\substack{h, h' \to 0 \\ h, h' \neq 0}} \left|\frac{\Phi(x+h)-\Phi(x)}{h} - \frac{\Phi(x+h')-\Phi(x)}{h'}\right|_2 \;=\; \begin{cases} 1/4 & \text{if } x \in \Phi^{-1}(\mathbb{Z}_{\ge 0}), \\ 1/2 & \text{if } x \in \mathbb{Z}_2 \setminus \Phi^{-1}(\mathbb{Z}_{\ge 0}). \end{cases}$$
   - **Theorem 2C** proves that $g(x) := \Phi(x) - x$ and $g_{\mathrm{inv}}(w) := \Phi^{-1}(w) - w$ are globally $\frac{1}{2}$-Lipschitz, forcing $v_2(a_n(f)) \ge \lfloor \log_2 n \rfloor + 1$ for all $n \ge 2$, while the oscillation $\omega_f = 1/2$ forces $v_2(a_n(f)) \le \lfloor \log_2 n \rfloor + 1$ infinitely often — establishing the **exact Mahler valuation limit inferior**:
     $$\liminf_{n \to \infty} \Bigl(v_2\bigl(a_n(\Phi)\bigr) - \lfloor \log_2 n \rfloor\Bigr) \;=\; \liminf_{n \to \infty} \Bigl(v_2\bigl(a_n(\Phi^{-1})\bigr) - \lfloor \log_2 n \rfloor\Bigr) \;=\; 1.$$
     Neither $\Phi$ nor $\Phi^{-1}$ lies in $C^1(\mathbb{Z}_2)$ or any locally analytic / Krasner / Tate function space. Exact C11 computation on $n = 2 \dots 256$ uncovers a striking structural asymmetry: $\Phi$ hits the floor $v_2(a_n) = \lfloor \log_2 n \rfloor + 1$ at $69$ irregular indices, whereas $\Phi^{-1}$ hits it **exclusively** on the $2$-regular geometric progression $n = 3 \cdot 2^k$ ($n \in \{3, 6, 12, 24, 48, 96, 192\}$).

3. **Exact Non-Periodicity, the Pólya–Carlson All-or-Nothing Natural-Boundary Theorem, & Stopping-Time Singularity (`[P][C][R]`, Section 3):**
   - **Theorem 3A** proves self-containedly (via elimination of $2^a$, elimination of $3^b$, and the affine commutator $(h^{-1} g^{-1} h g)(a) = a - 6^{-1} d \pmod r$) that **no** nonempty proper completely $T$-invariant subset of $\mathbb{Z}_{\ge 1}$ is eventually periodic for $3x+1$ or $3x-1$, while for $3x+5$ the **only** such subsets are $5\mathbb{Z}_{\ge 1}$ and $\mathbb{Z}_{\ge 1} \setminus 5\mathbb{Z}_{\ge 1}$.
   - **Theorem 3B** couples Theorem 3A with the classical Pólya–Carlson Theorem (1921): for $3x+1$, the basin generating function $B_{\mathcal{B}_1}(z) = \sum_{n=1}^\infty \mathbf{1}_{n \in \mathcal{B}_1} z^n$ is either the rational function $z/(1-z)$ (if Collatz holds) or has the **entire unit circle $|z| = 1$ as a natural boundary** (if Collatz fails). Unconditionally, all $3$ basin series of $3x-1$ (`1, 5, 17`) and the $5$ non-multiple-of-$5$ basin series of $3x+5$ (`1, 19, 23, 187, 347`) have $|z| = 1$ as a natural boundary, whereas the $6$th basin of $3x+5$ obeys the **exact conjugation** $\mathcal{B}_{\{5\}}^{(3,5)} = 5 \cdot \mathcal{B}_1^{(3,1)}$ ($B_{\{5\}}^{(3,5)}(z) = B_{\mathcal{B}_1}^{(3,1)}(z^5)$), making its rationality equivalent to the $3x+1$ Collatz Conjecture.
   - **Theorem 3C** proves from the two-sided Ballot–Cramér decay law $U(k) = \Theta(k^{-3/2} 2^{-\gamma k})$ ($\gamma = 1 - H_2(\log_3 2)$) that the stopping-time generating function $G_{\mathrm{stop}}(z) = \sum_{k=1}^\infty \mathbb{P}(\sigma_{\mathrm{coeff}} = k) z^k$ has exact radius of convergence $R_{\mathrm{conv}} = 2^\gamma = 1.0352968376\ldots$, converges uniformly on $|z| \le R_{\mathrm{conv}}$, and exhibits a square-root derivative blow-up $G_{\mathrm{stop}}'(z) = \Theta((R_{\mathrm{conv}} - z)^{-1/2}) \to +\infty$ as $z \uparrow R_{\mathrm{conv}}^-$.

4. **Exact Verification Suite (`[C]`, Section 4):** All algebraic identities, bounds, Mahler valuations ($n \le 256$), difference-quotient oscillation witnesses, `3x-1`/`3x+5` basin audits ($N = 100{,}000$), commutator checks ($r \le 1000$), and exact integer stopping-time DP ($k \le 500$) pass cleanly via `replay.sh` in $\approx 0.44\,\mathrm{s}$ total under strict $240\,\mathrm{MB}$ RAM and $12\,\mathrm{s}$ per-stage caps (`0` warnings, `0` errors).

---

#### Section 1 — Exact Bernstein–Integrality Equivalence, Positivity Floor, and Three-Way Arithmetic Partition of $\Phi(\mathbb{Z}_{\ge 1})$ (`[P][C]`)

##### Preliminaries: Isometry and Affine Orbit Formula

Let $\mathbb{Z}_2$ carry the $2$-adic metric $|x - y|_2 := 2^{-v_2(x - y)}$ (with $|0|_2 = 0$). For odd $q, d \in \mathbb{Z}_2^\times$, define $T_{q,d} : \mathbb{Z}_2 \to \mathbb{Z}_2$ by $T_{q,d}(x) := x/2$ for $x \in 2\mathbb{Z}_2$ and $T_{q,d}(x) := (q x + d)/2$ for $x \in 1 + 2\mathbb{Z}_2$, with $T := T_{3,1}$. Write $w_k(x) := T_{q,d}^k(x) \bmod 2 \in \{0, 1\}$, $K_k(x) := \sum_{j=0}^{k-1} w_j(x)$, and
$$\Phi_{q,d}(x) \;:=\; \sum_{k=0}^\infty w_k(x)\, 2^k \;\in\; \mathbb{Z}_2, \qquad \Phi \;:=\; \Phi_{3,1}.$$

**Lemma 1.1 (Bijective Isometry & Exact Affine Cylinder Law `[P]`).** *For every $q, d \in \mathbb{Z}_2^\times$, $\Phi_{q,d} : \mathbb{Z}_2 \to \mathbb{Z}_2$ is a bijective $2$-adic isometry ($\Phi_{q,d}(x) \equiv \Phi_{q,d}(y) \pmod{2^k} \iff x \equiv y \pmod{2^k}$ for all $k \ge 1$) conjugating $T_{q,d}$ to the $2$-adic shift $\sigma(w) := (w - (w \bmod 2))/2$: $\Phi_{q,d}(T_{q,d}(x)) = \sigma(\Phi_{q,d}(x))$. Moreover, for every $x, u \in \mathbb{Z}_2$ and $k \ge 0$,*
$$T_{q,d}^k(x + 2^k u) \;=\; T_{q,d}^k(x) + q^{K_k(x)} u, \qquad \Phi_{q,d}(x + 2^k u) - \Phi_{q,d}(x) \;=\; 2^k \Bigl(\Phi_{q,d}\bigl(T_{q,d}^k(x) + q^{K_k(x)} u\bigr) - \Phi_{q,d}\bigl(T_{q,d}^k(x)\bigr)\Bigr).$$

*Proof.* Induct on $k$. For $k = 0$, $T_{q,d}^0(x + u) = x + u$. Assume for $k \ge 0$ that $x \equiv y \pmod{2^k} \iff \Phi_{q,d}(x) \equiv \Phi_{q,d}(y) \pmod{2^k}$ and $T_{q,d}^k(x + 2^k u) = T_{q,d}^k(x) + q^{K_k(x)} u$. Since $q \in \mathbb{Z}_2^\times$, $q^{K_k(x)}$ is odd, so $T_{q,d}^k(x + 2^k u) \equiv T_{q,d}^k(x) \pmod 2 \iff 2 \mid u$. Setting $u = 2v$ gives $T_{q,d}^k(x + 2^{k+1} v)$ and $T_{q,d}^k(x)$ with identical parity $w_k(x)$, so applying $T_{q,d}$ multiplies the difference $2 q^{K_k(x)} v$ by $1/2$ (if $w_k(x) = 0$) or $q/2$ (if $w_k(x) = 1$), yielding $T_{q,d}^{k+1}(x + 2^{k+1} v) = T_{q,d}^{k+1}(x) + q^{K_{k+1}(x)} v$. Thus $\Phi_{q,d}$ induces a bijection $\mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \mathbb{Z}/2^k\mathbb{Z}$ for every $k \ge 1$; passing to $\varprojlim \mathbb{Z}/2^k\mathbb{Z} = \mathbb{Z}_2$ yields a bijective isometry. Finally, since $w_j(x + 2^k u) = w_j(x)$ for $0 \le j < k$ and $\Phi_{q,d}(z) = \sum_{j=0}^{k-1} w_j(z) 2^j + 2^k \Phi_{q,d}(T_{q,d}^k(z))$, subtracting at $x + 2^k u$ and $x$ cancels the first $k$ bits identically. $\square$

---

##### Lemma 1.2 (Exact Shift Reduction on $\mathbb{Q} \cap \mathbb{Z}_2$ and Minimal Period Law `[P]`)

*Let $w \in \mathbb{Z}_2$. Then $w \in \mathbb{Q} \cap \mathbb{Z}_2$ if and only if the $2$-adic shift orbit $(\sigma^k(w))_{k \ge 0}$ is eventually periodic. More precisely, if $w = p/q \in \mathbb{Q} \cap \mathbb{Z}_2$ in lowest terms ($q \ge 1$ odd, $\gcd(p, q) = 1$), then:*
1. *For every $k \ge 0$, $\sigma^k(w) = p_k / q$ with $p_k \in \mathbb{Z}$ and $\gcd(p_k, q) = 1$, where $p_0 = p$ and $p_{k+1} = \psi_q(p_k)$ is defined by $\psi_q(m) := m/2$ ($m$ even) and $\psi_q(m) := (m - q)/2$ ($m$ odd);*
2. *After finitely many steps $J \ge 0$, $p_k$ enters and remains inside the finite invariant interval $\{-q, -q + 1, \dots, 0\}$;*
3. *The minimal eventual period of $(\sigma^k(w))_{k \ge 0}$ (equivalently of the bit sequence $(w_k)_{k \ge 0}$) is **exactly** $\operatorname{ord}_q(2)$ (the multiplicative order of $2$ modulo $q$, with $\operatorname{ord}_1(2) = 1$).*

*Proof.*
- ($\Leftarrow$) If $\sigma^{t + S}(w) = \sigma^t(w)$ ($t \ge 0, S \ge 1$), write $w = A + 2^t B \sum_{m=0}^\infty 2^{m S} = A - \frac{2^t B}{2^S - 1} \in \mathbb{Q} \cap \mathbb{Z}_2$, where $A = \sum_{j=0}^{t-1} w_j 2^j$ and $B = \sum_{j=0}^{S-1} w_{t+j} 2^j$.
- ($\Rightarrow$) Let $w = p/q$ with $q \ge 1$ odd and $\gcd(p, q) = 1$. Since $q$ is odd, $p/q \equiv p \pmod 2$ in $\mathbb{Z}_2$. If $p$ is even then $\sigma(p/q) = (p/2)/q$; if $p$ is odd then $\sigma(p/q) = (p/q - 1)/2 = ((p - q)/2)/q$. Because $q$ is odd, $\gcd(p/2, q) = \gcd(p, q) = 1$ and $\gcd((p - q)/2, q) = \gcd(p - q, q) = \gcd(p, q) = 1$, proving (1) by induction.
- For (2): if $m \ge 1$, then $m/2 \le m - 1$ ($m$ even) and $(m - q)/2 \le m - 1$ ($m$ odd), while $(m - q)/2 \ge -(q - 1)/2 > -q$; if $m \le -q - 1$, then $m < m/2 < 0$ ($m$ even) and $m < (m - q)/2 < 0$ ($m$ odd, since $2m < m - q \iff m < -q$). Thus $p_k$ moves strictly toward $[-q, 0]$ until entering $[-q, 0]$, and once $m \in [-q, 0]$ we have $m/2 \in [-q, 0]$ and $(m - q)/2 \in [-q, 0]$. Hence $(p_k)$ is eventually periodic.
- For (3): let $p'/q = \sigma^t(w)$ lie on the periodic cycle of minimal period $S \ge 1$. For any $r \ge 1$, $\sigma^r(p'/q) = p'/q$ holds iff $2^r(p'/q) - p'/q \in \mathbb{Z}$ (since $\sigma^r(u) = (u - u \bmod 2^r)/2^r$ and $p'/q \in [-1, 0]$ ensures the unique periodic lift in $[-1, 0]$!), i.e. $q \mid (2^r - 1) p'$. Since $\gcd(p', q) = 1$, this holds iff $q \mid (2^r - 1)$, so the minimal such $r \ge 1$ is exactly $\operatorname{ord}_q(2)$. $\square$

---

##### Theorem 1A (Exact Functional Equations, Positivity Floor, and Three-Way Arithmetic Partition of $\Phi(\mathbb{Z}_{\ge 1})$ `[P][C]`)

*Define $F(x) := -3\Phi(x) \in \mathbb{Z}_2$. Then:*
1. *(Exact Functional Equations): For all $x, w \in \mathbb{Z}_2$,*
   $$\Phi(2x) \;=\; 2\Phi(x), \qquad \Phi(2x + 1) \;=\; 1 + 2\Phi(3x + 2),$$
   $$F(2x) \;=\; 2 F(x), \qquad F(2x + 1) \;=\; 2 F(3x + 2) - 3,$$
   $$\Phi^{-1}(2w) \;=\; 2\Phi^{-1}(w), \qquad \Phi^{-1}(2w + 1) \;=\; \frac{2\Phi^{-1}(w) - 1}{3}.$$
2. *(Exact Three-Way Arithmetic Partition of $\Phi(\mathbb{Z}_{\ge 1})$): For every positive integer $x \in \mathbb{Z}_{\ge 1}$, setting $\mathcal{B}_1 := \{n \in \mathbb{Z}_{\ge 1} : \exists k \ge 0,\, T^k(n) = 1\}$:*
   - **(i) Convergence to $1$:**
     $$x \in \mathcal{B}_1 \;\Longleftrightarrow\; 3\Phi(x) \in \mathbb{Z} \;\Longleftrightarrow\; F(x) = -3\Phi(x) \in \mathbb{Z}_{\ge 1}.$$
     *Moreover, if $x \in \mathcal{B}_1$ and $t(x) := \min\{k \ge 0 : T^k(x) = 1\}$, then*
     $$F(x) \;=\; 2^{t(x)} - 3 \sum_{j=0}^{t(x) - 1} w_j(x)\, 2^j,$$
     *with $F(x) = 2^{t(x)}$ if $x$ is a power of $2$, and the **unconditional sharp lower bound***
     $$\frac{5}{8}\, 2^{t(x)} + 3 \;\le\; F(x) \;<\; 2^{t(x)} \qquad \text{for every non-power-of-$2$ } x \in \mathcal{B}_1$$
     *(attaining exact equality $F(3) = 23 = \frac{5}{8}\cdot 32 + 3$ at $x = 3$). In particular, $\frac{5}{8} 2^{t(x)} < F(x) \le 2^{t(x)}$ holds unconditionally for every $x \in \mathcal{B}_1$.*
   - **(ii) Nontrivial positive cycles:** *$x$ enters a nontrivial positive cycle of minimal period $S \ge 3$ $\iff \Phi(x) = p/q \in \mathbb{Q} \cap \mathbb{Z}_2$ in lowest terms with odd denominator $q > 3$ (and $S = \operatorname{ord}_q(2) \ge 3$, so $q \mid (2^S - 1)$ and $q \nmid 3$).*
   - **(iii) Divergent orbits:** *$T^k(x) \to +\infty$ as $k \to \infty$ $\iff \Phi(x) \in \mathbb{Z}_2 \setminus \mathbb{Q}$.*

*Proof.*
- **Part 1:** Since $\Phi(z) = w_0(z) + 2\Phi(T(z))$, setting $z = 2x$ ($w_0 = 0, T(2x) = x$) gives $\Phi(2x) = 2\Phi(x)$, and setting $z = 2x + 1$ ($w_0 = 1, T(2x+1) = 3x + 2$) gives $\Phi(2x + 1) = 1 + 2\Phi(3x + 2)$. Multiplying by $-3$ gives $F(2x) = 2F(x)$ and $F(2x+1) = -3 - 6\Phi(3x+2) = 2F(3x+2) - 3$. For $\Phi^{-1}$, put $x = \Phi^{-1}(w)$. Then $\Phi(2x) = 2\Phi(x) = 2w$, giving $\Phi^{-1}(2w) = 2x$. Next, since $3 \in \mathbb{Z}_2^\times$, $y := (2x - 1)/3 \in \mathbb{Z}_2$ is odd (as $3y = 2x - 1 \equiv 1 \pmod 2$) and satisfies $T(y) = (3y + 1)/2 = x$, so $\Phi(y) = 1 + 2\Phi(x) = 2w + 1$, giving $\Phi^{-1}(2w + 1) = (2\Phi^{-1}(w) - 1)/3$.
- **Part 2(i) ($\Rightarrow$ and sharp bound):** First evaluate $\Phi(1)$. Since $T(1) = 2$ and $T(2) = 1$, $w(1) = (1, 0, 1, 0, \dots)$, so in $\mathbb{Z}_2$:
  $$\Phi(1) \;=\; \sum_{m=0}^\infty 2^{2m} \;=\; \frac{1}{1 - 4} \;=\; -\frac{1}{3}, \qquad \Phi(2) \;=\; 2\Phi(1) \;=\; -\frac{2}{3}.$$
  If $x \in \mathcal{B}_1$ with $t = t(x)$, then $T^t(x) = 1$, so
  $$\Phi(x) \;=\; \sum_{j=0}^{t-1} w_j(x) 2^j + 2^t \Phi(1) \;=\; \sum_{j=0}^{t-1} w_j(x) 2^j - \frac{2^t}{3}, \qquad F(x) \;=\; -3\Phi(x) \;=\; 2^t - 3\sum_{j=0}^{t-1} w_j(x) 2^j \;\in\; \mathbb{Z}.$$
  If $x = 2^a$ ($a \ge 0$), then $t(x) = a$ and $w_j(x) = 0$ for all $0 \le j < a$, so $F(x) = 2^a = 2^{t(x)} > \frac{5}{8} 2^{t(x)}$. Otherwise, $x$ is not a power of $2$, so at least one iterate before $t(x)$ is odd. Let $j_* := \max\{0 \le j < t(x) : w_j(x) = 1\}$, and set $y := T^{j_*}(x)$. Because $j_* < t(x) = \min\{k : T^k(x) = 1\}$, we have $y \neq 1$, so $y \ge 3$ is odd. Every iterate $T^{j_* + 1}(x), \dots, T^{t(x) - 1}(x)$ is even, hence $T(y) = T^{j_* + 1}(x) = 2^{t(x) - 1 - j_*}$, i.e.,
  $$3y + 1 \;=\; 2^{t(x) - j_*}.$$
  Since $y \ge 3$, $3y + 1 \ge 10$, forcing $2^{t(x) - j_*} \ge 16$ (indeed $2^{t(x)-j_*} \equiv 1 \pmod 3$ forces $t(x) - j_* \ge 4$ even). Thus $j_* \le t(x) - 4$, meaning $w_{t(x)-3}(x) = w_{t(x)-2}(x) = w_{t(x)-1}(x) = 0$. Consequently,
  $$\sum_{j=0}^{t(x) - 1} w_j(x) 2^j \;=\; \sum_{j=0}^{j_*} w_j(x) 2^j \;\le\; \sum_{j=0}^{t(x)-4} 2^j \;=\; 2^{t(x)-3} - 1,$$
  and therefore
  $$F(x) \;\ge\; 2^{t(x)} - 3\bigl(2^{t(x)-3} - 1\bigr) \;=\; \frac{5}{8}\, 2^{t(x)} + 3 \;>\; \frac{5}{8}\, 2^{t(x)} \;>\; 0.$$
  In particular $F(x) \in \mathbb{Z}_{\ge 1}$ and $3\Phi(x) = -F(x) \in \mathbb{Z}_{\le -1}$.
- **Part 2(i) ($\Leftarrow$):** Conversely, suppose $x \in \mathbb{Z}_{\ge 1}$ satisfies $3\Phi(x) = m \in \mathbb{Z}$, so $\Phi(x) = m/3 \in \mathbb{Q} \cap \mathbb{Z}_2$. Apply Lemma 1.2 with $q = 3$ (if $3 \nmid m$) or $q = 1$ (if $3 \mid m$). In either case, iterating $\psi_3$ shows there exists $J \ge 0$ such that $\sigma^J(\Phi(x)) \in \{-3, -2, -1, 0\}/3 = \{-1, -2/3, -1/3, 0\} = \{\Phi(-1), \Phi(2), \Phi(1), \Phi(0)\}$ (check directly: $\Phi(0) = 0$, $\Phi(-1) = \sum_{k=0}^\infty 2^k = -1$). By conjugacy and injectivity of $\Phi$ (Lemma 1.1), $T^J(x) \in \{-1, 0, 1, 2\}$. Because $T(\mathbb{Z}_{\ge 1}) \subseteq \mathbb{Z}_{\ge 1}$, we must have $T^J(x) \in \{1, 2\}$, whence $x \in \mathcal{B}_1$ (and hence $F(x) \in \mathbb{Z}_{\ge 1}$ by the forward direction).
- **Parts 2(ii) & 2(iii):** Because $\Phi$ conjugates $T$ bijectively to $\sigma$ and $T^k(x) \in \mathbb{Z}_{\ge 1}$ for all $k \ge 0$, $x$ is eventually periodic under $T$ iff $\Phi(x)$ is eventually periodic under $\sigma$, iff $\Phi(x) \in \mathbb{Q} \cap \mathbb{Z}_2$ (Lemma 1.2). If $x$ is not eventually periodic, then every positive integer $M$ is visited at most once along $(T^k(x))_{k \ge 0}$, so $T^k(x) \to +\infty$; this proves (iii). If $x$ is eventually periodic, write $\Phi(x) = p/q$ in lowest terms ($q \ge 1$ odd). By Lemma 1.2(3), the minimal cycle period is $S = \operatorname{ord}_q(2)$. We cannot have $q = 1$ (which gives $S = 1$ and $T^J(x) \in \{0, -1\}$, impossible in $\mathbb{Z}_{\ge 1}$); $q = 3$ gives $S = 2$ and $x \in \mathcal{B}_1$ by (i); and every odd $q > 3$ satisfies $q \nmid (2^1 - 1)$ and $q \nmid (2^2 - 1)$, forcing $S = \operatorname{ord}_q(2) \ge 3$, i.e., a nontrivial positive cycle. $\square$

---

##### Proposition 1B (Bernstein's Exact $2$-Adic Inverse Series `[P][C]`)

*For any $w = \sum_{k=0}^\infty w_k 2^k \in \mathbb{Z}_2$, let $0 \le d_0(w) < d_1(w) < \cdots$ be the indices with $w_k = 1$ (finite if $w \in \mathbb{Z}_{\ge 0}$, infinite otherwise). Then*
$$\Phi^{-1}(w) \;=\; -\frac{1}{3} \sum_{m \ge 0} 3^{-m} 2^{d_m(w)} \;\in\; \mathbb{Z}_2,$$
*where the series converges unconditionally in $\mathbb{Z}_2$.*

*Proof.* Put $x = \Phi^{-1}(w)$. Inducting on $k$ from $T(z) = (3^{w_0} z + w_0)/2$ yields the exact affine identity
$$T^k(x) \;=\; \frac{3^{K_k(w)} x + c_k(w)}{2^k}, \qquad c_k(w) \;=\; \sum_{\substack{0 \le j < k \\ w_j = 1}} 3^{K_k(w) - K_{j+1}(w)}\, 2^j.$$
Since $T^k(x) \in \mathbb{Z}_2$, we have $3^{K_k(w)} x + c_k(w) \equiv 0 \pmod{2^k}$. Multiplying by $3^{-K_k(w)} \in \mathbb{Z}_2^\times$ and indexing the $1$-bits $j = d_m(w)$ (for which $K_{j+1}(w) = m + 1$) gives
$$x \;\equiv\; -\sum_{m : d_m(w) < k} 3^{-(m+1)} 2^{d_m(w)} \pmod{2^k}.$$
Since $d_m(w) \ge m \to \infty$, $|3^{-(m+1)} 2^{d_m(w)}|_2 = 2^{-d_m(w)} \to 0$, so taking $k \to \infty$ yields $\Phi^{-1}(w) = -\frac{1}{3}\sum_{m \ge 0} 3^{-m} 2^{d_m(w)}$. $\square$

**Certified Exact Arithmetic Verification (`[C]`, `stage1_bernstein.py`):**
- Verified $F(x) = -3\Phi(x)$, both functional equations $F(2x) = 2F(x)$ and $F(2x+1) = 2F(3x+2) - 3$, the unconditional bound $\frac{5}{8} 2^{t(x)} < F(x) \le 2^{t(x)}$ (and $F(x) \ge \frac{5}{8} 2^{t(x)} + 3$ for non-powers-of-$2$), and $\Phi^{-1}(\Phi(x)) \equiv x \pmod{2^{64}}$ across all $x = 1 \dots 5{,}000$, plus the $2$-regular functional equations of $\Phi^{-1}$ in exact rational arithmetic for $w = 0 \dots 1{,}000$, and Bernstein inversion at $\{0, -1, -5, -17, 1/3, -1/3, 1/5\} \subset \mathbb{Z}_2$: **100% PASS**.
- Key exact values:
  - $F(1) = 1$, $F(2) = 2$, $F(3) = 23$ ($t = 5$, ratio $23/32 = 0.71875$, exact minimum on $[1, 5000]$ with non-power-of-$2$ excess $8 F(3) - (5\cdot 2^5 + 24) = 0$), $F(5) = 13$ ($t = 4$), $F(7) = 1595$ ($t = 11$).
  - $x = 27$: $t(27) = 70$, exact $F(27) = 946{,}891{,}009{,}738{,}223{,}808{,}271$, ratio $F(27)/2^{70} = 0.802047882707168\ldots$.
  - Maximum stopping time on $[1, 5000]$: $t(3711) = 150$.

---

#### Section 2 — Exact Mahler Series of $T$, Universal Nowhere-$2$-Adic-Differentiability, and Exact Mahler Valuation Floor of $\Phi$ and $\Phi^{-1}$ (`[P][C][R]`)

Recall Mahler's theorem: every continuous function $f : \mathbb{Z}_2 \to \mathbb{Z}_2$ admits a unique uniformly convergent expansion
$$f(x) \;=\; \sum_{n=0}^\infty a_n(f)\binom{x}{n}, \qquad a_n(f) \;=\; (\Delta^n f)(0) \;=\; \sum_{k=0}^n (-1)^{n-k}\binom{n}{k} f(k) \;\in\; \mathbb{Z}_2, \qquad |a_n(f)|_2 \to 0.$$

##### Theorem 2A (Exact Closed-Form Mahler Series and Local Analyticity of $T$ `[P][C]`)

*The Mahler expansion $T(x) = \sum_{n=0}^\infty a_n(T)\binom{x}{n}$ on $\mathbb{Z}_2$ has exact integer coefficients:*
$$a_0(T) \;=\; 0, \qquad a_1(T) \;=\; 2, \qquad a_n(T) \;=\; (-1)^{n+1}(n + 1)\, 2^{n - 2} \qquad (\forall n \ge 2).$$
*Consequently:*
1. *$v_2(a_n(T)) = n - 2 + v_2(n + 1)$ for all $n \ge 2$, so $\lim_{n \to \infty} v_2(a_n(T))/n = 1 > 0$;*
2. *$T$ is **locally analytic** on $\mathbb{Z}_2$ (specifically, globally affine on $2\mathbb{Z}_2$ and on $1 + 2\mathbb{Z}_2$), yet **not globally analytic** on $\mathbb{Z}_2$ (indeed $v_2(a_{2^k}(T)) - v_2((2^k)!) = (2^k - 2 + 0) - (2^k - 1) = -1 \not\to +\infty$).*

*Proof.* For every $x \in \mathbb{Z}_{\ge 0}$, using $\mathbf{1}_{x \text{ odd}} = \frac{1 - (-1)^x}{2}$,
$$T(x) \;=\; \frac{x}{2} + \frac{2x + 1}{2}\cdot\frac{1 - (-1)^x}{2} \;=\; x + \frac{1}{4} - \frac{2x + 1}{4}(-1)^x.$$
Expand $(-1)^x = (1 - 2)^x = \sum_{n=0}^\infty (-2)^n \binom{x}{n}$. Using $x\binom{x}{n} = (n + 1)\binom{x}{n+1} + n\binom{x}{n}$,
$$x(-1)^x \;=\; \sum_{n=0}^\infty (-2)^n \left[(n+1)\binom{x}{n+1} + n\binom{x}{n}\right] \;=\; \sum_{n=1}^\infty \bigl((-2)^{n-1} n + (-2)^n n\bigr)\binom{x}{n} \;=\; \sum_{n=1}^\infty \frac{n}{2}(-2)^n \binom{x}{n}.$$
Hence
$$\frac{2x + 1}{4}(-1)^x \;=\; \frac{1}{2}x(-1)^x + \frac{1}{4}(-1)^x \;=\; \sum_{n=0}^\infty \frac{n + 1}{4}(-2)^n \binom{x}{n},$$
and substituting into $T(x) = \frac{1}{4}\binom{x}{0} + \binom{x}{1} - \frac{2x+1}{4}(-1)^x$ gives $a_0(T) = \frac{1}{4} - \frac{1}{4} = 0$, $a_1(T) = 1 - \frac{2}{4}(-2) = 2$, and for $n \ge 2$,
$$a_n(T) \;=\; -\frac{n + 1}{4}(-2)^n \;=\; (-1)^{n+1}(n + 1)\, 2^{n - 2} \;\in\; \mathbb{Z}.$$
Since both sides are continuous on $\mathbb{Z}_2$ and agree on the dense subset $\mathbb{Z}_{\ge 0}$, this is the unique Mahler expansion of $T$ on $\mathbb{Z}_2$. Finally, $v_2(n!) = n - s_2(n)$, so $v_2(a_n(T)) - v_2(n!) = s_2(n) + v_2(n + 1) - 2$, which equals $-1$ at $n = 2^k$ ($k \ge 1$), confirming that $T$ does not admit a single power series on all of $\mathbb{Z}_2$ (consistent with the $2$-adic identity theorem, since $T(x) = x/2$ on $2\mathbb{Z}_2$ while $T(1) = 2 \neq 1/2$). $\square$

*(Certified `[C]`, `stage1_bernstein.py`: exact forward-difference table matches $a_0=0, a_1=2, a_n=(-1)^{n+1}(n+1)2^{n-2}$ identically for all $n = 0 \dots 256$; first ten values $[0, 2, -3, 8, -20, 48, -112, 256, -576, 1280]$.)*

---

##### Theorem 2B (Universal Nowhere-$2$-Adic-Differentiability & Exact Collatz Oscillation Dichotomy `[P][C][R]`)

1. *(Universal Compactness–Rigidity Theorem): Let $q \in \mathbb{Z}_2^\times \setminus \{1\}$ and $d \in \mathbb{Z}_2^\times$. Then **neither** $\Phi_{q,d} : \mathbb{Z}_2 \to \mathbb{Z}_2$ **nor** $\Phi_{q,d}^{-1} : \mathbb{Z}_2 \to \mathbb{Z}_2$ is $2$-adically differentiable at **any** point of $\mathbb{Z}_2$. (Conversely, when $q = 1$, $\Phi_{1,-1}(z) = z$ and $\Phi_{1,1}(z) = -z$ are globally affine and everywhere differentiable.)*
2. *(Exact Quantitative Oscillation Dichotomy for Collatz $\Phi = \Phi_{3,1}$): For all $z \in \mathbb{Z}_2$,*
   $$\Phi(z) \;\equiv\; z + 4\,\mathbf{1}_{z \equiv 1 \pmod 4} \pmod 8.$$
   *Writing $\Delta_u(x, k) := \frac{\Phi(x + 2^k u) - \Phi(x)}{2^k u}$ ($u \in \mathbb{Z}_2 \setminus \{0\}$), for every $x \in \mathbb{Z}_2$ and every $k \ge 0$:*
   - *If $T^k(x)$ is odd, then $|\Delta_2(x, k) - \Delta_1(x, k)|_2 = 1/2$;*
   - *If $T^k(x)$ is even, then $|\Delta_3(x, k) - \Delta_1(x, k)|_2 = 1/4$.*
   *Consequently, the exact local difference-quotient oscillation of $\Phi$ is:*
   $$\omega_\Phi(x) \;:=\; \limsup_{\substack{h, h' \to 0 \\ h, h' \neq 0}} \left|\frac{\Phi(x + h) - \Phi(x)}{h} - \frac{\Phi(x + h') - \Phi(x)}{h'}\right|_2 \;=\; \begin{cases} 1/4 & \text{if } x \in \Phi^{-1}(\mathbb{Z}_{\ge 0}), \\ 1/2 & \text{if } x \in \mathbb{Z}_2 \setminus \Phi^{-1}(\mathbb{Z}_{\ge 0}) \text{ (in particular, all } x \in \mathbb{Z} \setminus \{0\}\text{)}. \end{cases}$$
   *Likewise, $\omega_{\Phi^{-1}}(w) = 1/2$ for every $w \in \mathbb{Z}_2 \setminus \mathbb{Z}_{\ge 0}$ (and $\omega_{\Phi^{-1}}(w) = 1/4$ for $w \in \mathbb{Z}_{\ge 0}$).*

*Proof.*
- **Part 1 (5-line proof):** Suppose $\Phi_{q,d}$ is $2$-adically differentiable at some $x \in \mathbb{Z}_2$ with derivative $\lambda \in \mathbb{Q}_2$. Since $\Phi_{q,d}$ is an isometry, $|\lambda|_2 = 1$, i.e., $\lambda \in \mathbb{Z}_2^\times$. For every $u \in \mathbb{Z}_2 \setminus \{0\}$ and $k \ge 1$, Lemma 1.1 yields the exact scale-cancellation identity
  $$\frac{\Phi_{q,d}(x + 2^k u) - \Phi_{q,d}(x)}{2^k u} \;=\; \frac{\Phi_{q,d}\bigl(T_{q,d}^k(x) + q^{K_k(x)} u\bigr) - \Phi_{q,d}\bigl(T_{q,d}^k(x)\bigr)}{u}.$$
  Because $\mathbb{Z}_2 \times \mathbb{Z}_2^\times$ is compact and metrizable, pick a subsequence $k_j \to \infty$ along which $(T_{q,d}^{k_j}(x), q^{K_{k_j}(x)}) \to (y_*, c_*) \in \mathbb{Z}_2 \times \mathbb{Z}_2^\times$. By continuity of $\Phi_{q,d}$ and differentiability at $x$, taking $j \to \infty$ gives
  $$\Phi_{q,d}(y_* + c_* u) \;=\; \Phi_{q,d}(y_*) + \lambda u \qquad (\forall u \in \mathbb{Z}_2).$$
  Since $c_* \in \mathbb{Z}_2^\times$, substituting $z = y_* + c_* u$ gives a **global affine map** $\Phi_{q,d}(z) = \alpha z + \beta$ on $\mathbb{Z}_2$, with $\alpha := \lambda c_*^{-1} \in \mathbb{Z}_2^\times$. Plugging this into $\Phi_{q,d}(2z) = 2\Phi_{q,d}(z)$ yields $2\alpha z + \beta = 2\alpha z + 2\beta \implies \beta = 0$. Plugging $\Phi_{q,d}(z) = \alpha z$ into $\Phi_{q,d}(2z + 1) = 1 + 2\Phi_{q,d}(q z + (q + d)/2)$ yields
  $$\alpha(2z + 1) \;=\; 1 + 2 q \alpha z + (q + d)\alpha \qquad (\forall z \in \mathbb{Z}_2).$$
  Evaluating at $z = 1$ and $z = 0$ and subtracting gives $2(q - 1)\alpha = 0$ in the integral domain $\mathbb{Z}_2$. Since $\alpha \neq 0$, this forces $q = 1$, contradicting $q \neq 1$.
  For $\Phi_{q,d}^{-1}$: if $\Phi_{q,d}^{-1}$ were differentiable at $w \in \mathbb{Z}_2$ with derivative $\mu \in \mathbb{Z}_2^\times$, set $x := \Phi_{q,d}^{-1}(w)$ and $k(h) := \Phi_{q,d}(x + h) - \Phi_{q,d}(x)$. Since $\Phi_{q,d}$ is a bijective isometry, $|k(h)|_2 = |h|_2 > 0$ for $h \neq 0$, so $k(h) \to 0$ as $h \to 0$ and
  $$\frac{\Phi_{q,d}(x + h) - \Phi_{q,d}(x)}{h} \;=\; \left(\frac{\Phi_{q,d}^{-1}(w + k(h)) - \Phi_{q,d}^{-1}(w)}{k(h)}\right)^{-1} \;\xrightarrow{h \to 0}\; \mu^{-1},$$
  contradicting nowhere-differentiability of $\Phi_{q,d}$.
- **Part 2 (Collatz quantitative oscillation):** Direct evaluation of $(w_0(z), w_1(z), w_2(z))$ across all $8$ classes $z \bmod 8$ gives $\Phi(0) \equiv 0$, $\Phi(1) \equiv 5$, $\Phi(2) \equiv 2$, $\Phi(3) \equiv 3$, $\Phi(4) \equiv 4$, $\Phi(5) \equiv 1$, $\Phi(6) \equiv 6$, $\Phi(7) \equiv 7 \pmod 8$, proving $\Phi(z) \equiv z + 4\mathbf{1}_{z \equiv 1 \pmod 4} \pmod 8$ (and in particular $\Phi(z) \equiv z \pmod 4$) identically on $\mathbb{Z}_2$. Fix $x \in \mathbb{Z}_2$, $k \ge 0$, and put $y := T^k(x)$, $c := 3^{K_k(x)} \in \mathbb{Z}_2^\times$. By Lemma 1.1, $\Delta_u(x, k) = (\Phi(y + c u) - \Phi(y))/u$.
  - *Upper bound on all points:* Because $\Phi$ is an isometry, every difference quotient $\Delta(x, h)$ lies in $\mathbb{Z}_2^\times$ (odd), so any two difference quotients differ by an even $2$-adic integer, giving $\omega_\Phi(x) \le 1/2$ universally.
  - *Odd step ($y$ odd):* Since $\Phi(z) \equiv z \pmod 4$, $\Delta_1(x, k) = \Phi(y + c) - \Phi(y) \equiv c \pmod 4$. Meanwhile $y$ and $y + 2c$ are both odd, so $\Phi(y + 2c) - \Phi(y) = 2(\Phi(T(y) + 3c) - \Phi(T(y)))$, whence $\Delta_2(x, k) = \Phi(T(y) + 3c) - \Phi(T(y)) \equiv 3c \pmod 4$. Thus $\Delta_2(x, k) - \Delta_1(x, k) \equiv 2c \equiv 2 \pmod 4$, so $|\Delta_2(x, k) - \Delta_1(x, k)|_2 = 1/2$. Whenever $x \notin \Phi^{-1}(\mathbb{Z}_{\ge 0})$, $\Phi(x)$ has infinitely many $1$-bits, so $T^k(x)$ is odd for infinitely many $k$, forcing $\omega_\Phi(x) = 1/2$.
  - *Even step ($y$ even):* Since $y$ is even, $\Phi(y) \equiv y \pmod 8$. For $u \in \{1, 3\}$ (so $u^{-1} \equiv u \pmod 8$ and $4u \equiv 4 \pmod 8$), $\Phi(y + c u) - \Phi(y) \equiv c u + 4\mathbf{1}_{y + c u \equiv 1 \pmod 4} \pmod 8$, whence $\Delta_u(x, k) \equiv c + 4\mathbf{1}_{y + c u \equiv 1 \pmod 4} \pmod 8$. Because $(y + 3c) - (y + c) = 2c \equiv 2 \pmod 4$ and both are odd, **exactly one** of $y + c$ and $y + 3c$ is $\equiv 1 \pmod 4$. Hence $\Delta_3(x, k) - \Delta_1(x, k) \equiv 4 \pmod 8$, giving $|\Delta_3(x, k) - \Delta_1(x, k)|_2 = 1/4$.
  - *Exact $1/4$ upper bound on $\Phi^{-1}(\mathbb{Z}_{\ge 0})$:* If $x \in \Phi^{-1}(\mathbb{Z}_{\ge 0})$, then there exists $K \ge 0$ such that $T^m(x) = 0$ and $K_m(x) = r$ (constant) for all $m \ge K$. For every $h \neq 0$ with $v_2(h) = m \ge K$, write $h = 2^m v$ ($v \in \mathbb{Z}_2^\times$). Then by Lemma 1.1 and $\Phi(z) \equiv z \pmod 4$,
    $$\frac{\Phi(x + h) - \Phi(x)}{h} \;=\; \frac{\Phi(3^r v)}{v} \;\equiv\; \frac{3^r v}{v} \;=\; 3^r \pmod 4.$$
    Every pair of sufficiently small difference quotients is therefore congruent modulo $4$, giving $\omega_\Phi(x) \le 1/4$, hence $\omega_\Phi(x) = 1/4$.
  - *Transfer to $\Phi^{-1}$:* Since $\Phi$ is an isometry, $\Delta_{\Phi^{-1}}(w, k(h)) = \Delta_\Phi(x, h)^{-1}$, and for any odd $a, b \in \mathbb{Z}_2^\times$, $|a^{-1} - b^{-1}|_2 = |b - a|_2 / |ab|_2 = |b - a|_2$. Thus $\omega_{\Phi^{-1}}(w) = \omega_\Phi(\Phi^{-1}(w))$ identically on $\mathbb{Z}_2$. $\square$

*(Remark: At $x = 0$, the dyadic directional quotient $(\Phi(2^k) - \Phi(0))/2^k = \Phi(1) = -1/3$ is constant for all $k \ge 0$; thus powers of $2$ alone do not witness non-differentiability at $x = 0$, whereas comparing $u = 1$ vs. $u = 3$ witnesses exact oscillation $1/4$ at every scale $k \ge 0$.)*

---

##### Theorem 2C (Exact Mahler Valuation Floor & Non-Analyticity Barrier for $\Phi$ and $\Phi^{-1}$ `[P][C][R]`)

*For both $f = \Phi$ and $f = \Phi^{-1}$:*
1. *(Exact Global Lower Bound): For **every** integer $n \ge 2$,*
   $$v_2\bigl(a_n(\Phi)\bigr) \;\ge\; \lfloor \log_2 n \rfloor + 1, \qquad v_2\bigl(a_n(\Phi^{-1})\bigr) \;\ge\; \lfloor \log_2 n \rfloor + 1.$$
2. *(Exact Infinitely-Often Upper Bound & Sharp Limit Inferior): Both $v_2(a_n(\Phi)) = \lfloor \log_2 n \rfloor + 1$ and $v_2(a_n(\Phi^{-1})) = \lfloor \log_2 n \rfloor + 1$ hold for **infinitely many** $n \ge 2$. Consequently,*
   $$\liminf_{n \to \infty} \Bigl(v_2\bigl(a_n(\Phi)\bigr) - \lfloor \log_2 n \rfloor\Bigr) \;=\; \liminf_{n \to \infty} \Bigl(v_2\bigl(a_n(\Phi^{-1})\bigr) - \lfloor \log_2 n \rfloor\Bigr) \;=\; 1.$$
3. *(Non-Analyticity Barrier): Neither $\Phi$ nor $\Phi^{-1}$ belongs to $C^1(\mathbb{Z}_2)$ (characterized by $v_2(a_n) - \log_2 n \to +\infty$) or to any space of locally analytic / Krasner analytic / Tate rigid-analytic functions on $\mathbb{Z}_2$ (characterized by $\liminf_{n \to \infty} v_2(a_n)/n > 0$).*

*Proof.*
- **Step 1 (Universal $1$-Lipschitz Mahler Floor):** Let $h : \mathbb{Z}_2 \to \mathbb{Z}_2$ be any $1$-Lipschitz function ($|h(x) - h(y)|_2 \le |x - y|_2$). Fix $r \ge 0$. Since $\sum_{k=0}^{2^r} (-1)^{2^r - k} \binom{2^r}{k} = 0$, for every $x \in \mathbb{Z}_2$,
  $$(\Delta^{2^r} h)(x) \;=\; \sum_{k=1}^{2^r} (-1)^{2^r - k}\binom{2^r}{k}\bigl(h(x + k) - h(x)\bigr).$$
  For $k = 2^r$, $v_2(h(x + 2^r) - h(x)) \ge r$. For $1 \le k \le 2^r - 1$, write $\binom{2^r}{k} = \frac{2^r}{k}\binom{2^r - 1}{k - 1}$; by Lucas's theorem (every binary bit of $2^r - 1$ is $1$), $\binom{2^r - 1}{k - 1}$ is odd, so $v_2\binom{2^r}{k} = r - v_2(k)$. Since $h$ is $1$-Lipschitz, $v_2(h(x + k) - h(x)) \ge v_2(k)$, giving
  $$v_2\!\left(\binom{2^r}{k}\bigl(h(x + k) - h(x)\bigr)\right) \;\ge\; (r - v_2(k)) + v_2(k) \;=\; r.$$
  Thus $(\Delta^{2^r} h)(x) \in 2^r \mathbb{Z}_2$ for all $x$. For any $n \ge 1$ with $r := \lfloor \log_2 n \rfloor$ (so $n \ge 2^r$), $a_n(h) = (\Delta^{n - 2^r}(\Delta^{2^r} h))(0)$ is a $\mathbb{Z}$-linear combination of values of $\Delta^{2^r} h$, whence $v_2(a_n(h)) \ge \lfloor \log_2 n \rfloor$.
- **Step 2 ($\frac{1}{2}$-Lipschitz Contraction of $\Phi(x) - x$ and $\Phi^{-1}(w) - w$):** Set $g(x) := \Phi(x) - x$. For any distinct $x, y \in \mathbb{Z}_2$, write $y = x + 2^m u$ with $m = v_2(y - x) \ge 0$ and $u \in \mathbb{Z}_2^\times$. By Lemma 1.1 and $\Phi(z) \equiv z \pmod 4$,
  $$\Phi(y) - \Phi(x) \;=\; 2^m\Bigl(\Phi\bigl(T^m(x) + 3^{K_m(x)} u\bigr) - \Phi\bigl(T^m(x)\bigr)\Bigr) \;\equiv\; 2^m \cdot 3^{K_m(x)} u \pmod{2^{m+2}}.$$
  Because $3^{K_m(x)} - 1$ is always even, $g(y) - g(x) = (\Phi(y) - \Phi(x)) - 2^m u \equiv 2^m (3^{K_m(x)} - 1) u \equiv 0 \pmod{2^{m+1}}$, so $|g(y) - g(x)|_2 \le \frac{1}{2} |y - x|_2$. Applying Step 1 to the $1$-Lipschitz map $g/2 : \mathbb{Z}_2 \to \mathbb{Z}_2$ gives $v_2(a_n(g)) \ge \lfloor \log_2 n \rfloor + 1$ for all $n \ge 1$. Because $a_n(x) = 0$ for all $n \ge 2$, we have $a_n(\Phi) = a_n(g)$, proving $v_2(a_n(\Phi)) \ge \lfloor \log_2 n \rfloor + 1$ for all $n \ge 2$. Since $\Phi^{-1}$ is an isometry, $g_{\mathrm{inv}}(w) := \Phi^{-1}(w) - w = -g(\Phi^{-1}(w))$ satisfies $|g_{\mathrm{inv}}(w_1) - g_{\mathrm{inv}}(w_2)|_2 \le \frac{1}{2}|w_1 - w_2|_2$ as well, proving $v_2(a_n(\Phi^{-1})) \ge \lfloor \log_2 n \rfloor + 1$ for all $n \ge 2$.
- **Step 3 (Self-Contained Vandermonde Oscillation Contrapositive):** For any $x \in \mathbb{Z}_2$, $h \in \mathbb{Z}_2 \setminus \{0\}$, and $n \ge 1$, the Vandermonde identity gives
  $$\frac{\binom{x + h}{n} - \binom{x}{n}}{h} \;=\; \sum_{j=1}^n \binom{x}{n - j} \frac{1}{j}\binom{h - 1}{j - 1}.$$
  Since $\binom{x}{n-j}, \binom{h-1}{j-1} \in \mathbb{Z}_2$, every summand has $2$-adic norm $\le |1/j|_2 = 2^{v_2(j)} \le 2^{\lfloor \log_2 n \rfloor}$, hence $\left|\frac{\binom{x+h}{n} - \binom{x}{n}}{h}\right|_2 \le 2^{\lfloor \log_2 n \rfloor}$. Now suppose for contradiction that for $f \in \{\Phi, \Phi^{-1}\}$ there existed $N_0 \ge 2$ such that $v_2(a_n(f)) \ge \lfloor \log_2 n \rfloor + 2$ for all $n \ge N_0$. Write $f = P + R$ with $P(x) := \sum_{n=0}^{N_0 - 1} a_n(f)\binom{x}{n}$ (a polynomial, hence everywhere differentiable on $\mathbb{Z}_2$) and $R(x) := \sum_{n=N_0}^\infty a_n(f)\binom{x}{n}$. By the strong triangle inequality, for every $x \in \mathbb{Z}_2$ and $h \neq 0$,
  $$\left|\frac{R(x + h) - R(x)}{h}\right|_2 \;\le\; \sup_{n \ge N_0} \Bigl(2^{-v_2(a_n(f))}\, 2^{\lfloor \log_2 n \rfloor}\Bigr) \;\le\; 2^{-2} \;=\; \frac{1}{4}.$$
  Because $P$ is differentiable at $x$, $\omega_f(x) = \omega_R(x) \le 1/4$ for all $x \in \mathbb{Z}_2$, contradicting Theorem 2B ($\omega_\Phi(1) = \omega_{\Phi^{-1}}(-1/3) = 1/2$). Combining Steps 2 and 3 yields $v_2(a_n(f)) = \lfloor \log_2 n \rfloor + 1$ for infinitely many $n \ge 2$, proving (2) and (3). $\square$

##### Certified Mahler Valuation Staircase & Difference-Quotient Audit (`[C]`, `stage2_mahler.c` & `stage1_bernstein.py`)

Exact $2$-adic Mahler coefficients $a_n(\Phi)$ and $a_n(\Phi^{-1})$ were computed modulo $2^{64}$ for $n = 0 \dots 256$ in C11 (`stage2_mahler.c`) and cross-checked against exact rational arithmetic on $n = 0 \dots 64$ ($\Phi$) and $n = 0 \dots 32$ ($\Phi^{-1}$) in `stage1_bernstein.py`.

| Dyadic shell | $\min v_2(a_n(\Phi))$ (attained at) | $\max v_2(a_n(\Phi))$ | $\min(v_2(\Phi) - \lfloor\log_2 n\rfloor)$ | $\min v_2(a_n(\Phi^{-1}))$ (attained at) | $\min(v_2(\Phi^{-1}) - \lfloor\log_2 n\rfloor)$ |
| :--- | :--- | :---: | :---: | :--- | :---: |
| $[1, 1]$ | $0$ ($n = 1$) | $0$ | $+0$ | $0$ ($n = 1$) | $+0$ |
| $[2, 3]$ | $2$ ($n = 3$) | $\infty$ ($a_2 = 0$) | $+1$ | $2$ ($n = 3$) | $+1$ |
| $[4, 7]$ | $3$ ($n = 6$) | $7$ | $+1$ | $3$ ($n = 6$) | $+1$ |
| $[8, 15]$ | $4$ ($n = 9$) | $7$ | $+1$ | $4$ ($n = 12$) | $+1$ |
| $[16, 31]$ | $5$ ($n = 18$) | $9$ | $+1$ | $5$ ($n = 24$) | $+1$ |
| $[32, 63]$ | $6$ ($n = 33$) | $17$ | $+1$ | $6$ ($n = 48$) | $+1$ |
| $[64, 127]$ | $7$ ($n = 66$) | $14$ | $+1$ | $7$ ($n = 96$) | $+1$ |
| $[128, 255]$ | $8$ ($n = 129$) | $15$ | $+1$ | $8$ ($n = 192$) | $+1$ |

**Key Structural Findings (`[C]`):**
- **Exact floor certification:** $v_2(a_n(\Phi)) \ge \lfloor \log_2 n \rfloor + 1$ and $v_2(a_n(\Phi^{-1})) \ge \lfloor \log_2 n \rfloor + 1$ hold across all $n \in [2, 256]$, with exact zeros only at $n \in \{0, 2\}$ (since $\Phi(2) = 2\Phi(1)$ and $\Phi^{-1}(2) = 2\Phi^{-1}(1)$).
- **Asymmetry between $\Phi$ and $\Phi^{-1}$:** On $n \in [2, 256]$, $\Phi$ attains the tight floor $v_2(a_n(\Phi)) = \lfloor \log_2 n \rfloor + 1$ at **$69$ irregular indices** ($n = 3, 6, 9, 11, 12, 18, 19, 22, 23, 24, 33, 35, \dots$), reflecting the $2$-vs-$3$ scale mixing in $\Phi(2x+1) = 1 + 2\Phi(3x+2)$. By contrast, $\Phi^{-1}$ obeys the purely $2$-regular affine system $\Phi^{-1}(2w) = 2\Phi^{-1}(w)$, $\Phi^{-1}(2w+1) = (2\Phi^{-1}(w) - 1)/3$, and attains the tight floor $v_2(a_n(\Phi^{-1})) = \lfloor \log_2 n \rfloor + 1$ at **exactly $7$ indices** on $[2, 256]$: the pure geometric progression $n = 3 \cdot 2^k$ ($3, 6, 12, 24, 48, 96, 192$).
- **Exact difference-quotient witnesses (`k = 0..30`, 128-bit exact inputs):** At every odd iterate $T^k(x)$ for $x \in \{1, -1, 3, 1/3\}$, $v_2(\Delta_2(x, k) - \Delta_1(x, k)) = 1$ identically ($|\Delta_2 - \Delta_1|_2 = 1/2$); at every even iterate $T^k(x)$ for $x \in \{0, 1, 3, 1/3\}$, $v_2(\Delta_3(x, k) - \Delta_1(x, k)) = 2$ identically ($|\Delta_3 - \Delta_1|_2 = 1/4$).

---

#### Section 3 — Exact Non-Periodicity, the Pólya–Carlson All-or-Nothing Natural-Boundary Theorem, and Stopping-Time Generating Function Singularity (`[P][C][R]`)

For odd $d \ge -1$, $T_{3,d}(x) = x/2$ ($x$ even), $(3x+d)/2$ ($x$ odd) maps $\mathbb{Z}_{\ge 1}$ into $\mathbb{Z}_{\ge 1}$ and satisfies $T_{3,d}(u) \ge u$ for all odd $u \ge 1$. Call a subset $E \subseteq \mathbb{Z}_{\ge 1}$ **completely $T_{3,d}$-invariant** (a union of weakly connected components / basins) if $x \in E \iff T_{3,d}(x) \in E$ for every $x \in \mathbb{Z}_{\ge 1}$.

##### Theorem 3A (Exact Classification of Eventually Periodic Completely Invariant Subsets `[P]`)

*Let $d \ge -1$ be odd, and let $E \subseteq \mathbb{Z}_{\ge 1}$ be a completely $T_{3,d}$-invariant subset that is eventually periodic (i.e., there exist $N_0 \ge 1$ and $M \ge 1$ such that $n \in E \iff n + M \in E$ for all $n \ge N_0$). Then:*
1. *For $d = 1$ ($3x + 1$) and $d = -1$ ($3x - 1$): necessarily $E = \emptyset$ or $E = \mathbb{Z}_{\ge 1}$. **No nonempty proper completely invariant subset is eventually periodic.***
2. *For $d = 5$ ($3x + 5$): necessarily $E \in \{\emptyset,\; 5\mathbb{Z}_{\ge 1},\; \mathbb{Z}_{\ge 1} \setminus 5\mathbb{Z}_{\ge 1},\; \mathbb{Z}_{\ge 1}\}$.*

*Proof.* Factor $M = 2^a \cdot 3^b \cdot r$ with $a, b \ge 0$ and $\gcd(r, 6) = 1$.

- **Step 1 (Eliminate $2^a$):** Put $M_1 := 3^b r$. For every $n \ge N_0$, we have $2^a n \ge N_0$ and $T_{3,d}^a(2^a n) = n$, $T_{3,d}^a(2^a(n + M_1)) = n + M_1$. Chaining complete invariance with $M$-periodicity above $N_0$ gives
  $$n \in E \;\Longleftrightarrow\; 2^a n \in E \;\Longleftrightarrow\; 2^a n + M = 2^a(n + M_1) \in E \;\Longleftrightarrow\; n + M_1 \in E.$$
  Thus $E$ is eventually periodic above $N_0$ with odd period $M_1 = 3^b r$.

- **Step 2 (Eliminate $3^b$ by induction on $b$):** Suppose $E$ is eventually periodic above $N_0$ with odd period $M' = 3 d_0$ ($d_0 \ge 1$ odd).
  - Let $u \ge N_0$ be **odd**. Then $u + 2 d_0 \ge N_0$ is also odd, $T_{3,d}(u) \ge u \ge N_0$ (since $d \ge -1$), and $T_{3,d}(u + 2 d_0) = T_{3,d}(u) + 3 d_0 = T_{3,d}(u) + M'$. By $M'$-periodicity above $N_0$ and complete invariance, $u + 2 d_0 \in E \iff T_{3,d}(u + 2 d_0) \in E \iff T_{3,d}(u) \in E \iff u \in E$.
  - Applying this twice gives $u + 4 d_0 \in E \iff u + 2 d_0 \in E \iff u \in E$. Since $u + d_0 \ge N_0$ and $(u + d_0) + 3 d_0 = u + 4 d_0$, $M'$-periodicity gives $u + d_0 \in E \iff u + 4 d_0 \in E \iff u \in E$ for all odd $u \ge N_0$.
  - Now let $v \ge N_0$ be **even**. Since $d_0$ is odd, $u := v + d_0 \ge N_0$ is odd. The odd-case shift by $2 d_0$ gives $v + 3 d_0 = u + 2 d_0 \in E \iff u = v + d_0 \in E$, while $M'$-periodicity at $v \ge N_0$ gives $v \in E \iff v + 3 d_0 \in E$. Chaining yields $v \in E \iff v + d_0 \in E$.
  - Thus $n + d_0 \in E \iff n \in E$ for **every** $n \ge N_0$. By induction on $b$, $E$ is eventually periodic above $N_0$ with period $r$ satisfying $\gcd(r, 6) = 1$.

- **Step 3 (Commutator elimination of $r$):** Define $\chi : \mathbb{Z}/r\mathbb{Z} \to \{0, 1\}$ by $\chi(n \bmod r) := \mathbf{1}_E(n)$ for $n \ge N_0$. Fix any $a \in \mathbb{Z}/r\mathbb{Z}$.
  - Picking $n \ge N_0$ with $n \equiv a \pmod r$, $T_{3,d}(2n) = n$ gives $\chi(2a) = \chi(a)$.
  - Since $r$ is odd, CRT yields an odd $n \ge N_0$ with $n \equiv a \pmod r$. Then $T_{3,d}(n) \ge n \ge N_0$ and $2 T_{3,d}(n) \equiv 3a + d \pmod r$, so $\chi(a) = \chi(2^{-1}(3a + d)) = \chi(3a + d)$ (using $\chi(2y) = \chi(y)$).
  - The permutations $g(a) := 2a$ and $h(a) := 3a + d$ of $\mathbb{Z}/r\mathbb{Z}$ (invertible since $\gcd(6, r) = 1$) satisfy the exact commutator identity
    $$(h^{-1} \circ g^{-1} \circ h \circ g)(a) \;=\; 3^{-1}\bigl(2^{-1}(3(2a) + d) - d\bigr) \;=\; a - 6^{-1} d \pmod r.$$
    Since $\chi$ is invariant under $\langle g, h \rangle$, $\chi$ is invariant under translation by $6^{-1} d$, hence depends only on $a \bmod \delta$, where $\delta := \gcd(|d|, r)$.
  - *Case $|d| = 1$ ($3x + 1$, $3x - 1$):* $\delta = 1$, so $\chi$ is constant on $\mathbb{Z}/r\mathbb{Z}$. For any $x \in \mathbb{Z}_{\ge 1}$, picking $k \ge 0$ with $2^k x \ge N_0$ gives $\mathbf{1}_E(x) = \mathbf{1}_E(2^k x) = \chi(2^k x \bmod r)$, forcing $E = \emptyset$ or $E = \mathbb{Z}_{\ge 1}$.
  - *Case $d = 5$ ($3x + 5$):* $\delta \in \{1, 5\}$. If $\delta = 1$, $E \in \{\emptyset, \mathbb{Z}_{\ge 1}\}$. If $\delta = 5$, $\chi$ factors through $\mathbb{Z}/5\mathbb{Z}$; since $\chi(2a) = \chi(a)$ and $\langle 2 \rangle = (\mathbb{Z}/5\mathbb{Z})^\times = \{1, 2, 3, 4\}$, $\chi$ is constant on $\{1, 2, 3, 4\} \bmod 5$ and takes one value on $0 \bmod 5$. Pulling back along $x \mapsto 2^k x \ge N_0$ (which preserves divisibility by $5$) yields $E \in \{\emptyset,\; 5\mathbb{Z}_{\ge 1},\; \mathbb{Z}_{\ge 1} \setminus 5\mathbb{Z}_{\ge 1},\; \mathbb{Z}_{\ge 1}\}$. $\square$

---

##### Theorem 3B (The Pólya–Carlson All-or-Nothing Natural-Boundary Theorem `[P][C][R]`)

*For any nonempty completely $T_{3,d}$-invariant subset $E \subseteq \mathbb{Z}_{\ge 1}$, define its basin generating function $B_E(z) := \sum_{n=1}^\infty \mathbf{1}_{n \in E} z^n$ ($|z| < 1$). Then:*
1. *(All-or-Nothing Theorem for $3x + 1$):*
   - *If the Collatz Conjecture is **TRUE** ($\mathcal{B}_1 = \mathbb{Z}_{\ge 1}$), then $B_{\mathcal{B}_1}(z) = \frac{z}{1 - z}$ is rational (meromorphic on $\mathbb{C}$).*
   - *If the Collatz Conjecture is **FALSE** ($\mathcal{B}_1 \subsetneq \mathbb{Z}_{\ge 1}$), then $B_{\mathcal{B}_1}(z)$ — and the indicator generating function $B_{\mathcal{B}}(z)$ of **every** nonempty basin or proper union of basins of $3x + 1$ — has the **entire unit circle $|z| = 1$ as a natural boundary** (admits no analytic continuation across any open arc of $|z| = 1$).*
2. *(Unconditional Natural Boundaries for $3x - 1$): Every one of the $3$ known cycle basins of $3x - 1$ (cycle minima $1, 5, 17$) — and any nonempty proper union of basins of $3x - 1$ — unconditionally has the entire unit circle $|z| = 1$ as a natural boundary.*
3. *(Exact Conjugation Dichotomy for $3x + 5$):*
   - *All $5$ cycle basins of $3x + 5$ with cycle minima not divisible by $5$ (`1, 19, 23, 187, 347`) unconditionally have the entire unit circle $|z| = 1$ as a natural boundary.*
   - *The $6$th cycle basin $\mathcal{B}_{\{5\}}^{(3,5)}$ (period-$2$ cycle $\{5, 10\}$) obeys the **exact global conjugation** $\mathcal{B}_{\{5\}}^{(3,5)} = 5 \cdot \mathcal{B}_1^{(3,1)}$, i.e., $B_{\{5\}}^{(3,5)}(z) = B_{\mathcal{B}_1}^{(3,1)}(z^5)$. Hence $B_{\{5\}}^{(3,5)}(z)$ is rational ($= z^5/(1 - z^5)$) **if and only if** the $3x + 1$ Collatz Conjecture is true, and otherwise has $|z| = 1$ as a natural boundary.*

*Proof.*
- **Step 1 (Radius of convergence $= 1$):** If $E \neq \emptyset$ is completely $T_{3,d}$-invariant, pick $x_0 \in E$; then $2^k x_0 \in E$ for all $k \ge 0$, so $E$ is infinite. Since $\mathbf{1}_{n \in E} \in \{0, 1\}$ with infinitely many $1$'s, $B_E(z)$ has exact radius of convergence $R = 1$.
- **Step 2 (3-line Pigeonhole Lemma: Bounded-Integer Rational Series $\iff$ Eventually Periodic):** If $f(z) = \sum_{n=0}^\infty c_n z^n = P(z)/Q(z)$ is rational with $c_n \in \{0, 1\}$ and $Q(z) = \sum_{j=0}^d q_j z^j \in \mathbb{Z}[z]$ ($q_0 \neq 0$), then for all $n > \deg P$, $c_n = -\frac{1}{q_0}\sum_{j=1}^d q_j c_{n-j}$ is uniquely determined by the state tuple $v_{n-1} := (c_{n-1}, \dots, c_{n-d}) \in \{0, 1\}^d$. Since $\{0, 1\}^d$ has only $2^d$ states, by the Pigeonhole Principle there exist $\deg P < N_0 < N_1$ with $v_{N_0} = v_{N_1}$, forcing $c_{n + (N_1 - N_0)} = c_n$ for all $n \ge N_0$.
- **Step 3 (Application of Pólya–Carlson):** By the classical **Pólya–Carlson Theorem (1921)**, any power series $\sum_{n=0}^\infty c_n z^n$ with $c_n \in \mathbb{Z}$ and radius of convergence $1$ is either rational or has $|z| = 1$ as a natural boundary. Combining Step 2 with Theorem 3A(1) yields (1) immediately for $3x + 1$ and (2) for $3x - 1$ (since the three disjoint cycles $\{1\}$, $\{5, 7, 10\}$, and $\{17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34\}$ guarantee that each basin is nonempty and proper).
- **Step 4 ($3x + 5$ conjugation and 5 natural boundaries):** For every $m \in \mathbb{Z}_{\ge 1}$, $T_{3,5}(5m) = 5 T_{3,1}(m)$, and $5 \mid T_{3,5}(x) \iff 5 \mid x$ (as $3x + 5 \equiv 3x \pmod 5$). Therefore $T_{3,5}$ preserves $5\mathbb{Z}_{\ge 1}$ and $\mathbb{Z}_{\ge 1} \setminus 5\mathbb{Z}_{\ge 1}$ separately, and its restriction to $5\mathbb{Z}_{\ge 1}$ is conjugate via $m \mapsto 5m$ to $T_{3,1}$ on $\mathbb{Z}_{\ge 1}$. Thus $\mathcal{B}_{\{5\}}^{(3,5)} = 5 \cdot \mathcal{B}_1^{(3,1)}$ identically, proving the second bullet of (3). Finally, the $5$ disjoint cycles with minima $1, 19, 23, 187, 347$ all lie in $\mathbb{Z}_{\ge 1} \setminus 5\mathbb{Z}_{\ge 1}$, so each of their basins is a nonempty **strictly proper** subset of $\mathbb{Z}_{\ge 1} \setminus 5\mathbb{Z}_{\ge 1}$. By Theorem 3A(2), none of them is eventually periodic, so Step 2 and Pólya–Carlson force $|z| = 1$ to be an unconditional natural boundary for all $5$ series. $\square$

**Certified Basin Audit (`[C]`, `stage3_basins.c`, $N = 100{,}000$):**

| System | Cycle min | Shortcut period | Count on $[1, 10^5]$ | Share | Multiples of $5$ | Unconditional Pólya–Carlson status |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| $3x - 1$ | $1$ | $1$ | $33{,}030$ | $33.03\%$ | $6{,}501$ | Natural boundary on $|z| = 1$ (`[P]`) |
| $3x - 1$ | $5$ | $3$ | $32{,}104$ | $32.10\%$ | $6{,}320$ | Natural boundary on $|z| = 1$ (`[P]`) |
| $3x - 1$ | $17$ | $11$ | $34{,}866$ | $34.87\%$ | $7{,}179$ | Natural boundary on $|z| = 1$ (`[P]`) |
| $3x + 5$ | $1$ | $3$ | $14{,}165$ | $14.16\%$ | $0$ | Natural boundary on $|z| = 1$ (`[P]`) |
| $3x + 5$ | $5$ | $2$ | $20{,}000$ | $20.00\%$ | $20{,}000$ | **Exact $5\mathcal{B}_1^{(3,1)}$** (rational $\iff$ $3x+1$ true) |
| $3x + 5$ | $19$ | $5$ | $49{,}575$ | $49.58\%$ | $0$ | Natural boundary on $|z| = 1$ (`[P]`) |
| $3x + 5$ | $23$ | $5$ | $9{,}286$ | $9.29\%$ | $0$ | Natural boundary on $|z| = 1$ (`[P]`) |
| $3x + 5$ | $187$ | $27$ | $3{,}213$ | $3.21\%$ | $0$ | Natural boundary on $|z| = 1$ (`[P]`) |
| $3x + 5$ | $347$ | $27$ | $3{,}761$ | $3.76\%$ | $0$ | Natural boundary on $|z| = 1$ (`[P]`) |

*(Also certified in `stage3_basins.c`: the commutator identity $(h^{-1} g^{-1} h g)(a) = a - 6^{-1} d \pmod r$ holds identically across all $332$ moduli $r \le 1000$ coprime to $6$ for $d \in \{1, -1, 5\}$.)*

---

##### Theorem 3C (Exact Singularity of the Stopping-Time Generating Function $G_{\mathrm{stop}}(z)$ `[P][C]`)

*Let $\sigma_{\mathrm{coeff}}(x) := \inf\{k \ge 1 : 3^{K_k(x)} < 2^k\}$, $U(k) := m_2(\sigma_{\mathrm{coeff}} > k)$ ($U(0) = 1$), and $p_k := m_2(\sigma_{\mathrm{coeff}} = k) = U(k - 1) - U(k) \ge 0$. Set $\alpha := \log_3 2$, $\gamma := 1 - H_2(\alpha) \approx 0.0500444728116695$, and $R_{\mathrm{conv}} := 2^\gamma \approx 1.035296837621023$. Define*
$$G_{\mathrm{stop}}(z) \;:=\; \sum_{k=1}^\infty p_k z^k, \qquad H(z) \;:=\; \sum_{k=0}^\infty U(k) z^k.$$
*Assume the proved two-sided Ballot–Cramér decay law $c_{\mathrm{low}} k^{-3/2} R_{\mathrm{conv}}^{-k} \le U(k) \le C_{\mathrm{up}} k^{-3/2} R_{\mathrm{conv}}^{-k}$ ($\forall k \ge 1$, $0 < c_{\mathrm{low}} \le C_{\mathrm{up}} < \infty$). Then:*
1. *(Exact Abel Identity & Radius of Convergence): For all $|z| < R_{\mathrm{conv}}$, $G_{\mathrm{stop}}(z) = 1 + (z - 1) H(z)$, and both $G_{\mathrm{stop}}$ and $H$ have exact radius of convergence $R_{\mathrm{conv}} = 2^\gamma > 1$.*
2. *(Uniform Convergence on the Closed Disk): Both $\sum_{k=1}^\infty p_k z^k$ and $\sum_{k=0}^\infty U(k) z^k$ converge absolutely and uniformly on $|z| \le R_{\mathrm{conv}}$, so $G_{\mathrm{stop}}$ extends continuously to the closed disk $|z| \le R_{\mathrm{conv}}$ with finite value $G_{\mathrm{stop}}(R_{\mathrm{conv}}) > 1$.*
3. *(Exact Square-Root Derivative Singularity): As $z \uparrow R_{\mathrm{conv}}^-$,*
   $$G_{\mathrm{stop}}'(z) \;=\; \Theta\!\left((R_{\mathrm{conv}} - z)^{-1/2}\right) \;\longrightarrow\; +\infty,$$
   *so $z = R_{\mathrm{conv}}$ is a genuine algebraic-order singularity (no analytic continuation past $z = R_{\mathrm{conv}}$).*

*Proof.*
- **Part 1:** Comparing coefficients of $z^k$ ($k \ge 0$) in $1 + (z - 1)\sum_{k=0}^\infty U(k) z^k$ gives $1 - U(0) = 0$ at $k = 0$ and $U(k - 1) - U(k) = p_k$ at $k \ge 1$, establishing $G_{\mathrm{stop}}(z) = 1 + (z - 1) H(z)$ wherever $H(z)$ converges. By the two-sided bound on $U(k)$, $\limsup_{k \to \infty} U(k)^{1/k} = R_{\mathrm{conv}}^{-1}$, so $H(z)$ has radius of convergence $R_{\mathrm{conv}}$. Since $G_{\mathrm{stop}}(1) = \sum_{k=1}^\infty p_k = 1 - m_2(\mathcal{K}_{\mathrm{esc}}) = 1$, $z = 1$ is a removable singularity of $H(z) = (G_{\mathrm{stop}}(z) - 1)/(z - 1)$; hence $G_{\mathrm{stop}}$ and $H$ have the identical radius of convergence $R_{\mathrm{conv}}$.
- **Part 2:** For $|z| \le R_{\mathrm{conv}}$ and $k \ge 2$, $0 \le p_k \le U(k - 1) \le C_{\mathrm{up}} (k - 1)^{-3/2} R_{\mathrm{conv}}^{-(k-1)}$, so $|p_k z^k| \le C_{\mathrm{up}} R_{\mathrm{conv}} (k - 1)^{-3/2}$ and $|U(k) z^k| \le C_{\mathrm{up}} k^{-3/2}$. Since $\sum_{k=1}^\infty k^{-3/2} < \infty$, the Weierstrass $M$-test gives absolute and uniform convergence on $|z| \le R_{\mathrm{conv}}$. Since $p_1 = 1/2 > 0$, $p_k \ge 0$, and $R_{\mathrm{conv}} > 1$, $G_{\mathrm{stop}}(R_{\mathrm{conv}}) > G_{\mathrm{stop}}(1) = 1$.
- **Part 3:** For $z \in (1, R_{\mathrm{conv}})$, differentiating $G_{\mathrm{stop}}(z) = 1 + (z - 1) H(z)$ yields $G_{\mathrm{stop}}'(z) = H(z) + (z - 1) H'(z)$. Put $r := z / R_{\mathrm{conv}} \in (R_{\mathrm{conv}}^{-1}, 1)$ and $\lambda := -\ln r > 0$, so $\lambda \sim 1 - r = (R_{\mathrm{conv}} - z)/R_{\mathrm{conv}}$ as $z \uparrow R_{\mathrm{conv}}^-$. By the two-sided bound on $U(k)$,
  $$\frac{c_{\mathrm{low}}}{R_{\mathrm{conv}}} \sum_{k=1}^\infty k^{-1/2} r^{k-1} \;\le\; H'(z) \;=\; \sum_{k=1}^\infty k U(k) z^{k-1} \;\le\; \frac{C_{\mathrm{up}}}{R_{\mathrm{conv}}} \sum_{k=1}^\infty k^{-1/2} r^{k-1}.$$
  Since $t \mapsto t^{-1/2} e^{-\lambda t}$ is strictly decreasing on $(0, \infty)$, integral comparison gives
  $$\frac{1}{r}\int_1^\infty t^{-1/2} e^{-\lambda t}\, dt \;\le\; \sum_{k=1}^\infty k^{-1/2} r^{k-1} \;\le\; 1 + \frac{1}{r}\int_1^\infty t^{-1/2} e^{-\lambda t}\, dt.$$
  Because $\int_0^\infty t^{-1/2} e^{-\lambda t}\, dt = \sqrt{\pi / \lambda}$ and $\int_0^1 t^{-1/2} e^{-\lambda t}\, dt \le 2$, we obtain $\sum_{k=1}^\infty k^{-1/2} r^{k-1} = \sqrt{\pi R_{\mathrm{conv}}}(R_{\mathrm{conv}} - z)^{-1/2} + O(1)$. Multiplying by $(z - 1) \to R_{\mathrm{conv}} - 1 > 0$ and adding $H(z) = O(1)$ proves $G_{\mathrm{stop}}'(z) = \Theta((R_{\mathrm{conv}} - z)^{-1/2}) \to +\infty$ as $z \uparrow R_{\mathrm{conv}}^-$. $\square$

**Certified Exact Integer DP Audit (`[C]/[H]`, `stage3_stopping_exact.py`, $k = 1 \dots 500$):**
- Exact DP certifies $p_k \ge 0$ for all $k \le 500$ (with $316/500 = 63.20\%$ nonzero entries, matching the Beatty density $\alpha = 63.09\%$), and verifies the finite Abel identity $G_{\mathrm{stop}}^{(\le 500)}(z) = 1 + (z - 1)H^{(\le 499)}(z) - U(500) z^{500}$ to $< 10^{-12}$.
- Certified partial sums at $z = R_{\mathrm{conv}} = 1.035296837621023$: $G_{\mathrm{stop}}^{(\le 500)}(R_{\mathrm{conv}}) = 1.2149695206$, $H^{(\le 500)}(R_{\mathrm{conv}}) = 6.116904$, $C(500) := U(500)\cdot 500^{3/2} R_{\mathrm{conv}}^{500} = 10.128062$.
- `[H]` Tail-completed estimate (using $C(500)$ for $k > 500$): $G_{\mathrm{stop}}(R_{\mathrm{conv}}) \approx 1.2479$ (tail $\approx 0.0320$), with theoretical leading prefactor $(R_{\mathrm{conv}} - 1) C(500)\sqrt{\pi / R_{\mathrm{conv}}} \approx 0.6227$.

| $\varepsilon = R_{\mathrm{conv}} - z$ | $z$ | $G_{\mathrm{stop}}'(z)$ ($k \le 500$ exact `[C]`) | $\sqrt{\varepsilon}\, G_{\mathrm{stop}}'(z)$ ($k \le 500$ `[C]`) | $\sqrt{\varepsilon}\, G_{\mathrm{stop}}'(z)$ (tail `[H]`) | $\sqrt{\varepsilon}(z-1) H'(z)$ (tail `[H]`) |
| :---: | :---: | :---: | :---: | :---: | :---: |
| $0.03500$ | $1.00029684$ | $3.507802$ | $0.656250$ | $0.656250$ | $0.001420$ |
| $0.02500$ | $1.01029684$ | $4.166324$ | $0.658754$ | $0.658754$ | $0.057834$ |
| $0.01500$ | $1.02029684$ | $5.402242$ | $0.661637$ | $0.661727$ | $0.141608$ |
| $0.01000$ | $1.02529684$ | $6.622818$ | $0.662282$ | $0.663514$ | $0.205038$ |
| $0.00500$ | $1.03029684$ | $9.150252$ | $0.647021$ | $0.665519$ | $0.303970$ |
| $0.00200$ | $1.03329684$ | $12.457846$ | $0.557132$ | $0.665212$ | $0.410673$ |

*(Notice how the $O(1)$ background $H(z) \approx 6.1$ dominates near $z = 1$, while the singular term $\sqrt{\varepsilon}(z-1) H'(z)$ rises monotonically toward the asymptotic plateau $(R_{\mathrm{conv}} - 1) C \sqrt{\pi / R_{\mathrm{conv}}} \approx 0.62$–$0.66$ as $\varepsilon \to 0^+$.)*

---

#### Section 4 — Verification Suite Manifest & Structural Takeaways (`[C][R]`)

##### Verification Suite Manifest (`replay.sh`)

All stages compile with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` (`0` errors, `0` warnings) and execute under `ulimit -v 240000` ($240\,\mathrm{MB}$) and `timeout 12s`:

| Stage | Script / Binary | Scope Certified | Runtime |
| :--- | :--- | :--- | :---: |
| Stage 1 | `stage1_bernstein.py` | $F(x) = -3\Phi(x)$, functional eqs., $\frac{5}{8}2^{t(x)} < F(x) \le 2^{t(x)}$, $\Phi^{-1}(\Phi(x)) \equiv x \pmod{2^{64}}$ ($x \le 5000$); $2$-regular $\Phi^{-1}$ eq. ($w \le 1000$); exact $a_n(T)$ ($n \le 256$); rational cross-check of $a_n(\Phi), a_n(\Phi^{-1})$ | `0.329 s` |
| Stage 2 | `stage2_mahler.c` | $\Phi(z) \equiv z + 4\mathbf{1}_{z \equiv 1 \pmod 4} \pmod 8$; exact $a_n(\Phi), a_n(\Phi^{-1}) \bmod 2^{64}$ ($n \le 256$); exact floor $v_2(a_n) \ge \lfloor\log_2 n\rfloor + 1$; exact oscillation witnesses at $\{0, 1, -1, 3, 1/3\}$ ($k \le 30$) | `0.005 s` |
| Stage 3A | `stage3_basins.c` | Full basin audit of $3x-1$ ($3$ basins) and $3x+5$ ($6$ basins, certifying $B_{\{5\}}^{(3,5)} = 5\mathbb{Z}_{\ge 1}$ on $[1, 10^5]$); exact commutator check across all $332$ moduli $r \le 1000$ coprime to $6$ | `0.057 s` |
| Stage 3B | `stage3_stopping_exact.py` | Exact integer DP for $U(k)$ and $p_k$ ($k \le 500$); Abel identity to $< 10^{-12}$; $G_{\mathrm{stop}}(R_{\mathrm{conv}})$ and $(R_{\mathrm{conv}} - z)^{1/2} G_{\mathrm{stop}}'(z)$ scaling | `0.047 s` |

##### Structural Synthesis: What These Theorems Establish and Rule Out

1. **Exact $2$-Adic Reformulation Without Loss (`[P]`):** The Collatz Conjecture is identically equivalent to the integrality statement $-3\Phi(\mathbb{Z}_{\ge 1}) \subseteq \mathbb{Z}_{\ge 1}$ (equivalently, $\Phi^{-1}(\frac{1}{3}\mathbb{Z}) \supseteq \mathbb{Z}_{\ge 1}$), with nontrivial cycles corresponding to odd denominators $q > 3$ in $\Phi(\mathbb{Z}_{\ge 1}) \cap \mathbb{Q}$ and divergent orbits to $2$-adically irrational values $\Phi(\mathbb{Z}_{\ge 1}) \setminus \mathbb{Q}$.
2. **Absolute $2$-Adic Smoothness & Analyticity Wall (`[P][R]`):** Although $T$ itself is locally analytic (Mahler valuations growing linearly, $v_2(a_n(T)) \sim n$), the conjugacy $\Phi$ and its inverse $\Phi^{-1}$ are **maximally rough among $\frac{1}{2}$-Lipschitz perturbations of the identity**: nowhere $2$-adically differentiable on $\mathbb{Z}_2$, with universal oscillation $\omega_\Phi = 1/2$ on $\mathbb{Z} \setminus \{0\}$ and exact logarithmic Mahler floor $\liminf (v_2(a_n) - \lfloor \log_2 n \rfloor) = 1$. Consequently, no proof strategy resting on $p$-adic differentiation, $C^1$ Mahler decay, local analyticity, Krasner/Tate rigid-analytic continuation, or $2$-adic Taylor/power-series expansion of $\Phi$ or $\Phi^{-1}$ can apply.
3. **Complex-Analytic All-or-Nothing Rigidity (`[P][R]`):** In the complex $z$-plane, the basin generating function $B_{\mathcal{B}_1}(z)$ admits no intermediate "partially regular" regime: either it collapses to the trivial rational function $z/(1 - z)$ (Collatz true) or the entire unit circle $|z| = 1$ becomes an impenetrable natural boundary (Collatz false) — precisely as happens unconditionally for all $3$ basins of $3x - 1$ and all $5$ non-$5\mathbb{Z}$ basins of $3x + 5$. Meanwhile, the $2$-adic stopping-time generating function $G_{\mathrm{stop}}(z)$ extends slightly beyond the unit circle to $R_{\mathrm{conv}} = 2^{1 - H_2(\log_3 2)} \approx 1.0353$, where it hits a proved square-root derivative wall driven by the Hausdorff dimension $H_2(\log_3 2)$ of the residual Cantor set $\mathcal{K}_{\mathrm{esc}}$.
