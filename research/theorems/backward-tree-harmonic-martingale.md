# Stage-2 Certified Permanent-Theory Dossier #5 — `Theorem Φ`, `Theorem P3`, & Resolved `Conjecture W` (`M_∞ > 0`) (Critical Backward-Tree Harmonic Martingale & `3`-Adic Syracuse Density Floor)

> **Epistemic Status:** **`STAGE-2 CERTIFIED` (`Theorem Φ` Waves 85–86 + `Theorem P3` Wave 88–89, 100% elementary with zero external theorems; `Conjecture W` `M_∞ > 0` RESOLVED in Wave 100A and cross-model Stage-2 CERTIFIED in Wave 102 using ONLY Tao 2019 Prop. 1.14, Baker-free per Tao Remark 7.5 — see [`weighted-protected-inverse-tree.md`](weighted-protected-inverse-tree.md) §4, activating `Theorem P3` unconditionally to yield `\underline{\delta}_{\log}(\mathrm{Basin}(1)) \ge M_\infty / (20 \ln 2) > 0`!)**
> **Scope Boundary:** Sign-symmetric (`W_k^{(-)}(ξ) = W_k^{(+)}(-ξ)` via `x ↦ -x`, `F1`), so its target is unconditional harmonic divergence $\sum_{x \in \mathrm{Basin}(1)} 1/x = \infty$ and positive lower logarithmic density $\delta_{\log}(\mathrm{Basin}(1)) > 0$ (which hold for all three basins of $3n - 1$ as well), not cycle uniqueness of Collatz. The qualitative floor $M_\infty > 0$ is ineffective; an effective/sharp value (numerically $\approx 0.03$) remains open.

---

## 1. Operators, `Theorem Φ`, & Exact Spectrum (`[P][C]`)

For compressed Collatz $T(n) = n/2$ ($n$ even), $(3n+1)/2$ ($n$ odd), let $L_k := T_{\mathrm{pruned}}^{-k}(1)$ be the disjoint level-$k$ preimages of $1$ (pruning the trivial cycle edge $2 \to 1$), $w(x) := x \bmod 3 \in \{0, 1, 2\}$, and $\Phi_k := \sum_{x \in L_k} w(x)/x$.

Define on $\mathbb{Z}_3$ the backward harmonic transfer operator $L$ and its accelerated Syracuse version $L_{\mathrm{acc}}$:
$$(Lh)(x) := \frac{1}{2} h(2x) + \mathbf{1}_{x \equiv 2 \pmod 3}\,\frac{3}{2}\,h\!\left(\frac{2x - 1}{3}\right), \qquad (L_{\mathrm{acc}} h)(x) := 3 \sum_{\substack{a \ge 1 \\ 2^a x \equiv 1 \pmod 3}} 2^{-a}\,h\!\left(\frac{2^a x - 1}{3}\right).$$
Set $W_k := L^k w$ (minimum over $3$-adic units $m_k := \min_{\xi \in \mathbb{Z}_3^\times} W_k(\xi)$) and $D_n := L_{\mathrm{acc}}^n 1$ (monotone minimum $M_n := \min_{\xi \in \mathbb{Z}_3^\times} D_n(\xi) \downarrow M_\infty := \lim_{n \to \infty} M_n = \inf_{n \ge 1} M_n$; by a.e. martingale convergence $D_n = \mathbb{E}[W_\infty \mid \mathcal{F}_n]$, $\operatorname{ess\,inf}_{\mathbb{Z}_3^\times} W_\infty \ge M_\infty$).

> **Theorem Φ (Backward-Tree Harmonic Martingale & `3`-Adic Random-Walk Structure, `[P][C]`):**
> 1. **Exact Martingale Identity:** With sums over $x \in L_k$,
>    $$\Phi_{k+1} - \Phi_k \;=\; \frac{3}{2}\!\left(\sum_{x \equiv 8(9)} \frac{1}{x} - \sum_{x \equiv 5(9)} \frac{1}{x}\right) + \sum_{x \equiv 2(9)} \frac{3}{2x(2x-1)} + \sum_{x \equiv 8(9)} \frac{6}{2x(2x-1)} - \frac{3}{4}\mathbf{1}_{k=1}.$$
>    Moreover $\sum_{k=0}^K \Phi_k \le 2 \sum_{x \in \mathrm{Basin}(1),\, x \le 2^K} 1/x$.
> 2. **Exact Annealed Spectrum & Freezing:** For $qn + 1$ (any odd $q \ge 3$), the annealed Perron eigenvalue at inverse temperature $\beta$ is $\lambda_q(\beta) = 2^{-\beta}(1 + q^{\beta - 1})$, giving $\lambda_q(1) = 1$ for every $q$, discriminated by drift $(\ln \lambda_q)'(1) = \ln(\sqrt{q}/2)$ ($-0.143841$ for $q = 3$ vs $+0.111572$ for $q = 5$). For $q = 3$, $\lambda_3(p) < 1$ on $1 < p < 2$ ($W_k \to W_\infty$ in $L^p(\mathbb{Z}_3)$ with $\int W_\infty \,d\mu = 1$), $\lambda_3(2) = 1$ is $L^2$-critical ($\mathbb{E}[W_k^2] \sim 0.355 k$), and the free energy $f_{\mathrm{ann}}(\beta) = \ln \lambda_3(\beta)$ freezes at $\beta_c = 1.403680$ ($1/v_{\min} = 41.6776$, Lagarias–Weiss constant).
> 3. **Random-Walk Density, Spine, & Odometer:** The Haar-adjoint $(L^* g)(u) = \frac{1}{2}[g(u/2) + g((3u+1)/2)]$ identifies $W_k$ as the density of the affine random walk on $\mathbb{Z}_3$ started from $w\cdot\mathrm{Haar}$ (stationary limit $W_\infty\,d\mathrm{Haar} = \text{Tao's }\mathbb{Z}_3\text{ Syracuse law }\mu_\infty$, $D_n(x) = 3^n \mathbb{P}(\mathrm{Syr}_\infty \equiv x \bmod 3^n) = \mathbb{E}[W_\infty \mid x \bmod 3^n]$). For $x \equiv 2 \pmod 3$,
>    $$W_k(x) = \frac{3}{2}\sum_{i < I} 4^{-i} W_{k - 1 - 2i}(y_i) + 4^{-I} W_{k - 2I}(4^I x), \qquad y_i = \frac{2 \cdot 4^i x - 1}{3},\quad y_{i+1} = 4 y_i + 1,$$
>    and $i \mapsto y_i \bmod 3^s$ is a bijection $\mathbb{Z}/3^s \to \mathbb{Z}/3^s$ (the $3$-adic odometer).
> 4. **Ball-Propagation Dichotomy & Finite-Certificate No-Go:** For every $3$-adic ball $B = a + 3^s \mathbb{Z}_3$, $m_k \ge \frac{3}{4}\,4^{-(3^s - 1)} \min_{1 \le j \le 2\cdot 3^s} \inf_B W_{k-j}$ (either $\liminf m_k > 0$, or $\inf_B W_k \to 0$ on every ball). No finite-level adversarial operator $F(\varphi) = \min_{\text{lifts}} L^j \varphi$ can satisfy $F(\varphi) \ge \varphi$ for nonzero $\varphi$ on units ($\|F(\varphi)\|_1 < \|\varphi\|_1$ by mass conservation).
> 5. **No-Dive Lemma & Best Unconditional Floor:** For all units $x$ and $n, j \ge 1$, $\min_{x' \equiv x \pmod{3^n}} D_{n+j}(x') \ge M_{j+1} D_n(x)$ (at $j = 1$, $\min_d D_{n+1}(x + 3^n d) \ge \frac{2}{7} D_n(x)$). Combining $j = 22$ with exact $M_{23} = 0.036486$ gives unconditionally $M_n \ge (0.036486)^{\lceil (n-1)/22 \rceil} = e^{-0.1505 n}$.

---

## 2. Direct Unconditional Bridge (`Theorem P3`, Stage-2 Certified)

> **Theorem P3 (Unconditional `D_n`-to-`Basin(1)` Bridge, `[P][C]`):**
> 1. **Exact Path Sandwich:** Letting $D_{n+1}^{\le K}(x)$ restrict $L_{\mathrm{acc}}$-paths $\gamma$ to total halvings $e_\gamma \le K$, for every unit $x \in \mathbb{Z}_3^\times$ and every $K \ge 1$,
>    $$\sum_{n \ge 0} D_{n+1}^{\le K}(x) \;\le\; \sum_{k=0}^{K} W_k(x) \;\le\; \frac{8}{3} \sum_{n \ge 0} D_{n+1}^{\le K}(x)$$
>    (with sharp upper constant $8/3$: for $c \equiv 1 \pmod 3$, $\sum_{j \ge 0} 2^{-j} w(2^j c) = 8/3 = \frac{8}{3} w(c)$; for $c \equiv 2 \pmod 3$, $10/3 = \frac{5}{3} w(c)$).
> 2. **Uniform Chernoff Tail & Cesàro Lower Bound:** Using the direct per-step bound $3\sum_a 2^{-a/2} \le 3\sqrt{2}$ (yielding $D_{n+1}(x) - D_{n+1}^{\le K}(x) \le 2(3\sqrt{2})^n 2^{-K/2}$, or $2 \cdot 6^n 2^{-K/2}$ via $\mathbb{E}[2^b] = 3/2$), for every unit $x \in \mathbb{Z}_3^\times$ and every $K \ge 1$,
>    $$\sum_{k=0}^{K} W_k(x) \;\ge\; \sum_{n=1}^{\lfloor K/5 \rfloor + 1} D_n(x) \;-\; 2.62 \cdot 2^{-0.083 K}$$
>    (optimizing the Chernoff parameter reaches $n \le 0.2487 K$, with true threshold $K/2$).
> 3. **Direct `Basin(1)` Harmonic-Sum & Log-Density Corollaries (`x = 1`):** Since every non-empty $n$-step path from $1$ corresponds to an odd $c \in \mathrm{Basin}(1)$ with $c \le 2^K$ and $2^e > 3^n c$ (empty path $n = 0, c = 1$ gives $m = 2^K$), with trivial-cycle loop factor $\sum_{j \ge 0} (3/4)^j = 4$,
>    $$\sum_{\substack{c \text{ odd},\, c \in \mathrm{Basin}(1) \\ c \le 2^K}} \frac{w(c)}{c} \;\ge\; \frac{1}{4} \sum_{n=1}^{\lfloor K/5 \rfloor} D_n(1) - O(1), \qquad \sum_{\substack{c \text{ odd},\, c \in \mathrm{Basin}(1) \\ c \le 2^K}} \frac{1}{c} \;\ge\; \frac{1}{8} \sum_{n=1}^{\lfloor K/5 \rfloor} D_n(1) - O(1).$$
>    Including even multiples ($2^j c$, factor $2$) gives unconditionally:
>    - **$\sum_{n \ge 1} M_n = \infty \implies \sum_{x \in \mathrm{Basin}(1)} \frac{1}{x} = \infty$**;
>    - **$M_\infty > 0 \implies \delta_{\log}(\mathrm{Basin}(1)) \ge \frac{M_\infty}{20 \ln 2} > 0$**.

---

## 3. `Conjecture W` (`M_∞ > 0`) — **STAGE-2 RESOLVED** (Wave 100A / Wave 102)

- **Theorem (`Conjecture W` Resolved, `[P][C][R]`):** Both *(Weak)* $\sum_{n \ge 1} M_n = \infty$ and *(Strong)* $M_\infty := \lim_{n \to \infty} M_n = \inf_{n \ge 1} M_n > 0$ are **PROVED** in [`weighted-protected-inverse-tree.md`](weighted-protected-inverse-tree.md) §4 (using ONLY Tao 2019 Prop. 1.14, Baker-free, zero Petojević–Tamura input; independently confirmed by El Jaouhari Thm A(1)), activating `Theorem P3` unconditionally to give $\underline{\delta}_{\log}(\mathrm{Basin}(1)) \ge M_\infty / (20 \ln 2) > 0$ via the minimal Tao-only route.
- **Exact & Beam Computational Baseline (`[C]`, Waves 86–89; sharp effective constant remains open):**
  - Exact `W_k` minimum: $m_{50}^{(3)} = 0.035383$ ($k \cdot m_k = 1.769$, rising monotonically), while $5n + 1$ decays exponentially to $m_{44}^{(5)} = 8.21 \times 10^{-6}$ ($4{,}700\times$ separation).
  - Exact monotone `D_n` minimum: $M_{15} = 0.044113$, …, **$M_{23} = 0.036486$** ($M_{24} = 0.036252$ verified on $30{,}590 / 30{,}594$ level-$15$ classes; rigorous $F$-table lower bounds $M_{24} \ge 0.02419$, $M_{25} \ge 0.02258$).
  - High-precision beam upper bounds (width $150$–$1000$, tolerance $\le 5 \times 10^{-6}$): $M_{30} \le 0.033940$, $M_{40} \le 0.032372$, **$M_{50} \le 0.031708$** — local exponent $\theta_{\mathrm{loc}} = -\Delta\ln M / \Delta\ln n$ drops monotonically $0.44 \to 0.27 \to 0.16 \to 0.14 \to 0.08$, refuting power-law $0.44$ and staying above $0.031$ through $n = 50$.
  - Single-point $D_n(1)$ dips to $0.3634$ ($n = 27$) and settles near $0.51 \pm 0.01$ ($n = 50..62$), matching the renewal prediction $0.497$ for $\delta = 1$.
- **Historical Note (Wave 89 Obstruction Superseded):** Pure $L^p$ bounds and independent-subtree odometer models (`M_n \approx n^{-1.29}`) failed to establish $M_\infty > 0$; Dossier #8 §4 bypassed them via central-block integer-spacing histograms (`(3)`) + Tao Prop. 1.14 mixing on a single favorable unit class. An effective quantitative bound near the numerical value $M_\infty \approx 0.03$ remains open.
