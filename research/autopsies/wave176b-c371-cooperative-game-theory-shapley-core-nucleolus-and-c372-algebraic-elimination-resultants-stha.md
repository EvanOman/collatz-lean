# Wave 176B — Continent 371 (Cooperative Game Theory: Exact Shapley, Banzhaf, Bondareva–Shapley Core & Schmeidler Nucleolus) & Continent 372 (Algebraic Elimination Theory: Exact Sylvester/Bézout Resultants, Discriminants, Sturm–Habicht PRS & Real-Root Anatomy)

- **Scope:** Elimination Filter Tests **398–399** (Published Continents **371–372**; Candidate Dossier **#152**; fast-kill C11 verification, `0` LOC Lean per `docs/METHODOLOGY.md`).
- **Independent Replay Verification:** Both C11 suites compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings) and independently replayed under `ulimit -v 240000` and `timeout 12s` per binary (`EXIT 0`):
  - **Continent 371 (Cooperative Game Theory):** 4 pillars, `11.53 s` total, exact Harsanyi/Shapley/Banzhaf/Bondareva–Shapley LP/Kohlberg nucleolus certification (peak error `1.735e-18`), `9` proved theorems `[P][C]`, `17/17` asymptotic real-cycle null (`max |z_W| = 1.53`, `max |z_P| = 1.60`).
  - **Continent 372 (Algebraic Elimination Theory):** 5 binaries, `10.14 s` total, `5,908 / 5,908` exact `Sturm–Habicht PMV == Hermite Bareiss` cross-certifications (`0` disagreements up to `K = 89, S = 162`, `~14,800`-bit resultants/discriminants), `8` proved theorems `[P][C]`, all non-tautological real-cycle invariants null (`|z_W| <= 0.91`), and exact Bézout tautology dissection.
- **Gate-0 Verdict:** **BOTH CONTINENTS CLOSED — STRUCTURALLY COMPLETE, GATE-0 NEGATIVE.** Neither TU cooperative-game allocations/cores/nucleoli nor exact algebraic elimination invariants (resultants, discriminants, Sturm–Habicht subresultant defects, real-root counts, or Schreier Cauchy-index certificates) separate `3x+1` from cycling `q = 3` controls or yield a non-tautological global obstruction to nontrivial `3x+1` cycles.

---

# Part I — Continent 371 (Elimination Filter Test 398): Cooperative Game Theory (TU Games)

# Cooperative Game Theory on Affine Syracuse Dynamics: Exact Shapley Values, Banzhaf Power, Bondareva–Shapley Cores, and Schmeidler Nucleoli

## 1. Executive Summary & Gate-0 Verdict

We investigate whether Transferable-Utility (TU) cooperative game theory—specifically exact Shapley values $\phi_i$, Banzhaf power indices $\beta_i$, Harsanyi dividends $c_v(S)$, Bondareva–Shapley Core non-emptiness and Least-Core margins $\varepsilon^*$, Schmeidler Pre-Nucleoli $\eta_i$, and convexity/submodularity defects—separates the classical $3x+1$ Syracuse map from cycling affine controls ($3x-1$, $3x+5$, $5x+1$, $3x-5$, $3x+17$, $3x+65$, $3x+257$) or distinguishes genuine integer cycles from matched $(K, S_2)$ primitive rational bridges.

- **Gate-0 Separation Verdict `[R]`:** **ELIMINATED (Strict Null).** Across four orthogonal constructions—(I) binary bit-coalition games ($n \le 12$), (II) Schreier $\mathcal{G}_p(q,d)$, mod-$2^k$ residue graphs, and prime-smoothness coalition games, (III) 256-bit Haar-orbit residue-class and multi-cycle basin-sharing games, and (IV) the complete atlas of $339$ primitive positive real cycles ($|d| \le 255$ odd plus three $5x+1$ cycles, $K \le 89$) versus $5\times$ matched $(K, S_2)$ rational bridges—no cooperative-game invariant separates $3x+1$ from cycling $q=3$ controls, and all $17$ cycle-game invariants vanish to statistical null on asymptotic real cycles ($x_{\min} \ge |d|$: max $|z_{\text{Welch}}| = 1.53$, max $|z_{\text{pair}}| = 1.60$).
- **Low-Anchor Confound Exposed `[R]`:** On unstratified $3x+d$ ($d > 0$), the coarse $6$-block log-diameter Banzhaf–Shapley divergence $\|\hat{\beta} - \hat{\phi}\|_2$ registers $z_{\text{pair}} = -3.22$ ($z_{\text{Welch}} = -2.29$). Stratification reveals this signal is $100\%$ concentrated in the low-anchor regime $x_{\min} < |d|$ ($z_{\text{pair}} = -3.04$) and collapses to $z_{\text{pair}} = +0.22$ ($z_{\text{Welch}} = +0.15$) on asymptotic cycles ($x_{\min} \ge |d|$).
- **Structural Theorems Proved & Certified `[P][C]`:** Nine exact cooperative-game theorems are proved and machine-certified to $< 10^{-11}$ (peak error $1.735 \times 10^{-18}$), including an exact alternating-geometric Banzhaf law $\beta_i(v_{\mathrm{val}}^{(3,1)}) = (-1)^{i+1} 2^{1-i}$, an exact carry-game Least-Core quantization law $\varepsilon^* = -(1 - 1/\lceil\log_2 q\rceil)$, universal Shapley–Banzhaf–Nucleolus coincidence $\eta = \phi = \beta = \frac{1}{2}\deg$ on all graph-cut games, $2$-connected Nucleolus collapse $\eta_u = 1 - 1/n$ on vertex-connectivity games, total positivity of prime-smoothness games, and exact Littlechild–Owen Airport duality for cycle peak suppression.

---

## 2. Exact Cooperative-Game Solver & Verification Protocol

For every TU game $(N, v)$ on $n \le 12$ players ($v(\emptyset) = 0$, $M = 2^n$ coalitions), our C11 engine certifies five independent algebraic identities on every instance `[C]`:

1. **Harsanyi Dividends & Dual-Path Power Indices:** Exact Fast Möbius Inversion computes $c_v(S) = \sum_{T \subseteq S} (-1)^{|S|-|T|} v(T)$ and verifies inverse reconstruction $\max_S |v(S) - \sum_{T \subseteq S} c_v(T)| < 10^{-11}$. Both $\phi_i$ and $\beta_i$ are computed independently via marginal sums and via Harsanyi identities $\phi_i = \sum_{S \ni i} c_v(S)/|S|$, $\beta_i = \sum_{S \ni i} c_v(S)/2^{|S|-1}$, certifying efficiency $|\sum_i \phi_i - v(N)| < 10^{-11}$ and identity agreement $< 10^{-11}$.
2. **Primal–Dual Bondareva–Shapley Least-Core:** Solving the $(n+1)$-row Dual LP $\min \{\mu v(N) - \sum_S \lambda_S v(S) : \sum_S \lambda_S = 1,\; \sum_{S \ni i} \lambda_S = \mu,\; \lambda_S \ge 0\}$ via fresh-factorization `long double` Revised Simplex yields exact balanced weights $\tilde{\lambda}_S = \lambda_S/\mu$ ($\sum_{S \ni i} \tilde{\lambda}_S = 1$) and primal payoff $(x^*, \varepsilon^*)$ maximizing $\min_{\emptyset \subsetneq S \subsetneq N}(x(S) - v(S))$ subject to $x(N) = v(N)$. Primal feasibility, balance error, and duality gap $|\varepsilon^* - \text{dual}|$ are certified to $< 10^{-10}$ (typically $10^{-18}$). Core $\neq \emptyset \iff \varepsilon^* \ge 0$.
3. **Sequential-LP Pre-Nucleolus with Independent Kohlberg Verification:** Iteratively fixing coalitions with $\lambda_S^* > 0$ strictly increases equation-basis rank by $\ge 1$ per step (terminating in $\le n-1$ solves). Every output $\eta$ ($n \le 8$) is independently certified via Kohlberg's Theorem (1971): at every distinct surplus level $\alpha_k$, an auxiliary LP verifies $\max\{t : \sum_{S \in \mathcal{B}(\alpha_k, \eta)} (t + u_S)\mathbf{1}_S = \mathbf{1}_N,\; u_S \ge 0\} > 0$.
4. **Unit Certifications `[C]`:** Three textbook benchmarks—3-player majority ($\varepsilon^* = -1/3$, $\eta = \phi = (\frac{1}{3}, \frac{1}{3}, \frac{1}{3})$, $\beta = (\frac{1}{2}, \frac{1}{2}, \frac{1}{2})$), 3-player glove ($\text{Core} = \{e_0\}$, $\phi = (\frac{2}{3}, \frac{1}{6}, \frac{1}{6})$, $\beta = (\frac{3}{4}, \frac{1}{4}, \frac{1}{4})$, $\eta = e_0$), and 3-player Talmud bankruptcy ($E=400, c=(100,200,300)$: $\phi_0 = 66.\overline{6} \neq \eta_0 = 50$, $\eta = (50, 125, 225)$)—pass with error $< 10^{-12}$ and Kohlberg status `1`.

---

## 3. Pillar I: Collatz Bit-Coalition Games ($n \le 12$)

Identify coalition $S \subseteq \{0, \dots, n-1\}$ with odd integer $x(S) = 1 + 2\sum_{i \in S} 2^i \in [1, 2^{n+1}-1]$. We evaluate three canonical bit-register games across eight maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `3x-5`, `3x+17`, `3x+65`, `3x+257`).

### 3.1 Carry-Threshold Simple Voting Game $v_{\mathrm{carry}}^{(q,d)}(S) = \mathbf{1}[q x(S) + d \ge 2^{n+1}]$

**Theorem 1.1 (Veto, Least-Core Quantization, & MSB Banzhaf Asymptotics) `[P][C]`.**
$v_{\mathrm{carry}}^{(q,d)}$ is a monotone weighted voting game with weights $w_i = 2^i$ and exact integer quota $Q(n, q, d) = \lceil (2^{n+1} - d - q)/(2q) \rceil$.
1. *(Veto/Core Criterion)* Whenever $v(\emptyset)=0$ and $v(N)=1$, $\mathrm{Core}(v_{\mathrm{carry}}^{(q,d)}) \neq \emptyset$ iff bit $n-1$ is a veto player iff $Q \ge 2^{n-1} \iff (q-2)2^n < q - d$. *Proof:* In a monotone simple game, $x \in \mathrm{Core}$ forces $x_i \ge 0$, $x(N)=1$, and $x(S)=1$ for every winning $S$, hence $\mathrm{supp}(x)$ must lie inside $\bigcap_{S \in \mathcal{W}} S$, which is non-empty iff the highest-weight player $n-1$ belongs to every winning coalition, i.e. $w(N \setminus \{n-1\}) = 2^{n-1}-1 < Q$. (Certified at $3x-5, n=2$: $Q=2=2^{n-1}$, $\mathrm{Core}=\{e_1\}$, $\varepsilon^* = 0$.) For all $n \ge 4$ and $q+d < 2^{n+1}$, the Core is empty.
2. *(Exact Least-Core Quantization)* Let $k \ge 2$ satisfy $2^{n-k} \le Q < 2^{n-k+1}$ (asymptotically $k = \lceil \log_2 q \rceil$). Since $\sum_{i < n-k} 2^i = 2^{n-k}-1 < Q$, every winning coalition meets the top $k$ bits $\{n-k, \dots, n-1\}$. Summing the $k$ Bondareva–Shapley balance equations gives $k\mu \ge \sum_{S \in \mathcal{W}} \lambda_S = 1$, hence $\varepsilon^* = \mu - 1 \ge -(k-1)/k$, achieved by partitioning $N$ into $\{n-1\}, \dots, \{n-k+1\}$ and the remainder:
$$\varepsilon^*\bigl(v_{\mathrm{carry}}^{(q,d)}\bigr) = -\frac{k - 1}{k} \xrightarrow{n \to \infty} -\left(1 - \frac{1}{\lceil \log_2 q \rceil}\right) = \begin{cases} -1/2 & (q = 3), \\ -2/3 & (q = 5). \end{cases}$$
3. *(MSB Banzhaf Limit)* Bit $n-1$ is pivotal iff $w(S \setminus \{n-1\}) \in [Q - 2^{n-1}, Q - 1] \cap [0, 2^{n-1}-1]$, giving $\beta_{n-1} = Q / 2^{n-1} \to 2/q$ ($2/3$ for $q=3$; $2/5$ for $q=5$).
4. *(Gate-0 Blindness)* For all even $n \ge 4$, $Q(n, 3, 1) = Q(n, 3, -1) = (2^n - 1)/3$, so $3x+1$ and cycling $3x-1$ yield identical voting games. $\square$

| Map | $n$ | $Q$ | Core | $\phi_{\text{MSB}}$ | $\beta_{\text{MSB}}$ | $\varepsilon^*$ | $\|\phi - \eta\|_2$ | $\|\hat{\beta}-\hat{\phi}\|_2$ | Kohlberg |
| :--- | ---: | ---: | :---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `3x+1` | 8 | 85 | NO | 0.60357 | 0.66406 | -0.50000 | 0.32807 | 0.11610 | 1 |
| `3x-1` | 8 | 85 | NO | 0.60357 | 0.66406 | -0.50000 | 0.32807 | 0.11610 | 1 |
| `3x+5` | 8 | 84 | NO | 0.60000 | 0.65625 | -0.50000 | 0.32146 | 0.11389 | 1 |
| `5x+1` | 8 | 51 | NO | 0.42976 | 0.39844 | -0.66667 | 0.21106 | 0.09858 | 1 |
| `3x-5` | 8 | 86 | NO | 0.60714 | 0.67188 | -0.50000 | 0.33321 | 0.11338 | 1 |
| `3x+257` | 8 | 42 | NO | 0.39286 | 0.32812 | -0.66667 | 0.24817 | 0.11070 | 1 |
| `3x+1` | 12 | 1365 | NO | 0.60455 | 0.66650 | -0.50000 | — | 0.11651 | — |
| `5x+1` | 12 | 819 | NO | 0.43038 | 0.39990 | -0.66667 | — | 0.09877 | — |
| `3x+257` | 12 | 1322 | NO | 0.59527 | 0.64551 | -0.50000 | — | 0.11797 | — |

*(Note: at $n=8$, $3x+257$ has $Q = 42 \in [32, 63]$ giving $k=3$ and $\varepsilon^* = -2/3$, reverting to $k=2$, $\varepsilon^* = -1/2$ by $n=12$, matching Theorem 1.1 exactly.)*

### 3.2 Bit-Valuation Game $v_{\mathrm{val}}^{(q,d)}(S) = v_2(q x(S) + d) - v_2(q + d)$ & Glide-Drop Game $v_{\mathrm{drop}, t}^{(q,d)}$

**Theorem 1.2 (Exact Alternating-Geometric Banzhaf Law, Least-Core, & 2-Adic Congruence) `[P][C]`.**
1. *(Exact Banzhaf Formula for $3x+1$)* For every even $n \ge 2$ and every bit $i \in \{0, \dots, n-1\}$,
$$\beta_i\bigl(v_{\mathrm{val}}^{(3,1)}\bigr) = (-1)^{i+1} 2^{1-i}.$$
*Proof:* Flipping bit $i$ changes $v_2(3x(S)+1)$ only on the unique lower-bit mask $S_{<i}^*$ satisfying $2^{i+1} \mid 3x(S_{<i}^*)+1$ (density $2^{-i}$). On the upper $n-1-i$ free bits, one side is pinned to valuation $i+1$ while the other traverses all residues mod $2^{n-1-i}$ with its unique $2^{n-1-i}$-multiple hitting the exact power $2^{n+2}$ (valuation jump $n-i$), producing the exact dyadic sum $\sum_{k=1}^{n-2-i} k 2^{n-2-i-k} + (n-i) = 2^{n-1-i}$, hence conditional mean jump $(-1)^{i+1} \cdot 2$ and $\beta_i = (-1)^{i+1} 2^{1-i}$. $\square$
2. *(Exact Complement-Pair Least-Core & 2-Adic Sign Law)* Across all maps, $\mathrm{sgn}(\phi_0) = \mathrm{sgn}(\beta_0) = -(-1)^{(q+d)/2}$. On $3x+1$ (even $n$), the alternating mask $S^*$ achieving $3x(S^*)+1 = 2^{n+2}$ pairs with $N \setminus S^*$ to certify $\varepsilon^* = \frac{1}{2}(v(N) - v(S^*) - v(N \setminus S^*)) = -n/2$ and convexity defect $\delta_{\mathrm{conv}} = n$ exactly (verified for $n=4,6,8,10,12$; max certification error $1.735 \times 10^{-18}$).
3. *(2-Adic Blindness)* $v_{\mathrm{val}}^{(3,1)}$ and cycling $v_{\mathrm{val}}^{(3,257)}$ are **identically equal** on all $32/32$ coalitions at $n=5$, differing only at the single coalition $x=85$ ($3 \cdot 85 + 1 = 256$) at $n=6$ ($1/64$) and $n=7$ ($1/128$).

| Map ($n=8$) | $v_{\mathrm{val}}(N)$ | $\phi_0$ | $\beta_0$ | $\varepsilon^*_{\mathrm{val}}$ | $\|\phi-\eta\|_{\mathrm{val}}$ | $\delta_{\mathrm{conv}}^{\mathrm{val}}$ | $\varepsilon^*_{\mathrm{drop},4}$ | $\|\phi-\eta\|_{\mathrm{drop},4}$ | Kohlberg |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `3x+1` | -1.00 | -1.8143 | -2.0000 | -4.000 | 2.2286 | 8.00 | -8.9845 | 1.8695 | 1 |
| `3x-1` | +1.00 | +1.8107 | +1.9922 | -3.500 | 1.8185 | 7.00 | -7.1377 | 1.6490 | 1 |
| `3x+5` | -2.00 | -1.8107 | -1.9922 | -3.000 | 1.7445 | 6.00 | -5.9799 | 2.3167 | 1 |
| `5x+1` | +1.00 | +1.9798 | +1.9922 | -3.500 | 1.8302 | 7.00 | -4.7292 | 5.2044 | 1 |
| `3x-5` | +2.00 | +1.8143 | +2.0000 | -3.500 | 2.1253 | 7.00 | -5.4015 | 3.2266 | 1 |
| `3x+17` | -1.00 | -1.8107 | -1.9922 | -3.500 | 1.7340 | 7.00 | -5.5641 | 3.1486 | 1 |
| `3x+65` | -1.00 | -1.8107 | -1.9922 | -3.500 | 1.8001 | 7.00 | -9.1500 | 2.1520 | 1 |
| `3x+257` | -1.00 | -1.8107 | -1.9922 | -3.500 | 1.8159 | 7.00 | -6.9219 | 1.1632 | 1 |

At $n=8$ on $v_{\mathrm{val}}^{(3,1)}$, exact Harsanyi dividend support counts by coalition size $|S|=1,\dots,8$ are $(2, 3, 5, 8, 11, 10, 5, 1)$ (Fibonacci prefix before carry wraparound), while $\phi = (-1.81429, +1.00000, -0.31429, +0.16667, -0.06429, +0.03333, -0.01429, +0.00714)$ tracks $\beta = (-2, +1, -\frac{1}{2}, +\frac{1}{4}, -\frac{1}{8}, +\frac{1}{16}, -\frac{1}{32}, +\frac{1}{64})$. On multi-step glide-drop games $v_{\mathrm{drop}, t}(S) = \log_2 x(S) - \log_2 |T^t(x(S))| - v_{\mathrm{raw}}(\emptyset)$ ($t \in \{1, 2, 4, 8\}$), all eight maps exhibit empty Cores and overlapping parameter bands (`3x+1` sits strictly between `3x+65` and `3x-1` at $t=4$ and $t=8$), refuting Gate-0 bit-game separation `[R]`.

---

## 4. Pillar II: Graph-Myerson, Connectivity, & Prime-Divisor Games

We analyze undirected Collatz Schreier graphs $\mathcal{G}_p(q, d)$ on $\mathbb{Z}/p\mathbb{Z}$ with transitions $x \mapsto (qx+d)\cdot 2^{-1}, 2^{-2} \bmod p$ ($p \in \{5, 7, 11, 13\}$) and mod-$2^k$ odd-residue $2$-lift graphs $G_k^{(q,d)}$ ($k=3 \implies n=4$; $k=4 \implies n=8$), alongside prime-smoothness coalition games on $N = \{2, 3, 5, 7, 11, 13, 17, 19\}$.

**Theorem 2.1 (Universal Shapley–Banzhaf–Nucleolus Identity on Graph-Cut Games) `[P][C]`.**
For any (possibly irregular, weighted) graph $G=(V,E)$, the internal-edge game $v_{\mathrm{cut}}(S) = |E(G[S])|$ is convex with exact Shapley and Banzhaf values $\phi_u = \beta_u = \frac{1}{2}\deg(u)$. Moreover, the surplus $s(S, \phi) = \frac{1}{2}\sum_{u \in S} \deg(u) - |E(G[S])| = \frac{1}{2}|\partial S|$ satisfies $s(S, \phi) = s(V \setminus S, \phi)$ for all $S$. Every surplus level $\mathcal{B}(\alpha, \phi)$ is therefore closed under complementation and strictly balanced, so by Kohlberg's Theorem **$\eta = \phi = \beta = \frac{1}{2}\deg$ identically on every graph** and $\varepsilon^*(v_{\mathrm{cut}}) = \frac{1}{2}\lambda_{\min}(G)$ (half the global min-cut). $\square$

**Theorem 2.2 (Vertex-Connectivity Non-Submodularity & $2$-Connected Nucleolus Collapse) `[P][C]`.**
Unlike the edge-subset graphic matroid rank, the vertex-induced connectivity game $v_{\mathrm{conn}}(S) = |S| - c(G[S])$ is neither convex nor submodular in general (refuting naive matroid-rank transfer: $\Delta = +1$ on $P_3$, $\Delta = -1$ on $C_4$ `[R]`). Nevertheless, $v_{\mathrm{conn}}$ is **always totally balanced with non-empty Core** (assigning $0$ to one root per component and $1$ elsewhere lies in the Core). Whenever $G$ is $2$-connected on $n$ vertices, all $(n-1)$-subsets have value $n-2$, forcing exact Least-Core $\varepsilon^* = 1/n$ and collapsing the Schmeidler Nucleolus to the **uniform payoff** $\eta_u = 1 - 1/n$ regardless of degree asymmetry. $\square$

**Theorem 2.3 ($\mathbb{F}_p^\times$-Conjugacy Blindness on Schreier Graphs) `[P][C]`.**
For every prime $p \nmid qd$, scaling $\psi(x) = (d' d^{-1} \bmod p)x$ is an exact graph isomorphism $\mathcal{G}_p(q, d) \cong \mathcal{G}_p(q, d')$. Consequently, no graph cooperative-game invariant (cut, connectivity, or Myerson synergy $v_{\mathrm{Myer}}(S) = \sum_{C \in S/G} \binom{|C|}{2}$) can separate $3x+1$ from any cycling $3x+d$ with $p \nmid d$.

| Graph ($n, |E|$) | $2$-conn | Cut $\varepsilon^*$ | Cut $\|\phi-\eta\|$ | Conn $\varepsilon^*$ | Conn $(c_D, s_D)$ | Conn $\|\phi-\eta\|$ | Myerson $\varepsilon^*$ |
| :--- | :---: | ---: | ---: | ---: | :---: | ---: | ---: |
| $\mathcal{G}_5(3x\pm 1)$ $(5,5)$ | 0 | 0.500 | 0.000 | 0.250 | $(1,1)$ | 0.000 | 2.000 |
| $\mathcal{G}_5(3x\pm 5)$ $(5,6)$ | 0 | 0.000 | 0.000 | 0.000 | $(0,1)$ | 0.000 | 0.000 |
| $\mathcal{G}_5(5x+1)$ $(5,7)$ | 1 | 1.000 | 0.000 | 0.200 | $(2,1)$ | 0.365 | 2.000 |
| $\mathcal{G}_7(\text{all } 5)$ $(7,8)$ | 0 | 0.500 | 0.000 | 0.167 | $(1,1)$ | 0.258 | 3.000 |
| $\mathcal{G}_{11}(3x+d)$ $(11,18)$ | 1 | 1.000 | — | 0.091 | $(2,1)$ | — | 5.000 |
| $\mathrm{Mod}2^4(3x+1)$ $(8,13)$ | 0 | 0.500 | 0.000 | 0.143 | $(1,1)$ | 0.244 | 3.500 |
| $\mathrm{Mod}2^4(3x-1)$ $(8,14)$ | 1 | 1.500 | 0.000 | 0.125 | $(2,1)$ | 0.170 | 3.500 |
| $\mathrm{Mod}2^4(3x+5)$ $(8,12)$ | 1 | 1.000 | 0.000 | 0.125 | $(1,1)$ | 0.346 | 3.500 |
| $\mathrm{Mod}2^4(5x+1)$ $(8,11)$ | 0 | 0.500 | 0.000 | 0.143 | $(2,1)$ | 0.286 | 3.500 |

On $\mathcal{G}_{13}$ ($n=13$, $22$ edges), exact $2^{13}$ connectivity-rank Shapley values match $20{,}000$-permutation Monte Carlo within max error $0.0058\text{--}0.0114$, and all four $q=3$ maps are identically equal (`phi_rank_gini = 0.07516`, `div_bp = 0.01099`).

**Theorem 2.4 (Total Positivity of Prime-Smoothness Coalition Games) `[P][C]`.**
Let $N = \{2, 3, 5, 7, 11, 13, 17, 19\}$ and $v(S) = \mathbb{P}(\mathrm{rad}(Z) \subseteq S)$ for any integer ensemble $Z$. Expanding $v(S) = \sum_{T \subseteq S} \mathbb{P}(\mathrm{rad}(Z) = T) u_T(S)$ identifies the exact Harsanyi dividends $c_v(T) = \mathbb{P}(\mathrm{rad}(Z) = T) \ge 0$. Hence every Collatz prime-smoothness game is **totally positive (strictly convex, $\delta_{\mathrm{conv}} = 0$)** with non-empty Core containing $\phi$. Because $\gcd(q, d) = 1$, prime $q$ is an exact null player ($\phi_q = \beta_q = \eta_q = 0$, pinning $\varepsilon^* = 0$), while prime $2$ is an exact veto player for step-numerators $|qx+d|$ and a null player for odd images $|T(x)|$ and cycle denominators $|2^S - q^K|$. $\square$

Over $20{,}000$ odd starts ($x \le 39{,}999$) and cycle denominators $|2^S - q^K|$ ($1 \le K \le 30$, $S \in [\lceil K \log_2 q\rceil - 2, \lceil K \log_2 q\rceil + 3]$), every smoothness game satisfies $\delta_{\mathrm{conv}} = 0$, $\mathrm{Core} \neq \emptyset$, $\varepsilon^* = 0$, and Kohlberg status `1` `[C]`:

| Prime-Smoothness Game ($n=8$) | $v(N)$ | $\|\phi-\eta\|_2$ | $\|\hat{\beta}-\hat{\phi}\|_2$ | $\phi_2$ | $\phi_3$ | $\phi_5$ | $\phi_7$ | $\eta_2$ | $\eta_5$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Step-Numerator $|3x+1|$ | 0.02705 | 0.00563 | 0.03003 | 0.0092 | 0.0000 | 0.0042 | 0.0035 | 0.0042 | 0.0038 |
| Step-Numerator $|3x-1|$ | 0.02735 | 0.00575 | 0.03010 | 0.0094 | 0.0000 | 0.0042 | 0.0036 | 0.0043 | 0.0039 |
| Step-Numerator $|3x+5|$ | 0.02730 | 0.00575 | 0.02963 | 0.0093 | 0.0000 | 0.0042 | 0.0036 | 0.0042 | 0.0039 |
| Step-Numerator $|5x+1|$ | 0.02220 | 0.00456 | 0.02976 | 0.0071 | 0.0042 | 0.0000 | 0.0028 | 0.0033 | 0.0000 |
| Step-Numerator $|3x-5|$ | 0.02710 | 0.00563 | 0.03052 | 0.0093 | 0.0000 | 0.0042 | 0.0035 | 0.0043 | 0.0038 |
| Odd Image $|T_{3,1}(x)|$ | 0.02665 | 0.00190 | 0.00247 | 0.0000 | 0.0000 | 0.0064 | 0.0053 | 0.0000 | 0.0050 |
| Odd Image $|T_{5,1}(x)|$ | 0.02200 | 0.00228 | 0.00599 | 0.0000 | 0.0062 | 0.0000 | 0.0041 | 0.0000 | 0.0000 |
| Cycle Denom $|2^S - 3^K|$ | 0.07821 | 0.00000 | 0.00000 | 0.0000 | 0.0000 | 0.0251 | 0.0168 | 0.0000 | 0.0251 |
| Cycle Denom $|2^S - 5^K|$ | 0.06111 | 0.00185 | 0.01620 | 0.0000 | 0.0343 | 0.0000 | 0.0093 | 0.0000 | 0.0000 |

All four $q=3$ maps agree within sampling noise on both step-numerator and odd-image smoothness games, confirming zero Gate-0 separation `[R]`. On $|2^S - 3^K|$ ($1 \le K \le 30$), every $19$-smooth value has $\le 2$ prime factors, forcing $\eta = \phi = \beta$ identically by Theorem 2.1 `[P][C]`.

---

## 5. Pillar III: Haar-Orbit Residue Games & Multi-Cycle Basin Sharing

On $4{,}096$ independent $256$-bit Haar-random odd orbits ($L=48$ Syracuse steps, exact $320$-bit arithmetic) across all five maps and residue spaces $\bmod\, 3, 5, 7$ and odd $\bmod\, 16$ ($n=8$):

- **Internal-Transition Flow Game $v_{\mathrm{trans}}(S)$ `[P][C]`:** As an additive (self-loop) plus weighted-cut game, Theorem 2.1 guarantees $\delta_{\mathrm{conv}} = 0$, $\mathrm{Core} \neq \emptyset$, and $\eta = \phi = \beta$ (`|phi-eta| = 0.0000` across all $20$ map–modulus pairs).
- **Max-Contiguous-Run Game $v_{\mathrm{run}}(S)$ `[R]`:** On odd $\bmod\, 16$ ($n=8$) and $\bmod\, 7$ ($n=7$), all five maps are statistically indistinguishable, while $\bmod\, 5$ collapses to $\varepsilon^* = 0$ only on trivial divisibility ($5 \mid d$ on `3x+5`, `3x-5`; $5 \mid q$ on `5x+1`), leaving `3x+1` ($\varepsilon^* = 7.647$) and `3x-1` ($\varepsilon^* = 7.651$) indistinguishable:

| Map (Haar $4{,}096 \times 48$) | `odd16` $v_{\mathrm{trans}}\,\varepsilon^*$ | `odd16` $v_{\mathrm{run}}\,\varepsilon^*$ | `odd16` $\|\phi-\eta\|_2$ | `odd16` $\delta_{\mathrm{conv}}$ | `mod7` $v_{\mathrm{run}}\,\varepsilon^*$ | `mod5` $v_{\mathrm{run}}\,\varepsilon^*$ | Kohlberg |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `3x+1` | 2.994 | 4.4846 | 2.6207 | 1.663 | 5.2204 | 7.6474 | 1 |
| `3x-1` | 2.988 | 4.4798 | 2.5842 | 1.683 | 5.2092 | 7.6511 | 1 |
| `3x+5` | 2.996 | 4.4745 | 2.6331 | 1.708 | 5.2229 | 0.0000 | 1 |
| `5x+1` | 3.009 | 4.4783 | 2.6364 | 1.675 | 5.2487 | 0.0000 | 1 |
| `3x-5` | 3.061 | 4.4826 | 2.6036 | 1.683 | 5.2274 | 0.0000 | 1 |

On multi-cycle maps ($10{,}000$ odd starts, $x \le 19{,}999$), two contrasting basin games emerge `[P][C]`:
1. **Mod-16 Basin-Capture Game (Convex):** $v_{\mathrm{cap}}(S) = \mathbb{P}(\text{terminal cycle residues} \subseteq S)$ is totally positive ($\delta_{\mathrm{conv}} = 0$, $\mathrm{Core} \neq \emptyset$), ranging from a dictator game on `3x+1` ($\mathrm{Gini}(\phi) = 7/8 = 0.8750$, $\varepsilon^* = 0$) to near-uniform capture on `3x+139` ($K=74$ cycle capturing $99.3\%$, $\varepsilon^* = 0.12410 \approx 1/8$, $\mathrm{Gini} = 0.0063$).
2. **Predecessor-Union Coverage Game (Submodular, Empty Core):** Let $U_j$ be the odd residues $\bmod\, 128$ landing in cycle $C_j$, and $v_{\mathrm{cov}}(S) = |\bigcup_{j \in S} U_j|/64$. Whenever all $m \ge 2$ cycle basins are dense $\bmod\, 128$, $v_{\mathrm{cov}}(S) = 1$ for every $S \neq \emptyset$, yielding exact Bondareva–Shapley blocking sum $m > 1 = v(N)$ and exact Least-Core $\varepsilon^* = -(m-1)/m$:

| Multi-Cycle Map | Cycles $m$ | Top Basin Share | `Mod16` Cap $\varepsilon^*$ | `Mod16` Gini | `Pred128` Core | `Pred128` $\varepsilon^*$ | Blocking $\sum \tilde{\lambda}_S v(S)$ | `Pred128` $\|\phi-\eta\|_2$ |
| :--- | ---: | ---: | ---: | ---: | :---: | ---: | ---: | ---: |
| `3x-1` | 3 | 35.0% ($K=7$) | 0.00000 | 0.5346 | NO | -0.66667 | 3.0000 | 0.00000 |
| `3x+5` | 6 | 49.7% ($K=3$) | 0.01808 | 0.4794 | NO | -0.83333 | 6.0000 | 0.00000 |
| `3x+17` | 3 | 61.6% ($K=18$) | 0.08796 | 0.2956 | NO | -0.66667 | 3.0000 | 0.00000 |
| `3x+23` | 4 | 47.8% ($K=26$) | 0.07753 | 0.3645 | NO | -0.75000 | 4.0000 | 0.00000 |
| `3x+139` | 2 | 99.3% ($K=74$) | 0.12410 | 0.0063 | — | — | — | — |
| `5x+1` | 3 (+96% div) | 2.2% ($K=3$) | 0.00000 | 0.6513 | NO | -0.35938 | 2.0156 | 0.08293 |
| `3x+1` (ctrl) | 1 | 100.0% ($K=1$) | 0.00000 | 0.8750 | — | — | — | — |

---

## 6. Pillar IV: Complete Real-Cycle Cooperative-Game Atlas ($339$ Cycles vs $5\times$ Bridges)

Enumerating all primitive positive real cycles of $3x+d$ (odd $|d| \le 255$, $\gcd(C, 6|d|) = 1$) plus the three primitive cycles of $5x+1$ yields **$339$ canonical cycles** ($K_{\max} = 89$; $316$ with $K \ge 3$; $158$ with $3 \le K \le 10$; $258$ with $K \ge 6$; $3x+d$ split: $242$ with $d>0$, $94$ with $d<0$, $171$ low-anchor $x_{\min} < |d|$, $165$ asymptotic $x_{\min} \ge |d|$). Böhm–Sontag log-valuations match exact integers to max error $1.776 \times 10^{-15}$ across all $K \le 89$ `[C]`. Each cycle ($K \ge 3$) is paired against $5$ uniformly sampled primitive $(K, S_2)$ rational bridges rotated to start at $x_{\min}$.

**Theorem 4.1 (Cycle Peak Suppression as a Littlechild–Owen Airport Game) `[P][C]`.**
Sorting $y_j = \log_2 x_j$ descending ($y_{(0)} \ge \dots \ge y_{(K-1)}$) with gaps $g_r = y_{(r-1)} - y_{(r)} \ge 0$, the peak-suppression game $v_{\mathrm{peak}}(S) = y_{(0)} - \max_{j \notin S} y_j$ (with $\max_\emptyset = y_{(K-1)}$) has non-negative Harsanyi dividends supported solely on prefixes $c_v(\{(0),\dots,(r-1)\}) = g_r \ge 0$. Thus $v_{\mathrm{peak}}$ is **always convex** with non-empty Core, exact closed-form $O(K^2)$ Shapley $\phi_{(m)} = \sum_{r=m+1}^{K-1} g_r/r$, and Banzhaf $\beta_{(m)} = \sum_{r=m+1}^{K-1} g_r/2^{r-1}$ (certified against full $2^K$ enumeration across all $158$ cycles with $3 \le K \le 10$). $\square$

**Theorem 4.2 (Universal Empty Core of Block Log-Diameter Games) `[P][C]`.**
Partitioning any non-constant cycle ($K \ge 6$) into $n=6$ contiguous arc blocks $B_0, \dots, B_5$, the log-diameter game $v_{\mathrm{bspan}}(S) = \mathrm{diam}(\bigcup_{b \in S} B_b)$ is strictly submodular on all $S \neq \emptyset$ (gap-bridging superadditive at $S = \emptyset$) and **always has empty Core** ($0/258$ real cycles and $0/1{,}290$ bridges): the $\le 2$-block coalition $S^* = \{b_{\min}, b_{\max}\}$ already satisfies $v(S^*) = v(N)$, while $v(N \setminus S^*) > 0$ gives the immediate $2$-set blocking certificate $v(S^*) + v(N \setminus S^*) > v(N)$ and $\varepsilon^* \le -\frac{1}{2}v(N \setminus S^*) < 0$. $\square$

### Stratified Real-Cycle vs Matched-Bridge Scorecard

| Cooperative-Game Invariant | Stratum | $n$ | Real Mean | Bridge Mean | $z_{\text{Welch}}$ | $z_{\text{pair}}$ | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| Airport peak $\phi$-Gini | Asymptotic ($x_{\min} \ge |d|$) | 162 | 0.49548 | 0.50018 | -0.91 | -0.85 | `[R]` Null |
| Airport $\|\hat{\beta}-\hat{\phi}\|_2$ | Asymptotic ($x_{\min} \ge |d|$) | 162 | 0.24218 | 0.23806 | +0.33 | +1.09 | `[R]` Null |
| Octave cut $\phi$-Gini | Asymptotic ($x_{\min} \ge |d|$) | 162 | 0.14545 | 0.14621 | -0.15 | -0.17 | `[R]` Null |
| Octave edge density | Asymptotic ($x_{\min} \ge |d|$) | 162 | 0.58991 | 0.59568 | -0.32 | -0.42 | `[R]` Null |
| Blk6 span Core rate | All $K \ge 6$ | 258 | 0.00000 | 0.00000 | 0.00 | 0.00 | `[P]` Thm 4.2 |
| Blk6 span $\varepsilon^*/v(N)$ | Asymptotic ($x_{\min} \ge |d|$) | 140 | -0.33412 | -0.32530 | -0.97 | -1.40 | `[R]` Null |
| Blk6 span $\|\phi-\eta\|_2/v(N)$ | Asymptotic ($x_{\min} \ge |d|$) | 140 | 0.14845 | 0.14755 | +0.20 | +0.21 | `[R]` Null |
| Blk6 span $\|\hat{\beta}-\hat{\phi}\|_2$ | **Unstratified $d>0$** | 174 | 0.05013 | 0.05489 | -2.29 | **-3.22** | Confound |
| Blk6 span $\|\hat{\beta}-\hat{\phi}\|_2$ | **Low-Anchor ($x_{\min} < |d|$)** | 118 | 0.05179 | 0.05782 | -2.28 | **-3.04** | Artifact |
| Blk6 span $\|\hat{\beta}-\hat{\phi}\|_2$ | **Asymptotic ($x_{\min} \ge |d|$)** | 140 | 0.04808 | 0.04777 | +0.15 | **+0.22** | `[R]` Null |
| Blk6 span $\|\hat{\beta}-\hat{\phi}\|_2$ | $d>0$, Asymptotic | 56 | 0.04662 | 0.04871 | -0.65 | -1.13 | `[R]` Null |
| Blk6 span $\|\hat{\beta}-\hat{\phi}\|_2$ | $d<0$, Asymptotic | 84 | 0.04905 | 0.04713 | +0.69 | +1.00 | `[R]` Null |
| Blk6 rank $\varepsilon^*/v(N)$ | Asymptotic ($x_{\min} \ge |d|$) | 140 | 0.03767 | 0.03691 | +0.78 | +0.81 | `[R]` Null |
| Blk6 peak $\|\phi-\eta\|_2/v(N)$ | Asymptotic ($x_{\min} \ge |d|$) | 140 | 0.12225 | 0.12175 | +0.21 | +0.23 | `[R]` Null |
| Exact $K \le 10$ rank $\varepsilon^*/v(N)$ | Asymptotic ($x_{\min} \ge |d|$) | 90 | 0.04561 | 0.04361 | +0.44 | +1.11 | `[R]` Null |
| Exact $K \le 8$ rank $\|\phi-\eta\|_2/v(N)$ | Asymptotic ($x_{\min} \ge |d|$) | 90 | 0.02696 | 0.03044 | -1.53 | -1.60 | `[R]` Null |
| Exact $K \le 10$ cyc+oct $\|\hat{\beta}-\hat{\phi}\|_2$ | Asymptotic ($x_{\min} \ge |d|$) | 90 | 0.00661 | 0.00715 | -0.81 | -0.83 | `[R]` Null |
| Exact $K \le 8$ peak $\|\phi-\eta\|_2/v(N)$ | Asymptotic ($x_{\min} \ge |d|$) | 90 | 0.10976 | 0.10897 | +0.18 | +0.31 | `[R]` Null |

*(On $G_{\mathrm{cyc+oct}}$ for $3 \le K \le 8$, every cycle and bridge is $2$-connected, verifying Theorem 2.2's exact $\varepsilon^* = 1/K$ across all $148 + 740 = 888$ instances. The two $K=3$ cycles of $5x+1$ likewise show $|z_{\text{Welch}}| \le 0.89$.)*

---

## 7. Synthesis, Obstruction Diagnosis, & Epistemic Ledger

Cooperative game theory yields clean structural exact laws on Collatz bit-registers, modular graphs, prime smoothness, and cycle geometry, yet **fails Gate-0 separation uniformly** for three structural reasons:
1. **Local $2$-Adic & Modular Conjugacy Blindness `[P]`:** Finite-bit valuation games cannot see cycling shifts with high $v_2(d'-d)$ ($3x+1 \equiv 3x+257$ through $n=5$); carry voting games depend only on the integer quota $Q$ ($3x+1 \equiv 3x-1$ for all even $n$); and Schreier graphs $\mathcal{G}_p(q,d)$ are $\mathbb{F}_p^\times$-isomorphic for all $p \nmid qd$.
2. **Global Haar & Rational-Bridge Universality `[C][R]`:** On $256$-bit Haar orbits, transition and run-length coalition games are governed solely by uniform $2$-adic mixing; on asymptotic real cycles ($x_{\min} \ge |d|$), every cooperative-game statistic (Shapley Gini, Banzhaf–Shapley divergence, Core emptiness, Least-Core $\varepsilon^*$, Nucleolus distance, convexity defect) matches random primitive $(K, S_2)$ rational bridges within $1.6\sigma$.
3. **Universal Game-Class Rigidities `[P]`:** Cut games force $\eta = \phi = \beta$, $2$-connected connectivity games force uniform $\eta_u = 1 - 1/n$, prime-smoothness and peak-suppression games are unconditionally convex (non-empty Core), and block log-diameter games unconditionally have empty Core—rendering Core non-emptiness a topological tautology of the game class rather than a dynamical obstruction to integer cycles.

| Claim Class | Tag | Summary |
| :--- | :---: | :--- |
| Thms 1.1, 1.2, 2.1, 2.2, 2.3, 2.4, 4.1, 4.2 + Basin Coverage $\varepsilon^* = -(m-1)/m$ | `[P][C]` | Proved closed-form cooperative-game laws; machine-certified to $< 10^{-11}$ (Kohlberg `1` on $100\%$ of solved nucleoli). |
| Vertex-connectivity submodularity (`v_conn`) | `[R]` | Refuted ($\Delta = +1$ on $P_3$, $\Delta = -1$ on $C_4$); corrected to universal total balancedness + $2$-connected collapse. |
| Gate-0 map & asymptotic-cycle separation | `[R]` | Refuted across all 4 pillars; unstratified $z_{\text{pair}}=-3.22$ traced to low-anchor ($x_{\min} < |d|$) artifact ($+0.22$ asymptotic). |
| Future cooperative-game route to Collatz no-cycle proof | `[H]` | Closed without a non-local integer-divisibility payoff sensitive to $\gcd(2^S - 3^K, B)$ beyond $2$-adic/log-scale geometry. |

---

# Part II — Continent 372 (Elimination Filter Test 399): Algebraic Elimination Theory

# Algebraic Elimination Theory on Collatz Cycle, Characteristic, and Transfer Polynomials (Continent 372 / Filter Test 399)

**Epistemic Tags:** `[P]` Proved theorem; `[C]` Computationally certified via exact 64-bit-limb BigInt and dual-61-bit-prime modular arithmetic (`p1 = 2^61 - 1`, `p2 = 2^61 - 31`, `0` disagreements across `5,908` Sturm–Habicht vs. Hermite certifications); `[R]` Refuted hypothesis; `[H]` Heuristic/open.

---

## Executive Summary & Gate-0 Verdict

We execute a complete algebraic elimination investigation of the Collatz dynamical system across three univariate integer polynomial families: (i) monic **Böhm–Sontag cycle polynomials** $f_{\mathbf{v}}(t) = \sum_{j=0}^{K-1} 2^{A_j} t^{K-1-j} \in \mathbb{Z}[t]$ ($A_0 = 0$, $A_j = \sum_{i<j} v_i$, $S = A_K$), (ii) **mod-$p$ Schreier adjacency characteristic polynomials** $\chi_p^{(q,d)}(t) = \det(tI - A(\mathcal{G}_p(q,d)))$ across the 5-map control gauntlet (`3x+1`, `3x-1`, `3x+5`, `3x-5`, `5x+1`) plus Abelian `3x+0`, and (iii) **mod-$2^k$ Syracuse transfer polynomials** $\psi_k^{(q,d)}(t) = \det(tI - 2^{k-1} P_k^{(q,d)})$.

- **Structural Yield (`[P][C]`):** Eight exact algebraic elimination theorems are proved and certified with `0` exceptions: Eneström–Kakeya root exclusion and exact $t = -2$ boundary law (**Theorem 1.1**), the Non-Decreasing Valuation Minimal-Real-Root Theorem via telescoping positive-definite quadratic decomposition (**Theorem 1.2**), the Steiner $(K-4)$-Defect and Geometric-Prefix Hermite Rank-Drop Law (**Theorem 1.3**), the Exact Cyclic-Shift Resultant Identity and Shift-Invariant Norm (**Theorem 2.1**), the Exact $2$-Adic Resultant Formula and Primitive Cyclotomic Collapse (**Theorem 2.2**), the Exact Steiner Discriminant and Newton-Polygon $v_2(\mathrm{Disc})$ Law (**Theorem 2.3**), the Bézout Cycle-Divisibility Theorem (**Theorem 2.4**), and the Mod-$2^k$ Transfer Nilpotent Universality Theorem (**Theorem 3.1**), alongside zero-floating-point Algebraic Ramanujan Certificates via Sturm–Habicht Cauchy indices and Hermite–Sylvester quadratic forms $H_{12-t^2}$.
- **Gate-0 Separation Verdict (`[R][C]` — NEGATIVE):** Across the complete real-cycle atlas (`339` primitive positive cycles: `336` for `3x+d`, odd $|d| \le 255$, $\gcd(C, 6|d|) = 1$, plus `3` for `5x+1`; `331` with $K \ge 2$ up to $K=89, S=162$) versus `5x` matched $(K, S)$ primitive rational bridges (`1,655` bridges with matched $x_{\min}$-anchoring and cyclic averaging), **zero non-tautological elimination invariants separate real cycles from matched bridges or distinguish `3x+1` from cycling maps**. Every continuous or structural elimination invariant—real-root fraction $r_{\mathbb{R}}/(K-1)$ (`Welch z = -0.01`, `Paired z = -0.08`; asymptotic cyclic-averaged `Paired z = -0.10`), normalized shift-invariant log-resultant $\frac{1}{KS}\ln \mathcal{R}_{\mathrm{inv}}$ (`Welch z = -0.17`; asymptotic `z = -0.91`), $v_2(\mathcal{R}_{\mathrm{inv}})/(KS)$ (`z = -0.86`), $v_3(\mathrm{Res})$ (`z = -0.48`), normalized log-discriminant $\frac{1}{KS}\ln|\mathrm{Disc}|$ (`z = -0.12`; asymptotic `z = -0.02`), and Sturm–Habicht defect rate (`z = +0.74`; asymptotic `z = +0.23`)—is statistically null. The lone large divergence, Bézout divisibility fraction $\rho_{\mathrm{div}} = \ln\gcd(\mathcal{R}_{\mathrm{inv}}, |2^S-q^K|)/\ln|2^S-q^K|$ (`Welch z = +22.71`, `Paired z = +23.19`; asymptotic `z = +13.18`), is **100% tautological**: an exact algebraic restatement of $(2^S - q^K) \mid d f_{\mathbf{v}}(q)$ via Theorem 2.4, leaving the total algebraic norm $\ln \mathcal{R}_{\mathrm{inv}}$ completely unperturbed.

---

## 1. Pillar 1 — Sturm–Habicht Subresultants, Descartes' Rule, & Real-Root Anatomy

For a monic polynomial $P(t) \in \mathbb{Z}[t]$ of degree $n \ge 1$, the principal Sturm–Habicht coefficients $s_j = \mathrm{stha}_j(P) = \delta_{n-1-j}\mathrm{sres}_j(P, P')$ ($\delta_k = (-1)^{k(k+1)/2}$, $s_n = 1$, $s_{n-1} = n$, $s_0 = \mathrm{Disc}(P)$) coincide identically by the Borchardt–Jacobi–Habicht identity with the leading principal minors $\Delta_m = \det(H(P)_{[0..m-1]})$ of the integer Hermite Hankel matrix $H_{i,j} = N_{i+j} = \sum_\alpha \alpha^{i+j}$ ($s_{n-m} = \Delta_m$ for all $1 \le m \le n$). We compute $s_j$ via exact signed subresultant PRS (cross-verified modulo $p_1 = 2^{61}-1$ and $p_2 = 2^{61}-31$ against direct Sylvester minor determinants) and independently compute $\mathrm{rank}(H)$ and $\mathrm{sig}(H)$ via exact fraction-free $1\times 1 + 2\times 2$ symmetric Bareiss congruence. Across `215` algebra stress-test polynomials (regular, defective zero-blocks, non-squarefree), `3,824` exhaustive and structured cycle words, `58` Schreier/transfer polynomials, `331` real cycles (up to $K = 89$), and `1,480` matched bridges ($K \le 35$)—**`5,908` total polynomials**—$\mathrm{PMV}(s_n,\dots,s_0) = \mathrm{sig}(H(P)) = r_{\mathbb{R}}(P)$ and $n - \deg\gcd(P, P') = \mathrm{rank}(H(P))$ hold with **`0` disagreements** `[C]`.

**Theorem 1.1 (Descartes–Eneström–Kakeya Root Exclusion & $t = -2$ Boundary Law) `[P][C]`.**
Let $\mathbf{v} = (v_0,\dots,v_{K-1}) \in \mathbb{Z}_{\ge 1}^K$ ($K \ge 2$).
1. Every complex root $\alpha$ of $f_{\mathbf{v}}(t)$ lies in the annulus $2 \le 2^{\min_{0 \le j \le K-2} v_j} \le |\alpha| \le 2^{\max_{0 \le j \le K-2} v_j}$.
2. Consequently, $f_{\mathbf{v}}$ has `0` positive real roots (Descartes: `0` sign changes), `0` real roots in $(-2, 0]$ (Cauchy index on $(-2, 0)$ identically `0`), and every real root satisfies $\alpha \le -2$.
3. $f_{\mathbf{v}}(-2) = 0$ if and only if $K$ is even and $v_{2r} = 1$ for all $0 \le r < K/2$. Whenever this holds, $f_{\mathbf{v}}(t) = (t + 2)\sum_{r=0}^{K/2-1} 2^{A_{2r}} t^{K-2-2r}$, whose second factor is strictly positive on $\mathbb{R}$, forcing $r_{\mathbb{R}}(f_{\mathbf{v}}) = 1$ (unique simple real root $t = -2$).

*Proof.*
1. Writing $f_{\mathbf{v}}(t) = \sum_{m=0}^{K-1} b_m t^m$ with $b_m = 2^{A_{K-1-m}} > 0$, the consecutive ascending-power ratios satisfy
$$b_m / b_{m+1} = 2^{A_{K-1-m} - A_{K-2-m}} = 2^{v_{K-2-m}} \ge 2 \qquad (0 \le m \le K - 2).$$
By the Eneström–Kakeya theorem, every complex root $\alpha$ lies in the annulus $2^{\min_{j < K-1} v_j} \le |\alpha| \le 2^{\max_{j < K-1} v_j}$, establishing (1) and (2) (Descartes' rule independently rules out positive real roots since all coefficients are strictly positive).
2. Set $B_j = A_j - j = \sum_{i<j}(v_i - 1)$, which is non-decreasing with $B_0 = 0$. Evaluating at $t = -2$ gives
$$f_{\mathbf{v}}(-2) = (-2)^{K-1}\sum_{j=0}^{K-1}(-1)^j 2^{B_j}.$$
For odd $K$, pairing $(2^{B_{2r+2}} - 2^{B_{2r+1}}) \ge 0$ leaves $+2^{B_0} = 1 > 0$, so $f_{\mathbf{v}}(-2) \neq 0$ unconditionally. For even $K$, pairing $(2^{B_{2r+1}} - 2^{B_{2r}}) \ge 0$ vanishes if and only if $B_{2r+1} = B_{2r} \iff v_{2r} = 1$ for every $0 \le r < K/2$, yielding the exact factorization $f_{\mathbf{v}}(t) = (t + 2)\sum_{r=0}^{K/2-1} 2^{A_{2r}} t^{K-2-2r}$ whose even-power factor is strictly positive on $\mathbb{R}$.
3. Certified with `0` errors across all `3,784` exhaustive compositions (`210` $t=-2$ roots) and all `331` real cycles (`30` $t=-2$ roots) via exact Hermite–Sylvester $H_{-2t-t^2}$ `[C]`. $\square$

**Theorem 1.2 (Non-Decreasing Valuation Minimal-Real-Root Theorem) `[P][C]`.**
If $v_0 \le v_1 \le \dots \le v_{K-2}$ (equivalently, log-convex coefficients $c_j^2 \le c_{j-1} c_{j+1}$), then $f_{\mathbf{v}}(t)$ achieves the exact minimum real-root count $r_{\mathbb{R}}(f_{\mathbf{v}}) = (K - 1) \bmod 2 \in \{0, 1\}$ (maximal Descartes excess $2\lfloor(K-1)/2\rfloor$).

*Proof.*
1. For odd $K = 2m+1$, split each interior even term $2^{A_{2r}} t^{2m-2r}$ ($1 \le r \le m-1$) in half, writing
$$f_{\mathbf{v}}(t) = \sum_{r=0}^{m-1} t^{2m-2r-2}\bigl(\alpha_r 2^{A_{2r}} t^2 + 2^{A_{2r+1}} t + \beta_r 2^{A_{2r+2}}\bigr),$$
with $\alpha_0 = \beta_{m-1} = 1$ and $\alpha_r = \beta_{r-1} = \frac{1}{2}$ otherwise. Since $v_{2r+1} \ge v_{2r}$ and $4\alpha_r\beta_r \ge 1$ ($\ge 2$ at $r=0, m-1$), every quadratic block has discriminant $2^{2A_{2r+1}}(1 - 4\alpha_r\beta_r 2^{v_{2r+1}-v_{2r}}) \le 0$ (strictly $< 0$ at $r=0$), so $f_{\mathbf{v}}(t) > 0$ for all $t \in \mathbb{R}$ and $r_{\mathbb{R}}(f_{\mathbf{v}}) = 0$.
2. For even $K = 2m+2$, split $f'_{\mathbf{v}}(t) = \sum_{j=0}^{2m}(2m+1-j) 2^{A_j} t^{2m-j}$ with telescoping weights
$$\beta_r = \frac{m-r}{2m-2r-1} \in \Bigl(\tfrac{1}{2}, \tfrac{2}{3}\Bigr], \qquad \alpha_{r+1} = 1 - \beta_r = \frac{m-r-1}{2m-2r-1} > 0 \qquad (0 \le r \le m-2),$$
and $\alpha_0 = \beta_{m-1} = 1$. Writing $s = 2m-2r$, every interior block $r \ge 1$ satisfies $\alpha_r(s+1) = \frac{s}{2}$ and $\beta_r(s-1) = \frac{s}{2}$, so $4a_r c_r = s^2 2^{A_{2r}+A_{2r+2}} \ge s^2 2^{2A_{2r+1}} = b_r^2$, while $r=0$ satisfies $4a_0 c_0 = 4m(2m+1) 2^{A_0+A_2} > 4m^2 2^{2A_1} = b_0^2$. Hence $f'_{\mathbf{v}}(t) > 0$ on $\mathbb{R}$, so $f_{\mathbf{v}}$ is strictly increasing and $r_{\mathbb{R}}(f_{\mathbf{v}}) = 1$.
3. Certified on `515/515` exhaustive non-decreasing words (`0` extra real roots) `[C]`. $\square$

**Proposition 1.1 (Newton Necessity & Ostrowski–Hutchinson Mechanism) `[P][C]`.**
Since $c_j^2/(c_{j-1} c_{j+1}) = 2^{v_{j-1}-v_j}$, Newton's real-root inequalities require $2^{v_{j-1}-v_j} > \frac{n-j+1}{n-j}\frac{j+1}{j}$ for $r_{\mathbb{R}}(f_{\mathbf{v}}) = K - 1$, forcing strictly decreasing $v_0 > v_1 > \dots > v_{K-2}$ with boundary gaps $v_0 - v_1 \ge 2$ and $v_{K-3} - v_{K-2} \ge 2$, hence $S \ge \frac{K(K-1)}{2} + 1$. Thus **no Collatz cycle word with $S/K \approx \log_2 3$ and $K \ge 5$ can be all-real-rooted** (`0` violations across `57` exhaustive full-real words for $K \ge 3$). Conversely, Hutchinson's criterion ($v_{j-1} - v_j \ge 3$ everywhere) forces `50/50` (`100%`) full real-rootedness, while gap $\ge 2$ achieves `57/77` (failing only at $K=3, v_0 - v_1 = 2$ where $\mathrm{Disc} = 0$, and holding for `5/5` decreasing gap-2 words at $K=4..8$). Across all `3,784` exhaustive words, real-root multiplicity rises monotonically with the Ostrowski–Hutchinson drop count $N_{\mathrm{drop}} = \#\{1 \le j \le K-2 : v_{j-1}-v_j \ge 2\}$: mean $r_{\mathbb{R}} = 0.5514$ (`drops=0`, $N=1830$), $0.9636$ (`drops=1`, $N=1811$), $1.3916$ (`drops=2`, $N=143$) `[C]`.

**Theorem 1.3 (Steiner $(K-4)$-Defect & Geometric-Prefix Hermite Rank-Drop Law) `[P][C]`.**
1. If $\mathbf{v}$ begins with $L \ge 4$ equal valuations $v_0 = \dots = v_{L-1} = a$, then $e_j = 2^{ja}$ for $1 \le j \le L$, so Newton's identities yield $N_k = -2^{ka}$ for all $1 \le k \le L$ by induction ($N_k = -k 2^{ka} - \sum_{i=1}^{k-1} 2^{ia}(-2^{(k-i)a}) = -2^{ka}$). Hence rows $1$ and $2$ of $H(f_{\mathbf{v}})_{[0..m-1]}$ satisfy $(\text{row }2) = 2^a(\text{row }1)$ for every $3 \le m \le \lfloor L/2\rfloor + 1$, forcing $\mathrm{stha}_{K-1-m}(f_{\mathbf{v}}) = \Delta_m = 0$ (at least $\lfloor L/2\rfloor - 1 \ge 1$ interior defects, starting at $\mathrm{stha}_{K-4} = 0$).
2. For the 1-circuit Steiner word $(1,\dots,1, S-K+1)$ ($K \ge 4$), $f_{\mathrm{Stn}}(t) = (t^K - 2^K)/(t - 2)$ satisfies $N_k = -2^k$ for all $1 \le k \le K-1$ (and $(K-1)2^k$ for $K \mid k$), so rows $1$ and $2$ of $H(f_{\mathrm{Stn}})_{[0..m-1]}$ are proportional for all $3 \le m \le K-2$, giving **exact defect count $K - 4$**: $\mathrm{stha}_{K-1}=1$, $\mathrm{stha}_{K-2}=K-1$, $\mathrm{stha}_{K-3}=-4K$, $\mathrm{stha}_{K-4}=\dots=\mathrm{stha}_1=0$, $\mathrm{stha}_0 = \mathrm{Disc}(f_{\mathrm{Stn}})$.

*Certification `[C]`.* Verified with `0` errors on all Steiner words $K=2..18$ (`defects = max(0, K-4)`), on all Sturmian/Christoffel words $K=3..15$ (`defects = 0`, $r_{\mathbb{R}} = (K-1)\bmod 2$, contrasting sharply with Steiner), and on `75/75` (`100%`) of real cycles with $v_0=v_1=v_2=v_3$ (accounting for `75/84 = 89.3%` of all real-cycle Sturm–Habicht defects).

| $K$ | Words ($S \le 12$) | Prim | Mean $r_{\mathbb{R}}/(K-1)$ | Mean Descartes Gap | Full-Real | $\mathrm{Disc}=0$ | StHa Defect | Prim $\mathrm{Res}=0$ | $t=-2$ Roots |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 66 | 60 | 1.0000 | 0.0000 | 0 | 0 | 0 | 0 | 11 |
| 3 | 220 | 216 | 0.2727 | 1.4545 | 50 | 20 | 0 | 0 | 0 |
| 4 | 495 | 480 | 0.3428 | 1.9717 | 7 | 0 | 0 | 12 | 45 |
| 5 | 792 | 790 | 0.1465 | 3.4141 | 0 | 6 | 12 | 0 | 0 |
| 6 | 924 | 900 | 0.2030 | 3.9848 | 0 | 17 | 58 | 36 | 84 |
| 7 | 792 | 791 | 0.0760 | 5.5442 | 0 | 1 | 79 | 0 | 0 |
| 8 | 495 | 480 | 0.1429 | 6.0000 | 0 | 0 | 91 | 24 | 70 |

| Family Comparison | $K=4$ | $K=6$ | $K=8$ | $K=10$ | $K=12$ | $K=15/16$ | Key Structural Behavior `[P][C]` |
|---|---:|---:|---:|---:|---:|---:|---|
| 1-Circuit Steiner (`def` / $r_{\mathbb{R}}$ / $v_2(\mathrm{Disc})$) | `0 / 1 / 10` | `2 / 1 / 24` | `4 / 1 / 60` | `6 / 1 / 80` | `8 / 1 / 152` | `12 / 1 / 266` ($K=16$) | Exact $K-4$ defects; $\mathrm{sep} = 4\sin(\pi/K)$ |
| Sturmian $\log_2 3$ (`def` / $r_{\mathbb{R}}$ / $v_2$ ex.) | `0 / 1 / +0` | `0 / 1 / +0` | `0 / 1 / +2` | `0 / 1 / +1` | `0 / 1 / +12` | `0 / 0 / +1` ($K=15$) | `0` defects, `0` extra real roots ($v_j \in \{1,2\}$) |
| Decreasing gap-2 (`def` / $r_{\mathbb{R}}/(K-1)$) | `0 / 3/3` | `0 / 5/5` | `0 / 7/7` | — | — | — | `100%` simple real-rooted for $K = 4..8$ |

---

## 2. Pillar 2 — Exact Resultants, Shift Invariance, $2$-Adic Valuations, & Bézout Divisibility

**Theorem 2.1 (Exact Cyclic-Shift Resultant Identity & Shift-Invariant Norm) `[P][C]`.**
For every $\mathbf{v} \in \mathbb{Z}_{\ge 1}^K$ and cyclic shift $\sigma(\mathbf{v}) = (v_1,\dots,v_{K-1},v_0)$,
$$2^{v_0} f_{\sigma(\mathbf{v})}(t) = t f_{\mathbf{v}}(t) + (2^S - t^K),$$
yielding two exact Sylvester resultant identities:
$$2^{v_0(K-1)} \mathrm{Res}_t\bigl(f_{\mathbf{v}}, f_{\sigma(\mathbf{v})}\bigr) = (-1)^{K-1}\mathrm{Res}_t\bigl(f_{\mathbf{v}}, t^K - 2^S\bigr), \qquad 2^{K v_0}\mathrm{Res}_t\bigl(f_{\sigma(\mathbf{v})}, t^K - 2^S\bigr) = (-1)^{K-1} 2^S \mathrm{Res}_t\bigl(f_{\mathbf{v}}, t^K - 2^S\bigr).$$
Defining $\Sigma_A(\mathbf{v}) := \sum_{j=0}^{K-1} A_j$, the quantity $\mathcal{R}_{\mathrm{inv}}(\mathbf{v}) := 2^{-\Sigma_A(\mathbf{v})}|\mathrm{Res}_t(f_{\mathbf{v}}(t), t^K - 2^S)|$ lies in $2^{K-1}\mathbb{Z}_{\ge 0}$ and is **100% cyclically shift-invariant** (likewise every odd prime valuation $v_p(\mathrm{Res})$, $p \ge 3$).

*Proof.*
1. At any root $\alpha$ of monic $f_{\mathbf{v}}$, $2^{v_0} f_{\sigma(\mathbf{v})}(\alpha) = -(\alpha^K - 2^S)$; taking the product over all $K-1$ roots yields $2^{v_0(K-1)}\mathrm{Res}(f_{\mathbf{v}}, f_{\sigma(\mathbf{v})}) = (-1)^{K-1}\mathrm{Res}(f_{\mathbf{v}}, t^K - 2^S)$.
2. Evaluating at all $K$ roots $\beta$ of $t^K - 2^S$ yields
$$2^{Kv_0}\prod_{\beta^K=2^S} f_{\sigma(\mathbf{v})}(\beta) = \Bigl(\prod_{\beta^K=2^S} \beta\Bigr)\prod_{\beta^K=2^S} f_{\mathbf{v}}(\beta) = (-1)^{K-1} 2^S \mathrm{Res}_t\bigl(f_{\mathbf{v}}, t^K - 2^S\bigr).$$
3. Since $\Sigma_A(\sigma(\mathbf{v})) = \sum_{j=0}^{K-2}(A_{j+1}-v_0) + (S-v_0) = \Sigma_A(\mathbf{v}) + S - Kv_0$, multiplying by $2^{-\Sigma_A(\mathbf{v})}$ cancels $2^{S-Kv_0}$ identically. Rotating to a shift minimizing $KA_j - jS$ at $j=0$ gives $v_2(\mathrm{Res}) \ge S(K-1)$ while $\Sigma_A(\mathbf{v}) \le (K-1)(S-1)$, proving $v_2(\mathcal{R}_{\mathrm{inv}}) \ge K-1$ and $\mathcal{R}_{\mathrm{inv}}(\mathbf{v}) \in 2^{K-1}\mathbb{Z}_{\ge 0}$.
4. Certified with `0` BigInt and `0` Sylvester/Bézout mod-$(p_1, p_2)$ errors across all `3,784` exhaustive compositions `[C]`. $\square$

**Theorem 2.2 (Exact $2$-Adic Resultant Formula & Primitive Vanishing) `[P][C]`.**
Over $\overline{\mathbb{Q}}_2$, every root $\beta$ of $t^K - 2^S$ has $v_2(\beta) = S/K$, so the $j$-th summand of $f_{\mathbf{v}}(\beta)$ has valuation $\frac{S(K-1)}{K} + (A_j - \frac{jS}{K})$. Whenever $\gcd(K, S) = 1$, the $K$ residues $-jS/K \bmod 1$ are pairwise distinct, forbidding ultrametric cancellation and giving the exact closed form
$$v_2\bigl(\mathrm{Res}_t(f_{\mathbf{v}}, t^K - 2^S)\bigr) = S(K - 1) + \min_{0 \le j \le K-1}(K A_j - j S) \qquad (\gcd(K, S) = 1),$$
with $\mathrm{Res}(f_{\mathbf{v}}, t^K - 2^S) \neq 0$ unconditionally (by Capelli's theorem, $t^K - 2^S$ is irreducible over $\mathbb{Q}$ when $\gcd(K, S) = 1$, so $\mathrm{Res} = \mathrm{Norm}_{\mathbb{Q}(2^{S/K})/\mathbb{Q}}(f_{\mathbf{v}}(2^{S/K})) \neq 0$). For $\gcd(K, S) > 1$, the RHS remains a valid lower bound (`280/1,447` strict excesses exhaustively), and **primitive** words can vanish via cyclotomic collapse (`72` exhaustive witnesses for $K \le 8, S \le 12$, all even $K$; unique minimal primitive necklace $K=4, S=8, \mathbf{v}=(2,1,2,3)$ with $f_{\mathbf{v}}(t) = (t+4)(t^2+8)$ sharing $t=-4$ with $t^4-2^8$). Certified with `0` exceptions on `2,198/2,198` exhaustive, `171/171` real-cycle, and `855/855` bridge coprime-$(K,S)$ cases `[C]`. $\square$

**Theorem 2.3 (Exact Steiner Discriminant & Newton-Polygon $v_2(\mathrm{Disc})$ Law) `[P][C]`.**
1. Writing $f_{\mathrm{Stn}}(t) = 2^{K-1} g(t/2)$ with $g(u) = (u^K-1)/(u-1)$, $\prod_{m=1}^{K-1} g'(\zeta_K^m) = K^{K-1}/\bigl((-1)^{K-1}\cdot (-1)^{K-1} K\bigr) = K^{K-2}$, yielding
$$\mathrm{Disc}(f_{\mathrm{Stn}}) = (-1)^{(K-1)(K-2)/2}\, 2^{(K-1)(K-2)}\, K^{K-2}, \qquad v_2(\mathrm{Disc}(f_{\mathrm{Stn}})) = (K-1)(K-2) + (K-2)v_2(K),$$
with exact root separation $\mathrm{sep}(f_{\mathrm{Stn}}) = 4\sin(\pi/K)$ (certified `0` errors for $K=2..18$).
2. For arbitrary $\mathbf{v}$, let $\mu_1 \le \dots \le \mu_{K-1}$ be the negated slopes of the lower convex hull of $\{(m, A_{K-1-m})\}_{m=0}^{K-1}$. Each segment of length $L_r$ and drop $H_r$ contributes $(L_r - 1 + 2R_{\mathrm{after}}) H_r \in \mathbb{Z}$, so $v_2^{\mathrm{NP}}(f_{\mathbf{v}}) := 2\sum_{i<j}\min(\mu_i,\mu_j) \in \mathbb{Z}_{\ge 0}$ satisfies $v_2(\mathrm{Disc}(f_{\mathbf{v}})) \ge v_2^{\mathrm{NP}}(f_{\mathbf{v}})$ unconditionally (`0` violations across `3,784` exhaustive, `331` real-cycle, and `1,655` bridge polynomials), with **exact equality** whenever $v_0 < v_1 < \dots < v_{K-2}$ (`205/205` certified) `[C]`. Non-squarefree words ($\mathrm{Disc} = 0$) occur exhaustively (`44/3,784`, completely characterized at $K=3$ by $v_0 = v_1 + 2 \iff f_{\mathbf{v}}(t)=(t+2^{v_0-1})^2$, plus `6` at $K=5$, `17` at $K=6$, `1` at $K=7$, and `5/1,655` bridges), while `0/331` real cycles have $\mathrm{Disc} = 0$ `[C]`. $\square$

**Theorem 2.4 (Bézout Cycle-Divisibility Theorem) `[P][C]`.**
Evaluating the Sylvester–Bézout identity $\mathrm{Res}_t(f_{\mathbf{v}}(t), t^K - 2^S) = U(t) f_{\mathbf{v}}(t) + V(t)(t^K - 2^S)$ ($U, V \in \mathbb{Z}[t]$) at $t = q$ gives $\gcd(f_{\mathbf{v}}(q), 2^S - q^K) \mid \mathrm{Res}_t(f_{\mathbf{v}}, t^K - 2^S)$. For any primitive real cycle of $qx + d$ with $\gcd(x_0, d) = 1$, $(2^S - q^K)x_0 = d f_{\mathbf{v}}(q)$ forces odd integer $D_0 := |2^S - q^K|/\gcd(|2^S - q^K|, |d|)$ to divide both $f_{\mathbf{v}}(q)$ and $2^S - q^K$, hence $D_0 \mid \mathcal{R}_{\mathrm{inv}}(\mathbf{v})$. In particular, any hypothetical non-trivial cycle of `3x+1` ($d = 1$) must satisfy $(2^S - 3^K) \mid \mathcal{R}_{\mathrm{inv}}(\mathbf{v})$. Certified on `331/331` real cycles (`0` exceptions) `[C]`. $\square$

---

## 3. Pillar 3 — Schreier Characteristic & Mod-$2^k$ Transfer Polynomial Elimination

For odd primes $p \in \{5, 7, 11, 13, 17, 19, 23, 29\}$, we construct exact integer characteristic polynomials $\chi_p^{(q,d)}(t) = \det(tI - A)$ (via exact BigInt Faddeev–LeVerrier, Cayley–Hamilton self-checked $M_p = 0$) for both the $4$-regular Schreier multigraph $A_{\mathrm{reg}}$ (nontrivial factor $\widetilde{\chi}_p = \chi_p/(t-4)$) and simple graph $A_{\mathrm{simp}}$. Setting $Q(t) = 12 - t^2 \in \mathbb{Z}[t]$, the exact Sturm–Habicht Cauchy index $\mathrm{PMV}(\mathrm{StHa}(P, P'Q \bmod P))$ and exact Hermite–Sylvester signature $\mathrm{sig}(H_{12-t^2}(P))$ agree with `0` discrepancies on all `38` spectra, providing a **zero-floating-point Algebraic Ramanujan Certificate** on $(-2\sqrt{3}, 2\sqrt{3})$ `[C]`.

| $p$ | `reg(3,1)` $\deg\gcd$ | `reg(3,1)` Ram $(-2\sqrt{3},2\sqrt{3})$ | `reg(3,1)` $\ln|\mathrm{Disc}|$ | `reg(3,0)` $\deg\gcd$ / Ram | `reg(5,1)` $\deg\gcd$ / Ram | $\mathrm{Res}(\widetilde{\chi}_p^{(3,1)},\widetilde{\chi}_p^{(5,1)})$ | `smp(3,1)` $\deg\gcd$ / $\ln|\mathrm{Disc}|$ |
|---:|---:|---|---:|---|---|---|---:|
| 5 | 0 | `4/4` RAMANUJAN | 9.93 | `1` / non-Ram (`1/3`) | n/a ($5 \mid 5$) | n/a | `0` / 9.82 |
| 7 | 0 | `6/6` RAMANUJAN | 25.33 | `3` / non-Ram (`2/3`) | `0` / RAM (`6/6`) | `0` (`IDENTICAL`: $3\cdot 5 \equiv 1$) | `0` / 23.93 |
| 11 | 0 | `10/10` RAMANUJAN | 62.52 | `5` / non-Ram (`4/5`) | `0` / RAM (`10/10`) | $\neq 0$ ($\ln=45.18$) | `0` / 59.38 |
| 13 | 0 | `12/12` RAMANUJAN | 86.33 | `6` / non-Ram (`5/6`) | `0` / RAM (`12/12`) | $\neq 0$ ($\ln=63.16$) | `0` / 80.22 |
| 17 | 0 | `16/16` RAMANUJAN | 144.65 | `7` / non-Ram (`8/9`) | `0` / RAM (`16/16`) | $\neq 0$ ($\ln=113.47$) | `0` / 146.66 |
| 19 | 0 | `18/18` RAMANUJAN | 169.79 | `8` / non-Ram (`8/10`) | `0` / RAM (`18/18`) | $\neq 0$ ($\ln=150.49$) | `0` / 182.21 |
| 23 | **11** | `11/11` RAMANUJAN | **$\mathrm{Disc}=0$** | `16` / non-Ram (`5/6`) | `0` / RAM (`22/22`) | $\neq 0$ ($\ln=193.78$) | **`0` / 264.29** |
| 29 | 0 | `28/28` RAMANUJAN | 414.14 | `13` / non-Ram (`13/15`) | `0` / RAM (`28/28`) | $\neq 0$ ($\ln=325.47$) | `0` / 409.08 |

**Key Pillar 3 Structural Laws (`[P][C]`):**
1. *Affine Gauge Equivalence:* $\chi_p^{(3,1)} \equiv \chi_p^{(3,-1)}$ for all $p$ (via $x \mapsto -x$) and $\chi_p^{(3,1)} \equiv \chi_p^{(3,\pm 5)}$ for all $p \neq 5$ (via $x \mapsto \pm 5x$), collapsing to Abelian `3x+0` ($\mathrm{Disc}=0$, non-Ramanujan) at $p=5$.
2. *Kramers Discriminant Vanishing:* At $p = 23$, $-1 \notin H = \langle 2, 3 \rangle \le \mathbb{F}_{23}^\times$ ($|H|=11$) forces `11` exact Kramers doublets ($\deg\gcd = 11$, $\mathrm{Disc} = 0$) on $A_{\mathrm{reg}}$, whereas `5x+1` ($\langle 2, 5\rangle = \mathbb{F}_{23}^\times$, $\ln|\mathrm{Disc}|=250.89$) and simple $A_{\mathrm{simp}}(3,1)$ (self-loop deletion breaks $\mathbb{F}_{23}\rtimes H$, $\ln|\mathrm{Disc}|=264.29$) lift all doublets to $\deg\gcd = 0$.
3. *Cross-Map Spectral Disjointness:* $\mathrm{Res}(\widetilde{\chi}_p^{(3,1)}, \widetilde{\chi}_p^{(5,1)}) = 0$ if and only if $p = 7$ (where $3 \equiv 5^{-1} \pmod 7$ makes the undirected graphs isomorphic), and is strictly nonzero for all $p \in \{11, 13, 17, 19, 23, 29\}$ (likewise on $A_{\mathrm{simp}}$, with $\ln|\mathrm{Res}|$ rising from `41.79` at $p=11$ to `327.48` at $p=29$).
4. *Universal Ramanujan Parity:* Both `3x+1` and cycling `5x+1` are algebraically certified Ramanujan on $A_{\mathrm{reg}}$ at `100%` of tested primes $p \in \{5..29\}$ ($p \nmid q$), whereas every Abelian $p \mid d$ graph fails Ramanujan (`1–2` eigenvalues outside $(-2\sqrt{3}, 2\sqrt{3})$), providing zero map separation between `3x+1` and `5x+1`.

**Theorem 3.1 (Mod-$2^k$ Transfer Nilpotent Universality) `[P][C]`.**
For every odd pair $(q, d)$ and every $k \ge 2$, the scaled Syracuse Markov transfer matrix $M_k^{(q,d)} = 2^{k-1} P_k^{(q,d)}$ on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ ($M = 2^{k-1}$ odd residues) has exact characteristic polynomial
$$\psi_k^{(q,d)}(t) = \det\bigl(tI - M_k^{(q,d)}\bigr) = t^{2^{k-1}-1}\bigl(t - 2^{k-1}\bigr),$$
independent of $(q, d)$.

*Proof.* Let $\mathcal{F}_m$ denote the subspace of functions on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ measurable modulo $2^m$ ($1 \le m \le k$). Because $q, d, r$ are odd, $v_2(qr + d) \ge 1$ for every odd residue $r$, so the output $(qr+d)/2^v$ is determined modulo $2^{k-v} \le 2^{k-1}$ and lifts uniformly over the top $v$ bits. Hence $P_k^{(q,d)}(\mathcal{F}_m) \subseteq \mathcal{F}_{m-1}$ for all $m \ge 2$, forcing $(P_k^{(q,d)})^{k-1}|_{\mathbf{1}^\perp} \equiv 0$ (exact nilpotency of index $\le k - 1$ on zero-mean vectors). Certified across all 5 maps (`3x+1`, `3x-1`, `3x+5`, `3x-5`, `5x+1`) for $k = 2, 3, 4, 5$ (`20/20` identical polynomials, `deg_gcd = 2^{k-1}-2`, `0%` map separation) `[C]`. $\square$

| Mod-$2^k$ Level | Dim $M = 2^{k-1}$ | Exact $\psi_k^{(q,d)}(t)$ (All 5 Maps Identical) | Distinct Roots | $\deg\gcd(\psi_k, \psi'_k)$ | $\mathrm{Disc}(\psi_k)$ | Cross-Map $\mathrm{Res}_{\mathrm{nontriv}}$ |
|---:|---:|---|---:|---:|---:|---:|
| $k=2$ | 2 | $t(t - 2)$ | 2 | 0 | $4 \neq 0$ | `0` (identical) |
| $k=3$ | 4 | $t^3(t - 4)$ | 2 | 2 | `0` | `0` (identical) |
| $k=4$ | 8 | $t^7(t - 8)$ | 2 | 6 | `0` | `0` (identical) |
| $k=5$ | 16 | $t^{15}(t - 16)$ | 2 | 14 | `0` | `0` (identical) |

---

## 4. Pillar 4 — Complete Real-Cycle Atlas vs. `5x` Matched $(K, S)$ Rational Bridges

Scanning all odd $x_{\min} \le 25,000$ recovers the complete atlas of `339` primitive positive real cycles (`336` for `3x+d`, odd $|d| \le 255$, $\gcd(C, 6|d|) = 1$, max $x_{\min} = 16,099$ at $d=-131$, plus `3` for `5x+1`), comprising `8` fixed points ($K=1$) and `331` cycles with $K \ge 2$ (up to $K=89, S=162$ at $d=253$, where $\ln|\mathrm{Res}| = 10277.05$ and $\ln|\mathrm{Disc}| = 10203.98$, ~`14,800`-bit integers). By one-line proof (`[P]`), no positive cycle exists with $d < 0$ and $x_{\min} < |d|$ ($3x_{\min}+d < 2x_{\min} \implies T(x_{\min}) < x_{\min}$), partitioning the `328` `3x+d` cycles ($K \ge 2$) into three non-empty strata: `d>0, xmin<|d|` ($N=165$), `d>0, xmin>=|d|` ($N=70$), and `d<0, xmin>=|d|` ($N=93$), plus `5x+1` ($N=3$). Each cycle is paired with `5` uniformly sampled primitive $(K, S)$ compositions (`1,655` bridges), anchored by the **identical $x_{\min}$-minimizing shift rule** ($\arg\min_r f_{\sigma^r(\mathbf{v})}(q)$, verified `sh = 0` on `331/331` real cycles).

| Metric (Real vs. `5x` Matched Bridges) | All (`331` vs `1655`) Real / Brdg / $z_W$ / $z_P$ | $d>0, x_{\min}<|d|$ (`165`) $z_W$ / $z_P$ | $d>0, x_{\min}\ge|d|$ (`70`) $z_W$ / $z_P$ | $d<0, x_{\min}\ge|d|$ (`93`) $z_W$ / $z_P$ | Asymp. $x_{\min}\ge|d|$ (`163`) Real / Brdg / $z_W$ / $z_P$ | `5x+1` (`3` vs `15`) $z_W$ / $z_P$ |
|---|---:|---:|---:|---:|---:|---:|
| $r_{\mathbb{R}}/(K-1)$ [$x_{\min}$-anch.] | `0.1175 / 0.1176` (`-0.01 / -0.08`) | `+0.04 / +0.25` | `-0.17 / -1.46` | `-0.05 / -1.88` | `0.0766 / 0.0779` (`-0.13 / -1.98`) | `+0.00 / +0.00` |
| $r_{\mathbb{R}}/(K-1)$ [cyc-avg] | `0.1498 / 0.1503` (`-0.04 / -0.20`) | `-0.07 / -0.38` | `-0.15 / -0.51` | `+0.06 / +0.25` | `0.1043 / 0.1045` (`-0.03 / -0.10`) | `+0.16 / +0.72` |
| $\frac{1}{KS}\ln \mathcal{R}_{\mathrm{inv}}(\mathbf{v})$ [total] | `0.3395 / 0.3402` (`-0.17 / -0.24`) | `+0.51 / +0.73` | `-0.25 / -0.35` | `-0.91 / -1.33` | `0.3308 / 0.3359` (`-0.91 / -1.34`) | `+0.91 / +1.02` |
| $\rho_{\mathrm{div}}$ [Bézout tautology] | `0.5408 / 0.0853` (`+22.71 / +23.19`) | `+20.80 / +20.43` | `+10.20 / +10.32` | `+8.19 / +8.69` | `0.4445 / 0.0759` (`+12.71 / +13.18`) | `+4.58 / +3.00` |
| $\frac{1}{KS}\ln \mathcal{R}_{\mathrm{res}}$ [post-strip] | `0.3127 / 0.3333` (`-5.14 / -7.64`) | `-3.84 / -5.70` | `-3.62 / -4.57` | `-2.20 / -3.22` | `0.3127 / 0.3312` (`-3.56 / -5.08`) | `-0.13 / -0.32` |
| $v_2(\mathcal{R}_{\mathrm{inv}})/(KS)$ | `0.3385 / 0.3434` (`-0.86 / -1.76`) | `-0.50 / -1.12` | `+0.10 / +0.20` | `-0.99 / -1.51` | `0.3534 / 0.3582` (`-0.77 / -1.26`) | `-0.58 / -0.78` |
| $v_3(\mathrm{Res})$ | `0.9879 / 1.0357` (`-0.48 / -0.54`) | `-0.52 / -0.61` | `-0.32 / -0.34` | `-0.13 / -0.13` | `0.8344 / 0.8712` (`-0.29 / -0.30`) | `+1.54 / +2.00` |
| $\frac{1}{KS}\ln|\mathrm{Disc}|$ [$x_{\min}$-anch.] | `0.4919 / 0.4932` (`-0.12 / -0.64`) | `-0.14 / -0.94` | `+0.12 / +0.39` | `-0.14 / -0.47` | `0.5342 / 0.5343` (`-0.02 / -0.05`) | `+0.07 / +0.17` |
| $\frac{1}{KS}\ln|\mathrm{Disc}|$ [cyc-avg] | `0.5572 / 0.5556` (`+0.15 / +1.95`) | `+0.14 / +2.06` | `-0.02 / -0.21` | `+0.08 / +0.71` | `0.5922 / 0.5919` (`+0.04 / +0.35`) | `+0.19 / +1.95` |
| StHa defect rate | `0.2538 / 0.2344` (`+0.74 / +0.82`) | `+1.04 / +1.05` | `-0.13 / -0.14` | `+0.42 / +0.46` | `0.3865 / 0.3767` (`+0.23 / +0.25`) | `+0.00 / +0.00` |
| $t=-2$ root rate | `0.0906 / 0.0804` (`+0.60 / +0.74`) | `+0.06 / +0.07` | `+0.73 / +0.83` | `+0.26 / +0.35` | `0.1104 / 0.0920` (`+0.69 / +0.86`) | `+0.19 / +1.00` |

**Primitive Resultant-Zero Real Cycles (`6/331` real cycles vs. `13/1,655` bridges) `[C]`:**

| $d$ | $x_{\min}$ | $(K, S)$ | $\gcd(K, S)$ | $r_{\mathbb{R}}$ | Exact Valuation Word $\mathbf{v}$ | Shared Cyclotomic Factor with $t^K - 2^S$ |
|---:|---:|---|---:|---:|---|---|
| `25` | `17` | `(4, 8)` | `4` | `1` | `(2, 1, 2, 3)` | $t + 4$ (minimal primitive $\mathrm{Res}=0$ witness!) |
| `73` | `5` | `(4, 12)` | `4` | `1` | `(3, 1, 3, 5)` | $t + 8$ |
| `91` | `59` | `(6, 12)` | `6` | `1` | `(2, 2, 1, 2, 2, 3)` | $t + 4$ / cyclotomic factor of $t^6 - 2^{12}$ |
| `-145` | `617` | `(8, 12)` | `4` | `1` | `(1, 1, 2, 1, 2, 2, 1, 2)` | Complex factor of $t^8 - 2^{12} = (t^4-64)(t^4+64)$ |
| `-85` | `293` | `(8, 12)` | `4` | `1` | `(1, 1, 1, 2, 1, 2, 2, 2)` | Complex factor of $t^8 - 2^{12}$ |
| `-29` | `109` | `(8, 12)` | `4` | `1` | `(1, 1, 1, 2, 1, 3, 1, 2)` | Complex factor of $t^8 - 2^{12}$ |

**Anchoring Confounder & Tautology Dissection (`[P][C]`):**
1. *Anchoring artifact controlled:* $x_{\min}$-anchoring lowers $r_{\mathbb{R}}/(K-1)$ by `-22%` (`0.150 -> 0.117`) and raises Sturm–Habicht defect rates (by placing leading $1$-runs at index $0$, triggering Theorem 1.3), identically on real cycles and matched bridges (`|z| < 0.75` once identically anchored).
2. *Bézout tautology verified:* On `5x+1` ($d=1$, $N=3$), $\rho_{\mathrm{div}} = 1.0000$ vs. `0.4000` (`z_W = +4.58`), while all non-tautological metrics are null (`|z_W| \le 1.54`). Across all strata, $\frac{1}{KS}\ln\mathcal{R}_{\mathrm{inv}}$ is statistically identical between real cycles and matched bridges (`|z_W| \le 0.91`), so the apparent deficit in $\frac{1}{KS}\ln\mathcal{R}_{\mathrm{res}}$ (`-0.0206`) is **entirely accounted for** by subtracting the tautologically forced Bézout divisor $\ln\gcd(\mathcal{R}_{\mathrm{inv}}, |2^S - q^K|)$.

---

## 5. Exact Verification Ledger, Refutations (`[R]`), & Gate-0 Verdict

| Verification Suite (C11 `-O2 -Wall -Wextra -Werror`) | Exact Scope | `StHa == Hermite` | Extra Exact Assertions (`0` Errors) |
|---|---|---:|---|
| Unit Algebra Self-Test (`test_algebra`) | `215` regular/defective/multiple-root polys | `215 / 215` | Sylvester minors & Bézout mod $(p_1, p_2)$, $H_{12-t^2}$ |
| Exhaustive & Structured (`p1_p2_exhaustive`) | `3,784` words ($K \le 8, S \le 12$) + Steiner/Sturmian | `3,824 / 3,824` | Shift-Res, $v_2(\mathrm{Res})$, $v_2^{\mathrm{NP}}$, Steiner $\mathrm{Disc}$ & $K-4$ defects |
| Schreier & Mod-$2^k$ (`p3_schreier`) | `8` primes ($p=5..29$), `5` maps + Abelian, $k=2..5$ | `58 / 58` | `38` exact Ramanujan Cauchy certificates, Cayley–Hamilton |
| Real-Cycle Atlas (`p4a_real_cycles`) | All `339` real cycles (`331` with $K \ge 2$, max $K=89$) | `331 / 331` | `331/331` Bézout $D_0 \mid \mathcal{R}_{\mathrm{inv}}$, `75/75` run-4 defects |
| Matched Bridges (`p4b_bridges`) | `1,655` matched $(K, S)$ bridges (`5x` per cycle) | `1,480 / 1,480` | `855/855` coprime $v_2(\mathrm{Res})$, `331/331` $x_{\min}$-anchor check |
| **Total Certified (`10.09 s`, `< 240 MB` RAM)** | **All 5 binaries (`EXIT 0`, `< 12 s` each)** | **`5,908 / 5,908`** | **`0` errors across all exact modular & BigInt checks** |

**Formal Refutations (`[R]`):**
1. **`[R]` Resultant non-vanishing on primitive words:** Refuted. Whenever $\gcd(K, S) > 1$ (even $K$), primitive words—including `6` primitive real cycles of `3x+d`—satisfy $\mathrm{Res}(f_{\mathbf{v}}, t^K - 2^S) = 0$ via cyclotomic collapse (minimal primitive witness $K=4, S=8, \mathbf{v}=(2,1,2,3)$, realized by `3x+25` at $x_{\min}=17$).
2. **`[R]` Non-tautological elimination obstruction for `3x+1` cycles:** Refuted. Neither real-root counts, Descartes excess, Sturm–Habicht subresultant defects, normalized log-discriminants, $2$-adic/$3$-adic resultant valuations, nor shift-invariant algebraic norms $\frac{1}{KS}\ln\mathcal{R}_{\mathrm{inv}}$ distinguish asymptotic real cycles from $(K, S)$-matched rational bridges (`|z_W| \le 0.91` on all non-tautological invariants).
3. **`[R]` Schreier or mod-$2^k$ elimination separation of `3x+1` vs. cycling maps:** Refuted. Mod-$2^k$ transfer characteristic polynomials are identically $t^{2^{k-1}-1}(t-2^{k-1})$ across all 5 maps (Theorem 3.1); mod-$p$ Schreier polynomials are identically invariant under $d \mapsto -d, \pm 5d$ ($p \neq 5$) and certified 100% Ramanujan on $A_{\mathrm{reg}}$ for both `3x+1` and cycling `5x+1` at all $p \in \{5..29\}$ ($p \nmid q$).

**Final Gate-0 Verdict (Continent 372 / Filter Test 399):** **CLOSED — STRUCTURALLY COMPLETE, GATE-0 NEGATIVE.** Exact algebraic elimination theory yields eight closed-form structural theorems on Böhm–Sontag, Schreier, and transfer polynomials (Theorems 1.1–3.1), and establishes conclusively that elimination invariants encode cycle integrality solely through the tautological Bézout divisibility $(2^S - q^K)/\gcd(|2^S-q^K|,|d|) \mid \mathcal{R}_{\mathrm{inv}}(\mathbf{v})$, offering no independent global obstruction to `3x+1` cycles.
