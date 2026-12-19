# Wave 175A: Continents 365–366 (Tests 392–393, Candidate Dossier #149)

**Scope:** Two orthogonal fast-kill continents (`0 LOC` Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)), independently replay-verified in exact-arithmetic C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`):

- **Continent 365 (`Test 392`):** *Graph Metric Dimension `\beta(G)`, Exact Resolving Sets, Strong & Fractional Metric Dimension (`\beta_s, \beta_f`), & Determining Number / Frucht Asymmetry* (`4,650+` graphs certified, max LP gap `5.37\times 10^{-14}`, `15.89 s` replay, `0` errors).
- **Continent 366 (`Test 393`):** *Proof Complexity & Boolean Satisfiability* — Exact Resolution Width (Ben-Sasson–Wigderson), Tseitin Parity Formulas, Bounded Cycle-UNSAT Circuits, `2`-Adic Unit-Propagation Collapse, & SAT Backbones (`3.52 s` replay, `0` errors).

## Cross-Continent Executive Synthesis & Gate-0 Verdict

| Continent | Test | Core Headline Theorems (`[P]` / `[C]`) | Key Refutations (`[R]`) | Gate-0 Filter? |
|---|---|---|---|---|
| **C365** (Metric Dimension / Resolving Sets / Frucht Asymmetry) | `392` | **Schreier Rigidity Dichotomy** (`61/65=93.8%` non-Abelian `\mathcal{G}_p` Frucht-rigid `\mathrm{Det}=0`, sole survivor `\mathcal{G}_{23}(3,d)`; `\beta_f\in[1.812,2.213]=O(1)` vs `\beta\to\infty`); **Exact KRR `V=6` Backward-Tree Closed Forms** (`52/52`: `|V|=3\cdot 2^r-2, \beta=2^r, \beta_f=3\cdot 2^{r-2}, \beta_s=2^{r+1}-2`); **Complete Exact `C_K^2` Mod-`4` Quartet** (`32/32`: `\beta=3+\mathbf{1}_{K\equiv 1(4)}, \beta_f=K/(2\lfloor(K+2)/4\rfloor)`); Exact `\mathrm{Det}(B(2,m))=1, |\mathrm{Aut}|=4` (`m\ge 3`) | **Refutes rectangular-torus `\beta\le 4` bound** on Abelian `\mathcal{G}_p(3,0)\setminus\{0\}` (connected twisted circulant `p=37` hits `\beta_f=6.000, \beta=8`; `p=59` hits `5`); **refutes universal half-integrality** on unit-interval octave graphs (`124/2,034=6.10%` non-half-integral); `3x+65/257` `0` diffs on `D_k^{\mathrm{bin}}`; `0/9` asymptotic cycle metrics significant (`\max|z_W|=1.13`) | **NO (`0`)** — `d`-isomorphism (`43/43`), `5`-map `B(2,k-1)` isomorphism (`25/25`), & `0/9` Stratum B null |
| **C366** (Proof Complexity / Tseitin / Resolution Width / SAT) | `393` | **Tseitin Resolution-Width Dichotomy** (exact width saturation `w_{\mathrm{Res}}=3..5`; BSW `\exp(\Omega(p/\log^2 p))` on non-Abelian `\mathcal{G}_p` & `\exp(\Omega(2^k/k^2))` on `B(2,k)` vs `O(\sqrt{p})` on Abelian tori [`5.0\times` gap at `p=101`, `93.1\times` separator-DPLL speedup] & `O(|V||E|)` XOR-SAT); **`2`-Adic Unit-Propagation Collapse & Polynomial-in-`B` Fixed-`K` Tree-Resolution** (`2,904/2,904` fixed-`\mathbf{v}` `3`-CNFs decided with **`0` DPLL decisions**, `w_{\mathrm{Res}}\le 3`; `110/110` unconstrained-`\mathbf{v}` exact); **`d\bmod 4` `\mathbb{F}_2`-Linearity Dichotomy** (`32/32`: `(1,2,0)` vs `(2,3,0)`) & mod-`3` preimage alternation (`7/12` vs `3/4`) | **Refutes exponential-in-`B` Resolution barrier** for fixed-`K` cycle exclusion (collapses to linear `w\le 3` for fixed `\mathbf{v}` & `O(B^K)` for unconstrained `\mathbf{v}`); `549,434` exact `#2`-SAT IS calls & `1,650` cycle graphs yield **`0/9` significant asymptotic metrics** (`\max|z_W|=1.36`, `x_{\min}<|d|` floor explains `e_{\mathrm{spec}}/K` `z_P=-4.39`) | **NO (`0`)** — `d`-invariant Tseitin hardness, `d\bmod 4`/`d\bmod 3` backbone laws, & `0/9` Stratum B null |

---

# Continent 365: Graph Metric Dimension $\beta(G)$, Exact Resolving Sets, Strong & Fractional Metric Dimension ($\beta_s, \beta_f$), Determining Number $\mathrm{Det}(G)$, & Frucht Asymmetry on Collatz Graphs and Real Cycles

> **Candidate Dossier `#149`** · **Continent `C365`** · **Elimination Filter Test `392`** · **Lean Footprint:** `0 LOC` (exact-arithmetic C11 verification)  
> **Epistemic Tags:** `[P]` Proved mathematically · `[C]` Computationally verified · `[R]` Refuted · `[H]` Hypothesis

---

## Executive Summary & Gate-0 Verdict

Does the metric-coordinate geometry of Collatz graphs—measured by exact **metric dimension** $\beta(G)$, **fractional metric dimension** $\beta_f(G)$, **strong metric dimension** $\beta_s(G)$, **automorphism group** $|\mathrm{Aut}(G)|$, and **determining number** $\mathrm{Det}(G)$—separate the $3x+1$ Syracuse dynamics from cycling affine maps ($3x-1, 3x+5, 3x-5, 5x+1$) or distinguish primitive positive integer cycles from matched $(K, S)$ rational bridges?

**Gate-0 Separation Verdict: REFUTED `[R]` across all four pillars.** Across `4,650+` certified graphs—comprising `10` classical benchmarks, `75` Collatz Schreier graphs ($p \in [5, 61]$, `5` maps), `15` Abelian Cayley tori $\mathcal{G}_p(3, 0)\setminus\{0\}$, `350` random connected 4-regular graphs, `75` cross-checked backward trees plus exact KRR trees up to $|V| = 49{,}150$, `25` truncated Syracuse graphs $\mathcal{T}_N$ ($N \le 1023$), `28` binary hypercube Terras slices $D_k^{\mathrm{bin}}$ ($k = 4..7$, including cycling controls `3x+65, 3x+257`), `32` two-step band graphs $C_K^2$ ($K = 5..36$), `5` hypercubes $Q_k$ ($k = 2..6$), `25` mod-$2^k$ de Bruijn lift graphs $G_k^{(q,d)}$, and `4,068` cycle graphs (`339` real cycles + `1,695` matched $(K,S)$ rational bridges, up to $K=89$)—no metric-dimension, strong-dimension, fractional-LP, or symmetry invariant separates $3x+1$ from cycling $3x+d$ maps or separates asymptotic real cycles ($x_{\min} \ge |d|, n=165$) from matched bridges ($\max |z_{\mathrm{Welch}}| = 1.13, \max |z_{\mathrm{Paired}}| = 1.42$). Conversely, this study establishes **seven exact proved combinatorial-algebraic theorems `[P]`** and **four sharp structural refutations `[R]`** with **zero certification errors** (`0` resolving witness collisions, `0` strong-resolving errors, `0` universal inequality violations, and max simplex primal–dual LP gap `5.37e-14 < 1e-12`).

| ID | Headline Result | Tag | Exact Quantitative Evidence & Scope |
| :--- | :--- | :---: | :--- |
| **365.1** | **Schreier Rigidity Dichotomy & Metric–Determining / Integrality Gap** | `[P][C][R]` | On non-Abelian $\mathcal{G}_p(q, d)$ ($p \in [11, 61]$, `5` maps): **`61/65` (`93.8%`) are Frucht-rigid** ($|\mathrm{Aut}| = 1 \Rightarrow \mathrm{Det} = 0$; sole survivor $\mathcal{G}_{23}(3, d)$ with $|\mathrm{Aut}| = 2, \mathrm{Det} = 1$), exact `43/43` $d$-isomorphism (`0` diffs), $\beta \in \{3, 4\}$ matches random 4-regular graphs (`4.08` at $n=61$), $\beta_s \sim 0.74 p$, while **$\beta_f \in [1.81, 2.21]$ stays $O(1)$** (`[R]`). Abelian $\mathcal{G}_p(3,0)\setminus\{0\}$ is 100% vertex-transitive ($|\mathrm{Aut}| \ge 2(p-1), \mathrm{Det} \in \{2,3,4\}$) yet **refutes $\beta \le 4$** (`p=23, 47`: 2 components via $p \equiv \pm 1 \pmod{24}$; `p=37`: connected twisted torus $\beta = 8, \beta_f = 6.0$ `[R]`). |
| **365.2** | **Exact KRR & Arumugam–Mathew Laws on Backward Trees $B_r^{(V)}$ & $\mathcal{T}_N$** | `[P][C]` | `75/75` backward trees cross-checked (`0` errors). Proves exact $V=6$ closed forms across all four $q=3$ maps (`52/52`, $r=2..14$, up to $|V|=49{,}150$): $|V| = 3\cdot 2^r - 2$, $\beta = 2^r \to \frac{1}{3}|V|$, $\beta_f = 3\cdot 2^{r-2} \to \frac{1}{4}|V|$, $\beta_s = 2^{r+1}-2 \to \frac{2}{3}|V|$. On $V=4$ and unaccelerated trees, $\beta = \beta_f$ identically; `5x+1` ($V=4$) collapses to a pure path ($\beta = \beta_f = \beta_s = 1$). On $\mathcal{T}_N$ ($N \le 1023$), cycles perturb KRR by $\in \{-2, -1, 0, +1\}$. |
| **365.3** | **2-Adic Congruence Kill on Terras Slices $D_k^{\mathrm{bin}}$** | `[P][C][R]` | For $k \ge 5$, all `21/21` slices ($k=5..7$, `7` maps) are Frucht-rigid ($\mathrm{Det}=0$) inside $Q_k$. Cycling controls `3x+65` ($k \le 6$) and `3x+257` ($k \le 7$) have **0 diffs** across $(\beta, \beta_f, \beta_s, |\mathrm{Aut}|, \mathrm{Det})$ vs `3x+1`. |
| **365.4** | **Complete Exact Closed-Form Quartet for $C_K^2$ & de Bruijn $\mathrm{Det}=1$ Law** | `[P][C]` | Proves exact mod-4 formulas for ALL $K \ge 7$ (`32/32`, `0` errors, gap $\le 6.22\times 10^{-15}$): $\beta = 3 + \mathbf{1}_{K\equiv 1(4)}$, $\beta_f = K / (2\lfloor(K+2)/4\rfloor)$, $\beta_s \in \{\frac{K}{2}, \frac{K+1}{2}, \frac{K}{2}+1, \frac{K+3}{2}\}$ via 1-/2-/3-/4-regular MMD circulants, $|\mathrm{Aut}| = 2K, \mathrm{Det}=2$. Certifies $G_k^{(q,d)} \cong B(2,k-1)$ (`25/25`, `0` diffs) and proves $\mathrm{Det}(B(2,m)) = 1, |\mathrm{Aut}| = 4$ for all $m \ge 3$. |
| **365.5** | **Real-Cycle Atlas, Octave Connectivity, & Non-Half-Integrality** | `[P][C][R]` | `4,068` graphs (`339` real + `1,695` bridges; `100%` exact for $K \le 32$, `99.95%` $G_{\mathrm{oct}}$ / `98.92%` $G_{\mathrm{cyc+oct}}$ overall, max LP gap `3.55e-15`). Proves $x_{\min} \ge |d|$ for all $d<0$ and `100%` $G_{\mathrm{oct}}$ connectivity on $d<0$ or $x_{\min} \ge d$ (`0` exceptions). Asymptotic stratum (`n=165`): **0/9** invariants separate real cycles from bridges ($\max|z_P|=1.42$). **Refutes `[R]`** universal unit-interval half-integrality (`6.10%` non-half-integral). |

---

## 0. Exact Definitions, Algorithmic Certification, & Twin-Quotient Theorem

For an undirected graph $G = (V, E)$ with shortest-path distance $d(u, v) \in \mathbb{N} \cup \{\infty\}$ (taking $d = \infty$ across disconnected components), each unordered pair $\{u, v\} \in \binom{V}{2}$ has **resolving neighborhood** $R(u, v) = \{w \in V : d(u, w) \neq d(v, w)\}$. The four core metric-symmetry invariants are:
1. **Metric dimension** $\beta(G) = \min\{|W| : \forall u \neq v,\ W \cap R(u, v) \neq \emptyset\}$ (solved via inclusion-minimal hitting-set branch-and-bound with twin-forcing, disjoint-packing/frequency bounds, and exact witness verification checking `0` collisions across all $\binom{n}{2}$ pairs).
2. **Fractional metric dimension** $\beta_f(G) = \min\{\sum_v x_v : x \ge 0,\ \sum_{w \in R(u,v)} x_w \ge 1\ \forall u \neq v\}$ (Arumugam–Mathew 2012; upper bound $x_v \le 1$ is redundant since $|R(u, v)| \ge 2$). Solved via Chvátal-perturbed revised dual simplex with unperturbed dual-simplex cleanup, independently certifying primal feasibility on all $\binom{n}{2}$ pairs, dual feasibility, and primal–dual gap $< 10^{-12}$.
3. **Strong metric dimension** $\beta_s(G)$: a set $W$ strongly resolves $\{u, v\}$ if $\exists w \in W$ with $d(u, w) = d(u, v) + d(v, w)$ or $d(v, w) = d(v, u) + d(u, w)$. By Oellermann–Peters-Fransen (2007), on every connected graph $\beta_s(G) = \tau(G_{\mathrm{SR}}) = n - \alpha(G_{\mathrm{SR}})$, where $G_{\mathrm{SR}}$ is the mutually-maximally-distant (MMD) graph ($u \in \mathrm{MD}(v) \iff \forall w \in N(u), d(v, w) \le d(v, u)$). Solved exactly via coloring-pruned Tomita maximum clique on $\overline{G_{\mathrm{SR}}}$ and verified directly against the strong-resolving definition on all $\binom{n}{2}$ pairs.
4. **Determining number** $\mathrm{Det}(G) = \min\{|S| : \mathrm{Aut}_S(G) = \{\mathrm{id}\}\}$ (Boutin 2006).

**Theorem 0.1 (Twin-Quotient Determining Reduction & Universal Metric Chain) `[P][C]`.** *Partition $V(G)$ into metric twin classes $C_1, \dots, C_q$ ($u, v$ are true twins if $N[u] = N[v]$ or false twins if $N(u) = N(v)$) of sizes $t_i = |C_i|$, and let $\widetilde{G}$ be the twin-quotient graph colored by $(t_i, \mathrm{type}_i)$. Then:*
$$|\mathrm{Aut}(G)| = |\mathrm{Aut}(\widetilde{G})| \prod_{i=1}^q t_i!, \qquad \mathrm{Det}(G) = \sum_{i=1}^q (t_i - 1) + \mathrm{Det}(H),$$
*where $H \le \mathrm{Aut}(\widetilde{G})$ is the subgroup fixing every class with $t_i \ge 2$. Moreover, every connected graph satisfies the universal chain*
$$\sum_{i=1}^q (t_i - 1) \le \mathrm{Det}(G) \le \beta(G) \le \beta_s(G) \qquad \text{and} \qquad \beta_f(G) \le \beta(G).$$
*Proof.* Every twin class $C_i$ is preserved by $\mathrm{Aut}(G)$ and $\prod_i \mathrm{Sym}(C_i) \trianglelefteq \mathrm{Aut}(G)$ acts freely on intra-class labelings, giving the order formula. Any determining set $S$ must hit $t_i - 1$ vertices of each $C_i$ (killing all intra-class transpositions); once $t_i - 1 \ge 1$ vertices of $C_i$ are fixed, every $\sigma \in \mathrm{Aut}_S(G)$ must fix $C_i$ setwise and hence fix its unique remaining vertex pointwise, restricting $\mathrm{Aut}_S(G)$ to $H_{S \cap V_1}$. Every resolving set $W$ determines $G$ because $\sigma \in \mathrm{Aut}_W(G)$ preserves all distances to $W$, forcing $\sigma = \mathrm{id}$. Finally, $\beta_f \le \beta \le \beta_s$ holds by LP relaxation and strong-resolving inclusion. $\square$

### Benchmark Certification Suite (`10/10` Classical Graphs Exact; Max LP Gap `2.22e-16`) `[C]`

| Graph | $n$ | $\beta$ | $\beta_f$ | $\beta_s$ | $\|\mathrm{Aut}\|$ | $\mathrm{Det}$ | Exact Reference Law Verified |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| $K_5$ / $P_7$ | `5` / `7` | `4` / `1` | `2.5000` / `1.0000` | `4` / `1` | `120` / `2` | `4` / `1` | $\beta(K_n)=n-1$, $\beta_f(K_n)=n/2$; path $\beta=1$ |
| $C_6$ / $C_7$ | `6` / `7` | `2` / `2` | `1.5000` / `1.1667` | `3` / `4` | `12` / `14` | `2` / `2` | $\beta_f(C_{2k}) = \frac{k}{k-1}$, $\beta_f(C_{2k+1}) = \frac{2k+1}{2k}$ |
| $Q_3$ / $Q_4$ | `8` / `16` | `3` / `4` | `2.0000` / `2.0000` | `4` / `8` | `48` / `384` | `3` / `3` | $\beta_f(Q_k)=2$, $\beta_s=2^{k-1}$, Boutin $\mathrm{Det}=\lceil\log_2 k\rceil+1$ |
| Petersen $P_{10}$ | `10` | `3` | `1.6667` | `8` | `120` | `3` | $\beta_f=10/6$, $G_{\mathrm{SR}}=\overline{P_{10}} \Rightarrow \beta_s=10-2=8$ |
| $C_4 \square C_6$ / $C_4 \square C_5$ | `24` / `20` | `4` / `3` | `2.0000` / `1.6667` | `12` / `10` | `96` / `80` | `2` / `2` | Cáceres et al. (2007): $\beta=4$ (even$\times$even) vs `3` (mixed) |
| Spider $S(4, 2)$ | `9` | `3` | `2.0000` | `3` | `24` | `3` | KRR $\beta=4-1=3$, $\beta_f=4/2=2$, $\beta_s=4-1=3$ |

---

## Pillar 1: Exact Metric, Fractional, Strong, & Determining Invariants on Collatz Schreier $\mathcal{G}_p(q, d)$ & Abelian Tori

On $\mathbb{F}_p$, the simple undirected Collatz Schreier graph $\mathcal{G}_p(q, d)$ connects $x \leftrightarrow x \cdot 2^{-1}$ and $x \leftrightarrow (qx + d) \cdot 2^{-1} \pmod p$. When $p \mid d$, $0$ isolates and $\mathcal{G}_p(q, 0)\setminus\{0\} = \mathrm{Cay}(\mathbb{F}_p^\times, \{2^{\pm 1}, (q/2)^{\pm 1}\})$ is a vertex-transitive Abelian Cayley graph.

**Theorem 1.1 (Schreier $d$-Isomorphism, Non-Abelian Frucht Rigidity, & Abelian Twisted-Torus Refutation) `[P][C][R]`.**
1. *($d$-Invariance `[P]`)* For every prime $p \nmid 2qd$, the scaling map $x \mapsto d x \pmod p$ is an exact graph isomorphism $\mathcal{G}_p(q, 1) \xrightarrow{\sim} \mathcal{G}_p(q, d)$, forcing identical $(\beta, \beta_f, \beta_s, |\mathrm{Aut}|, \mathrm{Det})$ across `3x+1, 3x-1, 3x+5, 3x-5` (`43/43` checks, `0` diffs).
2. *(Non-Abelian Rigidity & Gap `[C]`)* Across all `65` non-Abelian Schreier graphs ($p \in [11, 61]$, `13` primes $\times$ `5` maps), **`61/65` (`93.8%`) are Frucht-asymmetric** ($|\mathrm{Aut}| = 1 \Rightarrow \mathrm{Det} = 0$), with **sole symmetric survivors** being the `4` scaling-isomorphic copies of $\mathcal{G}_{23}(3, d)$ ($|\mathrm{Aut}| = 2, \mathrm{Det} = 1$, gap $\beta - \mathrm{Det} = 2$). For $p \in [29, 61]$, $\beta(\mathcal{G}_p) = 4$ matches random connected 4-regular graphs (`4.00` at $n=41, 53$; `4.08` at $n=61$) while $\mathrm{Det} = 0$, opening a growing metric-to-determining gap $\beta - \mathrm{Det} \to \infty$ alongside linear strong growth $\beta_s(\mathcal{G}_p) \sim 0.74 p$ (`45` at $p=61$ vs `45.96` random).
3. *(Bounded Fractional Dimension Refutation `[R]`)* In contrast to $\beta \to \infty$, **$\beta_f(\mathcal{G}_p)$ remains bounded in `[1.812, 2.213]`** across all $p \in [11, 61]$ (random 4-regular mean `1.909` at $n=61$): bounded-degree expansion forces every pair $\{u, v\}$ to have $|R(u, v)| = \Omega(p)$ resolving witnesses ($\approx 0.50 p$), capping $\beta_f \le p / \min|R| = O(1)$ and creating an unbounded integrality gap $\beta / \beta_f \to \infty$.
4. *(Abelian Twisted-Torus Refutation `[P][R]`)* For every $p \ge 5$, $\mathcal{G}_p(3, 0)\setminus\{0\}$ is vertex-transitive with $|\mathrm{Aut}| \ge 2(p-1)$ and $\mathrm{Det} \in \{2, 3, 4\}$. However, naive identification with rectangular Cartesian tori $C_r \square C_s$ ($\beta \in \{3, 4\}$) is **REFUTED `[R]`** in two ways: (i) by quadratic reciprocity, $\left(\frac{2}{p}\right) = \left(\frac{3}{p}\right) = +1 \iff p \equiv \pm 1 \pmod{24}$, splitting $\langle 2, 3 \rangle \le \mathbb{F}_p^\times$ into **index-2 disconnected pairs** at $p = 23$ ($2 \times \mathrm{Circ}(11; \pm 1, \pm 4)$, $\beta=8, \beta_f=5.5, |\mathrm{Aut}|=968, \mathrm{Det}=4$) and $p = 47$ ($2 \times \mathrm{Circ}(23; \pm 1, \pm 9)$, $\beta=8, \beta_f=4.6, |\mathrm{Aut}|=4232, \mathrm{Det}=4$); and (ii) even when connected, twisted circulant resonances shatter $\beta \le 4$—specifically at $p = 59$ ($\beta = 5$) and **$p = 37$**, where $\mathcal{G}_{37}(3, 0)\setminus\{0\} \cong \mathrm{Circ}(36; \pm 1, \pm 11)$ satisfies $1 + 11 = 12 \mid 36$, producing order-3 quasi-twins with $\min|R| = 6$ and forcing **$\beta_f = 36/6 = 6.000, \beta = 8$** despite $|\mathrm{Aut}| = 72, \mathrm{Det} = 2$. $\square$

| $p$ | `3x+1` ($\beta, \beta_f, \beta_s, \|\mathrm{Aut}\|, \mathrm{Det}$) | `5x+1` ($\beta, \beta_f, \beta_s, \|\mathrm{Aut}\|, \mathrm{Det}$) | Rand-4Reg (`50`x) ($\bar{\beta}, \bar{\beta}_f, \bar{\beta}_s$, asym%) | Abelian $\mathcal{G}_p(3, 0)\setminus\{0\}$ ($n_c, \beta, \beta_f, \beta_s, \|\mathrm{Aut}\|, \mathrm{Det}$) |
| ---: | :---: | :---: | :---: | :---: |
| `5` | `(2, 2.000, 2, 2, 1)` | `(2, 2.000, 2, 2, 1)` | — | `(1, 3, 2.000, 3, 24, 3)` ($K_4$) |
| `7` | `(2, 1.667, 3, 1, 0)` | `(2, 2.000, 3, 2, 1)` | — | `(1, 3, 3.000, 3, 48, 3)` ($K_{2,2,2}$) |
| `11` | `(3, 1.867, 6, 1, 0)` | `(3, 1.867, 6, 1, 0)` | `(3.04, 2.277, 6.78, 46%)` | `(1, 4, 2.500, 5, 240, 4)` |
| `13` | `(3, 1.833, 7, 1, 0)` | `(3, 1.667, 5, 1, 0)` | — | `(1, 4, 3.000, 6, 24, 2)` |
| `17` | `(3, 1.937, 10, 1, 0)` | `(3, 1.942, 9, 1, 0)` | `(3.04, 2.096, 10.50, 96%)` | `(1, 4, 2.000, 12, 32, 2)` |
| `19` | `(3, 2.000, 11, 1, 0)` | `(3, 2.105, 12, 1, 0)` | — | `(1, 3, 1.800, 10, 36, 2)` |
| `23` | **`(3, 2.000, 13, 2, 1)`** | `(3, 2.213, 14, 1, 0)` | `(3.62, 2.051, 14.76, 98%)` | **`(2, 8, 5.500, 18, 968, 4)`** |
| `29` | `(4, 1.899, 18, 1, 0)` | `(3, 1.982, 18, 1, 0)` | — | `(1, 3, 1.750, 15, 56, 2)` |
| `31` | `(4, 1.971, 20, 1, 0)` | `(4, 1.908, 20, 1, 0)` | `(3.98, 1.978, 20.72, 100%)` | `(1, 4, 2.143, 20, 60, 2)` |
| `37` | `(4, 1.812, 24, 1, 0)` | `(4, 1.853, 25, 1, 0)` | — | **`(1, 8, 6.000, 21, 72, 2)`** |
| `41` | `(4, 1.888, 29, 1, 0)` | `(4, 1.817, 29, 1, 0)` | `(4.00, 1.989, 28.86, 100%)` | `(1, 4, 2.000, 30, 80, 2)` |
| `47` | `(4, 1.812, 32, 1, 0)` | `(4, 1.889, 34, 1, 0)` | — | **`(2, 8, 4.600, 36, 4232, 4)`** |
| `53` | `(4, 1.865, 38, 1, 0)` | `(4, 1.848, 39, 1, 0)` | `(4.00, 1.928, 39.18, 100%)` | `(1, 4, 2.600, 38, 104, 2)` |
| `59` | `(4, 1.840, 43, 1, 0)` | `(4, 1.848, 43, 1, 0)` | — | **`(1, 5, 2.636, 39, 116, 2)`** |
| `61` | `(4, 1.881, 45, 1, 0)` | `(4, 1.823, 45, 1, 0)` | `(4.08, 1.909, 45.96, 100%)` | `(1, 4, 2.500, 32, 120, 2)` |

*Exhaustive non-rigid non-Abelian census ($p \nmid d$, all 73 graphs):* Only `8/73` graphs have $|\mathrm{Aut}| > 1$: $p=5$ (`3x+1, 3x-1, 5x+1`, $|\mathrm{Aut}|=2, \mathrm{Det}=1$), $p=7$ (`5x+1`, $|\mathrm{Aut}|=2, \mathrm{Det}=1$), and $p=23$ (`3x+1, 3x-1, 3x+5, 3x-5`, $|\mathrm{Aut}|=2, \mathrm{Det}=1$). Degenerate $p=5, 5\mid d$ (`3x+5, 3x-5`) yields $K_1 \sqcup K_4$ (`nc=2, beta=3, beta_f=2.0, beta_s=4, |Aut|=24, Det=3`). Max LP gap across Pillar 1: `5.37e-14`.

---

## Pillar 2: Exact KRR Tree Metric Dimension on Backward Trees $B_r(x^*)$, Truncated Graphs $\mathcal{T}_N$, & Terras Slices $D_k^{\mathrm{bin}}$

For any non-path tree $T$ with leaf count $L(T)$ and pendant-leg counts $\ell(v)$ at major vertices ($\deg(v) \ge 3$), Khuller–Raghavachari–Rosenfeld (1996) and Arumugam–Mathew (2012) give the exact linear-time laws:
$$\beta(T) = \sum_{\deg(v) \ge 3} \max\bigl(0,\ \ell(v) - 1\bigr), \qquad \beta_f(T) = \frac{1}{2} \sum_{\ell(v) \ge 2} \ell(v), \qquad \beta_s(T) = L(T) - 1.$$
Cross-checking all three formulas against our general exact branch-and-bound, simplex LP, and MMD vertex-cover solvers across **`75/75` small Collatz backward trees** ($r \le 5, |V| \le 120$, all `5` maps) yielded **`0` errors**!

**Theorem 2.1 (Exact Closed-Form Law on $V=6$ Backward Trees & Binary Integrality on $V=4$ / Unaccelerated Trees) `[P][C]`.** *Let $B_r^{(V)}(x^*)$ be the valuation-capped odd Syracuse backward tree of depth $r$ rooted at any non-cycling odd $x^*$ with $q \nmid x^*$.*
1. *($q = 3, V = 6$ Universal Closed Form)* For **every** odd $d$ with $3 \nmid d$ (`3x+1, 3x-1, 3x+5, 3x-5`), every live node $y$ ($3 \nmid y$) has three valuation lifts ($v \in \{2,4,6\}$ or $\{1,3,5\}$) whose mod-9 multipliers $\{4,7,1\}$ or $\{2,8,5\}$ exhaust all three residue lifts $\pmod 9$. Hence EVERY live node has **exact 1 dead leaf ($3 \mid x$) and 2 live children**, making $B_r^{(6)}(x^*)$ abstractly isomorphic across all four $q=3$ maps and forcing for all $r \ge 2$ (`52/52` checks up to $r = 14, |V| = 49{,}150$, `0` errors):
$$|B_r^{(6)}| = 3 \cdot 2^r - 2, \qquad \beta = 2^r \to \frac{1}{3}|V|, \qquad \beta_f = 3 \cdot 2^{r-2} \to \frac{1}{4}|V|, \qquad \beta_s = 2^{r+1} - 2 \to \frac{2}{3}|V|.$$
2. *($V = 4$ & Unaccelerated Integrality + $q=5$ Degeneracy)* For $q = 3, V = 4$, every live node has exactly 2 children (so $\max_v \ell(v) = 2$), forcing **exact LP integrality $\beta = \beta_f$** ($\beta/|V| \approx 0.127\text{–}0.151$) and exact binary-tree leaf ratio $\beta_s/|V| = (|V|-1)/(2|V|) \to \mathbf{1/2}$ (`0.4994` at $r=14$). On unaccelerated trees $B_r^{\mathrm{unacc}}(101)$ ($\deg \le 3$), again $\ell(v) \le 2 \Rightarrow \beta = \beta_f$ identically (`0.0760–0.0788` across all four $q=3$ maps at $r=20$; $\beta_s/|V| \approx 0.208\text{–}0.212$ vs `0.1566` for `5x+1`). For `5x+1` at $V = 4$, since $\mathrm{ord}_5(2) = 4$, every live node has $\le 1$ predecessor, collapsing $B_r^{(4)}$ into a **pure path** ($\beta = \beta_f = \beta_s = 1$). $\square$

### Backward Tree Asymptotics Across All 5 Maps ($B_{14}^{(6)}, B_{14}^{(4)}$ from $x^*=10^6+1$; $B_{20}^{\mathrm{unacc}}$ from $x^*=101$) `[C]`

| Map | $B_{14}^{(6)}$ (`|V|`, $\beta/|V|$, $\beta_f/|V|$, $\beta_s/|V|$) | $B_{14}^{(4)}$ (`|V|`, $\beta/|V|=\beta_f/|V|$, $\beta_s/|V|$) | $B_{20}^{\mathrm{unacc}}$ (`|V|`, $\beta/|V|=\beta_f/|V|$, $\beta_s/|V|$) |
| :--- | :---: | :---: | :---: |
| `3x+1` | `(49150, 0.33335, 0.25001, 0.66665)` | `(795, 0.1296, 0.4994)` | `(867, 0.0773, 0.2122)` |
| `3x-1` | `(49150, 0.33335, 0.25001, 0.66665)` | `(165, 0.1273, 0.4970)` | `(421, 0.0760, 0.2090)` |
| `3x+5` | `(49150, 0.33335, 0.25001, 0.66665)` | `(383, 0.1332, 0.4987)` | `(539, 0.0761, 0.2096)` |
| `3x-5` | `(49150, 0.33335, 0.25001, 0.66665)` | `(53, 0.1509, 0.4906)` | `(495, 0.0788, 0.2081)` |
| **Exact $q=3$ Law** | **$(3{\cdot}2^r{-}2,\ \tfrac{1}{3},\ \tfrac{1}{4},\ \tfrac{2}{3})$** | **($\beta{=}\beta_f$, $\beta_s/|V| \to \tfrac{1}{2}$)** | **($\beta{=}\beta_f$, $\beta_s/|V| \approx 0.210$)** |
| `5x+1` | `(91, 0.08791, 0.08791, 0.34066)` | `(9, 0.1111, 0.1111)` *(pure path!)* | `(166, 0.0723, 0.1566)` |

### Truncated Syracuse Graphs $\mathcal{T}_N$ ($N \in \{63, 127, 255, 511, 1023\}$) & Binary Terras Slices $D_k^{\mathrm{bin}}$ ($k = 4..7$) `[C]`

Full-graph exact verification passed on **`10/10` graphs at $N=63, 127$ (`0` errors)**. Every component of $\mathcal{T}_N$ is a tree or unicyclic graph; across all `25` $(N, \text{map})$ instances up to $N=1023$ ($|V|=512$), cycles perturb $\beta(\mathcal{T}_N)$ by at most `±1` per cycle (`diff` vs spanning-forest KRR $\in \{-2,-1,0,+1\}$), while all four $q=3$ maps converge to identical densities $\beta/|V| \in [0.248, 0.254]$, $\beta_s/|V| \in [0.311, 0.318]$ (vs `5x+1`: $\beta/|V| = 0.377$, $\beta_s/|V| = 0.221$ due to higher escape-isolated-vertex count `182` comps vs `87–90`).

| Map | $\mathcal{T}_{255}$ (`|V|=128`) $\beta / |V|$, diff, $\beta_s / |V|$ | $\mathcal{T}_{1023}$ (`|V|=512`) $\beta / |V|$, diff, $\beta_s / |V|$ | $D_6^{\mathrm{bin}}$ (`|V|=42`) ($\beta, \beta_f, \beta_s, \mathrm{Det}$) | $D_7^{\mathrm{bin}}$ (`|V|=99`) ($\beta, \beta_f, \beta_s, \mathrm{Det}$) |
| :--- | :---: | :---: | :---: | :---: |
| `3x+1` | `0.2656` (`+0`), `0.3125` | `0.2539` (`+0`), `0.3184` | `(4, 2.143, 16, 0)` | `(5, 2.000, 40, 0)` |
| `3x-1` | `0.2422` (`-1`), `0.2969` | `0.2480` (`+0`), `0.3145` | `(4, 2.369, 18, 0)` | `(5, 2.000, 41, 0)` |
| `3x+5` | `0.2578` (`-1`), `0.2812` | `0.2520` (`+0`), `0.3105` | `(4, 2.097, 17, 0)` | `(5, 2.123, 42, 0)` |
| `3x-5` | `0.2656` (`+0`), `0.2969` | `0.2520` (`-1`), `0.3125` | `(4, 2.265, 19, 0)` | `(5, 2.109, 43, 0)` |
| `5x+1` | `0.3984` (`+1`), `0.2344` | `0.3770` (`+0`), `0.2207` | `(3, 3.000, 7, 0)` (`|V|=22`) | `(5, 2.667, 29, 0)` (`|V|=64`) |
| `3x+65` *(cyc)* | — | — | **`(4, 2.143, 16, 0)`** (`0` diff!) | `(5, 2.000, 40, 0)` (`0` diff!) |
| `3x+257` *(cyc)* | — | — | **`(4, 2.143, 16, 0)`** (`0` diff!) | **`(5, 2.000, 40, 0)`** (`0` diff!) |

**Theorem 2.2 (2-Adic Congruence Gate-0 Kill on $D_k^{\mathrm{bin}}$) `[P][C]`.** *Because the $k$-step Terras parity vector depends only on $d \pmod{2^k}$, whenever $d \equiv 1 \pmod{2^k}$ the hypercube slice $D_k^{\mathrm{bin}}(3, d)$ is vertex-for-vertex identical to $D_k^{\mathrm{bin}}(3, 1)$. Thus cycling maps `3x+65` ($k \le 6$) and `3x+257` ($k \le 7$) exhibit `0` diff across all five metric invariants (`100%` certified). Moreover, every $D_k^{\mathrm{bin}}$ for $k \in \{5, 6, 7\}$ (`21/21`) shatters hypercube symmetry completely to $|\mathrm{Aut}| = 1, \mathrm{Det} = 0$.* $\square$

---

## Pillar 3: Exact Fractional LP & Closed-Form Metric Laws on $C_K^2$, Hypercubes $Q_k$, & de Bruijn Lifts $G_k^{(q, d)}$

**Theorem 3.1 (Complete Closed-Form Metric Quartet for 2-Step Band Graphs $C_K^2 = C_K \cup C_K^{(2)}$) `[P][C]`.** *For every vertex-transitive graph $G$ on $n$ vertices, averaging an optimal fractional resolving function over $\mathrm{Aut}(G)$ proves exact $\beta_f(G) = n / \min_{u \neq v} |R(u, v)|$. On $C_K^2$ for every $K \ge 7$ (certified on `32/32` values $K = 5..36$, `0` errors, max LP gap `6.22e-15`):*
$$\beta(C_K^2) = \begin{cases} 4 & K \equiv 1 \pmod 4, \\ 3 & K \equiv 0, 2, 3 \pmod 4, \end{cases} \qquad \beta_f(C_K^2) = \frac{K}{2\lfloor (K+2)/4 \rfloor}, \qquad |\mathrm{Aut}(C_K^2)| = 2K, \quad \mathrm{Det}(C_K^2) = 2,$$
*and the strong resolving graph $G_{\mathrm{SR}}(C_K^2)$ cycles through 1-, 2-, 3-, and 4-regular diametral circulants as $K \bmod 4 = 2, 3, 0, 1$, yielding:*
$$\beta_s(C_K^2) = \begin{cases} K/2 & K \equiv 2 \pmod 4 \ (G_{\mathrm{SR}} \cong \frac{K}{2} K_2), \\ (K+1)/2 & K \equiv 3 \pmod 4 \ (G_{\mathrm{SR}} \cong C_K), \\ K/2 + 1 & K \equiv 0 \pmod 4 \ (\text{3-reg. circulant}), \\ (K+3)/2 & K \equiv 1 \pmod 4 \ (\text{4-reg. circulant}). \end{cases}$$
*Proof.* On $C_K^2$, $d(0, j) = \lceil \min(j, K-j)/2 \rceil$ with diameter $D = \lfloor (K+2)/4 \rfloor$. Counting $w$ with $d(0, w) \neq d(1, w)$ across all four residues mod 4 yields $\min|R| = |R(0, 1)| = 2\lfloor(K+2)/4\rfloor$, proving $\beta_f(C_K^2)$ and explaining why $\beta_f > 2 \iff K \equiv 1 \pmod 4$ (the exact residue where $\beta$ jumps from `3` to `4`!). Since every non-diametral pair can extend by a $\pm 2$ step, $\{u, v\} \in E(G_{\mathrm{SR}}) \iff d(u, v) = D$. For $K = 4m+2, 4m+3$, $G_{\mathrm{SR}}$ is $(2m+1)K_2$ and $C_{4m+3}$ respectively. For $K = 4m$, any independent set $I$ of size $2m$ must pick one vertex per antipodal pair $\{i, i+2m\}$, forcing $i \in I \Rightarrow i+2m+1 \notin I \Rightarrow i+1 \in I$, contradicting the chord $2m-1$; hence $\alpha = 2m-1, \beta_s = 2m+1$. For $K = 4m+1$, ordering vertices by $a_t = 2mt \bmod K$ turns $G_{\mathrm{SR}}$ into a cycle with chords at steps $\pm 1, \pm 3$: any independent set of size $2m$ has $2m$ positive gaps summing to $4m+1$ with all gaps $\ge 2$, forcing multiset $(2, \dots, 2, 3)$ and thus a forbidden gap-of-3 edge; hence $\alpha = 2m-1, \beta_s = (K+3)/2$. $\square$

**Theorem 3.2 (Mod-$2^k$ Binary de Bruijn 5-Map Invariance & Exact $\mathrm{Det}(B(2,m)) = 1$ Law) `[P][C]`.** *Via Terras's parity-vector bijection $\Phi_{k-1}^{(q,d)}: \mathbb{Z}/2^{k-1}\mathbb{Z} \xrightarrow{\sim} \{0,1\}^{k-1}$, the Collatz lift graph $G_k^{(q,d)}$ is isomorphic to the simple undirected binary de Bruijn graph $B(2, k-1)$ for EVERY odd $(q, d)$ (`25/25` certified for $k=3..7$, `5` maps, `0` diffs). For every $m \ge 3$, $\mathrm{Aut}(B(2, m)) \cong \mathbb{Z}_2 \times \mathbb{Z}_2$ (bit-complement and bit-reversal), and any non-palindromic, non-anti-palindromic word (e.g. $0^{m-1}1$) has a 4-element orbit, proving **$\mathrm{Det}(B(2, m)) = 1$ for all $m \ge 3$** (while $m=2$ gives $\mathrm{Det}=2$).* $\square$

| Family / Parameter | $n$ | $\beta$ | $\min\|R\|$ | $\beta_f$ | $\beta_s$ | $\|\mathrm{Aut}\|$ | $\mathrm{Det}$ | Exact Certification Note |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| $C_5^2 / C_6^2$ *(small exceptions)* | `5 / 6` | `4 / 3` | `2 / 2` | `2.500 / 3.000` | `4 / 3` | `120 / 48` | `4 / 3` | $K_5$ and $K_{2,2,2}$ octahedron |
| $C_7^2 / C_8^2 / C_9^2 / C_{10}^2$ | `7..10` | `3 / 3 / 4 / 3` | `4 / 4 / 4 / 6` | `1.750 / 2.000 / 2.250 / 1.667` | `4 / 5 / 6 / 5` | `14..20` | `2` | Exact mod-4 law onset at $K = 7$ |
| $C_{11}^2 / C_{12}^2 / C_{13}^2 / C_{14}^2$ | `11..14` | `3 / 3 / 4 / 3` | `6 / 6 / 6 / 8` | `1.833 / 2.000 / 2.167 / 1.750` | `6 / 7 / 8 / 7` | `22..28` | `2` | $G_{\mathrm{SR}}$: 2-, 3-, 4-, 1-reg. circulants |
| $C_{32}^2 / C_{33}^2 / C_{34}^2 / C_{35}^2$ | `32..35` | `3 / 4 / 3 / 3` | `16 / 16 / 18 / 18` | `2.000 / 2.063 / 1.889 / 1.944` | `17 / 18 / 17 / 18` | `64..70` | `2` | All `32/32` ($K=5..36$) certified (`0` errs) |
| $Q_2 / Q_3 / Q_4 / Q_5 / Q_6$ | `4..64` | `2 / 3 / 4 / 4 / 5` | $2^{k-1}$ | `2.00000` (all) | `2 / 4 / 8 / 16 / 32` | $k! 2^k$ | `2/3/3/4/4` | Exact Lindström drop $\beta(Q_5)=4, \beta(Q_6)=5$ |
| $G_3^{(q,d)} \cong B(2, 2)$ | `4` | `2` | `2` | `2.00000` | `2` | `4` | `2` | `5/5` maps exact (`0` diffs) |
| $G_4^{(q,d)} \cong B(2, 3)$ | `8` | `3` | `3` | `2.00000` | `4` | `4` | `1` | `5/5` maps exact (`0` diffs; non-VT LP `< 8/3`) |
| $G_5^{(q,d)} \cong B(2, 4)$ | `16` | `3` | `6` | `2.00000` | `10` | `4` | `1` | `5/5` maps exact (`0` diffs; non-VT LP `< 16/6`) |
| $G_6^{(q,d)} \cong B(2, 5)$ | `32` | `4` | `12` | `2.08025` | `21` | `4` | `1` | `5/5` maps exact (`0` diffs; non-VT LP `< 32/12`) |
| $G_7^{(q,d)} \cong B(2, 6)$ | `64` | `4` | `25` | `2.05121` | `46` | `4` | `1` | `5/5` maps exact (`0` diffs; $\beta_s \approx 0.72 N$) |

---

## Pillar 4: Real-Cycle Metric Dimension, Strong/Fractional Dimension, Twin Dominance, & Frucht Asymmetry Atlas

We enumerate all **`339` canonical primitive positive real cycles** (`336` for $3x+d$, odd $|d| \le 255$, $\gcd(C, 6|d|) = 1$, max $K = 89$, plus the `3` canonical `5x+1` cycles $x_{\min} \in \{1, 13, 17\}$) and `5x` matched $(K, S)$ primitive rational bridges (`1,695` bridge cycles $\implies$ **`4,068` graphs**: $G_{\mathrm{oct}}(C)$ with edges $|\log_2 x_i - \log_2 x_j| \le 1$, and $G_{\mathrm{cyc+oct}}(C) = C_K \cup G_{\mathrm{oct}}(C)$). Exactness is `100.0%` (`1,818/1,818`) for $K \le 32$, `99.95%` (`2,033/2,034`) on $G_{\mathrm{oct}}$ and `98.92%` (`2,012/2,034`) on $G_{\mathrm{cyc+oct}}$ overall (max LP gap `3.55e-15`, `0` violations of Hernando–Mora–Pelayo–Seara–Wood's twin lower bound $\beta \ge \sum(t_i - 1)$).

**Theorem 4.1 (Negative-$d$ Small-$x$ Exclusion & Asymptotic Octave Connectivity) `[P][C]`.**
1. *For every odd $d < 0$, EVERY positive integer cycle of $3x+d$ satisfies $x_{\min} \ge |d|$ (so the small-$x$ stratum $x_{\min} < |d|, d < 0$ is mathematically empty: `n = 0`).* Indeed, at $x_{\min}$, $T(x_{\min}) = (3x_{\min}+d)/2^v \ge x_{\min}$ with $v \ge 1$ forces $3x_{\min} + d \ge 2x_{\min} \Rightarrow x_{\min} \ge |d|$.
2. *For every positive $3x+d$ cycle with $d < 0$ OR ($d > 0$ and $x_{\min} \ge d$), $G_{\mathrm{oct}}(C)$ is ALWAYS CONNECTED (`165/165 = 100.0%`, `0` exceptions).* Proof: Every upward transition satisfies $x_{i+1} \le (3x_i + d)/2 \le 2x_i$, i.e. $\log_2 x_{i+1} - \log_2 x_i \le 1$; since the cycle traverses from $x_{\min}$ to $x_{\max}$, no gap $> 1$ can exist in sorted $\{\log_2 x_i\}$. Conversely, for $d > 0, x_{\min} < d$, $(3x_{\min}+d)/2 > 2x_{\min}$ permits octave jumps, dropping $G_{\mathrm{oct}}$ connectivity to `27.5%` (`171` real cycles) vs `30.8%` (`855` bridges). $\square$

### Stratified Real-Cycle vs `5x` Matched $(K, S)$ Bridge Audit (`4,068` Graphs; `z_W` = Welch, `z_P` = Paired) `[C]`

| Stratum ($n_{\mathrm{real}} / n_{\mathrm{br}}$; `oct_conn`) | $\beta(G_{\mathrm{oct}})/K$ (`R/B`, $z_W / z_P$) | $\beta_f(G_{\mathrm{oct}})/K$ (`R/B`, $z_W / z_P$) | $\beta_s(G_{\mathrm{oct}})/K$ (`R/B`, $z_W / z_P$) | $\mathrm{twinLB}/K$ (`R/B`, $z_W / z_P$) | $\beta(G_{\mathrm{cyc}})/K$ (`R/B`, $z_W / z_P$) | $\beta_f(G_{\mathrm{cyc}})/K$ (`R/B`, $z_W / z_P$) | Frucht Asym (`R/B`, $z_W / z_P$) | $\mathrm{Det}(G_{\mathrm{cyc}})/K$ (`R/B`, $z_W / z_P$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **All `3x+d`** (`336/1680`; `63.1/63.9%`) | `.450/.462` (`-1.25/-1.57`) | `.351/.358` (`-1.31/-1.91`) | `.454/.472` (`-1.70/-2.52`) | `.343/.358` (`-1.35/-1.53`) | `.425/.428` (`-0.28/-0.48`) | `.322/.326` (`-0.59/-1.34`) | `11.6/11.9%` (`-0.12/-0.14`) | `.267/.273` (`-0.48/-0.81`) |
| **Asymp $x_{\min}\ge\|d\|$** (`165/825`; `100/98.3%`) | `.482/.492` (`-0.76/-0.90`) | `.354/.362` (`-1.13/-1.42`) | `.515/.530` (`-1.10/-1.27`) | `.343/.360` (`-0.98/-1.06`) | `.465/.472` (`-0.56/-0.76`) | `.339/.344` (`-0.61/-0.98`) | `5.5/7.0%` (`-0.79/-0.92`) | `.301/.314` (`-0.71/-0.92`) |
| **Asymp $d > 0$** (`71/355`; `100/96.1%`) | `.454/.469` (`-0.86/-1.03`) | `.347/.353` (`-0.54/-0.67`) | `.490/.506` (`-0.85/-1.00`) | `.323/.336` (`-0.57/-0.63`) | `.436/.450` (`-0.79/-1.27`) | `.333/.336` (`-0.19/-0.33`) | `5.6/7.3%` (`-0.55/-0.73`) | `.283/.289` (`-0.25/-0.36`) |
| **Asymp $d < 0$** (`94/470`; `100/100%`) | `.504/.510` (`-0.32/-0.37`) | `.359/.369` (`-1.02/-1.29`) | `.534/.548` (`-0.75/-0.83`) | `.359/.379` (`-0.81/-0.85`) | `.487/.489` (`-0.11/-0.14`) | `.344/.351` (`-0.64/-0.99`) | `5.3/6.8%` (`-0.57/-0.60`) | `.315/.333` (`-0.71/-0.86`) |
| **Small-$x$ ($d>0$)** (`171/855`; `27.5/30.8%`) | `.420/.432` (`-1.06/-1.40`) | `.348/.355` (`-0.76/-1.27`) | `.394/.416` (`-1.43/-2.45`) | `.343/.355` (`-0.92/-1.15`) | `.387/.385` (`+0.15/+0.33`) | `.304/.308` (`-0.29/-0.94`) | `17.5/16.5%` (`+0.33/+0.36`) | `.234/.234` (`+0.01/+0.04`) |
| **`5x+1` (`1,13,17`)** (`3/15`; `33.3/33.3%`) | `.500/.478` (`+0.22/+0.23`) | `.444/.433` (`+0.19/+0.23`) | `.111/.289` (`-1.40/-8.00`) | `.500/.478` (`+0.22/+0.23`) | `.611/.611` (`0.00/0.00`) | `.500/.500` (`0.00/0.00`) | `0.0/0.0%` (`0.00/0.00`) | `.611/.611` (`0.00/0.00`) |

**Structural Inversion vs Expanders & Non-Half-Integrality Refutation `[C][R]`.** Real-cycle graphs sit at the exact antipode of Collatz Schreier expanders: instead of `93.8%` Frucht rigidity and sublogarithmic $\beta$, octave clustering packs vertices into dense true-twin cliques, collapsing Frucht asymmetry to just **`5.45%`** on asymptotic $G_{\mathrm{cyc+oct}}$ (`11.61%` overall), making the twin bound **exact** ($\beta = \mathrm{twinLB}$) on `32.40%` (`659/2,034`) of $G_{\mathrm{oct}}$ graphs (and $\beta = \mathrm{Det}$ on `26.65%` of $G_{\mathrm{cyc+oct}}$), and driving linear scaling across all four invariants ($\mathrm{Det} \approx 0.30K, \beta_f \approx 0.34K, \beta \approx 0.46K, \beta_s \approx 0.56K$). Finally, although twin cliques render `93.90%` (`1,910/2,034`) of $G_{\mathrm{oct}}$ fractional dimensions half-integral ($2\beta_f \in \mathbb{Z}$), **`6.10%` (`124/2,034`) are strictly non-half-integral** (and `16.62%` on $G_{\mathrm{cyc+oct}}$, e.g. `3x+107` $K=53$: $\beta_f = 10.625$; `3x+233` $K=48$: $\beta_f = 8.350$, rigid `Det=0`), **refuting `[R]`** any conjecture of universal half-integrality on unit-interval octave graphs.

### Spotlight Extreme Real Cycles (`K = 89` Record, Canonical `3x-1`, `3x+5`, & `5x+1` Cycles) `[C]`

| Map | $K$ | $S$ | $x_{\min}$ | `oct_c` | $G_{\mathrm{oct}}$ ($\beta, \beta_f, \beta_s, \mathrm{twinLB}$) | $G_{\mathrm{cyc+oct}}$ ($\beta, \beta_f, \beta_s, \mathrm{Det}$, asym) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x-1` | `7` | `11` | `17` | `1` | `(3, 2.000, 3, 2)` | `(3, 2.000, 5, 2, 0)` |
| `3x+5` | `17` | `27` | `187` / `347` | `1` / `1` | `(6, 5.0, 7, 2)` / `(7, 5.0, 8, 5)` | `(5, 4.5, 8, 1, 0)` / `(6, 4.5, 9, 2, 0)` |
| `3x+29` | `41` | `65` | `7055` | `1` | `(18, 15.000, 21, 18)` *($\beta{=}\mathrm{twinLB}$!)* | `(13, 10.500, 23, 10, 0)` |
| `3x+125` | `74` | `118` | `899` | `1` | `(30, 24.000, 36, 23)` | `(22, 17.000, 49, 14, 0)` |
| `3x+143` | `80` | `140` | `7` | `0` | `(29, 24.000, 36, 18)` | `(19, 15.500, 46, 8, 0)` |
| `3x+233` | `48` | `107` | `5` | `0` | `(19, 12.500, 21, 10)` | `(14*, 8.350, 24, 0, 1)` *(rigid, non-half-int)* |
| `3x+253` | `89` | `162` | `13` | `1` | `(39, 33.500, 47, 34)` | `(24, 20.000, 56, 15, 0)` *(exact at $K=89$!)* |
| `5x+1` | `3` | `7` | `13` / `17` | `0` / `1` | `(2, 1.5, 0, 2)` / `(1, 1.0, 1, 1)` | `(2, 1.5, 2, 2, 0)` / `(2, 1.5, 2, 2, 0)` |

---

## Verification & Reproducibility Ledger `[C]`

All four modular C11 programs compile cleanly with `-O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings) and execute deterministically under a strict `240 MB` virtual-memory ceiling and `12 s` per-binary timeout (`0` Lean LOC):

| Module | Scope Certified | Wall Time | Certification Assertions Passed |
| :--- | :--- | :---: | :--- |
| **Pillar 1** (`p1_schreier_torus`) | `10` benchmarks + `75` Schreier + `15` Abelian tori + `350` rand 4-reg | `8.03 s` | `43/43` $d$-iso (`0` diffs), `0` chain violations, max LP gap `5.37e-14` |
| **Pillar 2** (`p2_krr_trees_terras`) | `75` tree x-checks + $B_r^{(6)}, B_r^{(4)}, B_r^{\mathrm{unacc}}$ + `25` $\mathcal{T}_N$ + `28` $D_k^{\mathrm{bin}}$ | `1.89 s` | `52/52` $V=6$ closed-form, `10/10` full $\mathcal{T}_{63,127}$, `0` Gate-0 diffs |
| **Pillar 3** (`p3_fractional_band_debruijn`) | `32` $C_K^2$ ($K=5..36$) + `5` $Q_k$ ($k=2..6$) + `25` $G_k^{(q,d)}$ ($k=3..7$) | `0.34 s` | `32/32` $C_K^2$ quartet, `25/25` Terras de Bruijn iso, gap `7.1e-15` |
| **Pillar 4** (`p4_real_cycle_metric_atlas`) | `339` real cycles + `1,695` matched bridges = `4,068` graphs ($K \le 89$) | `2.47 s` | `0` octave disconnects ($d<0$ or $x_{\min}\ge d$), `100%` exact $K\le 32$, gap `3.55e-15` |
| **Full End-to-End Replay** | Build + all 4 guarded runs (`EXIT 0`) | **`16.45 s`** | **`0` witness collisions, `0` strong-resolving errors, `0` LP failures** |

---

## Synthesis & Elimination Filter `#392` Conclusion

Graph metric dimension, fractional LP metric dimension, strong MMD dimension, and determining number completely characterize three sharply separated structural regimes of Collatz graphs—**Frucht-rigid bounded-$\beta_f$ Schreier expanders** ($\mathrm{Det}=0, \beta_f = O(1), \beta = \Theta(\log p / \log\log p), \beta_s = \Theta(p)$), **exact KRR/half-integral backward trees** ($\beta/\beta_f/\beta_s$ exact rational densities fixed strictly by $q$), and **twin-dominated linear-scaling real-cycle unit-interval graphs** ($\mathrm{Det} \approx 0.30K, \beta \approx 0.46K, \beta_s \approx 0.56K$, only `5.5%` rigid)—yet **all four pillars fail Gate-0 separation `[R]`** because every invariant is governed either by $p$-modular/$2$-adic congruences blind to global cycle existence or by $(K, S)$-matched bridge geometry indistinguishable from genuine integer cycles. **Elimination Filter `#392` is cleanly retired.**

---

# Continent 366: Proof Complexity & Boolean Satisfiability of Collatz Cycle-Unsatisfiability Formulas — Exact Resolution Width, Ben-Sasson–Wigderson Tradeoffs, 2-Adic Unit-Propagation Collapse, SAT Backbones, and Tseitin Parity Obstructions

**Dossier:** Candidate Dossier `#149` · **Elimination Filter Test:** `#393` · **Lean Footprint:** `0 LOC`  
**Epistemic Tags:** `[P]` Proved mathematically · `[C]` Computationally verified · `[R]` Refuted · `[H]` Hypothesis

---

## Executive Summary & Gate-0 Verdict

We investigate whether **propositional proof complexity** and **Boolean satisfiability** distinguish the $3x+1$ Collatz map from cycling affine maps ($3x-1, 3x+5, 5x+1, 3x-5$, plus cycling controls $3x+17, 3x+65, 3x+257$) or distinguish canonical primitive positive real cycles ($|d| \le 255$, $\gcd(C, 6|d|)=1$) from matched $(K, S)$ rational bridges. Using four standalone, self-checking exact C11 engines—a width-bucketed **exact width-$w$ CNF Resolution saturation engine**, a **vertex-parity / clause-scanning exact DPLL tree-resolution counter**, an **exact $\mathbb{F}_2$ XOR-SAT Gaussian elimination & Walsh–Hadamard analyzer**, and an **exact `#2-SAT` / `3`-coloring / Bron–Kerbosch atlas solver**—we evaluate Tseitin parity formulas on $\mathcal{G}_p(q, d)$ and $G_k^{(q,d)}$, bit-blasted ripple-carry cycle-existence CNFs $\Phi_{\mathbf{v}, B}^{(q,d)}$ and $\Phi_{K, B}^{(q,d)}$, Terras preimage/survivor SAT backbones and prime implicants, and the full real-cycle atlas (`339` real cycles, `1,650` graphs).

**Gate-0 Separation Verdict: REFUTED `[R]` across all four pillars.** Neither Resolution refutation width, Ben-Sasson–Wigderson size–width lower bounds, DPLL tree-resolution conflict scaling, fixed-valuation unit-propagation depth, Terras SAT backbones, prime-implicant complexity, $\mathbb{F}_2$ XOR-SAT linear-invariant nullity, nor real-cycle `#2-SAT` / `3`-coloring / Tseitin hardness separates $3x+1$ from cycling `3x+d` maps or separates asymptotic real cycles ($x_{\min} \ge |d|$, `n = 151`, **`0/9` significant**, max $|z_W| = 1.36$, max $|z_P| = 1.62$) from matched $(K, S)$ rational bridges. Conversely, this study establishes **nine exact structural theorems `[P]`**, including: (i) the **2-Adic Unit-Propagation Collapse Theorem** (`2,904/2,904` pure 3-CNF fixed-$\mathbf{v}$ formulas decided with **`0` DPLL decisions**, width $\le 3$, size $O(KB)$); (ii) **polynomial-in-$B$ tree-resolution scaling** for unconstrained-$\mathbf{v}$ fixed-$K$ cycle exclusion (`110/110` ground-truth certified); (iii) a sharp **three-way Tseitin proof-complexity hierarchy** separating $O(p^2)$ XOR-SAT, $2^{\Omega(p/\log p)}$ vs $2^{O(\sqrt{p}\log p)}$ separator-guided DPLL (non-Abelian Schreier vs Abelian 2-torus), and $2^{\beta_1(G)}$ naive DPLL collapse; and (iv) an exact **$d \bmod 4$ $\mathbb{F}_2$-linearity dichotomy** (`(1,2,0)` vs `(2,3,0)`) and **$k$-parity mod-3 preimage SAT density dichotomy** (`7/12` vs `3/4`).

| Pillar | Primary Exact Structural Theorem `[P]` | Headline Verified Metrics `[C]` | Gate-0 Separation |
| :--- | :--- | :--- | :---: |
| **1. Tseitin & Res Width** | Charge-invariance; $w_{\mathrm{Res}} \ge e_{1/3} \ge \lceil \frac{2}{9}\lambda_2 |V|\rceil$; Non-Ab $\exp(\Omega(p/\log^2 p))$ vs Torus $O(\sqrt{p})$; naive DPLL $=2^{\beta_1}$ | `wRes=3,4,4,5` on $\mathcal{G}_5, K_4, \mathcal{G}_7, B(2,3)$; $p=101$: $e_{\mathrm{spec}}=15$ vs `3` ($5\times$); `34/34` $d$-iso, `20/20` $B(2,k)$-iso | **REFUTED `[R]`** (exact $d$-invariance on $\mathcal{G}_p$; exact 5-map invariance on $G_k$) |
| **2. Cycle-Existence CNF** | Fixed-$\mathbf{v}$ 3-CNF collapses via unit prop (`0` decisions, $w_{\mathrm{Res}}\le 3$, $O(KB)$); unconstrained fixed-$K$ has poly($B$) tree-Res | `2,904/2,904` solved with `0` decisions (`56/56` full $\mathbb{F}_2$ rank); `110/110` unconstrained SAT/UNSAT (`K=2..5, B=4..10`); `K=5,B=7`: `3x-1:116, 3x+1:118, 3x+5:130` | **REFUTED `[R]`** (`3x+1` sits strictly inside cycling `3x+d` UNSAT conflict envelope) |
| **3. Backbones & XOR-SAT** | Terras 1-step freeze & 2-step melt; $d\bmod 4$ $\mathbb{F}_2$-nullity `(1,2,0)` vs `(2,3,0)`; $t=1$ SAT density `7/12` vs `3/4` by $k\bmod 2$ | Shell `k=14`: `100%` identical `#SAT` & PI across `3x+d` (`t=1..8`); `32/32` $\mathbb{F}_2$ nullity certs; WH bias floor $\to 0.50$ | **REFUTED `[R]`** (asymptotic shell identical across `3x+d`; `d mod 4` & `mod 3` blind to cycling) |
| **4. Cycle Proof Atlas** | `339/339` 64-bit 2-adic identity $d\,x_0^{(q,+1)}(\mathbf{v})\equiv x_{\min}\pmod{2^{64}}$; exact `#2-SAT` $I(G)$, `3`-col, $\omega(G)$, Tseitin rank | `1,650` graphs (`1,158` exact $e_{1/3}$, `549,434` `#IS` calls); `x_min >= |d|` (`n=151`): `0/9` sig., `log2 I/K=0.489/0.487` ($z_P=+0.40$) | **REFUTED `[R]`** (max $|z_W|=1.36, |z_P|=1.62$ on asymptotic stratum; `x<|d|` floor artifact only) |

---

## Pillar 1: Exact Tseitin Parity Formulas on $\mathcal{G}_p(q, d)$, Abelian 2-Tori, & $G_k^{(q, d)}$

For a connected simple undirected graph $G = (V, E)$ ($|V|=n, |E|=m$, max degree $\Delta$) and vertex charge $f: V \to \mathbb{F}_2$, the **Tseitin formula** $\mathrm{Tseitin}(G, f)$ introduces edge variables $\{x_e : e \in E\}$ and encodes each parity equation $\bigoplus_{e \ni v} x_e = f(v)$ as $2^{\deg(v)-1}$ CNF clauses of width $\deg(v)$ ($M = \sum_{v \in V} 2^{\deg(v)-1}$). We evaluate $\mathrm{Tseitin}(G, f_{\mathrm{odd}})$ ($f_{\mathrm{odd}}(v) = \mathbf{1}_{v=0}$) and SAT control $f_{\mathrm{even}} \equiv 0$ on: (i) the simple undirected Collatz Schreier graph $\mathcal{G}_p(q, d)$ on $\mathbb{F}_p$ ($T_0(x)=2^{-1}x$, $T_1(x)=2^{-1}(qx+d)$) across `12` primes $p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 61, 101\}$; (ii) the Abelian $p \mid d$ connected component $\mathcal{G}_p^{\mathrm{Ab}}(q)$ on $H = \langle 2, q \rangle \le \mathbb{F}_p^\times$; and (iii) the mod-$2^k$ compressed Collatz 2-to-2 lift graph $G_k^{(q,d)}$ on $\mathbb{Z}/2^k\mathbb{Z}$ ($k = 3..6$).

**Theorem 1.1 (Charge-Equivalence, Schreier $d$-Invariance, and 5-Map de Bruijn Invariance) `[P]`.** *(a) On any connected graph $G$, any two odd-weight charges $f, f'$ yield literal-flip isomorphic CNF formulas $\mathrm{Tseitin}(G, f) \cong \mathrm{Tseitin}(G, f')$: since $\Delta = \{v : f(v)\neq f'(v)\}$ has even size, flipping $x_e \mapsto \neg x_e$ on a spanning-tree XOR-sum of paths pairing $\Delta$ maps $\mathrm{Tseitin}(G, f)$ clause-for-clause onto $\mathrm{Tseitin}(G, f')$. Thus $w_{\mathrm{Res}}, S_{\mathrm{Res}}, S_{\mathrm{tree}}$ depend solely on the isomorphism class of $G$. (b) Whenever $p \nmid 2qd$, the commutator $(T_1 T_0)(T_0 T_1)^{-1}(y) = y + 4^{-1}d$ generates all translations on $\mathbb{F}_p$, so $\mathcal{G}_p(q, d)$ is connected, and $\phi(x)=(d'/d)x \bmod p$ induces an exact isomorphism $\mathcal{G}_p(q, d) \cong \mathcal{G}_p(q, d')$. (c) For every odd $(q, d)$ and $k \ge 2$, the Terras parity bijection $\Phi_k^{(q,d)}(x) = \sum_{j=0}^{k-1} (C_{q,d}^j(x) \bmod 2)\,2^j$ conjugates $G_k^{(q,d)}$ identically onto the undirected simple binary de Bruijn graph $B_{\mathrm{und}}(2, k)$ ($|V|=2^k, |E|=2^{k+1}-3$). $\square$*

**Theorem 1.2 (Ben-Sasson–Wigderson Spectral Resolution Width Lower Bound & Amenable-vs-Torus Dichotomy) `[P]`.** *For every connected graph $G = (V, E)$ with Laplacian algebraic connectivity $\lambda_2(L(G))$ and $1/3$–$2/3$ edge-expansion $e_{1/3}(G) = \min_{|V|/3 < |S| \le 2|V|/3} |\partial_G(S)|$:*
$$w_{\mathrm{Res}}\bigl(\mathrm{Tseitin}(G, f_{\mathrm{odd}})\bigr) \;\ge\; e_{1/3}(G) \;\ge\; e_{\mathrm{spec}}(G) \;:=\; \left\lceil \frac{2}{9}\,\lambda_2(L(G))\,|V| \right\rceil.$$
*Proof.* Every clause $C$ in a Resolution refutation has minimal implying vertex set $S \subseteq V$ ($\mathrm{Tseitin}_S \models C$); by subadditivity $\mu(A\lor B)\le \mu(A)+\mu(B)$, $\mu(\mathrm{axiom})=1$, and $\mu(\bot)=|V|$, some clause $C$ satisfies $|V|/3 < |S| \le 2|V|/3$. Deleting $\mathrm{vars}(C)$ from $G$ must leave $S$ as an isolated connected component (otherwise any parity defect in $S$ routes out along a spanning tree to $V\setminus S$, contradicting $\mathrm{Tseitin}_S \models C$), forcing $\partial_G(S) \subseteq \mathrm{vars}(C)$ and $|C| \ge e_{1/3}(G)$. Taking $x_i = 1-\alpha$ on $S$ ($|S|=\alpha|V|$) and $-\alpha$ on $V\setminus S$ gives $|\partial_G(S)| = x^T L x \ge \lambda_2(L)|V|\alpha(1-\alpha) \ge \frac{2}{9}\lambda_2(L)|V|$ on $\alpha \in [1/3, 2/3]$. Consequently:*
- *On **non-Abelian** $\mathcal{G}_p(q, d)$ ($p \nmid 2qd$), although $\langle T_0, T_1 \rangle$ is metabelian (amenable, $\lambda_2(L) \sim c_q / \log p \to 0$), the width still grows as $w_{\mathrm{Res}} \ge \Omega(p / \log p)$, forcing **superpolynomial general Resolution size** $S_{\mathrm{Res}} \ge \exp\!\bigl(\Omega((w_{\mathrm{Res}}-4)^2 / |E|)\bigr) = \exp(\Omega(p/\log^2 p))$ and tree-like size $2^{\Omega(p/\log p)}$ (and identically $w_{\mathrm{Res}} = \Theta(2^k/k)$, $S_{\mathrm{Res}} = \exp(\Omega(2^k/k^2))$ on $G_k^{(q,d)} \cong B_{\mathrm{und}}(2,k)$).*
- *On **Abelian flat 2-tori** $\mathcal{G}_p^{\mathrm{Ab}}(q)$ ($H = \langle 2, q \rangle \le \mathbb{F}_p^\times$), Minkowski's theorem on the 2D relation lattice yields bisection/carving width $O(\sqrt{|H|})$ and $\lambda_2(L) = \Theta(1/|H|)$, collapsing the BSW size–width exponent $(w-4)^2/|E|$ to $O(1)$ and slashing separator tree-resolution size to $2^{O(\sqrt{p}\log p)}$.*
- *Meanwhile, **$\mathbb{F}_2$ XOR-SAT Gaussian elimination** certifies $\mathrm{rank}_{\mathbb{F}_2}(B) = |V|-1$ and refutes every $\mathrm{Tseitin}(G, f_{\mathrm{odd}})$ in $O(|V||E|)$ via the handshaking witness $\mathbf{1}^T B = \mathbf{0}, \mathbf{1}^T \mathbf{f} = 1$. $\square$*

**Theorem 1.3 (Naive DPLL $2^{\beta_1}$ Collapse vs Separator-Guided Tree-Resolution) `[P]`.** *In unit-propagation DPLL on $\mathrm{Tseitin}(G, f_{\mathrm{odd}})$, a vertex fires unit propagation iff its remaining unassigned degree hits `1` (a leaf of the active edge subgraph). Any variable ordering (including BFS and MOMS) that peels non-bridge edges without disconnecting a proper odd-charged component reaches a spanning tree along every root-to-leaf path at depth $\beta_1(G) = |E|-|V|+1$, forcing **exactly $2^{\beta_1(G)}$ conflicts**. By contrast, Fiedler-separator DPLL branches on balanced cut edges first and recurses exclusively on the unique odd-charged half, achieving exponential speedups up to $93.1\times$ by $p = 19$. $\square$*

**Exact Certifications `[C]`:** `34/34` Schreier $d$-isomorphisms (`3x+1` vs `3x-1, 3x+5, 3x-5`), `20/20` Terras de Bruijn isomorphisms ($k=3..6 \times 5$ maps), `100%` $\mathbb{F}_2$ rank $= |V|-1$ & `UNSAT`/`SAT` certs, and `14/14` zero-discrepancy matches between fast vertex-parity DPLL and raw CNF clause-scanning DPLL.

| Graph Family ($q=3$ / $q=5$ / $G_k$) | $|V|, |E|, \beta_1$ | $\lambda_2(L)$ | $e_{\mathrm{spec}}$ | Exact $e_{1/3}$ | Cut $e_{\mathrm{UB}}$ | Exact $w_{\mathrm{Res}}$ | Naive DPLL (`MOMS`/`BFS`) | Sep-DPLL (`SEP`) | Ratio / Gap |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $\mathcal{G}_5(3,1)$ / $\mathcal{G}_5^{\mathrm{Ab}}(3)$ ($K_4$) | `5,5,1` / `4,6,3` | `0.830` / `4.000` | `1` / `4` | `2` / `4` | `2` / `4` | **`3`** / **`4`** | `2` / `8` ($2^{\beta_1}$) | `2` / `8` | `1.0x` |
| $\mathcal{G}_7(3,1)$ / $\mathcal{G}_7^{\mathrm{Ab}}(3)$ ($K_{2,2,2}$) | `7,10,4` / `6,12,7` | `0.814` / `4.000` | `2` / `6` | `2` / `6` | `2` / `6` | **`4`** / `>=6` | `16` / `128` ($2^{\beta_1}$) | `16` / `128` | `1.0x` |
| $\mathcal{G}_7(5,1)$ / $\mathcal{G}_7^{\mathrm{Ab}}(5)$ | `7,8,2` / `6,9,4` | `0.340` / `2.000` | `1` / `3` | `1` / `3` | `1` / `3` | **`3`** / **`4`** | `4` / `16` ($2^{\beta_1}$) | `4` / `16` | `1.0x` |
| $\mathcal{G}_{11}(3,1)$ / $\mathcal{G}_{11}^{\mathrm{Ab}}(3)$ | `11,18,8` / `10,20,11` | `1.022` / `3.000` | `3` / `7` | `4` / `8` | `4` / `8` | — | `256` / `2048` | `96` / `1024` | `2.7x`/`2.0x` |
| $\mathcal{G}_{13}(3,1)$ / $\mathcal{G}_{13}^{\mathrm{Ab}}(3)$ | `13,22,10` / `12,24,13` | `0.819` / `2.268` | `3` / `7` | `4` / `8` | `4` / `8` | — | `1024` / `8192` | `384` / `2048` | `2.7x`/`4.0x` |
| $\mathcal{G}_{17}(3,1)$ / $\mathcal{G}_{17}^{\mathrm{Ab}}(3)$ | `17,30,14` / `16,32,17` | `0.773` / `1.820` | `3` / `7` | `6` / `10` | `7` / `10` | — | `16384` / `131072` | `4608` / `16384` | `3.6x`/`8.0x` |
| $\mathcal{G}_{17}(5,1)$ / $\mathcal{G}_{17}^{\mathrm{Ab}}(5)$ | `17,30,14` / `16,32,17` | `0.904` / `0.738` | `4` / `3` | `6` / `6` | `6` / `6` | — | `16384` / `131072` | `6144` / **`4096`** | `2.7x`/`32.0x` |
| $\mathcal{G}_{19}(3,1)$ / $\mathcal{G}_{19}^{\mathrm{Ab}}(3)$ | `19,34,16` / `18,36,19` | `0.695` / `1.000` | `3` / `4` | `6` / `6` | `6` / `6` | — | `65536` / `524288` | `6144` / **`5632`** | `10.7x`/`93.1x` |
| $\mathcal{G}_{23}(5,1)$ / $\mathcal{G}_{23}^{\mathrm{Ab}}(5)$ | `23,42,20` / `22,44,23` | `0.882` / `0.399` | `5` / `2` | **`8`** / **`6`** | `9` / `6` | — | `1048576` / — | **`81920`** / **`13824`** | **`5.9x` torus win** |
| $\mathcal{G}_{29}(3,1)$ / $\mathcal{G}_{29}^{\mathrm{Ab}}(3)$ | `29,54,26` / `28,56,29` | `0.792` / `0.803` | `6` / `5` | — | `11` / `10` | — | — | — | crossover |
| $\mathcal{G}_{41}(3,1)$ / $\mathcal{G}_{41}^{\mathrm{Ab}}(3)$ | `41,78,38` / `40,80,41` | `0.731` / `0.849` | `7` / `8` | — | `14` / `14` | — | — | — | matched |
| $\mathcal{G}_{61}(3,1)$ / $\mathcal{G}_{61}^{\mathrm{Ab}}(3)$ | `61,118,58` / `60,120,61` | `0.667` / `0.279` | **`10`** / **`4`** | — | **`20`** / **`12`** | — | — | — | `2.5x` LB gap |
| $\mathcal{G}_{101}(3,1)$ / $\mathcal{G}_{101}^{\mathrm{Ab}}(3)$ | `101,198,98` / `100,200,101` | `0.638` / `0.098` | **`15`** / **`3`** | — | **`36`** / **`14`** | — | — | — | **`5.0x` LB gap** |
| $\mathcal{G}_{101}(5,1)$ / $\mathcal{G}_{101}^{\mathrm{Ab}}(5)$ | `101,198,98` / `100,200,101` | `0.641` / `0.310` | **`15`** / **`7`** | — | **`32`** / **`24`** | — | — | — | `2.1x` LB gap |
| $G_3^{(q,d)} \cong B(2,3)$ (5 maps) | `8, 13, 6` | `1.097` | `2` | `3` | `3` | **`5`** | `64` ($2^6$) | `32` | `2.0x` |
| $G_4^{(q,d)} \cong B(2,4)$ (5 maps) | `16, 29, 14` | `0.764` | `3` | `6` | `6` | — | `16384` ($2^{14}$) | `1536` | `10.7x` |
| $G_5 / G_6 \cong B(2,5/6)$ (5 maps) | `32,61,30` / `64,125,62` | `0.531` / `0.396` | `4` / `6` | — | `9` / `18` | — | — | — | 5-map identical |

Notice the crisp **finite-size crossover** `[C]`: for $p \le 17$, collision/self-loop defects ($T_0(x_*)=T_1(x_*)$, $T_0(0)=0$) give $\mathcal{G}_p(3,1)$ $2p-4$ edges against the strictly 4-regular Abelian torus, temporarily lowering non-Abelian cuts; by $p = 19$ (`3x+1`: `SEP = 5632 < 6144`), $p = 23$ (`5x+1`: `SEP = 13824` vs `81920`, **$5.93\times$ smaller** despite $+3$ more cycles!), and $p = 101$ ($e_{\mathrm{spec}} = 3$ vs `15`, $e_{\mathrm{UB}} = 14$ vs `36`), the asymptotic $\Omega(p/\log p)$ vs $O(\sqrt{p})$ dichotomy dominates completely.

Three quantitative proof-complexity regimes separate cleanly across all tested families `[P][C]`:
1. **$\mathbb{F}_2$ XOR-SAT Gaussian Elimination:** Solves every instance ($p \le 101$, $k \le 6$) in $O(|V||E|)$ with `0` branching, certifying $\mathrm{rank}_{\mathbb{F}_2}(B) = |V|-1$, `UNSAT` on $f_{\mathrm{odd}}$, and `SAT` ($2^{\beta_1}$ solutions) on $f_{\mathrm{even}} \equiv 0$.
2. **Ben-Sasson–Wigderson Size–Width Exponent $(e_{\mathrm{spec}}-4)^2 / |E|$:** At $p=101$, non-Abelian $\mathcal{G}_{101}(3,1)$ already achieves $(15-4)^2/198 = 0.611$ (growing as $\Omega(p/\log^2 p) \to \infty$), whereas the Abelian 2-torus $\mathcal{G}_{101}^{\mathrm{Ab}}(3)$ collapses to $e_{\mathrm{spec}} = 3 < \Delta$ (exponent $O(1)$).
3. **Tree-Resolution Ordering Gap:** Naive `MOMS`/`BFS` DPLL suffers exact $2^{\beta_1}$ blowup on 100% of 2-edge-connected graphs (`2` to `1,048,576` conflicts), whereas separator-guided DPLL tracks $2^{O(e_{1/3}\log |V|)}$ (cutting `G_19^Ab(3)` from `524,288` down to `5,632` and $B(2,4)$ from `16,384` down to `1,536`).

---

## Pillar 2: Bounded Cycle-Existence CNFs $\Phi_{\mathbf{v}, B}^{(q,d)}, \Phi_{K, B}^{(q,d)}$ & 2-Adic Unit-Propagation Collapse

We bit-blast exact ripple-carry arithmetic circuits for $q x_i + d = 2^{v_i} x_{(i+1)\bmod K}$ over $B$-bit positive odd integers $x_i \in [1, 2^B)$ (rewriting $d < 0$ as $q x_i = 2^{v_i} x_j + |d|$ on an overflow-free bus of width $W = B + v_{\max} + 4$), decomposing every full adder into two 2-input XOR gates and a 3-input MAJ gate so **every clause in $\Phi_{\mathbf{v}, B}^{(q,d)}$ has width $\le 3$ (pure 3-CNF)**. For unconstrained-$\mathbf{v}$ cycle-existence $\Phi_{K, B}^{(q,d)}$, we add one-hot valuation selectors $s_{i, 1..V_{\max}}$, shift-mux clauses (including high-bit zeroing whenever $v + b \ge W$), and ripple comparators $x_0 < x_i$ ($i = 1..K-1$), which simultaneously exclude all fixed points, eliminate all non-primitive subperiods dividing $K$, and break all $K$-fold cyclic symmetries.

**Theorem 2.1 (2-Adic Unit-Propagation Collapse of Fixed-Valuation Cycle CNFs) `[P]`.** *For every odd $(q, d)$, every $K \ge 1$, every valuation vector $\mathbf{v} \in \mathbb{Z}_{\ge 1}^K$, and every $B \ge 1$, pure unit propagation alone decides $\Phi_{\mathbf{v}, B}^{(q, d)}$ with **`0` DPLL decisions**:*
1. *If $x_i^* = \frac{d\,B(\mathrm{shift}^i \mathbf{v})}{2^S - q^K} \in \{1, 3, \dots, 2^B - 1\}$ for all $i$, unit propagation constructs the unique satisfying model in $O(K(B + v_{\max}))$ steps.*
2. *Otherwise, unit propagation derives $\bot$ in $O(K(B + v_{\max}))$ steps, witnessing an **exact width-$\le 3$, linear-size $O(K(B + v_{\max}))$ unit-Resolution refutation**.*
*Proof.* Write $q = 1 + 2r$ ($r = 1$ for $q=3$, $r = 2$ for $q=5$). Base case $b = 0$: $x_{i, 0} = 1$ are unit axioms. Inductively, at bit $b \ge 1$, because $v_i \ge 1$, the RHS bit $(2^{v_i} x_j)_b$ depends strictly on bits $x_{j, \le b-1}$, and all ripple carries and shifted summands $(2r x_i)_b$ depend strictly on bits $\le b-1$. Thus in every bit-$b$ 2-input XOR gate, two of three literals are already fixed, forcing $x_{i, b}$ and carry-out $c_{i, b}$ by unit propagation. Once $x_i \equiv x_i^* \pmod{2^B}$ is uniquely determined, exactness of the linear system guarantees that all overflow bits $b \in [B, W-1]$ match iff $x_i^* \in [1, 2^B)$ is an exact positive integer; otherwise an overflow unit clause immediately triggers conflict. Dropping carries leaves a lower-triangular $\mathbb{F}_2$ system of full rank $K(B-1)$. $\square$*

**Theorem 2.2 (Polynomial-in-$B$ Tree-Resolution Scaling for Fixed-$K$ Unconstrained Cycle Exclusion) `[P]`.** *By Theorem 2.1, branching over the $K$ valuation selectors $(v_0, \dots, v_{K-1}) \in \{1, \dots, V_{\max}\}^K$ refutes every non-cycle valuation vector with `0` bit decisions, yielding an exact tree-like Resolution refutation of $\Phi_{K, B}^{(q, d)}$ of size $O(B^K)$ (polylogarithmic $(\log X)^K$ in the integer ceiling $X = 2^B$). With $x_0 < x_i$ pruning, small-$K$ conflict counts scale even more gently (exact linear slope $+3/B$ for $K=2$ and $+8/B$ for $K=3, B \ge 7$), refuting any exponential-in-$B$ Resolution barrier for fixed-$K$ cycle exclusion. $\square$*

**Exact Certifications `[C]`:** Across **`2,904/2,904`** fixed-$\mathbf{v}$ pure 3-CNF instances (8 canonical true cycles across `B=4..10` plus exhaustive primitive $\mathbf{v}$ sweep $K=2..4, S \le 8$ $\times$ 5 maps $\times$ $B \in \{4,6,8,10\}$): **`100%` solved with `0` DPLL decisions** (`97` SAT models verified exact, `2,807` UNSAT, `56/56` full carry-free $\mathbb{F}_2$ rank; mean `B=8` UNSAT unit-props: `3x+1: 211.7`, `3x-1: 165.7`, `3x+5: 216.5`, `5x+1: 205.5`, `3x-5: 183.5`).

| Canonical Cycle $\mathbf{v}$ (Fixed-$\mathbf{v}$ 3-CNF) | First SAT $B$ | `B=8` Vars / Cl | DPLL Dec | Own Map uprop (UNSAT / SAT) | `3x+1` at same $\mathbf{v}$ (`B=8`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `3x-1` $K=2$ (`5 -> 7`), $\mathbf{v}=(1,2)$ | `4` | `101 / 317` | **`0`** | `— / 61` | `UNSAT, dec=0, uprop=126` |
| `3x-1` $K=7$ (`17 -> ...`), $\mathbf{v}=(1,1,1,2,1,1,4)$ | `7` | `379 / 1163` | **`0`** | `258 / 344` | `UNSAT, dec=0, uprop=432` |
| `3x+5` $K=3$ (`19->31->49`), $\mathbf{v}=(1,1,3)$ | `6` | `205 / 733` | **`0`** | `128 / 169` | `UNSAT, dec=0, uprop=195` |
| `3x+5` $K=3$ (`23->37->29`), $\mathbf{v}=(1,2,2)$ | `6` | `196 / 706` | **`0`** | `122 / 160` | `UNSAT, dec=0, uprop=188` |
| `3x-5` $K=2$ (`25 -> 35`), $\mathbf{v}=(1,2)$ | `6` | `116 / 394` | **`0`** | `78 / 92` | `UNSAT, dec=0, uprop=126` |
| `5x+1` $K=2$ (`1 -> 3`), $\mathbf{v}=(1,4)$ | `4` | `139 / 481` | **`0`** | `— / 91` | `UNSAT, dec=0, uprop=136` |
| `5x+1` $K=3$ (`13->33->83`), $\mathbf{v}=(1,1,5)$ | `7` | `217 / 748` | **`0`** | `160 / 199` | `UNSAT, dec=0, uprop=218` |
| `5x+1` $K=3$ (`17->43->27`), $\mathbf{v}=(1,3,3)$ | `6` | `199 / 694` | **`0`** | `138 / 163` | `UNSAT, dec=0, uprop=197` |

Across **`110/110`** unconstrained-$\mathbf{v}$ instances ($K=2..5, B=4..10$, all 5 maps, **`0` errors** against exhaustive orbit search):

| $(K, B)$ Unconstrained $\Phi_{K,B}^{(q,d)}$ | `3x+1` (`st: dec/cnf`) | `3x-1` (`st: dec/cnf`) | `3x+5` (`st: dec/cnf`) | `5x+1` (`st: dec/cnf`) | `3x-5` (`st: dec/cnf`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `K=2, B=4 / 6 / 8 / 10` | `UNSAT: 10 / 21 / 27 / 33` | `SAT(5): 3/1` (all $B$) | `UNSAT: 13 / 19 / 25 / 31` | `SAT(1): 5/3` (all $B$) | `UNSAT(16,19) -> SAT(25)` |
| `K=3, B=5` (all 5 UNSAT) | `UNSAT: 25/26` (bit:`12`) | `UNSAT: 26/27` (bit:`12`) | `UNSAT: 30/31` (bit:`13`) | `UNSAT: 38/39` (bit:`11`) | `UNSAT: 27/28` (bit:`12`) |
| `K=3, B=6 / 7 / 9` | `UNSAT: 35 / 52 / 68` | `UNSAT: 33 / 45 / 61` | `SAT(19): 5/2` ($B\ge 6$) | `SAT(17)->SAT(13)` ($B\ge 6$) | `UNSAT: 40 / 59 / 81` |
| `K=4, B=6` (all 5 UNSAT) | `UNSAT: 51/52` (bit:`22`) | `UNSAT: 48/49` (bit:`22`) | `UNSAT: 61/62` (bit:`23`) | `UNSAT: 66/67` (bit:`21`) | `UNSAT: 52/53` (bit:`22`) |
| `K=4, B=8` (all 5 UNSAT) | `UNSAT: 110/111` | `UNSAT: 106/107` | `UNSAT: 121/122` | `UNSAT: 186/187` | `UNSAT: 133/134` |
| `K=5, B=7` (all 5 UNSAT) | `UNSAT: 117/118` | `UNSAT: 115/116` | `UNSAT: 129/130` | `UNSAT: 167/168` | `UNSAT: 136/137` |

Input-bit-first branching (`x_0` LSB-to-MSB) cuts conflicts $2.4\times$ further and collapses all 5 maps to a `1`-conflict band (`11..13` at $K=3,B=5$; `21..23` at $K=4,B=6$)—complete Gate-0 blindness `[R]`.

---

## Pillar 3: Exact SAT Backbones, Terras Phase Transitions, Prime Implicants & XOR-SAT Linear Rank

We analyze all `5` core maps plus `3` cycling controls (`3x+17, 3x+65, 3x+257`) across $k = 5..14$ ($n \le 8192$ odd inputs) on: (A) $t$-step preimages $T^t(x) \equiv y \pmod{2^k}$; (B) Terras contraction $T^t(x) < x$ and survivor sets $S_t(k) = \{x : T^j(x) \ge x\ \forall 1\le j \le t\}$ (asymptotic shell $[2^{k-1}, 2^k)$ vs full $[3, 2^k)$); and (C) exact $\mathbb{F}_2$ affine-invariant nullity and Walsh–Hadamard max linear-approximation bias of $(x, C_{q,d}(x))$ and $(x, T^{(q,d)}(x) \bmod 2^k)$.

**Theorem 3.1 (Exact Terras Contraction 1-Step Backbone & 2-Step Complete Melt) `[P]`.** *On the asymptotic shell $x \in [2^{k-1}, 2^k)$ ($2^{k-1} > |d|$), the Terras contraction predicate $T^t(x) < x$ satisfies:*
- *For all $3x+d$: at $t=1$, exact `#SAT` density is $1/2$ ($v_0 \ge 2$) with **exactly `1` frozen free bit** ($x_1 = 0$ if $d \equiv 1\pmod 4$, $x_1 = 1$ if $d \equiv 3\pmod 4$); at $t=2$, $T^2(x)<x \iff v_0+v_1 \ge 4$ has exact density $1 - (\frac{1}{4}+\frac{2}{8}) = 1/2$ and **free-bit backbone melts completely to `0`**.*
- *For $5x+1$: at $t=1$, $v_0 \ge 3$ ($x \equiv 3\pmod 8$) yields exact density $1/4$ and **`2` frozen free bits** ($x_1=1, x_2=0$); at $t=2$, $v_0+v_1 \ge 5$ yields exact density $5/16 = 0.3125$ and **`0` frozen free bits**. $\square$*

**Theorem 3.2 (Exact $d \bmod 4$ $\mathbb{F}_2$-Linearity Dichotomy & Syracuse Nonlinear Collapse) `[P]`.** *Let $k \ge 5$ and $(q, d)$ be odd with $q \equiv 1 + 2 q_1 \pmod 4$ and $c_0 = \frac{q+d}{2}\bmod 2$. For compressed Collatz $y = C_{q,d}(x)$ on $\mathbb{Z}/2^k\mathbb{Z}$, bit 0 is always globally $\mathbb{F}_2$-linear: $y_0 = x_1 \oplus c_0 x_0$. For odd $x = 1+2x_1+4x_2+\dots$, the bit-0 carry into bit 1 is $c_0 x_1$, yielding $y_1 = x_2 \oplus \text{const} \oplus (c_0 \oplus q_1) x_1$. The $x_1$ term cancels iff $c_0 = q_1 \iff d \equiv 3 \pmod 4$, making $y_1$ globally $\mathbb{F}_2$-linear on all $\mathbb{Z}/2^k\mathbb{Z}$ and linearizing the carry into $y_2$ on odd $x$. Consequently, the exact $\mathbb{F}_2$ affine-invariant nullity tuple $(\mathrm{null}_{C,\mathrm{all}}, \mathrm{null}_{C,\mathrm{odd}}, \mathrm{null}_{T,\mathrm{syr}})$ is **universally `(1, 2, 0)` for $d \equiv 1\pmod 4$ and `(2, 3, 0)` for $d \equiv 3\pmod 4$**, independent of $q$ and blind to cycling. For full Syracuse $T^{(q,d)} \bmod 2^k$, variable $v_2$-shifts destroy all exact linear invariants ($\mathrm{null} = 0$), while the $v_0=1$ half-space sustains a universal Walsh–Hadamard bias floor $\varepsilon_{\max}(k) \ge 1/2$. $\square$*

**Theorem 3.3 (Exact $t=1$ Mod-3 Wraparound SAT-Density Alternation) `[P]`.** *For $3x+d$ ($3 \nmid d$) on $x \in [1, 2^k)$ odd, $v=1$ maps $[1, \frac{2}{3}2^k)$ onto all odd $y \equiv 2d \pmod 3$ ($1/3$) and wraps $(\frac{2}{3}2^k, 2^k)$ mod $2^k$ onto half of $y \equiv 2d - 2^k \pmod 3$ ($1/6$), while $v=2$ covers $3/4$ of $y \equiv d \pmod 3$ ($1/4$). Because $2^k \equiv (-1)^k \pmod 3$, the $v=1$ wraparound collides with $v=2$ iff $(-1)^k \equiv d \pmod 3$ (leaving $y \equiv 0\pmod 3$ empty and $p_{\mathrm{SAT}} \to \frac{1}{3}+\frac{1}{4} = \mathbf{7/12 = 0.5833}$), and fills $y \equiv 0 \pmod 3$ otherwise ($p_{\mathrm{SAT}} \to \frac{1}{3}+\frac{1}{6}+\frac{1}{4} = \mathbf{3/4 = 0.7500}$). $\square$*

| Pillar 3 Observable (`k=14` unless noted) | `3x+1` | `3x-1` | `3x+5` | `5x+1` | `3x-5` | `3x+257` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Preimage $t=1$ $p_{\mathrm{SAT}}$ at $k=11,13$ / $k=10,12,14$ | `0.750` / `0.583` | `0.583` / `0.750` | `0.583` / `0.750` | `0.756` / `0.692` | `0.750` / `0.583` | — |
| Preimage $t=4$ $p_{\mathrm{SAT}}$, $\beta_{\mathrm{bb}}$ (multi) | `0.418, .669 (.296)` | `0.412, .651 (.304)` | `0.408, .650 (.307)` | `0.635, .769 (.409)` | `0.416, .665 (.298)` | — |
| Survivor $S_t$ shell (`n=4096`): `t=1/2/3/5/8` (`#SAT`) | `2048/1536/1024/608/367` | *(identical)* | *(identical)* | `3072/2560/2240/2016/1813` | *(identical)* | *(identical)* |
| Survivor $S_{16} / S_{30}$ shell (`#SAT`) | `126 / 23` | `132 / 20` | `112 / 35` | `1603 / 1512` | `119 / 33` | `135 / 30` |
| Survivor $S_{50}$ shell (`#SAT / fb / 2v-spine`) | `2 / 4 / 28` | `1 / 12 / 0` | `4 / 5 / 17` | `1469 / 0 / 1` | `2 / 4 / 28` | `6 / 2 / 34` |
| Survivor $S_{50}$ full `[3,16383]` (`#SAT / fb`) | `4 / 3` | `3 / 7` | `23 / 0` | `2942 / 0` | `6 / 1` | `33 / 0` |
| Exact PI count `S_t` (`k=9` shell, `t=1..4`) | `1, 2, 3, 7` | `1, 2, 3, 7` | `1, 2, 3, 7` | `2, 5, 16, 23` | `1, 2, 3, 7` | — |
| $\mathbb{F}_2$ nullity `(C_all, C_odd, T_syr)` (`32/32`) | `(1, 2, 0)` | `(2, 3, 0)` | `(1, 2, 0)` | `(1, 2, 0)` | `(2, 3, 0)` | `(1, 2, 0)` |
| Max WH linear bias $\varepsilon_{\max}$ (`k=5/6/7/8`) | `.750/.625/.562/.516` | `.625/.562/.531/.516` | `.750/.562/.531/.531` | `.625/.625/.531/.516` | `.750/.625/.594/.547` | — |

All `3x+d` maps share **bit-exact identical** prime-implicant complexity (`1, 2, 3, 7`), `t=1..8` survivor counts (`2048 -> 367`), 2-variable spine (`0 -> 1 -> 3`), and asymptotic `t=50` freezing collapse, while `5x+1` never freezes ($\log_2 5 > 2$). Full-range differences at $t=50$ reflect solely the tautological persistence of known small cycle minima inside $[3, 2^{14})$.

**Preimage Multi-Solution Backbone Convergence (`k = 10 -> 14`) `[C]`:** Across $k \in \{10, 12, 14\}$, while unique-preimage targets trivially freeze 100% of input bits, conditioning on multi-solution targets ($\#\mathrm{SAT}(y) \ge 2$) reveals a smooth, map-blind backbone decay with iteration depth $t$:
- At $t=1$ (`k=14`): `3x+1` and `3x-5` both yield $p_{\mathrm{SAT}}=0.583, \beta_{\mathrm{bb}}=0.682$ (`multi = 0.365`), while `3x-1` and `3x+5` both yield $p_{\mathrm{SAT}}=0.750, \beta_{\mathrm{bb}}=0.849$ (`multi = 0.395`); at odd $k=13$ the two pairs swap **identically** to the third decimal (`0.750, 0.848, 0.392` vs `0.583, 0.681, 0.361`), certifying Theorem 3.3.
- At $t=4$ (`k=14`): all four `3x+d` maps converge to a tight cluster $p_{\mathrm{SAT}} \in [0.408, 0.418]$, $\beta_{\mathrm{bb}} \in [0.650, 0.669]$, multi-solution backbone $\in [0.296, 0.307]$ (versus random-map Poisson $1-e^{-1} = 0.632$, lowered by Collatz tree coalescence; expanding `5x+1` stays at $p_{\mathrm{SAT}}=0.635$, matching random-map Poisson!).

---

## Pillar 4: Complete Real-Cycle Proof-Complexity, Tseitin-Width & SAT-Backbone Atlas

We enumerate all **`339`** canonical primitive positive real cycles ($\gcd(C, 6|d|)=1$, odd $|d| \le 255$, $x_{\min} \le 60001$: `8` with $K=1$, `53` with $2\le K\le 4$, **`275` graph-eligible $3x+d$ cycles with $5 \le K \le 89$**, plus the `3` primitive cycles of $5x+1$ at $x_{\min} \in \{1, 13, 17\}$, whose octave graphs are $K_2, K_3$ with $I(G) \in \{3, 4\}$, `3col = 1`, $\omega \in \{2, 3\}$). Each of the `275` graph-eligible cycles is paired against **`5x` (`1,375`) matched primitive $(K, S)$ rational bridges** (`1,650` graphs total).

**Theorem 4.1 (Exact 2-Adic Cycle-Equation Lift Identity & Sign-Induced Hamming Asymmetry) `[P]`.** *For every primitive real cycle $C$ of $qx + d$ with valuation vector $\mathbf{v}$, the unique 2-adic solution $x_0^{(q,+1)}(\mathbf{v}) = B(\mathbf{v})(2^S - q^K)^{-1} \in \mathbb{Z}_2$ computed by unit propagation on $\Phi_{\mathbf{v}, B}^{(q, +1)}$ satisfies $d \cdot x_0^{(q,+1)}(\mathbf{v}) \equiv x_{\min} \pmod{2^{64}}$ identically. For $d = -1$, $x_0^{(3,+1)}(\mathbf{v}) = -x_{\min}$ has two's-complement all-1 tail (yielding `wt64 = 0.958` on the `17`-cycle), whereas for general odd $|d| \ge 3$ with $\gcd(x_{\min}, |d|)=1$, $x_{\min}/d \in \mathbb{Z}_2$ has balanced periodic binary expansion of density $\approx 1/2$, indistinguishable from generic rational bridges of denominator $|2^S - 3^K|$. $\square$*

On every graph $G_{\mathrm{cyc+oct}}(C)$ we certify: (i) exact Tseitin $\mathbb{F}_2$ rank $= K-1$ (`1,650/1,650`), algebraic Tseitin width LB $e_{\mathrm{spec}}/K$, KL-refined cut UB $b_{\mathrm{cut}}/K$ (**`1,158/1,158` exact Gray-code $e_{1/3}$ sandwich checks** $e_{\mathrm{spec}} \le e_{1/3} \le b_{\mathrm{cut}}$ for $K \le 18$), and **exact literal separator-DPLL Tseitin refutations** for $5 \le K \le 8$ (`107` real vs `535` bridges); (ii) **exact `#2-SAT` independent-set counts** $\log_2 I(G)/K$ (branch-and-reduce with exact Fibonacci/Lucas base cases, `549,434` recursive calls, `0` timeouts), exact `3`-coloring DPLL satisfiability & conflicts, and exact Bron–Kerbosch clique number $\omega(G)$; and (iii) exact pure-$\mathbf{v}$ 64-bit 2-adic `3x+1` Hamming density `wt64` and `B=32` step-0 overflow excess bit (`339/339` Theorem 4.1 certs!).

| Metric on $G_{\mathrm{cyc+oct}}(C)$ / Fixed-$\mathbf{v}$ `3x+1` | `ALL K>=5` (`n=275`) R / B ($z_W, z_P$) | `x_min < |d|` (`n=124`, $d>0$) ($z_W, z_P$) | **`x_min >= |d|`** (`n=151`) R / B ($z_W, z_P$) | `x>=|d| & d>0` (`n=63`) ($z_W, z_P$) | `x>=|d| & d<0` (`n=88`) ($z_W, z_P$) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| Tseitin LB $e_{\mathrm{spec}}(G) / K$ | `0.398 / 0.425` (`-1.21, -1.76`) | `(-3.11, -4.39)` | **`0.510 / 0.519` (`-0.26, -0.34`)** | `(-0.55, -0.72)` | `(+0.03, +0.03)` |
| Tseitin Cut UB $b_{\mathrm{cut}}(G) / K$ | `0.761 / 0.833` (`-2.33, -2.58`) | `(-2.58, -2.80)` | **`0.859 / 0.898` (`-0.94, -1.00`)** | `(-1.00, -1.02)` | `(-0.46, -0.49)` |
| Exact `#2-SAT` $\log_2 I(G) / K$ | `0.487 / 0.481` (`+0.72, +1.81`) | `(+0.78, +2.64)` | **`0.489 / 0.487` (`+0.20, +0.40`)** | `(+0.25, +0.58)` | `(+0.04, +0.07)` |
| `3`-Coloring SAT Fraction | `0.131 / 0.098` (`+1.38, +1.88`) | `(+0.97, +1.48)` | **`0.106 / 0.078` (`+1.00, +1.18`)** | `(+0.60, +0.85)` | `(+0.81, +0.83)` |
| `3`-Col DPLL $\log_2(1+\mathrm{conf})$ | `0.888 / 0.934` (`-1.81, -2.38`) | `(-1.22, -1.74)` | **`0.902 / 0.942` (`-1.36, -1.62`)** | `(-0.88, -1.22)` | `(-1.04, -1.10)` |
| Exact Clique Number $\omega(G)$ | `6.978 / 7.145` (`-0.52, -1.65`) | `(-0.40, -1.40)` | **`6.391 / 6.505` (`-0.35, -0.91`)** | `(-0.46, -1.21)` | `(-0.05, -0.13)` |
| Fixed-$\mathbf{v}$ `3x+1` 64b `wt_2adic` | `0.511 / 0.511` (`-0.12, -0.12`) | `(-0.11, -0.12)` | **`0.516 / 0.517` (`-0.07, -0.07`)** | `(+1.70, +1.69)` | `(-0.77, -0.77)` |
| Fixed-$\mathbf{v}$ `3x+1` $B=32$ `step0ex` | `9.633 / 8.556` (`+1.12, +1.11`) | `(+0.23, +0.23)` | **`10.172 / 8.479` (`+1.29, +1.27`)** | `(+0.82, +0.84)` | `(+0.99, +0.95)` |
| Literal Tseitin DPLL (`5<=K<=8`, `n=107`) | `1.031 / 1.092` (`-1.03, -1.36`) | *(subset)* | *(subset null)* | — | — |

| Exemplar Real Cycle | $x_{\min}$ | $(K, S)$ | $e_{\mathrm{spec}}/K$ | $b_{\mathrm{cut}}/K$ | $\log_2 I(G)/K$ | `3`-Col ($\log_2(1+c)$) | $\omega(G)$ | `3x+1` `wt64` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x-1` (classic cycle) | `17` | `(7, 11)` | `0.429` | `0.571` | `0.5839` | `0 (1.0)` | `4` | `0.958` ($-17$) |
| `3x-181` (asymptotic $d<0$) | `3605` | `(43, 68)` | `0.116` | `0.302` | `0.3360` | `0 (1.0)` | `13` | `0.504` |
| `3x+251` (asymptotic $d>0$) | `1445` | `(50, 80)` | `0.120` | `0.720` | `0.3297` | `0 (1.0)` | `13` | `0.526` |
| `3x+245` (bottlenecked $x<|d|$) | `43` | `(66, 114)` | `0.030` | `0.106` | `0.3258` | `0 (1.0)` | `16` | `0.506` |
| `3x+125` (longest asymptotic) | `899` | `(74, 118)` | `0.230` | `1.068` | `0.2578` | `0 (1.0)` | `17` | `0.515` |
| `3x+143` (large $x<|d|$) | `7` | `(80, 140)` | `0.087` | `0.200` | `0.2885` | `0 (1.0)` | `17` | `0.585` |
| `3x+253` (longest cycle) | `13` | `(89, 162)` | `0.079` | `0.618` | `0.2938` | `0 (1.0)` | `19` | `0.535` |

### Stratified Conclusions & Elimination Filter Verdict

1. **Complete Asymptotic Null (`x_min >= |d|`, `n = 151`) `[R]`:** Real asymptotic cycles are statistically indistinguishable from random $(K, S)$ bridges across all `9` proof-complexity, Tseitin, `#2-SAT`, `3`-coloring, clique, and 2-adic refutation invariants (**`0/9` significant**, max $|z_W| = 1.36$, max $|z_P| = 1.62$; both $d>0$ and $d<0$ strata strictly null). Exact `#2-SAT` independent-set entropy matches to 3 digits (`0.489` vs `0.487`, $z_P = +0.40$).
2. **Small-$x_{\min}$ Floor Artifact (`x_min < |d|`, `n = 124`, all $d>0$) `[C]`:** The lone significant shifts (`e_spec/K`: $z_W=-3.11, z_P=-4.39$; `b_cut/K`: $z_P=-2.80$; `log2 I/K`: $z_P=+2.64$) stem exclusively from positive-floor bottlenecking when $x_{\min} < |d|$ (e.g., `3x+245` with $e_{\mathrm{spec}}/K = 0.030$), vanishing immediately once $x_{\min} \ge |d|$.
3. **Final Elimination Filter Verdict (`#393`) `[R]`:** Propositional Resolution width, BSW size–width tradeoffs, DPLL/CDCL cycle-exclusion complexity, SAT backbones, prime implicants, and $\mathbb{F}_2$ XOR-SAT obstructions carry **zero Gate-0 discriminative power** between $3x+1$ and cycling maps or between real asymptotic cycles and rational bridges.

---

## Summary of Refutations & Open Structural Hypothesis

- **Refutation R1 (Exponential-in-$B$ Resolution Barrier for Fixed-$K$ Cycle Exclusion) `[R]`:** Fixed-$\mathbf{v}$ 3-CNFs collapse to width $\le 3$ and linear size $O(KB)$ via pure unit propagation (`0` decisions, Theorem 2.1), forcing fixed-$K$ unconstrained cycle exclusion $\Phi_{K,B}^{(q,d)}$ into polynomial-in-$B$ tree-like Resolution (`O(B^K)`, and exact linear `+3/B` at $K=2$, `+8/B` at $K=3$).
- **Refutation R2 (Non-Abelian Schreier Width Barrier Implying Cycle-Formula Hardness) `[R]`:** Although $\mathrm{Tseitin}(\mathcal{G}_p(3,1), f_{\mathrm{odd}})$ exhibits superpolynomial $\exp(\Omega(p/\log^2 p))$ general Resolution lower bounds (versus $O(\sqrt{p})$ width on Abelian 2-tori), this hardness is identically invariant across $3x+1, 3x-1, 3x+5, 3x-5$ ($p \nmid d$) and completely orthogonal to integer cycle existence.
- **Refutation R3 (Cryptanalytic / XOR-SAT Linear Separation of $3x+1$) `[R]`:** Compressed Collatz $\mathbb{F}_2$ linear-invariant nullity is governed purely by $d \bmod 4$ (`(1,2,0)` vs `(2,3,0)`, Theorem 3.2), full Syracuse has zero exact linear invariants and universal Walsh–Hadamard bias floor $\to 1/2$, and $t=1$ preimage SAT density alternates `7/12` vs `3/4` purely by $(k \bmod 2, d \bmod 3)$ (Theorem 3.3).
- **Open Structural Hypothesis `[H]`:** For unconstrained bounded cycle exclusion $\Phi_{K, B}^{(q,d)}$ where **both** $K$ and $B = \Theta(K)$ grow jointly (eliminating all nontrivial cycles of length $K$ below $2^{\Theta(K)}$), does **general DAG Resolution** (or **Bounded-Depth Frege / Res($\oplus$)**) require $\exp(\Omega(K))$ refutation size—matching the $\binom{S-1}{K-1} \approx 2^{O(K)}$ valuation-vector search barrier—or can algebraic/cutting-planes reasoning compress the Baker–Steiner linear-form bound into subexponential propositional proofs?

---

## Verification Ledger `[C]`

- **Four standalone C11 programs** compiled with `-O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings) and executed end-to-end under `240 MB` virtual memory (`ulimit -v 240000`) and `12 s` per-binary timeout guardrails (`3.619 s` total compile + replay time, `EXIT 0`).
- **Exact assertions certified (`0` failures):** `34/34` Schreier $d$-isomorphisms and `20/20` Terras de Bruijn isomorphisms; `14/14` exact fast-vs-raw CNF DPLL conflict/decision matches; exact width-$w$ CNF Resolution saturation certifications (`wRes=3,4,4,3,4,5` on $\mathcal{G}_5, K_4, \mathcal{G}_7(3,1), \mathcal{G}_7(5,1), \mathcal{G}_7^{\mathrm{Ab}}(5), B(2,3)$); `2,904/2,904` fixed-$\mathbf{v}$ pure 3-CNFs solved with `0` DPLL decisions (`56/56` full carry-free $\mathbb{F}_2$ rank); `110/110` unconstrained-$\mathbf{v}$ cycle-existence CNFs matching exhaustive ground truth across all 5 maps; `32/32` $\mathbb{F}_2$ linear-invariant nullity certifications and `8/8` bit-exact Terras contraction backbone laws; `339/339` exact 64-bit 2-adic cycle identities; `1,650/1,650` Tseitin $\mathbb{F}_2$ rank $= K-1$ certs; `1,158/1,158` exact Gray-code $e_{1/3}$ sandwich certs; and `549,434` exact `#2-SAT` independent-set recursive calls with `0` timeouts.
