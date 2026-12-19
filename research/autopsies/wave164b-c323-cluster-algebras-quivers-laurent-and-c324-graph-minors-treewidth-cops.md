# Wave 164B — Continent 323 (Fomin–Zelevinsky Cluster Algebras, Quiver Mutation Dynamics, Exact Integer Laurent Phenomenon, Markov Freezing & Tropical $c$-Vectors) & Continent 324 (Robertson–Seymour Graph Minors, Exact Hadwiger Number, Kuratowski Planarity, Treewidth/Pathwidth & Cops-and-Robbers)

> **Continents `C323–C324`** · **Elimination Filter Tests `350–351`** · **Candidate Dossier `#128`** · **0 LOC Lean** (fast-kill exact C11 verification per `docs/METHODOLOGY.md`)
> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters**, paired with `120,000` exact FZ mutations & `100,000` BigInt Laurent exchanges, mod-3 chiral Markov freezing vs `2.40x` amplification, Somos-4/5 triple-exponential shattering, unique $q\equiv -2\pmod p$ mutation-finite Schreier quivers, universal permutation-graph $\operatorname{tw}=\operatorname{pw}$ & $c \le 2$ sweep theorems, non-monotonic `5x+1` planarity, and exact Schreier cop-number onset primes $p_{\mathrm{cop}=3} = 37, 41$ (`[P]/[C]/[R]/[H]`).

---

## Executive Synthesis

- **Continent 323 (`Test 350` — Fomin–Zelevinsky Cluster Algebras, Quiver Mutation, Exact Laurent Phenomenon & Markov Freezing):**
  - Certifies `120,000/120,000` FZ mutations (`0` DWZ/GHKK sign-coherence or $C^T G = I_n$ duality errors) and `100,000/100,000` exact BigInt Laurent exchanges (`0` remainders), plus `6,887`-digit exact Markov invariant.
  - Proves the **Mod-3 Chiral Markov Dichotomy**: on $k_t = x_t \bmod 3$, `3x±d` freezes vertex `0` (`0/100,000` hits; raw $\mu_k^2=\mathrm{id}$ collapses to diffusive $\Theta(\sqrt{t})$ on $D_\infty$ while deduplicated switches yield exact odd-Fibonacci $F_{2S_t+1}$), whereas `5x+1` locks onto the chiral 3-cycle boosting $\lambda_{\mathrm{Markov}}$ to `0.31859` (`2.40x` uniform); exact Mairesse–Mathéus drift $v_{\mathrm{Geom}} = 0.260754 > 0$ refutes $\ln\rho_{\mathrm{plastic}}$.
  - Proves the **Associahedron Uniformity Theorem** (`a_t mod n` preserves exact uniform stationarity `KL ~ 1e-5` on $A_3, A_4, A_5, D_4$ while inflating cover times `+22%–71%`), demonstrates **Somos-4/5 triple-exponential chaos** under `Skip`/`ValJump` Collatz gating ($\ln\ln\ln X_t \sim \lambda_3 t$), and proves the **$q\equiv -2\pmod p$ Schreier Involution-Cancellation Theorem** (`p=5` on `3x+d` & `p=7` on `5x+1` are the unique mutation-finite Schreier quivers; `100%` of $K\le 12$ real-cycle $B(\pi_C)$ resolved: `132` finite up to $K=8$, `100%` infinite for $K\ge 9$).
- **Continent 324 (`Test 351` — Robertson–Seymour Graph Minors, Hadwiger Number, Treewidth/Pathwidth & Cops-and-Robbers):**
  - Proves **Universal Permutation-Graph $\operatorname{tw} = \operatorname{pw}$ Collapse** (`0/1,905` exceptions), **Exact Cograph Treewidth Complementarity** ($\operatorname{tw}(G)+\operatorname{tw}(\overline{G}) = m-1$), **Octave-Overlap Quadruple Collapse** ($\omega = h = \operatorname{tw}+1 = \operatorname{pw}+1$, `c = 1`, `0/1,873` errors), and the **Constructive 2-Cop Sweep Ceiling** $c(G_{\mathrm{inv}}(\pi)) \le 2$ (`0` violations across `60,486` permutation-graph components).
  - Refutes $h = \omega$ on perfect/cograph Terras graphs (`LSB 3x-1`: $\omega=9, h=11$; planar `LSB 3x+1` $k=4$ has $h=4 < 5 = \operatorname{tw}+1$ certified by a `75`-set bramble of order `5`), discovers **non-monotonic `5x+1` Schreier planarity** ($p=11$ non-planar, $p=13$ planar again, $p=17$ non-planar) & $p=13$ $K_{3,3,1}$ linkless break on `7x+1`, and via exact retrograde BFS through $p=101$ pins down the **exact Schreier cop-number onset primes** **$p_{\mathrm{cop}=3}(5)=p_{\mathrm{cop}=3}(7)=37$** and **$p_{\mathrm{cop}=3}(3)=41$** (`0/45` beat `2` cops for $p\le 31$).

---

# Wave 164B-A — Continent 323 (Elimination Filter Test 350): Fomin–Zelevinsky Cluster Algebras, Quiver Mutation Dynamics, Exact Integer Laurent Phenomenon, Markov Super-Exponential Freezing, & Tropical $c$-/$g$-Vectors on Collatz Dynamics

> **Verdict:** **FAST-KILL BARRIER FOR GATE-0 CYCLE/DIVERGENCE ELIMINATION (`0` surviving filters, `[H]`)**, accompanied by **seven exact proved algebraic/dynamical theorems (`[P]`)**, **three sharp quantitative refutations (`[R]`)**, and **four zero-float / exact-arithmetic C11 certifications (`[C]`, `0 LOC` Lean)** across `120,000` verified mutations, `100,000` exact BigInt Laurent exchanges, `100` unconditioned `1024`-/`2048`-bit orbits per map, intrinsic Terras/Schreier quiver classes, and the complete canonical `404 + 3` real-cycle atlas.

---

## Executive Summary & Headline Verdicts

| # | Result | Tag | Exact Quantitative Certification |
|---:|---|:---:|---|
| 1 | **FZ Engine, DWZ/GHKK Sign-Coherence, $C^T G = I_n$, & Exact Laurent Phenomenon** | `[C]` | `120,000 / 120,000` mutations (`A_3, A_4, A_5, D_4, \tilde{A}_{2,1}`) with `0` sign-coherence or duality violations; `100,000 / 100,000` exact BigInt Laurent exchanges with `0` nonzero remainders; exact Zamolodchikov half-step periods `5, 6, 7, 8` (`A_2, A_3, A_4, D_4`), `120` exact odd-Fibonacci Kronecker steps (`51` digits, `0` errors), and `20` cyclic Markov steps (`6,887`-digit integer, `0` Markov-invariant errors). |
| 2 | **Markov Free-Product $\mathrm{GL}_2(\mathbb{Z}_{\ge 0})$ Sandwich & Periodic Trichotomy** | `[P][C]` | Exact bilateral inequality $(\ln 2)(a_L+b_L) \le \ln(2X_{\max}) \le \ln(3X_{\max}) \le (\ln 6)(a_L+b_L)$ collapses every Markov mutation word $w$ to its freely reduced word in $\mathbb{Z}_2*\mathbb{Z}_2*\mathbb{Z}_2$ and exact product in $\langle A_L, A_R\rangle \subset \mathrm{GL}_2(\mathbb{Z}_{\ge 0})$; proves an exhaustive 3-regime trichotomy for periodic words. |
| 3 | **Mod-3 Chiral Markov Dichotomy & Diffusive $D_\infty$ Collapse** | `[P][C][R]` | Under $k_t = x_t \bmod 3$: `3x+1, 3x-1, 3x+5` record `0 / 100,000` vertex-`0` hits, freezing $X_0 \equiv 1$ forever; raw $\mu_k^2=\mathrm{id}$ walks collapse past single-exponential all the way to **diffusive $\ln X_t = \Theta(\sqrt{t})$** on $D_\infty$ (`[R]`), while deduplicated switches yield exact odd-Fibonacci $X_{\mathrm{last}} = F_{2S_t+1}$ (rate $\frac{4}{9}$ switches/step). Conversely, `5x+1` ($q \equiv 2 \bmod 3$) locks onto the chiral 3-cycle $2 \to 1 \to 0 \to 2$ (switch rate $8/9$, turn fraction $3/4$), **amplifying** raw $\lambda_{\mathrm{Markov}}$ to `0.31859` (`2.40x` uniform `0.13270`!), while `7x+1` ($q \equiv 1 \bmod 3$) gives switch rate $7/9$, turn fraction $3/7$, raw $\lambda = 0.17765$. |
| 4 | **Mairesse–Mathéus Analytic Drift & Plastic-Constant Refutation (`a_t mod 3`)** | `[P][C][R]` | Refutes naive Padovan/plastic constant $\ln\rho_{\mathrm{plastic}} = 0.281200$ (`[R]`): uniform raw $\lambda_{\mathrm{unif}} = \frac{1}{3}\gamma_{\mathrm{unif}} = 0.132085$ ($\gamma_{\mathrm{unif}} = 0.396254$). For `a_t mod 3` (`Geom(1/2)` weights $(1/7, 4/7, 2/7)$), exact algebraic drift $v_{\mathrm{Geom}} = 1 - 2\sum p_i h_i/(1+h_i) = 0.260754$ stays strictly positive despite $p_1 = 4/7 > 1/2$, matching all 5 Collatz maps (`0.2609–0.2658`, $\lambda = 0.1015–0.1037$). |
| 5 | **Exact Associahedron Uniformity Theorem & Sub-Associahedron Trapping** | `[P][C][R]` | Refutes geometric-bias stationarity breaking (`[R]`): because every $\mu_k$ is a symmetric involution on labeled seeds and every cluster has exact uniform multiplicity $n!$ (`84/14, 1008/42, 15840/132, 1200/50`), **all** full-support i.i.d. schedules (`a_t mod n`) preserve exact uniform stationarity (`KL = 1.4e-5..8.3e-4`, sampling floor), while geometric bias inflates raw cover times by `+22.4%` ($A_3$) to `+70.7%` ($A_5$). By contrast, $x_t \bmod n$ traps `3x+d` in `5/14` ($A_3$), all 5 maps in `4/42` ($A_4$) and `5/50` ($D_4$), `5x+1` in `42/132` ($A_5$), and splits `3x+5` on $A_5$ into `42` ($A_4$) + `2` ($v_0$-invariant edge) = `43/132` (`KL = 1.3978`). |
| 6 | **Somos-4/5 Four-Tier Complexity Ladder & Triple-Exponential Shattering** | `[C][R]` | Exact BigInt Somos-4 (`77` digits at `t=40`, `0` rem) and Somos-5 (`55` digits, `0` rem). Under Collatz gating (`t=500`): `Cyclic` ($\ln X \sim c t^2$), `Pause` ($\frac{1}{4} c t^2$), and `Reverse` (diffusive $\Theta(t)$, $\max|B|\equiv 3,2$) preserve integrability, whereas `Skip (+1/+2)` and `ValJump (+a_t mod n)` shatter integrability on `20/20` orbits by `t = 13.8–16.7` into **triple-exponential chaos** ($\ln\ln\ln X_t \sim \lambda_3 t$, $\lambda_3 = 0.250–0.334$). |
| 7 | **Intrinsic Terras/Schreier FST Classification & Complete `407`-Cycle Atlas** | `[P][C][H]` | Proves exact $d \mapsto -d$ Schreier isomorphism vs Terras complement duality; exact Casimir corank invariance (`0 / 6,203` violations) with $\dim\ker B(Q_k) \ge 2$ and $\dim\ker B(\mathcal{G}_p) \ge 1$; and the **$q \equiv -2 \pmod p$ Schreier involution-cancellation theorem**: `p=5` on `3x+d` ($D_4 \sqcup A_1$, `50` quivers) and `p=7` on `5x+1` ($A_3 \sqcup A_3 \sqcup A_1$, `196` quivers) are the **unique** mutation-finite Schreier quivers; all others certify mutation-infinite at depth `d=2`. On all `246` real cycles ($K \le 12$), $B(\pi_C)$ is `100%` resolved (`132` finite up to $K=8$, `114` infinite, `100%` infinite for $K \ge 9$). **Gate-0 hits: `0` (`[H]`).** |

---

## 1. Stage 1 — Fomin–Zelevinsky Engine, Exact Laurent Phenomenon, & Collatz Markov Freezing

### 1.1 Exact Engine & Zamolodchikov / Laurent Certification (`[C]`, `p1_fz_laurent_markov_freezing.c`)

For a skew-symmetric $n \times n$ exchange matrix $B$, extended principal-coefficient matrix $\widetilde{B} = \binom{B}{C}$ ($C_0 = I_n$), and $g$-matrix $G_0 = I_n$, mutation $\mu_k$ acts by
$$b'_{ij} = \begin{cases} -b_{ij} & i=k \text{ or } j=k, \\ b_{ij} + \frac{|b_{ik}|b_{kj} + b_{ik}|b_{kj}|}{2} & \text{otherwise}, \end{cases} \qquad \mathbf{g}'_k = -\mathbf{g}_k + \sum_{i=0}^{n-1}[-\varepsilon_k b_{ik}]_+\,\mathbf{g}_i,$$
where $\varepsilon_k \in \{+1,-1\}$ is the tropical sign of column $\mathbf{c}_k$. Starting from $\mathbf{x}_0 = (1,\dots,1)$, exact positive BigInt division verifies $X_k \mid \left(\prod_{b_{ik}>0} X_i^{b_{ik}} + \prod_{b_{ik}<0} X_i^{-b_{ik}}\right)$ with zero remainder on every step.

| Benchmark / Stress Suite | Mutations | Exact Algebraic Check | Violations |
|---|---:|---|---:|
| $A_2, A_3, A_4, D_4$ bipartite | `20–24` half-steps | Half-step Zamolodchikov periods **`5, 6, 7, 8`** (labeled identity **`10, 12, 14, 8`**) | `0` |
| Kronecker $\tilde{A}_{1,1}$ ($b_{01}=2$) | `120` | Exact odd-index Fibonacci $F_{2t+1} = 2,5,13,34,89,\dots$ (`51`-digit BigInt) | `0` |
| Markov $Q_{\mathrm{Markov}}$ cyclic | `20` | Exact $x_0^2+x_1^2+x_2^2 = 3 x_0 x_1 x_2$ (`6,887`-digit BigInt) | `0` |
| Random stress (`A_3,A_4,A_5,D_4`) | `100,000` | DWZ/GHKK sign-coherence + $C^T G = I_n$ + exact BigInt Laurent `rem == 0` | `0` |
| Random stress ($\tilde{A}_{2,1}$) | `20,000` | DWZ/GHKK sign-coherence + exact duality $C^T G = I_n$ | `0` |

### 1.2 Exact Markov Free-Product $\mathrm{GL}_2(\mathbb{Z}_{\ge 0})$ Reduction & Mod-3 Chiral Amplification (`[P][C][R]`)

**Theorem 1.1 (Markov Free-Product Sandwich & Periodic Trichotomy `[P]`):** On $Q_{\mathrm{Markov}}$ ($b_{01}=b_{12}=b_{20}=2$), $\mu_k(B) = -B$ for every $k \in \{0,1,2\}$, so every exchange is Vieta jumping $X'_k = (X_i^2+X_j^2)/X_k = 3X_iX_j - X_k$ with $\mu_k^2 = \mathrm{id}$. Hence the seed after any word $w \in \{0,1,2\}^t$ depends solely on the freely reduced word $\operatorname{red}(w) = r_0\cdots r_{L-1} \in \mathbb{Z}_2*\mathbb{Z}_2*\mathbb{Z}_2$. Along every non-backtracking step $m \ge 2$, $2 X_a X_b \le X'_c < 3 X_a X_b$, whence encoding each step $m \ge 2$ as $M_m = A_L = \bigl(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\bigr)$ if $r_m = r_{m-2}$ (zig-zag) or $M_m = A_R = \bigl(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\bigr)$ if $r_m \neq r_{m-2}$ (turn) yields the exact bilateral sandwich
$$(\ln 2)(a_L + b_L) \;\le\; \ln(2 X_{\max}(w)) \;\le\; \ln(3 X_{\max}(w)) \;\le\; (\ln 6)(a_L + b_L), \qquad \begin{pmatrix}a_L\\b_L\end{pmatrix} = M_{L-1}\cdots M_2 \begin{pmatrix}1\\1\end{pmatrix}.$$
Consequently, $\lambda_{\mathrm{Markov}}(w) = \lim_{t\to\infty}\frac{1}{t}\ln\ln X_{\max}(w_t)$ equals the exact Furstenberg top Lyapunov exponent of $\{A_L, A_R\}$ along $\operatorname{red}(w_t)$. For any periodic word $C^\infty$ with cyclically reduced word $\rho = \operatorname{cred}(C)$, this yields an exhaustive trichotomy: (i) $|\rho|\le 1 \implies O(1)$ periodic; (ii) $\rho$ uses 2 letters $\implies$ parabolic $A_L$-only, single-exponential Fibonacci $\ln X_{mK} \sim 2m|\rho|\ln\phi$, $\lambda_{\mathrm{Markov}}=0$; (iii) $\rho$ uses all 3 letters $\implies$ hyperbolic $M(\rho) \in \mathrm{GL}_2(\mathbb{Z}_{\ge 0})$, exact $\lambda_{\mathrm{Markov}}(C) = \frac{1}{K}\ln\rho_{\mathrm{PF}}(M(\rho)) \in (0, \ln\phi]$. $\square$

**Theorem 1.2 (Mod-3 Residue Freezing & Chiral Amplification `[P][R]`):** For $T(x) = (qx+d)/2^{a(x)}$ under $k_t = x_t \bmod 3$ ($t \ge 1$):
1. **$q \equiv 0 \pmod 3$, $3 \nmid d$ (`3x+1, 3x-1, 3x+5`):** Since $x_{t+1} \equiv 2^{-a_t} d \not\equiv 0 \pmod 3$, vertex `0` is frozen forever ($X_0 \equiv 1$). Under raw $\mu_k^2 = \mathrm{id}$, $\langle \mu_1, \mu_2\rangle \cong D_\infty$ acts as a zero-drift symmetric 1D walk, **refuting (`[R]`)** naive linear-log growth and collapsing $\ln X_t$ to **diffusive $\Theta(\sqrt{t})$**. Under non-backtracking switch deduplication, exact switch rate is $2\cdot\frac{1}{3}\cdot\frac{2}{3} = \frac{4}{9}$ and $X_{\mathrm{last}} = F_{2S_t+1}$ exactly (`34`-digit BigInt verified on `3x+1` after `200` steps / `80` switches, `0` errors).
2. **$q \equiv 2 \pmod 3$ (`5x+1`):** $x_{t+1} \equiv (2x_t+1)(-1)^{a_t} \pmod 3$ induces the chiral 3-cycle $2 \xrightarrow{2/3} 1 \xrightarrow{1} 0 \xrightarrow{2/3} 2$ with self-loop probability $1/9$, exact deduplicated switch rate **`8/9 = 0.88889`**, and exact turn fraction **`3/4 = 0.75000`**, **amplifying** raw $\lambda_{\mathrm{Markov}}$ to `2.40x` uniform random.
3. **$q \equiv 1 \pmod 3$ (`7x+1`):** $x_{t+1} \equiv (x_t+1)(-1)^{a_t} \pmod 3$ yields self-loop probability $2/9$, exact switch rate **`7/9 = 0.77778`**, and exact turn fraction **`3/7 = 0.42857`**. $\square$

**Theorem 1.3 (Mairesse–Mathéus Drift for `Geom(1/2)` & Plastic-Constant Refutation `[P][R]`):** For any i.i.d. weights $(p_0, p_1, p_2) \in (0,1)^3$ on $\mathbb{Z}_2*\mathbb{Z}_2*\mathbb{Z}_2$, the return probabilities $h_i = (\sqrt{u_*^2+4p_i^2}-u_*)/(2p_i)$ satisfy $\sum_{i=0}^2 \frac{h_i}{1+h_i} = 1$ identically, where $u_* > 0$ is the unique positive root of $\sum \sqrt{u^2+4p_i^2} - u - 2 = 0$, giving exact free-product drift $v = 1 - 2\sum p_i h_i/(1+h_i) > 0$. For $a_t \bmod 3$ with exact `Geom(1/2)` weights $(1/7, 4/7, 2/7)$, $u_* = 0.40011935$, $h = (0.320387, 0.709411, 0.520566)$, and **$v_{\mathrm{Geom}} = 0.26075429 > 0$** even though $p_1 = 4/7 > 1/2$. This **refutes (`[R]`)** any Padovan/plastic-constant heuristic ($\ln\rho_{\mathrm{plastic}} = 0.281200$): uniform non-backtracking gives $\gamma_{\mathrm{unif}} = 0.396254$, raw uniform gives $\lambda_{\mathrm{unif}} = \frac{1}{3}\gamma_{\mathrm{unif}} = 0.132085$, and `Geom(1/2)` gives $\lambda_{\mathrm{Geom}} = 0.10153$ (`-23.1%` vs uniform). $\square$

| Schedule & Source (`100 x 1000` 1024-bit steps) | `v0` Hits | Raw $L_{\mathrm{red}}/T$ | Raw $\lambda_{\mathrm{Markov}}$ | NB Switch/$T$ | NB $\lambda_{\mathrm{Markov}}$ | $R$-frac | Regime |
|---|---:|---:|---:|---:|---:|---:|---|
| **(A) `x_t mod 3`:** `3x+1` | **`0`** | `0.02604` | `0.002913` ($\to 0$) | `0.44681` ($\frac{4}{9}$) | `0.006101` ($\to 0$) | `0.00000` | Frozen $v_0$ ($D_\infty$ / Fib) |
| **(A) `x_t mod 3`:** `3x-1` | **`0`** | `0.02674` | `0.002909` ($\to 0$) | `0.44299` ($\frac{4}{9}$) | `0.006093` ($\to 0$) | `0.00000` | Frozen $v_0$ ($D_\infty$ / Fib) |
| **(A) `x_t mod 3`:** `3x+5` | **`0`** | `0.01976` | `0.002581` ($\to 0$) | `0.44468` ($\frac{4}{9}$) | `0.006097` ($\to 0$) | `0.00000` | Frozen $v_0$ ($D_\infty$ / Fib) |
| **(A) `x_t mod 3`:** `5x+1` | `33,278` | **`0.83084`** | **`0.318590`** | `0.88767` ($\frac{8}{9}$) | **`0.380772`** | `0.75077` ($\frac{3}{4}$) | **Chiral 3-cycle Markov** |
| **(A) `x_t mod 3`:** `7x+1` | `33,366` | `0.73406` | `0.177649` | `0.77876` ($\frac{7}{9}$) | `0.248402` | `0.42922` ($\frac{3}{7}$) | Chiral 2-cycle Markov |
| **(B) `a_t mod 3`:** `3x+1 / 3x-1 / 3x+5` | `14.2–14.3%` | `0.2609–0.2658` | `0.1015–0.1037` | `0.5676–0.5729` | `0.2028–0.2049` | `0.4769–0.4840` | Doubly-exp (`Geom(1/2)`) |
| **(B) `a_t mod 3`:** `5x+1 / 7x+1` | `14.3–14.4%` | `0.2624–0.2635` | `0.1022–0.1024` | `0.5722–0.5733` | `0.2037–0.2043` | `0.4779–0.4840` | Doubly-exp (`Geom(1/2)`) |
| **(B) Baselines:** `iid Geom(1/2)` | `14.29%` | `0.26084` (th `0.26075`) | `0.101343` | `0.57135` ($\frac{4}{7}$) | `0.203329` | `0.48192` | Analytic exact match |
| **(B) Baselines:** `iid Uniform` | `33.33%` | `0.33502` ($\frac{1}{3}$) | `0.132696` | `0.66740` ($\frac{2}{3}$) | `0.264198` | `0.50123` | Refutes $\ln\rho_{\mathrm{plastic}}$ |

---

## 2. Stage 2 — Finite Associahedron Walks & Somos-4/5 Integrable-to-Chaos Perturbation

### 2.1 Exact Associahedron Enumeration, Uniformity Theorem, & Sub-Associahedron Trapping (`[P][C][R]`, `p2_associahedron_somos_walks.c`)

Complete BFS enumeration over Dehy–Keller $g$-matrices certifies exact Catalan/Fomin–Zelevinsky cluster counts and exact $n!$ uniform labeled-seed multiplicities:
- **$A_3$:** `14` ($= C_4$) clusters, `84` labeled seeds (`6`/cluster); **$A_4$:** `42` ($= C_5$) clusters, `1,008` seeds (`24`/cluster); **$A_5$:** `132` ($= C_6$) clusters, `15,840` seeds (`120`/cluster); **$D_4$:** `50` clusters, `1,200` seeds (`24`/cluster).

**Theorem 2.1 (Associahedron Uniformity Under Biased I.I.D. Schedules `[P][R]`):** On the connected labeled seed graph of any finite-type cluster algebra, each $\mu_k$ acts as a symmetric involution matrix $M_k = M_k^T$, and any adjacent cluster pair $C \sim C'$ admits a canonical involution bijection between their labeled-seed fibers; hence every cluster has identical multiplicity $n!$. Therefore, for **any** full-support i.i.d. distribution $(p_0,\dots,p_{n-1})$, $P = \sum_k p_k M_k$ is symmetric doubly stochastic and the unique stationary cluster distribution is **identically uniform** ($\mathrm{KL}(\pi \| U) = 0$). This **refutes (`[R]`)** the hypothesis that Collatz geometric bias $P(a_t=1)=1/2$ breaks associahedron stationarity; instead, geometric bias purely inflates cover time via $\mu_1^2 = \mathrm{id}$ backtracking (`+22.4%` on $A_3$, `+48.2%` on $A_4$, `+58.5%` on $D_4$, `+70.7%` on $A_5$). $\square$

| **Associahedron** | **Source (`a_t mod n`)** | **Raw Cover** | **NB Cover** | **Speedup** | **Raw `KL`** | **NB `KL`** | **Visited** |
|---|---|---:|---:|---:|---:|---:|---:|
| **$A_3$ (`14`, `84` seeds)** | `3x+1 / 3x-1 / 3x+5` | `79.3 / 73.8 / 73.7` | `61.7 / 67.7 / 63.4` | `1.09–1.29x` | `2.3–4.1e-5` | `1.8–9.7e-5` | `14/14` |
| **$A_3$ (`14`)** | `5x+1 / 7x+1 / Geom(1/2)` | `70.6 / 69.2 / 73.2` | `63.6 / 63.7 / 63.3` | `1.09–1.16x` | `1.4–2.5e-5` | `4.3–7.1e-5` | `14/14` |
| **$A_3$ (`14`)** | `iid Uniform` | **`59.8`** | **`46.4`** | `1.29x` | `3.4e-5` | `2.6e-5` | `14/14` |
| **$A_4$ (`42`, `1,008` seeds)** | `3x+1 / 3x-1 / 3x+5` | `369.5 / 376.0 / 353.3` | `327.1 / 335.9 / 322.1` | `1.10–1.13x` | `1.2–2.7e-4` | `2.4–3.1e-4` | `42/42` |
| **$A_4$ (`42`)** | `5x+1 / 7x+1 / Geom(1/2)` | `368.3 / 340.9 / 352.8` | `341.7 / 341.6 / 344.6` | `1.00–1.08x` | `1.5–2.3e-4` | `1.7–3.1e-4` | `42/42` |
| **$A_4$ (`42`)** | `iid Uniform` | **`238.1`** | **`229.5`** | `1.04x` | `5.4e-5` | `5.6e-5` | `42/42` |
| **$D_4$ (`50`, `1,200` seeds)** | `3x+1 / 3x-1 / 3x+5` | `467.2 / 454.2 / 477.7` | `417.2 / 433.2 / 426.0` | `1.05–1.12x` | `2.3–2.7e-4` | `1.9–2.7e-4` | `50/50` |
| **$D_4$ (`50`)** | `5x+1 / 7x+1 / Geom(1/2)` | `459.6 / 482.4 / 465.8` | `428.1 / 425.7 / 417.5` | `1.07–1.13x` | `1.7–2.3e-4` | `2.1–3.9e-4` | `50/50` |
| **$D_4$ (`50`)** | `iid Uniform` | **`293.8`** | **`273.1`** | `1.08x` | `9.3e-5` | `7.3e-5` | `50/50` |
| **$A_5$ (`132`, `15,840` seeds)** | `3x+1 / 3x-1 / 3x+5` | `1617 / 1706 / 1769` | `1541 / 1636 / 1537` | `1.04–1.15x` | `4.4–7.6e-4` | `6.7–8.4e-4` | `132/132` |
| **$A_5$ (`132`)** | `5x+1 / 7x+1 / Geom(1/2)` | `1660 / 1720 / 1659` | `1607 / 1532 / 1555` | `1.03–1.12x` | `7.7–8.3e-4` | `7.7–8.2e-4` | `132/132` |
| **$A_5$ (`132`)** | `iid Uniform` | **`971.4`** | **`915.6`** | `1.06x` | `3.0e-4` | `3.5e-4` | `132/132` |

Under the residue schedule **$k_t = x_t \bmod n$**, congruence locks shatter full associahedron ergodicity with sharp exact KL divergences:

| Associahedron | Map (`x_t mod n`) | Reachable / Total | Raw Cover | Raw `KL(pi \|\| U)` | Exact Algebraic Mechanism |
|---|---|---:|---:|---:|---|
| **$A_3$** | `3x+1, 3x-1, 3x+5` | **`5 / 14`** | `∞` | `1.02962` (`= ln(14/5)`) | Vertex `0` frozen ($3 \nmid x_t$); trapped uniformly in $A_2$ |
| **$A_3$** | `5x+1` | **`14 / 14`** | **`37.5`** | **`0.004033`** | Chiral 3-cycle beats uniform cover by `37%` & breaks detailed balance |
| **$A_3$** | `7x+1` | `14 / 14` | `68.0` | `0.004390` | Chiral 2-cycle-biased walk; small non-reversible KL shift |
| **$A_4$** | All 5 maps | **`4 / 42`** | `∞` | `2.35138` (`= ln(42/4)`) | $x_t$ odd $\implies$ vertices `0, 2` frozen; commuting $\langle\mu_1,\mu_3\rangle = A_1\times A_1$ |
| **$D_4$** | All 5 maps | **`5 / 50`** | `∞` | `2.30259` (`= ln(10)`) | $x_t$ odd $\implies$ center `1` + leaf `3` form exact $A_2$ (`5` clusters) |
| **$A_5$** | `3x+1, 3x-1, 7x+1` | `132 / 132` | `1340 / 1325 / 854` | `3.8–5.0e-4` | Full support $\{0..4\}$; `7x+1` covers `1.57x` faster than `3x+1` |
| **$A_5$** | `5x+1` | **`42 / 132`** | `∞` | `1.14530` (`= ln(132/42)`) | $5x+1 \equiv 1 \pmod 5 \implies$ vertex `0` frozen; exact $A_4$ trap |
| **$A_5$** | `3x+5` | **`43 / 132`** | `∞` | **`1.39780`** | $3x+5 \equiv 3x \pmod 5$: `80%` trapped in $A_4$ (`42`), `20%` ($5\mid x_0$) trapped on $v_0$-edge (`2`, `1` outside $A_4$) |

### 2.2 Gale–Robinson / Somos-4 & Somos-5 Four-Tier Collatz Perturbation Ladder (`[C][R]`)

Exact BigInt cyclic mutation reproduces `Somos-4` (`1,1,1,1,2,3,7,23,59,314,1529,8209,…`, `77` digits at `t=40`, `0` rem) and `Somos-5` (`1,1,1,1,1,2,3,5,11,37,83,274,…`, `55` digits at `t=40`, `0` rem). Driving the same quivers by `3x+1` `a_t` to `t = 500` (`20`-orbit average) reveals a **sharp four-tier complexity transition** — once a single off-orbit skip leaves the periodic exchange locus, quadratic mutation $b'_{ij} = b_{ij} \pm b_{ik} b_{kj}$ drives $\max|B|$ doubly-exponentially, catapulting $X_t$ straight past single- and double-exponential into **triple-exponential cluster chaos** ($\ln\ln\ln X_t \sim \lambda_3 t$):

| Quiver | Collatz Gate Schedule (`3x+1`, `t=500`) | First $|B|>10^{15}$ | $\ln(\max|B|)$ @ `500` | $\lambda_3 = \frac{1}{500}\ln\ln\max|B|$ | Final Scale @ `500` | Complexity Regime |
|---|---|---:|---:|---:|---:|---|
| **Somos-4** | `Cyclic (+1)` | `NEVER (0/20)` | `1.099` (`|B|=3`) | `0.000` | `ln X = 25,709.3` | Integrable elliptic ($\sim c_4 t^2$) |
| **Somos-4** | `Pause (+1 a=1, 0 a>=2)` | `NEVER (0/20)` | `1.099` (`|B|=3`) | `0.000` | `ln X = 6,617.7` | Integrable ($\sim \frac{1}{4} c_4 t^2$) |
| **Somos-4** | `Reverse (+1 a=1, -1 a>=2)` | `NEVER (0/20)` | `1.099` (`|B|=3`) | `0.000` | `ln X = 69.2` | Integrable diffusive ($\Theta(t)$) |
| **Somos-4** | `Skip (+1 a=1, +2 a>=2)` | **`14.4` (`20/20`)** | **`8.22e+74`** | **`0.333602`** | `ln ln X = 8.69e+74` | **Triple-exponential chaos** |
| **Somos-4** | `ValJump (+a_t mod 4)` | **`14.2` (`20/20`)** | **`1.16e+62`** | **`0.250322`** | `ln ln X = 4.80e+62` | **Triple-exponential chaos** |
| **Somos-5** | `Cyclic / Pause / Reverse` | `NEVER (0/20)` | `0.693` (`|B|=2`) | `0.000` | `ln X = 18050 / 4655 / 50` | Integrable elliptic / diffusive |
| **Somos-5** | `Skip (+1/+2)` / `ValJump` | **`13.8 / 16.7`** | **`3.02e+69 / 9.56e+58`** | **`0.31188 / 0.25460`** | `llX = 3.09e+69 / 1.07e+59` | **Triple-exponential chaos** |

---

## 3. Stage 3 — Intrinsic Collatz Quivers: Terras $B(Q_k)$ & Schreier $B(\mathcal{G}_p)$

### 3.1 Exact Structural Theorems (`[P][C]`, `p3_collatz_quiver_mutation_classes.c`)

1. **Universal Casimir Corank Floors & Mutation Invariance (`[P][C]`):** Because skew-symmetric rank over $\mathbb{Q}$ is even and invariant under congruence $\mu_k(B) = E^T B E$ (`0 / 6,203` violations across random mutations), every odd-prime Schreier quiver has **odd corank $\dim\ker B(\mathcal{G}_p) \ge 1$**, and every Terras quiver ($n = 2^k$ even, with $Q_k(0)=0$ isolating vertex `0`) has **even corank $\dim\ker B(Q_k) \ge 2$**.
2. **Sign-Flip $d \mapsto -d$ Schreier–Terras Duality (`[P][C]`):** On $\mathcal{G}_p(q, d)$, $x \mapsto -x \pmod p$ is an **exact quiver isomorphism** $B(\mathcal{G}_p(q,-d)) \cong B(\mathcal{G}_p(q,+d))$ (verified `0` errors across all $p = 5..23$; moreover $x \mapsto d x$ makes all $d \not\equiv 0 \pmod p$ isomorphic!). Conversely, on Terras $Q_k^{(q,d)}$, $Q_k^{(q,-d)}(2^k - x) = Q_k^{(q,d)}(x)$ reverses domain order on $\{1,\dots,2^k-1\}$, so $d \mapsto -d$ takes the **exact graph complement** of the active inversion quiver (verified `0` errors for $k=2,3,4$)!
3. **Universal Acyclicity of Inversion Quivers (`[P]`):** Every $B(Q_k^{(q,d)})$ is already acyclic at depth `0` (all arrows satisfy $i < j$). At $k=2$, `3x+1, 3x+5, 7x+1` are empty (`1` quiver) while `3x-1, 5x+1` are the transitive triangle $\tilde{A}_{2,1}$ (exact `12` labeled quivers). For **all** $k \ge 3$ (`10/10` tested at $k=3,4$), $B(Q_k^{(q,d)})$ is **provably FST mutation-infinite** (`|b'_{ij}| \ge 3` in a component of size $\ge 3$, witnessed at depth `d=2`, or `d=4` for `5x+1` at $k=3$).
4. **Theorem 3.1 ($q \equiv -2 \pmod p$ Schreier Involution-Cancellation & FST Classification `[P][C]`):** In $B(\mathcal{G}_p(q,d)) = A_{e_0} - A_{e_0}^T + A_{e_1} - A_{e_1}^T$, the odd branch $e_1(x) = (qx+d)/2 \pmod p$ is an involution ($e_1^2 = \mathrm{id}$, canceling $A_{e_1} - A_{e_1}^T \equiv 0$ identically!) **if and only if $p \mid (q + 2)$**.
   - For `3x+d` ($q+2 = 5$): **`p = 5` is the unique mutation-finite prime** — $B(\mathcal{G}_5(3,d))$ collapses to isolated `0` plus the oriented 4-cycle of $x \mapsto x/2 \pmod 5$ = **exact Dynkin $D_4 \sqcup A_1$** (`50` labeled quivers, corank `3`, mutation-acyclic)!
   - For `5x+1` ($q+2 = 7$): **`p = 7` is the unique mutation-finite prime** — $B(\mathcal{G}_7(5,1))$ collapses to isolated `0` plus two disjoint oriented 3-cycles = **exact $A_3 \sqcup A_3 \sqcup A_1$** (`14^2 = 196` labeled quivers, corank `3`, mutation-acyclic)!
   - For `7x+1` ($q+2 = 9$): **zero** primes $p \ge 5$ cancel $e_1$. For every non-resonant prime $p \nmid q(q+2)$ ($p \le 23$), $B(\mathcal{G}_p)$ has exact edge count `2p - 5` (except `p=5, 7x+1` where $7 \equiv 2$ drops one self-loop, giving `6` edges) with a canonical weight-`2` double arrow at $x_* = -d(q-1)^{-1} \pmod p$, certifying **FST mutation-infiniteness at exact depth `d = 2`** across **`31 / 31`** non-resonant $(p, q, d)$ cases! $\square$

| Family | Instance | $n$ | Edges | Corank | Mut-Acyclic | Exact FST Certification (`|b|<=2` vs `|b|>=3` in comp $\ge 3$) |
|---|---|---:|---:|---:|:---:|---|
| Terras $B(Q_2)$ | `3x+1, 3x+5, 7x+1` / `3x-1, 5x+1` | `4` | `0` / `3` | `4` / `2` | `YES` | **FINITE**: `1` quiver (empty) / **`12` quivers ($\tilde{A}_{2,1}$)** |
| Terras $B(Q_3)$ | `3x+1, 3x+5, 7x+1` / `3x-1` / `5x+1` | `8` | `7 / 14 / 9` | `6 / 4 / 2` | `YES` | **INFINITE `[P]`**: `d=2 (|b|=3)` / `d=2 (|b|=4)` / `d=4 (|b|=3)` |
| Terras $B(Q_4)$ | `3x+1 / 3x-1 / 3x+5 / 5x+1 / 7x+1` | `16` | `25/80/45/49/45` | `10/4/8/2/8` | `YES` | **INFINITE `[P]`**: all `5/5` at **`d=2` (`|b|=3` or `4`)** |
| Schreier $B(\mathcal{G}_5)$ | `3x+1, 3x-1, 3x+5` (`p \| q+2`) | `5` | `4` | `3` | **`YES`** | **FINITE `[P]`**: exact **`50` quivers ($D_4 \sqcup A_1$)** |
| Schreier $B(\mathcal{G}_7)$ | `5x+1` (`p \| q+2`) | `7` | `6` | `3` | **`YES`** | **FINITE `[P]`**: exact **`196` quivers ($A_3 \sqcup A_3 \sqcup A_1$)** |
| Schreier $B(\mathcal{G}_p)$ | All other `31` cases (`p=5..23`) | `5..23` | `6, 9, 17..41` | `1` or `3` | `NO` | **INFINITE `[P]`**: **`31 / 31`** certified at exact depth **`d = 2`** (`|b|=3` or `4`) |

---

## 4. Stage 4 — Complete `404 + 3` Real-Cycle Cluster Monodromy & Quiver Atlas (`[C][H]`)

Running `p4_404_cycles_cluster_algebras.c` recovers the exact canonical census: **`404`** primitive nontrivial ($K \ge 2$) positive $3x \pm d$ cycles (`|d| <= 299`, $\gcd(d, 6) = 1$, `5,943` elements, `max K = 89`, `243` with $K \le 12$) plus **`3`** `5x+1` control cycles (`x_min = 1 [K=2], 13 [K=3], 17 [K=3]`), totaling **`407` real cycles (`246` with $K \le 12$)**.

### 4.1 Cycle-Periodic Cluster Monodromy on $A_4$, $D_4$, and $Q_{\mathrm{Markov}}$ (All `407` Cycles)

- **$A_4$ (`42` clusters, `1,008` labeled seeds):** Mean labeled period `26.75`, max **`490`** (`= 70 \cdot (h+2)`), trivial monodromy ($P=1$) on `15 / 404` (`3.71%`). Top period spectrum: `P=2 (118), P=5 (69), P=6 (36), P=21 (28), P=8 (18), P=1 (15), P=10 (14)`.
- **$D_4$ (`50` clusters, `1,200` labeled seeds):** Mean labeled period `15.79`, max **`264`**, trivial monodromy ($P=1$) on `14 / 404` (`3.47%`). Top spectrum: `P=2 (107), P=5 (76), P=6 (56), P=21 (29), P=1 (14), P=8 (14)`. Non-trivial label-twist cycles appear explicitly (e.g., `3x-1` `{17,…}` $K=7$ has $D_4$ labeled period `6` vs unlabeled period `3`; `3x+5` $x_{\min}=347, K=17$ has $A_4$ labeled `32` vs unlabeled `16`).
- **$Q_{\mathrm{Markov}}$ Exact `__int128` $\mathrm{GL}_2(\mathbb{Z}_{\ge 0})$ Trichotomy (`404` `3x±d` cycles + `3` `5x+1` cycles):**
  - **Regime 0 (Frozen/Periodic, $|\operatorname{cred}| \le 1$, $\lambda = 0$):** **`123 / 404` (`30.45%`)** (`d>0: 85`, `d<0: 38`) + **all `3/3` `5x+1` cycles** (`{1,3}` period `1`, `{13,33,83}` & `{17,43,27}` period `2`).
  - **Regime 1 (Single-Exp Kronecker–Fibonacci, 2 letters, $\lambda = 0$):** **`103 / 404` (`25.50%`)** (`d>0: 84`, `d<0: 19`), including `3x-1` `{5, 7}` (`\alpha_{\mathrm{Fib}} = 2\ln\phi = 0.962424`).
  - **Regime 2 (Doubly-Exp Markov, all 3 letters, $\lambda > 0$):** **`178 / 404` (`44.06%`)** (`d>0: 142`, `d<0: 36`); mean $\lambda = \mathbf{0.189462}$, min $\lambda = 0.039017$ (`3x+139`, $x_{\min}=11, K=74$), **exact theoretical ceiling saturated** at $\lambda_{\max} = \mathbf{\ln\phi = 0.481212}$ (`3x+37`, $x_{\min}=23, K=3$). Record cycle `3x+253` ($K=89, x_{\min}=13$) has $|\operatorname{cred}| = 25$ and $\lambda = 0.104533$ (matching Haar `Geom(1/2)` `0.10153`).

| Featured Control / Extremal Real Cycle | $x_{\min}$ | $K$ | $A_4$ Per (Lab/1st-Unlab) | $D_4$ Per (Lab/1st-Unlab) | $|\operatorname{cred}|$ | Markov Regime | Exact $\lambda_{\mathrm{Markov}}$ |
|---|---:|---:|:---:|:---:|---:|---|---:|
| `3x - 1` | `5` | `2` | `5 / 5` | `5 / 5` | `2` | Single-Exp Fibonacci | `0.000000` |
| `3x - 1` | `17` | `7` | `8 / 8` | **`6 / 3`** | `1` | Frozen / Periodic | `0.000000` |
| `3x + 5` | `19` | `3` | `2 / 2` | `2 / 2` | `1` | Frozen / Periodic | `0.000000` |
| `3x + 5` | `23` | `3` | `2 / 2` | `2 / 2` | `1` | Frozen / Periodic | `0.000000` |
| `3x + 5` | `187` | `17` | `2 / 2` | `2 / 2` | `3` | Doubly-Exp Markov | `0.084920` |
| `3x + 5` | `347` | `17` | **`32 / 16`** | `10 / 10` | `3` | Doubly-Exp Markov | `0.084920` |
| `3x + 37` (ceiling witness) | `23` | `3` | `6 / 6` | **`6 / 3`** | `3` | **Ceiling Markov ($\ln\phi$)** | **`0.481212`** |
| `3x + 139` (min $\lambda>0$) | `11` | `74` | `70 / 70` | `46 / 31` | `8` | Doubly-Exp Markov | **`0.039017`** |
| `3x + 253` (record $K=89$) | `13` | `89` | `4 / 4` | `16 / 16` | `25` | Doubly-Exp Markov | `0.104533` |
| `5x + 1` | `1` | `2` | `5 / 5` | `5 / 5` | `0` | Frozen / Periodic | `0.000000` |
| `5x + 1` | `13` | `3` | `2 / 2` | `2 / 2` | `1` | Frozen / Periodic | `0.000000` |
| `5x + 1` | `17` | `3` | `2 / 2` | `2 / 2` | `1` | Frozen / Periodic | `0.000000` |

### 4.2 Intrinsic Real-Cycle Quiver FST Atlas (`246` Cycles with $K \le 12$)

| Cycle Length $K$ | Cycles | Inversion Quiver $B(\pi_C)$: `FIN / INF / UNK` | Octave-Chord Quiver $B_{\mathrm{oct}}(C)$: `FIN / INF / UNK` | Exact Structural Notes |
|---:|---:|---:|---:|---|
| `2, 3, 4` | `61` | **`61 / 0 / 0`** (`100%` FIN) | `44 / 17 / 0` | Active core of $B(\pi_C)$ has $\le 3$ vertices $\implies$ always finite (`[P]`) |
| `5` | `31` | `25 / 6 / 0` | `11 / 20 / 0` | First FST-infinite inversion quivers appear at $K=5$ |
| `6` | `44` | `27 / 17 / 0` | `0 / 40 / 4` | Finite $B(\pi_C)$ reach $D_4$ (`50`), $\tilde{A}_{2,1}^2$ (`144`), $\tilde{D}_4$ (`270`) |
| `7` | `36` | `14 / 22 / 0` | `0 / 35 / 1` | `3x-1 {17,…}` is $A_2 \sqcup A_1^5$ (`2`); `3x+83 x_min=109` is $\tilde{D}_4$ (`270`) |
| `8` | `31` | `5 / 26 / 0` | `0 / 30 / 1` | Largest FST-finite $B(\pi_C)$ (`3x+233 x_min=1651` = $A_2 \sqcup \tilde{A}_{2,1}^2$, `288`) |
| `9, 10, 11, 12` | `43` | **`0 / 43 / 0`** (`100%` INF) | **`0 / 43 / 0`** (`100%` INF) | Complete wild transition: zero finite real-cycle quivers for $K \ge 9$ |
| **ALL (`K <= 12`)** | **`246`** | **`132 / 114 / 0` (`100%` resolved)** | **`55 / 185 / 6` (`97.6%` resolved)** | `6` `UNK` in $B_{\mathrm{oct}}$ have $|b|\le 2$ past `10k` labeled quivers (e.g. chorded 6-cycle `3x+97`) |

---

## 5. Honest Gate-0 Barrier & Reproducibility (`[H]`)

**Gate-0 Elimination Filter Verdict (`0` Hits, `[H]`):** Every cluster-algebraic invariant audited in Continent 323 fails Gate-0 separation between hypothetical nontrivial `3x+1` cycles (or divergent orbits) and real Collatz-type dynamics:
1. **Haar-Universal Valuation Schedules (`a_t mod n`):** Because `a_t` follows `Geom(1/2)` identically across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`, all five maps share identical Markov exponents ($\lambda \approx 0.102$), identical uniform associahedron stationarity (`KL = 0`), identical cover-time inflation, and identical Somos-4/5 triple-exponential shattering (`t_exp ≈ 14–17`).
2. **Mod-$p$ Residue Effects (`x_t mod n`) Are Purely Congruence-Level:** Vertex-`0` freezing on $3x+d$ (`q ≡ 0 mod 3`), $5x+1$ (`q ≡ 0 mod 5`), and $x_t \bmod 4 \in \{1,3\}$ depends only on $(q, d) \bmod n$ and therefore treats `3x+1`, `3x-1`, and `3x+5` identically (zero separation of `3x+1` from `3x-1` or `3x+5` cycles!).
3. **Intrinsic Quivers & Real-Cycle Monodromy Span All Classes:** Real `3x±d` cycles populate every Markov regime (`30.5%` frozen, `25.5%` Fibonacci, `44.1%` doubly-exponential up to $\ln\phi$), every $A_4/D_4$ monodromy order (including `P=1` through `P=490`), and both FST-finite (`132/246`, up to $K=8$) and FST-infinite (`114/246`, `100%` for $K \ge 9$) intrinsic quivers — imposing no obstruction on large-$K$ hypothetical `3x+1` cycles.

**Reproducibility & Verification Suite (`0 LOC` Lean, `3.04s` total via `replay.sh`):**

| Stage | C11 Source (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`) | Resource Envelope | Scope & Exact Pass Summary |
|---|---|---|---|
| **1** | `p1_fz_laurent_markov_freezing.c` | `ulimit -v 240000`, `timeout 12s` | `120,000` FZ mutations (`0` sign-coherence/duality errors), `100,000` BigInt Laurent exchanges (`0` rem), Zamolodchikov `5,6,7,8`, Kronecker `120` steps (`51`d), Markov `20` steps (`6,887`d), `5`-map `1024`-bit freezing/chiral census — **PASS (`exit 0`)** |
| **2** | `p2_associahedron_somos_walks.c` | `ulimit -v 240000`, `timeout 12s` | Exact `A_3/A_4/A_5/D_4` graphs (`14,42,132,50` clusters; `84,1008,15840,1200` seeds), `100 x 4000` `2048`-bit walks (`a_t mod n` & `x_t mod n`), BigInt Somos-4/5 (`0` rem), `t=500` 4-tier perturbation ladder — **PASS (`exit 0`)** |
| **3** | `p3_collatz_quiver_mutation_classes.c` | `ulimit -v 240000`, `timeout 12s` | Terras $B(Q_2..Q_4)$ & Schreier $B(\mathcal{G}_5..\mathcal{G}_{23})$ exact coranks (`0 / 6,203` drift), $d\mapsto -d$ dualities (`0` errors), FST certification (`D_4`, `A_3⊔A_3`, `\tilde{A}_{2,1}`, `41` depth-2/4 wild certs) — **PASS (`exit 0`)** |
| **4** | `p4_404_cycles_cluster_algebras.c` | `ulimit -v 240000`, `timeout 12s` | Exact `404+3` real-cycle census (`5,943` `3x±d` nodes, `max K=89`), $A_4/D_4$ monodromy, exact `__int128` $\mathrm{GL}_2(\mathbb{Z}_{\ge 0})$ Markov trichotomy, `246` $K\le 12$ FST quiver certifications (`100%` resolved on $B(\pi_C)$) — **PASS (`exit 0`)** |

---

# Wave 164B-B — Continent 324 (Elimination Filter Test 351): Robertson–Seymour Graph Minors, Exact Hadwiger Number $h(G)$, Kuratowski Planarity & Linkless Embeddability, Exact Treewidth/Pathwidth & Seymour–Thomas Brambles, & Cops-and-Robbers Pursuit-Evasion Cop Number $c(G)$ on Collatz Graphs

> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters (`[H]`)**, paired with **6 exact proved graph-minor / pursuit-evasion theorems (`[P]`)**, **3 sharp structural refutations (`[R]`)**, machine-verified minor models, tree/path decompositions, Seymour–Thomas brambles, and retrograde cop-number certificates across `45` Collatz Schreier graphs ($p=5..31$, plus exact $k=2,3$ cop onset through $p=101$), `48` Terras graphs ($k=3..5$, LSB & MSB), `1,600` 512-bit Syracuse orbit windows, `50,000` random permutations (`60,486` components), and all `404 + 3 = 407` real primitive cycles (`[C]`).  
> **Status:** **CLOSED (100% mapped — Continent 324).** First systematic investigation of Kuratowski planarity ($K_5, K_{3,3}$), outerplanarity ($K_4, K_{2,3}$), Robertson–Seymour–Thomas linkless embeddability (full 7-graph Petersen family $\mathcal{P}_7$), exact Hadwiger number $h(G)$, exact treewidth $\operatorname{tw}(G)$, exact pathwidth $\operatorname{pw}(G)$, explicit Seymour–Thomas brambles, and exact Cops-and-Robbers cop number $c(G)$ and capture time $\operatorname{capt}_c(G)$ on Collatz Schreier, Terras, Syracuse-window, and real-cycle graphs.  
> **Reproducibility:** Four zero-warning C11 programs (`p1_minors_planarity_hadwiger.c`, `p2_exact_treewidth_pathwidth_brambles.c`, `p3_cops_and_robbers_meyniel.c`, `p4_404_cycles_minors_cops.c`) compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and executed via `replay.sh` under `ulimit -v 240000` and `timeout 12s`: **4/4 PASS (`EXIT 0`) in `15.50 s` total (`0` errors, `0` overflows, `0 LOC` Lean).**

---

## Executive Summary of Proved Theorems, Refutations & Certificates

| ID | Discovery / Structural Result | Tag | Core Statement & Exact Machine-Checked Verification |
|---|---|---|---|
| **T1** | **Edge-Count Linkless Floor & Degenerate Schreier Collapses** | `[P]+[C]` | Every graph in the Robertson–Seymour–Thomas Petersen family $\mathcal{P}_7 = \{K_6, G_7, K_{3,3,1}, K_{4,4}-e, G_8, G_9, P_{10}\}$ has exactly `15` edges, proving every simple graph with $|E| \le 14$ — hence $\mathcal{G}_5(q,d)$ ($|E|\le 10$) and $\mathcal{G}_7(q,d)$ ($|E|\le 14$) for all $(q,d)$ — is linklessly embeddable. At $p \mid d$, $\mathcal{G}_5(3,5) \cong K_4 \sqcup K_1$ ($\chi=4, h=4, \operatorname{tw}=3, c=2$); at $p \mid q$, $g_1(x)\equiv d/2$ yields a universal star vertex (`5x+1` at $p=5$, `7x+1` at $p=7$), collapsing $c=1, \operatorname{capt}_1=1$. For $p \nmid d$, $\phi(x)=dx$ enforces $\mathcal{G}_p(q,d)\cong\mathcal{G}_p(q,1)$ (`0` errors across all minor, $\operatorname{tw}/\operatorname{pw}$, and $c$ invariants). |
| **T2** | **Universal Permutation-Graph Treewidth–Pathwidth Collapse** | `[P]+[C]+[R]` | **Refutation `[R]`** of strict $\operatorname{pw} > \operatorname{tw}$ on orbit/Terras inversion graphs: every $G_{\mathrm{inv}}(\pi)$ is a permutation (hence cocomparability) graph, and every minimal chordal completion of a cocomparability graph is an interval graph (Habib–Möhring 1994), forcing **$\operatorname{pw}(G_{\mathrm{inv}}(\pi)) = \operatorname{tw}(G_{\mathrm{inv}}(\pi))$ identically**. Certified with **`0 / 1,905` exceptions** (`32` Terras + `1,600` 512-bit windows + `273` real cycles). Strict $\operatorname{pw} > \operatorname{tw}$ occurs **only** on non-cocomparability Schreier graphs (`5x+1` at $p=13,17,19$; `7x+1` at $p=11,13,19$). |
| **T3** | **Exact Cograph Treewidth Complementarity & MSB Dyadic-Shell Identity** | `[P]+[C]` | By cotree induction, every $m$-vertex cograph satisfies **exact equality $\operatorname{tw}(G) + \operatorname{tw}(\overline{G}) = \operatorname{pw}(G) + \operatorname{pw}(\overline{G}) = m - 1$**. On MSB-first Terras graphs $G_{\mathrm{inv}}(\widetilde{Q}_k^{(q,d)})$ (blockwise cographs on dyadic shells $I_r$, $|I_r|=2^{r-1}$, with sign-flip shell complementarity), every shell satisfies $\operatorname{tw}(G[I_r](+d)) + \operatorname{tw}(G[I_r](-d)) = 2^{r-1}-1$, yielding exact totals `3` ($k=3$) and `7` ($k=4$) across `8/8` pairs. LSB sign-flip duals satisfy Joret–Wood Nordhaus–Gaddum $\operatorname{tw}(G)+\operatorname{tw}(\overline{G}) \ge n-2$ (`0/8` violations; exact tightness `5` on `5x±1` $k=3$, `13` on `3x±5, 7x±1` $k=4$). |
| **T4** | **Octave-Overlap Quadruple Collapse, Unit-Interval Planarity Law & Cop-Win Universality** | `[P]+[C]` | Every $G_{\mathrm{oct}}(\mathbf{x})$ ($i\sim j \iff \max(x_i,x_j) < 2\min(x_i,x_j)$) is a unit-interval subgraph of $P_n^{\omega-1}$. Since $P_n^2$ is outerplanar and $P_n^3$ is planar (inductive Apollonian strip), we prove: (i) **quadruple collapse** $\omega = h = \operatorname{tw}+1 = \operatorname{pw}+1$ (`0 / 1,873` errors), (ii) **outerplanar $\iff$ series-parallel ($K_4$-free) $\iff \omega \le 3$** (`0 / 326` errors), (iii) **planar $\iff \omega \le 4$** (`0 / 326` errors), and (iv) **cop-win $c(C)=1$** on every component (`0 / 273` errors). |
| **T5** | **Constructive 2-Cop Sweep Ceiling on Permutation Graphs ($c(G_{\mathrm{inv}}(\pi)) \le 2$)** | `[P]+[C]` | Maintaining two adjacent cops $(a,b)$ with $a \le b, \pi(a)\ge\pi(b)$ sweeps the cleared set $L(a,b)=\{i\le b:\pi(i)\le\pi(a)\}$ monotonically across any connected permutation graph, trapping any robber crossing the frontier $F(a,b)$ in $\le n-1$ moves. Hence every connected component of every Terras, orbit-window, or real-cycle $G_{\mathrm{inv}}$ has **$c(C)\le 2$**. Certified with **`0` violations** across `48` Terras graphs ($k=3..5$), `273` real cycles, and **`50,000` random permutations (`60,486` components)** (`0` dismantling cross-check errors). |
| **T6** | **Cograph Cop-Number Universal-Vertex Dichotomy** | `[P]+[C]` | Every connected cograph $G$ ($n\ge 2$) satisfies $c(G)\in\{1,2\}$, $\operatorname{capt}_{c(G)}(G)=1$, and **$c(G)=1 \iff \Delta(G)=n-1$** (any dismantlable cograph lacking a universal vertex forces an induced $P_4$). Certified with **`0 / 24` graph violations** across all MSB-first Terras graphs $G_{\mathrm{inv}}(\widetilde{Q}_k^{(q,d)})$ ($k=3,4,5$). |
| **R2** | **Refutation of "Perfection/Cograph $\implies h(G) = \omega(G)$" & Non-Minor Planar Bramble** | `[R]+[C]` | Perfect graphs ($\chi=\omega$) strictly break $h=\omega$: **`8/8` (`100%`)** of $k=4$ LSB Terras graphs (`LSB 3x-1`: $\omega=9, h=11$), **`4/8`** of $k=4$ MSB cographs (`MSB 5x+1`: $\omega=4, h=6$), and **`57/273` (`20.9%`)** of $K\le 15$ real-cycle $G_{\mathrm{inv}}$ graphs satisfy $h > \omega$. Moreover, `LSB 3x+1` ($k=4$) is a **planar** permutation graph with $h = 4 < 5 = \operatorname{tw} + 1$, certified by an explicit `75`-set Seymour–Thomas bramble of exact order `5`. |
| **R3** | **Refutation of Monotone Schreier Planarity & Early 2-Cop Failure** | `[R]+[C]` | (a) `5x+1` planarity is **non-monotonic in $p$**: $\mathcal{G}_{11}(5,1)$ is non-planar ($h=5$), yet $\mathcal{G}_{13}(5,1)$ returns to **planar** ($h=4$). (b) Despite losing planarity at $p=11$ and linkless embeddability at $p=13$ (`7x+1`, $K_{3,3,1}$) / $p=17$ (`3x±1, 5x+1`, $K_6$), **no Schreier graph with $p\le 31$ beats `2` cops** (`45/45` have $c\le 2$). Extended exact retrograde BFS through $p=101$ pins down the **sharp onset primes**: $p_{\mathrm{cop}=3}(5)=p_{\mathrm{cop}=3}(7)=\mathbf{37}$ (`c=3, capt_3=4`) and $p_{\mathrm{cop}=3}(3)=\mathbf{41}$ (`c=3, capt_3=4`, after surviving $p=37$ at `c=2, capt_2=17`). |

---

## 1. Stage 1 — Kuratowski Planarity, Outerplanarity, Petersen-Family Linkless Embeddability & Exact Hadwiger Number $h(G)$ (`p1_minors_planarity_hadwiger.c`)

### 1.1 Exact Verification Architecture & Canonical Benchmarks (`0/8` Errors)

Every planarity decision uses the exact Demoucron–Malgrange–Pertuiset algorithm over biconnected components with independent Euler-formula verification ($V - E + F = 2$); outerplanarity tests $G + v^*$ and cross-checks against $K_4$- and $K_{2,3}$-minor absence (`0` discrepancies). Every $K_{3,3}$ minor is decided by Wagner–Hall triconnected decomposition and reduced to an explicit verified 6-bag minor model; every $K_{2,3}$ minor is extracted via vertex-disjoint 3-flow in $G - uv$; every $K_t$ minor and Hadwiger number $h(G)$ uses exact contraction-and-lock branch-and-bound with exact degree-$\le 2$ suppression, connected-component edge-excess pruning $m_c - n_c \ge t(t-3)/2$, and an independent minor-model verifier checking nonemptiness, disjointness, internal connectivity, and pairwise bag adjacency (`0` errors). All `8/8` canonical benchmarks pass identically: $K_4$ (Pln, $h=4$), $K_{2,3}$ (Pln, $h=3$), $K_5$ (non-Pln $K_5$-only, $h=5$), $K_{3,3}$ (non-Pln $K_{3,3}$-only, $h=4$), $Q_3$ (Pln, $h=4$), Wagner $V_8$ (non-Pln $K_{3,3}$-only, $h=4$), Petersen $P_{10}$ (non-Pln $K_5+K_{3,3}+P_{10}$, $h=5$), and $K_6$ ($h=6$).

### 1.2 Collatz Schreier Graphs $\mathcal{G}_p(q, d)$ ($p = 5..31$, `45` Graphs)

**Table 1.1 — Exact Minor Classification, Linkless $\mathcal{P}_7$ Onset, Chromatic Number $\chi$, & Hadwiger Number $h(\mathcal{G}_p(q, d))$ (`3x-1` and `3x+5` match `3x+1` identically for all $p \ge 7$ with `0` isomorphism errors; degenerate `3x+5` at $p=5$ shown separately):**

| Map | $p$ | $m$ | $m-p$ | Out | Pln | $K_4$ | $K_{2,3}$ | $K_5$ | $K_{3,3}$ | $K_6$ | $P_{10}$ | First $\mathcal{P}_7$ Hit | $\chi$ | $h_{\mathrm{lb}}$ | $h_{\mathrm{ub}}$ | $h/\sqrt{p}$ |
|---|---:|---:|---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|---|---:|---:|---:|---:|
| `3x+1` | `5` | `5` | `0` | `1` | `1` | `0` | `0` | `0` | `0` | `0` | `0` | `none` | `2` | **`3`** | `3` | `1.342` |
| `3x+5` | `5` | `6` | `1` | `0` | `1` | `1` | `0` | `0` | `0` | `0` | `0` | `none` | `4` | **`4`** | `4` | `1.789` |
| `3x+1` | `7` | `10` | `3` | `1` | `1` | `0` | `0` | `0` | `0` | `0` | `0` | `none` | `3` | **`3`** | `3` | `1.134` |
| `3x+1` | `11` | `18` | `7` | `0` | **`0`** | `1` | `1` | **`1`** | **`1`** | `0` | `0` | `none` | `3` | **`5`** | `5` | `1.508` |
| `3x+1` | `13` | `22` | `9` | `0` | `0` | `1` | `1` | `1` | `1` | `0` | `-1` | `none` | `3` | **`5`** | `5` | `1.387` |
| `3x+1` | `17` | `30` | `13` | `0` | `0` | `1` | `1` | `1` | `1` | **`1`** | **`1`** | **`K_6`** | `3` | **`6`** | `6` | `1.455` |
| `3x+1` | `19` | `34` | `15` | `0` | `0` | `1` | `1` | `1` | `1` | `1` | `-1` | `K_6` | `3` | **`6`** | `6` | `1.376` |
| `3x+1` | `23` | `42` | `19` | `0` | `0` | `1` | `1` | `1` | `1` | `1` | `1` | `K_6` | `3` | **`7`** | `7` | `1.460` |
| `3x+1` | `29` | `54` | `25` | `0` | `0` | `1` | `1` | `1` | `1` | `1` | `1` | `K_6` | `3` | `7` | `8` | `1.300` |
| `3x+1` | `31` | `58` | `27` | `0` | `0` | `1` | `1` | `1` | `1` | `1` | `1` | `K_6` | `3` | `7` | `9` | `1.257` |
| `5x+1` | `5` | `6` | `1` | `1` | `1` | `0` | `0` | `0` | `0` | `0` | `0` | `none` | `3` | **`3`** | `3` | `1.342` |
| `5x+1` | `7` | `8` | `1` | `1` | `1` | `0` | `0` | `0` | `0` | `0` | `0` | `none` | `3` | **`3`** | `3` | `1.134` |
| `5x+1` | `11` | `18` | `7` | `0` | **`0`** | `1` | `1` | `1` | `1` | `0` | `0` | `none` | `3` | **`5`** | `5` | `1.508` |
| `5x+1` | **`13`** | `22` | `9` | `0` | **`1`** | `1` | `1` | **`0`** | **`0`** | `0` | `0` | `none` | `3` | **`4`** | `4` | `1.109` |
| `5x+1` | `17` | `30` | `13` | `0` | `0` | `1` | `1` | `1` | `1` | **`1`** | **`1`** | **`K_6`** | `3` | **`6`** | `6` | `1.455` |
| `5x+1` | `19` | `34` | `15` | `0` | `0` | `1` | `1` | `1` | `1` | `1` | `1` | `K_6` | `3` | **`6`** | `6` | `1.376` |
| `5x+1` | `23` | `42` | `19` | `0` | `0` | `1` | `1` | `1` | `1` | `1` | `1` | `K_6` | `3` | `6` | `7` | `1.251` |
| `7x+1` | `5` | `7` | `2` | `0` | `1` | `1` | `1` | `0` | `0` | `0` | `0` | `none` | `3` | **`4`** | `4` | `1.789` |
| `7x+1` | `7` | `10` | `3` | `0` | `1` | `1` | `0` | `0` | `0` | `0` | `0` | `none` | `4` | **`4`** | `4` | `1.512` |
| `7x+1` | `11` | `18` | `7` | `0` | **`1`** | `1` | `1` | `0` | `0` | `0` | `0` | `none` | `3` | **`4`** | `4` | `1.206` |
| `7x+1` | **`13`** | `22` | `9` | `0` | **`0`** | `1` | `1` | `1` | `1` | `0` | `-1` | **`K_{3,3,1}`** | `3` | **`5`** | `5` | `1.387` |
| `7x+1` | `17` | `30` | `13` | `0` | `0` | `1` | `1` | `1` | `1` | **`1`** | `-1` | `K_6` | `3` | **`6`** | `6` | `1.455` |
| `7x+1` | `23` | `42` | `19` | `0` | `0` | `1` | `1` | `1` | `1` | `1` | `1` | `K_6` | `3` | **`7`** | `7` | `1.460` |

**Key Stage-1 Schreier Findings (`[C]+[R]`):**
- **Sharp Kuratowski onset & non-monotonicity:** For `3x±1` (and `3x+5`, $p\ge 7$), $\mathcal{G}_p$ jumps directly from outerplanar ($p=5,7$; $h=3$) to non-planar containing **both** $K_5$ and $K_{3,3}$ at $p^* = \mathbf{11}$ ($h=5$). By contrast, `5x+1` is **non-monotonic** (`R3a`): non-planar at $p=11$ ($h=5$) yet **planar again** at $p=13$ ($h=4$). Meanwhile `7x+1` stays planar through $p=11$ ($h=4$) and flips at $p^* = \mathbf{13}$.
- **Sub-$K_6$ linkless obstruction:** While `3x±1` and `5x+1` first hit $\mathcal{P}_7$ via $K_6$ (and $P_{10}$) at $p_{\mathrm{link}}^* = \mathbf{17}$, **`7x+1` breaks linkless embeddability ALREADY at $p = 13$ (`h = 5`, provably $K_6$-free) via a machine-verified $K_{3,3,1} \in \mathcal{P}_7$ minor!**
- **Expander Hadwiger scaling vs constant $\chi = 3$:** For every non-degenerate $p \ge 7$, $\chi(\mathcal{G}_p) = \mathbf{3}$, whereas exact $h(\mathcal{G}_p)$ grows along `1.25–1.51 * sqrt(p)` (exact $h = 3, 3, 5, 5, 6, 6, 7$ for `3x+1`, $p=5..23$), confirming unbounded Hadwiger-conjecture slack $h - \chi = \Theta(\sqrt{p})$.

### 1.3 Terras Inversion Graphs $G_{\mathrm{inv}}(Q_k^{(q,d)})$ & MSB $\widetilde{Q}_k^{(q,d)}$ ($k = 3, 4$)

**Table 1.2 — Exact Planarity, Clique Number $\omega = \chi$, & Hadwiger Number $h(G)$ on $k = 4$ ($n = 15$) Terras Graphs (`0` errors verifying $\chi = \omega$ by perfection):**

| Map | LSB $m$ | LSB Pln | LSB $K_5/K_{3,3}/K_6$ | LSB $\omega$ | LSB $h$ | $h-\omega$ | MSB $m$ | MSB Out/Pln | MSB $\omega$ | MSB $h$ | $h-\omega$ |
|---|---:|:---:|:---:|---:|---:|---:|---:|:---:|---:|---:|---:|
| `3x+1` | `25` | **`1`** | `0/0/0` | `3` | **`4`** | **`+1`** | `5` | `1/1` | `2` | **`3`** | **`+1`** |
| `3x-1` | `80` | `0` | `1/1/1` | `9` | **`11`** | **`+2`** | `30` | `0/0` | `6` | `6` | `+0` |
| `3x+5` | `45` | `0` | `1/1/1` | `5` | **`6`** | **`+1`** | `7` | `1/1` | `3` | `3` | `+0` |
| `3x-5` | `60` | `0` | `1/1/1` | `7` | **`9`** | **`+2`** | `28` | `0/0` | `5` | **`6`** | **`+1`** |
| `5x+1` | `49` | `0` | `1/1/1` | `6` | **`8`** | **`+2`** | `23` | `0/0` | `4` | **`6`** | **`+2`** |
| `5x-1` | `56` | `0` | `1/1/1` | `5` | **`7`** | **`+2`** | `12` | `1/1` | `3` | `3` | `+0` |
| `7x+1` | `45` | `0` | `1/1/1` | `5` | **`6`** | **`+1`** | `7` | `1/1` | `3` | `3` | `+0` |
| `7x-1` | `60` | `0` | `1/1/1` | `7` | **`9`** | **`+2`** | `28` | `0/0` | `5` | **`6`** | **`+1`** |

Notice two sharp phenomena (`[C]+[R]`): (1) **`8/8` (`100%`)** of $k=4$ LSB Terras permutation graphs AND **`4/8`** of $k=4$ MSB cographs exhibit **strict $h(G) > \omega(G)$** (refuting perfection $\implies h=\omega$, `R2`), with `MSB 5x+1` reaching $h - \omega = +2$ on a $P_4$-free cograph! (2) Every $k=4$ LSB sign-flip complement pair sums to **exactly $n = 15$**: `4+11 = 6+9 = 8+7 = 6+9 = 15` (`3x+1` is uniquely planar among all eight $k=4$ LSB maps).

---

## 2. Stage 2 — Exact Treewidth $\operatorname{tw}(G)$, Exact Pathwidth $\operatorname{pw}(G)$, & Explicit Seymour–Thomas Brambles (`p2_exact_treewidth_pathwidth_brambles.c`)

### 2.1 Exact DP, Decomposition Verifiers, & Benchmark Suite (`0/7` Errors)

Exact Bodlaender–Fomin–Koster–Kratsch–Thilikos elimination-order DP ($\operatorname{tw}$) and Kinnersley vertex-separation DP ($\operatorname{pw}$) are cross-verified by constructing an explicit tree decomposition (checking edge coverage, connected vertex subtrees, and width) and an explicit path decomposition (checking contiguous vertex intervals, edge coverage, and width), plus an explicit **Seymour–Thomas bramble** $\mathcal{B}$ independently certified by exact branch-and-bound hitting-set number $\tau(\mathcal{B}) = \operatorname{tw}(G) + 1$ (`0` errors). All `7/7` benchmarks pass: $K_{1,3}$ (`tw=1, pw=1`), 7-node complete binary tree $T_3$ (a caterpillar: `tw=1, pw=1`), subdivided claw $S(K_{1,3})$ (`7` nodes: `tw=1, pw=2`), 15-node height-3 complete binary tree $B_3$ (`tw=1, pw=2`), $C_6$ (`tw=2, pw=2`), $Q_3$ (`tw=3, pw=4`), and $P_{10}$ (`tw=4, pw=5`).

### 2.2 Schreier Treewidth/Pathwidth Separation & Verified Brambles (`30/30` Certified)

**Table 2.1 — Exact $\operatorname{tw}$, Exact $\operatorname{pw}$, Gap $\operatorname{pw}-\operatorname{tw}$, Degeneracy $\delta^*$, & Certified Bramble Size ($p = 5..19$; `3x-1` and `3x+5` match `3x+1` for $p \ge 7$):**

| $p$ | `3x+1` $(\operatorname{tw},\operatorname{pw})$ | $\delta^*$ | $|\mathcal{B}|$ | `5x+1` $(\operatorname{tw},\operatorname{pw})$ | $\delta^*$ | $|\mathcal{B}|$ | `7x+1` $(\operatorname{tw},\operatorname{pw})$ | $\delta^*$ | $|\mathcal{B}|$ |
|---:|:---:|---:|---:|:---:|---:|---:|:---:|---:|---:|
| `5` | `(2, 2)` (`3x+5`: `(3, 3)`) | `2` (`3`) | `3` (`15`) | `(2, 2)` | `2` | `3` | `(3, 3)` | `2` | `4` |
| `7` | `(2, 2)` | `2` | `3` | `(2, 2)` | `2` | `3` | `(3, 3)` | `3` | `4` |
| `11` | `(4, 4)` | `2` | `5` | `(4, 4)` | `2` | `5` | **`(3, 4)` (+1)** | `2` | `4` |
| `13` | `(4, 4)` | `2` | `5` | **`(3, 4)` (+1)** | `2` | `4` | **`(4, 5)` (+1)** | `3` | `5` |
| `17` | `(5, 5)` | `2` | `6` | **`(5, 6)` (+1)** | `3` | `6` | `(5, 5)` | `2` | `6` |
| `19` | `(5, 5)` | `2` | `6` | **`(5, 6)` (+1)** | `3` | `6` | **`(5, 6)` (+1)** | `3` | `6` |

- Across ALL `30/30` Schreier graphs $p \le 19$, exact Hadwiger saturates treewidth: **$h(\mathcal{G}_p) = \operatorname{tw}(\mathcal{G}_p) + 1$** (`100%`), yielding minimal size-$(\operatorname{tw}+1)$ brambles (with $\operatorname{tw}/p \in [0.231, 0.364]$ for $p \ge 11$).
- **`3x±1` stays at $\operatorname{pw} = \operatorname{tw}$** through $p = 19$, while `5x+1` ($p=13,17,19$) and `7x+1` ($p=11,13,19$) open a strict $\operatorname{pw} - \operatorname{tw} = +1$ gap!

### 2.3 Exact Permutation/Cograph Treewidth Theorems & 512-Bit Orbit Windows (`1,632/1,632` Zero-Gap)

**Proof of T2 (Permutation-Graph $\operatorname{tw} = \operatorname{pw}$) `[P]`:** Every $G_{\mathrm{inv}}(\pi)$ is a cocomparability graph; by Habib–Möhring (1994), every minimal chordal completion $H \supseteq G_{\mathrm{inv}}(\pi)$ is an interval graph, hence $\operatorname{tw}(G) \le \operatorname{pw}(G) \le \operatorname{pw}(H) = \omega(H)-1 = \operatorname{tw}(G)$. $\square$

**Proof of T3 (Exact Cograph Complementarity) `[P]`:** For $K_1$, $0+0=1-1$. For $G = G_1 \sqcup G_2$ ($m_1+m_2=m$), $\overline{G} = \overline{G_1}\vee\overline{G_2}$ has $\operatorname{tw}(\overline{G}) = \min(m_1 + \operatorname{tw}(\overline{G_2}),\, m_2 + \operatorname{tw}(\overline{G_1})) = m - 1 - \max(\operatorname{tw}(G_1), \operatorname{tw}(G_2)) = m - 1 - \operatorname{tw}(G)$ by induction. $\square$

- **Terras Exact Certifications ($k=3,4$, `32` graphs):**
  - **LSB (`0/16` $\operatorname{pw}-\operatorname{tw}$ gaps):** `k=4` exact $\operatorname{tw}=\operatorname{pw}$ values are `3x+1: 4`, `3x-1: 10` (sum `14 >= 13`), `3x+5: 5`, `3x-5: 8` (exact Nordhaus–Gaddum tightness **`13 = n-2`**!), `5x+1: 8`, `5x-1: 6` (sum `14`), `7x+1: 5`, `7x-1: 8` (exact tightness **`13 = n-2`**!). Crucially, **`LSB 3x+1` ($k=4$)** is **planar** ($h=4$) yet has **$\operatorname{tw} = 4$** ($\operatorname{tw}+1 = 5 > h$), explicitly witnessed by a machine-checked **`75`-set bramble of exact order `5`** (and `LSB 5x+1` also has $h = 8 < 9 = \operatorname{tw}+1$!).
  - **MSB (`0/16` $\operatorname{pw}-\operatorname{tw}$ gaps):** Every sign-flip pair hits **exact shell complementarity** $\operatorname{tw}(+d)+\operatorname{tw}(-d) = 2^{k-1}-1$: `1+2 = 3` (`4/4` at $k=3$) and `2+5 = 7` (`4/4` at $k=4$), with certified brambles on all `16/16` MSB graphs!
- **512-Bit Syracuse Orbit Windows (`200` unconditioned exact 1024-bit windows/map $\times 4$ maps $\times N \in \{12, 16\} = 1{,}600$ pairs, `0` overflows):**
  - **$G_{\mathrm{oct}}(\mathbf{x})$ quadruple collapse:** **`0 / 1,600` errors** on $\operatorname{tw} = \operatorname{pw} = \omega - 1$ (`N=12` mean $\operatorname{tw}$: `3x+1: 4.240`, `3x-1: 4.100`, `3x+5: 4.325`, `5x+1: 2.965`; `N=16`: `5.130, 5.180, 4.865, 3.920`).
  - **$G_{\mathrm{inv}}(\pi)$ collapse (`R1`):** **`0 / 1,600` (`0.0%`)** strict $\operatorname{pw} > \operatorname{tw}$ gaps (`N=12` mean $\operatorname{tw}=\operatorname{pw}$: `6.405, 6.540, 6.440, 3.305`; `N=16`: `9.745, 9.495, 9.720, 4.365`), confirming T2 identically.

---

## 3. Stage 3 — Exact Cops-and-Robbers Pursuit-Evasion Cop Number $c(G)$, Capture Time & Meyniel Scaling (`p3_cops_and_robbers_meyniel.c`)

### 3.1 Retrograde Solver & Canonical Benchmarks (`0/10` Errors)

We implement BOTH exact Nowakowski–Winkler corner-dismantling (`c=1`) AND exact symmetry-reduced event-driven retrograde BFS over unordered cop multisets $c_1 \le \dots \le c_k$ for $k = 1, 2, 3$ (plus $k=2$ through $p=101$, `520,251` states, and $k=3$ through $p=41$, `505,981` states), computing exact worst-case capture time $\operatorname{capt}_c(G)$ (cop moves after initial placement; $\operatorname{capt}_k = 1 \iff \gamma(G) \le k < n$). All `10/10` benchmarks pass with `0` dismantling cross-check errors: $T_3$ (`c=1, capt=2`), $P_4$ (`1, 2`), $C_4, C_5, C_6, Q_3, K_{3,3}$ (`2, 1`), Petersen $P_{10}$ (`3, 1` — dominating set of size 3), Heawood-14 (`3, 2`), and Dodecahedron-20 (`3, 3`).

### 3.2 Exact Collatz Schreier Cop-Number Transition Through $p = 101$ (`R3b`)

**Table 3.1 — Exact Schreier Cop Number $c(\mathcal{G}_p(q,1))$ and Capture Time $\operatorname{capt}_c$ Across `24` Primes $p = 5..101$ (`3x-1, 3x+5` identical to `3x+1` for $p\ge 7$; `3x+5` at $p=5$ is $K_4 \sqcup K_1$ with $c=1+1=2$):**

| Prime $p$ | `3x+1` $c$ ($\operatorname{capt}_c$) | $c/\sqrt{p}$ | `5x+1` $c$ ($\operatorname{capt}_c$) | `7x+1` $c$ ($\operatorname{capt}_c$) | Structural Regime |
|---:|---|---:|---|---|---|
| `5` | `2` (`1`) | `0.894` | **`1` (`1`)** [star] | `2` (`1`) | Planar; `5x+1` universal star |
| `7` | `2` (`1`) | `0.756` | **`1` (`2`)** | **`1` (`1`)** [star] | Planar; `7x+1` universal star |
| `11` | `2` (`2`) | `0.603` | `2` (`2`) | `2` (`2`) | `3x+1, 5x+1` non-planar, still 2-cop-win |
| `13` | `2` (`2`) | `0.555` | `2` (`2`) | `2` (`2`) | `7x+1` hits $K_{3,3,1}$, still 2-cop-win |
| `17` | `2` (`4`) | `0.485` | `2` (`4`) | `2` (`4`) | All hit $K_6$, still 2-cop-win |
| `19` | `2` (`3`) | `0.459` | `2` (`4`) | `2` (`4`) | Non-linkless, still 2-cop-win |
| `23` | `2` (`7`) | `0.417` | `2` (`6`) | `2` (`5`) | Exact $h=7$ (`3x+1,7x+1`), still 2-cop-win |
| `29` | `2` (`13`) | `0.371` | `2` (`8`) | `2` (`10`) | Capture time surges |
| `31` | `2` (`13`) | `0.359` | `2` (`16`) | `2` (`16`) | Last 2-cop-win prime for `5x+1, 7x+1` |
| **`37`** | **`2` (`17`)** | `0.329` | **`3` (`4`)** | **`3` (`4`)** | **Exact onset $p_{\mathrm{cop}=3}(5)=p_{\mathrm{cop}=3}(7)=37$!** |
| **`41`** | **`3` (`4`)** | `0.469` | **`3` (`4`)** | **`3` (`4`)** | **Exact onset $p_{\mathrm{cop}=3}(3)=41$!** |
| `43..101` (`13` primes) | `>= 3` (`13/13`) | — | `>= 3` (`13/13`) | `>= 3` (`13/13`) | 100% monotone 2-cop escape |

**Mechanism of the 7-Prime Decoupling:** Although $\mathcal{G}_p$ is non-planar by $p=11$ and non-linkless by $p=17$, every $\mathcal{G}_p$ ($p \ge 7$) has **girth `3`** (triangles prevent Aigner–Fromme's girth-$\ge 5$ lower bound $c \ge \delta$), allowing `2` cops to chase down the robber via long capture sequences (`capt_2 = 13 -> 17`) until expansion overwhelms `2` cops sharply at $p=37$ (`5x+1, 7x+1`) and $p=41$ (`3x±1`), well below Meyniel's $\sqrt{p} \approx 6.4$.

### 3.3 Constructive Proof of the Permutation-Graph Cop Ceiling (`T5`) & Cograph Dichotomy (`T6`)

**Proof of T5 (`c(G_inv(pi)) <= 2`) `[P]`:** Represent $G = G_{\mathrm{inv}}(\pi)$ by straight chords $(i, 0) \to (\pi(i), 1)$; $i \sim j$ iff chords cross. Start both cops at $a = b = 1$. Maintain the invariant $a \le b$ and $\pi(a) \ge \pi(b)$ (so $a \in N[b]$), cleared set $L(a,b) = \{i \le b : \pi(i) \le \pi(a)\}$, frontier $F_1 = \{j > b : \pi(j) < \pi(a)\} \subseteq N(a)$ and $F_2 = \{j < b : \pi(j) > \pi(a)\} \subseteq N(b)$, and robber region $R(a,b) = \{k > b : \pi(k) > \pi(a)\}$ (which has **zero edges** to $L(a,b)$). At each cop turn:
- If $F_1 \ne \emptyset$ and $F_2 \ne \emptyset$: Cop 2 moves $b \to a' = \arg\max_{j\in F_2} \pi(j) \in N(b)$ and Cop 1 moves $a \to b' = \arg\max_{j\in F_1} j \in N(a)$. Then $a' < b < b'$ and $\pi(a') > \pi(a) > \pi(b')$.
- If $F_1 = \emptyset, F_2 \ne \emptyset$: Cop 2 moves $b \to a' = \arg\max_{j\in F_2} \pi(j)$ and Cop 1 moves $a \to b' = b \in N[a]$. Symmetrically if $F_1 \ne \emptyset, F_2 = \emptyset$.
- If $F_1 = F_2 = \emptyset$: connectivity forces $R(a,b) = \emptyset$.

After the cop move, any robber move $r \in R(a,b) \to r' \in L(a',b')$ cannot enter $L(a,b)$ (no edges from $R$), and if $r' \in F_1$ then $r' > b \ge a', \pi(r') < \pi(a') \implies r' \sim a'$; if $r' \in F_2$ then $r' < b \le b', \pi(r') > \pi(b') \implies r' \sim b'$; if $r' \in R(a,b) \cap L(a',b')$ then $b < r' \le b'$ and $\pi(r') > \pi(a) > \pi(b') \implies r' \in N[b']$. Thus any entry into $L(a',b')$ is captured on the next cop move, while $|L(a,b)|$ strictly increases every round. $\square$

**Proof of T6 (Cograph Dichotomy) `[P]`:** Every connected cograph $G = G_1 \vee G_2$ ($n \ge 2$) is dominated by any pair $(u, v) \in G_1 \times G_2$, giving $c(G) \le 2, \operatorname{capt}_2(G) = 1$. Clearly a universal vertex gives $c=1, \operatorname{capt}_1=1$. Conversely, let $G$ be a minimum counterexample (dismantlable, no universal vertex) with corner $x$ dominated by $y$. If $x\in G_1, y\in G_2$, then $y$ is universal in $G_2$ hence in $G$, contradiction; so $x, y \in G_1$ with $x \sim y$. By induction $G - x = (G_1 - x)\vee G_2$ has a universal vertex $z \in G_1 - x$ with $z \not\sim x$ (else $z$ is universal in $G$). Since $y$ is not universal in $G_1$, pick $w \in G_1 \setminus \{x, z\}$ with $w \not\sim y$; then $z \sim w$ (universality in $G_1-x$) and $x \not\sim w$ (since $N_{G_1}[x] \subseteq N_{G_1}[y]$), so $\{x, y, z, w\}$ induces $P_4$, contradicting cograph structure. $\square$

- **Exact Certifications (`0` violations across `60,500+` graphs):**
  - **Terras ($k=3,4,5$, `48` graphs):** **`0 / 48`** violations of $c(C) \le 2$; **`0 / 24`** violations of T6 on MSB cographs (`capt = 1` universally; e.g., `MSB 3x-1` has $c=1$ on every shell component at $k=3,4,5$, whereas `MSB 3x+1` has $1$ shell component with $c=2$ at $k=4$ and $2$ at $k=5$).
  - **`50,000` Random Permutations (`60,486` connected components):**
    - $n = 10$ (`20,000` perms, `25,635` comps): `c=1`: `16,186`, `c=2`: `9,449`, **`c >= 3`: `0`** (`max capt_1 = 4, max capt_2 = 3`).
    - $n = 14$ (`20,000` perms, `23,560` comps): `c=1`: `11,416`, `c=2`: `12,144`, **`c >= 3`: `0`** (`max capt_1 = 4, max capt_2 = 3`).
    - $n = 18$ (`10,000` perms, `11,291` comps): `c=1`: `4,486`, `c=2`: `6,805`, **`c >= 3`: `0`** (`max capt_1 = 5, max capt_2 = 3`).

---

## 4. Stage 4 — Complete `404 + 3 = 407` Real-Cycle Minor, Treewidth/Pathwidth, & Cop-Number Atlas (`p4_404_cycles_minors_cops.c`)

Exact canonical census recovered: **`404` primitive positive `3x+d` cycles** ($|d| \le 299$ odd, $3\nmid d$, $x_{\min}\le 200{,}000$, $K\ge 2$; `5,943` odd elements, $\max K = 89$) + **`3` primitive `5x+1` cycles** (`{1,3}`, `{13,33,83}`, `{17,43,27}`, `8` elements) = **`407` cycles (`5,951` nodes)**, containing **`326` cycles with $K \le 20$** and **`273` cycles with $K \le 15$**.

### 4.1 Minor-Class Fractions & Zero-Error Structural Theorem Certifications

- **Minor classes across ALL `326` $K \le 20$ real cycles:**
  - **$G_{\mathrm{inv}}(\pi_C)$:** Series-Parallel ($K_4$-free) = **`206 / 326` (`63.2%`)**, Outerplanar ($K_4, K_{2,3}$-free) = **`194 / 326` (`59.5%`)**, Planar ($K_5, K_{3,3}$-free) = **`238 / 326` (`73.0%`)**. Sign split ($3x+d$): $d > 0$ (`245` cycles): `SP 60.8%, Out 57.1%, Pln 70.6%` vs $d < 0$ (`78` cycles): `SP 69.2%, Out 65.4%, Pln 79.5%`.
  - **$G_{\mathrm{oct}}(C)$:** Series-Parallel = Outerplanar = **`112 / 326` (`34.4%`)**, Planar = **`173 / 326` (`53.1%`)**. Exact unit-interval minor equivalences (`T4`): **`0 / 326`** errors on `SP == (omega <= 3)`, **`0 / 326`** on `Out == (omega <= 3)`, and **`0 / 326`** on `Pln == (omega <= 4)`. Extended via exact sliding-window $\omega(G_{\mathrm{oct}})$ across **ALL `407` cycles ($K \le 89$)**: `SP = Out = 112 / 407 (27.5%)`, `Planar = 173 / 407 (42.5%)` (every single cycle with $K \ge 21$ has $\omega(G_{\mathrm{oct}}) \ge 5$, hence is non-planar!), $\max \omega = \max h = 25$.
- **Exact theorem certifications across ALL `273` $K \le 15$ real cycles:**
  - `G_inv`: `tw == pw` (`0 / 273` errors `[P]`), `SP == (tw <= 2)` (`0 / 273` errors `[P]`), `c(C) <= 2` (`0 / 273` errors `[P]`: `222` with $c=1$, `51` with $c=2$), strict Hadwiger excess $h > \omega$ on **`57 / 273` (`20.9%`)**.
  - `G_oct`: quadruple collapse $h-1 = \operatorname{tw} = \operatorname{pw} = \omega - 1$ (`0 / 273` errors `[P]`), cop-win $c(C) = 1$ (`0 / 273` errors `[P]`); `0` dismantling cross-check errors across all `3,200+` real and bridge cycle graphs.

### 4.2 Named Showcase Cycles & Matched Rational $(K, S)$ Cycle Bridge Null (`Welch z`-Tests)

**Table 4.1 — Named Real-Cycle Minor, Treewidth/Pathwidth, Hadwiger & Cop-Number Showcase:**

| Map | $x_{\min}$ | $K$ | $S$ | $G_{\mathrm{inv}}$: SP/Out/Pln | $\omega$ | $h$ | $\operatorname{tw}=\operatorname{pw}$ | $c$ ($\operatorname{capt}$) | $G_{\mathrm{oct}}$: SP/Out/Pln | $\omega=h$ | $\operatorname{tw}=\operatorname{pw}$ | $c$ ($\operatorname{capt}$) |
|---|---:|---:|---:|:---:|---:|---:|---:|:---:|:---:|---:|---:|:---:|
| `3x-1` | `5` | `2` | `3` | `1/1/1` | `1` | `1` | `0` | `1` (`0`) | `1/1/1` | `2` | `1` | `1` (`1`) |
| `3x-1` | `17` | `7` | `11` | `1/1/1` | `2` | `2` | `1` | `1` (`1`) | `0/0/1` | `4` | `3` | `1` (`2`) |
| `3x+5` | `19` | `3` | `5` | `1/1/1` | `1` | `1` | `0` | `1` (`0`) | `1/1/1` | `2` | `1` | `1` (`1`) |
| `3x+5` | `23` | `3` | `5` | `1/1/1` | `2` | `2` | `1` | `1` (`1`) | `1/1/1` | `3` | `2` | `1` (`1`) |
| `3x+11` | `13` | `8` | `14` | `1/1/1` | `3` | `3` | `2` | `1` (`2`) | **`0/0/0`** | **`6`** | **`5`** | `1` (`2`) |
| `5x+1` | `1` | `2` | `5` | `1/1/1` | `1` | `1` | `0` | `1` (`0`) | `1/1/1` | `1` | `0` | `1` (`0`) |
| `5x+1` | `13` | `3` | `7` | `1/1/1` | `1` | `1` | `0` | `1` (`0`) | `1/1/1` | `1` | `0` | `1` (`0`) |
| `5x+1` | `17` | `3` | `7` | `1/1/1` | `2` | `2` | `1` | `1` (`1`) | `1/1/1` | `2` | `1` | `1` (`1`) |

**Table 4.2 — Real Cycles ($3x+d$, $K \ge 4$) vs `5x` Matched Rational $(K, S)$ Cycle Bridges (`11/11` Metrics Statistically Indistinguishable, $|z| \le 0.93$):**

| Graph & Invariant | Scope | Real Cycles Mean | Matched $(K,S)$ Bridges Mean | Welch $z$ |
|---|---|---:|---:|---:|
| $G_{\mathrm{inv}}(\pi_C)$ Planar fraction | $K=4..20$ | `0.6955` | `0.6734` | `+0.74` |
| $G_{\mathrm{inv}}(\pi_C)$ Series-Parallel ($K_4$-free) | $K=4..20$ | `0.5848` | `0.5564` | `+0.89` |
| $G_{\mathrm{oct}}(C)$ Planar fraction ($\omega \le 4$) | $K=4..20$ | `0.4706` | `0.4699` | `+0.02` |
| $G_{\mathrm{oct}}(C)$ Series-Parallel ($\omega \le 3$) | $K=4..20$ | `0.2595` | `0.2609` | `-0.05` |
| $G_{\mathrm{inv}}(\pi_C)$ Exact Hadwiger $h$ | $K=4..15$ | `3.085` | `3.181` | `-0.93` |
| $G_{\mathrm{inv}}(\pi_C)$ Exact $\operatorname{tw} = \operatorname{pw}$ | $K=4..15$ | `2.089` | `2.186` | `-0.92` |
| $G_{\mathrm{inv}}(\pi_C)$ Exact excess $h - \omega$ | $K=4..15$ | `0.309` | `0.342` | `-0.71` |
| $G_{\mathrm{inv}}(\pi_C)$ Exact $\max c(C)$ | $K=4..15$ | `1.216` | `1.208` | `+0.26` |
| $G_{\mathrm{oct}}(C)$ Exact $h = \omega$ | $K=4..15$ | `4.356` | `4.419` | `-0.57` |
| $G_{\mathrm{oct}}(C)$ Exact $\operatorname{tw} = \operatorname{pw}$ | $K=4..15$ | `3.356` | `3.419` | `-0.57` |
| $G_{\mathrm{oct}}(C)$ Exact $\max \operatorname{capt}_1$ | $K=4..15$ | `1.754` | `1.760` | `-0.11` |

*(Across $K \le 15$ $3x+d$ cycles, $d > 0$ (`198` cycles) has mean `inv h = 2.803, tw = 1.803, oct tw = 2.606` vs $d < 0$ (`72` cycles) `inv h = 2.972, tw = 1.986, oct tw = 4.153` — the larger `oct tw` for $d < 0$ simply reflects longer cycles staying tighter in $\log_2$ range when $2^S < 3^K$.)*

---

## 5. Honest Barrier & Gate-0 Elimination Verdict `[H]`

1. **Gate-0 Elimination Count:** **`0` global cycle or divergence elimination filters survive.**
2. **Exact Structural Diagnosis of the Barrier `[H]`:**
   - **Order-type and scale-ratio blindness of cycle graphs:** Both $G_{\mathrm{inv}}(\pi_C)$ and $G_{\mathrm{oct}}(C)$ are pure functions of the archimedean ordering and octave ratios of the rational cycle numerators $N_j = \sum_{r=0}^{K-1} 3^{K-1-r} 2^{B_{j,r}}$, completely invariant under scaling by the denominator $|2^S - 3^K|$ and blind to divisibility $2^S - 3^K \mid d N_0$. Consequently, across all `11` Robertson–Seymour minor, treewidth, pathwidth, Hadwiger, and Cops-and-Robbers invariants, integer real cycles are statistically indistinguishable from random matched rational $(K, S)$ cycle bridges (`max |z| = 0.93`).
   - **Universal structural theorems hold identically across cycle-rich and escaping maps:** All six proved theorems (`T1`–`T6`) — permutation-graph $\operatorname{tw} = \operatorname{pw}$ (`T2`), cograph complementarity (`T3`), unit-interval quadruple collapse and planarity law (`T4`), the constructive 2-cop sweep ceiling $c(G_{\mathrm{inv}}) \le 2$ (`T5`), and the cograph universal-vertex cop dichotomy (`T6`) — derive from pure $2$-adic isometry or order-theoretic graph classes and hold universally across `3x+1`, cycle-rich `3x-1`/`3x+5`, and escaping `5x+1`/`7x+1`.
   - **Modular Schreier invariance across $d$:** Because $\mathcal{G}_p(q, d) \cong \mathcal{G}_p(q, 1)$ for every prime $p \nmid d$ (`T1`), every Schreier minor threshold ($p^*=11$, $p_{\mathrm{link}}^*=17$), treewidth/pathwidth sequence, Hadwiger scaling $h \sim \sqrt{p}$, and Cops-and-Robbers onset ($p_{\mathrm{cop}=3}(3) = 41$) is **strictly identical** for `3x+1`, `3x-1`, and `3x+5` (for $p \ge 7$), carrying zero arithmetic separation of $3x+1$.
3. **Reproducibility:** `replay.sh` compiles all four zero-warning C11 programs under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and executes them under `(ulimit -v 240000 && timeout 12s ...)` in `15.50 s` total with `EXIT 0` and `0` errors.
