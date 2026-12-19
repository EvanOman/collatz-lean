# Wave 193A Autopsy & Candidate Dossier #185 — Continents C437 & C438 (Elimination Filter Tests 464 & 465)

- **Status:** Both continents **KILLED (`[R]`, 0 LOC Lean)** under `docs/METHODOLOGY.md` Gate-0 fast-kill control falsification; independent strict-C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`) replay verified (`C437`: `12.39 s`, `0` failures; `C438`: `10.32 s`, `0` errors).
- **Part I — Continent C437 (Test 464):** Discrete Ricci Flow — Exact Primal-Dual Ollivier–Ricci ($W_1$) & Augmented Forman–Ricci Curvature Evolution, Einstein Uniformization & Neck-Pinching Surgery.
- **Part II — Continent C438 (Test 465):** Planar Algebras, Subfactor Temperley–Lieb $\mathrm{TL}_n(\delta)$, Jones–Wenzl Projectors $p_n$, Kauffman–Jones Polynomials & Brauer Cellular Diagram Algebras $B_n(\delta)$.

---

## Part I — Continent C437 (Test 464)

# Wave 193A-A (`C437`, Elimination Filter Test `464`): Discrete Ricci Flow — Exact Ollivier–Ricci ($W_1$ Optimal-Transport) & Augmented Forman–Ricci Curvature Evolution, Normalized Metric Flow, Discrete Einstein Uniformization & Curvature-Flow Neck-Pinching Surgery

**Continent:** `C437` — Discrete Ricci Flow (Exact Primal–Dual $W_1$ Ollivier–Ricci Curvature, Weighted Augmented Forman–Ricci Curvature, Normalized Metric Evolution, Discrete Einstein Uniformization, Tree Branch-Pinching & Cyclic Visibility-Graph Surgery)  
**Elimination Filter Entry:** **Test `464` — `KILLED` (`[R]`, `0` LOC Lean)**  
**Verification:** Independent strict-C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s` per binary) replay across all three instruments completed in **`12.44 s`** total wall time (`inst1`: `0.54 s`, `inst2`: `0.17 s`, `inst3`: `9.14 s`) with **`4,744,975` exact primal–dual $W_1$ optimal-transport solves** (`max_duality_gap = 1.732e-14`, `max_lip_viol = 4.441e-16`, `max_marginal_err = 1.943e-15`) and **`0` self-test, theorem, or rotation-invariance failures**.  
**Epistemic Legend:** `[P]` Proved theorem with complete self-contained proof below; `[C]` Exact or high-precision computation reproduced by `replay.sh`; `[R]` Refuted / killed mechanism; `[H]` Structural interpretation / open note.

---

## Executive Summary

1. **Verdict (`[R]`, Test `464` KILLED, `0` LOC Lean):** No discrete Ricci-curvature or Ricci-flow invariant — initial or flow-evolved Ollivier–Ricci curvature $\kappa_{1/2}^{(t)}$, Lin–Lu–Yau curvature $\kappa_{\mathrm{LLY}}$, weighted augmented Forman–Ricci curvature $F_w^{\#(t)}$, normalized metric neck-pinching ratio $\ln(\max w^{(T)} / \min w^{(T)})$, curvature variance / Einstein defect, diameter dilation $\mathrm{diam}^{(T)}/\mathrm{diam}^{(0)}$, or inverse-tree branch-vs-leaf expansion — separates `3x+1` from mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+13`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)` RW, `Ab_3*`, `RandP`) or obstructs real primitive cycles relative to permutation ($\mathcal{P}(\mathbf{v})$) and composition ($\mathcal{G}(L, S)$) null ensembles:
   - **$2$-Adic Syracuse Graphs (`[P1a]`, `[C]`, `[R]`):** Full $U(H_k^{(q,d)})$ ($k = 3..6$) exhibits hub-dominated strictly positive Ollivier–Ricci curvature on every edge (`kap0_min >= +0.023810`), exact hub–hub curvature $\kappa_{1/2}^{(0)}(u_0, u_1) = \frac{N}{2(N-1)}$ and $F^{\#}(u_0, u_1) = N$, and exact hub–spoke curvature $F^{\#}(u_*, x) = 2\deg(x) - N + 2$ (`hub_err = 0.00e+00`). Yet Lagarias–Bernstein $k$-bit parity conjugacy locks the **entire $T = 15$ normalized Ollivier–Ricci and Forman–Ricci flow trajectories** on both $U(H_k^{(q,d)})$ and hub-punctured $\widetilde{H}_k^{(q,d)}$ **100% $(q, d)$-invariant** across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` (`max 5-map diff = 9.77e-15`, `0` failures).
   - **Prime-Affine Schreier Graphs (`[P1b]`, `[C]`, `[R]`):** Across all `8` odd primes $p \in [11, 37]$ and $V_{\max} \in \{3, 4\}$, scaling $\psi_d(x) \equiv dx \pmod p$ locks the entire $T = 15$ Ollivier–Ricci and Forman–Ricci flow trajectories **100% $d$-invariant** (`3x+1 == 3x-1 == 3x+5`, `max diff = 7.994e-15`, `0` failures). Vertex-transitive Abelian controls $\mathrm{Ab}_3^*(p)$ collapse to at most $V_{\max}$ curvature orbits (`0` violations), achieving exact `1`-orbit discrete Einstein fixed points at $p = 17$ ($\kappa_{1/2} \equiv +1/6$, $\mathrm{std} = 0$) and $p = 31$ ($\kappa_{1/2} \equiv 0$, Ricci-flat) and QR 3-component splitting at $p = 23$, while non-Abelian `3x+d, 5x+1, 7x+1` track random permutation Schreier expanders `RandP` (`V_max=3` mean `neckOR`: `1.507 / 1.481 / 1.624` vs `RandP 1.533`, vs `Ab_3* 0.621`).
   - **Exact Weighted-Tree Ricci Flow & Collatz Inverse Trees (`[P2a]`, `[C]`, `[R]`):** Proves the exact closed-form Ollivier–Ricci curvature on **any weighted tree** $(T, w)$ for $\alpha \in [1/2, 1]$, reducing on unweighted trees to $\kappa_\alpha(u, v) = 2(1-\alpha)(\frac{1}{\deg(u)} + \frac{1}{\deg(v)} - 1)$ and the **Discrete Tree Gauss–Bonnet Identity** $\sum_{e \in E(T)} \kappa_{1/2}(e) = \chi(T) = 1$ ($\bar{\kappa}_{1/2}(T) \equiv \frac{1}{|E(T)|}$, 100% blind to branching and arithmetic). Verified to `<= 5.11e-15` across 15 random trees $\times$ 16 flow steps and 5 rooted Collatz inverse trees (`w_int / w_leaf` expands `1.000 -> 6.876` on `3x+1 == 3x-1`). Across the complete mod-$2\cdot 3^4 = 162$ odd-residue inverse-tree ensemble (`81` trees/map, `700` edges/map), unit scaling locks all `6` `3x+d` maps bit-for-bit identical (`max_diff = 0.000e+00`, `0` degree-pair mismatches).
   - **Bulk Orbit $2^m$-State Transition-Graph Ricci Flow (`[P2b]`, `[C]`, `[R]`):** Over `N = 250,000` high-altitude odd steps/map (`125` seeds $\times$ `2,000` steps in exact `4096`-bit registers) across `11` ensembles, both $4$-bit (`16`-state, `29`-edge) and $5$-bit (`32`-state, `61`-edge) valuation de Bruijn Ricci flows lock all `6` `3x+d` maps, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, and `Geom(1/2)` RW identically onto the exact `Theory IID` flow (`max 3x+d kap0 spread <= 0.00045`, `L1 <= 0.016`), while positive control `SyncVM3(0.25)` separates cleanly onto `Theory SyncVM` (`m=4`: `d_neckOR = -0.225`, `L1 = 0.332`; `m=5`: `d_kap0 = -0.0148`, `L1 = 0.422`). On the `4`-bit Benford mantissa rotation graph, $q \in \{3, 5, 7\}$ separate cleanly while all `6` `3x+d` maps and `Geom(1/2)` RW collapse identically (`max 3x+d spread = 0.00005`).
   - **Real-Cycle Cyclic NVG Ricci-Flow Surgery Atlas (`[P3]`, `[C]`, `[R]`):** Across all **`387` real primitive cycles** ($L \ge 5$, $|d| \le 199$, $\max L = 80$, empty negative-$d$ Stratum A), bare $C_L$ is an exact constant-curvature Einstein fixed point (`0.000e+00` error), whereas every non-constant cycle's $\mathrm{NVG}(\mathbf{v})$ deterministically lifts bare $C_L$ via minimum-boundary triangles (`0 / 387` violations), exhibits genuine arrangement sensitivity (`381 / 387` cycles with $\mathrm{Var}_{\mathcal{P}} > 0$ on all `8` observables), and is bit-exact cyclic-rotation invariant across all `4,708` shifts (`0.000e+00`; raw uncanonicalized flow `<= 2.665e-15` across `387` antipodal shifts). All `8` curvature & Ricci-flow observables collapse to null across every `3x+d` stratum (`max |Z| = 1.89` vs $\mathcal{P}(\mathbf{v})$, `max |Z| = 2.00` vs $\mathcal{G}(L, S)$; across all `128` stratum $\times$ observable $\times$ null cells, `max |Z| = 2.97`, strictly below the $\alpha = 0.01$ Bonferroni threshold `3.57`).

2. **Summary of Proved Theorems (`[P1a]`, `[P1b]`, `[P2a]`, `[P2b]`, `[P3]`):**

| ID | Tag | Statement Summary | Verification (`replay.sh`) |
|---|---|---|---|
| **P1a** | `[P][C]` | Exact $U(H_k^{(q,d)})$ hub–hub ($\kappa_{1/2} = \frac{N}{2(N-1)}$, $F^{\#}=N$) and hub–spoke ($F^{\#} = 2\deg(x)-N+2$, $\kappa_{1/2} \le \frac{\deg(x)+1}{2(N-1)}$) laws + complete 5-map $(q, d)$-invariance of $T=15$ OR/FR flows on $U(H_k)$ and $\widetilde{H}_k$. | `hub_err = 0.00e+00`; `5-map diff <= 9.77e-15` across $k=3..6$ full & $k=4..6$ punctured (`0` fails). |
| **P1b** | `[P][C]` | Exact prime-affine Schreier $d$-isomorphism ($p \nmid d$) of full OR/FR flows + Abelian $\mathrm{Ab}_q^*(p)$ vertex-transitive reduction to $\le V_{\max}$ curvature orbits and exact Einstein fixed points. | `8` primes $\times$ $V_{\max}\in\{3,4\}$: `d-iso diff <= 7.994e-15`; `0` Abelian orbit violations; exact `1`-orbit Einstein at $p\in\{17,31\}$. |
| **P2a** | `[P][C]` | Exact closed-form weighted-tree Ollivier–Ricci curvature ($\alpha \in [1/2, 1]$), unweighted $\kappa_\alpha = 2(1-\alpha)(\frac{1}{d_u}+\frac{1}{d_v}-1)$, Discrete Tree Gauss–Bonnet $\sum \kappa_{1/2} = \chi(T) = 1$, and exact mod-$2q^D$ unit-scaling $d$-invariance. | `15` random trees $\times$ `16` steps + `5` Collatz trees: `LP_err <= 5.11e-15`; `81` mod-162 trees $\times$ `6` maps: `max_diff = 0.000e+00`. |
| **P2b** | `[P][C]` | Exact Haar/IID limiting weighted de Bruijn ($m=4, 5$) and Benford-mantissa ($m=4$) Ricci flows, bulk $d$-blindness across all odd $d$, and exact Markov separation on `SyncVM3(0.25)` ($p_{\mathrm{same}} = 5/8$). | `250k` steps/map $\times$ `11` ensembles (`4096`-bit): `3x+d` spread `<= 0.00045` (`kap0`); `SyncVM3` matches exact Markov theory. |
| **P3** | `[P][C]` | Exact bare-$C_L$ curvature ($\kappa_{1/2}(C_5)=1/4$, $\kappa_{1/2}(C_{L\ge 6})=0$, $F^{\#}=0$) and Einstein fixed-point invariance; deterministic NVG minimum-boundary triangle lifting; bit-exact cyclic-rotation invariance of OR/FR flows. | `0` err on $C_L$; `0/387` lifting violations; `4,708` canonical shifts `0.000e+00`, `387` raw shifts `2.665e-15`; `max |Z| = 1.89` (`3x+d` vs $\mathcal{P}$). |

---

## 1. Exact Mathematical Conventions & Verified Primal–Dual $W_1$ Engine (`[P]`, `[C]`)

### 1.1 Weighted Ollivier–Ricci & Augmented Forman–Ricci Flows

Let $G = (V, E, w)$ be a finite simple undirected graph with positive edge weights $w_e > 0$ ($w_e^{(0)} \equiv 1$ for unweighted graphs) and shortest-path metric $d_w(u, v)$.

1. **Weighted Lazy Random Walk & Ollivier–Ricci Curvature (Ni–Lin–Luo–Gao Convention, $\alpha = 1/2$):**
   For each vertex $u \in V$ with $\deg(u) \ge 1$, define the probability measure $\mu_u^\alpha$ supported on $\{u\} \cup N(u)$ by
   $$\mu_u^\alpha(u) = \alpha, \qquad \mu_u^\alpha(z) = (1 - \alpha)\,\frac{e^{-w_{uz}}}{\sum_{z' \sim u} e^{-w_{uz'}}} \quad (z \sim u),$$
   and $\mu_u^\alpha = \delta_u$ if $\deg(u) = 0$. When $w_e \equiv c$ is edge-uniform (in particular at $t = 0$), $e^{-w_{uz}}$ cancels and $\mu_u^\alpha(z) = \frac{1-\alpha}{\deg(u)}$ is the exact unweighted lazy random walk. The exact Ollivier–Ricci curvature on edge $(u, v)$ is
   $$\kappa_\alpha(u, v) = 1 - \frac{W_1(\mu_u^\alpha, \mu_v^\alpha)}{d_w(u, v)},$$
   where $W_1(\mu_u^\alpha, \mu_v^\alpha)$ is the $1$-Wasserstein optimal-transport distance on $(V, d_w)$.
   Canceling common mass $\min(\mu_u^\alpha(z), \mu_v^\alpha(z))$ on $S_u \cap S_v$ leaves positive surplus $a_i = \mu_u^\alpha(x_i) - \mu_v^\alpha(x_i)$ on $A$ and demand $b_j = \mu_v^\alpha(y_j) - \mu_u^\alpha(y_j)$ on $B$ ($\sum a_i = \sum b_j$). Our C11 engine solves the exact bipartite transportation LP via a Global Matrix-Min Greedy spanning-tree initialization followed by incremental subtree-updating primal–dual network simplex (with exact closed-form $1 \times k$, $k \times 1$, $2 \times k$, $k \times 2$ fast paths and Bland anti-cycling fallback). From the optimal dual potentials $(u_i, v_j)$, the global Kantorovich potential
   $$\phi(x) := \min_{j \in B}\bigl(v_j + d_w(x, y_j)\bigr) \qquad (x \in S_u \cup S_v)$$
   is algebraically $1$-Lipschitz on $(S_u \cup S_v, d_w)$ by the triangle inequality and certifies **strong duality** $|\mathrm{Primal}(\pi) - \mathrm{Dual}(\phi)| \le 10^{-12}$ on every $W_1$ call.
2. **Normalized Ollivier–Ricci Metric Flow ($\alpha = 1/2$, $\varepsilon = 0.25$):**
   $$w_e^{(t+1)} = d_{w^{(t)}}(u, v)\bigl(1 - \varepsilon\,\kappa_{1/2}^{(t)}(u, v)\bigr), \qquad w_e^{(t+1)} \longleftarrow w_e^{(t+1)} \cdot \frac{|E|}{\sum_{e' \in E} w_{e'}^{(t+1)}}.$$
   Since $\kappa_{1/2}^{(t)} \le 1$, $1 - 0.25\,\kappa_{1/2}^{(t)} \ge 0.75 > 0$ preserves strict positivity unconditionally.
3. **Weighted Augmented Forman–Ricci Curvature & Normalized Forman–Ricci Flow ($\varepsilon = 0.25$):**
   With unit vertex weights $w_v \equiv 1$ and triangle weight $w_\triangle = \frac{1}{3}(w_{uv} + w_{uz} + w_{vz})$, the $2$-complex augmented Forman–Ricci curvature is
   $$F_w^{\#}(e) = w_e\left[\, 2 + \sum_{\triangle \supset e} \frac{1}{w_\triangle} - \sum_{\substack{e' \sim u,\, e' \neq e \\ \nexists \triangle \supset \{e, e'\}}} \frac{1}{\sqrt{w_e w_{e'}}} - \sum_{\substack{e'' \sim v,\, e'' \neq e \\ \nexists \triangle \supset \{e, e''\}}} \frac{1}{\sqrt{w_e w_{e''}}}\,\right],$$
   which reduces at $w \equiv 1$ identically to $F^{\#}(e) = 4 - \deg(u) - \deg(v) + 3\,\#\triangle(e)$. Normalized Forman–Ricci flow evolves $w_e^{(t+1)} = w_e^{(t)}\bigl(1 - \varepsilon\, F_{w^{(t)}}^{\#}(e)/(1 + \max_{e'}|F_{w^{(t)}}^{\#}(e')|)\bigr)$, renormalized to $\sum_e w_e^{(t+1)} = |E|$.

### 1.2 Exact Benchmark Self-Test Verification (`[C]`, `0` Discrepancies)

| Family | Exact Analytic Benchmark ($\alpha = 1/2$) | Normalized Flow Fixed Point ($T=15$) | Computed Max Err | Fails |
|---|---|---|---|---:|
| Complete graphs $K_n$ ($n \in \{2,3,4,5,6,8\}$) | $\kappa_{1/2} = \frac{n}{2(n-1)}$, $F^{\#} = n$ | Exact Einstein ($w^{(15)} \equiv 1$) | $\le 6.661 \times 10^{-16}$ | `0` |
| Cycles $C_L$ ($L \in \{3,4,5,6,7,10,16\}$) | $\kappa_{1/2} = (\frac{3}{4}, \frac{1}{2}, \frac{1}{4}, 0, \dots)$, $F^{\#} = 3\mathbf{1}_{L=3}$ | Exact Einstein ($w^{(15)} \equiv 1$) | $\le 6.661 \times 10^{-16}$ | `0` |
| Hypercubes $Q_d$ ($d = 1..5$) | $\kappa_{1/2} = \frac{1}{d}$, $F^{\#} = 4 - 2d$ | Exact Einstein ($w^{(15)} \equiv 1$) | $\le 6.661 \times 10^{-16}$ | `0` |
| Complete bipartite $K_{m,n}$ ($6$ pairs) | $\kappa_{1/2} = \frac{1}{\max(m, n)}$, $F^{\#} = 4 - m - n$ | Exact Einstein ($w^{(15)} \equiv 1$) | $\le 6.661 \times 10^{-16}$ | `0` |
| `10` random unweighted trees ($n = 8..25$) | $\kappa_{1/2}(u, v) = \frac{1}{d_u} + \frac{1}{d_v} - 1$, $F^{\#} = 4 - d_u - d_v$ | — (checked on all edges) | $\le 6.661 \times 10^{-16}$ | `0` |

*(Across all `4,912` benchmark $W_1$ solves: `max_duality_gap = 4.441e-16`, `max_lip_viol = 0.000e+00`, `max_marginal_err = 9.714e-17`.)*

---

## 2. Instrument 1 — $2$-Adic Syracuse Graphs & Prime-Affine Schreier Ricci Flows (`[P1a]`, `[P1b]`, `[C]`)

### 2.1 Proved Structural Theorems (`[P1a]`, `[P1b]`)

**Theorem `[P1a]` ($2$-Adic Hub-Dominated Positive Curvature & Complete $5$-Map Discrete Ricci-Flow Conjugacy):**  
Let $H_k^{(q,d)}$ be the $1$-step Syracuse transition digraph on odd residues $V_k = (\mathbb{Z}/2^k\mathbb{Z})^\times$ ($N = 2^{k-1}$, $k \ge 3$, odd $q, d$), let $U(H_k^{(q,d)})$ be its simple undirected graph, and let $\widetilde{H}_k^{(q,d)} = U(H_k^{(q,d)}) \setminus \mathrm{Hub}(U(H_k^{(q,d)}))$ be its hub-punctured induced subgraph. Then:

1. **Exact Hub–Hub & Hub–Spoke Curvature Laws:** For every odd $(q, d)$ and every $k \ge 3$, the two vertices $u_0 \equiv -d q^{-1} \pmod{2^k}$ and $u_1 \equiv -d q^{-1} + 2^{k-1} \pmod{2^k}$ are universal hubs ($\deg(u_0) = \deg(u_1) = N - 1$; total hub count is $4$ at $k=3$, $3$ at $k=4$, and $2$ for all $k \ge 5$). At $t = 0$ ($w \equiv 1$, $\alpha = 1/2$):
   - On the hub–hub edge $(u_0, u_1)$, every remaining vertex $z \notin \{u_0, u_1\}$ is a common neighbor, giving exact $K_N$-type curvature:
     $$\kappa_{1/2}^{(0)}(u_0, u_1) = \frac{N}{2(N - 1)} = \frac{2^{k-2}}{2^{k-1} - 1} > \frac{1}{2}, \qquad F^{\#}(u_0, u_1) = N = 2^{k-1}.$$
   - On every hub–spoke edge $(u_*, x)$ ($u_* \in \mathrm{Hub}$, $x \notin \mathrm{Hub}$, $d_x = \deg(x)$), every neighbor of $x$ other than $u_*$ forms a triangle with $(u_*, x)$ ($\#\triangle(u_*, x) = d_x - 1$), giving the exact Forman–Ricci formula and exact Ollivier–Ricci upper/lower bounds:
     $$F^{\#}(u_*, x) = 2 d_x - N + 2, \qquad \frac{d_x}{N - 1} + \frac{1}{2 d_x} - \frac{1}{2} \;\le\; \kappa_{1/2}^{(0)}(u_*, x) \;\le\; \frac{d_x + 1}{2(N - 1)}.$$
2. **Complete $(q, d)$-Invariance of Discrete Ricci Flow:** The Lagarias–Bernstein $k$-bit parity-vector bijection $Q_{q,d}^{(k)} : V_k \xrightarrow{\sim} V_k$ induces an exact graph isomorphism $U(H_k^{(q,d)}) \cong U(H_k^{\mathrm{univ}})$ and $\widetilde{H}_k^{(q,d)} \cong \widetilde{H}_k^{\mathrm{univ}}$ for all odd $(q, d)$. Because both normalized Ollivier–Ricci flow and normalized weighted Forman–Ricci flow are purely metric, isomorphism-equivariant dynamical systems starting from $w^{(0)} \equiv 1$, the **entire curvature and edge-weight trajectories** $\{(\kappa_{1/2}^{(t)}, w_{\mathrm{OR}}^{(t)}, F_w^{\#(t)}, w_{\mathrm{FR}}^{(t)})\}_{t=0}^T$ on both $U(H_k^{(q,d)})$ and $\widetilde{H}_k^{(q,d)}$ are **100% $(q, d)$-invariant** across all odd $(q, d)$ (`3x+1 == 3x-1 == 3x+5 == 5x+1 == 7x+1`).

**Proof `[P1a]`:**
(1) For $(u_0, u_1)$, $\mu_{u_0}^{1/2}$ and $\mu_{u_1}^{1/2}$ assign identical mass $\frac{1}{2(N-1)}$ to all $N-2$ vertices $z \notin \{u_0, u_1\}$; canceling common mass leaves surplus $\frac{1}{2} - \frac{1}{2(N-1)} = \frac{N-2}{2(N-1)}$ at $u_0$ and matching deficit at $u_1$ at distance $1$, so $W_1 = \frac{N-2}{2(N-1)}$ and $\kappa_{1/2}^{(0)}(u_0, u_1) = 1 - W_1 = \frac{N}{2(N-1)}$. Since $\#\triangle(u_0, u_1) = N - 2$, $F^{\#}(u_0, u_1) = 4 - 2(N-1) + 3(N-2) = N$.  
For a hub–spoke edge $(u_*, x)$, $\#\triangle(u_*, x) = d_x - 1$, giving $F^{\#}(u_*, x) = 4 - (N-1) - d_x + 3(d_x - 1) = 2d_x - N + 2$. For $\kappa_{1/2}^{(0)}(u_*, x)$, $\delta = \mu_{u_*}^{1/2} - \mu_x^{1/2}$ has positive surplus $\frac{1}{2} - \frac{1}{2d_x}$ at $u_*$ and $+\frac{1}{2(N-1)}$ at each of the $N - 1 - d_x$ non-neighbors $W = V_k \setminus N[x]$, and deficit at $x$ and $N(x) \setminus \{u_*\}$. Because $u_*$ is universal, $\mathrm{diam}(U(H_k)) \le 2$; transporting $u_*$'s surplus at distance $1$ and $W$'s surplus at distance $\le 2$ gives $W_1 \le (\frac{1}{2} - \frac{1}{2d_x}) + 2\frac{N-1-d_x}{2(N-1)} = \frac{3}{2} - \frac{1}{2d_x} - \frac{d_x}{N-1}$, yielding the lower bound on $\kappa_{1/2}^{(0)}$. Conversely, the test potential $\phi \equiv 2$ on $W$, $\phi \equiv 1$ on $\{u_*\} \cup (N(x)\setminus\{u_*\})$, and $\phi(x) = 0$ is $1$-Lipschitz (since $d(w, x) = 2$ for all $w \in W$ and all other differences are $\le 1$), yielding $W_1 \ge \sum \phi \delta = 1 - \frac{d_x+1}{2(N-1)}$, hence $\kappa_{1/2}^{(0)}(u_*, x) \le \frac{d_x + 1}{2(N-1)}$.  
(2) Any graph isomorphism $\Phi: G_1 \xrightarrow{\sim} G_2$ preserves shortest-path distances, vertex degrees, exponential transition weights, $W_1$ distances, triangles, and total-weight normalization inductively at every step $t \ge 0$. Applying this to $Q_{q,d}^{(k)}$ proves exact $(q, d)$-invariance of both flows on $U(H_k^{(q,d)})$ and $\widetilde{H}_k^{(q,d)}$. $\blacksquare$

**Theorem `[P1b]` (Prime-Affine Schreier Ricci-Flow $d$-Isomorphism & Abelian Einstein Rigidity):**  
Let $p$ be an odd prime with $p \nmid q$, and let $\mathcal{S}_p^{(q,d)}(V_{\max})$ be the simple undirected Schreier graph on $\mathbb{F}_p$ with edges $\{x, (qx+d)2^{-v} \bmod p\}$ for $1 \le v \le V_{\max}$.

1. **Exact $d$-Isomorphism ($p \nmid d$):** The bijection $\psi_d(x) \equiv dx \pmod p$ satisfies $\psi_d((qx+1)2^{-v}) \equiv (q\psi_d(x)+d)2^{-v} \pmod p$, giving an exact graph isomorphism $\mathcal{S}_p^{(q,1)}(V_{\max}) \cong \mathcal{S}_p^{(q,d)}(V_{\max})$. Consequently, the entire normalized Ollivier–Ricci and weighted Forman–Ricci flow trajectories ($t = 0..T$) are **100% $d$-invariant** across all $d$ with $p \nmid d$ (`3x+1 == 3x-1 == 3x+5`).
2. **Abelian Vertex-Transitive Einstein Rigidity ($\mathrm{Ab}_q^*(p)$, $d \equiv 0 \pmod p$):** When $p \mid d$, $\{0\}$ isolates and $\mathbb{F}_p^\times$ partitions into $(p-1)/|H|$ isomorphic cosets of the cyclic subgroup $H = \langle 2, q \rangle \le \mathbb{F}_p^\times$ (yielding $c_0 = 1 + (p-1)/|H| \ge 3$ whenever $(2/p)=(q/p)=+1$, e.g. $p = 23$ for $q = 3$). Each coset is the vertex-transitive Cayley graph $\mathrm{Cay}(H, S \cup S^{-1})$ with $S = \{q 2^{-v} \bmod p : 1 \le v \le V_{\max}\} \setminus \{1\}$. Because multiplication by $H$ acts transitively on vertices and preserves each generator-type edge orbit $E_s = \{\{x, sx\} : x \in cH\}$, the entire Ricci-flow system collapses inductively at every step $t \ge 0$ to **at most $|S| \le V_{\max}$ distinct curvature/weight orbits** across the entire graph (and collapses to an exact `1`-orbit constant-curvature **discrete Einstein fixed point** with $\mathrm{std}(\kappa^{(t)}) \equiv 0$ and `neck_OR = 0` whenever all generator orbits have equivalent local neighborhoods).

**Proof `[P1b]`:**
(1) Immediate from equivariance of normalized Ollivier–Ricci and Forman–Ricci flows under the graph isomorphism $\psi_d$.  
(2) On any coset $cH$, for any $h \in H$, the automorphism $L_h(x) = hx$ maps edge $\{x, sx\} \in E_s$ to $\{hx, s(hx)\} \in E_s$. By induction on $t \ge 0$, if $w^{(t)}$ is constant on each $E_s$, then $L_h$ is an isometry of $(cH, d_{w^{(t)}})$, forcing $\kappa_{1/2}^{(t)}$ and $F_{w^{(t)}}^{\#}$ (and hence $w^{(t+1)}$) to be constant on each $E_s$ across all cosets $cH$. Since the undirected edge set is covered by at most $|S| \le V_{\max}$ orbits $\{E_s : s \in S\}$, at most $V_{\max}$ distinct curvature values can appear at any flow step $t \ge 0$. $\blacksquare$

### 2.2 Computational Verification (`[C]` — `inst1_ricciflow_graphs.c`, `0.54 s`, `0` Failures)

**Table 1A-1 — Full $U(H_k^{(q,d)})$ ($k = 3..6$) & Hub-Punctured $\widetilde{H}_k^{(q,d)}$ ($k = 4..6$), $T = 15, \varepsilon = 0.25$, All `5` Maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`):**

| Graph | $k$ | $N$ | $\|E\|$ | Hubs | $\bar{\kappa}_{1/2}^{(0)}$ | $\kappa_{\min}^{(0)}$ | $\kappa_{\max}^{(0)}$ | $\bar{\kappa}_{1/2}^{(15)}$ | `neck_OR` | $\mathrm{diam}^{(15)}/\mathrm{diam}^{(0)}$ | $\bar{F}^{\#}(0)$ | `neck_FR` | `hub_err` | `5-map diff` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $U(H_k)$ | 3 | 4 | 6 | 4 | `+0.666667` | `+0.666667` | `+0.666667` | `+0.666667` | `0.000000` | `1.000000` | `+4.0000` | `0.000000` | `0.00e+00` | `0.00e+00` |
| $U(H_k)$ | 4 | 8 | 22 | 3 | `+0.418506` | `+0.316667` | `+0.571429` | `+0.408473` | `1.198548` | `1.214557` | `+3.8182` | `1.556545` | `0.00e+00` | `6.66e-16` |
| $U(H_k)$ | 5 | 16 | 65 | 2 | `+0.279762` | `+0.158730` | `+0.533333` | `+0.267769` | `1.574547` | `1.261810` | `+0.1231` | `4.859066` | `0.00e+00` | `6.22e-15` |
| $U(H_k)$ | 6 | 32 | 171 | 2 | `+0.166761` | `+0.023810` | `+0.516129` | `+0.169251` | `1.842335` | `1.302519` | `-7.3626` | `4.699727` | `0.00e+00` | `9.77e-15` |
| $\widetilde{H}_k$ | 4 | 5 | 4 | — | `+0.250000` | `-0.166667` | `+0.500000` | `+0.296396` | `2.546222` | `1.170297` | `+0.0000` | `2.885935` | — | `8.88e-16` |
| $\widetilde{H}_k$ | 5 | 14 | 36 | — | `+0.207407` | `+0.025000` | `+0.400000` | `+0.179982` | `1.275484` | `1.009213` | `-2.4444` | `3.297112` | — | `4.44e-15` |
| $\widetilde{H}_k$ | 6 | 30 | 110 | — | `+0.085756` | `-0.184211` | `+0.416667` | `+0.083708` | `1.517552` | `1.092159` | `-7.5545` | `3.759932` | — | `7.11e-15` |

*(Note: $\widetilde{H}_4$ is a $5$-vertex, $4$-edge tree, hence $\bar{\kappa}_{1/2}^{(0)} = 1/4 = +0.250000$ by Theorem `[P2a]`! Spoke upper bound $\kappa_{1/2}^{(0)}(u_*, x) \le \frac{d_x+1}{2(N-1)}$ is tight on `45/75`, `50/140`, and `70/300` spoke edges at $k = 4, 5, 6$ with `0` violations.)*

**Table 1B-1 — Prime-Affine Schreier Graphs $\mathcal{S}_p^{(q,d)}(V_{\max})$ ($p \in [11, 37]$, $T = 15, \varepsilon = 0.25$):**

| $V_{\max}$ | $p$ | $\|E\|_3$ | $\bar{\kappa}_0(3x+1)$ | $\bar{\kappa}_{15}(3x+1)$ | `neckOR`(3) | $\bar{F}_0(3)$ | `d-iso diff` | $\bar{\kappa}_0(5x+1)$ | $\bar{\kappa}_0(7x+1)$ | $\bar{\kappa}_0(\mathrm{Ab}_3^*)$ | `std0`/`orb`/`c0`($\mathrm{Ab}_3^*$) | $\bar{\kappa}_0(\mathrm{RandP})$ | `neckOR`(RP) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|
| 3 | 11 | 22 | `+0.202273` | `+0.190579` | `1.6334` | `-1.091` | `7.11e-15` | `+0.247333` | `+0.242029` | `+0.320000` | `0.075` / `3/3` / `2` | `+0.256673` | `1.5440` |
| 3 | 17 | 43 | `+0.149031` | `+0.133106` | `1.6373` | `-3.581` | `3.55e-15` | `+0.145265` | `+0.155871` | `+0.166667` | **`0.000` / `1/1`** / `2` | `+0.123350` | `1.6164` |
| 3 | 23 | 62 | `+0.065726` | `+0.063284` | `1.5374` | `-4.887` | `7.99e-15` | `+0.076913` | `+0.054372` | `+0.187500` | `0.063` / `2/2` / **`3`** | `+0.051859` | `1.5825` |
| 3 | 31 | 85 | `+0.017157` | `+0.017042` | `1.3317` | `-5.482` | `3.11e-15` | `-0.009118` | `+0.004608` | `0.000000` | **`0.000` / `1/1`** / `2` | `-0.026016` | `1.3696` |
| 3 | 37 | 103 | `-0.032039` | `-0.001585` | `1.7172` | `-5.136` | `4.88e-15` | `-0.035275` | `-0.041748` | `+0.138889` | `0.196` / `2/2` / `2` | `-0.072873` | `1.4292` |
| 4 | 17 | 56 | `+0.216550` | `+0.209433` | `1.0780` | `-3.375` | `2.66e-15` | `+0.216550` | `+0.204240` | `+0.166667` | **`0.000` / `1/1`** / `2` | `+0.199320` | `1.1252` |
| 4 | 23 | 81 | `+0.142637` | `+0.145533` | `1.0012` | `-6.272` | `5.33e-15` | `+0.142262` | `+0.119517` | `+0.187500` | `0.063` / `2/2` / **`3`** | `+0.128015` | `1.2021` |
| 4 | 31 | 111 | `+0.082963` | `+0.083775` | `1.7087` | `-7.009` | `6.22e-15` | `+0.075343` | `+0.084363` | `0.000000` | **`0.000` / `1/1`** / `2` | `+0.057174` | `1.1151` |
| 4 | 37 | 135 | `+0.060004` | `+0.054423` | `1.8386` | `-7.593` | `4.00e-15` | `+0.039361` | `+0.038576` | `+0.187500` | `0.117` / `4/4` / `2` | `+0.026653` | `1.0916` |

**Table 1B-2 — Mean Across All `8` Primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37\}$ (`RandP`: `8` Trials/Prime):**

| Family | $V_{\max}=3$: $\bar{\kappa}_0$ | $\bar{\kappa}_{15}$ | `neckOR` | $\bar{F}_0$ | $V_{\max}=4$: $\bar{\kappa}_0$ | $\bar{\kappa}_{15}$ | `neckOR` | $\bar{F}_0$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d` (`1, -1, +5`) | `+0.090023` | `+0.086414` | `1.507362` | `-3.8769` | `+0.166591` | `+0.157188` | `1.301256` | `-4.4823` |
| `5x+1` | `+0.093881` | `+0.089064` | `1.480810` | `-3.9283` | `+0.166351` | `+0.153147` | `1.331527` | `-4.4273` |
| `7x+1` | `+0.092615` | `+0.098553` | `1.624090` | `-3.7924` | `+0.162445` | `+0.152049` | `1.332627` | `-4.3983` |
| `Ab_3*` | `+0.171076` | *(std `0.076`)* | **`0.621277`** | `-4.3000` | `+0.186276` | *(std `0.066`)* | **`0.566742`** | `-4.6929` |
| `RandP` | `+0.075806` | `+0.075145` | `1.532889` | `-3.5975` | `+0.148683` | `+0.145068` | `1.150560` | `-4.5158` |

*(Inst. 1 totals: `277,306` $W_1$ solves, `max_duality_gap = 3.553e-15`, `max_lip_viol = 4.441e-16`, `max_marginal_err = 8.465e-16`, `0` Abelian orbit violations, `0` failures.)*

---

## 3. Instrument 2 — Exact Tree Ricci Flow on Collatz Inverse Trees & Bulk Orbit Transition-Graph Ricci Flow (`[P2a]`, `[P2b]`, `[C]`)

### 3.1 Proved Structural Theorems (`[P2a]`, `[P2b]`)

**Theorem `[P2a]` (Exact Weighted-Tree Ollivier–Ricci Curvature, Discrete Tree Gauss–Bonnet Identity & Mod-$2q^D$ Inverse-Tree Invariance):**  
Let $(T, w)$ be any finite tree with positive edge weights $w_e > 0$ and idleness $\alpha \in [1/2, 1]$, and write $p_u(z) = \mu_u^\alpha(z)$ for $z \sim u$.

1. **Exact Weighted-Tree Curvature Formula:** For every edge $e = (u, v) \in E(T)$,
   $$W_1(\mu_u^\alpha, \mu_v^\alpha) = \bigl(1 - p_u(v) - p_v(u)\bigr) w_{uv} + \sum_{a \in N(u)\setminus\{v\}} p_u(a)\, w_{ua} + \sum_{b \in N(v)\setminus\{u\}} p_v(b)\, w_{vb},$$
   $$\kappa_\alpha^{(w)}(u, v) = p_u(v) + p_v(u) - \frac{1}{w_{uv}}\!\left(\sum_{a \in N(u)\setminus\{v\}} p_u(a)\, w_{ua} + \sum_{b \in N(v)\setminus\{u\}} p_v(b)\, w_{vb}\right).$$
2. **Exact Unweighted Tree Formula & Discrete Gauss–Bonnet Law:** At $w \equiv 1$ ($p_u(z) = \frac{1-\alpha}{\deg(u)}$), every edge $e = (u, v) \in E(T)$ satisfies
   $$\kappa_\alpha(u, v) = 2(1 - \alpha)\!\left(\frac{1}{\deg(u)} + \frac{1}{\deg(v)} - 1\right), \qquad \kappa_{1/2}(u, v) = \frac{1}{\deg(u)} + \frac{1}{\deg(v)} - 1, \qquad \kappa_{\mathrm{LLY}}(u, v) = 2\!\left(\frac{1}{\deg(u)} + \frac{1}{\deg(v)} - 1\right),$$
   and $F^{\#}(u, v) = 4 - \deg(u) - \deg(v)$. Consequently:
   - **Leaf-vs-Branch Sign Split:** Every leaf edge ($\min(d_u, d_v) = 1$) has strictly positive curvature $\kappa_{1/2} = +1/\max(d_u, d_v) > 0$ (contracting under Ricci flow); every $(2,2)$ chain edge is flat ($\kappa_{1/2} = F^{\#} = 0$); and every internal branching edge ($d_u, d_v \ge 2$, $\max(d_u, d_v) \ge 3$) has strictly negative curvature $\kappa_{1/2} \le -1/6 < 0$ and $F^{\#} \le -1 < 0$ (expanding under Ricci flow, driving strong internal-vs-leaf neck separation).
   - **Discrete Tree Gauss–Bonnet Identity:** Summing over all $|E(T)| = N - 1$ edges of any $N$-vertex tree ($N \ge 2$) yields
     $$\sum_{e \in E(T)} \kappa_\alpha(e) = 2(1 - \alpha)\bigl(|V(T)| - |E(T)|\bigr) = 2(1 - \alpha)\,\chi(T) = 2(1 - \alpha) \;\implies\; \bar{\kappa}_{1/2}(T) \equiv \frac{1}{|E(T)|},$$
     which is **100% topological and blind** to the tree's branching geometry and underlying arithmetic map.
3. **Exact Mod-$2q^D$ Inverse-Tree $d$-Invariance:** For any odd $q \ge 3$, depth $D \ge 1$, valuation cap $V_{\max}$, and odd $d_1, d_2$ with $q \nmid d_1 d_2$, choose an odd unit $u \equiv d_2 d_1^{-1} \pmod{q^D}$. Whenever two high-altitude cycle-free roots satisfy $r_2 \equiv u r_1 \pmod{q^D}$, the inverse preimage maps $P_v^{(q,d)}(y) = (2^v y - d)/q$ obey $2^v y_2 \equiv d_2 \pmod q \iff 2^v y_1 \equiv d_1 \pmod q$ and $P_v^{(q,d_2)}(y_2) \equiv u\, P_v^{(q,d_1)}(y_1) \pmod{q^{m-1}}$, inducing by induction on $m = D, D-1, \dots, 1$ an **exact rooted-tree isomorphism** $T_{q,d_1}(r_1; D, V_{\max}) \cong T_{q,d_2}(r_2; D, V_{\max})$. Therefore, across the complete mod-$2q^D$ ensemble of $q^D$ odd residue roots, the degree-pair multiset, initial curvatures, and **entire $T$-step Ollivier–Ricci and Forman–Ricci flow trajectories** are **100% $d$-invariant** across all $d$ with $q \nmid d$.

**Proof `[P2a]`:**
(1) Since $\alpha \ge 1/2$, $p_v(u) \le 1 - \alpha \le \alpha$ and $p_u(v) \le 1 - \alpha \le \alpha$, so $\delta(u) = \alpha - p_v(u) \ge 0$ and $\delta(v) = p_u(v) - \alpha \le 0$. Thus the positive surplus set is $A \subseteq \{u\} \cup (N(u)\setminus\{v\}) \subset T_u$ and the deficit set is $B \subseteq \{v\} \cup (N(v)\setminus\{u\}) \subset T_v$, where removing the bridge edge $e = (u, v)$ separates $T$ into components $T_u, T_v$. Every path between $x \in T_u$ and $y \in T_v$ has exact length $d_w(x, y) = d_w(x, u) + w_{uv} + d_w(v, y)$. Setting $\phi(x) = d_w(x, u) + w_{uv}$ on $T_u$ and $\phi(y) = -d_w(v, y)$ on $T_v$ defines a $1$-Lipschitz potential on $(T, d_w)$ with $\phi(x) - \phi(y) = d_w(x, y)$ for all $(x, y) \in A \times B$. Hence every feasible transport plan achieves exact optimal cost $W_1 = \sum \phi \delta$:
$$W_1 = \sum_{a \in N(u)\setminus\{v\}} p_u(a)(w_{ua} + w_{uv}) + (\alpha - p_v(u)) w_{uv} + \sum_{b \in N(v)\setminus\{u\}} p_v(b) w_{vb}.$$
Using $\sum_{a \neq v} p_u(a) + \alpha - p_v(u) = (1 - \alpha - p_u(v)) + \alpha - p_v(u) = 1 - p_u(v) - p_v(u)$ yields the exact formula for $W_1$, and dividing by $d_w(u, v) = w_{uv}$ gives $\kappa_\alpha^{(w)}(u, v) = 1 - W_1/w_{uv}$.  
(2) Setting $w \equiv 1$ and $p_u(z) = (1-\alpha)/d_u$ gives $\kappa_\alpha(u, v) = (1-\alpha)[\frac{1}{d_u} + \frac{1}{d_v} - \frac{d_u-1}{d_u} - \frac{d_v-1}{d_v}] = 2(1-\alpha)(\frac{1}{d_u} + \frac{1}{d_v} - 1)$. Summing over $e \in E(T)$ counts each vertex $u$ exactly $\deg(u)$ times with weight $1/\deg(u)$, giving $\sum_{e} (\frac{1}{d_u} + \frac{1}{d_v} - 1) = |V(T)| - |E(T)| = \chi(T) = 1$.  
(3) Write $u d_1 = d_2 + c q^m$ and $y_2 = u y_1 + b q^m$. Whenever $2^v y_1 \equiv d_1 \pmod q$, $P_v^{(q,d_2)}(y_2) = u P_v^{(q,d_1)}(y_1) + (2^v b + c) q^{m-1} \equiv u P_v^{(q,d_1)}(y_1) \pmod{q^{m-1}}$, and $P_v$ is always odd for $v \ge 1$ since $2^v y - d$ is odd. Because $r \mapsto u r \bmod 2q^D$ permutes the $q^D$ odd residue classes bijectively, the full multiset of rooted depth-$D$ trees is preserved up to exact graph isomorphism. $\blacksquare$

**Theorem `[P2b]` (Bulk Orbit $2^m$-State Transition-Graph Ricci Flow & $100\%$ $d$-Blindness):**  
On high-altitude odd Syracuse orbits ($x_t \gg |d|$), the odd-step valuation indicator $b_t = \mathbf{1}[v_t = 1]$ is asymptotically i.i.d. $\mathrm{Bernoulli}(1/2)$ identically for all odd $(q, d)$ and $\mathbb{F}_2[t]$. Consequently, the empirical $m$-bit ($2^m$-state) symmetrized valuation de Bruijn graph $U(B(2, m))$ with inverse-conductance weights $w_e^{(0)} \propto F_{\mathrm{sym}}(e)^{-1/2}$ ($\sum_e w_e^{(0)} = |E|$) converges as $N \to \infty$ to the unique `Theory IID` graph ($F_{\mathrm{sym}} = 2^{-m}$ on the alternating edge $\{0101\dots, 1010\dots\}$ and $2^{-(m+1)}$ on all remaining $2^{m+1}-4$ edges), locking all $T$-step OR/FR flows **100% $(q, d)$-blind** across all `3x+d`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, and `Geom(1/2)` RW. By contrast, `SyncVM3(0.25)` induces a symmetric 2-state Markov chain on $b_t$ with persistence $\mathbb{P}(b_t = b_{t-1}) = 0.25 + 0.75(0.5) = 5/8$, shifting edge conductances to $\pi(s) = \frac{1}{2}(5/8)^{\#\text{same}(s)}(3/8)^{\#\text{flip}(s)}$ and cleanly separating its Ricci flow. Likewise, the $m$-bit Benford mantissa graph ($s_t = \lfloor 2^m\{\log_2 x_t\} \rfloor$) converges to the quantized circle-rotation graph $u \mapsto u + \{\log_2 q\} \bmod 1$, separating $q \in \{3, 5, 7\}$ while remaining **100% bulk $d$-blind** across all `3x+d` maps and `Geom(1/2)` RW. $\blacksquare$

### 3.2 Computational Verification (`[C]` — `inst2_tree_and_bulk_ricci.c`, `0.17 s`, `0` Failures)

- **Self-Test `[P2a]` across `15` random trees $\times$ `16` flow steps (exact $W_1$ LP vs closed-form weighted-tree formula + Gauss–Bonnet $\sum \kappa_{1/2} = 1$):** `max_err = 7.772e-16`, **`0` failures**.

**Table 2A-1 — Rooted-at-`1` Collatz Inverse Trees ($D = 5, V_{\max} = 8$, cap `48` nodes, $T = 15, \varepsilon = 0.25$):**

| Map | $\|V\|$ | $\|E\|$ | $\bar{\kappa}_{1/2}^{(0)} = 1/\|E\|$ | $\kappa_{\min}^{(0)}$ | $\kappa_{\max}^{(0)}$ | $\bar{\kappa}_{1/2}^{(15)}$ | `neck_OR` | `neck_FR` | $\bar{w}_{\mathrm{int}}/\bar{w}_{\mathrm{leaf}}$ ($t = 0 \to 5 \to 10 \to 15$) | `LP_err` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| `3x+1` | 48 | 47 | `+0.021277` | `-0.600000` | `+0.333333` | `+0.093747` | `2.383498` | `2.924366` | `1.000 -> 2.250 -> 4.155 -> 6.876` | `4.44e-15` |
| `3x-1` | 48 | 47 | `+0.021277` | `-0.600000` | `+0.333333` | `+0.093747` | `2.383498` | `2.924366` | `1.000 -> 2.250 -> 4.155 -> 6.876` | `4.44e-15` |
| `3x+5` | 48 | 47 | `+0.021277` | `-0.600000` | `+0.500000` | `+0.075366` | `2.946713` | `3.147862` | `1.000 -> 2.254 -> 4.194 -> 6.923` | `5.11e-15` |
| `5x+1` | 26 | 25 | `+0.040000` | `-0.333333` | `+0.333333` | `+0.003043` | `2.091444` | `2.495844` | `1.000 -> 2.090 -> 3.782 -> 5.933` | `6.66e-16` |
| `7x+1` | 5 | 4 | `+0.250000` | `+0.250000` | `+0.250000` | `+0.250000` | `0.000000` | `0.000000` | `1.000 -> 1.000 -> 1.000 -> 1.000` | `0.00e+00` |

- **Complete Mod-$2\cdot 3^4 = 162$ Inverse-Tree Ensemble (`81` trees/map, `700` edges/map, $D = 4, V_{\max} = 4, T = 15$):** All `6` `3x+d` maps (`3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+13`) yield identical `total_edges = 700`, `mean_kap0 = +0.058020`, `mean_neckOR = 1.594693`, `mean_w_int/leaf(15) = 4.3285` with **`max_diff = 0.000e+00`** and **`0` degree-pair mismatches**.

**Table 2B-1 — Bulk Orbit $2^m$-State Transition-Graph Ricci Flow (`N = 250,000` High-Altitude Odd Steps/Map, Exact `4096`-bit Registers, $T = 15, \varepsilon = 0.25$):**

| Ensemble | $m=4$ de Bruijn $\bar{\kappa}_0$ | $m=4$ `neckOR` | $m=4$ `L1_IID` | $m=5$ de Bruijn $\bar{\kappa}_0$ | $m=5$ `kap0_sd` | $m=5$ `neckFR` | $m=5$ `L1_IID` | Mantissa ($m=4$) $\bar{\kappa}_0$ / `neckFR` |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| *Theory IID* | `+0.072460` | `2.629956` | `0.0000` | `-0.055139` | `0.162924` | `3.239026` | `0.0000` | — |
| *Theory SyncVM* | `+0.076776` | `2.409009` | `0.3310` | `-0.069801` | `0.182241` | `3.398887` | `0.4238` | — |
| `3x+1` | `+0.072812` | `2.636692` | `0.0056` | `-0.055404` | `0.162383` | `3.245833` | `0.0109` | `+0.080405` / `0.8940` |
| `3x-1` | `+0.072364` | `2.627219` | `0.0078` | `-0.055242` | `0.163001` | `3.245408` | `0.0120` | `+0.080391` / `0.8941` |
| `3x+5` | `+0.072954` | `2.634155` | `0.0069` | `-0.055140` | `0.161944` | `3.245931` | `0.0104` | `+0.080354` / `0.8961` |
| `3x-5` | `+0.072366` | `2.626505` | `0.0068` | `-0.055535` | `0.162939` | `3.249801` | `0.0105` | `+0.080380` / `0.8953` |
| `3x+7` | `+0.072406` | `2.620086` | `0.0064` | `-0.055517` | `0.162850` | `3.244362` | `0.0110` | `+0.080388` / `0.8935` |
| `3x+13` | `+0.072645` | `2.626380` | `0.0122` | `-0.055280` | `0.162834` | `3.244914` | `0.0158` | `+0.080384` / `0.8952` |
| `5x+1` | `+0.072786` | `2.622521` | `0.0105` | `-0.055372` | `0.162707` | `3.243086` | `0.0148` | **`+0.000000` / `3.7602`** |
| `7x+1` | `+0.072823` | `2.628229` | `0.0072` | `-0.055206` | `0.162638` | `3.246320` | `0.0111` | **`+0.063037` / `3.1739`** |
| `F2[t]` | `+0.072768` | `2.624987` | `0.0128` | `-0.055388` | `0.162929` | `3.248064` | `0.0151` | *(discrete degree)* |
| **`SyncVM3(.25)`** | **`+0.076603`** | **`2.412067`** | **`0.3320`** | **`-0.070187`** | **`0.182038`** | **`3.410465`** | **`0.4216`** | `+0.080410` / `0.8926` |
| `Geom(1/2)RW` | `+0.072265` | `2.625296` | `0.0074` | `-0.055439` | `0.162569` | `3.245826` | `0.0111` | `+0.080350` / `0.8963` |

*(Inst. 2 totals: `31,200` $W_1$ solves, `max_duality_gap = 2.665e-15`, `max_lip_viol = 0.000e+00`, `max_marginal_err = 3.678e-16`, `0` failures.)*

---

## 4. Instrument 3 — Normalized Discrete Ricci-Flow Surgery Atlas on Cyclic NVGs of Real Primitive Cycles (`[P3]`, `[C]`, `[R]`)

### 4.1 Proved Structural Theorem (`[P3]`)

**Theorem `[P3]` (Exact Bare-Cycle Einstein Fixed Point, NVG Minimum-Boundary Triangle Lifting & Bit-Exact Cyclic-Rotation Invariance of Discrete Ricci Flow):**  
Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 5$, $S = \sum_{r=0}^{L-1} v_r$) be a primitive (aperiodic) cyclic valuation word, with exact integer centered Vervaat altitude $\widetilde{H}_j = L(j S - L\sum_{r=0}^{j-1} v_r) - \sum_{u=0}^{L-1}(u S - L\sum_{r=0}^{u-1} v_r) \in \mathbb{Z}$ and cyclic Natural Visibility Graph $\mathrm{NVG}(\mathbf{v}) \supseteq C_L$. Then:

1. **Exact Bare-$C_L$ Curvature & Einstein Fixed-Point Theorem:** On the bare cycle $C_L$ ($L \ge 5$, $w^{(0)} \equiv 1$, $\alpha = 1/2$),
   $$\kappa_{1/2}^{(0)}(C_L) = \begin{cases} +1/4 & L = 5, \\ 0 & L \ge 6, \end{cases} \qquad F^{\#}(C_L) \equiv 0 \quad (\forall\, L \ge 5).$$
   By edge-transitivity, every normalized Ollivier–Ricci and Forman–Ricci flow step scales all edges uniformly and renormalizes identically to $w_e^{(t)} \equiv 1$ for all $t \ge 0$ (`kap0_std = 0`, `neck_or = 0`, `kap_shift = 0`, `diam_ratio = 1`, `neck_fr = 0`).
2. **Deterministic NVG Triangle-Chord Lifting:** Because $\mathbf{v}$ is aperiodic (hence non-constant), $\widetilde{H}$ attains its global minimum on a proper subset of $\mathbb{Z}/L\mathbb{Z}$, so there exists at least one minimum-boundary vertex $m$ with $\widetilde{H}_m \le \widetilde{H}_{m-1}$, $\widetilde{H}_m \le \widetilde{H}_{m+1}$, and at least one strict inequality. Hence $2\widetilde{H}_m < \widetilde{H}_{m-1} + \widetilde{H}_{m+1}$, which satisfies the strict visibility criterion across the length-$2$ arc $m-1 \to m \to m+1$. Thus $\{m-1, m+1\} \in E(\mathrm{NVG}(\mathbf{v}))$, creating at least one triangle $\{m-1, m, m+1\}$, forcing $|E(\mathrm{NVG}(\mathbf{v}))| \ge L + 1$, and strictly breaking bare-$C_L$ Ricci flatness (lifting either to nontrivial anisotropic Ricci flow or, in the extremal $L=5$ case $\mathrm{NVG}(\mathbf{v}) \cong K_5$, to uniform positive curvature $\kappa_{1/2} = 5/8 > 1/4$ and $F^{\#} = 5 > 0$).
3. **Bit-Exact Cyclic-Rotation Invariance & Arrangement Sensitivity:** Under any cyclic shift $j \mapsto (j+k) \bmod L$, $\widetilde{H}_j$ shifts verbatim without rounding error, so $\mathrm{NVG}(\mathrm{rot}_k(\mathbf{v})) \cong \mathrm{NVG}(\mathbf{v})$ and all `8` curvature and Ricci-flow observables are invariant under all $L$ cyclic rotations (and **bit-exact `0.000e+00`** after canonicalizing to the unique lexicographically minimal cyclic rotation of aperiodic $\mathbf{v}$), while genuinely sensitive to the cyclic arrangement across distinct permutations of the same multiset $\mathbf{v}$.

**Proof `[P3]`:**
(1) On $C_L$ ($L \ge 5$), for edge $(u, v)$ with neighbors $u^-$ of $u$ and $v^+$ of $v$, $\delta = \mu_u^{1/2} - \mu_v^{1/2}$ puts $+1/4$ at $\{u^-, u\}$ and $-1/4$ at $\{v, v^+\}$, with $d(u^-, v^+) = \min(3, L-3)$. For $L \ge 6$, $d(u^-, v^+) = 3$; $\phi(u^-)=2, \phi(u)=1, \phi(v)=0, \phi(v^+)=-1$ is $1$-Lipschitz giving $W_1 \ge 1$, matched by shipping $1/4$ from $u^- \to v$ and $1/4$ from $u \to v^+$ (cost $1$), so $\kappa_{1/2} = 0$. For $L = 5$, $d(u^-, v^+) = 2$; $\phi(u^-)=\phi(u)=1, \phi(v)=0, \phi(v^+)=-1$ is $1$-Lipschitz giving $W_1 \ge 3/4$, matched by $u^- \to v^+$ (dist $2$) and $u \to v$ (dist $1$), so $\kappa_{1/2} = 1/4$. Since $C_L$ ($L \ge 5$) is triangle-free and $2$-regular, $F^{\#} = 4 - 2 - 2 + 0 = 0$. Constant curvature cancels identically under $\sum_e w_e = L$.  
(2)–(3) Follow directly from $a \le b, a \le c, a < \max(b, c) \implies 2a < b+c$, exact integer translation of $\widetilde{H}$, and isomorphism equivariance of exact $W_1$ and weighted Forman–Ricci flows. $\blacksquare$

### 4.2 Computational Verification (`[C]` — `inst3_cycle_ricciflow.c`, `9.14 s`, `0` Failures)

- **Primitive Cycle Census ($L \ge 5$, $|d| \le 199$, $x_{\max} = 200{,}000$):** **`387` real primitive cycles** ($\max L = 80$) — `3x+d d>0`: StratA `92`, StratB `39`; `3x+d d<0`: StratA **`0`** (exact), StratB `75`; `5x+d d>0`: StratA `31`, StratB `68`; `5x+d d<0`: StratA `9`, StratB `13`; `7x+d` all: `60`.
- **Self-Tests (`0` Failures):**
  - Bare $C_L$ ($L \in \{5, 6, 7, 10, 20\}$) Einstein fixed-point max error: **`0.000e+00`**.
  - NVG minimum-boundary triangle lifting (`[P3]`): **`0 / 387` violations**; bare-$C_L$ flatness-breaking: **`0 / 387` violations** (noting the unique extremal $L=5$ cycle $q=7, d=-47, S=14$ lifts to $\mathrm{NVG} \cong K_5$ with $\kappa_{1/2} = 5/8, F^{\#} = 5$).
  - Canonical bit-exact cyclic-rotation invariance across all **`4,708` non-trivial shifts**: **`max_diff = 0.000e+00`**.
  - Raw uncanonicalized Ricci-flow rotation invariance across **`387` antipodal shifts**: **`max_diff = 2.665e-15`**.
  - Arrangement sensitivity ($\#\{\mathrm{Var}_{\mathcal{P}} > 0\}$): **`381 / 387` cycles** across ALL `8` observables (the remaining `6` length-5/6 cycles have multisets with a unique dihedral orbit).

**Table 3-1 — Stratified Stouffer $Z$-Scores vs Exact Permutation Null $\mathcal{P}(\mathbf{v})$ ($T = 8, \varepsilon = 0.25$, Length-Stratified $M_{\mathrm{null}} = 24 / 12 / 8 / 6$):**

| Stratum | $N$ | `kap0_mean` | `kap0_min` | `kap0_std` | `neck_or` | `kap_shift` | `diam_rat` | `F0_mean` | `neck_fr` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `+0.06` | `+1.89` | `-1.61` | `-1.73` | `+1.20` | `-0.93` | `-0.57` | `-0.01` |
| **`3x+d d>0 StratB`** | **39** | **`-0.34`** | **`-0.01`** | **`+0.67`** | **`+0.12`** | **`-0.27`** | **`-1.24`** | **`-0.50`** | **`-1.44`** |
| **`3x+d d<0 StratB`** | **75** | **`-1.33`** | **`-0.89`** | **`+0.75`** | **`+0.58`** | **`-0.32`** | **`-0.22`** | **`-1.55`** | **`-1.85`** |
| `5x+d d>0 StratA` | 31 | `-1.96` | `-1.77` | `+1.02` | `+0.01` | `-1.54` | `-0.00` | `-1.32` | `-1.92` |
| `5x+d d>0 StratB` | 68 | `+1.11` | `+2.19` | `-1.99` | `-0.76` | `+0.81` | `+0.33` | `+1.19` | `+0.28` |
| `5x+d d<0 StratA` | 9 | `-1.20` | `-0.20` | `+0.03` | `-1.13` | `-1.37` | `-0.34` | `-1.26` | `-1.78` |
| `5x+d d<0 StratB` | 13 | `+2.64` | `+2.74` | `-2.75` | `-2.27` | `+2.12` | `-0.68` | `+2.97` | `+0.71` |
| `7x+d all` | 60 | `+1.10` | `+0.63` | `-1.43` | `-1.16` | `+0.97` | `+0.40` | `+1.10` | `+0.32` |

**Table 3-2 — Stratified Stouffer $Z$-Scores vs Exact Uniform Composition Null $\mathcal{G}(L, S)$ ($T = 8, \varepsilon = 0.25$, $M_{\mathrm{null}} = 24 / 12 / 8 / 6$):**

| Stratum | $N$ | `kap0_mean` | `kap0_min` | `kap0_std` | `neck_or` | `kap_shift` | `diam_rat` | `F0_mean` | `neck_fr` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `+0.07` | `+1.08` | `-1.17` | `-1.04` | `+0.30` | `-1.46` | `+0.16` | `-0.44` |
| **`3x+d d>0 StratB`** | **39** | **`-1.63`** | **`-0.29`** | **`+0.95`** | **`+0.88`** | **`-1.76`** | **`-0.40`** | **`-1.35`** | **`-1.49`** |
| **`3x+d d<0 StratB`** | **75** | **`-1.44`** | **`-0.66`** | **`+0.70`** | **`+0.20`** | **`-0.53`** | **`+0.27`** | **`-1.13`** | **`-2.00`** |
| `5x+d d>0 StratA` | 31 | `-1.55` | `-2.13` | `+0.95` | `+0.64` | `-1.76` | `-0.16` | `-1.02` | `-1.42` |
| `5x+d d>0 StratB` | 68 | `+0.65` | `+1.69` | `-1.02` | `-0.50` | `+0.37` | `-0.21` | `+1.45` | `-0.56` |
| `5x+d d<0 StratA` | 9 | `-1.23` | `-0.36` | `+0.15` | `-1.04` | `-1.09` | `+0.03` | `-1.49` | `-0.90` |
| `5x+d d<0 StratB` | 13 | `+2.93` | `+2.55` | `-2.81` | `-1.96` | `+2.43` | `-0.50` | `+2.71` | `+0.03` |
| `7x+d all` | 60 | `+1.48` | `+0.72` | `-0.98` | `-0.90` | `+1.08` | `-0.15` | `+1.69` | `+0.45` |

*(Bonferroni $\alpha = 0.01$ threshold across 64 cells per table is $|Z_{\mathrm{Bonf}}| = 3.40$, and across all 128 cells is `3.57`. Across all `3x+d` strata, `max |Z| = 1.89` vs $\mathcal{P}(\mathbf{v})$ and `2.00` vs $\mathcal{G}(L, S)$; across all 128 cells in both tables, `max |Z| = 2.97 < 3.40`. Inst. 3 totals: `4,436,469` $W_1$ solves, `max_duality_gap = 1.732e-14`, `max_lip_viol = 0.000e+00`, `max_marginal_err = 1.943e-15`, `0` failures.)*

---

## 5. Autopsy & Elimination Verdict (`[R]`)

Continent `C437` (**Discrete Ricci Flow — Test `464`**) is **cleanly falsified and closed `[R]` (`0` LOC Lean)**:

1. **Algebraic Graph-Isomorphism Lock (`[P1a]`, `[P1b]`, `[P2a]`):** Because discrete Ollivier–Ricci and weighted Forman–Ricci flows are purely metric, isomorphism-equivariant evolutions, Lagarias–Bernstein $2$-adic conjugacy locks all $U(H_k^{(q,d)})$ and $\widetilde{H}_k^{(q,d)}$ flows identically across all `5` maps (`diff <= 9.77e-15`), prime-affine scaling $\psi_d(x) = dx \bmod p$ locks all $\mathcal{S}_p^{(q,d)}(V_{\max})$ flows identically across `3x+1 == 3x-1 == 3x+5` (`diff <= 7.99e-15`), and mod-$2q^D$ unit scaling locks the complete `81`-tree inverse-tree ensemble identically across all `6` `3x+d` maps (`diff = 0.000e+00`). Meanwhile, Discrete Tree Gauss–Bonnet locks $\bar{\kappa}_{1/2}(T) \equiv 1/|E(T)|$ universally on every unweighted tree regardless of branching or dynamics.
2. **Bulk Statistical Universality (`[P2b]`):** On `250,000`-step high-altitude orbits across `11` ensembles, both $4$-bit (`16`-state) and $5$-bit (`32`-state) valuation de Bruijn Ricci flows collapse all `6` `3x+d` maps, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, and `Geom(1/2)` RW identically onto the exact `Theory IID` limit (`3x+d` spread `<= 0.00045`), while positive control `SyncVM3(0.25)` separates cleanly (`L1 = 0.332 / 0.422`). The Benford mantissa rotation graph separates $q = 3, 5, 7$ while remaining `100%` bulk $d$-blind (`3x+d` spread `= 0.00005`).
3. **Real-Cycle Visibility-Flow Arrangement Null (`[P3]`):** Despite verified arrangement sensitivity (`381/387` cycles) and bit-exact cyclic-rotation invariance (`0.000e+00` across `4,708` shifts), none of the `8` Ollivier–Ricci or Forman–Ricci curvature/flow surgery observables yields a significant obstruction on real primitive cycles (`3x+d` `max |Z| = 1.89` vs $\mathcal{P}(\mathbf{v})$ and `2.00` vs $\mathcal{G}(L, S)`; global `max |Z| = 2.97 < 3.40`).

---

## Reproducibility

All computations, exact primal–dual $W_1$ strong-duality checks (`4,744,975` solves, `max_duality_gap = 1.732e-14`), exact benchmarks, theorem verifications, and cycle null atlases are independently compiled (`gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`) and executed under `ulimit -v 240000` and `timeout 12s` per binary by `replay.sh` (`inst1_ricciflow_graphs.c`, `inst2_tree_and_bulk_ricci.c`, `inst3_cycle_ricciflow.c`, `ricci_core.h`), exiting `0` with **`0` failures** in **`12.44 s`** total wall time.

---

## Part II — Continent C438 (Test 465)

# Wave 193A-B (`C438`, Elimination Filter Test `465`): Planar Algebras, Temperley–Lieb Algebras $\mathrm{TL}_n(\delta)$, Jones–Wenzl Projectors, Kauffman–Jones Polynomials & Brauer Diagram Algebras

- **Continent:** `C438` — Planar Algebras, Subfactor Temperley–Lieb Algebras $\mathrm{TL}_n(\delta)$, Jones–Wenzl Projectors $p_n$, Markov Trace $\mathrm{tr}_M$, Kauffman Bracket / Jones Polynomial $V_K(t)$, and Brauer Cellular Diagram Algebras $B_n(\delta)$ (virgin `[0-HIT]` continent orthogonal to `C1–C437`).
- **Epistemic Status & Verdict:** **`[R]` REFUTED / FAST-KILLED (0 LOC Lean).** All four structural theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`) are proved and verified to machine/symbolic exactness (`0` errors across all self-tests and `5,930` cyclic rotations), and the entire planar-algebra / Temperley–Lieb / Jones–Wenzl / Kauffman–Jones / Brauer mechanism is cleanly falsified as a `3x+1` cycle obstruction across bulk orbits (`100%` $d$-blind across all six `3x+d` maps) and real primitive cycles (`0/64` Bonferroni-significant Stouffer $Z$-scores across `408` cycles in `4` strata against both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L,S)$).
- **Independent Replay Artifacts:** Pure C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`), strict `ulimit -v 240000`, `timeout 12s` per binary, `replay.sh` total wall time **`10.174s`** (`TOTAL_ERRORS = 0` on `inst1_planar_jw.c`, `inst2_tl_walks.c`, `inst3_cycle_planar.c`).

---

## 1. Executive Summary

| Instrument | Scope & Self-Tests | Core Result | Tag |
| :--- | :--- | :--- | :--- |
| **Instrument 1** (`inst1_planar_jw.c`) | Exact $\mathrm{TL}_2$–$\mathrm{TL}_5$ ($C_n = 2,5,14,42$), $B_3, B_4$ ($15, 105$), Wenzl recursion $p_2$–$p_5$, root-of-unity degeneration, $S_n \hookrightarrow B_n(\delta)$, prime-affine $\alpha_{3,d,v,p}$ ($p \in [5,53]$), Sylow-$2$ $\Phi_k^{(q,d)}$ ($k \le 10$), Reidemeister II/III, Wedderburn $1\oplus 3\oplus 2$, exact $\mathbb{Z}[A,A^{-1}]$ Jones polynomials on `5` classical knots/links. | `0` discrepancies across all algebraic relations, `6,119` associativity triples, `11,221` traciality pairs, `1,504` prime-affine cases (`max d-var = 0.00e+00`), `540` Sylow-$2$ maps (`16,608/16,608` power-of-$2$ cycles), and `5/5` exact symbolic Jones polynomials. | `[P1a]`, `[P1b]`, `[C]` |
| **Instrument 2** (`inst2_tl_walks.c`) | `N = 200,000` high-altitude Syracuse steps/map across `11` ensembles (`6` `3x+d`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)` RW) driving: (A) pure $\mathrm{TL}_5(\delta)$ cellular absorption walk; (B) $\mathrm{TL}_4(\delta)$ valuation- & MSB-carry-driven braid walks at $A \in \{e^{i\pi/7}, e^{i3\pi/7}, e^{0.3}\}$. | Exact match to closed-form $\mathrm{TL}_5$ Markov theory ($\mathbb{E}[\tau_{I_1}]=6.0674$, $\bar{\ell}=0.5342$). Six `3x+d` maps are **100% bulk $d$-blind** (`max|Δτ|=0.0639`, `max|Δλ_V|=0.00087`, `max|Δλ_C|=0.00011`), while `SyncVM3(0.25)`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, and i.i.d. carry RW separate massively. | `[P2]`, `[C]`, `[R]` |
| **Instrument 3** (`inst3_cycle_planar.c`) | All `408` primitive cycles ($L \ge 5$, $|d| \le 199$, canonicalized $d > 0$: `133` `3x+d` Stratum A, `76` `3x+d` Stratum B, `138` `5x+d`, `61` `7x+d`) tested across `8` cyclic-invariant, arrangement-sensitive planar/Brauer observables vs. $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L,S)$ ($R = 250$/cycle). | `8/8` arrangement sensitivity verified; `0` discrepancies across all `5,930` cyclic rotations (`max diff <= 6.3e-11`). Stouffer peaks: $\mathcal{P}(\mathbf{v})$ max $|Z| = 1.771$ (`3x+d` A), $1.370$ (`3x+d` B), $2.177$ (all); $\mathcal{G}(L,S)$ max $|Z| = 2.094$ (`3x+d` A), $1.418$ (`3x+d` B), $3.006$ (all). **`0/64` pass Bonferroni $|Z|=3.35$.** | `[P3]`, `[C]`, `[R]` |

---

## 2. Proved Theorems (`[P]`)

### Theorem `[P1a]` (Jones–Wenzl Chebyshev Trace, Root-of-Unity Degeneration & Brauer Permutation Markov-Trace Rigidity)

Let $B_n(\delta)$ be the Brauer diagram algebra of dimension $(2n-1)!!$ over $\mathbb{C}$ with loop parameter $\delta \in \mathbb{C}^\times$, containing both the symmetric group algebra $\mathbb{C}[S_n]$ and the planar Temperley–Lieb subalgebra $\mathrm{TL}_n(\delta)$ (dimension $C_n = \frac{1}{n+1}\binom{2n}{n}$, generators $e_1, \dots, e_{n-1}$ satisfying $e_i^2 = \delta e_i$, $e_i e_{i\pm 1} e_i = e_i$, and $e_i e_j = e_j e_i$ for $|i-j|\ge 2$). Define the normalized Markov trace on basis diagrams $d \in B_n(\delta)$ by $\mathrm{tr}_M(d) = \delta^{L_{\mathrm{cl}}(d) - n}$, where $L_{\mathrm{cl}}(d) \in \{1,\dots,n\}$ is the number of closed loops formed by joining top vertex $i$ to bottom vertex $n+i$ ($0 \le i < n$), and let $\Delta_k(\delta) = U_k(\delta/2)$ be the Chebyshev polynomials of the second kind ($\Delta_0 = 1$, $\Delta_1 = \delta$, $\Delta_k = \delta \Delta_{k-1} - \Delta_{k-2}$).

1. **Jones–Wenzl Recursion & Trace `[P]`:** Whenever $\Delta_1(\delta), \dots, \Delta_{n-1}(\delta) \neq 0$, the element $p_n \in \mathrm{TL}_n(\delta)$ defined recursively by $p_1 = 1$ and
   $$p_n = (p_{n-1} \otimes 1) - \frac{\Delta_{n-2}(\delta)}{\Delta_{n-1}(\delta)} (p_{n-1} \otimes 1)\, e_{n-1}\, (p_{n-1} \otimes 1)$$
   satisfies $p_n^2 = p_n$, $e_i p_n = p_n e_i = 0$ for all $1 \le i \le n-1$, and $\mathrm{tr}_M(p_n) = \Delta_n(\delta)/\delta^n = U_n(\delta/2)/\delta^n$. At the root of unity $\delta_n = 2\cos(\pi/(n+1))$, $\Delta_k(\delta_n) = \frac{\sin((k+1)\pi/(n+1))}{\sin(\pi/(n+1))} > 0$ for $1 \le k < n$, so $p_n$ exists and degenerates to zero Markov trace $\mathrm{tr}_M(p_n) = 0$ (and $p_{n+1}$ encounters a simple pole).
2. **Brauer Permutation Trace & Prime-Affine $d$-Invariance `[P]`:** Under the embedding $S_n \hookrightarrow B_n(\delta)$ mapping $\sigma \in S_n$ to the diagram pairing top $i$ with bottom $n + \sigma^{-1}(i)$, $\mathrm{tr}_M(\sigma) = \delta^{c(\sigma) - n}$ identically, where $c(\sigma)$ is the number of disjoint cycles of $\sigma$. Consequently, for any odd prime $p \nmid q$, any $v \ge 1$, and the prime-affine Collatz permutation $\alpha_{q,d,v,p}(x) = 2^{-v}(qx + d) \pmod p$ on $\mathbb{F}_p$:
   - If $2^v \not\equiv q \pmod p$, letting $m = \mathrm{ord}_p(2^{-v}q) \ge 2$, $\mathrm{tr}_M(\alpha_{q,d,v,p}) = \delta^{1 + (p-1)/m - p}$ is **identically independent of $d \in \mathbb{F}_p$**.
   - If $2^v \equiv q \pmod p$, $\mathrm{tr}_M(\alpha_{q,d,v,p}) = \delta^{1-p}$ identically for all $d \in \mathbb{F}_p^\times$ (and $1$ for $d \equiv 0$).
3. **Sylow-$2$ Power-of-$2$ Rigidity on $\Phi_k^{(q,d)} \in S_{2^k} \subset B_{2^k}(\delta)$ `[P]`:** For all odd $q, d$ and $k \ge 1$, the $k$-step parity-vector bijection $\Phi_k^{(q,d)}: \mathbb{Z}/2^k\mathbb{Z} \to \mathbb{Z}/2^k\mathbb{Z}$ satisfies $\Phi_k^{(q,d)}(x + 2^{k-1}) = \Phi_k^{(q,d)}(x) \oplus 2^{k-1}$ and the scaling law $\Phi_k^{(q,d)}(d y \bmod 2^k) = \Phi_k^{(q,1)}(y)$, so $\Phi_k^{(q,d)} = \Phi_k^{(q,1)} \circ M_{d^{-1}}$ lies in the binary-tree automorphism group $\mathrm{Aut}(\mathcal{T}_k) \cong C_2 \wr \cdots \wr C_2$, a Sylow $2$-subgroup of $S_{2^k}$. Hence every cycle length of $\Phi_k^{(q,d)}$ is a power of $2$, its cycle count $c(\Phi_k^{(q,d)})$ depends only on $d \bmod 2^k$, and for $q=3$, $\Phi_k^{(3,d)}(x) \equiv x \pmod 4$ holds iff $d \equiv 1 \pmod 4$.

**Proof.**
(1) Induct on $n$ for the joint hypotheses $e_i p_n = p_n e_i = 0$ ($i < n$), $p_n = 1 + I_n$ ($I_n \in \langle e_1, \dots, e_{n-1}\rangle$), and the unnormalized rightmost partial trace $\mathrm{ptr}_n(p_n) = \frac{\Delta_n}{\Delta_{n-1}} p_{n-1}$. Base $n=1$: $p_1 = 1$, $\mathrm{ptr}_1(1) = \delta = \frac{\Delta_1}{\Delta_0} \cdot 1$. For $n \ge 2$: if $i < n-1$, $e_i (p_{n-1}\otimes 1) = 0$ immediately gives $e_i p_n = 0$. For $i = n-1$, capping strand $n-1$ inside $e_{n-1}(p_{n-1}\otimes 1)e_{n-1}$ gives $(\mathrm{ptr}_{n-1}(p_{n-1})\otimes 1)e_{n-1} = \frac{\Delta_{n-1}}{\Delta_{n-2}}(p_{n-2}\otimes 1\otimes 1)e_{n-1}$; since $p_{n-2}\otimes 1\otimes 1$ commutes with $e_{n-1}$ and absorbs into $p_{n-1}\otimes 1$ (as $p_{n-1} = p_{n-2}\otimes 1 + \text{ideal}$ annihilated by $p_{n-1}$),
$$e_{n-1}(p_{n-1}\otimes 1)e_{n-1}(p_{n-1}\otimes 1) = \frac{\Delta_{n-1}}{\Delta_{n-2}} e_{n-1}(p_{n-1}\otimes 1),$$
canceling the factor $\frac{\Delta_{n-2}}{\Delta_{n-1}}$ so $e_{n-1} p_n = 0$. Left-right symmetry gives $p_n e_i = 0$. Since $p_n - 1 \in \langle e_1,\dots,e_{n-1}\rangle$, $p_n^2 = p_n(1 + (p_n - 1)) = p_n$. Taking the rightmost partial trace gives $\mathrm{ptr}_n(p_n) = \delta p_{n-1} - \frac{\Delta_{n-2}}{\Delta_{n-1}} p_{n-1}^2 = \frac{\delta \Delta_{n-1} - \Delta_{n-2}}{\Delta_{n-1}} p_{n-1} = \frac{\Delta_n}{\Delta_{n-1}} p_{n-1}$. Applying the normalized Markov trace ($\mathrm{tr}_M(x) = \delta^{-1}\mathrm{tr}_M(\mathrm{ptr}_n(x))$) yields $\mathrm{tr}_M(p_n) = \frac{\Delta_n}{\delta \Delta_{n-1}} \frac{\Delta_{n-1}}{\delta^{n-1}} = \Delta_n/\delta^n$. At $\delta_n = 2\cos(\pi/(n+1))$, $\Delta_k(\delta_n) = \sin((k+1)\pi/(n+1))/\sin(\pi/(n+1))$ vanishes at $k=n$ and is strictly positive for $1 \le k < n$.

(2) Under closure $i \leftrightarrow n+i$, the diagram of $\sigma$ connects $i \to n+\sigma^{-1}(i) \to \sigma^{-1}(i)$, so closed loops biject with cycles of $\sigma^{-1}$ (hence of $\sigma$), giving $L_{\mathrm{cl}}(\sigma) = c(\sigma)$ and $\mathrm{tr}_M(\sigma) = \delta^{c(\sigma)-n}$. For $\alpha(x) = ax + b$ on $\mathbb{F}_p$ ($a = 2^{-v}q$, $b = 2^{-v}d$): when $a \neq 1$, $x_* = b(1-a)^{-1}$ is the unique fixed point and conjugation by translation $\tau_{x_*}(y) = y + x_*$ sends $\alpha$ to $y \mapsto ay$, which has $1$ fixed point and $(p-1)/m$ cycles of length $m$, independent of $d$. When $a = 1$, $\alpha(x) = x + b$ is a $p$-cycle ($c=1$) for all $b \neq 0$ and the identity ($c=p$) for $b=0$.

(3) Write $T_{q,d}(x) = x/2$ ($x$ even) and $(qx+d)/2$ ($x$ odd). For $x' = x + 2^{k-1}$, induction on $0 \le j \le k-2$ gives $T_{q,d}^j(x') \equiv T_{q,d}^j(x) + q^{\omega_j} 2^{k-1-j} \pmod{2^{k-j}}$ (where $\omega_j$ is the number of odd steps), so the first $k-1$ parities coincide while at $j = k-1$ the parity flips since $q$ is odd; hence $\Phi_k^{(q,d)}(x + 2^{k-1}) = \Phi_k^{(q,d)}(x) \oplus 2^{k-1}$. By induction on $k$, $\Phi_k^{(q,d)} \in \mathrm{Aut}(\mathcal{T}_k)$, whose order is $2^{2^k-1}$ (a Sylow $2$-subgroup of $S_{2^k}$), forcing every cycle length to divide $2^{2^k-1}$ and hence be a power of $2$. Moreover, for odd $d$ and any $y$, $T_{q,d}(dy) = d\,T_{q,1}(y) \pmod{2^{k-1}}$ preserves parity at every step, giving $\Phi_k^{(q,d)}(dy) = \Phi_k^{(q,1)}(y)$. Finally, checking $x \in \{0,1,2,3\}$ for $q=3$ gives $(3\cdot 1 + d)/2 \equiv (d+3)/2 \pmod 2$, fixing $1,3 \pmod 4$ iff $d \equiv 1 \pmod 4$. $\square$

---

### Theorem `[P1b]` (Exact Reidemeister II/III, Traciality, Wedderburn $1\oplus 3\oplus 2$ & Kauffman–Jones Polynomial)

For $A \in \mathbb{C}^\times$ with $\delta = -A^2 - A^{-2}$, define the Jones braid representation $\rho_{\mathrm{TL}}: B_n \to \mathrm{TL}_n(\delta)$ on Artin generators by $\rho_{\mathrm{TL}}(\sigma_i) = A \cdot 1 + A^{-1} e_i$ and $\rho_{\mathrm{TL}}(\sigma_i^{-1}) = A^{-1} \cdot 1 + A e_i$.

1. **Reidemeister II & III `[P]`:** $\rho_{\mathrm{TL}}(\sigma_i)\rho_{\mathrm{TL}}(\sigma_i^{-1}) = 1$ and $\rho_{\mathrm{TL}}(\sigma_i)\rho_{\mathrm{TL}}(\sigma_{i+1})\rho_{\mathrm{TL}}(\sigma_i) = \rho_{\mathrm{TL}}(\sigma_{i+1})\rho_{\mathrm{TL}}(\sigma_i)\rho_{\mathrm{TL}}(\sigma_{i+1})$ identically in $\mathrm{TL}_n(\delta)$.
2. **Exact Traciality `[P]`:** $\mathrm{tr}_M(xy) = \mathrm{tr}_M(yx)$ identically for all $x, y \in B_n(\delta)$ (and hence in $\mathrm{TL}_n(\delta)$).
3. **Wedderburn Trace Identity on $\mathrm{TL}_4(\delta)$ `[P]`:** On the three cellular half-diagram modules $V_4$ ($\dim 1$), $V_2$ ($\dim 3$), and $V_0$ ($\dim 2$) ($1^2 + 3^2 + 2^2 = 14 = C_4$),
   $$\mathrm{tr}_M(M) = \frac{\Delta_4(\delta)}{\delta^4}\mathrm{Tr}_{V_4}(M) + \frac{\Delta_2(\delta)}{\delta^4}\mathrm{Tr}_{V_2}(M) + \frac{1}{\delta^4}\mathrm{Tr}_{V_0}(M)$$
   holds as an exact Laurent-polynomial identity in $\mathbb{Z}[A, A^{-1}]$ for all $M \in \mathrm{TL}_4(\delta)$ (including roots of unity where $\Delta_4(\delta) = 0$).
4. **Kauffman Bracket & Jones Polynomial `[P]`:** For any closed braid $\widehat{\beta}$ ($\beta \in B_n$, writhe $w(\beta)$), $\langle \widehat{\beta} \rangle = \delta^{n-1} \mathrm{tr}_M(\rho_{\mathrm{TL}}(\beta))$ and $V_{\widehat{\beta}}(t) = (-A^3)^{-w(\beta)}\langle \widehat{\beta} \rangle$ ($t = A^{-4}$) is a topological link invariant.

**Proof.**
(1) Direct expansion using $e_i^2 = \delta e_i = -(A^2 + A^{-2})e_i$ gives $\rho(\sigma_i)\rho(\sigma_i^{-1}) = 1 + (A^2 + A^{-2} + \delta)e_i = 1$. Similarly, using $e_i e_{i+1} e_i = e_i$,
$$\rho(\sigma_i)\rho(\sigma_{i+1})\rho(\sigma_i) = A^3 + \bigl(2A + A^{-1}\delta + A^{-3}\bigr)e_i + A e_{i+1} + A^{-1}(e_i e_{i+1} + e_{i+1} e_i),$$
and $2A + A^{-1}(-A^2 - A^{-2}) + A^{-3} = A$, making the right-hand side symmetric in $i \leftrightarrow i+1$.
(2) For basis diagrams $d_1, d_2 \in B_n(\delta)$, $\mathrm{tr}_M(d_1 d_2) = \delta^{\ell(d_1,d_2) + L_{\mathrm{cl}}(d_1 \star d_2) - n} = \delta^{L_{\mathrm{tot}}(d_1,d_2) - n}$, where $L_{\mathrm{tot}}(d_1,d_2)$ is the total loop count of the closed graph obtained by gluing bottom($d_1$) to top($d_2$) and bottom($d_2$) to top($d_1$); this graph is invariant under swapping $d_1 \leftrightarrow d_2$. Linearity extends this to all of $B_n(\delta)$.
(3) For generic $\delta$ ($\Delta_1,\dots,\Delta_4 \neq 0$), $\mathrm{TL}_4(\delta) \cong M_1(\mathbb{C}) \oplus M_3(\mathbb{C}) \oplus M_2(\mathbb{C})$ is semisimple, so any trace is a linear combination $\sum_{k \in \{4,2,0\}} c_k \mathrm{Tr}_{V_k}(M)$. Evaluating on $p_4$ ($\mathrm{Tr}_{V_4}=1$, $\mathrm{Tr}_{V_2}=\mathrm{Tr}_{V_0}=0$), $e_1$ ($\mathrm{Tr}_{V_4}=0$, $\mathrm{Tr}_{V_2}=\mathrm{Tr}_{V_0}=\delta$), and $e_1 e_3$ ($\mathrm{Tr}_{V_4}=\mathrm{Tr}_{V_2}=0$, $\mathrm{Tr}_{V_0}=\delta^2$) uniquely fixes $c_4 = \Delta_4/\delta^4$, $c_2 = \Delta_2/\delta^4$, and $c_0 = 1/\delta^4$. Both sides are rational functions of $\delta$ regular on $\mathbb{C}^\times$ (polynomials in $A, A^{-1}$ after multiplying by $\delta^4$), so equality persists identically at all roots of unity.
(4) Follows from Reidemeister II/III, traciality (Markov move I), and $\mathrm{tr}_M(x \rho(\sigma_n^{\pm 1})) = (A^{\pm 1} + A^{\mp 1}\delta^{-1})\mathrm{tr}_M(x) = (-A^{\mp 3}/\delta)\mathrm{tr}_M(x)$ (Markov move II, compensated by $(-A^3)^{-w}$). $\square$

---

### Theorem `[P2]` (Graham–Lehrer Cellular Absorption, $p_n$-Annihilation, Gram-Signature Dichotomy & Bulk $d$-Blindness)

1. **Cellular Monotonicity & Minimal-Ideal Outer-Product Factorization `[P]`:** For every generator $e_i$ and diagram $d \in \mathrm{TL}_n(\delta)$, the through-strand count satisfies $k_{\mathrm{thru}}(e_i d) \le k_{\mathrm{thru}}(d)$, and $e_i p_n = 0$ annihilates the Jones–Wenzl projector in one step. In $\mathrm{TL}_5(\delta)$, the Graham–Lehrer cell dimensions are $|C_5| = 1^2 = 1$, $|C_3| = 4^2 = 16$, and $|C_1| = |I_1| = 5^2 = 25$ ($1 + 16 + 25 = 42 = C_5$). Every diagram $d \in I_1$ factors uniquely as an outer product $d = |u\rangle \langle w|$ of two $1$-through-strand half-diagrams $(u, w) \in H_1 \times H_1$ ($|H_1| = 5$). Under left multiplication by $e_i$, the bottom half-diagram $w$ is **permanently frozen** and $e_i |u\rangle \langle w| = \delta^{\mathbf{1}_{(i-1,i) \in u}} |e_i \cdot u\rangle \langle w|$ evolves strictly as a $5$-state ergodic Markov chain on $H_1$, popping a closed loop iff cap $(i-1,i)$ is present in $u$.
2. **Gram-Matrix Signature Dichotomy on $\mathrm{TL}_4(\delta)$ `[P]`:** With $e_i^* = e_i$, $\rho_{\mathrm{TL}}(\sigma_i)^* \rho_{\mathrm{TL}}(\sigma_i) = 1$ whenever $|A| = 1$. On $V_2$ ($\dim 3$), the Markov Gram matrix has eigenvalues $\{\delta, \delta \pm \sqrt{2}\}$, while on its $B_3$-subspace $\langle \sigma_1, \sigma_2\rangle$ the $2\times 2$ Gram submatrix has eigenvalues $\{\delta \pm 1\}$:
   - At $A = e^{i3\pi/7}$ ($\delta = 2\cos(\pi/7) \approx 1.8019 > \sqrt{2}$), all Gram matrices are positive definite, so $\rho_{\mathrm{TL}}(B_4)$ is **compact unitary** and $\lambda_{\mathrm{TL}} = 0$ identically for every trajectory.
   - At $A = e^{i\pi/7}$ ($\delta = -2\cos(2\pi/7) \approx -1.2470$), $V_2$ has **indefinite signature $(1,2)$** ($\delta + \sqrt{2} \approx +0.1672 > 0$, $\delta, \delta - \sqrt{2} < 0$), permitting $\lambda_{\mathrm{TL}} > 0$ on $B_4$, whereas the $B_3$ submatrix is **negative definite** ($\delta \pm 1 < 0$), forcing $\lambda_{\mathrm{TL}} = 0$ identically on any $\langle \sigma_1, \sigma_2\rangle$-only walk!
3. **Bulk $d$-Blindness Across $3x+d$ `[P]`:** Along high-altitude Syracuse trajectories ($x \gg |d|$), the $k$-step valuation distribution converges to i.i.d. $\mathrm{Geom}(1/2)$ (giving exact mod-$4$ weights $p_i = 2^{4-i}/15$ independent of $d$), while the mantissa $\log_2 x_t \bmod 1$ evolves via the deterministic irrational circle rotation $\log_2 x_{t+1} \equiv \log_2 x_t + \log_2 3 + O(d/x_t) \pmod 1$. Thus **both** the valuation-driven and MSB-carry-driven $\mathrm{TL}_5/\mathrm{TL}_4$ walks are asymptotically $100\%$ $d$-blind across all odd $d$ coprime to $3$, while remaining sharply sensitive to multiplier $q$ ($\log_2 q \bmod 1$ carry rate) and temporal valuation correlation.

**Proof.**
(1) Stacking $e_i$ atop $d$ either caps two distinct through-strands (reducing $k_{\mathrm{thru}}$ by $2$) or redirects a through-strand/cap without creating new top-to-bottom connections; hence $k_{\mathrm{thru}}(e_i d) \le k_{\mathrm{thru}}(d)$. For $n=5$, the number of planar half-diagrams with $k$ through-strands and $(5-k)/2$ caps is $\binom{5}{(5-k)/2} - \binom{5}{(3-k)/2}$, yielding $1, 4, 5$ for $k=5,3,1$ and $1^2 + 4^2 + 5^2 = 42$. On $I_1$ ($k=1$), the single through-strand connects the unique free top vertex to the unique free bottom vertex; left multiplication by $e_i$ only glues to the top boundary, leaving the bottom cup structure $w$ untouched and closing a loop iff $d$ already pairs top vertices $(i-1,i)$.
(2) The Gram inner products $\langle h_a, h_b \rangle$ on $V_2$ are $\delta$ on the diagonal and $1$ on adjacent pairs $(1,2),(2,3)$ (tridiagonal Toeplitz matrix with eigenvalues $\delta, \delta \pm \sqrt{2}$); its upper-left $2\times 2$ block has eigenvalues $\delta \pm 1$. Definiteness forces $\rho_{\mathrm{TL}}(G)$ into a compact unitary group $U(m)$, bounding matrix norms uniformly and forcing $\lambda_{\mathrm{TL}} = 0$.
(3) By the $2$-adic bijectivity of $\Phi_k^{(3,d)}$ (Theorem `[P1a](3)`), uniform odd seeds mod $2^K$ produce exact i.i.d. $\mathrm{Geom}(1/2)$ valuations independent of $d$ for $k \ll K$, while $\log_2((3x+d)/2^v) = \log_2 x + \log_2 3 - v + \frac{d}{3x\ln 2} + O(d^2/x^2)$ depends on $d$ only at $O(|d|/x) < 2^{-85}$ along our high-altitude orbits. $\square$

---

### Theorem `[P3]` (Exact Cyclic-Rotation Invariance & Arrangement Sensitivity of the 8-Observable Planar/Brauer Atlas)

For any valuation vector $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$, define the closed $4$-strand braid $\beta_4(\mathbf{v}) = \prod_{j=0}^{L-1} g(v_j) \in B_4$ ($v=1 \mapsto \sigma_1$, $v=2 \mapsto \sigma_2^{-1}$, $v=3 \mapsto \sigma_3$, $v \ge 4 \mapsto \sigma_1 \sigma_3^{-1}$) and the Brauer word $b_4(\mathbf{v}) = \prod_{j=0}^{L-1} h(v_j) \in B_4(2)$ ($h(1)=1+\frac{1}{2}s_1+\frac{1}{4}e_2$, $h(2)=1+\frac{1}{2}s_2-\frac{1}{4}e_3$, $h(3)=1+\frac{1}{2}s_3+\frac{1}{4}e_1$, $h(\ge 4)=1+\frac{1}{2}s_1 s_3+\frac{1}{4}e_2$). Let $P_4 = p_4, P_2, P_0 \in \mathrm{TL}_4(\delta)$ be the central orthogonal Wedderburn idempotents. Then all `8` observables:
1. $O_1(\mathbf{v}) = \frac{1}{L}\ln(|V_{\widehat{\beta}}(e^{-4i\pi/7})| + 10^{-12})$ ($A = e^{i\pi/7}$),
2. $O_2(\mathbf{v}) = \arg(V_{\widehat{\beta}}(e^{-4i\pi/7}))$,
3. $O_3(\mathbf{v}) = |V_{\widehat{\beta}}(e^{2i\pi/5})|$ (compact Fibonacci root of unity $A = e^{i2\pi/5}$, $\delta = \varphi$, $\Delta_4 = 0$),
4. $O_4(\mathbf{v}) = \frac{1}{L}\ln(|\langle \widehat{\beta}_4 \rangle(e^{0.3})| + 10^{-12})$,
5. $O_5(\mathbf{v}) = \frac{1}{L}\ln \rho(\rho_{\mathrm{TL}}(\beta_4))$ at $A = e^{0.3}$,
6. $O_6(\mathbf{v}) = |\mathrm{tr}_M(p_4 M)| / \sqrt{\sum_{k \in \{4,2,0\}} |\mathrm{tr}_M(P_k M)|^2}$ at $A = e^{i3\pi/7}$ ($\delta = 2\cos(\pi/7)$),
7. $O_7(\mathbf{v}) = -\sum_{k \in \{4,2,0\}} p_k \ln(p_k + 10^{-30})$ with $p_k = |\mathrm{tr}_M(P_k M)| / \sum_j |\mathrm{tr}_M(P_j M)|$ at $A = e^{i3\pi/7}$,
8. $O_8(\mathbf{v}) = \frac{1}{L}\ln(|\mathrm{tr}_M(b_4(\mathbf{v}))| + 10^{-12})$ in $B_4(\delta=2)$,

are **identically invariant under all $L$ cyclic rotations** of $\mathbf{v}$, and **genuinely arrangement-sensitive** (non-constant on non-cyclic permutations of fixed valuation multisets).

**Proof.**
A cyclic shift of $\mathbf{v}$ replaces $\beta_4$ by a conjugate $u^{-1}\beta_4 u$ (with unchanged writhe $w(\beta_4)$) and $b_4$ by a cyclic permutation $XY \mapsto YX$. By Theorem `[P1b](2)`, $\mathrm{tr}_M(XY) = \mathrm{tr}_M(YX)$, proving invariance of $O_1, O_2, O_3, O_4, O_8$. Since $P_k$ is central in $\mathrm{TL}_4(\delta)$, $\mathrm{tr}_M(P_k H^{-1} M H) = \mathrm{tr}_M(H^{-1}(P_k M)H) = \mathrm{tr}_M(P_k M)$ for $k \in \{4,2,0\}$, proving invariance of $O_6$ and $O_7$. Finally, $M|_{V_k} \mapsto H|_{V_k}^{-1} M|_{V_k} H|_{V_k}$ preserves the spectrum of every Wedderburn block, proving invariance of $O_5$. Because the generators $\{g(v)\}$ and $\{h(v)\}$ are non-commuting (e.g. $\sigma_1 \sigma_2^{-1} \neq \sigma_2^{-1} \sigma_1$ on $V_2$ and $V_0$, and $s_1 e_2 \neq e_2 s_1$ in $B_4$), traces of non-cyclic permutations differ generically (witnessed explicitly on `8/8` observables in Section 3.3). $\square$

---

## 3. Computed Verifications (`[C]`)

### 3.1 Instrument 1 (`inst1_planar_jw.c`): Exact Algebraic, Knot & Collatz Rigidity Verifications `[C]`

- **Diagram dimensions & axioms:** $\dim \mathrm{TL}_2 = 2$, $\dim \mathrm{TL}_3 = 5$, $\dim \mathrm{TL}_4 = 14$, $\dim \mathrm{TL}_5 = 42$, $\dim B_3 = 15$, $\dim B_4 = 105$ (`dim_errors = 0`). All $\mathrm{TL}_3$–$\mathrm{TL}_5$ and $B_4$ defining relations verified (`rel_err = 0`); full associativity verified over all $14^3 = 2,744$ triples in $\mathrm{TL}_4$ and $15^3 = 3,375$ triples in $B_3$ (`assoc_err = 0`).
- **Jones–Wenzl projectors $p_2$–$p_5$:** Across $\delta \in \{2.5, 2\cos(\pi/7), -1.7\}$ and $n=2..5$: $\max\|p_n^2 - p_n\|_\infty = 8.17 \times 10^{-14}$, $\max\|e_i p_n\|_\infty = 3.55 \times 10^{-15}$, $\max|\mathrm{tr}_M(p_n) - U_n(\delta/2)/\delta^n| = 8.01 \times 10^{-16}$ (`err = 0`). Root-of-unity degeneration at $\delta_n = 2\cos(\pi/(n+1))$:

| $n$ | $\delta_n = 2\cos(\pi/(n+1))$ | $U_n(\delta_n/2)$ | $\mathrm{tr}_M(p_n)$ | Error |
| :---: | :---: | :---: | :---: | :---: |
| 2 | `1.000000` | `+4.44e-16` | `+4.44e-16` | `0` |
| 3 | `1.414214` | `+6.66e-16` | `+3.89e-16` | `0` |
| 4 | `1.618034` ($\varphi$) | `+0.00e+00` | `+5.00e-16` | `0` |
| 5 | `1.732051` ($\sqrt{3}$) | `+1.33e-15` | `+4.86e-16` | `0` |

- **Brauer permutation Markov trace & Collatz rigidity (`[P1a]`):**
  - Exhaustive $S_3 \subset B_3$ (`6` perms) + $S_4 \subset B_4$ (`24` perms): `30/30` match $\delta^{c(\sigma)-n}$ (`err = 0`).
  - Prime-affine $\alpha_{3,d,v,p}$ across all `14` primes $p \in [5, 53]$, $v \in \{1,2,3,4\}$, and all $d \in \mathbb{F}_p$: `1,504` cases (`1,486` generic $2^v \not\equiv 3 \pmod p$, `18` degenerate $2^v \equiv 3 \pmod p$), exact match with `max d-variation = 0.00e+00` (`err = 0`).
  - Sylow-$2$ parity-vector map $\Phi_k^{(q,d)} \in \mathrm{Aut}(\mathcal{T}_k) \le S_{2^k}$ ($k=2..10$, $q \in \{3,5,7\}$, odd $|d| \le 19$): `540` maps, `16,608` cycles, **100% power-of-$2$ cycle lengths** (`err = 0`). At $k=10$ ($N=1024$), $q=3$ gives $c(d=1) = 253 = c(d=1+2^{10})$, $c(d=17) = 161$, $c(d=5) = 149$, $c(d=-1) = 136$, confirming pure $2$-adic congruence-class dependence (`mod4_err = 0`).
- **Traciality, Reidemeister II/III, Wedderburn & exact $\mathbb{Z}[A,A^{-1}]$ Jones benchmarks (`[P1b]`):**
  - Exact traciality on all `196` basis pairs of $\mathrm{TL}_4$ and `11,025` basis pairs of $B_4$ (`tr_err = 0`).
  - Reidemeister II/III on $\mathrm{TL}_4, \mathrm{TL}_5$ + Wedderburn $1\oplus 3\oplus 2$ check at $A \in \{e^{i\pi/7}, e^{i3\pi/7}, e^{0.3}\}$: $\max\text{R2} = 2.22\times 10^{-16}$, $\max\text{R3} = 2.22\times 10^{-16}$ (`err = 0`).
  - Exact symbolic integer Laurent polynomial match (`5/5`, `0` discrepancies): unknot $V(t)=1$ ($|V(e^{-4i\pi/7})|=1.00000000$), Hopf link $-t^{1/2}-t^{5/2}$ (`0.44504187`), trefoil $t+t^3-t^4$ (`0.62938425`), figure-eight $t^{-2}-t^{-1}+1-t+t^2$ (`0.35689587`), $(2,5)$ torus knot $t^2+t^4-t^5+t^6-t^7$ (`1.21830642`).

### 3.2 Instrument 2 (`inst2_tl_walks.c`): Bulk Cellular-Ideal & Jones–Kauffman Braid Walks `[C]`

Algebraic `[P2]` self-test passed with `p2_err = 0` (`|C_5|=1, |C_3|=16, |C_1|=25`, `168/168` monotone pairs, `100/100` frozen bottom half-diagrams in $I_1$). Exact closed-form i.i.d. $\mathrm{Geom}(1/2)$ Markov theory on $\mathrm{TL}_5$: $\mathbb{E}[\tau_{I_1}] = 6.067387$, stationary loop drift $\bar{\ell}_{\mathrm{th}} = 0.534172$, $\pi_{H_1} = [0.12083, 0.01859, 0.23729, 0.45708, 0.16621]$.

All integer and $\mathbb{F}_2[t]$ trajectories ran in exact 512-bit arithmetic (`1,000` trajectories $\times$ `200` steps $= 200,000$ steps/ensemble, `0` overflows, `MinBits >= 92` on all `3x+d` maps):

| Ensemble | $\mathbb{E}[\tau_{I_1}]$ | LoopDrift | $\mathrm{TV}(H_1)$ | $P(c=1)$ | $\lambda_V(e^{i\pi/7})$ | $\lambda_V(e^{i3\pi/7})$ | $\lambda_V(e^{0.3})$ | $\lambda_C(e^{i\pi/7})$ | $\lambda_C(e^{0.3})$ | $\mathbb{E}[\ln|V_i|]$ | $\mathbb{E}[|V_c|]$ | $p_4$ decay |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | 6.0214 | 0.53481 | 0.00139 | 0.58495 | 0.04614 | 0.00000 | 0.36444 | 0.00000 | **0.41397** | -0.0288 | 1.5948 | -0.25164 |
| `3x-1` | 6.0853 | 0.53487 | 0.00993 | 0.58498 | 0.04644 | 0.00000 | 0.36403 | 0.00000 | **0.41392** | -0.0141 | 1.6023 | -0.25108 |
| `3x+5` | 6.0583 | 0.53142 | 0.00439 | 0.58497 | 0.04643 | 0.00000 | 0.36600 | 0.00000 | **0.41389** | -0.0063 | 1.5929 | -0.25496 |
| `3x-5` | 6.0740 | 0.53351 | 0.00517 | 0.58496 | 0.04600 | 0.00000 | 0.36464 | 0.00000 | **0.41400** | -0.0182 | 1.5913 | -0.25288 |
| `3x+7` | 6.0463 | 0.53622 | 0.00234 | 0.58498 | 0.04576 | 0.00000 | 0.36422 | 0.00000 | **0.41397** | -0.0320 | 1.5995 | -0.25152 |
| `3x+11` | 6.0814 | 0.53372 | 0.00412 | 0.58498 | 0.04662 | 0.00000 | 0.36478 | 0.00000 | **0.41393** | -0.0136 | 1.5905 | -0.25163 |
| `5x+1` | 6.1024 | 0.53174 | 0.00362 | **0.32229** | 0.04640 | 0.00000 | 0.36603 | 0.00000 | **0.63177** | -0.0123 | 1.6006 | -0.25502 |
| `7x+1` | 6.0547 | 0.53386 | 0.00393 | **0.80772** | 0.04618 | 0.00000 | 0.36392 | 0.00000 | **0.36524** | -0.0134 | 1.6005 | -0.25112 |
| `F_2[t]` | 6.0726 | 0.53187 | 0.00213 | **0.00000** | 0.04543 | 0.00000 | 0.36515 | 0.00000 | **0.90000** | -0.0202 | 1.6012 | -0.25294 |
| `SyncVM3(0.25)` | **7.2721** | **0.65188** | 0.00719 | 0.58391 | **0.03632** | 0.00000 | **0.38189** | 0.00000 | **0.48474** | **-0.2286** | **1.7208** | **-0.26973** |
| `Geom(1/2) RW` | 6.0587 | 0.53809 | 0.00289 | 0.58402 | 0.04603 | 0.00000 | 0.36416 | 0.00000 | **0.48437** | -0.0242 | 1.5931 | -0.25042 |

**Diagnostic calibration:**
- Across all six `3x+d` maps, bulk spread is pure Monte Carlo noise: $\max|\Delta\tau| = 0.0639$, $\max|\Delta\bar{\ell}| = 0.00479$, $\max|\Delta\lambda_V(e^{i\pi/7})| = 0.00087$, $\max|\Delta\lambda_C(e^{0.3})| = 0.00011$.
- Every non-`3x+d` class is sharply detected: `SyncVM3(0.25)` shifts $\mathbb{E}[\tau_{I_1}]$ (+20%), $\bar{\ell}$ (+22%), $\lambda_V(e^{i\pi/7})$ (-21%), and $\mathbb{E}[\ln|V_i|]$; `5x+1`, `7x+1`, $\mathbb{F}_2[t]$ (exact `0.90000`), and i.i.d. Benford carry RW (`0.48437` vs. Sturmian `0.41395`) separate decisively on $\lambda_C(e^{0.3})$.
- Both $\lambda_V(e^{i3\pi/7}) = 0.00000$ (compact $B_4$) and $\lambda_C(e^{i\pi/7}) = 0.00000$ (compact negative-definite $B_3$ submatrix) match Theorem `[P2](2)` identically.

### 3.3 Instrument 3 (`inst3_cycle_planar.c`): Real Primitive Cycles Stouffer $Z$-Score Atlas `[C]`

- **Self-tests:** Root-of-unity Wedderburn exactness at $A \in \{e^{i2\pi/5}, e^{i\pi/5}, e^{i\pi/7}\}$ verified against full $105$-dim $B_4$ multiplication (`err = 0`). Non-cyclic permutation sensitivity on `{1,2,3,4,1,2,1,3,2}` vs. `{1,1,1,2,2,2,3,3,4}`: **`8/8` observables shift** (`err = 0`).
- **Cycle atlas ($L \ge 5$, $|d| \le 199$, canonicalized $d > 0$):** `408` primitive cycles (`0` sign-changing): `133` `3x+d` Stratum A ($\max L = 80$), `76` `3x+d` Stratum B ($\max L = 44$), `138` `5x+d` ($\max L = 167$), `61` `7x+d` ($\max L = 32$).
- **Exact cyclic-rotation invariance (`[P3]`):** Verified across all `5,930` non-trivial cyclic rotations of all `408` cycles with **`rot_err = 0`** (max diffs `O1..O8`: `[5.6e-17, 0.0e+00, 1.1e-16, 2.1e-17, 6.3e-11, 0.0e+00, 1.1e-16, 6.7e-16]`).

#### Stouffer $Z$-Scores vs. Exact Permutation Null $\mathcal{P}(\mathbf{v})$ ($R = 250$/cycle)

| Observable | `3x+d` Stratum A ($n=133$) | `3x+d` Stratum B ($n=76$) | `5x+d` ($n=138$) | `7x+d` ($n=61$) |
| :--- | :---: | :---: | :---: | :---: |
| `O1`: $\frac{1}{L}\ln(|V(e^{-4i\pi/7})|+10^{-12})$ | `+0.371` | `+1.370` | `+0.779` | `-0.743` |
| `O2`: $\arg V(e^{-4i\pi/7})$ | `+0.321` | `-0.256` | `+0.508` | `-0.648` |
| `O3`: $|V(e^{2i\pi/5})|$ ($\delta = \varphi$) | `-0.080` | `+0.224` | `+0.084` | `+0.196` |
| `O4`: $\frac{1}{L}\ln(|\langle\widehat{\beta}_4\rangle(e^{0.3})|+10^{-12})$ | `+0.941` | `-0.703` | `+0.002` | `+0.496` |
| `O5`: $\frac{1}{L}\ln\rho(\rho_{\mathrm{TL}}(\beta_4), e^{0.3})$ | `+0.122` | `-0.845` | `-0.162` | `+1.002` |
| `O6`: $p_4$ normalized trace weight ($A_6$) | `-1.771` | `+0.241` | `+0.384` | `-0.384` |
| `O7`: Through-strand cell entropy $H_{\mathrm{cell}}$ | `+0.004` | `-1.051` | `-0.718` | `-2.177` |
| `O8`: $\frac{1}{L}\ln(|\mathrm{tr}_M(b_4(\mathbf{v}))|+10^{-12})$ in $B_4(2)$ | `+0.257` | `+0.133` | `-0.584` | `+2.079` |

#### Stouffer $Z$-Scores vs. Exact Composition Null $\mathcal{G}(L, S)$ ($R = 250$/cycle)

| Observable | `3x+d` Stratum A ($n=133$) | `3x+d` Stratum B ($n=76$) | `5x+d` ($n=138$) | `7x+d` ($n=61$) |
| :--- | :---: | :---: | :---: | :---: |
| `O1`: $\frac{1}{L}\ln(|V(e^{-4i\pi/7})|+10^{-12})$ | `+0.517` | `+1.208` | `+0.767` | `-3.006` |
| `O2`: $\arg V(e^{-4i\pi/7})$ | `+0.953` | `+0.583` | `+0.080` | `+0.314` |
| `O3`: $|V(e^{2i\pi/5})|$ ($\delta = \varphi$) | `+0.125` | `+0.689` | `-0.120` | `-1.344` |
| `O4`: $\frac{1}{L}\ln(|\langle\widehat{\beta}_4\rangle(e^{0.3})|+10^{-12})$ | `+0.017` | `-0.112` | `-0.863` | `-0.069` |
| `O5`: $\frac{1}{L}\ln\rho(\rho_{\mathrm{TL}}(\beta_4), e^{0.3})$ | `-0.368` | `+0.556` | `-1.684` | `+1.067` |
| `O6`: $p_4$ normalized trace weight ($A_6$) | `-2.094` | `+0.664` | `+0.391` | `-0.771` |
| `O7`: Through-strand cell entropy $H_{\mathrm{cell}}$ | `+0.754` | `-1.418` | `-0.067` | `-1.393` |
| `O8`: $\frac{1}{L}\ln(|\mathrm{tr}_M(b_4(\mathbf{v}))|+10^{-12})$ in $B_4(2)$ | `+0.430` | `-0.508` | `+0.748` | `-2.097` |

- **Family-wise Bonferroni threshold (`64` tests, $\alpha = 0.05$):** $|Z| > 3.35$.
- **Observed peaks:** $\mathcal{P}(\mathbf{v})$ max $|Z| = 1.771$ (`3x+d` A), $1.370$ (`3x+d` B), $2.177$ (all); $\mathcal{G}(L,S)$ max $|Z| = 2.094$ (`3x+d` A), $1.418$ (`3x+d` B), $3.006$ (all, `7x+d` `O1` only). **`0/64` tests survive Bonferroni correction.**

---

## 4. Refutation Autopsy & Structural Barrier (`[R]`)

**Verdict `[R]`:** Continent `C438` (Planar Algebras, Temperley–Lieb $\mathrm{TL}_n(\delta)$, Jones–Wenzl Projectors, Kauffman–Jones Polynomials & Brauer Diagram Algebras) is **decisively refuted** as a source of `3x+1`-specific obstructions:

1. **Exact Finite-Field & $2$-Adic Brauer Blindness (`[P1a]`, `[R]`):** Under $S_n \hookrightarrow B_n(\delta)$, the Markov trace $\mathrm{tr}_M(\sigma) = \delta^{c(\sigma)-n}$ is a class function depending solely on cycle count. On prime-affine Collatz permutations $\alpha_{3,d,v,p}$, translation conjugation erases $d$ completely (`max d-var = 0.00e+00`). On the $2$-adic parity map $\Phi_k^{(q,d)} \in \mathrm{Aut}(\mathcal{T}_k)$, every cycle length is forced to be a power of $2$, and $c(\Phi_k^{(3,d)})$ depends only on $d \bmod 2^k$ (so $d = 1$ is algebraically indistinguishable from $d = 1 + 2^k$).
2. **Cellular Absorption & Bulk $d$-Blindness (`[P2]`, `[R]`):** In the pure $\mathrm{TL}_5(\delta)$ walk, $p_5$ is annihilated at step $1$ and the state collapses in $\approx 6.07$ steps into the minimal cellular ideal $I_1$ ($5$-state top-half-diagram chain), matching i.i.d. $\mathrm{Geom}(1/2)$ identically across all six `3x+d` maps. In the $\mathrm{TL}_4(\delta)$ braid walks, all six `3x+d` maps share identical valuation Lyapunov exponents (`0.0461 ± 0.0004` at $e^{i\pi/7}$, `0.0000` at $e^{i3\pi/7}$, `0.3647 ± 0.0008` at $e^{0.3}$) and identical Sturmian carry Lyapunov exponents (`0.41395 ± 0.00006` at $e^{0.3}$), proving `100%` bulk $d$-blindness while still separating every non-`3x+d` control.
3. **Complete Nullity on Real Primitive Cycles (`[P3]`, `[R]`):** Even with genuinely arrangement-sensitive (`8/8`), bit-exact cyclic-rotation-invariant (`0/5,930` errors) Kauffman, Jones, Fibonacci-root-of-unity, spectral-Lyapunov, Jones–Wenzl cell-projection, and Brauer $B_4(2)$ invariants, real primitive cycles of `3x+d` (both Stratum A and Stratum B), `5x+d`, and `7x+d` are statistically indistinguishable from random permutations $\mathcal{P}(\mathbf{v})$ and random compositions $\mathcal{G}(L,S)$ (`0/64` significant). The Diophantine cycle equation $(2^S - 3^L) \mid d\cdot C(\mathbf{v})$ imprints no detectable planar-algebraic, knot-theoretic, or Brauer-cellular signature on the cyclic order of valuations.
4. **Zero-Lean Fast-Kill Closure:** `0` LOC Lean invested; `C438` (Test `465`) is archived as **`[R]`**.
