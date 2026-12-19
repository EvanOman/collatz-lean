# Wave 187B — C415 (Feedback Arc Sets, Feedback Vertex Sets & Erdős–Pósa / Younger Cycle-Packing Duality) & C416 (Dominating Sets, Roman/Total/Connected Domination, Fractional LP, Kernels & Vizing's Conjecture) (Tests 442–443)

> **Epistemic Status:** Closed as dual **Negative Barriers (`[P][C][R]`)** under `docs/METHODOLOGY.md` (`0` LOC Lean, `Candidate Dossier #174`). Both C11 suites compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and passed independent replay verification (`EXIT 0` under `ulimit -v 240000`, `timeout 12s` per binary: `C415` in `15.31 s`, `C416` in `5.20 s`).

---

# Wave 187B-A — Continent C415 (Test 442): Feedback Arc Sets (FAS), Feedback Vertex Sets (FVS), Maximum Acyclic Subgraphs & Erdős–Pósa / Younger Cycle-Packing Duality on Collatz Digraphs

**Verdict:** **FAST-KILLED (`[R]`)** as a global Collatz proof/disproof engine (`0 LOC` Lean).  
**Structural Harvest:** Five exact structural theorems (`[P1]`–`[P5]`), two decisive refutations (`[R1]`–`[R2]`), an exact polynomial-time Split-Peak Max-Flow / Lucchesi–Younger theorem on non-planar cyclic visibility digraphs (`[P4a]`–`[P4c]`), and six primal-dual certified strict FAS LP integrality gap witnesses in Collatz prime Schreier digraphs (`IG_FAS >= 24/23` on `5x+1`, `38/37` on `3x+1`/`3x-1`/`3x+5`), all verified with **`0` discrepancies** across a 3-binary C11 suite (`gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s` per binary; full replay `EXIT 0` in **`13.00 s`**).

---

## 1. Executive Summary & Epistemic Ledger

Continent **C415** attacks Collatz dynamics through **directed and undirected cycle-transversal vs. cycle-packing duality**: exact Minimum Feedback Arc Set $\mathrm{FAS}(D) = \beta(D)$, Maximum Acyclic Subgraph fraction $\rho_{\mathrm{MAS}}(D) = (|A| - \mathrm{FAS})/|A|$, Minimum Directed & Undirected Feedback Vertex Sets ($\mathrm{DFVS}(D)$, $\mathrm{UFVS}(G)$) and Maximum Induced Forest fraction $\alpha_{\mathrm{for}}(G) = 1 - \mathrm{UFVS}/|V|$, exact arc-disjoint and vertex-disjoint cycle packings ($\nu_{\mathrm{arc}}, \nu_{\mathrm{vert}}, \nu_u$), **Younger / Erdős–Pósa ratios** ($\mathrm{DFVS}/\nu_{\mathrm{vert}}$, $\mathrm{UFVS}/\nu_u$), and **Seymour's Fractional Cycle-Packing / Transversal LPs** ($\mathrm{LP}_{\mathrm{FAS}}$, $\mathrm{LP}_{\mathrm{DFVS}}$) solved via primal-dual certified Revised Simplex column generation with exact shortest-cycle separation.

Every claim below is tagged `[P]` (proved mathematically and verified with `0` discrepancies), `[C]` (exact/deterministic C11 computation), `[R]` (refuted / killed mechanism), or `[H]` (open/conjectural).

| ID | Tag | Statement / Finding | Verification |
|---|---|---|---|
| **P1** | `[P]` | **Functional-Graph Exact Cycle-Duality Collapse:** On every finite functional digraph $G_f$, every connected component is unicyclic with a unique pairwise vertex- and arc-disjoint directed cycle, forcing $\mathrm{FAS}(G_f^\circ) = \mathrm{DFVS}(G_f^\circ) = \mathrm{LP}_{\mathrm{FAS}}(G_f^\circ) = \mathrm{LP}_{\mathrm{DFVS}}(G_f^\circ) = \nu_{\mathrm{arc}}(G_f^\circ) = \nu_{\mathrm{vert}}(G_f^\circ) = c_{\ge 2}(f)$ (`IG = 1`, Younger ratio `= 1`), while its simple undirected shadow $U_f$ satisfies $\mathrm{UFVS}(U_f) = \nu_u(U_f) = c_{\ge 3}(f)$ (Erdős–Pósa ratio `= 1`). | Verified across `70/70` modular Collatz functional graphs (`5` maps $\times$ `14` primes $p \in [5, 61]$): `0` discrepancies. |
| **P2** | `[P]` | **Universal $2$-Adic Syracuse Digraph Rigidity, Exact Digon Census & Dual-Hub Split:** Lagarias–Bernstein conjugacy locks $\vec{H}_k^{(q,d)} \cong \vec{H}_k^{\mathrm{univ}}$ bit-for-bit across all odd $(q, d)$ (`0` errors, $k = 3..7$). Every $\vec{H}_k^{(q,d)}$ has exactly $k$ self-loops, $k(2^{k-1}-1)$ loop-free arcs, exact induced DAG $V_3 = \{r \equiv 3 \pmod 4\}$ (size $N/2$, strict $v_2(r+1)$ descent), and **exactly $\binom{k}{2}$ pairwise arc-disjoint digons** (one per unordered valuation pair $\{a, b\} \subset \{1,\dots,k\}$), giving $\nu_{\mathrm{arc}} \ge \binom{k}{2}$. Dual universal out-hubs $H = \{r_0, r_{k-1}\}$ induce an **exact additive split** onto the hub-punctured core $\widetilde{H}_k^{\mathrm{univ}} = \vec{H}_k^{\mathrm{univ},\circ} - H$: $\mathrm{FAS}(\vec{H}_k^\circ) = (2k-3) + \mathrm{FAS}(\widetilde{H}_k)$, $\mathrm{LP}_{\mathrm{FAS}}(\vec{H}_k^\circ) = (2k-3) + \mathrm{LP}_{\mathrm{FAS}}(\widetilde{H}_k)$, and $\nu_{\mathrm{arc}}(\vec{H}_k^\circ) = (2k-3) + \nu_{\mathrm{arc}}(\widetilde{H}_k)$. | Exact conjugacy (`0` errs, $k=3..7$); exact DP + certified LP + $\nu_{\mathrm{arc}}$ on $k=3..5$ (`IG_FAS = 1.000`, `FAS = 3, 7, 14`), exact certified LP on $k=6, 7$ (`25, 45`), exact DFVS on $k=3..7$ (`2, 3, 6, 10, 18 = 2 + tilde_DFVS`), `0` split errors. |
| **P3** | `[P]` | **Prime Schreier Scaling Rigidity, Eulerian Randomness & Certified Strict FAS LP Integrality Gaps:** For all $p \nmid 2qd$, $\psi_d(x) \equiv dx \pmod p$ yields $\vec{\mathcal{S}}_p^{(q,1)}(V_{\max}) \cong \vec{\mathcal{S}}_p^{(q,d)}(V_{\max})$ (`159/159` checks, `0` errors), locking all FAS, DFVS, UFVS, cycle-packing, Younger, and LP-gap invariants bit-for-bit across `3x+1`, `3x-1`, `3x+5`. All non-Abelian Schreier families match degree-matched Eulerian $V_{\max}$-permutation random digraphs (`RandP`). While `IG_FAS = 1` holds on all small primes $p \le 23$, larger primes exhibit **`6` primal-dual certified strictly fractional $\mathrm{LP}_{\mathrm{FAS}}$ witnesses** proving strict $\mathrm{IG}_{\mathrm{FAS}} > 1$ (including `3x+1`/`3x-1`/`3x+5` at $p=31, V=3$: $\mathrm{LP}_{\mathrm{FAS}} = 37/2 \implies \mathrm{IG}_{\mathrm{FAS}} \ge 38/37$, and `5x+1` at $p=53, V=2$: $\mathrm{LP}_{\mathrm{FAS}} = 46/3 \implies \mathrm{IG}_{\mathrm{FAS}} \ge 24/23$), alongside Younger ratios up to `2.000` (`7x+1`, $p=5, V=2$). | Exact DP on $p \in \{5..19\}$ ($V=2..4$); exact certified LP + exact DFVS across $p \in \{23..61\}$ ($V=2,3$); `0` LP certification failures. |
| **P4 / R1** | `[P][R]` | **Peak-Blocking DFVS Collapse, Exact Split-Peak Menger / Max-Flow FAS Theorem & Refutation of the Single-Cut Conjecture:** On the canonical rotation-invariant forward cyclic visibility digraph $\vec{G}_{\mathrm{NVG}}^+(\mathbf{v})$ (arc $i \to (i+\Delta)\bmod L$, $1 \le \Delta \le \lfloor(L-1)/2\rfloor$), no chord can jump strictly over a global maximum $t^*$. Consequently: **(a)** $\mathrm{DFVS}(\vec{G}_{\mathrm{NVG}}^+) \equiv \nu_{\mathrm{vert}} \equiv \mathrm{LP}_{\mathrm{DFVS}} \equiv 1$ identically for all $L \ge 3, \mathbf{v} \in \mathbb{R}^L$; **(b)** splitting $t^*$ into $(t^*_{\mathrm{out}}, t^*_{\mathrm{in}})$ yields an acyclic network $\mathcal{D}^*(\mathbf{v})$ in which **for every non-negative weight $w$**, $\mathrm{FAS}_w(\vec{G}_{\mathrm{NVG}}^+) = \mathrm{LP}_{\mathrm{FAS},w} = \mathrm{MaxFlow}_w(\mathcal{D}^*)$, establishing **exact Lucchesi–Younger equality ($\mathrm{FAS} = \mathrm{LP}_{\mathrm{FAS}} = \nu_{\mathrm{arc}}$, $\mathrm{IG}_{\mathrm{FAS}} \equiv 1$) on non-planar cyclic visibility digraphs** and an $O(L|A|)$ exact algorithm; **(c) `[R1]`** refutes the single-cyclic-cut conjecture $\mathrm{FAS}_w = \min_t \mathrm{cut}_w(t)$ via explicit non-contiguous Menger cuts: unweighted $L=9$ witness $\mathbf{v} = (9,1,1,3,11,8,4,5,7)$ ($\mathrm{FAS}=2 < 3 = \min_t \mathrm{cut}(t)$, cut $\{4\to 5, 8\to 0\}$) and **`22/287` real weighted Collatz cycles** starting at `3x-139`, $x_{\min}=2707, L=7$ ($\mathrm{WFAS}=8 < 9$). | Verified with `0` mismatches against exact DFVS on `287/287` real cycles and exact $O(L 2^L)$ bitmask FAS DP (unweighted & weighted) on `216/216` real cycles ($L \le 18$) + `1,500/1,500` random NVGs. |
| **P5 / R2** | `[P][R]` | **Cycle-Duality Diophantine Blindness Barrier & Real-Cycle Atlas Null:** Every modular FAS/FVS/LP functional is locked by $2$-adic or prime-scaling conjugacy across `3x+1`, `3x-1`, `3x+5`, while global $2$-map overlays and stopping-time visibility graphs reflect only mean drift and local $2$-adic periodicity ($|z| = 1.23$ vs. shuffled null on `3x+1` stopping times). Across `212` `3x+d` and `75` `5x+d` primitive cycles (`4,208` shift checks, max diff `0.000e+00`), `3x+d` Stratum B shows zero significant departure from $\mathcal{P}(\mathbf{v})$ or $\mathcal{G}(L, S)$ across all 6 arrangement-sensitive observables ($\max|Z_{\mathrm{St}}| = 1.582$ vs. $\mathcal{P}(\mathbf{v})$, `0.955` vs. $\mathcal{G}(L,S)$; `1.235` / `0.956` on $d>0$). | `287` real cycles $\times$ `200` null draws (`100` $\mathcal{P}(\mathbf{v})$ + `100` $\mathcal{G}(L,S)$); exact bit-shift verification. |

---

## 2. Algorithmic Self-Tests & Certification `[C]`

Before running any Collatz experiment, all solvers (exact $O(n 2^n)$ bitmask FAS DP, exact bitmask DFVS DP vs. exact bypass Branch-and-Bound DFVS, exact brute-force vs. exact contracted-forest Branch-and-Bound UFVS, exact cycle-packing solvers $\nu_{\mathrm{arc}}, \nu_{\mathrm{vert}}, \nu_u$, and primal-dual certified Revised Simplex column-generation LPs for $\mathrm{LP}_{\mathrm{FAS}}$ and $\mathrm{LP}_{\mathrm{DFVS}}$) passed deterministic self-tests with **`0` errors**:

- **Complete bidirected $\vec{K}_n$ ($n = 3..7$):** Exact $\mathrm{FAS} = \mathrm{LP}_{\mathrm{FAS}} = \nu_{\mathrm{arc}} = \binom{n}{2}$, $\mathrm{DFVS} = n - 1$, $\nu_{\mathrm{vert}} = \lfloor n/2 \rfloor$, $\mathrm{UFVS}(K_n) = n - 2$, $\nu_u(K_n) = \lfloor n/3 \rfloor$: `0` errors.
- **Regular tournaments:**
  - Circular tournaments $C_3(1)$, $C_5(1,2)$, $C_7(1,2,3)$: exact $\mathrm{FAS} = \mathrm{LP}_{\mathrm{FAS}} = \nu_{\mathrm{arc}} = 1, 3, 6$ (`IG_FAS = 1.000000`, primal-dual certified `ok = 1`).
  - Paley tournament $T_7$ ($\mathrm{QR}_7 = \{1, 2, 4\}$): exact $\mathrm{FAS} = \mathrm{LP}_{\mathrm{FAS}} = \nu_{\mathrm{arc}} = 7$ (Fano $\mathrm{STS}(7)$ decomposition into 7 arc-disjoint 3-cycles), while $\mathrm{DFVS} = 4$, $\mathrm{LP}_{\mathrm{DFVS}} = 7/3 \approx 2.333333$, $\nu_{\mathrm{vert}} = 2$ (Younger ratio `2.000`, DFVS LP gap `12/7`).
- **Petersen graph:** Exact $\mathrm{UFVS} = 3$ (B&B = brute-force), exact $\nu_u = 2$, Erdős–Pósa ratio **`3/2 = 1.500000`**.
- **100 random digraphs ($n = 6..10$):** `0` discrepancies between DP and B&B solvers, `0` LP certification failures, and `0` violations of $\nu_{\mathrm{arc}} \le \mathrm{LP}_{\mathrm{FAS}} \le \mathrm{FAS}$, $\nu_{\mathrm{vert}} \le \mathrm{LP}_{\mathrm{DFVS}} \le \mathrm{DFVS}$, or $\nu_u \le \mathrm{UFVS}$.

---

## 3. Instrument 1 — Functional Collapse `[P1]`, $2$-Adic Syracuse Digraphs `[P2]` & Prime Schreier Digraphs `[P3]`

### 3.1 Theorem `[P1]` — Exact Functional-Graph Cycle-Duality Collapse
Let $G_f = (V, \{(x, f(x))\})$ be any finite functional digraph and let $G_f^\circ$ drop self-loops. Because every vertex has out-degree $1$, each weak connected component of $G_f$ consists of a unique directed cycle $C_i$ with rooted in-trees attached to vertices of $C_i$. Removing the in-trees leaves $c_{\ge 2}(f)$ pairwise vertex- and arc-disjoint directed cycles of length $\ge 2$. Breaking each cycle requires at least $1$ arc (or vertex), and removing one arc (or vertex) per cycle yields a DAG; hence:
$$\mathrm{FAS}(G_f^\circ) = \mathrm{DFVS}(G_f^\circ) = \mathrm{LP}_{\mathrm{FAS}}(G_f^\circ) = \mathrm{LP}_{\mathrm{DFVS}}(G_f^\circ) = \nu_{\mathrm{arc}}(G_f^\circ) = \nu_{\mathrm{vert}}(G_f^\circ) = c_{\ge 2}(f).$$
Passing to the simple undirected shadow $U_f$ collapses every $2$-cycle into a single undirected edge (creating no undirected cycle), leaving $c_{\ge 3}(f)$ vertex-disjoint simple cycles of length $\ge 3$, so $\mathrm{UFVS}(U_f) = \nu_u(U_f) = c_{\ge 3}(f)$. $\square$

**Verification `[C]`:** Across all `70` modular Collatz functional maps $f_{q,d}(x) = x/2$ ($x$ even), $(qx+d) \bmod p$ ($x$ odd) for `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` and `14` primes $p \in [5, 61]$ (`214` total directed cycles, `91` cycles of length $\ge 3$), every identity holds with **`0` discrepancies**.

### 3.2 Theorem `[P2]` — Universal $2$-Adic Syracuse Digraphs $\vec{H}_k^{(q,d)}$ & Dual-Hub Exact Split
Let $\vec{H}_k^{(q,d)}$ be the $2$-adic Syracuse reachability digraph on $N = 2^{k-1}$ odd residues $(\mathbb{Z}/2^k\mathbb{Z})^\times$, and let $\vec{H}_k^{\mathrm{univ}} := \vec{H}_k^{(1,-1)}$.

1. **Universal Conjugacy & Exact Arc/Self-Loop Census (`[P2a]`):** The Lagarias–Bernstein $k$-step Terras parity bijection conjugates $\vec{H}_k^{(q,d)} \cong \vec{H}_k^{\mathrm{univ}}$ for all odd $(q, d)$ and $k \ge 1$ (`0` adjacency errors across $k = 3..7$ and all 5 maps). In $\vec{H}_k^{\mathrm{univ}}$, every vertex $y$ has exact in-degree $k$ (one predecessor $2^v y + 1 \pmod{2^k}$ for each $v \in \{1, \dots, k-1\}$, plus the universal out-hub $r_0 = 1$ with $v \ge k$), giving $k N$ total arcs. A residue $r$ has a self-loop iff $(2^v - 1)r \equiv -1 \pmod{2^k}$ ($1 \le v \le k-1$) or $r = 1$ ($v \ge k$). Since $2^v - 1$ is odd and $r_v - 1 \equiv 2^v r_v \pmod{2^k}$ fixes $v_2(r_v - 1) = v$ uniquely, $\vec{H}_k^{(q,d)}$ has **exact self-loop count $L_{\mathrm{self}} = k$** and **exact loop-free arc count $|A(\vec{H}_k^\circ)| = k(2^{k-1}-1)$**.
2. **Exact $\binom{k}{2}$ Digon Theorem & Induced $V_3$ DAG (`[P2b]`):**
   - For every unordered pair of distinct valuations $\{a, b\} \subset \{1, \dots, k\}$ (with $v = k$ representing $r_0 = 1$), the coupled congruences $r \equiv 2^a s + 1$ and $s \equiv 2^b r + 1 \pmod{2^k}$ reduce to $(2^{a+b}-1)r \equiv -(2^a+1) \pmod{2^k}$ (or $r = 2^a+1, s = 1$ when $b = k$). Since $2^{a+b}-1$ is odd, every pair $\{a, b\}$ determines a **unique** digon $r_{a,b} \leftrightarrow s_{a,b}$ with $v_2(r_{a,b}-1) = a$ and $v_2(s_{a,b}-1) = b$. Hence $\vec{H}_k^{(q,d),\circ}$ contains **exactly $\binom{k}{2}$ pairwise arc-disjoint digons**, forcing $\mathrm{FAS}(\vec{H}_k^\circ) \ge \mathrm{LP}_{\mathrm{FAS}}(\vec{H}_k^\circ) \ge \nu_{\mathrm{arc}}(\vec{H}_k^\circ) \ge \binom{k}{2}$.
   - On $V_3 = \{r \equiv 3 \pmod 4\}$ (size $N/2$), every $r = 2m + 1 \in V_3$ has $v_2(r-1) = 1$, and both loop-free out-neighbors $y \in \{m, m + 2^{k-1}\} \setminus \{r\}$ satisfy $v_2(y+1) = v_2(r+1) - 1 < v_2(r+1)$. Thus $\vec{H}_k^{\mathrm{univ},\circ}[V_3]$ is an **exact induced DAG**, giving $\mathrm{DFVS}(\vec{H}_k^\circ) \le N/2$.
3. **Exact Dual-Hub Decomposition (`[P2c]`):** Both hubs $H = \{r_0, r_{k-1}\}$ ($r_0 = 1, r_{k-1} = 1 + 2^{k-1}$) have loop-free out-degree $N - 1$ and loop-free in-degree $k - 1$. Partition $A(\vec{H}_k^\circ) = A_H \sqcup A(\widetilde{H}_k^{\mathrm{univ}})$ where $\widetilde{H}_k^{\mathrm{univ}} := \vec{H}_k^{\mathrm{univ},\circ} - H$. Inside $A_H$, the $k - 2$ digons $\{u \leftrightarrow r_0 : u \in N^-(r_0) \setminus H\}$, the $k - 2$ digons $\{w \leftrightarrow r_{k-1} : w \in N^-(r_{k-1}) \setminus H\}$, and the hub digon $r_0 \leftrightarrow r_{k-1}$ form **$2k - 3$ pairwise arc-disjoint digons** contained entirely in $A_H$. Conversely, deleting the $2k - 3$ arcs $F_H = \{(u, r_0), (w, r_{k-1}) : u, w \notin H\} \cup \{(r_{k-1}, r_0)\}$ makes every remaining arc in $A_H$ point strictly from $H$ to $V \setminus H$ (and $r_0 \to r_{k-1}$), so **no directed cycle in $\vec{H}_k^\circ - F_H$ can touch $H$**. Consequently, placing $(r_0, r_{k-1})$ at the front of an optimal ordering of $\widetilde{H}_k^{\mathrm{univ}}$ proves exact equality for all three invariants:
   $$\mathrm{FAS}(\vec{H}_k^\circ) = (2k-3) + \mathrm{FAS}(\widetilde{H}_k^{\mathrm{univ}}), \qquad \mathrm{LP}_{\mathrm{FAS}}(\vec{H}_k^\circ) = (2k-3) + \mathrm{LP}_{\mathrm{FAS}}(\widetilde{H}_k^{\mathrm{univ}}), \qquad \nu_{\mathrm{arc}}(\vec{H}_k^\circ) = (2k-3) + \nu_{\mathrm{arc}}(\widetilde{H}_k^{\mathrm{univ}}). \qquad \square$$

**Computed Table `[C]` — Universal $\vec{H}_k^{\mathrm{univ},\circ}$ and Hub-Punctured $\widetilde{H}_k^{\mathrm{univ}}$ ($k = 3..7$, `0` split errors):**

| $k$ | $N$ | Loops | $|A|$ | $\binom{k}{2}$ | $\mathrm{FAS}$ | $\mathrm{LP}_{\mathrm{FAS}}$ | $\nu_{\mathrm{arc}}$ | $\mathrm{IG}_{\mathrm{FAS}}$ | $\mathrm{DFVS}$ | $\mathrm{LP}_{\mathrm{DFVS}}$ | $\nu_{\mathrm{vert}}$ | $\mathrm{Yng}$ | $\mathrm{UFVS}$ | $\nu_u$ | $\widetilde{\mathrm{SCC}}$ | $\widetilde{\mathrm{FAS}}$ | $\widetilde{\mathrm{LP}}$ | $\widetilde{\mathrm{DFVS}}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 4 | 3 | 9 | 3 | `3` | `3.0000` | `3` | `1.0000` | `2` | `1.5000` | `1` | `2.00` | `2` | `1` | `1` | `0` | `0.0000` | `0` |
| 4 | 8 | 4 | 28 | 6 | `7` | `7.0000` | `7` | `1.0000` | `3` | `3.0000` | `3` | `1.00` | `3` | `2` | `5` | `2` | `2.0000` | `1` |
| 5 | 16 | 5 | 75 | 10 | `14` | `14.0000` | `14` | `1.0000` | `6` | `5.5000` | `5` | `1.20` | `7` | `5` | `13` | `7` | `7.0000` | `4` |
| 6 | 32 | 6 | 186 | 15 | `26*` | `25.0000` | — | `<=1.0400` | `10` | `10.0000` | — | — | — | — | `29` | — | `16.0000` | `8` |
| 7 | 64 | 7 | 441 | 21 | `49*` | `45.0000` | — | `<=1.0889` | `18` | `17.5000` | — | — | — | — | `61` | — | `34.0000` | `16` |

*(`*` denotes certified Eades–Lin–Smyth + reinsertion upper bound when $\widetilde{\mathrm{SCC}} > 20$; all $\mathrm{LP}_{\mathrm{FAS}}$, $\mathrm{LP}_{\mathrm{DFVS}}$, and $\mathrm{DFVS}$ entries are 100% exact and primal-dual certified.)*

**Structural Observation (`[C][H]`):** On $k = 3..7$, exact $\mathrm{LP}_{\mathrm{FAS}}(\vec{H}_k^\circ)$ is integer-valued (`3, 7, 14, 25, 45`), with exact equality $\mathrm{FAS} = \mathrm{LP}_{\mathrm{FAS}} = \nu_{\mathrm{arc}}$ certified for $k = 3, 4, 5$; meanwhile exact $\mathrm{DFVS}(\vec{H}_k^\circ) = 2 + \mathrm{DFVS}(\widetilde{H}_k^{\mathrm{univ}})$ follows `2, 3, 6, 10, 18` ($= 2 + 2^{k-3}$ for $k = 5, 6, 7$), with an alternating parity pattern in the fractional DFVS LP gap: **zero gap** at even $k$ (`k=4: 3/3`, `k=6: 10/10`) vs. **exact half-integral gap $1/2$** at odd $k$ (`k=3: 2 vs 1.5`, `k=5: 6 vs 5.5`, `k=7: 18 vs 17.5`).

### 3.3 Theorem `[P3]` — Prime Schreier Scaling Rigidity, Eulerian Randomness & Certified Strict FAS LP Gaps
On the multi-valuation prime Schreier digraph $\vec{\mathcal{S}}_p^{(q,d)}(V_{\max})$ ($V = \mathbb{Z}/p\mathbb{Z}$, arcs $x \to 2^{-v}(qx+d) \bmod p$ for $v \in \{1, \dots, V_{\max}\}$, loopless):
- **`[P3]` Exact Scaling Isomorphism:** For every odd prime $p \nmid 2qd$, the bijection $\psi_d(x) \equiv dx \pmod p$ satisfies $g_v^{(q,d)}(\psi_d(x)) = \psi_d(g_v^{(q,1)}(x))$, yielding $\vec{\mathcal{S}}_p^{(q,1)}(V_{\max}) \cong \vec{\mathcal{S}}_p^{(q,d)}(V_{\max})$ (`159/159` directed adjacency checks across `14` primes $p \in [5, 61]$, $V_{\max} \in \{2, 3, 4\}$, $d \in \{-1, 5, 7, -5\}$: **`0` errors**). Every FAS, DFVS, UFVS, cycle-packing, Younger ratio, and fractional LP gap is therefore **bit-for-bit identical across `3x+1`, `3x-1`, and `3x+5`** for all $p \ge 7$.
- **`[C]` Small-Prime Exact Atlas ($p \in \{5, 7, 11, 13, 17, 19\}$, $V_{\max} \in \{2, 3, 4\}$, plus exact $p = 23, V = 2$):**
  - Across **every** tested small prime $p \le 19$ ($V \in \{2, 3, 4\}$) and all five $p = 23, V = 2$ families (`3x+1`: `7`, `5x+1`: `8`, `7x+1`: `7`, `Abel3`: `8`, `Abel5`: `4`), exact $\mathrm{FAS} = \mathrm{LP}_{\mathrm{FAS}}$ (`IG_FAS = 1.000000`, `0` strict FAS LP gaps).
  - In contrast, **Younger ratios $\mathrm{DFVS}/\nu_{\mathrm{vert}} > 1$** occur on **`17`** small-prime Collatz Schreier instances, peaking at **`2.000`** (`7x+1`, $p=5, V=2$: $\mathrm{DFVS}=2, \nu_{\mathrm{vert}}=1, \mathrm{LP}_{\mathrm{DFVS}}=1.5$) and **`1.500`** (`3x+1`, $p=11, V=2$: $\mathrm{DFVS}=3, \nu_{\mathrm{vert}}=2, \mathrm{LP}_{\mathrm{DFVS}}=2.5$); at $p=23, V=2$, `Abel3` hits exact DFVS LP gap **`15/11 = 1.363636`** ($\mathrm{DFVS}=6, \mathrm{LP}_{\mathrm{DFVS}} = 22/5 = 4.4$).
- **`[C]` Six Primal-Dual Certified Strictly Positive FAS LP Integrality Gap Witnesses ($p \in [23, 61]$):**
  Because $\mathrm{FAS}(D) \in \mathbb{Z}_{\ge 0}$, every primal-dual certified strictly fractional value of $\mathrm{LP}_{\mathrm{FAS}}(D)$ rigorously proves $\mathrm{FAS}(D) \ge \lceil \mathrm{LP}_{\mathrm{FAS}}(D) \rceil > \mathrm{LP}_{\mathrm{FAS}}(D)$ without exponential enumeration:

| Family | $p$ | $V_{\max}$ | $|A|$ | Certified $\mathrm{LP}_{\mathrm{FAS}}$ | $\lceil \mathrm{LP}_{\mathrm{FAS}} \rceil$ | $\mathrm{FAS}_{\mathrm{UB}}$ | Certified $\mathrm{IG}_{\mathrm{FAS}}$ Lower Bound |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`5x+1`** | `53` | `2` | `103` | `15.333333` (`46/3`) | `16` | `21` | **`>= 24/23 = 1.043478`** |
| **`7x+1`** | `43` | `2` | `83` | `13.500000` (`27/2`) | `14` | `18` | **`>= 28/27 = 1.037037`** |
| **`7x+1`** | `41` | `3` | `118` | `24.333333` (`73/3`) | `25` | `29` | **`>= 75/73 = 1.027397`** |
| **`3x+1`** ($\equiv$ `3x-1`, `3x+5`) | `31` | `3` | `88` | `18.500000` (`37/2`) | `19` | `21` | **`>= 38/37 = 1.027027`** |
| **`3x+1`** ($\equiv$ `3x-1`, `3x+5`) | `53` | `3` | `154` | `30.333333` (`91/3`) | `31` | `35` | **`>= 93/91 = 1.021978`** |
| **`3x+1`** ($\equiv$ `3x-1`, `3x+5`) | `61` | `3` | `178` | `34.750000` (`139/4`) | `35` | `46` | **`>= 140/139 = 1.007194`** |

- **`[C]` Large-Prime Aggregate ($8$ primes $p \in \{23, 29, 31, 37, 41, 43, 53, 61\}$, `RandP` = degree-matched random $V_{\max}$-permutation Eulerian control):**

| Family | $V_{\max}$ | Avg $\mathrm{FAS}_{\mathrm{UB}}/m$ | Avg $\mathrm{LP}_{\mathrm{FAS}}/m$ | Avg $\mathrm{UB}/\mathrm{LP}$ | Avg $\mathrm{DFVS}/p$ | Avg $\mathrm{LP}_{\mathrm{DFVS}}/p$ | Avg $\mathrm{DFVS}/\mathrm{LP}_D$ | Frac $\mathrm{LP}_{\mathrm{FAS}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` ($\equiv$ `3x-1`, `3x+5`) | 2 | `0.20182` | `0.16752` | `1.21140` | `0.20778` | `0.19688` | `1.06070` | `0/8` |
| `5x+1` | 2 | `0.20185` | `0.17173` | `1.18421` | `0.22688` | `0.21508` | `1.06691` | `1/8` |
| `7x+1` | 2 | `0.20052` | `0.16812` | `1.20270` | `0.21686` | `0.21328` | `1.02048` | `1/8` |
| `Abel3` ($p \mid d$) | 2 | `0.20666` | `0.13255` | `1.66526` | `0.17886` | `0.15691` | `1.16908` | `0/8` |
| `Abel5` ($p \mid d$) | 2 | `0.20542` | `0.16667` | `1.28131` | `0.21925` | `0.21013` | `1.07058` | `0/8` |
| `RandP` (Eulerian) | 2 | `0.21578` | `0.17593` | `1.22850` | `0.21117` | `0.19666` | `1.07489` | `1/8` |
| `3x+1` ($\equiv$ `3x-1`, `3x+5`) | 3 | `0.25256` | `0.21366` | `1.18350` | `0.27750` | `0.27093` | `1.02662` | `3/8` |
| `5x+1` | 3 | `0.25771` | `0.22187` | `1.16557` | `0.29416` | `0.28786` | `1.02340` | `0/8` |
| `7x+1` | 3 | `0.25036` | `0.21063` | `1.19225` | `0.27928` | `0.26605` | `1.05113` | `1/8` |
| `Abel3` ($p \mid d$) | 3 | `0.23036` | `0.18326` | `1.36706` | `0.23716` | `0.21633` | `1.09541` | `0/8` |
| `Abel5` ($p \mid d$) | 3 | `0.24571` | `0.20163` | `1.25531` | `0.26388` | `0.24444` | `1.10021` | `0/8` |
| `RandP` (Eulerian) | 3 | `0.26546` | `0.21690` | `1.22936` | `0.29365` | `0.26492` | `1.11375` | `3/8` |

**Diagnosis (`[R]`):** Because each generator $g_v(x) = 2^{-v}(qx+d) \bmod p$ is a bijection on $\mathbb{Z}/p\mathbb{Z}$, $\vec{\mathcal{S}}_p^{(q,d)}(V_{\max})$ is $V_{\max}$-in- and $V_{\max}$-out-regular (Eulerian). Against the degree-matched `RandP` Eulerian control (eliminating the source-stripping artifact of non-Eulerian out-regular random digraphs), all non-Abelian Collatz Schreier families (`3x+1`, `5x+1`, `7x+1`) match generic random permutation-union digraphs across $\mathrm{LP}_{\mathrm{FAS}}/m$, $\mathrm{DFVS}/p$, $\mathrm{DFVS}/\mathrm{LP}_{\mathrm{DFVS}}$, and fractional LP incidence (`3/8` vs. `3/8` at $V=3$). Only the homogeneous Abelian Cayley family `Abel3` ($p \mid d$) sits systematically lower (`LP_FAS/m = 0.1326`, `DFVS/p = 0.1789` at $V=2$) due to Abelian group commutativity and disconnected subgroup orbits.

---

## 4. Instrument 2 — Global Non-Modular $2$-Map Overlays & Stopping-Time Visibility Graphs `[C][R]`

### 4.1 Global Non-Modular $2$-Map Syracuse Overlay Digraphs $D_{\mathrm{over}}(M_1, M_2; N)$ `[C]`
On odd integer windows $V_N = \{1, 3, \dots, 2N-1\}$ ($N \in \{64, 128, 256\}$), overlaying the exact in-window forward Syracuse edges of two distinct maps $(M_1, M_2)$ breaks both functional-graph collapse and modular conjugacy:

| Pair | $N=64$ (`|A|`, MaxSCC, $\mathrm{FAS}_{\mathrm{UB}}$, $\mathrm{MAS}$, $\mathrm{DFVS}$, $\mathrm{UFVS}$) | $N=128$ (`|A|`, MaxSCC, $\mathrm{FAS}_{\mathrm{UB}}$, $\mathrm{MAS}$) | $N=256$ (`|A|`, MaxSCC, $\mathrm{FAS}_{\mathrm{UB}}$, $\mathrm{MAS}$) |
|---|---|---|---|
| `3x+1 U 3x-1` | `105`, `34`, `5`, `0.95238`, `3`, `11` | `211`, `72`, `10`, `0.95261` | `425`, `132`, `15`, `0.96471` |
| `3x+1 U 3x+5` | `103`, `23`, `8`, `0.92233`, `5`, `11` | `209`, `52`, `13`, `0.93780` | `423`, `108`, `15`, `0.96454` |
| `3x-1 U 3x+5` | `104`, `36`, `11`, `0.89423`, `6`, `11` | `210`, `71`, `14`, `0.93333` | `424`, `135`, `32`, `0.92453` |
| `3x+1 U 5x+1` | `93`, `42`, `10`, `0.89247`, `5`, `9` | `188`, `78`, `19`, `0.89894` | `378`, `152`, `34`, `0.91005` |
| `3x-1 U 5x+1` | `93`, `39`, `7`, `0.92473`, `5`, `11` | `188`, `68`, `13`, `0.93085` | `378`, `120`, `25`, `0.93386` |
| `3x+5 U 5x+1` | `92`, `34`, `8`, `0.91304`, `5`, `9` | `187`, `64`, `17`, `0.90909` | `377`, `140`, `35`, `0.90716` |

**Diagnosis (`[R]`):** All six overlays remain strongly acyclic ($\rho_{\mathrm{MAS}} \in [0.892, 0.965]$). Pairs of contracting $q = 3$ maps (`3x+1 U 3x-1`, `3x+1 U 3x+5`) have $\rho_{\mathrm{MAS}} \approx 0.965$ at $N = 256$ ($\mathrm{FAS}_{\mathrm{UB}} = 15$), while pairing contracting $q = 3$ with expanding `5x+1` (or pairing two multi-cycle maps `3x-1 U 3x+5`) creates counter-flow cycles lifting $\mathrm{FAS}_{\mathrm{UB}}$ to `25–35` ($\rho_{\mathrm{MAS}} \approx 0.907\text{--}0.934$). Nothing isolates `3x+1` beyond its known absence of extra small-integer cycles.

### 4.2 Stopping-Time & $4$-Step Valuation Natural Visibility Graphs (`25` disjoint windows $\times L = 16$, `25` shuffles/window) `[C][R]`
On each window of $L = 16$ consecutive odd integers ($x \in [101, 899]$), we compute exact $\mathrm{UFVS}(G_{\mathrm{NVG}})$, $\alpha_{\mathrm{for}} = 1 - \mathrm{UFVS}/L$, exact $\nu_u$, Erdős–Pósa ratio $\mathrm{UFVS}/\nu_u$, and exact $\mathrm{DFVS}/\mathrm{FAS}$ on the peak-reversing directed visibility orientation (rim $i \to i+1$, chords $j \to i$ iff $y_j \ge y_i$):

| Series / Map | Avg $|E|$ | $\mathrm{UFVS}/L$ (`Shuf`, $z$) | $\alpha_{\mathrm{for}}$ | $\nu_u/L$ | $\mathrm{EP}$ (`Shuf`) | Dir $\mathrm{DFVS}/L$ | Dir $\mathrm{FAS}/|E|$ (`Shuf`) |
|---|---:|---|---:|---:|---|---:|---|
| **StopTime:** `3x+1` | `32.44` | `0.3300` (`0.3439`, `-1.23`) | `0.6700` | `0.2650` | `1.2520` (`1.3139`) | `0.2025` | `0.1306` (`0.1234`) |
| **StopTime:** `3x-1` | `37.72` | `0.3600` (`0.3412`, `+1.80`) | `0.6400` | `0.2575` | `1.4020` (`1.2824`) | `0.1850` | `0.1051` (`0.1074`) |
| **StopTime:** `3x+5` | `35.96` | `0.3575` (`0.3434`, `+1.46`) | `0.6425` | `0.2675` | `1.3460` (`1.2814`) | `0.1750` | `0.1019` (`0.1110`) |
| **$S_4(x)$:** `3x+1` | `35.60` | `0.3725` (`0.3252`, `+4.69`) | `0.6275` | `0.2600` | `1.4400` (`1.2459`) | `0.2050` | `0.1216` (`0.1190`) |
| **$S_4(x)$:** `3x-1` | `31.44` | `0.3425` (`0.3271`, `+1.42`) | `0.6575` | `0.2650` | `1.2900` (`1.2597`) | `0.2000` | `0.1204` (`0.1219`) |
| **$S_4(x)$:** `3x+5` | `31.36` | `0.2900` (`0.3238`, `-3.15`) | `0.7100` | `0.2550` | `1.1380` (`1.2442`) | `0.2300` | `0.1424` (`0.1149`) |
| **$S_4(x)$:** `5x+1` | `32.92` | `0.3075` (`0.3257`, `-1.80`) | `0.6925` | `0.2575` | `1.1920` (`1.2507`) | `0.2175` | `0.1259` (`0.1209`) |
| **$S_4(x)$:** `7x+1` | `33.56` | `0.3225` (`0.3256`, `-0.29`) | `0.6775` | `0.2450` | `1.3313` (`1.2488`) | `0.1800` | `0.1079` (`0.1196`) |

**Red-Team Diagnosis (`[R]`):** Global stopping-time visibility graphs of `3x+1` sit squarely inside the shuffled null (`z = -1.23`, $\mathrm{EP} = 1.252$ vs. `1.314`) and within the same band as `3x-1` and `3x+5`. The opposite-sign $z$-scores on the $4$-step valuation sum $S_4(x)$ (`3x+1`: `+4.69` vs. `3x+5`: `-3.15`) are a purely finite-horizon $2$-adic congruence artifact: $S_4(x)$ is periodic mod $2^k$ along $x, x+2, \dots$, creating deterministic alternating high-low peak fans destroyed by shuffling, with zero global Diophantine content.

---

## 5. Instrument 3 — Split-Peak Max-Flow Theorem `[P4]` & Stratified Real-Cycle Atlas `[P5][R2]`

### 5.1 Theorem `[P4]` — Peak-Blocking DFVS Collapse, Exact Split-Peak Menger / Max-Flow FAS & Refutation of the Single-Cut Conjecture (`[R1]`)
Given any cyclic valuation vector $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{R}^L$ ($L \ge 3$), define the canonical rotation-invariant forward cyclic visibility digraph $\vec{G}_{\mathrm{NVG}}^+(\mathbf{v})$ on $\mathbb{Z}/L\mathbb{Z}$ by including directed arc $i \to j = (i + \Delta) \bmod L$ for $1 \le \Delta \le \lfloor (L-1)/2 \rfloor$ iff every intermediate vertex $k = (i+r)\bmod L$ ($0 < r < \Delta$) satisfies strict natural visibility $\Delta \cdot v_k < (\Delta - r)v_i + r v_j$.

1. **Peak-Blocking DFVS Collapse (`[P4a]`):** Let $t^* \in \arg\max_i v_i$ be any global maximum of $\mathbf{v}$. No arc $i \to (i+\Delta)\bmod L$ can have $t^*$ as an interior point $k = (i+r)\bmod L$ ($0 < r < \Delta$), because visibility would require $v_{t^*} < (1 - r/\Delta)v_i + (r/\Delta)v_j \le \max(v_i, v_j) \le v_{t^*}$, a contradiction. Hence every arc of $\vec{G}_{\mathrm{NVG}}^+(\mathbf{v}) - \{t^*\}$ goes strictly forward along the linear order $(t^*+1, t^*+2, \dots, t^*+L-1) \pmod L$, making $\vec{G}_{\mathrm{NVG}}^+(\mathbf{v}) - \{t^*\}$ a DAG. Since the rim cycle $C_L$ is always present ($\Delta = 1$),
   $$\mathrm{DFVS}\!\left(\vec{G}_{\mathrm{NVG}}^+(\mathbf{v})\right) \equiv \nu_{\mathrm{vert}}\!\left(\vec{G}_{\mathrm{NVG}}^+(\mathbf{v})\right) \equiv \mathrm{LP}_{\mathrm{DFVS}}\!\left(\vec{G}_{\mathrm{NVG}}^+(\mathbf{v})\right) \equiv 1 \qquad \forall L \ge 3,\ \forall \mathbf{v} \in \mathbb{R}^L.$$
2. **Exact Split-Peak Max-Flow Theorem & Lucchesi–Younger Equality on Non-Planar Visibility Digraphs (`[P4b]`):** Split $t^*$ into a source $t^*_{\mathrm{out}}$ (inheriting all out-arcs of $t^*$) and a sink $t^*_{\mathrm{in}}$ (inheriting all in-arcs of $t^*$), producing a DAG $\mathcal{D}^*(\mathbf{v})$. Because every directed cycle of $\vec{G}_{\mathrm{NVG}}^+(\mathbf{v})$ passes through $t^*$ exactly once (`[P4a]`), simple directed cycles of $\vec{G}_{\mathrm{NVG}}^+(\mathbf{v})$ correspond **bijectively** to directed $t^*_{\mathrm{out}} \to t^*_{\mathrm{in}}$ paths in $\mathcal{D}^*(\mathbf{v})$. Consequently, $F \subseteq A$ is a Feedback Arc Set of $\vec{G}_{\mathrm{NVG}}^+(\mathbf{v})$ iff $F$ is a $t^*_{\mathrm{out}}$–$t^*_{\mathrm{in}}$ edge cut in $\mathcal{D}^*(\mathbf{v})$. By the Max-Flow Min-Cut Theorem (and Menger's Theorem for $w \equiv 1$), for **every** non-negative arc weight $w : A \to \mathbb{R}_{\ge 0}$:
   $$\mathrm{FAS}_w\!\left(\vec{G}_{\mathrm{NVG}}^+(\mathbf{v})\right) = \mathrm{LP}_{\mathrm{FAS}, w}\!\left(\vec{G}_{\mathrm{NVG}}^+(\mathbf{v})\right) = \mathrm{MaxFlow}_w\!\left(\mathcal{D}^*(\mathbf{v});\, t^*_{\mathrm{out}} \to t^*_{\mathrm{in}}\right),$$
   and in the unweighted case $\mathrm{FAS} = \mathrm{LP}_{\mathrm{FAS}} = \nu_{\mathrm{arc}}$ (**exact zero FAS LP integrality gap $\mathrm{IG}_{\mathrm{FAS}} \equiv 1$** despite crossing visibility chords making $\vec{G}_{\mathrm{NVG}}^+$ non-planar!), computable in $O(L |A|)$ time for all $L$. $\square$
3. **Refutation of the Single-Cut Conjecture (`[P4c]`, `[R1]`):** Every single cyclic gap cut $(t, t+1)$ corresponds to a *contiguous* $t^*_{\mathrm{out}}$–$t^*_{\mathrm{in}}$ cut $S_t = \{t^*_{\mathrm{out}}, t^*+1, \dots, t\}$ in $\mathcal{D}^*(\mathbf{v})$, giving $\mathrm{FAS}_w \le \min_t \mathrm{cut}_w(t)$. However, **non-contiguous Menger cuts strictly beat all single cyclic cuts**:
   - **Explicit unweighted NVG counterexample ($L = 9$):** $\mathbf{v} = (9, 1, 1, 3, 11, 8, 4, 5, 7)$ has global peak $t^* = 4$ ($v_4 = 11$) and secondary peak $v_0 = 9$ blocking chords from $\{5, 6, 7, 8\}$ to $\{1, 2, 3\}$. Every single cyclic gap satisfies $\mathrm{cut}(t) \ge 3$, yet the non-contiguous cut $S = \{4_{\mathrm{out}}, 7, 8\}$ has outgoing cut-set $\{4 \to 5,\ 8 \to 0\}$ of size **`2`**, certifying **$\mathrm{FAS} = 2 < 3 = \min_t \mathrm{cut}(t)$** (topological order `4, 7, 8, 5, 6, 0, 1, 2, 3`).
   - **Weighted real-cycle counterexamples (`22/287` real cycles):** With valuation arc weights $w(i, j) = v_i + v_j$, **`22/287`** real Collatz cycles satisfy strict $\mathrm{WFAS} < \min_t \mathrm{wcut}(t)$, including `3x-139` ($x_{\min} = 2707, L = 7$: $\mathrm{WFAS} = 8 < 9$), `3x-139` ($x_{\min} = 2963, L = 7$: $8 < 9$), `3x-193` ($x_{\min} = 5617, L = 19$: $23 < 24$), `3x-131` ($x_{\min} = 7471, L = 24$: $32 < 34$), and the landmark `80`-step cycle `3x+143` ($x_{\min} = 7, L = 80$: $\mathrm{WFAS} = 65 < 66$).
   - **Exact verification (`[C]`):** `0` mismatches for `[P4a]` across all `287/287` real cycles; `0` mismatches for `[P4b]` (`Split-Peak Max-Flow == Exact Bitmask FAS DP`, unweighted & weighted) across all `216/216` real cycles ($L \le 18$) and all `1,500/1,500` random NVGs ($L = 5..14$, `1` unweighted and `39` weighted non-contiguous cuts); `28/500` general forward circular-arc digraphs ($L = 6..13$) also satisfy $\mathrm{FAS} < \min_t \mathrm{cut}(t)$.

### 5.2 Stratified Real-Cycle Atlas & Rotation-Invariance Audit `[C][P5][R2]`
Exhaustive search ($x_{\min} \le 10^5$, $\gcd(x_{\min}, |d|) = 1$, $L \ge 5$) yields **`212`** primitive `3x+d` cycles ($|d| \le 199, 3 \nmid d$: **Stratum A** $x_{\min} < |d|$ has `92` for $d > 0$ and **`0` for $d < 0$**; **Stratum B** $x_{\min} \ge |d|$ has `120`: `41` $d > 0$, `79` $d < 0$) and **`75`** primitive `5x+d` cycles ($|d| \le 99, 5 \nmid d$: `18` Stratum A, `57` Stratum B).

- **Bit-Exact Rotation-Invariance Audit:** Across **`4,208` cyclic shifts** covering all `287` real cycles, all 6 arrangement-sensitive observables — exact $\mathrm{FAS}/|A|$, exact valuation-weighted $\mathrm{WFAS}/W_{\mathrm{tot}}$, exact cut concentration $\mathrm{FAS}/\overline{\mathrm{cut}}$, exact $\mathrm{UFVS}/L$ ($L \le 22$), exact $\nu_u/L$ ($L \le 22$), and exact Erdős–Pósa ratio $\mathrm{UFVS}/\nu_u$ ($L \le 22$) — achieve **`max_diff = 0.000e+00`**.

**Landmark Real Cycles (`[C]`):**

| Map (Str) | $x_{\min}$ | $(L, S)$ | $|A|$ | $\mathrm{FAS}$ (`Cut`) | $\mathrm{WFAS}$ (`WCut`) | $\mathrm{FAS}/|A|$ | $\mathrm{FAS}/\overline{\mathrm{cut}}$ | $\mathrm{UFVS}/L$ | $\nu_u/L$ | $\mathrm{EP}$ |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` (B) | `17` | `(7, 11)` | `14` | `3` (`3`) | `9` (`9`) | `0.21429` | `0.87500` | `0.2857` | `0.2857` | `1.000` |
| `3x+5` (B) | `187` | `(17, 27)` | `41` | `4` (`4`) | `15` (`15`) | `0.09756` | `0.66019` | `0.2941` | `0.2353` | `1.250` |
| `3x+5` (B) | `347` | `(17, 27)` | `44` | `5` (`5`) | `25` (`25`) | `0.11364` | `0.66406` | `0.2941` | `0.2941` | `1.000` |
| `3x-185` (B) | `1273` | `(28, 44)` | `82` | `5` (`5`) | `28` (`28`) | `0.06098` | `0.52434` | — | — | — |
| `3x-121` (B) | `1085` | `(28, 44)` | `85` | `5` (`5`) | `31` (`31`) | `0.05882` | `0.38997` | — | — | — |
| `3x+125` (B) | `899` | `(74, 118)` | `217` | `3` (`3`) | `26` (`26`) | `0.01382` | `0.21449` | — | — | — |
| `3x+143` (A) | `7` | `(80, 140)` | `257` | `7` (`7`) | **`65` (`66`)** | `0.02724` | `0.38889` | — | — | — |

**Stratified Null Comparison (`MC = 100` draws of $\mathcal{P}(\mathbf{v})$ and `100` draws of $\mathcal{G}(L, S)$ per cycle):**

| Stratum ($n$) | Null | $\bar{z}(\mathrm{FAS})$ | $\bar{z}(\mathrm{WFAS})$ | $\bar{z}(\mathrm{asym})$ | $\bar{z}(\mathrm{UFVS})$ | $\bar{z}(\nu_u)$ | $\bar{z}(\mathrm{EP})$ | $\max|Z_{\mathrm{St}}|$ | $n_{\mathrm{u}}$ ($L \le 22$) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d` Str. A (`92`) | $\mathcal{P}(\mathbf{v})$ | `+0.0212` | `+0.1265` | `+0.0369` | `+0.0014` | `-0.1847` | `+0.2052` | `1.667` | `62` |
| `3x+d` Str. A (`92`) | $\mathcal{G}(L, S)$ | `+0.0727` | `+0.1270` | `+0.0707` | `+0.0718` | `-0.1302` | `+0.2501` | `2.047` | `67` |
| **`3x+d` Str. B (`120`)** | $\mathcal{P}(\mathbf{v})$ | `+0.1370` | `+0.0977` | `+0.1501` | `-0.0191` | `-0.0363` | `+0.0334` | `1.582` | `82` |
| **`3x+d` Str. B (`120`)** | $\mathcal{G}(L, S)$ | `+0.0512` | `-0.0112` | `+0.0510` | `-0.0593` | `-0.1006` | `-0.0116` | `0.955` | `100` |
| `3x+d` Str. B ($d>0$, `41`) | $\mathcal{P}(\mathbf{v})$ | `+0.1626` | `+0.1141` | `+0.2059` | `+0.1412` | `-0.1295` | `+0.2190` | `1.235` | `27` |
| `3x+d` Str. B ($d>0$, `41`) | $\mathcal{G}(L, S)$ | `+0.1372` | `-0.0069` | `+0.1493` | `+0.0147` | `-0.1305` | `+0.1541` | `0.956` | `33` |
| `3x+d` Str. B ($d<0$, `79`) | $\mathcal{P}(\mathbf{v})$ | `+0.1051` | `+0.0729` | `+0.1060` | `-0.0699` | `+0.0476` | `-0.0508` | `0.918` | `55` |
| `3x+d` Str. B ($d<0$, `79`) | $\mathcal{G}(L, S)$ | `+0.0177` | `-0.0065` | `+0.0234` | `-0.1207` | `-0.0133` | `-0.0901` | `0.988` | `67` |
| `5x+d` Str. A (`18`) | $\mathcal{P}(\mathbf{v})$ | `-0.0107` | `-0.1874` | `+0.0448` | `-0.3449` | `+0.2669` | `-0.4404` | `1.706` | `14` |
| `5x+d` Str. A (`18`) | $\mathcal{G}(L, S)$ | `+0.0703` | `-0.1242` | `+0.0990` | `-0.4341` | `+0.2446` | `-0.4761` | `1.844` | `15` |
| `5x+d` Str. B (`57`) | $\mathcal{P}(\mathbf{v})$ | `-0.0725` | `-0.2105` | `-0.0360` | `-0.3773` | `-0.1850` | `-0.1536` | `2.474` | `43` |
| `5x+d` Str. B (`57`) | $\mathcal{G}(L, S)$ | `-0.1112` | `-0.1986` | `-0.0647` | `-0.3652` | `-0.1877` | `-0.1775` | `2.634` | `52` |

---

## 6. Kill-Switch Synthesis & Negative Barrier Verdict `[P5][R2]`

Continent **C415 (Test 442)** is **closed as a Negative Barrier (`0 LOC` Lean)**:
1. **Local Conjugacy Lock (`[P1]`–`[P3]`):** Modular functional Collatz digraphs collapse identically to cycle counts ($\mathrm{FAS} = \mathrm{DFVS} = \nu_{\mathrm{arc}} = \nu_{\mathrm{vert}} = \mathrm{LP}_{\mathrm{FAS}} = c_{\ge 2}$); $2$-adic Syracuse digraphs $\vec{H}_k^{(q,d)}$ are universally conjugate across all odd $(q, d)$ with exact dual-hub decomposition; and prime Schreier digraphs $\vec{\mathcal{S}}_p^{(q,d)}(V_{\max})$ are scaling-isomorphic across `3x+1`, `3x-1`, `3x+5` for all $p \nmid 2qd$ and statistically indistinguishable from degree-matched Eulerian random permutation digraphs `RandP`.
2. **Global & Real-Cycle Blindness (`[P4]`–`[P5]`, `[R2]`):** Global $2$-map overlays and stopping-time visibility graphs reveal only mean drift and finite-horizon $2$-adic periodicity ($|z| = 1.23$ vs. shuffled null on `3x+1` stopping times). On real cycles, every FAS, WFAS, DFVS, UFVS, and Erdős–Pósa functional of $\mathbf{v}$ is structurally blind to the global divisibility condition $(2^S - 3^L) \mid N(\mathbf{v})$, sitting dead-flat inside $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$ across all `3x+d` Stratum B cells ($\max|Z_{\mathrm{St}}| \le 1.582$; Bonferroni-adjusted $p > 0.6$ across all 72 cells including `5x+d` Stratum B).
3. **Reusable Combinatorial Harvest:** While killed as a Collatz proof engine, C415 yields five exact theorems — most notably the exact $\binom{k}{2}$ digon / dual-hub FAS split on $\vec{H}_k^{(q,d)}$ (`[P2]`), six primal-dual certified strict FAS LP integrality gap witnesses in Collatz prime Schreier digraphs (`[P3]`), and the exact Split-Peak Menger / Max-Flow Lucchesi–Younger theorem on non-planar cyclic visibility digraphs alongside explicit unweighted ($L = 9$) and real-cycle weighted ($L = 7..80$) refutations of the single-cyclic-cut conjecture (`[P4]`).

---

# Wave 187B-B — Continent C416 (Elimination Filter Test 443): Dominating Sets ($\gamma$), Independent ($\iota$), Total ($\gamma_t$), Connected ($\gamma_c$) & Roman ($\gamma_R$) Domination, Fractional Domination LP ($\gamma_f$), Vizing's Conjecture & Directed Kernels on Collatz Graphs

> **Epistemic Tags:** `[P]` Proved mathematical theorem; `[C]` Exact computational certification (deterministic strict-C11 suite compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `0` self-test discrepancies, Phase-1-free primal-dual LP certificates with violation $\le 2.66 \times 10^{-15}$); `[R]` Refuted hypothesis / negative barrier; `[H]` Open conjecture / unproved asymptotic pattern.
> **Verdict:** **FAST-KILLED / NEGATIVE BARRIER PROVED (`0` LOC Lean).** Across $2$-adic Syracuse graphs ($H_k, \widetilde{H}_k$), `220` modular Collatz functional digraphs, multi-valuation odd-prime Schreier graphs ($\mathcal{S}_p$), Terras inverse trees ($T_{q,d}^{-D}$), Collatz Cartesian products, and an exhaustive stratified atlas of `289` real primitive cycles ($L \ge 5$), the entire Cockayne–Hedetniemi domination hierarchy, fractional domination / 2-packing LP duality, Roman domination, Vizing's Conjecture, and von Neumann–Morgenstern directed kernels either collapse identically across `3x+1`, `3x-1`, and `3x+5` by exact algebraic isomorphisms, satisfy closed-form Period-1/2/3/4 uniform-depth tree level-sum laws with exact zero LP integrality gap, exhibit an apparent modular kernel separation (`97.7%` vs `0–4.5%`) proved to be a trivial small-odd-cycle embedding Rosetta artifact, generate large non-separating Schreier integrality gaps (up to `5/3 = 1.66667`), or collapse to a complete Stratum B null (`max |t| = 1.55`) on real primitive cycles.

---

## 1. Executive Summary

Continent `C416` (`Test 443`) systematically tests classical graph domination theory on Collatz-induced finite graphs and digraphs:
- **The Full Cockayne–Hedetniemi Domination Chain & Packing Duality:**
  $$\mathrm{ir}(G) \le \gamma(G) \le \iota(G) \le \alpha(G) \le \Gamma(G) \le \mathrm{IR}(G), \qquad \rho_2(G) \le \rho_{2,f}(G) = \gamma_f(G) \le \gamma(G) \le \gamma_R(G) \le 2\gamma(G),$$
  together with **total domination** $\gamma_t(G)$, **connected domination** $\gamma_c(G)$, **exact Domination LP Integrality Gap** $\mathrm{IG}_\gamma(G) = \gamma(G)/\gamma_f(G)$, **von Neumann–Morgenstern directed kernels** (independent & absorbing sets in loopless digraphs), and **Vizing's Cartesian-Product Conjecture** $\gamma(G \square H) \ge \gamma(G)\gamma(H)$.

Four exact theorem blocks (`[P1]`–`[P4]`) and four certified C11 binaries (complete compile + test + replay wall time `5.22 s`, `EXIT 0`, every binary inside `ulimit -v 240000` and `timeout 12s`) establish the **Graph Domination & Fractional Packing Barrier**:

| Block | Tag | Core Structural Result | Exact Computational Certification `[C]` |
|---|---|---|---|
| **P1a–c** | `[P][C]` | **Universal $2$-Adic Domination Collapse & Exact Hub-Punctured Infinite-Family Law:** Lagarias–Bernstein conjugacy ($H_k^{(q,d)} \cong H_k^{\mathrm{univ}}$) locks all domination invariants and directed kernels bit-for-bit across all odd $(q,d)$. On $U(H_k^{\mathrm{univ}})$ ($k \ge 3$), universal hubs $\{1, 1+2^{k-1}\}$ force $\rho_2 = \gamma_f = \gamma = \iota = \gamma_c = 1$, $\gamma_t = \gamma_R = 2$, $\mathrm{IG}_\gamma \equiv 1$, and a unique directed kernel for $k = 3..5$. On hub-punctured $\widetilde{H}_k^{\mathrm{univ}}$ ($k \ge 5$), the explicit 2-packing $\{3, 21\}$ ($k \ge 6$; $\{13, 31\}$ at $k = 5$) and adjacent dominating pair $\{z_1, z_3\}$ lock **$\rho_2 = \gamma_f = \gamma = \gamma_t = \gamma_c = 2$**, **$\mathrm{IG}_\gamma \equiv 1$**, **$\gamma_R = 4 = 2\gamma$**, and unconditional Vizing's Conjecture for all $k \ge 5$, while strictly separating independent domination **$\iota(\widetilde{H}_k^{\mathrm{univ}}) \ge 3 > 2 = \gamma$** for all $k \ge 6$ (`iota = 2, 3, 5` for $k = 5, 6, 7$). | `0/35` conjugacy diffs ($k = 3..9$, `5` maps); `0` hub/witness errors; `max_dual_viol = 0.00e+00`. |
| **P1d–e** | `[P][C][R]` | **Exact Functional-Digraph Kernel Dichotomy & Small-Odd-Cycle Rosetta Autopsy:** Any finite loopless functional digraph $G_f$ admits a von Neumann–Morgenstern kernel iff every cycle of length $\ge 2$ is even, with exact count $\#K(G_f) = 2^{c_{\mathrm{even}}(G_f)}$. On modular Collatz functional graphs $G_p^{(q,d)}$, `3x+1` admits kernels on `43/44` (`97.7%`) primes $p \le 199$ (`91/93 = 97.8%` for $p \le 500$, failing at modular odd-cycle primes $p = 19, 211$), vs `4.5%` (`3x-1`, `5x+1`) and `0.0%` (`3x+5`, `7x+1`). Proved to be a pure trivial-cycle-parity artifact: small integer odd cycles (`1->4->2->1`, `5->7->10->5`, `1->3->8->4->2->1`) embed verbatim for all $p > M$. Undirected $\gamma/p \approx 0.370\text{--}0.385$ and $\gamma_R/\gamma \approx 1.71\text{--}1.75$ are indistinguishable across all `5` maps. | `0/30` brute-force kernel/dom errors ($p \le 19$); `0/85` LP errors ($p \le 67$, `max_viol = 2.22e-16`); `5/85` have $\mathrm{IG}_\gamma > 1$ (max `1.03226`). |
| **P2a–c** | `[P][C][R]` | **Prime Schreier Scaling, Regular Abelian Closed-Form LP, Large Non-Separating Integrality Gaps, & Vizing Verification:** For all $p \nmid d$, $\psi_d(x) = dx \bmod p$ locks all domination invariants bit-for-bit across `3x+1, 3x-1, 3x+5`. On Abelian degenerations ($p \mid d$), $\mathcal{S}_p^{\mathrm{Ab}}|_{\mathbb{F}_p^\times}$ is strictly $d_{\mathrm{Ab}}$-regular, locking exact $\gamma_f = (p - 1)/(1 + d_{\mathrm{Ab}})$. Both non-Abelian and Abelian Schreier graphs achieve large certified integrality gaps up to **$\mathrm{IG}_\gamma = 5/3 = 1.66667$** (`3x+1 = 3x-1 = 3x+5` at $p = 13, V_{\max} = 4$) and `1.55556` (Abelian $p = 19, V_{\max} = 3$), with `3x+1, 5x+1, 7x+1` matching identically at larger $p$. Vizing's Conjecture holds across all `18` tested Collatz Cartesian products (`4` non-trivial $\rho_2 < \gamma$ pairs, ratios `1.3333–6.0000`). | `0/78` scaling diffs; `0/39` Abelian closed-form errors (`max_viol = 2.66e-15`); `0/18` Vizing violations. |
| **P3a–d** | `[P][C][R]` | **Inverse-Tree Scaling, Meir–Moon Integrality, Exact Period-1/2/3/4 Uniform-Depth Level-Sum Laws, & Sub-Roman Density:** $T_{q,1}^{-D}(y_0) \cong T_{q,d}^{-D}(dy_0)$ locks all `7` tree invariants identically across `3x+1, 3x-1, 3x+5`. On **every** uniform-depth tree $T$ of depth $D$ (including all Collatz inverse trees), explicit primal-dual packings lock **five** invariants to exact level sums: Period-1 $\gamma_c = n(D-1) - \mathbf{1}[\deg(r)=1]$ ($\gamma_c/n \to \frac{q}{q+1}$), Period-2 $\alpha = \sum_{2 \mid (D-t)} N(t)$ ($\alpha/n \to \frac{q+1}{2q+1}$), Period-3 $\rho_2 = \gamma_f = \gamma = \iota = \mathbf{1}[3\mid D] + \sum_{D-t \equiv 1\,(3)} N(t)$ ($\gamma/n \to \frac{q(q+1)}{3q^2+3q+1}$, implying Vizing's Conjecture for every $T \square H$), and Period-4 $\gamma_t = \mathbf{1}[D \bmod 4 \in \{0,1\}] + \sum_{D-t \equiv 1,2\,(4)} N(t)$ ($\gamma_t/n \to \frac{q(q+1)}{2q^2+2q+1}$). Only Roman domination $\gamma_R$ depends on local branching, yielding strictly sub-Roman $\gamma_R/\gamma \approx 1.933\text{--}1.937$ identically across `3x+1, 3x-1, 3x+5`. | `0/19` scaling diffs; `0/134` errors on all `4` Period-1/2/3/4 laws (`0/115` with $\gamma < \iota$); `0/61` Simplex Meir–Moon errors (`max |gf - gam| = 0.000e+00`). |
| **P4** | `[P][C][R]` | **Stratified Real-Cycle Domination Atlas (`289` Primitive Cycles, $L \ge 5$) & Complete Stratum B Null:** Empty negative Stratum A (`0/79`). Across all `4,422` non-trivial cyclic shifts of all `289` cycles, `int_err = 0` and `max |gf_shift - gf| = 8.882e-15`. On Stratum B ($x_{\min} \ge |d|$, `N = 120`, `112` exact BnB with $L \le 28$), all `12` domination observables collapse completely to null (`max |t| = 1.55` vs both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$), and exact $\mathrm{IG}_\gamma > 1$ occurs at the exact null rate (`1/112 = 0.9%` real vs `53/5376 = 1.0%` $\mathcal{P}$ vs `48/5376 = 0.9%` $\mathcal{G}$; max real-cycle $\mathrm{IG}_\gamma = 4/3 = 1.33333$ at `3x+59`, $L = 6$). | `0` rot int errs across `4,422` shifts; `max_lp_viol = 8.882e-16`; `255/289` (`88.2%`) exact BnB + `289/289` exact Simplex $\gamma_f$. |

---

## 2. Exact Solvers & Deterministic Self-Test Certification (`[C]`)

All solvers are implemented in strict C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`) with independent brute-force and primal-dual verification:

1. **Phase-1-Free Symmetric Dual Simplex for $\gamma_f(G) = \rho_{2,f}(G)$ (`[P][C]`):** Because $M = A + I$ is symmetric, the LP dual of fractional domination $\min\{\mathbf{1}^T x : Mx \ge \mathbf{1}, x \ge 0\}$ is fractional $2$-packing $\max\{\mathbf{1}^T y : My + s = \mathbf{1}, y, s \ge 0\}$, for which $(y, s) = (\mathbf{0}, \mathbf{1})$ is immediately a basic feasible solution (requiring zero Phase-1 pivots). Using steepest-edge pivoting with Bland's anti-cycling fallback, the optimal objective row slack multipliers directly extract an optimal primal fractional dominating vector $x^* \ge 0$ certifying $(A+I)x^* \ge \mathbf{1}$, $(A+I)y^* \le \mathbf{1}$, and $|\mathbf{1}^T x^* - \mathbf{1}^T y^*| < 10^{-12}$.
2. **Exact Bitmask Branch-and-Bound (`n <= 64`) for $\gamma, \iota, \gamma_t, \gamma_c, \gamma_R, \rho_2, \alpha$:** Minimum-option undominated-vertex branching with degree/LP lower bounds for $\gamma, \iota, \gamma_t$; connectivity-pruned frontier branching for $\gamma_c$; exact reformulation $\gamma_R(G) = \min_{V_2 \subseteq V}(2|V_2| + |V \setminus N[V_2]|)$ with exact bound $\lceil 2 |V \setminus \mathrm{cov}| / g_{\max} \rceil$ ($g_{\max} \ge 3$); and complement-clique-cover bounding for $\alpha(G)$ and $\rho_2(G) = \alpha(G^2)$.
3. **Exact $O(n)$ Tree & Unicyclic Functional-Graph Dynamic Programs:** Linear-time bottom-up tree DPs for all `7` parameters $(\gamma, \iota, \gamma_t, \gamma_c, \gamma_R, \rho_2, \alpha)$ and linear-time cyclic-boundary unicyclic DPs for $(\gamma, \iota, \gamma_t, \gamma_R, \alpha)$ plus exact functional-graph kernel enumeration.
4. **Deterministic Self-Test Suite (`0.08 s`, `TOTAL_ERR = 0`, `max_lp_viol = 4.441e-16`):**
   - **Cycles $C_4 \dots C_{15}$:** Exact match against closed-form formulas for all `8` parameters ($\gamma = \lceil n/3 \rceil$, $\gamma_f = n/3$, $\gamma_R = \lceil 2n/3 \rceil$, $\gamma_t$, $\gamma_c = n - 2$, $\rho_2 = \lfloor n/3 \rfloor$, $\alpha = \lfloor n/2 \rfloor$).
   - **Petersen Graph ($n = 10$):** Certified full Cockayne–Hedetniemi chain $\mathrm{ir} = 3 \le \gamma = 3 \le \iota = 3 \le \alpha = 4 \le \Gamma = 5 \le \mathrm{IR} = 5$, $\rho_2 = 1 \le \gamma_f = 5/2 = 2.5000$ ($\mathrm{IG}_\gamma = 6/5 = 1.2000$), $\gamma_t = 4$, $\gamma_c = 4$, $\gamma_R = 6$.
   - **Complete Bipartite $K_{m,n}$ ($2 \le m \le n \le 6$) & Cartesian Products:** Exact match on $\gamma_f(K_{m,n}) = \frac{m(n-1)+n(m-1)}{mn-1}$, $\gamma_R(K_{2,n}) = 3$, $\gamma_R(K_{m,n}) = 4$ ($m \ge 3$), $\gamma(C_4 \square C_4) = 4$, $\gamma(C_5 \square C_5) = 5$, $\gamma(P_5 \square P_5) = 7$.
   - **Randomized Cross-Checks:** `100` random connected graphs ($n \in [6, 14]$) against $2^n$ brute force for all `7` BnB solvers + full Cockayne–Hedetniemi chain (`0/100` errors); `200` random trees ($n \in [3, 15]$) verifying all `7` tree DPs against brute force + exact Meir–Moon $\rho_2 = \gamma_f = \gamma$ (`0/200` errors); `60` random functional graphs ($n \in [6, 13]$) verifying all `5` unicyclic DPs and exact kernel count $\#K(G_f) = 2^{c_{\mathrm{even}}}$ against exhaustive $2^n$ kernel enumeration (`0/60` errors).

---

## 3. Instrument 1 — $2$-Adic Syracuse Graphs, Modular Functional Digraphs, Prime Schreier Graphs, & Vizing's Conjecture

### 3.1 Theorem 1 (`[P1a–c]`): Universal $2$-Adic Domination Collapse & Infinite-Family Hub-Punctured Law

Let $H_k^{(q,d)}$ be the $1$-step Syracuse transition digraph on $V_k = (\mathbb{Z}/2^k\mathbb{Z})^\times$ ($N = 2^{k-1}$), $U(H_k^{(q,d)})$ its underlying simple undirected graph, and $\widetilde{H}_k^{\mathrm{univ}} = U(H_k^{\mathrm{univ}}) \setminus \{1, 1 + 2^{k-1}\}$ its hub-punctured subgraph of order $N' = 2^{k-1} - 2$ ($k \ge 4$).

**Theorem 1 (`[P1a–c]`).**
1. **Universal Lagarias–Bernstein Invariance (`[P1a]`):** For all odd $q, d$ and all $k \ge 3$, the $2$-adic parity-vector bijection $Q_{q,d}^{(k)}$ induces an exact digraph isomorphism $H_k^{(q,d)} \cong H_k^{\mathrm{univ}}$. Every undirected domination invariant ($\mathrm{ir}, \gamma, \iota, \gamma_t, \gamma_c, \gamma_R, \rho_2, \gamma_f, \mathrm{IG}_\gamma, \alpha, \Gamma, \mathrm{IR}$) and every directed kernel count is bit-for-bit identical across all odd $(q, d)$.
2. **Full $U(H_k^{\mathrm{univ}})$ Collapse (`[P1b]`):** For every $k \ge 3$, vertices $1$ and $1 + 2^{k-1}$ are universal dominating hubs ($N[1] = V_k$), locking
   $$\rho_2 = \gamma_f = \gamma = \iota = \gamma_c = 1, \qquad \mathrm{IG}_\gamma \equiv 1, \qquad \gamma_t = \gamma_R = 2 \qquad (\forall k \ge 3).$$
3. **Exact Infinite-Family Hub-Punctured Domination Law on $\widetilde{H}_k^{\mathrm{univ}}$ (`[P1c]`):** For every $k \ge 5$:
   - *Dominating, Total, & Connected Upper Bound:* The tier-$(k-2)$ pair $\{z_1, z_3\} = \{1 + 2^{k-2}, 1 + 3\cdot 2^{k-2}\}$ has out-neighborhoods partitioning $V_k$ into $\{y \equiv 1 \pmod 4\}$ and $\{y \equiv 3 \pmod 4\}$, so $\{z_1, z_3\}$ dominates $\widetilde{H}_k^{\mathrm{univ}}$. Moreover, since $k \ge 4$ implies $4 \mid 2^{k-2}$, we have $z_3 \equiv 1 \pmod 4 \implies z_3 \in N^+(z_1)$, so $(z_1, z_3)$ is an edge of $\widetilde{H}_k^{\mathrm{univ}}$! Thus $\{z_1, z_3\}$ is simultaneously a dominating, total dominating, and connected dominating set of size $2$, giving $\gamma, \gamma_t, \gamma_c \le 2$ and $\gamma_R \le 4$.
   - *Exact $2$-Packing Lower Bound ($\rho_2 \ge 2$):* For $k = 5$, $\{13, 31\}$ has disjoint closed neighborhoods. For every $k \ge 6$, consider $u = 3$ and $w = 21 = 1 + 5\cdot 2^2$. Since $N^+(3) = \{1, 1 + 2^{k-1}\}$ is entirely punctured, $3$ has zero out-neighbors in $\widetilde{H}_k^{\mathrm{univ}}$, so $N_{\widetilde{H}_k}[3] = \{3\} \cup \{1 + 3\cdot 2^v : 1 \le v \le k-2\}$. Every out-neighbor of $21$ satisfies $y \in N^+(21) = \{5 + 2^{k-2}t : 0 \le t < 4\} \equiv 5 \pmod{16}$ (as $k \ge 6 \implies 16 \mid 2^{k-2}$), whereas $N_{\widetilde{H}_k}[3] \bmod 16 \subseteq \{1, 3, 7, 9, 13\}$, so $N^+(21) \cap N_{\widetilde{H}_k}[3] = \emptyset$. Every surviving in-neighbor of $21$ has the form $1 + 21\cdot 2^{v'} \bmod 2^k$ ($1 \le v' \le k-2$), which cannot equal $3$ (since $2^{k-1} \nmid 20$ for $k \ge 6$) and cannot equal $1 + 3\cdot 2^v \bmod 2^k$ (matching $2$-adic valuations forces $v = v' \le k - 2$ and $2^{k-v} \mid 18$, contradicting $k - v \ge 2$). Thus $N_{\widetilde{H}_k}[3] \cap N_{\widetilde{H}_k}[21] = \emptyset$, forcing $\rho_2(\widetilde{H}_k^{\mathrm{univ}}) \ge 2$.
   - *Simultaneous Collapse & Roman Tightness:* Because $2 \le \rho_2 \le \gamma_f \le \gamma \le 2$ and $\gamma_t, \gamma_c \ge \gamma = 2$, we obtain for **all $k \ge 5$**:
     $$\rho_2(\widetilde{H}_k^{\mathrm{univ}}) = \gamma_f(\widetilde{H}_k^{\mathrm{univ}}) = \gamma(\widetilde{H}_k^{\mathrm{univ}}) = \gamma_t(\widetilde{H}_k^{\mathrm{univ}}) = \gamma_c(\widetilde{H}_k^{\mathrm{univ}}) = 2, \qquad \mathrm{IG}_\gamma(\widetilde{H}_k^{\mathrm{univ}}) \equiv 1.$$
     Since $\max_v |N_{\widetilde{H}_k}[v]| = |N_{\widetilde{H}_k}[z_3]| = 2^{k-2} + k - 2$ leaves $N' - (2^{k-2} + k - 2) = 2^{k-2} - k \ge 3 > 1$ uncovered vertices for all $k \ge 5$, no single vertex dominates $N' - 1$ vertices; thus $\gamma_R \neq 3$, locking **$\gamma_R(\widetilde{H}_k^{\mathrm{univ}}) = 4 = 2\gamma$** (exact Roman graph!). By Jacobson–Kinch ($\rho_2 = \gamma$), $\widetilde{H}_k^{\mathrm{univ}}$ satisfies Vizing's Conjecture $\gamma(\widetilde{H}_k^{\mathrm{univ}} \square H) \ge 2\gamma(H)$ for every finite graph $H$.
   - *Strict Independent-Domination Separation ($\iota > \gamma$ for all $k \ge 6$):* Every vertex outside $\{z_1, z_3\}$ has $|N[x]| \le 2^{k-3} + k - 1$, so two such vertices cover at most $2^{k-2} + 2k - 2 < 2^{k-1} - 2 = N'$ ($k \ge 6$). Since $(z_1, z_3)$ is an edge, any independent dominating pair must take $\{z_1, x\}$ (with $x \equiv 3 \pmod 4$, $|N[x]| \le k + 1$, covering at most $2^{k-2} + 2k - 1 < N'$ for $k \ge 6$) or $\{z_3, x\}$ (leaving $2^{k-2} - k$ uncovered vertices, exceeding $|N[x]| \le 2^{k-3} + k - 1$ for all $k \ge 8$, with $k = 6, 7$ directly certified as $\iota = 3, 5$). Hence **$\iota(\widetilde{H}_k^{\mathrm{univ}}) \ge 3 > 2 = \gamma(\widetilde{H}_k^{\mathrm{univ}})$ for all $k \ge 6$**. $\square$

| $k$ | $N$ | $U(H_k^{\mathrm{univ}})$: $\gamma, \iota, \gamma_t, \gamma_c, \gamma_R, \rho_2, \gamma_f, \mathrm{IG}_\gamma$ | $\alpha(H_k)$ | Directed Kernels of $\vec{H}_k^{\mathrm{univ}}$ | $\widetilde{H}_k^{\mathrm{univ}}$ ($N'$) | $\gamma$ | $\iota$ | $\gamma_t$ | $\gamma_c$ | $\gamma_R$ | $\rho_2$ | $\gamma_f$ | $\mathrm{IG}_\gamma$ | $\alpha(\widetilde{H}_k)$ |
|---:|---:|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 4 | `1, 1, 2, 1, 2, 1, 1.000, 1.000` | 1 | `1` ($\{3\}$) | — | — | — | — | — | — | — | — | — | — |
| 4 | 8 | `1, 1, 2, 1, 2, 1, 1.000, 1.000` | 3 | `1` ($\{3, 5, 15\}$) | 6 | 1 | 1 | 2 | 1 | 2 | 1 | `1.0000` | `1.0000` | 3 |
| 5 | 16 | `1, 1, 2, 1, 2, 1, 1.000, 1.000` | 5 | `1` ($\{3, 5, 15, 19, 27\}$) | 14 | 2 | 2 | 2 | 2 | 4 | 2 | `2.0000` | `1.0000` | 5 |
| 6 | 32 | `1, 1, 2, 1, 2, 1, 1.000, 1.000` | 12 | — | 30 | 2 | **3** | 2 | 2 | 4 | 2 | `2.0000` | `1.0000` | 12 |
| 7 | 64 | `1, 1, 2, 1, 2, 1, 1.000, 1.000` | 24 | — | 62 | 2 | **5** | 2 | 2 | 4 | 2 | `2.0000` | `1.0000` | 24 |
| 8 | 128 | `1, 1, 2, 1, 2, 1, 1.000, 1.000` | — | — | 126 | 2 | $\ge 3$ | 2 | 2 | 4 | 2 | `2.0000` | `1.0000` | — |
| 9 | 256 | `1, 1, 2, 1, 2, 1, 1.000, 1.000` | — | — | — | — | — | — | — | — | — | — | — | — |

*(Full Cockayne–Hedetniemi chain verified by brute force `[C]`: $\widetilde{H}_4^{\mathrm{univ}}$ has `(ir, gamma, iota, alpha, Gamma, IR) = (1, 1, 1, 3, 3, 3)`; $\widetilde{H}_5^{\mathrm{univ}}$ has `(2, 2, 2, 5, 5, 5)`. Conjugacy: `0/35` discrepancies across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1` $\times$ $k = 3..9$.)*

---

### 3.2 Theorem 1d–e (`[P1d–e]`): Exact Functional-Digraph Kernel Dichotomy & Modular Rosetta Autopsy

Let $G_p^{(q,d)}$ be the modular Terras functional digraph on $\{0, 1, \dots, p-1\}$ with $f(x) = x/2$ (even $x$) and $f(x) = ((qx + d) \bmod p)\cdot 2^{-1} \bmod p$ (odd $x$), omitting self-loops at fixed points.

**Theorem 1d–e (`[P1d]`, `[P1e]`).**
1. **Functional-Digraph Kernel Dichotomy (`[P1d]`):** Let $G_f$ be any finite loopless functional digraph (out-degree $0$ at fixed points, $1$ elsewhere). Every kernel $K$ must contain every fixed point (which has no outgoing arc to absorb it), must strictly alternate along every directed cycle $\vec{C}_\ell$ of length $\ell \ge 2$ (possible iff $\ell$ is even, with exactly $2$ choices per even cycle), and then extends **uniquely** outward along all incoming trees by parity of distance to the cycle ($u \in K \iff f(u) \notin K$). Therefore $G_f$ admits a von Neumann–Morgenstern kernel **iff every cycle of length $\ge 2$ has even length**, in which case **$\#K(G_f) = 2^{c_{\mathrm{even}}(G_f)}$**. $\square$
2. **Small-Odd-Cycle Embedding Barrier (`[P1e]`):** Any positive integer Terras cycle of odd length $\ell \ge 3$ and maximum element $M$ embeds verbatim as a directed $\ell$-cycle in $G_p^{(q,d)}$ for every prime $p > M$, forcing $\#K(G_p^{(q,d)}) = 0$ for all $p > M$. $\square$

| Family | Primes ($p \in [5, 199]$) | Has Kernel (Rate) | Embedding Killer Cycle (Odd $\ell \ge 3$) | Mean $\gamma(U_f)/p$ | Mean $\gamma_R(U_f)/p$ | Mean $\gamma_R/\gamma$ |
|---|---:|---|---|---:|---:|---:|
| `3x+1` | 44 | **`43/44` (`97.7%`)** | Trivial `1->2->1` is **even** ($\ell = 2$); fails at modular odd cycles `p = 19, 211` (`91/93 = 97.8%` for $p \le 500$) | `0.37874` | `0.65670` | `1.73805` |
| `3x-1` | 44 | `2/44` (`4.5%`) | `5 -> 7 -> 10 -> 5` ($\ell = 3$, kills all $p \ge 11$) | `0.38510` | `0.65717` | `1.71428` |
| `3x+5` | 44 | `0/44` (`0.0%`) | `1 -> 4 -> 2 -> 1` ($\ell = 3$, kills all $p \ge 5$) | `0.37001` | `0.64191` | `1.74028` |
| `5x+1` | 44 | `2/44` (`4.5%`) | `1 -> 3 -> 8 -> 4 -> 2 -> 1` ($\ell = 5$, kills all $p \ge 11$) | `0.37544` | `0.65334` | `1.75471` |
| `7x+1` | 44 | `0/44` (`0.0%`) | `1 -> 4 -> 2 -> 1` ($\ell = 3$, kills all $p \ge 5$) | `0.37113` | `0.64195` | `1.73798` |

**Certification & Barrier Autopsy (`[C][R]`):** Verified `0/30` brute-force kernel/domination mismatches ($p \le 19$) and `0/85` Simplex LP errors ($p \le 67$, `max_viol = 2.22e-16`; only `5/85` have $\mathrm{IG}_\gamma > 1$, max `1.032258` at `5x+1, p = 43`). The striking `97.7%` vs `0–4.5%` kernel separation is a **pure small-cycle-parity Rosetta artifact**: `3x+1` itself already fails at $p = 19$ and $p = 211$ due to spurious modular odd cycles, any hypothetical even-length nontrivial integer cycle would preserve kernels, and undirected domination densities ($\gamma/p \in [0.370, 0.385]$, $\gamma_R/\gamma \in [1.71, 1.75]$) are completely flat across all `5` families.

---

### 3.3 Theorem 2 (`[P2]`): Multi-Valuation Prime Schreier Graphs $\mathcal{S}_p^{(q,d)}(V_{\max})$ & Vizing's Conjecture

Let $\mathcal{S}_p^{(q,d)}(V_{\max})$ be the simple undirected graph on $\mathbb{Z}/p\mathbb{Z}$ with edges $x \leftrightarrow (qx + d)2^{-v} \bmod p$ ($1 \le v \le V_{\max}$).

**Theorem 2 (`[P2]`).**
1. **Simultaneous Scaling Isomorphism (`[P2a]`):** For every odd prime $p \nmid d$, $\psi_d(x) = dx \bmod p$ is an exact graph isomorphism $\mathcal{S}_p^{(q,1)}(V_{\max}) \xrightarrow{\sim} \mathcal{S}_p^{(q,d)}(V_{\max})$, locking every domination parameter ($\gamma, \iota, \gamma_t, \gamma_c, \gamma_R, \rho_2, \gamma_f, \mathrm{IG}_\gamma, \alpha$) bit-for-bit across `3x+1`, `3x-1`, and `3x+5` (`0/78` errors across $p \in [7, 53], V_{\max} \in \{2, 3, 4\}$ `[C]`).
2. **Exact Closed-Form Abelian Fractional Domination (`[P2b]`):** For $p \mid d$, vertex $0$ isolates and $\mathcal{S}_p^{\mathrm{Ab}}|_{\mathbb{F}_p^\times}$ is a Cayley graph of $(\mathbb{F}_p^\times, S)$ with $S = \{q 2^{-v}, q^{-1} 2^v : 1 \le v \le V_{\max}\} \setminus \{1\}$, hence strictly $d_{\mathrm{Ab}}$-regular ($d_{\mathrm{Ab}} = |S|$) on all $n = p - 1$ vertices (even when disconnected into proper cosets, e.g., $p = 23$). Setting $x_i = y_i \equiv \frac{1}{1 + d_{\mathrm{Ab}}}$ is simultaneously primal and dual feasible with $(A + I)x = (A + I)y = \mathbf{1}$, locking
   $$\gamma_f\!\left(\mathcal{S}_p^{\mathrm{Ab}}|_{\mathbb{F}_p^\times}\right) = \frac{p - 1}{1 + d_{\mathrm{Ab}}} \qquad (\text{certified } 0/39 \text{ errors, } \max\text{viol} = 2.66 \times 10^{-15}\text{ } [C]). \quad \square$$

| $V_{\max}$ | $p$ | `3x+1` (`= 3x-1 = 3x+5`): $\gamma, \iota, \gamma_t, \gamma_c, \gamma_R, \rho_2, \alpha$ | $\gamma_f$ | $\mathrm{IG}_\gamma$ | `5x+1`: $\gamma$ ($\mathrm{IG}_\gamma$) | `7x+1`: $\gamma$ ($\mathrm{IG}_\gamma$) | Abelian $\mathbb{F}_p^\times$: $d_{\mathrm{Ab}}, \gamma, \gamma_f^{\mathrm{exact}}, \mathrm{IG}_\gamma$ |
|---:|---:|---|---:|---:|---|---|---|
| 2 | 13 | `4, 4, 4, 4, 7, 3, 5` | `3.1818` | `1.25714` | `3` (`1.00000`) | `4` (`1.25714`) | `4, 3, 2.4000, 1.25000` |
| 2 | 19 | `5, 5, 6, 7, 9, 4, 7` | `4.2000` | `1.19048` | `5` (`1.18421`) | `5` (`1.08974`) | `4, 5, 3.6000, 1.38889` |
| 2 | 31 | `8, 8, 9, 11, 14, 6, 12` | `6.5794` | `1.21592` | `8` (`1.19504`) | `7` (`1.03871`) | `4, 7, 6.0000, 1.16667` |
| 3 | 17 | `4, 4, 4, 4, 7, 3, 6` | `3.0000` | `1.33333` | `3` (`1.05000`) | `4` (`1.41935`) | `6, 3, 2.2857, 1.31250` |
| 3 | 19 | `4, 4, 5, 5, 8, 2, 6` | `3.0843` | `1.29688` | `4` (`1.25714`) | `4` (`1.25714`) | `6, 4, 2.5714,` **`1.55556`** |
| 3 | 29 | `6, 6, 6, 7, 11, 4, 10` | `4.5263` | `1.32558` | `6` (`1.30644`) | `6` (`1.32894`) | `6, 6, 4.0000, 1.50000` |
| 3 | 37 | `7, -, -, -, -, 5, -` | `5.7847` | `1.21009` | `7` (`1.22938`) | `7` (`1.20828`) | `6, 6, 5.1429, 1.16667` |
| 4 | 13 | `3, 3, 3, 3, 5, 1, 3` | `1.8000` | **`1.66667`** ($5/3$) | `2` (`1.00000`) | `3` (`1.45455`) | `6, 2, 1.7143, 1.16667` |
| 4 | 17 | `3, 3, 3, 3, 6, 2, 5` | `2.5000` | `1.20000` | `3` (`1.20000`) | `3` (**`1.50000`**) | `6, 3, 2.2857, 1.31250` |
| 4 | 29 | `5, 5, 5, 5, 9, 3, 9` | `3.6033` | `1.38761` | `5` (`1.34529`) | `5` (`1.37883`) | `8, 4, 3.1111, 1.28571` |
| 4 | 31 | `5, 6, 5, 5, 9, 3, 10` | `3.8501` | `1.29868` | `5` (`1.24198`) | `5` (`1.30659`) | `8, 4, 3.3333, 1.20000` |
| 4 | 37 | `6, -, -, -, -, 3, -` | `4.6137` | `1.30048` | `6` (`1.30561`) | `6` (`1.29631`) | `8, 5, 4.0000, 1.25000` |
| 4 | 43 | `7, -, -, -, -, 4, -` | `5.1862` | `1.34973` | `7` (`1.33235`) | `7` (`1.35511`) | `8, 6, 4.6667, 1.28571` |

`[R]` Prime Collatz Schreier graphs achieve genuinely large domination integrality gaps exceeding `1.5` (peaking at $\mathrm{IG}_\gamma = 5/3 = 1.66667$ for `3x+1 = 3x-1 = 3x+5` at $p = 13, V_{\max} = 4$, `1.50000` for `7x+1` at $p = 17, V_{\max} = 4$, and `1.55556` for Abelian $p = 19, V_{\max} = 3$), yet `3x+1`, `3x-1`, and `3x+5` are bit-for-bit identical for every $p \nmid d$, and `3x+1, 5x+1, 7x+1` match closely at $p = 37, 41, 43$ ($\gamma = 6, 6, 7$, $\mathrm{IG}_\gamma \approx 1.20\text{--}1.36$).

**Vizing's Conjecture on Collatz Cartesian Products (`[C]`):** Across `18` Collatz Cartesian products ($|V(G)|\cdot|V(H)| \le 42$), **all `18` satisfy $\gamma(G \square H) \ge \gamma(G)\gamma(H)$ (`0` violations)**, including `4` genuinely non-trivial products where **both** factors satisfy $\rho_2 < \gamma$ (so Jacobson–Kinch does not apply):

| Collatz Cartesian Product $G \square H$ | Order | $\gamma(G)\;(\rho_2)$ | $\gamma(H)\;(\rho_2)$ | $\gamma(G \square H)$ | $\gamma_f(G \square H)$ | Vizing Ratio $\frac{\gamma(G \square H)}{\gamma(G)\gamma(H)}$ | Non-Trivial ($\rho_2 < \gamma$ both)? |
|---|---:|---:|---:|---:|---:|---:|---|
| $\widetilde{H}_4^{\mathrm{univ}} \square \widetilde{H}_4^{\mathrm{univ}}$ | 36 | `1 (1)` | `1 (1)` | `6` | `5.0000` | `6.0000` | — |
| $\widetilde{H}_5^{\mathrm{univ}} \square P_3$ | 42 | `2 (2)` | `1 (1)` | `5` | `5.0000` | `2.5000` | — |
| $\mathcal{S}_{13}^{(3,1)}(3) \square P_3$ | 39 | `3 (2)` | `1 (1)` | `7` | `5.7705` | `2.3333` | — |
| $G_7^{(3,-1)} \square G_5^{(3,-1)}$ | 35 | `3 (3)` | `3 (3)` | `12` | `10.6727` | `1.3333` | — |
| $G_{\mathrm{NVG}}(\text{3x+59}, L=6) \square G_{\mathrm{NVG}}(\text{3x+59}, L=6)$ | 36 | `2 (1)` | `2 (1)` | `6` | `5.4545` | **`1.5000`** | **YES** |
| $G_{\mathrm{NVG}}(\text{3x+59}, L=6) \square \mathcal{S}_7^{(3,1)}(3)$ | 42 | `2 (1)` | `2 (1)` | `7` | `5.6882` | **`1.7500`** | **YES** |
| $\mathcal{S}_7^{\mathrm{Ab}}(\mathbb{F}_7^\times) \square \mathcal{S}_7^{\mathrm{Ab}}(\mathbb{F}_7^\times)$ | 36 | `2 (1)` | `2 (1)` | `6` | `5.1429` | **`1.5000`** | **YES** |
| $\mathcal{S}_7^{(3,1)}(3) \square \mathcal{S}_7^{\mathrm{Ab}}(\mathbb{F}_7^\times)$ | 42 | `2 (1)` | `2 (1)` | `7` | `5.6341` | **`1.7500`** | **YES** |

---

## 4. Instrument 2 — Exact Tree Domination Hierarchy, Meir–Moon Equality, & Period-1/2/3/4 Uniform-Depth Laws

Let $T_{q,d}^{-D}(y_0)$ be the depth-$D$ Terras backward preimage tree rooted at a non-cycle integer $y_0$ (even child $2y$, plus odd child $(2y - d)/q$ when $q \mid (2y - d)$), with $N(t)$ vertices at depth $t$ and total order $n(D) = \sum_{t=0}^D N(t)$. Because every vertex at depth $t < D$ has an even child $2y$, **$T_{q,d}^{-D}(y_0)$ (and $T_{q,d,+}^{-D}(y_0)$ for $y_0 > 0$) is a uniform-depth tree** (every non-root leaf lies at exact depth $D$).

### 4.1 Theorem 3 (`[P3a–d]`): Scaling Isomorphism, Meir–Moon, & Exact Period-1/2/3/4 Level-Sum Laws

**Theorem 3 (`[P3]`).**
1. **Exact Tree Scaling Isomorphism (`[P3a]`):** For all odd $q \ge 3$, $d \neq 0$, and $D \ge 1$, $y \mapsto dy$ induces an exact rooted-tree isomorphism $T_{q,1}^{-D}(y_0) \xrightarrow{\sim} T_{q,d}^{-D}(dy_0)$, locking all `7` domination parameters bit-for-bit across `3x+1` ($y_0 = 16$), `3x-1` ($y_0 = -16$), and `3x+5` ($y_0 = 80$) (`0/19` errors for $D = 2..20$ `[C]`).
2. **Exact Period-1, Period-2, Period-3, & Period-4 Uniform-Depth Tree Domination Laws (`[P3b–d]`):** Let $T$ be **any** rooted tree of uniform leaf depth $D \ge 1$ ($n \ge 3$, root $r$ at height $D$, height $h(u) = D - \mathrm{depth}(u)$, level counts $N(t)$). Then **five** classical domination/independence invariants collapse to exact level-sum formulas independent of branching details:
   - **Period-1 Connected Domination (`[P3b]`):** On every tree $T$ ($n \ge 3$), every internal vertex is a cut-vertex separating at least one leaf/subtree, forcing $\gamma_c(T) = n - \ell(T)$. Since every non-root leaf lies at depth $D$, $\ell(T) = N(D) + \mathbf{1}[\deg(r) = 1]$, yielding
     $$\gamma_c(T) = \sum_{t=0}^{D-1} N(t) - \mathbf{1}[\deg(r) = 1].$$
   - **Period-2 Independence Number (`[P3d]`):** Matching each odd-height vertex $u$ ($h(u) \equiv 1 \pmod 2$) with one of its children $c(u)$ at height $h(u) - 1$ covers every odd-height vertex by a matching $M$ of size $\sum_{2 \nmid (D-t)} N(t)$, proving $\alpha(T) \le n - |M| = |\{h \equiv 0 \pmod 2\}|$; since $\{h \equiv 0 \pmod 2\}$ is independent,
     $$\alpha(T) = \sum_{\substack{0 \le t \le D \\ 2 \mid (D - t)}} N(t).$$
   - **Period-3 Exact Collapse $\rho_2 = \gamma_f = \gamma = \iota$ (`[P3c]`):** The height-layer set $D^* = \{u : h(u) \equiv 1 \pmod 3\} \cup (\{r\} \text{ if } 3 \mid D)$ is an **independent dominating set**. Conversely, selecting one child $c(u)$ (at height $h(u) - 1 \equiv 0 \pmod 3$) for each $u \in \{h \equiv 1 \pmod 3\}$ together with $r$ (if $3 \mid D$) produces a **$2$-packing** $P^*$ of identical size $|P^*| = |D^*|$ (distinct vertices in $P^*$ at equal height have distinct parents so distance $\ge 4$, and at different heights differ by $\ge 3$ in height). Thus $|D^*| = |P^*| \le \rho_2(T) \le \gamma_f(T) \le \gamma(T) \le \iota(T) \le |D^*|$, locking
     $$\rho_2(T) = \gamma_f(T) = \gamma(T) = \iota(T) = \mathbf{1}[3 \mid D] + \sum_{\substack{0 \le t < D \\ D - t \equiv 1 \pmod 3}} N(t), \qquad \mathrm{IG}_\gamma(T) \equiv 1,$$
     and by Jacobson–Kinch ($\rho_2 = \gamma$), **Vizing's Conjecture $\gamma(T \square H) \ge \gamma(T)\gamma(H)$ holds unconditionally for every finite graph $H$**.
   - **Period-4 Total Domination (`[P3d]`):** The set $D_t^* = \{u : h(u) \equiv 1, 2 \pmod 4\}$ (augmented by one child of $r$ if $D \equiv 0, 1 \pmod 4$) is a total dominating set. Conversely, selecting one child $c(u)$ (height $0 \bmod 4$) for each $u$ at height $1 \bmod 4$, one child $c(w)$ (height $1 \bmod 4$) for each $w$ at height $2 \bmod 4$, plus $r$ itself when $D \bmod 4 \in \{0, 1\}$, yields an **open-packing** $Q^*$ of identical size $|Q^*| = |D_t^*|$ (the open neighborhoods $N(c(u))$ lie strictly in odd heights, $N(c(w))$ strictly in even heights, and distinct vertices of equal parity have disjoint parents and subtrees or height gap $\ge 4$). Hence
     $$\gamma_t(T) = \mathbf{1}[D \bmod 4 \in \{0, 1\}] + \sum_{\substack{0 \le t < D \\ (D - t) \bmod 4 \in \{1, 2\}}} N(t).$$
   - **Exact Rational Asymptotic Densities (`[P3e]`):** Because the mod-$q$ preimage branching eigenvalue of $T_{q,d}^{-D}$ is $\lambda_q = 1 + 1/q = \frac{q+1}{q}$ for every odd $q \ge 3$ (independent of $\mathrm{ord}_q(2)$ since only the unique residue $d \cdot 2^{-1} \bmod q$ branches), substituting $N(t) \sim c \lambda_q^t$ into the four period laws yields exact rational limits:
     $$\frac{\gamma_c}{n} \to \frac{q}{q+1}, \qquad \frac{\alpha}{n} \to \frac{q+1}{2q+1}, \qquad \frac{\gamma}{n} = \frac{\iota}{n} = \frac{\rho_2}{n} \to \frac{q(q+1)}{3q^2+3q+1}, \qquad \frac{\gamma_t}{n} \to \frac{q(q+1)}{2q^2+2q+1}. \quad \square$$

| Positive Tree $T_{q,d,+}^{-24}(16)$ | $n(24)$ | $\gamma = \iota = \rho_2$ | $\gamma_t$ | $\gamma_c$ | $\gamma_R$ | $\alpha$ | $\gamma/n$ (Theory) | $\gamma_t/n$ (Theory) | $\gamma_c/n$ (Theory) | $\alpha/n$ (Theory) | $\gamma_R/n$ | $\gamma_R/\gamma$ |
|---|---:|---:|---:|---:|---:|---:|---|---|---|---|---:|---:|
| `3x+1` | 3,481 | 1,128 | 1,674 | 2,604 | 2,180 | 1,995 | `0.32404` (`12/37 = 0.3243`) | `0.48090` (`12/25 = 0.4800`) | `0.74806` (`3/4 = 0.7500`) | `0.57311` (`4/7 = 0.5714`) | `0.62626` | `1.9326` |
| `3x-1` | 7,308 | 2,371 | 3,511 | 5,471 | 4,593 | 4,174 | `0.32444` (`0.3243`) | `0.48043` (`0.4800`) | `0.74863` (`0.7500`) | `0.57115` (`0.5714`) | `0.62849` | `1.9372` |
| `3x+5` | 4,380 | 1,421 | 2,100 | 3,271 | 2,749 | 2,504 | `0.32443` (`0.3243`) | `0.47945` (`0.4800`) | `0.74680` (`0.7500`) | `0.57169` (`0.5714`) | `0.62763` | `1.9346` |
| `5x+1` | 407 | 135 | 197 | 337 | 262 | 223 | `0.33170` (`30/91 = 0.3297`) | `0.48403` (`30/61 = 0.4918`) | `0.82801` (`5/6 = 0.8333`) | `0.54791` (`6/11 = 0.5455`) | `0.64373` | `1.9407` |
| `7x+1` | 330 | 110 | 165 | 289 | 209 | 176 | `0.33333` (`56/169 = 0.3314`) | `0.50000` (`56/113 = 0.4956`) | `0.87576` (`7/8 = 0.8750`) | `0.53333` (`8/15 = 0.5333`) | `0.63333` | `1.9000` |

**Certification (`[C][R]`):** Across all `134` tested Collatz inverse trees (`19` signed scaling checks $D = 2..20$ + `115` positive trees across `5` maps $\times$ $D = 2..24$): **`0` errors** on all four Period-1/2/3/4 exact formulas (`P1(gc)_err = 0`, `P2(alpha)_err = 0`, `P3(rho2=gam=iot)_err = 0`, `P4(gt)_err = 0`; `0/115` have $\gamma < \iota$) and **`0/61` Simplex LP errors** (`max |gamma_f - gamma| = 0.000e+00`, `max_viol = 0.000e+00`). Only Roman domination $\gamma_R$ is sensitive to local branching (strictly sub-Roman $\gamma_R/\gamma \approx 1.933\text{--}1.937 < 2$ via unbranching $0 \bmod q$ rays), and all three $q = 3$ maps (`3x+1, 3x-1, 3x+5`) have identical bulk densities to `3` decimal places `[R]`.

---

## 5. Instrument 3 — Stratified Real-Cycle Domination Atlas (`289` Primitive Cycles, $L \ge 5$)

Exhaustive primitive positive odd-cycle scanning ($\gcd(x_{\min}, |d|) = 1$, $L \ge 5$) yields **`289` cycles**:
- **`3x+d` (odd $|d| \le 199$, $x \le 10^5$):** `212` cycles = **`92` Stratum A** ($x_{\min} < |d|$: `92` with $d > 0$, **`0` with $d < 0$** `[P4a]`) + **`120` Stratum B** ($x_{\min} \ge |d|$: `41` with $d > 0$, `79` with $d < 0$).
- **`5x+d` (odd $|d| \le 99$, $x \le 5 \times 10^4$):** `77` cycles (`18` Stratum A, `59` Stratum B).

On the Cyclic Natural Visibility Graph $G_{\mathrm{NVG}}(\mathbf{v})$ (of the zero-mean periodic altitude profile $H_t = \sum_{j=0}^{t-1}(L v_j - S)$), we compute exact Simplex $\gamma_f / L$ across **all `289` cycles** (`L <= 80`) and all `11` exact BnB + LP observables ($\gamma_f/L, \gamma/L, \iota/L, \gamma_t/L, \gamma_c/L, \gamma_R/L, \rho_2/L, \alpha/L, \mathrm{IG}_\gamma, \gamma_R/\gamma, \gamma/\alpha$) across **all `255/289` (`88.2%`) cycles with $5 \le L \le 28$** (`184/212` `3x+d` + `71/77` `5x+d`).

### 5.1 Bit-Exact Rotation Invariance & Representative Cycles (`[C]`)

Across **all `4,422` non-trivial cyclic shifts** of all `289` cycles: **`int_err = 0`** across all `7` integer invariants and **`max |gf_shift - gf| = 8.882e-15`** (`max_lp_viol = 8.882e-16`).

| Family | $x_{\min}$ | $L$ | $S$ | Stratum | $\gamma$ | $\iota$ | $\gamma_t$ | $\gamma_c$ | $\gamma_R$ | $\rho_2$ | $\alpha$ | $\gamma_f$ | $\mathrm{IG}_\gamma$ | $\gamma_R/\gamma$ | $\gamma/\alpha$ |
|---|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` | 17 | 7 | 11 | B | 2 | 2 | 2 | 2 | 3 | 2 | 3 | `2.0000` | `1.00000` | `1.5000` | `0.6667` |
| **`3x+59`** | **217** | **6** | **10** | **B** | **2** | **2** | **2** | **2** | **3** | **1** | **3** | **`1.5000`** | **`1.33333`** ($4/3$) | `1.5000` | `0.6667` |
| `3x+187` | 43 | 12 | 26 | A | 3 | 3 | 3 | 3 | 5 | 2 | 5 | `2.5000` | **`1.20000`** ($6/5$) | `1.6667` | `0.6000` |
| `3x+5` | 187 | 17 | 27 | B | 3 | 3 | 3 | 3 | 5 | 3 | 7 | `3.0000` | `1.00000` | `1.6667` | `0.4286` |
| `5x+69` | 307 | 18 | 42 | B | 3 | 3 | 3 | 3 | 5 | 2 | 8 | `2.5000` | **`1.20000`** ($6/5$) | `1.6667` | `0.3750` |
| `5x-41` | 39 | 21 | 47 | A | 4 | **5** | 4 | 4 | 7 | 4 | 8 | `4.0000` | `1.00000` | `1.7500` | `0.5000` |
| `3x+29` | 3,811 | 41 | 65 | B | — | — | — | — | — | — | — | `7.0000` | — | — | — |
| `3x-181` | 3,605 | 43 | 68 | B | — | — | — | — | — | — | — | `8.0000` | — | — | — |
| `5x-81` | 1,079 | 47 | 109 | B | — | — | — | — | — | — | — | `8.0000` | — | — | — |
| `3x+125` | 899 | 74 | 118 | B | — | — | — | — | — | — | — | `13.0000` | — | — | — |

### 5.2 Stratified Paired-$t$ Comparison vs `48` $\mathcal{P}(\mathbf{v})$ & `48` $\mathcal{G}(L, S)$ Bridges (`[C][R]`)

| Stratum ($L \ge 5$) | $N_{\mathrm{all}}$ | $\gamma_f/L$ all ($\mathcal{P}/\mathcal{G}$) | $N_{\mathrm{ex}}$ ($L \le 28$) | $\gamma_f/L$ ($\mathcal{P}/\mathcal{G}$) | $\gamma/L$ ($\mathcal{P}/\mathcal{G}$) | $\iota/L$ ($\mathcal{P}/\mathcal{G}$) | $\gamma_t/L$ ($\mathcal{P}/\mathcal{G}$) | $\gamma_c/L$ ($\mathcal{P}/\mathcal{G}$) | $\gamma_R/L$ ($\mathcal{P}/\mathcal{G}$) | $\rho_2/L$ ($\mathcal{P}/\mathcal{G}$) | $\alpha/L$ ($\mathcal{P}/\mathcal{G}$) | $\mathrm{IG}_\gamma$ ($\mathcal{P}/\mathcal{G}$) | $\gamma_R/\gamma$ ($\mathcal{P}/\mathcal{G}$) | $\gamma/\alpha$ ($\mathcal{P}/\mathcal{G}$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| ALL `3x+d` | 212 | `-0.55/-1.05` | 184 | `-0.53/-0.89` | `-0.59/-0.92` | `-0.82/-1.01` | `-0.84/-1.14` | `-0.74/-1.00` | `-1.14/-1.52` | `-0.46/-0.85` | `+0.49/+0.57` | `-0.99/-0.69` | `-0.49/-0.60` | `-0.77/-1.04` |
| Stratum A ($d > 0$) | 92 | `-1.10/-1.15` | 72 | `-1.03/-0.68` | `-1.21/-0.83` | `-1.38/-0.92` | `-0.73/-0.42` | `-1.26/-0.78` | `-1.98/-1.51` | `-0.84/-0.52` | `-0.36/-0.77` | `-1.84/-1.66` | `-0.54/-0.75` | `-0.81/-0.29` |
| **Stratum B (all)** | **120** | **`+0.17/-0.43`** | **112** | **`+0.10/-0.61`** | **`+0.15/-0.54`** | **`-0.01/-0.58`** | **`-0.47/-1.12`** | **`+0.04/-0.67`** | **`+0.17/-0.72`** | **`+0.05/-0.66`** | **`+1.06/+1.55`** | **`+0.11/+0.22`** | **`-0.17/-0.13`** | **`-0.31/-1.11`** |
| Stratum B ($d > 0$) | 41 | `-0.39/-1.06` | 37 | `-0.29/-0.97` | `+0.00/-0.65` | `-0.30/-0.72` | `+0.30/-0.55` | `+0.44/-0.38` | `+0.74/-0.28` | `-0.60/-1.22` | `+1.39/+1.84` | `+0.77/+0.56` | `+0.93/+0.55` | `-0.64/-1.33` |
| Stratum B ($d < 0$) | 79 | `+0.36/+0.01` | 75 | `+0.24/-0.22` | `+0.17/-0.26` | `+0.16/-0.24` | `-0.81/-0.99` | `-0.19/-0.55` | `-0.24/-0.68` | `+0.32/-0.18` | `+0.27/+0.57` | `-1.78/-3.22` | `-0.72/-0.45` | `+0.03/-0.48` |
| ALL `5x+d` | 77 | `-2.12/-1.33` | 71 | `-2.33/-1.46` | `-2.68/-1.88` | `-2.33/-1.54` | `-2.22/-2.08` | `-3.07/-2.32` | `-2.95/-2.31` | `-1.97/-1.03` | `+1.04/+0.71` | `-2.28/-2.78` | `+0.49/+0.11` | `-2.64/-1.68` |

**Complete Stratum B Null & Matching Integrality-Gap Rate (`[C][R]`):**
1. On the physically relevant **`3x+d` Stratum B** ($x_{\min} \ge |d|$, $N_{\mathrm{all}} = 120$, $N_{\mathrm{ex}} = 112$), **all `12` domination observables collapse completely to null (`max |t| = 1.55` vs both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$)**. (On `Stratum B d < 0`, `IG` shows `-3.22` solely because `0/75` real negative cycles hit the `0.9%` rare event where expected count is `0.67`; combined Stratum B is `t = +0.11 / +0.22`.)
2. Across all `255` exact real cycles ($L \le 28$), **`252/255` (`98.8%`)** have exact $\mathrm{IG}_\gamma = 1$, and **`3/255` (`1.2%`)** have strictly positive integrality gaps (`3x+59` $\mathrm{IG} = 4/3$, `3x+187` $\mathrm{IG} = 6/5$, `5x+69` $\mathrm{IG} = 6/5$). On Stratum B, the real integrality-gap rate **`1/112` (`0.9%`)** matches the matched null ensembles identically (**`53/5,376` (`1.0%`)** on $\mathcal{P}(\mathbf{v})$ and **`48/5,376` (`0.9%`)** on $\mathcal{G}(L, S)$).
3. On `5x+d`, the modest `-2.0` to `-3.5` depression in domination density reflects low-altitude $d < 0$ cycles ($x_{\min} \sim |d|$ where $5x_{\min} - |d|$ still experiences a $20\%$ multiplicative depression creating sharper visibility peaks), wholly absent in `3x+d` Stratum B (`+0.15/-0.54`).

---

## 6. Elimination Filter Verdict (`Test 443`) & Negative-Barrier Synthesis (`[R]`)

Continent `C416` (`Test 443`) closes decisively as a **Negative Barrier (`0` LOC Lean)**:
1. **Algebraic Rigidity Across $2$-Adic, Schreier, & Inverse-Tree Domains:** Lagarias–Bernstein conjugacy (`[P1a]`), prime-Schreier scaling (`[P2a]`), and inverse-tree scaling (`[P3a]`) lock every domination, independent/total/connected/Roman domination, $2$-packing, fractional LP, and directed-kernel invariant bit-for-bit across `3x+1`, `3x-1`, and `3x+5`.
2. **Closed-Form Collapse vs Non-Separating Gaps:** Full $U(H_k^{\mathrm{univ}})$, hub-punctured $\widetilde{H}_k^{\mathrm{univ}}$ (`[P1c]`, explicit $\{3, 21\}$ $2$-packing), and all inverse trees $T_{q,d}^{-D}$ (`[P3b–d]`, exact Period-1/2/3/4 level-sum laws) have exact $\mathrm{IG}_\gamma \equiv 1$ and satisfy Vizing's Conjecture unconditionally via $\rho_2 = \gamma$. Prime Schreier graphs produce large certified gaps up to `5/3 = 1.66667` that are completely indifferent to $d = +1$, while all `18` tested Collatz Cartesian products satisfy Vizing's Conjecture (`0` violations).
3. **Modular Kernel Rosetta Trap Exposed (`[P1d–e]`):** The `97.7%` vs `0–4.5%` modular functional-digraph kernel separation is proved to be an artifact of trivial small odd-cycle embeddings (`1->4->2->1`, `5->7->10->5`, `1->3->8->4->2->1`), while `3x+1` itself already loses kernels at $p = 19, 211$.
4. **Real-Cycle Bridge Indistinguishability (`[P4]`):** On `3x+d` Stratum B (`N = 120`), all `12` cyclic-NVG domination observables and the exact LP integrality-gap rate (`0.9%` vs `1.0% / 0.9%`) are statistically indistinguishable from random permutations $\mathcal{P}(\mathbf{v})$ and geometric bridges $\mathcal{G}(L, S)$ (`max |t| = 1.55`).
5. **Replay Certification:** All four strict-C11 binaries compiled cleanly with `-O2 -Wall -Wextra -Werror -std=c11`, passed every brute-force and primal-dual self-test with `0` discrepancies, and completed full end-to-end replay inside `ulimit -v 240000` and `timeout 12s` per binary (`EXIT 0`, total wall time `5.22 s`).
