# Wave 185B — C407 (Network $k$-Core Decomposition, Onion/Shell Percolation, Directed $D$-Cores & $k$-Truss Cohesion) & C408 (First-Order Convex Optimization Geometry: Frank–Wolfe, Away-Step/Pairwise FW & ADMM/Douglas–Rachford Splitting) (Tests 434–435)

> **Epistemic Status:** Closed as dual **Negative Barriers (`[P][C][R]`)** under `docs/METHODOLOGY.md` (`0` LOC Lean, `Candidate Dossier #170`). Both C11 suites compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and passed independent replay verification (`EXIT 0` under `ulimit -v 240000`, `timeout 12s` per binary: `C407` in `4.92 s`, `C408` in `10.79 s`).

---

# Continent C407 (Elimination Filter Test 434): Network $k$-Core Decomposition, Onion/Shell Percolation, Graph Degeneracy, Directed $D$-Cores, & $k$-Truss Cohesion on Collatz Graphs

> **Epistemic Tags:** `[P]` Proved mathematical theorem; `[C]` Exact computational certification (deterministic C11 suite, exact `int64_t`/`__int128` arithmetic, `0` self-test mismatches); `[R]` Refuted hypothesis / negative barrier; `[H]` Open conjecture / unproved asymptotic pattern.
> **Verdict:** **FAST-KILLED / NEGATIVE BARRIER PROVED (`0` LOC Lean).** Every modular, $2$-adic, multi-valuation prime Schreier, global $h$-step reachability, stopping-time visibility, and cyclic real-cycle cohesion invariant either collapses rigidly by algebraic conjugacy / outerplanarity, reduces to a trivial cycle-detection Rosetta equivalence, or yields a complete Stratum B null against random cyclic bridges.

---

## 1. Executive Summary

Continent `C407` investigates combinatorial shell-peeling and cohesive-subgraph hierarchy theory on Collatz graphs: undirected $k$-core degeneracy $\delta^*(G) = \max_{H \subseteq G} \delta(H)$ (Matula–Beck linear-time peeling), exact Hébert-Dufresne–Grochow–Allard onion-layer depth $L_{\mathrm{onion}}(v)$, Giatsidis–Thilikos–Vazirgiannis directed $(k_{\mathrm{in}}, k_{\mathrm{out}})$-$D$-cores, Cohen's $k$-truss triangle-support peeling, Eidsaa–Almaas weighted strength $s$-cores, Nash-Williams arboricity $\Upsilon(G)$, and $r$-neighbor bootstrap percolation.

Across three independent instruments (`220` modular Collatz functional graphs, `50` random functional graphs, `2`-adic Syracuse transition graphs through $k = 14$ [$N = 8,192$], `395` prime Schreier scaling pairs across $p \in [11, 251]$, global $h$-step reachability & bootstrap percolation on $N = 2,000$ odd integers across `5` maps, `8` length-`1,024` stopping-time / valuation-sum visibility graphs vs matched shuffles, and an exhaustive real-cycle atlas of `290` primitive cycles with $L \ge 5$ [`212` `3x+d` + `78` `5x+d`]):

1. **Theorem 1 (`[P1]` — Exact Functional-Graph Shell, Onion, $D$-Core, Truss, & Arboricity Collapse Law):** Every finite functional graph $G_f$ has $\delta^*(U_f) \le 2$, $2$-core equal to the union of cycles of length $\ge 3$, $3$-core $\equiv \emptyset$, $D(1,1) = D(1,0) = \mathrm{Per}(f)$ (all cycles including fixed points and $2$-cycles), $D(k_{\mathrm{in}}, k_{\mathrm{out}}) \equiv \emptyset$ for all $\max(k_{\mathrm{in}}, k_{\mathrm{out}}) \ge 2$, $t_{\max}(U_f) = 3$ iff a $3$-cycle exists, and exact onion depth separating $m \ge 3$ components ($L_{\mathrm{shell}}(v) = h_{\mathrm{tree}}(v) + 1$) from pure-tree $m \in \{1, 2\}$ components ($\max L_{\mathrm{shell}} = \lfloor \mathrm{diam}(T)/2 \rfloor + 1$). Verified with **`0` errors** across `270/270` graphs `[C]`.
2. **Theorem 2 (`[P2]` — Universal $2$-Adic Syracuse Conjugacy, Two-Shell Degeneracy, Diagonal $D$-Core Clique, & Super-Hub Bootstrap Percolation):** By Lagarias–Bernstein $2$-adic isometry, $H_k^{(q,d)}$ is graph-isomorphic to a universal shift-reachability digraph $H_k^{\mathrm{univ}}$ (constant in-degree $d^- \equiv k$) across **all** odd $(q,d)$ (`0` discrepancies across `5` maps $\times$ `8` levels $k = 3..10$) `[P][C]`. For all $k \ge 5$, $V_k \setminus \{3, 2^k - 1\}$ is a $(k+1)$-core (`[P]`), exact two-shell collapse $\delta^*(H_k^{\mathrm{univ}}) = k + 1$ with $k$-shell $\{3, 2^k - 1\}$ holds for all $5 \le k \le 14$ (`[C]`), the diagonal $D$-core contains an exact directed clique/near-clique $C_k$ of order $\lceil k/2 \rceil + 1$ at $k_{\mathrm{diag}} = \lfloor k/2 \rfloor + 1$ (tight for $k = 4..12$) `[P][C]`, and **every** pair of distinct vertices percolates `100%` of $H_k^{\mathrm{univ}}$ in $\le 2$ rounds under $r = 2$ bootstrap percolation ($p_c(2) = 2^{2-k} \to 0$) `[P][C]`.
3. **Theorem 3 (`[P3]` — Prime Schreier Scaling Isomorphism, Constant Triangle Polynomial, & $V_{\max} = 3 \to 4$ Domino-Avalanche Phase Transition):** For every prime $p \nmid d$, $\psi_d(x) = dx \bmod p$ is a simultaneous isomorphism $\mathcal{S}_p^{(q,1)}(V_{\max}) \cong \mathcal{S}_p^{(q,d)}(V_{\max})$ (`395/395` pairs, `0` errors) `[P][C]`. For fixed $V_{\max}$ and large $p \nmid qd$, the triangle count freezes at the exact $(q,d,p)$-independent constant $T(V_{\max}) = \frac{2}{3} V_{\max}(V_{\max}-1)(2V_{\max}-1)$ (`4, 20, 56, 120, 220`), driving $3$-truss coverage to $O(V_{\max}^2 / p) \to 0$ — contrasting sharply with $100\%$ resonant $k$-truss explosions on Abelian degenerations $p \mid d$ (`p = 29, 61, 101`) `[P][C]`. Remarkably, non-Abelian degeneracy exhibits a sharp **$V_{\max} = 3 \to 4$ Domino-Avalanche Phase Transition**: $\delta^* = 2V_{\max} - 1$ for $V_{\max} \in \{2, 3\}$ vs $\delta^* = 2V_{\max} - 2$ for $V_{\max} \ge 4$, driven by a $2$-bootstrap peeling cascade along the doubling chain $z \mapsto 2z$ whose propagation overlap $V_{\max} - 2$ crosses threshold $2$ at $V_{\max} = 4$ `[P][C]`.
4. **Theorem 4 (`[P4]` — Global $h$-Step Functional-Power Degeneracy & Reverse-Basin Percolation Threshold Law):** On odd integer windows $V_N$, $\delta^*(G_{\mathrm{orb}}^{(q,d)}(N, h)) = \max(h, \min(L_{\max}(N) - 1, 2h))$ (`25/25` exact matches, `0` errors) `[P][C]`, which separates `3x+1` from cycle-bearing `3x-1`/`3x+5` **only** via trivial post-hoc detection of already-contained cycles (Rosetta-equivalence barrier `[R]`). Bootstrap percolation undergoes a discontinuous $r = h$ phase transition ($p_c(3)$ drops $5\times$–$13\times$ from `0.344` at $h = 2$ to `0.026–0.063` at $h = 3$) `[P][C]`.
5. **Theorem 5 (`[P5]` — Universal Linear & Cyclic HVG Outerplanar Collapse) & Complete Stratum B Real-Cycle Null (`[R]`):** Every linear and cyclic Horizontal Visibility Graph is outerplanar, forcing $\delta^*(G_{\mathrm{HVG}}) \le 2$ (identically $2$ on cycles $L \ge 3$), $3$-core $\equiv \emptyset$, $4$-truss $\equiv \emptyset$, and $|E| \le 2L - 3$ (`8/8` linear + `290/290` cyclic graphs, `0` errors; `170/170` distinct-altitude cycles are exact maximal outerplanar triangulations) `[P][C]`. On stopping-time Natural Visibility Graphs, all three `3x+d` maps share identical plateau-induced coreness depression (`z = -4.71, -2.36, -3.66`) `[C][R]`. Across all `290` real cycles (`bit-exact 0 int / 0.000e+00 float` rotation invariance across all $L$ shifts), all `8` cyclic NVG cohesion invariants (`deg*`, `mean_c/L`, `max_gl`, `t_max`, `H_core`, `tau4`, `s_max/L`, `rho_boot3`) are statistically indistinguishable from both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L,S)$ on Stratum B (`120` `3x+d` cycles: mean $z \in [-0.03, +0.20]$ vs $\mathcal{P}$, $[-0.01, +0.15]$ vs $\mathcal{G}$; `41` Stratum B $d > 0$ cycles: mean $z \in [-0.33, +0.20]$) `[C][R]`.

---

## 2. Instrument 1 — Modular Functional Collapse, $2$-Adic Syracuse Graphs, & Multi-Valuation Prime Schreier Graphs

### 2.1 Theorem 1 (`[P1]`): Exact Functional-Graph Shell, Onion, $D$-Core, Truss, & Arboricity Collapse Law

**Theorem 1 (`[P1]`).** Let $G_f = (V, E_f)$ be any finite functional digraph ($d_{\mathrm{out}}(v) = 1$ for all $v \in V$, retaining self-loops $v \to v$), and let $U_f = (V, E_U)$ be its underlying simple undirected graph (removing self-loops and merging $2$-cycles into single undirected edges). Let $\mathrm{Per}(f) = \bigcup_C V(C)$ be the union of all directed cycles of $G_f$, and for each transient vertex $v \notin \mathrm{Per}(f)$ let $h_{\mathrm{tree}}(v)$ be its subtree height (length of the longest directed path from a leaf to $v$). Then:

1. **Undirected $k$-Core & Degeneracy:** Every nonempty induced subgraph $H \subseteq U_f$ satisfies $|E(H)| \le |V(H)|$, hence $\delta(H) \le 2$ and $\delta^*(U_f) \le 2$. Specifically, the exact undirected $2$-core is
   $$C_2(U_f) = \bigcup \{ V(C) : C \text{ is a directed cycle of } G_f \text{ with } |C| \ge 3 \},$$
   $C_k(U_f) = \emptyset$ for all $k \ge 3$, and $\delta^*(U_f) = 2 \iff G_f$ contains a cycle of length $\ge 3$ (else $1$ if $|E_U| \ge 1$, else $0$).
2. **Exact Within-Shell Onion Depth Dichotomy:**
   - On every component whose cycle $C$ has length $m \ge 3$, every cycle vertex has $c(v) = 2, L_{\mathrm{shell}}(v) = 1$, and every transient vertex $v \notin C$ has $c(v) = 1$ and **$L_{\mathrm{shell}}(v) = h_{\mathrm{tree}}(v) + 1$** (the $2$-core $C$ acts as an immovable barrier, so $1$-core peeling strips attached in-trees strictly bottom-up by subtree height, not by distance to $C$).
   - On every pure-tree component ($m \in \{1, 2\}$, where collapsing the $1$- or $2$-cycle leaves an undirected tree $T$ with $|V(T)| \ge 2$), simultaneous leaf peeling proceeds inward from **all** undirected leaves toward the Jordan center, yielding $\max_{v \in T} L_{\mathrm{shell}}(v) = \lfloor \mathrm{diam}(T)/2 \rfloor + 1$.
3. **Directed $(k_{\mathrm{in}}, k_{\mathrm{out}})$-$D$-Cores:** Every induced subdigraph $H \subseteq G_f$ obeys $d_{\mathrm{out}}^H(v) \le 1$ and $\sum_{v \in V(H)} d_{\mathrm{in}}^H(v) = \sum_{v \in V(H)} d_{\mathrm{out}}^H(v) \le |V(H)|$, forcing $\min_{v \in V(H)} d_{\mathrm{in}}^H(v) \le 1$. Hence:
   - $D(k_{\mathrm{in}}, k_{\mathrm{out}})(G_f) = \emptyset$ whenever $\max(k_{\mathrm{in}}, k_{\mathrm{out}}) \ge 2$;
   - $D(0, 1)(G_f) = V$;
   - $D(1, 1)(G_f) = D(1, 0)(G_f) = \mathrm{Per}(f)$ (all cycles, including fixed points and $2$-cycles);
   - Under directed $(1, 0)$-peeling, every transient vertex $v \notin \mathrm{Per}(f)$ peels in exact round $h_{\mathrm{tree}}(v) + 1$ (even on $m \in \{1, 2\}$ components, because self-loops and $2$-cycles preserve $d_{\mathrm{in}} \ge 1$).
4. **$k$-Truss & Arboricity:** $t_{\max}(U_f) = 3 \iff G_f$ contains a directed $3$-cycle (else $2$ if $|E_U| \ge 1$, else $0$); $4$-truss $\equiv \emptyset$; Nash-Williams arboricity $\Upsilon(U_f) = \delta^*(U_f) \in \{0, 1, 2\}$.

**Computational Certification (`[C]`):** Verified with **`0` discrepancies** across all `220` modular Collatz functional graphs ($p \in [5, 199]$ across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) and `50` random functional graphs ($n \in [20, 199]$), alongside `30` random-graph cross-checks of Matula–Beck vs naive onion, bucket-queue $k$-truss vs naive iterative $k$-truss, and weighted $s$-core vs $k$-core (`0` mismatches).

---

### 2.2 Theorem 2 (`[P2]`): $2$-Adic Syracuse Transition Graphs $H_k^{(q,d)}$

For $k \ge 3$, let $H_k^{(q,d)}$ be the $1$-step Syracuse transition digraph on $V_k = (\mathbb{Z}/2^k\mathbb{Z})^\times$ ($N = 2^{k-1}$ odd residues), connecting odd $x$ to every odd $y \bmod 2^k$ reachable in one Syracuse step from the $2$-adic cylinder $x + 2^k \mathbb{Z}_2$.

**Theorem 2 (`[P2]`).**
1. **Universal Lagarias–Bernstein Isomorphism (`[P2a]`):** For all odd integers $q, d$, the parity-vector $2$-adic isometry $Q_{q,d}: \mathbb{Z}_2 \to \mathbb{Z}_2$ restricts to a bijection on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ inducing an **exact directed graph isomorphism** $H_k^{(q,d)} \cong H_k^{\mathrm{univ}}$, where $H_k^{\mathrm{univ}}$ has out-neighborhoods
   $$N^+(z) = \begin{cases} V_k & \text{if } v_2(z - 1) \ge k - 1 \text{ (i.e., } z \in \{1, 1 + 2^{k-1}\}\text{)}, \\ \{ \lfloor z / 2^v \rfloor + 2^{k-v} t \bmod 2^k : 0 \le t < 2^v \} & \text{if } v = v_2(z - 1) \in \{1, \dots, k - 2\}. \end{cases}$$
   In $H_k^{\mathrm{univ}}$, **every** vertex $y \in V_k$ has constant in-degree $d^-(y) = k$ (unique preimage $1 + 2^v y \bmod 2^k$ for each $v \in \{1, \dots, k-1\}$, plus $z = 1$), $|E_{\mathrm{dir}}(H_k^{\mathrm{univ}})| = k \cdot 2^{k-1}$, and there are exactly $k$ self-loops $\{1\} \cup \{(1 - 2^v)^{-1} \bmod 2^k : 1 \le v \le k-1\}$. Consequently, **every** $k$-core, onion, $D$-core, $k$-truss, and bootstrap-percolation invariant of $H_k^{(q,d)}$ is bit-for-bit identical across all odd $(q, d)$.
2. **Exact $(k+1)$-Core Lower Bound & Two-Shell Law (`[P2b]`):**
   - For all $k \ge 3$, constant in-degree $d^- \equiv k$ implies $|E(U(H_k^{\mathrm{univ}})[S])| \le k|S|$ for every $S \subseteq V_k$, yielding universal upper bounds $\delta^*(H_k^{\mathrm{univ}}) \le 2k$ and $\Upsilon(H_k^{\mathrm{univ}}) \le k + 1$.
   - For all $k \ge 5$, exactly two vertices — $z = 3$ (whose two out-neighbors $\{1, 1 + 2^{k-1}\}$ are both universal dominating hubs already in $N^-(3)$) and $z = 2^k - 1$ (whose $v = 1$ self-loop removes one distinct edge) — have undirected degree $k$. Every other vertex $z \equiv 3 \pmod 4$ has at most one mutual edge (since two distinct $w_1, w_2 \le k-2$ cannot satisfy $2^{w_1} z - 2^{w_2} z \equiv 2^{k-1} \pmod{2^k}$), and for $k \ge 5$ the unique $v = 1$ neighbors $\{7\}$ (of $3$) and $\{2^{k-1} - 1\}$ (of $2^k - 1$) are distinct and carry no mutual edges, so removing $\{3, 2^k - 1\}$ leaves $V_k \setminus \{3, 2^k - 1\}$ with minimum degree $k + 1$. Thus $\delta^*(H_k^{\mathrm{univ}}) \ge k + 1$ for all $k \ge 5$ (`[P]`).
   - *(At $k = 4$, $2^{k-1} - 1 = 7$ coincides with $7$, losing two edges simultaneously and collapsing $H_4^{\mathrm{univ}}$ to a single $4$-core!)*
   - **Computed Two-Shell Tightness (`[C]` / `[H]`):** Through $k = 14$ ($N = 8,192$, $|E_U| = 114,583$), $\delta^*(H_k^{\mathrm{univ}}) = k + 1$ holds **exactly** for all $5 \le k \le 14$, with $k$-shell $= \{3, 2^k - 1\}$ and $(k+1)$-core $= V_k \setminus \{3, 2^k - 1\}$.
3. **Exact Diagonal $D$-Core Clique (`[P2c]`):** For all $k \ge 4$, the subset $C_k = \{1\} \cup \{1 + 2^j : \lfloor k/2 \rfloor \le j \le k - 1\}$ of size $\lceil k/2 \rceil + 1$ satisfies $d_{\mathrm{in}}^{C_k}(z) \ge \lfloor k/2 \rfloor + 1$ and $d_{\mathrm{out}}^{C_k}(z) \ge \lfloor k/2 \rfloor + 1$ for every $z \in C_k$ (a complete directed clique $K_{r+1}$ with self-loops when $k = 2r$; $K_{r+2}$ minus the self-loop at $1 + 2^r$ when $k = 2r + 1$), while $V_k$ itself realizes the rightmost Pareto point $(k, 2 : 2^{k-1})$ (and loopless $(k-1, 2 : 2^{k-1} - 1)$ after peeling $2^k - 1$). Tightness of $D(\lfloor k/2 \rfloor + 1, \lfloor k/2 \rfloor + 1) = C_k$ is verified for all $4 \le k \le 12$ `[C]`.
4. **Universal $2$-Round Super-Hub Bootstrap Percolation (`[P2d]`):** For all $k \ge 3$ and **every** pair of distinct vertices $\{u, v\} \subset V_k$, $r = 2$ bootstrap percolation activates `100%` of $H_k^{\mathrm{univ}}$ in at most `2` rounds (since both universal hubs $\{1, 1 + 2^{k-1}\}$ are adjacent to every other vertex, activating by Round 1 and flooding all remaining vertices by Round 2). Hence $p_c(2; H_k^{\mathrm{univ}}) = 2^{2-k} \to 0$ with zero variance `[P]`.

| $k$ | $N$ | $|E_U|$ | $\delta^*$ | $L_{\mathrm{onion}}^{\max}$ | $t_{\max}$ | Triangles | $p_c(2)$ | $p_c(3)$ | $p_c(4)$ | $D$-Core Pareto Frontier (with loops) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 3 | 4 | 6 | 3 | 1 | 4 | 4 | 0.5000 | 0.5000 | 0.5000 | $(3,2:4)$ |
| 4 | 8 | 22 | 4 | 2 | 5 | 28 | 0.2500 | 0.3750 | 0.5000 | $(3,3:3),(4,2:8)$ |
| 5 | 16 | 65 | 6 | 4 | 5 | 106 | 0.1250 | 0.1875 | 0.2500 | $(3,3:4),(5,2:16)$ |
| 6 | 32 | 171 | 7 | 5 | 6 | 321 | 0.0625 | 0.0938 | 0.1250 | $(4,4:4),(6,2:32)$ |
| 7 | 64 | 420 | 8 | 8 | 7 | 852 | 0.0312 | 0.0469 | 0.0625 | $(4,4:5),(7,2:64)$ |
| 8 | 128 | 988 | 9 | 10 | 7 | 2,127 | 0.0156 | 0.0234 | 0.0312 | $(5,5:5),(6,3:15),(8,2:128)$ |
| 9 | 256 | 2,259 | 10 | 13 | 8 | 5,062 | 0.0078 | 0.0117 | 0.0156 | $(5,5:6),(6,3:21),(9,2:256)$ |
| 10 | 512 | 5,065 | 11 | 15 | 8 | 11,724 | 0.0039 | 0.0059 | 0.0078 | $(6,6:6),(7,3:26),(10,2:512)$ |
| 11 | 1,024 | 11,198 | 12 | — | — | — | — | — | — | $(6,6:7),(8,3:54),(11,2:1024)$ |
| 12 | 2,048 | 24,498 | 13 | — | — | — | — | — | — | $(7,7:7),(9,3:81),(12,2:2048)$ |
| 13 | 4,096 | 53,157 | 14 | — | — | — | — | — | — | Two-shell exact: $\{3, 2^{13}-1\}$ |
| 14 | 8,192 | 114,583 | 15 | — | — | — | — | — | — | Two-shell exact: $\{3, 2^{14}-1\}$ |

**Certification (`[C]`):** `0` errors across `5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) $\times$ `8` levels ($k = 3..10$) vs $H_k^{\mathrm{univ}}$; `0` errors on Two-Shell law ($k = 5..14$); `0` errors on diagonal $D$-core ($k = 4..12$); `0` errors on exhaustive $r = 2$ percolation over all `2,666` pairs ($k = 3..7$) and all `5,576` $r = 3$ triples ($k = 4..6$).

---

### 2.3 Theorem 3 (`[P3]`): Multi-Valuation Prime Schreier Graphs $\mathcal{S}_p^{(q,d)}(V_{\max})$

For an odd prime $p$ and valuation cutoff $V_{\max} \ge 2$, let $\mathcal{S}_p^{(q,d)}(V_{\max})$ be the directed graph on $\mathbb{Z}/p\mathbb{Z}$ with edges $x \to (qx + d) 2^{-v} \bmod p$ for $v = 1, \dots, V_{\max}$.

**Theorem 3 (`[P3]`).**
1. **Simultaneous Scaling Isomorphism (`[P3a]`):** For every odd prime $p \nmid d$, the bijection $\psi_d(x) = d x \bmod p$ satisfies $(q \psi_d(x) + d) 2^{-v} \equiv \psi_d((qx+1) 2^{-v}) \pmod p$ for **all** $v \ge 1$ simultaneously, giving an exact graph isomorphism $\mathcal{S}_p^{(q,1)}(V_{\max}) \xrightarrow{\sim} \mathcal{S}_p^{(q,d)}(V_{\max})$. Hence all $k$-core, onion, $D$-core, $k$-truss, and bootstrap-percolation invariants are **bit-for-bit independent of $d$** for all $p \nmid d$ (`395/395` pairs across $p \in [11, 251]$, `0` errors `[C]`).
2. **Constant Triangle Polynomial & Non-Abelian vs Abelian $k$-Truss Dichotomy (`[P3b]`):**
   - When $p \nmid qd$ is sufficiently large (avoiding the finite set of small-exponent congruences $q^a \equiv 2^b \pmod p$ with $a \le 3$ and $|b| \le 3 V_{\max}$), each transitive triple $(v_1, v_2, v_3)$ with $v_1 \neq v_2$ and $v_2 \neq v_3$ yields a unique non-degenerate linear solution $x \in \mathbb{Z}/p\mathbb{Z}$ (if the $x$-coefficient vanishes via $q \equiv 2^{v_1+v_3-v_2} \pmod p$, the constant term simplifies to $d \cdot 2^{-v_3} \not\equiv 0 \pmod p$, giving `0` solutions!), while each non-constant cyclic triple yields one directed $3$-cycle. The total undirected triangle count freezes at the exact $(p, q, d)$-independent constant
     $$T(V_{\max}) = V_{\max}(V_{\max}-1)^2 + \frac{V_{\max}^3 - V_{\max}}{3} = \frac{2 V_{\max}(V_{\max}-1)(2V_{\max}-1)}{3},$$
     giving $T(2) = 4,\; T(3) = 20,\; T(4) = 56,\; T(5) = 120,\; T(6) = 220$. Thus the $3$-truss edge fraction decays as $O(V_{\max}^2 / p) \to 0$.
   - Conversely, on the **Abelian** degeneration $p \mid d$, vertex $0$ isolates and $\mathbb{F}_p^\times$ becomes a vertex-transitive multiplicative Cayley graph: it collapses to a single shell ($\delta^* = 2V_{\max}$, loopless $D$-core $(V_{\max}, V_{\max}: p - 1)$), and whenever a resonant congruence holds ($p \mid (2^r - q)$ or $p \mid (q^3 - 2^s)$, e.g. $p \in \{29, 61, 101\}$ for $q = 3, V_{\max} = 4$), **every** vertex participates in triangles, exploding to `100%` $3$-truss coverage (`168, 180, 400` triangles), whereas non-resonant primes (`p = 151, 191, 251`) have **`0` triangles** ($t_{\max} = 2$).
3. **Exact $V_{\max} = 3 \to 4$ Domino-Avalanche Phase Transition (`[P3c]`):** For large $p \nmid qd$, $1 - O(1/p) \to 100\%$ of vertices in $\mathcal{S}_p^{(q,d)}(V_{\max})$ have undirected degree $2 V_{\max}$, while $\{0, -dq^{-1}\}$ have degree $V_{\max} + 1$ and the $V_{\max}$ self-loop vertices have degree $2 V_{\max} - 2$. Testing the $(2V_{\max}-1)$-core is equivalent to running $2$-neighbor bootstrap percolation from this $O(V_{\max})$ defect seed set. For every $z \in \mathbb{F}_p^\times$, let $x(z) = q^{-1}(z - d)$. The out-neighborhoods $N^+(x(z))$ and $N^+(x(2z))$ overlap in $V_{\max} - 1$ vertices $\{z/2, \dots, z/2^{V_{\max}-1}\}$, and the next vertex $x(4z)$ along the doubling chain touches **$V_{\max} - 2$** of those vertices:
   - **Subcritical ($V_{\max} \in \{2, 3\}$):** $V_{\max} - 2 \le 1 < 2$, so the peeling cascade stalls locally (`2` vertices peel at $V_{\max}=2$; `8` at $V_{\max}=3$), leaving a giant **$(2 V_{\max} - 1)$-core** ($\delta^* = 3$ for $V=2$; $\delta^* = 5$ for $V=3$).
   - **Supercritical ($V_{\max} \ge 4$):** $V_{\max} - 2 \ge 2$! For $q = 3$, vertex $0$ and self-loop $x_2 = d$ both peel in Round 1 and share $V_{\max} - 2 \ge 2$ common out-neighbors $\{d/2, \dots, d/2^{V_{\max}-2}\}$, igniting a **global doubling-chain domino avalanche** that annihilates `100%` of the $(2 V_{\max} - 1)$-core (e.g. `p = 251, V = 4`: `234/251` vertices have degree `8`, yet the `7`-core collapses to `0` in `8` rounds: `7 → 5 → 8 → 11 → 20 → 51 → 93 → 56 → 0`), dropping degeneracy cleanly to **$\delta^* = 2 V_{\max} - 2$** (core size $p - 2$).

| $V_{\max}$ | $T_{\mathrm{form}}$ | Predicted $\delta^*$ | $p = 251$ ($\delta^*$, top, `#tri`) | $p = 509$ ($\delta^*$, top, `#tri`) | $p = 1009$ ($\delta^*$, top, `#tri`) |
|---:|---:|---:|---|---|---|
| 2 | 4 | $2V-1 = 3$ | `3, 249, 4` | `3, 507, 4` | `3, 1007, 4` |
| 3 | 20 | $2V-1 = 5$ | `5, 243, 20` | `5, 501, 20` | `5, 1001, 20` |
| 4 | 56 | $2V-2 = 6$ | `6, 249, 56` | `6, 507, 56` | `6, 1007, 56` |
| 5 | 120 | $2V-2 = 8$ | `8, 249, 118` | `8, 507, 119` | `8, 1007, 120` |
| 6 | 220 | $2V-2 = 10$ | `10, 249, 217` | `10, 507, 213` | `10, 1007, 219` |

*(Small deficits below $T_{\mathrm{form}}$ at $V = 5, 6$ arise solely from low-order modular collisions at finite $p$.)* Comparing non-Abelian `3x+1`, `5x+1`, `7x+1` against random $4$-out-regular digraphs at $V_{\max} = 4$: all three Collatz maps have identical large-$p$ degeneracy $\delta^* = 6$, identical $D$-core $(3,3 : p - 2)$, and identical `56`-triangle truss collapse (`e_t3/m = 0.134` at $p = 251$), whereas random $4$-out-regular digraphs exhibit fluctuating $\delta^* \in \{5, 6\}$ and fragmented $D$-core frontiers `(1,4)(2,3)` due to Poisson in-degree variance `[C]`.

---

## 3. Instrument 2 — Global $h$-Step Reachability, Bootstrap Percolation, & Visibility Graphs

### 3.1 Theorem 4 (`[P4]`): Global $h$-Step Functional-Power Degeneracy & Reverse-Basin Percolation

Let $G_{\mathrm{orb}}^{(q,d)}(N, h)$ be the simple undirected $h$-step reachability graph on $V_N = \{1, 3, \dots, 2N-1\}$, connecting distinct $x, y \in V_N$ whenever $T_{q,d}^j(x) = y$ for some $1 \le j \le h$. Let $L_{\max}(N)$ be the maximum length of a directed cycle of $T_{q,d}$ completely contained in $V_N$.

**Theorem 4 (`[P4]`).**
1. **Exact $h$-Step Degeneracy Dichotomy (`[P4a]`):** Orienting every edge forward along the orbit gives max out-degree $\le h$. Every acyclic induced subgraph has a source of undirected degree $\le h$, while any contained directed path of length $h$ spans a $(h+1)$-clique (achieving $\delta^* \ge h$), and any contained cycle $C$ of length $L$ induces the circulant power $C_L^{\{1,\dots,h\}}$ of uniform degree $\min(L - 1, 2h)$. Therefore, whenever $V_N$ contains a directed path of length $h$:
   $$\delta^*\!\left(G_{\mathrm{orb}}^{(q,d)}(N, h)\right) = \max\!\big(h,\; \min(L_{\max}(N) - 1,\; 2h)\big).$$
   **Rosetta-Equivalence Barrier (`[R]`):** The statement $\delta^*(G_{\mathrm{orb}}^{(3,1)}(N, h)) = h\;\forall N, h$ is logically equivalent to the non-existence of nontrivial Collatz cycles, detecting a cycle **only** after the entire cycle already lies inside $V_N$.
2. **Reverse-Basin $r = h$ Bootstrap Phase Transition (`[P4b]`):** In $G_{\mathrm{orb}}^{(q,d)}(N, h)$, every vertex on a chain has $h$ forward edges to its next $h$ ancestors. When $r \le h$, seeding any $r$ consecutive vertices near a basin root/cycle activates `100%` of the reverse subtree below it, driving $p_c(r) = O(r / |B_{\max}|)$ (scaling with basin multiplicity: `1` for `3x+1`, `3` for `3x-1`, multi-basin for `3x+5`). When $r > h$, every reverse-tree leaf ($q \mid x$, density $1/q$) has degree $\le h < r$ and can never activate unless seeded, creating a sharp upward jump in $p_c(r)$.

| Map | $L_{\max}(2000)$ | $\delta^*(h=1,2,3,4,6)$ | `c >= 6` frac | $\bar{c}(h=6)$ | $t_{\max}(h=6)$ | $p_c(r=2,\; h=2/3)$ | $p_c(r=3,\; h=2/3)$ |
|---|---:|---|---:|---:|---:|---|---|
| `3x+1` | 1 | `1, 2, 3, 4, 6` | `0.6920` | `5.235` | `7` | `0.0106 / 0.0065` | `0.3439 / 0.0259` |
| `3x-1` | 7 | `2, 4, 6, 6, 6` | `0.6695` | `5.208` | `7` | `0.0299 / 0.0181` | `0.3428 / 0.0541` |
| `3x+5` | 17 | `2, 4, 6, 8, 12` | `0.6610` | `5.294` | `9` | `0.0379 / 0.0231` | `0.3447 / 0.0633` |
| `5x+1` | 3 | `2, 2, 3, 4, 6` | `0.3665` | `3.905` | `7` | `0.2209 / 0.1795` | `0.4193 / 0.2758` |
| `7x+1` | 1 | `1, 2, 3, 4, 6` | `0.1475` | `2.550` | `7` | `0.2952 / 0.2644` | `0.4415 / 0.3532` |

**Certification (`[C]`):** `25/25` exact matches (`0` errors) for Theorem 4 (`[P4a]`). Bulk core density and mean coreness are virtually identical across convergent `3x+1, 3x-1, 3x+5` (`|E_U| = 1665, 1665, 1664` at $h = 1$; `p_c(3) = 0.3439, 0.3428, 0.3447` at $h = 2$), while `5x+1` and `7x+1` lose bulk core density solely due to positive escape drift.

### 3.2 Theorem 5 (`[P5]` — Linear Part) & Stopping-Time Visibility Graphs

**Theorem 5 (`[P5]` — Outerplanar HVG Collapse).** Let $G_{\mathrm{HVG}}$ be the Horizontal Visibility Graph of **any** finite sequence $y_0, \dots, y_{N-1}$ (linear on $\{0, \dots, N-1\}$ or cyclic on $\mathbb{Z}/L\mathbb{Z}$ with $L \ge 3$, connecting $i, j$ if all intermediate vertices along at least one arc satisfy $y_k < \min(y_i, y_j)$). If two edges $(i_1, j_1)$ and $(i_2, j_2)$ crossed in cyclic/linear order, then edge $(i_1, j_1)$ would imply $\min(y_{i_2}, y_{j_2}) < \min(y_{i_1}, y_{j_1})$ while edge $(i_2, j_2)$ would imply the strict reverse inequality — contradiction! Hence every linear and cyclic HVG is **outerplanar**, forcing:
$$\delta^*(G_{\mathrm{HVG}}) \le 2 \quad (= 2 \text{ identically for cyclic } L \ge 3), \qquad C_3(G_{\mathrm{HVG}}) = \emptyset, \qquad t_{\max}(G_{\mathrm{HVG}}) \le 3, \qquad |E(G_{\mathrm{HVG}})| \le 2N - 3,$$
with exact maximal-outerplanar triangulation ($|E| = 2L - 3$, $\#\text{triangles} = L - 2$, $t_{\max} = 3$) whenever all $L \ge 3$ cyclic altitudes are distinct.

On $N = 1,024$ consecutive odd integers $x_i = 2i + 1$ (`16` matched i.i.d. shuffles per signal):
- **Linear HVG Collapse (`[C]`):** `8/8` sequences (`3x+1, 3x-1, 3x+5` total odd stopping time $\sigma_{\mathrm{tot}}$ + all `5` maps' exact $16$-step valuation sum $S_{16}$) satisfy $\delta^* = 2, t_{\max} = 3, |E| \le 2N - 3$ (`0` errors).
- **Stopping-Time NVG Plateau Confounding (`[C][R]`):** All three `3x+d` stopping-time sequences exhibit significantly **depressed** NVG mean coreness vs i.i.d. shuffles (`3x+1`: `3.419, z = -4.71`; `3x-1`: `3.803, z = -2.36`; `3x+5`: `3.612, z = -3.66`) because local $2$-adic coalescence plateaus block long-range visibility chords equally across all `3x+d` maps. On $S_{16}$, NVG metrics show mixed, non-separating fluctuations (`z(mean_c)` ranges from `-2.44` on `5x+1` to `+3.11` on `3x+5`, `-1.91` on `3x+1`). Thus stopping-time NVG cohesion **fails** to separate `3x+1` from cycle-bearing controls `[R]`.

---

## 4. Instrument 3 — Stratified Real-Cycle Cohesion Atlas (`3x+d` $|d| \le 199$ & `5x+d` $|d| \le 99$)

Exhaustive scanning of primitive positive cycles ($\gcd(x_{\min}, |d|) = 1$) yields:
- **`3x+d` (odd $|d| \le 199$, $x \le 10^5$):** `261` total primitive cycles, of which **`212`** have $L \ge 5$: **`92` Stratum A** ($x_{\min} < |d|$: `92` with $d > 0$ and **`0` with $d < 0$**) and **`120` Stratum B** ($x_{\min} \ge |d|$: `41` with $d > 0$, `79` with $d < 0$).
- **`5x+d` (odd $|d| \le 99$, $x \le 5 \times 10^4$):** `117` total primitive cycles, **`78`** with $L \ge 5$.

For every cycle parity vector $\mathbf{v} = (v_0, \dots, v_{L-1})$ ($S = \sum v_t$), we construct the zero-mean periodic altitude profile $H_t = \sum_{j=0}^{t-1}(L v_j - S)$ and build both $G_{\mathrm{HVG}}(\mathbf{v})$ and the arc-span-weighted **Cyclic Natural Visibility Graph** $G_{\mathrm{NVG}}(\mathbf{v})$ ($w(i, j) = \min(|i-j|, L - |i-j|)$) using exact `__int128` cross-multiplication.

### 4.1 Exact Certifications Across All `290` Real Cycles (`[C]`)
- **Theorem 5 (`[P5]` — Cyclic HVG Outerplanar Collapse):** `290/290` cycles (`0` errors) satisfy $\delta^*(G_{\mathrm{HVG}}) \equiv 2$, $3$-core $\equiv \emptyset$, $4$-truss $\equiv \emptyset$, $|E| \le 2L - 3$; all `170/170` (`100%`) distinct-altitude cycles are exact maximal outerplanar triangulations ($|E| = 2L - 3$, $\#\text{tri} = L - 2$, $t_{\max} = 3$).
- **Bit-Exact Cyclic Rotation Invariance:** Across **all $L$ cyclic shifts** of all `290/290` cycles, **`int_err = 0`** across all `9` integer invariants and **`max_float_err = 0.000e+00`** across all `8` normalized invariants (`deg*`, `mean_c/L`, `max_gl`, `t_max`, `H_core`, `tau4 = |E(T_4)|/|E|`, `s_max/L`, and deterministic $r = 3$ contiguous $3$-arc bootstrap percolation fraction `rho_boot3`).

### 4.2 Representative High-Altitude Real Cycles (`G_NVG`) `[C]`

| Family | $x_{\min}$ | $L$ | $S$ | $|E|$ | $\delta^*$ | $\bar{c}/L$ | $L_{\mathrm{onion}}^{\max}$ | $t_{\max}$ | $H_{\mathrm{core}}$ | $\tau_4$ | $s_{\max}/L$ | $\rho_{\mathrm{boot}, 3}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` | 17 | 7 | 11 | 12 | 3 | 0.367 | 3 | 4 | 0.6829 | 0.5000 | 0.71 | 0.5102 |
| `3x+5` | 187 | 17 | 27 | 55 | 6 | 0.266 | 7 | 7 | 1.1151 | 0.8182 | 1.76 | 0.4740 |
| `3x+29` | 3811 | 41 | 65 | 188 | 8 | 0.136 | 16 | 8 | 1.6380 | 0.9043 | 2.39 | 0.5265 |
| `3x+29` | 7055 | 41 | 65 | 159 | 7 | 0.115 | 17 | 6 | 1.4763 | 0.9119 | 1.66 | 0.5568 |
| `3x-181` | 3605 | 43 | 68 | 199 | 9 | 0.134 | 13 | 9 | 1.9813 | 0.9196 | 2.28 | 0.5587 |
| `3x-113` | 769 | 44 | 69 | 143 | 7 | 0.099 | 13 | 7 | 1.6936 | 0.8322 | 1.20 | 0.2133 |
| `3x+125` | 899 | 74 | 118 | 257 | 7 | 0.056 | 20 | 8 | 1.7181 | 0.8599 | 1.00 | 0.4600 |
| `5x-41` | 39 | 21 | 47 | 67 | 5 | 0.195 | 6 | 6 | 0.9773 | 0.8507 | 1.10 | 0.4762 |
| `5x-89` | 497 | 32 | 74 | 121 | 6 | 0.146 | 11 | 7 | 1.2100 | 0.9174 | 1.75 | 0.4668 |
| `5x-81` | 1079 | 47 | 109 | 211 | 9 | 0.119 | 19 | 8 | 1.8614 | 0.9242 | 2.32 | 0.3608 |

### 4.3 Stratified Mean Z-Scores vs `48` $\mathcal{P}(\mathbf{v})$ Permutations / `48` $\mathcal{G}(L, S)$ Uniform $\mathrm{Geom}(1/2)$ Bridges `[C]`

| Stratum ($L \ge 5$) | $N$ | $\delta^*$ ($\mathcal{P}/\mathcal{G}$) | $\bar{c}/L$ ($\mathcal{P}/\mathcal{G}$) | $L_{\mathrm{onion}}^{\max}$ ($\mathcal{P}/\mathcal{G}$) | $t_{\max}$ ($\mathcal{P}/\mathcal{G}$) | $H_{\mathrm{core}}$ ($\mathcal{P}/\mathcal{G}$) | $\tau_4$ ($\mathcal{P}/\mathcal{G}$) | $s_{\max}/L$ ($\mathcal{P}/\mathcal{G}$) | $\rho_{\mathrm{boot},3}$ ($\mathcal{P}/\mathcal{G}$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| ALL `3x+d` ($L \ge 5$) | 212 | $+0.08 / +0.09$ | $+0.07 / +0.08$ | $+0.04 / +0.03$ | $+0.08 / +0.07$ | $+0.17 / +0.16$ | $+0.11 / +0.10$ | $+0.08 / +0.08$ | $+0.08 / +0.08$ |
| Stratum A ($d > 0$) | 92 | $+0.14 / +0.18$ | $+0.16 / +0.18$ | $+0.10 / +0.05$ | $+0.12 / +0.14$ | $+0.14 / +0.17$ | $+0.24 / +0.22$ | $+0.17 / +0.19$ | $+0.24 / +0.19$ |
| **Stratum B (all)** | **120** | **$+0.02 / +0.01$** | **$-0.00 / +0.00$** | **$-0.03 / +0.02$** | **$+0.05 / +0.02$** | **$+0.20 / +0.15$** | **$+0.00 / -0.00$** | **$+0.01 / -0.00$** | **$-0.03 / -0.01$** |
| **Stratum B ($d > 0$)** | **41** | **$-0.09 / -0.19$** | **$-0.10 / -0.18$** | **$+0.16 / +0.20$** | **$-0.20 / -0.33$** | **$+0.18 / +0.04$** | **$-0.08 / -0.09$** | **$-0.11 / -0.20$** | **$-0.13 / -0.08$** |
| **Stratum B ($d < 0$)** | **79** | **$+0.08 / +0.12$** | **$+0.05 / +0.10$** | **$-0.11 / -0.06$** | **$+0.19 / +0.20$** | **$+0.20 / +0.20$** | **$+0.04 / +0.04$** | **$+0.08 / +0.10$** | **$+0.02 / +0.03$** |
| `5x+d` ($L \ge 5$) | 78 | $+0.09 / +0.12$ | $+0.09 / +0.10$ | $+0.11 / +0.16$ | $+0.15 / +0.17$ | $+0.08 / +0.07$ | $+0.04 / +0.07$ | $+0.09 / +0.10$ | $+0.04 / +0.07$ |

**Complete Stratum B Null (`[R]`):** On Stratum B ($N = 120$, $\mathrm{SE} \approx 0.091$), `7` of `8` cohesion invariants have mean z-scores in $[-0.03, +0.05]$ vs $\mathcal{P}(\mathbf{v})$ and $[-0.01, +0.02]$ vs $\mathcal{G}(L, S)$ (raw means: $\delta^* = 3.983$, $\bar{c}/L = 0.290$, $L_{\mathrm{onion}}^{\max} = 5.650$, $t_{\max} = 4.683$, $H_{\mathrm{core}} = 0.742$, $\tau_4 = 0.623$, $s_{\max}/L = 1.024$, $\rho_{\mathrm{boot}, 3} = 0.537$), with Gaussian $|z| > 2$ tail rates `1.7%–7.4%` vs $\mathcal{P}$ and `2.5%–7.3%` vs $\mathcal{G}$ (expected `4.55%`). The mild `+0.14` to `+0.24` bias in Stratum A vanishes identically once $x_{\min} \ge |d|$.

---

## 5. Verdict & Elimination Filter Entry (`Test 434`)

* **Continent `C407` (`Test 434`): FAST-KILLED / NEGATIVE BARRIER PROVED (`[P]`, `[C]`, `[R]`).**
* **Refuted Hypotheses (`[R]`):**
  1. Functional-graph $k$-cores, onion depths, $D$-cores, and $k$-trusses cannot uncover higher-order Collatz cohesion: they collapse identically to cycle detection ($\delta^* \le 2$, $D(1,1) = \mathrm{Per}(f)$, $D(\ge 2, \cdot) = \emptyset$, Theorem 1).
  2. $2$-adic Syracuse reachability cohesion ($H_k^{(q,d)}$) and non-Abelian prime Schreier cohesion ($\mathcal{S}_p^{(q,d)}(V_{\max})$, $p \nmid d$) are structurally blind to $d$ (and in $2$-adic $H_k$, blind to $q$ as well!) by exact Lagarias–Bernstein and $\psi_d(x) = dx$ isomorphisms (Theorems 2–3).
  3. Global $h$-step reachability degeneracy $\delta^*(G_{\mathrm{orb}}(N, h))$ separates `3x+1` from `3x-1`/`3x+5` solely as a post-hoc cycle-detection Rosetta equivalence (`max(h, min(L_max - 1, 2h))`), while bulk coreness and $r$-bootstrap percolation track only convergence drift and basin multiplicity (Theorem 4).
  4. Linear and cyclic HVGs collapse universally to outerplanar $\delta^* \le 2, t_{\max} \le 3$ (Theorem 5); stopping-time NVG coreness depression is a local $2$-adic plateau artifact shared by `3x+1, 3x-1, 3x+5`; and real Stratum B cycle NVGs (`120` `3x+d` + `78` `5x+d`) are indistinguishable from matched random cyclic bridges across all `8` cohesion invariants.
* **0 LOC Lean** warranted. Close Continent `C407` and archive Theorems 1–5 as permanent negative-barrier results.

## 6. Reproducibility

All computations are implemented in self-contained C11 (`cohesion.h`, `exp1_modular_2adic.c`, `exp2_global_orbits.c`, `exp3_cycle_atlas.c`), compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` (`0` warnings), and orchestrated by `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary. Deterministic replay completes with exit code `0` in **4.97 s** with `0` self-test mismatches, `0` theorem discrepancies across Theorems 1–5, and `0`-integer / `0.000e+00`-float rotation error across all `290` real cycles.

---

# Wave 185B-B — Continent C408 (Test 435): First-Order Convex Optimization Geometry — Frank–Wolfe, Away-Step / Pairwise FW & ADMM / Douglas–Rachford Operator Splitting on Collatz Polytopes & Cycle Systems

> **Epistemic Status:** Closed as a **Clean Negative Barrier (`[P][C][R]`)** under `docs/METHODOLOGY.md` (`0` LOC Lean). All four standalone ISO C11 programs compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` (`0` warnings) and passed independent replay verification (`EXIT 0` in **`10.853 s`** total under `ulimit -v 240000` and `timeout 12s` per binary: `0.017 s`, `0.149 s`, `0.537 s`, `8.430 s`).

**Scope:** Attack the Collatz conjecture (`3x+1`, odd-accelerated Syracuse map $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$, generalized families `3x-1`, `3x+5`, `5x+1`, `7x+1`, odd-prime modular quotient kernels $P_p^{(q,d)}$ for $p \in [5, 101]$, and the exhaustive stratified primitive real-cycle atlas across `3x+d` for odd $|d| \le 199, L \ge 5$ plus `5x+d` for odd $|d| \le 99, L \ge 2$) via four orthogonal instruments in projection-free and operator-splitting convex optimization:
1. Exact **ADMM / Peaceman–Rachford / Douglas–Rachford** operator splitting, even/odd subspace **Friedrichs angle $\theta_F(\mathbf{v})$**, and **minimal-displacement infeasibility certificates $v_{\mathrm{inf}}$** on Collatz cycle systems $M(\mathbf{v})\mathbf{y} = d\mathbf{1}$.
2. Exact **Vanilla Frank–Wolfe (FW), Away-Step FW (AFW), and Pairwise FW (PFW)** on the $2$-adic stationary-measure simplex $\Delta_N$ ($N = 2^{k-1}, k = 3..7$) and on the **Birkhoff polytope $\mathcal{B}_N$** ($k = 3..6$) with an exact $O(N^3)$ Hungarian linear minimization oracle (LMO) and exact Birkhoff–König decomposition.
3. Exact **ADMM, Graph-Diagonal Douglas–Rachford Friedrichs Angles, Birkhoff–von Neumann Sparsity, and Away-Step FW** on odd-prime modular quotient kernels $P_p^{(q,d)}$ ($p \in [5, 101]$).
4. A **stratified, strictly rotation-invariant real-cycle optimization-geometry atlas** (`212` primitive `3x+d` cycles with $L \ge 5$, plus `77` primitive `5x+d` cycles with $L \ge 5$) tested against exact uniform $\mathrm{Geom}(1/2)$ cyclic bridges $\mathcal{G}(L, S)$ and multiset permutations $\mathcal{P}(\mathbf{v})$ (`500` draws each).

**Epistemic Tags:** `[P]` proved theorem, `[C]` exact/certified C11 computation, `[R]` refuted hypothesis, `[H]` heuristic. **Lean LOC:** `0`.

---

## Executive Summary & Structural Verdict

First-order convex optimization geometry yields **eight exact structural theorems `[P]`**—including an exact trigonometric unification linking the even/odd subspace Friedrichs angle $\theta_F(\mathbf{v})$, row-equilibrated condition number $\kappa(\widehat{M})$, Douglas–Rachford/MAP contraction rates, and Giselsson–Boyd optimal Peaceman–Rachford splitting; an exact $2$-adic Wolfe curvature law $C_f(f_k, \Delta_N) = 17/4$ ($k \ge 4$) attained uniquely by the $2$-adic $(1,2)$-cycle $\{-5, -7\}$; exact Birkhoff–von Neumann cardinalities $R_{\mathrm{BvN}}(P_k) = 2^{k-1}$ and $R_{\mathrm{BvN}}(P_p) = \mathrm{ord}_p(2)$; an exact odd-prime Wolfe curvature formula converging to $16/3$; and universal strict interiority of $\arg\min_{y \in \Delta_L} \frac{1}{2}\|M(\mathbf{v})y\|_2^2$—**yet produces ZERO global obstruction to nontrivial `3x+1` cycles or divergent orbits.** Four independent structural barriers close the continent decisively:

1. **Real-Relaxation Sign-Duality & Integrality-Blindness Barrier `[P]`:** By an exact M-matrix / anti-M-matrix dichotomy on $M(\mathbf{v})^{-1}$, Douglas–Rachford feasibility on $A(\mathbf{v}, d) \cap \mathbb{R}_{\ge 0}^L$ obeys exact sign-duality between $(q, +d)$ and $(q, -d)$, with $v_{\mathrm{inf}} = \mathbf{0}$ whenever $(2^S - q^L) d > 0$. Every supercritical `3x+1` word with $\min_t C(\mathrm{rot}_t(\mathbf{v})) \ge 2^S - 3^L$ is strictly feasible in $\mathbb{R}_{\ge 1}^L$, leaving convex operator splitting 100% blind to the integrality condition $|2^S - q^L| \mid d C(\mathbf{v})$.
2. **Exact $2$-Adic Permutation-Conjugacy Barrier on $\Delta_N$ and $\mathcal{B}_N$ `[P]`:** The Lagarias–Bernstein $2$-adic valuation bijection conjugates $P_k^{(3,1)}$ to $P_k^{(q,d)}$ by an exact orthogonal permutation (`0.00e+00` error across all 5 families, $k = 3..7$), leaving the probability simplex $\Delta_N$, the Birkhoff polytope $\mathcal{B}_N$, the uniform centroid $p^*$, pyramidal width $\mathrm{PWidth}(\Delta_N) = 2/\sqrt{N}$, exact Wolfe curvature $C_f = 17/4$, BvN sparsity $R_{\mathrm{BvN}} = 2^{k-1}$, and the entire Hessian spectrum identically invariant across `3x+1`, `3x-1`, `3x+5`, `5x+1`, and `7x+1`.
3. **Exact Odd-Prime Scaling-Conjugacy Barrier `[P]`:** Whenever $p \nmid q d_1 d_2$, $x \mapsto (d_2 d_1^{-1})x \bmod p$ conjugates $P_p^{(q, d_1)}$ to $P_p^{(q, d_2)}$ (`0.00e+00` error for `3x+1`, `3x-1`, `3x+5` across all primes $p \in [7, 101]$). While changing $q$ acts only by left-permutation equivalence and genuinely separates `3x+1` from `5x+1` and `7x+1`, every odd-prime ADMM, Douglas–Rachford Friedrichs angle, Wolfe curvature, and AFW invariant is strictly blind to $d$ and cannot separate cycle-free `3x+1` from cycle-bearing `3x-1` or `3x+5`.
4. **Empirical Real-Cycle Null Collapse in `3x+1`-Like Stratum B `[C][R]`:** Across all 120 Stratum B (`x_min >= |d|`) primitive `3x+d` cycles (`41` with $d > 0$, `79` with $d < 0$) and all 77 `5x+d` cycles ($L \ge 5$), every rotation-invariant, arrangement-sensitive optimization invariant ($\ln\kappa(M)$, $\cos\theta_F$, $\ln(2\phi^*)$, boundary AFW optimum $\Psi^*$, and boundary active-set sparsity $s^*/L$) collapses onto matched random cyclic bridges $\mathcal{G}(L, S)$ and multiset permutations $\mathcal{P}(\mathbf{v})$ (Stratum B `max |Z_Stouffer| = 1.28`; `5x+d` `max |Z_Stouffer| = 1.70`).

---

## 1. Instrument 1 — Exact ADMM, Douglas–Rachford Splitting & Friedrichs Angle Geometry on Collatz Cycle Systems

For a parity vector $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 2$, $S = \sum_{t=0}^{L-1} v_t$, odd $q \ge 3$, $d \neq 0$, $D = 2^S - q^L \neq 0$), the odd-accelerated Syracuse cycle equations $2^{v_t} y_t - q y_{(t-1)\bmod L} = d$ (where $y_t = x_{(t+1)\bmod L}$) form the cyclic bidiagonal linear system
$$M(\mathbf{v})\mathbf{y} = d\mathbf{1}, \qquad M(\mathbf{v}) = D_{\mathbf{v}} - q S_{\mathrm{cyc}}, \qquad D_{\mathbf{v}} = \operatorname{diag}(2^{v_0}, \dots, 2^{v_{L-1}}),$$
with unique real solution $y_t^* = d\,C(\mathrm{rot}_{t+1}(\mathbf{v})) / (2^S - q^L)$, where $C(\mathbf{v}) = \sum_{k=0}^{L-1} q^{L-1-k} 2^{\sum_{j=0}^{k-1} v_j} > 0$.

### Exact Structural Theorems `[P]`

- **Theorem P1 (M-Matrix / Anti-M-Matrix Sign Dichotomy & Exact Douglas–Rachford Infeasibility Certificate) `[P]`:**
  1. For every $\mathbf{v} \in \mathbb{Z}_{\ge 1}^L$ with $2^S \neq q^L$, every entry of $M(\mathbf{v})^{-1}$ has uniform strict sign:
     $$\operatorname{sgn}\!\bigl((M(\mathbf{v})^{-1})_{ij}\bigr) = \operatorname{sgn}(2^S - q^L) \qquad \forall\, i, j \in \{0, \dots, L-1\}.$$
     *Proof:* When $2^S > q^L$, $M(\mathbf{v}) = D_{\mathbf{v}}(I - B)$ with $B = q D_{\mathbf{v}}^{-1} S_{\mathrm{cyc}} \ge 0$ and $\rho(B) = (q^L / 2^S)^{1/L} < 1$, so the Neumann series $M(\mathbf{v})^{-1} = \sum_{m \ge 0} B^m D_{\mathbf{v}}^{-1}$ is entrywise strictly positive (every entry is hit by $m \le L-1$). When $2^S < q^L$, $M(\mathbf{v}) = -q S_{\mathrm{cyc}}(I - \widetilde{B})$ with $\widetilde{B} = q^{-1} S_{\mathrm{cyc}}^{-1} D_{\mathbf{v}} \ge 0$ and $\rho(\widetilde{B}) = (2^S / q^L)^{1/L} < 1$, so $M(\mathbf{v})^{-1} = -\sum_{m \ge 0} \widetilde{B}^m q^{-1} S_{\mathrm{cyc}}^{-1}$ is entrywise strictly negative. $\square$
  2. Consider real-relaxation cycle feasibility $A(\mathbf{v}, d) \cap \mathcal{K}$ where $A(\mathbf{v}, d) = \{\mathbf{y}^*\}$ and $\mathcal{K} = \mathbb{R}_{\ge \ell}^L$ ($\ell \in \{0, 1\}$), iterated by Douglas–Rachford splitting $T_{\mathrm{DR}} = \frac{1}{2}(I + R_{\mathcal{K}} R_A)$:
     $$T_{\mathrm{DR}}(\mathbf{z}) = \mathbf{z} - \mathbf{y}^* + \max(2\mathbf{y}^* - \mathbf{z},\; \ell\mathbf{1}).$$
     For $\ell = 0$, $(2^S - q^L) d > 0 \iff \mathbf{y}^* > \mathbf{0}$ (feasible: $T_{\mathrm{DR}}$ converges in exact finite time to $\mathbf{y}^*$ and $v_{\mathrm{inf}} = \mathbf{0}$), whereas $(2^S - q^L) d < 0 \iff \mathbf{y}^* < \mathbf{0}$ (infeasible: $T_{\mathrm{DR}}$ diverges linearly with exact constant step $\mathbf{z}^{k+1} - \mathbf{z}^k = -\mathbf{y}^* > \mathbf{0}$ and exact minimal-displacement norm $\|v_{\mathrm{inf}}(\mathbf{v}, d)\|_2 = \|P_{\mathcal{K}}(\mathbf{y}^*) - \mathbf{y}^*\|_2 = \|\mathbf{y}^*\|_2$). For $\ell = 1$, $v_{\mathrm{inf}}^{(1)} = (\mathbf{1} - \mathbf{y}^*)_+$, vanishing iff $\min_t y_t^* \ge 1$. Flipping $d \mapsto -d$ yields exact sign-duality between $(q, +d)$ and $(q, -d)$, while every supercritical `3x+1` word with $\min_t C(\mathrm{rot}_t(\mathbf{v})) \ge 2^S - 3^L$ (e.g. non-integer $\mathbf{v} = (1, 2, 2, 2)$ with $y^* \in [2.1489, 3.7234]$) is strictly feasible in $\mathbb{R}_{\ge 1}^L$. This **refutes `R1` `[R]`**.

- **Theorem P2 (Even/Odd Subspace Friedrichs-Angle Determinant-Sine Law & Trigonometric Unification Chain) `[P]`:**
  Let $L = 2m$ be even, and split $M(\mathbf{v})\mathbf{y} = d\mathbf{1}$ into the $m$ decoupled even-index equations $A_{\mathrm{even}}$ ($2^{v_{2j}} y_{2j} - q y_{2j-1} = d$) and $m$ decoupled odd-index equations $A_{\mathrm{odd}}$ ($2^{v_{2j+1}} y_{2j+1} - q y_{2j} = d$). Each half-system has an exact $O(L)$ block-diagonal $2 \times 2$ orthogonal projection. Let $\widehat{M}(\mathbf{v}) = \operatorname{diag}(1/\sqrt{q^2 + 4^{v_t}}) M(\mathbf{v})$ be the row-equilibrated cycle matrix, with even/odd row blocks $R_{\mathrm{even}}, R_{\mathrm{odd}} \in \mathbb{R}^{m \times L}$ ($R_{\mathrm{even}} R_{\mathrm{even}}^T = R_{\mathrm{odd}} R_{\mathrm{odd}}^T = I_m$) and overlap matrix $H = R_{\mathrm{even}} R_{\mathrm{odd}}^T$. Then:
  1. The singular values of $H$ are the cosines $\cos\theta_1 \ge \dots \ge \cos\theta_m$ of the principal angles between $U_{\mathrm{even}}$ and $U_{\mathrm{odd}}$ ($\theta_F = \theta_1$ is the Friedrichs angle), and Schur complement of $\widehat{M}\widehat{M}^T = \begin{pmatrix} I_m & H \\ H^T & I_m \end{pmatrix}$ yields the **exact determinant-sine product identity**:
     $$\prod_{k=1}^{m} \sin\theta_k(\mathbf{v}) = |\det \widehat{M}(\mathbf{v})| = \frac{|2^S - q^L|}{\prod_{t=0}^{L-1}\sqrt{q^2 + 4^{v_t}}}.$$
  2. The singular values of $\widehat{M}(\mathbf{v})$ are exactly $\sqrt{1 \pm \cos\theta_k}$ ($1 \le k \le m$), unifying five operator-splitting quantities into one exact trigonometric chain:
     $$\kappa(\widehat{M}) = \cot\!\left(\frac{\theta_F}{2}\right), \quad \rho(T_{\mathrm{DR}}^{\mathrm{sub}}) = \cos\theta_F, \quad \rho(P_{A_{\mathrm{odd}}} P_{A_{\mathrm{even}}}) = \cos^2\theta_F, \quad \rho^*(\widehat{M}) = \sin\theta_F, \quad \rho_{\mathrm{PR}}^*(\widehat{M}) = \frac{\kappa(\widehat{M}) - 1}{\kappa(\widehat{M}) + 1} = \frac{1 - \sin\theta_F}{\cos\theta_F} = \tan\!\left(\frac{\pi}{4} - \frac{\theta_F}{2}\right).$$
  3. For **any** $L \ge 2$ (even or odd), the Giselsson–Boyd reflected resolvent $R_{\partial f / \rho} = (\rho I - M^T M)(\rho I + M^T M)^{-1}$ of $f(\mathbf{x}) = \frac{1}{2}\|M(\mathbf{v})\mathbf{x} - d\mathbf{1}\|_2^2$ achieves minimum operator norm at exact optimal ADMM/Peaceman–Rachford penalty $\rho^*(M) = \sigma_{\min}(M)\sigma_{\max}(M)$, with exact contraction factor $\rho_{\mathrm{PR}}^*(M) = \frac{\kappa(M) - 1}{\kappa(M) + 1}$. Every invariant in (1)–(3) is 100% invariant under cyclic shifts of $\mathbf{v}$ (shifting by $1$ swaps $H \leftrightarrow H^T$) and strictly sensitive to cyclic arrangement. $\square$

### Exact C11 Verification (`inst1_admm_dr_cycle`, `0.017 s`) `[C]`

| Case | $(q, d)$ | $(L, S)$ | $\kappa(M)$ | $\rho_{\mathrm{PR}}^*(M)$ | $\kappa(\widehat{M})$ | $\cos\theta_F$ | Emp. DR | Emp. MAP | $\mathbb{R}_{\ge 0}^L$ | $\|v_{\mathrm{inf}}\|_2$ | $\mathbb{R}_{\ge 1}^L$ |
|---|---|---|---:|---:|---:|---:|---:|---:|---|---:|---|
| `3x+1` fixed `(2,2)` | $(3, 1)$ | $(2, 4)$ | 7.0000 | 0.750000 | 7.0000 | 0.960000 | 0.960000 | 0.921600 | FEAS | 0.0000 | FEAS |
| `3x-1` cycle $x=5$ | $(3, -1)$ | $(2, 3)$ | 37.9737 | 0.948683 | 36.0278 | 0.998460 | 0.998460 | 0.996923 | FEAS | 0.0000 | FEAS |
| `3x+1` flip of $x=5$ | $(3, 1)$ | $(2, 3)$ | 37.9737 | 0.948683 | 36.0278 | 0.998460 | 0.998460 | 0.996923 | INFEAS | 8.6023 | INFEAS |
| `3x+1` non-int `(1,2,2,2)` | $(3, 1)$ | $(4, 7)$ | 20.0333 | 0.904912 | 18.8764 | 0.994403 | 0.994403 | 0.988837 | FEAS | 0.0000 | FEAS |
| `3x+1` clumped `(1,1,1,3,3,3)` | $(3, 1)$ | $(6, 12)$ | 24.6296 | 0.921965 | 14.6323 | 0.990702 | 0.990702 | 0.981491 | FEAS | 0.0000 | INFEAS |
| `3x+1` altern. `(1,3,1,3,1,3)` | $(3, 1)$ | $(6, 12)$ | 12.2038 | 0.848528 | 8.6865 | 0.973841 | 0.973841 | 0.948367 | FEAS | 0.0000 | INFEAS |
| `3x-1` cycle $x=17$ | $(3, -1)$ | $(7, 11)$ | 985.5427 | 0.997973 | 355.0745 | 0.999984 | — | — | FEAS | 0.0000 | FEAS |
| `3x+1` flip of $x=17$ | $(3, 1)$ | $(7, 11)$ | 985.5427 | 0.997973 | 355.0745 | 0.999984 | — | — | INFEAS | 137.8078 | INFEAS |
| `3x+11` cycle $x=13$ | $(3, 11)$ | $(8, 14)$ | 42.7604 | 0.954297 | 26.2367 | 0.997099 | 0.997099 | 0.994206 | FEAS | 0.0000 | FEAS |
| `3x+5` cycle $x=187$ | $(3, 5)$ | $(17, 27)$ | 12929.406 | 0.999845 | 2402.994 | 1.000000 | — | — | FEAS | 0.0000 | FEAS |
| `3x-5` flip of $x=187$ | $(3, -5)$ | $(17, 27)$ | 12929.406 | 0.999845 | 2402.994 | 1.000000 | — | — | INFEAS | 6048.880 | INFEAS |
| `5x+1` cycle $x=13$ | $(5, 1)$ | $(3, 7)$ | 2068.892 | 0.999034 | 625.8421 | 0.999995 | — | — | FEAS | 0.0000 | FEAS |
| `7x+1` `(3,3,3,3)` | $(7, 1)$ | $(4, 12)$ | 15.0000 | 0.875000 | 15.0000 | 0.991150 | 0.991150 | 0.982379 | FEAS | 0.0000 | FEAS |

**Self-test accuracy (`17` test cases):** `0` M-matrix sign violations; `max_qr_err = 2.75e-12`; `max_vinf_err = 7.51e-14`; `max_detsine_err = 9.82e-15`; `max_trig_err = 4.65e-15`; `max_pr_err = 2.22e-16`; empirical Subspace DR vs $\cos\theta_F$: **`3.33e-16`**; empirical MAP vs $\cos^2\theta_F$: **`3.33e-16`**. Note the strong cyclic-arrangement sensitivity: clumped `(1,1,1,3,3,3)` vs alternating `(1,3,1,3,1,3)` have identical $(L, S) = (6, 12)$ and identical multiset, yet $\kappa(M)$ doubles (`24.63` vs `12.20`) and the Friedrichs spectral gap $1 - \cos\theta_F$ shrinks by `2.81x` (`0.00930` vs `0.02616`).

---

## 2. Instrument 2 — Exact Frank–Wolfe, AFW & PFW on $2$-Adic Simplex $\Delta_N$ & Birkhoff Polytope $\mathcal{B}_N$

On $\mathcal{O}_k = (\mathbb{Z}/2^k\mathbb{Z})^\times$ ($N = 2^{k-1}$), the $2$-adic Syracuse Markov kernel $P_k^{(q,d)}$ is doubly stochastic ($P_k^{(q,d)} \in \mathcal{B}_N$) and nilpotent modulo its stationary rank-$1$ projection: $(P_k^{(q,d)})^{k-1} = \frac{1}{N}\mathbf{1}\mathbf{1}^T$.

### Exact Structural Theorems `[P]`

- **Theorem P3 (Complete $(q, d)$-Invariance of $2$-Adic Simplex FW/AFW/PFW Geometry & Exact Wolfe Curvature $C_f = 17/4$) `[P]`:**
  1. For every $k \ge 3$ and all odd $(q, d)$, the Lagarias–Bernstein $2$-adic parity bijection $\Phi_{q,d}: \mathcal{O}_k \to \{0,1\}^{k-1}$ yields an exact orthogonal permutation conjugacy $\Pi P_k^{(3,1)} \Pi^T = P_k^{(q,d)}$. Because $\Pi$ is an orthogonal automorphism of $\Delta_N$ fixing $p^* = \frac{1}{N}\mathbf{1} \in \mathrm{int}(\Delta_N)$, the Hessian spectrum of $f_k^{(q,d)}(p) = \frac{1}{2}\|(I - (P_k^{(q,d)})^T)p\|_2^2$, strong convexity $\mu_k$ on $\mathbf{1}^\perp$, smoothness $L_k$, exact Wolfe curvature $C_f$, interior distance $\delta(\Delta_N) = 1/\sqrt{N(N-1)}$, and Lacoste-Julien–Jaggi pyramidal width $\mathrm{PWidth}(\Delta_N) = 2/\sqrt{N}$ are **identically invariant across all odd $(q, d)$**. This **refutes `R2` `[R]`**.
  2. For every odd $(q, d)$ and $k \ge 3$, the exact Wolfe curvature constant $C_f(f_k^{(q,d)}, \Delta_N) = \max_{i \neq j} \|(I - P_k^T)(e_i - e_j)\|_2^2$ has the exact closed form
     $$C_f\bigl(f_k^{(q,d)}, \Delta_N\bigr) = \begin{cases} \dfrac{13}{4} = 3.25 & (k = 3), \\[6pt] \dfrac{17}{4} = 4.25 & (\forall\, k \ge 4). \end{cases}$$
     *Proof:* By conjugacy it suffices to prove this for `3x+1`. Let $r_i$ denote row $i$ of $P_k^{(3,1)}$ and $p_i = \|r_i\|_2^2 = 2^{-\min(v_i, k-1)}$. Then $\|(e_i - r_i) - (e_j - r_j)\|_2^2 = 2 + p_i + p_j - 2\langle r_i, r_j\rangle - 2r_i(i) - 2r_j(j) + 2r_i(j) + 2r_j(i) \le 2 + 3p_i + 3p_j$. If $v_i = v_j = 1$ and $r_i(j) = r_j(i) = 1/2$, then $3i+1 \equiv 2j$ and $3j+1 \equiv 2i \pmod{2^{k-1}}$, subtracting gives $5(i-j) \equiv 0 \pmod{2^{k-1}}$, so $j \equiv i \pmod{2^{k-1}}$; hence $i \in \mathrm{supp}(r_i)$ and $j \in \mathrm{supp}(r_j)$, canceling $-2r_i(i) + 2r_i(j) = 0$ and bounding the expression by $3$. Otherwise at least one index has $p \le 1/4$, yielding $2 + 3(1/2) + 3(1/4) = 17/4$. For $k \ge 4$, equality is achieved uniquely (up to lifts) by the exact $2$-adic $(1,2)$-cycle $i \equiv -5 \pmod{2^k}$ ($v_i = 1$, $r_i(j) = 1/2$, $\mathrm{supp}(r_i) \subset \{1 \bmod 8\}$) and $j \equiv -7 \pmod{2^k}$ ($v_j = 2$, $r_j(i) = 1/4$, $\mathrm{supp}(r_j) \subset \{3 \bmod 4\}$)—the exact sign-flip of the `3x-1` positive cycle $\{5, 7\}$! At $k = 3$ ($N = 4$), $v_j = 2$ covers all $4$ residues, introducing $r_j(j) = \langle r_i, r_j\rangle = 1/4$ and subtracting $1$ to give $13/4$. $\square$

- **Theorem P4 (Exact Birkhoff–von Neumann Cardinality $R_{\mathrm{BvN}}(P_k^{(q,d)}) = 2^{k-1}$) `[P]`:**
  For every $k \ge 2$ and all odd $(q, d)$, the minimum number of permutation matrices in $\mathcal{B}_N$ whose convex combination equals $P_k^{(q,d)}$ is identically
  $$R_{\mathrm{BvN}}\bigl(P_k^{(q,d)}\bigr) = N = 2^{k-1}.$$
  *Proof:* The unique odd residue $x_* \in \mathcal{O}_k$ with $v_2(qx_* + d) \ge k$ has full row support $(P_k)_{x_*, j} = 1/N$ for all $N$ columns, so any convex combination of permutation matrices requires at least $N$ distinct permutations. Conversely, $N P_k^{(q,d)}$ is an $N$-regular nonnegative integer matrix; by König's bipartite edge-coloring theorem (Birkhoff–König), $N P_k^{(q,d)} = \sum_{r=1}^N \Pi_r$ decomposes into $N$ exact permutation matrices with uniform weights $1/N$. Together with permutation invariance of $\mathcal{B}_N$, this **refutes `R3` `[R]`**. $\square$

### Exact C11 Verification (`inst2_fw_2adic_birkhoff`, `0.149 s`) `[C]`

**2(a). Simplex $\Delta_N$ Stationary-Measure Minimization ($p^* = \frac{1}{N}\mathbf{1} \in \mathrm{int}(\Delta_N)$, Guélat–Marcotte Interior Linear Convergence vs AFW/PFW):**

| $k$ | $N$ | $\mu_k$ | $L_k$ | $C_f$ `[P][C]` | $\mathrm{PWidth}(\Delta_N)$ | $\mathrm{dist}(p^*,\partial\Delta_N)$ | Mean FW it | Mean AFW it | Mean PFW it | Mean FW rate | Mean AFW rate | Mean PFW rate | All-5 Spec Diff |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 4 | 0.500000 | 2.000000 | 3.2500 | 1.00000 | 0.288675 | 153.5 | 39.0 | 39.0 | 0.27340 | 1.03591 | 0.80112 | `6.66e-16` |
| 4 | 8 | 0.310518 | 2.572102 | 4.2500 | 0.70711 | 0.133631 | 1058.4 | 159.4 | 100.9 | 0.01929 | 0.12492 | 0.36671 | `1.33e-15` |
| 5 | 16 | 0.214231 | 2.938139 | 4.2500 | 0.50000 | 0.064550 | 2000.0 | 595.6 | 308.4 | 0.01307 | 0.04835 | 0.07425 | `2.66e-15` |
| 6 | 32 | 0.157685 | 3.185191 | 4.2500 | 0.35355 | 0.031750 | 2000.0 | 1777.7 | 900.2 | 0.00722 | 0.01045 | 0.03215 | `3.11e-15` |
| 7 | 64 | 0.121355 | 3.358463 | 4.2500 | 0.25000 | 0.015749 | 2000.0 | 2000.0 | 1984.0 | 0.00552 | 0.01338 | 0.02091 | `9.33e-15` |

Because $\delta(\Delta_N)^2 = \Theta(N^{-2})$ shrinks $N$-times faster than $\mathrm{PWidth}(\Delta_N)^2 = 4/N$, AFW and PFW accelerate over interior Vanilla FW by `6.6x`–`10.5x` at $k = 4$ and maintain strictly superior linear decay rates through $k = 7$.

**2(b). Birkhoff Polytope $\mathcal{B}_N$ Exact Decomposition & Hungarian-LMO FW/AFW/PFW ($\min_{X \in \mathcal{B}_N} \frac{1}{2}\|X - P_k\|_F^2$):**

| $k$ | $N$ | Exact $R_{\mathrm{BvN}}$ | All-5 B–K Err | FW $f(T)$ (`it`, $|S|$) | AFW $f(T)$ (`it`, $|S|$) | PFW $f(T)$ (`it`, $|S|$) |
|---:|---:|---:|---:|---|---|---|
| 3 | 4 | 4 | `0.00e+00` | `1.365e-23` (`49`, `4`) | `1.365e-23` (`49`, `4`) | `3.217e-23` (`54`, `6`) |
| 4 | 8 | 8 | `0.00e+00` | `1.534e-03` (`400`, `18`) | **`4.392e-09`** (`400`, `47`) | **`8.922e-10`** (`400`, `65`) |
| 5 | 16 | 16 | `0.00e+00` | `2.782e-03` (`400`, `352`) | **`1.441e-04`** (`400`, `217`) | **`5.539e-05`** (`400`, `323`) |
| 6 | 32 | 32 | `0.00e+00` | `9.328e-03` (`200`, `201`) | **`5.936e-03`** (`200`, `165`) | **`5.336e-03`** (`200`, `200`) |

**Self-test accuracy:** `max_ds_Pk_err = 0.00e+00`; `max_nilp_err = 0.00e+00`; explicit Lagarias–Bernstein conjugacy `max_conj_err = 0.00e+00`; `max_fam_Cf_diff = 0.00e+00`; `max_bk_err = 0.00e+00`; Hungarian LMO LP primal-dual certificate `max_hung_err = 8.88e-16`; Birkhoff constraint `max_birk_ds_err = 1.33e-15`. At $k = 4$, boundary zig-zagging stalls Vanilla FW at `1.53e-03`, while AFW (`4.39e-09`) and PFW (`8.92e-10`) gain **$3.5\times 10^5\times$ to $1.7\times 10^6\times$**.

---

## 3. Instrument 3 — Odd-Prime Quotient Kernels $P_p^{(q,d)}$: ADMM, Graph-Diagonal Friedrichs Angles, BvN Sparsity & AFW (`p = 5..101`)

For odd prime $p$ and $(q, d)$ with $p \nmid q$, $P_p^{(q,d)}(x, y)$ transitions from $x \in \mathbb{Z}/p\mathbb{Z}$ to $2^{-v}(qx + d) \bmod p$ with probability $2^{-v}$ ($v \ge 1$). Let $r_p = \mathrm{ord}_p(2)$ and $H_p = (I - P_p)(I - P_p^T)$.

### Exact Structural Theorems `[P]`

- **Theorem P5 (Exact Odd-Prime Birkhoff–von Neumann Decomposition & Sparsity) `[P]`:**
  Whenever $p \nmid q$, $P_p^{(q,d)} \in \mathcal{B}_p$ is doubly stochastic and decomposes explicitly as
  $$P_p^{(q,d)} = \sum_{s=1}^{r_p} \frac{2^{r_p - s}}{2^{r_p} - 1}\,\Pi_s^{(q,d)}, \qquad \Pi_s^{(q,d)}(x) := 2^{-s}(qx + d) \bmod p,$$
  where each $\Pi_s^{(q,d)}$ is a bijection of $\mathbb{Z}/p\mathbb{Z}$. Since every row $x \neq -dq^{-1} \bmod p$ has support size $r_p$, the exact minimum Birkhoff–von Neumann cardinality is $R_{\mathrm{BvN}}(P_p^{(q,d)}) = r_p = \mathrm{ord}_p(2)$. $\square$

- **Theorem P6 (Scaling-Conjugacy Barrier, Graph-Diagonal Friedrichs Angle & Exact Wolfe Curvature) `[P]`:**
  1. **Scaling Conjugacy:** For fixed $q$ and any $d_1, d_2$ with $p \nmid d_1 d_2$, $\phi(x) = (d_2 d_1^{-1}) x \bmod p$ satisfies $\Pi_\phi P_p^{(q, d_1)} \Pi_\phi^T = P_p^{(q, d_2)}$. Thus every spectral, ADMM, Douglas–Rachford, Wolfe-curvature, and simplex-AFW invariant is **bit-exact identical across `3x+1`, `3x-1`, and `3x+5` for every prime $p \ge 7$** (breaking only at $p = 5$ where $5 \mid 5$ makes `3x+5` reducible with absorbing pole $0$). By contrast, changing $q$ acts only by left-permutation equivalence ($P_p^{(q_2, d_2)} = \Pi P_p^{(q_1, d_1)}$), preserving $P_p^T P_p$ but altering $P_p + P_p^T$, so $q = 3, 5, 7$ genuinely differ—yet `3x+1`, `3x-1`, `3x+5` remain indistinguishable. This **refutes `R4` `[R]`**.
  2. **Graph-Diagonal Friedrichs Angle:** Casting $P_p^T x = x$ as subspace intersection $U \cap V$ in $\mathbb{R}^{2p}$ with $U = \mathrm{graph}(P_p^T) = \{(u, P_p^T u)\}$ and $V = \Delta = \{(x, x)\}$, doubly-stochasticity gives $\mathrm{Fix}(T_{\mathrm{DR}}) = (U \cap V) \oplus (U^\perp \cap V^\perp) = \mathrm{span}\{(\mathbf{1}, \mathbf{1}), (\mathbf{1}, -\mathbf{1})\}$. Using $(I + P_p)(I + P_p^T) + (I - P_p)(I - P_p^T) = 2(I + P_p P_p^T)$, the exact principal-angle sines satisfy $\sin^2\theta_k = \frac{1}{2}\lambda_k\!\bigl((I + P_p P_p^T)^{-1/2} H_p (I + P_p P_p^T)^{-1/2}\bigr)$, giving the exact Douglas–Rachford linear contraction rate
     $$\rho\bigl(T_{\mathrm{DR}}\big|_{\mathrm{Fix}^\perp}\bigr) = \cos\theta_F(U, V) = \sqrt{1 - \frac{1}{2}\lambda_{\min,\perp}\!\Bigl((I + P_p P_p^T)^{-1/2} H_p (I + P_p P_p^T)^{-1/2}\Bigr)}.$$
  3. **Exact Odd-Prime Wolfe Curvature Law:** For every odd prime $p \nmid q d$, the pair $(x_0, 0)$ with $x_0 = -dq^{-1} \bmod p$ (where row $x_0$ is $e_0$ and $\|r_0\|_2^2 = \frac{2^{r_p}+1}{3(2^{r_p}-1)}$) achieves the exact Wolfe curvature on $\Delta_p$:
     $$C_f\bigl(F_{p,0}^{(q,d)}, \Delta_p\bigr) = 5 + \frac{2^{r_p} + 1}{3(2^{r_p} - 1)} + 2\,(P_p^{(q,d)})_{0, -dq^{-1}} = \frac{16}{3} + \frac{2}{3(2^{r_p} - 1)} + 2\mathbf{1}_{-q^{-1}\in\langle 2\rangle}\frac{2^{r_p - s_q}}{2^{r_p} - 1},$$
     strictly independent of $d$ ($p \nmid d$) and peaking at $58/9 = 6.4444$ when $p \mid (q + 2)$ (e.g. $p = 5$ for $q = 3$). $\square$

### Exact C11 Verification (`inst3_odd_prime_admm_fw`, `0.537 s`, all 24 primes `p = 5..101`) `[C]`

| $p$ | $r_p$ | $\mu_p(\text{3+1})$ | $L_p(\text{3+1})$ | $C_f(\text{3+1})$ | $\rho_{\mathrm{PR}}^*$ | $\cos\theta_F(\text{3+1})$ | $\cos\theta_F(\text{5+1})$ | $\cos\theta_F(\text{7+1})$ | Emp. DR | `3±1,3+5` Diff | BvN Err | AFW it ($\lambda=0.1$) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 4 | 0.18994 | 3.28928 | 6.4444 | 0.61251 | 0.96496 | deg. | 0.85014 | — | `8.88e-16` (`3x±1`) | `0.00e+00` | — |
| 7 | 3 | 0.13868 | 3.30502 | 6.0000 | 0.65997 | 0.97666 | 0.99275 | deg. | 0.97666 | `1.33e-15` | `0.00e+00` | 243 |
| 11 | 10 | 0.24391 | 3.11657 | 5.5842 | 0.56280 | 0.95330 | 0.96443 | 0.98029 | 0.95330 | `3.55e-15` | `0.00e+00` | 278 |
| 13 | 12 | 0.17261 | 3.07227 | 5.3354 | 0.61677 | 0.96857 | 0.98366 | 0.97199 | 0.96857 | `1.33e-15` | `0.00e+00` | 497 |
| 17 | 8 | 0.13500 | 3.05425 | 5.3359 | 0.65256 | 0.97682 | 0.96166 | 0.96945 | 0.97682 | `1.33e-15` | `0.00e+00` | 790 |
| 19 | 18 | 0.11553 | 2.96379 | 5.4583 | 0.67023 | 0.98050 | 0.97677 | 0.97678 | 0.98050 | `6.52e-16` | `0.00e+00` | 1075 |
| 23 | 11 | 0.19644 | 2.88220 | 5.3337 | 0.58596 | 0.96456 | 0.96998 | 0.97490 | 0.96456 | `1.78e-15` | `0.00e+00` | 891 |
| 31 | 5 | 0.12192 | 3.30416 | 5.3548 | 0.67773 | 0.97994 | 0.97281 | 0.97411 | — | `4.44e-16` | `0.00e+00` | 1439 |
| 47 | 23 | 0.14915 | 2.99607 | 5.3333 | 0.63517 | 0.97428 | 0.98279 | 0.97540 | — | `1.33e-15` | `0.00e+00` | — |
| 73 | 9 | 0.09580 | 3.30988 | 5.3346 | 0.70922 | 0.98437 | 0.97968 | 0.97828 | — | `0.00e+00` | `0.00e+00` | — |
| 101 | 100 | 0.13515 | 3.18918 | 5.3333 | 0.65857 | 0.97695 | 0.97868 | 0.98010 | — | `0.00e+00` | `0.00e+00` | — |

**Self-test accuracy (`24` primes):** `max_bvn_err = 0.00e+00`; `max_ds_err = 1.11e-16`; `max_scale_conj_err = 0.00e+00`; `max_d_inv_spec_err = 3.55e-15`; empirical DR vs $\cos\theta_F$: **`1.44e-15`**; closed-form Wolfe curvature `max_cf_formula_err = 8.88e-16`; AFW KKT `max_afw_gap = 9.93e-13`; degenerate control $p=5, \text{3x+5}$ confirmed reducible ($\mu_5 = 4/9$, $\cos\theta_F = 2/\sqrt{5} = 0.89443$).

---

## 4. Instrument 4 — Stratified Real-Cycle First-Order Optimization Atlas (`3x+d` & `5x+d`)

Exhaustive scanning of odd $x \in [1, 10^5]$ recovers **212 primitive `3x+d` cycles ($|d| \le 199$, $\gcd(3, d) = 1$, $L \ge 5$, $\max L = 80$)**—**92** in Stratum A ($x_{\min} < |d|$, all $d > 0$; $n = 0$ for $d < 0$) and **120** in Stratum B ($x_{\min} \ge |d|$: `41` with $d > 0$ and `79` with $d < 0$)—plus **110 primitive `5x+d` cycles ($|d| \le 99$, $\gcd(5, d) = 1$, $L \ge 2$)**, comprising all `3` known `5x+1` cycles ($L \in \{2, 3, 3\}$) and **77** `5x+d` cycles with $L \ge 5$.

### Exact Structural Theorems `[P]`

- **Theorem P7 (Universal Strict Interiority of the Homogeneous Cycle-Matrix Simplex Problem) `[P]`:**
  For every parity vector $\mathbf{v} \in \mathbb{Z}_{\ge 1}^L$ with $2^S \neq q^L$, $(M(\mathbf{v})^T M(\mathbf{v}))^{-1} = M(\mathbf{v})^{-1} M(\mathbf{v})^{-T}$ is entrywise strictly positive by Theorem P1 (independent of $\operatorname{sgn}(2^S - q^L)$). Therefore the unique minimizer of $\phi_{\mathbf{v}}(y) = \frac{1}{2}\|M(\mathbf{v})y\|_2^2$ over $\Delta_L$ lies **strictly in $\mathrm{int}(\Delta_L)$** (full support $|S^*| = L$) with exact closed form
  $$y^*(\mathbf{v}) = \frac{(M^T M)^{-1}\mathbf{1}}{\mathbf{1}^T (M^T M)^{-1}\mathbf{1}} > \mathbf{0}, \qquad \phi_{\mathbf{v}}(y^*) = \frac{1}{2\|M(\mathbf{v})^{-T}\mathbf{1}\|_2^2}.$$
  This **refutes `R5` `[R]`** (`0` interiority violations and `max err = 1.37e-13` across all `212` cycles). To obtain genuine boundary-active simplex geometry where Vanilla FW zig-zags and AFW achieves linear convergence via away-step vertex drops, we pair $\phi_{\mathbf{v}}$ with the rotation-invariant target-shifted problem $\Psi_{\mathbf{v}}(y) = \frac{1}{2}\|\widehat{M}(\mathbf{v})y - \mathbf{1}\|_2^2$ over $\Delta_L$, whose unique minimizer lies strictly on a sparse boundary face ($s^*/L \in [0.28, 0.39]$) and exhibits an **`856,740x`** mean duality-gap speedup of AFW (`4.54e-09`) over Vanilla FW (`3.89e-03`) at $t = 100$ iterations across all `212` cycles. $\square$
- **Theorem P8 (Exact Negative-$d$ Stratum-A Emptiness) `[P]`:** For $d < 0$, any positive odd cycle satisfies $(3x_{\min} + d)/2 \ge x_{\min} \implies x_{\min} \ge |d|$, so Stratum A ($d < 0$) is identically empty (`n = 0`). $\square$

### Exact C11 Stratified Null Comparison (`inst4_cycle_atlas_opt`, `8.430 s`, $M_{\mathrm{null}} = 500$ draws/cycle) `[C]`

All five metrics are verified **rotation-invariant to `< 1e-12`** across cyclic shifts (`max_rot_err = 2.83e-13, 3.33e-16, 9.23e-15, 4.24e-16, 0.00e+00`), certified against dense Jacobi (`max_sturm_jacobi_err = 4.44e-16`) and KKT optimality (`max_afw_gap = 9.85e-13`), and verified **genuinely arrangement-sensitive** (`206, 175, 208, 206, 205` of `212` cycles have strictly positive variance under $\mathcal{P}(\mathbf{v})$):

| Optimization Invariant | Stratum ($n$) | Mean Obs | $\Delta$ vs $\mathcal{G}(L,S)$ | $Z_{\mathrm{Stouf}}(\mathcal{G})$ | $\Delta$ vs $\mathcal{P}(\mathbf{v})$ | $Z_{\mathrm{Stouf}}(\mathcal{P})$ |
|---|---|---:|---:|---:|---:|---:|
| $\ln\kappa(M(\mathbf{v}))$ | A ($92$) / B+$d>0$ ($41$) / B+$d<0$ ($79$) | 5.555 / 6.991 / 6.916 | `+0.266` / `+0.159` / `-0.023` | `+1.91` / `+1.27` / `-0.14` | `+0.058` / `-0.075` / `+0.013` | `+1.26` / `-1.24` / `+0.09` |
| $\cos\theta_F(\mathbf{v})$ | A ($92$) / B+$d>0$ ($41$) / B+$d<0$ ($79$) | 0.9868 / 0.9996 / 0.9993 | `+0.0003` / `-0.0001` / `-0.0000` | `+2.12` / `+0.17` / `+0.31` | `-0.0004` / `-0.0000` / `+0.0000` | `+1.94` / `-1.21` / `+0.41` |
| $\ln(2\phi_{\mathbf{v}}(y^*))$ | A ($92$) / B+$d>0$ ($41$) / B+$d<0$ ($79$) | -5.136 / -10.261 / -10.883 | `-0.197` / `-0.003` / `-0.012` | `-1.86` / `-0.22` / `-0.17` | `-0.139` / `+0.123` / `-0.035` | `-1.50` / `+1.28` / `-0.30` |
| $\Psi^*(\mathbf{v})$ (AFW) | A ($92$) / B+$d>0$ ($41$) / B+$d<0$ ($79$) | 9.462 / 7.942 / 6.349 | `-0.006` / `-0.005` / `+0.002` | `-0.83` / `-0.37` / `+0.15` | `-0.007` / `+0.004` / `+0.000` | `-0.76` / `+0.46` / `+0.21` |
| $s^*(\mathbf{v})/L$ (AFW) | A ($92$) / B+$d>0$ ($41$) / B+$d<0$ ($79$) | 0.2867 / 0.3561 / 0.3896 | `-0.0134` / `-0.0150` / `+0.0027` | `-1.12` / `-0.80` / `+0.44` | `-0.0103` / `-0.0041` / `+0.0017` | `-0.54` / `+0.05` / `+0.46` |
| **All 5 metrics (`5x+d`, $L \ge 5$)** | `5x+d` ($77$) | 8.973 / 0.9993 / -11.010 / 7.170 / 0.3081 | `+0.167` / `+0.0001` / `-0.279` / `-0.0004` / `-0.0086` | `+0.46` / `+0.99` / `-0.77` / `-0.18` / `-0.47` | `+0.126` / `-0.0000` / `-0.233` / `-0.0023` / `-0.0125` | `+1.28` / `+1.70` / `-1.12` / `-0.34` / `-0.75` |

In the `3x+1`-like **Stratum B** ($x_{\min} \ge |d|$, $n = 120$), every single optimization-geometry invariant matches random cyclic bridges $\mathcal{G}(L, S)$ and multiset permutations $\mathcal{P}(\mathbf{v})$ with **`max |Z_Stouffer| = 1.28`** (combined `ALL 3x+d`, $n = 212$: `max |Z_Stouffer| = 1.73`). The mild positive shift in Stratum A ($x_{\min} < d$, $Z = +1.91$ to $+2.12$) is purely a small-integer artifact: dropping below $d$ creates short $v=1$ climb bursts followed by large drops—mild valuation clumping that raises $\kappa(M)$ and $\cos\theta_F$, and vanishes completely once $x_{\min} \ge |d|$. This **refutes `R6` `[R]`**.

---

## Refuted Hypotheses Ledger `[R]`

| ID | Refuted Hypothesis | Decisive Disproof / Evidence |
|---|---|---|
| `R1` | Real-relaxation ADMM / Douglas–Rachford cycle feasibility or minimal-displacement certificates $v_{\mathrm{inf}}$ obstruct nontrivial `3x+1` cycles | **Theorem P1 `[P]` & Inst 1 `[C]`:** Exact M-matrix sign-duality between $(q, +d)$ and $(q, -d)$; supercritical non-integer words like `(1,2,2,2)` achieve $v_{\mathrm{inf}}^{(1)} = \mathbf{0}$ (`7.51e-14` err). |
| `R2` | $2$-adic Syracuse simplex FW/AFW/PFW rates, Wolfe curvature $C_f$, or pyramidal-width geometry distinguish `3x+1` from cycle-bearing or escaping `qx+d` maps | **Theorem P3 `[P]` & Inst 2(a) `[C]`:** Exact Lagarias–Bernstein conjugacy (`0.00e+00` error) forces identical spectrum (`9.33e-15`) and universal $C_f = 17/4$ ($k \ge 4$) across all 5 families. |
| `R3` | Birkhoff-polytope $\mathcal{B}_N$ decomposition sparsity or Hungarian-LMO FW/AFW/PFW trajectories on $P_k^{(q,d)}$ discriminate `3x+1` | **Theorem P4 `[P]` & Inst 2(b) `[C]`:** Exact universal $R_{\mathrm{BvN}}(P_k^{(q,d)}) = 2^{k-1}$ (`0.00e+00` B–K err across all 5 families) and permutation invariance of $\mathcal{B}_N$. |
| `R4` | Odd-prime modular ADMM / Douglas–Rachford Friedrichs angles, BvN sparsities, or simplex AFW convergence separate `3x+1` from `3x-1` or `3x+5` | **Theorems P5–P6 `[P]` & Inst 3 `[C]`:** Exact scaling conjugacy forces `0.00e+00` matrix diff and `< 3.55e-15` spectral/curvature diff across `3x+1, 3x-1, 3x+5` at every $p \ge 7$ (though $q=3$ differs from $q=5,7$). |
| `R5` | The homogeneous simplex problem $\min_{y\in\Delta_L}\frac{1}{2}\|M(\mathbf{v})y\|_2^2$ exhibits sparse boundary active sets sensitive to cycle realizability | **Theorem P7 `[P]` & Inst 4 `[C]`:** $(M^T M)^{-1} = M^{-1} M^{-T} > 0$ forces strictly interior full support $|S^*| = L$ for every $\mathbf{v}$ with $2^S \neq q^L$ (`0` violations across `212` cycles). |
| `R6` | Rotation-invariant ADMM/DR condition numbers, Friedrichs cosines, simplex optima, or boundary AFW active-set sparsities separate real cycles from matched random bridges or permutations | **Inst 4 `[C]`:** Complete null collapse in `3x+1`-like Stratum B ($n = 120$, `max |Z_Stouffer| = 1.28`) and `5x+d` ($n = 77$, `max |Z_Stouffer| = 1.70`) across all 5 metrics and both null ensembles. |

---

## Verdict

**ELIMINATION FILTER TEST 435 (`C408`): ELIMINATED (Clean Negative Barrier; `0` LOC Lean).**
First-order convex optimization geometry—Frank–Wolfe, Away-Step / Pairwise FW over $\Delta_N$ and $\mathcal{B}_N$, ADMM / Peaceman–Rachford optimal-penalty operator splitting, subspace and graph-diagonal Douglas–Rachford Friedrichs angles, and minimal-displacement infeasibility certificates—**cannot produce a global obstruction** to nontrivial `3x+1` cycles or divergent orbits:
- Real-relaxation cycle operator splitting obeys exact M-matrix sign-duality and is 100% blind to the integrality divisibility constraint $|2^S - q^L| \mid d C(\mathbf{v})$ (Theorem P1).
- Local $2$-adic transfer operators on $\Delta_N$ and $\mathcal{B}_N$ are rigorously blind to all odd $(q, d)$ (Theorems P3–P4), while odd-prime quotient operators are rigorously blind to $d$ for all $p \nmid d$ (Theorems P5–P6).
- Globally, primitive real `3x+d` cycles in Stratum B (`x_min >= |d|`) and `5x+d` cycles sit squarely inside the random cyclic-bridge and multiset-permutation envelope across every rotation-invariant first-order optimization metric (`max |Z_Stouffer| = 1.28`).

---

## Reproducibility

All computations are implemented in four standalone ISO C11 programs (`inst1_admm_dr_cycle.c`, `inst2_fw_2adic_birkhoff.c`, `inst3_odd_prime_admm_fw.c`, `inst4_cycle_atlas_opt.c`, sharing `opt_geom.h`), compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` (`0` warnings) and executed via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary. Deterministic SplitMix64 seed `0xC40820260435ULL` reproduces all `500`-draw matched null tables bit-for-bit. Full build + verification run exits `0` in **`10.853 s`** (`0.017 s` + `0.149 s` + `0.537 s` + `8.430 s`).
