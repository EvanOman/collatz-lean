# Wave 171B: Continents 351–352 (Tests 378–379, Candidate Dossier #142)

**Scope:** Two orthogonal fast-kill continents (`0 LOC` Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)), independently replay-verified in exact-arithmetic C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`):

- **Continent 351 (`Test 378`):** *Quantum Error-Correcting Codes (Calderbank–Shor–Steane CSS & Pauli Stabilizer Codes)* — Exact Symplectic Orthogonality, Shor–Laflamme Weight Enumerators & Quantum MacWilliams Identity (`218` stabilizer codes, `0` errors), Syndrome/Deep-Hole Decoding, and `331`-Cycle Coding Atlas (`2.96 s` replay, `0` errors).
- **Continent 352 (`Test 379`):** *Discrete Geometric Group Theory* — Exact Gromov `\delta`-Hyperbolicity (Four-Point Condition), CAT(0) Cube Complexes (Gromov's Link Condition & Median Graphs), and Combinatorial `\mathbb{F}_2` / Metabelian Dehn Isoperimetric Functions (`9.29 s` replay, `0` errors).

## Cross-Continent Executive Synthesis & Gate-0 Verdict

| Continent | Test | Core Headline Theorems (`[P]` / `[C]`) | Key Refutations (`[R]`) | Gate-0 Filter? |
|---|---|---|---|---|
| **C351** (Quantum Error-Correcting Codes: CSS / Stabilizer / MacWilliams) | `378` | **Homological CSS & Alternating-Adjacency HGP Theorem** (`42` `\mathrm{Cl}_2(\mathcal{G}_p)` codes: `d_X=1, d_Z\equiv 4`, `0/78` parity errs, `K(\mathrm{HGP}(A_p,A_p))=2\nu^2\ge 2` reaching `[[4418,18,20]]` at `p=47`); **Exact Chiral Row/Column Duality** (`\operatorname{rowsp}(U_k)` self-dual vs `\operatorname{colsp}(U_k)` LCD `c_{\mathrm{EA}}=2^{k-2}` via involutory `G_k^2=I`); **Type II vs Type I Graph-State Parity Law** (`218` codes, `0` Quantum MacWilliams / Rains shadow errs: Type II iff `q+d\equiv 2\pmod 4`); **Unique Exact Steane `[[7,1,3]]` Cycle Code** inside `3x+47` (`x_{\min}=5, K=7, S=18`, word `1011100`); `1,971/1,971` chordal `\beta_1^{(2)}\equiv 0` | Refutes non-degenerate Schreier self-orthogonality (`0/65`, unique exception Abelian octahedron `\mathcal{G}_7(3,0)`); refutes mod-`2^k` stabilizer separation (`3x+1==3x+65==3x+257` bit-for-bit across all `7` families); refutes naive `\mathrm{Bern}(1/2)` `6\sigma` deep-hole anomalies (`\mathrm{Bern}(2/3)` `max|z|=1.74`); `50/50` real-vs-bridge tests null (`\max|z_W|=0.93`) | **NO (`0`)** — mod-`2^k` congruence blindness, exact `\mathrm{Bern}(2/3)` Haar match, and complete `50/50` stratified real-cycle null |
| **C352** (Gromov `\delta`-Hyperbolicity / CAT(0) Cube Complexes / Dehn Functions) | `379` | **Expander vs Flat-Torus Trichotomy & `p=7` Cactus Collapse** (`43/43` `d`-isomorphic `\mathcal{G}_p` track random `4`-regular expanders `\bar{\delta}=0.7885`; clean Abelian `\mathcal{G}_p(3,0)\setminus\{0\}` are locally CAT(0) flat `2`-tori saturating `2\delta/D=1.000` with exact quadratic Dehn area `\ell^2/16`; `\mathcal{G}_7(5,1)` is `0`-hyperbolic cactus); **Exact Parity-Hypercube Terras CAT(0) Obstruction** (`D_k^{\mathrm{par}}=B_H(\mathbf{0},W_{\max})` fails Gromov link condition with exact `\binom{k}{r+1}\binom{r+1}{3}` empty triangles, `14/14`); **Exact Weighted Staircase Identity** (`339/339` certified); **Sharp Unit-Interval Bound** `2\delta(G_{\mathrm{oct}})\le 1` (`0/2,034` viols) | Refutes `\mathcal{T}_N` cycle detection (blind to `L\in\{2,3\}` cycles; `2\delta\equiv 0` for `3x+1, 3x+5, 3x-5, 5x+1` through `N=255`); refutes binary-hypercube `3x+1` `f_{\mathrm{med}}` excess via vertex-for-vertex identity with cycling `3x+65` (`k=6`) & `3x+257` (`k=6,8`) and cycling `3x-7` beating `3x+1`; `7/7` asymptotic real-cycle metrics null (`\max|z_W|=0.84`) | **NO (`0`)** — `d`-isomorphism on `\mathcal{G}_p`, `5`-map `G_k^{\mathrm{dB}}` invariance, `2`-adic carry blindness, and complete asymptotic null |

---

# Continent 351 — Quantum Error-Correcting Codes (CSS & Pauli Stabilizer Codes), Exact Shor–Laflamme Weight Enumerators & Quantum MacWilliams Certification, Syndrome Decoding, and Real-Cycle Coding Atlas

> **Verdict (`Elimination Filter Test 378`, `[H]`):** **`0 / 378` Gate-0 Collatz cycle/divergence elimination filters survive.** Across four exact C11 engines (`p1_homological_hgp_css.c`, `p2_stabilizer_macwilliams.c`, `p3_syndrome_covering_radius.c`, `p4_real_cycles_quantum_codes.c`; `3.06s` total compile + replay under `ulimit -v 240000 && timeout 12s`, `0` compiler warnings, `0` arithmetic errors, `0 LOC` Lean), Continent 351 establishes **8 exact proved quantum-coding theorems (`T1–T8`, `[P]`)**, **4 sharp refutations (`R1–R4`, `[R]`)**, **`218` Quantum MacWilliams & Rains-shadow certified stabilizer codes (`195` direct exhaustive $N(S)/T(S)$ cross-checks, `0` integer errors, `[C]`)**, and a complete **`328 + 3` real-cycle vs `1,640` matched $(K, S)$ bridge coding atlas (`max |Welch z| = 0.93`, `max |Paired z| = 1.85` across `50` stratified tests, `[C]`)**.

---

## Executive Summary of Proved Theorems, Refutations, & Headline Certifications

| ID | Discovery / Structural Result | Tag | Quantitative Certification & Algebraic Mechanism |
|---|---|---|---|
| **T1** | **Schreier Clique-Complex CSS Constant Distance ($d_X=1, d_Z=4$) & $Z$-Degeneracy** | `[P]+[C]` | On $\mathrm{Cl}_2(\mathcal{G}_p(q,d))$ (`42` codes, $p \in [5,23]$, `0` $H_X H_Z^T$ errors): non-bridge free edges force $d_X = 1$ (`36/36` $k>0$ codes), filled triangles guarantee $d_Z \ge 4$ (`36/36`) and $Z$-degeneracy $d_Z > 3 = d_Z^{\mathrm{pure}}$ (`30/36` with $|T|>0$), while the chordless affine 4-cycle $g_0^2(x_0)=g_1^2(x_0)$ pins $d_Z \equiv 4$ as $k/n \to 1/2$. |
| **T2** | **Alternating Rank Parity, HGP Logical Floor, & $\nu=1$ Hull Dichotomy** | `[P]+[C]` | Every simple-graph $A_p$ over $\mathbb{F}_2$ is alternating, so $\operatorname{rank}_{\mathbb{F}_2}(A_p)$ is even and $\nu \ge 1$ is odd (`0/78` errors, $p \in [5,47]$), guaranteeing $K(\mathrm{HGP}(A_p,A_p)) = 2\nu^2 \ge 2$ (`18/18` explicit HGP checks). For $\nu=1$, $h(C_p) = 1 - (\mathrm{wt}(v_0) \bmod 2)$ (`0` errors); four degree-3 vertices force $c_{\mathrm{EA}} \ge 1$ on `65/65` non-degenerate graphs (`R1`). |
| **T3** | **Mod-$2^k$ Transfer Self-Duality & Odd-Syracuse Chiral Row/Column Duality** | `[P]+[C]` | For all odd $(q,d)$ and $k \in [2,6]$ (`0` errors): $M_k M_k^T = M_k^T M_k = 0$ (self-dual $[2^k, 2^{k-1}, 2]$, $\operatorname{rank}(M_k^2)=2^{k-2}$). Odd-Syracuse $U_k$ has self-dual row space ($U_k U_k^T = 0$), yet its column space is **universally LCD** ($h=0, c_{\mathrm{EA}}=2^{k-2}$) for $k \ge 3$ via the involutory recursion $G_k = I_2 \otimes (G_{k-1} + J_{2^{k-3}})$, $G_k^2 = I$. |
| **T4** | **Mod-4 Rains-Shadow / Type-II Dichotomy on Terras Graph States** | `[P]+[C]` | In $G_{\mathrm{inv}}(\pi_k^{(q,d)})$ ($n=2^{k-1} \in \{4,8,16\}$), $\deg(i) \equiv i+\pi_k(i) \equiv (q+d)/2 \pmod 2$ for every vertex $i$. Hence $S_{\mathrm{graph}}$ is Type II ($S_0=1, A_{\mathrm{odd}}\equiv 0, d$ even) iff $q+d \equiv 2 \pmod 4$, and Type I ($S_0=0$) iff $q+d \equiv 0 \pmod 4$ (`27/27` exact). |
| **T5** | **Cycle-Parity Symplectic Hull & Degeneracy Classification for $(I_n \mid P_k)$** | `[P]+[C]` | $S_{\mathrm{hull}}(I_n \mid P_k)$ has exact $r_{\mathrm{hull}} = c_{\mathrm{odd}}(\pi_k) + 2 c_{\mathrm{even}}(\pi_k)$ (`0/54` errors). When $k_{\mathrm{hull}}>0$, $d=1$ iff $\pi_k$ has an odd $\ge 3$-cycle, else $d=2$; degeneracy ($d_{\mathrm{pure}}=1 < 2=d$) occurs iff $c_1(\pi_k) \ge 1$ (`10` exact degenerate codes: `3x+5` at $n=8$; `3x+1,17,65,257` at $n=16$). |
| **T6** | **Mod-$2^k$ Congruence Blindness (`R2`)** | `[P]+[R]` | Every $Q_k$/$U_k$ stabilizer code depends on $d$ only mod $2^k$: `3x+1 == 3x+65 == 3x+257` identically across all `7` families at $n = 4, 8, 16$ (`0` diffs), refuting finite-$k$ stabilizer cycle filtering. |
| **T7** | **Exact Terras Syndrome Uniformity & $\mathrm{Bern}(2/3)$ Valuation Null (`R3`)** | `[P]+[C]+[R]` | Certified `0` integer deviations from uniform syndromes over all $2^L$ (and odd $2^{L-1}$) residues across `6` codes $\times$ `5` maps (`30/30`). Haar valuation-parity streams (`4,096` 56-bit seeds) match exact $\mathrm{Bern}(2/3)$ theory (`max |z|=1.74`), refuting naive $\mathrm{Bern}(1/2)$ `~6σ` anomalies. |
| **T8** | **Chordal Homological Collapse & Unique Steane Real Cycle (`R4`)** | `[P]+[C]+[R]` | $\beta_1^{(2)}(\mathrm{Cl}_2(G_{\mathrm{oct}}(C))) \equiv 0$ on `1,971/1,971` cycles & bridges (`0` exceptions). Odd-$K$ circulant self-orthogonality requires $K \ge 7$, achieved uniquely in $|d|\le 255$ by **`3x+47` ($x_{\min}=5, K=7, S=18$)**, generating the **exact Steane `[[7,1,3]]` CSS code**. Real vs bridge codes collapse across all `50` stratified tests (`max |Welch z|=0.93`). |

---

## 1. Pillar 1 — Homological Clique-Complex CSS Codes, Adjacency Hulls, HGP Codes, & Mod-$2^k$ Self-Dual Matrices (`p1_homological_hgp_css.c`)

### 1.1 Exact Homological CSS Codes $\mathrm{CSS}(\mathrm{Cl}_2(\mathcal{G}_p(q, d)))$ (`[P]`+`[C]`)

For the simple undirected Collatz Schreier graph $\mathcal{G}_p(q, d)$ on $\mathbb{Z}/p\mathbb{Z}$ generated by $g_0(x) = 2^{-1} x$ and $g_1(x) = 2^{-1}(qx+d)$, the clique 2-complex $K = \mathrm{Cl}_2(\mathcal{G}_p) = (V, E, T)$ defines a canonical CSS code on $n = |E|$ edge qubits with $H_X = \partial_1 \bmod 2$ (vertex-edge incidence) and $H_Z = \partial_2^T \bmod 2$ (triangle-edge incidence), satisfying $H_X H_Z^T \equiv 0 \pmod 2$ identically and $k = \dim_{\mathbb{F}_2} H_1(K; \mathbb{F}_2) = \beta_1^{(2)}(K)$.

**Theorem T1 (`[P]` — Free-Edge Collapse, Chordless Affine 4-Cycle Distance Pinning, & Universal $Z$-Degeneracy):**
*For every clique 2-complex $K = \mathrm{Cl}_2(G)$ of a simple graph $G$ with $k = \beta_1^{(2)}(K) > 0$:*
1. *A single edge $\mathbf{1}_e \in \ker(H_Z) \setminus \operatorname{rowsp}(H_X)$ iff $e$ is a non-bridge triangle-free edge; hence $d_X = 1$ whenever any non-bridge edge lies in no triangle.*
2. *Every weight-3 1-cycle is a triangle in $\operatorname{rowsp}(H_Z)$, so $d_Z \ge 4$ universally; whenever $|T| > 0$, $d_Z^{\mathrm{pure}} = 3 < 4 \le d_Z$ (automatic $Z$-sector degeneracy).*
3. *On non-degenerate $\mathcal{G}_p(q, d)$ ($p \nmid 2qd(q^2-1)$), the affine equation $g_0^2(x_0) = g_1^2(x_0)$ has unique solution $x_0 \equiv -(q+2)d/(q^2-1) \pmod p$, forming the 4-cycle $x_0 - g_0(x_0) - g_0^2(x_0) - g_1(x_0) - x_0$. For large $p$ this 4-cycle is chordless (homologically nontrivial), pinning $d_Z \equiv 4$, while $|T| = O(1)$ (each reduced length-3 affine word fixes at most one residue) drives $k/n = (p - 3 - r_Z)/(2p - 4) \to \frac{1}{2}$.* $\blacksquare$

**Table 1.1 — Exact Homological CSS Parameters $[[n, k, d_X, d_Z]]$ on $\mathrm{Cl}_2(\mathcal{G}_p(q, d))$ (`42` codes across `6` maps; `3x±1, 3x±5` match `3x+1` identically for $p \ge 7$ with `0` isomorphism errors; `0` $H_X H_Z^T$ errors; `0` exhaustive-enumeration cross-check errors for $p \le 13$):**

| Map | $p$ | $n=|E|$ | $|T|$ | $r_X$ | $r_Z$ | $k=\beta_1^{(2)}$ | $k/n$ | $(d_X, d_X^{\mathrm{p}})$ | $(d_Z, d_Z^{\mathrm{p}})$ | $\Delta_{\mathrm{QS}}$ | Sector |
|---|---:|---:|---:|---:|---:|---:|---:|:---:|:---:|---:|:---:|
| `3x+1` | `5` | `5` | `0` | `4` | `0` | `1` | `0.200` | `(1, 1)` | `(4, 4)` | `4` | pure |
| `3x+5` ($p\mid d$) | `5` | `6` | `4` | `3` | `3` | `0` | `0.000` | `(0, 3)` | `(0, 3)` | `2` | state |
| `3x+1` | `7` | `10` | `3` | `6` | `3` | `1` | `0.100` | `(1, 1)` | **`(4, 3)`** | `9` | **Z-DEG** |
| `5x+1` | `7` | `8` | `2` | `6` | `2` | `0` | `0.000` | `(0, 1)` | `(0, 3)` | `8` | state |
| `3x+0` ($p\mid d$) | `7` | `12` | `8` | `5` | `7` | `0` | `0.000` | `(0, 4)` | `(0, 3)` | `6` | $S^2\sqcup K_1$ |
| `3x+1` / `5x+1` | `11` | `18` | `3` | `10` | `3` | `5` | `0.278` | `(1, 1)` | **`(4, 3)`** | `13` | **Z-DEG** |
| `3x+1` | `13` | `22` | `3` | `12` | `3` | `7` | `0.318` | `(1, 1)` | **`(4, 3)`** | `15` | **Z-DEG** |
| `5x+1` | `13` | `22` | `6` | `12` | `6` | `4` | `0.182` | `(1, 1)` | **`(4, 3)`** | `18` | **Z-DEG** |
| `3x+1` | `17` | `30` | `4` | `16` | `4` | `10` | `0.333` | `(1, 1)` | **`(4, 3)`** | `20` | **Z-DEG** |
| `3x+1` | `19` | `34` | `8` | `18` | `8` | `8` | `0.235` | `(1, 1)` | **`(4, 3)`** | `26` | **Z-DEG** |
| `3x+1` | `23` | `42` | `4` | `22` | `4` | `16` | `0.381` | `(1, 1)` | **`(4, 3)`** | `26` | **Z-DEG** |
| `5x+1` | `23` | `42` | `3` | `22` | `3` | `17` | `0.405` | `(1, 1)` | **`(4, 3)`** | `25` | **Z-DEG** |
| `3x+0` ($p\mid d$) | `23` | `44` | `0` | `20` | `0` | `24` | `0.545` | `(1, 1)` | `(4, 4)` | `20` | pure |

### 1.2 Adjacency Hulls, EAQECC Ebits, & Tillich–Zémor Hypergraph-Product Codes $\mathrm{HGP}(A_p, A_p)$ (`[P]`+`[C]`+`[R]`)

**Theorem T2 (`[P]` — Odd-Prime Alternating Rank Parity, Guaranteed HGP Logical Space, & $\nu=1$ Hull Law):**
*Let $A = A(G) \in \mathbb{F}_2^{p \times p}$ be the adjacency matrix of any simple graph $G$ on an odd number $p$ of vertices, and $C = \operatorname{rowsp}_{\mathbb{F}_2}(A)$.*
1. *Since $A$ is symmetric with zero diagonal, $v^T A v = 0$ for all $v \in \mathbb{F}_2^p$ (alternating bilinear form), so $\operatorname{rank}_{\mathbb{F}_2}(A)$ is always even and $\nu = \dim \ker_{\mathbb{F}_2}(A) \ge 1$ is always odd. Hence the Tillich–Zémor hypergraph-product CSS code $\mathrm{HGP}(A, A)$ is guaranteed to encode $K = 2\nu^2 \ge 2$ logical qubits in $N = 2p^2$ physical qubits with $d_X = d_Z = d(\ker A)$.*
2. *Whenever $\nu = 1$ with unique nonzero null vector $v_0$, $h(C) = \dim(C \cap C^\perp) = 1 - (\mathrm{wt}(v_0) \bmod 2) \in \{0, 1\}$, so $C$ is LCD ($h=0$) iff $d(\mathrm{HGP}(A, A)) = \mathrm{wt}(v_0)$ is odd.*
3. *Refutation **R1** (`[R]`): Every non-degenerate simple Schreier graph $\mathcal{G}_p(q, d)$ ($p \ge 11, d \neq 0$) has degree profile $(2, 4, p-6)$, giving exactly `4` odd-degree vertices; thus $\operatorname{diag}(A_p^2 \bmod 2)$ has weight `4`, proving $A_p^2 \neq 0 \pmod 2$ and $c_{\mathrm{EA}}(A_p) = \operatorname{rank}_{\mathbb{F}_2}(A_p^2) \ge 1$ (`0 / 65` non-degenerate self-orthogonal codes). The unique self-orthogonal exception across all `78` graphs is the Abelian $p \mid d$ octahedron $\mathcal{G}_7(3, 0) \cong K_1 \sqcup K_{2,2,2}$, where $A = 0 \oplus ((J_3 - I_3)\otimes J_2)$ satisfies $A^2 \equiv 0 \pmod 2$, $\operatorname{rank}_{\mathbb{F}_2}(A) = 2$, $h = 2$, and $c_{\mathrm{EA}} = 0$.* $\blacksquare$

**Table 1.2 — Exact Adjacency Code $\operatorname{rank}_{\mathbb{F}_2}(A_p)$, Hull $h(C_p) = \operatorname{rank}(A_p) - \operatorname{rank}(A_p^2)$, EAQECC Ebits $c_{\mathrm{EA}}$, & $\mathrm{HGP}(A_p, A_p)$ (`78` graphs across `13` primes $p \in [5,47]$; `18/18` explicit HGP matrix checks for $p \le 11$, `0` errors):**

| $p$ | `3x+1`: `(rk, nu, h, cEA)` | `3x+1` $\mathrm{HGP}[[N,K,d]]$ | `5x+1`: `(rk, nu, h, cEA)` | `5x+1` $\mathrm{HGP}[[N,K,d]]$ | `3x+0`: `(rk, nu, h, cEA)` | `3x+0` $\mathrm{HGP}$ |
|---:|:---:|:---:|:---:|:---:|:---:|:---:|
| `5` | `(4, 1, 1, 3)` | `[[50, 2, 2]]` | `(4, 1, 1, 3)` | `[[50, 2, 2]]` | `(4, 1, 0, 4)` | `[[50, 2, 1]]` |
| `7` | `(6, 1, 1, 5)` | `[[98, 2, 4]]` | `(6, 1, 0, 6)` | `[[98, 2, 5]]` | **`(2, 5, 2, 0)`** | `[[98, 50, 1]]` |
| `11` | `(10, 1, 0, 10)` | `[[242, 2, 3]]` | `(10, 1, 0, 10)` | `[[242, 2, 3]]` | `(8, 3, 0, 8)` | `[[242, 18, 1]]` |
| `13` | `(12, 1, 1, 11)` | `[[338, 2, 8]]` | `(12, 1, 0, 12)` | `[[338, 2, 7]]` | `(8, 5, 0, 8)` | `[[338, 50, 1]]` |
| `17` | `(16, 1, 0, 16)` | `[[578, 2, 11]]` | `(16, 1, 0, 16)` | `[[578, 2, 7]]` | `(14, 3, 2, 12)` | `[[578, 18, 1]]` |
| `19` | `(18, 1, 0, 18)` | `[[722, 2, 11]]` | `(16, 3, 1, 15)` | `[[722, 18, 6]]` | `(16, 3, 0, 16)` | `[[722, 18, 1]]` |
| `23` | `(20, 3, 1, 19)` | `[[1058, 18, 8]]` | `(20, 3, 0, 20)` | `[[1058, 18, 3]]` | `(20, 3, 0, 20)` | `[[1058, 18, 1]]` |
| `29` | `(28, 1, 0, 28)` | `[[1682, 2, 15]]` | `(28, 1, 1, 27)` | `[[1682, 2, 14]]` | `(26, 3, 2, 24)` | `[[1682, 18, 1]]` |
| `37` | `(36, 1, 1, 35)` | `[[2738, 2, 20]]` | `(36, 1, 0, 36)` | `[[2738, 2, 15]]` | `(24, 13, 0, 24)` | `[[2738, 338, 1]]` |
| `41` | `(40, 1, 1, 39)` | `[[3362, 2, 24]]` | `(38, 3, 1, 37)` | `[[3362, 18, 8]]` | `(34, 7, 6, 28)` | `[[3362, 98, 1]]` |
| `47` | `(44, 3, 1, 43)` | `[[4418, 18, 20]]` | `(46, 1, 1, 45)` | `[[4418, 2, 20]]` | `(44, 3, 0, 44)` | `[[4418, 18, 1]]` |

### 1.3 Mod-$2^k$ Transfer Matrices $M_k^{(q, d)}$ & Odd-Syracuse Chiral Row/Column Duality (`[P]`+`[C]`)

**Theorem T3 (`[P]` — Universal Self-Duality of $M_k^{(q,d)}$ & Chiral Row/Column Duality of $U_k^{(q,d)}$):**
*For every odd $(q, d)$ and $k \ge 2$:*
1. *Each row of the $2^k \times 2^k$ mod-$2^k$ transfer matrix $M_k^{(q,d)}$ has support $\{y(x), y(x) \oplus 2^{k-1}\}$ (disjoint or identical pairs), and each column has support $\{2y, q^{-1}(2y-d) \bmod 2^k\}$. Hence $M_k M_k^T \equiv M_k^T M_k \equiv 0 \pmod 2$ with $\operatorname{rank}_{\mathbb{F}_2}(M_k) = 2^{k-1}$ (both row and column spaces are exact self-dual $[2^k, 2^{k-1}, 2]$ codes) and $\operatorname{rank}_{\mathbb{F}_2}(M_k^2) = 2^{k-2}$.*
2. *In the $2^{k-1} \times 2^{k-1}$ odd-Syracuse transfer matrix $U_k^{(q, d)}$, row $i$ is a coset of the dyadic subgroup $H_{\min(v_i, k-1)} \le \mathbb{Z}/2^{k-1}\mathbb{Z}$ of even size $\ge 2$. Since dyadic subgroups are totally nested, every pair of rows intersects in even size, forcing $U_k U_k^T \equiv 0 \pmod 2$ and $\operatorname{rank}_{\mathbb{F}_2}(U_k) = 2^{k-2}$ (exact self-dual row code, $c_{\mathrm{EA}} \equiv 0$).*
3. *Conversely, for all $k \ge 3$, the column space $\operatorname{rowsp}((U_k^{(q, d)})^T)$ is **universally LCD** ($h = 0, c_{\mathrm{EA}} = 2^{k-2}$). Indeed, columns $j$ and $j + 2^{k-2}$ coincide, and the $2^{k-2} \times 2^{k-2}$ reduced Gram matrix $(G_k)_{j, j'} \equiv k\delta_{jj'} + (1-\delta_{jj'})v_2(j-j') \pmod 2$ is independent of $(q, d)$, satisfies $G_3 = I_2$ and $G_k = I_2 \otimes (G_{k-1} + J_{2^{k-3}})$ for $k \ge 4$, has odd row sums ($G_k \mathbf{1} = \mathbf{1}$), and is an exact involution $G_k^2 = I_{2^{k-2}}$ ($\det_{\mathbb{F}_2}(G_k) = 1$).* $\blacksquare$

Certified with **`0` errors** across all `5` control maps and $k \in \{2, 3, 4, 5, 6\}$ (`nM = 4..64`, `nU = 2..32`).

---

## 2. Pillar 2 — Exact Pauli Stabilizer Codes, Shor–Laflamme Enumerators, Quantum MacWilliams Identity, & Rains Shadow Positivity (`p2_stabilizer_macwilliams.c`)

On $n = 2^{k-1} \in \{4, 8, 16\}$ qubits ($k = 3, 4, 5$), the odd Terras parity bijection $\pi_k^{(q,d)} \in S_n$ ($Q_k(2i+1) = 2\pi_k(i)+1$) and odd-Syracuse matrix $U_k^{(q,d)}$ define four canonical symplectic/stabilizer families across `9` maps (`3x+1, 3x-1, 3x+5, 5x+1, 3x-5, 3x+7, 3x+17, 3x+65, 3x+257`):
- **2A:** $W_A = \operatorname{rowsp}(I_n \mid P_k)$ $\to$ canonical hull code $S_{\mathrm{hull}}(W_A)$ and Darboux/Gram–Schmidt maximal isotropic code $S_{\max}(W_A)$;
- **2B:** $W_B = \operatorname{rowsp}(P_k \mid P_k^T)$ $\to$ $S_{\mathrm{hull}}(W_B), S_{\max}(W_B)$;
- **2C:** LSB inversion-graph state $S_{\mathrm{graph}}(G_{\mathrm{inv}}(\pi_k)) = \operatorname{rowsp}(I_n \mid A_{\mathrm{inv}})$ ($[[n, 0, d]]$) and $k=1$ projected code $S_{\mathrm{graph}}^{(-1)}$ ($[[n, 1, d]]$);
- **2D:** Odd-Syracuse symplectic pairing $W_D = \operatorname{rowsp}(U_k \mid U_k^T)$ $\to$ $S_{\mathrm{hull}}(W_D), S_{\max}(W_D)$.

### 2.1 Exact Shor–Laflamme & Rains Certification + Proved Theorems `T4–T6` (`[P]`+`[C]`+`[R]`)

Every one of **`218` stabilizer codes** (including benchmarks `[[5,1,3]]` Laflamme [$A_4=15, B_3=30, \Delta_{\mathrm{QS}}=0$] and `[[7,1,3]]` Steane [$A_4=21, A_6=42, B_3=21$]) is certified in exact `__int128` quaternary Krawtchouk arithmetic against both:
$$2^{n-k} B_j = \sum_{w=0}^n A_w K_j(w; n, 4), \qquad 2^{n-k} S_j = \sum_{w=0}^n (-1)^w A_w K_j(w; n, 4) \ge 0,$$
with **`195 / 195` direct exhaustive normalizer $N(S)$ and shadow coset $T(S)$ enumerations** (100% of $n \in \{4, 8\}$ and all $n = 16$ with $n+k \le 20$) yielding **`0` Quantum MacWilliams errors and `0` Rains shadow errors**.

**Theorem T4 (`[P]` — Exact Mod-4 Rains-Shadow / Type-II Dichotomy for Terras Graph States):**
*In any inversion graph $G_{\mathrm{inv}}(\pi)$, $\deg(i) = i + \pi(i) - 2|\{j<i : \pi(j)<\pi(i)\}| \equiv i + \pi(i) \pmod 2$. For the odd Terras permutation $\pi_k^{(q, d)}$ ($x_i = 2i+1$), $\pi_k(i) \equiv T(x_i) = q i + \frac{q+d}{2} \equiv i + \frac{q+d}{2} \pmod 2$ (as $q$ is odd). Hence every vertex satisfies $\deg(i) \equiv \frac{q+d}{2} \pmod 2$, so every generator $X_i \prod_{j\in N(i)} Z_j$ has Pauli weight $1 + \deg(i) \equiv 1 + \frac{q+d}{2} \pmod 2$. Therefore $S_{\mathrm{graph}}(G_{\mathrm{inv}}(\pi_k^{(q,d)}))$ is **Type II** ($S_0 = 1$, $A_{\mathrm{odd}} \equiv 0$, $S(z) = A(z)$, $d \ge 2$ even) iff $q+d \equiv 2 \pmod 4$, and **Type I** ($S_0 = 0$) iff $q+d \equiv 0 \pmod 4$.* $\blacksquare$

**Theorem T5 (`[P]` — Exact Cycle-Structure Symplectic Hull & Degeneracy Theorem for $(I_n \mid P)$):**
*For $\pi \in S_n$ with symplectic Gram matrix $\Omega = P + P^T \bmod 2$: $r_{\mathrm{hull}} = \dim \ker_{\mathbb{F}_2}(P + P^T) = c_{\mathrm{odd}}(\pi) + 2 c_{\mathrm{even}}(\pi)$, $c_{\mathrm{EA}} = (n - r_{\mathrm{hull}})/2$, and $k_{\mathrm{hull}} = 2 c_{\mathrm{EA}}$. When $k_{\mathrm{hull}} > 0$: if $\pi$ has an odd cycle of length $\ell \ge 3$, its unique hull generator is $\prod_{u\in C} Y_u$, so $Y_u \in N(S_{\mathrm{hull}}) \setminus S_{\mathrm{hull}}$ forces $d = 1$; otherwise every $\ge 3$-cycle is even, forcing $d = 2$ — which is **degenerate** ($d_{\mathrm{pure}} = 1 < 2 = d$, $A_1 = c_1(\pi) \ge 1$) iff $\pi$ has a fixed point (impossible when $q+d \equiv 2 \pmod 4$, since $\pi_k(i) \equiv i+1 \pmod 2$ is fixed-point-free).* $\blacksquare$

**Theorem T6 & Refutation R2 (`[P]`+`[R]` — Mod-$2^k$ Congruence Blindness):** Because $Q_k^{(q, d)}$ and $U_k^{(q, d)}$ depend on $d$ solely modulo $2^k$, cycling `3x+65` and `3x+257` produce **bit-for-bit identical** stabilizer codes, Shor–Laflamme enumerators, Rains shadows, and degeneracies to `3x+1` for all $k \le 6$ (`0` discrepancies at $k = 3, 4, 5$, while `3x+17` agrees at $k = 3, 4$ and splits at $k = 5$).

**Table 2.1 — Exact Collatz Stabilizer Codes at $n = 8$ ($k=4$) & $n = 16$ ($k=5$) (`*` = degenerate $d_{\mathrm{pure}}=1<2=d$; `E`/`O` = Type II $S_0=1$ / Type I $S_0=0$; `2D-max` = `[[8,4,1]]` / `[[16,7,1]]` universally across all maps):**

| Map | $(q{+}d)\bmod 4$ | $n=8$: `2A-hull` / `2A-max` | $n=8$: `2C-graph` $[[8,0,d]]$ & $A(z)$ Support | $n=16$: `2A-hull` / `2A-max` | $n=16$: `2C-graph` |
|---|:---:|:---:|:---|:---:|:---:|
| `3x+1` | `0` | `[[8,0,1]]O` / `[[8,0,1]]O` | `[[8,0,1]]O` (`A1=2, A2=7, A3=20, A4=31...`) | **`[[16,2,2]]*`** / **`[[16,1,2]]*`** | `[[16,0,1]]O` (`A1=1`) |
| `3x-1` | `2` | `[[8,4,2]]E` / `[[8,2,2]]E` | **`[[8,0,2]]E`** (`1+7z^2+49z^4+133z^6+66z^8`) | `[[16,8,2]]E` / `[[16,4,2]]E` | **`[[16,0,2]]E`** (`A2=2`) |
| `3x+5` | `0` | **`[[8,2,2]]*`** / **`[[8,1,2]]*`** | `[[8,0,2]]O` (`A2=4, A3=8, A4=22, A5=48...`) | `[[16,4,2]]E` / `[[16,2,2]]E` | `[[16,0,2]]O` (`A2=2`) |
| `5x+1` | `2` | `[[8,0,2]]E` / `[[8,0,2]]E` | **`[[8,0,2]]E`** (`1+18z^2+60z^4+78z^6+99z^8`) | `[[16,4,2]]E` / `[[16,2,2]]E` | **`[[16,0,2]]E`** (`A2=11`) |
| `3x-5` | `2` | `[[8,4,2]]E` / `[[8,2,2]]E` | **`[[8,0,2]]E`** (`1+5z^2+47z^4+143z^6+60z^8`) | `[[16,8,2]]E` / `[[16,4,2]]E` | **`[[16,0,2]]E`** (`A2=2`) |
| `3x+7` | `2` | `[[8,4,2]]E` / `[[8,2,2]]E` | **`[[8,0,2]]E`** (`1+12z^2+54z^4+108z^6+81z^8`) | `[[16,12,2]]E` / `[[16,6,2]]E` | **`[[16,0,2]]E`** (`2B=[[16,8,2]]E`) |
| `3x+17` | `0` | `[[8,0,1]]O` (`==3x+1`) | `[[8,0,1]]O` (`==3x+1`) | **`[[16,2,2]]*`** / **`[[16,1,2]]*`** | `[[16,0,2]]O` (splits!) |
| `3x+65,257` | `0` | `[[8,0,1]]O` (`==3x+1`) | `[[8,0,1]]O` (`==3x+1`) | **`[[16,2,2]]*`** / **`[[16,1,2]]*`** | `[[16,0,1]]O` (`==3x+1`) |

---

## 3. Pillar 3 — Exact Syndrome Decoding, Covering Radius $\rho(C)$, Deep-Hole Rates, & Pseudothresholds (`p3_syndrome_covering_radius.c`)

**Theorem T7 (`[P]`+`[C]` — Exact Terras Syndrome Uniformity & $\mathrm{Bern}(2/3)$ Valuation Null):**
*Because $Q_L^{(q,d)} : \mathbb{Z}/2^L\mathbb{Z} \to \mathbb{Z}/2^L\mathbb{Z}$ is a bijection preserving parity $x \bmod 2$ for every odd $(q, d)$, any linear code $C = \ker(H) \subseteq \mathbb{F}_2^L$ with dual distance $d^\perp \ge 2$ receives exact uniform syndromes over both all $2^L$ residues and all $2^{L-1}$ odd residues (`0` integer deviations across all `30` code $\times$ map pairs). Meanwhile, Syracuse valuation-parity bits $b_t = \mathbf{1}[v_2(qx_t+d) \text{ odd}]$ satisfy $\mathbb{P}(b_t = 1) = \sum_{m \ge 0} 2^{-(2m+1)} = 2/3$ on Haar seeds.* $\blacksquare$

**Table 3.1 — Exact Code Parameters, Covering Radius $\rho(C)$, Exact Analytical Deep-Hole Rates ($\mathrm{Bern}(1/2)$ vs $\mathrm{Bern}(2/3)$), Exact CSS Bit-Flip Pseudothreshold $p_{\mathrm{th}}$, & 5-Map `4,096`-Seed Deep-Hole Rates (`56`-bit Haar vs Small Odd $x \in [1, 8191]$):**

| Code | $(n,r,d,d^\perp,\rho)$ | $p_{\mathrm{th}}$ | Null DH `(1/2 \| 2/3)` | `3x+1` Par / Val / Small | `3x-1` Val / Small | `3x+5` Val / Small | `5x+1` Val / Small | `max\|z\|` Haar Val |
|---|:---:|---:|:---:|:---:|:---:|:---:|:---:|---:|
| `Steane [[7,1,3]]` | `(7,3,3,4,1)` | `0.06460` | `.8750 \| .8642` | `.8733 / .8638 / .8621` | `.8655 / .8621` | `.8669 / .8579` | `.8735 / .8645` | `1.74` |
| `ExtHam [[8,0,4]]` | `(8,4,4,4,2)` | — | `.4375 \| .4268` | `.4480 / .4233 / .4233` | `.4377 / .4202` | `.4243 / .4221` | `.4331 / .4282` | `1.42` |
| `BCH [15,7,5]` | `(15,8,5,4,3)` | — | `.5273 \| .5090` | `.5417 / .5125 / .5107` | `.5024 / .4849` | `.5129 / .4551` | `.5195 / .5225` | `1.34` |
| `QRM [[15,1,3]]Z` | `(15,10,7,4,5)` | `0.22367` | `.0273 \| .0236` | `.0259 / .0239 / .0239` | `.0205 / .0156` | `.0273 / .0205` | `.0261 / .0229` | `1.58` |
| `HamCSS [[15,7,3]]` | `(15,4,3,8,1)` | `0.01042` | `.9375 \| .9374` | `.9429 / .9365 / .9316` | `.9395 / .9224` | `.9338 / .9275` | `.9360 / .9280` | `0.93` |
| `RM-CSS [[16,4,4]]` | `(16,6,4,6,4)` | `0.01228` | `.0156 \| .0153` | `.0159 / .0149 / .0181` | `.0144 / .0164` | `.0144 / .0151` | `.0154 / .0142` | `0.49` |
| `Q_4 [[8,2,2]]` | `(8,6,2,-,\rho=4)` | — | `.0625 \| \text{bias}` | `.0657 / .0413 / -` | `.0410 / -` | `.0391 / -` | `.0391 / -` | — |

- **Refutation R3 (`[R]`+`[C]`):** Across all `90` 56-bit Haar tests (`6` codes $\times$ `5` maps $\times$ `3` streams), **`max |z| = 1.74`** on Valuation-Parity (vs exact $\mathrm{Bern}(2/3)$), **`2.65`** on Bit-Block, and **`3.02`** on Parity (below `90`-test Bonferroni `3.46`). On Collatz's own `Q_4 [[8,2,2]]` stabilizer code, Parity-Haar tracks `0.0625` (`|z| \le 2.65`), whereas Valuation-Parity drops uniformly to `0.0364–0.0413` across all `5` maps purely due to $\mathrm{Bern}(2/3)$ weight bias. On small seeds (`x \le 8191`), `BCH [15,7,5]` deep-hole rates dip on `3x+5` (`0.4551`) and `3x-1` (`0.4849`) strictly from short-cycle capture within `15` steps.

---

## 4. Pillar 4 — Complete Real-Cycle Circulant-Parity & Homological CSS Atlas (`p4_real_cycles_quantum_codes.c`)

Exhaustive search over odd $|d| \le 255$, $\gcd(C, 6|d|) = 1$, $K \ge 2$ harvests **`328` primitive positive `3x+d` cycles** (`165` near-origin $x_{\min} < |d|$, `163` asymptotic $x_{\min} \ge |d|$; `235` contractive $d > 0$, `93` expansive $d < 0$; `277` with $K \le 24$; $\max K = 89, \max S = 162$) plus the **`3` `5x+1` cycles**, benchmarked against **`1,640` (`5x`) matched $(K, S)$ rational bridges** using exact 256-bit `U256` octave checks (`0` rounding) and exact `__int128` binary MacWilliams transforms (`0` poly-GCD errors, `0` hull errors, `0` binary MacWilliams errors).

**Theorem T8 (`[P]`+`[C]` — Chordal Homological Collapse & Odd-$K$ Self-Orthogonality Floor):**
1. *Every cycle octave graph $G_{\mathrm{oct}}(C)$ is a unit-interval graph, hence chordal; every cycle of length $\ge 4$ has a chord decomposing it into triangles, proving $\beta_1^{(2)}(\mathrm{Cl}_2(G_{\mathrm{oct}}(C))) \equiv 0$ identically (`0 / 1,971` exceptions).*
2. *For odd $K$, $x^K - 1$ is square-free over $\mathbb{F}_2$, so $\mathcal{C}_{\mathrm{circ}}(C) = \langle g(x) \rangle$ is non-trivially self-orthogonal ($\mathcal{C} \subseteq \mathcal{C}^\perp$) only if $x^K - 1$ admits a non-self-reciprocal irreducible factor pair $\{p, p^*\}$, which requires $K \ge 7$ (both $x^3-1$ and $x^5-1$ have only self-reciprocal factors).*
3. *Remarkably, among all `328` real cycles (`19` self-orthogonal CSS cycles total; `18` with even $K \in \{2,4,6,8\}$ and $d_{\mathrm{CSS}}=2$), **`3x+47` ($x_{\min} = 5, K = 7, S = 18$)** has valuation-parity word `1011100` generating the `[7,3,4]` simplex code $\mathcal{C}_{\mathrm{circ}} \subset \mathcal{C}_{\mathrm{circ}}^\perp = [7,4,3]$, making it the **unique** real cycle in $|d| \le 255$ yielding a true $d \ge 3$ quantum error-correcting CSS code — literally the **exact Steane `[[7, 1, 3]]` code**!* $\blacksquare$

**Table 4.1 — Famous & Notable Self-Orthogonal Real Cycles (`b1_oct == 0` identically; `k_co` = $\beta_1^{(2)}(\mathrm{Cl}_2(G_{\mathrm{cyc+oct}}))$):**

| Cycle ($x_{\min}$) | $(K, S)$ | $(k_{\mathrm{circ}}, h, c_{\mathrm{EA}})$ | LCD / SO | $d_{\mathrm{circ}}$ / $H(W)$ | $G_{\mathrm{cyc+oct}}$: $(|E|, k_{\mathrm{co}}, d_X, d_Z)$ | Steane Syn | Circulant CSS |
|---|:---:|:---:|:---:|:---:|:---:|---:|:---:|
| `3x-1` ($5$) | `(2, 3)` | `(2, 0, 2)` | `1 / 0` | `1 / 1.50` | `(1, 0, -, -)` | `0.00` | — |
| `3x-1` ($17$) | `(7, 11)` | `(7, 0, 7)` | `1 / 0` | `1 / 2.45` | `(12, 1, 1, 5)` | `1.71` | — |
| `3x+5` ($19$ / $23$) | `(3, 5)` | `(1,0,1)` / `(3,0,3)` | `1 / 0` | `3,1 / 1.00,1.81` | `(3, 0, -, -)` | `0.00 / 2.00` | — |
| `5x+1` ($1, 13, 17$) | `(2,5), (3,7)` | `(2,0,2), (1,0,1)` | `1 / 0` | `1,3 / 1.50,1.00` | `(1,0), (3,0)` | `0.00` | — |
| `3x-17` ($65$) | `(4, 6)` | `(1, 1, 0)` | `0 / 1` | `4 / 1.00` | `(5, 0, -, -)` | `0.00` | `[[4, 2, 2]]` |
| `3x-29` ($109$) | `(8, 12)` | `(4, 4, 0)` | `0 / 1` | `2 / 2.03` | `(22, 0, -, -)` | `1.00` | `[[8, 0, 2]]` |
| **`3x+47` ($5$)** | **`(7, 18)`** | **`(3, 3, 0)`** | **`0 / 1`** | **`4 / 0.54`** | **`(12, 2, 1, 4)`** | **`1.71`** | **`[[7, 1, 3]]` Steane!** |
| `3x+59` ($133$) | `(6, 10)` | `(1, 1, 0)` | `0 / 1` | `6 / 1.00` | `(6, 1, 1, 6)` | `0.00` | `[[6, 4, 2]]` |
| `3x+209` ($175$) | `(8, 14)` | `(1, 1, 0)` | `0 / 1` | `8 / 1.00` | `(10, 1, 1, 6)` | `0.00` | `[[8, 6, 2]]` |

**Table 4.2 — Stratified Real-Cycle (`328`) vs `5x` Matched $(K, S)$ Bridge (`1,640`) Statistics & Direct $d > 0$ vs $d < 0$ Split (`R4`):**

| Metric | All `3x+d`: Real / Br (`Wz, Pz`) | Near ($x_{\min}<|d|$) (`Wz, Pz`) | Asym ($x_{\min}\ge|d|$) (`Wz, Pz`) | $d>0$ vs $d<0$ Real (`z`) |
|---|:---:|:---:|:---:|:---:|
| $k_{\mathrm{circ}} / K$ | `0.8599 / 0.8558` (`+0.32, +0.42`) | `0.8296 / 0.8277` (`+0.10, +0.16`) | `0.8907 / 0.8842` (`+0.37, +0.40`) | `0.8502` vs `0.8844` (`-1.28`) |
| $\mathrm{hull} / K$ | `0.0620 / 0.0554` (`+0.93, +1.40`) | `0.0775 / 0.0699` (`+0.66, +1.05`) | `0.0463 / 0.0407` (`+0.68, +0.92`) | `0.0666` vs `0.0505` (`+1.16`) |
| $c_{\mathrm{EA}} / K$ | `0.7979 / 0.8004` (`-0.14, -0.21`) | `0.7521 / 0.7578` (`-0.21, -0.41`) | `0.8443 / 0.8435` (`+0.04, +0.04`) | `0.7837` vs `0.8339` (`-1.43`) |
| LCD rate | `0.6433 / 0.6567` (`-0.46, -0.88`) | `0.5636 / 0.5588` (`+0.11, +0.19`) | `0.7239 / 0.7558` (`-0.83, -1.85`) | `0.6170` vs `0.7097` (`-1.63`) |
| Self-Orth CSS rate | `0.0579 / 0.0530` (`+0.35, +0.45`) | `0.0909 / 0.0715` (`+0.80, +1.07`) | `0.0245 / 0.0344` (`-0.71, -0.83`) | `0.0723` vs `0.0215` (`+2.24`) |
| $k_{\mathrm{cyc+oct}} / K$ | `0.0647 / 0.0621` (`+0.60, +0.75`) | `0.0881 / 0.0858` (`+0.34, +0.41`) | `0.0411 / 0.0381` (`+0.65, +0.71`) | **`0.0781` vs `0.0310` (`+6.66`)** |
| Steane SynWt | `1.3486 / 1.3532` (`-0.13, -0.19`) | `1.2971 / 1.2909` (`+0.11, +0.20`) | `1.4008 / 1.4162` (`-0.37, -0.42`) | `1.3383` vs `1.3745` (`-0.55`) |
| $d_{\mathrm{circ}}/K$ ($K\le 24$) | `0.2605 / 0.2661` (`-0.33, -0.47`) | `0.3023 / 0.3027` (`-0.01, -0.02`) | `0.2236 / 0.2337` (`-0.49, -0.61`) | `0.2775` vs `0.2228` (`+1.72`) |
| $H_{\mathrm{circ}}/K$ ($K\le 24$) | `0.2584 / 0.2543` (`+0.46, +1.06`) | `0.2565 / 0.2510` (`+0.35, +0.79`) | `0.2602 / 0.2571` (`+0.30, +0.72`) | `0.2567` vs `0.2624` (`-0.35`) |

**Refutation R4 (`[R]`):** Every quantum/classical cycle code invariant collapses identically onto matched $(K, S)$ rational bridges across all `5` strata (`max |Welch z| = 0.93`, `max |Paired z| = 1.85` across `50` tests; $d>0$ `max |Wz|=0.76`, $d<0$ `max |Wz|=0.70`, asymptotic $x_{\min}\ge|d|$ `max |Wz|=0.83`). The sharp $d>0$ vs $d<0$ homological qubit split ($k_{\mathrm{cyc+oct}}/K$: `0.0781` vs `0.0310`, $z = +6.66$) is tracked identically by matched bridges (`0.0739` vs `0.0321`), reflecting purely the $(S/K - \log_2 3)$ step-size drift across the 1-octave threshold rather than integer cycle obstructions.

---

## 5. Gate-0 Synthesis & Structural Takeaway (`Elimination Filter Test 378`, `[H]`)

**Elimination Filter Test 378 closes at `0 / 378` Gate-0 survivors (`[H]`):**
1. **Schreier homological & HGP CSS codes** depend only on $\mathcal{G}_p(q, d)$ up to graph isomorphism, rendering `3x+1`, `3x-1`, `3x+5`, and `3x-5` strictly identical for all $p \ge 7$.
2. **Mod-$2^k$ Pauli stabilizer codes, Shor–Laflamme enumerators, and Rains shadows** obey exact mod-$2^k$ congruence blindness (`T6`) and mod-4 Type-II / degeneracy dichotomies (`T4, T5`), failing to separate `3x+1` from cycling `3x+65` and `3x+257`.
3. **Syndrome decoding & deep-hole trajectories** are exact uniform invariants of the Terras bijection (`T7`) and exact $\mathrm{Bern}(2/3)$ statistics on Haar valuation-parity streams (`R3`), while **real-cycle circulant & homological CSS codes** are statistically indistinguishable from matched $(K, S)$ rational bridges across every stratum (`R4`).

What endures from Continent 351 is a self-contained, exact algebraic theory of quantum error-correcting codes built from Collatz operators — anchored by the **eight proved theorems `T1–T8`**, **`218` zero-error Quantum MacWilliams / Rains certifications**, the **involutory chiral duality $G_k^2 = I$ of odd-Syracuse transfer matrices (`T3`)**, the **mod-4 Rains-shadow Type-II law (`T4`)**, and the **unique Steane `[[7, 1, 3]]` real cycle `3x+47` ($x_{\min}=5, K=7, S=18$)** — fully replayed in `3.06s` with `0` errors.

---

# Discrete Geometric Group Theory of Collatz Dynamics: Exact Gromov $\delta$-Hyperbolicity, CAT(0) Cube Complexes, & Combinatorial Dehn Isoperimetric Functions

## Executive Summary & Gate-0 Verdict

**Gate-0 Verdict: NEGATIVE (ELIMINATED as an arithmetic cycle-obstruction invariant).** `[R]`

We perform an exact, zero-floating-point-error geometric-group-theoretic investigation of Collatz and generalized affine Syracuse dynamics $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ across the 5-map control gauntlet (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `3x-5`), Abelian $p \mid d$ degenerations, random 4-regular expanders, and the complete canonical atlas of `339` primitive positive real cycles (`336` for $3x+d$ with odd $|d| \le 255$, $\gcd(C, 6|d|)=1$, $\max K=89, \max S=162$, plus `3` for $5x+1$) matched `5x` against `1,695` uniform primitive $(K, S)$ rational bridges (Steiner log-sum-exp certified to max error `3.553e-15`). All shortest-path metrics, four-point hyperbolicity integers $2\delta(G) \in \mathbb{Z}_{\ge 0}$, interval slim-triangle constants $\delta_{\triangle}^{\mathrm{int}}$, median-triple intersections, Gromov link-condition defects, $\mathbb{F}_2$-homological Horton minimum cycle bases, and 128-bit Baumslag–Solitar staircase identities are computed with exact integer arithmetic and deterministic self-checking assertions (`0` errors). `[C]`

Across all four pillars, **no Gromov $\delta$-hyperbolicity constant, normalized relative hyperbolicity $2\delta/D$, slim-triangle thinness, CAT(0) link-condition defect, median-graph pass rate, $\mathbb{F}_2$ Dehn filling area, or affine staircase area separates $3x+1$ from cycling $3x+d$ controls outside finite windows already embedding an explicit cycle of length $L \ge 4$ or finite-bit $2$-adic carry artifacts, nor separates real integer cycles from matched $(K, S)$ rational bridges in the asymptotic non-trivial regime $x_{\min} \ge |d|$.** `[R]` Conversely, the investigation proves **eight exact structural theorems**:
1. **Block-Decomposition Invariance & Cycle-Blindness of $\mathcal{T}_N^{(q,d)}$:** $2\delta(C_L) = 2\lfloor L/4 \rfloor - \mathbf{1}_{L \equiv 1 \bmod 4}$ and $\delta(G) = \max_{B \in \mathrm{Blocks}(G)} \delta(B)$, making $\delta(\mathcal{T}_N)$ identically $0$ on `3x+1`, `3x+5`, `3x-5`, and `5x+1` for $N \le 255$ (completely blind to $L \in \{2, 3\}$ real cycles) and jumping strictly upon embedding an explicit $L \ge 4$ cycle (`3x-1` $C_7$ at $N \ge 91$); `[P][R]`
2. **Schreier $d$-Isomorphism & Expander vs Flat-Torus Trichotomy:** $\mathcal{G}_p(q, d) \cong \mathcal{G}_p(q, 1)$ for all $p \nmid 2qd$ (`43/43` exact), tracking random 4-regular expanders ($\bar{\delta} = 0.7885$ vs `0.8045`), whereas Abelian $\mathcal{G}_p(3, 0)\setminus\{0\}$ is a locally CAT(0) flat 2-torus saturating the universal metric ceiling $2\delta/D = 1.000$ (`6/13` primes $p \ge 11$), and $\mathcal{G}_7(5, 1)$ collapses to a $0$-hyperbolic triangle-cactus ($\delta = 0, \delta_{\triangle}^{\mathrm{int}} = 0$) via the involution $5/2 \equiv -1 \pmod 7$; `[P][C]`
3. **Lagarias–Terras de Bruijn 5-Map Invariance:** $G_k^{\mathrm{dB}}(q, d)$ and its square have 100% map-invariant $D=k$, $2\delta$, $\delta_{\triangle}^{\mathrm{int}}$, $K_3 = 4$, $C_4 = 2^{k-1}+1$ ($k \ge 4$), and $B_{\mathrm{link}} = T_{\mathrm{link}}^{(2)} = 0$; `[P][C]`
4. **Exact Parity-Hypercube CAT(0) Obstruction for Terras Contraction Sets:** In parity coordinates $Q_k^{\mathrm{par}}$, $D_k^{\mathrm{par}}(q, d) = B_H(\mathbf{0}, W_{\max}(k, q))$ is 100% isometric in $Q_k$ (`0/72,771` defects at $k=9$) yet fails Gromov's Link Condition and medianness for every $W_{\max} \ge 2$ with exact empty-triangle count $T_{\mathrm{link}}^{(3)}(B_H(\mathbf{0}, r)) = \binom{k}{r+1}\binom{r+1}{3}$ (`14/14` exact, reaching `1,680` at $q=3, k=9$); `[P][C]`
5. **Refutation of the Binary-Hypercube `3x+1` Excess via $2$-Adic Carry Weight:** Apparent `3x+1` superiority in binary-integer slices $D_k^{\mathrm{bin}}(3, d) = d \cdot D_k^{\mathrm{bin}}(3, 1) \bmod 2^k$ is an exact $2$-adic carry artifact, falsified by cycling controls `3x+65` ($K=2$, vertex-identical to `3x+1` at $k=6$) and `3x+257` ($K=16$, vertex-identical at $k=6, 8$); `[P][R]`
6. **Exact Abelian Quadratic vs Expander $\mathbb{F}_2$ Dehn Filling:** On clean Abelian flat tori $X_{\square}(\mathcal{G}_p(3, 0)\setminus\{0\})$, $\dim H_1(X_{\square}; \mathbb{F}_2) \equiv 2$ (`p = 17, 19, 29, 31`) and $\mathrm{Area}_{\mathbb{F}_2}(2r+2s) = rs = \ell^2/16$ (certified up to $5\times 5$ at $p=61$), whereas non-Abelian $\mathcal{G}_p(3, 1)$ leaves $67.9\%$ of $H_1$ unfillable by $4$-cells at $p=31$ yet kills $100\%$ of $H_1$ by $L_{\mathrm{MCB}} = 6$; `[P][C]`
7. **Exact Metabelian Baumslag–Solitar Presentation & Weighted Staircase Identity:** $\Gamma_{q, d} = \langle a: 2x,\; b: qx+d \rangle \cong \mathbb{Z}[1/(2q)] \rtimes \mathbb{Z}^2$ is $d$-invariant for all $d \neq 0$, embeds both $BS(1, 2)$ and $BS(1, q)$ via $t = [a, b] = \tau_d$, and links the Böhm–Sontag cycle numerator directly to the exact weighted commutator-filling staircase:
   $$C(\mathbf{v}) - \frac{q^K - 1}{q - 1} = \sum_{(j, m) \in \mathrm{Stair}(\mathbf{v})} q^{K-1-j}\, 2^m, \qquad |\mathrm{Stair}(\mathbf{v})| = \sum_{j=0}^{K-1} A_j,$$
   with shift-mean identity $\operatorname{mean}_r \tilde{\mathcal{A}}_{\mathrm{stair}} \equiv \frac{K-1}{2K}$ and oscillation identity $\Delta\tilde{\mathcal{A}} \equiv \operatorname{Osc}_r(A_r/S - r/K)$; `[P][C]`
8. **Sharp Unit-Interval Hyperbolicity Bound & Real-Cycle Nullity:** Every cycle octave proximity graph $G_{\mathrm{oct}}(C)$ satisfies the sharpened bound $2\delta(G_{\mathrm{oct}}) \le 1$ ($\delta \le 1/2$, certified on `2,034/2,034` cycles and bridges, `0` violations), while all `7` geometric-group-theoretic invariants on $G_{\mathrm{cyc+oct}}$, $G_{2\mathrm{step}}$, and $\mathrm{Stair}(\mathbf{v})$ are completely null in $x_{\min} \ge |d|$ (`max |z_W| = 0.84, max |z_P| = 1.08`). `[P][R][C]`

---

## 1. Pillar 1 — Exact Gromov $\delta$-Hyperbolicity & Slim-Triangle Geometry

For a connected finite simple graph $(G, d)$, the exact four-point Gromov hyperbolicity integer is
$$2\delta(G) = \max_{u,v,w,x \in V} \bigl(S_1(u,v,w,x) - S_2(u,v,w,x)\bigr) \in \mathbb{Z}_{\ge 0},$$
where $S_1 \ge S_2 \ge S_3$ are the sorted pair sums $d(u,v)+d(w,x)$, $d(u,w)+d(v,x)$, $d(u,x)+d(v,w)$. For any 4-tuple with $a = d(u,v)+d(w,x) = S_1$, summing triangle inequalities gives $b + c \ge 2\max(d(u,v), d(w,x))$, hence $S_1 - S_2 \le \min(d(u,v), d(w,x)) \le D(G)$, yielding the universal ceiling $\bar{\delta}(G) := 2\delta(G)/D(G) \le 1$ and an exact lossless pruning criterion (verified against $O(n^4)$ brute force on all $p \le 47$ with `0` discrepancies). We also compute the exact basis-independent **interval slim-triangle constant** $\delta_{\triangle}^{\mathrm{int}}(G) = \max_{u,v,w} \max_{z \in I(u,v)} \min(d(z, I(u,w)), d(z, I(v,w)))$, where $I(u,v) = \{z : d(u,z)+d(z,v)=d(u,v)\}$. `[P][C]`

**Theorem 1.1 (Block-Decomposition Invariance, Exact Cycle Hyperbolicity, & $\mathcal{T}_N$ Blindness).** `[P]`
1. For any connected graph $G$, $\delta(G) = \max_{B \in \mathrm{Blocks}(G)} \delta(B)$ over its 2-connected blocks $B$. In particular, every tree has $\delta \equiv 0$, and every unicyclic component with cycle $C_L$ ($L \ge 3$) has exact hyperbolicity
   $$2\delta(C_L) = 2\lfloor L/4 \rfloor - \mathbf{1}_{L \equiv 1 \bmod 4}$$
   (certified for all $L = 3..40$ with `0` errors).
2. Consequently, on the truncated undirected Syracuse graph $\mathcal{T}_N^{(q, d)}$ (odd integers in $[1, N]$), $\delta(\mathcal{T}_N^{(q, d)}) = 0$ identically whenever no cycle of length $L \ge 4$ embeds inside $[1, N]$. Thus $\delta$ is **simultaneously tautological** (nonzero iff an explicit $L \ge 4$ cycle is already embedded) **and blind to $L \in \{2, 3\}$ real cycles**: `3x+1`, `3x+5` (embedding two $L=3$ cycles $\{19,31,49\}$ and $\{23,37,29\}$), `3x-5`, and `5x+1` (embedding $\{1,3\}, \{13,33,83\}, \{17,43,27\}$) all satisfy $2\delta(\mathcal{T}_N) \equiv 0$ across $N \in \{63, 127, 255\}$, while `3x-1` jumps to $2\delta = 2$ at $N \ge 91$ solely from its embedded $C_7$ (`17..91`). `[P][R][C]`

**Theorem 1.2 (Schreier $d$-Isomorphism, Involution Collapse at $p=7$, & de Bruijn 5-Map Invariance).** `[P]`
1. On $\mathbb{Z}/p\mathbb{Z}$ ($p \nmid 2q$), the Schreier graph $\mathcal{G}_p(q, d)$ with generators $f_0(x) = x/2$ and $f_1(x) = (qx+d)/2$ satisfies $\mathcal{G}_p(q, d) \cong \mathcal{G}_p(q, 1)$ via $x \mapsto dx \bmod p$ for every $p \nmid d$ (certified edge-by-edge on `43/43` pairs). Hence `3x+1, 3x-1, 3x+5, 3x-5` share identical $(D, 2\delta, \bar{\delta}, \delta_{\triangle}^{\mathrm{int}})$ at every prime $p \neq 5$.
2. When $p \mid d$, $0$ decouples and $\mathcal{G}_p(q, 0) \setminus \{0\}$ is the Abelian Cayley graph of $\langle 2^{-1}, q/2 \rangle \le \mathbb{F}_p^\times$ (a discrete flat 2-torus quotient $\mathbb{Z}^2 / \Lambda_p$), inflating diameter $D \sim \sqrt{p}$ and saturating the hard metric ceiling $2\delta / D = 1.000$ on `6/13` primes $p \ge 11$ (`19, 23, 31, 37, 59, 61`). At $p=5$, `3x±5` collapses into $K_4 \sqcup \{0\}$ ($D=1, 2\delta=0$).
3. At $p = 7$ for `5x+1`, $5/2 \equiv -1 \pmod 7$ makes $f_1(x) = -x+4$ an involution bridging the two $f_0$-triangles $\{1,2,4\}$ and $\{3,5,6\}$ by a single cut-edge $(1,3)$ plus pendant $(0,4)$, producing a 2-connected block-cactus of $K_3$'s with **exact $2\delta = 0$ and $\delta_{\triangle}^{\mathrm{int}} = 0$**.
4. The Lagarias–Terras mod-$2^k$ lift graph $G_k^{\mathrm{dB}}(q, d)$ is conjugated by the parity-vector bijection $\Phi_k^{(q,d)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0,1\}^k$ to the undirected binary de Bruijn graph $B_{\mathrm{und}}(2, k)\setminus\{\text{loops}\}$, forcing **exact 5-map invariance** of $G_k^{\mathrm{dB}}$ and $G_k^{\mathrm{dB}} \cup (G_k^{\mathrm{dB}})^2$ for all $k$. `[P][C]`

**Proof sketch of Theorems 1.1–1.2.** `[P]`
Splitting $G = G_1 \cup_{\{c\}} G_2$ at a cut-vertex $c$, any quadruple with $(3,1)$ vertices in $(G_1, G_2)$ shifts all three pair sums by $+d(x,c)$ (preserving $S_1 - S_2$), while a $(2,2)$ split forces $b = c = d(u,c)+d(v,c)+d(w,c)+d(x,c) \ge a$, giving $S_1 - S_2 = 0$; induction on the block-cut tree yields $\delta(G) = \max_B \delta(B)$. On $C_L$, maximizing $d(u,v)+d(w,x) - \max(b,c)$ places $u,w,v,x$ alternating around $C_L$ at spacings $\lfloor L/4\rfloor, \lceil L/4\rceil$, giving $2\lfloor L/4\rfloor - \mathbf{1}_{L\equiv 1\bmod 4}$. Scaling by $d \bmod p$ conjugates $f_0^{(q,1)}, f_1^{(q,1)}$ to $f_0^{(q,d)}, f_1^{(q,d)}$; for $p \mid d$, $f_0 f_1 = f_1 f_0 = (q/4)\cdot\mathrm{id}$ commutes on $\mathbb{F}_p^\times$. $\square$

| Prime $p$ | `3x+d` ($p\nmid d$): $D, 2\delta, \bar{\delta}, \delta_\triangle$ | `5x+1`: $D, 2\delta, \bar{\delta}, \delta_\triangle$ | Abelian $\mathcal{G}_p(3,0)\setminus\{0\}$: $nc, D, 2\delta, \bar{\delta}, \delta_\triangle$ | Rand 4-Reg (`20` trials): $\bar{D}, \overline{2\delta}, \bar{\delta}, \bar{\delta}_\triangle$ |
|---:|---|---|---|---|
| `5` | `3, 2, 0.667, 1` | *(5\|q deg.)* | `1, 1, 0, 0.000, 0` ($K_4$) | `1.00, 0.00, 0.000, 0.00` |
| `7` | `3, 2, 0.667, 1` | **`4, 0, 0.000, 0`** | `1, 2, 2, 1.000, 1` | `2.00, 2.00, 1.000, 1.00` |
| `11` / `13` | `3,2,.667,1` / `4,2,.500,2` | `3,2,.667,1` / `4,3,.750,2` | `1,3,2,.667,1` / `1,3,2,.667,1` | `3.00,2.00,.667,1.0` / `3.00,2.00,.667,1.0` |
| `19` / `23` | `4,4,1.00,2` / `4,4,1.00,2` | `4,3,.750,2` / `4,4,1.00,2` | `1,4,4,1.00,2` / `2,2,2,1.00,1` | `3.65,2.75,.746,1.65` / `3.95,3.50,.883,1.95` |
| `31` / `37` | `5,4,.800,2` / `5,4,.800,2` | `5,4,.800,2` / `5,4,.800,2` | `1,4,4,1.00,2` / **`1,6,6,1.00,3`** | `4.25,4.00,.950,2.00` / `4.75,4.00,.850,2.00` |
| `53` / `59` | `6,5,.833,3` / `6,4,.667,3` | `5,4,.800,2` / `6,4,.667,3` | `1,7,6,.857,3` / **`1,6,6,1.00,3`** | `5.05,4.00,.793,2.05` / `5.20,4.20,.807,2.20` |
| `61` | `6, 5, 0.833, 3` | `6, 5, 0.833, 3` | **`1, 8, 8, 1.000, 4`** | `5.15, 4.10, 0.797, 2.15` |
| **Mean ($p\ge 11$)** | **$\bar{\delta} = 0.7885$** | **$\bar{\delta} = 0.7756$** | **$\bar{\delta} = 0.8557$** (`6/13` hit `1.000`) | **$\bar{\delta} = 0.8045$** (tracks expander ceiling) |

| Family / Graph | `3x+1` | `3x-1` | `3x+5` | `3x-5` | `5x+1` |
|---|---|---|---|---|---|
| $G_k^{\mathrm{dB}}$ ($k=3..6$, 5-map inv.) | $D=3..6;\; 2\delta=2,2,4,5;\; \delta_\triangle=1,2,2,3$ | *(identical)* | *(identical)* | *(identical)* | *(identical)* |
| $G_k^{\mathrm{dB}} \cup (G_k^{\mathrm{dB}})^2$ ($k=3..6$) | $D=2,2,3,3;\; 2\delta=1,2,2,2;\; \delta_\triangle=1$ | *(identical)* | *(identical)* | *(identical)* | *(identical)* |
| Odd wrap $S_7$ / $S_7 \cup S_7^2$ ($n=64$) | `2d=0/1, D=22/11` | `2d=2/2, D=14/7` ($C_7$) | `2d=0/1, D=10/5` | `2d=1/1, D=19/10` | `2d=0/1, D=25/13` |
| Pure $\mathcal{T}_{63}$ / $\mathcal{T}_{127}$ / $\mathcal{T}_{255}$ | `2d = 0 / 0 / 0` | `2d = 0 / 2 / 2` ($C_7$) | `2d = 0 / 0 / 0` | `2d = 0 / 0 / 0` | `2d = 0 / 0 / 0` |
| $\mathcal{T}_{63}\cup\text{mod }16$ (`V=32, nc=1`) | `D=7, 2d=4 (.571)` | `D=7, 2d=4 (.571)` | `D=7, 2d=4 (.571)` | `D=7, 2d=4 (.571)` | `D=8, 2d=5 (.625)` |
| $\mathcal{T}_{255}\cup\text{mod }16$ (`V=128, nc=1`) | `D=11, 2d=6 (.545)` | `D=11, 2d=6 (.545)` | `D=12, 2d=6 (.500)` | `D=11, 2d=6 (.545)` | `D=10, 2d=7 (.700)` |

*(On shortcut-augmented $\mathcal{T}_N \cup \text{mod }16$, all four $3x+d$ maps collapse to identical $2\delta = 4$ at $N=63$ and $2\delta = 6$ at $N=255$, eliminating any Gate-0 separation.)* `[C][R]`

---

## 2. Pillar 2 — CAT(0) Cube Complexes, Gromov's Link Condition, Median Obstructions, & Terras Hypercube Slices

By **Chepoi's Theorem (2000)** and **Gromov's Link Condition (1987)**, a connected graph $G$ is the 1-skeleton of a globally CAT(0) cube complex iff $G$ is a **median graph** (every triple $\{u,v,w\}$ has a unique vertex $m \in I(u,v)\cap I(v,w)\cap I(u,w)$; we track $f_{\mathrm{med}}$, zero-median defect $f_0$, and multi-median defect $f_{\ge 2}$). Attaching 2-cubes to all induced 4-cycles $C_4$ and 3-cubes to all induced $Q_3$ forms the cubical complexes $X_{\square}^{(2)}(G)$ and $X_{\square}^{(3)}(G)$, which are **locally CAT(0)** iff at every vertex $v$ the link $\mathrm{lk}(v)$ has zero **bigons** ($B_{\mathrm{link}} = 0$, i.e., no $K_{2,3}$ corner sharing $\ge 2$ squares) and zero **empty triangles** ($T_{\mathrm{link}}^{(2)} = 0$ in $X_{\square}^{(2)}$, or $T_{\mathrm{link}}^{(3)} = 0$ in $X_{\square}^{(3)}$). `[P]`

**Theorem 2.1 (Exact Locally-CAT(0) Flat Tori, de Bruijn Flagness, & Sibling-Diamond Threshold).** `[P][C]`
1. *Abelian Flat 2-Tori:* Whenever $\mathcal{G}_p(3, 0)\setminus\{0\}$ has no multiplicative relation of $\ell_1$-length $\le 4$ other than $s_1 s_2 s_1^{-1} s_2^{-1} = 1$ (all tested primes $p \ge 17$ except $p=23$ where $2^3\cdot 3 \equiv 1$ induces $B_{\mathrm{link}}=66, T_{\mathrm{link}}^{(3)}=44$), $X_{\square}(\mathcal{G}_p(3, 0)\setminus\{0\})$ contains exactly $p-1$ commuting squares and satisfies **$B_{\mathrm{link}} = T_{\mathrm{link}}^{(2)} = T_{\mathrm{link}}^{(3)} = 0$** (exact locally CAT(0) Euclidean 2-torus!), while failing global medianness ($f_{\mathrm{med}} \in [0.571, 0.777]$) due to $\pi_1(T^2) = \mathbb{Z}^2 \neq 1$. Non-Abelian $\mathcal{G}_p(3, 1)$ is sparse in squares ($C_4 \le 8, Q_3 = 0$) with decaying $f_{\mathrm{med}}: 0.629 \to 0.320$ ($p=7 \to 61$) matching `5x+1` (`0.338`).
2. *Lagarias–Terras Lift:* $G_k^{\mathrm{dB}}$ ($k=3..6$) has 5-map-invariant $K_3 = 4$, $C_4 = 3, 9, 17, 33$ ($= 2^{k-1}+1$ for $k \ge 4$), $Q_3 = 0$, and $B_{\mathrm{link}} = T_{\mathrm{link}}^{(2)} = 0$ (local CAT(0) square links), while odd-cycle triangles depress $f_{\mathrm{med}}: 0.679 \to 0.384$.
3. *Backward-Tree Sibling-Diamond Cubulation:* Attaching a 2-step diamond square to every sibling pair in the valuation-capped backward tree $B_R^{(q, d)}(y_0)$ gives $\mathrm{lk}(y) \cong K_{k_V(y)}$ at every alive internal vertex: for $q=3, V=4$ ($k_V \le 2$) and $q=5, V \in \{6, 8\}$ ($k_V \le 2$), $T_{\mathrm{link}}^{(2)} = 0$ and **$f_{\mathrm{med}} = 1.0000$** (globally CAT(0)!); at $q=3, V=6$ ($k_V = 3$), every internal vertex acquires 1 empty link-triangle (`n=43, C4=21, T_link2=7, f_med=0.9994`, **100% identical across `3x+1, 3x-1, 3x+5, 3x-5`**). Natural arithmetic mod-16 cousin shortcuts similarly show zero separation (`f_med = 0.421..0.464`).

**Theorem 2.2 (Exact CAT(0) Link-Condition Obstruction for Parity-Hypercube Terras Contraction Sets).** `[P][C]`
Under $\Phi_k^{(q, d)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} Q_k^{\mathrm{par}} = \{0,1\}^k$, the Terras contraction set $D_k^{\mathrm{par}}(q, d) = \{\mathbf{p} \in \{0,1\}^k : q^{w(\mathbf{p})} < 2^k\}$ is the Hamming ball $B_H(\mathbf{0}, r)$ of radius $r = W_{\max}(k, q) = \lfloor k \log_q 2 \rfloor$, **100% $d$-invariant**. As an induced subgraph of $Q_k$:
1. $B_H(\mathbf{0}, r)$ is **100% triangle-free, $K_{2,3}$-free ($B_{\mathrm{link}} \equiv 0$), and 100% isometric in $Q_k$** (`0` metric distortions across all `14` $(q, k)$ pairs, up to `0/72,771` at $q=3, k=9$), with $f_{\ge 2} \equiv 0$.
2. For $r \le 1$, $B_H(\mathbf{0}, 1) = K_{1, k}$ is a globally CAT(0) star ($T_{\mathrm{link}}^{(3)} = 0, f_{\mathrm{med}} = 1$). For **every $2 \le r \le k-1$** (all $k \ge 4$ for $q=3$; all $k \ge 5$ for $q=5$), $D_k^{\mathrm{par}}$ **fails Gromov's Link Condition and medianness** with exact empty-triangle count
   $$T_{\mathrm{link}}^{(3)}\bigl(B_H(\mathbf{0}, r)\bigr) = \binom{k}{r+1}\binom{r+1}{3}$$
   (certified to exact integer equality on all `14/14` pairs, e.g. `1,680 = 1,680` at $q=3, k=9, r=5$).

**Proof sketch of Theorem 2.2.** `[P]`
Every induced subgraph of $Q_k$ inherits triangle-freeness and $K_{2,3}$-freeness ($B_{\mathrm{link}}=0$). Between any $u, v \in B_H(\mathbf{0}, r)$, flipping all `1->0` bits before `0->1` bits stays within weight $\le \max(w(u), w(v)) \le r$, proving exact isometry. A link-triangle at vertex $x$ of weight $w$ spans 3 edges to $x \oplus e_i, x \oplus e_j, x \oplus e_\ell$; its missing 3-cube antipode $z = x \oplus e_i \oplus e_j \oplus e_\ell$ exceeds weight $r$ iff all 3 edges ascend ($w = r - 2$ and $w(z) = r + 1$). Each of the $\binom{k}{r+1}$ missing weight-$(r+1)$ vertices $z$ creates an empty triangle at all $\binom{r+1}{3}$ weight-$(r-2)$ vertices beneath it, proving $T_{\mathrm{link}}^{(3)} = \binom{k}{r+1}\binom{r+1}{3}$ and destroying the unique hypercube majority $\mathrm{maj} = z \notin B_H(\mathbf{0}, r)$ ($f_0 > 0, f_{\ge 2} = 0$). $\square$

**Theorem 2.3 (Refutation of Binary-Hypercube `3x+1` Excess as a $2$-Adic Carry-Weight Artifact).** `[P][R][C]`
In standard binary-integer coordinates $Q_k^{\mathrm{bin}}$ ($n \leftrightarrow \mathrm{bin}_k(n) \in \{0,1\}^k$), $D_k^{\mathrm{bin}}(q, d) = d \cdot D_k^{\mathrm{bin}}(q, 1) \bmod 2^k$ is genuinely $d$-dependent because multiplication by $d \bmod 2^k$ propagates binary carries and is not an automorphism of $Q_k^{\mathrm{bin}}$. At $k=5..9$, `3x+1` exhibits systematically more edges, $C_4$'s, $Q_3$'s, lower $T_{\mathrm{link}}^{(3)}$, and higher $f_{\mathrm{med}}$ than `3x-1`, `3x+5`, and `3x-5` (`k=9`: $|E|=1412$ vs `1382/1367/1362`, $f_{\mathrm{med}} = 0.8646$ vs `0.8337/0.8209/0.8098`). **Gate-0 Refutation `[R]`:** Because $D_k^{\mathrm{bin}}(q, d)$ depends strictly on $d \bmod 2^k$, EVERY cycling map with $d \equiv 1 \pmod{2^k}$ produces a **vertex-for-vertex identical** hypercube slice to `3x+1`—certified on cycling `3x+65` ($K=2$ cycle at $x_0=5$, identical at $k=6$) and cycling `3x+257` ($K=16$ cycle at $x_0=1$, identical at $k=6$ and $k=8$)! Moreover, cycling `3x-7` beats `3x+1` on both $T_{\mathrm{link}}^{(3)}$ (`25` vs `31`) and $f_{\mathrm{med}}$ (`0.8959` vs `0.8922`) at $k=6$, while level sets $S_{k, \lfloor k/2 \rfloor}^{\mathrm{bin}}$ show erratic $d$-ordering (`3x+5` beats `3x+1` at $k=8,9$: `0.8577` vs `0.7970`). Thus binary-hypercube CAT(0) variation measures $2$-adic carry scrambling of $d^{-1} \bmod 2^k$, **not** cycle obstruction. `[P][R][C]`

| Hypercube Slice (`k=6..9`, $Q_k^{\mathrm{par}}$ & $Q_k^{\mathrm{bin}}$) | $|V|$ | $|E|$ | $C_4$ | $Q_3$ | $T_{\mathrm{link}}^{(3)}$ (th.) | Iso. Def. | $f_{\mathrm{med}}$ | $f_0$ | $f_{\ge 2}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $D_6^{\mathrm{par}}(3, d)$ (`r=3`, all $3x+d$) | 42 | 96 | 75 | 20 | **60** (`60`) | `0.0000` | `0.9713` | `0.0287` | `0.0000` |
| $D_8^{\mathrm{par}}(3, d)$ / $D_9^{\mathrm{par}}(3, d)$ (`r=5`) | 219 / 382 | 792 / 1467 | 1176 / 2304 | 896 / 1848 | **560** / **1680** | `0.0000` | `.9678` / `.9643` | `.0322` / `.0357` | `0.0000` |
| $D_9^{\mathrm{par}}(5, 1)$ (`r=3`) | 130 | 333 | 288 | 84 | **504** (`504`) | `0.0000` | `0.9859` | `0.0141` | `0.0000` |
| $D_6^{\mathrm{bin}}(3, 1)$ $\equiv$ **cycling `3x+65, 3x+257`** | 42 | **92** | **66** | **15** | **31** | `0.0197` | `0.8922` | `0.0940` | `0.0139` |
| $D_6^{\mathrm{bin}}(3, -7)$ (cycling beats `3x+1`!) | 42 | 89 | 62 | 15 | **25** | `0.0453` | **`0.8959`** | `0.0910` | `0.0131` |
| $D_8^{\mathrm{bin}}(3, 1)$ $\equiv$ **cycling $D_8^{\mathrm{bin}}(3, +257)$** | 219 | **778** | **1111** | **787** | **439** | `0.0014` | **`0.9232`** | `0.0741` | `0.0027` |
| $D_8^{\mathrm{bin}}(3, +65)$ / $(3, +17)$ / $(3, -7)$ | 219 | 774 / 770 / 770 | 1089 / 1079 / 1076 | 746 / 730 / 728 | 500 / 513 / 503 | `.0019/.0056` | `.9186/.9147/.9097` | `.078..086` | `.004` |
| $D_8^{\mathrm{bin}}(3, -1)$ / $(3, +5)$ / $(3, -5)$ | 219 | 771 / 768 / 767 | 1076 / 1053 / 1049 | 720 / 676 / 656 | 509 / 536 / 565 | `.0022/.0021` | `.9106/.9054/.9018` | `.0851..0939` | `.0043` |
| $D_9^{\mathrm{bin}}(3, 1)$ vs `3x-1` / `3x+5` / `3x-5` | 382 | 1412 vs 1382..1362 | 2062 vs 1912..1809 | 1458 vs 1193..1032 | 1041 vs 1229..1265 | `.0053` vs `.0097` | `.8646` vs `.834..810` | `.1279` vs `.176` | `.0075` |
| $D_9^{\mathrm{bin}}(5, 1)$ (`6` comps, giant `125`) | 130 | 217 | 82 | 7 | 41 | `0.3764` | `0.6665` | `0.2958` | `0.0378` |

| Schreier / Lift / Backward Complex | $K_3$ | $C_4$ | $Q_3$ | $B_{\mathrm{link}}$ | $T_{\mathrm{link}}^{(2)}$ | $T_{\mathrm{link}}^{(3)}$ | $f_{\mathrm{med}}$ | CAT(0) Status |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| $\mathcal{G}_{17}(3, d)$ / $\mathcal{G}_{41}(3, d)$ / $\mathcal{G}_{61}(3, d)$ ($p\nmid d$) | `4 / 4 / 4` | `6 / 8 / 8` | `0` | `0 / 0 / 0` | `0 / 0 / 0` | `0 / 0 / 0` | `.484 / .392 / .320` | Non-median ($K_3$ + cycles) |
| Abelian $\mathcal{G}_{17}, \mathcal{G}_{37}, \mathcal{G}_{61}(3, 0)\setminus\{0\}$ | `0 / 0 / 0` | `16 / 36 / 60` | `0` | **`0 / 0 / 0`** | **`0 / 0 / 0`** | **`0 / 0 / 0`** | `.571 / .716 / .777` | **Exact locally CAT(0) 2-torus** |
| Abelian $\mathcal{G}_{23}(3, 0)\setminus\{0\}$ (`2` comps, $2^3\cdot 3\equiv 1$) | `0` | `44` | `0` | `66` | `44` | `44` | `0.5333` | Fails link cond. (len-4 rel.) |
| $G_3^{\mathrm{dB}} / G_4^{\mathrm{dB}} / G_5^{\mathrm{dB}} / G_6^{\mathrm{dB}}$ (5-map inv.) | `4` all | `3 / 9 / 17 / 33` | `0` | **`0` all** | **`0` all** | **`0` all** | `.679/.579/.486/.384` | Locally CAT(0) squares, non-med |
| Sibling-Diamond $B_3^{\diamond}$ (`3x+d`, $V=4$ vs $V=6$) | `0 / 0` | `3..6` / `21` | `0` | `0 / 0` | **`0` / `7`** | **`0` / `7`** | **`1.0000` / `.9994`** | **Globally CAT(0)** ($V=4$) vs non-flag |
| Sibling-Diamond $B_3^{\diamond}$ (`5x+1`, $V=6$ & $V=8$) | `0 / 0` | `2` / `7` | `0` | `0 / 0` | **`0` / `0`** | **`0` / `0`** | **`1.0000` / `1.0000`** | **Globally CAT(0)** ($k_V \le 2$) |

---

## 3. Pillar 3 — Combinatorial Dehn Isoperimetric Functions & Affine Metabelian Filling

On a finite Schreier graph $G = \mathcal{G}_p(q, d)$ with Betti number $b_1(G) = m - n + c$, attaching all simple cycles of length $\le L_0$ as 2-cells gives a 2-complex $X_{L_0}(G)$ with exact unfillable homology $\dim H_1(X_{L_0}; \mathbb{F}_2) = b_1(G) - \operatorname{rank}_{\mathbb{F}_2}(\partial \mathcal{F}_{L_0})$. By **Horton's Theorem (1987)**, the exact minimum perimeter $L_{\mathrm{MCB}}$ achieving $H_1(X_{L_0}; \mathbb{F}_2) = 0$ is the maximum cycle length in a minimum cycle basis (MCB). `[P][C]`

**Theorem 3.1 (Abelian Quadratic Torus vs Expander $\mathbb{F}_2$ Dehn Dichotomy on $X_p(q, d)$).** `[P][C]`
1. *Non-Abelian Schreier Expanders ($p \in \{7..31\}, p \nmid d$):* By Theorem 1.2, `3x+1, 3x-1, 3x+5, 3x-5` have identical $\mathbb{F}_2$-homology and Dehn filling profiles (`b1 = p - 3`). Attaching 4-cells leaves linearly growing unfillable homology $\dim H_1(X_4; \mathbb{F}_2): 0 \to 19$ (`67.9%` unfillable at $p=31$), while attaching cycles of length $\le 6$ kills **100%** of $H_1$ for all $p \le 31$ ($L_{\mathrm{MCB}} \le 6$). Exact MCB filling area $\mathrm{Area}_{\mathrm{MCB}}(\gamma)$ across all Horton fundamental cycles grows linearly with perimeter (`p=31`: mean `1.3, 4.8, 7.0, 7.9, 8.7, 10.6` for $\ell = 5..10$).
2. *Abelian Flat 2-Tori ($p \mid d$):* On clean primes ($p \in \{17, 19, 29, 31, 61\}$), the pure square 2-complex $X_{\square}(\mathcal{G}_p(3, 0)\setminus\{0\})$ has $\dim \ker \partial_2 = 1$ (closed orientable surface class $\sum f_x = 0$) and exact torus homology **$\dim H_1(X_{\square}; \mathbb{F}_2) = 2$** (at $p=19$, the length-3 meridian $(3/2)^3 \equiv 1 \pmod{19}$ collapses $H_1(X_4)$ from `2` to `1`). Consequently every contractible loop has a unique filling up to complement, obeying the **exact Euclidean quadratic Dehn function** $\mathrm{Area}_{\mathbb{F}_2}(2r+2s) = r \cdot s = \ell^2/16$ (certified on $\mathcal{G}_{61}(3, 0)\setminus\{0\}$ from $1\times 1$ up to $5\times 5$, $\ell=20 \implies \mathrm{Area}=25$).

| Prime $p$ | `3x+d` ($p\nmid d$): $b_1, C_{\le 4}, H_1(X_4), H_1(X_6), L_{\mathrm{MCB}}, W_{\mathrm{MCB}}$ | `5x+1`: $b_1, H_1(X_4), H_1(X_6), L_{\mathrm{MCB}}$ | Abelian $\mathcal{G}_p(3,0)\setminus\{0\}$: $b_1, C_4, H_1(X_{\square}), H_1(X_4), L_{\mathrm{MCB}}$ |
|---:|---|---|---|
| `7` | `4, 5, 0, 0, 4, 13` | `2, 0, 0, 3` | `7, 15, 1, 0, 3` |
| `11` / `13` | `8, 7, 2, 0, 5, 31` / `10, 10, 3, 0, 5, 40` | `8, 2, 0, 5` / `10, 2, 0, 5` | `11, 30, 0, 0, 4` / `13, 27, 0, 0, 4` |
| `17` / `19` | `14, 10, 4, 0, 6, 57` / `16, 14, 5, 0, 6, 63` | `14, 6, 0, 5` / `16, 8, 0, 5` | `17, 16, 2, 2, 6` / `19, 18, 2, 1, 7` |
| `23` / `29` | `20, 10, 11, 0, 6, 92` / `26, 11, 16, 0, 6, 119` | `20, 11, 0, 6` / `26, 13, 0, 6` | `24, 44, 2, 2, 5` / `29, 28, 2, 2, 7` |
| `31` | `28, 12, 19, 0, 6, 131` | `28, 18, 0, 6` | `31, 30, 2, 2, 8` |

**Theorem 3.2 (Exact Metabelian Baumslag–Solitar Presentation & Weighted Staircase Area Identity).** `[P][C]`
Let $\Gamma_{q, d} = \langle a, b \rangle \le \mathrm{Aff}(\mathbb{Q})$ with $a(x) = 2x$ and $b(x) = qx + d$ ($q \ge 3$ odd, $d \neq 0$).
1. *Exact $d$-Invariant Metabelian Structure:* Conjugation by $x \mapsto dx$ yields $\Gamma_{q, d} \cong \Gamma_{q, 1} = \mathbb{Z}[1/(2q)] \rtimes \mathbb{Z}^2$ for every $d \neq 0$ (vs Abelian $\Gamma_{q, 0} \cong \mathbb{Z}^2$). Putting $t := [a, b] = a b a^{-1} b^{-1} = \tau_d: x \mapsto x + d$ and $u := [a, b^2] = \tau_{(q+1)d}$, $\Gamma_{q, d}$ satisfies the length-16 metabelian relator $[[a, b], [a, b^2]] = \mathrm{id}$, embeds **both** Baumslag–Solitar subgroups $BS(1, 2): a t a^{-1} = t^2$ and $BS(1, q): b t b^{-1} = t^q$, and obeys the elementary commutator swap $b a^{-1} = a^{-1} t b$ (all certified in exact rational arithmetic across all 5 maps).
2. *Exact Baumslag–Solitar Weighted Staircase Area Identity:* For any valuation vector $\mathbf{v} = (v_0, \dots, v_{K-1}) \in \mathbb{Z}_{\ge 1}^K$ with partial sums $A_j = \sum_{i<j} v_i$ ($A_0 = 0, A_K = S$), rewriting the Collatz cycle word $W(\mathbf{v}) = a^{-v_{K-1}} b \cdots a^{-v_0} b$ into normal form $W(\mathbf{v}) = \tau_{\Delta} \cdot a^{-S} b^K$ requires **exactly** $\mathcal{A}_{\mathrm{grid}}(\mathbf{v}) = \sum_{j=0}^{K-1} A_j = \sum_{i=0}^{K-1}(K-1-i)v_i$ elementary $(b, a^{-1})$ commutator swaps—forming the Young/staircase region $\mathrm{Stair}(\mathbf{v}) = \{(j, m) : 0 \le j < K, 0 \le m < A_j\}$—and each swap cell $(j, m)$ contributes the exact Baumslag–Solitar conjugation weight $q^{K-1-j} 2^m$ to the Böhm–Sontag cycle numerator $C(\mathbf{v}) = \sum_{j=0}^{K-1} q^{K-1-j} 2^{A_j}$:
   $$C(\mathbf{v}) - \frac{q^K - 1}{q - 1} = \sum_{(j, m) \in \mathrm{Stair}(\mathbf{v})} q^{K-1-j}\, 2^m.$$
   (Certified to exact 128-bit equality on `335/339` real cycles fitting `uint128` and to `< 1e-13` log-precision on the remaining `4`.)
3. *Exact Cyclic-Shift Laws:* Under cyclic shifts $\mathbf{v}^{(r)}_j = v_{(j+r)\bmod K}$, the normalized unweighted staircase area $\tilde{\mathcal{A}}_{\mathrm{stair}}(\mathbf{v}) = \mathcal{A}_{\mathrm{grid}}(\mathbf{v})/(KS)$ satisfies exact topological mean constancy and oscillation duality:
   $$\operatorname{mean}_{r \in \mathbb{Z}/K\mathbb{Z}} \tilde{\mathcal{A}}_{\mathrm{stair}}(\mathbf{v}^{(r)}) \equiv \frac{K - 1}{2K}, \qquad \mathcal{A}_{\mathrm{grid}}(\mathbf{v}^{(r)}) - \mathcal{A}_{\mathrm{grid}}(\mathbf{v}^{(0)}) = r S - K A_r, \qquad \Delta\tilde{\mathcal{A}}(\mathbf{v}) = \operatorname{Osc}_{r}\!\left(\frac{A_r}{S} - \frac{r}{K}\right).$$

**Proof sketch of Theorem 3.2.** `[P]`
Direct composition yields $[a, b](x) = x + d$, $a\tau_d a^{-1}(x) = x + 2d$, $b\tau_d b^{-1}(x) = x + qd$, and $(b a^{-1})(x) = \frac{q}{2}x + d = (a^{-1}\tau_d b)(x)$. Comparing $W(\mathbf{v})(x) = \frac{q^K}{2^S} x + \frac{d}{2^S} C(\mathbf{v})$ with $(a^{-S} b^K)(x) = \frac{q^K}{2^S} x + \frac{d}{2^S}\frac{q^K-1}{q-1}$ yields $\Delta = \frac{d}{2^S}(C(\mathbf{v}) - \frac{q^K-1}{q-1})$, and expanding $2^{A_j} - 1 = \sum_{m=0}^{A_j-1} 2^m$ identifies each term with cell $(j, m) \in \mathrm{Stair}(\mathbf{v})$. Shifting $\mathbf{v}$ by $+1$ increments every $v_i$ ($i \ge 1$) weight by $+1$ and drops $v_0$'s weight by $K-1$, giving $\mathcal{A}_{\mathrm{grid}}(\mathbf{v}^{(r+1)}) - \mathcal{A}_{\mathrm{grid}}(\mathbf{v}^{(r)}) = S - K v_r$; telescoping yields $rS - K A_r$, and summing weights over all $K$ shifts gives $S \cdot \frac{K(K-1)}{2}$. $\square$

| Discrete Dehn / Staircase Benchmark | Perimeter $\ell$ or $(K, S)$ | Exact Area / $\mathcal{A}_{\mathrm{grid}}$ | Quadratic $\ell^2/16$ or $\tilde{\mathcal{A}}_{\min}$ | Ratio / Mean / Osc | Certification |
|---|---:|---:|---:|---:|---|
| Abelian Torus $X_{\square}(\mathcal{G}_{61}(3,0)\setminus\{0\})$: $2\times 2$ / $3\times 3$ | `8` / `12` | **`4`** / **`9`** | `4.00` / `9.00` | `1.000` / `1.000` | Exact $\mathbb{F}_2$ ($\dim\ker\partial_2=1$) |
| Abelian Torus $X_{\square}(\mathcal{G}_{61}(3,0)\setminus\{0\})$: $4\times 4$ / $5\times 5$ | `16` / `20` | **`16`** / **`25`** | `16.00` / `25.00` | `1.000` / `1.000` | Exact $\mathbb{F}_2$ quadratic Dehn |
| Expander $\mathcal{G}_{31}(3, 1)$ MCB filling ($\ell=6, 8, 10$) | `6` / `8` / `10` | avg `4.8` / `7.9` / `10.6` | max `16` / `19` / `13` | linear ($\le b_1=28$) | All BFS fund. cycles |
| Canonical Cycle `3x-1` ($x_{\min}=17$) | `(7, 11)` | `24` | $\tilde{\mathcal{A}}_{\min}=0.3117$ | mean `.4286`, osc `.2208` | 128-bit BS-staircase exact |
| Canonical Cycle `3x+5` ($x_{\min}=187$) | `(17, 27)` | `175` | $\tilde{\mathcal{A}}_{\min}=0.3813$ | mean `.4706`, osc `.1438` | 128-bit BS-staircase exact |
| Canonical Cycle `3x+23` ($x_{\min}=41$) | `(26, 43)` | `466` | $\tilde{\mathcal{A}}_{\min}=0.4168$ | mean `.4808`, osc `.1279` | 128-bit BS-staircase exact |
| Canonical Cycle `5x+1` ($x_{\min}=13$ / `17`) | `(3, 7)` / `(3, 7)` | `3` / `5` | `.1429` / `.2381` | mean `.3333`, osc `.381/.191` | 128-bit BS-staircase exact |

---

## 4. Pillar 4 — Complete Real-Cycle Gromov, CAT(0), & Staircase-Dehn Atlas (`339` Cycles vs `1,695` Bridges)

We enumerate all `339` canonical primitive positive real cycles (`336` for $3x+d$, odd $|d| \le 255$, $\gcd(C, 6|d|) = 1$, $\max K = 89, \max S = 162$; plus `3` for `5x+1`) and match each `5x` with uniform primitive $(K, S)$ rational bridges (`1,695` bridges; Steiner log-sum-exp certified to `3.553e-15` max error). For every cycle and bridge (`2,034` objects) with $y_j = \log_2 x_j$, we construct three graphs: the **octave proximity graph** $G_{\mathrm{oct}}$ ($|y_i - y_j| \le 1$), the **cyclic-plus-octave graph** $G_{\mathrm{cyc+oct}} = C_K \cup G_{\mathrm{oct}}$, and the **2-step band graph** $G_{2\mathrm{step}} = C_K \cup C_K^2 \cup G_{\mathrm{oct}}$. `[C]`

**Theorem 4.1 (Sharp Unit-Interval Hyperbolicity Bound on $G_{\mathrm{oct}}(C)$).** `[P][C]`
Because $G_{\mathrm{oct}}(C)$ is a **unit-interval graph** on $\{y_0, \dots, y_{K-1}\} \subset \mathbb{R}$, every connected component satisfies not merely the chordal bound $\delta \le 1$, but the **sharp bound $2\delta(G_{\mathrm{oct}}(C)) \le 1$ ($\delta \le 1/2$) unconditionally**.

**Proof.** `[P]`
Let $y_u \le y_v \le y_w \le y_x$ in one connected component, and let $u = p_0 < p_1 < \dots < p_r = x$ ($r = d(u, x)$) be the greedy-rightmost shortest path where each $p_{i+1}$ is the rightmost vertex within $\le 1$ of $p_i$. By induction, $p_i$ is the rightmost vertex reachable from $u$ in $\le i$ steps. Letting $p_{k-1} < v \le p_k$ and $p_{\ell-1} < w \le p_\ell$ gives exact distances $d(u, v) = k$, $d(u, w) = \ell$, and monotonicity bounds $d(v, w) \ge \ell - k$, $d(v, x) \ge r - k$. Moreover $v$ is adjacent to $p_k$ (since $p_k - v < p_k - p_{k-1} \le 1$) and $w$ is adjacent to $p_{\ell-1}$, yielding $d(v, x) \le r - k + 1$ and $d(v, w) \le \ell - k + 1$. Hence $a = d(u,v)+d(w,x) \le d(u,w)+d(v,x) = b$, while
$$b = d(u, w) + d(v, x) \le \ell + (r - k + 1) \le d(u, x) + d(v, w) + 1 = c + 1,$$
$$c = d(u, x) + d(v, w) \le r + (\ell - k + 1) \le d(u, w) + d(v, x) + 1 = b + 1.$$
Thus $S_1 - S_2 = |b - c| \le 1$, proving $2\delta(G_{\mathrm{oct}}) \le 1$. $\square$

*Certification:* On all `2,034/2,034` cycles and bridges, **`0` violations** occur (`339` real cycles: `95` with $2\delta=0$, `244` with $2\delta=1$; `1,695` bridges: `465` with $2\delta=0$, `1,230` with $2\delta=1$). `[C]`

For all `316` non-degenerate ($K \ge 3$) real cycles vs `1,580` matched bridges, we compute 7 exact invariants: (i) $2\delta/D$ on $G_{\mathrm{cyc+oct}}$, (ii) geodesic chord compression ratio $\rho_{\mathrm{chord}} = D(G_{\mathrm{cyc+oct}})/\lfloor K/2 \rfloor$, (iii) median pass rate $f_{\mathrm{med}}(G_{\mathrm{cyc+oct}})$, (iv) per-vertex CAT(0) link defect $(B_{\mathrm{link}}+T_{\mathrm{link}}^{(2)})/K$, (v) $2\delta/D$ on $G_{2\mathrm{step}}$, (vi) cyclic-min staircase area $\tilde{\mathcal{A}}_{\min}(\mathbf{v})$, and (vii) staircase oscillation $\Delta\tilde{\mathcal{A}}(\mathbf{v})$:

| Stratum ($K \ge 3$, real / bridges) | $\bar{\delta}_{\mathrm{cyc+oct}}$ (W / P $z$) | $\rho_{\mathrm{chord}}$ (W / P $z$) | $f_{\mathrm{med}}$ (W / P $z$) | $\mathrm{Link}/K$ (W / P $z$) | $\bar{\delta}_{2\mathrm{step}}$ (W / P $z$) | $\tilde{\mathcal{A}}_{\min}$ (W / P $z$) | $\Delta\tilde{\mathcal{A}}$ (W / P $z$) |
|---|---:|---:|---:|---:|---:|---:|---:|
| All `3x+d` (`314` / `1570`) | .541/.545 (-0.25/-0.36) | .596/.592 (+0.28/+0.58) | .394/.387 (+0.62/+0.92) | .201/.218 (-0.61/-0.80) | .589/.594 (-0.21/-0.39) | .353/.357 (-1.08/-2.35) | .174/.169 (+1.40/+1.67) |
| `d > 0` (`222` / `1110`) | .545/.554 (-0.46/-0.66) | .607/.597 (+0.50/+1.16) | .411/.399 (+0.84/+1.34) | .258/.285 (-0.66/-0.85) | .578/.577 (+0.01/+0.03) | .349/.355 (-1.06/-2.38) | .182/.173 (+1.55/+1.87) |
| `d < 0` (`92` / `460`) | .532/.524 (+0.25/+0.32) | .570/.580 (-0.39/-0.63) | .354/.359 (-0.30/-0.35) | .062/.058 (+0.19/+0.26) | .617/.633 (-0.43/-0.52) | .363/.364 (-0.25/-0.47) | .157/.157 (-0.03/-0.03) |
| `x_min < |d|` (`152` / `760`) | .527/.554 (-1.15/-1.79) | .613/.596 (+0.68/+1.89) | .416/.400 (+0.87/+1.70) | .332/.374 (-0.78/-0.98) | .554/.561 (-0.25/-0.64) | .346/.353 (-1.04/-2.44) | .188/.177 (+1.53/+1.86) |
| **`x_min >= |d|` (`162` / `810`)** | **.555/.538 (+0.84/+1.08)** | **.580/.588 (-0.40/-0.66)** | **.374/.375 (-0.08/-0.09)** | **.077/.072 (+0.29/+0.37)** | **.622/.624 (-0.05/-0.08)** | **.360/.362 (-0.40/-0.77)** | **.162/.161 (+0.33/+0.37)** |
| `x_min >= |d|, d>0` (`70` / `350`) | .586/.555 (+1.01/+1.30) | .593/.599 (-0.17/-0.30) | .401/.397 (+0.18/+0.21) | .097/.089 (+0.22/+0.28) | .630/.612 (+0.38/+0.91) | .356/.358 (-0.31/-0.60) | .169/.165 (+0.47/+0.54) |
| `x_min >= |d|, d<0` (`92` / `460`) | .532/.524 (+0.25/+0.32) | .570/.580 (-0.39/-0.63) | .354/.359 (-0.30/-0.35) | .062/.058 (+0.19/+0.26) | .617/.633 (-0.43/-0.52) | .363/.364 (-0.25/-0.47) | .157/.157 (-0.03/-0.03) |
| `5x+1` (`2` / `10`) | .000/.000 (+0.00/+0.00) | 1.00/1.00 (+0.00/+0.00) | .000/.000 (+0.00/+0.00) | .000/.000 (+0.00/+0.00) | .000/.000 (+0.00/+0.00) | .190/.219 (-0.57/-1.00) | .286/.233 (+0.53/+1.00) |

*Notable Large Cycles:* Even on the longest canonical cycles—`3x+253` ($K=89, S=162$, $x_{\min}=13$: $\rho_{\mathrm{chord}}=0.182$, $5.5\times$ diameter collapse, $\bar{\delta}_{\mathrm{cyc+oct}}=0.375$, $f_{\mathrm{med}}=0.3619$, $\tilde{\mathcal{A}}_{\min}=0.4420, \Delta\tilde{\mathcal{A}}=0.0956$) and `3x+125` ($K=74, S=118$, $x_{\min}=899 \ge |d|$: $\rho_{\mathrm{chord}}=0.135$, $\bar{\delta}=0.600, f_{\mathrm{med}}=0.3399, \tilde{\mathcal{A}}_{\min}=0.4593$)—every geometric-group-theoretic observable matches uniform $(K, S)$ rational bridges seamlessly (`max |z_W| = 0.84, max |z_P| = 1.08` across all `7` invariants in $x_{\min} \ge |d|$). `[C][R]`

---

## 5. Synthesis, Refutations, & Structural Classification

| Geometric-Group-Theoretic Invariant | Exact Mathematical Status | `3x+1` vs `5x+1` | `3x+1` vs Cycling `3x+d` | Gate-0 Disposition |
|---|---|---|---|---|
| Truncated $\mathcal{T}_N$ Gromov $2\delta$ | Proved Block Invariance + $2\delta(C_L)$ `[P]` | Identical `0` (`N<=255`) | Tautological ($L\ge 4$) & blind to $L\le 3$ | **ELIMINATED** `[R]` |
| Schreier $\mathcal{G}_p(q, d)$ $2\delta, \bar{\delta}, \delta_\triangle$ | Proved $d$-isomorphism + Abelian flat torus `[P]` | Indistinguishable (`.789` vs `.776`; $p=7$ cactus) | Identically $d$-invariant (`43/43` exact) | **ELIMINATED** `[R]` |
| Mod-$2^k$ $G_k^{\mathrm{dB}}$ & $\mathcal{T}_N \cup \text{mod }16$ | Proved de Bruijn 5-map invariance `[P]` | Identical on $G_k^{\mathrm{dB}}$; `2d=6` vs `7` on $\mathcal{T}_{255}$ | Identically $d$-invariant (`0` diff on $G_k^{\mathrm{dB}}$) | **ELIMINATED** `[R]` |
| CAT(0) Link / Median on $\mathcal{G}_p$, $G_k^{\mathrm{dB}}$, $B_R^{\diamond}$ | Proved flat torus CAT(0) + $V=4$ vs $6$ threshold `[P]` | $k_V \le 2$ CAT(0) at $V\le 8$ vs $V\le 4$ | Identically $d$-invariant (`43/43`, `f_med=.9994`) | **ELIMINATED** `[R]` |
| Parity-Hypercube Terras $D_k^{\mathrm{par}}(q, d)$ | Proved $T_{\mathrm{link}}^{(3)}=\binom{k}{r+1}\binom{r+1}{3}$ `[P]` | Radius $W_{\max}(k,3)$ vs $W_{\max}(k,5)$ | Identically $d$-invariant (`14/14` exact) | **ELIMINATED** `[R]` |
| Binary-Hypercube Terras $D_k^{\mathrm{bin}}(q, d)$ | **REFUTED** as $2$-adic carry artifact `[P][R]` | Disconnected ($r=3$) vs connected ($r=5$) | Cycling `3x+65, 3x+257` vertex-identical to `3x+1` | **REFUTED / ELIMINATED** `[R]` |
| Schreier $X_p(q, d)$ $\mathbb{F}_2$ Dehn & MCB | Proved quadratic flat torus vs expander MCB `[P]` | Similar ($L_{\mathrm{MCB}}=5..6$) | Identically $d$-invariant ($p \ge 7$) | **ELIMINATED** `[R]` |
| Affine $\Gamma_{q, d}$ & BS Staircase Area | Proved $\Gamma_{q,d}\cong\Gamma_{q,1}$ + Thm 3.2 `[P]` | $BS(1,3)$ vs $BS(1,5)$ embedding | Identically $d$-invariant; `339/339` certified | **ELIMINATED** `[R]` |
| Real-cycle $G_{\mathrm{oct}}, G_{\mathrm{cyc+oct}}, G_{2\mathrm{step}}$ (`339` vs `1,695`) | Proved $2\delta(G_{\mathrm{oct}}) \le 1$ (`2034/2034`) `[P][C]` | Degenerate $K=3$ ($5x+1$) vs $K \le 89$ | Null in $x_{\min}\ge |d|$ (`max |z_W|=0.84, |z_P|=1.08`) | **ELIMINATED** `[R]` |

**Conclusion.** Discrete geometric group theory—spanning exact Gromov $\delta$-hyperbolicity, CAT(0) cube complexes, Gromov's link condition, median graphs, $\mathbb{F}_2$ combinatorial Dehn functions, and Baumslag–Solitar metabelian filling geometry—yields sharp structural laws distinguishing non-Abelian Collatz expanders from Abelian flat 2-tori, classifying the exact cubical link obstructions of Terras Hamming balls, and giving a direct van Kampen weighted-staircase interpretation of the Böhm–Sontag cycle numerator. Yet because the underlying affine group $\Gamma_{q, d} \cong \mathbb{Z}[1/(2q)] \rtimes \mathbb{Z}^2$, finite Schreier quotients $\mathcal{G}_p(q, d)$, de Bruijn lifts $G_k^{\mathrm{dB}}$, and parity-cube Terras sets are algebraically $d$-invariant while real-cycle proximity and staircase geometries match uniform $(K, S)$ rational bridges to within $1\sigma$ in $x_{\min} \ge |d|$, **discrete geometric group theory is cleanly eliminated as a Gate-0 cycle-obstruction mechanism for $3x+1$.** `[P][R]`
