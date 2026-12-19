# Wave 185A — C405 (Matching Polytopes, Edmonds Blossom Facets, Heilmann–Lieb Polynomials & Exact Permanents) & C406 (Binary Quadratic Forms, Gauss Composition, Bhargava $2\times 2\times 2$ Cubes & Genus Theory) (Tests 432–433)

> **Epistemic Status:** Closed as dual **Negative Barriers (`[P][C][R]`)** under `docs/METHODOLOGY.md` (`0` LOC Lean, `Candidate Dossier #169`). Both C11 suites compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and passed independent replay verification (`EXIT 0` under `ulimit -v 240000`, `timeout 12s` per binary: `C405` in `6.85 s`, `C406` in `4.27 s`).

---

# Wave 185A-A — Continent C405 (Test 432): Matching Polytopes, Edmonds Blossom Facets, Heilmann–Lieb Matching Polynomials & Exact Permanents on Collatz Graphs

**Verdict:** **FAST-KILLED (`[R]`)** as a global Collatz proof/disproof engine (`0 LOC` Lean).  
**Structural Harvest:** Eight exact structural theorems (`[P1]`–`[P7]`, including `[P2a]/[P2b]`, `[P3a]/[P3b]`, `[P5a]/[P5b]/[P5c]`) proved and independently verified with **0 discrepancies** in exact C11 arithmetic (`replay.sh` exit `0` in `6.84 s` under strict `-O2 -Wall -Wextra -Werror -std=c11`, `ulimit -v 240000`, `timeout 12s`).

---

## 1. Executive Summary & Epistemic Ledger

Continent **C405** explores polyhedral and enumerative matching theory on Collatz dynamics: exact Ryser permanents, van der Waerden / Bregman–Minc / Schrijver bounds, Edmonds Blossom matching polytopes, Gallai–Edmonds canonical decompositions $(D, A, C)$, Heilmann–Lieb real-rooted matching polynomials $\mu_G(x)$, and Hosoya monomer-dimer entropies $\frac{1}{n}\ln Z(G)$.

Every claim below is tagged `[P]` (proved mathematically and verified with `0` discrepancies), `[C]` (exact/deterministic C11 computation), `[R]` (refuted / killed mechanism), or `[H]` (open/conjectural).

| ID | Tag | Statement / Finding | Verification |
|---|---|---|---|
| **P1** | `[P]` | **Cycle-Matrix Permanent Identity:** For $L \ge 2$, $\det(M_{\mathrm{cyc}}) = 2^S - q^L$, $\mathrm{per}(|M_{\mathrm{cyc}}|) = 2^S + q^L$, $\mathrm{per}(M_{\mathrm{cyc}}) = 2^S + (-q)^L$, and $R_{\mathrm{pd}} = \mathrm{per}(|M_{\mathrm{cyc}}|)/|\det M_{\mathrm{cyc}}| = \coth(|S\ln 2 - L\ln q|/2)$ depends solely on $(L, S)$. | Ryser verified on 50 cycles ($L=2..12$): `0` discrepancies. |
| **P2a** | `[P]` | **Closed-Form $2$-Adic Syracuse Permanent:** For all $k \ge 1$ ($N = 2^{k-1}$) and all odd $(q, d)$, the $2$-adic Syracuse Markov matrix $P_k^{(q,d)}$ is doubly stochastic with exact permanent $\mathrm{per}(P_k^{(q,d)}) = 2^{-(N-1)}$ and binary support permanent $\mathrm{per}(B_k^{(q,d)}) = 2^{N-1}$ (asymptotic Bregman–Minc tightness $\ln 2 / 0.858447 = 0.807443$). | Exact Ryser for $k=1..5$ ($N \le 16$) across 5 maps: `0` discrepancies. |
| **P2b** | `[P]` | **Universal $2$-Adic Conjugacy of Permanental Polynomials:** Via the Lagarias–Bernstein bijection $\Phi_{q,d}$ on $(\mathbb{Z}/2^k\mathbb{Z})^\times$, $P_k^{(q,d)} = \Pi_{\Phi_{q,d}}^{-1} P_k^{(1,-1)} \Pi_{\Phi_{q,d}}$ for **all** odd $(q, d)$. Thus $\mathrm{per}(xI + P_k^{(q,d)})$ and $\mathrm{per}(xI + B_k^{(q,d)})$ are bit-for-bit universal across all odd $(q, d)$. | Exact Ryser for $k=1..5$ across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`: `0` discrepancies (`per(I+B_k) = 2, 5, 28, 835, 652742`). |
| **P3a** | `[P]` | **Directed Functional-Graph Permanent:** For any finite functional digraph $G_f$ with adjacency matrix $A$ and $c(f)$ connected components (cycles, including fixed points), $\mathrm{per}(A + I) = 2^{c(f)}$. | Exact Ryser on 100 random functional graphs + 30 modular Collatz graphs ($p \le 19$): `0` discrepancies. |
| **P3b** | `[P]` | **Undirected Unicyclic Permanent–Hosoya Identity:** For any simple unicyclic component $U$ with cycle $C$ ($\ell \ge 3$), $\mathrm{per}(A(U) + I) = Z(U) + 2\,Z(U - V(C))$ (and $Z(U)$ when $\ell \le 2$), where $Z(\cdot)$ is the Hosoya index. | Exact Ryser on 100 random + 30 modular Collatz graphs: `0` discrepancies. |
| **P4** | `[P]` | **Unicyclic Blossom Integrality Gap Dichotomy:** For any functional graph $G_f$ with simple undirected components $U_i$, $\Delta_{\mathrm{bloss}}(U_f) = \nu^*(U_f) - \nu(U_f) = \frac{1}{2}\#\{U_i : \ell(C_i) \ge 3 \text{ odd and } \forall u \in V(C_i),\; \nu(T_u) = \nu(T_u - u)\}$. | Verified against Edmonds Blossom + bipartite double cover on 260 modular Collatz + 1620 random functional graphs: `0` discrepancies. |
| **P5a** | `[P]` | **Inverse-Tree Scaling Isomorphism:** For all odd $q \ge 3$, $d \ne 0$, $D \ge 1$, multiplication by $d$ induces an exact graph isomorphism $T_{q,1}^{-D}(y_0) \cong T_{q,d}^{-D}(d\,y_0)$. | Verified for $D = 1..14$ across `3x+1`, `3x+5`, `3x-1`: `0` discrepancies. |
| **P5b/c** | `[P]` | **Sharp Heilmann–Lieb Spectral Ceilings for $T_{3,d}^{-D}$:** Because every binary node $y \equiv 2d \pmod 3$ has a provably unary even child $2y \equiv d \pmod 3$, $\rho_{\mathrm{match}}(T_{3,d}^{-D}(y_0)) < \frac{3\sqrt{3}}{2} \approx 2.598076 < 2\sqrt{2} \approx 2.828427$ unconditionally (`[P5b]`). The mod-$9$ obstruction $(8y-d)/3 - (2y-d)/3 = 2y \not\equiv 0 \pmod 3$ tightens this to $\rho_{\mathrm{match}} < \rho_{\max}^{(\mathrm{mod}\,9)}(3) \approx 2.537874$ (`[P5c]`). | Exact Sturm recurrence + exact $\mu_T(x)$ polynomial root check ($n \le 40$): `0` discrepancies. |
| **P6** | `[P]` | **Cyclic Monomer-Dimer Transfer Matrix:** For any edge-weighted cycle $(C_L, \mathbf{w})$ ($L \ge 3$), $Z_{\mathrm{cyc}}(\mathbf{w}) = \mathrm{tr}\prod_{t=0}^{L-1} \begin{pmatrix} 1 & w_t \\ 1 & 0 \end{pmatrix}$ and $\mu_{C_L, \mathbf{w}}(x) = \mathrm{tr}\prod_{t=0}^{L-1} \begin{pmatrix} x & -w_t \\ 1 & 0 \end{pmatrix}$, strictly rotation-invariant and arrangement-sensitive. | Brute-force check on 150 cycles ($L=3..12$) + all shifts of 287 real cycles: `0` discrepancies (`< 2.4e-14` float). |
| **P7** | `[P]` | **Hamiltonian Collapse of Matching Polytopes on $G_{\mathrm{vis}}$:** Any graph on $L$ vertices containing $C_L$ has $(\nu, \nu^*, \Delta_{\mathrm{bloss}}, |D|/L) = (L/2, L/2, 0, 0)$ for even $L$ and $((L-1)/2, L/2, 1/2, 1)$ for odd $L$, destroying arrangement sensitivity; deleting $E(C_L)$ to form $G_{\mathrm{chord}}(\mathbf{v})$ restores sensitivity. | Verified on all 287 real cycles (`3x+d`, `5x+d`): `0` discrepancies. |
| **R1** | `[R]` | **Global Collatz Proof Engine Refutation:** Every pure matching-polytope, Heilmann–Lieb, and permanent invariant either collapses under $2$-adic/scaling conjugacy (`[P2a/b]`, `[P5a]`), reduces to $(L, S)$ Baker resonance (`[P1]`), decays as $2^{-\ell}$ on long cycles (`[P4]`), or shows zero arrangement signal on Stratum B real cycles vs $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$ (all $|z| \le 0.12$). | 5-control gauntlet + 287 real cycles $\times$ 200 null samples. |

---

## 2. Instrument 1 — Exact Permanents, $2$-Adic Conjugacy & Bregman–Minc Bounds

### 2.1 Cycle-Matrix Permanent vs. Determinant (`[P1]`)
For a cyclic valuation vector $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($S = \sum v_t$, $L \ge 2$), the cycle matrix $M_{\mathrm{cyc}}(\mathbf{v})$ with $(M)_{t,t} = 2^{v_t}$ and $(M)_{t,(t+1)\bmod L} = -q$ has bipartite support $C_{2L}$, containing exactly two perfect matchings (identity with weight $2^S$, cyclic shift with weight $(-q)^L$). Thus:
$$\det M_{\mathrm{cyc}}(\mathbf{v}) = 2^S - q^L, \qquad \mathrm{per}(|M_{\mathrm{cyc}}(\mathbf{v})|) = 2^S + q^L, \qquad R_{\mathrm{pd}}(\mathbf{v}) := \frac{\mathrm{per}(|M_{\mathrm{cyc}}|)}{|\det M_{\mathrm{cyc}}|} = \frac{2^S + q^L}{|2^S - q^L|} = \coth\!\left(\frac{|S\ln 2 - L\ln q|}{2}\right).$$
- `[P]` The unweighted bipartite matching polynomial is $\mu_{C_{2L}}(x) = 2 T_{2L}(x/2)$ (Chebyshev), completely independent of $\mathbf{v}$.
- `[R]` $R_{\mathrm{pd}}$ measures pure Baker Diophantine resonance ($2^S \approx q^L$) and cannot distinguish cyclic arrangements or $d = +1$ from $d = -1, +5$.

### 2.2 $2$-Adic Syracuse Transition Matrices $P_k^{(q,d)}$ & Binary Supports $B_k^{(q,d)}$ (`[P2a]`, `[P2b]`)
On the $N = 2^{k-1}$ odd residues $(\mathbb{Z}/2^k\mathbb{Z})^\times$, the $2$-adic Syracuse Markov matrix $P_k^{(q,d)}$ sends $r$ uniformly onto the $2^v$ odd residues $y \equiv (qr+d)/2^v \pmod{2^{k-v}}$ with probability $2^{-v}$ when $v = v_2(qr+d) < k$, and uniformly onto all $N$ odd residues with probability $2^{-(k-1)}$ when $v \ge k$.

**Proof of `[P2a]`:**
1. *Double stochasticity:* Each column $y$ receives $2^{-v}$ from the unique odd $r \equiv q^{-1}(2^v y - d) \pmod{2^k}$ for each $v \in \{1, \dots, k-1\}$, plus $2^{-(k-1)}$ from $r_0 \equiv -dq^{-1} \pmod{2^k}$; sum $= (1 - 2^{-(k-1)}) + 2^{-(k-1)} = 1$.
2. *Tree-peeling permanent:* Because $r \mapsto s = (qr+d) \bmod 2^k$ bijects odd residues onto even residues, changing $(q,d)$ merely permutes rows of $P_k^{(q,d)}$, leaving $\mathrm{per}(P_k^{(q,d)})$ invariant. Peeling levels $v = 1, 2, \dots, k-2$ sequentially: at level $v$, each of the $2^{k-1-v}$ rows sees exactly $2$ unmatched columns (disjoint across rows) with entry weight $2^{-v}$, contributing $(2 \cdot 2^{-v})^{2^{k-1-v}} = 2^{-(v-1)2^{k-1-v}}$. The final $2$ rows ($s = 2^{k-1}$ and $s = 0$, weight $2^{-(k-1)}$) match the $2$ remaining columns in $2! = 2$ ways, contributing $2^{-(2k-3)}$. Summing exponents gives:
   $$E(k) = \sum_{v=1}^{k-2}(v-1)2^{k-1-v} + (2k-3) = (2^{k-1} - 2k + 2) + (2k - 3) = 2^{k-1} - 1 = N - 1.$$
   Setting all nonzero entries to $1$ yields $\mathrm{per}(B_k^{(q,d)}) = 2 \prod_{v=1}^{k-2} 2^{2^{k-1-v}} = 2^{N-1}$. $\square$

**Proof of `[P2b]`:** Under the Lagarias–Bernstein parity-vector bijection $\Phi_{q,d}: (\mathbb{Z}/2^k\mathbb{Z})^\times \to (\mathbb{Z}/2^k\mathbb{Z})^\times$, an odd $r$ satisfies $\Phi_{q,d}(r) \equiv 1 + 2^v \Phi_{q,d}(S_{q,d}(r)) \pmod{2^k}$ where $v = v_2(qr+d)$. Hence $\Phi_{q,d}$ conjugates $P_k^{(q,d)}$ by an exact permutation similarity to $P_k^{(1,-1)}$ for **every** odd $(q, d)$, making $\mathrm{per}(xI + P_k^{(q,d)})$ and $\mathrm{per}(xI + B_k^{(q,d)})$ completely independent of both $q$ and $d$. $\square$

**Computed Table `[C]` (Exact Ryser for $k = 1..5$ across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`):**

| $k$ | $N=2^{k-1}$ | $\mathrm{per}(P_k)$ | $\frac{1}{N}\ln\mathrm{per}(P_k)$ | vdW $\frac{1}{N}\ln(N!/N^N)$ | $\mathrm{per}(B_k)$ | BM tightness $\frac{\ln\mathrm{per}(B_k)}{\ln\mathrm{BM}(B_k)}$ | Universal $\mathrm{per}(I+P_k)$ | Universal $\mathrm{per}(I+B_k)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | $1$ | $0.000000$ | $0.000000$ | $1$ | $1.000000$ | $2.000000$ | $2$ |
| 2 | 2 | $2^{-1}$ | $-0.346574$ | $-0.346574$ | $2$ | $1.000000$ | $2.500000$ | $5$ |
| 3 | 4 | $2^{-3}$ | $-0.519860$ | $-0.591781$ | $8$ | $0.911167$ | $3.187500$ | $28$ |
| 4 | 8 | $2^{-7}$ | $-0.606504$ | $-0.753866$ | $128$ | $0.862357$ | $4.158203$ | $835$ |
| 5 | 16 | $2^{-15}$ | $-0.649825$ | $-0.855597$ | $32768$ | $0.836072$ | $5.397950$ | $652742$ |
| $\infty$ | $\infty$ | $2^{-(N-1)}$ | $-\ln 2 \approx -0.693147$ | $-1.000000$ | $2^{N-1}$ | $0.807443$ | — | — |

- `[C]` **Non-conjugate carry-weighted permanent:** Injecting the archimedean floor carry $C_r = 1 + |\lfloor (qr+d)/2^k \rfloor|$ into $\mathrm{per}(I + C \cdot P_k^{(q,d)})$ breaks conjugacy and strictly orders all 5 maps at $k=5$: `3x-1` ($265.08$) $<$ `3x+1` ($366.86$) $<$ `3x+5` ($558.24$) $<$ `5x+1` ($18879.43$) $<$ `7x+1` ($452837.43$). However, this separation is purely monotone in the archimedean magnitude $|qr+d|$ rather than cycle existence.

### 2.3 Modular Functional-Graph Permanents (`[P3a]`, `[P3b]`)
On the canonical modular Terras/Collatz functional graph $f_M^{(q,d)}: \mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}/M\mathbb{Z}$ ($r \mapsto r/2$ for even $r$, $(qr+d)/2 \bmod M$ for odd $r$):
- **`[P3a]`:** Leaf-peeling on non-cycle vertices forces $\sigma(u) = u$; each cycle of length $\ell \ge 2$ contributes $2$ (identity or shift) and each fixed point ($\ell = 1$, diagonal entry $2$) contributes $2$, giving $\mathrm{per}(A + I) = 2^{c(f)}$ identically.
- **`[P3b]`:** For the simple undirected underlying graph $U_f$, every permutation supported on $A(U_f) + I$ decomposes into $1$-cycles, $2$-cycles (matchings), and (on each unicyclic component with $\ell \ge 3$) either $0$ or $2$ orientations of the unique cycle $C_i$. Hence $\mathrm{per}(A(U_i) + I) = Z(U_i) + 2\,Z(U_i - V(C_i))$.
- **`[C]` Exact Ryser verification ($p \in \{5, 7, 11, 13, 17, 19\}$, 5 maps):** `0` discrepancies against `[P3a]` and `[P3b]`. Over all 44 primes $p \in [5, 199]$:

| Map | Mean $c(f)$ | $\frac{1}{p}\ln Z(U_p)$ | $\frac{1}{p}\ln \mathrm{per}(A(U_p)+I)$ | $\frac{1}{p}\ln \mathrm{BM}(A(U_p)+I)$ | BM tightness |
|---|---:|---:|---:|---:|---:|
| `3x+1` | `2.023` | `0.43810` | `0.43848` | `0.55560` | `0.79042` |
| `3x-1` | `3.341` | `0.43773` | `0.44233` | `0.55532` | `0.79784` |
| `3x+5` | `4.341` | `0.43814` | `0.44668` | `0.55898` | `0.80006` |
| `5x+1` | `3.295` | `0.43888` | `0.44066` | `0.55847` | `0.78987` |
| `7x+1` | `3.386` | `0.44331` | `0.45102` | `0.56375` | `0.80084` |

`[R]` The Hosoya entropy $\frac{1}{p}\ln Z(U_p) \approx 0.438$ is virtually identical across `3x+1`, `3x-1`, `3x+5`, `5x+1`. The lower `mean c(f) = 2.023` for `3x+1` merely reflects that `3x-1`, `3x+5`, and `5x+1` possess small real positive cycles ($x_{\max} < p$) that project injectively into $\mathbb{Z}/p\mathbb{Z}$.

---

## 3. Instrument 2 — Edmonds Blossom Gap, Gallai–Edmonds $(D, A, C)$ & Inverse Trees

### 3.1 Unicyclic Blossom Integrality Gap Dichotomy (`[P4]`)
Let $U$ be a connected simple unicyclic graph with unique cycle $C$ ($\ell \ge 3$) and attached rooted trees $\{T_u\}_{u \in V(C)}$. Set $a_u = \nu(T_u)$ and $b_u = \nu(T_u - u) \in \{a_u - 1, a_u\}$. Call $u \in V(C)$ *free* if $a_u = b_u$ and *pinned* if $a_u = b_u + 1$; let $P$ be the pinned set and $F = V(C) \setminus P$.

**Proof of `[P4]`:** By Balinski's half-integrality theorem, $\nu^*(U) = \max\big(\nu(U), \frac{\ell}{2} + \sum_{u \in V(C)} b_u\big)$ for odd $\ell$ (and $\nu^*(U) = \nu(U)$ for even $\ell$). For integer matchings, only edges inside $C[F]$ can increase the matching above $\sum a_u$:
- If $P = \emptyset$ ($F = V(C)$, odd $\ell$), $\nu(U) = \frac{\ell-1}{2} + \sum b_u$, so $\Delta_{\mathrm{bloss}}(U) = \frac{1}{2}$.
- If $P \ne \emptyset$, $C - P$ splits into $r \le |P|$ paths $Q_1, \dots, Q_r$ of sizes $q_j$, with $r_{\mathrm{odd}} \le r \le |P|$ odd-sized paths. Then $\nu(U) = \sum b_u + |P| + \sum \lfloor q_j / 2 \rfloor$, whence $(\frac{\ell}{2} + \sum b_u) - \nu(U) = \frac{r_{\mathrm{odd}} - |P|}{2} \le 0$, forcing $\Delta_{\mathrm{bloss}}(U) = 0$. $\square$

**Computed Table `[C]` — Modular Collatz Graphs vs. Matched Random Functional Graphs:**

| Family | $|D|/N$ | $|A|/N$ | $|C|/N$ | $\mathrm{def}/N$ | Odd cyc / graph | $\Delta_{\mathrm{bloss}} > 0$ (44 primes) | $\Delta_{\mathrm{bloss}} > 0$ (166 primes $p \le 997$) | $\Delta_{\mathrm{bloss}} > 0$ (8 composites) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `0.3399` | `0.2234` | `0.4367` | `0.1165` | `0.02` | `0 / 44` | `0 / 166` (`9` odd cyc) | `0 / 8` |
| `3x-1` | `0.3122` | `0.1992` | `0.4886` | `0.1051` | `1.30` | `3 / 44` | `6 / 166` (`164` odd cyc) | `0 / 8` |
| `3x+5` | `0.3404` | `0.2057` | `0.4539` | `0.1200` | `2.30` | `7 / 44` | `11 / 166` (`166` odd cyc) | `2 / 8` |
| `5x+1` | `0.3210` | `0.1990` | `0.4799` | `0.1147` | `1.55` | `7 / 44` | `44 / 166` (`164` odd cyc) | `1 / 8` |
| `7x+1` | `0.3158` | `0.2016` | `0.4826` | `0.0986` | `1.50` | `19 / 44` | `65 / 166` (`166` odd cyc) | `2 / 8` |
| Random ($n=1320$) | `0.3789` | `0.2249` | `0.3962` | `0.1495` | `0.75` | `6.7%` | — | — |

- `[C]` Extended check of `3x+1` across all primes $p \in [5, 10000]$ finds `112` primes with odd modular cycles and `0` with $\Delta_{\mathrm{bloss}} > 0$.
- `[R]` **Why this is NOT a Collatz obstruction:** Direct inspection of `3x+1` odd modular cycles ($p = 19, 211, 607, 643, \dots$) shows that $\approx 45\text{--}55\%$ of cycle vertices are independently pinned ($p = 19$: $1/3$ pinned; $p = 211$: $2/5$ pinned; $p = 607$: $11/21$ pinned). By `[P4]`, an odd cycle of length $\ell$ survives unpinned with probability $\sim 2^{-\ell}$. Because `3x+1` has no short real odd cycle ($\ell \in \{3, 5\}$), almost all its wrapping odd cycles have $\ell \ge 15$ (expected hits $\sum 2^{-\ell} \approx 0.25$), and any putative nontrivial real Collatz cycle ($\ell \ge 10^8$) would have survival probability $\approx 2^{-10^8}$. Thus $\Delta_{\mathrm{bloss}}$ is exponentially blind to long cycles.

### 3.2 Terras Inverse Trees $T_{q,d}^{-D}(y_0)$ & Sharp Heilmann–Lieb Ceilings (`[P5a]`, `[P5b]`, `[P5c]`)
On any finite tree $T$, Sachs's theorem implies $\mu_T(x) = \det(xI - A(T))$, so $\rho_{\mathrm{match}}(T) = \lambda_{\max}(A(T))$ is found exactly by Sturm-ratio bisection $R_u(x) = x - \sum_{c \in \mathrm{ch}(u)} 1/R_c(x) > 0$, and $\ln Z(T) = \sum_{u \in T} \ln(1/r_u)$ via exact monomer probabilities $r_u = (1 + \sum_c r_c)^{-1}$.

**Proof of `[P5b]` & `[P5c]`:** In $T_{3,d}^{-D}(y_0)$ ($3 \nmid d$), every node has degree $\le 3$ (universal Heilmann–Lieb / Ramanujan bound $2\sqrt{2} \approx 2.828427$). However, a binary node $y \equiv 2d \pmod 3$ ALWAYS has a unary even child $2y \equiv d \pmod 3$:
1. *Mod-$3$ induction (`[P5b]`):* At $x = \frac{3\sqrt{3}}{2}$, bottom-up induction maintains $R_u \ge \sqrt{3}$ for unary nodes and $R_u \ge \frac{2}{\sqrt{3}}$ for binary nodes:
   $$R_{\mathrm{unary}} \ge \frac{3\sqrt{3}}{2} - \frac{1}{2/\sqrt{3}} = \sqrt{3}, \qquad R_{\mathrm{binary}} \ge \frac{3\sqrt{3}}{2} - \frac{1}{\sqrt{3}} - \frac{1}{2/\sqrt{3}} = \frac{2}{\sqrt{3}} > 0.$$
   Hence $\rho_{\mathrm{match}}(T_{3,d}^{-D}(y_0)) < \frac{3\sqrt{3}}{2} \approx 2.598076211$ unconditionally for all $3 \nmid d$, all $y_0$, and all $D \ge 1$.
2. *Mod-$9$ sharpening (`[P5c]`):* For $y \equiv 2 \pmod 3$ (`3x+1`), $(8y-1)/3 - (2y-1)/3 = 2y \equiv 1 \pmod 3$, so the odd child and even-even-odd great-grandchild cannot both be binary (`5 mod 9` forces its odd child into the dead unary chain `0 mod 3`, and `8 mod 9` forces its even child to `7 -> 5 mod 9`). Solving the 6-state Sturm recurrence on $\{1, 2, 4, 5, 7, 8\} \pmod 9$ gives the strict ceiling $\rho_{\max}^{(\mathrm{mod}\,9)}(3) = 2.537874332$. (For $q = 7$, $\mathrm{ord}_7(2) = 3 \implies \rho_{\max}^{(\mathrm{mod}\,7)}(7) = 2.529746$; for $q = 5$, $\mathrm{ord}_5(2) = 4 \implies \rho_{\max}^{(\mathrm{mod}\,5)}(5) = 2.508208$.) $\square$

**Computed Table `[C]` — Positive Inverse Trees $T_{q,d}^{-22}(16)$ (and Sharpness Witness $y_0 = 3^{10} - 1 = 59048$):**

| Map ($D=22$, $y_0=16$) | Nodes $n$ | Binary rate | $\rho_{\mathrm{match}}(T)$ | Ceiling $\rho_{\max}$ | Hosoya $\frac{1}{n}\ln Z(T)$ | Deficiency $\mathrm{def}(T)/n$ |
|---|---:|---:|---:|---:|---:|---:|
| `3x+1` | `1951` | `0.3320` | `2.440934` | `2.537874` (mod 9) | `0.456669` | `0.14710` |
| `3x-1` | `4089` | `0.3377` | `2.470728` | `2.537874` (mod 9) | `0.456741` | `0.14307` |
| `3x+5` | `2444` | `0.3357` | `2.455459` | `2.537874` (mod 9) | `0.456828` | `0.14157` |
| `5x+1` | `280` | `0.1974` | `2.341883` | `2.508208` (mod 5) | `0.466241` | `0.10000` |
| `7x+1` | `254` | `0.1396` | `2.306413` | `2.529746` (mod 7) | `0.469504` | `0.07087` |
| `3x+1` ($D=18, y_0=59048$) | `1598` | — | `2.492090` | `2.537874` (mod 9) | — | — |

`[R]` All three $q = 3$ maps (`3x+1`, `3x-1`, `3x+5`) share exact tree isomorphism `[P5a]`, identical binary branching rate $1/3$, identical Hosoya monomer-dimer entropy $\approx 0.4568$, identical matching deficiency $\approx 0.143$, and identical spectral ceilings `[P5b/c]`. As $q \to \infty$, trees approach unary paths ($\frac{1}{n}\ln Z \to \ln\phi \approx 0.4812$, $\mathrm{def}/n \to 0$, $\rho_{\mathrm{match}} \to 2$).

---

## 4. Instruments 3 & 4 — Stratified Real-Cycle Atlas & Arrangement-Sensitive Matching Observables

### 4.1 Stratified Real-Cycle Atlas & Invariance Audit (`[C]`, `[P]`)
Scanning all odd $|d| \le 199$ ($3 \nmid d$, $L \ge 5$) for primitive positive odd cycles of `3x+d` and $|d| \le 99$ ($5 \nmid d$, $L \ge 5$) for `5x+d`:
- **`3x+d`:** `212` primitive cycles — **Stratum A** ($x_{\min} < |d|$): `92` (`d > 0`: `92`, `d < 0`: `0`); **Stratum B** ($x_{\min} \ge |d|$): `120` (`d > 0`: `41`, `d < 0`: `79`).
  - `[P]` Empty Stratum A for `3x+d` with $d < 0$ is exact: if $0 < x_{\min} < |d|$, then $(3x_{\min} - |d|)/2 < x_{\min}$, contradicting minimality of $x_{\min}$.
- **`5x+d`:** `75` primitive cycles — Stratum A: `18`, Stratum B: `57`.
- **Rotation-invariance check across all shifts of all `287` cycles:** `0` integer discrepancies (exact Ryser permanents of binary valuation-circulant $B_{ij}(\mathbf{v}) = \mathbf{1}_{v_{(i+j)\bmod L} \ge 2}$), max float diff `2.398e-14`.
- **Theorem `[P7]` verification:** Full cyclic visibility graph $G_{\mathrm{vis}}(\mathbf{v})$ (containing $C_L$) exhibits exact Hamiltonian matching-polytope collapse on all `287` cycles (`0` discrepancies). Removing $E(C_L)$ produces the arrangement-sensitive visibility-chord graph $G_{\mathrm{chord}}(\mathbf{v})$, on which `30 / 212` (`14.2%`) of `3x+d` cycles have $\Delta_{\mathrm{bloss}}(G_{\mathrm{chord}}) > 0$. On $L \le 12$, mean Bregman–Minc tightness is `0.6960` for $A(G_{\mathrm{vis}})$ ($n = 109$) and `0.7746` for $B(\mathbf{v})$ ($n = 103$).

**Landmark Real Cycles (`[C]`):**

| Map (Stratum) | $x_{\min}$ | $(L, S)$ | $R_{\mathrm{pd}}$ `[P1]` | $\frac{1}{L}\ln Z_{\mathrm{cyc}}(v)$ | $\rho_{\mathrm{match}}(v)$ | $G_{\mathrm{chord}}$ $\nu/L$ | $G_{\mathrm{chord}}$ $\Delta_{\mathrm{bloss}}$ | $G_{\mathrm{chord}}$ $|D|/L$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` (B) | `17` | `(7, 11)` | `30.47` | `0.6007` | `2.5192` | `0.286` | `0.0` | `0.714` |
| `3x+5` (B) | `187` | `(17, 27)` | `51.87` | `0.6007` | `2.7085` | `0.353` | `0.0` | `0.647` |
| `3x+5` (B) | `347` | `(17, 27)` | `51.87` | `0.6082` | `2.7926` | `0.294` | `0.0` | `0.706` |

### 4.2 Null Ensemble Comparison: Fixed-Multiset Permutations $\mathcal{P}(\mathbf{v})$ vs. Random Compositions $\mathcal{G}(L, S)$ (`[C]`, `[R]`)
Pooled mean $z$-scores ($M = 100$ deterministic null draws per cycle; all `9` observables strictly rotation-invariant):

| Observable | `3x+d` Str. A vs $\mathcal{P}(\mathbf{v})$ | `3x+d` Str. B vs $\mathcal{P}(\mathbf{v})$ | `3x+d` Str. B ($d<0$) vs $\mathcal{P}(\mathbf{v})$ | `5x+d` vs $\mathcal{P}(\mathbf{v})$ | `3x+d` Str. A vs $\mathcal{G}(L,S)$ | `3x+d` Str. B vs $\mathcal{G}(L,S)$ | `5x+d` vs $\mathcal{G}(L,S)$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $\frac{1}{L}\ln Z_{\mathrm{cyc}}(v)$ | `-0.023` | `+0.073` | `+0.060` | `+0.061` | `-0.100` | `+0.029` | `+0.019` |
| $\frac{1}{L}\ln Z_{\mathrm{cyc}}(2^{-v})$ | `-0.033` | `+0.096` | `+0.091` | `+0.022` | `+0.081` | `+0.061` | `+0.042` |
| $\frac{1}{L}\ln Z_{\mathrm{cyc}}(\mathbf{1}_{v\ge 2})$ | `-0.077` | `+0.106` | `+0.132` | `-0.066` | `-0.077` | `+0.029` | `-0.079` |
| $\rho_{\mathrm{match}}(v)$ | `+0.070` | `-0.030` | `+0.019` | `+0.131` | `+0.161` | `+0.034` | `+0.142` |
| $\rho_{\mathrm{match}}(2^{-v})$ | `+0.174` | `-0.066` | `+0.010` | `+0.130` | `+0.200` | `-0.021` | `+0.117` |
| $G_{\mathrm{chord}}$ $\nu/L$ | `+0.176` | `-0.051` | `+0.005` | `-0.032` | `+0.193` | `-0.088` | `-0.038` |
| $G_{\mathrm{chord}}$ $\Delta_{\mathrm{bloss}}$ | `+0.031` | `-0.122` | `-0.069` | `+0.318` | `+0.086` | `-0.009` | `+0.208` |
| $G_{\mathrm{chord}}$ $|D|/L$ | `-0.096` | `+0.011` | `-0.066` | `+0.104` | `-0.090` | `+0.009` | `+0.120` |
| Circulant $B(\mathbf{v})$ BM ratio | `+0.184` | `+0.011` | `-0.023` | `+0.091` | `-0.069` | `+0.079` | `-0.030` |

**Diagnosis (`[R]`):** Across all 9 rotation-invariant, arrangement-sensitive matching/Blossom/permanent observables, **Stratum B real cycles (`3x+d`, $N = 120$) show zero statistically significant departure from either $\mathcal{P}(\mathbf{v})$ or $\mathcal{G}(L, S)$** (every mean $|z| \le 0.122$, and even Stratum A stays within $|z| \le 0.20$). The mild positive `>null` rate on `circ_BM` vs $\mathcal{G}(L, S)$ (`67%`) comes solely from the discrete skewness of small-$L$ binary circulant permanents with near-zero mean $z = +0.079$.

---

## 5. Fast-Kill Decision & 5-Control Autopsy (`[R]`)

Continent **C405 (Test 432)** is **decisively KILLED** as a path to proving `No Nontrivial Cycles` or `No Divergent Orbits` (`0 LOC` Lean). Every candidate mechanism fails the mandatory 5-control gauntlet at a pinpointed structural line:

1. **$2$-Adic Syracuse Permanents & Matching Polytopes:** Exact universal conjugacy (`[P2a]`, `[P2b]`) forces $\mathrm{per}(P_k) = 2^{-(N-1)}$, $\mathrm{per}(B_k) = 2^{N-1}$, and $\mathrm{per}(xI + P_k)$ to be **bit-for-bit identical** across `3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1`, and carry-free $\mathbb{F}_2[t]$.
2. **Modular Functional-Graph Permanents & Edmonds Blossom Facets:** By `[P3a]`, `[P3b]`, and `[P4]`, modular permanents and Blossom gaps depend only on component counts and the $O(2^{-\ell})$ probability that every vertex of an odd cycle has a root-free attached tree. They fail to constrain long real cycles ($\ell \ge 10^8$) and only distinguish `3x+1` from `3x-1`/`3x+5` on small primes because the latter already contain real odd cycles of length $3$.
3. **Inverse-Tree Matching Polynomials & Monomer-Dimer Entropy:** By `[P5a]`–`[P5c]`, `3x+1`, `3x-1`, and `3x+5` have isomorphic $\mathbb{Z}$-inverse trees, identical asymptotic monomer-dimer entropy $\approx 0.4568$, identical matching deficiency $\approx 0.143$, and identical Heilmann–Lieb spectral ceilings ($\frac{3\sqrt{3}}{2}$ mod $3$, $2.537874$ mod $9$).
4. **Real-Cycle Matching / Blossom / Circulant-Permanent Obstructions:** On the stratified atlas of `212` `3x+d` cycles and `75` `5x+d` cycles, full visibility graphs suffer exact Hamiltonian collapse (`[P7]`), cycle-matrix permanents reduce to $(L, S)$ Baker resonance (`[P1]`), and all 9 arrangement-sensitive matching/Blossom/permanent observables on Stratum B cycles are statistically indistinguishable from random permutations and compositions ($|z| \le 0.12$).

---

## 6. Reproducibility & Verification Summary

- **C11 Suite (`replay.sh`):** 4 standalone C11 programs (`c405_selftest`, `c405_inst1_perm`, `c405_inst2_blossom_trees`, `c405_inst34_cycles`) sharing header `c405_lib.h`.
- **Compiler & Resource Discipline:** Every binary compiled cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and executed inside `ulimit -v 240000` and `timeout 12s`.
- **Self-Tests (`0` discrepancies):** Edmonds Blossom & Gallai–Edmonds vs. brute force (500 random graphs + Petersen), fractional matching vs. brute-force bipartite DP (200 graphs), Ryser verification of `[P1]`, `[P2a/b]`, `[P3a/b]`, `[P4]` (260 modular Collatz + 1620 random functional graphs), `[P5a/b/c]`, `[P6]` (150 cycles vs. brute force), `[P7]` (287 real cycles), and bit-exact rotation invariance (`0` int diff, max float diff `2.398e-14`).
- **Total Replay Wall Time:** `6.84 s` (`exit 0`, well below the `20 s` ceiling).

---

# Wave 185A-B — Continent C406 (Test 433): Binary Quadratic Forms, Gauss Composition, Bhargava $2\times 2\times 2$ Cubes & Genus Theory on Collatz Arithmetic

> **Epistemic Status:** Closed as a **Negative Barrier (`[P][C][R]`)** under `docs/METHODOLOGY.md` (`0` LOC Lean). The standalone ISO C11 suite (`bqf_core.h` + four binaries) compiled cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` (`0` warnings) and passed independent replay verification (`EXIT 0` under `ulimit -v 240000`, `timeout 12s` per binary, **`4.136 s`** total build + run wall time, **`0`** discrepancies across all self-tests).

**Scope:** Attack Collatz arithmetic (`3x+1`, odd-accelerated Syracuse $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$, generalized families `3x-1`, `3x+5`, `5x+1`, `7x+1`, cycle denominators $\Delta(L, S) = 2^S - q^L$, cycle numerators $C(\mathbf{v})$, and the stratified primitive real-cycle atlas across `3x+d` ($|d| \le 199$, $L \ge 5$) and `5x+d` ($|d| \le 49$, $L \ge 5$)) via four orthogonal classical quadratic-form instruments:
1. Exact class groups $\mathrm{Cl}^+(D)$, Gauss Genus Theory, and prime-ideal order laws for Collatz cycle denominators $\Delta(L, S) = 2^S - q^L$;
2. Exact Gauss composition, universal Bhargava $2\times 2\times 2$ cube slicing ($[Q_1][Q_2][Q_3] = [1]$), triply-/doubly-symmetric Collatz trajectory cubes ($3$-torsion and principal-genus laws), and indefinite Syracuse transfer forms $f_{q,d,v}(x,y) = q x^2 + d x y - 2^v y^2$;
3. Exact Gauss genus characters $\chi_p$ and Dirichlet representation numbers $r_D(n)$ on cycle numerators $C(\mathbf{v})$ and real `3x+d` cycle orbits;
4. A stratified, bit-exact rotation-invariant real-cycle Bhargava and binary-quadratic-form atlas tested against exact matched cyclic bridges $\mathcal{G}(L, S)$ and multiset permutations $\mathcal{P}(\mathbf{v})$.

**Epistemic Tags:** `[P]` proved theorem, `[C]` exact C11 computation, `[R]` refuted hypothesis, `[H]` heuristic. **Lean LOC:** 0 (fast-kill negative-barrier phase).

---

## Executive Summary & Structural Verdict

Gauss's classical theory of binary quadratic forms, Bhargava $2\times 2\times 2$ integer cube composition, and Gauss Genus Theory produce **six exact structural theorems `[P]`** on Collatz arithmetic—including an unconditional prime-ideal order divisibility and exact class-number lower-bound theorem for $\Delta(L, S) = 2^S - q^L$, exact $3$-torsion and principal-genus cube laws along Syracuse trajectories, an exact mirror-twin involution tying `3x+1` to `3x-1`, and a four-way mod-$24$ cyclic-shift law for genus characters of $C(\mathbf{v})$—**yet yield ZERO global obstruction separating `3x+1` from cycle-bearing or escaping `qx+d` maps.** Four independent structural barriers seal this continent:

1. **$(L, S)$-Only Denominator Blindness `[P]`:** The discriminant classification, four-parity representations, Gauss genus counts $2^{\mu(D)-1}$, and exact prime-ideal orders $\mathrm{ord}_{\mathrm{Cl}^+(D_2)}([\mathfrak{p}_2]) \in \{S-2, 2(S-2)\}$ depend strictly on $(L, S)$ and hold identically for every odd $q \ge 3$ and every offset $d$—blind to `3x+1` vs `3x+d` and blind to the permutation $\mathbf{v}$.
2. **Exact Mirror-Twin Involution & $2$-Adic Cube Universality `[P][C]`:** Under $d \mapsto -d$, the indefinite Syracuse transfer form maps $f_{q,d,v} \mapsto \bar{f}_{q,d,v} = [f_{q,d,v}]^{-1}$, forcing `3x+1` and `3x-1` to share identical discriminants, narrow/wide class numbers $h^+(D), h(D)$, Pell unit norms $N(\epsilon_D)$, Lagrange cycle lengths $\ell_{\mathrm{Lag}}$, and group orders for every $v \ge 1$. Simultaneously, 4-window $3$-torsion cubes and 5-window principal-genus cubes on $[1, 2^{14}-1]$ converge identically across `3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1` to the universal $\mathrm{Geom}(1/2)$ cube law.
3. **Homogeneity-Breaking Genus-Character Cancellation `[P][C]`:** For every odd prime $p \mid \Delta(L, S)$, the genus character $\chi_p(C(\mathbf{v}))$ obeys an exact four-way mod-$24$ multiplicative shift law (strictly rotation-invariant when $p \equiv \pm 1 \pmod{24}$). Precisely when $p \mid C(\mathbf{v})$ (the `3x+1` divisibility condition), $\chi_p(C(\mathbf{v}))$ vanishes identically, and the affine $+d$ term in $2^{v_t} x_{t+1} = 3 x_t + d$ breaks multiplicative homogeneity: in genuine-cancellation real cycles ($|\Delta| \nmid d$, `51` cycles), orbit elements match uniform genus admissibility (`51.72%` vs `50%`, $Z = +0.62$), uniform principal-genus occupancy (`34.55%` vs `35.68%`, $Z = -0.32$), and matched Dirichlet representation counts (`mean r_D = 2.131` vs `2.045`).
4. **Empirical Real-Cycle Atlas Indistinguishability `[C][R]`:** Across all `212` primitive `3x+d` cycles ($|d| \le 199$, $L \ge 5$) and `41` primitive `5x+d` cycles ($|d| \le 49$, $L \ge 5$), all eight rotation-invariant Bhargava-cube and quadratic-form invariants sit inside the matched $\mathcal{G}(L, S)$ and $\mathcal{P}(\mathbf{v})$ envelopes (`max |Z_Stouffer| = 1.17` in Stratum B $d > 0$, `1.48` in Stratum B $d < 0$, `1.61` across all `212` `3x+d` cycles, `1.05` across `5x+d`).

---

## 0. Core Engine Verification & Universal Closed-Form Bhargava Cube Theorem

The shared exact-arithmetic engine (`bqf_core.h`, `int64_t` / `__int128`) implements definite Gauss reduction (with Bhargava's orientation-preserving map $(-a, -b, -c) \mapsto (a, -b, c)$ on negative-definite forms), indefinite Gauss–Lagrange reduction $\rho$ and canonical reduced-cycle identification, exact Gauss composition in $\mathrm{Cl}^+(D)$ for both $D < 0$ and $D > 0$, exact Bhargava $2\times 2\times 2$ cube slicing $Q_i(x, y) = -\det(M_i x + N_i y)$, and exact Gauss genus counting $2^{\mu(D)-1}$ for fundamental and non-fundamental discriminants.

- **Theorem P0 (Universal Closed-Form Bhargava Cube Reconstruction) `[P]`:** Let $f_1 = (a_1, b_1, c_1)$ and $f_2 = (a_2, b_2, c_2)$ be any two primitive binary quadratic forms of common non-square discriminant $D$ (definite or indefinite, fundamental or non-fundamental). Set $s = (b_1 + b_2)/2$, $d = \gcd(|a_1|, |a_2|, |s|)$, $a_1' = a_1/d$, $a_2' = a_2/d$, let $f_1 \circ f_2 = (a_1' a_2', b_3, c_3)$ be their unreduced Gauss composition, and define
  $$y_1 = \frac{s}{d}, \qquad y_2 = \frac{b_1 - b_3}{2 a_1'}, \qquad y_3 = \frac{b_2 - b_3}{2 a_2'}, \qquad z = \frac{y_1 y_2 - c_1}{a_2'}.$$
  Then $y_1, y_2, y_3, z \in \mathbb{Z}$, and the $2\times 2\times 2$ integer cube $A$ with front/back slices
  $$M_1 = \begin{pmatrix} 0 & d \\ a_1' & y_3 \end{pmatrix}, \qquad N_1 = \begin{pmatrix} a_2' & y_2 \\ y_1 & z \end{pmatrix}$$
  has exact orthogonal slicings $Q_1 = f_1$, $Q_2 = f_2$, $Q_3 = (a_1' a_2', -b_3, c_3) = (f_1 \circ f_2)^{-1}$, satisfying $\mathrm{Disc}(Q_1) = \mathrm{Disc}(Q_2) = \mathrm{Disc}(Q_3) = D$ and $[Q_1][Q_2][Q_3] = [1]$ in $\mathrm{Cl}^+(D)$.
  *Proof:* Direct expansion of $-\det(M_i x + N_i y)$ yields $A_1 = d a_1' = a_1$, $A_2 = d a_2' = a_2$, $A_3 = a_1' a_2'$, $B_1 = d y_1 + a_1' y_2 - a_2' y_3 = b_1$, $B_2 = d y_1 - a_1' y_2 + a_2' y_3 = b_2$, and $B_3 = -d y_1 + a_1' y_2 + a_2' y_3 = -b_3$. The three Gauss congruences $b_3 \equiv b_1 \pmod{2a_1'}$, $b_3 \equiv b_2 \pmod{2a_2'}$, and $s b_3 \equiv (b_1 b_2 + D)/2 \pmod{2 a_1' a_2' d}$ guarantee $y_2, y_3, z \in \mathbb{Z}$ and $C_1 = y_1 y_2 - a_2' z = c_1$; discriminant invariance $D_1 = D_2 = D_3 = D$ then forces $C_2 = c_2$ and $C_3 = c_3$. $\square$

| Engine Self-Test `[C]` | Scope | Discrepancies |
|---|---|---:|
| Textbook class numbers $h(D), h^+(D), N(\epsilon_D)$ | `41` imaginary & real benchmarks ($D \in [-503, 385]$) | **0** |
| Gauss Genus Theorem $|\mathrm{Cl}^+(D)[2]| = 2^{\mu(D)-1}$ (imaginary) | All `2,500` discriminants $D \in [-5000, -3]$ | **0** |
| Gauss Genus Theorem $|\mathrm{Cl}^+(D)[2]| = 2^{\mu(D)-1}$ (real) | All `956` non-square discriminants $D \in [5, 2000]$ | **0** |
| Universal Bhargava Cube Law $[Q_1][Q_2][Q_3] = [1]$ (Theorem P0) | `20` discriminants (imag/real, fund/non-fund), `1,521` compositions | **0** |
| Dirichlet representation formula $r_D(n) = w(D)\sum_{k\mid n}(D/k)$ vs brute-force | `10` Collatz discriminants, `908` coprime $n \le 120$ | **0** |

---

## 1. Collatz Cycle-Denominator Class Groups $\mathrm{Cl}^+(D)$ & Prime-Ideal Order Laws

Let $\Delta = \Delta_q(L, S) = 2^S - q^L \neq 0$ for odd $q \ge 3$, $L \ge 1$, $S \ge 3$.

- **Theorem P1 (Exact Mod-8 Classification, Four-Parity Representation & Prime-Divisor Reciprocity for $\Delta = 2^S - 3^L$) `[P]`:**
  For all $L \ge 1$ and $S \ge 3$:
  1. **Mod-8 residue:** $\Delta \equiv 5 \pmod 8$ when $L$ is odd (so $+\Delta \equiv 5 \pmod 8$ is a discriminant with $(2)$ inert, while $D_2 = -3\Delta \equiv 1 \pmod 8$ is a discriminant with $(2)$ splitting and $(3)$ ramifying); $\Delta \equiv 7 \pmod 8$ when $L$ is even (so $D_2 = -\Delta \equiv 1 \pmod 8$ is a discriminant with $(2)$ splitting). More generally, for every odd $q \ge 3$, the canonical discriminant $D_2(L, S) = -\Delta_q$ ($L$ even) or $-q\Delta_q$ ($L$ odd) satisfies **$D_2(L, S) \equiv 1 \pmod 8$ universally**.
  2. **Four-parity representation:** Writing $S = 2m + \varepsilon_S$ and $L = 2r + \varepsilon_L$ ($\varepsilon_S, \varepsilon_L \in \{0, 1\}$), $\Delta = 2^S - 3^L$ is unconditionally represented by $x^2 - y^2$ (hence composite for $S \ge 4$ except $(L,S)=(2,4)$, $\Delta=7$), $x^2 - 3y^2$, $2x^2 - y^2$, or $2x^2 - 3y^2$ according to $(\varepsilon_S, \varepsilon_L) = (0,0), (0,1), (1,0), (1,1)$.
  3. **Prime-divisor reciprocity:** Every odd prime $p \mid \Delta$ satisfies $\left(\frac{2}{p}\right)^S = \left(\frac{3}{p}\right)^L$, forcing $\left(\frac{3}{p}\right) = +1$ ($p \equiv \pm 1 \pmod{12}$) when $(S,L)$ is (even, odd), $\left(\frac{2}{p}\right) = +1$ ($p \equiv \pm 1 \pmod 8$) when (odd, even), and $\left(\frac{6}{p}\right) = +1$ ($p \equiv \pm 1, \pm 5 \pmod{24}$) when (odd, odd). $\square$

- **Theorem P2 (Exact Prime-Ideal Order Divisibility & Unconditional Class-Number Lower Bound) `[P]`:**
  For every odd $q \ge 3$, $L \ge 1$, $S \ge 3$ with $\Delta = 2^S - q^L \neq 0$, let $D_2 = -\Delta$ ($L$ even) or $D_2 = -q\Delta$ ($L$ odd). Because $D_2 \equiv 1 \pmod 8$, $(2) = \mathfrak{p}_2 \bar{\mathfrak{p}}_2$ splits into invertible prime ideals in $\mathcal{O}_{D_2}$ (even when $D_2$ is non-fundamental, since $D_2$ is odd).
  1. **Even $L = 2r$:** The primitive element $\beta = \frac{q^r + \sqrt{-\Delta}}{2} \in \mathcal{O}_{-\Delta}$ satisfies $N(\beta) = \frac{q^{2r} + \Delta}{4} = +2^{S-2} > 0$, forcing $\mathfrak{p}_2^{S-2} = (\beta)$ strictly principal and
     $$\mathrm{ord}_{\mathrm{Cl}^+(-\Delta)}([\mathfrak{p}_2]) \mid (S - 2).$$
     Whenever $\Delta > 2^{(S+2)/2}$ (which holds for all $\Delta > 0$ with $q = 3$ except $(L,S) \in \{(2,4), (3,5), (5,8)\}$), no proper divisor $m \le (S-2)/2$ satisfies $2^m \ge \Delta/4$, forcing **exact equality $\mathrm{ord}_{\mathrm{Cl}(-\Delta)}([\mathfrak{p}_2]) = S - 2$** and **$(S - 2) \mid h(-\Delta)$**.
  2. **Odd $L = 2r + 1$:** The primitive element $\gamma = \frac{q^{r+1} + \sqrt{-q\Delta}}{2} \in \mathcal{O}_{-q\Delta}$ satisfies $N(\gamma) = q \cdot 2^{S-2} > 0$, and $(q) = \mathfrak{p}_q^2$ ramifies, forcing **$[\mathfrak{p}_2]^{S-2} = [\mathfrak{p}_q] \in \mathrm{Cl}^+(-q\Delta)[2]$** and
     $$\mathrm{ord}_{\mathrm{Cl}^+(-q\Delta)}([\mathfrak{p}_2]) \mid 2(S - 2).$$
     Whenever $\Delta > \max(q+1, 2^{(S+2)/2})$, $[\mathfrak{p}_q] \neq [1]$ and no proper divisor of $2(S-2)$ can kill $[\mathfrak{p}_2]$, forcing **exact equality $\mathrm{ord}_{\mathrm{Cl}(-q\Delta)}([\mathfrak{p}_2]) = 2(S - 2)$** and **$2(S - 2) \mid h(-q\Delta)$**.
  3. **Even $S = 2m$ ($q = 3$):** In $\mathcal{O}_{+\Delta}$ ($L$ odd) or $\mathcal{O}_{+4\Delta}$ (all $L$), $\Delta \equiv 1 \pmod 3$, so $(3) = \mathfrak{p}_3 \bar{\mathfrak{p}}_3$ splits and $N(2^m + \sqrt{\Delta}) = +3^L > 0$, forcing **$\mathrm{ord}_{\mathrm{Cl}^+(D_3)}([\mathfrak{p}_3]) \mid L$** (with exact equality $= L$ whenever $\Delta < 0$ and $|\Delta| > 4\cdot 3^{\lfloor L/2 \rfloor}$). $\square$

Across **all `144` pairs $(L, S)$** with $0 < |2^S - 3^L| \le 100{,}000$ (`L <= 25, S <= 45`) plus **`99` pairs** for $q \in \{5, 7\}$, Instrument 1 verifies Theorems P1, P2, and Gauss's Genus Theorem with **`0` errors** (`64/64` exact equalities in $\Delta > 2^{S-1}$, `55/55` even-$S$ $\mathfrak{p}_3$-order divisibilities, `14` negative-Pell vs `48` positive-Pell real discriminants when $\Delta < 0$). Selected critical-strip and benchmark rows:

| $L$ | $S$ | $\Delta = 2^S - 3^L$ | $D_2$ | $h^+(D_2)$ | $2^{\mu-1}$ | $\mathrm{ord}([\mathfrak{p}_2])$ | Bound | Regime | $\mathrm{ord}([\mathfrak{p}_3])$ ($S$ even) |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| 2 | 4 | $+7$ | $-7$ | 1 | 1 | 1 | 2 | div | 2 ($\mid 2$) |
| 2 | 5 | $+23$ | $-23$ | 3 | 1 | **3** | 3 | **EXACT** | — |
| 3 | 5 | $+5$ | $-15$ | 2 | 2 | 2 | 6 | div | — |
| 4 | 7 | $+47$ | $-47$ | 5 | 1 | **5** | 5 | $\Delta > 2^{4.5}$ | — |
| 5 | 6 | $-179$ | $+537$ | 2 | 2 | 2 | 8 | real | **5** ($= L$) |
| 5 | 8 | $+13$ | $-39$ | 4 | 2 | 4 | 12 | div | 1 ($\mid 5$) |
| 6 | 10 | $+295$ | $-295$ | 8 | 2 | **8** | 8 | $\Delta > 2^{6}$ | 2 ($\mid 6$) |
| 7 | 11 | $-139$ | $+417$ | 2 | 2 | 2 | 18 | real | — |
| 7 | 12 | $+1909$ | $-5727$ | 40 | 4 | **20** | 20 | $\Delta > 2^{7}$ | 1 ($\mid 7$) |
| 8 | 13 | $+1631$ | $-1631$ | 44 | 2 | **11** | 11 | $\Delta > 2^{7.5}$ | — |
| 9 | 14 | $-3299$ | $+9897$ | 6 | 2 | 6 | 24 | real | **9** ($= L$) |
| 10 | 16 | $+6487$ | $-6487$ | 42 | 2 | **14** | 14 | $\Delta > 2^{9}$ | 2 ($\mid 10$) |
| 12 | 19 | $-7153$ | $+7153$ | 2 | 2 | 1 | 17 | real | — |

**Barrier (`R1` refuted `[R]`):** Every class-group, genus, and prime-ideal order property in Theorems P1–P2 is a pure function of $(q, L, S)$, holding identically for all offsets $d$ (including `3x+5` at $\Delta = 5, 13$ and `3x-1` at $\Delta = -139$) and all parity permutations $\mathbf{v}$, and yields zero obstruction to `3x+1` cycles.

---

## 2. Collatz Bhargava $2\times 2\times 2$ Cubes & Indefinite Transfer Quadratic Forms

### 2(a). Triply-Symmetric ($3$-Torsion) & Doubly-Symmetric (Principal-Genus) Trajectory Cubes

Along any Syracuse valuation stream $(v_0, v_1, \dots)$, define:
- **4-window triply-symmetric cube $H_t(\mathbf{v})$:** $c_{ijk} = v_{t+i+j+k}$ ($i, j, k \in \{0, 1\}$), whose three slicings are identically the Hessian form $Q_t = (v_{t+1}^2 - v_t v_{t+2},\; v_{t+1}v_{t+2} - v_t v_{t+3},\; v_{t+2}^2 - v_{t+1}v_{t+3})$.
- **5-window doubly-symmetric cube $A_t(\mathbf{v})$:** $M_1 = \begin{pmatrix} v_t & v_{t+1} \\ v_{t+2} & v_{t+3} \end{pmatrix}$, $N_1 = \begin{pmatrix} v_{t+1} & v_{t+2} \\ v_{t+3} & v_{t+4} \end{pmatrix}$, satisfying $M_3 = M_1^T, N_3 = N_1^T \implies Q_3 = Q_1$.

- **Theorem P3 (Exact Trajectory $3$-Torsion, Principal-Genus & Universal $\mathrm{Geom}(1/2)$ Convergence Laws) `[P]`:**
  1. Whenever $H_t(\mathbf{v})$ is projective ($\mathrm{cont}(Q_t) = 1$) and non-square, Bhargava's cube law forces **$[Q_t]^3 = [1]$ in $\mathrm{Cl}^+(D_t)$** (every projective 4-window lands in the $3$-torsion subgroup $\mathrm{Cl}^+(D_t)[3]$).
  2. Whenever $A_t(\mathbf{v})$ is projective ($\mathrm{cont}(Q_1) = \mathrm{cont}(Q_2) = 1$) and non-square, Bhargava's cube law forces **$[Q_2] = [Q_1]^{-2} \in (\mathrm{Cl}^+(D_t))^2$** (every second slicing lands unconditionally in the **principal genus**).
  3. Because $2$-adic valuation encoding conjugates $T_{q,d}$ on $\mathbb{Z}_2^\times$ to the $(q, d)$-independent i.i.d. $\mathrm{Geom}(1/2)$ valuation shift, the finite-window distribution of $(D_t, h^+(D_t), \text{elliptic fraction}, \text{nontrivial } 3\text{-torsion fraction})$ over odd $x_0 \in [1, 2^K - 1]$ converges as $K \to \infty$ to the **exact same universal $\mathrm{Geom}(1/2)$ law** for all odd $(q, d)$. $\square$

Exhaustive evaluation on all `8,192` odd starts $x_0 \in [1, 2^{14}-1]$ per family (`40,960` trajectory cubes + `100,000` $\mathrm{Geom}(1/2)$ reference cubes) confirms **`0` errors** across all `74,936` projective $H_t$ cubes and **`0` errors** across all `59,401` projective $A_t$ cubes (while non-projective $H_t$ cubes with $\mathrm{cont}(Q_t) > 1$ satisfy $[Q_{\mathrm{prim}}]^3 = [1]$ in only `59.1%` of cases, sharply verifying Bhargava's projectivity hypothesis):

| Family | $H_t$ Sq% | $H_t$ Ell% | $H_t$ Hyp% | $H_t$ LawErr | Nontriv `3Tor%` | $H_t$ Mean $\ln(1+|D|)$ | $H_t$ Mean $h^+$ | $A_t$ LawErr | $A_t$ NonPrin% | $A_t$ Mean $\ln(1+|D|)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 31.64% | 7.62% | 60.74% | **0** | 4.61% | 3.5777 | 1.7706 | **0** | 29.21% | 3.2872 |
| `3x-1` | 31.63% | 7.62% | 60.75% | **0** | 4.78% | 3.5804 | 1.7539 | **0** | 28.78% | 3.2869 |
| `3x+5` | 31.68% | 7.64% | 60.68% | **0** | 4.61% | 3.5787 | 1.7484 | **0** | 29.15% | 3.2835 |
| `5x+1` | 31.54% | 7.68% | 60.78% | **0** | 4.83% | 3.5783 | 1.7615 | **0** | 28.99% | 3.2873 |
| `7x+1` | 31.58% | 7.62% | 60.80% | **0** | 4.64% | 3.5806 | 1.7705 | **0** | 28.92% | 3.2901 |
| `Geom(1/2)` | 31.81% | 7.59% | 60.59% | **0** | 4.83% | 3.5799 | 1.7637 | **0** | 29.14% | 3.2828 |

All five families collapse onto the exact $\mathrm{Geom}(1/2)$ distribution (`R2` refuted `[R]`).

### 2(b). Indefinite Syracuse Transfer Forms $f_{q,d,v}(x,y) = q x^2 + d x y - 2^v y^2$

- **Theorem P4 (Mirror-Twin Involution, Exact Prime-Power Identity & Unique $q=3$ Double-Reducibility) `[P]`:**
  For odd $q \ge 3$, odd $d$ with $\gcd(q, d) = 1$, and $v \ge 1$, consider $f_{q,d,v}(x, y) = q x^2 + d x y - 2^v y^2$ of discriminant $D_{q,d,v} = d^2 + q \cdot 2^{v+2} > 0$:
  1. **Mirror-twin symmetry ($d \mapsto -d$):** $f_{q,-d,v}(x, y) = f_{q,d,v}(x, -y) = \bar{f}_{q,d,v}(x, y)$ represents the exact inverse class $[f_{q,d,v}]^{-1} \in \mathrm{Cl}^+(D_{q,d,v})$. Hence `3x+d` and `3x-d` (in particular **`3x+1` and `3x-1`**) share **identical** $D$, $h^+(D)$, $h(D)$, fundamental unit norm $N(\epsilon_D) \in \{\pm 1\}$, Gauss genus vector, Lagrange reduced cycle length $\ell_{\mathrm{Lag}}$, and group order $\mathrm{ord}_{\mathrm{Cl}^+(D)}([f])$.
  2. **Prime-power identity ($|d| = 1$):** Since $D = 1 + q \cdot 2^{v+2} \equiv 1 \pmod 8$, $(2) = \mathfrak{p}_2 \bar{\mathfrak{p}}_2$ splits, and applying $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ maps $f_{q,\pm 1,v}$ to $(-2^v, \mp 1, q)$, forcing **$[f_{q,\pm 1,v}] = [-1] \cdot [\mathfrak{p}_2]^{\mp v}$ in $\mathrm{Cl}^+(D)$** (where $[-1] = [(-1, b, c)]$ is the class of negative-norm forms).
  3. **Exact reducibility classification ($|d| = 1$, prime $q$):** $D = 1 + q\cdot 2^{v+2} = u^2 \iff (u-1)(u+1) = q\cdot 2^{v+2} \iff 2^v = q \pm 1$. Thus $q = 3$ is the **unique** odd prime with two reducible valuations ($v = 1, D = 25$ and $v = 2, D = 49$; strictly non-square for all $v \ge 3$), whereas $q = 5$ ($v = 2, D = 81$) and $q = 7$ ($v = 3, D = 225$) have one each—yet `3x+1` and `3x-1` share this exact signature identically. $\square$

Instrument 2(b) verifies Theorem P4 across `42` non-square $(q, d, v)$ triples (**`0` errors** on mirror-twin involution; **`34/34` exact matches** on $[f_{q,\pm 1,v}] = [-1]\cdot[\mathfrak{p}_2]^{\mp v}$, refuting `R3` `[R]`):

| Family | $v$ | $D = d^2 + q 2^{v+2}$ | $h^+(D)$ | $h(D)$ | $N(\epsilon_D)$ | Genera | $\ell_{\mathrm{Lag}}(f)$ | $\mathrm{ord}([f])$ | Mirror `d -> -d` | $[-1][\mathfrak{p}_2]^{\mp v}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| `3x+1` / `3x-1` | 1, 2 | 25, 49 | — | — | — | — | reducible | — | exact ($5^2, 7^2$) | — |
| `3x+1` / `3x-1` | 3 | 97 | 1 | 1 | $-1$ | 1 | 18 | 1 | **EXACT** | **EXACT** |
| `3x+1` / `3x-1` | 4 | 193 | 1 | 1 | $-1$ | 1 | 30 | 1 | **EXACT** | **EXACT** |
| `3x+1` / `3x-1` | 5 | 385 | 4 | 2 | $+1$ | 4 | 10 | 2 | **EXACT** | **EXACT** |
| `3x+1` / `3x-1` | 7 | 1537 | 4 | 2 | $+1$ | 2 | 26 | 4 | **EXACT** | **EXACT** |
| `3x+1` / `3x-1` | 9 | 6145 | 4 | 4 | $-1$ | 2 | 42 | 4 | **EXACT** | **EXACT** |
| `3x+1` / `3x-1` | 10 | 12289 | 1 | 1 | $-1$ | 1 | 390 | 1 | **EXACT** | **EXACT** |
| `5x+1` | 4 | 321 | 6 | 3 | $+1$ | 2 | 6 | 6 | **EXACT** | **EXACT** |
| `7x+1` | 5 | 897 | 8 | 4 | $+1$ | 4 | 6 | 4 | **EXACT** | **EXACT** |

---

## 3. Gauss Genus Characters & Dirichlet Representation Numbers on $C(\mathbf{v})$ and Real Cycles

### 3(a). Exact Four-Way Cyclic-Shift Genus-Character Law & Equidistribution

- **Theorem P5 (Four-Way Mod-24 Cyclic-Shift Genus-Character Law & Cancellation Breakdown) `[P]`:**
  Let $\Delta = 2^S - 3^L$, let $p \mid \Delta$ be any odd prime, and let $\sigma(\mathbf{v}) = (v_1, \dots, v_{L-1}, v_0)$ denote cyclic shift of $\mathbf{v} \in \mathbb{Z}_{\ge 1}^L$. Then $2^{v_0} C(\sigma(\mathbf{v})) = 3 C(\mathbf{v}) + \Delta$ identically in $\mathbb{Z}$, so modulo $p \mid \Delta$:
  $$\chi_p\bigl(C(\sigma(\mathbf{v}))\bigr) = \left(\frac{3}{p}\right)\left(\frac{2}{p}\right)^{v_0} \chi_p\bigl(C(\mathbf{v})\bigr), \qquad \prod_{t=0}^{L-1} \left(\frac{3}{p}\right)\left(\frac{2}{p}\right)^{v_t} = \left(\frac{3^L 2^S}{p}\right) = \left(\frac{2^{2S}}{p}\right) = +1.$$
  Consequently, $\chi_p(C(\mathbf{v}))$ partitions into four exact mod-$24$ shift regimes:
  1. **$p \equiv \pm 1 \pmod{24}$:** $\chi_p(C(\mathbf{v}))$ is **strictly rotation-invariant** across all $L$ shifts;
  2. **$p \equiv \pm 7 \pmod{24}$:** $\chi_p(C(\mathbf{v}))$ **strictly alternates sign** at every step (forcing $L$ even);
  3. **$p \equiv \pm 11 \pmod{24}$:** $\chi_p(C(\mathbf{v}))$ **flips sign iff $v_t$ is odd**;
  4. **$p \equiv \pm 5 \pmod{24}$:** $\chi_p(C(\mathbf{v}))$ **flips sign iff $v_t$ is even**.
  *Obstruction-killing mechanism:* Precisely when $p \mid C(\mathbf{v})$ (required for every prime $p \mid \Delta$ in a `3x+1` cycle), $\chi_p(C(\mathbf{v})) = 0$ vanishes identically, while the cycle orbit $2^{v_t} x_{t+1} = 3 x_t + d$ breaks multiplicative homogeneity mod $p$ whenever $p \nmid d$. Moreover, scaling $d \mapsto k d$ ($\gcd(k, 6) = 1$) multiplies every genus character of $x_t$ by $\left(\frac{k}{p}\right)$, sweeping uniformly across all $2^{\mu-1}$ genera. $\square$

Instrument 3 verifies Theorem P5 across **`55,000` random bridges $\times$ all $L$ shifts** covering all four mod-$24$ regimes with **`0` errors**. On large-orbit pairs ($\binom{S-1}{L-1} > 10^6$), even the strictly rotation-invariant characters ($p \equiv \pm 1 \pmod{24}$) and joint multi-prime genus vectors are completely equidistributed (`[C]`):

| $(L, S)$ | Prime $p \mid \Delta$ | Mod-24 Regime | Shift LawErr | $p \mid C(\mathbf{v})$% | $\chi_p = +1$% | $Z_{50/50}$ |
|---|---|---|---:|---:|---:|---:|
| $(12, 19)$ | $311$ | $p \equiv -1 \pmod{24}$ (INVARIANT) | **0** | 0.16% | 48.64% | `-1.92` |
| $(17, 27)$ | $14303$ | $p \equiv -1 \pmod{24}$ (INVARIANT) | **0** | 0.00% | 50.56% | `+0.79` |
| $(18, 29)$ | $137$ | $p \equiv -7 \pmod{24}$ (ALTERNATING) | **0** | 0.52% | 50.70% | `+0.99` |
| $(19, 31)$ | $2254513$ | $p \equiv +1 \pmod{24}$ (INVARIANT) | **0** | 0.00% | 48.12% | `-2.66` |
| $(20, 32)$ | $13$ | $p \equiv -11 \pmod{24}$ (FLIP odd $v$) | **0** | 7.60% | 50.35% | `+0.47` |
| $(8, 13)$ | $7, 233$ | Joint 2-prime $(++, +-, -+, --)$ | **0** | — | `1114 / 1062 / 1045 / 1047` | $\chi^2_3 = 2.92$ |
| $(10, 16)$ | $13, 499$ | Joint 2-prime $(++, +-, -+, --)$ | **0** | — | `1115 / 1135 / 1155 / 1167` | $\chi^2_3 = 1.37$ |
| $(17, 27)$ | $5, 14303$ | Joint 2-prime $(++, +-, -+, --)$ | **0** | — | `979 / 1001 / 952 / 1036` | $\chi^2_3 = 3.82$ |

*(Note: Small-combinatorial pairs such as $(7, 11, p = 139)$ have only $\binom{10}{6} = 210$ total compositions, whose exact finite population has `58.3%` $\chi_{139} = +1$; this finite-population skew disappears cleanly once $\binom{S-1}{L-1} \gg 10^4$.)*

### 3(b). Real Primitive `3x+d` Cycle Genus Occupancy & Dirichlet Representations $r_{D_2}(x_t)$

Exhaustive scanning recovers **`122` primitive `3x+d` cycles** ($|d| \le 199$, $L \ge 2$, $0 < |\Delta| \le 50{,}000$), cleanly splitting into **`51` genuine-cancellation cycles** ($|\Delta| \nmid d$, the `3x+1`-like regime including `3x-1` at $x_{\min}=17$, `3x-23` at $L=12, S=19, \Delta=-7153 = -23 \cdot 311$, and `3x+11` at $x_{\min}=13$) and **`71` $d$-supplied cycles** ($|\Delta| \mid d$, where $x_t = (d/\Delta) C(\sigma^t \mathbf{v})$ inherits the finite-population skew of small $(L, S)$ such as $d = -139$):

- **Genuine-cancellation cycles (`51` cycles, `319` coprime orbit elements):**
  - Genus-admissible $\left(\frac{D_2}{x_t}\right) = +1$: **`165 / 319 = 51.72%`** vs uniform `50.00%` (**`$Z = +0.62$`**).
  - Principal genus conditioned on genus-admissible (`gen >= 2`, `n = 165`): **`57 / 165 = 34.55%`** vs uniform expectation `58.88` (`35.68%`, **`$Z = -0.32$`**).
  - Exact witness of Theorem P5 on real cycles: for $d = -23$ at $(L=12, S=19, \Delta = -23 \cdot 311)$, $23 \equiv -1 \pmod{24}$ divides $\gcd(d, \Delta)$, so $\left(\frac{x_t}{23}\right)$ is locked constant around each 12-step orbit—producing `5` cycles with `100.0%` principal genus among admissible elements and `3` cycles with `0.0%`!
- **Imaginary fundamental $D_2 < 0$ Dirichlet representations (`229` real cycle elements vs `1,696` matched odd integers):**
  - Real cycle elements: $r_{D_2}(x_t) > 0$ in **`50.66%`**, mean $r_{D_2}(x_t) = \mathbf{2.131}$ (`3x+5` at $x_{\min}=19$: `100%`, mean `3.33`; `3x+5` at $x_{\min}=23$: `33.3%`, mean `1.33`; `3x+11` at $x_{\min}=13$: `62.5%`, mean `2.00`).
  - Matched odd integers coprime to $D_2$: $r_{D_2}(n) > 0$ in **`39.86%`**, mean $r_{D_2}(n) = \mathbf{2.045}$.

Real `3x+d` cycles freely populate both principal and non-principal genera and both representable ($r_{D_2} > 0$) and non-representable ($r_{D_2} = 0$) integers (`R4` refuted `[R]`).

---

## 4. Stratified Real-Cycle Bhargava & Binary Quadratic Form Atlas

Exhaustive scanning of odd $x \in [1, 10^5]$ across all odd $|d| \le 199$ ($\gcd(3, d) = 1$) recovers all **`212` primitive `3x+d` cycles ($L \ge 5$, $\max L = 80$)**—`92` in Stratum A ($x_{\min} < |d|$, $d > 0$), **`0` in Stratum A ($d < 0$)** (exact empty-stratum law: $(3x_{\min}+d)/2 \ge x_{\min} \implies x_{\min} \ge |d|$ `[P]`), `41` in Stratum B ($x_{\min} \ge |d|$, $d > 0$), and `79` in Stratum B ($x_{\min} \ge |d|$, $d < 0$)—plus **`41` primitive `5x+d` cycles** ($|d| \le 49$, $L \ge 5$, odd $x \le 5\times 10^4$).

On every cyclic parity vector $\mathbf{v}$, we evaluate eight strictly rotation-invariant, genuinely arrangement-sensitive invariants:
1. `bh4_logD`, `bh4_ellip`, `bh4_3tor`: mean $\ln(1+|D_t|)$, elliptic fraction ($D_t < 0$), and nontrivial $3$-torsion fraction ($[Q_t] \neq [1]$, $[Q_t]^3 = [1]$) of the 4-window triply-symmetric Bhargava cube $H_t(\mathbf{v})$;
2. `bh5_logD`, `bh5_ellip`: mean $\ln(1+|D_t|)$ and elliptic fraction of the 5-window doubly-symmetric cube $A_t(\mathbf{v})$;
3. `hankel_h`, `hankel_lag`: mean exact $h^+(D_t^{\mathrm{prim}})$ and Lagrange cycle length of the cyclic Hankel form $v_t x^2 + (v_{t+1}+v_{t+2})xy + v_{t+3} y^2$;
4. `qform_lag`: mean exact Lagrange cycle length of the $q$-weighted 2-step form $2^{\min(v_t,7)} x^2 + (2^{\min(v_{t+1},7)} - q)xy - q y^2$.

**Atlas Self-Tests (`[C]`):** Bit-exact rotation invariance across all $L$ shifts of all `253` cycles holds to **`max err = 2.665e-15`**; the 4-window $3$-torsion identity $[Q_t]^3 = [1]$ holds with **`0` errors** across all projective cubes of all `253` cycles; Stratum A ($d < 0$) for `3x+d` is identically empty (`n = 0`).

Testing against $M_{\mathrm{null}} = 500$ exact uniform $\mathcal{G}(L, S)$ cyclic bridges and $500$ multiset permutations $\mathcal{P}(\mathbf{v})$ per cycle yields **complete null agreement across every invariant and every stratum (`R5` refuted `[R]`)**:

| Bhargava / BQF Invariant | Stratum ($n$) | Mean Obs | $\Delta$ vs $\mathcal{G}(L,S)$ | $Z_{\mathrm{Stouf}}(\mathcal{G})$ | $\Delta$ vs $\mathcal{P}(\mathbf{v})$ | $Z_{\mathrm{Stouf}}(\mathcal{P})$ |
|---|---|---:|---:|---:|---:|---:|
| `bh4_logD` | A (`92`) / B+ (`41`) / B$-$ (`79`) | 3.845 / 2.817 / 2.601 | `+0.000` / `+0.034` / `+0.043` | `-0.50` / `+0.17` / `+0.86` | `-0.019` / `+0.042` / `+0.045` | `-0.45` / `+0.32` / `+0.91` |
| `bh4_ellip` | A (`92`) / B+ (`41`) / B$-$ (`79`) | 0.088 / 0.059 / 0.066 | `+0.007` / `-0.013` / `+0.001` | `+1.12` / `-0.87` / `+0.14` | `+0.007` / `-0.007` / `+0.001` | `+1.13` / `-0.40` / `-0.09` |
| `bh4_3tor` | A (`92`) / B+ (`41`) / B$-$ (`79`) | 0.035 / 0.006 / 0.005 | `-0.002` / `+0.000` / `+0.002` | `+0.22` / `+0.04` / `+1.44` | `-0.001` / `+0.000` / `+0.002` | `+0.38` / `-0.57` / `+0.75` |
| `bh5_logD` | A (`92`) / B+ (`41`) / B$-$ (`79`) | 3.549 / 2.566 / 2.326 | `+0.013` / `+0.046` / `+0.021` | `+0.02` / `+0.61` / `+0.39` | `-0.020` / `+0.033` / `+0.021` | `-0.39` / `+0.78` / `+0.43` |
| `bh5_ellip` | A (`92`) / B+ (`41`) / B$-$ (`79`) | 0.088 / 0.028 / 0.031 | `+0.016` / `-0.011` / `+0.000` | `+1.95` / `-0.98` / `+0.17` | `+0.014` / `-0.006` / `-0.001` | `+2.54` / `-0.43` / `+0.06` |
| `hankel_h` | A (`92`) / B+ (`41`) / B$-$ (`79`) | 1.268 / 1.021 / 0.982 | `-0.007` / `-0.004` / `+0.020` | `-0.14` / `+0.22` / `+0.87` | `-0.016` / `-0.004` / `+0.022` | `-0.54` / `+0.43` / `+0.89` |
| `hankel_lag` | A (`92`) / B+ (`41`) / B$-$ (`79`) | 1.735 / 1.327 / 1.296 | `-0.059` / `-0.017` / `+0.029` | `-1.03` / `+0.06` / `+1.03` | `-0.086` / `-0.004` / `+0.039` | `-1.58` / `+0.39` / `+1.48` |
| `qform_lag` | A (`92`) / B+ (`41`) / B$-$ (`79`) | 17.528 / 5.839 / 3.808 | `+1.458` / `+0.408` / `-0.305` | `+1.34` / `+1.17` / `-1.02` | `+0.521` / `-0.015` / `-0.179` | `+0.31` / `-0.74` / `-1.24` |

Summary of maximum $|Z_{\mathrm{Stouffer}}|$ across all 8 invariants $\times$ 2 nulls:
- **`3x+d` Stratum B ($d > 0$, `n = 41`):** $\max |Z| = \mathbf{1.17}$
- **`3x+d` Stratum B ($d < 0$, `n = 79`):** $\max |Z| = \mathbf{1.48}$
- **`3x+d` ALL (`n = 212`):** $\max |Z| = \mathbf{1.61}$
- **`5x+d` ALL (`n = 41`):** $\max |Z| = \mathbf{1.05}$
- **`3x+d` Stratum A ($d > 0$, `n = 92`):** $\max |Z| = \mathbf{2.54}$ (`bh5_ellip` vs $\mathcal{P}(\mathbf{v})$, Bonferroni-adjusted $p = 0.18$; opposite sign $Z = -0.43$ in Stratum B $d > 0$).

The raw mean separation between Stratum A and Stratum B (`qform_lag`: `17.53` vs `5.84` vs `3.81`; `bh4_logD`: `3.85` vs `2.82` vs `2.60`) is completely absorbed by the bridge slope $S/L$: matched $\mathcal{G}(L, S)$ and $\mathcal{P}(\mathbf{v})$ ensembles reproduce every shift to within pure sampling noise.

---

## Refuted Hypotheses Ledger `[R]`

| ID | Refuted Hypothesis | Decisive Disproof / Evidence |
|---|---|---|
| `R1` | Class-group order of $[\mathfrak{p}_2], [\mathfrak{p}_3]$ or Gauss genus structure of $\Delta = 2^S - 3^L$ separates `3x+1` from cycling `3x+d` or `5x+1` maps | **Theorems P1–P2 `[P]`:** Exact order laws ($\mathrm{ord}([\mathfrak{p}_2]) = S-2$ or $2(S-2)$ for $\Delta > 2^{(S+2)/2}$) depend purely on $(q, L, S)$, verified on `144` $q=3$ pairs + `99` $q \in \{5,7\}$ pairs (`0` errors). |
| `R2` | Bhargava $2\times 2\times 2$ trajectory cubes ($3$-torsion $H_t$ or principal-genus $A_t$) distinguish `3x+1` from `3x-1`, `3x+5`, `5x+1`, `7x+1` | **Theorem P3 `[P][C]`:** All 5 families satisfy $[Q_t]^3 = [1]$ (`0/74,936` errs) and $[Q_2] = [Q_1]^{-2}$ (`0/59,401` errs) and converge identically to the universal $\mathrm{Geom}(1/2)$ cube law on $[1, 2^{14}-1]$. |
| `R3` | Indefinite Syracuse transfer forms $f_{q,d,v}(x,y) = qx^2 + dxy - 2^v y^2$ distinguish `3x+1` from `3x-1` via Pell units, class numbers, or Lagrange cycles | **Theorem P4 `[P][C]`:** Mirror-twin involution $f_{q,-d,v} = \bar{f}_{q,d,v}$ forces identical $D, h^+, h, N(\epsilon_D), \ell_{\mathrm{Lag}}, \mathrm{ord}([f])$ across all `42` tested triples (`0` errors). |
| `R4` | Gauss genus characters $\chi_p$ or Dirichlet representation numbers $r_{D_2}(x_t)$ obstruct `3x+1`-like cancellation cycles | **Theorem P5 & Audit `[P][C]`:** Divisibility $p \mid C(\mathbf{v})$ kills $\chi_p(C(\mathbf{v})) \equiv 0$; across `51` genuine-cancellation real cycles, genus admissibility (`51.72%`, $Z=+0.62$), principal genus (`34.55%` vs `35.68%`, $Z=-0.32$), and Dirichlet $r_{D_2}$ (`2.131` vs `2.045`) are statistically null. |
| `R5` | Real primitive `3x+d` or `5x+d` cycles depart from matched cyclic bridges $\mathcal{G}(L, S)$ or permutations $\mathcal{P}(\mathbf{v})$ on Bhargava or BQF invariants | **Atlas `[C]`:** All 8 rotation-invariant metrics are null across `212` `3x+d` cycles (Stratum B $d>0$: $\max|Z|=1.17$; Stratum B $d<0$: $1.48$; ALL: $1.61$) and `41` `5x+d` cycles ($\max|Z|=1.05$). |

---

## Verdict

**ELIMINATION FILTER TEST 433 (`C406`): ELIMINATED (Clean Negative Barrier; 0 LOC Lean).**
Binary quadratic forms, Gauss composition, Bhargava $2\times 2\times 2$ cubes, Lagrange indefinite infrastructure, Dirichlet representation numbers, and Gauss Genus Theory illuminate striking exact algebraic structures on Collatz denominators, numerators, and trajectories (Theorems P0–P5), **but cannot obstruct nontrivial `3x+1` cycles or divergent orbits:**
- Denominator class-group orders and genus counts depend solely on $(q, L, S)$, blind to $d = 1$ vs $d \neq 1$;
- Indefinite transfer forms are locked by exact $d \mapsto -d$ inverse-class mirror symmetry (`3x+1` $\leftrightarrow$ `3x-1`), while local trajectory Bhargava cubes obey the $(q, d)$-independent $\mathrm{Geom}(1/2)$ law;
- Global genus characters of $C(\mathbf{v})$ vanish identically at the exact divisibility condition $p \mid C(\mathbf{v})$, and real primitive cycles across every stratum sit inside the matched random cyclic-bridge and permutation envelopes.

---

## Reproducibility

All computations live in `bqf_core.h` and four standalone ISO C11 programs (`inst1_disc_classgroup.c`, `inst2_bhargava_transfer.c`, `inst3_genus_reps.c`, `inst4_cycle_atlas.c`), compiled via `replay.sh` with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` (`0` warnings) and executed under `ulimit -v 240000` and `timeout 12s` per binary. Deterministic SplitMix64 seed `0xC40620260433ULL` reproduces all matched null ensembles bit-for-bit. Full build + verification replay exits **`0`** in **`4.136 s`** (`0.026s` + `0.118s` + `0.349s` + `1.151s` binary execution).
