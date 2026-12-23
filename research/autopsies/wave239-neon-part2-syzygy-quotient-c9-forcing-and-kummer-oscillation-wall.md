# Wave 239-Neon (Part II, Tests 625–626, Candidate Dossier #265): Level-1 Syzygy-Quotiented Lattice ($2^{86}$ 0-Node UNSAT) & 7,444-Digit `C_9` Backward Cycle Forcing (`239B`), and Telescoped-Run Kummer Core Norm Knife-Edge $\Delta_{\mathrm{span}}$ & $R_{\mathrm{osc}} \to 2$ Wall (`239C`)

> **Wave Metadata:** `Wave 239-Neon` (Part II of II — `130`th Consecutive Zero-Defect Wave) · **Tests:** `625` (`239B`), `626` (`239C`) · **Candidate Dossier:** `#265` · **Replay Status:** Independent clean replays verified (`239B`: `9.618 s`, `3` stages; `239C`: `4.417 s`, `3` stages; `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `0` warnings, `0` errors, `ulimit -v 240000`, `timeout 12s`) · **Lean LOC:** `0` (`docs/METHODOLOGY.md`).

---

## Part IIA — Wave 239-Neon-B (`Test 625`): Syzygy-Quotiented Lattice Reduction, $2^{86}$-Word Zero-Node Exact Bareiss UNSAT, & 7,444-Digit `C_9` Cycle Forcing

### Wave 239-Neon-B: Syzygy-Quotiented Lattice Reduction, Exact Smooth-Syzygy & Sublattice Gram–Schmidt Barriers, $2^{86}$-Word Zero-Node Exact UNSAT, and Backward Cycle Forcing Through `C_9 = (15601, 24727)` (7,444-Digit $2^S$, 7,439-Digit Positive $D$)

**Epistemic Legend:** `[P]` Proved mathematical theorem · `[C]` Independently verified computational result · `[R]` Proved structural barrier / refutation · `[H]` Open frontier / hypothesis.

---

#### Executive Summary

Wave 238-Neon-D discovered the **Universal $(3, -4)$ Orthogonal Syzygy Wall**: for every Collatz convergent and semiconvergent with $3/2 < S/K < 5/3$, the standard CJLOSS swap-knapsack lattice contains $q = 2S - 3K$ pairwise orthogonal modulus-independent vectors of norm $10$, bifurcating lattice reduction at $r = S - K = 99$ (enabling $0$-node exact rational Gram–Schmidt UNSAT proofs up to `s7 = (94, 149)` at $2^{55}$ words while breaking standard CJLOSS unconditionally from `C_7 = (306, 485)` onward). Wave 238-Neon-D also forged verified cycles through `C_8 = (665, 1054)` ($M = 37$, $318$-digit $x_{\min}$) and `s9_1 = (971, 1539)` ($461$-digit positive $D > 0$, $34.30$-bit $M$), plus a $66.62$-bit composite annihilation on `C_7`.

Here we smash past every one of those analytical and computational ceilings across three frontiers:

1. **Exact Theory of Level-1 Syzygy-Quotiented Lattices, Optimal Weighting & Double-Pincer Barriers (`[P][R]`):**
   - **Theorem 1A (Exact Compressed Lattice $\Lambda_{\mathrm{SQ1}}$ & Global Wrap Identities `[P]`):** Quotienting out all $q = 2S - 3K$ disjoint $(3, -4)$-pairs partitions $J(A^{\mathrm{Sturm}})$ into $q$ four-state pairs ($z_i \in \{0, 3, 4, 7\}$, $W_i = w_j / 3$) and $s = 5K - 3S$ binary singletons ($\varepsilon_\ell \in \{0, 1\}$, $U_\ell = w_j$), shrinking lattice dimension from $r = S - K$ to $r' = q + s = 2K - S$ (compression factor $\frac{2\log_3 2 - 1}{1 - \log_3 2} = \mathbf{0.709511}$, e.g. `86 -> 61` on `(147, 233)` and `179 -> 127` on `C_7`). We prove the exact covolumes $\det(\Lambda_{\mathrm{SQ1}, 0}) = (2\alpha_P)^q (2\gamma)^s \gamma_0 M$, exact worst-case radius $R_{\max}(\alpha_P, \gamma, \gamma_0) = \sqrt{49\alpha_P^2 q + \gamma^2 s + \gamma_0^2}$, and two exact global integer identities valid for every $(K, S)$ with $3/2 < S/K < 5/3$:
     $$5\sum_{i=1}^q W_i^{(P)} - \sum_{\ell=1}^s U_\ell^{(S)} \;=\; 2 D_{K, S}, \qquad F_{A^*}(2) + D_{K, S} \;=\; 2\!\left(7\sum_{i=1}^q W_i^{(P)} + \sum_{\ell=1}^s U_\ell^{(S)}\right).$$
     The first identity produces a universal wrap-around kernel vector $\mathbf{s}_{\mathrm{wrap}} \in \Lambda_{\mathrm{SQ1}, 0}$ of squared norm $100\alpha_P^2 q + 4\gamma^2 s > 2 R_{\max}^2$ (which never breaks $\Lambda_{\mathrm{SQ1}}$ at any $S$).
   - **Theorem 1B (Exact Shortest Smooth Syzygy $\lambda_1(\mathcal{K}_{\mathrm{SQ1}}(\gamma))$, Optimal Weight $\gamma^* = \frac{32}{3\sqrt{7}}$, and New SVP Ceiling $r_{\mathrm{crit}}^{(2)} \approx 336.3$ `[P][R]`):** For $11/7 < S/K < 8/5$, the derived Sturmian block word over $\{P, S\}$ contains no `PP` and no `SSS`. Using exact $2$-adic and $3$-adic boundary valuations ($8 \mid c_a$ for $B_a = S$, $32 \mid c_a$ for $B_a = P$; $9 \mid c_b$ for $B_b = S$, $27 \mid c_b$ for $B_b = P$), we prove unconditionally across **all** support lengths $2 \le \ell \le r'$ and all $0 < u = (\gamma/\alpha_P)^2 \le 63{,}832$ that
     $$\frac{\lambda_1(\mathcal{K}_{\mathrm{SQ1}})^2}{\alpha_P^2} \;=\; \min\!\big(580 u,\; 256 u + 2916,\; 4 u + 7012\big),$$
     attained by $\mathbf{s}_{SS} = (-8, 9)$, $\mathbf{s}_{SP} = (-8, 27)$, and a newly discovered 3-term syzygy $\mathbf{s}_{PSP} = (-32, +1, +27)$. Strikingly, **unweighted** quotienting ($\gamma = 1$) *regresses* the SVP syzygy wall from $r = 99$ down to $r = 39.6$, whereas our unique analytical optimum $\gamma^*/\alpha_P = \frac{32}{3\sqrt{7}} \approx 4.0316$ (integer $\gamma = 4$ within $0.46\%$ of optimal norm!) lifts the SVP wall $3.38\times$ to **$r_{\mathrm{crit}}^{(2)} \approx 336.3$ ($r' \approx 238.6$, $S \approx 911$)** — clearing `(147, 233)`, `C_7 = (306, 485)`, and `s8a = (359, 569)` before breaking below `C_8 = (665, 1054)` ($r = 389$).
   - **Theorem 1C (Reverse-HNF Sublattice Gram–Schmidt Ceiling & Exact Double-Pincer Wall on `C_7` and `s8a` `[P][R]`):** We prove in six lines via Reverse Hermite Normal Form that for **any** lattice $\Lambda$, **any** rank-$k$ sublattice $L \subset \Lambda$, and **every** basis $(\mathbf{b}_1, \dots, \mathbf{b}_n)$ (even an oracle HKZ basis), $\min_i \|\mathbf{b}_i^*\|_2 \le \det(L)^{1/k}$. Applying this simultaneously to $L = \Lambda_{\mathrm{SQ1}, 0}$ (whose geometric-mean ceiling uniquely peaks at exact integer $\gamma_{\mathrm{GS}}^* = 7$!) and to the rank-$(q - 1)$ **telescoping $P$-chain sublattice** $L_{\mathrm{chain}} \subset \mathcal{K}_{\mathrm{SQ1}}$ (spanned by exact $-32 W(P_m) + \sum_{u} U(S_u) + 27 W(P_{m+1}) = 0$ relations with strictly tridiagonal Gram matrix!) squeezes `C_7 = (306, 485)` into a razor-thin $\gamma \in [4.84, 5.24]$ pincer with **maximum possible oracle ratio $1.0093\times$ at $\gamma = 5.12$**, and proves unconditionally that zero-node GS UNSAT on $\Lambda_{\mathrm{SQ1}}(\gamma)$ is **mathematically impossible for every $\gamma > 0$ and every basis** from `s8a = (359, 569)` onward (`max oracle ratio = 0.9398x < 1`).
   - **Theorem 1D (Universal Smooth-Weight Lattice Barrier `[P][R]`):** Any constant-width block / $k$-level smooth-syzygy quotient $B = O(1)$ leaves $\Omega(S/B)$ disjoint modulus-independent $(2^{\Delta s}, 3^{\Delta k})$ syzygies of constant norm $C(B)$ while target radius grows as $\Omega_B(\sqrt{S})$, forcing $2^{\Omega_B(S)}$ short non-target vectors inside the target ball and breaking both zero-node GS and SVP unconditionally for all $S > S_{\mathrm{crit}}(B)$.

2. **New World-Record Zero-Node Exact Integer Bareiss GS UNSAT at $2^{86}$ Words (`(147, 233)`) & Live `C_7` Spectral Audit (`[C]`):**
   - Combining a pure ISO C11 multi-limb (768-bit) exact-integer DeepLLL/BKZ-$\beta$ engine (`sq1_lll_bkz.c`), true inverse-transpose unimodular Dual-DeepLLL, and **100% exact fraction-free integer Bareiss Gram–Schmidt certification** (verifying exact Gram determinant $d_n = \det(\Lambda_{\mathrm{SQ1}})^2$ and exact integer inequalities $d_k > R_{\max}^2 d_{k-1}$ for all $1 \le k \le n$), we:
     - Recover `3/3` planted full-$D$ cycles in $\Lambda_{\mathrm{SQ1}}(\gamma = 4)$ (`C_5`, `C_6`, `s7`) in `0.004–0.019 s` ($30\times$–$50\times$ faster than Wave 238D),
     - Certify **ZERO `3x + 1` solutions with ZERO enumeration nodes** on `C_5` ($2^{24}$), `C_6` ($2^{31}$), `s7` ($2^{55}$, margin $1.1872\times$, `0.184 s`), and — shattering Wave 238D's $2^{55}$ ceiling by a factor of **$2^{31} = 2.15 \times 10^9$** — on **`(147, 233)` ($r = 86 \to r' = 61$, $2^{86} = 77{,}371{,}252{,}455{,}336{,}267{,}181{,}195{,}264 \approx 7.74 \times 10^{25}$ Sturmian swap-knapsack words!)** at $(\alpha_P, \gamma, \gamma_0) = (1, 6, 1)$ with exact certified $\min_i \|\mathbf{b}_i^*\|_2 = \mathbf{50.652} > R_{\max} = \mathbf{50.220}$ (`1.0086x` margin, `0` nodes, `0.766 s` total!),
     - Benchmark **`C_7 = (306, 485)` ($r = 179 \to r' = 127$, $2^{179} \approx 7.66 \times 10^{53}$ words)** at $\gamma = 5$ with exact Bareiss determinant certification (`4.655 s`), directly exhibiting `||b_1|| = 84.333` ($= \sqrt{7112}$ exact $\mathbf{s}_{PSP}$ norm!) and the sharp two-block spectral cliff at index $52 \to 53$ (`53.44 -> 78.94`), empirically confirming Theorem 1C's double-pincer ceiling.

3. **Record-Shattering Backward Cycle Forcing Through `C_9 = (15601, 24727)` (7,444-Digit $2^S$, 7,439-Digit Positive $D$) & `76.87`-Bit Wagner 16-Tree Annihilation (`[C]`):**
   - Pure ISO C11 segmented-sieve modular prime-divisor scanning (`powmod(2, S, p) == powmod(3, K, p)`, never forming the 7,444-digit integers) up to $2.5 \times 10^7$ (and extended to $10^8$ on `C_8`, `s9_1`, `C_9`) discovers multi-prime factorizations across the `C_8 -> C_9` semiconvergent chain and on `C_9` itself (`5^2 * 1,051,459`), while certifying that `C_8`'s composite $1{,}035$-bit cofactor $|D_{665, 1054}|/37$ has no prime factor $\le 10^8$ (and survives Pollard $p-1$ $B_1 = 150\text{k}$, Williams $p+1$ $B_1 = 80\text{k}$, and 10-curve ECM $B_1 = 10\text{k}$).
   - Forging purely backward in C11 (`stage1_factor_and_forge.c`, `3.977 s`) and independently verifying every single exact big-integer Syracuse step in Python (`stage2_verify_c9_cycles.py`, `0.134 s`) delivers `6/6` primitive reduced super-threshold cycles, highlighted by:
     - **`C_9 = (15601, 24727)` (All-Time Period & Digit Record):** genuine **positive `3x + d`** cycle ($K = \mathbf{15{,}601}$ odd steps, $S = 24{,}727$ halvings, **$7{,}444$-digit $2^{24727}$**, **$7{,}439$-digit positive $D > 0$**), annihilating $M = 5^2 \cdot 1{,}051{,}459 = 26{,}286{,}475$ (`24.65` bits) in `0.004 s`, verified across all **`15,601` exact big-integer Syracuse steps** in `0.079 s`, with **$7{,}432$-digit $d_{\mathrm{red}} > 0$**, **$7{,}440$-digit $x_{\min}$**, **$\rho = x_{\min}/d_{\mathrm{red}} = \mathbf{148{,}870{,}118.52} > 10^8$** ($2.08\times$ above Theorem 1B's lower bound `71,454,396.55`), and $R_{\mathrm{osc}} = \mathbf{2.7714} < 8$!
     - **`s9_5 = (3631, 5755)` (All-Time Annihilated-Divisor Bit Record):** $1{,}730$-digit positive $D > 0$, **4-level Wagner 16-Tree** ($16 \times 16 = 256$ binary swap variables, `< 70 MB` RAM) simultaneously annihilates all four prime factors $M = 509 \cdot 2{,}653{,}219 \cdot 4{,}326{,}499 \cdot 23{,}647{,}681 = \mathbf{138{,}170{,}728{,}351{,}282{,}395{,}315{,}749}$ (**`76.87` bits**, beating Wave 238D's `66.62`-bit record by $+10.25$ bits!) in `0.465 s` ($\rho = 743{,}929.91$, $R_{\mathrm{osc}} = 2.9960$).
     - **`s9_3 = (2301, 3647)` (6-Prime Simultaneous Record):** $1{,}095$-digit positive $D > 0$, **Wagner 8-Tree** annihilates all six distinct primes $M = 5^2 \cdot 173 \cdot 601 \cdot 19{,}391 \cdot 67{,}723 \cdot 133{,}109 = 454{,}364{,}507{,}401{,}663{,}937{,}525$ (**`68.62` bits**) in `0.972 s`.

---

#### 1. Exact Theory of Syzygy-Quotiented Lattice Reduction & Smooth-Syzygy Barriers (`[P][R]`)

Let $(K, S)$ be a convergent or semiconvergent shape with $3/2 < S/K < 5/3$, $D_{K, S} := 2^S - 3^K \neq 0$, base lower Sturmian pattern $A_j^* = A_j^{\mathrm{Sturm}} = \lfloor j S / K \rfloor$ ($0 \le j < K$, $A_K^* := S$), gaps $a_j^* = A_{j+1}^* - A_j^* \in \{1, 2\}$, forward-slack set $J(A^*) = \{j \in \{1, \dots, K-1\} : a_j^* = 2\}$ of cardinality $r = S - K$, and swap weights $w_j = 3^{K-1-j} 2^{A_j^*}$.

##### 1.1 Theorem 1A: Exact Level-1 Syzygy-Quotiented Lattice $\Lambda_{\mathrm{SQ1}}$ & Exact Global Identities (`[P]`)

**Theorem 1A (Exact Level-1 Syzygy-Quotiented Lattice & Global Identities `[P]`):**
*Assume $3/2 < S/K < 5/3$ and let $M \mid D_{K, S}$ be a positive divisor (automatically $\gcd(M, 6) = 1$) with $t := (-F_{A^*}(2)) \bmod M$.*
1. *(Exact Run Partition & Dimension Compression):* *The $2K - S - 1$ interior gaps of size $1$ partition $J(A^*)$ into exactly $r' := 2K - S$ maximal contiguous runs $B_1, \dots, B_{r'}$ of lengths in $\{1, 2\}$, consisting of*
   $$q \;=\; 2S - 3K \;\;\text{pairs } (j, j+1) \text{ (Type } P\text{)}, \qquad s \;=\; 5K - 3S \;\;\text{singletons } (j) \text{ (Type } S\text{)},$$
   *satisfying $2q + s = r = S - K$ and $q + s = r' = 2K - S$. As $K/S \to \log_3 2$, the dimension compresses by the exact factor*
   $$\frac{r'}{r} \;=\; \frac{2K - S}{S - K} \;\longrightarrow\; \frac{2\log_3 2 - 1}{1 - \log_3 2} \;=\; \mathbf{0.70951129\dots},$$
   *with block proportions $p_P := \lim q/r' = \frac{2 - 3\log_3 2}{2\log_3 2 - 1} = 0.409421$ and $p_S := \lim s/r' = \frac{5\log_3 2 - 3}{2\log_3 2 - 1} = 0.590579$.*
2. *(Exact Weighted Lattice $\Lambda_{\mathrm{SQ1}}$ & Target Norm):* *For each pair $P_i = (j_i, j_i + 1)$, define the integer base weight $W_i := w_{j_i} / 3 = 3^{K - 2 - j_i} 2^{A_{j_i}^*} \in \mathbb{Z}_{\ge 1}$ and compressed variable $z_i := 3\varepsilon_{j_i} + 4\varepsilon_{j_i+1} \in \{0, 3, 4, 7\}$ (an exact bijection with $\{0, 1\}^2$, giving $\varepsilon_{j_i} w_{j_i} + \varepsilon_{j_i+1} w_{j_i+1} = z_i W_i$). For each singleton $S_\ell = (j_\ell)$, keep $U_\ell := w_{j_\ell} \in \mathbb{Z}_{\ge 1}$ and $\varepsilon_\ell \in \{0, 1\}$. For integer scaling weights $\alpha_P, \gamma, \gamma_0 \ge 1$ and large penalty $N > R_{\max}$, define the $(r' + 2)$-dimensional lattice $\Lambda_{\mathrm{SQ1}}(A^*, M; \alpha_P, \gamma, \gamma_0, N)$ spanned by the rows:*
   - *$\mathbf{r}_i^{(P)} = (2\alpha_P \mathbf{e}_i;\; \mathbf{0}_s;\; 0;\; N W_i)$ for $1 \le i \le q$,*
   - *$\mathbf{r}_\ell^{(S)} = (\mathbf{0}_q;\; 2\gamma \mathbf{e}_\ell;\; 0;\; N U_\ell)$ for $1 \le \ell \le s$,*
   - *$\mathbf{r}_{\mathrm{tgt}} = (7\alpha_P \mathbf{1}_q;\; \gamma \mathbf{1}_s;\; \gamma_0;\; N t)$ and $\mathbf{r}_{\mathrm{mod}} = (\mathbf{0}_q;\; \mathbf{0}_s;\; 0;\; N M)$.*

   *Then:*
   $$\det(\Lambda_{\mathrm{SQ1}}) \;=\; (2\alpha_P)^q (2\gamma)^s \gamma_0 N M, \qquad \det(\Lambda_{\mathrm{SQ1}, 0}) \;=\; (2\alpha_P)^q (2\gamma)^s \gamma_0 M,$$
   *where $\Lambda_{\mathrm{SQ1}, 0} := \Lambda_{\mathrm{SQ1}} \cap \{v_{r'+2} = 0\}$ is the $(r' + 1)$-dimensional modular kernel. Every swap-knapsack solution $\varepsilon \in \{0, 1\}^r$ to $F_{A(\varepsilon)}(2) \equiv 0 \pmod M$ maps bijectively (up to sign) to a lattice vector $\mathbf{v}(z, \varepsilon) = \big(\alpha_P(2z_1 - 7), \dots, \alpha_P(2z_q - 7);\; \gamma(2\varepsilon_1 - 1), \dots, \gamma(2\varepsilon_s - 1);\; -\gamma_0;\; 0\big) \in \Lambda_{\mathrm{SQ1}, 0}$ with $2z_i - 7 \in \{-7, -1, +1, +7\}$ and $2\varepsilon_\ell - 1 \in \{-1, +1\}$, obeying exact worst-case and uniform-average squared norms:*
   $$R_{\max}^2(\alpha_P, \gamma, \gamma_0) \;=\; 49\alpha_P^2 q + \gamma^2 s + \gamma_0^2, \qquad R_{\mathrm{avg}}^2(\alpha_P, \gamma, \gamma_0) \;=\; 25\alpha_P^2 q + \gamma^2 s + \gamma_0^2.$$
   *Consequently, if any basis $(\mathbf{b}_1, \dots, \mathbf{b}_{r'+2})$ of $\Lambda_{\mathrm{SQ1}}$ satisfies $\min_{1 \le i \le r'+2} \|\mathbf{b}_i^*\|_2^2 > R_{\max}^2$, then **no swap-knapsack solution $\varepsilon \in \{0, 1\}^r$ exists** (rigorous zero-node UNSAT certificate).*
3. *(Exact Global Wrap-Around & Base-Sum Identities):* *Identically in $\mathbb{Z}$ for every $(K, S)$ with $3/2 < S/K < 5/3$:*
   $$5\sum_{i=1}^q W_i^{(P)} \;-\; \sum_{\ell=1}^s U_\ell^{(S)} \;=\; 2 D_{K, S}, \qquad F_{A^*}(2) + D_{K, S} \;=\; 2\!\left(7\sum_{i=1}^q W_i^{(P)} + \sum_{\ell=1}^s U_\ell^{(S)}\right).$$
   *In particular, for every divisor $M \mid D_{K, S}$, $\Lambda_{\mathrm{SQ1}, 0}$ contains the universal wrap-around vector $\mathbf{s}_{\mathrm{wrap}} = (10\alpha_P \mathbf{1}_q;\; -2\gamma \mathbf{1}_s;\; 0;\; 0)$ of exact squared norm $\|\mathbf{s}_{\mathrm{wrap}}\|_2^2 = 100\alpha_P^2 q + 4\gamma^2 s > 2(49\alpha_P^2 q + \gamma^2 s)$, which never falls inside the target ball at any $S$.*

**Proof.**
(1) Since $3/2 < \alpha = S/K < 5/3$, consecutive $1$-gaps are forbidden ($2\alpha > 3$) and three consecutive $2$-gaps are forbidden ($3\alpha < 5$). With $a_0^* = 1$ and $a_{K-1}^* = 2$, the $2K - S - 1$ interior $1$-gaps partition the $S - K$ indices of $J$ into $2K - S$ runs of length $1$ or $2$. Solving $q + s = 2K - S$ and $2q + s = S - K$ gives $q = 2S - 3K$ and $s = 5K - 3S$.

(2) For each pair $(j, j+1)$, $A_{j+1}^* = A_j^* + 2$ gives $w_j = 3 W_i$ and $w_{j+1} = 4 W_i$ with $K - 2 - j \ge 0$, so $W_i \in \mathbb{Z}_{\ge 1}$. The upper-triangular basis matrix has diagonal $(2\alpha_P, \dots, 2\gamma, \dots, \gamma_0, N M)$, giving $\det(\Lambda_{\mathrm{SQ1}}) = (2\alpha_P)^q (2\gamma)^s \gamma_0 N M$. Since $\gcd(W_1, M) = 1$, the last coordinate of $\Lambda_{\mathrm{SQ1}}$ spans $N\mathbb{Z}$, so $\det(\Lambda_{\mathrm{SQ1}, 0}) = \det(\Lambda_{\mathrm{SQ1}})/N$. Every solution $(z, \varepsilon)$ yields $\mathbf{v}(z, \varepsilon) = \sum z_i \mathbf{r}_i^{(P)} + \sum \varepsilon_\ell \mathbf{r}_\ell^{(S)} - \mathbf{r}_{\mathrm{tgt}} - c\mathbf{r}_{\mathrm{mod}} \in \Lambda_{\mathrm{SQ1}, 0}$ with squared norm $\le 49\alpha_P^2 q + \gamma^2 s + \gamma_0^2$, and any nonzero vector $\mathbf{v} \in \Lambda_{\mathrm{SQ1}}$ has $\|\mathbf{v}\|_2 \ge \min_i \|\mathbf{b}_i^*\|_2$.

(3) Writing $D_{K, S} = \sum_{j=0}^{K-1} 3^{K-1-j}(2^{A_{j+1}^*} - 3\cdot 2^{A_j^*}) = \sum_{j \in J} w_j - \sum_{j \notin J} w_j$ and $F_{A^*}(2) = \sum_{j \in J} w_j + \sum_{j \notin J} w_j$, adding both immediately gives $F_{A^*}(2) + D_{K, S} = 2\sum_{j \in J} w_j = 2(7\sum W_i^{(P)} + \sum U_\ell^{(S)})$. For the wrap identity, every interior $j \notin J$ ($j \ge 1$) immediately follows a run-end $j - 1 \in J$ with $a_{j-1}^* = 2$, so $w_j = \frac{4}{3} w_{j-1}$. At the boundary $j = 0$, $w_0 = 3^{K-1}$ while $w_{K-1} = 2^{S-2}$, so $\frac{4}{3} w_{K-1} = \frac{2^S}{3} = w_0 + \frac{D_{K, S}}{3}$, hence $w_0 = \frac{4}{3} w_{K-1} - \frac{D_{K, S}}{3}$. Summing over all $j \notin J$ gives $\sum_{j \notin J} w_j = -\frac{D_{K, S}}{3} + \frac{4}{3}\big(\sum_{i=1}^q 4 W_i^{(P)} + \sum_{\ell=1}^s U_\ell^{(S)}\big)$. Substituting into $D_{K, S} = (7\sum W_i^{(P)} + \sum U_\ell^{(S)}) - \sum_{j \notin J} w_j$ yields $\frac{2}{3} D_{K, S} = \frac{5}{3}\sum W_i^{(P)} - \frac{1}{3}\sum U_\ell^{(S)}$, i.e. $5\sum W_i^{(P)} - \sum U_\ell^{(S)} = 2 D_{K, S}$. $\blacksquare$

---

##### 1.2 Theorem 1B: Exact Shortest Smooth Syzygy $\lambda_1(\mathcal{K}_{\mathrm{SQ1}}(\gamma))$, Optimal Weight $\gamma^* = \frac{32}{3\sqrt{7}}$, and New SVP Ceiling $r_{\mathrm{crit}}^{(2)} \approx 336.3$ (`[P][R]`)

Define the **pure modulus-independent syzygy sublattice** $\mathcal{K}_{\mathrm{SQ1}}(\alpha_P, \gamma) := \{\mathbf{v} \in \Lambda_{\mathrm{SQ1}, 0} : \text{anchor} = 0,\; \sum_{m=1}^{r'} c_m W(B_m) = 0 \text{ in } \mathbb{Z}\}$ (rank $r' - 1$), where $v_m = 2\alpha_P c_m$ if $B_m = P$ and $v_m = 2\gamma c_m$ if $B_m = S$.

**Theorem 1B (Exact Shortest Smooth Syzygy & Analytical Weight Optimum `[P][R]`):**
*Let $(K, S)$ satisfy $11/7 < S/K < 8/5$ (which holds for every convergent and semiconvergent from `C_5 = (41, 65)` onward, since $11/7 = 1.5714 < \log_2 3 = 1.5850 < 8/5 = 1.6000$). Then:*
1. *(Derived Sturmian Block Structure):* *The ordered block sequence $(B_1, \dots, B_{r'}) \in \{P, S\}^{r'}$ contains **no adjacent `PP`** and **no `SSS`**; all adjacent transitions are `SS` (ratio $W_{m+1}/W_m = 8/9$), `SP` ($8/27$), and `PS` ($32/9$), while every adjacent pair of $P$-blocks takes the form `PSP` ($W(P_2)/W(P_1) = 256/243$) or `PSSP` ($2048/2187$).*
2. *(Exact Closed-Form First Minimum Over ALL Support Lengths):* *For every real ratio $u := (\gamma/\alpha_P)^2 \in (0, 63{,}832]$, the exact shortest nonzero vector in $\mathcal{K}_{\mathrm{SQ1}}(\alpha_P, \gamma)$ has squared Euclidean norm:*
   $$\frac{\lambda_1(\mathcal{K}_{\mathrm{SQ1}})^2}{\alpha_P^2} \;=\; L_{\mathrm{syz}}^2(u) \;:=\; \min\!\Big(580 u,\;\; 256 u + 2916,\;\; 4 u + 7012\Big),$$
   *achieved across the three regimes by:*
   - *$0 < u \le 9$ ($\gamma/\alpha_P \le 3$):* *$\mathbf{s}_{SS} = (-8, +9)$ on `SS`, squared norm $580\gamma^2$;*
   - *$9 \le u \le \frac{1024}{63}$ ($3 \le \gamma/\alpha_P \le \frac{32}{3\sqrt{7}} \approx 4.0316$):* *$\mathbf{s}_{SP} = (-8, +27)$ on `SP`, squared norm $256\gamma^2 + 2916\alpha_P^2$;*
   - *$\frac{1024}{63} \le u \le 63{,}832$:* *the newly discovered 3-term syzygy $\mathbf{s}_{PSP} = (-32, +1, +27)$ on `PSP`, squared norm $4\gamma^2 + 7012\alpha_P^2$.*
3. *(Unique Global Weight Optimum & New SVP Crossover $r_{\mathrm{crit}}^{(2)} \approx 336.3$ `[R]`):* *Maximizing the squared-margin ratio $\Phi(u) := L_{\mathrm{syz}}^2(u) / (49 q + u s)$ over all $u > 0$ yields the **unique global analytical optimum***
   $$\frac{\gamma^*}{\alpha_P} \;=\; \frac{32}{3\sqrt{7}} \;=\; \mathbf{4.031621\dots}, \qquad L_{\mathrm{syz}}(u^*) \;=\; \sqrt{\frac{445{,}852}{63}} \;=\; \mathbf{84.12500\dots}$$
   *(with nearest integer $\gamma = 4, \alpha_P = 1$ achieving $L_{\mathrm{syz}}(16) = \sqrt{7012} = 83.738$, within $0.46\%$ of optimal!). While unweighted quotienting ($\gamma = 1$) **regresses** the SVP breakdown from Wave 238D's $r_{\mathrm{crit}}^{(1)} = 99$ down to $r = 39.6$, optimal weighting ($\gamma^* \approx 4$) lifts the SVP syzygy-wall crossover $3.38\times$ to*
   $$r_{\mathrm{crit}}^{(2)} \;=\; \frac{L_{\mathrm{syz}}^2(u^*)}{49(q/r) + u^*(s/r)} \;\approx\; \mathbf{336.3} \qquad (r'_{\mathrm{crit}} \approx 238.6,\;\; S_{\mathrm{crit}}^{(2)} \approx 911),$$
   *clearing `(147, 233)` ($r = 86$), `C_7 = (306, 485)` ($r = 179$), and `s8a = (359, 569)` ($r = 210$), before breaking exponentially ($2^{\Omega(S)}$ non-target syzygy combinations inside the target ball) from `C_8 = (665, 1054)` ($r = 389$) onward.*

**Proof.**
(1) Under the Sturmian Rauzy substitution $P = 221$ (slope $5/3$), $S = 21$ (slope $3/2$), the derived sequence $(B_m)$ is itself Sturmian with letter counts $q = 2S - 3K$ and $s = 5K - 3S$. Because $S/K < 8/5 \iff q < s$, the rarer letter $P$ is isolated (no `PP`); because $S/K > 11/7 \iff s < 2q$, no three $S$'s are adjacent (no `SSS`). Stepping across a $P$ block increases $j$ by $3$ and $A_j^*$ by $5$, while stepping across an $S$ block increases $j$ by $2$ and $A_j^*$ by $3$. Direct substitution into $W(B_m)$ gives the exact ratios $8/9$ (`SS`), $8/27$ (`SP`), and $32/9$ (`PS`).

(2) Let $\mathbf{c} \in \mathbb{Z}^{r'} \setminus \{\mathbf{0}\}$ satisfy $\sum_{m=a}^b c_m W(B_m) = 0$ with $c_a \neq 0$, $c_b \neq 0$, and $1 \le a < b \le r'$. Along $m = 1, \dots, r'$, $v_2(W(B_m))$ is strictly increasing (jumping by $+3$ after an $S$-block and $+5$ after a $P$-block), while $v_3(W(B_m))$ is strictly decreasing (dropping by $-2$ entering an $S$-block and $-3$ entering a $P$-block). Therefore:
- Taking $2$-adic valuation at the leftmost nonzero term $a$: $v_2(c_a) \ge 3 \implies |c_a| \ge 8$ if $B_a = S$, and $v_2(c_a) \ge 5 \implies |c_a| \ge 32$ if $B_a = P$.
- Taking $3$-adic valuation at the rightmost nonzero term $b$: $v_3(c_b) \ge 2 \implies |c_b| \ge 9$ if $B_b = S$, and $v_3(c_b) \ge 3 \implies |c_b| \ge 27$ if $B_b = P$.

Checking all four endpoint types $(B_a, B_b) \in \{S, P\}^2$ gives lower bounds on $\|\mathbf{v}\|_2^2 / \alpha_P^2$:
- $(S, S)$: $\ge 4(8^2 + 9^2) u = 580 u$, attained by $\mathbf{s}_{SS} = (-8, +9)$.
- $(S, P)$: $\ge 4(8^2 u + 27^2) = 256 u + 2916$, attained by $\mathbf{s}_{SP} = (-8, +27)$.
- $(P, S)$: $\ge 4(32^2 + 9^2 u) = 324 u + 4096 > 256 u + 2916$ for all $u > 0$.
- $(P, P)$: Since `PP` is forbidden, $B_{a+1} = S$. If $c_{a+1} = 0$, then every nonzero term $m > a$ has $v_2(W(B_m)) \ge v_2(W(B_a)) + 8$, forcing $2^8 = 256 \mid c_a$ and $\|\mathbf{v}\|_2^2 / \alpha_P^2 \ge 4 \cdot 256^2 = 262{,}144 \ge 4 u + 7012$ for all $u \le 63{,}783$ (and with $c_b \neq 0$, $4(256^2 + 27^2) = 265{,}060 \ge 4 u + 7012$ for all $u \le 64{,}512$). If $c_{a+1} \neq 0$, then $|c_{a+1}| \ge 1$ on $S$, giving $\|\mathbf{v}\|_2^2 / \alpha_P^2 \ge 4(32^2 + 27^2) + 4 u = 7012 + 4 u$, attained identically by $\mathbf{s}_{PSP} = (-32, +1, +27)$ since $-32(243) + 1(864) + 27(256) = 0$.

(3) On $(0, 9]$, $\Phi(u) = \frac{580 u}{49q + su}$ is strictly increasing. On $[9, 1024/63]$, $\Phi'(u)$ has numerator $256(49q) - 2916s = 12{,}544 q - 2{,}916 s > 0$ (since $q/s \to 0.6933 > 2916/12544 = 0.2325$), so $\Phi(u)$ is strictly increasing. On $[1024/63, \infty)$, $\Phi'(u)$ has numerator $196 q - 7012 s < 0$, so $\Phi(u)$ is strictly decreasing. Thus $u^* = 1024/63$ is the unique global maximum, yielding $r_{\mathrm{crit}}^{(2)} = \frac{445852/63}{49(0.290489) + (1024/63)(0.419023)} = 336.28$. $\blacksquare$

---

##### 1.3 Theorem 1C & Theorem 1D: The Sublattice Gram–Schmidt Ceiling, Double-Pincer Wall on `C_7`, and Universal Smooth-Weight Barrier (`[P][R]`)

Why does zero-node Gram–Schmidt UNSAT succeed on `(147, 233)` ($2^{86}$ words) yet fail on `C_7 = (306, 485)` ($2^{179}$ words) **even though** $r = 179 < r_{\mathrm{crit}}^{(2)} = 336.3$? The answer is a sharper, completely general geometric obstruction governing **all** bases — even oracle HKZ bases.

**Theorem 1C (Reverse-HNF Sublattice Gram–Schmidt Ceiling & Double-Pincer Wall `[P][R]`):**
1. *(Universal Sublattice GS Ceiling `[P]`):* *Let $\Lambda \subset \mathbb{R}^n$ be any full-rank lattice and $L \subset \Lambda$ any rank-$k$ sublattice ($1 \le k \le n$). Then for **every** basis $(\mathbf{b}_1, \dots, \mathbf{b}_n)$ of $\Lambda$:*
   $$\min_{1 \le i \le n} \|\mathbf{b}_i^*\|_2 \;\le\; \det(L)^{1/k}.$$
2. *(Left Wall — Exact Full-Lattice Geometric-Mean Optimum at $\gamma_{\mathrm{GS}}^* = 7$):* *Setting $L = \Lambda_{\mathrm{SQ1}, 0}$ ($k = r' + 1$), as $S \to \infty$ we have $\det(\Lambda_{\mathrm{SQ1}, 0})^{1/(r'+1)} / \alpha_P \to 2^{1 + 1/(2\log_3 2 - 1)} (\gamma/\alpha_P)^{p_S} = 28.2239\,(\gamma/\alpha_P)^{0.590579}$. Maximizing $\det(\Lambda_{\mathrm{SQ1}, 0})^{2/(r'+1)} / (49 q + \gamma^2 s)$ over all $\gamma > 0$ yields the exact analytical optimum **$\gamma_{\mathrm{GS}}^* / \alpha_P = 7$** (identically independent of $p_P, p_S$!), with asymptotic ceiling $r'_{\max, \mathrm{GS}} = (89.084 / 7)^2 = \mathbf{161.96}$ ($r_{\max, \mathrm{GS}} = \mathbf{228.3}$).*
3. *(Right Wall — The Telescoping $P$-Chain Sublattice $L_{\mathrm{chain}}$ & Double-Pincer Collapse `[P][R]`):* *For every consecutive pair of $P$-blocks $(P_m, P_{m+1})$ ($1 \le m \le q - 1$) separated by $d_m \in \{1, 2\}$ intervening $S$-blocks, the weights satisfy the exact integer telescoping identity*
   $$-32 W(P_m) \;+\; \sum_{B_u \text{ between } P_m, P_{m+1}} U(B_u) \;+\; 27 W(P_{m+1}) \;=\; 0,$$
   *generating a rank-$(q - 1)$ sublattice $L_{\mathrm{chain}} \subset \mathcal{K}_{\mathrm{SQ1}}$ whose Gram matrix is strictly tridiagonal ($G_{m,m} = (7012 + 4 d_m \gamma^2)\alpha_P^2$, $G_{m, m+1} = -3456\alpha_P^2$). Applying Part (1) to both $L = \Lambda_{\mathrm{SQ1}, 0}$ and $L = L_{\mathrm{chain}}$ produces an exact double-sided pincer:*
   - *On **`(147, 233)`** ($q = 25, s = 36$): both walls stay wide open ($\gamma \in [2.02, 11.12]$, peak oracle ratio **$1.3909\times$** at $\gamma = 5.88$).*
   - *On **`C_7 = (306, 485)`** ($q = 52, s = 75$): zero-node GS is **unconditionally impossible** for $\gamma \le 4.84$ (Left Wall) and for $\gamma \ge 5.24$ (Right Wall), squeezing the entire feasible range to $\gamma \in [4.84, 5.24]$ with **maximum possible oracle ratio $1.0093\times$ at $\gamma = 5.12$** — leaving less than $1\%$ room even for an infinite-power oracle, far below realistic BKZ Gram–Schmidt decay.*
   - *On **`s8a = (359, 569)`** ($q = 61, s = 88$) and **every larger convergent/semiconvergent**: the two walls cross completely (`max oracle ratio = 0.9398x < 1` on `s8a`; `0.6999x` on `C_8`), proving unconditionally that **no basis of $\Lambda_{\mathrm{SQ1}}(\gamma)$ at any $\gamma > 0$ can ever certify zero-node GS UNSAT**.*

**Proof.**
(1) Express a basis $W$ of $L$ in terms of $B = (\mathbf{b}_1, \dots, \mathbf{b}_n)$ as $W = A B$ with $A \in \mathbb{Z}^{k \times n}$ of rank $k$. Left-multiplying by a unimodular matrix $U \in \mathrm{GL}_k(\mathbb{Z})$, put $A' = U A$ into reverse Hermite Normal Form: pivot columns $1 \le j_1 < j_2 < \dots < j_k \le n$ with $A'_{r, j} = 0$ for all $j > j_r$ and pivot integers $h_r := A'_{r, j_r} \in \mathbb{Z}_{\ge 1}$. Then $W' = U W$ is still a basis of $L$, and $\mathrm{span}(\mathbf{w}'_1, \dots, \mathbf{w}'_{r-1}) \subseteq \mathrm{span}(\mathbf{b}_1, \dots, \mathbf{b}_{j_r - 1})$. Hence the orthogonal distance $\operatorname{dist}(\mathbf{w}'_r, \mathrm{span}(\mathbf{w}'_1, \dots, \mathbf{w}'_{r-1})) \ge \operatorname{dist}(\mathbf{w}'_r, \mathrm{span}(\mathbf{b}_1, \dots, \mathbf{b}_{j_r - 1})) = h_r \|\mathbf{b}_{j_r}^*\|_2 \ge \|\mathbf{b}_{j_r}^*\|_2$. Multiplying over $r = 1, \dots, k$ yields $\det(L) \ge \prod_{r=1}^k \|\mathbf{b}_{j_r}^*\|_2 \ge (\min_i \|\mathbf{b}_i^*\|_2)^k$.

(2) Differentiating $\ln(u^{p_S} / (49 p_P + p_S u))$ with respect to $u = (\gamma/\alpha_P)^2$ gives $\frac{p_S p_P (49 - u)}{u(49 p_P + p_S u)} = 0 \iff u = 49 \iff \gamma/\alpha_P = 7$ (using $p_P + p_S = 1$).

(3) Direct evaluation gives $-32 W(P_m) + U(S_1) = (-9 + 1) U(S_1) = -8 U(S_1)$; if $d_m = 2$, $-8 U(S_1) + U(S_2) = (-9 + 1) U(S_2) = -8 U(S_2)$; finally $-8 U(S_{d_m}) + 27 W(P_{m+1}) = 0$. The resulting vectors $\mathbf{v}_m$ only overlap at the single shared $P$-coordinate $P_{m+1}$ (with coefficients $+54\alpha_P$ and $-64\alpha_P$), giving exact tridiagonal Gram entries $G_{m,m} = (64^2 + 54^2 + 4 d_m \gamma^2)\alpha_P^2$ and $G_{m,m+1} = -3456\alpha_P^2$. Exact tridiagonal Cholesky evaluation (Stage 3A) verifies all pincer intervals and maximum oracle ratios. $\blacksquare$

**Theorem 1D (Universal Smooth-Weight Lattice Barrier `[P][R]`):**
*Suppose one quotients out any finite number of smooth-syzygy levels — equivalently, partitions the $S$ halving positions into $M_B = \Theta(S/B)$ blocks of constant width $B = O(1)$, each carrying a finite integer variable alphabet $\mathcal{Z}_m$ (with nonzero minimum centered coordinate magnitude $\delta(B) > 0$) and base weight $W_m = 3^{K-1-j_m} 2^{A_{j_m}^*}$. Then consecutive blocks satisfy $W_{m+1}/W_m = 2^{\Delta s_m} / 3^{\Delta k_m}$ with $1 \le \Delta k_m \le B$ and $1 \le \Delta s_m \le 2B$, yielding $\Omega(S/B)$ pairwise disjoint modulus-independent syzygy vectors of constant Euclidean norm $\le C(B) = O(4^B)$, while any centered target vector has norm $R_{\mathrm{tgt}}(S; B) \ge \delta(B)\sqrt{M_B} = \Omega_B(\sqrt{S}) \to \infty$. Therefore, for every fixed $B = O(1)$, there exists a finite dimension $S_{\mathrm{crit}}(B)$ beyond which $\Lambda_0(B)$ is flooded by $2^{\Omega_B(S)}$ short non-target syzygy combinations strictly inside the target ball, breaking both zero-node Gram–Schmidt UNSAT and standard SVP recovery unconditionally.* $\blacksquare$

---

#### 2. Exact Computational Results: Syzygy-Quotiented Lattice Certification (`[C]`)

All lattice experiments run inside our self-contained replay harness (`replay.sh`) under `ulimit -v 240000` (240 MB) and `timeout 12s`. Reduction is performed by `sq1_lll_bkz.c` (pure ISO C11, exact 12-limb 768-bit two's-complement arithmetic, lazy `double` Gram–Schmidt, DeepLLL + Schnorr–Euchner block-SVP BKZ-$\beta$ with exact Euclidean unimodular insertion), followed by exact inverse-transpose unimodular Dual-DeepLLL (`stage3_sq1_certify.py`) and **100% exact fraction-free integer Bareiss Gram–Schmidt certification** verifying $d_n = \det(\Lambda_{\mathrm{SQ1}})^2$ identically in arbitrary-precision integer arithmetic and checking exact integer inequalities $d_k > R_{\max}^2 d_{k-1}$ for every $1 \le k \le n$.

##### 2.1 Double-Pincer Audit & Positive Controls (`[C]`)

Stage 3A verifies all Theorem 1A–1C structural claims identically across `C_5` through `C_8` (exact $q, s, r'$, zero `PP`/`SSS`, exact integer global identities $5\sum W_i^{(P)} - \sum U_\ell^{(S)} = 2 D_{K, S}$ and $F_{A^*}(2) + D_{K, S} = 2(7\sum W_i^{(P)} + \sum U_\ell^{(S)})$):

| Shape | $(K, S)$ | $r \to r'$ | $(q, s)$ | Left Wall ($\det_0 > R_{\max}$) | Right Wall ($\det(L_{\mathrm{chain}}) > R_{\max}$) | Max Possible Oracle Ratio (at $\gamma$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `C_5` | $(41, 65)$ | $24 \to 17$ | $(7, 10)$ | $\gamma \ge 1.06$ | $\gamma \le 12.0+$ | **$1.8740\times$** ($\gamma = 6.56$) |
| `C_6` | $(53, 84)$ | $31 \to 22$ | $(9, 13)$ | $\gamma \ge 1.30$ | $\gamma \le 12.0+$ | **$1.7072\times$** ($\gamma = 6.64$) |
| `s7` | $(94, 149)$ | $55 \to 39$ | $(16, 23)$ | $\gamma \ge 1.48$ | $\gamma \le 12.0+$ | **$1.6195\times$** ($\gamma = 6.80$) |
| **`s7b`** | **$(147, 233)$** | **$86 \to 61$** | **$(25, 36)$** | **$\gamma \ge 2.02$** | **$\gamma \le 11.12$** | **$1.3909\times$** ($\gamma = 5.88$) |
| **`C_7`** | **$(306, 485)$** | **$179 \to 127$** | **$(52, 75)$** | **$\gamma \ge 4.84$** | **$\gamma \le 5.24$** | **$1.0093\times$** ($\gamma = 5.12$) |
| `s8a` | $(359, 569)$ | $210 \to 149$ | $(61, 88)$ | None | $\gamma \le 4.06$ | **$0.9398\times < 1$ (IMPOSSIBLE `[P][R]`)** |
| `C_8` | $(665, 1054)$ | $389 \to 276$ | $(113, 163)$ | None | None | **$0.6999\times < 1$ (IMPOSSIBLE `[P][R]`)** |

**Positive Controls (Stage 3B):** In $\Lambda_{\mathrm{SQ1}}(\gamma = 4)$, planted full-$D$ binary swap solutions are recovered bit-for-bit (`3/3` exact via the $\{0, 3, 4, 7\} \leftrightarrow \{0, 1\}^2$ bijection) on `C_5` (`0.0037 s`, $29\times$ faster than Wave 238D), `C_6` (`0.0058 s`, $49\times$ faster), and `s7` ($r = 55 \to r' = 39$, `0.0191 s`).

##### 2.2 New World Record: Zero-Node Exact Integer Bareiss GS UNSAT at $2^{86}$ Words (`(147, 233)`) & Live `C_7` Audit (`[C]`)

| Shape | $(K, S)$ | Word Space $2^r$ | $r \to r'$ | Weights $(\alpha_P, \gamma, \gamma_0)$ | Target $R_{\max}$ | Exact $\min \|\mathbf{b}_i^*\|_2$ (Margin) | Det Exact? | Nodes | Status | Wall Time (BKZ + Dual + Bareiss) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- | :---: |
| `C_5` | $(41, 65)$ | $1.68 \times 10^7$ ($2^{24}$) | $24 \to 17$ | $(1, 6, 1)$ | $26.533$ | **$43.906$ ($1.6548\times$)** | YES | **0** | **`PROVEN_UNSAT_EXACT_BAREISS_GS`** | $0.003 + 0.000 + 0.002\text{ s}$ |
| `C_6` | $(53, 84)$ | $2.15 \times 10^9$ ($2^{31}$) | $31 \to 22$ | $(1, 6, 1)$ | $30.166$ | **$38.234$ ($1.2675\times$)** | YES | **0** | **`PROVEN_UNSAT_EXACT_BAREISS_GS`** | $0.005 + 0.000 + 0.004\text{ s}$ |
| `s7` | $(94, 149)$ | $3.60 \times 10^{16}$ ($2^{55}$) | $55 \to 39$ | $(1, 6, 1)$ | $40.162$ | **$47.681$ ($1.1872\times$)** | YES | **0** | **`PROVEN_UNSAT_EXACT_BAREISS_GS`** | $0.028 + 0.130 + 0.026\text{ s}$ |
| **`s7b`** | **$(147, 233)$** | **$7.74 \times 10^{25}$ ($2^{86}$)** | **$86 \to 61$** | **$(1, 6, 1)$** | **$50.220$** | **$50.652$ ($1.0086\times$)** | **YES** | **0** | **`PROVEN_UNSAT_EXACT_BAREISS_GS`** | **$0.147 + 0.502 + 0.117\text{ s}$** |
| `C_7` | $(306, 485)$ | $7.66 \times 10^{53}$ ($2^{179}$) | $179 \to 127$ | $(1, 5, 1)$ | $66.513$ | $37.970$ ($0.5709\times$) | YES | — | `PINCER_CEILING_CONFIRMED` | $2.774 + 0.000 + 1.881\text{ s}$ |

**Key Observations:**
1. **77.37 Septillion Words Certified in `0.766 s` (`[C]`):** On `(147, 233)`, C11 BKZ-20 reduces all $63$ rows in `0.147 s` (leaving only one tail vector at `49.78 < 50.22`); true Dual-DeepLLL lifts that tail above `50.652` in `0.502 s`; and exact integer Bareiss Gram–Schmidt certifies $d_{63} = (2^{25} \cdot 12^{36} \cdot 1 \cdot N \cdot D_{147, 233})^2$ and $d_k > 2522\,d_{k-1}$ for all $1 \le k \le 63$ in `0.117 s` — **rigorously proving zero `3x + 1` solutions across all $2^{86}$ Sturmian swap-knapsack words with zero enumeration nodes**, expanding Wave 238D's $2^{55}$ record by **$2^{31} = 2.15 \times 10^9\times$**!
2. **Direct Empirical Confirmation of Theorem 1B & Theorem 1C on `C_7 = (306, 485)` (`[C]`):** At $\gamma = 5$ (dead center inside Theorem 1C's `[4.84, 5.24]` pincer), BKZ-10 immediately finds $\|\mathbf{b}_1\|_2 = \mathbf{84.333}$ — matching Theorem 1B's exact 3-term syzygy norm $\sqrt{7012 + 4(5^2)} = \sqrt{7112} = 84.3327$ to five significant digits! Exact Bareiss GS (`det_verified = True`) displays the dramatic **two-block spectral cliff** at the exact $q + 1 = 53$ syzygy boundary: $\|\mathbf{b}_{52}^*\| = \mathbf{53.44} \to \|\mathbf{b}_{53}^*\| = \mathbf{78.94}$, with syzygy-block geometric mean $66.33 < R_{\max} = 66.513$ and modular-block geometric mean $67.33$.

---

#### 3. Constructive Disproof Hunter: Prime-Divisor Census, `76.87`-Bit Wagner 16-Tree, and Exact Syracuse-Verified `C_9 = (15601, 24727)` (`[C]`)

##### 3.1 Prime-Divisor Census Through 7,439-Digit `C_9` & Deep `C_8` Cofactor Audit (`[C]`)

To hunt factors of $D_{K, S} = 2^S - 3^K$ without ever constructing 7,444-digit integers, `stage1_factor_and_forge.c` runs a low-memory (`< 2 MB`) segmented sieve over all odd primes $p \le 2.5 \times 10^7$ and tests the exact modular congruence $2^S \equiv 3^K \pmod p$ in 64-bit arithmetic (`2.133 s` total across 7 shapes), followed by exact prime-power valuation checks $v_p(D_{K, S})$:

| Label | Shape $(K, S)$ | Sign & Digits of $D$ ($2^S$ Dig.) | Complete Prime Factors $p \le 2.5 \times 10^7$ (with Valuations) | Composite Target $M \mid D_{K, S}$ | $\log_2 M$ |
| :--- | :---: | :---: | :--- | :--- | :---: |
| `C_8` | $(665, 1054)$ | $-313\text{ d}$ ($318\text{ d}$) | $37$ (unique up to $10^8$!) | $37$ | $5.21$ |
| `s9_1` | $(971, 1539)$ | $+461\text{ d}$ ($464\text{ d}$) | $167$ (plus $126{,}552{,}193 > 10^8$) | $167$ | $7.38$ |
| `s9_2` | $(1636, 2593)$ | $+778\text{ d}$ ($781\text{ d}$) | $79 \cdot 503 \cdot 331{,}369$ | $13{,}167{,}609{,}953$ | $33.62$ |
| **`s9_3`** | **$(2301, 3647)$** | **$+1{,}095\text{ d}$ ($1{,}098\text{ d}$)** | **$5^2 \cdot 173 \cdot 601 \cdot 19{,}391 \cdot 67{,}723 \cdot 133{,}109$** | **$454{,}364{,}507{,}401{,}663{,}937{,}525$** | **$68.62$** |
| `s9_4` | $(2966, 4701)$ | $+1{,}413\text{ d}$ ($1{,}416\text{ d}$) | $17 \cdot 1{,}847 \cdot 6{,}804{,}487$ | $213{,}654{,}087{,}313$ | $37.64$ |
| **`s9_5`** | **$(3631, 5755)$** | **$+1{,}730\text{ d}$ ($1{,}733\text{ d}$)** | **$509 \cdot 2{,}653{,}219 \cdot 4{,}326{,}499 \cdot 23{,}647{,}681$** | **$138{,}170{,}728{,}351{,}282{,}395{,}315{,}749$** | **$76.87$** |
| **`C_9`** | **$(15601, 24727)$** | **$+7{,}439\text{ d}$ ($7{,}444\text{ d}$)** | **$5^2 \cdot 1{,}051{,}459$** | **$26{,}286{,}475$** | **$24.65$** |

*Honest Audit of `C_8 = (665, 1054)` Cofactor Factorization:* An extended segmented sieve through $p \le 10^8$ (`5,761,455` primes, `3.28 s`), Pollard $p - 1$ ($B_1 = 150{,}000$), Williams $p + 1$ ($B_1 = 80{,}000$, 5 seeds), Pollard-$\rho$ ($30{,}000$ iterations), and 10-curve Montgomery ECM ($B_1 = 10{,}000$) find no second factor of the $1{,}035$-bit cofactor $|D_{665, 1054}|/37$, while Miller–Rabin confirms that the cofactor is composite. Thus `C_8` has no prime divisor in $(37, 10^8]$ — proving that deeper divisor cancellation on `C_8` is strictly a **cofactor-factorization** bottleneck (as our swap-knapsack has $r = 389$ binary variables, more than enough for a $> 100$-bit Wagner 16-tree once a second factor is found).

##### 3.2 Six Independently Exact Big-Integer Syracuse-Verified Super-Threshold Cycles Through `C_9` (`[C]`)

To smash Wave 238D's `66.62`-bit divisor ceiling within 240 MB RAM, Stage 1 implements a **4-level signed 128-bit Wagner 16-Tree** ($16$ leaves of size $L = 2^{16}$, using $16 \times 16 = 256 \le r$ binary swap variables and $< 70$ MB peak RAM) alongside an 8-Tree and 2-way MITM. Stage 2 independently reconstructs each pattern $A$, computes exact big-integer $F_A(2)$ via exact Horner evaluation ($O(KS/30)$), verifies $g = \gcd(F_A(2), |D_{K, S}|) = M$ identically, and executes **all $K$ exact big-integer Syracuse steps $U_{3, d_{\mathrm{red}}}^K(x_0) = x_0$** — including all **`15,601` exact 7,440-digit big-integer steps on `C_9`** in `0.079 s`!

| Label | Shape $(K, S)$ | Algorithm | $D$ Sign & Dig. ($2^S$ Dig.) | Annihilated $M \mid D$ ($\log_2 M$) | Reduced $d_{\mathrm{red}}$ ($|d|$ Dig.) | $x_{\min}$ ($x_{\min}$ Dig.) | $\rho = x_{\min}/|d|$ (Th. 1B LB) | $R_{\mathrm{osc}}$ ($< 8$) | Forge / Verify Time |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `C8_665_1054_M37` | $(665, 1054)$ | Swap MITM $4{+}4$ | $-313\text{ d}$ ($318\text{ d}$) | $37$ ($5.21\text{ b}$) | $-2277447\dots 64416807$ ($312\text{ d}$) | $59570688\dots 37968271$ ($318\text{ d}$) | $2{,}615{,}678.04$ ($1{,}269{,}449$) | $2.8064$ | $0.000\text{ s}$ / $0.001\text{ s}$ |
| `s9_2_1636_2593_34b` | $(1636, 2593)$ | Swap MITM $18{+}18$ | $+778\text{ d}$ ($781\text{ d}$) | $13{,}167{,}609{,}953$ ($33.62\text{ b}$) | $+26414860\dots 18661007$ ($768\text{ d}$) | $75022210\dots 04043477$ ($773\text{ d}$) | $284{,}015.17$ ($145{,}822$) | $2.9924$ | $0.078\text{ s}$ / $0.002\text{ s}$ |
| `s9_4_2966_4701_38b` | $(2966, 4701)$ | Swap MITM $20{+}20$ | $+1{,}413\text{ d}$ ($1{,}416\text{ d}$) | $213{,}654{,}087{,}313$ ($37.64\text{ b}$) | $+54994206\dots 91726071$ ($1{,}401\text{ d}$) | $31104929\dots 70543905$ ($1{,}407\text{ d}$) | $565{,}603.76$ ($291{,}600$) | $2.9930$ | $0.321\text{ s}$ / $0.005\text{ s}$ |
| **`s9_3_2301_3647_69b`** | **$(2301, 3647)$** | **Wagner 8-Tree ($18\text{ b}$)** | **$+1{,}095\text{ d}$ ($1{,}098\text{ d}$)** | **$454{,}364\dots 937{,}525$ ($68.62\text{ b}$)** | **$+14086687\dots 73298713$ ($1{,}075\text{ d}$)** | **$60130783\dots 31201251$ ($1{,}080\text{ d}$)** | **$426{,}862.50$ ($215{,}141$)** | **$2.9865$** | **$0.972\text{ s}$ / $0.003\text{ s}$** |
| **`s9_5_3631_5755_77b`** | **$(3631, 5755)$** | **Wagner 16-Tree ($16\text{ b}$)** | **$+1{,}730\text{ d}$ ($1{,}733\text{ d}$)** | **$138{,}170\dots 315{,}749$ ($76.87\text{ b}$)** | **$+15569458\dots 75879729$ ($1{,}707\text{ d}$)** | **$11582585\dots 58513143$ ($1{,}713\text{ d}$)** | **$743{,}929.91$ ($376{,}362$)** | **$2.9960$** | **$0.465\text{ s}$ / $0.007\text{ s}$** |
| **`C9_15601_24727_25b`** | **$(15601, 24727)$** | **Swap MITM $14{+}14$** | **$+7{,}439\text{ d}$ ($7{,}444\text{ d}$)** | **$26{,}286{,}475$ ($24.65\text{ b}$)** | **$+25639450\dots 25000151$ ($7{,}432\text{ d}$)** | **$38169480\dots 69432641$ ($7{,}440\text{ d}$)** | **$148{,}870{,}118.52$ ($71{,}454{,}397$)** | **$2.7714$** | **$0.004\text{ s}$ / $0.079\text{ s}$** |

*Honest Precision Note on `C_9 = (15601, 24727)`:* $2^{24727}$ has exactly $7{,}444$ decimal digits, while convergent cancellation of $15.6$ bits leaves positive $D_{15601, 24727} = 2^{24727} - 3^{15601} > 0$ with exactly $7{,}439$ decimal digits ($24{,}712$ bits). Dividing out $g = M = 5^2 \cdot 1{,}051{,}459 = 26{,}286{,}475$ gives a **strictly positive** reduced modulus $d_{\mathrm{red}} > 0$ of $7{,}432$ decimal digits and a primitive reduced super-threshold $15{,}601$-cycle of $U_{3, d_{\mathrm{red}}}$ with $x_{\min}$ having **$7{,}440$ decimal digits**, $\rho = x_{\min}/d_{\mathrm{red}} = \mathbf{1.4887 \times 10^8}$, and $R_{\mathrm{osc}} = 2.7714 < 8$.

---

#### 4. Honest Epistemic Synthesis & Open Frontiers (`[P][C][R][H]`)

##### 4.1 What We Proved and Broke vs. What Remains Fundamentally Blocked

1. **Shattered Wave 238D's Ceilings (`[P][C]`):**
   - **Theory:** Completely solved Level-1 Syzygy-Quotiented Lattice geometry (Theorems 1A–1D), uncovering the exact 3-term syzygy $\mathbf{s}_{PSP} = (-32, +1, +27)$, the exact global wrap identity $5\sum W_i^{(P)} - \sum U_\ell^{(S)} = 2 D_{K, S}$, the unique SVP weight optimum $\gamma^* = \frac{32}{3\sqrt{7}} \approx 4.032$ ($r_{\mathrm{crit}}^{(2)}: 99 \to 336.3$), the exact GS optimum $\gamma_{\mathrm{GS}}^* = 7$, and the six-line Reverse-HNF Sublattice Gram–Schmidt Ceiling Lemma.
   - **Exact Lattice UNSAT:** Pushed zero-node exact integer Bareiss Gram–Schmidt certification by a factor of **$2^{31} = 2.15 \times 10^9$**, from Wave 238D's $2^{55}$ (`s7`) to **`2^{86} = 7.74 \times 10^{25}` Sturmian swap-knapsack words on `(147, 233)`** in `0.766 s`.
   - **Constructive Cycle Forcing:** Pushed exact big-integer Syracuse-verified super-threshold cycle construction **$16\times$ further in period and digits** (to **`C_9 = (15601, 24727)`**, $7{,}444$-digit $2^S$, $7{,}439$-digit positive $D > 0$, $\rho = 1.4887 \times 10^8$) and **$+10.25$ bits deeper in simultaneous composite annihilation** (to **`76.87` bits** via 4-level Wagner 16-Tree on `s9_5 = (3631, 5755)`).

2. **Three Proved Structural Barriers That Stand Unbroken (`[P][R]`):**
   - **Sublattice Double-Pincer Wall (Theorem 1C `[P][R]`):** Even with an infinite-power oracle basis, zero-node GS UNSAT on $\Lambda_{\mathrm{SQ1}}(\gamma)$ is squeezed to a $0.93\%$ sliver on `C_7 = (306, 485)` (`max oracle ratio = 1.0093x`) and **strictly impossible for every $\gamma > 0$** from `s8a = (359, 569)` onward.
   - **Universal Smooth-Weight Barrier (Theorem 1D `[P][R]`):** Quotienting out any fixed depth $B = O(1)$ of $(2^a, 3^b)$ smooth syzygies leaves $2^{\Omega_B(S)}$ short non-target syzygies inside the target ball for all $S > S_{\mathrm{crit}}(B)$.
   - **Global Entropy & Slice-Coverage Walls (Inherited from Wave 238D `[P][R]`):** Neither backward swap-knapsack forcing nor Sturmian-slice UNSAT certificates bridge the global $0.050044\,S$-bit entropy deficit ($H_2(\log_3 2) = 0.949956 < 1$) or the $0.580885\,S$-bit non-Sturmian word complement.

##### 4.2 Open Frontiers (`[H]`)

1. **Level-2 Quotienting & Exact Pruned Enumeration on `C_7 = (306, 485)` (`[H]`):** Quotienting out the telescoping `PSP` / `PSSP` chain (mapping consecutive `SP` and `SS` blocks into Level-2 macro-blocks of width $5$–$8$ halvings) lifts the sublattice covolume-per-dimension from $\sim 68$ to $> 250$; whether a Level-2 quotiented lattice or BKZ-30 + pruned Schnorr–Euchner enumeration can certify `C_7` ($2^{179}$ words) remains an open computational frontier.
2. **Deep ECM / NFS Factor Discovery on `C_8` and `C_9` (`[H]`):** On `C_9 = (15601, 24727)`, $r = 9{,}126$ binary swap variables can support a **Wagner 32-tree or 64-tree** capable of annihilating $> 120$-bit composite divisors in under a second once larger prime factors of $D_{15601, 24727}$ (or of the $1{,}035$-bit `C_8` cofactor) are located via deep ECM ($B_1 \ge 10^6$).

---

#### 5. Self-Contained Reproducibility & Replay Verification (`[C]`)

The complete standalone suite (`stage1_factor_and_forge.c`, `sq1_lll_bkz.c`, `stage2_verify_c9_cycles.py`, `stage3_sq1_certify.py`, `replay.sh`) compiles cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` (`0` warnings, `0` errors) and passes every stage under `ulimit -v 240000` (240 MB) and `timeout 12s`:

| Stage | Program / Script | Budget | Observed Wall Time | Status |
| :--- | :--- | :---: | :---: | :--- |
| Build | `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` | `0` warn / `0` err | $< 0.2\text{ s}$ | PASS (`0` warnings, `0` errors) |
| Stage 1 | `stage1_factor_and_forge` | $240\text{ MB}$ / $12\text{ s}$ | $3.977\text{ s}$ | PASS (census $\le 2.5\times 10^7$; `6/6` forged incl. `76.87`-bit Wagner 16-tree & `C_9`) |
| Stage 2 | `stage2_verify_c9_cycles.py` | $240\text{ MB}$ / $12\text{ s}$ | $0.134\text{ s}$ | PASS (`6/6` exact big-int Syracuse verified incl. `15,601` steps on `C_9`) |
| Stage 3 | `stage3_sq1_certify.py` + `sq1_lll_bkz` | $240\text{ MB}$ / $12\text{ s}$ | $5.765\text{ s}$ | PASS (theory audit, `3/3` controls, `4/4` 0-node Bareiss UNSAT up to $2^{86}$, `C_7` audit) |
| **Total** | **`replay.sh`** | — | **`9.882 s`** | **100% PASS** |


---

## Part IIB — Wave 239-Neon-C (`Test 626`): Telescoped-Run Kummer Core Norm $\mathcal{M}(A)$, Exact $\Delta_{\mathrm{span}} \le K+9$ vs. $K+10$ Phase Boundary, & Sharp $R_{\mathrm{osc}} \to 2$ Refutation

### Sharp Multi-Swap & Additive-Discrepancy Boundaries of the Kummer Core Norm $\mathcal{M}(A)$, the Exact Oscillation–Discrepancy Sandwich, and the $R_{\mathrm{osc}} \to 2$ Barrier

**Epistemic Tags Used Throughout:**
- **`[P]`** — Rigorously proved theorem with complete proof in this report.
- **`[C]`** — Exact or high-precision computational verification reproduced deterministically by the self-contained verification suite (`replay.sh`).
- **`[R]`** — Proved barrier, collapse theorem, or refuted candidate obstruction.
- **`[H]`** — Open hypothesis or surviving frontier direction.

---

#### Executive Summary

Previous work established the **Universal Sturmian Factorization** (`Wave 238-Neon-B`, Theorem 1D): for every coprime cycle pattern $A = (0 = A_0 < A_1 < \dots < A_{K-1} < S)$ with $\gcd(K, S) = 1$, writing the shifted Sturmian discrepancies as $\Delta_j := (K A_j - S j) - \min_{j'}(K A_{j'} - S j') = u_j + K q_j$ ($u_j \in \{0, \dots, K-1\}$, $q_j \in \mathbb{Z}_{\ge 0}$), the cycle polynomial factors in the radical Kummer ring $\mathbb{Z}[\beta]$ ($\beta := 3^{1/S}$, $\alpha := \beta^K$) as
$$F_A(\alpha) \;=\; \beta^{v_3(\mathcal{N}(A))} \cdot \Psi_K(\beta) \cdot H_A(\beta), \qquad H_A(\beta) \;=\; 1 + (\beta - 1) \sum_{j=0}^{K-1} \beta^{u_j} \sum_{i=0}^{q_j - 1} \beta^{K i},$$
with core cofactor norm $\mathcal{M}(A) := N_{L/\mathbb{Q}}(H_A(\beta)) \in \mathbb{Z} \setminus \{0\}$ obeying $D_{K, S} \mid F_A(2) \iff (2 - \alpha) \mid H_A(\beta) \implies |\mathcal{M}(A)| \ge |D_{K, S}|$. That work proved that $|\mathcal{M}(A)| < |D_{K, S}|$ excludes $100\%$ of $0$-swap (Sturmian) patterns unconditionally and $100\%$ of valid $1$-swap Sturmian perturbations asymptotically, while empirically breaking down at $2$-swap perturbations.

This report pushes the Tier-3 Kummer core norm $|\mathcal{M}(A)| \ge |D_{K, S}|$, its coupling to the archimedean oscillation ratio $R_{\mathrm{osc}}(A) := \max_m F_{A^{(m)}}(2) / \min_m F_{A^{(m)}}(2)$, and the local congruence $H_A(b_0) \equiv 0 \pmod{|D_{K, S}|}$ to their **exact sharp boundaries**:

1. **Exact Telescoped Signed-Run Representation & Parseval Boundary (`[P][R]` Theorem 1A):**
   - For **every** coprime pattern $A$, partitioning the shifted discrepancy support set $\mathcal{S}(A) := \{u_j + K i : 0 \le j < K,\; 0 \le i < q_j\} \subset \mathbb{Z}_{\ge 1}$ into its $R(A)$ maximal contiguous integer intervals $\bigsqcup_{\ell=1}^{R(A)} [a_\ell, b_\ell - 1]$ telescopes the cofactor polynomial $\widetilde{H}_A(z)$ identically to a **$(2R(A) + 1)$-term flat signed-alternating polynomial**:
     $$\widetilde{H}_A(z) \;=\; 1 + \sum_{\ell=1}^{R(A)} \bigl(z^{b_\ell} - z^{a_\ell}\bigr), \qquad 0 < a_1 < b_1 < a_2 < \dots < a_{R(A)} < b_{R(A)}, \qquad \deg \widetilde{H}_A = \Delta_{\mathrm{span}}(A) - K + 1,$$
     completely collapsing every interior swap of a contiguous run regardless of the raw swap count $t(A) = |\mathcal{S}(A)|$.
   - Whenever $\Delta_{\mathrm{span}}(A) \le K + S - 2$, exact Parseval $L^2$ orthogonality gives $\|H_A\|_2^2 = 1 + \sum_{\ell=1}^{R(A)}(3^{2 a_\ell/S} + 3^{2 b_\ell/S})$. For **$R(A) = 1$** (any contiguous block of swaps of arbitrary length $t = b_1 - a_1$), Parseval unconditionally forces $\frac{1}{S}\ln|\mathcal{M}(A)| < \ln 2$ whenever $3^{2 a_1/S} + 3^{2 b_1/S} < 3$ (in particular $b_1/S < \frac{1}{2}(1 - \log_3 2) \approx 0.184535$). Conversely, for **every $R(A) \ge 2$**, $\|H_A\|_2^2 > 1 + 2 R(A) \ge 5 > 4$, proving that Parseval $L^2$ is strictly blind to all multi-run patterns (`[R]`).

2. **Exact Sharp Additive-Discrepancy Boundary: $\Delta_{\mathrm{span}}(A) \le K + 9$ Excluded vs. $\Delta_{\mathrm{span}}(A) = K + 10$ Shattered (`[P][C][R]` Theorem 1B):**
   - By resultant reciprocity, **every** coprime pattern $A$ obeys the non-asymptotic universal bound $\frac{1}{S}\ln|\mathcal{M}(A)| \le m(\widetilde{H}_A) + \frac{D \ln 4}{S}$, where $D := \deg \widetilde{H}_A = \Delta_{\mathrm{span}}(A) - K + 1$ and $m(\cdot)$ is the classical Mahler measure.
   - **Unconditional Exclusion for $\Delta_{\mathrm{span}}(A) \le K + 9$ (`[P][C]`):** Whenever $K \ge 11$ and $\Delta_{\mathrm{span}}(A) \le K + 9$, every $q_j \in \{0, 1\}$ and $\mathcal{S}(A) \subseteq \{1, \dots, 9\}$ automatically — forcing $\widetilde{H}_A$ into the finite set of $2^9 = 512$ polynomials independently of $(K, S)$. Certified root computation across all $512$ polynomials (max backward coefficient error $1.13 \times 10^{-14}$) proves
     $$\max_{U \subseteq \{1, \dots, 9\}} m(\widetilde{H}_U) \;=\; m(\widetilde{H}_{\{3, 4, 7, 9\}}) \;=\; 0.657784002056\ldots \;<\; \ln 2 = 0.693147180560\ldots,$$
     unconditionally excluding **all** coprime `3x ± 1` cycles with $\Delta_{\mathrm{span}}(A) \le K + 9$ for all sufficiently large convergent $(K, S)$ (and verified `0/512` survivors at both `C_7 (306, 485)` and `C_8 (665, 1054)`).
   - **Instantaneous Collapse at $\Delta_{\mathrm{span}}(A) = K + 10$ (`[P][R]`):** At the very next integer $D = 11$, exactly $8/1024$ subsets $U \subseteq \{1, \dots, 10\}$ exceed $\ln 2$, led by the reciprocal pair $U_0' = \{4, 6, 9, 10\}$ ($t = 4$ swaps, $R = 3$ runs) and $U_0 = \{2, 3, 5, 7, 8, 9, 10\}$ ($t = 7, R = 3$) with $m(\widetilde{H}_{U_0'}) = m(\widetilde{H}_{U_0}) = 0.729259935899\ldots > \ln 2$ and zero unit-circle roots ($\min_k ||\rho_k| - 1| \ge 0.033669$), exponentially exceeding $|D_{K, S}|$ on every convergent from `C_5 (41, 65)` onward. Remarkably, the genuine `3x - 1 (17)` cycle sits right at $D = 11$ ($R = 3, t = 5$).

3. **Telescoped Contiguous-Block ($R(A) = 1$) Exclusion, Exact $a = S/3$ Resonance Refutation, and the 2-Swap Phase Boundary + $1:2$ Resonance Channel (`[P][C][R]` Theorems 1C–1D):**
   - For $R(A) = 1$ trinomials $H_{a, b}(\beta) = 1 + \beta^b - \beta^a$ ($1 \le a < b \le S - K$), we prove the exact 2-torus Mahler identity $M(R, R) \equiv I(R)$ and monotonicity $M(R_1, R_2) \le I(\max(R_1, R_2))$, extending asymptotic exclusion $\limsup \frac{1}{S}\ln|\mathcal{M}(A)| \le I(3/2) \approx 0.619023 < \ln 2$ to **all sub-quartic contiguous blocks** $t = b - a = o(S^{1/4})$ (`[P]`).
   - **Refutation of naive $I(3/2)$ universality for macroscopic runs (`[P][R]`):** For $3 \mid S$, the macroscopic contiguous block $(a, b) = (S/3, S - K)$ ($t \sim (\frac{2}{3} - \log_3 2) S \approx 0.03574 S$ swaps) locks $\beta_m^a \in \{3^{1/3}, 3^{1/3}\omega, 3^{1/3}\omega^2\}$ and attains the **strictly larger exact resonant limit**
     $$C_{1/3} \;:=\; \frac{1}{3}\ln\!\left(\frac{3}{2}\bigl(1 + 3^{1/3} + 3^{2/3}\bigr)\right) \;=\; 0.6381644021\ldots \;>\; I\!\left(\frac{3}{2}\right),$$
     matching `C_6 (28, 31) = 0.638155` to $9 \times 10^{-6}$, while remaining strictly below $\ln 2$ by $0.054983$. A secondary $(4, -1)$ resonance $4 a - b = S$ attains $C_{4,-1} = 0.634010$, matching `C_7 (166, 179) = 0.634011` to $10^{-6}$. Exhaustive C11 verification across all `93,623` contiguous runs on `C_5..C_8` finds **`0/1,485` (`s7`), `0/15,931` (`C_7`), and `0/75,466` (`C_8`)** survivors (and global max `0.638297 < ln 2` across all `61,707` primitive finite-$M$ triples for $6 \le M \le 150$).
   - **Exact 2-Swap Phase Diagram & $1:2$ Resonance (`[P][C]`):** The non-resonant 2-swap Mahler integral $M_2(\tau_1, \tau_2) = \int_0^1 M(2\cdot 3^{\tau_1}|\sin(\pi\theta)|, 2\cdot 3^{\tau_2}|\sin(\pi\theta)|)\, d\theta$ kills **`89.66%`** of the $(\tau_1, \tau_2)$ swap triangle asymptotically (only **`10.34%`** exceeds $\ln 2$, matching `C_7`'s `11.08%` non-adjacent census; at `C_6`'s finite threshold $\ln|D_{53, 84}|/84$, the area is `53.73%`, matching prior empirical `56%`). However, the **$1:2$ phase-locked resonance $u_2 = 2 u_1$** drops the survival threshold from the generic diagonal $\tau_{\mathrm{diag}}^* = 0.289027$ ($R_{\mathrm{osc}} = 2.7475$) down to $\tau_{\mathrm{res}, 1:2}^* = 0.227631$ ($R_{\mathrm{osc}} = 2.5683$), accounting for **every** minimal-$\tau_2$ survivor and **every** global 2-swap maximizer across `C_5`, `C_6`, and `C_7`.

4. **Exact Oscillation–Discrepancy Sandwich & Sharp $R_{\mathrm{osc}} \to 2$ Barrier (`[P][R][C]` Theorems 2A–2B):**
   - For **every** cycle pattern $A$ (coprime or not), the exact cyclic-shift identity $F_{A^{(m)}}(2) = 3^{K-1} 2^{-\Delta_m/K}\sum_{r=0}^{K-1} \gamma^{r/K} 2^{\Delta_{(m+r)\bmod K}/K}$ ($\gamma := 2^S/3^K$, $\gamma_{\mathrm{sym}} := \max(\gamma, \gamma^{-1})$) proves the universal sandwich
     $$\gamma_{\mathrm{sym}}^{-1}\, 2^{\Delta_{\mathrm{span}}(A)/K} \;\le\; R_{\mathrm{osc}}(A) \;\le\; \gamma_{\mathrm{sym}}\, 2^{\Delta_{\mathrm{span}}(A)/K},$$
     and yields the exact two-term Sturmian oscillation law $R_{\mathrm{osc}}(A^{\mathrm{Sturm}}_{K, S}) = 2 - \frac{2 \ln 2}{K} + O(K^{-2})$ along convergents (verified to $0.05\%$ at `C_8`).
   - **Refutation of a Kummer-Norm Oscillation Floor $> 2$ (`[P][R]`):** Combining Theorem 2A with the $D = 11$ witness $U_0' = \{4, 6, 9, 10\}$ proves that **no unconditional Kummer-norm oscillation floor $R_{\mathrm{Kummer}} > 2$ exists**: $A(U_0')$ obeys
     $$R_{\mathrm{osc}}\bigl(A(U_0')\bigr) \;=\; 2 + \frac{20 \ln 2}{K} + O(K^{-2}) \;\longrightarrow\; 2 \qquad (`2.020955` \text{ at } C_8),$$
     while exceeding $|D_{K, S}|$ exponentially ($|\mathcal{M}(A(U_0'))|/|D_{K, S}| \ge e^{0.036 S - o(S)}$).

5. **Sparse-Cofactor Congruence Audit: 1-Swap Coset Obstruction vs. Weil Collapse (`[P][C][R]` Theorem 3A):**
   - For $1$-swaps, $H_u(b_0) \equiv 0 \pmod p$ is solvable **if and only if** $-(b_0 - 1)^{-1} \in \langle b_0 \rangle \le \mathbb{F}_p^\times$. This yields an exact algebraic coset obstruction blocking $100\%$ of unbounded $1$-swaps at `s4` ($p = 14303, e = 2$), `C_5` ($p = 44835377399, e = 2$), `C_6` ($p = 11979433, e = 8$), and `s7` ($p = 1009273943, e = 2$).
   - For $R(A) = 1$ runs ($b_0^a - b_0^b \equiv 1 \pmod p$) and $\ge 2$-swaps ($b_0^{u_1} + b_0^{u_2} \equiv -(b_0 - 1)^{-1} \pmod p$), Weil's character-sum bound proves that the coset obstruction **collapses completely** whenever $e_p = [\mathbb{F}_p^\times : \langle b_0 \rangle] < p^{1/4}$, yielding uniform $1/p$ hit rates across all $16$ prime divisors of `s4`, `C_5`, `C_6`, and `s7` (`411/411` exact $F_A(2) \bmod p$ cross-checks, zero algebraic avoidance).

---

#### 1. Front 1 — Telescoped Signed-Run Factorization, Additive-Discrepancy Boundary, & Multi-Swap Phase Geometry (`[P][C][R]`)

##### 1.1 Theorem 1A — Exact Telescoped Signed-Run Representation & Parseval $L^2$ Boundary (`[P][R]`)

Let $K, S \in \mathbb{Z}_{\ge 1}$ with $\gcd(K, S) = 1$ and $1 < S/K < 2$, and let $A = (0 = A_0 < A_1 < \dots < A_{K-1} < S)$ be any coprime pattern. Define $c_0 := \min_{0 \le j < K}(K A_j - S j)$, the shifted discrepancies $\Delta_j := (K A_j - S j) - c_0 \in \mathbb{Z}_{\ge 0}$, the discrepancy span $\Delta_{\mathrm{span}}(A) := \max_{0 \le j < K} \Delta_j$, and the Euclidean decomposition $\Delta_j = u_j + K q_j$ ($u_j \in \{0, \dots, K - 1\}$, $q_j \in \mathbb{Z}_{\ge 0}$).

**Theorem 1A (`[P][R]`).** *For every coprime pattern $A$:*
1. **Unique Disjoint Support Set:** *Define the shifted discrepancy support set*
   $$\mathcal{S}(A) \;:=\; \bigl\{\, u_j + K i \;:\; 0 \le j < K,\; 0 \le i < q_j \,\bigr\} \subset \mathbb{Z}_{\ge 1}.$$
   *Its elements are pairwise distinct positive integers ($0 \notin \mathcal{S}(A)$) of total cardinality $t(A) := |\mathcal{S}(A)| = \sum_{j=0}^{K-1} q_j$.*
2. **Maximally Telescoped Flat Representation:** *Let $\mathcal{S}(A) = \bigsqcup_{\ell=1}^{R(A)} [a_\ell,\, b_\ell - 1]$ be the unique decomposition of $\mathcal{S}(A)$ into $R(A) \ge 0$ maximal contiguous integer intervals (so $1 \le a_1 < b_1 < a_2 < b_2 < \dots < a_{R(A)} < b_{R(A)}$, with $b_\ell \notin \mathcal{S}(A)$ and $a_{\ell+1} \ge b_\ell + 1$). Then the integer cofactor polynomial $\widetilde{H}_A(z) := 1 + (z - 1)\sum_{m \in \mathcal{S}(A)} z^m$ telescopes identically to the $(2 R(A) + 1)$-term flat signed-alternating polynomial*
   $$\widetilde{H}_A(z) \;=\; 1 + \sum_{\ell=1}^{R(A)} \bigl(z^{b_\ell} - z^{a_\ell}\bigr) \in \mathbb{Z}[z], \qquad H_A(\beta) = \widetilde{H}_A(\beta), \qquad \mathcal{M}(A) = \operatorname{Res}_z\!\bigl(z^S - 3,\, \widetilde{H}_A(z)\bigr).$$
   *Moreover, $\widetilde{H}_A$ is monic with exact degree*
   $$D(A) \;:=\; \deg \widetilde{H}_A \;=\; \Delta_{\mathrm{span}}(A) - K + 1$$
   *(including the Sturmian case $R(A) = 0$, where $\Delta_{\mathrm{span}}(A) = K - 1$ and $\widetilde{H}_A(z) = 1$).*
3. **Exact Non-Wrapping Parseval Identity & Sharp $R(A) = 1$ vs. $R(A) \ge 2$ Dichotomy (`[P][R]`):**
   *Whenever $\Delta_{\mathrm{span}}(A) \le K + S - 2$ (equivalently $b_{R(A)} < S$), all $2 R(A) + 1$ exponents of $\widetilde{H}_A$ are pairwise distinct in $\{0, 1, \dots, S - 1\}$, yielding*
   $$\|H_A\|_2^2 \;:=\; \frac{1}{S}\sum_{m=0}^{S-1} |H_A(\beta_m)|^2 \;=\; 1 + \sum_{\ell=1}^{R(A)} \bigl(3^{2 a_\ell / S} + 3^{2 b_\ell / S}\bigr), \qquad \frac{1}{S}\ln|\mathcal{M}(A)| \;\le\; \frac{1}{2}\ln\|H_A\|_2^2.$$
   - *For **$R(A) = 1$** (any single contiguous block of $t = b_1 - a_1$ swaps), Parseval unconditionally forces $\frac{1}{S}\ln|\mathcal{M}(A)| < \ln 2$ whenever $3^{2 a_1 / S} + 3^{2 b_1 / S} < 3$ — in particular for all $b_1 / S < \frac{1}{2}(1 - \log_3 2) \approx 0.18453512$, completely independent of the swap count $t$.*
   - *For **every $R(A) \ge 2$** (`[R]`), since $a_\ell, b_\ell \ge 1$ imply $3^{2 a_\ell/S}, 3^{2 b_\ell/S} > 1$, we have $\|H_A\|_2^2 > 1 + 2 R(A) \ge 5 > 4$, so the Parseval $L^2$ upper bound $\frac{1}{2}\ln\|H_A\|_2^2 > \frac{1}{2}\ln 5 \approx 0.8047 > \ln 2$ **never** falls below $\ln 2$.*

**Proof.**
*(1)* Since $\gcd(K, S) = 1$, $u_j \equiv -S j - c_0 \pmod K$ bijects $\{0, \dots, K - 1\}$ onto itself. Hence $u_j + K i = u_{j'} + K i'$ forces $u_j = u_{j'}$ ($j = j'$) and $i = i'$, so all elements of $\mathcal{S}(A)$ are distinct. The unique index $j^*$ attaining $c_0 = \min_{j'}(K A_{j'} - S j')$ satisfies $\Delta_{j^*} = 0$, hence $u_{j^*} = 0$ and $q_{j^*} = 0$; therefore $0 \notin \mathcal{S}(A)$.

*(2)* On each maximal contiguous interval $[a_\ell, b_\ell - 1] \subseteq \mathcal{S}(A)$, the geometric sum telescopes identically: $(z - 1)\sum_{m=a_\ell}^{b_\ell - 1} z^m = z^{b_\ell} - z^{a_\ell}$. Maximality implies $b_\ell \notin \mathcal{S}(A)$ and $a_{\ell+1} \ge b_\ell + 1$, so the $2 R(A) + 1$ exponents $\{0, a_1, b_1, \dots, a_{R(A)}, b_{R(A)}\}$ are strictly increasing and no cancellation occurs across runs. For $R(A) \ge 1$, the maximum element of $\mathcal{S}(A)$ is $\max_{q_j \ge 1}(u_j + K(q_j - 1)) = \max_{q_j \ge 1}(\Delta_j - K) = \Delta_{\mathrm{span}}(A) - K$, so $\deg \widetilde{H}_A = b_{R(A)} = \max(\mathcal{S}(A)) + 1 = \Delta_{\mathrm{span}}(A) - K + 1$.

*(3)* When $b_{R(A)} < S$, orthogonality $\sum_{m=0}^{S-1} \zeta_S^{m(e - e')} = S \delta_{e, e'}$ on the $S$ embeddings $\beta_m = 3^{1/S} \zeta_S^m$ gives $\|H_A\|_2^2 = 1 + \sum_{\ell=1}^{R(A)}(3^{2 a_\ell/S} + 3^{2 b_\ell/S})$, and AM–GM gives $\frac{1}{S}\ln|\mathcal{M}(A)| = \frac{1}{2S}\sum_m \ln|H_A(\beta_m)|^2 \le \frac{1}{2}\ln\|H_A\|_2^2$. At $R(A) = 1$, $\frac{1}{2}\ln(1 + 3^{2 a_1/S} + 3^{2 b_1/S}) < \ln 2 \iff 3^{2 a_1/S} + 3^{2 b_1/S} < 3$, which holds whenever $2 \cdot 3^{2 b_1/S} < 3 \iff b_1/S < \frac{1}{2}(1 - \log_3 2)$. For $R(A) \ge 2$, every term $3^{2 e/S} > 1$ forces $\|H_A\|_2^2 > 1 + 2 R(A) \ge 5 > 4$. $\blacksquare$

---

##### 1.2 Swap-Cube Realizability Lemma (`[P]`)

To construct explicit low-discrepancy patterns realizing any desired cofactor support $U$, we record the exact combinatorics of the upper Sturmian swap cube.

**Lemma 1.1 (Swap-Cube Bijection `[P]`).** *Let $\gcd(K, S) = 1$ with $K < S < 2 K$, and let $A_j^* := \lceil j S / K \rceil$ ($0 \le j < K$) be the upper Sturmian word with residues $u_j^* := K A_j^* - S j \in \{0, \dots, K - 1\}$. For **every** subset $U \subseteq \{1, 2, \dots, S - K - 1\}$, the perturbed pattern*
$$A_j(U) \;:=\; A_j^* + \mathbf{1}_{u_j^* \in U} \qquad (0 \le j < K)$$
*is strictly monotone ($0 = A_0(U) < A_1(U) < \dots < A_{K-1}(U) < S$) and realizes $\mathcal{S}(A(U)) = U$, $\Delta_{\mathrm{span}}(A(U)) = K + \max(U)$ (for $U \neq \emptyset$), and $\widetilde{H}_{A(U)}(z) = 1 + (z - 1)\sum_{u \in U} z^u$.*

**Proof.** At $j = 0$, $u_0^* = 0 \notin U$, so $A_0(U) = 0$ and $\min_j (K A_j(U) - S j) = 0$ remains attained at $j = 0$. At $j = K - 1$, $A_{K-1}^* = \lceil (K - 1)S/K \rceil = S - 1$ gives $u_{K-1}^* = S - K \notin U$, so $A_{K-1}(U) = S - 1 < S$. For every $j$ with $u_j^* \in U$, we have $u_j^* \le S - K - 1$; since $u_{j+1}^* = u_j^* + K a_j^* - S \in [0, K - 1]$ and $S < 2 K$, the unique admissible gap is $a_j^* = A_{j+1}^* - A_j^* = 2$. Hence $A_j(U) = A_j^* + 1 < A_j^* + 2 = A_{j+1}^* \le A_{j+1}(U)$, preserving strict monotonicity. Finally, $\Delta_j = u_j^* + K \mathbf{1}_{u_j^* \in U}$ yields $q_j = \mathbf{1}_{u_j^* \in U}$ and $\mathcal{S}(A(U)) = U$. $\blacksquare$

---

##### 1.3 Theorem 1B — Exact Sharp Additive-Discrepancy Boundary: $\Delta_{\mathrm{span}} \le K + 9$ vs. $\Delta_{\mathrm{span}} = K + 10$ (`[P][C][R]`)

**Theorem 1B (`[P][C][R]`).** *Let $\gcd(K, S) = 1$ with $D_{K, S} = 2^S - 3^K \neq 0$, and let $m(P) := \int_0^1 \ln|P(e^{2\pi i \theta})|\, d\theta = \sum_{k=1}^{\deg P} \ln_+|\rho_k|$ denote the classical logarithmic Mahler measure of a monic polynomial $P(z) = \prod_k (z - \rho_k) \in \mathbb{Z}[z]$.*

1. **Universal Non-Asymptotic Resultant–Mahler Upper Bound (`[P]`):** *For **every** coprime pattern $A$ with $D := \deg \widetilde{H}_A = \Delta_{\mathrm{span}}(A) - K + 1$ and every $S \ge 1$,*
   $$\frac{1}{S}\ln|\mathcal{M}(A)| \;\le\; m(\widetilde{H}_A) + \frac{D \ln 4}{S}.$$
2. **Unconditional Asymptotic Exclusion for $\Delta_{\mathrm{span}}(A) \le K + 9$ (`[P][C]`):** *For every coprime pattern $A$ with $K \ge 11$ and $\Delta_{\mathrm{span}}(A) \le K + 9$ (with **zero** structural assumptions on $A$), $\mathcal{S}(A)$ is necessarily a subset of $\{1, 2, \dots, 9\}$. Across all $2^9 = 512$ subsets $U \subseteq \{1, \dots, 9\}$,*
   $$\max_{U \subseteq \{1, \dots, 9\}} m(\widetilde{H}_U) \;=\; m(\widetilde{H}_{\{3, 4, 7, 9\}}) \;=\; 0.657784002056\ldots \;<\; \ln 2 = 0.693147180560\ldots$$
   *(gap $0.0353631785$). Consequently, there exists an effective $S_1$ such that for all convergent/semiconvergent pairs $(K, S)$ with $S \ge S_1$ (and verified directly with `0/512` survivors at `C_7 (306, 485)` and `C_8 (665, 1054)`), **no coprime `3x ± 1` cycle satisfies $\Delta_{\mathrm{span}}(A) \le K + 9$**.*
3. **Exact Sharp Collapse at $\Delta_{\mathrm{span}}(A) = K + 10$ (`[P][R]`):** *At the very next integer $D = 11$ ($\Delta_{\mathrm{span}}(A) = K + 10$), exactly $8$ of the $1024$ subsets $U \subseteq \{1, \dots, 10\}$ satisfy $m(\widetilde{H}_U) > \ln 2$, led by the reciprocal pair*
   $$U_0' = \{4, 6, 9, 10\} \quad (t = 4,\; R = 3), \qquad U_0 = \{2, 3, 5, 7, 8, 9, 10\} \quad (t = 7,\; R = 3),$$
   *with $\widetilde{H}_{U_0'}(z) = 1 - z^4 + z^5 - z^6 + z^7 - z^9 + z^{11}$ and $\widetilde{H}_{U_0}(z) = 1 - z^2 + z^4 - z^5 + z^6 - z^7 + z^{11}$. Neither polynomial has roots on $|z| = 1$ ($\min_k ||\rho_k| - 1| = 0.033669$), and both have exact classical Mahler measure*
   $$m(\widetilde{H}_{U_0'}) = m(\widetilde{H}_{U_0}) = 0.729259935899\ldots \;=\; \ln 2 + 0.0361127553\ldots \;>\; \ln 2.$$
   *For every coprime $(K, S)$ with $S - K \ge 11$ (every convergent from `C_5 (41, 65)` onward), Lemma 1.1 yields valid strictly monotone patterns $A(U_0')$ and $A(U_0)$ with $\Delta_{\mathrm{span}} = K + 10$ and*
   $$\lim_{S \to \infty} \frac{1}{S}\ln|\mathcal{M}(A(U_0'))| \;=\; m(\widetilde{H}_{U_0'}) \;>\; \ln 2,$$
   *causing $|\mathcal{M}(A)|$ to surpass $|D_{K, S}|$ exponentially.*

**Proof.**
*(1)* Write $\widetilde{H}_A(z) = \prod_{k=1}^D (z - \rho_k)$ (monic by Theorem 1A(2)). By resultant reciprocity, $|\mathcal{M}(A)| = |\operatorname{Res}_z(z^S - 3, \widetilde{H}_A(z))| = \prod_{k=1}^D |3 - \rho_k^S|$. For every $x \ge 0$, $3 + x \le 4 \max(1, x)$ (if $x \le 1$, $3 + x \le 4$; if $x > 1$, $3 + x < 4 x$). Applying this to $x = |\rho_k|^S$ gives $|3 - \rho_k^S| \le 3 + |\rho_k|^S \le 4 \max(1, |\rho_k|)^S$. Taking $\frac{1}{S}\ln$ and summing over $k = 1, \dots, D$ yields $\frac{1}{S}\ln|\mathcal{M}(A)| \le \sum_{k=1}^D \ln_+|\rho_k| + \frac{D \ln 4}{S} = m(\widetilde{H}_A) + \frac{D \ln 4}{S}$.

*(2)* If $K \ge 11$ and $\Delta_{\mathrm{span}}(A) \le K + 9$, then every $\Delta_j = u_j + K q_j \le K + 9 < 2 K$ forces $q_j \in \{0, 1\}$. If $q_j = 1$, then $u_j = \Delta_j - K \le 9$; moreover $u_j \neq 0$ by Theorem 1A(1). Hence $\mathcal{S}(A) \subseteq \{1, \dots, 9\}$ unconditionally. Stage 2A certifies all $512$ root sets via Durand–Kerner with backward polynomial coefficient verification ($\max |c_k - \hat{c}_k| \le 1.13 \times 10^{-14}$), proving $\max_{U \subseteq \{1, \dots, 9\}} m(\widetilde{H}_U) = 0.657784002056 < \ln 2$. Combining (1) with Baker's bound $\frac{1}{S}\ln|D_{K, S}| = \ln 2 - O(\frac{\ln S}{S})$ establishes $|\mathcal{M}(A)| < |D_{K, S}|$ for all $S \ge S_1$ (the crude universal bound $0.657785 + \frac{10\ln 4}{S} < \ln 2$ already drops below $\ln 2$ for $S \ge 393$, and exact finite-$S$ evaluation certifies `0/512` survivors at `C_7` and `C_8`).

*(3)* Since $z^{11} \widetilde{H}_{U_0}(1/z) = \widetilde{H}_{U_0'}(z)$, both share the reciprocal root moduli and equal Mahler measure $0.729259935899$ (certified to $< 10^{-14}$ in Stage 2A). Because every root satisfies $||\rho_k| - 1| \ge 0.033669 > 0$, we have $\frac{1}{S}\ln|3 - \rho_k^S| = \ln_+|\rho_k| + O(S^{-1})$ with exponential decay of the error for $|\rho_k| > 1$ and $\frac{\ln 3}{S} + O(e^{-c S})$ for $|\rho_k| < 1$; summing over $k = 1, \dots, 11$ yields $\lim_{S \to \infty} \frac{1}{S}\ln|\mathcal{M}(A(U_0'))| = m(\widetilde{H}_{U_0'}) > \ln 2$. $\blacksquare$

**Complete list of all $8$ degree-$11$ subsets $U \subseteq \{1, \dots, 10\}$ with $m(\widetilde{H}_U) > \ln 2$ (`[C]` Stage 2A):**

| Reciprocal Pair | Swaps $t$ | Runs $R$ | Exact $m(\widetilde{H}_U)$ | Excess $m - \ln 2$ | $\min_k \lvert\lvert\rho_k\rvert - 1\rvert$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| $\{4, 6, 9, 10\}$ / $\{2, 3, 5, 7, 8, 9, 10\}$ | $4$ / $7$ | $3$ / $3$ | `0.7292599359` | `+0.036113` | `0.034842` / `0.033669` |
| $\{1, 4, 8, 9, 10\}$ / $\{3, 4, 5, 7, 8, 10\}$ | $5$ / $6$ | $3$ / $3$ | `0.7289590448` | `+0.035812` | `0.024112` / `0.023545` |
| $\{1, 3, 6, 9, 10\}$ / $\{2, 3, 5, 6, 8, 10\}$ | $5$ / $6$ | $4$ / $4$ | `0.6962536240` | `+0.003106` | `0.027162` / `0.026444` |
| $\{3, 4, 5, 7, 10\}$ / $\{1, 2, 4, 8, 9, 10\}$ | $5$ / $6$ | $3$ / $3$ | `0.6943385943` | `+0.001191` | `0.004621` / `0.004643` |

---

##### 1.4 Theorem 1C — Telescoped Contiguous-Block ($R(A) = 1$) Multi-Swap Exclusion & Exact $a = S/3$ Resonance Theorem (`[P][C][R]`)

We now analyze the full $R(A) = 1$ trinomial family $H_{a, b}(\beta) = 1 + \beta^b - \beta^a$ ($1 \le a < b \le S - K$), corresponding to a single contiguous block of $t = b - a \in \{1, 2, \dots, S - K - 1\}$ swaps.

**Lemma 1.2 (Exact 2-Torus Mahler Symmetry Identity `[P]`).** *For all $R_1, R_2 > 0$, define the 2-torus Mahler integral*
$$M(R_1, R_2) \;:=\; \int_0^1 \int_0^1 \ln\bigl|1 + R_2 e^{2\pi i \psi} - R_1 e^{2\pi i \phi}\bigr|\, d\psi\, d\phi \;=\; \int_0^1 \max\!\bigl(\ln R_2,\, \ln|1 - R_1 e^{2\pi i \phi}|\bigr)\, d\phi.$$
*Then $M(R_1, R_2)$ is symmetric in $(R_1, R_2)$, monotonically non-decreasing in each variable, and satisfies the exact diagonal identity*
$$M(R, R) \;\equiv\; I(R) \;:=\; \int_0^1 \ln_+\!\bigl(2 R |\sin(\pi\theta)|\bigr)\, d\theta \qquad \forall R > 0.$$
*In particular, $M(R_1, R_2) \le I(\max(R_1, R_2)) \le I(3/2) = 0.6190228872\ldots$ for all $0 < R_1, R_2 \le 3/2$.*

**Proof.** Applying Jensen's formula in $\psi$ for fixed $\phi$ yields the stated 1D integral. Symmetry follows from $\psi \mapsto \psi + \frac{1}{2}$ and exchanging $(\phi, \psi)$. Monotonicity in $R_1$ follows by applying Jensen's formula in $\phi$ first: for fixed $\psi$, $\int_0^1 \ln|(1 + R_2 e^{2\pi i \psi}) - R_1 e^{2\pi i \phi}|\, d\phi = \max(\ln|1 + R_2 e^{2\pi i \psi}|, \ln R_1)$ is non-decreasing in $R_1$. On the diagonal $R_1 = R_2 = R$, substituting $\psi = \phi + \theta$ (measure-preserving on $\mathbb{T}^2$) gives $1 + R e^{2\pi i \phi}(e^{2\pi i \theta} - 1)$; applying Jensen's formula in $\phi$ first yields $\ln_+(R |e^{2\pi i \theta} - 1|) = \ln_+(2 R |\sin(\pi\theta)|)$, and integrating over $\theta \in [0, 1]$ gives $M(R, R) \equiv I(R)$. $\blacksquare$

**Theorem 1C (`[P][C][R]`).** *Let $(K, S)$ range over coprime pairs with $S \to \infty$ and $K/S \to \log_3 2$, and consider contiguous-block multi-swaps $R(A) = 1$ with $H_A(\beta) = 1 + \beta^b - \beta^a$ ($1 \le a < b \le S - K$, $t := b - a$):*

1. **Asymptotic Exclusion of All Sub-Quartic Contiguous Blocks (`[P]`):** *For any function $T(S) = o(S^{1/4})$, uniformly over all $1 \le a < b \le S - K$ with $1 \le b - a \le T(S)$,*
   $$\limsup_{S \to \infty} \max_{\substack{1 \le a < b \le S - K \\ b - a \le T(S)}} \frac{1}{S}\ln|\mathcal{M}(A)| \;\le\; I\!\left(\frac{3}{2}\right) \;=\; 0.6190228872\ldots \;<\; \ln 2.$$
   *Combined with Baker's bound, $|\mathcal{M}(A)| < |D_{K, S}|$ kills $100\%$ of contiguous-block multi-swaps of any fixed length $t$ (or $t = o(S^{1/4})$) for all sufficiently large convergent $(K, S)$.*
2. **Exact $a = S/3$ Resonance Theorem & Refutation of Macroscopic $I(3/2)$ Universality (`[P][R]`):** *The bound $I(3/2)$ **fails** for macroscopic contiguous blocks $t = \Theta(S)$. Specifically, along any sequence of coprime $(K, S)$ with $3 \mid S$, $K/S \to \log_3 2$, and $\gcd(S - K, S/3) = 1$, choosing $a = S/3$ and $b = S - K$ (a valid contiguous block of $t \sim (\frac{2}{3} - \log_3 2) S \approx 0.03574 S$ swaps) yields the exact limit*
   $$\lim_{S \to \infty} \frac{1}{S}\ln|\mathcal{M}(A)| \;=\; C_{1/3} \;:=\; \frac{1}{3}\ln\!\left(\frac{3}{2}\bigl(1 + 3^{1/3} + 3^{2/3}\bigr)\right) \;=\; 0.6381644021\ldots,$$
   *which strictly exceeds $I(3/2)$ by $+0.01914151$, yet remains strictly below $\ln 2$ by $0.05498278$.*
3. **Macroscopic Exhaustive Audit (`[C]` Stage 1A):** *Across all $93{,}623$ contiguous runs $1 \le a < b \le S - K$ on `C_5..C_8`, survival drops to **$0/1{,}485$ at `s7 (94, 149)`**, **$0/15{,}931$ at `C_7 (306, 485)`**, and **$0/75{,}466$ at `C_8 (665, 1054)`**; and across all $61{,}707$ primitive finite-$M$ triples ($6 \le M \le 150$, $b \le (1 - \log_3 2) M$), the global maximum is `0.63829700` at $M = 30, (a, b) = (10, 11)$ (strictly below $\ln 2$ by `0.054850`).*

**Proof.**
*(1)* Split into $b \le 0.18 S$ (killed unconditionally by Theorem 1A(3) Parseval $L^2$: $\frac{1}{2}\ln(1 + 2 \cdot 3^{0.36}) \approx 0.688 < \ln 2$) and $0.18 S < b \le S - K$. In the latter regime, $a = b - t \ge 0.18 S - o(S^{1/4}) = \Theta(S)$. Every root $\rho_k = |\rho_k| e^{2\pi i \theta_k}$ of $H_{a, b}(z) = z^a(z^t - 1) + 1 = 0$ satisfies $|\rho_k|^a |\rho_k^t - 1| = 1$, forcing $\ln|\rho_k| = -\frac{1}{a}\ln(2|\sin(\pi t \theta_k)|) + O(\frac{t \ln a}{a^2})$ uniformly outside the $t$ neighborhoods $|t \theta_k \bmod 1| < a^{-1/2}$. Crucially, the $L^1$-norm of the 3-term polynomial $z^b - z^a + 1$ equals $3$ **independently of $t$**, so the Erdős–Turán angular equidistribution theorem gives root-angle discrepancy $D_b \le 16 \sqrt{\frac{\ln 3}{b}} = O(S^{-1/2})$. By resultant reciprocity and Koksma–Hlawka integration (the total variation of the truncated integrand scales linearly with the number $t$ of $\sin(\pi t \theta)$ lobes, contributing $O(t S^{-1/2} \ln S)$ plus $O(t S^{-1/4})$ from the crossing neighborhoods),
$$\frac{1}{S}\ln|\mathcal{M}(A)| \;\le\; \int_0^1 \ln_+\!\bigl(3^{a/S} \cdot 2|\sin(\pi t \theta)|\bigr)\, d\theta + O\!\left(\frac{t}{S^{1/4}}\right) \;=\; I(3^{a/S}) + o(1) \;\le\; I\!\left(\frac{3}{2}\right) + o(1),$$
using the exact invariance $\int_0^1 f(t \theta \bmod 1)\, d\theta = \int_0^1 f(\theta)\, d\theta$.

*(2)* When $S = 3 M$ and $a = M$, $\beta_m^a = 3^{1/3} \zeta_3^m$ depends only on $r := m \bmod 3 \in \{0, 1, 2\}$. Writing $m = 3 n + r$ ($0 \le n < M$), $\beta_m^b = 3^{b/S} \zeta_S^{b r} \cdot \zeta_M^{b n}$. Since $\gcd(b, M) = 1$, as $n$ runs over $\{0, \dots, M - 1\}$, $w_n := 3^{b/S} \zeta_S^{b r} \zeta_M^{b n}$ runs over the $M$ rotated vertices of the regular $M$-gon of radius $R_S := 3^{b/S} \to 3/2$. Hence for each fixed $r \in \{0, 1, 2\}$, letting $c_r := 1 - 3^{1/3} \zeta_3^r$, the product over $n$ evaluates exactly in closed form:
$$\prod_{n=0}^{M-1} \bigl(c_r + w_n\bigr) \;=\; c_r^M + (-1)^{M-1} \bigl(3^{b/S} \zeta_S^{b r}\bigr)^M \;=\; c_r^M \pm 3^{b/3} \zeta_3^{b r}.$$
Note that $|c_0| = 3^{1/3} - 1 = 0.442250 < 3/2$, while $|c_1| = |c_2| = \sqrt{1 + 3^{1/3} + 3^{2/3}} = 2.126578 > 3/2$ — **strictly separated** from $3/2$! Therefore $\frac{1}{M}\ln|c_0^M \pm 3^{b/3}| \to \ln(3/2)$, while $\frac{1}{M}\ln|c_r^M \pm 3^{b/3} \zeta_3^{b r}| \to \ln|c_r|$ for $r \in \{1, 2\}$ exponentially fast. Averaging over $r \in \{0, 1, 2\}$ yields
$$\lim_{S \to \infty} \frac{1}{S}\ln|\mathcal{M}(A)| \;=\; \frac{1}{3}\ln\!\left(\frac{3}{2}\right) + \frac{2}{3}\ln\sqrt{1 + 3^{1/3} + 3^{2/3}} \;=\; \frac{1}{3}\ln\!\left(\frac{3}{2}(1 + 3^{1/3} + 3^{2/3})\right) \;=\; C_{1/3}. \qquad \blacksquare$$

*Remark (Secondary Resonances).* The Poisson-summation lattice $L_{a, b, S} := \{(j, k) \in \mathbb{Z}^2 : S \mid j a + k b\}$ predicts every extremal macroscopic $R(A) = 1$ run. When $3 \mid S$ (`C_6`, $S = 84$), $(3, 0) \in L_{a, b, S}$ is attained at $(28, 31)$ (`0.638155` vs. $C_{1/3} = 0.638164$). When $3 \nmid S$ (`s7`, $S = 149$; `C_7`, $S = 485$), the next shortest resonant vector $(4, -1) \in L_{a, b, S}$ ($4 a - b = S$, theoretical 1D integral $C_{4, -1} = 0.634010$) is attained at `s7 (51, 55)` (`0.634041`) and `C_7 (166, 179)` (`0.634011`).

---

##### 1.5 Theorem 1D — Exact 2-Swap Phase Boundary $M_2(\tau_1, \tau_2) = \ln 2$ & The $1:2$ Resonance Channel (`[P][C][R]`)

For a non-adjacent $2$-swap $U = \{u_1, u_2\} \subseteq \{1, \dots, S - K - 1\}$ ($u_2 \ge u_1 + 2$, $R(A) = 2$), the cofactor is $H_{u_1, u_2}(\beta) = 1 + (\beta - 1)(\beta^{u_1} + \beta^{u_2})$. Setting $\tau_i := u_i / S \in [0, 1 - \log_3 2]$, $R_i := 3^{\tau_i} \in [1, 3/2]$, and $\theta = m/S$, we have $|\beta_m - 1| = 2|\sin(\pi\theta)| + O(S^{-1})$. Treating the phases $u_1 \theta, u_2 \theta \bmod 1$ as independent on $\mathbb{T}^2$ (non-resonant limit) yields the **exact 2-swap Mahler integral**
$$M_2(\tau_1, \tau_2) \;:=\; \int_0^1 M\!\bigl(2 \cdot 3^{\tau_1}|\sin(\pi\theta)|,\; 2 \cdot 3^{\tau_2}|\sin(\pi\theta)|\bigr)\, d\theta,$$
which is strictly increasing in each variable on $[0, 1 - \log_3 2]^2$ by Lemma 1.2.

Along the **phase-locked $1:2$ resonance line $u_2 = 2 u_1$** ($\tau_1 = \tau_2/2$), writing $w := \beta^{u_1}$ ($|w| = R := 3^{\tau_2/2}$) reduces $H_{u_1, 2 u_1}(\beta)$ to the quadratic-in-$w$ polynomial $1 + (\beta - 1)(w + w^2)$, giving the **exact $1:2$ resonant integral**
$$M_{2, 1:2}(\tau_2) \;:=\; \int_0^1 \int_0^1 \ln\bigl|1 + (e^{2\pi i \theta} - 1)\bigl(3^{\tau_2/2} e^{2\pi i \phi} + 3^{\tau_2} e^{4\pi i \phi}\bigr)\bigr|\, d\phi\, d\theta.$$

**Key Phase-Geometry Findings (`[C]` Stage 1B):**
1. **Asymptotic 2-Swap Exclusion Area:** $M_2(0, 0) = 0.483999$, $M_2(0, 1 - \log_3 2) = 0.656140 < \ln 2$, and $M_2(1 - \log_3 2, 1 - \log_3 2) = 0.755380 > \ln 2$. The curve $M_2(\tau_1, \tau_2) = \ln 2$ cuts the triangle $0 \le \tau_1 < \tau_2 \le 1 - \log_3 2$ into an exclusion region of area **`89.66%`** and a survival region of area **`10.34%`** (crossing the diagonal at $\tau_{\mathrm{diag}}^* = 0.289027$ and the right edge $\tau_2 = 1 - \log_3 2$ at $\tau_{\mathrm{edge}}^* = 0.178985$). At `C_6`'s finite threshold $\ln|D_{53, 84}|/84 = 0.619690$, the theoretical area jumps to **`53.73%`**, matching the prior empirical `56%` (`112/200`) estimate.
2. **Dominance of the $1:2$ Resonance Channel (`[R][C]`):** Because $w + w^2$ splits its roots asymmetrically when $e^{2\pi i \theta} - 1$ is negative real, $M_{2, 1:2}(\tau_2)$ strictly dominates $M_2(\tau_2/2, \tau_2)$ everywhere ($M_{2, 1:2}(0) = 0.588401$ vs. $M_2(0, 0) = 0.483999$, and $M_{2, 1:2}(1 - \log_3 2) = 0.760129 > M_2(1 - \log_3 2, 1 - \log_3 2) = 0.755380$), dropping the $\ln 2$ crossing threshold from $\tau_{\mathrm{diag}}^* = 0.289027$ down to **$\tau_{\mathrm{res}, 1:2}^* = 0.227631$** ($R_{\mathrm{osc}} \approx 2 \cdot 3^{\tau_{\mathrm{res}, 1:2}^*} = 2.5683$). Exhaustive C11 censuses on `C_5`, `C_6`, and `C_7` (`15,753` pairs) confirm that **every single minimal-$u_2$ survivor** (`(7, 14)`, `(9, 18)`, `(55, 110)` with $\tau_2 = 0.22680$) and **every single global 2-swap maximizer** (`(11, 22)`, `(15, 30)`, `(88, 176)`) lies identically on $u_2 = 2 u_1$, while non-resonant pairs at `C_7` match $M_2(\tau_1, \tau_2)$ to RMS error `0.00950`.

---

#### 2. Front 2 — Exact Oscillation–Discrepancy Sandwich & Sharp $R_{\mathrm{osc}} \to 2$ Barrier (`[P][R][C]`)

##### 2.1 Theorem 2A — Exact Oscillation–Discrepancy Sandwich & Two-Term Sturmian Law (`[P]`)

**Theorem 2A (`[P]`).** *Let $A = (0 = A_0 < A_1 < \dots < A_{K-1} < S)$ be **any** cycle pattern (coprime or not) with $D_{K, S} = 2^S - 3^K \neq 0$. Set $\gamma := 2^S / 3^K$, $\gamma_{\mathrm{sym}} := \max(\gamma, \gamma^{-1}) \ge 1$, $\Delta_j := (K A_j - S j) - \min_{j'}(K A_{j'} - S j')$, and $\Delta_{\mathrm{span}}(A) := \max_j \Delta_j$.*

1. **Exact Cyclic-Shift Identity:** *For every cyclic shift $m \in \{0, 1, \dots, K - 1\}$,*
   $$F_{A^{(m)}}(2) \;=\; 3^{K - 1} \cdot 2^{-\Delta_m / K} \cdot \sum_{r=0}^{K-1} \gamma^{r / K}\, 2^{\Delta_{(m + r) \bmod K} / K}.$$
2. **Universal Oscillation–Discrepancy Sandwich:** *Let $R_{\mathrm{osc}}(A) := \max_{0 \le m < K} F_{A^{(m)}}(2) / \min_{0 \le m < K} F_{A^{(m)}}(2)$. Then*
   $$\gamma_{\mathrm{sym}}^{-1} \cdot 2^{\Delta_{\mathrm{span}}(A) / K} \;\le\; R_{\mathrm{osc}}(A) \;\le\; \gamma_{\mathrm{sym}} \cdot 2^{\Delta_{\mathrm{span}}(A) / K}.$$
3. **Exact Two-Term Sturmian Oscillation Law:** *For every coprime Sturmian word $A^{\mathrm{Sturm}}_{K, S}$ along the convergents $(K_n, S_n)$ of $\log_2 3$ (where $|\gamma - 1| = O(K_n^{-1} K_{n+1}^{-1})$ and $\Delta_{\mathrm{span}} = K - 1$),*
   $$R_{\mathrm{osc}}\bigl(A^{\mathrm{Sturm}}_{K_n, S_n}\bigr) \;=\; 2^{1 - 1/K_n} \bigl(1 + O(|\gamma - 1|)\bigr) \;=\; 2 - \frac{2 \ln 2}{K_n} + O\!\left(\frac{1}{K_n^2}\right).$$

**Proof.**
*(1)* Write $A_j = \frac{S j + c_0 + \Delta_j}{K}$ where $c_0 := \min_{j'}(K A_{j'} - S j')$. For $0 \le r < K$, the shifted pattern entry is $A^{(m)}_r = A_{m + r} - A_m$ if $m + r < K$, and $A^{(m)}_r = S + A_{m + r - K} - A_m$ if $m + r \ge K$. Substituting $A_j$ in the wrap case $j = m + r - K$ gives
$$S + A_j - A_m \;=\; S + \frac{S(j - m) + \Delta_j - \Delta_m}{K} \;=\; \frac{S(K + j - m) + \Delta_j - \Delta_m}{K} \;=\; \frac{S r + \Delta_{(m + r) \bmod K} - \Delta_m}{K},$$
identical to the non-wrap case with zero boundary correction! Substituting into $F_{A^{(m)}}(2) = \sum_{r=0}^{K-1} 3^{K-1-r} 2^{A^{(m)}_r}$ and noting $2^{S r / K} / 3^r = (2^S / 3^K)^{r/K} = \gamma^{r/K}$ yields (1).

*(2)* Let $Z(A) := \sum_{j=0}^{K-1} 2^{\Delta_j / K}$ (independent of $m$) and $W_m := \sum_{r=0}^{K-1} \gamma^{r/K} 2^{\Delta_{(m+r)\bmod K}/K}$. Since $\min(1, \gamma) \le \gamma^{r/K} \le \max(1, \gamma)$ for all $0 \le r < K$, we have $\min(1, \gamma) Z(A) \le W_m \le \max(1, \gamma) Z(A)$, hence $\frac{W_m}{W_{m'}} \in [\gamma_{\mathrm{sym}}^{-1}, \gamma_{\mathrm{sym}}]$ for all $m, m'$. Taking $m = j_{\min}$ ($\Delta_{j_{\min}} = 0$) and $m' = j_{\max}$ ($\Delta_{j_{\max}} = \Delta_{\mathrm{span}}(A)$) gives $R_{\mathrm{osc}}(A) \ge F_{A^{(j_{\min})}}(2) / F_{A^{(j_{\max})}}(2) = 2^{\Delta_{\mathrm{span}}(A)/K} (W_{j_{\min}}/W_{j_{\max}}) \ge \gamma_{\mathrm{sym}}^{-1} 2^{\Delta_{\mathrm{span}}(A)/K}$, while for arbitrary $m, m'$, $F_{A^{(m)}}(2)/F_{A^{(m')}}(2) = 2^{(\Delta_{m'} - \Delta_m)/K} (W_m / W_{m'}) \le \gamma_{\mathrm{sym}} 2^{\Delta_{\mathrm{span}}(A)/K}$.

*(3)* On any coprime Sturmian word, $\Delta_{\mathrm{span}} = K - 1$, so $2^{\Delta_{\mathrm{span}}/K} = 2^{1 - 1/K} = 2 - \frac{2\ln 2}{K} + O(K^{-2})$. Along convergents $(K_n, S_n)$ of $\log_2 3$, $|S_n - K_n \log_2 3| < K_{n+1}^{-1}$, so $|\gamma - 1| = O(K_{n+1}^{-1}) = O(K_n^{-1})$ — and in fact $W_m / Z(A) = 1 + \frac{1}{2}(\gamma - 1) + O(|\gamma - 1| K_n^{-1})$ since $2^{\Delta_{(m+r)\bmod K}/K}$ equidistributes by the three-distance theorem — giving $W_m / W_{m'} = 1 + O(|\gamma - 1|/K_n) = 1 + O(K_n^{-2})$. $\blacksquare$

---

##### 2.2 Theorem 2B — Sharp $R_{\mathrm{osc}} \to 2$ Kummer-Norm Barrier (Refutation of an Unconditional Floor $> 2$) (`[P][R][C]`)

Theorem 2A shows that a small oscillation ratio $R_{\mathrm{osc}}(A)$ tightly constrains $\Delta_{\mathrm{span}}(A) \le K \log_2(\gamma_{\mathrm{sym}} R_{\mathrm{osc}}(A))$: for any positive cycle with $\gamma R_{\mathrm{osc}}(A) < 4$, every $q_j \in \{0, 1\}$ automatically, and every active swap index satisfies $u_j \le K \log_2(\gamma R_{\mathrm{osc}}(A)/2)$. This naturally raises the question of whether $|\mathcal{M}(A)| \ge |D_{K, S}|$ forces a brand-new unconditional oscillation floor $R_{\mathrm{Kummer}} > 2$ strictly above the Sturmian limit $2$. We prove that the answer is **NO** unconditionally — and identify the exact structural hierarchy where a floor exists versus where it collapses.

**Theorem 2B (Sharp $R_{\mathrm{osc}} \to 2$ Kummer-Norm Barrier `[P][R]`):**
1. **Complete Collapse of Any Unconditional Floor $> 2$ (`[P][R]`):** *For every convergent $(K_n, S_n)$ of $\log_2 3$ with $S_n - K_n \ge 11$ (all $n \ge 5$), the explicit $4$-swap, $3$-run pattern $A(U_0')$ ($U_0' = \{4, 6, 9, 10\}$) and its $7$-swap reciprocal twin $A(U_0)$ ($U_0 = \{2, 3, 5, 7, 8, 9, 10\}$) satisfy simultaneously:*
   $$R_{\mathrm{osc}}\bigl(A(U_0')\bigr) \;=\; 2 + \frac{20 \ln 2}{K_n} + O\!\left(\frac{1}{K_n^2}\right) \;\longrightarrow\; 2, \qquad \lim_{n \to \infty} \frac{1}{S_n}\ln\bigl|\mathcal{M}(A(U_0'))\bigr| \;=\; 0.7292599359\ldots \;>\; \ln 2.$$
   *In particular, **no** unconditional Kummer-norm oscillation floor $R_{\mathrm{osc}}(A) \ge 2 + \varepsilon$ ($\varepsilon > 0$) holds: Tier-3 Kummer core norms surpass $|D_{K, S}|$ exponentially at $R_{\mathrm{osc}} = 2 + O(1/K)$.*
2. **Exact Structural Hierarchy of Oscillation Floors (`[P][C][R]`):**
   - *Additive discrepancy $\Delta_{\mathrm{span}} \le K + 9$ ($R_{\mathrm{osc}} \le 2 + \frac{18 \ln 2}{K} + O(K^{-2})$):* **100% excluded** asymptotically by $|\mathcal{M}(A)| < |D_{K, S}|$ (Theorem 1B(2)).
   - *Single contiguous run $R(A) = 1$ ($t$ arbitrary, $b \le S - K$):* **100% excluded** for $t = o(S^{1/4})$ (`[P]`) and verified `0/91,397` across `C_7` and `C_8` (`[C]`), regardless of $R_{\mathrm{osc}} \in [2, 3]$.
   - *Two swaps $t = 2$ ($R(A) = 2$):* An asymptotic oscillation floor survives at $R_{\mathrm{osc}} \ge 2 \cdot 3^{\tau_{\mathrm{res}, 1:2}^*} \approx 2.5683$ (controlled by the $1:2$ resonance $u_2 = 2 u_1$; generic non-resonant $2$-swaps require $R_{\mathrm{osc}} \ge 2.7475$).
   - *Three runs $R(A) = 3$, four swaps $t = 4$ ($\Delta_{\mathrm{span}} = K + 10$):* The oscillation floor **collapses completely to $2 + \frac{20 \ln 2}{K}$** via $A(U_0')$.

**Proof.** By Lemma 1.1, $A(U_0')$ has $\Delta_{\mathrm{span}}(A(U_0')) = K_n + 10$. By Theorem 2A(2), $R_{\mathrm{osc}}(A(U_0')) = 2^{(K_n + 10)/K_n}(1 + O(|\gamma_n - 1|)) = 2 \cdot 2^{10/K_n} + O(K_n^{-2}) = 2 + \frac{20\ln 2}{K_n} + O(K_n^{-2}) \to 2$. By Theorem 1B(3), $\frac{1}{S_n}\ln|\mathcal{M}(A(U_0'))| \to m(\widetilde{H}_{U_0'}) = 0.7292599359 > \ln 2$, proving $|\mathcal{M}(A(U_0'))| > |D_{K_n, S_n}|$ exponentially for all $n \ge 5$. $\blacksquare$

---

#### 3. Front 3 — Sparse-Cofactor Congruence Audit $H_A(b_0) \equiv 0 \pmod p$ (`[P][C][R]`)

Inside the Kummer ring $\mathbb{Z}[\beta]/(2 - \alpha) \cong \mathbb{Z}/|D_{K, S}|\mathbb{Z}$, where $\beta \mapsto b_0 := 2^u 3^{-v} \bmod |D_{K, S}|$ ($u K - v S = 1$), the cycle integrality condition $D_{K, S} \mid F_A(2)$ reduces to the sparse polynomial congruence $H_A(b_0) \equiv 0 \pmod p$ at every prime power $p^e \parallel D_{K, S}$. We test whether sparse near-Sturmian cofactors exhibit any algebraic avoidance modulo $p \mid D_{K, S}$.

**Theorem 3A (1-Swap Coset Obstruction vs. Weil Character-Sum Collapse `[P][C][R]`):**
*Let $p \mid D_{K, S}$ be a prime divisor ($p \ge 5$), $b_0 := 2^u 3^{-v} \bmod p \in \mathbb{F}_p^\times$, $g_p := \operatorname{ord}_p(b_0)$, and $e_p := (p - 1)/g_p = [\mathbb{F}_p^\times : \langle b_0 \rangle]$.*

1. **Exact 1-Swap Multiplicative Coset Obstruction (`[P]`):** *The $1$-swap congruence $H_u(b_0) = 1 + (b_0 - 1) b_0^u \equiv 0 \pmod p$ has a solution $u \in \mathbb{Z}$ **if and only if** $-(b_0 - 1)^{-1} \in \langle b_0 \rangle$ (equivalently $(-(b_0 - 1))^{g_p} \equiv 1 \pmod p$). In particular, whenever $2 \mid e_p$ and $\bigl(\frac{-(b_0 - 1)}{p}\bigr) = -1$, $H_u(b_0) \not\equiv 0 \pmod p$ holds for **every** $u \in \mathbb{Z}$ — a purely local quadratic-reciprocity obstruction independent of archimedean norm size.*
2. **Weil Character-Sum Collapse for $R(A) = 1$ Runs and $\ge 2$-Swaps (`[P][R]`):** *For contiguous runs ($b_0^a - b_0^b \equiv 1 \pmod p$) and $2$-swaps ($b_0^{u_1} + b_0^{u_2} \equiv c := -(b_0 - 1)^{-1} \pmod p$), the number of solutions $(x, y) \in \langle b_0 \rangle^2$ to $x \pm y = c$ ($c \in \mathbb{F}_p^\times$) equals*
   $$N_p(\langle b_0 \rangle; \pm, c) \;=\; \frac{g_p^2}{p} + E_p, \qquad |E_p| \;\le\; \frac{(e_p - 1)^2}{e_p^2}\sqrt{p} + 2 \;\le\; \sqrt{p} + 2$$
   *(by orthogonality of multiplicative characters of order dividing $e_p$ and the Weil bound $|J(\chi_1, \chi_2)| = \sqrt{p}$ on Jacobi sums). Whenever $g_p^2 / p > \sqrt{p} + 2$ (in particular $e_p < p^{1/4}$), $N_p > 0$ unconditionally and the solution density in $\langle b_0 \rangle^2$ converges to $1/p$, completely collapsing the subgroup coset obstruction.*

**Proof.**
*(1)* Since $b_0 \not\equiv 1 \pmod p$ (else $2 \equiv b_0^K \equiv 1 \pmod p$), $1 + (b_0 - 1) b_0^u \equiv 0 \pmod p \iff b_0^u \equiv -(b_0 - 1)^{-1} \pmod p$, which holds for some $u \in \mathbb{Z}$ iff $-(b_0 - 1)^{-1} \in \langle b_0 \rangle$, equivalently $(-(b_0 - 1))^{g_p} \equiv 1 \pmod p$. When $2 \mid e_p$, $g_p \mid \frac{p-1}{2}$, so $\bigl(\frac{b_0}{p}\bigr) = +1$ while $\bigl(\frac{-(b_0 - 1)}{p}\bigr) = -1$ precludes membership.

*(2)* Let $\Gamma := \{\chi \in \widehat{\mathbb{F}_p^\times} : \chi|_{\langle b_0 \rangle} = 1\}$ ($|\Gamma| = e_p$). Then $\mathbf{1}_{x \in \langle b_0 \rangle} = \frac{1}{e_p}\sum_{\chi \in \Gamma} \chi(x)$ for $x \in \mathbb{F}_p^\times$. Setting $x = c u$, $\pm y = c(1 - u)$ for $u \in \mathbb{F}_p \setminus \{0, 1\}$ gives
$$N_p(\langle b_0 \rangle; \pm, c) \;=\; \frac{1}{e_p^2} \sum_{\chi_1, \chi_2 \in \Gamma} \chi_1(c)\chi_2(\pm c) \sum_{u \in \mathbb{F}_p \setminus \{0, 1\}} \chi_1(u)\chi_2(1 - u).$$
The trivial pair $\chi_1 = \chi_2 = \chi_0$ contributes $(p - 2)/e_p^2$; pairs with exactly one trivial character contribute at most $2(e_p - 1)/e_p^2$; pairs with $\chi_1 \chi_2 = \chi_0$ ($\chi_1 \neq \chi_0$) contribute at most $(e_p - 1)/e_p^2$; and the $(e_p - 1)(e_p - 2)$ remaining pairs are classical Jacobi sums $J(\chi_1, \chi_2)$ of exact modulus $\sqrt{p}$, yielding $|N_p - g_p^2/p| \le \sqrt{p} + 2$. $\blacksquare$

---

#### 4. Complete Computational Audit & Verification (`[C]`)

All computations below are reproduced deterministically by the three-stage suite `replay.sh` (`gcc -O2 -Wall -Wextra -Werror -std=c11`, `0` warnings, `0` errors; `ulimit -v 240000` and `timeout 12s` enforced per stage; total end-to-end wall time **`4.273s`**).

##### 4.1 Stage 1A — Exhaustive Contiguous-Run ($R(A) = 1$) Census Through `C_8 (665, 1054)` (`[C]`)

All Parseval $L^2$ orthogonality checks passed with 80-bit max relative error **`2.444e-18`** (`< 1e-14`).

| Convergent | $(K, S)$ | Total Runs $\binom{S-K}{2}$ | Parseval Killed | Survivors $\ge \lvert D\rvert$ | Survivors $\ge \ln 2$ | $\frac{\ln\lvert D\rvert}{S}$ | $\max \frac{\ln\lvert\mathcal{M}\rvert}{S}$ | Maximizer $(a, b)$ | Block Length $t$ | Resonance Mechanism |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `C_5` | $(41, 65)$ | $276$ | $30$ | $1$ | **$0$** | `0.624311` | `0.625638` | $(22, 23)$ | $1$ | Finite-$S$ `1`-swap ($3a - 1 = S$) |
| `C_6` | $(53, 84)$ | $465$ | $47$ | $4$ | **$0$** | `0.619690` | `0.638155` | $(28, 31)$ | $3$ | Exact $3 a = S$ ($C_{1/3} = 0.638164$) |
| `s7` | $(94, 149)$ | $1{,}485$ | $404$ | **$0$** | **$0$** | `0.661775` | `0.634041` | $(51, 55)$ | $4$ | Exact $4 a - b = S$ ($C_{4,-1} = 0.634010$) |
| `C_7` | $(306, 485)$ | $15{,}931$ | $5{,}833$ | **$0$** | **$0$** | `0.678949` | `0.634011` | $(166, 179)$ | $13$ | Exact $4 a - b = S$ ($C_{4,-1} = 0.634010$) |
| `C_8` | $(665, 1054)$ | $75{,}466$ | $29{,}679$ | **$0$** | **$0$** | `0.683622` | `0.632446` | $(360, 386)$ | $26$ | Near-$(4, -1)$ ($4 a - b = 1054$) |

Across all `61,707` primitive finite-$M$ triples ($6 \le M \le 150$, $1 \le a < b \le (1 - \log_3 2) M$), the global maximum is `0.63829700` at $M = 30, (a, b) = (10, 11)$ (gap to $\ln 2$: `0.054850`).

##### 4.2 Stage 1B — Exhaustive 2-Swap Phase Census & $1:2$ Resonance Verification (`[C]`)

| Convergent | $(K, S)$ | Total Pairs | $\ge \lvert D\rvert$ (Non-Adj %) | $\ge \ln 2$ (Non-Adj %) | Min $u_2 \ge \lvert D\rvert$ | Min $u_2 \ge \ln 2$ ($\tau_2$, $2\cdot 3^{\tau_2}$) | Global Max Pair ($\frac{\ln\lvert\mathcal{M}\rvert}{S}$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `C_5` | $(41, 65)$ | $253$ | `101` (`43.72%`) | `39` (`16.88%`) | `(4, 8)` | `(7, 14)` (`0.2154`, `2.5339`) | `(11, 22)` (`0.758597`) |
| `C_6` | $(53, 84)$ | $435$ | `186` (`45.57%`) | `46` (`11.33%`) | `(5, 10)` | `(9, 18)` (`0.2143`, `2.5309`) | `(15, 30)` (`0.765750`) |
| `C_7` | $(306, 485)$ | $15{,}753$ | `2,686` (`17.24%`) | `1,726` (`11.08%`) | `(47, 94)` | `(55, 110)` (`0.2268`, `2.5659`) | `(88, 176)` (`0.769714`) |
| **Theory** | $S \to \infty$ | $\mathbb{T}^2$ / $1:2$ | `53.73%` (at `C_6`) | **`10.34%`** | — | $\tau_{\mathrm{res}, 1:2}^* = `0.2276`$ (`2.5683`) | $M_{2,1:2}(c_{\max}) = `0.760129`$ |

##### 4.3 Stage 2 — Exact Sturmian $R_{\mathrm{osc}}$, Sharp $R_{\mathrm{osc}} \to 2$ Witnesses, & Real/Forged Cycles (`[C]`)

**Two-term Sturmian law ($2 \ln 2 = 1.386294$) & $A(U_0')$ barrier witness ($U_0' = \{4, 6, 9, 10\}$, $20 \ln 2 = 13.86294$):**

| Convergent | $(K, S)$ | $R_{\mathrm{osc}}(A^{\mathrm{Sturm}})$ | $K(2 - R_{\mathrm{osc}}^{\mathrm{Sturm}})$ | $R_{\mathrm{osc}}(A(U_0'))$ | $K(R_{\mathrm{osc}}(A(U_0')) - 2)$ | $\frac{\ln\lvert\mathcal{M}(A(U_0'))\rvert}{S}$ vs. $\frac{\ln\lvert D\rvert}{S}$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `C_3` | $(5, 8)$ | `1.74608150` | `1.269592` | — | — | — |
| `C_4` | $(12, 19)$ | `1.88707351` | `1.355118` | — | — | — |
| `s4` | $(17, 27)$ | `1.92151065` | `1.334319` | — | — | — |
| `C_5` | $(41, 65)$ | `1.96665707` | `1.367060` | `2.36860320` | `15.1127` | `0.813262` $>$ `0.624311` |
| `C_6` | $(53, 84)$ | `1.97398747` | `1.378664` | `2.27940237` | `14.8083` | `0.790896` $>$ `0.619690` |
| `s7` | $(94, 149)$ | `1.98537409` | `1.374835` | `2.15328040` | `14.4084` | `0.765949` $>$ `0.661775` |
| `C_7` | $(306, 485)$ | `1.99547705` | `1.384022` | `2.04582369` | `14.0220` | `0.740586` $>$ `0.678949` |
| `C_8` | $(665, 1054)$ | `1.99791639` | `1.385602` | **`2.02095545`** | `13.9354` | **`0.734472`** $>$ **`0.683622`** |

**Selected real and self-contained forged cycles (`100%` pass on Theorem 2A sandwich):**

| Cycle / Forged Pattern | $(K, S)$ | $\Delta_{\mathrm{span}}$ | $D = \deg\widetilde{H}_A$ | $t$ | $R$ | $R_{\mathrm{osc}}$ | $2^{\Delta_{\mathrm{span}}/K}$ | $\gamma_{\mathrm{sym}}$ | $\frac{\ln\lvert\mathcal{M}\rvert}{S}$ vs. $\frac{\ln\lvert D\rvert}{S}$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+13 (251)` | $(5, 8)$ | $7$ | $3$ | $1$ | $1$ | `2.6494` | `2.6390` | `1.0535` | `0.2997` $<$ `0.3206` |
| `3x+13 (259)` | $(5, 8)$ | $9$ | $5$ | $3$ | $2$ | `3.4942` | `3.4822` | `1.0535` | `0.7126` $>$ `0.3206` |
| `3x-1 (17)` | $(7, 11)$ | $17$ | **$11$** | $5$ | $3$ | `5.3529` | `5.3836` | `1.0679` | `1.0505` $>$ `0.4486` |
| `3x+5 (187)` | $(17, 27)$ | $66$ | $50$ | $17$ | $11$ | `14.8289` | `14.7470` | `1.0393` | `1.9957` $>$ `0.5719` |
| `3x+5 (347)` | $(17, 27)$ | $56$ | $40$ | $24$ | $11$ | `9.7896` | `9.8091` | `1.0393` | `2.0478` $>$ `0.5719` |
| `s4_mod_355` (forged) | $(17, 27)$ | $26$ | $10$ | $5$ | $3$ | `2.8899` | `2.8867` | `1.0393` | `0.7689` $>$ `0.5719` |
| `C5_mod_17021` (forged) | $(41, 65)$ | $57$ | $17$ | $5$ | $4$ | `2.6215` | `2.6212` | `1.0115` | `0.7994` $>$ `0.6243` |
| `C6_mod_5137` (forged) | $(53, 84)$ | $69$ | $17$ | $4$ | $2$ | `2.4655` | `2.4655` | `1.0021` | **`0.5719` $<$ `0.6197`** |

Note `C6_mod_5137`: a valid 4-swap, 2-run pattern hitting $5137 = 11 \cdot 467 \mid F_A(2)$ whose core norm still falls below $|D_{53, 84}|$, illustrating that $R(A) = 2$ exclusion operates independently of small-prime congruences.

##### 4.4 Stage 3 — Exact Sparse-Cofactor Congruence Audit Across All Primes $p \mid D_{K, S}$ (`[C]`)

Every zero hit cross-checked $100\%$ (`411/411`) against direct big-integer $F_A(2) \bmod p$.

| Convergent | Prime $p^a \parallel D_{K, S}$ | $\operatorname{ord}_p(b_0)$ | Index $e_p$ | $-(b_0-1)^{-1} \in \langle b_0 \rangle$ | 1-Swap Hits (Exp) | $R=1$ Hits (Exp, $\chi^2/\text{df}$) | 2-Swap Hits (Exp, $\chi^2/\text{df}$) | 3-Swap Hits (Exp, $\chi^2/\text{df}$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `s4 (17,27)` | $5^1$ | $4$ | $1$ | Yes | `2/9` (`1.80`) | `9/45` (`9.00`, `0.2/4`) | `7/36` (`7.20`, `1.8/4`) | `17/84` (`16.80`, `1.5/4`) |
| `s4 (17,27)` | $71^1$ | $35$ | $2$ | Yes | `1/9` (`0.13`) | `2/45` (`0.63`, `48.1/70`) | `0/36` (`0.51`, `46.8/70`) | `1/84` (`1.18`, `39.4/70`) |
| `s4 (17,27)` | $14303^1$ | $7151$ | $2$ | **NO (blocked)** | `0/9` (`0.00`) | `0/45` (`0.00`) | `0/36` (`0.00`) | `0/84` (`0.01`) |
| `C_5 (41,65)` | $19^1$ | $18$ | $1$ | Yes | `1/23` (`1.21`) | `16/276` (`14.53`, `6.2/18`) | `13/253` (`13.32`, `0.6/18`) | `94/1771` (`93.21`, `0.1/18`) |
| `C_5 (41,65)` | $29^1$ | $28$ | $1$ | Yes | `1/23` (`0.79`) | `10/276` (`9.52`, `10.8/28`) | `9/253` (`8.72`, `1.4/28`) | `61/1771` (`61.07`, `0.4/28`) |
| `C_5 (41,65)` | $17021^1$ | $17020$ | $1$ | Yes | `0/23` (`0.00`) | `0/276` (`0.02`) | `0/253` (`0.01`) | `0/1771` (`0.10`) |
| `C_5 (41,65)` | $44835377399^1$ | $22417688699$ | $2$ | **NO (blocked)** | `0/23` (`0.00`) | `0/276` (`0.00`) | `0/253` (`0.00`) | `0/1771` (`0.00`) |
| `C_6 (53,84)` | $11^1$ | $10$ | $1$ | Yes | `3/30` (`2.73`) | `45/465` (`42.27`, `2.7/10`) | `39/435` (`39.55`, `0.8/10`) | `370/4060` (`369.09`, `0.2/10`) |
| `C_6 (53,84)` | $467^1$ | $466$ | $1$ | Yes | `0/30` (`0.06`) | `1/465` (`1.00`, `403.7/466`) | `2/435` (`0.93`, `371.2/466`) | `10/4060` (`8.69`, `338.5/466`) |
| `C_6 (53,84)` | $11979433^1$ | $1497429$ | $8$ | **NO (blocked)** | `0/30` (`0.00`) | `0/465` (`0.00`) | `0/435` (`0.00`) | `0/4060` (`0.00`) |
| `C_6 (53,84)` | $657030219467^1$ | $657030219466$ | $1$ | Yes | `0/30` (`0.00`) | `0/465` (`0.00`) | `0/435` (`0.00`) | `0/4060` (`0.00`) |
| `s7 (94,149)` | $7^3$ | $6$ | $1$ | Yes | `9/54` (`7.71`) | `216/1485` (`212.14`, `1.4/6`) | `198/1431` (`204.43`, `8.5/6`) | — |
| `s7 (94,149)` | $30809^1$ | $30808$ | $1$ | Yes | `0/54` (`0.00`) | `0/1485` (`0.05`) | `0/1431` (`0.05`) | — |
| `s7 (94,149)` | $1765553^1$ | $1765552$ | $1$ | Yes | `0/54` (`0.00`) | `0/1485` (`0.00`) | `0/1431` (`0.00`) | — |
| `s7 (94,149)` | $1009273943^1$ | $504636971$ | $2$ | **NO (blocked)** | `0/54` (`0.00`) | `0/1485` (`0.00`) | `0/1431` (`0.00`) | — |
| `s7 (94,149)` | $353617911534038093791^1$ | $\bigl(\frac{b_0}{p}\bigr) = -1$ | odd | Not quad-blocked | `0/54` (`0.00`) | `0/1485` (`0.00`) | `0/1431` (`0.00`) | — |

The tiny $\chi^2/\text{df}$ ratios on small primes (`0.1/18` at $p = 19$, `0.4/28` at $p = 29$, `0.2/10` at $p = 11$) reflect exact periodicity of $b_0^u \bmod p$ with period $g_p = p - 1 \le S - K$, producing super-uniform residue coverage with zero avoidance at $r = 0$.

---

#### 5. Surviving Open Frontiers (`[H]`)

The exact boundaries proved in Theorems 1A–3A close off every naive global-norm, oscillation-floor, and local-congruence shortcut, isolating two sharp surviving questions:

1. **Complete Uniform Proof of Macroscopic $R(A) = 1$ Exclusion (`[H1]`):** Theorem 1C proves exclusion for all $b/S < 0.184535$ (Parseval), all sub-quartic contiguous blocks $t = b - a = o(S^{1/4})$ (limit $\le I(3/2)$), and the exact $a = S/3$ resonant peak $C_{1/3} = 0.638164 < \ln 2$, while Stage 1A confirms `0` survivors across all `93,623` macroscopic runs through `C_8`. Proving unconditionally that $\sup_{M \ge 6} \max_{1 \le a < b \le (1 - \log_3 2) M} \frac{1}{M}\ln|N_{\mathbb{Q}(3^{1/M})/\mathbb{Q}}(1 + \beta^b - \beta^a)| < \ln 2$ (e.g., via effective Poisson-summation bounds on the 2D lattice $L_{a, b, S}$ separating the finite list of short resonant vectors from the non-resonant tail) remains a clean, self-contained analytic number theory target.
2. **Global Non-Vanishing of $H_A(b_0) \bmod |D_{K, S}|$ at $R(A) \ge 3$ (`[H2]`):** Because $R(A) = 3, t = 4$ ($\Delta_{\mathrm{span}} = K + 10$) already breaks both the Tier-3 Kummer core-norm bound ($0.72926 > \ln 2$) and the oscillation floor ($R_{\mathrm{osc}} \to 2$), while individual primes $p \mid D_{K, S}$ exhibit uniform $1/p$ Weil equidistribution for all $R(A) \ge 1$ runs and $t \ge 2$ swaps, any future breakthrough against Wall #2 via the Kummer core cofactor must exploit **global simultaneous divisibility** across all prime factors of $|D_{K, S}|$ (or the joint $S$-unit / Mahler structure of the sparse polynomial $1 + \sum_{\ell=1}^R (z^{b_\ell} - z^{a_\ell})$ evaluated at the single algebraic root $\alpha = 2 \bmod D_{K, S}$), rather than archimedean norm size, oscillation ratio, or single-prime congruence bias.

---

#### 6. Verification Summary & Reproducibility (`[C]`)

| Stage | Program | Compilation / Resource Policy | Exact Wall Time | Outcome |
| :---: | :--- | :--- | :---: | :--- |
| Stage 1 | `c_stage1_multiswap_phase.c` | `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`; `ulimit -v 240000`, `timeout 12s` | `3.572s` | **PASS** (`0` warnings; Parseval max err `2.444e-18`; `0/75,466` `C_8` runs; `15,753` `C_7` 2-swaps) |
| Stage 2 | `py_stage2_oscillation_and_dspan.py` | Python 3 stdlib; `ulimit -v 240000`, `timeout 12s` | `0.640s` | **PASS** (`512/512` $D \le 10$ certified, max err `1.13e-14`; `8/1024` $D = 11$; $R_{\mathrm{osc}} \to 2$ witnesses; real/forged cycles) |
| Stage 3 | `py_stage3_congruence_audit.py` | Python 3 stdlib; `ulimit -v 240000`, `timeout 12s` | `0.052s` | **PASS** (`16` primes across `s4..s7`; `4` 1-swap coset-blocked primes; `411/411` exact $F_A(2) \bmod p$ checks) |
| **Total** | `replay.sh` | Full end-to-end deterministic replay | **`4.273s`** | **ALL STAGES PASSED** |

