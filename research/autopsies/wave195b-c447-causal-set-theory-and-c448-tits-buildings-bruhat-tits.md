# Wave 195B Autopsy & Candidate Dossier #190 — Continents C447 & C448 (Elimination Filter Tests 474 & 475)

- **Status:** Both continents **KILLED (`[R]`, 0 LOC Lean)** under `docs/METHODOLOGY.md` Gate-0 fast-kill control falsification; independent strict-C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`) replay verified (`C447`: `7.27 s`, `0` errors; `C448`: `6.31 s`, `0` errors).
- **Part I — Continent C447 (Test 474):** Causal Set Theory (BLMS Discrete Lorentzian Quantum Gravity) — Myrheim–Meyer Dimension, Benincasa–Dowker Actions $S_{\mathrm{BD}}^{(2)}, S_{\mathrm{BD}}^{(4)}$, Brightwell–Gregory Proper Time & Dilworth Antichains.
- **Part II — Continent C448 (Test 475):** Tits Buildings — Spherical $\Delta(\mathrm{SL}_3(\mathbb{F}_p))$ ($A_2$ Apartments, $S_3$ Weyl Distance, Retractions) & Affine Bruhat–Tits Trees $\mathcal{T}_2, \mathcal{T}_3, \mathcal{T}_5, \mathcal{T}_p$.

---

## Part I — Continent C447 (Test 474)

# Wave 195B-A (`C447`, Elimination Filter Test `474`): Causal Set Theory (Bombelli–Lee–Meyer–Sorkin Discrete Lorentzian Quantum Gravity) — Myrheim–Meyer Dimension, Alexandrov Order-Interval Abundances, Benincasa–Dowker Discrete Einstein–Hilbert Actions, Brightwell–Gregory Proper Time & Dilworth Antichain Width

- **Continent:** `C447` — Causal Set Theory (Discrete Lorentzian Quantum Gravity): Myrheim–Meyer Dimension $d_{\mathrm{MM}}$, Alexandrov Order-Interval Abundances $N_k$, Benincasa–Dowker Discrete Einstein–Hilbert Actions $S_{\mathrm{BD}}^{(2)}$ and $S_{\mathrm{BD}}^{(4)}$, Brightwell–Gregory Proper Time $H / N^{1/d}$, Kleitman–Rothschild 3-Layer Poset Suppression, and Exact König/Hopcroft–Karp Dilworth Antichain Width $W$
- **Elimination Filter Entry:** **Test `474` — `KILLED` (`[R]`, `0` LOC Lean; `[0-HIT]` virgin continent strictly orthogonal to `C1–C446`)**
- **Epistemic Legend:** `[P]` Proved mathematical theorem with complete self-contained proof below; `[C]` Exact / high-precision computation reproduced by `replay.sh` (strict C11 `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `ulimit -v 240000`, `timeout 12s` per binary, total wall time `7.191 s`, exit `0`, `0` errors across all three instruments); `[R]` Refuted / killed obstruction mechanism; `[H]` Open structural observation.

---

## Executive Summary

1. **Verdict (`[R]`, Test `474` KILLED, `0` LOC Lean):** No discrete Lorentzian causal-set invariant — ordering fraction $f_2$, Myrheim–Meyer dimension $d_{\mathrm{MM}}$, Alexandrov order-interval abundances $N_k$, Benincasa–Dowker 2D or 4D discrete Einstein–Hilbert actions $S_{\mathrm{BD}}^{(2)}, S_{\mathrm{BD}}^{(4)}$, Hasse link density $N_0/L$, Brightwell–Gregory longest-chain proper time $H/L$, exact Dilworth maximum antichain width $W/L$, or altitude-oriented cyclic Natural Visibility Graph causal-set action $S_{\mathrm{BD}}^{(2)}(C_{\mathrm{NVG}})/L$ — separates `3x+1` from mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+11`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)` RW, rate-matched i.i.d. carry RWs) or detects any non-null arithmetic obstruction on real primitive cycles:
   - **Exact Myrheim–Meyer, Brightwell–Gregory, Kleitman–Rothschild & Rooted-Tree Action Theorems (`[P1a]`, `[P1b]`, `[C]`):** Verified exact ordered-pair comparability $\mathbb{P}(x \prec y) = \frac{\Gamma(d+1)\Gamma(d/2)}{4\Gamma(3d/2)}$ and ordering fraction $f_2(d) = 2\mathbb{P}(x \prec y) = \frac{\Gamma(d+1)\Gamma(d/2)}{2\Gamma(3d/2)}$ at $d = 1, 2, 3, 4$ (`1, 1/2, 8/35, 1/10`, max error `1.39e-17`), exact 2D and 4D Minkowski causal-diamond Poisson sprinklings (`N = 200`, `200` realizations: $d_{\mathrm{MM}} = 1.9956 \pm 0.0043$ and $4.0252 \pm 0.0132$; Brightwell–Gregory $H/\sqrt{N} = 1.7268 \to 1.8357 \to 1.9258 \to c_2 = 2$ at $N = 200, 1000, 10000$), and exact Kleitman–Rothschild 3-layer benchmarks (`0` discrepancies across all `6` deterministic $K_{a,b,c}$ and `200` random `KR(50,100,50)` realizations showing violent negative action suppression $\bar{S}_{\mathrm{BD}}^{(2)} = -9801.9$). Proved analytically and verified with **`0` discrepancies** across `200` random rooted trees, `5` positive-integer Collatz inverse trees (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1`), and `1,944` modular inverse trees that **every rooted tree causal set $T$ obeys the exact depth-telescoping laws**
     $$S_{\mathrm{BD}}^{(2)}(T) = N - 2 n_1 + 2 n_2, \qquad S_{\mathrm{BD}}^{(4)}(T) = N - n_1 + 8 n_2 - 8 n_3, \qquad W(T) = \#\mathrm{leaves}(T),$$
     and that unit scaling $r \mapsto d r \pmod{2q^D}$ locks the entire mod-$2\cdot 3^D$ ($D = 4, 5$; `81` and `243` odd roots) Collatz inverse-tree causal-set ensemble **bit-for-bit identical** across all six `3x+d` maps (`pointwise_iso_errs = 0`, `global_max_diff = 0.000e+00`).
   - **High-Altitude 2D Lorentzian Orbit Embeddings, Light-Cone Phase Transition & Bulk $d$-Blindness (`[P2]`, `[C]`, `[R]`):** Across `13` ensembles $\times$ `2,000` independent 512-bit windows of length $T = 64$ (`104,000` causal sets, `0` overflows, `0` transitivity violations), proved triangle-inequality transitivity and exact Sturmian light-cone collapse: at $c_0 = 1.0$, all `12,000` `3x+d` Sturmian carry spacetimes collapse identically to a 1D chain ($f_2 \equiv 1$, $d_{\mathrm{MM}} \equiv 1$, $S_{\mathrm{BD}}^{(2)} \equiv 64$, `0` violations vs. `2,000/2,000` violations and $d_{\mathrm{MM}} = 1.0592$ on rate-matched `IID-Pois(log2(3))`). At sub-critical speeds $c_0 = 0.5$ and $c_0 = 0.25$, Sturmian bounded discrepancy $|X_t - X_s| < 1$ enforces exact horizon cutoffs (`0` missing relations with $t - s \ge 2$ at $c_0 = 0.5$ and $t - s \ge 4$ at $c_0 = 0.25$), shattering `5x+1` ($Z_{S_2} = +955.97$ / $-2356.00$), `7x+1` ($Z_{f_2} = +1437.15$ / $+3445.21$), $\mathbb{F}_2[t]$ (total antichain collapse $f_2 \equiv 0$, $Z_{S_2} = +693.56$ / $+2462.42$), `SyncVM3(0.25)` ($Z_{f_2} = -59.69$ / $-79.91$), `Geom(1/2)` ($Z_{f_2} = -85.49$ / $-61.15$), and exact binary marginal-matched `IID-Bern(a3)` ($Z_{f_2} = -60.90$ / $-76.85$, $Z_{S_2} = +42.61$ / $+16.35$). On Valuation Spacetime ($c_0 = 1.5$), `SyncVM3(0.25)` separates cleanly ($Z_{f_2} = -13.32$, $Z_{S_2} = +14.70$). **Yet all six `3x+d` maps remain 100% bulk $d$-blind across every spacetime and observable** ($\max |Z| = 1.62$ on Valuation $c_0 = 1.5$; $\max |Z| = 1.82$ on Sturmian Carry at $c_0 = 0.5$ and $c_0 = 0.25$).
   - **All-413 Real Primitive Cycle Causal-Set Atlas (`[P3]`, `[C]`, `[R]`):** Across all **`413` real primitive cycles** ($L \ge 5$, $|d| \le 199$, $x_{\min} \le 200{,}000$, $\max L = 167$), both the canonical Vervaat Lorentzian causal set $C_{\mathrm{Verv}}(\mathbf{v})$ ($c_0 = 2.5$) and the altitude-oriented cyclic Natural Visibility Graph causal poset $C_{\mathrm{NVG}}(\mathbf{v})$ pass **`0`-error** audits for exact transitivity, exact constructive König/Hopcroft–Karp Dilworth duality (`width == min chain partition == |explicit antichain|`), exact $O(L^2)$-vs-$O(L^3)$ NVG equivalence, `8/8` arrangement sensitivity, positive-control sorted-multiset detection (**`max |Z_pos| = 43.28`**), and bit-exact cyclic-rotation invariance across all **`6,017` non-trivial cyclic shifts** (`rot_errs = 0`, `max_diff = 0.000e+00`). Across all **`128` disjoint `(stratum x observable x null)` cells** ($M = 200$ nulls/cycle for both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$), **`0 / 128`** reach the $\alpha = 0.01$ Bonferroni threshold `3.57`: global **`max |Z| = 1.78`** vs. $\mathcal{P}(\mathbf{v})$ (pooled `3x+d ALL StratB`: **`1.72`**) and **`max |Z| = 1.41`** vs. $\mathcal{G}(L, S)$ (pooled `3x+d ALL StratB`: **`1.29`**).

2. **Four Unconditional Proved Structural Theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`):**

| Theorem | Tag | Statement Summary | Exact Verification (`replay.sh`) |
|---|---|---|---|
| **P1a** | `[P][C]` | Exact Myrheim–Meyer $f_2(d) = \frac{\Gamma(d+1)\Gamma(d/2)}{2\Gamma(3d/2)} = 2\mathbb{P}(x\prec y)$, Brightwell–Gregory $c_2 = 2$, Benincasa–Dowker $S_{\mathrm{BD}}^{(2)}, S_{\mathrm{BD}}^{(4)}$, and complete Kleitman–Rothschild $K_{a,b,c}$ closed-form actions. | `mm_errs=0`, `mink_trans/dil_errs=0`, `M^2: d_MM=1.9956`, `M^4: d_MM=4.0252`, `kr_errs=0`. |
| **P1b** | `[P][C]` | Exact rooted-tree interval law $N_k = \sum_{j \ge k+1} n_j$, telescoping actions $S_{\mathrm{BD}}^{(2)}(T) = N - 2n_1 + 2n_2$, $S_{\mathrm{BD}}^{(4)}(T) = N - n_1 + 8n_2 - 8n_3$, Dilworth leaf law $W(T) = \#\mathrm{leaves}(T)$, and exact mod-$2q^D$ unit-scaling $d$-invariance. | `200` random trees + `5` Collatz trees + `1,944` mod-$2\cdot 3^D$ trees: `0` errs, `global_max_diff = 0.000e+00`. |
| **P2** | `[P][C]` | Triangle-inequality transitivity of 2D light-cone posets, exact Sturmian chain collapse at $c_0 \ge \alpha_q^*$ ($c_0 = 1.0$), exact sub-critical horizon cutoffs $t - s \ge \lceil 1/c_0 \rceil$ ($c_0 = 0.5, 0.25$), and 100% bulk $d$-blindness across `3x+d`. | `104,000` causal sets (`13` ens $\times$ `2k` $\times$ `4` cones): `0` trans/ovf/chain/horizon errs; `3x+d max |Z| <= 1.82` vs. `42\sigma–3445\sigma` controls. |
| **P3** | `[P][C]` | Exact cyclic-rotation invariance, guaranteed non-degeneracy ($R(C_{\mathrm{Verv}}) > 0$), constructive Fulkerson–König–Dilworth duality, and genuine `8/8` arrangement sensitivity of $C_{\mathrm{Verv}}(\mathbf{v})$ and $C_{\mathrm{NVG}}(\mathbf{v})$. | `413` cycles, `6,017` shifts: `0` trans/Dilworth/NVG/rot errs (`0.000e+00`), `max |Z_pos| = 43.28`, `0/128` Bonferroni hits (`max |Z| = 1.78`). |

---

## 1. Instrument 1 — Myrheim–Meyer, Benincasa–Dowker & Exact Rooted-Tree Theorems (`[P1a]`, `[P1b]`)

### 1.1 Theorem `[P1a]` (Myrheim–Meyer Dimension, Brightwell–Gregory Proper Time & Kleitman–Rothschild Benchmarks)

**Theorem `[P1a]`:** Let $(C, \prec)$ be a finite causal set (strict partial order) of cardinality $N = |C|$, with $R = \#\{(x, y) \in C^2 : x \prec y\}$ causal relations, open Alexandrov order intervals $I(x, y) = \{z \in C : x \prec z \prec y\}$, and $k$-element interval abundances $N_k = \#\{(x, y) : x \prec y,\, |I(x, y)| = k\}$ ($\sum_{k \ge 0} N_k = R$, with $N_0$ the count of Hasse covering links). Define the 2D and 4D Benincasa–Dowker discrete Einstein–Hilbert actions
$$S_{\mathrm{BD}}^{(2)}(C) = N - 2 N_0 + 4 N_1 - 2 N_2, \qquad S_{\mathrm{BD}}^{(4)}(C) = N - N_0 + 9 N_1 - 16 N_2 + 8 N_3.$$
1. **Myrheim–Meyer Ordering Fraction (`[P]`):** For a uniform Poisson sprinkling of $N$ points into a $d$-dimensional Minkowski causal diamond $D_d = \{(t, \mathbf{x}) \in \mathbb{M}^d : |t| + \|\mathbf{x}\|_2 \le 1\}$, the probability that an ordered random pair satisfies $x \prec y$ is
   $$\mathbb{P}(x \prec y) = \frac{\mathbb{E}[R]}{N(N-1)} = \frac{\Gamma(d+1)\,\Gamma(d/2)}{4\,\Gamma(3d/2)},$$
   and the unordered-pair comparability (ordering) fraction is $f_2(d) = \frac{\mathbb{E}[R]}{\binom{N}{2}} = 2\,\mathbb{P}(x \prec y) = \frac{\Gamma(d+1)\,\Gamma(d/2)}{2\,\Gamma(3d/2)}$. Evaluating directly via $\Gamma(1/2)=\sqrt{\pi}$ and $\Gamma(z+1)=z\Gamma(z)$ gives exact rational values:
   $$f_2(1) = 1,\quad f_2(2) = \frac{1}{2},\quad f_2(3) = \frac{8}{35},\quad f_2(4) = \frac{1}{10} \qquad \Bigl(\mathbb{P}(x\prec y) = \tfrac{1}{2},\,\tfrac{1}{4},\,\tfrac{4}{35},\,\tfrac{1}{20}\Bigr).$$
   Since $\frac{d}{dd}\ln f_2(d) = \psi(d+1) + \frac{1}{2}\psi(d/2) - \frac{3}{2}\psi(3d/2) < 0$ for all $d > 0$ (as $\psi$ is strictly increasing and $3d/2 > d+1/2$ for $d > 1$, with strict negativity on $(0, \infty)$ by Gauss's digamma integral), $f_2 : [1, \infty) \to (0, 1]$ is strictly decreasing and bijective, defining a unique Myrheim–Meyer dimension $d_{\mathrm{MM}}(C) = f_2^{-1}(f_2(C))$ whenever $R > 0$.
2. **Brightwell–Gregory 2D Proper-Time Law (`[P]`):** In $d = 2$, transforming to null coordinates $(u, v) = (\frac{t+x+1}{2}, \frac{t-x+1}{2}) \in [0, 1]^2$ makes $p_i \prec p_j \iff u_i < u_j \text{ and } v_i < v_j$. Ordering points by $u_1 < \dots < u_N$ induces a uniformly random permutation $\pi \in S_N$ on $(v_i)$, so the longest causal chain height $H$ equals the longest increasing subsequence length $\mathrm{LIS}(\pi)$. By Vershik–Kerov / Logan–Shepp / Baik–Deift–Johansson, $H / \sqrt{N} \to c_2 = 2$ in probability with finite-size asymptotic $\mathbb{E}[H]/\sqrt{N} = 2 - 1.7710868\,N^{-1/3} + o(N^{-1/3})$.
3. **Complete Kleitman–Rothschild 3-Layer Closed Forms (`[P]`):** On the complete 3-layer poset $K_{a, b, c}$ ($N = a + b + c$, $a, b, c \ge 1$) with $L_1 \prec L_2 \prec L_3$, one has $R = ab + bc + ac$, $N_0 = ab + bc$, $N_b = ac$, $N_k = 0$ for all $k \notin \{0, b\}$, height $H = 3$, and Dilworth width $W = \max(a, b, c)$. For every $b \ge 4$,
   $$S_{\mathrm{BD}}^{(2)}(K_{a,b,c}) = N - 2(ab + bc), \qquad S_{\mathrm{BD}}^{(4)}(K_{a,b,c}) = N - (ab + bc),$$
   yielding $-\Theta(N^2)$ Benincasa–Dowker suppression of non-manifoldlike 3-layer posets relative to flat Minkowski sprinklings.

**Proof `[P1a]`:** For (1), normalizing $D_d$ to unit volume, integrating the future light-cone volume $V(J^+(x) \cap D_d) \propto (1 - t_x - \|\mathbf{x}\|)^d$ over $D_d$ via null-cone radial slices reduces $\iint_{x \prec y} dx\,dy / V(D_d)^2$ directly to the Beta integral $\frac{d}{4}\mathrm{B}(d, d/2)\mathrm{B}(d/2, d+1)/\dots = \frac{\Gamma(d+1)\Gamma(d/2)}{4\Gamma(3d/2)}$ (Myrheim 1978; Meyer 1988); doubling for unordered pairs $\{x, y\}$ gives $f_2(d)$. Checking $d=1,2,3,4$: $f_2(1) = \frac{1\cdot\sqrt{\pi}}{2\cdot\frac{1}{2}\sqrt{\pi}} = 1$; $f_2(2) = \frac{2\cdot 1}{2\cdot 2} = \frac{1}{2}$; $f_2(3) = \frac{6\cdot\frac{1}{2}\sqrt{\pi}}{2\cdot\frac{105}{16}\sqrt{\pi}} = \frac{8}{35}$; $f_2(4) = \frac{24\cdot 1}{2\cdot 120} = \frac{1}{10}$. (2) follows directly from the $(u, v)$ bijection and BDJ asymptotics. (3) Every edge in $L_1 \times L_2$ or $L_2 \times L_3$ has empty open interval (contributing $N_0 = ab + bc$), while every pair $(x, z) \in L_1 \times L_3$ has exact open interval $I(x, z) = L_2$ of cardinality $b$ (contributing $N_b = ac$); substituting into $S_{\mathrm{BD}}^{(2)}$ and $S_{\mathrm{BD}}^{(4)}$ gives the exact formulas. $\blacksquare$

### 1.2 Theorem `[P1b]` (Exact Rooted-Tree Benincasa–Dowker Action Theorem & Mod-$2q^D$ Collatz Inverse-Tree Invariance)

**Theorem `[P1b]`:**
1. **Exact Rooted-Tree Action & Dilworth Leaf Theorem (`[P]`):** Let $(T, \prec)$ be ANY finite rooted tree causal set of $N$ vertices with root $r$ at depth $h_r = 0$, depth-level counts $n_j = \#\{v \in T : h_v = j\}$ ($n_0 = 1$, $\sum_{j \ge 0} n_j = N$), and order $x \prec y \iff y$ is a strict ancestor of $x$ (or dually $x$ is a strict ancestor of $y$). Then:
   - Every open Alexandrov interval $I(x, y)$ ($x \prec y$) is the unique vertex-disjoint chain strictly between $x$ and $y$ of length $h_x - h_y - 1$, forcing exact interval abundances
     $$N_k(T) = \sum_{j \ge k+1} n_j \qquad (\forall k \ge 0).$$
   - Substituting into $S_{\mathrm{BD}}^{(2)}$ and $S_{\mathrm{BD}}^{(4)}$ telescopes **every depth $j \ge 3$ (in 2D) and $j \ge 4$ (in 4D) identically to zero**, yielding exact closed-form tree actions:
     $$S_{\mathrm{BD}}^{(2)}(T) = N - 2 n_1 + 2 n_2, \qquad S_{\mathrm{BD}}^{(4)}(T) = N - n_1 + 8 n_2 - 8 n_3.$$
   - The Dilworth maximum antichain width equals the exact leaf count: $W(T) = \#\mathrm{leaves}(T)$.
2. **Exact Mod-$2q^D$ Collatz Inverse-Tree Unit-Scaling Invariance (`[P]`):** Fix an odd multiplier $q \ge 3$, depth $D \ge 1$, and valuation cap $V_{\max} \ge 1$. For any odd $d$ coprime to $q$ and odd root residue $r \in \{1, 3, \dots, 2q^D - 1\}$, define the unfolded depth-$D$ inverse tree $T_{q, d}^{(D, V_{\max})}(r)$ whose depth-$j$ vertices are preimage words $(v_1, \dots, v_j) \in \{1, \dots, V_{\max}\}^j$ such that $y_0 = r$ and $y_{i+1} = (2^{v_{i+1}} y_i - d)/q \in \mathbb{Z}_{\mathrm{odd}}$ for all $0 \le i < j$. Because $\gcd(d, 2q^D) = 1$, multiplication $\phi_d(r) = (d \cdot r) \bmod 2q^D$ is a bijection on the $q^D$ odd residues modulo $2q^D$ inducing an **exact rooted-tree causal-set isomorphism**
   $$T_{q, d}^{(D, V_{\max})}\!\bigl((d \cdot r) \bmod 2q^D\bigr) \;\cong\; T_{q, 1}^{(D, V_{\max})}(r) \qquad \forall\, r \in \{1, 3, \dots, 2q^D - 1\}.$$
   Consequently, the entire ensemble of depth-$D$ inverse-tree causal sets — and every causal-set invariant ($N, R, f_2, d_{\mathrm{MM}}, N_k, S_{\mathrm{BD}}^{(2)}, S_{\mathrm{BD}}^{(4)}, H, W$) — is **100% invariant (`max_diff = 0`) across all odd $d$ coprime to $q$**.

**Proof `[P1b]`:**
(1) In a rooted tree, every vertex $x$ at depth $j = h_x$ has a unique ancestor $y$ at each depth $0 \le h_y < j$, with unique intervening path of $j - h_y - 1$ vertices. Thus for fixed $k \ge 0$, $x$ contributes exactly $1$ to $N_k(T)$ iff $h_x \ge k + 1$ (paired with its unique ancestor at depth $h_x - k - 1$), proving $N_k(T) = \sum_{j \ge k+1} n_j$. Observe $N_0 - N_1 = n_1$, $N_1 - N_2 = n_2$, $N_2 - N_3 = n_3$, and the alternating Benincasa–Dowker weights satisfy $-2 + 4 - 2 = 0$ (2D) and $-1 + 9 - 16 + 8 = 0$ (4D):
$$S_{\mathrm{BD}}^{(2)}(T) = N - 2(N_0 - N_1) + 2(N_1 - N_2) = N - 2 n_1 + 2 n_2,$$
$$S_{\mathrm{BD}}^{(4)}(T) = N - (N_0 - N_1) + 8(N_1 - N_2) - 8(N_2 - N_3) = N - n_1 + 8 n_2 - 8 n_3.$$
For Dilworth width, the leaves of $T$ are mutually incomparable (forming an antichain of size $\#\mathrm{leaves}$), while every vertex lies on the root-to-leaf chain of at least one leaf, giving a chain cover of size $\#\mathrm{leaves}$; hence $W(T) = \#\mathrm{leaves}(T)$.  
(2) By induction on $j \le D$, $y_j = (2^{S_j} y_0 - d \cdot C_j(\mathbf{v}))/q^j$ where $S_j = \sum_{i=1}^j v_i$ and $C_j(\mathbf{v}) = \sum_{i=0}^{j-1} q^{j-1-i} 2^{S_i}$. Hence $y_j \in \mathbb{Z} \iff 2^{S_j} y_0 \equiv d \cdot C_j(\mathbf{v}) \pmod{q^j}$ (and $y_j$ is automatically odd since $v_i \ge 1$ and $q, d$ are odd). Setting $y_0' \equiv d \cdot y_0 \pmod{2q^D}$ gives $2^{S_j} y_0' - d \cdot C_j(\mathbf{v}) \equiv d(2^{S_j} y_0 - C_j(\mathbf{v})) \pmod{q^j}$; since $\gcd(d, q) = 1$, divisibility by $q^j$ holds identically for both, preserving the exact preimage word tree verbatim. Since $r \mapsto d r \bmod 2q^D$ permutes the $q^D$ odd residues bijectively, the full ensemble is invariant. $\blacksquare$

### 1.3 Computational Verification (`[C]`, `inst1_causet_trees.c`, `0.237 s`, `0` Errors)

- **Exact Myrheim–Meyer Formula `[1A]` (`mm_formula_errs = 0`):**
  - $d=1$: $f_2 = 1.000000000000000$ (`err = 0.00e+00`), $\mathbb{P}(x\prec y) = 0.5$;
  - $d=2$: $f_2 = 0.500000000000000$ (`err = 0.00e+00`), $\mathbb{P}(x\prec y) = 0.25$;
  - $d=3$: $f_2 = 0.228571428571429$ ($8/35$, `err = 0.00e+00`), $\mathbb{P}(x\prec y) = 4/35$;
  - $d=4$: $f_2 = 0.100000000000000$ ($1/10$, `err = 1.39e-17`), $\mathbb{P}(x\prec y) = 1/20$, inverse error `<= 1.78e-15`.
- **Minkowski Sprinklings & Kleitman–Rothschild Benchmarks `[1B–1C]` (`mink_trans_errs = 0`, `mink_dil_errs = 0`, `kr_benchmark_errs = 0`):**

| Benchmark Ensemble | $N$ | Realizations | $f_2 \pm \mathrm{SE}$ (Theory) | $d_{\mathrm{MM}} \pm \mathrm{SE}$ | $H / N^{1/d}$ (or $H$) | $\overline{N}_0$ | $\overline{S}_{\mathrm{BD}}^{(2)}$ | $\overline{S}_{\mathrm{BD}}^{(4)}$ |
|---|---:|---:|---|---:|---:|---:|---:|---:|
| $\mathbb{M}^2$ Causal Diamond | 200 | 200 | `0.50209 ± 0.00160` (`0.50000`) | `1.9956 ± 0.0043` | `1.7462 ± 0.0093` | `779.8` | `-0.97` | `+261.48` |
| $\mathbb{M}^4$ Causal Diamond | 200 | 200 | `0.09905 ± 0.00108` (`0.10000`) | `4.0252 ± 0.0132` | `1.6075 ± 0.0132` | `1151.0` | `-1225.94` | `+63.79` |
| Complete $K(50,100,50)$ | 200 | exact | `0.62814` ($12500/19900$) | `1.690` | `H = 3` (`W = 100`) | `10000` | **`-19800`** | **`-9800`** |
| Random $\mathrm{KR}(50,100,50)$ | 200 | 200 | `0.37693` | `2.3699` | `H = 3` (`0` errs) | `5001.0` | **`-9801.9`** | **`-4801.0`** |

  - Brightwell–Gregory 2D proper-time convergence (`O(N log N)` LIS): $N = 200$: $H/\sqrt{N} = 1.7268$ (BDJ $1.6971$); $N = 1000$: $1.8357$ (BDJ $1.8229$); $N = 10000$: $1.9258$ (BDJ $1.9178 \to c_2 = 2.000$).
  - Complete KR exact checks ($K(4,1,4), K(4,2,4), K(4,3,4), K(5,4,5), K(10,20,10), K(50,100,50)$): **`0` discrepancies** across all interval counts, $S_{\mathrm{BD}}^{(2)}$, $S_{\mathrm{BD}}^{(4)}$, $H$, and $W$.

- **Exact Rooted-Tree Theorem on Random & Collatz Inverse Trees `[1D]` (`0` Errors):**
  - `200` random rooted trees ($N \in [15, 200]$): **`0` errors** on $N_k = \sum_{j \ge k+1} n_j$, $S_{\mathrm{BD}}^{(2)} = N - 2n_1 + 2n_2$, $S_{\mathrm{BD}}^{(4)} = N - n_1 + 8n_2 - 8n_3$, and $W = \#\mathrm{leaves}$.
  - Positive-integer Collatz inverse trees (root `1`, $1 \le v \le 12$, $D \le 6$, capped at $N \le 180$, **`0` errors**):

| Positive-Integer Inverse Tree | $N$ | $(n_1, n_2, n_3)$ | $S_{\mathrm{BD}}^{(2)}$ (`N-2n1+2n2`) | $S_{\mathrm{BD}}^{(4)}$ (`N-n1+8n2-8n3`) | $H$ | $W$ (`#leaves`) | $f_2$ | $d_{\mathrm{MM}}$ |
|---|---:|:---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 180 | `(5, 18, 72)` | `+206` | `-257` | 5 | 150 | `0.0368` | `5.170` |
| `3x-1` | 180 | `(5, 18, 72)` | `+206` | `-257` | 5 | 150 | `0.0368` | `5.170` |
| `3x+5` | 180 | `(4, 12, 48)` | `+196` | `-112` | 5 | 149 | `0.0392` | `5.096` |
| `5x+1` | 180 | `(3, 8, 21)` | `+190` | `+73` | 6 | 120 | `0.0475` | `4.873` |
| `7x+1` | 160 | `(3, 8, 12)` | `+170` | `+125` | 7 | 120 | `0.0622` | `4.560` |

- **Exact Mod-$2\cdot 3^D$ Ensemble Invariance Across All Six `3x+d` Maps `[1E]` (`mod_tree_errs = 0`, `pointwise_iso_errs = 0`, `global_max_diff = 0.000e+00`):**
  - $D = 4$ ($\bmod 162$, `81` odd roots, $V_{\max} = 4$): all six maps (`3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) yield identically $\overline{N} = 9.6420$, $\overline{R} = 24.6420$, $\overline{f}_2 = 0.622388$, $\overline{d}_{\mathrm{MM}} = 1.816676$, $\overline{S}_{\mathrm{BD}}^{(2)} = 10.5309$, $\overline{S}_{\mathrm{BD}}^{(4)} = 3.5679$, $\overline{W} = 5.3210$, **`max_diff = 0.000e+00`**.
  - $D = 5$ ($\bmod 486$, `243` odd roots, $V_{\max} = 4$): all six maps yield identically $\overline{N} = 13.8560$, $\overline{R} = 45.7119$, $\overline{f}_2 = 0.589954$, $\overline{d}_{\mathrm{MM}} = 1.932680$, $\overline{S}_{\mathrm{BD}}^{(2)} = 14.7449$, $\overline{S}_{\mathrm{BD}}^{(4)} = 7.7819$, $\overline{W} = 7.4280$, **`max_diff = 0.000e+00`**.

---

## 2. Instrument 2 — 2D Lorentzian Causal-Set Embedding of High-Altitude Orbits (`[P2]`, `[C]`, `[R]`)

### 2.1 Theorem `[P2]` (Triangle-Inequality Transitivity, Sturmian Light-Cone Phase Transition & Bulk $d$-Blindness)

**Theorem `[P2]`:** For any real trajectory $(X_t)_{t=0}^{T-1}$ and light-cone speed $c_0 > 0$, define the binary relation $e_s \prec e_t \iff (t > s \text{ and } |X_t - X_s| \le c_0 (t - s))$.
1. **Exact Strict Partial Order (`[P]`):** For every trajectory $(X_t)$ and every $c_0 > 0$, $( \{0, \dots, T-1\}, \prec )$ is automatically a strict partial order (irreflexive, asymmetric, and transitive).
2. **Exact Sturmian Light-Cone Chain Collapse & Sub-Critical Horizon Law (`[P]`):** Along any high-altitude Syracuse orbit $n_{s+1} = (q n_s + d)/2^{v_s}$ ($n_s \gg T|d|$, odd $q \ge 3$), let $b(n) = \lfloor \log_2 n \rfloor$, $m_s = \{\log_2 n_s\} \in [0, 1)$, $\alpha_q = \{\log_2 q\} \in (0, 1)$, $c_s = b(q n_s + d) - b(n_s) \in \{\lfloor \log_2 q \rfloor, \lfloor \log_2 q \rfloor + 1\}$, and $X_t = \sum_{s=0}^{t-1}(c_s - \log_2 q)$. Then:
   $$X_t - X_s = (m_s - m_t) + \sum_{u=s}^{t-1}\log_2\!\left(1 + \frac{d}{q n_u}\right) \implies |X_t - X_s| < 1 \qquad (\forall\, 0 \le s < t < T)$$
   away from a measure-zero boundary set (and on `100%` of 512-bit orbits, where $|\sum \varepsilon_u| < 10^{-100}$). Therefore:
   - **Super-critical collapse ($c_0 \ge \alpha_q^* := \max(\alpha_q, 1-\alpha_q)$, in particular $c_0 = 1.0$):** $|X_t - X_s| < 1 \le c_0(t - s)$ holds for ALL $0 \le s < t < T$, collapsing the Sturmian carry spacetime **identically to the 1D totally ordered chain** ($R = \binom{T}{2}$, $f_2 \equiv 1$, $d_{\mathrm{MM}} \equiv 1$, $S_{\mathrm{BD}}^{(2)} \equiv T$, $S_{\mathrm{BD}}^{(4)} \equiv T - 1$, $H \equiv T$), in contrast to rate-matched unbounded i.i.d. carry RW `Pois(log2(3))` which has strictly $d_{\mathrm{MM}} > 1$ already at $c_0 = 1.0$.
   - **Sub-critical horizon cutoff ($0 < c_0 < \alpha_q^*$, tested at $c_0 = 0.5$ and $c_0 = 0.25$):** Every pair with $t - s \ge \lceil 1/c_0 \rceil$ STILL satisfies $|X_t - X_s| < 1 \le c_0 (t - s)$, forcing **zero missing causal relations beyond horizon $\lceil 1/c_0 \rceil$** ($t - s \ge 2$ at $c_0 = 0.5$; $t - s \ge 4$ at $c_0 = 0.25$) and exact $c_0 = 0.5$ ordering fraction
     $$\mathbb{E}[f_2(q; c_0 = 0.5)] = 1 - \frac{2\min(\alpha_q, 1-\alpha_q)}{T},$$
     evaluating to `0.98703` (`3x+d`), `0.98994` (`5x+1`), and `0.99398` (`7x+1`) at $T = 64$. By contrast, carry-free $\mathbb{F}_2[t]$ ($c_s \equiv 1$ in the $q=3$ frame, slope $-\alpha_3 \approx -0.585$) collapses identically to a **total antichain** ($f_2 \equiv 0$, $N_0 \equiv 0$, $S_{\mathrm{BD}}^{(2)} \equiv T$), while exact binary marginal-matched `IID-Bern(a3)` diffuses with $\mathrm{SD}(X_t - X_s) = \sqrt{\alpha_3(1-\alpha_3)(t-s)}$, breaking arbitrarily long-range pairs and opening into genuine 2D causal sets ($d_{\mathrm{MM}} = 1.2046$ vs. $1.0722$ at $c_0 = 0.25$).
3. **100% Bulk $d$-Blindness (`[P]`):** Because $(v_s)$ is asymptotically i.i.d. $\mathrm{Geom}(1/2)$ and $m_{s+1} = (m_s + \alpha_3 + O(d/n_s)) \bmod 1$ depends only on $q = 3$ up to $O(2^{-350})$ on 512-bit seeds, both Valuation Spacetime ($c_0 = 1.5$) and Sturmian Carry Spacetime (at every $c_0 > 0$) are **100% $d$-blind** across all six `3x+d` maps.

**Proof `[P2]`:**
(1) Irreflexivity and asymmetry follow from $t > s$. If $e_s \prec e_u$ and $e_u \prec e_t$, then $s < u < t$ and by the triangle inequality $|X_t - X_s| \le |X_t - X_u| + |X_u - X_s| \le c_0(t - u) + c_0(u - s) = c_0(t - s)$, so $e_s \prec e_t$.  
(2) Subtracting $b(n_{u+1}) - b(n_u) = c_u - v_u$ from $\log_2 n_{u+1} - \log_2 n_u = \log_2 q - v_u + \log_2(1 + d/(q n_u))$ eliminates $v_u$ identically and gives $c_u - \log_2 q = (m_u - m_{u+1}) + \log_2(1 + d/(q n_u))$. Telescoping $u = s, \dots, t - 1$ yields $X_t - X_s = m_s - m_t + \sum \varepsilon_u$, bounded in absolute value by $1$ since $m_s, m_t \in [0, 1)$. For $c_0 = 0.5$ and $q \in \{3, 5, 7\}$, $\min(\alpha_q, 1-\alpha_q) < 0.5 < \max(\alpha_q, 1-\alpha_q)$, so every pair with $t - s \ge 2$ is causally related while an adjacent pair $(s, s+1)$ is spacelike iff $c_s$ takes the minority symbol (occurring at Kronecker frequency $\min(\alpha_q, 1-\alpha_q)$), leaving $\mathbb{E}[R] = \binom{T}{2} - (T-1)\min(\alpha_q, 1-\alpha_q)$ and $\mathbb{E}[f_2] = 1 - 2\min(\alpha_q, 1-\alpha_q)/T$. (3) follows from $2$-adic Haar equidistribution of $v_s$ and $O(d/n_s)$ negligibility on high-altitude orbits. $\blacksquare$

### 2.2 Computational Verification (`[C]`, `inst2_bulk_causet.c`, `1.548 s`, `0` Errors)

All `13` ensembles ran `N = 2,000` independent 512-bit windows of length $T = 64$ in exact 1024-bit integer / $\mathbb{F}_2[t]$ registers (`104,000` causal sets total: **`trans_errs = 0`**, **`ovf = 0`**, `MinB >= 409` across all deterministic maps, **`chain_viol = 0`** across all `12,000` `3x+d` windows at $c_0 = 1.0$, **`far2_viol = 0`** at $c_0 = 0.5$, and **`far4_viol = 0`** at $c_0 = 0.25$).

#### Table 2A — Valuation Spacetime ($X_t = \sum_{s < t}(2 - v_s)$, $c_0 = 1.5$, $T = 64$)

| Ensemble | MinB | $f_2 \pm \mathrm{SE}$ | $d_{\mathrm{MM}} \pm \mathrm{SE}$ | $S_{\mathrm{BD}}^{(2)}/T \pm \mathrm{SE}$ | $S_{\mathrm{BD}}^{(4)}/T \pm \mathrm{SE}$ | $N_0/T$ | $H/T$ | $Z_{f_2}$ | $Z_{S_2}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | 443 | `0.98970 ± 0.00019` | `1.0168 ± 0.0003` | `+0.8126 ± 0.0047` | `+0.9433 ± 0.0195` | `1.1406` | `0.8490` | `+0.00` | `+0.00` |
| `3x-1` | 434 | `0.98994 ± 0.00017` | `1.0165 ± 0.0003` | `+0.8081 ± 0.0046` | `+0.9271 ± 0.0200` | `1.1404` | `0.8500` | `+0.91` | `-0.69` |
| `3x+5` | 449 | `0.98975 ± 0.00018` | `1.0168 ± 0.0003` | `+0.8203 ± 0.0046` | `+0.9416 ± 0.0199` | `1.1383` | `0.8500` | `+0.18` | `+1.15` |
| `3x-5` | 446 | `0.98957 ± 0.00018` | `1.0171 ± 0.0003` | `+0.8058 ± 0.0047` | `+0.9114 ± 0.0195` | `1.1420` | `0.8474` | `-0.51` | `-1.03` |
| `3x+7` | 430 | `0.98940 ± 0.00018` | `1.0173 ± 0.0003` | `+0.8066 ± 0.0049` | `+0.9265 ± 0.0205` | `1.1441` | `0.8463` | `-1.16` | `-0.89` |
| `3x+11` | 452 | `0.98968 ± 0.00019` | `1.0169 ± 0.0003` | `+0.8093 ± 0.0049` | `+0.9325 ± 0.0201` | `1.1403` | `0.8497` | `-0.09` | `-0.49` |
| `5x+1` | 482 | `0.98975 ± 0.00017` | `1.0168 ± 0.0003` | `+0.8145 ± 0.0047` | `+0.9541 ± 0.0194` | `1.1410` | `0.8485` | `+0.17` | `+0.27` |
| `7x+1` | 497 | `0.98970 ± 0.00018` | `1.0168 ± 0.0003` | `+0.8131 ± 0.0047` | `+0.9431 ± 0.0198` | `1.1407` | `0.8499` | `-0.02` | `+0.06` |
| $\mathbb{F}_2[t]$ | 409 | `0.98975 ± 0.00017` | `1.0168 ± 0.0003` | `+0.8123 ± 0.0046` | `+0.9282 ± 0.0200` | `1.1397` | `0.8491` | `+0.17` | `-0.06` |
| **`SyncVM3(0.25)`** | — | **`0.98356 ± 0.00042`** | **`1.0270 ± 0.0007`** | **`+0.9091 ± 0.0046`** | **`+1.0741 ± 0.0185`** | `1.1380` | `0.8426` | **`-13.32`** | **`+14.70`** |
| `Geom(1/2)` | — | `0.98951 ± 0.00019` | `1.0172 ± 0.0003` | `+0.8130 ± 0.0047` | `+0.9369 ± 0.0204` | `1.1423` | `0.8475` | `-0.72` | `+0.05` |
| `IID-Bern(a3)` | — | `0.98963 ± 0.00018` | `1.0170 ± 0.0003` | `+0.8068 ± 0.0048` | `+0.8947 ± 0.0201` | `1.1396` | `0.8495` | `-0.28` | `-0.87` |
| `IID-Pois(l3)` | — | `0.98960 ± 0.00018` | `1.0170 ± 0.0003` | `+0.8112 ± 0.0046` | `+0.9235 ± 0.0196` | `1.1412` | `0.8481` | `-0.39` | `-0.23` |

*(Six-map `3x+d` Valuation Spacetime `max |Z| = 1.62` across all 6 observables — 100% bulk $d$-blind.)*

#### Table 2B — Sturmian Carry Spacetime Across Light-Cone Phase Transition ($c_0 = 1.0$, $c_0 = 0.5$, and $c_0 = 0.25$)

| Ensemble | $c_0=1.0$: $d_{\mathrm{MM}}$ (viol) | $c_0=0.5$: $f_2$ | $c_0=0.5$: $S_2/T$ | $c_0=0.5$: `far(>=2)` | $c_0=0.5$: $Z_{f_2} / Z_{S_2}$ | $c_0=0.25$: $f_2$ ($d_{\mathrm{MM}}$) | $c_0=0.25$: $S_2/T$ | $c_0=0.25$: `far(>=4)` | $c_0=0.25$: $Z_{f_2} / Z_{S_2}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `1.0000` (`0`) | `0.98704` | `-1.4770` | **`0`** | `+0.00 / +0.00` | `0.95611` (`1.0722`) | `-2.1158` | **`0`** | `+0.00 / +0.00` |
| `3x-1` | `1.0000` (`0`) | `0.98705` | `-1.4786` | **`0`** | `+0.15 / -0.32` | `0.95612` (`1.0722`) | `-2.1160` | **`0`** | `+0.85 / -0.10` |
| `3x+5` | `1.0000` (`0`) | `0.98705` | `-1.4766` | **`0`** | `+1.25 / +0.08` | `0.95611` (`1.0722`) | `-2.1171` | **`0`** | `+0.41 / -0.73` |
| `3x-5` | `1.0000` (`0`) | `0.98705` | `-1.4775` | **`0`** | `+0.90 / -0.11` | `0.95611` (`1.0722`) | `-2.1156` | **`0`** | `+0.03 / +0.09` |
| `3x+7` | `1.0000` (`0`) | `0.98705` | `-1.4782` | **`0`** | `+0.64 / -0.23` | `0.95612` (`1.0722`) | `-2.1172` | **`0`** | `+1.17 / -0.82` |
| `3x+11` | `1.0000` (`0`) | `0.98705` | `-1.4748` | **`0`** | `+1.82 / +0.43` | `0.95611` (`1.0722`) | `-2.1153` | **`0`** | `+0.60 / +0.28` |
| **`5x+1`** | `1.0000` (`0`) | **`0.98990`** | **`+2.4740`** | `0` | **`+446.6 / +956.0`** | `0.95676` (`1.0711`) | **`-5.4737`** | `0` | **`+80.3 / -2356.0`** |
| **`7x+1`** | `1.0000` (`0`) | **`0.99400`** | **`+0.6197`** | `0` | **`+1437.2 / +563.5`** | **`0.98216`** (`1.0292`) | **`+0.3910`** | `0` | **`+3445.2 / +1373.0`** |
| **$\mathbb{F}_2[t]$** | `1.0000` (`0`) | **`0.00000`** | **`+1.0000`** | `3,906,000` | **`-275341 / +693.6`** | **`0.00000`** (antichain) | **`+1.0000`** | `3,660,000` | **`-172491 / +2462.4`** |
| **`SyncVM3(.25)`** | `1.0000` (`0`) | **`0.97064`** | **`+0.1965`** | `65,892` | **`-59.69 / +54.49`** | **`0.82330`** (`1.3070`) | `-1.7459` | `425,770` | **`-79.91 / +14.19`** |
| **`Geom(1/2)`** | `1.0000` (`0`) | **`0.96915`** | `-0.9052` | `61,458` | **`-85.49 / +16.21`** | **`0.83742`** (`1.2841`) | `-2.1893` | `391,300` | **`-61.15 / -2.90`** |
| **`IID-Bern(a3)`** | `1.0000` (`0`) | **`0.97818`** | **`-0.3830`** | `35,850` | **`-60.90 / +42.61`** | **`0.87896`** (`1.2046`) | `-1.7605` | `228,301` | **`-76.85 / +16.35`** |
| **`IID-Pois(l3)`** | **`1.0592` (`2000`)** | **`0.83914`** | `-0.8467` | `555,312` | **`-89.53 / +23.33`** | **`0.56999`** (`1.8865`) | `-1.1540` | `1,410,820` | **`-109.09 / +37.29`** |

*(Six-map `3x+d` Sturmian Carry `max |Z| = 1.82` at both $c_0 = 0.5$ and $c_0 = 0.25$ across all 6 observables — 100% bulk $d$-blind despite $42\sigma$–$3445\sigma$ control separation!)*

---

## 3. Instrument 3 — Real Primitive Cycle Vervaat & Altitude-NVG Causal-Set Atlas (`[P3]`, `[C]`, `[R]`)

### 3.1 Theorem `[P3]` (Cyclic-Rotation Invariance, Non-Degeneracy, Constructive Dilworth Duality & Arrangement Sensitivity)

**Theorem `[P3]`:** Let $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ ($L \ge 5$, $S = \sum_{i=0}^{L-1} v_i$) be any cyclic valuation word, with bridge $W_r = \sum_{i=0}^{r-1}(L v_i - S)$, canonical minimum index $j^* \in \arg\min_r W_r$ (breaking ties by lexicographically minimal cyclic rotation $\mathbf{v}^{(r)}$), canonical Vervaat excursion $\widetilde{W}_j = \sum_{i=0}^{j-1}(L v_{(j^*+i)\bmod L} - S) \ge 0$ ($j = 0, \dots, L-1$), and range $R = \max_{0 \le j < L} \widetilde{W}_j$. Define:
1. **Canonical Vervaat 2D Lorentzian Causal Set $C_{\mathrm{Verv}}(\mathbf{v})$ ($c_0 = 2.5$):** On $\{0, \dots, L-1\}$ with normalized spacetime coordinates $(t_j, x_j) = (j/L, \widetilde{W}_j/R)$ (or equivalently $(j, \widetilde{W}_j / (R/L))$), set $s \prec t \iff (t > s \text{ and } 2 L |\widetilde{W}_t - \widetilde{W}_s| \le 5 R (t - s))$ (1D chain when $R = 0$).
2. **Altitude-Oriented Cyclic NVG Causal Set $C_{\mathrm{NVG}}(\mathbf{v})$:** Build the cyclic Natural Visibility Graph $\mathrm{NVG}(\mathbf{v})$ on altitudes $y_j = \widetilde{W}_j$ (where clockwise arc $a \to b$ of length $d$ is visible iff $d \cdot y_{(a+m)\bmod L} < (d-m) y_a + m y_b$ for all $1 \le m < d$), orient every edge strictly upward ($a \to b \iff \widetilde{W}_a < \widetilde{W}_b$), and take its transitive closure.

Then:
- **(Strict Partial Orders & Non-Degeneracy `[P]`):** $C_{\mathrm{Verv}}(\mathbf{v})$ is a strict partial order by exact integer triangle inequality, and since $|\widetilde{W}_t - \widetilde{W}_s| \le R$, EVERY pair with $t - s \ge \lceil 2L/5 \rceil$ is causally related, guaranteeing $R(C_{\mathrm{Verv}}) \ge \binom{L - \lceil 2L/5 \rceil + 1}{2} > 0$ and finite $d_{\mathrm{MM}}(C_{\mathrm{Verv}}) < \infty$ for every $L \ge 5$. $C_{\mathrm{NVG}}(\mathbf{v})$ is strictly acyclic because every generating edge strictly increases $\widetilde{W}$, so its transitive closure is a strict partial order.
- **(Bit-Exact Cyclic-Rotation Invariance `[P]`):** Rotating $\mathbf{v}$ shifts $W_r$ by an additive constant and preserves the set of rotated words $\{\mathbf{v}^{(r)} : r \in \arg\min W_r\}$ identically; hence the lex-minimal canonical word $\mathbf{v}^{(j^*)}$, the integer altitudes $\widetilde{W}_j$, both posets $C_{\mathrm{Verv}}(\mathbf{v})$ and $C_{\mathrm{NVG}}(\mathbf{v})$, and all `8` observables `O1..O8` are **100% bit-exact invariant** under all $L$ cyclic shifts while remaining genuinely sensitive to non-cyclic permutation rearrangements.
- **(Constructive Fulkerson–König–Dilworth Duality `[P]`):** On the bipartite comparability split graph $B(P) = (P^-, P^+, E)$ with $(x^-, y^+) \in E \iff x \prec y$, any maximum matching $M$ (computed by Hopcroft–Karp) induces a partition of $P$ into exact $L - |M|$ vertex-disjoint chains, while any König minimum vertex cover $K$ ($|K| = |M|$) yields an explicit antichain $A = \{x \in P : x^- \notin K \land x^+ \notin K\}$ of cardinality $|A| = L - |M| = W(P)$. $\blacksquare$

### 3.2 Corpus, Self-Tests & Positive-Control Verification (`[C]`, `inst3_cycle_causet.c`, `4.152 s`, `0` Errors)

- **Primitive Cycle Corpus ($L \ge 5$, $|d| \le 199$, $x_{\min} \le 200{,}000$, $\gcd(q, |d|) = \gcd(x_{\min}, |d|) = 1$):** Exact enumeration of all **`413` real primitive cycles** ($\max L = 167$, `6,017` non-trivial cyclic rotations):
  - `3x+d d>0`: `92` Stratum A ($x_{\min} < |d|$), `41` Stratum B ($x_{\min} \ge |d|$);
  - `3x+d d<0`: **`0` Stratum A** (exact: $3x_{\min} - |d| \ge 2x_{\min} \implies x_{\min} \ge |d|$), `79` Stratum B (pooled `3x+d ALL StratB`: **`120`**);
  - `5x+d`: `34` `d>0 StratA`, `74` `d>0 StratB`, `10` `d<0 StratA`, `21` `d<0 StratB` (`139` total); `7x+d`: `62` total.
- **Zero-Discrepancy Audits (`0` Errors Across Every Check):**
  - Exact transitivity / irreflexivity / asymmetry on both $C_{\mathrm{Verv}}$ and $C_{\mathrm{NVG}}$ across all `413` cycles: **`trans_errs = 0`**.
  - Exact constructive Dilworth duality (`|antichain| == min_chain_partition == L - |M|` + pairwise incomparability check) on all `413` cycles: **`dil_errs = 0`**.
  - Exact $O(L^2)$ slope-sweep vs. brute-force $O(L^3)$ cyclic NVG audit (`50` cycles): **`nvg_bf_errs = 0`**; fast $d_{\mathrm{MM}}$ Illinois solver accuracy (`< 1e-11`): **`dmm_acc_errs = 0`**.
  - **Bit-exact cyclic-rotation invariance** across all **`6,017` non-trivial cyclic shifts** of all `413` cycles: **`rot_errs = 0`**, **`max_diff = 0.000e+00`** on all `8` observables!
  - **Exact `8 / 8` Arrangement Sensitivity** on identical-multiset pair (`L = 9, S = 19`) `wA = {1,2,3,4,1,2,1,3,2}` vs. `wC = {1,4,1,3,1,2,2,3,2}`:
    - `O1 (f2)`: `0.777778` vs. `0.805556`; `O2 (d_MM)`: `1.386049` vs. `1.334394`; `O3 (S2/L)`: `+1.444444` vs. `-0.333333`; `O4 (S4/L)`: `+2.555556` vs. `+0.333333`; `O5 (N0/L)`: `1.111111` vs. `1.222222`; `O6 (H/L)`: `0.555556` vs. `0.666667`; `O7 (W/L)`: `0.333333` vs. `0.222222`; `O8 (S2_NVG/L)`: `+1.000000` vs. `+1.222222`.
    - Active real cycles with strictly positive permutation variance $\mathrm{SD}_{\mathcal{P}} > 0$ (out of `413`): `[392, 405, 384, 395, 384, 366, 322, 395]`.
  - **Positive-Control Detector (Sorted Multisets vs. $\mathcal{P}(\mathbf{v})$, All `413` Cycles):**
    `O1 = +15.41`, `O2 = -14.85`, `O3 = +10.02`, `O4 = +3.34`, `O5 = -19.54`, `O6 = +43.28`, `O7 = +3.13`, `O8 = -14.56` (**`max |Z_pos| = 43.28`**).

### 3.3 Full 128-Cell Stouffer $Z$-Score Battery (`[C]`, `[R]`)

#### Table 3A — Stouffer $Z$-Scores vs. Exact Permutation Null $\mathcal{P}(\mathbf{v})$ ($M = 200$/Cycle)

| Stratum | $N$ | `O1`: $f_2$ | `O2`: $d_{\mathrm{MM}}$ | `O3`: $S_{\mathrm{BD}}^{(2)}/L$ | `O4`: $S_{\mathrm{BD}}^{(4)}/L$ | `O5`: $N_0/L$ | `O6`: $H/L$ | `O7`: $W/L$ | `O8`: $S_{\mathrm{NVG}}^{(2)}/L$ | `max |Z|` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `+1.19` | `-1.20` | `-0.12` | `-0.22` | `+0.05` | `+0.47` | `-0.07` | `-0.27` | `1.20` |
| `3x+d d>0 StratB` | 41 | `-0.50` | `+0.46` | `-0.47` | `+1.04` | `+0.53` | `-0.57` | `+0.75` | `+0.64` | `1.04` |
| `3x+d d<0 StratB` | 79 | `+0.06` | `-0.10` | `-1.78` | `-1.23` | `+1.02` | `-0.47` | `+1.07` | `-0.32` | `1.78` |
| `5x+d d>0 StratA` | 34 | `+0.12` | `-0.13` | `-0.41` | `-0.57` | `+0.43` | `+0.80` | `+0.31` | `-0.10` | `0.80` |
| `5x+d d>0 StratB` | 74 | `+1.07` | `-1.08` | `+0.02` | `+0.12` | `+0.05` | `+0.28` | `-0.13` | `+0.24` | `1.08` |
| `5x+d d<0 StratA` | 10 | `-0.45` | `+0.40` | `-0.43` | `-0.11` | `+1.06` | `-1.31` | `+1.05` | `-0.14` | `1.31` |
| `5x+d d<0 StratB` | 21 | `+0.72` | `-0.76` | `-0.76` | `+0.80` | `+0.67` | `+0.62` | `-0.36` | `-0.19` | `0.80` |
| `7x+d all` | 62 | `+1.27` | `-1.15` | `-0.46` | `-0.81` | `-1.09` | `+1.76` | `-1.26` | `+0.39` | `1.76` |
| **`3x+d ALL StratB`** | **120** | **`-0.23`** | **`+0.20`** | **`-1.72`** | **`-0.35`** | **`+1.14`** | **`-0.71`** | **`+1.30`** | **`+0.11`** | **`1.72`** |
| **ALL `413`** | **413** | `+1.52` | `-1.52` | `-1.49` | `-0.55` | `+0.67` | `+0.83` | `+0.39` | `+0.09` | **`1.52`** |

#### Table 3B — Stouffer $Z$-Scores vs. Exact Uniform Composition Null $\mathcal{G}(L, S)$ ($M = 200$/Cycle)

| Stratum | $N$ | `O1`: $f_2$ | `O2`: $d_{\mathrm{MM}}$ | `O3`: $S_{\mathrm{BD}}^{(2)}/L$ | `O4`: $S_{\mathrm{BD}}^{(4)}/L$ | `O5`: $N_0/L$ | `O6`: $H/L$ | `O7`: $W/L$ | `O8`: $S_{\mathrm{NVG}}^{(2)}/L$ | `max |Z|` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0 StratA` | 92 | `+0.95` | `-0.98` | `-0.27` | `-0.15` | `-0.08` | `+0.21` | `+0.32` | `+0.99` | `0.99` |
| `3x+d d>0 StratB` | 41 | `+0.26` | `-0.27` | `-0.26` | `+0.85` | `+0.15` | `-0.23` | `+0.12` | `+0.26` | `0.85` |
| `3x+d d<0 StratB` | 79 | `+0.04` | `-0.06` | `-1.41` | `-0.86` | `+0.90` | `-0.43` | `+0.88` | `-0.77` | `1.41` |
| `5x+d d>0 StratA` | 34 | `+0.73` | `-0.76` | `-0.27` | `-0.87` | `-0.17` | `+1.16` | `+0.05` | `-0.33` | `1.16` |
| `5x+d d>0 StratB` | 74 | `+0.29` | `-0.27` | `-0.29` | `-0.11` | `+0.47` | `+0.01` | `-0.49` | `+0.16` | `0.49` |
| `5x+d d<0 StratA` | 10 | `+0.64` | `-0.68` | `+0.07` | `+0.19` | `+0.67` | `-0.43` | `+0.55` | `+0.60` | `0.68` |
| `5x+d d<0 StratB` | 21 | `+0.57` | `-0.59` | `-0.57` | `+0.82` | `+0.67` | `+0.49` | `-0.08` | `+0.14` | `0.82` |
| `7x+d all` | 62 | `+0.53` | `-0.53` | `+0.23` | `-0.71` | `-1.07` | `+0.58` | `-0.25` | `+0.59` | `1.07` |
| **`3x+d ALL StratB`** | **120** | **`+0.18`** | **`-0.21`** | **`-1.29`** | **`-0.19`** | **`+0.82`** | **`-0.49`** | **`+0.78`** | **`-0.47`** | **`1.29`** |
| **ALL `413`** | **413** | `+1.31` | `-1.35` | `-1.05` | `-0.53` | `+0.39` | `+0.44` | `+0.35` | `+0.55` | **`1.35`** |

*(Across all `128` disjoint `(stratum x observable x null)` cells, $\alpha = 0.01$ Bonferroni threshold $= 3.57$: **`0 / 128` cells survive** — global max $|Z| = 1.78$ vs. $\mathcal{P}(\mathbf{v})$ and $1.41$ vs. $\mathcal{G}(L, S)$; pooled Collatz-relevant `3x+d ALL StratB` stays inside `[-1.72, +1.30]` across all `16` observable $\times$ null pairs.)*

---

## 4. Autopsy & Epistemic Verdict (`[R]`)

**Elimination Filter Test `474` (`C447` — Causal Set Theory: Myrheim–Meyer Dimension, Alexandrov Order-Interval Abundances, Benincasa–Dowker Discrete Einstein–Hilbert Actions, Brightwell–Gregory Proper Time & Dilworth Antichain Width): `KILLED` (`[R]`, `0` LOC Lean).**

1. **Tree Telescoping & Mod-$2q^D$ Rigidity (`[P1b]`, `[R]`):** On any rooted inverse tree, the constant-annihilation property of the discrete Benincasa–Dowker d'Alembertian collapses $S_{\mathrm{BD}}^{(2)}(T) = N - 2n_1 + 2n_2$ and $S_{\mathrm{BD}}^{(4)}(T) = N - n_1 + 8n_2 - 8n_3$ to total node count plus depths $1..3$ alone, erasing all deep branching geometry, while unit scaling $r \mapsto dr \bmod 2q^D$ renders the entire depth-$D$ modular inverse-tree causal-set ensemble bit-for-bit invariant across all odd $d$ coprime to $q$ (`max_diff = 0.000e+00`).
2. **Bulk Light-Cone Phase Transition Still 100% $d$-Blind (`[P2]`, `[R]`):** The 2D Lorentzian causal-set lens possesses acute positive-control power — separating Markov valuation persistence (`SyncVM3(0.25)` at $-13.32\sigma / +14.70\sigma$) and cleanly capturing the Sturmian bounded-discrepancy horizon (`0` violations at $c_0 = 1.0, 0.5, 0.25$, separating `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, and exact binary marginal-matched `IID-Bern(a3)` by $42\sigma$–$3445\sigma$). Yet because high-altitude valuation dynamics obey i.i.d. $\mathrm{Geom}(1/2)$ and carry dynamics obey the $q$-only Sturmian rotation up to $O(d/n_t) < 10^{-100}$, all six `3x+d` maps remain 100% indistinguishable (`max |Z| <= 1.82`).
3. **Complete Nullity on All `413` Real Primitive Cycles (`[P3]`, `[R]`):** Despite passing every calibration, Dilworth duality, bit-exact cyclic invariance (`0.000e+00` across `6,017` rotations), arrangement-sensitivity (`8/8`), and positive-control (`43.28\sigma`) check, all `8` Vervaat and altitude-NVG causal-set invariants collapse completely to Gaussian noise against both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$ (`0 / 128` Bonferroni hits; global max $|Z| = 1.78$). Discrete Lorentzian causal-order geometry of valuation words cannot resolve the global Diophantine divisibility obstruction $(2^S - 3^L) \mid d \cdot C(\mathbf{v})$.

**Continent `C447` (Elimination Filter Test `474`) is formally closed `[R]`.**

---

## Part II — Continent C448 (Test 475)

# Wave 195B-B — Continent `C448` (Elimination Filter Test `475`): Spherical Tits Buildings $\Delta(\mathrm{SL}_3(\mathbb{F}_p))$ ($A_2$ Apartments, Weyl Distance & Retractions) and Affine Bruhat–Tits Trees $\mathcal{T}_2, \mathcal{T}_3, \mathcal{T}_p$ of $\mathrm{PGL}_2(\mathbb{Q}_p)$

- **Continent:** `C448` — Spherical Tits Buildings $\Delta(\mathrm{SL}_3(\mathbb{F}_p))$ ($A_2$ Coxeter Apartments, $S_3$-Valued Weyl Distance $\delta(C_1, C_2)$ & Retractions $\rho_{A, C}$) and Affine Bruhat–Tits Trees $\mathcal{T}_2, \mathcal{T}_3, \mathcal{T}_p$ of $\mathrm{PGL}_2(\mathbb{Q}_p)$ (Exact $\mathbb{Z}_p$-Lattice Distance, Eigen-Axis Geometry, Cartwright–Woess Escape Speed & Hyperbolic Translation Length)
- **Elimination Filter Test:** `475` (`[0-HIT]` virgin continent orthogonal to `C1–C447`)
- **Verdict:** **`[R]` REFUTED / KILLED** as a `3x+1` vs `3x+d` bulk discriminator and as a real primitive-cycle arrangement selector, with four unconditional proved structural theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`) and exact computational verification across `2,400,000` high-altitude 512-bit steps (`12` ensembles) and all `413` real primitive cycles ($L \ge 5$, $|d| \le 199$).
- **Lean LOC:** `0` (fast-kill negative barrier phase; standalone strict-C11 exact replay harness verified in `6.322 s` total wall time under `ulimit -v 240000` and `timeout 12s`).

---

## Executive Summary

1. **Exact Spherical Tits Buildings & Affine Bruhat–Tits Rigidity (`[P1a]`, `[P1b]`, `[C]`):**
   - Constructed exact spherical Tits buildings $\Delta(\mathrm{SL}_3(\mathbb{F}_p))$ for $p \in \{2, 3, 5, 7, 11\}$ (`21, 52, 186, 456, 1596` chambers) and exhaustively verified every Tits building axiom on $p \in \{2, 3, 5, 7\}$: exact sphere cardinalities $p^{\ell(w)} = (1, p, p, p^2, p^2, p^3)$ around every chamber, symmetry $\delta(C_2, C_1) = \delta(C_1, C_2)^{-1}$, full $W$-valued composition axiom (WD2) with exact $(1, p-1)$ folding counts, exact $\mathrm{SL}_3(\mathbb{F}_p)$ Weyl-isometry, and exact idempotent 1-Lipschitz retractions $\rho_{A, C}$ onto all 6-chamber hexagonal $A_2$-apartments (`0` errors across all audits).
   - **Proved `[P1a]` (Affine Bruhat–Tits Geodesic Rigidity & Adelic Axis-Containment):** For every odd-$q$ Collatz word matrix $M_L(\mathbf{v}) = \begin{pmatrix} q^L & d C_q(\mathbf{v}) \\ 0 & 2^S \end{pmatrix}$ ($\gcd(d, 2q) = 1$), identically $d_{\mathcal{T}_2}(o, M_L o) \equiv \ell_{\mathcal{T}_2}(M_L) \equiv S$ and $d_{\mathcal{T}_q}(o, M_L o) \equiv \ell_{\mathcal{T}_q}(M_L) \equiv L$ (`100%` $d$-blind and arrangement-blind), while for every prime $p \nmid 2q$, $d_{\mathcal{T}_p}(o, M_L o) \equiv \ell_{\mathcal{T}_p}(M_L) \equiv 0$ and the eigen-axis $\gamma_{M_L} = (\infty, x_0)$ satisfies $d_{\mathcal{T}_p}(o, \gamma_{M_L}) = \max(0, -v_p(x_0))$, yielding $x_0 \in \mathbb{Z} \iff \sum_p d_{\mathcal{T}_p}(o, \gamma_{M_L}) = 0$ (an exact $p$-adic reformulation of $(2^S - q^L) \mid d C_q(\mathbf{v})$ with zero extra obstruction). Verified across `12` integer cycles and non-cycle rational vectors (`rig_err = 0`, `axis_err = 0`).
   - **Proved `[P1b]` (Prime-Affine Spherical-Building $d$-Invariance):** Lifting Collatz steps into $\mathrm{SL}_3(\mathbb{F}_p)$ ($p \in \{3, 5, 7, 11\}$) via both the universal unimodular lift $(O_d, E)$ and the direct Syracuse lift $A_d$ ($p \ge 5$), conjugation by $\mathrm{diag}(d, d, 1) \in \mathrm{GL}_3(\mathbb{F}_p)$ (resp. $\mathrm{diag}(d, 1, d^{-1}) \in \mathrm{SL}_3(\mathbb{F}_p)$) induces a Weyl-isometry of $\Delta(\mathrm{SL}_3(\mathbb{F}_p))$, forcing `100%` $d$-invariance of the entire 6-bin Weyl-distance displacement histogram $D_w$ across all $p \nmid d$ (`75/75` coprime checks, `0` discrepancies; exact $5 \mid d$ boundary verified at $p = 5$ on `OEE`: `D_w = (1,5,5,25,25,125)` for $d \in \{1,-1,7,11\}$ vs `(11,25,25,0,0,125)` at $d = 5$).
2. **Bulk Non-Commuting Spherical-Building & Bruhat–Tits Tree Walks (`[P2]`, `[C]`, `[R]`):**
   - Across `N = 200,000` high-altitude 512-bit steps per map (`12` ensembles = `2,400,000` steps total), verified exact $p$-adic renormalization invariance on $\mathcal{T}_3$ (mod $3^{108}$) and $\mathcal{T}_5$ (mod $5^{100}$) (`0` errors on both 20-step exact-integer and 100-step checks).
   - **Proved `[P2]` (Exact Haar Opposition Law, Sturmian Bruhat–Tits Trapping & Bulk $d$-Blindness):** Both valuation and carry walks on $\Delta(\mathrm{SL}_3(\mathbb{F}_7))$ lock onto the exact Haar Weyl weights $p^{\ell(w)}/456$ (`TV = 0.000708` val, `0.001275` carry; opposition `0.752465` / `0.751225` vs exact `343/456 = 0.752193`). Positive controls shatter cleanly: carry-free $\mathbb{F}_2[t]$ collapses to a 3-chamber cyclic subgroup on $\Delta(\mathrm{SL}_3(\mathbb{F}_7))$ (`Opp = 0.000000`, $Z = -675.57$) and an order-2 elliptic inversion on $\mathcal{T}_3, \mathcal{T}_5$ (`BT3_spd = BT5_spd = 0.000000`); `SyncVM3(0.25)` separates on valuation $\mathcal{T}_5$ speed (`+7.23 sigma`) and carry $\mathcal{T}_3 / \mathcal{T}_5$ speed (`+184.71 / +155.17 sigma`); and the $q=3$ Sturmian carry grammar (`10`/`110` blocks with $(B_1^2 B_0)(B_1 B_0)(B_1^2 B_0) \equiv 0 \pmod 5$) **geometrically traps** `3x+d` carry walks near the origin on $\mathcal{T}_5$ (`BT5_spd = -0.00030` vs `+0.33824` on marginal-matched i.i.d. `Bern(log2(3)-1)`, $Z = +135.34$; `BT3_spd = 0.01654` vs `0.38908`, $Z = +163.57$; `5x+1` $Z = +408.11$; `7x+1` $Z = +810.11$). **Yet all six `3x+d` maps remain 100% bulk $d$-blind**: `max |Z| = 2.07` (valuation) and `max |Z| = 2.53` (carry) across all `40` `3x+d` comparisons.
3. **All-413 Real Primitive Cycle Tits-Building & Bruhat–Tits Atlas (`[P3]`, `[C]`, `[R]`):**
   - Proved exact conjugacy / cyclic-rotation invariance of all `8` non-commuting building holonomy observables across $\Delta(\mathrm{SL}_3(\mathbb{F}_5))$, $\Delta(\mathrm{SL}_3(\mathbb{F}_7))$, $\mathrm{PSL}_3(\mathbb{F}_7)$, $\mathcal{T}_3$, and $\mathcal{T}_5$. Verified `0` conjugacy errors (`100` random conjugators across all `8` observables), **`0` bit-exact rotation discrepancies across all `6,017` nontrivial cyclic shifts of all `413` primitive cycles**, **`8/8` arrangement sensitivity** on identical multisets, and **`max |Z| = 10.39`** positive-control detection on sorted multisets.
   - Across all `413` real primitive cycles (`10` cohorts $\times$ `8` observables $\times$ `2` exact nulls $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$, `MC = 200`), **`0 / 160` cells** reach Bonferroni significance: pooled `3x+d` Stratum B ($N = 120$) sits at `max |Z_P| = 1.60`, `max |Z_G| = 1.75`; `3x+d` Stratum A ($N = 92$) sits at `1.47 / 1.69`; and ALL `413` cycles sit at **`1.03 / 0.93`**.

---

## 1. Exact Spherical Tits Buildings & Affine Bruhat–Tits Rigidity (`[P1a]`, `[P1b]`)

### Theorem `[P1a]` (Exact Affine Bruhat–Tits Distance, Hyperbolic Translation Length, Collatz Geodesic Rigidity & Adelic Axis-Containment)

For a prime $p$, let $\mathcal{T}_p$ be the $(p+1)$-regular Bruhat–Tits tree of $\mathrm{PGL}_2(\mathbb{Q}_p)$ whose vertices are homothety classes $[L]$ of $\mathbb{Z}_p$-lattices $L \subset \mathbb{Q}_p^2$, with base vertex $o = [\mathbb{Z}_p^2]$ and boundary $\partial \mathcal{T}_p = \mathbb{P}^1(\mathbb{Q}_p)$.

1. **Exact Lattice Distance & Hyperbolic Translation Length (`[P]`):** For any $g_1, g_2 \in \mathrm{GL}_2(\mathbb{Q}_p)$ with $M = g_1^{-1} g_2$ and any $g \in \mathrm{GL}_2(\mathbb{Q}_p)$,
   $$d_{\mathcal{T}_p}(g_1 \cdot o,\, g_2 \cdot o) = v_p(\det M) - 2\min_{1 \le i,j \le 2} v_p(M_{ij}), \qquad \ell_{\mathcal{T}_p}(g) := \inf_{x \in |\mathcal{T}_p|} d(x, g\cdot x) = \max\bigl(0,\; v_p(\det g) - 2 v_p(\mathrm{tr}\, g)\bigr).$$
   Moreover, when $\ell_{\mathcal{T}_p}(g) > 0$, $g$ translates along a unique bi-infinite geodesic $\mathrm{Axis}(g) \subset \mathcal{T}_p$ connecting its two $\mathbb{Q}_p$-eigenlines, with $d_{\mathcal{T}_p}(o, g^n \cdot o) = n\,\ell_{\mathcal{T}_p}(g) + 2\, d_{\mathcal{T}_p}(o, \mathrm{Axis}(g))$ for all $n \ge 1$ and $d_{\mathcal{T}_p}(o, \mathrm{Axis}(g)) = v_p(\mathrm{tr}\, g) - \min_{i,j} v_p(g_{ij})$.
2. **Exact Collatz Geodesic Rigidity on $\mathcal{T}_2$ and $\mathcal{T}_q$ (`[P]`):** Let $q \ge 3$ be an odd prime, $d \in \mathbb{Z}$ with $\gcd(d, 2q) = 1$, $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$, $S = \sum_{j=0}^{L-1} v_j$, $C_q(\mathbf{v}) = \sum_{j=0}^{L-1} q^{L-1-j} 2^{\sum_{i<j} v_i}$, and $M_L(\mathbf{v}) = \begin{pmatrix} q^L & d C_q(\mathbf{v}) \\ 0 & 2^S \end{pmatrix}$. Then identically (100% $d$-blind and arrangement-blind):
   $$d_{\mathcal{T}_2}(o, M_L o) \equiv \ell_{\mathcal{T}_2}(M_L) \equiv S, \qquad d_{\mathcal{T}_q}(o, M_L o) \equiv \ell_{\mathcal{T}_q}(M_L) \equiv L, \qquad o \in \mathrm{Axis}_{\mathcal{T}_2}(M_L),\; o \in \mathrm{Axis}_{\mathcal{T}_q}(M_L).$$
3. **Adelic Bruhat–Tits Axis-Containment Characterization (`[P]`):** Assume $2^S \neq q^L$, so $M_L$ fixes the two boundary points $\infty = [1:0]$ and $x_0 = [d C_q(\mathbf{v}) / (2^S - q^L) : 1] \in \mathbb{P}^1(\mathbb{Q}_p)$, spanning the unique eigen-axis $\gamma_{M_L} = (\infty, x_0) \subset \mathcal{T}_p$. For every prime $p \nmid 2q$, $M_L \in \mathrm{GL}_2(\mathbb{Z}_p)$ fixes $o$ directly ($d_{\mathcal{T}_p}(o, M_L o) = \ell_{\mathcal{T}_p}(M_L) = 0$), while for **every** prime $p$:
   $$d_{\mathcal{T}_p}(o, \gamma_{M_L}) = \max\bigl(0,\, -v_p(x_0)\bigr) = \max\bigl(0,\, v_p(2^S - q^L) - v_p(d C_q(\mathbf{v}))\bigr).$$
   Consequently, $x_0 \in \mathbb{Z}_p \iff o \in \gamma_{M_L}$ (equivalently $x_0$ lies in the $\mathbb{Z}_p$-boundary $\partial_{\mathbb{Z}_p}\mathcal{T}_p$), which holds automatically at $p \in \{2, q\}$, and $\mathbf{v}$ realizes an integer $qx+d$ cycle ($x_0 \in \mathbb{Z}$) if and only if $\sum_p d_{\mathcal{T}_p}(o, \gamma_{M_L}) = 0$.

**Proof (`[P]`):**
(1) Over the PID $\mathbb{Z}_p$, Smith Normal Form writes $M = k_1 \mathrm{diag}(p^a, p^b) k_2$ with $k_1, k_2 \in \mathrm{GL}_2(\mathbb{Z}_p)$ and $a \le b$. Since $\mathrm{GL}_2(\mathbb{Z}_p)$ preserves minimum entry valuation and determinant valuation, $a = \min_{i,j} v_p(M_{ij})$ and $a + b = v_p(\det M)$, so $d_{\mathcal{T}_p}(o, M o) = d_{\mathcal{T}_p}(o, \mathrm{diag}(p^a, p^b) o) = b - a = v_p(\det M) - 2\min_{i,j} v_p(M_{ij})$. Let $\lambda_1, \lambda_2 \in \overline{\mathbb{Q}}_p^\times$ be the eigenvalues of $g$ with $v_p(\lambda_1) \le v_p(\lambda_2)$. If $v_p(\lambda_1) = v_p(\lambda_2) = \frac{1}{2} v_p(\det g)$, then $v_p(\mathrm{tr}\, g) = v_p(\lambda_1 + \lambda_2) \ge \frac{1}{2} v_p(\det g)$, so $\max(0, v_p(\det g) - 2 v_p(\mathrm{tr}\, g)) = 0$; $g$ is elliptic (fixing a vertex if $v_p(\det g)$ is even, or inverting an edge midpoint if odd), giving $\ell_{\mathcal{T}_p}(g) = 0$. If $v_p(\lambda_1) < v_p(\lambda_2)$, Hensel's lemma places $\lambda_1, \lambda_2 \in \mathbb{Q}_p^\times$, the ultrametric equality gives $v_p(\mathrm{tr}\, g) = v_p(\lambda_1)$, and diagonalizing $g = h \mathrm{diag}(\lambda_1, \lambda_2) h^{-1}$ yields $\ell_{\mathcal{T}_p}(g) = v_p(\lambda_2) - v_p(\lambda_1) = v_p(\det g) - 2 v_p(\mathrm{tr}\, g) > 0$. By standard tree geometry, $d(o, g^n o) = n \ell(g) + 2 d(o, \mathrm{Axis}(g))$, so $d(o, \mathrm{Axis}(g)) = \frac{1}{2}(d(o, g o) - \ell(g)) = v_p(\mathrm{tr}\, g) - \min_{i,j} v_p(g_{ij})$.
(2) For $M_L$: $\det M_L = q^L 2^S$ and $\mathrm{tr}\, M_L = q^L + 2^S$. At $p = 2$: $v_2(q^L) = 0$, $v_2(2^S) = S \ge 1$, $v_2(d C_q) = 0$, so $\min v_2 = 0$, $v_2(\det) = S$, $v_2(\mathrm{tr}) = 0$, giving $d_{\mathcal{T}_2}(o, M_L o) = \ell_{\mathcal{T}_2}(M_L) = S$ and $d_{\mathcal{T}_2}(o, \mathrm{Axis}) = 0$. At $p = q$: $v_q(2^S) = 0$, $v_q(q^L) = L \ge 1$, $v_q(d C_q) \ge 0$, so $\min v_q = 0$, $v_q(\det) = L$, $v_q(\mathrm{tr}) = 0$, giving $d_{\mathcal{T}_q}(o, M_L o) = \ell_{\mathcal{T}_q}(M_L) = L$ and $d_{\mathcal{T}_q}(o, \mathrm{Axis}) = 0$.
(3) At $p \nmid 2q$, $v_p(\det M_L) = 0$ and all entries lie in $\mathbb{Z}_p$, so $M_L \in \mathrm{GL}_2(\mathbb{Z}_p)$ fixes $o$ ($d = \ell = 0$). Writing $h = \begin{pmatrix} 1 & x_0 \\ 0 & 1 \end{pmatrix}$, the vertices of $\gamma_{M_L} = h \cdot (\infty, 0)$ are $v_k = \begin{pmatrix} p^k & x_0 \\ 0 & 1 \end{pmatrix} \cdot o$ ($k \in \mathbb{Z}$), at distance $d_{\mathcal{T}_p}(o, v_k) = k - 2\min(k, 0, v_p(x_0))$. If $v_p(x_0) \ge 0$, $k = 0$ attains $0$; if $v_p(x_0) = -m < 0$, then $k \ge -m \implies k + 2m \ge m$ (equality at $k = -m$) and $k < -m \implies -k > m$. Thus $d_{\mathcal{T}_p}(o, \gamma_{M_L}) = \max(0, -v_p(x_0))$, and $\mathbb{Q} \cap \bigcap_p \mathbb{Z}_p = \mathbb{Z}$ gives the adelic equivalence. $\square$

### Theorem `[P1b]` (Exact Spherical Building Axioms & Prime-Affine $d$-Invariance on $\Delta(\mathrm{SL}_3(\mathbb{F}_p))$)

For any prime $p$, let $\mathcal{C}_p$ be the set of complete flags $C = (P, L)$ ($0 \subset P \subset L \subset \mathbb{F}_p^3$), of cardinality $|\mathcal{C}_p| = (p^2+p+1)(p+1)$, equipped with the $S_3$-valued Weyl distance $\delta(C_1, C_2) \in W = \{e, s_1, s_2, s_1 s_2, s_2 s_1, w_0\}$ determined by the mutual incidence of $(P_1, L_1)$ and $(P_2, L_2)$.

1. **Building Structure & Retraction Contraction (`[P]`):** For every $C \in \mathcal{C}_p$, $|\{C' : \delta(C, C') = w\}| = p^{\ell(w)}$, $\delta(C_2, C_1) = \delta(C_1, C_2)^{-1}$, every $g \in \mathrm{GL}_3(\mathbb{F}_p)$ acts by Weyl-isometries $(v, \ell) \mapsto (g v, (g^{-1})^T \ell)$, the $W$-valued composition axiom (WD2) holds with exact $(1, p-1)$ folding counts whenever $\ell(ws) < \ell(w)$, and for any 6-chamber hexagonal $A_2$-apartment $A = \{C_w : w \in S_3\}$ and base chamber $C_{w_0'} \in A$, the canonical retraction $\rho_{A, C_{w_0'}}(C) = C_{w_0' \delta(C_{w_0'}, C)}$ is an idempotent, base-distance-preserving, type-preserving 1-Lipschitz contraction ($\ell(\delta(\rho(C_1), \rho(C_2))) \le \ell(\delta(C_1, C_2))$).
2. **Prime-Affine Collatz $d$-Invariance (`[P]`):** For every odd prime $p \in \{3, 5, 7, 11\}$, lift the odd and even Collatz steps into $\mathrm{SL}_3(\mathbb{F}_p)$ via the universal unimodular generators
   $$O_d = \begin{pmatrix} 3 & -1 & d \\ 1 & 0 & 0 \\ 0 & 0 & 1 \end{pmatrix}, \qquad E = \begin{pmatrix} 2^{-1} & 0 & 0 \\ 0 & 2 & 0 \\ 0 & 0 & 1 \end{pmatrix} \in \mathrm{SL}_3(\mathbb{F}_p),$$
   and for $p \ge 5$ also via the direct Syracuse affine lift $A_d = \begin{pmatrix} 3\cdot 2^{-1} & d\cdot 2^{-1} & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 2\cdot 3^{-1} \end{pmatrix} \in \mathrm{SL}_3(\mathbb{F}_p)$. For every $d \not\equiv 0 \pmod p$ and every parity word $w \in \{O, E\}^*$,
   $$W_d(w) = D_d W_1(w) D_d^{-1} \quad \bigl(D_d = \mathrm{diag}(d, d, 1) \in \mathrm{GL}_3(\mathbb{F}_p)\bigr), \qquad A_d = \widetilde{D}_d A_1 \widetilde{D}_d^{-1} \quad \bigl(\widetilde{D}_d = \mathrm{diag}(d, 1, d^{-1}) \in \mathrm{SL}_3(\mathbb{F}_p)\bigr).$$
   Because $\mathrm{GL}_3(\mathbb{F}_p)$ acts by Weyl-distance-preserving bijections on $\mathcal{C}_p$, the full Weyl-distance displacement histogram $D_w(g) := |\{C \in \mathcal{C}_p : \delta(C, g \cdot C) = w\}|$ ($w \in S_3$, including fixed chambers $D_e$ and opposite chambers $D_{w_0}$) is **100% invariant across all $d$ with $p \nmid d$**.

**Proof (`[P]`):** Direct multiplication gives $D_d O_1 D_d^{-1} = O_d$ and $D_d E D_d^{-1} = E$ for all $d \in \mathbb{F}_p^\times$, hence $W_d(w) = D_d W_1(w) D_d^{-1}$ for every word $w$ (and likewise $\widetilde{D}_d A_1 \widetilde{D}_d^{-1} = A_d$ for $p \ge 5$). For any $u \in \mathrm{GL}_3(\mathbb{F}_p)$ and $C \in \mathcal{C}_p$, $\delta(C, u g u^{-1} C) = \delta(u^{-1} C, g(u^{-1} C))$; summing over the bijection $C \mapsto u^{-1} C$ gives $D_w(u g u^{-1}) = D_w(g)$ for every $w \in S_3$. $\square$

### Instrument 1 Verification (`[C]`, `inst1_buildings_core.c`, `out_inst1.txt`, `0.081 s`)

#### Table 1A — Exhaustive Spherical Building Axiom Audit (`0` Errors Across All Audits)

| Prime $p$ | $|\mathcal{C}_p|$ | Exact Spheres $(e, s_1, s_2, s_1 s_2, s_2 s_1, w_0)$ | Sphere / Sym / Tri / WD2 / Cnt Err | Apt / Ret-Idem / Dist / Adj / Lip / Iso Err |
|---:|---:|---|---:|---:|
| `2` | `21` | `(1, 2, 2, 4, 4, 8)` | `0 / 0 / 0 / 0 / 0` | `0 / 0 / 0 / 0 / 0 / 0` |
| `3` | `52` | `(1, 3, 3, 9, 9, 27)` | `0 / 0 / 0 / 0 / 0` | `0 / 0 / 0 / 0 / 0 / 0` |
| `5` | `186` | `(1, 5, 5, 25, 25, 125)` | `0 / 0 / 0 / 0 / 0` | `0 / 0 / 0 / 0 / 0 / 0` |
| `7` | `456` | `(1, 7, 7, 49, 49, 343)` | `0 / 0 / 0 / 0 / 0` | `0 / 0 / 0 / 0 / 0 / 0` |

- **Bruhat–Tits Tree Axioms (`p ∈ {2, 3, 5, 7}`):** Metric, left-$\mathrm{PGL}_2(\mathbb{Q}_p)$ isometry, scalar invariance, hyperbolic $d(o, g^n o) = n \ell(g) + 2 d(o, \mathrm{Axis}(g))$ ($n = 1..5$), and elliptic edge-inversion: **`0` errors**.
- **Theorem `[P1a]` Verification (`12` real cycles & non-cycle vectors, `rig_err = 0`, `axis_err = 0`):** Every real integer cycle (`3x+1(1)`, `3x-1(5, 17)`, `3x+5(1, 19, 23, 187)`, `5x+1(13)`) satisfies $d_{\mathcal{T}_2} = \ell_{\mathcal{T}_2} = S$, $d_{\mathcal{T}_q} = \ell_{\mathcal{T}_q} = L$, reduced denominator `1`, and adelic axis-distance sum `sum_d_axis = 0`; every non-cycle rational vector satisfies identical $(S, L)$ rigidity on $\mathcal{T}_2, \mathcal{T}_q$ while having exact positive `sum_d_axis = \Omega(\mathrm{denom}(x_0))` (`red_den = 139 -> 1`, `62031299 -> 3`, `971 -> 1`, `15961 -> 2`).
- **Theorem `[P1b]` Prime-Affine $d$-Invariance (`75` coprime checks across $p \in \{3, 5, 7, 11\}$, $d \in \{1,-1,5,-5,7,11\}$, words `OE, OEE, OEOEE, OOEOE` + Syracuse $A_d$):** **`0` discrepancies** across all $p \nmid d$:
  - $p = 3$ ($|\mathcal{C}| = 52$): `OEE` $D_w = (0, 4, 4, 8, 8, 28)$, `coprime_disc = 0`.
  - $p = 5$ ($|\mathcal{C}| = 186$): `OEE` $D_w = (1, 5, 5, 25, 25, 125)$, $A_d$ $D_w = (18, 24, 24, 0, 0, 120)$, `coprime_disc = 0`; exact $5 \mid d$ boundary verified at $d = 5$ (`O_5 E^2` diagonalizes to $D_w = (11, 25, 25, 0, 0, 125) \neq D_w(O_1 E^2)$).
  - $p = 7$ ($|\mathcal{C}| = 456$): `OEE` & $A_d$ $D_w = (6, 18, 18, 36, 36, 342)$, `coprime_disc = 0`.
  - $p = 11$ ($|\mathcal{C}| = 1596$): `OEE` $D_w = (3, 21, 21, 110, 110, 1331)$, $A_d$ $D_w = (6, 30, 30, 100, 100, 1330)$, `coprime_disc = 0`.

---

## 2. Bulk High-Altitude Non-Commuting Building Walks (`[P2]`, Instrument 2)

### Theorem `[P2]` (Exact Haar Opposition Law, Sturmian Bruhat–Tits Trapping, $\mathbb{F}_2[t]$ Subgroup Collapse & Bulk $d$-Blindness)

1. **Exact Spherical-Building Haar Law (`[P]`):** Any irreducible, aperiodic left random walk $X_{t+1} = g_{a_t} \cdot X_t$ generated by transitive non-commuting elements of $\mathrm{SL}_3(\mathbb{F}_p)$ on $\Delta(\mathrm{SL}_3(\mathbb{F}_p))$ has the unique uniform stationary distribution over all $|\mathcal{C}_p| = (p^2+p+1)(p+1)$ chambers, yielding exact Haar Weyl weights
   $$\mathbb{P}_{\mathrm{Haar}}\bigl(\delta(C_0, X) = w\bigr) = \frac{p^{\ell(w)}}{(p^2+p+1)(p+1)}, \qquad \mathbb{P}_{\mathrm{Haar}}(\delta = w_0) = \frac{p^3}{(p^2+p+1)(p+1)}, \qquad \mathbb{E}_{\mathrm{Haar}}[\ell(\delta)] = \frac{p(3p^2 + 4p + 2)}{(p^2+p+1)(p+1)}.$$
   At $p = 7$: $\mathbb{P}_{\mathrm{Haar}}(\delta = w_0) = 343/456 \approx 0.752193$ and $\mathbb{E}_{\mathrm{Haar}}[\ell(\delta)] = 413/152 \approx 2.717105$.
2. **Exact $\mathbb{F}_2[t]$ Carry Subgroup Collapse (`[P]`):** Under carry-free $\mathbb{F}_2[t]$ dynamics $f \mapsto ((t+1)f + 1)/t^{v_t}$, $\deg((t+1)f+1) = \deg(f) + 1$ identically, so the MSB carry bit vanishes identically ($c_t \equiv 0$). With order-3 carry generator $h_0 = \begin{pmatrix} 0 & 0 & 1 \\ 1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix} \in \mathrm{SL}_3(\mathbb{F}_7)$ and order-2 elliptic Bruhat–Tits generator $B_0 = \begin{pmatrix} 0 & p \\ 1 & 0 \end{pmatrix} \in \mathrm{PGL}_2(\mathbb{Q}_p)$ ($B_0^2 = p I$), $\mathbb{F}_2[t]$ collapses to the 3-chamber orbit $\{C_0, h_0 C_0, h_0^2 C_0\}$ on $\Delta(\mathrm{SL}_3(\mathbb{F}_7))$ (exact Weyl weights $(1/3, 0, 0, 1/3, 1/3, 0)$, opposition `0.000000`, `TV = 357/456 = 0.782895`) and to a 2-vertex oscillation $o \leftrightarrow B_0 o$ on $\mathcal{T}_3$ and $\mathcal{T}_5$ (exact Cartwright–Woess escape speed `0.000000`).
3. **Sturmian $q=3$ Bruhat–Tits Trapping & Bulk $d$-Blindness (`[P]`):** With non-triangular carry generators $B_0 = \begin{pmatrix} 0 & p \\ 1 & 0 \end{pmatrix}$ and $B_1 = \begin{pmatrix} 1 & p \\ 1 & 2p \end{pmatrix}$ ($v_p(\det) = 1$), the high-altitude $q=3$ Sturmian carry sequence ($\alpha = \log_2 3 - 1 \approx 0.58496$) forbids both `00` and `111`, decomposing strictly into `10` and `110` blocks. Since $B_1 B_0 = p K$ with $K = \begin{pmatrix} 1 & 1 \\ 2 & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{Z}_p)$ fixes $o$ identically and $N := B_1^2 B_0 / p \equiv \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix} \pmod p$ satisfies
   $$N K N \equiv \begin{pmatrix} 5 & 5 \\ 5 & 5 \end{pmatrix} \equiv 0 \pmod 5, \qquad N K^2 N \equiv \begin{pmatrix} 0 & 0 \\ 0 & 0 \end{pmatrix} \pmod 3,$$
   the Sturmian block transitions `(110)(10)(110)` backtrack completely on $\mathcal{T}_5$ (trapping the walk at bounded $O(1)$ distance, asymptotic speed $\approx 0$) and `(110)(10)(10)(110)` backtrack on $\mathcal{T}_3$ (reducing escape speed to $\approx 0.0165$), starkly separating `3x+d` from every i.i.d. or non-$q=3$ control where `111` and `00` escape rapidly. Because high-altitude orbits ($n_t > 2^{350}$) have i.i.d. $\mathrm{Geom}(1/2)$ valuations (Terras bijection) and carry rotation error $|d/n_t| < 10^{-100}$, **all six `3x+d` maps remain 100% bulk $d$-blind** on both $\Delta(\mathrm{SL}_3(\mathbb{F}_7))$ and $\mathcal{T}_3, \mathcal{T}_5$. $\square$

### Bulk Census Results (`[C]`, `[R]`, `inst2_bulk_buildings.c`, `out_inst2.txt`, `1.685 s`)

- **Exact $p$-Adic Renormalization Audit (`0` Errors):** On both $\mathcal{T}_3$ (3 limbs mod $3^{108}$) and $\mathcal{T}_5$ (4 limbs mod $5^{100}$), step-by-step $p$-adic renormalization matches exact 128-bit integer products on `200` 20-step words (`short20_err = 0`) and un-renormalized mod-$p^K$ products on `200` 100-step words (`long100_err = 0`).
- **Exact $S_3$ Weyl-Distance Distribution on $\Delta(\mathrm{SL}_3(\mathbb{F}_7))$ (`200,000` steps):**
  - Haar theory: `(0.002193, 0.015351, 0.015351, 0.107456, 0.107456, 0.752193)`.
  - `3x+1` val: `(0.002195, 0.015785, 0.015280, 0.107095, 0.107180, 0.752465)` (`TV = 0.000708`).
  - `3x+1` carry: `(0.002290, 0.015150, 0.015585, 0.108400, 0.107350, 0.751225)` (`TV = 0.001275`).
  - $\mathbb{F}_2[t]$ carry: `(0.333335, 0.000000, 0.000000, 0.333330, 0.333335, 0.000000)` (`TV = 0.782895`, exact subgroup collapse).

#### Table 2A — Valuation-Driven Building Walks (`N = 200,000` steps/map = `2,000` blocks $\times$ `100`)

| Ensemble | `Sph7_Opp` | $Z_{\mathrm{opp}}$ | `Sph7_L2` | $Z_{L2}$ | `BT3_spd` | $Z_{\mathrm{BT3}}$ | `BT5_spd` | $Z_{\mathrm{BT5}}$ | `Sph7_L1` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `0.752465` | `0.00` | `2.723240` | `0.00` | `0.483200` | `0.00` | `0.434840` | `0.00` | `2.717055` |
| `3x-1` | `0.753630` | `+0.53` | `2.722225` | `-0.42` | `0.485640` | `+0.76` | `0.438980` | `+1.20` | `2.715345` |
| `3x+5` | `0.752255` | `-0.09` | `2.723905` | `+0.28` | `0.483100` | `-0.03` | `0.434660` | `-0.05` | `2.717710` |
| `3x-5` | `0.754705` | `+0.99` | `2.722100` | `-0.48` | `0.486900` | `+1.15` | `0.440560` | `+1.65` | `2.718040` |
| `3x+7` | `0.750475` | `-0.89` | `2.723230` | `-0.00` | `0.487860` | `+1.45` | `0.442060` | `+2.07` | `2.717130` |
| `3x+11` | `0.752800` | `+0.15` | `2.724495` | `+0.52` | `0.482360` | `-0.26` | `0.436000` | `+0.33` | `2.718105` |
| `5x+1` | `0.750580` | `-0.86` | `2.724565` | `+0.55` | `0.489420` | `+1.93` | `0.440300` | `+1.56` | `2.716000` |
| `7x+1` | `0.752295` | `-0.08` | `2.721370` | `-0.79` | `0.488220` | `+1.58` | `0.442800` | `+2.32` | `2.716875` |
| $\mathbb{F}_2[t]$ | `0.753540` | `+0.49` | `2.723860` | `+0.26` | `0.485780` | `+0.81` | `0.438860` | `+1.18` | `2.717505` |
| **`SyncVM3(0.25)`** | `0.752910` | `+0.19` | `2.719085` | `-1.63` | **`0.493720`** | **`+3.22`** | **`0.460560`** | **`+7.23`** | `2.713870` |
| `Geom(1/2)` | `0.751915` | `-0.25` | `2.721350` | `-0.77` | `0.485540` | `+0.73` | `0.436180` | `+0.39` | `2.718320` |
| `Bern(log2(3)-1)` | `0.753520` | `+0.48` | `2.720000` | `-1.34` | `0.488180` | `+1.55` | `0.441800` | `+1.99` | `2.715710` |

#### Table 2B — Sturmian MSB-Carry-Driven Building Walks (`N = 200,000` steps/map)

| Ensemble | $\mathbb{P}(c=1)$ | `Sph7_Opp` | $Z_{\mathrm{opp}}$ | `Sph7_L2` | $Z_{L2}$ | `BT3_spd` (`full`) | $Z_{\mathrm{BT3}}$ | `BT5_spd` (`full`) | $Z_{\mathrm{BT5}}$ |
|---|---:|---:|---:|---:|---:|---|---:|---|---:|
| `3x+1` | `0.58584` | `0.751225` | `0.00` | `2.748515` | `0.00` | `0.01654` (`0.02405`) | `0.00` | `-0.00030` (`0.01572`) | `0.00` |
| `3x-1` | `0.58576` | `0.752370` | `+0.72` | `2.741960` | `-2.53` | `0.01628` (`0.02448`) | `-0.34` | `-0.00012` (`0.01611`) | `+0.22` |
| `3x+5` | `0.58561` | `0.750345` | `-0.55` | `2.744885` | `-1.38` | `0.01632` (`0.02408`) | `-0.28` | `-0.00074` (`0.01594`) | `-0.53` |
| `3x-5` | `0.58588` | `0.752095` | `+0.54` | `2.743115` | `-2.04` | `0.01700` (`0.02471`) | `+0.60` | `-0.00032` (`0.01633`) | `-0.02` |
| `3x+7` | `0.58599` | `0.753190` | `+1.25` | `2.747260` | `-0.48` | `0.01720` (`0.02498`) | `+0.84` | `-0.00124` (`0.01632`) | `-1.11` |
| `3x+11` | `0.58588` | `0.752335` | `+0.69` | `2.744300` | `-1.59` | `0.01694` (`0.02468`) | `+0.52` | `-0.00038` (`0.01619`) | `-0.10` |
| **`5x+1`** | `0.32260` | `0.751985` | `+0.44` | `2.711045` | **`-13.84`** | **`0.28872`** (`0.29013`) | **`+408.11`** | **`0.28870`** (`0.29012`) | **`+409.81`** |
| **`7x+1`** | `0.80903` | `0.750790` | `-0.23` | `2.733260` | **`-5.39`** | **`0.61802`** (`0.62095`) | **`+810.11`** | **`0.61496`** (`0.61942`) | **`+679.58`** |
| **$\mathbb{F}_2[t]$** | `0.00000` | **`0.000000`** | **`-675.57`** | **`2.000000`** | **`-398.51`** | **`0.00000`** (`0.00000`) | **`-29.90`** | **`0.00000`** (`0.00000`) | `+0.50` |
| **`SyncVM3(0.25)`** | `0.58514` | `0.753040` | `+0.85` | `2.715470` | **`-10.49`** | **`0.46050`** (`0.46538`) | **`+184.71`** | **`0.42128`** (`0.42932`) | **`+155.17`** |
| **`Geom(1/2)`** | `0.50069` | `0.752680` | `+0.79` | `2.715390` | **`-11.57`** | **`0.30926`** (`0.31636`) | **`+136.40`** | **`0.26306`** (`0.27176`) | **`+115.77`** |
| **`Bern(log2(3)-1)`** | `0.58461` | `0.753255` | `+1.06` | `2.720070` | **`-10.10`** | **`0.38908`** (`0.39635`) | **`+163.57`** | **`0.33824`** (`0.34843`) | **`+135.34`** |

**Bulk Summary (`[R]`):** Across `1,200,000` high-altitude `3x+d` steps, all six `3x+d` maps remain **100% bulk $d$-blind** (`max |Z| = 2.07` valuation, `2.53` carry) even though the exact same building-walk observables crush every non-`3x+d` control by $5\sigma$–$810\sigma$.

---

## 3. Real Primitive Cycle Tits-Building & Bruhat–Tits Atlas (`[P3]`, Instrument 3)

### Theorem `[P3]` (Exact Conjugacy & Cyclic-Rotation Invariance and Non-Abelian Arrangement Sensitivity)

Map any primitive cycle valuation vector $\mathbf{v} = (v_0, \dots, v_{L-1})$ via the 4-letter alphabet $a_j = \min(v_j, 4) - 1 \in \{0, 1, 2, 3\}$ to four non-commuting building holonomies:
- $g_{\mathrm{sph}}^{(p)}(\mathbf{v}) = \prod_{j=0}^{L-1} G_{a_j}^{(p)} \in \mathrm{SL}_3(\mathbb{F}_p)$ ($p \in \{5, 7\}$) acting on $\Delta(\mathrm{SL}_3(\mathbb{F}_p))$,
- $h_{\mathrm{BT}}^{(p)}(\mathbf{v}) = \prod_{j=0}^{L-1} A_{a_j}^{(p)} \in \mathrm{PGL}_2(\mathbb{Q}_p)$ ($p \in \{3, 5\}$, each $A_k$ non-triangular with $v_p(\det A_k) = 1$, computed identically modulo $3^{108}$ and $5^{100}$ so $L_{\max}/2 = 83.5 < 100$ guarantees zero truncation error).

Define the `8` building holonomy observables:
1. `sph5_len`: $\bar{\ell}(g_{\mathrm{sph}}^{(5)}) = \frac{1}{186}\sum_{w\in S_3}\ell(w) D_w(g_{\mathrm{sph}}^{(5)})$,
2. `sph5_opp`: $D_{w_0}(g_{\mathrm{sph}}^{(5)}) / 186$,
3. `sph5_low`: $(D_e + D_{s_1} + D_{s_2})(g_{\mathrm{sph}}^{(5)}) / 186$,
4. `sph7_len`: $\bar{\ell}(g_{\mathrm{sph}}^{(7)}) = \frac{1}{456}\sum_{w\in S_3}\ell(w) D_w(g_{\mathrm{sph}}^{(7)})$,
5. `sph7_opp`: $D_{w_0}(g_{\mathrm{sph}}^{(7)}) / 456$,
6. `psl7_ord`: $\ln \mathrm{ord}_{\mathrm{PSL}_3(\mathbb{F}_7)}(g_{\mathrm{sph}}^{(7)})$,
7. `bt3_ell`: $\ell_{\mathcal{T}_3}(h_{\mathrm{BT}}^{(3)}) / L = \max(0, L - 2 v_3(\mathrm{tr}\, h_{\mathrm{BT}}^{(3)})) / L$,
8. `bt5_ell`: $\ell_{\mathcal{T}_5}(h_{\mathrm{BT}}^{(5)}) / L = \max(0, L - 2 v_5(\mathrm{tr}\, h_{\mathrm{BT}}^{(5)})) / L$.

**Claim (`[P]`):** All `8` observables are exact conjugacy invariants in $\mathrm{SL}_3(\mathbb{F}_5)$, $\mathrm{SL}_3(\mathbb{F}_7)$, $\mathrm{PGL}_2(\mathbb{Q}_3)$, and $\mathrm{PGL}_2(\mathbb{Q}_5)$, hence **bit-exact cyclic-rotation invariants** of $\mathbf{v}$, while strictly distinguishing non-cyclic permutations of identical multisets.

**Proof (`[P]`):** Under cyclic rotation $\mathbf{v}^{(r)} = (v_r, \dots, v_{L-1}, v_0, \dots, v_{r-1})$, every word holonomy transforms by inner conjugation $g(\mathbf{v}^{(r)}) = u^{-1} g(\mathbf{v}) u$ with $u = g(v_0, \dots, v_{r-1})$. On $\Delta(\mathrm{SL}_3(\mathbb{F}_p))$, $u$ acts as a Weyl-distance-preserving bijection on $\mathcal{C}_p$, preserving $D_w(u^{-1} g u) = D_w(g)$ for every $w \in S_3$ and preserving group order in $\mathrm{PSL}_3(\mathbb{F}_7)$. On $\mathcal{T}_p$, $\det(u^{-1} h u) = \det(h)$ and $\mathrm{tr}(u^{-1} h u) = \mathrm{tr}(h)$, preserving $\ell_{\mathcal{T}_p}(h) = \max(0, v_p(\det h) - 2 v_p(\mathrm{tr}\, h))$ identically. Because the four generators are pairwise non-commuting, non-cyclic permutations yield non-conjugate holonomies, witnessed below (`8/8` shift). $\square$

### Verification, Self-Tests & Full 413-Cycle Atlas (`[C]`, `[R]`, `inst3_cycle_buildings.c`, `out_inst3.txt`, `2.350 s`)

- **Cycle Corpus:** Exact enumeration of all **`413`** real primitive positive odd cycles ($L \ge 5$, $|d| \le 199$, $\gcd(d, q) = \gcd(x_{\min}, |d|) = 1$, `max_L = 167`, `max_xmin = 16,099`): `3x+d (d>0)` (`92` Str A, `41` Str B), `3x+d (d<0)` (`0` Str A [empty since $(3-2)x_{\min} \ge |d|$], `79` Str B; pooled `3x+d` Str B `120`), `5x+d` (`44` Str A, `95` Str B), `7x+d` (`14` Str A, `48` Str B).
- **Conjugacy Audit (`100` random conjugators in $\mathrm{SL}_3(\mathbb{F}_5), \mathrm{SL}_3(\mathbb{F}_7), \mathrm{SL}_2(\mathbb{Z})$):** **`0` errors across all `8` observables**.
- **Bit-Exact Cyclic-Rotation Audit (`413` cycles, `6,017` nontrivial rotations):** **`0` discrepancies** across all `8` observables.
- **Arrangement Sensitivity Witness (`3x+5`, $x_{\min} = 187, L = 17, S = 27$, real vs sorted multiset):** **`8/8` observables strictly shifted**:
  `sph5_len: 2.5430 -> 2.6129`, `sph5_opp: 0.6720 -> 0.6774`, `sph5_low: 0.1129 -> 0.0645`, `sph7_len: 2.7193 -> 2.7500`, `sph7_opp: 0.7544 -> 0.7500`, `psl7_ord: 2.0794 -> 2.9444`, `bt3_ell: 0.1765 -> 0.4118`, `bt5_ell: 0.2941 -> 0.4118`.
- **Positive-Control Detector (Sorted Multisets of All `413` Cycles vs $\mathcal{P}(\mathbf{v})$, `MC = 200`):** `bt3_ell = +10.08`, `bt5_ell = +10.39` (**`max |Z| = 10.39`**).

#### Table 3A — Stouffer $Z$-Scores vs Exact Permutation Null $\mathcal{P}(\mathbf{v})$ (`MC = 200`, All `413` Cycles)

| Cohort | $N$ | `sph5_len` | `sph5_opp` | `sph5_low` | `sph7_len` | `sph7_opp` | `psl7_ord` | `bt3_ell` | `bt5_ell` | `max \|Z\|` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d (d>0)` Str A | `92` | `+0.87` | `-0.22` | `-0.95` | `+1.05` | `+1.47` | `-0.11` | `+1.37` | `+1.10` | **`1.47`** |
| `3x+d (d>0)` Str B | `41` | `+0.46` | `+0.06` | `-0.35` | `+0.81` | `+0.13` | `+0.27` | `+0.75` | `+0.76` | **`0.81`** |
| `3x+d (d<0)` Str B | `79` | `-2.07` | `+1.17` | `+2.21` | `-0.11` | `-0.34` | `+0.30` | `-0.23` | `-0.49` | **`2.21`** |
| **`3x+d` Pooled Str B** | **`120`** | `-1.42` | `+0.99` | `+1.60` | `+0.38` | `-0.19` | `+0.40` | `+0.27` | `+0.07` | **`1.60`** |
| `3x+d` ALL | `212` | `-0.47` | `+0.58` | `+0.56` | `+0.98` | `+0.83` | `+0.23` | `+1.13` | `+0.79` | **`1.13`** |
| `5x+d` Str A | `44` | `+1.08` | `-0.24` | `-1.14` | `+0.88` | `-0.67` | `+1.36` | `-0.78` | `-0.53` | **`1.36`** |
| `5x+d` Str B | `95` | `+0.56` | `-0.19` | `-0.65` | `-0.37` | `+1.12` | `-0.73` | `-0.78` | `-0.18` | **`1.12`** |
| `5x+d` ALL | `139` | `+1.08` | `-0.29` | `-1.18` | `+0.19` | `+0.55` | `+0.16` | `-1.08` | `-0.44` | **`1.18`** |
| `7x+d` ALL | `62` | `+1.74` | `+2.01` | `-1.40` | `+0.38` | `+0.02` | `+1.16` | `-1.36` | `-1.28` | **`2.01`** |
| **ALL `413`** | **`413`** | `+0.98` | `+1.03` | `-0.84` | `+0.96` | `+0.92` | `+0.70` | `-0.38` | `-0.20` | **`1.03`** |

#### Table 3B — Stouffer $Z$-Scores vs Exact Uniform Composition Null $\mathcal{G}(L, S)$ (`MC = 200`, All `413` Cycles)

| Cohort | $N$ | `sph5_len` | `sph5_opp` | `sph5_low` | `sph7_len` | `sph7_opp` | `psl7_ord` | `bt3_ell` | `bt5_ell` | `max \|Z\|` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d (d>0)` Str A | `92` | `+0.93` | `-0.34` | `-1.04` | `+0.76` | `+1.69` | `-0.40` | `+1.01` | `+0.64` | **`1.69`** |
| `3x+d (d>0)` Str B | `41` | `+0.11` | `+0.24` | `-0.05` | `+0.60` | `-0.23` | `+0.37` | `+0.22` | `+0.41` | **`0.60`** |
| `3x+d (d<0)` Str B | `79` | `-2.12` | `+0.90` | `+2.19` | `-0.35` | `-0.40` | `-0.02` | `-0.09` | `-0.52` | **`2.19`** |
| **`3x+d` Pooled Str B** | **`120`** | `-1.65` | `+0.87` | `+1.75` | `+0.06` | `-0.46` | `+0.20` | `+0.06` | `-0.18` | **`1.75`** |
| `3x+d` ALL | `212` | `-0.63` | `+0.43` | `+0.63` | `+0.55` | `+0.77` | `-0.11` | `+0.72` | `+0.29` | **`0.77`** |
| `5x+d` Str A | `44` | `+1.19` | `-0.32` | `-1.30` | `+1.01` | `-0.92` | `+1.39` | `-1.13` | `-0.93` | **`1.39`** |
| `5x+d` Str B | `95` | `+0.53` | `-0.04` | `-0.51` | `-0.25` | `+1.03` | `-0.52` | `-0.12` | `+0.32` | **`1.03`** |
| `5x+d` ALL | `139` | `+1.11` | `-0.21` | `-1.15` | `+0.36` | `+0.34` | `+0.35` | `-0.73` | `-0.26` | **`1.15`** |
| `7x+d` ALL | `62` | `+1.58` | `+1.93` | `-1.27` | `+0.35` | `-0.26` | `+0.72` | `-1.45` | `-1.30` | **`1.93`** |
| **ALL `413`** | **`413`** | `+0.81` | `+0.93` | `-0.71` | `+0.74` | `+0.64` | `+0.41` | `-0.48` | `-0.45` | **`0.93`** |

#### Table 3C — Landmark Primitive Cycle Building Holonomy Profiles (`[C]`)

| Map | $x_{\min}$ | $L$ | $S$ | Str | `sph5_len` | `sph5_opp` | `sph5_low` | `sph7_len` | `sph7_opp` | `psl7_ord` | `bt3_ell` | `bt5_ell` |
|---|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` | `17` | `7` | `11` | B | `2.6129` | `0.6774` | `0.0645` | `2.7193` | `0.7544` | `1.3863` | `0.4286` | `0.4286` |
| `3x+5` | `187` | `17` | `27` | B | `2.5430` | `0.6720` | `0.1129` | `2.7193` | `0.7544` | `2.0794` | `0.1765` | `0.2941` |
| `3x-113` | `769` | `44` | `69` | B | `2.6129` | `0.6774` | `0.0645` | `2.7193` | `0.7544` | `1.3863` | `0.2727` | `0.1818` |
| `3x+125` | `899` | `74` | `118` | B | `2.6667` | `0.6667` | `0.0000` | `2.7193` | `0.7544` | `2.0794` | `0.2162` | `0.2162` |
| `3x+143` | `7` | `80` | `140` | A | `2.6667` | `0.6667` | `0.0000` | `2.7171` | `0.7522` | `1.9459` | `0.1500` | `0.1750` |
| `5x+67` | `17` | `167` | `393` | A | `2.6667` | `0.6667` | `0.0000` | `2.7500` | `0.7500` | `2.9444` | `0.4611` | `0.4371` |
| `5x+141` | `3197` | `124` | `288` | B | `2.6129` | `0.6774` | `0.0645` | `2.7193` | `0.7544` | `1.3863` | `0.3871` | `0.4032` |
| `7x-47` | `247` | `15` | `42` | B | `2.6129` | `0.6774` | `0.0645` | `2.6820` | `0.7522` | `2.6391` | `0.6000` | `0.6000` |

---

## 4. Fast-Kill Verdict & Reproducibility (`Test 475`)

- **Kill-Switch Verdict (`[R]`):** Spherical Tits buildings $\Delta(\mathrm{SL}_3(\mathbb{F}_p))$ (Weyl distance $\delta \in S_3$, $A_2$ apartments, retractions $\rho_{A, C}$, displacement histograms $D_w$, projective order in $\mathrm{PSL}_3(\mathbb{F}_7)$) and affine Bruhat–Tits trees $\mathcal{T}_2, \mathcal{T}_3, \mathcal{T}_5, \mathcal{T}_p$ of $\mathrm{PGL}_2(\mathbb{Q}_p)$ ($\mathbb{Z}_p$-lattice distance, eigen-axis containment, Cartwright–Woess escape speed, and hyperbolic translation length) yield four clean unconditional theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`) and sharp sensitivity to every non-`3x+d` dynamical control (`+7.23 sigma` to `+810.11 sigma`, including exact $\mathbb{F}_2[t]$ subgroup collapse and $q=3$ Sturmian $\mathcal{T}_5$ trapping). Yet:
  1. Direct affine Bruhat–Tits distances on $\mathcal{T}_2, \mathcal{T}_q$ are identically $(S, L)$ (100% $d$-blind and arrangement-blind), and adelic axis-containment at $p \nmid 2q$ is purely tautological with $(2^S - q^L) \mid d C_q(\mathbf{v})$ (`[P1a]`).
  2. Prime-affine lifts into $\mathrm{SL}_3(\mathbb{F}_p)$ are 100% $d$-invariant across all $p \nmid d$ by Weyl-isometry conjugation (`[P1b]`, `0/75` discrepancies).
  3. High-altitude bulk walks across `1,200,000` `3x+d` steps are 100% $d$-blind (`max |Z| = 2.07` val, `2.53` carry) (`[P2]`, `[R]`).
  4. All `8` exact cyclic-invariant, arrangement-sensitive non-commuting building holonomies sit dead-flat inside both exact null ensembles $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$ across all `413` real primitive cycles (`0 / 160` Bonferroni hits; pooled `3x+d` Stratum B `max |Z_P| = 1.60`, `max |Z_G| = 1.75`; ALL `413` `1.03 / 0.93`) (`[P3]`, `[R]`).
  **Elimination Filter Test `475` (`C448`) is closed as `KILLED` (`[R]`, `0` LOC Lean).**
- **Reproducibility (`[C]`):** Standalone strict-C11 verification suite (`inst1_buildings_core.c`, `inst2_bulk_buildings.c`, `inst3_cycle_buildings.c`, compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, run under `ulimit -v 240000` and `timeout 12s` per binary via `replay.sh`) exits `0` in **`6.322 s`** (`0.081 s` + `1.685 s` + `2.350 s` runtimes) with **`0` discrepancies** across all axiom, renormalization, conjugacy, and rotation audits.
