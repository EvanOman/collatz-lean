# Wave 166B — Continent 331 (Zero Forcing $Z, Z_+$, Propagation Time, Throttling, $r$-Neighbor Bootstrap Percolation & $k$-Core Degeneracy) & Continent 332 (Oriented Matroids, Exact Rank-3 & Rank-4 Chirotopes, Zaslavsky Tope Lattices, Sylvester–Gallai Lines & Exact Bivariate Tutte $T_G(x, y)$)

> **Continents `C331–C332`** · **Elimination Filter Tests `358–359`** · **Candidate Dossier `#132`** · **0 LOC Lean** (fast-kill exact C11 verification per `docs/METHODOLOGY.md`)
> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters**, paired with the universal unit-interval $Z = Z_+$ theorem & sharp refutation of $Z(G_{\mathrm{oct}}) = \omega - 1$ ($Z$ vs $\operatorname{dgon}$ incomparability), exact Schreier $\operatorname{FVS} = \lceil(p-3)/3\rceil$ & Quadratic-Reciprocity percolation law, exact Zaslavsky–Harding tope identity, universal MSB Terras bridge theorem $c(G_{\mathrm{inv}}(\widetilde{Q}_k)) \equiv 0$, and exact asymptotic Rank-4 coplanarity explosion `559/3675 = 15.211%` (`[P]/[C]/[R]/[H]`).

---

## Executive Synthesis

- **Continent 331 (`Test 358` — Zero Forcing $Z, Z_+$, Bootstrap Percolation & $k$-Core Degeneracy):**
  - Proves **Universal Unit-Interval $Z(G) = Z_+(G)$ Collapse** (`0/8,595` + `0/21,658` exhaustive $n\le 11$ exceptions) while **refuting** $Z(G_{\mathrm{oct}}) = \omega - 1$ (`49.02%` of connected 512-bit windows, climbing to `77–100%` at $N=16$, and `20.36%` of real-cycle $G_{\mathrm{oct}}$!) and proving **$Z$ and $\operatorname{dgon}$ are strictly incomparable** on unit-interval graphs ($P_n^2$: $Z < \operatorname{dgon}$ vs $T_k$: $\operatorname{dgon} < Z$).
  - Proves $(\deg-1)$-bootstrap = $\operatorname{FVS}$, proves exact $\Delta \le 4$ Tight-Vertex Forest characterization of $m(G, 3)$ and exact Schreier $\operatorname{FVS}(\mathcal{G}_p) = \lceil(p-3)/3\rceil$ across `30/30` non-degenerate graphs $p=7..23$, proves the **Quadratic-Reciprocity Percolation Law** (`0/72` violations when $(2/p)=+1$, vs `6/6 = 100%` percolation at `50.5%` density when $(2/p)=-1, (-d(q-2)/p)=+1$ — `27.7` pts below random $p_c=0.782$), and refutes cograph/permutation $Z=Z_+$ collapse (`MSB 7x+1` $k=5$: `23 > 21`).
- **Continent 332 (`Test 359` — Oriented Matroids, Exact Rank-3 & Rank-4 Chirotopes, Zaslavsky Topes & Bivariate Tutte $T_G(x, y)$):**
  - Proves and five-way certifies (`0` errors across `1,841,920` Grassmann–Plücker checks & `19,708,500` orbit chirotopes) the exact Zaslavsky–Harding tope identity, LSB Terras sign-flip chirotope reversal (`0/178,784` mismatches) while **refuting** MSB collinearity explosion (**LSB tope deficit strictly exceeds MSB on `32/32` pairs**), and the **Universal MSB Terras Bridge Theorem** ($c(G_{\mathrm{inv}}(\widetilde{Q}_k)) \equiv 0$ for all odd $(q,d)$ and $k \ge r_0$; at $k=4$ LSB, `3x+1` [$a/c = 2.796$] is the sole primal-biased survivor).
  - Proves exact Rank-3 Haar ray-fan collinearity `1/7 = 14.286%` and **exact Rank-4 plane-pencil + skew-line coplanarity explosion `559/3675 = 15.211%`** (certified with `2,974,381` exact 1920-bit BigInt fallbacks, `0` errors), discovers `5` small-integer transverse R3 triples on real cycles (`3x+79`: `(25,77),(67,35),(91,11)` on $x+y=102$), and certifies all `72/72` balanced ($a=c$) $K\le 12$ cycle graphs are strictly Tutte self-dual.

---

# Wave 166B-A — Continent 331 (Elimination Filter Test 358): Zero Forcing ($Z, Z_+, \operatorname{pt}, \operatorname{th}$ & AIM Minimum Rank), $r$-Neighbor Bootstrap Percolation ($m(G,r)$, Feedback-Vertex Duality & Quadratic-Reciprocity Thresholds), & $k$-Core Degeneracy Peeling on Collatz Graphs

> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters (`[H]`)**, paired with **5 exact proved combinatorial / number-theoretic theorems (`[P]`)**, **2 sharp structural refutations (`[R]`)**, exact zero-heuristic bitmask-DP and branch-and-bound certificates across `11` canonical/counterexample benchmarks, `35` Collatz Schreier graphs ($p = 5..23$, plus `2,000`-trial critical thresholds & arithmetic-subset percolation through $p = 101$), `40` Terras LSB/MSB graphs ($k = 3, 4$ + exact dyadic-shell $k = 5$), `2,054` exhaustive connected unit-interval graphs ($n = 3..9$, extended to `23,712` through $n = 11$), `4,900` 512-bit Collatz & matched geometric random-walk orbit windows ($N = 8, 10, 12, 16$), and all `404 + 3 = 407` real primitive cycles plus `2,020` matched $(K, S)$ rational cycle bridges (`[C]`).  
> **Status:** **CLOSED (100% mapped — Continent 331).** First systematic investigation of standard zero forcing $Z(G)$, positive-semidefinite zero forcing $Z_+(G)$, minimum propagation time $\operatorname{pt}(G)$, throttling $\operatorname{th}(G)$, induced path cover $P(G)$, AIM spectral minimum-rank bounds, uniform $r$-neighbor bootstrap percolation $m(G, r)$, heterogeneous $(\deg(v)-1)$-bootstrap / feedback-vertex-set duality, quadratic-reciprocity arithmetic percolation, and Matula–Beck $k$-core degeneracy peeling $\delta^*(G)$ on Collatz graphs.  
> **Reproducibility:** Four zero-warning C11 programs (`p1_zero_forcing_psd_throttling.c`, `p2_bootstrap_percolation_fvs.c`, `p3_orbit_zf_vs_gonality_kcore.c`, `p4_404_cycles_zf_bootstrap.c`) compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and executed via `replay.sh` under `ulimit -v 240000` and `timeout 12s`: **4/4 PASS (`EXIT 0`) in `11.48 s` total (`0` errors, `0` overflows, `0 LOC` Lean).**

---

## Executive Summary of Proved Theorems, Refutations & Certificates

| ID | Discovery / Structural Result | Tag | Core Statement & Exact Machine-Checked Verification |
|---|---|---|---|
| **T1** | **Universal Unit-Interval $Z(G) = Z_+(G)$ Collapse Theorem** | `[P]+[C]` | On every unit-interval (proper interval) graph $G$ — hence every Collatz octave-overlap graph $G_{\mathrm{oct}}(\mathbf{x})$ — **$Z(G) = Z_+(G)$ identically**. Proof via $K_{1,3}$-freeness (every PSD forcing tree is an induced path), umbrella monotonicity, and a $K_4$ chronological-forcing obstruction showing the left endpoints of the PSD forcing paths form a standard zero forcing set. Certified with **`0 / 8,595` exceptions** in the 4-stage suite (`2,054` exhaustive connected UI $n \le 9$ + `4,900` 512-bit windows + `291` real cycles + `1,350` bridges; also `0 / 21,658` on exhaustive $n = 10, 11$). |
| **T2** | **Universal $(\deg-1)$-Bootstrap / Feedback-Vertex-Set Duality** | `[P]+[C]` | On **every** finite simple graph $G$, heterogeneous bootstrap percolation with vertex thresholds $r(v) = \deg(v) - 1$ is identical to 2-core leaf-peeling on $G - S$, forcing **$m_{\deg-1}(G) = \operatorname{FVS}(G) = n - \alpha_{\mathrm{forest}}(G)$** identically (`0 / 68` cross-check errors across benchmarks, Schreier $p \le 19$, and Terras $k = 3, 4$). On any $d$-regular graph, $m(G, d-1) = \operatorname{FVS}(G)$ and $m(G, d) = \tau(G) = n - \alpha(G)$. |
| **T3** | **Exact $\Delta \le 4$ Tight-Vertex Forest Theorem for $m(G, 3)$ & Schreier $(2, 4, p-6)$ Anatomy** | `[P]+[C]` | On any simple graph $G$ with $\Delta(G) \le 4$, a seed set $S \supseteq V_{\le 2}$ percolates under uniform $r = 3$ iff $G - S$ is a **forest in which every tree contains at most one vertex of degree `3`** (`0 / 36` DP vs Tight-Forest errors across benchmarks and Schreier $p \le 19$). For every non-degenerate prime $p \ge 11$ ($p \ge 7$ for `3x±1`), simple $\mathcal{G}_p(q, d)$ has exact edge count `2p - 4` and exact degree profile `(2, 4, p - 6)` (two $r=3$-immune fixed points `0` and `-d/(q-2) mod p`, plus two parallel-edge-collapse pairs), yielding $\operatorname{FVS}(\mathcal{G}_p) \ge \lceil(p-3)/3\rceil$ — **saturated identically** (`2, 3, 4, 5, 6, 7`) across all `30/30` non-degenerate graphs $p = 7..23$ (`3x±1, 3x+5, 5x+1, 7x+1`). |
| **T4** | **Quadratic-Reciprocity Percolation Law on $\mathcal{G}_p(q, d)$** | `[P]+[C]` | Whenever $\left(\frac{2}{p}\right) = +1$ ($p \equiv \pm 1 \pmod 8$), $g_0(x) = 2^{-1} x$ preserves $\mathrm{QNR}_p$, decomposing it into $g_0$-cycles so **neither $\mathrm{QR}_p$, $\mathrm{QR}_p \cup \{0\}$, nor $\mathrm{QNR}_p$ can ever $(\deg-1)$- or $3$-percolate $\mathcal{G}_p(q, d)$** (`0 / 72` violations across `3x+1, 5x+1, 7x+1`, $p = 5..101$). Conversely, uniform $r = 3$ percolation of $\mathrm{QR}_p \cup \{0\}$ requires $\left(\frac{2}{p}\right) = -1$ and $\left(\frac{-d(q-2)}{p}\right) = +1$: for `3x+1` ($p \equiv 5 \pmod 8$) and `5x+1` ($p \equiv 13, 19 \pmod{24}$), **`6/6` (`100%`)** of eligible primes in $[7, 101]$ percolate at `50.5%` density — **`27.7` percentage points below** random $p_c(r=3) \approx 0.782$ at $p = 101$! |
| **T5** | **True-Twin PSD Fort Bound & Real-Cycle $x_{\min}$-Isolation Floor** | `[P]+[C]` | Any clique $T$ of $t$ pairwise true twins ($N[u] = N[v]$) satisfies $|B \cap T| \ge t - 1$ for every PSD zero forcing set $B$, giving $Z(G) \ge Z_+(G) \ge \sum_i (|T_i| - 1)$. On every primitive cycle $C$ rotated to $x_{\min}$, vertex `0` is isolated in $G_{\mathrm{inv}}(\pi_C)$, forcing **$Z_+(G_{\mathrm{inv}}(\pi_C)) \ge \operatorname{tw}(G_{\mathrm{inv}}(\pi_C)) + 1$** (`273/273 = 100%` certified; core $H = G_{\mathrm{inv}} \setminus \{0\}$ still satisfies $Z_+(H) > \operatorname{tw}(H)$ on `182/273 = 66.67%`). |
| **R1** | **Refutation of Unit-Interval $Z(G_{\mathrm{oct}}) = \omega - 1$ Collapse & $Z$ vs $\operatorname{dgon}$ Incomparability** | `[R]+[P]+[C]` | **Refutation `[R]`:** Although $\operatorname{tw}(G_{\mathrm{oct}}) = \operatorname{pw}(G_{\mathrm{oct}}) = \delta^*(G_{\mathrm{oct}}) = \omega - 1$ (`0` errors across all `7,361` tested UI graphs), **$Z(G_{\mathrm{oct}}) = \omega - 1$ fails** on the bowtie $B_5 = G_{\mathrm{oct}}(10,11,18,30,31)$ ($\omega=3, \operatorname{tw}=2, Z=Z_+=3$), 2-connected $K_4 \cup_{K_2} K_4$ ($\omega=4, Z=Z_+=4$), triangle chains $T_k$ ($Z=Z_+=k+1$ vs $\omega-1=2$), **`49.02%` (`449/916`)** of connected 512-bit Collatz $G_{\mathrm{oct}}$ windows (`77–100%` at $N=16$, max `+4`), and **`20.36%` (`34/167`)** of connected $K \le 15$ real-cycle $G_{\mathrm{oct}}$. Moreover, **$Z$ and divisorial gonality $\operatorname{dgon}$ are strictly incomparable on unit-interval graphs**: $P_n^2$ has $Z = 2 < \lfloor(n+1)/2\rfloor = \operatorname{dgon}$ (`+3` by $n=9$; also `K=7` `3x-1` cycle has $Z=3 < 4=\operatorname{dgon}$), whereas $T_k$ has $\operatorname{dgon}(T_k) = k < k + 1 = Z(T_k)$! |
| **R2** | **Refutation of Permutation-Graph & Cograph Zero-Forcing Collapse** | `[R]+[C]` | Unlike $\operatorname{pw} = \operatorname{tw}$ on permutation graphs (`C324`), $G_{\mathrm{inv}}(\pi)$ exhibits frequent strict **$Z > Z_+$** (`7/16` LSB Terras, reaching `+3` on planar `LSB 3x+1` $k=4$; `33–48%` of 512-bit windows; `19.78%` of $K \le 15$ real cycles, max `+4` at `3x+233, K=8`). On MSB Terras cographs, `0/16` at $k=3,4$ have $Z > Z_+$, yet **`MSB 7x+1` at $k = 5$ breaks $Z = Z_+$** (`Z = 23 > 21 = Z_+`, `shell_16`: `tw=4, Z_+=10, Z=12`), while connected cographs $(2K_2) \vee (2K_2)$ (`tw=5, Z_+=6`) and `k=5` MSB `shell_16` (`3x-1, 3x-5, 5x+1, 7x-1`) refute $Z_+ = \operatorname{tw}$! |
| **H1** | **Honest Barrier — Zero Gate-0 Elimination Filters** | `[H]+[C]` | Across `404` real primitive $3x \pm d$ cycles vs `2,020` matched $(K, S)$ rational cycle bridges, all `13/13` zero-forcing, bootstrap-percolation, FVS, and $k$-core metrics are statistically null (**`max |z| = 0.86`**). Likewise, 512-bit Collatz orbit windows match `RW-3x`/`RW-5x` across all forcing and percolation observables. |

---

## 1. Stage 1 — Exact Zero Forcing $Z(G)$, PSD $Z_+(G)$, Propagation Time $\operatorname{pt}$, Throttling $\operatorname{th}$, & AIM Spectral Bounds (`p1_zero_forcing_psd_throttling.c`)

### 1.1 Exact Bitmask-DP Architecture & Canonical Benchmark Certification (`0/11` Errors)

Because both standard and positive-semidefinite (PSD) color-change closures are monotone and confluent, the minimum seed count equals the shortest-path cost from $\emptyset$ to $V$ on the $2^n$-state hypercube with cost-`0` free-force transitions $S \to S \cup \mathrm{step}(S)$ on non-closed states and cost-`+1` seed transitions on closed states. Every graph is cross-checked by independent forward DP, backward residual DP `rem[S]`, and witness closure verification (`0` mismatches). Since `rem[B] == 0` is an exact $O(1)$ indicator of zero-forcing sets, exhaustive evaluation over all $2^n$ subsets (pruned only by the exact chain bound $\operatorname{pt}(G, B) \ge \lceil(n-|B|)/|B|\rceil$) computes **exact** $\operatorname{pt}(G)$, $\operatorname{th}(G)$, $\operatorname{pt}_+(G)$, and $\operatorname{th}_+(G)$ with zero heuristics for all $n \le 19$. Induced path cover $P(G)$ (branch-and-bound memoization), exact treewidth $\operatorname{tw}(G)$, exact dual-prime rational nullity $\operatorname{null}(A)$, and Jacobi eigenvalue multiplicities verify $P(G) \le Z(G)$, $\operatorname{tw}(G) \le Z_+(G) \le Z(G)$, $\max(\operatorname{null}(A), m_{\max}(A), m_{\max}(L)) \le M(G) \le Z(G)$, and extreme PSD multiplicities $pM \le M_+(G) \le Z_+(G)$ with **`0` violations** across all `73` graphs.

**Table 1.1 — Canonical Benchmarks & Minimal Structural Counterexamples (`0 / 11` errors):**

| Graph | $n$ | $m$ | $P$ | $\operatorname{tw}$ | $Z_+$ | $Z$ | $Z-Z_+$ | $Z_+-\operatorname{tw}$ | $\operatorname{pt}$ | $\operatorname{th}$ | $\operatorname{pt}_+$ | $\operatorname{th}_+$ | $\operatorname{null}(A)$ | $m_{\max}(A)$ | $m_{\max}(L)$ | $pM$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $P_6$ | `6` | `5` | `1` | `1` | `1` | `1` | `+0` | `+0` | `5` | `4` | `3` | `3` | `0` | `1` | `1` | `1` |
| $C_6$ | `6` | `6` | `2` | `2` | `2` | `2` | `+0` | `+0` | `2` | `4` | `1` | `3` | `0` | `2` | `2` | `1` |
| $K_5$ | `5` | `10` | `3` | `4` | `4` | `4` | `+0` | `+0` | `1` | `5` | `1` | `5` | `0` | `4` | `4` | `4` |
| $Q_3$ (cube) | `8` | `12` | `2` | `3` | `4` | `4` | `+0` | **`+1`** | `1` | `5` | `1` | `5` | `0` | `3` | `3` | `1` |
| Petersen $P_{10}$ | `10` | `15` | `3` | `4` | `4` | `5` | **`+1`** | `+0` | `1` | `6` | `1` | `5` | `0` | `5` | `5` | `4` |
| $K_{3,3}$ | `6` | `9` | `2` | `3` | `3` | `4` | **`+1`** | `+0` | `1` | `5` | `1` | `4` | `4` | `4` | `4` | `1` |
| Claw $K_{1,3}$ | `4` | `3` | `2` | `1` | `1` | `2` | **`+1`** | `+0` | `2` | `4` | `1` | `2` | `2` | `2` | `2` | `1` |
| $K_{2,3}$ (cograph) | `5` | `6` | `2` | `2` | `2` | `3` | **`+1`** | `+0` | `1` | `4` | `1` | `3` | `3` | `3` | `2` | `1` |
| Bowtie $B_5$ (UI) | `5` | `6` | `3` | `2` | **`3`** | **`3`** | `+0` | **`+1`** | `1` | `4` | `1` | `4` | `0` | `2` | `2` | `1` |
| $K_4 \cup_{K_2} K_4$ (2c-UI) | `6` | `11` | `2` | `3` | **`4`** | **`4`** | `+0` | **`+1`** | `1` | `5` | `1` | `5` | `0` | `3` | `2` | `2` |
| $(2K_2) \vee (2K_2)$ (cog) | `8` | `20` | `3` | `5` | **`6`** | **`6`** | `+0` | **`+1`** | `1` | `7` | `1` | `7` | `0` | `4` | `4` | `1` |

### 1.2 Collatz Schreier Graphs $\mathcal{G}_p(q, d)$ ($p = 5..19$, `30` Graphs)

**Table 1.2 — Exact $P, \operatorname{tw}, Z_+, Z, \operatorname{pt}, \operatorname{th}, \operatorname{pt}_+, \operatorname{th}_+$, & Spectral Multiplicities on Simple $\mathcal{G}_p(q, d)$ (`3x-1` and $p \ge 7$ `3x+5` match `3x+1` with `0` isomorphism errors):**

| Map | $p$ | $m$ | $P$ | $\operatorname{tw}$ | $Z_+$ | $Z$ | $Z-Z_+$ | $Z_+-\operatorname{tw}$ | $\operatorname{pt}$ | $\operatorname{th}$ | $\operatorname{pt}_+$ | $\operatorname{th}_+$ | $\operatorname{null}(A)$ | $m_{\max}(A)/m_{\max}(L)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| `3x+1` | `5` | `5` | `2` | `2` | `2` | `2` | `+0` | `+0` | `2` | `4` | `1` | `3` | `1` | `1 / 1` |
| `3x+5` ($p\mid d$) | `5` | `6` | `3` | `3` | `4` | `4` | `+0` | `+1` | `1` | `5` | `1` | `5` | `1` | `3 / 3` |
| `3x+1` | `7` | `10` | `2` | `2` | `2` | `2` | `+0` | `+0` | `4` | `6` | `2` | `4` | `0` | `1 / 1` |
| `3x+1` | `11` | `18` | `2` | `4` | `4` | `4` | `+0` | `+0` | `3` | `7` | `2` | `6` | `1` | `1 / 1` |
| `3x+1` | `13` | `22` | `2` | `4` | `4` | `4` | `+0` | `+0` | `4` | `8` | `2` | `6` | `0` | `1 / 1` |
| `3x+1` | `17` | `30` | `2` | `5` | `5` | `5` | `+0` | `+0` | `6` | `10` | `2` | `7` | `1` | `1 / 1` |
| `3x+1` | `19` | `34` | `2` | `5` | `5` | `5` | `+0` | `+0` | `7` | **`10`** | `4` | `8` | `0` | `1 / 1` |
| `5x+1` | `5` | `6` | `2` | `2` | `2` | `2` | `+0` | `+0` | `3` | `5` | `1` | `3` | `1` | `1 / 1` |
| `5x+1` | `7` | `8` | `3` | `2` | `3` | `3` | `+0` | **`+1`** | `3` | `6` | `2` | `5` | `0` | `1 / 2` |
| `5x+1` | `11` | `18` | `2` | `4` | `4` | `4` | `+0` | `+0` | `3` | `7` | `2` | `6` | `1` | `1 / 1` |
| `5x+1` | `13` | `22` | `2` | `3` | `4` | `4` | `+0` | **`+1`** | `5` | `8` | `2` | `6` | `1` | `1 / 1` |
| `5x+1` | `17` | `30` | `2` | `5` | `6` | `6` | `+0` | **`+1`** | `4` | `10` | `2` | `8` | `0` | `1 / 1` |
| `5x+1` | `19` | `34` | `3` | `5` | `5` | `6` | **`+1`** | `+0` | `6` | `10` | `3` | `8` | `0` | `1 / 1` |
| `7x+1` | `5` | `7` | `2` | `3` | `3` | `3` | `+0` | `+0` | `1` | `4` | `1` | `4` | `1` | `1 / 1` |
| `7x+1` | `7` | `10` | `3` | `3` | `4` | `4` | `+0` | **`+1`** | `2` | `6` | `1` | `5` | `0` | `3 / 2` |
| `7x+1` | `11` | `18` | `2` | `3` | `4` | `4` | `+0` | **`+1`** | `3` | `7` | `2` | `6` | `0` | `1 / 1` |
| `7x+1` | `13` | `22` | `2` | `4` | `4` | `5` | **`+1`** | `+0` | `3` | `8` | `2` | `6` | `0` | `1 / 1` |
| `7x+1` | `17` | `30` | `2` | `5` | `5` | `5` | `+0` | `+0` | `6` | `10` | `2` | `7` | `1` | `1 / 1` |
| `7x+1` | `19` | `34` | `2` | `5` | `5` | `6` | **`+1`** | `+0` | `5` | `10` | `3` | `8` | `0` | `1 / 1` |

- **Exact `3x±1` Schreier Collapse (`p <= 19`):** All `6/6` non-degenerate `3x+1` (and `3x-1`, `3x+5` for $p \ge 7$) Schreier graphs satisfy **$\operatorname{tw} = Z_+ = Z$** (`2, 2, 4, 4, 5, 5`) with `0` gaps, mirroring their $\operatorname{tw} = \operatorname{pw}$ collapse in `C324`. By contrast, `5x+1` and `7x+1` open both strict $Z > Z_+$ (`5x+1` $p=19$; `7x+1` $p=13, 19$) and strict $Z_+ > \operatorname{tw}$ (`5x+1` $p=7, 13, 17$; `7x+1` $p=7, 11$).
- **Throttling Savings & Simple-Spectrum Looseness:** At $p = 19$, `3x+1` achieves $\operatorname{th} = 10 < 12 = Z + \operatorname{pt}$ (saving `2` rounds by oversubscribing seeds), while PSD throttling drops further to $\operatorname{th}_+ = 7..8$. Every non-degenerate Schreier graph for $p \ge 11$ has **100% simple** adjacency and Laplacian spectra ($m_{\max}(A) = m_{\max}(L) = 1$), rendering standard spectral multiplicity bounds maximally loose relative to $Z(\mathcal{G}_p) = 4..6$.

### 1.3 Terras Inversion Graphs: LSB $Q_k$, MSB Cographs $\widetilde{Q}_k$ ($k = 3, 4, 5$), & Nordhaus–Gaddum

**Table 1.3 — Exact Zero Forcing & Sign-Flip Nordhaus–Gaddum on $k = 4$ ($n = 15$) Terras Graphs + Exact Dyadic-Shell $k = 5$ ($n = 31$) MSB Cographs (`0/8` NG violations on LSB; `MSB 7x+1` $k=5$ refutes $Z = Z_+$ on MSB cographs!):**

| Map | LSB $k=4$: $(c, \operatorname{tw}, Z_+, Z, \operatorname{pt}, \operatorname{th})$ | LSB NG $(Z, Z_+)$ | MSB $k=4$: $(c, \operatorname{tw}, Z_+, Z)$ | MSB $k=5$ ($n=31$): $(c, Z_+, Z)$ | MSB $k=5$ `shell_16`: $(\operatorname{tw}, Z_+, Z)$ |
|---|---|:---:|---:|---:|---:|
| `3x+1` | `(3, 4, 6, 9, 4, 12)` (**`Z-Z+=+3`!**) | — | `(11, 2, 12, 12)` | `(19, 24, 24)` | `(5, 12, 12)` |
| `3x-1` | `(1, 10, 10, 10, 5, 13)` | `(19, 16)` | `(4, 5, 10, 10)` | `(5, 22, 22)` | `(10, 12, 12)` (`Z+ > tw`!) |
| `3x+5` | `(1, 5, 6, 7, 6, 11)` (`Z-Z+=+1`) | — | `(10, 2, 11, 11)` | `(14, 20, 20)` | `(5, 9, 9)` |
| `3x-5` | `(1, 8, 8, 8, 6, 12)` | `(15, 14)` | `(4, 5, 9, 9)` | `(5, 20, 20)` | `(10, 11, 11)` (`Z+ > tw`!) |
| `5x+1` | `(1, 8, 8, 8, 4, 12)` | — | `(4, 5, 9, 9)` | `(5, 20, 20)` | `(10, 11, 11)` (`Z+ > tw`!) |
| `5x-1` | `(1, 6, 7, 7, 7, 11)` | `(15, 15)` | `(7, 2, 9, 9)` | `(9, 21, 21)` | `(5, 12, 12)` |
| `7x+1` | `(1, 5, 6, 7, 6, 11)` (`Z-Z+=+1`) | — | `(10, 2, 11, 11)` | `(16, 21, 23)` (**`+2`!**) | **`(4, 10, 12)` (`Z > Z_+`!)** |
| `7x-1` | `(1, 8, 8, 8, 6, 12)` | `(15, 14)` | `(4, 5, 9, 9)` | `(5, 22, 22)` | `(11, 13, 13)` (`Z+ > tw`!) |

- **LSB Nordhaus–Gaddum (`0/8` violations at $k=3, 4$):** Both $Z(G) + Z(\overline{G}) \ge n - 2$ and $Z_+(G) + Z_+(\overline{G}) \ge n - 2$ hold across all `8/8` sign-flip pairs, hitting **exact tightness** $Z_+(G) + Z_+(\overline{G}) = 2 + 3 = 5 = 7 - 2$ on `5x±1` at $k = 3$ (and `14` vs `13` on `3x±5`, `7x±1` at $k=4$). Notably, **planar** `LSB 3x+1` ($k=4$) opens the largest gap **`Z - Z_+ = +3`** (`core tw = Z_+ = 4` vs `Z = 7`).
- **Refutation `R2` on MSB Cographs:** Although all `16/16` $k=3, 4$ MSB Terras cographs have $Z = Z_+$, exact dyadic-shell decomposition at $k = 5$ (verifying `0` cross-shell edges on shells of size `1, 2, 4, 8, 16`) catches **`MSB 7x+1` breaking $Z = Z_+$** (`Z = 23 > 21 = Z_+`, `shell_16: Z=12 > 10=Z_+`). Meanwhile, the connected 16-vertex cograph shells of `3x-1, 3x-5, 5x+1, 7x-1` all have strict $Z_+ > \operatorname{tw}$ (`+1` to `+2`), matching our minimal 8-vertex cograph witness $(2K_2) \vee (2K_2)$ (`tw=5, Z_+=6`).

---

## 2. Stage 2 — Exact $r$-Bootstrap Percolation, $(\deg-1)$-FVS Duality, & Quadratic-Reciprocity Thresholds (`p2_bootstrap_percolation_fvs.c`)

### 2.1 Three Proved Exact Percolation Theorems (`[P]`)

**Theorem T2 (`[P]` — Universal $(\deg-1)$-Bootstrap / FVS Duality):** *For every finite simple graph $G = (V, E)$, a seed set $S \subseteq V$ percolates under the heterogeneous threshold rule $r(v) = \deg_G(v) - 1$ if and only if $S$ is a Feedback Vertex Set of $G$. Hence $m_{\deg-1}(G) = \operatorname{FVS}(G) = n - \alpha_{\mathrm{forest}}(G)$.*  
*Proof.* Let $H = G - S$. An uninfected vertex $v \in V(H)$ becomes infected iff $|N_G(v) \cap S_{\mathrm{cur}}| \ge \deg_G(v) - 1 \iff \deg_{H_{\mathrm{cur}}}(v) \le 1$. Thus $(\deg-1)$-percolation on $G$ is identical to iterative peeling of vertices of degree $\le 1$ (2-core peeling) on $H$, which empties $H$ iff $H$ has an empty 2-core, i.e., iff $H$ is acyclic (a forest). $\square$

**Theorem T3 (`[P]` — Exact Uniform $r = 3$ Percolation on $\Delta \le 4$ Graphs & Schreier Degree Profile):**
1. *Let $G$ be any simple graph with $\Delta(G) \le 4$, and call $v$ **tight** if $\deg_G(v) = 3$. A seed set $S \subseteq V$ percolates under uniform $r = 3$ bootstrap percolation iff (i) $V_{\le 2} \subseteq S$, (ii) $H = G - S$ is a forest, and (iii) every tree component of $H$ contains **at most one** tight vertex.*  
   *Proof.* ($\Rightarrow$) Vertices of $\deg \le 2$ are permanently immune, so $V_{\le 2} \subseteq S$. Along any infection order $v_1, \dots, v_m$ of $V(H)$, when $v_i$ is infected it has $\le \deg_G(v_i) - 3$ later neighbors in $H$ (`1` if $\deg_G = 4$, `0` if tight). Any cycle in $H$ contradicts the earliest cycle vertex having $\ge 2$ later neighbors; any path in $H$ joining two tight vertices contradicts its earliest vertex having $\ge 1$ (endpoint) or `2` (interior) later neighbors. ($\Leftarrow$) Root each tree of $H$ at its unique tight vertex (or arbitrarily if none) and infect bottom-up: every non-root has $\deg_G = 4$ and $\le 1$ uninfected neighbor (its parent), giving $\ge 3$ infected neighbors; the root has all neighbors infected ($\ge 3$). $\square$
2. *In simple $\mathcal{G}_p(q, d)$ with $p \nmid 2qd(q-1)(q-2)(q-4)$ and distinct $\{0, x^*, x_1, y_1, x_2, y_2\}$ (every $p \ge 11$ for `3x±1, 5x+1, 7x+1`; $p \ge 7$ for `3x±1`), there are exactly two self-loop vertices ($0$ and $x^* \equiv -d/(q-2) \pmod p$, both degree `2`) and two parallel-edge pairs ($x_1 = -d/(q-1) \sim 2^{-1} x_1$ and $x_2 = -2d/(q-4) \sim 2^{-1} x_2$, four vertices of degree `3`), giving exact edge count $m = 2p - 4$, degree profile `(2, 4, p - 6)`, and the exact FVS floor $\operatorname{FVS}(\mathcal{G}_p) \ge \lceil(p-3)/3\rceil$ (since removing $f$ vertices deletes $\le 4f$ edges and leaves $\le p - f - 1$ forest edges).* $\square$

**Theorem T4 (`[P]` — Quadratic-Reciprocity Percolation Law):** *For every prime $p \equiv \pm 1 \pmod 8$, $\left(\frac{2}{p}\right) = +1$, so $g_0(x) = 2^{-1} x$ preserves $\mathrm{QNR}_p$ and decomposes it into disjoint $g_0$-cycles. Hence $\mathcal{G}_p - \mathrm{QR}_p$ (and $\mathcal{G}_p - (\mathrm{QR}_p \cup \{0\})$) always contains cycles, so neither $\mathrm{QR}_p$, $\mathrm{QR}_p \cup \{0\}$, nor $\mathrm{QNR}_p$ can ever percolate under $r = \deg - 1$ or $r = 3$. Moreover, for non-degenerate $\mathcal{G}_p(q, d)$, uniform $r = 3$ percolation of $\mathrm{QR}_p \cup \{0\}$ requires both $\left(\frac{2}{p}\right) = -1$ (so $g_0$ toggles $\mathrm{QR}_p \leftrightarrow \mathrm{QNR}_p$) and $x^* = -d/(q-2) \in \mathrm{QR}_p$, i.e., $\left(\frac{-d(q-2)}{p}\right) = +1$.* $\square$

### 2.2 Exact Schreier Atlas ($p = 5..23$, `35` Graphs) & Critical Densities ($p = 5..101$)

All `30/30` Schreier graphs ($p \le 19$), `6/6` benchmarks, and `32/32` Terras graphs ($k = 3, 4$) show **`0` cross-check discrepancies** between exact bitmask DP, exact FVS branch-and-bound, and Theorem T3's Tight-Vertex Forest solver.

**Table 2.1 — Exact $m(G, 2)$, $\operatorname{FVS}(G) = m_{\deg-1}(G)$, & $m(G, 3)$ on $\mathcal{G}_p(q, d)$ ($p = 5..23$; `3x-1` and $p \ge 7$ `3x+5` match `3x+1` with `0` errors; every non-degenerate prime saturates $\operatorname{FVS} = \lceil(p-3)/3\rceil$!):**

| $p$ | `(d<=2, d3, d4)` (`3x+1`) | $\lceil(p-3)/3\rceil$ | `3x+1`: $(m_2, \mathrm{FVS}, m_3)$ | `5x+1`: $(m_2, \mathrm{FVS}, m_3)$ | `7x+1`: $(m_2, \mathrm{FVS}, m_3)$ | Gap $m_3 - \mathrm{FVS}$ |
|---:|:---:|---:|:---:|:---:|:---:|:---:|
| `5` | `(4, 1, 0)` | `1` | `(3, 1, 4)` (`3x+5`: `(3,2,4)`) | `(2, 1, 3)` | `(2, 2, 3)` | `+1 .. +3` |
| `7` | `(2, 4, 1)` | `2` | `(2, 2, 4)` | `(3, 2, 5)` | `(3, 2, 5)` | `+2 .. +3` |
| `11` | `(2, 4, 5)` | `3` | `(2, 3, 5)` | `(2, 3, 5)` | `(2, 3, 6)` | `+2 .. +3` |
| `13` | `(2, 4, 7)` | `4` | `(2, 4, 6)` | `(2, 4, 6)` | `(3, 4, 6)` | `+2` |
| `17` | `(2, 4, 11)` | `5` | `(2, 5, 8)` | `(3, 5, 8)` | `(2, 5, 8)` | `+3` |
| `19` | `(2, 4, 13)` | `6` | `(2, 6, 8)` | `(3, 6, 8)` | `(3, 6, 8)` | `+2` |
| `23` | `(2, 4, 17)` | `7` | `(4, 7, 10)` | `(3, 7, 9)` | `(3, 7, 10)` | `+2 .. +3` |

**Table 2.2 — Critical Random Percolation Densities $p_c$ (`2,000` trials/prime) & Deterministic Arithmetic-Subset Percolation across all `24` Primes $p \in [5, 101]$ (`0` QR-Law violations across all `72` pairs!):**

| Map | $p = 11$: $p_c(2, d{-}1, 3)$ | $p = 47$: $p_c(2, d{-}1, 3)$ | $p = 101$: $p_c(2, d{-}1, 3)$ | `r=2` Hits `/24` `(QR, QR0, QNR, Hlf)` | `d-1` Hits `/24` `(QR, QR0, QNR, Hlf)` | `r=3` Hits `/24` `(QR, QR0, QNR, Hlf)` | QR-Eligible `r=3` `QR0` Hits |
|---|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| `3x+1` | `(.309, .509, .813)` | `(.160, .618, .786)` | `(.139, .644, .782)` | `(22, 23, 22, 24)` | `(13, 13, 12, 3)` | `(0, 6, 0, 0)` | **`6 / 6` (`100%`)** |
| `5x+1` | `(.309, .506, .815)` | `(.162, .616, .786)` | `(.139, .645, .787)` | `(21, 22, 22, 23)` | `(12, 13, 12, 7)` | `(0, 7, 0, 0)` | **`6 / 6` (`100%`)** |
| `7x+1` | `(.266, .523, .813)` | `(.164, .613, .786)` | `(.140, .643, .790)` | `(23, 23, 23, 24)` | `(11, 11, 11, 4)` | `(0, 5, 0, 0)` | `4 / 6` (`66.7%`) |

- Under $r = 2$, $p_c$ falls monotonically to `0.139` by $p = 101$, and all four deterministic half-size sets percolate almost everywhere (`21–24 / 24`). Under $r = \deg - 1$, $p_c$ climbs to `0.644`, yet **quadratic residues ($\approx 50\%$ density!) beat random percolation by `+14.4` percentage points** whenever $\left(\frac{2}{p}\right) = -1$ (`11–13/24` hits, vs `0` for all $p \equiv \pm 1 \pmod 8$). Under uniform $r = 3$, `QR` and `QNR` score **`0/72`** (`0` immune-vertex violations), while `QR_p \cup {0}` beats random $p_c(r=3) = 0.782$ by **`27.7` percentage points** at $p = 101$ (`3x+1`: `13, 29, 37, 53, 61, 101` — all `6/6` non-degenerate $p \equiv 5 \pmod 8$!).
- **Terras ($k = 3, 4$, `32` graphs, `0/32` cross-check errors):** Dense $k = 4$ LSB graphs (`3x-1, 3x±5, 5x-1, 7x±1`) cascade completely from tiny seeds **`m(G, 2) = 2, m(G, 3) = 3`** while requiring large FVS (`5..9`), whereas sparse planar `LSB 3x+1` needs `(m_2=4, FVS=4, m_3=8)`. Sparse MSB cographs reverse the hierarchy: `MSB 3x+1` ($k=4$) needs `(m_2=13, FVS=1, m_3=15)` because `11` components are isolated or trees.

---

## 3. Stage 3 — Unit-Interval Zero-Forcing Collapse vs Gonality Separation & 512-Bit Orbit Windows (`p3_orbit_zf_vs_gonality_kcore.c`)

### 3.1 Complete Proof of Theorem T1 (`Z = Z_+` on Unit-Interval Graphs) & Refutation R1 (`Z > \omega - 1`)

**Proof of Theorem T1 (`[P]` — $Z(G) = Z_+(G)$ for Every Unit-Interval Graph):** Let $G$ be a unit-interval graph on $\{1 < 2 < \dots < n\}$ with umbrella ordering ($a < b < c$ and $a \sim c \implies a \sim b \sim c$), and let $B$ be a minimum PSD zero forcing set with chronological PSD forcing steps $u_1 \to v_1, \dots, u_{n-|B|} \to v_{n-|B|}$ forming a forcing forest $F$.
1. *Every PSD forcing tree $T_j$ is an induced path:* A vertex cannot force two adjacent children (at the earlier force both lie in the same white component), nor can a non-root $u$ (forced by $p \to u$) force a child adjacent to $p$. Thus for any $u$, its children (and parent $p$ if $u \notin B$) form an independent set in $N(u)$; by $K_{1,3}$-freeness, roots have $\le 2$ children and non-roots $\le 1$. Moreover, no chord $x_a \sim x_b$ ($b \ge a + 2$) can exist in $T_j$: if both lie on the same arm from root $x_r$, the white subpath puts $x_{a+1}, x_b$ in one white component when $x_a \to x_{a+1}$; if $a < r < b$, the white path $x_{r-1} - \dots - x_a - x_b - \dots - x_{r+1}$ puts both root children in one white component at $x_r$'s first force. Contradiction.
2. *Strict umbrella monotonicity:* By the umbrella property, any local peak ($x, z < y$ with $x \sim y \sim z$) forces $x \sim z$ (triangle, impossible in an induced path); same for local valleys. Thus each $T_j = (a_{j,1} < a_{j,2} < \dots < a_{j,\ell_j})$.
3. *Left endpoints $B' = \{a_{1,1}, \dots, a_{k,1}\}$ form a standard zero forcing set:* For each $w \in V \setminus B'$, let $p(w) < w$ be its path predecessor in $F$, and process $w \in V \setminus B'$ in increasing order of $p(w)$. At $w$'s turn, $p(w)$ is already blue, and every remaining white vertex $z$ satisfies $p(w) < p(z) < z$. Suppose for contradiction $p(w)$ has a second white neighbor $z \neq w$. Then $z \notin T_j$ (induced path), so $\{p(w), w\}$ and $\{p(z), z\}$ are vertex-disjoint forcing edges of $F$. Setting $M = \max(w, z)$, we have $p(w) \sim M$ and $p(w) < \{w, p(z), z\} \le M$, so the umbrella property forces $\{p(w), w, p(z), z\}$ to induce a **$K_4$**. In the original PSD forcing sequence, whichever of the two edges $\{p(w), w\}$ or $\{p(z), z\}$ fired first had both its own white target and the other edge's white target adjacent to each other and to the forcer — impossible in PSD forcing. Hence $p(w) \to w$ is a valid standard zero force, proving $Z(G) \le |B'| = Z_+(G) \le Z(G)$. $\blacksquare$

**Refutation R1 (`[R]`+`[C]` — Universal $Z(G_{\mathrm{oct}}) = \omega - 1$ Collapse Fails & $Z \not\lessgtr \operatorname{dgon}$):**
- **Path-squares $P_n^2$ ($n = 4..9$):** Exact $Z = Z_+ = \operatorname{tw} = \delta^* = \omega - 1 = 2$ (`pt = n-2`, `th = 4,4,5,6,6,7`), whereas exact Dhar burning verifies $\operatorname{dgon}(P_n^2) = \lfloor(n+1)/2\rfloor = 2, 3, 3, 4, 4, 5$ ($\operatorname{dgon} - Z = +3$ by $n = 9$).
- **Opposite excess on triangle chains $T_k$ ($n = 2k+1, \omega = 3, \operatorname{tw} = \delta^* = 2$):** Exact $Z(T_k) = Z_+(T_k) = k + 1$ (`3, 4, 5, 6` for $k = 2..5$, unbounded excess over $\omega - 1 = 2$!), whereas exact Dhar burning gives $\operatorname{dgon}(T_2) = 2 < 3 = Z(T_2)$ and $\operatorname{dgon}(T_3) = 3 < 4 = Z(T_3)$ — proving $Z$ and $\operatorname{dgon}$ are **strictly incomparable** on unit-interval graphs!
- **Exhaustive Connected Unit-Interval Lattice ($n = 3..9$, `2,054` Catalan Dyck paths):** `tw != om - 1`: **`0 / 2,054`**; `Z > Z_+`: **`0 / 2,054`** (and **`0 / 21,658`** at $n = 10, 11$!); yet **$Z = Z_+ > \omega - 1$** climbs rapidly: `0%` ($n=3,4$), `7.14%` (`1/14`, uniquely bowtie $B_5$ at $n=5$), `19.05%` (`8/42`, $n=6$), `32.58%` (`43/132`, $n=7$), `45.69%` (`196/429`, $n=8$), and **`57.34%` (`820/1,430`)** at $n = 9$!

### 3.2 512-Bit Unconditioned Collatz Orbit Windows vs Matched `RW-3x`/`RW-5x` (`4,900` Windows)

**Table 3.1 — Exact 512-Bit Orbit Window Atlas ($N = 8, 10, 12$: `200` windows/map; $N = 16$: `100` windows/map; `0` overflows, `0` $G_{\mathrm{oct}}$ $Z > Z_+$ hits, `0` $\delta^* \neq \omega-1$ errors):**

| $N$ | Map | Conn $G_{\mathrm{oct}}$: `nC` | $G_{\mathrm{oct}}$ $\bar{\omega}$ / $\bar{Z}$ | $G_{\mathrm{oct}}$ $Z>\omega{-}1$ | $G_{\mathrm{inv}}$ $(\overline{\operatorname{tw}}, \overline{\delta^*}, \overline{Z_+}, \overline{Z})$ | $G_{\mathrm{inv}}$ $Z>Z_+$ | $G_{\mathrm{inv}}$ $Z_+>\operatorname{tw}$ | $G_{\mathrm{inv}}$ $(\overline{\operatorname{pt}}, \overline{\operatorname{th}}, \overline{m_2})$ |
|---:|---|---:|:---:|---:|:---:|---:|---:|:---:|
| `8` | `3x+1` | `87` | `4.72 / 3.99` | `24.1%` | `(3.89, 3.57, 4.62, 5.11)` | `36.0%` | `25.0%` | `(2.35, 7.16, 2.94)` |
| `8` | `5x+1` | `33` | `4.09 / 3.42` | `33.3%` | `(2.12, 2.03, 4.88, 5.38)` | `33.5%` | `72.0%` | `(2.06, 7.25, 4.99)` |
| `8` | `7x+1` | `9` | `4.11 / 3.67` | `55.6%` | `(1.46, 1.41, 5.74, 5.88)` | `11.5%` | `92.0%` | `(1.63, 7.36, 6.58)` |
| `8` | `RW-3x` | `91` | `4.87 / 4.14` | `27.5%` | `(3.92, 3.65, 4.56, 5.01)` | `35.5%` | `25.5%` | `(2.41, 7.13, 2.92)` |
| `10` | `3x+1` | `76` | `5.46 / 5.07` | `47.4%` | `(5.22, 4.74, 5.93, 6.46)` | `36.5%` | `26.0%` | `(2.83, 8.79, 2.82)` |
| `10` | `5x+1` | `32` | `4.38 / 4.34` | `78.1%` | `(2.90, 2.69, 5.92, 6.42)` | `33.5%` | `73.0%` | `(2.63, 8.72, 5.45)` |
| `10` | `RW-3x` | `72` | `5.31 / 4.89` | `48.6%` | `(5.29, 4.86, 5.82, 6.35)` | `38.0%` | `23.5%` | `(2.90, 8.81, 2.54)` |
| `12` | `3x+1` | `68` | `6.00 / 5.81` | `50.0%` | `(6.57, 5.99, 7.20, 7.79)` | `37.0%` | `25.5%` | `(3.35, 10.61, 2.69)` |
| `12` | `3x-1` | `63` | `6.24 / 6.03` | `54.0%` | `(6.69, 6.13, 7.37, 7.94)` | `38.5%` | `24.5%` | `(3.21, 10.64, 2.75)` |
| `12` | `3x+5` | `67` | `6.22 / 6.10` | `62.7%` | `(6.55, 6.00, 7.19, 7.71)` | `33.5%` | `27.0%` | `(3.40, 10.54, 2.72)` |
| `12` | `5x+1` | `26` | `4.92 / 5.27` | `84.6%` | `(3.40, 3.03, 7.14, 7.72)` | `36.5%` | `77.5%` | `(2.98, 10.34, 6.17)` |
| `12` | `7x+1` | `7` | `4.29 / 5.29` | `85.7%` | `(2.21, 2.04, 8.42, 8.61)` | `13.5%` | `97.0%` | `(2.32, 10.63, 8.92)` |
| `12` | `RW-3x` | `73` | `6.03 / 6.03` | `64.4%` | `(6.45, 5.92, 7.24, 7.83)` | `40.0%` | `28.0%` | `(3.37, 10.59, 2.88)` |
| `12` | `RW-5x` | `19` | `5.26 / 5.95` | `84.2%` | `(3.37, 3.02, 7.30, 7.83)` | `36.0%` | `76.5%` | `(3.02, 10.47, 6.29)` |
| `16` | `3x+1` | `22` | `7.45 / 7.86` | `77.3%` | `(-, 9.00, 10.28, 10.87)` | `33.0%` | — | `(-, -, 2.26)` |
| `16` | `5x+1` | `9` | `6.11 / 7.11` | `100.0%` | `(-, 3.58, 8.67, 9.44)` | `48.0%` | — | `(-, -, 7.35)` |
| `16` | `7x+1` | `2` | `5.00 / 7.50` | `100.0%` | `(-, 2.35, 11.26, 11.50)` | `20.0%` | — | `(-, -, 11.88)` |

- Across all `916` connected Collatz $G_{\mathrm{oct}}$ windows ($N = 8..16$), **`449 / 916 = 49.02%`** exceed $\omega - 1$ (max excess `+4`), while **`0 / 4,900`** violate $Z = Z_+$ or $\delta^* = \omega - 1$.
- On $G_{\mathrm{inv}}(\pi)$, contractive `3x` maps maintain high $k$-core degeneracy (`5.99–6.13` at $N=12$; `8.63–9.00` at $N=16$) and low 2-bootstrap seed size (`m_2 = 2.26–2.75`), whereas expansive `5x+1` and `7x+1` fragment into monotone components with low degeneracy (`3.03`, `2.04` at $N=12$) and high $Z_+ > \operatorname{tw}$ (`77.5%`, `97.0%`) and $m_2$ (`6.17`, `8.92`). Every Collatz map tracks its matched geometric random walk (`RW-3x`, `RW-5x`) identically.

---

## 4. Stage 4 — Complete `404 + 3` Real-Cycle Zero-Forcing, Bootstrap Percolation, & $k$-Core Atlas (`p4_404_cycles_zf_bootstrap.c`)

Across the exact canonical census of `404` primitive $3x + d$ real cycles (`|d| <= 299` odd, `3 \nmid d`, `5,943` elements, `max K = 89`) plus the `3` `5x+1` primitive cycles (`{1,3}, {13,33,83}, {17,43,27}`), all `273` cycles with $K \le 15$ receive exact $Z, Z_+, \operatorname{tw}, m(G, 2), \operatorname{FVS}, \delta^*$ on all three graphs ($G_{\mathrm{inv}}$, $G_{\mathrm{oct}}$, $G_{\mathrm{cyc+oct}}$), alongside `5x = 1,350` matched $(K, S)$ rational cycle bridges; all `407` cycles and `2,020` bridges receive exact Matula–Beck $k$-core degeneracy $\delta^*$ and sliding-window $\omega(G_{\mathrm{oct}})$.

**Table 4.1 — Famous Primitive Real Cycles (Exact $G_{\mathrm{inv}}$, $G_{\mathrm{oct}}$, & $G_{\mathrm{cyc+oct}}$ Invariants):**

| Cycle | $(K, S)$ | $G_{\mathrm{inv}}$: $(\operatorname{tw}, Z_+, Z, \operatorname{pt}, m_2, \mathrm{FVS}, \delta^*)$ | $G_{\mathrm{oct}}$: $(\omega, c, Z{=}Z_+, \mathrm{ex}, m_2, \delta^*)$ | $G_{\mathrm{cyc+oct}}$: $(\operatorname{tw}, Z_+, Z, \operatorname{pt}, m_2, \mathrm{FVS}, \delta^*)$ |
|---|:---:|:---:|:---:|:---:|
| `3x-1` ($x_0=5$) | `(2, 3)` | `(0, 2, 2, 0, 2, 0, 0)` | `(2, 1, 1, +0, 2, 1)` | `(1, 1, 1, 1, 2, 0, 1)` |
| `3x-1` ($x_0=17$) | `(7, 11)` | `(1, 6, 6, 1, 7, 0, 1)` | **`(4, 1, 3, +0, 2, 3)`** (`< dgon=4`!) | `(4, 4, 4, 2, 2, 3, 3)` |
| `3x+5` ($x_0=19$) | `(3, 5)` | `(0, 3, 3, 0, 3, 0, 0)` | `(2, 1, 1, +0, 2, 1)` | `(2, 2, 2, 1, 2, 1, 2)` |
| `3x+5` ($x_0=23$) | `(3, 5)` | `(1, 2, 2, 1, 3, 0, 1)` | `(3, 1, 2, +0, 2, 2)` | `(2, 2, 2, 1, 2, 1, 2)` |
| `5x+1` ($x_0=1$) | `(2, 5)` | `(0, 2, 2, 0, 2, 0, 0)` | `(1, 2, 2, +0, 2, 0)` | `(1, 1, 1, 1, 2, 0, 1)` |
| `5x+1` ($x_0=13$) | `(3, 7)` | `(0, 3, 3, 0, 3, 0, 0)` | `(1, 3, 3, +0, 3, 0)` | `(2, 2, 2, 1, 2, 1, 2)` |
| `5x+1` ($x_0=17$) | `(3, 7)` | `(1, 2, 2, 1, 3, 0, 1)` | `(2, 1, 1, +0, 2, 1)` | `(2, 2, 2, 1, 2, 1, 2)` |

**Table 4.2 — Real `3x+d` Cycles vs Matched $(K, S)$ Rational Bridges & Sign Split ($d > 0$ vs $d < 0$):**

| Invariant (normalized by $K$) | Scope | Real Mean | Bridge Mean | Real vs Bridge $z$ | $d > 0$ vs $d < 0$ ($z$) |
|---|---|---:|---:|---:|---:|
| $G_{\mathrm{inv}}$ $Z / K$ | $K \le 15$ (`270` vs `1,350`) | `0.6860` | `0.6823` | `+0.31` | `0.6999` vs `0.6478` (`+2.15`) |
| $G_{\mathrm{inv}}$ $Z_+ / K$ | $K \le 15$ | `0.6519` | `0.6512` | `+0.05` | — |
| $G_{\mathrm{inv}}$ $m(G, 2) / K$ | $K \le 15$ | `0.7185` | `0.7173` | `+0.07` | — |
| $G_{\mathrm{inv}}$ $\operatorname{FVS} / K$ | $K \le 15$ | `0.1120` | `0.1158` | `-0.45` | — |
| $G_{\mathrm{oct}}$ $Z / K$ ($= Z_+ / K$) | $K \le 15$ | `0.5695` | `0.5705` | `-0.08` | `0.5768` vs `0.5494` (`+1.18`) |
| $G_{\mathrm{oct}}$ $m(G, 2) / K$ | $K \le 15$ | `0.4798` | `0.4734` | `+0.36` | — |
| $G_{\mathrm{cyc+oct}}$ $Z / K$ | $K \le 15$ | `0.5143` | `0.5199` | `-0.62` | `0.4965` vs `0.5633` (`-3.37`) |
| $G_{\mathrm{cyc+oct}}$ $Z_+ / K$ | $K \le 15$ | `0.5143` | `0.5196` | `-0.58` | — |
| $G_{\mathrm{cyc+oct}}$ $m(G, 2) / K$ | $K \le 15$ | `0.3753` | `0.3680` | `+0.53` | — |
| $G_{\mathrm{cyc+oct}}$ $\operatorname{FVS} / K$ | $K \le 15$ | `0.3632` | `0.3712` | `-0.76` | — |
| $G_{\mathrm{inv}}$ $\delta^* / K$ | All `404` vs `2,020` | `0.2485` | `0.2505` | `-0.29` | `0.2546` vs `0.2280` (`+1.86`) |
| $G_{\mathrm{oct}}$ $\delta^* / K$ | All `404` vs `2,020` | `0.3840` | `0.3917` | **`-0.86`** | `0.3524` vs `0.4897` (**`-7.04`**) |
| $G_{\mathrm{cyc+oct}}$ $\delta^* / K$ | All `404` vs `2,020` | `0.4385` | `0.4409` | `-0.30` | `0.4192` vs `0.5030` (`-4.44`) |

- **Global Real-Cycle Certificates (`[C]`):**
  - `G_oct` $\delta^* = \omega - 1$: **`0 / 407`** errors (max $\delta^* = 24$ at `3x+139, K=74`; max $G_{\mathrm{inv}}$ $\delta^* = 35$ at `3x+245, K=66`).
  - `G_oct` $Z = Z_+$: **`0 / 291`** errors across all real cycles with component size $\le 16$ (`0 / 273` for $K \le 15$, `0 / 1,350` on matched bridges), with strict excess $Z > \sum_c \max(1, \omega_c - 1)$ on **`68 / 291` (`23.37%`)** (max `+4` at `3x+233, K=16, x_0=1015`; `34 / 167 = 20.36%` on connected $K \le 15$ $G_{\mathrm{oct}}$).
  - `G_inv`: strict $Z > Z_+$ on **`54 / 273` (`19.78%`)** (max `+4` at `3x+233, K=8, x_0=1175`), $Z_+ > \operatorname{tw}$ on **`273 / 273` (`100%`)** by Theorem T5 ($x_{\min}$-isolation), and core $Z_+(H) > \operatorname{tw}(H)$ on **`182 / 273` (`66.67%`)**.
  - `G_cyc+oct`: $Z > Z_+$ occurs on `0 / 273` real cycles and `4 / 1,350 = 0.30%` of bridges (pure finite-sample rarity), while $Z_+ > \operatorname{tw}$ hits `18 / 273 = 6.59%`.

---

## 5. Honest Barrier Assessment (`[H]`) & Gate-0 Verdict

**Gate-0 Verdict (`[H]`): `0` global cycle/divergence elimination filters.**  
Every zero-forcing ($Z, Z_+, \operatorname{pt}, \operatorname{th}$), bootstrap-percolation ($m(G, 2), m(G, 3), \operatorname{FVS}$), and $k$-core degeneracy ($\delta^*$) invariant is a purely combinatorial / order-theoretic functional of the orbit's relative log-amplitude ordering (for $G_{\mathrm{inv}}$, $G_{\mathrm{oct}}$, $G_{\mathrm{cyc+oct}}$) or local prime residue geometry (for $\mathcal{G}_p$). Because real primitive cycles share the exact same order-type and octave-overlap statistics as matched $(K, S)$ rational cycle bridges (`max |z| = 0.86` across all `13` tests), and 512-bit Collatz windows mirror geometric random walks `RW-3x`/`RW-5x`, none of these invariants separates integral Collatz orbits from rational/random-walk surrogates. The genuine, lasting output of Continent 331 is purely structural: **5 proved theorems (`T1–T5`)** — led by the universal unit-interval $Z = Z_+$ collapse (`T1`), exact $\Delta \le 4$ tight-vertex forest $r=3$ percolation (`T3`), and the quadratic-reciprocity Schreier percolation law (`T4`) — together with **2 sharp refutations (`R1–R2`)** establishing $Z$ vs $\operatorname{dgon}$ incomparability on unit-interval graphs and $k=5$ MSB cograph $Z > Z_+$ separation.

---

# Wave 166B-B — Continent 332 (Elimination Filter Test 359): Oriented Matroids — Exact Rank-3 & Rank-4 Chirotopes, Zaslavsky–Harding Tope Lattices, Sylvester–Gallai Ordinary Lines, & Bivariate Tutte $T_G(x,y)$ Reorientations on Collatz Dynamics

> **Verdict:** **`0 / 359` Gate-0 cycle/divergence elimination filters survive (`[H]`)**, paired with **7 exact proved oriented-matroid / geometric / bivariate-Tutte theorems (`[P]`)**, **4 sharp structural refutations (`[R]`)**, and **zero-float exact-arithmetic certifications (`[C]`)** across **`70` Terras & benchmark rank-3 oriented matroids** (`1,841,920` Grassmann–Plücker checks), **`80` graphic matroids + `492` real-cycle graphs** (five-way cross-verified exact bivariate Tutte polynomials $T_G(x,y)$ and 122-bit CRT evaluations), **`70,000` unconditioned 512-bit trajectory windows** (`19,708,500` exact chirotope evaluations with `2,974,381` exact 1920-bit multi-limb fallbacks), and the complete **`404 + 3` real-cycle census** (`16,373,108` exact cycle chirotopes vs. `5x` matched rational cycle bridges), with **`0` errors** across all 4 C11 stages (`22.94s` total compile + replay under `ulimit -v 240000 && timeout 12s`, `0 LOC` Lean).

---

## 1. Executive Summary of Results

| # | Result / Phenomenon | Tag | Quantitative Evidence & Exact Mechanism |
|---|---|---|---|
| **332.1** | **Exact Zaslavsky–Harding Tope Identity & Terras LSB Sign-Flip Chirotope Reversal** | `[P]+[C]+[R]` | **Proved `[P]`:** For any $n$-point set $P \subset \mathbb{R}^2$ (rank 2 or 3), $|\mathcal{T}(\mathcal{M}(P))| = 2 + 2\sum_{\ell}(|\ell|-1) = n(n-1)+2 - 2\sum_{k \ge 3}\binom{k-1}{2} t_k$, cross-verified against exact angular tope sweep, Euler degree sum $\sum \deg(T) = 4\sum_\ell |\ell|$, Melchior's inequality, and Levi–Shannon $p_3 \ge n$ with **`0` errors**. **Proved `[P]`:** $x \mapsto 2^k - x$ forces $\chi_3^{(q,-d)}(i,j,k) \equiv -\chi_3^{(q,+d)}(2^k-i, 2^k-j, 2^k-k)$ (`0 / 178,784` LSB mismatches across $k=3..6$). **Refuted `[R]`:** MSB bit-conjugation breaks sign-flip reversal on `16 / 16` pairs (`0` matches). |
| **332.2** | **Mod-4 Terras Diagonal Collinearity Dichotomy & Refutation of MSB Collinearity Explosion** | `[P]+[C]+[R]` | **Proved `[P]`:** $Q_k(2m) = 2 Q_{k-1}(m)$ forces $\mathrm{fp}(Q_k^{(q,d)}) \equiv 1$ (uniquely $x = 2^{k-1}$) for all $k \ge 1$ whenever $q + d \equiv 2 \pmod 4$, whereas $q + d \equiv 0 \pmod 4$ creates a massive diagonal $y=x$ (`fp = 5, 9, 15, 21` for `3x+1` and `5, 7, 11, 17` for `7x+1`, preserved identically on MSB) whose LSB reflection gives the anti-diagonal $x+y=2^k$ for $d<0$ (`3x-1` LSB `kmax=21`, shattered to `6` on MSB). **Refuted `[R]`:** MSB cograph separability does **not** amplify collinearity over LSB; **LSB tope deficit $\Delta \mathcal{T}$ strictly exceeds MSB on `32 / 32` pairs** (`k=6`: LSB `14.5–20.7%` vs. MSB `5.7–15.9%` vs. random `2.10%`). |
| **332.3** | **Schreier Multigraph Loop Annihilation, Primal Bias, & Universal MSB Bridge Theorem** | `[P]+[C]` | Five-way cross-verified exact bivariate Tutte engine (`DC == Las Vergnas == Matrix-Tree == Brute == 122-bit CRT`, `0` errors). Simple non-degenerate Schreier graphs ($p = 5..13$) are strongly primal-biased ($a/c \in [4.78, 7.00]$; degenerate $\mathcal{G}_5(3,5) \cong K_4 \sqcup K_1$ is Tutte self-dual $a=c=24$). **Proved `[P]`:** Every 2-out-regular Schreier multigraph has loop $0 \to 0$, forcing $a(\mathcal{G}_p^{\mathrm{multi}}) \equiv 0$ and $\beta \equiv 0$ identically (`c = 2.99M` at $p=13$; $p \mid q$ forces $a = c = 0$). **Proved `[P]`:** Because $\widetilde{Q}_k(0)=0$, the first nontrivial MSB dyadic shell $H_{r_0}$ is a disjoint union of $K_2$ bridges, forcing **$c(G_{\mathrm{inv}}(\widetilde{Q}_k^{(q,d)})) \equiv 0$ for all odd $(q,d)$ and all $k \ge r_0$** (`16 / 16` at $k=3,4$). |
| **332.4** | **Unique `3x+1` Primal-Biased Survivor at $k=4$ LSB** | `[C]` | Among all 8 canonical maps at $k=4$ LSB ($n=15$), **`3x+1`** ($m=25$) is the **sole** primal-biased graph (`a = 724,626`, `c = 259,154`, `a/c = 2.796`, `R(1/2) = 0.10971`); all 7 other maps ($m = 45..80$) cross overwhelmingly into dual totally-cyclic dominance, culminating in `3x-1` ($m=80$, `c = 1.118 × 10^{24}`, `a/c = 1.21 × 10^{-13}`, `R(1/2) = 0.96194`). |
| **332.5** | **Exact Rank-3 Ray-Fan ($1/7$) & Zero $(2,1)$-Split Laws on 512-Bit Trajectories** | `[P]+[C]` | **Proved `[P]`:** All phase-cloud rays $L_a : 2^a y - q x = d$ concur at $(-d/q, 0) \notin \mathbb{Z}_{>0}^2$, prohibiting any $(2,1)$-split collinearity (`0 / 6,146,000` violations) and locking the exact Haar ray-collinearity rate to $\sum_{a \ge 1} 8^{-a} = \mathbf{1/7 = 14.2857\%}$ and asymptotic tope-deficit fraction $\Delta \mathcal{T}/(N(N-1)) \to \mathbf{1/3}$. Across `70,000` 512-bit windows (`6.146M` triples), `100%` of collinearities are pure ray-fan (`0` transverse). |
| **332.6** | **Exact Rank-4 Plane-Pencil + Skew-Line Coplanarity Explosion ($47/465 \to 559/3675$)** | `[P]+[C]` | **Proved `[P]`:** Two distinct 2-step lines $L_{a,b} = \Pi^{(1)}_a \cap \Pi^{(2)}_b$ in $\mathbb{R}^3$ are coplanar iff $a = a'$ or $b = b'$ (strictly skew otherwise), making $E_1 \cup E_2 \cup E_3$ the exhaustive structural coplanarity locus and locking the exact Haar $\chi_4 = 0$ floor from **`47/465 = 10.108%`** ($N=4$) up to **`559/3675 = 15.211%`** ($N \to \infty$). Across `13,562,500` 512-bit quadruples: `0` structural errors, `0` transverse coplanarities, matching theory across all 7 models. On `6,627` simple $N=6$ windows, `15 / 16` Aichholzer order types appear (`[5102]` absent). |
| **332.7** | **Universal Cycle Rank-3 Non-Degeneracy, `404+3` Atlas, & Gate-0 Bridge Null** | `[P]+[C]+[H]` | **Proved `[P]`:** No real affine map $y = \alpha x + \beta$ has a period $K \ge 3$ orbit, forcing every $K \ge 3$ cycle to be strictly non-collinear (`0 / 392` collinear cycles). Across `404 + 3` real cycles (`1.146M` R3 triples, `15.227M` R4 quads, `492` $K \le 12$ Tutte polynomials): `0` GP/Melchior/sweep/$p_3$/Matrix-Tree errors; exactly `5` transverse R3 triples (`3x+79`: `(25,77),(67,35),(91,11)` on $x+y=102$) and `6` transverse R4 quads; all `72 / 72` balanced ($a=c$) cycle graphs are Tutte self-dual (`66` empty + `6` $K_4 \sqcup r K_1$). All **`11 / 11` Welch $z$-scores** vs. `5x` matched $(K,S)$ rational cycle bridges lie in `[-0.16, +1.45]` (`0 / 359` Gate-0 filters). |

---

## 2. Stage 1 — Rank-3 Chirotopes, Zaslavsky–Harding Topes, Sylvester–Gallai, & Terras Clouds (`p1_chirotopes_topes_sg_terras.c`)

### 2.1 Exact Zero-Float Rank-3 Engine & Zaslavsky–Harding Tope Identity (`[P]+[C]`)

For any finite point set $P = \{(x_i, y_i)\}_{i=0}^{n-1} \subset \mathbb{Z}^2$ of distinct points, we lift $p_i \mapsto v_i = (x_i, y_i, 1) \in \mathbb{Z}^3$ and evaluate the exact rank-3 chirotope $\chi_3(i,j,k) = \operatorname{sgn}\det(v_i, v_j, v_k) \in \{-1, 0, +1\}$ in `__int128`.

**Theorem 332.1 (Exact Zaslavsky–Harding Tope Identity `[P]`):** Let $\mathcal{L}(P)$ be the set of distinct affine lines determined by $P$ ($|\ell| \ge 2$), with $t_k(P) = |\{\ell \in \mathcal{L}(P) : |\ell| = k\}|$. For every $n \ge 2$ (both rank 2 collinear and rank 3 non-collinear), the exact number of half-space topes (covectors in $\{-,+\}^n$, i.e. chambers of the dual central plane arrangement $\mathcal{A}(P) \subset \mathbb{R}^3$) is
$$|\mathcal{T}(\mathcal{M}(P))| = 2 + 2 \sum_{\ell \in \mathcal{L}(P)} (|\ell| - 1) = n(n-1) + 2 - 2 \sum_{k \ge 3} \binom{k - 1}{2} t_k(P).$$
*Proof:* In the intersection lattice $L(\mathcal{A}(P))$, $\mu(\hat{0},\hat{0})=1$, each of the $n$ hyperplanes has $\mu = -1$, and each rank-2 line flat $\ell$ of size $k$ has $\mu(\hat{0}, \ell) = k - 1$. If $P$ is collinear (rank 2), $\hat{1} = \ell$ gives $\sum_X |\mu(\hat{0}, X)| = 1 + n + (n-1) = 2n = 2 + 2(n-1)$. If $P$ is non-collinear (rank 3), $\sum_{X < \hat{1}} \mu(\hat{0}, X) = 1 - n + \sum_\ell (|\ell|-1) = -\mu(\hat{0},\hat{1})$, so Zaslavsky's theorem yields $|\mathcal{T}| = \sum_X |\mu(\hat{0},X)| = 2 + 2\sum_\ell(|\ell|-1)$. The second equality follows from $\binom{k}{2} - \binom{k-1}{2} = k-1$ and $\sum_\ell \binom{|\ell|}{2} = \binom{n}{2}$. $\square$

In parallel, we compute $\mathcal{T}(\mathcal{M}(P))$ directly via an exact integer angular sweep across all strictly intermediate directions $\vec{d}_m + \vec{d}_{m+1}$ between consecutive critical pair slopes (`0` floats), build the exact Hamming-1 tope adjacency graph, count projective simplicial triangles $p_3 = \frac{1}{2}|\{T \in \mathcal{T} : \deg(T) = 3\}|$, and verify Euler's $\mathbb{R}P^2$ handshaking identity $\sum_{T \in \mathcal{T}} \deg(T) = 4 \sum_{\ell \in \mathcal{L}(P)} |\ell|$, Melchior's inequality $t_2 \ge 3 + \sum_{k \ge 4}(k-3)t_k$, Levi–Shannon $p_3 \ge n$, and 3-term Grassmann–Plücker axioms (`1,841,920` checks).

**Canonical Benchmarks (`0` errors across all 6):**

| Benchmark | $n$ | $|\mathcal{L}|$ | $t_2$ | $t_{\ge 3}$ | Mel | $|\mathcal{T}|$ (Zas=Swp) | $\Delta\mathcal{T}$ | $p_3$ | Hull | Radon `(C/I/3c/4c)` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `Tri(3)` | 3 | 3 | 3 | 0 | 0 | `8 = 8` | 0 | 4 | 3 | `0/0/0/0` |
| `Col(5)` | 5 | 1 | 0 | 1 | 0 | `10 = 10` | 12 | 0 | 2 | `0/0/0/5` |
| `ConvQuad(4)` / `IntQuad(4)` | 4 | 6 | 6 | 0 | 3 | `14 = 14` | 0 | 4 | `4 / 3` | `1/0/0/0` vs `0/1/0/0` |
| `Grid(3x3)` | 9 | 20 | 12 | 8 | 9 | `58 = 58` | 16 | 20 | 4 | `70/8/48/0` |
| `KellyMoser(7)` | 7 | 9 | 3 | 6 | **0** | `32 = 32` | 12 | 16 | 3 | `9/2/24/0` |

### 2.2 Terras Point Clouds $P(Q_k^{(q,d)})$: Sign-Flip Reversal, Mod-4 Diagonal Dichotomy, & LSB > MSB Refutation (`[P]+[C]+[R]`)

**Theorem 332.2 (Terras LSB Sign-Flip Chirotope Reversal & Mod-4 Diagonal Dichotomy `[P]`):**
1. *Sign-Flip Reversal:* Since $Q_k^{(q,-d)}(2^k - x) = Q_k^{(q,+d)}(x)$ on $\{1,\dots,2^k-1\}$, the orientation-reversing horizontal reflection $(x, y) \mapsto (2^k - x, y)$ maps $P(Q_k^{(q,+d)})$ onto $P(Q_k^{(q,-d)})$, forcing
   $$\chi_3^{(q,-d)}(i, j, k) = -\chi_3^{(q,+d)}(2^k - i, 2^k - j, 2^k - k) \qquad \forall\, 1 \le i < j < k \le 2^k - 1,$$
   and making $(|\mathcal{L}|, t_k, \mathrm{Mel}, |\mathcal{T}|, \Delta\mathcal{T}, p_3, \text{hull}, \text{Radon})$ identical across every $(q, \pm d)$ LSB pair (`0 / 178,784` triple mismatches across $k=3..6$). Under MSB bit-conjugation $\widetilde{Q}_k(y) = \mathrm{rev}_k(Q_k(\mathrm{rev}_k(y)))$, reflection fails on **`16 / 16` pairs** (`[R]`).
2. *Mod-4 Fixed-Point Diagonal Law:* Because $Q_k(2m) = 2 Q_{k-1}(m)$ and $Q_k(2m+1) = 1 + 2 Q_{k-1}(qm + \frac{q+d}{2})$, an odd fixed point requires bit-1 agreement $m \equiv qm + \frac{q+d}{2} \pmod 2 \iff q + d \equiv 0 \pmod 4$. Hence:
   - Whenever **$q + d \equiv 2 \pmod 4$** (`3x-1, 3x-5, 5x+1, 7x-1`), $\mathrm{fp}(Q_k) = \mathrm{fp}(\widetilde{Q}_k) \equiv 1$ (uniquely $x = 2^{k-1}$) for all $k \ge 1$ (`0` errors across all `32` clouds).
   - Whenever **$q + d \equiv 0 \pmod 4$**, `3x+1` and `7x+1` build unboundedly growing fixed-point diagonals $y = x$ (`fp = 5, 9, 15, 21` and `5, 7, 11, 17` for $k=3..6$, preserved identically by bit-reversal conjugation on MSB). On LSB, sign-flip reflection turns the $y = x$ diagonal of `(q, +d)` into the identical-size anti-diagonal $x + y = 2^k$ of `(q, -d)`; on MSB, $\mathrm{rev}_k$ shatters $x + y = 2^k$ (collapsing `3x-1` at $k=6$ from `kmax = 21`, $\Delta\mathcal{T} = 808$ down to `kmax = 6`, $\Delta\mathcal{T} = 282$).
3. *Sharp Refutation of MSB Collinearity Explosion (`[R]`):* Contrary to the naive guess that MSB cograph separability amplifies collinearity, **LSB homothety $Q_k(2m) = 2 Q_{k-1}(m)$ preserves every affine line dilation whereas bit-reversal $\mathrm{rev}_k$ breaks non-diagonal lines**, so **$\Delta\mathcal{T}(\text{LSB}) > \Delta\mathcal{T}(\text{MSB})$ on `32 / 32` (`100%`) pairs across $k = 3..6$**! Notably, `k=3 MSB 5x+1` reaches exact general-position convexity (`dT = 0`, `hull = 7`, sharp Levi–Shannon equality `p3 = n = 7`).

| $k$ ($n$) | Mode | Map | $|\mathcal{L}|$ | $t_2$ | $t_{\ge 3}$ | $k_{\max}$ | $\mathrm{fp}$ | Mel | $|\mathcal{T}|$ | $\Delta\mathcal{T}$ ($\Delta\mathcal{T}\%$) | $p_3$ | Hull | Radon `(C/I/3c/4c)` |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 3 (7) | LSB | `3x±1, 3x±5, 7x±1` | 10 | 8 | 2 | 5 | `5 / 1` | 3 | 30 | `14 (33.3%)` | 12 | 4 | `3/3/24/5` |
| 3 (7) | LSB | `5x±1` | 15 | 12 | 3 | 3 | `1 / 3` | 9 | 38 | `6 (14.3%)` | 12 | 6 | `21/2/12/0` |
| 3 (7) | MSB | `3x+1 / 3x-1 / 5x+1` | `12 / 19 / 21` | `11 / 18 / 21` | `1 / 1 / 0` | `5 / 3 / 2` | `5 / 1 / 1` | `6 / 15 / 18` | `32 / 42 / 44` | `12 / 2 / 0` (`28.6 / 4.8 / 0.0%`) | `10 / 8 / 7` | `4 / 5 / 7` | `6/4/20/5` vs `35/0/0/0` |
| 4 (15) | LSB | `3x±1` / `5x±1` / `3x±5, 7x±1` | `56 / 61 / 67` | `48 / 51 / 60` | `8 / 10 / 7` | `9 / 6 / 7` | `9,1 / 1,3 / 7,1` | `39 / 41 / 51` | `142 / 158 / 162` | `70 (33.3%) / 54 (25.7%) / 50 (23.8%)` | `38 / 40 / 37` | `7 / 6 / 7` | `474/177/588/126` (`3x±1`) |
| 4 (15) | MSB | `3x+1 / 3x-1 / 5x+1 / 7x-1` | `66 / 89 / 86 / 95` | `63 / 84 / 81 / 90` | `3 / 5 / 5 / 5` | `9 / 4 / 4 / 3` | `9 / 1 / 1 / 1` | `54 / 79 / 75 / 87` | `152 / 194 / 190 / 202` | `60 (28.6%) / 18 (8.6%) / 22 (10.5%) / 10 (4.8%)` | `28 / 36 / 33 / 38` | `8 / 6 / 5 / 7` | `561/150/528/126` (`3x+1`) |
| 5 (31) | LSB | `3x±1` / `5x±1` / `7x±1` / `3x±5` | `287 / 293 / 308 / 342` | `263 / 258 / 278 / 310` | `24 / 35 / 30 / 32` | `15 / 7 / 11 / 7` | `15,1 / 1,3 / 11,1 / 7,1` | `240 / 230 / 254 / 290` | `664 / 708 / 720 / 784` | `268 (28.8%) / 224 (24.1%) / 212 (22.8%) / 148 (15.9%)` | `132 / 144 / 161 / 159` | `7..11` | `15017/6192/8868/1388` |
| 5 (31) | MSB | `3x+1 / 3x-1 / 7x+1 / 3x-5` | `323 / 386 / 343 / 419` | `306 / 365 / 314 / 399` | `17 / 21 / 29 / 20` | `15 / 6 / 11 / 4` | `15 / 1 / 11 / 1` | `289 / 351 / 299 / 394` | `710 / 838 / 770 / 884` | `222 (23.9%) / 94 (10.1%) / 162 (17.4%) / 48 (5.2%)` | `120 / 146 / 131 / 134` | `5..8` | `15715/6495/7888/1367` |
| 6 (63) | LSB | `3x±1 / 5x±1 / 7x±1 / 3x±5` | `1398 / 1350 / 1416 / 1478` | `1313 / 1215 / 1304 / 1342` | `85 / 135 / 112 / 136` | `21 / 10 / 17 / 9` | `21,1 / 1,3 / 17,1 / 7,1` | `1244 / 1136 / 1240 / 1284` | `3100 / 3124 / 3180 / 3340` | **`808 (20.7%) / 784 (20.1%) / 728 (18.6%) / 568 (14.5%)`** | `532 / 631 / 618 / 692` | `9..12` | — |
| 6 (63) | MSB | `3x+1 / 3x-1 / 7x+1 / 3x-5` | `1530 / 1713 / 1557 / 1742` | `1458 / 1643 / 1462 / 1655` | `72 / 70 / 95 / 87` | `21 / 6 / 17 / 5` | `21 / 1 / 17 / 1` | `1414 / 1611 / 1424 / 1640` | `3288 / 3626 / 3376 / 3684` | `620 (15.9%) / 282 (7.2%) / 532 (13.6%) / 224 (5.7%)` | `448 / 545 / 497 / 522` | `6..8` | — |
| 6 (63) | Rand | Uniform perm. (`50` trials) | — | `1838.1` | `35.6` | `4.14` | `1.0` | — | `3825.8` | **`82.2 (2.10%)`** (`k=3..5: 6.62, 4.87, 3.32%`) | `628.9` | — | — |

---

## 3. Stage 2 — Graphic Oriented Matroids: Exact Bivariate Tutte $T_G(x,y)$ & Reorientations (`p2_graphic_tutte_reorientations.c`)

### 3.1 Five-Way Exact Engine Certification (`[C]`)

We combine **Engine A** (exact `__int128` deletion–contraction with Tarjan biconnected-block factorization, loop peeling, cut-bundle parallel reduction, degree-2 series reduction, and cycle base cases) with **Engine B** (exact $O(n^2 2^n)$ ranked subset-convolution of the dichromatic polynomial $Z_G(q, v) = q v^{n-1} T_G(1 + q/v, 1 + v)$ modulo two 61-bit primes $P_1 = 2^{61}-1, P_2 = 2^{61}-45$ combined via 122-bit CRT, handling arbitrarily dense $n \le 15$ graphs such as $m = 80$). On all 8 benchmarks ($K_4, K_5, K_{3,3}, Q_3$, Petersen $P_{10}$, $\mathcal{G}_5(3,1)$, $\mathcal{G}_7(3,1)$, $Q_3$ LSB) plus `Q4_LSB(3x+1)` ($m=25$), **Deletion–Contraction == Las Vergnas Basis-Activity $\sum_B x^{ia(B)}y^{ea(B)}$ == Kirchhoff Bareiss Matrix-Tree == Brute-Force Orientation Enumeration == 122-bit CRT** with **`0` errors** across all 7 invariants ($\kappa = T(1,1)$, $a = T(2,0)$, $c = T(0,2)$, unique-source $T(1,0)$, dual $T(0,1)$, Crapo $\beta = [x^1 y^0]T = [x^0 y^1]T$, forests $T(2,1)$, connected subgraphs $T(1,2)$, and all-terminal reliability $R_G(1/2) = 2^{-m}T(1,2)$).

### 3.2 Schreier Primal-vs.-Dual Dichotomy & Universal MSB Totally-Cyclic Annihilation (`[P]+[C]`)

**Theorem 332.3 (Schreier Multigraph Loop Annihilation & Sign-Flip Tutte Invariance `[P]`):**
Every 2-out-regular Collatz Schreier multigraph $\mathcal{G}_p^{\mathrm{multi}}(q, d)$ ($2p$ edges on $\mathbb{Z}/p\mathbb{Z}$) contains the self-loop $0 \mapsto 0 \cdot 2^{-1} \equiv 0 \pmod p$ (and, whenever $p \nmid (q-2)$, a second self-loop at $r^* \equiv -d(q-2)^{-1} \pmod p$). Hence $y \mid T_G(x,y)$, forcing $a(\mathcal{G}_p^{\mathrm{multi}}) = T_G(2,0) \equiv 0$ and $\beta \equiv 0$ identically; whenever $p \mid q$ (`G_5(5x+1)`, `G_7(7x+1)`), collapsing the second generator to hub $d/2 \bmod p$ simultaneously creates a bridge ($x \mid T_G$), annihilating **both $a = 0$ and $c = 0$**. Moreover, negation $r \mapsto -r \bmod p$ is a graph isomorphism $\mathcal{G}_p(q,-d) \cong \mathcal{G}_p(q,+d)$, locking exact bivariate Tutte equality $T_{\mathcal{G}_p(q,-d)}(x,y) \equiv T_{\mathcal{G}_p(q,+d)}(x,y)$ (`0` mismatches, simple & multigraph).

**Theorem 332.4 (Universal MSB Terras Bridge & Totally-Cyclic Annihilation `[P]`):**
Because $\widetilde{Q}_k(0) = 0$ is fixed for every odd $(q, d)$ and every $k \ge 1$, every ancestor of leaf `0` in the binary prefix tree $T_k$ is a non-swap ($\oplus$) node. Hence $G_{\mathrm{inv}}(\widetilde{Q}_k^{(q,d)}) = \bigsqcup_{r=1}^k H_r^{(q,d)}$ decomposes into $k$ disconnected dyadic shells $S_r = \{2^{r-1}, \dots, 2^r - 1\}$ with $H_r^{(q,d)}$ independent of $k$. Let $r_0 \ge 2$ be the smallest $r$ with $Q_r^{(q,d)} \neq \mathrm{id}$ ($r_0 = 2$ if $q+d \equiv 2 \pmod 4$, $r_0 = 3$ for all canonical maps with $q+d \equiv 0 \pmod 4$). Since $Q_{r_0}(x) \equiv x \pmod{2^{r_0-1}}$, $\widetilde{Q}_{r_0}$ agrees with the identity on the top $r_0 - 1$ bits and acts on $S_{r_0}$ as a non-empty product of disjoint adjacent transpositions $(2j, 2j+1)$. Thus $H_{r_0}^{(q,d)}$ is a **permanent non-empty union of isolated $K_2$ bridges for every $k \ge r_0$**, forcing $x \mid T_G(x,y)$ and
$$c\bigl(G_{\mathrm{inv}}(\widetilde{Q}_k^{(q,d)})\bigr) = T_G(0, 2) \equiv 0, \qquad T_G(0, 1) \equiv 0, \qquad \beta\bigl(G_{\mathrm{inv}}(\widetilde{Q}_k^{(q,d)})\bigr) \equiv 0 \quad (\forall\, k \ge r_0,\, |E| \ge 2).$$

| Family / Graph | $n$ | $m$ | $\kappa = T(1,1)$ | $a = T(2,0)$ | $c = T(0,2)$ | $a / c$ | $T(1,0) / T(0,1)$ | $\beta$ | $R_G(1/2)$ | Note |
|---|---:|---:|---:|---:|---:|---:|---|---:|---:|---|
| `K4` / `K5` / `K3,3` | `4..6` | `6..10` | `16 / 125 / 81` | `24 / 120 / 230` | `24 / 544 / 102` | `1.00 / 0.22 / 2.25` | `6/6`, `24/51`, `31/20` | `2, 6, 5` | `.594, .711, .400` | `K4` self-dual |
| `Q3` / `P10` | `8, 10` | `12, 15` | `384 / 2,000` | `1,862 / 16,680` | `426 / 1,920` | `4.37 / 8.69` | `133/64`, `704/240` | `11, 36` | `.264, .182` | Primal-biased |
| $\mathcal{G}_5^{\mathrm{simp}}(3x\pm 1)$ / `(3x+5)` / `(7x+1)` | 5 | `5, 6, 7` | `4 / 16 / 24` | `28 / 24 / 60` | `0 / 24 / 24` | `∞ / 1.00 / 2.50` | `3/0`, `6/6`, `10/6` | `0, 2, 2` | `.156, .594, .406` | `3x+5` **self-dual** |
| $\mathcal{G}_7^{\mathrm{simp}}(3x\pm 1, 3x+5)$ / `(5x+1)` | 7 | `10, 8` | `79 / 9` | `378 / 144` | `54 / 0` | `7.00 / ∞` | `24/8`, `4/0` | `1, 0` | `.215, .063` | 2-conn SP (`3x±1`) |
| $\mathcal{G}_{11}^{\mathrm{simp}}(3x\pm 1, 5x+1)$ / `(7x+1)` | 11 | 18 | `7,624 / 6,416` | `55,944 / 46,548` | `9,840 / 8,388` | `5.69 / 5.55` | `1420/548`, `968/388` | `30, 12` | `.164, .153` | Primal-biased |
| $\mathcal{G}_{13}^{\mathrm{simp}}(3x\pm 1)$ / `(5x+1)` / `(7x+1)` | 13 | 22 | `68.4K / 54.3K / 74.1K` | `633.5K / 472.5K / 702.8K` | `115.9K / 98.8K / 114.8K` | `5.47 / 4.78 / 6.12` | `9210/3808` (`3x±1`) | `115, 45, 160` | `.135, .124, .138` | Primal-biased |
| $\mathcal{G}_{13}^{\mathrm{multi}}(3x\pm 1)$ / `(5x+1)` / `(7x+1)` | 13 | 26 | `166.6K / 130.2K / 187.6K` | **`0` (all)** | `2.99M / 2.53M / 3.09M` | **`0.000`** | `0 / 11,215` (`3x±1`) | **`0`** | `.179, .164, .188` | Loop annihilation |
| `Q3_LSB` `3x+1` / `5x-1` / `3x-1` | 7 | `7, 12, 14` | `20 / 288 / 700` | `54 / 702 / 1,080` | `14 / 502 / 2,584` | `3.86 / 1.40 / 0.42` | `8/3, 56/41, 96/101` | `1, 3, 6` | `.359, .352, .430` | Crossover `m∈(12,14)` |
| `Q4_LSB` **`3x+1`** | 15 | **25** | `110,080` | `724,626` | `259,154` | **`2.7961`** | `6,144 / 1,203` | `11` | `.10971` | **Sole primal map!** |
| `Q4_LSB` `3x+5, 7x+1` / `5x+1` | 15 | `45, 49` | `1.56B / 3.62B` | `467.8M / 891.6M` | `6.97T / 87.38T` | `6.7e-5 / 1.0e-5` | `7.90M / -`, `17.03M / -` | `68.5K, 236.6K` | `.469, .369` | Dual dominance |
| `Q4_LSB` `5x-1` / `3x-5, 7x-1` | 15 | `56, 60` | `85.8B / 163.2B` | `5.54B / 8.65B` | `4.43e16 / 4.42e17` | `1.2e-7 / 2.0e-8` | `177.4M / -`, `285.4M / -` | `4.70M, 7.27M` | `.785, .654` | Dual dominance |
| `Q4_LSB` `3x-1` | 15 | **80** | `2.501 × 10^{13}` | `1.352 × 10^{11}` | **`1.118 × 10^{24}`** | **`1.21e-13`** | `7.156B / -` | `384.8M` | **`.96194`** | $10^{13}\times$ dual bias |
| `Q4_MSB` `3x+1 / 3x-1 / 5x+1 / 5x-1` | 15 | `5..30` | `4 / 590K / 37K / 64` | `28 / 778K / 259K / 1.3K` | **`0` (all 8)** | **`∞` (all 8)** | `T01 = 0` (all 8) | **`0` (all 8)** | `.048–.185` | Thm 332.4 |

---

## 4. Stage 3 — Rank-3 & Rank-4 Phase-Cloud Chirotopes on `70,000` 512-Bit Windows (`p3_orbit_chirotopes_rank3_rank4.c`)

### 4.1 Exact Rank-3 Ray-Fan & Rank-4 Plane-Pencil + Skew-Line Coplanarity Theorems (`[P]`)

On any Syracuse trajectory $x_{t+1} = (q x_t + d)/2^{a_t}$ ($d \neq 0$, $x_t > 0$):
- **Theorem 332.5 (Rank-3 Ray-Fan Law & Zero $(2,1)$-Split Lemma `[P]`):** Every 2D phase point $p_t = (x_t, x_{t+1})$ lies on the ray $L_{a_t} : 2^{a_t} y - q x = d$. Because every distinct pair of rays intersects uniquely at $(-d/q, 0)$ (where $y = 0 \neq x_{k+1}$), **no collinear triple of distinct positive trajectory points can have a $(2,1)$ valuation split** ($a_i = a_j \neq a_k$); every collinear triple is either pure ray-fan ($a_i = a_j = a_k$) or all-distinct transverse. Under i.i.d. $\mathrm{Geom}(1/2)$ valuations ($P(a_t = a) = 2^{-a}$), the exact Haar ray-collinearity rate is
  $$p_{\mathrm{ray}, 3} = \sum_{a=1}^{\infty} 2^{-3a} = \frac{1}{7} \approx 14.285714\%, \qquad \lim_{N \to \infty} \frac{\mathbb{E}[\Delta\mathcal{T}_{\mathrm{ray}}(N)]}{N(N-1)} = \sum_{a=1}^{\infty} 4^{-a} = \frac{1}{3} \approx 33.3333\%.$$
- **Theorem 332.6 (Rank-4 Delay-Embedding Plane-Pencil & Skew-Line Coplanarity Explosion `[P]`):** Every 3D delay point $q_t = (x_t, x_{t+1}, x_{t+2})$ lies on the line $L_{a_t, a_{t+1}} = \Pi^{(1)}_{a_t} \cap \Pi^{(2)}_{a_{t+1}}$ where $\Pi^{(1)}_a : 2^a y - qx = d$ and $\Pi^{(2)}_b : 2^b z - qy = d$, with direction $\vec{v}_{a,b} = (2^a/q, 1, q/2^b)$. Two distinct lines $L_{a,b}$ and $L_{a',b'}$ are never parallel and intersect iff $a = a'$ or $b = b'$ (otherwise $y = z = 0 \implies d = 0$, contradiction); hence they are **strictly skew** whenever $a \neq a'$ and $b \neq b'$. Therefore, the **exhaustive structural locus** forcing $\chi_4(t_1, t_2, t_3, t_4) = 0$ is $E_1 \cup E_2 \cup E_3$:
  - $E_1$: all 4 share $a_t$ (in plane $\Pi^{(1)}_a$, Haar prob. $\sum 2^{-4a} = 1/15$);
  - $E_2$: all 4 share $a_{t+1}$ (in plane $\Pi^{(2)}_b$, Haar prob. $1/15$);
  - $E_3$: at least 3 share $(a_t, a_{t+1})$ (3 collinear points on $L_{a,b}$ plus any 4th point).
  For 4 consecutive points $(0,1,2,3)$, $E_3 \subseteq E_1 \cup E_2$ and $P(E_1 \cap E_2) = \sum 2^{-5a} = 1/31$, yielding the exact consecutive floor $p_4^{\mathrm{consec}} = \frac{2}{15} - \frac{1}{31} = \mathbf{47/465 \approx 10.1075\%}$. For 4 non-adjacent points, $P(E_1 \cap E_2) = 1/225$ and $P(E_3 \setminus (E_1 \cup E_2)) = 4(\frac{1}{7} - \frac{1}{15})^2 = \frac{256}{11025}$, yielding the exact asymptotic Rank-4 coplanarity limit:
  $$p_4^{\infty} = \frac{2}{15} - \frac{1}{225} + \frac{256}{11025} = \frac{559}{3675} \approx \mathbf{15.210884\%}.$$

### 4.2 Certified 512-Bit Census (`50,000` Collatz + `20,000` Exact Ray-Fan RW Windows) (`[C]`)

Every sign is evaluated via a rigorous IEEE-754 error-bound filter falling back to exact 1920-bit multi-limb integer determinants on all zeros and near-zeros (self-certified against pure BigInt on `500` $N=8$ windows: `0 / 28,000` R3 errors, `0 / 35,000` R4 errors; `2,974,381` exact BigInt fallbacks across all `70,000` windows).

| $N$ | Model | Wins | R3 $\chi_3=0\%$ (Ray / Trans) | $\Delta\mathcal{T}$ ($\Delta\mathcal{T}\%$) | $t_2 / N$ | R4 $\chi_4=0\%$ (Struct / Trans) | `OT6` `(simp / deg / tot)` |
|---:|---|---:|---|---:|---:|---|---|
| 6 | `3x+1` / `3x-1` / `3x+5` | `5,000` ea | `14.18 / 14.55 / 13.78%` (`0` tr) | `4.02 (13.4%)` | `1.80` | `12.91 / 13.09 / 12.26%` (`0` tr) | `14/32/46`, `15/32/47`, `14/33/47` |
| 6 | `5x+1` / `7x+1` | `5,000` ea | `14.09 / 14.27%` (`0` tr) | `4.04 (13.5%)` | `1.79` | `12.70 / 12.94%` (`0` tr) | `14/32/46`, `15/36/51` |
| 6 | `RW-3x` / `RW-5x` | `5,000` ea | `14.12 / 14.07%` (`0` tr) | `4.04 (13.5%)` | `1.79` | `12.54 / 12.94%` (`0` tr) | `14/33/47`, `14/34/48` |
| 8 | `3x+1` / `5x+1` / `7x+1` | `3,000` ea | `14.27 / 14.44 / 14.61%` (`0` tr) | `9.49–9.62 (17.0–17.2%)` | `2.42–2.43` | `13.80 / 14.01 / 14.07%` (`0` tr) | — |
| 8 | `RW-3x` / `RW-5x` | `3,000` ea | `14.11 / 13.63%` (`0` tr) | `9.45 / 9.18 (16.9 / 16.4%)` | `2.43 / 2.45` | `13.60 / 12.98%` (`0` tr) | — |
| 12 | `3x+1` / `3x-1` / `3x+5` | `1,500` ea | `14.28 / 14.58 / 14.61%` (`0` tr) | `28.05–28.34 (21.3–21.5%)` | `3.71–3.72` | `14.69 / 14.77 / 15.03%` (`0` tr) | — |
| 12 | `5x+1` / `7x+1` / `RW-3x` / `RW-5x` | `1,500` ea | `13.97 / 14.35 / 13.81 / 14.59%` | `27.36–28.29 (20.7–21.4%)` | `3.72–3.75` | `14.13 / 14.52 / 13.74 / 14.99%` | — |
| 16 | `3x+1` / `5x+1` / `7x+1` | `500` ea | `14.23 / 15.14 / 14.24%` (`0` tr) | `56.81 / 59.15 / 56.64 (23.7–24.6%)` | `4.96–5.05` | `14.69 / 15.71 / 14.38%` (`0` tr) | — |
| 16 | `RW-3x` / `RW-5x` | `500` ea | `14.60 / 13.62%` (`0` tr) | `57.16 / 55.33 (23.8 / 23.1%)` | `5.04 / 5.09` | `15.26 / 13.77%` (`0` tr) | — |

*Key Stage 3 Findings:* Across `6,146,000` triples and `13,562,500` quadruples: **`0` transverse collinearities**, **`0` $(2,1)$-split violations**, **`0` Melchior violations**, **`0` structural coplanarity exceptions**, and **`0` transverse coplanarities**. Every Collatz map (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) matches `RW-3x`/`RW-5x` and the proved analytic curves ($1/7$, $\Delta\mathcal{T}\% \to 33.3\%$, $10.11\% \to 15.21\%$) across all $N$, demonstrating that **2D/3D oriented-matroid statistics are completely invariant to contractive vs. expansive drift** (`[H]`). Across all `6,627` general-position $N=6$ windows from all 7 models, **`15 / 16` Aichholzer simple order types** appear (`1,085` convex hexagons `[0]`, `16.4%`); only the rarest $h=3$ nested-triangle type `[5102]` (which occurs at `0.19%` in uniform 2D and `0.22%` on uncoupled ray fans) has `0` hits on coupled trajectories (`[C]`).

---

## 5. Stage 4 — Complete `404 + 3` Real-Cycle Oriented-Matroid & Bivariate Tutte Atlas (`p4_404_cycles_oriented_matroids.c`)

Using the canonical census of **`404` primitive `3x+d` real cycles** ($|d| \le 299$ odd, $3 \nmid d$, $x_{\min} \le 200{,}000$, `5,943` elements, $\max K = 89$) plus **`3` primitive `5x+1` cycles** (`{1,3}`, `{13,33,83}`, `{17,43,27}`): `15` have $K=2$, `22` have $K=3$, `370` have $K \ge 4$, `246` have $K \le 12$, `273` have $K \le 15$, and `326` have $K \le 20$.

### 5.1 Universal Cycle Non-Collinearity Theorem, Exact Certifications, & Extremal Witnesses (`[P]+[C]`)

**Theorem 332.7 (Universal Rank-3 Non-Degeneracy of Cycles `[P]`):** Every real periodic orbit of period $K \ge 3$ of any 1D map $x_{t+1} = f(x_t)$ has a strictly non-collinear 2D phase cloud $P_2(C) = \{(x_t, x_{t+1})\}$ (full rank 3). *Proof:* Collinearity forces $x_{t+1} = \alpha x_t + \beta$ ($\alpha, \beta \in \mathbb{R}$, as $x_t$ are distinct); closing in period $K$ requires $\alpha^K = 1$ (if $\alpha \neq 1$) or $K\beta = 0$ (if $\alpha = 1$), neither of which admits $K \ge 3$ distinct real points (since $\alpha \in \mathbb{R}$ allows only $\alpha = -1$, period $2$). $\square$

- **Zero-Error Full Atlas Certification:** Across all `407` cycles (`1,145,887` R3 triples, `15,227,221` R4 quadruples, `492` $K \le 12$ Tutte polynomials): **`0` collinear $K \ge 3$ cycles**, **`0` GP violations**, **`0` Melchior violations**, **`0` Zaslavsky/sweep/Euler errors** ($K \le 63$), **`0` Levi–Shannon $p_3 < K$ violations**, **`0` $(2,1)$-split violations**, **`0` R4 structural errors**, and **`0` Matrix-Tree errors**.
- **Rare Small-Integer Transverse Coincidences:** Unlike 512-bit walks (`0` transverse), small-integer cycles exhibit exactly **`5` transverse Rank-3 collinearities** (`5` cycles, `0.0024%` of `205,599` zero triples; concrete witness: `3x+79`, $K=20, S=44, x_0=7$, where `(25,77)` [$a=1$], `(67,35)` [$a=3$], and `(91,11)` [$a=5$] all lie on **$x + y = 102$**) and **`6` transverse Rank-4 coplanarities** (`6` cycles, `0.0002%` of `3,160,868` zero quads; e.g. `3x+103`, $K=22, S=45, x_0=23$).
- **Extremal Real Cycles:**
  - *Minimum non-collinear $t_2 / K$ ($K \ge 4$):* 1-circuit `3x-49` ($K=4, S=5, x_0=65$, `{65,73,85,103}`, $a=[1,1,1,2]$), hitting **sharp Melchior equality** $t_2 = 3$, $t_2/K = \mathbf{0.7500}$ (`Mel = 0`).
  - *Maximum Rank-4 coplanarity rate:* 1-circuit `3x-139` ($K=7, S=11, x_0=2059$, $a=[1,1,1,1,1,1,5]$), where 5 points sit on the single line $L_{1,1} \subset \mathbb{R}^3$, forcing **`25 / 35 = 71.43%`** of all quadruples coplanar!
- **Exact Tutte Self-Dual Classification on $K \le 12$ (`246` cycles = `492` graphs):**
  - On $G_{\mathrm{inv}}$: `153` bridge-annihilated ($c=0$), `26` primal ($a>c$), **`51` balanced ($a=c$, `51/51` Tutte self-dual: `49` empty + `2` $K_4$ witnesses `3x+259` [$K=6, x_0=85$] & `3x+269` [$K=5, x_0=431$], $a=c=24$)**, `16` dual ($a<c$).
  - On $G_{\mathrm{oct}}$: `124` bridge-annihilated ($c=0$), `32` primal ($a>c$), **`21` balanced ($a=c$, `21/21` Tutte self-dual: `17` empty + `4` $K_4$ witnesses `3x-49`, `3x-17`, `3x+47`, `3x+71`, $a=c=24$)**, `69` dual ($a<c$).
  - Every balanced ($a=c$) real cycle graph among all `492` $K \le 12$ graphs is strictly Tutte self-dual (`72 / 72`).

### 5.2 Real Cycles vs. `5x` Matched $(K, S)$ Rational Cycle Bridges (`[C]+[H]`)

| Metric | Scope | Real Mean | Bridge Mean | Welch $z$ | Verdict |
|---|---|---:|---:|---:|:---:|
| Rank-3 ordinary-line ratio $t_2 / K$ | $K \ge 4$ (`370 / 1,850`) | `4.7676` | `4.7629` | `+0.02` | Null (`[H]`) |
| Rank-3 Zaslavsky tope deficit $\Delta\mathcal{T}\%$ | $K \ge 4$ (`370 / 1,850`) | `21.3731%` | `21.3050%` | `+0.10` | Null (`[H]`) |
| Rank-3 collinearity rate $\chi_3 = 0\%$ | $K \ge 4$ (`370 / 1,850`) | `15.0353%` | `14.9740%` | `+0.11` | Null (`[H]`) |
| Rank-4 coplanarity rate $\chi_4 = 0\%$ | $K \ge 4$ (`370 / 1,850`) | `14.2988%` | `14.2277%` | `+0.09` | Null (`[H]`) |
| Rank-4 transverse coplanarity rate | $K \ge 4$ (`370 / 1,850`) | `0.0001%` | `0.0000%` | `+1.45` | Null (`[H]`) |
| $G_{\mathrm{inv}}$ $\log(a(G)+1)$ / $\log(c(G)+1)$ | $K = 4..12$ (`209 / 1,045`) | `3.9219` / `1.4881` | `3.7490` / `1.1309` | `+0.70` / `+1.24` | Null (`[H]`) |
| $G_{\mathrm{inv}}$ reliability $R_G(1/2)$ | $K = 4..12$ (`209 / 1,045`) | `0.3361` | `0.3294` | `+0.32` | Null (`[H]`) |
| $G_{\mathrm{oct}}$ $\log(a(G)+1)$ / $\log(c(G)+1)$ | $K = 4..12$ (`209 / 1,045`) | `6.3589` / `4.6566` | `6.3724` / `4.6759` | `-0.05` / `-0.04` | Null (`[H]`) |
| $G_{\mathrm{oct}}$ reliability $R_G(1/2)$ | $K = 4..12$ (`209 / 1,045`) | `0.3718` | `0.3748` | `-0.16` | Null (`[H]`) |

---

## 6. Honest Gate-0 Barrier Assessment (`[H]`)

**Elimination Filter Test 359 Verdict: `0 / 359` global Gate-0 cycle/divergence elimination filters survive.**

1. **Exact Scaling Invariance Kills Rational-vs.-Integer Cycle Separation:** Every matched $(K, S)$ rational cycle bridge $N_t = \sum_{j=0}^{K-1} 3^{K-1-j} 2^{\sum_{r<j} a_{t+r}}$ obeys the **exact same affine ray-fan and plane-pencil equations** $2^{a_t} N_{t+1} - 3 N_t = 2^S - 3^K$ as an integer cycle, and positive scalar rescaling $N_t \mapsto N_t / |2^S - 3^K|$ preserves $\chi_3$, $\chi_4$, $t_k$, $|\mathcal{T}|$, $p_3$, $G_{\mathrm{inv}}$, $G_{\mathrm{oct}}$, and $T_G(x,y)$ **identically**. Consequently, all `11 / 11` oriented-matroid and bivariate Tutte metrics sit at Welch $|z| \le 1.45$ (`|z| \le 0.16` on every Rank-3/Rank-4 and $G_{\mathrm{oct}}$ bulk metric), blind to the integrality denominator $(2^S - 3^K) \mid N_t$.
2. **Sign-Flip & Drift Blindness on Terras, Schreier, and 512-Bit Trajectories:** LSB Terras chirotopes satisfy exact sign-flip reversal (`3x+1` $\leftrightarrow$ `3x-1` anti-isomorphic, identical $t_k, |\mathcal{T}|, p_3$, Radon), and Schreier Tutte polynomials are identically invariant under $d \mapsto -d$. While `3x+1` uniquely preserves primal bias ($a/c = 2.796 > 1$) at $k=4$ LSB due to the 2-adic fixed-point diagonal $\mathrm{fp}(Q_4) = 9$, that local 2-adic phenomenon imposes no obstruction on positive integer cycles. Likewise, all 512-bit Rank-3/Rank-4 chirotope invariants depend solely on the $\mathrm{Geom}(1/2)$ valuation law and cannot distinguish contractive `3x+1` from divergent `5x+1`/`7x+1` or i.i.d. ray-fan walks.
3. **Closure:** Continent 332 is **100% mapped and closed** with `0 LOC` Lean wasted on negative barriers, contributing 7 exact proved oriented-matroid/Tutte theorems (`[P]`), 4 sharp refutations (`[R]`), and complete zero-error exact-arithmetic C11 verification (`[C]`).

---

## 7. Exact-Arithmetic C11 Verification Suite (`[C]`)

All four programs compile cleanly under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and execute end-to-end via `replay.sh` under `(ulimit -v 240000 && timeout 12s ./prog)` with exit code `0` (`22.94s` combined compile + runtime):

| Stage | Source File | Scope & Exact Arithmetic | Certified Invariants (`0` Errors) |
|---|---|---|---|
| **1** | `p1_chirotopes_topes_sg_terras.c` | `6` benchmarks + `64` Terras LSB/MSB clouds ($k=3..6$) + `650` random permutations (`__int128`) | `1,841,920` GP checks, `0` Zaslavsky/sweep/Euler/Melchior/$p_3$/sign-flip/mod-4 errors |
| **2** | `p2_graphic_tutte_reorientations.c` | `8` benchmarks + `40` Schreier simple/multigraphs ($p=5..13$) + `32` Terras $G_{\mathrm{inv}}$ ($k=3,4$, `__int128` + 122-bit CRT) | Five-way DC == LV == MT == Brute == CRT (`0` errors), `0` Schreier flip errors, `0` $k=4$ CRT xchk errors |
| **3** | `p3_orbit_chirotopes_rank3_rank4.c` | `50,000` 512-bit Collatz + `20,000` exact ray-fan RW windows ($N=6,8,12,16$, 1920-bit BigInt fallback) | `0 / 63,000` self-cert errors, `2,974,381` exact BigInt fallbacks, `0` transverse R3/R4, `0` $(2,1)$-split/Melchior errors |
| **4** | `p4_404_cycles_oriented_matroids.c` | Complete `404 + 3` real cycles (`5,943` `3x+d` elements) + `492` $K \le 12$ Tutte polynomials vs. `5x` rational bridges | `16,373,108` exact cycle chirotopes, `0` GP/Melchior/sweep/$p_3$/split/R4/MT errors, `11/11` Welch $|z| \le 1.45$ |
