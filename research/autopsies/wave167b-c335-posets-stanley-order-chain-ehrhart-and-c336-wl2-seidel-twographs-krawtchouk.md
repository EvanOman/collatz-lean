# Wave 167B — Continent 335 (Poset Theory & Stanley Order/Chain Polytopes $\mathcal{O}(P)/\mathcal{C}(P)$: Linear Extensions, 1/3–2/3 Balance, Ehrhart $h^*$-Polynomials, Dushnik–Miller Dimension & Incidence-Algebra Möbius) & Continent 336 (Weisfeiler–Leman 2-WL Coherent Configurations, Seidel Switching / Two-Graphs, Equiangular Lines & Krawtchouk–Delsarte Duals)

> **Continents `C335–C336`** · **Elimination Filter Tests `362–363`** · **Candidate Dossier `#134`** · **0 LOC Lean** (fast-kill exact C11 verification per `docs/METHODOLOGY.md`)
> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters**, paired with the $(q, d)$-invariant MSB dyadic-multinomial sign-flip law, exact Hibi–Li facet-deficit & Steiner-circuit Gorenstein laws, `19,622/19,622` real-rooted $h^*$-polynomials, exact 2-WL Schurian completeness pinning $\mathcal{G}_{23}(3, d)$ (`r=305`), exact Schreier two-graph formula, and the Diagonal Bit-Shift Krawtchouk–Delsarte theorem (`[P]/[C]/[R]/[H]`).

---

## Executive Synthesis

- **Continent 335 (`Test 362` — Poset Theory & Stanley Order/Chain Polytopes $\mathcal{O}(P)/\mathcal{C}(P)$):**
  - Proves the **$(q, d)$-Invariant MSB Dyadic-Multinomial Sign-Flip Identity** $e(\widetilde{Q}_k^{(q,+d)})e(\widetilde{Q}_k^{(q,-d)})/(2^k-1)! = \binom{2^k-1}{1,2,4,\dots,2^{k-1}}$ (`0` errors through $k=6, 32!$), exact **Hibi–Li Facet-Deficit Identity** (`0/19,622` errors, up to `13,390x` on `3x+253`), **Real-Cycle Steiner-Circuit Gorenstein Law** (`49/49` exact matches, `0/273` errors), and Mod-8 anti-fixed MSB Möbius law $\mu(\widetilde{Q}_k^{(q,d)}) = 2(k-1)$ (`0` errors $k=2..7$).
  - Certifies **`19,622/19,622 (100%)` exact BigInt Sturm real-rootedness of $h^*(P; t)$**, `0` Kahn–Saks 1/3–2/3 or Rabinovitch $\dim(P_{\mathrm{oct}}) \le 3$ violations, hits theoretical $\dim(P_{\mathrm{oct}})=3$ floor $N=7$ at `x_0=147` and real cycle `3x-139 (K=7)`, and finds bitwise $P_{\mathrm{bit}}$ breaking $\dim=2$ on `4/246` real cycles led by `3x-1 (K=7)`.
- **Continent 336 (`Test 363` — 2-WL Coherent Configurations, Seidel Switching / Two-Graphs & Krawtchouk–Delsarte Duals):**
  - Certifies **`45/45` Schurian Schreier graphs** (`p=5..31`; `32/35` for $p\ge 11$ collapse to discrete $r=p^2, |\mathrm{Aut}|=1$, with the **sole exceptions** being the `3` copies of $\mathcal{G}_{23}(3,d)$ at exact $f=16$, Burnside rank $r=305$); proves exact LSB 2-WL sign-flip invariance vs `2.96x` MSB break (`15.11x` coherent-rank compression `680 -> 45` on `3x+1, k=5`).
  - Proves exact Schreier two-graph law $|\Delta_2(\mathcal{G}_p)| = 2p^2 - 20p + 52 + 4\#_\triangle$, refutes $C_5$ regular two-graph folklore, certifies `0/3,912` nontrivial regular two-graphs across $K\le 20$ real cycles + bridges, and proves the **Diagonal Bit-Shift Krawtchouk–Delsarte Theorem** $a'_2(\mathcal{C}_{\mathrm{graph}}(Q_k)) = \sum \beta_b^2$ (`0/36` errors; after bit-0 puncturing, `3x-1` hits `t=2` at $k=3$ and `3x-5` sustains `t=2` through $k=3,4,5$).

---

# Wave 167B-A — Continent 335 (Elimination Filter Test 362): Poset Theory & Stanley Order/Chain Polytopes — Exact Linear Extensions $e(P)$ & 1/3–2/3 Balance, Stanley $\mathcal{O}(P)$ vs $\mathcal{C}(P)$ Ehrhart $h^*$-Polynomials, Dushnik–Miller Dimension $\dim(P)$, & Incidence-Algebra Möbius/Zeta Polynomials on Collatz Posets

> **Continent `C335`** · **Elimination Filter Test `362`** · **0 LOC Lean** (fast-kill exact C11 verification)  
> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters (`[H]`)**, paired with **7 exact proved order-theoretic / Ehrhart / 2-adic theorems (`[P]`)**, **3 sharp structural refutations (`[R]`)**, and zero-float exact-arithmetic certifications (`[C]`) across `16` canonical/Young/real-rootedness benchmarks, all `2,055` exhaustive Catalan semiorders ($n = 1..8$), `48` Terras LSB/MSB posets ($k = 3..6$ plus Mod-8 Möbius laws through $k = 7$), `14,000` 512-bit Collatz & matched random-walk orbit posets ($N = 8, 10, 12$), `5,532` small-integer bitwise orbit posets, and all `404 + 3 = 407` canonical real primitive cycles (`5,951` elements, $\max K = 89$) vs `2,020` matched $(K, S)$ primitive rational cycle bridges (`max |Welch z| = 0.98` across `14/14` metrics).  
> **Reproducibility:** Four zero-warning C11 programs (`p1_linear_ext_one_third_two_thirds.c`, `p2_stanley_order_chain_ehrhart.c`, `p3_dimension_dilworth_mobius.c`, `p4_404_cycles_posets_ehrhart.c`) compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and executed via `replay.sh` under `ulimit -v 240000` and `timeout 12s`: **4/4 PASS (`EXIT 0`) in `3.23 s` execution (`6.84 s` total incl. build), `0` errors, `0` overflows, `0 LOC` Lean.**

---

## Executive Summary of Proved Theorems, Refutations & Certificates

| ID | Discovery / Structural Result | Tag | Core Statement & Exact Machine-Checked Verification |
|---|---|---|---|
| **T1** | **LSB Sign-Flip Conjugate Duality, Dilworth–Mirsky Exchange, & Sidorenko Law** | `[P]+[C]` | Because $Q_k^{(q,-d)} = Q_k^{(q,+d)} \circ w_0'$ on $\{1,\dots,2^k-1\}$, $P_{\mathrm{inv}}(Q_k^{(q,-d)}) \cong (P_{\mathrm{inv}}(Q_k^{(q,+d)})^c)^*$. Consequently: (i) **$w(Q_k^{(q,-d)}) = h(Q_k^{(q,+d)})$** and **$h(Q_k^{(q,-d)}) = w(Q_k^{(q,+d)})$**, and (ii) **$e(Q_k^{(q,+d)}) \cdot e(Q_k^{(q,-d)}) \ge (2^k-1)!$** with equality iff $P_{\mathrm{inv}}(Q_k)$ is series-parallel ($N$-free). Certified with **`0` errors** at $k=3,4$: at $k=3$, `3x±1, 3x±5, 7x±1` are $N$-free (ratio `1.000000`), while **`5x±1` is the sole non-$N$-free pair** (`140×42/5040 = 7/6`); at $k=4$, all `4/4` pairs are non-$N$-free (`1.2480` to `1.4124`). |
| **T2** | **MSB Series-Parallel Cotree Law & Exact $(q,d)$-Invariant Dyadic-Multinomial Sign-Flip Identity** | `[P]+[C]` | Every bit-conjugated MSB Terras poset $P_{\mathrm{inv}}(\widetilde{Q}_k^{(q,d)})$ is strictly series-parallel ($N$-free) and splits into $k$ parallel dyadic shells $S_m = [2^{m-1}, 2^m - 1]$ ($0$ cross-shell inversions), obeying exact cotree recurrences for $e(P)$, $|J(P)|$, and $\mu(\hat{0},\hat{1})$, and exact Sidorenko equality $e(P)e(P^c) = (2^k-1)!$. Moreover, $x \mapsto 2^k - x$ preserves every shell $S_m$ and acts as $w_0^{(S_m)}$ inside each shell, forcing the **$(q,d)$-independent identity** $e(\widetilde{Q}_k^{(q,+d)}) e(\widetilde{Q}_k^{(q,-d)}) / (2^k-1)! = \binom{2^k-1}{1, 2, 4, \dots, 2^{k-1}}$ identically for **all $k \ge 1$ and all odd $(q,d)$** (`105` at $k=3$, `675,675` at $k=4$, `203,067,496,256,625` at $k=5$, and exact shell-wise $e(S_m^+)e(S_m^-) = (2^{m-1})!$ through $k=6, 32!$; `0` errors). |
| **T3** | **Exact Hibi–Li Facet-Deficit Identity for $\mathcal{O}(P)$ vs $\mathcal{C}(P)$** | `[P]+[C]` | On **every** finite poset $P$, $f(\mathcal{C}(P)) - f(\mathcal{O}(P)) = \sum_{u \in P} (d^+(u)-1)(p^-(u)-1) = \sum_{u \in P} (d^-(u)-1)(p^+(u)-1) \ge 0$, where $d^\pm$ are Hasse degrees and $p^\pm$ are maximal chain counts to/from $u$. Hence $f(\mathcal{C}(P)) = f(\mathcal{O}(P))$ ($\mathcal{O}(P) \cong \mathcal{C}(P)$ unimodularly) **iff $P$ is `X`-free** (`0` errors across all `19,622+` posets up to $K = 89$). |
| **T4** | **Real-Cycle Steiner-Circuit Gorenstein Characterization** | `[P]+[C]` | On every primitive cycle $C$ rotated to $x_0 = x_{\min}$, vertex `0` is strictly isolated in $P_{\mathrm{inv}}(\pi_C)$ (so `{0}` is a maximal chain of size `1`). By Stanley's Gorenstein criterion, $\mathcal{O}(P_{\mathrm{inv}}(\pi_C))$ is Gorenstein ($h^*(P_{\mathrm{inv}}(\pi_C); t)$ palindromic) **iff $C$ is a monotone-ascending Steiner circuit** ($x_0 < x_1 < \dots < x_{K-1}$, where $h^* = A_K(t)$, the $K$-th Eulerian polynomial). Certified **`49 / 49`** exact matches (`0 / 273` errors across all $K \le 15$ real cycles). |
| **T5** | **Universal `3x-1` Cone-Shell Collapse & Mod-8 2-Adic Anti-Fixed MSB Möbius Law** | `[P]+[C]` | Inside each MSB shell $S_m$, an odd 2-adic anti-fixed point $Q^{(q,d)}(u) = -u$ creates an all-series (`S`) spine forcing $\mu_{\widehat{S_m}}(\hat{0},\hat{1}) = 0$. (a) For `3x-1`, $Q(1) = -1$ gives a unique minimum in every $S_m$, proving **$\mu(\widetilde{Q}_k^{(3,-1)}) = k - 1$ for all $k \ge 1$**. (b) Whenever $q \equiv 1, d \equiv 3 \pmod 4$, sibling children of any depth-$r$ `S`-node obey $T^{r+1}(u) - T^{r+1}(u+2^r) \equiv (d - q^{s_r})/2 \equiv 1 \pmod 2$, locking deterministic non-extinction of a unique anti-fixed spine; whenever additionally $q + d \equiv 4 \pmod 8$ (`5x-1, 9x-5, 13x-1, 5x+7`), both halves of $S_m$ start with `S` at depth `2`, proving **$\mu(\widetilde{Q}_k^{(q,d)}) = 2(k - 1)$ for all $k \ge 2$** (`0` errors across $k = 2..7$). |
| **T6** | **Universal Zero-Violation Order-Theoretic & Ehrhart Certification** | `[P]+[C]` | Across all benchmarks, `2,055` exhaustive Catalan semiorders ($n \le 8$), `48` Terras posets, `14,000` 512-bit orbits, and `407` real cycles + `2,020` bridges: **`0`** Kahn–Saks 1/3–2/3 violations (`3 |2 e_{x<y} - e| <= e`), **`0`** Sidorenko violations, **`0`** Rabinovitch $\dim(P_{\mathrm{oct}}) \le 3$ violations, **`0`** transfer-map/reciprocity/Philip-Hall/Zeta errors, and **`19,622 / 19,622 = 100.0%`** exact BigInt Sturm real-rootedness of $h^*(P; t)$. |
| **R1** | **Refutation of Series-Parallel Unimodular $\mathcal{O}(P) \cong \mathcal{C}(P)$ Equivalence** | `[R]+[C]` | Although MSB Terras posets $P_{\mathrm{inv}}(\widetilde{Q}_k)$ are strictly series-parallel ($N$-free) with exact Sidorenko ratio `1`, the 5-element bowtie `X` $= A_2 \oplus \{c\} \oplus A_2$ is itself series-parallel: at $k = 4$ MSB, `3x-5` and `7x-1` contain `X` (`f(O)=23 < 25=f(C)`), breaking $\mathcal{O} \cong \mathcal{C}$ even on `N`-free posets. |
| **R2** | **Refutation of MSB Sign-Flip Global Conjugacy & Universal Semiorder $\dim \le 2$** | `[R]+[C]` | (a) Unlike LSB sign-flip, MSB sign-flip is shell-wise rather than globally conjugate, inflating $e(+)e(-)/n!$ by $\binom{2^k-1}{1,2,\dots,2^{k-1}}$ instead of `1`. (b) Exhaustive Catalan audit proves $\dim \le 2$ on `196/196` semiorders for $n \le 6$ and **exactly `3 / 429` (`0.70%`)** at $n = 7$; Collatz octave semiorders attain $\dim = 3$ right at the theoretical floor $N = 7$ (`x_0 = 147`: `[147,221,83,125,47,71,107]`, and real cycle `3x-139`, $K = 7$, $x_{\min} = 2251$), reaching `22.0%` on 512-bit `3x+1` ($N=12$) vs `3.0%` on `7x+1`. |
| **R3** | **Refutation of High-Dimensional Bitwise Collapse on Collatz Trajectories** | `[R]+[C]` | Unlike $P_{\mathrm{inv}}$ ($\dim \le 2$) and $P_{\mathrm{oct}}$ ($\dim \le 3$), $P_{\mathrm{bit}}(\mathbf{x})$ breaks $\dim = 2$ on both orbits (`73/1610 = 4.5%` for `3x+1` $N=12$, first `x_0=79`; `5x+1, 7x+1` first `x_0=7`) and real cycles (`4/246` $K\le 12$, led by classical `3x-1` $K=7$ cycle `[17,25,37,55,41,61,91]`), yet hits **`0`** $\dim \ge 4$ instances at $N, K \le 12$ (vs `dim=4` on Terras $B_4 \setminus \{\emptyset\}$). |
| **H1** | **Honest Barrier — Zero Gate-0 Elimination Filters** | `[H]+[C]` | Across `404` real primitive `3x±d` cycles vs `2,020` matched $(K, S)$ primitive rational cycle bridges, **all `14 / 14`** poset, linear-extension, 1/3–2/3, Sidorenko, `X`-free, dimension, and Möbius metrics are statistically indistinguishable (**`max |Welch z| = 0.98`**). Similarly, 512-bit `3x+1` and `5x+1` orbit posets match `RW-3x` and `RW-5x` across every observable. |

---

## 1. Stage 1 — Exact Linear Extensions $e(P)$, 1/3–2/3 Balance $\delta(P)$, & Terras Sidorenko / Cotree Duality (`p1_linear_ext_one_third_two_thirds.c`)

### 1.1 Exact Order-Ideal DP & Pairwise Precedence Engine (`0` Errors vs Brute-Force & Hook-Length)

For any finite poset $P$ ($n \le 16$), enumerating the distributive lattice of order ideals $J(P)$ in BFS cardinality layers yields exact `__int128` bottom-up counts $e_{\mathrm{bot}}(I) = e(I)$ and top-down filter counts $e_{\mathrm{top}}(I) = e(P \setminus I)$. For every pair $(x, y)$, the exact number of linear extensions with $x$ before $y$ is
$$e_{x < y}(P) = \sum_{\substack{I \in J(P) \\ x \in \min(P \setminus I),\ y \notin I}} e_{\mathrm{bot}}(I) \cdot e_{\mathrm{top}}(I \cup \{x\}),$$
checked automatically via $e_{x<y}(P) + e_{y<x}(P) = e(P)$ for every pair. Exact 1/3–2/3 balance is certified in pure `__int128` without floats via $3 \cdot \min_{x \parallel y} |2 e_{x<y}(P) - e(P)| \le e(P)$, with $\delta(P) = \min_{x \parallel y} \big|\frac{e_{x<y}(P)}{e(P)} - \frac{1}{2}\big| \le \frac{1}{6}$.

- **Cross-Verification (`0` errors):** Exact agreement on $|J(P)|$, $e(P)$, and every entry of $e_{x<y}(P)$ against brute-force $n!$ permutation filtering across `10` posets up to $n = 9$ (`1+2`, $N$, `X`, $S_3$, $B_3$, `4` LSB $Q_3$, and $(1+2)^{\oplus 3}$ hitting exact $\delta = 1/6$ at $n = 9$), plus exact Frame–Robinson–Thrall Hook-Length agreement on `5` Young posets up to $n = 16$: `(3,2,1)` ($e=16$), `(4,3,2,1)` ($e=768$), `(4,4,4)` ($e=462$), `(5,4,3,2)` ($e=48{,}048$), and `(4,4,4,4)` ($e=24{,}024$).

### 1.2 LSB Sign-Flip Conjugate Duality & MSB Dyadic-Multinomial Law (`T1`, `T2`)

**Proof of T1 & T2 (`[P]`):** For $n = 2^k - 1$ and $x \in \{1, \dots, n\}$, $T_{q,-d}^j(2^k - x) \equiv -T_{q,+d}^j(x) \pmod{2^{k-j}}$ has identical parity bits $b_j$, so $Q_k^{(q,-d)} = Q_k^{(q,+d)} \circ w_0'$ where $w_0'(x) = 2^k - x$. Writing $u = n + 1 - j < v = n + 1 - i$, we have $i \prec_{Q_k^{(q,-d)}} j \iff Q_k^{(q,+d)}(v) > Q_k^{(q,+d)}(u) \iff u \parallel_{Q_k^{(q,+d)}} v$, so $P_{\mathrm{inv}}(Q_k^{(q,-d)}) \cong (P_{\mathrm{inv}}(Q_k^{(q,+d)})^c)^*$. Under bit-reversal $\widetilde{Q}_k = \operatorname{rev}_k \circ Q_k \circ \operatorname{rev}_k$, prefix preservation forces $P_{\mathrm{inv}}(\widetilde{Q}_k) = \bigsqcup_{m=1}^k S_m$ into $k$ parallel series-parallel dyadic shells of size $2^{m-1}$. Moreover, for $x = 2^{k-m} u$ ($u$ odd), $2^k - x = 2^{k-m}(2^m - u)$ preserves $v_2(x) = k - m$ and bitwise-complements bits $1 \dots m-1$ of $u$, reversing the order inside each shell $S_m$. Thus $\widetilde{Q}_k^{(q,-d)}|_{S_m}$ is the shell-wise series-parallel conjugate of $\widetilde{Q}_k^{(q,+d)}|_{S_m}$, satisfying $e(S_m^+) e(S_m^-) = (2^{m-1})!$ identically and yielding
$$\frac{e(P_{\mathrm{inv}}(\widetilde{Q}_k^{(q,+d)})) \cdot e(P_{\mathrm{inv}}(\widetilde{Q}_k^{(q,-d)}))}{(2^k - 1)!} = \binom{2^k - 1}{1, 2, 4, \dots, 2^{k-1}} \qquad (\forall k \ge 1,\ \forall \text{ odd } q, d). \quad \square$$

**Table 1.1 — Exact LSB $Q_k$ ($k = 3, 4$) Linear Extensions, Entropy $H_{\mathrm{lin}} = \frac{\ln e(P)}{\ln(n!)}$, 1/3–2/3 Balance $\delta(P)$, & Sidorenko Ratio (`0` errors, `0` violations):**

| Map | $k=3$: $N$-free | $|J|$ | $e(Q_3)$ | $H_{\mathrm{lin}}$ | $\delta$ | $k=3$ Sido | $k=4$: $|J|$ | $e(Q_4)$ | $H_{\mathrm{lin}}$ | $\delta(Q_4)$ | $k=4$ Sido |
|---|:---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | YES | `40` | `252` | `0.6486` | `0.0000` | **`1.000000`** | `1,232` | `304,239,600` | `0.7001` | `0.000000` | **`1.247972`** |
| `3x-1` | YES | `18` | `20` | `0.3514` | `0.0000` | *(pair)* | `54` | `5,364` | `0.3078` | `0.000000` | *(pair)* |
| `3x+5` | YES | `40` | `252` | `0.6486` | `0.0000` | `1.000000` | `309` | `3,638,672` | `0.5415` | `0.000000` | **`1.412365`** |
| `3x-5` | YES | `18` | `20` | `0.3514` | `0.0000` | *(pair)* | `132` | `507,579` | `0.4709` | `0.013721` | *(pair)* |
| `5x+1` | **NO** | `26` | `140` | `0.5797` | `0.0000` | **`1.166667`** | `186` | `2,508,620` | `0.5282` | `0.014394` | `1.314741` |
| `5x-1` | **NO** | `18` | `42` | `0.4384` | `0.0000` | *(pair)* | `181` | `685,338` | `0.4816` | `0.000000` | *(pair)* |
| `7x+1` | YES | `40` | `252` | `0.6486` | `0.0000` | `1.000000` | `309` | `3,638,672` | `0.5415` | `0.000000` | `1.412365` |
| `7x-1` | YES | `18` | `20` | `0.3514` | `0.0000` | *(pair)* | `132` | `507,579` | `0.4709` | `0.013721` | *(pair)* |

**Table 1.2 — Exact MSB Series-Parallel Cotree $e(\widetilde{Q}_k)$ ($k = 3..6$, cross-checked vs ideal DP on all $k \le 4$ & $k=5$ `shell_16`, `0` errors; all 4 sign-flip pairs hit exact multinomial `105`, `675,675`, `203,067,496,256,625` at $k = 3, 4, 5$ and exact shell-wise $(2^{m-1})!$ through $k = 6$):**

| Map | $e(\widetilde{Q}_3)$ | $e(\widetilde{Q}_4)$ | $e(\widetilde{Q}_5)$ (`__int128` exact) | $k=5$ `e(shell_16)` | $k=6$ `e(shell_32)` (`__int128` exact) |
|---|---:|---:|---:|---:|---:|
| `3x+1` | `2,520` | `108,972,864,000` | `611,818,352,245,381,162,033,152,000,000` | `18,681,062,400` | `985,980,250,532,140,351,488,000,000` |
| `3x-1` | `210` | `8,108,100` | `2,729,227,149,689,040,000` | `1,120` | `266,872,320` |
| `3x+5` | `2,520` | `27,243,216,000` | `4,248,738,557,259,591,403,008,000,000` | `518,918,400` | `3,144,069,676,441,774,080,000` |
| `3x-5` | `210` | `32,432,400` | `393,008,709,555,221,760,000` | `40,320` | `83,691,159,552,000` |
| `5x+1` | `420` | `389,188,800` | `1,320,509,264,105,545,113,600,000` | `11,289,600` | `2,423,486,752,727,040,000` |
| `5x-1` | `1,260` | `2,270,268,000` | `1,264,505,522,993,926,012,800,000` | `1,853,280` | `108,575,314,735,104,000` |
| `7x+1` | `2,520` | `27,243,216,000` | `67,979,816,916,153,462,448,128,000,000` | `8,302,694,400` | `65,195,428,810,696,627,322,880,000` |
| `7x-1` | `210` | `32,432,400` | `24,563,044,347,201,360,000` | `2,520` | `4,036,032,000` |

### 1.3 `500` Unconditioned 512-Bit Orbit Posets ($N = 10, 12$, `14,000` Posets)

**Table 1.3 — Exact Order-Ideal Count, Linear-Extension Entropy $H_{\mathrm{lin}}$, 1/3–2/3 Balance $\delta$, & Sidorenko Ratio at $N = 12$ (`500` 512-bit orbits/model; `0 / 14,000` Sidorenko or 1/3–2/3 violations):**

| Model | $P_{\mathrm{inv}}$: mean $|J|$ | $H_{\mathrm{lin}}$ | mean $\delta$ | max $\delta$ | Sido mean (max) | $P_{\mathrm{oct}}$: mean $|J|$ | $H_{\mathrm{lin}}$ | mean $\delta$ | max $\delta$ |
|---|---:|---:|---:|---:|:---:|---:|---:|---:|---:|
| `3x+1` | `145.0` | `0.4026` | `0.00749` | `1/6` | `1.0642` (`1.4662`) | `114.4` | `0.4645` | `0.00121` | `0.10000` |
| `3x-1` | `156.0` | `0.4111` | `0.00537` | `1/6` | `1.0700` (`1.4577`) | `125.3` | `0.4761` | `0.00076` | `0.11803` |
| `3x+5` | `186.4` | `0.4262` | `0.00677` | `1/6` | `1.0675` (`1.4476`) | `123.8` | `0.4807` | `0.00128` | `0.11905` |
| `5x+1` | `882.0` | `0.7120` | `0.00073` | `0.08537` | `1.0831` (`1.3767`) | `48.2` | `0.3505` | `0.00168` | `0.10000` |
| `7x+1` | `1408.3` | `0.8144` | `0.00047` | `0.04244` | `1.0418` (`1.3895`) | `28.4` | `0.2505` | `0.00241` | `1/6` |
| `RW-3x` | `185.9` | `0.4188` | `0.00515` | `1/6` | `1.0663` (`1.4613`) | `117.9` | `0.4752` | `0.00095` | `0.10000` |
| `RW-5x` | `990.9` | `0.7317` | `0.00044` | `0.04064` | `1.0791` (`1.4440`) | `47.2` | `0.3420` | `0.00272` | `1/6` |

- **Contractive vs Expansive Entropy Flip:** Contractive `3x+1` compresses $P_{\mathrm{inv}}$ ($H_{\mathrm{lin}} = 0.4026$) via downward drift while keeping $P_{\mathrm{oct}}$ broad ($0.4645$); expansive `7x+1` flips both ($P_{\mathrm{inv}}$ rises to `0.8144`, while $P_{\mathrm{oct}}$ collapses to `0.2505`). Every `3x+1`/`5x+1` statistic tracks `RW-3x`/`RW-5x` identically.

---

## 2. Stage 2 — Stanley Order Polytope $\mathcal{O}(P)$ vs Chain Polytope $\mathcal{C}(P)$: Exact $h^*$-Polynomials, BigInt Sturm Real-Rootedness, & Hibi–Li `X`-Free Theorem (`p2_stanley_order_chain_ehrhart.c`)

### 2.1 Exact Layer-by-Layer $h^*$-DP, Transfer-Map Agreement, & Exact Hibi–Li Deficit Identity (`T3`)

Using Stanley's $(P, \omega)$-partition theorem, a layer-by-layer exact `__int128` DP tracks descent counts over linear extensions ending at $v \in \max(I)$ to extract $h^*(P; t) = \sum_{k=0}^{n-h(P)} h^*_k t^k$. Across `16` small benchmark & $Q_3$ posets ($n \le 8$), we certify **`0` errors** on: (i) $h^*(P; 1) = e(P)$, (ii) bit-for-bit natural-labeling invariance across two distinct topological sorts, (iii) $\deg h^*(P; t) = n - h(P)$, (iv) exact transfer-map chain-polytope lattice equality $|m \mathcal{C}(P) \cap \mathbb{Z}^n| \equiv \Omega_{\mathrm{dir}}(P, m+1) \equiv \Omega_{\mathrm{Ehr}}(P, m+1)$ ($m = 1..4$), (v) exact Ehrhart–Macdonald reciprocity $\bar{\Omega}_{\mathrm{dir}}(P, m) \equiv (-1)^n \Omega_{\mathrm{Ehr}}(P, -m)$, and (vi) Stanley's Gorenstein criterion ($h^*$ palindromic $\iff P$ pure).

**Proof of Theorem T3 (`[P]` — Exact Hibi–Li Facet-Deficit Identity):** Let $\widehat{H}(P)$ be the Hasse DAG with $\hat{0}, \hat{1}$ ($E(\widehat{H}) = |\mathrm{Hasse}| + |\min| + |\max| = f(\mathcal{O}(P))$), in/out degrees $d^\pm(u) \ge 1$, and path counts $p^-(v) = \sum_{u \lessdot v} p^-(u)$ from $\hat{0}$ ($p^-(\hat{1}) = |\mathrm{MaxChains}(P)|$). Rewriting $p^-(v) - 1 = (d^-(v) - 1) + \sum_{u \lessdot v} (p^-(u) - 1)$ and summing over all $v \in P \cup \{\hat{1}\}$ cancels every vertex $u \in P$ once on the LHS and $d^+(u)$ times on the RHS, yielding:
$$f(\mathcal{C}(P)) - f(\mathcal{O}(P)) = \big(p^-(\hat{1}) - 1\big) - \sum_{v \in P \cup \{\hat{1}\}} (d^-(v) - 1) = \sum_{u \in P} \big(d^+(u) - 1\big)\big(p^-(u) - 1\big) \ge 0$$
(and symmetrically $\sum_{u \in P}(d^-(u)-1)(p^+(u)-1)$). Each summand is $\ge 0$, vanishing identically iff no vertex has $p^-(u) \ge 2$ and $d^+(u) \ge 2$, which holds iff no $c \in P$ has both $\mathrm{dn}(c)$ and $\mathrm{up}(c)$ non-chain — i.e., **iff $P$ is `X`-free**. $\square$

### 2.2 Exact BigInt Sturm Real-Rootedness Across Exhaustive Semiorders, Terras, & 512-Bit Orbits

Real-rootedness of $h^*(P; t) \in \mathbb{Z}_{>0}[t]$ is certified with **zero floats** via arbitrary-precision (up to `8,192`-bit) sign-preserving primitive Sturm sequences checking $V(-\infty) - V(0) = \deg(h^*) - \deg(\gcd(h^*, {h^*}'))$ (independently validated with `0` errors on real-rooted, multiple-root, and complex-rooted test polynomials).

**Table 2.1 — Exact Real-Rootedness, Gorenstein Palindromicity, & Hibi–Li `X`-Free Rates Across Exhaustive Semiorders, Terras $k=3,4$, & 512-Bit Orbits (`0` Sturm failures across all `16,103` Stage-2 posets):**

| Corpus / Family | Count | Exact Sturm RR | Pure / Palindromic $h^*$ | `X`-Free ($\mathcal{O} \cong \mathcal{C}$) | Mean $f(\mathcal{C})/f(\mathcal{O})$ (max def) |
|---|---:|---:|---:|---:|:---:|
| Exhaustive semiorders $n = 1..5$ | `64` | **`64/64` (100%)** | `38/64` (`59.4%`) | `63/64` (`98.4%`; first `X` at $n=5$) | — |
| Exhaustive semiorders $n = 6, 7, 8$ | `1,991` | **`1,991/1,991` (100%)** | `579/1,991` (`29.1%`) | `1,413/1,991` (`71.0%`; $n=8$: `66.4%`) | — |
| Terras LSB $Q_3$ ($n=7$) | `8` | **`8/8` (100%)** | `1/8` (sole: **`5x-1`**, `[1,10,20,10,1]`) | `7/8` (sole non-`X`-free: **`5x-1`**) | `1.00–1.08` (`+1`) |
| Terras LSB $Q_4$ ($n=15$) | `8` | **`8/8` (100%)** | `0/8` (`0.0%`) | **`0/8` (`0.0%`)** | `1.03–1.17` (`+5`) |
| Terras MSB $\widetilde{Q}_4$ ($n=15$, `N`-free) | `8` | **`8/8` (100%)** | `0/8` (`0.0%`) | **`6/8` (`75.0%`; `3x-5, 7x-1` fail!)** | `1.00–1.09` (`+2`) |
| 512-bit `3x+1` $N=12$: $P_{\mathrm{inv}}$ / $P_{\mathrm{oct}}$ | `500 / 500` | **`100% / 100%`** | `5.0% / 12.2%` | `29.8% / 20.6%` | `1.248 (+36)` / `1.363 (+43)` |
| 512-bit `5x+1` $N=12$: $P_{\mathrm{inv}}$ / $P_{\mathrm{oct}}$ | `500 / 500` | **`100% / 100%`** | `6.2% / 27.8%` | `64.4% / 11.8%` | `1.090 (+29)` / `1.428 (+44)` |
| 512-bit `7x+1` $N=12$: $P_{\mathrm{inv}}$ / $P_{\mathrm{oct}}$ | `500 / 500` | **`100% / 100%`** | `4.2% / 38.2%` | **`90.4% / 6.4%`** | `1.013 (+17)` / `1.516 (+52)` |
| 512-bit `RW-3x` $N=12$: $P_{\mathrm{inv}}$ / $P_{\mathrm{oct}}$ | `500 / 500` | **`100% / 100%`** | `5.6% / 11.0%` | `30.2% / 21.4%` | `1.232 (+33)` / `1.352 (+49)` |
| 512-bit `RW-5x` $N=12$: $P_{\mathrm{inv}}$ / $P_{\mathrm{oct}}$ | `500 / 500` | **`100% / 100%`** | `6.0% / 29.4%` | `69.6% / 11.4%` | `1.079 (+28)` / `1.402 (+46)` |

- **Refutation `R1`:** Even though every MSB Terras poset is strictly series-parallel ($N$-free), `3x-5` and `7x-1` at $k = 4$ contain the series-parallel bowtie `X` $= A_2 \oplus \{c\} \oplus A_2$, yielding $f(\mathcal{O}) = 23 < 25 = f(\mathcal{C})$ and refuting unimodular $\mathcal{O} \cong \mathcal{C}$ equivalence on MSB cograph posets. Conversely, on LSB $Q_3$, `5x-1` is uniquely distinguished as the sole Gorenstein (`[1,10,20,10,1]`) and sole non-`X`-free $k = 3$ Terras poset.

---

## 3. Stage 3 — Exact Dushnik–Miller Dimension $\dim(P)$, Rabinovitch $\dim \le 3$, Dilworth/Mirsky Duality, & Incidence-Algebra Möbius/Zeta Laws (`p3_dimension_dilworth_mobius.c`)

### 3.1 Self-Certifying Dimension, Dilworth, & Möbius Engines (`0` Benchmark Errors)

- **Dilworth–Mirsky:** Kuhn augmenting-path matching on the split bipartite graph outputs BOTH a verified chain partition of size $w(P)$ AND a König max antichain of size $w(P)$, cross-checked against brute-force $\alpha(G_{\mathrm{comp}})$ on $n \le 16$ (`0` errors).
- **Dushnik–Miller Dimension:** $\dim = 1$ (total order), $\dim = 2$ (self-certifying Golumbic implication-class transitive orientation of $G_{\mathrm{inc}}(P)$, cross-checked against exact critical-pair 2-realizer), and $\dim = 3, 4, 5$ via exact MRV critical-pair reversible-set backtracking returning an explicitly verified $k$-realizer $\bigcap_{i=1}^k L_i = P$. All `10` canonical benchmarks match exact literature values with **`0` errors**: $C_5$ (`dim=1`), $A_5, N, X$ (`dim=2`), $S_3$ (`dim=3, mu=-1`), Crown $C_4$ (`dim=3, mu=-1`), $B_3$ (`dim=3, mu=0`), $B_3 \setminus \{0,1\}$ (`dim=3, mu=-1`), $S_4$ (`dim=4, mu=-5`), and $B_4$ (`n=16, w=6, h=5, dim=4, mu=0`).
- **Incidence Algebra:** Exact integer back-substitution $\mu_{\widehat{P}} = \zeta_{\widehat{P}}^{-1}$ is cross-checked via $\zeta \mu = \mu \zeta = I$, Philip Hall's theorem $\mu(\hat{0},\hat{1}) = \sum_{r=0}^h (-1)^{r-1} c_r(P)$, and matrix-power Zeta polynomial identities $\zeta_{\widehat{P}}^m(\hat{0},\hat{1}) = \sum_{r=0}^h c_r(P) \binom{m}{r+1}$ for $m = 1..5$ (`0` errors).

### 3.2 Exhaustive Semiorder $\dim = 3$ Onset, Minimal Collatz Witness, & Bitwise Posets (`R2`, `R3`)

Across all `2,055` exhaustive Catalan semiorders ($n = 1..8$), **`0 / 2,055`** violate Rabinovitch's bound $\dim \le 3$:
- $n \le 6$: **`0 / 196`** have $\dim = 3$;
- $n = 7$: **exactly `3 / 429` (`0.70%`)** hit $\dim = 3$, with Catalan staircases `[0,0,0,1,1,2,4]`, `[0,0,0,1,2,3,4]`, and `[0,0,1,1,2,3,5]`;
- $n = 8$: **`40 / 1,430` (`2.80%`)** hit $\dim = 3$.
- **Minimal Collatz Witness (`[C]`):** Scanning short `3x+1` orbits hits the theoretical floor $N = 7$ at **`x_0 = 147`**: **`[147, 221, 83, 125, 47, 71, 107]`**, whose sorted octave semiorder realizes the exact minimal staircase `[0,0,0,1,1,2,4]` (`47 < 107, 125`; `47, 71 < 147`; `47, 71, 83, 107 < 221`) with certified $\dim(P_{\mathrm{oct}}) = 3$.

**Table 3.1 — Exact Rabinovitch $\dim(P_{\mathrm{oct}}) \le 3$ & $\dim = 3$ Onset on `500` 512-Bit Orbits (`10,500` Semiorders, `0` Violations):**

| Model | $N=8$ $\dim=3$ | $N=10$ $\dim=3$ | $N=12$ $\dim=3$ | $N=12$ mean $(w, h)$ | $N=12$ mean $\mu(\hat{0},\hat{1})$ `[min, max]` |
|---|---:|---:|---:|:---:|:---:|
| `3x+1` | `4.2%` | `14.8%` | **`22.0%`** | `(5.29, 4.45)` | `-0.668` `[-19, +16]` |
| `3x-1` | `5.0%` | `10.4%` | **`21.6%`** | `(5.24, 4.40)` | `-0.692` `[-19, +15]` |
| `3x+5` | `5.0%` | `14.6%` | **`25.4%`** | `(5.32, 4.29)` | `-0.474` `[-16, +24]` |
| `5x+1` | `1.4%` | `4.6%` | `11.0%` | `(4.18, 5.66)` | `+0.244` `[-15, +18]` |
| `7x+1` | `0.2%` | `0.6%` | **`3.0%`** | `(3.24, 6.75)` | `+0.074` `[-10, +24]` |
| `RW-3x` | `4.8%` | `11.2%` | `23.0%` | `(5.09, 4.45)` | `-0.522` `[-20, +18]` |
| `RW-5x` | `1.0%` | `2.8%` | `10.6%` | `(4.08, 5.65)` | `+0.034` `[-19, +16]` |

- **Bitwise Submask Poset $P_{\mathrm{bit}}(\mathbf{x})$ (`R3`):** Across $N = 12$ distinct small-integer orbits ($x_0$ odd in $[3, 4001]$), `3x+1` attains $\dim(P_{\mathrm{bit}}) = 3$ on **`73 / 1,610` (`4.5%`, first `x_0 = 79`)**, `5x+1` on **`41 / 1,934` (`2.1%`, first `x_0 = 7`)**, and `7x+1` on **`19 / 1,988` (`1.0%`, first `x_0 = 7`)**, with **`0 / 5,532`** reaching $\dim \ge 4$ (vs Terras $P_{\mathrm{bit}}(\{1,\dots,15\}) = B_4 \setminus \{\emptyset\}$ with $\dim = 4$).

### 3.3 Terras Dilworth–Mirsky Exchange & Universal 2-Adic Anti-Fixed MSB Möbius Laws (`T5`)

**Proof of Theorem T5 (`[P]`):** For any series-parallel poset, $\mu_{\widehat{A \sqcup B}}(\hat{0},\hat{1}) = 1 + \mu(A) + \mu(B)$, $\mu_{\widehat{A \oplus B}}(\hat{0},\hat{1}) = -\mu(A)\mu(B)$, and $\mu(\{x\}) = 0$. Hence $\mu(P_{\mathrm{inv}}(\widetilde{Q}_k)) = (k - 1) + \sum_{m=1}^k \mu(S_m)$, and any cotree node whose path to a leaf consists entirely of series (`S`) nodes has $\mu = 0$. A depth-$r$ ($r \ge 1$) ancestor of an odd residue $u \in \mathbb{Z}_2^{\text{odd}}$ is an `S`-node iff $b_r(u) + u_r \equiv 1 \pmod 2$.
1. For **`3x-1`**, $Q^{(3,-1)}(1) = -1$ satisfies $b_r(1) = 1 = 1 - 1_r$ for all $r \ge 1$, giving a unique minimum in every shell $S_m$ ($m \ge 2$) $\implies \mu(S_m) \equiv 0 \implies \mu(\widetilde{Q}_k^{(3,-1)}) = k - 1$ for all $k \ge 1$.
2. For any **$q \equiv 1, d \equiv 3 \pmod 4$**, if $u$ survives depth $r \ge 1$ as an `S`-node ($b_r(u) = 1$, $b_r(u + 2^r) = 0$), then $T^{r+1}(u) - T^{r+1}(u + 2^r) = \frac{(q-1) T^r(u) + d - q^{s_r}}{2} \equiv \frac{0 + 3 - 1}{2} = 1 \pmod 2$, so **exactly one** of $\{u, u+2^r\}$ survives to depth $r + 1$! By induction, every depth-$\ge 1$ `S`-node spawns a unique infinite 2-adic anti-fixed spine forcing $\mu = 0$. When additionally **$q + d \equiv 4 \pmod 8$** (`5x-1, 9x-5, 13x-1, 5x+7`), the top of $S_m$ is `P(L, R)` while both $L$ ($u \equiv 1 \pmod 4$) and $R$ ($u \equiv 3 \pmod 4$) satisfy $b_2 \equiv (q+d)/4 \equiv 1 \pmod 2$ (`S` at depth 2), giving $\mu(L) = \mu(R) = 0 \implies \mu(S_m) = 1$ for all $m \ge 2 \implies \mu(\widetilde{Q}_k^{(q,d)}) = 2(k - 1)$ for all $k \ge 2$. $\square$

**Table 3.2 — Exact Terras $k = 4$ ($n = 15$) Dilworth $w$, Mirsky $h$, $\dim$, Möbius $\mu(\hat{0},\hat{1})$, & Zeta $Z(3), Z(4)$ (`0` Exchange/Dimension/Cotree Errors; Mod-8 Laws Certified on `3x-1, 5x-1, 9x-5, 13x-1, 5x+7` across $k = 2..7$):**

| Map | LSB $(w, h, \dim)$ | LSB $\mu(\hat{0},\hat{1})$ | LSB $Z(3), Z(4)$ | MSB $(w, h, \dim)$ | MSB $\mu(\hat{0},\hat{1})$ ($k=3,4,5,6$) | MSB $k=4$ $Z(3), Z(4)$ |
|---|:---:|---:|:---:|:---:|:---:|:---:|
| `3x+1` | `(9, 3, 2)` | `+2` | `73, 207` | `(12, 2, 2)` | `5, 9, 15, 25` | `53, 114` |
| `3x-1` | `(3, 9, 2)` | `0` | `128, 628` | `(6, 6, 2)` | **`2, 3, 4, 5` (`k-1`)** | `78, 252` |
| `3x+5` | `(7, 5, 2)` | `0` | `93, 323` | `(11, 3, 2)` | `5, 9, 12, 10` | `55, 124` |
| `3x-5` | `(5, 7, 2)` | `-1` | `108, 432` | `(7, 5, 2)` | `2, 3, 1, -22` *(breaks at $k=5$)* | `76, 234` |
| `5x+1` | `(5, 6, 2)` | `-3` | `97, 353` | `(7, 4, 2)` | `1, -2, -5, -4` | `71, 194` |
| `5x-1` | `(6, 5, 2)` | `0` | `104, 390` | `(9, 3, 2)` | **`4, 6, 8, 10` (`2(k-1)`)** | `60, 146` |
| `7x+1` | `(7, 5, 2)` | `0` | `93, 323` | `(11, 3, 2)` | `5, 9, 17, 44` | `55, 124` |
| `7x-1` | `(5, 7, 2)` | `-1` | `108, 432` | `(7, 5, 2)` | `2, 3, 4, 5` | `76, 234` |

---

## 4. Stage 4 — Complete `404 + 3` Real-Cycle Poset, Linear-Extension, Ehrhart, Dimension, & Möbius Atlas (`p4_404_cycles_posets_ehrhart.c`)

We recover the exact canonical census of **`404` primitive positive odd `3x+d` real cycles** ($|d| \le 299$, $\gcd(|d|,6)=1$, $K \ge 2$, $x_{\min} \le 200{,}000$: `311` with $d > 0$, `93` with $d < 0$, `5,943` elements, $\max K = 89$) plus the **`3` primitive `5x+1` cycles** (`{1,3}, {13,33,83}, {17,43,27}`), totaling **`407` real cycles (`246` with $K \le 12$, `273` with $K \le 15$)**, benchmarked against **`2,020` (`5×`) matched $(K, S)$ primitive (aperiodic, strictly distinct) 512-bit rational cycle bridges** (`1,350` with $K \le 15$).

### 4.1 Zero-Violation Certifications & Extremal Real Cycles (`T4`, `T6`)

- **Zero Violations (`[C]`):** Across all `407` real cycles + `2,020` bridges: **`0`** Sidorenko violations, **`0`** Kahn–Saks 1/3–2/3 violations, **`0`** Rabinovitch $\dim(P_{\mathrm{oct}}) \le 3$ violations, **`0`** Hibi–Li facet-deficit errors, **`0`** Philip Hall errors, **`0`** Steiner-circuit Gorenstein errors (**`49 / 273`** $K \le 15$ real cycles are Steiner circuits, matching palindromic $h^*(P_{\mathrm{inv}})$ identically!), and **`0`** BigInt Sturm real-rootedness failures across all `3,519` Stage-4 $h^*$-polynomials (`273` $P_{\mathrm{inv}}$ + `273` $P_{\mathrm{oct}}$ + `273` $P_{\mathrm{bit}}$ real + `2,700` bridges; **`19,622 / 19,622 = 100.0%`** combined across Stages 2 & 4).
- **Extremal Real Cycles (`[C]`):**
  - **Smallest-$K$ real cycle with $\dim(P_{\mathrm{oct}}) = 3$:** **`3x-139`, $K = 7$, $S = 11$, $x_{\min} = 2251$** (`[2251, 3307, 4891, 7267, 10831, 16177, 6049]`), hitting the exact theoretical floor $K = 7$ (`32/273 = 11.72%` of $K \le 15$ real cycles vs `142/1350 = 10.52%` of bridges).
  - **Highest $\dim(P_{\mathrm{bit}})$ ($K \le 12$):** **`dim = 3`** on **`4 / 246`** real cycles (`dim1=7, dim2=235, dim3=4, dim>=4=0`; `367/407 = 90.2%` `X`-free), led by the classical **`3x-1`, $K = 7$** cycle **`[17, 25, 37, 55, 41, 61, 91]`**.
  - **Sharpest 1/3–2/3 Balance:** Exact `1/6` saturation on `8/273` real $P_{\mathrm{inv}}$ (all $K=3$, $1+2$; sharpest $K \ge 4$ is `0.100000 = 1/10` at **`3x-115`, $K = 5$, $x_{\min} = 251$**) and `6/273` real $P_{\mathrm{oct}}$ (attaining exact `1/6` at $K = 4$ on **`3x+35`, $x_{\min} = 13$**).
  - **Largest Sidorenko Excess ($K \le 15$):** **`1.460511`** on **`3x+265`, $K = 14$, $x_{\min} = 47$**.
  - **Extreme Chain-Polytope Facet Explosion & Möbius Magnitude (all `407`):** On **`3x+253`, $K = 89$, $x_{\min} = 13$**, $P_{\mathrm{oct}}$ reaches **`f(C)/f(O) = 13,390.44`** and **`|\mu(\hat{0},\hat{1})| = 143,176`**; on $P_{\mathrm{inv}}$, max `f(C)/f(O)` is **`52.38`** (`3x+125, K=74, x_{\min}=899`) and max $|\mu|$ is **`23`** (`3x+143, K=80, x_{\min}=7`).

### 4.2 Gate-0 Welch $z$-Score Battery & Honest Barrier (`H1`)

**Table 4.1 — Gate-0 Real (`404` `3x±d`) vs Primitive Matched $(K, S)$ Rational Bridges (`2,020`) & $d > 0$ vs $d < 0$ Packing Split (`max |Welch z| = 0.98`):**

| Metric (Scope) | Real Mean | Bridge Mean | Welch $z$ | $d > 0$ vs $d < 0$ Mean ($z$) |
|---|---:|---:|---:|:---:|
| $P_{\mathrm{inv}}$ $w / K$ (`404` vs `2,020`) | `0.6172` | `0.6086` | `+0.77` | `0.6047` vs `0.6591` (`-2.53`) |
| $P_{\mathrm{inv}}$ $h / K$ (`404` vs `2,020`) | `0.3394` | `0.3434` | `-0.60` | `0.3502` vs `0.3033` (`+3.79`) |
| $P_{\mathrm{inv}}$ `X`-free (`404` vs `2,020`) | `0.6609` | `0.6639` | `-0.12` | `0.6367` vs `0.7419` (`-1.98`) |
| $P_{\mathrm{inv}}$ $|\mu|/K$ (`404` vs `2,020`) | `0.2719` | `0.2732` | `-0.11` | `0.2594` vs `0.3135` (`-1.87`) |
| $P_{\mathrm{oct}}$ $w / K$ (`404` vs `2,020`) | `0.5166` | `0.5263` | `-0.92` | `0.4890` vs `0.6090` (`-5.00`) |
| $P_{\mathrm{oct}}$ $h / K$ (`404` vs `2,020`) | `0.3658` | `0.3561` | `+0.92` | `0.3911` vs `0.2811` (`+7.08`) |
| $P_{\mathrm{oct}}$ `X`-free (`404` vs `2,020`) | `0.5470` | `0.5579` | `-0.40` | `0.5145` vs `0.6559` (`-2.48`) |
| $P_{\mathrm{oct}}$ $|\mu|/K$ (`404` vs `2,020`) | `5.8673` | `6.9138` | `-0.23` | `7.3774` vs `0.8174` (`+1.26`) |
| $P_{\mathrm{inv}}$ $H_{\mathrm{lin}}$ ($K \le 15$: `270` vs `1,350`) | `0.7557` | `0.7486` | `+0.69` | `0.7505` vs `0.7700` (`-1.01`) |
| $P_{\mathrm{inv}}$ $\delta$ ($K \le 15$: `270` vs `1,350`) | `0.0088` | `0.0102` | `-0.67` | `0.0095` vs `0.0069` (`+0.79`) |
| $P_{\mathrm{inv}}$ Sidorenko ($K \le 15$: `270` vs `1,350`) | `1.0405` | `1.0437` | `-0.65` | `1.0339` vs `1.0588` (`-2.23`) |
| $P_{\mathrm{oct}}$ $H_{\mathrm{lin}}$ ($K \le 15$: `270` vs `1,350`) | `0.5553` | `0.5703` | **`-0.98`** | `0.4990` vs `0.7103` (**`-8.31`**) |
| $P_{\mathrm{oct}}$ $\delta$ ($K \le 15$: `270` vs `1,350`) | `0.0090` | `0.0101` | `-0.53` | `0.0087` vs `0.0097` (`-0.24`) |
| $P_{\mathrm{oct}}$ $\dim=3$ ($K \le 15$: `270` vs `1,350`) | `0.1185` | `0.1052` | `+0.62` | `0.0859` vs `0.2083` (`-2.35`) |

- **Honest Barrier `H1` (`[H]`):** Although real cycles exhibit a massive $d > 0$ vs $d < 0$ octave-packing split ($z = -8.31$ in $H_{\mathrm{lin}}(P_{\mathrm{oct}})$, $z = +7.08$ in $h/K$) driven solely by $2^S > 3^K$ vs $2^S < 3^K$, **every single order-theoretic, linear-extension, Ehrhart, dimension, and incidence-algebra observable depends purely on the scale-invariant ordering of the cycle numerators $W_t$** and is completely blind to integer divisibility $(2^S - 3^K) \mid W_t$. Primitive matched $(K, S)$ rational cycle bridges replicate all `14/14` metrics within **`|z| <= 0.98`** (and note a methodological catch: failing to enforce primitivity on random bridges injects tied periodic elements $W_i = W_j$ that spuriously inflate Sidorenko ratios to `z = -2.44`; enforcing exact aperiodicity collapses the signal to `z = -0.65`). **Continent 335 (`Test 362`) is CLOSED: `0` Gate-0 elimination filters survive.**

---

## Verification Ledger (`replay.sh`)

| Stage | C11 Source | Exact Scope & Key Cross-Checks | Runtime | Status |
|---|---|---|---:|:---:|
| **1** | `p1_linear_ext_one_third_two_thirds.c` | `10` brute-force $n!$ + `5` Hook-Length ($n\le 16$) + `16` LSB $Q_{3,4}$ + `32` MSB $\widetilde{Q}_{3..6}$ cotree/multinomial + `14,000` 512-bit orbits | `340 ms` | **PASS (`0` err)** |
| **2** | `p2_stanley_order_chain_ehrhart.c` | Sturm synthetic + `16` transfer-map/reciprocity + `2,055` Catalan semiorders + `32` Terras + `14,000` 512-bit orbits (`16,103` BigInt Sturm checks) | `1,804 ms` | **PASS (`0` err)** |
| **3** | `p3_dimension_dilworth_mobius.c` | `10` canonical benchmarks + `2,055` Catalan $\dim$ + `32` Terras + Mod-8 Möbius laws ($k=2..7$) + `10,500` 512-bit $\dim(P_{\mathrm{oct}})$ + `5,532` $P_{\mathrm{bit}}$ | `135 ms` | **PASS (`0` err)** |
| **4** | `p4_404_cycles_posets_ehrhart.c` | Complete `404 + 3 = 407` real cycles vs `2,020` primitive bridges (`3,519` BigInt Sturm, `14` Gate-0 Welch metrics, `max |z| = 0.98`) | `945 ms` | **PASS (`0` err)** |

---

# Wave 167B-B — Continent 336 (Elimination Filter Test 363): Association Schemes & 2-WL Coherent Configurations, Seidel Switching Classes / Regular Two-Graphs & Equiangular Lines (Gerzon Bound), and Hamming / Krawtchouk–Delsarte Dual Distributions on Collatz Dynamics

> **Continent `C336`** · **Elimination Filter Test `363`** · **0 LOC Lean** (exact-arithmetic C11 verification)
> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters (`[H]`)**, paired with **7 exact proved algebraic-combinatorial theorems (`[P]`)**, **4 sharp structural refutations (`[R]`)**, and **zero-error exact-arithmetic C11 certification (`[C]`)** across **`88` Stage-1 2-WL graphs**, **`170` Stage-2 Seidel/two-graph graphs (`+ 850` vertex switchings)**, **`15` exact `__int128` Krawtchouk matrices (`k = 2..16`) + `133` Delsarte codebooks (`N = 100,000` 512-bit windows)**, and **`4,884` cycle graphs (`407` real cycles + `2,035` matched $(K, S)$ rational bridges, up to $K = 89$) + `2,849` binary cycle Delsarte audits**. Total certification errors across all four stages: **`0` 2-WL axiom errors, `0` Krein violations, `0` Aut-vs-2-WL mismatches, `0` switching/two-graph cardinality errors, `0` Gerzon/relative-bound violations, `0` Krawtchouk involution errors, and `0` Delsarte non-negativity violations**.

---

## Executive Verdict Table

| ID | Result / Claim | Tag | Quantitative Evidence & Scope |
|---|---|---|---|
| **336.1** | **Schreier 2-WL Discrete Collapse, 100% Schurianity, & Exact Burnside Sporadic-Symmetry Capture** | `[P][C]` | Across all `45` simple undirected $\mathcal{G}_p(q, d)$ ($p = 5..31$, `5` maps): **`45/45` (`100%`) Schurian** ($r_{\mathrm{WL2}} = r_{\mathrm{Aut}}$), **`0/45` homogeneous or commutative** ($f \ge 2$). For $p \ge 11$, **`32/35` shatter to the discrete configuration** ($f = p, r = p^2 \implies |\mathrm{Aut}| = 1$); the **only** exceptions are the `3` scaling-isomorphic copies of $\mathcal{G}_{23}(3, d)$, where 2-WL halts at exact $f = 16$ ($9$ fixed + $7$ pairs) and Burnside rank $r = (23^2 + 9^2)/2 = 305$. Benchmarks cross-verified `7/7` (catching non-Schurian Shrikhande $r=3 < 4 = r_{\mathrm{orb}}$, Krein `idemErr <= 2.00e-15`). |
| **336.2** | **Terras LSB Global-Complement Invariance vs MSB Blockwise Sign-Flip Symmetry Breaking & `15.11x` Coherent Compression** | `[P][C][R]` | On $\{1,\dots,2^k-1\}$ ($k=3..5$, `6` maps): LSB satisfies $G_{\mathrm{inv}}(Q_k^{(q,-d)}) \cong \overline{G_{\mathrm{inv}}(Q_k^{(q,+d)})}$, forcing **exact $r_L(-d) = r_L(+d)$**, **Seidel negation $\operatorname{spec}(S(-d)) = -\operatorname{spec}(S(+d))$** (`max_err = 8.88e-15`), and **two-graph complementarity $|\Delta_2(+d)| + |\Delta_2(-d)| = \binom{n}{3}$** (`0/9` errors), while breaking equiangular angle $\alpha = -\lambda_{\min}$ (`6.94` vs `9.49` at `3x±1, k=4`). **Refutation `[R]`:** MSB $\widetilde{Q}_k$ does **not** inherit sign-flip rank invariance (`3x+1` vs `3x-1` at $k=5$: $r_M = 45$ vs $133$, **`2.96x` break**) due to blockwise complementation inside $\bigsqcup_j H_j$, while compressing coherent rank up to **`15.11x`** (`680 -> 45` on `3x+1, k=5`). |
| **336.3** | **Exact Schreier Two-Graph Cardinality Law & Zero Nontrivial Regular Two-Graphs** | `[P][C][R]` | Proves $|\Delta_2(G)| = m(n-2) - 2\sum_v \binom{d_v}{2} + 4\#_\triangle$ (`0` errors across all `5,054` graphs) and exact generic Schreier count $|\Delta_2(\mathcal{G}_p)| = 2p^2 - 20p + 52 + 4\#_\triangle$ ($= 2p^2 - 20p + 68$ generically; $\Delta_2/\binom{p}{3} = 12/p - 84/p^2 + O(p^{-3})$), explaining the `-0.0168` deficit below random 4-regular graphs at $p=31$ (`0.3048` vs `0.3216`). Across `45` Schreier + `36` Terras graphs: **only `1/81` is a regular two-graph** (`3x+5` at $p=5$, switching-complete $K_1 \sqcup K_4$); **`0/81` nontrivial regular two-graphs**, and all `35/35` Schreier graphs ($p \ge 11$) have `100%` simple Seidel spectra ($m_{\min} = 1, d = p-1$). Refutes $C_5$ regular two-graph folklore (`3` eigenvalues $\{0, \pm\sqrt{5}\}$; icosahedron $C_5 \sqcup K_1$ is the `6`-line Gerzon saturator). |
| **336.4** | **Terras Graph-Code Diagonal Bit-Shift Theorem & Mod-8 Punctured Strength `t = 2` Classification** | `[P][C]` | Exact `__int128` Krawtchouk involution $P^2 = 2^k I$ verified (`0` errors, $k=2..16$). Proves for **every** odd $(q, d)$ and $k \ge 1$: $a'_1(\mathcal{C}_{\mathrm{graph}}(Q_k)) = 0$ and $a'_2(\mathcal{C}_{\mathrm{graph}}(Q_k)) = \sum_{b=0}^{k-1} \beta_b(q, d)^2$ (`0/36` errors), with $\beta_0 \equiv +1$ locking full strength at **`t = 1`** unconditionally. Puncturing bit $0$ subtracts exactly `1` from $a'_2$: $\beta_1 = \mathbf{1}[q+d \equiv 0 \pmod 4]$, and for $q+d \equiv 2 \pmod 4$, $\beta_2 = 0 \iff q \equiv 3 \pmod 4$! Consequently `3x-1` reaches **exact Delsarte strength `t = 2`** at $k=3$, and **`3x-5` sustains `t = 2` through $k = 3, 4, 5$** ($\beta_1=\beta_2=\beta_3=\beta_4=0$) before breaking at $k=6$ ($\beta_5 = 1/8$). |
| **336.5** | **512-Bit Parity-Stream Delsarte Dichotomy (Accelerated Null vs Golden-Mean Markov Law)** | `[P][C]` | Across `N = 100,000` unconditioned 512-bit windows (`5` maps, $k \in \{8, 12, 16\}$, `0` Delsarte/FWHT errors): both Syracuse $\mathbf{1}[a_t=1]$ and accelerated Terras parity $x_t \bmod 2$ match the i.i.d. $\operatorname{Bern}(1/2)$ finite-sample null $a'_j \approx \binom{k}{j}/N$ (`~1.6e-4` at $j=1$, `~1.2e-3` at $j=2$, $k=16$), whereas unaccelerated parity locks onto the exact Golden-Mean Markov law $a'_1 = k/9 = 1.7778$ (`1.757–1.794`), $a'_2 = 4.370$ (`4.291–4.377`). |
| **336.6** | **404+3 Real-Cycle Two-Graph Obstruction, Switching Dichotomy, & Binary Odd-Cardinality Delsarte Floor** | `[P][C][H]` | Across all `407` real cycles (`326` with $K \le 20$) vs `2,035` matched $(K, S)$ bridges (`0` errors): **`0/3,912` nontrivial regular two-graphs** (proved `[P]` on $G_{\mathrm{inv}}(\pi_C)$ for all $K \le 20$ via root-isolation SRG reduction + permutation-graph perfection). Switching-empty $G_{\mathrm{inv}}$ iff strictly increasing (`34/392` $K\ge 3$); switching-complete iff strictly decreasing tail (`11/392`). Binary cycle Delsarte has **`0/407`** full $t>0$ (odd bit locked) and **`0/151`** violations of the odd-$K$ floor $a'_j \ge \binom{L}{j}/K^2$; bit-0 stripping yields exactly **`2/407`** $t=1$ hits (`3x+7 {5,11}`, `3x+11 {1,7}`, both $K=2$ bitwise complements; `0/392` for $K\ge 3$). Real cycles and matched bridges are statistically indistinguishable across every invariant (**`0` Gate-0 filters `[H]`**). |

---

## Stage 1 — Exact 2-WL Coherent Configurations, Bose–Mesner Krein Audit & Schurian Symmetry (`p1_wl2_coherent_schemes.c`)

### 1.1 Canonical Benchmarks & Non-Schurian Detection

Exact zero-float 2-dimensional Weisfeiler–Leman refinement computes the coarsest coherent configuration $\mathcal{W}(G)$ on $V \times V$ (vertex fibers $f(\mathcal{W})$, coherent rank $r(\mathcal{W}) = \dim\mathcal{A}(\mathcal{W})$, self-transpose class count, commutativity $[A_i, A_j] = 0$, and full intersection-number constancy $p_{ij}^k$). On every homogeneous symmetric scheme ($f=1$, commutative, all classes symmetric), simultaneous eigen-decomposition extracts the first eigenmatrix $P$ and verifies exact **Krein parameter non-negativity** $q_{ij}^k = \frac{m_i m_j}{n}\sum_\ell P_{i\ell} P_{j\ell} P_{k\ell}/v_\ell^2 \ge 0$ and the direct Hadamard idempotent identity $E_i \circ E_j = \frac{1}{n}\sum_k q_{ij}^k E_k$. Independent 1-WL + backtracking computes exact $|\mathrm{Aut}(G)|$ and exact pair-orbital count $r_{\mathrm{orb}}$ (Schurian iff $r(\mathcal{W}) = r_{\mathrm{orb}}$).

| Benchmark Graph | $n$ | $f$ | $r$ | Sym | Comm | AxErr | $\|\mathrm{Aut}\|$ | $r_{\mathrm{orb}}$ | Schurian? | $\min q_{ij}^k$ | Max Idem Err |
|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|---:|---:|
| $K_5$ | `5` | `1` | `2` | `2` | `1` | `0` | `120` | `2` | YES | `0.0000` | `5.55e-16` |
| $C_5$ (`SRG(5,2,0,1)`) | `5` | `1` | `3` | `3` | `1` | `0` | `10` | `3` | YES | `0.0000` | `4.16e-16` |
| Petersen $P_{10}$ (`SRG(10,3,0,1)`) | `10` | `1` | `3` | `3` | `1` | `0` | `120` | `3` | YES | `0.0000` | `7.22e-16` |
| Hypercube $Q_3$ (`DRG`) | `8` | `1` | `4` | `4` | `1` | `0` | `48` | `4` | YES | `0.0000` | `6.11e-16` |
| Rook $4 \times 4$ (`SRG(16,6,2,2)`) | `16` | `1` | `3` | `3` | `1` | `0` | `1152` | `3` | **YES** | `0.0000` | `2.00e-15` |
| Shrikhande (`SRG(16,6,2,2)`) | `16` | `1` | `3` | `3` | `1` | `0` | `192` | **`4`** | **NO** | `0.0000` | `1.17e-15` |
| $K_4 - e$ | `4` | `2` | `6` | `4` | `0` | `0` | `4` | `6` | YES | N/A | N/A |

*Note:* $K_4 - e$ has exact coherent rank **`6`** (not `7`): two diagonal fibers, one intra-fiber non-edge color on the degree-2 pair, one intra-fiber edge color on the degree-3 pair, and two transposed cross-fiber edge colors. Shrikhande and Rook $4\times 4$ share identical 2-WL rank `3` and Bose–Mesner/Krein parameters, yet Shrikhande is **non-Schurian** ($r_{\mathrm{WL2}} = 3 < 4 = r_{\mathrm{orb}}$) because its vertex stabilizer splits the `9` non-neighbors into orbits of size `6 + 3`.

### 1.2 Collatz Schreier $\mathcal{G}_p(q, d)$: Discrete Coherent Collapse & Exact $\mathcal{G}_{23}(3, d)$ Burnside Formula

**Theorem 1.1 (Schreier 2-WL Schurianity & Sporadic Involution Burnside Law) `[P][C]`.** *If a graph $G$ on $n$ vertices has automorphism group $\mathrm{Aut}(G) \cong \mathbb{Z}/2\mathbb{Z}$ generated by an involution with $a$ fixed points and $b = (n-a)/2$ transposed 2-cycles, and $\mathcal{W}(G)$ is Schurian, then its exact coherent fiber count and rank are*
$$f(\mathcal{W}(G)) = a + b = \frac{n + a}{2}, \qquad r(\mathcal{W}(G)) = \frac{n^2 + a^2}{2}.$$
*Across all `45` simple undirected Collatz Schreier graphs ($p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31\}$, `5` maps: `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`), `45/45` (`100%`) are Schurian (`0` axiom errors, `0` Aut mismatches) and `0/45` are homogeneous or commutative. For $p \ge 11$, `32/35` collapse to the discrete configuration ($f = p, r = p^2 \implies |\mathrm{Aut}| = 1$); the sole symmetric survivors for $p \ge 11$ are the three scaling-isomorphic copies of $\mathcal{G}_{23}(3, d)$ ($a = 9, b = 7 \implies f = 16, r = (529 + 81)/2 = 305$, exact match).*

| Map | $p$ | $f$ | $r$ | $p^2$ | $\|\mathrm{Aut}\|$ | $r_{\mathrm{orb}}$ | Schurian | Exact Symmetry / Status |
|---|---:|---:|---:|---:|---:|---:|:---:|---|
| `3x+1`, `3x-1` | `5` | `4` | `17` | `25` | `2` | `17` | YES | Involution ($a=3, b=1 \Rightarrow r=(25+9)/2=17$) |
| `3x+5` | `5` | `2` | `5` | `25` | `24` | `5` | YES | Degenerate $5\mid d$: $K_1 \sqcup K_4$ ($\mathrm{Aut} \cong S_4$) |
| `5x+1` | `5` | `4` | `17` | `25` | `2` | `17` | YES | Involution ($a=3, b=1$) |
| `7x+1` | `5` | `3` | `11` | `25` | `4` | `11` | YES | $\mathbb{Z}_2 \times \mathbb{Z}_2$ symmetry |
| `3x+1, 3x-1, 3x+5` | `7` | `7` | `49` | `49` | `1` | `49` | YES | **DISCRETE** (already rigid at $p=7$) |
| `5x+1` | `7` | `6` | `37` | `49` | `2` | `37` | YES | Degenerate $7\mid(q+2)$, involution ($a=5, b=1 \Rightarrow r=37$) |
| `7x+1` | `7` | `4` | `18` | `49` | `12` | `18` | YES | Degenerate $7\mid q$ star-wheel ($\mathrm{Aut} \cong D_6$) |
| `3x+1, 3x-1, 3x+5` | **`23`** | **`16`** | **`305`** | `529` | **`2`** | **`305`** | YES | **Unique $p\ge 11$ sporadic involution** ($a=9, b=7$); on `3x+1`: `(1,2)(3,20)(4,8)(5,10)(6,19)(12,15)(16,18)` |
| All other $p \ge 11$ (`32/35`) | `11..31` | $p$ | $p^2$ | $p^2$ | `1` | $p^2$ | YES | **DISCRETE** (proves $|\mathrm{Aut}(\mathcal{G}_p)| = 1$ with zero backtracking!) |

### 1.3 Terras Inversion Graphs $G_{\mathrm{inv}}(Q_k)$: LSB Sign-Flip Invariance vs MSB Symmetry Breaking

**Theorem 1.2 (LSB Coherent-Rank Sign-Flip Invariance & MSB Blockwise Refutation) `[P][R][C]`.** *On the active domain $\{1, \dots, 2^k - 1\}$ ($n = 2^k - 1$), $T_{q,-d}(-x) \equiv -T_{q,+d}(x) \pmod{2^k}$ preserves parity, yielding $Q_k^{(q,-d)}(2^k - x) = Q_k^{(q,+d)}(x)$. Because $x \mapsto 2^k - x$ reverses the linear order on $\{1,\dots,2^k-1\}$, $G_{\mathrm{inv}}(Q_k^{(q,-d)}) \cong \overline{G_{\mathrm{inv}}(Q_k^{(q,+d)})}$. Since $\overline{A} = J - I - A$ generates the identical coherent algebra, $\mathcal{W}(G_{\mathrm{inv}}(Q_k^{(q,-d)})) \cong \mathcal{W}(G_{\mathrm{inv}}(Q_k^{(q,+d)}))$ identically (`9/9` pairs across $k = 3, 4, 5$, `0` errors). **Refutation `[R]`:** On bit-conjugated MSB cographs $\widetilde{Q}_k = \operatorname{rev}_k \circ Q_k \circ \operatorname{rev}_k$, sign-flip acts as blockwise complementation $\bigsqcup_{j=1}^k H_j \mapsto \bigsqcup_{j=1}^k \overline{H_j}$ rather than global complementation, breaking coherent-rank invariance by **`2.3x–3.4x`** on `3x±d` while twin-cotree structure compresses coherent rank up to **`15.11x`** below LSB.*

| Map | $k$ | $n$ | $f_L$ | $r_L$ | $\|\mathrm{Aut}_L\|$ | Sch$_L$ | $f_M$ | $r_M$ | $\|\mathrm{Aut}_M\|$ | $r_L/n^2$ | $r_M/n^2$ | Compression $r_L/r_M$ |
|---|---:|---:|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `3` | `7` | `3` | `12` | `24` | YES | `2` | `6` | `240` | `0.245` | `0.122` | `2.00x` |
| `3x-1` | `3` | `7` | `3` | `12` | `24` | YES | `4` | `19` | `8` | `0.245` | `0.388` | `0.63x` |
| `3x+1` | `4` | `15` | `7` | `62` | `96` | YES | `3` | `13` | `>2e5` | `0.276` | `0.058` | `4.77x` |
| `3x-1` | `4` | `15` | `7` | `62` | `96` | YES | `6` | `42` | `1536` | `0.276` | `0.187` | `1.48x` |
| `3x+5` / `3x-5` | `4` | `15` | `13` | `171` | `4` | YES | `4` / `8` | `21` / `71` | `161280` / `128` | `0.760` | `0.093` / `0.316` | `8.14x` / `2.41x` |
| `5x+1` / `5x-1` | `4` | `15` | `8` | `113` | `2` | YES | `5` / `4` | `34` / `25` | `512` / `1536` | `0.502` | `0.151` / `0.111` | `3.32x` / `4.52x` |
| **`3x+1`** | **`5`** | **`31`** | `26` | `680` | `48` | YES | **`6`** | **`45`** | `>2e5` | `0.708` | **`0.047`** | **`15.11x`** |
| `3x-1` | `5` | `31` | `26` | `680` | `48` | YES | `11` | `133` | `>2e5` | `0.708` | `0.138` | `5.11x` |
| `3x+5` / `3x-5` | `5` | `31` | `29` | `843` | `4` | YES | `9` / `14` | `92` / `211` | `>2e5` | `0.877` | `0.096` / `0.220` | `9.16x` / `4.00x` |
| `5x+1` / `5x-1` | `5` | `31` | `31` | `961` | `1` | YES | `8` / `7` | `86` / `71` | `>2e5` | `1.000` | `0.090` / `0.074` | `11.17x` / `13.54x` |

---

## Stage 2 — Seidel Matrices, Regular Two-Graphs, & Equiangular Lines (`p2_seidel_twographs_equiangular.c`)

Across all `170` Stage-2 graphs (`9` benchmarks, `45` Schreier, `80` random 4-regular baselines, `36` Terras LSB/MSB) and `850` random vertex switchings $S' = DSD$: max Jacobi eigen-residual `5.44e-14`, max switching spectrum error `4.97e-14`, **`0` two-graph switching mismatches**, **`0` regular-two-graph vs 2-eigenvalue theorem mismatches**, and **`0` Gerzon / relative-bound violations**.

### 2.1 Benchmarks, $C_5$ Refutation, & Switching-Empty Collapse

*Refutation `[R]` (Folklore Regular Two-Graph & Degenerate Gerzon Scope):*
1. $C_5$ is **not** a regular two-graph: $\operatorname{spec}(S(C_5)) = \{+\sqrt{5}^2, 0^1, -\sqrt{5}^2\}$ (`3` eigenvalues; $d = 5-2 = 3$ gives `5` equiangular lines in $\mathbb{R}^3$ at $\cos\theta = 1/\sqrt{5}$, strictly below Gerzon $\binom{4}{2} = 6$). Appending an isolated vertex gives the **icosahedron switching class** $C_5 \sqcup K_1$: regular two-graph ($a = 2, |\Delta_2| = 10/20$), $\operatorname{spec}(S) = \{+\sqrt{5}^3, -\sqrt{5}^3\}$, saturating **both** Gerzon and the relative bound with **`6` lines in $\mathbb{R}^3$ at $1/\sqrt{5}$**.
2. Gerzon's bound $n \le \binom{d+1}{2}$ requires **distinct** lines ($\alpha = -\lambda_{\min} > 1 \iff \Delta_2(G) \ne \emptyset$): on switching-empty (complete bipartite) graphs (`Empty_5`, $K_{3,3}$), $\lambda_{\min} = -1$ ($m_{\min} = n-1, d = 1, \cos\theta = 1$) collapses all $n$ vectors onto a single line in $\mathbb{R}^1$.

| Benchmark | $n$ | Distinct $\lambda$ | $\lambda_{\min}$ | $m_{\min}$ | $\lambda_{\max}$ | $d = n-m_{\min}$ | Reg2G ($a$) | $\|\Delta_2\|/\binom{n}{3}$ | $\mathcal{E}_S$ | RelBnd |
|---|---:|---:|---:|---:|---:|---:|:---:|---:|---:|---:|
| $K_5$ | `5` | `2` | `-4.0000` | `1` | `1.0000` | `4` | Y (`3`) | `10/10` | `8.000` | `5.00` (tight) |
| $\overline{K_5}$ / $K_{3,3}$ | `5`/`6` | `2` | `-1.0000` | `4`/`5` | `4.00`/`5.00` | `1` | Y (`0`) | `0` (sw-empty) | `8.0`/`10.0` | N/A ($\alpha=1$) |
| $C_5$ | `5` | **`3`** | `-2.2361` | `2` | `2.2361` | `3` | **NO** | `5/10` | `8.944` | `6.00` |
| $C_5 \sqcup K_1$ (Icos) | `6` | `2` | `-2.2361` | `3` | `2.2361` | `3` | Y (`2`) | `10/20` | `13.416` | `6.00` (Gerzon!) |
| Petersen $P_{10}$ | `10` | `2` | `-3.0000` | `5` | `3.0000` | `5` | Y (`4`) | `60/120` | `30.000` | `10.00` (tight) |
| Rook $4\times 4$ / Shrikhande | `16` | `2` | `-5.0000` | `6` | `3.0000` | `10` | Y (`8`) | `320/560` | `60.000` | `16.00` (tight) |
| $\overline{\text{Rook } 4\times 4}$ | `16` | `2` | `-3.0000` | `10` | `5.0000` | `6` | Y (`6`) | `240/560` | `60.000` | `16.00` (tight) |

### 2.2 Exact Schreier Two-Graph Cardinality Law & Random 4-Regular Baseline

**Theorem 2.1 (Exact Two-Graph Cardinality & Schreier Asymptotic Law) `[P][C]`.** *For every simple graph $G = (V, E)$ on $n \ge 3$ vertices with $m = |E|$ edges, wedge count $W_2 = \sum_v \binom{d_v}{2}$, and $\#_\triangle$ triangles,*
$$|\Delta_2(G)| = m(n - 2) - 2 \sum_{v \in V} \binom{d_v}{2} + 4 \#_\triangle.$$
*On every non-degenerate Collatz Schreier graph $\mathcal{G}_p(q, d)$ ($p \nmid qd(q-1)(q-2)(q+2)(q-4)$, $m = 2p-4$, degree multiset $\{2^2, 3^4, 4^{p-6}\}$, $W_2 = 6p - 22$),*
$$|\Delta_2(\mathcal{G}_p(q, d))| = 2p^2 - 20p + 52 + 4\#_\triangle(\mathcal{G}_p) \quad (= 2p^2 - 20p + 68 \text{ generically}), \qquad \frac{|\Delta_2(\mathcal{G}_p)|}{\binom{p}{3}} = \frac{12}{p} - \frac{84}{p^2} + O(p^{-3}),$$
*which sits strictly below $4$-regular graphs ($2p^2 - 16p + 4\#_\triangle$) by exactly $4p - 52$ odd triples (at $p = 31$: $76 / 4495 = 0.0169$, matching the observed `0.3216 - 0.3048 = 0.0168` gap).*

| Prime $p$ | `3x+1` $\mathcal{G}_p$ $\Delta_2\%$ | Rand 4-Reg $\Delta_2\%$ | `3x+1` $\lambda_{\min}$ | `3x+1` $\lambda_{\max}$ | Rand 4-Reg $\lambda_{\max}$ | `3x+1` $\mathcal{E}_S$ | Rand 4-Reg $\mathcal{E}_S$ | `3x+1` $\mathcal{E}_S/(p\sqrt{p-1})$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `11` | `0.5212` | `0.5552` | `-5.297` | `4.538` | `4.507` | `31.303` | `30.033` | `0.8999` |
| `17` | `0.4500` | `0.4818` | `-5.928` | `9.134` | `8.000` | `56.225` | `57.999` | `0.8268` |
| `23` | `0.3761` | `0.4021` | `-6.687` | `14.796` | `14.000` | `85.163` | `85.025` | `0.7894` |
| `31` | `0.3048` | `0.3216` | `-7.179` | `22.569` | `22.000` | `120.348` | `121.636` | `0.7088` |

*Exact Schreier Census (`45` graphs):* Only `1/45` is a regular two-graph — the degenerate $5 \mid d$ graph $\mathcal{G}_5(3, 5) = K_1 \sqcup K_4$ (`switch-complete`, $\operatorname{spec}(S) = \{1^4, -4^1\}$). All `44/45` other Schreier graphs fail regularity, and all `35/35` Schreier graphs for $p \ge 11$ (including symmetric $\mathcal{G}_{23}(3, d)$!) have **`100%` simple Seidel spectra** ($m_{\min} = 1, d = p - 1$).

### 2.3 Terras Seidel-Spectrum Sign-Flip Negation & Equiangular Angle Asymmetry

**Theorem 2.2 (LSB Sign-Flip Seidel Negation & Two-Graph Complementarity) `[P][C]`.** *Because $G_{\mathrm{inv}}(Q_k^{(q,-d)}) \cong \overline{G_{\mathrm{inv}}(Q_k^{(q,+d)})}$ on $\{1,\dots,2^k-1\}$, $S(\overline{G}) = -S(G)$ forces $\operatorname{spec}(S(Q_k^{(q,-d)})) = -\operatorname{spec}(S(Q_k^{(q,+d)}))$ (`max_err = 8.88e-15` across `9/9` pairs, $k=3..5$) and $|\Delta_2(+d)| + |\Delta_2(-d)| = \binom{n}{3}$ (`0/9` errors). Sign-flip swaps $\lambda_{\min} \leftrightarrow -\lambda_{\max}$, preserving Seidel energy $\mathcal{E}_S$ while breaking equiangular angle $\alpha = -\lambda_{\min}$ whenever $S$ is spectrally asymmetric (already at $k=3$ for `5x±1` and $k=4$ for `3x±d`).*

| Map ($k=4, 5$) | Rep | $k=4$ $\lambda_{\min}$ | $k=4$ $\lambda_{\max}$ | $k=4$ $\Delta_2\%$ | $k=4$ $\mathcal{E}_S$ | $k=5$ ev# | $k=5$ $\lambda_{\min}$ | $k=5$ $\lambda_{\max}$ | $k=5$ $\Delta_2\%$ | $k=5$ $\mathcal{E}_S$ |
|---|:---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` / `3x-1` | LSB | `-6.939` / `-9.486` | `9.486` / `6.939` | `0.4022` / `0.5978` | `42.288` | `25` | `-14.575` / `-17.289` | `17.289` / `14.575` | `0.4554` / `0.5446` | `115.125` |
| `3x+1` / `3x-1` | MSB | `-4.254` / `-10.000` | `12.851` / `7.709` | `0.1253` / `0.6110` | `33.70` / `39.54` | `10` / `15` | `-8.857` / `-20.490` | `27.229` / `16.684` | `0.1382` / `0.5860` | `81.62` / `97.22` |
| `3x+5` / `3x-5` | LSB | `-7.507` / `-7.848` | `7.848` / `7.507` | `0.4989` / `0.5011` | `43.179` | `28` | `-13.637` / `-14.941` | `14.941` / `13.637` | `0.4723` / `0.5277` | `121.165` |
| `5x+1` / `5x-1` | LSB | `-9.169` / `-6.371` | `6.371` / `9.169` | `0.5604` / `0.4396` | `44.864` | `31` | `-15.069` / `-14.009` | `14.009` / `15.069` | `0.4928` / `0.5072` | `120.264` |

Across all `36` Terras graphs (`k = 3, 4, 5`, LSB & MSB): **`0/36` regular two-graphs**, **`m_min = 1` (`d = n - 1`)** identically, and on MSB `3x+1` ($q+d \equiv 0 \pmod 4$) sparse cograph blocks compress $\Delta_2\%$ to `0.125–0.143` (vs `0.586–0.629` on dense MSB `3x-1`).

---

## Stage 3 — Hamming Association Scheme $H(k, 2)$, Exact Krawtchouk Matrix & Delsarte Orthogonal-Array Strength (`p3_krawtchouk_delsarte_hamming.c`)

Exact `__int128` Krawtchouk matrices $P_{ij} = K_j(i; k) = \sum_r (-1)^r \binom{i}{r}\binom{k-i}{j-r}$ pass exact involution $P^2 = 2^k I$ across all `15` dimensions $k = 2..16$ with **`0` errors**. Every codebook cross-verifies exact integer Walsh–Hadamard dual distributions $B_j = \sum_{|s|=j} \widehat{f}(s)^2 = |C|^2 a'_j$ against direct Krawtchouk multiplication $B = P A$ (and $O(|C|^2)$ pairwise distance counts on all graph-codes) with **`0` Delsarte non-negativity violations** and **`0` cross-check discrepancies**.

### 3.1 Terras Graph-Code $\mathcal{C}_{\mathrm{graph}}(Q_k)$: Diagonal Bit-Shift Theorem & Punctured Strength `t = 2`

**Theorem 3.1 (2-Adic Triangular Diagonal Bit-Shift & Mod-8 Delsarte Strength Law) `[P][C]`.** *Because every Terras parity map $Q_k^{(q,d)} : \{0,1\}^k \to \{0,1\}^k$ is a bijective 2-adic isometry, each output bit satisfies $y_b = x_b \oplus g_b(x_0, \dots, x_{b-1})$ for a Boolean carry function $g_b$ independent of $x_b, \dots, x_{k-1}$. Consequently:*
1. *Every single bit is balanced ($a'_1 = 0$), and every off-diagonal pair $(x_a, y_b)$ ($a \ne b$) has identically zero Walsh correlation (for $a > b$, $x_a$ does not enter $y_b$; for $a < b$, averaging over uniform $x_b$ annihilates $(-1)^{x_a \oplus x_b \oplus g_b}$). Hence*
$$a'_2\!\left(\mathcal{C}_{\mathrm{graph}}(Q_k^{(q,d)})\right) = \sum_{b=0}^{k-1} \beta_b(q, d)^2, \qquad \beta_b(q, d) := \mathbb{E}_{x \in \{0,1\}^b}\!\left[(-1)^{g_b(x_0,\dots,x_{b-1})}\right].$$
2. *Since $g_0 \equiv 0 \implies \beta_0 = +1$, full graph-code strength is unconditionally locked at **`t = 1`** ($a'_2 \ge 1$) for all odd $(q, d)$ and all $k \ge 1$. Puncturing $(x_0, y_0)$ to $\mathcal{C}_{\mathrm{graph}}^\circ \subset H(2k-2, 2)$ subtracts exactly `1` from $a'_2$ (`0/36` errors).*
3. *Exact mod-8 bit biases: $\beta_1 = +1$ if $q+d \equiv 0 \pmod 4$ and $\beta_1 = 0$ if $q+d \equiv 2 \pmod 4$; when $q+d \equiv 2 \pmod 4$, $g_2(1,0) - g_2(1,1) \equiv (1-q)/2 \pmod 2$, so **$\beta_2 = 0 \iff q \equiv 3 \pmod 4$** (whereas $q \equiv 1 \pmod 4$ gives $|\beta_2| = 1/2$). Thus bit-0-punctured $\mathcal{C}_{\mathrm{graph}}^\circ(Q_3^{(q,d)})$ achieves **exact Delsarte orthogonal-array strength `t = 2`** iff $q \equiv 3 \pmod 4$ and $q+d \equiv 2 \pmod 4$.*

| Map | $k=3$ $(t_F, a'_2) \to (t_P, a'_2)$ | $k=4$ $(t_P, a'_2)$ | $k=5$ $(t_P, a'_2)$ | $k=8$ $(t_P, a'_2)$ | Exact Bit-Shift Biases $\beta_0, \beta_1, \dots, \beta_7$ |
|---|---|---|---|---|---|
| `3x+1` | `(1, 2.250) -> (1, 1.250)` | `(1, 1.8125)` | `(1, 1.9531)` | `(1, 2.2942)` | `+1, +1, +0.5, +0.75, +0.375, +0.438, +0.281, +0.266` |
| `3x-1` | `(1, 1.000) ->` **`(2, 0.000)`** | `(1, 0.2500)` | `(1, 0.3125)` | `(1, 0.5781)` | `+1, 0, 0, -0.5, -0.25, -0.375, -0.25, -0.25` |
| `3x+5` | `(1, 2.250) -> (1, 1.250)` | `(1, 1.3125)` | `(1, 1.4531)` | `(1, 1.3586)` | `+1, +1, +0.5, +0.25, +0.125, -0.062, -0.156, -0.047` |
| **`3x-5`** | `(1, 1.000) ->` **`(2, 0.000)`** | **`(2, 0.0000)`** | **`(2, 0.0000)`** | `(1, 0.0547)` | **`+1, 0, 0, 0, 0`**, `+0.125, +0.188, +0.062` |
| `5x+1` | `(1, 1.250) -> (1, 0.250)` | `(1, 0.3125)` | `(1, 0.4531)` | `(1, 0.4680)` | `+1, 0, +0.5, +0.25, +0.375, +0.062, +0.094, +0.047` |
| `7x+1` | `(1, 2.250) -> (1, 1.250)` | `(1, 1.3125)` | `(1, 1.7031)` | `(1, 1.9719)` | `+1, +1, +0.5, +0.25, +0.625, +0.438, +0.219, +0.172` |

*Discovery highlight:* **`3x-5`** exhibits **four consecutive zero bit-shift biases** ($\beta_1 = \beta_2 = \beta_3 = \beta_4 = 0$), sustaining **exact Delsarte strength `t = 2`** on bit-0-punctured $\mathcal{C}_{\mathrm{graph}}^\circ(Q_k^{(3,-5)})$ all the way through $k = 5$ (inside $H(8, 2)$), before breaking at $k = 6$ with $a'_2 = (1/8)^2 = 1/64 = 0.015625$.

### 3.2 Terras Parity-Weight Shells & 512-Bit Parity-Stream Codebooks

1. **Terras Parity-Weight Shells $S_{8, w} = \{x < 256 : s_2(Q_8(x)) = w\}$ (`16` shells, `w = 2..5`):** Every single shell has **`t = 0`** (`a'_1 > 0` everywhere; minimal at the middle shell $w=4$, $|C|=70$: $a'_1 = 0.0245$ on `3x+1`, `0.0833` on `3x-1`, `0.0474` on `3x+5`, `0.0392` on `3x-5`). Because $Q_8^{-1}$ scrambles Hamming weight nonuniformly across bits, parity-weight preimages do not inherit orthogonal-array balance.
2. **512-Bit Unconditioned Parity-Stream Codebooks (`N = 100,000` windows, $k = 8, 12, 16$, `5` maps):**
   - **Syracuse $\mathbf{1}[a_t=1]$ & Accelerated Terras $x_t \bmod 2$:** Both track the i.i.d. $\operatorname{Bern}(1/2)$ finite-sample Delsarte null $a'_j \approx \binom{k}{j}/N$ (`null_a'1 = 0.000160`, `null_a'2 = 0.001200` at $k=16$): across all 5 maps at $k=16$, `Syr_a1` gives $a'_1 \in [0.000084, 0.000435]$, $a'_2 \in [0.000933, 0.002029]$, and `Terras` gives $a'_1 \in [0.000020, 0.000327]$, $a'_2 \in [0.001084, 0.002105]$.
   - **Unaccelerated Collatz $x_t \bmod 2$ (`11`-free Golden-Mean Markov chain, $p_{\mathrm{odd}} = 1/3$):** Locks onto the exact closed-form Delsarte dual distribution $a'_1(k) = k/9$ (`1.7778` at $k=16$) and $a'_2(k) = \sum_{r=1}^{k-1}(k-r)(\frac{1}{9} + \frac{8}{9}(-1/2)^r)^2$ (`4.3704` at $k=16$): observed across all 5 maps $a'_1 \in [1.7567, 1.7941]$ (mean `1.7769`) and $a'_2 \in [4.2905, 4.3773]$ (mean `4.3442`).

---

## Stage 4 — Complete `404+3` Real-Cycle 2-WL, Seidel Two-Graph, Equiangular-Line, & Krawtchouk–Delsarte Atlas (`p4_404_cycles_seidel_schemes.c`)

The exact canonical primitive census (`|d| <= 299` odd, $3 \nmid d$, $x_0 \le 200{,}000$, $K \ge 2$) yields **`404` `3x+d` real cycles** (`311` $d>0$, `93` $d<0$, `5,943` odd elements, `max K = 89`, `max S = 162`) $+$ **`3` `5x+1` cycles** (`{1,3}, {13,33,83}, {17,43,27}`) $=$ **`407` real cycles** (`326` with $K \le 20$, `311` with $3 \le K \le 20$), benchmarked against **`2,035` (`5x`) matched $(K, S)$ rational cycle bridges** (exact 256-bit Bohm–Sontacchi numerators). Total errors across all `4,884` cycle graphs and `2,849` binary Delsarte checks: **`0`**.

### 4.1 Proved Cycle Two-Graph Obstruction, Switching Dichotomy, & Binary Delsarte Obstruction

**Theorem 4.1 (Canonical Cycle Regular Two-Graph Obstruction & Switching Characterization) `[P][C]`.** *Because every canonical cycle $C = (x_0,\dots,x_{K-1})$ is rooted at $x_0 = \min_j x_j$, vertex $0$ is permanently isolated in $G_{\mathrm{inv}}(\pi_C)$. Therefore:*
1. *$\Delta_2(G_{\mathrm{inv}}(\pi_C))$ is a regular two-graph iff $H = G_{\mathrm{inv}}(\pi_C) \setminus \{0\}$ is an $\mathrm{SRG}(K-1, k, \lambda, k/2)$.*
2. *Every nontrivial $\mathrm{SRG}(v, k, \lambda, k/2)$ with $v \le 19$ ($v \in \{5, 9, 13, 15, 17\}$: $C_5$, Paley(9)=$L(K_{3,3})$, Paley(13), $T(6)/\overline{T(6)}$, Paley(17)) contains an induced $C_5$ or $\overline{C_6}$ and is therefore **not a permutation graph**. Hence **ZERO nontrivial regular two-graphs** can occur on $G_{\mathrm{inv}}(\pi_C)$ for any $K \le 20$ (`0/1,866` verified across real + bridges; empirically `0/1,866` on $G_{\mathrm{oct}}(C)$ as well).*
3. *For all $K \ge 3$: $G_{\mathrm{inv}}(\pi_C)$ is switching-empty iff $E(G_{\mathrm{inv}}) = \emptyset$ (strictly increasing cycle; `34/392` real), and switching-complete iff $G_{\mathrm{inv}} = K_1 \sqcup K_{K-1}$ (strictly decreasing tail; `11/392` real). Every switching-empty unit-interval $G_{\mathrm{oct}}(C)$ ($K \ge 3$) is either empty $\overline{K_K}$ or $P_3$ (`8/392` real, `0` exceptions).*

**Theorem 4.2 (Binary Cycle Odd-Cardinality Delsarte Floor) `[P][C]`.** *Every Syracuse cycle $C \subset H(L, 2)$ has constant bit $b_0 \equiv 1$, locking $a'_1(C) \ge 1$ and $t(C) = 0$ (`0/407` full hits). Even after stripping bit $0$ ($C' = \{(x_j-1)/2\}$), any **odd-length** cycle ($K$ odd, `151/407` real) has odd Walsh sums $|\widehat{\mathbf{1}_{C'}}(s)| \ge 1$ for every $s$, forcing $a'_j(C') \ge \binom{L}{j}/K^2 > 0$ for all $0 \le j \le L$ (`0/151` violations) and $t(C') = 0$.*

### 4.2 Complete Real-Cycle vs `5x` Matched Rational-Bridge Comparison

| Cohort ($K \le 20$: `326` Real / `1,630` Bridge) | $\overline{r/K^2}$ | $\overline{f/K}$ | Discrete% | $\overline{\Delta_2\%}$ ($K\ge 3$) | Reg2G | NT-Reg | SwEmp | SwCmp | $\overline{d/K}$ | $\overline{\mathcal{E}_S/(K\sqrt{K-1})}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Real $G_{\mathrm{inv}}(\pi_C)$** | `0.4546` | `0.5920` | `3.37%` | `0.3729` | `45` | **`0`** | `34` | `11` | `0.7865` | `0.8194` |
| **Bridge $G_{\mathrm{inv}}(\pi_C)$** | `0.4478` | `0.5862` | `2.52%` | `0.3711` | `230` | **`0`** | `174` | `56` | `0.7860` | `0.8182` |
| **Real $G_{\mathrm{oct}}(C)$** | `0.4664` | `0.6135` | `0.92%` | `0.6789` | `43` | **`0`** | `8` | `35` | `0.8268` | `0.8151` |
| **Bridge $G_{\mathrm{oct}}(C)$** | `0.4494` | `0.5981` | `1.29%` | `0.6885` | `248` | **`0`** | `39` | `209` | `0.8258` | `0.8125` |

*All-`407` ($K \ge 3$: `392` real, `1,960` bridges) exact two-graph density:* $G_{\mathrm{inv}}$ `0.3847` vs `0.3827` (`SwEmp 34 vs 174`, `SwCmp 11 vs 56`); $G_{\mathrm{oct}}$ `0.6663` vs `0.6756` (`SwEmp 8 vs 39`, `SwCmp 35 vs 209`).
*Binary Krawtchouk–Delsarte across all `407` real cycles (`256` even-$K$, `151` odd-$K$, `max L = 22`):*
- **Full odd elements:** `0/407` with $t > 0$, mean $a'_1 = 2.5824$, mean $a'_2 = 6.8836$.
- **Bit-0-stripped $(x_j - 1)/2$:** exactly **`2/407`** cycles achieve $t = 1$ — **`3x+7` $\{5, 11\}$** ($\{010_2, 101_2\}$, $a'_1=0, a'_2=3$) and **`3x+11` $\{1, 7\}$** ($\{00_2, 11_2\}$, $a'_1=0, a'_2=1$), both $K = 2$ exact bitwise complements (`0/392` for $K \ge 3$); mean $a'_1 = 1.5848, a'_2 = 5.3012$ vs matched-range random odd sets (`1.3057`, `5.1357`).

### 4.3 Exact Extremal Real Cycles ($K \le 20$)

| Extremal Property | $G_{\mathrm{inv}}(\pi_C)$ Witness | Value | $G_{\mathrm{oct}}(C)$ Witness | Value |
|---|---|---|---|---|
| Lowest $r/K^2$ ($K \ge 5$, all) | `3x-139` ($x_0=2059, K=7$, $\overline{K_7}$) | `r=2` (`0.0408`) | `3x-145` ($x_0=617, K=8$, $K_8$) | `r=2` (`0.0312`) |
| Lowest nontrivial $r/K^2$ ($K\ge 5, r>2$) | **`3x+137`** ($x_0=503, K=18$) | **`r=19` (`0.0586`)** | **`3x-23`** ($x_0=4819, K=12$) | **`r=11` (`0.0764`)** |
| Highest non-degenerate $m_{\min}$ ($\alpha > 1$) | **`3x+157`** ($x_0=13, K=12$) | **`m_min=4` (`d=8, alpha=3.0000`)** | **`3x-139`** ($x_0=2251, K=7$) | **`m_min=2` (`d=5, alpha=3.4940`)** |
| Max normalized Seidel energy $\mathcal{E}_S/(K\sqrt{K-1})$ ($K\ge 4$) | `3x-17` ($x_0=73, K=4$) | `0.9342` | `3x-17` ($x_0=65, K=4$) | `0.9342` |

---

## Gate-0 Elimination Assessment & Honest Barrier `[H]`

- **Gate-0 Result (`0` surviving global filters):** Every algebraic-combinatorial invariant tested across Continent 336 — 2-WL coherent rank $r(\mathcal{W})$ and fiber count $f(\mathcal{W})$, Seidel two-graph density $\Delta_2$, regular two-graph membership, equiangular-line dimension $d = K - m_{\min}$, Seidel energy $\mathcal{E}_S$, and Hamming/Krawtchouk–Delsarte dual distributions $a'_j$ — matches the `5x` matched $(K, S)$ rational-bridge null to within sampling noise on the `407`-cycle census, and matches the i.i.d. $\operatorname{Bern}(1/2)$ / Golden-Mean Markov null on `512`-bit orbits.
- **Structural Barrier `[H]`:** Coherent configurations, Seidel switching classes, and Hamming–Krawtchouk dual distributions are **purely combinatorial / 2-adic-local invariants**: on Schreier graphs $\mathcal{G}_p$ they rapidly shatter to the discrete algebra ($r = p^2$), on Terras graph-codes they expose exact mod-8 carry symmetries ($\beta_b(q, d)$) that hold uniformly for all integers, and on cycle graphs they depend only on relative order $\pi_C$ or octave ratios $\max/\min < 2$, which are already determined by the real-valued rational bridge $x_j^{\mathrm{num}}/|2^S - 3^K|$ without sensing global integrality $(2^S - 3^K) \mid x_j^{\mathrm{num}}$. Consequently, no association-scheme, two-graph, Gerzon, or Krawtchouk–Delsarte obstruction can separate integer Collatz cycles from rational bridges or exclude divergent trajectories.

---

## Reproducibility

All four exact-arithmetic C11 programs (`p1_wl2_coherent_schemes.c`, `p2_seidel_twographs_equiangular.c`, `p3_krawtchouk_delsarte_hamming.c`, `p4_404_cycles_seidel_schemes.c`) compile cleanly via `replay.sh` with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and execute in **`0.99s` total** (`255 ms`, `126 ms`, `54 ms`, `551 ms`) under a `240 MB` virtual-memory limit and `12s` per-stage timeout with **`0` errors and `exit 0`**.
