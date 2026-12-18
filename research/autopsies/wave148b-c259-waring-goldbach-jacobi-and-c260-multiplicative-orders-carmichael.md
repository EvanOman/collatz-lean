# Wave 148B — Continent 259 (Additive Number Theory: Waring $\mathcal{W}_{k,s}$ Phase Transitions, Goldbach/Lemoine Bridge & Jacobi $r_4/r_8$ Laws, Test 286) & Continent 260 (Multiplicative Group $(\mathbb{Z}/x_t\mathbb{Z})^\times$, Bilateral $50/50$ Jacobi-2 Kill, Hasse/Artin Rigidity & Carmichael $\lambda(x_t)$, Test 287)

> **Wave:** 148B (Continents `259–260` — **260 Continents Milestone**, Elimination Filter Tests `286–287`, **Candidate Dossier `#96`**)  
> **Methodology:** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) (Stage-1 exact-arithmetic C11 & Python fast-kill + proof construction, `0` LOC Lean)  
> **Status:** Both sub-tracks independently replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero warnings, zero errors) and hygiene-clean.

---

## Part I — Continent 259 (Test 286): Additive Number Theory Under Collatz — Waring $s$-Sums of $k$-th Powers $\mathcal{W}_{k,s}$ Phase Transitions ($k = 3 \dots 16$), Goldbach/Lemoine Singular-Series Bridge, & Jacobi $r_2, r_3, r_4, r_8$ Laws

# Wave 148B-A — Continent 259 (Test 286): Additive Number Theory Under Collatz — Exact Waring Power-Sum Phase Transitions, Goldbach & Lemoine Singular-Series Bridges, & Jacobi Square-Representation Identities

> **Wave:** 148B-A (Continent `259`, Elimination Filter Test `286`)  
> **Scope:** Additive representation theory along Syracuse orbits $T(x) = (3x + 1) / 2^{v_2(3x+1)}$ across three new territories strictly distinct from `C242` (binary quadratic forms & $\mathcal{S}_3 = \{x \not\equiv 7 \bmod 8\}$) and `C255` (quadratic field class numbers $h_\pm(x_t)$): (i) Waring $s$-sums of $k$-th powers $\mathcal{W}_{k, s} = \{\sum_{j=1}^s a_j^k : a_j \in \mathbb{Z}_{\ge 0}\}$ for $k \in \{3, 4, 5, 6, 7, 8, 9, 10, 12\}$ (+ bonus $k = 16$), (ii) Goldbach $r_G(2x_t), r_G(3x_t+1)$ and Lemoine/Levy $r_L(x_t)$ prime-partition dynamics, and (iii) Jacobi $r_2, r_3, r_4, r_8$ representation identities and exact coprime divisor-sum moments (building on `C241`'s $\sigma(x_0)\sigma(x_1)/(x_0 x_1) = 6/5$).  
> **Methodology:** Stage-1 exact proof construction + exact-arithmetic C11 & Python certification + mandatory Gate-0 calibration across `3x-1`, `3x+5`, `5x+1`, and all `404` real primitive `3x ± d` cycles (`|d| <= 299`, `5,943` odd nodes, max node `2,277,097`); `0` LOC Lean.  
> **Verification Status:** All `6` self-contained modules (`p1_waring_automata.py`, `p1b_cubes_census.c`, `p2_goldbach_lemoine.c`, `p3_jacobi_squares.c`, `p4_404_cycles_audit.c`, `p5_analytic_checks.py`) compile cleanly (`gcc -O2 -Wall -Wextra -Werror -std=c11`) and exit `0` via `replay.sh` under `(ulimit -v 240000 && timeout 12s ...)` per binary/script (`2.78s` total wall time).

---

## Executive Summary

We establish the **exact modular and global phase boundary** for Collatz orbits confined to Waring power-sum sets $\mathcal{W}_{k, s}$, prove **exact transfer bridges and closed-form Euler-product transport laws** for Goldbach, Lemoine, and Jacobi $2, 3, 4, 8$-square representation counts, and isolate the **profinite rational-cycle and coprime Haar-mixing walls** that prevent additive representation counts from obstructing general Collatz orbits.

| ID | Result | Status | Gate-0 Sharpness / Calibration Witness |
|---|---|---|---|
| **Theorem 259.1** | **Exact Waring-Collatz Phase Transition $s_*^{\text{mod}}(k)$ (`k = 3..12`, `+16`):** For every **even** $k$, finite-modulus Collatz automata certified by integer Bellman–Ford potentials unconditionally kill **all nontrivial $3x+1$ cycles and all divergent orbits** inside $\mathcal{W}_{k, s}$ up to exact sharp thresholds: **`s_*(4) = 10`** (`M=16`, `62.50%` odd density, 5-vertex potential $\Phi = (0,1,2,0,0)$), **`s_*(6) = 5`** (`M=392=8\cdot 49`, $\mu^*=13/8$; sharper `M=5096`, $\mu^* \ge 26/15$), **`s_*(8) = 10`** (`M=32`, $\mu^*=2$, span `1`), **`s_*(10) = 6`** (`M=200=8\cdot 25`, $\mu^*=2$), **`s_*(12) = 10`** (`M=16`, $\mu^*=2$), and bonus **`s_*(16) = 38`** (`M=64`, $\mu^*=8/5$, `59.38%` odd density) — zero Baker/Rhin/Barina. At $s = s_*^{\text{mod}}(k) + 1$, an explicit rational periodic orbit of mean $< \log_2 3$ lies in $\mathcal{W}_{k, s}(\mathbb{Z}_p)$ for every $p \nmid D$ (with $\mathcal{W}_{k, s}(\mathbb{Z}_p) = \mathbb{Z}_p$ for all $p \mid D$), proving **no modulus $M \ge 1$ can advance past $s_*^{\text{mod}}(k)$**. | **`[P][C]`** | `3x-1`: $s_* = 0$ $\forall k$ (`{5,7} \subset \mathcal{W}_{4,7} \subset \mathcal{W}_{4,10}`); `5x+1`: `{1,3} \subset \mathcal{W}_{4,3}` attains exact $X_{\max} = 1$ at $\mu^* = 5/2$; `404` cycles: `17/404` in $\mathcal{W}_{4,10}$ (`0/404` with $d \equiv 1 \bmod 16, x_{\min} > |d|$) |
| **Theorem 259.2** | **Odd-Exponent Universal $-1$ Wall & Bennett Global Kill of Pure $k$-th Powers:** For every **odd** $k \ge 1$, every $s \ge 1$, and every modulus $M \ge 2$, $-1 \equiv (M-1)^k \in \mathcal{W}_{k, s} \bmod M$ creates a weight-$1$ self-loop $-1 \xrightarrow{1} -1$, locking $\mu^*(G_M) = 1 < \log_2 3$ ($s_*^{\text{mod}}(k) = 0$). Globally, however, Bennett's theorem (2001) on $|A X^k - B Y^k| = 1$ forces at most one $a_t = 1$ step and zero $a_t = 2$ steps ($x_t > 1$), **unconditionally killing all nontrivial cycles and divergent orbits in pure $k$-th powers $\mathcal{W}_{k, 1}$ for EVERY $k \ge 2$** (`0` nontrivial cube transitions up to $a \le 10^6$, $x \le 10^{18}$). | **`[P][C]`** | $10^8$ census: $\mathcal{W}_{3,2}$ max chain `3` (`894179 -> 1341269 -> 7859`), $\mathcal{W}_{3,2}^\pm$ max chain `3` (`2457 -> 1843 -> 2765`), $\mathcal{W}_{3,3}$ max chain `8`; `2/3` `5x+1` cycles lie in $\mathcal{W}_{3,3}$ |
| **Theorem 259.3** | **Exact Goldbach–Collatz Bridge & Lemoine Singular-Series Unification:** Identically for all odd $x_t$, $3 \nmid (3x_t+1)$ and $\mathfrak{S}_2(3x_t+1) \equiv \mathfrak{S}_2(2x_{t+1}) \equiv \mathfrak{S}_L(x_{t+1})$ (`0/33,331` mismatches), driving the $2^{a_t-1}$ Goldbach scaling law and exact stationary means $\mathbb{E}[\mathfrak{S}_2(2x_t)] = 3/2$ (`3x±1`) and $15/8$ (`5x+1`). Coprimality $\gcd(x_t, x_{t+1}) = 1$ yields the closed-form Euler products $r_1(\mathfrak{S}_2) = (\prod(1-(p-1)^{-4})-1)/(\prod(1+(p-1)^{-3})-1)$ (`-0.21441` vs obs `-0.21439` on `3x+1`; `-0.47743` vs `-0.47721` on `5x+1`) and lag-2 $r_2$ via $q_p = P(2^{a_0} \equiv -m \bmod p)$ (`+0.32028` vs `+0.31926` on `3x+1`; exact $p=3$ cancellation `+0.01669` vs `+0.01555` on `5x+1`). | **`[P][C]`** | Exact 4-decimal match across `3x+1`, `3x-1`, `5x+1`; both exact $r_G(2x)/\mathrm{Li}_2(2x)$ and $r_L(x)/\mathrm{Li}_L(x)$ track $\mathfrak{S}_2$ cleanly |
| **Theorem 259.4** | **Forensic Kill of Hardy–Littlewood Residual Correlation & Lemoine Chebyshev Bias:** Apparent $+6.1\sigma$ (`3x+1`) to $+16.4\sigma$ (`3x-1` Lemoine) lag-1 correlations of $r_G/(\mathfrak{S}_2 \mathrm{Li}_2)$ and $r_L/(\mathfrak{S}_2 \mathrm{Li}_L)$ over $[1001, 40001]$ are **100% finite-height $O(1/\log x)$ scale artifacts**: stratifying on the dyadic band $[20001, 40001]$ by $a_t \in \{1, 2, 3\}$ collapses Stouffer $Z$ to **`+1.15` (`rG`) / `+1.45` (`rL`)** on `3x+1` and **`+0.02` / `-1.35`** on `3x-1`, while isolating a genuine **`+1.15%` Chebyshev mod-4 bias** on Lemoine ($x \equiv 1 \bmod 4$ forces $p \equiv 3 \bmod 4$, absent in Goldbach). | **`[C][R]`** | Confirmed symmetrically on both `3x+1` and `3x-1` |
| **Theorem 259.5** | **Exact Jacobi $r_2, r_4, r_8$ Transfer Laws & Unified Coprime $\sigma_k$-Moment Theorem:** Identically for all odd $x_t$, $r_2(3x_t+1) \equiv r_2(x_{t+1})$ and $r_4(3x_t+1) \equiv 3 r_4(x_{t+1})$ (**100% independent of $a_t$**, geometric mean $\exp\mathbb{E}[\log(r_4(3x_t+1)/r_4(x_t))] = 9/4$ on `3x±1` and $15/4$ on `5x+1`), whereas $r_8(3x_t+1) \equiv \frac{2^{3a_t+3}-15}{7} r_8(x_{t+1})$ is exponentially $a_t$-sensitive (`0/50,000` mismatches). The unified coprime moment law $\mathbb{E}[\frac{\sigma_k(x_0)}{x_0^k}\frac{\sigma_k(x_1)}{x_1^k}] = \frac{\zeta(k+1)^2}{\zeta(2k+2)} \frac{2^{k+1}-1}{2^{k+1}+1} \frac{m^{k+1}-1}{m^{k+1}+1}$ recovers `C241`'s **`6/5`** ($r_4$, `3x±1`) and **`18/13`** (`5x+1`), and proves the **new exact eight-square rational expectations `700/697`** (`3x±1`, 7-digit match `1.00430428` vs `1.00430416`) and **`5460/5321`** (`5x+1`, `1.02612358` vs `1.02612291`), plus exact 5-digit lag-1/lag-2 laws (`r1(r8) = -0.49855`, `r2(r8) = +0.00003` on `5x+1`). | **`[P][C]`** | 5–7 digit agreement across `3x+1`, `3x-1`, `5x+1` (`240/240` brute-force checks, `0/50,000` transfer mismatches) |
| **Theorem 259.6** | **Gauss Three-Square $r_3(x_t)/\sqrt{x_t}$ Unification (`C242` $\leftrightarrow$ `C255`):** Via $r_3(x)/\sqrt{x} = \frac{24}{\pi} L(1, \chi_{D_-(x)}) \cdot \mathbf{1}_{x \not\equiv 7 \bmod 8}$ (squarefree $x$, mean $2\pi = 6.2832$), `C242`'s mod-8 $\mathcal{S}_3$ zero-sticking ($7 \to 7$ prob $1/2$ on `3x+1` vs $1/4$ on `3x-1`) flips $r_1(r_3/\sqrt{x})$ from **`+0.0808` (`+9.33\sigma`) on `3x+1`** to **`-0.2873` (`-33.18\sigma`) on `3x-1`** (with `r2 = -0.0044`, reproducing `C255`'s $r_2(E_{2,3}) = 0$) and **`-0.2102` on `5x+1`**. | **`[P][C]`** | Conditioned on $r_3(x_0), r_3(x_1) > 0$, `3x+1` flips to `-0.2161` (`-19.73\sigma`) |
| **Theorem 259.7** | **Complete `404`-Cycle Primitivity Depletion Law:** Across all `5,943` real primitive $3x \pm d$ cycle nodes, `Mean S2 = 1.4714` (`-1.91%` vs `1.5000`), `Mean r4/(8x) = 1.0826` (`-1.28%` vs `1.0966`), and `Mean r8/(16x^3) = 1.001730` (vs `1.002151`); restricting to $\gcd(d, 385) = 1$ (`3,860` nodes) restores `1.4941`, `1.0940`, `1.002055`, proving the offset is quantitatively driven by primitivity $\gcd(x_t, d) = 1$. | **`[C]`** | `0/404` pure $\mathcal{W}_{3,2}$ or $\mathcal{W}_{3,3}$ cycles (`2/3` `5x+1` in $\mathcal{W}_{3,3}$); `17/404` pure $\mathcal{W}_{4,10}$ (`0/404` with $d \equiv 1 \bmod 16, x_{\min} > |d|$) |
| **Barrier 259.8** | **Profinite Waring Wall & Coprime Haar-Mixing Wall:** Every modular Waring kill terminates sharply at $s_*^{\text{mod}}(k) + 1$ where an exact $\widehat{\mathbb{Z}}$ rational cycle enters $\mathcal{W}_{k, s}(\mathbb{Z}_p)$; odd-$k$ modular automata are universally blind via $-1$; and beyond explicit local coprimality Euler products, Goldbach, Lemoine, and Jacobi counts mix completely under Haar dynamics. | **`[R][C]`** | Witnessed explicitly by `{-1}`, `{-5,-7}`, `{-19/11,-23/11,-29/11}`, `{-103/17,...}`, and the $9$-cycle ($D = 3299$) |

---

## Pillar 1 — Exact Waring $s$-Sums of $k$-th Powers $\mathcal{W}_{k, s}$ Phase Transitions

### 1.1 Modular Automaton Framework & Exact Potential Certificate (`[P]`)

Let $\mathcal{W}_{k, s} := \{\sum_{j=1}^s a_j^k : a_j \in \mathbb{Z}_{\ge 0}\}$, and for any modulus $M = 2^e M_{\text{odd}}$ ($M_{\text{odd}}$ odd, possibly divisible by $3$), let $R \subseteq \{1, 3, \dots, M - 1\}$ be the set of odd residues of $\mathcal{W}_{k, s} \bmod M$. Define the finite-state over-approximation digraph $G_M(R)$ for $T(x) = (3x + 1)/2^a$ ($a \ge 1$ unbounded) as follows:
- If $u \in R$ satisfies $a := v_2(3u + 1) < e$, then $3u + 1 \bmod M$ determines $T(x) \equiv (3u+1)/2^a \pmod{2^{e-a}}$ and $T(x) \equiv (3u+1) \cdot 2^{-a} \pmod{M_{\text{odd}}}$; add directed edges $(u \to v, w = a)$ to every $v \in R$ compatible with both congruences.
- If $2^e \mid (3u + 1)$ (so $a \ge e$), write $a = e + r + j L$ with $L = \operatorname{ord}_{M_{\text{odd}}}(2)$, $r \in \{0, \dots, L-1\}$, $j \ge 0$; add edges $(u \to v, w = e + r)$ to every $v \in R$ with $v \equiv (3u+1)\cdot 2^{-(e+r)} \pmod{M_{\text{odd}}}$ (keeping minimum weight per pair $(u, v)$).

**Lemma 259.1a (Bellman–Ford Contraction & Unconditional Kill Criterion, `[P]`).** *Suppose there exist positive integers $P, Q$ with $2^P > 3^Q$ (i.e., $\mu := P/Q > \log_2 3$) and an integer potential $\Phi : R \to \mathbb{Z}$ such that $Q w + \Phi(v) - \Phi(u) \ge P$ on every directed edge $(u \to v, w)$ of $G_M(R)$. Set $X_{\max}(\mu) := \lfloor 1 / (2^{P/Q} - 3) \rfloor$. Then:*
1. *Every cycle $(x_0, \dots, x_{m-1}) \subset \mathcal{W}_{k, s}$ satisfies $2^{P/Q} \le 2^{S/m} = \bigl(\prod_{t=0}^{m-1} (3 + 1/x_t)\bigr)^{1/m} \le 3 + 1/x_{\min}$, forcing $x_{\min} \le X_{\max}(\mu)$.*
2. *Every infinite forward orbit $(x_t)_{t \ge 0} \subset \mathcal{W}_{k, s}$ cannot remain above $X_{\max}(\mu)$ forever (since $x_{t_0+m} \le x_{t_0} 2^{\Delta\Phi/Q} \bigl((3 + 1/(X_{\max}+1))/2^{P/Q}\bigr)^m \to 0$), so every infinite forward orbit enters $[1, X_{\max}(\mu)]$.*
3. *Hence, if every odd integer $3 \le x \le X_{\max}(\mu)$ reaches $1$ under $T$, **ALL nontrivial $3x+1$ cycles and ALL divergent orbits inside $\mathcal{W}_{k, s}$ are unconditionally eliminated** (with zero Baker/Rhin/Barina).*

Because $1 = 1^k + 0^k + \dots \in \mathcal{W}_{k, s}$ always carries the legitimate self-loop $1 \xrightarrow{a=2} 1$ (realized by arbitrarily large $x = 1 + 4M j$), $\mu^*(G_M(R)) \le 2$ always holds. Whenever $\mu^* = 2$, $X_{\max}(2) = \lfloor 1/(4-3) \rfloor = 1$, requiring **zero** finite verification beyond $x_{\min} > 1$.

### 1.2 Exact Euler–Carmichael Power-Residue Collapse & Sharp Even-$k$ Thresholds (`[P][C]`)

For every even $k \ge 4$: even $a$ satisfies $2^k \mid a^k$ with $k \ge v_2(k) + 2$, while odd $a$ satisfies $a^k \equiv 1 \pmod{2^{v_2(k)+2}}$ by the structure of $(\mathbb{Z}/2^e\mathbb{Z})^\times$, yielding $a^k \in \{0, 1\} \pmod{2^{v_2(k)+2}}$ identically. Likewise, for every odd prime $p$ with $(p-1) \mid k$, $a^k \in \{0, 1\} \pmod{p^{v_p(k)+1}}$; and for $p \mid k$ with $(p-1)/2 \mid k$ (such as $k = 10, p = 5$), $a^{10} \in \{0, 1, -1\} \pmod{25}$.

**Theorem 259.1 (Exact Even-$k$ Waring-Collatz Phase Transitions & Profinite Barriers, `[P][C]`, `p1_waring_automata.py`).** *For each even exponent $k \in \{4, 6, 8, 10, 12\}$ (plus credited $k = 2$ from `C242` and bonus $k = 16$), the exact modular kill threshold $s_*^{\text{mod}}(k)$ — certified by an independently verified integer Bellman–Ford potential $\Phi$ on $G_M(R)$ — and the exact profinite $\widehat{\mathbb{Z}}$ rational-cycle barrier at $s = s_*^{\text{mod}}(k) + 1$ are:*

| $k$ | $s_*^{\text{mod}}(k)$ | Certifying $M$ | $|R| / (M/2)$ (Odd Density) | Certified $\mu^*$ | Edges / $\operatorname{span}(\Phi)$ | $X_{\max}$ | Exact $\widehat{\mathbb{Z}}$ Rational-Cycle Barrier at $s_* + 1$ (Mean $< \log_2 3$) |
|---:|---:|---|---:|---:|---:|---:|---|
| `2` *(C242)* | **`2`** | `4` | `1/2` (`50.00%`) | `2` | `1` / `0` | `1` | `s = 3`: `{-5, -7}` (`3/2`, $D = 1$) |
| **`4`** | **`10`** | **`16`** | **`5/8` (`62.50%`)** | **`2`** | `12` / `2` | `1` | `s = 11`: **`{-19/11, -23/11, -29/11}`** (`4/3`, $D = 11$) |
| **`6`** | **`5`** | **`392 = 8\cdot 49`** *(sharper `5096`)* | **`108/196` (`55.10%`)** *(`46.62%`)* | **`13/8`** *(`26/15`)* | `1665` / `13` *(`53901` / `44`)* | `11` *(`3`)* | `s = 6`: **`9`-cycle `{-41071/3299, ...}`** (`14/9`, $D = 3299$, word `(1,2,1,2,1,2,1,2,2)`) |
| **`8`** | **`10`** | **`32`** | `5/16` (`31.25%`) | **`2`** | `9` / `1` | `1` | `s = 11`: **`{-103/17, -73/17, -101/17, -143/17}`** (`3/2`, $D = 17$) |
| **`10`** | **`6`** | **`200 = 8\cdot 25`** | `39/100` (`39.00%`) | **`2`** | `377` / `2` | `1` | `s = 7`: **`{-5, -7}`** (`3/2`, $D = 1$, true $\mathbb{Z}$-cycle) |
| **`12`** | **`10`** | **`16`** | **`5/8` (`62.50%`)** | **`2`** | `12` / `2` | `1` | `s = 11`: **`{-19/11, -23/11, -29/11}`** (`4/3`, $D = 11$) |
| **`16`** *(bonus)* | **`38`** | **`64`** | **`19/32` (`59.38%`)** | **`8/5`** | `71` / `12` | `31` | `s = 39`: **`{-19/11, -23/11, -29/11}`** (`4/3`, $D = 11$, $\equiv \{39,27,9\} \bmod 64$) |

*Proof highlights (`[P]`):*
- **One-line `62.50%`-density proof for $k = 4, 12$ ($s \le 10$):** For $s \le 10$, any odd element of $\mathcal{W}_{4, s}$ (or $\mathcal{W}_{12, s}$) has an odd number ($\le 9$) of odd summands, forcing $x \in R = \{1, 3, 5, 7, 9\} \pmod{16}$ (odd $2$-adic density $5/8 = 62.50\%$). Assigning $\Phi(1) = \Phi(7) = \Phi(9) = 0$, $\Phi(3) = 1$, $\Phi(5) = 2$, every edge in $G_{16}(R)$ satisfies $w + \Phi(v) - \Phi(u) \ge 2$ (`7 -1-> 3`: $1+1-0=2$; `3 -1-> 5`: $1+2-1=2$; `5 -(>=4)-> {1,3,5,7,9}`: $\ge 4+0-2=2$; `1 -2-> {1,5,9}`: $\ge 2$; `9 -2-> {3,7}`: $\ge 2$). Hence $\mu^* = 2$ and $X_{\max} = 1$. (For $k = 8$ mod $32$, $7 \pmod{32}$ is a dead end since $11, 27 \notin R$, reducing the certificate to $\Phi(5) = 1$ and $\Phi = 0$ elsewhere, span `1`!)
- **Non-trivial odd-prime synergy at $k = 6$ ($s = 5$):** Mod $8$ alone stops at $s = 2$; mod $8 \cdot 9 = 72$ reaches $s = 3$; mod $8 \cdot 13 = 104$ reaches $s = 4$ (where the $7$-cycle `{-4151/139, ...}` breaks $s = 5$); and **mod $8 \cdot 49 = 392$** kills $s = 5$ ($\mu^* = 13/8$, $X_{\max} = 11$) because $a^6 \equiv 0 \pmod{49}$ or $\equiv 1 \pmod 7$, forcing every element of $\mathcal{W}_{6, 5}$ divisible by $7$ to be divisible by $49$ (blocking $7 \parallel (-4151)$ and $7 \parallel (-7)$!). Combining with mod $13$ (`M = 5096`) sharpens this to $\mu^* \ge 26/15$, $X_{\max} = 3$.
- **Exactness of the upper wall at $s_*^{\text{mod}}(k) + 1$ across ALL moduli $M \ge 1$:** By the Cauchy–Davenport theorem, for any odd prime $p \nmid k$ with $d = \gcd(k, p-1) \le s - 1$, $|\{a^k \bmod p\}| = 1 + (p-1)/d$ implies $s$ copies cover all of $\mathbb{F}_p$ (and $s - 1$ copies cover $-1$, ensuring a unit summand for $0 \bmod p$), so by Hensel's lemma $\mathcal{W}_{k, s}(\mathbb{Z}_p) = \mathbb{Z}_p$. At each prime $p \mid D$ of the barrier cycle $C$, $\mathcal{W}_{k, s}(\mathbb{Z}_p) = \mathbb{Z}_p$ (`p = 11`: $d = 2 < 11$; `p = 3299`: $d = 2 < 6$; `p = 17`: $d = 8 < 11$). At $p = 2$ (using $(\mathbb{Z}_2^\times)^k = 1 + 2^{v_2(k)+2}\mathbb{Z}_2$) and at every remaining prime $p$ with $p \mid k$ or $\gcd(k, p-1) \ge s$ (`q = 9, 49` for $k=6$; `q = 25, 11, 121` for $k=10$; `q = 13, 169` for $k=12$), every node of $C$ lies in $\mathcal{W}_{k, s}(\mathbb{Z}_p)$ (explicitly verified in `p1_waring_automata.py`). Hence for **every** modulus $M = M_1 M_2$ ($\gcd(M_1, D) = 1$, $\operatorname{rad}(M_2) \mid D$), the projection of $C \bmod M_1$ lifts to a periodic cycle in $G_M(\mathcal{W}_{k, s})$ of exact mean $S/m < \log_2 3$.

### 1.3 Odd Exponents $k \in \{3, 5, 7, 9\}$: Universal $-1$ Wall, Bennett Global Kill, & $10^8$ Cube-Sum Census (`[P][C]`)

**Theorem 259.2 (Odd-Exponent Dichotomy & Global Pure-Power Kill, `[P][C]`).**
1. *Modular Blindness (`[P]`):* For every odd $k \ge 1$, every $s \ge 1$, and every modulus $M \ge 2$, $-1 \equiv (M-1)^k + 0^k + \dots \in \mathcal{W}_{k, s} \bmod M$ carries the weight-$1$ self-loop $-1 \xrightarrow{1} -1$ in $G_M$, locking $\mu^*(G_M(\mathcal{W}_{k, s})) = 1 < \log_2 3$ identically ($s_*^{\text{mod}}(k) = 0$).
2. *Unconditional Global Kill of Pure $k$-th Powers $\mathcal{W}_{k, 1}$ for ALL $k \ge 2$ (`[P]`):* For even $k \ge 2$, odd $a^k \equiv 1 \pmod 4 \implies a_t \ge 2 \implies T(x) \le (3x+1)/4 < x$ for all $x > 1$. For **odd $k \ge 3$**, by Bennett's theorem (*J. Reine Angew. Math.* 535, 2001, Theorem 1.1), $|A X^k - B Y^k| = 1$ has at most one positive integer solution $(X, Y)$:
   - For $a_t = 2$, $4 b^k - 3 a^k = 1$ already has $(a, b) = (1, 1)$, so **no** transition $a^k \xrightarrow{a_t = 2} b^k$ exists for $a > 1$.
   - For $a_t = 1$, $2 b^k - 3 a^k = 1$ has **at most one** positive integer solution $(a_*, b_*)$ (computational check: `0` solutions for $1 \le a \le 50{,}000$, $k \in \{3, 5, 7, 9\}$).
   - Thus any pure $\mathcal{W}_{k, 1}$ orbit ($x_t > 1$) uses $a_t = 1$ at most once and $a_t \ge 3$ on every other step: no divergent orbit can survive (strictly shrinking by $\le 3/8$ after at most one step), and any cycle of length $m \ge 2$ satisfies $S \ge 1 + 3(m-1) = 3m - 2 \ge 2m \implies 2^{S/m} \ge 4 \implies x_{\min} \le 1$, contradiction!

**Exact $10^8$ Cube-Sum Census (`[C]`, `p1b_cubes_census.c`, `p5_analytic_checks.py`):**

| Set $E$ | Domain Checked | Odd $|E|$ | 1-Step Transitions ($y > 1$) | Longest Chain (Nodes) & Witness Decomposition |
|---|---|---:|---:|---|
| $\mathcal{W}_{3, 1} = \{a^3\}$ | $a \le 10^6$ ($x \le 10^{18}$) | `500,000` | **`0`** | `1` (globally killed by Theorem 259.2) |
| $\mathcal{W}_{3, 2} = \{a^3 + b^3\}$ | $x \le 10^8$ | `47,496` | `78` | **`3`**: `894179` ($52^3+91^3$) $\to$ `1341269` ($77^3+96^3$) $\to$ `7859` ($10^3+19^3$) |
| $\mathcal{W}_{3, 2}^{\pm} = \{a^3 \pm b^3\}$ | $x \le 10^8$ | `137,714` | `593` | **`3`**: `2457` ($9^3+12^3$) $\to$ `1843` ($8^3+11^3$) $\to$ `2765` ($16^3-11^3$) |
| $\mathcal{W}_{3, 3} = \{a^3 + b^3 + c^3\}$ | $x \le 10^8$ | `5,136,427` | `545,802` | **`8`**: `33422339 -> 50133509 -> 9400033 -> 7050025 -> 5287519 -> 7931279 -> 11896919 -> 17845379` |
| $\{1, 3, 5, 7, 9\} \bmod 16 \supseteq \mathcal{W}_{4, 10}$ | $x \le 10^7$ | `3,124,999` | `1,796,870` | `25` (`9830401 = 15\cdot 2^{19} + 1`, monotone $3/4$-descent chain; `0` cycles) |

### 1.4 Gate-0 Control Calibration (`3x-1`, `3x+5`, `5x+1`) (`[P][C]`)

Testing the exact same moduli $M$ across the mandatory control maps (`p1_waring_automata.py`):
- **`3x - 1`:** $s_*^{\text{mod}}(k) = 0$ for **all** $k \in \{4, 6, 8, 10, 12\}$ because $x = 1 \in \mathcal{W}_{k, 1}$ is a fixed point with $a = 1$ ($T_{3,-1}(1) = 1$, mean $1 < \log_2 3$). Moreover, the nontrivial cycle **`{5, 7}` lies inside $\mathcal{W}_{4, 7} \subset \mathcal{W}_{4, 10}$** (and $\mathcal{W}_{8, 7} \subset \mathcal{W}_{8, 10}$, $\mathcal{W}_{12, 7} \subset \mathcal{W}_{12, 10}$)!
- **`3x + 5`:** $s_*(4) = 10$ ($\mu^* = 7/4$), $s_*(6) = 2$ ($\mu^* = 3$), $s_*(8) = 12$ ($\mu^* = 2$), $s_*(10) = 4$ ($\mu^* = 3$), $s_*(12) = 10$ ($\mu^* = 7/4$).
- **`5x + 1`:** $s_*(4) = 4$ ($\mu^* = 5/2 > \log_2 5 = 2.3219$), $s_*(6) = 3$, $s_*(8) = 8$ ($\mu^* = 7/3$), $s_*(10) = 6$, $s_*(12) = 4$. Crucially, the nontrivial cycle **`{1, 3}` lies inside $\mathcal{W}_{4, 3} \subset \mathcal{W}_{4, 4}$** with mean valuation $(1+4)/2 = 5/2 = \mu^*$: this **attains the exact Lemma 259.1a boundary** $X_{\max} = \lfloor 1/(2^{5/2} - 5) \rfloor = 1$ (`x_min = 1` is nontrivial for `5x+1` because $1$ is not a fixed point, whereas $1$ is a fixed point for `3x+1`!).

---

## Pillar 2 — Goldbach & Lemoine Partition Dynamics

### 2.1 Exact Singular-Series Bridge & $2^{a_t - 1}$ Scaling Law (`[P][C]`)

Let $r_G(2n) := \#\{(p, q) \text{ prime} : p + q = 2n\}$ (ordered pairs), $r_L(x) := \#\{(p, q) \text{ prime} : p + 2q = x\}$ (odd $x$), $C_2 := \prod_{p \ge 3} (1 - (p-1)^{-2}) = 0.6601618158\dots$, and
$$\mathfrak{S}_2(2n) := 2 C_2 \prod_{\substack{p \mid n \\ p \ge 3}} \frac{p - 1}{p - 2}, \qquad \mathrm{Li}_2(N) := \int_2^{N-2} \frac{dt}{\log t \, \log(N - t)}, \qquad \mathrm{Li}_L(x) := \int_2^{(x-2)/2} \frac{dq}{\log q \, \log(x - 2q)}.$$

**Theorem 259.3a (Exact Goldbach–Lemoine–Collatz Bridge, `[P]`).** *For every odd $x_t \ge 1$ under $3x_t + 1 = 2^{a_t} x_{t+1}$:*
1. *$3x_t + 1 \equiv 4 \pmod 6$ identically, so $3 \nmid x_{t+1}$ and the odd prime divisors of $3x_t + 1$ coincide identically with those of $x_{t+1}$, proving*
   $$\mathfrak{S}_2(3x_t + 1) \equiv \mathfrak{S}_2(2 x_{t+1}) \equiv \mathfrak{S}_L(x_{t+1})$$
   *where $\mathfrak{S}_L(x)$ is the Hardy–Littlewood singular series of Lemoine's problem ($r_L(x) \sim \mathfrak{S}_2(2x) \, \mathrm{Li}_L(x)$). Absence of the $p = 3$ factor $\frac{3-1}{3-2} = 2$ lowers the stationary mean singular series by `25%` relative to random odd integers (and `50%` relative to multiples of $6$):*
   $$\mathbb{E}\bigl[\mathfrak{S}_2(2x_t)\bigr]\Big|_{3x \pm 1} = \frac{3}{2} = 1.500000, \qquad \mathbb{E}\bigl[\mathfrak{S}_2(2x_t)\bigr]\Big|_{5x + 1} = \frac{15}{8} = 1.875000.$$
2. *Under Hardy–Littlewood Conjecture A (`[H]`), $r_G(3x_t + 1) / r_G(2 x_{t+1}) \sim \mathrm{Li}_2(3x_t + 1) / \mathrm{Li}_2(2 x_{t+1}) \sim 2^{a_t - 1} \bigl(\frac{\log(2x_{t+1})}{\log(3x_t+1)}\bigr)^2$, with **exact equality $r_G(3x_t+1) \equiv r_G(2x_{t+1})$ whenever $a_t = 1$** (`[P]`).*

Exact C11 verification across all `33,331` odd $x_t \in [5, 66{,}666]$ (`2n \le 200,000`, `p2_goldbach_lemoine.c`) finds **`0` mismatches** of $\mathfrak{S}_2(3x_t+1) = \mathfrak{S}_2(2x_{t+1})$ and confirms the $\mathrm{Li}_2$-corrected $2^{a_t - 1}$ scaling law (`x_{t+1} \ge 100`):

| $a_t$ | Count | Mean $r_G(3x_t+1)/r_G(2x_{t+1})$ | Mean $\mathrm{Li}_2(3x_t+1)/\mathrm{Li}_2(2x_{t+1})$ | Mean HL-Normalized Ratio | Asymptotic $2^{a_t - 1}$ |
|---:|---:|---:|---:|---:|---:|
| `1` | `16,650` | **`1.000000`** | `1.000000` | `1.000000` | `1` |
| `2` | `8,317` | `1.774941` | `1.728899` | `1.027001` | `2` |
| `3` | `4,150` | `2.972116` | `2.956460` | `1.005481` | `4` |
| `4` | `2,067` | `5.258101` | `4.994301` | `1.054707` | `8` |
| `5` | `1,025` | `8.448890` | `8.322679` | `1.015798` | `16` |
| `6` | `504` | `15.053118` | `13.675863` | `1.104831` | `32` |
| `>= 7` | `423` | `35.515236` | `32.210221` | `1.082638` | `64` |

### 2.2 Exact Closed-Form Coprimality Euler Products (Lag-1 & Lag-2) (`[P][C]`)

**Theorem 259.3b (Exact Goldbach/Lemoine Lag-1 & Lag-2 Correlation Laws, `[P]`).** *On stationary orbits of $m x \pm 1$ ($m \in \{3, 5\}$, $m \nmid x_t$), write $g_p(x) := 1 + \mathbf{1}_{p \mid x} / (p - 2)$. By CRT independence across odd primes $p \neq m$ and exact coprimality $\gcd(x_0, x_1) = 1$,*
$$\frac{\mathbb{E}[g_p(x_0) g_p(x_1)]}{\mathbb{E}[g_p]^2} = 1 - \frac{1}{(p - 1)^4}, \qquad \frac{\mathbb{E}[g_p^2]}{\mathbb{E}[g_p]^2} = 1 + \frac{1}{(p - 1)^3}, \qquad \frac{\mathbb{E}[g_p(x_0) g_p(x_2)]}{\mathbb{E}[g_p]^2} = 1 + \frac{p \, q_p(m) - 1}{(p - 1)^4},$$
*where $q_p(m) := P_{a_0 \sim \mathrm{Geom}(1/2)}\bigl(2^{a_0} \equiv -m \pmod p\bigr) = 2^{\ell_p - r_p}/(2^{\ell_p} - 1)$ if $-m \equiv 2^{r_p} \pmod p$ ($1 \le r_p \le \ell_p = \operatorname{ord}_p(2)$) and $0$ otherwise. Therefore:*
$$r_1\bigl(\mathfrak{S}_2(2x_t)\bigr) = \frac{\prod_{p \ge 3,\, p \neq m} \bigl(1 - (p-1)^{-4}\bigr) - 1}{\prod_{p \ge 3,\, p \neq m} \bigl(1 + (p-1)^{-3}\bigr) - 1}, \qquad r_2\bigl(\mathfrak{S}_2(2x_t)\bigr) = \frac{\prod_{p \ge 3,\, p \neq m} \bigl(1 + \frac{p q_p(m) - 1}{(p-1)^4}\bigr) - 1}{\prod_{p \ge 3,\, p \neq m} \bigl(1 + (p-1)^{-3}\bigr) - 1}.$$
*In particular:*
- *On `3x ± 1`, $p = 5$ has $q_5(3) = 8/15 > 1/5$ ($5 q_5 - 1 = +5/3$) and $p = 7$ has $q_7(3) = 2/7 > 1/7$, causing lag-2 to **rebound sharply positive** (`+0.3203`).*
- *On `5x + 1`, unlocking $p = 3$ doubles the lag-1 anti-correlation magnitude (`-0.4774`), while at lag-2 $q_3(5) = P(2^{a_0} \equiv 1 \bmod 3) = P(2 \mid a_0) = 1/3 = 1/p$ produces **exact algebraic zero-cancellation at $p = 3$** ($3 q_3(5) - 1 = 0$), collapsing $r_2$ to `+0.0167`!*

Zero-truncation exact C11 measurements (`p2_goldbach_lemoine.c`) vs exact Euler-product values (`p5_analytic_checks.py`):

| Map (Stationary, Zero Truncation) | $n$ | Mean $\mathfrak{S}_2$ (Obs / Th) | $r_1(\mathfrak{S}_2)$ (Obs / Th) | $r_2(\mathfrak{S}_2)$ (Obs / Th) | $r_1(r_G/\mathrm{Li}_2)$ | $r_2(r_G/\mathrm{Li}_2)$ | $r_1(r_L/\mathrm{Li}_L)$ | $r_2(r_L/\mathrm{Li}_L)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`3x+1`** ($x_0 \in [1001, 40001]$) | `13,001` | `1.50005` / `1.50000` | **`-0.21439` / `-0.21441`** | **`+0.31926` / `+0.32028`** | `-0.19109` | `+0.30102` | `-0.19242` | `+0.29069` |
| **`3x-1`** ($x_0 \in [1001, 40001]$) | `13,001` | `1.50005` / `1.50000` | **`-0.21428` / `-0.21441`** | **`+0.31988` / `+0.32028`** | `-0.17977` | `+0.29543` | `-0.15997` | `+0.29361` |
| **`5x+1`** ($x_0 \in [1001, 15001]$) | `5,601` | `1.87489` / `1.87500` | **`-0.47721` / `-0.47743`** | **`+0.01555` / `+0.01669`** | `-0.49660` | `+0.03316` | `-0.48320` | `+0.02501` |

### 2.3 Forensic Kill of HL-Residual Correlation, Chebyshev Mod-4 Bias, & Extremal Chains (`[C][R]`)

On the wide range $x_0 \in [1001, 40001]$, the raw Hardy–Littlewood residual $R_G(x) := r_G(2x) / (\mathfrak{S}_2(2x)\mathrm{Li}_2(2x))$ and $R_L(x) := r_L(x)/(\mathfrak{S}_2(2x)\mathrm{Li}_L(x))$ exhibit apparent positive lag-1 correlations (`+0.0536`, $z = +6.11$ on `3x+1`; `+0.0880`, $z = +10.04$ on `3x-1`; `+0.1439`, $z = +16.41$ on `3x-1` Lemoine). Forensic stratification on the dyadic band $x_0 \in [20001, 40001]$ by $a_t \in \{1, 2, 3\}$ (`p2_goldbach_lemoine.c`, §2D) **kills this signal completely** as a finite-height $O(1/\log x)$ scale-confounding artifact:
- **`3x+1` stratified Stouffer combined $Z$ ($a_t = 1..3$):** $R_G$: **`Z = +1.15`** (`a=1: +0.0170`, `a=2: +0.0327`, `a=3: -0.0111`); $R_L$: **`Z = +1.45`** (`+0.0371`, `+0.0025`, `+0.0096`).
- **`3x-1` stratified Stouffer combined $Z$ ($a_t = 1..3$):** $R_G$: **`Z = +0.02`** (`+0.0054`, `-0.0048`, `-0.0026`); $R_L$: **`Z = -1.35`** (`-0.0002`, `-0.0296`, `-0.0385`).
- **Genuine Chebyshev Mod-4 Bias on Lemoine (`[C]`):** On $x \in [20001, 40001]$ ($3 \nmid x$), Goldbach shows zero mod-4 split (`x ≡ 1 mod 4`: `0.98920` vs `x ≡ 3 mod 4`: `0.98912`), whereas Lemoine shows a **`+1.15%` excess on $x \equiv 1 \pmod 4$** (`0.98712` vs `0.97591`), because every odd-$q$ pair $x = p + 2q$ forces $p \equiv 3 \pmod 4$ when $x \equiv 1 \pmod 4$ (favoring $\pi(x; 4, 3) > \pi(x; 4, 1)$).
- **Extremal `3x+1` Chains ($x \in [101, 99999]$):** Extreme normalized Goldbach ($3 \nmid x$): min `0.7591` at $x = 199$ ($r_G(398) = 13$), max `2.7012` at $x = 95{,}095 = 5 \cdot 7 \cdot 11 \cdot 13 \cdot 19$ ($r_G = 4190$). Longest low-Goldbach chain ($r_G/\mathrm{Li}_2 < 1.35$): **`9` nodes** (start `70717`); longest high-Goldbach chain ($> 1.80$): **`3` nodes** (start `34701`, suppressed by lag-1 coprimality anti-correlation!); longest low-Lemoine chain ($r_L/\mathrm{Li}_L < 1.35$): **`14` nodes** (start `43607`).

---

## Pillar 3 — Jacobi $r_2, r_3, r_4, r_8$ Identities & Exact Coprime Moment Laws

### 3.1 Exact Transfer Identities & Geometric-Mean Law (`[P][C]`)

**Theorem 259.5a (Exact Jacobi Collatz Transfer Identities, `[P]`).** *For every odd $x_t \ge 1$ with $3x_t + 1 = 2^{a_t} x_{t+1}$ ($a_t \ge 1$):*
1. ***Two-square $a_t$-invariance:*** $r_2(3x_t + 1) \equiv r_2(x_{t+1})$ (since $r_2(2^a m) = r_2(m)$).
2. ***Four-square $a_t$-invariance:*** $r_4(x_t) = 8 \sigma(x_t)$ and $r_4(3x_t + 1) = 8(1 + 2)\sigma(x_{t+1}) = 24 \sigma(x_{t+1}) \equiv 3 r_4(x_{t+1})$ (**100% independent of $a_t$!**). Consequently, on stationary $m x \pm 1$ orbits ($\mathbb{E}[a_t] = 2$), the step ratio $r_4(m x_t \pm 1) / r_4(x_t) = 3 \sigma(x_{t+1})/\sigma(x_t)$ has **exact geometric mean**
   $$\exp\left(\mathbb{E}\left[\log \frac{r_4(m x_t \pm 1)}{r_4(x_t)}\right]\right) = \frac{3 m}{4} = \begin{cases} 9/4 = 2.2500 & (m = 3), \\ 15/4 = 3.7500 & (m = 5). \end{cases}$$
3. ***Eight-square exponential $a_t$-sensitivity:*** By Jacobi's $r_8(n) = 16 \sum_{d \mid n} (-1)^{n+d} d^3$, for odd $x_t$ we have $r_8(x_t) = 16 \sigma_3(x_t)$ and
   $$r_8(3x_t + 1) = 16\left(\sum_{j=1}^{a_t} 8^j - 1\right)\sigma_3(x_{t+1}) = \frac{2^{3a_t + 3} - 15}{7}\, r_8(x_{t+1})$$
   (ratio sequence $7, 71, 583, 4679, 37447, \dots$ for $a_t = 1, 2, 3, 4, 5, \dots$, uniquely inverting $a_t$).

Verified in `p3_jacobi_squares.c`: `240/240` brute-force checks on $1 \le n \le 60$ and **`0/50,000` transfer mismatches** across all odd $x < 100{,}000$; observed geometric mean of $r_4(mx\pm 1)/r_4(x)$ is **`2.2501`** (`3x+1`), **`2.2499`** (`3x-1`), and **`3.7502`** (`5x+1`), with $P(r_4(3x+1) > r_4(x)) = 84.63\%$ (`90.02%` on `5x+1`).

### 3.2 Unified Coprime $\sigma_k$-Moment Theorem & Eight-Square `700/697` Law (`[P][C]`)

**Theorem 259.5b (Unified Coprime Divisor-Sum Moment Law, `[P]`).** *For every integer $k \ge 1$ and stationary $m x \pm 1$ orbits ($m \in \{3, 5\}$, $m \nmid x_t$), writing $h_k(x) := \sigma_k(x)/x^k$:*
$$\mathbb{E}\bigl[h_k(x_t)\bigr] = (1 - 2^{-(k+1)})(1 - m^{-(k+1)}) \zeta(k + 1), \qquad \mathbb{E}\bigl[h_k(x_0) h_k(x_1)\bigr] = \frac{\zeta(k + 1)^2}{\zeta(2k + 2)} \cdot \frac{2^{k+1} - 1}{2^{k+1} + 1} \cdot \frac{m^{k+1} - 1}{m^{k+1} + 1}.$$
- *At $k = 1$ (four squares, $h_1(x) = r_4(x)/(8x)$):* recovers `C241`'s **`6/5`** on `3x±1` and yields **`18/13`** on `5x+1`.
- *At $k = 3$ (eight squares, $h_3(x) = r_8(x)/(16x^3)$):* since $\zeta(4)^2/\zeta(8) = 7/6$, yields the **new exact rational constants**
  $$\mathbb{E}\!\left[\frac{r_8(x_0)}{16 x_0^3} \cdot \frac{r_8(x_1)}{16 x_1^3}\right]\Big|_{3x \pm 1} = \frac{7}{6}\cdot\frac{15}{17}\cdot\frac{40}{41} = \mathbf{\frac{700}{697}}, \qquad \mathbb{E}\!\left[\frac{r_8(x_0)}{16 x_0^3} \cdot \frac{r_8(x_1)}{16 x_1^3}\right]\Big|_{5x + 1} = \frac{7}{6}\cdot\frac{15}{17}\cdot\frac{312}{313} = \mathbf{\frac{5460}{5321}}.$$

Exact zero-truncation C11 results (`p3_jacobi_squares.c`, $x_0 < 100{,}000$) vs closed-form Euler products (`p5_analytic_checks.py`):

| Observable | Map | $n$ | Mean (Obs / Th) | Cross-Moment $\mathbb{E}[h_0 h_1]$ (Obs / Exact Rational) | $r_1$ (Obs / Th) | $r_2$ (Obs / Th) |
|---|---|---:|---:|---:|---:|---:|
| $r_4(x)/(8x)$ | `3x+1` | `33,332` | `1.096628` / `1.096623` ($\pi^2/9$) | `1.200008` / **`6/5`** (`1.200000`, `C241`) | **`-0.20110` / `-0.20117`** | **`+0.28569` / `+0.28564`** |
| $r_4(x)/(8x)$ | `3x-1` | `33,332` | `1.096628` / `1.096623` | `1.200013` / **`6/5`** (`1.200000`) | **`-0.20121` / `-0.20117`** | **`+0.28539` / `+0.28564`** |
| $r_4(x)/(8x)$ | `5x+1` | `39,998` | `1.184360` / `1.184353` ($3\pi^2/25$) | `1.384631` / **`18/13`** (`1.384615`) | **`-0.43041` / `-0.43041`** | **`+0.04524` / `+0.04379`** |
| $r_8(x)/(16x^3)$ | `3x+1` | `33,332` | `1.00215131` / `1.00215119` ($5\pi^4/486$) | **`1.00430428` / `700/697` (`1.00430416`)** | **`-0.24148` / `-0.24146`** | **`+0.39135` / `+0.39114`** |
| $r_8(x)/(16x^3)$ | `3x-1` | `33,332` | `1.00215131` / `1.00215119` | **`1.00430450` / `700/697` (`1.00430416`)** | **`-0.24143` / `-0.24146`** | **`+0.39122` / `+0.39114`** |
| $r_8(x)/(16x^3)$ | `5x+1` | `39,998` | `1.01305489` / `1.01305471` ($13\pi^4/1250$) | **`1.02612358` / `5460/5321` (`1.02612291`)** | **`-0.49857` / `-0.49855`** | **`+0.00188` / `+0.00003`** |

Notice the dramatic `5x+1` eight-square signature: $p = 3$ accounts for `99.7%` of the variance of $\sigma_3(x)/x^3$, locking $r_1$ to `-0.49857` ($\approx -1/2$) while exact lag-2 cancellation $3 q_3(5) - 1 = 0$ collapses $r_2$ to `+0.00188` ($z = +0.38$, theory `+0.00003`)!

### 3.3 Jacobi $r_2$ & Gauss $r_3(x_t)/\sqrt{x_t}$ Unification of `C242` and `C255` (`[P][C]`)

For odd $x$, Gauss's theorem gives $r_3(x) = 0$ if $x \equiv 7 \pmod 8$, $r_3(x) = 12 H(4x)$ if $x \equiv 1, 5 \pmod 8$, and $r_3(x) = 24 H(x)$ if $x \equiv 3 \pmod 8$. By Dirichlet's class-number formula, for every odd squarefree $x \not\equiv 7 \pmod 8$, $r_3(x)/\sqrt{x} = \frac{24}{\pi} L(1, \chi_{D_-(x)})$ with a **single unified constant** $24/\pi$ across $x \equiv 1, 3, 5 \pmod 8$! Zero-truncation computation (`p3_jacobi_squares.c`, exact $r_3$ up to $10^5$):

| Map | $n(r_3)$ | Mean $r_3(x)/\sqrt{x}$ (Th: $2\pi = 6.2832$) | $r_1(r_3/\sqrt{x})$ | $r_2(r_3/\sqrt{x})$ | $r_1(r_3/\sqrt{x} \mid \text{both} > 0)$ | $r_1(\mathbf{1}_{r_2 > 0})$ |
|---|---:|---:|---:|---:|---:|---:|
| **`3x+1`** | `13,333` | `6.28400` | **`+0.08084` (`+9.33\sigma`)** | `-0.06500` (`-7.51\sigma`) | **`-0.21613` (`-19.73\sigma`)** | `+0.00058` (`+0.11\sigma`) |
| **`3x-1`** | `13,333` | `6.28400` | **`-0.28733` (`-33.18\sigma`)** | **`-0.00440` (`-0.51\sigma`)** | `-0.12441` (`-10.77\sigma`) | `-0.02827` (`-5.16\sigma`) |
| **`5x+1`** | `5,999` | `6.28327` | **`-0.21022` (`-16.28\sigma`)** | `+0.01252` (`+0.97\sigma`) | `-0.18629` (`-10.82\sigma`) | `-0.04471` (`-8.94\sigma`) |

This cleanly bridges `C242` and `C255`: on `3x+1`, mod-8 zero-persistence ($7 \to 7$ with probability $1/2$) outweighs the negative correlation on $r_3 > 0$ (`-0.2161`), pushing unconditioned $r_1$ positive (`+0.0808`), whereas on `3x-1` zero-persistence disappears ($7 \to 7$ drops to $1/4$), flipping $r_1$ to `-0.2873` and annihilating $r_2$ (`-0.0044`, reproducing `C255`'s $r_2(E_{2,3}) = 0$ on `(3x-1, D_-)`).

---

## Pillar 4 — Complete `404`-Cycle Audit Across Waring Power-Sums & Additive Invariants (`[C]`)

Enumerating all primitive nontrivial ($K \ge 2$) positive cycles of $3x \pm d$ ($1 \le |d| \le 299$, $\gcd(d, 6) = 1$, $x_{\min} < 200{,}000$) yields exact **`404` cycles** (`5,943` odd nodes, max node `2,277,097`) plus the **`3` primitive `5x+1` cycles** (`p4_404_cycles_audit.c`). Computing **exact integer representability** $g_k(x) := \min\{s : x \in \mathcal{W}_{k, s}\}$ up to `2,277,097`:

### 4.1 Exact Waring Confinement Counts Across `404` $3x \pm d$ Cycles & `3` $5x+1$ Cycles

| Set | `3x+1` Kill Status | `404` $3x \pm d$ Cycles | With $d \equiv 1 \bmod M$ | With $d \equiv 1 \bmod M, x_{\min} > |d|$ | `3` $5x+1$ Cycles | Key Witnesses |
|---|---|---:|---:|---:|---:|---|
| $\mathcal{W}_{3, 2}$ (`a^3+b^3`) | Open (census max `3`) | **`0 / 404`** | — | — | `0 / 3` | `255/5,943` nodes (`4.29%`) |
| $\mathcal{W}_{3, 3}$ (`a^3+b^3+c^3`) | Open (census max `8`) | **`0 / 404`** | — | — | **`2 / 3`** | `964/5,943` nodes (`16.22%`); `5x+1` `{1,3}` & `{17,43,27}` (`13 \equiv 4 \bmod 9$ blocks `{13,33,83}`) |
| $\mathcal{W}_{4, 10}$ ($s_*=10, M=16$) | **KILLED (`[P]`)** | **`17 / 404`** | `2` | **`0 / 404`** | `1 / 3` | `3x-1 {5,7}` ($s=7$); `3x+17 {1,5}` ($x_{\min}=1 \le 17$) & `3x+145 {1,37}` ($x_{\min}=1 \le 145$); `5x+1 {1,3}` ($s=3$) |
| $\mathcal{W}_{4, 11..15}$ (past $s_*$) | Unsealed (`[R]`) | `28, 29, 48, 75, 151` | `2, 2, 4, 7, 11` | $> 0$ past $s=12$ | `1, 1, 3, 3, 3` | `5x+1 {13,33,83}` & `{17,43,27}` enter at $s = 13$ (`151/404` = `37.4%` by $s = 15$) |
| $\mathcal{W}_{6, 5}$ ($s_*=5, M=392$) | **KILLED (`[P]`)** | **`3 / 404`** | `0` | **`0 / 404`** | `1 / 3` | `3x+17 {1,5}`; jumps to `6/404` at $s = 7$, `8/404` at $s = 11$ |
| $\mathcal{W}_{8, 10}$ ($s_*=10, M=32$) | **KILLED (`[P]`)** | **`3 / 404`** | `0` | **`0 / 404`** | `1 / 3` | `3x-1 {5,7}`, `3x+17 {1,5}`; jumps to `5/404` at $s = 11$ |
| $\mathcal{W}_{10, 6}$ ($s_*=6, M=200$) | **KILLED (`[P]`)** | **`1 / 404`** | `0` | **`0 / 404`** | `1 / 3` | `3x+17 {1,5}`; jumps to `3/404` at $s = 7$ (`3x-1 {5,7}` enters!) |
| $\mathcal{W}_{12, 10}$ ($s_*=10, M=16$) | **KILLED (`[P]`)** | **`3 / 404`** | `1` | **`0 / 404`** | `1 / 3` | `3x-1 {5,7}`, `3x+17 {1,5}` ($x_{\min}=1 \le 17$) |

Crucially, for $3x + d$ ($d > 0, d \equiv 1 \bmod M$) with $\mu^* = 2$, Lemma 259.1a permits survival iff $x_{\min} \le d$; accordingly, **100% of `d ≡ 1 mod M` survivors** (`3x+17 {1,5}` and `3x+145 {1,37}`) satisfy $x_{\min} = 1 \le d$, and **`0/404` violate $x_{\min} > |d|$**!

### 4.2 Goldbach $\mathfrak{S}_2$ & Jacobi $r_2, r_3, r_4, r_8$ Across All `5,943` Real Cycle Nodes

- **All `5,943` nodes (`0` divisible by $3$, `1,032` in $5 \mid d$ cycles):**
  - `Mean S2(2x) = 1.471410` (vs Haar `1.500000`, `-1.91%`), cycle-edge $\mathbb{E}[\mathfrak{S}_2(2x_t)\mathfrak{S}_2(2x_{t+1})] = 2.158162$ (vs `2.239073`).
  - `Mean r4(x)/(8x) = 1.082630` (vs Haar `1.096623`, `-1.28%`), cycle-edge $\mathbb{E}[h_1(x_t) h_1(x_{t+1})] = 1.170401$ (vs `6/5 = 1.200000`).
  - `Mean r8(x)/(16x^3) = 1.00173045` (vs Haar `1.00215119`), cycle-edge $\mathbb{E}[h_3(x_t) h_3(x_{t+1})] = 1.00346223$ (vs `700/697 = 1.00430416`).
  - `r2(x) > 0`: `2,272/5,943` nodes (`38.23%`), `8/404` pure cycles (all $d \equiv 1 \bmod 4, x_{\min} < d$, matching `C242`/`C255`); `r3(x) > 0`: `4,436/5,943` nodes (`74.64%`, matching Haar `3/4 = 75%`), `34/404` pure cycles.
- **Primitivity Depletion Resolution (`[C]`):** Restricting to cycles with $\gcd(d, 5 \cdot 7 \cdot 11) = 1$ (`3,860` nodes) immediately restores `Mean S2 = 1.494105`, `Mean r4/(8x) = 1.093996`, and `Mean r8/(16x^3) = 1.00205480` (with the tiny residual `-0.0059` from $13, 17, 19, \dots \mid d$). Thus primitive cycle nodes obey the **exact Haar coprime statistics**, shifted only by the forced exclusion $p \mid d \implies p \nmid x_t$.

---

## Pillar 5 — Honest Barrier & Global Obstruction Audit (`[R]`)

1. **Exact Profinite Waring Breakdown at $s_*^{\text{mod}}(k) + 1$ (`[R]`):** Despite killing **huge positive-density $2$-adic sets** (up to **`62.50%` odd density** for $\mathcal{W}_{4, 10}, \mathcal{W}_{12, 10}$ mod `16` and **`59.38%`** for $\mathcal{W}_{16, 38}$ mod `64`), every modular Waring kill hits an **impenetrable profinite wall at $s_*^{\text{mod}}(k) + 1$**, where a concrete rational periodic orbit of mean $< \log_2 3$ (`{-19/11, -23/11, -29/11}`, `{-103/17, ...}`, `{-5, -7}`, or the $9$-cycle $D = 3299$) enters $\mathcal{W}_{k, s}(\mathbb{Z}_p)$ for every $p \nmid D$ while $\mathcal{W}_{k, s}(\mathbb{Z}_p) = \mathbb{Z}_p$ at every $p \mid D$. Because Waring's number $G(k) \ge k + 1$ (and $G(4) = 16 > 10$, $G(6) \ge 9 > 5$, $G(8) = 32 > 10$, $G(12) \ge 16 > 10$), **every** $\mathcal{W}_{k, G(k)}$ covering all sufficiently large integers lies strictly above $s_*^{\text{mod}}(k)$ — so Waring-automaton kills cannot seal general Collatz orbits.
2. **Universal Odd-Exponent Local Blindness (`[R]`):** For every odd $k \ge 3$ and every $s \ge 2$ (such as sums of 2 or 3 nonnegative cubes $\mathcal{W}_{3, 2}, \mathcal{W}_{3, 3}$), $-1 \in \mathcal{W}_{k, 1}(\widehat{\mathbb{Z}})$ blinds every congruence automaton ($\mu^* = 1$); Bennett's global Thue-equation kill closes $s = 1$, while $s \ge 2$ involves ternary/quaternary exponential Diophantine equations $3(a^3+b^3) + 1 = 2^e(c^3+d^3)$ with no known uniform finiteness engine.
3. **Bounded-Offset Perturbation Sensitivity (Gate-0 Control #5, `[R]`):** Under a bounded-offset Haar-preserving perturbation $U_*(x) = (3x + d(x))/2^{a(x)}$ with $d(x) \equiv 1 \pmod M$ and $1 \le d(x) \le D_{\max}$, every modular kill of Theorem 259.1 survives for all cycles and divergence strictly above $X_{\max} = \lfloor D_{\max} / (2^{\mu^*} - 3) \rfloor$ (just as all $d \equiv 1 \bmod M$ survivors in our `404`-cycle catalog stay below $|d|$), while Bennett's $s = 1$ kill breaks when $d(x) > 1$ because $|A X^k - B Y^k| = d$ can admit multiple solutions.
4. **Coprime Haar-Mixing Wall on Additive Representation Counts (`[R]`):** Goldbach $r_G(2x_t)$, Lemoine $r_L(x_t)$, and Jacobi $r_4(x_t), r_8(x_t)$ obey **exact, 4-to-7-digit local transfer and Euler-product correlation laws** driven solely by $3 \nmid x_{t+1}$, $\gcd(x_t, x_{t+1}) = 1$, and $2^{a_0} \equiv -m \pmod p$. Once these explicit local factors are divided out, the normalized Goldbach/Lemoine residuals mix completely (`Stouffer |Z| <= 1.45`), and all `5,943` real primitive $3x \pm d$ cycle nodes match the Haar additive averages once primitivity $\gcd(x_t, d) = 1$ is accounted for.

---

## Reproducibility & Verification Summary (`[C]`)

All computations are reproduced end-to-end by `replay.sh`, compiling all four C11 binaries with `gcc -O2 -Wall -Wextra -Werror -std=c11` and executing all six modules strictly inside `(ulimit -v 240000 && timeout 12s ...)`:
- `p1_waring_automata.py`: Karp $\mu^*$, exact integer Bellman–Ford potential certification & edge-by-edge verification for $k \in \{2, 4, 6, 8, 10, 12, 16\}$ (+ `M = 5096` sharper $k = 6$ certificate), profinite $\widehat{\mathbb{Z}}$ barrier checks, odd-$k$ Bennett pure-power check ($a \le 50{,}000$), and Gate-0 calibration on `3x-1`, `3x+5`, `5x+1` (`0.38s`).
- `p1b_cubes_census.c`: exact C11 census of $\mathcal{W}_{3, 1}$ ($a \le 10^6$), $\mathcal{W}_{3, 2}$, $\mathcal{W}_{3, 2}^\pm$, $\mathcal{W}_{3, 3}$ ($x \le 10^8$, zero-truncation bitset to $1.5 \times 10^8$), and $\{1,3,5,7,9\} \bmod 16$ ($x \le 10^7$, `0.28s`).
- `p2_goldbach_lemoine.c`: exact ordered Goldbach $r_G(2n)$ and Lemoine $r_L(x)$ up to $200{,}000$, `0`-mismatch $\mathfrak{S}_2$ bridge & $2^{a_t-1}$ scaling table, zero-truncation stationary lag-1/lag-2 ensembles (`3x+1`, `3x-1`, `5x+1`), extremal chain census, and dyadic/$a_t$-stratified forensic HL-residual & Chebyshev mod-4 audit (`0.69s`).
- `p3_jacobi_squares.c`: `240/240` brute-force Jacobi checks, `0/50,000` transfer-identity mismatches ($r_2, r_4, r_8$), exact zero-truncation stationary moments (`6/5`, `18/13`, `700/697`, `5460/5321`) & lag-1/lag-2 correlations, and exact $r_3(x)/\sqrt{x}$ census up to $10^5$ (`0.03s`).
- `p4_404_cycles_audit.c`: exact enumeration of all `404` primitive $3x \pm d$ cycles (`5,943` nodes, max node `2,277,097`) + `3` `5x+1` cycles, exact integer Waring representability DP across $\mathcal{W}_{3,2}, \mathcal{W}_{3,3}, \mathcal{W}_{k, 2..15}$ ($k \in \{4,6,8,10,12\}$), and primitivity-stratified $\mathfrak{S}_2 / r_4 / r_8 / r_2 / r_3$ audit (`0.41s`).
- `p5_analytic_checks.py`: exact closed-form Euler products for Goldbach $\mathfrak{S}_2$ and Jacobi $r_4, r_8$ (means, rational cross-moments, lag-1 & lag-2 correlations) and exact cube decompositions (`0.16s`).
- **End-to-end replay status:** `replay.sh` exited **`0`** in **`2.78s` total wall time** (`0` warnings, `0` errors).

---

## Part II — Continent 260 (Test 287): Multiplicative Group $(\mathbb{Z}/x_t\mathbb{Z})^\times$ Along Collatz Orbits — Bilateral $50/50$ Jacobi-2 Kill, Hasse/Artin Corollaries, Carmichael $\lambda(x_t)$ & Switching-Rate Dichotomy

# Wave 148B-B — Continent 260 (Test 287): Multiplicative Group $(\mathbb{Z}/x_t\mathbb{Z})^\times$ Along Collatz Orbits

> **Scope:** Unconditional bilateral quadratic-character kills, exact multiplicative-order & Carmichael $\lambda(x_t)$ dynamics, cyclic-subgroup step laws, run-bounded switching-rate floors, small-order & Mersenne blowup certification, and full `404`-cycle Gate-0 calibration on the accelerated odd Collatz map $T(x) = (3x+1)/2^{a(x)}$, $a(x) = v_2(3x+1)$.
> **Epistemic Tags:** `[P]` Proved mathematically (exact, zero external dependencies unless stated); `[C]` Certified exact computation (100% reproducible C11/Python replay under `240 MB` RAM & `12s` wall-clock cap); `[R]` Refuted / fast-killed hypothesis; `[H]` Heuristic / open structural barrier.
> **Lean Investment:** `0` LOC (Stage-1 fast-kill & exact proof/computation per project methodology).

---

## Executive Summary

1. **Unique Balanced Bilateral `50%/50%` Kill (`[P]`):** Partitioning all odd positive integers by the Jacobi-2 symbol into $J_2^+ = \{1,7\} \bmod 8$ and $J_2^- = \{3,5\} \bmod 8$ (orthogonal to the upward/downward mod-4 split), **BOTH halves are 100% unconditionally killed** ($X_0 = 1$, zero Baker/Barina): $x_0 = 1$ is the *unique* positive integer whose forward orbit remains in $J_2^+$, and *zero* positive integers remain in $J_2^-$. Across all `7` non-trivial quadratic characters of $(\mathbb{Z}/24\mathbb{Z})^\times$, `9/14` half-spaces are unconditionally killed on $3x+1$, with $\chi_2$ the **unique** balanced (`50/50` up/down) bilateral kill (the only other bilateral kill being the trivial $\chi_{-1}$ parity split). Immediate corollaries unconditionally kill all nontrivial cycles and divergent orbits in **Hasse $2$-odd-order integers** ($2 \nmid \operatorname{ord}_{x_t}(2)$), **Artin $2$-primitive-root primes** ($\operatorname{ord}_p(2) = p-1$), **Hasse $3$-odd-order integers** ($2 \nmid \operatorname{ord}_{x_t}(3)$ via $\chi_3 = +1$), and **all cyclic-$2$-generator prime powers** ($(\mathbb{Z}/x_t\mathbb{Z})^\times = \langle 2 \rangle$, Theorem 3.1).
2. **Exact Switching-Rate Dichotomy (`[P]`+`[R]`):** Unrestricted finite-modulus switching floors are **refuted** (`[R]`): for *every* modulus $M$ and *every* $2$-coloring $A \sqcup B$, $1$-circuit rational cycles $w = (1^r, 2^s)$ achieve $\inf f_{\mathrm{flip}} = 0$ (explicitly $F(\chi_2) = 2 \implies f_{\mathrm{flip}} = 2/(r+s) \to 0$). Conversely, capping consecutive $a=1$ run length by $R$ (i.e., $v_2(x_t+1) \le R+1$) yields an **exact integer-potential switching floor** (`[P]`): $R \cdot F + 2S \ge 4K \implies f_{\mathrm{flip}} \ge 2(2 - S/K)/R$, sharp with zero slack at $2(2 - \log_2 3)/R = 0.830075\ldots / R$ for divergent orbits and asymptotically for cycles.
3. **Subgroup Step Laws, Quadratic Reciprocity Conservation, & Correlation Forensics (`[P]`+`[C]`+`[R]`):** Every $3x+1$ step satisfies $x_{t+1} \equiv 2^{-a_t} \pmod{x_t}$, $x_t \equiv -3^{-1} \pmod{x_{t+1}}$, and the universal Quadratic Reciprocity identity $(-1)^{\frac{x_t-1}{2}\frac{x_{t+1}-1}{2}} (\frac{2}{x_t})^{a_t} = (-1)^{a_t}$ (`0` errors across all `99,999` odd $x \in [3, 200000)$). Forensically, the huge bulk correlation in $\lambda(x)/\varphi(x)$ (`-18.49\sigma` lag-1, `+19.14\sigma` lag-2) is **100% small-prime coprimality anti-persistence** (collapsing to `-0.01\sigma` when coprime to $3\cdot 5\cdot 7\cdot 11\cdot 13$), whereas sieving small primes unmasks a **genuine deterministic prime-to-prime shift law** on $a=2$ ($x \equiv 1 \pmod 8$): $4(y-1) = 3(x-1) \implies v_2(\lambda(q)) = v_2(\lambda(p)) - 2$ (`r = +1.00000`, `1,095/1,095` exact, driving $+6.86\sigma$ in $v_2(\lambda)$).
4. **Small-Order Certification, Mersenne Blowup, & Full `404`-Cycle Gate-0 Separation (`[C]`):** Exact enumeration of $O_M = \{x \text{ odd} : \operatorname{ord}_x(2) \le M\}$ through $M \le 36$ ($|O_{32}| = 386$, $|O_{36}| = 877$) certifies **zero** nontrivial $3x+1$ cycles while capturing real cycles of $3x-1$ ($O_4$), $3x+5$ ($O_{21}, O_{36}$), and $5x+1$ ($O_2, O_{18}$). Across all `404` real primitive nontrivial $3x \pm d$ cycles (`|d| \le 299`, `5,943` nodes), every killed class is populated (`6` $J_2^+$, `8` $J_2^-$, `4` Hasse-$2$, `6` Artin-$2$ / cyclic-$2$-gen, `17` $O_{32}$, and only `22/404` satisfy $x_{t+1} \in \langle 2 \rangle \bmod x_t$).
5. **Honest Global Verdict (`[H]`):** Bilateral `50%/50%` character kills do *not* sum to a `100%` global kill because trajectories freely switch across $J_2^+ \leftrightarrow J_2^-$ (median $f_{\mathrm{flip}} = 0.500$ on the `404` cycles; $2$-adic rational cycles exist down to $f_{\mathrm{flip}} \to 0$). Outside local mod-$24$ / small-prime coprimality / $a=2$ prime-shift effects, $(\mathbb{Z}/x_t\mathbb{Z})^\times$ obeys coprime Haar mixing (`ord2/lam` `Z1 = -0.67\sigma`).

---

## Pillar 1 — Bilateral `50%/50%` Jacobi-2 Kill, 7-Character Classification, & Exact Switching-Rate Floor

### 1.1 Bilateral `50%/50%` Jacobi-2 Theorem & Immediate Corollaries `[P]`

Recall for odd $x > 0$ the Jacobi symbol $\chi_2(x) = (\frac{2}{x}) = (-1)^{(x^2-1)/8}$, which partitions all odd positive integers into two exact `50%` halves:
$$J_2^+ := \{x \equiv 1, 7 \pmod 8\}, \qquad J_2^- := \{x \equiv 3, 5 \pmod 8\}.$$
Unlike the mod-$4$ partition $\chi_{-1}$ ($1 \bmod 4$ purely downward vs $3 \bmod 4$ purely upward), **each half $J_2^\pm$ is `50%` upward ($a=1$) and `50%` downward ($a \ge 2$)** — completely orthogonal to $\chi_{-1}$ and to the congruent-number root number $w(E_x) = \chi_{-2}(x)$ (`{1,3}` vs `{5,7} mod 8`, where `C253` killed $w=-1$ while leaving $w=+1$ unsealed).

**Theorem 1.1 (Bilateral `50%/50%` Jacobi-2 Kill, `[P]`):** Under $T(x) = (3x+1)/2^{v_2(3x+1)}$ on odd positive integers ($X_0 = 1$, unconditional):
1. **Pure $J_2^+$:** The *unique* odd positive integer whose entire forward orbit stays in $J_2^+$ is the fixed point $x_0 = 1$. Every $x_0 \in J_2^+ \setminus \{1\}$ exits $J_2^+$ in finitely many steps.
2. **Pure $J_2^-$:** *Zero* odd positive integers have an infinite forward orbit remaining in $J_2^-$. Every $x_0 \in J_2^-$ exits $J_2^-$ in finitely many steps.

In particular, **both $J_2^+$ and $J_2^-$ contain zero nontrivial $3x+1$ cycles and zero divergent orbits.**

*Proof.*
- **Half $J_2^+ = \{1, 7\} \bmod 8$:** For $x \equiv 7 \pmod 8$, write $x = 2^m u - 1$ with $u$ odd and $m = v_2(x+1) \ge 3$. Then $a(x) = 1$ and $T(x) = 3 \cdot 2^{m-1} u - 1$, so $v_2(T(x)+1) = m - 1$:
  - if $x \equiv 15 \pmod{16}$ ($m \ge 4$), $T(x) \equiv 7 \pmod 8$ with $v_2(\cdot + 1)$ strictly reduced by $1$;
  - if $x \equiv 7 \pmod{16}$ ($m = 3$), $T(x) \equiv 3 \pmod 8 \notin J_2^+$.
  Hence $7 \pmod 8$ can *never* enter $1 \pmod 8$, and every positive $x \equiv 7 \pmod 8$ exits $J_2^+$ to $3 \pmod 8$ in exactly $v_2(x+1) - 2$ steps. Therefore any infinite forward orbit inside $J_2^+$ can never visit $7 \pmod 8$, so it must remain in $1 \pmod 8$ forever. On $1 \pmod 8$, $a(x) = 2$ identically, giving $T(x) = (3x+1)/4 < x$ for all $x > 1$ (and $T(x) = 1 \iff x = 1$). By well-ordering of $\mathbb{Z}_{>0}$, no $x_0 > 1$ can stay in $1 \pmod 8$ forever; only $x_0 = 1$ survives.
- **Half $J_2^- = \{3, 5\} \bmod 8$:** For $x \equiv 3 \pmod 8$, $a(x) = 1$: if $x \equiv 11 \pmod{16}$, then $T(x) \equiv 1 \pmod 8 \notin J_2^-$ exits immediately; if $x \equiv 3 \pmod{16}$, then $T(x) \equiv 5 \pmod 8$. On $5 \pmod 8$, $3x+1 \equiv 16 \pmod{24}$, forcing $a(x) \ge 3$ and $T(x) \le (3x+1)/8 < x$. Consequently, inside $J_2^-$ every $3 \pmod 8$ step is immediately followed by a $5 \pmod 8$ step, yielding
  $$T^2(x) \le \frac{3(3x+1)/2 + 1}{8} = \frac{9x + 5}{16} < x \qquad (\forall x \ge 1),$$
  and every $5 \pmod 8$ step drops $T(x) \le (3x+1)/8 < x$ ($\mu^* = \min(3, (1+3)/2) = 2 > \log_2 3$). Strict descent every $\le 2$ steps forbids any infinite orbit in $J_2^-$. $\square$

**Corollary 1.2 (Unconditional Hasse & Artin Multiplicative-Order Kills, `[P]`):** There are **zero** nontrivial $3x+1$ cycles and **zero** divergent $3x+1$ orbits whose terms $x_t$ lie entirely in any of the following sets:
1. **Hasse $2$-odd-order integers** $\{x \text{ odd} : 2 \nmid \operatorname{ord}_x(2)\}$: if $2 \nmid \operatorname{ord}_x(2)$, then $2 \nmid \operatorname{ord}_p(2)$ for every prime $p \mid x$, so $2$ is a quadratic residue mod $p$, forcing $(\frac{2}{p}) = +1$ ($p \equiv \pm 1 \pmod 8$) for every $p \mid x$ and hence $x \in J_2^+$. Killed by Theorem 1.1(1).
2. **Artin $2$-primitive-root primes** $\{p \text{ odd prime} : \operatorname{ord}_p(2) = p - 1\}$: if $2$ generates $(\mathbb{Z}/p\mathbb{Z})^\times$, then $2$ is a quadratic non-residue mod $p$, forcing $(\frac{2}{p}) = -1$, i.e., $p \in J_2^-$. Killed by Theorem 1.1(2).
3. **Hasse $3$-odd-order integers** $\{x \text{ odd} : 3 \nmid x,\ 2 \nmid \operatorname{ord}_x(3)\}$: since $3 \nmid x_t$ automatically for all $t \ge 1$ on any $3x+1$ orbit, $2 \nmid \operatorname{ord}_{x_t}(3)$ forces $(\frac{3}{p}) = +1$ ($p \equiv \pm 1 \pmod{12}$) for every $p \mid x_t$, hence $x_t \equiv 1, 11 \pmod{12}$ ($\chi_3(x_t) = +1$). On $\{1, 11\} \pmod{12}$, every $x \equiv 11 \pmod{12}$ has $a(x) = 1$ (odd), which forces $T(x) \equiv 2^{a(x)} \equiv 2 \pmod 3$; thus $11 \pmod{12}$ can *never* enter $1 \pmod{12}$ and drops $v_2(x+1)$ by $1$ per step until exiting to $5 \pmod{12}$. Any surviving orbit must therefore remain in $1 \pmod{12}$, where $a(x) \ge 2$ forces $T(x) \le (3x+1)/4 < x$ for $x > 1$ (only eventually reaching $\{1\}$, e.g., $85 \to 1$).

### 1.2 Complete 7-Character Classification Across Gate-0 Controls `[P]`+`[C]`

Since $(\mathbb{Z}/24\mathbb{Z})^\times \cong C_2^3$, there are **exactly seven** non-trivial quadratic characters of conductor dividing $24$: $\chi_{-1}, \chi_2, \chi_{-2}, \chi_3, \chi_{-3}, \chi_6, \chi_{-6}$. Running Karp's exact minimum-mean-cycle algorithm on the mod-$96$ transition digraph (removing transient pure $a=1$ SCCs whenever $(A-2)x + D = 0$ has no positive odd integer root) yields the complete classification across $3x+1$ and Gate-0 controls:

| Character | Cond. | $3x+1$ (`+1` / `-1` $\mu^*$) | $3x+1$ Type | $3x-1$ (`+1` / `-1`) | $3x+5$ (`+1` / `-1`) | $5x+1$ (`+1` / `-1`, thr. $2.3219$) |
|---|---:|---|---|---|---|---|
| $\chi_{-1}(x) = (\frac{-1}{x})$ | 4 | `2` **K** / `DAG` **K** | **BILATERAL** (trivial) | `1` U / `2` K (Unil.) | `2` K / `DAG` K (**Bil.**) | `DAG` K / `2` U (Unil.) |
| **$\chi_{2}(x) = (\frac{2}{x})$** | **8** | **`2` K / `2` K** | **BILATERAL (balanced)** | **`1` U / `2` K (Unil.)** | **`2` K / `2` K (Bil.)** | **`3/2` U / `3` K (Unil.)** |
| $\chi_{-2}(x) = w(E_x)$ | 8 | `3/2` U / `3` K | Unilateral (`C253`) | `1` U / `3/2` U (Open) | `3` K / `3/2` U (Unil.) | `2` U / `2` U (Open) |
| $\chi_{3}(x) = (\frac{3}{x})$ | 12 | `2` K / `3/2` U | Unilateral (Hasse-3) | `1` U / `3/2` U (Open) | `3/2` U / `2` K (Unil.) | `2` U / `DAG` K (Unil.) |
| $\chi_{-3}(x) = (\frac{x}{3})$ | 3 | `2` K / `1` U | Unilateral | `1` U / `2` K (Unil.) | `1` U / `2` K (Unil.) | `DAG` K / `2` U (Unil.) |
| $\chi_{6}(x) = (\frac{6}{x})$ | 24 | `2` K / `4/3` U | Unilateral | `1` U / `4/3` U (Open) | `2` K / `4/3` U (Unil.) | `2` U / `4` K (Unil.) |
| $\chi_{-6}(x) = (\frac{-6}{x})$ | 24 | `2` K / `3/2` U | Unilateral | `1` U / `2` K (Unil.) | `2` K / `3/2` U (Unil.) | `4` K / `2` U (Unil.) |

**Key Structural Findings (`[P]`+`[C]`):**
- **Uniqueness of $\chi_2$:** Among all `7` quadratic characters mod $24$ on $3x+1$, **`9/14`** half-spaces are unconditionally killed and **`5/14`** are locally unsealed ($\chi_{-2}^+$, $\chi_3^-$ hosting $3x-1$ `{5,7}`, $\chi_{-3}^-$ with all-odd $a_t$, $\chi_6^-$ via $7 \to 11 \to 17 \to 7$, and $\chi_{-6}^-$ via $17 \leftrightarrow 19 \bmod 24$). **$\chi_2$ is the unique non-trivial balanced (`50/50` up/down) bilateral kill.**
- **Note on $\chi_{-6}^+$:** Although $\{1,5,7,11\} \bmod 24$ contains the $3$-cycle $5 \to 7 \to 11 \to 5$, the edge $5 \to 7$ requires $a$ *even* (since $7 \equiv 1 \pmod 3$), forcing $a \ge 4$ rather than $3$, giving exact $\mu^* = (4+1+1)/3 = 2$.
- **Artin $3$-primitive-root separation:** Artin $3$-primitive-root primes satisfy $(\frac{3}{p}) = -1$ ($\chi_3 = -1$, `{5, 7} mod 12`), which is **unsealed** on $3x+1$ ($\mu^* = 3/2$) and is directly populated by the Gate-0 cycle $3x-1$ `{5, 7}` ($\operatorname{ord}_5(3) = 4, \operatorname{ord}_7(3) = 6$).
- **Gate-0 flip:** On $3x-1$ (where $+1 \in J_2^+$ is a positive $a=1$ fixed point) and $5x+1$ ($\mu^*(J_2^+) = 3/2 < \log_2 5$), $\chi_2$ drops from bilateral to unilateral! On $3x+5$, $\chi_2$ remains bilateral while $\chi_3$ and $\chi_{-2}$ invert their killed halves (explaining why $3x+5$ `{19, 31, 49}` lies in $\chi_{-3}^+$, with $19 \equiv 7, 31 \equiv 7, 49 \equiv 1 \pmod{12}$).

### 1.3 Switching-Rate Dichotomy: Zero Unrestricted Infimum `[R]` vs. Exact Run-Bounded Floor `[P]`

Define the **Jacobi-2 flip rate** $f_{\mathrm{flip}}(C) := \frac{1}{K}\#\{0 \le t < K : (\frac{2}{x_{t+1}}) \ne (\frac{2}{x_t})\}$.

**Theorem 1.3 (Universal Zero-Infimum Switching Obstruction, `[P]`+`[R]`):** For *every* modulus $M$ and *every* $2$-coloring $A \sqcup B$ of $(\mathbb{Z}/M\mathbb{Z})^\times$, the unrestricted automaton infimum of $f_{\mathrm{flip}}$ over $2$-adic rational $3x+1$ cycles (and over divergent-drift periodic patterns) is **identically zero**: $\inf f_{\mathrm{flip}} = 0$.

*Proof & Witness (`[P]`+`[C]`):* On $3x+1$, the $1$-circuit word $w = (1^r, 2^s)$ ($K = r+s$, $S = r+2s$, $2^S > 3^K$) produces an exact positive rational cycle $x_0 = B(w)/(2^S - 3^K)$ spending $r-1$ steps in $7 \bmod 8$ (`0` flips), flipping $7 \to 3$ (`1` flip), flipping $3 \to 1$ (`1` flip), spending $s-1$ steps in $1 \bmod 8$ (`0` flips), and returning $1 \to 7$ (`0` flips via $9 \bmod 32 \to 7 \bmod 8$). Thus $F(\chi_2) = 2$ for *every* $(r, s)$:
- `w = (1^2, 2^3)`: $K=5, S=8, F(\chi_2)=2, f_{\mathrm{flip}} = 0.40000$;
- `w = (1^5, 2^8)`: $K=13, S=21, F(\chi_2)=2, f_{\mathrm{flip}} = 0.15385$;
- `w = (1^{10}, 2^{15})`: $K=25, S=40, F(\chi_2)=2, f_{\mathrm{flip}} = 0.08000$;
- `w = (1^{20}, 2^{29})`: $K=49, S=78, F(\chi_2)=2, f_{\mathrm{flip}} = 0.04082 \to 0$.
Likewise, for arbitrary $M$, $x \equiv -1 \pmod M$ has an $a=1$ self-loop (`0` flips) and $x \equiv +1 \pmod M$ has an $a=2$ self-loop (`0` flips), driving $f_{\mathrm{flip}} = O(1)/K \to 0$. This **refutes `[R]`** any unconditional constant $c_{\min} > 0$ obtainable from finite-modulus automata alone. $\square$

**Theorem 1.4 (Exact Sharp Run-Bounded Jacobi-2 Switching-Rate Floor, `[P]`):** Let $R \ge 1$ be an integer, and consider any $3x+1$ cycle (or infinite orbit) whose consecutive $a=1$ run lengths never exceed $R$ (equivalently $\max_t v_2(x_t+1) \le R + 1$). Define the $4$-value integer potential on the run-augmented mod-$8$ state space:
$$\phi(1 \bmod 8) = 0, \qquad \phi(5 \bmod 8) = -R, \qquad \phi(3 \bmod 8) = 2 - R, \qquad \phi(7_j) = -2(j-1) \ \ (1 \le j \le R-1),$$
where $7_j$ denotes the $j$-th consecutive $a=1$ step in $7 \bmod 8$. Then **every** allowed $3x+1$ edge $u \to v$ with valuation $a_e$ and Jacobi-2 flip indicator $f_e \in \{0, 1\}$ satisfies the exact integer inequality
$$R \cdot f_e + 2 a_e \ge 4 + \phi(v) - \phi(u).$$
Consequently:
1. For **every** $3x+1$ cycle $C$ of length $K$, total valuation $S$, and $F$ Jacobi-2 flips (and max $a=1$ run $\le R$):
   $$R \cdot F + 2S \ge 4K \implies f_{\mathrm{flip}}(C) = \frac{F}{K} \ge \frac{2(2 - S/K)}{R} \ge \frac{2\bigl(2 - \log_2(3 + 1/x_{\min})\bigr)}{R}.$$
2. For **every** divergent orbit ($\liminf S_K/K \le \log_2 3$) with bounded $a=1$ runs $\le R$, since $|\phi| \le R$:
   $$\liminf_{K \to \infty} \frac{F_K}{K} \ge \frac{2(2 - \log_2 3)}{R} = \frac{0.830074998557687\ldots}{R}.$$
3. **Zero slack (exact sharpness):** Verified by exact integer Bellman-Ford (`neg_cycle = False`, `min_slack = 0` for all $R \in \{1, \dots, 12\}$); achieved identically by mixing $(1^R, 2^s)$ to hit $S/K = \log_2 3$. Setting $F = 0$ recovers $S/K \ge 2 > \log_2 3$ (Theorem 1.1) in one line! $\square$

*Edge verification (`[P]`):* Every transition has non-negative slack $s(u \to v) = R f_e + 2a_e - 4 + \phi(u) - \phi(v)$:
- $7_j \to 7_{j+1}$ ($a=1, f=0$): $-2 - 2(j-1) + 2j = 0$;
- $7_j \to 3$ ($a=1, f=1, j \le R-1$): $(R-2) - 2(j-1) - (2-R) = 2(R-1-j) \ge 0$ (tight at $j = R-1$);
- $3 \to 1$ ($a=1, f=1$): $(R-2) + (2-R) - 0 = 0$;
- $3 \to 5$ ($a=1, f=0$): $-2 + (2-R) - (-R) = 0$;
- $1 \to 1$ and $1 \to 7_1$ ($a=2, f=0$): $0 + 0 - 0 = 0$;
- $1 \to 3$ ($a=2, f=1$): $R + 0 - (2-R) = 2R - 2 \ge 0$; $1 \to 5$ ($a=2, f=1$): $R - (-R) = 2R > 0$;
- $5 \to 3$ ($a \ge 3, f=0$): $\ge 2 + (-R) - (2-R) = 0$; $5 \to 5$: $\ge 2$; $5 \to 1, 7_1$: $\ge (R+2) - R = 2$.

---

## Pillar 2 — Exact Cyclic-Subgroup Step Law, Quadratic Reciprocity, & Carmichael $\lambda(x_t)$ Census

### 2.1 Exact Subgroup Step Laws & Universal Quadratic Reciprocity Conservation `[P]`+`[C]`

**Theorem 2.1 (Exact Step Laws & QR Conservation, `[P]`):** For every odd integer $x_t \ge 1$ with $y_t = T(x_t) = (3x_t+1)/2^{a_t}$:
1. **Forward Cyclic-Subgroup Law:** $2^{a_t} y_t = 3x_t + 1 \equiv 1 \pmod{x_t}$, so $\gcd(x_t, y_t) = 1$, $y_t \in \langle 2 \rangle \le (\mathbb{Z}/x_t\mathbb{Z})^\times$, and
   $$\operatorname{ord}_{x_t}(y_t) = \frac{\operatorname{ord}_{x_t}(2)}{\gcd\bigl(\operatorname{ord}_{x_t}(2),\, a_t\bigr)}.$$
   *(Gate-0 separator: for $3x+d$, $y_t \in d\langle 2 \rangle \bmod x_t$, so $y_t \in \langle 2 \rangle \iff d \in \langle 2 \rangle \bmod x_t$; fails on $3x-1$ whenever $-1 \notin \langle 2 \rangle \bmod x_t$, e.g., $x=7$ in $\{5,7\}$!)*
2. **Backward Constant-Order Law:** Since $2^{a_t} y_t \equiv 1 \pmod 3$, we have $3 \nmid y_t$ and $3x_t \equiv -1 \pmod{y_t}$, hence $x_t \equiv -3^{-1} \pmod{y_t}$ and
   $$\operatorname{ord}_{y_t}(x_t) = \operatorname{ord}_{y_t}(-3) \qquad (\text{independent of } x_t, a_t).$$
3. **Universal Quadratic Reciprocity Conservation Law:** Taking $(\frac{\cdot}{x_t})$ of $y_t \equiv 2^{-a_t} \pmod{x_t}$ gives $(\frac{y_t}{x_t}) = (\frac{2}{x_t})^{a_t}$, while $(\frac{x_t}{y_t}) = (\frac{-3}{y_t}) = (\frac{y_t}{3}) = (\frac{2^{a_t}}{3}) = (-1)^{a_t}$. Equating via Quadratic Reciprocity yields
   $$(-1)^{\frac{x_t - 1}{2}\frac{y_t - 1}{2}} \left(\frac{2}{x_t}\right)^{a_t} = (-1)^{a_t}.$$
   In particular, for every upward step ($a_t = 1$, $x_t \equiv 3 \pmod 4$), $(\frac{-1}{y_t}) = -(\frac{2}{x_t})$ — which is the exact quadratic-reciprocity mechanism forcing $7 \bmod 8 \to 3 \bmod 4$ and $3 \bmod 8 \to 1 \bmod 4$ in Theorem 1.1! $\square$

**Exact Census Calibration (`[C]`, all `99,999` odd $x \in [3, 200000)$, `17,983` odd primes):**
- Forward subgroup law errors: **`0` / `99,999`**; Backward subgroup law errors: **`0` / `99,999`**; QR conservation errors: **`0` / `99,999`**.
- Prime calibrations match analytic densities within $\le 0.33\sigma$:
  - Hasse $2$-odd-order primes: `5,261 / 17,983 = 0.292554` (Hasse $7/24 = 0.291667$, $+0.26\sigma$);
  - Artin $2$-primitive-root primes: `6,707 / 17,983 = 0.372963` ($C_{\text{Artin}} = 0.373956$, $-0.28\sigma$);
  - Hasse $3$-odd-order primes: `5,976 / 17,982 = 0.332332` (Hasse $1/3 = 0.333333$, $-0.28\sigma$);
  - Artin $3$-primitive-root primes: `6,746 / 17,982 = 0.375153` ($C_{\text{Artin}} = 0.373956$, $+0.33\sigma$).
- Bulk odd means ($x < 200,000$): $\mathbb{E}[\operatorname{ord}_2/\lambda] = 0.65102$, $\mathbb{E}[\operatorname{ord}_3/\lambda] = 0.66911$, $\mathbb{E}[\lambda/\varphi] = 0.37725$, $\mathbb{E}[v_2(\operatorname{ord}_2)] = 1.80803$.

### 2.2 Forensic Correlation Audit: Killing `-18.49\sigma` & Unmasking the Exact `a=2` Shift Law `[P]`+`[C]`+`[R]`

Lag-1 and lag-2 Pearson correlations across all odd $x \in [3, 200000)$ (untruncated exact sieve + `uint64_t` fallback), reported unstratified (`z1, z2`) and mod-24 stratified Stouffer (`Z1_S, Z2_S`):

| Metric | $3x+1$ all (`z1 / Z1_S`) | $3x+1$ all (`z2 / Z2_S`) | $3x+1$ copr. $3..13$ (`Z1_S / Z2_S`) | $3x+1$ copr. $3..29$ (`Z1_S / Z2_S`) | $3x-1$ `3\nmid x` (`Z1_S / Z2_S`) | $5x+1$ all (`Z1_S / Z2_S`) |
|---|---|---|---|---|---|---|
| `ord2/lam` | `-2.27 / -2.54` | `+1.73 / +1.32` | `-1.06 / +1.42` | `-0.67 / +0.94` | `-2.94 / +0.30` | `-0.79 / +0.35` |
| `ord3/lam` | `-2.52 / -2.11` | `+1.30 / +1.34` | `-1.17 / -2.39` | `-1.09 / -2.29` | `-5.32 / +1.91` | `-1.30 / +3.41` |
| **`lam/phi`** | **`-17.35 / -18.49`** | **`+16.08 / +19.14`** | **`-0.01 / +0.62`** | **`+1.59 / +1.30`** | **`-13.80 / +17.56`** | **`-8.54 / +15.64`** |
| **`v2(ord2)`** | **`-2.20 / -4.19`** | **`+4.10 / +4.94`** | **`+2.74 / +0.77`** | **`+5.40 / +2.88`** | **`-3.40 / +3.90`** | **`-1.68 / -2.76`** |
| **`v2(lam)`** | **`-0.17 / -0.90`** | **`-0.34 / -0.19`** | **`+3.49 / +0.14`** | **`+6.86 / +2.04`** | **`-0.08 / +3.53`** | **`-1.78 / -3.04`** |
| `H2(odd)` | `+2.38 / -2.97` | `+1.60 / +3.82` | `+0.18 / -0.26` | `+1.19 / -0.08` | `-4.30 / +1.06` | `+0.85 / -1.30` |
| `ord2=lam` | `-2.59 / -2.81` | `+0.91 / +0.40` | `-0.83 / +0.31` | `-0.78 / +0.17` | `-3.09 / -0.95` | `-1.62 / -1.41` |

**Complete Three-Mechanism Forensic Diagnosis (`[P]`+`[C]`+`[R]`):**
1. **Small-Prime Coprimality Anti-Persistence (`[R]` on bulk $\lambda/\varphi$):** The massive `-18.49\sigma` lag-1 and `+19.14\sigma` lag-2 correlation in $\lambda(x)/\varphi(x)$ (identical sign across $3x+1, 3x-1, 5x+1$) is **100% caused by $\gcd(x_t, x_{t+1}) = 1$ at small primes $p \in \{3, 5, 7, 11, 13\}$**: divisibility by a small $p$ lowers $\lambda/\varphi$ (via extra factors of $2$ in $\gcd(p-1, q-1)$) while forbidding $p \mid x_{t+1}$ and increasing $P(p \mid x_{t+2}) = \frac{1}{p-1} > \frac{1}{p}$. Filtering $(x, y)$ coprime to $3\cdot 5\cdot 7\cdot 11\cdot 13$ collapses $\lambda/\varphi$ from **`-18.49\sigma` to `-0.01\sigma`**!
2. **Mod-24 Transition Coupling (`[R]` on unstratified $H_2$):** Unstratified $H_2(x) = \mathbf{1}_{2 \nmid \operatorname{ord}_x(2)}$ jumps to `+7.30\sigma` (`3..13`) and `+9.04\sigma` (`3..29`) purely because $H_2(x) = 1 \implies x \in J_2^+$ ($1,7 \bmod 8$) and mod-$8$ transitions are non-uniform; mod-24 stratification kills it immediately (`+0.18\sigma`, `+1.19\sigma`).
3. **Genuine Exact Prime-to-Prime $v_2(\lambda)$ Shift Law (`[P]`+`[C]`):** Sieving out small primes `3..29` *increases* the population of prime-to-prime edges $(p, q = T(p))$, unmasking a **genuine $+6.86\sigma$ (`v2(lam)`) and $+5.40\sigma$ (`v2(ord2)`) lag-1 correlation** that was hidden under composite noise ($\max_{r \mid x} v_2(r-1)$)! Its exact algebraic origin is the $a=2$ identity
   $$2^a(y - 1) = 3(x - 1) + (4 - 2^a) \;\xRightarrow{a=2\,(x \equiv 1 \bmod 8)}\; 4(y - 1) = 3(x - 1) \implies v_2(y - 1) = v_2(x - 1) - 2.$$
   On prime-to-prime pairs $(p < 200,000,\ q = T(p)\text{ prime})$ split by $p \bmod 8$:
   - **`p == 1 mod 8` (`3x+1`):** `N = 1,095`, **`r = +1.00000` (`z = +33.06\sigma`)**, exact $v_2(\lambda(q)) = v_2(\lambda(p)) - 2$ on **`1,095 / 1,095`** (`100%`)!
   - **`p == 3, 5, 7 mod 8` (`3x+1`):** `r = 0.00000` (`z = 0.00`) across `3,419` pairs ($v_2(p-1)$ is constant on each class!).
   - **Gate-0 `3x-1` check:** $2^a(q-1) = 3(p-1) + (2 - 2^a)$ shifts the zero-offset branch to $a = 1$ ($p \equiv 1, 5 \bmod 8$): `p == 1 mod 8` gives **`r = +1.00000` (`z = +31.87\sigma`)**, exact $v_2(q-1) = v_2(p-1) - 1$ on **`1,018 / 1,018`** (and `1,039 / 1,039` on $p \equiv 5 \bmod 8$)!
   Because $v_2(\operatorname{ord}_p(2))$ tracks $v_2(p-1)$ on $p \equiv 1 \pmod 8$, this exact shift induces the companion `+5.40\sigma` correlation in $v_2(\operatorname{ord}_x(2))$.

---

## Pillar 3 — Cyclic-2-Generator Kill, Longest Chains, Small-Order $O_M$, & Mersenne Blowup

### 3.1 Unconditional Cyclic-$2$-Generator Kill vs. Unsealed Composite Maximal-$2$-Order `[P]`

Recall that $(\mathbb{Z}/x\mathbb{Z})^\times$ is **cyclic** ($\lambda(x) = \varphi(x)$) for odd $x > 1$ iff $x = p^k$ is an odd prime power. Does the Artin $2$-primitive-root kill extend from primes $p$ to all prime powers $p^k$ where $2$ generates $(\mathbb{Z}/p^k\mathbb{Z})^\times$? Note that even powers $p^{2m} \equiv 1 \pmod 8$ leave $J_2^-$ and enter $J_2^+$ (e.g., $x = 25 = 5^2 \equiv 1 \pmod 8$ starts the length-$4$ chain $25 \to 19 \to 29 \to 11$!). Remarkably, a 3-adic quadratic obstruction seals the gap completely:

**Theorem 3.1 (Unconditional Cyclic-$2$-Generator Kill, `[P]`):** Let $\mathcal{C}_2 := \{1\} \cup \{p^k : p\text{ odd prime},\ \operatorname{ord}_{p^k}(2) = \varphi(p^k)\} = \{x\text{ odd} : (\mathbb{Z}/x\mathbb{Z})^\times = \langle 2 \rangle\}$. Then $\mathcal{C}_2$ contains **zero** nontrivial $3x+1$ cycles and **zero** divergent $3x+1$ orbits ($X_0 = 1$).

*Proof.* Every $x = p^k \in \mathcal{C}_2 \setminus \{1\}$ satisfies $\operatorname{ord}_p(2) = p - 1$, hence $(\frac{2}{p}) = -1$, so $p \equiv 3, 5 \pmod 8$. Therefore:
1. If $k$ is odd, $x = p^k \equiv 3 \text{ or } 5 \pmod 8$ ($x \in J_2^-$); in particular, **no element of $\mathcal{C}_2$ is ever $\equiv 7 \pmod 8$**.
2. If $k = 2m$ is even, $x = (p^m)^2 \equiv 1 \pmod 8$ is a **perfect square**, so $x \equiv 0 \text{ or } 1 \pmod 3$.
3. On any $3x+1$ orbit inside $\mathcal{C}_2$ ($t \ge 1$), every upward step $x_{t-1} \equiv 3 \pmod 8$ has $a_{t-1} = 1$ (odd), forcing $x_t \equiv 2 \pmod 3$. Thus an upward step can **never** land on $x_t = p^{2m} \equiv 1 \pmod 8$ (nor on $x_t = 1 \equiv 1 \pmod 3$)! Every $3 \pmod 8$ step must therefore land on $5 \pmod 8$ ($a_t \ge 3$), giving $x_{t+2} \le (9x_t+5)/16 < x_t$, while every $1 \pmod 8$ step has $a_t = 2$ ($x_{t+1} = (3x_t+1)/4 < x_t$ for $x_t > 1$) and every $5 \pmod 8$ step drops $x_{t+1} \le (3x_t+1)/8 < x_t$. Infinite descent forbids all nontrivial cycles and divergent orbits. $\square$

**Sharp Contrast (Composite Maximal-$2$-Order, `[P]`):** Allowing composites with $\operatorname{ord}_x(2) = \lambda(x)$ completely removes this obstruction: composites populate all $8$ classes of $(\mathbb{Z}/24\mathbb{Z})^\times$ (e.g., $65 = 5\cdot 13 \equiv 1 \pmod 8, 2 \pmod 3$ and $95 = 5\cdot 19 \equiv 7 \pmod 8, 2 \pmod 3$ both satisfy $\operatorname{ord}_x(2) = \lambda(x)$, enabling $139 \to 209 = 11\cdot 19$ from $3 \bmod 8$ into $1 \bmod 8$).

### 3.2 Exact Untruncated Longest $3x+1$ Chains (`x odd in [3, 200000)`) `[C]`

| Class | Count (`< 200k`) | Exact `MaxLen` | Status (`3x+1`) | First Witness Chain |
|---|---:|---:|---|---|
| $J_2^+$ ($x > 1$, `{1,7} mod 8`) | `49,999` | `16` | **KILLED `[P]`** | `174761->131071->196607->...` (`16` nodes) |
| $J_2^-$ (`{3,5} mod 8`) | `50,000` | `14` | **KILLED `[P]`** | `114397->42899->64349->24131->...` (`14` nodes) |
| Artin $2$-primitive-root primes | `6,707` | `6` | **KILLED `[P]`** | `179->269->101->19->29->11` |
| Artin $3$-primitive-root primes | `6,746` | `4` | Unsealed (`3x-1` `{5,7}`) | `269->101->19->29` |
| Cyclic $2$-gen ($p^k, \operatorname{ord}_2 = \varphi$) | `6,766` | `6` | **KILLED `[P]`** | `179->269->101->19->29->11` |
| Maximal $2$-order ($\operatorname{ord}_2 = \lambda$, all) | `47,909` | `14` | Unsealed | `27531->41297->30973->11615->...` (`14` nodes) |
| Maximal $2$-order composites | `41,202` | `10` | Unsealed | `27531->41297->30973->...->4135` |
| Hasse $2$-odd-order ($2 \nmid \operatorname{ord}_2$) | `8,327` | `7` | **KILLED `[P]`** | `89599->134399->201599->...->1020599` |
| Hasse $3$-odd-order ($2 \nmid \operatorname{ord}_3$) | `9,464` | `7` | **KILLED `[P]`** | `188159->282239->423359->...->2143259` |
| Cyclic unit group ($x = p^k$) | `18,103` | `12` | Unsealed | `13397->157->59->89->67->101->19->29->11->17->13->5` |

### 3.3 Exact Small-Order Sets $O_M = \{x \text{ odd} : \operatorname{ord}_x(2) \le M\}$ ($M \le 36$) `[C]`

Because $O_M = \bigcup_{d=1}^M \mathrm{Div}(2^d - 1)$ is strictly finite, cycle existence inside $O_M$ is completely decidable with zero truncation error. Exact enumeration through $M = 36$ (`|O_32| = 386`, `|O_36| = 877`, max element $2^{36}-1 = 68,719,476,735$):

| $M$ | $|O_M|$ | $3x+1$ Nontriv. Cycles | $3x-1$ Cycles | $3x+5$ Cycles | $5x+1$ Cycles | Longest $3x+1$ Chain in $O_M \setminus \{1\}$ |
|---:|---:|---:|---:|---:|---:|---|
| `2` | `2` | **`0`** | `0` | `0` | `1` (`{1,3}`) | `len=1: 3` |
| `4` | `5` | **`0`** | `1` (`{5,7}`) | `1` (`{5}`, impr.) | `1` | `len=2: 3->5` |
| `12` | `40` | **`0`** | `1` | `1` | `1` | `len=6: 9->7->11->17->13->5` |
| `18` | `84` | **`0`** | `1` | `1` | `2` (`+{17,43,27}`) | `len=6: 9->7->11->17->13->5` |
| `21` | `132` | **`0`** | `1` | `2` (`+{19,31,49}`) | `2` | `len=6: 9->7->11->17->13->5` |
| `32` | `386` | **`0`** | `1` | `2` | `2` | `len=8: 33->25->19->29->11->17->13->5` |
| `36` | `877` | **`0`** | `1` | `3` (`+{23,37,29}`) | `2` | `len=10: 57->43->65->49->37->7->11->17->13->5` |

All three Gate-0 control maps produce real nontrivial cycles well inside $O_{36}$ (`3x-1 {5,7}` $\subset O_4$; `5x+1 {1,3}` $\subset O_2$ and `{17,43,27}` $\subset O_{18}$; `3x+5 {19,31,49}` $\subset O_{21}$ and `{23,37,29}` $\subset O_{36}$), whereas $3x+1$ has **zero** nontrivial cycles in $O_{36}$.

### 3.4 Elementary Order Floor & Mersenne Minimal-Order Blowup `[P]`+`[C]`

**Proposition 3.2 (Minimal-Order Floor & Mersenne Swap, `[P]`):** For every odd $x > 1$, $x \mid (2^{\operatorname{ord}_x(2)} - 1)$ implies
$$\operatorname{ord}_x(2) \ge \lceil \log_2(x + 1) \rceil,$$
with equality **iff** $x = 2^m - 1$ (a Mersenne integer, $\operatorname{ord}_{2^m-1}(2) = m$). Following $x_0 = 2^m - 1$ for exactly $m$ steps ($a_0 = \dots = a_{m-2} = 1$, $a_{m-1} = 1 + v_2(3^m - 1)$) yields
$$x_m = \frac{3^m - 1}{2^{v_2(3^m - 1)}} \implies \operatorname{ord}_{x_m}(3) = m \quad (\forall m \ge 3),$$
swapping minimal $2$-order for minimal $3$-order while exploding $\operatorname{ord}_{x_m}(2)$ exponentially in $m$:

| $m$ | $x_0 = 2^m - 1$ | $x_m = \operatorname{odd}(3^m - 1)$ | $\operatorname{ord}_{x_m}(3)$ | $\operatorname{ord}_{x_m}(2)$ | $\lambda(x_m)$ | Blowup $\operatorname{ord}_2 / m$ | $\operatorname{ord}_2 / \lambda$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `3` | `7` | `13` | `3` | `12` | `12` | `4.00x` | `1.0000` |
| `5` | `31` | `121` | `5` | `110` | `110` | `22.00x` | `1.0000` |
| `7` | `127` | `1093` (Wieferich!) | `7` | `364` | `1092` | `52.00x` | `0.3333` |
| `13` | `8,191` | `797,161` | `13` | `398,580` | `797,160` | `30,660.00x` | `0.5000` |
| `17` | `131,071` | `64,570,081` | `17` | `6,545` (odd!) | `379,610` | `385.00x` | `0.0172` |
| `21` | `2,097,151` | `5,230,176,601` | `21` | `2,392,572` | `4,785,144` | `113,932.00x` | `0.5000` |
| `23` | `8,388,607` | `47,071,589,413` | `23` | `1,001,523,178` | `1,001,523,178` | **`43,544,486.00x`** | `1.0000` |
| `25` | `33,554,431` | `423,644,304,721` | `25` | `770,174,350` | `770,174,350` | **`30,806,974.00x`** | `1.0000` |

*(Certified with `0` trajectory mismatches for all $m \in [2, 26]$; note $m = 7$ lands directly on the first Wieferich prime $1093$!)*

---

## Pillar 4 — Complete `404`-Cycle Audit Across Multiplicative-Order & Character Classes `[C]`

Auditing the exact complete catalog of **`404` real primitive nontrivial $3x \pm d$ cycles** (`odd |d| \le 299`, `5,943` nodes: `3,185` steps with $a_t = 1$ and `2,758` with $a_t \ge 2$) alongside all **`3` real $5x+1$ cycles** (`{1,3}`, `{13,33,83}`, `{17,43,27}`, `8` nodes):

| Audited Class | $3x+1$ Nontrivial Cycles | `404` Primitive $3x \pm d$ Cycles | Real $5x+1$ (`3`) | Selected Real $3x \pm d$ Witnesses |
|---|---|---|---|---|
| Pure $J_2^+$ (`{1,7} mod 8`) | **`0` (`[P]`, Thm 1.1)** | **`6 / 404`** | `0 / 3` | `d=+11 {1,7}`, `+43 {1,23,7}`, `+101 {31,97,49}`, `+229 {31,161,89}` |
| Pure $J_2^-$ (`{3,5} mod 8`) | **`0` (`[P]`, Thm 1.1)** | **`8 / 404`** | `0 / 3` | `d=+7 {5,11}`, `+23 {5,19}`, `+73 {5,11,53,29}`, `+193 {5,13,29,35,149}` |
| Pure $\chi_{-1} = +1 / -1$ | **`0 / 0` (`[P]`)** | **`8 / 5`** | `0 / 0` | — |
| Pure $\chi_{-2} = +1 / -1$ ($w(E_x)$) | Unsealed / **`0` (`C253`)** | **`3 / 7`** | `2 / 0` | — |
| Pure $\chi_{3} = +1 / -1$ | **`0` (`[P]`)** / Unsealed | **`5 / 9`** | `0 / 0` | `3x-1 {5,7}` in $\chi_3 = -1$ |
| Pure $\chi_{-3} = +1 / -1$ | **`0` (`[P]`)** / Unsealed | **`21 / 8`** | `0 / 0` | — |
| Pure $\chi_{6} = +1 / -1$ | **`0` (`[P]`)** / Unsealed | **`10 / 5`** | `0 / 0` | — |
| Pure $\chi_{-6} = +1 / -1$ | **`0` (`[P]`)** / Unsealed | **`14 / 6`** | `0 / 0` | — |
| Pure Hasse $2$-odd-order | **`0` (`[P]`, Cor 1.2)** | **`4 / 404`** | `0 / 3` | `d=+11 {1,7}`, `+43 {1,23,7}`, `+203 {1,103}`, `+229 {31,161,89}` |
| Pure Hasse $3$-odd-order | **`0` (`[P]`, Cor 1.2)** | `0 / 404` | `0 / 3` | *(subsumed by `5/404` pure $\chi_3 = +1$)* |
| Pure Artin $2$-prim-root primes | **`0` (`[P]`, Cor 1.2)** | **`6 / 404`** | `0 / 3` | `d=+7 {5,11}`, `+23 {5,19}`, `+73 {5,11,53,29}`, `+119 {5,67}, {11,19}`, `+247 {5,131}` |
| Pure Artin $3$-prim-root primes | Unsealed (`\chi_3 = -1`) | **`4 / 404`** | `0 / 3` | `d=-1 {5,7}`, `+23 {5,19}` (both Artin 2 & 3!), `+55 {7,19}`, `+229 {29,79,233}` |
| Pure Cyclic-$2$-Gen ($\langle 2 \rangle = (\mathbb{Z}/x\mathbb{Z})^\times$) | **`0` (`[P]`, Thm 3.1)** | **`6 / 404`** | `0 / 3` | Same `6` prime cycles as Artin-$2$ |
| Pure Maximal-$2$-order ($\operatorname{ord}_2 = \lambda$) | Unsealed (composites) | **`13 / 404`** | `2 / 3` | — |
| Pure Cyclic Unit Group ($x = p^k$) | Unsealed | **`39 / 404`** | `1 / 3` | — |
| Pure Small Order ($\operatorname{ord}_2 \le 32$) | **`0` (`[C]`, §3.3)** | **`17 / 404`** | `2 / 3` | `3x-1 {5,7}`, `3x+5 {19,31,49}`, `5x+1 {1,3}, {17,43,27}` |
| Pure Subgroup Step ($x_{t+1} \in \langle 2 \rangle \bmod x_t$) | **`100%` (`[P]`, Thm 2.1)** | **`22 / 404` (`5.45%`)** | `3 / 3` | Only cycles where $d \in \langle 2 \rangle \bmod x_t$ at every node |

**Cycle-Level Distributions across all `404` cycles (`[C]`):**
- $f_{\mathrm{flip}}(\chi_2)$: mean **`0.52248`**, median **`0.50000`**, min `0.00000` (`14` pure $J_2^\pm$ cycles), max `1.00000` (e.g., `3x-1 {5,7}`); on $5x+1$: mean `0.77778`, median `0.66667`.
- $f_{\mathrm{flip}}(\chi_{-1})$: mean `0.51984`, median `0.50000`; $f_{\mathrm{flip}}(\chi_{-6})$: mean `0.49529`, median `0.50000`.
- $\operatorname{ord}_x(2)/\lambda(x)$: mean **`0.67723`**, median **`0.66667`** (nearly indistinguishable from the bulk odd mean `0.65102`; on $5x+1$: mean `0.87037`, median `1.00000`).

---

## Pillar 5 — Honest Barrier & Global Obstruction Synthesis `[P]`+`[C]`+`[H]`

1. **Why Bilateral `50%/50%` Kills Do Not Add to `100%` (`[P]`):** Killing *every* orbit confined to $J_2^+$ (`50%`) and *every* orbit confined to $J_2^-$ (`50%`) eliminates only the two constant-sign subshifts (`0%` of switching trajectories). As Theorem 1.3 proves, switching trajectories $J_2^+ \leftrightarrow J_2^-$ have unrestricted flip-rate infimum `0` and fill full positive entropy; even at $f_{\mathrm{flip}} = 0.500$ (the exact median of the `404` real $3x \pm d$ cycles), orbits alternate across both halves with mean valuation $\approx \log_2 3$. The exact run-bounded floor $f_{\mathrm{flip}} \ge 2(2 - S/K)/R$ (Theorem 1.4) shows quantitatively how the obstruction decays as $O(1/R)$ whenever arbitrarily long $a=1$ runs ($7 \bmod 8$) are permitted.
2. **The Coprime Haar-Mixing Wall on $(\mathbb{Z}/x_t\mathbb{Z})^\times$ (`[C]`+`[H]`):** Although $x_{t+1} \equiv 2^{-a_t} \pmod{x_t}$ places $x_{t+1}$ inside $\langle 2 \rangle \le (\mathbb{Z}/x_t\mathbb{Z})^\times$ (a crisp structural invariant separating $d=+1$ from `94.55%` of $3x \pm d$ cycles), $\operatorname{ord}_{x_t}(2)$ and $\operatorname{ord}_{x_{t+1}}(2)$ live in **coprime** unit groups $(\mathbb{Z}/x_t\mathbb{Z})^\times$ and $(\mathbb{Z}/x_{t+1}\mathbb{Z})^\times$ linked only by the linear carry relation $2^{a_t} x_{t+1} = 3x_t + 1$. Once mod-$24$ transitions, small-prime coprimality ($\gcd(x_t, x_{t+1}) = 1$), and the $a=2$ prime-to-prime $v_2(y-1) = v_2(x-1) - 2$ shift are accounted for, multiplicative-order ratios (`ord2/lam`, `ord2 = lam`, `H2`) mix like independent Haar random variables (`|Z| \le 1.2\sigma`), and Mersenne minimal-order starts explode $\operatorname{ord}(2)$ by $10^7\times$ in a single $m$-step pass.
3. **Clean Separation of Proven Territory vs. Open Frontier:**
   - **Permanently Sealed (`[P]`/`[C]`):** Pure $J_2^+$, pure $J_2^-$, `9/14` mod-$24$ quadratic-character half-spaces, Hasse $2$-odd-order, Hasse $3$-odd-order, Artin $2$-primitive-root primes, all cyclic-$2$-generator prime powers $(\mathbb{Z}/x_t\mathbb{Z})^\times = \langle 2 \rangle$, sharp run-bounded switching floor $f_{\mathrm{flip}} \ge 2(2-S/K)/R$, exact subgroup/QR step laws, $a=2$ prime-to-prime $v_2(\lambda)$ shift law, and all small-order cycles $\operatorname{ord}_x(2) \le 36$.
   - **Open Global Wall (`[H]`):** Any global Collatz proof via multiplicative groups must couple $(\mathbb{Z}/x_t\mathbb{Z})^\times$ across *switching* coprime moduli $x_0, \dots, x_{K-1}$ without losing the exact additive constant $d = +1$ (for instance, globalizing the cyclic-subgroup containment $x_{t+1} \in \langle 2 \rangle \bmod x_t$ simultaneously around a closed cycle, where `5x+1` shows that $x_{t+1} \in \langle 2 \rangle \bmod x_t$ alone still admits cycles unless combined with the exact multiplier $3$ and drift $\log_2 3 < 2$).

---

## Reproducibility & Verification Ledger `[C]`

All C11 binaries compile cleanly under `gcc -O2 -Wall -Wextra -Werror -std=c11` and the complete 5-stage replay suite (`p1_characters_and_switching.py`, `p2_mult_order_census.c`, `p2_forensic_v2lam.py`, `p3_small_order_and_mersenne.c`, `p4_404_cycle_audit.c`) executes end-to-end in `1.87s` total wall-clock time under `ulimit -v 240000` and `timeout 12s` per stage with exit code `0` and `0` algebraic identity errors across all `99,999` tested odd nodes, `25` Mersenne blowup trajectories, `877` small-order elements, and `404 + 3` audited real cycles.
