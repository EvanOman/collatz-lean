# Wave 156A — Continent 289 (Zero-Sum Combinatorics: All-Primes Residue-Quotient Lyapunov Kills for $U_p, T_p, O_p$ & `92.8%` Schur $M_p$, Unconditional All-Odd-$m$ EGZ Extremality, `11/11` $\operatorname{ord}_p(q/2)$ Mixing Law, & `404`-Cycle Atlas, Test 316) & Continent 290 *(290 Continents Milestone)* ($q$-Analogs $[x_t]_q$ & Gaussian Binomials $\binom{x_{t+1}}{x_t}_q$: QR Entanglement Anomaly, Universal Odd-$q$ $2$-Adic Isometry, Corrected $q$-Legendre–Kummer, All-$e$ Jump-Locus & `-1` Trap-Excision Kills, & Wieferich Jump, Test 317)

> **Wave:** 156A (Continents `289–290` — **290 Continents Milestone**, Elimination Filter Tests `316–317`, **Candidate Dossier `#111`**)  
> **Methodology:** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) (Stage-1 exact-arithmetic C11 & Python fast-kill + proof construction, `0` LOC Lean)  
> **Status:** Both sub-tracks independently replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero warnings, zero errors) and hygiene-clean.

---

## Part I — Continent 289 (Test 316): Zero-Sum Combinatorics — Residue-Quotient Lyapunov Kills, Davenport/EGZ Extremality, & `404`-Cycle Atlas

# Wave 156A-A — Continent 289 (Elimination Filter Test 316): Zero-Sum Combinatorics on Collatz Orbits & Cycles — Pair-Zero-Sum-Free Half-Space $H_p^+$, Sum-Free Middle Third $M_p$, All-Primes Residue-Quotient Lyapunov Kills ($U_p, T_p, O_p$), Davenport & Erdős–Ginzburg–Ziv (`EGZ`) Extremality & $\operatorname{ord}_p(q/2)$ Mixing Laws, and Complete `404`-Cycle Integer-Mean & $p_{\mathrm{ZSF}}$ Atlas

**Wave:** 156A-A (Stage-1 Exploration Report — Continent `289`, Elimination Filter Test `316`, `0` LOC Lean)  
**Status:** Independently replay-verified (`p1_zerosum_automata.c`, `p1_certify_zerofp.py`, `p2_extremal_verify.py`, `p2_davenport_egz.c`, `p3_404_cycles_atlas.c`; all `3` C11 binaries compiled under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` with `0` warnings and `0` errors; every individual binary and Python script passes `(ulimit -v 240000 && timeout 12s ...)`; `replay.sh` total wall-clock `8.43 s`, exit code `0`).  
**Epistemic Tags:** `[P]` proved mathematically (unconditional algebraic, number-theoretic, combinatorial, or exact zero-float finite-state proof); `[C]` certified by exact computation over a stated domain; `[R: ...]` established external theorem/literature; `[H]` heuristic or global structural barrier.

---

## 1. Executive Summary & Headline Verdict

| # | Headline Discovery | Tag | Verified Quantitative Summary |
|---|---|---|---|
| **1** | **Residue-Quotient Lyapunov Theorem: All-Primes Unconditional Kills on $U_p$ (`25%`), $T_p$ (`33.3%`), & Olson $O_p$ ($\forall p \ge 7$, $\Delta = \infty$)** | `[P]` + `[C]` | Proved in 3 lines that on **every** prime $p \ge 5$ and **every** wrap-free subset $S \subset \mathbb{Z}/p\mathbb{Z} \setminus \{0\}$ ($2^a r' \ge 3r+1$ on all edges), **$Q_p(x_t) := x_t / (x_t \bmod p)$ is monotonically non-increasing**, unconditionally killing **all divergent `3x+1` orbits** ($x_N \le \frac{\max S}{\min S} x_0$) and **all nontrivial cycles with $x_{\max} \ge p$**, and forcing $\mu^*(G_S) > \log_2 3$ for **all** primes simultaneously! Applies to **$U_p = (p/4, p/2)$** (`25%`, pair-zero-sum-free + sum-free, unique maximal wrap-free sum-free interval: **`93/93`** in `[5,500]` + **`73/73`** in `(500,1000]`), **$T_p = (0, p/3]$** (`33.3%`, 3-zero-sum-free, unique maximal wrap-free interval: **`93/93`** + **`73/73`**), and **$O_p = \{1,\dots,L_p\}$** (Olson zero-sum-free, $L_p(L_p+1)/2 < p\ \forall p \ge 5$: **`92/93`** in `[5,500]` + **`73/73`** in `(500,1000]`, sole survivor $p = 5$). Refuted naive $\mu^*(U_p) \ge 2$ extrapolation via exact sub-2 witness `U_{6521}` ($\mu = 9/5 = 1.800$, `269 x_0 = 72p + 431`). |
| **2** | **Refutation of Wrap-Free $H_p^+$ (`50%`): Two-Branch Horseshoe, Exact $p = 3^k - 2^k$ Pure `a=1` Cycles, & Subcritical `92.8%` Kills on Schur $M_p$ (`33.3%`)** | `[P]` + `[C]` + `[H]` | Refuted the naive hypothesis that even $x \in H_p^+$ always exits on $a = 1$: even $x \in (p/3, p/2)$ wraps to $(3x+1-p)/2 \in (0, p/4) \subset H_p^+$, creating a 2-branch horseshoe of staying density `1/2` (supercritical above the exact random-graph saddle threshold **$q^* = (\log_2 3 - 1)^{\log_2 3 - 1}/(\log_2 3)^{\log_2 3} = 0.352424$**). Proved every prime **$p = 3^k - 2^k$** ($k = 2, 3, 5, 17, 29, 31, \dots$) embeds the exact length-$k$ pure `a=1` cycle $x_t = 3^t 2^{k-1-t} - 1 \in H_p^+$ ($\mu^* = 1$). Consequently $H_p^+$ yields **`15/93`** finite-size kills in `[5,500]` (largest `p = 313`) and **`0/144`** in `(500,1500]`. By contrast, subcritical Schur sum-free **$M_p = (p/3, 2p/3)$** ($q = 1/3 < q^*$) kills **`85/93` (`91.40%`)** in `[5,500]` and **`69/73` (`94.52%`)** in `(500,1000]` (**`154/166 = 92.77%`**), with all `8` survivors in `[5,500]` explicitly identified by exact rational cycles (incl. `{-7,-5}` at `p = 11, 13` and degenerate $p \mid (2^{11}-3^7) = -139$ affine translate of `{-17,...,-91}` at `p = 139`). Total: **`378` pure big-integer certificates across `1,177,054` sound core edges verified with ZERO floats**, `max X_crit = 31` (`15` odd integers directly traced to `1`; zero Baker/Rhin/Barina). |
| **3** | **Total Sign-Conjugacy Break (`3x+1` vs `3x-1`) on $H_p^+, O_p, T_p$ vs Exact Symmetry on $M_p$** | `[P]` + `[C]` | Because $x = 1$ is an `a = 1` fixed point of `3x-1` inside $H_p^+, O_p, T_p$, **`3x-1` has $\mu^* = 1$ for `93/93` (`100%`) primes on $H_p^+, O_p, T_p$ (`0/93` kills)**, creating a total sign-conjugacy separation from `3x+1` (`15/93`, `92/93`, `93/93`). Conversely, $-M_p = M_p$ forces **`0/93` exact $\mu^*$ mismatches** (`85/93` kills for both), while on $U_p$, `3x-1` breaks the `3x+1` all-primes kill (`93/93`) at **exactly `2/93` primes (`p = 17, 19`, $\mu^* = 3/2$)** via the real `3x-1` cycle `{5, 7}` $\subset (p/4, p/2)$. |
| **4** | **Universal Davenport & Unconditional EGZ Extremality ($\forall$ odd $m \ge 3$) via `{-5,-7}`-Lift & $\mathbb{Q}$-Fixed Point `-1/2`** | `[P]` + `[C]` + `[R]` | Proved for **every** odd $m \ge 3$ (incl. $m = 3^k$): (i) $x_0 = 2^{m-1}m - 1$ attains the exact Davenport bound $\tau_{\mathrm{ZS}} = \tau_{\mathrm{contig}} = m$; (ii) **refuting** any $-1 \in \langle 2 \rangle \pmod m$ obstruction, **$x_0 = 8^{m-1}m - 5$** (`{-5,-7}`-lift) unconditionally attains the exact Erdős–Ginzburg–Ziv bound **$\tau_{\mathrm{EGZ}} = 2m - 1$** for **all** odd $m \ge 3$; (iii) via the $\mathbb{Q}$-fixed point $r_2 = -1/2 \equiv (m-1)/2 \pmod m$ (fixed at $a_2 = \operatorname{ord}_m(2)$, entered from $-1$ at $b = 2$), **contiguous-block** EGZ extremality $(-1)^{m-1} \to (-1/2)^{m-1}$ ALSO holds for **every** odd $m \ge 3$, whereas the specific $(-1)^{m-1} \leftrightarrow (+1)^{m-1}$ transition exists **iff** $-1 \in \langle 2 \rangle \pmod m$ (`47/99` odd $m \in [3,199]$). |
| **5** | **`50,000`-Orbit Stopping-Time Census: Zero-Residual Markov Closure & `11/11` $\operatorname{ord}_p(q/2)$ EGZ Mixing Law** | `[P]` + `[C]` | Across `50,000` independent 60-bit orbits (`4` maps, `8` moduli $m \in \{5,\dots,19\}$): massive deviations from i.i.d. uniform (up to **`+69.61\sigma`** on `m = 15 CG`, **`+39.10\sigma`** on `m = 5 EGZ`, **`-23.50\sigma`** on `m = 7 EGZ`) collapse to **zero residual (`24/24` cells `|z_MK| <= 2.36` from $x_0$; `24/24` cells `|z_MK| <= 1.95` from stationary $x_1 = T(x_0)$ once the exact `2/3 vs 1/3` stationary mod-3 measure is included!)** under the 1-step Geometric Syracuse Markov kernel. Discovered the **$\operatorname{ord}_p(q/2)$ EGZ Mixing Law (`11/11` exact out-of-sample sign match across `3x+1` and `5x+1`)**: primitive-root $q/2 \bmod p$ accelerates EGZ (`z < 0`, e.g. `3x+1` at $p=7$: `-23.50\sigma`), while small $\operatorname{ord}_p(q/2)$ traps orbits in short `a=1` cycles, delaying EGZ (`z > 0`, e.g. `3x+1` at $p=5, 19$: `+39.10\sigma, +13.89\sigma`; `5x+1` at $p=7, 13$: `+38.62\sigma, +16.58\sigma`). |
| **6** | **Complete `404`-Cycle (`5,943` Nodes) + `5x+1` Gate-0, Integer-Mean Parity Doubling, & Sub-Olson Davenport Collapse Atlas** | `[P]` + `[C]` + `[H]` | Gate-0 non-vacuity confirmed across all `5` Pillar-1 kill families (`H+`: `88/404`, `M`: `35/404` with `0` `3x-1` hits, `U`: `20/404` with exact `2` `3x-1` hits at `p = 17, 19`, `O`: `32/404`, `T`: `84/404`; plus `5x+1` hits). Exact integer-mean count is **`89/404` (`22.03%`)** (+ **`3/3` `5x+1` cycles**: means `2, 43, 29`): forensically killed the naive `+5.47\sigma` anomaly (`89` vs `53.58`) down to **`+0.48\sigma` (`89` vs `85.54`)** via the exact **Odd-Parity Doubling Law** ($2/K$ for even $K$, incl. `14/14 = 100%` at $K=2$). Weak 3-sum-free: `229/404` (`56.68%`), strict: `247/404` (`61.14%`, max $K=43$). Exact $p_{\mathrm{ZSF}}(C)$ computed for all `404` cycles (`403/404` have $p_{\mathrm{ZSF}} \le \sum C$, unique exception `3x+17 {1, 5}` with $\sum=6, p_{\mathrm{ZSF}}=7$); **`29/404`** beat the distinct-set Olson bound $K(K+1)/2$ via **Davenport multiset collapse** onto the sticky `a = 1` fixed point `-d mod p` (sharpest: `3x-139, K=7, p_ZSF=11 = 0.393 * 28`, residues `{10,7,7,7,7,7,7}`). Global Haar-Pinning Barrier cleanly isolated (`[H]`). |

---

## 2. Pillar 1 — Zero-Float Exact-Integer Kills of Canonical Zero-Sum-Free & Sum-Free Subsets of $\mathbb{Z}/p\mathbb{Z}$ ($5 \le p \le 500$, $\Delta = \infty$)

### 2.1 Five Canonical `-1`-Barrier-Free Additive Subsets of $\mathbb{Z}/p\mathbb{Z}$ (`[P]`)

For every odd prime $p \ge 5$ (`93` primes in $[5, 500]$), all five additive subsets below automatically exclude both $0$ and the `3x+1` `a = 1` fixed point $-1 \equiv p - 1 \pmod p$:

1. **Pair-zero-sum-free lower half-space** $H_p^+ := \{1, 2, \dots, (p-1)/2\} \pmod p$ (asymptotic density **`50%`**): for $x, y \in H_p^+$, $2 \le x + y \le p - 1$, forbidding $x + y \equiv 0 \pmod p$.
2. **Canonical Schur sum-free middle third** $M_p := \{r \in \mathbb{Z}/p\mathbb{Z} : p/3 < r < 2p/3\}$ (density **`33.3%`**): for $x, y \in M_p$, $2p/3 < x + y < 4p/3$, so $(x+y) \bmod p \notin (p/3, 2p/3)$, forbidding $x + y \equiv z \pmod p$. Crucially, $-M_p = M_p$ is negation-symmetric.
3. **Upper-half sum-free & pair-zero-sum-free interval** $U_p := \{r \in \mathbb{Z}/p\mathbb{Z} : p/4 < r < p/2\}$ (density **`25%`**): for $x, y \in U_p$, $p/2 < x + y < p$, simultaneously forbidding $x + y \equiv 0 \pmod p$ AND $x + y \equiv z \pmod p$.
4. **Maximal Olson zero-sum-free interval** $O_p := \{1, 2, \dots, L_p\} \pmod p$ where $L_p := \lfloor (\sqrt{8p+1} - 1)/2 \rfloor$ (density $\Theta(1/\sqrt{p})$).
   - **Lemma 1.0 (Strict Olson Zero-Sum-Freeness for All Primes $p \ge 5$, `[P]`):** For every prime $p \ge 5$, $8p + 1$ is never a perfect square; hence $L_p(L_p + 1)/2 < p$ strictly, so **zero** nonempty subsets of distinct elements of $O_p$ sum to $0 \pmod p$.
   - *Proof:* Suppose $8p + 1 = m^2$. Then $m = 2k + 1$ is odd and $8p = 4k(k+1) \implies 2p = k(k+1)$. Since $p$ is prime, $p \mid k$ or $p \mid (k+1)$, forcing $k \in \{1, 2\}$ and $p \in \{1, 3\}$. Thus for all primes $p \ge 5$, $L_p < (\sqrt{8p+1}-1)/2 \implies L_p(L_p+1)/2 < p$. Every nonempty subset sum of $O_p$ lies in $[1, L_p(L_p+1)/2] \subset [1, p-1]$. $\square$
5. **Bonus — 3-Zero-Sum-Free Lower Third** $T_p := \{1, 2, \dots, \lfloor (p-1)/3 \rfloor\} \pmod p$ (density **`33.3%`**): for $x, y, z \in T_p$, $3 \le x + y + z \le p - 1$, forbidding both $x + y \equiv 0 \pmod p$ and $x + y + z \equiv 0 \pmod p$.

---

### 2.2 The Residue-Quotient Lyapunov Theorem: All-Primes Unconditional Kills on $U_p$, $T_p$, and $O_p$ (`[P]`)

**Theorem 1.1 (Residue-Quotient Lyapunov Theorem & All-Primes Unconditional Kills, `[P]`):**
Let $p \ge 5$ be prime and $S \subseteq \{1, 2, \dots, p-1\}$ be any residue subset that is **wrap-free from below** under `3x+1`, meaning every transition $2^a r' \equiv 3r + 1 \pmod p$ with $r, r' \in S$ and $a \ge 1$ satisfies
$$2^a r' = 3r + 1 + k p \quad \text{with } k \ge 0 \qquad (\text{equivalently } 2^a r' \ge 3r + 1).$$
Define the **residue-quotient potential** $Q_p(x) := x / (x \bmod p)$ for positive integers $x$ with $x \bmod p \in S$. Then along **every** `3x+1` trajectory $x_0, x_1, x_2, \dots$ staying inside $S$:

1. **Monotone Lyapunov Descent:** For every step $t \ge 0$, writing $r_t = x_t \bmod p \in S$ and $2^{a_t} r_{t+1} = 3 r_t + 1 + k_t p$ ($k_t \ge 0$),
   $$Q_p(x_{t+1}) = \frac{x_{t+1}}{r_{t+1}} = \frac{3x_t + 1}{3r_t + 1 + k_t p} \le \frac{3x_t + 1}{3r_t + 1} \le \frac{x_t}{r_t} = Q_p(x_t),$$
   because $\frac{3x+1}{3r+1} \le \frac{x}{r} \iff r \le x$, with **strict inequality** $Q_p(x_{t+1}) < Q_p(x_t)$ whenever $x_t \ge p$ (i.e. $x_t > r_t$) or $k_t \ge 1$.
2. **Global Unconditional Kill of Divergent Orbits ($\Delta = \infty$):** Every `3x+1` orbit staying in $S$ satisfies $x_N \le Q_p(x_0) \cdot r_N \le \frac{\max S}{\min S}\, x_0$ for all $N \ge 0$. **Zero divergent orbits** exist in $S$.
3. **Global Unconditional Kill of High Cycles ($x_{\max} \ge p$):** Along any cycle $x_0 \to \dots \to x_K = x_0$ inside $S$, $Q_p(x_0) = Q_p(x_K) \le \dots \le Q_p(x_0)$ forces equality at every step, hence $x_t = r_t < p$ and $k_t = 0$ for all $t$. Thus **zero nontrivial cycles with $x_{\max} \ge p$** can stay in $S$ (and combining with direct trace of odd $3 \le x < p$ — or Barina $2^{71}$ for all $p \le 2^{71}$ — eliminates all nontrivial cycles!).
4. **Universal Spectral Gap $\mu^*(G_S) > \log_2 3$:** On the residue automaton $G_S$, every edge $r \xrightarrow{a} r'$ satisfies $2^a r' \ge 3r + 1 > 3r$, so the continuous potential $\Phi(r) := -\log_2 r$ satisfies $a + \Phi(r) - \Phi(r') > \log_2 3$ strictly on every edge; hence $\mu^*(G_S) > \log_2 3$ for **every** wrap-free $S$.

**Corollary 1.2 (Three Infinite-Prime Unconditional Kill Families & Extremality, `[P]`):**
The wrap-free condition $2^a r' \ge 3r + 1$ holds unconditionally for:
1. **$T_p = \{1, \dots, \lfloor (p-1)/3 \rfloor\}$ (`33.3%`, 3-zero-sum-free) for ALL primes $p \ge 5$:** since $3r + 1 \le p$ and $2^a r' > 0$, we have $k p = 2^a r' - (3r+1) > -p \implies k \ge 0$.
2. **$O_p = \{1, \dots, L_p\}$ (Olson zero-sum-free) for ALL primes $p \ge 13$ (plus $p = 7, 11$ directly certified $\implies$ ALL primes $p \ge 7$):** for $p \ge 13$, $L_p \le (p-1)/3$ ($3 L_{13} + 1 = 13 = p$, $3 L_p + 1 < p$ for all $p \ge 17$), so $O_p \subseteq T_p$ for $p \ge 17$ and $3r + 1 \le p$ for $p = 13$.
3. **$U_p = (p/4, p/2)$ (`25%`, pair-zero-sum-free AND sum-free) for ALL primes $p \ge 5$:**
   - $a = 1$: $r \le (p-1)/2 \implies 3r + 1 - p \le (p-1)/2 < p/2 < 2 r'$, so $k \le -1$ is impossible ($k = 0$!).
   - $a = 2$: $4r' > p$ and $3r + 1 \le (3p-1)/2$, so $4r' - (3r+1) > -(p-1)/2 > -p \implies k \ge 0$.
   - $a \ge 3$: $2^a r' > 8(p/4) = 2p > (3p-1)/2 \ge 3r + 1 \implies k \ge 1$.
4. **Sharp Interval Extremality (`[P]`):** An open interval $(A, B) \subset (0, p)$ is wrap-free on $a = 1$ iff $2A \ge 3B - p$. Maximizing $B - A \le \min(B, (p-B)/2)$ yields the **unique maximal wrap-free interval** $T_p = (0, p/3]$ (density **`1/3`**), and restricting to sum-free intervals $(A, 2A)$ yields the **unique maximal sum-free wrap-free interval** $U_p = (p/4, p/2)$ (density **`1/4`**).

**Refutation of Naive $\mu^*(U_p) \ge 2$ Extrapolation (`[P]` + `[C]`):**
Across all `166` primes in $[5, 1000]$, every single prime satisfies $\mu^*(U_p) \ge 2$. However, solving the 5-cycle $(1, 2, 2^+, 2, 2)$ (where $2^+$ denotes the single $+p$-wrapped $a = 2$ step) in $U_p$ yields the exact linear Diophantine family $269\, x_0 = 72 p + 431$ plus 4 mod-2/mod-4 integrality conditions. Its first prime realization is **`p = 6521`**, giving the exact wrap-free cycle
$$1747 \xrightarrow{1} 2621 \xrightarrow{2} 1966 \xrightarrow{2^+} 3105 \xrightarrow{2} 2329 \xrightarrow{2} 1747 \subset U_{6521} = [1631, 3260],$$
with $\mu = 9/5 = 1.80000 < 2$ (yet still strictly $> \log_2 3 = 1.58496$, as guaranteed by Theorem 1.1!).

---

### 2.3 Refutation of Wrap-Free $H_p^+$ (`50%`): The Two-Branch Horseshoe, Exact $p = 3^k - 2^k$ Cycles, & Critical Density $q^* = 0.352424$ (`[P]` + `[C]` + `[H]`)

**Theorem 1.3 (Exact Piecewise `a = 1` Horseshoe Map on $H_p^+$ and the $p = 3^k - 2^k$ Family, `[P]`):**
Consider `a = 1` transitions $r' \equiv (3r + 1) \cdot 2^{-1} \pmod p$ inside $H_p^+ = \{1, \dots, (p-1)/2\}$:
1. **Four-Case Exact Partition (Refuting 100% Even-Exit):**
   - Odd $r \in [1, p/3)$: $r' = (3r+1)/2 \in [2, p/2) \subset H_p^+$ (**stays**, strictly increasing by $3/2$).
   - Odd $r \in (p/3, p/2)$: $r' = (3r+1)/2 \in (p/2, 3p/4) \implies$ **exits**.
   - Even $r \in [2, p/3)$: $r' = (3r+1+p)/2 \in (p/2, p) \implies$ **exits**.
   - **Even $r \in (p/3, p/2)$**: $3r + 1 > p$, so $(3r+1+p)/2 > p$ wraps modulo $p$ to
     $$r' = \frac{3r + 1 - p}{2} \in \left(0, \frac{p}{4}\right) \subset H_p^+ \quad \textbf{(stays, wrapping back to the bottom quarter!)}.$$
   Thus the `a = 1` staying density inside $H_p^+$ is $1/3 + 1/6 = \mathbf{1/2}$ of $H_p^+$ ($1/4$ of $\mathbb{Z}/p\mathbb{Z}$), NOT $1/6$, forming a chaotic expanding-and-folding horseshoe.
2. **Exact Closed-Form Pure `a = 1` Cycles for Every Prime $p = 3^k - 2^k$ ($k \ge 2$, `[P]`):**
   For every integer $k \ge 2$ such that $p = 3^k - 2^k$ is prime (e.g., $k = 2, 3, 5, 17, 29, 31$: $p = 5, 19, 211, 129{,}009{,}091, 68{,}629{,}840{,}493{,}971, 617{,}671{,}248{,}800{,}299$), the sequence
   $$x_t := 3^t \cdot 2^{k-1-t} - 1 \qquad (0 \le t \le k-1)$$
   lies strictly inside $H_p^+$ (since $x_{k-1} = 3^{k-1} - 1 < (3^k - 2^k)/2 \iff 2^k - 2 < 3^{k-1}$, valid for all $k \ge 2$) and forms a closed pure `a = 1` cycle ($k - 1$ odd climbs + 1 even wrap at $x_{k-1} = 3^{k-1} - 1 \mapsto (3^k - 2 - p)/2 = 2^{k-1} - 1 = x_0$). Therefore **$\mu^*(H_p^+) = 1$** for every prime $p = 3^k - 2^k$. (In $[5, 500]$, these three primes `p = 5, 19, 211` are the **exact** `3 / 93` primes with $\mu^*(H_p^+) = 1$.)

**Large-Deviations Phase Transition Between $H_p^+$ (`50%`) and $M_p$ (`33.3%`) (`[H]` + `[C]`):**
In a random directed graph on $\delta p$ vertices where each exponent $a \ge 1$ independently produces a staying edge with probability $\delta$, the expected count of length-$K$ cycles with mean weight $\alpha$ scales as $R_\delta(\alpha)^K$ where the saddle-point growth factor is
$$R_\delta(\alpha) = \min_{t > 0} \left(\delta \sum_{a \ge 1} e^{-ta}\right) e^{t\alpha} = \frac{\delta\,\alpha^\alpha}{(\alpha - 1)^{\alpha - 1}}.$$
Setting $R_{q^*}(\log_2 3) = 1$ yields the **exact critical density threshold**
$$q^* := \frac{(\log_2 3 - 1)^{\log_2 3 - 1}}{(\log_2 3)^{\log_2 3}} = \mathbf{0.352424\ldots}$$
- **$H_p^+$ has $\delta = 1/2 > q^*$ (supercritical):** $R_{1/2}(\log_2 3) = 1.4188 > 1$ and $\alpha_c(1/2) = 1.2938 < \log_2 3$. Consequently $H_p^+$ kills **only** finite-size small primes (`15/93` in `[5, 500]`, largest `p = 313`; **`0/144`** in `(500, 1500]`).
- **$M_p$ has $\delta = 1/3 < q^*$ (subcritical):** $R_{1/3}(\log_2 3) = 0.9458 < 1$ and $\alpha_c(1/3) = 1.653 > \log_2 3$, exponentially suppressing random low-mean cycles. Consequently $M_p$ kills **`85/93` (`91.40%`)** in `[5, 500]` and **`69/73` (`94.52%`)** in `(500, 1000]` (**`154/166 = 92.77%`**), pierced only by thin sporadic / Chebotarev rational `3x+1` cycles!

---

### 2.4 Zero-Float Big-Integer Certification Summary ($5 \le p \le 500$) & Gate-0 Sign-Conjugacy Break (`[P]` + `[C]`)

For every killed prime in $[5, 500]$ across all `5` families (`378` certificates total), `p1_zerosum_automata.c` computes exact Tarjan SCC + Karp minimum cycle mean $\mu^* = P/Q$ and global Bellman–Ford integer potential $\Phi : S' \to \mathbb{Z}$, and `p1_certify_zerofp.py` independently reconstructs each graph from scratch in **pure Python big-integer arithmetic (`0` floats)**, verifies `2**P > 3**Q`, verifies $Q \cdot w(u \to v) + \Phi(u) - \Phi(v) \ge P$ on every single one of **`1,177,054` sound core edges**, computes exact $X_{\mathrm{crit}} = \max\{X \ge 1 : (3X+1)^Q \ge X^Q 2^P\}$, and directly traces every odd $3 \le x \le X_{\mathrm{crit}}$ to `1` (`max X_crit = 31`, `15` odd integers, `0` failures, zero Baker/Rhin/Barina).

| Subset $S \subset \mathbb{Z}/p\mathbb{Z}$ | Density | Additive Property | `3x+1` Kills `[5,500]` | Verified Core Edges (`0` floats) | Tightest Kill ($\mu^*$, $p$) | Max $X_{\mathrm{crit}}$ | `3x+1` Kills `(500,1000]` | Gate-0 `3x-1` `[5,500]` | Gate-0 `3x+5` `[5,500]` | Gate-0 `5x+1` `[5,500]` |
|---|---:|---|---:|---:|---|---:|---:|---:|---:|---:|
| **$H_p^+$** (`1..(p-1)/2`) | `50.0%` | Pair-zero-sum-free | **`15 / 93`** (`16.1%`) | `28,608` | `8/5` (`p=167, 313`) | `31` | `0 / 144` *(up to 1500)* | **`0 / 93`** (`93` $\mu^*=1$) | `12 / 93` | `2 / 93` |
| **$M_p$** (`(p/3, 2p/3)`) | `33.3%` | Schur sum-free | **`85 / 93`** (`91.4%`) | `428,787` | `8/5` (`p=383`) | `31` | **`69 / 73`** (`94.5%`) | **`85 / 93`** (`0/93` diff!) | `76 / 93` | `4 / 93` |
| **$U_p$** (`(p/4, p/2)`) | `25.0%` | Pair-ZSF + sum-free | **`93 / 93`** (`100%`, $\forall p\ge 5$) | `251,405` | `2/1` (`p=11`; `9/5` at `6521`) | `1` | **`73 / 73`** (`100%`) | **`91 / 93`** (`p=17,19` surv) | `91 / 93` | `36 / 93` |
| **$O_p$** (`1..L_p`) | $\Theta(1/\sqrt{p})$ | Olson zero-sum-free | **`92 / 93`** (`98.9%`, $\forall p\ge 7$) | `23,193` | `2/1` (`p=7`) | `1` | **`73 / 73`** (`100%`) | **`0 / 93`** (`93` $\mu^*=1$) | `91 / 93` | `88 / 93` |
| **$T_p$** (`1..(p-1)/3`) | `33.3%` | 3-zero-sum-free | **`93 / 93`** (`100%`, $\forall p\ge 5$) | `445,061` | `9/5` (`p=233`) | `2` | **`73 / 73`** (`100%`) | **`0 / 93`** (`93` $\mu^*=1$) | `90 / 93` | `9 / 93` |
| **Total Certified** | — | — | **`378` certs** | **`1,177,054`** | — | **`31`** | — | — | — | — |

**Exact Catalog of All `15` Killed Primes on $H_p^+$ (`3x+1`, `5 <= p <= 1500`):**
`p = 7 (2/1), 11 (7/4), 13 (2/1), 23 (9/5), 37 (2/1), 59 (12/7), 67 (5/3), 73 (12/7), 79 (17/10), 103 (5/3), 109 (13/7), 163 (29/18), 167 (8/5), 241 (13/8), 313 (8/5)`. Zero additional kills in `(313, 1500]`.

**Exact Identification of All `8` Survivors of Schur $M_p$ in `[5, 500]` (`[C]` + `[P]`):**

| Prime $p$ | Exact $\mu^*(M_p)$ | Parity Word $w$ | $D = 2^S - 3^K$ | Rational Cycle Witness $x_0 = B(w)/D \in \mathbb{Q}$ | Mod-$p$ Realization inside $M_p$ |
|---:|---:|---|---:|---|---|
| **`11`** | `3/2` | `(2, 1)` | `-1` | `-7` (exact `3x+1` negative 2-cycle `{-7,-5}`) | `4(2) -> 6(1)` $\subset [4, 7]$ |
| **`13`** | `3/2` | `(1, 2)` | `-1` | `-5` (exact `3x+1` negative 2-cycle `{-7,-5}`) | `8(1) -> 6(2)` $\subset [5, 8]$ |
| **`53`** | `3/2` | `(1, 2, 2, 1)` | `-17` | `-101/17` | `19(1)->29(2)->22(2)->30(1)` |
| **`59`** | `5/4` | `(1, 1, 2, 1)` | `-49` | `-73/49` (shared with `p = 157`!) | `25(1)->38(1)->28(2)->36(1)` |
| **`139`** | `11/7` | `(1, 4, 1, 1, 1, 2, 1)` | **`-139`** ($p \mid D$!) | **Degenerate $p \mid D, B = 8479 = 61 \cdot 139$:** affine translate of negative 7-cycle `{-61,-91,-17,-25,-37,-55,-41}`! | `51(1)->77(4)->84(1)->57(1)->86(1)->60(2)->80(1)` |
| **`157`** | `5/4` | `(1, 1, 1, 2)` | `-49` | `-65/49` (same negative 4-cycle as `p = 59`!) | `98(1)->69(1)->104(1)->78(2)` |
| **`317`** | `7/5` | `(1,2,2,2,1,1,2,1,1,1)` | `-42665` | `-35641/8533` | `len = 10` inside `[106, 211]` |
| **`457`** | `10/7` | `(3, 1, 1, 1, 2, 1, 1)` | `-1163` | `-6689/1163` | `len = 7` inside `[153, 304]` |

**Exact Sign-Conjugacy Theorem (`3x+1` vs `3x-1`, `[P]`):**
1. **100% Break on $H_p^+, O_p, T_p$:** Because $1 \in H_p^+ \cap O_p \cap T_p$ satisfies $3(1) - 1 = 2^1 \cdot 1$, `3x-1` has the weight-1 self-loop $1 \xrightarrow{1} 1$, forcing $\mu^*(H_p^+) = \mu^*(O_p) = \mu^*(T_p) = 1$ for **100% of all primes $p \ge 5$** (`0/93` kills!).
2. **Exact Isomorphism on $M_p$:** Since $-M_p = M_p$, negation $x \mapsto -x \pmod p$ induces an exact weight-preserving graph isomorphism $G_{M_p}^{(3x+1)} \cong G_{M_p}^{(3x-1)}$, certified with **`0/93` $\mu^*$ mismatches** (`85/93` kills for both).
3. **Exact `{5, 7}` Break on $U_p$:** On `3x-1`, the real positive 2-cycle `{5, 7}` lies in $(p/4, p/2)$ iff $14 < p < 20 \iff p \in \{17, 19\}$, producing the **exact two** `3x-1` survivors (`91/93` kills, $\mu^* = 3/2$ at $p = 17, 19$, vs `93/93` for `3x+1`).

---

## 3. Pillar 2 — Exact Davenport, Contiguous-Window, & Erdős–Ginzburg–Ziv (`EGZ`) Stopping Times Along Collatz Orbits

### 3.1 Exact Extremality Theorems: Universal Davenport & Universal Unconditional EGZ Attainment (`[P]` + `[C]` + `[R: Davenport, EGZ 1961]`)

For an odd modulus $m \ge 3$ and orbit $(x_0, x_1, \dots)$ under $T(x) = (3x+1)/2^{v_2(3x+1)}$, define:
- $\tau_{\mathrm{ZS}}(x_0; m) := \min\{L \ge 1 : \exists \emptyset \ne I \subseteq \{0,\dots,L-1\},\ \sum_{i \in I} x_i \equiv 0 \pmod m\} \in [1, m]$ (`[R: D(\mathbb{Z}/m\mathbb{Z}) = m]`),
- $\tau_{\mathrm{contig}}(x_0; m) := \min\{L \ge 1 : \exists 0 \le i \le j < L,\ \sum_{t=i}^j x_t \equiv 0 \pmod m\} \in [1, m]$ ($\tau_{\mathrm{ZS}} \le \tau_{\mathrm{contig}} \le m$),
- $\tau_{\mathrm{EGZ}}(x_0; m) := \min\{L \ge m : \exists I \subseteq \{0,\dots,L-1\},\ |I| = m,\ \sum_{i \in I} x_i \equiv 0 \pmod m\} \in [m, 2m-1]$ (`[R: Erdős–Ginzburg–Ziv 1961]`).

**Theorem 2.1 (Universal Davenport Extremality, `[P]`):**
For **every** odd integer $m \ge 3$ (including $m = 3^k$), the positive odd seed $x_0 = 2^{m-1} m - 1$ satisfies $x_t = 3^t \cdot 2^{m-1-t} m - 1 \equiv -1 \pmod m$ for all $0 \le t \le m - 2$ (with $a_t = 1$ for $0 \le t \le m - 3$). Every nonempty subset of $\{x_0, \dots, x_{m-2}\}$ of size $k \in \{1,\dots,m-1\}$ sums to $-k \not\equiv 0 \pmod m$, proving **$\tau_{\mathrm{ZS}}(x_0; m) = \tau_{\mathrm{contig}}(x_0; m) = m$** (exact Davenport maximum $m - 1$ zero-sum-free iterates). Note that for $m = 3^k$, $x_t \equiv -1 \not\equiv 0 \pmod 3$ for all $t \ge 0$, so the `3 \nmid x_t` post-entry exclusion does not reduce the Davenport maximum.

**Theorem 2.2 (Universal Unconditional EGZ Extremality via `{-5, -7}`-Lift — Refuting $-1 \in \langle 2 \rangle$ Obstruction, `[P]`):**
For **every** odd integer $m \ge 3$ (including all moduli such as $m = 7, 15, 23, 31$ where $-1 \notin \langle 2 \rangle \pmod m$), the explicit positive odd integer
$$x_0 := 8^{m-1} m - 5$$
achieves the **exact Erdős–Ginzburg–Ziv maximum $\tau_{\mathrm{EGZ}}(x_0; m) = 2m - 1$**.
- *Proof:* By induction on $0 \le j \le m - 2$, $x_{2j} = 9^j \cdot 8^{m-1-j} m - 5 \equiv -5 \pmod m$ (odd, since $m-1-j \ge 1$), giving $3x_{2j} + 1 = 2(3 \cdot 9^j \cdot 4 \cdot 8^{m-2-j} m - 7)$ with odd quotient $x_{2j+1} \equiv -7 \pmod m$ ($a_{2j} = 1$), and for $j \le m - 3$, $3x_{2j+1} + 1 = 4(9^{j+1} \cdot 8^{m-2-j} m - 5)$ with odd quotient $x_{2j+2} \equiv -5 \pmod m$ ($a_{2j+1} = 2$). Hence the first $2m - 2$ iterates contain exactly $m - 1$ copies of $-5$ and $m - 1$ copies of $-7 \pmod m$. Every $m$-element subset picks $k \in \{1,\dots,m-1\}$ copies of $-5$ and $m - k$ copies of $-7$, summing to $k(-5) + (m-k)(-7) \equiv 2k \not\equiv 0 \pmod m$ (since $m$ is odd). $\square$

**Theorem 2.3 (Universal Contiguous-Block EGZ Extremality via the $\mathbb{Q}$-Fixed Point `-1/2` & `(-1 <-> +1)` Dichotomy, `[P]`):**
1. **Universal Contiguous-Block Attainment ($\forall$ odd $m \ge 3$):** The rational fixed point $r_2 = -1/2$ of $x \mapsto 3x + 1$ reduces to $r_2 \equiv (m-1)/2 \pmod m$, which is a fixed point of $(3x+1)/2^a \pmod m$ at $a_2 = \operatorname{ord}_m(2)$ and is reached in one step from $r_1 = -1$ at $b = 2$ ($3(-1)+1 = -2 \equiv 4(-1/2) \pmod m$), with $\gcd(r_1 - r_2, m) = \gcd(-1/2, m) = 1$. Since $\gcd(m, 2^{S+1}) = 1$, CRT lifting of the word $w = 1^{m-2} \cdot 2 \cdot (\operatorname{ord}_m(2))^{m-2}$ from $r_0 \equiv -1 \pmod m$ produces an infinite arithmetic progression of positive odd integers $x_0$ realizing the contiguous two-block prefix $((-1)^{m-1}, ((m-1)/2)^{m-1})$ and attaining **$\tau_{\mathrm{EGZ}}(x_0; m) = 2m - 1$** for **every** odd $m \ge 3$.
2. **Sharp `(-1 <-> +1)` Block Dichotomy:** Restricting to the specific two-block transition $(-1)^{m-1} \leftrightarrow (+1)^{m-1}$ requires $2^b(1) \equiv -2 \pmod m \iff 2^{b-1} \equiv -1 \pmod m$, which holds **if and only if $-1 \in \langle 2 \rangle \pmod m$** (verified across all `99/99` odd $m \in [3, 199]$: `47` allow, `52` forbid, `0` mismatches; `p2_extremal_verify.py` directly certified Theorems 2.1–2.3 in pure big-int arithmetic).

---

### 3.2 `50,000`-Orbit Stopping-Time Census, Zero-Residual Markov Closure, & $\operatorname{ord}_p(q/2)$ EGZ Mixing Law (`[C]` + `[P]`)

Using `p2_davenport_egz.c` (`50,000` deterministic independent `60`-bit odd seeds in $[2^{59}, 2^{60})$, overflow-free 256-bit arithmetic, exact bitmask DP across all `4` maps `3x+1, 3x-1, 3x+5, 5x+1` and `8` moduli $m \in \{5, 7, 9, 11, 13, 15, 17, 19\}$):

#### Table 2A — `3x+1` Exact Means & Z-Scores vs i.i.d. Uniform and vs Exact 1-Step Geometric Syracuse Markov Kernel ($N = 50{,}000$)

| $m$ | $\operatorname{ord}_m(3/2)$ | $\mathbb{E}[\tau_{\mathrm{ZS}}]$ (`z_iid`) | $\mathbb{E}[\tau_{\mathrm{contig}}]$ (`z_iid`) | $\mathbb{E}[\tau_{\mathrm{EGZ}}]$ (`z_iid`) | Obs Max `ZS`/`EGZ` | `z_MK` from $x_0$ (`ZS, CG, EGZ`) | `z_MK` Stationary $x_1$ (`ZS, CG, EGZ`) |
|---:|---:|---:|---:|---:|---:|---|---|
| **`5`** | `2` (short) | `2.5452` (`+19.20`) | `2.6467` (`+17.88`) | `6.3278` (**`+39.10`**) | `5/5`, `9/9` | `(-1.19, -1.14, +1.81)` | `(-0.89, -0.65, +0.75)` |
| **`7`** | `6` (prim.) | `2.8934` (`+13.88`) | `3.1208` (`+11.51`) | `8.0552` (**`-23.50`**) | `7/7`, `13/13` | `(-0.28, -0.03, +0.34)` | `(-0.47, -0.00, +0.64)` |
| **`9`** | `6` ($3 \mid m$) | `3.3911` (`+39.42`) | `3.9517` (`+45.86`) | `10.4512` (**`+52.57`**) | `9/9`, `14/17` | `(+1.11, +0.51, -0.69)` | `(-1.08, -1.64, +1.25)` |
| **`11`** | `10` (prim.) | `3.3178` (`-2.18`) | `3.7645` (`-7.72`) | `12.2167` (**`-4.25`**) | `11/11`, `18/21` | `(+0.18, +0.56, +1.05)` | `(+0.58, +0.44, +1.58)` |
| **`13`** | `4` (short) | `3.4830` (`-5.37`) | `3.9903` (`-17.29`) | `14.2625` (**`+2.96`**) | `13/13`, `19/25` | `(-0.37, -0.90, +0.43)` | `(-1.40, -1.27, +0.83)` |
| **`15`** | `4` ($3 \mid m$) | `4.1324` (`+48.35`) | `5.5763` (**`+69.61`**) | `16.4504` (`+45.79`) | `15/15`, `21/29` | `(+1.03, +1.75, +2.36)` | `(-1.15, +1.95, +0.34)` |
| **`17`** | `16` (prim.) | `3.8845` (`-0.46`) | `4.6660` (`-13.66`) | `18.2758` (**`-1.07`**) | `13/17`, `22/33` | `(-1.48, -1.00, -0.79)` | `(-0.43, +0.03, +0.48)` |
| **`19`** | `3` (tiny!) | `4.0745` (`+5.11`) | `5.2157` (`+3.94`) | `20.3364` (**`+13.89`**) | `15/19`, `23/37` | `(-1.78, -2.00, +0.47)` | `(+0.19, +0.68, -1.18)` |

#### Table 2B — Gate-0 Cross-Map Comparison (`z_iid` Across `3x+1`, `3x-1`, `3x+5`, `5x+1`) & Out-of-Sample $\operatorname{ord}_p(5/2)$ Verification

| $m$ | `3x+1` (`ZS / EGZ`) | `3x-1` (`ZS / EGZ`) | `3x+5` (`ZS / EGZ`) | `5x+1` (`ZS / EGZ`) | $\operatorname{ord}_p(3/2)$ vs $\operatorname{ord}_p(5/2)$ |
|---:|---:|---:|---:|---:|---|
| **`5`** | `+19.20 / +39.10` | `+19.66 / +38.05` | **`-31.42`** / `+13.27` (`5 \mid d`!) | `+39.04 / +38.35` (`5 \mid q`!) | `2` vs degenerate |
| **`7`** | `+13.88 / -23.50` | `+13.69 / -24.05` | `+13.75 / -22.91` | `+43.60 / `**`+38.62`** | **`6` (prim.) vs `2` (short!)** |
| **`9`** | `+39.42 / +52.57` | `+39.95 / +51.90` | `+38.81 / +55.03` | `-7.82 / -35.64` (`3 \nmid q`!) | $3 \mid q$ vs $3 \nmid q$ |
| **`11`** | `-2.18 / -4.25` | `-3.81 / -3.66` | `-2.05 / -4.20` | `+2.76 / `**`-2.06`** | **`10` (prim.) vs `10` (prim.)** |
| **`13`** | `-5.37 / +2.96` | `-4.36 / +3.88` | `-4.53 / +3.34` | `+8.48 / `**`+16.58`** | **`4` (short) vs `3` (tiny!)** |
| **`15`** | `+48.35 / +45.79` | `+47.97 / +46.10` | **`-29.52`** / `+29.65` (`5 \mid d`!) | `+24.25 / +26.82` | `5 \mid d` absorbs `0 mod 5` |
| **`17`** | `-0.46 / -1.07` | `-1.55 / -1.20` | `+1.26 / -0.57` | `-8.46 / `**`-5.76`** | **`16` (prim.) vs `16` (prim.)** |
| **`19`** | `+5.11 / +13.89` | `+6.38 / +13.30` | `+5.67 / +13.93` | `-3.42 / `**`-0.11`** | **`3` (tiny!) vs `18` (prim.)** |

**Four Exact Mechanistic Laws Extracted from Pillar 2 (`[P]` + `[C]`):**
1. **Complete Zero-Residual Markov Reduction:** Every massive `3x+1` deviation from i.i.d. uniform (up to `+69.61\sigma`) collapses to pure sampling noise (`24/24` cells `|z_MK| <= 2.36` at $x_0$, `24/24` cells `|z_MK| <= 1.95` at stationary $x_1$) under the 1-step Geometric Syracuse Markov kernel $P_m(u \to v)$. For $3 \mid m$ ($m = 9, 15$), stationary post-entry orbits require the exact non-uniform stationary mod-3 measure $P(x_1 \equiv 2 \bmod 3) = \frac{1/2}{1 - 1/4} = 2/3$ vs $P(x_1 \equiv 1 \bmod 3) = 1/3$ (omitting this produces a spurious `+7.53\sigma` residual at $m = 9$, which drops immediately to `-1.08\sigma` once the exact 1-step stationary burn-in is applied).
2. **Exact Mod-5 Transition Mechanism:** On $m = 5$ (`ord_5(2) = 4`, denominator `15`), `P(4 -> 4) = 8/15 = 53.3%` (sticky `-1`), `P(1 -> 2) = P(2 -> 1) = 8/15` (sticky 2-cycle), and `P(u -> 0) = 1` uniquely at $u = 3$ and `0` everywhere else — simultaneously delaying both $\tau_{\mathrm{ZS}}$ (`+19.20\sigma`) and $\tau_{\mathrm{EGZ}}$ (`+39.10\sigma`).
3. **Exact Negation & $d$-Scaling Invariance (`[P]`):** Because $\sum (-x_i) \equiv 0 \iff \sum x_i \equiv 0$ and $\sum (d x_i) \equiv 0 \iff \sum x_i \equiv 0 \pmod m$ whenever $\gcd(d, m) = 1$, `3x-1` has identical stopping-time laws to `3x+1` for **all** $m$, and `3x+5` is identical for all $5 \nmid m$ — while at $m = 5, 15$ ($5 \mid d$), $0 \pmod 5$ becomes an absorbing fixed point, violently flipping `z_iid` from `+19.20\sigma` to `-31.42\sigma` ($m = 5$) and `+69.61\sigma` to `-47.93\sigma` ($m = 15$ CG).
4. **The $\operatorname{ord}_p(q/2)$ EGZ Mixing Law (`11 / 11` Out-of-Sample Sign Match):** On the dominant $a = 1$ branch $x \mapsto \frac{q}{2} x + \frac{d}{2} \pmod p$, non-fixed orbits have cycle length $\operatorname{ord}_p(q/2)$. When $q/2$ is a primitive root mod $p$ (`3x+1`: $p = 7, 11, 17$; `5x+1`: $p = 11, 17, 19$), `a = 1` steps spread rapidly across distinct residues, accelerating $\tau_{\mathrm{EGZ}}$ (`z < 0`, up to `-23.50\sigma` at $p = 7$). When $\operatorname{ord}_p(q/2)$ is small (`3x+1`: $p = 5$ [`ord=2`], $13$ [`4`], $19$ [`3`]; `5x+1`: $p = 7$ [`2`], $13$ [`3`]), orbits get trapped in low-cardinality `a = 1` cosets (the exact inverse-EGZ valleys!), delaying $\tau_{\mathrm{EGZ}}$ (`z > 0`, up to `+39.10\sigma` and `+38.62\sigma`).

---

## 4. Pillar 3 — Complete `404`-Cycle (`5,943` Nodes) + `3` `5x+1`-Cycle Zero-Sum, Sum-Free, & Integer-Mean Atlas (`[C]` + `[P]`)

Enumerating all primitive nontrivial ($K \ge 2$) positive cycles of $3x \pm d$ ($1 \le |d| \le 299$, $\gcd(d, 6) = 1$, $x_{\min} < 200{,}000$) in `p3_404_cycles_atlas.c` reproduces the exact canonical catalog of **`404` cycles (`5,943` odd nodes, max node `2,277,097`, max length $K = 89$)** alongside the **`3` primitive `5x+1` cycles** (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`).

### 4.1 Gate-0 Audit Against All Pillar-1 Certified `3x+1` Kills ($5 \le p \le 500$) (`[C]`)

| Pillar-1 `3x+1`-Killed Family | Killed Primes (`5..500`) | Unique `404`-Cycle Hits (all / $p \nmid d$) | Total `(C, p)` Pairs (all / $p \nmid d$) | `3x-1` (`d=-1`) Pairs | `5x+1` Hits (`pairs`) | Explicit Gate-0 Witness |
|---|---:|---:|---:|---:|---:|---|
| **$H_p^+$** (`50%`) | `15` | **`88 / 404`** (`87`) | `329` (`326`) | `14` | **`3 / 3`** (`28`) | `3x-1 {5, 7}` at `p = 23` |
| **$M_p$** (`33.3%`) | `85` | **`35 / 404`** (`34`) | `70` (`67`) | **`0`** *(forced by $-M_p = M_p$!)* | **`2 / 3`** (`3`) | `3x+5` ($K=3$) at `p = 61` |
| **$U_p$** (`25%`) | `93` | **`20 / 404`** (`19`) | `53` (`52`) | **`2`** *(`{5,7}` at `p=17,19`!)* | `0 / 3` (`0`) | `3x-1 {5, 7}` at `p = 17, 19` |
| **$O_p$** (Olson) | `92` | **`32 / 404`** (`32`) | `660` (`659`) | `86` | **`2 / 3`** (`93`) | `3x-1 {5, 7}` at `p = 29` |
| **$T_p$** (`33.3%`) | `93` | **`84 / 404`** (`84`) | `2,417` (`2,415`) | `124` | **`3 / 3`** (`198`) | `3x-1 {5, 7}` at `p = 23` |

Every single Pillar-1 family passes Gate-0 non-vacuity cleanly, and the `0` `3x-1` hits on $M_p$ plus the exact `2` `3x-1` hits on $U_p$ (`p = 17, 19`) independently confirm our sign-conjugacy theorems.

### 4.2 Exact Integer-Mean Atlas & The Odd-Parity Doubling Law (`[P]` + `[C]`)

**Theorem 3.1 (Odd-Parity Doubling Law for Cycle Integer Means, `[P]`):**
Let $C = \{x_0, \dots, x_{K-1}\}$ be any set of $K$ odd integers ($x_t = 2y_t + 1$).
- If $K = 2m$ is **even**, then $\sum_{t=0}^{2m-1} x_t = 2(\sum y_t + m)$ is automatically divisible by `2`, so $K \mid \sum x_t \iff m \mid \sum y_t$, which doubles the uniform random expectation from $1/K$ to **`2/K`** (and equals **`1` deterministically at $K = 2$**!).
- If $K$ is **odd**, $K \mid \sum x_t$ retains uniform expectation `1/K`.

**Exact `404`-Cycle + `5x+1` Census (`[C]`):**
- **`404` primitive `3x ± d` cycles:** exactly **`89 / 404` (`22.03%`)** have an exact integer arithmetic mean $\bar x = \frac{1}{K}\sum x_t \in \mathbb{Z}$ (longest: `3x+275`, $K = 50$, $x_{\min} = 1$, $\bar x = 561$).
  - **Naive `1/K` expectation:** `53.576` (`sd = 6.474`) $\implies$ spurious **`z = +5.47\sigma`** anomaly!
  - **Parity-exact expectation (`1/K` odd, `2/K` even):** `85.538` (`sd = 7.229`) $\implies$ **`z = +0.48\sigma` (ZERO RESIDUAL — forensic kill of the `+5.47\sigma` illusion!)**.
  - **Parity split:** Odd $K$ (`149` cycles): `27` obs vs `21.615` exp (`z = +1.30`); Even $K$ (`255` cycles): `62` obs vs `63.924` exp (`z = -0.32`, including **`14 / 14 = 100%`** at $K = 2$!).
- **`3` primitive `5x+1` cycles:** **`3 / 3` (`100%`)** have exact integer arithmetic means: `{1, 3}` ($\bar x = 2$), `{13, 33, 83}` ($\bar x = 43$), and `{17, 43, 27}` ($\bar x = 29$).

### 4.3 Odd 3-Sum-Freeness, Exact $p_{\mathrm{ZSF}}(C)$ Atlas, & Sub-Olson Davenport Multiset Collapse (`[C]` + `[P]`)

1. **Odd 3-Sum-Freeness ($x_i + x_j + x_k \ne x_\ell$ in $\mathbb{Z}$):** Because all cycle nodes are odd, every cycle is trivially 2-sum-free. For odd 3-sums: **`229 / 404` (`56.68%`)** are **weakly 3-sum-free** ($i \le j \le k$, max $K = 43$) and **`247 / 404` (`61.14%`)** are **strictly 3-sum-free** ($i < j < k$, max $K = 43$). On `5x+1`: `2/3` weak (`{1, 3}` has `1+1+1 = 3`), `3/3` strict.
2. **Small-Prime Subset Zero-Sum-Free Counts (out of `404`):** `p=3: 8`, `p=5: 11`, `p=7: 22`, `p=11: 29`, `p=13: 27`, `p=17: 41`, `p=19: 41`, `p=23: 53`, `p=29: 47`, `p=31: 57`, `p=37: 63`, `p=41: 62`, `p=43: 74`, `p=47: 67`.
3. **Exact Smallest Zero-Sum-Free Prime $p_{\mathrm{ZSF}}(C)$ Across All `404` Cycles (`p3_404_cycles_atlas.c`, exact integer subset-sum bitset):**

| Cycle Length $K$ | Count | $p_{\mathrm{ZSF}} \le \sum C$ | $p_{\mathrm{ZSF}}$ Range | Mean $p_{\mathrm{ZSF}} / \sum C$ | Mean $p_{\mathrm{ZSF}} / \frac{K(K+1)}{2}$ |
|---|---:|---:|---|---:|---:|
| $K = 2$ | `14` | `13` (`92.9%`) | `[3, 11]` | `0.2783` | `1.62` |
| $3 \le K \le 4$ | `44` | `44` (`100%`) | `[5, 29]` | `0.0567` | `1.54` |
| $5 \le K \le 7$ | `111` | `111` (`100%`) | `[7, 131]` | `0.0295` | `2.13` |
| $8 \le K \le 12$ | `74` | `74` (`100%`) | `[19, 1709]` | `0.1386` | `7.95` |
| $13 \le K \le 20$ | `80` | `80` (`100%`) | `[1279, 77611]` | `0.5172` | `80.45` |
| $21 \le K \le 89$ | `81` | `81` (`100%`) | `[3257, 15093191]` | `0.9406` | `827.39` |

- **Near-Universal Sub-Sum Bound (`403 / 404 = 99.75%`):** Only **one** cycle out of `404` has $p_{\mathrm{ZSF}}(C) > \sum C$ — the `K = 2` cycle **`3x+17: {1, 5}`** ($\sum = 6$, $p_{\mathrm{ZSF}} = 7$). Even for massive cycles (`3x+29`, $K = 41$, $\sum = 15{,}419{,}989$, $p_{\mathrm{ZSF}} = 15{,}093{,}191$), exponentially skewed Collatz node sizes leave large subset-sum gaps just below $\sum C$ containing primes!
- **Sub-Olson Davenport Multiset Collapse (`29 / 404` cycles satisfy $p_{\mathrm{ZSF}}(C) \le K(K+1)/2$):** While distinct elements in $\mathbb{Z}/p\mathbb{Z}$ obey the Olson/Balandraud threshold $p > K(K+1)/2$, long $a = 1$ climbs in $3x + d$ cycles hug the **sticky fixed point $x_t \equiv -d \pmod p$**, collapsing $K$ distinct integers onto a Davenport-extremal multiset mod $p$!
  - Sharpest record: **`3x-139` ($K = 7, x_{\min} = 2251, \sum = 50{,}773$)** has **$p_{\mathrm{ZSF}} = 11 = 0.3929 \times \frac{7 \cdot 8}{2}$**, with nodes mod `11` collapsing to **`{10, 7, 7, 7, 7, 7, 7}`** (`6` consecutive copies of $-d = 139 \equiv 7 \pmod{11}$!).
  - Length-8 record: **`3x+233` ($K = 8, x_{\min} = 983$)** has **$p_{\mathrm{ZSF}} = 19 \le 36$**, with nodes mod `19` collapsing to **`{14, 14, 14, 14, 14, 14, 7, 16}`** (`6` consecutive copies of $-233 \equiv 14 \pmod{19}$!).

---

## 5. Pillar 4 — Honest Global Zero-Sum & Haar-Pinning Barrier (`[P]` + `[H]`)

Despite delivering **all-primes unconditional positive-density kills** (`33.3%` on $T_p$, `25%` on $U_p$, $\Theta(1/\sqrt{p})$ on $O_p$, and `92.8%`-prime `33.3%`-density kills on $M_p$), modular zero-sum-free and sum-free filters face a sharp, rigorous **Global Haar-Pinning Barrier** (`[P]` + `[H]`):

1. **Exponential Haar Survival Decay (`[P]` + `[H]`):** For any fixed prime $p \ge 5$ and any zero-sum-free or sum-free subset $S \subset \mathbb{Z}/p\mathbb{Z}$ of density $\delta = |S|/p \le 1/2$, the exact 1-step Geometric Syracuse Markov chain on $\mathbb{Z}/p\mathbb{Z}$ is irreducible and aperiodic with uniform stationary measure $\pi(r) = 1/p$ (for $p \ge 5$). Consequently, the probability that a generic bulk `3x+1` orbit remains inside $S$ for $N$ consecutive steps decays exponentially as $\lambda_1(P_p|_S)^N \approx \delta^N \to 0$.
2. **Zero-Sum Stopping Inevitability on Bulk Orbits (`[P]`):** By the Davenport constant $D(\mathbb{Z}/p\mathbb{Z}) = p$ and the Erdős–Ginzburg–Ziv theorem ($2p - 1$), **every** `3x+1` orbit of length $\ge p$ automatically contains a nonempty zero-sum subsequence mod $p$, and by Pillar 2's census, generic orbits hit zero-sums in $O(\sqrt{p})$ steps ($\tau_{\mathrm{ZS}} \approx 4.07$ at $p = 19$) and exit $U_p, T_p, M_p$ within $O(1)$ steps.
3. **No Finite-Union Escape (`[H]`):** Even intersecting or taking finite unions over finitely many primes $p_1, \dots, p_r$, every modular zero-sum-free / sum-free filter constrains only a measure-zero subset of the $2$-adic / adelic trajectory space; generic putative high cycles or divergent orbits mix across $\mathbb{Z}/p\mathbb{Z}$ and thus bypass all finite-modulus zero-sum-free barriers simultaneously. Closing the full Collatz Conjecture requires non-modular global Diophantine rigidity beyond finite-residue zero-sum avoidance (**Elimination Filter Test `316` verdict: sharp structural + infinite-prime partial kills achieved; global barrier cleanly isolated**).

---

## 6. Reproducibility & Verification Table

All source files and the automated verification driver `replay.sh` pass cleanly with zero warnings, zero errors, and strict resource limits:

| Stage | Artifact | Build / Runtime Command | Limit & Status | Key Verified Output |
|---|---|---|---|---|
| **1** | `p1_zerosum_automata.c` | `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` | `ulimit -v 240000`, `timeout 12s` — **PASS (`4.4 s`)** | `378` `3x+1` certs (`H+ 15/93`, `M 85/93`, `U 93/93`, `O 92/93`, `T 93/93`); Gate-0 `3x-1`/`3x+5`/`5x+1`; ext `501..1500` |
| **2** | `p1_certify_zerofp.py` | `python3 p1_certify_zerofp.py` | `ulimit -v 240000`, `timeout 12s` — **PASS (`1.1 s`)** | `378/378` zero-float big-int certs (`1,177,054` core edges, `max X_crit=31`, `0` fails); `719,641` Lyapunov edges (`0` fails); `3^k-2^k` & `U_{6521}` |
| **3** | `p2_extremal_verify.py` | `python3 p2_extremal_verify.py` | `ulimit -v 240000`, `timeout 12s` — **PASS (`0.03 s`)** | Davenport `m=3..25`, `{-5,-7}`-lift EGZ `m=3..19`, CRT block `(-1)->(-1/2)` `m=3..15`, `(-1<->+1)` dichotomy `99/99` |
| **4** | `p2_davenport_egz.c` | `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` | `ulimit -v 240000`, `timeout 12s` — **PASS (`1.8 s`)** | `50,000` 60-bit orbits $\times$ `4` maps $\times$ `8` moduli; `24/24` zero-residual Markov closure (`x_0` & stationary `x_1`); `11/11` $\operatorname{ord}_p(q/2)$ law |
| **5** | `p3_404_cycles_atlas.c` | `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` | `ulimit -v 240000`, `timeout 12s` — **PASS (`0.43 s`)** | Exact `404` cycles (`5,943` nodes, max `2,277,097`) + `3` `5x+1`; Gate-0 hits; `89/404` int-mean (`z=+5.47 -> +0.48`); `p_ZSF` & `29/404` sub-Olson collapse |
| **All** | `replay.sh` | `bash replay.sh` | Total wall-clock **`8.43 s`**, **EXIT `0`** | `0` warnings, `0` errors, `100%` assertions passed |

---

## Part II — Continent 290 (Test 317 — 290 Continents Milestone): $q$-Analogs $[x_t]_q$, Gaussian Binomials $\binom{x_{t+1}}{x_t}_q$, & Cyclotomic Quantum-Integer Rigidity

# Wave 156A-B — Continent 290 (Elimination Filter Test 317 — 290 Continents Milestone): $q$-Analogs $[x_t]_q$, Exact Quantum-Integer Collatz Identity, Gaussian Binomial Coefficients $\binom{x_{t+1}}{x_t}_q$, Exact $q$-Lucas & $q$-Legendre–Kummer Valuations ($q \in \{-1, 2, 3, 5\}$), & Cyclotomic Quantum-Integer Rigidity

**Program Status:** Continent 290 / Elimination Filter Test 317 (`290 Continents Milestone`). Prior-art orthogonality: `100%` virgin $q$-analog / Gaussian-binomial / quantum-integer territory (`0` prior entries in `STATUS.md`), extending Continent `C258`'s ordinary Kummer–Lucas step-binomial carry theory into the full quantum-integer $q$-deformed regime.

**Verification Status:** Independently replay-verified across a 4-pillar C11 + pure-Python suite (`p1_qint_identity_and_primes.py`, `p2_q_binom_and_karp.py`, `p3_scaling_and_wieferich.c`, `p4_404_cycles_q_atlas.c`, `replay.sh`). Both C11 binaries compile under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` with `0` warnings and `0` errors; every individual binary and Python script runs cleanly under `(ulimit -v 240000 && timeout 12s ...)`; full `replay.sh` completes in `11.36 s` (`exit 0`, `0` verification errors across all assertions).

**Epistemic Tagging:** `[P]` proved mathematically; `[C]` exact/certified computation; `[R: ...]` external theorem; `[H]` heuristic or structural barrier.

---

## Executive Summary

| # | Theorem / Discovery | Status | Headline Result |
|---:|---|---|---|
| **1** | **Exact Quantum-Integer Step Identity & Disjoint Cyclotomic Factorization** | `[P]`+`[C]` | Every odd step $3x_t + 1 = 2^{a_t} x_{t+1}$ lifts identically in $\mathbb{Z}[q]$ to $1 + q[3]_q[x_t]_{q^3} = [3x_t+1]_q = [2^{a_t}]_q[x_{t+1}]_{q^{2^{a_t}}} = [x_{t+1}]_q \prod_{j=0}^{a_t-1}(1+q^{2^j x_{t+1}})$ with $\gcd_{\mathbb{Z}[q]}([x_t]_q, [x_{t+1}]_q) = 1$ and $\gcd_{\mathbb{Z}}([x_t]_q, [x_{t+1}]_q) = 1$ for all $q \notin \{0, 1\}$ (`0` symbolic/numerical errors across `100` steps & `5` bases). |
| **2** | **Three-Way Prime Partition & Quadratic Reciprocity Entanglement Anomaly** | `[P]`+`[C]`+`[R: Hasse 1966]` | Odd primes $p \nmid q(q-1)$ partition into **Class A** ($2 \mid e_p(q)$: `0%` hit on odd $x$), **Class B** ($e_p(q)$ odd, $3 \mid e_p(q)$: `0%` hit on $t \ge 1$ for $3x+1$), and **Class C** (odd, $3 \nmid e_p(q)$: 1-line pure-divisibility kill). **Surprise (`[P]`):** Because $\mathbb{Q}(\sqrt{3}) \subset \mathbb{Q}(\zeta_{12})$ forces $\left(\frac{3}{p}\right) = -1$ on $p \equiv 7 \pmod{12}$, Class B density at $q = 3$ drops by an **exact factor of $2$** to **`1/16 = 6.25%`** (empirical `6.41%`) vs. **`1/8 = 12.50%`** at $q = 5$ (`12.47%`) and **`7/64 = 10.94%`** at $q = 2$ (`10.62%`). Total $(A+B)$ blocked densities: `157/192` (`81.77%`, $q=2$), `35/48` (`72.92%`, $q=3$), `19/24` (`79.17%`, $q=5$). |
| **3** | **Quantum Quotient $Q_q(x_t)$ Exact LTE Duality Laws** | `[P]`+`[C]` | For $Q_q(x_t) = [3x_t+1]_q/[x_{t+1}]_q$: on `3x+1`, $v_3(Q_2(x_t)) = 1 + v_3(x_{t+1}) \equiv 1$ identically (vs. `334/1,000` steps with $v_3 > 1$ on `5x+1`), $v_2(Q_3(x_t)) = a_t + 1$, $v_2(Q_5(x_t)) = a_t$, $v_5(Q_2(x_t)) = \mathbf{1}_{a_t \ge 2}(1+v_5(x_{t+1}))$, and Class A/B/C obey an exact divisor duality (`0 / 50,000` errors). |
| **4** | **Universal Odd-$q$ $2$-Adic Isometry & Universal $3 \nmid G_q(x_t)$ Exclusion** | `[P]`+`[C]` | For **every odd integer $q$** ($q \in \{\dots, -1, 1, 3, 5, \dots\}$) and odd $N \ge K \ge 1$, $v_2\binom{N}{K}_q \equiv v_2\binom{N}{K}$ identically (`0 / 50,000` + `0 / 5,951` cycle-edge errors), inheriting `C258`'s forbidden gap $v_2 \notin \{0, 2\}$ and $v_2 \le 3$ kill verbatim. At $p = 3$, every $q \equiv 2 \pmod 3$ ($q = -1, 2, 5, \dots$) collapses identically to $v_3\binom{3m+2}{2m+1}$; we classify $v_3(G_{-1}) = 0$ into **Family I** ($4\cdot 3^b - 1$) $\cup$ **Family II** ($2(3^a+3^b)-1$), proving an **unconditional kill via a Dual Mod-27 Obstruction** ($\mu^* \ge 8/5$, `2^8 = 256 > 243 = 3^5`). Combined with `C258`, pure $3 \nmid G_q(x_t)$ is unconditionally killed for **every $q \in \mathbb{Z} \setminus 3\mathbb{Z}$**. |
| **5** | **Epistemic Refutation & Exact Correction of $q$-Legendre–Kummer** | `[P]`+`[C]`+`[R: Olive 1965, Désarménien 1983]` | Direct verification against exact big-integer Gaussian binomials **refuted** the naive form $\mathbf{1}_{N_0 < K_0} v_p(q^e-1) + c_p(K_1, N_1-K_1-\mathbf{1}_{N_0 < K_0})$ (`1,735 / 119,280` errors, first at $q=2, p=3, N=6, K=1$: $v_3([6]_2) = 2$ vs. naive `1`). Proving the missing factor $\frac{N_1!}{K_1!(N_1-K_1-1)!} = (N_1-K_1)\binom{N_1}{K_1}$ yields the exact law $v_p\binom{N}{K}_q = c_p(K_1, N_1-K_1) + \mathbf{1}_{N_0 < K_0}(v_p(q^e-1) + v_p(N_1-K_1))$ (**`0 / 119,280` errors** across $q \in \{2,3,5\}, N \le 70$, all `16` primes $p \le 53$). |
| **6** | **Complete All-$e$ Jump-Locus Classification & `-1` Trap-Excision Pure $p \nmid G_q$ Kills** | `[P]`+`[C]` | **Jump-Locus Theorem (`[P]`):** Across **all $e \ge 2$ to $\infty$**, the mod-$e$ $q$-Lucas jump locus $N_0 < K_0$ (all-step and upward-only) has zero-float $\mu^*(e) > \log_2 3$ **iff $e \in \{2, 3, 5, 6\}$** (`9` `(q,p)` pairs in $p \le 101$); every $e \in \{4\} \cup [7, \infty)$ is obstructed by the negative Collatz cycle $\{-5, -7\}$ (`3/2 < log_2 3`). By exact negation duality, strict order lock $N_0 > K_0$ kills **`24/59`** moduli (`36` `(q,p)` pairs). **Trap-Excision Theorem (`[P]`):** For every **$4 \mid e$**, $x_t \equiv e-1 \pmod e$ is an inescapable positive-orbit trap under $N_0 \ge K_0$; excising $r = e - 1$ unconditionally kills **pure $p \nmid G_q(x_t)$** with **zero floats** (`X_0 <= 31`, zero Baker/Barina) for **`10/25`** upward-only and **`17/25`** all-step multiples of `4` $\le 100$ (**`17` upward-only / `22` all-step `(q, p)` pairs** in $5 \le p \le 101$, led by $e = 4$: zero upward steps possible for $5 \nmid G_2, 5 \nmid G_3, 13 \nmid G_5$!). |
| **7** | **Universal $\kappa_{p,q} = 1/2$, Exact $O(1)$ Offset $\Delta_{p,q}$, & Wieferich Jump** | `[P]`+`[C]` | Proves $\kappa_{p,q} \equiv 1/2$ universally with exact $O(1)$ offset $\Delta_{p,q} = \mathbb{P}_{\mathrm{Haar}}(N_0 < K_0)(v_p(q^e-1) + \frac{1}{p-1})$ (verified across `200,000` steps $\times$ `4` maps $\times$ `8` `(q,p)` pairs to `±0.003`). At the **Wieferich pair $(q=3, p=11)$** ($3^5 - 1 = 2 \cdot 11^2$, $v_{11} = 2$), $\Delta_{11,3} = \frac{21}{25} = 0.8400$ (emp. `0.8374` at 60-bit, `0.8409` at 110-bit) vs. non-Wieferich $(q=5, p=11)$'s $\frac{11}{25} = 0.4400$ (emp. `0.4386`), with exact finite-size variance excess `+0.0244`. |
| **8** | **Complete `404`-Cycle (`5,943` Nodes) + `3` `5x+1` Atlas & Honest Barrier** | `[C]`+`[P]`+`[H]` | Recovers exact `404` `3x ± d` cycles (`5,943` edges) + `3` `5x+1` cycles (`8` edges): **`0 / 5,943`** Class A/B hits on `3x ± d` vs. **`3 / 3` (`100%`)** Class B hits on `5x+1`; `16/404` pure $v_3(G_{-1})=0$ (`1/3` `5x+1`); `20/404` pure $5 \nmid G_2$ (`3x-1 {5,7}`); `47/404` pure $73 \nmid G_3$ (`3/3` `5x+1`); `1,431/3,461` Wieferich jumps (`0` with $v_{11} < 2$). **Verdict (`[H]`):** $q$-analog / Gaussian-binomial divisibility factors cleanly into mod-$e$ locks + base-$p$ Kummer carries, both Haar-neutral on generic orbits. |

---

## Pillar 1 — Exact Quantum-Integer Collatz Identity & Cyclotomic Divisibility of $[x_t]_q$

### 1.1 Exact Quantum-Integer Step Identity & Disjoint Cyclotomic Factorization `[P][C]`

Define the $q$-integer $[n]_q := (q^n - 1)/(q - 1) = \sum_{j=0}^{n-1} q^j = \prod_{d \mid n,\, d > 1} \Phi_d(q) \in \mathbb{Z}[q]$ for $n \ge 1$ ($[0]_q = 0, [1]_q = 1$).

**Theorem 1.1 (Exact Quantum-Integer Collatz Identity & Cyclotomic Disjointness) `[P]`:**
Let $x_t \ge 1$ be odd and let $q_0 x_t + d = 2^{a_t} x_{t+1}$ ($q_0, d \ge 1$ odd, $a_t = v_2(q_0 x_t + d) \ge 1$, $x_{t+1}$ odd). Then in the polynomial ring $\mathbb{Z}[q]$:
1. **Exact Lift:**
   $$[d]_q + q^d\,[q_0]_q\,[x_t]_{q^{q_0}} \;=\; [q_0 x_t + d]_q \;=\; [2^{a_t}]_q\,[x_{t+1}]_{q^{2^{a_t}}} \;=\; [x_{t+1}]_q \prod_{j=0}^{a_t - 1}\bigl(1 + q^{2^j x_{t+1}}\bigr).$$
   In particular, for `3x+1` ($q_0 = 3, d = 1$):
   $$1 + q\,[3]_q\,[x_t]_{q^3} \;=\; [3 x_t + 1]_q \;=\; [2^{a_t}]_q\,[x_{t+1}]_{q^{2^{a_t}}} \;=\; [x_{t+1}]_q \prod_{j=0}^{a_t - 1}\bigl(1 + q^{2^j x_{t+1}}\bigr).$$
   For `3x-1` ($q_0 = 3, d = -1$): $1 + q\,[3x_t - 1]_q = [3]_q\,[x_t]_{q^3}$ with $[3x_t - 1]_q = [x_{t+1}]_q \prod_{j=0}^{a_t-1}(1 + q^{2^j x_{t+1}})$.
2. **Disjoint Cyclotomic Factorizations & Universal Integer Coprimality:** Whenever $\gcd(x_t, d) = 1$ (always on `3x ± 1` and `5x+1`), we have $\gcd(x_t, x_{t+1}) = \gcd(x_t, q_0 x_t + d) = 1$, hence
   $$\gcd_{\mathbb{Z}[q]}\bigl([x_t]_q, [x_{t+1}]_q\bigr) \;=\; \gcd_{\mathbb{Z}[q]}\bigl([x_t]_q, [q_0 x_t + d]_q\bigr) \;=\; 1,$$
   so the cyclotomic factorizations $\prod_{m \mid x_t,\, m > 1} \Phi_m(q)$ and $\prod_{m' \mid x_{t+1},\, m' > 1} \Phi_{m'}(q)$ share **zero** common cyclotomic factors. Moreover, for **every integer $q \notin \{0, 1\}$**,
   $$\gcd_{\mathbb{Z}}\bigl([x_t]_q, [x_{t+1}]_q\bigr) \;=\; \gcd_{\mathbb{Z}}\bigl([x_t]_q, Q_q(x_t)\bigr) \;=\; 1,$$
   where $Q_q(x_t) := [q_0 x_t + d]_q / [x_{t+1}]_q = \prod_{j=0}^{a_t-1}(1 + q^{2^j x_{t+1}})$ is the **quantum step quotient**.

*Proof `[P]`:* Using $[u + v]_q = [v]_q + q^v [u]_q$, $[uv]_q = [u]_q [v]_{q^u}$, and the telescoping identity $[2^a]_t = \frac{t^{2^a} - 1}{t - 1} = \prod_{j=0}^{a-1}(1 + t^{2^j})$ at $t = q^{x_{t+1}}$, every equality in (1) is immediate. In $\mathbb{Z}[q]$ (a UFD), $\Phi_m(q)$ are pairwise non-associate irreducibles, so $\gcd_{\mathbb{Z}[q]}([m]_q, [n]_q) = \prod_{r \mid \gcd(m,n),\, r > 1} \Phi_r(q) = [\gcd(m,n)]_q$. Over $\mathbb{Z}$ for any $q \notin \{0, 1\}$, the Euclidean step $(q^m - 1) - q^{m-n}(q^n - 1) = q^{m-n} - 1$ gives $\gcd_{\mathbb{Z}}(q^m - 1, q^n - 1) = |q^{\gcd(m,n)} - 1|$; dividing through by $|q - 1|$ yields $\gcd_{\mathbb{Z}}([m]_q, [n]_q) = |[\gcd(m,n)]_q| = 1$ whenever $\gcd(m, n) = 1$. Since $[x_{t+1}]_q \cdot Q_q(x_t) = [q_0 x_t + d]_q$ is coprime to $[x_t]_q$, both factors are coprime to $[x_t]_q$. $\square$

*Certification (`p1_qint_identity_and_primes.py`, `[C]`):* `0` errors across `100` symbolic $\mathbb{Z}[q]$ steps of `3x+1`, `0` errors in exact $\mathbb{Q}[q]$ Euclidean $\gcd$ on the first `35` steps, `0` numerical equality & $\mathbb{Z}$-coprimality errors across `100` steps $\times$ $q \in \{-2, -1, 2, 3, 5\}$, and `0` symbolic errors across `30` steps each of `3x-1`, `3x+5`, and `5x+1`.

---

### 1.2 Exact Three-Way Prime Partition & Quadratic Reciprocity Entanglement Anomaly `[P][C][R: Hasse 1966]`

For any integer $q \ge 2$ and odd prime $p \nmid q(q-1)$ with multiplicative order $e_p(q) := \operatorname{ord}_p(q)$, Lifting the Exponent (LTE) gives:
$$p \mid [x_t]_q \iff e_p(q) \mid x_t, \qquad v_p([x_t]_q) \;=\; \mathbf{1}_{e_p(q) \mid x_t}\Bigl(v_p(q^{e_p(q)} - 1) + v_p(x_t / e_p(q))\Bigr).$$

**Theorem 1.2 (Exact Three-Way Prime Partition & $q = 3$ Entanglement Anomaly) `[P][R: Hasse 1966]`:**
Partition all odd primes $p \nmid q(q-1)$ by $e_p(q)$:
- **Class A ($2 \mid e_p(q)$):** $p \nmid [x_t]_q$ for **100% of all odd integers $x_t$** (since $2 \nmid x_t$).
- **Class B ($2 \nmid e_p(q)$ and $3 \mid e_p(q)$):** $p \nmid [x_t]_q$ for **100% of all $t \ge 1$ on `3x+1`** (and 100% of all cycle nodes of any $3x \pm d$ with $3 \nmid d$, since $3 \nmid x_t$). Moreover, $p \nmid [3x_t+1]_q$ for **100% of all $t \ge 0$** (including $t = 0$).
- **Class C ($2 \nmid e_p(q)$ and $3 \nmid e_p(q)$):** $p \mid [x_t]_q \iff e_p(q) \mid x_t$. Pure $p \mid [x_t]_q$ on any $3x \pm 1$ orbit is unconditionally killed in one line because $\gcd(x_t, x_{t+1}) = 1$ forbids $e_p(q)$ from dividing two consecutive iterates.

Their exact Hasse–Chebotarev natural densities are:
1. For any non-cube prime $q \ge 2$, $\mathbb{P}(3 \mid e_p(q)) = \sum_{k \ge 1} \frac{1}{3^k}\bigl(1 - \frac{1}{3^k}\bigr) = \frac{1}{2} - \frac{1}{8} = \mathbf{\frac{3}{8}}$.
2. For **$q = 2$** (`Hasse 1966`: $\mathbb{P}(2 \mid e_p(2)) = \frac{17}{24}$; $2$-adic and $3$-adic parts independent since $\mathbb{Q}(\sqrt{2}) \cap \mathbb{Q}(\zeta_{3^k}) = \mathbb{Q}$):
   $$\delta_A(2) = \frac{17}{24}, \qquad \delta_B(2) = \frac{7}{24}\cdot\frac{3}{8} = \frac{7}{64}, \qquad \delta_C(2) = \frac{35}{192}, \qquad \delta_{A+B}(2) = \frac{157}{192} = 81.77\%.$$
3. For **$q = 5$** ($\mathbb{P}(2 \mid e_p(5)) = \frac{2}{3}$; $\mathbb{Q}(\sqrt{5}) \cap \mathbb{Q}(\zeta_{2^j 3^k}) = \mathbb{Q}$):
   $$\delta_A(5) = \frac{2}{3}, \qquad \delta_B(5) = \frac{1}{3}\cdot\frac{3}{8} = \frac{1}{8}, \qquad \delta_C(5) = \frac{5}{24}, \qquad \delta_{A+B}(5) = \frac{19}{24} = 79.17\%.$$
4. **Quadratic Reciprocity Entanglement Anomaly for $q = 3$:** Although $\delta_A(3) = \frac{2}{3}$ still holds, $\mathbb{Q}(\sqrt{3}) \subset \mathbb{Q}(\zeta_{12})$ entangles the quadratic character $\left(\frac{3}{p}\right)$ with $p \bmod 3$:
   - On $p \equiv 7 \pmod{12}$ (density $1/4$): $\left(\frac{3}{p}\right) = -1$ **always**, forcing $2 \mid e_p(3)$ (**100% Class A; ZERO primes $p \equiv 7 \pmod{12}$ lie in Class B!**).
   - On $p \equiv 5 \pmod{12}$ (density $1/4$): $\left(\frac{3}{p}\right) = -1$ **always** (**100% Class A**).
   - On $p \equiv 11 \pmod{12}$ (density $1/4$): $\left(\frac{3}{p}\right) = +1$ and $v_2(p-1)=1$, forcing $e_p(3)$ odd and $3 \nmid e_p(3)$ (**100% Class C**!).
   - On $p \equiv 1 \pmod{12}$ (density $1/4$): $\left(\frac{3}{p}\right) = +1$ automatically; summing over $v_2(p-1) = j \ge 2$ gives $\mathbb{P}(2 \nmid e_p(3) \text{ and } p \equiv 1 \pmod{12}) = \sum_{j \ge 2} \frac{1}{2^{j+1}} \cdot \frac{1}{2^{j-1}} = \frac{1}{12}$ (half the naive $1/6$!). Conditional on $p \equiv 1 \pmod 3$, $\mathbb{P}(3 \mid e_p(3) \mid p \equiv 1 \pmod 3) = \frac{3/8}{1/2} = \frac{3}{4}$.
   Hence **Class B density at $q = 3$ drops by an exact factor of $2$**:
   $$\delta_A(3) = \frac{2}{3}, \qquad \delta_B(3) = \frac{1}{12}\cdot\frac{3}{4} = \mathbf{\frac{1}{16}}, \qquad \delta_C(3) = \frac{1}{4} + \frac{1}{48} = \mathbf{\frac{13}{48}}, \qquad \delta_{A+B}(3) = \mathbf{\frac{35}{48}} = 72.92\%. \quad \square$$

*Certification across all `5,133` primes $p \le 50{,}000$ (`p1_qint_identity_and_primes.py`, `[C]`):*

| Base $q$ | Valid Primes $N$ | Class A (Emp / Exact) | Class B (Emp / Exact) | Class C (Emp / Exact) | Blocked $A+B$ (Emp / Exact) | First Class B Primes $(p, e)$ | First Class C Primes $(p, e)$ |
|---:|---:|---:|---:|---:|---:|---|---|
| **$q = 2$** | `5,132` | `0.71083` / `0.70833` (`17/24`) | `0.10620` / `0.10938` (`7/64`) | `0.18297` / `0.18229` (`35/192`) | **`0.81703` / `0.81771`** (`157/192`) | `(7,3), (73,9), (79,39), (103,51), (151,15)` | `(23,11), (31,5), (47,23), (71,35), (89,11), (127,7)` |
| **$q = 3$** | `5,131` | `0.66361` / `0.66667` (`2/3`) | **`0.06412` / `0.06250`** (`1/16`) | **`0.27227` / `0.27083`** (`13/48`) | **`0.72773` / `0.72917`** (`35/48`) | `(13,3), (109,27), (181,45), (229,57)` (all $\equiv 1 \bmod 12$!) | `(11,5), (23,11), (47,23), (59,29)` (all $\equiv 11 \bmod 12$!) |
| **$q = 5$** | `5,131` | `0.66537` / `0.66667` (`2/3`) | `0.12473` / `0.12500` (`1/8`) | `0.20990` / `0.20833` (`5/24`) | **`0.79010` / `0.79167`** (`19/24`) | `(19,9), (31,3), (79,39), (109,27), (139,69)` | `(11,5), (59,29), (71,5), (101,25), (131,65)` |

---

### 1.3 Quantum Quotient $Q_q(x_t)$ Exact LTE Valuations & Class A/B/C Divisor Duality `[P][C]`

**Theorem 1.3 (Exact Valuation Laws & Divisor Duality for $Q_q(x_t) = \prod_{j=0}^{a_t-1}(1 + q^{2^j x_{t+1}})$) `[P]`:**
For every odd step $q_0 x_t + d = 2^{a_t} x_{t+1}$ ($x_{t+1}$ odd, $a_t \ge 1$):
1. **$q = 2$, $p = 3$:** Since $2^{\text{odd}} + 1 \equiv 0 \pmod 3$ while $2^{\text{even}} + 1 \equiv 2 \pmod 3$, LTE yields
   $$v_3\bigl(Q_2(x_t)\bigr) \;=\; 1 + v_3(x_{t+1}) \;=\; \begin{cases} 1 & \text{identically on } 3x+1 \text{ (since } 3 \nmid x_{t+1}\text{)}, \\ 1 + v_3(x_{t+1}) \ge 1 & \text{on } 5x+1. \end{cases}$$
2. **Odd $q$, $p = 2$ (Exact $a_t$ Recovery):** If $q \equiv 1 \pmod 4$, $v_2(q^m + 1) = 1$ for all $m$, so $v_2(Q_q(x_t)) = a_t$ (e.g. **$v_2(Q_5(x_t)) = a_t$**). If $q \equiv 3 \pmod 4$, $v_2(q^{x_{t+1}} + 1) = v_2(q+1)$ at $j=0$ and $1$ for $j \ge 1$, so $v_2(Q_q(x_t)) = a_t - 1 + v_2(q+1)$ (e.g. **$v_2(Q_3(x_t)) = a_t + 1$**).
3. **General Class A/B/C Duality for $Q_q(x_t)$ ($p$ odd, $p \nmid q(q-1)$):**
   - If $p \in \text{Class B} \cup \text{Class C}$ ($e_p(q)$ odd): $-1 \notin \langle q \rangle \pmod p$, so **$p \nmid Q_q(x_t)$ ALWAYS** ($v_p(Q_q(x_t)) \equiv 0$).
   - If $p \in \text{Class A}$ ($e_p(q) = 2^s u$ with $s \ge 1$, $u$ odd): $p \mid (1 + q^{2^j x_{t+1}})$ holds **iff** $j = s - 1$ AND $u \mid x_{t+1}$, giving the exact single-layer LTE law:
     $$v_p\bigl(Q_q(x_t)\bigr) \;=\; \mathbf{1}_{a_t \ge s,\, u \mid x_{t+1}}\Bigl(v_p\bigl(q^{e_p(q)/2} + 1\bigr) + v_p(x_{t+1} / u)\Bigr).$$
     In particular, for $q = 2, p = 5$ ($e_5(2) = 4 = 2^2 \cdot 1$): **$v_5(Q_2(x_t)) = \mathbf{1}_{a_t \ge 2}(1 + v_5(x_{t+1}))$** (divisible by $5$ iff the step is downward!). $\square$

*Certification (`p1_qint_identity_and_primes.py`, `[C]`):* Across `50,000` consecutive odd `3x+1` steps: **`0` errors** in $v_3(Q_2) = 1$, $v_2(Q_3) = a_t + 1$, $v_2(Q_5) = a_t$, $v_3(Q_5) = 1$, and $v_5(Q_2) = \mathbf{1}_{a_t \ge 2}(1 + v_5(x_{t+1}))$. Across `5,000` steps $\times$ `16` primes ($3 \le p \le 127$): **`0` errors** in both the LTE $[x_{t+1}]_2$ formula and the Class A/B/C $Q_2(x_t)$ duality law. Gate-0 contrast on `5x+1`: `334 / 1,000` steps have $v_3(Q_2) > 1$ (vs. `0 / 50,000` on `3x+1`).

---

## Pillar 2 — Exact $q = -1$ Collapse, Corrected $q$-Legendre–Kummer Theorem, Zero-Float Jump-Locus Classification, & `-1` Trap-Excision Kills

### 2.1 Exact $q = -1$ Collapse & Universal Odd-$q$ $2$-Adic Isometry `[P][C]`

Define the upward step Gaussian binomial $G_q(x_t) := \binom{x_{t+1}}{x_t}_q$ (for $a_t = 1$) and the all-step Gaussian binomial $\widetilde{G}_q(x_t) := \binom{\max(x_t, x_{t+1})}{\min(x_t, x_{t+1})}_q$.

**Theorem 2.1 ($q = -1$ Collapse & Universal Odd-$q$ $2$-Adic Isometry) `[P]`:**
1. For any odd integers $N \ge K \ge 1$, the $q = -1$ Gaussian binomial collapses identically to the half-index ordinary binomial:
   $$\binom{N}{K}_{-1} \;=\; \binom{(N - 1)/2}{(K - 1)/2}.$$
   In particular, on upward `3x+1` steps ($x_t = 4m + 3$, $m \ge 0$), $G_{-1}(4m + 3) = \binom{3m+2}{2m+1}$; on upward `3x-1` steps ($x_t = 4m + 1$), $G_{-1}(4m+1) = \binom{3m}{2m}$.
2. **Universal Odd-$q$ $2$-Adic Isometry:** For **every odd integer $q \in 2\mathbb{Z} + 1$** ($q \in \{\dots, -3, -1, 1, 3, 5, 7, \dots\}$) and **every odd pair $N \ge K \ge 1$**,
   $$v_2\!\left(\binom{N}{K}_q\right) \;=\; v_2\!\left(\binom{(N-1)/2}{(K-1)/2}\right) \;=\; v_2\!\left(\binom{N}{K}\right).$$
   Consequently, for **every odd $q$**, $v_2(G_q(x_t)) \equiv v_2(C_t)$ identically on all `3x+1` and `3x-1` steps — inheriting verbatim Continent `C258`'s forbidden carry gap **$v_2(G_q(x_t)) \notin \{0, 2\}$** on `3x+1` (`v_2 \neq 1` on `3x-1`), unconditional **$v_2(G_q(x_t)) \le 3$** exclusion, and $\sigma_2^2 = 11/12$. (For even $q$, $v_2(\widetilde{G}_q) \equiv 0$ identically.)

*Proof `[P]`:* Write $N = 2n+1, K = 2k+1, N - K = 2(n-k)$.
- For (1): in $\binom{N}{K}_q = \frac{\prod_{i=1}^N (1-q^i)}{\prod_{i=1}^K (1-q^i)\prod_{i=1}^{N-K}(1-q^i)}$, odd indices evaluate at $q = -1$ to $2^{(n+1)-(k+1)-(n-k)} = 1$, while even indices $i = 2j$ satisfy $\lim_{q \to -1}\frac{1-q^{2j}}{1-q^2} = j$, leaving $\frac{n!}{k!(n-k)!} = \binom{n}{k}$.
- For (2): when $N, K$ are odd, $N - K$ is even, so bit $0$ of $K + (N - K) = N$ is $1 + 0 = 1$ with zero carry, proving $v_2\binom{N}{K} = v_2\binom{(N-1)/2}{(K-1)/2}$. For odd $q$: if $q \equiv 1 \pmod 4$, LTE gives $v_2([i]_q) = v_2(i)$ for all $i \ge 1$, so $v_2\binom{N}{K}_q = v_2\binom{N}{K}$; if $q \equiv 3 \pmod 4$, $v_2([i]_q) = 0$ for odd $i$ and $v_2(q+1) + v_2(i/2)$ for even $i = 2j$. Since $\lfloor N/2 \rfloor = \lfloor K/2 \rfloor + \lfloor (N-K)/2 \rfloor$, all $\lfloor \cdot / 2 \rfloor$ copies of the constant $v_2(q+1)$ cancel identically between numerator and denominator, leaving $v_2(n!) - v_2(k!) - v_2((n-k)!) = v_2\binom{n}{k} = v_2\binom{N}{K}$. $\square$

*Certification (`p2_q_binom_and_karp.py`, `[C]`):* `0` errors in $\binom{N}{K}_{-1} = \binom{(N-1)/2}{(K-1)/2}$ across all odd $1 \le K \le N \le 65$; `0` errors in the odd-$q$ $2$-adic isometry across $q \in \{-1, 3, 5, 7\}$ and all odd $1 \le K \le N \le 55$; `0` errors across `50,000` upward `3x+1` steps (`v_2 = 0, 2` counts strictly `0` on `3x+1`, `v_2 = 1` strictly `0` on `3x-1`).

---

### 2.2 Dual Mod-27 Unconditional Kill of Pure $v_3(G_{-1}(x_t)) = 0$ & Universal $3 \nmid G_q(x_t)$ Exclusion `[P][C]`

Whereas $p = 2$ is isometric between $q = -1$ and $q = 1$, **every odd prime $p \ge 3$ breaks the isometry** because halving $(N-1)/2, (K-1)/2$ scrambles base-$p$ digits. For $p = 3$, this produces a genuinely richer classification than `C258`'s Theorem 3.3 (`48` solutions $\le 10^6$, length-1 upward runs, mod-9 obstruction, $\mu^* \ge 5/3$), requiring a **Mod-27 Obstruction**:

**Theorem 2.2 (Exact $v_3(G_{-1}) = 0$ Classification, Dual Mod-27 Kill, & Universal $3 \nmid G_q$ Exclusion) `[P]`:**
1. For any $x \equiv 3 \pmod 4$, $v_3(G_{-1}(x)) = v_3\binom{3m+2}{2m+1} = 0$ ($m = (x-3)/4$) holds **iff** $x \in S := S_{\mathrm{I}} \cup S_{\mathrm{II}}$, where:
   $$S_{\mathrm{I}} = \{4 \cdot 3^b - 1 : b \ge 0\}, \qquad S_{\mathrm{II}} = \{2(3^a + 3^b) - 1 : a > b \ge 0\}.$$
2. **Unconditional Exclusion of Pure $v_3(G_{-1}(x_t)) = 0$:** No nontrivial cycle and no divergent orbit of `3x+1` can satisfy $v_3(G_{-1}(x_t)) = 0$ on every upward step. Every valid maximal block has mean valuation **$\mu^* \ge 8/5$** (`2^8 = 256 > 243 = 3^5`, zero floats, $x_{\min} \le 31$).
3. **Universal $3 \nmid G_q(x_t)$ Exclusion (All $q \in \mathbb{Z} \setminus 3\mathbb{Z}$):**
   - If $q \equiv 1 \pmod 3$, $v_3(G_q(x_t)) \equiv v_3(C_t)$ (`C258` Thm 3.3 kills pure $3 \nmid G_q$, $\mu^* \ge 5/3$).
   - If $q \equiv 2 \pmod 3$ (including **$q = -1, 2, 5, 8, \dots$**), $e_3(q) = 2$ and $N_0 = K_0 = 1$ on odd $(N, K)$, so $v_3(G_q(x_t)) \equiv v_3(G_{-1}(x_t))$ identically — killed by (2)!
   Hence for **every integer $q$ not divisible by $3$**, no nontrivial cycle and no divergent `3x+1` orbit can satisfy $3 \nmid G_q(x_t)$ on all upward steps.

*Proof `[P]`:* Put $u' = m + 1 = (x+1)/4$, so $G_{-1}(x) = \binom{3u'-1}{2u'-1}$. By the base-$3$ digit-carry automaton of `C258` Thm 3.3, $v_3\binom{3u'-1}{2u'-1} = 0 \iff u' = 3^b$ ($b \ge 0$) or $u' = (3^a + 3^b)/2$ ($a > b \ge 0$). Unlike `C258` (where $u = (x+1)/2 = 3^b$ gave $x \equiv 1 \pmod 4$, never upward), here $x = 4u' - 1 \equiv 3 \pmod 4$ is **always** upward, producing both $S_{\mathrm{I}}$ and $S_{\mathrm{II}}$ (`78` solutions $\le 10^6$, vs. `48` in `C258`). Note that $S \bmod 27 = \{1, 3, 5, 7, 8, 11, 17, 19, 23, 26\}$, which **omits both `10 mod 27` and `13 mod 27`**. Partition any pure-$S$ orbit into disjoint maximal upward runs + forced downward tails:
- **Case 1 (Length-2 upward chains):** From $x_t \in S_{\mathrm{I}}$, $x_{t+1} = 2\cdot 3^{b+1} - 1 \equiv 1 \pmod 4$ (downward). From $x_t = 2(3^a+3^b)-1 \in S_{\mathrm{II}}$, $x_{t+1} = 3^{a+1} + 3^{b+1} - 1$ belongs to $S$ **iff** $a = b + 1$ (by uniqueness of base-$3$ digits), giving the unique length-2 chain $8\cdot 3^b - 1 \xrightarrow{1} 4\cdot 3^{b+1} - 1 \xrightarrow{1} 2\cdot 3^{b+2} - 1 \equiv 1 \pmod 4$ ($a_{t+2} = v_2(2(3^{b+3}-1))$).
  - If $b$ is odd ($b+3$ even): $8 \mid (3^{b+3}-1) \implies a_{t+2} \ge 4$, block $(1, 1, \ge 4)$ has mean $\ge 6/3 = 2.0$.
  - If $b$ is even ($b+3$ odd): $a_{t+2} = 2$, $x_{t+3} = (3^{b+3}-1)/2 \equiv 1 \pmod 4$ (downward), and $3x_{t+3}+1 = (3^{b+4}-1)/2$. If $a_{t+3} \ge 3$, block $(1, 1, 2, \ge 3)$ has mean $\ge 7/4$. If $a_{t+3} = 2$ (which requires $b \equiv 2 \pmod 4$, hence $b \ge 2$ and $27 \mid 3^{b+4}$), then $x_{t+4} = (3^{b+4}-1)/8$ satisfies $8 x_{t+4} \equiv -1 \pmod{27} \implies \mathbf{x_{t+4} \equiv 10 \pmod{27} \notin S}$. Thus $x_{t+4}$ cannot be an upward step in $S$; it must be downward ($a_{t+4} \ge 2$), giving block $(1, 1, 2, 2, \ge 2)$ of mean $\ge \mathbf{8/5}$!
- **Case 2 (Length-1 upward from $S_{\mathrm{I}}$):** $x_{t+1} = 2\cdot 3^{b+1} - 1$. If $b$ even, $a_{t+1} \ge 4$ (mean $\ge 5/2$); if $b$ odd, $a_{t+1} = 2$ and $x_{t+2} = (3^{b+2}-1)/2 \equiv 1 \pmod 4$ (downward, block $(1, 2, \ge 2)$, mean $\ge 5/3$).
- **Case 3 (Length-1 upward from $S_{\mathrm{II}}$, $a \ge b+2$):** If $a \not\equiv b \pmod 2$, $x_{t+1} \equiv 3 \pmod 4$ is upward outside $S$ (immediate exit). If $a \equiv b \pmod 2$ are both even, $3^{a+2}+3^{b+2}-2 \equiv 0 \pmod 8 \implies a_{t+1} \ge 3$ (mean $\ge 2.0$). If $a, b$ are both odd ($a \ge 3, b \ge 1$, so $27 \mid (3^{a+2}+3^{b+2})$), $a_{t+1} = 2$ and $x_{t+2} = (3^{a+2}+3^{b+2}-2)/4$ satisfies $4 x_{t+2} \equiv -2 \pmod{27} \implies \mathbf{x_{t+2} \equiv 13 \pmod{27} \notin S}$, forcing $a_{t+2} \ge 2$ (block $(1, 2, \ge 2)$, mean $\ge 5/3$).

Since every disjoint block has mean $\ge 8/5 > \log_2 3$ (`2^8 = 256 > 243 = 3^5`), no divergent orbit exists, and any positive cycle satisfies $(3 x_{\min} + 1)^5 \ge 256\, x_{\min}^5$; since $97^5 = 8{,}587{,}340{,}257 < 8{,}589{,}934{,}592 = 256 \cdot 32^5$, we obtain $x_{\min} \le 31$. Direct check of $S \cap [3, 31] = \{3, 7, 11, 19, 23\}$ confirms every orbit reaches $\{1\}$. $\square$

*Certification (`p2_q_binom_and_karp.py`, `[C]`):* Exact match on all `78` solutions $\le 10^6$ (`[3, 7, 11, 19, 23, 35, 55, 59, 71, 107, ...]`); max upward run $= 2$ (e.g. $7 \to 11$, $23 \to 35$, $71 \to 107$, $5831 \to 8747$); min surviving return-block mean $= 2$ (`19 -> 29 -> 11`, `[1, 3]`).

---

### 2.3 Epistemic Refutation & Exact Correction of the $q$-Legendre–Kummer Valuation Theorem `[P][C][R: Olive 1965, Désarménien 1983]`

> **Epistemic Catch & Refutation:** Testing the naive formula $v_p\binom{N}{K}_q \stackrel{?}{=} \mathbf{1}_{N_0 < K_0} v_p(q^e - 1) + c_p(K_1, N_1 - K_1 - \mathbf{1}_{N_0 < K_0})$ directly against exact big-integer Gaussian binomials immediately **refuted** it with `1,735 / 119,280` errors — first at $(q, p, N, K) = (2, 3, 6, 1)$ where $\binom{6}{1}_2 = [6]_2 = 63 = 3^2 \cdot 7$ has $v_3 = \mathbf{2}$, while the naive formula yielded `1`!
>
> **Exact Diagnosis:** When $\epsilon = \mathbf{1}_{N_0 < K_0} = 1$, the factorial ratio in $v_p([N]_q!) - v_p([K]_q!) - v_p([N-K]_q!)$ is $\frac{N_1!}{K_1!\,(N_1 - K_1 - 1)!} = N_1 \binom{N_1 - 1}{K_1} = (N_1 - K_1)\binom{N_1}{K_1}$, which carries an **extra $+v_p(N_1)$** (equivalently **$+v_p(N_1 - K_1)$** relative to $c_p(K_1, N_1 - K_1)$)! Dropping this term misses every jump where $p \mid N_1$ and would have shifted Pillar 3's exact $O(1)$ mean offset by $-\mathbb{P}(N_0 < K_0)/(p - 1)$!

**Theorem 2.3 (Exact $q$-Legendre–Kummer Valuation Theorem — All Cases) `[P][R: Olive 1965, Désarménien 1983]`:**
Let $q \ge 2$ be an integer, $p$ a prime, and $1 \le K \le N$:
1. If $p \mid q$: $v_p\binom{N}{K}_q = 0$.
2. If $p$ is odd and $p \mid (q - 1)$, or $p = 2$ and $q \equiv 1 \pmod 4$: $v_p\binom{N}{K}_q = c_p(K, N - K) = v_p\binom{N}{K}$.
3. If $p = 2$ and $q \equiv 3 \pmod 4$: setting $e = 2$, $N = 2 N_1 + N_0$, $K = 2 K_1 + K_0$,
   $$v_2\!\left(\binom{N}{K}_q\right) \;=\; c_2(K_1, N_1 - K_1) + \mathbf{1}_{N_0 < K_0}\Bigl(v_2(q + 1) + v_2(N_1 - K_1)\Bigr).$$
4. If $p \nmid q(q-1)$ with $e = \operatorname{ord}_p(q) \ge 2$, write $N = N_1 e + N_0$, $K = K_1 e + K_0$ ($0 \le N_0, K_0 < e$). Then:
   $$v_p\!\left(\binom{N}{K}_q\right) \;=\; c_p(K_1, N_1 - K_1) + \mathbf{1}_{N_0 < K_0}\Bigl(v_p(q^e - 1) + v_p(N_1 - K_1)\Bigr) \;=\; c_p\bigl(K_1, N_1 - K_1 - \mathbf{1}_{N_0 < K_0}\bigr) + \mathbf{1}_{N_0 < K_0}\Bigl(v_p(q^e - 1) + v_p(N_1)\Bigr).$$
   In particular, $p \nmid \binom{N}{K}_q \iff \bigl(N_0 \ge K_0 \;\text{ and }\; c_p(K_1, N_1 - K_1) = 0\bigr)$, while $N_0 < K_0 \implies v_p\binom{N}{K}_q \ge v_p(q^e - 1) \ge 1$ unconditionally! $\square$

*Proof `[P]`:* By LTE, $v_p([m]_q) = \mathbf{1}_{e \mid m}(v_p(q^e - 1) + v_p(m/e))$, so $v_p([N]_q!) = N_1 v_p(q^e - 1) + v_p(N_1!)$. Since $\lfloor (N-K)/e \rfloor = N_1 - K_1 - \epsilon$ with $\epsilon = \mathbf{1}_{N_0 < K_0}$, subtracting $v_p([K]_q!) + v_p([N-K]_q!)$ yields $\epsilon\, v_p(q^e - 1) + v_p\bigl(\frac{N_1!}{K_1!(N_1-K_1-\epsilon)!}\bigr)$. Applying $(N_1 - K_1)\binom{N_1}{K_1} = \frac{N_1!}{K_1!(N_1-K_1-1)!} = N_1 \binom{N_1-1}{K_1}$ gives both equivalent closed forms. Case (3) is identical using $v_2([2j]_q) = v_2(q+1) + v_2(j)$. $\square$

*Certification (`p2_q_binom_and_karp.py`, `[C]`):* Directly verified against exact big-integer $q$-Pascal Gaussian binomial tables across $q \in \{2, 3, 5\}$, all $1 \le K \le N \le 70$, and all `16` primes $p \le 53$: **`119,280 checks, 0 errors`**!

---

### 2.4 Complete All-$e$ Classification of the $q$-Lucas Jump Locus & Zero-Float `-1` Trap-Excision Kills `[P][C]`

We analyze the exact sound 1-step projection of `3x+1` onto odd residues mod $e$ (excluding $r \equiv 0 \pmod 3$ when $3 \mid e$, valid for all cycles and all $t \ge 1$) using pure big-integer Karp minimum cycle mean $\mu^* = P/Q$ certified strictly via $2^P > 3^Q$ (**zero floats**, **zero Baker/Rhin/Barina**).

**Theorem 2.4 (Complete All-$e$ Classification of the `3x+1` $q$-Lucas Jump Locus & Negation Duality) `[P][C]`:**
For any integer $e \ge 2$, define the **$q$-Lucas jump locus** $N_0 < K_0$ on `3x+1` (upward $a = 1$: $r' < r$; downward $a \ge 2$: $r < r'$ for all-step, or unconstrained for upward-only).
1. **Exact All-$e$ Characterization (`[P]`):** Across **ALL integers $e \ge 2$ to $\infty$**, the mod-$e$ $q$-Lucas jump automaton (both all-step AND upward-only) certifies $\mu^*(e) > \log_2 3$ **if and only if $e \in \{2, 3, 5, 6\}$**:
   - $e = 2, 3, 6$: **DAG** (all-step) / **$\mu^* = 2$** (upward-only, $X_0 = 1$).
   - $e = 5$: **$\mu^* = 2$** (all-step, $X_0 = 1$) / **$\mu^* = 7/4$** (upward-only, $2^7 = 128 > 81 = 3^4$, $X_0 = 2$).
   - **Universal Obstruction for $e \in \{4\} \cup [7, \infty)$:** The negative `3x+1` cycle $\{-5, -7\}$ (odd, coprime to $3$, weights $(1, 2)$, mean $3/2 < \log_2 3$) projects to $r_1 = (-5) \bmod e$, $r_2 = (-7) \bmod e$. Check directly: $e = 4 \implies (r_1, r_2) = (3, 1)$ ($1 < 3$); $e = 7 \implies (2, 0)$ ($0 < 2$); every $e \ge 8 \implies (e-5, e-7)$ ($e-7 < e-5$). In every case $r_2 < r_1$ satisfies **both** the upward jump $r_1 \xrightarrow{1} r_2$ and the downward jump $r_2 \xrightarrow{2} r_1$, proving $\mu^*(e) \le 3/2 < \log_2 3$ for **all $e \notin \{2, 3, 5, 6\}$**!
2. **Exact Negation Duality (`3x+1` $\leftrightarrow$ `3x-1`):** The involution $r \mapsto (e - r) \bmod e$ exchanges `3x+1` with `3x-1` and reverses $N_0 < K_0 \leftrightarrow N_0 > K_0$. Consequently, on `3x+1` the **strict order lock $N_0 > K_0$** (the strict component of $p \nmid \widetilde{G}_q$) blocks $\{-5, -7\}$ for every $e \notin \{2, 3, 5, 6\}$ and kills **`24 / 59`** moduli in $e \in [2, 60]$ (`2, 4, 7, 8, 10, 11, 12, 14, 16, 19, 20, 21, 23, 28, 30, 32, 36, 38, 47, 52, 54, 55, 56, 60`), while `3x-1`'s jump locus kills the exact same `24 / 59` moduli (`4 / 59` for `3x-1`'s strict order lock). $\square$

Next, why did the non-strict mod-$e$ order lock $N_0 \ge K_0$ (necessary for $p \nmid G_q$) initially yield $\mu^* = 1$ for all `59/59` moduli? **Solely because of the weight-$1$ self-loop at $r = e - 1$ ($x \equiv -1 \pmod e$)!** That obstruction vanishes completely whenever $4 \mid e$:

**Theorem 2.5 (The `-1` Trap-Excision Theorem for Pure $p \nmid G_q(x_t)$ & $p \nmid \widetilde{G}_q(x_t)$) `[P][C]`:**
Let $q \ge 2$ and prime $p \nmid q(q-1)$ satisfy **$4 \mid e$** where $e = \operatorname{ord}_p(q)$.
1. **Trap-Excision Lemma (`[P]`):** No positive `3x+1` orbit ($x_t \in \mathbb{Z}_{>0}$) satisfying $p \nmid G_q(x_t)$ on every upward step can ever visit $x_t \equiv e - 1 \pmod e$.
   *Proof:* Since $4 \mid e$, $x_t \equiv e - 1 \pmod e$ forces $x_t \equiv 3 \pmod 4$ ($a_t = 1$). By Theorem 2.3, $p \nmid G_q(x_t)$ requires $(x_{t+1} \bmod e) \ge (x_t \bmod e) = e - 1$, forcing $x_{t+1} \equiv e - 1 \pmod e$ as well. By induction, $a_{t+k} = 1$ for all $k \ge 0$, forcing $2^k \mid (x_t + 1)$ for all $k \ge 1$ — impossible for any $x_t \in \mathbb{Z}_{>0}$. $\square$
2. **Absolute Zero-Upward-Step Corollary ($e = 4$):** For every $(q, p)$ with $\operatorname{ord}_p(q) = 4$ (i.e. odd $p \mid (q^2+1)$, including **$(2, 5), (3, 5), (5, 13)$**), every upward step has $x_t \equiv 3 = e - 1 \pmod 4$, so **ZERO upward steps** can occur in any positive `3x+1` orbit with $p \nmid G_q(x_t)$! Every such orbit is strictly decreasing ($a_t \ge 2$ everywhere).
3. **Zero-Float Karp Certification ($4 \mid e \le 100$, `[C]`):** Excising $r = e - 1$ from the mod-$e$ non-strict automaton ($N_0 \ge K_0$) unconditionally eliminates **all nontrivial `3x+1` cycles and all divergent `3x+1` orbits** (with explicit zero-float cycle bound $x_{\min} \le X_0 \le 31$ verified directly):
   - **Pure upward-only $p \nmid G_q(x_t)$ (`10 / 25` multiples of `4` $\le 100$):**
     $e \in \{4\;(2), 8\;(2), 12\;(2), 16\;(2), 28\;(8/5, X_0=31), 32\;(7/4, X_0=2), 36\;(5/3, X_0=5), 52\;(5/3, X_0=5), 64\;(7/4, X_0=2), 72\;(5/3, X_0=5)\}$.
   - **Pure all-step $p \nmid \widetilde{G}_q(x_t)$ (`17 / 25` multiples of `4` $\le 100$):**
     adds $e \in \{20\;(7/4), 56\;(7/4), 60\;(13/8, X_0=11), 76\;(17/10, X_0=4), 84\;(2), 88\;(12/7, X_0=3), 96\;(5/3, X_0=5)\}$ (and tightens $e = 28, 36$ to $\mu^* = 2$, $e = 32$ to $9/5$, $e = 64$ to $11/6$).

#### Certified Zero-Float $(q, p)$ Exclusion Atlas for $q \in \{2, 3, 5\}$, $5 \le p \le 101$ (`p2_q_binom_and_karp.py`, `[C]`)

| Base $q$ | Pure Jump Locus $N_0 < K_0$ (`p \| G_q` forced) | Pure Upward $p \nmid G_q$ (Trap-Excision $4 \mid e$) | Pure All-Step $p \nmid \widetilde{G}_q$ (Trap-Excision $4 \mid e$) | Pure Strict Lock $N_0 > K_0$ (All-Step) |
|---:|---|---|---|---|
| **$q = 2$** | **`2` primes:** `7 (e=3), 31 (5)` | **`6` primes (+`p=3` Thm 2.2 = `7`):** `5 (4), 13 (12), 17 (8), 29 (28), 37 (36), 53 (52)` | **`8` primes (+`p=3` = `9`):** adds `41 (20), 61 (60)` | **`14` primes:** `5, 11, 13, 17, 23, 29, 37, 41, 43, 47, 53, 61, 83, 89` |
| **$q = 3$** | **`3` primes:** `7 (6), 11 (5, Wieferich!), 13 (3)` | **`6` primes (+`p=2` Thm 2.1 = `7`):** `5 (4), 17 (16), 29 (28), 41 (8), 53 (52), 73 (12)` | **`7` primes (+`p=2` = `8`):** adds `89 (88)` | **`12` primes:** `5, 17, 23, 29, 31, 41, 47, 53, 61, 73, 79, 89` |
| **$q = 5$** | **`4` primes:** `7 (6), 11 (5), 31 (3), 71 (5)` | **`5` primes (+`p=2,3` = `7`):** `13 (4), 17 (16), 37 (36), 53 (52), 73 (72)` | **`7` primes (+`p=2,3` = `9`):** adds `41 (20), 97 (96)` | **`10` primes:** `13, 17, 29, 37, 41, 53, 61, 73, 83, 97` |

*(Note: When $e \equiv 2 \pmod 4$ or $e$ is odd, $x_t \equiv e - 1 \pmod e$ can exit upward mode onto a downward step — e.g. at $e = 10$, $19 \to 29 \to 11$ — so $4 \mid e$ is both necessary and sufficient for pure mod-$e$ trap excision.)*

---

## Pillar 3 — Universal Quantum Kummer Scaling $\kappa_{p, q} = 1/2$, Exact $O(1)$ Haar Offset $\Delta_{p, q}$, & Wieferich-Type Jump Anomalies

### 3.1 Exact Universal Quantum Kummer Slope & $O(1)$ Mean Offset Theorem `[P][C]`

**Theorem 3.1 (Universal Quantum Kummer Slope & Exact $O(1)$ Offset Law) `[P]`:**
Let $q \ge 2$, $p \nmid q(q-1)$ be an odd prime with $e = \operatorname{ord}_p(q) \ge 2$, and consider random Haar-uniform upward ($a_t = 1$) steps of $q_0 x + d$ with $p \nmid (q_0 - 2)$ (all primes $p \ge 5$ for `3x+1`, `3x-1`, `3x+5`, `5x+1`). Then as $x \to \infty$:
1. **Universal Slope & Asymptotic Variance:** Because the $q$-Lucas jump term $\mathbf{1}_{N_0 < K_0}(v_p(q^e - 1) + v_p(N_1 - K_1))$ has finite mean and variance $O(1)$, while $c_p(K_1, N_1 - K_1)$ satisfies `C258` Theorem 3.4 on $\lfloor x/e \rfloor$,
   $$\kappa_{p, q} \;:=\; \lim_{x \to \infty} \frac{\mathbb{E}[v_p(G_q(x))]}{\log_p x} \;=\; \mathbf{\frac{1}{2}}, \qquad \sigma_{p, q}^2 \;:=\; \lim_{x \to \infty} \frac{\operatorname{Var}(v_p(G_q(x)))}{\log_p x} \;=\; \begin{cases} 11/12 & (p = 2, \; q \text{ odd}), \\ 1/6 & (p = 3, \; 3 \nmid q), \\ \frac{p+1}{4(p-1)} & (p \ge 5, \; p \nmid q). \end{cases}$$
2. **Exact Closed-Form $O(1)$ Quantum-Lucas Offset:** Because $\gcd(e, p) = 1$ and $p \nmid (q_0 - 2)$, conditional on $N_0 < K_0$ the quotient difference $N_1 - K_1$ is an affine bijection of $K_1$ in $\mathbb{Z}_p$ and hence exactly Haar-uniform in $\mathbb{Z}_p$, yielding $\mathbb{E}[v_p(N_1 - K_1) \mid N_0 < K_0] = \sum_{k \ge 1} p^{-k} = \frac{1}{p - 1}$. Therefore:
   $$\Delta_{p, q}(q_0, d) \;:=\; \mathbb{E}_{\mathrm{Haar}}\bigl[v_p(G_q(x)) - c_p(K_1, N_1 - K_1)\bigr] \;=\; \mathbb{P}_{\mathrm{Haar}}(N_0 < K_0) \cdot \left(v_p(q^e - 1) + \frac{1}{p - 1}\right).$$
3. **Closed-Form $\mathbb{P}_{\mathrm{Haar}}(N_0 < K_0)$ on `3x ± 1`:**
   - For every **odd $e$ with $3 \nmid e$**: on $\{0, \dots, e-2\}$, the involution $r \leftrightarrow (e - 2) - r$ pairs every $r' < r$ bijectively with $s' > s$ (excluding the unique fixed point $r = e - 1$), proving **$\mathbb{P}_{\mathrm{Haar}}(N_0 < K_0) = \frac{e - 1}{2e}$** identically on both `3x+1` and `3x-1`!
   - For $e = 2$: $\mathbb{P} = 0$ on all 4 maps (since $N, K$ odd $\implies N_0 = K_0 = 1$).
   - For $e = 4$: $\mathbb{P} = \mathbf{1/2}$ on `3x+1, 3x+5`, vs. **$\mathbb{P} = 0$** on `3x-1, 5x+1`!
   - For $e = 3$: $\mathbb{P} = \mathbf{0}$ on `3x+1` ($N_0 \equiv 2$ always), $\mathbf{1/3}$ on `3x-1, 3x+5`, $\mathbf{2/3}$ on `5x+1`!
   - For $e = 6$: $\mathbb{P} = \mathbf{0}$ on `3x+1` ($N_0 \equiv 5$ always), $\mathbf{2/3}$ on `3x-1, 3x+5`, $\mathbf{1/3}$ on `5x+1`! $\square$

### 3.2 Wieferich-Type $q$-Lucas Jump Anomalies & 4-Map Certified Scaling Tables `[C]`

Among all $(q, p)$ with $q \in \{2, 3, 5\}$ and $p \le 13$, there is a **unique Wieferich-type anomaly**: **`q = 3, p = 11`** ($e = 5$, $3^5 - 1 = 242 = 2 \cdot 11^2 \implies \mathbf{v_{11}(3^5 - 1) = 2}$!). (We also certify the classic Wieferich pairs $(q=2, p=1093: e=364, v=2)$, $(q=2, p=3511: e=1755, v=2)$, and $(q=5, p=20771: e=10385, v=2)$.) On `3x+1`, `3x-1`, and `3x+5`, this doubles the jump contribution at $p = 11$ from non-Wieferich $(q=5, p=11)$'s $\Delta_{11,5} = \frac{2}{5}(1 + \frac{1}{10}) = \mathbf{0.44000}$ to **$\Delta_{11,3} = \frac{2}{5}(2 + \frac{1}{10}) = \mathbf{0.84000}$**, and creates a measurable finite-size Bernoulli variance excess $\frac{(2^2 - 1^2)\cdot (0.4)(0.6)}{\log_{11}(2^{110})} = \frac{0.72}{31.80} = +0.0226$ (observed `+0.0244` at 110 bits: `0.32559` vs. `0.30121`!).

#### Certified `3x+1` Scaling & Variance Table (`p3_scaling_and_wieferich.c`: `200,000` 60-bit + `20,000` 110-bit upward steps, `[C]`)

| $(q, p)$ | $e$ | $v_p(q^e-1)$ | $\kappa_{60}$ | $\kappa_{110}$ | $\sigma^2_{60}$ | $\sigma^2_{110}$ | Exact $\sigma^2_{\infty}$ | Emp $\mathbb{P}_{\mathrm{jmp}}$ | Exact $\mathbb{P}_{\mathrm{jmp}}$ | Emp $\Delta$ | Exact $\Delta$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `(-1, 2)` | — | — | `0.50097` | `0.50112` | `0.87918` | `0.87797` | **`11/12` (`0.9167`)** | — | — | — | — |
| `(-1, 3)` | — | — | `0.47175` | `0.48649` | `0.16142` | `0.15971` | **`1/6` (`0.1667`)** | — | — | — | — |
| `(-1, 5)` | — | — | `0.48899` | `0.49436` | `0.35613` | `0.37028` | **`3/8` (`0.3750`)** | — | — | — | — |
| `(2, 3)` | `2` | `1` | `0.47175` | — | `0.16142` | — | `1/6` (`0.1667`) | `0.00000` | `0` | `0.00000` | `0.00000` |
| `(2, 5)` | `4` | `1` | `0.51085` | `0.49868` | `0.37550` | `0.37514` | `3/8` (`0.3750`) | `0.50038` | `1/2` | `0.62563` | **`0.62500`** |
| `(2, 7)` | `3` | `1` | `0.46944` | `0.48151` | `0.31706` | `0.31851` | `1/3` (`0.3333`) | `0.00000` | `0` | `0.00000` | **`0.00000`** |
| `(2, 11)` | `10` | `1` | `0.48852` | — | `0.29283` | — | `3/10` (`0.3000`) | `0.40018` | `2/5` | `0.44085` | **`0.44000`** |
| `(2, 13)` | `12` | `1` | `0.49484` | — | `0.28283` | — | `7/24` (`0.2917`) | `0.33272` | `1/3` | `0.36079` | **`0.36111`** |
| **`(3, 11)`** | **`5`** | **`2` (Wief.)** | **`0.51193`** | **`0.51476`** | **`0.33690`** | **`0.32559`** | `3/10` (`0.3000`) | `0.39875` | `2/5` | **`0.83740`** | **`0.84000`** |
| `(5, 11)` | `5` | `1` (ctrl) | `0.48877` | `0.50219` | `0.29236` | `0.30121` | `3/10` (`0.3000`) | `0.39875` | `2/5` | **`0.43865`** | **`0.44000`** |
| `(5, 13)` | `4` | `1` | `0.49872` | `0.51019` | `0.28562` | `0.29702` | `7/24` (`0.2917`) | `0.50038` | `1/2` | `0.54257` | **`0.54167`** |

#### Exact $O(1)$ Offset Verification Across All 4 Maps (`200,000` 60-bit upward steps per map, `[C]`)

| $(q, p)$ ($e, v_p$) | `3x+1` Emp / Exact ($\mathbb{P}$) | `3x-1` Emp / Exact ($\mathbb{P}$) | `3x+5` Emp / Exact ($\mathbb{P}$) | `5x+1` Emp / Exact ($\mathbb{P}$) |
|---|---|---|---|---|
| `(2, 5)` (`4, 1`) | `0.6256` / `0.6250` (`1/2`) | `0.0000` / `0.0000` (`0`) | `0.6216` / `0.6250` (`1/2`) | `0.0000` / `0.0000` (`0`) |
| `(2, 7)` (`3, 1`) | `0.0000` / `0.0000` (`0`) | `0.3893` / `0.3889` (`1/3`) | `0.3898` / `0.3889` (`1/3`) | `0.7784` / `0.7778` (`2/3`) |
| `(2, 11)` (`10, 1`) | `0.4408` / `0.4400` (`2/5`) | `0.4397` / `0.4400` (`2/5`) | `0.4425` / `0.4400` (`2/5`) | `0.6636` / `0.6600` (`3/5`) |
| `(3, 7)` (`6, 1`) | `0.0000` / `0.0000` (`0`) | `0.7778` / `0.7778` (`2/3`) | `0.7786` / `0.7778` (`2/3`) | `0.3910` / `0.3889` (`1/3`) |
| **`(3, 11)` (`5, 2` Wief.)** | **`0.8374` / `0.8400` (`2/5`)** | **`0.8389` / `0.8400` (`2/5`)** | **`0.8396` / `0.8400` (`2/5`)** | **`0.4195` / `0.4200` (`1/5`)** |
| `(5, 11)` (`5, 1` ctrl) | `0.4386` / `0.4400` (`2/5`) | `0.4389` / `0.4400` (`2/5`) | `0.4402` / `0.4400` (`2/5`) | `0.2198` / `0.2200` (`1/5`) |

Every single one of the `32` `(map, q, p)` entries matches Theorem 3.1 to `±0.0036` (pure $1/\sqrt{200{,}000}$ Monte Carlo error).

---

## Pillar 4 — Complete `404`-Cycle (`5,943` Nodes) + `3` `5x+1` Cycles Quantum-Integer Atlas & Honest Global Barrier

### 4.1 Canonical `404`-Cycle + `3` `5x+1` Gate-0 Quantum-Integer Atlas (`p4_404_cycles_q_atlas.c`, `[C]`)

Exhaustive enumeration of all primitive nontrivial positive cycles of `3x ± d` ($|d| \le 299$, $\gcd(|d|, 6) = 1$, $x_{\min} \le 200{,}000$, $K \ge 2$) recovers the exact canonical benchmark: **`404` cycles, `5,943` edges (`3,461` upward + `2,482` downward), $\max K = 89$, $\max x = 2{,}277{,}097$**, plus all **`3` primitive positive `5x+1` cycles (`8` edges: `{1,3}`, `{13,33,83}`, `{17,43,27}`)**.

| `3x+1`-Killed Quantum Property (`[P]`) | `3x+1` Nontrivial | Pure `3x ± d` (`/404`) | Pure `5x+1` (`/3`) | Representative Gate-0 Witnesses |
|---|---:|---:|---:|---|
| Universal odd-$q$ $2$-adic isometry $v_2(G_{-1}) = v_2(C_t)$ | Exact (`0` errs) | `0 / 5,943` errs | `0 / 8` errs | Pure $v_2(G_{-1},\text{up}) \le 3$: **`42/404`** + **`3/3`** `5x+1` |
| **Pure $v_3(G_{-1}, \text{up}) = 0$** (Thm 2.2, Mod-27, $\mu^* \ge 8/5$) | **0** | **`16 / 404`** (`13` all-step) | **`1 / 3`** | `3x-11 {19}`, `3x+5 {19,31,49}`, `3x+7 {5}`, `3x+17 {1,5}` *(vs `C258` `10/404` + `0/3`!)* |
| **Jump Locus $N_0 < K_0 \pmod 3$** (`q=2: p=7`, `q=3: p=13`, `q=5: p=31`) | **0** | **`13 / 404`** up (`5` all) | **`2 / 3`** up (`1` all) | `3x-139 {min=3767}` |
| **Jump Locus $N_0 < K_0 \pmod 5$** (`q=2: p=31`, `q=3: p=11`, `q=5: p=11,71`) | **0** | **`11 / 404`** up (`5` all) | `0 / 3` | `3x+5 {23, 37, 29}` |
| **Jump Locus $N_0 < K_0 \pmod 6$** (`q=3: p=7`, `q=5: p=7`) | **0** | **`13 / 404`** up (`5` all) | **`1 / 3`** up (`1` all) | `3x-139 {min=3767}` |
| **Pure $5 \nmid G_2, 5 \nmid G_3$** (Thm 2.5, $e=4$, `0` upward steps!) | **0** | **`20 / 404`** up (`16` all) | **`1 / 3`** | **`3x-1 {5, 7}`** (`N_0 \ge K_0` alone hits **`147/404 = 36.4%`**!) |
| **Pure $13 \nmid G_5$** (Thm 2.5, $e=4$) | **0** | **`23 / 404`** up (`20` all) | **`2 / 3`** | `3x-49 {65}` |
| **Pure $17 \nmid G_2$** (Thm 2.5, $e=8$) | **0** | **`13 / 404`** up (`12` all) | **`2 / 3`** | `3x-49 {65}` |
| **Pure $13 \nmid G_2$** (Thm 2.5, $e=12$) | **0** | **`25 / 404`** up (`23` all) | **`3 / 3`** | `3x-17 {73}` |
| **Pure $73 \nmid G_3$** (Thm 2.5, $e=12$) | **0** | **`47 / 404`** up (`38` all) | **`3 / 3`** | `3x-29 {109}` (**`11.6%`** of all `404` cycles!) |
| **Pure $17 \nmid G_3, 17 \nmid G_5$** (Thm 2.5, $e=16$) | **0** | **`17 / 404`** up (`16` all) | **`2 / 3`** | `3x-11 {19}` |
| **Pure $41 \nmid \widetilde{G}_2, 41 \nmid \widetilde{G}_5$** (Thm 2.5, $e=20$, all-step) | **0** | **`24 / 404`** all | **`1 / 3`** | **`3x-1 {5, 7}`** |
| **Pure $29 \nmid G_2$** ($e=28$) / **$37 \nmid G_2$** ($e=36$) / **$53 \nmid G_2$** ($e=52$) | **0** | **`31 / 30 / 35` of `404`** | **`1 / 1 / 2` of `3`** | `3x-115 {227}`, `3x-17 {73}`, `3x-49 {65}` |

#### Class A / B / C Divisibility of $[x_t]_q$ Across All `5,943` `3x ± d` + `8` `5x+1` Nodes ($p \le 500$, `[C]`)

- **`q = 2` (`65` Class A, `11` Class B, `18` Class C primes $\le 500$):** `3x ± d` hits: **Class A = `0 / 5,943`**, **Class B = `0 / 5,943`**, Class C = `3,913` (`0` pure cycles; top Class C: $p = 31, e = 5 \to 924 / 5{,}943$). **Gate-0 `5x+1`:** Class B hits **`3 / 3` (`100%`)** of the `5x+1` cycles at $p = 7$ ($e = 3$, `4` node hits across `8` nodes)!
- **`q = 3` (`60` Class A, `8` Class B, `25` Class C):** `3x ± d` hits: **Class A = `0`**, **Class B = `0`**, Class C = `3,119` (`0` pure; top: $p = 11, e = 5 \to 924 / 5{,}943$). **`5x+1`:** Class B hits **`3 / 3`** cycles at $p = 13$ ($e = 3$, `5` node hits).
- **`q = 5` (`58` Class A, `13` Class B, `22` Class C):** `3x ± d` hits: **Class A = `0`**, **Class B = `0`**, Class C = `4,084` (`0` pure; top: $p = 11, e = 5 \to 924 / 5{,}943$). **`5x+1`:** Class B hits **`3 / 3`** cycles at $p = 31$ ($e = 3$, `7` node hits).
- **Wieferich `(q = 3, p = 11, e = 5)` Audit (`3,461` upward cycle steps):** `1,431 / 3,461` (`41.35%`) jump (`0` errors with $v_{11} < 2$!), `832` steps have $v_{11} = 1$ (pure base-11 carry without jump); exact $v_{11}(G_3)$ histogram (`0..6, 7+`): `694, 832, 842, 681, 335, 70, 7, 0`.

---

### 4.2 Honest Global Barrier (`[H]`)

Continent 290 (`Test 317`) establishes a rich, completely exact $q$-analog / Gaussian-binomial obstruction theory — lifting `3x+1` cleanly into $\mathbb{Z}[q]$, discovering the $q = 3$ Quadratic Reciprocity Entanglement Anomaly, universal odd-$q$ $2$-adic isometry, universal $3 \nmid G_q$ exclusion via Dual Mod-27, the exact $v_p(N_1 - K_1)$ correction to $q$-Legendre–Kummer, the complete all-$e$ jump-locus classification (`e in {2, 3, 5, 6}` vs. `{-5, -7}`), and `22` zero-float `-1` Trap-Excision exclusions of pure $p \nmid \widetilde{G}_q$.

Nevertheless, the global barrier against eliminating generic large `3x+1` cycles or divergent orbits is sharp and structural (`[H]`):
1. **Factorization Wall (`q`-Lucas $\oplus$ Base-$p$ Kummer):** By Theorem 2.3, every $p$-adic valuation $v_p\binom{x_{t+1}}{x_t}_q$ decomposes completely into (i) a finite mod-$e$ order comparison $N_0 < K_0$ and (ii) the ordinary base-$p$ Kummer carry count $c_p(K_1, N_1 - K_1)$ on $\lfloor x_t / e \rfloor$.
2. **Haar Neutrality on Bulk Orbits:** On any hypothetical cycle with $x_{\min} > 2^{68}$ or any divergent orbit, $x_t \bmod e$ visits all coprime residue classes with positive density (avoiding both pure $N_0 < K_0$ and pure $N_0 \ge K_0$), while Theorem 3.1 proves typical upward steps carry $v_p(G_q(x_t)) \approx \frac{1}{2}\log_p x_t + \Delta_{p,q}$ ($\gg 1$), exponentially far above the $O(1)$ zero-carry exclusion zone.
3. **Cyclotomic Lift Equivalence:** While Theorem 1.1 lifts the entire trajectory into $\mathbb{Z}[q]$ with pairwise coprime $[x_t]_q$ and $[x_{t+1}]_q$, evaluating $\Phi_d(q)$ along the orbit imposes no global inequality beyond the ordinary exponent dynamics $3x_t + 1 = 2^{a_t} x_{t+1}$.

This cleanly closes **Continent 290 (`Elimination Filter Test 317` — 290 Continents Milestone)**.

---

## Reproducibility & Replay Manifest

All proofs and numerical certifications are reproduced by running `bash replay.sh` (all scripts executed individually under `(ulimit -v 240000 && timeout 12s ...)`):
- **`p1_qint_identity_and_primes.py`:** Symbolic $\mathbb{Z}[q]$ & numerical identity verification (`100` steps, `0` errors), exact Three-Way Prime Partition across `5,133` primes $p \le 50{,}000$, and `50,000`-step quantum-quotient $Q_q$ LTE verification (`0` errors).
- **`p2_q_binom_and_karp.py`:** Exact $q = -1$ collapse & odd-$q$ $2$-adic isometry (`0` errors), $v_3(G_{-1}) = 0$ Family I $\cup$ II audit (`78` solutions $\le 10^6$), direct big-integer Gaussian binomial check (`119,280` checks, `0` errors), and zero-float big-integer Karp certifications across `e in [2..60]` and `4 | e <= 100`.
- **`p3_scaling_and_wieferich.c`:** Compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings/errors); `200,000` 60-bit upward steps across all `4` maps + `20,000` 110-bit `3x+1` steps certifying $\kappa_{p,q} = 1/2$, variance anomalies, exact $\Delta_{p,q}$, and the $(q=3, p=11)$ Wieferich jump.
- **`p4_404_cycles_q_atlas.c`:** Compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings/errors); canonical `404`-cycle (`5,943` edges) + `3` `5x+1` (`8` edges) quantum-integer atlas (`0.49 s`).
- **`replay.sh`:** End-to-end automated build, memory/timeout-guarded execution, and zero-error assertion gate (`11.36 s`, `exit 0`).
