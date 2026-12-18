# Wave 153B — Continent 279 (Paley Tournaments: Mod-24 Bilateral `50%/50%` Kills & Chebotarev `p=563` Refutation, All-$\mathbb{N}$ Forward Divisibility Rigidity, Bitmask Kill, & $+\infty \to 13$ Odd-Schur Collapse, Test 306) & Continent 280 *(280 Continents Milestone)* (Bandt–Pompe Ordinal Patterns & Exact Dyadic Collapse, Knuth Pattern-Avoiding Kills, & Sylow-2 Wreath-Product / Universal Sign-Stabilization of $Q_k \in S_{2^k}$, Test 307)

> **Wave:** 153B (Continents `279–280` — **280 Continents Milestone**, Elimination Filter Tests `306–307`, **Candidate Dossier `#106`**)  
> **Methodology:** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) (Stage-1 exact-arithmetic C11 & Python fast-kill + proof construction, `0` LOC Lean)  
> **Status:** Both sub-tracks independently replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero warnings, zero errors) and hygiene-clean.

---

## Part I — Continent 279 (Test 306): Paley Tournaments, Divisibility & Bitmask Posets, & Coupled Collatz–Ramsey / van der Waerden / Odd-Schur Obstructions

# Wave 153B-A — Continent 279 (Elimination Filter Test 306): Paley Tournaments $T_p$ ($p \equiv 3 \pmod 4$, `-1`-Barrier-Free Bilateral Step Orientation), Divisibility & Bitmask Sperner/Dilworth Posets, and Coupled Collatz–Ramsey / van der Waerden / Odd-Schur Obstructions

**Wave:** 153B-A (Stage-1 Exploration Report — Elimination Filter Test `306`, `0` LOC Lean)  
**Status:** Independently replay-verified (`p1_paley_haar_and_scan.c`, `p1_paley_certify.py`, `p2_posets_and_divisibility.c`, `p2_exact_divisibility_proofs.py`, `p3_coupled_ramsey_chromatic.c`; all C11 binaries compiled under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` with `0` warnings and `0` errors; every binary and script passes `(ulimit -v 240000 && timeout 12s ...)`; `replay.sh` total wall-clock `10.62 s`, exit code `0`).

**Epistemic Tags:** `[P]` proved mathematically (unconditional algebraic, number-theoretic, combinatorial, or exact zero-float finite-state proof); `[C]` certified by exact computation over a stated domain; `[R: ...]` established external theorem/literature; `[H]` heuristic or global structural barrier.

---

## 1. Executive Summary & Headline Verdict

| # | Headline Discovery | Tag | Verified Quantitative Summary |
|---|---|---|---|
| **1** | **Sharp Mod-24 Paley Tournament Dichotomy & `26 / 26` Bilateral `50%/50%` Unconditional Kills ($7 \le p \le 500$, $\Delta = \infty$)** | `[P]` + `[C]` | Because $\sigma_p(x_t) = \left(\frac{x_{t+1}-x_t}{p}\right) = 0$ at every fixed point (automatically killing both `+1` and `-1`), Paley tournament antisymmetry kills `{-5,-7}` for all $p \equiv 3 \pmod 4$, and consecutive $a_t = a_{t+1} = 1$ steps flip $\sigma_p$ by $\left(\frac{6}{p}\right)$, **all `26 / 26` primes $p \equiv 7, 11 \pmod{24}$ in $[7, 500]$** are **bilaterally killed** (`52/98` orientations: `1` DAG at $p=7, +1$ plus `51` pure big-integer Bellman–Ford potentials $\Phi$ with `2**P > 3**Q`, `1,631,143` sound core edges incl. $p=563$, max $X_{\mathrm{crit}} = 11$ in $[7,500]$, zero Baker/Rhin/Barina), while **all `23 / 23` primes $p \equiv 19, 23 \pmod{24}$** have $\mu^* = 1$ identically (`[P]`). Bonus $p=3$ is a bilateral DAG kill (max run length `2`). Exact sign-conjugacy `3x+1` $\leftrightarrow$ `3x-1` certified across `49/49` primes (`0` mismatches). |
| **2** | **Refutation of Naive 100% Extrapolation: Exact Rational 7-Cycle Chebotarev Obstruction at $p = 563$ & Large-Deviations Threshold $\alpha_c = 1.7126$** | `[P]` + `[C]` + `[R]` + `[H]` | For $p \equiv 7, 11 \pmod{24}$, forbidding consecutive `(1,1)` pushes the random-graph critical cycle mean to $\alpha_c = 1.712633 > \log_2 3 = 1.584963$ (saddle factor `0.7419 < 1`), explaining `26/26` bilateral kills below `500`. Yet at the **very first** $p \equiv 7, 11 \pmod{24}$ past `500` — **$p = 563 \equiv 11 \pmod{24}$** — the rational `3x+1` 7-cycle $w = (1,2,1,2,1,2,2)$ ($|D| = 139$, $B = 3{,}767$, $S/K = 11/7 < \log_2 3$) embeds 100% into $\sigma_{563} = -1$, producing a **unilateral survivor** ($\mu^*(+1) = 8/5$ killed vs $\mu^*(-1) = 11/7$ surviving) and a positive-density Chebotarev family (also $p = 4{,}931$, `[R: Chebotarev 1926]`). |
| **3** | **Exact Closed-Form Paley Haar Bias & $\Theta(1)$ Four-Way Lag-1 Autocorrelation Law** | `[P]` + `[C]` | Proved $\mathbb{E}_{\mathrm{Haar}}[\sigma_p] = \left(\frac{qd}{p}\right)\frac{2^{d_p - k_0}}{2^{d_p}-1}$ if $2^{k_0}\equiv q \pmod p$ else `0` (exact `49/49` match, e.g. `+4/1023` on `3x+1, p=11`, `+64/1023 = +6.256%` on `5x+1, p=11`), and **$\Theta(1)$ lag-1 autocorrelation** caused by diagonal discriminant collapse $AD - BC = d\cdot 2^j(2^k - 2^j) \equiv 0 \iff j \equiv k \pmod{d_p}$, yielding four asymptotic phases on `3x ± d`: **$-1/3$ ($7\bmod 24$), $-1/5$ ($11\bmod 24$), $+1/5$ ($19\bmod 24$), $+1/3$ ($23\bmod 24$)** (`0` exact rational discrepancies across `12/12` primes $\le 100$; 5-digit empirical agreement across `500,000` independent steps on `3x+1, 3x-1, 3x+5, 5x+1`). |
| **4** | **All-$\mathbb{N}$ Forward Divisibility Rigidity ($r = 1\dots 10$), Exact Lag-2 Backward Bijection, & Binary-Carry Bitmask Kill (`x <=_2 T(x)` Empty)** | `[P]` + `[C]` | Proved **all-$\mathbb{N}$** finiteness and exact enumeration of $x \mid T^r(x)$ ($x > 1$ odd) on `3x+1` (`27,744` compositions): **ZERO solutions in $\mathbb{N}_{\mathrm{odd}}\setminus\{1\}$ for $r \in \{1,2,3,4,5,6,7,8,10\}$** and **UNIQUE solution $x = 31 \to T^9(31) = 155 = 5\cdot 31$ at $r = 9$** (contrasting with `{5,7}` at $r=2$ on `3x-1`, `{5}` on `3x+5`, `{3}` on `5x+1`). Proved exact closed-form bijection $x_0 = (2^{a_0+a_1}x_2 - 2^{a_0} - 3)/9$ for all Lag-2 backward hits (`38/38` up to $10^6$, `0` mismatches). Proved in 5 lines that **$x \subseteq_2 T(x)$ has ZERO solutions with $x > 1$ in all of $\mathbb{N}_{\mathrm{odd}}$ on `3x+1`** (`0/499,999`, vs `6,764 / 2,585 / 1,815` on `3x-1 / 3x+5 / 5x+1`), plus the Moser–de Bruijn backward submask theorem (`105/105`) and certified length-4 backward chain `416999329191253 -> 9544357205 -> 218453 -> 5 -> 1`. |
| **5** | **Coupled Chromatic Numbers ($\chi = 3$), Triangle-Freeness Criterion, & $+\infty \to 13$ Collatz–Odd-Schur / `71 -> 33` Collatz–vdW Collapses** | `[P]` + `[C]` | Certified exact $\chi = 3$ on $\{3,\dots,20{,}001\}$ ($V = 10{,}000$) for all 10 coupled graphs $G_T \cup G_{\times p}$ ($p \in \{3,5,7,11,13\}$) and $G_T \cup G_{+2k}$ ($k \in \{1..5\}$), with global `[P]` bound $\chi \le 4$, exact all-$\mathbb{N}$ triangle-freeness of $G_T \cup G_{\times p}$ for $p \in \{3,5,11,13\}$ vs `5` exact triangles in $G_T \cup G_{\times 7}$ ($9\cdot 7 + 1 = 2^6$), and sharp mod-4 3-core split (`0` for $+2,+6,+10$ vs `3,989` for $+4$ and `55` for $+8$). Proved pure odd 3-sum Schur has $S_{\mathrm{odd}}^{(3)}(2) = +\infty$ (via $x \bmod 4$), whereas adding `3x+1` edges collapses $+\infty \to 13$ (weak, `M=6`, 4-line unit-propagation proof) and $+\infty \to 29$ (strict, `M=14`), while slashing $W(4;2) = 71$ (`M=35`) down to $W_T(4;2) = 33$ (`M=16`, `-54.3%`) and $W_T(3;2) = 17$ (`M=8`, vs pure `19`). |
| **6** | **Complete `404`-Cycle (`5,943` Nodes) + `5x+1` Gate-0 & Poset/AP Atlas** | `[P]` + `[C]` + `[H]` | Across all `404` primitive `3x ± d` cycles: **`35/404`** (`153` pairs, all $p \nmid d$) + **`2/3`** `5x+1` cycles live inside `3x+1`-killed bilateral Paley orientations (Gate-0 non-vacuity passed; `0/404` at $p=3, 7$); **`305/404` (`75.50%`)** are Behrend–Erdős primitive sets (`319/404 = 78.96%` on $C\setminus\{1\}$; max $h_{\mid}=4$, max $w_{\mid}=80$, max Erdős sum `0.2692` vs Lichtman `1.6366`); **`90/404` (`22.28%`)** are Boolean Sperner antichains (max $h_2=7$, max $w_2=54$); **`291/404` (`72.03%`)** are 3-AP-free Salem–Spencer sets, with **`4` embedded 6-APs** (`0` 5-APs, all steps $\equiv 0 \pmod 6$ as proved in 2 lines). Global barrier `[H]` cleanly isolated (`Test 306`). |

---

## 2. Pillar 1 — `-1`-Barrier-Free Paley Tournament Step Orientation $\sigma_p(x_t)$ ($p \equiv 3 \pmod 4$)

### 2.1 Exact Algebraic Laws: Automatic Fixed-Point & 2-Cycle Exclusion, Sign-Conjugacy, and Consecutive `a = 1` Flip (`[P]`)

For any odd prime $p \equiv 3 \pmod 4$, $\left(\frac{-1}{p}\right) = -1$, so the **Paley tournament $T_p$** on vertex set $\mathbb{F}_p$ directs an arc $u \to v$ if and only if $\left(\frac{v - u}{p}\right) = +1$, with the opposite tournament $T_p^{\mathrm{op}}$ given by $\left(\frac{v - u}{p}\right) = -1$. Along any odd accelerated Syracuse step $2^{a_t} x_{t+1} = q x_t + d$ ($a_t = v_2(q x_t + d) \ge 1$), define the **Paley arc orientation**:
$$\sigma_p(x_t) := \left(\frac{x_{t+1} - x_t}{p}\right) = \left(\frac{2}{p}\right)^{a_t} \left(\frac{(q - 2^{a_t}) x_t + d}{p}\right) \in \{-1, 0, +1\}.$$

**Theorem 1.1 (Universal Fixed-Point, 2-Cycle, and Sign-Conjugacy Laws, `[P]`):**
Let $p \equiv 3 \pmod 4$ be prime and $\varepsilon \in \{+1, -1\}$.
1. **Automatic `-1` and Fixed-Point Exclusion:** At any fixed point $x_{t+1} = x_t$ of $T_{q,d}$ (including both $x = +1$ and $x = -1$ on `3x+1`), $x_{t+1} - x_t = 0 \implies \sigma_p(x_t) = 0 \notin \{+1, -1\}$. Unlike single-residue quadratic/power-residue sets (where $-1 \in \mathrm{QR}_p$ or $\mathrm{QNR}_p$ blocks one half of $\mathbb{F}_p^\times$), **both** $\sigma_p = +1$ and $\sigma_p = -1$ (each of asymptotic step density $1/2$) automatically exclude every fixed point for every $p \equiv 3 \pmod 4$.
2. **Automatic 2-Cycle Exclusion:** Along any 2-cycle $\{u, v\}$ ($u \ne v$), $(u - v) = -(v - u)$, so $\sigma_p(v) = \left(\frac{-1}{p}\right)\sigma_p(u) = -\sigma_p(u)$. Hence no 2-cycle (in particular neither `{-5, -7}` on `3x+1` nor `{5, 7}` on `3x-1` nor `{1, 3}` on `5x+1`) can ever lie in $\sigma_p = \varepsilon$.
3. **Exact Sign-Conjugacy Isomorphism:** Under $x \mapsto -x$, $T_{q,+d}(x) \mapsto -T_{q,-d}(-x)$ with identical valuation $a_t$, while $(x_{t+1}-x_t) \mapsto -(x_{t+1}-x_t)$. Because $\left(\frac{-1}{p}\right) = -1$,
   $$\sigma_p^{(q,-d)}(-x_t) = -\sigma_p^{(q,+d)}(x_t),$$
   yielding an exact weight-preserving graph isomorphism $G_{p,+1}^{(q,+d)} \cong G_{p,-1}^{(q,-d)}$ and $G_{p,-1}^{(q,+d)} \cong G_{p,+1}^{(q,-d)}$.
4. **Multiplicative $d$-Scaling Duality:** For $p \nmid d$, the bijection $x \mapsto d x \pmod p$ induces an exact weight-preserving isomorphism $G_{p,\varepsilon}^{(q,+1)} \cong G_{p,\varepsilon\left(\frac{d}{p}\right)}^{(q,+d)}$. In particular, whenever $p$ bilaterally kills `3x+1` ($\mu^* > \log_2 3$ for both $\varepsilon = \pm 1$), **both** orientations of `3x + d` ($p \nmid d$) share the exact same two minimum cycle means $> \log_2 3$.

**Theorem 1.2 (Sharp Mod-24 Dichotomy via the Consecutive-`a = 1` Flip Law, `[P]`):**
Let $p \ge 5$ be prime with $p \equiv 3 \pmod 4$ and consider `3x+1`. Suppose $x_t$ and $x_{t+1}$ both satisfy $a_t = a_{t+1} = 1$. Then:
$$x_{t+1} - x_t = \frac{x_t + 1}{2}, \qquad x_{t+2} - x_{t+1} = \frac{x_{t+1} + 1}{2} = \frac{3}{2}\cdot\frac{x_t + 1}{2},$$
and therefore
$$\sigma_p(x_{t+1}) = \left(\frac{3/2}{p}\right) \sigma_p(x_t) = \left(\frac{6}{p}\right) \sigma_p(x_t).$$
By quadratic reciprocity, for $p \equiv 3 \pmod 4$, $\left(\frac{6}{p}\right) = +1 \iff p \equiv 19, 23 \pmod{24}$ and $\left(\frac{6}{p}\right) = -1 \iff p \equiv 7, 11 \pmod{24}$. Consequently:
1. **Universal Survival of $p \equiv 19, 23 \pmod{24}$ ($\mu^* = 1$):** Pick any $u_0 \in \mathbb{F}_p^\times$ with $\left(\frac{u_0/2}{p}\right) = \varepsilon$. Then the affine orbit $x_t \equiv -1 + u_0 (3/2)^t \pmod p$ forms a closed weight-$1$ cycle of length $\operatorname{ord}_p(3/2)$ inside $G_{p,\varepsilon}$, proving $\mu^*(G_{p,\varepsilon}) = 1$ identically for **every** prime $p \equiv 19, 23 \pmod{24}$ and both $\varepsilon \in \{\pm 1\}$.
2. **Universal No-`(1,1)` & Negative 7-Cycle Kill on $p \equiv 7, 11 \pmod{24}$:** Whenever $p \equiv 7, 11 \pmod{24}$, $\sigma_p(x_{t+1}) = -\sigma_p(x_t)$ on consecutive $a = 1$ steps. Hence **zero** orbits staying in $\sigma_p = \varepsilon$ can ever take two consecutive $a = 1$ steps ($\mu^* \ge 3/2$ automatically). In particular, the negative `3x+1` 7-cycle `{-17, -25, -37, -55, -41, -61, -91}` (which takes two consecutive $a = 1$ steps `-17 -> -25 -> -37`) is **automatically killed** for every prime $p \equiv 7, 11 \pmod{24}$ in both orientations.

**Theorem 1.3 (Bonus $p = 3$ Bilateral DAG Kill, `[P]`):**
For $p = 3$ and any $3x + d$ with $3 \nmid d$ (in particular `3x+1`), $x_{t+1} \equiv 2^{-a_t} d \equiv (-1)^{a_t} d \pmod 3$, so $x_{t+1} \in \{1, 2\} \pmod 3$ for all $t \ge 1$. For `3x+1`:
- Under $\sigma_3 = +1$: the only transitions in $\mathbb{F}_3$ are $0 \xrightarrow{a \text{ even}} 1 \xrightarrow{a \text{ odd}} 2$, where residue $2$ has out-degree $0$ (since $x_{t+2} - 2 \in \{0, 2\} \not\equiv 1 \pmod 3$).
- Under $\sigma_3 = -1$: the only transitions in $\mathbb{F}_3$ are $0 \xrightarrow{a \text{ odd}} 2 \xrightarrow{a \text{ even}} 1$, where residue $1$ has out-degree $0$.
Thus both $G_{3,+1}$ and $G_{3,-1}$ are **DAGs** ($S' = \emptyset$): no `3x+1` orbit can maintain constant $\sigma_3 = \pm 1$ for even **3 consecutive steps**, and no nontrivial `3x ± d` ($3 \nmid d$) cycle of any length can live in $\sigma_3 = \pm 1$ (verified `0/404`).

---

### 2.2 Zero-Float Exact-Integer Automaton Census ($7 \le p \le 500$ and Extended $p \le 620$) (`[P]` + `[C]`)

**Soundness of the Paley Automaton $G_{p,\varepsilon}$ (`[P]`):**
On full vertex set $\mathbb{F}_p = \{0, 1, \dots, p-1\}$ (no residues excluded!), let $d_p = \operatorname{ord}_p(2)$.
- If $3u + 1 \not\equiv 0 \pmod p$, as $a$ ranges over $\{1, \dots, d_p\}$, the residues $v \equiv (3u+1) 2^{-a} \pmod p$ are $d_p$ distinct nonzero elements of $\mathbb{F}_p^\times$; we add directed edge $u \to v$ of weight $w = a$ iff $\left(\frac{v-u}{p}\right) = \varepsilon$. Every real step $x_t \to x_{t+1}$ with $x_t \equiv u, x_{t+1} \equiv v \pmod p$ satisfies $a_t \equiv a \pmod{d_p} \implies a_t \ge w(u \to v)$.
- If $3u + 1 \equiv 0 \pmod p$, then $x_{t+1} \equiv 0 \pmod p$ for all $a_t \ge 1$, so we add edge $u \to 0$ of weight $w = 1$ iff $\left(\frac{-u}{p}\right) = \left(\frac{3}{p}\right) = \varepsilon$.

Let $S' \subseteq \mathbb{F}_p$ be the maximal forward-infinite core (iteratively deleting out-degree-$0$ vertices). If $S' = \emptyset$ (DAG), every orbit exits $\sigma_p = \varepsilon$ in $\le p-1$ steps. Otherwise, if there exist integers $P, Q \ge 1$ with **$2^P > 3^Q$** and an integer potential $\Phi : S' \to \mathbb{Z}$ satisfying
$$Q \cdot w(u \to v) + \Phi(u) - \Phi(v) \ge P \qquad \forall (u \to v) \in E(G_{p,\varepsilon}|_{S'}),$$
then every infinite `3x+1` orbit maintaining $\sigma_p(x_t) = \varepsilon$ satisfies $\sum_{t=0}^{N-1} a_t \ge \frac{P}{Q} N - \frac{\operatorname{span}(\Phi)}{Q}$, forcing $\liminf_{t \to \infty} x_t \le X_{\mathrm{crit}} := \max\{X \ge 1 : (3X+1)^Q \ge X^Q 2^P\}$. This unconditionally kills **all divergent orbits** ($\Delta = \infty$, zero Baker/Rhin/Barina) and, once every odd $3 \le x \le X_{\mathrm{crit}}$ is directly traced to `1`, unconditionally kills **all nontrivial positive `3x+1` cycles**.

Independently certified in C11 (`p1_paley_haar_and_scan.c`, exact Karp DP + `3x-1` sign-conjugacy cross-check) and in pure big-integer Python (`p1_paley_certify.py`, zero floats, exact `2**P > 3**Q` and per-edge potential check across **`1,631,143` sound core edges** including $p = 563$):

- **`7 <= p <= 500` (`49` primes $p \equiv 3 \pmod 4$):**
  - **`26 / 26` (`100.0%`)** of primes $p \equiv 7, 11 \pmod{24}$ are **BILATERALLY KILLED** (`52 / 98` orientations: `1` DAG at $p=7, +1$ + `51` finite potentials; max $\operatorname{span}(\Phi) = 142$, max $X_{\mathrm{crit}} = 11$, tightest $\mu^* = 13/8 = 1.625$ at $p = 179, \varepsilon = -1$).
  - **`0 / 23` (`0.0%`)** of primes $p \equiv 19, 23 \pmod{24}$ are killed (`46 / 46` orientations have exact $\mu^* = 1/1$).
  - Sign-conjugacy `3x+1` $\leftrightarrow$ `3x-1` verified with **`0 / 49` mismatches**.

| $p$ | $p \bmod 24$ | $\mu^*(+1)$ | $\mu^*(-1)$ | Status | $p$ | $p \bmod 24$ | $\mu^*(+1)$ | $\mu^*(-1)$ | Status |
|---:|---:|---:|---:|---|---:|---:|---:|---:|---|
| `3` (bonus) | `3` | `DAG` | `DAG` | **Bilateral DAG** | `223` | `7` | `12/7` | `63/31` | **Bilateral Kill** |
| `7` | `7` | `DAG` | `2/1` | **Bilateral Kill** | `227` | `11` | `7/4` | `7/4` | **Bilateral Kill** |
| `11` | `11` | `5/3` | `2/1` | **Bilateral Kill** | `251` | `11` | `39/22` | `5/3` | **Bilateral Kill** |
| `31` | `7` | `13/6` | `19/9` | **Bilateral Kill** | `271` | `7` | `37/20` | `40/21` | **Bilateral Kill** |
| `59` | `11` | `5/3` | `5/3` | **Bilateral Kill** | `347` | `11` | `5/3` | `5/3` | **Bilateral Kill** |
| `79` | `7` | `15/8` | `2/1` | **Bilateral Kill** | `367` | `7` | `35/18` | `23/12` | **Bilateral Kill** |
| `83` | `11` | `26/15` | `12/7` | **Bilateral Kill** | `419` | `11` | `5/3` | `5/3` | **Bilateral Kill** |
| `103` | `7` | `41/20` | `15/8` | **Bilateral Kill** | `439` | `7` | `7/4` | `20/11` | **Bilateral Kill** |
| `107` | `11` | `17/10` | `5/3` | **Bilateral Kill** | `443` | `11` | `17/10` | `5/3` | **Bilateral Kill** |
| `127` | `7` | `31/16` | `23/12` | **Bilateral Kill** | `463` | `7` | `7/4` | `9/5` | **Bilateral Kill** |
| `131` | `11` | `7/4` | `7/4` | **Bilateral Kill** | `467` | `11` | `5/3` | `5/3` | **Bilateral Kill** |
| `151` | `7` | `12/7` | `9/5` | **Bilateral Kill** | `487` | `7` | `11/6` | `13/8` | **Bilateral Kill** |
| `179` | `11` | `5/3` | `13/8` | **Bilateral Kill** | `491` | `11` | `33/20` | `23/13` | **Bilateral Kill** |
| `199` | `7` | `33/17` | `31/16` | **Bilateral Kill** | **`563`** *(>500)* | **`11`** | **`8/5`** | **`11/7`** | **UNILATERAL (`-1` SURV)** |
| `587` *(>500)* | `11` | `42/25` | `12/7` | **Bilateral Kill** | `607` *(>500)* | `7` | `55/28` | `9/5` | **Bilateral Kill** |

---

### 2.3 Large-Deviations Threshold $\alpha_c = 1.7126$ & Refutation of Naive 100% Extrapolation at $p = 563$ (`[P]` + `[C]` + `[R]` + `[H]`)

**Why `26 / 26` Below `500` Are Bilaterally Killed (`[H]`):**
In a random density-$1/2$ weighted digraph with edge weights $w \in \{1, 2, \dots\}$ and forbidden `(1,1)` transitions, the exponential transfer matrix on states $\{\text{last} \ne 1, \text{last} = 1\}$ is
$$M(z) = \frac{1}{2}\begin{pmatrix} \frac{z^2}{1-z} & z \\ \frac{z^2}{1-z} & 0 \end{pmatrix}, \qquad z = e^{-\beta} \in (0, 1).$$
For pure $\{1,2\}$-edges alone, the branching spectral radius is $\rho\begin{pmatrix}1/2 & 1/2 \\ 1/2 & 0\end{pmatrix} = \frac{1+\sqrt 5}{4} \approx 0.8090 < 1$ (subcritical!). Across all weights $w \ge 1$, minimizing $\lambda_{\max}(M(z)) / z^{\log_2 3}$ yields **`0.741906 < 1`** (at $z = 0.049$), with critical random-graph cycle-mean threshold **$\alpha_c = 1.712633 > \log_2 3 = 1.584963$** — explaining why the observed minimum cycle means cluster tightly around `1.65–1.85` across all `26/26` primes below `500`.

**Exact Refutation of Naive "100% for All $p \equiv 7, 11 \pmod{24}$" (`Theorem 1.4`, `[P]` + `[C]` + `[R: Chebotarev 1926]`):**
Because `(1,2,1,2,1,2,2)` has **no consecutive `(1,1)`** yet satisfies $K = 7$, $S = 11$, **$S/K = 11/7 = 1.57143 < \log_2 3 = 1.58496$**, its exact `3x+1` rational cycle has $D = 2^{11} - 3^7 = -139$ and $B = 3{,}767$ (a rational scaling of a `3x - 139` 7-cycle). Whenever a prime $p \equiv 7, 11 \pmod{24}$ ($p \ne 139$) places all $7$ step differences of this rational orbit into the same Legendre class $\varepsilon$, $G_{p,\varepsilon}$ inherits a cycle of mean $\le 11/7 < \log_2 3$.
- At **$p = 563 \equiv 11 \pmod{24}$** (the **very first** prime $p \equiv 7, 11 \pmod{24}$ above `500`!), the mod-$563$ orbit `[544, 535, 120, 462, 206, 28, 162]` has $\sigma_{563} = -1$ at all $7$ steps (certified in `p1_paley_certify.py`), breaking $\sigma_{563} = -1$ ($\mu^*(-1) = 11/7$) while $\sigma_{563} = +1$ remains an unconditionally certified **unilateral kill** ($\mu^*(+1) = 8/5$, `157,643` core edges, $\operatorname{span}(\Phi) = 6$, $X_{\mathrm{crit}} = 31$).
- By Chebotarev's Density Theorem (`[R: Chebotarev 1926]`), this single rational 7-cycle generates a positive Dirichlet density of unilateral-survivor primes $p \equiv 7, 11 \pmod{24}$ (next hit at $p = 4{,}931$).

---

### 2.4 Exact Closed-Form Paley Haar Expectation & $\Theta(1)$ Four-Way Lag-1 Autocorrelation (`[P]` + `[C]`)

**Theorem 1.5 (Exact Paley Haar Expectation & Lag-1 Autocorrelation Laws, `[P]`):**
Under 2-adic Haar measure ($x_t \bmod p$ uniform in $\mathbb{F}_p$, independent of $a_t \sim \mathrm{Geom}(1/2)$) on $T_{q,d}$ ($p \nmid 2qd$, $d_p = \operatorname{ord}_p(2)$):
1. **Exact First Moment:** Conditioning on $a_t = k \ge 1$, the affine map $x \mapsto (q - 2^k)x + d$ permutes $\mathbb{F}_p$ (giving character sum $0$) unless $2^k \equiv q \pmod p$, in which case $\left(\frac{2}{p}\right)^k \left(\frac{d}{p}\right) = \left(\frac{qd}{p}\right)$ identically for all $x \in \mathbb{F}_p$. Hence:
   $$\mathbb{E}_{\mathrm{Haar}}[\sigma_p(x_t)] = \begin{cases} 0 & \text{if } q \notin \langle 2 \rangle \pmod p, \\[4pt] \left(\frac{qd}{p}\right)\dfrac{2^{d_p - k_0}}{2^{d_p} - 1} & \text{if } 2^{k_0} \equiv q \pmod p \;\; (1 \le k_0 \le d_p). \end{cases}$$
2. **Exact Lag-1 Autocorrelation & $\Theta(1)$ Diagonal Discriminant Collapse:** Conditioning on $(a_t, a_{t+1}) \equiv (j, k) \pmod{d_p}$, the product $\sigma_p(x_t)\sigma_p(x_{t+1})$ equals $\left(\frac{2}{p}\right)^k \left(\frac{(A_j x + B_j)(C_{j,k} x + D_{j,k})}{p}\right)$ with $A_j = q - 2^j$, $B_j = d$, $C_{j,k} = q(q - 2^k)$, $D_{j,k} = d(q - 2^k + 2^j)$. Its quadratic discriminant is
   $$A_j D_{j,k} - B_j C_{j,k} = d \cdot 2^j (2^k - 2^j) \equiv 0 \pmod p \iff j \equiv k \pmod{d_p}!$$
   By the exact $\mathbb{F}_p$ quadratic character sum identity (`[R: Lidl–Niederreiter]`), off-diagonal pairs ($j \not\equiv k$) contribute $-\frac{1}{p}\left(\frac{2^k A_j C_{j,k}}{p}\right) = O(1/p)$, whereas **diagonal pairs $j \equiv k \pmod{d_p}$ contribute $+\frac{p-1}{p}\left(\frac{2^j q}{p}\right) = \Theta(1)$**! Summing the dominant $j = k \ge 1$ series yields the **$d$-independent asymptotic four-way phase law**:
   $$\mathbb{E}_{\mathrm{Haar}}[\sigma_p(x_t)\sigma_p(x_{t+1})] = \left(\frac{q}{p}\right) \begin{cases} +\dfrac{1}{3} + O(p^{-1} + 2^{-d_p}) & \text{if } \left(\frac{2}{p}\right) = +1, \\[6pt] -\dfrac{1}{5} + O(p^{-1} + 2^{-d_p}) & \text{if } \left(\frac{2}{p}\right) = -1. \end{cases}$$
   For `3x ± d`, the four mod-24 classes lock to **$-1/3$ ($7\bmod 24$), $-1/5$ ($11\bmod 24$), $+1/5$ ($19\bmod 24$), $+1/3$ ($23\bmod 24$)** — the exact same diagonal resonance driving Theorem 1.2!

Certified exact (`0` rational discrepancies across all `49/49` primes for $\mathbb{E}[\sigma_p]$ and `12/12` primes $\le 100$ for lag-1 autocorrelation in `p1_paley_certify.py`) and verified across **`500,000` independent odd starts** (`x = 1,000,001 + 2i`) in `p1_paley_haar_and_scan.c`:

| $p$ | $p \bmod 24$ | Exact $\mathbb{E}[\sigma_p]$ (`3x+1`) | Emp. `3x+1` | Emp. `3x-1` | Exact Lag-1 (`3x+1`) | Emp. `3x+1` | Emp. `3x-1` | Emp. `3x+5` | Emp. `5x+1` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `7` | `7` | `0` | `-0.000006` | `+0.000004` | `-0.402332` | `-0.402358` | `-0.402298` | `-0.402372` | `-0.425668` |
| `11` | `11` | `+4/1023 = +0.003910` | `+0.003906` | `-0.003920` | `-0.188794` | `-0.188848` | `-0.188766` | `-0.188828` | `-0.194074` |
| `19` | `19` | `-32/262143 = -0.000122` | `-0.000118` | `+0.000122` | `+0.193773` | `+0.193764` | `+0.193744` | `+0.193744` | `-0.195724` |
| `23` | `23` | `+8/2047 = +0.003908` | `+0.003902` | `-0.003926` | `+0.329683` | `+0.329592` | `+0.329680` | `+0.329690` | `-0.316064` |
| `31` | `7` | `0` | `+0.000016` | `-0.000012` | `-0.353194` | `-0.353218` | `-0.353198` | `-0.353194` | `+0.354834` |
| `43` | `19` | `0` | `+0.000014` | `-0.000014` | `+0.191927` | `+0.191960` | `+0.191782` | `+0.191922` | `+0.198148` |
| `47` | `23` | `+0.000002` | `+0.000026` | `-0.000018` | `+0.328883` | `+0.328870` | `+0.328976` | `+0.328782` | `-0.324628` |
| `59` | `11` | `+0.000000` | `+0.000030` | `-0.000008` | `-0.198577` | `-0.198646` | `-0.198656` | `-0.198562` | `-0.199708` |
| `79` | `7` | `0` | `+0.000040` | `-0.000040` | `-0.333210` | `-0.333154` | `-0.333184` | `-0.333168` | `+0.332922` |
| `83` | `11` | `+0.000000` | `-0.000026` | `+0.000034` | `-0.196183` | `-0.196196` | `-0.196326` | `-0.196096` | `+0.199008` |

*(On `5x+1`, `p = 11` has $2^4 \equiv 5 \pmod{11}$ giving exact $\mathbb{E}[\sigma_{11}] = +64/1023 = +0.062561$ vs empirical `+0.062562`; `p = 59` has $2^6 \equiv 5 \pmod{59}$ giving $+2^{-6} \approx +0.015625$ vs empirical `+0.015670`.)*

---

## 3. Pillar 2 — Divisibility Poset $(\mathbb{N}_{\mathrm{odd}}, \mid)$ & Bitmask Boolean Poset $(\{0,1\}^L, \subseteq_2)$

### 3.1 Exact All-$\mathbb{N}$ Forward Divisibility Rigidity (`r = 1..10`) & Exact Lag-2 Backward Bijection (`[P]` + `[C]`)

**Theorem 2.1 (All-$\mathbb{N}$ Effective Finiteness & Complete Classification of $x_0 \mid T^r(x_0)$ on `3x+1`, `[P]` + `[C]`):**
Let $x_0 > 1$ be odd and suppose $x_0 \mid x_r = T^r(x_0)$ under `3x+1`, so $x_r = m x_0$ with $m \ge 1$ odd.
1. Since $3 \nmid x_r = (3x_{r-1}+1)/2^{a_{r-1}}$, we have $3 \nmid m$. Since $x_r = m x_0 \ge 3$, none of $x_0, \dots, x_{r-1}$ can equal $1$, so $x_i \ge 3$ for all $0 \le i < r$.
2. Multiplying the $r$ steps yields $S = \sum_{i=0}^{r-1} a_i \ge r$ and
   $$3^r < m \cdot 2^S = \prod_{i=0}^{r-1}\left(3 + \frac{1}{x_i}\right) \le \left(\frac{10}{3}\right)^r.$$
3. Hence **for every fixed lag $r \ge 1$, there are at most finitely many admissible pairs $(m, S)$** ($m$ odd, $3 \nmid m$, $S \ge r$), and each of the $\binom{S-1}{r-1}$ compositions $(a_0, \dots, a_{r-1})$ uniquely determines $x_0 = B_r(a_0,\dots,a_{r-1}) / (m \cdot 2^S - 3^r)$.
4. **Immediate elementary corollaries (`[P]`):**
   - **Lag 1 ($r = 1$):** $(3, 10/3]$ contains `0` integers $\implies$ **ZERO solutions** in $\mathbb{N}_{\mathrm{odd}}\setminus\{1\}$.
   - **Lag 2 ($r = 2$):** $(9, 100/9 = 11.\overline{1}]$ contains `0` integers of the form $m \cdot 2^S$ ($S \ge 2$) $\implies$ **ZERO solutions** in $\mathbb{N}_{\mathrm{odd}}\setminus\{1\}$.
   - **Lag 3 ($r = 3$):** $(27, 1000/27 = 37.037]$ contains only $(m, S) = (1, 5)$ (`6` compositions; none yields an odd integer $x_0 > 1$, simultaneously proving no nontrivial `3x+1` 3-cycle) $\implies$ **ZERO solutions**.
   - **Lag 4 ($r = 4$):** $(81, 10000/81 = 123.457]$ contains only $(m, S) = (7, 4)$ (`1` composition $(1,1,1,1)$, $B_4 = 65$, $D = 31 \nmid 65$; note $m = 1$ has NO power of $2$ in $(81, 123.46]$, giving a 1-line no-4-cycle proof!) $\implies$ **ZERO solutions**.
5. **Exhaustive all-$\mathbb{N}$ certification through $r = 10$ (`p2_exact_divisibility_proofs.py`, `27,744` compositions in `64 ms`):**
   - **$r \in \{1, 2, 3, 4, 5, 6, 7, 8, 10\}$:** **ZERO solutions** in ALL of $\mathbb{N}_{\mathrm{odd}}\setminus\{1\}$ (`0, 0, 6, 1, 41, 156, 545, 1199, 21468` compositions respectively).
   - **$r = 9$ (`4,328` compositions):** **EXACT UNIQUE SOLUTION in all of $\mathbb{N}_{\mathrm{odd}}\setminus\{1\}$:**
     $$x_0 = 31 \xrightarrow{\;(1,1,1,1,2,2,1,2,1),\; S=12\;} T^9(31) = 155 = 5 \cdot 31.$$
6. **Sharp contrast with controls (all-$\mathbb{N}$ Lag-2 forward proofs, `[P]` + `[C]`):**
   - `3x-1`: exact all-$\mathbb{N}$ solution set is **`{5, 7}`** ($5 \to 7 \to 5$, $7 \to 5 \to 7$).
   - `3x+5`: exact all-$\mathbb{N}$ solution set is **`{5}`** (fixed point $5 \to 5 \to 5$).
   - `5x+1`: exact all-$\mathbb{N}$ solution set is **`{3}`** ($3 \to 1 \to 3$).

**Theorem 2.2 (Exact Bijective Classification of Lag-2 Backward Divisibility $x_2 \mid x_0$ on `3x+1`, `[P]` + `[C]`):**
An odd integer $x_0 > 1$ satisfies $x_2 = T^2(x_0) \mid x_0$ with $x_2 > 1$ if and only if there exist integers $a_0 \ge 1$, an odd divisor $x_2 > 1$ of $2^{a_0} + 3$, and $a_1 \ge 1$ satisfying the unique mod-$6$ congruence $2^{a_0}(2^{a_1} x_2 - 1) \equiv 3 \pmod 9$ with $2^{a_0+a_1} x_2 > 2^{a_0} + 3$, in which case:
$$x_0 = \frac{2^{a_0+a_1} x_2 - 2^{a_0} - 3}{9}, \qquad x_1 = \frac{2^{a_1} x_2 - 1}{3}, \qquad x_2 = x_2,$$
with both valuations $v_2(3x_0+1) = a_0$ and $v_2(3x_1+1) = a_1$ automatically exact (since $3x_0 + 1 = 2^{a_0}\cdot\frac{2^{a_1}x_2 - 1}{3}$ and $2^{a_1}x_2 - 1$ is odd!).
- **Verification (`< 1,000,000`):** Exact 1-to-1 bijection of all **`38 / 38`** empirical hits (`0` mismatches in `p2_posets_and_divisibility.c` and `p2_exact_divisibility_proofs.py`), starting with `(35, 53, 5)`, `(49, 37, 7)`, `(77, 29, 11)`, `(133, 25, 19)`, `(245, 23, 35)` (all five having quotient $x_0 / x_2 = 7$ via $9 \cdot 7 + 1 = 2^6$!).

---

### 3.2 Bitmask Boolean Poset $(\{0,1\}^L, \subseteq_2)$: Binary-Carry Kill & Moser–de Bruijn Backward Law (`[P]` + `[C]`)

Write $u \subseteq_2 v$ iff `(u & v) == u` (every `1`-bit of $u$ is also `1` in $v$).

**Theorem 2.3 (Exact Global Impossibility of Forward Bitwise Containment $x \subseteq_2 T(x)$ on `3x+1`, `[P]`):**
There are **ZERO** odd integers $x > 1$ satisfying $x \subseteq_2 T(x)$ under `3x+1`.
*Proof (5 lines):* Write $y = T(x) = (3x+1)/2^a$ ($a = v_2(3x+1) \ge 1$).
- If $a \ge 2$, then for all $x > 1$, $y = (3x+1)/2^a \le (3x+1)/4 < x$, contradicting $x \subseteq_2 y \implies x \le y$.
- If $a = 1$, then $3x + 1 \equiv 2 \pmod 4 \implies x \equiv 3 \pmod 4$, so $m := v_2(x+1) \ge 2$. Write $x = 2^{m+1} q + (2^m - 1)$ ($q \ge 0$). Then $y = x + (x+1)/2 = x + 2^{m-1}(2q + 1)$. Modulo $2^m$, $x \equiv 2^m - 1$ has bit $m - 1$ equal to `1`, whereas $y \equiv (2^m - 1) + 2^{m-1} \equiv 2^{m-1} - 1 \pmod{2^m}$ has bit $m - 1$ equal to `0`! Thus bit $m-1$ of $x \mathbin{\&} y$ is `0` while bit $m-1$ of $x$ is `1`, contradicting $x \subseteq_2 y$. $\blacksquare$

**Sharp Control Contrast (`p2_posets_and_divisibility.c`, all `499,999` odd $3 \le x < 10^6$, `[C]`):**
- `3x+1`: **`0`** forward bitmask hits (`x <=_2 T(x)`), `395` backward hits (`T(x) <=_2 x`, max chain `< 10^6` is length `3`: `565 -> 53 -> 5 -> 1`).
- `3x-1`: **`6,764`** forward hits (first: `5 = 101_2 -> 7 = 111_2`), `817` backward hits.
- `3x+5`: **`2,585`** forward hits (first: `3 = 11_2 -> 7 = 111_2`), `289` backward hits.
- `5x+1`: **`1,815`** forward hits (first: `5 = 101_2 -> 13 = 1101_2`), `550` backward hits.

**Theorem 2.4 (Backward Bitwise-Submask Chain Kill & Moser–de Bruijn Infinitude, `[P]` + `[C]`):**
1. **Unconditional Kill of Pure Backward Bitwise-Submask Orbits (`[P]`):** Any step $x_{t+1} \subseteq_2 x_t$ with $x_t > 1$ has $x_{t+1} \ne x_t$, hence strictly decreases $\operatorname{popcount}(x_t)$ (and $x_t$). Thus **zero** nontrivial cycles and **zero** divergent orbits can satisfy $x_{t+1} \subseteq_2 x_t$, and any such chain starting at $x_0$ has length $\le \operatorname{popcount}(x_0) - 1$.
2. **Moser–de Bruijn Backward Submask Theorem (`[P]` + `[C]`):** Since $(2^a x - 1)/3 \equiv -1/3 = \dots 1010101_2 \pmod{2^a}$, every odd Moser–de Bruijn integer $x$ (`1`-bits exclusively at even bit indices, $3 \nmid x$) admits infinitely many backward `3x+1` preimages $y = (2^a x - 1)/3$ satisfying $x \subseteq_2 y$ (every $a > \lfloor \log_2 x \rfloor + 1$ with $2^a x \equiv 1 \pmod 3$; verified `105/105`, `0` failures). Backward DFS certifies an explicit **length-4** backward bitwise-submask chain on `3x+1`:
   $$416{,}999{,}329{,}191{,}253 \;\xrightarrow{T}\; 9{,}544{,}357{,}205 \;\xrightarrow{T}\; 218{,}453 \;\xrightarrow{T}\; 5 \;\xrightarrow{T}\; 1.$$

---

## 4. Pillar 3 — Coupled Collatz Chromatic Numbers, van der Waerden, & Odd-Schur Thresholds

### 4.1 Exact Chromatic Numbers, Triangle-Freeness Criterion, & Mod-4 3-Core Split (`[P]` + `[C]`)

On vertex set $V = \mathbb{N}_{\mathrm{odd}} \setminus \{1\} = \{3, 5, 7, \dots\}$, let $G_T$ be the undirected Syracuse graph (`{x, T(x)}` for $T(x) \ge 3, T(x) \ne x$), $G_{\times p}$ have edges `{x, px}`, and $G_{+2k}$ have edges `{x, x+2k}`.
- **Global Upper Bound (`[P]`):** Whenever $G_T$ is acyclic (e.g., on any finite prefix verified to reach `1`, or globally under Collatz), both $G_T$ and $G_{\times p}$ (resp. $G_{+2k}$) are forests, hence 2-colorable; the product coloring $(c_1(x), c_2(x))$ proves **$\chi(G_T \cup G_{\times p}) \le 4$** and **$\chi(G_T \cup G_{+2k}) \le 4$** unconditionally. (By contrast, $G_{T_{-1}}$ already has $\chi = 3$ via the 7-cycle `{17, 25, 37, 55, 41, 61, 91}`.)
- **Theorem 3.1 (Exact All-$\mathbb{N}$ Triangle Criterion for $G_T \cup G_{\times p}$, `[P]`):**
  Because $T(x) < 2x < px$ and $T(px) = x \implies x \mid 1$, any triangle $K_3$ in $G_T \cup G_{\times p}$ on $V = \{x \ge 3\text{ odd}\}$ must consist of one $\times p$-edge `{x, px}` and two $T$-edges $px \xrightarrow{T} y \xrightarrow{T} x$ — i.e., a **Pillar-2 Lag-2 backward divisibility solution** with quotient $k = p$! By Theorem 2.2, $G_T \cup G_{\times p}$ contains a triangle **if and only if** $9p = 2^{a_0+a_1} - q_0$ for some proper odd divisor $q_0 < 2^{a_0} + 3$ of $2^{a_0} + 3$ ($a_0, a_1 \ge 1$). Checking the finite bound $2^{a_0}(2^{a_1}-1) \le 9p + 3$ proves unconditionally on ALL of $\mathbb{N}_{\mathrm{odd}}\setminus\{1\}$:
  - **$p \in \{3, 5, 11, 13\}$:** $G_T \cup G_{\times p}$ is **TRIANGLE-FREE** ($g_{\mathrm{odd}} \ge 5$).
  - **$p = 7$:** $9 \cdot 7 = 2^6 - 1$ ($q_0 = 1$, $a_0 \in \{1..5\}$) yields **exactly FIVE triangles** in all of $\mathbb{N}_{\mathrm{odd}}\setminus\{1\}$: `{5, 35, 53}`, `{7, 49, 37}`, `{11, 77, 29}`, `{19, 133, 25}`, `{35, 245, 23}`!

Certified on $3 \le x \le 20{,}001$ ($V = 10{,}000$ odd vertices, `p3_coupled_ramsey_chromatic.c`, `36 ms` total):

| Coupled Graph ($3 \le x \le 20{,}001$) | Odd Girth $g_{\mathrm{odd}}$ | Smallest Odd-Cycle Witness | 3-Core Size | Exact $\chi$ (Verified) |
|---|---:|---|---:|---:|
| $G_T \cup G_{\times 3}$ | `5` (`[P]` $K_3$-free) | `{23, 15, 5, 53, 35}` | `0` (2-deg.) | **`3`** |
| $G_T \cup G_{\times 5}$ | `5` (`[P]` $K_3$-free) | `{17, 11, 7, 9, 45}` | `0` (2-deg.) | **`3`** |
| $G_T \cup G_{\times 7}$ | **`3`** (`5` $K_3$ total) | `{35, 5, 53}` | `0` (2-deg.) | **`3`** |
| $G_T \cup G_{\times 11}$ | `7` (`[P]` $K_3$-free) | `{59, 157, 209, 19, 101, 67, 89}` | `0` (2-deg.) | **`3`** |
| $G_T \cup G_{\times 13}$ | `7` (`[P]` $K_3$-free) | `{215, 143, 11, 7, 91, 485, 323}` | `0` (2-deg.) | **`3`** |
| $G_T \cup G_{+2}$ | `3` | `{11, 7, 9}` | `0` (2-deg.) | **`3`** |
| $G_T \cup G_{+4}$ | `3` | `{9, 5, 13}` | **`3,989`** | **`3`** (DSATUR verified) |
| $G_T \cup G_{+6}$ | `3` | `{35, 23, 29}` | `0` (2-deg.) | **`3`** |
| $G_T \cup G_{+8}$ | `3` | `{19, 11, 29}` | **`55`** | **`3`** (DSATUR verified) |
| $G_T \cup G_{+10}$ | `3` | `{5, 3, 13}` | `0` (2-deg.) | **`3`** |

*(Why the sharp mod-4 3-core split? Shifts $+4, +8 \equiv 0 \pmod 4$ preserve the contracting class $x \equiv 1 \pmod 4$ where $T(x) < x$, trapping edges inside the finite prefix and creating a large 3-core, whereas odd-$k$ shifts $+2, +6, +10$ alternate into $x \equiv 3 \pmod 4$ where $T(x) > x$, allowing complete 2-degeneracy peeling from the top!)*

---

### 4.2 Exact Coupled Collatz–van der Waerden & Collatz–Odd-Schur Thresholds (`[P]` + `[C]`)

**Theorem 3.2 (The $+\infty \to 13$ Collatz–Odd-Schur Collapse, `[P]` + `[C]`):**
1. **Pure Odd 3-Sum Schur Is Infinite (`[P]`):** Coloring $\mathbb{N}_{\mathrm{odd}}$ by $c(x) = (x \bmod 4) \in \{1, 3\}$ avoids every monochromatic odd 3-sum Schur 4-tuple $x + y + z = w$ (since $1+1+1 \equiv 3 \not\equiv 1$ and $3+3+3 \equiv 1 \not\equiv 3 \pmod 4$). Hence $S_{\mathrm{odd}}^{(3)}(2) = +\infty$ (both weak $x \le y \le z$ and strict $x < y < z$).
2. **Instant Finite Collapse Under `3x+1` (`[P]`):** Adding proper Collatz edges $(x, T(x))$ ($T(x) \ne x$) collapses $+\infty$ to **$S_T^{(3)}(2) = 13$** (`M = 6` on $\{3,5,7,9,11,13\}$): WLOG $c(3) = 0$; Collatz `3 -> 5` forces $c(5) = 1$; `13 -> 5` forces $c(13) = 0$; Schur `3+3+3 = 9` forces $c(9) = 1$; Collatz `9 -> 7` forces $c(7) = 0$; then `3+3+7 = 13` is monochromatic color `0`! On `{1, 3, 5}`, `1+1+1 = 3`, `3 -> 5`, and `5 -> 1` already form a forcing triangle, collapsing the threshold to **$N = 5$ (`M = 3`)**.

Every threshold below is doubly certified in `p3_coupled_ramsey_chromatic.c` (explicitly verified valid 2-coloring at $M - 1$ AND exhaustive DPLL/unit-propagation UNSAT at $M$, proper edges $T(x) \ne x$):

| Threshold Problem | Pure Baseline | `3x+1` | `3x-1` | `3x+5` | `5x+1` | `3x+1` UNSAT Nodes & Maximal Valid Coloring |
|---|---|---|---|---|---|---|
| **$W_T(3; 2)$ on $\{3..N\}$** | `N=19` (`M=9`) | **`N=17` (`M=8`)** | `N=19` (`M=9`) | `N=15` (`M=7`) | `N=19` (`M=9`) | `0` (pure UP) \| `0101100` |
| **$W_T(3; 2)$ on $\{1..N\}$** | `N=17` (`M=9`) | **`N=13` (`M=7`)** | `N=17` (`M=9`) | `N=15` (`M=8`) | `N=13` (`M=7`) | `0` (pure UP) \| `001011` |
| **$W_T(4; 2)$ on $\{3..N\}$** | `N=71` (`M=35`) | **`N=33` (`M=16`)** | `N=31` (`M=15`) | `N=37` (`M=18`) | `N=39` (`M=19`) | `0` (pure UP) \| `011000110001110` |
| **$W_{T,2\text{-step}}(3; 2)$ on $\{3..N\}$** | `N=19` (`M=9`) | `N=19` (`M=9`) | `N=19` (`M=9`) | `N=19` (`M=9`) | `N=19` (`M=9`) | `3` \| `00110011` |
| **$W_{T,2\text{-step}}(4; 2)$ on $\{3..N\}$** | `N=71` (`M=35`) | **`N=65` (`M=32`)** | `N=69` (`M=34`) | `N=69` (`M=34`) | `N=69` (`M=34`) | `94` \| `0100101110001001011100010110111` |
| **$S_T^{(3)}(2)$ weak ($x\le y\le z$) $\{3..N\}$** | **`+∞`** (`[P]`) | **`N=13` (`M=6`)** | `N=13` (`M=6`) | `N=19` (`M=9`) | `N=19` (`M=9`) | `0` (pure UP) \| `01011` |
| **$S_T^{(3)}(2)$ strict ($x<y<z$) $\{3..N\}$** | **`+∞`** (`[P]`) | **`N=29` (`M=14`)** | `N=27` (`M=13`) | `N=27` (`M=13`) | `N=29` (`M=14`) | `0` (pure UP) \| `0110000100111` |
| **$S_T^{(3)}(2)$ weak on $\{1..N\}$** | **`+∞`** (`[P]`) | **`N=5` (`M=3`)** | `N=13` (`M=7`) | `N=9` (`M=5`) | `N=11` (`M=6`) | `0` (triangle `1-3-5`) \| `01` |

---

## 5. Pillar 4 — Complete `404`-Cycle (`5,943` Nodes) + `5x+1` Audit & Honest Global Barrier

### 5.1 Complete Canonical `404`-Cycle + `5x+1` Atlas (`p2_posets_and_divisibility.c`, `[P]` + `[C]`)

Canonical catalog verified identically (`404` primitive positive `3x ± d` cycles with $|d| \le 299$, `5,943` nodes, `149` odd squares $\ge 25$, `27` pure-prime, `1` pure-composite `3x-139, K=7`) plus all `3` `5x+1` cycles (`{1,3}`, `{13,33,83}`, `{17,43,27}`):

1. **Paley-Tournament Gate-0 Non-Vacuity Audit:**
   - **`p = 3` (DAG kill):** **`0 / 404`** cycles survive (proved universally for all $3 \nmid d$ by Theorems 1.1 & 1.3!).
   - **`p = 7` (bilateral kill, `+1` DAG / `-1` $\mu^* = 2$):** **`0 / 404`** cycles survive!
   - **Across all `26` certified bilateral Paley primes $7 \le p \le 500$:** **`35 / 404` (`8.66%`)** real `3x ± d` cycles (`153` `(cycle, prime)` pairs, **all `153/153` with $p \nmid d$**, permitted solely because $d > 1$ relaxes $x_{\min} \le d/(2^{\mu^*} - 3)$!) AND **`2 / 3`** `5x+1` cycles (`{13, 33, 83}` in `5/26`, `{17, 43, 27}` in `7/26`; `{1, 3}` in `0/26` by Theorem 1.1(2)!) live **100% inside `3x+1`-killed bilateral Paley orientations**. Top host primes: $p = 179$ (`13` cycles), $p = 107, 443$ (`12`), $p = 491$ (`11`), $p = 83$ (`10`). This confirms sharp Gate-0 separation of `3x+1` from real `3x+d` and `5x+1` cycles.
2. **Divisibility Poset $(C, \mid)$ Sperner/Dilworth Atlas:**
   - **Behrend–Erdős Primitive Sets ($h_{\mid}(C) = 1$, $w_{\mid}(C) = |C|$):** **`305 / 404` (`75.50%`)** of all real cycles are primitive sets; excluding the trivial unit `1` (present in `29` cycles), **`319 / 404` (`78.96%`)** are primitive sets!
   - Chain-height histogram: `h_| = 1: 305`, `h_| = 2: 79`, `h_| = 3: 19`, `h_| = 4: 1` (unique max `h_| = 4` in `3x+107, K=53, min=1`). Max Dilworth width $w_{\mid} = 80$.
   - Erdős primitive-set sum $\sum_{x \in C} \frac{1}{x \log x}$: max **`0.197681`** among primitive cycles (`3x-1`, `{5,7}`) and **`0.269212`** overall (`3x+233, K=48`), well below the Lichtman prime upper bound $\sum_p \frac{1}{p\log p} \approx 1.636616$ (`[R: Lichtman 2022]`).
3. **Bitmask Boolean Poset $(C, \subseteq_2)$ Sperner/Dilworth Atlas:**
   - **Boolean Sperner Antichains ($h_2(C) = 1$):** **`90 / 404` (`22.28%`)** — far rarer than divisibility antichains (`75.50%`).
   - Chain-height histogram: `h_2 = 1: 90`, `2: 169`, `3: 70`, `4: 45`, `5: 23`, `6: 6`, `7: 1` (unique max `h_2 = 7` in `3x+95, K=36, min=1`). Max Dilworth width $w_2 = 54$.
4. **Embedded Arithmetic Progressions & Salem–Spencer Fraction:**
   - **Theorem 4.1 (Mod-6 Step Law for Cycle APs, `[P]`):** Every element of a primitive `3x ± d` ($3 \nmid d$) cycle satisfies $2 \nmid x$ and $3 \nmid x$. Any $L$-term AP ($L \ge 3$) with step $\Delta$ not divisible by $3$ hits $0 \pmod 3$, hence **every embedded AP of length $\ge 3$ in any primitive `3x ± d` cycle has common difference $\Delta \equiv 0 \pmod 6$** (`0` violations across `404/404` cycles!).
   - **3-AP-Free (Salem–Spencer) Cycles:** **`291 / 404` (`72.03%`)**.
   - Longest AP histogram: `L = 2: 291`, `L = 3: 95`, `L = 4: 14`, **`L = 5: 0`**, **`L = 6: 4`**.
   - All `4` maximal **6-AP** witnesses (all on $d \equiv 5 \pmod 6$, all terms $\equiv 1 \pmod 3$):
     - `3x + 77` ($K = 16$): `{1, 37, 73, 109, 145, 181}` (step `36`),
     - `3x + 107` ($K = 53$): `{43, 61, 79, 97, 115, 133}` (step `18`),
     - `3x + 233` ($K = 48$): `{133, 205, 277, 349, 421, 493}` (step `72`),
     - `3x + 263` ($K = 47$): `{7, 91, 175, 259, 343, 427}` (step `84`).

---

### 5.2 Honest Global Barrier — Elimination Filter Verdict (`Test 306`, `[H]`)

Despite unlocking **`26` bilateral `50%/50%` `-1`-barrier-free Paley kills** ($\Delta = \infty$), **unconditional all-$\mathbb{N}$ Lag-$1\dots 10$ divisibility & binary-carry bitmask kills**, and **exact finite Ramsey/vdW/Odd-Schur collapses**, three structural barriers prevent any of these tools from closing global `Collatz.NoNontrivialCycles` or `Collatz.NoDivergentOrbits`:

1. **Paley Switching Entropy Barrier (`[H]`):** Although every bilateral Paley prime $p \equiv 7, 11 \pmod{24}$ kills **both** pure $\sigma_p = +1$ and pure $\sigma_p = -1$ orbits unconditionally, a real Collatz orbit is free to **switch** between $\sigma_p = +1$ and $\sigma_p = -1$ at every step — and in fact **prefers** switching (Theorem 1.5 proves lag-1 autocorrelation $\approx -1/3$ on $7\bmod 24$ and $-1/5$ on $11\bmod 24$, actively repelling pure-sign runs!). Consequently, the union $\sigma_p \in \{+1, -1\}$ is virtually all of $\mathbb{F}_p \times \mathbb{Z}_{\ge 1}$ and has $\mu^* = 1$. Worse still, Theorem 1.4 shows that even pure-sign kills face rational-cycle Chebotarev obstructions starting at $p = 563$.
2. **Poset Antichain Compatibility Barrier (`[H]`):** Our `404`-cycle audit proves that **`75.50%` (`78.96%` on $C\setminus\{1\}$)** of genuine `3x ± d` cycles are already pure divisibility antichains ($h_{\mid} = 1$) and **`22.28%`** are pure Boolean Sperner antichains ($h_2 = 1$). Therefore, forbidding forward divisibility $x \mid T^r(x)$ or forward/backward bitwise containment $x \subseteq_2 T(x)$ is completely consistent with arbitrary large nontrivial cycles (which naturally form sparse antichains in both posets).
3. **Finite-Prefix Ramsey/Chromatic Barrier (`[H]`):** Coupled chromatic numbers ($\chi = 3$) and finite coupled Ramsey thresholds ($W_T(3;2) = 17$, $W_T(4;2) = 33$, $S_T^{(3)}(2) = 13$) certify rich local combinatorial rigidity on small odd prefixes $\{3, \dots, N\}$, but a hypothetical large `3x+1` cycle with $x_{\min} > 2^{68}$ lies far outside these finite forcing cores, and `72.03%` of real `3x ± d` cycles are 3-AP-free Salem–Spencer sets.

---

## 6. Independent Replay Verification Manifest (`[C]`)

All 5 verification modules executed end-to-end via `replay.sh` under `(ulimit -v 240000 && timeout 12s ...)` per program, with all C11 binaries compiled under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings, `0` errors):

| Module | Language | Bounded Wall-Clock | Key Verified Assertions |
|---|---|---:|---|
| `p1_paley_haar_and_scan.c` | C11 | `2,205 ms` | `p=3` bilateral DAG; `26/26` bilateral kills on $7,11\bmod 24$ & `0/23` ($\mu^*=1$) on $19,23\bmod 24$ in $[7,500]$; `0/49` sign-conjugacy mismatches; $p=563$ unilateral (`8/5` vs `11/7`); `500,000` independent steps $\times 4$ maps $\times 10$ primes. |
| `p1_paley_certify.py` | Python (0 floats) | `8,027 ms` | Pure big-integer `2**P > 3**Q` & per-edge Bellman–Ford potential certification across `1,631,143` sound core edges (`52` kills in $[7,500]$ + `p=563, +1`); direct $X_{\mathrm{crit}} \to 1$ check; `p=563` Chebotarev 7-cycle orbit; `0` exact rational Haar discrepancies (`49/49` $\mathbb{E}[\sigma_p]$, `12/12` lag-1). |
| `p2_posets_and_divisibility.c` | C11 | `280 ms` | `499,999` odd $x < 10^6 \times 4$ maps (`0` forward div lag 1–3 & `0` forward bitmask on `3x+1`; `38/38` Lag-2 backward bijection); exact `404` cycles (`5,943` nodes, `149` squares, `27` prime, `1` comp) + `3` `5x+1` cycles; Dilworth/König poset widths & heights, AP histogram (`4` 6-APs, `0` mod-6 violations), Gate-0 Paley audit (`35/404`, `2/3`). |
| `p2_exact_divisibility_proofs.py` | Python (exact int) | `64 ms` | Exhaustive all-$\mathbb{N}$ certification of $x \mid T^r(x)$ for $r=1..10$ (`27,744` compositions: `0` for $r\ne 9$, unique $x=31 \to 155$ at $r=9$); all-$\mathbb{N}$ Lag-2 controls (`{5,7}`, `{5}`, `{3}`); `38/38` Lag-2 backward bijection; `105/105` Moser–de Bruijn checks; length-4 backward bitmask chain. |
| `p3_coupled_ramsey_chromatic.c` | C11 | `36 ms` | Exact $\chi = 3$ on $3 \le x \le 20{,}001$ ($V = 10{,}000$) for all `10` coupled graphs (odd-cycle witnesses + verified proper 3-colorings + 3-core sizes); exact DPLL/UP thresholds + verified `(M-1)` colorings for $W_T(3;2)$, $W_T(4;2)$, $W_{T,2\text{-step}}(3;2)$, $W_{T,2\text{-step}}(4;2)$, $S_T^{(3)}(2)$ weak/strict across all `4` maps + pure baselines. |
| **Total (`replay.sh`)** | **C11 + Python** | **`10,624 ms`** | **Exit code `0` (`5/5` modules PASS under `ulimit -v 240000 && timeout 12s`)** |

---

## Part II — Continent 280 (Test 307 — 280 Continents Milestone): Bandt–Pompe Ordinal Patterns, Pattern-Avoiding Orbits, & Sylow-2 Wreath-Product Theory of $Q_k \in S_{2^k}$

# Wave 153B-B — Continent 280 (Elimination Filter Test 307 — 280 Continents Milestone)

## Bandt–Pompe Ordinal-Pattern Symbolic Dynamics & Exact Dyadic Collapse, Knuth/Wilf–Stanley Pattern-Avoiding Orbits $\mathrm{Av}(\tau)$, and Sylow-$2$ Wreath-Product & Universal Sign-Stabilization Rigidity of the Terras Parity Bijection $Q_k \in S_{2^k}$

**Epistemic Tags:** Every claim is strictly tagged `[P]` (proved mathematically), `[C]` (exact/certified computation), `[R: ...]` (external theorem), or `[H]` (heuristic/barrier).  
**Prior-Art Orthogonality:** First investigation of Bandt–Pompe ordinal patterns, permutation entropy, Knuth/Wilf–Stanley pattern-avoiding Collatz orbits, Eulerian permutation statistics (`des`, `maj`, `inv`), and symmetric-group cycle decomposition / sign / wreath-product structure of the Terras parity-vector bijection $Q_k \in S_{2^k}$.

---

## Executive Summary & Headline Discoveries

This milestone report establishes three structural theorems in virgin ordinal-pattern and symmetric-group territory for the accelerated odd Syracuse map $T_{q, d}(x) = (q x + d) / 2^{v_2(q x + d)}$ ($q \in \{3, 5\}$, $d$ odd) and the compressed Terras map $C_{q, d}(n) = n/2$ ($n$ even), $(qn+d)/2$ ($n$ odd):

1. **Exact Dyadic Bandt–Pompe Collapse & Super-Exponential Forbidden-Pattern Collapse (`Theorems 1.1–1.4`, `[P]` + `[C]`):**
   - **Exact $m = 4$ Forbidden Patterns (`Theorem 1.1`, `[P]`):** On $q = 3$, exactly **`8 / 24`** permutations in $S_4$ are strictly forbidden asymptotically (`16` realizable); on $q = 5$, two positive step sizes ($a \in \{1, 2\}$) unlock `5` of them, leaving exactly **`3 / 24`** forbidden (`21` realizable) — precisely the 3 patterns with two descents and $x_3 > x_0$.
   - **Super-Exponential Collapse & Topological Permutation Entropy Bounds (`Theorem 1.2`, `[P]` + `[C]`):** By Fekete supermultiplicativity (separator concatenation) and a 6-line rank-compressed stars-and-bars bound, the topological ordinal-pattern entropy $h_{\mathrm{top}}^{\mathrm{ord}}(q) = \lim_{m \to \infty} \frac{1}{m} \log_2 |\mathcal{A}_m(q)|$ exists and satisfies
     $$1.3794 \le h_{\mathrm{top}}^{\mathrm{ord}}(3) \le 2.4884 \text{ bits/step}, \qquad 1.6242 \le h_{\mathrm{top}}^{\mathrm{ord}}(5) \le 3.1731 \text{ bits/step},$$
     proving super-exponential collapse $|\mathcal{A}_m(q)| / m! \to 0$ (`14,174 / 3,628,800 = 0.391%` at $m = 10$ for $q = 3$; `8,155 / 40,320 = 20.23%` at $m = 8$ for $q = 5$).
   - **SURPRISING DISCOVERY — Exact Dyadic Bandt–Pompe Collapse for $q = 3$ (`Theorem 1.3`, `[P]` + `[C]`):** Because $0 < \log_2 3 - 1 < 1$, every separator-free block of any realizable pattern $\pi \in \mathcal{A}_m(3)$ **uniquely reconstructs every internal valuation $a_r$**, while every separator step $r \in S(\pi)$ contributes an independent shifted geometric tail. Consequently:
     - **Every** realizable $q = 3$ ordinal pattern has exact Haar probability $p_3(\pi) = 2^{-K(\pi)}$ (a pure negative power of $2$, verified across all **`20,627`** patterns for $m = 2 \dots 10$ with `0` exceptions!).
     - **Every** $q = 3$ Bandt–Pompe permutation entropy is an **exact dyadic rational** $H_{\mathrm{PE}}^{(3)}(m) = 2(m - 1) - 2\,\mathbb{E}_3[|S(\pi_m)|] \in \mathbb{Z}[\tfrac{1}{2}]$ (`1`, `5/2`, `31/8`, `87/16`, `443/64`, `17/2`, `10393/1024`, `751/64` for $m = 2 \dots 9$), whereas $q = 5$ breaks dyadicity already at $m = 2$ ($p_5(0,1) = 3/4$).
     - By Spitzer's identity (`[R: Spitzer 1956]`), the asymptotic permutation entropy rate satisfies $h_{\mathrm{PE}}^{(3)} = 2(1 - p_{\mathrm{sep}}) \le 1.918023 < 2$ bits/step (`[P]`; Lindley convolution gives $p_{\mathrm{sep}} \approx 0.168785$, $h_{\mathrm{PE}}^{(3)} \approx 1.66243$ bits/step — `16.88%` of valuation Shannon entropy is permanently erased by negative-drift record drops!).
   - **100% Unconditional Ghost-Free Rigidity of `3x+1` (`Theorem 1.4`, `[P]` + `[C]`):** On `3x+1`, **every** distinct window of length $m \in \{3, 4, 5, 6\}$ across **all** odd $x_0 \in \mathbb{Z}_{\ge 1}$ matches its exact asymptotic pattern (`0` Ghost Patterns for $m = 4, 5, 6$). In sharp contrast, `3x+5` exhibits an $m = 5$ Ghost Pattern at $x_0 = 17$ (`17 -> 7 -> 13 -> 11 -> 19`), and the `404` real primitive `3x ± d` cycles exhibit **`627`** $m = 4$ Ghost windows across **`188 / 370`** ($50.8\%$) $K \ge 4$ cycles, hitting **all `8 / 8`** forbidden $m = 4$ patterns!

2. **Complete Zero-Float `Av(\tau)` Pattern-Avoidance Classification & Exact Eulerian Moments (`Theorems 2.1–2.2`, `[P]` + `[C]`):**
   - Exhaustive classification of all `6` single, `15` pair, and `20` triple $m = 3$ pattern-avoidance classes (plus `16` single and `120` pair $m = 4$ classes) on `3x+1` (`X_0 = 3`, $\Delta = \infty$, zero Baker/Rhin/Barina): **`0 / 6`** singles, **`4 / 15`** pairs ($\mu^* = 2 > \log_2 3$, certified by exact integer Karp potentials), and **`15 / 20`** triples (including `2` new minimal killed triples with zero active SCC) are unconditionally eliminated; **`0 / 16`** singles and **`0 / 120`** pairs are killed at $m = 4$.
   - **Honest Topological vs. Arithmetic Separation (`[P]` + `[C]`):** Gate-0 auditing on the `404` cycles unmasked that all `4` killed pairs have `0 / 390` ordinal hits on $K \ge 3$ cycles for purely topological reasons (every cycle has a global min and max), while `33, 36, 13, 13 / 404` real `3x ± d` cycles live inside them on the valuation-pair automaton (`3x+7: {5,11}`, `3x+23: {5,19}`, `3x+97: {13,17,37}`). For **divergent orbits**, topology permits `Av((0,2,1),(2,0,1))` and `Av((1,0,2),(1,2,0))`, and ONLY our arithmetic finite-`1`-run law ($2^r \mid (x_0 + 1)$) kills them on `3x+1`.
   - **Exact Rational Eulerian Statistics (`Theorem 2.2`, `[P]` + `[C]`):** On `3x+1`, $\mathbb{E}_3[\operatorname{des}] = \frac{m-1}{2}$ and $\mathbb{E}_3[\operatorname{maj}] = \frac{m(m-1)}{4}$ match uniform $S_m$ identically while their variances are **asymptotically $3\times$ larger** ($\frac{m-1}{4}$ vs $\frac{m+1}{12}$). Inversion expectation $\mathbb{E}_3[\operatorname{inv}]$ matches uniform $S_m$ at $m = 2, 3$ and breaks symmetry for the first time at $m = 4$ (`51/16 = 3.1875` vs `3.0000`), growing as $\sim m^2/2$ ($2\times$ uniform), whereas `5x+1` collapses to $\mathbb{E}_5[\operatorname{des}] = \frac{m-1}{4}$ and $\mathbb{E}_5[\operatorname{inv}] = O(m)$. All moments verified to 4–5 digits over `2,000,000` independent large seeds.

3. **Sylow-$2$ Wreath-Product Structure, Universal Sign-Stabilization Theorem, & 2-Adic Fixed-Point Trichotomy of $Q_k^{(q, d)} \in S_{2^k}$ (`Theorems 3.1–3.3`, `[P]` + `[C]`):**
   - **Sylow-$2$ Wreath-Product Theorem (`Theorem 3.1`, `[P]` + `[C]`):** For every odd $(q, d)$ and every $k \ge 1$, the Terras parity bijection lies inside the Sylow $2$-subgroup $Q_k^{(q, d)} \in \operatorname{Aut}(\mathcal{T}_k) \cong \operatorname{Syl}_2(S_{2^k}) \cong C_2 \wr \dots \wr C_2$. Every single cycle length is a **power of $2$** (`0` non-power-of-$2$ cycles across all `4` maps and $k = 1 \dots 16$), the group order equals the longest cycle length identically ($\operatorname{ord}(Q_k) = L_{\max}(Q_k)$), and the level-$k$ split count equals the exact odd-sector cycle count ($\operatorname{split}_k = c_{\mathrm{odd}}(Q_k)$).
   - **SURPRISING DISCOVERY — Universal Closed-Form Sign-Stabilization Theorem (`Theorem 3.2`, `[P]` + `[C]`):** Factoring $Q_{k+1}^{(q,d)} = \widehat{Q}_k^{(q,d)} \circ \Phi_{k+1}^{(q,d)}$ yields the **exact universal sign law** for ALL odd $(q, d)$ and ALL $n \ge 1$:
     $$\operatorname{sgn}\!\left(Q_1^{(q,d)}\right) = +1, \qquad \operatorname{sgn}\!\left(Q_2^{(q,d)}\right) = (-1)^{(q+d)/2}, \qquad \operatorname{sgn}\!\left(Q_n^{(q,d)}\right) = -(-1)^{(d-1)/2} \quad (\forall n \ge 3),$$
     completely **independent of $q$ and $n$ for all $n \ge 3$**! In particular, `3x+1` and `3x+5` are **always odd permutations** ($\operatorname{sgn} = -1$, odd cycle count, odd doubling count) for every $n \ge 3$, whereas `3x-1` is **always an even permutation** ($\operatorname{sgn} = +1$, opposite sign to `3x+1` for every $n \ge 2$!). Verified with `0` violations across `8` maps $\times 12$ levels (`96` checks) and `4` maps $\times 16$ levels (`64` checks).
   - **2-Adic Fixed-Point Trichotomy (`Theorem 3.3`, `[P]` + `[C]`):** No positive integer $x \ge 1$ can satisfy $Q_k^{(q, d)}(x) = x$ for all $k \ge 1$ ($q \ge 3, d \ge 1$). In $\mathbb{Z}_2$, maps with $q + d \equiv 2 \pmod 4$ (`3x-1`, `5x+1`) have $\operatorname{Fix}(Q_k) = \{0, 2^{k-1}\}$ ($\operatorname{fix} \equiv 2$ for all $k \ge 1$); `3x+5` locks at $\operatorname{fix}(Q_k) \equiv 8$ for all $k \ge 4$ (unique 2-adic fixed point $0$); whereas `3x+1` explodes to `182` fixed points at $k = 16$, containing two exact infinite 2-adic self-coding families $\{-2^r : r \ge 0\}$ (coding `-1 -> -1`) and $\{2^r / 3 : r \ge 0\}$ (coding the trivial Collatz cycle `1 <-> 2`!).

---

## Conventions & Notation

- **Accelerated odd Syracuse map:** For odd $q \ge 3$ and odd $d \in \mathbb{Z}$, $T_{q, d}(x) = (q x + d) / 2^{a(x)}$ on odd integers $x$, where $a(x) = v_2(q x + d) \ge 1$. Write $x_t = T_{q, d}^t(x_0)$, $a_t = a(x_t)$, and cumulative valuation $A_j = \sum_{r=0}^{j-1} a_r$ ($A_0 = 0$).
- **Bandt–Pompe Ordinal Pattern Convention:** For any $m$-tuple of distinct real numbers $(x_t, x_{t+1}, \dots, x_{t+m-1})$, its **sorted-index permutation** $\pi_m(t) = (\pi_0, \pi_1, \dots, \pi_{m-1}) \in S_m$ is the unique permutation of $\{0, \dots, m-1\}$ satisfying
  $$x_{t + \pi_0} < x_{t + \pi_1} < \dots < x_{t + \pi_{m-1}}.$$
  Its inverse $\rho_m(t) := \pi_m(t)^{-1} \in S_m$ is the **value-rank vector** ($\rho_m(i) < \rho_m(j) \iff x_{t+i} < x_{t+j}$).
- **Eulerian Statistics on Orbit Windows:** Computed on the orbit time series (i.e., on $\rho_m$):
  $$\operatorname{des}(\rho_m) = \bigl|\{0 \le i \le m-2 : x_{t+i} > x_{t+i+1}\}\bigr|, \qquad \operatorname{maj}(\rho_m) = \sum_{\substack{0 \le i \le m-2 \\ x_{t+i} > x_{t+i+1}}} (i + 1),$$
  $$\operatorname{inv}(\rho_m) = \bigl|\{0 \le i < j \le m-1 : x_{t+i} > x_{t+j}\}\bigr| = \operatorname{inv}(\pi_m).$$
- **Asymptotic Log-Walk & Exact Integer Comparator:** In the large-orbit regime ($\min_{0 \le j < m} x_{t+j} \to \infty$), $\log_2(x_{t+j}/x_t) = L_j(w) + O(1/\min x_{t+r})$, where $L_j(w) := j\log_2 q - A_j$ for $w = (a_0, \dots, a_{m-2}) \in \mathbb{Z}_{\ge 1}^{m-1}$. Since $\log_2 q \notin \mathbb{Q}$ ($q$ odd $\ge 3$), all $L_j(w)$ are strictly distinct, and for $j > i$,
  $$L_j(w) < L_i(w) \iff A_j - A_i \ge T_q[j - i] := \lfloor (j - i)\log_2 q \rfloor + 1,$$
  making all ordinal comparisons exact integer inequalities with zero floating-point error. Denote the asymptotic realizable set by $\mathcal{A}_m(q) := \{\pi(w) : w \in \mathbb{Z}_{\ge 1}^{m-1}\} \subseteq S_m$.

---

## Pillar 1 — Bandt–Pompe Ordinal Patterns, Super-Exponential Collapse, Exact Dyadic Collapse, & Ghost-Free Rigidity (`[P]` + `[C]`)

### 1.1 Exact Finite-Alphabet Truncation & Exact $m = 4$ Forbidden-Pattern Classification (`[P]` + `[C]`)

**Lemma 1.0 (Exact Finite-Alphabet & Dynamic-Cutoff Truncation, `[P]`):**
At step $r \in \{0, \dots, m-2\}$ of any valuation prefix $(a_0, \dots, a_{r-1})$ (cumulative sums $A_0, \dots, A_r$), define the exact integer cutoff
$$a_{\mathrm{cut}}(r) := \max\Bigl(1,\; \max_{\substack{0 \le i \le r \\ r+1 \le j \le m-1}} \bigl(T_q[j - i] - (A_r - A_i) - (j - r - 1)\bigr)\Bigr).$$
Then for every $a_r \ge a_{\mathrm{cut}}(r)$ and every suffix $(a_{r+1}, \dots, a_{m-2}) \in \mathbb{Z}_{\ge 1}^{m-2-r}$, every post-$r$ value $L_j$ ($j > r$) is strictly less than every pre-$r$ value $L_i$ ($i \le r$). Consequently, all $a_r \ge a_{\mathrm{cut}}(r)$ map to the identical ordinal pattern $\pi(w)$, and lumping $\{a_r \ge a_{\mathrm{cut}}(r)\}$ into a single branch of exact Haar weight $2^{-(a_{\mathrm{cut}}(r)-1)}$ computes BOTH $|\mathcal{A}_m(q)|$ and every exact rational Haar probability $p_q(\pi)$ with zero truncation error. In particular, globally $a_{\mathrm{cut}}(m, q) \le \lfloor (m-1)(\log_2 q - 1) \rfloor + 2$. $\square$

**Theorem 1.1 (Exact $m = 4$ Forbidden-Pattern Classification for $q = 3$ vs. $q = 5$, `[P]` + `[C]`):**
1. **Universal Two-Descent Obstruction ($q \in \{3, 5\}$, `3` patterns):** Every permutation $\pi \in S_4$ whose rank vector $\rho = \pi^{-1}$ has $\operatorname{des}(\rho) = 2$ and $x_3 > x_0$ is strictly forbidden in $\mathcal{A}_4(q)$ for both $q = 3$ and $q = 5$. These are precisely the `3` permutations
   $$(0, 3, 2, 1),\qquad (1, 0, 3, 2),\qquad (2, 1, 0, 3).$$
   *Proof:* Each of the 3 patterns has two downward steps $x_{i+1} < x_i$, forcing two valuations $\ge \lceil \log_2 q \rceil$ and the third $\ge 1$, so $A_3 \ge 2\lceil \log_2 q \rceil + 1$. For $q = 3$, $A_3 \ge 5 > 3\log_2 3 = 4.7549$; for $q = 5$, $A_3 \ge 7 > 3\log_2 5 = 6.9658$. Hence $L_3 < L_0$ ($x_3 < x_0$), contradicting $x_0 < x_3$. $\square$
2. **Complete $q = 5$ Classification:** The remaining **`21 / 24`** patterns are all realizable in $\mathcal{A}_4(5)$ (explicit minimal realizing words certified in Table 1.1).
3. **Complete $q = 3$ Classification (`5` additional forbidden patterns, `8 / 24` total forbidden, `16 / 24` realizable):** For $q = 3$, the `5` additional strictly forbidden patterns are:
   - `(2, 0, 1, 3)` and `(2, 0, 3, 1)`: $x_2 < x_0 < x_1 \implies a_0 = 1, a_1 \ge 3 \implies A_3 \ge 1 + 3 + 1 = 5 > 3\log_2 3 \implies x_3 < x_0$, contradiction. (Unlocked on $q = 5$ by $w = (2, 3, 1)$ and $(1, 4, 1)$.)
   - `(1, 2, 0, 3)`: $x_1 < x_2 < x_0 \implies a_0 \ge 3, a_1 = 1 \implies A_3 \ge 3 + 1 + 1 = 5 > 3\log_2 3 \implies x_3 < x_0$, contradiction. (Unlocked on $q = 5$ by $w = (3, 2, 1)$.)
   - `(0, 2, 3, 1)`: $x_0 < x_2 < x_1 \implies a_0 = 1, a_1 = 2$, and $x_2 < x_3 \implies a_2 = 1$, forcing $L_3 - L_1 = 2\log_2 3 - 3 = +0.1699 > 0 \implies x_3 > x_1$, contradicting $x_3 < x_1$. (Unlocked on $q = 5$ by $w = (1, 3, 2)$ using the second positive step $a_2 = 2$.)
   - `(0, 3, 1, 2)`: $x_0 < x_1 < x_2 \implies a_0 = a_1 = 1$, and $x_3 < x_1 \implies 2\log_2 3 - (1 + a_2) < 0 \implies a_2 \ge 3 \implies A_3 \ge 5 > 3\log_2 3 \implies x_3 < x_0$, contradicting $x_0 < x_3$. (Unlocked on $q = 5$ by $w = (1, 1, 4)$.) $\square$

**Table 1.1: Complete Exact Rational $m = 4$ Haar Distribution (`[C]`, `p1_ordinal_exact.py`, sums identically to `1`):**

| Pattern $\pi \in S_4$ | $p_3(\pi)$ | Minimal $w$ ($q=3$) | $p_5(\pi)$ | Minimal $w$ ($q=5$) |
| :--- | :---: | :---: | :---: | :---: |
| `(0, 1, 2, 3)` | `1/8` | `(1, 1, 1)` | `27/64` | `(1, 1, 1)` |
| `(0, 1, 3, 2)` | `1/16` | `(1, 1, 2)` | `3/64` | `(1, 1, 3)` |
| `(0, 2, 1, 3)` | `1/16` | `(1, 2, 1)` | `1/32` | `(1, 3, 1)` |
| `(0, 2, 3, 1)` | **FORBIDDEN** | — | `1/64` | `(1, 3, 2)` |
| `(0, 3, 1, 2)` | **FORBIDDEN** | — | `1/32` | `(1, 1, 4)` |
| `(0, 3, 2, 1)` | **FORBIDDEN** | — | **FORBIDDEN** | — |
| `(1, 0, 2, 3)` | `1/16` | `(2, 1, 1)` | `3/64` | `(3, 1, 1)` |
| `(1, 0, 3, 2)` | **FORBIDDEN** | — | **FORBIDDEN** | — |
| `(1, 2, 0, 3)` | **FORBIDDEN** | — | `1/32` | `(3, 2, 1)` |
| `(1, 2, 3, 0)` | `1/16` | `(3, 1, 1)` | `1/16` | `(3, 2, 2)` |
| `(1, 3, 0, 2)` | `1/32` | `(2, 1, 2)` | `1/128` | `(3, 1, 3)` |
| `(1, 3, 2, 0)` | `1/32` | `(3, 1, 2)` | `1/128` | `(4, 1, 3)` |
| `(2, 0, 1, 3)` | **FORBIDDEN** | — | `1/64` | `(2, 3, 1)` |
| `(2, 0, 3, 1)` | **FORBIDDEN** | — | `1/64` | `(1, 4, 1)` |
| `(2, 1, 0, 3)` | **FORBIDDEN** | — | **FORBIDDEN** | — |
| `(2, 1, 3, 0)` | `1/16` | `(2, 2, 1)` | `1/64` | `(3, 3, 1)` |
| `(2, 3, 0, 1)` | `1/16` | `(1, 3, 1)` | `1/16` | `(1, 4, 2)` |
| `(2, 3, 1, 0)` | `1/16` | `(2, 3, 1)` | `1/32` | `(3, 3, 2)` |
| `(3, 0, 1, 2)` | `1/16` | `(1, 1, 3)` | `1/16` | `(1, 1, 5)` |
| `(3, 0, 2, 1)` | `1/16` | `(1, 2, 2)` | `1/64` | `(1, 3, 3)` |
| `(3, 1, 0, 2)` | `1/32` | `(2, 1, 3)` | `1/128` | `(3, 1, 4)` |
| `(3, 1, 2, 0)` | `1/32` | `(3, 1, 3)` | `3/128` | `(3, 2, 3)` |
| `(3, 2, 0, 1)` | `1/16` | `(1, 3, 2)` | `1/32` | `(1, 4, 3)` |
| `(3, 2, 1, 0)` | `1/8` | `(2, 2, 2)` | `1/64` | `(3, 3, 3)` |

---

### 1.2 Super-Exponential Collapse & Exact Topological Permutation Entropy Bounds (`[P]` + `[C]`)

**Theorem 1.2 (Super-Exponential Forbidden-Pattern Collapse & Topological Entropy Existence, `[P]`):**
For every odd $q \ge 3$ ($\alpha := \log_2 q$):
1. **Supermultiplicativity & Limit Existence:** Inserting a single separator step $a_{\mathrm{sep}} \ge a_{\mathrm{cut}}(m_1 + m_2, q)$ between any word $w_1$ realizing $\pi_1 \in \mathcal{A}_{m_1}(q)$ and any word $w_2$ realizing $\pi_2 \in \mathcal{A}_{m_2}(q)$ forces every term of the second block strictly below every term of the first block while preserving internal orderings. Thus $(\pi_1, \pi_2) \mapsto \pi(w_1, a_{\mathrm{sep}}, w_2)$ is injective, giving
   $$|\mathcal{A}_{m_1 + m_2}(q)| \ge |\mathcal{A}_{m_1}(q)| \cdot |\mathcal{A}_{m_2}(q)| \qquad \forall m_1, m_2 \ge 1.$$
   By Fekete's Lemma, the topological ordinal-pattern entropy exists and satisfies $h_{\mathrm{top}}^{\mathrm{ord}}(q) = \lim_{m \to \infty} \frac{1}{m}\log_2 |\mathcal{A}_m(q)| = \sup_{m \ge 1} \frac{1}{m}\log_2 |\mathcal{A}_m(q)|$.
2. **Finite Exponential Upper Bound (Rank-Compressed Stars-and-Bars):** Write $L_j = B_j + \{j\alpha\}$ where $B_j := \lfloor j\alpha \rfloor - A_j \in \mathbb{Z}$ and $\{j\alpha\} \in [0, 1)$ depends only on $j$. Let $\tilde{B}_j := \phi(B_j) \in \{0, \dots, R-1\}$ ($R \le m$) be the rank-compressed integer sequence obtained by collapsing unused integer levels. Since $\phi$ preserves all equalities and strict inequalities of $B_j$, $(\tilde{B}_0, \dots, \tilde{B}_{m-1})$ uniquely determines $\pi(w)$ (via the fixed tie-breaker $\{j\alpha\}$). Moreover, setting $s_j := \lfloor (j+1)\alpha \rfloor - \lfloor j\alpha \rfloor \ge 1$, every jump satisfies $\tilde{B}_{j+1} - \tilde{B}_j \le \max(0, B_{j+1} - B_j) \le s_j - 1$, so $\delta_j := (s_j - 1) - (\tilde{B}_{j+1} - \tilde{B}_j) \in \mathbb{Z}_{\ge 0}$ uniquely determines $\pi(w)$ and satisfies
   $$\sum_{j=0}^{m-2} \delta_j = \lfloor (m-1)\alpha \rfloor - (m-1) + (\tilde{B}_0 - \tilde{B}_{m-1}) \le \lfloor (m-1)\alpha \rfloor.$$
   By stars-and-bars, for every $m \ge 2$:
   $$|\mathcal{A}_m(q)| \le \binom{\lfloor (m-1)\alpha \rfloor + m - 1}{m - 1}.$$
   By Stirling's formula:
   $$h_{\mathrm{top}}^{\mathrm{ord}}(q) \le (1 + \alpha)\log_2(1 + \alpha) - \alpha\log_2 \alpha < \infty,$$
   proving **super-exponential collapse** $|\mathcal{A}_m(q)| / m! \le C_q^m / m! \to 0$. $\square$

**Table 1.2: Exact Realizable Pattern Counts $|\mathcal{A}_m(q)|$ & Exact Permutation Entropy $H_{\mathrm{PE}}(m)$ (`[C]`, `p1_ordinal_fast.c`, `p1_dyadic_m10.c`, `p1_ordinal_exact.py`):**

| $m$ | $m!$ | $|\mathcal{A}_m(3)|$ | $|\mathcal{A}_m(3)|/m!$ | $\frac{1}{m}\log_2|\mathcal{A}_m(3)|$ | Exact $H_{\mathrm{PE}}^{(3)}(m)$ | $h_{\mathrm{PE}}^{(3)}(m)$ | $|\mathcal{A}_m(5)|$ | $|\mathcal{A}_m(5)|/m!$ | $\frac{1}{m}\log_2|\mathcal{A}_m(5)|$ | $H_{\mathrm{PE}}^{(5)}(m)$ | $h_{\mathrm{PE}}^{(5)}(m)$ |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `2` | `2` | `2` | `1.00000` | `0.50000` | `1` (`1.000000`) | `1.000000` | `2` | `1.00000` | `0.50000` | `0.811278` | `0.811278` |
| `3` | `6` | `6` | `1.00000` | `0.86165` | `5/2` (`2.500000`) | `1.500000` | `6` | `1.00000` | `0.86165` | `1.966917` | `1.155639` |
| `4` | `24` | `16` | `0.66667` | `1.00000` | `31/8` (`3.875000`) | `1.375000` | `21` | `0.87500` | `1.09808` | `3.323919` | `1.357002` |
| `5` | `120` | `48` | `0.40000` | `1.11699` | `87/16` (`5.437500`) | `1.562500` | `87` | `0.72500` | `1.28859` | `4.879182` | `1.555263` |
| `6` | `720` | `140` | `0.19444` | `1.18821` | `443/64` (`6.921875`) | `1.484375` | `384` | `0.53333` | `1.43083` | `6.480318` | `1.601136` |
| `7` | `5,040` | `425` | `0.08433` | `1.24733` | `17/2` (`8.500000`) | `1.578125` | `1,718` | `0.34087` | `1.53522` | `8.129948` | `1.649630` |
| `8` | `40,320` | `1,397` | `0.03465` | `1.30602` | `10393/1024` (`10.149414`) | `1.649414` | `8,155` | `0.20226` | `1.62418` | `9.859616` | `1.729668` |
| `9` | `362,880` | `4,419` | `0.01218` | `1.34550` | `751/64` (`11.734375`) | `1.584961` | — | — | — | — | — |
| `10` | `3,628,800` | `14,174` | `0.00391` | `1.37941` | exact dyadic (`0` non-$2^{-k}$) | — | — | — | — | — | — |

Combining Theorem 1.2 with Table 1.2 yields the certified topological entropy brackets (`[P]` + `[C]`):
$$1.37941 \le h_{\mathrm{top}}^{\mathrm{ord}}(3) \le 2.48844 \text{ bits/step}, \qquad 1.62418 \le h_{\mathrm{top}}^{\mathrm{ord}}(5) \le 3.17306 \text{ bits/step}.$$

---

### 1.3 Discovery: The Exact Dyadic Bandt–Pompe Collapse Theorem for $q = 3$ (`[P]` + `[C]`)

Inspection of Table 1.2 reveals a striking phenomenon: for $q = 3$, **every** $H_{\mathrm{PE}}^{(3)}(m)$ is an exact dyadic rational (`1`, `5/2`, `31/8`, `87/16`, `443/64`, `17/2`, `10393/1024`, `751/64`), and across all **`20,627`** realizable patterns in $\bigcup_{m=2}^{10} \mathcal{A}_m(3)$, **zero** patterns have a non-power-of-$2$ Haar probability (`non_pow2 = 0`), whereas $q = 5$ already produces non-dyadic denominators at $m = 2$ (`1` of `2` at $m=2$, `4` of `21` at $m=4$, `95` of `384` at $m=6$). This is not a finite-$m$ coincidence — it is a universal theorem of $q = 3$ symbolic dynamics:

**Theorem 1.3 (Exact Dyadic Bandt–Pompe Collapse & Strict Entropy Loss for $q = 3$, `[P]`):**
Let $\alpha = \log_2 3 \in (1, 2)$ and $\delta := \alpha - 1 = \log_2(3/2) \in (0, 1)$. For any $\pi \in \mathcal{A}_m(3)$, call $r \in \{0, \dots, m-2\}$ a **separator** of $\pi$ (written $r \in S(\pi)$) if $\max_{j > r} L_j < \min_{i \le r} L_i$. Then:
1. **Unique Internal Reconstruction:** The separators $S(\pi)$ partition $\{0, \dots, m-1\}$ into maximal separator-free blocks $I_0, \dots, I_s$. Inside every block $I_p = [u, v]$, **every** internal valuation $a_r$ ($r \in [u, v-1]$) is uniquely determined by $\pi|_{I_p}$.
2. **Exact Cartesian Fiber & Power-of-$2$ Haar Mass:** For each separator $r \in S(\pi)$ separating $I_p$ from $I_{p+1}$, letting $i^* = \arg\min_{i \in I_p} L_i$ and $j^* = \arg\max_{j \in I_{p+1}} L_j$, the preimage fiber $\pi^{-1}(\pi) \subset \mathbb{Z}_{\ge 1}^{m-1}$ is the exact Cartesian product
   $$\pi^{-1}(\pi) = \prod_{r \notin S(\pi)} \{a_r^*(\pi)\} \times \prod_{r \in S(\pi)} \{c_r(\pi), c_r(\pi)+1, \dots\}, \qquad c_r(\pi) = T_3[j^* - i^*] - \sum_{\substack{t = i^* \\ t \ne r}}^{j^*-1} a_t^*(\pi) \ge 2.$$
   Consequently, every pattern probability is a pure power of $2$:
   $$p_3(\pi) = 2^{-K(\pi)}, \qquad K(\pi) := \sum_{r \notin S(\pi)} a_r^*(\pi) + \sum_{r \in S(\pi)} (c_r(\pi) - 1) \in \mathbb{Z}_{\ge m-1}.$$
3. **Exact Dyadic Permutation Entropy & Exact Information-Loss Identity:** Conditioned on $\pi_m$, every non-separator $a_r$ has $0$ bits of residual entropy, while every separator excess $a_r - c_r(\pi_m) \sim \mathrm{Geom}_0(1/2)$ is an independent geometric variable of Shannon entropy identically $2$ bits. Therefore, for **every** $m \ge 2$:
   $$H_{\mathrm{PE}}^{(3)}(m) = 2(m - 1) - 2\,\mathbb{E}_3\bigl[|S(\pi_m)|\bigr] \in \mathbb{Z}\!\left[\tfrac{1}{2}\right].$$
4. **Asymptotic Strict Entropy Loss ($h_{\mathrm{PE}}^{(3)} < 2$):** Taking $m \to \infty$, let $M_+, M_-$ be two independent copies of the all-time supremum $\sup_{n \ge 0} (n\log_2 3 - A_n)$ of the negative-drift Haar walk ($\mathbb{E}[\Delta L] = \log_2 3 - 2 = -0.4150375 < 0$). The bi-infinite separator density is $p_{\mathrm{sep}} = \mathbb{P}(a_0 > \log_2 3 + M_+ + M_-) = \mathbb{E}[2^{-\lfloor \log_2 3 + M_+ + M_- \rfloor}]$. By Spitzer's identity (`[R: Spitzer 1956]`):
   $$\mathbb{P}(M_+ = 0) = \exp\!\left(-\sum_{n=1}^{\infty} \frac{1}{n}\,\mathbb{P}(A_n \le \lfloor n\log_2 3 \rfloor)\right) = 0.2863153983\ldots$$
   Hence $p_{\mathrm{sep}} \ge \frac{1}{2}\mathbb{P}(M_+ = 0)^2 = 0.04098825\ldots$, proving rigorously
   $$h_{\mathrm{PE}}^{(3)} = \lim_{m \to \infty} \frac{H_{\mathrm{PE}}^{(3)}(m)}{m} = 2(1 - p_{\mathrm{sep}}) \le 1.91802349 < 2 = H(\mathrm{Geom}(1/2)).$$

*Proof of (1):* On a separator-free block $I = [u, v]$, form the undirected graph $G = (I, E)$ with edge $\{i, j\} \in E$ whenever $A_j - A_i$ is uniquely fixed by $\pi|_I$. Whenever $L_t < L_{t+1}$, we must have $a_t = 1$ (since $a_t \ge 2 \implies L_{t+1} - L_t = \alpha - a_t < 0$), so $\{t, t+1\} \in E$ and $L_{t+1} - L_t = \delta < 1$. Whenever $L_t < L_k < L_{t+1}$ for any $k \in I$, $0 < (k - t)\alpha - (A_k - A_t) < \delta < 1$ uniquely pins $A_k - A_t = \lfloor (k - t)\alpha \rfloor$, so $\{t, k\} \in E$. Consider the compact set $\mathcal{U} := \bigl(\bigcup_{t \in [u,v-1],\, L_t < L_{t+1}} [L_t, L_{t+1}]\bigr) \cup \{L_k : k \in I\} \subset \mathbb{R}$. Any two intersecting upward intervals $[L_t, L_{t+1}]$ and $[L_s, L_{s+1}]$ either share an endpoint or contain an endpoint of the other in their interior, placing both endpoints in the same component of $G$; likewise any $L_k \in [L_t, L_{t+1}]$ connects to $t$ in $G$. Thus if $G$ were disconnected, $\mathcal{U}$ would be disconnected, so some $\theta \in (\min_I L, \max_I L) \setminus \mathcal{U}$ would split $I$ into nonempty sets $H = \{k : L_k > \theta\}$ and $B = \{k : L_k < \theta\}$ with no upward step crossing from $B$ to $H$. Hence all elements of $H$ must precede all elements of $B$, giving $H = [u, r]$ and $B = [r+1, v]$ for a unique $r \in [u, v-1]$ with $\max_{j > r} L_j < \theta < \min_{i \le r} L_i$, contradicting that $I$ is separator-free. Therefore $G$ is connected and every $a_r = A_{r+1} - A_r$ ($r \in [u, v-1]$) is uniquely determined. Parts (2)–(4) follow immediately since $[i^*, j^*-1]$ contains no other separator besides $r$. $\square$

*Numerical Calibration (`[C]`, `p1_ordinal_exact.py`):* Exact rational identity $H_{\mathrm{PE}}^{(3)}(m) = 2(m-1) - 2\mathbb{E}_3[|S(\pi_m)|]$ verified with `0` error for $m = 2 \dots 7$ ($\mathbb{E}[|S|] = 1/2, 3/4, 17/16, 41/32, 197/128, 7/4$). Lindley-recursion DP (`8,000` bins on $[0, 16]$, verifying $\mathbb{P}(M_+ = 0) = 0.286346$ vs. Spitzer `0.286315`) yields $p_{\mathrm{sep}} \approx 0.168785$ and asymptotic rate $h_{\mathrm{PE}}^{(3)} \approx 1.66243$ bits/step (`16.88%` permanent information loss vs. $2$ bits/step; contrast `5x+1`, which has positive drift $+0.3219 > 0$ and $h_{\mathrm{PE}}^{(5)}(8) = 1.7297$ climbing toward $2$).

---

### 1.4 Large-Seed Haar Verification (`2,000,000` Trials) & Unconditional Ghost-Free Theorem (`[P]` + `[C]`)

**Large-Seed Haar Verification (`[C]`, `p1_ordinal_fast.c`):** Across **`2,000,000`** independent random odd seeds in $[10^{12}, 10^{12} + 2^{40}]$ on each of `3x+1`, `3x-1`, `3x+5`, and `5x+1`, all $m = 3, 4, 5$ empirical pattern frequencies match our exact rational Haar laws with zero ties, zero Ghost Patterns, and zero statistical bias:

| Map | $N$ trials | Ties | Ghost ($m=4, 5$) | $\max |z|$ ($m=3$) | $\max |z|$ ($m=4$) | $\max |z|$ ($m=5$) | $\chi^2_{m=4}$ (df) |
| :--- | :---: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3x+1` | `2,000,000` | `0` | `0, 0` | `2.854` | `2.544` | `1.745` | `17.25` (`15`) |
| `3x-1` | `2,000,000` | `0` | `0, 0` | `1.176` | `1.999` | `2.720` | `12.23` (`15`) |
| `3x+5` | `2,000,000` | `0` | `0, 0` | `0.554` | `2.010` | `1.425` | `10.17` (`15`) |
| `5x+1` | `2,000,000` | `0` | `0, 0` | `1.287` | `1.995` | `2.302` | `16.36` (`20`) |

**Theorem 1.4 (100% Unconditional $m = 3, 4, 5, 6$ Asymptotic-Exactness & Ghost-Free Rigidity of `3x+1`, `[P]` + `[C]`):**
For **every** odd integer $x_0 \ge 1$ whose `3x+1` window $(x_0, \dots, x_{m-1})$ has $m$ distinct elements ($m \in \{3, 4, 5, 6\}$), the observed ordinal pattern $\pi_m(x_0)$ **equals** the exact asymptotic pattern $\pi(a_0, \dots, a_{m-2}) \in \mathcal{A}_m(3)$ identically. In particular, **`3x+1` is 100% Ghost-Free across all of $\mathbb{Z}_{\ge 1}$ for $m = 4, 5, 6$**.

*Proof:* Because $d = +1 > 0$, for every lag $r \ge 1$ and cumulative valuation $A_r = \sum_{s=0}^{r-1} a_s$,
$$x_r = \frac{3^r}{2^{A_r}} x_0 + \sum_{s=0}^{r-1} \frac{3^{r-1-s}}{2^{A_r - A_s}} > \frac{3^r}{2^{A_r}} x_0.$$
Hence whenever $3^r > 2^{A_r}$ (asymptotically $x_r > x_0$), we have $x_r > x_0$ unconditionally for ALL $x_0 \ge 1$. A discrepancy between actual and asymptotic sign can occur ONLY when $2^{A_r} > 3^r$ (i.e., $A_r \ge T_3[r]$) yet $x_r \ge x_0$. Using $A_r - A_s \ge r - s$ for $s \ge 1$ and $A_r \ge T_3[r]$:
- $r = 1$ ($T_3[1] = 2$): $x_1 \le \frac{3}{4} x_0 + \frac{1}{4} < x_0$ for all $x_0 \ge 3$ (and $x_0 = 1$ gives tie $1 \to 1$).
- $r = 2$ ($T_3[2] = 4$): $x_2 \le \frac{9}{16} x_0 + \frac{3}{16} + \frac{1}{2} = \frac{9}{16} x_0 + \frac{11}{16} < x_0$ for all $x_0 \ge 3$.
- $r = 3$ ($T_3[3] = 5$): $x_3 \le \frac{27}{32} x_0 + \frac{9}{32} + \frac{3}{4} + \frac{1}{2} = \frac{27}{32} x_0 + \frac{49}{32} < x_0$ for all $x_0 \ge 11$. Checking odd $x_0 \in \{1, 3, 5, 7, 9\}$: $\{1, 3, 5\}$ hit ties at $1$, while $x_0 = 7$ ($a=(1,1,2), A_3=4$) and $x_0 = 9$ ($a=(2,1,1), A_3=4$) have $A_3 < 5$. Zero exceptions!
- $r = 4$ ($T_3[4] = 7$): $x_4 \le \frac{81}{128} x_0 + \frac{27}{128} + \frac{9}{8} + \frac{3}{4} + \frac{1}{2} = \frac{81}{128} x_0 + \frac{331}{128} < x_0$ for all $x_0 \ge 9$, and $x_0 = 7$ gives $x_4 = 5 < 7$ ($A_4 = 7$). Zero exceptions!
- $r = 5$ ($T_3[5] = 8$): $x_5 \le \frac{243}{256} x_0 + \frac{81}{256} + \frac{27}{16} + \frac{9}{8} + \frac{3}{4} + \frac{1}{2} = \frac{243}{256} x_0 + \frac{1121}{256} < x_0$ for all $x_0 \ge 87$. Exhaustive verification (`p1_ordinal_exact.py`, all odd $x_0 \le 10{,}000$) confirms **`0` asymptotic mismatches and `0` Ghost Patterns** for $m = 6$. $\square$

*Contrast with $d \ne 1$ (`[C]`, `p1_ordinal_fast.c`):* Exhaustive search over all odd $x_0 \le 1{,}000{,}000$ finds `0` Ghost Patterns for $m = 4, 5$ on `3x+1`, `3x-1`, and `5x+1`, whereas **`3x+5`** exhibits an explicit **$m = 5$ Ghost Pattern at $x_0 = 17$**: $17 \to 7 \to 13 \to 11 \to 19$ ($a = (3, 1, 2, 1)$, pattern `(1, 3, 2, 0, 4) \notin \mathcal{A}_5(3)`, since asymptotically $81/128 < 1$ forces $x_4 < x_0$). Larger $|d|$ cycles explode with $m = 4$ Ghosts (Pillar 4).

---

## Pillar 2 — Knuth/Wilf–Stanley Pattern-Avoiding Orbits $\mathrm{Av}(\tau)$ & Exact Eulerian Statistics (`[P]` + `[C]`)

### 2.1 Complete Zero-Float Classification of Pattern-Avoiding `3x+1` Orbits (`[P]` + `[C]`)

By Theorem 1.4, on **every** nontrivial `3x+1` orbit ($x_t \ge 3$, encompassing all nontrivial cycles and all divergent orbits with $X_0 = 3$ and zero exceptions), $\pi_3(t) \in S_3$ is in exact correspondence with the edge $(\min(a_t, 3), \min(a_{t+1}, 3))$ on the 3-state automaton $V = \{1, 2, 3^+\}$:

| Pattern $\pi_3$ | Valuation Pair $(a_t, a_{t+1})$ | Pattern $\pi_3$ | Valuation Pair $(a_t, a_{t+1})$ |
| :---: | :---: | :---: | :---: |
| `(0, 1, 2)` | `(1, 1)` | `(1, 2, 0)` | `(3+, 1)` |
| `(0, 2, 1)` | `(1, 2)` | `(2, 0, 1)` | `(1, 3+)` |
| `(1, 0, 2)` | `(2, 1)` | `(2, 1, 0)` | `{2, 3+} x {2, 3+}` |

Furthermore, on any $3x + d$ ($d \ne 0$), a pure `1`-run $a_t = \dots = a_{t+r-1} = 1$ satisfies $x_{t+r} + d = (3/2)^r(x_t + d)$, forcing $2^r \mid (x_t + d)$, hence $r \le v_2(x_t + d) - 1 < \infty$ (**Finite-`1`-Run Lemma, `[P]`**). Thus the singleton self-loop `{1 -> 1}` cannot sustain any cycle or divergent orbit.

**Theorem 2.1 (Complete $m = 3$ and $m = 4$ Pattern-Avoidance Classification on `3x+1`, `[P]` + `[C]`):**
Running exact Tarjan SCC decomposition and zero-float integer Karp cycle-mean analysis ($2^P > 3^Q$, $\Delta = \infty$, $X_0 = 3$, zero Baker/Rhin/Barina; `p2_pattern_avoid_and_eulerian.py`):
1. **$m = 3$ Singles (`0 / 6` killed):** Every single-pattern avoidance class $\mathrm{Av}(\tau)$ survives on the valuation automaton: $\mathrm{Av}((0,1,2))$ has $\mu^* = 3/2 < \log_2 3$ (witnessed by `(1, 2)^\infty`, e.g. `3x-1: {5, 7}`), and the other `5` singles have $\mu^* = 1 < \log_2 3$.
2. **$m = 3$ Pairs (`4 / 15` unconditionally killed, `11 / 15` surviving):** Exactly `4` pair-avoidance classes eliminate ALL nontrivial `3x+1` cycles and ALL divergent `3x+1` orbits, each with exact integer Karp minimum mean $\mu^* = 2/1 > \log_2 3$ ($2^2 = 4 > 3^1 = 3$):
   - $\mathrm{Av}((0,1,2), (0,2,1))$ (`11`-free & `12`-free): global integer potential $\phi(1) = -1, \phi(2) = 0, \phi(3^+) = 0$ certifies $w(u) + \phi(v) - \phi(u) \ge 2$ on every allowed edge.
   - $\mathrm{Av}((0,1,2), (1,0,2))$ (`11`-free & `21`-free): global integer potential $\phi(1) = 0, \phi(2) = 1, \phi(3^+) = 1$ certifies $w(u) + \phi(v) - \phi(u) \ge 2$ on every allowed edge.
   - $\mathrm{Av}((0,2,1), (2,0,1))$ (`12`-free & `1,3+`-free): state `1` has no exit to `{2, 3+}`; by Finite-`1`-Run, any infinite orbit never visits `1`, so $a_t \ge 2$ forever ($\phi \equiv 0$, $\mu^* = 2$).
   - $\mathrm{Av}((1,0,2), (1,2,0))$ (`21`-free & `3+1`-free): state `1` has no entry from `{2, 3+}`; by Finite-`1`-Run, after at most $v_2(x_0+1)-1$ steps every orbit stays in `{2, 3+}` forever ($\phi \equiv 0$, $\mu^* = 2$).
3. **$m = 3$ Triples (`15 / 20` unconditionally killed, `5 / 20` surviving):** Beyond the `13` triples containing a killed pair, **two new minimal killed triples** arise with **zero active SCC** (all infinite walks impossible):
   - $\mathrm{Av}((0,2,1), (1,2,0), (2,1,0))$ (state `3+` becomes a dead end; `1 -> 1` finite).
   - $\mathrm{Av}((1,0,2), (2,0,1), (2,1,0))$ (state `2` becomes a dead end; `1 -> 1` finite).
   The `5` surviving triples are $\mathrm{Av}((0,1,2),(1,2,0),(2,0,1))$, $\mathrm{Av}((0,1,2),(1,2,0),(2,1,0))$, $\mathrm{Av}((0,1,2),(2,0,1),(2,1,0))$ ($\mu^* = 3/2$), $\mathrm{Av}((0,2,1),(1,0,2),(2,1,0))$ ($\mu^* = 1$), and $\mathrm{Av}((1,2,0),(2,0,1),(2,1,0))$ ($\mu^* = 1$).
4. **$m = 4$ Singles & Pairs (`0 / 16` singles, `0 / 120` pairs killed):** On the exact 9-state, 27-edge $m = 4$ valuation automaton ($X_0 = 3$), deleting any 1 or 2 realizable patterns always leaves at least one low-mean cycle (`(1,2)^\infty`, `(1^r 2)^\infty`, or `(1^r 3)^\infty`) intact; the sharp threshold for $m = 4$ avoidance kills is $\ge 3$ forbidden patterns. $\square$

**Honest Epistemic Separation — Topological vs. Arithmetic Kills (`[P]`):**
- For **periodic cycles** ($K \ge 3$) of *any* map on distinct reals, every cycle attains a global maximum (forcing `(0,2,1)` or `(2,0,1)` at $m-1$, and `(0,1,2)` or `(1,0,2)` at $m-2$) and a global minimum (forcing `(1,0,2)` or `(1,2,0)` at $\ell-1$, and `(0,1,2)` or `(0,2,1)` at $\ell$). Thus all `4` killed pairs are *already topologically impossible* as ordinal cycles ($K \ge 3$), whereas on the **valuation-pair automaton**, `33`, `36`, `13`, and `13` real primitive `3x ± d` cycles DO reside inside them (Pillar 4)!
- For **divergent orbits** in $\mathbb{Z}_{>0}$, $\mathrm{Av}((0,1,2),(0,2,1))$ (forces strictly decreasing subsequence) and $\mathrm{Av}((0,1,2),(1,0,2))$ (forces $x_{t+2} < \max(x_t, x_{t+1})$, hence boundedness) are also topologically impossible in $\mathbb{Z}_{>0}$, whereas **$\mathrm{Av}((0,2,1),(2,0,1))$, $\mathrm{Av}((1,0,2),(1,2,0))$, and both minimal killed triples** admit divergent sequences in $\mathbb{Z}_{>0}$ (e.g., strictly increasing sequences, and non-monotone divergent sequences such as $10, 20, 5, 30, 40, 2, \dots$ in $\mathrm{Av}((0,2,1),(1,2,0),(2,1,0))$) — and are killed **purely by `3x+1` arithmetic**!

---

### 2.2 Exact Rational Eulerian Statistics (`des`, `maj`, `inv`) & $3\times$ Variance Inflation (`[P]` + `[C]`)

**Theorem 2.2 (Closed-Form Rational Eulerian Moments for Haar Collatz Walks, `[P]`):**
Let $p_q(r) := \mathbb{P}_q(A_r > r\log_2 q) = 1 - \sum_{n=r}^{\lfloor r\log_2 q \rfloor} \binom{n-1}{r-1} 2^{-n}$ be the exact rational lag-$r$ inversion probability ($p_3(1) = 1/2$, $p_5(1) = 1/4$). Under the i.i.d. Haar valuation law $a_i \sim \mathrm{Geom}(1/2)$, the descent indicators $\mathbf{1}[x_i > x_{i+1}] = \mathbf{1}[a_i \ge \lceil \log_2 q \rceil]$ are independent $\mathrm{Bernoulli}(p_q(1))$, yielding for every $m \ge 2$:
$$\mathbb{E}_q[\operatorname{des}(\rho_m)] = p_q(1)(m - 1), \qquad \operatorname{Var}_q(\operatorname{des}(\rho_m)) = p_q(1)(1 - p_q(1))(m - 1),$$
$$\mathbb{E}_q[\operatorname{maj}(\rho_m)] = p_q(1)\frac{m(m - 1)}{2}, \qquad \operatorname{Var}_q(\operatorname{maj}(\rho_m)) = p_q(1)(1 - p_q(1))\frac{(m - 1)m(2m - 1)}{6},$$
$$\mathbb{E}_q[\operatorname{inv}(\rho_m)] = \sum_{r=1}^{m-1} (m - r)\,p_q(r) = \frac{m(m - 1)}{2} - \sum_{r=1}^{m-1} (m - r)\sum_{n=r}^{\lfloor r\log_2 q \rfloor} \binom{n-1}{r-1} 2^{-n}. \qquad \square$$

**Structural Consequences (`[P]` + `[C]`):**
1. **`3x+1` Exact Mean Match with $3\times$ Variance Inflation:** On $q = 3$ ($p_3(1) = 1/2$), $\mathbb{E}_3[\operatorname{des}] = \frac{m-1}{2}$ and $\mathbb{E}_3[\operatorname{maj}] = \frac{m(m-1)}{4}$ match uniform $S_m$ identically, yet $\operatorname{Var}_3(\operatorname{des}) = \frac{m-1}{4}$ is **asymptotically $3\times$ larger** than uniform $S_m$'s $\frac{m+1}{12}$ (and $\operatorname{Var}_3(\operatorname{maj}) = \frac{(m-1)m(2m-1)}{24}$ vs. uniform $\frac{m(m-1)(2m+5)}{72}$, also $3\times$ asymptotically) because adjacent descents are independent ($\operatorname{Cov} = 0$) instead of negatively correlated ($\operatorname{Cov} = -1/12$).
2. **Exact $m = 4$ Inversion Symmetry Breaking:** On $q = 3$, $p_3(1) = 1/2$ and $p_3(2) = 1/2$ identically, so $\mathbb{E}_3[\operatorname{inv}] = \frac{m(m-1)}{4}$ still matches uniform $S_m$ at $m = 2, 3$! Symmetry breaks for the first time at $r = 3$ ($p_3(3) = 11/16$), lifting $\mathbb{E}_3[\operatorname{inv}(\rho_4)] = \mathbf{51/16 = 3.1875} > 3.0000$. As $m \to \infty$, $p_3(r) \to 1$ exponentially, so $\mathbb{E}_3[\operatorname{inv}] \sim \frac{m^2}{2}$ ($2\times$ uniform).
3. **`5x+1` Drift Reversal:** On $q = 5$ ($p_5(1) = 1/4$), $\mathbb{E}_5[\operatorname{des}] = \frac{m-1}{4}$ and $\mathbb{E}_5[\operatorname{maj}] = \frac{m(m-1)}{8}$ are **half** of uniform $S_m$, and $p_5(r) \to 0$ exponentially, forcing $\mathbb{E}_5[\operatorname{inv}] = O(m)$ (zero fraction of $\binom{m}{2}$).

**Table 2.1: Exact Rational Eulerian Moments (`[C]`, `p2_pattern_avoid_and_eulerian.py`) & `2,000,000`-Seed Verification (`p1_ordinal_fast.c`):**

| $q$ | $m$ | $\mathbb{E}[\operatorname{des}]$ | $\operatorname{Var}(\operatorname{des})$ | $\mathbb{E}[\operatorname{maj}]$ | $\operatorname{Var}(\operatorname{maj})$ | Exact $\mathbb{E}[\operatorname{inv}]$ | Uniform $\mathbb{E}[\operatorname{inv}]$ | $\operatorname{Var}(\operatorname{inv})$ |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `3` | `3` | `1.00000` | `0.50000` | `1.50000` | `1.25000` | `3/2` (`1.50000`) | `1.50000` | `1.250000` |
| `3` | `4` | `1.50000` | `0.75000` | `3.00000` | `3.50000` | `51/16` (`3.18750`) | `3.00000` | `3.839844` |
| `3` | `5` | `2.00000` | `1.00000` | `5.00000` | `7.50000` | `177/32` (`5.53125`) | `5.00000` | `9.061523` |
| `3` | `6` | `2.50000` | `1.25000` | `7.50000` | `13.75000` | `1107/128` (`8.64844`) | `7.50000` | `17.911560` |
| `3` | `7` | `3.00000` | `1.50000` | `10.50000` | `22.75000` | `3203/256` (`12.51172`) | `10.50000` | `31.773300` |
| `5` | `4` | `0.75000` | `0.56250` | `1.50000` | `2.62500` | `55/32` (`1.71875`) | `3.00000` | `3.342773` |
| `5` | `6` | `1.25000` | `0.93750` | `3.75000` | `10.31250` | `4417/1024` (`4.31348`) | `7.50000` | `16.066710` |

*Empirical `2,000,000`-seed verification at $m = 4$ (`p1_ordinal_fast.c`):*
- `3x+1`: $\hat{\mathbb{E}}[\operatorname{des}] = 1.50064$ ($\widehat{\operatorname{Var}} = 0.75077$), $\hat{\mathbb{E}}[\operatorname{maj}] = 3.00043$ ($\widehat{\operatorname{Var}} = 3.50311$), $\hat{\mathbb{E}}[\operatorname{inv}] = 3.18849$ ($\widehat{\operatorname{Var}} = 3.84181$).
- `5x+1`: $\hat{\mathbb{E}}[\operatorname{des}] = 0.74950$ ($\widehat{\operatorname{Var}} = 0.56205$), $\hat{\mathbb{E}}[\operatorname{maj}] = 1.49889$ ($\widehat{\operatorname{Var}} = 2.62292$), $\hat{\mathbb{E}}[\operatorname{inv}] = 1.71729$ ($\widehat{\operatorname{Var}} = 3.34079$).

---

## Pillar 3 — Sylow-$2$ Wreath-Product Structure, Universal Sign-Stabilization, & 2-Adic Fixed-Point Rigidity of the Terras Bijection $Q_k^{(q, d)} \in S_{2^k}$ (`[P]` + `[C]`)

Recall the Terras parity-vector bijection $Q_k^{(q, d)} : \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \mathbb{Z}/2^k\mathbb{Z}$, $Q_k^{(q,d)}(x) := \sum_{j=0}^{k-1} (C_{q,d}^j(x) \bmod 2)\,2^j$.

### 3.1 Sylow-$2$ Wreath-Product & Cycle-Lifting Theorem (`[P]` + `[C]`)

**Theorem 3.1 (Sylow-$2$ Iterated Wreath-Product Structure of $Q_k^{(q, d)}$, `[P]`):**
For every odd $q, d$ and every $k \ge 1$:
1. Because the first $k$ parity bits depend only on $x \bmod 2^k$, the projection $\pi_k : \mathbb{Z}/2^{k+1}\mathbb{Z} \to \mathbb{Z}/2^k\mathbb{Z}$ is a 2-to-1 equivariant covering map ($\pi_k \circ Q_{k+1} = Q_k \circ \pi_k$). Hence $Q_k^{(q, d)}$ acts as an automorphism of the rooted complete binary tree $\mathcal{T}_k$ of residue classes modulo $2^0, 2^1, \dots, 2^k$:
   $$Q_k^{(q, d)} \in \operatorname{Aut}(\mathcal{T}_k) \cong \underbrace{C_2 \wr C_2 \wr \dots \wr C_2}_{k \text{ times}} \cong \operatorname{Syl}_2(S_{2^k}).$$
   (Since $Q_1 = \mathrm{id}$, $Q_k$ lies in the index-$2$ subgroup $\operatorname{Aut}(\mathcal{T}_{k-1}) \times \operatorname{Aut}(\mathcal{T}_{k-1})$.)
2. Every cycle $C$ of $Q_k$ of length $L$ lifts in $Q_{k+1}$ to either **two cycles of length $L$** (a *split*) or **one cycle of length $2L$** (a *double*). By induction from $Q_1 = \mathrm{id}$, **every cycle length of $Q_k^{(q, d)}$ is a power of $2$**, and consequently the permutation group order equals the longest cycle length identically: $\operatorname{ord}(Q_k^{(q, d)}) = L_{\max}(Q_k^{(q, d)})$.
3. Because $Q_{k+1}(2m) = 2\,Q_k(m)$ maps even cycles bijectively onto cycles of $Q_k$, $c(Q_{k+1}) = c(Q_k) + c_{\mathrm{odd}}(Q_{k+1})$. Comparing with $c(Q_{k+1}) = 2\,\operatorname{split}_{k+1} + \operatorname{double}_{k+1} = c(Q_k) + \operatorname{split}_{k+1}$ gives the exact identity
   $$\operatorname{split}_{k+1} = c_{\mathrm{odd}}(Q_{k+1}), \qquad \operatorname{double}_{k+1} = c(Q_k) - c_{\mathrm{odd}}(Q_{k+1}), \qquad \operatorname{sgn}(Q_{k+1}) = (-1)^{c(Q_{k+1})} = (-1)^{\operatorname{double}_{k+1}}. \quad \square$$

---

### 3.2 Universal Exact Sign-Stabilization Theorem & Non-Conjugacy of `3x+1` and `3x-1` (`[P]` + `[C]`)

Notice first that $C_{q, d}(d\cdot n) = d\cdot C_{q, 1}(n)$ preserves parity for any odd $d$, giving the **right-multiplication** identity $Q_k^{(q, d)} = Q_k^{(q, 1)} \circ M_{d^{-1}, k}$ (where $M_{u, k}(x) = u x \bmod 2^k$). In particular, $Q_k^{(3, -1)} = Q_k^{(3, +1)} \circ \nu_k$ ($\nu_k(x) = -x \bmod 2^k$) is **right-multiplication**, NOT conjugation — so `3x+1` and `3x-1` have completely distinct cycle types in $S_{2^k}$! Even stronger, we obtain the **exact closed-form sign of $Q_n^{(q, d)}$ for ALL odd $(q, d)$ and ALL $n \ge 1$**:

**Theorem 3.2 (Universal Exact Sign-Stabilization Theorem for $Q_n^{(q, d)} \in S_{2^n}$, `[P]`):**
For **every** odd $q$, **every** odd $d$, and **every** $n \ge 1$:
$$\operatorname{sgn}\!\left(Q_1^{(q, d)}\right) = +1, \qquad \operatorname{sgn}\!\left(Q_2^{(q, d)}\right) = (-1)^{(q + d)/2}, \qquad \operatorname{sgn}\!\left(Q_n^{(q, d)}\right) = -(-1)^{(d - 1)/2} = \begin{cases} -1 & d \equiv 1 \pmod 4, \\ +1 & d \equiv 3 \pmod 4 \end{cases} \quad (\forall n \ge 3).$$

*Proof:*
1. **Sign of Odd Multiplication $M_{u, k}(x) = u x \bmod 2^k$:** Decompose $\mathbb{Z}/2^k\mathbb{Z}$ into $\{0\}$ and dyadic shells $S_r \cong G_{k-r} := (\mathbb{Z}/2^{k-r}\mathbb{Z})^\times$ ($r = 0, \dots, k-1$). On a group $G$ of order $N = 2^t$, multiplication by an element of order $m \mid N$ has sign $(-1)^{N - N/m}$, which is $-1$ iff $m = N$ (i.e., $G$ is cyclic and $u$ generates $G$). For $k - r \ge 3$, $G_{k-r} \cong C_2 \times C_{2^{k-r-2}}$ is **non-cyclic**, so $m \le N/2$ and every shell $r \le k-3$ contributes sign $+1$. Shell $k - r = 1$ has size $1$ (sign $+1$). Only shell $k - r = 2$ ($G_2 = \{1, 3\}$, present iff $k \ge 2$) contributes sign $(-1)^{(u-1)/2}$. Thus $\operatorname{sgn}(M_{u, 1}) = +1$ and $\operatorname{sgn}(M_{u, k}) = (-1)^{(u-1)/2}$ for all $k \ge 2$.
2. **Exact Two-Factor Decomposition of $Q_{k+1}^{(q, d)}$:** From $Q_{k+1}(x) = (x \bmod 2) + 2\,Q_k(C_{q,d}(x) \bmod 2^k)$, factor $Q_{k+1}^{(q, d)} = \widehat{Q}_k^{(q, d)} \circ \Phi_{k+1}^{(q, d)}$, where:
   - $\widehat{Q}_k(2m + b) := 2\,Q_k(m) + b$ consists of two disjoint copies of $Q_k$ (one on evens, one on odds), hence $\operatorname{sgn}(\widehat{Q}_k) = \operatorname{sgn}(Q_k)^2 = +1$ identically for all $k \ge 1$!
   - $\Phi_{k+1}(2m) = 2m$ (identity on evens) and $\Phi_{k+1}(2m+1) = 1 + 2\bigl((q m + c) \bmod 2^k\bigr)$ on odds, where $c := \frac{q+d}{2}$. Thus $\operatorname{sgn}(\Phi_{k+1}) = \operatorname{sgn}(T_{c, k} \circ M_{q, k})$ on $\mathbb{Z}/2^k\mathbb{Z}$.
3. **Evaluation:** Translation by $1$ on $\mathbb{Z}/2^k\mathbb{Z}$ is a single $2^k$-cycle (sign $-1$ for all $k \ge 1$), so $\operatorname{sgn}(T_{c, k}) = (-1)^c = (-1)^{(q+d)/2}$. Multiplying by $\operatorname{sgn}(M_{q, k})$ gives:
   - $n = 2$ ($k = 1$): $\operatorname{sgn}(Q_2) = (-1)^{(q+d)/2} \cdot (+1) = (-1)^{(q+d)/2}$.
   - $n \ge 3$ ($k = n - 1 \ge 2$): $\operatorname{sgn}(Q_n) = (-1)^{(q+d)/2} \cdot (-1)^{(q-1)/2} = (-1)^{q + (d-1)/2} = -(-1)^{(d-1)/2}$ (since $q$ is odd, $(-1)^q = -1$). $\square$

**Corollaries (`[P]` + `[C]`):**
- For **every** $n \ge 2$, $\operatorname{sgn}(Q_n^{(3,-1)}) = -\operatorname{sgn}(Q_n^{(3,+1)})$ and $\operatorname{sgn}(Q_n^{(3,+5)}) = +\operatorname{sgn}(Q_n^{(3,+1)})$.
- For **every** $n \ge 3$, $Q_n^{(3,+1)} \notin A_{2^n}$ (always an odd permutation, odd cycle count, odd doubling count), while $Q_n^{(3,-1)} \in A_{2^n}$ (always even).
- **Certification (`[C]`, `p3_terras_symgroup.c`):** Verified with **`0` violations** across all `8` maps (`3x+1`, `3x-1`, `3x+5`, `3x-5`, `3x+7`, `5x+1`, `5x-1`, `7x+1`) for $k = 1 \dots 12$ (`96 / 96` exact, including `5x-1` = `++++++++++++`!) and across the `4` core maps for $k = 1 \dots 16$ (`64 / 64` exact).

---

### 3.3 Exact 2-Adic Fixed-Point Trichotomy & $k = 1 \dots 16$ Symmetric-Group Atlas (`[P]` + `[C]`)

**Theorem 3.3 (Positive-Integer Self-Coding Impossibility & 2-Adic Fixed-Point Trichotomy, `[P]` + `[C]`):**
1. **No Positive-Integer Self-Coder (`[P]`):** For every odd $q \ge 3$, odd $d \ge 1$, and positive integer $x \ge 1$, the orbit $C_{q, d}^j(x)$ stays strictly positive and therefore visits infinitely many odd integers; hence $Q^{(q,d)}(x) = \sum_{j \ge 0} (C_{q,d}^j(x) \bmod 2) 2^j$ has infinitely many $1$-bits and cannot equal the finite binary integer $x$. Thus $x = 0$ is the **unique** non-negative integer fixed point of $Q^{(q, d)}$.
2. **Exact $\operatorname{fix}(Q_k) \equiv 2$ Law when $q + d \equiv 2 \pmod 4$ (`[P]`):** Writing $x = 2m + b$, even fixed points satisfy $Q_{k-1}(m) = m$ (injective lift $m \mapsto 2m$), while odd fixed points satisfy $Q_{k-1}(q m + \frac{q+d}{2}) = m$. Reducing mod $2$ forces $(q-1)m + \frac{q+d}{2} \equiv 0 \pmod 2 \iff q + d \equiv 0 \pmod 4$. Hence whenever $q + d \equiv 2 \pmod 4$ (including **`3x-1`** and **`5x+1`**), there are **zero** odd fixed points for all $k \ge 2$, forcing $\operatorname{Fix}(Q_k) = \{0, 2^{k-1}\}$ ($\operatorname{fix}(Q_k) \equiv 2$ for all $k \ge 1$) and making $0$ the unique fixed point in $\mathbb{Z}_2$.
3. **Contrasting $q + d \equiv 0 \pmod 4$ Behavior (`3x+5` vs. `3x+1`, `[P]` + `[C]`):** On `3x+5`, odd fixed points die out completely at $k = 5$, locking $\operatorname{fix}(Q_k^{(3,+5)}) \equiv 8$ for all $k \ge 4$ (all divisible by $2^{k-4}$, so $0$ is again the unique 2-adic fixed point). In stark contrast, **`3x+1`** possesses **two exact infinite rational 2-adic fixed-point families**:
   - $\{-2^r : r \ge 0\} \subset \mathbb{Z}_2$ (from $C_{3,+1}(-1) = -1 \implies Q(-1) = \sum_{j \ge 0} 2^j = -1$), and
   - $\{2^r / 3 : r \ge 0\} \subset \mathbb{Z}_2$ (from $C_{3,+1}(1/3) = 1 \to 2 \to 1 \to \dots \implies Q(1/3) = 1 + 2\sum_{j \ge 0} 4^j = 1 - 2/3 = 1/3$, self-coding the trivial Collatz cycle `{1, 2}`!),
   plus branching transient fixed points reaching `fix(Q_16) = 182` (`20` odd at $k = 16$). All `16` residues of $\{-2^r\}$ and all `16` residues of $\{2^r / 3\}$ verified identically at $k = 16$ (`p3_terras_symgroup.c`). $\square$

**Table 3.1: Exact Symmetric-Group Atlas of $Q_k^{(q, d)} \in S_{2^k}$ (`k = 1 .. 16`, `[C]`, `p3_terras_symgroup.c`, `0` non-power-of-$2$ cycles):**

| $k$ | $2^k$ | `3x+1`: $c$ / $\operatorname{sgn}$ / $\operatorname{fix}$ / $L_{\max}$ | `3x-1`: $c$ / $\operatorname{sgn}$ / $\operatorname{fix}$ / $L_{\max}$ | `3x+5`: $c$ / $\operatorname{sgn}$ / $\operatorname{fix}$ / $L_{\max}$ | `5x+1`: $c$ / $\operatorname{sgn}$ / $\operatorname{fix}$ / $L_{\max}$ |
| :-: | :-: | :---: | :---: | :---: | :---: |
| `1` | `2` | `2` / `+` / `2` / `1` | `2` / `+` / `2` / `1` | `2` / `+` / `2` / `1` | `2` / `+` / `2` / `1` |
| `2` | `4` | `4` / `+` / `4` / `1` | `3` / `-` / `2` / `2` | `4` / `+` / `4` / `1` | `3` / `-` / `2` / `2` |
| `3` | `8` | `7` / `-` / `6` / `2` | `4` / `+` / `2` / `4` | `7` / `-` / `6` / `2` | `5` / `-` / `2` / `2` |
| `4` | `16` | `13` / `-` / `10` / `2` | `6` / `+` / `2` / `4` | `11` / `-` / `8` / `4` | `9` / `-` / `2` / `2` |
| `5` | `32` | `23` / `-` / `16` / `4` | `10` / `+` / `2` / `4` | `17` / `-` / `8` / `4` | `15` / `-` / `2` / `4` |
| `6` | `64` | `39` / `-` / `22` / `4` | `16` / `+` / `2` / `8` | `25` / `-` / `8` / `8` | `23` / `-` / `2` / `8` |
| `7` | `128` | `63` / `-` / `30` / `8` | `28` / `+` / `2` / `8` | `39` / `-` / `8` / `8` | `35` / `-` / `2` / `16` |
| `8` | `256` | `105` / `-` / `44` / `16` | `48` / `+` / `2` / `16` | `61` / `-` / `8` / `16` | `51` / `-` / `2` / `32` |
| `9` | `512` | `165` / `-` / `58` / `32` | `82` / `+` / `2` / `16` | `95` / `-` / `8` / `16` | `71` / `-` / `2` / `64` |
| `10` | `1,024` | `253` / `-` / `68` / `64` | `136` / `+` / `2` / `32` | `149` / `-` / `8` / `32` | `95` / `-` / `2` / `128` |
| `11` | `2,048` | `377` / `-` / `80` / `128` | `222` / `+` / `2` / `64` | `229` / `-` / `8` / `64` | `125` / `-` / `2` / `256` |
| `12` | `4,096` | `565` / `-` / `96` / `256` | `344` / `+` / `2` / `128` | `335` / `-` / `8` / `128` | `165` / `-` / `2` / `512` |
| `13` | `8,192` | `833` / `-` / `122` / `512` | `528` / `+` / `2` / `256` | `487` / `-` / `8` / `256` | `211` / `-` / `2` / `1,024` |
| `14` | `16,384` | `1,217` / `-` / `144` / `1,024` | `794` / `+` / `2` / `512` | `689` / `-` / `8` / `512` | `265` / `-` / `2` / `2,048` |
| `15` | `32,768` | `1,759` / `-` / `162` / `2,048` | `1,174` / `+` / `2` / `1,024` | `973` / `-` / `8` / `1,024` | `327` / `-` / `2` / `4,096` |
| `16` | `65,536` | `2,523` / `-` / `182` / `4,096` | `1,716` / `+` / `2` / `2,048` | `1,347` / `-` / `8` / `2,048` | `397` / `-` / `2` / `8,192` |

**Wreath-Product Ergodic Deviations from Haar-Random $\operatorname{Syl}_2(S_{2^k})$ (`[C]`):**
In a uniform Haar-random element of $\operatorname{Syl}_2(S_{2^k})$, each cycle splits or doubles independently with probability `0.50000`, predicting $\mathbb{E}[c_k] = (3/2)^k$ (`656.84` at $k = 16$). All four Terras bijections deviate systematically from both full-$S_{2^k}$ Ewens/Golomb–Dickman (`0.62433`) AND Haar-Sylow-2:
- **Exact Constant Longest-Cycle Locking:** $L_{\max}(Q_k) / 2^k$ locks identically at **`1/16`** (`3x+1`, $k = 6..16$), **`1/32`** (`3x-1` & `3x+5`, $k = 9..16$), and **`1/8`** (`5x+1`, $k = 4..16$ — `13` straight period-doubling levels, leaving `62.5%` of $\mathbb{Z}/2^{16}\mathbb{Z}$ in just `10` giant cycles!).
- **Super-50% Doubling Bias at High $k$:** Cumulative doubling fraction across $k = 2..16$ is `0.5353` (`3x+1`, climbing to `0.5657` at $k=16$), `0.4954` (`3x-1`, climbing to `0.5383`), `0.5693` (`3x+5`, climbing to `0.6156`), and **`0.7183`** (`5x+1`, climbing to `0.7859` at $k=16$, where $c_{\mathrm{odd}}(Q_k)$ grows linearly $\sim 8k$ rather than exponentially!).

---

## Pillar 4 — Complete `404`-Cycle Audit, Gate-0 Calibration, & Honest Global Barrier (`[C]` + `[P]` + `[H]`)

Auditing all **`404`** nontrivial ($K \ge 2$) primitive positive $3x \pm d$ cycles ($1 \le |d| \le 299$, odd, $3 \nmid d$, $x_{\min} \le 200{,}000$; **`5,943`** nodes, $\max x = 2{,}277{,}097$; breakdown: `K=2: 14`, `K=3: 20`, `K=4: 24`, `K>=5: 346`) plus the **`3`** nontrivial positive `5x+1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`; `p4_404_cycles_audit.c`):

1. **Massive $m = 4, 5$ Ghost-Pattern Invasion on Real Cycles vs. `3x+1` Ghost-Free Rigidity (`[C]`):**
   - At $m = 4$ (`5,855` windows across `370` cycles with $K \ge 4$): **`627` Ghost windows (`10.71%`)** across **`188 / 370` (`50.81%`)** cycles (`601` on $d > 0$, `26` on $d < 0$), realizing **all `8 / 8`** asymptotically forbidden $m = 4$ patterns: `(1,2,0,3)` (`127`), `(0,3,1,2)` (`105`), `(2,0,3,1)` (`103`), `(1,0,3,2)` (`87`), `(2,1,0,3)` (`87`), `(0,3,2,1)` (`86`), `(2,0,1,3)` (`18`), `(0,2,3,1)` (`14`). Example on negative $d$: `3x-217` ($K=36$) exhibits `(433, 541, 703, 473) -> (0, 3, 1, 2)` and `(541, 703, 473, 601) -> (2, 0, 3, 1)`.
   - At $m = 5$ (`5,759` windows across `346` cycles with $K \ge 5$): **`1,079` Ghost windows (`18.74%`)** across **`177 / 346` (`51.16%`)** cycles (`1,038` on $d > 0$, `41` on $d < 0$), populating **`116 / 120`** permutations in $S_5$ (vs. only `48 / 120` in $\mathcal{A}_5(3)$!).
   - Consequently, empirical cycle permutation entropy **exceeds** the asymptotic Haar value at $m = 4$ (`4.1357` vs. `3.8750`) and $m = 5$ (`5.9883` vs. `5.4375`), while staying slightly below Haar at $m = 3$ (`2.4656` vs. `2.5000`).
2. **Non-Vacuous Gate-0 Calibration of Pillar 2's Killed Pairs (`[C]`):**
   - Across all `404` cycles on the valuation-pair automaton, our `4` unconditionally killed `3x+1` pairs contain **`33 / 404`** (`Av((0,1,2),(0,2,1))`, e.g. `3x+7: {5, 11}`, $a=(1,3)$), **`36 / 404`** (`Av((0,1,2),(1,0,2))`, e.g. `3x+23: {5, 19}`, $a=(1,4)$), **`13 / 404`** (`Av((0,2,1),(2,0,1))`, e.g. `3x+97: {13, 17, 37}`, $a=(3,2,4)$), and **`13 / 404`** (`Av((1,0,2),(1,2,0))`, e.g. `3x+97: {13, 17, 37}`), confirming the kills genuinely exploit $d = +1$ rather than generic $3x + d$ structure.
   - Simultaneously, ordinal avoidance on $K \ge 3$ cycles gives `0 / 390` for all `4` pairs (confirming the topological min/max obstruction proved in Pillar 2), while surviving pairs achieve up to `54 / 390` ordinal hits (`Av((0,2,1),(1,0,2))`).
3. **Zero-Drift Cycle Eulerian Bias (`[C]`):** On all `5,855` $m = 4$ real-cycle windows:
   - $\hat{\mathbb{E}}[\operatorname{des}] = \mathbf{1.25073}$ (vs. Haar `1.50000`; `1.27463` for $d > 0$, `1.15141` for $d < 0$), reflecting the zero-net-drift cycle balance $\sum a_t \approx K\log_2 3$ (`~58.3%` upward `a=1` steps vs. `50%` Haar);
   - $\hat{\mathbb{E}}[\operatorname{maj}] = \mathbf{2.50145}$ (identically $2\,\hat{\mathbb{E}}[\operatorname{des}]$ by cyclic symmetry);
   - $\hat{\mathbb{E}}[\operatorname{inv}] = \mathbf{2.50658}$ (`2.55351` for $d > 0$, `2.31162` for $d < 0$), strictly below both Haar (`3.18750`) and uniform $S_4$ (`3.00000`) because cycles rise via gradual $+0.585$ climbs and reset via sharp drops.

### Honest Global Barrier (`[H]`)

1. **Ordinal-Pattern & Pattern-Avoidance Barrier (`[H]`):** Every finite-window Bandt–Pompe ordinal pattern $\pi_m$ on large `3x+1` orbits is a deterministic factor of the valuation word $(a_0, \dots, a_{m-2})$ (Theorem 1.3 proves it retains all non-separator valuations and forgets only separator tails). Consequently, ordinal-pattern avoidance `Av(F)` is strictly weaker than local valuation-word avoidance: it eliminates only sparse zero-density slices of trajectories (`4/15` $m=3$ pairs, `0/120` $m=4$ pairs), whereas hypothetical high-period `3x+1` cycles or divergent orbits with Haar-like local pattern frequencies visit all `6` $m=3$ patterns and all `16` $m=4$ patterns at positive frequency, completely bypassing every finite-window forbidden-pattern filter.
2. **Symmetric-Group & Terras-Bijection Barrier (`[H]`):** Although Theorems 3.1–3.3 uncover striking exact algebraic structure in $Q_k^{(q, d)} \in \operatorname{Syl}_2(S_{2^k})$ — including universal sign stabilization ($\operatorname{sgn} = -1$ for `3x+1` vs. $+1$ for `3x-1` for all $k \ge 3$) and the exact 2-adic self-coding dichotomy (`-2^r, 2^r/3` on `3x+1` vs. `{0}` on `3x-1` and `3x+5`) — the finite bijection $Q_k^{(q, d)}$ encodes only **local 2-adic parity congruence classes** modulo $2^k$. By our Universal Sign Theorem, `3x+1` and `3x+5` share the **identical** sign sequence `++--...--` for all $k \ge 1$, yet `3x+5` has multiple nontrivial positive cycles (`{19, 31, 49}`, `{23, 37, 29}`, `{187, ..., K=17}`). Thus local symmetric-group invariants of $Q_k$ (`sgn`, Sylow-$2$ membership, cycle splitting) cannot separate cycle-free from cycle-bearing maps without global archimedean height coupling ($2^S - 3^K \mid B_3(w)$).

---

## Reproducible Verification Suite (`[C]`)

All computations compile cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings, `0` errors) and pass end-to-end under `(ulimit -v 240000 && timeout 12s ...)` per component (`3.44s` total wall time, `exit 0`):

- `p1_ordinal_fast.c`: Exact dynamic-cutoff $|\mathcal{A}_m(q)|$ and $H_{\mathrm{PE}}(m)$ for $q = 3$ ($m = 2..9$) and $q = 5$ ($m = 2..8$), `2,000,000`-seed Haar + Eulerian verification across `3x+1`, `3x-1`, `3x+5`, `5x+1`, and exhaustive small-$x$ Ghost search ($x \le 10^6$).
- `p1_dyadic_m10.c`: Exact integer power-of-$2$ numerator verification across all `20,627` patterns of $\bigcup_{m=2}^{10} \mathcal{A}_m(3)$ (`0` non-powers-of-$2$).
- `p1_ordinal_exact.py`: Exact `Fraction` Haar tables ($m = 2..7$), exact verification of $H_{\mathrm{PE}}^{(3)}(m) = 2(m-1) - 2\mathbb{E}_3[|S(\pi_m)|]$, Spitzer $\mathbb{P}(M_+ = 0)$ and Lindley $p_{\mathrm{sep}}$, and exhaustive $m = 6$ asymptotic-exactness check on `3x+1` ($x \le 10{,}000$, `0` mismatches).
- `p2_pattern_avoid_and_eulerian.py`: Complete zero-float Karp classification of all `6/15/20` $m=3$ and `16/120` $m=4$ pattern-avoidance classes with certified integer Karp potentials, plus exact rational Eulerian moments (`des`, `maj`, `inv`) verified identically against closed-form formulas.
- `p3_terras_symgroup.c`: Exact symmetric-group cycle decomposition of $Q_k^{(q, d)} \in S_{2^k}$ ($k = 1..16$, `4` maps, `0` non-power-of-$2$ cycles), `8`-map $\times 12$-level Universal Sign Theorem audit (`96/96` exact), and exact `3x+1` 2-adic fixed-point verification ($\{-2^r, 2^r/3\}$ at $k = 16$).
- `p4_404_cycles_audit.c`: Exact reconstruction and complete ordinal, Ghost-Pattern, Gate-0 `Av(\tau)`, and Eulerian audit of all `404` real primitive `3x ± d` cycles (`5,943` nodes, $\max x = 2{,}277{,}097$) plus `3` `5x+1` cycles.
