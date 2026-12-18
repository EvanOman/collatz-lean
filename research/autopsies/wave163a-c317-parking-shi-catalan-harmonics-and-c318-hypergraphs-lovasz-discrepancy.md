# Wave 163A — Continent 317 (Parking Functions, Shi & Catalan Hyperplane Arrangements $\mathcal{S}_n, \mathcal{C}_n$, Pak–Stanley Labellings & $(q,t)$-Catalan Diagonal Harmonics) & Continent 318 (Uniform Hypergraphs, Property B, Exact Lovász $\vartheta$ / Kneser Sandwich & Combinatorial Discrepancy)

> **Continents `C317–C318`** · **Elimination Filter Tests `344–345`** · **Candidate Dossier `#125`** · **0 LOC Lean** (fast-kill exact C11 verification per `docs/METHODOLOGY.md`)
> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters**, paired with exact zero-float Shi/Catalan forbidden regions & $(q,t)$-Catalan drift phase inversion, universal $\mathrm{PPF}_K$ forcing on nontrivial `3x+1` cycles, `72.73%` zero-float Karp hitting-set kills, full 4-way strict Lovász-sandwich separation & new $\mathcal{G}_{17}(3,1)\cong\mathcal{G}_{17}(7,1)$ isomorphism, and the exact $(0,k,2)$-net theorem beating van der Corput (`[P]/[C]/[R]/[H]`).

---

## Executive Synthesis

- **Continent 317 (`Test 344` — Parking Functions, Shi & Catalan Arrangements $\mathcal{S}_n, \mathcal{C}_n$ & $(q,t)$-Catalan Diagonal Harmonics):**
  - Proves every distinct odd orbit/cycle lies strictly in the generic interior of $\mathcal{S}_n$ & $\mathcal{C}_n$ (zero floats: $u_i - u_j > 1 \iff x_i > 2 x_j$), certifies the exact reversal sum law $\mathrm{area}(\lambda_{\mathcal{S}}(\mathbf{u})) + \mathrm{area}(\lambda_{\mathcal{S}}(\mathbf{u}^{\mathrm{rev}})) = \mathrm{area}_{\mathcal{C}}(\mathbf{u})$ (`0` errors), and quantifies exact exponential Shi reachability decay for $m=3$ (`11/16, 39/125, 143/1296, 523/16807`, uniquely forbidding Catalan Dyck `(0,1,1,2,1)` at $n=5$).
  - Refutes an interior constant $c_{\mathrm{PF}} < 1$ ($1-\mathbb{P}(\mathrm{PF}_n) = (n+1)2^{-n} + \Theta(n^2 4^{-n}) \to 0$) and proves the **Universal Sum-Threshold Theorem** ($\sum a_t \le 2K-2 \implies \mathbf{a}_C \in \mathrm{PPF}_K \subset \mathrm{PF}_K$ automatically on every nontrivial `3x+1` cycle $K \ge 5$ and every positive `3x-d` cycle $K \ge 3$, while all `3/3` `5x+1` cycles fail $\mathrm{PF}_K$).
  - Discovers a **$(q,t)$-Catalan `Corr(area, dinv)` sign-flip phase transition** (`-0.656` on `3x+1` vs `+0.117` on `5x+1` and `+0.444` on `7x+1`), proves exact Terras sign-flip complementarity $\mathrm{area}(+d)+\mathrm{area}(-d) = n(n-2)/4$ (`0` errors, $k=3..8$) while refuting `dinv`/`pmaj` sign-flip, and maps all `404+3` real cycles (`5,951` rotations).
- **Continent 318 (`Test 345` — Uniform Hypergraphs, Property B, Lovász $\vartheta$ / Kneser Sandwich & Combinatorial Discrepancy):**
  - Certifies super-LLL Property B persistence across `100%` of $\mathcal{H}_3^{\mathrm{Ter}}, \mathcal{H}_3^{\mathrm{pure}}, \mathcal{H}_4^{\mathrm{Ter}}, \mathcal{H}_3^{\mathrm{Syr},2}$ ($p \le 23$; breaking only in 9-branch $\mathcal{H}_3^{\mathrm{Syr},3}$ with zero Fano $m(3)=7$ core), and proves **zero-float Karp hitting-set kills** up to **`72.73%`** mod `11` ($H^*_{11}=\{3,6,10\}$, $\mu^*=7/4, x_{\min}/d > 2.7504$, `0` violations across `404` real cycles), `69.23%` mod `13`, and `70.59%` mod `17`.
  - Proves `100%` perfect Lovász-sandwich collapse + sign-flip complementation on Terras inversion graphs $G_{\mathrm{inv}}(Q_k^{(q,d)})$, vs universal coloring collapse (`19/21`) paired with **full 4-way strict independence separation** $\alpha < \vartheta < \chi_f(\overline{G}) < \chi(\overline{G})$ on Schreier $\mathcal{G}_p$ (incl. new cross-map isomorphism $\mathcal{G}_{17}(3,1) \cong \mathcal{G}_{17}(7,1)$ via $3\cdot 7 \equiv 4 \pmod{17}$).
  - Proves $\operatorname{disc}(A_{\mathrm{bit}}(Q_k)) \equiv 0$ via explicit Thue–Morse coloring, proves the **Exact $(0,k,2)$-Net Theorem** for $\{(x/2^k, \operatorname{rev}_k(Q_k^{(q,d)}(x))/2^k)\}$ (`N D_N^* = 2.691` for `3x+1`, `2.418` for `5x+1` — strictly beating van der Corput `2.777` and `7.4x` better than raw $Q_8$), and refutes non-2-colorability of $\mathcal{H}_3(C_3)$ with exact Lucas formula $L_K + 2\cos(2\pi K/3)$.

---

# Wave 163A-A — Continent 317 (Elimination Filter Test 344): Parking Functions, Shi & Catalan Hyperplane Arrangements, Pak–Stanley Region Labellings, & $(q,t)$-Catalan Diagonal Harmonics on Collatz Dynamics

**Epistemic Legend:** `[P]` mathematically proved theorem · `[C]` exact zero-float computational certification (`0` errors) · `[R]` explicit refutation of a plausible hypothesis · `[H]` honest barrier / scope limit.  
**Gate-0 Elimination Verdict:** **`0 / 344` new cycle/divergence elimination filters survive.** All Shi/Catalan hyperplane constraints and direct $v_2$-valuation parking laws either hold universally on nontrivial $3x+1$ cycles (`[P]`) or match the i.i.d. $\mathrm{Geom}(1/2)$ log-drift random walk and matched $(K, S)$ integer compositions (`[C]`, `[H]`).  
**Lean Formalization:** `0 LOC` (pure exact-arithmetic C11 under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` + `ulimit -v 240000` + `timeout 12s`).

---

## 1. Executive Summary & Core Theorem Ledger

For any tuple of $n$ distinct odd positive integers $\mathbf{x} = (x_1, \dots, x_n)$, define the log-height vector $\mathbf{u} = (\log_2 x_1, \dots, \log_2 x_n) \in \mathbb{R}^n$. Because every $x_i$ is odd and distinct, $x_i / x_j \notin \{1/2, 1, 2\}$, so $u_i - u_j \notin \{-1, 0, 1\}$ for all $i \neq j$. Thus **every distinct odd Syracuse orbit window and every real Collatz cycle lies strictly in the generic interior of both the Shi arrangement $\mathcal{S}_n = \{u_i - u_j \in \{0, 1\} : i < j\}$ ($(n+1)^{n-1}$ regions) and the Catalan arrangement $\mathcal{C}_n = \{u_i - u_j \in \{-1, 0, 1\} : i < j\}$ ($n! C_n$ regions)**, with exact zero-float predicates $u_i < u_j \iff x_i < x_j$ and $u_i - u_j > 1 \iff x_i > 2 x_j$ (`[P]`).

| # | Tag | Finding / Law | Quantitative Certification |
|---|---|---|---|
| 1 | `[P][C]` | **Exact Shi-Area & Reversal Sum Law:** $\mathrm{area}(\lambda_{\mathcal{S}}(\mathbf{u})) = |\{(i,j): i < j,\ x_j < x_i < 2 x_j\}|$ and $\mathrm{area}(\lambda_{\mathcal{S}}(\mathbf{u})) + \mathrm{area}(\lambda_{\mathcal{S}}(\mathbf{u}^{\mathrm{rev}})) = \mathrm{area}_{\mathcal{C}}(\mathbf{u})$ | `0` errors across all $n! C_n$ Catalan regions for $n=2,3,4$ (`4`, `30`, `336`); `0` Pak–Stanley collisions (`3`, `16`, `125`); bounded $\mathcal{S}_n \iff \mathrm{PPF}_n$ (`1`, `4`, `27`, `0` mismatches) |
| 2 | `[P][C]` | **Exact $3x$-Octave Forbidden Regions & Catalan Dyck Obstruction:** $3x+1$ ($x_t \ge 3$) has `0%` upward jumps $>1$ octave and `75.00%` band retention (vs `37.50%` on $5x+1, 7x+1$). Asymptotically ($x \to \infty$), $m=3$ forbids `5/16` Shi regions at $n=3$ — including `3/4` prime PFs `(1,1,2),(1,2,1),(2,1,1)` via $3^2/2^3 = 9/8 > 1$ — while $5x+1$ forbids the fundamental chamber `(1,1,1)` via $64/25 > 2$. At $n=5$, $m=3$ uniquely forbids Dyck area sequence `(0,1,1,2,1)` (`41/42`); at $n=6$, `7/132` (`125/132`), whereas $5x+1, 7x+1$ hit `100%` | Exact zero-float alphabet enumeration matches 200k unconditioned 512-bit windows (`0` resets): `11/16, 39/125, 143/1296, 523/16807` Shi regions for $3x+1$ (`68.8% → 3.1%`); `0` hits on `(0,1,1,2,1)` across 100k seeds, 200k 512-bit windows, and all `31` real $K=5$ cycles |
| 3 | `[P][R]` | **Refutation of Interior $c_{\mathrm{PF}} \in (0,1)$ Constant:** For i.i.d. $\mathrm{Geom}(1/2)$, $\mathbb{P}(\mathbf{a} \in \mathrm{PF}_n) \to 1$ exponentially: $1 - \mathbb{P}(\mathrm{PF}_n) = (n+1) 2^{-n} + \Theta(n^2 4^{-n})$ and $1 - \mathbb{P}(\mathrm{PPF}_n) = (3n+1) 2^{-n} + \Theta(n^2 4^{-n})$ | Exact DP ($n=1..16$): ratio to $(n+1)2^{-n}$ hits `1.0000` by $n=12$; 512-bit $3x+1$ hits `99.97%` PF / `99.95%` PPF at $n=16$; small-seed dip (`99.65%`/`98.88%`) unmasked as trivial $1 \to 1$ ($a=2$) trap |
| 4 | `[P][C]` | **Universal Sum Threshold for $v_2$-Parking:** Any $\mathbf{a} \in \mathbb{Z}_{\ge 1}^K$ with $\sum a_t \le 2K - 1$ lies in $\mathrm{PF}_K$, and with $\sum a_t \le 2K - 2$ ($K \ge 2$) lies in $\mathrm{PPF}_K$. Hence **every nontrivial positive $3x+1$ cycle ($K \ge 5$) and every positive $3x-d$ cycle ($K \ge 3$) automatically has $\mathbf{a}_C \in \mathrm{PPF}_K \subset \mathrm{PF}_K$** | Exhaustively certified `0` errors ($n=2..5$) and on all `404` real $3x \pm d$ cycles (`257/257` with $S \le 2K-1$ in $\mathrm{PF}_K$; `228/228` with $S \le 2K-2$ in $\mathrm{PPF}_K$). All `3/3` $5x+1$ cycles fail $\mathrm{PF}_K$ (`(1,4),(1,1,5),(1,3,3)`) |
| 5 | `[P][C]` | **Terras $Q_k^{(q,d)}$ Exact Sign-Flip & Tree Laws:** (a) $Q_k^{(q,-d)} = \mathrm{rev}(Q_k^{(q,+d)})$ on odd residues $\implies$ $\mathrm{area}(\lambda_{\mathcal{S}}(Q_k^{(q,+d)})) + \mathrm{area}(\lambda_{\mathcal{S}}(Q_k^{(q,-d)})) = n(n-2)/4$ ($n=2^{k-1}$), while `dinv`/`pmaj` break sign-flip (`[R]`) and $\lambda_{\mathcal{S}}(Q_k^{(q,d)}) \notin \mathrm{PPF}_n$ always (octave gap $1 < 3$); (b) Terras $v_2$-vector is always in $\mathrm{PPF}_n$ ($k \ge 3$) with exact $\mathrm{disp} = \binom{n-1}{2}$, Abel tree height `2`, leaves $n-k+1$, and constant `lucky == 3` for $(3,+1)$ vs `2` for $(3,-1)$ for all $k \ge 3$ | `0` exceptions across `30/30` Terras Shi pairs ($k=3..8$, $n=4..128$, sum `4032`) and `48/48` Terras $v_2$-projections |
| 6 | `[C][R]` | **$(q,t)$-Catalan Symmetry Shattering & Drift Phase Inversion:** Uniform $\mathrm{PF}_n$ satisfies exact $\mathrm{area} \leftrightarrow \mathrm{dinv} \leftrightarrow \mathrm{pmaj}$ symmetry (`0` errors on $n=2..5$). Collatz Shi dynamics shatters it (`n=12`: $3x+1$ has `a/d = 0.567`, $7x+1$ has `0.339`), while `Corr(area, dinv)` undergoes a **sign-flip phase transition** from `-0.656` ($3x+1$, contractive) to `+0.117` ($5x+1$) and `+0.444` ($7x+1$, expansive). Direct $v_2$-PFs shatter in the opposite direction (`a/d = 32.98x` at $n=12$) | Every unconditioned 512-bit Collatz statistic matches `RW-3x` / `RW-5x` i.i.d. $\mathrm{Geom}(1/2)$ baselines within sampling error (`[H]`) |
| 7 | `[P][C]` | **`404 + 3` Real-Cycle Atlas (`5,951` rotations):** `0/407` $x_{\min}$-rooted cycles are Shi-bounded (`[P]`: $\lambda_1 = K$); `245/404` (`60.64%`) are Catalan octave-connected; `106/404` (`26.24%`) have $\ge 1$ Shi-bounded rotation (`597/5943 = 10.05%`, `0` on octave-split cycles `[P]`). Direct $v_2$-PF rate `361/404` (`89.36%`) matches random $(K,S)$ compositions `361.98/404` (`89.60%`) | `0` hyperplane hits, `0` invalid PFs across all `5,951` rotations; `15/404` cycles have `area_C = 0`; `E_rot[area]/area_C = 0.4339 < 0.50` reflects `2:1` excess of $a_t=1$ over $a_t=2$ |

---

## 2. Stage 1 — Exact Pak–Stanley Bijection, Catalan Semiorders, & Octave-Separation Rigidity

### 2.1 Zero-Float Pak–Stanley & Exact Shi-Area Theorem (`[P]`, `[C]`)
For a generic vector $\mathbf{u} \in \mathbb{R}^n \setminus \mathcal{S}_n$, the Pak–Stanley label $\lambda_{\mathcal{S}}(\mathbf{u}) = (\lambda_1, \dots, \lambda_n)$ starts at $(1,\dots,1)$ and for each pair $1 \le i < j \le n$ adds $+1$ to $\lambda_i$ if $u_i < u_j$ ($x_i < x_j$) and $+1$ to $\lambda_j$ if $u_i - u_j > 1$ ($x_i > 2 x_j$). Since each of the $\binom{n}{2}$ pairs $(i < j)$ adds $+1$ to $\sum \lambda_k$ unless $0 < u_i - u_j < 1$, we obtain:

**Theorem 1.1 (Exact Shi-Area & Reversal Sum Law `[P]`):** For every $\mathbf{u} \in \mathbb{R}^n \setminus \mathcal{S}_n$,
$$\mathrm{area}\!\left(\lambda_{\mathcal{S}}(\mathbf{u})\right) = \binom{n+1}{2} - \sum_{i=1}^n \lambda_i = \big|\{(i, j) : 1 \le i < j \le n,\ x_j < x_i < 2 x_j\}\big|,$$
and under index reversal $\mathbf{u}^{\mathrm{rev}} = (u_n, \dots, u_1)$, $\mathrm{area}(\lambda_{\mathcal{S}}(\mathbf{u})) + \mathrm{area}(\lambda_{\mathcal{S}}(\mathbf{u}^{\mathrm{rev}})) = \mathrm{area}_{\mathcal{C}}(\mathbf{u}) = |\{\{i,j\} : 1 < \max(x_i,x_j)/\min(x_i,x_j) < 2\}|$, the exact area of the Catalan semiorder Dyck path. $\blacksquare$

Exhaustive integer-realization certification in `p1_shi_pak_stanley_orbits.c` across all $n! C_n$ Catalan regions for $n=2,3,4$ (`4`, `30`, `336`) verifies exact Pak–Stanley bijectivity (`3`, `16`, `125` Shi regions; `0` collisions; `0` invalid PFs), exact equivalence between relatively bounded Shi regions and Prime Parking Functions $\mathrm{PPF}_n$ (`1`, `4`, `27`; `0` mismatches), and `0` errors in both identities of Theorem 1.1.

### 2.2 Octave-Step Rigidity & Exact Asymptotic Forbidden Regions (`[P]`, `[C]`)
On $3x+1$ ($x_t \ge 3$), $a_t = 1$ gives $x_{t+1} = (3x_t+1)/2 \in (1.5 x_t, 2 x_t)$ (in-octave up), $a_t = 2$ gives $x_{t+1} = (3x_t+1)/4 \in (0.75 x_t, x_t)$ (in-octave down), and $a_t \ge 3$ gives $x_{t+1} < x_t / 2$ (octave drop). Hence **no $3x+1$ step ($x_t \ge 3$) ever crosses a Shi/Catalan hyperplane upward** (`0.00%` upward jumps $>1$ octave; `75.00%` band retention). By contrast, $5x+1$ ($a_t=1$: $\approx 2.5 x_t > 2 x_t$) and $7x+1$ ($a_t=1$: $\approx 3.5 x_t > 2 x_t$) cross upward on `50.00%` of steps and retain only `37.50%` inside the octave band ($a_t \in \{2, 3\}$).

For $n=3$ in the $x \to \infty$ step alphabet $\Delta_t = \log_2 m - a_t$:
- **`m = 3` forbids `5 / 16` Shi regions (`[P]`):** `(1,1,2)`, `(1,2,1)`, `(2,1,1)` (3 of the 4 prime PFs $\mathrm{PPF}_3$: `(1,1,2)` needs two in-octave drops summing $> 1$, impossible since $2 \log_2(4/3) = 0.830 < 1$; `(1,2,1)` and `(2,1,1)` need an in-octave drop plus an up-step yielding net drop, impossible since $3^2 / 2^3 = 9/8 > 1$) plus `(2,3,1)` and `(3,1,2)` (both require a single-step upward jump $> 1$ octave).
- **`m = 5` forbids `3 / 16` Shi regions (`[P]`):** the fundamental chamber `(1,1,1)` (smallest drop $\log_2(8/5) = 0.678$, so two drops give $1.356 > 1$, breaking $u_1 - u_3 < 1$) plus `(2,3,1)` and `(3,1,2)` (killed by $5^2 / 2^5 = 25/32 < 1$).
- **`m = 7` forbids `3 / 16` Shi regions (`[P]`):** `(1,1,2)`, `(1,2,1)`, `(2,1,1)` (same mechanism as $m=3$ since $\log_2(8/7) = 0.193$ and $7^2 / 2^5 = 49/32 > 1$, which unlocks `(2,3,1)` and `(3,1,2)`).

| $n=3$ Shi Pak–Stanley PF(s) | Prime (`PPF_3`)? | Defining Chamber Inequality | `m=3` | `m=5` | `m=7` | Exact Diophantine Mechanism `[P]` |
|---|:---:|---|:---:|:---:|:---:|---|
| `(1,1,1)` | `YES` | $u_1 > u_2 > u_3 > u_1 - 1$ | `YES` | **`NO`** | `YES` | Two in-octave drops summing $<1$: $16/9 < 2$ (`m=3`), $64/25 > 2$ (`m=5`), $64/49 < 2$ (`m=7`) |
| `(1,1,2)` | `YES` | $u_1 > u_2 > u_3$, $u_1-u_2 < 1$, $u_2-u_3 < 1$, $u_1-u_3 > 1$ | **`NO`** | `YES` | **`NO`** | Two in-octave drops summing $>1$: inverse of `(1,1,1)` criterion |
| `(1,2,1)`, `(2,1,1)` | `YES` | $u_1 > u_3 > u_2 > u_1 - 1$ / $u_2 > u_1 > u_3 > u_2 - 1$ | **`NO`** | `YES` | **`NO`** | In-octave down + up giving net drop: $9/8 > 1$ (`m=3`) & $49/32 > 1$ (`m=7`) vs $25/32 < 1$ (`m=5`) |
| `(2,3,1)`, `(3,1,2)` | `NO` | $u_3 > u_1 > u_2 + 1$ / $u_2 - 1 > u_3 > u_1$ | **`NO`** | **`NO`** | `YES` | Single-step up-jump $>1$ paired with down-jump $>1$ and net rise: $7^2/2^5 = 49/32 > 1$ |
| Remaining `10` non-prime PFs | `NO` | `(1,1,3),(1,2,2),(1,2,3),(1,3,1),(1,3,2),(2,1,2),(2,1,3),(2,2,1),(3,1,1),(3,2,1)` | `YES` | `YES` | `YES` | Universally realizable across all odd $m \in \{3, 5, 7\}$ |

- **Catalan Dyck-Path Obstruction (`[P]`+`[C]`):** At $n=5$, exact zero-float enumeration over all $10^4$ asymptotic $m=3$ step tuples proves **`(0,1,1,2,1)` is the UNIQUE forbidden Dyck area sequence (`41/42`)**, and `7/132` are forbidden at $n=6$: `(0,0,1,1,2,1)`, `(0,1,1,2,1,0)`, `(0,1,1,2,1,2)`, `(0,1,1,2,3,1)`, `(0,1,2,1,2,1)`, `(0,1,2,1,2,3)`, `(0,1,2,3,1,2)`. Both $m=5$ and $m=7$ realize `100%` (`42/42` and `132/132`). Notice also the exponential collapse of Shi reachability on $m=3$: `11 → 39 → 143 → 523` (branching ratio $\approx 3.66^n \ll (n+1)^{n-1}$).

| Map / Regime | $n=3$ Shi / Dyck | $n=4$ Shi / Dyck | $n=5$ Shi / Dyck | $n=6$ Shi / Dyck | BandRet | Up$>1$ | Small-$x$ extra ($n=3..6$) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`m=3` Exact Asymp `[P]`** | `11/16` (`68.8%`) · `5/5` | `39/125` (`31.2%`) · `14/14` | `143/1296` (`11.0%`) · `41/42` | `523/16807` (`3.1%`) · `125/132` | `75.00%` | `0.00%` | — |
| `3x+1` (512-bit / 100k) | `11/16` · `5/5` (`11/16`) | `39/125` · `14/14` (`39/125`) | `143/1296` · `41/42` (`143/1296`) | `523/16807` · `125/132` (`526`) | `75.00%` | `0.00%` | `0, 0, 0, 3` |
| `3x-1` (512-bit / 100k) | `11/16` · `5/5` (`11/16`) | `39/125` · `14/14` (`39/125`) | `143/1296` · `41/42` (`143/1296`) | `523/16807` · `125/132` (`523`) | `75.12%` | `0.00%` | `0, 0, 0, 0` |
| `3x+5` (512-bit / 100k) | `11/16` · `5/5` (`11/16`) | `39/125` · `14/14` (`43/125`) | `143/1296` · `41/42` (`148/1296`) | `523/16807` · `125/132` (`551`) | `75.11%` | `0.00%` | `0, 4, 5, 28` |
| **`m=5` Exact Asymp `[P]`** | `13/16` (`81.2%`) · `5/5` | `60/125` (`48.0%`) · `14/14` | `288/1296` (`22.2%`) · `42/42` | `1455/16807` (`8.7%`) · `132/132` | `37.50%` | `50.00%` | — |
| `5x+1` (512-bit / 100k) | `13/16` · `5/5` (`13/16`) | `60/125` · `14/14` (`60/125`) | `288/1296` · `42/42` (`288/1296`) | `1453/16807` · `132/132` (`1455`) | `37.73%` | `49.79%` | `0, 0, 0, 0` |
| **`m=7` Exact Asymp `[P]`** | `13/16` (`81.2%`) · `5/5` | `69/125` (`55.2%`) · `14/14` | `403/1296` (`31.1%`) · `42/42` | `2483/16807` (`14.8%`) · `132/132` | `37.50%` | `50.00%` | — |
| `7x+1` (512-bit / 100k) | `13/16` · `5/5` (`13/16`) | `69/125` · `14/14` (`69/125`) | `403/1296` · `42/42` (`403/1296`) | `2437/16807` · `132/132` (`2395`) | `37.67%` | `49.73%` | `0, 0, 0, 0` |

*Audit notes:* All `512`-bit trajectories (`1,000` orbits $\times$ `200` steps, initialized at 255-bit center inside 512-bit containers) ran with **`0` resets, `0` hyperplane hits, and `0` invalid PFs**, and `100%` of 512-bit windows landed inside the proved asymptotic sets (`assert`-verified). The `3` extra $n=6$ Shi regions on small-seed `3x+1` (and `4, 5, 28` on `3x+5`) arise solely from $+d/x$ pushing near-boundary ratios (e.g., $3^5/2^8 = 243/256$) across $1$ or $2$.

---

## 3. Stage 2 — Direct $v_2$-Valuation Parking Functions, Pollak Displacement, & Abel Trees

### 3.1 Exact Asymptotics (`[P]`, `[R]`) & Universal Sum-Threshold Theorem (`[P]`)
**Refutation & Theorem 2.1 (`[R]`+`[P]`):** Contrary to the plausible heuristic that bottom-prefix failures yield an interior limiting probability $c_{\mathrm{PF}} \in (0, 1)$, for i.i.d. $\mathbf{a} \sim \mathrm{Geom}(1/2)^n$ the probability converges **exponentially to `1`**:
$$1 - \mathbb{P}(\mathbf{a} \in \mathrm{PF}_n) = (n + 1)\,2^{-n} + \Theta(n^2 4^{-n}), \qquad 1 - \mathbb{P}(\mathbf{a} \in \mathrm{PPF}_n) = (3n + 1)\,2^{-n} + \Theta(n^2 4^{-n}).$$
*Proof sketch:* For $\mathrm{PF}_n$, top failure ($a_{\max} > n$) contributes $1 - (1-2^{-n})^n = n 2^{-n} + O(n^2 4^{-n})$ and bottom failure ($S_1 = 0$, all $a_i \ge 2$) contributes $2^{-n}$; every intermediate failure $2 \le m \le n-1$ has probability $O(n^2 4^{-n})$. For $\mathrm{PPF}_n$, $a_{\max} \ge n$ contributes $2n \cdot 2^{-n}$ and $S_1 \le 1$ contributes $(n+1) 2^{-n}$. $\blacksquare$

**Theorem 2.2 (Universal Sum-Threshold Law `[P]`):** Let $\mathbf{a} \in \mathbb{Z}_{\ge 1}^K$.
1. If $\sum_{t=1}^K a_t \le 2K - 1$, then $\mathbf{a} \in \mathrm{PF}_K$. *(Proof: if $S_m \le m - 1$ for some $m \in [1, K]$, then $\ge K - m + 1$ entries are $\ge m + 1$ and $m - 1$ are $\ge 1$, so $\sum a_t \ge (m-1) + (K-m+1)(m+1) = 2K + (m-1)(K-m) \ge 2K$. Sharp via $(2,\dots,2)$ and $(1,\dots,1,K+1)$.)*
2. If $K \ge 2$ and $\sum_{t=1}^K a_t \le 2K - 2$, then $\mathbf{a} \in \mathrm{PPF}_K$. *(Proof: if $S_m \le m$ for some $m \in [1, K-1]$, then $\sum a_t \ge m + (K-m)(m+1) = (2K-1) + (m-1)(K-1-m) \ge 2K - 1$. Sharp via $(1,2,\dots,2)$ and $(1,\dots,1,K)$.)*
3. **Collatz Cycle Corollary (`[P]`):** Every nontrivial positive $3x+1$ cycle ($x_{\min} \ge 3$) satisfies $S < K \log_2(10/3) \approx 1.7370 K$, giving $S \le 2K - 1$ for all $K \ge 2$ (hence $\mathbf{a}_C \in \mathrm{PF}_K$ always) and $S \le 2K - 2$ for all $K \ge 5$ (hence $\mathbf{a}_C \in \mathrm{PPF}_K$ automatically). Every positive $3x-d$ cycle ($d > 0$) has $S < K \log_2 3$, giving $\mathbf{a}_C \in \mathrm{PF}_K$ for all $K \ge 1$ and $\mathbf{a}_C \in \mathrm{PPF}_K$ for all $K \ge 3$.
4. **Karp Confinement Kills (`[P]`+`[R]`):** All-distinct valuations (`lucky(a) = K`) force $S \ge K(K+1)/2$, impossible on any $3x+1$ cycle with $K \ge 3$ and any divergent orbit (`[P]`); all-$a_t \ge 2$ (`S_1 = 0`) is strictly contracting ($x_{t+1} < x_t$ for $x_t \ge 3$, `[P]`); whereas $\mathrm{PPF}_K$ confinement is **refuted as an elimination filter `[R]`** because it is automatic for all $K \ge 5$ nontrivial $3x+1$ cycles and holds with probability $1 - (3n+1)2^{-n}$ on random orbits.

### 3.2 Exact DP, Empirical 512-bit / 100k Census, & Abel Tree Bijection (`[C]`)
The BFS bijection $\Phi : \mathrm{PF}_n \xrightarrow{\sim} \mathcal{T}_{n+1}$ (attaching $\{i : p_i = k\}$ as children of the $(k-1)$-th BFS node from root $0$) is exhaustively certified with `0` roundtrip errors and `0` collisions on $n=2..5$ (`3`, `16`, `125`, `1,296` trees), alongside `0` violations of Theorem 2.2 (`p2_valuation_parking_pollak.c`).

| $n$ | Exact DP $\mathrm{PF}_n$ (`Ratio` to $(n+1)2^{-n}$) | Exact DP $\mathrm{PPF}_n$ (`Ratio` to $(3n+1)2^{-n}$) | `3x+1` 512b PF (100k) | `3x+1` 512b PPF (100k) | `Geom` 512b PF / PPF | `E[disp]` (`3x+1`/`Geom`) | `E[lucky]` (`3x+1`/`Geom`) | `E[rdeg]` / `E[ht]` / `E[leaf]` (`3x+1`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `4` | `71.0938%` (`0.9250`) | `43.7500%` (`0.6923`) | `71.13%` (`71.10%`) | `43.66%` (`43.75%`) | `71.29%` / `43.68%` | `3.37` / `3.37` | `2.090` / `2.090` | `2.271` / `2.210` / `2.658` |
| `6` | `88.9900%` (`1.0066`) | `72.7905%` (`0.9165`) | `89.06%` (`88.98%`) | `72.89%` (`72.79%`) | `89.08%` / `72.83%` | `9.72` / `9.72` | `2.366` / `2.364` | `3.104` / `2.362` / `4.039` |
| `8` | `96.4738%` (`1.0030`) | `90.4009%` (`0.9829`) | `96.31%` (`96.26%`) | `90.21%` (`90.32%`) | `96.63%` / `90.44%` | `20.28` / `20.25` | `2.467` / `2.473` | `4.033` / `2.315` / `5.602` |
| `12` | `99.6826%` (`1.0000`) | `99.0985%` (`0.9980`) | `99.73%` (`99.45%`) | `99.23%` (`98.35%`) | `99.68%` / `99.12%` | `54.07` / `54.03` | `2.504` / `2.508` | `6.013` / `2.170` / `9.029` |
| `16` | `99.9741%` (`1.0000`) | `99.9252%` (`0.9998`) | `99.97%` (`99.65%`) | `99.95%` (`98.88%`) | `99.98%` / `99.91%` | `103.98` / `103.96` | `2.512` / `2.513` | `7.989` / `2.083` / `12.617` |

*Key observations:* (i) All 5 maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) on 512-bit unconditioned walks are statistically indistinguishable from `Geom(1/2)` across every parking and Abel-tree invariant; (ii) `E[lucky]` saturates to a finite constant $\approx 2.51$, `E[disp]` tracks $\binom{n+1}{2} - 2n = 104.00$ at $n=16$, and `lucky = n` drops from `2.37%` ($n=4$) to `0.0000%` ($n \ge 8$); (iii) the slight `100k`-seed drop on $3x+1$ at $n=16$ (`99.65%`/`98.88%` vs `99.99%`/`99.99%` on $3x-1$) is purely the trivial $1 \to 1$ ($a_t = 2$) cycle trap.

### 3.3 Exact Terras $v_2$-Valuation Parking & Constant-Lucky Theorem (`[P]`, `[C]`)
**Theorem 2.3 (`[P]`):** For any odd $q, d$ and $k \ge 3$ ($n = 2^{k-1}$), the capped Terras valuation vector $a_i = \min(v_2(q(2i+1)+d), k)$ ($0 \le i < n$) is a permutation of $\{1^{n/2}, 2^{n/4}, \dots, (k-1)^1, k^1\}$ with sum $2n - 1$. Hence: (i) $\mathbf{a} \in \mathrm{PPF}_n$ universally with $(q,d)$-invariant Pollak displacement $\mathrm{disp}(\mathbf{a}) = \binom{n-1}{2}$; (ii) its BFS Abel tree has **exact height `2`** (since $k \le n/2 + 1$ for all $k \ge 3$, every car with $a_i \ge 2$ attaches directly to one of the $n/2$ depth-1 children of root $0$), root degree $n/2$, and **$n - k + 1$ leaves**; (iii) for $(3,+1)$, the first 4 cars are $(2, 1, 4, 1) \to$ spots $\{2, 1, 4, 3\}$ (`3` lucky), and for all $i \ge 4$ spots $1..i$ are already full while $v_2(6i+4) \le \lfloor \log_2(6i+4) \rfloor \le i$, forcing **`lucky == 3` for ALL $k \ge 3$**; similarly for $(3,-1)$, the first 4 cars are $(1, 3, 1, 2) \to \{1, 3, 2, 4\}$ (`2` lucky), forcing **`lucky == 2` for ALL $k \ge 3$**.

| $k$ | $n = 2^{k-1}$ | Exact $\mathrm{disp} = \binom{n-1}{2}$ | `root_deg` ($n/2$) | `tree_ht` | `leaves` ($n-k+1$) | `lucky`: `(3,+1)` / `(3,-1)` | `lucky`: `(3,+5)` / `(3,-5)` | `lucky`: `(5,+1)` / `(5,-1)` | `lucky`: `(7,+1)` / `(7,-1)` |
|---:|---:|---:|---:|---:|---:|:---:|:---:|:---:|:---:|
| `3` | `4` | `3` | `2` | `2` | `2` | `3 / 2` | `3 / 2` | `2 / 3` | `3 / 2` |
| `4` | `8` | `21` | `4` | `2` | `5` | `3 / 2` | `3 / 3` | `2 / 3` | `3 / 3` |
| `5` | `16` | `105` | `8` | `2` | `12` | `3 / 2` | `4 / 3` | `2 / 3` | `4 / 3` |
| `6` | `32` | `465` | `16` | `2` | `27` | `3 / 2` | `4 / 3` | `2 / 3` | `4 / 3` |
| `7` | `64` | `1953` | `32` | `2` | `58` | `3 / 2` | `4 / 3` | `2 / 3` | `4 / 3` |
| `8` | `128` | `8001` | `64` | `2` | `121` | `3 / 2` | `4 / 3` | `2 / 3` | `4 / 3` |

Certified with `0` exceptions across all `48/48` $(q, d, k=3..8)$ cases (`p2_valuation_parking_pollak.c`). Notice that `(3,+5)`/`(7,+1)` also stabilize at `lucky == 4` and `(3,-5)`/`(5,-1)`/`(7,-1)` at `lucky == 3` for all $k \ge 5$ by the same logarithmic saturation barrier.

---

## 4. Stage 3 — Haglund–Loehr $(q,t)$-Catalan Statistics, Symmetry Breaking, & Terras Duality

### 4.1 Exhaustive Diagonal-Harmonics Verification (`[C]`)
On `p3_diagonal_harmonics_area_dinv.c`, exhaustive enumeration over all `3` ($n=2$), `16` ($n=3$), `125` ($n=4$), and `1,296` ($n=5$) parking functions verifies **with `0` errors** both the exact $(q,t)$-Catalan symmetry $\sum_{\mathrm{PF}_n} q^{\mathrm{area}} t^{\mathrm{dinv}} = \sum_{\mathrm{PF}_n} q^{\mathrm{dinv}} t^{\mathrm{area}}$ and the exact Loehr–Remmel joint equidistribution $\sum_{\mathrm{PF}_n} q^{\mathrm{area}} t^{\mathrm{pmaj}} = \sum_{\mathrm{PF}_n} q^{\mathrm{area}} t^{\mathrm{dinv}}$. Exact uniform means (`E[area] = E[dinv] = E[pmaj]`) and `Corr(area, dinv)`: $n=2$: `0.3333` (`-0.5000`); $n=3$: `0.9375` (`-0.5459`); $n=4$: `1.7760` (`-0.5774`); $n=5$: `2.8241` (`-0.6004`).

### 4.2 Massive $(q,t)$-Symmetry Breaking & Contractive/Expansive Correlation Sign Flip (`[C]`, `[R]`, `[H]`)
Evaluating `100,000` unconditioned 512-bit windows (`500` orbits $\times$ `200` steps) alongside exact zero-float matched i.i.d. $\mathrm{Geom}(1/2)$ random walks (`RW-3x`, `RW-5x`) and exact Pollak uniform $\mathrm{PF}_n$ (`Unif-PF`):

| $n$ | Model | `E[area]` | `E[dinv]` | `E[pmaj]` | `E[area - dinv]` | `area / dinv` | `Corr(area, dinv)` | `E[area_C]` | `Shi-PPF%` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `5` | `3x+1` (`RW-3x`) | `2.101` (`2.095`) | `2.972` (`2.993`) | `2.254` (`2.263`) | `-0.870` | `0.7071` | **`-0.3594`** (`-0.3642`) | `5.383` | `11.82%` |
| `5` | `5x+1` (`RW-5x`) | `1.192` (`1.193`) | `1.899` (`1.897`) | `1.213` (`1.215`) | `-0.707` | `0.6276` | **`+0.1451`** (`+0.1486`) | `3.180` | `2.86%` |
| `5` | `7x+1` / `Unif-PF` | `0.886` / `2.822` | `1.504` / `2.825` | `1.114` / `2.825` | `-0.618` / `-0.003` | `0.5893` / `0.9991` | **`+0.2804`** / `-0.5973` | `2.481` / — | `0.03%` / `19.78%` |
| `6` | `3x+1` (`RW-3x`) | `3.001` (`3.021`) | `4.567` (`4.545`) | `3.427` (`3.397`) | `-1.566` | `0.6571` | **`-0.4374`** (`-0.4391`) | `7.473` | `11.76%` |
| `6` | `5x+1` (`RW-5x`) | `1.729` (`1.726`) | `3.026` (`2.992`) | `1.896` (`1.861`) | `-1.297` | `0.5714` | **`+0.1603`** (`+0.1721`) | `4.509` | `1.74%` |
| `6` | `7x+1` / `Unif-PF` | `1.213` / `4.053` | `2.292` / `4.075` | `1.695` / `4.073` | `-1.078` / `-0.022` | `0.5295` / `0.9946` | **`+0.3103`** / `-0.6157` | `3.355` / — | `0.00%` / `18.41%` |
| `8` | `3x+1` (`3x-1` / `RW-3x`) | `5.210` (`5.199` / `5.202`) | `8.290` (`8.251` / `8.277`) | `6.384` (`6.313` / `6.380`) | `-3.080` | `0.6285` | **`-0.5448`** (`-0.5448`) | `12.425` | `9.29%` |
| `8` | `5x+1` (`RW-5x`) | `3.006` (`2.996`) | `5.883` (`5.915`) | `3.543` (`3.565`) | `-2.877` | `0.5110` | **`+0.1812`** (`+0.1749`) | `7.699` | `1.03%` |
| `8` | `7x+1` / `Unif-PF` | `1.959` / `7.061` | `4.420` / `7.063` | `3.124` / `7.077` | `-2.461` / `-0.003` | `0.4432` / `0.9996` | **`+0.3850`** / `-0.6429` | `5.359` / — | `0.03%` / `17.12%` |
| `10` | `3x+1` (`RW-3x`) | `7.825` (`7.780`) | `13.015` (`13.026`) | `10.251` (`10.242`) | `-5.191` | `0.6012` | **`-0.6050`** (`-0.6064`) | `18.156` | `7.30%` |
| `10` | `5x+1` (`RW-5x`) | `4.552` (`4.513`) | `9.642` (`9.696`) | `5.786` (`5.795`) | `-5.089` | `0.4721` | **`+0.1520`** (`+0.1590`) | `11.434` | `0.72%` |
| `10` | `7x+1` / `Unif-PF` | `2.781` / `10.707` | `7.181` / `10.692` | `5.053` / `10.664` | `-4.400` / `+0.015` | `0.3873` / `1.0014` | **`+0.4133`** / `-0.6574` | `7.522` / — | `0.02%` / `16.62%` |
| `12` | `3x+1` (`3x-1` / `3x+5`) | `10.628` (`10.648` / `10.701`) | `18.739` (`18.677` / `18.641`) | `15.100` (`15.025` / `15.149`) | `-8.111` | `0.5672` | **`-0.6564`** (`-0.6532`) | `24.184` | `6.09%` |
| `12` | `RW-3x` | `10.734` | `18.581` | `15.046` | `-7.847` | `0.5777` | **`-0.6548`** | `24.410` | `6.33%` |
| `12` | `5x+1` (`RW-5x`) | `6.289` (`6.233`) | `14.457` (`14.384`) | `8.728` (`8.602`) | `-8.167` | `0.4351` | **`+0.1174`** (`+0.1262`) | `15.588` | `0.54%` |
| `12` | `7x+1` | `3.660` | `10.809` | `7.365` | `-7.149` | `0.3386` | **`+0.4438`** | `9.788` | `0.01%` |
| `12` | `Unif-PF` | `14.894` | `14.866` | `14.863` | `+0.028` | `1.0019` | **`-0.6708`** | — | `15.84%` |

*Mechanism of the Correlation Sign Flip (`[P]`+`[C]`):* On contractive walks ($3x+1$, drift $-0.415$/step), typical orbits descend and trade tight-octave descent ($\lambda \approx (1,\dots,1)$: max `area`, `dinv = 0`) against wide-gap descent ($\lambda \approx (1,2,\dots,n)$: `area = 0`, max `dinv`), forcing **strong negative correlation (`-0.656`)**. On expansive walks ($5x+1, 7x+1$, drifts $+0.322, +0.807$/step), typical orbits ascend ($\lambda \approx (n,\dots,1)$: **`area = dinv = 0`**), so occasional downward excursions increase `area` and `dinv` simultaneously, flipping **`Corr(area, dinv)` strictly positive (`+0.117`, `+0.444`)**. On **50,000 odd seeds** ($n=8$, `49,480` distinct $3x+1$ / `49,850` distinct $5x+1$ windows), $3x+1$ gives `(5.235, 8.209, 6.284)` (`a/d = 0.6377`) and $5x+1$ gives `(2.998, 5.879, 3.530)` (`a/d = 0.5099`), matching the 512-bit regime.

**Opposite-Direction Symmetry Shattering on Direct $v_2$-Valuation PFs (`[C]`):** On valid direct $v_2$-valuation parking functions $\mathbf{a} \in \mathrm{PF}_n$ (`3x+1` 512-bit walks), `area` scales quadratically as $\binom{n+1}{2} - 2n \sim n^2/2$, whereas `dinv` and `pmaj` both saturate to $O(1)$ because almost all cars pile into columns `1, 2, 3`, eliminating same-diagonal pairs $(a_r = a_s)$ at large row index $r$:

| Direct $v_2$-PF (`3x+1` 512b) | `E[area]` | `E[dinv]` | `E[pmaj]` | `area / dinv` | Contrast vs Shi $\lambda_{\mathcal{S}}$ (`a / d`) |
|---|---:|---:|---:|---:|---:|
| $n = 5$ | `6.019` | `1.243` | `1.239` | **`4.84x`** | `0.707x` (opposite sign of `a - d`) |
| $n = 8$ | `20.231` | `1.578` | `1.563` | **`12.82x`** | `0.629x` (opposite sign of `a - d`) |
| $n = 12$ | `53.967` | `1.636` | `1.616` | **`32.98x`** | `0.567x` (opposite sign of `a - d`) |

### 4.3 Terras $Q_k^{(q,d)}$ in $\mathcal{S}_{2^{k-1}}$: Exact Sign-Flip Duality & Non-Primality (`[P]`, `[R]`, `[C]`)
**Theorem 3.1 (`[P]`):** On odd residues $r \in \{1, 3, \dots, 2^k - 1\}$ ($n = 2^{k-1}$), the parity-vector bijection $Q_k^{(q,d)}$ maps onto $\{1, 3, \dots, 2^k - 1\}$ (hence lies strictly inside $\mathcal{S}_n$ and $\mathcal{C}_n$ with zero floats) and satisfies $Q_k^{(q,-d)}(2^k - r) = Q_k^{(q,+d)}(r)$ because $T_{q,-d}^j(-r) = -T_{q,+d}^j(r)$ preserves parity. Therefore, for **every odd $q, d$ and every $k \ge 2$**:
1. **Exact Sign-Flip Area Complementarity (`[P]`):** $\mathrm{area}(\lambda_{\mathcal{S}}(Q_k^{(q,+d)})) + \mathrm{area}(\lambda_{\mathcal{S}}(Q_k^{(q,-d)})) = \mathrm{area}_{\mathcal{C}}(\{1,3,\dots,2^k-1\}) = 2^{k-2}(2^{k-2}-1) = n(n-2)/4$.
2. **Universal Non-Primality (`[P]`):** Because $x_{(1)} = 1$ and $x_{(2)} = 3 > 2 \cdot 1$, the Catalan semiorder of $\{1,3,\dots,2^k-1\}$ is disconnected ($g_2 = 0$), and since $\mathcal{S}_n \subset \mathcal{C}_n$, $\lambda_{\mathcal{S}}(Q_k^{(q,d)}) \notin \mathrm{PPF}_n$ for **every** odd $q, d$ and $k \ge 2$.
3. **Sign-Flip Breaking for `dinv`/`pmaj` (`[R]`):** Neither `dinv` nor `pmaj` obeys a $(q,d)$-invariant sum or invariance law under $d \mapsto -d$.

| $k$ | $n$ | $(3,+1)$ `(a, d, p)` | $(3,-1)$ `(a, d, p)` | $(5,+1)$ `(a, d, p)` | $(5,-1)$ `(a, d, p)` | $a_+ + a_- == n(n-2)/4$ | `PPF (+/-)` |
|---:|---:|---:|---:|---:|---:|---:|:---:|
| `4` | `8` | `(4, 5, 1)` | `(8, 4, 6)` | `(11, 5, 5)` | `(1, 7, 2)` | `12 == 12` | `N / N` |
| `5` | `16` | `(23, 20, 11)` | `(33, 22, 11)` | `(28, 24, 7)` | `(28, 20, 11)` | `56 == 56` | `N / N` |
| `6` | `32` | `(99, 84, 23)` | `(141, 41, 25)` | `(123, 44, 26)` | `(117, 53, 25)` | `240 == 240` | `N / N` |
| `7` | `64` | `(419, 130, 55)` | `(573, 112, 54)` | `(488, 103, 48)` | `(504, 139, 56)` | `992 == 992` | `N / N` |
| `8` | `128` | `(1816, 276, 119)` | `(2216, 251, 118)` | `(2057, 293, 119)` | `(1975, 301, 116)` | `4032 == 4032` | `N / N` |

Certified with `0` reversal errors, `0` area-sum errors, `0` invalid PFs, and `0/60` PPFs across all `30` pairs ($k=3..8$, $(q,d) \in \{(3,1),(3,5),(5,1),(5,5),(7,1)\}$).

---

## 5. Stage 4 — Complete `404 + 3` Real-Cycle Shi, Catalan, & $(q,t)$-Catalan Atlas

Auditing the exact canonical census of **`404` real primitive nontrivial $3x \pm d$ cycles** ($1 \le |d| \le 299$, $\gcd(d,6)=1$, $x_{\min} \le 200{,}000$, $K \ge 2$; `5,943` elements, $\max K = 89$, $\max x = 2{,}277{,}097$) plus **`3` `5x+1` cycles** (`{1,3}`, `{13,33,83}`, `{17,43,27}`; `8` elements) across all `5,951` cyclic rotations (`p4_404_cycles_shi_parking.c`, `0` hyperplane hits, `0` invalid PFs):

- **Canonical $x_{\min}$-Rooting Shi-Unboundedness (`[P]`+`[C]`):** **`0 / 407` (`0.00%`)** canonically $x_{\min}$-rooted cycles lie in a bounded Shi region ($\mathrm{PPF}_K$), because $x_1 = x_{\min} < x_j$ ($\forall j \ge 2$) forces $\lambda_1 = K > K - 1$.
- **Catalan Octave-Connectedness vs Shi-Bounded Rotations (`[P]`+`[R]`+`[C]`):** **`245 / 404` (`60.64%`)** $3x \pm d$ cycles are Catalan octave-connected (no factor-$>2$ gap in sorted values; Prime Dyck path), `159 / 404` (`39.36%`) are octave-split, and **`15 / 404`** are pure octave anti-chains (`area_C = 0`). Across all `5,943` rotations, **`597 / 5,943` (`10.05%`)** are Shi-bounded, spanning **`106 / 404` (`26.24%`)** distinct cycles (`68 / 404 = 16.83%` at $x_{\max}$-rooting). Consistent with $\mathcal{S}_K \subset \mathcal{C}_K$ (`[P]`), **`0 / 159`** octave-split cycles possess any Shi-bounded rotation; conversely, octave-connectedness is **not sufficient (`[R]`):** `139 / 245` octave-connected cycles have `0 / K` Shi-bounded rotations.
- **Cyclic Phase Asymmetry (`[C]`):** Mean Catalan octave density is $\rho_{\mathrm{oct}} = 0.4635$ (`E[area_C] = 67.178`). Canonical $x_{\min}$-rooted Shi means are `(area, dinv, pmaj) = (28.710, 31.262, 17.978)` (`a/d = 0.9184`); rotation-averaged means are `(30.927, 30.217, 19.324)` (`a/d = 1.0235`). Across the `389` cycles with `area_C > 0`, `E_rot[area] / area_C = 0.4339 < 0.5000`, driven by the $\approx 2:1$ excess of upward $a_t = 1$ same-octave edges (contributing $1/K$ each) over downward $a_t = 2$ edges (contributing $(K-1)/K$).
- **Direct $v_2$-Profile Parking Audit vs Matched Random $(K, S)$ Compositions (`[P]`+`[C]`+`[H]`):**
  - **`361 / 404` (`89.36%`)** lie in $\mathrm{PF}_K$ vs **`361.98 / 404` (`89.60%`)** for matched random $(K,S)$ compositions; **`336 / 404` (`83.17%`)** lie in $\mathrm{PPF}_K$ vs **`337.13 / 404` (`83.45%`)** matched random.
  - Theorem 2.2 holds with `0` exceptions: `257 / 257` cycles with $S \le 2K - 1$ are in $\mathrm{PF}_K$; `228 / 228` with $S \le 2K - 2$ are in $\mathrm{PPF}_K$; all `43` non-PF $3x \pm d$ cycles have $d > 0$ and $S \ge 2K$ (`104 / 147 = 70.75%` PF vs `104.98 / 147 = 71.41%` random). By cycle length $K$, the `43` non-PF $3x+d$ cycles split as `13` ($K=2$, e.g. `3x+7` $a=(1,3)$), `15` ($K=3$, e.g. `3x+37` $a=(1,1,4)$), `9` ($K=4$, e.g. `3x+35` $a=(1,1,1,5)$), `1` ($K=5$: `3x+193` $a=(4,3,3,1,7)$), `3` ($K=6$: `3x+97`, `3x+101`, `3x+283`), and `2` ($K=8$: `3x+41` $a=(2,1,3,1,2,1,1,9)$ and `3x+281` $a=(2,1,1,1,1,4,1,11)$); **zero** cycles with $K \ge 9$ or $d < 0$ fail $\mathrm{PF}_K$. **All `3 / 3` `5x+1` cycles fail $\mathrm{PF}_K$** (`(1,4)`, `(1,1,5)`, `(1,3,3)`).
- **Real-Cycle Realizability ($K=3,4,5$):** At $K=3$ (`20` cycles), small-$x$ large-$d$ perturbations realize **`16 / 16` (`100%`)** Shi regions across all cyclic rotations (`3/16` at $x_{\min}$-rooting) and `5 / 5` Dyck paths — bypassing the `11/16` asymptotic ceiling via $3x + d > 4x$. At $K=4$ (`24` cycles): `6/125` ($x_{\min}$), `49/125` (all rots), `11/14` Dyck. At $K=5$ (`31` cycles): `20/1296` ($x_{\min}$), `128/1296` (all rots), `20/42` Dyck, with **`0 / 31` hitting the $m=3$-forbidden Dyck path `(0,1,1,2,1)`**.

| Map | $x_{\min}$ | $K$ | $S$ | `CatConn` | $\rho_{\mathrm{oct}}$ | `Shi-PPF` rots/$K$ | Canonical `(a, d, p)` | Rot-Avg `(a, d, p)` | $v_2$ (`PF/PPF`) |
|---|---:|---:|---:|:---:|---:|---:|---:|---:|:---:|
| `3x-1` | `5` | `2` | `3` | `YES` | `1.0000` | `1 / 2` | `(0, 0, 0)` | `(0.5, 0.0, 0.0)` | `Y / N` |
| `3x-1` | `17` | `7` | `11` | `YES` | `0.5238` | `0 / 7` | `(1, 3, 0)` | `(3.4, 6.3, 2.4)` | `Y / Y` |
| `3x+5` | `19` | `3` | `5` | `YES` | `0.6667` | `0 / 3` | `(0, 0, 0)` | `(0.7, 0.7, 0.7)` | `Y / N` |
| `3x+5` | `23` | `3` | `5` | `YES` | `1.0000` | `1 / 3` | `(1, 1, 0)` | `(1.7, 0.3, 0.0)` | `Y / N` |
| `3x+5` | `187` | `17` | `27` | `YES` | `0.4559` | `0 / 17` | `(23, 35, 10)` | `(24.5, 31.4, 13.4)` | `Y / Y` |
| `3x+5` | `347` | `17` | `27` | `YES` | `0.4779` | `3 / 17` | `(27, 22, 8)` | `(27.5, 25.1, 10.2)` | `Y / Y` |
| `3x+245` | `43` | `66` | `114` | `NO` | `0.2364` | `0 / 66` | `(257, 212, 173)` | `(251.7, 209.2, 174.0)` | `Y / Y` |
| `3x+197` | `5` | `69` | `141` | `NO` | `0.2758` | `0 / 69` | `(313, 240, 196)` | `(325.4, 235.1, 187.9)` | `Y / Y` |
| `3x+125` | `899` | `74` | `118` | `YES` | `0.2817` | `5 / 74` | `(364, 311, 217)` | `(350.6, 363.2, 195.0)` | `Y / Y` |
| `3x+139` | `11` | `74` | `136` | `NO` | `0.3565` | `0 / 74` | `(464, 187, 163)` | `(465.6, 199.7, 172.8)` | `Y / Y` |
| `3x+143` | `7` | `80` | `140` | `NO` | `0.2155` | `0 / 80` | `(290, 319, 284)` | `(305.8, 349.6, 285.8)` | `Y / Y` |
| `3x+253` | `13` | `89` | `162` | `YES` | `0.2045` | `0 / 89` | `(353, 560, 273)` | `(370.1, 422.5, 280.1)` | `Y / Y` |
| `5x+1` | `1` | `2` | `5` | `NO` | `0.0000` | `0 / 2` | `(0, 0, 0)` | `(0.0, 0.5, 0.5)` | `N / N` |
| `5x+1` | `13` | `3` | `7` | `NO` | `0.0000` | `0 / 3` | `(0, 0, 0)` | `(0.0, 1.3, 1.0)` | `N / N` |
| `5x+1` | `17` | `3` | `7` | `YES` | `0.6667` | `1 / 3` | `(1, 1, 0)` | `(1.3, 0.7, 0.3)` | `N / N` |

---

## 6. Honest Barrier & Gate-0 Diagnosis (`[H]`)

1. **Zero Gate-0 Elimination Survival (`[H]`):** Continent 317 yields **zero** new cycle or divergence elimination filters for $3x+1$. Every exact forbidden-region theorem in $\mathcal{S}_n$ and $\mathcal{C}_n$ (such as the `5/16` forbidden $n=3$ Shi regions and the unique forbidden $n=5$ Catalan Dyck path `(0,1,1,2,1)`) is a **pure multiplicative-alphabet identity of $\Delta_t = \log_2 3 - a_t$** that applies identically to $3x+1$, $3x-1$, $3x+5$, and i.i.d. $\mathrm{Geom}(1/2)$ `RW-3x` walks at large $x$ — and therefore cannot distinguish $3x+1$ from $3x-1$ or $3x+5$ (which possess real nontrivial cycles).
2. **Exact Reduction to Additive Log-Drift (`[H]`):** Both the $(q,t)$-Catalan symmetry breaking (`a/d = 0.567` at $n=12$) and the dramatic `Corr(area, dinv)` sign-flip phase transition (`-0.656` on $3x+1$ vs `+0.117` on $5x+1$ and `+0.444` on $7x+1$) are **100% accounted for by the i.i.d. $\mathrm{Geom}(1/2)$ multiplicative random walk** (`RW-3x`: `-0.655`; `RW-5x`: `+0.126`). Similarly, direct $v_2$-profile parking membership across all `404` real cycles (`361/404 = 89.36%`) matches uniform random $(K, S)$ integer compositions (`361.98/404 = 89.60%`) within `1` cycle, and is forced `100%` automatically on any $3x+1$ cycle ($K \ge 5$) by the elementary inequality $S \le 2K - 2$.
3. **Why This Barrier Is Structural:** The Shi and Catalan arrangements depend only on the coarse order/octave relations $\{x_i < x_j, x_i > 2 x_j\}$, forgetting exact $3$-adic and $2$-adic congruences modulo $2^S - 3^K$. Any cycle-obstruction mechanism for $3x+1$ must couple to the global Diophantine divisibility $(2^S - 3^K) \mid B(\mathbf{a})$, which is strictly invisible to coarse hyperplane region membership.

---

## 7. Reproducibility Verification (`replay.sh`)

| Artifact | Purpose | Limits & Status |
|---|---|---|
| `p1_shi_pak_stanley_orbits.c` | Exhaustive Pak–Stanley ($n=2..4$), exact zero-float asymptotic reachability ($n=3..6$), 100k seeds & 200k 512-bit walks (`0` resets) | `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`; `ulimit -v 240000`, `timeout 12s` — **PASS (exit `0`)** |
| `p2_valuation_parking_pollak.c` | Exact DP ($n=1..16$), sum-threshold & BFS Abel-tree bijection certification ($n=2..5$), 200k 512-bit + 100k-seed census, `48/48` Terras $v_2$-projections | `ulimit -v 240000`, `timeout 12s` — **PASS (exit `0`)** |
| `p3_diagonal_harmonics_area_dinv.c` | Exhaustive $(q,t)$-Catalan & Loehr–Remmel verification ($n=2..5$), symmetry breaking ($n=5..12$), `30/30` Terras Shi sign-flip pairs ($k=3..8$) | `ulimit -v 240000`, `timeout 12s` — **PASS (exit `0`)** |
| `p4_404_cycles_shi_parking.c` | Exact `404` $3x \pm d$ (`5,943` elems, `max K=89`) + `3` $5x+1$ cycles (`5,951` rotations), matched $(K,S)$ compositions, realizability ($K=3..5$) | `ulimit -v 240000`, `timeout 12s` — **PASS (exit `0`)** |
| `replay.sh` | End-to-end compile + execution of all 4 C11 stages (`10.37s` total wall time) | **PASS (exit `0`)** |

---

# Wave 163A-B — Continent 318 (Elimination Filter Test 345): Uniform Hypergraphs (Property B & Lovász Local Lemma), Exact Lovász $\vartheta$ / Kneser-Fractional Sandwich, & Combinatorial Discrepancy (Beck–Fiala / Spencer / $(0,k,2)$-Nets) on Collatz Dynamics

> **Status:** Stage-1 Fast-Kill, Exact Proof Construction & Certified Computation (`0` LOC Lean; all `4` C11 replay stages compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` [`0` warnings] and verified `EXIT 0` in `4.93s` total wall time under `ulimit -v 240000` and `timeout 12s`).  
> **Domain:** Virgin Continent `318` (`0` prior entries for `hypergraph`, `kneser`, `lovasz`, `beck-fiala`, `spencer`, `fractional chromatic`).  
> **Epistemic Tags:** `[P]` = self-contained elementary proof; `[C]` = exact-integer or certified-gap computation; `[R]` = explicit refutation of a plausible hypothesis/folklore claim or literature citation; `[H]` = honest epistemic barrier / scope limit.

---

## Executive Summary & Headline Verdicts

| # | Theorem / Discovery | Tag | Key Quantitative Bound & Gate-0 Calibration |
|---|---|---|---|
| **318.1** | **Affine Hypergraph Isomorphism, Super-LLL Property B Persistence, & $Q_k$ 2-Group Rigidity** | `[P]` `[C]` | For every odd prime $p \nmid d$, $x \mapsto d x \bmod p$ is an exact isomorphism $\mathcal{H}_r^{\mathrm{Ter}}(p; q, 1) \cong \mathcal{H}_r^{\mathrm{Ter}}(p; q, d)$ (`0` errors across $p \in \{5..23\}$, $r \in \{3,4\}$, full & pure). **100%** of $\mathcal{H}_3^{\mathrm{Ter}}(p)$, $\mathcal{H}_3^{\mathrm{pure}}(p)$, $\mathcal{H}_4^{\mathrm{Ter}}(p)$, and $\mathcal{H}_3^{\mathrm{Syr},2}(p)$ across $p \le 23$ and all 5 maps are **2-colorable (Property B, $\chi=2$)** despite symmetric LLL slack $e(\Delta+1)2^{1-r} \le 8.83$ (`~9x` above LLL!) and $|E|/p \le 3.30$ (exceeding random NAE-3-SAT threshold `2.11`). Moser–Tardos certifies Property B on `17/17` primes $p=29..101$ for $\mathcal{H}_3^{\mathrm{pure}}$ (`D=6, L=4.8`) and $\mathcal{H}_4^{\mathrm{Ter}}$ (`D=32, L=11.2`). Property B first breaks ($\chi=3$) in 9-branch Syracuse $\mathcal{H}_3^{\mathrm{Syr},3}(p;3,1)$ at $p \in \{5,7,17,23\}$ (`core = 10, 10, 14, 27`, no Fano $m(3)=7$ core). Iterated $Q_k^{(q,d)}$ has exact $2$-power group order ($\operatorname{ord}(Q_3)=\operatorname{ord}(Q_4)=2$ on `3x+1, 5x+1`, forcing `|E|=0` 3-edges!). |
| **318.2** | **Zero-Float Modular Karp Hitting-Set Theorem (Up to `72.73%` Killed Density!)** | `[P]` `[C]` | Exact zero-float Karp minimum cycle mean ($2^S > 3^K$) unconditionally kills ALL `3x+1` cycles ($x_{\min} > 1/(2^{\mu^*}-3)$) and divergent orbits avoiding a tiny hitting set $H^*$: **`72.73%` of $\mathbb{Z}/11\mathbb{Z}$** killed by excluding just **3 residues** $H^*_{11} = \{3,6,10\} \bmod 11$ ($\mu^* = 7/4$, $2^7=128 > 81=3^4$, threshold $x_{\min}/d > 2.7504$); **`69.23%` of $\mathbb{Z}/13\mathbb{Z}$** via $H^*_{13} = \{2,4,8,12\}$ ($\mu^* = 2$, $x_{\min}/d > 1$); **`70.59%` of $\mathbb{Z}/17\mathbb{Z}$** via $H^*_{17} = \{5,6,10,11,16\}$ ($\mu^* = 5/3$); plus exact Legendre kills on **`QNR_5`** ($\mu^*=4$), **`QR_7`** ($\mu^*=2$), **`QR_{11}`** ($\mu^*=2$), and **`HalfL_p`** ($p \in \{5,11,13,23\}$, $\mu^*=2$). **Gate-0 (`404` real cycles):** **`0/87` (`d<0`)** and **`0` threshold violations (`d>0`: `17` misses all have $x_{\min}/d \le 1.8936 < 2.7504$)** for $H^*_{11}$; **`0` violations** across all 4 hitting sets! |
| **318.3** | **Exact Lovász Sandwich Dichotomy: Perfect Terras Collapse vs Schreier Coloring Collapse & 4-Way Strict Independence Separation** | `[P]` `[C]` `[R]` | Certified exact $\alpha,\omega,\chi,\overline{\chi}$, zero-float `__int128`-certified rational $\chi_f,\overline{\chi}_f$, and HRVW-SDP $\vartheta,\overline{\vartheta}$ (calibration `< 1e-8` on $C_5, C_7, KG(5,2), KG(6,2), KG(7,2)$). **(i) Terras Inversion Graphs $G_{\mathrm{inv}}(Q_k^{(q,d)}\!\mid_{\{1..2^k-1\}})$:** 100% perfect sandwich collapse (`0` exceptions, $k=3,4$) and **Exact Sign-Flip Complementation** $G_{\mathrm{inv}}(Q_k^{(q,-d)}) \cong \overline{G_{\mathrm{inv}}(Q_k^{(q,+d)})}$ (`0` errors, swapping $(\omega,\alpha)$: $(3,5)\leftrightarrow(5,3)$ at $k=3$, $(3,9)\leftrightarrow(9,3)$ at $k=4$). **(ii) Schreier $\mathcal{G}_p(q,d)$:** Universal **coloring-sandwich collapse** $\omega = \vartheta(\overline{G}) = \chi_f = \chi = 3$ for all non-bipartite non-degenerate primes (`19/21`, exact Kneser homomorphism index `3`), YET non-perfect for all $p \ge 11$ (induced $C_5$), exhibiting **full 4-way strict independence separation** $\alpha < \vartheta < \chi_f(\overline{G}) < \chi(\overline{G})$ at $\mathcal{G}_{13}(3,1)$ ($5 < 3+\sqrt{5} < 11/2 < 6$), $\mathcal{G}_{17}(3,1) \cong \mathcal{G}_{17}(7,1)$ (exact cross-map isomorphism via $3\cdot 7 \equiv 4 \pmod{17}$!: $7 < 7.22691 < 15/2 < 8$), $\mathcal{G}_{13}(7,1)$ ($5 < 5.43630 < 23/4 < 6$), and $\mathcal{G}_{19}(7,1)$ ($7 < 7.77405 < 17/2 < 9$). |
| **318.4** | **Exact Discrepancy Collapse ($\operatorname{disc}=1$ vs Beck–Fiala $2t-1$), Zero-Disc Bit-Planes, & Exact $(0,k,2)$-Net Theorem for $\operatorname{rev}_k \circ Q_k^{(q,d)}$** | `[P]` `[C]` `[R]` | **(i) 1-line Equivalence:** For every 3-uniform hypergraph, $\operatorname{disc}=1 \iff$ Property B (`0` mismatch between Stage 1 `#2-col` and Stage 3 `#opt`); all non-degenerate modular Collatz window systems ($L=3,4,5$) collapse to **$\operatorname{disc}=1$** (`5x–11x` below Beck–Fiala $2t-1$) with **exact affine blindness** (`0` diffs across `3x+1, 3x-1, 3x+5`). **(ii) Terras Bit-Planes:** $\operatorname{disc}(A_{\mathrm{bit}}(Q_k)) = 0$ identically for all $k \ge 2$ and all odd $(q,d)$ via explicit Thue–Morse coloring $\chi(x)=(-1)^{s_2(Q_k(x))}$ (`0` errors; $\operatorname{herdisc}=1,2$ at $k=2,3$). **(iii) Exact $(0,k,2)$-Net Theorem (`[P]`):** For EVERY odd $(q,d)$ and $k \ge 1$, $\{(x/2^k, \operatorname{rev}_k(Q_k^{(q,d)}(x))/2^k)\}$ is an **EXACT digital $(0,k,2)$-net** (`0` elementary dyadic box errors across $k=3..8 \times 5$ maps!), achieving logarithmic star discrepancy **$N D_N^* = 2.691$ (`3x+1`) and `2.418` (`5x+1`) at $N=256$** — strictly **beating classical van der Corput (`2.777`)**, beating random (`9.459`) by `3.5x–3.9x`, and beating raw $Q_8(3x+1)$ (`19.781`) by **`7.4x`**! |
| **318.5** | **Exact Mod-3 / Valuation-Parity AP Drift Identity & Complete `404+3` Real-Cycle Atlas** | `[P]` `[C]` `[R]` `[H]` | Along 200 unconditioned 512-bit walks (`0` overflow/identity errors): $\rho_{t+1} = (\frac{x_{t+1}}{3}) \equiv \pm (-1)^{a_t}$ on `3x ± d` (`-1/3` drift for `3x+1`, `+1/3` for `3x-1, 3x+5`, `0` for `5x+1`), causing linear $\Theta(N/3)$ AP discrepancy on raw $\sigma_t, \rho_t$, whereas zero-mean step-direction $\tau_t = \mathbf{1}[a_t=1]-\mathbf{1}[a_t\ge 2]$ matches Haar RW (`AP=25.93` vs `25.11` at $N=256$; `Pref=19.75` vs $\sqrt{\pi/2}\sqrt{N}=20.05$). **Refutation `[R]`:** Cyclic $\mathcal{H}_3(C_K)$ is 2-colorable for **100% of $K \ge 3$** (including $K=3$!), with exact Lucas count $c(K) = L_K + 2\cos(2\pi K/3)$ (`0` errors $K=3..16$). Across all `404+3` real cycles: `G_oct(C)` collapses perfectly (`0/326` errors, `2,650/2,650` $a_t=1$ edge law); $\mathcal{G}_p[C]$ exhibits `15/381` (`p=11`) and `31/380` (`p=13`) coloring gaps plus `60/380` (`p=13`) independence gaps (max $\vartheta-\alpha = \sqrt{5}-2$); $\mathcal{H}_{\mathrm{bit}}^{\ge 3}(C)$ is `292/292` (100%) Property B with $\operatorname{disc}(\mathcal{H}_{\mathrm{bit}}) \in \{1,2\}$ for `326/326` cycles ($K\le 20$). **Gate-0 Global Filter Verdict:** **`0` global obstructions** to `3x+1` cycles (`[H]`). |

---

## Part 1 — Uniform Collatz Hypergraphs, Exact Property B, Moser–Tardos LLL, & Zero-Float Karp Hitting Sets (`p1_hypergraph_property_b.c`)

### 1.1 Exact Algebraic Symmetries & $Q_k$ Group Order (`[P]`+`[C]`)

On $\mathbb{Z}/p\mathbb{Z}$ ($p$ odd prime), let $T_0(x) = x \cdot 2^{-1} \bmod p$ and $T_1(x) = (qx+d) \cdot 2^{-1} \bmod p$. Define the $r$-uniform **full Terras hypergraph** $\mathcal{H}_r^{\mathrm{Ter}}(p; q, d)$ (all distinct $r$-element trajectory sets $\{x, T_{b_1}(x), \dots, T_{b_{r-1}}\cdots T_{b_1}(x)\}$, $b_i \in \{0,1\}$), the **pure-branch hypergraph** $\mathcal{H}_r^{\mathrm{pure}}(p; q, d)$ ($b_1=\dots=b_{r-1}$), and the **$A$-branch Syracuse 3-uniform hypergraph** $\mathcal{H}_3^{\mathrm{Syr},A}(p; q, d)$ ($a_1, a_2 \in \{1, \dots, A\}$).

**Theorem 318.1 (Exact Affine Hypergraph Isomorphism & $Q_k$ 2-Group Rigidity, `[P]`):**
1. For every odd prime $p \nmid d$, the bijection $\phi(x) = d x \bmod p$ intertwines $T_0^{(q,d)} \circ \phi = \phi \circ T_0^{(q,1)}$ and $T_1^{(q,d)} \circ \phi = \phi \circ T_1^{(q,1)}$, inducing exact hypergraph isomorphisms $\mathcal{H}_r^{\mathrm{Ter}}(p; q, 1) \cong \mathcal{H}_r^{\mathrm{Ter}}(p; q, d)$ (in particular sign-flip $x \mapsto -x \bmod p$ gives $\mathcal{H}_r(p; q, -d) \cong \mathcal{H}_r(p; q, +d)$). **Certified:** `0` mismatches across $p \in \{5,7,11,13,17,19,23\}$, $r \in \{3,4\}$, full & pure, `3x+1` vs `3x-1` and `3x+5` ($p \neq 5$).
2. Because the Terras bijection $Q_k^{(q,d)}(x) = \sum_{j=0}^{k-1}(T_{q,d}^j(x)\bmod 2)\,2^j$ on $\mathbb{Z}/2^k\mathbb{Z}$ is a $2$-adic isometry, $Q_k^{(q,d)}$ lies in the Sylow $2$-subgroup $\operatorname{Aut}(T_2^{(k)}) \le S_{2^k}$, forcing $\operatorname{ord}(Q_k^{(q,d)}) = 2^e$ for all odd $(q,d)$ and $k \ge 1$. For `3x+1` and `5x+1`, $\operatorname{ord}(Q_3) = \operatorname{ord}(Q_4) = 2$ (pure involutions!), forcing the iterated-orbit 3-uniform hypergraph $\{x, Q_k(x), Q_k^2(x)\}$ to be **completely empty (`|E| = 0`)** at $k = 3, 4$, whereas `3x-1` reaches order `4` already at $k = 3$ (`|E| = 4` at $k=3$, `|E| = 12` at $k=4$, both Property B). $\square$

### 1.2 Exact Property B Census, Phase Transition to $\chi = 3$, & Moser–Tardos Super-LLL Convergence (`[C]`)

| $p$ | $\mathcal{H}_3^{\mathrm{Ter}}(3,1)$: $\|E\|,\Delta,L$ | Prop B / `#2-col` / $\omega_3$ | $\mathcal{H}_3^{\mathrm{pure}}(3,1)$: $\|E\|,\Delta$ / `#2-col` | $\mathcal{H}_4^{\mathrm{Ter}}(3,1)$: $\|E\|,\Delta$ / `#2-col` | $\mathcal{H}_3^{\mathrm{Syr},3}(3,1)$: $\|E\|,\Delta$ / Prop B / $\chi$ / core |
|---:|---|---|---|---:|---|
| `5` | `6, 5, 4.08` | **YES** (`8`, $\omega_3=4$) | `4, 3` / `12` | `3, 3` / `24` | `10, 6` / **NO** ($\chi=3$, `core=10`, $=K_5^{(3)}$) |
| `7` | `10, 6, 4.76` | **YES** (`16`, $\omega_3=4$) | `8, 4` / `28` | `10, 7` / `60` | `20, 12` / **NO** ($\chi=3$, `core=10`) |
| `11` | `27, 9, 6.80` | **YES** (`18`, $\omega_3=4$) | `19, 6` / `60` | `41, 20` / `244` | `47, 18` / **YES** ($\chi=2$) |
| `13` | `38, 12, 8.83` | **YES** (`16`, $\omega_3=4$) | `23, 6` / `66` | `56, 24` / `328` | `72, 22` / **YES** ($\chi=2$) |
| `17` | `52, 12, 8.83` | **YES** (`26`, $\omega_3=4$) | `32, 6` / `238` | `91, 31` / `1,698` | `104, 23` / **NO** ($\chi=3$, `core=14`) |
| `19` | `50, 10, 7.48` | **YES** (`116`, $\omega_3=4$) | `24, 4` / `>0` | `91, 25` / `>0` | `113, 22` / **YES** ($\chi=2$) |
| `23` | `76, 12, 8.83` | **YES** (`>0`, $\omega_3=4$) | `44, 6` / `>0` | `136, 30` / `>0` | `163, 26` / **NO** ($\chi=3$, `core=27`) |

- **Super-LLL Persistence & Refutation of Random NAE-3-SAT Scaling (`[C]`+`[R]`):** All `21/21` hypergraphs $\mathcal{H}_3^{\mathrm{Ter}}(p; q, 1)$ across `3x+1, 5x+1, 7x+1` ($p=5..23$) and all `7/7` $\mathcal{H}_3^{\mathrm{Syr},2}(p; 3, 1)$ are **2-colorable** (exact `#2-col` for $p=5..19$: `5x+1` gives `10, 26, 14, 28, 8, 22`; `7x+1` gives `4, 24, 12, 12, 8, 58`), even though $\mathcal{H}_3^{\mathrm{Ter}}(23)$ has $|E|/p = 3.30$ (exceeding the random 3-uniform NAE-3-SAT UNSAT threshold `2.11`!) and symmetric LLL parameter $L = e(\Delta+1)2^{1-3} = 8.83 \gg 1$.
- **Moser–Tardos Algorithmic LLL ($p = 29..101$, `3x+1`, `[C]`):** Across all `17` primes $p \in [29, 101]$, Moser–Tardos succeeds on **`17/17`** for $\mathcal{H}_3^{\mathrm{pure}}$ (`D=6, L=4.8`, `24..6,596` resamples; e.g. `p=29: 24`, `p=43: 89`, `p=61: 182`, `p=83: 259`, `p=101: 6,596`) and **`17/17`** for $\mathcal{H}_4^{\mathrm{Ter}}$ (`D=32, L=11.2`, `16..959` resamples — converging *faster* than $\mathcal{H}_3^{\mathrm{pure}}$ despite `L=11.2`!; e.g. `p=31: 28`, `p=43: 16`, `p=71: 147`, `p=101: 135`), while on dense $\mathcal{H}_3^{\mathrm{Ter}}$ (`D=12, L=8.8`) MT converges on `5/17` primes (`p=29: 1,194`, `p=31: 340`, `p=37: 6,968`, `p=43: 9,724`, `p=53: 17,831`) before stalling at `20,000` for $p \ge 59$.
- **Property B $\to \chi=3$ Transition (`[C]`):** Only in 9-branch Syracuse $\mathcal{H}_3^{\mathrm{Syr},3}(p;3,1)$ does Property B break ($\chi=3$ at $p=5,7,17,23$). At $p=5$, $\mathcal{H}_3^{\mathrm{Syr},3}(5)=K_5^{(3)}$ (`core=10`); at $p=7,17,23$, minimal non-2-colorable cores have sizes `10, 14, 27` (strictly above the Fano $PG(2,2)$ minimum $m(3)=7$).

### 1.3 Zero-Float Modular Syracuse Karp Hitting-Set Theorem (`[P]`+`[C]`)

For any residue subset $C \subset \mathbb{Z}/p\mathbb{Z}$, form the finite weighted Syracuse digraph $D_p(C)$ with edge $x \xrightarrow{a_{\min}} y$ where $a_{\min}(x \to y) = \min\{a \in \{1,\dots,\operatorname{ord}_p(2)\} : (qx+d)2^{-a} \equiv y \pmod p\}$.

**Theorem 318.2 (Zero-Float Modular Karp Hitting-Set Kill, `[P]`+`[C]`):** Let $\mu^*(C) = \min_{\text{cycle }\gamma \subset D_p(C)} S(\gamma)/K(\gamma)$ be the exact rational Karp minimum cycle mean. Whenever $2^S > q^K$ (verified in exact `__int128`, zero floats):
1. **No** divergent `qx+d` orbit and **no** positive `qx+d` cycle with $x_{\min}/d > 1/(2^{\mu^*(C)} - q)$ (when $d>0$) — and **NO positive `qx-d` cycle at all** (when $d<0$, since $qx-d < qx$) — can remain inside $d \cdot C \pmod p$. Equivalently, every such orbit/cycle MUST visit the complementary **hitting set** $d \cdot (\mathbb{Z}/p\mathbb{Z} \setminus C) \pmod p$ infinitely often.
2. **Exact Maximum Killed Densities & Natural 2-Coloring Kills (`3x+1`, `p = 5..17`):**

| $p$ | Natural 2-Coloring Kills ($\mu^*$) | Exact Max Killed $\|C^*\|/p$ | Exact Rational $\mu^*(C^*)$ | Zero-Float Check | Minimum Hitting Set $H^* = \mathbb{Z}/p\mathbb{Z} \setminus C^*$ | $x_{\min}/d$ Threshold |
|---:|---|---:|---:|---|---|---:|
| `5` | `QNR_5` (`4/1`), `HalfL_5` (`2/1`) | `2/5` (`40.00%`) | `4/1` (`4.0000`) | $2^4=16 > 3^1$ | `{1, 3, 4}` (`|H*|=3`) | `0.0769` |
| `7` | **`QR_7` (`2/1`)** (`42.9%`) | `4/7` (`57.14%`) | `2/1` (`2.0000`) | $2^2=4 > 3^1$ | `{2, 5, 6}` (`|H*|=3`) | `1.0000` |
| `11` | **`QR_{11}` (`2/1`)**, `HalfL_{11}` (`2/1`) | **`8/11` (`72.73%`)** | **`7/4` (`1.7500`)** | **$2^7=128 > 81=3^4$** | **`{3, 6, 10}` (`|H*|=3`)** | **`2.7504`** |
| `13` | `HalfL_{13}` (`2/1`) | `9/13` (`69.23%`) | `2/1` (`2.0000`) | $2^2=4 > 3^1$ | `{2, 4, 8, 12}` (`|H*|=4`) | `1.0000` |
| `17` | (none of QR/QNR/Half) | `12/17` (`70.59%`) | `5/3` (`1.6667`) | $2^5=32 > 27=3^3$ | `{5, 6, 10, 11, 16}` (`|H*|=5`) | `5.7166` |

- In particular, **every nontrivial positive `3x+1` cycle ($x_{\min} \ge 3 > 2.7504$) and every divergent `3x+1` orbit MUST hit `{3, 6, 10} mod 11`** (killing `72.73%` of all residues with just 3 forbidden classes!), MUST hit `{2, 4, 8, 12} mod 13`, MUST hit `QR_7^c`, and MUST hit `QNR_5^c`. At `p=19`, even a Property-B 2-coloring class of $\mathcal{H}_3^{\mathrm{pure}}(19)$ achieves `|R|=11/19 (57.9%)` killed ($\mu^* = 5/3$). (Note: for any 2-coloring, at least one color class contains the weight-1 self-loop $x \equiv -d/(q-2) \pmod p$, so NO 2-coloring can simultaneously kill *both* color classes.)

---

## Part 2 — Exact Lovász $\vartheta$-Number & Kneser / Fractional Chromatic Sandwiches (`p2_lovasz_theta_kneser_sandwich.c`)

For every graph $G$, we certify BOTH Lovász sandwiches simultaneously:
$$\omega(G) \le \vartheta(\overline{G}) \le \chi_f(G) \le \chi(G) \quad (\text{Coloring}), \qquad \alpha(G) \le \vartheta(G) \le \chi_f(\overline{G}) \le \chi(\overline{G}) \quad (\text{Independence/Clique-Cover}),$$
using exact bitmask branch-and-bound ($\alpha, \omega$), exact proper-coloring-certified DSATUR ($\chi, \overline{\chi}$), column-generation Simplex with **exact `__int128` Bareiss primal-dual rational certification** ($\chi_f, \overline{\chi}_f$, zero float error!), and Primal-Dual HRVW SDP IPM ($\vartheta, \overline{\vartheta}$).

### 2.1 Exact Calibration on Odd Holes & Kneser Graphs (`0` Errors, `[C]`)

| Graph | $(V, E)$ | Coloring: $\omega \le \vartheta(\overline{G}) \le \chi_f \le \chi$ | Independence: $\alpha \le \vartheta(G) \le \overline{\chi}_f \le \overline{\chi}$ | Max SDP Gap | Exact Check |
|---|---:|---|---|---:|---|
| $C_5$ | `(5, 5)` | `2 < 2.23607 < 5/2 < 3` | `2 < 2.23607 < 5/2 < 3` | `4.5e-12` | $\sqrt{5} = 2.23606798$ |
| $C_7$ | `(7, 7)` | `2 < 2.10992 < 7/3 < 3` | `3 < 3.31767 < 7/2 < 4` | `2.4e-12` | $\frac{7\cos(\pi/7)}{1+\cos(\pi/7)} = 3.31767$ |
| $KG(5,2)$ (Petersen) | `(10, 15)` | `2 < 2.50000 = 5/2 < 3` | `4 = 4.00000 < 5/1 = 5` | `7.9e-12` | $\binom{4}{1}=4,\; 5/2=2.5$ |
| $KG(6,2)$ | `(15, 45)` | `3 = 3.00000 = 3/1 < 4` | `5 = 5.00000 = 5/1 = 5` | `5.9e-09` | $\binom{5}{1}=5,\; 6/2=3.0$ |
| $KG(7,2)$ | `(21, 105)` | `3 < 3.50000 = 7/2 < 5` | `6 = 6.00000 < 7/1 = 7` | `1.3e-07` | $\binom{6}{1}=6,\; 7/2=3.5,\; \chi=5$ |

### 2.2 Perfect Terras Inversion Collapse & Sign-Flip Complementation (`[P]`+`[C]`)

**Theorem 318.3 (Terras Permutation Perfection & Exact Sign-Flip Complementation, `[P]`):**
1. Since $Q_k^{(q,d)}(0) = 0$ is isolated, restrict to $\{1, \dots, 2^k-1\}$ ($n = 2^k - 1$). Every permutation inversion graph $G_{\mathrm{inv}}(\pi)$ is comparability and co-comparability, hence **perfect** (`[R]`): BOTH Lovász sandwiches collapse identically ($\omega = \vartheta(\overline{G}) = \chi_f = \chi = \mathrm{LDS}$, $\alpha = \vartheta = \overline{\chi}_f = \overline{\chi} = \mathrm{LIS}$).
2. Because $T_{q,-d}(-x) = -T_{q,+d}(x)$ in $\mathbb{Z}/2^k\mathbb{Z}$, $Q_k^{(q,-d)}(x) = Q_k^{(q,+d)}(2^k - x)$ for $x \in \{1,\dots,2^k-1\}$. Reversing the domain order converts every inversion into a non-inversion and vice versa, giving **exact graph complementation**:
$$G_{\mathrm{inv}}\!\left(Q_k^{(q,-d)}\big|_{\{1..2^k-1\}}\right) \cong \overline{G_{\mathrm{inv}}\!\left(Q_k^{(q,+d)}\big|_{\{1..2^k-1\}}\right)}, \qquad \alpha(q,+d) = \omega(q,-d) = \chi(q,-d).$$

**Certified (`0` errors across $k = 3, 4$, $q \in \{3, 5, 7\}$, `comp_errs = 0`):**
- $k=3$ ($n=7$): `3x+1, 3x+5, 7x+1` all collapse at `COL=3, IND=5` (`E=7`); `3x-1` is the exact complement `COL=5, IND=3` (`E=14`, $7+14=21=\binom{7}{2}$); `5x+1` collapses at `COL=3, IND=3` (`E=9`).
- $k=4$ ($n=15$): `3x+1` collapses at `COL=3, IND=9` (`E=25`) vs exact complement `3x-1` at `COL=9, IND=3` (`E=80`, $25+80=105=\binom{15}{2}$); `3x+5, 7x+1` at `COL=5, IND=7` (`E=45`); `5x+1` at `COL=6, IND=5` (`E=49`). Max SDP gap across all 10 graphs: `1.8e-07`.

### 2.3 Schreier Graphs $\mathcal{G}_p(q,d)$: Universal Coloring Collapse vs 4-Way Strict Independence Separation (`[P]`+`[C]`+`[R]`)

**Theorem 318.4 (Schreier Coloring-Sandwich Collapse & $p \mid (q_1 q_2 - 4)$ Cross-Map Isomorphism, `[P]`+`[C]`):**
1. Whenever $p \nmid q(q-8)$ and $\chi(\mathcal{G}_p(q,d)) = 3$ (all non-bipartite non-degenerate primes $p \in [5, 23]$: `19/21` graphs), the universal triangle $\{d/(8-q), 2d/(8-q), 4d/(8-q)\}$ gives $\omega = 3 = \chi$, forcing **total coloring-sandwich collapse** $\omega = \vartheta(\overline{\mathcal{G}_p}) = \chi_f(\mathcal{G}_p) = \chi(\mathcal{G}_p) = \mathbf{3}$ and exact Kneser homomorphism index $\inf\{n/k : \mathcal{G}_p \to KG(n,k)\} = \mathbf{3}$ (attained by $\mathcal{G}_p \to K_3 = KG(3,1)$).
2. Whenever $p \mid (q_1 q_2 - 4)$, $(T_1^{(q_2,1)})^{-1}$ has slope $2/q_2 \equiv q_1/2 \pmod p$, proving $\mathcal{G}_p(q_1, 1) \cong \mathcal{G}_p(q_2, 1)$ — certifying BOTH $\mathcal{G}_{11}(3,1) \cong \mathcal{G}_{11}(5,1)$ ($3\cdot 5 - 4 = 11$) AND the new isomorphism **$\mathcal{G}_{17}(3,1) \cong \mathcal{G}_{17}(7,1)$** ($3\cdot 7 - 4 = 17$, sharing exact $\vartheta = 7.22691$, $\overline{\chi}_f = 15/2$!).
3. **Strict 4-Way Separation in the Independence Sandwich (`[C]`):** Although `has_C5 = YES` proves $\mathcal{G}_p(q,1)$ is **non-perfect for ALL $p \ge 11$**, global collapse persists at some primes (`p=11, 19, 23` on `3x+1`; `p=11, 13, 19` on `5x+1`) while **6 Schreier graphs exhibit full 4-way strict separation** $\alpha < \vartheta < \chi_f(\overline{G}) < \chi(\overline{G})$ (so $\overline{\mathcal{G}_p} \to KG(n,k)$ requires $n/k \ge \chi_f(\overline{G}) \notin \mathbb{Z}$!):

| Graph | $(V, E)$ | Coloring Sandwich | Independence Sandwich ($\alpha \le \vartheta \le \overline{\chi}_f \le \overline{\chi}$) | Induced $C_5$ | Regime |
|---|---:|---|---|---:|---|
| $\mathcal{G}_5(3,1)$ | `(5, 5)` | `2 = 2.00000 = 2/1 = 2` | `3 = 3.00000 = 3/1 = 3` | NO | Bipartite (perfect) |
| $\mathcal{G}_7(3,1)$ | `(7, 10)` | `3 = 3.00000 = 3/1 = 3` | `3 = 3.00000 = 3/1 = 3` | NO | Perfect |
| $\mathcal{G}_{11}(3,1) \cong \mathcal{G}_{11}(5,1)$ | `(11, 18)` | `3 = 3.00000 = 3/1 = 3` | `5 = 5.00000 = 5/1 = 5` | **YES** | Non-perfect, collapsed |
| **$\mathcal{G}_{13}(3,1)$** | `(13, 22)` | `3 = 3.00000 = 3/1 = 3` | **`5 < 5.23607 (3+\sqrt{5}) < 11/2 < 6`** | **YES** | **4-WAY STRICT!** |
| **$\mathcal{G}_{17}(3,1) \cong \mathcal{G}_{17}(7,1)$** | `(17, 30)` | `3 = 3.00000 = 3/1 = 3` | **`7 < 7.22691 < 15/2 < 8`** | **YES** | **4-WAY STRICT!** |
| $\mathcal{G}_{19}(3,1)$ / $\mathcal{G}_{23}(3,1)$ | `(19,34)/(23,42)` | `3 = 3.00000 = 3/1 = 3` | `7=7=7=7` / `10=10=10=10` | **YES** | Non-perfect, collapsed |
| **$\mathcal{G}_{17}(5,1)$** | `(17, 30)` | `3 = 3.00000 = 3/1 = 3` | **`7 < 7.10680 < 15/2 < 8`** | **YES** | **4-WAY STRICT!** |
| **$\mathcal{G}_{23}(5,1)$** | `(23, 42)` | `3 = 3.00000 = 3/1 = 3` | **`10 = 10.00000 < 21/2 < 11`** | **YES** | $\alpha=\vartheta < \overline{\chi}_f < \overline{\chi}$ |
| **$\mathcal{G}_{13}(7,1)$** | `(13, 22)` | `3 = 3.00000 = 3/1 = 3` | **`5 < 5.43630 < 23/4 (5.75) < 6`** | **YES** | **4-WAY STRICT (den=4)!** |
| **$\mathcal{G}_{19}(7,1)$** | `(19, 34)` | `3 = 3.00000 = 3/1 = 3` | **`7 < 7.77405 < 17/2 < 9`** | **YES** | **4-WAY STRICT ($\Delta=2$)!** |
| $S_7^{(1,2)}(3,1)$ / $S_{13}^{(1,2)}(3,1)$ | `(7,8)/(13,22)` | `3 = 3.00000 = 3/1 = 3` | `3 < 1+\sqrt{5} < 7/2 < 4` / `5 < 2+\vartheta(C_7) < 11/2 < 6` | **YES** | **4-WAY STRICT!** |

---

## Part 3 — Combinatorial Discrepancy, Beck–Fiala, LSV Determinant Lower Bound, $(0,k,2)$-Nets, & 512-Bit Walk AP Discrepancy (`p3_combinatorial_discrepancy_beck_fiala.c`)

### 3.1 Modular Trajectory-Window Discrepancy & Refutation of Separability (`[P]`+`[C]`+`[R]`)

**Proposition 318.5 (3-Uniform Discrepancy–Property B Identity & Affine Blindness, `[P]`+`[R]`):**
1. For any 3-uniform hypergraph $\mathcal{H}_3$, every $\chi \in \{\pm 1\}^n$ has edge sums in $\{\pm 1, \pm 3\}$, so **$\operatorname{disc}(\mathcal{H}_3) = 1 \iff \mathcal{H}_3$ has Property B**, with identical optimal-coloring count (`#opt == #2-col`: verified `0` discrepancies across all $p=7..17$: `28, 60, 66, 238` for `3x+1`; `60, 270, 182` for `5x+1`!).
2. **Sharp Refutation `[R]`:** Across all non-degenerate modular window set systems $\mathcal{F}_{\mathrm{mod}}^{(1)}(p, L)$ ($L \in \{3,4,5\}$, $t \le L$) and $\mathcal{F}_{\mathrm{mod}}^{(0,1)}(p, 3)$ ($t \le 6$) for $p \in \{7,11,13,17,19\}$ and all 5 maps, **exact discrepancy collapses identically to $\operatorname{disc} = \mathbf{1}$** (sole exception: degenerate $7 \mid q$, `7x+1, p=7, T01` with $\operatorname{disc}=2$), staying **`5x–11x` below Beck–Fiala $2t-1$** (actual Beck–Fiala iterative LP rounding outputs `3` for $L=3$, `4` for $L=4$, `5` for $L=5$ — `0` violations of $2t-1$). By affine conjugacy $x \mapsto dx \bmod p$, **`3x+1`, `3x-1`, and `3x+5` ($p \neq 5$) have 100% identical $\operatorname{disc}, \operatorname{herdisc}, \operatorname{detlb}, \#\mathrm{opt}$ (`0` differences)** — refuting any modular-discrepancy separation of `3x+1` from `3x-1` or `3x+5`.

| Set System ($\mathcal{F}_{\mathrm{mod}}$) | $(m, t)$ | Exact $\operatorname{disc}$ | Beck–Fiala | $2t-1$ | $\operatorname{herdisc}$ | LSV $\operatorname{detlb}$ | $\sigma_{\max}$ | `#opt` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1, p=7, L=3, T1 / T01` | `(7,3) / (10,4)` | **`1` / `1`** | `3 / 3` | `5 / 7` | `2 / 2` | `0.630 / 0.658` | `3.00 / 3.39` | `40 / 28` |
| `3x+1, p=11, L=3, T1 / T01` | `(11,3) / (21,6)` | **`1` / `1`** | `3 / 3` | `5 / 11` | `2 / 2` | `0.553 / 0.648` | `3.00 / 4.06` | `244 / 60` |
| `3x+1, p=13, L=3, T1 / T01` | `(13,3) / (25,6)` | **`1` / `1`** | `3 / 3` | `5 / 11` | `—` | `0.658 / 0.660` | `3.00 / 4.12` | `432 / 66` |
| `3x+1, p=17, L=3, T1 / T01` | `(17,3) / (34,6)` | **`1` / `1`** | `3 / 3` | `5 / 11` | `—` | `0.536 / 0.640` | `3.00 / 4.19` | `4,412 / 238` |
| `3x+1, p=11, L=4 / L=5, T1` | `(11,4) / (11,5)` | **`1` / `1`** | `4 / 5` | `7 / 9` | `—` | `0.585 / 0.630` | `4.00 / 5.00` | `4 / 244` |
| `5x+1, p=17, L=3, T01` | `(33,6)` | **`1`** | `3` | `11` | `—` | `0.660` | `4.14` | `182` |
| `7x+1, p=7, L=3, T01` (deg.) | `(10,8)` | **`2`** | `3` | `15` | `2` | `0.630` | `3.13` | `72` |
| Rand 3-unif `p=11 / p=13` (`50x`) | `(22,~6)/(26,~6)` | `1.24 / 1.32` (max `3`) | `3.00 / 3.00` | `~11` | `—` | `—` | `—` | `—` |

### 3.2 Zero-Discrepancy Bit-Planes & Exact $(0,k,2)$-Net Theorem for Bit-Reversed Terras Permutations (`[P]`+`[C]`)

**Theorem 318.6 (Zero-Discrepancy Terras Bit-Planes & Exact $(0,k,2)$-Net Theorem, `[P]`):**
1. **Bit-Plane Zero Discrepancy:** Because $Q_k^{(q,d)}$ bijects $\{0,\dots,2^k-1\}$, the columns of its $k \times 2^k$ bit-plane incidence matrix $A_{\mathrm{bit}}(Q_k)$ are a permutation of $\{0,1\}^k$. Hence for **every** $k \ge 2$ and **every** odd $(q,d)$, the explicit Thue–Morse coloring $\chi(x) = (-1)^{s_2(Q_k(x))}$ cancels every bit-plane identically: **$\operatorname{disc}(A_{\mathrm{bit}}(Q_k^{(q,d)})) = 0$** (`0` errors $k=2..4$; exact `#opt = 4, 16, 556`; exact $\operatorname{herdisc} = 1$ at $k=2$ [totally unimodular], $\operatorname{herdisc} = 2$ at $k=3$ [LSV $\operatorname{detlb} = \frac{1}{2}2^{1/3} = 0.6300$]; LSV at $k=4$: $\frac{1}{2}3^{1/4} = 0.6580$ — 100% invariant across all odd $(q,d)$!).
2. **Exact $(0,k,2)$-Net Theorem:** For **EVERY** odd $(q,d)$ and **EVERY** $k \ge 1$, the 2D point set
$$P_k^{(q,d)} := \left\{ \left(\frac{x}{2^k},\; \frac{\operatorname{rev}_k(Q_k^{(q,d)}(x))}{2^k}\right) : 0 \le x < 2^k \right\} \subset [0, 1)^2$$
is an **exact digital $(0,k,2)$-net in base $2$**: every elementary dyadic rectangle $[j 2^{k-r}, (j+1)2^{k-r}) \times [u 2^r, (u+1)2^r)$ ($0 \le r \le k$) contains **EXACTLY $1$ point**. *Proof:* $x$ in the horizontal strip fixes $\lfloor x/2^{k-r} \rfloor = j$ (top $r$ bits), while $\operatorname{rev}_k(Q_k(x))$ in the vertical strip fixes $Q_k(x) \bmod 2^{k-r} = \operatorname{rev}_{k-r}(u)$ (bottom $k-r$ bits of $Q_k(x)$); since $x \bmod 2^{k-r} \mapsto Q_k(x) \bmod 2^{k-r}$ is a bijection, this uniquely determines $x \bmod 2^{k-r}$ and hence a unique $x \in \{0,\dots,2^k-1\}$. $\square$

| $k$ | $N=2^k$ | Raw $N D_N^*(Q_k)$: `3x+1` / `3x-1` / `5x+1` | **Bit-Rev $N D_N^*(\operatorname{rev}_k \circ Q_k)$: `3x+1` / `5x+1`** | van der Corput | Random Perm (50) | $(0,k,2)$-Net Errors (5 maps) |
|---:|---:|---|---|---:|---:|---:|
| `3` | `8` | `1.500` / `1.250` / `1.000` | **`1.125` / `0.875`** | `1.125` | `1.290` | **`0`** |
| `4` | `16` | `3.000` / `2.500` / `2.250` | **`1.312` / `1.188`** | `1.438` | `2.135` | **`0`** |
| `5` | `32` | `4.000` / `3.750` / `3.500` | **`1.719` / `1.531`** | `1.781` | `3.062` | **`0`** |
| `6` | `64` | `7.750` / `7.312` / `3.500` | **`2.016` / `1.828`** | `2.109` | `4.567` | **`0`** |
| `7` | `128` | `11.617` / `11.172` / `6.031` | **`2.367` / `2.117`** | `2.445` | `6.545` | **`0`** |
| `8` | `256` | `19.781` / `19.336` / `9.582` | **`2.691` / `2.418`** | `2.777` | `9.459` | **`0`** |

- **Striking Low-Discrepancy Discovery (`[C]`):** Both bit-reversed Collatz nets (`rev 3x+1`: `2.691`, `rev 5x+1`: `2.418` at $N=256$) **strictly beat the classical van der Corput net (`2.777`) at EVERY $k = 4..8$**, beating random permutations by `3.5x–3.9x` and raw $Q_8(3x+1)$ (`19.781`, inflated by near-monotone blocks) by **`7.4x`**!

### 3.3 Exact 512-Bit Walk AP & Dyadic-Prefix Discrepancy (`200` Walks, $N \in \{64, 128, 256\}$, `[P]`+`[C]`)

**Proposition 318.7 (Exact Mod-3 / Valuation-Parity Drift Identity, `[P]`+`[C]`):** Along any $3x+d$ Syracuse orbit ($3 \nmid d$), $x_{t+1} = (3x_t+d)/2^{a_t} \equiv d \cdot (-1)^{a_t} \pmod 3$, so the mod-3 sign $\rho_{t+1} = (\frac{x_{t+1}}{3})$ satisfies $\rho_{t+1} = (\frac{d}{3}) \sigma_t$ identically (`0` errors across `153,600` 512-bit steps!). Under $\mathrm{Geom}(1/2)$ valuations, $\mathbb{E}[\sigma_t] = \sum_{a \ge 1} (-1)^a 2^{-a} = \mathbf{-1/3}$, forcing linear $\Theta(N/3)$ AP discrepancy on BOTH $\sigma_t = (-1)^{a_t}$ and $\rho_t$ (`-1/3` for `3x+1`, `+1/3` for `3x-1, 3x+5`; zero mean on `5x+1`). In contrast, the exact zero-mean step-direction stream $\tau_t = \mathbf{1}[a_t=1]-\mathbf{1}[a_t\ge 2]$ matches Haar random walks cleanly across all scales (far above Roth's $N^{1/4}$, with prefix discrepancy matching Brownian $\sqrt{\pi/2}\sqrt{N} = 10.03, 14.18, 20.05$):

| Ensemble (`200` walks) | $N=64$: $\mathbb{E}[\rho]$ / `AP(sig)` / `AP(tau)` / `Pref` | $N=128$: $\mathbb{E}[\rho]$ / `AP(sig)` / `AP(tau)` / `Pref` | $N=256$: $\mathbb{E}[\rho]$ / `AP(sig)` / `AP(tau)` / `Pref` | Roth $N^{1/4}$ (`64/128/256`) |
|---|---|---|---|---|
| `3x+1` | `-0.339` / `23.71` / `12.60` / `9.86` | `-0.329` / `44.22` / `18.30` / `14.05` | `-0.333` / `87.03` / `25.93` / `19.75` | `2.83 / 3.36 / 4.00` |
| `3x-1` | `+0.336` / `23.43` / `12.21` / `9.14` | `+0.332` / `44.27` / `17.66` / `13.48` | `+0.333` / `87.10` / `24.75` / `18.98` | `2.83 / 3.36 / 4.00` |
| `3x+5` | `+0.336` / `23.38` / `12.22` / `9.38` | `+0.337` / `44.92` / `17.73` / `13.22` | `+0.332` / `87.03` / `25.73` / `19.32` | `2.83 / 3.36 / 4.00` |
| `5x+1` | `-0.001` / `23.48` / `12.69` / `9.91` | `+0.001` / `44.97` / `17.82` / `13.80` | `+0.003` / `88.14` / `25.82` / `19.46` | `2.83 / 3.36 / 4.00` |
| `HaarRW` | `-0.335` / `23.41` / `12.59` / `9.77` | `-0.341` / `45.53` / `17.77` / `13.71` | `-0.336` / `87.86` / `25.11` / `18.97` | `2.83 / 3.36 / 4.00` |

---

## Part 4 — Complete `404` (`3x ± d`) + `3` (`5x+1`) Real-Cycle Atlas & Honest Barrier (`p4_404_cycles_hypergraphs_disc.c`)

Exact canonical benchmark recovery verified: **`404` primitive $3x \pm d$ cycles** ($1 \le |d| \le 299$, $\gcd(d,6)=1$, $x_{\min} < 200{,}000$; `5,943` odd nodes, $\max K = 89$, $\max x = 2{,}277{,}097$) + **`3` primitive `5x+1` cycles** (`{1,3}, {13,33,83}, {17,43,27}`).

1. **Refutation & Closed-Form Theorem for Cyclic $\mathcal{H}_3(C_K)$ (`[P]`+`[C]`+`[R]`):** Contrary to the folklore intuition that odd $K=3$ breaks Property B (as in the 2-uniform graph $C_3$), the 3-uniform consecutive-triple hypergraph $\mathcal{H}_3(C_K)$ is **2-colorable for EVERY $K \ge 3$** (`0` exceptions; alternating `0,1,0,1,...` caps monochromatic runs at `2` even for odd $K$!). Transfer-matrix eigenvalues $\{\varphi, -\varphi^{-1}, e^{\pm 2\pi i/3}\}$ yield the exact count $c(\mathcal{H}_3(C_K)) = L_K + 2\cos(2\pi K/3)$ (`6, 6, 10, 20, 28, 46, 78, 122, ...`), certified with **`0` errors** against brute-force $2^K$ enumeration for all $K = 3..16$.
2. **Cycle Bit-Plane Hypergraph $\mathcal{H}_{\mathrm{bit}}(C)$ (`[C]`):** Across all `326/407` cycles with $K \le 20$ (exact Gray-code disc & exact SAT Property B; max Beck–Fiala bit-plane degree $t = 14$ across all `407` cycles):
   - **Property B:** `311/326` (`95.4%`) 2-colorable on $\mathcal{H}_{\mathrm{bit}}^{\ge 2}(C)$ (`15` failures solely from 2-element odd-cycle bit-planes); **`292/292` (`100.0%`)** 2-colorable on $\mathcal{H}_{\mathrm{bit}}^{\ge 3}(C)$!
   - **Exact Discrepancy:** **$\operatorname{disc}(\mathcal{H}_{\mathrm{bit}}(C)) \in \{1, 2\}$ for 100% (`326/326`)** (`d=1: 236`, `d=2: 90`, `d \ge 3: 0`; mean `1.276` vs matched-row-weight random `1.217`; max `2` e.g. `3x+13, K=5, x_min=259`).
3. **Octave-Overlap Graph $G_{\mathrm{oct}}(C)$ & Modular Schreier-Induced Subgraph $\mathcal{G}_p[C]$ (`[P]`+`[C]`):**
   - **Theorem (`[P]`):** $G_{\mathrm{oct}}(C)$ ($i \sim j \iff |\log_2 x_i - \log_2 x_j| < 1$) is a unit-interval graph $\implies$ **chordal & perfect**, forcing exact Lovász collapse across all `407` cycles (`0/326` errors on $K \le 20$ via exact DSATUR + HRVW SDP, `max_gap = 3.00e-06`; extremals `max omega=chi=25` at `3x+139, K=74`, `max alpha=chibar=11` at `3x+107, K=53`). Moreover, every $a_t=1$ step with $x_t > |d|$ on `3x ± d` satisfies $1 < x_{t+1}/x_t < 2$, certifying **`2,650 / 2,650` (`0` errors)** as edges of $G_{\mathrm{oct}}(C)$.
   - **Modular Induced Subgraph $\mathcal{G}_p[C]$ Strict Gaps (`[C]`):** On `p=5` (`335` cycles) and `p=7` (`348` cycles), **`0`** strict gaps exist (both $\mathcal{G}_5, \mathcal{G}_7$ are perfect!). On `p=11` (`381` cycles): **`15`** have $\chi > \omega$ (induced $C_5$ missing the universal triangle!) and **`13`** have $\overline{\chi} > \alpha$ (max $\vartheta - \alpha = \sqrt{5}-2 = 0.2361$ at `3x+271, K=20`). On `p=13` (`380` cycles): **`31`** have $\chi > \omega$ and **`60`** have $\overline{\chi} > \alpha$ (max $\vartheta - \alpha = 0.2361$ at `3x+265, K=24`).
4. **Gate-0 Calibration of Stage 1 Karp Hitting Sets (`404` `3x ± d` Cycles, `[C]`):**
   - `QNR_5^c` ($\mu^*=4$, `40.0%` killed): `0/84` (`d<0`), `0/248` (`d>0`), **`0` violations**.
   - `QR_7^c` ($\mu^*=2$, `42.9%` killed): `0/79` (`d<0`), `0/266` (`d>0`), **`0` violations**.
   - **`H*_11 = {3,6,10}` ($\mu^*=7/4$, `72.7%` killed):** **`0/87` (`d<0`)**, `17/291` (`d>0`) — ALL 17 have $x_{\min}/d \le 1.8936 < 2.7504$, **`0` violations**!
   - **`H*_13 = {2,4,8,12}` ($\mu^*=2$, `69.2%` killed):** **`0/93` (`d<0`)**, `13/284` (`d>0`) — ALL 13 have $x_{\min}/d \le 0.7143 < 1.0000$, **`0` violations**!
5. **Cycle AP Discrepancy (`198` cycles with $K \ge 10$, `[C]`):** Mean `AP(tau) = 7.374` vs matched-$(K,S)$-multiset random permutations `7.032`; mean `AP(sig) = 10.712` vs `10.638` — indistinguishable from random multiset orderings.

---

## Honest Epistemic Barrier (`[H]`) — Sealing Continent 318 (Test 345)

1. **Exact Positive Yield (`[P]`+`[C]`):** Continent 318 delivers four genuine exact theorems: (a) **Zero-Float Modular Karp Hitting-Set Kills** up to `72.73%` residue density (`{3,6,10} mod 11`, verified with `0` violations across all `404` real cycles), (b) **Exact Lovász Sandwich Dichotomy** (perfect Terras collapse + sign-flip complementation vs Schreier coloring collapse + 4-way strict independence separation + new isomorphism $\mathcal{G}_{17}(3,1) \cong \mathcal{G}_{17}(7,1)$), (c) **Exact $(0,k,2)$-Net Theorem** showing $\operatorname{rev}_k \circ Q_k^{(q,d)}$ beats van der Corput in 2D star discrepancy, and (d) exact Property B / Lucas / zero-discrepancy bit-plane laws.
2. **Why No Global `3x+1` Cycle/Divergence Elimination Filter Survives (`[H]`):**
   - **Affine Sign-Flip Blindness:** Every modular hypergraph $\mathcal{H}_r^{\mathrm{Ter}}(p; q, d)$, Schreier graph $\mathcal{G}_p(q, d)$, and modular window set system $\mathcal{F}_{\mathrm{mod}}(p; q, d)$ is **isomorphic** across `3x+1`, `3x-1`, and `3x+5` ($p \nmid d$). Any purely modular hypergraph, Lovász $\vartheta$, Kneser, or discrepancy obstruction would simultaneously forbid the real cycles of `3x-1` (`{5,7}`, `{17,...}`) and fail Gate-0.
   - **Universal Hitting-Set Barrier:** While Karp minimum cycle mean unconditionally kills up to `72.7%` of $\mathbb{Z}/11\mathbb{Z}$, the residual hitting set $H^*_p$ ALWAYS contains the weight-1 fixed point $-d/(q-2) \bmod p$ (and every $a=1$ cycle), so modular 2-colorings can kill at most *one* color class, never both; excluding visits to $H^*_p$ along global orbits is equivalent to controlling global modular equidistribution.
   - **Haar Random-Walk Indistinguishability:** Bit-plane discrepancies (`1.276` vs `1.217`), octave-overlap graphs (universal unit-interval perfection), and zero-mean cycle/walk AP discrepancies (`25.93` vs `25.11`; `7.374` vs `7.032`) all match matched random baselines.
   - **Verdict for Elimination Filter Test 345 (Continent 318):** **CLOSED (`100%` mapped; `0` surviving Gate-0 global elimination filters; `4` sharp `[P]` structural theorems + `4` `[R]` refutations certified with `0` errors in `4.93s`).**

---

## Replay Verification Manifest (`[C]`)

| Stage | Script | Verified Claims & Invariants | Result |
|---:|---|---|---|
| **1** | `p1_hypergraph_property_b.c` | Exact affine iso (`0` errs), exact Property B / `#2-col` / $\omega_3$ / cores on $\mathcal{H}_3^{\mathrm{Ter}}, \mathcal{H}_3^{\mathrm{pure}}, \mathcal{H}_4^{\mathrm{Ter}}, \mathcal{H}_3^{\mathrm{Syr},A}$ ($p=5..23$), Moser–Tardos LLL ($p=29..101$), $Q_k$ 2-group order ($k=1..8$), zero-float Karp hitting sets (`72.73%` at $p=11$) | **PASS (`EXIT 0`)** |
| **2** | `p2_lovasz_theta_kneser_sandwich.c` | Calibration ($C_5, C_7, KG(5,2), KG(6,2), KG(7,2)$), exact `__int128` rational $\chi_f, \overline{\chi}_f$, certified HRVW-SDP $\vartheta, \overline{\vartheta}$, Terras perfect collapse + sign-flip complementation (`0` errs), Schreier coloring collapse + 4-way strict independence gaps + $\mathcal{G}_{17}(3,1)\cong\mathcal{G}_{17}(7,1)$ | **PASS (`EXIT 0`)** |
| **3** | `p3_combinatorial_discrepancy_beck_fiala.c` | Exact Gray-code $\operatorname{disc}$ (`0` affine errs, `0` mismatch with Stage 1 `#2-col`), Beck–Fiala rounding (`0` $2t-1$ viols), LSV $\operatorname{detlb}$, Thue–Morse zero-disc bit-planes (`0` errs), exact $(0,k,2)$-net theorem (`0` box errs $k=3..8 \times 5$ maps; beats van der Corput), 200 × 512-bit walk AP/prefix disc (`0` mod-3 identity errs) | **PASS (`EXIT 0`)** |
| **4** | `p4_404_cycles_hypergraphs_disc.c` | Canonical `404` `3x ± d` (`5,943` nodes, $\max K=89$, $\max x=2{,}277{,}097$) + `3` `5x+1` cycles, exact Lucas $c(\mathcal{H}_3(C_K))$ (`0` errs $K=3..16$), bit-plane Prop B & exact $\operatorname{disc} \in \{1,2\}$ ($K \le 20$), `G_oct` perfection (`0/326` errs, `2,650/2,650` $a_t=1$ edges), $\mathcal{G}_p[C]$ gaps, Gate-0 Karp hitting-set check (`0` viols), cycle AP disc | **PASS (`EXIT 0`)** |
| **All** | `replay.sh` | Clean `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` + `(ulimit -v 240000 && timeout 12s ...)` | **PASS (`EXIT 0`, `4.93s`)** |
