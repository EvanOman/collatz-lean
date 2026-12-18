# Wave 158B — Continent 299 (Test 326) & MILESTONE CONTINENT 300 *(Tricentennial Continent Milestone, Test 327)*: Costas Arrays / Golay Merit Factor / Circulant Hadamard & Iwasawa Theory / Kubota–Leopoldt $p$-Adic $L$-Functions / Witt Vectors $W(\mathbb{F}_p)$ / Wieferich Invariance

> **Wave Status:** **300 CONTINENTS TRICENTENNIAL MILESTONE** — Stage-1 Fast-Kill, Exact Proofs & Independent Zero-Float Replay Verification (`0` LOC Lean per `docs/METHODOLOGY.md`; Candidate Dossier `#116` queued for Stage-2 cross-model refereeing).
> - **Part I — Continent 299 (`Elimination Filter Test 326`):** Universal Terras Costas classification ($Q_k^{(q,d)}$ is Costas iff $k=1$, refuting $k=2$), coherence-doubling global radar sidelobe $S_{\max}(Q_k)=\Theta(n)$ (`5x+1` `9/16 n` doubles `3x\pm d` `9/32 n`) & lag-$h$ divisibility ($d\mid h$), **Exact Multiplicative Costas Wall on `3x+d`** ($N\le 7$ orbits, $K\le 6$ cycles — `0/40.35M` at $N=10$, `0/271` real cycles for $K\ge 7$, while `5x+1` breaks to $N=9$), exact Golay merit factor collapse (`121.5` uncompressed `3x+1`, `24` `5x+1` up/down) + complete realization of all 7 Barker lengths $N\in\{2,3,4,5,7,11,13\}$ on `3x+1` (smallest $N=13$: `x0=7,743`, $F=14.0833$), exact depth-1 nonlinearity $\mathrm{NL}(s_1)=2^{k-2}-1$, `13/24` $K=4$ real cycles as $4\times 4$ Circulant Hadamard matrices (`0/346` for $K>4$), & Paley conference-matrix collapse ($\mu_{\mathrm{norm}}=1.0000$ for all $p\ge 7$). Independently replay-verified (`EXIT 0`, `9.4 s`).
> - **Part II — MILESTONE CONTINENT 300 (`Elimination Filter Test 327` — Tricentennial Continent Milestone):** $W(\mathbb{F}_3)$ balanced-ternary zero-carry Verschiebung shift laws (`0/500k` errors), exact Witt–Fermat equivalence $w_1(x)\equiv -x q_p(x)\pmod p$ (`0/495,359` errors), Teichmüller fixed-point & mod-24 tangent-line dichotomy (`512` exact zero-float Karp automata, `0` $\Phi$-violations: `12/77` kills on `3x+1`, bilateral `q_p` at `p=3,7`, Teichmüller-unlocked bilateral `w_1` at `p=11`, unique Mirimanoff `p=11` drop on `5x+1`), exact $\mathbb{Z}/p^4\mathbb{Z}$ Seidel–Mahler Kubota–Leopoldt engine Hensel-lifting all **`7` canonical irregular Iwasawa zeros $s_0\in\mathbb{Z}_p$** (`37, 59, 67, 101, 103, 157_{62}, 157_{110}`, $\mu=0,\lambda=1$, **`83/84` Iwasawa-attraction kills** incl. strict `C300 > C268` upgrade on `3x+5 (37,32)` + `19/30` Kubota–Leopoldt unit-residue kills with `5` bilateral QR/QNR kills vs `0/10` on `3x-1`), Collatz Fermat-quotient cocycle (`0/27.8M+` errors) with **Wieferich `p=1093, 3511` entropy collapse `2.000 -> 0.000000` bits** & `100.00%` (`402/402`, `405/405`) cycle telescoping, & `38` Level-1 Iwasawa-zero hits across all `404` real cycles. Independently replay-verified (`EXIT 0`, `10.10 s`).

---

## PART I — Continent 299 (Elimination Filter Test 326)

# Wave 158B-A — Continent 299 (Elimination Filter Test 326)
## Combinatorial Design Theory & Signal-Processing Extremality of Collatz Permutations & Cycles: Costas Arrays & Radar Ambiguity Sidelobes, Golay Merit Factor & Barker Sequences, & Circulant Hadamard / Conference-Matrix Orthogonality

**Domain Status:** 100% Virgin Continent (`0` prior entries across the 298-continent corpus for `costas array`, `hadamard matrix`, `conference matrix`, `merit factor`, `barker`, `golay`).  
**Epistemic Tags:** `[P]` Rigorously proved theorem (with exact arithmetic certification) · `[C]` Exact computational certification · `[R]` Cited external literature result · `[H]` Honest epistemic barrier.  
**Reproducibility:** Four standalone C11 programs (`p1_costas_arrays.c`, `p2_golay_merit_barker.c`, `p3_hadamard_conference.c`, `p4_404_cycles_design.c`) compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and verified end-to-end via `replay.sh` under `(ulimit -v 240000 && timeout 12s ...)` with exit code `0` (`9.4 s` total wall time).

---

## Executive Summary & Headline Results

| # | Result | Tag | Key Quantitative / Structural Finding |
|---|---|---|---|
| **T1** | **Universal Terras Costas Classification** | `[P]+[C]` | For **every** odd $q, d \in \mathbb{Z}$, $Q_k^{(q,d)}$ is a Costas array **iff $k = 1$**. Already at $k=2$, $Q_2 \in \{[0,1,2,3], [0,3,2,1]\}$ ($\mathrm{Coll} \in \{4,1\}$); for all $k \ge 3$, 2-adic isometry forces $S_{\max}(Q_k) \ge n/4$ at lag $h=n/2$. |
| **T2** | **Coherence-Doubling Global Sidelobe & Lag-$h$ Divisibility Dichotomy** | `[P]+[C]` | Global sidelobe $S_{\max}(Q_k) = \Theta(n)$ on all 4 maps, but **`5x+1` doubles `3x±d`** ($\sim \frac{9}{16}n$ vs. $\sim \frac{9}{32}n$ at $h=n/4$, driven by $5 \equiv 1 \pmod 4$ phase coherence vs. $3^w \equiv (-1)^w \pmod 4$ splitting). At lag $h$, positive-density coalescence requires **$d \mid h$**: `3x+1`/`3x-1` exhibit an infinite dyadic lag-1 tower $m_1(\mp(2^{r-1}-1)) \ge n/2^r$ ($S_1 = n/8$), whereas **`3x+5` has $S_1/n \to 0$** (refuting universal lag-1 explosion) and shifts its $n/8$ tower to $h = 5$, while **`5x+1` has $S_1/n \to 0$** because $5$ is not a Mersenne prime ($2^a - 2^b \neq 5$). |
| **T3** | **Multiplicative Costas Wall on $3x+d$ Orbits ($N \le 7$) & Cycles ($K \le 6$)** | `[P]+[C]` | In the multiplicative limit $L_t = t\log_2 3 - \sum_{i<t} a_i$, exact Costas Haar measures are $1/2, 7/16, 5/32, 5/128, 1/512$ for $N=3..7$ and **identically `0` over all $\mathbb{Z}_{\ge 1}^{N-1}$ for $N = 8, 9, 10$**. At $N=7$, only **two** Costas templates exist, neither closable into a $K=7$ cycle ($\log_2(x_0/x_6) \ge 1.490 > \log_2(3/2)$). Confirmed across `100,000` odd seeds per map (`0` hits at $N \ge 8$ on `3x+1`, `3x-1`, `3x+5`; whereas **`5x+1` breaks the wall** to $N = 9$ via its two upward step sizes $a_t \in \{1, 2\}$) and across all `404` real `3x+d` cycles (max Costas cycle length $K = 6$, `0/271` for $K \ge 7$). |
| **T4** | **Golay Merit-Factor Collapse & Exact Finite-$N$ Law** | `[P]+[C]` | Any ergodic $\{\pm 1\}$ stream with mean $\mu \neq 0$ satisfies $N \cdot F_{\mathrm{aper}}(N) \to \frac{3}{2\mu^4}$ and $N \cdot F_{\mathrm{per}}(N) \to \frac{1}{\mu^4}$. Uncompressed `3x+1` parity ($\mu = -1/3$, `(1,1)` forbidden) collapses as $F_{\mathrm{aper}}(N) \sim \frac{243}{2N} = \frac{121.5}{N}$ (verified to $0.16\%$ slope match up to $N=2048$). Compressed $s_t$ ($a_t=1$ vs. $\ge 2$) stays $F \approx 1.00$ on all 4 maps, while true up/down $u_t$ on `5x+1` ($\mu = +1/2$) collapses as $\mathbb{E}[1/F(N)] = \frac{N}{24} + \frac{17}{16} - \frac{13}{12N}$ ($F(256) = 0.0839$ vs. theory $0.0853$). |
| **T5** | **Complete Barker Realization & Turyn–Storer Ceiling** | `[P]+[C]+[R]` | Every length-$N$ compressed sign pattern has exact 2-adic Haar measure $2^{-N}$ on `3x+1`, realizing **all 7 Barker lengths** $N \in \{2,3,4,5,7,11,13\}$ on infinitely many orbits; exact smallest distinct odd seeds certified (`N=13`: `x_0 = 7743`, $F = 14.0833$). By Turyn–Storer `[R: 1961]`, no odd $N > 13$ Barker prefix or cycle exists on any map. |
| **T6** | **Circulant Hadamard Classification, Walsh Depth Mixing, & Paley Collapse** | `[P]+[C]+[R]` | Exhaustive $n=16$ certification confirms `0 / 65,536` Circulant Hadamard matrices (Turyn 1965); `3x+1` windows match random $\eta(\mathbf{s})$ across $n=4..24$. For $K=4$ `3x+d` cycles, $\eta = 1 \iff u \in \{1, 3\}$, and $u=1$ forces $S \ge 7 \implies d > 0$ (`13 / 24` in the 404 corpus: `2` $u=3,d>0$; `2` $u=3,d<0$; `9` $u=1,d>0$; `0` $u=1,d<0$). Collatz–Walsh $M_k$ is an exact Hadamard matrix (`0` errors, $k=2..8$). Depth-1 Syracuse nonlinearity satisfies **exact $\mathrm{NL}(s_1) = 2^{k-2}-1$** (`15, 63, 255` at $k=6,8,10$) and mixes by $r=5$ to random-Boolean kurtosis $3.08$, whereas Terras $b_r$ is trapped in `nnz(W) = 2^r` with $\mu = 1.0000$. Syracuse 4-to-1 preimage collisions $T_{\mathrm{odd}}(4x+1)=T_{\mathrm{odd}}(x)$ force $\mu_{\mathrm{norm}}(C_p^{\mathrm{Col}}) = 1.0000$ for all primes $p \ge 7$ and shatter Paley's flat spectrum (`1.00` $\to$ `2.84×10^6` spread at $p=41$). |

---

## Part 1: Costas Arrays, Difference-Triangle Collisions, & Radar Ambiguity Sidelobes (`p1_costas_arrays.c`)

For a permutation $\pi \in S_n$, define lag-$h$ difference multiplicities $m_h(d) = |\{0 \le i < n-h : \pi(i+h) - \pi(i) = d\}|$, total difference-triangle collisions $\mathrm{Coll}(\pi) = \sum_{h=1}^{n-1}\sum_d \binom{m_h(d)}{2}$, lag-1 max sidelobe $S_1(\pi) = \max_d m_1(d)$, and global max radar ambiguity sidelobe $S_{\max}(\pi) = \max_{h,d} m_h(d)$. A permutation is a **Costas array** iff $\mathrm{Coll}(\pi) = 0 \iff S_{\max}(\pi) = 1$.

For odd $q \ge 3$ and odd $d$, let $T_{q,d}(x) = x/2$ ($x$ even), $(qx+d)/2$ ($x$ odd), and define the **Terras bijection** $Q_k^{(q,d)}: \mathbb{Z}/2^k\mathbb{Z} \to \mathbb{Z}/2^k\mathbb{Z}$ by $Q_k^{(q,d)}(x) = \sum_{j=0}^{k-1} (T_{q,d}^j(x) \bmod 2)\,2^j$.

### Theorem 1.1 (Exact Costas Classification of $Q_k^{(q,d)}$ & Universal 2-adic Sidelobe Lower Bound) `[P]`
*For **every** pair of odd integers $(q, d)$, the Terras bijection $Q_k^{(q,d)}$ is a Costas array **if and only if $k = 1$**. Moreover, for every $k \ge 3$ ($n = 2^k$),*
$$S_{\max}\bigl(Q_k^{(q,d)}\bigr) \ge 2^{k-2} = \frac{n}{4}, \qquad \mathrm{Coll}\bigl(Q_k^{(q,d)}\bigr) \ge 2\binom{2^{k-2}}{2}.$$

**Proof.**
1. *$k = 1$ ($n = 2$):* $Q_1^{(q,d)} = [0, 1]$, which has $\mathrm{Coll} = 0$, $S_{\max} = 1$ (Costas).
2. *$k = 2$ ($n = 4$):* For any odd $q, d$: $T(0)=0 \implies Q_2(0)=0$, $T(2)=1 \implies Q_2(2)=2$, and $T(1)=(q+d)/2$.
   - If $q+d \equiv 0 \pmod 4$, $T(1)$ is even $\implies Q_2(1)=1$, and by bijectivity $Q_2(3)=3$, giving $Q_2 = [0,1,2,3]$ with lag-1 diffs $(+1,+1,+1)$ and $\mathrm{Coll} = 4 > 0$.
   - If $q+d \equiv 2 \pmod 4$, $T(1)$ is odd $\implies Q_2(1)=3$ and $Q_2(3)=1$, giving $Q_2 = [0,3,2,1]$ with lag-1 diffs $(+3,-1,-1)$ and $\mathrm{Coll} = 1 > 0$.
   Thus $Q_2^{(q,d)}$ is **never** Costas (refuting any conjecture that $k=2$ could be Costas on any map).
3. *$k \ge 3$ ($n = 2^k \ge 8$):* Because $Q_k^{(q,d)}$ is a 2-adic isometry ($x \equiv y \pmod{2^j} \iff Q_k(x) \equiv Q_k(y) \pmod{2^j}$), for every $x \in \{0, \dots, 2^{k-1}-1\}$, $Q_k(x+2^{k-1})$ and $Q_k(x)$ agree on the low $k-1$ bits and differ strictly on bit $k-1$. Hence at lag $h = 2^{k-1} = n/2$,
   $$Q_k(x + 2^{k-1}) - Q_k(x) \in \{+2^{k-1}, -2^{k-1}\} \quad \forall x \in \{0, \dots, 2^{k-1}-1\}.$$
   By the Pigeonhole Principle over $2^{k-1}$ pairs and only $2$ allowed values, $\max\bigl(m_{n/2}(+n/2), m_{n/2}(-n/2)\bigr) \ge 2^{k-2} = n/4 \ge 2$, and by convexity $\mathrm{Coll} \ge 2\binom{2^{k-2}}{2}$. $\square$

### Theorem 1.2 (Phase-Coherent Global Sidelobe Doubling & Lag-$h$ Coalescence Divisibility) `[P]`
1. **Global $h = n/4$ Sidelobe Scaling ($\frac{9}{16}n$ vs. $\frac{9}{32}n$):** For any $x \in \{0, \dots, \frac{3}{4}n - 1\}$, shifting $x \mapsto x + 2^{k-2}$ shifts $y = T^{k-2}(x)$ by $q^w$, where $w = \#\{j < k-2 : b_j(x)=1\}$. Since $Q_k(x+2^{k-2}) - Q_k(x) = 2^{k-2}\bigl(Q_2(y + q^w) - Q_2(y)\bigr)$:
   - When **$q \equiv 1 \pmod 4$** (e.g., `5x+1`), $q^w \equiv 1 \pmod 4$ for **all** $w$. On $Q_2^{(5,+1)} = [0,3,2,1]$, three of four residues $y \bmod 4$ ($y \in \{1,2,3\}$) satisfy $Q_2(y+1)-Q_2(y) = -1$. All $\frac{3}{4}n$ pairs add **coherently**, producing a single giant sidelobe at $(h=n/4, d=-n/4)$ of asymptotic height $\frac{3}{4}\cdot\frac{3}{4}n = \mathbf{\frac{9}{16}n = 0.5625\,n}$ (double the random 2-adic isometry bound!).
   - When **$q \equiv 3 \pmod 4$** (`3x+1`, `3x-1`, `3x+5`), $q^w \equiv (-1)^w \pmod 4$ alternates with the parity of $w$, splitting the $+n/4$ and $-n/4$ peaks in half to $\mathbf{\frac{9}{32}n = 0.28125\,n}$ (matching random 2-adic isometries).
2. **Infinite Dyadic Lag-1 Coalescence Tower on `3x+1` / `3x-1`:** For every $r \ge 3$ ($s = r - 3 \ge 0$), let $u = 4t + ((-1)^{s-1} \bmod 4)$ and $x = 2(2^s u - 1)$. Under `3x+1`, $x$ has parity prefix $(0, 1^s, 0, 1)$ and $x+1$ has $(1^{s+1}, 0, 0)$, with
   $$T^r(x) = \frac{3^{s+1}(2^s u) - 2^s}{2^{s+2}} = T^r(x+1)$$
   identically for all $t \in \{0, \dots, 2^{k-r}-1\}$. Thus $Q_k^{(3,+1)}(x+1) - Q_k^{(3,+1)}(x) = -(2^{r-1}-1)$ on a full congruence class mod $2^r$, giving $m_1(-(2^{r-1}-1)) \ge 2^{k-r} = n/2^r$ (in particular $S_1(Q_k^{(3,+1)}) = n/8$ at $d=-3$, $m_1(-7) \ge n/16$, $m_1(-15) \ge n/32$; symmetrically $m_1(+(2^{r-1}-1)) \ge n/2^r$ on `3x-1`).
3. **Lag-$h$ Coalescence Divisibility Obstruction (Refuting Lag-1 Explosion on `3x+5` & `5x+1`):** Writing $T_{q,d}^r(x) = (q^w x + d\,A(\mathbf{b}))/2^r$, a positive-density coalescence $T^r(x) = T^r(x+h)$ on a coset mod $2^r$ requires $w = w'$ and $q^w h = d\,(A(\mathbf{b}) - A(\mathbf{b}'))$. Since $\gcd(q, d) = 1$, this forces **$d \mid h$**.
   - On **`3x+5`**, $5 \nmid 1$, so **zero** positive-density lag-1 coalescences exist ($S_1/n \to 0$: `0.00684` at $k=12$); instead, the $n/8$ tower shifts to **$h = 5$**, where $T^3(8t+4) = 3t+4 = T^3(8t+9)$ yields $S_5(Q_k^{(3,+5)}) = n/8 - 1$ (`511` at $k=12$, $d=-3$).
   - On **`5x+1`**, $w=1$ coalescence at lag $h$ requires $|2^{j_1}-2^{j_2}| = 5h$; since $5$ is not a Mersenne prime, $h=1$ has no $w=1$ coalescence ($S_1/n$ decays to `0.01318` at $k=12$), while $2^4 - 2^0 = 15 = 5\cdot 3$ produces coalescence at $h=3$ ($T^5(32t+16) = 5t+3 = T^5(32t+19)$). $\square$

### Exact Certification Table: Terras $Q_k^{(q,d)}$ vs. Random $S_n$, Random 2-adic Isometry, & Welch Costas (`k = 1..10`) `[C]`

| $k$ | $n$ | `3x+1` $S_1$ ($d_1$) / $S_{\max}$ ($h,d$) | `3x-1` $S_1$ / $S_{\max}$ | `3x+5` $S_1$ / $S_{\max}$ | `5x+1` $S_1$ / $S_{\max}$ ($h,d$) | Rand $S_n$ $S_1$ / $S_{\max}$ | Rand 2-adic $S_1$ / $S_{\max}$ |
|---:|---:|---|---|---|---|---|---|
| 1 | 2 | 1 (1) / 1 (1,1) [Costas] | 1 / 1 [Costas] | 1 / 1 [Costas] | 1 / 1 [Costas] | 1.00 / 1.00 | 1.00 / 1.00 |
| 2 | 4 | 3 (1) / 3 (1,1) [NO] | 2 / 2 [NO] | 3 / 3 [NO] | 2 / 2 [NO] | 1.40 / 1.40 | 2.15 / 2.15 |
| 3 | 8 | 3 (1) / 3 (1,1) | 3 / 3 | 4 / 4 | 5 / 5 (1,3) | 2.25 / 2.50 | 3.60 / 3.85 |
| 4 | 16 | 5 (5) / 7 (8,8) | 5 / 6 | 5 / 5 | 7 / 8 (4,-4) | 2.80 / 3.40 | 5.10 / 7.25 |
| 5 | 32 | 5 (1) / 12 (3,3) | 5 / 11 | 6 / 9 | 12 / 16 (8,-8) | 3.25 / 4.30 | 7.20 / 11.95 |
| 6 | 64 | 8 (21) / 23 (32,32) | 8 / 22 | 9 / 19 | 11 / 34 (16,-16) | 3.20 / 4.90 | 10.30 / 23.55 |
| 7 | 128 | 16 (-3) / 41 (64,64) | 16 / 40 | 11 / 38 | 18 / 70 (32,-32) | 3.80 / 5.35 | 10.80 / 41.95 |
| 8 | 256 | 32 (-3) / 81 (128,128) | 32 / 80 | 13 / 76 | 21 / 141 (64,-64) | 4.15 / 6.00 | 17.40 / 79.15 |
| 9 | 512 | 64 (-3) / 153 (128,128) | 64 / 152 | 16 / 145 | 28 / 285 (128,-128) | 4.50 / 6.60 | 19.35 / 152.75 |
| 10 | 1024 | **128** (-3) / **296** (256,256) | **128** / **295** | **19** / **289** | **37** / **584** (256,-256) | 4.75 / 7.30 | 23.50 / 302.70 |

- At $k = 10$ ($n=1024$): `Coll(Q_10)` is `2,005,167` (`3x+1`), `2,003,364` (`3x-1`), `1,997,887` (`3x+5`), and **`3,952,633`** (`5x+1` — nearly $2\times$ higher than `3x±d` and **$34\times$ higher** than uniform random $S_{1024}$ at `116,030.0`!). Welch Costas arrays verified at Fermat primes $p \in \{3, 5, 17, 257\}$ ($n = 2, 4, 16, 256$): `Coll = 0`, `Smax = 1` identically.
- At $k = 12$ ($n=4096$): `3x+1` has $S_1 = 512 = n/8$ ($d=-3$), `3x+5` has $S_1 = 28$ ($0.00684n$) and $S_5 = 511 = n/8 - 1$ ($d=-3$), `5x+1` has $S_1 = 54$ ($0.01318n$).

### Theorem 1.3 (Exact Multiplicative Costas Wall at $N = 8, 9, 10$ & Cyclic Ceiling $K \le 6$ on $3x+d$) `[P]+[C]`
Consider the multiplicative log-walk $L_t = t\log_2 q - \sum_{i=0}^{t-1} a_i$ ($a_i \in \mathbb{Z}_{\ge 1}$) and its rank-permutation $\pi_N(\mathbf{a}) \in S_N$.
1. **Exact Reduction Cap (`[P]`):** For any $0 \le i \le t < j \le N-1$, $L_j - L_i = (j-i)\log_2 3 - \sum_{m=i}^{j-1} a_m \le 1 + (N-1)(\log_2 3 - 1) - a_t$. Hence whenever $a_t \ge A_{\max}(N) := \lceil 1 + (N-1)(\log_2 3 - 1) \rceil$ ($A_{\max} = 5, 6, 6, 7$ for $N = 7, 8, 9, 10$), we have $L_j < L_i$ for **all** $i \le t < j$, so increasing $a_t$ beyond $A_{\max}(N)$ cannot change a single pairwise order in $\pi_N$. Exhausting $\{1, \dots, A_{\max}(N)\}^{N-1}$ is therefore a **complete, zero-gap proof over all of $\mathbb{Z}_{\ge 1}^{N-1}$**.
2. **Exact Costas Haar Measure & Hard Wall (`[P]+[C]`):** Exhaustive certification in `p1_costas_arrays.c` establishes for $q = 3$:
   - $N = 3$: exact Haar measure $\mathbf{1/2}$ (fails iff monotonic $(1,1)$ or $(\ge 2, \ge 2)$).
   - $N = 4$: $\mathbf{7/16} = 0.43750000$.
   - $N = 5$: $\mathbf{5/32} = 0.15625000$.
   - $N = 6$: $\mathbf{5/128} = 0.03906250$.
   - $N = 7$: $\mathbf{1/512} = 0.001953125$, realized by **exclusively two** templates:
     - Template A: $\mathbf{a} = (2, 1, 1, 3, 1, \ge 3) \implies \pi_7 = [4, 2, 5, 6, 1, 3, 0]$ (measure $2^{-10} = 1/1024$).
     - Template B: $\mathbf{a} = (\ge 3, 1, 3, 1, 1, 2) \implies \pi_7 = [6, 3, 5, 0, 1, 4, 2]$ (measure $2^{-10} = 1/1024$).
   - **$N = 8, 9, 10$: IDENTICALLY ZERO** (`0 / 6^7`, `0 / 6^8`, `0 / 7^9 = 0 / 40,353,607` vectors)!
3. **Real-Orbit Transfer (`[P]`):** For $N = 8$, the minimum multiplicative gap is $|5\log_2 3 - 8| \implies 256/243 = 1.05350$. On `3x+1`, if $\min_{0 \le t \le 6} x_t \ge 47$, then $\prod_{t=0}^6 (1 + \frac{1}{3x_t}) \le (142/141)^7 = 1.0507 < 256/243$, so the exact orbit rank-permutation $\pi_8(x_0)$ equals the multiplicative-limit $\pi_8(\mathbf{a})$ and **cannot be Costas**.
4. **Cyclic Ceiling $K \le 6$ (`[P]`):** Both unique $N = 7$ templates satisfy $\sum_{i=0}^5 a_i \ge 11$, so $\log_2(x_0/x_6) \ge 11 - 6\log_2 3 \approx 1.4902 > \log_2(3/2) \approx 0.5850$. Thus **neither $N=7$ Costas template can close into a $K=7$ cycle** via any single Syracuse step $a_6 \ge 1$!
5. **Contrast with `5x+1` (`[C]`):** Because $q = 5$ possesses **two** distinct upward step sizes ($a_t = 1 \implies +\log_2(5/2) = +1.322$, $a_t = 2 \implies +\log_2(5/4) = +0.322$), `5x+1` **breaks past the $N = 7$ wall**, achieving positive Costas measure at $N = 8$ ($3.357 \times 10^{-4}$) and $N = 9$ ($6.104 \times 10^{-5}$).

#### 100,000-Odd-Seed Costas Prefix Census ($x_0 = 1, 3, \dots, 199{,}999$; $N_{\max} = 20$) `[C]`

| Map | $N=3$ rate | $N=4$ rate | $N=5$ rate | $N=6$ rate | $N=7$ hits (rate) | $N=8$ hits | $N=9$ hits | $N \ge 10$ | Record Max Costas Prefix ($x_0$, $\pi_N$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`3x+1`** | 0.50001 | 0.43748 | 0.15649 | 0.03918 | 194 (0.00195) | **0** | **0** | **0** | $N=7$ at $x_0 = 585$, `[4,2,5,6,1,3,0]` |
| **`3x-1`** | 0.49999 | 0.43749 | 0.15632 | 0.03902 | 196 (0.00197) | **0** | **0** | **0** | $N=7$ at $x_0 = 1463$, `[4,2,5,6,1,3,0]` |
| **`3x+5`** | 0.50005 | 0.43761 | 0.15651 | 0.03933 | 198 (0.00199) | **0** | **0** | **0** | $N=7$ at $x_0 = 71$*, `[1,4,3,5,6,2,0]` |
| **`5x+1`** | 0.37496 | 0.29687 | 0.09952 | 0.03264 | 408 (0.00409) | **36** | **8** | **0** | $N=9$ at $x_0 = 25937$, `[2,7,4,6,0,1,5,8,3]` |
| Rand $S_N$ | 0.66610 | 0.49967 | 0.33432 | 0.16038 | 3976 (0.03976) | 1138 | 211 | 55 ($N=10$) | $N=12$ (`1/100,000`) |

*\*Subtle additive-distortion witness:* On `3x+5` at small $x_0 = 71$ (`[71,109,83,127,193,73,7]`), $+5/x$ lifts $x_5 = 73$ above $x_0 = 71$ (against $3^5/2^8 = 243/256 < 1$), yielding an additive-only $N=7$ Costas permutation `[1,4,3,5,6,2,0]`, yet **still `0` seeds reach $N \ge 8$**.

---

## Part 2: Golay Merit Factor $F(\mathbf{s})$, Barker Sequences, & Autocorrelation (`p2_golay_merit_barker.c`)

For $\mathbf{s} \in \{\pm 1\}^N$, let $C_u = \sum_{j=0}^{N-1-u} s_j s_{j+u}$, $P_u = \sum_{j=0}^{N-1} s_j s_{(j+u)\bmod N}$, $F_{\mathrm{aper}}(\mathbf{s}) = \frac{N^2}{2\sum_{u=1}^{N-1} C_u^2}$, and $F_{\mathrm{per}}(\mathbf{s}) = \frac{N^2}{\sum_{u=1}^{N-1} P_u^2}$.

### Theorem 2.1 (Exact Merit-Factor Collapse Constants & Finite-$N$ Law) `[P]`
1. **Universal Nonzero-Mean Collapse:** For any stationary ergodic $\{\pm 1\}$ process with mean $\mu = \mathbb{E}[s_t] \neq 0$ and vanishing covariance $\gamma(u) \to 0$, bulk lags satisfy $C_u \sim (N-u)\mu^2$ and $P_u \sim N\mu^2$. Summing $\sum_{u=1}^{N-1}(N-u)^2 \sim N^3/3$ gives
   $$N \cdot F_{\mathrm{aper}}(N) \longrightarrow \frac{3}{2\mu^4}, \qquad N \cdot F_{\mathrm{per}}(N) \longrightarrow \frac{1}{\mu^4}.$$
2. **Uncompressed `3x+1` Parity Stream** ($+1$ on $x \mapsto 3x+1$, $-1$ on $x \mapsto x/2$): Because `(1,1)` is forbidden and $\mathbb{E}[a_t] = 2$, the stationary odd density is $p_+ = \frac{1}{1+2} = \frac{1}{3}$, so $\mu = -\frac{1}{3}$, yielding exact collapse constants
   $$c_{\mathrm{uncomp}}^{\mathrm{aper}} = \frac{3}{2(-1/3)^4} = \mathbf{\frac{243}{2} = 121.5}, \qquad c_{\mathrm{uncomp}}^{\mathrm{per}} = \mathbf{81}.$$
3. **Exact Finite-$N$ i.i.d. Haar Formula:** For i.i.d. $X_j \in \{\pm 1\}$ with mean $\mu$, expanding $C_u^2$ gives $\mathbb{E}[C_u^2] = (N-u) + 2\max(0, N-2u)(\mu^2-\mu^4) + (N-u)(N-u-1)\mu^4$.
   - For balanced compressed $s_t$ ($a_t = 1$ vs. $a_t \ge 2$, $\mu = 0$ on **all 4 maps**) and true up/down $u_t$ on `3x±d`: $\mathbb{E}[1/F_{\mathrm{aper}}(N)] = 1 - \frac{1}{N}$ ($F = \Theta(1) \to 1.00$).
   - For true up/down $u_t = \operatorname{sgn}(x_{t+1}-x_t)$ on **`5x+1`** (up iff $a_t \in \{1, 2\}$, so $p_+ = 3/4, \mu = +1/2$), summing over $1 \le u \le N-1$ (even $N$) gives **exact closed form**:
     $$\mathbb{E}\!\left[\frac{1}{F_{\mathrm{aper}}(N)}\right] = \frac{N}{24} + \frac{17}{16} - \frac{13}{12N} \implies N \cdot F_{\mathrm{aper}}(N) \to \mathbf{24}, \quad N \cdot F_{\mathrm{per}}(N) \to \mathbf{16}. \quad \square$$

#### Computational Verification of Merit-Factor Dichotomy (`p2_golay_merit_barker.c`) `[C]`

1. **Uncompressed `3x+1` Parity Collapse (`500` 256-bit seeds for $N \le 256$; up to `3072`-bit seeds for $N \le 2048$):**

| $N$ | Trials | Seed bits | $\bar{p}_+$ | $\overline{F_{\mathrm{aper}}}$ | $\overline{1/F_{\mathrm{aper}}}$ | $N/\overline{1/F_{\mathrm{aper}}}$ ($\to 121.5$) | $N/\overline{1/F_{\mathrm{per}}}$ ($\to 81.0$) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 32 | 500 | 256 | 0.34587 | 0.64390 | 1.83878 | 17.40 | 15.87 |
| 64 | 500 | 256 | 0.34128 | 0.50079 | 2.18167 | 29.34 | 26.20 |
| 128 | 500 | 256 | 0.33689 | 0.38359 | 2.70651 | 47.29 | 39.44 |
| 256 | 500 | 256 | 0.33594 | 0.26947 | 3.81042 | 67.18 | 52.93 |
| 512 | 200 | 1536 | 0.33364 | 0.17159 | 6.01156 | 85.17 | 63.00 |
| 1024 | 200 | 1536 | 0.33392 | 0.10088 | 10.15889 | 100.80 | 71.42 |
| 2048 | 100 | 3072 | 0.33360 | 0.05483 | 18.57345 | **110.26** | **75.92** |

Between $N=1024$ and $N=2048$, the observed slope $\Delta\overline{1/F}/\Delta N = 0.0082173$ matches the exact theoretical slope $2/243 = 0.0082305$ to **$0.16\%$** (with Markov variance intercept $c_0 \approx 1.72$ explaining why $N=256$ is still in the crossover regime).

2. **Compressed $s_t$ vs. True Up/Down $u_t$ (`1,000` independent 256-bit seeds per map) & Extremal Baselines:**
   - At $N = 256$, `1/mean(1/F_aper)` for compressed $s_t$ is **`1.0005`** (`3x+1`), **`1.0085`** (`3x-1`), **`1.0006`** (`3x+5`), and **`1.0046`** (`5x+1`), matching Haar i.i.d. $1/(1-1/256) = 1.0039$ and sitting far below Rudin–Shapiro (`3.0118` at $N=256$; `3.0029` at $N=1024$) and shifted Legendre (`5.3751` at $p=257$; `5.8534` at $p=1021 \to 6.00$).
   - On **`5x+1`**, true up/down $u_t$ ($\bar{p}_+ = 0.7511$) collapses across $N = 32, 64, 128, 256$: observed `1/mean(1/F_aper)` = **`0.4313, 0.2668, 0.1545, 0.0839`** vs. exact Theorem 2.1 formula **`0.4234, 0.2694, 0.1566, 0.0853`** (~1% agreement at every $N$!).

### Theorem 2.2 (Complete Barker-Prefix Realization & Turyn–Storer Ceiling) `[P]+[C]+[R]`
Because the Syracuse odd-to-odd map $T_{\mathrm{odd}}$ preserves 2-adic Haar measure on $2\mathbb{Z}_2 + 1$ with independent balanced cuts $a_t = 1$ vs. $a_t \ge 2$ at every step, every binary pattern $\mathbf{s} \in \{\pm 1\}^N$ has exact 2-adic Haar measure $2^{-N} > 0$ (containing an explicit arithmetic progression mod $2^{1+\sum a_t}$ by fixing $a_t \in \{1, 2\}$). Hence **all 7 known Barker lengths $N \in \{2, 3, 4, 5, 7, 11, 13\}$ occur on infinitely many `3x+1` orbits**. Conversely, by **Turyn–Storer (1961)** `[R]`, no Barker sequence of odd length $N > 13$ exists in $\{\pm 1\}^N$, proving **zero odd-length $N > 13$ Barker prefixes or cycles** can exist on any Collatz-type map.

#### Certified Smallest Distinct Odd Integers $x_0$ Realizing Canonical Barker Sequences on `3x+1` `[C]`

| $N$ | Canonical Barker Pattern | $F_{\mathrm{aper}}$ | Smallest Distinct Odd $x_0$ | Exponent Vector $\mathbf{a}$ | Smallest Any-Barker $x_0$ |
|---:|---|---:|---:|---|---:|
| 2 | `++` / `+-` | 2.0000 | `7` / `3` | `[1,1]` / `[1,4]` | `3` (`+-`) |
| 3 | `++-` | 4.5000 | `7` | `[1,1,2]` | `3` (`+--`) |
| 4 | `+++-` / `++-+` | 4.0000 | `15` / `39` | `[1,1,1,5]` / `[1,1,2,1]` | `11` (`+---`) |
| 5 | `+++-+` | 6.2500 | `111` | `[1,1,1,2,1]` | `27` (`+-+++`) |
| 7 | `+++--+-` | 8.1667 | `47` | `[1,1,1,2,2,1,2]` | `47` (`+++--+-`) |
| 11 | `+++---+--+-` | 12.1000 | `9615` | `[1,1,1,4,4,5,1,2,2,1,2]` | `2497` (`---+++-++-+`) |
| **13** | **`+++++--++-+-+`** | **14.0833** | **`7743`** | **`[1,1,1,1,1,5,2,1,1,2,1,4,1]`** | **`7743`** (`+++++--++-+-+`) |

*(Verified `x_0 = 7743` orbit: `[7743, 11615, 17423, 26135, 39203, 58805, 5513, 4135, 6203, 9305, 6979, 10469, 1963]`, all 13 distinct, $\max_{u \ge 1}|C_u| = 1$.)*

---

## Part 3: Circulant Hadamard Matrices, Walsh–Hadamard Coherence, & Conference-Matrix Disruption (`p3_hadamard_conference.c`)

### 3.1 Circulant Hadamard Matrices & Ryser's Conjecture `[P]+[C]+[R]`
For $\mathbf{s} \in \{\pm 1\}^n$, the circulant matrix $C(\mathbf{s})$ satisfies $|\det C(\mathbf{s})| = \prod_{j=0}^{n-1}|\hat{s}_j| \le n^{n/2}$, with Hadamard ratio $\eta(\mathbf{s}) = |\det C(\mathbf{s})|/n^{n/2} = 1 \iff P_u(\mathbf{s}) = 0\ \forall u \ge 1 \iff C(\mathbf{s})$ is a **Circulant Hadamard Matrix**. Summing $C(\mathbf{s})C(\mathbf{s})^T = n I_n$ forces $n = 4k^2$ and $\sum s_t = \pm 2k$ `[P]`, ruling out $n \in \{8, 12, 20, 24\}$ unconditionally; **Ryser's Conjecture (1963)** `[R]` conjectures no solution exists for $n > 4$.
- **Direct Exhaustive $n = 16$ Certification (`[P]+[C]`):** Exhausting all $2^{16} = 65{,}536$ binary vectors confirms **`0` Circulant Hadamard matrices at $n = 16$** (max $\eta = 0.382813$ among $\sum s_t = \pm 4$, directly re-certifying Turyn 1965).
- **Exact $K = 4$ `3x+d` Circulant Hadamard Classification (`[P]`):** A $K=4$ cycle has $\eta = 1$ iff its up-count $u = \#\{t : a_t = 1\} \in \{1, 3\}$ (otherwise $u \in \{0, 2, 4\} \implies \eta = 0$). For $u = 1$, $S = 1 + a_1 + a_2 + a_3 \ge 7 \implies 2^S \ge 128 > 81 = 3^4$, so **$u = 1$ is strictly impossible for all negative-$d$ (`3x-|d|`) positive cycles**! For $u = 3$ ($a=(1,1,1,a_3)$), $S = 3+a_3$ allows both $d < 0$ ($a_3 \in \{2,3\}$) and $d > 0$ ($a_3 \ge 4$). On `3x+1`, $K=4$ with $u=3$ requires $2^{3+a_3}-81 \mid 65$, which fails for all $a_3 \ge 4$ ($47 \nmid 65$, $175 > 65$).
- **Window Census (`1,000` 256-bit `3x+1` windows vs. `1,000` random windows):**

| $n$ | `3x+1` $\overline{\eta}$ | `3x+1` $\mathbb{P}(\eta=0)$ | `3x+1` $\mathbb{P}(\eta=1)$ | `3x+1` $\max\eta$ | Rand $\overline{\eta}$ | Rand $\mathbb{P}(\eta=0)$ | Rand $\max\eta$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 0.52100 | 0.4790 | 0.5210 | 1.00000 | 0.49900 | 0.5010 | 1.00000 |
| 8 | 0.14831 | 0.5090 | 0.0000 | 0.56250 | 0.13969 | 0.5090 | 0.56250 |
| 12 | 0.07850 | 0.4260 | 0.0000 | 0.70233 | 0.07204 | 0.4390 | 0.70233 |
| 16 | 0.03050 | 0.3770 | 0.0000 | 0.38281 | 0.03434 | 0.3710 | 0.38281 |
| 20 | 0.01651 | 0.2990 | 0.0000 | 0.40601 | 0.01740 | 0.3210 | 0.41943 |
| 24 | 0.00839 | 0.3250 | 0.0000 | 0.22148 | 0.00757 | 0.3280 | 0.28685 |

### 3.2 Collatz–Walsh Orthogonality, Depth-$r$ Nonlinearity vs. Bent Bound, & Paley Disruption `[P]+[C]`
1. **Exact Collatz–Walsh Hadamard Matrix (`[P]+[C]`):** Because $Q_k^{(3,+1)}$ is a bijection on $\mathbb{F}_2^k$, the matrix $M_k(x, y) = (-1)^{\langle x, Q_k(y) \rangle} = H_{2^k} P_{Q_k}$ is a column-permutation of the Sylvester–Hadamard matrix, hence $M_k M_k^T = 2^k I_{2^k}$ identically (certified with `0` errors for all $k = 2, \dots, 8$, $n = 4..256$).
2. **Depth-$r$ Walsh–Hadamard Mixing: Syracuse $s_r$ vs. Terras $b_r$ (`[P]+[C]`):**
   - At $r = 0$, $s_0(j) = s(2j+1) = -(-1)^{\mathrm{bit}_0(j)}$ is a **single Walsh character**, so its XOR-circulant matrix $A_k^{(0)}(i,j) = s_0(i \oplus j)$ has **rank 1**, $\max_\omega|\widehat{s_0}(\omega)| = 2^k$, $\mu = 1.0000$, and $\mathrm{NL}(s_0) = 0$ `[P]`.
   - **Exact Depth-1 Syracuse Nonlinearity Law (`[P]`):** On odd $j$ ($2^{k-1}$ inputs), $T_{\mathrm{odd}}(2j+1) = 3j+2$ so $s_1(j) = -(-1)^{\mathrm{bit}_1(j)}$ agrees identically with $\chi_2(j)$. On even $j$, $j \equiv 0 \pmod 4$ sums to $0$ against $\chi_2$ while $j \equiv 2 \pmod 4$ telescopes self-similarly to $\pm 2$, forcing $|\widehat{s_1}(2)| = 2^{k-1} + 2$ and exact nonlinearity
     $$\mathrm{NL}(s_1) = 2^{k-2} - 1 \qquad (\text{certified: } 15, 63, 255 \text{ at } k = 6, 8, 10), \qquad \mu_{\mathrm{XOR}}(s_1) = 1 - \frac{4}{2^k}.$$
   - **Syracuse Mixing vs. Terras 2-adic Causal Trapping:** For $k = 10$ ($N = 1024$, Bent bound $\mathrm{NL}_{\mathrm{bent}} = 496$, flat Walsh kurtosis $= 1.00$):

| Stream | $r$ | $\max|\widehat{f}|$ | $\mathrm{NL}$ | $\mathrm{NL}/\mathrm{Bent}$ | $\mathrm{nnz}(\widehat{f})$ | $\mu_{\mathrm{XOR}}$ | Kurtosis $\sum \widehat{f}^4/N^3$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Syracuse_3x+1` $s_r$ | 0 | 1024 | 0 | 0.0000 | 1 | 1.00000 | 1024.000 |
| `Syracuse_3x+1` $s_r$ | 1 | 514 | **255** | 0.5141 | 1024 | 0.99609 | 146.309 |
| `Syracuse_3x+1` $s_r$ | 2 | 264 | 380 | 0.7661 | 860 | 0.95312 | 39.012 |
| `Syracuse_3x+1` $s_r$ | 3 | 196 | 414 | 0.8347 | 927 | 0.80469 | 11.255 |
| `Syracuse_3x+1` $s_r$ | 4 | 144 | 440 | 0.8871 | 965 | 0.56250 | 4.910 |
| `Syracuse_3x+1` $s_r$ | 5 | 124 | **450** | **0.9073** | 969 | **0.24219** | **3.082** |
| `Terras` $b_r$ | 0, 1 | 1024 | 0 | 0.0000 | 1 | 1.00000 | 1024.000 |
| `Terras` $b_r$ | 2 | 512 | 256 | 0.5161 | 4 | 1.00000 | 256.000 |
| `Terras` $b_r$ | 3 | 768 | 128 | 0.2581 | 8 | 1.00000 | 352.000 |
| `Terras` $b_r$ | 4 | 384 | 320 | 0.6452 | 16 | 1.00000 | 124.000 |
| `Terras` $b_r$ | 5 | 448 | 288 | 0.5806 | 32 | 1.00000 | 107.500 |
| Rand Boolean (50) | — | 111.2 | 456.4 | 0.9201 | — | 0.14805 | 3.004 |

   Syracuse $s_r$ converges by $r=5$ to the random-Boolean Gaussian kurtosis $3.00$ (never reaching Bent flatness $1.00$), while Terras $b_r$ depends only on $x \bmod 2^{r+1}$, trapping its Walsh support in $\mathrm{nnz}(\widehat{b_r}) = 2^r$ and pinning $\mu_{\mathrm{XOR}} = 1.0000$ for all $r < k$ `[P]`.

3. **Theorem 3.1 (Paley Conference-Matrix Collapse via Syracuse 4-to-1 Preimages) `[P]+[C]`:**
   Because $T_{\mathrm{odd}}(4x+1) = \frac{4(3x+1)}{4\cdot 2^{v_2(3x+1)}} = T_{\mathrm{odd}}(x)$ identically for all odd $x \ge 1$, every prime $p \ge 7$ has $i = 0$ ($x=1$) and $j = 2$ ($x=5$) mapping to $T_{\mathrm{odd}}(1) = T_{\mathrm{odd}}(5) = 1$, forcing **identical rows $r_0 = r_2$** in $C_p^{\mathrm{Col}}(i,j) = \chi_p(T_{\mathrm{odd}}(2i+1) - T_{\mathrm{odd}}(2j+1))$ and at least $\lceil (p-2)/4 \rceil$ exact preimage collisions. Consequently, for **every prime $p \ge 7$**, $\mu_{\mathrm{norm}}(C_p^{\mathrm{Col}}) = \mathbf{1.0000}$ (versus optimal Paley $\frac{1}{p-1}$ and flat Gram spread `1.0000`). Across $p \in \{7, 11, 13, 17, 19, 23, 29, 31, 37, 41\}$, distinct image size drops to $55\%\text{--}76\%$ of $p$, even distinct-row coherence $\mu_{\mathrm{dist}}$ stays at **`0.3611–0.8433`** ($10\times\text{--}24\times$ worse than Paley), the Gram condition number $\lambda_{\max}/\lambda_{\min>0}$ explodes to **`3,089`** ($p=17$), **`124,811`** ($p=29$), and **`2,836,564`** ($p=41$), and shifted Legendre $L_p(a,x) = \chi_p(T_{\mathrm{odd}}(2x+1)+a)$ suffers $\lambda_{\max}/p \in [2.00, 3.94]$ (`4×` spectral concentration).

---

## Part 4: Complete `404`-Cycle (`3x+d`) + `3` `5x+1`-Cycle Design Atlas (`p4_404_cycles_design.c`)

Exact corpus independently recovered and verified: **`404`** primitive nontrivial ($K \ge 2$, $\gcd(d, x_{\min})=1$) positive `3x+d` cycles (`|d| \le 299`, odd, $3 \nmid d$, **`5,943`** total elements, `max K = 89`, `max x = 2,277,097`, `max x_min = 16,099`) plus all **`3`** primitive `5x+1` cycles (`[1,3]`, `[13,33,83]`, `[17,43,27]`).

### 4.1 Costas-Array Cycle Census `[C]`
- **Canonical ($x_{\min}$-rooted) Costas cycles:** **`33 / 404`** (max **$K = 6$**).
- **Any cyclic rotation Costas cycles:** **`63 / 404`** (max **$K = 6$**).
- **Survival curve vs. $K$:** $K=2$: `14/14` can (`14/14` any); $K=3$: `7/20` (`20/20`); $K=4$: `9/24` (`12/24`); $K=5$: `2/31` (`14/31`); $K=6$: `1/44` (`3/44`); **$K = 7$: `0/36`**; **$K = 8$: `0/31`**; **all $K \ge 7$: `0 / 271`** — confirming Theorem 1.3's exact cyclic ceiling $K \le 6$ across the entire finite corpus!
- **All 3 record $K = 6$ Costas cycles:**
  1. **Unique canonical $K=6$ Costas cycle:** `d = 295, x_min = 1117`, `x = [1117, 1823, 1441, 2309, 3611, 1391]`, `a = [1, 2, 1, 1, 3, 2]`, `rank = [0, 3, 2, 4, 5, 1]`.
  2. `d = 161, x_min = 11` (rot 2): `x = [113, 125, 67, 181, 11, 97]`, `rank = [3, 4, 1, 5, 0, 2]`.
  3. `d = 199, x_min = 13` (rot 1): `x = [119, 139, 77, 215, 211, 13]`, `rank = [2, 3, 1, 5, 4, 0]`.

### 4.2 Barker Cycle & Golay Merit-Factor Census (`s_t`) `[C]`
- **Aperiodic Barker:** **`44 / 404`** canonical, **`58 / 404`** any rotation, reaching **$K = 7$** (**`9`** cycles: `8` at `d = -139` — where $3^7 - 2^{11} = 139$ — including canonical `x_min = 2683` `+++--+-` and `x_min = 3479` `+-++---`, plus **`d = 83, x_min = 157`** canonical `+++--+-`; all achieve $F_{\mathrm{aper}} = F_{\mathrm{per}} = 49/6 = 8.1667$). Zero $K=11$ (`0/8`) or $K=13$ (`0/5`) Barker cycles exist in the corpus.
- **Periodic Barker (`|P_u| <= 1`):** **`44 / 404`**, comprising `17` ($K=3$), `13` Perfect Periodic $K=4$ Circulant Hadamard cycles, `5` $K=5$ cycles ($F_{\mathrm{per}} = 6.25$), and all `9` $K=7$ Paley-difference-set cycles ($P_u = -1$).
- **Golay Merit Factor for $K \ge 7$ (`271` cycles):** mean $F_{\mathrm{aper}}(\mathrm{can}) = 1.4391$, mean $F_{\mathrm{aper}}(\mathrm{best\ rot}) = 2.1791$. **Super-Rudin–Shapiro ($F_{\mathrm{aper}} > 3.0$):** **`18`** canonical, **`48`** best-rotation.
  - **Top $K \ge 11$ cycles (`192` cycles):** tied `#1` **`d = -139, K = 14, x_min = 1355`** and **`d = 289, K = 14, x_min = 13`** ($F_{\mathrm{best}} = 5.1579$, $F_{\mathrm{per}} = 3.769$, $+72\%$ above Rudin–Shapiro); `#3` **`d = -19, K = 11, x_min = 115`** ($F_{\mathrm{best}} = 4.6538$); top canonical $K \ge 11$: **`d = 5, K = 17, x_min = 187`** ($F_{\mathrm{can}} = 3.6125$) and **`d = 259, K = 18, x_min = 67`** ($F_{\mathrm{can}} = 3.3061, F_{\mathrm{best}} = 3.9512, F_{\mathrm{per}} = 4.765$).

### 4.3 Circulant Hadamard Cycle Census ($K \ge 4$, `370` Cycles) `[C]`
- **`13 / 24` $K = 4$ cycles are exact $4 \times 4$ Circulant Hadamard Matrices** ($\eta = 1$, Ryser $n=4$ witnesses), matching Part 3's algebraic classification identically:
  - $u = 3, d > 0$ (`2`): `d=35` (`x_min=13`), `d=47` (`x_min=65`).
  - $u = 3, d < 0$ (`2`): `d=-49` (`x_min=65`), `d=-17` (`x_min=65`).
  - $u = 1, d > 0$ (`9`): `d=25` (`17`), `d=47` (`101`), `d=73` (`5`), `d=137` (`1`), `d=175` (`101, 143`), `d=281` (`17, 19, 37`).
  - $u = 1, d < 0$: **`0`** (exact Theorem 3.1 impossibility).
- Across all `346` cycles with $K > 4$: **`0` Circulant Hadamard cycles** (max $\eta = 0.858650$ at `d=193, K=5, x_min=5`, `---+-`). Singular rate ($\eta = 0$): **`104 / 370` (`28.11%`)**. Mean $\eta$ decays monotonically: `K=4: 0.5417` $\to$ `K in [5,6]: 0.2826` $\to$ `[7,10]: 0.1962` $\to$ `[11,20]: 0.0529` $\to$ `[21,89]: 0.00437`.
- **The `3` Primitive `5x+1` Cycles:** `[1,3]` ($K=2$: Costas can/any, Barker aper, $\eta=0$); `[13,33,83]` ($K=3$: non-can Costas, rot-1 Costas, aper+per Barker $F=4.50$, $\eta=0.76980$); `[17,43,27]` ($K=3$: Costas can/any, aper+per Barker $F=4.50$, $\eta=0.76980$).

---

## Honest Epistemic Barrier `[H]` — Sealing Continent 299 (Test 326)

1. **No New Cycle-Exclusion Mechanism (`Gate-0 = 0`):** Every combinatorial-design obstruction proved here operates either on **2-adic bijection geometry** ($Q_k$ 2-adic isometry & coalescence, Paley preimage collisions), **local finite-length ordering** ($q=3$ Costas wall at $N=8,9,10$ and cyclic $K \le 6$), or **generic ergodic bias** (uncompressed $F \sim 121.5/N$, `5x+1` $u_t$ $F \sim 24/N$). None distinguishes a hypothetical huge-$K$ nontrivial `3x+1` cycle from typical Haar-random balanced $\{\pm 1\}^K$ parity vectors, which already have generic merit factor $F \approx 1.00$, exponentially small Hadamard ratio $\eta$, and zero Costas or Barker structure for large $K$.
2. **Finite-$N$ Scope of the Costas Wall:** We rigorously proved $q = 3$ multiplicative Costas impossibility for **$N \in \{8, 9, 10\}$** (complete over all $\mathbb{Z}_{\ge 1}^{N-1}$) and $K = 7$ cyclic non-closability. Because rank-permutations are **not** monotone under prefix extension (appending $x_N$ can split an earlier difference collision), proving zero Costas arrays for **all** $N \ge 11$ simultaneously remains an open combinatorial question (though Costas density in $S_N$ itself decays super-exponentially and $q=3$ is strictly depleted relative to $S_N$).
3. **Ryser & Even-Barker Dependence:** Elimination of Circulant Hadamard cycles for $K = 4k^2 \ge 36$ and even-length Barker prefixes for $N > 4$ rests on external number-theoretic bounds (Ryser's Conjecture `[R: 1963]`, Turyn/Leung–Schmidt `[R]`), not on any `3x+1`-specific arithmetic constraint.

**Verdict:** Continent 299 (`Test 326`) is **fully mapped and cleanly sealed** — yielding 6 proved combinatorial-design theorems, 3 sharp refutations of naive conjectures ($Q_2$ non-Costas, lag-1 coalescence failure on `3x+5`/`5x+1`, `5x+1` global sidelobe doubling), and a complete verified `404 + 3` cycle design atlas, with honest negative closure on `3x+1` cycle elimination.


---

## PART II — MILESTONE CONTINENT 300 *(Tricentennial Continent Milestone, Elimination Filter Test 327)*

# Wave 158B-B — Milestone Continent 300 (`Test 327`, Tricentennial Continent Milestone): Iwasawa Theory, Kubota–Leopoldt $p$-Adic $L$-Functions $L_p(1-n, \omega^{2k})$ & $p$-Adic Iwasawa Zeros, Teichmüller Characters $\omega_p(x_t)$, Fermat Quotients $q_p(x_t)$, & $p$-Adic Witt Vector $W(\mathbb{F}_p)$ Collatz Arithmetic

> **Milestone:** **Continent `300` (Tricentennial Continent Milestone — Elimination Filter Test `327`)**, `100%` virgin domain (`0` prior entries across Continents `1–299` for `iwasawa`, `kubota`, `leopoldt`, `teichmuller`, `witt vector`, `ferrero`, `fermat quotient`; strictly extending `C268`'s classical mod-$p$ Bernoulli irregularity to full $p$-adic Witt rings $W(\mathbb{F}_p)$, Hensel-lifted Iwasawa zeros $s_0 \in \mathbb{Z}_p$, Kubota–Leopoldt unit-residue locks, Fermat-quotient logarithmic cocycles, and Wieferich/Mirimanoff prime invariance).  
> **Epistemic Tags:** `[P]` = self-contained rigorous proof; `[C]` = exact zero-float integer / rational arithmetic certification; `[R]` = classical literature theorem; `[H]` = honest barrier / heuristic assessment.  
> **Lean Code:** `0` LOC modified (Stage-1 proof construction, fast-kill refutation, and exact C11/Python certification).  
> **Replay Verification:** Full self-contained suite (`p1_witt_teichmuller.c`, `p2_iwasawa_kubota_leopoldt.py`, `p2_iwasawa_karp.c`, `p3_fermat_quotient_wieferich.c`, `p4_404_cycles_iwasawa.c`, auto-generated `iwasawa_data.h`, orchestrated by `replay.sh`) compiles cleanly under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings) and passes end-to-end with **exit code `0`** in **`10.10s`** total wall time under strict `(ulimit -v 240000 && timeout 12s ...)` per stage, with **`0` verification errors** and **`0` Karp potential $\Phi$ violations** across all **`512` exact zero-float Karp automata**.

---

## Executive Verdict & Tricentennial Headline Summary

| Part | Core Domain & Scripts | Headline Theorems, Certifications & Refutations | Tag |
|---|---|---|---|
| **Part 1** | **$W(\mathbb{F}_p)$ Witt Vectors, Teichmüller Lifts $\omega_p(x)$, & Mod-$p^2$ Karp Census** (`p1_witt_teichmuller.c`) | **Thm 300.1:** $W(\mathbb{F}_3)$ is exact balanced ternary with **zero-carry Verschiebung shift laws** $W_3(3x\pm 1) = (\pm 1, w_0, w_1, \dots)$ (`0` errors / `500,000` odd steps; `0.000%` Witt carries on BOTH `3x+1` and `3x-1` vs `37.038%` base-3 borrows on `3x-1`), while for $p \ge 5$ Witt carry rates **exceed** base-$p$ (`81.64%–87.92%` vs `65.28%–67.97%`). **Thm 300.2:** Exact equivalence $w_1(x) \equiv -x \, q_p(x) \pmod p$ (`0` errors across `495,359` checks, $3 \le p \le 37$). **Thm 300.3 (Teichmüller Fixed-Point & Mod-24 Tangent-Line Dichotomy):** $\omega_p(\mp 1) = \mp 1$ pins $\mu^*(w_1=0) = 1/1$ on `3x±1` for all $p$, kills **ALL `11/11` primes** for `w_1=0, q_p=0` on `3x+5` (`u_1^* = -5 \notin \mu_{p-1}`), and drops `5x+1` `w_1=0` from `2/1` to **`1/1` uniquely at Mirimanoff prime $p=11$** ($q_{11}(3)=0$). On `3x±1`, tangent-line scaling $k \mapsto \frac{3}{2} k \pmod p$ forces $\mu^*=1/1$ on all four QR/QNR classes iff $(\frac{6}{p})=+1$ ($p \equiv \pm 1, \pm 5 \bmod 24$: `5, 19, 23, 29`); $(\frac{6}{p})=-1$ yields **`12/77` zero-float kills** on `3x+1`, including **bilateral `q_p` kills at `p=3, 7`** and a **Teichmüller-unlocked bilateral `w_1` kill at `p=11`** (`2/1` & `16/9`, `0` exceptions!). **Refutation 1:** Naive $p=3, w_1 \neq 0$ exclusion is **refuted** by the exact surviving `(a=1, a=2)` `3/2` cycle `4 -> 2 -> 4 (mod 9)` (witnessed by `139 -> 209 -> 157`). | `[P]` `[C]` |
| **Part 2** | **Kubota–Leopoldt $L_p(1-n,\omega^{2k})$, Hensel-Lifted Iwasawa Zeros $s_0 \in \mathbb{Z}_p$, & Unit-Residue Karp** (`p2_iwasawa_kubota_leopoldt.py`, `p2_iwasawa_karp.c`) | **Exact $\mathbb{Z}/p^4\mathbb{Z}$ Seidel–Mahler Iwasawa Engine** (`0.75s`, zero floats) certifies Ferrero–Washington $\mu=0, \lambda=0$ across regular controls $p \in \{3,5,7,11,13\}$ (`0` unit/pole errors) and $\mu=0, \lambda_{p,2k}=1$ across **ALL `7` canonical irregular pairs** (`(37,32), (59,44), (67,58), (101,68), (103,24), (157,62), (157,110)`), Hensel-lifting exact $s_0(p, 2k) \in \mathbb{Z}/p^4\mathbb{Z}$ (including `(101, 68)` having zero $p^1$-digit: $s_0 \equiv 11 \pmod{101^2}$!) and independently verifying $L_p(1-n_1^*)\equiv L_p(1-n_2^*)\equiv 0 \pmod{p^2}$ (and $\pmod{37^3}$ at `p=37`) via Mazur–Voronoi (`0` errors!). **Thm 300.4:** Exact valuation law $v_p(L_p(-x,\omega^{x+1})) = 1 + v_p(x+1-s_0)$ splits Iwasawa attraction into exact moduli $p^r(p-1)$: **`83/84` (`98.8%`) irregular-pair locks killed** (`21/21` on `3x+1`, `0` exceptions; `(59,44)` climbs `28/1 -> 84/1 -> 28,504/1`), and **Iwasawa Level-1 strictly upgrades `3x+5 (37, 32)` from `SURV 1/1` (pinned at `-5 mod 36`) to `KILL(DAG, L=0)`**! **Kubota–Leopoldt Unit-Residue Census (`p=5..37`):** **`19/30` kills on `3x+1`** including **`5` non-trivial bilateral QR/QNR kills (`p = 11, 17, 23, 29, 37`)** vs **`0/10` bilateral kills on `3x-1`** (**Thm 300.5:** $x=+1$ pins regular branch $L_p(-1,\omega^2)=-1/12$ at `1/1` for every $p \ge 5$). | `[P]` `[C]` `[R]` |
| **Part 3** | **Fermat-Quotient Logarithmic Step Law & Wieferich/Mirimanoff Collapse** (`p3_fermat_quotient_wieferich.c`) | **Thm 300.6 (Logarithmic Cocycle & Wieferich Collapse):** For every odd prime $p \nmid x_t(q_0 x_t+d)$, $q_p(q_0 x_t + d) \equiv a_t q_p(2) + q_p(x_{t+1}) \pmod p$ and $\sum_{t\in C}(q_p(q_0 x_t+d)-q_p(x_t)) \equiv S q_p(2) \pmod p$ (`0` errors across `27,800,000+` coprime checks over `500k` trajectory steps + `500k` 60-bit seeds $\times$ 4 maps). At **BOTH Wieferich primes $p = 1093, 3511$** ($q_p(2)=0$), $q_p(x_{t+1}) \equiv q_p(q_0 x_t+d) \pmod p$ is **$100\%$ independent of $a_t$** (`0` errors / `7,991,891` checks), collapsing conditional entropy **$H(q_p(x_{t+1}) \mid x_t \bmod p^2)$ from `2.000` bits to `0.000000` bits**! At **BOTH Mirimanoff primes $p = 11, 1006003$** ($q_p(3)=0$), $q_p(3x_t) \equiv q_p(x_t) \pmod p$ (`0` errors / `954,135` checks). Exact $p = q_0$ erasure gives `r_1 = 0` (`|z| <= 1.11`) at `p=3` (`3x±d`) and `p=5` (`5x+1`), while $p \nmid q_0$ yields massive finite-$p$ Dedekind–affine memory (`+115.34\sigma` on `5x+1, p=3`; `+35.75\sigma` on `3x+1, p=7`). | `[P]` `[C]` |
| **Part 4** | **`404`-Cycle (`5,943` Nodes) + `3` `5x+1`-Cycle Atlas & Honest Tricentennial Barrier** (`p4_404_cycles_iwasawa.c`) | Exact recovery of all **`404` `3x±d` cycles** (`5,943` nodes, `max K = 89`, `max x = 2,277,097`) + **`3` `5x+1` cycles** (`0` Gate-0 violations across all `12 + 17 = 29` `3x+1` Karp kills). **Thm 300.7 (Mod-3 Irregular Obstruction):** `(67, 58)` has **`0/5,943`** Level-0 hits (vs naive `180.1`) because $58 - 1 = 57 \equiv 0 \pmod 3$; all `7` pairs snap to `gcd(x,6)=1`-adjusted expectations, yielding **`38` exact Level-1 Iwasawa-zero hits** (`v_p(L_p) \ge 2`) across `5/7` pairs and `0` Level-2 hits. **Mirimanoff Gate-0 jewel:** `5x+1 {1, 3}` is the **sole** pure `q_p = 0` cycle across `5x+1` (`p = 11`, iff $q_p(3)=0$!). **Wieferich cycle telescoping:** **`402/402`** (`p=1093`) and **`405/405`** (`p=3511`) coprime cycles telescope identically to **`0 mod p` (`100.00%`, `0` errors)**! $W(\mathbb{F}_3)$ cycle density (`0.75661`) matches primitivity-matched baseline (`0.75807`) and exact finite-length law $\frac{2}{3}+\frac{2}{3\bar L} = 0.7569$ to `4` digits. | `[P]` `[C]` `[H]` |

---

## 1. Part 1 — $p$-Adic Witt Vectors $W(\mathbb{F}_p)$, Teichmüller Lifts $\omega_p(x_t)$, & Mod-$p^2$ Karp Census (`p1_witt_teichmuller.c`)

### 1.1 Exact Balanced-Ternary Witt Shift Laws in $W(\mathbb{F}_3)$ (`[P]` + `[C]`)

Every $p$-adic integer $x \in \mathbb{Z}_p$ admits a unique Teichmüller–Witt expansion
$$x = \sum_{k=0}^\infty \omega_p(w_k(x)) \, p^k, \qquad w_k(x) \in \{0, 1, \dots, p-1\}, \quad \omega_p(a)^p = \omega_p(a) \equiv a \pmod p.$$

**Theorem 300.1 (Balanced-Ternary $W(\mathbb{F}_3)$ Verschiebung Shift Laws, `[P]`):**
*For $p = 3$, the Teichmüller lifts are exact rational integers $\omega_3(0) = 0$, $\omega_3(1) = +1$, $\omega_3(2) = -1$, so $W(\mathbb{F}_3)$ on $\mathbb{Z}$ coincides identically with balanced ternary. Writing $W_3(x) = (\epsilon_0, \epsilon_1, \dots)$ with $\epsilon_k = \omega_3(w_k(x)) \in \{-1, 0, +1\}$, every integer $x \in \mathbb{Z}$ obeys the **zero-carry Verschiebung shift laws***
$$W_3(3x + 1) = (+1, \epsilon_0, \epsilon_1, \dots), \qquad W_3(3x - 1) = (-1, \epsilon_0, \epsilon_1, \dots),$$
*and consequently the $L^1$ balanced-ternary Witt weight $s_{W_3}(x) := \sum_k |\epsilon_k|$ and signed digit sum $\sigma_{W_3}(x) := \sum_k \epsilon_k$ satisfy*
$$s_{W_3}(3x \pm 1) = s_{W_3}(x) + 1, \qquad \sigma_{W_3}(3x \pm 1) = \sigma_{W_3}(x) \pm 1.$$

*Proof.* Since $x = \sum_{k \ge 0} \epsilon_k 3^k$ with $\epsilon_k \in \{-1, 0, +1\}$, multiplying by $3$ and adding $\pm 1 \in \{-1, +1\}$ yields $3x \pm 1 = (\pm 1)\cdot 3^0 + \sum_{k \ge 0} \epsilon_k 3^{k+1}$, whose coefficients already lie in $\{-1, 0, +1\}$. By uniqueness of the Teichmüller–Witt expansion, no carry occurs at any coordinate $k \ge 0$. $\square$

**Exact Verification & Witt-Weight Drift (`[C]`, `p1_witt_teichmuller.c`):**
- Shift laws verified across **`500,000` consecutive odd integers** ($x = 1, 3, \dots, 999{,}999$): `err(3x+1) = 0`, `err(3x-1) = 0`, `err(wt/sum) = 0`.
- Balanced-ternary Witt-weight drift $\Delta s_{W_3}(x_t) = s_{W_3}(x_{t+1}) - s_{W_3}(x_t)$ across `500,000` odd steps per map:

| Map | Consecutive Odd `[3, 10^6]` $\mathbb{E}[\Delta s_{W_3}]$ | Unfiltered 50-bit Odd $\mathbb{E}[\Delta s_{W_3}]$ / $\mathbb{E}[\Delta \sigma_{W_3}]$ | Stationary $\gcd(x,6)=1$ 50-bit $\mathbb{E}[\Delta s_{W_3}]$ (`a=1 / a=2 / a=3 / a\ge 4`) |
|---|---:|---:|---|
| `3x+1` | `+0.06882` | `+0.15870` / `-0.57270` | **`-0.27326`** (`+0.2740` / **`-0.7070`** / `-0.1950` / `-1.6764`) |
| `3x-1` | `+0.06880` | `+0.15897` / `+0.09506` | **`-0.27342`** (`+0.2768` / **`-0.7082`** / `-0.1979` / `-1.6917`) |
| `3x+5` | `+0.06881` | `+0.15420` / `+0.08122` | **`-0.19909`** (`+0.2799` / `-0.2054` / **`-0.7164`** / `-1.6030`) |
| `5x+1` | `+0.03278` | `-0.01929` / `+0.18852` | **`-0.52419`** (`-0.2673` / `-0.1217` / `-1.1823` / `-1.6968`) |

Two crisp $W(\mathbb{F}_3)$ structural signatures appear in the table:
1. **The `$3 \nmid x_{t+1}$` `+1/3` Selection Jump (`[P]`):** For unfiltered random odd $x$, $\Pr(3 \mid x) = 1/3$ forces $\epsilon_0(x) = 0$ one-third of the time, whereas $3 \nmid T_{3x\pm d}(x)$ forces $|\epsilon_0(x_{t+1})| = 1$ always, adding $+1/3$ to the raw size-scaling drift $-\frac{2}{3}(2\log_3 2 - 1) = -0.17457 \implies +1/3 - 0.17457 = \mathbf{+0.15876}$, matching observed `+0.15870` (`3x+1`) and `+0.15897` (`3x-1`) to 4 digits! Removing $3 \mid x$ restores negative stationary drift (`-0.273`).
2. **Exact Second-Digit $w_1(x')=0$ Resonance Swap (`3x+1` vs `3x+5`):** On $\gcd(x,6)=1$, `3x+1` drops sharply at **`a=2`** (`-0.7070` vs `-0.1950` at `a=3`), whereas `3x+5` swaps this drop to **`a=3`** (`-0.2054` at `a=2` vs **`-0.7164`** at `a=3`) — because $(3x+1)/4 \equiv 1 \pmod 9$ forces $w_1(x') = 0$ on `a=2` for $x \equiv 1 \pmod 3$, while $(3x+5)/8 \equiv 1 \pmod 9$ shifts that exact $w_1(x')=0$ cancellation to `a=3`!

### 1.2 Exact Equivalence $w_1(x) \equiv -x \, q_p(x) \pmod p$ & Witt vs Base-$p$ Carry Explosion (`[P]` + `[C]`)

**Theorem 300.2 (Exact Witt-Coordinate / Fermat-Quotient Identity, `[P]`):**
*For every odd prime $p$ and every integer $x$ with $p \nmid x$, let $q_p(x) := (x^{p-1} - 1)/p \bmod p$ be the Fermat quotient and $w_1(x) \in \{0, \dots, p-1\}$ the second Teichmüller–Witt coordinate in $x = \omega_p(w_0(x)) + \omega_p(w_1(x)) p + O(p^2)$. Then*
$$w_1(x) \equiv -x \, q_p(x) \pmod p, \qquad \text{and hence} \qquad w_1(x) = 0 \iff q_p(x) \equiv 0 \pmod p \iff x^{p-1} \equiv 1 \pmod{p^2}.$$
*(When $p \mid x$, $w_0(x) = 0$ and $w_1(x) \equiv x/p \pmod p$, so full $\{w_1(x) = 0\} \subset \mathbb{Z}/p^2\mathbb{Z}$ has exact size $p$ [density $1/p$]: the $p-1$ Teichmüller lifts $\mu_{p-1}$ plus $0 \pmod{p^2}$.)*

*Proof.* Reducing $x \equiv \omega_p(w_0) + p w_1 \pmod{p^2}$ and using $\omega_p(w_0)^{p-1} = 1$ in $\mathbb{Z}_p$ together with the binomial expansion modulo $p^2$:
$$x^{p-1} \equiv \omega_p(w_0)^{p-1} + (p-1)\omega_p(w_0)^{p-2} p w_1 \equiv 1 - p \, \omega_p(w_0)^{-1} w_1 \equiv 1 - p \, x^{-1} w_1(x) \pmod{p^2}.$$
Subtracting $1$ and dividing by $p$ gives $q_p(x) \equiv -x^{-1} w_1(x) \pmod p$, i.e., $w_1(x) \equiv -x \, q_p(x) \pmod p$. Since $p \nmid x$, $w_1(x) = 0 \iff q_p(x) \equiv 0 \pmod p$. $\square$

**Exact Certification (`[C]`):** Verified with **`0` errors across all `495,359` coprime integers** $1 \le x < 50{,}000$, $p \nmid x$, across all `11` primes $p \in \{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37\}$.

**Witt $W(\mathbb{F}_p)$ vs. Ordinary Base-$p$ Carry Rate Dichotomy under `x -> 3x+1` (`[C]`):**
Comparing exact Hensel-lifted $W_5(\mathbb{F}_p)$ Witt coordinates against ordinary base-$p$ digits across `50,000` odd inputs (`k = 1..4`):

| Prime $p$ | Exact `k=0->1` Base-$p$ Carry | Exact `k=0->1` Witt Carry | Multi-Digit `k=1..4` Base-$p$ (`3x+1`) | Multi-Digit `k=1..4` Witt (`3x+1`) | Structural Mechanism |
|---:|---:|---:|---:|---:|---|
| **`3`** | `2/3` (`66.67%`) | **`0/3` (`0.00%`)** | `0.000%` (base `3x-1`: `37.038%`) | **`0.000%`** (Witt `3x-1`: **`0.000%`**) | Multiplication by `3` is exact Verschiebung $V$! |
| `5` | `3/5` (`60.00%`) | `4/5` (`80.00%`) | `65.280%` | **`81.640%`** (`+16.36%`) | Nonlinear Witt polynomials approach $(p-1)/p$ |
| `7` | `5/7` (`71.43%`) | `6/7` (`85.71%`) | `67.971%` | **`85.608%`** (`+17.64%`) | Base-$p$ carries stay in $\{0,1,2\}$ ($\approx 2/3$) |
| `11` | `7/11` (`63.64%`) | `9/11` (`81.82%`) | `65.730%` | **`86.753%`** (`+21.02%`) | Witt carries spread quasi-uniformly over $\mathbb{F}_p$ |
| `13` | `9/13` (`69.23%`) | `10/13` (`76.92%`) | `66.081%` | **`87.915%`** (`+21.83%`) | Monotone $(p-1)/p$ Witt carry explosion |

### 1.3 Exhaustive Zero-Float Mod-$p^2$ Witt-Zero / Fermat-Quotient Karp Census (`3 \le p \le 37`, All 4 Maps)

Using our **zero-float Lawler–Dinkelbach exact rational minimum-cycle-ratio + integer potential $\Phi$ verifier** on the coupled automaton mod $p^2 \cdot 2^M$ (`M = 4`, auto-refined to `M = 6` on near-kills, with exact 0-step `TAIL` gadget, exact arbitrary-precision $2^A > q_0^B$ comparison, and exact finite-exception check up to $X_{\max}$), we audited all **`308` cases** (`11` primes $\times$ `7` predicates $\times$ `4` maps) with **`0` $\Phi$-violations**, discovering **three exact structural theorems** and **one sharp referee refutation**:

**Theorem 300.3 (Teichmüller Fixed-Point, $3x\pm 1$ Quadratic Duality, & Mod-24 Tangent-Line Obstruction, `[P]`):**
1. **Teichmüller Fixed-Point Pinning (`w_1 = 0` / `q_p = 0`):** For any map $q_0 x + d$ and odd prime $p \nmid q_0$, the $a$-step $2$-adic fixed point $u_a^* = -d/(q_0 - 2^a)$ lies in $\{w_1 = 0\}$ iff $q_p(d) \equiv q_p(q_0 - 2^a) \pmod p$. Consequently:
   - On **`3x+1`** ($u_1^* = -1$) and **`3x-1`** ($u_1^* = +1$): $\omega_p(\mp 1) = \mp 1 \implies w_1(\mp 1) = 0$ for **EVERY odd prime $p$**, forcing $\mu^*(w_1=0) = \mu^*(q_p=0) = 1/1$ unconditionally for all $p$ (no finite-modulus kill is possible!).
   - On **`3x+5`** ($u_1^* = -5, u_2^* = +5, u_3^* = +1$): $u_1^*, u_2^* \notin \{w_1 = 0\}$ for all non-base-5-Wieferich primes ($p \notin \{20771, 40487, \dots\}$), while $u_3^* = +1$ always has $w_1(1) = 0$ — **unconditionally killing `q_p=0` at $\mu^* = 3/1$ (sole exception `{1}`) and `w_1=0` for ALL `11/11` primes $3 \le p \le 37$** (at $p=7$, `w_1=0` drops to `5/3` with second finite exception `{19, 31, 49}` where $7^2 \mid 49$!).
   - On **`5x+1`** ($u_1^* = -1/3, u_2^* = -1$): $u_2^* = -1$ forces $\mu^* \le 2/1 < \log_2 5$ for every $p$, and $u_1^* = -1/3$ lies in $\{w_1=0\}$ **iff $q_p(3) \equiv 0 \pmod p$ ($p$ is a Mirimanoff prime!)**, explaining why **`p = 11` is the UNIQUE prime in $3 \le p \le 37$ where `5x+1` `w_1=0` / `q_p=0` drops from `2/1` to `1/1`**!
2. **Mod-24 Tangent-Line Obstruction (`w_1 \neq 0`, `q_p \in \mathrm{QR}/\mathrm{QNR}`, `w_1 \in \mathrm{QR}/\mathrm{QNR}` on `3x \pm 1`):** Around $u_1^* = \mp 1$, the $a = 1$ map acts on the $p$-adic tangent line $x = \mp 1 + k p \pmod{p^2}$ ($k \in \mathbb{F}_p^\times$, where $w_1(x) = k$ and $q_p(x) = \pm k$) by exact multiplication $k \mapsto \frac{3}{2} k \pmod p$. Hence:
   - For **every prime $p \ge 5$**, $p \nmid 3/2 \implies w_1 \neq 0$ retains a tangent-line $a = 1$ cycle ($\mu^* = 1/1$)!
   - For **every prime $p \ge 5$ with $(\frac{6}{p}) = +1$** ($p \equiv \pm 1, \pm 5 \pmod{24}$: `p = 5, 19, 23, 29`), $(\frac{3/2}{p}) = +1$ preserves $\mathrm{QR}_p$ and $\mathrm{QNR}_p$ on every $a=1$ step, forcing $\mu^* = 1/1$ on **ALL FOUR** classes (`qp_QR`, `qp_QNR`, `w1_QR`, `w1_QNR`)!
   - **ONLY primes with $(\frac{6}{p}) = -1$** ($p \equiv \pm 7, \pm 11 \pmod{24}$, plus $p=3$: `3, 7, 11, 13, 17, 31, 37`) flip $\mathrm{QR}_p \leftrightarrow \mathrm{QNR}_p$ on every tangent-line $a=1$ step, breaking $\mu^* = 1/1$ and producing **100% of all `3x ± 1` kills**!
3. **Exact `3x+1` $\leftrightarrow$ `3x-1` Quadratic Duality:** Because $x \mapsto -x$ conjugates `3x+1` to `3x-1` with $q_p(-x) = q_p(x)$ (even!) and $w_1(-x) = -w_1(x)$ (odd!), **`qp_QR` and `qp_QNR` have identical $\mu^*$ on `3x+1` and `3x-1` for all $p$**, while **`w1_QR` and `w1_QNR` are identical for $p \equiv 1 \pmod 4$ and EXACTLY SWAPPED for $p \equiv 3 \pmod 4$**!

**Referee Refutation #1 (`p = 3, w_1(x_t) \neq 0` on `3x+1`, `[P]`+`[C]`):**
At $p = 3$, $3/2 \equiv 0 \pmod 3$ kills the tangent-line $a=1$ loop, and $x \equiv 2 \pmod 3$ indeed forces $a_t \ge 2$ inside $w_1(x_t) \neq 0$. A naive argument might hope that $(a_t, a_{t+1}) = (1, 2)$ is blocked, giving $\mu^* = 2$. **Refuted:** writing $x = 8k + 3$, $x' = (3x+1)/2 = 12k + 5 \equiv 1 \pmod 8$ whenever $k$ is **odd**, allowing $a(x') = 2$! Specifically, `139 -> 209 -> 157` realizes `4 (mod 9) --a=1--> 2 (mod 9) --a=2--> 4 (mod 9)` entirely inside $w_1(x) = 1 \in \mathrm{QR}_3$, so `w1!=0` and `w1_QR` both **survive at exact $\mu^* = 3/2 < \log_2 3$**! Meanwhile, `w1_QNR` (`4/1`), `qp_QR` (`3/1`), and `qp_QNR` (`5/2`) are all **unconditionally killed with `0` exceptions**.

**Complete Zero-Float `3x+1` & `3x+5` Kill Summary (`p1_witt_teichmuller.c`, `62/308` kills, `0` $\Phi$-violations):**

| $p$ | $(\frac{6}{p})$ | `3x+1`: `w1=0` / `w1!=0` | `3x+1`: `qp_QR` / `qp_QNR` | `3x+1`: `w1_QR` / `w1_QNR` | `3x+5`: `w1=0` / `qp=0` | `5x+1`: `w1=0` / `qp_QR,QNR` |
|---:|:---:|---|---|---|---|---|
| `3` | `0` | `S 1/1` / `S 3/2` | **`K 3/1(0)` / `K 5/2(0)` [BILAT]** | `S 3/2` / **`K 4/1(0)`** | **`K 3/1(1)` / `K 3/1(1)`** | `S 2/1` / **`K 6/1, 4/1` [BILAT]** |
| `5` | `+1` | `S 1/1` / `S 1/1` | `S 1/1` / `S 1/1` | `S 1/1` / `S 1/1` | **`K 3/1(1)` / `K 3/1(1)`** | `S 2/1` / `S 1/1, 2/1` |
| `7` | `-1` | `S 1/1` / `S 1/1` | **`K 5/2(0)` / `K 7/3(0)` [BILAT]** | `S 4/3` / **`K 2/1(0)`** | **`K 5/3(1,19)` / `K 3/1(1)`** | `S 2/1` / `S 1/1, 1/1` |
| `11` | `-1` | `S 1/1` / `S 1/1` | **`K 2/1(0)`** / `S 3/2` | **`K 2/1(0)` / `K 16/9(0)` [BILAT]** | **`K 3/1(1)` / `K 3/1(1)`** | **`S 1/1` [MIRI!]** / `S 5/3, 3/2` |
| `13` | `-1` | `S 1/1` / `S 1/1` | `S 7/5` / **`K 22/13(0)`** | **`K 7/4(0)`** / `S 10/7` | **`K 3/1(1)` / `K 3/1(1)`** | `S 2/1` / `S 2/1, 1/1` |
| `17` | `-1` | `S 1/1` / `S 1/1` | `S 3/2` / `S 3/2` | `S 3/2` / **`K 29/17(0)`** | **`K 3/1(1)` / `K 3/1(1)`** | `S 2/1` / `S 4/3, 1/1` |
| `19,23,29` | `+1` | `S 1/1` / `S 1/1` | `S 1/1` / `S 1/1` | `S 1/1` / `S 1/1` | **`K 3/1(1)` / `K 3/1(1)`** | `S 2/1` / all `S` |
| `31` | `-1` | `S 1/1` / `S 1/1` | `S 7/6` / `S 19/13` | `S 19/13` / `S 33/23` | **`K 3/1(1)` / `K 3/1(1)`** | `S 2/1` / `S 1/1, 4/3` |
| `37` | `-1` | `S 1/1` / `S 1/1` | `S 3/2` / `S 17/12` | `S 24/17` / `S 19/13` | **`K 3/1(1)` / `K 3/1(1)`** | `S 2/1` / `S 4/3, 1/1` |

*(Key Teichmüller highlight: at **$p = 11$**, `q_p \in \mathrm{QNR}_{11}` survives at `3/2`, yet the Teichmüller twist $w_1(x) \equiv -x q_{11}(x) \pmod{11}$ **unlocks an unconditional zero-exception bilateral kill** on BOTH `w1_QR` (`2/1`) and `w1_QNR` (`16/9`)! At **$p = 17$**, `w1_QNR` is similarly killed at `29/17` (`0` exceptions) while both `qp_QR` and `qp_QNR` survive at `3/2`! Across all 4 maps: `3x+1` `12/77` kills, `3x-1` `12/77` kills [exact Theorem 300.3.3 swap], `3x+5` `34/77` kills [incl. bilateral `p=5` on both `qp` and `w1`], `5x+1` `4/77` kills [bilateral at `p=3`].)*

---

## 2. Part 2 — Exact Kubota–Leopoldt $L_p(1-n,\omega^{2k})$, Hensel-Lifted $p$-Adic Iwasawa Zeros $s_0 \in \mathbb{Z}_p$, & Unit-Residue Karp Locks (`p2_iwasawa_kubota_leopoldt.py` + `p2_iwasawa_karp.c`)

### 2.1 Exact $\mathbb{Z}/p^4\mathbb{Z}$ Iwasawa Power Series & Hensel-Lifted Zeros (`[P]` + `[C]` + `[R]`)

By the **Kubota–Leopoldt interpolation theorem (`[R: 1964]`)**, for every odd prime $p$ and even $n \ge 2$ with $n \equiv 2k \pmod{p-1}$,
$$L_p(1 - n, \omega^{2k}) = -\bigl(1 - p^{n-1}\bigr)\frac{B_n}{n}, \qquad \text{so at odd } x_t:\quad L_p(-x_t, \omega^{x_t+1}) = -\bigl(1 - p^{x_t}\bigr)\frac{B_{x_t+1}}{x_t+1}.$$
For $2k \not\equiv 0 \pmod{p-1}$, Iwasawa (`[R: 1969]`) proved $L_p(s, \omega^{2k}) = f_{p,2k}((1+p)^s - 1)$ for a unique power series $f_{p,2k}(T) = \sum_{j=0}^\infty a_j T^j \in \mathbb{Z}_p[[T]]$, and **Ferrero–Washington (`[R: 1979]`)** proved $\mu_{p,2k} = 0$.

**Theorem 300.4 (Exact $p$-Adic Valuation Tower Along a Simple Iwasawa Branch $\lambda_{p,2k}=1$, `[P]`):**
*Suppose $(p, 2k)$ is an irregular pair with $\mu = 0$ and Weierstrass degree $\lambda_{p, 2k} = 1$ (so $v_p(a_0) = 1$, $v_p(a_1) = 0$, and $f_{p,2k}(T) = u(T)(T - T_0)$ with $u(T) \in \mathbb{Z}_p[[T]]^\times$ and unique zero $T_0 = (1+p)^{1-s_0} - 1 \in p\mathbb{Z}_p$). Then for every positive integer $n \equiv 2k \pmod{p-1}$,*
$$v_p\bigl(L_p(1 - n, \omega^{2k})\bigr) = v_p\bigl((1+p)^{s_0 - n} - 1\bigr) = 1 + v_p(n - s_0).$$
*Hence along odd trajectories $x_t$ (putting $n = x_t + 1$), the Iwasawa singularity tower stratifies cleanly by exact moduli $p^r(p-1)$:*
- ***Level-0 ($v_p(L_p) \ge 1$):** $x_t + 1 \equiv 2k \pmod{p-1}$ (modulus $p-1$, classical Kummer fiber of `C268`);*
- ***Level-1 Iwasawa-Zero Attraction ($v_p(L_p) \ge 2$):** $x_t + 1 \equiv 2k \pmod{p-1} \land x_t + 1 \equiv s_0 \pmod p$ (exact modulus $p(p-1)$);*
- ***Level-2 Iwasawa-Zero Singularity ($v_p(L_p) \ge 3$):** $x_t + 1 \equiv 2k \pmod{p-1} \land x_t + 1 \equiv s_0 \pmod{p^2}$ (exact modulus $p^2(p-1)$).*

*Proof.* Since $u(T) \in \mathbb{Z}_p[[T]]^\times$ is a unit for every $T \in p\mathbb{Z}_p$ and $(1+p)^{1-n} \in 1 + p\mathbb{Z}_p$ is a unit, $v_p(f_{p,2k}((1+p)^{1-n}-1)) = v_p((1+p)^{1-n} - (1+p)^{1-s_0}) = v_p((1+p)^{s_0 - n} - 1)$. For any odd prime $p$ and $m \in \mathbb{Z}_p$, $v_p((1+p)^m - 1) = 1 + v_p(m)$ by lifting-the-exponent. $\square$

**Exact Zero-Float Computation & Independent Mazur–Voronoi Cross-Check (`[C]`, `p2_iwasawa_kubota_leopoldt.py`, `0.751s`):**
- **Exact rational $B_2 \dots B_{250}$** via Seidel tangent numbers (`B_{2k}/(2k) = (-1)^{k-1} T_k / (2^{2k}(2^{2k}-1))`): verified `B_{12} = -691/2730` and $p \mid \operatorname{num}(B_{2k})$ for all `7` irregular pairs.
- **Regular Controls $p \in \{3, 5, 7, 11, 13\}$:** Across all `125` odd $x \in [1, 249]$, **`0` errors** on $v_p(L_p(-x, \omega^{x+1})) = 0$ (all `352` non-pole points) and $v_p(L_p) = -1 - v_p(x+1)$ (all `273` pole points); all non-trivial Iwasawa series certified $\mu = 0, \lambda = 0$ with `0` holdout errors mod $p^4$.
- **All `7` Canonical Irregular Pairs** (including **both** pairs at index-2 irregular prime `p = 157`): every pair satisfies $\mu = 0, \lambda_{p,2k} = 1$, `0` holdout errors mod $p^4$ on $m = 6, 7$, AND **`0` errors** on the completely independent Mazur–Voronoi congruence $(1-c^n) L_p(1-n,\omega^n) \equiv \frac{1}{2}\sum_{p\nmid b} (cb \bmod p^r)^{n-1}(2\lfloor cb/p^r\rfloor - (c-1)) \pmod{p^r}$ at BOTH $n_1^*$ and $n_2^*$ (`r = 2` for all `7` pairs, plus `r = 3` at `(37, 32)` confirming $L_{37}(1 - 37580, \omega^{32}) \equiv 0 \pmod{37^3}$!), with the independent Voronoi neighbor slope $(L_p(1-(n_1^*+p-1))/p) \bmod p$ matching $a_1 = f'_{p,2k}(T_0) \bmod p$ to the exact digit in `7/7` pairs:

| Irregular Pair `(p, 2k)` | $\mu, \lambda$ | $a_0/p, a_1 \bmod p$ | Exact Hensel-Lifted $s_0(p, 2k) \bmod p^4$ (Base-$p$ Digits $d_0+d_1 p+d_2 p^2+d_3 p^3$) | Level-1 CRT $x_1^* \bmod p(p-1)$ | Level-2 CRT $x_2^* \bmod p^2(p-1)$ | Indep. Voronoi Check |
|---|:---:|:---:|---|---:|---:|:---:|
| **`(37, 32)`** | `0, 1` | `14, 16` | `1,427,115` (`25 + 16p + 6p^2 + 28p^3`, mod $p^2$: `617`) | `283 mod 1,332` | `37,579 mod 49,284` | **`0 mod 37^2` & `0 mod 37^3`** (`nb=16`) |
| **`(59, 44)`** | `0, 1` | `39, 33` | `768,740` (`29 + 49p + 43p^2 + 3p^3`, mod $p^2$: `2,920`) | `913 mod 3,422` | `86,463 mod 201,898` | `0 mod 59^2` (`nb=33`) |
| **`(67, 58)`** | `0, 1` | `33, 46` | `20,116,223` (`9 + 15p + 59p^2 + 66p^3`, mod $p^2$: `1,014`) | `3,291 mod 4,422` | `153,639 mod 296,274` | `0 mod 67^2` (`nb=46`) |
| **`(101, 68)`** | `0, 1` | `85, 59` | `88,728,309` (`11 + 0p + 12p^2 + 86p^3`, mod $p^2$: **`11`**!) | `5,767 mod 10,100` | `581,467 mod 1,020,100` | `0 mod 101^2` (`nb=59`) |
| **`(103, 24)`** | `0, 1` | `102, 49` | `9,072,571` (`22 + 18p + 31p^2 + 8p^3`, mod $p^2$: `1,876`) | `227 mod 10,506` | `914,249 mod 1,082,118` | `0 mod 103^2` (`nb=49`) |
| **`(157, 62)`** | `0, 1` | `91, 109` | `148,962,093` (`22 + 52p + 77p^2 + 38p^3`, mod $p^2$: `8,186`) | `6,301 mod 24,492` | `3,557,641 mod 3,845,244` | `0 mod 157^2` (`nb=109`) |
| **`(157, 110)`** | `0, 1` | `48, 106` | `188,280,089` (`37 + 70p + 102p^2 + 48p^3`, mod $p^2$: `11,027`) | `11,497 mod 24,492` | `84,973 mod 3,845,244` | `0 mod 157^2` (`nb=106`) |

*(Note the striking arithmetic coincidence at `(101, 68)`: the $p^1$-digit of $s_0(101, 68)$ vanishes identically, so $s_0 \equiv 11 \pmod{101^2}$!)*

### 2.2 Exact Zero-Float Karp Certification of Iwasawa-Zero Towers & Kubota–Leopoldt Unit-Residue Locks (`p2_iwasawa_karp.c`, `0.008s`)

**Part 2.2A — All `7` Irregular Pairs $\times$ `3` Iwasawa Levels $\times$ `4` Maps (`84` tests, `0` $\Phi$-violations):**
- **`83 / 84` (`98.81%`) UNCONDITIONALLY KILLED** with **`0` finite exceptions** (`69` immediate 1-step exit `DAG(L=0)` kills, `14` exponential-order Karp kills)!
- On **`3x+1`**: **`21 / 21` (`100%`) KILLED** (`0` exceptions): `6/7` pairs are immediate 1-step `DAG`s at all three levels; `(59, 44)` requires monstrous jumps climbing the Iwasawa tower: **`28/1` (Level-0) $\to$ `84/1` (Level-1) $\to$ `28,504/1` (Level-2)**!
- **Strict `C300` Dominance Over `C268` (Sole Level-0 Survivor Upgraded by Iwasawa Level-1!):** The **sole** survivor across all `84` tests is **`3x+5` at `(37, 32)` Level-0** ($x_t \equiv 31 \equiv -5 \pmod{36}$, which contains `3x+5`'s $a=1$ fixed point `-5`, giving `SURV 1/1`). Climbing to **Iwasawa Level-1** ($x_t \equiv 283 \pmod{1332}$, where $283 \equiv 24 \not\equiv -5 \pmod{37}$ via $s_0(37,32) \equiv 25 \pmod{37}$) **breaks the `-5` lock and upgrades `3x+5 (37, 32)` to an immediate 1-step `KILL(DAG, L=0)`**! Similarly, `3x+5 (157, 62)` climbs `9/1 -> 129/1 -> 7,305/1`, and `5x+1 (59, 44)` climbs `5/1 -> 285/1 -> 18,149/1`.

**Part 2.2B — Kubota–Leopoldt Unit-Residue Locks (`p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 37\}`, `120` tests, `0` $\Phi$-violations):**

**Theorem 300.5 (`3x-1` Zero-Bilateral Obstruction vs. `3x+1` Pole-Exclusion Unlock, `[P]`):**
*On **`3x-1`**, for **every** prime $p \ge 5$, the $a = 1$ fixed point $x = +1$ evaluates to the non-zero regular branch $L_p(-1, \omega^2) \equiv -B_2/2 = -1/12 \pmod p$. Consequently, whichever of $\{\mathrm{QR}_p, \mathrm{QNR}_p\}$ contains $-1/12 \bmod p$ ($\mathrm{QR}_p$ iff $p \equiv 1 \pmod 3$; $\mathrm{QNR}_p$ iff $p \equiv 2 \pmod 3$) ALWAYS retains the $a = 1$ self-loop at $x \equiv +1 \pmod{p-1}$ (`SURV 1/1`), proving **`3x-1` admits ZERO bilateral Kubota–Leopoldt QR/QNR kills for all $p \ge 5$** (`0/10` certified!). Conversely, on **`3x+1`**, $x = -1$ sits at the simple **pole** $(p-1) \mid (x+1)$ and is excluded from BOTH QR and QNR, unlocking **`5/10` non-trivial bilateral zero-float kills** (`p = 11, 17, 23, 29, 37`)!*

| Prime $p$ | Branches (`QR:QNR:0`) | `3x+1`: Non-Pole | `3x+1`: `KL_QR` | `3x+1`: `KL_QNR` | `3x+1` Bilateral? | `3x-1` (`QR / QNR`) | `3x+5` (`QR / QNR`) | `5x+1` (`QR / QNR`) |
|---:|:---:|---|---|---|:---:|---|---|---|
| `5` | `0:1:0` | **`K 2/1(1)`** | EMPTY | **`K 2/1(1)`** | `YES` (1 empty) | `EMPTY / S 1/1` | `EMPTY / K 2/1(1)` | `EMPTY / S 1/1` |
| `7` | `2:0:0` | **`K 2/1(1)`** | **`K 2/1(1)`** | EMPTY | `YES` (1 empty) | `S 1/1 / EMPTY` | `S 1/1 / EMPTY` | `S 3/2 / EMPTY` |
| `11` | `2:2:0` | `S 1/1` | **`K 4/1(0)`** | **`K 2/1(1)`** | **`YES (NON-TRIV)`** | `S 1/1 / S 1/1` | `S 1/1 / K 3/1(1)` | `K 3/1(0) / S 1/1` |
| `13` | `2:3:0` | `S 3/2` | **`K 2/1(1)`** | `S 3/2` | no | `S 1/1 / S 3/2` | `K 3/1(1) / S 1/1` | `S 3/2 / S 4/3` |
| `17` | `3:4:0` | `S 4/3` | **`K(DAG)`** | **`K 2/1(1)`** | **`YES (NON-TRIV)`** | `K 3/1(0) / S 1/1` | `K 4/1(0) / S 1/1` | `S 3/2 / S 1/1` |
| `19` | `6:2:0` | `S 3/2` | `S 3/2` | **`K 4/1(0)`** | no | `S 1/1 / S 3/2` | `S 1/1 / K 2/1(5)` | `S 6/5 / K 4/1(0)` |
| `23` | `4:6:0` | `S 1/1` | **`K 3/1(0)`** | **`K 2/1(1)`** | **`YES (NON-TRIV)`** | `K 2/1(0) / S 1/1` | `K 2/1(5) / S 1/1` | `K 3/1(0) / S 1/1` |
| `29` | `7:6:0` | `S 1/1` | **`K 2/1(0)`** | **`K 2/1(1)`** | **`YES (NON-TRIV)`** | `K 4/1(0) / S 1/1` | `S 3/2 / S 1/1` | `S 1/1 / S 1/1` |
| `31` | `6:8:0` | `S 1/1` | `S 3/2` | **`K 4/1(0)`** | no | `S 1/1 / S 3/2` | `S 1/1 / K 2/1(5)` | **`K(DAG) / K 4/1(0)` [BILAT]** |
| `37` | `10:6:1` | `S 4/3` | **`K 2/1(1)`** | **`K 3/1(0)`** | **`YES (NON-TRIV)`** | `S 1/1 / K 3/1(0)` | **`K 2/1(1) / K 6/1(0)` [BILAT]** | `S 4/3 / S 2/1` |

*(Compare with `C268`/`C293`: whereas `C268` proved single-residue Kummer fibers $\beta_p \equiv c$ kill `61/68` classes, pooling half of all non-pole residues into full quadratic-character locks `KL_QR` / `KL_QNR` STILL kills **`17/20` non-pole quadratic locks on `3x+1`** — including **both** halves simultaneously at `p = 11, 17, 23, 29, 37`, with `0` nontrivial exceptions!)*

---

## 3. Part 3 — Exact Collatz Fermat-Quotient Logarithmic Step Law & Wieferich-Prime Collapse (`p3_fermat_quotient_wieferich.c`)

### 3.1 Exact Logarithmic Cocycle & Wieferich/Mirimanoff Collapse Theorems (`[P]` + `[C]`)

**Theorem 300.6 (Collatz Fermat-Quotient Logarithmic Cocycle & Wieferich Collapse, `[P]`):**
*Let $p$ be any odd prime. For every accelerated step $q_0 x_t + d = 2^{a_t} x_{t+1}$ with $p \nmid x_t(q_0 x_t + d)$:*
$$q_p(q_0 x_t + d) \equiv a_t \, q_p(2) + q_p(x_{t+1}) \pmod p.$$
*Consequently, on any cycle $C = (x_0, \dots, x_{K-1})$ of total $2$-adic weight $S = \sum_{t \in C} a_t$ coprime to $p$ ($p \nmid \prod_{t \in C} x_t(q_0 x_t + d)$),*
$$\sum_{t \in C} \bigl(q_p(q_0 x_t + d) - q_p(x_t)\bigr) \equiv S \, q_p(2) \pmod p.$$
1. ***(Wieferich-Prime Collapse, $p = 1093, 3511$):*** *Whenever $p$ is a Wieferich prime ($q_p(2) \equiv 0 \pmod p$), on **100% of coprime steps** $q_p(x_{t+1}) \equiv q_p(q_0 x_t + d) \pmod p$ **independent of $a_t$**, collapsing the conditional entropy $H(q_p(x_{t+1}) \mid x_t \bmod p^2) = \mathbf{0}$ bits identically; and on **100% of coprime cycles $C$**, $\sum_{t \in C}(q_p(q_0 x_t + d) - q_p(x_t)) \equiv 0 \pmod p$ identically.*
2. ***(Mirimanoff-Prime Collapse, $p = 11, 1006003$):*** *Whenever $p$ is a Mirimanoff prime ($q_p(3) \equiv 0 \pmod p$), $q_p(3x_t) \equiv q_p(x_t) \pmod p$ identically for all $p \nmid x_t$ (and for $p \mid d$, $q_p(3x_t + p d') \equiv q_p(x_t) - d'/(3x_t) \pmod p$).*

*Proof.* By Eisenstein's logarithmic law $q_p(uv) \equiv q_p(u) + q_p(v) \pmod p$ (since $(uv)^{p-1} \equiv (1+p q_p(u))(1+p q_p(v)) \equiv 1 + p(q_p(u)+q_p(v)) \pmod{p^2}$), $q_p(2^{a_t} x_{t+1}) \equiv a_t q_p(2) + q_p(x_{t+1}) \pmod p$. Subtracting $q_p(x_t)$ and summing around $C$ telescopes $\sum_C (q_p(x_{t+1}) - q_p(x_t)) = 0$, leaving $S q_p(2) \pmod p$. Setting $q_p(2) = 0$ yields (1); $q_p(3) = 0$ yields (2). $\square$

### 3.2 Exact Verification, Entropy Collapse, & Lag-1 Correlations (`[C]`, `p3_fermat_quotient_wieferich.c`, `5.322s`)

- **Zero-error exact identity checks:**
  - `q_p(2) = 0` verified directly at **`p = 1093`** and **`p = 3511`**; `q_p(3) = 0` verified directly at **`p = 11`** and **`p = 1,006,003`**.
  - **Mirimanoff checks** (`500,000` 58-bit odd seeds each): `p = 11` (`454,137` checks, **`0` errors**); `p = 1,006,003` (`499,998` checks, **`0` errors**).
  - **Trajectory-step checks** (`500,000` steps $\times$ `4` maps across `8` primes): `13,819,596` coprime step checks (**`0` errors**), including `3,996,455` $a_t$-independent Wieferich checks (**`0` errors**).
  - **Independent 60-bit seed checks** (`500,000` seeds $\times$ `4` maps $\times$ `8` primes): `14,000,000+` coprime step checks (**`0` errors**), including `3,995,436` Wieferich checks (**`0` errors**), and `50/50` canonical cycle telescoping checks (**`0` errors**).

**Exact Lag-1 Correlations (`N = 500,000` 60-Bit Odd Seeds) & Conditional Entropy $H(q_p(x_{t+1}) \mid x_t \bmod p^2)$:**

| Prime $p$ | `3x+1`: $r_1(q_p)$ ($z$) | `3x+1`: $r_1(w_1)$ ($z$) | `3x-1`: $r_1(q_p)$ / $r_1(w_1)$ | `3x+5`: $r_1(q_p)$ / $r_1(w_1)$ | `5x+1`: $r_1(q_p)$ / $r_1(w_1)$ | $H(q_p(x_{t+1}) \mid x_t \bmod p^2)$ (`3x+1`) |
|---:|---:|---:|---|---|---|---:|
| **`3`** | `-0.00152 (-0.88)` | `+0.00029 (+0.17)` | `+0.0018` / `+0.0018` | `-0.0019` / `-0.0008` | **`+0.2827 (+115.3\sigma)` / `-0.1457 (-59.4\sigma)`** | `1.378476` bits |
| **`5`** | `-0.00299 (-1.64)` | `+0.02698 (+14.79)` | `-0.0069` / **`+0.0991 (+54.3\sigma)`** | `+0.0158` / **`-0.1113 (-70.4\sigma)`** | `-0.0010 (-0.61)` / `-0.0006 (-0.39)` | `1.790797` bits |
| `7` | **`+0.05984 (+35.75)`** | `+0.02801 (+16.73)` | `+0.0591` / `+0.0270` | `+0.0588` / `-0.0119` | `+0.0585` / **`+0.1164 (+69.6\sigma)`** | `1.936253` bits |
| `11` | **`+0.03801 (+24.30)`** | `-0.02413 (-15.42)` | `+0.0399` / `-0.0210` | `+0.0022` / `-0.0101` | `+0.0423` / `+0.0452` | `1.993074` bits |
| `13` | `+0.02783 (+18.10)` | `+0.01567 (+10.19)` | `+0.0263` / `-0.0557 (-36.2\sigma)` | `+0.0070` / `-0.0410` | `-0.0185` / `+0.0237` | `1.996602` bits |
| `37` | `+0.02532 (+17.41)` | `-0.00524 (-3.61)` | `+0.0268` / `+0.0195` | `+0.0089` / `-0.0014` | `-0.0131` / `-0.0202` | `1.997146` bits |
| **`1093`** | `+0.00229 (+1.62)` | `+0.00215 (+1.52)` | `+0.0027` / `+0.0044` | `+0.0022` / `+0.0011` | `-0.0006` / `-0.0020` | **`0.000000` bits [WIEFERICH!]** |
| **`3511`** | `-0.00140 (-0.99)` | `+0.00255 (+1.81)` | `-0.0006` / `+0.0008` | `-0.0005` / `-0.0035` | `+0.0004` / `+0.0011` | **`0.000000` bits [WIEFERICH!]** |

**Exact Structural Explanations (`[P]`):**
1. **Entropy Collapse at Wieferich Primes:** For every non-Wieferich prime, $q_p(x_{t+1}) - q_p(q_0 x_t + d) \equiv -a_t q_p(2) \pmod p$ injects the full $\mathrm{Geom}(1/2)$ entropy $H(a_t \bmod p) \to 2.000000$ bits (`1.3788` at $p=3$, `1.7925` at $p=5$, `1.934` at $p=7$, `1.997` at $p=37$); at **both Wieferich primes $p = 1093, 3511$**, this collapses identically to **`0.000000` bits** across all `4` maps!
2. **$p = q_0$ Exact Erasure:** Because $q_0(x_0 + p x_1) + d \equiv q_0 x_0 + d \pmod{p^2}$ when $p = q_0$, $q_p(x_{t+1})$ and $w_1(x_{t+1})$ are **completely independent** of $x_1$ (and hence of $q_p(x_t), w_1(x_t)$), producing exact zero noise at `p=3` for `3x+1, 3x-1, 3x+5` (`|z| <= 1.11`) and at `p=5` for `5x+1` (`|z| <= 0.61`), while `5x+1` at `p=3` ($3 \nmid 5$) retains $x_1$ and spikes to **`+115.34\sigma`**!
3. **`3x+1` = `3x-1` Even Parity of $r_1(q_p)$ vs. Odd Symmetry Breaking of $r_1(w_1)$:** Since $q_p(-x) = q_p(x)$, $r_1(q_p)$ matches identically between `3x+1` and `3x-1` across all primes (`+0.0598 vs +0.0591` at `p=7`, `+0.0253 vs +0.0268` at `p=37`), whereas $w_1(-x) = -w_1(x)$ shifts the integer representative $\{0,\dots,p-1\}$ asymmetrically (`p=5`: `+0.027` vs `+0.099`; `p=13`: `+0.016` vs `-0.056`). By `p = 1093, 3511`, the $O(1/p)$ Dedekind–affine linear correlation decays below $1/\sqrt{N}$, showing that even with `0`-bit conditional entropy, $x_t \mapsto q_p(q_0 x_t + d)$ mixes linearly like a pseudorandom permutation mod $p$!

---

## 4. Part 4 — Complete `404`-Cycle (`5,943` Nodes) + `3` `5x+1`-Cycle Iwasawa / Witt / Wieferich Atlas & Tricentennial Barrier (`p4_404_cycles_iwasawa.c`)

Recovering all **`404`** primitive nontrivial ($K \ge 2$) positive cycles of $3x \pm d$ ($1 \le |d| \le 299$, $\gcd(d, 6) = 1$, $x_{\min} < 200{,}000$; exact **`5,943` odd nodes**, **`max K = 89`**, **`max x = 2,277,097`**) plus the **`3`** primitive `5x+1` cycles (`{1,3}`, `{13,33,83}`, `{17,43,27}`), and auditing every cycle (`0.540s`, **`0` Gate-0 consistency violations** across all `12 + 17 = 29` `3x+1` Karp kills):

### 4.1 Gate-0 Witt-Zero, Fermat-Quotient, & Kubota–Leopoldt Census (`[C]`)

- **Witt-Zero / Fermat-Quotient Gate-0 Hits (`404` `3x±d` cycles + `3` `5x+1` cycles):**
  - **Pure `w_1 = 0` (`3x±d`):** `1` at `p=3` (`d=+145, x0=1`), `1` at `p=5` (`d=+11, x0=1`), `2` at `p=7` (incl. `3x+5 {19, 31, 49}` where $7^2 \mid 49$!), `0` for all $11 \le p \le 37$.
  - **Mirimanoff Gate-0 Jewel on `5x+1`:** Across all `11` primes `p = 3..37`, the **SOLE** pure `w_1 = 0` and pure `q_p = 0` hit among the `3` `5x+1` cycles occurs at **`p = 11` on `{1, 3}`** — because $q_{11}(1) = 0$ AND **$q_{11}(3) = 0$** uniquely by Mirimanoff primality of $p = 11$!
  - **Pure `qp_QR` / `qp_QNR` / `w1_QR` / `w1_QNR`:** Non-vacuously populated across `d \neq 1` for every prime (e.g. `p=3`: `qp_QR` `1` [`d=+23, x0=7`], `qp_QNR` `2` [`d=+119, x0=5`]; `p=7`: `qp_QR` `1` [`d=+229`], `qp_QNR` `1` [`d=+281`]; `p=11`: `w1_QR` `3`, `w1_QNR` `11`; `p=13`: `qp_QR` `7` incl. `3x-1 {5,7}`), with **`0` violations** of every `3x+1` Karp kill!
- **Kubota–Leopoldt Unit-Residue Gate-0 Hits (`p = 5..37`):**
  - Every `3x+1` bilateral kill (`p = 11, 17, 23, 29, 37`) is **non-vacuously populated** once $d \neq 1$: e.g., `p=11` (`8` pure `KL_QR`, `5` pure `KL_QNR`; `5x+1`: `2` pure `KL_QNR`), `p=17` (`2` QR, `8` QNR), `p=23` (`3` QR, `19` QNR), `p=29` (`9` QR, `7` QNR), `p=37` (`18` QR, `1` QNR [`d=+23, x0=7`]). All `17` `3x+1` unit-residue kills have **`0` Gate-0 violations** on $d \equiv 1 \pmod{p-1}, x_{\min} > |d|$.

### 4.2 Exact Iwasawa-Zero Hits Across All `7` Irregular Pairs & Mod-3 Obstruction Theorem (`[P]` + `[C]`)

**Theorem 300.7 (Mod-3 Unconditional Zero-Hit Obstruction for $(p, 2k)$ with $p \equiv 2k \equiv 1 \pmod 3$, `[P]`):**
*Whenever an irregular pair $(p, 2k)$ satisfies $p \equiv 1 \pmod 3$ and $2k \equiv 1 \pmod 3$ — uniquely **$(67, 58)$** among our `7` canonical pairs — every integer $x$ with $v_p(L_p(-x, \omega^{x+1})) \ge 1$ ($x + 1 \equiv 2k \pmod{p-1}$) satisfies $x \equiv 2k - 1 \equiv 0 \pmod 3$, forcing $3 \mid x$. Therefore **ZERO nodes on ANY $3x \pm d$ ($3 \nmid d$) cycle and ZERO nodes at step $t \ge 1$ on ANY `3x+1` trajectory can ever enter the $(67, 58)$ Iwasawa branch**! Conversely, pairs with $p \equiv 1 \pmod 3$ and $2k \not\equiv 1 \pmod 3$ (`(37,32), (103,24), (157,62), (157,110)`) experience an exact **`1.5x` density boost** on $\gcd(x,6)=1$ nodes.*

| Irregular Pair | Mod-3 Filter | `Lv0` ($v_p \ge 1$) Obs / `gcd6`-Exp | `Lv1` ($v_p \ge 2$) Obs / `gcd6`-Exp | `Lv2` ($v_p \ge 3$) | Pure Cycles (`L0, L1`) | Explicit Level-1 ($v_p(L_p) \ge 2$) Cycle Witnesses |
|---|:---:|---:|---:|---:|:---:|---|
| **`(37, 32)`** | `1.5x` (`1 mod 3`) | `526` / `495.2` | **`21`** / `13.39` | `0` | `0, 0` | `x=283` (`d=+5 K=17, d=-115, d=+13`), `x=4279, 6943, 8275` (`d=-139`), `x=5611, 12271` (`d=-121`), … |
| **`(59, 44)`** | `1.0x` | `213` / `204.9` | **`2`** / `3.47` | `0` | `0, 0` | `x=913` (`d=+59 K=6` and `d=+263 K=21`); `5x+1` has `1` Lv0 hit (`x=43`) |
| **`(67, 58)`** | **`0.0x` (`3 | x`)** | **`0`** / **`0.0`** | **`0`** / **`0.00`** | `0` | `0, 0` | *Provably impossible on any `3 \nmid x` cycle node (Thm 300.7)!* |
| **`(101, 68)`** | `1.0x` | `155` / `118.9` | **`1`** / `1.18` | `0` | `0, 0` | `x=5767` (`d=+281, K=64`) |
| **`(103, 24)`** | `1.5x` (`2 mod 3`) | `177` / `174.8` | **`13`** / `1.70` | `0` | `0, 0` | `x=227` across `13` cycles (`d=-179, -115, +13, +167, +169, +199, +203, +217, ...`; small CRT witness `227`!) |
| **`(157, 62)`** | `1.5x` (`1 mod 3`) | `117` / `114.3` | **`1`** / `0.73` | `0` | `0, 0` | `x=6301` (`d=+143, K=80`) |
| **`(157, 110)`** | `1.5x` (`1 mod 3`) | `125` / `114.3` | `0` / `0.73` | `0` | `0, 0` | *(smallest witness `x=11497` not hit)* |

### 4.3 Wieferich Cycle-Sum Telescoping (`404 + 3 = 407` Cycles) & $W(\mathbb{F}_3)$ Weight Atlas (`[C]`)

- **Wieferich & General-$p$ Telescoping (`0` violations across ALL `407` cycles and ALL `8` primes!):**
  - **`p = 1093` ($q_{1093}(2) = 0$):** **`402 / 402` (`100.00%`)** coprime cycles telescope identically to **`0 mod 1093`** (`0` errors; `5` cycles contain a multiple of `1093`).
  - **`p = 3511` ($q_{3511}(2) = 0$):** **`405 / 405` (`100.00%`)** coprime cycles telescope identically to **`0 mod 3511`** (`0` errors; `2` cycles contain a multiple of `3511`).
  - Contrast non-Wieferich `p = 37` ($q_{37}(2) = 1$): `282/282` satisfy $\sum \equiv S \cdot 1 \pmod{37}$ (`0` errors), with only `1/282` (`0.35%`) summing to `0 mod 37`.
- **$W(\mathbb{F}_3)$ Balanced-Ternary Cycle Atlas (`5,943` nodes):**
  - `mean_W3_wt = 5.5916`, `mean_W3_len = 7.3904`, **`nonzero_digit_density = 0.75661`**, `mean_signed_sum = +0.6726` (`0` errors on $\sum_C \Delta s_{W_3} = 0$).
  - Matches primitivity-matched $\gcd(m, 6|d|) = 1$ size-matched baseline (`N = 118,860`: density **`0.75807`**, gap `-0.00146`) AND the exact finite-length $\gcd(x,3)=1$ analytic density $\frac{2}{3} + \frac{2}{3\bar L} = 0.6667 + 0.6667/7.3904 = \mathbf{0.7569}$ to `4` decimal places!
  - Extremes: sparsest $W(\mathbb{F}_3)$ cycle is `d=+269, K=5, x0=211` (density `0.5833`); densest is `d=-1, K=2, {5, 7}` (density `1.0000`); max single-node Witt weight is `13` (`x = 797,227`).

---

## 5. Tricentennial Honest Epistemic Barrier (`[H]`, Sealing Continent `300` / `Test 327`)

Milestone Continent `300` delivers genuine, self-contained `[P]`/`[C]` mathematical structure across four previously untouched $p$-adic arenas — exact $W(\mathbb{F}_3)$ Verschiebung shift laws, the $w_1(x) \equiv -x q_p(x) \pmod p$ equivalence, the Teichmüller fixed-point & Mod-24 tangent-line obstruction theorem (`12/77` `3x+1` kills including Teichmüller-unlocked bilateral `p=11`), exact $\mathbb{Z}/p^4\mathbb{Z}$ Hensel-lifted Iwasawa zeros across all `7` canonical irregular pairs (`83/84` Iwasawa-tower kills, Level-1 strictly upgrading `3x+5 (37, 32)` from `SURV 1/1` to `DAG`), `5` non-trivial bilateral Kubota–Leopoldt QR/QNR kills on `3x+1` vs `0` on `3x-1`, exact `0`-bit Wieferich conditional-entropy collapse & `100%` cycle telescoping (`402/402`, `405/405`), and the Mod-3 zero-hit obstruction at `(67, 58)`.

Yet **all four mechanisms confront the exact same Tricentennial $p$-Adic Haar-Mixing Barrier (`[H]`):**

| Mechanism / Invariant | Proven Exclusion Power | Exact Structural Wall Blocking Global `Collatz.Conjecture` |
|---|---|---|
| **$W(\mathbb{F}_p)$ Witt-Zero & Mod-$p^2$ Quadratic Locks** | Kills `12/77` `3x+1` classes (bilateral `qp` at `p=3,7`, bilateral `w1` at `p=11`) and `11/11` `3x+5` Witt-zero locks. | **Teichmüller Fixed-Point & Tangent-Line Pinning:** $\omega_p(-1) = -1$ traps $w_1=0$ at $\mu^*=1/1$ for every $p$; the tangent line $-1 + kp$ traps $w_1 \neq 0$ at $1/1$ for all $p \ge 5$ and all 4 QR/QNR classes whenever $(\frac{6}{p})=+1$; for $(\frac{6}{p})=-1$ and $p \ge 31$, mod-$p^2$ expansion dilutes the quadratic constraint below $\log_2 3$. |
| **Iwasawa-Zero Towers $s_0(p,2k) \in \mathbb{Z}_p$** | Kills `21/21` `3x+1` and `83/84` total irregular-pair locks (`69` immediate DAGs; Level-1 upgrades `3x+5 (37,32)`). | **Single-Class Measure Collapse:** Each Iwasawa level restricts $x_t$ to a single congruence class mod $p^r(p-1)$ (density $\le 1/(p(p-1)) \le 1/1332$). Generic orbits cross these classes at exact $\gcd(x,6)=1$ Haar frequency (`38` Level-1 hits across `5,943` cycle nodes) without ever locking inside them. |
| **Kubota–Leopoldt Unit-Residue Locks** | Kills `19/30` `3x+1` locks (`5` non-trivial bilateral QR/QNR kills at `p=11,17,23,29,37`). | **Pole Escape & Mixed-Character Survival:** Pure non-pole survives for all $p \ge 11$ (`1/1` at `p=11,23,29,31`), and generic orbits freely alternate between `KL_QR`, `KL_QNR`, and the simple pole $x_t \equiv -1 \pmod{p-1}$. |
| **Wieferich ($p=1093, 3511$) & $W(\mathbb{F}_3)$ Cocycle Laws** | Exact `0.000000`-bit entropy collapse and `100%` cycle telescoping (`402/402`, `405/405`); zero-carry $W(\mathbb{F}_3)$ shifts. | **Archimedean–$p$-Adic Decoupling:** Wieferich telescoping $\sum_C (q_p(3x_t+1)-q_p(x_t)) \equiv 0 \pmod p$ is an **identity** satisfied automatically by *every* coprime cycle (zero discriminative obstruction!), and $x_t \mapsto q_p(3x_t+1)$ mixes pseudorandomly ($|r_1| < 0.003$); in $W(\mathbb{F}_3)$, division by $2^{a_t}$ restores full carries and drives cycle Witt density (`0.75661`) identically onto the generic $\gcd(x,6)=1$ curve (`0.75807`). |

**Tricentennial Verdict (`Continent 300 / Test 327`):** Iwasawa theory, Kubota–Leopoldt $p$-adic $L$-functions, Teichmüller characters, Fermat quotients, and $W(\mathbb{F}_p)$ Witt arithmetic yield rich exact algebraic laws and substantial bilateral zero-float Karp exclusions, but every finite-$p$ Iwasawa/Witt invariant ultimately factors through finite-modulus congruence automata mod $p^r(p-1)$ or $p^2 \cdot 2^M$ — where the $2$-adic fixed point $u^* = -1$ and coprime Haar mixing prevent global obstruction of `Collatz.Conjecture`. Fast-kill complete; `0` LOC Lean formalization warranted.
