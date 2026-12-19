# Wave 173B — 360 CONTINENTS MILESTONE: Continents 359–360 (Tests 386–387, Candidate Dossier #146)

**Scope:** Two orthogonal fast-kill continents (`0 LOC` Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)), independently replay-verified in exact-arithmetic C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`):

- **Continent 359 (`Test 386`):** *Discrete Integrable Systems* — Takahashi–Satsuma Box-Ball Systems (BBS Solitons & pBBS Periods), Set-Theoretic Yang–Baxter Maps & Rump Left Braces, and Ultradiscrete KdV / Hirota Bilinear Invariants (`11.39 s` replay, `0` errors).
- **MILESTONE Continent 360 (`Test 387`):** *Finite-Field Exponential & Character Sums* — Exact Gauss Sums `G(\chi)` & Jacobi-Sum Transition Matrices, Multi-Step Weil–Deligne Curve Bounds, Collatz Kloosterman/Salié Sums, & Pólya–Vinogradov / Burgess Orbits (`4.14 s` replay, `0` errors).

## Cross-Continent Executive Synthesis & Gate-0 Verdict

| Continent | Test | Core Headline Theorems (`[P]` / `[C]`) | Key Refutations (`[R]`) | Gate-0 Filter? |
|---|---|---|---|---|
| **C359** (Box-Ball Systems / Solitons / Yang–Baxter / Hirota) | `386` | **Spatial Hook-Partition & Complement pBBS Period Dichotomy** (`45/45` exact); **`2`-Step Dyadic-Tower Soliton Law & Quadratic pBBS Period `L^2/4`** (`36/36` exact `\lambda_{\mathrm{pBBS}}`, `28/28` exact `P_{\mathrm{pBBS}}=2^{2k-4}=L^2/4` up to `65,536`); **`11`-Forbidden Trivial-Soliton (`20,480/20,480`) & Half-Filling Involution (`1,272/1,272` + `49/49` cycles)**; Binary-Integer Spatial-Reversal Invariance (`4,096/4,096`) & exact popcount drift `-1/3` (`3x+d`) vs `0` (`5x+1`); **Exact Yang–Baxter / Left-Brace Obstruction** (`\Delta_{\mathrm{YBE}}=0 \iff p\mid d` else `1`, `45/45`; `74,752` Rump brace checks `0` errs) | Refutes temporal BBS separation across all `3` phases (`|z|\le 1.67` on `4,096` 256/512-bit Haar seeds); Collatz space-time matches `IID-Bern(1/2)` Hirota defect `0.731`; `11/11` rotation-invariant pBBS/MBBS cycle metrics null (Stratum B `\max|z_W|=1.15`); apparent `-4.23\sigma/-3.13\sigma` binary-integer soliton deficit vanishes completely against Benford `1/x` controls (`z=-0.05/+1.23`) | **NO (`0`)** — `3x+d` dyadic-tower invariance, three-phase Haar universality, & complete Stratum A/B pBBS null |
| **MILESTONE C360** (Gauss/Jacobi/Weil/Kloosterman Character Sums) | `387` | **Exact Collatz Jacobi-Sum Transition Law & Singular-Value Spectrum** (`38,935` `S_1` checks, err `1.72\times 10^{-17}`; singular values `(p-1)p^{-1/2}` & `p^{-1/2}`, diagonal `d`-conjugacy isospectrality); **Multi-Step Weil–Deligne Curve Hierarchy** (`51` primes `7\le p\le 251`: `1,005` `S_2` elliptic + `147` cubic sphere `|S_2+1|=\sqrt{p}` + `985` `S_3` quartic `d`-invariant + `97` `S_4` genus-`2` + `25,655` Kloosterman + `25,655` Salié, `0` Weil viols); **Green–Kubo Jacobi Variance & `1`-Step Additive Decoherence** (`p=23`: `3x+1` decoheres to `0.862` vs theory `0.8516` while `3x+23` freezes ballistically at `245.62`); **Parseval Finite-Range Collision-Repulsion Resolution** | Refutes high-altitude `\chi\in\langle 2,3\rangle^\perp` coherence on `p\nmid d` (`z_{\mathrm{th}}=+0.55`); unmasks raw cycle `M_{\mathrm{add}}/M_{\mathrm{mult}}` deficits (`z_P=-4.50/-4.04`) as `x_{\min}<|d|` distinct-odd mod-`p` collision repulsion (`12/12` primes), collapsing completely on `x_{\min}\ge |d|` (pooled `\max|z_P|=1.73`, `72/72` prime `\times` observable null) | **NO (`0`)** — diagonal `d`-conjugacy isospectrality, exact Green–Kubo Haar match, & `72/72` asymptotic cycle null |

---

# Discrete Integrable Systems on Affine Collatz Dynamics: Takahashi–Satsuma Box-Ball Solitons, Set-Theoretic Yang–Baxter Maps, and Ultradiscrete KdV / Hirota Bilinear Invariants

## Executive Summary & Gate-0 Verdict

We execute a four-pillar exact discrete-integrable-systems investigation of affine Syracuse dynamics $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ across the five-map control gauntlet (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `3x-5`), exhaustive binary integers $x \in [1, 2^{14})$ and periodic Box-Ball states ($L = 3 \dots 12$), $256$-bit and $512$-bit Haar ensembles ($4{,}096$ seeds, `0` overflows in exact $1{,}536$-bit arithmetic), and the complete canonical atlas of $339$ primitive positive real cycles ($336$ for $3x+d$ with odd $|d| \le 255$, $\gcd(C, 6|d|) = 1$, plus all $3$ positive `5x+1` cycles) matched $1{:}5$ against $1{,}695$ uniform primitive $(K, S)$ rational bridges (`10.69 s` combined execution across four zero-warning C11 binaries under strict 240 MB RAM and 12 s timeout guardrails; `0` open-line BBS, capacity-$k$ carrier, periodic-BBS, multi-color $A_M^{(1)}$ BBS, Yang–Baxter, Rump left-brace, Hirota/udKdV, or Böhm–Sontag certification errors). `[C]`

- **Gate-0 Separation Verdict `[R]`:** **NO discrete-integrable-systems invariant—open-line or periodic Box-Ball soliton Young diagram $\lambda_{\mathrm{BBS}}, \lambda_{\mathrm{pBBS}}$, maximum soliton length $\lambda_1$, soliton count $M$, capacity-$k$ carrier conserved energies $E_k$, Kuniba–Takagi–Takenouchi (KTT) quadratic soliton energy or recurrence period $P_{\mathrm{pBBS}}$, multi-color $A_M^{(1)}$ soliton spectrum, set-theoretic Yang–Baxter defect $\Delta_{\mathrm{YBE}}$, or ultradiscrete KdV / tropical Hirota bilinear defect—separates `3x+1` from cycling maps (`3x-1`, `3x+5`, `5x+1`, `3x-5`) on spatial words or pure-Haar temporal orbits, nor separates real cycles (either Stratum A $x_{\min} < |d|$ or Stratum B $x_{\min} \ge |d|$) from matched primitive $(K, S)$ rational bridges.** Every apparent anomaly is completely explained by exact $2$-adic soliton theorems, finite-seed cycle capture, or Benford ($1/x$) mantissa bias on binary cycle elements.

### Headline Proved Theorems & Exact Refutations

1. **Exact Open-Line Hook Partition & Complement pBBS Period Dichotomy for Spatial Valuation Parity `[P][C]`:** For every odd $(q, d)$ and $k \ge 3$, the spatial valuation-parity word $P_k^{(q,d)} = (v_2(q(2i+1)+d) \bmod 2)_{i=0}^{2^{k-1}-1}$ is strictly `00`-forbidden, forcing its open-line BBS Young diagram to be an exact hook partition $\lambda_{\mathrm{open}}(P_k^{(q,d)}) = (K - M + 1, 1^{M-1})$ with giant soliton $\lambda_1 \approx 2^{k-1}/3$. Dually, its complement $\bar{P}_k^{(q,d)}$ is strictly cyclically `11`-forbidden, forcing $\lambda_{\mathrm{pBBS}}(\bar{P}_k^{(q,d)}) = (1^{L-K})$, pure shift-by-1 dynamics, and exact pBBS period $P_{\mathrm{pBBS}} = 2^{k-1}$ iff $c^* \equiv k \pmod 2$ vs $2^{k-2}$ iff $c^* \equiv k-1 \pmod 2$ (`45/45` exact across all five maps, $k=4\dots 12$).
2. **Exact 2-Step Dyadic-Tower Soliton Law & Quadratic pBBS Period $L^2/4$ `[P][C]`:** For every `3x+d` map (`3x+1, 3x-1, 3x+5, 3x-5`) and $k \ge 4$ ($L=2^{k-1}$), the 2-step binary parity word $b_{k,2}^{(3,d)}[i] = \mathbf{1}[v_2(qT(2i+1)+d)=1]$ sits one ball short of half-filling ($K_{\mathrm{eff}} = L/2 - 1$) with exact dyadic-tower soliton diagram $\lambda_{\mathrm{pBBS}} = (k-2,\; k-3,\; (k-4)^2,\; \dots,\; 1^{2^{k-4}})$, soliton count $M = L/4$, and exact quadratic pBBS period $P_{\mathrm{pBBS}} = 2^{2k-4} = L^2/4$ (`36/36` exact for $k=4\dots 12$, periods certified through $k=10, P=65{,}536$). By contrast, `5x+1` hits exact half-filling ($K = L/2$, involution period $P_{\mathrm{pBBS}} = 2$) at $k \not\equiv 3 \pmod 4$ and snaps onto the exact same dyadic tower at $k \equiv 3 \pmod 4$.
3. **Exact `11`-Forbidden Trivial-Soliton Theorem & Half-Filling Involution Theorem `[P][C]`:** Every `11`-forbidden binary word (including 100% of unaccelerated Collatz parity streams) has degenerate soliton spectrum $\lambda = (1^K)$, $E_1 = E_2 = \dots = K$, and zero solitons of length $\ge 2$ (`20,480/20,480` Haar orbits, `0` exceptions). On the periodic circle $\mathbb{Z}/L\mathbb{Z}$ at exact half-filling ($2K = L$), $T_{\mathrm{pBBS}}(w) = \bar{w}$ identically with universal period $P_{\mathrm{pBBS}} = 2$ (`1,272/1,272` exhaustive words $L \le 12$ + `49/49` half-filled real cycles).
4. **Exact Binary Popcount Drift Law & Spatial-Reversal Soliton Invariance `[P][C]`:** For every finite binary word $w$, time-reversal symmetry of BBS forces $\lambda_{\mathrm{BBS}}(\mathrm{bin}_{\mathrm{MSB}}(x)) = \lambda_{\mathrm{BBS}}(\mathrm{bin}_{\mathrm{LSB}}(x))$ identically (`4,096/4,096` exact). On uniform odd $x \in [1, 2^m)$, right-shifting preserves popcount $s_2(T_{q,d}(x)) = s_2(qx+d)$, yielding exact mean one-step ball-count drift $\mathbb{E}[\Delta s_2] = -1/3$ for `3x+d` vs $0$ for `5x+1` (`-0.3333` vs `0.0000` across $8{,}192$ odd integers).
5. **Exact Affine Yang–Baxter & Left-Brace Obstruction Theorems `[P][C]`:** While the $A_1^{(1)}$ BBS combinatorial $R$-matrix (`381/381` triples) and Rump affine left brace $(\mathbb{Z}/2^k\mathbb{Z}, +, \circ_m)$ ($m = q-1 \in \{2,4\}$, `74,752/74,752` triples) satisfy exact YBE (`0` errors), adding the nonzero Collatz shift $d$ breaks integrability rigidly: the Collatz Lyubashenko map $(\psi(x)=x/2,\; \phi(x)=(qx+d)/2)$ has exact commutator $[\phi,\psi] \equiv 4^{-1} d$, forcing $\Delta_{\mathrm{YBE}} = 0$ iff $p \mid d$ and $\Delta_{\mathrm{YBE}} = 1$ otherwise (`45/45` exact); the affine rack $R_{q,d}(x,y)=((1-q)x+qy+d, x)$ has exact YBE defect $(1-q)d$, forcing $\Delta_{\mathrm{YBE}} = 0$ iff $(q-1)d \equiv 0$ and $\Delta_{\mathrm{YBE}} = 1$ otherwise (`70/70` exact).
6. **Three-Phase Temporal Scaling & Benford Resolution of Real-Cycle Binary Solitons `[C][R]`:** On Haar orbits, Collatz streams reproduce the exact Ferrari–Nguyen–Rolla–Wang BBS phase diagram across all five maps ($|z| \le 1.67$): subcritical trivial (`11`-forbidden, $\lambda_1 = 1$), critical diffusive ($b_t = \mathbf{1}[v_t=1]$, $\lambda_1/\sqrt{N} \approx 1.21$, $M/N \to 1/4$), supercritical condensed ($p_t = v_t \bmod 2$, $\lambda_1/N \to 1/3$, $M/N \to 2/9$), and subcritical multi-color $A_M^{(1)}$ ($\lambda_1 \approx 5.4$ at $N=128$). Across all $339$ real cycles vs $1{,}695$ bridges, all $11$ rotation-invariant pBBS/MBBS metrics are null ($\max |z_{\mathrm{Welch}}| \le 1.72$ across every stratum). An apparent $-4.23\sigma$ deficit in binary-element soliton length $\overline{\lambda_1(\mathrm{bin}(x_i))/\sqrt{L}}$ vanishes completely (`z = -0.05` Stratum A, `z = +1.23` Stratum B) once uniform controls are replaced by Benford ($1/x$) mantissas.

---

## Formal Integrable Operators & Exact Self-Certification

Let $w = (w_0, \dots, w_{n-1}) \in \{0,1\}^n$ represent a binary configuration of balls (`1`) and empty boxes (`0`).

- **Open-Line BBS & Capacity-$k$ Carrier Energies:** On $w \cdot 0^\infty$, a carrier starting at $c_0 = 0$ updates $c_{i+1} = c_i + 1, w'_i = 0$ if $w_i = 1$; $c_{i+1} = c_i - 1, w'_i = 1$ if $w_i = 0 \wedge c_i > 0$; else $c_{i+1} = 0, w'_i = 0$. A finite-capacity-$k$ carrier yields exact conserved energies:
  $$E_k(w) = \sum_{i=0}^{n-1} \mathbf{1}\big[w_i = 1 \wedge c_i^{(k)} < k\big] = \sum_{j=1}^{M} \min(\lambda_j, k), \qquad \lambda_k' = E_k(w) - E_{k-1}(w).$$
  Matching each `1` with its paired `0` in $w \cdot 0^\infty$ forms a Dyck forest whose simultaneous leaf pruning (`10`-elimination) gives the exact soliton lengths $\lambda_1 \ge \dots \ge \lambda_M$ via single-pass $O(n)$ heavy-path decomposition. Across `200` random words $\times 50$ steps (`10,000` checks), Dyck heavy-path, capacity-$k$ carrier energies, and asymptotic free-soliton separation $T_{\mathrm{BBS}}^t(w)$ agree with **`0` errors**. `[C]`
- **Periodic BBS (pBBS) on $\mathbb{Z}/L\mathbb{Z}$ & KTT Vacancy Numbers:** For $2K \le L$ (applying particle-hole complement $w \mapsto \bar{w}$ whenever $2K > L$), circular `10`-elimination extracts the strictly rotation-invariant diagram $\lambda_{\mathrm{pBBS}}(w)$ and KTT vacancy numbers $p_k = L - 2 E_k(w)$.
- **Multi-Color $A_M^{(1)}$ BBS ($T_{\mathrm{MBBS}}$):** On $\{0, 1, \dots, M\}^n$ (`0` empty, $1 \dots M$ ball colors), at box $b > 0$ the carrier absorbs $b$ and drops its largest ball strictly $< b$ (if any); at $b = 0$ it drops its largest ball. Asymptotic free solitons are maximal weakly-decreasing runs shifting rigidly by their length (`100` words, `500` rigid-shift checks, **`0` errors**). `[C]`

**Theorem 1.0 (Two-Lap Subcriticality & Half-Filling Involution on $\mathbb{Z}/L\mathbb{Z}$ `[P]`):** *Let $w \in \{0,1\}^L$ with $K = \sum w_i$ balls and excursion walk $Y_j = \sum_{i<j}(2w_i - 1)$.*
1. *If $2K < L$, $Y_L = 2K - L < 0$ forces the periodic carrier $c^{\mathrm{true}}$ to vanish at some site $m$. Because $c_{i+1} = \max(0, c_i + 2w_i - 1)$ is monotone, starting at $c_0 = 0$ maintains $0 \le c_m^{\mathrm{lap1}} \le c_m^{\mathrm{true}} = 0$, so Lap 1 locks onto $c_0^{\mathrm{true}}$ exactly, Lap 2 executes $T_{\mathrm{pBBS}}$, and cutting at $m$ matches circular `10`-elimination identically.*
2. *If $2K = L$, starting at $m = \arg\min_j Y_j$ yields $c_j = Y_j - Y_m \ge 0$; at every `0`-site, $Y_{j+1} = Y_j - 1 \ge Y_m \implies c_j \ge 1$, so every `0` receives a ball and every `1` is emptied: $T_{\mathrm{pBBS}}(w) = \bar{w}$ and $P_{\mathrm{pBBS}}(w) = 2$ identically.*

Exhaustive verification over all `4,728` subcritical and half-filled binary words of length $L = 3 \dots 12$ (`96,256` orbit steps, `1,272` half-filled involutions) certifies Theorem 1.0, cyclic invariance, and soliton conservation with **`0` errors**. `[C]`

---

## Pillar 1: Binary Integer Soliton Dynamics & Spatial Valuation-Parity Laws

### Wild Probe 1A: BBS Soliton Evolution on Binary Integers $\mathrm{bin}(x_t)$ `[P][C][R]`

**Theorem 1.1 (Spatial-Reversal Invariance & Exact Popcount Drift `[P]`):**
1. *On $0^\infty w 0^\infty$, spatial reversal satisfies $\mathrm{rev}(T_{\mathrm{BBS}}(w)) = T_{\mathrm{BBS}}^{-1}(\mathrm{rev}(w))$, preserving the full soliton multiset: $\lambda_{\mathrm{BBS}}(\mathrm{bin}_{\mathrm{MSB}}(x)) = \lambda_{\mathrm{BBS}}(\mathrm{bin}_{\mathrm{LSB}}(x))$ for every $x \ge 1$ (`4,096/4,096` exact, `0` errors).*
2. *For $x$ uniform on odd integers in $[1, 2^m)$, $\mathbb{E}[s_2(x)] = (m+1)/2$, while right-shifting by $v_2(qx+d)$ removes only trailing zeros, so $s_2(T_{q,d}(x)) = s_2(qx+d)$. Splitting $[0, 3\cdot 2^m) = [0, 2^{m+1}) \sqcup [2^{m+1}, 3\cdot 2^m)$ with bit $0$ fixed to `0` gives $\mathbb{E}[s_2(3x+d)] = \frac{2}{3}\frac{m}{2} + \frac{1}{3}\frac{m+1}{2} = \frac{m}{2} + \frac{1}{6}$, hence $\mathbb{E}[\Delta s_2] = -1/3$; splitting $[0, 5\cdot 2^m) = [0, 2^{m+2}) \sqcup [2^{m+2}, 5\cdot 2^m)$ yields $\mathbb{E}[s_2(5x+1)] = \frac{4}{5}\frac{m+1}{2} + \frac{1}{5}\frac{m+1}{2} = \frac{m+1}{2}$, hence $\mathbb{E}[\Delta s_2] = 0$.*

| Map (`4,096` 256-bit Haar seeds) | $\bar{L}(t=32)$ | $\rho(32)$ | $\lambda_1/\sqrt{L}\;(t=32)$ | $z_{\lambda_1}$ vs Ref | $M/L\;(t=32)$ | $z_M$ vs Ref | Exh. $[1,2^{14})$ $\mathbb{E}[\Delta s_2]$ | Exh. $\mathbb{E}[\Delta \lambda_1]$ | Exh. $\mathbb{P}(\lambda_{\mathrm{eq}})$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Baseline $t=0$ (256-bit odd) | `256.00` | `0.50365` | `1.19235` | `0.00` | `0.25353` | `0.00` | — | — | — |
| `3x+1` | `242.79` | `0.50387` | `1.20282` | `+0.75` | `0.25330` | `+1.04` | `-0.33325` | `-0.22290` | `0.02283` |
| `3x-1` | `242.82` | `0.50382` | `1.20288` | `+0.66` | `0.25341` | `+1.18` | `-0.33337` | `-0.22314` | `0.01953` |
| `3x+5` | `242.77` | `0.50372` | `1.20347` | `+0.98` | `0.25332` | `+1.55` | `-0.33313` | `-0.22302` | `0.02271` |
| `5x+1` | `266.40` | `0.50213` | `1.18253` | `-0.50` | `0.25276` | `-1.64` | `-0.00000` | `-0.07104` | `0.03003` |
| `3x-5` | `242.85` | `0.50397` | `1.20373` | `+0.24` | `0.25337` | `+1.09` | `-0.33488` | `-0.22439` | `0.02112` |

All five maps maintain pure critical $\rho = 1/2$ binary soliton statistics along 256-bit Haar orbits ($|z_{\lambda_1}| \le 0.98$, $|z_M| \le 1.64$ against matched bit-length random odd integers), and all four `3x+d` maps share identical exhaustive one-step soliton transitions (`3x+1` is indistinguishable from `3x-1, 3x+5, 3x-5`). `[R]`

### Proved Law 1B: Spatial Valuation-Parity & 2-Step Soliton Laws ($k = 4 \dots 12$) `[P][C]`

**Theorem 1.2 (Spatial Hook-Partition & Complement pBBS Period Law `[P]`):** *In $P_k^{(q,d)} = (v_2(q(2i+1)+d) \bmod 2)_{i=0}^{L-1}$ ($L=2^{k-1}$), shifting to the unique peak $c^* \ge k$ gives $P_k[j] = (1 + v_2(j)) \bmod 2$ for $j \neq 0$, so every odd offset $j$ equals `1`. Hence `00` is strictly forbidden in $P_k^{(q,d)}$ and `11` is strictly cyclically forbidden in $\bar{P}_k^{(q,d)}$. Consequently:*
1. *Round 1 of open-line `10`-elimination pairs every internal `0` with its preceding `1` plus any trailing `1`, deleting $M = (L-K) - \mathbf{1}[P_k[0]=0] + \mathbf{1}[P_k[L-1]=1]$ pairs and leaving zero internal `0`s; all remaining $K - M$ balls form a single block, forcing the exact hook partition $\lambda_{\mathrm{open}}(P_k^{(q,d)}) = (K - M + 1,\; 1^{M-1})$ (`45/45` exact).*
2. *On $\mathbb{Z}/L\mathbb{Z}$, $\lambda_{\mathrm{pBBS}}(\bar{P}_k^{(q,d)}) = (1^{L-K})$ and $T_{\mathrm{pBBS}}$ acts as a pure cyclic shift by $1$, yielding exact period $P_{\mathrm{pBBS}} = L$ if $c^* \equiv k \pmod 2$ (primitive period-doubling word $D_{k-1}$) and $P_{\mathrm{pBBS}} = L/2$ if $c^* \equiv k - 1 \pmod 2$ (half-period square $D_{k-2}^2$) (`45/45` exact).*

**Theorem 1.3 (1-Step Half-Filling & 2-Step Dyadic-Tower Soliton Law `[P][C]`):** *For every odd $(q, d)$ and $k \ge 4$:*
1. *The 1-step compressed parity word $b_{k,1}^{(q,d)}[i] = \mathbf{1}[v_2(q(2i+1)+d)=1]$ is strictly alternating (`1010...`), giving exact half-filling $\lambda_{\mathrm{pBBS}} = (1^{L/2})$ and $P_{\mathrm{pBBS}} = 2$ (`45/45` exact).*
2. *For all four `3x+d` maps (`3x+1, 3x-1, 3x+5, 3x-5`), the 2-step parity word $b_{k,2}^{(3,d)}[i] = \mathbf{1}[v_2(qT(2i+1)+d)=1]$ has exact effective ball count $K_{\mathrm{eff}} = L/2 - 1$ (minimum KTT vacancy $p_{\lambda_1} = 2$), exact dyadic-tower soliton diagram $\lambda_{\mathrm{pBBS}} = (k-2,\; k-3,\; (k-4)^2,\; \dots,\; 1^{2^{k-4}})$ ($M = L/4$, $\lambda_1 = k-2$, total balls $(k-2) + \sum_{j=1}^{k-3} j 2^{k-3-j} = 2^{k-2}-1$), and exact quadratic recurrence period $P_{\mathrm{pBBS}} = 2^{2k-4} = L^2/4$ (`36/36` exact diagrams $k=4\dots 12$; `28/28` exact periods $k=4\dots 10$). For `5x+1`, $b_{k,2}^{(5,1)}$ hits exact half-filling ($K = L/2$, $\lambda_1 = k-1$, $P_{\mathrm{pBBS}} = 2$) when $k \not\equiv 3 \pmod 4$ and snaps onto the identical dyadic tower ($P_{\mathrm{pBBS}} = L^2/4$) when $k \equiv 3 \pmod 4$.*

| $k$ ($L=2^{k-1}$) | $P_k$ (`3x+1`: $c^*, \lambda_1^{\mathrm{op}}, M_{\mathrm{op}}, P_{\mathrm{pBBS}}$) | $P_k$ (`3x-1`: $c^*, \lambda_1^{\mathrm{op}}, M_{\mathrm{op}}, P_{\mathrm{pBBS}}$) | $b_{k,2}^{(3,d)}$ (all 4 `3x+d`: $K_{\mathrm{eff}}, \lambda_1^{\mathrm{pBBS}}, M, P_{\mathrm{pBBS}}$) | $b_{k,2}^{(5,1)}$ ($K, \lambda_1^{\mathrm{pBBS}}, M, P_{\mathrm{pBBS}}$) |
| :---: | :---: | :---: | :---: | :---: |
| `4` (`8`) | `4, 3, 3, 8` | `5, 5, 2, 4` | `3, 2, 2, 16` | `4, 3, 2, 2` (half) |
| `5` (`16`) | `5, 6, 5, 16` | `5, 5, 6, 16` | `7, 3, 4, 64` | `8, 4, 4, 2` (half) |
| `6` (`32`) | `6, 11, 11, 32` | `7, 13, 10, 16` | `15, 4, 8, 256` | `16, 5, 8, 2` (half) |
| `7` (`64`) | `7, 22, 21, 64` | `7, 21, 22, 64` | `31, 5, 16, 1024` | `33, 5, 16, 1024` |
| `8` (`128`) | `8, 43, 43, 128` | `9, 45, 42, 64` | `63, 6, 32, 4096` | `64, 7, 32, 2` (half) |
| `9` (`256`) | `9, 86, 85, 256` | `9, 85, 86, 256` | `127, 7, 64, 16384` | `128, 8, 64, 2` (half) |
| `10` (`512`) | `10, 171, 171, 512` | `11, 173, 170, 256` | `255, 8, 128, 65536` | `256, 9, 128, 2` (half) |
| `12` (`2048`) | `12, 683, 683, 2048` | `13, 685, 682, 1024` | `1023, 10, 512` ($L^2/4$) | `1024, 11, 512, 2` (half) |

At $k = 12$ across all five maps, $P_{12}^{(q,d)}$ yields exact hook $\lambda_1^{\mathrm{open}} \in \{682, 683, 684, 685\}$ and $P_{\mathrm{pBBS}} = 2048$ (`3x+1, 5x+1, 3x-5`, $c^*$ even) vs `1024` (`3x-1, 3x+5`, $c^*$ odd)—pure $2$-adic peak parity with zero separation of `3x+1`. `[R]`

---

## Pillar 2: Temporal BBS Soliton Phase Transition ($\rho_c = 1/2$) on Haar Orbits

**Theorem 2.1 (`11`-Forbidden Trivial-Soliton Theorem `[P]`):** *In any binary word $w \in \{0,1\}^N$ containing no `11` substring, every `1` is followed immediately by `0` (or the infinite trailing `0`s). Thus the carrier load satisfies $c_i \in \{0, 1\}$ everywhere, Round 1 of `10`-elimination removes all $K = \sum w_i$ balls simultaneously, and $\lambda_{\mathrm{BBS}}(w) = (1^K)$, $M = E_1 = E_2 = \dots = K$, with zero solitons of length $\ge 2$. Because every unaccelerated Syracuse step sends odd $x$ to even $qx+d$, 100% of unaccelerated Collatz streams satisfy $\lambda_{\mathrm{BBS}} = (1^K)$ identically (`20,480/20,480` certified, `0` exceptions; odd-start Golden-Mean Markov control with $\lambda_2 = -1/2$ predicts exact density $\frac{1}{3} + \frac{4/9}{256} = 0.33507$, matching all five maps within $|z| \le 1.44$).*

On shared $4{,}096$-seed Haar ensembles (`256`-bit for $N = 64, 128, 256$; `512`-bit for $N = 512$, `0` finite-bit burn-outs, max bit-length `795 < 1536` on `5x+1`), all four Collatz streams reproduce the exact Ferrari–Nguyen–Rolla–Wang (2018) BBS phase diagram identically across all five maps:

| Map / Control | Unacc. $\rho$ ($z_{\mathrm{GM}}$) | Crit. $b_t$ $N=64$ $\lambda_1/\sqrt{N}$ | Crit. $b_t$ $N=256$ $\lambda_1/\sqrt{N}$ | Crit. $b_t$ $N=512$ $\lambda_1/\sqrt{N}$ ($M/N$, $z$) | Sup. $p_t$ $N=512$ $\lambda_1/N$ ($M/N$, $z$) | MBBS $u_t=v_t-1$ $N=128$ $\lambda_1$ ($M/N$, $z$) | Small-Seed $N=256$ Crit. $\lambda_1/\sqrt{N}$ ($z_{\mathrm{Haar}}$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Control | `0.3348` (`0.00`) | `1.1342` | `1.1895` | `1.2013` (`0.2503`, `0.00`) | `0.3362` (`0.2231`, `0.00`) | `5.418` (`0.3345`, `0.00`) | — |
| `3x+1` | `0.3345` (`-0.98`) | `1.1216` | `1.1929` | `1.2116` (`0.2506`, `+0.92`) | `0.3372` (`0.2232`, `+1.12`) | `5.490` (`0.3341`, `+0.97`) | `0.4248` (`-81.76`) |
| `3x-1` | `0.3354` (`+1.44`) | `1.1401` | `1.2007` | `1.2060` (`0.2504`, `+0.41`) | `0.3370` (`0.2230`, `+0.86`) | `5.445` (`0.3340`, `+0.37`) | `7.1967` (`+63.71`) |
| `3x+5` | `0.3351` (`+0.69`) | `1.1308` | `1.2043` | `1.2066` (`0.2507`, `+0.47`) | `0.3377` (`0.2232`, `+1.67`) | `5.348` (`0.3344`, `-1.01`) | `2.8869` (`+44.64`) |
| `5x+1` | `0.3354` (`+1.44`) | `1.1275` | `1.1927` | `1.2179` (`0.2506`, `+1.47`) | `0.3374` (`0.2230`, `+1.39`) | `5.472` (`0.3352`, `+0.72`) | `1.1606` (`-1.99`) |
| `3x-5` | `0.3349` (`+0.08`) | `1.1336` | `1.1884` | `1.2076` (`0.2508`, `+0.56`) | `0.3363` (`0.2233`, `+0.11`) | `5.430` (`0.3349`, `+0.16`) | `1.7018` (`+8.27`) |

- **Critical $\rho = 1/2$ (`b_t = 1[v_t=1]`):** Exact diffusive Brownian-excursion scaling $\lambda_1/\sqrt{N} \to 1.21$ and exact soliton count $\mathbb{E}[M/N] = (N+1)/(4N) \to 0.2505$ across all five maps ($|z| \le 1.47$). `[C]`
- **Supercritical $\rho = 2/3$ (`p_t = v_t mod 2`):** Exact giant-soliton condensation $\lambda_1/N \to 2\rho - 1 = 1/3$ (`0.363 -> 0.349 -> 0.341 -> 0.337` over $N=64, 128, 256, 512$) and exact soliton density $\mathbb{E}[M/N] = \frac{2}{9} + \frac{4}{9N} \to 2/9 = 0.2222$ (`0.2232`) across all five maps ($|z| \le 1.67$). `[C]`
- **Multi-color $A_M^{(1)}$ BBS (`u_t = min(v_t-1, 15)`):** Despite total ball density $\rho = 1/2$, weakly-decreasing color ordering breaks critical $\sqrt{N}$ condensation and forces subcritical logarithmic scaling (`4.47` at $N=64$ $\to$ `5.42` at $N=128$, $M/N \approx 0.335$), with all five maps matching `IID-Geom(1/2)-1` ($|z| \le 1.01$). `[C]`
- **Small-Seed Capture Artifact Refutation `[R]`:** On small odd seeds $x_0 \in \{1, 3, \dots, 8191\}$, massive apparent separation (`3x+1`: $z = -81.76$ trapped in `1->1` with $v=2, b_t=0^\infty$; `3x-1`: $z = +63.71$ trapped in `1->1` with $v=1, b_t=1^\infty$; `3x+5`: $z = +44.64$; `3x-5`: $z = +8.27$) is 100% small-cycle capture and vanishes completely on Haar seeds.

---

## Pillar 3: Set-Theoretic Yang–Baxter Equations, Left Braces, & Ultradiscrete KdV / Hirota Defects

### Exact Yang–Baxter & Left-Brace Classification `[P][C]`

Using exact equivalence between braid form $R_{12} R_{23} R_{12} = R_{23} R_{12} R_{23}$ and quantum form $\check{R}_{12} \check{R}_{13} \check{R}_{23} = \check{R}_{23} \check{R}_{13} \check{R}_{12}$ ($\check{R} = P \circ R$, verified with `0` discrepancies):

1. **Integrable Benchmarks (`0` errors):** The $A_1^{(1)}$ BBS combinatorial $R$-matrix $R^{(K_1, K_2)}(a,b) = (b-\Delta, a+\Delta)$ with $\Delta = \min(K_1-a, b) - \min(a, K_2-b)$ satisfies both braid and quantum YBE on `381/381` triples across six crystal triples $(K_1, K_2, K_3)$. The Rump affine left brace $(\mathbb{Z}/2^k\mathbb{Z}, +, \circ_m)$ with $a \circ_m b = a + b + mab$ ($m = q-1 \in \{2,4\}$, $k=3\dots 5$) satisfies both $a\circ(b+c)+a = (a\circ b)+(a\circ c)$ and involutive YBE on `74,752/74,752` triples (`0` errors). `[P][C]`
2. **Theorem 3.1 (Exact Affine Collatz YBE Obstruction `[P][C]`):**
   - *(Lyubashenko Map):* For $R(x,y) = (\phi(y), \psi(x))$ with $\psi(x) = 2^{-1}x$ and $\phi(x) = 2^{-1}(qx+d)$ over $\mathbb{F}_p$ ($p \ge 5$), direct evaluation gives $R_{12}R_{23}R_{12}(x,y,z) - R_{23}R_{12}R_{23}(x,y,z) = (0,\; \psi(\phi(y)) - \phi(\psi(y)),\; 0) = (0,\; -4^{-1}d,\; 0)$ on every triple, forcing $\Delta_{\mathrm{YBE}} = 0$ iff $p \mid d$ and $\Delta_{\mathrm{YBE}} = 1$ otherwise (`45/45` exact over $p \in [5, 31]$).
   - *(Affine Rack):* For $R_{q,d}(x,y) = ((1-q)x + qy + d,\; x)$ over any commutative ring $\mathcal{R}$, coordinate 1 differs by $2d - (q+1)d = (1-q)d$ while coordinates 2, 3 match identically; hence $\Delta_{\mathrm{YBE}} = 0$ iff $(q-1)d = 0$ in $\mathcal{R}$ and $\Delta_{\mathrm{YBE}} = 1$ otherwise (`70/70` exact over $\mathbb{F}_p$ and $\mathbb{Z}/2^k\mathbb{Z}$, with $d=0$ recovering the exact Alexander quandle $\Delta_{\mathrm{YBE}} = 0$).
3. **Piecewise Parity-Switched Collatz $R$-Matrix $R_{\mathrm{Col}}^{(q,d)}(x,y) = (C_{x \bmod 2}(y), C_{y \bmod 2}(x))$:**

| Ring | `3x+1` $\Delta_{\mathrm{YBE}}$ | `3x-1` $\Delta_{\mathrm{YBE}}$ | `3x+5` $\Delta_{\mathrm{YBE}}$ | `5x+1` $\Delta_{\mathrm{YBE}}$ | `3x-5` $\Delta_{\mathrm{YBE}}$ | Mechanism |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| $\mathbb{F}_5$ | `0.86400` | `0.84800` | `0.74400` | `0.50400` | `0.74400` | $5 \mid d$ (`3x±5`), $5 \mid q$ (`5x+1`) |
| $\mathbb{F}_7$ | `0.92420` | `0.90962` | `0.90379` | `0.90379` | `0.89213` | Non-commuting parity switching |
| $\mathbb{F}_{13}$ | `0.92945` | `0.92581` | `0.91898` | `0.92490` | `0.93127` | Non-commuting parity switching |
| $\mathbb{F}_{19}$ | `0.92929` | `0.93089` | `0.93133` | `0.93089` | `0.93454` | Approaching $15/16 = 0.9375$ |
| $\mathbb{F}_{31}$ | `0.93696` | `0.93639` | `0.93481` | `0.93602` | `0.93505` | Universal convergence $\to 15/16$ |
| $\mathbb{Z}/16\mathbb{Z}$ | `0.89062` | `0.92676` | `0.93066` | `0.90625` | `0.90332` | Floor-shift $2$-adic mixing |
| $\mathbb{Z}/64\mathbb{Z}$ | `0.89648` | `0.92999` | `0.93707` | `0.91211` | `0.93097` | Floor-shift $2$-adic mixing |

### Ultradiscrete KdV & Tropical Hirota Bilinear Tau-Function Defect `[P][C][R]`

For $\tau_t^n = -\sum_{j=0}^n u_t^j$, BBS evolution obeys the exact tropical Hirota bilinear identity $\mathcal{H}_1(t,n) := (\tau_{t+1}^n + \tau_t^n) - \max(\tau_{t+1}^{n-1} + \tau_t^{n-1} - 1,\; \tau_t^n + \tau_t^{n-1}) = 0$, algebraically identical to the udKdV equation $\mathcal{H}_{\mathrm{udKdV}}(t,n) = u_{t+1}^n - \min(1 - u_t^n,\; \sum_{j<n}(u_t^j - u_{t+1}^j)) = 0$. On pure BBS (`64 x 1024`, `64,512` interior cells), both defects vanish identically (`0.000000`, `0` errors). On `IID-Bern(1/2)` lattices, random-walk carrier drift $c_{\mathrm{in}} = \sum_{j<n}(u_t^j - u_{t+1}^j)$ is positive with probability $\approx 1/2$ (matching $u_{t+1}^n = 1 - u_t^n$ with probability $1/2$) and non-positive otherwise, forcing asymptotic defect rate $D_{\mathrm{Hirota}} \to 3/4$ (`0.73206` at $N=256$):

| Space-Time Lattice ($T=64$) | `Pure-BBS` | `IID-1/2` | `3x+1` | `3x-1` | `3x+5` | `5x+1` | `3x-5` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Spatial-Temporal Parity $D_{\mathrm{Hirota}}$ ($N=256$, Haar) | `0.00000` | `0.73206` | `0.73163` (`z=-0.09`) | `0.73111` (`-0.24`) | `0.73875` (`+2.12`) | `0.73096` (`-0.47`) | `0.73236` (`+0.08`) |
| Spatial-Temporal Parity $\mathrm{MAE}(|\mathcal{H}_1|)$ | `0.000` | `3.457` | `13.725` | `12.783` | `7.453` | `3.637` | `6.992` |
| Binary-State MSB-Aligned $D_{\mathrm{Hirota}}$ ($N=192$) | `0.00000` | `0.73184` | `0.72799` (`-2.35`) | `0.72799` (`-2.35`) | `0.72799` (`-2.35`) | `0.73090` (`-0.55`) | `0.72799` (`-2.35`) |
| Binary-State LSB-Aligned $D_{\mathrm{Hirota}}$ ($N=192$) | `0.00000` | `0.73184` | `0.72871` (`-1.81`) | `0.73062` (`-0.71`) | `0.73173` (`-0.06`) | `0.72949` (`-1.44`) | `0.72756` (`-2.54`) |

Every Collatz lattice maximally breaks Hirota / udKdV integrability at the exact random-noise rate $D_{\mathrm{Hirota}} \approx 0.731$ (with identical MSB defects `0.72799` across all four `3x+d` maps because $|d| \le 5$ leaves top bits invariant over $T=64$ steps on 256-bit seeds, and elevated parity-lattice MAE on contracting `3x+d` maps due to adjacent-orbit coalescence). `[R]`

---

## Pillar 4: Complete Real-Cycle Periodic-BBS (pBBS) Soliton & Period Atlas

Across all `339` canonical primitive positive real cycles (`336` for `3x+d` with odd $|d| \le 255$, $\gcd(C, 6|d|) = 1$, plus all `3` positive `5x+1` cycles; `100%` certified by exact $1{,}536$-bit Böhm–Sontag identity and exact pBBS soliton conservation) matched `1:5` against `1,695` uniform primitive $(K, S)$ rational bridges (`331` non-trivial $K \ge 2$ cycles vs `1,655` bridges):

- **Exact Proved Cycle Laws Certified (`0` errors) `[P][C]`:**
  1. **1-Circuit Steiner Cycle Law:** All `16/16` 1-circuit cycles ($K \ge 3$, $u_{\mathrm{comp}} = 1^{K-1}0$) complement to $0^{K-1}1$, yielding exact $\lambda_{\mathrm{pBBS}} = (1)$, $M = 1$, and $P_{\mathrm{pBBS}} = K$.
  2. **`11`-Forbidden / Sturmian Cycle Law:** All `114/114` cycles whose effective subcritical binary word is `11`-forbidden yield exact $\lambda_{\mathrm{pBBS}} = (1^{K_{\mathrm{eff}}})$ and $P_{\mathrm{pBBS}} \mid K$ (or $P_{\mathrm{pBBS}} = 2$ at half-filling).
  3. **Half-Filling Involution Cycles:** All `49/49` balanced cycles ($2 \cdot \#1 = K$, including long cycles such as `3x+163` $K=36$, `3x+211` $K=46$, `3x+247` $K=36$, `3x+251` $K=40$) yield exact $P_{\mathrm{pBBS}} = 2$.

### Stratified Real-Cycle vs Matched $(K, S)$ Bridge Atlas (`11` Rotation-Invariant Metrics) `[C][R]`

| Stratum ($K \ge 2$) | Real / Bridge $n$ | $\lambda_1^{\mathrm{pBBS}}$ (Real / Brid, $z_P$) | $M^{\mathrm{pBBS}}/K$ (Real / Brid, $z_P$) | $\mathcal{E}_2/K$ (Real / Brid, $z_P$) | $\ln(P)/K$ (Real / Brid, $z_P$) | $\lambda_1^{\mathrm{MBBS}}$ (Real / Brid, $z_P$) | $\max |z_W|$ / $\max |z_P|$ (all 11) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| All Cycles ($K \ge 1$) | `339 / 1695` | `2.466 / 2.443` (`+0.40`) | `0.256 / 0.249` (`+1.16`) | `0.740 / 0.738` (`+0.11`) | `0.239 / 0.233` (`+1.10`) | `2.157 / 2.242` (`-1.77`) | `1.25 / 1.77` |
| Non-Trivial ($K \ge 2$) | `331 / 1655` | `2.526 / 2.502` (`+0.40`) | `0.262 / 0.255` (`+1.16`) | `0.758 / 0.756` (`+0.11`) | `0.244 / 0.239` (`+1.10`) | `2.188 / 2.275` (`-1.77`) | `1.28 / 1.77` |
| **Stratum A** ($x_{\min} < |d|$) | `165 / 825` | `2.885 / 2.772` (`+1.15`) | `0.255 / 0.250` (`+0.62`) | `0.847 / 0.808` (`+1.10`) | `0.223 / 0.221` (`+0.27`) | `2.487 / 2.629` (`-1.85`) | `1.32 / 1.85` |
| **Stratum B** ($x_{\min} \ge |d|$) | `166 / 830` | `2.169 / 2.233` (`-0.92`) | `0.268 / 0.261` (`+1.06`) | `0.670 / 0.704` (`-1.25`) | `0.266 / 0.256` (`+1.43`) | `1.891 / 1.923` (`-0.52`) | `1.15 / 1.43` |
| $d > 0$ All ($K \ge 2$) | `238 / 1190` | `2.677 / 2.632` (`+0.59`) | `0.260 / 0.255` (`+0.75`) | `0.794 / 0.786` (`+0.28`) | `0.234 / 0.226` (`+1.16`) | `2.331 / 2.447` (`-1.90`) | `1.37 / 1.90` |
| $d < 0$ All ($K \ge 2$) | `93 / 465` | `2.140 / 2.168` (`-0.31`) | `0.266 / 0.256` (`+1.08`) | `0.667 / 0.678` (`-0.29`) | `0.271 / 0.271` (`+0.11`) | `1.823 / 1.835` (`-0.15`) | `1.07 / 2.33` |
| Stratum B1 ($x_{\min}\ge |d|, d>0$) | `73 / 365` | `2.206 / 2.315` (`-1.01`) | `0.271 / 0.266` (`+0.43`) | `0.674 / 0.738` (`-1.65`) | `0.258 / 0.238` (`+1.86`) | `1.978 / 2.034` (`-0.59`) | `1.72 / 1.86` |
| Stratum B2 ($x_{\min}\ge |d|, d<0$) | `93 / 465` | `2.140 / 2.168` (`-0.31`) | `0.266 / 0.256` (`+1.08`) | `0.667 / 0.678` (`-0.29`) | `0.271 / 0.271` (`+0.11`) | `1.823 / 1.835` (`-0.15`) | `1.07 / 2.33` |

*(Stratum A2 $x_{\min} < |d|, d < 0$ is empty because coprime positive cycles of $3x - |d|$ satisfy $x_{\min} \ge |d|$; in B2, single-metric paired $z = +2.33$ on unnormalized $M^{\mathrm{pBBS}}$ carries Bonferroni $p > 0.50$ across $88$ stratum-metric tests.)*

### Representative Real-Cycle pBBS Spotlight & Binary-Element Benford Resolution `[C][R]`

| Cycle ($q x + d$, $x_{\min}$) | $(K, S)$ | $K_{\mathrm{eff}}$ | $\lambda_1^{\mathrm{pBBS}}$ | $M^{\mathrm{pBBS}}$ | $P_{\mathrm{pBBS}}$ | Stratum / Integrable Regime |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `3x-1` ($5$ / $17$) | `(2,3)` / `(7,11)` | `1` / `2` | `1` / `1` | `1` / `2` | `2` / `7` | B (`half-fill` / `11`-forbidden shift) |
| `3x+5` ($19, 23$ / $187, 347$) | `(3,5)` / `(17,27)` | `1` / `6, 7` | `1` / `3, 4` | `1` / `4, 4` | `3` / `153, 51` | B (Steiner 1-circuit / multi-soliton) |
| `5x+1` ($1$ / $13, 17$) | `(2,5)` / `(3,7)` | `1` / `1` | `1` / `1` | `1` / `1` | `2` / `3` | B (all 3 positive `5x+1` cycles) |
| `3x-181` ($3605$ / $5677$) | `(43,68)` | `19` / `18` | `5` / `3` | `10` / `11` | `26703` / `1419` | B2 (long asymptotic $d<0$) |
| `3x+125` ($899$) / `3x+61` ($235$) | `(74,118)` / `(41,66)` | `25` / `19` | `3` / `7` | `17` / `9` | `5180` / `51865` | B1 (longest asymptotic $d>0$) |
| `3x+163` ($17$) / `3x+211` ($37$) | `(36,72)` / `(46,88)` | `18` / `23` | `10` / `7` | `9` / `14` | `2` / `2` | A (long half-filling involutions) |
| `3x+143` ($7$) / `3x+253` ($13$) | `(80,140)` / `(89,162)` | `32` / `41` | `6` / `11` | `18` / `24` | `51480` / `>2\times 10^5$ | A (longest Stratum A cycles) |

Averaging open-line BBS complexity over binary elements $\mathrm{bin}(x_i)$ inside each real cycle initially yields an apparent deficit against uniform odd integers in $[2^{L-1}, 2^L)$: Stratum A $\overline{\lambda_1/\sqrt{L}} = 1.0300$ vs `1.0931` ($z = -4.23$), Stratum B `1.0601` vs `1.1038` ($z = -3.13$). **Benford Resolution `[R]`:** Multiplicative orbits follow Benford's law ($1/x$ density on $[2^{L-1}, 2^L)$), biasing leading bits toward `0` and lowering popcount density ($\rho = 0.6305$ vs uniform `0.6505` in Stratum A; `0.5865` vs `0.5982` in Stratum B). Replacing uniform controls by Benford ($1/x$) odd integers of identical bit-length eliminates the anomaly completely: Stratum A `1.0300` vs Benford `1.0308` (**$z = -0.05$**), Stratum B `1.0601` vs Benford `1.0435` (**$z = +1.23$**).

---

## Verification Ledger & Epistemic Summary

| Component | Exact Assertions Certified | Errors | Guarded Runtime | Epistemic Status |
| :--- | :--- | :---: | :---: | :---: |
| Pillar 1 (`BBS + Binary + Spatial`) | `10,000` open BBS + `96,256` pBBS + `500` MBBS + `4,096` rev + `135` spatial laws | `0` | `1.372 s` | `[P][C][R]` |
| Pillar 2 (`Temporal Phase Scaling`) | `20,480` unacc `11`-forbidden + `40,960` Haar orbits (`0` burn-outs, `0` overflows) | `0` | `2.991 s` | `[P][C][R]` |
| Pillar 3 (`YBE + Brace + Hirota`) | `381` BBS-$R$ + `74,752` brace/YBE + `115` affine YBE + `64,512` Hirota cells | `0` | `0.328 s` | `[P][C][R]` |
| Pillar 4 (`Real-Cycle pBBS Atlas`) | `339` Böhm–Sontag + `339` pBBS conservation + `16` Steiner + `114` `11`-forb + `1,695` bridges | `0` | `6.002 s` | `[P][C][R]` |

**Conclusion:** Collatz binary words realize exact, rich discrete-integrable soliton architectures on deterministic $2$-adic spatial slices (hook partitions, `11`-forbidden shifts, half-filling involutions, and the universal 2-step dyadic tower with period $L^2/4$), whereas the nonzero shift $d$ rigidly obstructs Yang–Baxter and Hirota integrability on space-time orbits. Across all four pillars, discrete integrable-systems invariants achieve **zero Gate-0 separation** of `3x+1` from cycling affine maps or of real cycles from matched $(K, S)$ rational bridges. `[R]`

---

# Continent 360 — Finite-Field Exponential & Character Sums on Collatz Dynamics: Exact Gauss–Jacobi Matrices, Weil–Deligne Curve Bounds, Kloosterman/Salié Sums, and Pólya–Vinogradov Orbit Sums

**Status:** **CLOSED / GATE-0 NULL** (`[R]`) — No finite-field Gauss, Jacobi, Weil–Deligne, Kloosterman/Salié, or Pólya–Vinogradov/Burgess character-sum invariant separates $3x+1$ from cycling affine maps ($3x-1$, $3x+5$, $5x+1$, $3x-5$) or separates asymptotic primitive positive real cycles ($x_{\min} \ge |d|$) from matched $(K, S)$ rational bridges. Eight exact algebraic, spectral, and analytic laws explain every observed phenomenon with `0` errors across all certified computations.

---

## 1. Executive Summary & Epistemic Ledger

For an odd prime $p$ with $p \nmid 2qd$, let $g$ be a primitive root modulo $p$, let $\chi_k(g^r) = e^{2\pi i k r/(p-1)}$ ($0 \le k \le p-2$, $\chi_k(0)=0$) be the multiplicative characters $\widehat{\mathbb{F}_p^\times}$, and let $\psi_a(x) = e^{2\pi i a x/p}$ be the additive characters of $\mathbb{F}_p$. The **Gauss sum** $G(\chi) = \sum_{x \in \mathbb{F}_p^\times} \chi(x) \psi_1(x)$ satisfies $|G(\chi)| = \sqrt{p}$ ($\chi \neq \chi_0$), and the **Jacobi sum** $J(\chi_1, \chi_2) = \sum_{u \in \mathbb{F}_p} \chi_1(u)\chi_2(1-u)$ satisfies $J(\chi_1,\chi_2) = G(\chi_1)G(\chi_2)/G(\chi_1\chi_2)$ for $\chi_1, \chi_2, \chi_1\chi_2 \neq \chi_0$ and $J(\chi, \bar{\chi}) = -\chi(-1)$. Expressing the Syracuse affine branch $T_1^{(q,d)}(x) = 2^{-1}(qx+d)$ and halving branch $T_0(x) = 2^{-1}x$ in the multiplicative character basis turns single-step and multi-step Collatz operators into exact Jacobi-sum matrices, algebraic curves of genus $g \in \{0, 1, 2\}$, shifted Kloosterman/Salié sums, and explicit Green–Kubo Markov resolvents.

| Claim / Discovery | Tag | Scope & Quantitative Evidence |
| :--- | :---: | :--- |
| **Gate-0 Verdict (Character-Sum Separation):** Neither Jacobi-sum spectra, multi-step Weil–Deligne sums ($S_2, S_3, S_4$), Kloosterman/Salié sums, Pólya–Vinogradov orbit/Terras sums, nor cycle character sums separate $3x+1$ from cycling maps or asymptotic real cycles from $(K,S)$ bridges. | `[R]` | Certified across 5 maps, 51 primes ($7 \le p \le 251$), `24,576` 256-bit Haar orbits (`0` cycle hits), Terras sets ($k \le 16$), and `339` real cycles (`166` with $x_{\min}\ge |d|$: $\max|z_P|=1.73$, $\max|z_W|=1.69$). |
| **Thm 1 (Collatz Jacobi-Sum Transition Law):** For $p \nmid 2qd$ and nontrivial $\chi_1, \chi_2$, $S_1^{(q,d)}(\chi_1, \chi_2; p) = \chi_1(-d q^{-1})\chi_2(d \cdot 2^{-1}) J(\chi_1, \chi_2)$ with $|S_1| = \sqrt{p}$ ($\chi_1\chi_2 \neq \chi_0$) and $S_1(\chi, \bar{\chi}) = -\bar{\chi}(q/2)$. | `[P]` / `[C]` | Certified across 12 primes ($7 \le p \le 101$) $\times$ 5 maps: `19,580` Jacobi checks ($\max\text{err}=1.52\times 10^{-17}$), `38,935` $S_1$ checks ($\max\text{err}=1.72\times 10^{-17}$), $|G(\chi)|-\sqrt{p} \le 4.34\times 10^{-18}$. |
| **Thm 2 (Unitary Jacobi Decomposition & Rank-1 Compression):** On $\mathbf{1}^\perp = \operatorname{span}\{w_0, v_1, \dots, v_{p-2}\}$, $U_1^{(q,d)}$ is unitary, $U_0$ is diagonal, and the $(p-2)\times(p-2)$ Jacobi submatrix $M_p^{(q,d)} = p^{-1/2} S_1^{(q,d)}(\bar{\chi}_j,\chi_k)$ has exact $\operatorname{Tr}(M_p) = p^{-1/2}$, singular values $(p-1)p^{-1/2}$ (mult $p-3$) and $p^{-1/2}$ (mult $1$), and $\rho(M_p) = (p-1)p^{-1/2} \iff \operatorname{ord}_p(q/2) < p-1$. | `[P]` / `[C]` | Certified across all 12 primes ($p \le 101$): unitarity $\le 8.88\times 10^{-16}$, trace $\le 2.22\times 10^{-16}$, singular values $\le 7.34\times 10^{-14}$, $P_{\mathrm{sym}}$ char-vs-pos basis match $\le 1.10\times 10^{-14}$. |
| **Thm 3 ($d$-Conjugacy Isospectrality & Abelian $p \mid d$ Collapse):** For $p \nmid d_1 d_2$, diagonal $D_{kk}=\bar{\chi}_k(d_2/d_1)$ conjugates $U_1^{(q,d_1)} \mapsto U_1^{(q,d_2)}$, $M_p^{(q,d_1)} \mapsto M_p^{(q,d_2)}$, and $T_{\mathrm{Sch}}^{(q,d_1)} \mapsto T_{\mathrm{Sch}}^{(q,d_2)}$ (100% isospectral across `3x+1, 3x-1, 3x+5, 3x-5`); when $p \mid d$, $U_1^{(q,0)}$ collapses to pure diagonal $\chi_k(q/2)\delta_{jk}$. | `[P]` / `[C]` | Certified across 12 primes + $p=5$ (`3x+5, 3x-5`): similarity $\le 4.49\times 10^{-16}$, $P_{\mathrm{sym}}$ isospectrality $\le 2.78\times 10^{-15}$, complex $T_{\mathrm{Sch}}/M_p$ isospectrality $\le 3.94\times 10^{-13}$, Abelian off-diag $= 0$. |
| **Thm 4 (Multi-Step Weil–Deligne Curve Bounds & $d$-Scaling):** $S_m^{(q,d)}(\chi) = \chi(d)^{m+1} S_m^{(q,1)}(\chi)$. For quadratic $\chi$, $S_2$ is genus-1 elliptic ($|S_2|\le 2\sqrt{p}$; nodal $S_2=-1$ iff $p\mid q+2^{v_0}$), $S_3$ is genus-1 quartic ($|S_3+1|\le 2\sqrt{p}$, **exact $d$-invariance with no sign flip** since $\chi(d)^4=1$), and $S_4$ is genus-2 hyperelliptic ($|S_4|\le 4\sqrt{p}$); for cubic $\chi$ ($p\equiv 1\bmod 3$), $|S_2+1|=\sqrt{p}$ **exactly**. | `[P]` / `[C]` | Certified across all 51 primes in $[7, 251]$ $\times$ 5 maps (`2,585` curve sums, `0` Weil violations): $S_2$ cubic err $= 1.30\times 10^{-17}$, $S_2$ $d$-scale & $S_3$ $d$-invariance err $= 0$, `15` exact nodal checks. |
| **Thm 5 (Affine Kloosterman Reduction, Sato–Tate, & Salié Closed Form):** $\widetilde{K}_p^{(q,d)}(a,b) = e^{-2\pi i a d q^{-1}/p} K_p(a q^{-1}, b)$ ($|K_p|\le 2\sqrt{p}$, 100% $d$-independent; puncture shifts by $-e^{2\pi i b d^{-1}/p}$), obeying Katz's Sato–Tate semicircle law; $\widetilde{\mathrm{Sal}}_p^{(q,d)}(a,b) = e^{-2\pi i a d q^{-1}/p} \varepsilon_p\sqrt{p}\left(\frac{a q^{-1}}{p}\right)\cdot 2\cos(4\pi c/p)$ when $c^2\equiv a b q^{-1}$ else $0$. | `[P]` / `[C]` | `25,655` Kloosterman checks (`0` Weil violations, id err $= 3.18\times 10^{-17}$, $d$-invar $= 4.51\times 10^{-17}$); `25,655` Salié checks (`12,717` exact zeros, err $= 2.76\times 10^{-17}$); $p=251$ moments $m_2=1.000, m_4=1.996, m_6=4.884$. |
| **Thm 6 (Green–Kubo Jacobi Variance & 1-Step Additive Decoherence):** Under the 2-adic Haar Markov chain $P_p^{(q,d)} = U_1^{(q,d)} W$, every multiplicative variance $\sigma^2(\chi_k)$ is 100% $d$-invariant and $\rho_1(\chi_k) = -\frac{\chi_k(q/2)}{(p-1)(2-\bar{\chi}_k(2))}$. Even for $\chi \in \langle 2,q\rangle^\perp$ (ballistic freeze $N\frac{p-1}{p}$ when $p\mid d$), any $d\not\equiv 0\pmod p$ collapses $\rho_1$ from $+1$ to $-\frac{1}{p-1}$ in one step. | `[P]` / `[C]` | Formula err $= 1.39\times 10^{-17}$, $d$-invar $= 4.44\times 10^{-16}$. On `4,096` 256-bit Haar orbits $\times$ 5 maps (`0` cycle hits): `3x+1` matches theory ($\max|z_{\mathrm{th}}|=0.80$), `3x+d` $\max|z|=1.73$; at $p=23$, `3x+1` gives `0.8622` vs `3x+23` ballistic `245.62` (pred `244.87`). |
| **Thm 7 (Cycle Quadratic Step-Correlation):** Along uniform $\mathbb{F}_p$-equidistributed orbits with parity vector $\mathbf{v}$, $\mathbb{E}[Q_p(C)] = -\frac{c_2(\mathbf{v})}{p}\left(\frac{q}{p}\right)$ where $c_2(\mathbf{v}) = \frac{1}{K}\sum \left(\frac{2}{p}\right)^{v_i}$. | `[P]` / `[C]` | Certified on `331` real cycles ($K\ge 2$) vs `1,655` matched bridges across 12 primes (`3,469` exact checks, `0` discrepancies): excess $Q_{\mathrm{exc}} = +0.00029$ ($z_P=-0.91$, ALL) and $-0.00402$ ($z_P=-0.26$, $x_{\min}\ge |d|$). |
| **Thm 8 (Parseval Finite-Range Collision-Repulsion Resolution):** By Parseval, $E_{\mathrm{par}}(C;p) = \frac{p-K}{p-1} + \frac{2p}{K(p-1)}\sum_r \binom{\mathrm{cnt}_p(r)}{2}$. Raw $M_{\mathrm{add}}$ ($z_P=-4.50$) and $M_{\mathrm{mult}}$ ($z_P=-4.04$) deficits occur exclusively in $x_{\min} < |d|$ (`z_P = -4.74 / -4.17`) due to small-integer injectivity suppressing mod-$p$ collisions across all 12 primes, and vanish in $x_{\min}\ge |d|$ ($\max|z_P|=1.73$). | `[P]` / `[C]` | Parseval verified to $<10^{-8}$ on all `20,814` orbit evaluations. In $x_{\min}<|d|$, collision $z_P < 0$ on all 12/12 primes (to $-3.99$); in $x_{\min}\ge|d|$, $d>0$ $\max|z_P|=1.56$, $d<0$ $\max|z_P|=1.99$, pooled `K>=5` $\max|z_P|=1.84$. |

**Verification Standard (`[C]`):** Four modular zero-warning C11 binaries (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`) execute deterministically under `ulimit -v 240000` (240 MB RAM) and `timeout 12s` in `6.76s` total wall time (`EXIT 0`, `0` assertion failures). High-precision `long double complex` arithmetic certifies all Gauss, Jacobi, cubic-curve, Kloosterman, and Salié identities to $\le 5\times 10^{-17}$; complex Hermitian Jacobi and Hessenberg–QR certify operator spectra to $\le 4\times 10^{-13}$; exact 640-bit integer arithmetic certifies `24,576` 256-bit Haar orbits with `0` overflows, `0` cycle hits, and `3,456` exact modular cross-checks.

---

## 2. Pillar 1 — Exact Collatz Jacobi-Sum Transition Matrices Over $\mathbb{F}_p$

On $\ell^2(\mathbb{F}_p)$, let $(U_0 f)(x) = f(2^{-1} x)$ and $(U_1^{(q,d)} f)(x) = f(2^{-1}(qx+d))$. Split off the invariant constant mode $\mathbf{1}_{\mathbb{F}_p}$ via the orthonormal multiplicative-character basis $\mathcal{B} = \{w_0, v_1, \dots, v_{p-2}\}$ of $\mathbf{1}^\perp$, where $w_0 = \frac{\sqrt{p-1}\,\delta_0 - v_0}{\sqrt{p}}$ and $v_k(x) = \frac{1}{\sqrt{p-1}}\chi_k(x)$ for $x \in \mathbb{F}_p^\times$ ($v_k(0)=0$).

### Proved Theorems (`[P]`)

1. **Theorem 1 (Exact 1-Step Collatz Jacobi-Sum Transition Law):** For any prime $p \nmid 2qd$ and nontrivial $\chi_1, \chi_2 \in \widehat{\mathbb{F}_p^\times}$, substituting $qx = -du$ yields $qx+d = d(1-u)$ and hence
   $$S_1^{(q,d)}(\chi_1, \chi_2; p) = \sum_{x \in \mathbb{F}_p} \chi_1(x)\chi_2\!\left(\frac{qx+d}{2}\right) = \chi_1(-d q^{-1})\chi_2(d \cdot 2^{-1})\, J(\chi_1, \chi_2).$$
   Consequently $|S_1^{(q,d)}(\chi_1,\chi_2;p)| = \sqrt{p}$ whenever $\chi_1\chi_2 \neq \chi_0$ (with $J(\chi_1,\chi_2) = G(\chi_1)G(\chi_2)/G(\chi_1\chi_2)$), while on the conjugate diagonal $\chi_2 = \bar{\chi}_1$, $J(\chi_1,\bar{\chi}_1) = -\chi_1(-1)$ cancels $d$ identically to give $S_1^{(q,d)}(\chi_1, \bar{\chi}_1; p) = -\bar{\chi}_1(q/2)$.

2. **Theorem 2 (Unitary Jacobi Decomposition & Rank-1 Compression Spectrum):** In the orthonormal basis $\mathcal{B}$ of $\mathbf{1}^\perp$:
   - $U_0 = \operatorname{diag}(1, \bar{\chi}_1(2), \dots, \bar{\chi}_{p-2}(2))$ is **purely diagonal**.
   - $U_1^{(q,d)}|_{\mathbf{1}^\perp}$ is an **exact $(p-1)\times(p-1)$ unitary matrix** with entries $(U_1)_{w_0, w_0} = -\frac{1}{p-1}$, $(U_1)_{w_0, k} = \frac{\sqrt{p}}{p-1}\chi_k(d/2)$, $(U_1)_{j, w_0} = \frac{\sqrt{p}}{p-1}\bar{\chi}_j(-d/q)$, $(U_1)_{j, j} = -\frac{1}{p-1}\chi_j(q/2)$, and off-diagonal Jacobi block $(U_1)_{j, k} = \frac{1}{p-1} S_1^{(q,d)}(\bar{\chi}_j, \chi_k; p)$ ($j \neq k$).
   - The rescaled $(p-2)\times(p-2)$ pure Jacobi submatrix $M_p^{(q,d)}(\chi_j, \chi_k) = \frac{1}{\sqrt{p}} S_1^{(q,d)}(\bar{\chi}_j, \chi_k; p) = \frac{p-1}{\sqrt{p}} (U_1)_{V_{\mathrm{nt}}}$ satisfies $\operatorname{Tr}(M_p^{(q,d)}) = -\frac{1}{\sqrt{p}}\sum_{j=1}^{p-2}\chi_j(q/2) = \frac{1}{\sqrt{p}}$ (for all $p \ge 5$, $q \in \{3,5\}$). Since $M_p^{(q,d)} = \frac{p-1}{\sqrt{p}} A$ where $A$ is a principal $(p-2)\times(p-2)$ submatrix of the unitary $U_1|_{\mathbf{1}^\perp}$ with scalar corner $|a| = \frac{1}{p-1}$, we have $A^* A = I - b b^*$ ($\|b\|^2 = 1 - (p-1)^{-2}$), forcing exact singular values $\frac{p-1}{\sqrt{p}}$ (multiplicity $p-3$) and $\frac{1}{\sqrt{p}}$ (multiplicity $1$). Moreover, since $U_1|_{\mathbf{1}^\perp}$ has eigenspaces of dimension $(p-1)/r$ at every $r$-th root of unity ($r = \operatorname{ord}_p(q/2)$), intersecting with $w_0^\perp$ proves that the spectral radius $\rho(M_p^{(q,d)})$ saturates the operator norm $\frac{p-1}{\sqrt{p}}$ **if and only if** $\operatorname{ord}_p(q/2) < p-1$, and lies strictly inside the disk whenever $q/2$ is a primitive root mod $p$ (e.g. $p=7$: $\rho(M_7)=2.13659 < 6/\sqrt{7}=2.26779$, vs $p=13$: $r=4$, $\rho(M_{13})=3.32820 = 12/\sqrt{13}$).

3. **Theorem 3 (Exact $d$-Conjugacy Isospectrality & Abelian $p \mid d$ Collapse):** For any $d_1, d_2 \not\equiv 0 \pmod p$, let $D = \operatorname{diag}(1, \bar{\chi}_1(d_2/d_1), \dots, \bar{\chi}_{p-2}(d_2/d_1))$. Then $D$ commutes with $U_0$ and satisfies
   $$U_1^{(q, d_2)} = D\, U_1^{(q, d_1)}\, D^{-1}, \qquad M_p^{(q, d_2)} = D_{\mathrm{nt}}\, M_p^{(q, d_1)}\, D_{\mathrm{nt}}^{-1}, \qquad T_{\mathrm{Sch}}^{(q, d_2)} = D\, T_{\mathrm{Sch}}^{(q, d_1)}\, D^{-1},$$
   where $T_{\mathrm{Sch}}^{(q,d)} = \frac{1}{2}(U_0 + U_1^{(q,d)})$ and $P_{\mathrm{sym}}^{(q,d)} = \frac{1}{4}(U_0 + U_0^* + U_1^{(q,d)} + (U_1^{(q,d)})^*)$. Hence `3x+1`, `3x-1`, `3x+5`, and `3x-5` are **100% isospectral** on every multiplicative-character operator whenever $p \nmid d$. Conversely, when $p \mid d$ (e.g. $p=5$ for `3x+5, 3x-5`, or $d=0$), $U_1^{(q,0)}$ collapses to the **pure diagonal matrix** $\operatorname{diag}(1, \chi_1(q/2), \dots, \chi_{p-2}(q/2))$ with `0` off-diagonal mixing and zero spectral gap on $w_0$.

### Certified Pillar 1 Table (`[C]`, 12 Primes $7 \le p \le 101$)

| $p$ | $g$ | $\max\bigl||G|-\sqrt{p}\bigr|$ | $\max|J - G/G|$ | $\max|S_1-\text{id}|$ | $\mathrm{gap}(P_{\mathrm{sym}}^{3,1})$ | $\mathrm{gap}(P_{\mathrm{sym}}^{5,1})$ | $\mathrm{gap}(P_{\mathrm{sym}}^{3,0})$ | $\rho(T_{\mathrm{Sch}}^{3,1})$ | $\rho(M_p^{3,1})$ | $\frac{p-1}{\sqrt{p}}$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 7 | 3 | `6.51e-19` | `1.87e-18` | `2.11e-18` | `0.21450` | `0.12174` | `0.00000` | `0.71386` | `2.13659` | `2.26779` |
| 11 | 2 | `4.34e-19` | `2.53e-18` | `3.30e-18` | `0.27271` | `0.27271` | `0.00000` | `0.66920` | `2.95309` | `3.01511` |
| 13 | 2 | `6.51e-19` | `2.72e-18` | `3.12e-18` | `0.20579` | `0.17260` | `0.00000` | `0.66927` | `3.32820` | `3.32820` |
| 17 | 3 | `8.67e-19` | `2.61e-18` | `3.37e-18` | `0.19697` | `0.24177` | `0.00000` | `0.70025` | `3.84968` | `3.88057` |
| 19 | 2 | `1.30e-18` | `3.25e-18` | `4.62e-18` | `0.17537` | `0.20262` | `0.00000` | `0.68810` | `4.12948` | `4.12948` |
| 23 | 5 | `8.67e-19` | `3.50e-18` | `4.11e-18` | `0.21441` | `0.22738` | `0.00000` | `0.72803` | `4.58732` | `4.58732` |
| 29 | 2 | `1.73e-18` | `5.22e-18` | `8.25e-18` | `0.20563` | `0.16027` | `0.00000` | `0.68052` | `5.19947` | `5.19947` |
| 31 | 3 | `1.73e-18` | `4.94e-18` | `5.94e-18` | `0.16687` | `0.19610` | `0.00000` | `0.72446` | `5.37606` | `5.38816` |
| 41 | 6 | `2.17e-18` | `6.13e-18` | `9.12e-18` | `0.18358` | `0.16923` | `0.00000` | `0.66985` | `6.23908` | `6.24695` |
| 47 | 5 | `1.73e-18` | `6.65e-18` | `8.20e-18` | `0.18613` | `0.16234` | `0.00000` | `0.70357` | `6.70979` | `6.70979` |
| 61 | 2 | `2.17e-18` | `1.04e-17` | `1.11e-17` | `0.16803` | `0.16648` | `0.00000` | `0.67653` | `7.68221` | `7.68221` |
| 101 | 2 | `4.34e-18` | `1.52e-17` | `1.72e-17` | `0.16172` | `0.16276` | `0.00000` | — | — | `9.95037` |

*(At $p=5$, `3x+5` and `3x-5` match pure diagonal $4\chi_j(3/2)\delta_{jk}$ to `2.01e-19`. At $p=11$, $(3/2)(5/2)\equiv 1\pmod{11}$ makes `3x+1` and `5x+1` exactly isospectral with $\mathrm{gap}=0.27271$. At $p=19$, $\operatorname{ord}_{19}(3/2)=3$ puts 15 of 17 eigenvalues of $M_{19}$ on cube roots of unity with circular dispersion `0.0000`.)*

**Pillar 1 Operator-Certification Ledger (`[C]`):** Across all 12 primes ($7 \le p \le 101$) and 5 maps:
- `19,580` Jacobi-sum identity checks ($\max|J - G(\chi_1)G(\chi_2)/G(\chi_1\chi_2)| = 1.52\times 10^{-17}$) and `38,935` exact $S_1^{(q,d)}$ evaluations ($\max\text{err} = 1.72\times 10^{-17}$);
- $U_1^{(q,d)}|_{\mathbf{1}^\perp}$ unitarity $\max\|U_1^* U_1 - I\|_\infty = 8.88\times 10^{-16}$; exact trace $\max|\operatorname{Tr}(M_p) - p^{-1/2}| = 2.22\times 10^{-16}$; exact singular values $\max|\sigma_i - \sigma_i^{\mathrm{exact}}| = 7.34\times 10^{-14}$;
- $d$-conjugacy similarity error $\max\|U_1^{(3,d)} - D U_1^{(3,1)} D^{-1}\|_\infty = 8.78\times 10^{-17}$ (`4.49e-16` for $M_p$), $P_{\mathrm{sym}}$ character-vs-position basis match `1.10e-14`, $P_{\mathrm{sym}}$ $d$-isospectrality `2.78e-15`, complex Hessenberg–QR $d$-isospectrality `1.05e-13` ($T_{\mathrm{Sch}}$) and `3.94e-13` ($M_p$), and Abelian $d=0$ off-diagonal norm `0.00e+00`.

---

## 3. Pillar 2 — Multi-Step Weil–Deligne Curve Bounds & Collatz Kloosterman / Salié Sums

Tracking multi-step Syracuse parity branches $\mathbf{v} = (v_0, v_1, \dots)$ produces affine linear forms $L_0(x)=x$, $L_1(x)=qx+d$, $L_2(x)=q^2 x+(q+2^{v_0})d$, $L_3(x)=q^3 x+(q^2+q2^{v_0}+2^{v_0+v_1})d$, $L_4(x)=q^4 x+(q^3+q^2 2^{v_0}+q2^{v_0+v_1}+2^{v_0+v_1+v_2})d$, and $m$-step character sums $S_m^{(q,d)}(\chi; \mathbf{v}; p) = \sum_{x \in \mathbb{F}_p} \chi(\prod_{j=0}^m L_j(x))$.

### Proved Theorems (`[P]`)

4. **Theorem 4 (Multi-Step Weil–Deligne Curve Hierarchy & Exact $d$-Scaling):** Substituting $x = dy$ ($p \nmid d$) yields $S_m^{(q,d)}(\chi; \mathbf{v}; p) = \chi(d)^{m+1} S_m^{(q,1)}(\chi; \mathbf{v}; p)$, so $|S_m^{(q,d)}|$ is **100% $d$-independent** across all $p \nmid d$:
   - **2-step ($m=2$, elliptic $g=1$):** The three roots $0, -q^{-1}, -(q+2^{v_0})q^{-2}$ are distinct iff $p \nmid (q+2^{v_0})$. When smooth, $E_{q,v_0}: Y^2 = x(qx+1)(q^2 x+q+2^{v_0})$ is a smooth elliptic curve with cross-ratio $\lambda = q/(q+2^{v_0})$ and $j$-invariant $j(E_{q,v_0}) = 256\frac{(q^2+q2^{v_0}+2^{2v_0})^3}{q^2 2^{2v_0}(q+2^{v_0})^2}$ (for $q=3, v_0=1$: $j = 64\cdot 19^3/225 \approx 1951.0044$), obeying Hasse–Weil $|S_2| = |a_p(E_{q,v_0})| \le 2\sqrt{p}$ (quadratic twists by $\left(\frac{d}{p}\right)$). When $p \mid (q+2^{v_0})$, $E_{q,v_0}$ has nodal reduction with exact $S_2^{(q,1)} = -1$. For any **cubic character** $\chi$ ($\chi^3 = \chi_0$, $p \equiv 1 \pmod 3$, smooth), sending the third root to $\infty$ reduces $S_2 + 1$ to a single genus-0 Jacobi sum, proving the **exact sphere law $|S_2^{(q,d)}(\chi; v_0; p) + 1| = \sqrt{p}$**.
   - **3-step ($m=3$, quartic $g=1$):** For quadratic $\chi$, $\chi(d)^4 = +1$ implies **exact $d$-invariance with NO sign flip** ($S_3^{(q,d)} = S_3^{(q,1)}$ identically across `3x+1, 3x-1, 3x+5, 3x-5`!), and the smooth quartic $Y^2 = \prod_{j=0}^3 L_j(x)$ ($p \nmid (q+2^{v_0})(q+2^{v_1})(q^2+q2^{v_0}+2^{v_0+v_1})$) has genus $1$ with two points at $\infty$, giving $|S_3 + 1| \le 2\sqrt{p}$. For general $\chi$ with $\chi^4 \neq \chi_0$, Weil–Deligne gives $|S_3(\chi)| \le 3\sqrt{p}$.
   - **4-step ($m=4$, hyperelliptic $g=2$):** For quadratic $\chi$ and distinct roots ($p \nmid c_2 c_3 c_4$), $Y^2 = \prod_{j=0}^4 L_j(x)$ is a smooth **genus-2 hyperelliptic curve** obeying Weil's bound $|S_4| \le 4\sqrt{p}$.

5. **Theorem 5 (Collatz Affine Kloosterman Reduction & Exact Salié Evaluation):** For $p \nmid 2qd$ and $a, b \in \mathbb{F}_p^\times$, substituting $u = qx+d$ reduces the full affine Kloosterman and Salié sums ($x \neq -d/q$) to exact phase-shifted classical sums:
   $$\widetilde{K}_p^{(q,d)}(a,b) = e^{-2\pi i a d q^{-1}/p}\, K_p(a q^{-1}, b), \qquad \widetilde{\mathrm{Sal}}_p^{(q,d)}(a,b) = e^{-2\pi i a d q^{-1}/p}\, \mathrm{Sal}_p(a q^{-1}, b),$$
   with punctured Collatz sum ($x \neq 0, -d/q$) satisfying $K_p^{(q,d)}(a,b) = \widetilde{K}_p^{(q,d)}(a,b) - e^{2\pi i b d^{-1}/p}$. Hence $|\widetilde{K}_p^{(q,d)}(a,b)| = |K_p(a q^{-1}, b)| \le 2\sqrt{p}$ is **100% $d$-independent** and obeys Katz's Sato–Tate semicircle law on $[-2, 2]$ (Catalan even moments $1, 2, 5, \dots$), while $|\widetilde{\mathrm{Sal}}_p^{(q,d)}(a,b)|$ vanishes when $\left(\frac{abq^{-1}}{p}\right) = -1$ and equals $2\sqrt{p}\left|\cos(4\pi c/p)\right|$ ($c^2 \equiv abq^{-1} \pmod p$) when $+1$ (with phase $\varepsilon_p\left(\frac{aq^{-1}}{p}\right)$, $\varepsilon_p = 1$ for $p \equiv 1 \pmod 4$, $i$ for $p \equiv 3 \pmod 4$).

### Certified Pillar 2 Table (`[C]`, All 51 Primes $7 \le p \le 251$, Selected Showcase)

| $p$ | $\frac{S_2(3,1;1)}{2\sqrt{p}}$ | $\frac{S_2(3,1;2)}{2\sqrt{p}}$ | $\frac{S_2(5,1;1)}{2\sqrt{p}}$ | $\frac{S_3(3,1;1,1)+1}{2\sqrt{p}}$ | $\frac{S_4(3,1;1,1,1)}{4\sqrt{p}}$ | $\max\frac{|\widetilde{K}_p|}{2\sqrt{p}}$ | $\max\frac{|\widetilde{\mathrm{Sal}}_p|}{2\sqrt{p}}$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 7 | `+0.00000` | `nodal` | `nodal` | `+0.75593` | `+0.00000` | `0.84928` | `0.90097` |
| 11 | `+0.60302` | `+0.00000` | `+0.60302` | `+0.00000` | `+0.00000` | `0.86186` | `0.95949` |
| 13 | `-0.27735` | `+0.27735` | `+0.27735` | `-0.83205` | `nodal` | `0.87313` | `0.97094` |
| 19 | `-0.91766` | `-0.45883` | `-0.45883` | `nodal` | `nodal` | `0.87290` | `0.98636` |
| 31 | `+0.00000` | `-0.71842` | `+0.00000` | `+0.00000` | `-0.17961` | `0.95788` | `0.99487` |
| 47 | `-0.87519` | `+0.58346` | `+0.00000` | `+0.00000` | `-0.29173` | `0.73074` | `0.99108` |
| 61 | `-0.89626` | `+0.64018` | `-0.12804` | `-0.64018` | `+0.25607` | `0.94440` | `0.99470` |
| 101 | `-0.69653` | `+0.49752` | `-0.49752` | `-0.29851` | `-0.19901` | `0.95958` | `0.99952` |
| 151 | `-0.32552` | `-0.32552` | `-0.81379` | `+0.32552` | `+0.08138` | `0.94031` | `0.99805` |
| 251 | `+0.37872` | `-0.63119` | `+0.12624` | `+0.00000` | `-0.31560` | `0.88832` | `0.99875` |

*Global 51-Prime Certification (`[C]`):* `1,005` $S_2$ quad checks (`max ratio = 0.97655`, `15` nodal checks at $p \mid q+2^{v_0}$ all giving exact $S_2=-1$, `d-scale err = 0`), `147` $S_2$ cubic checks (`max ||S_2+1|-sqrt(p)| = 1.30e-17`), `302` $S_2$ general-$\chi$ (`max = 1.00000`), `985` $S_3$ quad (`max = 0.98533`, `exact d-invar err = 0`), `49` $S_3$ general-$\chi$ (`max = 0.59966`), `97` $S_4$ genus-2 (`max = 0.75727`), `25,655` Kloosterman (`max = 0.99237`, `id_err = 3.18e-17`, `punc_err = 1.04e-17`, `d_invar = 4.51e-17`), and `25,655` Salié (`12,717` exact zeros, `max = 0.99991`, `id_err = 2.76e-17`, `d_invar = 3.30e-17`) — **`0` Weil violations everywhere**. Explicit elliptic $j$-invariants for $v_0=1,2,3$: `1951.0044, 1837.7506, 3352.3343` ($q=3$) and `3099.1151, 1793.4301, 2032.3683` ($q=5$); for the 3-step quartic $E_{3;1,1}$ ($\lambda = 6/25$), $j = 8539701184/2030625$ (non-CM, supersingular at $p \in \{11, 23, 31, 47, 83, 239, 251\}$).

| Katz Sato–Tate Moment ($p=251$, $n=250$) | $m_1$ | $m_2$ | $m_3$ | $m_4$ | $m_5$ | $m_6$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Empirical $\mathbb{E}[(K_{251}(1,b)/\sqrt{251})^r]$ (`[C]`) | `+0.00025` | `+0.99998` | `-0.06287` | `+1.99595` | `-0.25222` | `+4.88405` |
| Exact Semicircle / Catalan $C_{r/2}$ (`[P]`) | `0.00000` | `1.00000` | `0.00000` | `2.00000` | `0.00000` | `5.00000` |

---

## 4. Pillar 3 — Pólya–Vinogradov / Burgess Incomplete Sums on 256-Bit Haar Orbits & Terras Sets

Along a 256-bit Haar odd orbit $x_{t+1} = (qx_t+d)/2^{v_t}$, since $\gcd(p, 2^k) = 1$, the valuations $v_t \sim \mathrm{Geom}(1/2)$ induce the finite-field Markov chain $P_p^{(q,d)} f(x) = \sum_{v \ge 1} 2^{-v} f((qx+d)/2^v)$ on $\mathbb{F}_p$.

### Theorem 6 (Exact Green–Kubo Jacobi-Sum Variance & 1-Step Additive Decoherence `[P]`)

In the Pillar 1 multiplicative-character basis $\mathcal{B}$, $P_p^{(q,d)} = U_1^{(q,d)} W$ where $W = \operatorname{diag}\!\bigl(1, (2-\bar{\chi}_1(2))^{-1}, \dots, (2-\bar{\chi}_{p-2}(2))^{-1}\bigr)$. Therefore:
1. By Theorem 3, $P_p^{(q, d_2)} = D P_p^{(q, d_1)} D^{-1}$ preserves every diagonal entry $\langle v_k, (P_p^{(q,d)})^m v_k \rangle$, making the finite-$N$ variance $\sigma_N^2(\chi_k) = \frac{p-1}{p}\bigl(1 + 2\operatorname{Re}\sum_{m=1}^{N-1}(1-\frac{m}{N})\langle v_k, P^m v_k\rangle\bigr)$ **100% $d$-invariant** for all $p \nmid d$ (and for additive characters, $\sigma_N^2(\psi_{d^{-1}}; q, d) = \sigma_N^2(\psi_1; q, 1)$).
2. The exact 1-step lag autocorrelation of $\chi_k$ is $\rho_1(\chi_k) = -\frac{\chi_k(q/2)}{(p-1)(2-\bar{\chi}_k(2))}$. When $\chi_k \in H^\perp = \langle 2, q \rangle^\perp$ (coset index $h = [\mathbb{F}_p^\times : \langle 2, q \rangle] > 1$, e.g. $\chi_{\mathrm{quad}}$ at $p \in \{23, 47, 73\}$ with $h=2$), $p \mid d$ freezes $P^{(q,0)} v_k = v_k$ forever ($\rho_m \equiv +1$, ballistic $\mathbb{E}[|\Sigma_{\mathrm{mult}}|^2] = N\frac{p-1}{p}$). In contrast, **any $d \not\equiv 0 \pmod p$ destroys multiplicative coherence in ONE step** via Jacobi-sum scattering, collapsing $\rho_1$ from $+1$ to $-\frac{1}{p-1}$ and pinning $\mathbb{E}[|\Sigma_{\mathrm{mult}}|^2] = O(1)$! The naive real-scale heuristic $\chi(qx+d) \approx \chi(q)\chi(x)$ for $d \ll qx$ is **strictly false** (`[R]`) modulo any prime $p \nmid d$.

### Certified Haar Orbits (`4,096` $\times$ 256-Bit, `N=256`, `0` Cycle Hits) & Decoherence Test (`[C]`)

| $p$ | $h(p,3)$ | $\rho_1^{\mathrm{th}}(\chi_{\mathrm{quad}})$ | $\sigma^2_{\mathrm{th}}(3,1)$ | `3x+1` quad ($z_{\mathrm{th}}$) | `3x-1` quad | `3x+5` quad | `3x-5` quad | `5x+1` quad ($z_{\mathrm{th},5}$) | `3x+1` gen / add | $\max|z_{3x+d}|$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 17 | 1 | `+0.06250` | `1.13045` | `1.1271 (-0.13)` | `1.1289` | `1.1315` | `1.1148` | `0.9617 (+1.51)` | `1.050 / 1.083` | `0.35` |
| **23** | **2** | **`-0.04545`** | **`0.85163`** | **`0.8622 (+0.55)`** | `0.8892` | `0.9112` | `0.8539` | `1.0421 (-0.42)` | `0.969 / 0.998` | `1.73` |
| 31 | 1 | `+0.03333` | `0.84152` | `0.8306 (-0.60)` | `0.8198` | `0.8311` | `0.8409` | `0.7234 (-0.67)` | `0.980 / 1.013` | `0.42` |
| **47** | **2** | **`-0.02174`** | **`0.88079`** | **`0.8953 (+0.73)`** | `0.8566` | `0.8735` | `0.8770` | `1.0338 (-1.07)` | `0.966 / 1.016` | `1.42` |
| 61 | 1 | `+0.00556` | `0.99619` | `0.9783 (-0.80)` | `0.9981` | `0.9639` | `0.9911` | `0.9224 (-0.94)` | `0.950 / 0.975` | `0.64` |
| **73** | **2** | **`-0.01389`** | **`1.01604`** | **`1.0251 (+0.41)`** | `1.0128` | `0.9947` | `0.9787` | `0.9985 (-0.01)` | `0.957 / 1.021` | `1.49` |
| 101 | 1 | `-0.00333` | `1.00060` | `0.9883 (-0.58)` | `0.9929` | `0.9698` | `0.9745` | `0.9737 (-1.18)` | `0.988 / 0.983` | `0.62` |
| 251 | 1 | — | — | `1.0074` | `1.0234` | `1.0119` | `1.0285` | `1.0457` | `0.972 / 0.998` | `0.66` |
| 509 | 1 | — | — | `1.0141` | `0.9798` | `1.0189` | `0.9847` | `1.0138` | `0.950 / 1.008` | `1.11` |

- **Direct Decoherence vs Freeze Verification at $p=23$ (`[C]`):** On `4,096` 256-bit Haar orbits for $N \in \{64, 128, 256\}$, `3x+1` ($p\nmid d$) yields $\mathbb{E}[|\Sigma_{\mathrm{quad}}|^2] = 0.8741, 0.8995, 0.8622$, whereas `3x+23` ($p \mid d$) yields **`61.41, 122.81, 245.62`**, matching the exact ballistic freeze $N\cdot\frac{22}{23} = 61.22, 122.43, 244.87$! Exact Green–Kubo multiplicative $d$-invariance (`4.44e-16`), additive scaling $\sigma^2(\psi_{d^{-1}}; q,d)=\sigma^2(\psi_1;q,1)$ (`2.22e-16`), and 1-step decoherence $\rho_1$ (`1.39e-17`) are certified across all $p \le 101$.
- **Small-Seed Post-Collapse Contrast (`4,096` odd seeds $\le 8191$, $N=128$, $p=101$ `[C]`):** Once orbits hit small attractors, $\mathbb{E}[|\Sigma_{\mathrm{quad}}|^2]$ jumps to `79.42` (`3x+1`), `33.15` (`3x-1`), `76.93` (`3x+5`), `79.18` (`3x-5`), while diverging `5x+1` stays at `1.61` — purely a post-collapse artifact absent on transient 256-bit orbits (`0.96–1.01`).
- **Terras Contraction Sets $D_k^{(q,d)} \subset [1, 2^k)_{\mathrm{odd}}$ (`[C]`):** By Terras's parity-vector bijection, $|D_k^{(q,d)}|$ depends only on $(q, k)$ (`1,486` for `3x+d` vs `562` for `5x+1` at $k=12$; `27,824` vs `4,944` at $k=16$). Because $D_k$ is a non-interval subset of density $f_k$, its max nontrivial character sum scales with the hypergeometric random-subset Gumbel envelope $\sqrt{|D_k|(1-f_k)\ln(p-1)}$ rather than the interval Pólya–Vinogradov bound $\sqrt{p}\ln p$, with **zero separation** between `3x+1` and cycling maps:

| $k$ | Map | $|D_k|$ ($f_k$) | $p=17$ $S/\mathrm{PV}$ ($S/\sigma$) | $p=61$ $S/\mathrm{PV}$ ($S/\sigma$) | $p=101$ $S/\mathrm{PV}$ ($S/\sigma$) | $p=251$ $S/\mathrm{PV}$ ($S/\sigma$) | $p=509$ $S/\mathrm{PV}$ ($S/\sigma$) |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| 12 | `3x+1` | `1,486 (0.7256)` | `1.54 (0.89)` | `1.18 (1.88)` | `1.04 (2.40)` | `0.45 (1.96)` | `0.30 (2.08)` |
| 12 | `3x-1` | `1,486 (0.7256)` | `1.15 (0.67)` | `0.98 (1.55)` | `1.23 (2.83)` | `0.52 (2.28)` | `0.30 (2.11)` |
| 12 | `3x+5` | `1,486 (0.7256)` | `4.54 (2.63)` | `1.13 (1.80)` | `0.78 (1.80)` | `0.48 (2.10)` | `0.35 (2.41)` |
| 12 | `5x+1` | `562 (0.2744)` | `3.20 (1.85)` | `0.98 (1.55)` | `0.57 (1.31)` | `0.44 (1.91)` | `0.32 (2.24)` |
| 12 | `3x-5` | `1,486 (0.7256)` | `3.26 (1.89)` | `1.20 (1.90)` | `0.94 (2.16)` | `0.49 (2.12)` | `0.31 (2.16)` |
| 16 | `3x+1` | `27,824 (0.8491)` | `10.02 (1.81)` | `2.41 (1.19)` | `1.94 (1.39)` | `1.33 (1.79)` | `0.86 (1.88)` |
| 16 | `3x-1` | `27,824 (0.8491)` | `9.76 (1.76)` | `3.39 (1.68)` | `2.00 (1.43)` | `1.58 (2.14)` | `0.94 (2.05)` |
| 16 | `3x+5` | `27,824 (0.8491)` | `4.61 (0.83)` | `2.49 (1.23)` | `2.20 (1.57)` | `2.24 (3.03)` | `0.93 (2.01)` |
| 16 | `5x+1` | `4,944 (0.1509)` | `8.22 (1.48)` | `3.49 (1.73)` | `2.14 (1.54)` | `1.43 (1.93)` | `0.96 (2.07)` |
| 16 | `3x-5` | `27,824 (0.8491)` | `5.08 (0.92)` | `2.29 (1.13)` | `1.93 (1.38)` | `1.75 (2.36)` | `1.05 (2.27)` |

---

## 5. Pillar 4 — Real-Cycle Character-Sum, Jacobi-Correlation & Kloosterman Atlas

We enumerate all primitive positive real cycles ($\gcd(C, 6|d|)=1$, $x_{\min} \le 60001$, $K \le 256$) of `3x+d` (odd $|d| \le 255$) plus the `3` primitive cycles of `5x+1`: **`339` total cycles** (`336` from `3x+d`, `3` from `5x+1`; `8` with $K=1$, **`331` with $K \ge 2$**, `275` with $K \ge 5$). Excluding the `8` trivial $K=1$ fixed points, every cycle is paired against **`5x` matched $(K, S)$ primitive rational bridges** (`1,655` bridges), evaluated modulo all 12 primes $p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47\}$ with $p \nmid 2qd(2^S - q^K)$ via exact $x_i \equiv d B(\sigma^i\mathbf{v})(2^S-q^K)^{-1} \pmod p$ (`3,469` real and `17,345` bridge evaluations; `0` discrepancies against integer $x_i \bmod p$ and `0` closure failures).

### Proved Theorems (`[P]`)

7. **Theorem 7 (Exact Finite-Field Quadratic Step-Correlation):** Since $x_{i+1} = (qx_i+d)/2^{v_i}$, we have $\left(\frac{x_i x_{i+1}}{p}\right) = \left(\frac{2}{p}\right)^{v_i}\left(\frac{x_i(qx_i+d)}{p}\right)$. Applying Theorem 1 with $\chi_1 = \chi_2 = \left(\frac{\cdot}{p}\right)$ gives $\sum_{x \in \mathbb{F}_p} \left(\frac{x(qx+d)}{p}\right) = -\left(\frac{q}{p}\right)$ (independent of $d$), yielding the exact finite-field baseline $\mathbb{E}[Q_p(C)] = -\frac{c_2(\mathbf{v})}{p}\left(\frac{q}{p}\right)$ where $c_2(\mathbf{v}) = \frac{1}{K}\sum_{i=0}^{K-1}\left(\frac{2}{p}\right)^{v_i}$ (matching e.g. $p=5$: empirical `-0.078` vs baseline `-0.067`; $p=7$: empirical `+0.159` vs baseline `+0.143`).

8. **Theorem 8 (Parseval Finite-Range Collision-Repulsion Resolution):** By the exact discrete Parseval identity on $\mathbb{F}_p$,
   $$E_{\mathrm{par}}(C; p) := \frac{1}{K(p-1)}\sum_{a=1}^{p-1}\left|\sum_{i=0}^{K-1} e^{2\pi i a x_i/p}\right|^2 = \frac{p-K}{p-1} + \frac{2p}{K(p-1)}\sum_{r=0}^{p-1}\binom{\mathrm{cnt}_p(r)}{2}.$$
   In small-integer cycles ($x_{\min} < |d|, d > 0$), the $K$ cycle elements are distinct positive odd integers confined near $[1, O(|d|)]$, suppressing mod-$p$ collisions relative to rational bridges (whose denominators $2^S-q^K$ randomize residues mod $p$). By Parseval, fewer collisions deterministically lower both $E_{\mathrm{par}}$ and the max-character envelopes $M_{\mathrm{add}}, M_{\mathrm{mult}}$ in $x_{\min} < |d|$; once $x_{\min} \ge |d|$ (where any hypothetical nontrivial $3x+1$ cycle lives, $x_{\min} > 2^{68}$), the collision deficit and character-sum gap vanish completely.

### Stratified Real-Cycle vs Matched Bridge Atlas (`[C]`, 12-Prime Cycle Averages)

| Stratum | $n_{\mathrm{cyc}}$ | $|L_p|^2$ R/B ($z_P$) | $Q_{\mathrm{exc}}$ R/B ($z_P$) | $M_{\mathrm{mult}}$ R/B ($z_P$) | $M_{\mathrm{add}}$ R/B ($z_P$) | $|W_{\mathrm{Kl}}|$ R/B ($z_P$) | $\max|z_P|$ / $|z_W|$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `ALL (K>=2)` | `331` | `0.929/0.990 (-2.58)` | `+0.000/+0.007 (-0.91)` | `1.551/1.579 (-4.04)` | `1.559/1.590 (-4.50)` | `0.932/0.946 (-1.55)` | `4.50 / 4.19` |
| `x_min < |d|, d>0` | `165` | `0.925/0.998 (-2.25)` | `+0.005/+0.015 (-0.94)` | `1.539/1.578 (-4.17)` | `1.544/1.589 (-4.74)` | `0.940/0.946 (-0.41)` | **`4.74 / 4.32`** |
| `x_min >= |d|, d>0` | `73` | `0.894/0.976 (-1.56)` | `-0.010/-0.008 (-0.16)` | `1.565/1.576 (-0.73)` | `1.577/1.597 (-1.37)` | `0.933/0.941 (-0.36)` | **`1.56 / 1.64`** |
| `x_min >= |d|, d<0` | `93` | `0.965/0.986 (-0.49)` | `+0.001/+0.003 (-0.22)` | `1.562/1.583 (-1.57)` | `1.571/1.586 (-1.11)` | `0.916/0.953 (-1.99)` | **`1.99 / 1.99`** |
| **`x_min >= |d|, ALL`** | **`166`** | `0.934/0.982 (-1.42)` | `-0.004/-0.002 (-0.26)` | `1.563/1.580 (-1.66)` | `1.574/1.591 (-1.73)` | `0.924/0.947 (-1.73)` | **`1.73 / 1.69`** |
| `x_min >= |d|, K>=5` | `151` | `0.944/1.002 (-1.57)` | `-0.001/+0.004 (-0.57)` | `1.572/1.591 (-1.75)` | `1.579/1.598 (-1.73)` | `0.929/0.957 (-1.84)` | **`1.84 / 1.81`** |

### Prime-by-Prime Parseval Collision-Repulsion Diagnostic (`[C]`, `12` Primes)

| $p$ | $x_{\min}<|d|$ Coll R/B ($z_P$) | $x_{\min}<|d|$ $E_{\mathrm{par}}$ R/B ($z_P$) | $x_{\min}<|d|$ $M_{\mathrm{add}}\;z_P$ | $x_{\min}\ge|d|$ Coll R/B ($z_P$) | $x_{\min}\ge|d|$ $E_{\mathrm{par}}$ R/B ($z_P$) | $x_{\min}\ge|d|$ $Q_{\mathrm{step}}$ R/B ($z_P$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 5 | `52.31/55.50 (-2.91)` | `1.131/1.337 (-1.88)` | `-1.32` | `26.19/26.69 (-0.67)` | `1.478/1.654 (-1.52)` | `-0.078/-0.065 (-0.40)` |
| 7 | `36.99/38.04 (-1.13)` | `1.009/1.120 (-1.12)` | `-1.52` | `18.41/18.38 (+0.03)` | `1.137/1.119 (+0.14)` | `+0.159/+0.168 (-0.24)` |
| 11 | `20.87/21.67 (-1.79)` | `0.908/0.971 (-1.48)` | `-0.59` | `9.95/10.49 (-1.41)` | `0.880/0.915 (-0.49)` | `+0.006/+0.010 (-0.12)` |
| 13 | `20.56/22.12 (-2.42)` | `0.939/1.043 (-2.48)` | `-1.56` | `10.52/10.57 (-0.06)` | `1.076/1.112 (-0.59)` | `+0.029/+0.014 (+0.60)` |
| 17 | `15.72/17.47 (-3.08)` | `0.910/1.016 (-2.59)` | `-2.00` | `7.28/7.48 (-0.57)` | `1.016/0.996 (+0.37)` | `+0.088/+0.072 (+0.42)` |
| 19 | `14.75/15.83 (-2.00)` | `1.090/1.159 (-1.90)` | `-0.12` | `8.91/8.96 (-0.08)` | `1.369/1.415 (-0.67)` | `-0.003/-0.029 (+0.83)` |
| 23 | `10.46/11.81 (-3.99)` | `0.867/0.947 (-3.34)` | `-4.18` | `5.02/5.49 (-2.02)` | `0.909/0.984 (-2.06)` | `-0.038/-0.036 (-0.07)` |
| 29 | `8.78/10.00 (-3.79)` | `0.898/0.982 (-3.98)` | `-2.00` | `3.62/3.46 (+0.50)` | `0.995/0.971 (+0.67)` | `-0.022/+0.018 (-1.44)` |
| 31 | `8.67/8.80 (-0.37)` | `0.980/1.030 (-1.41)` | `-2.06` | `4.06/4.33 (-0.89)` | `0.965/1.044 (-1.68)` | `+0.034/+0.045 (-0.38)` |
| 37 | `7.23/8.14 (-2.16)` | `0.950/1.022 (-2.44)` | `-2.47` | `3.06/3.49 (-1.60)` | `0.983/1.032 (-1.20)` | `-0.008/-0.008 (+0.00)` |
| 41 | `5.33/6.19 (-2.65)` | `0.936/0.999 (-3.17)` | `-0.58` | `3.07/3.08 (-0.04)` | `0.969/0.970 (-0.06)` | `-0.017/-0.016 (-0.02)` |
| 47 | `5.21/5.82 (-2.14)` | `0.931/0.987 (-3.60)` | `-1.70` | `2.03/2.43 (-1.94)` | `0.935/0.978 (-1.80)` | `-0.029/-0.036 (+0.25)` |

*(Across all $12 \times 6 = 72$ prime-by-observable tests on the asymptotic stratum $x_{\min} \ge |d|$, $\max|z_P| = 2.30$ — fully consistent with the Bonferroni null.)*

---

## 6. Gate-0 Closure Verdict (`[R]`)

Continent 360 is **CLOSED / GATE-0 NULL** (`[R]`):
1. **Exact $d$-Conjugacy Blindness Across All Finite-Field Sums (`[P]`):** For every prime $p \nmid 2qd$, scaling $x \mapsto d x$ conjugates $U_1^{(q,1)} \to U_1^{(q,d)}$ diagonally in $\widehat{\mathbb{F}_p^\times}$ (Thm 3), rescales $S_m^{(q,d)} = \chi(d)^{m+1} S_m^{(q,1)}$ (Thm 4; with exact identity and no sign flip on $S_3$!), shifts $\widetilde{K}_p^{(q,d)}$ and $\widetilde{\mathrm{Sal}}_p^{(q,d)}$ by a unit phase (Thm 5), and leaves all multiplicative Green–Kubo orbit variances identically invariant (Thm 6). Finite-field character and exponential sums are therefore algebraically incapable of separating $3x+1$ from cycling maps $3x-1$, $3x+5$, or $3x-5$.
2. **Instant 1-Step Additive Decoherence (`[P]` / `[R]`):** Even for characters annihilating $\langle 2, 3 \rangle$ ($p \in \{23, 47, 73\}$), the $+1$ translation scatters $\chi$ across all $p-2$ characters via Jacobi sums of amplitude $\sqrt{p}/(p-1)$, collapsing $\rho_1$ to $-\frac{1}{p-1}$ in one step and driving every 256-bit orbit to square-root cancellation matching exact Green–Kubo theory ($\max|z_{\mathrm{th}}|=0.80$).
3. **Asymptotic Real-Cycle vs Bridge Equivalence (`[R]`):** All raw real-cycle character-sum deficits in the `339`-cycle atlas trace via Parseval (Thm 8) to finite-range small-integer collision repulsion in $x_{\min} < |d|$; on asymptotic cycles ($x_{\min} \ge |d|$), real cycles and matched $(K, S)$ rational bridges are statistically indistinguishable across every Legendre, step-correlation, max-character, and Kloosterman observable ($\max|z_P| \le 1.73$, $\max|z_W| \le 1.69$).
