# Wave 173A: Continents 357–358 (Tests 384–385, Candidate Dossier #145)

**Scope:** Two orthogonal fast-kill continents (`0 LOC` Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)), independently replay-verified in exact-arithmetic C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`):

- **Continent 357 (`Test 384`):** *Combinatorics on Words & Modern Repetitivity Measures* — Exact Burrows–Wheeler Transform (BWT) Runs `r` (MRS Sturmianity), Exact LZ77 `z`, Kempa–Prezza String Attractors `\gamma` & Substring Complexity `\delta`, and Duval Lyndon Factorizations (`15.00 s` replay, `0` errors).
- **Continent 358 (`Test 385`):** *Signed Graph Theory* — Harary–Zaslavsky Balance, Exact Frustration Index `\ell(\Sigma)`, Signed Switching Laplacians `L_\Sigma`, Atay–Liu Signed Cheeger Constant, Abelian Hofstadter `\pi`-Flux Tori, and `2`-Adic Order Harary Cycle-Parity Obstructions (`27.09 s` replay, `0` errors).

## Cross-Continent Executive Synthesis & Gate-0 Verdict

| Continent | Test | Core Headline Theorems (`[P]` / `[C]`) | Key Refutations (`[R]`) | Gate-0 Filter? |
|---|---|---|---|---|
| **C357** (Combinatorics on Words / BWT / LZ77 / Attractors) | `384` | **Exact Dyadic-Ruler Sorted-BWT & Triple Collapse** (`\delta=\gamma=r_{\mathrm{circ}}=k`, `55/55`); **Valuation-Parity Period-Doubling Dichotomy** (`\delta=\gamma=2` while `r_{\mathrm{circ}}\sim 2\log_2 n`, `55/55`); **Exact Unaccelerated–Compressed BWT Morphism Invariance** (`r_{\mathrm{circ}}(\phi(u))=r_{\mathrm{circ}}(u)` across `111,011/111,011` necklaces & `1,993/1,993` cycles/bridges, `0` errs); **1-Circuit Steiner vs Sturmian BWT Extremal Reversal** (`\mathrm{BWT}_{\mathrm{circ}}(1^K 0^M)=\mathtt{1}\mathtt{0}^{M-1}\mathtt{1}^{K-1}\mathtt{0}`, `r=4`, `190/190`, reversing `r` vs `z`); Exact MRS Sturmian Cycle Atlas (`13/331` `K\ge 2` real cycles have `r_{\mathrm{circ}}=2`, longest `3x-139` `K=7, S=11`) | Refutes temporal Haar repetitivity separation (`512`-bit `max|z_W|\le 1.82`; unmasks `256`-bit `N=512` `14%` burn-out & small-seed unary-tail `m_{\mathrm{Lyn}}` splitting); `10/10` Stratum B real-cycle metrics null (`\max|z_W|=0.67, \max|z_P|=0.90`) | **NO (`0`)** — universal spatial ruler laws, pure-Haar IID match, & complete `10/10` Stratum B null |
| **C358** (Signed Graph Theory / Frustration / Hofstadter `\pi`-Flux) | `385` | **Abelian Branch-Sign Trichotomy** (`87/87` pairs `p\le 199`, `0` errs: balanced iff `v_2(\mathrm{ord}_p(q))>v_2(\mathrm{ord}_p(2))`); **Quadratic-Reciprocity Signed Switching & Abelian Hofstadter `\pi`-Flux Torus** (`\Sigma_p^{\mathrm{Leg}}(q,d)\cong (\frac{d}{p})\Sigma_p^{\mathrm{Leg}}(q,1)`; for `p\equiv 5\pmod{12}`, `\Sigma_p^{\mathrm{Leg}}(3,0)\setminus\{0\}` is an exact Hofstadter `\pi`-flux torus with `\nu_{\min}=1-1/\sqrt{2}`, `h_{\mathrm{signed}}=1/4`, `\ell=(p-1)/2`); **Terras Signed Universality & `O(1/k)` Frustration Collapse** (`8/8` maps identical); **Exact `2`-Adic Haar Polarized Walk Law** (`C_{\mathrm{val}}(L)=(-1/3)^L`); **Exact `2`-Adic Order Harary Cycle-Parity Obstruction Theorem** (`335` cycles, `0` viols) | Refutes raw `x_{\min}<|d|` `S`-even cycle bias (`z=+3.95`) via `52/124` `p\mid d`-forced parity (unconstrained `32/72=0.4444`, `z=-0.94`; zero obstruction at `d=\pm 1`); `98/98` stratum `\times` metric real-cycle tests null (Stratum B `\max|z_W|=0.77`, global `\max|z|=1.69`) | **NO (`0`)** — branch-sign `d`-isomorphism, `8`-map Terras universality, & `98/98` stratified real-cycle null |

---

# Combinatorics on Words and Modern Repetitivity Measures on Affine Collatz Systems

## Executive Summary & Gate-0 Verdict

We conduct a four-pillar exact combinatorics-on-words and modern repetitivity-theory investigation of affine Syracuse dynamics $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ across the five-map control gauntlet (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `3x-5`), exhaustive binary conjugacy classes ($2 \le S \le 20$, $111{,}011$ primitive necklaces), $256$-bit and $512$-bit Haar ensembles ($4{,}096$ seeds) versus small odd seeds ($1 \dots 8{,}191$), and the complete canonical atlas of $339$ primitive positive real cycles ($336$ for $3x+d$ with odd $|d| \le 255$, $\gcd(C, 6|d|) = 1$, plus all $3$ positive `5x+1` cycles) matched $1{:}5$ against $1{,}655$ uniform primitive $(K, S)$ rational bridges (`7.69 s` execution across four self-checking zero-warning C11 binaries under strict 240 MB RAM and 12 s timeout guardrails; `0` IBWT, LZ77, LZ78, Duval Lyndon, string-attractor, or $512$-bit Böhm–Sontag certification errors). `[C]`

- **Gate-0 Separation Verdict `[R]`:** **NO modern repetitivity invariant—normalized substring complexity $\delta$, minimal string attractor $\gamma$, greedy overlapping/non-overlapping LZ77 ($z, z_{\mathrm{no}}$), LZ78 ($z_{78}$), circular or linear Burrows–Wheeler Transform run count ($r_{\mathrm{circ}}, r_{\mathrm{lin}}$), BWT-to-LZ ratio $r/z$, longest repeated factor ($\max\mathrm{LCP}$), Duval Lyndon factor count $m$, or Mantaci–Restivo–Sciortino (MRS) Sturmian distance $r_{\mathrm{circ}} - 2$—separates `3x+1` from cycling maps (`3x-1`, `3x+5`, `5x+1`, `3x-5`) on spatial or pure-Haar temporal dynamics, nor separates asymptotic real cycles ($x_{\min} \ge |d|$) from matched primitive $(K, S)$ rational bridges.** Every apparent discrepancy is completely explained by proved $2$-adic shift/morphism invariances, finite-bit burn-out or small-seed cycle capture, or Stratum A ($x_{\min} < |d|$) valley-jump selection bias.

### Headline Proved Theorems & Refutations

1. **Exact Dyadic-Ruler Sorted-BWT & Triple Collapse Theorem `[P][C]`:** For every odd $(q, d)$ and $k \ge 2$, the spatial Syracuse valuation word $W_k^{(q,d)} = (v_2(q(2i+1)+d))_{i=0}^{2^{k-1}-1}$ is a cyclic shift of the universal dyadic ruler $R_{k-1}$ (up to relabeling its unique peak $c^* \ge k$), forcing $\mathrm{BWT}_{\mathrm{circ}}(W_k^{(q,d)}) = c^*\,(k-1)^1\,(k-2)^2\cdots 2^{2^{k-3}}\,1^{2^{k-2}}$ (completely descending) and the exact triple collapse $\delta(W_k^{(q,d)}) = \gamma(W_k^{(q,d)}) = r_{\mathrm{circ}}(W_k^{(q,d)}) = k = |\Sigma|$, with canonical $z(R_{k-1}) = z_{\mathrm{no}}(R_{k-1}) = 2k - 2$ and $m_{\mathrm{Lyndon}}(R_{k-1}) = k$ (`55/55` exact across all five maps, $k=4\dots 14$).
2. **Valuation-Parity Period-Doubling Dichotomy & $\delta$-vs-$r$ Separation `[P][C]`:** The binary valuation-parity word $P_k^{(q,d)} = (v_2(q(2i+1)+d) \bmod 2)$ is primitive (conjugate to the period-doubling word $D_{k-1}$) iff $c^* \equiv k \pmod 2$, and a half-period square $D_{k-2}^2$ iff $c^* \equiv k - 1 \pmod 2$, yielding $\delta = \delta_{\mathrm{circ}} = \gamma = 2$ identically while $r_{\mathrm{circ}} = 2k - 4$ (primitive) or $2k - 6$ (square) grows unboundedly as $2\log_2 n$ (`55/55` exact).
3. **Exact Unaccelerated–Compressed Collatz BWT Morphism Invariance `[P][C]`:** Under the Sturmian encoding $\phi(0)=0, \phi(1)=10$ mapping any primitive compressed parity word $u \in \{0,1\}^S$ ($1 \le K < S$) to its `11`-forbidden unaccelerated Collatz word $\phi(u) \in \{0,1\}^{K+S}$, $\mathrm{BWT}_{\mathrm{circ}}(\phi(u)) = \mathrm{BWT}_{\mathrm{circ}}(u)\cdot \mathtt{0}^K$ letter-for-letter, hence $r_{\mathrm{circ}}(\phi(u)) = r_{\mathrm{circ}}(u)$ identically (`111,011/111,011` necklaces + `1,993/1,993` cycles/bridges, `0` errors).
4. **Exact BWT Parity, 1-Circuit Steiner Formula & Extremal Reversal `[P][C]`:** Every non-unary primitive $w \in \{0,1\}^S$ satisfies $\mathrm{BWT}_{\mathrm{circ}}(w)[0] = 1$, $\mathrm{BWT}_{\mathrm{circ}}(w)[S-1] = 0$, and even $r_{\mathrm{circ}}(w) \in 2\mathbb{Z} \cap [2, 2\min(K, S-K)]$, hitting $r_{\mathrm{circ}} = 2$ iff $w$ is Christoffel/Sturmian (MRS 2003: `127/127` for $S \le 20$). Every $1$-circuit Steiner word $1^K 0^M$ ($K, M \ge 2$) satisfies $\mathrm{BWT}_{\mathrm{circ}}(1^K 0^M) = \mathtt{1}\,\mathtt{0}^{M-1}\,\mathtt{1}^{K-1}\,\mathtt{0}$ ($r_{\mathrm{circ}} = 4$, `190/190`), reversing rank across repetitivity measures: Sturmian beats Steiner on $r_{\mathrm{circ}}$ ($2$ vs $4$) and $z_{\mathrm{no}}$ ($8$ vs $11$ at $(17,27)$), Steiner beats Sturmian on overlapping $z$ ($4$ vs $6$), while both tie on $\delta = \gamma = 2$.
5. **Exact Pure-Haar Temporal Nullity & 256-Bit Burn-Out Unmasking `[P][R][C]`:** On $4{,}096$ $256$-bit Haar seeds at $N=256$ (`0` captures) and $512$-bit Haar seeds at $N=512$ (`0` captures), all five maps match exact `IID-Bern(1/2)`, `Golden-Mean Markov(1/2)`, and `IID-Geom(1/2)` controls across every metric (`max |z_W| <= 2.03`). Running $256$-bit seeds to $N=512$ triggers $\sim 14\%$ cycle burn-out across all four `3x+d` maps (`67..83/512` captures vs `0/512` for `5x+1`), creating a spurious `maxLCP` spike (`z_W = +3.41`) that disappears at $512$-bit depth; small seeds ($1\dots 8{,}191$) collapse (`z_W = -460..-868`) with Duval $m_{\mathrm{Lyndon}}$ exploding on `3x+1` (`232.25` from `0^L` tail) vs fusing on `3x-1` (`4.07` from `01^L` tail).
6. **Complete Asymptotic Real-Cycle Repetitivity Nullity & Exact MRS Atlas `[R][C]`:** Exactly $13/331$ ($3.93\%$) non-trivial ($K \ge 2$) canonical real cycles are Christoffel/Sturmian ($r_{\mathrm{circ}} = 2$, longest `3x-139`, $x_{\min}=3{,}767, K=7, S=11$), matching matched bridges (`4.77%`, $z_W = -0.71, z_P = -0.90$). Unstratified excesses in $\delta_{\mathrm{circ}}(\mathrm{una})$ ($z_P = +3.20$) and $z_{\mathrm{avg}}$ ($z_P = +2.79$) reside 100% in Stratum A ($x_{\min} < |d|$, $z_P = +4.20 / +3.53$), collapsing to complete $10/10$ nullity in asymptotic Stratum B ($x_{\min} \ge |d|$, $n = 166$ vs $830$ bridges: $\max |z_W| = 0.67, \max |z_P| = 0.90$).

---

## Pillar 1: Spatial Toeplitz / Dyadic-Ruler / Terras Repetitivity Hierarchy

For odd integers $x_i = 2i + 1$ ($0 \le i < n = 2^{k-1}$, $k = 4 \dots 14$, $n = 8 \dots 8{,}192$), we analyze five spatial word families across all five affine maps: (i) the trivial 1-step indicator $B_k^{(q,d)}[i] = \mathbf{1}[v_2(qx_i+d)=1]$ (certified period-$2$ alternating `01...` or `10...` on `55/55` instances); (ii) the exact valuation word $W_k^{(q,d)}[i] = v_2(qx_i+d)$; (iii) the binary valuation-parity word $P_k^{(q,d)}[i] = v_2(qx_i+d) \bmod 2$; (iv) the 2-step binary parity word $B_{k,2}^{(q,d)}[i] = \mathbf{1}[v_2(qT_{q,d}(x_i)+d)=1]$; and (v) the Terras algebraic ($\Sigma_k^{\mathrm{alg}}$: first $t \le 64$ with $2^{S_t} > q^t$) and real orbit drop-time ($\Sigma_k^{\mathrm{real}}$: first $t \le 64$ with $T^t(x_i) < x_i$) words.

**Theorem 1.1 (Exact Dyadic-Ruler BWT, Substring Complexity, LZ77 & Lyndon Laws `[P]`):** *For every odd $(q, d)$ and $k \ge 2$, let $i^* \in \{0, \dots, 2^{k-1}-1\}$ be the unique index with $2i^* + 1 \equiv -d q^{-1} \pmod{2^k}$ and $c^* = v_2(q(2i^*+1)+d) \ge k$. For all $i \neq i^*$, the $2$-adic ultrametric identity yields $v_2(q(2i+1)+d) = 1 + v_2(i - i^*) < k$, so $W_k^{(q,d)}$ is a cyclic shift of the canonical dyadic ruler $R_{k-1} = (c^*, 1, 2, 1, 3, \dots)$ with unique maximal letter $c^*$. Shifting $R_m$ left by $1$ expresses it via the strictly order-preserving morphism $\tau(x) = \mathtt{1}\cdot (x+1)$ applied to $R_{m-1}$: the $2^{m-1}$ rotations starting with `1` preserve the exact lexicographic order of $R_{m-1}$ with preceding characters incremented by $+1$, while all $2^{m-1}$ rotations starting with $\ge 2$ are preceded by `1`. Induction from $R_1 = (2, 1)$ gives $\mathrm{BWT}_{\mathrm{circ}}(R_m) = (\mathrm{BWT}_{\mathrm{circ}}(R_{m-1}) + 1)\cdot \mathtt{1}^{2^{m-1}}$, hence*
$$\mathrm{BWT}_{\mathrm{circ}}\bigl(W_k^{(q,d)}\bigr) = c^*\,(k-1)^1\,(k-2)^2\,(k-3)^4 \cdots 2^{2^{k-3}}\,1^{2^{k-2}}, \qquad r_{\mathrm{circ}}\bigl(W_k^{(q,d)}\bigr) = \delta\bigl(W_k^{(q,d)}\bigr) = \delta_{\mathrm{circ}}\bigl(W_k^{(q,d)}\bigr) = k.$$
*Moreover, the canonical ruler $R_{k-1}$ satisfies $r_{\mathrm{lin}}(R_{k-1}) = 2k - 1$, $z(R_{k-1}) = z_{\mathrm{no}}(R_{k-1}) = 2k - 2$ (each new dyadic peak $j \in \{2,\dots,k-1\}$ emits one literal followed by one non-overlapping copy of $R_{j-2}$), and Duval Lyndon factorization into $k$ factors of lengths $1, 2^{k-2}, 2^{k-3}, \dots, 2, 1$ ($m_{\mathrm{Lyndon}} = k, \max \ell = 2^{k-2}$).*

**Theorem 1.2 (Period-Doubling Primitivity Dichotomy `[P]`):** *In $P_k^{(q,d)} = W_k^{(q,d)} \bmod 2$, every index $j \neq 0$ satisfies $R_{k-1}[j + 2^{k-2}] = R_{k-1}[j]$, while $R_{k-1}[0] = c^*$ and $R_{k-1}[2^{k-2}] = k - 1$. Therefore $P_k^{(q,d)}$ is primitive (conjugate to the period-doubling word $D_{k-1}$) iff $c^* \equiv k \pmod 2$, with $r_{\mathrm{circ}}(P_k^{(q,d)}) = 2k - 4$, and a half-period square $D_{k-2}^2$ iff $c^* \equiv k - 1 \pmod 2$, with $r_{\mathrm{circ}}(P_k^{(q,d)}) = 2k - 6$; in both regimes $\delta(P_k^{(q,d)}) = \delta_{\mathrm{circ}}(P_k^{(q,d)}) = 2$.*

**Theorem 1.3 (2-Step $3x+d$ Invariance & Spatial Complexity Phase Transition `[C]`):** *For all four `3x+d` maps (`3x+1, 3x-1, 3x+5, 3x-5`) and every $k \in [8, 14]$, the 2-step parity word obeys the exact linear law $r_{\mathrm{circ}}(B_{k,2}^{(3,d)}) = 4k - 10$ (vs $4k-6$ even / $4k-8$ odd for `5x+1`) with $\delta_{\mathrm{circ}}(B_{k,2}^{(q,d)}) = 4$ across all five maps. By contrast, full stopping-time words $\Sigma_k^{\mathrm{alg}}$ and $\Sigma_k^{\mathrm{real}}$ cross from logarithmic $O(\log n)$ Toeplitz compressibility into polynomial complexity $\Theta(n^\alpha)$ ($\alpha \approx 0.77$ for `3x+d`, $\alpha \approx 0.90$ for `5x+1`), with `3x+1` indistinguishable from cycling `3x-1, 3x+5, 3x-5`.*

### Multi-Scale Closed-Form Progression ($k = 4 \dots 14, n = 8 \dots 8{,}192$) `[C]`

| $k$ ($n=2^{k-1}$) | $R_{k-1}$ ($r_c, r_l, \delta, z, m_{\mathrm{Lyn}}$) | $D_{k-1}$ ($r_c, r_l, \delta, z$) | $B_{k,2}^{(3,d)}$ ($r_c, \delta_c$) | $B_{k,2}^{(5,1)}$ ($r_c, \delta_c$) | $\Sigma_k^{\mathrm{alg}}$ (`3x+1`: $r_c, \delta, z$) | $\Sigma_k^{\mathrm{alg}}$ (`5x+1`: $r_c, \delta, z$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `4` (`8`) | `4, 7, 4.00, 6, 4` | `4, 8, 2.00, 5` | — | — | — | — |
| `6` (`32`) | `6, 11, 6.00, 10, 6` | `8, 12, 2.00, 8` | — | — | — | — |
| `8` (`128`) | `8, 15, 8.00, 14, 8` | `12, 16, 2.00, 11` | `22, 4.00` | `26, 4.00` | `53, 20.00, 50` | `66, 20.67, 48` |
| `10` (`512`) | `10, 19, 10.00, 18, 10` | `16, 20, 2.00, 14` | `30, 4.00` | `34, 4.00` | `154, 51.83, 129` | `274, 76.33, 177` |
| `12` (`2048`) | `12, 23, 12.00, 22, 12` | `20, 24, 2.00, 17` | `38, 4.00` | `42, 4.00` | `442, 136.12, 350` | `956, 223.60, 548` |
| `14` (`8192`) | `14, 27, 14.00, 26, 14` | `24, 28, 2.00, 20` | `46, 4.00` | `50, 4.00` | `1381, 395.56, 999` | `3361, 691.00, 1700` |

### Five-Map Control Comparison at $k = 14$ ($n = 8{,}192$) `[C]`

| Spatial Word ($k=14, n=8{,}192$) | Map | Prim | $r_{\mathrm{circ}}$ | $r_{\mathrm{lin}}$ | $\delta$ | $\delta_{\mathrm{circ}}$ | $z$ | $z_{\mathrm{no}}$ | $z_{78}$ | $m_{\mathrm{Lyn}}$ |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Valuation $W_{14}^{(q,d)}$ | `3x+1` / `3x-1` / `3x+5` / `5x+1` / `3x-5` | 1 | `14` (all 5) | `21..23` | `14.00` | `14.00` | `31..32` | `31..32` | `449..462` | `12..14` |
| Parity $P_{14}^{(q,d)}$ ($c^*$ even) | `3x+1` / `5x+1` / `3x-5` | 1 | `24` | `25..26` | `2.00` | `2.00` | `14..17` | `23..26` | `471..475` | `1` / `11` / `2` |
| Parity $P_{14}^{(q,d)}$ ($c^*$ odd) | `3x-1` / `3x+5` | 0 | `22` | `25..26` | `2.00` | `2.00` | `14..15` | `25` | `474..476` | `25` / `24` |
| 2-Step $B_{14,2}^{(q,d)}$ | `3x+1` / `3x-1` / `3x+5` / `3x-5` | 1 | `46` (all 4) | `48..55` | `4.00` | `4.00` | `28..31` | `29..31` | `635..641` | `1..24` |
| Stopping $\Sigma_{14}^{\mathrm{alg}}$ | `3x+1` / `3x-1` / `3x+5` / `3x-5` | 1 | `1381..1458` | `1383..1460` | `386.8..395.6` | `387.7..396.5` | `969..999` | `971..999` | `1163..1180` | `6..13` |
| Real Drop $\Sigma_{14}^{\mathrm{real}}$ | `3x+1` / `3x-1` / `3x+5` / `3x-5` | 1 | `1384..1462` | `1385..1463` | `390.1..395.6` | `391.0..396.5` | `973..1000` | `975..1000` | `1163..1180` | `2..15` |

Note that `3x+1` exhibits $m_{\mathrm{Lyndon}}(P_k^{(3,1)}) = 1$ at even $k$ and $m_{\mathrm{Lyndon}}(B_{k,2}^{(3,1)}) = 1$ solely because $-1/3 \in \mathbb{Z}_2$ places index $i = 0$ ($x = 1$) at the lexicographically minimal cyclic rotation (a pure phase-anchoring artifact absent from circular invariants $r_{\mathrm{circ}}$ and $\delta_{\mathrm{circ}}$). `[R]`

---

## Pillar 2: Temporal Orbit Repetitivity on Haar Ensembles vs Small Odd Seeds

Using exact $1024$-bit signed-magnitude arithmetic (`0` overflows across all five maps including `5x+1` at $N=512$), we evaluate three temporal streams on shared seed ensembles: `(a)` compressed binary $b_t = \mathbf{1}[v_t = 1]$ (control: `IID-Bern(1/2)`, Shannon entropy rate $h = 1$); `(b)` unaccelerated binary (`1` odd, `0` even, `11` strictly forbidden; control: `Golden-Mean Markov(1/2)` with $\pi(1)=1/3, \pi(0)=2/3$, $h = 2/3$); and `(c)` valuation alphabet $(v_t)_{t=0}^{N-1}$ (control: `IID-Geom(1/2)`, $h = 2$).

**Theorem 2.1 (Exact $2$-Adic Haar Repetitivity Law `[P]`):** *For every odd $(q, d)$, the $N$-step valuation map $x \mapsto (v_0, \dots, v_{N-1})$ maps Haar measure on $\mathbb{Z}_2^\times$ identically to $\mathrm{IID}\text{-}\mathrm{Geom}(1/2)$ because each realization with $\sum_{t=0}^{N-1} v_t = S$ corresponds to a unique residue class mod $2^{S+1}$. On $B$-bit Haar seeds, total variation distance from exact $\mathrm{IID}\text{-}\mathrm{Geom}(1/2)$ is bounded by $\mathbb{P}(\sum_{t=0}^{N-1} v_t \ge B)$, forcing identical distributions of $(\delta, z, z_{\mathrm{no}}, z_{78}, r_{\mathrm{lin}}, r/z, \max\mathrm{LCP}, m_{\mathrm{Lyndon}})$ across all five maps whenever $B \gg 2N$, with Ornstein–Weiss entropy estimator $h_{\mathrm{LZ}} = z \frac{\log_2 N}{N} \to h \in \{1, 2/3, 2\}$ and Chen–Fox–Lyndon count $\mathbb{E}[m_{\mathrm{Lyndon}}] = H_N + O(1)$.*

### Headline Five-Map Audit ($4{,}096$ Seeds at $N=256$) & Burn-Out / Small-Seed Unmasking `[C]`

| Ensemble & Stream | Map | $\delta$ | $z$ | $z_{\mathrm{no}}$ | $z_{78}$ | $r_{\mathrm{lin}}$ | $r/z$ | $\max\mathrm{LCP}$ | $m_{\mathrm{Lyn}}$ | $h_{\mathrm{LZ}}$ | $z_W(z)$ | $z_W(r)$ | $\mathrm{cap}_{<1\mathrm{k}}$ |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Haar-256** ($4{,}096, N=256$) (a) | `3x+1` | `22.10` | `41.87` | `44.20` | `59.03` | `129.18` | `3.087` | `14.22` | `6.81` | `1.308` | `+0.76` | `-0.63` | `0` |
| **Haar-256** ($4{,}096, N=256$) (a) | `3x-1` / `5x+1` / `Ctrl` | `22.10` | `41.84..88` | `44.19..25` | `58.99..00` | `129.14..33` | `3.086..92` | `14.14..21` | `6.79..86` | `1.308` | `<=1.15` | `<=0.83` | `0` |
| **Haar-256** ($4{,}096, N=256$) (b) | `3x+1` vs `GM-Ctrl` | `14.60`/`14.57` | `29.38`/`29.32` | `31.70`/`31.66` | `51.08`/`51.04` | `87.37`/`87.32` | `2.977`/`2.982` | `21.01`/`21.04` | `7.75`/`7.77` | `0.918` | `+1.73` | `+0.28` | `0` |
| **Haar-256** ($4{,}096, N=256$) (c) | `3x+1` vs `Geom-Ctrl` | `37.83`/`37.80` | `88.16`/`88.00` | `89.76`/`89.64` | `81.34`/`81.32` | `171.77`/`171.81` | `1.951`/`1.955` | `9.00`/`8.99` | `6.55`/`6.54` | `2.755` | `+1.57` | `-0.22` | `0` |
| **Haar-256 Burn-out** ($512, N=512$) (a) | `3x+1` vs `Ctrl` | `40.42`/`40.48` | `70.70`/`70.71` | `73.31`/`73.20` | `101.19`/`101.21` | `255.94`/`256.95` | `3.621`/`3.635` | `17.20`/`16.31` | `9.08`/`7.45` | `1.243` | `-0.11` | `-1.38` | **`67`** |
| **Haar-512 Pure** ($512, N=512$) (a) | `3x+1` vs `Ctrl` | `40.56`/`40.54` | `70.85`/`70.82` | `73.36`/`73.31` | `101.26`/`101.30` | `257.71`/`257.03` | `3.639`/`3.630` | `16.31`/`16.10` | `7.36`/`7.53` | `1.245` | `+0.22` | `+0.96` | **`0`** |
| **Haar-512 Pure** ($512, N=512$) (c) | `3x+1` vs `Ctrl` | `68.76`/`68.79` | `152.46`/`152.19` | `154.05`/`153.96` | `144.24`/`144.35` | `342.28`/`342.62` | `2.246`/`2.253` | `10.34`/`10.28` | `7.33`/`7.18` | `2.680` | `+0.78` | `-0.46` | **`0`** |
| **Small Odd $1..8191$** ($4{,}096, N=256$) (a) | `3x+1` | `4.02` | `10.49` | `17.50` | `30.10` | `16.30` | `1.420` | `227.67` | **`232.25`** | `0.328` | `-460.5` | `-561.3` | `4096` |
| **Small Odd $1..8191$** ($4{,}096, N=256$) (a) | `3x-1` / `3x+5` / `3x-5` | `3.23..38` | `8.90..9.28` | `15.76..16.18` | `30.31..36.86` | `13.12..14.16` | `1.352..541` | `234.5..235.5` | **`4.07..191.2`** | `0.28..29` | `-604..-672` | `-676..-716` | `4096` |
| **Small Odd $1..8191$** ($4{,}096, N=256$) (a) | `5x+1` | `20.95` | `40.06` | `42.51` | `57.74` | `121.96` | `2.975` | `27.07` | `7.05` | `1.252` | `-14.03` | `-16.31` | `2004` |

### Pure-Haar Ornstein–Weiss & Chen–Fox–Lyndon Scaling Ladder (`3x+1` vs Controls, `0` Captures) `[C]`

| Horizon $N$ ($H_N$) | Stream (a) `h_LZ` ($h=1$) | Stream (a) $m_{\mathrm{Lyn}}$ | Stream (b) `h_LZ` ($h=2/3$) | Stream (b) $m_{\mathrm{Lyn}}$ | Stream (c) `h_LZ` ($h=2$) | Stream (c) $m_{\mathrm{Lyn}}$ | $\max |z_W|$ (all 18 tests) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `64` (`4.744`) | `1.517` vs `1.514` | `5.59` vs `5.36` | `1.120` vs `1.128` | `6.47` vs `6.33` | `2.858` vs `2.892` | `5.20` vs `5.21` | `1.88` |
| `128` (`5.433`) | `1.396` vs `1.401` | `6.19` vs `6.26` | `1.001` vs `1.002` | `7.01` vs `7.09` | `2.822` vs `2.819` | `5.87` vs `5.59` | `1.87` |
| `256` (`6.124`) | `1.308` vs `1.308` | `6.81` vs `6.86` | `0.918` vs `0.916` | `7.75` vs `7.77` | `2.755` vs `2.750` | `6.55` vs `6.54` | `2.03` |
| `512` (`6.817`, $512$-bit) | `1.245` vs `1.245` | `7.36` vs `7.53` | `0.861` vs `0.860` | `8.37` vs `8.58` | `2.680` vs `2.675` | `7.33` vs `7.18` | `1.82` |

**Diagnostic Unmasking `[R][C]`:** (1) On `Haar-256` at $N=512$, mean drift $512(\log_2 3 - 2) = -212.5$ bits leaves only $\sim 43 \pm 32$ bits, so $67..83/512$ (`13..16%`) of `3x+d` orbits enter small cycles (pushing `3x+1` $\max\mathrm{LCP}$ to $z_W = +3.41$ and $m_{\mathrm{Lyn}}$ to $z_W = +4.19$, mirrored across `3x-1, 3x+5, 3x-5`), while `Haar-512` at $N=512$ eliminates all captures (`0/512`) and restores complete nullity ($\max |z_W| \le 1.82$). (2) On small odd seeds $1 \dots 8{,}191$, `3x+1`'s Duval explosion ($m_{\mathrm{Lyn}} = 232.25$ on $b_t$, vs `4.07` for `3x-1`) is a pure alphabet-ordering effect: `3x+1` traps into fixed point $x=1$ ($v=2 \implies b=0$), whose trailing `0^L` splits into $L$ singletons `0|0|...|0` under $0 < 1$, whereas `3x-1` traps into $x=1$ ($v=1 \implies b=1$), whose trailing `01^L` fuses into a single Lyndon word (reversing identically on $v_t$: `3x+1` $m_{\mathrm{Lyn}} = 7.71$ from `12^L` vs `3x-1` $97.02$ from `1^L`).

---

## Pillar 3: Exact MRS BWT Extremality, Collatz Morphism Invariance & String Attractors

**Theorem 3.1 (Even-Run Parity & Exact Endpoint Law `[P]`):** *For every non-unary primitive binary word $w \in \{0,1\}^S$ with $K$ ones and $M = S - K$ zeros, the lexicographically smallest rotation starts with a maximal run of $0$s (hence is preceded by $1$) and the largest starts with a maximal run of $1$s (preceded by $0$). Therefore $\mathrm{BWT}_{\mathrm{circ}}(w)[0] = \mathtt{1}$, $\mathrm{BWT}_{\mathrm{circ}}(w)[S-1] = \mathtt{0}$, linear and circular run counts coincide, and $r_{\mathrm{circ}}(w) \in 2\mathbb{Z} \cap [2, 2\min(K, M)]$.*

**Theorem 3.2 (Exact 1-Circuit Steiner BWT Formula vs MRS Sturmian Extremality `[P]`):** *By Mantaci–Restivo–Sciortino (2003), $r_{\mathrm{circ}}(w) = 2 \iff w$ is conjugate to a Christoffel/Sturmian word, in which case $\mathrm{BWT}_{\mathrm{circ}}(w) = \mathtt{1}^K \mathtt{0}^M$ and $\delta_{\mathrm{circ}}(w) = 2$. By contrast, sorting all $M+K$ rotations of the $1$-circuit Steiner word $0^M 1^K$ places $0^a 1^K 0^{M-a}$ in decreasing $a = M, \dots, 1$ (preceded by $\mathtt{1}\mathtt{0}^{M-1}$) followed by $1^b 0^M 1^{K-b}$ in increasing $b = 1, \dots, K$ (preceded by $\mathtt{1}^{K-1}\mathtt{0}$), yielding the exact closed form*
$$\mathrm{BWT}_{\mathrm{circ}}\bigl(1^K 0^M\bigr) = \mathtt{1}\,\mathtt{0}^{M-1}\,\mathtt{1}^{K-1}\,\mathtt{0}, \qquad r_{\mathrm{circ}}\bigl(1^K 0^M\bigr) = \begin{cases} 2 & \text{if } \min(K, M) = 1, \\ 4 & \text{if } K \ge 2 \text{ and } M \ge 2. \end{cases}$$

**Theorem 3.3 (Exact Collatz Unaccelerated–Compressed BWT Morphism Invariance `[P]`):** *Let $\phi(0)=\mathtt{0}, \phi(1)=\mathtt{10}$ map any primitive compressed word $u \in \{0,1\}^S$ ($1 \le K < S$) to its `11`-forbidden unaccelerated Collatz image $\tilde{u} = \phi(u) \in \{0,1\}^{K+S}$. Each index $i$ of $u$ ends $\phi(u[i])$ with a `0` at position $p_i$ in $\tilde{u}$, giving rotation $\tilde{u}^{(p_i)} = \mathtt{0}\cdot\phi(u^{(i+1)})$ whose preceding letter is $\tilde{u}[p_i - 1] = u[i]$ identically in both cases ($u[i]=1$ preceded by `1` in `10`; $u[i]=0$ preceded by the terminal `0` of $\phi(u[i-1])$). Because $\phi$ is strictly lexicographically order-preserving on infinite binary sequences, the $S$ rotations of $\tilde{u}$ starting with `0` reproduce $\mathrm{BWT}_{\mathrm{circ}}(u)$ verbatim, while the $K$ rotations starting with `1` are all preceded by `0` (`11` forbidden). Since $\mathrm{BWT}_{\mathrm{circ}}(u)$ ends in `0` by Theorem 3.1,*
$$\mathrm{BWT}_{\mathrm{circ}}(\phi(u)) = \mathrm{BWT}_{\mathrm{circ}}(u)\cdot \mathtt{0}^K \quad \Longrightarrow \quad r_{\mathrm{circ}}(\phi(u)) = r_{\mathrm{circ}}(u).$$
*Likewise, for every primitive cycle with $K \ge 2$, composing standard Sturmian morphisms $\psi_a(0)=10^a, \psi_a(1)=10^{a+1}$ proves $r_{\mathrm{circ}}(w_{\mathrm{bin}}) = 2 \iff \max(v) - \min(v) = 1 \land r_{\mathrm{circ}}(w_{\mathrm{val}}) = 2$.*

**Theorem 3.4 (Exact Minimum String Attractor of the Collatz Dyadic Ruler `[P]`):** *For every $k \ge 2$ and every odd $(q, d)$, the spatial valuation word $W_k^{(q,d)}$ satisfies $\gamma(W_k^{(q,d)}) = k = \delta(W_k^{(q,d)})$. Proof: $\gamma \ge |\Sigma| = k$; conversely, picking $i^*$ (covering every substring containing the unique peak $c^*$) together with one maximally interior occurrence of each letter $j \in \{1, \dots, k-1\}$ hits every linear substring whose maximum symbol is $j$, because all blocks around $j$ of radius $2^{j-1}-1$ are identical dyadic palindromes.*

Exhaustive verification over **all $111{,}011$ non-unary primitive binary conjugacy classes** ($S = 2 \dots 20$, `401.3 ms`) certifies Theorems 3.1–3.3 with `0` exceptions (`127/127 = \sum_{S=2}^{20}\varphi(S)` MRS Sturmian hits; `190/190` Steiner formulas; `111,011/111,011` $\phi$-BWT identities; `3,463` words attain $\delta_{\mathrm{circ}} = 2$, showing $\delta_{\mathrm{circ}} = 2$ is strictly weaker than Sturmianity $r_{\mathrm{circ}} = 2$; full even run-count histogram across $S \le 20$: $r=2\colon 127$, $4\colon 2{,}185$, $6\colon 12{,}387$, $8\colon 30{,}148$, $10\colon 35{,}863$, $12\colon 22{,}797$, $14\colon 6{,}682$, $16\colon 779$, $18\colon 43$, $20\colon 0$). Exact branch-and-bound hitting-set optimization with independent exhaustive substring verification certifies the full Kempa–Prezza chain $\delta(w) \le \gamma(w) \le z(w) \le z_{\mathrm{no}}(w)$ with `0` violations across $56$ words ($30$ spatial/extremal + $26$ canonical real cycles up to $S \le 28$): `[C]`

### Exhaustive Binary Conjugacy Census ($S = 2 \dots 20$) & Exact String Attractors $\gamma(w)$ `[C]`

| Length $S$ | Prim. Necklaces | MRS Sturmian ($\varphi(S)$) | 1-Circ Steiner | $\delta_{\mathrm{circ}}=2$ | $\max r_{\mathrm{circ}}$ | $\phi$-BWT Exact |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `4` / `6` / `8` | `3` / `9` / `30` | `2` / `2` / `4` | `3` / `5` / `7` | `3` / `9` / `24` | `4` / `4` / `6` | `3` / `9` / `30` |
| `10` / `12` / `15` | `99` / `335` / `2,182` | `4` / `4` / `8` | `9` / `11` / `14` | `48` / `102` / `250` | `10` / `12` / `14` | `99` / `335` / `2,182` |
| `18` / `20` (**Total $2..20$**) | `14,532` / `52,377` (**`111,011`**) | `6` / `8` (**`127`**) | `17` / `19` (**`190`**) | `491` / `778` (**`3,463`**) | `18` / `18` (`18`) | `14,532` / `52,377` (**`111,011`**) |

| Word Family / Cycle (Lyndon-Anchored) | $n$ | $\delta$ | $\delta_{\mathrm{circ}}$ | $\gamma$ (Exact) | $z$ | $z_{\mathrm{no}}$ | $r_{\mathrm{circ}}$ | $r_{\mathrm{lin}}$ | Key Structural Phenomenon |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| $R_3 / W_4(3x\pm 1)$ ; $R_4 / W_5$ ; $R_5 / W_6$ | `8` / `16` / `32` | `4` / `5` / `6` | `4` / `5` / `6` | **`4` / `5` / `6`** | `6..7` / `8..10` / `10..12` | `6..7` / `8..10` / `10..12` | `4` / `5` / `6` | `6..11` | Exact triple collapse $\delta = \gamma = r_{\mathrm{circ}} = k$ |
| $D_3 / P_4$ ; $D_4 / P_5$ ; $D_5 / P_6$ (`3x±1`) | `8` / `16` / `32` | `2.00` | `2.00` | **`2` / `2` / `2`** | `4..5` / `5..7` / `6..8` | `5..6` / `7..8` / `8..10` | `2..4` / `4..6` / `6..8` | `4..12` | Constant $\delta = \gamma = 2$ while $r_{\mathrm{circ}} \to \infty$ |
| Sturmian vs 1-Circ Steiner $(8, 13)$ | `13` | `2.00` / `2.00` | `2.00` / `2.00` | **`2` / `2`** | **`6` vs `4`** | **`6` vs `8`** | **`2` vs `4`** | `4` / `5` | Exact $r_{\mathrm{circ}}, z_{\mathrm{no}}$ vs $z$ rank reversal |
| Sturmian vs 1-Circ Steiner $(17, 27)$ | `27` | `2.00` / `2.00` | `2.00` / `2.00` | **`2` / `2`** | **`6` vs `4`** | **`8` vs `11`** | **`2` vs `4`** | `4` / `5` | Steiner $z = 4$ constant; $z_{\mathrm{no}} = \Theta(\log S)$ |
| `3x+13` $x_{\min}=319 / 211 / 259$ ($K=5,S=8$) | `8` | `2.00` | `2.00` / `2.00` / `2.33` | **`2` / `2` / `3`** | `4` / `4` / `5` | `5` / `7` / `6` | `2` / `4` / `6` | `4` / `5` / `7` | Same $(K,S)$ spans Sturmian, Steiner & $\gamma > \delta$ |
| `3x-1` $x_{\min}=17$ ($K=7,S=11$) | `11` | `2.00` | `2.33` | **`2`** | `5` | `7` | `8` | `9` | $\gamma = 2$ achieved despite $r_{\mathrm{circ}} = 8$ |
| `5x+1` $x_{\min}=1 / 13 / 17$ ($S=5, 7, 7$) | `5` / `7` / `7` | `2.00` | `2.00` | **`2` / `2` / `2`** | `4` / `4` / `5` | `5` / `6` / `5` | `4` / `4` / `4` | `5` / `5` / `6` | All 3 `5x+1` cycles have $r_{\mathrm{circ}} = 4, \gamma = 2$ |
| `3x+5` $x_{\min}=187 / 347$ ($K=17,S=27$) | `27` | `3.60` / `3.40` | `4.33` / `4.20` | **`5` / `5`** | `9` / `10` | `12` / `12` | `20` / `14` | `21` / `15` | Gap $\gamma - \lceil\delta\rceil = 1$, large $r_{\mathrm{circ}}$ spread |

---

## Pillar 4: Complete Real-Cycle BWT, LZ77, Substring-Complexity $\delta$, & Lyndon Atlas

We discover and certify by exact $512$-bit Böhm–Sontag arithmetic (`0` errors) all **$339$ canonical primitive positive real cycles**: $336$ for $3x+d$ (odd $|d| \le 255$, $\gcd(C, 6|d|) = 1$, $\max K = 89, \max S = 162, \max x_{\min} = 16{,}099$) plus all $3$ positive `5x+1` cycles (`245` with $d > 0$, `94` with $d < 0$; `8` fixed points with $K=1$ and `331` cycles with $K \ge 2$). Each $K \ge 2$ cycle is matched $1{:}5$ against $1{,}655$ uniform primitive $(K, S)$ rational bridges, certifying Theorem 3.3 (`1,993/1,993`) and the valuation–binary Sturmian equivalence (`1,986/1,986`) with `0` errors. All linear metrics are anchored at the unique canonical Lyndon rotation ($m_{\mathrm{Lyndon}} = 1$ verified) and additionally averaged over all $S$ cyclic rotations ($z_{\mathrm{avg}}, \overline{m}_{\mathrm{Lyndon}}$) for 100% phase invariance. `[C]`

### Complete Catalog of Exact MRS Christoffel / Sturmian Real Cycles ($r_{\mathrm{circ}}(w_{\mathrm{bin}}) = 2$)

Exactly **$13/331$ ($3.93\%$)** non-trivial ($K \ge 2$) real cycles attain the MRS global minimum $r_{\mathrm{circ}}(w_{\mathrm{bin}}) = r_{\mathrm{circ}}(w_{\mathrm{val}}) = 2$ and $\delta_{\mathrm{circ}} = 2.00$ (plus $7$ trivial $K=1, S \ge 2$ fixed points $d = 2^S - 3 \in \{1, 5, 13, 29, 61, 125, 253\}, x_{\min}=1$ with $r_{\mathrm{circ}}(w_{\mathrm{bin}})=2$ and degenerate `3x-1` $x_{\min}=1$ with $K=S=1$; `0/3` `5x+1` cycles are Sturmian, all three having $r_{\mathrm{circ}} = 4$): `[C]`

| Stratum | Map | $x_{\min}$ | $(K, S)$ | Valuation Vector $v$ | $\overline{z}_{\mathrm{avg}}$ | Stratum | Map | $x_{\min}$ | $(K, S)$ | Valuation Vector $v$ | $\overline{z}_{\mathrm{avg}}$ |
| :---: | :--- | :---: | :---: | :--- | :---: | :---: | :--- | :---: | :---: | :--- | :---: |
| B2 | `3x-1` | `5` | `(2, 3)` | `(1, 2)` | `3.00` | B1 | `3x+5` | `23` | `(3, 5)` | `(1, 2, 2)` | `3.80` |
| B2 | `3x-11` | `19` | `(3, 4)` | `(1, 1, 2)` | `3.50` | B1 | `3x+47` | `101` | `(4, 7)` | `(1, 2, 2, 2)` | `4.14` |
| B2 | `3x-49` | `65` | `(4, 5)` | `(1, 1, 1, 2)` | `3.60` | B1 | `3x+13` | `319` | `(5, 8)` | `(1, 2, 1, 2, 2)` | `4.50` |
| B2 | `3x-179` | `211` | `(5, 6)` | `(1, 1, 1, 1, 2)` | `3.83` | A | `3x+23` | `7` | `(2, 5)` | `(2, 3)` | `3.80` |
| B2 | `3x-115` | `251` | `(5, 7)` | `(1, 1, 2, 1, 2)` | `4.43` | A | `3x+119` | `11` | `(2, 7)` | `(3, 4)` | `4.43` |
| B2 | `3x-139` | `3767` | `(7, 11)` | `(1, 2, 1, 2, 1, 2, 2)` | `4.73` | A | `3x+101` | `37` | `(3, 7)` | `(2, 2, 3)` | `4.14` |
| — | — | — | — | *(24/331 = 7.25% are 1-circ Steiner)* | — | A | `3x+229` | `53` | `(3, 8)` | `(2, 3, 3)` | `4.50` |

### Stratified Real-Cycle vs Matched-Bridge Repetitivity Audit ($K \ge 2$)

| Metric | All ($331$ vs $1655$) Real / Brid ($z_P$) | Stratum A ($x_{\min}<|d|$, $165$ vs $825$) Real / Brid ($z_W$ / $z_P$) | Stratum B ($x_{\min}\ge |d|$, $166$ vs $830$) Real / Brid ($z_W$ / $z_P$) | Stratum B1 ($d>0$, $73$) ($z_W$ / $z_P$) | Stratum B2 ($d<0$, $93$) ($z_W$ / $z_P$) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| $r_{\mathrm{circ}}(\mathrm{bin})$ | `14.15` / `13.80` (`+2.31`) | `18.24` / `17.68` (`+0.41` / `+2.29`) | `10.08` / `9.95` (`+0.19` / `+0.76`) | `+0.07` / `+0.31` | `+0.21` / `+0.74` |
| MRS Sturmian % | `3.93%` / `4.77%` (`-0.90`) | `2.42%` / `2.79%` (`-0.27` / `-0.34`) | `5.42%` / `6.75%` (`-0.67` / `-0.87`) | `-0.62` / `-0.58` | `-0.38` / `-0.67` |
| $r_{\mathrm{circ}}(\mathrm{val})$ | `9.58` / `9.40` (`+2.05`) | `11.98` / `11.61` (`+0.38` / `+2.75`) | `7.20` / `7.20` (`+0.02` / `+0.08`) | `-0.14` / `-0.62` | `+0.19` / `+0.70` |
| $\delta_{\mathrm{circ}}(\mathrm{bin})$ | `3.889` / `3.833` (`+2.65`) | `4.670` / `4.550` (`+0.48` / **`+3.63`**) | `3.112` / `3.120` (`-0.07` / `-0.33`) | `-0.06` / `-0.29` | `-0.04` / `-0.18` |
| $\delta_{\mathrm{circ}}(\mathrm{una})$ | `3.604` / `3.550` (**`+3.20`**) | `4.368` / `4.255` (`+0.49` / **`+4.20`**) | `2.844` / `2.849` (`-0.05` / `-0.29`) | `-0.05` / `-0.31` | `-0.02` / `-0.08` |
| $\delta_{\mathrm{circ}}(\mathrm{val})$ | `4.195` / `4.172` (`+0.88`) | `5.022` / `4.953` (`+0.30` / `+1.71`) | `3.373` / `3.395` (`-0.20` / `-0.61`) | `-0.30` / `-0.99` | `+0.03` / `+0.10` |
| $z_{\mathrm{avg}}(\mathrm{bin})$ | `9.162` / `9.074` (`+2.79`) | `10.622` / `10.463` (`+0.32` / **`+3.53`**) | `7.711` / `7.693` (`+0.06` / `+0.41`) | `+0.02` / `+0.12` | `+0.07` / `+0.47` |
| $z_{\mathrm{no}}(\mathrm{Lyn})$ | `10.471` / `10.440` (`+0.62`) | `11.982` / `11.908` (`+0.14` / `+0.97`) | `8.970` / `8.981` (`-0.04` / `-0.16`) | `+0.07` / `+0.35` | `-0.12` / `-0.48` |
| $r_{\mathrm{circ}} / z_{\mathrm{avg}}$ | `1.311` / `1.288` (`+1.91`) | `1.456` / `1.426` (`+0.66` / `+1.85`) | `1.166` / `1.150` (`+0.47` / `+0.90`) | `+0.27` / `+0.50` | `+0.40` / `+0.76` |
| $\overline{m}_{\mathrm{Lyndon}}$ | `4.237` / `4.218` (`+0.74`) | `4.450` / `4.388` (`+0.68` / `+1.66`) | `4.025` / `4.049` (`-0.32` / `-0.66`) | `-0.46` / `-1.02` | `-0.03` / `-0.05` |
| **Stratum $\max |z|$** | `max|z_W|=0.78, |z_P|=3.20` | `max|z_W|=0.68, |z_P|=4.20` | **`max|z_W|=0.67, |z_P|=0.90`** | **`0.62` / `1.02`** | **`0.40` / `0.76`** |

**Refutation of Unstratified Complexity Excess `[R][C]`:** Unstratified paired excess in $\delta_{\mathrm{circ}}(\mathrm{una})$ ($z_P = +3.20$) and $z_{\mathrm{avg}}$ ($z_P = +2.79$) is driven exclusively by Stratum A ($x_{\min} < |d|$, all $d > 0$: $\delta_{\mathrm{circ}}(\mathrm{una})$ $z_P = +4.20$, $\delta_{\mathrm{circ}}(\mathrm{bin})$ $z_P = +3.63$, $z_{\mathrm{avg}}$ $z_P = +3.53$), where the Böhm–Sontag positivity/valley geometry forces a deep $v_{\max}$ drop (long `0`-run) paired with tightly packed climbs, elevating short-length factor diversity $p(k)/k$. In the asymptotic regime $x_{\min} \ge |d|$ (Stratum B, where $3x+d \approx 3x$ without valley distortion), **every single one of the 10 repetitivity invariants collapses to complete statistical nullity** ($\max |z_W| = 0.67, \max |z_P| = 0.90$, holding uniformly across both $d > 0$ B1 and $d < 0$ B2).

---

## Exact Algorithmic & Lossless Certification Methodology

Every measurement in this study is produced by exact integer stringology algorithms compiled with strict warnings-as-errors (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`) and executed under `ulimit -v 240000` (240 MB virtual RAM) and `timeout 12s`, with mandatory per-word lossless round-trip assertions (`0` errors globally): `[C]`

1. **Linear & Circular Suffix Array + Exact LCP:** Prefix-doubling counting sort computes `sa` and `sa_circ` in $O(n\log n)$ time. For linear words and primitive circular words, Kasai's $O(n)$ algorithm computes exact `lcp` / `lcp_circ`. For non-primitive circular words $w = U^d$ (detected exactly by `classes = p < n`, where $p$ is the minimal period), `lcp_circ` reduces to the primitive root $U$ with duplicate-rotation `lcp = n`, guaranteeing exact $\delta_{\mathrm{circ}}(U^d) = \delta_{\mathrm{circ}}(U)$ without Kasai tie-breaking bias.
2. **Exact BWT & Lossless Inverse LF-Mapping (`IBWT(BWT(w)) == w`):** Both linear BWT (sentinel `$` strictly below alphabet) and circular BWT (primitive primary index) reconstruct $w$ backward via exact LF-mapping and assert byte-for-byte identity on every single word audited.
3. **Exact Substring Complexity $\delta$ & $\delta_{\mathrm{circ}}$:** Computed in $O(n)$ time from a single difference array over suffix/rotation contributions $[{\rm lcp}[j]+1, L_j]$, yielding exact $p_w(k)$ for all $1 \le k \le n$ and $\delta(w) = \max_{k} p_w(k)/k$.
4. **Exact Greedy LZ77 ($z, z_{\mathrm{no}}$) & LZ78 ($z_{78}$) with Lossless Decoders:** Overlapping LZ77 ($z$, Kempa–Prezza canonical without trailing literal) uses an exact $O(n)$ monotonic-stack PSV/NSV longest-previous-factor pass on `sa`+`lcp`; non-overlapping LZ77 ($z_{\mathrm{no}}$) scans outward in `sa` enforcing `src + len <= i`; LZ78 builds an exact phrase trie. Every factorization runs its decoder and asserts exact reconstruction plus $\delta(w) \le z(w) \le z_{\mathrm{no}}(w)$.
5. **Exact Duval Lyndon Factorization & Branch-and-Bound String Attractor $\gamma(w)$:** Duval's $O(n)$ factorization asserts concatenation and non-increasing lexicographic order (plus strict Lyndon minimality on all $n \le 256$). For $n \le 64$, `exact_string_attractor` builds the exact 64-bit occurrence-union bitmask for every distinct substring, performs superset dominance elimination, and solves the exact minimum hitting set via unit-propagated branch-and-bound with disjoint-packing lower bounds, followed by an independent exhaustive verifier over all $O(n^2)$ distinct substrings certifying $\delta(w) \le \gamma(w) \le z(w) \le z_{\mathrm{no}}(w)$.

---

## Verification Ledger & Epistemic Summary

| Pillar Module | Scope & Controls | Self-Checking Certifications | Runtime (`ulimit -v 240000`, `timeout 12s`) |
| :--- | :--- | :--- | :---: |
| **Pillar 1** (Spatial Toeplitz/Ruler/Terras) | $190$ full audits ($k = 4\dots 14$, $n \le 8{,}192$, $5$ maps, $W_k, P_k, B_{k,2}, \Sigma_k^{\mathrm{alg}}, \Sigma_k^{\mathrm{real}}$) | `55/55` sorted-BWT & $P_k$ dichotomy; `0` IBWT/LZ77/LZ78/Duval/KP errors | `119.2 ms` |
| **Pillar 2** (Temporal Haar vs Small) | $4{,}096$ $256$-bit Haar + $4{,}096$ small odd ($N=256$) + $512$ ladder ($N=64, 128, 512$ burn-out & $512$-bit pure) $\times 5$ maps + $3$ controls | Exact $1024$-bit arithmetic (`0` overflows); `0` IBWT/LZ77/LZ78/Duval/KP errors | `6,369.4 ms` |
| **Pillar 3** (MRS & String Attractors) | All $111{,}011$ primitive binary conjugacy classes ($S = 2 \dots 20$) + $56$ exact $\gamma(w)$ branch-and-bound audits ($n \le 32$) | `127/127` MRS; `190/190` Steiner; `111,011/111,011` $\phi$-BWT; `0` $\delta \le \gamma \le z \le z_{\mathrm{no}}$ violations | `401.3 ms` |
| **Pillar 4** (Real-Cycle Atlas) | $339$ canonical cycles ($336$ `3x+d` $|d| \le 255$ + $3$ `5x+1`) vs $1{,}655$ matched primitive bridges; $5$ strata $\times 10$ metrics | `339/339` $512$-bit Böhm–Sontag; `1,993/1,993` $\phi$-BWT; `1,986/1,986` val–bin Sturmian equiv (`0` errs) | `804.0 ms` |
| **Total Replay** | Four C11 binaries (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`), `0` Lean LOC | **`0` assertion failures across all four pillars (`EXIT 0`)** | `7.69 s` exec (`11.48 s` incl. compile) |

### Epistemic Tag Ledger
- **`[P]` Proved:** Theorems 1.1, 1.2, 2.1, 3.1, 3.2, 3.3, 3.4 (exact algebraic/combinatorial proofs certified identically across all tested domains).
- **`[C]` Certified Computationally:** Complete exact stringology metrics, `111,011` binary necklaces, `56` exact minimal string attractors, `190` spatial words, `1024`-bit Haar/small orbit streams, and `339` Böhm–Sontag cycles vs `1,655` matched bridges (`0` verification errors).
- **`[R]` Refuted:** Gate-0 separation across all modern repetitivity invariants ($\delta, \gamma, z, z_{\mathrm{no}}, z_{78}, r_{\mathrm{circ}}, r_{\mathrm{lin}}, r/z, \max\mathrm{LCP}, m_{\mathrm{Lyndon}}$, MRS Sturmian rate) on both `3x+1` vs cycling controls and asymptotic real cycles vs matched $(K, S)$ rational bridges, plus unmasking of phase-anchored Lyndon artifacts, $256$-bit $N=512$ burn-out, and Stratum A small-denominator bias.
- **`[H]` Open Heuristic:** Whether higher-step spatial parity words $B_{k,t}^{(q,d)}$ for fixed $t \ge 3$ maintain exact linear $r_{\mathrm{circ}} = c_t k + O(1)$ with constant $\delta_{\mathrm{circ}} = 2^t$ prior to the stopping-time polynomial crossover in $\Sigma_k$.

---

# Continent 358 — Signed Graph Theory on Collatz Dynamics: Harary–Zaslavsky Balance, Exact Frustration Index, Signed Switching Laplacians, and Cycle-Parity Obstructions

**Status:** **CLOSED / GATE-0 NULL** (`[R]`) — No signed-graph invariant separates $3x+1$ from cycling affine maps or separates primitive positive real cycles from matched $(K, S)$ rational bridges, while seven exact algebraic and spectral laws explain all observed behavior with `0` errors across every certified run.

---

## 1. Executive Summary & Epistemic Ledger

Let $\Sigma = (V, E, \sigma)$ be a signed multigraph with edge signature $\sigma: E \to \{+1, -1\}$. Assigning each edge $e = (u, v)$ the quadratic energy $f_e(s) = \frac{1}{4}(s_u - \sigma(e) s_v)^2 \in \{0, 1\}$ for $s \in \{\pm 1\}^V$ yields the **signed Laplacian** $L_\Sigma = D - A_\Sigma \succeq 0$ (where non-loop edges contribute $+1$ to $D_{uu}, D_{vv}$ and $-\sigma(e)$ to $(L_\Sigma)_{uv}$, positive self-loops contribute $0$ to $L_\Sigma$ and $+2$ to $D_{uu}$, and negative self-loops contribute $+4$ to $(L_\Sigma)_{uu}$ and $+2$ to $D_{uu}$, preserving the universal duality $L_\Sigma + L_{-\Sigma} = 2D$ and $\mathcal{L}_\Sigma + \mathcal{L}_{-\Sigma} = 2I$ for $\mathcal{L}_\Sigma = D^{-1/2} L_\Sigma D^{-1/2}$). The **frustration index** (line index of balance / signed Max-Cut) satisfies the exact spectral lower bounds
$$\ell(\Sigma) = \min_{s \in \{\pm 1\}^V} \bigl|\{e=(u,v) \in E : \sigma(e) s_u s_v = -1\}\bigr| = \min_{s \in \{\pm 1\}^V} \frac{1}{4} s^\top L_\Sigma s \;\ge\; \max\!\left(\frac{n}{4}\lambda_{\min}(L_\Sigma),\; \frac{|E|}{2}\nu_{\min}(\mathcal{L}_\Sigma)\right),$$
and the **Atay–Liu signed Cheeger inequality** $\frac{1}{2}\nu_{\min}(\mathcal{L}_\Sigma) \le h_{\mathrm{signed}}(\Sigma) \le h_{\mathrm{sweep}}(\Sigma) \le \sqrt{2\nu_{\min}(\mathcal{L}_\Sigma)}$. Under Zaslavsky vertex switching $\theta \in \{\pm 1\}^V$ ($\Theta = \mathrm{diag}(\theta)$), $L_{\Sigma^\theta} = \Theta L_\Sigma \Theta$ preserves the full spectrum, $\ell(\Sigma)$, $h_{\mathrm{signed}}(\Sigma)$, and balanced-triangle count. By Harary–Zaslavsky, a connected signed graph is **balanced** (all cycles have product $+1$) iff $\ell(\Sigma) = 0$ iff $\lambda_{\min}(L_\Sigma) = 0$.

| Claim / Discovery | Tag | Scope & Quantitative Evidence |
| :--- | :---: | :--- |
| **Gate-0 Verdict (Signed-Graph Separation):** Frustration index $\ell$, signed Laplacian $\lambda_{\min}(L_\Sigma)$, Atay–Liu $h_{\mathrm{sweep}}$, balanced triangles $f_\triangle$, and cycle-parity balance do not separate $3x+1$ from cycling maps or real cycles from matched $(K,S)$ bridges. | `[R]` | All 5 maps + 3 cycling maps across Schreier ($p \le 101$), mod-$2^k$ ($k \le 8$), 56-bit Haar walks (`4,096` orbits), and `274` real cycles ($K \ge 5$) vs `1,370` bridges (`ALL` $\max|z_P|=0.90$; $x_{\min}\ge|d|$ $\max|z_P|=0.97$). |
| **Thm 1 (Abelian Branch-Sign Trichotomy):** $\Sigma_p^{\mathrm{reg,br}}(q,0)\setminus\{0\}$ is balanced iff $v_2(\mathrm{ord}_p(q)) > v_2(\mathrm{ord}_p(2))$ and antibalanced iff $v_2(\mathrm{ord}_p(q)) = v_2(\mathrm{ord}_p(2)) \ge 1$. | `[P]` / `[C]` | Certified across all `87` pairs ($5 \le p \le 199$, $q \in \{3,5\}$): `0` errors; exact character eigenvalues match $4I-(X_0-X_1)$. |
| **Thm 2 (Branch-Sign $d$-Invariance):** Scaling $x \mapsto dx$ is an exact signed-graph isomorphism $\Sigma_p^{\mathrm{br}}(q,1) \cong \Sigma_p^{\mathrm{br}}(q,d)$ for all $p \nmid d$. | `[P]` / `[C]` | `100` checks across 13 primes ($p \le 101$), $\max|\Delta\lambda| = 1.51 \times 10^{-14}$; exact $\ell(\Sigma_p)$ certified via frontier DP through $p=61$. |
| **Thm 3 (QR Signed Switching & $\pi$-Flux Torus):** For $p \equiv 1 \pmod 4$, $\Sigma_p^{\mathrm{Leg}}(q,d) \cong \left(\frac{d}{p}\right)\Sigma_p^{\mathrm{Leg}}(q,1)$; at $d=0$, $\Sigma_p^{\mathrm{Leg}}(3,0)\setminus\{0\}$ is self-anti-isomorphic and forms a Hofstadter $\pi$-flux torus for $p \equiv 5 \pmod{12}$ ($p \ge 17$) with $\nu_{\min}=1-1/\sqrt{2}$, $\ell=(p-1)/2$. | `[P]` / `[C]` | `26` $(d/p)=+1$ and `8` $(d/p)=-1$ checks ($\max|\Delta\nu|=4.88\times 10^{-15}$); `9` Abelian symmetry checks ($\max|\nu_k+\nu_{p-2-k}-2|=3.77\times 10^{-15}$); exact $\pi$-flux match at $p \in \{17,29,41,53,101\}$. |
| **Thm 4 (Terras Signed-Graph Universality):** $(D_k^{(q,d)},\sigma_{\mathrm{par}})$ and $(G_k^{(q,d)},\sigma_{\mathrm{exp}}/\sigma_{\mathrm{val}})$ are 100% signed-graph isomorphic across all odd $(q,d)$, with $\ell(G_k,\sigma_{\mathrm{exp}})/|E| \le 1/(k-1) \to 0$. | `[P]` / `[C]` | `119` spectral checks across 8 maps (`3x+1, 3x-1, 3x+5, 5x+1, 3x-5, 3x+17, 3x+65, 3x+257`), $k=3..8$, $\max|\Delta\lambda|=8.53\times 10^{-13}$, `0` errors. |
| **Thm 5 (Functional-Graph Frustration & Unicyclic Rigidity):** $\ell(\mathcal{T}_N^{(q,d)},\sigma) = \#\{C \subseteq \mathcal{T}_N : \sigma(C)=-1\}$, $\dim\ker L_\Sigma = \#\text{trees}+\#\text{balanced cycles}$; equal-parity signatures on a unicyclic component are cospectral. | `[P]` / `[C]` | Certified across `20` graphs ($N \in \{63,127,255,511\} \times 5$ maps) by exact Frontier DP + Harary BFS + Jacobi spectrum (`rel_res <= 8.5e-16`). |
| **Thm 6 (2-Adic Haar Signed-Walk Law):** $\mathbb{E}[\prod_{t<L}\sigma_{\mathrm{val}}(x_t)]=(-1/3)^L$ and $\mathbb{E}[\prod_{t<L}\sigma_{\mathrm{exp}}(x_t)]=0$ for all odd $(q,d)$. | `[P]` / `[C]` | Certified on `4,096` 56-bit orbits $\times 32$ lags $\times 5$ maps: $\chi^2/32 \in [0.80, 1.33]$, $\max|z|=2.91$. |
| **Thm 7 (2-Adic Order Harary Cycle-Parity Obstruction):** For primitive $3x+d$ cycles and prime $p \mid d$ ($p>3$), $2^S \equiv 3^K \pmod p$ forces $S$ even when $v_2(\mathrm{ord}_p(2))>v_2(\mathrm{ord}_p(3))$, $K$ even when reversed, and $K \equiv S \pmod 2$ when equal $\ge 1$. | `[P]` / `[C]` | Certified across all `335` primitive $3x+d$ cycles (`0` violations); resolves raw $P(S\text{ even})=0.6774$ ($z=+3.95$) in $x_{\min}<|d|$ (`52/124` forced; unconstrained `32/72`, $z=-0.94$) and yields `0` obstruction for $d=\pm 1$. |

**Exact Algorithmic & Numerical Certification (`[C]`):** All spectra are computed via double-precision cyclic Jacobi (`max rel_res = 1.54e-15` in Pillar 1, `<= 8.5e-16` in Pillar 3, `<= 1e-11` across all graphs); Zaslavsky switching invariance is verified to `<= 2.13e-14`; Atay–Liu's inequality $\frac{1}{2}\nu_{\min} \le h_{\mathrm{sweep}} \le \sqrt{2\nu_{\min}}$ passes with `0` violations across every graph. Exact global $\ell(\Sigma)$ is certified via Gray-code $2^{n-1}$ enumeration ($n \le 19$), exact frontier bitmask DP (pathwidth $w \le 16$, certifying exact $\ell$ up to $p=61$ and cross-checked against brute-force with `0` discrepancies), and exact $O(K)$ bitmask DP on $G_{2\mathrm{step}}(C)$ (`342` brute-force cross-checks, `0` errors). All 4 compiled C11 binaries execute under `ulimit -v 240000` and `timeout 12s` (`EXIT 0`).

---

## 2. Pillar 1 — Signed Schreier Graphs $\Sigma_p(q, d)$: Branch-Sign, Legendre-Sign & Exact Switching Laws

On $V = \mathbb{F}_p$ ($p \ge 5$ prime, $p \nmid q$), let $T_0(x) = 2^{-1}x$ and $T_1(x) = 2^{-1}(qx+d)$ with $X_i = P_{T_i} + P_{T_i}^\top$. Equipping $\Sigma_p^{\mathrm{reg,br}}(q,d)$ with $+1$ on $T_0$-edges and $-1$ on $T_1$-edges yields
$$L_\Sigma^{\mathrm{reg}}(q,d) = (2I - X_0) + (2I + X_1) = 4I - (X_0 - X_1).$$
For $p \equiv 1 \pmod 4$, $\left(\frac{-1}{p}\right) = +1$ makes the **Legendre difference signature** $\sigma_{\mathrm{Leg}}(u,v) = \left(\frac{u-v}{p}\right)$ symmetric on the simple undirected Schreier graph $\Sigma_p^{\mathrm{Leg}}(q,d)$.

### Proved Structural Theorems (`[P]`)

1. **Theorem 1 (Abelian Branch-Sign Trichotomy):** When $p \mid d$, $x=0$ is isolated with one positive and one negative loop (eigenvalue $4$), while on $\mathbb{F}_p^\times$ multiplicative characters $\chi \in \widehat{\mathbb{F}_p^\times}$ diagonalize $L_\Sigma^{\mathrm{reg}}(q,0)$ with exact eigenvalues $\lambda(\chi) = 4 - 2\operatorname{Re}\chi(2) + 2\operatorname{Re}\chi(q/2)$. Write $a = v_2(\mathrm{ord}_p(2))$ and $b = v_2(\mathrm{ord}_p(q))$. Since $\mathbb{F}_p^\times$ is cyclic:
   - $\lambda(\chi) = 0 \iff \chi(2)=+1, \chi(q)=-1 \iff [\langle 2,q\rangle:\langle 2\rangle]$ is even $\iff b > a$ (**balanced**);
   - $\lambda(\chi) = 8 \iff \chi(2)=-1, \chi(q)=-1 \iff a = b \ge 1$ (**antibalanced**, as $2=g^{r_2}, q=g^{r_q}$ share the same $2$-valuation $v_2(r_2)=v_2(r_q) < v_2(p-1)$);
   - otherwise ($b < a$ or $a=b=0$) $\Sigma_p^{\mathrm{reg,br}}(q,0)\setminus\{0\}$ is neither balanced nor antibalanced.
   *(Certified `[C]` on all `87` $(p,q)$ pairs for $5 \le p \le 199$, $q \in \{3,5\}$: for $q=3$, `13` balanced, `13` antibalanced, `18` neither; for $q=5$, `13` balanced, `12` antibalanced, `18` neither; `0` errors.)*

2. **Theorem 2 (Branch-Sign $d$-Invariance & $p=11$ Inversion):** For any $d \not\equiv 0 \pmod p$, $\phi(x) = dx \pmod p$ satisfies $\phi \circ T_i^{(1)} = T_i^{(d)} \circ \phi$ ($i=0,1$), giving an exact signed-graph isomorphism $\Sigma_p^{\mathrm{br}}(q,1) \cong \Sigma_p^{\mathrm{br}}(q,d)$ (for both 4-regular and simple graphs). Hence `3x+1`, `3x-1`, `3x+5`, `3x-5` have identical signed spectra, $\ell$, $h_{\mathrm{sweep}}$, and $f_\triangle$ whenever $p \nmid d$ (`100` checks across 13 primes, $\max|\Delta\lambda| = 1.51\times 10^{-14}$). Moreover, $(3/2)(5/2) \equiv 1 \pmod{11}$ conjugates $T_1^{(5,1)}$ to $(T_1^{(3,1)})^{-1}$, making `3x+1` and `5x+1` signed-isomorphic at $p=11$ (`ell=5, lam_min=0.75656`).

3. **Theorem 3 (Quadratic-Reciprocity Signed Switching & Abelian $\pi$-Flux Torus):** For $p \equiv 1 \pmod 4$ and $p \nmid d$, $\phi(x) = dx$ satisfies $\sigma_{\mathrm{Leg}}(du, dv) = \left(\frac{d}{p}\right)\sigma_{\mathrm{Leg}}(u,v)$. Thus:
   - $\left(\frac{d}{p}\right) = +1$ (always true for $d = -1$, so `3x+1` and `3x-1` are identically Legendre-isomorphic at every $p \equiv 1 \pmod 4$!) implies $\Sigma_p^{\mathrm{Leg}}(q,d) \cong \Sigma_p^{\mathrm{Leg}}(q,1)$;
   - $\left(\frac{d}{p}\right) = -1$ (e.g., $d = \pm 5$ at $p \in \{13, 17, 37, 53\}$) implies $\Sigma_p^{\mathrm{Leg}}(q,d) \cong -\Sigma_p^{\mathrm{Leg}}(q,1)$, flipping $\nu_i \mapsto 2 - \nu_{p-1-i}$, $\ell \mapsto \ell(-\Sigma)$, and $f_\triangle \mapsto 1 - f_\triangle$ (`26 + 8` checks, $\max|\Delta\nu| = 4.88\times 10^{-15}$);
   - At $d=0$, scaling by any quadratic non-residue gives $\Sigma_p^{\mathrm{Leg}}(q,0) \cong -\Sigma_p^{\mathrm{Leg}}(q,0)$, forcing exact spectral symmetry $\nu_k + \nu_{p-2-k} = 2$ on $\mathbb{F}_p^\times$ (`9` primes, $\max = 3.77\times 10^{-15}$) and $f_\triangle = 1/2$. For $q=3$, both $\{x, x/2\}$ and $\{x, 3x/2\}$ have difference $x/2$, so every Abelian commutator 4-cycle $(x, x/2, 3x/4, 3x/2)$ has exact flux
     $$\sigma(\square_x) = \left(\frac{x/2}{p}\right)\!\left(\frac{x/4}{p}\right)\!\left(\frac{3x/4}{p}\right)\!\left(\frac{x/2}{p}\right) = \left(\frac{3}{p}\right).$$
     Hence for every $p \equiv 5 \pmod{12}$ ($p \ge 17$, where $T_0, T_1$ have order $\ge 3$), $\Sigma_p^{\mathrm{Leg}}(3,0)\setminus\{0\}$ is an **exact Hofstadter $\pi$-flux torus** with Bloch spectrum $4 \pm 2\sqrt{\cos^2 k_1 + \cos^2 k_2}$, yielding $\nu_{\min} = 1 - 1/\sqrt{2} \approx 0.29289$, $\nu_{\max} = 1 + 1/\sqrt{2} \approx 1.70711$, $h_{\mathrm{signed}} = 1/4$, and exact $\ell = (p-1)/2$.

### Certified Pillar 1 Tables (`[C]`)

| $p$ | $\Sigma_p^{\mathrm{reg,br}}(3,1)$ $\ell$ (ex/bnd) | $\lambda_{\min}$ | $h_{\mathrm{swp}}$ | $\Sigma_p^{\mathrm{reg,br}}(5,1)$ $\ell$ | $\lambda_{\min}$ | $\Sigma_p^{\mathrm{reg,br}}(3,0)$ $\ell$ | $\lambda_{\min}$ (bal/anti on $\mathbb{F}_p^\times$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| 5 | `3` (EXACT) | 0.61862 | 0.25000 | — | — | `3` (EXACT) | 2.00000 (antibal, $\lambda_{\max}=8$) |
| 7 | `3` (EXACT) | 0.85801 | 0.21429 | `3` (EXACT) | 0.48696 | `1` (EXACT) | **0.00000** (balanced, $\ell_{\mathbb{F}_7^\times}=0$) |
| 11 | `5` (EXACT) | 0.75656 | 0.20000 | `5` (EXACT) | 0.75656 | `7` (EXACT) | 1.76393 (neither) |
| 13 | `5` (EXACT) | 0.73796 | 0.19231 | `7` (EXACT) | 1.15806 | `5` (EXACT) | 1.00000 (neither) |
| 17 | `7` (EXACT) | 0.78787 | 0.17857 | `7` (EXACT) | 0.96708 | `1` (EXACT) | **0.00000** (balanced) |
| 19 | `9` (EXACT) | 1.14999 | 0.22222 | `7` (EXACT) | 0.73003 | `9` (EXACT) | 1.12061 (antibal, $\lambda_{\max}=8$) |
| 23 | `11` (EXACT) | 1.00777 | 0.23810 | `9` (EXACT) | 0.90951 | `11` (EXACT) | 1.00777 (neither) |
| 29 | `11` (EXACT) | 0.73492 | 0.22414 | `9` (EXACT) | 0.64079 | `11` (EXACT) | 0.63440 (antibal, $\lambda_{\max}=8$) |
| 31 | `11` (EXACT) | 0.66749 | 0.20968 | `11` (EXACT) | 0.77743 | `1` (EXACT) | **0.00000** (balanced) |
| 41 | `15` (EXACT) | 0.73432 | 0.20513 | `15` (EXACT) | 0.66870 | `1` (EXACT) | **0.00000** (balanced) |
| 47 | `17` (EXACT) | 0.76027 | 0.20213 | `15` (EXACT) | 0.64937 | `15` (EXACT) | 0.45674 (neither) |
| 61 | `21` (EXACT) | 0.70051 | 0.18852 | `21` (EXACT) | 0.81321 | `13` (EXACT) | 0.38197 (neither) |
| 101 | `[17,31]` (BND) | 0.63622 | 0.19000 | `[17,31]` (BND) | 0.65090 | `[10,27]` (BND) | 0.38783 (antibal, $\lambda_{\max}=8$) |

*(On the simple branch-signed Schreier graph $\Sigma_p^{\mathrm{simp,br}}$, exact $\ell$ similarly tracks $\ell/|E| \approx 0.15\text{--}0.20$ for both $3x+1$ and $5x+1$—e.g., $p=19$: `6/34` vs `4/34`; $p=31$: `9/58` vs `10/58`; $p=61$: `18/118` vs `18/118`—while the Abelian $d=0$ graph hits exact $\ell=0$ at balanced primes $p \in \{7, 17, 31, 41\}$.)*

| $p \equiv 1\,(4)$ | $\left(\frac{5}{p}\right)$ | $\Sigma_p^{\mathrm{Leg}}(3,1)$ $\ell$ | $\nu_{\min} / \nu_{\max}$ | $T^+/T$ | $\Sigma_p^{\mathrm{Leg}}(3,5)$ $\ell$ | $\nu_{\min} / \nu_{\max}$ | $T^+/T$ | $\Sigma_p^{\mathrm{Leg}}(3,0)$ $\ell$ & $\nu_{\min}$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| 13 | $-1$ | `4` (EXACT) | 0.15594 / 1.88399 | `2/3` | `2` (EXACT) | 0.11601 / 1.84406 | `1/3` | `0` (EXACT), $\nu_{\min}=0.00000$ ($p\equiv 1\,(12)$) |
| 17 | $-1$ | `5` (EXACT) | 0.22162 / 1.79770 | `3/4` | `6` (EXACT) | 0.20230 / 1.77838 | `1/4` | `8` (EXACT), $\nu_{\min}=0.29289$ ($\pi$-flux) |
| 29 | $+1$ | `9` (EXACT) | 0.15942 / 1.79028 | `2/4` | `9` (EXACT) | 0.15942 / 1.79028 | `2/4` | `14` (EXACT), $\nu_{\min}=0.29289$ ($\pi$-flux) |
| 37 | $-1$ | `10` (EXACT) | 0.14580 / 1.85809 | `2/4` | `10` (EXACT) | 0.14191 / 1.85420 | `2/4` | `12` (EXACT), $\nu_{\min}=0.14713$ |
| 53 | $-1$ | `15` (EXACT) | 0.14682 / 1.84330 | `2/4` | `16` (EXACT) | 0.15670 / 1.85318 | `2/4` | `26` (EXACT), $\nu_{\min}=0.29289$ ($\pi$-flux) |
| 61 | $+1$ | `16` (EXACT) | 0.12281 / 1.84216 | `1/4` | `16` (EXACT) | 0.12281 / 1.84216 | `1/4` | `12` (EXACT), $\nu_{\min}=0.09549$ |
| 101 | $+1$ | `[15,27]` | 0.14258 / 1.84900 | `3/4` | `[15,27]` | 0.14258 / 1.84900 | `3/4` | `[30,50]`, $\nu_{\min}=0.29289$ ($\pi$-flux) |

**Gate-0 Diagnosis (Pillar 1):** Under $\sigma_{\mathrm{br}}$, every $q=3$ map ($p \nmid d$) is strictly isomorphic; under $\sigma_{\mathrm{Leg}}$, `3x+1` and `3x-1` are identically isomorphic at every $p \equiv 1 \pmod 4$, while $5x+1$ occupies the identical frustration band ($\ell/|E| \approx 0.15\text{--}0.24$, $\nu_{\min} \approx 0.12\text{--}0.22$). No Schreier signed invariant distinguishes $3x+1$ from cycling maps (`[R]`).

---

## 3. Pillar 2 — Signed Mod-$2^k$ Syracuse Lift, de Bruijn, and Canonical 2-Step Graphs

We test 8 odd affine maps (`3x+1, 3x-1, 3x+5, 5x+1, 3x-5, 3x+17, 3x+65, 3x+257`) across $k = 3..8$:

- **Theorem 4 (Terras Signed-Graph Universality `[P]` / `[C]`):** For every odd $(q, d)$, the Terras parity bijection $\Phi_k^{(q,d)}: \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0,1\}^k$ satisfies $x \bmod 2 = b_0$ and maps $v_2(qx+d) = v < k$ to the exact prefix $b_0=1, b_1 = \dots = b_{v-1} = 0, b_v = 1$, sending its $2^v$ Syracuse lifts $T(x + m 2^k) \bmod 2^k$ bijectively onto $\{(1, b_{v+1}, \dots, b_{k-1}, c_1, \dots, c_v) : c \in \{0,1\}^v\}$. Because both the edge sets and the signs $\sigma_{\mathrm{par}}=(-1)^{b_0}$, $\sigma_{\mathrm{exp}}=(-1)^{b_1}$, and $\sigma_{\mathrm{val}}=(-1)^v$ are pure functions of $(b_0,\dots,b_{k-1})$, BOTH the signed Terras de Bruijn graph $(D_k^{(q,d)}, \sigma_{\mathrm{par}})$ (`35` checks, $\max|\Delta\lambda| = 1.87\times 10^{-14}$) AND the signed 2-adic Syracuse lift graph $(G_k^{(q,d)}, \sigma_{\mathrm{exp}} / \sigma_{\mathrm{val}})$ (`84` checks, $\max|\Delta\lambda| = 8.53\times 10^{-13}$) are **100% signed-graph isomorphic across all 8 maps** (`0` errors).
- **Exact $O(1/k)$ Frustration Collapse under $\sigma_{\mathrm{exp}}$ (`[P]` / `[C]`):** In $(G_k, \sigma_{\mathrm{exp}})$, exactly $2^{k-2}$ odd residues have $v=1$, each emitting $2^1=2$ negative edges, so $|E^-| = 2^{k-1} = n$ out of $|E| = (k-1)2^{k-1}$. Hence $s \equiv +1$ certifies $\ell(G_k, \sigma_{\mathrm{exp}}) \le n$ and $\ell/|E| \le \frac{1}{k-1} \to 0$ (exact equality $\ell = 16 = n$ at $k=5$), whereas $\sigma_{\mathrm{val}}$ signs all odd $v < k$ negative ($|E^-| \approx |E|/2$), sustaining $\nu_{\min} \ge 0.319$ through $k=8$.

| $k$ | $(D_k, \sigma_{\mathrm{par}})$ $n$ / $\ell$ / $\nu_{\min}$ | $(G_k, \sigma_{\mathrm{exp}})$ $n, |E|$ / $\ell$ / $\nu_{\min}$ / $h_{\mathrm{swp}}$ | $(G_k, \sigma_{\mathrm{val}})$ $\ell$ / $\nu_{\min}$ / $h_{\mathrm{swp}}$ / $T^+/T$ |
| :---: | :--- | :--- | :--- |
| 3 | `8` / `4` (EXACT) / 0.19098 | `4, 8` / `2` (EXACT) / 0.37670 / 0.25000 | `2` (EXACT) / 0.37670 / 0.25000 / `2/4` |
| 4 | `16` / `6` (EXACT) / 0.13397 | `8, 24` / `6` (EXACT) / 0.30917 / 0.25000 | `8` (EXACT) / 0.46759 / 0.39535 / `10/24` |
| 5 | `32` / `10` (EXACT) / 0.09903 | `16, 64` / `16` (EXACT) / 0.26614 / 0.25000 | `18` (EXACT) / 0.40687 / 0.28125 / `38/88` |
| 6 | `64` / `[5,16]` / 0.07612 | `32, 160` / `[21,32]` / 0.23218 / 0.22500 | `[32,44]` / 0.39424 / 0.30625 / `108/250` |
| 7 | `128` / `[8,30]` / 0.06031 | `64, 384` / `[44,64]` / 0.20464 / 0.20000 | `[68,94]` / 0.34995 / 0.29167 / `302/646` |
| 8 | — | `128, 896` / `[90,128]` / 0.18215 / 0.15625 | `[143,193]` / 0.31905 / 0.25781 / `700/1558` |

**Terras-Breaking Canonical Lift ($S_k \cup S_k^2$, $k=6, n=32$, EXACT $\ell$ across all 8 maps `[C]` / `[R]`):** Fixing the $m=0$ integer representative $T_k(x) = \operatorname{odd}(qx+d) \bmod 2^k$ with $+1$ two-step chords yields zero separation of $3x+1$:

| Map ($k=6, n=32$) | `3x+1` | `3x-1` | `3x+5` | `5x+1` | `3x-5` | `3x+17` | `3x+65` | `3x+257` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $\sigma_{\mathrm{exp}}$: exact $\ell$ / $\nu_{\min}$ | `12` / 0.2273 | `11` / 0.1335 | `12` / 0.1018 | `12` / 0.1720 | `12` / 0.1649 | `11` / 0.0000 | `12` / 0.0000 | `11` / 0.2027 |
| $\sigma_{\mathrm{val}}$: exact $\ell$ / $\nu_{\min}$ | `9` / 0.1001 | `12` / 0.1202 | `13` / 0.1018 | `15` / 0.1611 | `15` / 0.1669 | `10` / 0.0000 | `12` / 0.0000 | `12` / 0.2130 |

At $k=7$ ($n=64$), `3x+1` ($\sigma_{\mathrm{val}}$: $\ell \in [6,19]$, $\nu_{\min}=0.0803$) again ties `3x+17` ($\ell \in [7,19]$), while `3x+17`, `3x+65` hit $\nu_{\min}=0$ from disconnected balanced components.

---

## 4. Pillar 3 — Signed Truncated Syracuse Graphs $\mathcal{T}_N$ & 56-Bit Haar Signed Walks

- **Theorem 5 (Exact Signed Functional-Graph Frustration & Unicyclic Rigidity `[P]` / `[C]`):** Every connected component of $\mathcal{T}_N^{(q,d)}$ (odd integers $1 \le x \le N$) is a tree or a unicyclic graph. Trees are always balanced ($\ell=0$, $\lambda_{\min}=0$). On a unicyclic component $U$ with unique cycle $C$, switching along any spanning tree reduces all non-cycle edges and all but one cycle edge to $+1$, leaving the single remaining cycle edge with sign $\sigma(C) = \prod_{e \in C}\sigma(e)$. Hence $U$ has exactly two Zaslavsky switching classes: balanced ($\sigma(C)=+1 \implies \ell=0, \lambda_{\min}=0$) or frustrated ($\sigma(C)=-1 \implies \ell=1, \lambda_{\min}>0$). Therefore
  $$\ell(\mathcal{T}_N^{(q,d)}, \sigma) = \#\bigl\{C \subseteq \mathcal{T}_N^{(q,d)} : \sigma(C) = -1\bigr\}, \qquad \dim\ker L_\Sigma(\mathcal{T}_N^{(q,d)}) = \#\text{trees} + \#\{C : \sigma(C) = +1\},$$
  and any two signatures inducing the same cycle parity on $U$ are switching-equivalent and **cospectral** on $U$ (certified across all 20 $(N,\text{map})$ graphs for $N \in \{63,127,255,511\}$ by exact Frontier DP + Harary BFS + Jacobi eigensolver, `max eig_res = 8.5e-16`, `0` errors).

| Map ($\mathcal{T}_{511}$, $n=256$) | Comps / Cycs | $\ell_{\mathrm{exp}}$ / $\ell_{\mathrm{val}}$ | Nullity (exp/val) | Cycle Parity & Exact Component Ground State $\lambda_{\min}(L_\Sigma|_U)$ |
| :--- | :---: | :---: | :---: | :--- |
| `3x+1` | `44 / 1` | `0 / 0` | `44 / 44` | $\{1\}$ ($K=1, K_1=0, S=2$): BAL / BAL ($\lambda=0 / 0$) |
| `3x-1` | `45 / 3` | `3 / 3` | `42 / 42` | $\{1\}$ ($\lambda=0.00571$), $\{5,7\}$ ($K_1=1,S=3$, $\lambda=0.00640$), $\{17..\}$ ($K=7,K_1=5,S=11$, $\lambda=0.01381$): all FRUS/FRUS (cospectral!) |
| `3x+5` | `47 / 4` | `1 / 3` | `46 / 44` | $\{1\}$ ($S=3$: BAL/FRUS, $\lambda=0/0.01887$), $\{5\}$ ($S=2$: BAL/BAL), $\{19,31,49\}$ ($K_1=2,S=5$: **BAL/FRUS**, $\lambda=0/0.00274$), $\{23,37,29\}$ ($K_1=1,S=5$: FRUS/FRUS, $\lambda=0.05007$) |
| `5x+1` | `93 / 3` | `2 / 3` | `91 / 90` | $\{1,3\}$ ($K_1=1,S=5$: FRUS/FRUS, $\lambda=0.08673$), $\{13,33,83\}$ ($K_1=2,S=7$: **BAL/FRUS**, $\lambda=0/0.38197$), $\{17,43,27\}$ ($K_1=1,S=7$: FRUS/FRUS, $\lambda=0.38197$) |
| `3x-5` | `46 / 3` | `3 / 3` | `43 / 43` | $\{5\}$ ($\lambda=0.05221$), $\{25,35\}$ ($\lambda=0.05662$), $\{85..\}$ ($K=7,K_1=5,S=11$, $\lambda=0.05326$): all FRUS/FRUS |

**Circularity Obstruction (`[R]`):** Frustration on $\mathcal{T}_N$ is strictly a *post-hoc* odd-parity cycle counter: $\ell(\mathcal{T}_{511}^{(3,1)})=0$ solely because no nontrivial cycle lies below $511$ and $\{1\}$ has $(K_1,S)=(0,2)$ even; any cycle with both $K_1$ and $S$ even is completely invisible ($\ell=0$, $\lambda_{\min}=0$), as already witnessed under $\sigma_{\mathrm{exp}}$ by `3x+5`'s $\{19,31,49\}$ and `5x+1`'s $\{13,33,83\}$.

- **Theorem 6 (Polarized Signed-Walk Law on `4,096` 56-Bit Haar Orbits `[P]` / `[C]`):** Under exact 2-adic Haar conjugacy, valuations $(v_0,\dots,v_{L-1})$ are i.i.d. $\mathrm{Geom}(1/2)$, so $\mathbb{E}[(-1)^v] = \sum_{k \ge 1}(-1)^k 2^{-k} = -1/3$ and $\mathbb{E}[\sigma_{\mathrm{exp}}] = 0$, giving $C_{\mathrm{val}}(L) = (-1/3)^L$ and $C_{\mathrm{exp}}(L) = 0$ identically for all odd $(q,d)$. Across `4,096` uniform 56-bit odd orbits ($L=1..32$), all 5 maps match theory within noise (`[R]`):

| Map (`4,096` orbits, $L=1..32$) | $C_{\mathrm{val}}(1)$ | $C_{\mathrm{val}}(2)$ | $C_{\mathrm{val}}(3)$ | $C_{\mathrm{val}}(4)$ | $\max|z_{\mathrm{val}}|$ | $\chi^2/32_{\mathrm{val}}$ | $\max|z_{\mathrm{exp}}|$ | $\chi^2/32_{\mathrm{exp}}$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` / `3x-1` / `3x+5` | -0.321 / -0.352 / -0.339 | +0.093 / +0.116 / +0.132 | -0.033 / -0.045 / -0.060 | +0.008 / +0.020 / +0.008 | 1.91 / 2.03 / 2.91 | 0.85 / 0.88 / 1.33 | 2.13 / 2.47 / 2.16 | 0.80 / 1.31 / 0.84 |
| `5x+1` / `3x-5` | -0.333 / -0.354 | +0.103 / +0.115 | -0.030 / -0.025 | +0.017 / +0.017 | 2.16 / 2.41 | 0.95 / 0.97 | 2.22 / 2.31 | 0.83 / 1.29 |
| **Exact Haar Theory** | **-0.33333** | **+0.11111** | **-0.03704** | **+0.01235** | — | **1.00** | — | **1.00** |

---

## 5. Pillar 4 — Complete Real-Cycle Signed-Graph Atlas vs 5x Matched $(K, S)$ Rational Bridges

We enumerate all primitive positive real cycles ($\gcd(C, 6|d|)=1$) for $3x+d$ (odd $|d| \le 255$, $x_{\min} \le 60001$) plus the `3` cycles of $5x+1$: **`338` total cycles** (`335` from $3x+d$, `3` from $5x+1$; `8` with $K=1$, `56` with $2 \le K \le 4$, and **`274` graph-eligible cycles with $5 \le K \le 89$**), paired against **`1,370` (`5x`) matched $(K, S)$ primitive rational bridges**. On every cycle and bridge we construct both the 4-regular 2-step band graph $G_{2\mathrm{step}}(C)$ (solving exact global $\ell$ in $O(K)$ bitmask DP, cross-checked against $2^{K-1}$ enumeration on `342` cycles with $K \le 16$, `0` errors) and the cyclic-plus-octave graph $G_{\mathrm{cyc+oct}}(C)$ (non-adjacent chords with $\frac{1}{2} \le W_i/W_j \le 2$, signed $+1$), under both $\sigma_{\mathrm{exp}}$ and $\sigma_{\mathrm{val}}$.

### Theorem 7 — Exact 2-Adic Order Harary Cycle-Parity Obstruction (`[P]` / `[C]`)

For any primitive cycle $C$ of $3x+d$, $x_{\min}(2^S - 3^K) = d W_0$ with $\gcd(x_{\min}, d) = 1$ forces $d \mid (2^S - 3^K)$, hence $2^S \equiv 3^K \pmod p$ for every odd prime $p \mid d$ ($p > 3$). Applying the exact $2$-primary character of $\mathbb{F}_p^\times$ from Theorem 1 ($a = v_2(\mathrm{ord}_p(2))$, $b = v_2(\mathrm{ord}_p(3))$):
1. $a > b$ (e.g., $p \equiv 11, 13 \pmod{24}$) $\implies (-1)^S = (+1)^K \implies$ **$S$ is forced even** (100% Harary-balanced under $\sigma_{\mathrm{val}}$);
2. $b > a$ (e.g., $p \equiv 7, 17 \pmod{24}$) $\implies (+1)^S = (-1)^K \implies$ **$K$ is forced even**;
3. $a = b \ge 1$ (e.g., $p \equiv 5, 19 \pmod{24}$) $\implies (-1)^S = (-1)^K \implies$ **$K \equiv S \pmod 2$**.

*Certification & Resolution of Stratified $S$-Parity Biases (`[C]`):* Across all `335` primitive $3x+d$ cycles, **`0` violations occur** (`122` forced $S$-even, `120` forced $K$-even, `134` forced $K \equiv S \pmod 2$):

| Stratum | $n$ | $P(K_1\text{ even})$ ($z$) | $P(S\text{ even})$ ($z$) | $(K,S)\bmod 2$: `(0,0)/(0,1)/(1,0)/(1,1)` & Algebraic Diagnosis |
| :--- | :---: | :---: | :---: | :--- |
| `ALL (K>=1)` / `ALL (K>=5)` | `338` / `274` | 0.5178 (+0.65) / 0.5182 (+0.60) | 0.5296 (+1.09) / 0.5219 (+0.72) | Overall balanced 50/50 under both $\sigma_{\mathrm{exp}}$ and $\sigma_{\mathrm{val}}$. |
| `K>=5, x_min < |d|` (all $d>0$) | `124` | 0.5161 (+0.36) | **0.6774 (+3.95)** | `69 / 21 / 15 / 19`: **`52/124` forced $S$-even by $p \mid d$**; remaining `72` unconstrained give **`32/72 = 0.4444` ($z=-0.94$)**! |
| `K>=5, x_min >= |d| & d > 0` | `63` | 0.4921 (-0.13) | 0.4603 (-0.63) | `16 / 23 / 13 / 11`: balanced 50/50. |
| `K>=5, d < 0` (all $x_{\min}>|d|$) | `87` | 0.5402 (+0.75) | **0.3448 (-2.89)** | `21 / 18 / 9 / 39`: single convergent $(7,11)$ ($D=-139$) accounts for `30` cycles; excluding $(7,11)$ gives **`30/57 = 0.5263` ($z=+0.40$)**! |

Critically, for **$d = \pm 1$ (`3x+1`, `3x-1`)**, no prime $p \mid d$ exists, so Theorem 7 imposes **zero Harary parity obstruction**. (Note also the elementary lemma `[P]`: every primitive $d<0$ cycle with $K \ge 2$ satisfies $x_{\min} > |d|$, since $2 x_{\min} \le 2^{v_0} x_1 = 3 x_{\min} - |d| \implies x_{\min} \ge |d|$ with equality forbidden by $\gcd(x_{\min}, d)=1$.)

### Stratified Real-Cycle vs 5x Matched $(K, S)$ Bridge Table (`[C]` / `[R]`)

| Metric (Real vs 5x Matched Bridges) | `ALL` (`n=274`) Real / Br ($z_W, z_P$) | `x_min < |d|` (`n=124`) ($z_W, z_P$) | `x_min >= |d|` (`n=150`) ($z_W, z_P$) | `x>=|d| & d>0` (`n=63`) ($z_W, z_P$) | `x>=|d| & d<0` (`n=87`) ($z_W, z_P$) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| $P(K_1 \text{ even})$ ($\sigma_{\mathrm{exp}}$ bal) | 0.518 / 0.505 (+0.40, +0.38) | (+0.39, +0.36) | (+0.18, +0.17) | (+0.32, +0.31) | (-0.04, -0.04) |
| $G_{2\mathrm{step}}^{\mathrm{exp}}$ exact $\ell/|E|$ | 0.1919 / 0.1908 (+0.39, +0.47) | (+0.53, +0.55) | (+0.10, +0.13) | (-0.32, -0.43) | (+0.39, +0.49) |
| $G_{2\mathrm{step}}^{\mathrm{exp}}$ $\lambda_{\min}(L_\Sigma)$ | 0.9262 / 0.9160 (+0.45, +0.62) | (+0.49, +0.58) | (+0.19, +0.29) | (+0.31, +0.46) | (-0.02, -0.04) |
| $G_{2\mathrm{step}}^{\mathrm{exp}}$ $f_\triangle$ | 0.4925 / 0.4986 (-0.68, -0.73) | (-0.34, -0.33) | (-0.60, -0.67) | (-0.07, -0.07) | (-0.73, -0.83) |
| $G_{2\mathrm{step}}^{\mathrm{exp}}$ Atay–Liu $h_{\mathrm{swp}}$ | 0.1968 / 0.1959 (+0.25, +0.30) | (+0.38, +0.40) | (+0.05, +0.06) | (-0.30, -0.38) | (+0.27, +0.32) |
| $G_{2\mathrm{step}}^{\mathrm{val}}$ exact $\ell/|E|$ | 0.1613 / 0.1631 (-0.49, -0.59) | (-0.23, -0.27) | (-0.45, -0.55) | (-1.44, -1.57) | (+0.52, +0.66) |
| $G_{2\mathrm{step}}^{\mathrm{val}}$ $\lambda_{\min}(L_\Sigma)$ | 0.7538 / 0.7570 (-0.12, -0.18) | (+0.29, +0.45) | (-0.42, -0.62) | (-0.65, -0.88) | (-0.00, -0.01) |
| $G_{\mathrm{cyc+oct}}^{\mathrm{exp}}$ $\ell/|E|$ | 0.1599 / 0.1600 (-0.00, -0.01) | (+0.87, +1.11) | (-0.64, -0.84) | (-0.59, -0.78) | (-0.34, -0.44) |
| $G_{\mathrm{cyc+oct}}^{\mathrm{exp}}$ $\lambda_{\min}(L_\Sigma)$ | 1.2111 / 1.2108 (+0.01, +0.01) | (+0.25, +0.31) | (-0.15, -0.17) | (-0.23, -0.25) | (-0.00, -0.00) |
| $G_{\mathrm{cyc+oct}}^{\mathrm{exp}}$ $f_\triangle$ | 0.5459 / 0.5562 (-0.60, -0.89) | (-1.16, -1.54) | (+0.15, +0.22) | (+0.09, +0.14) | (+0.12, +0.17) |
| $G_{\mathrm{cyc+oct}}^{\mathrm{val}}$ $\ell/|E|$ | 0.1686 / 0.1687 (-0.03, -0.05) | (+0.77, +0.94) | (-0.77, -0.97) | (-0.63, -0.80) | (-0.48, -0.59) |
| $G_{\mathrm{cyc+oct}}^{\mathrm{val}}$ $\lambda_{\min}(L_\Sigma)$ | 1.2669 / 1.2630 (+0.09, +0.11) | (+0.29, +0.38) | (-0.10, -0.11) | (-0.27, -0.29) | (+0.10, +0.11) |
| $G_{\mathrm{cyc+oct}}^{\mathrm{val}}$ $f_\triangle$ | 0.5537 / 0.5636 (-0.66, -0.90) | (-1.34, -1.69) | (+0.32, +0.44) | (+0.21, +0.30) | (+0.25, +0.33) |

Across all `98` stratum $\times$ metric tests (`7` strata $\times$ `14` signed-graph invariants, including aggregate $d>0$ `n=187` with $\max|z_P|=1.30$ and $d<0$ `n=87` with $\max|z_P|=0.83$), **not a single $|z|$ exceeds `1.69`**, and in the critical asymptotic regime $x_{\min} \ge |d|$ (`n=150`) $\max|z_W| = 0.77$ and $\max|z_P| = 0.97$. Concrete large-$K$ primitive exemplars confirm typical frustration densities matching bridges:

| Exemplar Real Cycle | $x_{\min}$ | $(K, K_1, S)$ | $G_{2\mathrm{step}}^{\mathrm{exp}}$ exact $\ell/|E|$ | $G_{2\mathrm{step}}^{\mathrm{exp}}$ $\lambda_{\min}$ | $G_{2\mathrm{step}}^{\mathrm{exp}}$ $f_\triangle$ | $G_{\mathrm{cyc+oct}}^{\mathrm{exp}}$ $\ell/|E|$ | $G_{\mathrm{cyc+oct}}^{\mathrm{exp}}$ $\lambda_{\min}$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x-1` (classic) | `17` | `(7, 5, 11)` | 0.2143 | 1.4288 | 0.429 | 0.2500 | 0.8828 |
| `3x+23` | `41` | `(26, 15, 43)` | 0.1731 | 0.7257 | 0.615 | 0.1304 | 1.5418 |
| `3x-217` | `313` | `(36, 22, 54)` | 0.1667 | 0.4585 | 0.444 | 0.0769 | 2.2361 |
| `3x+29` | `3811` | `(41, 28, 65)` | 0.1463 | 0.4839 | 0.610 | 0.1543 | 1.1147 |
| `3x-181` (cycle 1 / 2) | `3605` / `5677` | `(43, 24/25, 68)` | 0.1628 / 0.1977 | 0.7675 / 0.7008 | 0.535 / 0.488 | 0.0879 / 0.0706 | 1.3551 / 2.1831 |
| `3x-113` | `769` | `(44, 26, 69)` | 0.2045 | 0.8580 | 0.409 | 0.0631 | 2.2604 |

---

## 6. Conclusion & Gate-0 Closure Verdict

**Continent 358 is definitively CLOSED at Gate-0 (`[R]`):**
1. **Structural Blindness on Finite Quotients (`[P]`):** Branch-signed Schreier graphs are strictly $d$-invariant for $p \nmid d$ (Thm 2); Legendre-signed Schreier graphs obey exact quadratic-reciprocity sign negation so $3x+1$ and $3x-1$ are identically isomorphic at every $p \equiv 1 \pmod 4$ (Thm 3); mod-$2^k$ signed de Bruijn and 2-adic Syracuse lift graphs are 100% 8-map universal via Terras conjugacy (Thm 4).
2. **Post-Hoc Blindness on Integer Graphs & Typical Orbits (`[P]` / `[R]`):** Frustration on $\mathcal{T}_N$ merely counts negative cycles already present and is blind to balanced cycles (Thm 5); typical 56-bit orbits obey the universal $(-1/3)^L$ and $0$ Haar laws across all 5 maps (Thm 6).
3. **Complete Real-Cycle vs Bridge Equivalence (`[R]`):** Real cycles are statistically indistinguishable from matched $(K,S)$ rational bridges on every signed-graph invariant ($\max|z_P| \le 0.97$ for $x_{\min} \ge |d|$), and the only signed-parity bias in the atlas is completely accounted for by prime divisors $p \mid d$ via $2^S \equiv 3^K \pmod p$ (Thm 7), which vanishes identically at $d = \pm 1$.
4. **No Further Escalation Recommended:** Do not formalize signed-graph frustration or signed-Laplacian obstructions in Lean (`0 LOC` Lean).
