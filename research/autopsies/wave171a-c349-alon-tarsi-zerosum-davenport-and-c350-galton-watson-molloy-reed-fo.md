# Wave 171A — 350 CONTINENTS MILESTONE: Continents 349–350 (Tests 376–377, Candidate Dossier #141)

**Scope:** Two orthogonal fast-kill continents (`0 LOC` Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)), independently replay-verified in exact-arithmetic & residual-certified C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`):

- **Continent 349 (`Test 376`):** *Alon–Tarsi Orientation Polynomials, Graph List-Coloring (Choosability), & Zero-Sum Group Theory (Davenport Constant `D(G)`, Erdős–Ginzburg–Ziv, & Chevalley–Warning)* (`5.48 s` replay, `0` errors).
- **MILESTONE Continent 350 (`Test 377`):** *Galton–Watson Multi-Type Branching Processes & Extinction, Biggins BRW Martingales, Molloy–Reed Configuration-Model Giant Components, & Flajolet–Odlyzko / Arney–Bender Functional-Graph Scaling* (`6.16 s` replay, `0` errors).

## Cross-Continent Executive Synthesis & Gate-0 Verdict

| Continent | Test | Core Headline Theorems (`[P]` / `[C]`) | Key Refutations (`[R]`) | Gate-0 Filter? |
|---|---|---|---|---|
| **C349** (Alon–Tarsi / Choosability / Zero-Sum / Davenport) | `376` | **Schreier Alon–Tarsi Vanishing Dichotomy** (`34` map-prime pairs, `p\in\{5..23\}`: canonical Collatz arrows vanish in only `3/34`, certifying `\chi=\chi_\ell=\mathrm{AT}=3` for `3x+1` on all `p\in\{7..23\}`); **Mod-`3` Cycle-Power Dichotomy** `\Delta_{\mathrm{AT}}(C_L\cup C_L^2)=6\cdot\mathbf{1}_{3\mid L}`; Exact Mod-`5` Haar Resonance (`13/75`, `23/75`, `16/45`); **Chevalley–Warning Torus Obstruction** (`832/832` & `39/39` hold over `\mathbb{F}_p^K` yet `26/26` fail on `(\mathbb{F}_p^\times)^K`); Exact Index-`2` & Mersenne Weighted Davenport Laws (`D_{\langle 2\rangle}(\mathbb{Z}/31\mathbb{Z})=5`); **Four-Way Unit-Interval Chordal Identity** (`1,728` DSATUR checks, `0` errs) | Refutes `3x+1` vs `3x-1` Haar zero-sum separation (`x\mapsto -x` invariance); unmasks small-seed `m=16` EGZ shift (`z=-12.54`) as `1\to 1` tail capture; decomposes unstratified `p\mid B(\mathbf{v})` signals (`z=+5.95`) `100%` into forced `p\mid (2^S-q^K)` vs null unforced strata | **NO (`0`)** — affine scaling collapse, `x\mapsto -x` Haar invariance, and forced-vs-unforced integrality decomposition |
| **MILESTONE C350** (Galton–Watson / Molloy–Reed / Flajolet–Odlyzko) | `377` | **Mod-`q^2` Sibling Anti-Correlation Extinction Law** (`q_*^{\mathrm{anti}}=0` identically for `q=3, V\ge 4` & `q=5, V\ge 8`; `q_*^{\mathrm{anti}}=1/3` at `q=5, V=6`, `2,000`-root `z=-1.08`); **Universal Quadratic Unaccelerated PF Law** `\rho_{\mathrm{unacc}}(q)=(1+\sqrt{1+4/q})/2` (`1.2637626` vs `1.1708204`); **Biggins BRW `s=1` Martingale Dichotomy at `q_c=4`** (`\mu_{\mathrm{spine}}=\ln(4/q)`); **Exact Molloy–Reed Phase Transition & `89\times` Directed-Flow Shattering** (`Q_{\mathrm{MR}}(3)=+19/36>0` [`S_{\mathrm{MR}}=0.5909` vs `S_{\mathrm{obs}}=0.5896`] vs `Q_{\mathrm{MR}}(5)=-23/120<0`; multiplicative window shatters `89\times` to `0.0034\text{--}0.0041`); **Stride-`q` Arney–Bender Variance Law** `\sigma^2=(q+1)/(2q)` & `346\times` sink-removal collapse (`z=-62.28\to +0.18`); **Biggins Harmonic Capacity** `\Phi(C)=\sum 1/x_i` (`\rho=+0.8146` across `298` multi-cycle basins) | Refutes naive i.i.d. GW extinction (`0/2000` vs i.i.d. `0.2500`); refutes naive `T_p` FO non-universality as embedded archimedean sink capture (evaporates `346\times` under `T_{p,\lfloor p/3\rfloor}`); refutes asymptotic cycle branching/Biggins separation (`314` cycles vs `1,570` bridges: `\max|z_W|=1.56`, `\Phi_{\mathrm{norm}}\ z_W=-0.03`) | **NO (`0`)** — `d`-invariant PF/MR/BRW laws across all `3x+d` maps and complete asymptotic cycle null |

---

# Alon–Tarsi Orientation Polynomials, List-Coloring, and Zero-Sum Group Theory on Collatz Graphs and Real Cycles

**Epistemic Legend:** `[P]` Proved mathematically · `[C]` Certified by exact deterministic computation (`0` errors) · `[R]` Refuted hypothesis / Gate-0 null · `[H]` Conjectural / open

---

## Executive Summary & Gate-0 Verdict

We conduct a four-pillar exact investigation uniting **Alon–Tarsi orientation polynomials / graph choosability** ($\Delta_{\mathrm{AT}}(D) = EE(D) - EO(D)$, $\chi$, $\chi_\ell$, $\mathrm{AT}$) and **zero-sum group theory** (Davenport constant $D(G)$, Erdős–Ginzburg–Ziv constant $s(G)$, Chevalley–Warning $p$-divisibility, and subgroup-weighted Davenport constants $D_{W_q}(\mathbb{Z}/p\mathbb{Z})$) across the five affine Syracuse controls (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `3x-5`) and the complete atlas of $339$ primitive positive real cycles (`3x+d` for odd $|d| \le 255$, $\gcd(C, 6|d|) = 1$, plus all three positive `5x+1` cycles) matched $1{:}5$ against $1{,}695$ primitive $(K, S)$ rational bridges.

- **Gate-0 Separation Verdict `[R]`:** **NO Alon–Tarsi, choosability, Davenport, EGZ, Chevalley–Warning, or weighted zero-sum invariant separates `3x+1` from cycling maps (`3x-1`, `3x+5`, `5x+1`, `3x-5`) on Haar / modular dynamics, nor separates asymptotic real cycles ($x_{\min} \ge |d|$) from matched $(K, S)$ rational bridges beyond tautological divisibility.** Every observed divergence is completely accounted for by proved algebraic symmetries (affine scaling, parity-vector de Bruijn conjugacy, negation invariance, modular resonance at $p \mid d$ or $p \mid q$, small-seed trivial-cycle capture, or the cycle integrality identity $v_p(x_0) + v_p(2^S - q^K) = v_p(d) + v_p(B(\mathbf{v}))$).
- **Headline Proved Theorems `[P]` & Exact Certifications `[C]`:**
  1. **Mod-3 Cycle-Power Alon–Tarsi Dichotomy `[P][C]`:** For every $L \ge 3$, $\Delta_{\mathrm{AT}}(C_L \cup C_L^2) = 6 \cdot \mathbf{1}_{3 \mid L}$, governing both functional $S_k \cup S_k^2$ graphs and cycle chorded digraphs $D_2(C)$.
  2. **Lagarias–Terras de Bruijn Collapse `[P][C]`:** For every odd $(q, d)$ and $k \ge 2$, the $2$-regular mod-$2^k$ Collatz transition digraph satisfies $Q_k^{\mathrm{trans}}(q, d) \cong B(2, k) \setminus \{\text{2 loops}\}$, forcing identical $\Delta_{\mathrm{AT}} = +2, +4, +14$ ($k=2,3,4$) and $\chi = \chi_\ell = \mathrm{AT} = 3$ across all five maps.
  3. **Canonical Schreier Choosability & Two Cancellation Mechanisms `[P][C]`:** Across $34$ map-prime pairs ($p \in \{5, 7, 11, 13, 17, 19, 23\}$), $D_{\mathrm{Collatz}}^{\mathrm{full}}$ vanishes in only $3/34$ cases: chromatically forced $K_4$ collapse for Abelian `3x±5` at $p=5$ ($\chi = \mathrm{AT} = 4$), and non-Abelian involution certificate-blindness for `5x+1` at $p=7$ (where $\Delta_{\mathrm{AT}} = 0$ yet $\chi = \chi_\ell = \mathrm{AT} = 3$).
  4. **Bit-XOR Parity & Strict Davenport-Drop Laws `[P][C]`:** Odd Syracuse iterates $x_t \bmod 2^r$ admit zero odd-cardinality XOR-zero subsets and obey $Z_L = 2^{L - \operatorname{rank}_{\mathbb{F}_2}} - 1$; step-differences $\Delta_t \bmod 2^r$ lie in a codimension-$1$ subgroup, dropping $\tau_{\mathrm{ZS}}(\Delta; \mathbb{F}_2^r) \le r < r + 1 = D(\mathbb{F}_2^r)$ unconditionally (`0` violations).
  5. **Chevalley–Warning Boundary Obstruction & Weighted Davenport Collapse `[P][C]`:** Chevalley–Warning certifies $p \mid N_{\mathrm{all}}$ on $832/832$ Fermat-indicator and $39/39$ Böhm–Sontag systems over $\mathbb{F}_p^K$, yet fails on $(\mathbb{F}_p^\times)^K$ in $26/26$ cases ($N_{\mathrm{BS}} \equiv (-1)^{K+1}(K-1) \pmod p$ for primitive-root $2$). Meanwhile $D_{W_q}(\mathbb{Z}/p\mathbb{Z})$ collapses from $p$ to $\{2, 3\}$ for all $5 \le p \le 97$ (and $D_{W_3}(\mathbb{Z}/307\mathbb{Z}) = 3$), with an exact Index-2 Law $D_W = 3$ and Mersenne bound $D_{\langle 2 \rangle}(\mathbb{Z}/(2^k-1)\mathbb{Z}) \ge k$.
  6. **Unit-Interval Four-Way Octave Identity `[P][C]`:** On every cycle and rational bridge, $G_{\mathrm{oct}}(C)$ is a unit-interval chordal graph satisfying $\omega(G_{\mathrm{oct}}) = \chi = \chi_\ell = \mathrm{AT}(G_{\mathrm{oct}}) = 1 + \max_i d_{D_{\mathrm{oct}}}^+(i)$ (`1,728` DSATUR checks, `0` errors).

---

## Pillar 1: Alon–Tarsi Orientation Polynomials & Choosability

### 1.1 Collatz Schreier Graphs $\mathcal{G}_p(q, d)$

On $\mathbb{Z}/p\mathbb{Z}$ ($p \nmid 2q$), the canonical maps $f_0(x) = x/2$ and $f_1(x) = (qx + d)/2$ define the loopless multidigraph $D_{\mathrm{Collatz}}^{\mathrm{full}}$ (removing self-loops at $0$ and $x^* = d(2-q)^{-1}$, leaving $m = 2(p-1)$ arcs with $d^+(v) = d^-(v) \le 2$) and its deduplicated simple orientation $D_{\mathrm{Collatz}}^{\mathrm{simp}}$. By the Alon–Tarsi Theorem (1992), $[\prod_v x_v^{d^+(v)}] \prod_{(u \to v) \in A(D)} (x_u - x_v) = EE(D) - EO(D) =: \Delta_{\mathrm{AT}}(D)$; whenever $\Delta_{\mathrm{AT}}(D) \neq 0$, the underlying simple graph satisfies $\chi_\ell(G) \le \mathrm{AT}(G) \le \max_v d^+(v) + 1 \le 3$.

**Theorem 1.1 (Affine Scaling Collapse on $\mathcal{G}_p(q, d)$) `[P]`:** *For every odd prime $p \nmid 2q$ and any $d_1, d_2 \not\equiv 0 \pmod p$, the map $\phi(x) = (d_2 d_1^{-1}) x \pmod p$ is a digraph isomorphism $D_{\mathrm{Collatz}}^{\mathrm{full}}(p, q, d_1) \xrightarrow{\sim} D_{\mathrm{Collatz}}^{\mathrm{full}}(p, q, d_2)$. Hence $\chi, \chi_\ell, \mathrm{AT}, EE, EO, \Delta_{\mathrm{AT}}$ are strictly invariant across all $d \not\equiv 0 \pmod p$.* (Verified with `0` violations across all $d \in \{1, \dots, p-1\}$ for $p \le 19$ and $4$ representatives at $p = 23$ `[C]`.)

| $p$ | Map Class ($p \nmid d$ unless noted) | $\chi$ | $\chi_\ell$ | $\mathrm{AT}$ | $D_{\mathrm{full}}$: $(m, EE, EO, \Delta_{\mathrm{AT}})$ | $D_{\mathrm{simp}}$: $(m, EE, EO, \Delta_{\mathrm{AT}})$ |
|---:|---|---:|---:|---:|---|---|
| 5 | `3x±1` (non-Abelian) | 2 | 2 | 2 | $(8,\; 12,\; 0,\; \mathbf{+12})$ | $(5,\; 2,\; 0,\; +2)$ |
| 5 | `3x±5` (**Abelian**, $5 \mid d$) | **4** | **4** | **4** | $(8,\; 8,\; 8,\; \mathbf{0})$ | $(6,\; 2,\; 2,\; 0)$ |
| 7 | `3x±1`, `3x±5` | 3 | 3 | 3 | $(12,\; 16,\; 14,\; \mathbf{+2})$ | $(10,\; 4,\; 4,\; \mathbf{0})$ |
| 7 | `5x+1` (non-Abelian involution) | 3 | 3 | 3 | $(12,\; 24,\; 24,\; \mathbf{0})$ | $(8,\; 2,\; 2,\; 0)$ |
| 11 | `3x±1`, `3x±5`, `5x+1` | 3 | 3 | 3 | $(20,\; 78,\; 94,\; \mathbf{-16})$ | $(18,\; 20,\; 24,\; -4)$ |
| 13 | `3x±1`, `3x±5` / `5x+1` | 3 / 3 | 3 / 3 | 3 / 3 | $(24,\; 228,202,\mathbf{+26})$ / $(24,\; 246,240,\mathbf{+6})$ | $(22,\; 56,51,+5)$ / $(22,\; 61,59,+2)$ |
| 17 | `3x±1`, `3x±5` / `5x+1` | 3 / 3 | 3 / 3 | 3 / 3 | $(32,\; 1280,1202,\mathbf{+78})$ / $(32,\; 1256,1222,\mathbf{+34})$ | $(30,\; 302,286,+16)$ / $(30,\; 324,315,+9)$ |
| 19 | `3x±1`, `3x±5` / `5x+1` | 3 / 3 | 3 / 3 | 3 / 3 | $(36,\; 3560,3578,\mathbf{-18})$ / $(36,\; 3018,3004,\mathbf{+14})$ | $(34,\; 889,894,-5)$ / $(34,\; 778,774,+4)$ |
| 23 | `3x±1`, `3x±5` / `5x+1` | 3 / 3 | 3 / 3 | 3 / 3 | $(44,\; 16208,16868,\mathbf{-660})$ / $(44,\; 16052,16032,\mathbf{+20})$ | $(42,\; 4052,4217,-165)$ / $(42,\; 3988,3980,+8)$ |

All layered-solver counts match `28` exact $2^m$ Eulerian enumerations and `18` direct graph-polynomial monomial extractions (`0` errors) `[C]`. Three structural findings emerge:
1. **Chromatically Forced Abelian Collapse `[P][C]`:** At $p = 5$, $5 \mid d$ fixes $0$ under both $f_0(x) = 3x$ ($4$-cycle) and $f_1(x) = -x$ (two diagonals), so $\mathcal{G}_5(3, 0) \cong K_1 \sqcup K_4$ with $\chi = \chi_\ell = \mathrm{AT} = 4$; hence every orientation with $\max d^+ \le 2$ must cancel to $\Delta_{\mathrm{AT}} = 0$.
2. **Non-Abelian Involution Certificate Blindness `[C]`:** At $p = 7$ for `5x+1`, $f_1(x) \equiv -x + 4 \pmod 7$ is an involution ($p \mid (q+2)$) and $D_{\mathrm{full}}$ cancels ($EE = EO = 24$), yet exhaustive search over all $2^8 = 256$ orientations of the underlying simple graph finds $76$ orientations certifying $\mathrm{AT}(\mathcal{G}_7(5, 1)) = \chi_\ell = \chi = 3$.
3. **Multidigraph Dominance `[C]`:** At $p = 7$ for `3x+d` ($7 \nmid d$), deduplicating the single parallel and antiparallel edge kills the Alon–Tarsi certificate ($D_{\mathrm{simp}}$ gives $EE = EO = 4$), whereas retaining the full canonical Collatz arcs gives $\Delta_{\mathrm{AT}}(D_{\mathrm{full}}) = +2 \neq 0$, certifying $\chi = \chi_\ell = \mathrm{AT} = 3$ directly. At $p=5$ ($5 \nmid d$), $\mathcal{G}_5(3, d)$ is $C_4$ with a pendant edge, hence $\chi = \chi_\ell = 2$ by Erdős–Rubin–Taylor `[P][C]`.

### 1.2 Mod-$2^k$ Transition Digraphs $Q_k^{\mathrm{trans}}$ and Augmented Syracuse Graphs $S_k \cup S_k^2$

**Theorem 1.2 (Lagarias–Terras de Bruijn Isomorphism) `[P]`:** *For every odd $q, d$ and $k \ge 2$, the parity-vector bijection $\Phi_{q,d}(x) = (T_{q,d}^j(x) \bmod 2)_{j=0}^{k-1} : \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0, 1\}^k$ conjugates the $2$-regular mod-$2^k$ Collatz transition digraph $Q_k^{\mathrm{trans}}(q, d)$ onto the loopless binary de Bruijn digraph $B(2, k) \setminus \{0^k \circlearrowleft, 1^k \circlearrowleft\}$.* Consequently, all five maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `3x-5`) share **identical** exact invariants `[C]`:
- $k=2$ ($n=4, m=6$): $EE=4, EO=2, \Delta_{\mathrm{AT}}=+2$, $\chi=\chi_\ell=\mathrm{AT}=3$;
- $k=3$ ($n=8, m=14$): $EE=24, EO=20, \Delta_{\mathrm{AT}}=+4$, $\chi=\chi_\ell=\mathrm{AT}=3$;
- $k=4$ ($n=16, m=30$): $EE=832, EO=818, \Delta_{\mathrm{AT}}=+14$, $\chi=\chi_\ell=\mathrm{AT}=3$.

**Theorem 1.3 (Mod-3 Cycle-Power Alon–Tarsi Dichotomy & Product Law) `[P]`:** *For any functional digraph $F$ on finite $V$, transient tree edges cannot enter any directed Eulerian subgraph of $F \cup F^2$, so $\Delta_{\mathrm{AT}}(F \cup F^2) = \prod_{C_L \in \mathrm{cyc}(F)} \Delta_{\mathrm{AT}}(C_L \cup C_L^2)$. For $L \ge 3$, every Eulerian subgraph of $C_L \cup C_L^2$ has constant cut-flow $f \in \{0, 1, 2, 3\}$; $f=0,3$ each contribute $+1$, while $f=1$ (and by complementation $f=2$) bijects with independent sets $I \subseteq C_L$ of edge count $L - |I|$, yielding*
$$\Delta_{\mathrm{AT}}(C_L \cup C_L^2) = 2 + 2(-1)^L I(C_L; -1) = 2 + 4(-1)^L \cos\!\left(\frac{L\pi}{3}\right) = \begin{cases} 6 & \text{if } 3 \mid L, \\ 0 & \text{if } 3 \nmid L. \end{cases}$$
*(Also $\Delta_{\mathrm{AT}} = 1$ for $L=1$, $2$ for $L=2$.)* Verified exactly for $L = 3..18$ and across full $S_k \cup S_k^2$ brute-force checks ($k=3,4$, `0` errors) `[C]`.

| Map | $k=3$ ($|V|=4$) | $k=4$ ($|V|=8$) | $k=5$ ($|V|=16$) | $k=6$ ($|V|=32$) | $k=7$ ($|V|=64$) | $k=8$ ($|V|=128$) |
|---|---|---|---|---|---|---|
| `3x+1` | $[1]\to 1$ | $[1]\to 1$ | $[1]\to 1$ | $[1]\to 1$ | $[1]\to 1$ | $[1]\to 1$ |
| `3x-1` | $[1,2]\to 2$ | $[1,2]\to 2$ | $[1,2]\to 2$ | $[1,2]\to 2$ | $[1,2,7]\to \mathbf{0}$ | $[1,2,7]\to \mathbf{0}$ |
| `3x+5` | $[1,1]\to 1$ | $[1,4,1]\to \mathbf{0}$ | $[1,6,1]\to 6$ | $[1,3,1,3]\to 36$ | $[1,3,1,3]\to 36$ | $[1,3,1,3]\to 36$ |
| `5x+1` | $[2,1]\to 2$ | $[2,2]\to 4$ | $[2,3,1]\to 12$ | $[2,3,3]\to 72$ | $[2,3,3,1]\to 72$ | $[2,3,3]\to 72$ |
| `3x-5` | $[1,1]\to 1$ | $[1,1]\to 1$ | $[1,1]\to 1$ | $[1,1,2]\to 2$ | $[1,1,2]\to 2$ | $[1,1,2]\to 2$ |

On odd residues mod $2^k$, `3x-1` suffers Alon–Tarsi cancellation at $k \ge 7$ solely because its $7$-cycle $\{17, 25, 37, 55, 41, 61, 91\}$ ($3 \nmid 7$) enters $[1, 2^k)$, while `3x+5` cancels at $k=4$ via a truncated $4$-cycle. This is a direct reflection of truncated small-integer cycle capture rather than modular separation `[R]`.

---

## Pillar 2: Zero-Sum Group Theory (Davenport, EGZ, and Bit-XOR)

We evaluate exact zero-sum stopping times $\tau_{\mathrm{ZS}}(x_0; G) \le D(G)$, exact Erdős–Ginzburg–Ziv stopping times $\tau_{\mathrm{EGZ}}(x_0; m) \le 2m - 1$, and zero-sum multiplicities $Z_L(G)$ on step-differences $\Delta_t = S(x_t) - x_t$ and valuations $v_t = v_2(q x_t + d)$ across `4,096` 56-bit Haar odd seeds (exact signed 256-bit arithmetic, zero overflow), `4,096` small odd seeds ($1..8191$), and all `2,048` odd mod-$2^{12}$ Syracuse orbits, for $G = \mathbb{Z}/m\mathbb{Z}$ ($m \in \{5, 7, 8, 9, 11, 12, 16\}$) and $G = (\mathbb{Z}/2\mathbb{Z})^r$ ($r \in \{3, 4, 5, 6\}$). Across all three regimes, `11,520` independent character-sum checks $Z_L(G) = \frac{1}{|G|} \sum_{\chi \in \widehat{G}} \prod_{t=0}^{L-1}(1 + \chi(a_t)) - 1$ match exact integer DP with max error $8.69 \times 10^{-13}$ (`0` integer errors) `[C]`.

**Theorem 2.1 (Negation Invariance on Haar Orbits) `[P]`:** *The involution $x \mapsto -x$ conjugates $S_{q, d}$ to $S_{q, -d}$, preserves Haar measure on $\mathbb{Z}_2^{\mathrm{odd}} \times \mathbb{Z}/m\mathbb{Z}$, fixes $v_t$ identically, and negates $\Delta_t \mapsto -\Delta_t$. Since negation is a group automorphism of every abelian group $G$, `3x+1` and `3x-1` (and `3x+5` and `3x-5`) have identical distributions of $\tau_{\mathrm{ZS}}$, $\tau_{\mathrm{EGZ}}$, and $Z_L$ on Haar orbits.*

**Theorem 2.2 (Bit-XOR Odd-Parity & Strict Step-Difference Davenport-Drop Laws) `[P]`:** *In $G = (\mathbb{Z}/2\mathbb{Z})^r$ ($D(G) = r + 1$ by Olson's theorem):*
1. *Every odd iterate $x_t \bmod 2^r$ lies in the affine hyperplane $H_1 = \{u : u_0 = 1\}$; hence ZERO odd-cardinality subsets can XOR to $0$, $\tau_{\mathrm{ZS}}(x; \mathbb{F}_2^r) \in [2, r+1]$, and $Z_L = 2^{L - \operatorname{rank}_{\mathbb{F}_2}(x_0, \dots, x_{L-1})} - 1$.*
2. *Every odd-to-odd step-difference $\Delta_t = S(x_t) - x_t$ is even ($\Delta_t \in H_0 \cong (\mathbb{Z}/2\mathbb{Z})^{r-1}$), forcing the strict Davenport drop $\tau_{\mathrm{ZS}}(\Delta; \mathbb{F}_2^r) \le r < D(\mathbb{F}_2^r)$ unconditionally.*
(Verified with `0` odd-cardinality violations and `0` Davenport-drop violations across $51{,}200$ orbits `[C]`.)

**Theorem 2.3 (Exact Modular Resonance Bias for $\mathbb{P}(\Delta_t \equiv 0 \pmod 5)$) `[P]`:** *Under i.i.d. $v_t \sim \operatorname{Geom}(1/2)$ and Haar $x_0$:*
- *For $q = 3, 5 \nmid d$ (`3x±1`), $2^{v_t} \equiv 3 \pmod 5$ (probability $2/15$) forbids $\Delta_t \equiv 0$, yielding $\mathbb{P}(\Delta_t \equiv 0) = \frac{13}{15}\cdot\frac{1}{5} = \frac{13}{75} = 0.1733$ (observed: `0.1704`, `0.1696`) `[C]`;*
- *For $q = 3, 5 \mid d$ (`3x±5`), $2^{v_t} \equiv 3 \pmod 5$ forces $\Delta_t \equiv 0$, yielding $\frac{2}{15} + \frac{13}{75} = \frac{23}{75} = 0.3067$ (observed: `0.3078`, `0.3088`) `[C]`;*
- *For $q = 5, 5 \nmid d$ (`5x+1`), $x_t \equiv 2^{-v_{t-1}} \pmod 5$ for $t \ge 1$, giving collision rate $\sum_{r=0}^3 p_r^2 = \frac{8^2+4^2+2^2+1^2}{15^2} = \frac{17}{45}$ ($t \ge 1$) and $t=0..7$ average $\frac{1}{8}(\frac{1}{5} + 7\cdot\frac{17}{45}) = \frac{16}{45} = 0.3556$ (observed: `0.3556`) `[C]`.*

| Regime & Observable | Group | `3x+1` Mean | `3x-1` Welch $z$ | `3x+5` Welch $z$ | `5x+1` Welch $z$ | `3x-5` Welch $z$ | Mechanism |
|---|---|---:|---:|---:|---:|---:|---|
| Haar $\Delta_t$ ($\tau_{\mathrm{ZS}} / \tau_{\mathrm{EGZ}}$) | $\mathbb{Z}/5\mathbb{Z}$ | `2.32 / 6.33` | `+0.96 / -0.20` | `-9.66 / -22.91` | `-3.58 / -14.60` | `-9.91 / -22.30` | $5 \mid d$ & $5 \mid q$ resonance `[P]` |
| Haar $\Delta_t$ ($\tau_{\mathrm{ZS}} / \tau_{\mathrm{EGZ}}$) | $\mathbb{Z}/9\mathbb{Z}$ | `2.90 / 10.24` | `-0.03 / -1.00` | `+0.03 / -0.97` | `+24.44 / +14.10` | `+0.26 / -1.83` | $3 \mid q$ vs $3 \nmid q$ `[P]` |
| Haar $\Delta_t$ ($\tau_{\mathrm{ZS}} / \tau_{\mathrm{EGZ}}$) | $\mathbb{Z}/12\mathbb{Z}$ | `2.49 / 12.93` | `-1.01 / -0.58` | `-1.78 / +0.13` | `+34.00 / +19.26` | `-0.10 / +0.94` | $3 \mid q$ vs $3 \nmid q$ `[P]` |
| Haar $\Delta_t$ ($\tau_{\mathrm{ZS}} / \tau_{\mathrm{EGZ}}$) | $\mathbb{Z}/16\mathbb{Z}$ | `3.06 / 16.97` | `+0.82 / +0.34` | `+0.14 / +1.00` | `-1.47 / +2.38` | `+0.31 / +0.78` | Gate-0 Null `[R]` |
| Haar $v_t$ ($\tau_{\mathrm{ZS}} / \tau_{\mathrm{EGZ}}$) | $\mathbb{Z}/16\mathbb{Z}$ | `8.51 / 19.17` | `+0.10 / +0.94` | `-1.34 / -1.44` | `-0.11 / -0.53` | `-0.31 / -1.24` | i.i.d. $\operatorname{Geom}(1/2)$ Null `[R]` |
| Haar Bit-XOR ($\tau_x / \tau_\Delta$) | $(\mathbb{Z}/2\mathbb{Z})^3$ | `3.18 / 2.19` | `+1.02 / +0.52` | `+0.75 / +0.38` | `+0.45 / -0.66` | `+0.77 / -0.33` | Strict drop $\tau_\Delta \le 3$ `[P]` |
| Haar Bit-XOR ($\tau_x / \tau_\Delta$) | $(\mathbb{Z}/2\mathbb{Z})^4$ | `4.02 / 3.00` | `+0.83 / -1.41` | `+0.07 / -0.44` | `-0.88 / -0.16` | `-0.07 / -1.59` | Strict drop $\tau_\Delta \le 4$ `[P]` |
| Haar Bit-XOR ($\tau_x / \tau_\Delta$) | $(\mathbb{Z}/2\mathbb{Z})^5$ | `4.89 / 3.83` | `+1.36 / -0.02` | `+0.84 / +0.48` | `+0.06 / +0.22` | `-0.71 / -1.64` | Strict drop $\tau_\Delta \le 5$ `[P]` |
| Haar Bit-XOR ($\tau_x / \tau_\Delta$) | $(\mathbb{Z}/2\mathbb{Z})^6$ | `5.76 / 4.70` | `+2.86 / +2.00` | `+1.38 / +1.24` | `+1.09 / +1.39` | `-0.11 / +0.13` | Strict drop $\tau_\Delta \le 6$ `[P]` |
| Small-seed $v_t$ ($\tau_{\mathrm{EGZ}}$) | $\mathbb{Z}/16\mathbb{Z}$ | `19.70` | `-12.54` | `-9.17` | `-9.68` | `-3.88` | Trivial fixed point $v_t \equiv 2$ `[R]` |
| Mod-$2^{12}$ $v_t$ ($\tau_{\mathrm{EGZ}}$) | $\mathbb{Z}/16\mathbb{Z}$ | `20.15` | `-7.52` | `-6.70` | `-12.10` | `-9.42` | Truncated mod-$2^{12}$ cycle `[R]` |

On 56-bit Haar orbits, **every single `3x-1` vs `3x+1` test across all 7 cyclic moduli and all 4 XOR ranks has $|z| < 3$** `[R]`. The mean Bit-XOR stopping time tracks $\tau_x - \tau_\Delta \approx 1.00$ across $r = 3, 4, 5, 6$ (`3.18 vs 2.19`, `4.02 vs 3.00`, `4.89 vs 3.83`, `5.76 vs 4.70`), matching the exact codimension-$1$ subgroup drop of Theorem 2.2 `[C]`. Meanwhile, the large small-seed (`z = -12.54`) and mod-$2^{12}$ (`z = -7.52`) EGZ shifts at $m=16$ vanish completely on Haar seeds (`z = +0.94`), confirming they are pure capture artifacts of the `1 -> 1` ($v_t = 2$) tail `[R]`.

---

## Pillar 3: Chevalley–Warning $p$-Divisibility & Weighted Davenport Constants

### 3.1 Exact Chevalley–Warning Certification & Torus Non-Divisibility

For any Collatz geometric alphabet $w_j = q^{n-1-j} 2^{A_j} \bmod p$ ($n \ge p$), the Fermat-indicator polynomial $F(\mathbf{y}) = \sum_{j=0}^{n-1} w_j y_j^{p-1} = 0$ over $\mathbb{F}_p^n$ has total degree $p - 1 < n$, so Chevalley–Warning guarantees $N(F=0) = \sum_{I \text{ ZS}} (p-1)^{|I|} \equiv \sum_{I \text{ ZS}} (-1)^{|I|} \equiv 0 \pmod p$ `[P]`. Across `832` instances ($p \in \{5, 7, 11, 13, 17, 19, 23\}$, $q \in \{3, 5\}$, $n \in \{p, p+1\}$), exact `__int128` DP (with `34` direct brute-force cross-checks) certifies `832/832` $p$-divisibility hits (`0` failures) `[C]`.

Writing $2^{A_j} = y_j^r \in \langle 2 \rangle \le \mathbb{F}_p^\times$ where $r = (p-1)/\operatorname{ord}_p(2)$ transforms the Böhm–Sontag cycle congruence into the diagonal $r$-th power equation $P_{q, K}(\mathbf{y}) = \sum_{j=0}^{K-1} q^{K-1-j} y_j^r = 0$. Across $p \in \{5, 7, 11, 13, 17, 19, 23\}$ and $q \in \{3, 5\}$, all `26/26` single-equation systems ($K \in \{r+1, r+2\}$) and `13/13` two-equation systems ($\{P_{q,K}=0, \sum y_j^r = 0\}$ at $K = 2r+1$) satisfy $p \mid N_{\mathrm{all}}$ and Warning's lower bound $N_{\mathrm{all}} \ge p^{K-r}$ (`0` failures) `[C]`.

**Theorem 3.1 (Chevalley–Warning Torus Obstruction) `[P]`:** *Chevalley–Warning's $p$-divisibility relies essentially on the boundary zero locus $\bigcup_j \{y_j = 0\}$ and fails on the genuine Böhm–Sontag torus $(\mathbb{F}_p^\times)^K$. Specifically, when $2$ is a primitive root mod $p$ ($r = 1$), the exact number of nonzero solutions $N_{\mathrm{BS}}(p, K)$ satisfies*
$$N_{\mathrm{BS}}(p, K) = \frac{(p-1)^K + (-1)^K(p-1)}{p} \equiv (-1)^{K+1}(K - 1) \pmod p,$$
*which is nonzero mod $p$ whenever $p \nmid (K - 1)$.* Indeed, across all `26/26` certified instances ($K \in \{r+1, r+2\}$), **$p \nmid N_{\mathrm{BS}}$ in `26/26` cases** (`100%` non-divisibility on the nonzero torus!) `[C]`:

| Prime $p$ | $\operatorname{ord}_p(2)$ | Deg $r$ | $K = r+1$ | $N_{\mathrm{all}} \bmod p$ ($q=3, 5$) | $N_{\mathrm{BS}} \bmod p$ ($q=3$ / $q=5$) | Warning $N_{\mathrm{all}} \ge p^{K-r}$ | $2$-eq ($K=2r+1$) $p \mid N_2$ |
|---:|---:|---:|---:|---:|---|---|---|
| 5 | 4 | 1 | 2 | `0` (`q=3`) | `4` / — | YES (`0` fails) | YES ($K=3$) |
| 7 | 3 | 2 | 3 | `0` / `0` | `3` / `3` | YES (`0` fails) | YES ($K=5$) |
| 11, 13, 19 | $p-1$ | 1 | 2 | `0` / `0` | $p-1$ / $p-1$ | YES (`0` fails) | YES ($K=3$) |
| 17 | 8 | 2 | 3 | `0` / `0` | `15` / `15` | YES (`0` fails) | YES ($K=5$) |
| 23 | 11 | 2 | 3 | `0` / `0` | `20` / `9` | YES (`0` fails) | YES ($K=5$) |

### 3.2 Exact Subgroup-Weighted Davenport Constants $D_{W_q}(\mathbb{Z}/p\mathbb{Z})$

For any multiplicative subgroup $W \le \mathbb{F}_p^\times$ of order $m$ and index $e = (p-1)/m$, every zero-free $W$-weighted sumset is a union of $W$-cosets that strictly grows upon appending any element (since $R + cW = R \implies 0 \in R$), yielding an exact longest-path DAG algorithm over at most $2^e$ states `[P]`.

**Theorem 3.2 (Exact Index-2 Weighted Davenport Law) `[P]`:** *For every odd prime $p \ge 7$ and every index-$2$ subgroup $W \le \mathbb{F}_p^\times$ ($W = \mathrm{QR}_p$), $D_W(\mathbb{Z}/p\mathbb{Z}) = 3$.* *Proof:* If $-1 \in W$ ($p \equiv 1 \pmod 4$), $(1, g)$ ($g \notin W$) avoids $0$ while any $3$ nonzero elements share a coset by pigeonhole ($a + (-a) = 0$). If $-1 \notin W$ ($p \equiv 3 \pmod 4$), $(1, 1)$ avoids $0$ since $0 \notin W + W$; for any $3$ nonzero elements, either two occupy opposite cosets $\pm W$ or all three share one coset, where Cauchy–Davenport gives $|W+W+W| \ge \min(p, \frac{3p-7}{2}) = p$ for $p \ge 7$. $\square$

**Theorem 3.3 (Mersenne Binary-Weight Lower Bound) `[P]`:** *For every Mersenne prime $p = 2^k - 1$, $D_{\langle 2 \rangle}(\mathbb{Z}/p\mathbb{Z}) \ge k$, witnessed by $(1, \dots, 1)$ of length $k - 1$, since cyclic binary carries modulo $2^k - 1$ never increase cyclic Hamming weight and $0 \equiv 2^k - 1$ requires weight $k$.*

| Prime $p$ | $\operatorname{ord}_p(2)$ | $\langle 2 \rangle$: $(m, e, D_{\langle 2 \rangle})$ | $W_3 = \langle 2, 3 \rangle$: $(m, e, D_{W_3})$ | $W_5 = \langle 2, 5 \rangle$: $(m, e, D_{W_5})$ | Extremal $\langle 2 \rangle$-Witness |
|---:|---:|---|---|---|---|
| 5, 11, 13, 19, 29 | $p-1$ | $(p-1,\; 1,\; \mathbf{2})$ | $(p-1,\; 1,\; \mathbf{2})$ | $(p-1,\; 1,\; \mathbf{2})$ | `[1]` |
| 7 | 3 | $(3,\; 2,\; \mathbf{3})$ | $(6,\; 1,\; \mathbf{2})$ | $(6,\; 1,\; \mathbf{2})$ | `[1, 1]` (Mersenne $k=3$) |
| 17 | 8 | $(8,\; 2,\; \mathbf{3})$ | $(16,\; 1,\; \mathbf{2})$ | $(16,\; 1,\; \mathbf{2})$ | `[1, 3]` |
| 23, 47, 97 | $(p-1)/2$ | $(\frac{p-1}{2},\; 2,\; \mathbf{3})$ | $(\frac{p-1}{2},\; 2,\; \mathbf{3})$ | $(p-1,\; 1,\; \mathbf{2})$ | `[1, 1]` / `[1, 1]` / `[1, 5]` |
| 31 | 5 | $(5,\; 6,\; \mathbf{5})$ | $(30,\; 1,\; \mathbf{2})$ | $(15,\; 2,\; \mathbf{3})$ | `[1, 1, 1, 1]` (Mersenne $k=5$) |
| 41 | 20 | $(20,\; 2,\; \mathbf{3})$ | $(40,\; 1,\; \mathbf{2})$ | $(20,\; 2,\; \mathbf{3})$ | `[1, 3]` |
| 43 | 14 | $(14,\; 3,\; \mathbf{3})$ | $(42,\; 1,\; \mathbf{2})$ | $(42,\; 1,\; \mathbf{2})$ | `[1, 3]` (Weil collapse $< e+1$) |
| 71 | 35 | $(35,\; 2,\; \mathbf{3})$ | $(35,\; 2,\; \mathbf{3})$ | $(35,\; 2,\; \mathbf{3})$ | `[1, 1]` |
| 73 | 9 | $(9,\; 8,\; \mathbf{4})$ | $(36,\; 2,\; \mathbf{3})$ | $(72,\; 1,\; \mathbf{2})$ | `[1, 1, 3]` |
| 89 | 11 | $(11,\; 8,\; \mathbf{4})$ | $(88,\; 1,\; \mathbf{2})$ | $(44,\; 2,\; \mathbf{3})$ | `[1, 1, 1]` |
| 251 / 307 (scan $\le 311$) | — | — | $(250,1,\mathbf{2})$ / $(102,3,\mathbf{3})$ | $(50,5,\mathbf{3})$ / $(306,1,\mathbf{2})$ | Strict Weil collapse $D < e+1$ |

Across all $23$ primes $5 \le p \le 97$ (plus scan to $p \le 311$), $D_{W_3}(\mathbb{Z}/p\mathbb{Z}) \in \{2, 3\}$ always (`18/18` index-2 checks passed, `0` errors) `[C]`. Because $W_q = \langle 2, q \rangle$ is independent of $d$, `3x+1`, `3x-1`, `3x+5`, and `3x-5` have identical $D_{W_3}(\mathbb{Z}/p\mathbb{Z})$ at every prime `[P]`.

---

## Pillar 4: Real-Cycle Alon–Tarsi, Choosability & Zero-Sum Atlas

Enumerating all primitive positive odd cycles of `3x+d` (odd $|d| \le 255$, $\gcd(C, 6|d|) = 1$, verified identical at search limits $2 \times 10^5$ and $5 \times 10^5$) plus the three positive `5x+1` cycles yields **$339$ canonical cycles** ($336$ for `3x+d`, $3$ for `5x+1`; $\max K = 89, \max S = 162$), all satisfying the exact 256-bit Böhm–Sontag identity $B_i(\mathbf{v}) |d| = x_i |2^S - q^K|$ (`339/339`, `0` errors) `[C]`.

**Lemma 4.1 (Negative-$d$ Minimum Bound) `[P]`:** *No positive cycle of $3x - |d|$ ($d < 0$) can satisfy $x_{\min} < |d|$, because $x_1 = (3x_{\min} - |d|)/2^{v_0} \le (3x_{\min} - |d|)/2 < x_{\min}$, contradicting minimality.* This partitions the atlas cleanly into **Stratum A** ($x_{\min} < |d|$, all $d>0$, $n = 171$) and **Stratum B** ($x_{\min} \ge |d|$, $n = 168$: **B1** $d>0, n=74$; **B2** $d<0, n=94$).

**Theorem 4.2 (Four-Way Unit-Interval Chordal Identity for $G_{\mathrm{oct}}$) `[P]`:** *Under $t_i = \log_2 B_i$, the octave proximity graph $G_{\mathrm{oct}}(C)$ ($|t_i - t_j| \le 1$) is a unit-interval (hence chordal and perfect) graph, and the acyclic orientation $D_{\mathrm{oct}}$ ($B_i < B_j \le 2 B_i$, breaking ties by $i < j$) has $\Delta_{\mathrm{AT}}(D_{\mathrm{oct}}) = 1$ and forms a perfect elimination ordering whose out-neighborhoods are cliques. Hence for every cycle and rational bridge:*
$$\omega(G_{\mathrm{oct}}) = \chi(G_{\mathrm{oct}}) = \chi_\ell(G_{\mathrm{oct}}) = \mathrm{AT}(G_{\mathrm{oct}}) = 1 + \max_i d_{D_{\mathrm{oct}}}^+(i).$$
Verified independently by `1,728` exact DSATUR chromatic computations across all $K \le 24$ cycles and matched bridges (`0` errors) `[C]`. For $D_2(C) = C_K \cup C_K^{(2)}$ ($K \ge 3$), Theorem 1.3 gives $\Delta_{\mathrm{AT}} = 6$ for $112/316$ cycles ($3 \mid K$) and $0$ for $204/316$ ($3 \nmid K$), identically on bridges `[P][C]`. For the cyclic-chord digraph $D_{\mathrm{cyc+oct}}$ ($3 \le K \le 10$, $n = 158$ real vs $790$ bridges), exact branch-and-bound yields vanishing rate $60.1\%$ (real) vs $57.1\%$ (bridge).

| Observable | ALL ($n=339$): Real / Br ($z_W / z_P$) | Stratum A ($x_{\min} < |d|$, $n=171$): ($z_W / z_P$) | Stratum B ($x_{\min} \ge |d|$, $n=168$): ($z_W / z_P$) | Stratum B2 ($d < 0$, $n=94$): ($z_W / z_P$) | Status |
|---|---|---|---|---|---|
| $\mathrm{AT}(G_{\mathrm{oct}})/K = \omega/K$ | `0.5252 / 0.5341` (`-0.73 / -1.18`) | `-0.95 / -1.55` | `-0.15 / -0.23` | `+0.26 / +0.38` | Null `[R]` |
| $\mathrm{EdgeDens}(G_{\mathrm{oct}})$ | `0.4578 / 0.4680` (`-0.71 / -1.08`) | `-1.35 / -1.56` | `+0.01 / +0.01` | `+0.31 / +0.41` | Null `[R]` |
| $\mathrm{Vanish}(D_{\mathrm{cyc+oct}})$ ($K \le 10$) | `0.6013 / 0.5709` (`+0.71 / +0.86`) | `+0.45 / +0.66` | `+0.56 / +0.59` | `+0.06 / +0.06` | Null `[R]` |
| $\log_2(1 + |\Delta_{\mathrm{AT}}(D_{\mathrm{cyc+oct}})|)$ | `0.4780 / 0.5072` (`-0.54 / -0.65`) | `-0.32 / -0.47` | `-0.44 / -0.46` | `-0.01 / -0.01` | Null `[R]` |
| $Z_{\mathrm{val}}(m=3, 4, 5, 7)$ (max $|z|$) | all diffs $\le 0.0017$ (`|z_W|<=0.40, |z_P|<=0.98`) | `|z_P| <= 0.92` | `|z_P| <= 0.43` | `|z_P| <= 0.49` | Null `[R]` |
| $Z_{\mathrm{BS}}(p=5)$ | `0.1992 / 0.1910` (`+2.29 / +2.88`) | `+1.05 / +1.19` | `+2.62 / +4.09` | `+2.68 / +3.30` | Integrality echo `[R]` |
| $Z_{\mathrm{BS}}(p=7, 11, 13)$ | `(-0.17,-2.23,+1.30)` / `(-0.22,-2.63,+1.75)` | `|z_P| <= 1.58` | `(-1.43,-3.46,+2.36)` | `(-1.47,-2.69,+2.55)` | Weak / mixed `[R]` |
| $\mathbf{1}[5 \mid B(\mathbf{v})]$ (unstratified) | `0.3392 / 0.1817` (`+5.76 / +5.95`) | `+3.98 / +4.03` | `+4.18 / +4.42` | `+2.11 / +2.25` | **Forced below** `[P]` |
| $\mathbf{1}[7, 11, 13 \mid B(\mathbf{v})]$ (unstratified) | `z_P = +3.52, +3.21, +2.94` | `+2.42, +2.66, +3.00` | `+2.56, +1.84, +0.92` | `+0.34, +1.55, -0.54` | **Forced below** `[P]` |

In Stratum B1 ($x_{\min} \ge |d|$ and $d > 0$, $n = 74$, including all three `5x+1` cycles $(1,3)$, $(13,33,83)$, $(17,43,27)$), all structural invariants likewise collapse to null: $\mathrm{AT}(G_{\mathrm{oct}})/K$ (`0.5502` vs `0.5643`, $z_W = -0.57, z_P = -0.92$), $\mathrm{EdgeDens}(G_{\mathrm{oct}})$ ($z_W = -0.34, z_P = -0.48$), $\mathrm{Vanish}(D_{\mathrm{cyc+oct}})$ ($n=42$, `0.6429` vs `0.5810`, $z_W = +0.76, z_P = +0.78$), and $Z_{\mathrm{val}}(m)$ ($|z_P| \le 0.71$), while $\mathbf{1}[5 \mid B(\mathbf{v})]$ (`z_P = +4.11`) and $\mathbf{1}[7 \mid B(\mathbf{v})]$ (`z_P = +3.33`) are driven entirely by forced integrality `[C]`.

**Forced vs. Unforced Integrality Decomposition `[P][C]`:** Because every integer cycle satisfies $v_p(x_0) + v_p(2^S - q^K) = v_p(d) + v_p(B(\mathbf{v}))$, conditioning on $p \mid (2^S - q^K) \wedge p \nmid d$ (**FORCED**) vs. its complement (**UNFORCED**) completely accounts for the entire Böhm–Sontag divisibility signal:

| Prime $p$ | FORCED $\mathbf{1}[p \mid B(\mathbf{v})]$: Real / Br ($z_P$, $n$) | UNFORCED $\mathbf{1}[p \mid B(\mathbf{v})]$: Real / Br ($z_P$, $n$) | UNFORCED $Z_{\mathrm{BS}}(p)$: Real / Br ($z_W / z_P$) |
|---:|---|---|---|
| 5 | `1.0000 / 0.2065` (`+34.81`, $n=62$) | `0.1913 / 0.1762` (`+0.61`, $n=277$) | `0.1969 / 0.1898` (`+1.70 / +2.24`) |
| 7 | `1.0000 / 0.1929` (`+32.64`, $n=56$) | `0.0919 / 0.1498` (`-2.99`, $n=283$) | `0.1257 / 0.1295` (`-1.12 / -1.41`) |
| 11 | `1.0000 / 0.0786` (`+43.79`, $n=28$) | `0.0772 / 0.0868` (`-0.57`, $n=311$) | `0.0730 / 0.0788` (`-2.30 / -2.71`) |
| 13 | `1.0000 / 0.0353` (`+52.17`, $n=17$) | `0.0870 / 0.0783` (`+0.53`, $n=322$) | `0.0698 / 0.0669` (`+1.33 / +1.79`) |

On the unforced stratum, `1[p | B(v)]` collapses to $|z_P| \le 0.61$ for $p \in \{5, 11, 13\}$ (while $p=7$ dips to $z_P = -2.99$ via anti-divisibility when $v_7(2^S - q^K) = v_7(d) \ge 1$ and $\gcd(C, 6|d|) = 1$ forces $v_7(x_0) = v_7(B) = 0$) `[P][C]`, and unforced $Z_{\mathrm{BS}}(p)$ shows $|z_W| \le 2.30, |z_P| \le 2.71$ throughout `[R]`.

---

## Refutation Ledger & Conclusion

1. **Refuted (`[R]`):** *Canonical Alon–Tarsi non-vanishing on $\mathcal{G}_p(q, d)$ or $Q_k^{\mathrm{trans}}(q, d)$ distinguishes `3x+1` from cycling maps.* Refuted by Theorem 1.1 (exact affine isomorphism across $d \not\equiv 0 \pmod p$) and Theorem 1.2 (universal Lagarias–Terras isomorphism to $B(2, k)$).
2. **Refuted (`[R]`):** *Davenport / EGZ / bit-XOR stopping times separate `3x+1` from `3x-1` on Haar orbits.* Refuted by Theorem 2.1 (exact negation invariance; all $|z| < 3$ on 56-bit Haar seeds).
3. **Refuted (`[R]`):** *Chevalley–Warning yields $p$-divisibility on nonzero Böhm–Sontag cycle tuples $(\mathbb{F}_p^\times)^K$, or weighted Davenport constants $D_{W_q}$ resist zero-sum collapse.* Refuted by Theorem 3.1 (`26/26` non-divisibility on $(\mathbb{F}_p^\times)^K$) and Theorems 3.2–3.3 ($D_{W_3} \in \{2, 3\}$ for all $5 \le p \le 97$ and $p = 307$, independent of $d$).
4. **Refuted (`[R]`):** *Alon–Tarsi invariants on $D_2(C)$, $G_{\mathrm{oct}}(C)$, $D_{\mathrm{cyc+oct}}(C)$ or zero-sum densities $Z_{\mathrm{val}}, Z_{\mathrm{BS}}$ separate real cycles from matched $(K, S)$ rational bridges.* Refuted across all $339$ cycles and strata ($|z| \le 1.56$ on all graph/valuation metrics; Böhm–Sontag divisibility reduces $100\%$ to tautological $p$-adic cycle integrality).

### Open Structural Questions `[H]`

1. **Non-Vanishing of Canonical `3x+1` Schreier Orientation `[H]`:** For all primes $p \in \{5, 7, 11, 13, 17, 19, 23\}$ and $p \nmid d$, $\Delta_{\mathrm{AT}}(D_{\mathrm{Collatz}}^{\mathrm{full}}(p, 3, d)) \in \{+12, +2, -16, +26, +78, -18, -660\}$ is strictly nonzero (unlike `5x+1` at $p = 7$, where $p \mid (q+2)$ forces $f_1$ to be an involution). Does $\Delta_{\mathrm{AT}}(D_{\mathrm{Collatz}}^{\mathrm{full}}(p, 3, 1)) \neq 0$ hold for every prime $p \ge 5$, certifying $\mathrm{AT}(\mathcal{G}_p(3, 1)) \le 3$ uniformly from its own Collatz arrows?
2. **Exact de Bruijn Signed Eulerian Sequence `[H]`:** The universal mod-$2^k$ transition values $\Delta_{\mathrm{AT}}(B(2, k) \setminus \{\text{loops}\}) = 2, 4, 14$ ($k = 2, 3, 4$) remain strictly positive and even. Determining whether $\Delta_{\mathrm{AT}}(B(2, k) \setminus \{\text{loops}\}) \neq 0$ for all $k \ge 2$ would uniformly certify $\mathrm{AT}(Q_k^{\mathrm{trans}}(q, d)) = 3$ for every odd $(q, d)$ and every $k \ge 2$.
3. **Uniform Boundedness of $D_{W_3}(\mathbb{Z}/p\mathbb{Z})$ `[H]`:** Does $D_{\langle 2, 3 \rangle}(\mathbb{Z}/p\mathbb{Z}) \le 3$ hold for all primes $p \ge 5$, or do high-index primes where $\langle 2, 3 \rangle$ is sparse (such as primes with $|\langle 2, 3 \rangle| < \sqrt{p}$) force $D_{W_3} \ge 4$?

---

# Multi-Type Galton–Watson Branching Processes, Molloy–Reed Percolation, & Flajolet–Odlyzko Functional-Graph Scaling on Collatz Trees and Modular Graphs

## Executive Summary & Gate-0 Verdict

**Gate-0 Verdict: NEGATIVE (ELIMINATED as an arithmetic cycle-obstruction invariant).** `[R]`

We perform an exact, residual-certified branching-process, configuration-model percolation, and random functional-graph investigation of Collatz and generalized affine Syracuse dynamics $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ across the 5-map control gauntlet (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `3x-5`) and the complete canonical atlas of `339` primitive positive real cycles (`336` for $3x+d$ with odd $|d| \le 255$, $\gcd(C, 6|d|)=1$, $\max K=89, \max S=162$, plus `3` for $5x+1$) matched `5x` against `1,695` uniform primitive $(K, S)$ rational bridges (extended-precision Steiner log-sum-exp certified to max error `3.55e-15`). All backward-tree counts use overflow-free exact 128-bit integer arithmetic (`__uint128_t`), while all Perron–Frobenius eigenvalues, Galton–Watson generating-function fixed points, and Molloy–Reed configuration-model fixed points are certified to residual `< 1e-13`. `[C]`

Across all four pillars, **no Galton–Watson Perron–Frobenius growth rate, multi-type extinction probability, Kesten–Stigum or Biggins martingale limit, Molloy–Reed giant-component parameter, configuration-model bond-percolation curve, Flajolet–Odlyzko/Arney–Bender functional-graph scaling law, or Cartesian excursion-tree invariant separates $3x+1$ from cycling $3x+d$ controls outside finite windows already containing an explicit real cycle, nor separates real integer cycles from matched $(K, S)$ rational bridges in the asymptotic non-trivial regime $x_{\min} \ge |d|$.** `[R]` Conversely, the study proves **seven exact structural laws**:
1. Rank-1 valuation-capped multi-type GW criticality $\rho_V(q) = V/q$ ($V_c(3)=3$ vs $V_c(5)=5$) coupled with an exact **Mod-$q^2$ Sibling Anti-Correlation Extinction Theorem** refuting naive i.i.d. Galton–Watson extinction (`0/2000` extinctions at $q=3,V\ge 4$ and $q=5,V=8$; exact $q_*^{\mathrm{anti}}=1/3$ vs i.i.d. `3/8` at $q=5,V=6$); `[P][R]`
2. A universal quadratic Perron–Frobenius law $\rho_{\mathrm{unacc}}(q) = (1+\sqrt{1+4/q})/2$ for unaccelerated backward trees; `[P]`
3. The exact Biggins BRW $s=1$ martingale transition at $q_c = 4$ ($\mu_{\mathrm{spine}}(q)=\ln(4/q)$: $L^p$-uniform integrability for $p\in(1,2)$ at $q=3$ vs $W_\infty=0$ a.s. at $q=5$); `[P]`
4. Exact closed-form Molloy–Reed supercriticality of $\mathcal{T}_N^{(3,d)}$ ($Q_{\mathrm{MR}}(3) = +19/36 > 0, S_{\mathrm{MR}}^{(\infty)} = 0.590939$ despite $\bar{k}=5/3 < 2$) vs subcriticality of $\mathcal{T}_N^{(5,d)}$ ($Q_{\mathrm{MR}}(5) = -23/120 < 0$); `[P]`
5. **Directed-Flow Shattering** of Molloy–Reed supercriticality in shifted multiplicative windows $[X, cX]$ ($Q_{\mathrm{MR}}=+0.1613, S_{\mathrm{MR}}=0.3633$ yet $S_{\mathrm{obs}}=0.0034\text{--}0.0041$, `89x` below $S_{\mathrm{MR}}$); `[P][C]`
6. Exact stride-$q$ Arney–Bender in-degree variance $\sigma^2(T_p^{(q,d)}) = (q+1)/(2q)$ (`2/3` vs `3/5`) and exact resolution of the apparent $z = -62.28$ mod-$p$ collapse via embedded archimedean sinks (evaporating to $z=+0.18$ upon sink removal); `[P][R]`
7. Exact off-cycle $V=6$ branching constancy $(W_1, W_2, W_3) = (1, 3/4, 3/4)$ (`163/163` certified) and strong Biggins harmonic basin prediction across `298` coexisting multi-cycle basins (Spearman $\rho = +0.8146$). `[P][C]`

---

## 1. Pillar 1 — Multi-Type Galton–Watson Branching, Sibling Anti-Correlation, & Biggins BRW Martingales

Let $q \in \{3, 5\}$ be an odd prime ($2$ is a primitive root mod $q$) and $d$ odd with $\gcd(q, d)=1$. Under the inverse Syracuse map $x = (2^v y - d)/q$ with bounded valuation $1 \le v \le V$, any odd $y \equiv 0 \pmod q$ is a **dead leaf** ($k_V(0)=0$), while each nonzero residue $r \in \{1,\dots,q-1\}$ emits $k_V(r) = \#\{1 \le v \le V : 2^v r \equiv d \pmod q\}$ preimages. Writing $V = a(q-1) + r_0$ ($0 \le r_0 < q-1$), exactly $r_0$ nonzero classes emit $a+1$ children and $q-1-r_0$ emit $a$, giving $\sum_{r=0}^{q-1} k_V(r) = V$.

**Theorem 1.1 (Valuation-Capped Multi-Type GW Matrix & Mod-$q^2$ Sibling Anti-Correlation Extinction Theorem).** `[P]`
1. *Mean Matrix & Critical Threshold:* Writing $y = y_0 + q y_1 \pmod{q^2}$, each valid child satisfies $x \equiv c(v, y_0) + 2^v y_1 \pmod q$, bijective in $y_1 \bmod q$. Under Haar/uniform residue seeding, the $q$-type mean offspring matrix is rank-1, $(M_V)_{i,j} = k_V(i)/q$, with exact Perron–Frobenius eigenvalue $\rho_V(q) = \mathrm{tr}(M_V) = V/q$, **100% $d$-invariant** for all $\gcd(d, 2q)=1$. Criticality occurs at $V_c(q) = q$: $3x+d$ is critical at $V=3$ and supercritical for $V \ge 4$, whereas $5x+1$ is subcritical for $V \le 4$, critical at $V=5$, and supercritical for $V \ge 6$. `[P][C]`
2. *Refutation of i.i.d. GW Extinction via Mod-$q^2$ Sibling Anti-Correlation:* Under an i.i.d. child-type assumption, the multi-type PGF $F_i(\mathbf{s}) = (\frac{1}{q}\sum_j s_j)^{k_V(i)}$ collapses to scalar PGF $f_{V,q}(s) = \frac{1}{q}\sum_{r=0}^{q-1} s^{k_V(r)}$, fixed point $\bar{q}_* = f_{V,q}(\bar{q}_*)$, and strictly positive alive-root extinction $q_{\mathrm{iid}}(y\not\equiv 0) = \frac{1}{q-1}\sum_{r=1}^{q-1}\bar{q}_*^{k_V(r)}$ (`1/4` at $q=3,V=4$; $(3\sqrt{3}-5)/4 \approx 0.04904$ at $q=3,V=6$; `3/8` at $q=5,V=6$; `1/16` at $q=5,V=8$). **Exact deterministic Collatz trees refute this i.i.d. extinction law `[R]`:** because $(2^{q-1}-1)/q \not\equiv 0 \pmod q$ ($3/3=1$ for $q=3$; $15/5=3$ for $q=5$), successive sibling preimages of a single parent $y \not\equiv 0 \pmod q$ obey
   $$x_{j+1} - x_j = \frac{2^{q-1}-1}{q}\, 2^{v_0 + j(q-1)} y \not\equiv 0 \pmod q,$$
   forcing any $k \le q$ siblings to occupy **$k$ distinct residue classes mod $q$** (exact without-replacement negative association). The exact anti-correlated alive-node PGF (for $k_V(r) \le q$) is therefore
   $$g_{V,q}^{\mathrm{anti}}(s) = \frac{1}{q-1} \sum_{r=1}^{q-1} \left[\frac{k_V(r)}{q}\, s^{k_V(r)-1} + \frac{q - k_V(r)}{q}\, s^{k_V(r)}\right].$$
   - Whenever $\min_{r\neq 0} k_V(r) \ge 2$ (all $V \ge 4$ for $q=3$; all $V \ge 8$ for $q=5$), at most one sibling can vanish mod $q$, so every alive vertex produces $\ge 1$ alive child and **$q_*^{\mathrm{anti}} \equiv 0$ identically**. `[P]`
   - At $q=3, V=6$, $\{x_1, x_2, x_3\} \bmod 3 = \{0,1,2\}$ deterministically at every vertex ($2$ alive + $1$ dead), yielding an **exact constant Kesten–Stigum limit** $W_r = |B_r|/2^r \equiv 3/2$ for large roots and $W_r = |B_r^{\mathrm{off}}|/(K 2^r) \equiv 3/4$ for every off-cycle tree with $\max v_i \le 6$. `[P][C]`
   - At $q=5, V=6$, $g_{6,5}^{\mathrm{anti}}(s) = (1 + 6s + 3s^2)/10$ yields exact fixed point **$q_*^{\mathrm{anti}} = 1/3$** (versus naive i.i.d. `3/8 = 0.3750`). `[P][C]`

**Theorem 1.2 (Universal Quadratic Perron–Frobenius Law for Unaccelerated Backward Trees).** `[P]`
In the unaccelerated backward tree ($n \mapsto 2n$ always; $n \mapsto (n-d)/q$ when $n$ is even and $n \equiv d \pmod q$), the $2q \times 2q$ transition matrix $M_{\mathrm{unacc}}(q,d)$ on $\mathbb{Z}/2q\mathbb{Z}$ has strongly connected characteristic polynomial $(1+\lambda+\dots+\lambda^{q-2})(q\lambda^2 - q\lambda - 1) = 0$, giving the universal $d$-invariant Perron–Frobenius growth rate
$$\rho_{\mathrm{unacc}}(q) = \frac{1 + \sqrt{1 + 4/q}}{2} \implies \rho_{\mathrm{unacc}}(3) = \frac{3+\sqrt{21}}{6} = 1.263762615826\dots,\quad \rho_{\mathrm{unacc}}(5) = \frac{5+3\sqrt{5}}{10} = 1.170820393250\dots$$

**Theorem 1.3 (Exact Biggins BRW $s=1$ Martingale Dichotomy at $q_c = 4$).** `[P]`
Treating the uncapped Syracuse backward tree as a Branching Random Walk with spatial displacement $\Delta_v = \ln(x_v/y) \approx v\ln 2 - \ln q$, its exact Haar Laplace transform is $m_q(s) = \frac{1}{q}\sum_{v=1}^\infty (q/2^v)^s = q^{s-1}/(2^s-1)$, satisfying $m_q(1) \equiv 1$ for all odd $q$ and size-biased spine drift $\mu_{\mathrm{spine}}(q) = -m_q'(1) = \ln(4/q)$ changing sign at $q_c = 4$:
- **$q=3$ (Supercritical Density):** $\mu_{\mathrm{spine}}(3) = +\ln(4/3) = +0.28768 > 0$ and $m_3(p) < 1$ for all $p \in (1, 2)$ ($m_3(1.5) = 0.94729$). By Biggins' Theorem, the density martingale $W_r^{(1)}(y_0) = \sum_{x \in B_r(y_0)} y_0/x$ is $L^p$-uniformly integrable for $p\in(1,2)$ with $W_\infty^{(1)} > 0$, **identically across all $3x+d$ maps**. `[P][C]`
- **$q=5$ (Subcritical Degeneration):** $\mu_{\mathrm{spine}}(5) = -\ln(5/4) = -0.22314 < 0$ and $m_5(p) > 1$ for all $p > 1$ ($m_5(1.5) = 1.22295$), forcing $W_r^{(1)} \to 0$ a.s. (zero asymptotic basin density for every finite $5x+1$ cycle). `[P][C]`

**Proof sketch of Theorems 1.1–1.3.** `[P]`
- *Theorem 1.1:* Uniformity of $y_1\bmod q$ makes each child uniform mod $q$, giving rank-1 $M_V = \mathbf{k}_V (\frac{1}{q}\mathbf{1}^\top)$ with trace $V/q$. For sibling differences, $2^{q-1}-1 = q c_q$ with $q \nmid c_q$ for $q \in \{3, 5\}$ ($c_3=1, c_5=3$), so $x_{j+1}-x_j \equiv c_q 2^{v_0} y \not\equiv 0 \pmod q$ steps cyclically through $\mathbb{Z}/q\mathbb{Z}$; among the $q$ shifts of $y_1\bmod q$, exactly $k_V(r)$ shifts place one sibling at $0\pmod q$ and $q-k_V(r)$ miss $0\pmod q$, yielding $g_{V,q}^{\mathrm{anti}}(s)$.
- *Theorem 1.2:* Letting $E_r, O_r$ count nonzero ($\not\equiv 0\pmod q$) even and odd vertices at depth $r$, doubling gives $E_{r+1} = E_r + O_r$ exactly, while the unique branching residue among $q-1$ nonzero even classes produces an odd child $\not\equiv 0\pmod q$ with probability $(q-1)/q$, giving $\mathbb{E}[O_{r+1}] = \frac{1}{q}E_r$, hence $E_{r+2} = E_{r+1} + \frac{1}{q}E_r$ and $q\lambda^2-q\lambda-1=0$.
- *Theorem 1.3:* Summing $(q/2^v)^s$ over all $v\ge 1$ and dividing by $q$ yields $m_q(s)=q^{s-1}/(2^s-1)$; logarithmic differentiation at $s=1$ gives $m_q'(1) = \ln(q/4)$, and Biggins' $L^p$ criterion requires $m_q(1)=1$, $m_q'(1)<0$, and $m_q(p)<1$ for some $p>1$. $\square$

| Regime / Map (`2,000` odd roots $y_0 > 10^6, q\nmid y_0$) | $\rho_V(q)$ | $q_*^{\mathrm{obs}}(r)$ | $q_*^{\mathrm{iid}}$ | $q_*^{\mathrm{anti}}(r)$ | $q_*^{\mathrm{anti}}(\infty)$ | $z_{\mathrm{anti}}$ | $\mathbb{E}[W_r]$ (th.) | Biggins $\mathrm{med}(W_5^{(1)})$ / $\|W_5^{(1)}\|_{1.5}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1`, `V=4` ($r=18$) / `V=6` ($r=12$) | 4/3 / 2 | `0.0000` / `0.0000` | .2500 / .0490 | `0.0000` / `0.0000` | `0.0000` | `+0.00` | 1.506 / **1.5000** (1.50) | `0.4483` / `1.484` |
| `3x-1`, `V=4` ($r=18$) / `V=6` ($r=12$) | 4/3 / 2 | `0.0000` / `0.0000` | .2500 / .0490 | `0.0000` / `0.0000` | `0.0000` | `+0.00` | 1.492 / **1.5000** (1.50) | `0.4483` / `1.629` |
| `3x+5`, `V=4` ($r=18$) / `V=6` ($r=12$) | 4/3 / 2 | `0.0000` / `0.0000` | .2500 / .0490 | `0.0000` / `0.0000` | `0.0000` | `+0.00` | 1.504 / **1.5000** (1.50) | `0.4483` / `1.480` |
| `3x-5`, `V=4` ($r=18$) / `V=6` ($r=12$) | 4/3 / 2 | `0.0000` / `0.0000` | .2500 / .0490 | `0.0000` / `0.0000` | `0.0000` | `+0.00` | 1.500 / **1.5000** (1.50) | `0.4606` / `1.456` |
| `5x+1`, `V=4` ($r=18$, subcritical) | 4/5 | `0.9755` | 1.0000 | `0.9820` | `1.0000` | `-2.18` | 1.360 (1.25) | **`0.1405`** / **`2.093`** |
| `5x+1`, `V=6` ($r=12$ / $r=22$) | 6/5 | `0.3080` / `0.3205` | .3750 | `0.3192` / `0.3319` | `0.3333` | `-1.08` | 1.264 / 1.252 (1.25) | *(spine $-0.22314$)* |
| `5x+1`, `V=8` ($r=12$, supercritical) | 8/5 | `0.0000` | .0625 | `0.0000` | `0.0000` | `+0.00` | 1.249 (1.25) | *(degenerates to 0 a.s.)* |

| Canonical Cycle Root (Off-Cycle Tree) | Unacc. $\|U_{18}\|$ | Unacc. $\|U_{24}\|$ | $W_{12}^{\mathrm{un}}$ | $W_{18}^{\mathrm{un}}$ | $W_{24}^{\mathrm{un}}$ | $L^1(\hat{\pi}_{24}, \pi_{\mathrm{PF}})$ | ValCap $V=4$ $W_{18}$ | ValCap $V=6$ $\|B_{12}\|$ ($W_{12}$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` root `1` ($K=1$, $\cong$ `3x+5` root `5`) | 72 | 287 | 1.0846 | 1.0650 | 1.0421 | 0.0393 | 0.5976 | 3072 (`0.7500`) |
| `3x-1` roots `1` / `5` / `17` ($K=1,2,7$) | 52 / 131 / 473 | 208 / 531 / 1928 | .723 / 1.87 / 6.81 | .769 / 1.94 / 7.00 | .755 / 1.93 / 7.00 | .050 / .038 / .019 | .000 / .778 / .184 | 3072 / 6144 / 21504 (`0.7500`) |
| `3x+5` roots `19` / `23` ($K=3,3$) | 217 / 203 | 887 / 824 | 3.133 / 2.892 | 3.210 / 3.003 | 3.221 / 2.992 | 0.015 / 0.010 | 0.158 / 0.609 | 9216 / 9216 (`0.7500`) |
| `3x-5` roots `5` / `25` ($= 5\times$ `3x-1` `1,5`) | 52 / 131 | 208 / 531 | 0.723 / 1.868 | 0.769 / 1.938 | 0.755 / 1.928 | 0.050 / 0.038 | 0.000 / 0.778 | 3072 / 6144 (`0.7500`) |
| `5x+1` roots `1` / `13` / `17` ($K=2,3,3$) | 29 / 48 / 33 | 67 / 124 / 82 | 1.66 / 2.41 / 1.96 | 1.70 / 2.81 / 1.93 | 1.52 / 2.82 / 1.86 | .140 / .126 / .215 | `0` (subcrit.) | `0` / `0` / `0` (cycle-cut) |

---

## 2. Pillar 2 — Configuration-Model & Molloy–Reed Phase Transitions on $\mathcal{T}_N$, Shifted Windows, & Schreier Graphs

For any simple undirected graph with degree distribution $\{p_k\}$, the Molloy–Reed criterion $Q_{\mathrm{MR}} = \sum_{k\ge 0} k(k-2)p_k = \mathbb{E}[k^2]-2\mathbb{E}[k] > 0$ governs the configuration-model giant component $S_{\mathrm{MR}} = 1 - G_0(u_*)$, where $G_0(s) = \sum p_k s^k$ and $u_* = G_1(u_*) = G_0'(u_*)/G_0'(1)$.

**Theorem 2.1 (Exact Asymptotic Molloy–Reed Supercritical/Subcritical Phase Transition of $\mathcal{T}_N^{(q,d)}$).** `[P]`
Let $\mathcal{T}_N^{(q,d)}$ be the simple undirected truncated Syracuse graph on odd integers $V_N = \{1, 3, \dots, N\}$ (edges $x \leftrightarrow T_{q,d}(x)$ whenever $T_{q,d}(x) \in V_N, T_{q,d}(x) \neq x$). Taking $u = y/N \sim \mathrm{Unif}(0,1)$ with independent residue $y \bmod q$:
1. *Exact $q=3$ Supercriticality despite $\bar{k} < 2$:* For EVERY $3x+d$ map, $\mathbb{P}(T_{3,d}(x)\le N) \to \frac{1}{2}\cdot\frac{2}{3} + \frac{1}{2}\cdot 1 = 5/6$, so $\bar{k}(3) = 5/3 < 2$. Yet geometric high-in-degree hubs near $u \ll 1$ obey $\mathbb{P}(d_{\mathrm{in}} \ge m \mid v\text{ odd}) = 6/4^m$ ($m \ge 2$) and $\mathbb{P}(d_{\mathrm{in}} \ge m \mid v\text{ even}) = 3/4^m$ ($m \ge 1$), giving exact moments $\mathbb{E}[d_{\mathrm{in}}^2] = 3/2$, $\mathbb{E}[d_{\mathrm{in}} d_{\mathrm{out}}] = 55/72$, $\mathbb{E}[k^2] = 139/36$, and **$d$-invariant supercritical Molloy–Reed parameter**
   $$Q_{\mathrm{MR}}(3) = \frac{139}{36} - 2\cdot\frac{5}{3} = +\frac{19}{36} \approx +0.527778 > 0, \qquad S_{\mathrm{MR}}^{(\infty)}(3) = 0.590939.$$
2. *Exact $q=5$ Subcriticality:* For EVERY $5x+d$ map, $\mathbb{P}(T_{5,d}(x)\le N) \to 13/20$, $\bar{k}(5) = 13/10$, $\mathbb{E}[d_{\mathrm{in}}^2] = 47/60$, $\mathbb{E}[d_{\mathrm{in}} d_{\mathrm{out}}] = 39/80$, $\mathbb{E}[k^2] = 289/120$, yielding **$d$-invariant subcritical parameter**
   $$Q_{\mathrm{MR}}(5) = \frac{289}{120} - 2\cdot\frac{13}{10} = -\frac{23}{120} \approx -0.191667 < 0, \qquad S_{\mathrm{MR}}^{(\infty)}(5) \equiv 0.$$

**Theorem 2.2 (Directed-Flow Shattering of Molloy–Reed Supercriticality in Shifted Windows).** `[P][C]`
1. *Narrow Shifted Boxes $[X, X+2^k)$ ($X = 10^9, k \in \{10,14,16\}$):* Because $\min_v |q/2^v - 1| \ge 1/4$, every Syracuse step jumps outside the box: $|E| \equiv 0$, $Q_{\mathrm{MR}} \equiv 0$, $S_{\mathrm{obs}} = 1/V$ across all 5 maps.
2. *Multiplicative Shifted Windows $[X, cX]$ ($X = 4097$):* As aspect ratio $c$ increases, the $3x+d$ degree distribution crosses $Q_{\mathrm{MR}} = 0$ near $c_*(3) \approx 16.6$ ($c=16$: $Q_{\mathrm{MR}} = -0.0130$; $c=32$: **$Q_{\mathrm{MR}} = +0.1613 > 0$, $S_{\mathrm{MR}} = 0.3633$**). **Yet $S_{\mathrm{obs}}$ stays shattered at `0.0034–0.0041` (`89x` below $S_{\mathrm{MR}}$!) identically across all four $3x+d$ maps.** Because $[X, cX]$ is acyclic and $T_{3,d}$ has negative log-drift, high-in-degree hubs concentrate exclusively near the lower boundary $[X, 2X]$ where their outgoing edge immediately exits $< X$, draining the graph into `14,335` disjoint boundary-rooted trees instead of configuration-model hub-to-hub percolation.
3. *Gate-0 Resolution on $[1, N]$:* At $N=65535$, `3x+1` yields $S_{\mathrm{obs}} = 0.5896 \approx S_{\mathrm{MR}} = 0.5908$, while `3x-1` (`S_obs=0.2130`, `top3=0.5997`), `3x+5` (`0.2919`, `top3=0.4937` + imprimitive `5|x` cycle), and `3x-5` (`0.4801`, `top3=0.5617`) partition that identical `~0.59` non-escaping mass across their explicit low-integer cycles; away from the origin, both $Q_{\mathrm{MR}}$ and $S_{\mathrm{obs}}$ are **100% $d$-invariant**. `[R][C]`

**Proof sketch of Theorems 2.1–2.2.** `[P]`
For $q=3$, a residue $y = uN$ with $y \equiv 2d\pmod 3$ receives preimage $x_v = (2^v y - d)/3 \le N$ for odd $v = 2m-1$ iff $u \le 3/2^{2m-1}$, so $\mathbb{E}[d_{\mathrm{in}}^2 \mid v\text{ odd}] = 1 + 6\sum_{m\ge 2}(2m-1)4^{-m} = 17/6$; similarly $y\equiv d\pmod 3$ gives $10/6$, averaging with $y\equiv 0$ to $\mathbb{E}[d_{\mathrm{in}}^2] = 3/2$. Since $d_{\mathrm{out}}=1$ for $u\le 2/3$ and $\mathrm{Bern}(1/2)$ independently of $y\bmod 3$ for $u>2/3$, integrating $d_{\mathrm{in}}(1-d_{\mathrm{out}})$ over $(2/3, 1]$ yields $\frac{1}{3}(\frac{1}{6}+\frac{1}{24}) = \frac{5}{72}$, hence $\mathbb{E}[d_{\mathrm{in}} d_{\mathrm{out}}] = \frac{55}{72}$ and $Q_{\mathrm{MR}}(3) = \frac{3}{2}+\frac{55}{36}+\frac{5}{6}-\frac{10}{3} = +\frac{19}{36}$. The identical piecewise integration over the 4 nonzero classes mod 5 yields $Q_{\mathrm{MR}}(5) = -23/120$. In $[X, cX]$ with $X > \max(\text{cycles})$, no edge can form a cycle, so every component is a tree rooted at a boundary exit; hubs at $y \in [X, 2X]$ exit below $X$ with probability $\ge 1/2$ in 1 step, preventing hub-to-hub coalescence. $\square$

| Graph / Window | Map | $V$ | $E$ | $\bar{k}$ | $Q_{\mathrm{MR}}$ | $S_{\mathrm{MR}}$ | $S_{\mathrm{obs}}$ | Top-3 Sum | Comps |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $\mathcal{T}_{255}$ | `3x+1` / `3x-1` / `5x+1` | 128 | 105 / 105 / 82 | 1.641 / 1.641 / 1.281 | `+0.422` / `+0.328` / `-0.250` | .5595 / .5298 / .0000 | .4922 / .2344 / .1250 | .742 / .680 / .281 | 23 / 24 / 48 |
| $\mathcal{T}_{4095}$ | `3x+1` / `3x-1` / `5x+1` | 2048 | 1705 / 1705 / 1330 | 1.665 / 1.665 / 1.299 | `+0.517` / `+0.508` / `-0.197` | .5888 / .5887 / .0000 | .6260 / .2046 / .0317 | .647 / .596 / .083 | 343 / 344 / 720 |
| $\mathcal{T}_{65535}$ | `3x+1` | 32768 | 27305 | 1.6666 | **`+0.52686`** | **0.5908** | **0.5896** | 0.6046 | 5463 |
| $\mathcal{T}_{65535}$ | `3x-1` / `3x+5` / `3x-5` | 32768 | 27305 / 27304 / 27304 | 1.6666 / 1.6665 / 1.6665 | `+0.5260` / `+0.5257` / `+0.5258` | .5908 / .5908 / .5908 | .2130 / .2919 / .4801 | .600 / .494 / .562 | 5464 / 5468 / 5465 |
| $\mathcal{T}_{65535}$ | `5x+1` | 32768 | 21298 | 1.2999 | **`-0.19214`** | **0.0000** | **0.0127** | 0.0333 | 11472 |
| $[4097, 16\cdot 4096)$ | `3x+1` / `3x-1` / `5x+1` | 30720 | 22528 / 22529 / 17613 | 1.467 / 1.467 / 1.147 | `-0.0130` / `-0.0130` / `-0.4194` | .0000 / .0000 / .0000 | .0046 / .0041 / .0009 | .011 / .010 / .002 | 8192 / 8191 / 13107 |
| $[4097, 32\cdot 4096)$ | `3x+1` / `3x-1` / `3x+5` | 63488 | 49152 / 49154 / 49153 | 1.5484 | **`+0.1613`** | **`0.3633`** | **`0.0041` / `0.0034` / `0.0039`** | .011 / .009 / .010 | 14336 / 14334 / 14335 |

*Schreier Bond Percolation on $\mathcal{G}_p(q, d)$ ($p \in \{101, 251, 307\}$, `400` deterministic trials per $p_{\mathrm{bond}}$):* By $\phi_d(x) = dx \bmod p$, $\mathcal{G}_p(3, d)$ is **identically $d$-isomorphic** across `3x+1, 3x-1, 3x+5, 3x-5` (certified edge-by-edge, $|E|=2p-4$, almost 4-regular). Because $\mathcal{G}_p$ is locally tree-like (only 4 triangles), bond percolation tracks the exact 4-regular configuration-model transition $p_c = 1/3$, $Q_{\mathrm{MR}}(p_b) = 4p_b(3p_b-1)$, $S_{\mathrm{CM}}(p_b) = 1 - (1-p_b+p_b u_*)^4$, with **zero separation across all 5 maps**: `[P][C]`

| $p_{\mathrm{bond}}$ | $Q_{\mathrm{MR}}(p_b)$ | $S_{\mathrm{CM}}$ (4-reg) | $p=101$ `3x+d` / `5x+1` | $p=251$ `3x+d` / `5x+1` | $p=307$ `3x+d` / `5x+1` | $p=307$ `diff` vs $S_{\mathrm{CM}}$ |
|---:|---:|---:|---:|---:|---:|---:|
| 0.3000 | `-0.1200` | `0.0000` | 0.1909 / 0.1881 | 0.1235 / 0.1273 | 0.1113 / 0.1116 | `+0.1113` (finite-$p$) |
| 0.3333 ($p_c$) | `+0.0000` | `0.0000` | 0.2608 / 0.2616 | 0.1896 / 0.1912 | 0.1859 / 0.1875 | `+0.1859` ($O(p^{-1/3})$) |
| 0.4000 | `+0.3200` | `0.5415` | 0.4820 / 0.4723 | 0.4947 / 0.4856 | 0.4831 / 0.4885 | `-0.0584` |
| 0.5000 | `+1.0000` | `0.8541` | 0.8127 / 0.8226 | 0.8455 / 0.8417 | 0.8421 / 0.8455 | `-0.0120` |
| 0.6000 | `+1.9200` | `0.9562` | 0.9430 / 0.9463 | 0.9526 / 0.9548 | 0.9534 / 0.9536 | `-0.0028` |
| 0.8000 | `+4.4800` | `0.9982` | 0.9970 / 0.9969 | 0.9977 / 0.9977 | 0.9978 / 0.9978 | `-0.0004` |

---

## 3. Pillar 3 — Flajolet–Odlyzko & Arney–Bender Functional-Graph Scaling on Mod-$m$ Collatz Maps

A uniform random mapping $f:[n]\to [n]$ ($\sigma^2 = \mathrm{Var}(d_{\mathrm{in}}) = 1$) obeys Flajolet–Odlyzko (1990) asymptotics: $\mathbb{E}[L_1/n] \to c_{\mathrm{FO}} = \int_0^\infty e^{-x - \frac{1}{2}E_1(x)}\,dx = 0.757823011\dots$ (certified against Golomb–Dickman $\theta=1 \mapsto 0.624329989$ and 500-trial MC at $n=1009$: `0.7540`), $\mathbb{E}[\mathcal{C}_{\mathrm{cyc}}]/\sqrt{n} \to \sqrt{\pi/2} = 1.253314$, $\mathbb{E}[\bar{\lambda}]/\sqrt{n}, \mathbb{E}[\bar{\rho}]/\sqrt{n} \to \sqrt{\pi/8} = 0.626657$, and $\mathbb{E}[C] - \frac{1}{2}\ln n \to \frac{1}{2}(\gamma+\ln 2) = 0.6352$. Under the **Arney–Bender / Aldous–Pitman constrained in-degree theorem**, any random mapping with in-degree variance $\sigma^2 > 0$ retains the universal $\mathrm{PD}(0, 1/2)$ largest-component constant $c_{\mathrm{FO}} = 0.757823$ while rescaling cyclic vertices and tail/cycle lengths by $1/\sigma$: $\mathcal{C}_{\mathrm{cyc}}/\sqrt{n} \to \sqrt{\pi/(2\sigma^2)}$ and $\bar{\lambda}/\sqrt{n}, \bar{\rho}/\sqrt{n} \to \sqrt{\pi/(8\sigma^2)}$. `[P][C]`

**Theorem 3.1 (Pure Affine Bijection Degeneracy vs Exact Stride-$q$ In-Degree Variance & Archimedean Sink Collapse of $T_p^{(q,d)}$).** `[P]`
Across all `289` odd primes $p \in [53, 2003]$:
1. *Pure Affine Map $f_p^{(q,d)}(x) = (qx+d)\cdot 2^{-1}\bmod p$:* For all $p \nmid 2q$, $f_p$ is an exact **bijection** ($\sigma^2 \equiv 0$, $\mathcal{C}_{\mathrm{cyc}} \equiv p$, $\bar{\lambda} \equiv 0$, $C = 1 + (p-1)/\mathrm{ord}_p(q/2)$, $L_1/p = \mathrm{ord}_p(q/2)/p$, **100% $d$-invariant** for $p\nmid d$; certified identically across all `289` primes). `[P][C]`
2. *Exact Stride-$q$ In-Degree Variance Law for Parity-Selected $T_p^{(q,d)}$:* For $T_p^{(q,d)}(x) = x/2$ ($x$ even) else $((qx+d)/2)\bmod p$ ($x$ odd), odd $x \in [1, p-2]$ steps by $+2$, so $(qx+d)/2$ sweeps $[0, \frac{q}{2}p)$ with stride $q$, wrapping $\frac{q+1}{2}$ times across $[0, p/2)$ (hitting fraction $\frac{q+1}{2q}$) and $\frac{q-1}{2}$ times across $[p/2, p)$ (hitting fraction $\frac{q-1}{2q}$). Adding the even branch on $[0, p/2)$ yields exact asymptotic in-degree law and variance:
   $$(p_0, p_1, p_2) = \left(\frac{q+1}{4q},\ \frac{q-1}{2q},\ \frac{q+1}{4q}\right), \qquad \sigma^2\big(T_p^{(q,d)}\big) = \frac{q+1}{2q} \implies \sigma^2(3) = \frac{2}{3} = 0.6667,\ \ \sigma^2(5) = \frac{3}{5} = 0.6000.$$
   Certified across `289` primes (`3x+1`: `0.6667`, `5x+1`: `0.6000`, $z = -388.74$). `[P][C]`
3. *Archimedean Sink Collapse & Gate-0 Evaporation under Shift:* On $[1, \frac{2}{q}p)$, $T_p^{(q,d)}$ coincides **identically** with the exact integer Collatz map without modular wrap. Every real cycle inside $[1, \frac{2}{q}p)$ therefore acts as an $O(1)$-length attracting sink, **shattering Flajolet–Odlyzko universality**: `3x+1` collapses to a super-giant component `L1/p = 0.9251` with `cyc/sqrt(p) = 0.3259` ($4.7\times$ below Arney–Bender `1.5350`), while `3x-1` splits across its 3 embedded real cycles (`L1/p = 0.3948`, apparent $z = -62.28$ vs `3x+1`; zero Legendre/prime-residue splitting $p \equiv 1$ vs $3 \pmod 4$: $z(L_1/p)=+0.61, z(\mathcal{C}_{\mathrm{cyc}})=-0.36$). Breaking the zero-sink via $T_{p,c}(x) = (T_p(x) + \lfloor p/3 \rfloor)\bmod p$ preserves $\sigma^2 = (q+1)/(2q)$ identically, **immediately restores Arney–Bender–Flajolet–Odlyzko scaling (`L1/p = 0.7676`, `cyc/sqrt(p) = 1.767`), and collapses the $z = -62.28$ `3x-1` vs `3x+1` gap by $346\times$ to $z = +0.18$ (`0.7704` vs `0.7676`)!** `[P][R][C]`

**Proof sketch of Theorem 3.1.** `[P]`
For odd $p \nmid 2q$, $f_p$ is invertible with unique fixed point $x_* \equiv -d/(q-2)\pmod p$, and shifting by $x_*$ conjugates $f_p$ to multiplication by $q\cdot 2^{-1}$ on $\mathbb{F}_p^\times$, partitioning $\mathbb{F}_p^\times$ into $(p-1)/\mathrm{ord}_p(q/2)$ equal cycles. For $T_p$, the odd-branch arithmetic progression $\{(qx+d)/2 : x=1,3,\dots,p-2\}$ has common difference $q$ and spans $[0, \frac{q}{2}p)$; because $p > q$ and $\gcd(q,p)=1$, reducing modulo $p$ covers $[0, p/2)$ in $\frac{q+1}{2}$ non-overlapping stride-$q$ passes (density $\frac{q+1}{2q}$) and $[p/2, p)$ in $\frac{q-1}{2}$ passes (density $\frac{q-1}{2q}$). Adding the even-branch indicator $\mathbf{1}_{y < p/2}$ gives $p_2 = \frac{1}{2}\cdot\frac{q+1}{2q}$, $p_0 = \frac{1}{2}(1-\frac{q-1}{2q}) = \frac{q+1}{4q}$, and $\sigma^2 = p_0 + p_2 = \frac{q+1}{2q}$. Adding a constant shift $c$ permutes the image cyclically while preserving both branches' disjointness and stride densities, leaving $\sigma^2$ invariant while displacing $x=0$ and destroying the unwrapping interval $[1, \frac{2}{q}p)$. $\square$

| Functional-Graph Family | Map | $\sigma^2$ | $L_1/n$ | $C - \frac{1}{2}\ln n$ | $\mathcal{C}_{\mathrm{cyc}}/\sqrt{n}$ | $\bar{\lambda}/\sqrt{n}$ | $\bar{\rho}/\sqrt{n}$ | $z(L_1/n)$ vs `3x+1` |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Theory: Uniform FO / Arney–Bender ($\sigma^2=2/3$) | — | 1.000 / 0.667 | **0.7578** / **0.7578** | 0.635 / 0.838 | 1.253 / 1.535 | 0.627 / 0.768 | 0.627 / 0.768 | — |
| Unshifted $T_p^{(q,d)}$ (`289` primes, $p\in[53,2003]$) | `3x+1` | `0.6667` | **`0.9251`** | `-1.056` | **`0.3259`** | `0.8000` | `0.1398` | `0.00` |
| Unshifted $T_p^{(q,d)}$ (`289` primes) | `3x-1` / `3x+5` / `3x-5` | .665 / .665 / .662 | .3948 / .5541 / .8118 | .715 / 1.726 / 1.127 | .615 / .666 / 1.004 | .443 / .481 / .512 | .177 / .167 / .516 | `-62.3` / `-42.8` / `-13.6` |
| Unshifted $T_p^{(q,d)}$ (`289` primes) | `5x+1` | `0.6000` | `0.5798` | `+2.262` | `1.4334` | `0.6749` | `0.3997` | `-27.80` |
| **Sink-Removed $T_{p, \lfloor p/3\rfloor}$ (`289` primes)** | **`3x+1`** | `0.6667` | **`0.7676`** | `+0.356` | **`1.7670`** | **`0.8285`** | **`0.9506`** | `0.00` |
| **Sink-Removed $T_{p, \lfloor p/3\rfloor}$ (`289` primes)** | **`3x-1` / `3x+5` / `3x-5`** | .665 / .665 / .662 | **.7704 / .7286 / .7820** | .660 / .850 / .664 | 1.917 / 1.911 / 1.714 | .777 / .756 / .844 | 1.048 / .949 / .904 | **`+0.18` / `-2.48` / `+0.95`** |
| **Sink-Removed $T_{p, \lfloor p/3\rfloor}$ (`289` primes)** | **`5x+1`** | `0.6000` | **`0.7982`** | `+0.504` | `1.6884` | `0.8056` | `0.9620` | **`+1.95`** |
| Mod-$3^8$ $T_{6561}$ / Mod-$2^{15}$ Wrap $S_{2^{15}}$ | `3x+1` | 1.000 / 0.667 | **0.9998 / 1.0000** | -2.39 / -3.85 | 0.037 / 0.008 | 0.562 / 0.242 | 0.025 / 0.008 | *(exact sink)* |
| Mod-$3^8$ $T_{6561}$ / Mod-$2^{15}$ Wrap $S_{2^{15}}$ | `3x-1` / `5x+1` | 1.00 / .60; 1.17 / .46 | .391 / .495; .346 / .743 | -.39 / 2.61; -1.85 / -.85 | .198 / 2.57; .078 / .070 | .270 / .564; .144 / 1.39 | .057 / .813; .027 / .018 | *(real cycles)* |

*(In mod-$3^k$, $3 \mid 3^k$ collapses odd images onto one residue mod 3 with multiplicity 3, giving $\sigma^2 \to 1$ for $3x+d$; in mod-$2^k$ Syracuse wrap $S_{2^k}$, $2^k \equiv (-1)^k \pmod 3$ alternates $\sigma^2 \in \{2/3, 7/6\}$ with $k$-parity, while at $k=15$ `3x+1` achieves $L_1/n = 1.0000, C=1$ by pure archimedean capture into $\{1\}$.)* `[P][C]`

---

## 4. Pillar 4 — Complete Real-Cycle Basin-Tree & Branching-Process Atlas (`339` Cycles vs `1,695` Bridges)

We enumerate all `339` canonical primitive positive real cycles (`336` for $3x+d$, odd $|d|\le 255$, $\gcd(C, 6|d|)=1$, $\max K=89, \max S=162$; plus `3` for $5x+1$: $\{1,3\}, \{13,33,83\}, \{17,43,27\}$) and pair each with `5` uniform primitive $(K, S)$ rational bridges (`1,695` bridges; extended-precision Steiner log-sum-exp certified to `3.553e-15` max error across all `339` cycles). `[C]`

**Theorem 4.1 (Exact Off-Cycle $V=6$ Branching Law & Biggins Harmonic Basin Predictor).** `[P][C]`
1. *Exact $(1, 3/4, 3/4)$ Off-Cycle Constant:* By Theorem 1.1(2), every vertex $x_i \in C$ of a primitive $3x+d$ cycle with $d < 0$ or $x_{\min} \ge d$ and $\max v_i \le 6$ emits exactly 3 preimages with $v \le 6$ (1 cycle predecessor $\not\equiv 0$, 1 off-cycle alive $\not\equiv 0$, 1 off-cycle dead $\equiv 0 \pmod 3$). Thus $|B_1^{\mathrm{off}}(C)| = 2K$, $|B_2^{\mathrm{off}}(C)| = 3K$, $|B_3^{\mathrm{off}}(C)| = 6K$, forcing **$(W_1, W_2, W_3) \equiv (1.000, 0.750, 0.750)$ identically**—certified on **all `163/163` (`100.0%`)** eligible cycles. Low-orbit positivity drops ($2^v x_i \le d$) reduce $W_r$ strictly (e.g., `3x+5` root `1`: $B_{\mathrm{off}}=(1,0,0), W=(0.5,0,0)$). `[P][C]`
2. *Biggins Harmonic Basin Capture Law:* Measuring exact basin capture fractions $\mu_{\mathrm{basin}}(C)$ over all `10,000` odd integers in $[1, 20000]_{\text{odd}}$, primitive cycles of prime-modulus $3x+d$ capture **100.0%** of coprime integers ($\sum \mu = (|d|-1)/|d|$ exact: `1.0000` for `3x-1`, `0.8000` for `3x+5`, `0.9412` for `3x+17`, `0.9565` for `3x+23`, `0.9928` for `3x+139`), whereas `5x+1`'s 3 cycles capture only **`3.95%`** (`96.05%` diverging, confirming Theorem 1.3!). Across all `298` cycles in multi-cycle $3x+d$ maps, **Biggins harmonic capacity** $\Phi(C) = \sum_{x \in C} x^{-1}$ predicts raw $\mu_{\mathrm{basin}}$ at **Spearman $\rho = +0.8146$** (beating $1/x_{\min}$ at $+0.7701$ and $K$ at $+0.1236$), and within-map relative share $\mu_{\mathrm{rel}}$ vs $\Phi_{\mathrm{rel}}$ at **Spearman $\rho = +0.7077$** ($r = +0.5591$; vs $1/x_{\min}$ $\rho = +0.6083$, $K$ $\rho = +0.6601$). `[C]`

**Proof sketch of Theorem 4.1.** `[P]`
Under $q=3, V=6$, every cycle vertex $x_i \in C$ satisfies $3\nmid x_i$ and $2^v x_i > d$ (for $d<0$ or $x_{\min}\ge d$), so by Theorem 1.1(2) its 3 preimages form $\{0, 1, 2\}\pmod 3$. Since $\max v_i \le 6$, the unique cycle predecessor $x_{i-1} \in C$ is one of the 2 nonzero preimages, leaving exactly $1$ alive ($\not\equiv 0\pmod 3$) and $1$ dead ($\equiv 0\pmod 3$) off-cycle preimage per vertex: $|B_1^{\mathrm{off}}| = 2K$. At every subsequent depth $r \ge 2$, each of the $K \cdot 2^{r-2}$ alive vertices emits 3 children (2 alive, 1 dead), giving $|B_r^{\mathrm{off}}| = 3K\cdot 2^{r-2}$ and $W_r = |B_r^{\mathrm{off}}|/(K\cdot 2^r) \equiv 3/4$ for all $r \ge 2$. By Theorem 1.3, the expected density of the uncapped backward tree rooted at $x_i$ scales linearly with $x_i^{-1}$, explaining why $\Phi(C) = \sum_{x_i\in C} x_i^{-1}$ captures multi-cycle basin allocation across coexisting attractors. $\square$

| Multi-Cycle Map (`[1, 20000]_odd`) | Primitive Cycles ($x_{\min}$; $K$) | Exact $B_{\mathrm{off}}^{(1..3)}$ ($V=6$) | $(W_1, W_2, W_3)$ | Biggins $\Phi(C)$ | Basin $\mu_{\mathrm{basin}}(C)$ | Prim. Sum |
|---|---|---|---:|---:|---:|---:|
| `3x-1` | `1` ($K=1$) / `5` ($K=2$) / `17` ($K=7$) | `(2,3,6)` / `(4,6,12)` / `(14,21,42)` | `(1, .75, .75)` all | 1.000 / .343 / .196 | `.3258` / `.3238` / `.3504` | `1.0000` |
| `3x+5` | `1` ($1$) / `19` ($3$) / `23` ($3$) / `187,347` ($17$) | `(1,0,0)` / `(6,9,18)` / `(34,51,102)` | `(.5,0,0)`; `(1,.75,.75)` | 1.00 / .105 / .105 / .023 | `.1404` / `.4969` / `.0904` / `.032,.040` | `0.8000` |
| `3x+17` | `1` ($K=2$) / `23` ($K=18$) | `(2,3,6)` / `(36,54,108)` | `(.5,.375,.375)` / `(1,.75,.75)` | 1.200 / 0.322 | `.3255` / `.6157` | `0.9412` |
| `3x+23` | `5` ($K=2$) / `7` ($K=2$) / `41` ($K=26$) | `(3,3,6)` / `(3,6,12)` / `(52,78,156)` | `(.75,.38)` / `(.75,.75)` / `(1,.75)` | 0.253 / 0.234 / 0.170 | `.0644` / `.4138` / `.4783` | `0.9565` |
| `3x+139` | `11` ($K=74, S=136$) | `(145, 216, 432)` | `(.980, .730, .730)` | 0.4011 | `.9928` | `0.9928` |
| `5x+1` | `1` ($K=2$) / `13` ($K=3$) / `17` ($K=3$) | `(1,2,2)` / `(3,2,2)` / `(1,0,0)` | `(.42,.69)` / `(.83,.46)` / `(.28,0)` | 1.333 / 0.119 / 0.119 | `.0129` / `.0220` / `.0046` | **`0.0395`** |

For Part 4B, we evaluate 7 branching and canonical **min-Cartesian binary excursion-tree** invariants (rooted at $\arg\min x_i$ on $\log_2 x_i$) across all `316` non-degenerate ($K\ge 3$) real cycles vs `1,580` matched bridges: valuation offspring variance $\sigma_v^2$, cyclic lag-1 autocorrelation $r_1(v)$, excursion-tree **Horton–Strahler order** $HS$, normalized **Sackin path-length balance** $\tilde{I}_{\mathrm{Sackin}} = \frac{1}{K\ln(K+1)}\sum \mathrm{depth}(i)$, binary-tree **leaf fraction** $f_{\mathrm{leaf}}$, scale-invariant **Biggins harmonic concentration** $\tilde{\Phi} = \frac{x_{\min}}{K}\sum x_i^{-1}$, and max upward burst $L_{\max}^{(1)}$.

| Stratum ($K\ge 3$, real / bridges) | $\sigma_v^2$ (W / P $z$) | $r_1(v)$ (W / P $z$) | $HS$ (W / P $z$) | $\tilde{I}_{\mathrm{Sackin}}$ (W / P $z$) | $f_{\mathrm{leaf}}$ (W / P $z$) | $\tilde{\Phi}$ (W / P $z$) | $L_{\max}^{(1)}$ (W / P $z$) |
|---|---:|---:|---:|---:|---:|---:|---:|
| All `3x+d` (`314` / `1570`) | 1.426 vs 1.361 (+0.84 / +1.15) | -.140 vs -.133 (-0.40 / -0.46) | 1.987 vs 2.011 (-0.54 / -0.94) | 1.546 vs 1.520 (+0.74 / +1.64) | .265 vs .263 (+0.47 / +0.50) | .380 vs .391 (-0.85 / -1.94) | 3.494 vs 3.443 (+0.43 / +0.66) |
| `d > 0` (`222` / `1110`) | 1.740 vs 1.638 (+1.02 / +1.32) | -.142 vs -.140 (-0.08 / -0.09) | 1.991 vs 2.055 (-1.18 / -2.25) | 1.548 vs 1.517 (+0.71 / +1.61) | .266 vs .267 (-0.25 / -0.28) | .330 vs .344 (-0.94 / -2.00) | 3.302 vs 3.225 (+0.54 / +0.89) |
| `d < 0` (`92` / `460`) | 0.669 vs 0.694 (-0.61 / -0.65) | -.135 vs -.117 (-0.62 / -0.66) | 1.978 vs 1.904 (+1.02 / +1.50) | 1.542 vs 1.528 (+0.25 / +0.52) | .263 vs .253 (+1.25 / +1.22) | .501 vs .504 (-0.18 / -0.38) | 3.957 vs 3.970 (-0.07 / -0.08) |
| `x_min < |d|` (`152` / `760`) | 2.120 vs 1.995 (+0.96 / +1.14) | -.128 vs -.151 (+0.97 / +1.19) | 2.026 vs 2.118 (-1.34 / -3.01*) | 1.570 vs 1.505 (+1.26 / +3.04*) | .266 vs .271 (-0.90 / -1.04) | .272 vs .295 (-1.29 / -2.56) | 3.145 vs 2.975 (+0.99 / +1.66) |
| **`x_min >= |d|` (`162` / `810`)** | **0.776 vs 0.767 (+0.23 / +0.24)** | **-.151 vs -.117 (-1.49 / -1.63)** | **1.951 vs 1.910 (+0.74 / +1.06)** | **1.523 vs 1.535 (-0.25 / -0.51)** | **.264 vs .255 (+1.34 / +1.38)** | **.4806 vs .4810 (-0.03 / -0.05)** | **3.821 vs 3.883 (-0.40 / -0.55)** |
| `x_min >= |d|, d>0` (`70` / `350`) | 0.916 vs 0.862 (+0.83 / +0.83) | -.171 vs -.118 (-1.56 / -1.78) | 1.914 vs 1.917 (-0.03 / -0.05) | 1.499 vs 1.545 (-0.63 / -1.29) | .266 vs .259 (+0.65 / +0.71) | .454 vs .450 (+0.17 / +0.32) | 3.643 vs 3.769 (-0.52 / -0.79) |
| `x_min >= |d|, d<0` (`92` / `460`) | 0.669 vs 0.694 (-0.61 / -0.65) | -.135 vs -.117 (-0.62 / -0.66) | 1.978 vs 1.904 (+1.02 / +1.50) | 1.542 vs 1.528 (+0.25 / +0.52) | .263 vs .253 (+1.25 / +1.22) | .501 vs .504 (-0.18 / -0.38) | 3.957 vs 3.970 (-0.07 / -0.08) |
| `5x+1` (`2` / `10`) | 2.222 vs 1.822 (+0.29 / +0.18) | -.500 vs -.500 (0.00 / 0.00) | 1.000 vs 1.000 (0.00 / 0.00) | 0.721 vs 0.721 (0.00 / 0.00) | .333 vs .333 (0.00 / 0.00) | .596 vs .625 (-0.33 / -0.17) | 1.500 vs 1.100 (+0.72 / +0.40) |

*\*Low-Orbit Skewness Resolution `[P][C]`:* The sole $|z_P| \approx 3.0$ tilt ($HS$ `-3.01`, $\tilde{I}_{\mathrm{Sackin}}$ `+3.04`) arises strictly in $x_{\min} < |d|$ (`|z_W| <= 1.34`), where pinning an integer valley at $x_{\min} \ll d$ produces an asymmetric initial leap $(3x_{\min}+d)/2^v \gg x_{\min}$ that skews the Cartesian excursion tree. In the asymptotic non-trivial cycle stratum $x_{\min} \ge |d|$ (both $d>0$ and $d<0$), **every branching, excursion-tree, and Biggins harmonic invariant is identically null (`max |z_W| = 1.56, max |z_P| = 1.78`; $\tilde{\Phi} = 0.4806$ vs $0.4810$, $z_W = -0.03, z_P = -0.05$).** `[R][C]`

---

## 5. Synthesis, Refutations, & Structural Classification

| Mechanism / Invariant | Exact Mathematical Status | `3x+1` vs `5x+1` | `3x+1` vs Cycling `3x+d` | Gate-0 Disposition |
|---|---|---|---|---|
| Valuation-capped GW $\rho_V(q) = V/q$, $V_c(q) = q$ | Proved exact rank-1 PF law `[P]` | Supercritical $V\ge 4$ vs $V\ge 6$ | Identically $d$-invariant (`0` diff) | **ELIMINATED** `[R]` |
| Naive i.i.d. GW extinction $q_*^{\mathrm{iid}} > 0$ | **REFUTED** by mod-$q^2$ Sibling Anti-Correlation `[P][R]` | $q_*^{\mathrm{anti}}=0$ ($q=3,V\ge 4$) vs $1/3$ ($q=5,V=6$) | Identically $d$-invariant (`0/2000` ext.) | **REFUTED / ELIMINATED** `[R]` |
| Unaccelerated backward PF $\rho_{\mathrm{unacc}}(q)$ | Proved exact $(1+\sqrt{1+4/q})/2$ `[P]` | `1.26376` vs `1.17082` | Identically $d$-invariant (`err <= 2e-16`) | **ELIMINATED** `[R]` |
| Biggins BRW $s=1$ spine $\mu_{\mathrm{spine}}=\ln(4/q)$ | Proved exact $q_c=4$ transition `[P]` | $+0.2877$ ($L^p$ UI) vs $-0.2231$ ($W_\infty=0$) | Identically $d$-invariant | **ELIMINATED** `[R]` |
| Truncated $\mathcal{T}_N$ Molloy–Reed $Q_{\mathrm{MR}}$ | Proved $+19/36$ vs $-23/120$ `[P]` | Supercritical ($S_{\mathrm{MR}}=.591$) vs Subcritical (`0`) | Identically $d$-invariant; shattered in $[X,cX]$ | **ELIMINATED** `[R]` |
| Schreier $\mathcal{G}_p(q,d)$ bond percolation | Exact $d$-isomorphism + 4-reg CM $p_c=1/3$ `[P]` | Indistinguishable (`0.9534` vs `0.9536`) | Identically $d$-invariant | **ELIMINATED** `[R]` |
| Mod-$p$ $T_p^{(q,d)}$ Flajolet–Odlyzko scaling | Proved $\sigma^2=(q+1)/(2q)$ + archimedean sink `[P]` | `2/3` vs `3/5` variance split | $z=-62.3$ collapses to `+0.18` on sink removal | **ELIMINATED** `[R]` |
| Real-cycle branching / Cartesian trees (`339` vs `1,695`) | Proved $(W_1,W_2,W_3)=(1,3/4,3/4)$ + Biggins $\rho=+.815$ `[P][C]` | `3.95%` vs `100%` coprime capture | Null in $x_{\min}\ge |d|$ (`max |z_W|=1.56`) | **ELIMINATED** `[R]` |

**Conclusion.** Branching-process theory, configuration-model percolation, and random functional-graph scaling cleanly separate the global $q=3$ supercritical/contracting class from the $q=5$ subcritical/diverging class via exact algebraic laws ($V_c=q$, $q_c=4$, $Q_{\mathrm{MR}}(3)=+19/36$ vs $Q_{\mathrm{MR}}(5)=-23/120$, $\sigma^2=(q+1)/(2q)$) and explain multi-cycle basin allocation through Biggins harmonic capacity ($\rho = +0.8146$). However, because every local residue, branching, percolation, and modular-mapping law is either identically $d$-invariant or perturbed solely by explicit small cycles already embedded near the origin, **none of these random-graph or branching-process frameworks detects a cycle obstruction distinguishing $3x+1$ from cycling $3x+d$ maps.** `[P][R]`
