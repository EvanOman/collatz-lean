# Wave 161B — Continent 311 (Singer Difference Sets, Finite Projective Planes $PG(2,q)$, Steiner Triple Systems $STS(v)$, MOLS & Terras Orthomorphisms) & Continent 312 (Discrete Gabor/Zak Transform, Mutually Unbiased Bases, Zauner SIC-POVMs & Welch-Bound Frames)

> **Continents `C311–C312`** · **Elimination Filter Tests `338–339`** · **Candidate Dossier `#122`** · **0 LOC Lean** (fast-kill exact C11 verification per `docs/METHODOLOGY.md`)
> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters**, paired with `930` certified zero-float projective/complement Karp kills (up to `76.19%` density), the Terras Hall–Paige 2-to-1 ceiling theorem, exact $d$-dilation Zak isospectrality & Nyquist-break refutation, dyadic mod-4/mod-8 MUB Clifford dichotomy, `34` exact real-cycle Welch ETFs, and complete `404+3` real-cycle atlases (`[P]/[C]/[R]/[H]`).

---

## Executive Synthesis

- **Continent 311 (`Test 338` — Finite Incidence Geometry, Designs, MOLS & Terras Orthomorphisms):**
  - Constructs exact trace-zero Singer difference sets across $q \in \{2..13\}$ (`0` errors) and certifies **`925/1,172` projective-line kills (`76` DAGs)** + **`5` high-density line-avoidance complement kills** (`930/930` exact integer potentials $\Phi$, `0` violations), including **`69.23%` density** on `3x+1` ($PG(2,3)$ $\overline{D+12}$, $\mu^*=2/1, X_0=1$) and **`76.19%` density** on `3x-1`/`3x+5` ($PG(2,4)$, exact tightness witness `3x+5 {19,31,49}`); refutes complement kills for $q \ge 5$ (`0/1,056`).
  - Proves Fano equal-valuation anti-collinearity (`0/489,952` hits), $AG(2,3)$ vertical-line locking (`0%` non-vertical across `1.5M` seeds + `5,943` cycle steps), Bruck–Singer oval (`187/288`) & hyperoval (`52/112`) kills, complete $(p-1)$-MOLS slope-collapse (`13.5M` checks, `0` errors; `10x` transversal suppression at $p=7$), and the **Terras Hall–Paige Ceiling Theorem** (`q\equiv 1, d\equiv 1 \pmod 4 \implies Q_k(x)-x \bmod 2^k` is an exact 2-to-1 surjection onto all $2^{k-1}$ even residues $\forall k \ge 1$, while XOR-orthomorphism fails).
- **Continent 312 (`Test 339` — Discrete Gabor/Zak Transform, MUBs, Zauner SIC-POVMs & Welch-Bound Frames):**
  - Proves universal $d$-dilation isospectrality $Q_k^{(q,d)}(dx \bmod 2^k) = Q_k^{(q,1)}(x)$ (`0` fails, rendering cyclic Zak/Gabor/WH-frame invariants $d$-blind), unconditional cyclotomic odd-$n$ Zak non-vanishing (`0/225` exact zeros for $k=2..10$), and **refutes** universal Nyquist equality (exact through $t=5$, shattering at $t=6$ for `5x+1`/`7x+1` and $t=8$ for `3x+1`/`3x+5`).
  - Proves prime-MUB stabilizer exclusion (`1` MUB eigenvector if $p\nmid d$, `2` if $p\mid d$), refutes $t=2$ MUB purity-sum discrimination ($I_2 \equiv 2$ by 2-design rigidity), and proves the **Dyadic Mod-4/Mod-8 Clifford Dichotomy** breaking sign-flip isospectrality ($P_{Q_3}$ is a 3-qubit Clifford CNOT gate iff $d\equiv 3\pmod 4$ [`3x-1`, `8/8`] vs non-Clifford [`4/8`] for $d\equiv 1\pmod 4$ [`3x+1, 3x+5, 5x+1`]).
  - Proves half-period WH coherence walls, real parity-zero obstruction ($d\equiv 2\pmod 4$), `19.5x` Paley $(19,9,4)$ ETF amplification on `3x+1`, `22/22` exact centered-$K=3$ Zauner SIC real cycles (`3/22` exact WYM saturation), Alltop cubic-phase real cycle `3x-115`, and **`34` exact zero-float Welch ETF (Cyclic Difference Set)** real-cycle hits (incl. `3x+253` $K=89$ via the Quadratic-Residue Paley-ETF Lock-In Theorem).

---

# Wave 161B-A — Continent 311 (Elimination Filter Test 338): Combinatorial Incidence Geometry & Designs Coupled with Collatz — Singer Difference Sets, Projective Planes $PG(2, q)$, Steiner Triple Systems $STS(v)$, Mutually Orthogonal Latin Squares (MOLS), & Terras Orthomorphism Defect

> **Status:** **CLOSED (100% mapped).** First systematic investigation of combinatorial incidence geometry and designs coupled with compressed odd Syracuse dynamics $T_{m,d}(x) = (mx+d)/2^{v_2(mx+d)}$ (`3x+1`, `3x-1`, `3x+5`, `5x+1`) and the complete `404`-cycle (`3x+d`) + `3`-cycle (`5x+1`) atlas: exact $(q^2+q+1, q+1, 1)$-Singer difference sets and finite projective planes $PG(2, q)$ ($q \in \{2, 3, 4, 5, 7, 8, 9, 11, 13\}$), Hall–Singer multiplier locks ($2D=D$, $3D=D$, $5D=D$), zero-float integer Karp + potential $\Phi$ kills across all projective lines $D+t$, complements $\overline{D+t}$, Bruck–Singer ovals $-D+s$, and hyperovals $((-D)\cup\{0\})+s$, exact Steiner triple systems $STS(v)$ ($v \in \{7, 9, 13, 15, 19, 21\}$), complete $(p-1)$-MOLS slope-collapse spectra ($p \in \{5, 7, 11, 13, 17, 19, 23\}$), and the Terras bijection $Q_k^{(q,d)}$ orthomorphism defect on both $(\mathbb{Z}/2^k\mathbb{Z}, +)$ and $(\mathbb{F}_2^k, \oplus)$ ($k = 1..14$).  
> **Reproducibility:** Four zero-warning C11 programs (`p1_singer_projective_planes.c`, `p2_steiner_triples.c`, `p3_mols_latin_squares.c`, `p4_404_cycles_designs.c`) compiled with `-O2 -Wall -Wextra -Werror -std=c11 -lm` and executed via `replay.sh` under `ulimit -v 240000` and `timeout 12s`: **4/4 PASS (`EXIT 0`) in `8,949 ms` total (`7,355 ms` run time across all 4 stages; `0` errors, `0` 64-bit overflows using exact `unsigned __int128` transitions and arbitrary-precision integer Karp verification).**

---

## Executive Summary & Headline Results Table

| ID | Result | Status | Key Quantitative / Structural Finding |
|---|---|---|---|
| **311.1** | **Exact Singer Difference Sets & Hall–Singer Multiplier-Invariance Locks ($2D=D$, $3D=D$, $5D=D$)** | **`[P]`+`[C]`** | Trace-zero hyperplanes $D = \{i \in \mathbb{Z}/v\mathbb{Z} : \operatorname{Tr}_{\mathbb{F}_{q^3}/\mathbb{F}_q}(\alpha^i)=0\}$ constructed and verified across all 9 prime powers $q \in \{2,3,4,5,7,8,9,11,13\}$ ($v = 7..183$; `0` difference-axiom errors, `0` $pD=D$ multiplier errors, `0` line-intersection errors). On $PG(2, 2^m)$ ($v=7,21,73$), $2D=D \implies x_{t+1}\in D \iff mx_t+d\in D \pmod v$ **independent of $a_t$** (`0` errors across `50,000` odd steps $\times$ 4 maps); on $PG(2, 4)$ ($v=21$), $D=\{3,6,7,12,14\}$ is a **universal 4-map DAG kill (`X0=0`)** with `0/5` surviving steps on `3x+1` and `5x+1`. On $PG(2, 3^m)$ ($v=13,91$) and $PG(2, 5)$ ($v=31$), $3D=D$ and $5D=D$ force $mx_t+1 \in D+1$, meeting $D$ in **exact `1` point**. |
| **311.2** | **Exhaustive Zero-Float Karp Kill Census Across All Translates $D+t$ & High-Density Complements $\overline{D+t}$ ($q = 2..9$)** | **`[P]`+`[C]`+`[R]`** | Across all `2,344` `(map, plane, set)` instances ($q \in \{2,3,4,5,7,8,9\}$, 4 maps), zero-float integer Karp + Bellman–Ford certifies **`925/1,172` projective-line kills (`76` DAGs)** and **`5/1,172` high-density line-avoidance complement kills** (`930/930` exact integer potentials $\Phi$ independently verified, `0` violations). Headline high-density kills: **`3x+1` on `PG(2,3)` $\overline{D+12}$ (`69.23%` density = 9/13 residues, $\mu^*=2/1$, $X_0=1$, only $1\to 1$)** because $D+12=\{12,0,2,8\}$ is an exact hitting set of all four upward $(3x+1)/2$ orbits mod $13$; and **`3x-1` $\overline{D+19}$ (`X0=0`) / `3x+5` $\overline{D+10}$ (`X0=28`) on `PG(2,4)` (`76.19%` density = 16/21 residues, $\mu^*=5/3$)**. **Refutation:** complement kills vanish identically (`0/1,056`) for all $q \ge 5$ ($v \ge 31$). |
| **311.3** | **Fano Equal-Valuation Anti-Collinearity Theorem & $AG(2,3)$ Vertical-Line Locking Theorem** | **`[P]`+`[C]`** | On $STS(7) = PG(2,2)$ ($D=\{1,2,4\}$), three distinct points $(x_0, x_1, x_2) \bmod 7$ are collinear $\iff (x_2-x_1)/(x_1-x_0) \in \{2,4\} \pmod 7$ (quadratic residues). Whenever $a_t \equiv a_{t+1} \pmod 3$, $(x_{t+2}-x_{t+1})/(x_{t+1}-x_t) \equiv m\cdot 2^{-a_t} \in \{3,5,6\} \pmod 7$ (non-residues for $m \in \{3,5\}$), proving **EXACT ZERO** collinear distinct triples (`0` hits across `489,952` equal-valuation triples on `500k` seeds $\times$ 4 maps, and `0/1,837` on the 404-cycle atlas), driving distinct collinearity down to `0.450x`–`0.684x` of random `1/5`. On $STS(9)=AG(2,3)$ (proven non-cyclic), **0%** of stationary `3x+d` Steiner triples hit the 9 non-vertical lines (`0` errors across `1.5M` seeds + `5,943` cycle steps); `100%` lock onto `{1,4,7}` and `{2,5,8}` with an exact `8:1` valuation-parity asymmetry, while `5x+1` kills `{0,3,6}` and `{1,4,7}` as 0-step DAGs and amplifies non-vertical closure to `1.635x` (`2.652x` on $STS(15)=PG(3,2)$). |
| **311.4** | **Bruck–Singer Multiplier-Invariant Oval/Hyperoval Confinement Theorem ($q = 2..5$)** | **`[P]`+`[C]`** | Proved in 4 lines that for any Singer difference set $D$, the negated set $O = -D$ is an exact $(q+1)$-oval (no 3 collinear) with $pO=O$, and for even $q=2^m$, $H = (-D)\cup\{0\}$ is an exact $(q+2)$-hyperoval with **$2H=H$** (`0` collinearity or multiplier errors). Zero-float Karp certifies **`187/288` oval kills (`36` DAGs)** and **`52/112` hyperoval kills (`16` DAGs)** across $q \in \{2,3,4,5\}$ and all 4 maps (`0` $\Phi$ violations), with exact negation duality between lines $D+t$ on `3x+1` and ovals $-D+s$ on `3x-1`; on $PG(2,4)$, $H = (-D)\cup\{0\}$ (`28.57%` density) is a **triple-map DAG kill** on `3x+1, 3x-1, 3x+5`. |
| **311.5** | **Exact $(p-1)$-MOLS Slope-Collapse Theorem ($p \in \{5,7,11,13,17,19,23\}$)** | **`[P]`+`[C]`** | For complete $(p-1)$-MOLS $L_a(x,y)=(ax+y)\bmod p$, on the exact $o_p=\operatorname{ord}_p(2)$ **resonant slopes** $a \equiv -m\cdot 2^{-k} \pmod p$ ($p\nmid m$), $a_t \equiv k \pmod{o_p} \implies L_a(x_t, x_{t+1}) \equiv d\cdot 2^{-k} \pmod p$ identically (`13,500,000` checks across `500k` seeds $\times$ 4 maps + `23,772` checks on 404 cycles, **`0` errors**), producing a spike $P(s_*) = \pi_k + (1-\pi_k)/p$ ($> 0.52$ for $k=1$, e.g. `0.63265` at $p=7$, dropping entropy from `2.80735` to `1.89859` bits), while the $(p-1)-o_p$ non-resonant slopes remain **perfectly uniform** (`H = log_2 p` to 5 decimal places: `3/3` split at $p=7$, `8/8` at $p=17$, `11/11` at $p=23$; `100%` resonant for primitive-root-2 primes $p=5,11,13,19$, except `5x+1` mod $5$ which is `100%` flat on uniform $x_0$). |
| **311.6** | **Terras $Q_k^{(q,d)}$ Orthomorphism Defect & Universal 2-to-1 Near-Orthomorphism Theorem for $5x+1$** | **`[P]`+`[C]`+`[R]`** | **Refutation (XOR):** Despite $(\mathbb{F}_2^k, \oplus)$ ($k \ge 2$) admitting exact orthomorphisms (verified via $\alpha x$ in $\mathbb{F}_{2^k}$, density `1.00000`), $Q_k^{(q,d)}$ is **NEVER** an XOR-orthomorphism for any $k \ge 1$ and any odd $q,d$ because bit $0$ is locked ($Q_k(x)\oplus x$ always even, density $\le 1/2$) and bit $1$ locks $q+d\equiv 0\pmod 4$ (`3x+1`, `3x+5`) to $0\pmod 4$ (density $\le 1/4$); XOR density decays monotonically to `0.081`–`0.119` by $k=14$ (far below `1-1/e=0.6321`). **Surprise `[P]` Theorem (Additive):** Despite Hall–Paige banning all additive orthomorphisms on $(\mathbb{Z}/2^k\mathbb{Z}, +)$, **every map with $q \equiv 1, d \equiv 1 \pmod 4$ (`5x+1`, `5x+5`, `9x+1`, `13x+1`) makes $Q_k^{(q,d)}(x) - x \bmod 2^k$ an EXACT 2-to-1 surjection onto ALL $2^{k-1}$ even residues for EVERY $k \ge 1$ (`DensSub = 0.50000`, `MaxM = 2`, `0` errors)** — achieving the exact Hall–Paige ceiling via subtraction borrow-carry! Conversely, $q \equiv 3 \pmod 4$ (`3x+1, 3x-1, 3x+5`) and $d \equiv 3 \pmod 4$ (`5x-1`) collapse (`0.07`–`0.11` by $k=14$). Proved exact negation-translate identity between `3x-1` and `3x+1` odd XOR images (`0` errors) and `FixPt = 2` law (`{0, 2^{k-1}}`) whenever $q+d \equiv 2 \pmod 4$. |
| **311.7** | **Complete `404+3`-Cycle Incidence Atlas, Gate-0 Tightness Witness, & `10x` MOLS Transversal Asymmetry** | **`[C]`** | Exact recovery of `404` `3x+d` cycles (`5,943` nodes, `max K=89`, `max x=2,277,097`) + `3` `5x+1` cycles. **Gate-0 Calibration:** `0` contradictions for $x_{\min} > X_0$ across all high-density complement kills; on `3x+5 PG(2,4)` $\overline{D+10}$ ($\mu^*=5/3, X_0=28$), real cycle `3x+5 (K=3, S=5, xmin=19) {19,31,49}` is an **exact tightness witness** ($S/K = 5/3 = \mu^*$, $19 \le 28$). Real cycles reach maximum Bose–Qvist cap sizes `4/4` in $PG(2,2)$ (`3x-217`, `K=6`) and `4/4` in $PG(2,3)$ (`3x+25`, `K=4`); `0/404` non-degenerate pure-collinear cycles in $PG(2,2)$; `1/404` pure-$STS(19)$-closed cycle (`3x+5 {23,37,29}`). On $p=7$ MOLS (`36` $K=7$ cycles), **resonant slopes suppress full Latin-square transversals by `10x`** (`1` resonant vs. `10` flat) while boosting 1-symbol collapse `2.33x` (`42` vs. `18`). |

---

## Part 1: Singer Difference Sets $D \subset \mathbb{Z}/(q^2+q+1)\mathbb{Z}$, Projective Planes $PG(2, q)$, & Zero-Float Karp Kills (`p1_singer_projective_planes.c`)

### 1.1 Exact Singer Difference Sets & Hall–Singer Multiplier-Invariance Corollary (`[P]`+`[C]`)

Let $q = p^m$ be a prime power, $v = q^2 + q + 1$ (always odd since $q(q+1)$ is even, hence $\gcd(2, v) = 1$ unconditionally), and let $\alpha$ be a verified primitive root of $\mathbb{F}_{q^3}^\times$ (order $q^3 - 1 = (q-1)v$). Define the canonical trace-zero hyperplane:
$$D := \Big\{i \in \mathbb{Z}/v\mathbb{Z} : \operatorname{Tr}_{\mathbb{F}_{q^3}/\mathbb{F}_q}(\alpha^i) = \alpha^i + \alpha^{q i} + \alpha^{q^2 i} = 0\Big\}.$$

**Theorem 311.1 (Singer Difference Set & Hall–Singer Multiplier-Invariance Corollary `[P]`):**
1. $D$ is an exact $(v, q+1, 1)$-difference set in $\mathbb{Z}/v\mathbb{Z}$: every nonzero residue $d \in (\mathbb{Z}/v\mathbb{Z}) \setminus \{0\}$ has a unique representation $d \equiv a - b \pmod v$ with $a, b \in D$. The $v$ translates $L_t := D + t \pmod v$ form the lines of the finite projective plane $PG(2, q)$, with $|L_t \cap L_{t'}| = 1$ for all $t \neq t'$.
2. Because the Frobenius automorphism $z \mapsto z^p$ commutes with $\operatorname{Tr}_{\mathbb{F}_{q^3}/\mathbb{F}_q}$, $\operatorname{Tr}(\alpha^{p i}) = (\operatorname{Tr}(\alpha^i))^p$, yielding **exact zero-shift multiplier invariance $p \cdot D \equiv D \pmod v$**.
3. **Syracuse Multiplier-Invariance Locks:**
   - **($q = 2^m$, $2D = D$):** On $PG(2, 2)$ ($v=7$), $PG(2, 4)$ ($v=21$), and $PG(2, 8)$ ($v=73$), $2^{-a} D \equiv D \pmod v$ for every $a \ge 0$. Hence for every compressed odd Syracuse map $x_{t+1} = (mx_t + d)/2^{a_t}$,
     $$x_{t+1} \in D \pmod v \iff m x_t + d \in D \pmod v,$$
     **completely independent of the 2-adic valuation $a_t$**.
   - **($q = 3^m$, $3D = D$; and $q = 5$, $5D = D$):** On $PG(2, 3)$ ($v=13$) and $PG(2, 9)$ ($v=91$), $x_t \in D \implies 3x_t + d \in 3D + d = D + d$, which meets $D$ in **exactly one point** $|(D+d)\cap D| = 1$ for every $d \not\equiv 0 \pmod v$. Identically, on $PG(2, 5)$ ($v=31$), $5D = D \implies 5x_t + 1 \in D + 1$, meeting $D$ in a unique point $y_*$. $\square$

**Exact Construction & Verification (`p1_singer_projective_planes.c`, `0` errors across all 9 planes):**

| Plane | $v$ | $k=q+1$ | $p$ | $3\mid v$ | $\operatorname{ord}_v(2)$ | Canonical Singer Difference Set $D$ ($pD=D$, `diff_err=0`, `inter_err=0`) |
|---|---:|---:|---:|:---:|---:|---|
| $PG(2, 2)$ | 7 | 3 | 2 | no | 3 | `{1, 2, 4}` |
| $PG(2, 3)$ | 13 | 4 | 3 | no | 12 | `{0, 1, 3, 9}` |
| $PG(2, 4)$ | 21 | 5 | 2 | **YES** | 6 | `{3, 6, 7, 12, 14}` |
| $PG(2, 5)$ | 31 | 6 | 5 | no | 5 | `{1, 5, 17, 22, 23, 25}` |
| $PG(2, 7)$ | 57 | 8 | 7 | **YES** | 18 | `{1, 6, 7, 9, 19, 38, 42, 49}` |
| $PG(2, 8)$ | 73 | 9 | 2 | no | 9 | `{17, 33, 34, 45, 53, 59, 63, 66, 68}` |
| $PG(2, 9)$ | 91 | 10 | 3 | no | 12 | `{0, 7, 19, 21, 57, 58, 63, 67, 80, 83}` |
| $PG(2, 11)$ | 133 | 12 | 11 | no | 18 | `{1, 11, 18, 29, 45, 50, 51, 53, 65, 96, 121, 125}` |
| $PG(2, 13)$ | 183 | 14 | 13 | **YES** | 60 | `{1, 8, 13, 27, 61, 67, 71, 104, 122, 139, 160, 168, 169, 171}` |

**Multiplier-Invariance Corollary Certification (`0` errors across `50,000` odd steps $\times$ 4 maps):**
- **`2D = D` survivor counts $|\{r \in D : mr+d \in D \pmod v\}|$:**
  - `PG(2, 2)` ($v=7$): `3x+1: 1/3` (only $r=1 \mapsto 4$, forcing $a_t \equiv 2 \pmod 3 \implies \mu^* = 2/1$ kill!), `3x-1: 2/3`, `3x+5: 2/3`, `5x+1: 1/3`.
  - **`PG(2, 4)` ($v=21$, $3\mid 21$):** `3x+1: 0/5`, `3x-1: 1/5`, `3x+5: 1/5`, `5x+1: 0/5` — **Universal 4-map DAG kill (`X0 = 0`)!** Because every element of $D = \{3, 6, 7, 12, 14\}$ is a multiple of $3$ or $7$, `3x+1` and `5x+1` admit **ZERO** steps $D \to D$, while `3x-1` ($12 \mapsto 14 \mapsto 20$) and `3x+5` ($3 \mapsto 14 \mapsto 5$) have max chain length `1` step!
  - `PG(2, 8)` ($v=73$): `3x+1: 3/9`, **`3x-1: 0/9` (0-step DAG!)**, `3x+5: 2/9`, **`5x+1: 0/9` (0-step DAG!)**.
- **`3D = D` and `5D = D` unique intersection points:**
  - `PG(2, 3)` ($v=13$): $|(D+1)\cap D| = 1$ at unique $y_* = 1$ (from $x_* = 0$).
  - `PG(2, 9)` ($v=91$): $|(D+1)\cap D| = 1$ at unique $y_* = 58$ (from $x_* = 19$).
  - `PG(2, 5)` ($v=31$, $5D=D$): $|(D+1)\cap D| = 1$ at unique $y_* = 23$ (from $x_* = 23$).

### 1.2 Exhaustive Zero-Float Karp Kill Census Across All Translates $D+t$ & Complements $\overline{D+t}$ (`[P]`+`[C]`+`[R]`)

For every $q \in \{2, 3, 4, 5, 7, 8, 9\}$, every translate $t \in \mathbb{Z}/v\mathbb{Z}$, and all 4 maps, we construct the exact coupled automaton $\bmod (v \cdot 2^M)$ on states $(r, u) \in S \times (\mathbb{Z}/2^M\mathbb{Z})_{\text{odd}}$ (handling $3 \mid v$ automatically without dividing by $m$, since $r' = (mr+d) \cdot 2^{-a} \bmod v$ only inverts $2$ and $\gcd(2, v) = 1$ universally). Transitions with $mu + d \equiv 0 \pmod{2^M}$ fan out across all $\operatorname{ord}_v(2)$ shift classes with exact sound lower-bound weight $M + j$. We certify kills with **zero floating-point arithmetic**:
1. Tarjan SCC detects DAGs ($\mu^* = \infty$, $X_0 = 0$);
2. Exact integer Karp computes $\mu^* = \text{num}/\text{den}$ and arbitrary-precision BigInt verifies $2^{\text{num}} > m^{\text{den}}$;
3. Bellman–Ford computes an **exact integer potential $\Phi : V \to \mathbb{Z}$** independently checked on **100% of edges** for $\text{den} \cdot w(u, v) + \Phi(u) - \Phi(v) \ge \text{num}$ (`0` violations across all `930` kills);
4. Exact BigInt binary search computes the sharp finite-exception ceiling $X_0 = \max\{X \ge 0 : (mX+d)^{\text{den}} \ge 2^{\text{num}} X^{\text{den}}\}$ ($X_0 = 0$ for `3x-1`), followed by an exact finite-exception scan for all odd $x \le \min(X_0, 200{,}000)$.

| Plane | $v$ | Line / Comp Dens. | `3x+1` Lines (DAG) | `3x-1` Lines (DAG) | `3x+5` Lines (DAG) | `5x+1` Lines (DAG) | Complement Kills (4 maps) | Canonical $t=0$ Line ($D$) |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| $PG(2,2)$ | 7 | 42.9% / 57.1% | 4/7 (0) | 3/7 (0) | 3/7 (0) | 0/7 (0) | **2/28** (`3x-1`, `3x+5`) | `3x+1`: `2/1` ($X_0=1$) |
| $PG(2,3)$ | 13 | 30.8% / 69.2% | 8/13 (0) | 8/13 (0) | 8/13 (0) | 4/13 (0) | **1/52** (**`3x+1`**) | `3x+1`: `2/1`; `3x+5,5x+1`: `5/2` |
| $PG(2,4)$ | 21 | 23.8% / 76.2% | 15/21 (4) | 15/21 (4) | 15/21 (4) | 14/21 (4) | **2/84** (`3x-1`, `3x+5`) | **ALL 4 MAPS: DAG ($X_0=0$)** |
| $PG(2,5)$ | 31 | 19.4% / 80.6% | 24/31 (4) | 24/31 (7) | 24/31 (4) | 19/31 (4) | 0/124 | `3x+1,3x+5`: `2/1`; `5x+1`: `3/1` |
| $PG(2,7)$ | 57 | 14.0% / 86.0% | 47/57 (1) | 47/57 (0) | 47/57 (1) | 47/57 (2) | 0/228 | `3x+1`: `2/1`; `3x+5`: `3/1`; `5x+1`: DAG |
| $PG(2,8)$ | 73 | 12.3% / 87.7% | 63/73 (4) | 62/73 (5) | 61/73 (7) | 54/73 (3) | 0/292 | `3x-1, 5x+1`: **DAG ($X_0=0$)** |
| $PG(2,9)$ | 91 | 11.0% / 89.0% | 80/91 (4) | 80/91 (6) | 80/91 (3) | 69/91 (5) | 0/364 | **ALL 4 MAPS KILLED** (`7/1`, `47/6`, `5/1`, `4/1`) |
| **Total** | — | — | **241/293** | **239/293** | **238/293** | **207/293** | **5/1,172** | **`930` kills, `0` $\Phi$ violations** |

**Theorem 311.2 (High-Density `69.23%` Projective-Plane Line-Avoidance Kill on `3x+1` & Exact Upward-Orbit Transversal Mechanism `[P]`+`[C]`):**
The five high-density complement kills certified across all `1,172` complement instances are:
1. **`3x+1` on `PG(2, 3)` $\overline{D+12}$ (`69.23%` density = 9/13 residues):** $\mu^* = 2/1$ ($2^2 > 3^1$), $M = 3$, $X_0 = 1$, `exc = 1` (solely the trivial fixed point $1 \to 1$). **Proof mechanism:** The $a = 1$ upward map $U(x) = (3x+1)/2 \equiv 8x + 7 \pmod{13}$ partitions $\mathbb{Z}/13\mathbb{Z}$ into **four disjoint cycles**: fixed point $\{12\}$ plus three 4-cycles $\{0,7,4,6\}$, $\{1,2,10,9\}$, $\{3,5,8,11\}$. The shifted Singer line $D + 12 = \{12, 0, 2, 8\}$ is an **exact transversal** hitting every single one of these four $U$-orbits in **exactly one point** (`12`, `0`, `2`, `8`), severing every $a = 1$ loop and forcing $\mu^* = 2/1$ via verified integer potential $\Phi$!
2. **`3x-1` on `PG(2, 4)` $\overline{D+19}$ (`76.19%` density = 16/21 residues):** $\mu^* = 5/3$ ($2^5 = 32 > 27 = 3^3$), $M = 3$, $X_0 = 0$, `exc = 0` (zero positive integer cycles at all). Mechanism: $3 \mid 21$ eliminates all 7 multiples of $3$ from any cycle, and $D+19 = \{1,4,5,10,12\}$ hits the remaining upward orbits mod $21$ (including the fixed point $1 \mapsto 1$).
3. **`3x+5` on `PG(2, 4)` $\overline{D+10}$ (`76.19%` density = 16/21 residues):** $\mu^* = 5/3$, $M = 3$, $X_0 = 28$, `exc = 2` (fixed point `{5}` and the exact tight $K=3$ witness `{19, 31, 49}` with $S/K = 5/3$ and $x_{\min} = 19 \le 28$; see Part 4!).
4. **`3x-1` on `PG(2, 2)` $\overline{D+6}$ (`57.14%` density, a 4-point Fano hyperoval):** $\mu^* = 2/1$, $M = 3$, $X_0 = 0$, `exc = 0`.
5. **`3x+5` on `PG(2, 2)` $\overline{D+5}$ (`57.14%` density, a 4-point Fano hyperoval):** $\mu^* = 2/1$, $M = 3$, $X_0 = 5$, `exc = 2` (fixed points `{1}` and `{5}`).

**Refutation (`[R]`):** Complement kills vanish identically (`0/1,056`) for all $q \ge 5$ ($v \ge 31$, density $\ge 80.65\%$). As $q$ grows, a single projective line of size $q + 1 = O(\sqrt{v})$ cannot hit all $a=1$ upward cycles mod $v$ (and even when $3 \mid v$, the surviving $2v/3$ residues still carry unblocked $a=1$ orbits).

### 1.3 Projective-Collinearity Census (`500,000` Independent 60-Bit Odd Seeds, 128-Bit Overflow-Free)

For three distinct uniform points in $PG(2, q)$, the exact random collinearity probability is $\frac{q-1}{q^2+q-1} = \frac{1}{q+2+1/(q-1)}$ (asymptotically $1/(q+2)$), while the all-triples (repeats allowed) baseline is $\frac{v+(v-1)(q+1)}{v^2}$. Measured on stationary triples $(x_1, x_2, x_3) \bmod v$:

| Plane ($v$, $3\mid v$) | RandDist ($1/(q+2)$) | `3x+1` DistColl (Ratio) | `3x-1` DistColl (Ratio) | `3x+5` DistColl (Ratio) | `5x+1` DistColl (Ratio) |
|---|---:|---:|---:|---:|---:|
| $PG(2,2)$ (`7`, no) | `0.20000` (`0.2500`) | `0.11719` (**`0.586x`**) | `0.09002` (**`0.450x`**) | `0.09010` (**`0.450x`**) | `0.13567` (**`0.678x`**) |
| $PG(2,3)$ (`13`, no) | `0.18182` (`0.2000`) | `0.23254` (**`1.279x`**) | `0.19810` (`1.090x`) | `0.16921` (`0.931x`) | `0.25243` (**`1.388x`**) |
| $PG(2,4)$ (`21`, YES) | `0.15789` (`0.1667`) | `0.12170` (`0.771x`) | `0.13143` (`0.832x`) | `0.13109` (`0.830x`) | `0.25605` (**`1.622x`**) |
| $PG(2,5)$ (`31`, no) | `0.13793` (`0.1429`) | `0.13948` (`1.011x`) | `0.17344` (`1.257x`) | `0.13953` (`1.012x`) | `0.15823` (`1.147x`) |
| $PG(2,7)$ (`57`, YES) | `0.10909` (`0.1111`) | `0.14200` (**`1.302x`**) | `0.16722` (**`1.533x`**) | `0.12541` (`1.150x`) | `0.08776` (`0.804x`) |
| $PG(2,8)$ (`73`, no) | `0.09859` (`0.1000`) | `0.13955` (**`1.415x`**) | `0.15055` (**`1.527x`**) | `0.15132` (**`1.535x`**) | `0.07751` (`0.786x`) |
| $PG(2,9)$ (`91`, no) | `0.08989` (`0.0909`) | `0.09138` (`1.017x`) | `0.09196` (`1.023x`) | `0.09095` (`1.012x`) | `0.10563` (`1.175x`) |
| $PG(2,11)$ (`133`, no) | `0.07634` (`0.0769`) | `0.06752` (`0.884x`) | `0.06194` (`0.811x`) | `0.06343` (`0.831x`) | `0.05701` (`0.747x`) |
| $PG(2,13)$ (`183`, YES) | `0.06630` (`0.0667`) | `0.06037` (`0.911x`) | `0.06077` (`0.917x`) | `0.06294` (`0.949x`) | `0.06056` (`0.913x`) |

Notice the exact collineation-conjugacy symmetry on $PG(2, 2)$ and $PG(2, 4)$: because $5 \equiv 2 \cdot (-1) \pmod 7$ and $5 \equiv 2^4 \cdot (-1) \pmod{21}$ while $2D = D$ on both planes, `3x-1` and `3x+5` are **exact collineation conjugates** on $PG(2,2)$ (`0.09002` vs. `0.09010`) and $PG(2,4)$ (`0.13143` vs. `0.13109`). On `5x+1` mod $7$, `AllColl = 0.63184` (`1.238x` random `0.51020`) because $(5x+1)/2 \equiv 6x+4 \pmod 7$ is an involution ($6^2 \equiv 1 \pmod 7$), creating massive degenerate $x_3 \equiv x_1 \pmod 7$ repeats whenever $a_1=a_2=1$, even while distinct-triple collinearity is suppressed to `0.678x`!

---

## Part 2: Steiner Triple Systems $STS(v)$ & Projective-Plane Oval/Hyperoval Confinement (`p2_steiner_triples.c`)

### 2.1 Exact Construction & Verification of Six Steiner Triple Systems (`0` Errors)

| System | $v$ | Triples $b=v(v-1)/6$ | Construction | Pair-Cover Err | $2$-Automorphism |
|---|---:|---:|---|---:|:---:|
| $STS(7) = PG(2,2)$ | 7 | 7 | Cyclic `{1,2,4}` mod 7 | `0` | **YES** |
| $STS(9) = AG(2,3)$ | 9 | 12 | Affine lines of $\mathbb{F}_3^2$ ($x \leftrightarrow (x\bmod 3, \lfloor x/3\rfloor)$); **proven non-cyclic (`0` cyclic solutions)** | `0` | no |
| $STS(13)$-cyc | 13 | 26 | Cyclic `{0,1,4}`, `{0,2,7}` mod 13 | `0` | no |
| $STS(15) = PG(3,2)$ | 15 | 35 | Cyclic `{0,1,4}`, `{0,2,8}` + short `{0,5,10}` mod 15 | `0` | **YES** |
| $STS(19)$-cyc | 19 | 57 | Cyclic `{0,1,4}`, `{0,2,9}`, `{0,5,11}` mod 19 | `0` | no |
| $STS(21)$-cyc | 21 | 70 | Cyclic `{0,1,5}`, `{0,2,10}`, `{0,3,9}` + short `{0,7,14}` mod 21 | `0` | **YES** |

### 2.2 Exact Fano Anti-Collinearity & $AG(2,3)$ Vertical-Line Locking Theorems (`[P]`+`[C]`)

**Theorem 311.3 (Fano $STS(7)$ Equal-Valuation Anti-Collinearity Theorem `[P]`):**
In $STS(7) = PG(2, 2)$ ($D = \{1, 2, 4\} \pmod 7$), three distinct residues $(r_1, r_2, r_3) \bmod 7$ form a Steiner triple iff $(r_3 - r_2)/(r_2 - r_1) \in \{2, 4\} \pmod 7$ (the non-identity quadratic residues mod $7$, checked directly across all 6 permutations of $\{1, 2, 4\}$). Along any Syracuse map $T_{m, d}$ ($7 \nmid m$, $m \in \{3, 5\}$), whenever two consecutive valuations satisfy $a_1 \equiv a_2 \pmod 3$, subtracting $x_2 \equiv (mx_1+d)2^{-a_1}$ from $x_3 \equiv (mx_2+d)2^{-a_2} \pmod 7$ cancels $d$ and yields
$$\frac{x_3 - x_2}{x_2 - x_1} \equiv m \cdot 2^{-a_1} \in \{3, 5, 6\} \pmod 7,$$
because both $m = 3$ and $m = 5$ are **quadratic non-residues mod $7$** while $2^{-a_1} \in \{1, 2, 4\}$ is a quadratic residue. Therefore, **no distinct equal-valuation triple ($a_1 \equiv a_2 \pmod 3$) can EVER be a Fano line / $STS(7)$ triple on `3x+1`, `3x-1`, `3x+5`, or `5x+1`**. Verified with **`0` hits across `489,952` equal-valuation distinct triples** (`148,881` + `148,577` + `148,874` + `43,620`). $\square$

**Theorem 311.4 ($AG(2,3)$ Vertical-Line Locking & Valuation-Parity Dichotomy `[P]`):**
Under $x \mapsto (x \bmod 3, \lfloor x/3 \rfloor) \in \mathbb{F}_3^2$, the 12 lines of $AG(2, 3) = STS(9)$ split into 3 vertical lines $L_c = \{c, c+3, c+6\}$ ($x \equiv c \pmod 3$) and 9 non-vertical lines (each meeting all three mod-3 classes $\{0, 1, 2\}$).
1. On **all `3x+d` maps ($3 \nmid d$)**, every post-step iterate $x_t$ ($t \ge 1$) satisfies $x_t \not\equiv 0 \pmod 3$. Hence **ZERO** stationary triples $(x_1, x_2, x_3)$ can ever lie on any of the 9 non-vertical lines (`0` errors across `1,500,000` seeds + `5,943` cycle steps); **100%** of closed $AG(2,3)$ triples lie on $\{1,4,7\}$ and $\{2,5,8\}$. On `3x+1`, staying in $L_1=\{1,4,7\}$ forces $a_t$ even ($\ge 2$, unconditional Karp kill, $\mu^* = 2/1$), whereas $L_2=\{2,5,8\}$ absorbs $a_t$ odd ($\ge 1$, OPEN), producing an exact `1 : 7.83` vertical imbalance (`2,389` vs. `18,700` hits); on `3x-1` and `3x+5` ($d \equiv -1 \pmod 3$), negation flips the dichotomy cleanly (`18,766` vs. `2,333`, and `18,675` vs. `2,365`), killing $L_2$ and leaving $L_1$ open.
2. On **`5x+1`**, $x \equiv 1 \pmod 3 \implies 5x+1 \equiv 0 \pmod 3$, so **both $L_0=\{0,3,6\}$ and $L_1=\{1,4,7\}$ are 0-step DAG kills** (`0` hits on `{1,4,7}` across `500,000` seeds!), while the forced $1 \to 0$ transition feeds non-vertical lines (`92,552` hits, boosting distinct closure to **`1.635x`** random!). $\square$

**500,000-Seed Stationary Steiner-Triple Closure Census (`P(hit | pairwise distinct)` vs. random `1/(v-2)`):**

| System ($v$) | Random `1/(v-2)` | `3x+1` (Ratio) | `3x-1` (Ratio) | `3x+5` (Ratio) | `5x+1` (Ratio) |
|---|---:|---:|---:|---:|---:|
| $STS(7) = PG(2,2)$ (`7`) | `0.20000` | `0.11710` (`0.585x`) | `0.08999` (`0.450x`) | `0.08949` (`0.447x`) | `0.13671` (`0.684x`) |
| $STS(9) = AG(2,3)$ (`9`) | `0.14286` | `0.08135` (`0.569x`) | `0.08147` (`0.570x`) | `0.08109` (`0.568x`) | `0.23358` (**`1.635x`**) |
| $STS(13)$-cyc (`13`) | `0.09091` | `0.05334` (`0.587x`) | `0.05276` (`0.580x`) | `0.04033` (`0.444x`) | `0.17694` (**`1.946x`**) |
| $STS(15) = PG(3,2)$ (`15`) | `0.07692` | `0.08368` (`1.088x`) | `0.04344` (`0.565x`) | `0.09548` (`1.241x`) | `0.20403` (**`2.652x`**) |
| $STS(19)$-cyc (`19`) | `0.05882` | `0.04013` (`0.682x`) | `0.03656` (`0.621x`) | `0.04954` (`0.842x`) | `0.02596` (`0.441x`) |
| $STS(21)$-cyc (`21`) | `0.05263` | `0.01988` (`0.378x`) | `0.02194` (`0.417x`) | `0.02164` (`0.411x`) | `0.08331` (**`1.583x`**) |

*(AG(2,3) 12-line zero-float Karp kill census: `7/12` killed (`1` DAG) on each of `3x+1`, `3x-1`, `3x+5`; `5/12` killed (`2` DAGs: $L_0, L_1$) on `5x+1`.)*

### 2.3 Bruck–Singer Multiplier-Invariant Oval & Hyperoval Confinement (`[P]`+`[C]`)

**Theorem 311.5 (Bruck–Singer Multiplier-Invariant Oval & Hyperoval Theorem `[P]`):**
Let $D \subset \mathbb{Z}/v\mathbb{Z}$ be our canonical trace-zero Singer difference set ($pD = D$).
1. **Oval $O := -D \pmod v$ (size $q+1$):** For any projective line $D + t$, $-a \in D + t \iff a + b \equiv -t \pmod v$ ($a, b \in D$). If $a_1 + b_1 \equiv a_2 + b_2 \pmod v$ with $a_1 \neq a_2$, then $a_1 - a_2 \equiv b_2 - b_1 \not\equiv 0 \pmod v$; uniqueness of nonzero differences in $D$ forces $a_1 = b_2$ and $a_2 = b_1$, so at most 2 elements of $-D$ lie on any line $D + t$. Thus $O = -D$ is an exact $(q+1)$-oval with $p \cdot O = O$.
2. **Hyperoval $H := (-D) \cup \{0\}$ (size $q+2$ for even $q = 2^m$):** When $q = 2^m$, $2D = D$ and $0 \notin D$ ($\operatorname{Tr}(1)=1$), so every tangent line $D - 2a = D - d$ ($d \in D$) passes through the common nucleus $0 = d - d$. Thus $H = (-D) \cup \{0\}$ is an exact $(q+2)$-hyperoval satisfying **$2 \cdot H = H \pmod v$** (for $q=2$, $H = \{0,3,5,6\} = \overline{D}$). $\square$

**Exhaustive Zero-Float Karp Kill Census on All Translates $-D+s$ and $H+s$ (`q = 2, 3, 4, 5`, 4 maps; `0` $\Phi$ violations):**

| Plane ($v$) | Object (Size) | `3x+1` (DAG) | `3x-1` (DAG) | `3x+5` (DAG) | `5x+1` (DAG) | Canonical $s=0$ Status |
|---|---|---:|---:|---:|---:|---|
| $PG(2,2)$ (`7`) | Oval $-D+s$ (`3`) | 3/7 (0) | 4/7 (0) | 4/7 (0) | 1/7 (0) | `3x-1`: `2/1` ($X_0=0$); `3x+5`: `2/1` ($X_0=5$) |
| $PG(2,2)$ (`7`) | Hyperoval $H+s$ (`4`) | 0/7 (0) | 1/7 (0) | 1/7 (0) | 0/7 (0) | Coincides with complements $\overline{D+t}$ |
| $PG(2,3)$ (`13`) | Oval $-D+s$ (`4`) | 8/13 (0) | 8/13 (0) | 8/13 (0) | 5/13 (0) | `3x-1`: `2/1` ($X_0=0$); `3x+5`: `5/2` ($X_0=1$) |
| $PG(2,4)$ (`21`) | Oval $-D+s$ (`5`) | 15/21 (4) | 15/21 (4) | 15/21 (4) | 12/21 (4) | **`3x+1, 3x-1, 3x+5`: DAG ($X_0=0$)** |
| $PG(2,4)$ (`21`) | Hyperoval $H+s$ (`6`) | 14/21 (4) | 13/21 (4) | 13/21 (4) | 10/21 (4) | **`3x+1, 3x-1, 3x+5`: DAG ($X_0=0$, 28.6% dens.!)** |
| $PG(2,5)$ (`31`) | Oval $-D+s$ (`6`) | 24/31 (7) | 24/31 (4) | 24/31 (7) | 17/31 (2) | `3x-1`: `2/1` ($X_0=0$) |
| **Total** | **Ovals / Hyperovals** | **50/72** / **14/28** | **51/72** / **14/28** | **51/72** / **14/28** | **35/72** / **10/28** | **`187/288` Ovals (`36` DAG) + `52/112` Hyperovals (`16` DAG)** |

---

## Part 3: Mutually Orthogonal Latin Squares (MOLS) Slope-Collapse & Terras $Q_k^{(q,d)}$ Orthomorphism Defect (`p3_mols_latin_squares.c`)

### 3.1 Exact $(p-1)$-MOLS Slope-Collapse Theorem (`[P]`+`[C]`)

For odd prime $p$, the $p-1$ Latin squares $L_a(x, y) := (ax + y) \bmod p$ ($1 \le a \le p-1$) form a complete set of $(p-1)$-MOLS (verified exhaustively for all $p \in \{5, 7, 11, 13, 17, 19, 23\}$ with `0` Latin or orthogonality errors).

**Theorem 311.6 (MOLS Slope-Collapse Dichotomy `[P]`):**
Let $p \nmid m$ be an odd prime, $o_p := \operatorname{ord}_p(2)$, and $x_{t+1} = (mx_t + d)/2^{a_t}$. Then
$$L_a(x_t, x_{t+1}) \equiv (a + m \cdot 2^{-a_t}) x_t + d \cdot 2^{-a_t} \pmod p.$$
1. **Exact $o_p$ Resonant Slopes ($a \in \{-m \cdot 2^{-k} \bmod p : 0 \le k < o_p\}$):** Whenever $a_t \equiv k \pmod{o_p}$, the coefficient of $x_t$ vanishes identically, collapsing $L_a(x_t, x_{t+1})$ to the **deterministic constant symbol** $s_* = d \cdot 2^{-k} \pmod p$ regardless of $x_t$. Under $\mathbb{P}(a_t = j) = 2^{-j}$ and uniform $x_t \bmod p$, the stationary symbol distribution has a massive spike at $s_*$:
   $$P(s_*) = \pi_k + \frac{1 - \pi_k}{p}, \qquad P(s \neq s_*) = \frac{1 - \pi_k}{p}, \qquad \pi_k = \begin{cases} \dfrac{2^{o_p-k}}{2^{o_p}-1} & (1 \le k < o_p), \\[6pt] \dfrac{1}{2^{o_p}-1} & (k = 0). \end{cases}$$
   In particular, for $k = 1$, $P(s_*) > \frac{1}{2} + \frac{1}{2p}$ universally, shattering MOLS orthogonality.
2. **Exact $(p-1) - o_p$ Non-Resonant (Flat) Slopes:** $a + m \cdot 2^{-a_t} \not\equiv 0 \pmod p$ for every $a_t \ge 1$, so $L_a(x_t, x_{t+1})$ remains **exact uniform** on $\mathbb{Z}/p\mathbb{Z}$ with maximal entropy $H(L_a) = \log_2 p$.
3. **Edge Case ($p = 5$ on `5x+1`):** Because $5 \equiv 0 \pmod 5$, $x_{t+1} \equiv 2^{-a_t} \pmod 5$ is independent of $x_t$, so $a x_t + x_{t+1}$ has `0` resonant slopes on uniform $x_0$ (`100%` flat, `H = 2.32192` vs. $\log_2 5 = 2.32193$). $\square$

**Exact 500,000-Step Verification (`13,500,000` resonant-step checks across 4 maps $\times$ 7 primes, **`0` errors**!):**

| Prime $p$ | $o_p$ | Split (Res / Flat) | `3x+1` $P_{\max}(k{=}1)$ (Th.) | `3x+1` $H(k{=}1)$ (Th.) | `3x+1` $\overline{H}_{\text{res}}$ (Th.) | `3x+1` $\overline{H}_{\text{flat}}$ | $\log_2 p$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| **5** | 4 | 4 / 0 (100% res.*) | `0.62630` (`0.62667`) | `1.70085` (`1.69986`) | `2.10932` (`2.10931`) | — | `2.32193` |
| **7** | **3** | **3 / 3 (50% split)** | **`0.63253`** (`0.63265`) | **`1.89859`** (`1.89819`) | `2.39180` (`2.39265`) | **`2.80734`** | `2.80735` |
| **11** | 10 | 10 / 0 (100% res.) | `0.54464` (`0.54590`) | `2.50692` (`2.50240`) | `3.32300` (`3.32256`) | — | `3.45943` |
| **13** | 12 | 12 / 0 (100% res.) | `0.53766` (`0.53857`) | `2.65335` (`2.64990`) | `3.57439` (`3.57412`) | — | `3.70044` |
| **17** | **8** | **8 / 8 (50% split)** | **`0.53018`** (`0.53126`) | **`2.87664`** (`2.87215`) | `3.86567` (`3.86511`) | **`4.08743`** | `4.08746` |
| **19** | 18 | 18 / 0 (100% res.) | `0.52532` (`0.52632`) | `2.97750` (`2.97322`) | `4.14360` (`4.14367`) | — | `4.24793` |
| **23** | **11** | **11 / 11 (50% split)** | **`0.52100`** (`0.52197`) | **`3.13475`** (`3.13034`) | `4.33540` (`4.33521`) | **`4.52354`** | `4.52356` |

*(\*On `5x+1` at $p=5$, all 4 slopes are flat with $\overline{H}_{\text{flat}} = 2.32192$; `3x-1`, `3x+5`, and `5x+1` for $p \ge 7$ match the theoretical $P_{\max}$, $H(k=1)$, $\overline{H}_{\text{res}}$, and $\overline{H}_{\text{flat}}$ to 3–4 decimal places identically.)*

Concrete `p = 7` (`3x+1`) 6-MOLS showcase ($\log_2 7 = 2.80735$ bits):
- **3 Collapsed (Resonant) MOLS:** $a=2$ ($k=1, s_*=4$): $P_{\max} = 0.63253$, $H = 1.89859$; $a=1$ ($k=2, s_*=2$): $P_{\max} = 0.38935$, $H = 2.54287$; $a=4$ ($k=0, s_*=1$): $P_{\max} = 0.26519$, $H = 2.73393$.
- **3 Flat (Non-Resonant) MOLS:** $a \in \{3, 5, 6\}$: $P_{\max} = 0.14354$–$0.14361$ (vs. $1/7 = 0.14286$), $H = 2.80734$–$2.80735$ bits!

### 3.2 Terras Bijection $Q_k^{(q,d)}$ Orthomorphism Defect & Universal 2-to-1 Near-Orthomorphism Theorem (`[P]`+`[C]`+`[R]`)

Recall that a bijection $\pi$ on a finite abelian group $(G, *)$ is an **orthomorphism (complete mapping)** iff $\phi(x) := \pi(x) * x^{-1}$ is also a bijection.
- **Hall–Paige Obstruction on $(\mathbb{Z}/2^k\mathbb{Z}, +)$ (`[P]`+`[R: Hall–Paige 1955]`):** Summing $\phi(x) = \pi(x) - x$ over $\mathbb{Z}/2^k\mathbb{Z}$ gives $\sum \phi(x) \equiv 0 \pmod{2^k}$, whereas any bijection satisfies $\sum_{y=0}^{2^k-1} y = 2^{k-1}(2^k-1) \equiv 2^{k-1} \not\equiv 0 \pmod{2^k}$ (verified for $k=1..14$, `0` errors). Thus **ZERO** bijections on $(\mathbb{Z}/2^k\mathbb{Z}, +)$ ($k \ge 1$) are ever orthomorphisms.
- **Existence on $(\mathbb{F}_2^k, \oplus)$ ($k \ge 2$):** Multiplication $x \mapsto \alpha x$ in $\mathbb{F}_{2^k}$ ($\alpha \notin \{0, 1\}$) IS an exact XOR-orthomorphism (`|Im| = 2^k`, density `1.00000`, verified explicitly for $k = 2..14$, `0` errors).

**Theorem 311.7 (Terras $Q_k^{(q,d)}$ 2-Adic Orthomorphism-Defect & Universal 2-to-1 Near-Orthomorphism Theorem `[P]`):**
For any odd $q, d$ and any $k \ge 1$, let $Q_k^{(q,d)} : \{0, \dots, 2^k-1\} \to \{0, \dots, 2^k-1\}$ be the Terras parity-vector bijection.
1. **Universal Parity & $2^{k-1}$-Shift Invariance (Refuting XOR-Orthomorphism `[R]`):** Bit $0$ of $Q_k(x)$ equals $x \bmod 2$ identically, and $Q_k(x + 2^{k-1}) \equiv Q_k(x) + 2^{k-1} \pmod{2^k}$. Hence **both** $Q_k(x) \oplus x$ and $Q_k(x) - x \bmod 2^k$ are always even with every image value having **even multiplicity $\ge 2$**, capping image density at **$\le 1/2$** for all $k \ge 1$ (`Q_k` is **NEVER** an XOR-orthomorphism!).
2. **Bit-1 Dichotomy & Dyadic Stratum Law:** For all even $x$, $Q_k(2u) = 2 Q_{k-1}(u)$ (`0` errors, $k=1..14$), so $Q_k(x) \oplus x \equiv Q_k(x) - x \equiv 0 \pmod 4$. For all odd $x$, bit $1$ of $Q_k(x) \oplus x$ equals $\frac{q+d}{2} \bmod 2$:
   - **If $q + d \equiv 0 \pmod 4$ (`3x+1`, `3x+5`):** $Q_k(x) \oplus x \equiv Q_k(x) - x \equiv 0 \pmod 4$ for **100% of inputs**, imposing the hard cap **$\text{density} \le 1/4$** ($k \ge 2$).
   - **If $q + d \equiv 2 \pmod 4$ (`3x-1`, `5x+1`):** Every nonzero $x$ with $r = v_2(x) \le k-2$ satisfies $v_2(Q_k(x) \oplus x) = v_2(Q_k(x) - x) = r + 1$ **identically** (`0` errors, $k=1..14$), separating all dyadic strata disjointly and forcing **exactly `2` fixed points** $\{0, 2^{k-1}\}$ for every $k \ge 1$ (`0` errors!).
3. **Exact Odd Negation-Translate Identity (`3x-1` vs. `3x+1`):** Because $Q_k^{(3,-1)}(x) = Q_k^{(3,+1)}(2^k - x)$ and $2^k - x = x \oplus (2^k - 2)$ for all odd $x$,
   $$Q_k^{(3,-1)}(x) \oplus x = \big(Q_k^{(3,+1)}(2^k - x) \oplus (2^k - x)\big) \oplus (2^k - 2),$$
   explaining why `3x+1` and `3x-1` have **bit-for-bit identical odd XOR image sizes** for all $k=1..14$ (`0` errors), while the shift by $2^k-2 \equiv 2 \pmod 4$ separates `3x-1`'s odd image from its even image.
4. **Universal 2-to-1 Near-Orthomorphism Theorem on $(\mathbb{Z}/2^k\mathbb{Z}, +)$:** Whenever **$q \equiv 1 \pmod 4$ and $d \equiv 1 \pmod 4$** (`5x+1`, `5x+5`, `9x+1`, `13x+1`), shifting $x' = x + 2^{k-2}$ flips bit $k-2$ of $Q_k(x)$ AND flips bit $k-1$ iff $v_{k-2}(x)$ is even (because $\frac{q^{s+1}+d}{2} \equiv \frac{1+d}{2} \equiv 1 \pmod 2$ for $v$ even, and $\frac{q^s - d - (q-1)v}{2} \equiv \frac{2-q-d}{2} \equiv 0 \pmod 2$ for $v$ odd). Under **subtraction** in $\mathbb{Z}/2^k\mathbb{Z}$, both cases give $(Q_k(x') - x') - (Q_k(x) - x) \equiv 2^{k-1} \pmod{2^k}$ (via a borrow carry in the $v$-odd case!). By induction on $k$, **$Q_k^{(q,d)}(x) - x \bmod 2^k$ is an EXACT 2-to-1 surjection onto ALL $2^{k-1}$ even residues for EVERY $k \ge 1$ (`DensSub = 0.50000`, `MaxM = 2`)** — achieving the sharpest near-orthomorphism allowed by Hall–Paige! Under **XOR**, the missing borrow carry causes the $v$-odd case to collide, collapsing `DensXOR` to `0.09418` by $k=14$! $\square$

**Exact Terras Orthomorphism-Defect Census (`k = 1..14`, vs. random baselines `1-1/e = 0.63212`, parity-locked `0.43233`, mod-4-locked `0.24542`):**

| $k$ ($2^k$) | `3x+1` XOR / Sub (`MaxM=Fix`) | `3x-1` XOR / Sub (`Fix=2`) | `3x+5` XOR / Sub (`Fix=8` $k\ge 4$) | **`5x+1` XOR / Sub (`Fix=2`)** |
|---:|---:|---:|---:|---:|
| 2 (`4`) | `0.2500` / `0.2500` (`4`) | `0.5000` / `0.5000` (`2`) | `0.2500` / `0.2500` (`4`) | `0.5000` / **`0.5000` (`MaxM=2`)** |
| 4 (`16`) | `0.1875` / `0.2500` (`10`) | `0.3750` / `0.3125` (`6`) | `0.2500` / `0.1875` (`8`) | `0.3125` / **`0.5000` (`MaxM=2`)** |
| 6 (`64`) | `0.1250` / `0.1875` (`22`) | `0.2500` / `0.2188` (`12`) | `0.1875` / `0.1719` (`12`) | `0.2031` / **`0.5000` (`MaxM=2`)** |
| 8 (`256`) | `0.1133` / `0.1602` (`44`) | `0.1953` / `0.1641` (`26`) | `0.1602` / `0.1406` (`14`) | `0.1406` / **`0.5000` (`MaxM=2`)** |
| 10 (`1,024`) | `0.1045` / `0.1387` (`68`) | `0.1621` / `0.1338` (`38`) | `0.1397` / `0.1240` (`20`) | `0.1172` / **`0.5000` (`MaxM=2`)** |
| 12 (`4,096`) | `0.0913` / `0.1240` (`96`) | `0.1370` / `0.1179` (`56`) | `0.1250` / `0.1106` (`30`) | `0.1028` / **`0.5000` (`MaxM=2`)** |
| **14 (`16,384`)** | **`0.0811` / `0.1108` (`144`)** | **`0.1191` / `0.1057` (`78`)** | **`0.1106` / `0.1013` (`36`)** | **`0.0942` / `0.5000` (`MaxM=2`)** |

*(Additional verification for $k=1..12$: `5x+5`, `9x+1`, `13x+1` ALL achieve exact 2-to-1 `0.50000` (`MaxM = 2`, `0` errors), whereas `5x-1` ($d \equiv 3 \pmod 4$) collapses to `0.07178` (`MaxM = 64`) at $k=12$!)*

---

## Part 4: Complete `404`-Cycle (`3x+d`) + `3`-Cycle (`5x+1`) Incidence Atlas & Honest Barrier (`p4_404_cycles_designs.c`)

### 4.1 Exact Dataset & Projective-Plane / Cap / Steiner Cycle Atlas

Recovered exact **`404` primitive `3x+d` cycles** (`d` odd in `[-299, 299]`, $3\nmid d$, `5,943` odd elements, `max K = 89`, `max x = 2,277,097`) + **`3` `5x+1` cycles** (`{1,3}`, `{13,33,83}`, `{17,43,27}`, `8` elements).

| Plane ($v$) | Pure Line `3x+d` ($D+0$) | Line-Avoid `3x+d` | Pure Oval / Hyperoval | Pure Coll ($\ge 3$ pts) | Global Cap $\ge 3$ (Max / Lim) | Pure Line / Comp (`5x+1`) |
|---|---:|---:|---:|---:|---:|---:|
| $PG(2,2)$ (`7`) | 47/404 (`16`) | 90/404 | 48 / 90 | 47 (`0`) | 43 (**`4/4`**: `3x-217`) | 2/3 / 3/3 |
| $PG(2,3)$ (`13`) | 23/404 (`0`) | 177/404 | 27 / — | 23 (`6`) | 30 (**`4/4`**: `3x+25`) | 3/3 / 3/3 |
| $PG(2,4)$ (`21`) | 26/404 (`0`) | 302/404 | 24 / 44 | 29 (`9`) | 49 (`5/6`: `3x+83`) | 2/3 / 3/3 |
| $PG(2,5)$ (`31`) | 22/404 (`2`) | 293/404 | 24 / — | 22 (`1`) | 37 (`5/6`: `3x+13`) | 2/3 / 3/3 |
| $PG(2,7)$ (`57`) | 18/404 (`2`) | 369/404 | 20 / — | 18 (`4`) | 54 (`6/8`) | 1/3 / 3/3 |
| $PG(2,8)$ (`73`) | 21/404 (`0`) | 366/404 | 17 / 17 | 21 (`6`) | 33 (`6/10`) | 1/3 / 3/3 |
| $PG(2,9)$ (`91`) | 14/404 (`2`) | 377/404 | 18 / — | 14 (`0`) | 55 (`6/10`) | 2/3 / 3/3 |

- **Notable Cycle Witnesses:** Longest pure Singer-line cycle in $PG(2,2)$: `3x-139 (K=14, S=22, xmin=1931)` on $D+2$ (and `3x-23 (K=12, S=19, xmin=2263)` on canonical $D+0$); in $PG(2,4)$: `3x+13 (K=5, S=8, xmin=211)` on $D+15$; longest pure oval in $PG(2,4)$: `3x+233 (K=8, S=13, xmin=1111)`.
- **Gate-0 Exact Calibration & Tightness Witness (`0` contradictions for $x_{\min} > X_0$):**
  - `3x-1 PG(2,2)` $\overline{D+6}$ ($X_0=0$): `0` same-map cycles, `18/404` other `3x+d` cycles avoid $D+6$.
  - `3x+5 PG(2,2)` $\overline{D+5}$ ($X_0=5$): `0` same-map $K\ge 2$ cycles, `25/404` other `3x+d` cycles.
  - `3x+1 PG(2,3)` $\overline{D+12}$ ($X_0=1$): `0` same-map $K\ge 2$ cycles, **`34/404`** other `3x+d` cycles avoid $D+12$.
  - `3x-1 PG(2,4)` $\overline{D+19}$ ($X_0=0$): `0` same-map cycles, `28/404` other `3x+d` cycles.
  - **`3x+5 PG(2,4)` $\overline{D+10}$ ($\mu^*=5/3, X_0=28$):** `0` violations for $x_{\min} > 28$, **`1` exact tightness witness with $x_{\min} \le 28$**: `3x+5 (K=3, S=5, xmin=19) {19, 31, 49}` (achieving **$S/K = 5/3 = \mu^*$** identically, with `{19, 31, 49} mod 21 = {19, 10, 7}` disjoint from $D+10=\{13,16,17,1,3\}$!), plus `35/404` other `3x+d` cycles avoiding $D+10$.
- **Steiner Triple Cycle Audit (`404` cycles, `5,943` steps):** `0/404` pure-closed on $STS(7), STS(9), STS(13), STS(15), STS(21)$; **`1/404` pure-$STS(19)$-closed witness**: `3x+5 (K=3, S=5, xmin=23) {23, 37, 29}` ($\equiv \{4, 18, 10\} = \{0,5,11\} + 18 \pmod{19}$). Cycle-atlas checks of Theorems 311.3 & 311.4: Fano equal-valuation `1,837` checks (`0` errors); $AG(2,3)$ hits: `111` vertical, **`0` non-vertical** (`0` errors).

### 4.2 MOLS Transversal & Collapsed-Slope Cycle Audit (`p = 5, 7, 11, 13`; `23,772` steps, `0` errors)

| Prime $p$ ($o_p$, Res/Flat) | $K=p$ Cycles | Full Transversals (Res vs. Flat) | Partial Transversals $K\ge 3$ (Res vs. Flat) | 1-Symbol Collapse (Res vs. Flat) | Mean Cycle Entropy (Res vs. Flat) |
|---|---:|---:|---:|---:|---:|
| `p=5` (`4`, 4/0) | 31 | 6 / — | 61 / — | 52 / — | `1.6599` / — |
| **`p=7` (`3`, 3/3)** | **36** | **`1` vs. `10` (`10x` suppression!)** | **`70` vs. `112`** | **`42` vs. `18` (`2.33x` boost!)** | **`1.8445` vs. `2.1822`** |
| `p=11` (`10`, 10/0) | 8 | 0 / — | 522 / — | 15 / — | `2.4228` / — |
| `p=13` (`12`, 12/0) | 5 | 0 / — | 800 / — | 20 / — | `2.5210` / — |

---

## Honest Epistemic Barrier (`[H]`) — Sealing Continent 311 (`Test 338`)

Continent 311 is **100% closed** with **seven verified `[P]` theorems**, **`1,169` zero-float integer-potential Karp kills** (`925` projective lines, `5` high-density projective complements, `187` ovals, `52` hyperovals, plus `26` $AG(2,3)$ lines — `0` $\Phi$ violations), **`0` Gate-0 contradictions**, and a sharp exact **2-to-1 near-orthomorphism classification** distinguishing `5x+1` ($q \equiv 1, d \equiv 1 \pmod 4$) from `3x+d`.

**Why Incidence Geometry & Designs Cannot Close Global `3x+1` Cycle Exclusion (`[H]`):**
1. **Density-Collapse Barrier on Projective Lines & Ovals:** Although `925/1,172` Singer lines and `187/288` ovals yield unconditional zero-float Karp kills, each line/oval covers only $(q+1)/(q^2+q+1) = O(1/\sqrt{v}) \to 0$ of the state space. Conversely, high-density complement kills $\overline{D+t}$ **succeed only at tiny planes $q \in \{2, 3, 4\}$** (`69.23%` on `3x+1 PG(2,3)` via an exact 4-point transversal of the four $(3x+1)/2$ orbits mod 13, and `76.19%` on `3x-1, 3x+5 PG(2,4)` aided by $3 \mid 21$), and **vanish identically (`0/1,056`) for all $q \ge 5$**. Any single projective line of size $q + 1$ leaves $\ge 80\%$ of $\mathbb{Z}/v\mathbb{Z}$ untouched, where unblocked $a = 1$ upward cycles mod $v$ survive.
2. **Modular Locality Barrier:** Every combinatorial structure here—$PG(2, q)$ lines/ovals/caps, $STS(v)$ triples, $(p-1)$-MOLS slopes, and finite-$k$ Terras bijections $Q_k^{(q,d)}$—depends only on $x_t \bmod v$ or $x_t \bmod 2^k$. As established across prior continents, no finite-modulus partition can forbid a hypothetical global `3x+1` cycle that visits multiple residue classes across $\mathbb{Z}/v\mathbb{Z}$ while maintaining $\sum a_t / K < \log_2 3$. In particular, `34/404` real `3x+d` cycles sit cleanly inside $\overline{D+12}$ of $PG(2,3)$ and `377/404` avoid at least one Singer line of $PG(2,9)$, proving that finite incidence avoidance cannot separate generic `3x+d` cycles from `3x+1` without using the global arithmetic constraint $d = 1$.
3. **Orthomorphism-to-Orbit Disconnect:** Even though `5x+1` achieves the sharp Hall–Paige ceiling (`DensSub = 0.50000`, exact 2-to-1 on $2\mathbb{Z}/2^k\mathbb{Z}$) while `3x+1` collapses (`0.1108` by $k=14$ with `144` fixed points), both maps exhibit identical finite-step local parity randomness (and `5x+1` in fact HAS nontrivial cycles `{1,3}`, `{13,33,83}`, `{17,43,27}` while `3x+1` conjecturally has none). Thus 2-adic near-orthomorphism of $Q_k$ measures carry-cancellation rigidity mod $2^k$, not global cycle non-existence.

---

# Wave 161B-B — Continent 312 (Elimination Filter Test 339)
## Discrete Gabor / Zak Transform, Mutually Unbiased Bases (MUBs), Welch-Bound Frames & Quantum Frame Potentials on Collatz Dynamics

**Epistemic Legend:** `[P]` = Rigorous mathematical proof; `[C]` = Exact / certified computational verification (exact integer / Gaussian-integer arithmetic or `< 1e-12` unitary cross-checks across all four C11 binaries); `[R]` = Explicit refutation of a plausible hypothesis or folklore conjecture; `[H]` = Honest epistemic barrier / scope limit.

---

## Executive Summary & Gate-0 Assessment

Continent 312 opens a 100% virgin time-frequency and quantum-frame domain (`0` prior entries across Continents 1–311 for `gabor`, `zak transform`, `mutually unbiased`, `welch bound`, `sic-povm`, `frame potential`) by analyzing Collatz Terras bijections $Q_k^{(q,d)}$, Syracuse valuation profiles, Collatz Schreier graphs $\mathcal{G}_p(q,d)$, and the complete `404 + 3` real-cycle corpus through four exact lenses: the finite Weyl–Heisenberg group $H_N$ & discrete Zak transform $Z_{L,M}$, complete sets of Mutually Unbiased Bases (MUBs) in $\mathbb{C}^p$ and $\mathbb{C}^{2^k}$, Benedetto–Fickus frame potentials $\mathrm{FP}_t$ & Zauner SIC-POVMs / Welch-bound Equiangular Tight Frames (ETFs), and the complete `407`-cycle real-cycle atlas. All four C11 programs (`p1_zak_gabor_wh.c`, `p2_mub_alltop_schreier.c`, `p3_welch_sic_frame_potential.c`, `p4_404_cycles_gabor_mub_welch.c`) compile cleanly with `-O2 -Wall -Wextra -Werror -std=c11 -lm` and replay end-to-end via `replay.sh` (`exit 0`, build `1,471 ms`, run `1,894 ms`, total `3,365 ms`, `0` errors).

### Headline Theorems `[P]`, Exact Certifications `[C]`, and Refutations `[R]`

1. **Exact Zak–DFT Factorization, Universal $d$-Dilation Isospectrality `[P]`, & Refutation of Universal Nyquist Condition-Number Equality `[R]` (`p1_zak_gabor_wh.c`):**
   - **Theorem 1.1 `[P]` (Universal $d$-Dilation Isospectrality):** Because $T_{q,d}(dx) = d\,T_{q,1}(x)$ and odd $d$ preserves parity, $Q_k^{(q,d)}(dx \bmod 2^k) = Q_k^{(q,1)}(x)$ for **every** odd $q, d \in \mathbb{Z}$ and $k \ge 1$ (`0` fails across $3 \times 6 \times 9$ maps/levels). In particular $Q_k^{(q,-d)}(-x) = Q_k^{(q,+d)}(x)$ induces exact Zak-magnitude and ambiguity-modulus isospectrality (`max_err <= 6.66e-16`), making **every** Zak-magnitude, Gabor frame-bound, and Weyl–Heisenberg frame-potential invariant on $Q_k^{(q,d)}$ completely blind to $d$ (and hence unable to separate `3x+1` from `3x-1` or `3x+5`).
   - **Theorem 1.2 `[P]` (Exact Zak–DFT Factorization, Cyclotomic Odd-$n$ Non-Vanishing, & Nyquist Floor):** For $N = LM = 2^\ell \cdot 2^t$, $|Z_{L,M} Q_k^{(q,d)}(m,n)| = L\,|\widehat{Q_t^{(q,d)}}(q^{-\omega_\ell(m)} n \bmod M)|$ for $n \neq 0$. At every odd $n$, $\mathbb{Q}$-linear independence of $\{1, \zeta_M, \dots, \zeta_M^{M/2-1}\}$ unconditionally forbids $Z_{L,M} Q_k(m,n) = 0$; exhaustively across all `225 / 225` $(map, k, \ell)$ configs ($k = 2\dots 10$), $Q_k^{(q,d)}$ has **`0` exact Zak zeros** (always a complete Riesz Gabor basis!). Parity preservation forces $|Z_{L,M} Q_k(m, M/2)| = L\sqrt{M}/2$, yielding the universal square-lattice Gabor condition-number lower bound $\kappa(S_{Q_{2r}}) \ge (2^r + 1 - 2^{1-r})^2$.
   - **Refutation 1.3 `[R]` (Shattering of Universal Nyquist Equality):** Although all five maps hit $(2^r + 1 - 2^{1-r})^2$ with exact equality through $r = 5$ (`20.25`, `76.5625`, `284.765625`, `1084.87890625`), **equality shatters at $t = 6$ for `5x+1` (`2.3179x` at $n=3$) and `7x+1` (`1.8988x` at $n=21$), and at $t = 8$ for `3x+1`/`3x+5` (`1.8468x` at $n=99/185$)**, propagating monotonically to all higher $t$ via $\widehat{Q_{t+1}}(2n) = \sqrt{2}\,\widehat{Q_t}(n)$.
   - **Theorem 1.4 `[P]` (Parity Selection & Dyadic Valuation Annihilation):** Signed parity windows $(-1)^{b_j(x)}$ satisfy $Z_{L,M} f_j(m,n) = 0$ unless $v_2(n) = k-1-j$ (`0` violations), while truncated Syracuse $v_2$-vectors on $N = LM$ suffer **$(L-1)(M-1)$ exact Zak zeros** (`49 / 64 = 76.56%` at $8 \times 8$), collapsing their critical Gabor frame and spiking ambiguity sidelobes to `0.9913` (`PAPR_off = 63.87` vs. Haar `7.80`).

2. **Exact Prime-MUB Stabilizer Exclusion `[P]`, $2$-Design Blindness Refutation `[R]`, & Dyadic Mod-4/Mod-8 Clifford Dichotomy `[P]` (`p2_mub_alltop_schreier.c`):**
   - **Theorem 2.1 `[P]` (Affine Clifford Action & Prime-MUB Stabilizer Exclusion):** On $\mathbb{C}^p$ ($p \ge 5$, $p \nmid q$), both Collatz Schreier branches act as exact Clifford operators permuting Wootters–Fields quadratic-chirp MUBs (`max_err = 5.59e-16`), and the **unique** MUB stabilizer eigenvector of $A_p(q,d)$ is $\psi_{0,0}$ if $p \nmid d$ (`1` hit) or $\{\psi_{0,0}, e_0\}$ if $p \mid d$ (`2` hits, e.g., `3x+5` at $p=5$; `0` violations across `36` $(p, q, d)$ checks).
   - **Refutation 2.2 `[R]` ($2$-Design Purity Blindness & MUB Entropy Inversion):** Because complete MUBs form a complex projective $2$-design, the collision-entropy / purity sum $\sum_{m,j} p_{m,j}^2 \equiv 2$ is **identically constant on every pure state** (`max_err = 2.71e-14`), hence totally blind; moreover, for $d \ge 4$, MUB stabilizer states ($H_{\mathrm{sum}} = d\ln d$) lie **above** the Haar average $(d+1)(H_d - 1)$, refuting naive "MUB = minimum-entropy" heuristics in favor of the Wu–Yu–Mølmer bound $(d+1)\ln\frac{d+1}{2}$.
   - **Theorem 2.3 `[P]` (Dyadic Mod-4 / Mod-8 Clifford Linearity Classification — Breaking Sign-Flip Isospectrality!):** Over $\mathbb{F}_2^k$ (verified in 100% exact Gaussian-integer arithmetic, `0` fails), the cyclic $d$-isospectrality of Stage 1 **shatters**: $b_2^{(q,d)}$ has quadratic coefficient $\frac{d+1}{2} \bmod 2$ (independent of $q$!). Thus at $k=3$, $P_{Q_3^{(q,d)}}$ is an exact $3$-qubit Clifford CNOT gate (`8/8` Fourier MUBs preserved) **iff $d \equiv 3 \pmod 4$** (like `3x-1`), whereas `3x+1`, `3x+5`, `5x+1`, `7x+1` ($d \equiv 1 \pmod 4$) are non-Clifford (`4/8` Fourier MUBs). At $k=4$, Fourier-MUB survival splits cleanly into `{4, 8, 16}` (`0/64` failures: `16/16` iff $d \equiv 7 \pmod 8$ and $q \equiv \pm 1 \pmod 8$, e.g., `7x-1`, `9x-1`).

3. **Exact Half-Period Coherence Floors `[P]`, Real-Fiducial Parity-Zero Obstruction `[P]`, & `19.5x` Paley Difference-Set Amplification (`p3_welch_sic_frame_potential.c`):**
   - **Theorem 3.1 `[P]` (Terras Half-Period Collinear Collapse & $1/2$ Coherence Floor):** Because $Q_k(x + 2^{k-1}) = Q_k(x) \oplus 2^{k-1}$, the phase-encoded Terras fiducial $\frac{1}{\sqrt{2^k}}\omega_{2^k}^{Q_k(x)}$ is anti-periodic ($T_{2^{k-1}}\psi = -\psi$), forcing **exact coherence collapse $\mu \equiv 1.000000$**; and the centered Terras fiducial $\tilde{Q}_k$ has exact lag-$2^{k-1}$ ambiguity $A_{\tilde{Q}_k}(2^{k-1}, 0) = -\frac{1}{2} - \frac{3}{2(4^k - 1)}$, unconditionally locking $\mu \ge \frac{1}{2} + \frac{3}{2(4^k-1)}$ (`0.50588`, `0.50147`, `0.50037` exact!).
   - **Theorem 3.2 `[P]` (Real-Fiducial Parity-Zero Obstruction):** For every $d \equiv 2 \pmod 4$ and every real $\psi_0 \in \mathbb{R}^d$, $A_{\psi_0}(d/2, d/2) \equiv 0$, forcing $\mathrm{FP}_2 / \mathrm{FP}_2^{\mathrm{Welch}} \ge 1 + \frac{d-1}{2d(d^2-2)} > 1$ (`0/400` random real fails; `0/127` real-cycle fails).
   - **Paley Quadratic-Residue ETF Amplification (`[C]`):** Zero-float modular autocorrelation checks (`gram_err <= 8.53e-14`) reveal that `3x+1` odd-orbit residue windows hit an exact $(19, 9, 4)$-Paley Cyclic Difference Set (Welch ETF) at rate **`0.80%`** (`16/2000`) — **`19.5x` above the exact random rate `0.0411%`** — because upward steps ($a_t = 1$) multiply $x + 1$ by $3/2 \in \mathrm{QR}_{19}$, trapping runs inside $\mathrm{QR}_{19} - 1$ or $\mathrm{NQR}_{19} - 1$.

4. **Complete `404 + 3` Real-Cycle Atlas: Universal $K=3$ Zero-Mean SIC Realization `[P]`, Exact Alltop Cubic Cycle `3x-115`, & Paley-ETF Lock-In on Record Cycle `3x+253` (`p4_404_cycles_gabor_mub_welch.c`):**
   - **Theorem 4.1 `[P]` ($d=3$ Raw-vs-Centered SIC Dichotomy):** Across all `22` real $K=3$ cycles, **`0 / 22`** uncentered $v_2$-profiles achieve Zauner SIC equality (strict positivity kills $a_0 a_1 a_2 = 0$), whereas **`22 / 22` (`100%`)** of **centered** $v_2$-profiles achieve **exact Zauner SIC-POVM equality** ($\mathrm{FP}_2 / W_2 = 1.000000$, $\mu / \mu_W = 1.000000$) because every real zero-mean unit vector in $\mathbb{R}^3$ has DFT on the Hesse/Zauner circle $\frac{1}{\sqrt{2}}(0, e^{i\theta}, e^{-i\theta})$; exactly **`3 / 22`** (arithmetic-progression valuations, e.g., `3x+37`, $x_{\min}=23, a=(1,2,3)$) simultaneously saturate the Wu–Yu–Mølmer entropic lower bound ($H_{\mathrm{MUB}} = 4\ln 2 = 1.0000 \times \mathrm{WYM}$).
   - **Exact Alltop Cubic Real Cycle (`[C]`):** On `3x-115` ($K=5, x_{\min}=227$), the rank permutation $[0, 1, 3, 4, 2] \equiv 3t^3 + 4t^2 + 4t \pmod 5$ turns the rank-phase waveform into an **exact Alltop cubic-phase fiducial** ($\mathrm{FP}_2 / W_2 = 27/25 = 1.080000$, $\mu/\mu_W = \sqrt{6/5} = 1.095445$).
   - **Theorem 4.2 `[P]` (Quadratic-Residue Paley-ETF Lock-In):** Across `407` cycles $\times$ `10` moduli, **`34` exact nontrivial Cyclic Difference Set (Welch ETF)** realizations occur (`20` at $N=7$, `10` at $N=11$, `1` Singer $(13,4,1)$ on `3x+281`, `1` shifted Paley $(19,9,4)$ on `3x+239`, and `2` exact $(23,11,5)$ Paley ETFs on `3x+23` ($K=26$) and the **corpus record cycle `3x+253` ($K=89, x_{\min}=13$)**!). Whenever $p \equiv 23 \pmod{24}$ divides $d$, both $2, 3 \in \mathrm{QR}_p$ unconditionally trap every cycle element inside a single Paley quadratic coset.

**Gate-0 Verdict `[H]`:** **NO Gate-0 `3x+1` cycle or divergence elimination filter (`0` new obstructions isolating `d = +1`).** Every cyclic Zak/Gabor and WH frame-potential invariant on $Q_k^{(q,d)}$ is provably $d$-isospectral; the dyadic MUB Clifford dichotomy separates $d \bmod 4$ (grouping `3x+1` with cycle-rich `3x+5`, `3x+37`, `3x+253`); and every real-cycle frame/MUB/ETF statistic of `3x+1` sits seamlessly inside the `3x+d` family.

---

## Part 1: Finite Weyl–Heisenberg Group, Discrete Zak Transform, & Gabor Frames (`p1_zak_gabor_wh.c`)

### 1.1 Exact Zak Diagonalization, $d$-Dilation Isospectrality, & Factorization Law `[P]`

For $N = LM$, the unitary discrete Zak transform $(Z_{L,M} f)(m,n) = \frac{1}{\sqrt{M}} \sum_{r=0}^{M-1} f(m + rL)\,\omega_M^{-rn}$ diagonalizes the critical Gabor frame operator $S_g f = \sum_{r=0}^{M-1}\sum_{s=0}^{L-1} \langle f, M_{sM} T_{rL} g \rangle M_{sM} T_{rL} g$ as $(Z_{L,M} S_g f)(m,n) = N\,|Z_{L,M} g(m,n)|^2\,(Z_{L,M} f)(m,n)$ (`[C]` verified at $N=16, 4\times 4$, `max_err = 1.241e-16`). Hence the optimal Gabor frame bounds are $A = N \min |Z_{L,M} g|^2$, $B = N \max |Z_{L,M} g|^2$, and completeness holds iff $Z_{L,M} g$ is nowhere zero.

**Theorem 1.1 `[P]` (Universal $d$-Dilation Isospectrality of Terras Permutations).** For odd $q, d \in \mathbb{Z}$, $T_{q,d}(dx) = d\,T_{q,1}(x)$ for all $x \in \mathbb{Z}$, and since $2 \nmid d$, $d\,T_{q,1}^j(x) \equiv T_{q,1}^j(x) \pmod 2$ for every $j \ge 0$. Therefore:
$$Q_k^{(q,d)}(d\,x \bmod 2^k) = Q_k^{(q,1)}(x) \qquad \forall\,x \in \mathbb{Z}/2^k\mathbb{Z},\; \forall\,k \ge 1.$$
Because $x \mapsto d^{-1} x \bmod 2^k$ is an automorphism of $\mathbb{Z}/2^k\mathbb{Z}$, it permutes Zak coordinates $(m,n) \mapsto (d^{-1} m \bmod L, d n \bmod M)$ up to unimodular phase and permutes ambiguity lags $(\tau, \nu) \mapsto (d^{-1}\tau, d\nu)$. In particular ($d = -1$), $|Z_{L,M} Q_k^{(q,-d)}(m,n)| = |Z_{L,M} Q_k^{(q,+d)}(-m \bmod L, n)|$ and $A_{Q_k^{(q,-d)}}(\tau, \nu) = A_{Q_k^{(q,+d)}}(-\tau, -\nu)$, with identical modulus pointwise. $\square$
- **Certification `[C]`:** `0` pointwise failures across $q \in \{3,5,7\}$, $d \in \{-1,3,5,7,13,29\}$, $k = 2\dots 10$; `|Z|` duality error `1.110e-16`; `A_f` duality error `6.661e-16`; truncated $v_2(3x+1)$ vs. $v_2(3x-1)$ Zak duality error `2.220e-16`.

**Theorem 1.2 `[P]` (Exact Zak–DFT Factorization, Cyclotomic Non-Vanishing, & Nyquist Floor).** Let $N = 2^k = LM$ ($L = 2^\ell, M = 2^t$, $1 \le \ell < k$). Since $T^\ell(m + rL) = T^\ell(m) + q^{\omega_\ell(m)} r$ with $\alpha_m := q^{\omega_\ell(m)}$ odd, the low $\ell$ bits of $Q_k^{(q,d)}(m+rL)$ are fixed at $Q_\ell(m)$ while the upper $t$ bits equal $Q_t(\alpha_m r + \beta_m \bmod M)$. Substituting $y = \alpha_m r + \beta_m \bmod M$ yields:
$$Z_{L,M} Q_k^{(q,d)}(m, 0) = \sqrt{M}\,Q_\ell^{(q,d)}(m) + \frac{N(M-1)}{2\sqrt{M}}, \qquad \left|Z_{L,M} Q_k^{(q,d)}(m, n)\right| = L\,\left|\widehat{Q_t^{(q,d)}}\big(\alpha_m^{-1} n \bmod M\big)\right| \;\;(n \neq 0).$$
1. *Cyclotomic Odd-$n$ Non-Vanishing:* Because $Q_k(x + 2^{k-1}) = Q_k(x) \oplus 2^{k-1}$, for odd $n$ only bit $k-1$ survives, giving $\sqrt{M}\,Z_{L,M} Q_k(m,n) = 2^{k-1} \sum_{r=0}^{M/2-1} (2 b_{k-1}(m+rL) - 1)\,\zeta^r$ where $\zeta = \omega_M^{-n}$ is a primitive $M$-th root of unity. Since $[\mathbb{Q}(\zeta_{2^t}):\mathbb{Q}] = M/2$, $\{1, \zeta, \dots, \zeta^{M/2-1}\}$ is $\mathbb{Q}$-linearly independent with all coefficients $\pm 1 \neq 0$; hence $Z_{L,M} Q_k(m,n) \neq 0$ unconditionally for all odd $n$.
2. *Universal Nyquist Floor:* Since $b_0(y) = y \bmod 2$, even $y$ map bijectively onto $\{0,2,\dots,M-2\}$ and odd $y$ onto $\{1,3,\dots,M-1\}$, forcing $\sum_{y=0}^{M-1}(-1)^y Q_t(y) = -M/2$ and $|Z_{L,M} Q_k(m, M/2)| = L\sqrt{M}/2$ identically for all $m, q, d$. Comparing against $Z_{\max}(n=0)$ at $Q_\ell(m) = L-1$ yields, for square $L = M = 2^r$:
$$\kappa\big(S_{Q_{2r}^{(q,d)}}\big) \ge \left(2^r + 1 - 2^{1-r}\right)^2. \qquad \square$$

### 1.2 Exact Zak-Zero Audit, Parity/Valuation Annihilation, & Refutation of Universal Nyquist Equality

**Table 1.1: Square-Lattice $N = 2^{2r}$ Terras $Q_k^{(q,d)}$ Zak Zeros & Gabor Condition Numbers (`p1_zak_gabor_wh.c`, `0/225` exact integer Zak zeros across all $k=2\dots 10, 1 \le \ell < k$)**

| $k$ ($L \times M$) | Map(s) | Exact Zeros (`int`/`flt`) | $A_{\mathrm{low}}$ | $B_{\mathrm{high}}$ | $\kappa = B/A$ | Exact Nyquist Floor | RandPerm $\kappa$ (`zero%`) |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `4` (`4x4`) | All 5 (`3x±1,3x+5,5x+1,7x+1`) | `0 / 0` | `2.0645e-1` | `4.1806` | `20.25` | `20.2500` | `283.11` (`24%`) |
| `6` (`8x8`) | All 5 | `0 / 0` | `9.5988e-2` | `7.3491` | `76.56` | `76.5625` | `5,023.28` (`12%`) |
| `8` (`16x16`) | All 5 | `0 / 0` | `4.7151e-2` | `13.427` | `284.77` | `284.7656` | `119,266` (`4%`) |
| `10` (`32x32`) | All 5 | `0 / 0` | `2.3472e-2` | `25.464` | `1,084.88` | `1,084.8789` | `236,067` (`0%`) |

**Refutation 1.3 `[R]` (Shattering of Universal Nyquist Equality at $t = 6, 8$):** While Table 1.1 shows all five maps hitting the Nyquist floor through $t = 5$ ($M = 32$), the dyadic DFT propagation identity $\widehat{Q_{t+1}}(2n) = \sqrt{2}\,\widehat{Q_t}(n)$ (`[P]`, since bit $t$ cancels at even frequencies) implies that any non-Nyquist dip below $\sqrt{M}/2$ permanently breaks Nyquist equality for all higher $t$:

**Table 1.2: Exact Threshold Where $\min_{n \neq 0}|\widehat{Q_t^{(q,1)}}(n)|$ Breaks the Nyquist Floor $\sqrt{M}/2$ (`p1_zak_gabor_wh.c`)**

| $t$ ($M = 2^t$) | $\mathrm{Nyq} = \sqrt{M}/2$ | `3x+1` $\min|\widehat{Q_t}|$ ($n$, ratio) | `5x+1` $\min|\widehat{Q_t}|$ ($n$, ratio) | `7x+1` $\min|\widehat{Q_t}|$ ($n$, ratio) |
| :---: | :---: | :---: | :---: | :---: |
| `3..5` (`8..32`) | `1.414..2.828` | exact Nyq (`1.0000x`) | exact Nyq (`1.0000x`) | exact Nyq (`1.0000x`) |
| `6` (`64`) | `4.000000` | `4.00000` ($n=32$, `1.0000x`) | **`2.62732`** ($n=3$, **`2.3179x`**) | **`2.90285`** ($n=21$, **`1.8988x`**) |
| `7` (`128`) | `5.656854` | `5.65685` ($n=64$, `1.0000x`) | `3.71560` ($n=6$, `2.3179x`) | **`3.87229`** ($n=61$, **`2.1341x`**) |
| `8` (`256`) | `8.000000` | **`5.88676`** ($n=99$, **`1.8468x`**) | `5.25464` ($n=12$, `2.3179x`) | `5.47624` ($n=122$, `2.1341x`) |

**Theorem 1.4 `[P]` (Parity Selection & Valuation Annihilation):**
1. For any signed depth-$j$ parity window $f_j(x) = (-1)^{b_j(x)}$ ($\ell \le j < k$), anti-periodicity $f_j(m + (r + 2^{j-\ell})L) = -f_j(m+rL)$ forces $Z_{L,M} f_j(m,n) = 0$ unless $v_2(n) = k-1-j$ (`0` violations at $k=4,6,8$: e.g., $k=8, j=7 \implies 128/256$ zeros; $j=6 \implies 192/256$; $j \le 4 \implies 240/256$).
2. For truncated odd-residue valuation vectors $v_2^{(k)}(i)$ on $N = 2^{k-1} = LM$, $L - 1$ residue classes $m \not\equiv m_* \pmod L$ have constant $v_2$ independent of $r$, forcing **$(L-1)(M-1)$ exact Zak zeros** (`49 / 64` at $8 \times 8$ across `3x+1`, `3x-1`, `3x+5`, `5x+1`), driving $\kappa = \infty$, $\max_{\text{off}}|A| = 0.991303$, and $\mathrm{PAPR}_{\mathrm{off}} = 63.874$ (vs. Haar `7.802`, centered $Q_6$ `16.274` with `0` Zak zeros and $\kappa = 437.02$).

---

## Part 2: Mutually Unbiased Bases in $\mathbb{C}^p$ & $\mathbb{C}^{2^k}$, Alltop Frames, & Clifford Scrambling (`p2_mub_alltop_schreier.c`)

### 2.1 Prime MUBs, Alltop Equiangularity, & Unconditional Stabilizer Exclusion `[P]`

For all 10 odd primes $p \in \{3, 5, 7, 11, 13, 17, 19, 23, 29, 31\}$, complete sets of $p+1$ Wootters–Fields MUBs ($\{e_j\}$ plus $\psi_{a,b}(x) = \frac{1}{\sqrt{p}}\omega_p^{ax^2+bx}$) pass exact orthogonality/unbiasedness to `max_err = 1.332e-15`, and Alltop cubic-phase frames $\{\frac{1}{\sqrt{p}}\omega_p^{x^3+ax^2+bx}\}$ ($p \ge 5$) satisfy exact coherence $\mu = 1/\sqrt{p}$ (`max_err = 2.776e-16`, ratio $\sqrt{(p+1)/p}$ shrinking from `1.0954` at $p=5$ to `1.0160` at $p=31$).

**Theorem 2.1 `[P]` (Affine Clifford Action & Prime-MUB Stabilizer Exclusion).** Every affine bijection $x \mapsto \alpha x + \beta$ on $\mathbb{F}_p$ acts as a Clifford operator permuting the $p+1$ MUBs via $\psi_{a,b}(\alpha x + \beta) = \omega_p^{a\beta^2+b\beta}\,\psi_{a\alpha^2,\,2a\alpha\beta+b\alpha}(x)$ (`max_err = 5.594e-16`). For the Collatz Schreier operator $A_p(q,d) = P_{E_0} + P_{E_1}$ ($E_0(x) = 2^{-1}x$, $E_1(x) = 2^{-1}(qx+d)$) with $p \ge 5, p \nmid q$:
- No Fourier vector $\psi_{0,b}$ ($b \neq 0$) is fixed ($2^{-1}b \not\equiv b \pmod p$);
- No quadratic-chirp vector $\psi_{a,b}$ ($a \neq 0$) is an eigenvector because $4^{-1} a \not\equiv a \pmod p$ for $p \ge 5$, and even if $p \mid (q^2-1)$ the sum cannot vanish because $-1 \notin \{\omega_p^k\}$ for odd $p$;
- A computational vector $e_j$ is an eigenvector iff $E_0(j) = E_1(j) = j \iff j = 0$ and $p \mid d$.
Hence the exact MUB eigenvector count of $A_p(q,d)$ is **`1`** ($\{\psi_{0,0}\}$) when $p \nmid d$, and **`2`** ($\{\psi_{0,0}, e_0\}$) when $p \mid d$ (`0 / 36` violations across $p = 5\dots 31$ and 4 maps). $\square$

**Refutation 2.2 `[R]` ($2$-Design Purity Blindness & Entropic Hierarchy):** Complete $d+1$ MUBs form a complex projective $2$-design, forcing $\sum_{m=0}^d \sum_{j=0}^{d-1} p_{m,j}^2 \equiv 2$ for **every** pure state (`max_err = 2.709e-14`), refuting collision-entropy sums as pure-state discriminators. Jensen's inequality on $I_2 = 2$ gives the Wu–Yu–Mølmer lower bound $H_{\mathrm{sum}}(\psi) \ge (d+1)\ln\frac{d+1}{2}$, whereas MUB states sit at $d\ln d$ — **above** Haar random $(d+1)(H_d - 1)$ for all $d \ge 4$. Empirically, nontrivial symmetrized Schreier eigenvectors closely track Haar states (`p=13`: `H/WYM = 1.1186` vs. Haar `1.1196`, `I3 = 0.4004` vs. `0.3988`; `p=29`: `3x+1` and `3x-1` give identical `1.0925` vs. Haar `1.0929`), whereas long odd-trajectory residue states (`N=2000` steps) converge toward the uniform Fourier MUB vector $\psi_{0,0}$ (`F_stab = 0.9907..0.9988`, `H/WYM = 1.2238` vs. uniform `1.2240` at $d=13$).

### 2.2 Exact Gaussian-Integer Dyadic MUBs ($\mathbb{C}^{2^k}$) & Mod-4/Mod-8 Clifford Dichotomy `[P]`

Using self-dual bases of $\mathbb{F}_{2^k}/\mathbb{F}_2$ ($k=2$: `[2,3]`; $k=3$: `[3,5,7]`; $k=4$: `[8,11,13,15]`), the symmetric spread matrices $S_\alpha[i,j] = \mathrm{Tr}(\alpha B_i B_j)$ generate complete sets of $2^k+1$ MUBs with entries in $\frac{1}{\sqrt{2^k}}\{1,-1,i,-i\}$, verified in **100% exact Gaussian-integer arithmetic** (`0` fails across all $(2^k+1)2^k$ vectors).

**Theorem 2.3 `[P]` (Mod-4 / Mod-8 Clifford Linearity Classification of $P_{Q_k^{(q,d)}}$).** Expanding $b_0, b_1, b_2$ over $\mathbb{F}_2^k$ gives $b_0(x) = x_0$, $b_1(x) = x_1 \oplus c_1 x_0$ ($c_1 = \frac{q+d}{2}\bmod 2$), and:
$$b_2^{(q,d)}(x) = x_2 \oplus c_1 x_1 \oplus (c_2 \oplus c_1) x_0 \oplus \left(\frac{d+1}{2} \bmod 2\right) x_0 x_1.$$
Thus: (i) for all $k \ge 2$ and odd $(q,d)$, the $4$ low-bit Fourier MUB states $\{\psi_{0,0..3}\}$ survive inside $\mathcal{B}_0$ (`0` fails); (ii) at $k = 2$, $S_4 = \mathrm{AGL}(2,\mathbb{F}_2)$ makes every permutation Clifford (`20/20`); (iii) at $k = 3$, $P_{Q_3^{(q,d)}}$ is an exact $3$-qubit Clifford CNOT gate (`8/8` Fourier MUBs preserved) **iff $d \equiv 3 \pmod 4$**, whereas $d \equiv 1 \pmod 4$ is non-Clifford (`4/8`); and (iv) at $k = 4$, Fourier-MUB survival takes exact values `4` ($d \equiv 1 \pmod 4$), `16` ($d \equiv 7 \pmod 8$ and $q \equiv \pm 1 \pmod 8$), or `8` (otherwise) — verified with **`0 / 64` failures**.

**Table 2.1: Exact Gaussian-Integer Dyadic MUB Scrambling by $P_{Q_k^{(q,d)}}$ vs. Random Permutations (`p2_mub_alltop_schreier.c`)**

| $k$ ($d$, MUB states) | Permutation | MUB Preserved | Non-Comp Preserved | Fourier Preserved | Mean $F_{\mathrm{stab}}$ | Mean $H/\mathrm{WYM}$ | Max Non-MUB Overlap |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `3` (`8`, `72`) | `3x+1`, `3x+5`, `7x+1` | `24 / 72` | `16 / 64` | `4 / 8` | `0.6562` | `1.1486` | `0.5625` |
| `3` (`8`, `72`) | **`3x-1` (Clifford!)** | `24 / 72` | `16 / 64` | **`8 / 8`** | `0.6250` | `1.1137` | `0.5000` |
| `3` (`8`, `72`) | **`5x+1`** | **`12 / 72`** | **`4 / 64`** | `4 / 8` | `0.5625` | `1.1198` | `0.5625` |
| `3` (`8`, `72`) | `RandPerm` (`20` avg) | `14.25 / 72` | `6.25 / 64` | `2.95 / 8` | `0.5883` | `1.1344` | `0.5594` |
| `4` (`16`, `272`) | `3x+1` | `24 / 272` | `8 / 256` | `4 / 16` | `0.4727` | `1.1215` | `0.7656` |
| `4` (`16`, `272`) | **`3x-1`** | **`32 / 272`** | **`16 / 256`** | **`8 / 16`** | `0.3633` | `1.1091` | `0.5000` |
| `4` (`16`, `272`) | `3x+5`, `7x+1` | `20 / 272` | `4 / 256` | `4 / 16` | `0.4014`/`0.3926` | `1.1116` | `0.6250` |
| `4` (`16`, `272`) | `5x+1` | `24 / 272` | `8 / 256` | `4 / 16` | `0.3984` | `1.1157` | `0.6250` |
| `4` (`16`, `272`) | `RandPerm` (`20` avg) | `17.05 / 272` | `1.05 / 256` | `1.05 / 16` | `0.3654` | `1.1146` | `0.6062` |

Notice the dramatic structural reversal: `3x+1` and `3x-1` are **100% isospectral** over cyclic $\mathbb{Z}/2^k\mathbb{Z}$ (Stage 1), yet split sharply over elementary abelian $\mathbb{F}_2^k$ (Stage 2) because binary carries in $x \mapsto (-x) \bmod 2^k = \bar{x} + 1$ break Clifford linearity!

---

## Part 3: Welch-Bound ETFs, Zauner SIC-POVMs, & Frame Potentials (`p3_welch_sic_frame_potential.c`)

### 3.1 Exact Calibration, Real-Fiducial Obstructions, & Terras Half-Period Coherence Walls `[P]`

Exact Zauner WH SIC-POVM fiducials in $d = 2$ (complex tetrahedron) and $d = 3$ (both non-negative $\frac{1}{\sqrt{2}}(1,1,0)$ and signed $\frac{1}{\sqrt{2}}(0,1,-1)$) calibrate to $\mathrm{FP}_1/W_1 = \mathrm{FP}_2/W_2 = \mu/\mu_W = 1.000000000000$ (`0` errors).

**Theorem 3.1 `[P]` (Real-Fiducial Parity-Zero Obstruction).** For any $d \equiv 2 \pmod 4$ and any real unit vector $\psi_0 \in \mathbb{R}^d$, pairing $x$ with $x + d/2$ gives $(-1)^{x+d/2} = -(-1)^x$ while $\psi_0(x)\psi_0(x+d/2)$ is symmetric, forcing $A_{\psi_0}(d/2, d/2) \equiv 0$. By Cauchy–Schwarz on the remaining $d^2 - 2$ nonzero lags (whose squared norms sum to $d-1$ by Moyal's identity),
$$\frac{\mathrm{FP}_2(\mathcal{F}_{\mathrm{WH}}(\psi_0))}{\mathrm{FP}_2^{\mathrm{Welch}}} \ge 1 + \frac{d-1}{2d(d^2-2)} > 1.$$
Certified across `400` random real vectors at $d \in \{2, 6, 10, 14\}$ (`max |A(d/2,d/2)| = 8.40e-17`, `0` floor fails; e.g., $d=2$ bound `1.125000`, observed min `1.125032`). $\square$

**Theorem 3.2 `[P]` (Terras Half-Period Collinear Collapse & Exact $1/2$ Coherence Wall).** From $Q_k^{(q,d)}(x + 2^{k-1}) = Q_k^{(q,d)}(x) \oplus 2^{k-1}$:
1. The phase-encoded fiducial $\psi_{\mathrm{ph}}(x) = \frac{1}{\sqrt{2^k}}\omega_{2^k}^{Q_k(x)}$ satisfies $T_{2^{k-1}}\psi_{\mathrm{ph}} = -\psi_{\mathrm{ph}}$, forcing $|A_{\psi_{\mathrm{ph}}}(2^{k-1}, 0)| = \mathbf{1}$ ($\mu \equiv 1.000000$, duplicate projective lines in its WH orbit!).
2. Decomposing centered $\tilde{Q}_k(x) = \tilde{u}(x) + 2^{k-2}(2b_{k-1}(x)-1)$ into half-periodic $\tilde{u}$ and anti-periodic $2b_{k-1}-1$ (orthogonal by bijection) yields the exact universal autocorrelation:
$$A_{\tilde{Q}_k}(2^{k-1}, 0) = -\frac{2\cdot 4^{k-1} + 1}{4^k - 1} = -\frac{1}{2} - \frac{3}{2(4^k - 1)} \implies \mu\big(\mathcal{F}_{\mathrm{WH}}(\tilde{Q}_k)\big) \ge \frac{1}{2} + \frac{3}{2(4^k - 1)}. \qquad \square$$

**Table 3.1: Weyl–Heisenberg Orbit Frame Potentials $\mathrm{FP}_t / W_t$ & Coherence (`p3_welch_sic_frame_potential.c`; Schur $\mathrm{FP}_1/W_1$ `max_err = 1.998e-15`; $d$-dilation $\mathrm{FP}_2$ invariance `3x+1`/`3x-1`/`3x+5` `max_err = 2.309e-14`)**

| Fiducial (dimension $d$) | $\mathrm{FP}_2 / W_2$ | $\mathrm{FP}_3 / W_3$ | $\mu$ | $\mu / \mu_{\mathrm{Welch}}$ | Structural Regime |
| :--- | :---: | :---: | :---: | :---: | :--- |
| Raw $Q_5$ `3x±1`/`3x+5` (`d=32`) | `5.3389` | `34.228` | `0.78495` | `4.5092` | DC-dominated ($\Theta(d)$ blowup) |
| Cent $Q_5$ `3x±1`/`3x+5` (`d=32`) | `1.4954` | `6.843` | **`0.50147`** | `2.8807` | Hits $\frac{1}{2}+\frac{3}{2046}$ wall! |
| Phase $Q_5$ `3x±1`/`3x+5` (`d=32`) | `3.1849` | `17.034` | **`1.00000`** | `5.7446` | Anti-periodic collinear collapse |
| Phase $Q_5$ `5x+1` (`d=32`) | `6.1875` | `40.176` | **`1.00000`** | `5.7446` | $2\times$ higher $\mathrm{FP}_2$ than `3x+1` |
| Cent $v_2$ `3x+1` (`d=32` / `64`) | `5.2261` / `9.4168` | `30.962` / `102.71` | `0.98112` / `0.99130` | `5.6361` / `7.9921` | Dyadic spike collapse |
| Cent $Q_6$ `3x+1` (`d=64`) | `1.6368` | `12.631` | **`0.50037`** | `4.0341` | Hits $\frac{1}{2}+\frac{3}{8190}$ wall! |
| Haar unit `20`-avg (`d=32` / `64`) | `1.4519` / `1.4790` | `6.742` / `12.134` | `0.42170` / `0.34560` | `2.4225` / `2.7863` | Generic decay $\sqrt{\ln d / d}$ |
| Alltop cubic (`p=17` / `31`) | `1.0277` / `1.0156` | `3.539` / `5.855` | `0.24254` / `0.17961` | `1.0290` / `1.0160` | Near-Welch optimal |

### 3.2 Zero-Float Harmonic DFT-Subframes & Paley Cyclic Difference-Set Amplification

For any subset $S \subset \mathbb{Z}/N\mathbb{Z}$ ($d = |S|$), the harmonic frame $\mathcal{F}_S$ ($N$ vectors in $\mathbb{C}^d$) has exact rational $t=2$ potential $\mathrm{FP}_2(\mathcal{F}_S) = \frac{N^2}{d^4}(d^2 + \sum_{g=1}^{N-1} r_S(g)^2)$ (`max_err = 8.527e-14` vs. direct complex Gram matrix), achieving exact Welch ETF equality **iff** $S$ is an $(N, d, \lambda)$-Cyclic Difference Set ($r_S(g) \equiv \lambda$ for all $g \neq 0$).

**Table 3.2: Zero-Float Cyclic Difference Set (Welch ETF) Realization by Odd-Orbit Residue Windows (`2,000` 42-bit seeds/row, `p3_welch_sic_frame_potential.c`)**

| Modulus $N$ (CDS $d$) | `3x+1` CDS Rate | `3x-1` CDS Rate | `5x+1` CDS Rate | Random Rate | `3x+1` $\mathrm{FP}_2/\mathrm{ETF}$ | `3x+1` $\mu/\mu_W$ | Mechanism |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| $N=7$ ($d=3$, Fano) | `28.20%` (`564`) | `25.25%` (`505`) | `35.72%` (`714`) | `40.85%` (`817`) | `1.1915` | `1.4228` | Fano suppression (`0.69x`) |
| $N=11$ ($d=5$, Paley) | `6.40%` (`128`) | `6.15%` (`123`) | `6.85%` (`137`) | `4.30%` (`86`) | `1.0913` | `1.5152` | Moderate Paley boost (`1.49x`) |
| $N=13$ ($d=4$, Singer) | `5.55%` (`111`) | `7.75%` (`155`) | `7.85%` (`157`) | `7.05%` (`141`) | `1.2264` | `1.5437` | Near-random |
| $N=15$ ($d=7$) | `0.15%` (`3`) | — | `0.05%` (`1`) | `0.35%` (`7`) | `1.0966` | `1.7767` | Composite suppression |
| **$N=19$ ($d=9$, Paley)** | **`0.80%` (`16`)** | — | `0.20%` (`4`) | **`0.05%` (`1`)** | `1.0498` | `1.6470` | **`19.5x` Paley QR resonance!** |
| $N=31$ ($d=6$, Singer) | `0.00%` (`0`) | — | `0.00%` (`0`) | `0.05%` (`1`) | `1.2844` | `1.7466` | Rare ($0.021\%$ exact) |

At $N=19$, because $3 \cdot 2^{-1} \equiv 11 \in \mathrm{QR}_{19}$, every $a_t = 1$ step maps $x + 1 \mapsto \frac{3}{2}(x+1)$ inside the same quadratic coset, amplifying exact $(19,9,4)$-Paley ETF hits **`19.5x`** over the exact random rate $38 / \binom{19}{9} = 0.0411\%$. By contrast, column-subsampled consecutive-row Dirichlet DFT frames ($N=31, d=7, M=12$) saturate adjacent-residue collisions (`99.80%–100.00%` min-gap $= 1$, $\mu/\mu_W = 3.608$ across all maps and random subsets identically).

---

## Part 4: Complete `404 + 3` Real-Cycle Gabor / MUB / Welch-SIC & ETF Atlas (`p4_404_cycles_gabor_mub_welch.c`)

Exact corpus recovery matches the canonical `407`-cycle benchmark verbatim (`0` errors): **`404` primitive nontrivial `3x+d` cycles** ($|d| \le 299$, $\gcd(d,6)=1$, $x_{\min} \le 200{,}000$, $K \ge 2$; `5,943` elements, $\max K = 89$, $\max x = 2{,}277{,}097$) plus **`3` primitive `5x+1` cycles** (`{1,3}`, `{13,33,83}`, `{17,43,27}`; `8` elements), comprising `15` cycles with $K=2$, `130` prime-length cycles ($3 \le K \le 89$), and `262` composite-length cycles ($K \ge 4$). All global sanity identities certify to machine precision: WH $\mathrm{FP}_1/W_1$ `max_err = 5.107e-15`, prime-$K$ MUB $I_2 \equiv 2$ `max_err = 8.882e-15`, and real $K \equiv 2 \pmod 4$ parity-zero $A(K/2, K/2) \equiv 0$ across all **`127 / 127`** such cycles (`max = 2.48e-16`, `0` fails).

### 4.1 Universal $K=3$ SIC Dichotomy, Exact Alltop Cycle, & Corpus Distributions

**Theorem 4.1 `[P]` (Exact $K=3$ Raw-vs-Centered Zauner SIC-POVM & Wu–Yu–Mølmer Dichotomy).** Let $(a_0, a_1, a_2) \in \mathbb{Z}_{>0}^3$ be any non-constant $K = 3$ valuation profile:
1. *Raw Kill:* No strictly positive $f_v \in \mathbb{R}_{>0}^3$ can be a WH SIC fiducial, since non-negative $d=3$ SIC forces $a_0 a_1 a_2 = 0$ (`0 / 22` real $K=3$ cycles; closest is `3x+43`, $x_{\min}=1$, $\mathrm{FP}_2/W_2 = 1.081843$).
2. *Universal Centered SIC:* Every real zero-mean unit vector $u \in \mathbb{R}^3$ has $\hat{u}_0 = 0$ and $|\hat{u}_1| = |\hat{u}_2| = 1/\sqrt{2}$, placing $\hat{u} = \frac{1}{\sqrt{2}}(0, e^{i\theta}, e^{-i\theta})$ on the exact Zauner/Hesse SIC circle! Thus **`22 / 22` (`100%`)** of real $K=3$ cycles achieve **exact Zauner SIC equality** ($\mathrm{FP}_2/W_2 = \mu/\mu_W = 1.000000$) on $\tilde{f}_v$.
3. *Exact Wu–Yu–Mølmer Saturation:* Among these `22`, exactly **`3 / 22`** have arithmetic-progression valuations (e.g., `3x+37`, $x_{\min}=23$, $x = [23, 53, 49]$, $a = [1, 2, 3]$ $\implies \tilde{f}_v = \frac{1}{\sqrt{2}}(-1, 0, +1)$), simultaneously hitting $H_{\mathrm{MUB}} = 4\ln 2 = 1.0000 \times \mathrm{WYM}$. $\square$

**Table 4.1: Benchmark Real Cycles & Corpus-Wide Means (`407` Real Cycles vs. Matched Haar Baseline, `p4_404_cycles_gabor_mub_welch.c`)**

| Cycle / Cohort | $K$ | $x_{\min}$ | $\mathrm{FP}_2/W_2$ (`v2` / `cent` / `phi`) | $\mu/\mu_W$ (`v2` / `cent` / `phi`) | Prime-$K$ MUB $H/\mathrm{WYM}$ (`cent`/`phi`) | $F_{\mathrm{stab}}$ (`cent`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x-1` | `2` | `5` | `1.154` / `1.500` / `1.500` | `1.386` / `1.732` / `1.732` | — | — |
| `3x-1` | `7` | `17` | `1.693` / `1.692` / `1.875` | `2.036` / `2.090` / `2.220` | `1.1873` / `1.1944` | `0.7646` |
| `3x+5` (two-equal SIC) | `3` | `19` | `1.261` / **`1.000`** / `2.000` | `1.455` / **`1.000`** / `2.000` | `1.1887` / `1.1887` | `0.6667` |
| `3x+37` (AP SIC + WYM) | `3` | `23` | `1.270` / **`1.000`** / `2.000` | `1.571` / **`1.000`** / `2.000` | **`1.0000`** / `1.1887` | `0.5000` |
| `3x-115` (Alltop cubic!) | `5` | `227` | `2.033` / `1.500` / **`1.080`** | `2.227` / `1.729` / **`1.095`** | `1.1571` / `1.1385` | `0.6157` |
| `3x+5` | `17` | `187` | `2.887` / `2.280` / `1.682` | `3.269` / `3.125` / `2.606` | `1.1385` / `1.1173` | `0.6425` |
| `3x+253` (record $K$, Paley) | `89` | `13` | `11.584` / `1.681` / `3.102` | `7.205` / `4.160` / `7.259` | `1.0708` / `1.0713` | `0.1396` |
| `5x+1` (`13` / `17`) | `3` | `13`/`17` | `1.537` / **`1.000`** / `2.000` | `1.778` / **`1.000`** / `2.000` | `1.1887` / `1.1887` | `0.6667` |
| **All `407` Cycles Mean** | — | — | `2.952` / `1.688` / `1.729` | `2.950` / `2.300` / `2.380` | `1.1441` / `1.1537` (`130` prime) | `0.5612` |
| **Matched Haar Mean** | — | — | **`1.359`** | **`1.995`** | **`1.1483`** (`130` prime) | **`0.5456`** |

- **Composite-Length Zak-Zero Incidence (`262` cycles):** Real cycles frequently trigger exact Balian–Low / Zak zeros on balanced $K = LM$ factorizations: `87/262` (`33.2%`) on raw $v_2$, `113/262` (`43.1%`) on centered $v_2$, `138/262` (`52.7%`) on binary $\mathbf{1}_{a_t=1}$, and `39/262` (`14.9%`) on rank-phase $f_\phi$.
- **Exact Alltop Cubic Cycle Witness:** On `3x-115` ($K=5, x_{\min}=227$), `xs = [227, 283, 367, 493, 341]` has rank permutation `[0, 1, 3, 4, 2]` $\equiv 3t^3 + 4t^2 + 4t \pmod 5$, realizing an **exact Alltop cubic-phase fiducial** ($\mathrm{FP}_2/W_2 = 27/25 = 1.080000$, $\mu/\mu_W = \sqrt{6/5} = 1.095445$ — global corpus minimum for rank-phase!).
- **Prime-$K$ MUB Extremizers:** Across `130` prime-length cycles, centered $v_2$ closely tracks matched Haar states (`H/WYM = 1.1441` vs. `1.1483`, `I3 = 0.7033` vs. `0.6879`, `F_stab = 0.5612` vs. `0.5456`); highest non-$K=3$ stabilizer fidelity is `F_stab = 0.8571` (`6/7`) on `3x-139` ($K=7, x_{\min}=2059$).

### 4.2 Zero-Float Cyclic Difference-Set (Exact Welch ETF) Census & Paley Lock-In `[P]`

**Theorem 4.2 `[P]` (Quadratic-Residue Paley-ETF Lock-In).** If $p \equiv 23 \pmod{24}$ (so $p \equiv 3 \pmod 4$ and $(\frac{2}{p}) = (\frac{3}{p}) = +1$) and $p \mid d$, then every primitive cycle $C$ of $3x+d$ satisfies $\gcd(x_t, p) = 1$ and $x_{t+1} \equiv 3 \cdot 2^{-a_t} x_t \pmod p$ with $3 \cdot 2^{-a_t} \in \mathrm{QR}_p$ for all $a_t \ge 1$. Hence $C \bmod p$ is trapped inside a single coset of $\mathrm{QR}_p$; whenever $C$ saturates its coset, $C \bmod p$ is an **exact $(p, \frac{p-1}{2}, \frac{p-3}{4})$-Paley Cyclic Difference Set** generating an exact Welch ETF. $\square$

**Table 4.2: Complete Zero-Float Exact Welch-ETF (Cyclic Difference Set) Census Across `407` Real Cycles $\times$ `10` Moduli (`p4_404_cycles_gabor_mub_welch.c`)**

| Modulus $N$ | Eligible ($2 \le |S| \le N-2$) | Exact CDS / ETF Hits | Sizes $d$ Hit | Canonical Real-Cycle Witness |
| :---: | :---: | :---: | :---: | :--- |
| `7` | `175` | **`20`** | `3, 4` | `3x+83` ($K=7, x_{\min}=157$, $|S|=4$, Fano complement) |
| `11` | `289` | **`10`** | `5, 6` | `3x+151` ($K=10, x_{\min}=113$, $|S|=6$, Paley) |
| `13` | `344` | **`1`** | `4` | `3x+281` ($K=4, x_{\min}=19$, $S=\{0,2,5,6\}$, Singer $\mathrm{PG}(2,3)$) |
| `19` | `392` | **`1`** | `9` | `3x+239` ($K=18, x_{\min}=113$, $S = \mathrm{NQR}_{19} + 8$, shifted Paley) |
| `23` | `391` | **`2`** | `11` | **`3x+23`** ($K=26, x_{\min}=41$) & **`3x+253`** ($K=89, x_{\min}=13$, $S = \mathrm{QR}_{23}$, **both $23 \mid d$!**) |
| `15, 21, 31, 37, 43` | `2,025` | `0` | — | — |
| **Total** | **`3,616`** | **`34`** | — | **Zero-float integer autocorrelation certified (`0` errors)** |

---

## Honest Epistemic Barrier `[H]` & Consolidation Summary

1. **Exact Cyclic $d$-Blindness (`[P]`+`[H]`):** Because $Q_k^{(q,d)}(dx) = Q_k^{(q,1)}(x)$ for every odd $d$, **no** Zak-magnitude, critical Gabor frame-bound, ambiguity-modulus, or Weyl–Heisenberg frame-potential invariant on $Q_k^{(q,d)}$ can distinguish `3x+1` from `3x-1`, `3x+5`, or any cycle-bearing `3x+d` map.
2. **Coarse Residue Classification Only (`[H]`):** Even where dyadic MUBs break cyclic isospectrality (Theorem 2.3), the Clifford linearity split depends purely on $(q, d) \bmod 8$, placing `3x+1` in the same equivalence class as cycle-bearing `3x+5` (`d ≡ 1 mod 4`, `4/16` Fourier MUBs). Similarly, the Paley-ETF lock-in (Theorem 4.2) and $K=3$ SIC realization (Theorem 4.1) are universal algebraic phenomena of `3x+d` / `5x+1` that impose **zero** new obstructions against hypothetical nontrivial `3x+1` cycles or divergent orbits.
3. **Final Status:** Continent 312 (Elimination Filter Test 339) is **closed at Stage 1 (`0` LOC Lean)** with `8` proved exact theorems `[P]`, `2` sharp refutations `[R]` (Nyquist-equality breakdown at $t=6,8$; $2$-design purity blindness / MUB entropy inversion), `34` exact zero-float real-cycle Welch ETFs (including the record $K=89$ Paley-locked cycle `3x+253`), and `0` Gate-0 `3x+1` elimination hits.
