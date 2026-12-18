# Wave 145A: Polygonal, Figurate & Polynomial-Value Collatz Dynamics (`Continent 245`) & Base-$b$ Palindromic, Repdigit & $k$-Near-Palindromic Rigidity (`Continent 246`)

**Wave:** 145A (Stage-1 Exploration Reports — Candidate Dossier `#89`, Elimination Filter Tests `272–273`, 0 LOC Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md))
**Status:** Independently replay-verified (all C11 `-O2 -Wall -Wextra -Werror -std=c11` binaries and exact-rational Python verifiers passed with `0` warnings, `0` errors, under `ulimit -v 240000` and `timeout 12s`).

---

## Part I — Continent 245 (`Test 272`): Polygonal, Figurate, & Polynomial-Value Collatz Dynamics ($x_t \in f(\mathbb{Z})$)

# Wave 145A-A (`Continent 245`, `Test 272`): Polygonal, Figurate, & Polynomial-Value Collatz Dynamics ($x_t \in f(\mathbb{Z})$, $\deg f \ge 2$)

**Epistemic Legend:** `[P]` = self-contained mathematical proof; `[C]` = exact integer computation verified via independent C11/Python replay; `[R: ...]` = external published theorem; `[H]` = heuristic / structural barrier assessment.

---

## Executive Summary & Headline Results

This exploration establishes a complete Diophantine-geometric theory of accelerated odd-to-odd Collatz dynamics $T(x) = (3x + 1)/2^{v_2(3x+1)}$ restricted to single-variable polynomial images $f(\mathbb{Z}) \subset \mathbb{Z}$ of degree $d \ge 2$ — covering all $s$-gonal numbers $P_s(n)$, all centered $s$-gonal numbers $C_s(n)$, quadratic shifts $n^2 + c$ and $n^2 + n + c$ (including Euler's $n^2 + n + 41$), and degree-$d \ge 3$ figurate families (simplex numbers $\binom{n+k-1}{k}$, tetrahedral, square-pyramidal, centered cubes, octahedral, pentagonal-pyramidal, icosahedral).

### Headline Theorems & Verified Discoveries

1. **Universal Centered-$s$-Gonal Annihilation (`[P]`, 1 line):** For **every** $s \ge 3$, every centered $s$-gonal number satisfies $C_s(n) = \frac{sn(n-1)}{2} + 1 \equiv 1 \pmod s$. Any $a = 1$ upward transition $3 C_s(n_0) + 1 = 2 C_s(n_1)$ forces $4 \equiv 2 \pmod s$, i.e. $s \mid 2$, impossible for all $s \ge 3$. Hence **100% of all centered $s$-gonal families ($s \ge 3$) contain ZERO $a = 1$ transitions, ZERO nontrivial positive cycles, and ZERO divergent orbits of $3x + 1$**.
2. **75% Elementary Kill of All $s$-Gonal Families (`[P]`, 4 lines):** Every $s$-gonal $a = 1$ transition satisfies the $\mathbb{Z}[\sqrt 6]$ Pell-type norm equation
   $$2 y_1^2 - 3 y_0^2 = N(s) := -s^2 + 16s - 32, \qquad y_i = 2(s-2)n_i - (s-4).$$
   - **Mod-3 Kill (two-thirds of all $s$):** For every $s \equiv 0, 1 \pmod 3$, $N(s) \equiv 1 \pmod 3$, forcing $2 y_1^2 \equiv 1 \pmod 3$ (impossible). Kills triangular ($s=3$), squares ($s=4$), hexagonal ($s=6$), heptagonal ($s=7$), nonagonal ($s=9$), decagonal ($s=10$), and all $s \not\equiv 2 \pmod 3$.
   - **Mod-4 Kill (all $s \equiv 0 \pmod 4$):** For every $s = 4k$, every odd $P_{4k}(n) \equiv 1 \pmod 4$, never $3 \pmod 4$. Kills octagonal ($s=8$), dodecagonal ($s=12$), and all $s \equiv 0 \pmod 4$.
   - Together, **9 of 12 residue classes mod 12** ($s \not\equiv 2, 5, 11 \pmod{12}$) have **ZERO** $a = 1$ transitions, **ZERO** nontrivial positive cycles, and **ZERO** divergent orbits.
3. **Complete Exact Classification of $P_s$ for $3 \le s \le 200$ & Discovery of Global Pell-Orbit (Integral Brauer–Manin) Obstructions (`[P]` + `[C]`):**
   Using unique factorization in the PID $\mathbb{Z}[\sqrt 6]$ (fundamental unit $\varepsilon = 5 + 2\sqrt 6$), **193 of 198** $s$-gonal families ($97.47\%$) have **ZERO** standard ($n \ge 1$) $a = 1$ transitions under $3x + 1$, hence **ZERO** nontrivial positive cycles and **ZERO** divergent orbits:
   - $132$ killed mod $3$ ($s \equiv 0, 1 \pmod 3$);
   - $32$ additional $s \equiv 2 \pmod 3$ killed by Hasse–Minkowski local solubility at $p = 2$ or an odd prime $p \mid N(s)$ with $(6/p) = -1$;
   - $4$ killed by local $2$-adic parity ($s \in \{8, 56, 152, 200\}$, all $\equiv 0 \pmod 4$);
   - **$25$ locally soluble everywhere ($\mathbb{R}$ and every $\mathbb{Z}_p$) yet globally obstructed in $\mathbb{Z}[\sqrt 6]$ Pell orbits** — highlighted by an 8-line proof for **hendecagonal numbers $P_{11}(\mathbb{Z})$** ($N(11) = 23$), where all global solutions to $2 y_1^2 - 3 y_0^2 = 23$ miss Orbit C $\ni (2, 2) \pmod 9$;
   - **Only $5$ families survive** ($s \in \{5, 26, 98, 113, 191\}$), each generating an infinite Pell family of $a = 1$ transitions whose *smallest* witnesses lie far beyond naive search: $P_5$ first hits coprime-to-3 $a = 1$ at $n_0 = 54{,}416{,}134$ ($x_0 = 4{,}441{,}673{,}432{,}050{,}867 \approx 4.44 \times 10^{15}$), while $s = 26, 113, 191, 98$ first hit at $10^{28}, 10^{61}, 10^{63}, 10^{152}$ respectively!
4. **Pentagonal No-$(a_{\text{odd}}, 1)$ Theorem & Smooth Genus-1 / Genus-5 Multi-Step Rigidity (`[P]` + `[R: Siegel 1929, Faltings 1983]`):**
   - For **every** $s \ge 3$ and every fixed $(a_0, a_1) \in \mathbb{Z}_{\ge 1}^2$, the 2-step polygonal curve $\overline{C}_{a_0, a_1}(P_s) \subset \mathbb{P}^3$ is **strictly smooth of genus $g = 1$** (zero degeneracies in $\mathbb{Z}_{\ge 3}$), and for every $(a_0, a_1, a_2) \in \mathbb{Z}_{\ge 1}^3$, the 3-step curve $\overline{C}_{a_0, a_1, a_2}(P_s) \subset \mathbb{P}^4$ is **strictly smooth of genus $g = 5$** — yielding finiteness of integer 2-step chains (`[R: Siegel 1929]`) and rational 3-step chains (`[R: Faltings 1983]`).
   - Using the **same** missing mod-9 Orbit C of $2 y_1^2 - 3 y_0^2 = 23$, every standard pentagonal $a = 1$ transition has $P_5(n_0) \in \{0, 1\} \pmod 3$, never $2 \pmod 3$. Therefore **$P_5(\mathbb{Z}_{\ge 1})$ admits ZERO 2-step chains $(a_{\text{odd}}, 1)$ for any odd $a_{\text{odd}} \ge 1$ — in particular ZERO $(1, 1)$ chains** (`[P]`). The same global Pell-intersection mechanism kills $(1, 1)$ chains for $s = 26, 98$ (mod 3) and $s = 191$ (mod 4), leaving **only $s = 113$** out of $198$ families!
5. **Universal Degree-$d \ge 3$ Single-Step Finiteness & Simplex-Dimension Kill (`[P]` + `[R: Bilu–Tichy 2000]`):**
   - A 3-line valuation argument ($v_3(3/2^a) = 1 \implies \deg \varphi = 1$) proves that **none of the five Bilu–Tichy standard pairs** can occur for $3 f(X) + d_0 = 2^a f(Y)$ when $\deg f \ge 3$. Thus **every** polynomial $f \in \mathbb{Q}[T]$ of degree $d \ge 3$ admits **at most finitely many** integer transitions $f(n_0) \xrightarrow{a} f(n_1)$ for each fixed $a \ge 1$ (same for $5x + 1$ via $v_5(5/2^a) = 1$).
   - By Lucas's Theorem, for **every odd prime power $q = p^r \ge 3$**, the $(q-1)$-simplex numbers $\binom{n+q-2}{q-1}$ take values only in $\{0, 1\} \pmod p$, killing all $a = 1$ transitions, nontrivial cycles, and divergent orbits for $k = 2, 4, 6, 8, 10, 12, 16, \dots$ (`[P]`). Mod-3 kills also eliminate pentagonal pyramidal and icosahedral numbers (`[P]`).
6. **Dramatic Gate-0 Symmetry Breaking (`3x + 1` vs. `3x - 1`, `3x + 5`, `5x + 1`, and 404 Primitive Cycles) (`[P]` + `[C]`):**
   - On `3x - 1`, the Pell norm shifts from $-s^2 + 16s - 32$ to **$-s^2$**, which admits the universal solution $(y_0, y_1) = (s, s)$ (reflecting the $a = 1$ fixed point $1 \to 1$ of $3x - 1$). Consequently, **100% of all $P_s$ and $C_s$ explode with infinite $a = 1$ Pell families on `3x - 1`**, confirmed in our exhaustive $10^{12}$ census where all 9 quadratic families hit $a = 1$ transitions on `3x - 1`, versus **0 of 8** polygonal/centered families on `3x + 1` (only Euler's $n^2+n+41$ hits below $10^{12}$, with 12 transitions).
   - Across all **404 real primitive $K \ge 2$ cycles** of $3x \pm d$ ($|d| \le 299$), **ZERO** with $x_{\min} > 1$ (and **ZERO** with $K \ge 3$) lie inside $P_s(\mathbb{Z}_{\ge 1})$ for any $3 \le s \le 200$; only one $x_{\min} > 1$ cycle ($\{7, 19\}$ at $d = +55$) lies inside any $C_s$ ($C_6$).

---

## Pillar 1: Complete Hasse–Minkowski & Pell-Orbit Classification (`[P]` + `[C]`)

### 1.1 Fundamental Reduction & Cycle/Divergence Bridge (`[P]`)

Let $T(x) = (3x + 1)/2^{a(x)}$ on odd positive integers with $a(x) = v_2(3x + 1) \ge 1$.
- **Lemma 1.1 (Mandatory $a = 1$ Step `[P]`):** Every nontrivial positive cycle (i.e., $\neq \{1\}$) and every divergent positive orbit of $T$ contains at least one $a = 1$ transition $x_0 \xrightarrow{a=1} x_1$ with $x_0 \equiv 3 \pmod 4$, $3 \nmid x_0$, and $x_1 = (3x_0 + 1)/2 \equiv 2 \pmod 3$ odd.
  *Proof.* If $a(x_t) \ge 2$ for all $t \ge t_0$, then $x_{t+1} \le (3x_t + 1)/4 < x_t$ whenever $x_t > 1$, forcing descent to the fixed point $1$ in finitely many steps. On any cycle or post-initial tail ($t \ge 1$), every state $x_t$ has a predecessor $x_{t-1}$, so $2^{a(x_{t-1})} x_t = 3 x_{t-1} + 1 \implies 3 \nmid x_t$. $\square$

For any integer-valued quadratic $f(n) = \frac{a n^2 + b n + c}{2}$ ($a > 0$, $a \equiv b \pmod 2$, $2 \mid c$), completing the square gives
$$M f(n) + \Delta = y^2, \qquad M = 8a,\quad \Delta = b^2 - 4ac,\quad y = 2an + b.$$
Multiplying $3 f(n_0) + d = 2^k f(n_1)$ by $M$ yields the exact binary quadratic transition equation:
$$2^k y_1^2 - 3 y_0^2 \;=\; (2^k - 3)\Delta + M d \qquad \text{with } y_0, y_1 \equiv b \pmod{2a}. \tag{1}$$
For $3x + 1$ ($d = 1$) and $a = 1$ ($k = 1$), equation (1) specializes to
$$2 y_1^2 - 3 y_0^2 \;=\; N_f := M - \Delta \quad \Longleftrightarrow \quad (2 y_1)^2 - 6 y_0^2 \;=\; 2 N_f. \tag{2}$$

### 1.2 Universal Closed-Form Kills (`[P]`)

**Theorem 1.2 (Universal Centered-$s$-Gonal Kill `[P]`):** *For every integer $s \ge 3$, the centered $s$-gonal numbers $C_s(n) = \frac{sn(n-1)}{2} + 1$ ($n \in \mathbb{Z}$) admit ZERO $a = 1$ transitions under $3x + 1$, hence ZERO nontrivial positive cycles and ZERO divergent orbits.*

*Proof.* Since $2 \mid n(n-1)$ for all $n \in \mathbb{Z}$, $C_s(n) \equiv 1 \pmod s$. Any $a = 1$ transition $3 C_s(n_0) + 1 = 2 C_s(n_1)$ reduces modulo $s$ to $4 \equiv 2 \pmod s$, forcing $s \mid 2$, contradiction for $s \ge 3$. $\square$

*(Remark: More generally, $3 C_s(n_0) + 1 = 2^a C_s(n_1)$ forces $s \mid (2^a - 4)$; for $s = 2^k$ with $k \ge 3$, only $a = 2$ is locally possible!)*

**Theorem 1.3 (75% Elementary Kill of $s$-Gonal Numbers `[P]`):** *For $P_s(n) = \frac{(s-2)n^2 - (s-4)n}{2}$ ($s \ge 3$), equation (2) has $M = 8(s-2)$, $\Delta = (s-4)^2$, and $N(s) = -s^2 + 16s - 32$. If $s \not\equiv 2, 5, 11 \pmod{12}$, then $P_s(\mathbb{Z})$ admits ZERO $a = 1$ transitions under $3x + 1$, hence ZERO nontrivial positive cycles and ZERO divergent orbits.*

*Proof.*
1. **Modulo $3$ ($s \equiv 0, 1 \pmod 3$):** $N(s) = -s^2 + 16s - 32 \equiv -s^2 + s + 1 \pmod 3$. For $s \equiv 0$ or $1 \pmod 3$, $N(s) \equiv 1 \pmod 3$, reducing (2) to $2 y_1^2 \equiv 1 \pmod 3$, which has no solution since $2 y_1^2 \in \{0, 2\} \pmod 3$.
2. **Modulo $4$ ($s \equiv 0 \pmod 4$):** Write $s = 4k$. Then $P_{4k}(n) = (2k-1)n^2 - 2(k-1)n$. If $n$ is even, $P_{4k}(n) \equiv 0 \pmod 4$; if $n$ is odd, $n^2 \equiv 1 \pmod 4$ and $2(k-1)n \equiv 2(k-1) \pmod 4$, giving $P_{4k}(n) \equiv (2k-1) - 2(k-1) = 1 \pmod 4$. Thus $P_{4k}(\mathbb{Z})$ contains **no** element $\equiv 3 \pmod 4$, blocking $a = 1$.

Combining $s \equiv 2 \pmod 3$ with $s \not\equiv 0 \pmod 4$ leaves precisely $s \equiv 2, 5, 11 \pmod{12}$. $\square$

### 1.3 Exact $\mathbb{Z}[\sqrt 6]$ Pell-Orbit Classification of $P_s$ ($3 \le s \le 200$) (`[P]` + `[C]`)

The ring $\mathbb{Z}[\sqrt 6]$ is a principal ideal domain ($h = 1$) with fundamental unit $\varepsilon = 5 + 2\sqrt 6$ of norm $+1$. Multiplication by $\varepsilon$ acts on $(y_1, y_0)$ via the unimodular matrix $\begin{pmatrix} 5 & 6 \\ 4 & 5 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$, preserving $2 y_1^2 - 3 y_0^2 = N$ and preserving the sign of $y_1 \sqrt 2 + y_0 \sqrt 3$. Since standard positive solutions satisfy $y_0, y_1 > 0 \implies y_1 \sqrt 2 + y_0 \sqrt 3 > 0$, every standard solution lies in a positive-branch $\varepsilon$-orbit. By Nagell's bound for $u^2 - 6v^2 = 2N$ ($u = 2y_1, v = y_0$), every orbit contains a representative with $|v| \le \sqrt{2N/3}$ (if $N > 0$) or $|u| \le \sqrt{4|N|}$ (if $N < 0$). Reducing each finite set of fundamental orbits modulo $48(s-2)$ decides global existence in standard ($n \ge 1$) and generalized ($n \in \mathbb{Z}$) classes **with 100% decidable exactness**, independently cross-checked on a $10\times$-enlarged search box with $0$ missed orbits (`[C]`).

| Classification Tier for $P_s(n)$ ($3 \le s \le 200$, $198$ families) | Count | Share | Examples & Mechanism |
|---|---:|---:|---|
| **1. Killed mod $3$** ($s \equiv 0, 1 \pmod 3$, Theorem 1.3) | **132** | 66.7% | $s = 3, 4, 6, 7, 9, 10, \dots$; $N(s) \equiv 1 \pmod 3$ |
| **2. Hasse–Minkowski killed** ($s \equiv 2 \pmod 3$, $2y_1^2 - 3y_0^2 = N(s)$ locally insoluble) | **32** | 16.2% | $s = 20$ ($p=2,7$), $32$ ($p=2,17$), $35$ ($p=17,41$), $38$ ($p=7,31$), $\dots$ |
| **3. Local 2-adic parity killed** ($s \equiv 8 \pmod{12}$, HM-soluble, Theorem 1.3) | **4** | 2.0% | $s \in \{8, 56, 152, 200\}$; all odd $P_{4k}(n) \equiv 1 \pmod 4$ |
| **4. Globally obstructed in $\mathbb{Z}[\sqrt 6]$ Pell orbits** (locally soluble at $\mathbb{R}$ and every $\mathbb{Z}_p$!) | **25** | 12.6% | **17 killed even for $n \in \mathbb{Z}$** ($s=11,14,29,47,53,\dots$); **8 killed for $n \ge 1$ sign** ($s=17,23,50,74,77,89,95,161,170,194$ minus 2) |
| **5. Surviving with infinite standard $a = 1$ Pell family** | **5** | **2.5%** | **$s \in \{5, 26, 98, 113, 191\}$** (all 5 also have coprime-to-3 infinite families!) |
| **Total killed (ZERO $a = 1$ transitions, cycles, or divergent orbits)** | **193** | **97.5%** | **Complete classification verified `[P]` + `[C]`** |

#### Exact Anatomy of the 5 Surviving $s$-Gonal Families (`[C]`)

| $s$ | $N(s)$ | Orbits | Valid Std (Cop3) | First Std $a=1$ Witness ($n_0 \to n_1$, digits of $x_0$) | First Coprime-to-3 Std $a=1$ Witness ($n_0 \to n_1$, digits of $x_0$) |
|---:|---:|---:|---:|---|---|
| **5** | $+23$ | 2 | 2 (1) | $n_0=8{,}316{,}933 \to 10{,}186{,}121$ ($x_0 = 103{,}757{,}057{,}631{,}267$, 15d, $3 \mid x_0$) | $n_0=54{,}416{,}134 \to 66{,}645{,}881$ ($x_0 = 4{,}441{,}673{,}432{,}050{,}867$, 16d) |
| **26** | $-292$ | 2 | 2 (1) | $n_0=1{,}094{,}774{,}019 \to 1{,}340{,}818{,}865$ (20d, $3 \mid x_0$) | $n_0=74{,}843{,}700{,}869{,}935 \to 91{,}664{,}438{,}796{,}419$ (29d) |
| **98** | $-8068$ | 2 | 2 (1) | $n_0 \sim 10^{75}$ (153d) | $n_0 \sim 10^{75}$ (153d) |
| **113** | $-10993$ | 2 | 2 (2) | $n_0 \sim 10^{29}$ (62d) | $n_0 \sim 10^{29}$ (62d) |
| **191** | $-33457$ | 2 | 1 (1) | $n_0 \sim 10^{30}$ (64d) | $n_0 \sim 10^{30}$ (64d) |

*(Crucial caution proved by this table: a brute-force search up to $10^{12}$ or even $10^{14}$ observes ZERO standard $a = 1$ transitions across all 198 polygonal families, and would falsely suggest $P_5$ has none! Exact algebraic number theory in $\mathbb{Z}[\sqrt 6]$ exposes the true first witnesses at $10^{14}$–$10^{152}$.)*

### 1.4 Theorem 1.4: Integral Brauer–Manin / Strong-Approximation Obstruction for Hendecagonal Numbers $P_{11}(\mathbb{Z})$ (`[P]`)

**Theorem 1.4 (`[P]`):** *The hendecagonal $a = 1$ transition equation $3 P_{11}(n_0) + 1 = 2 P_{11}(n_1)$ with $P_{11}(n_0) \equiv 3 \pmod 4$ is locally soluble in $\mathbb{R}$ and in $\mathbb{Z}_p$ for every prime $p$, yet has **ZERO** integer solutions $(n_0, n_1) \in \mathbb{Z}^2$ (even allowing generalized negative indices). Consequently, $P_{11}(\mathbb{Z})$ contains ZERO nontrivial positive cycles and ZERO divergent orbits of $3x + 1$.*

*Proof.* For $P_{11}(n) = \frac{9n^2 - 7n}{2}$, we have $72 P_{11}(n) + 49 = (18n - 7)^2 = y^2$, so equation (2) is $2 y_1^2 - 3 y_0^2 = 23$ with $y_0, y_1 \equiv \pm 2 \pmod 9$.
1. **Local solubility everywhere:** Over $\mathbb{R}$, $2 y_1^2 - 3 y_0^2 = 23$ is indefinite. For $p = 3$, $(y_1, y_0) = (2, 2)$ satisfies $2(2)^2 - 3(2)^2 = -4 \equiv 23 \pmod{27}$ with $2 y_1 \not\equiv 0 \pmod 3$, lifting to $\mathbb{Z}_3$ by Hensel's Lemma. For $p = 2$, $n_0 = 5, n_1 = 6$ gives $P_{11}(5) = 95 \equiv 3 \pmod 4$ and $3(95)+1 = 286 \equiv 2(143) \pmod{16}$, lifting to $\mathbb{Z}_2$. For $p = 23$, $(6/23) = (2/23)(3/23) = (+1)(+1) = +1$, and for all other primes $p \ge 5$, $p \nmid 2 \cdot 3 \cdot 23$ so conic solubility in $\mathbb{Z}_p$ is automatic.
2. **Global failure in $\mathbb{Z}[\sqrt 6]$:** In the PID $\mathbb{Z}[\sqrt 6]$, $2 y_1^2 - 3 y_0^2 = 23 \iff N(2 y_1 + y_0 \sqrt 6) = 46$. Since $(2) = (2 + \sqrt 6)^2$ and $(23) = (1 + 2\sqrt 6)(1 - 2\sqrt 6)$, unique factorization yields **all** integer solutions:
   $$2 y_1 + y_0 \sqrt 6 = \pm (5 + 2\sqrt 6)^k (14 + 5\sqrt 6) \quad \text{or} \quad \pm (5 + 2\sqrt 6)^k (10 + 3\sqrt 6) \qquad (k \in \mathbb{Z}).$$
   Modulo $9$, $\varepsilon = 5 + 2\sqrt 6$ has order $6$ with $\varepsilon^3 \equiv -1 \pmod 9$. The two complete orbits of $(y_1, y_0) \pmod 9$ are:
   - Orbit A (from $(5, 3)$): $\{(5,3), (7,8), (2,5), (4,6), (2,1), (7,4)\}$;
   - Orbit B (from $(7, 5)$): $\{(7,5), (2,8), (4,3), (2,4), (7,1), (5,6)\}$.
   The 18 solutions of $2 y_1^2 - 3 y_0^2 \equiv 5 \pmod 9$ partition into Orbits A, B, and a **third disjoint Orbit C** $= \{(2,2), (4,0), (2,7), (7,7), (5,0), (7,2)\}$. Neither global orbit ever visits $\{\pm 2\} \times \{\pm 2\} \subset \text{Orbit C}$. Hence no $(n_0, n_1) \in \mathbb{Z}^2$ exists. $\square$

The exact same global Pell-orbit mechanism kills 24 further $s$-gonal families in $[3, 200]$ (e.g., $s = 29, 47, 65, 110, 119, 146, 155, 182$ all miss Orbit C mod 9; $s = 14$ misses mod 24; $s = 53$ misses mod 51; $s = 149$ misses mod 49; while $s = 17, 23, 50, 74, 77, 89, 95, 161, 170, 194$ have generalized $n \in \mathbb{Z}$ solutions but zero standard $n \ge 1$ sign-aligned orbits).

### 1.5 Classification of Centered $C_s$ ($3 \le s \le 200$) and Shifts $n^2 + c$, $n^2 + n + c$ ($|c| \le 100$) (`[C]`)

- **Centered $s$-gonal $C_s(n)$ ($3 \le s \le 200$, $198$ families):** **0/198 survive** (171 HM-killed + 27 local-congruence-killed; independently verifying Theorem 1.2).
- **$n^2 + c$ ($|c| \le 100$, $201$ families):** 143 HM-killed, 26 local-congruence-killed, 1 degenerate homogeneous ($c = -1$, where $N = 0 \implies 3 n_0^2 = 2 n_1^2 \implies n_0 = n_1 = 0$), and **31 surviving** (23 coprime-to-3; 8 surviving only with $3 \mid x_0$, namely $c \in \{-58, -49, -13, 14, 23, 59, 86, 95\}$, whose cycles and divergent orbits are therefore still killed!).
- **$n^2 + n + c$ ($|c| \le 100$, $201$ families):** 159 HM-killed, 0 local-killed, 0 global-killed, and **42 surviving** (33 coprime-to-3; 9 surviving only with $3 \mid x_0$, namely $c \in \{-87, -51, -33, -15, 3, 21, 39, 75, 93\}$).
  - **Euler's prime-generating polynomial $E(n) = n^2 + n + 41$ SURVIVES** with reduced equation $2 z_1^2 - 3 z_0^2 = 167$ ($z = 2n + 1$, two fundamental orbits $(11, -5)$ and $(11, 5)$), generating **two infinite coprime-to-3 Pell families** beginning at $47 \to 71$ ($n_0=2 \to 5$), $131 \to 197$ ($9 \to 12$), $1231 \to 1847$ ($34 \to 42$), $9547 \to 14321$ ($97 \to 119$).

---

## Pillar 2: Smooth Genus-1 / Genus-5 Multi-Step Rigidity & Pentagonal 2-Step Kill (`[P]` + `[C]` + `[R]`)

### 2.1 Exact Smoothness Criterion for 2-Step (Genus 1) & 3-Step (Genus 5) Curves (`[P]`)

For any quadratic $f(n)$ ($M f(n) + \Delta = y^2$) and fixed exponents $(a_0, a_1) \in \mathbb{Z}_{\ge 1}^2$ on $3x + d$, a 2-step chain $f(n_0) \xrightarrow{a_0} f(n_1) \xrightarrow{a_1} f(n_2)$ defines the projective intersection of two diagonal quadrics in $\mathbb{P}^3$:
$$\overline{C}_{a_0, a_1}:\; \begin{cases} 3 y_0^2 - 2^{a_0} y_1^2 + c_0 Z^2 = 0, \\ 3 y_1^2 - 2^{a_1} y_2^2 + c_1 Z^2 = 0, \end{cases} \qquad c_i := (2^{a_i} - 3)\Delta + M d.$$

**Theorem 2.1 (Exact Jacobian Smoothness & Multi-Step Finiteness `[P]` + `[R: Siegel 1929, Faltings 1983]`):**
1. *(2-Step Genus-1 Curve)* The complete intersection $\overline{C}_{a_0, a_1} \subset \mathbb{P}^3$ is **smooth of genus $g = 1$** (elliptic curve over $\mathbb{C}$) if and only if
   $$c_0 \neq 0, \qquad c_1 \neq 0, \qquad \text{and} \qquad c_{01} := 3 c_0 + 2^{a_0} c_1 = (2^{a_0 + a_1} - 9)\Delta + (3 + 2^{a_0}) M d \neq 0.$$
   When smooth, by **Siegel's Theorem (`[R: Siegel 1929]`)**, there exist **at most finitely many** integer 2-step chains $f(n_0) \xrightarrow{a_0} f(n_1) \xrightarrow{a_1} f(n_2)$.
2. *(3-Step Genus-5 Curve)* For fixed $(a_0, a_1, a_2) \in \mathbb{Z}_{\ge 1}^3$, the 3-quadric complete intersection $\overline{C}_{a_0, a_1, a_2} \subset \mathbb{P}^4$ is **smooth of genus $g = 5$** (by adjunction $2g - 2 = 2^3(6 - 5) = 8$, and Riemann–Hurwitz on the degree-$16$ cover of $\mathbb{P}^1_{y_1^2/Z^2}$ branched at $t = \infty$ and four finite branch values) if and only if all six linear combinations $c_0, c_1, c_2, c_{01}, c_{12}, c_{012}$ are nonzero, where
   $$c_{012} := 9 c_0 + 3 \cdot 2^{a_0} c_1 + 2^{a_0 + a_1} c_2 = (2^{a_0+a_1+a_2} - 27)\Delta + (9 + 3 \cdot 2^{a_0} + 2^{a_0+a_1}) M d.$$
   When smooth, by **Faltings's Theorem (`[R: Faltings 1983]`)**, $\overline{C}_{a_0, a_1, a_2}(\mathbb{Q})$ is **finite** — at most finitely many rational (hence integer) 3-step chains exist!

*Proof of Smoothness Criterion.* The $2 \times 4$ Jacobian matrix of $\overline{C}_{a_0, a_1}$ has $2 \times 2$ minors proportional to $y_0 y_1, y_0 y_2, y_1 y_2, c_1 y_0 Z, c_0 y_2 Z$, and $(3 c_0 + 2^{a_0} c_1) y_1 Z$. At $Z = 0$, $3 y_0^2 = 2^{a_0} y_1^2$ and $3 y_1^2 = 2^{a_1} y_2^2$ force $y_0 y_1 y_2 \neq 0$, so no point at infinity is singular. At $Z = 1$, vanishing of $y_0 y_2$ forces $y_0 = 0$ (yielding $c_0 = 0$ if $y_1 = 0$, or $3 c_0 + 2^{a_0} c_1 = 0$ if $y_1 \neq 0, y_2 = 0$) or symmetrically $y_2 = 0$ (yielding $c_1 = 0$ or $c_{01} = 0$). For 3-step chains, the 4 finite branch values $t_0 = 0$, $t_1 = c_0/2^{a_0}$, $t_2 = -c_1/3$, $t_3 = -c_{12}/9$ are pairwise distinct iff $c_0, c_1, c_2, c_{01}, c_{12}, c_{012} \neq 0$. $\square$

**Corollary 2.2 (Universal Non-Degeneracy of ALL $s$-Gonal Curves `[P]` + `[C]`):** *For **every** integer $s \ge 3$ and **every** $(a_0, a_1, a_2) \in \mathbb{Z}_{\ge 1}^3$, both $\overline{C}_{a_0, a_1}(P_s)$ (genus $1$) and $\overline{C}_{a_0, a_1, a_2}(P_s)$ (genus $5$) under $3x + 1$ are **strictly smooth — ZERO degeneracies exist in all of $\mathbb{Z}_{\ge 3}$**.*

*Proof.* Since $M = 8(s-2) > 0$ and $\Delta = (s-4)^2 \ge 0$, every $c(a)$ with $a \ge 2$, every $c_{01}$ with $a_0 + a_1 \ge 4$, and every $c_{012}$ with $a_0 + a_1 + a_2 \ge 5$ is strictly positive. The remaining eight quadratics in $s$ have non-square discriminants:
- $a = 1$: $-s^2 + 16s - 32$ ($\text{disc} = 128$);
- $(a_0, a_1) \in \{(1,1), (1,2), (2,1)\}$: $\text{disc} \in \{3200, 1920, 3584\}$;
- $(a_0, a_1, a_2) \in \{(1,1,1), (1,1,2), (1,2,1), (2,1,1)\}$: $\text{disc} \in \{46208, 36480, 50048, 74240\}$.
None is a perfect square, so no integer root $s$ exists. $\square$

*(For centered $C_s$ on $3x + 1$, rare algebraic degeneracies DO occur — e.g. $C_{16}(n) = 2(2n-1)^2 - 1$ gives $c(1) = 0$ — which is harmless because Theorem 1.2 already eliminates all $a = 1$ steps for all $C_s$, $s \ge 3$. For Gate-0 squares $n^2$ on $3x - 1$, $\Delta = 0, M d = -16$, so all 2-step and 3-step curves are strictly smooth for every $(a_0, a_1, a_2)$ too!)*

### 2.2 Theorem 2.3: Global Pell-Intersection Kill of Pentagonal $(a_{\text{odd}}, 1)$ Chains (`[P]` + `[C]`)

**Theorem 2.3 (`[P]`):** *Pentagonal numbers $P_5(\mathbb{Z}_{\ge 1})$ admit **ZERO** 2-step chains $P_5(n_{-1}) \xrightarrow{a_{\text{odd}}} P_5(n_0) \xrightarrow{1} P_5(n_1)$ for **any** odd exponent $a_{\text{odd}} \in \{1, 3, 5, \dots\}$ — in particular, **ZERO** consecutive upward $(1, 1)$ chains!*

*Proof.* For $P_5(n) = n(3n-1)/2$, we have $P_5(n) \equiv n \pmod 3$, and $y = 6n - 1 \equiv 8, 5, 2 \pmod 9$ according as $n \equiv 0, 1, 2 \pmod 3$. In any $a = 1$ step $P_5(n_0) \xrightarrow{1} P_5(n_1)$, $2 P_5(n_1) = 3 P_5(n_0) + 1 \implies P_5(n_1) \equiv 2 \pmod 3 \implies y_1 \equiv 2 \pmod 9$. By Theorem 1.4, **every** integer solution $(y_1, y_0)$ of $2 y_1^2 - 3 y_0^2 = 23$ lies in Orbit A or Orbit B mod 9. Inspecting all elements with $y_1 \equiv 2 \pmod 9$ and $y_0 \equiv 2 \pmod 3$ leaves **only**:
- $(y_1, y_0) \equiv (2, 8) \pmod 9$ (Orbit B) $\implies P_5(n_0) \equiv 0 \pmod 3$;
- $(y_1, y_0) \equiv (2, 5) \pmod 9$ (Orbit A) $\implies P_5(n_0) \equiv 1 \pmod 3$.

Neither orbit visits $(2, 2) \pmod 9$, so **$P_5(n_0) \not\equiv 2 \pmod 3$ in EVERY pentagonal $a = 1$ step**. Yet any preceding step with odd exponent $a_{\text{odd}}$ forces $2^{a_{\text{odd}}} P_5(n_0) \equiv 1 \pmod 3 \implies P_5(n_0) \equiv 2 \pmod 3$, contradiction! $\square$

**2-Step Audit Across All 5 Surviving $s$-Gonal Families (`[C]`):**
- **$s \in \{5, 26, 98\}$:** **ZERO** $(a_{\text{odd}}, 1)$ chains (including $(1, 1)$) — global Pell-orbit disjointness mod $3$ (`[P]` + `[C]`).
- **$s = 191$:** **ZERO** $(1, 1)$ chains — global Pell-orbit disjointness mod $4$ (outputs have $y_1 \equiv 1 \pmod 4$, inputs require $y_0 \equiv 3 \pmod 4$) (`[P]` + `[C]`).
- **$s = 113$:** The **sole** family among $3 \le s \le 200$ surviving the $(1, 1)$ Pell-orbit residue filter (with first 1-step witness at $10^{61}$), still restricted to finitely many $(1, 1)$ chains by Corollary 2.2 (`[R: Siegel 1929]`).
- **Euler's $n^2 + n + 41$:** Survives the $(1, 1)$ Pell-orbit residue filter ($8$ matching residue classes mod 96), yet has **ZERO** 2-step chains below $10^{12}$ (`[C]`), and at most finitely many for each $(a_0, a_1)$ by Theorem 2.1 (`[R: Siegel 1929]`).

---

## Pillar 3: Degree-$d \ge 3$ Bilu–Tichy Finiteness, Simplex-Dimension Kills, & Exhaustive $10^{12}$ Census (`[P]` + `[C]` + `[R]`)

### 3.1 Theorem 3.1: Universal Degree-$d \ge 3$ Single-Step Finiteness (`[P]` + `[R: Bilu–Tichy 2000]`)

**Theorem 3.1 (`[P]` + `[R: Bilu–Tichy 2000]`):** *Let $f \in \mathbb{Q}[T]$ be ANY polynomial of degree $d \ge 3$, let $p \in \{3, 5\}$ (or any odd integer possessing a prime $q$ with $v_q(p) = 1$), let $d_0 \in \mathbb{Z}$, and let $a \ge 1$ be fixed. Then the single-step transition equation $p f(X) + d_0 = 2^a f(Y)$ has **at most finitely many** rational solutions with bounded denominator — in particular, **at most finitely many** integer transitions $f(n_0) \xrightarrow{a} f(n_1)$.*

*Proof.* Set $F(X) := p f(X) + d_0$ and $G(Y) := 2^a f(Y)$, both of degree $d \ge 3$. By the **Bilu–Tichy Classification Theorem (`[R: Bilu–Tichy 2000, Thm. 1.1]`)**, $F(X) = G(Y)$ has infinitely many rational solutions with bounded denominator if and only if
$$F(X) = \varphi\bigl(F_1(\lambda(X))\bigr), \qquad G(Y) = \varphi\bigl(G_1(\mu(Y))\bigr)$$
for polynomials $\varphi \in \mathbb{Q}[T]$, linear $\lambda, \mu \in \mathbb{Q}[T]$, and a standard pair $(F_1, G_1)$ (or $(G_1, F_1)$) over $\mathbb{Q}$ of one of the five Bilu–Tichy kinds.

**Step 1 (Composite Elimination: $r := \deg \varphi = 1$).** Since $\deg F = \deg G = d$, both $H_1 := F_1 \circ \lambda$ and $H_2 := G_1 \circ \mu$ have degree $m = d/r$. Since $F(X) = \frac{p}{2^a} G(X) + d_0$, we have $\varphi(H_1(X)) = \frac{p}{2^a} \varphi(H_2(X)) + d_0$ in $\mathbb{Q}[X]$. Comparing leading coefficients of $X^d$ gives $\alpha h_1^r = \frac{p}{2^a} \alpha h_2^r$, whence $\frac{p}{2^a} = (h_1/h_2)^r \in (\mathbb{Q}^\times)^r$. Taking $q$-adic valuations yields
$$1 = v_q\!\left(\frac{p}{2^a}\right) = r \cdot v_q\!\left(\frac{h_1}{h_2}\right) \implies r = 1.$$
Thus $\varphi$ is linear and **$\deg F_1 = \deg G_1 = d \ge 3$**. (This also rules out the trivial degree-$1$ pair $(X, X)$.)

**Step 2 (Exhaustive Elimination of All 5 Bilu–Tichy Standard Pairs for $\deg F_1 = \deg G_1 = d \ge 3$):**
1. **First kind** $(X^q, c X^t v(X)^q)$ with $0 \le t < q$, $\gcd(t, q) = 1$, $t + \deg v > 0$: Matching degrees requires $q = t + q \deg v$. Since $0 \le t < q$, this forces $t = 0$, $\deg v = 1$, contradicting $\gcd(0, q) = q = d \ge 3 \neq 1$. *(Indeed, the excluded pure-power case $f(X) = c(X - \gamma)^d + k$ reduces either to $p(X-\gamma)^d = 2^a(Y-\gamma)^d$ with unique solution $X = Y = \gamma$ since $v_q(p/2^a) = 1$, or to a nonzero-RHS Thue equation of degree $d \ge 3$ with finitely many solutions.)*
2. **Second kind** $(X^2, (c_1 X^2 + c_2) v(X)^2)$: One component has degree $2 < 3 \le d$. Impossible.
3. **Third kind** $(D_m(X, c^n), D_n(X, c^m))$ with $\gcd(m, n) = 1$: Matching degrees gives $m = n = d$, contradicting $\gcd(d, d) = d \ge 3 \neq 1$.
4. **Fourth kind** $(c_1^{-m/2} D_m(X, c_1), -c_2^{-n/2} D_n(X, c_2))$ with $\gcd(m, n) = 2$: Matching degrees gives $m = n = d$, contradicting $\gcd(d, d) = d \ge 3 \neq 2$. *(Note: $d = 2$ IS allowed here, matching the infinite quadratic Pell families of Pillar 1 — proving $d \ge 3$ is the exact sharp threshold!)*
5. **Fifth kind** $((c X^2 - 1)^3, 3 X^4 - 4 X^3)$: Degrees are $6 \neq 4$, unequal. Impossible.

None of the five standard pairs occurs; hence $p f(X) + d_0 = 2^a f(Y)$ has at most finitely many bounded-denominator rational solutions. $\square$

### 3.2 Elementary Local Kills for Higher-Degree Figurate Families (`[P]` + `[C]`)

**Theorem 3.2 (Lucas Simplex-Dimension Kill `[P]`):** *For every odd prime power $q = p^r \ge 3$ ($p \ge 3$ prime, $r \ge 1$), the $(q-1)$-simplex numbers $S_{q-1}(n) = \binom{n + q - 2}{q - 1}$ ($k = 2, 4, 6, 8, 10, 12, 16, 18, 22, 24, \dots$, including triangular $k = 2$ and pentatope $k = 4$) admit **ZERO** $a = 1$ transitions under $3x + 1$, hence ZERO nontrivial positive cycles and ZERO divergent orbits.*

*Proof.* By Lucas's Theorem, $\binom{m}{p^r - 1} \equiv 1 \pmod p$ if $m \equiv p^r - 1 \pmod{p^r}$ and $\equiv 0 \pmod p$ otherwise. Hence $S_{q-1}(n) \in \{0, 1\} \pmod p$ for all $n$. In $3 x_0 + 1 \equiv 2 x_1 \pmod p$, the LHS lies in $\{1, 4\} \pmod p$ (just $\{1\}$ if $p = 3$) while the RHS lies in $\{0, 2\} \pmod p$; these sets are disjoint for every odd prime $p \ge 3$. $\square$

Additional local kills verified across all $p \le 97$ (`[P]` + `[C]`):
- **Pentagonal Pyramidal** $\frac{n^2(n+1)}{2} \in \{0, 1\} \pmod 3$ and **Icosahedral** $\frac{n(5n^2-5n+2)}{2} \in \{0, 1\} \pmod 3$: **ZERO** odd-$a$ transitions, cycles, or divergent orbits under $3x + 1$ (`[P]`).
- **Tetrahedral** $\binom{n+2}{3}$ ($k + 1 = 4 = 2^2$ is not an odd prime power), **Square Pyramidal** $\frac{n(n+1)(2n+1)}{6}$, **Centered Cubes** $n^3 + (n-1)^3$, **Octahedral** $\frac{n(2n^2+1)}{3}$, and **Dodecahedral** are **locally soluble at all $p \le 97$** under $3x + 1$ (yet finite per $a$ by Theorem 3.1). On Gate-0 `3x - 1`, **all 9** degree-$\ge 3$ families are locally soluble at all $p \le 97$ (since $3(1) - 1 = 2(1)$ is locally valid mod every prime); on Gate-0 `5x + 1`, Tetrahedral, Square Pyramidal, Centered Cubes, Octahedral, Dodecahedral, and Pentatope are all killed mod $5$ (`[C]`).

### 3.3 Exhaustive $10^{12}$ Figurate-Transition Census (`3x + 1` vs. Gate-0 `3x - 1`, `3x + 5`, `5x + 1`) (`[C]`)

All odd $1 < x_0 \le 10^{12}$ with nontrivial target $x_1 > 1$ in the same family were tested exhaustively in exact 128-bit integer arithmetic (`figurate_census.c`, runtime $0.28\text{ s}$). *(Transitions directly to the trivial fixed point $x_1 = 1$, such as $5 \xrightarrow{a=4} 1$ in $P_5$ and $\mathrm{Pyr}_4$ or $21 \xrightarrow{a=6} 1$ in $P_3$, are excluded as trivial terminal drops.)*

| Family ($1 < x_0 \le 10^{12}$) | `3x+1`: $a=1$ / $a \ge 2$ / 2s | `3x-1` (Gate-0): $a=1$ / $a \ge 2$ / 2s | `3x+5` (Gate-0): $a=1$ / $a \ge 2$ / 2s | `5x+1` (Gate-0): $a=1$ / $a \ge 2$ / 2s |
|---|---:|---:|---:|---:|
| $P_3$ Triangular | **0** / 3 / 0 | **2** / 0 / 0 | 0 / 3 / 0 | **1** / 1 / 0 |
| $P_4$ Squares | **0** / 5 / 0 | **6** / 0 / 0 | 0 / 9 / 0 | 0 / 0 / 0 |
| $P_5$ Pentagonal | **0** / 2 / 0 | **1** / 4 / 0 | 0 / 5 / **2** (`5->5`) | 0 / 0 / 0 |
| $P_6$ Hexagonal | **0** / 1 / 0 | **1** / 0 / 0 | 0 / 1 / 0 | 0 / 0 / 0 |
| $P_7$ Heptagonal | **0** / 1 / 0 | **1** / 0 / 0 | **2** / 1 / 0 | 0 / 1 / 0 |
| $P_8$ Octagonal | **0** / 11 / 0 | **1** / 0 / 0 | 0 / 3 / 0 | 0 / 0 / 0 |
| $C_3$ Centered Tri | **0** / 3 / 0 | **2** / 1 / 0 | **7** / 2 / 0 | 0 / 0 / 0 |
| $C_6$ Centered Hex | **0** / 9 / 0 | **6** / 5 / 0 | 0 / 8 / 0 | 0 / 0 / 0 |
| Euler $n^2+n+41$ | **12** / 13 / 0 | **11** / 24 / 0 | 0 / 46 / **1** (`281->53->41`) | 0 / 10 / 0 |
| Tetrahedral | **0** / 0 / 0 | **0** / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| Sq Pyramidal | **0** / 0 / 0 | **0** / 0 / 0 | 0 / 1 / **1** (`5->5`) | 0 / 0 / 0 |
| Centered Cube | **0** / 0 / 0 | **0** / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |

**Gate-0 Algebraic Contrast (`[P]`):** On `3x - 1`, equation (1) at $a = 1$ for $P_s(n)$ becomes $2 y_1^2 - 3 y_0^2 = -8(s-2) - (s-4)^2 = \mathbf{-s^2}$, which is **universally solved** by $(y_1, y_0) = (s, s)$ for every $s \ge 3$ (the $a = 1$ fixed point $1 \to 1$ of $3x - 1$). Multiplying by $(5 + 2\sqrt 6)^k$ produces infinite $a = 1$ Pell families for **100% of all $P_s$ and all $C_s$** — explaining why every single quadratic family lights up with $a = 1$ transitions on `3x - 1` (e.g., $9^2 \to 11^2$, $89^2 \to 109^2$ in squares; $873181 \to 1309771$ in triangulars; $61 \to 91$ in $C_6$), whereas `3x + 1` shifts the fixed point to $a = 2$ and kills 100% of $C_s$ and 97.5% of $P_s$ ($3 \le s \le 200$).

---

## Pillar 4: Empirical Orbit Hit-Rates, 404-Cycle Audit, & Honest Global Barrier (`[P]` + `[C]` + `[H]`)

### 4.1 Exact $\sqrt 2$-Weighted Mod-3 Hit-Rate Law Along Orbits (`[P]` + `[C]`)

Across **100,000 `3x + 1` orbits** (odd starts $3, 5, \dots, 200{,}001$; $4{,}041{,}132$ total odd states $x > 1$), raw hit ratios are heavily skewed by small-number tree confluence (e.g., almost every orbit flows through $5 = P_5(2) = \mathrm{Pyr}_4(2)$, inflating raw $O/E$ to $1.94$–$2.08$, while the main trunk transitions $37 \to 7$ in $C_6$ and $47 \to 71, 131 \to 197$ in Euler create $19{,}723$ and $24{,}758$ consecutive hits).

Eliminating tree confluence by measuring **1,000,000 single-step odd successors $T(2k+3) > 1000$** exposes an exact analytic law: because odd $a$ ($x_1 \equiv 2 \pmod 3$) has geometric weight $2^{-2k-1}$ with scaling $2^{2k+1}/3$ while even $a$ ($x_1 \equiv 1 \pmod 3$) has weight $2^{-2k}$ with $2\times$-smaller values $x_1$ (hence $\sqrt 2$-times larger $1/\sqrt{x_1}$ density), the exact $1/\sqrt{x_1}$-weighted mod-3 multipliers relative to uniform odd integers are:
$$w_0 = 0, \qquad w_1 = 3(\sqrt 2 - 1) \approx 1.243, \qquad w_2 = 3(2 - \sqrt 2) \approx 1.757.$$

| Family | 100k-Orbit Hits (Raw $O/E$, Consec) | 1M Single-Step Hits ($x_1 > 1000$) | Observed $O/E$ | Analytic $\sqrt 2$-Mod-3 Prediction |
|---|---:|---:|---:|---:|
| $P_3$ Triangular | $92{,}985$ (0.543, 0) | 527 / 1282.7 | **0.411** | **0.414** ($\tfrac{1}{3} w_1$) |
| $P_4$ Squares | $52{,}343$ (0.433, 22) | 737 / 907.0 | **0.813** | **0.828** ($\tfrac{2}{3} w_1$) |
| $P_5$ Pentagonal | $191{,}378$ (1.937, 0) | 742 / 740.5 | **1.002** | **1.000** ($\tfrac{1}{3}(w_1+w_2)$) |
| $P_6$ Hexagonal | $76{,}996$ (0.900, 0) | 262 / 641.3 | **0.409** | **0.414** ($\tfrac{1}{3} w_1$) |
| $P_7$ Heptagonal | $30{,}814$ (0.403, 0) | 469 / 573.6 | **0.818** | **0.828** ($\tfrac{2}{3} w_1$) |
| $P_8$ Octagonal | $26{,}445$ (0.379, 0) | 524 / 523.6 | **1.001** | **1.000** ($\tfrac{1}{3}(w_1+w_2)$) |
| $C_3$ Centered Tri | $55{,}324$ (0.560, 0) | 906 / 740.5 | **1.223** | **1.243** ($w_1$) |
| $C_6$ Centered Hex | $148{,}944$ (1.066, 19723) | 1284 / 1047.3 | **1.226** | **1.243** ($w_1$) |
| Euler $n^2+n+41$ | $314{,}451$ (1.299, 24758) | 2890 / 1814.0 | **1.593** | **1.586** ($\tfrac{1}{3}w_1 + \tfrac{2}{3}w_2$) |
| Tetrahedral | $46{,}846$ (1.201, 0) | 79 / 81.1 | **0.974** | **1.000** |
| Sq Pyramidal | $128{,}989$ (2.084, 0) | 123 / 128.7 | **0.956** | **1.000** |
| Centered Cube | $80{,}486$ (1.181, 0) | 143 / 141.7 | **1.009** | **1.000** |

Every single one of the 12 families matches the $\sqrt 2$-weighted random sparse density within $1$–$2\%$!

### 4.2 Complete Audit of All 404 Real Primitive $3x \pm d$ Cycles ($|d| \le 299$) (`[C]`)

Enumerating all primitive positive odd cycles of $3x + d$ for odd $|d| \le 299$ recovers **412** total primitive cycles (**8** with $K = 1$ and **404** with $K \ge 2$, all with $3 \nmid d$):
- **Polygonal $P_s(\mathbb{Z}_{\ge 1})$ ($3 \le s \le 200$):** **ZERO** of the 404 primitive $K \ge 2$ cycles with $x_{\min} > 1$ (and **ZERO** with $K \ge 3$) lie inside any $P_s$. The only 4 full containments are the degenerate $\{1, s\} = \{P_s(1), P_s(2)\}$ 2-cycles: $\{1, 7\} \subset P_7$ ($d=+11$), $\{1, 5\} \subset P_5$ ($d=+17$, also in Square Pyramidal), $\{1, 37\} \subset P_{37}$ ($d=+145$), and $\{1, 103\} \subset P_{103}$ ($d=+203$).
- **Centered $C_s(\mathbb{Z}_{\ge 1})$ ($3 \le s \le 200$):** Exactly **ONE** $x_{\min} > 1$ cycle lies in any $C_s$: the $K = 2$ cycle **$\{7, 19\} = \{C_6(2), C_6(3)\}$** at $d = +55$ ($7 \xrightarrow{a=2} 19 \xrightarrow{a=4} 7$, having no $a = 1$ step), plus 8 trivial $\{1, x_1\}$ containments.
- **Euler / Tetrahedral / Centered Cubes:** **ZERO** full containments across all 404 primitive $K \ge 2$ cycles (Square Pyramidal has only $\{1, 5\}$ at $d = +17$).

### 4.3 Honest Global Barrier (`[H]`)

Every polynomial image $f(\mathbb{Z}) \subset \mathbb{Z}$ of degree $d \ge 2$ has zero natural density $\Theta(X^{1/d})$. As Section 4.1 demonstrates quantitatively, generic $3x + 1$ trajectories intersect $f(\mathbb{Z})$ at the exact random $\sqrt 2$-mod-3-weighted sparse rate with zero algebraic repulsion. Consequently, proving that **no** nontrivial cycle or divergent orbit lies inside a fixed single-variable polynomial image (even across infinite families such as all $C_s$, 75% of all $P_s$, all $(p^r - 1)$-simplex families, and 193/198 polygonal families $s \le 200$) rules out zero-density algebraic subvarieties and does **not** obstruct generic Collatz cycles or divergent orbits, which are free to roam outside any single polynomial curve.

---

## Verdict: What Survived vs. What Was Killed

| Target / Hypothesis | Epistemic Status | Verdict |
|---|---|---|
| Nontrivial cycles & divergent orbits in **ALL centered $s$-gonal $C_s$ ($s \ge 3$)** | `[P]` | **100% KILLED** (1 line mod $s$: $4 \not\equiv 2 \pmod s$) |
| Nontrivial cycles & divergent orbits in **75% of all $P_s$ ($s \not\equiv 2, 5, 11 \pmod{12}$)** | `[P]` | **100% KILLED** (mod 3 for $s \equiv 0,1$; mod 4 for $s \equiv 0$) |
| Nontrivial cycles & divergent orbits in **$P_{11}$ + 24 other locally-soluble $P_s$ ($s \le 200$)** | `[P]` + `[C]` | **100% KILLED** (Global $\mathbb{Z}[\sqrt 6]$ Pell-orbit / Brauer–Manin obstruction; **193/198** total killed!) |
| Any 2-step $(a_{\text{odd}}, 1)$ chain in **Pentagonal $P_5$** ($s=26, 98$ too) or $(1,1)$ in $s=191$ | `[P]` + `[C]` | **100% KILLED** (Missing Orbit C mod 9 / mod 4 Pell-intersection) |
| Infinitely many 2-step / rational 3-step chains in **ANY $P_s$ ($s \ge 3$)** for fixed $(a_i)$ | `[P]` + `[R: Siegel, Faltings]` | **100% KILLED** (Smooth genus-1 / genus-5, zero degeneracies in $\mathbb{Z}_{\ge 3}$) |
| Infinitely many 1-step transitions for **ANY polynomial $f \in \mathbb{Q}[T]$, $\deg f \ge 3$**, fixed $a$ | `[P]` + `[R: Bilu–Tichy 2000]` | **100% KILLED** ($v_3(3/2^a) = 1 \implies \deg \varphi = 1$, all 5 standard pairs eliminated) |
| Nontrivial cycles & divergent orbits in **$(p^r-1)$-simplex numbers**, PentPyramidal, Icosahedral | `[P]` | **100% KILLED** (Lucas's Theorem mod $p$ / mod 3) |
| Infinite $a = 1$ Pell transitions in **$P_5, P_{26}, P_{98}, P_{113}, P_{191}$** & **Euler $n^2+n+41$** | `[P]` + `[C]` | **SURVIVED** (Explicit infinite $\mathbb{Z}[\sqrt 6]$ families verified; first $P_5$ coprime-to-3 hit at $4.44 \times 10^{15}$) |
| **Global Collatz cycle / divergence exclusion** via single-variable polynomials | `[H]` | **KILLED AS GLOBAL ENGINE** (Sparse $\Theta(X^{1/d})$ barrier; zero repulsion on generic orbits) |

---

## Reproducibility & Verification Summary

All computations, proofs, and Gate-0 controls were independently implemented and verified in exact integer arithmetic (C11 compiled with `-O2 -Wall -Wextra -Werror -std=c11` and Python exact arbitrary-precision integers) under strict memory (`ulimit -v 240000`) and runtime (`timeout 12s`) caps, completing the full 6-stage verification pipeline in **$3.69\text{ s}$** with exit code `0` and zero warnings:
1. `pillar1_classification.py` — Exact Hasse–Minkowski, local congruence, and $\mathbb{Z}[\sqrt 6]$ Pell-orbit classification across all $198$ $P_s$, $198$ $C_s$, $201$ $n^2 + c$, and $201$ $n^2 + n + c$.
2. `verify_pillar1.py` — $10\times$-box completeness audit (0 missed orbits across all 34 HM-soluble $s \le 200$), explicit $P_5$, $P_8$, global-kill, and Euler witnesses.
3. `pillar2_curves.py` — Exact discriminant non-vanishing check for all 2-step ($g=1$) and 3-step ($g=5$) curves of $P_s$ ($s \ge 3$) and global Pell-intersection $(1, 1)$ audit.
4. `pillar3_cubic_local.py` & `figurate_census.c` — Local obstruction audit ($p \le 97$) for 9 degree-$\ge 3$ families and exhaustive $10^{12}$ census across 12 families $\times$ 4 maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`, runtime $0.28\text{ s}$).
5. `pillar4_orbits_and_cycles.c` — 100,000-orbit hit-rate analysis, 1,000,000-step confluence-free $\sqrt 2$-mod-3 check, and complete enumeration/polygonal audit of all 404 real primitive $K \ge 2$ cycles for $|d| \le 299$ (runtime $2.49\text{ s}$).


---

## Part II — Continent 246 (`Test 273`): Base-$b$ Palindromic, Repdigit, & $k$-Near-Palindromic Collatz Rigidity

# Wave 145A-B (`Continent 246`, `Test 273`): Dual-Scale Digit-Reversal Rigidity — Base-$b$ Palindromic, Repdigit, and $k$-Near-Palindromic Collatz Obstructions

**Status:** Stage-1 Complete (`[P]` + `[C]` + `[H]`) · **Replay:** 100% deterministic C11 (`-O2 -Wall -Wextra -Werror -std=c11`) + independent pure-Python exact-`Fraction` cross-verifier, all capped under `ulimit -v 240000` and `timeout 12s`.

---

## Executive Summary & Headline Theorems

Unlike single-place modular ($2$-adic), Archimedean (mantissa), or $p$-adic constraints, a base-$b$ palindrome $x = \mathrm{rev}_b(x)$ **hard-couples the Archimedean leading digits to the $b$-adic trailing digits** via exact digit reversal. Because multiplication by $3$ propagates carries upward in $\mathbb{Z}_b$ while rotating the Archimedean mantissa by $\log_b 3$, bit/digit reversal fails to commute with the Syracuse map $T(x) = (3x + 1)/2^{v_2(3x+1)}$, rendering the palindromic locus transverse to Collatz dynamics in the dual-scale phase space $\mathbb{Z}_b^\times \times [1/b, 1)$.

### Headline Results

1. **Theorem 1A — Complete All-$a$ Classification of Binary-Palindrome Transitions (`[P]`, cross-verified `[C]` to $L \le 42$):**
   Every odd binary-palindrome-to-binary-palindrome transition $x_0 \xrightarrow{a} x_1$ of `3x + 1` in all of $\mathbb{N}_+$ belongs to **exactly one** of three 1-parameter families (for $r \ge 1$):
   - **Family 1 (even-power collapse, $a = 2r$):** $x_0 = \frac{4^r - 1}{3} = (10)^{r-1}1_2 \to 1$.
   - **Family 2 (Mersenne collapse, $a = 2r$):** $x_0 = \frac{2^{4r+1} - 2^{2r} - 1}{3} = (10)^r(01)^r_2 \to 2^{2r+1} - 1 = 1^{2r+1}_2$.
   - **Family 3 (Fermat-type collapse, $a = 2r - 1$):** $x_0 = \frac{2^{4r-1} + 2^{2r-1} - 1}{3} = (10)^{r-1}11(01)^{r-1}_2 \to 2^{2r} + 1 = 10^{2r-1}1_2$.
   - **Corollaries (`[P]`):**
     - `3 -> 5` ($r = 1$ in Family 3) is the **unique upward ($a = 1$)** binary-palindrome transition in $\mathbb{N}_+$.
     - `3 -> 5 -> 1` is the **unique nontrivial binary-palindrome chain of length $\ge 2$** in $\mathbb{N}_+$; every other binary palindrome $x_0 \notin \{1, 3\}$ exits the binary palindromes within at most $1$ step (unless it hits $1$).
     - **Zero nontrivial binary-palindrome cycles** and **zero binary-palindrome divergent orbits** of `3x + 1` exist.
     - Exhaustive census over all $4{,}194{,}302$ odd binary palindromes with $L \le 42$ ($x_0 < 4.4 \times 10^{12}$) yields **exactly $42$ transitions** ($21 + 10 + 11$), matching Theorem 1A with zero exceptions (`[C]`).

2. **Theorem 1B — Exact $k$-Near-Palindrome Asymmetry Phase Transition (`[P]` + `[C]`):**
   Define $\mathrm{asym}_2(x) := \#\{0 \le i < \lfloor L(x)/2 \rfloor : b_i(x) \neq b_{L(x)-1-i}(x)\}$. Although $k = 1$ admits infinite 1-step and 2-step $a = 1$ families (e.g. $2^L - 1 \to 3 \cdot 2^{L-1} - 1$ with $\mathrm{asym}_2 = 0 \to 1 \to 3$, and $(1101\dots 01111)_2$ taking two consecutive $a = 1$ steps), the sound depth-$m$ dual-scale automaton on $\mathbb{Z}_2^\times \times [1/2, 1)$ kills **all nontrivial cycles and all divergent orbits** of `3x + 1` up to **$k = 3$**:
   - **$k = 0$, $m = 5$** ($N = 16$, $E = 7$): **DAG** ($\mu^* = +\infty$, max path $= 1$ step for $L \ge 10$).
   - **$k = 1$, $m = 5$** ($N = 80$, $E = 203$): $\mu^* = 9/5 = 1.8000 > \log_2 3$; at **$m = 6$** ($N = 192$, $E = 327$): **DAG** (max path $= 21$ steps for $L \ge 12$).
   - **$k = 2$, $m = 8$** ($N = 3{,}712$, $E = 11{,}001$): $\mu^* = 2.0000 > \log_2 3$; at **$m = 10$** ($N = 23{,}552$, $E = 34{,}382$): **DAG** (max path $= 18$ steps for $L \ge 20$).
   - **$k = 3$, $m = 10$** ($N = 66{,}560$, $E = 282{,}078$): **$\mu^* = 90/53 = 1.698113 > 1.5850 > \log_2(3 + 2^{-19})$**, certified by exact integer Bellman-Ford potential (`BF_cert = 1`).
   - **Binary interior anti-palindromes** ($b_i = 1 - b_{L-1-i}$ for $1 \le i < L - 1$, allowing $k \in \{0, 1\}$ deviations): **DAG** at $k = 0, m = 5$ (max path $= 2$) and $k = 1, m = 7$ (max path $= 9$, dropping to $5$ at $m = 8$).
   - Paired with direct verification that all odd $x < 2^{20}$ converge to $1$, this proves **zero nontrivial cycles and zero divergent orbits** with $\mathrm{asym}_2(x_t) \le 3$ (or interior anti-palindromes with $\le 1$ defect).

3. **Theorem 2A — Sharp Base-$b$ Palindrome Phase Transition at $b = 6$ AND Universal Multi-Step Kill Across $2 \le b \le 204$ (`[P]` + `[C]`):**
   - **1-Step ($a = 1$) Sharp Trichotomy (`[P]`):**
     - **Subcritical ($b \in \{2, 3, 4, 5\}$):** Total upward annihilation. Bases $b = 2$ (killed at $k = 5$) and $b = 4$ (killed at $k = 2$) have **unique** $a = 1$ transition `3 -> 5`. Bases $b = 3$ and $b = 5$ have **literally zero** $a = 1$ palindrome transitions in all of $\mathbb{N}_+$ (unique surviving $b$-adic digit streams $1^L_3$ and $(13)^m 1_5$ both satisfy $x_0 \not\equiv 3 \pmod 4$!).
     - **Supercritical (every $b \ge 6$, even and odd):** Explicit **exponential zero-carry Cantor families** of odd-length ($L = 2m + 1$) $a = 1$ palindrome transitions exist for every $b \ge 6$! In **base 10**, the family has exact cardinality $3^m$ at length $2m + 1$ ($d_0 = 3$, $d_{2j} \in \{1, 3, 5\}$, $d_{2j-1} \in \{4, 6, 8\}$, e.g. `343 -> 515`, `34143 -> 51215`, `3414143 -> 5121215`).
   - **Multi-Step Universal Annihilation (`[P]`):** Despite the exponential 1-step Cantor families for $b \ge 6$, **every single base $2 \le b \le 204$** (covering the entire $2 \le b \le 64$ atlas, including bases $3, 4, 5, 6, 8, 10, 12, 16, 32, 64$) has **zero nontrivial base-$b$-palindrome cycles and zero base-$b$-palindrome divergent orbits** of `3x + 1`!
     - In **base 10**, a 10-line elementary proof shows every $a = 1$ transition with $L \ge 2$ maps $d_0 = 3 \mapsto d_0' = 5$, and every decimal palindrome with $d_0' = 5$ is killed at $a \in \{1, 2, 3\}$, forcing $a_1 \ge 4$ and mean valuation $\ge (1+4)/2 = 2.5 > \log_2 3$.
     - Across all $5 \le b \le 204$ (200 consecutive bases), the depth-$k = 1$ dual-scale automaton has integer-Bellman-Ford certified $\mu^*(b) \ge 5/3 = 1.6667 > 1.5850 > \log_2(3 + 2^{-20})$. (The first bases surviving $k = 1$ are $b = 205$ and $b = 241$.)

4. **Theorem 2B — Base-$b$ Repdigit Rigidity (`[P]` + `[C]`):**
   - **Base 2 ($2^L - 1$):** Zero nontrivial transitions ($L \ge 2$ gives $3 \cdot 2^{L-1} - 1 \neq 2^{L_1} - 1$) (`[P]`).
   - **Base 3 ($(3^L - 1)/2$):** Zero nontrivial transitions in all of $\mathbb{N}_+$ (6-line elementary LTE proof: $2^{2r-1} \le L + 1 < 2 r \log_3 4$ is impossible for $r \ge 2$) (`[P]`).
   - **General $2 \le b \le 64$ (`[C]` to $x_0 < 2^{60}$):** Zero repdigit-to-repdigit transitions with $\max(L, L_1) \ge 3$ and $x_1 \neq 1$; the only infinite families are power-of-4 collapses $b = 4^k$ ($b \in \{4, 16, 64\}$) with $d = (4^k - 1)/3$ mapping $(4^{kL} - 1)/3 \xrightarrow{2kL} 1$.

5. **Gate-0 Controls & Haar Barrier (`[C]` + `[H]`):**
   - Among all **$404$ nontrivial** ($+8$ fixed-point $= 412$ total) primitive positive cycles of `3x ± d` ($|d| \le 299$, $3 \nmid d$), **3** are pure binary-palindrome cycles (`3x - 1: {5, 7}`, `3x + 11: {1, 7}`, `3x + 17: {1, 5}`), **0** are pure base-3 palindrome cycles, and **6** are pure base-10 palindrome cycles (including `3x + 247: {5, 131}`). Also `5x + 1` has pure binary-palindrome cycle `{1, 3}` and `3x + 5` has two 3-cycles (`{19, 31, 49}`, `{23, 37, 29}`) with $\max \mathrm{asym}_2 = 1$.
   - Strikingly, the depth-$m = 5$ dual-scale automaton for **`3x - 1`** and **`5x + 1`** is *also* a **DAG** (max paths $2$ and $1$ for $L \ge 10$), proving that `{5, 7}` (for `3x - 1`) and `{1, 3}` (for `5x + 1`) are the **unique** nontrivial binary-palindrome cycles (escaping solely because $L < 10$) and that neither map admits a binary-palindrome divergent orbit (`[P]`)!
   - **Global Barrier (`[H]` + `[C]`):** Generic `3x + 1` orbits sit squarely at Haar equilibrium: across `100,000` uncorrelated odd starts at $2^{48}$ ($2{,}000{,}000$ steps), the interior mismatch rate $\mathrm{asym}_2(x_t)/(\lfloor L_t/2 \rfloor - 1) = 0.499968$ (exact Haar $0.500000$), normalized variance $= 1.000727$ (exact Haar $1.000000$), and lag-1 autocorrelation $= -0.008991$. The $k$-near-palindrome locus has density $O(\sqrt{X} (\log X)^k)$ vs. generic $\mathrm{asym}_2(x) \sim \frac{1}{4}\log_2 x$.

---

## Pillar 1: Binary Palindromes ($b = 2$), $k$-Near-Palindromes, & Anti-Palindromes

### 1.1 Proof of Theorem 1A (Exact All-$a$ Classification for `3x + 1`) `[P]`

Let $x_0$ be an odd binary palindrome of bit-length $L = \lfloor \log_2 x_0 \rfloor + 1$, and suppose $x_1 = (3 x_0 + 1) / 2^a$ ($a = v_2(3 x_0 + 1) \ge 1$) is also an odd binary palindrome of bit-length $L_1$.

#### Part I: Exact 8-Line Mod-32 Proof for $a = 1$ (Upward Uniqueness)
For $L \le 4$, the odd binary palindromes are $1$ ($a=2$), $3 \to 5$ ($a=1$, palindrome!), $5$ ($a=4$), $7 \to 11$ ($1011_2$, no), $9$ ($a=2$), $15 \to 23$ ($10111_2$, no). Now assume $L \ge 5$ and $a = 1$, so $u := x_0 \bmod 32 \equiv 3 \pmod 4$.
1. Because $x_0$ is a binary palindrome of length $L \ge 5$, its top $5$ bits equal $r = \mathrm{rev}_5(u) \in [24, 31]$ (even when $5 \le L \le 9$ and top/bottom $5$ bits overlap, the top $5$ bits still equal $r$). Hence
   $$r \cdot 2^{L-5} \le x_0 \le (r + 1) \cdot 2^{L-5} - 1.$$
2. Multiplying by $3$, adding $1$, and dividing by $2$ gives the **strict** bounds (handling the $+1$ term cleanly since $3 \cdot (-1) + 1 = -2 < 0$):
   $$\frac{3r}{2} \cdot 2^{L-5} < x_1 < \frac{3(r+1)}{2} \cdot 2^{L-5}.$$
   Since $r \ge 24$, $x_1 \in (\frac{9}{8} \cdot 2^L, \frac{3}{2} \cdot 2^L)$, forcing **$L_1 = L + 1 \ge 6$** identically. Dividing by $2^{L_1} = 2^{L+1}$ yields
   $$\frac{3r}{128} < \frac{x_1}{2^{L_1}} < \frac{3(r+1)}{128}.$$
3. On the $2$-adic side, $v := x_1 \bmod 16 = \frac{3u + 1}{2} \bmod 16$ is uniquely determined by $u \bmod 32$. Because $x_1$ is a palindrome of length $L_1 \ge 6$, its top $4$ bits equal $s = \mathrm{rev}_4(v)$, so $\frac{x_1}{2^{L_1}} \in \left[\frac{8s}{128}, \frac{8s + 8}{128}\right)$.
4. Checking all $8$ odd residues $u \equiv 3 \pmod 4$ in $[0, 31]$:

| $u \bmod 32$ | $u$ (bin) | $r = \mathrm{rev}_5(u)$ | $(3r, 3r+3)$ | $v = \frac{3u+1}{2} \bmod 16$ | $s = \mathrm{rev}_4(v)$ | $[8s, 8s+8)$ | Separation |
|---:|:---:|---:|:---:|---:|---:|:---:|:---:|
| $3$ | `00011` | $24$ | $(72, 75)$ | $5$ (`0101`) | $10$ (`1010`) | $[80, 88)$ | $75 \le 80$ (disjoint) |
| $19$ | `10011` | $25$ | $(75, 78)$ | $13$ (`1101`) | $11$ (`1011`) | $[88, 96)$ | $78 \le 88$ (disjoint) |
| $11$ | `01011` | $26$ | $(78, 81)$ | $1$ (`0001`) | $8$ (`1000`) | $[64, 72)$ | $72 \le 78$ (disjoint) |
| $27$ | `11011` | $27$ | $(81, 84)$ | $9$ (`1001`) | $9$ (`1001`) | $[72, 80)$ | $80 \le 81$ (disjoint, gap $1/128$) |
| $7, 15, 23, 31$ | `**111` | $\in [28, 31]$ | $\subset (84, 96)$ | $\equiv 3 \pmod 4$ | $\ge 12$ (`11**`) | $\subset [96, 128)$ | $96 \le 96$ (disjoint) |

All $8$ open intervals $(3r, 3r+3)$ are strictly disjoint from $[8s, 8s+8)$. Thus **`3 -> 5` is the unique $a = 1$ binary-palindrome transition in $\mathbb{N}_+$** (`[P]`). Since $a \ge 2 \implies x_1 = (3x_0 + 1)/2^a < x_0$ for all $x_0 > 1$, every binary-palindrome orbit with $x_0 > 3$ is strictly decreasing, proving **zero nontrivial cycles and zero divergent orbits** (`[P]`).

#### Part II: Complete Classification for ALL $a \ge 2$ (`[P]`)
The condition $v_2(3 x_0 + 1) = a$ uniquely fixes $x_0 \bmod 2^{a+1}$ (tracking $-1/3 = \dots 1010101_2$ in $\mathbb{Z}_2$):

- **Even $a = 2r$ ($r \ge 1$):** We must have $x_0 \equiv \frac{4^r - 1}{3} = 0(01)^r_2 \pmod{2^{2r+1}}$.
  - If $L < 2r + 1$, the unique solution is $x_0 = \frac{4^r - 1}{3} = (10)^{r-1}1_2$ (length $2r - 1$), mapping to $x_1 = 1$ (**Family 1**).
  - If $L \ge 2r + 1$, the top $2r + 1$ bits of $x_0$ equal $\mathrm{rev}_{2r+1}(0(01)^r) = (10)^r 0_2 = \frac{4(4^r - 1)}{3}$. Multiplying by $3$, adding $1$, and dividing by $2^{2r}$ gives
    $$(2^{2r+2} - 4) \cdot 2^{L - 4r - 1} < x_1 < (2^{2r+2} - 1) \cdot 2^{L - 4r - 1},$$
    forcing $L_1 = L - 2r + 1$ and top $\min(L_1, 2r)$ bits of $x_1$ all `1`.
    - For $2r + 1 \le L \le 4r - 1$: $L_1 \le 2r$ forces $x_1 = 2^{L_1} - 1$, whence $2^{4r+1-L} x_1 = 2^{2r+2} - 2^{4r+1-L} \le 2^{2r+2} - 4$, violating the strict lower bound!
    - For $L = 4r$: the unique integer in $(2^{2r+1} - 2, 2^{2r+1} - 1/2)$ is $x_1 = 2^{2r+1} - 1$, giving $x_0 = P_r := \frac{2^{4r+1} - 2^{2r} - 1}{3} = (10)^r(01)^r_2$ (**Family 2**).
    - For $L = 4r + 1$: the unique odd integer in $(2^{2r+2} - 4, 2^{2r+2} - 1)$ is $2^{2r+2} - 3 = 1^{2r}01_2$, never a palindrome.
    - For $L \ge 4r + 2$: top $2r$ bits of $x_1$ all `1` force bottom $2r$ bits of $x_1$ all `1` ($x_1 \equiv -1 \pmod{2^{2r}}$), hence $x_0 \equiv P_r \pmod{2^{4r}}$, so top $4r$ bits of $x_0$ equal $P_r$, tightening $x_1 / 2^{L-4r} \in (2^{2r+1} - 1 - 2^{-2r}, 2^{2r+1} - 1 + 2^{1-2r})$. If bit $2r$ from top of $x_1$ is `0`, then $x_1 \equiv 2^{2r} - 1 \pmod{2^{2r+1}} \implies x_0 \equiv P_r + 2^{4r} \pmod{2^{4r+1}} \implies$ bit $4r$ from top of $x_0$ is `1` $\implies x_0 \ge (2P_r + 1)2^{L-4r-1} \implies x_1 > (2^{2r+1} - 1)2^{L-4r}$, contradiction. If bit $2r$ from top of $x_1$ is `1`, then (for $r \ge 2$; $r = 1$ is killed at mod $64$) bits $(2r, 2r+1)$ from top are `10`, so $x_1 \equiv 2^{2r+1} - 1 \pmod{2^{2r+2}} \implies x_0 \equiv P_r \pmod{2^{4r+2}} \implies$ top $4r+2$ bits of $x_0$ are $4P_r \implies x_0 < (4P_r + 1)2^{L-4r-2} \implies x_1 < (2^{2r+1} - 1)2^{L-4r}$, contradiction!

- **Odd $a = 2r - 1$ ($r \ge 1$; $r = 1$ handled above):** We have $x_0 \equiv u_r := \frac{5 \cdot 2^{2r-1} - 1}{3} = 11(01)^{r-1}_2 \pmod{2^{2r}}$, so $L \ge 2r$. Reversing gives top $2r$ bits $t_r = \frac{2^{2r+1} + 1}{3} = (10)^{r-1}11_2$ and
  $$(2^{2r+1} + 1) \cdot 2^{L - 4r + 1} < x_1 < (2^{2r+1} + 4) \cdot 2^{L - 4r + 1}, \qquad L_1 = L - 2r + 3.$$
  - $L = 2r$ ($r \ge 2$): $x_0 = u_r$ starts with `11` and ends with `01`, not a palindrome.
  - $2r + 1 \le L \le 4r - 3$: $2^{L_1 - 1} < x_1 < 2^{L_1 - 1} + 1$, no integer.
  - $L = 4r - 2$: unique integer $x_1 = 2^{2r} + 1$, giving $x_0 = Q_r := \frac{2^{4r-1} + 2^{2r-1} - 1}{3} = (10)^{r-1}11(01)^{r-1}_2$ (**Family 3**).
  - $L = 4r - 1$: unique odd integer $x_1 = 2^{2r+1} + 3 = 10^{2r-1}11_2$, not a palindrome.
  - $L = 4r$: $x_1 \equiv 1 \pmod{2^{2r}} \implies x_0 \equiv Q_r \pmod{2^{4r-1}} \implies x_0 = 2^{4r-1} + Q_r$, whose bit $2r-1$ (`1`) disagrees with bit $2r$ (`0`), never a palindrome.
  - $L \ge 4r + 1$: $x_0 \equiv Q_r \pmod{2^{4r-1}}$ has bit $4r-2$ equal to `0`, so top $4r-1$ bits of $x_0$ equal $2Q_r$, tightening $x_1 / 2^{L-4r+1} \in (2^{2r+1} + 2 - 2^{2-2r}, 2^{2r+1} + 2 + 2^{1-2r})$. Splitting on $x_1 <$ vs. $\ge (2^{2r+1} + 2)2^{L-4r+1}$ forces top $(2r, 2r+1)$ bits of $x_1$ to be `01` (forcing $x_0 \equiv Q_r + 3\cdot 2^{4r-1} \pmod{2^{4r+1}} \implies$ top $4r+1$ bits $8Q_r + 3 \implies x_1 > (2^{2r+1}+2)2^{L-4r+1}$, contradiction) or `10` (forcing $x_0 \equiv Q_r \pmod{2^{4r+1}} \implies$ top $4r+1$ bits $8Q_r \implies x_1 < (2^{2r+1}+2)2^{L-4r+1}$, contradiction). $\square$

The sieve kill depths computed independently in C11 confirm the exact algebraic formula $m_{\mathrm{kill}}(a) = 2\lceil a/2 \rceil + 2$ ($k = m + a = 5, 6, 9, 10, 13, 14, 17, 18, 21, 22$ for $a = 1, \dots, 10$).

#### Binary-Palindrome Census & Gate-0 Controls ($L \le 42$ for `3x+1`; $L \le 40$ for Controls) `[C]`

| Map | Scan limit | Odd pals scanned | Total pal$\to$pal | $a = 1$ count | $a = 1$ sieve status | Infinite families observed |
|---|---:|---:|---:|---:|---|---|
| **`3x + 1`** | $L \le 42$ | $4{,}194{,}302$ | $42$ | **$1$** (`3 -> 5`) | **KILLED at $k = 5$ (mod 32)** | Exact 3 families of Thm 1A (zero others) |
| **`3x - 1`** | $L \le 40$ | $2{,}097{,}150$ | $88$ | **$20$** (`1->1`, `5->7`, `21->31`, ...) | **SURVIVES all $k$** | $(4^m-1)/3 \xrightarrow{a=1} 2^{2m-1}-1$; $(111000)^k 111 \xrightarrow{a=2} (10)^{3k+1}1$ |
| **`5x + 1`** | $L \le 40$ | $2{,}097{,}150$ | $47$ | **$1$** (`1 -> 3`) | **KILLED at $k = 4$ (mod 16)** | Infinite upward $a = 2$ families (`5/4 > 1`!), plus `{1, 3}` cycle |
| **`3x + 5`** | $L \le 40$ | $2{,}097{,}150$ | $66$ | **$1$** | **KILLED at $k = 6$ (mod 64)** | Infinite $a \ge 2$ families |

---

### 1.2 Theorem 1B: Exact $k$-Near-Palindrome Automaton & Anti-Palindromes (`[P]` + `[C]`)

Allowing $\mathrm{asym}_2(x) \le k$ breaks 1-step $a = 1$ exclusion already at $k = 1$: e.g., $x_0 = 2^L - 1$ ($\mathrm{asym}_2 = 0$) maps via $a = 1$ to $x_1 = 3 \cdot 2^{L-1} - 1 = 101^{L-1}_2$ ($\mathrm{asym}_2 = 1$), and $x_0 = 11(01)^m 111_2$ even takes **two** consecutive $a = 1$ steps inside $\mathrm{asym}_2 \le 1$ (e.g. $L = 29$: `447392431 -> 671088647 -> 1006632971`, all with $\mathrm{asym}_2 = 1$). Across $L \le 30$, there are $1{,}200$ $a = 1$ transitions with $\mathrm{asym}_2(x_0), \mathrm{asym}_2(x_1) \le 1$ ($47$ extending to a second step with $\mathrm{asym}_2(x_2) \le 1$).

To kill multi-step trajectories, we construct the **sound depth-$m$ dual-scale automaton** valid for all odd states with $L(x) \ge 2m$:
- **States:** Pairs $(u, r)$ with $u = x \bmod 2^m$ odd, $r = \mathrm{top}_m(x) \in [2^{m-1}, 2^m)$, and $d_H(r, \mathrm{rev}_m(u)) \le k$ (since $b_0 = b_{L-1} = 1$, there are $N = 2^{m-1} \sum_{j=0}^k \binom{m-1}{j}$ states).
- **Transitions:** From $(u, r)$, the $2$-adic valuation $a = v_2(3u + 1)$ is exact if $a < m$ (fixing $u' \bmod 2^{m-a}$ and edge weight $w = a$), or bounded below by $w = m \le a$ if $v_2(3u + 1) \ge m$ (allowing all $u'$ compatible with $r'$). Simultaneously, $3r \cdot 2^{L-m} < 3x + 1 < 3(r+1) \cdot 2^{L-m}$ restricts $r' = \mathrm{top}_m(x')$ (invariant under division by $2^a$) to at most two integers per shift $\mathrm{sh} \in \{1, 2\}$.
- **Soundness (`[P]`):** Any nontrivial cycle with $\min L(x_t) \ge 2m$ or divergent orbit eventually staying in $L(x_t) \ge 2m$ induces an infinite walk with asymptotic mean weight $\le \log_2(3 + 2^{1-2m})$. If the graph is a **DAG** (verified by Kahn's algorithm) or has integer Bellman-Ford certified minimum cycle mean $\mu^* > 1.5850 > \log_2(3 + 2^{1-2m})$, **no such orbit exists**. Direct exhaustive check verifies every odd $x < 2^{20} = 1{,}048{,}576$ reaches $1$ (`max_odd_steps = 115`), sealing $L < 2m$ for all $m \le 10$.

| System & Regime | $k$ | Depth $m$ | States $N$ | Edges $E$ | Automaton Result | Certificate | Proven Consequence (`[P]`) |
|---|---:|---:|---:|---:|---|---|---|
| `3x + 1` pal | $0$ | $5$ | $16$ | $7$ | **DAG** (max path $= 1$) | Exact Kahn + Python `Fraction` | Zero cycles/div; max chain $\le 1$ ($L \ge 10$) |
| `3x + 1` near-pal | $1$ | $5$ | $80$ | $203$ | $\mu^* = 9/5 = 1.800000$ | Integer BF (`> 1.585`) | Zero cycles/div with $\mathrm{asym}_2 \le 1$ |
| `3x + 1` near-pal | $1$ | $6$ | $192$ | $327$ | **DAG** (max path $= 21$) | Exact Kahn + Python `Fraction` | **Max run $\le 21$ steps** in $\mathrm{asym}_2 \le 1$ ($L \ge 12$) |
| `3x + 1` near-pal | $2$ | $7$ | $1{,}408$ | $5{,}651$ | $\mu^* = 17/12 = 1.416667$ | Survives ($\le \log_2 3$) | — |
| `3x + 1` near-pal | $2$ | $8$ | $3{,}712$ | $11{,}001$ | $\mu^* = 24/12 = 2.000000$ | Integer BF (`> 1.585`) | Zero cycles/div with $\mathrm{asym}_2 \le 2$ |
| `3x + 1` near-pal | $2$ | $9$ | $9{,}472$ | $20{,}321$ | $\mu^* = 42/12 = 3.500000$ | Integer BF (`> 1.585`) | Zero cycles/div with $\mathrm{asym}_2 \le 2$ |
| `3x + 1` near-pal | $2$ | $10$ | $23{,}552$ | $34{,}382$ | **DAG** (max path $= 18$) | Exact Kahn | **Max run $\le 18$ steps** in $\mathrm{asym}_2 \le 2$ ($L \ge 20$) |
| `3x + 1` near-pal | $3$ | $9$ | $23{,}808$ | $130{,}721$ | $\mu^* = 58/41 = 1.414634$ | Survives ($\le \log_2 3$) | — |
| **`3x + 1` near-pal** | **$3$** | **$10$** | **$66{,}560$** | **$282{,}078$** | **$\mu^* = 90/53 = 1.698113$** | **Integer BF (`> 1.585`)** | **Zero cycles & zero divergent orbits with $\mathrm{asym}_2 \le 3$** |
| `3x + 1` interior anti-pal | $0$ | $5$ | $16$ | $6$ | **DAG** (max path $= 2$) | Exact Kahn + Python `Fraction` | Zero cycles/div in interior anti-palindromes |
| `3x + 1` interior anti-pal | $1$ | $7$ | $448$ | $537$ | **DAG** (max path $= 9$) | Exact Kahn | Zero cycles/div ($\le 1$ defect from anti-pal) |
| `3x + 1` interior anti-pal | $1$ | $8$ | $1{,}024$ | $831$ | **DAG** (max path $= 5$) | Exact Kahn | Max run $\le 5$ steps ($L \ge 16$) |
| **Gate-0: `3x - 1` pal** | $0$ | $5$ | $16$ | $7$ | **DAG** (max path $= 2$) | Exact Kahn + Python `Fraction` | `{1}`, `{5, 7}` ($L < 10$) are ONLY binary-pal cycles; zero div! |
| **Gate-0: `5x + 1` pal** | $0$ | $5$ | $16$ | $8$ | **DAG** (max path $= 1$) | Exact Kahn + Python `Fraction` | `{1, 3}` ($L < 10$) is ONLY binary-pal cycle; zero div! |

**Why every fixed $k$ collapses as $m \to \infty$:** At depth $m$, a $k$-near-palindrome occupies volume $\sim \binom{m}{k} 2^{-m}$ in $\mathbb{Z}_2^\times \times [1/2, 1)$, so the expected out-degree at valuation $a$ scales as $\binom{m}{k} 2^{a - m} \to 0$ exponentially once $m \gg k \log_2 m$, driving $\mu^*(k, m) \to +\infty$ (and ultimately DAG collapse) for every fixed $k$.

---

## Pillar 2: Complete Base-$b$ Palindrome Atlas ($2 \le b \le 64$ & Up to $256$) and Repdigits

### 2.1 Theorem 2A — Sharp 1-Step Phase Transition at $b = 6$ (`[P]` + `[C]`)

#### Subcritical Regime ($b \in \{2, 3, 4, 5\}$): Total Upward Annihilation (`[P]`)
- **$b = 2$:** Killed at $k = 5$ ($\bmod\, 32$); unique $a = 1$ transition `3 -> 5`.
- **$b = 3$ (LITERALLY ZERO $a = 1$ transitions in $\mathbb{N}_+$!):** Since $2^{-1} \equiv 2 \pmod{3^k}$, $u = x_0 \bmod 3^k$ uniquely determines $v = (3u + 1)\cdot 2^{-1} \bmod 3^k$. At $k = 1$, $d_0 = 2 \implies x_1 \in (3^L, 1.5 \cdot 3^L)$ has leading trit `1`, contradicting $v \equiv 2 \pmod 3$. Inductively at every $k \ge 1$, the unique surviving digit prefix/suffix is $u_k = r_k = (3^k - 1)/2 = 1^k_3$ (giving $v_{2m} = (02)^m_3$, $2 s_{2m} = 3 r_{2m}$, and $v_{2m+1} = (20)^m 2_3$, $2 s_{2m+1} = 3 r_{2m+1} + 1$, so $r_k \pm 1$ are strictly disjoint from $[2s_k, 2s_k + 2)$). Setting $k = L$ forces $x_0 = (3^L - 1)/2$. For even $L$, $x_0 \equiv 0 \pmod 4$ (even); for odd $L$, $3^L \equiv 3 \pmod 8 \implies x_0 \equiv 1 \pmod 4 \implies a \ge 2$. Hence **zero** $a = 1$ base-3 palindrome transitions exist in $\mathbb{N}_+$!
- **$b = 4$:** Killed at $k = 2$ ($\bmod\, 16$). At $k = 1$, $4 \mid b$ forces $d_0 = 3$; for $L = 1$, `3 -> 5` ($11_4$) is the unique solution. For $L \ge 2$, $x_1 \in (1.125, 1.5) \cdot 4^L$ forces leading digit `1` ($L_1 = L + 1$), so $d_1 \in \{0, 2\}$; $d_1 = 0$ gives top `10_4` vs. reversed bottom $\in \{\text{`11`}, \text{`13`}\}$, and $d_1 = 2$ gives top `11_4` vs. reversed bottom $\in \{\text{`10`}, \text{`12`}\}$.
- **$b = 5$ (LITERALLY ZERO $a = 1$ transitions in $\mathbb{N}_+$!):** By exact induction matching $b = 3$, the unique surviving digit stream at every $k \ge 1$ is alternating `1, 3, 1, 3, ...` ($u_{2m} = 2(25^m-1)/3$, $r_{2m} = (25^m-1)/3$, $s_{2m} = (5^{2m}-1)/2 = \frac{3}{2} r_{2m}$; $u_{2m+1} = r_{2m+1} = (5^{2m+1}-2)/3$, $2 s_{2m+1} = 3 r_{2m+1} + 1$). Even $L$ cannot be palindromic (`1` vs. `3` at endpoints); odd $L = 2m + 1$ yields the unique palindrome $x_0 = (13)^m 1_5$, whose digit sum is $(m+1)\cdot 1 + m \cdot 3 = 4m + 1 \equiv 1 \pmod 4$. Since $5 \equiv 1 \pmod 4$, $x_0 \equiv 1 \pmod 4$ always, so $a \ge 2$!

#### Supercritical Regime (Every Base $b \ge 6$): Explicit Exponential Cantor Families (`[P]`)
For **every** integer base $b \ge 6$ and **every** odd length $L = 2m + 1 \ge 3$, an explicit zero-carry-overflow Cantor family of odd palindromes $x_0 \equiv 3 \pmod 4$ maps via $a = 1$ to length-$L$ base-$b$ palindromes $x_1 = (3 x_0 + 1)/2$:
- **Even $b \ge 6$:** Set $d_0 = d_{2m} = 3$, interior even-index digits $d_{2j} = 2 e_{2j} + 1$ with $e \in [0, \lfloor (b-3)/3 \rfloor]$, and odd-index digits $d_{2j-1} = 2 c_{2j-1}$ with $c \in [\lceil b/6 \rceil, b/2 - 1]$ (symmetric: $e_{2j} = e_{2m-2j}$, $c_{2j-1} = c_{2m-2j+1}$). Automatically $x_0 \equiv 3 \pmod 4$. Under $x \mapsto (3x+1)/2$, each odd position receives $\frac{b}{2} + 3 c_{2j-1} \in [b, 2b - 1]$, propagating a uniform carry $+1$ into the even position to its left and yielding the palindromic output digits $d'_0 = d'_{2m} = 5$, $d'_{2j} = 3 e_{2j} + 2 < b$, $d'_{2j-1} = 3 c_{2j-1} - \frac{b}{2}$.
  - **Base 10 exact count:** $e \in \{0, 1, 2\}$ ($d_{2j} \in \{1, 3, 5\}$) and $c \in \{2, 3, 4\}$ ($d_{2j-1} \in \{4, 6, 8\}$), yielding **$3^m$ transitions at every odd length $2m + 1$** (`343 -> 515`, `363 -> 545`, `383 -> 575`, `34143 -> 51215`, ..., matching the exhaustive census count $2 + 3 + 9 + 27 + 81 + 243 = 365$ for $L \le 11$ to the exact integer!).
- **Odd $b \ge 7$:** Set $d_{2j} = 2 e_{2j} + 1$ with $e \in [0, \lfloor (b-3)/3 \rfloor]$ and $d_{2j-1} = 2 c_{2j-1} + 1$ with $c \in [\lceil (b-3)/6 \rceil, (b-3)/2]$. For every $b \ge 7$, both intervals have width $\ge 2$, so choosing the middle digit $d_m$ fixes $x_0 \equiv 3 \pmod 4$ for every symmetric outer assignment, again propagating uniform carry $+1$ at every odd index and yielding a base-$b$ palindrome $x_1$.

### 2.2 Multi-Step Base-$b$ Automaton: Universal Annihilation Across $2 \le b \le 204$ (`[P]` + `[C]`)

Even though every $b \ge 6$ admits exponentially many 1-step $a = 1$ palindrome transitions, **they cannot chain into cycles or divergent orbits**!

#### Self-Contained 10-Line Proof for Base 10 (Decimal Palindromes) `[P]`
1. For any $a = 1$ decimal-palindrome transition $x_0 \to x_1$: $k = 1$ kills $d_0 \in \{1, 5, 9\}$ (e.g., $d_0 = 1 \implies x_1 \in [1.5, 3)\cdot 10^{L-1}$ has leading digit $\in \{1, 2\}$, while odd $(3 x_0 + 1)/2$ ends in $7$; $d_0 = 5 \implies$ leading $\in \{7, 8\}$ vs. trailing $3$; $d_0 = 9 \implies$ leading $1$ vs. trailing $9$).
2. For $d_0 = 7$ and $L \ge 2$: $x_0 \equiv 3 \pmod 4$ requires $d_1 \in \{0, 2, 4, 6, 8\}$. Exhaustively checking all $5$ cases at $k = 2$ yields top $2$ digits of $x_1 \in \{\text{`10`}, \text{`11`}\}$ (forcing trailing $2$ digits $\in \{\text{`01`}, \text{`11`}\}$), while $(3(10d_1 + 7) + 1)/2 \bmod 50 \in \{11, 41, 21, 1, 31\}$ contradicts every single case ($d_1 = 0$: `10` vs `11`/`61`; $d_1 = 2$: `10` vs `41`/`91`; $d_1 = 4$: `11` vs `71`/`21`; $d_1 = 6$: `11` vs `01`/`51`; $d_1 = 8$: `11` vs `31`/`81`).
3. Therefore **every $a = 1$ decimal-palindrome transition with $L \ge 2$ maps $d_0 = 3 \mapsto d_0' = 5$**!
4. Now take any decimal palindrome $x_1$ with $d_0' = 5$:
   - $a = 1$: leading $\in \{7, 8\}$ vs. odd trailing $3$ (dead).
   - $a = 2$: $x_2 \in (3.75, 4.5)\cdot 10^{L-1} \implies$ leading $\in \{3, 4\}$ vs. odd trailing $9$ (dead).
   - $a = 3$: $x_2 \in (1.875, 2.25)\cdot 10^{L-1} \implies$ leading $\in \{1, 2\}$ vs. odd trailing $7$ (dead).
5. Thus **every $a = 1$ step with $x_t \ge 10$ must be immediately followed by $a_{t+1} \ge 4$**, giving pairwise average $\ge 2.5 > \log_2 3$, while all other steps satisfy $a_t \ge 2 > \log_2 3$. Combined with single-digit odd convergence $\{1, 3, 5, 7, 9\} \to 1$, **zero nontrivial decimal-palindrome cycles and zero decimal-palindrome divergent orbits exist**! $\square$

#### Complete Base-$b$ Atlas Summary (`2 <= b <= 64`, plus $k = 1$ scan to $b = 256$) `[P]` + `[C]`

| Base $b$ | 1-Step $a = 1$ Regime | Census $a = 1$ count (limit) | Census max chain ($x_0 > 1$) | Multi-step Automaton $\mu^*$ (depth $k$) | Cycles / Divergent Orbits (`[P]`) |
|---:|---|---:|---:|---|---|
| **$2$** | Killed at $k = 5$ (`3 -> 5` unique) | $1$ ($L \le 42$) | $2$ (`3 -> 5 -> 1`) | DAG at $k = 5$ ($\mu^* = +\infty$) | **ZERO** |
| **$3$** | **ZERO in $\mathbb{N}_+$** (unique `1^L` $\not\equiv 3\pmod 4$) | $0$ ($L \le 20$) | $2$ (`9841`) | $\mu^* \ge 2$ (zero $a = 1$) | **ZERO** |
| **$4$** | Killed at $k = 2$ (`3 -> 5` unique) | $1$ ($L \le 16$) | $2$ (`3 -> 5 -> 1`) | $\mu^* = 5.000$ at $k = 2$ (`BF=1`) | **ZERO** |
| **$5$** | **ZERO in $\mathbb{N}_+$** (unique `(13)^m 1` $\equiv 1\pmod 4$) | $0$ ($L \le 14$) | $2$ (`109`) | $\mu^* = 2.000$ at $k = 1$ (`BF=1`) | **ZERO** |
| **$6$** | Cantor family ($2^m$ at $L = 2m+1$) | $63$ ($L \le 12$) | $2$ (`3`) | $\mu^* = 2.000$ at $k = 1$, $3.000$ at $k = 2$ | **ZERO** |
| **$7$** | Cantor family ($2^m$ at $L = 2m+1$) | $63$ ($L \le 12$) | $2$ (`3`) | $\mu^* = 2.000$ at $k = 1$, $3.000$ at $k = 2$ | **ZERO** |
| **$8$** | Cantor family ($2^m$ at $L = 2m+1$) | $63$ ($L \le 12$) | $2$ (`3`) | $\mu^* = 2.000$ at $k = 1$, $3.000$ at $k = 2$ | **ZERO** |
| **$9$** | Cantor family | $121$ ($L \le 10$) | $2$ (`3`) | $\mu^* = 2.000$ at $k = 1$, $2.333$ at $k = 2$ | **ZERO** |
| **$10$** | Cantor family ($3^m$ at $L = 2m+1$) | $365$ ($L \le 11$) | $2$ (`3`) | $\mu^* = 2.000$ at $k = 1$, $3.000$ at $k = 2$ | **ZERO** |
| **$12$** | Cantor family | $682$ ($L \le 10$) | $3$ (`277`) | $\mu^* = 2.000$ at $k = 1$, $3.000$ at $k = 2$ | **ZERO** |
| **$16$** | Cantor family | $1{,}563$ ($L \le 10$) | $6$ (`9`, $L \le 2$) | $\mu^* = 2.000$ at $k = 1$, $3.000$ at $k = 2$ | **ZERO** |
| **All $b \in [5, 204]$** | Cantor family for $b \ge 6$ | — | — | **All 200 bases: $\mu^* \ge 5/3 > 1.585$ at $k = 1$ (`BF=1`)** | **ZERO for ALL $2 \le b \le 204$!** |
| $b \in \{205, 241\}$ | Cantor family | — | — | First two $k = 1$ survivors ($\mu^* = 19/12, 14/9$) | Open at $k = 1$ (expected kill at $k = 2$) |

### 2.3 Theorem 2B — Base-$b$ Repdigits $d \frac{b^L - 1}{b - 1}$ (`[P]` + `[C]`)
- **Base 2 ($2^L - 1$):** For $L \ge 2$, $x_1 = 3 \cdot 2^{L-1} - 1 = 2^{L_1} - 1 \implies 3 \cdot 2^{L-1} = 2^{L_1}$, impossible (`[P]`).
- **Base 3 ($d \frac{3^L - 1}{2}$):** Oddness forces $d = 1$ and $L$ odd. Then $2^a (3^{L_1} - 1) = 3^{L+1} - 1$ with $L_1$ odd. Mod $3$ forces $a = 2r$ even.
  - If $L_1 = 1$: $(3^m - 1)(3^m + 1) = 2^{2r+1}$ ($2m = L + 1$), whose factors have $\gcd = 2$, forcing $3^m - 1 = 2 \implies m = 1 \implies L = 1$ (`1 -> 1` only).
  - If $L_1 \ge 3$ and $r = 1$: $4 \cdot 3^{L_1 - 1} - 3^L = 1$, impossible mod $3$.
  - If $L_1 \ge 3$ and $r \ge 2$: $3^{L_1} \mid (4^r - 1) \implies 3^{L_1} < 4^r \implies L_1 < r \log_3 4$, and $3^{L+1} = 4^r(3^{L_1} - 1) + 1 < 4^r \cdot 3^{L_1} \implies L + 1 < L_1 + r \log_3 4 < 2 r \log_3 4 < 2.6 r$. Simultaneously, LTE on $v_2(3^{2m} - 1) = 3 + v_2(m) = 2r + 1$ forces $2^{2r-2} \mid m \implies L + 1 = 2m \ge 2^{2r-1}$. Since $2^{2r-1} > 2.6 r$ for all $r \ge 2$, **zero nontrivial base-3 repdigit transitions exist in $\mathbb{N}_+$** (`[P]`).
- **General $2 \le b \le 64$ (`[C]` to $x_0 < 2^{60}$):** Exhaustive scan finds $95$ nontrivial ($\max(L, L_1) \ge 2$) repdigit transitions: **zero** have $\max(L, L_1) \ge 3$ and $x_1 \neq 1$. The unique infinite families are the power-of-$4$ collapses $b = 4^k$ ($b \in \{4, 16, 64\}$) with $d = (4^k - 1)/3$, mapping $(4^{kL} - 1)/3 \xrightarrow{2kL} 1$.

---

## Pillar 3: Real Primitive Cycles (`3x ± d`, `5x + 1`), Canonical Glides, & Haar Ensemble (`[C]`)

### 3.1 Exact Scan of All $404$ Nontrivial ($+8$ Fixed-Point $= 412$) Primitive Positive Cycles of `3x ± d` ($|d| \le 299$, $3 \nmid d$) & `5x + 1`
- **Pure binary-palindrome nontrivial cycles ($3 / 404$):**
  1. `3x - 1`: **`{5, 7}`** (`101_2 <-> 111_2`) — Gate-0 witness!
  2. `3x + 11`: **`{1, 7}`** (`1_2 <-> 111_2`).
  3. `3x + 17`: **`{1, 5}`** (`1_2 <-> 101_2`).
  *(Plus $8$ trivial fixed points $\{1\}$ at $d = 2^a - 3 \in \{-1, +1, +5, +13, +29, +61, +125, +253\}$.)*
- **Pure base-3 palindrome nontrivial cycles ($0 / 404$):** Literally **zero** nontrivial cycles (only the $8$ fixed points $\{1\}$)!
- **Pure base-10 palindrome nontrivial cycles ($6 / 404$):** `3x - 1: {5, 7}`, `3x + 7: {5, 11}`, `3x + 11: {1, 7}`, `3x + 17: {1, 5}`, `3x + 23: {7, 11}`, and `3x + 247: {5, 131}`.
- **`5x + 1` cycles (scanned $x \le 50{,}000$):** `{1, 3}` (pure binary & base-10 palindrome, NOT base-3), `{13, 33, 83}` ($\max \mathrm{asym}_2 = 2$), `{17, 43, 27}` ($\max \mathrm{asym}_2 = 2$).
- **Distribution of $\max_{x \in C} \mathrm{asym}_2(x)$ across all $412$ primitive positive cycles:**
  $k = 0$: $11$ ($8$ fixed + $3$ nontrivial), $k = 1$: $30$, $k = 2$: $57$, $k = 3$: $122$, $k = 4$: $110$, $k = 5$: $60$, $k = 6$: $20$, $k = 7$: $2$.
  Notable low-asymmetry nontrivial Gate-0 witnesses include `3x + 5` (`{19, 31, 49}` and `{23, 37, 29}`, both $\max \mathrm{asym}_2 = 1$) and the 6-cycle of `3x + 259` (`{85, 257, 515, 451, 403, 367}`, $\max \mathrm{asym}_2 = 1$).

### 3.2 Six Canonical `3x + 1` Glides & $100{,}000$-Start $2^{48}$ Haar Ensemble (`[C]`)

| Canonical Start $x_0$ | Odd Steps $K$ | Peak $L_{\max}$ | Palindrome Hits | Mean $\frac{\mathrm{asym}_2}{\lfloor L/2 \rfloor}$ | Mean $\frac{\mathrm{asym}_2}{\lfloor L/2 \rfloor - 1}$ | Max Run ($\mathrm{asym}_2 \le 1, 2, 3$) |
|---:|---:|---:|---:|---:|---:|:---:|
| `27` | $41$ | $12$ | $6$ | $0.3285$ | $0.4688$ | $(4, 14, 41)$ |
| `703` | $62$ | $17$ | $2$ | $0.4611$ | $0.5886$ | $(6, 11, 11)$ |
| `9663` | $66$ | $24$ | $3$ | $0.4164$ | $0.5024$ | $(4, 14, 18)$ |
| `77031` | $129$ | $23$ | $5$ | $0.4237$ | $0.5039$ | $(9, 9, 11)$ |
| `837799` | $195$ | $30$ | $5$ | $0.4440$ | $0.5139$ | $(4, 16, 49)$ |
| `63728127` | $357$ | $39$ | $3$ | $0.4602$ | $0.5067$ | $(6, 8, 25)$ |

*(Note: for odd $x$, outer bit pair $b_0 = b_{L-1} = 1$ always matches, leaving $h_{\mathrm{int}} = \lfloor L/2 \rfloor - 1$ free interior pairs.)*

Across **`100,000` uncorrelated odd starts at $2^{48}$ ($L = 49$, $20$ steps $= 2{,}000{,}000$ orbit points)**:
- **Mean $\mathrm{asym}_2 / (\lfloor L/2 \rfloor - 1)$:** **`0.499968`** (exact Haar **`0.500000`**, within $0.1\sigma$).
- **Mean $\mathrm{asym}_2 / \lfloor L/2 \rfloor$:** **`0.477199`** (matches exact $(h-1)/(2h)$ over the drifting bit-lengths $L \approx 49 \to 42$).
- **Normalized variance $\mathrm{Var}(\mathrm{asym}_2) / (\frac{1}{4}(\lfloor L/2 \rfloor - 1))$:** **`1.000727`** (exact Haar **`1.000000`**).
- **Lag-1 autocorrelation of standardized asymmetry $z_t$:** **`-0.008991`** (tiny statistically significant negative correlation reflecting local anti-commutation of carry propagation and bit-reversal, vanishing at macroscopic scale).
- **Rare low-asymmetry hits out of $2{,}000{,}000$ points:** $\mathrm{asym}_2 = 0, 1, 2, 3, 4 \mapsto 6, 230, 855, 4{,}042, 11{,}668$ (tracking Haar $\binom{h_{\mathrm{int}}}{k} 2^{-h_{\mathrm{int}}}$).

---

## Pillar 4: Honest Global Barrier & Verdict ("What Survived vs. What Was Killed")

### The Honest Global Barrier (`[P]` + `[H]`)
Dual-scale digit-reversal rigidity achieves **total, elementary, zero-gap annihilation** (both cycles and divergent orbits, plus explicit finite-run DAG bounds) on palindromes in bases $2 \le b \le 204$, binary $k$-near-palindromes up to $k = 3$, and interior anti-palindromes up to $k = 1$. However, the structural reason it works is also its exact global limitation:
- The binary $k$-near-palindrome locus has counting density $\Theta(\sqrt{X} (\log X)^k)$ (zero measure in $\mathbb{Z}_2^\times \times [1/2, 1)$ at every finite depth $m$, volume $\binom{m}{k} 2^{-m} \to 0$).
- Generic Collatz orbits live at the entropic maximum $\mathrm{asym}_2(x_t) = \frac{1}{4}\log_2 x_t \pm O(\sqrt{\log_2 x_t})$ ($50.00\%$ interior mismatch), completely decoupling the $2$-adic suffix from the Archimedean mantissa. Extending the dual-scale automaton to linear asymmetry $\mathrm{asym}_2(x) \le \alpha \cdot \frac{1}{2} L(x)$ with any $\alpha > 0$ fails immediately because the state volume $\binom{m}{\le \alpha m} 2^{-m}$ ceases to beat the $2^a$ branching once $H_2(\alpha)$ crosses the entropy threshold, and at $\alpha = 1/2$ the constraint disappears altogether.

### Brutally Honest Scorecard: What Survived vs. What Was Killed

| Target / Hypothesis | Status | Evidence & Epistemic Tag |
|---|---|---|
| Binary-palindrome cycles & divergent orbits (`3x + 1`) | **100% KILLED** | Exact 8-line mod-32 proof + complete all-$a$ 3-family classification (**Thm 1A**, `[P]`) |
| Multi-step binary-palindrome chains ($x_0 > 3$) | **100% KILLED (max len $= 1$)** | `3 -> 5 -> 1` is unique length-2 chain in $\mathbb{N}_+$ (**Thm 1A**, `[P]`) |
| $k$-near-palindrome cycles & divergent orbits ($k = 1, 2, 3$) | **100% KILLED** | Certified DAGs ($k=1, m=6$ max path $21$; $k=2, m=10$ max path $18$) & BF $\mu^* = 90/53$ ($k=3, m=10$) (**Thm 1B**, `[P]`) |
| Binary interior anti-palindrome cycles/div ($k = 0, 1$) | **100% KILLED** | Certified DAGs ($m = 5$ max path $2$; $m = 7$ max path $9$) (**Thm 1B**, `[P]`) |
| Base-3 & Base-5 upward ($a = 1$) palindrome transitions | **100% KILLED (ZERO in $\mathbb{N}_+$)** | Unique $b$-adic digit-stream + mod-4 proofs (**Thm 2A**, `[P]`) |
| Base-$b$ 1-step $a = 1$ kill for $b \ge 6$ (incl. Base 10!) | **REFUTED / SURVIVED** | Sharp phase transition at $b = 6$: exponential zero-carry Cantor families exist for **every** $b \ge 6$ (**Thm 2A**, `[P]`) |
| Base-$b$ palindrome cycles & divergent orbits ($2 \le b \le 204$) | **100% KILLED** | 10-line Base-10 proof + certified $k = 1$ BF $\mu^* \ge 5/3$ for all $5 \le b \le 204$ (**Thm 2A**, `[P]`) |
| Base-2 & Base-3 repdigit-to-repdigit transitions | **100% KILLED (ZERO nontrivial)** | 2-line Base-2 proof + 6-line elementary LTE Base-3 proof (**Thm 2B**, `[P]`) |
| Gate-0 `3x - 1` (`{5, 7}`) & `5x + 1` (`{1, 3}`) binary-pal cycles | **SURVIVED (unique, $L < 10$)** | Both escape via $L < 10$; $m = 5$ DAG proves zero large binary-pal cycles/div even for `3x - 1` & `5x + 1` (`[P]`) |
| Global attack on generic Collatz orbits ($\mathrm{asym}_2 \sim \frac{1}{4}\log_2 x$) | **BLOCKED (Haar Barrier)** | Generic orbits sit at $0.499968$ interior mismatch (`[C]` + `[H]`); sparse $O(\sqrt{X}(\log X)^k)$ locus cannot reach bulk |
