# Wave 147B — Continent 255 (Imaginary & Real Quadratic Number Fields, Class Numbers, Heegner Rigidity & Jacobsthal $L(1,\chi)$ Law, Test 282) & Continent 256 (Integer Partition Congruences, Touchard Bell-Number Automata & Kummer–Lucas Combinatorial Rigidity, Test 283)

> **Wave:** 147B (Continents `255–256`, Elimination Filter Tests `282–283`, **Candidate Dossier `#94`**)  
> **Methodology:** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) (Stage-1 exact-arithmetic C11 & Python fast-kill + proof construction, `0` LOC Lean)  
> **Status:** Both sub-tracks independently replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero warnings, zero errors) and hygiene-clean.

---

## Part I — Continent 255 (Test 282): Imaginary & Real Quadratic Number Fields Along Collatz Orbits — Class Numbers $h_\pm(x_t)$, $h_-$-Odd Square-Bottleneck Kill, Heegner $L_{\max} = 3$, Regulators & Jacobsthal $p \ge 5$ Law

# Wave 147B-A — Continent 255 (`Test 282`): Varying-Discriminant Quadratic Number Fields Along Collatz Orbits

**Status:** Stage-1 Fast-Kill & Exact Proof/Computation Complete (`0` LOC Lean; `5/5` replay modules verified under `ulimit -v 240000` & `timeout 12s`, exit `0`).
**Epistemic Tags:** `[P]` Proved mathematically, `[C]` Certified exact computation, `[R]` Refuted / Barrier established, `[H]` Heuristic / Open.

---

## Executive Summary & Theorem Ledger

For every odd positive integer $x$, let $x = s(x)\, m^2$ be its unique factorization into an odd squarefree core $s(x) \ge 1$ and an odd integer $m \ge 1$. We attach to each odd Syracuse iterate $x_t$ along $2^{a_t} x_{t+1} = 3x_t + 1$ (and controls $q x_t + d$) the **varying-discriminant imaginary and real quadratic number fields**
$$K_-(x_t) = \mathbb{Q}\!\left(\sqrt{-s(x_t)}\right), \qquad K_+(x_t) = \mathbb{Q}\!\left(\sqrt{+s(x_t)}\right),$$
with fundamental discriminants
$$D_-(x) = \begin{cases} -s(x) & x \equiv 3 \pmod 4, \\ -4s(x) & x \equiv 1 \pmod 4, \end{cases} \qquad D_+(x) = \begin{cases} s(x) & x \equiv 1 \pmod 4, \\ 4s(x) & x \equiv 3 \pmod 4, \end{cases}$$
maximal-order class numbers $h_-(x) := h(K_-(x))$ and $h_+(x) := h(K_+(x))$, fundamental unit regulator $R_+(x) := \log \varepsilon_{K_+(x)}$, and simple continued-fraction period $\ell(\sqrt{s(x)})$.

| ID | Result | Status | Gate-0 Sharpness Witness |
|---|---|---|---|
| **Theorem 255.1** | **`h_-`-Odd Square-Bottleneck & Mod-3 One-Way Valve:** On $3x+1$, every pure $h_-$-odd orbit ($x_0 > 1$) locks into $a_t \in \{1, 2\}$, forbids $x_t \equiv 5 \pmod 8$, forbids ALL $1 \to 2$ transitions via $2x_{t+1} \equiv 1 \pmod 3 \implies x_{t+1} \equiv 2 \pmod 3 \neq \square$, kills $222$ via $(4m_2 - 3m_0)(4m_2 + 3m_0) = 7$, and forces the valuation word $2^r 1^s$ with $r \le 2$ and $s \le v_2(x_r + 1) - 1$. | **`[P][C]`** | $3x+5$: $\{19, 31, 49\}$ ($h_-=(1,3,1)$); $5x+1$: $\{1, 3\}$; `9/404` $3x\pm d$ cycles (`0/404` with $d \equiv 1 \pmod{12}$) |
| **Corollary 255.2** | **Unconditional Global Kill of Pure $h_-$-Odd Cycles & Divergent Orbits:** NO nontrivial cycle and NO divergent orbit of $3x+1$ can have $h_-(x_t)$ odd for all $t \ge 0$ (likewise for $3x+d$ with $d \equiv 1 \pmod{24}$). | **`[P][C]`** | All `9/404` pure $h_-$-odd cycles lie in $d \equiv 5, 7, 11 \pmod{12}$; `0` in $d \equiv 1 \pmod{12}$ |
| **Theorem 255.3** | **Complete $8 \times 8$ Heegner Transition Digraph & Sharp $L_{\max} = 3$ Rigidity:** Out of $64$ directed pairs in $\mathcal{H}^2$ ($\mathcal{H}=\{1,3,7,11,19,43,67,163\}$), $57$ are locally obstructed ($43$ mod $8$, $14$ mod $3$) and all $7$ survivors ($1 \to \{1,7,19,43,67,163\}$, $7 \to 11$) are globally soluble (smallest $1 \to 163$ witness: $35573^2 \to 163 \cdot 2413^2$). The Pell odd-power orbit kills $1 \to 1 \to \{7, 19, 43\}$ unconditionally (periods $4, 5, 11$), yielding the **sharp unconditional bound $L_{\max}(\text{pure Heegner}, x_0 > 1) = 3$**, attained by $9 \to 7 \to 11$. | **`[P][C]`** | $5x+1$: $\{1, 3\}$ pure Heegner; `5/404` $3x\pm d$ cycles (all $d \equiv 3 \pmod 4$) |
| **Theorem 255.4** | **Unconditional Kill of Pure Negative-Pell Cycles & Divergent Orbits:** $N(\varepsilon_{K_+(x)}) = -1 \implies x \equiv 1 \pmod 4 \implies a_t \ge 2 \implies T(x) \le (3x+1)/4 < x$ for all $x > 1$; hence zero nontrivial pure negative-Pell cycles or divergent orbits of $3x+1$. | **`[P][C]`** | `4/404` strict pure negative-Pell cycles (`8/404` allowing squares), ALL with $d \equiv 1 \pmod 4$ and $\max x_t < d$ |
| **Theorem 255.5** | **Exact $(2, q)$ Euler-Factor Markov Chain & Sign-Conjugacy Duality:** The leading lag-1/lag-2 autocorrelation of $L(1, \chi_{D_\pm(x_t)})$ is governed by the exact Haar Markov chain on $(\mathbb{Z}/8q\mathbb{Z})^\times$. Negation $x \mapsto -x$ conjugates $3x+1 \leftrightarrow 3x-1$ and swaps $D_- \leftrightarrow D_+$, explaining why $r_2(E_{2,3}) = 0$ identically on $(3x-1, D_-)$ and $(3x+1, D_+)$, and why $5x+1$'s $(2 \to 5)$ cross-coupling ($r(E_{2,3}(x_1), L_{\ge 5}(x_2)) = +0.392$) flips $r_1(L)$ from $+0.210$ ($D_-$) to $-0.187$ ($D_+$). | **`[P][C]`** | Matches exact C11 zero-truncation data across $3x+1$, $3x-1$, and $5x+1$ |
| **Theorem 255.6** | **Exact $p \ge 5$ Jacobsthal + Coprimality-Pole Residual Law:** Contrary to a naive mod-24-only null, a genuine $p \ge 5$ quadratic-reciprocity lag-1 correlation $r_1(L_{\ge 5}) = +0.0396$ ($n=59{,}990$) survives mod-24 stratification on $3x+1$, governed to 4 decimals by the exact closed-form prime-by-prime covariance combining the Jacobsthal sum $-\frac{1}{p}(\frac{3}{p})\mathbb{E}[(\frac{2^a}{p})]$ with the two coprimality-forced poles at $p \mid x_0$ and $p \mid x_1$. At $p = 7$, all three terms align positively ($r(f_7) = +0.20329$ vs theory $+0.20320$), driving $84\%$ of the $p \ge 5$ residual; peeling $p = 5$ jumps $r_1$ from $+0.0396$ to $+0.0883$, and peeling $p = 7$ collapses it to $+0.0136$ (theory $+0.0139$). | **`[P][C]`** | Exact 4-decimal agreement across $p \in \{5, 7, 11, 13, 17, 19\}$ |
| **Barrier 255.7** | **Haar / Cohen–Lenstra Mixing Wall:** Beyond the explicit local Euler factors ($p = 2, 3$ and the $O(p^{-3})$ Jacobsthal tail), class-group statistics mix completely: $P(3 \mid h_-) = 36.87\%$ ($r_1 = +0.007$), $P(5 \mid h_-) = 21.56\%$ ($r_1 = +0.006$), and relaxing $h_-$-odd to $h_- \le 2$ or $h_+ = 1$ immediately admits `13/404` (incl. $3x-1$ $\{5,7\}$) and `49/404` (incl. all `3/3` $5x+1$) cycles. | **`[R][C]`** | $3x-1$ $\{5,7\}$ is pure $h_- \le 2$ and pure $h_+ = 1$; all `3/3` $5x+1$ cycles are pure $h_+ = 1$ |

---

## Pillar 1 — Genus-Theory Valuation Parity, `h_-`-Odd Square-Bottleneck Rigidity & Pure Heegner Classification

### 1.1 Exact Genus-Theory Characterization & Square-Bottleneck Theorem (`[P]`)

**Theorem 255.1 (`[P]`).** *For odd $x = s(x) m^2$, let $D_-(x) = \operatorname{disc}(K_-(x))$. By Gauss genus theory, $\operatorname{Cl}(D_-(x))[2] \cong (\mathbb{Z}/2\mathbb{Z})^{\omega(D_-(x)) - 1}$, so*
$$v_2(h_-(x)) \ge \begin{cases} \omega(s(x)) & \text{if } x \equiv 1 \pmod 4, \\ \omega(s(x)) - 1 & \text{if } x \equiv 3 \pmod 4, \end{cases}$$
*and $h_-(x)$ is odd if and only if $\omega(D_-(x)) = 1$, i.e., either:*
1. *$x = m^2$ ($m$ odd, $D_-(x) = -4$, $h_-(x) = 1$), or*
2. *$x = p m^2$ ($p \equiv 3 \pmod 4$ prime, $m$ odd, $D_-(x) = -p$).*

*Along any $3x+1$ orbit segment remaining inside the $h_-$-odd set ($x_t > 1$):*
1. *(Valuation lock)* $x_t \equiv 5 \pmod 8$ is forbidden ($m^2 \equiv 1 \pmod 8$). Every square $x_t = m^2$ satisfies $3m^2 + 1 \equiv 4 \pmod 8$, hence **$a_t = 2$ identically** (no $a_t \ge 3$ ever occurs). Every $x_t = p m^2$ satisfies $3x_t + 1 \equiv 2 \pmod 4$, hence **$a_t = 1$ identically**.
2. *(Mod-3 one-way valve)* Whenever $a_t = 1$, $2x_{t+1} = 3x_t + 1 \equiv 1 \pmod 3 \implies x_{t+1} \equiv 2 \pmod 3$. Because $2$ is a quadratic non-residue mod $3$, $x_{t+1}$ **cannot be a square $n^2$**. Thus **the transition $1 \to 2$ is 100% forbidden** inside the $h_-$-odd set, and **every $x_t \equiv 3 \pmod 8$** (both $3 \bmod 16$ and $11 \bmod 16$, since $(3x_t+1)/2 \equiv 1 \pmod 4$ would force a square) exits the $h_-$-odd set in $1$ step. Any surviving $1 \to 1$ step requires $x_t \equiv 7 \pmod 8$ and lands on $x_{t+1} = p m^2$ with $p \equiv 11 \pmod{12}$.
3. *(Exact `222` rigidity)* Three consecutive $a = 2$ steps $x_0 = m_0^2 \to x_1 = m_1^2 \to x_2 = m_2^2$ satisfy $4m_1^2 = 3m_0^2 + 1$ and $4m_2^2 = 3m_1^2 + 1$. Eliminating $m_1^2$ gives
$$16 m_2^2 - 9 m_0^2 = 7 \iff (4m_2 - 3m_0)(4m_2 + 3m_0) = 7.$$
Since $7$ is prime and $4m_2 + 3m_0 \ge 7 > 1$, the unique positive integer solution is $4m_2 - 3m_0 = 1$, $4m_2 + 3m_0 = 7$, i.e., **$m_0 = m_1 = m_2 = 1$** ($x_0 = 1$). By contrast, two consecutive squares (`22`) occur infinitely often along the odd-power Pell sequence $(2m_1)^2 - 3m_0^2 = 1$: $(m_0, m_1) = (1, 1), (15, 13), (209, 181), (2911, 2521), \dots$.

**Corollary 255.2 (`[P]`).** *Every pure $h_-$-odd $3x+1$ orbit starting at $x_0 > 1$ has valuation word $2^r 1^s$ with $r \in \{0, 1, 2\}$ and $s \le v_2(x_r + 1) - 1 < \infty$ (since $x_{r+j} + 1 = (3/2)^j(x_r + 1)$ reaches $x_{r+k-1} \equiv 1 \pmod 4$ at $k = v_2(x_r + 1)$, which is $\equiv 2 \pmod 3$ and non-square). Consequently, **no nontrivial cycle and no divergent orbit of $3x+1$ can remain $h_-$-odd**.*

*Generalization to $3x + d$ (`[P]`):* The same mod-3 valve ($2x_{t+1} = 3x_t + d \equiv 1 \pmod 3 \implies x_{t+1} \equiv 2 \pmod 3 \neq \square$) and parity lock ($x = m^2 \implies a_t \ge 2$, $x = p m^2 \implies a_t = 1$) hold for all positive $d \equiv 1 \pmod{12}$. When $d \equiv 1 \pmod{24}$, $a_t = 2$ on every square, so $x_{t+1} = (3x_t + d)/4$ is strictly monotone toward $d$, unconditionally excluding all nontrivial ($K \ge 2$) cycles and divergent orbits for every $d \equiv 1 \pmod{24}$.

### 1.2 Exact C11 Sieve Census Through $x < 2 \times 10^7$ (`[C]`, `p1_genus_heegner.c`)

Scanning all $10^7$ odd integers $x < 2 \times 10^7$ identifies **$838{,}275$** $h_-$-odd integers (`8.382750%`: $2{,}236$ odd squares and $836{,}039$ values $p m^2$ with $p \equiv 3 \pmod 4$ prime):
- **Theorem 255.1 invariant audit (`0` violations across all $838{,}274$ starts $x_0 > 1$):** $x \equiv 5 \pmod 8$: **`0`**, $a_t \ge 3$: **`0`**, $1 \to 2$: **`0`**, $3 \pmod 8$ surviving 1 step: **`0`**, `222`: **`0`**.
- **Valid 1-step $h_-$-odd transitions:** `2 -> 2`: $3$; `2 -> 1`: $289$; `1 -> 1`: $81{,}924$.
- **All three `2 -> 2` Pell starts in $(1, 2 \times 10^7)$:**
  - $225 = 15^2 \to 169 = 13^2 \to 127 \to 191 \to [\text{exit } 287 = 7 \cdot 41]$ ($L = 4$)
  - $43{,}681 = 209^2 \to 32{,}761 = 181^2 \to 24{,}571 \to [\text{exit } 36{,}857]$ ($L = 3$)
  - $8{,}473{,}921 = 2911^2 \to 6{,}355{,}441 = 2521^2 \to [\text{exit } 4{,}766{,}581 \equiv 1 \pmod 4]$ ($L = 2$)
- **Pure $h_-$-odd chain length histogram ($x_0 \in (1, 2 \times 10^7)$):** $L=1$: $756{,}058$; $L=2$: $73{,}633$; $L=3$: $7{,}716$; $L=4$: $761$; $L=5$: $92$; $L=6$: $12$; **$L=7$: $2$**.
- **Exact longest pure $h_-$-odd chains ($L = 7$, both pure $a_t = 1$ Cunningham-type runs):**
  1. $x_0 = 89{,}599$ ($v_2(x_0+1) = 9$): $89599 \to 134399 \to 201599 \to 302399 \to 453599 \to 680399 \to 1020599$ (all 7 primes $\equiv 7 \pmod 8$; exit $1530899$).
  2. $x_0 = 5{,}445{,}631$ ($v_2(x_0+1) = 11$): $5445631 \to 8168447 (= 7^2 \cdot 166703) \to 12252671 \to 18379007 \to 27568511 \to 41352767 \to 62029151$ (exit $93043727$).

### 1.3 Pure Heegner ($h_- = 1$) Complete $8 \times 8$ Classification & Sharp $L_{\max} = 3$ Theorem (`[P][C]`)

By Baker–Heegner–Stark, the odd squarefree cores with $h_-(s) = 1$ are precisely the **8-element set** $\mathcal{H} = \{1, 3, 7, 11, 19, 43, 67, 163\}$ ($D = -8$ is excluded for odd $x$).

**Theorem 255.3 (`[P][C]`).** *Consider all $8 \times 8 = 64$ directed core transitions $3 s_1 m_1^2 + 1 = 2^a s_2 m_2^2$ ($a = 2$ for $s_1 = 1$, $a = 1$ for $s_1 \neq 1$) with odd $m_1, m_2 \ge 1$:*
1. *($57/64$ locally obstructed)* For $s_1 \in \{3, 11, 19, 43, 67, 163\}$ ($s_1 \equiv 3 \pmod 8$), $3 s_1 + 1 \equiv 2 \pmod 8$ forces $s_2 \equiv 1 \pmod 4$, hence $s_2 = 1$, which violates $2 s_2 m_2^2 \equiv 1 \pmod 3$. For $s_1 = 7$ ($7 \equiv 7 \pmod 8$), mod $8$ forces $s_2 \equiv 3 \pmod 4$ and mod $3$ forces $s_2 \equiv 2 \pmod 3$, leaving **only $7 \to 11$**. For $s_1 = 1$, mod $3$ forces $s_2 \equiv 1 \pmod 3$, killing $1 \to 3$ and $1 \to 11$. Total: **$43$ mod-8 obstructed + $14$ mod-3 obstructed = $57$ locally obstructed**.
2. *($7/64$ globally soluble)* Every one of the $7$ locally surviving pairs has infinitely many solutions via the generalized Pell equation $4 s_2 m_2^2 - 3 m_1^2 = 1$ (solved exhaustively over the CF period of $\sqrt{3s_2}$ in `p5_analytic_check.py`) or $22 m_2^2 - 21 m_1^2 = 1$:

| Edge $s_1 \to s_2$ | $a$ | CF period of $\sqrt{3s_2}$ | Smallest $(m_1, m_2)$ | Smallest $3x+1$ Witness $x_0 \to x_1$ | Hits in $(1, 2 \times 10^7)$ |
|---|---:|---:|---|---|---:|
| $1 \to 1$ | $2$ | $2$ | $(1, 1)$ (nontriv. $(15, 13)$) | $225 \to 169$ | $3$ |
| $1 \to 7$ | $2$ | $6$ | $(3, 1)$ | $9 \to 7$ | $2$ |
| $1 \to 19$ | $2$ | $6$ | $(5, 1)$ | $25 \to 19$ | $2$ |
| $1 \to 43$ | $2$ | $10$ | $(53, 7)$ | $2{,}809 \to 2{,}107$ | $1$ |
| $1 \to 67$ | $2$ | $14$ | $(293, 31)$ | $85{,}849 \to 64{,}387$ | $1$ |
| $1 \to 163$ | $2$ | $22$ | $(35{,}573,\; 2{,}413)$ | $1{,}265{,}438{,}329 \to 949{,}078{,}747$ | $0$ |
| $7 \to 11$ | $1$ | — | $(1, 1)$ | $7 \to 11$ | $2$ |

3. *(Sharp $L_{\max} = 3$ rigidity)* In the $7$-edge transition digraph with `1 -> 1 -> 1` forbidden for $x_0 > 1$, the **only** candidate walk of length $4$ is $1 \to 1 \to 7 \to 11$, which requires $1 \to 1 \to 7$: $4m_1^2 - 3m_0^2 = 1$ and $28m_2^2 = 3m_1^2 + 1 \implies 7 \mid (3m_1^2 + 1) \implies 7 \mid m_0$. Along the odd-power Pell recurrence $(m_1', m_0') = (7m_1 + 6m_0,\, 8m_1 + 7m_0)$ starting from $(1, 1)$, reducing modulo $7$ gives $(m_1', m_0') \equiv (-m_0, m_1) \pmod 7$, which cycles through the 4 states $\{(1,1),(6,1),(6,6),(1,6)\} \pmod 7$ — **never hitting $m_0 \equiv 0 \pmod 7$**! Thus $1 \to 1 \to 7$ is unconditionally impossible. Consequently, **every nontrivial pure-Heegner $3x+1$ chain has length at most $3$**, and $L_{\max} = 3$ is sharp, uniquely attained in $(1, 2 \times 10^7)$ by **`9 -> 7 -> 11`** (out of $6{,}347$ Heegner starts in $(1, 2 \times 10^7)$: $6{,}336$ of $L=1$, $10$ of $L=2$, $1$ of $L=3$, $0$ of $L \ge 4$).
4. *(Additional Pell-orbit kills on $1 \to 1 \to q$)* The same exact modular Pell-orbit check also unconditionally kills $1 \to 1 \to 19$ ($\left(\frac{-7}{19}\right) = -1$, period $5$, `0` hits) and **$1 \to 1 \to 43$** (even though $\left(\frac{-7}{43}\right) = +1$, the period-$11$ odd-power Pell orbit mod $43$ never hits $3m_1^2 + 1 \equiv 0 \pmod{43}$!). Only $1 \to 1 \to 67$ (hits at $k \equiv 3, 13 \pmod{17}$) and $1 \to 1 \to 163$ (hits at $k \equiv 13, 27 \pmod{41}$), together with $1 \to 7 \to 11$, remain as genus-1 curves (each with finitely many integral points by Siegel's theorem).

---

## Pillar 2 — Real Quadratic Fields $\mathbb{Q}(\sqrt{+x_t})$: Negative-Pell Kill, Regulators $R_+$, Periods $\ell(\sqrt{s})$, & Class Numbers $h_+$

### 2.1 Unconditional 2-Line Kill of Pure Negative-Pell Cycles & Divergent Orbits (`[P]`)

**Theorem 255.4 (`[P]`).** *If $K_+(x) = \mathbb{Q}(\sqrt{s(x)})$ ($s(x) > 1$ odd squarefree) has fundamental unit norm $N(\varepsilon_{K_+(x)}) = -1$ (equivalently, $\ell(\sqrt{s(x)})$ is odd, since $\varepsilon_{\mathbb{Z}[\sqrt{s}]} = \varepsilon_{K_+}^e$ with $e \in \{1, 3\}$ odd), then $-1$ is a quadratic residue modulo every prime $p \mid s(x)$, so every $p \mid s(x)$ satisfies $p \equiv 1 \pmod 4$, hence $x = s(x) m^2 \equiv 1 \pmod 4$. Therefore $3x + 1 \equiv 0 \pmod 4$, so $a_t = v_2(3x+1) \ge 2$ and*
$$T(x) = \frac{3x + 1}{2^{a_t}} \le \frac{3x + 1}{4} < x \qquad (\forall x > 1).$$
*The same inequality holds for squares $s(x) = 1$ ($x = m^2 > 1$). Hence every pure negative-Pell (or negative-Pell-or-square) $3x+1$ orbit is strictly decreasing at every step $x_t > 1$, unconditionally eliminating **all nontrivial pure negative-Pell cycles and all pure negative-Pell divergent orbits of $3x+1$**.*

*Sharpness on $3x + d$ (`[P][C]`):* For $3x + d$ with $d \equiv 1 \pmod 4$, $(3x+d)/4 < x$ holds iff $x > d$. Accordingly, all $8/404$ pure negative-Pell (or square) cycles in the $3x \pm d$ catalog satisfy $d \equiv 1 \pmod 4$ AND $\max x_t < d$ (Section 4.2).

### 2.2 Exact Real Quadratic Computation Across All Odd Squarefree $s < 100{,}000$ (`[C]`, `p2_real_quad.c`)

Computing exact $\ell(\sqrt{s})$, maximal-order regulator $R_+(s) = \sum_{k=0}^{L-1} \log((P_k + \sqrt{D_+})/Q_k)$, norm sign $N(\varepsilon_s)$, and exact wide real class number $h_+(s)$ (via complete reduced-form $(P, Q)$ cycle enumeration) for all $40{,}526$ odd squarefree $1 < s < 100{,}000$:
- **Validation:** `0` mismatches between $\ell(\sqrt{s}) \bmod 2$ and $N(\varepsilon_{K_+(s)})$; exact spot-checks $h_+(3)=1, h_+(5)=1, h_+(13)=1, h_+(15)=2, h_+(79)=3, h_+(145)=4, h_+(229)=3, h_+(257)=3, h_+(401)=5, h_+(1009)=7$; `0` Theorem 255.4 violations across $x < 100{,}000$.
- **Negative-Pell count:** $7{,}631 / 40{,}526$ odd squarefree $s < 100{,}000$ (`18.8299%`).
- **Longest pure negative-Pell $3x+1$ chain ($x_0 < 100{,}000$):** **$L = 8$**, strictly decreasing from $x_0 = 38{,}965$:
$$38965 \to 3653 \to 685 \to 257 \to 193 \to 145 \to 109 \to 41 \quad (\text{exits to } 31 \equiv 3 \pmod 4).$$

Zero-truncation stationary orbit statistics ($x_1 = T(x_0) \to x_2 = T(x_1)$ with $x_0 < 40{,}000$ for $3x \pm 1$ and $x_0 < 15{,}000$ for $5x+1$, guaranteeing $x_1, x_2 < 100{,}000$ with `0` overflow drops):

| Map | $n$ | $\mathbb{E}[R_+/\sqrt{D_+}]$ | $r_1(R_+/\sqrt{D_+})$ | $\mathbb{E}[\ell/\sqrt{s}]$ | $r_1(\ell/\sqrt{s})$ | $P(h_+=1)$ | $r_1(h_+)$ | $\mathbb{E}[L(1, \chi_{D_+})]$ | $r_1(L_+)$ | $r_1(\text{Neg-Pell})$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`3x+1`** | `19,730` | `0.38119` | **`+0.13424`** | `0.52327` | `+0.03982` | `42.18%` | `+0.02590` | `1.21723` | **`+0.27842`** | `+0.01159` |
| **`3x-1`** | `19,618` | `0.46322` | **`+0.16203`** | `0.64247` | `+0.05043` | `41.64%` | `-0.01311` | `1.51339` | **`+0.20991`** | `-0.04074` |
| **`5x+1`** | `7,386` | `0.41256` | **`-0.18460`** | `0.56702` | `-0.07877` | `47.27%` | `+0.03973` | `1.24647` | **`-0.18710`** | `-0.03761` |

Notice two sharp structural phenomena explained completely in Pillar 3:
1. Because $R_+/\sqrt{D_+} = L(1, \chi_{D_+}) / (2 h_+)$ and $h_+$ is weakly autocorrelated ($|r_1(h_+)| \le 0.04$), the normalized regulator $R_+/\sqrt{D_+}$ directly inherits the sign and structure of $L(1, \chi_{D_+})$.
2. On $5x+1$, both $L(1, \chi_{D_+})$ (`-0.1871`) and $R_+/\sqrt{D_+}$ (`-0.1846`) flip to **strong negative** lag-1 correlation — the exact opposite sign of $L(1, \chi_{D_-})$ (`+0.2099`)!

---

## Pillar 3 — Exact Imaginary Class Number $h_-(x_t)$, Mod-24 / Mod-40 Euler-Factor Duality & Exact $p \ge 5$ Jacobsthal Residual Law

### 3.1 Exact $h_-(x)$ Table for All Odd $x < 200{,}000$ (`[C]`, `p3_imag_class_l1.c`)

Using a reduced positive-definite binary quadratic form sieve exploiting automatic primitivity of fundamental discriminants ($D = -s$ for $s \equiv 3 \pmod 4$, $D = -4s$ for $s \equiv 1 \pmod 4$):
- **Heegner count:** exact **`8/8`** (`1, 3, 7, 11, 19, 43, 67, 163`).
- **Watkins counts:** exact **`14/14`** odd squarefree cores with $h_- = 2$, exact **`16/16`** with $h_- = 3$.
- **Dirichlet class-number formula exact cross-check:** **`200/200`** exact integer matches (`0` errors) against $h(D) = -\frac{1}{|D|}\sum_{k=1}^{|D|-1} k \left(\frac{D}{k}\right)$.

### 3.2 Exact $(2, q)$ Euler-Factor Markov Chain & Sign-Conjugacy Duality (`[P][C]`)

For odd $x$ with $3 \nmid x$, $x = s(x) m^2$ satisfies $m^2 \equiv 1 \pmod{24}$, so $s(x) \equiv x \pmod{24}$ identically. The $p = 2, 3$ Euler factors of $L(1, \chi_{D_-(x)}) = \prod_p (1 - \chi_{D_-(x)}(p)/p)^{-1}$ depend solely on $x \bmod 24$:
$$E_2^-(x) = \begin{cases} 1 & x \equiv 1, 5 \pmod 8, \\ 2/3 & x \equiv 3 \pmod 8, \\ 2 & x \equiv 7 \pmod 8, \end{cases} \qquad E_3^-(x) = \begin{cases} 3/4 & x \equiv 1 \pmod 3, \\ 3/2 & x \equiv 2 \pmod 3. \end{cases}$$
Along $3x + 1$, $2^{a_t} x_{t+1} \equiv 1 \pmod 3 \implies x_{t+1} \equiv (-1)^{a_t} \pmod 3$, coupling $a_t$ (controlled by $x_t \bmod 4$, i.e. $E_2^-(x_t)$) directly to $E_3^-(x_{t+1})$.

**Theorem 255.5 (Sign-Conjugacy Duality & $(2, q)$ Transport Law `[P]`).** *Because negation $x \mapsto -x$ in $\mathbb{Z}_2$ conjugates $T_{3x+1}$ to $T_{3x-1}$ ($T_{3x-1}(-x) = -T_{3x+1}(x)$) while mapping $D_-(x) \mapsto D_+(-x)$, the stationary $(2, 3)$ mod-24 Euler-factor Markov chain of $(3x+1,\, D_-)$ is **identically isomorphic** to $(3x-1,\, D_+)$, and $(3x+1,\, D_+)$ is identically isomorphic to $(3x-1,\, D_-)$:*
- *On $(3x+1, D_-)$ and $(3x-1, D_+)$: $\pi$ puts weight $2/3$ on $x \equiv 2 \pmod 3$ ($E_3^- = 3/2$), yielding $\mathbb{E}[L] = 1.58185$, $r_1(E_{2,3}) = +0.27859$, $r_2(E_{2,3}) = +0.20528$, and mod-24-only predictions $r_1(L) = +0.20131$, $r_2(L) = +0.14833$.*
- *On $(3x-1, D_-)$ and $(3x+1, D_+)$: $\pi$ flips to weight $2/3$ on $x \equiv 1 \pmod 3$, yielding $\mathbb{E}[L] = 1.26548$, $r_1(E_{2,3}) = +0.32308$, and **$r_2(E_{2,3}) = 0$ identically** (exact two-step cancellation!), predicting $r_1(L) = +0.24188$, $r_2(L) = 0$.*
- *On $5x + 1$: the $2$-adic valuation couples $E_2(x_1)$ into $E_5(x_2)$ via $2^{a_t} x_{t+1} \equiv 1 \pmod 5$ (mod-40 Markov chain), producing the massive cross-covariance $r(E_{2,3}(x_1), L_{\ge 5}(x_2)) = +0.39235$ on $D_-$ while flipping sign on $D_+$ ($r_1(E_{2,5}^+) = -0.23878$, $r_1(E_{2,3}^+) = -0.22413$).*

**Zero-Truncation Empirical Comparison (`p3_imag_class_l1.c` vs `p5_analytic_check.py`, `overflow_drops = 0`):**

| Map ($D_-$) | $n$ | $\mathbb{E}[L_-]$ (Obs / Th) | $r_1(L_-)$ (Obs / Mod-$8q$ Th) | $r_2(L_-)$ (Obs / Mod-$8q$ Th) | $r_1(E_{2,3})$ (Obs / Th) | $r_1(L_{\ge 5})$ | $r(E_{2,3}(x_1), L_{\ge 5}(x_2))$ |
|---|---:|---|---|---|---|---:|---:|
| **`3x+1`** | `28,932` | `1.5725` / `1.5819` | `+0.2136` / `+0.2013` | `+0.2158` / `+0.1483` | **`+0.2787` / `+0.2786`** | **`+0.0413`** | `-0.0064` |
| **`3x-1`** | `28,933` | `1.2589` / `1.2655` | `+0.2688` / `+0.2419` | **`+0.0151` / `0.0000`** | **`+0.3238` / `+0.3231`** | **`+0.0196`** | `-0.0043` |
| **`5x+1`** | `5,976` | `1.2907` / `1.3005` | `+0.2099` / `+0.1500`\* | `-0.0212` / `0.0000`\* | **`+0.0194` / `+0.0239`** | `+0.0410` | **`+0.3924`** |

*(\*For $5x+1$, Mod-$8q$ Th shows the mod-40 $E_{2,5}$-only contribution $+0.1500$; adding $E_3$ and $p \ge 7$ accounts for the observed $+0.2099$.)*

### 3.3 Exact $p \ge 5$ Jacobsthal + Coprimality-Pole Residual Law (`[P][C]`)

Conditioning on all $32$ active $(x_1 \bmod 24,\, x_2 \bmod 24)$ cells on $3x+1$ does **NOT** kill $r_1(L_{\ge 5})$: the cell-weighted mean correlation stays at **`+0.03795`** ($N = 28{,}932$, $z > 6\sigma$; unstratified zero-truncation $x_0 < 120{,}000$, $n = 59{,}990$: **`+0.03965`**, $z = 9.7\sigma$).

**Theorem 255.6 (`[P][C]`).** *For every odd prime $p \ge 5$ along $3x+1$, the lag-1 correlation of the individual Euler factor $f_p(x) = (1 - \chi_{D_-(x)}(p)/p)^{-1}$ is governed by three exact $p$-adic couplings:*
1. *(Jacobsthal character sum)* $\mathbb{E}\!\left[\left(\frac{-x_0}{p}\right)\left(\frac{-x_1}{p}\right)\right] = -\frac{1}{p}\left(\frac{3}{p}\right)\mathbb{E}\!\left[\left(\frac{2^a}{p}\right)\right]$, where $\mathbb{E}[(\frac{2^a}{p})] = +1$ if $p \equiv \pm 1 \pmod 8$ and $-1/3$ if $p \equiv \pm 3 \pmod 8$.
2. *(Coprimality-forced pole at $p \mid x_1$)* Whenever $3x_0 + 1 \equiv 0 \pmod p$, $f_p(x_1) = 1$ (below mean $\frac{p^2}{p^2-1}$) while $x_0 \equiv -3^{-1} \pmod p$ locks $\chi_p(x_0) = \left(\frac{3}{p}\right)$.
3. *(Coprimality-forced pole at $p \mid x_0$)* Whenever $p \mid x_0$, $f_p(x_0) = 1$ while $x_1 \equiv 2^{-a} \pmod p$ locks $\chi_p(x_1) = \left(\frac{-1}{p}\right)\left(\frac{2^a}{p}\right)$.

*At $p = 7$, $\left(\frac{3}{7}\right) = -1$, $\left(\frac{-1}{7}\right) = -1$, and $\left(\frac{2}{7}\right) = +1$, so **all three mechanisms reinforce positively**, lifting $r(f_7(x_0), f_7(x_1))$ to $+0.20320$! At $p = 5$, the two poles are positive while the Jacobsthal term is $-1/15$, canceling most of the negative correlation ($r(f_5) = -0.02781$ vs $r(\chi_5) = -0.0801$).*

**Exact 4-Decimal Verification (`p3_imag_class_l1.c` on $n = 59{,}990$ vs `p5_analytic_check.py`):**

| Prime $p$ | $\mathbb{E}[\chi_0 \chi_1]$ (Obs / Th) | $r(f_p(x_0), f_p(x_1))$ (Obs / Th) | Prime-Peeling Cutoff $P_{\max}$ | $r_1(L / E_{\le P_{\max}})$ (Obs / Th) |
|---:|---|---|---:|---|
| $5$ | `-0.06673` / `-0.06667` | **`-0.02788` / `-0.02781`** | $P_{\max} = 1$ (raw $L_-$) | `+0.20724` |
| $7$ | `+0.14294` / `+0.14286` | **`+0.20329` / `+0.20320`** | $P_{\max} = 2$ (peel $2$) | `+0.00714` |
| $11$ | `+0.03001` / `+0.03030` | **`+0.02164` / `+0.02196`** | $P_{\max} = 3$ ($L_{\ge 5}$) | **`+0.03965` / `+0.03814`** |
| $13$ | `+0.02559` / `+0.02564` | **`+0.02357` / `+0.02363`** | $P_{\max} = 5$ ($L_{\ge 7}$) | **`+0.08829` / `+0.08760`** |
| $17$ | `+0.05871` / `+0.05882` | **`+0.06214` / `+0.06226`** | $P_{\max} = 7$ ($L_{\ge 11}$) | **`+0.01365` / `+0.01393`** |
| $19$ | `-0.01725` / `-0.01754` | **`-0.01632` / `-0.01663`** | $P_{\max} = 13$ / $29$ | `+0.00649` / `+0.00591` |

Removing the slightly negative $p = 5$ factor halves the denominator variance and causes $r_1$ to **jump** from `+0.03965` to `+0.08829` (theory `+0.08760`); removing $p = 7$ then **collapses** $r_1$ to `+0.01365` (theory `+0.01393`), proving that $p = 7$ single-handedly accounts for `84%` of the $p \ge 5$ residual!

---

## Pillar 4 — Cohen–Lenstra `3`- & `5`-Divisibility & Complete `404`-Cycle Audit

### 4.1 Cohen–Lenstra Divisibility Rates & Lag-1 Autocorrelations (`[C]`, `p3_imag_class_l1.c`)

At finite height $|D| < 8 \times 10^5$, the Davenport–Heilbronn / Bhargava–Shankar–Tsimerman secondary term depresses $P(3 \mid h_-)$ below the asymptotic Cohen–Lenstra limit $1 - \prod_{k \ge 1}(1 - 3^{-k}) = 43.9874\%$ ($5$-divisibility limit $23.9667\%$). Comparing stationary zero-truncation orbits against matched finite-height odd baselines ($x \in [5, 200{,}000)$):

| Ensemble | $n$ | $P(2 \mid h_-)$ | $r_1(2 \mid h_-)$ | $P(3 \mid h_-)$ | $r_1(3 \mid h_-)$ | $P(5 \mid h_-)$ | $r_1(5 \mid h_-)$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Baseline: all odd $x < 200{,}000$ | `99,998` | `87.47%` | — | `37.96%` | — | `22.16%` | — |
| Baseline: odd $3 \nmid x < 200{,}000$ | `66,666` | `84.07%` | — | `38.66%` | — | `22.46%` | — |
| **`3x+1`** stationary ($x_0 < 58{,}000$) | `28,932` | `81.09%` | `-0.02915` | `36.87%` | **`+0.00727`** | `21.56%` | **`+0.00650`** |
| **`3x-1`** stationary ($x_0 < 58{,}000$) | `28,933` | `80.90%` | `+0.00675` | `36.40%` | **`-0.00460`** | `21.55%` | **`-0.01463`** |
| **`5x+1`** stationary ($x_0 < 12{,}000$) | `5,976` | `79.75%` | `+0.01774` | `34.74%` | **`-0.01316`** | `21.52%` | **`-0.00569`** |
| *Asymptotic Cohen–Lenstra* (`[H]`) | $\infty$ | `100%` | `0` | `43.99%` | `0` | `23.97%` | `0` |

- The modest $-1.8\%$ offset of $3x\pm 1$ $P(3 \mid h_-)$ below the `200,000` baseline is purely a height shift (stationary $x_1$ has smaller median height than uniform $[5, 200{,}000)$).
- Both $3$-divisibility and $5$-divisibility exhibit **statistically negligible lag-1 autocorrelation** ($|r_1| < 0.015$, consistent with noise $\sim 1/\sqrt{n}$), while $2$-divisibility on $3x+1$ shows a weak negative lag-1 correlation (`-0.02915`, $z = -5.0\sigma$) driven by the genus parity shift between $D = -s$ ($x \equiv 3 \pmod 4$) and $D = -4s$ ($x \equiv 1 \pmod 4$) across $3 \pmod 8 \to 1 \pmod 4$ transitions.

### 4.2 Complete Quadratic-Field Audit of All `404` Primitive `3x ± d` Cycles & `5x+1` Cycles (`[C]`, `p4_404_cycles.c`)

Enumerating all primitive nontrivial ($K \ge 2$) positive cycles of $3x \pm d$ ($1 \le |d| \le 299$, $\gcd(d, 6) = 1$, $x_{\min} < 200{,}000$) yields exact **`404` cycles** (`5,943` odd nodes, max node `2,277,097`) plus **`3` primitive `5x+1` cycles** ($\{1, 3\}$, $\{13, 33, 83\}$, $\{17, 43, 27\}$):

| Quadratic-Field Property | $3x+1$ Status | `404` Primitive $3x \pm d$ Cycles | `3` Primitive $5x+1$ Cycles | Key Witnesses & Structural Lock Verification |
|---|---|---:|---:|---|
| **Pure Heegner ($h_- = 1$)** | **KILLED (`[P]`, $L_{\max}=3$)** | **`5 / 404`** | **`1 / 3`** | $3x+11$ $\{1,7\}$; $3x+23$ $\{7,11\}$; $3x+55$ $\{7,19\}$; $3x+119$ $\{11,19\}$; $3x+247$ $\{7,67\}$ (ALL $d \equiv 3 \pmod 4$); $5x+1$ $\{1,3\}$ |
| **Pure $h_-$-odd** | **KILLED (`[P]`)** | **`9 / 404`** | **`1 / 3`** | **`0 / 404` in $d \equiv 1 \pmod{12}$**! Includes $3x+5$ $\{19, 31, 49\}$ ($h_-=(1,3,1)$), $3x+101$ $\{19, 79, 169\}$ ($d \equiv 5 \pmod{12}$), $3x+43$ $\{1, 23, 7\}$, $3x+203$ $\{1, 103\}$, plus the $5$ pure-Heegner cycles |
| **Pure Negative-Pell ($N=-1$)** | **KILLED (`[P]`)** | **`4 / 404`** | **`0 / 3`** | $3x+97$ $\{13,17,37\}$; $3x+101$ $\{37,53,65\}$; $3x+229$ $\{53,97,65\}$; $3x+281$ $\{41,101,73,125\}$ — ALL have $d \equiv 1 \pmod 4$ and $\max x_t < d$! |
| **Pure Neg-Pell or Square** | **KILLED (`[P]`)** | **`8 / 404`** | **`0 / 3`** | Adds $3x+17$ $\{1,5\}$, $3x+145$ $\{1,37\}$, $3x+229$ $\{37,85,121\}$, $3x+281$ $\{25,89,137,173\}$ — ALL have $d \equiv 1 \pmod 4$ and $\max x_t < d$! |
| **Pure $h_- \le 2$** | **Open / Not Killed** | **`13 / 404`** | **`1 / 3`** | Includes **`3x-1` $\{5, 7\}$** ($h_-(5)=2, h_-(7)=1$), $3x+7$ $\{5, 11\}$, $3x+137$ $\{1, 35, 121, 125\}$, etc. |
| **Pure $h_+ = 1$** | **Open / Not Killed** | **`49 / 404`** | **`3 / 3`** | Includes $3x-1$ $\{5, 7\}$, both $K=3$ cycles of $3x+5$, and ALL `3/3` $5x+1$ cycles! |

**Named Gate-0 Control Audit (`[C]`):**
- **`3x-1` $\{5, 7\}$:** $h_- = (2, 1)$, $h_+ = (1, 1)$, neg-Pell $= (1, 0)$ — **pure $h_- \le 2$ and pure $h_+ = 1$**; escapes $h_-$-odd because $5 \equiv 1 \pmod 4$ gives $D_- = -20$ ($\omega = 2$).
- **`3x-1` $\{17, 25, 37, 55, 41, 61, 91\}$:** $h_- = (4, 1, 2, 4, 8, 6, 2)$, $h_+ = (1, 1, 1, 2, 1, 1, 2)$, neg-Pell $= (1, 0, 1, 0, 1, 1, 0)$ — mixed.
- **`3x+5` $\{19, 31, 49\}$:** $h_- = (1, 3, 1)$, $h_+ = (1, 1, 1)$ — **pure $h_-$-odd AND pure $h_+ = 1$**! Escapes Theorem 255.1 via both $d = 5 \equiv 2 \pmod 3$ (allowing $31 \xrightarrow{a=1} 49 = 7^2$) and $d = 5 \equiv 5 \pmod 8$ (allowing $49 \xrightarrow{a=3} 19$).
- **`5x+1` $\{1, 3\}$:** $h_- = (1, 1)$, $h_+ = (1, 1)$ — **pure Heegner, pure $h_-$-odd, and pure $h_+ = 1$**! Escapes via $5 \not\equiv 0 \pmod 3$ and flipped parity ($a(1)=1$, $a(3)=4$).

---

## Pillar 5 — Honest Barrier & Global Obstruction Audit (`[R]`)

1. **Zero-Density Bottleneck of the Unconditional Kills (`[R]`):** Both unconditional global kills — Theorem 255.1 / Corollary 255.2 ($h_-$-odd, density $O(X / \log X)$) and Theorem 255.4 (negative-Pell, density $O(X / \sqrt{\log X})$ by Landau's theorem) — operate on **density-$0$ subsets** of odd integers. They do **not** obstruct general Collatz cycles or divergent orbits, because almost every odd integer has $\omega(D_-(x)) \ge 2$ (hence $2 \mid h_-(x)$) and $N(\varepsilon_x) = +1$.
2. **Immediate Collapse Upon Relaxing $2$-Rank (`[R]`):** Weakening $h_-$-odd ($v_2(h_-) = 0$) by even one power of $2$ to $v_2(h_-) \le 1$ (or $h_- \le 2$) admits primes $p \equiv 5 \pmod 8$ ($D_- = -4p$, $\omega = 2$, $a_t \ge 3$ unbounded!) and semiprimes $p q \equiv 3 \pmod 4$, immediately breaking both the $a_t \in \{1, 2\}$ cap and the mod-3 square valve — as confirmed by `13/404` pure $h_- \le 2$ cycles including `3x-1` $\{5, 7\}$. Likewise, Gauss's real class-number-1 set ($h_+ = 1$) has positive empirical density (`~42–47%`) and admits `49/404` $3x \pm d$ cycles plus all `3/3` $5x+1$ cycles.
3. **Bounded-Offset Perturbation Sensitivity (Gate-0 Control #5, `[R]`):** Under a bounded-offset Haar-preserving perturbation $U_*(x) = (3x + d(x))/2^{a(x)}$ with $d(x) \equiv 1 \pmod{24}$ and $1 \le d(x) \le M$:
   - Negative-Pell **still dies** for all cycles/divergence above $M$ (local mod-4 lock).
   - Pure $h_-$-odd **still dies** for all cycles/divergence above $M$ (local mod-3 valve + mod-8 square lock).
   - Only the exact `222` length-2 cap $(4m_2 - 3m_0)(4m_2 + 3m_0) = 7$ uses the global constant $d = +1$ (for $d > 1$, `222` can occur finitely often on factors of $7d$, though strictly decreasing for $x_t > d$).
4. **Haar / Cohen–Lenstra Mixing Wall (`[R]`):** Once the explicit local Euler factors at $p = 2, 3$ (Theorem 255.5) and the closed-form $O(p^{-3})$ Jacobsthal + coprimality-pole terms at $p = 5, 7, 11, \dots$ (Theorem 255.6) are peeled away, the class-group invariants $L(1, \chi_{D_\pm})$, $R_+/\sqrt{D_+}$, $\ell(\sqrt{s})/\sqrt{s}$, $h_+$, and Cohen–Lenstra $p$-divisibility ($p = 3, 5$) show **complete dynamical mixing** ($|r_1| < 0.015$). Varying-discriminant quadratic number fields therefore furnish **exact, unconditionally proved rigidity laws on thin arithmetic families** ($h_-$-odd, Heegner $h_- = 1$, negative-Pell) and **4-decimal-place exact Euler-factor/Jacobsthal transport laws**, while hitting the Haar/Cohen–Lenstra mixing wall against general cycles and divergent orbits.

---

## Reproducibility & Verification Summary (`[C]`)

All computations were executed via a self-contained replay harness (`replay.sh`) compiling four C11 binaries (`gcc -O2 -Wall -Wextra -Werror -std=c11`) and running all five modules strictly inside `(ulimit -v 240000 && timeout 12s ...)`:
- `p1_genus_heegner.c`: exact $h_-$-odd sieve ($x < 2 \times 10^7$), Theorem 255.1 invariant audit (`0` violations), max chain census ($L=7$), and pure-Heegner scan ($L_{\max}=3$, `0.49s`).
- `p2_real_quad.c`: exact $\ell(\sqrt{s})$, $R_+(s)$, $N(\varepsilon_s)$, and wide real class number $h_+(s)$ for all $40{,}526$ odd squarefree $s < 100{,}000$, Theorem 255.4 verification, and zero-truncation $3x+1 / 3x-1 / 5x+1$ correlations (`5.19s`).
- `p3_imag_class_l1.c`: exact $h_-(x)$ for all odd $x < 200{,}000$ (`8/8` Heegner, `14/14` $h=2$, `16/16` $h=3$, `200/200` Dirichlet matches), zero-truncation $L(1, \chi_{D_-})$ lag-1/lag-2 & 4-way covariance decomposition, mod-24 stratification, prime-peeling ladder, individual $p = 5 \dots 19$ covariances, and Cohen–Lenstra $2, 3, 5$-divisibility (`1.43s`).
- `p4_404_cycles.c`: exact quadratic-field audit of all `404` primitive nontrivial $3x \pm d$ cycles ($|d| \le 299$, `5,943` odd nodes) + `3` primitive $5x+1$ cycles (`0.50s`).
- `p5_analytic_check.py`: exact $8 \times 8$ Heegner classification & CF solver, Pell mod-$q$ orbit tests, exact rational $(2, 3)$ mod-24 and $(2, 5)$ mod-40 Markov chains for $D_-$ and $D_+$, and exact closed-form $p \ge 5$ Jacobsthal + coprimality-pole correlations (`0.69s`).
- **End-to-end replay status:** `replay.sh` exited **`0`** in **`9.17s` total wall time** (`0` warnings, `0` errors).

---

## Part II — Continent 256 (Test 283): Integer Partition Congruences ($p(x_t) \bmod m$), Touchard Bell-Number Automata ($B_{x_t} \bmod p$), & Kummer–Lucas Combinatorial Sequence Rigidity

# Wave 147B-B — Continent 256 (Test 283): Integer Partition Congruences, Touchard Bell-Number Automata, & Kummer–Lucas Combinatorial Sequence Rigidity Under Collatz

> **Wave:** 147B-B (Continent `256`, Elimination Filter Test `283`)  
> **Scope:** State-value membership $x_t \in E$ under the Syracuse map $T(x) = (3x+1)/2^{v_2(3x+1)}$ across three classical combinatorial/modular-form territories: (i) Touchard periodic Bell-number automata $B_{x_t} \bmod p$, (ii) integer partition congruences $p(x_t) \bmod m$ (Ramanujan $q \in \{5, 7, 11\}$ and Subbarao $p(x_t) \bmod 2, 3$), and (iii) sparse combinatorial value sequences ($n! \pm 1$, $p_n\# \pm 1$, odd Catalan $C_{2^k-1}$, $\binom{2n}{n} \pm 1$, $B_n$, and $p(n)$).  
> **Methodology:** Stage-1 exact-arithmetic C11 & Python proof construction + Gate-0 falsification across `3x-1`, `3x+5`, `5x+1`, and 100% of all `404` real primitive `3x ± d` cycles (`|d| <= 299`, `5,943` odd cycle nodes, up to `x_max = 2,277,097`); `0` LOC Lean.  
> **Verification Status:** All `4` verification modules (`p1_bell_automata.c`, `p2_partitions.c`, `p3_combinatorial_rigidity.py`, `p4_404_cycles_audit.c`) compile cleanly (`gcc -O2 -Wall -Wextra -Werror -std=c11`) and exit `0` via `replay.sh` under `(ulimit -v 240000 && timeout 12s ...)` per binary/script (`10.26 s` total).

---

## Executive Summary

We map the exact algebraic, $2$-adic, and modular-form boundary separating **unconditionally killed combinatorial sets** from **unsealed positive-density parity/modular-form sets** under the Syracuse map $T(x) = (3x+1)/2^{a_t}$.

**Headline results:**

1. **Exact Bell-Parity Dichotomy & Frobenius $1/p$-Zero Automata Kills (`Theorems 1A–1C`, `[P]` + `[C]`):**
   - For every odd integer $x_t \ge 1$ under $T_{3,d}(x) = (3x+d)/2^{a_t}$ ($3 \nmid d$), $B_{x_{t+1}} \equiv a_t + \mathbf{1}_{d \equiv 1 \pmod 3} \pmod 2$ identically (`2`-line proof). For `3x+1`, pure **$B_{x_t}$ odd** ($t \ge 1$) forces $a_t$ even $\ge 2 \implies T(x) < x$, unconditionally killing all nontrivial cycles and divergent orbits ($X_0 = 1$). Gate-0 flips sign on `3x-1` and `3x+5` (where `3x+5` has pure $B_{x_t}$ odd cycle $\{19, 31, 49\}$), while `5x+1` has pure $B_{x_t}$ odd cycle $\{1, 3\}$.
   - By Frobenius iteration $E^{p^k} \equiv E + k \pmod p$ on Touchard's recurrence $B_{n+p} \equiv B_n + B_{n+1} \pmod p$, we prove **$B_{1/p} \equiv B_{p^{p-1}} \equiv 0 \pmod p$** for every prime $p$ and exact zero-set cardinality $|Z_p| = (p^{p-1}-1)/(p-1)$ whenever $N_p = (p^p-1)/(p-1)$ (verified for $p = 2, 3, 5, 7$: $N_p = 3, 13, 781, 137{,}257$).
   - **Certified Karp Minimum-Cycle-Mean Kills (`a_t >= 1` unbounded, independently verified by explicit integer dual potentials $\Phi$):** For `3x+1`, **$3 \mid B_{x_t}$** (`30.77%` density, exact 3-line proof: $4 \to 0 \notin Z_3$ exits in 1 step and every continuing edge in $\{8, 9, 11\}$ has $a_t \ge 3$, $\mu^* = 3/1$), **$B_{x_t} \equiv 2 \pmod 3$** (`23.08%`, $\mu^* = 3/1$), **$5 \mid B_{x_t}$** (`19.97%`, $\mu^* = 3/1$), **`4/5` of all mod-$5$ classes** ($c \in \{0, 1, 2, 3\}$, $\mu^* \ge 2$), **$7 \mid B_{x_t}$** (`14.29%`, $\mu^* = 5/2$), **`5/7` of all mod-$7$ classes** ($c \in \{0, 2, 3, 4, 5\}$, $\mu^* \ge 5/2$), and all joint sets **`6, 10, 14, 15, 30 | B_{x_t}`** ($\mu^* \ge 3$) contain **zero nontrivial cycles and zero divergent orbits** ($X_0 = 1$, zero finite check needed!). Every optimal automaton cycle is pinned by an exact rational $2$-adic cycle of `3x+1`: $x = -1$ ($\mu^* = 1$), $\{-5, -7\}$ ($\mu^* = 3/2$), $x = 1$ ($\mu^* = 2$), and the simultaneous mod-$30$ Bell zero $x = 1/5$ ($\mu^* = 3$). Gate-0: on `3x+5`, both `3 | B_x` ($\mu^* = 1/1$ via $-5 \equiv 8 \pmod{13}$) and `5 | B_x` ($\mu^* = 3/2$) survive; on `5x+1`, `3 | B_x` survives ($\mu^* = 1/1$ via $-1/3 \equiv 4 \pmod{13}$).

2. **Exact Ramanujan Trichotomy, Analytic Markov Law, & Zero Non-Ramanujan Hecke Residual (`Theorems 2A–2B`, `[P]` + `[C]`):**
   - Computing exact $p(n) \bmod 2310$ for all $n \le 675{,}005$ (`0` errors on all `292,794` Ramanujan checks mod $5, 7, 11$), Ramanujan's three congruence classes split into a sharp trichotomy under `3x+1`: **$x \equiv 4 \pmod 5$ survives** ($\mu^* = 1/1$, arbitrary-length all-$a_t = 1$ chains), **$x \equiv 5 \pmod 7$ is a 1-step DAG kill** (`0` edges, $L_{\max} = 0$), and **$x \equiv 6 \pmod{11}$ is unconditionally killed** ($\mu^* = 4/1$, $a_t \ge 4$ everywhere; Gate-0: survives on `3x+5` with $\mu^* = 1/1$).
   - The Syracuse Markov matrix $P_q^{(A,D)}$ on $\mathbb{Z}/q\mathbb{Z}$ is **exact doubly stochastic** for every odd prime $q \nmid A$, yielding a closed-form zero-parameter prediction for lag-$1$ and lag-$2$ autocorrelations of $\mathbf{1}_{q \mid p(x_t)}$. Refining the marginal rate $\alpha_q(u)$ by residue class captures the **Atkin–Ono–Radu quadratic-residue elevation** on $7 \mid p(n)$ for $\left(\frac{24n-1}{7}\right) = +1$ ($n \equiv 1, 3, 4 \pmod 7$: `15.55%–16.30%` vs `14.23%–14.90%` on QNRs) and matches observed `3x+1` correlations to **within `0.74σ` across all 6 `(q, lag)` tests** (`q = 5`: `+0.1836` pred vs `+0.1814` obs, `z = -0.74`; `q = 7`: `-0.0682` pred vs `-0.0684` obs, `z = -0.05`; `q = 11`: `-0.0145` pred vs `-0.0165` obs, `z = -0.63`), with all `18` `(map, q, lag)` tests across `3x+1`, `3x-1`, `5x+1` within `1.92σ`.
   - **Zero Hecke Residual:** Across all **`89` non-Ramanujan transition cells** $(u \to v)$ for `3x+1` ($q = 5, 7, 11$), $\sum z^2 = \mathbf{89.46}$ on `89` degrees of freedom (`ratio = 1.0052`, $\max |z| = 2.34$). Disjoint holdout `[200001, 450000]` confirms zero lag-$1$ correlation for Subbarao parity $2 \mid p(x)$ (combined $N = 224{,}999$: $\hat{\rho}_1 = +0.00023$, $z = +0.11$) and $3 \mid p(x)$ (holdout $z = +0.99$, `[300001, 450000]` sub-holdout $z = +0.02$).

3. **Exact $2$-Adic Double-Factorial Convergence of Odd Catalan Numbers & Six-Family Sequence Rigidity (`Theorems 3A–3C`, `[P]` + `[C]`):**
   - **Odd Catalan Numbers (`Theorem 3B`):** By Kummer's theorem, $C_n$ is odd iff $n = 2^k - 1$. We prove the exact odd-integer identity $C_{2^k - 1} = D_{k+1} / \bigl((2^{k+1}-1)\prod_{j=1}^k D_j\bigr)$ where $D_m = (2^m - 1)!!$. By Gauss–Wilson ($D_m \equiv 1 \pmod{2^s}$ for $m \ge s \ge 3$), $C_{2^k - 1}$ **stabilizes identically modulo $2^s$ for all $k \ge s - 1$** and converges $2$-adically to $-\prod_{j=1}^\infty D_j^{-1} \in \mathbb{Z}_2^\times$. In particular, **$C_{2^k - 1} \equiv 13 \pmod{16}$ for all $k \ge 3$** ($\equiv 29 \pmod{64}$ for all $k \ge 5$, $\equiv 57{,}053 \pmod{2^{16}}$ for all $k \ge 15$), forcing **$v_2(3 C_{2^k-1} + 1) = 3$ identically for all $k \ge 3$** (and $v_2(3 C_{2^k-1} - 1) = v_2(5 C_{2^k-1} + 1) = 1$ for all $k \ge 1$). Combined with the superexponential gap $C_{2^{k+1}-1} / C_{2^k-1} \ge 2^{2^k}$, this **unconditionally classifies EVERY transition across all $\infty$ odd Catalan numbers** (`3x+1`: only $1 \to 1$ and $5 \to 1$; `3x-1`: only $1 \to 1$; `5x+1`: ZERO transitions!). Moreover, $3 \nmid C_{2^k-1} \iff (2^k - 1)_3 \in \{0, 1\}_3^*$ (only $k \in \{1, 2, 5, 8\}$ for $k \le 10{,}000$), bridging Collatz's $3 \nmid x_t$ to Erdős's base-$3$ powers-of-$2$ conjecture.
   - **Factorials, Primorials, Central Binomials, Odd Bell Values (`Theorems 3A & 3C`):** Unconditional zero-cycle and zero-divergence kills for all four families via exact $2$-adic valuations and growth gaps (`{n! ± 1}`: exact `v_2 = 2` on $n!+1$ and `v_2 = 1` on $n!-1$ for $n \ge 4$, leaving ONLY `1->1, 3->5, 5->1` for `3x+1`; `{p_n# ± 1}`: exact `v_2 = 1` on $p_n\#+1$ and strictly decreasing DAG on $p_n\#-1$; `{\binom{2n}{n} ± 1}`: strictly decreasing DAG for $n \ge 2$; `{B_n}`: 2-sentence combinatorial injection $B_{n+1} \ge 2 B_n + 1$ for $n \ge 2$). Gate-0: `{5, 7}` of `3x-1` and `{1, 3}` of `5x+1` live 100% inside `{n! ± 1}`, `{p_n# ± 1}`, `{\binom{2n}{n} ± 1}`, and `{p(n)}`!
   - **Gapless Partition Values `{p(n)}`:** Because $p(n+1)/p(n) \to 1$, no growth gap exists; exhaustive search to $n = 2{,}000$ ($p(2000) \approx 4.72 \times 10^{45}$) finds only `4` `3x+1` transitions (`1->1, 3->5, 5->1, 7->11`), vs `7` for `3x-1` (including `{5,7}` and `p(14)=135 -> p(13)=101`) and `5` for `3x+5` (`p(17)=297 -> p(5)=7`), with Hardy–Ramanujan expected tail hits above $n = 2{,}000$ equal to $\sim 2.6 \times 10^{-43}$.

4. **100%-Coverage `404`-Cycle Audit & Constructive Global Obstructions (`Pillars 4–5`, `[P]` + `[C]` + `[H]`):**
   - Across all `404` real primitive `3x ± d` cycles (`5,943/5,943` nodes evaluated), our Pillar 1 Bell-parity identity manifests as a **`27.47σ` branch split**: `B_x` odd = **`33.36%`** (`d == 1 mod 3`, `4` pure odd cycles — ALL satisfying the forced ceiling $x_{\max} < d$ — vs `8` pure even) vs **`69.29%`** (`d == 2 mod 3`, `17` pure odd vs `0` pure even). One primitive cycle (`d = +247: {11, 35}`) is simultaneously pure `3 | B_x` and `5 | B_x`; a length-`7` cycle (`d = -139: {2059..22009}`) lives 100% inside Ramanujan's `x == 4 (mod 5)`.
   - Deconfounding `p(x)` parity reveals the apparent `53.56%` cycle bias is 100% a small-$x$ artifact (`74/74 = 100%` odd for $x \le 10$, since $p(1), p(3), p(5), p(7)$ are all odd; **`51.25%`, `z = +1.80`** for $x > 100$).
   - **Honest Barrier:** Pure `2 | B_x`, Ramanujan `5 | p(x)` (including their joint intersection, witnessed by $x_0 = 15 \cdot 2^{31} - 1$ giving 30 all-$a_t = 1$ steps and `191,751x` growth), and non-periodic modular-form parity sets (`p(x) mod 2, 3`, witnessed by `17.10x` and `7.59x` all-$a_t = 1$ chains) remain **unsealed** against any finite-modulus automaton.

---

## Epistemic Tags

- `[P]` Proved mathematically with complete self-contained derivation.
- `[C]` Verified computationally in exact integer arithmetic (`Python 3`) or strict C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11`).
- `[R: ...]` External mathematical reference.
- `[H]` Heuristic / structural barrier synthesis.

---

## 1. Pillar 1 — Exact Touchard Bell-Number Automata (`B_{x_t} mod p`) & Unconditional Exclusions

### Theorem 1A (Touchard Recurrence, Projective Zero-Set Count, & Frobenius $1/p$-Zero Law) `[P]` + `[C]`

Let $B_n = \sum_{k=0}^n S(n, k)$ be the $n$-th Bell number ($B_0 = B_1 = 1, B_2 = 2, B_3 = 5, \dots$), and let $p$ be any prime.
1. **(Touchard's Congruence):** $B_{n+p} \equiv B_n + B_{n+1} \pmod p$ for all $n \ge 0$.
2. **(Frobenius Shift & Universal $1/p$-Zero Law):** For every integer $k \ge 1$ and $n \ge 0$,
   $$B_{n + p^k} \equiv B_{n+1} + k\,B_n \pmod p.$$
   In particular, $B_{p^{p-1}} \equiv 0 \pmod p$. Since $N_p \mid (p^p - 1)/(p - 1)$ and $p \cdot p^{p-1} = (p - 1)\frac{p^p - 1}{p - 1} + 1 \equiv 1 \pmod{N_p}$, the modular inverse $r = 1/p \bmod N_p$ satisfies **$B_{1/p} \equiv 0 \pmod p$ for every prime $p$**.
3. **(Exact Zero-Set Cardinality):** Whenever the minimal period attains the Touchard–Hall maximum $N_p = (p^p - 1)/(p - 1)$, the zero set $Z_p = \{r \in \mathbb{Z}/N_p\mathbb{Z} : B_r \equiv 0 \pmod p\}$ has exact cardinality
   $$|Z_p| = \frac{p^{p-1} - 1}{p - 1}.$$

*Proof.*
(1) Define the $\mathbb{Z}$-linear functional $L: \mathbb{Z}[x] \to \mathbb{Z}$ on the falling-factorial $\mathbb{Z}$-basis $\{(x)_m\}_{m \ge 0}$ by $L((x)_m) = 1$, so $L(x^n) = \sum_{k=0}^n S(n, k) L((x)_k) = B_n$. In $\mathbb{F}_p[x]$, Fermat's Little Theorem gives $x^p - x = \prod_{j=0}^{p-1}(x - j) = (x)_p$ and $x \equiv x - p \pmod p$, hence
$$x^{n+p} \equiv x^n(x)_p + x^{n+1} \equiv (x-p)^n(x)_p + x^{n+1} = \sum_{k=0}^n S(n,k)(x-p)_k(x)_p + x^{n+1} = \sum_{k=0}^n S(n,k)(x)_{p+k} + x^{n+1} \pmod p.$$
Applying $L \bmod p$ yields $B_{n+p} \equiv \sum_{k=0}^n S(n,k) + B_{n+1} = B_n + B_{n+1} \pmod p$.

(2) Let $E$ be the forward shift operator $(Ef)(n) = f(n+1)$ on $\mathbb{F}_p^{\mathbb{N}}$, annihilated by $E^p - E - 1$. By Frobenius linearity in characteristic $p$, $E^{p^2} = (E^p)^p = (E + 1)^p = E^p + 1 = E + 2$, and by induction $E^{p^k} = E + k$ for all $k \ge 1$. Evaluating at $n = 0$ and $k = p - 1$ gives $B_{p^{p-1}} \equiv B_1 + (p - 1) B_0 = p \equiv 0 \pmod p$. The norm of any root $\alpha$ of $X^p - X - 1$ in $\mathbb{F}_{p^p}^\times$ is $N_{\mathbb{F}_{p^p}/\mathbb{F}_p}(\alpha) = \alpha^{(p^p-1)/(p-1)} = (-1)^p(-1) = 1$ (including $p = 2$), so $N_p \mid (p^p - 1)/(p - 1)$ and $p^{p-1} \equiv 1/p \pmod{N_p}$.

(3) When $\operatorname{ord}(\alpha) = N_p = (p^p - 1)/(p - 1)$, no nontrivial power $\alpha^m$ ($0 < m < N_p$) lies in $\mathbb{F}_p^\times$ (otherwise $m$ would divide $N_p$ with $\alpha^m \in \mathbb{F}_p^\times$, contradicting $\gcd(m, p-1)$ or maximality of $\operatorname{ord}(\alpha)$ in $\mathbb{P}^{p-1}(\mathbb{F}_p)$ since $|\mathbb{P}^{p-1}(\mathbb{F}_p)| = N_p$). Thus $\{\alpha^n : 0 \le n < N_p\}$ bijects onto $\mathbb{P}^{p-1}(\mathbb{F}_p)$, and the vanishing condition $B_n = \operatorname{Tr}_{\mathbb{F}_{p^p}/\mathbb{F}_p}(\gamma \alpha^n) = 0$ cuts out a projective hyperplane $\mathbb{P}^{p-2}(\mathbb{F}_p)$ of exact size $(p^{p-1}-1)/(p-1)$. $\blacksquare$

Verified in `p1_bell_automata.c` (`[C]`):

| Prime $p$ | Exact Period $N_p = \frac{p^p-1}{p-1}$ | $|Z_p| = \frac{p^{p-1}-1}{p-1}$ | Zero Density | $\operatorname{ord}_{N_p}(2)$ | $B_{-1} \bmod p$ | $1/p \bmod N_p$ ($B_{1/p} \equiv 0$) |
|---:|---:|---:|---:|---:|---:|---:|
| `2` | `3` | `1` (`{2}`) | `33.3333%` | `2` | `0` | `2` |
| `3` | `13` | `4` (`{4, 8, 9, 11}`) | `30.7692%` | `12` | `1` | `9` |
| `5` | `781` ($11 \cdot 71$) | `156` | `19.9744%` | `70` | `4` | `625` ($5^4$) |
| `7` | `137,257` ($29 \cdot 4733$) | `19,608` | `14.2856%` | `364` | `6` | `117,649` ($7^6$) |

---

### Theorem 1B (2-Line Bell-Parity Dichotomy & Gate-0 Sign Flip) `[P]` + `[C]`

For any odd integer $x_t \ge 1$ and $3 \nmid d$, let $x_{t+1} = T_{3,d}(x_t) = (3x_t + d)/2^{a_t}$ ($a_t = v_2(3x_t + d) \ge 1$). Then:
$$B_{x_{t+1}} \equiv a_t + \mathbf{1}_{d \equiv 1 \pmod 3} \pmod 2 \qquad \text{identically for all } t \ge 0.$$
Consequently:
1. **For `3x + 1` ($d = +1$):** Pure **$B_{x_t}$ odd** ($t \ge 1$) forces $a_t$ even $\ge 2$ for all $t \ge 0$, hence $x_{t+1} \le (3x_t + 1)/4 < x_t$ for all $x_t > 1$. **Zero nontrivial cycles and zero divergent orbits** ($X_0 = 1$). Pure **$B_{x_t}$ even** ($t \ge 1$) forces $a_t$ odd forever ($x_t \equiv 2 \pmod 3$, density $1/3$), which is unsealed (contains $x = -1$ and arbitrarily long all-$a_t = 1$ chains $3 \cdot 2^m - 1$).
2. **For `3x + d` with $d \equiv 1 \pmod 3, d > 1$:** Pure $B_{x_t}$ odd forces $x_{t+1} \le (3x_t + d)/4$, which strictly contracts whenever $x_t > d$. Hence **every pure $B_{x_t}$ odd cycle must satisfy $x_{\max} < d$** (confirmed on all `4/4` such cycles in Pillar 4: `d = +55, +145, +229, +247`!).
3. **Gate-0 Controls (`3x - 1`, `3x + 5`, `5x + 1`):** For $d \equiv 2 \pmod 3$ (`3x - 1`, `3x + 5`), the parity flips to $B_{x_{t+1}} \equiv a_t \pmod 2$: pure $B_{x_t}$ **even** is killed ($a_t \ge 2$ even), while pure $B_{x_t}$ **odd** survives (`3x + 5` realizes the nontrivial pure $B_{x_t}$ odd 3-cycle $\{19, 31, 49\}$ with $a = (1, 1, 3)$; `3x - 1` has fixed point $\{1\}$ pure odd and $\{5, 7\}$ mixed). For `5x + 1`, $\{1, 3\}$ is a nontrivial pure $B_{x_t}$ odd 2-cycle ($B_1 = 1, B_3 = 5$).

*Proof.* Since $N_2 = 3$ and $Z_2 = \{2\}$, $B_n \equiv 0 \pmod 2 \iff n \equiv 2 \pmod 3$. For $t \ge 0$, $2^{a_t} x_{t+1} = 3x_t + d \equiv d \pmod 3$. Since $2 \equiv -1 \pmod 3$, $x_{t+1} \equiv (-1)^{a_t} d \pmod 3$. For $d \equiv 1 \pmod 3$, $x_{t+1} \equiv 2 \pmod 3 \iff a_t$ is odd, so $B_{x_{t+1}} \equiv a_t + 1 \pmod 2$. For $d \equiv 2 \pmod 3$, $x_{t+1} \equiv 2 \pmod 3 \iff a_t$ is even, so $B_{x_{t+1}} \equiv a_t \pmod 2$. When $a_t \ge 2$, $x_{t+1} \le (3x_t + d)/4 < x_t \iff x_t > d$. $\blacksquare$

---

### Theorem 1C (Exact Mod-$N_p$ Karp Minimum-Cycle-Mean Kills for `B_{x_t} mod p`) `[P]` + `[C]`

Let $N$ be odd, $S \subseteq \mathbb{Z}/N\mathbb{Z}$, and form the finite weighted directed graph $G_{A,D}(S, N)$ on vertex set $S$ with edge $r \to r'$ of minimal weight $w(r, r') = \min\{a \ge 1 : 2^a r' \equiv Ar + D \pmod N\}$ whenever solvable (so every actual Syracuse transition $x_t \to x_{t+1}$ inside $S$ satisfies $a_t \ge w(x_t \bmod N, x_{t+1} \bmod N)$ even though $a_t \ge 1$ is unbounded).
- **Karp Criterion (`[P]`):** If $G_{A,D}(S, N)$ is a DAG (longest path $L_{\max}$ edges), no orbit stays in $S$ for more than $L_{\max} + 1$ consecutive states. Otherwise, let $\mu^* = P/Q$ be the exact minimum cycle mean, certified by an integer potential $\tilde{\Phi}: S \to \mathbb{Z}$ satisfying $Q\,w(r, r') + \tilde{\Phi}(r') - \tilde{\Phi}(r) \ge P$ on every edge inside nontrivial SCCs. If $\mu^* > \log_2 A$, then summing along any orbit remaining in $S$ forces $\sum_{t=0}^{m-1} a_t \ge m \mu^* - \Delta\Phi$, yielding:
  - **Zero divergent orbits** inside $S$ (for $x_t \ge X_0 = \lceil 2/(2^{\mu^*} - A) \rceil$, $\log_2 x_t$ drifts to $-\infty$), and
  - **Every cycle** in $S$ satisfies $x_{\min} \le \lfloor D / (2^{\mu^*} - A) \rfloor$. For `3x + 1`, whenever $\mu^* \ge 2$ we get $x_{\min} \le \lfloor 1/(4 - 3) \rfloor = 1$, giving **zero nontrivial cycles and zero divergent orbits with $X_0 = 1$ (zero finite check needed!)**.

#### 3-Line Human Proof for `3 | B_{x_t}` (`30.77%` density) and `B_{x_t} == 2 (mod 3)` (`23.08%`) `[P]`

For $p = 3$ ($N_3 = 13$), exact enumeration gives $B_0, \dots, B_{12} \equiv 1, 1, 2, 2, 0, 1, 2, 1, 0, 0, 1, 0, 1 \pmod 3$, so $Z_3 = \{4, 8, 9, 11\}$. Under `3x + 1`:
1. **`3 | B_{x_t}` (`Z_3 = {4, 8, 9, 11}`):** From $r = 4$, $3(4) + 1 = 13 \equiv 0 \pmod{13}$, and $0 \notin Z_3$ ($B_0 = 1$), so **`4` has out-degree `0` in $Z_3$** (immediate 1-step exit!). On the remaining vertices $\{8, 9, 11\}$, the exact minimal-weight edges are:
   - $8 \to \{8: 3,\ 9: 10,\ 11: 11\}$,
   - $9 \to \{9: 5,\ 11: 6,\ 8: 10\}$,
   - $11 \to \{9: 7,\ 11: 8,\ 8: 12\}$ (plus $11 \to 4$ of weight $1$, which exits $Z_3$ on the very next step!).
   **Every continuing edge inside $\{8, 9, 11\}$ has $a_t \ge 3$** ($\Phi \equiv 0$ certifies $\mu^* = 3/1$, attained at the $1/5 \equiv 8 \pmod{13}$ self-loop!). Thus $x_{t+1} \le (3x_t + 1)/8 < x_t/2$ at every non-terminal step: **zero nontrivial cycles, zero divergent orbits, and at most one upward step (the terminal $11 \to 4$ exit)!**
2. **`B_{x_t} == 2 (mod 3)` (`{2, 3, 6}`):** Exact edges are $2 \to \{6: 6, 3: 7, 2: 10\}$, $3 \to \{6: 5, 3: 6, 2: 9\}$, $6 \to \{3: 1, 2: 4, 6: 12\}$. The 1-line integer potential $\Phi(3) = 2, \Phi(2) = \Phi(6) = 0$ satisfies $w(u, v) + \Phi(v) - \Phi(u) \ge 3$ on all 9 edges (tight on $6 \xrightarrow{1} 3 \xrightarrow{5} 6$), certifying $\mu^* = 3/1$!

#### Certified Karp-Mean Spectrum & Gate-0 Comparison (`p1_bell_automata.c`, `[P]` + `[C]`)

Every entry below was independently certified by exact integer dual-potential verification (`0` violations across all edges):

| Bell Set $S$ | Mod $N$ | Density | `3x+1` ($\log_2 3 = 1.585$) | `3x-1` ($1.585$) | `3x+5` ($1.585$) | `5x+1` ($\log_2 5 = 2.322$) | Optimal `3x+1` Rational Cycle Witness |
|---|---:|---:|---|---|---|---|---|
| `2 nmid B_x` ($B_x$ odd) | `3` | `66.67%` | **`2/1` [KILL]** | `1/1` [SURV] | `1/1` [SURV] | `3/2` [SURV] | $x = 1$ ($a=2$) |
| `2 \| B_x` ($B_x$ even) | `3` | `33.33%` | `1/1` [SURV] | **`2/1` [KILL]** | **`2/1` [KILL]** | `2/1` [SURV] | $x = -1 \equiv 2$ ($a=1$) |
| **`3 \| B_x`** ($Z_3$) | `13` | `30.77%` | **`3/1` [KILL]** | **`5/2` [KILL]** | **`1/1` [SURV]** | **`1/1` [SURV]** | $x = 1/5 \equiv 8$ ($a=3$) |
| `B_x == 1 (mod 3)` | `13` | `46.15%` | `1/1` [SURV] | `1/1` [SURV] | **`2/1` [KILL]** | `1/1` [SURV] | $x = -1 \equiv 12$ ($a=1$) |
| **`B_x == 2 (mod 3)`** | `13` | `23.08%` | **`3/1` [KILL]** | **`5/2` [KILL]** | **`5/1` [KILL]** | **`3/1` [KILL]** | $6 \xrightarrow{1} 3 \xrightarrow{5} 6$ |
| `B_x in {0, 2} (mod 3)` | `13` | `53.85%` | `3/2` [SURV] | `7/5` [SURV] | `1/1` [SURV] | `1/1` [SURV] | $\{-5, -7\} \equiv \{8, 6\}$ ($a=1,2$) |
| **`5 \| B_x`** ($Z_5$) | `781` | `19.97%` | **`3/1` [KILL]** | **`11/4` [KILL]** | **`3/2` [SURV]** | **`25/9` [KILL]** | $x = 1/5 \equiv 625$ ($a=3$) |
| **`B_x == 1 (mod 5)`** | `781` | `20.49%` | **`2/1` [KILL]** | `1/1` [SURV] | `1/1` [SURV] | **`16/5` [KILL]** | $x = 1$ ($a=2$) |
| **`B_x == 2 (mod 5)`** | `781` | `19.85%` | **`36/11` [KILL]** | `3/2` [SURV] | **`2/1` [KILL]** | `1/1` [SURV] | 11-cycle ($\mu^* = 3.273$) |
| **`B_x == 3 (mod 5)`** | `781` | `21.77%` | **`29/12` [KILL]** | **`8/3` [KILL]** | **`17/7` [KILL]** | `2/1` [SURV] | 12-cycle ($\mu^* = 2.417$) |
| `B_x == 4 (mod 5)` | `781` | `17.93%` | `1/1` [SURV] | **`2/1` [KILL]** | **`16/5` [KILL]** | `2/1` [SURV] | $x = -1 \equiv 780$ ($a=1$) |
| **`7 \| B_x`** ($Z_7$) | `137,257` | `14.29%` | **`5/2` [KILL]** | **`23/7` [KILL]** | **`177/53` [KILL]** | **`3/1` [KILL]** | 2-cycle ($\mu^* = 2.500$) |
| **`6 \| B_x`** | `39` | `10.26%` | **`3/1` [KILL]** | **`6/1` [KILL]** | **`10/3` [KILL]** | **`5/1` [KILL]** | $x = 1/5 \equiv 8$ ($a=3$) |
| **`10 \| B_x`** | `2,343` | `6.66%` | **`3/1` [KILL]** | **`6/1` [KILL]** | **`4/1` [KILL]** | **`6/1` [KILL]** | $x = 1/5 \equiv 1406$ ($a=3$) |
| **`14 \| B_x`** (`a` parity) | `137,257` | `4.76%` | **`39/7` [KILL]** | **`51/8` [KILL]** | **`148/23` [KILL]** | — | 7-cycle ($\mu^* = 5.571$) |
| **`15 \| B_x`** | `10,153` | `6.15%` | **`3/1` [KILL]** | **`6/1` [KILL]** | **`23/5` [KILL]** | **`3/1` [KILL]** | $x = 1/5 \equiv 6092$ ($a=3$) |
| **`30 \| B_x`** | `30,459` | `2.05%` | **`3/1` [KILL]** | **`6/1` [KILL]** | **`10/1` [KILL]** | **`33/2` [KILL]** | $x = 1/5 \equiv 6092$ ($a=3$) |

**Complete Mod-`7` Residue Classification for `3x+1` (`[P]` + `[C]`):** **`5/7` of all Bell mod-7 residue classes are unconditionally killed**: `c = 0` (`5/2`), `c = 2` (`14/5`), `c = 3` (`3/1`, pinned by $1/5 \equiv 54{,}903 \pmod{137{,}257}$!), `c = 4` (`13/4`), `c = 5` (`11/4`). The ONLY two survivors are `c = 6` ($\mu^* = 1/1$, pinned by $x = -1 \equiv 137{,}256$) and `c = 1` ($\mu^* = 3/2$, pinned by the exact negative $2$-cycle $\{-7, -5\} \equiv \{137{,}250, 137{,}252\}$)!

**Why $1/5$ pins `3|B, 5|B, 6|B, 10|B, 15|B, 30|B` simultaneously (`[P]`):** The fixed point of $(3x+1)/2^3 = x$ is $x = 1/5$. By Theorem 1A(2), $1/5 \equiv 5^4 = 625 \pmod{781}$ automatically lies in $Z_5$; simultaneously $1/5 \equiv 2 \pmod 3 \in Z_2$ and $1/5 \equiv 8 \pmod{13} \in Z_3$, so $x = 1/5$ is a simultaneous zero of $B_x \bmod 30$!

---

## 2. Pillar 2 — Integer Partition Congruences (`p(x_t) mod m`), Ramanujan Markov Law, & Hecke-Residual Test

We compute exact $p(n) \bmod 2310$ ($2 \cdot 3 \cdot 5 \cdot 7 \cdot 11$) for all $0 \le n \le 675{,}005$ via Euler's pentagonal number theorem (`p2_partitions.c`, `0.54 s`, `1.35 MB` RAM). Verification passes `16/16` exact partition spot checks plus $p(1000) \bmod 2310 = 941$, and `0` errors across all `135,001` Ramanujan mod-5, `96,429` mod-7, and `61,364` mod-11 checks (`[C]`).

### 2.1 Exact Densities & Longest Confined `3x+1` Chains on Odd $x \in [3, 200{,}000]$ (`[C]`)

| Partition Set $S$ | Odd Count in `[3, 200000]` | Exact Density | Max Chain Length | Start $x_0$ | Exit State (Ceil Hits $> 675{,}005$) |
|---|---:|---:|---:|---:|---|
| `5 \| p(x)` (all) | `36,309` | `0.36309` | `13` | `64,425` | `391,837` (`693`) |
| `x == 4 (mod 5)` (Ramanujan only) | `20,000` | `0.20000` | `12` | `59,919` | `15,187` (`627`) |
| `5 \| p(x)` & `x != 4 (mod 5)` | `16,309` | `0.16309` | `7` | `170,961` | `45,643` (`5`) |
| `7 \| p(x)` (all) | `27,330` | `0.27330` | `7` | `43,229` | `46,169` (`8`) |
| `11 \| p(x)` (all) | `17,391` | `0.17391` | `7` | `22,629` | `3,023` (`0`) |
| `35 \| p(x)` | `10,256` | `0.10256` | `5` | `5,865` | `11,137` (`2`) |
| `p(x)` Even (`2 \| p(x)`) | `50,048` | `0.50049` | `17` | `110,657` | `209` (`217`) |
| `p(x)` Odd (`2 nmid p(x)`) | `49,951` | `0.49951` | `18` | `134,663` | `194,363` (`201`) |
| `3 \| p(x)` | `33,569` | `0.33569` | `11` | `83,957` | `7,093` (`29`) |

### Theorem 2A (Ramanujan Congruence-Class Automata Trichotomy) `[P]` + `[C]`

Restricting `3x + 1` to the three exact Ramanujan arithmetic progressions ($p(5k+4) \equiv 0 \bmod 5$, $p(7k+5) \equiv 0 \bmod 7$, $p(11k+6) \equiv 0 \bmod 11$):
1. **`x == 4 (mod 5)` (SURVIVES, $\mu^* = 1/1$):** $3(4) + 1 \equiv 3 \equiv 2 \cdot 4 \pmod 5$ gives an exact $a_t = 1$ self-loop. Every $x_0 = 5 \cdot 2^m - 1$ generates $m - 1$ consecutive $a_t = 1$ steps inside $4 \pmod 5$. Gate-0: killed on `3x - 1` ($\mu^* = 2/1$) and `3x + 5` ($\mu^* = 3/1$); survives on `5x + 1` ($\mu^* = 2/1 < \log_2 5$).
2. **`x == 5 (mod 7)` (1-STEP DAG KILL, $L_{\max} = 0$):** $3(5) + 1 = 16 \equiv 2 \pmod 7$, and $\langle 2 \rangle = \{1, 2, 4\} \subset (\mathbb{Z}/7\mathbb{Z})^\times$ is disjoint from $5 \in \{3, 5, 6\}$. Hence **zero `3x + 1` edges exist inside $5 \pmod 7$**: no two consecutive Syracuse states can both lie in Ramanujan's mod-$7$ class! (Same 1-step kill on `3x - 1`, since $3(5) - 1 \equiv 0 \pmod 7$; on `3x + 5`, $\mu^* = 2/1$; on `5x + 1`, $\mu^* = 3/1$.)
3. **`x == 6 (mod 11)` (UNCONDITIONAL KILL, $\mu^* = 4/1$):** $3(6) + 1 = 19 \equiv 8 \pmod{11}$, and $2^a \cdot 6 \equiv 8 \pmod{11} \iff a \equiv 4 \pmod{10}$, forcing **$a_t \ge 4$ at every step** ($x_{t+1} \le (3x_t + 1)/16 < x_t/5$, zero nontrivial cycles and zero divergent orbits, $X_0 = 1$). Gate-0: **survives on `3x + 5`** ($3(6) + 5 = 23 \equiv 1 \equiv 2 \cdot 6 \pmod{11} \implies \mu^* = 1/1$)!

---

### Theorem 2B (Exact Analytic Ramanujan Markov Law & Zero Non-Ramanujan Hecke Residual) `[P]` + `[C]`

Let $q \in \{5, 7, 11\}$, $L = \operatorname{ord}_q(2)$ ($4, 3, 10$), and $A, D$ odd with $q \nmid A$. Under $2$-adic Haar measure $\mathbb{P}(a_t = a) = 2^{-a}$, the Syracuse transition matrix $P_q^{(A,D)}$ on $\mathbb{Z}/q\mathbb{Z}$ has exact entries:
$$P_q(u, v) = \begin{cases} 1 & \text{if } Au + D \equiv 0 \text{ and } v = 0, \\ \dfrac{2^{L - a}}{2^L - 1} & \text{if } Au + D \not\equiv 0 \text{ and } (Au + D) 2^{-a} \equiv v \pmod q \ (1 \le a \le L), \\ 0 & \text{otherwise.} \end{cases}$$
1. **(Exact Doubly Stochastic Law):** Every row and every column of $P_q^{(A,D)}$ sums to $1$ whenever $q \nmid A$ (uniform stationary law $\nu_q(u) = 1/q$).
2. **(Closed-Form Autocorrelation Under Ideal IID Residual $\alpha_q$):** Under the null model $\mathbb{P}(q \mid p(x) \mid x \equiv u \bmod q) = f(u)$ with $f(r_q) = 1$ and $f(u) = \alpha_q$ ($u \neq r_q$), writing $\pi_q = (1 + (q-1)\alpha_q)/q$:
   $$\rho_k^{(H_0)}(q; A, D) = \frac{(1 - \alpha_q)^2}{q\,\pi_q(1 - \pi_q)} \left((P_q^k)_{r_q, r_q} - \frac{1}{q}\right).$$
   At ideal $\alpha_q = 1/q$, this gives exact rational predictions:
   - **`q = 5`:** $\rho_1(\text{3x+1}) = \mathbf{+\frac{5}{27}} \approx +0.185185$ (from $(P_5)_{4,4} = 8/15$); $\rho_1(\text{3x-1}) = \mathbf{+\frac{1}{27}} \approx +0.037037$ ($5\times$ smaller, from $4/15$); $\rho_1(\text{5x+1}) = \mathbf{0}$ (since $5u + 1 \equiv 1 \pmod 5$ decouples $x_1 \bmod 5$ from $x_0 \bmod 5$).
   - **`q = 7`:** $\rho_1(\text{3x+1}) = \rho_1(\text{3x-1}) = \mathbf{-\frac{1}{13}} \approx -0.076923$ (from $(P_7)_{5,5} = 0$!); $\rho_1(\text{5x+1}) = \mathbf{0}$ (from $(P_7)_{5,5} = 1/7$).
3. **(Atkin–Ono–Radu Quadratic-Residue Marginal Refinement `[C]` + `[R: Ono 2000; Ahlgren–Boylan 2003]`):** Measuring empirical class densities $\hat{\alpha}_q(u)$ on odd $n \in [3, 200{,}000]$ reveals a sharp $+12\sigma$ modular-form elevation specifically at $q = 7$ on the **quadratic-residue coset** $\left(\frac{24n - 1}{7}\right) = +1$, i.e. $n \equiv 1, 3, 4 \pmod 7$:
   - `1, 3, 4 mod 7` ($\left(\frac{24n-1}{7}\right) = +1$): **`0.1630, 0.1574, 0.1555`** (mean `15.86%`),
   - `0, 2, 6 mod 7` ($\left(\frac{24n-1}{7}\right) = -1$): **`0.1458, 0.1423, 0.1490`** (mean `14.57%`, vs $1/7 = 14.29\%$).

#### Zero-Censoring Comparison of Analytic Predictions vs Observed Correlations (`p2_partitions.c`, `[C]`)

All pairs `(x_0, x_1, x_2)` are 100% in-bounds (`N = 99,999` odd starts in `[3, 200000]` for `3x ± 1`; `N = 35,999` in `[3, 72000]` for `5x + 1`; zero censoring bias). Column `rho1_str` uses the exact residue-stratified vector $f(u) = \hat{\alpha}_q(u)$:

| Map | $q$ | $\rho_1^{\text{ideal}}$ | $\rho_1^{\text{strat}}$ | $\rho_1^{\text{obs}}$ | $z_1$ | $\rho_2^{\text{strat}}$ | $\rho_2^{\text{obs}}$ | $z_2$ | Non-Ram $\hat{\rho}_1$ | $z_{\text{nonRam}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`3x+1`** | `5` | `+0.185185` | `+0.183608` | **`+0.181359`** | `-0.74` | `+0.070949` | **`+0.070835`** | `-0.04` | `-0.002742` | `-0.73` |
| **`3x+1`** | `7` | `-0.076923` | `-0.068204` | **`-0.068373`** | **`-0.05`** | `-0.032251` | **`-0.031850`** | `+0.13` | `+0.003153` | `+0.84` |
| **`3x+1`** | `11` | `-0.014849` | `-0.014480` | **`-0.016467`** | `-0.63` | `+0.028287` | **`+0.028638`** | `+0.11` | `-0.002763` | `-0.79` |
| **`3x-1`** | `5` | `+0.037037` | `+0.033020` | **`+0.032391`** | `-0.20` | `+0.090146` | **`+0.091789`** | `+0.52` | `+0.000702` | `+0.18` |
| **`3x-1`** | `7` | `-0.076923` | `-0.080783` | **`-0.081240`** | **`-0.15`** | `+0.073290` | **`+0.075320`** | `+0.65` | `+0.003328` | `+0.89` |
| **`3x-1`** | `11` | `-0.047107` | `-0.046794` | **`-0.044898`** | `+0.60` | `-0.017868` | **`-0.021661`** | `-1.20` | `+0.000092` | `+0.03` |
| **`5x+1`** | `5` | `0.000000` | `0.000000` | `+0.007887` | `+1.50` | `0.000000` | `+0.004692` | `+0.89` | `+0.007165` | `+1.04` |
| **`5x+1`** | `7` | `0.000000` | `+0.000652` | `+0.008949` | `+1.57` | `+0.106699` | `+0.116685` | `+1.92` | `-0.000426` | `-0.07` |
| **`5x+1`** | `11` | `-0.043523` | `-0.042556` | `-0.036717` | `+1.11` | `-0.025963` | `-0.027225` | `-0.24` | `+0.007100` | `+1.22` |

#### Stratified Cell-by-Cell Non-Ramanujan Scan & Subbarao `p(x) mod 2, 3` Holdout (`[C]`)

- **Full `89`-Cell Non-Ramanujan Scan (`3x + 1`, all $(u, v)$ with $u, v \neq r_q$ and $n \ge 30$):**
  - `q = 5`: `10` cells, $\max|z| = 2.33$, $\sum z^2 = 14.55$ ($\text{df} = 10$).
  - `q = 7`: `13` cells, $\max|z| = 2.13$, $\sum z^2 = 15.44$ ($\text{df} = 13$).
  - `q = 11`: `66` cells, $\max|z| = 2.34$, $\sum z^2 = 59.47$ ($\text{df} = 66$).
  - **Combined:** **$\sum z^2 = 89.46$ on `89` degrees of freedom (`ratio = 1.0052`)** — zero detectable non-Ramanujan Hecke residual!
- **Subbarao `p(x) mod 2` and `p(x) mod 3`:**
  - On `[3, 200000]`, `2 | p(x)` gave a borderline `+0.00743` (`z = +2.35`), which **flipped sign** on the disjoint holdout `[200001, 450000]` (`n = 125,000`: $\hat{\rho}_1 = -0.00552$, `z = -1.95`), yielding combined `[3, 450000]` ($N = 224{,}999$) **$\hat{\rho}_1 = +0.00023$ (`z = +0.11`)**.
  - On `[3, 200000]`, `3 | p(x)` gave `+0.00659` (`z = +2.08`), dropping to **`+0.00281` (`z = +0.99`)** on disjoint holdout `[200001, 450000]` (and `+0.00008, z = +0.02` on `[300001, 450000]`).
  - Gate-0 `3x-1` and `5x+1` likewise show pure zero correlation on both `2 | p(x)` (`|z| <= 0.81`) and `3 | p(x)` (`|z| <= 0.82`), across all $a_t \in \{1, 2, 3, 4\}$.

**Verdict for Pillar 2 (`[P]` + `[C]`):** **100% of the observed autocorrelation of $p(x_t) \bmod q$ along Collatz orbits is explained by the elementary mod-$q$ Syracuse Markov chain acting on Ramanujan's congruence classes (plus the static marginal Atkin–Ono QR density at $q = 7$). Beyond those arithmetic progressions, half-integral-weight modular-form coefficients decouple completely to Haar noise.**

---

## 3. Pillar 3 — Exact Kummer–Lucas Combinatorial Sequence Rigidity

### Theorem 3A (Complete Classification of Factorials `{n! ± 1}` & Primorials `{p_n# ± 1}`) `[P]` + `[C]`

1. **Factorials $F^\pm = \{n! \pm 1 : n \ge 2\}$:**
   For every $n \ge 4$, $8 \mid 4! \mid n!$, hence:
   - $v_2(3(n! + 1) + 1) = v_2(3 n! + 4) = \mathbf{2} \implies T(n! + 1) = \frac{3}{4} n! + 1$, strictly between $(n-1)! + 1$ and $n! - 1$;
   - $v_2(3(n! - 1) + 1) = v_2(3 n! - 2) = \mathbf{1} \implies T(n! - 1) = \frac{3}{2} n! - 1$, strictly between $n! + 1$ and $(n+1)! - 1$.
   Checking $n \in \{2, 3\}$ directly proves that **over all $\infty$ elements of $\{n! \pm 1\}$, the ONLY `3x + 1` transitions are**:
   $$2! - 1\ (1) \xrightarrow{a=2} 2! - 1\ (1), \qquad 2! + 1\ (3) \xrightarrow{a=1} 3! - 1\ (5), \qquad 3! - 1\ (5) \xrightarrow{a=4} 2! - 1\ (1).$$
   In particular, $\{n! + 1\}$ has **ZERO** transitions; $\{n! - 1\}$ and $\{n! \pm 1\}$ contain **zero nontrivial cycles and zero divergent orbits** (longest confined chain above $1$ has length $2$).
   - **Gate-0 Controls (`[P]` + `[C]`):** For `3x - 1`, the exact same $n \ge 4$ $2$-adic lock leaves only $n \le 3$, where **`{5, 7} = {3! - 1, 3! + 1}`** is a complete nontrivial cycle inside `{n! ± 1}`! For `5x + 1`, **`{1, 3} = {2! - 1, 2! + 1}`** is a complete nontrivial cycle inside `{n! ± 1}`!

2. **Primorials $P^\pm = \{p_n\# \pm 1 : n \ge 1\}$:**
   Because $v_2(p_n\#) = 1$ identically ($p_n\# \equiv 2 \pmod 4$) for every $n \ge 1$:
   - $v_2(3(p_n\# + 1) + 1) = v_2(3 p_n\# + 4) = \mathbf{1} \implies T(p_n\# + 1) = \frac{3}{2} p_n\# + 2$. Since $p_{n+1} \ge 5$ for $n \ge 2$, $p_n\# + 1 < \frac{3}{2} p_n\# + 2 < 5 p_n\# - 1 \le p_{n+1}\# - 1$, so **$p_n\# + 1$ has ZERO transitions into $P^\pm$ for all $n \ge 2$** (only $n = 1$: $3 \to 5$).
   - $v_2(3(p_n\# - 1) + 1) = v_2(3 p_n\# - 2) \ge \mathbf{2} \implies T(p_n\# - 1) \le (3 p_n\# - 2)/4 < p_n\# - 1$ for all $n \ge 2$.
   Hence for all $n \ge 2$, every transition inside $P^\pm$ **strictly decreases $n$** (a strictly decreasing DAG!), proving **zero nontrivial cycles and zero divergent orbits unconditionally**! Exhaustive search through $n \le 250$ (`p3_combinatorial_rigidity.py`) finds only `1->1, 3->5, 5->1` for `3x+1`, while Gate-0 `{5, 7} = {p_2# ± 1}` (`3x-1`) and `{1, 3} = {p_1# ± 1}` (`5x+1`) live 100% inside $P^\pm$. $\blacksquare$

---

### Theorem 3B (Exact $2$-Adic Double-Factorial Convergence & Complete Classification of Odd Catalan Numbers) `[P]` + `[C]`

Let $C_n = \frac{1}{n+1}\binom{2n}{n}$ be the $n$-th Catalan number and $D_m = (2^m - 1)!! = \prod_{1 \le r < 2^m,\ r\text{ odd}} r$.
1. **(Kummer Parity):** $v_2(C_n) = s_2(n) - v_2(n+1) \ge 0$, with $C_n$ odd iff $n = 2^k - 1$ ($k \ge 0$).
2. **(Exact Odd-Integer Double-Factorial Identity & $2$-Adic Convergence):** For every $k \ge 1$,
   $$C_{2^k - 1} = \frac{D_{k+1}}{(2^{k+1} - 1)\prod_{j=1}^{k} D_j}.$$
   By Gauss's generalization of Wilson's theorem, $D_m \equiv 1 \pmod{2^s}$ for every $m \ge s \ge 3$. Consequently, **$C_{2^k - 1} \bmod 2^s$ is strictly constant for all $k \ge s - 1$**, converging $2$-adically to
   $$\lim_{k \to \infty} C_{2^k - 1} = -\left(\prod_{j=1}^\infty (2^j - 1)!!\right)^{-1} \in \mathbb{Z}_2^\times.$$
   Evaluating at $s = 4, 6, 16$:
   - **$C_{2^k - 1} \equiv 13 \pmod{16}$ for ALL $k \ge 3$** (and $\equiv 29 \pmod{64}$ for all $k \ge 5$; $\equiv 57{,}053 \pmod{2^{16}}$ for all $k \ge 15$);
   - **$v_2(3 C_{2^k - 1} + 1) = 3$ identically for ALL $k \ge 3$** (since $3 \cdot 13 + 1 = 40 \equiv 8 \pmod{16}$);
   - **$v_2(3 C_{2^k - 1} - 1) = 1$** and **$v_2(5 C_{2^k - 1} + 1) = 1$** identically for **ALL $k \ge 1$** (since $C_{2^k - 1} \equiv 1 \pmod 4$ for all $k \ge 1$).
3. **(Complete Unconditional Classification Across All Four Maps):** Since $C_{n+1}/C_n = (4n+2)/(n+2) \ge 2$ for all $n \ge 1$, we have $C_{2^k - 1} / C_{2^{k-1} - 1} \ge 2^{2^{k-1}} \ge 16$ for all $k \ge 3$. Thus $T(C_{2^k-1}) = (3 C_{2^k-1} + 1)/8$ satisfies $C_{2^{k-1}-1} < T(C_{2^k-1}) < C_{2^k-1}$ for every $k \ge 3$. Checking $k = 1, 2$ ($C_1 = 1, C_3 = 5$) yields the **complete transition list over ALL $\infty$ odd Catalan numbers**:
   - **`3x + 1`:** ONLY $C_1(1) \xrightarrow{a=2} C_1(1)$ and $C_3(5) \xrightarrow{a=4} C_1(1)$ (**zero nontrivial cycles, zero divergent orbits**);
   - **`3x - 1`:** ONLY $C_1(1) \xrightarrow{a=1} C_1(1)$;
   - **`5x + 1`:** **ZERO** transitions in the entire infinite set;
   - **`3x + 5`:** ONLY the two fixed points $C_1(1) \xrightarrow{a=3} C_1(1)$ and $C_3(5) \xrightarrow{a=2} C_3(5)$ (since $v_2(3 \cdot 13 + 5) = v_2(44) = 2$ identically for all $k \ge 3$).
4. **(Erdős Base-3 Coprimality Bridge):** Since $3 \nmid 2^k = (2^k - 1) + 1$, Kummer's theorem at $p = 3$ gives $v_3(C_{2^k-1}) = v_3\binom{2(2^k-1)}{2^k-1}$, which vanishes **if and only if $(2^k - 1)_3 \in \{0, 1\}_3^*$** (no base-$3$ digit `2`). Because every Collatz image $x_t$ ($t \ge 1$) satisfies $3 \nmid x_t$, an odd Catalan number $C_{2^k-1}$ can appear at $t \ge 1$ only when $(2^k - 1)_3 \in \{0, 1\}_3^*$. Exact base-$3$ check for all $1 \le k \le 10{,}000$ (`p3_combinatorial_rigidity.py`) finds **only $k \in \{1, 2, 5, 8\}$** ($C_1 = 1, C_3 = 5, C_{31}, C_{255}$).

*Proof of (2).* Using $(2n)! = 2^n n! (2n - 1)!!$ at $n = 2^k - 1$ gives $C_n = \frac{2^{2^k - 1}(2^{k+1}-3)!!}{(2^k)!}$. Inductively $(2^k)! = 2^{2^{k-1}} (2^{k-1})! D_k = 2^{2^k - 1} \prod_{j=1}^k D_j$; the powers of $2$ cancel identically, leaving $C_{2^k - 1} = \frac{D_{k+1}}{(2^{k+1} - 1)\prod_{j=1}^k D_j}$. For $s \ge 3$, $(\mathbb{Z}/2^s\mathbb{Z})^\times \cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2^{s-2}\mathbb{Z}$ has three elements of order $2$ ($-1, 2^{s-1}\pm 1$) whose product is $(-1)(2^{2s-2}-1) \equiv +1 \pmod{2^s}$, so $D_s \equiv 1 \pmod{2^s}$ and hence $D_m \equiv D_s^{2^{m-s}} \equiv 1 \pmod{2^s}$ for all $m \ge s$. For $k \ge s - 1$, $k + 1 \ge s$ gives $D_{k+1} \equiv 1$, $2^{k+1} - 1 \equiv -1$, and $\prod_{j=1}^k D_j \equiv \prod_{j=1}^{s-1} D_j \pmod{2^s}$. At $s = 4$: $D_1 D_2 D_3 = 1 \cdot 3 \cdot 105 \equiv 11 \pmod{16}$, so $C_{2^k-1} \equiv (-11)^{-1} \equiv 5^{-1} \equiv 13 \pmod{16}$ for all $k \ge 3$. $\blacksquare$

Verified identically in `p3_combinatorial_rigidity.py` for all $1 \le k \le 20$ modulo $2^{16}$ (and exact bigints $k \le 10$):

| $k$ | $n = 2^k - 1$ | $v_3(C_n)$ | $C_n \bmod 64$ | $C_n \bmod 2^{16}$ | $v_2(3C_n+1)$ | $v_2(3C_n-1)$ | $v_2(5C_n+1)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `1` | `1` | `0` | `1` | `1` | `2` | `1` | `1` |
| `2` | `3` | `0` | `5` | `5` | `4` | `1` | `1` |
| `3` | `7` | `1` | `45` | `429` | `3` | `1` | `1` |
| `4` | `15` | `2` | `61` | `61,053` | `3` | `1` | `1` |
| `5` | `31` | `0` | `29` | `26,141` | `3` | `1` | `1` |
| `6..7` | `63, 127` | `1, 3` | `29` | `36189, 48093` | `3` | `1` | `1` |
| `8` | `255` | `0` | `29` | `39,133` | `3` | `1` | `1` |
| `9..14` | `511..16383` | `3..2` | `29` | `21213..24285` | `3` | `1` | `1` |
| **`15..20`** | **`32767..1048575`** | **`9..5`** | **`29`** | **`57,053` (const!)** | **`3`** | **`1`** | **`1`** |

---

### Theorem 3C (Central Binomials, Odd Bell Values, & Gapless Partition Values) `[P]` + `[C]`

1. **Central Binomials $\{\binom{2n}{n} \pm 1 : n \ge 1\}$ (`[P]` + `[C]`):** Since $\binom{2n+2}{n+1}/\binom{2n}{n} = 4 - \frac{2}{n+1} \ge 3$ for all $n \ge 1$, every $n \ge 2$ satisfies $\binom{2n+2}{n+1} - 1 > \frac{3}{2}(\binom{2n}{n}+1) + \frac{1}{2}$, killing all upward transitions ($m > n$) and same-$n$ swaps. Thus every `3x + 1` transition for $n \ge 2$ strictly decreases $n$ (**zero nontrivial cycles and zero divergent orbits unconditionally**). Moreover, by Kummer's theorem $v_2\binom{2n}{n} = s_2(n)$, so whenever $s_2(n) \ge 3$, $v_2(3(\binom{2n}{n}+1)+1) = 2$ and $v_2(3(\binom{2n}{n}-1)+1) = 1$, killing downward hits too! Exhaustive search ($n \le 600$) finds ONLY `4` `3x+1` hits (`1->1, 3->5, 5->1`, and $\binom{6}{3}+1 = 21 \xrightarrow{a=6} 1$), while Gate-0 `{5, 7}` (`3x-1`) and `{1, 3}` (`5x+1`) live 100% inside $\{\binom{2n}{n} \pm 1\}$.
2. **Odd Bell Values $\{B_n : B_n \text{ odd}\}$ (`[P]` + `[C]`):** For every $n \ge 2$, any partition of $\{1, \dots, n\}$ maps injectively into two disjoint classes of partitions of $\{1, \dots, n+1\}$ (put $n+1$ in a singleton block, OR insert $n+1$ into the block of `1`), and $\{\{1\}, \{2, n+1\}, \{3\}, \dots, \{n\}\}$ lies in neither image; hence **$B_{n+1} \ge 2 B_n + 1 > \frac{3 B_n + 1}{2}$ for all $n \ge 2$**. Zero upward transitions exist, so every transition above $1$ strictly decreases $n$: **zero nontrivial cycles and zero divergent orbits unconditionally** (even on `3x - 1` and `5x + 1`!). Exhaustive search ($n \le 200$) finds only `1->1, 5->1` (`3x+1`).
3. **Partition Values $\{p(n) : p(n) \text{ odd}\}$ (`[C]` + `[H]`):** By Hardy–Ramanujan, $p(n+1)/p(n) \sim 1 + \pi/\sqrt{6n} \to 1$, so **no growth gap exists**. Exhaustive exact search through $n = 2{,}000$ ($1{,}012$ odd values up to $p(2000) \approx 4.72 \times 10^{45}$) yields:
   - **`3x + 1`:** `4` hits — `p(1)=1 -> 1`, `p(3)=3 -> p(4)=5`, `p(4)=5 -> 1`, `p(5)=7 -> p(6)=11`;
   - **`3x - 1`:** `7` hits — including the complete cycle **`{5, 7} = {p(4), p(5)}`** and **`p(14) = 135 ->[a=2] p(13) = 101`**;
   - **`3x + 5`:** `5` hits — including fixed point `p(4) = 5`, **`p(13) = 101 ->[a=2] p(12) = 77`**, and **`p(17) = 297 ->[a=7] p(5) = 7`**;
   - **`5x + 1`:** `3` hits — including the complete cycle **`{1, 3} = {p(1), p(3)}`** and `p(6)=11 ->[a=3] p(5)=7`.
   Although `{p(n)}` defeats any 1-step growth-gap proof, its Hardy–Ramanujan local density $\sim \frac{\sqrt{6n}}{\pi p(n)}$ gives expected total hits for $n > 2{,}000$ of only $\sim 2.6 \times 10^{-43}$ (`[H]`).

---

## 4. Pillar 4 — Complete 100%-Coverage `404`-Cycle Audit (`5,943` Odd Nodes)

Enumerating all primitive positive odd cycles of $T_{3,d}$ for $|d| \le 299$, $\gcd(d, 6) = 1$, $x_{\min} \le 200{,}000$ (`p4_404_cycles_audit.c`) recovers the exact benchmark **`404` nontrivial cycles ($K \ge 2$)**, `8` fixed points ($K = 1$), **`5,943` odd cycle nodes**, and global maximum $x_{\max} = 2{,}277{,}097$. Computing $p(n) \bmod 2310$ through $2{,}277{,}097$ achieves **100.0% coverage (`5,943/5,943` nodes, `404/404` cycles)**:

| Property / Set | Cycle Nodes Hit (`/5,943`) | Node % | Pure Cycles (`/404`) | Split (`d≡1` / `d≡2 mod 3`) | Representative Pure-Cycle Witnesses |
|---|---:|---:|---:|---|---|
| **`B_x` odd (`2 nmid B`)** | `3,212` | `54.05%` | **`21`** | `4` / `17` | `d=+55:{7,19}`, `d=+145:{1,37}`, `d=+229:{37,85,121}`, `d=-139(K=7)` |
| **`B_x` even (`2 \| B`)** | `2,731` | `45.95%` | **`8`** | `8` / `0` | `d=-17(K=4,min=65)`, `d=+7:{5,11}`, `d=+73(K=4)` |
| **`3 \| B_x`** | `1,811` | `30.47%` | **`1`** | `1` / `0` | **`d=+247: {11, 35}`** ($a = 3, 5$; mean $4.0$, legal since $x < 247$) |
| **`5 \| B_x`** | `1,206` | `20.29%` | **`1`** | `1` / `0` | **`d=+247: {11, 35}`** (simultaneously pure `15 \| B_x`!) |
| **`7 \| B_x`** | `777` | `13.07%` | `0` | `0` / `0` | NONE |
| **`p(x)` odd (`2 nmid p`)** | `3,183` | `53.56%` | **`17`** | `9` / `8` | `d=-1:{5,7}`, `d=+5:{23,37,29}`, `d=+11:{1,7}`, `d=+35(K=4)` |
| **`p(x)` even (`2 \| p`)** | `2,760` | `46.44%` | **`1`** | `0` / `1` | `d=+119: {11, 19}` |
| **`3 \| p(x)`** | `1,868` | `31.43%` | `0` | `0` / `0` | NONE |
| **`5 \| p(x)`** | `2,209` | `37.17%` | **`6`** | `3` / `3` | **`d=-139(K=7:{2059..22009})` [all `4 mod 5`!]**, `d=+101:{19,79,169}`, `d=-11:{19,23,29}` |
| **`7 \| p(x)`** | `1,585` | `26.67%` | **`5`** | `3` / `2` | `d=+7:{5,11}`, `d=+23:{5,19}`, `d=+37:{19,47,89}`, `d=+119:{11,19}` |
| **`11 \| p(x)`** | `1,169` | `19.67%` | `0` | `0` / `0` | NONE |
| **`35 \| p(x)`** | `571` | `9.61%` | `0` | `0` / `0` | NONE |
| **`{p(n)}`** | `139` | `2.34%` | **`5`** | `1` / `4` | `d=-1:{5,7}`, `d=+7:{5,11}`, `d=+11:{1,7}`, `d=+17:{1,5}`, `d=+23:{7,11}` |
| **`{n! ± 1}`** | `170` | `2.86%` | **`4`** | `1` / `3` | `d=-1:{5,7}`, `d=+11:{1,7}`, `d=+17:{1,5}`, **`d=+43:{1,23,7}`** |
| **`{p_n# ± 1}`** | `158` | `2.66%` | **`3`** | `0` / `3` | `d=-1:{5,7}`, `d=+11:{1,7}`, `d=+17:{1,5}` |
| **`{\binom{2n}{n} ± 1}`** | `161` | `2.71%` | **`5`** | `1` / `4` | `d=-1:{5,7}`, `d=+11:{1,7}`, `d=+17:{1,5}`, `d=+23:{5,19}`, `d=+55:{7,19}` |
| **`{C_n}` & `{B_n}`** | `53` / `71` | `0.89%` / `1.19%` | **`1`** | `0` / `1` | `d=+17: {1, 5}` (both `{C_1, C_3}` and `{B_1, B_3}`) |

**Two Forensic Highlights (`[P]` + `[C]`):**
1. **`27.47σ` Bell-Parity Branch Split Confirmed:** On `d ≡ 1 (mod 3)`, `B_x` odd = **`841/2,521` (`33.36%`)**; on `d ≡ 2 (mod 3)`, `B_x` odd = **`2,371/3,422` (`69.29%`)** ($z = +27.47$), quantitatively confirming Theorem 1B (since $\bar{a}_t \approx \log_2 3 \implies \mathbb{P}(a_t\text{ odd}) \approx 2/3$). Furthermore, **all `4/4`** pure `B_x` odd cycles with $d \equiv 1 \pmod 3$ satisfy the Theorem 1B ceiling $x_{\max} < d$ (`19 < 55`, `37 < 145`, `121 < 229`, `67 < 247`).
2. **Small-$x$ Deconfounding of `p(x)` Parity:** While `p(x)` odd is `53.56%` overall, for $x \le 10$ it is **`74/74 = 100.00%`** (all of $p(1)=1, p(3)=3, p(5)=7, p(7)=15$ are odd), and for $x \le 100$ it is `518/743 = 69.72%`. For **$x > 100$**, it collapses to **`2,665/5,200 = 51.25%` (`z = +1.80`)** — statistically indistinguishable from `50%` Subbarao parity!
3. **`5x + 1` Primitive Cycles (`3` cycles, `8` nodes):** `{1, 3}` is pure $B_x$ odd, pure $p(x)$ odd, and lies in `{n! ± 1}`, `{p_n# ± 1}`, `{\binom{2n}{n} ± 1}`, and `{p(n)}`; `{13, 33, 83}` is pure $p(x)$ odd (`p = 101, 10143, 19867779` all odd) and mixed on Bell; `{17, 43, 27}` is mixed on both Bell and $p(x)$ parity.

---

## 5. Pillar 5 — Honest Barrier & Global Obstruction Synthesis

Continent `256` draws a razor-sharp demarcation between **unconditionally sealed combinatorial/periodic domains** and **provably unsealed Haar-mixing / $-1$-pinned domains** under `3x + 1`:

| Domain Class | Status under `3x + 1` | Proof / Obstruction Mechanism |
|---|---|---|
| `B_x` odd (`66.7%`), `3\|B_x` (`30.8%`), `B_x ≡ 2 (3)` (`23.1%`), `5\|B_x` (`20.0%`), `B_x ≡ 1,2,3 (5)`, `7\|B_x` (`14.3%`), `B_x ≡ 2,3,4,5 (7)`, `6,10,14,15,30\|B_x`, Ramanujan `5 mod 7` & `6 mod 11` | **UNCONDITIONALLY KILLED (`[P]` + `[C]`)** | Exact Touchard/Ramanujan Karp-mean automata ($\mu^* \ge 2 > \log_2 3$ or 1-step DAG; $X_0 = 1$, zero finite checks) |
| `{n! ± 1}`, `{p_n# ± 1}`, `{C_{2^k-1}}`, `{\binom{2n}{n} ± 1}`, `{B_n}` | **UNCONDITIONALLY KILLED (`[P]` + `[C]`)** | Superexponential growth gaps + exact $2$-adic valuations ($v_2(3 C_{2^k-1}+1) = 3$, $v_2(3(n!+1)+1) = 2$, $v_2(3(p_n\#+1)+1) = 1$) |
| **`{p(n)}`** (partition values) | **OPEN / NO GROWTH GAP (`[C]` + `[H]`)** | $p(n+1)/p(n) \to 1$ breaks growth-gap proofs; exhaustive check to $n = 2{,}000$ ($4.7 \times 10^{45}$) yields `0` nontrivial cycles and tail expectation $\sim 2.6 \times 10^{-43}$ |
| **`2 \| B_x` (`33.3%`), `B_x ≡ 1 (3)`, `B_x ≡ 4 (5)`, `B_x ≡ 6 (7)`, Ramanujan `5 \| p(x)` (`4 mod 5`), and their intersection `(2\|B_x) ∩ (5\|p(x))`** | **UNSEALED — `x = -1` BARRIER (`[P]` + `[C]`)** | Every set contains the $a_t = 1$ fixed point $x = -1 \in \mathbb{Z}_2$ ($\mu^* = 1/1$). Explicit witness $x_0 = 15 \cdot 2^{31} - 1$ executes `30` consecutive all-$a_t = 1$ steps (`191,751x` growth) inside `(2\|B_x) ∩ (5\|p(x))` simultaneously; `d = -139` realizes a length-`7` cycle inside `4 mod 5` |
| **`B_x ∈ {0, 2} (mod 3)` (`53.8%`), `B_x ≡ 1 (mod 7)` (`14.3%`)** | **UNSEALED — `{-5, -7}` BARRIER (`[P]` + `[C]`)** | Contain the exact negative $2$-cycle $\{-5, -7\}$ ($\mu^* = 3/2 < \log_2 3$), blocking every finite-modulus automaton |
| **`p(x) mod 2` (Subbarao even/odd, `50%`) & `p(x) mod 3` (`33.3%`)** | **UNSEALED — NON-PERIODIC MODULAR-FORM / HAAR-MIXING BARRIER (`[R]` + `[C]` + `[H]`)** | Provably non-periodic across all arithmetic progressions (`[R: Subbarao 1966; Radu 2012; Ahlgren–Ono]`); zero residual correlation along `3x+1` ($\chi^2 = 89.46 / 89\text{ df}$, holdout $z = +0.11$); explicit all-$a_t = 1$ exponentially growing chains (`p(x)` Even: $1279 \to 21{,}869$, `7` steps, `17.10x`; `p(x)` Odd: $3583 \to 27{,}215$, `7.60x`; `3 \| p(x)`: $7871 \to 59{,}777$, `7.59x`) |

**Global Takeaway (`Test 283` Verdict):** Touchard periodicity turns Bell-number divisibility into an exact finite-state Karp-mean filter that unconditionally kills `30.77%`-density (`3 | B_x`), `66.67%`-density (`B_x` odd), and `4/5` of mod-$5$ / `5/7` of mod-$7$ classes, while $2$-adic double-factorial stabilization seals odd Catalan numbers completely. Conversely, **neither periodic Bell automata nor half-integral-weight modular-form partition congruences can attack the full `3x + 1` conjecture**: every periodic filter is stopped cold by the rational $2$-adic cycles $\{-1\}$ and $\{-5, -7\}$, and non-Ramanujan partition coefficients $p(x_t) \bmod m$ decouple to pure Haar noise along Collatz orbits.

---

## 6. Reproducibility Manifest

All scripts live in the Wave 147B-B working bundle and execute via `replay.sh` (`EXIT 0`, `10.26 s` total wall time under `ulimit -v 240000` and `timeout 12s` per binary/script, zero compiler warnings under `gcc -O2 -Wall -Wextra -Werror -std=c11`):

1. `p1_bell_automata.c` — Exact Touchard periods ($p = 2, 3, 5, 7$), Frobenius $1/p$-zero check, certified Karp minimum-cycle-mean + integer dual-potential verification across all Bell & Ramanujan sets and all `4` maps (`3x+1, 3x-1, 3x+5, 5x+1`).
2. `p2_partitions.c` — Exact Euler pentagonal DP mod `2310` ($n \le 675{,}005$), Ramanujan verification (`0` errors), longest chains, exact analytic doubly-stochastic Markov correlations vs zero-censoring observations, `89`-cell non-Ramanujan $\chi^2$ scan, disjoint holdout `[200001, 450000]`, and Pillar 5 growing-chain witnesses.
3. `p3_combinatorial_rigidity.py` — Exact arithmetic verification for `{n! ± 1}`, `{p_n# ± 1}`, odd Catalan $2$-adic double-factorial convergence ($k \le 20$ mod $2^{16}$) + Erdős base-$3$ scan ($k \le 10{,}000$), `{\binom{2n}{n} ± 1}`, `{B_n}`, `{p(n)}` ($n \le 2{,}000$), Hardy–Ramanujan tail bound, and Pillar 5 `30`-step all-$a_t = 1$ witnesses.
4. `p4_404_cycles_audit.c` — Exact enumeration of all `404` nontrivial (`+8` fixed) primitive `3x ± d` cycles (`|d| \le 299`, `5,943` odd nodes) + `3` primitive `5x+1` cycles, 100%-coverage partition DP through `2,277,097`, Bell-parity branch split, and small-$x$ parity deconfounding.
