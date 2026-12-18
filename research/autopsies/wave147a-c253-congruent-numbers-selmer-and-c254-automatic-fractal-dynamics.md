# Wave 147A — Continent 253 (Congruent Numbers, Tunnell Criterion, Global Root Numbers & Monsky 2-Selmer Rank, Test 280) & Continent 254 (State-Value 2-Automatic & Base-3 Fractal Dynamics, Collatz–Newman Sign-Definiteness & Universal Subword Kills, Test 281)

> **Wave:** 147A (Continents `253–254`, Elimination Filter Tests `280–281`, **Candidate Dossier `#93`**)  
> **Methodology:** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) (Stage-1 exact-arithmetic C11 & Python fast-kill + proof construction, `0` LOC Lean)  
> **Status:** Both sub-tracks independently replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero warnings, zero errors) and hygiene-clean.

---

## Part I — Continent 253 (Test 280): Congruent Numbers, Tunnell's Ternary-Form Criterion ($2A_n = B_n$), Global Root Numbers $w(E_x)$, & Monsky 2-Selmer Rank Along Collatz Orbits

# Wave 147A-A — Continent 253 (Test 280)
## Congruent Numbers, Tunnell's Ternary-Form Criterion, Global Root Numbers, and 2-Selmer Rank Dynamics Along Collatz Orbits

**Status:** Stage-1 Fast-Kill & Exact Structural Discovery (0 lines of Lean)  
**Epistemic Tags:** `[P]` rigorously proved · `[C]` certified exact computation · `[R]` literature / conditional (unconditional Tunnell vs. weak-BSD-conditional explicitly separated) · `[H]` heuristic

---

## Executive Summary & Verdict

For every odd positive integer $x = s(x) m^2$ (with $s(x)$ odd squarefree), the congruent-number elliptic curve $E_x : y^2 = X^3 - s(x)^2 X \cong_{\mathbb{Q}} (y^2 = X^3 - x^2 X)$ satisfies $s(x) \equiv x \pmod 8$ (`[P]`), so its Birch–Stephens global root number (`[R]`) depends solely on bit 2 of $x$:
$$w(E_x) = \left(\frac{-2}{s(x)}\right) = \left(\frac{-2}{x}\right) = \begin{cases} +1 & \text{if } x \equiv 1, 3 \pmod 8 \quad (\text{even analytic rank; generically non-congruent}), \\ -1 & \text{if } x \equiv 5, 7 \pmod 8 \quad (\text{odd analytic rank; BSD-congruent}). \end{cases}$$

Our five-pillar investigation across the Syracuse map $T(x) = (3x+1)/2^{v_2(3x+1)}$, four mandatory Gate-0 control maps (`3x-1`, `3x+5`, `3x+7`, `5x+1`), $104$ primitive `3x+d` cycles ($|d| \le 99$), exact Tunnell ternary-form enumeration up to $N = 10^6$, and exact Monsky 2-Selmer linear algebra up to $N = 10^6$ establishes four sharp unconditional results and delivers a clean **Stage-1 Fast-Kill** of congruent-number / elliptic-curve rank invariants as a global Collatz proof engine:

1. **Exact Root-Number Valuation Dichotomy & Complete Exclusion of Pure $w = -1$ Orbits (Theorem 1 `[P]`):**
   - For $w(E_x) = +1$, $a_t \in \{1, 2\}$ and cyclically `11`-free (exact Golden Mean shift; 2-adic Hausdorff dimension $\dim_H(\Sigma_+) = \log_2 \rho_{\mathrm{plastic}} \approx 0.40568523$).
   - For $w(E_x) = -1$, $a_t \in \{1\} \cup \{3, 4, 5, \dots\} = \mathbb{Z}_{\ge 1} \setminus \{2\}$ (`a_t = 2` is forbidden, while **`a_t = 3` IS allowed** at $x \equiv 13 \pmod{16}$, e.g. $13 \to 5$; $\dim_H(\Sigma_-) = \log_2 \psi_{\mathrm{supergolden}} \approx 0.55146309$).
   - **Theorem 1 (`[P]`):** Under $3x+1$, **ZERO** positive integer orbits (neither cycles nor divergent orbits) can remain inside $w(E_x) = -1$ forever. The $2$-adic survival matrix on $\{5, 7\} \bmod 8$ is upper triangular; hitting $7 \bmod 8$ traps the orbit in $a=1$ forever (forcing $x = -1 \in \mathbb{Z}_2$), while staying in $5 \bmod 8$ forces $a_t \ge 3$ and strict descent $x_{t+1} \le (3x_t+1)/8 < x_t$ (all non-trivial $\mathbb{Z}_2^\times$ periodic orbits in $\Sigma_-$ lie in $(0, 1/5]$). Under $3x-1$, negation $x \mapsto -x$ swaps $w = \pm 1$, explaining why $\{5, 7\}$ is a genuine pure $w = -1$ cycle of $3x-1$.
2. **Shifted-Coordinate Circuit Identity & Zero-Rhin Exclusion for Pure $w = +1$ (Theorem 3 `[P]`+`[C]`):**
   - In shifted coordinates $y_t = x_t - 1$, every $a_t = 2$ step is homogeneous ($y_{t+1} = \frac{3}{4} y_t$), collapsing the cycle identity to $\prod_{j=1}^m (1 + \frac{2}{3(x_{t_j}-1)}) = 2^{2K-m}/3^K$ where $m = K_1$ equals the exact number of circuits, with $v_2(3x_{t_j}-1) = 2r_j$.
   - Distinctness of $x_{t_j} \equiv 11 \pmod{16}$ pinches $2.40942m < K \le 2.63376m$ and $0 < (2K-m)\ln 2 - K\ln 3 \le \sum_{j=1}^m \ln(1 + \frac{1}{24j-9})$, eliminating $m \in \{1,3,5,6,8,10,13,15,18,20,22,25\}$ in one line. Exhaustive `__uint128_t` Horner search over all $7{,}248{,}642$ canonical necklaces up to $m \le 25$ certifies **zero nontrivial pure $w=+1$ integer cycles with $m \le 25$ or $K \le 62$ ($S + K \le 162$)** without Baker, Rhin, or Barina (`[P]`+`[C]`). Combined with Barina's $x_{\min} > 2^{68}$ or $2^{71}$ (`[R]`+`[C]`), any pure $w=+1$ cycle requires $K \ge 72{,}057{,}431{,}991$ and $m \ge 29{,}906{,}536{,}378$ circuits.
3. **Exact 2-Step Mixing & i.i.d. Rademacher Root-Number Law (Theorem 2 `[P]`+`[C]`):**
   - Under 2-adic Haar measure $\mu_2(\mathbb{Z}_2^\times)$, $x_t \bmod 8$ is an **exact, memoryless, doubly stochastic** Markov chain satisfying $P^2 = \frac{1}{4} J_4$ (exact 2-step mixing; uniform stationary measure $(1/4,1/4,1/4,1/4)$). Consequently, $(w(E_{x_t}))_{t \ge 0}$ is **identically an i.i.d. fair Rademacher sequence** ($C_w(r) = 0$ for all $r \ge 1$). The non-trivial mod-8 memory lives exclusively in the lag-1 cross-correlations $\mathbb{E}[w_0 \chi_4(x_1)] = +1/2$ and $\mathbb{E}[\chi_8(x_0) \chi_4(x_1)] = -1/2$, which flip sign predictably across Gate-0 maps.
4. **Tunnell Defect & 2-Selmer Rank Forensics (Theorem 4 `[P]`+`[C]`):**
   - Across all $405{,}286$ odd squarefree $n < 10^6$, Monsky's matrix $M(n) = \begin{pmatrix} A & D_{-1} \\ D_2 & A+D_{-1} \end{pmatrix}$ satisfies the root-number parity law and unconditional Tunnell ($s_2 = 0 \implies 2A_n \ne B_n$) with **zero violations**.
   - On the measure-zero quadratic locus $x = 3m^2$ ($m \equiv 3, 5 \pmod 8$), quadratic reciprocity forces $D_{-1}(T(x)) = 0$, proving unconditionally that $s_2(E_x) = 0 \implies s_2(E_{T(x)}) \ge 2$ (`118/118`, `22.88%` Tunnell-congruent, $2.16\times$ baseline).
   - Globally, the striking raw lag-1 correlations — Tunnell defect $r = +0.03952$ ($z = +12.76$) and 2-Selmer rank $r = -0.03145$ ($z = -20.30$, flipping to $+12.64\sigma$ on $3x-1$ and collapsing to $0\sigma$ at lag 2) — are **100% explained** by (i) trivial size scaling $s(x)^{1/4}$ for $\tau(x)$, and (ii) exact mod-8 Markov transport $P$ acting on Heath-Brown's slow $O(1/\log\log N)$ finite-$N$ residue-class offset ($\mu_1 - \mu_3 \approx 0.95$). Controlling for $(x \bmod 8, T(x) \bmod 8)$ and $3 \nmid x$ collapses both Tunnell defect ($z = +0.37$) and 2-Selmer rank (combined 12-stratum $Z = -1.00$) to **pure noise**.
5. **Global Barrier Verdict (Test 280 — KILLED):** Every cyclically `11`-free word gives a genuine 2-adic rational cycle inside pure $w = +1$ (e.g., $\{23/5, 37/5, 29/5\}$, $\{319/13, 485/13, 367/13, 557/13, 421/13\}$), and `3x+d` controls exhibit pure $w=-1$, mixed-$w$ pure-congruent (`3x+37`: $\{29,31,65\}$; `3x+83`: $\{263,\dots,889,1375\}$), and pure $w=+1$ non-congruent (`5x+1`: $\{17,43,27\}$) integer cycles. Thus congruent-number / root-number / Tunnell / 2-Selmer invariants cannot obstruct general $3x+1$ cycles without crossing the global integrality (Rhin/Baker) wall.

---

## Pillar 1 — Exact 50%/50% Global Root-Number Subshifts & Cycle/Divergence Exclusion

### 1.1 Exact Valuation Dichotomy (`[P]`)

Let $T(x) = (3x+1)/2^{a(x)}$ with $a(x) = v_2(3x+1)$ for odd $x \in \mathbb{Z}_2^\times$. Inspecting $3x + 1$ modulo $16$ and $32$:

| Residue $x \bmod 8$ | $w(E_x)$ | Exact $a(x)$ | Pushforward of $\mu_2|_{x \equiv r \bmod 8}$ under $T$ | Stay in same $w$? |
|---|---|---|---|---|
| $1 \pmod 8$ | $+1$ | $a = 2$ always | Exact uniform on all $\mathbb{Z}_2^\times$ ($1,3,5,7 \bmod 8$ each $1/4$) | $x \equiv 1, 25 \bmod 32 \to 1, 3 \bmod 8$ |
| $3 \pmod 8$ | $+1$ | $a = 1$ always | Exact uniform on $\{y \equiv 1 \bmod 4\}$ ($1,5 \bmod 8$ each $1/2$) | $x \equiv 11 \bmod 16 \to 1 \bmod 8$ (forces $a_{t+1}=2$) |
| $5 \pmod 8$ | $-1$ | $a \in \{3, 4, 5, \dots\}$ | Exact uniform on all $\mathbb{Z}_2^\times$ ($1,3,5,7 \bmod 8$ each $1/4$) | $a=3$ occurs at $x \equiv 13 \bmod 16$; $a \ge 4$ at $x \equiv 5 \bmod 16$ |
| $7 \pmod 8$ | $-1$ | $a = 1$ always | Exact uniform on $\{y \equiv 3 \bmod 4\}$ ($3,7 \bmod 8$ each $1/2$) | $x \equiv 15 \bmod 16 \to 7 \bmod 8$ ($7 \to 5$ forbidden!) |

> **Important Correction (`[P]`):** For $w(E_x) = -1$, $a_t = 2$ is strictly forbidden, whereas **$a_t = 3$ IS allowed** (precisely at $x \equiv 13 \pmod{16}$, e.g. $13 \xrightarrow{a=3} 5 \in \{w=-1\}$). Thus the exact valuation alphabets are $\{1, 2\}$ (`11`-free) for $w=+1$ and $\{1\} \cup \{3, 4, 5, \dots\} = \mathbb{Z}_{\ge 1} \setminus \{2\}$ for $w=-1$.

### 1.2 Exact Subshift Structure, Survival Rate, Hausdorff Dimension, and Lyapunov Spectrum (`[P]` + `[C]`)

The exact survival transfer matrices on $\{1,3\} \bmod 8$ ($w=+1$) and $\{5,7\} \bmod 8$ ($w=-1$) are:
$$M_+ = \begin{pmatrix} 1/4 & 1/4 \\ 1/2 & 0 \end{pmatrix}, \qquad M_- = \begin{pmatrix} 1/4 & 1/4 \\ 0 & 1/2 \end{pmatrix}.$$

- **Exact finite-step survival probability (`[P]`, verified `[C]` through $N=14$ and direct mod-$2^{16}$ enumeration):** Every row of both $M_+$ and $M_-$ sums to $1/2$, with eigenvalues $\{1/2, -1/4\}$ for $M_+$ and $\{1/2, 1/4\}$ for $M_-$. Therefore, for EVERY $N \ge 0$,
  $$\mu_2\big(\{x \in \mathbb{Z}_2^\times : w(E_{T^t(x)}) = +1 \ \forall\, 0 \le t \le N\}\big) = \mu_2\big(\{x \in \mathbb{Z}_2^\times : w(E_{T^t(x)}) = -1 \ \forall\, 0 \le t \le N\}\big) = 2^{-(N+1)}.$$
- **Pure $w = +1$ Bijection & Golden Mean Shift (`[P]`):** A periodic word $w \in \mathbb{Z}_{\ge 1}^K$ has its unique $\mathbb{Z}_2^\times$-periodic orbit entirely inside $w(E_{x_t}) = +1$ if and only if $w \in \{1, 2\}^K$ is cyclically `11`-free.
  - *Proof:* $(\Rightarrow)$ Above table. $(\Leftarrow)$ If $a_t = 2$, $3x_t + 1 = 4x_{t+1} \equiv 4 \pmod 8$ gives $x_t \equiv 1 \pmod 8$. If $a_t = 1$, `11`-freeness forces $a_{t+1} = 2$, hence $x_{t+1} \equiv 1 \pmod 8$, so $3x_t + 1 = 2x_{t+1} \equiv 2 \pmod{16}$, giving $x_t \equiv 11 \equiv 3 \pmod 8$. $\square$
  - Verified `[C]` on all $2{,}051$ cyclically `11`-free words ($2 \le K \le 14$, $2^S > 3^K$): $2{,}051/2{,}051$ have all iterates in $\{1,3\} \bmod 8$, with $0$ integer hits.
- **Exact 2-adic Hausdorff Dimensions (`[P]`):** Every transition with valuation $a$ contracts 2-adic cylinders by $2^{-a}$.
  - For $\Sigma_+$, the Bowen–Ruelle pressure matrix $P_+(s) = \begin{pmatrix} 2^{-2s} & 2^{-2s} \\ 2^{-s} & 0 \end{pmatrix}$ has $\rho(P_+(s)) = 1 \iff 2^{-2s} + 2^{-3s} = 1$, giving
    $$\dim_H(\Sigma_+) = \log_2 \rho_{\mathrm{plastic}} = 0.405685231375824\ldots \qquad (\rho^3 - \rho - 1 = 0,\ \rho \approx 1.3247179572).$$
    Topological entropy $h_{\mathrm{top}}(\Sigma_+) = \log \phi \approx 0.4812118251$ ($\log_2 \phi \approx 0.69424191$ bits). Conditional stationary distribution $\pi_+ = (2/3, 1/3)$ on $(1, 3) \bmod 8$ gives $\mathbb{E}_{\pi_+}[a] = 5/3$ and exact Lyapunov exponents:
    $$\lambda_{\min} = \log(3/4) \approx -0.287682, \quad \lambda_{\mathrm{stat}} = \log 3 - \tfrac{5}{3}\log 2 \approx -0.056633, \quad \lambda_{\max} = \tfrac{1}{2}\log(9/8) \approx +0.058892.$$
  - For $\Sigma_-$, $P_-(s) = \begin{pmatrix} \frac{2^{-3s}}{1 - 2^{-s}} & \frac{2^{-3s}}{1 - 2^{-s}} \\ 0 & 2^{-s} \end{pmatrix}$ is upper triangular. The $7 \bmod 8$ component is the single point $\{-1\}$ ($\dim_H = 0$, Lyapunov $+\log(3/2) \approx +0.405465$); the $5 \bmod 8$ component satisfies $2^{-3s} + 2^{-s} = 1$, giving
    $$\dim_H(\Sigma_-) = \log_2 \psi_{\mathrm{supergolden}} = 0.551463089745596\ldots \qquad (\psi^3 - \psi^2 - 1 = 0,\ \psi \approx 1.4655712319),$$
    with $h_{\mathrm{top}}(\Sigma_-) = +\infty$ (unbounded alphabet $a \ge 3$), $\lambda_{\max}(5 \bmod 8) = \log(3/8) \approx -0.980829 < 0$, and conditional stationary $\mathbb{E}[a \mid 5 \to 5] = 4$ ($\lambda_{\mathrm{stat}} = \log(3/16) \approx -1.673976$).

### 1.3 Theorem 1 — Unconditional Complete Exclusion of Pure $w(E_x) = -1$ Orbits (`[P]`)

**Theorem 1 (`[P]`):** *There exists no positive odd integer $x_0 \in \mathbb{Z}_{>0}^{\mathrm{odd}}$ whose Syracuse orbit $(T^t(x_0))_{t \ge 0}$ under $3x+1$ satisfies $w(E_{T^t(x_0)}) = -1$ for all $t \ge 0$. In particular, $3x+1$ admits neither nontrivial cycles nor divergent orbits inside pure $w = -1$.*

*Proof:* Assume $x_t \equiv 5, 7 \pmod 8$ for all $t \ge 0$.
- **Case 1:** Some $x_{t_0} \equiv 7 \pmod 8$. Because $x \equiv 7 \pmod{16} \implies T(x) \equiv 3 \pmod 8$, staying in $\{5,7\} \bmod 8$ forces $x_{t_0} \equiv 15 \pmod{16}$, so $a(x_{t_0}) = 1$ and $x_{t_0+1} \equiv 7 \pmod 8$. By induction $a(x_t) = 1$ for all $t \ge t_0$, giving $x_t + 1 = (3/2)^{t - t_0}(x_{t_0} + 1)$, so $2^m \mid (x_{t_0} + 1)$ for all $m \ge 1$, impossible for $x_{t_0} > 0$.
- **Case 2:** $x_t \equiv 5 \pmod 8$ for all $t \ge 0$. Then $3x_t + 1 \equiv 0 \pmod 8$, so $a(x_t) \ge 3$ and $x_{t+1} = (3x_t + 1)/2^{a(x_t)} \le (3x_t + 1)/8 < x_t$ for all $x_t \ge 1$. Infinite strict descent in $\mathbb{Z}_{>0}$ is impossible. $\square$

*(Remark `[P]`):* Every non-`(-1)` periodic orbit of $T$ in $\Sigma_- \subset \mathbb{Z}_2^\times$ stays in $5 \bmod 8$ with $a_t \ge 3$ and therefore satisfies $x_{\max} \le (3x_{\max}+1)/8 \implies x_t \in (0, 1/5]$ (attaining $1/5$ at $w = (3)$). Thus pure $w=-1$ fails integrality by a trivial Archimedean gap $(0, 1/5] \cap \mathbb{Z}_{>0} = \emptyset$.

### 1.4 Theorem 3 — Shifted-Coordinate Circuit Identity & Elementary Cycle Exclusion for Pure $w(E_x) = +1$ (`[P]` + `[C]`)

Let $(x_0, \dots, x_{K-1})$ be a nontrivial positive integer cycle of $3x+1$ with $w(E_{x_t}) = +1$ for all $t$. Let $m = K_1 \ge 1$ be the number of steps with $a_t = 1$ (occurring at indices $t_1 < \dots < t_m$, with gaps $r_j \ge 2$, $\sum_{j=1}^m r_j = K$, and $S = 2K - m$). Because $a_t = 1$ increases $x$ and $a_t = 2$ decreases $x$ (for $x > 1$), **$m$ equals the exact number of local minima (circuits)**.

Setting $y_t = x_t - 1 > 0$ eliminates the affine offset on every $a_t = 2$ step:
$$y_{t+1} = \begin{cases} \frac{3}{4} y_t & (a_t = 2), \\ \frac{3}{2} y_t + 1 & (a_t = 1), \end{cases} \qquad\Longrightarrow\qquad y_{t_{j+1}} = \frac{3^{r_j}}{2^{2r_j - 1}} y_{t_j} + \frac{3^{r_j - 1}}{2^{2r_j - 2}}.$$

**Theorem 3 (`[P]`):** *Every nontrivial pure $w(E_x) = +1$ positive integer cycle of $3x+1$ satisfies:*
1. *(Exact circuit product)* $\displaystyle \prod_{j=1}^m \left(1 + \frac{2}{3(x_{t_j} - 1)}\right) = \frac{2^{2K - m}}{3^K}$ and *(exact 2-adic gap law)* $v_2(3x_{t_j} - 1) = 2 r_j$ for every $j = 1, \dots, m$.
2. *(Elementary pinched cone, zero Baker/Rhin/Barina)* Because $x_{t_1}, \dots, x_{t_m}$ are distinct integers $\equiv 11 \pmod{16}$, we have $x_{t_{(j)}} - 1 \ge 16j - 6$, yielding
   $$2.4094208\, m < K \le 2.6337606\, m, \qquad 0 < (2K - m)\ln 2 - K\ln 3 \le \sum_{j=1}^m \ln\!\left(1 + \frac{1}{24j - 9}\right) < \frac{1}{15} + \frac{1}{24}\ln m.$$
3. *(Exact shifted cycle divisibility)* $(2^S - 3^K) \mid \sum_{j=1}^m 2^{P_{j-1} + 1} 3^{Q_j - 1}$, where $P_{j-1} = \sum_{i=1}^{j-1}(2r_i - 1)$ and $Q_j = \sum_{i=j}^m r_i$.

The distinct-$11 \bmod 16$ inequality alone eliminates **$m \in \{1, 3, 5, 6, 8, 10, 13, 15, 18, 20, 22, 25\}$** with zero computation (no integer $K$ lies in the interval!). For all remaining admissible pairs $(K, m)$ with $m \le 25$, our exact `__uint128_t` Horner search (`[C]`, 2.45 s) exhausts all canonical necklaces of $c_j = r_j - 2$ summing to $E = K - 2m$:

| $(m, K, S, E)$ | $D = 2^S - 3^K$ | Canonical Necklaces | Integer Hits |
|---|---|---:|---:|
| $(2, 5, 8, 1)$ | $13$ | $1$ | $0$ |
| $(4, 10, 16, 2)$ | $6{,}487$ | $3$ | $0$ |
| $(7, 17, 27, 3)$ | $5{,}077{,}565$ | $12$ | $0$ |
| $(9, 22, 35, 4)$ | $2{,}978{,}678{,}759$ | $55$ | $0$ |
| $(11, 27, 43, 5)$ | $1{,}170{,}495{,}537{,}221$ | $273$ | $0$ |
| $(12, 29, 46, 5)$ | $1{,}738{,}366{,}812{,}781$ | $364$ | $0$ |
| $(14, 34, 54, 6)$ | $1{,}337{,}216{,}809{,}815{,}415$ | $1{,}944$ | $0$ |
| $(16, 39, 62, 7)$ | $559{,}130{,}865{,}408{,}411{,}637$ | $10{,}659$ | $0$ |
| $(17, 41, 65, 7)$ | $420{,}491{,}770{,}248{,}316{,}829$ | $14{,}421$ | $0$ |
| $(19, 46, 73, 8)$ | $581{,}794{,}846{,}086{,}789{,}331{,}463$ | $82{,}225$ | $0$ |
| $(21, 51, 81, 9)$ | $264{,}157{,}676{,}153{,}700{,}583{,}101{,}605$ | $476{,}913$ | $0$ |
| $(23, 56, 89, 10)$ | $95{,}622{,}386{,}615{,}329{,}600{,}236{,}050{,}591$ | $2{,}804{,}880$ | $0$ |
| $(24, 58, 92, 10)$ | $241{,}631{,}459{,}895{,}276{,}264{,}674{,}893{,}207$ | $3{,}856{,}892$ | $0$ |
| **Total ($m \le 25$)** | **Excludes all $K \le 62$, $S+K \le 162$** | **$7{,}248{,}642$** | **$0$** |

- **Zero-Rhin / Zero-Barina Elementary Floor (`[P]`+`[C]`):** Every nontrivial pure $w(E_x) = +1$ integer cycle has $m \ge 26$, $K \ge 63$ odd steps, and $S + K \ge 163$ total Collatz steps.
- **Barina + Continued-Fraction Threshold (`[R]`+`[C]`):** From Theorem 3(1), $S/K - \log_2 3 < \frac{2(2 - \log_2 3)}{3\ln 2 \cdot (x_{\min} - 1)}$, sharpening the standard general bound $\frac{1}{3\ln 2 \cdot x_{\min}}$ by factor $\frac{1}{2(2 - \log_2 3)} \approx 1.20471$. Under Barina's $x_{\min} > 2^{68}$ or $2^{71}$ (`[R]`), the first surviving upper semi-convergent $q_{21} + q_{22}$ forces:
  $$K \ge 72{,}057{,}431{,}991, \qquad S \ge 114{,}208{,}327{,}604, \qquad m = K_1 \ge 29{,}906{,}536{,}378 \text{ circuits}$$
  (jumping to $q_{23} = 137{,}528{,}045{,}312$, $m \ge 57{,}079{,}296{,}007$ at $x_{\min} > 2^{71.616}$, slightly ahead of the general threshold $2^{71.884}$).

---

## Pillar 2 — Exact Root-Number Transition Law, Autocorrelation, & Stationary Measure

### 2.1 Theorem 2 — Exact 2-Step Mixing & i.i.d. Rademacher Law (`[P]` + `[C]`)

Because the pushforward of $\mu_2|_{x \equiv r \bmod 8}$ under $T$ is **exact uniform** on its target coset mod 4 (either all $\mathbb{Z}_2^\times$, $\{1,5\} \bmod 8$, or $\{3,7\} \bmod 8$), conditioning on $T(x) \bmod 8$ restores exact Haar uniformity on that residue class mod 8. Therefore:

**Theorem 2 (`[P]`):** *Under $\mu_2(\mathbb{Z}_2^\times)$, the Syracuse map $T(x) = (3x+1)/2^{v_2(3x+1)}$ preserves $\mu_2(\mathbb{Z}_2^\times)$ and induces an **exact, memoryless, doubly stochastic** 4-state Markov chain on $(1, 3, 5, 7) \bmod 8$ with transition matrix*
$$P = \begin{pmatrix} 1/4 & 1/4 & 1/4 & 1/4 \\ 1/2 & 0 & 1/2 & 0 \\ 1/4 & 1/4 & 1/4 & 1/4 \\ 0 & 1/2 & 0 & 1/2 \end{pmatrix}, \qquad P^2 = \frac{1}{4} J_4 \quad (\text{eigenvalues } \{1, 0, 0, 0\}).$$
*Moreover, because Col 1 $=$ Col 5 and Col 3 $=$ Col 7, every row assigns exact probability $1/2$ to $w=+1$ and $1/2$ to $w=-1$, so:*
1. *The stationary distribution on $\{1,3,5,7\} \bmod 8$ under $T$ is **exact uniform** $(1/4, 1/4, 1/4, 1/4)$ ($P(w=+1) = 1/2$).*
2. *The root-number process $(w(E_{x_t}))_{t \ge 0}$ is **identically i.i.d. fair Rademacher**: $C_w(r) = \mathbb{E}[w(E_{x_0}) w(E_{x_r})] = 0$ for all $r \ge 1$.*
3. *Nonzero lag-1 mod-8 memory lives exclusively in the character cross-correlations ($\chi_4(x) = (-1)^{(x-1)/2}$, $\chi_8(x) = (2/x)$):*
   $$\mathbb{E}[w(E_{x_0})\chi_4(x_1)] = +\tfrac{1}{2}, \qquad \mathbb{E}[\chi_8(x_0)\chi_4(x_1)] = -\tfrac{1}{2}, \qquad \mathbb{E}[\chi_4(x_0)\chi_4(x_1)] = 0.$$

### 2.2 Verification Across $10^6$ Starts & Gate-0 Sign Flips (`[C]`)

Measured over $N = 10^6$ consecutive odd starts $x_0 \in [1, 2 \cdot 10^6 - 1]$ (fixed steps $r = 1 \dots 8$):

| Map | Exact $P^2 = \frac{1}{4}J_4$ | $\mathbb{E}[w_0 \chi_4(x_1)]$ (exact / emp.) | $\mathbb{E}[\chi_8(x_0)\chi_4(x_1)]$ (exact / emp.) | $\max_{1\le r \le 8} |C_w(r)|$ | $w = +1$ Alphabet | $w = -1$ Alphabet |
|---|---|---|---|---|---|---|
| `3x+1` | Yes `[P]` | $+1/2$ / $+0.499992$ | $-1/2$ / $-0.500008$ | $0.00090$ | $\{1,2\}$ (`11`-free) | $\{1\} \cup \mathbb{Z}_{\ge 3}$ |
| `3x-1` | Yes `[P]` | $+1/2$ / $+0.500010$ | $+1/2$ / $+0.499990$ | $0.00024$ | $\{1\} \cup \mathbb{Z}_{\ge 3}$ | $\{1,2\}$ (`11`-free) |
| `3x+5` | Yes `[P]` | $-1/2$ / $-0.499990$ | $+1/2$ / $+0.500010$ | $0.00020$ | $\{1\} \cup \mathbb{Z}_{\ge 3}$ | $\{1,2\}$ (`11`-free) |
| `3x+7` | Yes `[P]` | $+1/2$ / $+0.500008$ | $+1/2$ / $+0.499992$ | $0.00058$ | $\{1\} \cup \mathbb{Z}_{\ge 3}$ | $\{1,2\}$ (`11`-free) |
| `5x+1` | Yes `[P]` | $-1/2$ / $-0.499996$ | $-1/2$ / $-0.500004$ | $0.00055$ | $\{1\} \cup \mathbb{Z}_{\ge 3}$ | $\{1,2\}$ (`11`-free? No: $5 \to 5$) |

### 2.3 Finite Stopping-Time Terminal Funnel Bias (`[C]`)

Across all $48{,}371{,}390$ odd steps ($x_t > 1$) of full stopping-time trajectories for $x_0 \in [3, 2{,}000{,}001]$ under `3x+1`:
- **All steps ($x_t > 1$):** $(1,3,5,7) \bmod 8 = (0.23989, 0.24159, 0.25991, 0.25860)$, giving **$P_{\mathrm{traj}}(w = +1) = 0.48149$** ($-1.85\%$ deficit) and lag-1 $\mathbb{E}[w_t w_{t+1}] = +0.02427$. This is a finite-stopping-time boundary effect caused by the terminal $w=-1$ absorption funnel into $1$ ($13 \to 5 \to 1$, $21 \to 1$, $53 \to 5 \to 1$).
- **Bulk steps ($x_t > 10^4$, $20.77$M steps):** $(0.25150, 0.24983, 0.25141, 0.24726)$, $P_{\mathrm{bulk}}(w=+1) = 0.50133$, confirming recovery of Haar uniformity away from the terminal funnel.
- **Theorem 1 empirical check:** Transitions $7 \bmod 8 \to 5 \bmod 8 = \mathbf{0}$ across all $48.37$M steps. Longest consecutive runs ($>1$): pure $w=+1$ length $19$ ($x_0 = 143407$); pure $w=-1$ length $18$ ($x_0 = 459759$); pure $5 \bmod 8$ length $9$ ($x_0 = 902151$); pure $7 \bmod 8$ length $18$ ($x_0 = 1048575 = 2^{20}-1$, matching exact bound $v_2(x_0+1)-2 = 18$).

---

## Pillar 3 — Unconditional Tunnell Ternary-Form Census & Defect Scaling

For odd squarefree $n$, define $A_n = \#\{(u,v,w) \in \mathbb{Z}^3 : 2u^2 + v^2 + 32w^2 = n\}$, $B_n = \#\{(u,v,w) \in \mathbb{Z}^3 : 2u^2 + v^2 + 8w^2 = n\}$, and the **Tunnell defect** $\tau(x) = |B_{s(x)} - 2A_{s(x)}|$.

- **Epistemic Separation (`[R]`):** By Coates–Wiles (1977) + Tunnell (1983), $2A_{s(x)} \ne B_{s(x)} \implies x$ is **unconditionally non-congruent**. Conversely, $2A_{s(x)} = B_{s(x)} \implies L(E_x, 1) = 0$, which implies $x$ is congruent **conditionally on weak BSD** (except where an explicit rational point or $L'(E_x, 1) \ne 0$ via Gross–Zagier–Kolyvagin–Rubin is verified).

### 3.1 Exact Census for All Odd $n < 1{,}000{,}000$ (`[C]`, 0.123 s)

- **Sanity checks (`0` violations across $405{,}286$ odd squarefree integers):**
  1. $A_n = B_n = 0$ identically for all $n \equiv 5, 7 \pmod 8$ (`[P]`+`[C]`, since $2u^2 + v^2 + 8w^2 \equiv 1, 3 \pmod 8$ for odd $v$).
  2. $2^{\omega(n)+1} \mid |B_n - 2A_n|$ for every squarefree $n \equiv 1, 3 \pmod 8$ (matching the BSD Tamagawa product $c_2 \prod_{p \mid n} c_p = 2 \cdot 4^{\omega(n)}$).
- **First 20 odd squarefree even-rank ($w=+1$) Tunnell-congruent numbers:**
  `41, 65, 137, 145, 161, 219, 257, 265, 291, 299, 313, 323, 353, 371, 395, 457, 465, 505, 561, 609` (note $219 = 3 \cdot 73$ is the smallest $3 \bmod 8$ even-rank congruent number; $\tau(209)=8$, $\tau(217)=16$).
- **Exact densities ($n < 10^6$ odd squarefree):**
  - $n \equiv 1 \pmod 8$: $10{,}731 / 101{,}314 = \mathbf{10.5918\%}$ Tunnell-congruent.
  - $n \equiv 3 \pmod 8$: $7{,}650 / 101{,}321 = \mathbf{7.5503\%}$ Tunnell-congruent.
  - All $w = +1$: $18{,}381 / 202{,}635 = \mathbf{9.0710\%}$; all odd squarefree BSD-congruent ($w=-1$ plus even-rank $w=+1$): **$\mathbf{54.5373\%}$**.

### 3.2 Pure-Class Collatz Runs & Transition Matrix Inside $[3, 10^6)$ (`[C]`)

Partition odd $x < 10^6$ into **NC** ($w=+1, \tau > 0$: unconditionally non-congruent), **EC** ($w=+1, \tau = 0$: even-rank Tunnell-congruent), and **OC** ($w=-1, \tau = 0$: odd-rank BSD-congruent):

- **Longest pure-class chains ($x_t \in [3, 10^6)$):**
  - **(a) Pure Even-Rank Tunnell-Congruent (`EC`):** Max length **$3$**: `1785 (s=1785) -> 1339 (s=1339) -> 2009 (s=41)`. Total `EC -> EC` transitions: $984$ (matching independent baseline!).
  - **(b) Pure Unconditionally Non-Congruent (`NC`):** Max length **$18$**: `61355 -> 92033 -> 69025 -> 51769 -> 38827 -> 58241 -> 43681 -> 32761 -> 24571 -> 36857 -> 27643 -> 41465 -> 31099 -> 46649 -> 34987 -> 52481 -> 39361 -> 29521`.
  - **(c) Pure BSD-Congruent (`EC` $\cup$ `OC`):** Max length **$17$**, starting at `674981(-) -> ... -> 427139(+) -> ... -> 96227(+) -> 144341(-) -> 3383(-)`, demonstrating concretely how rare `EC` nodes bridge across the Theorem 1 $w=-1$ barrier.
- **Apparent `NC -> EC` excess explained (`[C]`):** $P(\mathrm{EC} \mid \mathrm{NC},\ w'=+1) = 10.274\%$ vs. $P(\mathrm{EC} \mid \mathrm{OC},\ w'=+1) = 9.105\%$ reflects the exact mod-8 transfer $P$ ($w=+1 \to w'=+1$ weights $(1,3) \bmod 8$ as $(2/3, 1/3)$, favoring the $10.59\%$ rate of $1 \bmod 8$, whereas $w=-1 \to w'=+1$ weights $(1/3, 2/3)$, favoring the $7.55\%$ rate of $3 \bmod 8$) combined with $3 \nmid T(x)$.
- **Tunnell defect lag-1 correlation (`w(x)=w(T(x))=+1`, $n = 104{,}165$ pairs):**
  - Raw $\tau(x)$ lag-1 correlation: $r = +0.03952$ ($z = +12.76$) — **100% size correlation** ($\tau \propto s^{1/4}$ and $T(x) \propto x$).
  - Normalized $\tilde{\tau}(x) = \tau(x)/s(x)^{1/4}$: $r = +0.00276$ ($z = +0.89$); controlling for $3 \nmid x$: $r = +0.00142$ ($z = +0.37$, $n = 69{,}442$).
  - Stratified by $(x \bmod 8 \to T(x) \bmod 8)$: `1->1` $r = +0.00217$ ($z=+0.38$), `1->3` $r = +0.00542$ ($z=+0.96$), `3->1` $r = +0.00123$ ($z=+0.25$) — **completely decoupled**. The $4\%$ drop in mean $\tilde{\tau}$ from $x$ ($\approx 2.115$) to $T(x)$ ($\approx 2.028$) is caused by $3 \nmid T(x)$ dropping the $p=3$ Tamagawa factor $c_3 = 4 \to 1$.

---

## Pillar 4 — Exact Monsky / Heath-Brown 2-Selmer Rank $s_2(E_x)$ Along Collatz Orbits

### 4.1 Exact First-Principles 2-Selmer Formula & 100% Cross-Validation (`[P]` + `[C]`)

For odd squarefree $n = p_1 \cdots p_k$, direct 2-descent on $E_n : y^2 = x(x-n)(x+n)$ over $\mathbb{Q}_v$ reduces $\mathrm{Sel}_2(E_n) / E_n(\mathbb{Q})[2]$ to pairs $(d_1, d_2)$ of positive divisors of $n$ solving the $2k \times 2k$ linear system over $\mathbb{F}_2$ (`[P]`, Hilbert reciprocity automatically implies the $v=2$ equations):
$$M(n) = \begin{pmatrix} A & D_{-1} \\ D_2 & A + D_{-1} \end{pmatrix} \in \mathbb{F}_2^{2k \times 2k}, \qquad s_2(E_n) = 2k - \mathrm{rank}_{\mathbb{F}_2}(M(n)),$$
where $A_{ij} = \frac{1 - (p_j/p_i)}{2}$ ($i \ne j$), $A_{ii} = \sum_{j \ne i} A_{ij}$, $(D_{-1})_{ii} = \mathbf{1}_{p_i \equiv 3 \bmod 4}$, and $(D_2)_{ii} = \mathbf{1}_{p_i \equiv 3,5 \bmod 8}$.

- **Cross-Validation (`[C]`):**
  - Exact match with brute-force local Hilbert-symbol 2-descent on all $609$ odd squarefree $n \in [3, 1500)$: **$0$ mismatches**.
  - Parity law $s_2(E_n) \equiv (1 - w(E_n))/2 \pmod 2$ on all $405{,}286$ odd squarefree $n < 10^6$: **$0$ violations**.
  - Unconditional Tunnell check ($s_2(E_n) = 0 \implies \mathrm{rank}\,E_n(\mathbb{Q}) = 0 \implies 2A_n \ne B_n$) on all $405{,}286$ odd squarefree $n < 10^6$: **$0$ violations**.

### 4.2 Distribution vs. Heath-Brown (1994) & the $3 \nmid T(x)$ Elevation (`[C]` + `[R]`)

Heath-Brown's theoretical asymptotic limit (`[R]`, $c = \prod_{j=1}^\infty (1+2^{-j})^{-1} \approx 0.41942244$, $P_{\mathrm{HB}}(s_2 = r) = \frac{c}{2} \cdot 2^r / \prod_{j=1}^r (2^j - 1)$) vs. exact measurements ($n < 10^6$):

| $r$ | Heath-Brown Limit | All Odd Sqfree | Sqfree $3 \nmid n$ | Sqfree $3 \mid n$ | Collatz Images $T(x)$ |
|---:|---:|---:|---:|---:|---:|
| $0$ | $0.209711$ | $0.229707$ | $0.211101$ | $0.285523$ | $0.214712$ |
| $1$ | $0.419422$ | $0.432356$ | $0.421199$ | $0.465827$ | $0.426851$ |
| $2$ | $0.279615$ | $0.258889$ | $0.274333$ | $0.212558$ | $0.272665$ |
| $3$ | $0.079890$ | $0.067123$ | $0.078085$ | $0.034237$ | $0.072598$ |
| $4$ | $0.010652$ | $0.011370$ | $0.014541$ | $0.001855$ | $0.012612$ |
| $5$ | $0.000687$ | $0.000540$ | $0.000720$ | $0.000000$ | $0.000550$ |
| $6$ | $0.000022$ | $0.000015$ | $0.000020$ | $0.000000$ | $0.000012$ |

Because $3 \equiv 3 \pmod 8$ has $s_2(E_3) = 0$ (depressing $s_2$ whenever $3 \mid n$), the Collatz ejection of $3 \mid x$ ($3 \nmid T(x)$ for all $t \ge 1$) systematically **elevates** the mean 2-Selmer rank from $1.2112$ (generic odd $x < 10^6$) to $1.2433$ (Collatz images $T(x)$), bringing $T(x)$ much closer to Heath-Brown's asymptotic limit. The longest consecutive unconditional rank-0 ($s_2(E_{x_t}) = 0$) chain in $3x+1$ ($< 10^6$) has length **$7$**: `292779 -> 439169 -> 329377 -> 247033 -> 185275 -> 277913 -> 208435`.

### 4.3 Theorem 4 — Deterministic Quadratic-Reciprocity 2-Selmer Jump (`[P]` + `[C]`)

**Theorem 4 (`[P]`):** *For every odd integer $m \equiv 3, 5 \pmod 8$, let $x = 3m^2$. Then $s_2(E_x) = s_2(E_3) = 0$ (unconditionally rank $0$), whereas $T(x) = (9m^2 + 1)/2 \equiv 1 \pmod 8$ satisfies **$s_2(E_{T(x)}) \ge 2$** unconditionally.*

*Proof:* Every odd prime $p \mid (9m^2 + 1) = (3m)^2 + 1$ satisfies $(-1/p) = +1$, i.e. $p \equiv 1 \pmod 4$. Hence $D_{-1}(s(T(x))) = 0$, making $M = \begin{pmatrix} A & 0 \\ D_2 & A \end{pmatrix}$ block lower-triangular with $(0, \mathbf{1}) \in \ker(M)$ (since $A \mathbf{1} = 0$). Thus $s_2(E_{T(x)}) \ge 1$. Since $m \equiv 3, 5 \pmod 8 \implies m^2 \equiv 9 \pmod{16} \implies 9m^2 + 1 \equiv 2 \pmod{16} \implies T(x) \equiv 1 \pmod 8$, parity forces $s_2(E_{T(x)})$ to be even, hence $s_2(E_{T(x)}) \ge 2$. $\square$

*Verified `[C]` on all $118$ instances with $x, T(x) < 10^6$ (starting with $27 \to 41$, $75 \to 113$, $363 \to 545$):* $0$ violations, mean $s_2(E_{T(x)}) = 2.1525$, and $27/118 = \mathbf{22.88\%}$ are even-rank Tunnell-congruent ($2.16\times$ the $10.59\%$ baseline for $1 \bmod 8$).

### 4.4 Forensic Decomposition of the $-20.30\sigma$ Lag-1 2-Selmer Anti-Correlation (`[C]` + `[P]`)

At $N = 10^6$, unstratified lag-1 correlation of $s_2(E_x)$ shows a dramatic $20\sigma$ signal that **flips sign** on `3x-1` and **vanishes at lag 2**:

| Map | Lag-1 ALL ($r$, $z$) | Lag-1 $3 \nmid x$ ($r$, $z$) | Exact Mod-8 Markov Prediction $r_{\mathrm{mod}\,8}$ | Lag-2 ALL ($r$, $z$) |
|---|---|---|---|---|
| `3x+1` | $-0.03145$ ($z = -20.30$) | $-0.03556$ ($z = -18.74$) | $-0.04032$ | $+0.00165$ ($z = +1.02$) |
| `3x-1` | $+0.01291$ ($z = +8.33$) | $+0.02399$ ($z = +12.64$) | $+0.02493$ | $+0.00213$ ($z = +1.32$) |
| `5x+1` | $-0.00619$ ($z = -3.53$) | $-0.00498$ ($z = -2.32$) | $-0.02493$ *(window-attenuated)* | $+0.00005$ ($z = +0.03$) |

**Complete Explanation (`[P]`+`[C]`):** At finite $N = 10^6$, Heath-Brown's slow $O(1/\log\log N)$ convergence leaves a large residue-class offset on $3 \nmid n$: $\mu_1 = 1.673$, $\mu_3 = 0.719$, $\mu_5 = 1.325$, $\mu_7 = 1.281$. Under `3x+1`, the lowest class ($3 \bmod 8$) maps exclusively to $\{1, 5\} \bmod 8$ (high mean $1.50$), generating negative covariance; under `3x-1`, the highest class ($1 \bmod 8$) maps exclusively to $\{1, 5\} \bmod 8$, flipping the covariance sign to positive; at lag 2, $P^2 = \frac{1}{4}J_4$ erases all mod-8 covariance completely!

Stratifying `3x+1` ($3 \nmid x$, $n = 277{,}770$) across all $12$ nonempty $(x \bmod 8 \to T(x) \bmod 8)$ transitions yields $z$-scores in $[-2.24, +1.87]$ with Stouffer combined **$Z = -1.00$** ($p = 0.32$). Thus, beyond the mod-8 Markov transport and measure-zero loci like Theorem 4, the Legendre-symbol coupling from $3x_t + 1 = 2^{a_t} x_{t+1}$ produces **zero detectable bulk 2-Selmer correlation** (`|r| < 0.002`).

---

## Pillar 5 — Gate-0 Calibration & Global Obstruction Barrier Audit

### 5.1 Gate-0 Control Cycle Census (`3x+d`, $|d| \le 99$, and `5x+1`) (`[C]`)

Across $104$ primitive cycles of `3x+d` ($|d| \le 99$, $x_0 \le 2000$): $6$ are pure $w=+1$, $4$ are pure $w=-1$, $94$ are mixed $w$; $6$ are pure Tunnell-congruent ($2A = B$), $6$ are pure non-congruent ($2A \ne B$), and $0$ are pure even-rank congruent ($w=+1 \wedge 2A=B$). Notable Gate-0 countermodels:

| Control Map | Cycle | Root-Number Class | Tunnell Class | Exact Mechanism |
|---|---|---|---|---|
| `3x-1` | $\{5, 7\}$ | Pure $w=-1$ | Pure CN (`2A=B`) | Conjugate of $\{-5,-7\}$; $w=-1$ is `11`-free $\{1,2\}$ |
| `3x-1` | $\{17,25,37,55,41,61,91\}$ | Mixed $w$ | Mixed CN | Contains $41$ (even-rank CN) and $17$ (non-CN) |
| `3x+5` | $\{23, 37, 29\}$ | Pure $w=-1$ | Pure CN (`2A=B`) | $5 \times \{23/5, 37/5, 29/5\}$ ($d=5$ flips $w=+1 \to -1$) |
| `3x+13` | $\{319, 485, 367, 557, 421\}$ | Pure $w=-1$ | Pure CN (`2A=B`) | $13 \times \{319/13, \dots\}$ ($m=2, K=5$ rational cycle) |
| `3x+37` | $\{29, 31, 65\}$ | **Mixed $w$** | **Pure CN (`2A=B`)** | Bridges $w=-1$ ($29,31$) with even-rank CN $65$ ($w=+1$) |
| `3x+83` | $\{263,109,205,349,565,889,1375\}$ | **Mixed $w$** | **Pure CN (`2A=B`)** | Bridges $w=-1$ with even-rank CN $889 = 7 \cdot 127$ ($w=+1$) |
| `5x+1` | $\{17, 43, 27\}$ | **Pure $w=+1$** | **Pure Non-CN (`2A!=B`)** | $a=(1,3,3)$, $5^3 < 2^7$, nontrivial pure $w=+1$ integer cycle |

### 5.2 Honest Global Barrier Diagnosis (Test 280 — Fast-Kill)

1. **Why Pure $w = -1$ Collapses Completely (`[P]`):** Every periodic orbit in $\Sigma_- \setminus \{-1\}$ has $a_t \ge 3$ and therefore sits in $(0, 1/5]$ (e.g., $w = (3) \mapsto \{1/5\}$, $w = (3, 4) \mapsto \{11/119, 19/119\}$), disjoint from $\mathbb{Z}_{>0}$.
2. **Why Pure $w = +1$ Hits the Rhin/Baker Integrality Wall (`[P]`+`[C]`):** Every cyclically `11`-free word $w \in \{1, 2\}^K$ with $2^{2K-m} > 3^K$ produces a valid positive 2-adic rational cycle whose iterates ALL lie in $\{1, 3\} \bmod 8$ and exceed $1$ (e.g., $(1,2,2) \mapsto \{23/5, 37/5, 29/5\}$; $(1,2,1,2,2) \mapsto \{319/13, 485/13, 367/13, 557/13, 421/13\}$). Because no finite 2-adic congruence eliminates these periodic words, killing pure $w=+1$ cycles for all $K$ reduces directly to proving $D = 2^S - 3^K \nmid B'(w)$, which hits the same global integrality / linear-forms-in-logarithms wall as the general Collatz cycle problem.
3. **Why Global Root-Number / Tunnell / 2-Selmer Invariants Cannot Obstruct General Orbits (`[P]`+`[C]`):**
   - Exact 2-step mixing $P^2 = \frac{1}{4}J_4$ destroys all mod-8 / root-number memory after 2 steps.
   - Beyond mod 8, both normalized Tunnell defects ($z = +0.37$) and 2-Selmer ranks ($Z = -1.00$) are statistically independent across consecutive Collatz transitions.
   - Even pure-congruent cycles exist for mixed $w$ (`3x+37`, `3x+83`), and pure non-congruent cycles exist for `5x+1`.

**Final Recommendation:** Record **Continent 253 / Test 280** as **Stage-1 Fast-Killed** for global Collatz cycle/divergence obstruction (0 lines of Lean), retaining Theorems 1–4 as clean, self-contained unconditional arithmetic-dynamical theorems.

---

## Reproducibility Summary

All exact computations, C11 binaries (`gcc -O2 -Wall -Wextra -Werror -std=c11`), and Python exact-arithmetic scripts execute end-to-end via the companion `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary/script in **5.85 s total** with exit code `0`:
- `verify_monsky.py`: 609/609 exact match with local Hilbert-symbol 2-descent.
- `pillar1_subshifts.py`: Exact mod-8 transfer matrices, $P^2 = \frac{1}{4}J_4$, $\dim_H(\Sigma_\pm)$, pinched cone, Barina CF bounds, and 104-cycle Gate-0 census.
- `pillar1_wplus_search.c`: 2,051/2,051 rational 2-adic cycles verified; 7,248,642 canonical necklaces exhausted ($m \le 25$, $K \le 62$, $0$ hits).
- `pillar2_markov_orbits.c`: $10^6$ odd starts across 5 maps + $48.37$M full-trajectory odd steps.
- `pillar3_tunnell.c`: Exact $(A_n, B_n)$ census for all $500{,}000$ odd $n < 10^6$, pure-class chains, and stratified defect correlations.
- `pillar4_selmer.c` & `pillar5_audit.py`: Exact $s_2(E_n)$ for all $405{,}286$ odd squarefree $n < 10^6$, Theorem 4 (`118/118`), 12-stratum correlation audit, and rational barrier witnesses.

---

## Part II — Continent 254 (Test 281): State-Value $2$-Automatic & Base-$3$ Fractal Dynamics — The Collatz–Newman Phenomenon, Exact Carry-Transducer Thue–Morse/RS Correlations, and Unconditional Fractal Kills up to $\dim_H = 0.9752$

# Wave 147A-B — Continent 254 (Test 281): State-Value `2`-Automatic & Digit-Restricted Fractal Dynamics Under Collatz

> **Wave:** 147A-B (Continent `254`, Elimination Filter Test `281`)  
> **Scope:** State-value membership $x_t \in E$ and exact binary/ternary carry-transducer dynamics of $T(x) = (3x+1)/2^{v_2(3x+1)}$ (strictly distinct from Continent `227`'s parity-vector itineraries).  
> **Methodology:** Stage-1 exact-arithmetic C11 & Python proof construction + Gate-0 falsification across `3x-1`, `3x+5`, `5x+1`, and all `404` real primitive `3x ± d` cycles (`|d| <= 299`, `5,943` odd cycle nodes); `0` LOC Lean.  
> **Status:** All `10` verification modules replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero compiler warnings).

---

## Executive Summary

We map the exact boundary between **unconditionally killed automatic/digit-restricted fractal sets** and **unsealed positive-density parity-automatic sets** under the Syracuse map $T(x) = (3x+1)/2^{a_t}$.

**Headline results:**

1. **Exact Collatz–Newman Sign-Definiteness & Moser–de Bruijn Zero-Set Theorem (`Theorems 1A–1B`, `[P]` + `[C]`):** For every odd $x \ge 1$, trailing-zero invariance yields $t(T(x)) = -(-1)^{c(x)} = -(-1)^{a_t} t(3x)$, while for $3x - 1$ it collapses identically to $t(T_{3,-1}(x)) = -t(3x)$. By a completely elementary 4-adic induction (no external citation required), the Collatz–Newman partial sum $S_{\mathrm{CN}}(2M; 3, +1) = \sum_{1 \le x < 2M,\,\text{odd}} t(T(x)) = v_2(M)$ satisfies **$S_{\mathrm{CN}}(2M; 3, +1) \le 0$ for all $M \ge 1$** (100% Odious-dominated, never positive!), with exact fractal zero-set
   $$S_{\mathrm{CN}}(2M; 3, +1) = 0 \iff M \in 2 \cdot \mathrm{MdB} = \{0, 2\}_4 \quad (\text{exactly } 2^{m-1} \text{ zeros in } [1, 2^{2m-1}]).$$
   By contrast, $S_{\mathrm{CN}}(2M; 3, -1) = v_1(M) \le -1$ is **strictly negative** for every $M \ge 1$ (zero zeros, Coquet ratio in $[-0.796, -0.385]$ vs $[-0.460, 0]$ for $3x+1$), while $5x + 1$ breaks sign-definiteness completely (`120,039` positive vs `9,737` negative up to $2^{18}$, complex eigenvalues $\pm 5^{1/4}, \pm i 5^{1/4}$).
2. **Exact Spectral Vanishing of Lag-1 Correlations & `3x-1` Constant-`2` Collapse (`Theorem 1C`, `[P]` + `[C]`):** Both lag-1 state-value correlations vanish unconditionally—both overall and conditional on every $a_t = a \ge 1$—with exact matrix spectral radii $\rho_{\mathrm{TM}} = \sqrt{2} < 2$ ($O(N^{-1/2})$ decay) and $\rho_{\mathrm{RS}} = \rho_3 \approx 1.658967 < 2$ (unique real root of $\lambda^3 + \lambda^2 - 2\lambda - 4 = 0$, $O(N^{-0.2697})$ decay). Gate-0 uncovers a sharp eigen-projection split: for `3x-1`, the 12-state Rudin–Shapiro transducer hits the exact left eigenvector $u = e_0 + e_4 + e_7 + e_{11}$ ($\lambda = 1$) at step 3, proving $\sum_{1 \le x < 2^{k+1},\,\text{odd}} r(x)\,r(3x-1) = \mathbf{2}$ identically for all $k \ge 2$, whereas `3x+1` oscillates as $\Theta((-1)^k \rho_3^k)$. Verified on `2,000,000` real Syracuse steps at $x_0 \sim 2^{48}$ across lags $r = 1 \dots 5$ (`|z| <= 1.28`).
3. **Four-Mechanism Unconditional Binary Fractal Kills Up to $\dim_H = 0.9752$ (`Theorems 2A–2D`, `[P]` + `[C]`):**
   - **1-Step Collapse (`Theorem 2A`):** Both **Moser–de Bruijn** ($\dim_H = 0.5000$) and **`11`-free** ($\dim_H = 0.6942$) satisfy $T(x) \in E \iff x = (4^r - 1)/3 \implies T(x) = 1$ (zero confined steps above $1$!).
   - **5-Line Mod-16/64 `2`-Adic Potential (`Theorem 2B`):** **`111`-free** ($\dim_H = 0.879146$) is unconditionally killed by a 3-valued integer potential $\Phi(x \bmod 16) \in \{0, 1, 2\}$ certifying $a_t + \Phi(T(x)) - \Phi(x) \ge 2 > \log_2 3$ everywhere ($X_0 = 1$, zero finite check needed; Gate-0: **all `3/3`** primitive `5x+1` cycles and `17/404` `3x±d` cycles live 100% inside `111`-free!).
   - **Exact `2`-Adic Phase Transition at $k = 3 \to 4$ (`Theorem 2B'`):** The exact `2`-adic 3-cycle $(-19/11, -23/11, -29/11)$ ($\mu = 4/3 < \log_2 3$, max 1-run `3`) seals off all finite mod-$2^m$ `2`-adic kills for `1111`-free, while $-1$ and $(-5, -7)$ seal them off for `0^k`-free.
   - **MSB Carry-Wall Kills (`Theorem 2C`):** **Baum–Sweet** ($\dim_H = 0.6942$) has **zero** $a_t = 1$ self-transitions on $\mathbb{N}_+$ (4-line proof; Gate-0: `5x+1 {1,3}` and `4/404` `3x±d` cycles live inside BS!), and **`00`-free** ($\dim_H = 0.6942$) kills all non-Mersenne $a_t = 1$ transitions in 1 step and Mersenne in $\le 2$ steps (Gate-0: `3x-1 {5,7}` lives inside `00`-free!).
   - **Universal Subword-Exclusion Circle-Covering Theorem (`Theorem 2D`):** Because $2^{-a_t}$ preserves the binary mantissa $\alpha_t \in [1, 2)$, every forbidden-substring fractal $E_w$ ($\dim_H \to 1$) is forced into its forbidden leading-bit arc by irrational rotation $\theta \mapsto \theta + \log_2 3 \pmod 1$. Interval-certified unconditional kills (zero Baker/Rhin/Barina): **`000`-free** ($\dim_H = 0.8791$, $L=11, X_0=128$), **`1111`-free** ($\dim_H = 0.9468$, $L=16, X_0=256$), **`0000`-free** ($L=16, X_0=256$), **`11111`-free** ($\dim_H = 0.9752$, $L=40, X_0=1000$), and **`00000`-free** ($L=40, X_0=1000$).
4. **Cobham-Orthogonal Base-3 Cantor Kills (`Theorems 3A–3C`, `[P]` + `[C]`):** All three $\dim_H = \log_3 2 \approx 0.6309$ base-3 digit-restricted sets—**`{0,1}_3`** (Erdős set), **`{0,2}_3`** (middle-third Cantor), and **`{1,2}_3`** (zero-free base-3)—contain **zero nontrivial cycles and zero divergent orbits** of `3x+1`, via exact mod-3 and 2-state base-3 division-by-2 transducers ($X_0 = 1$). On `{0,1}_3`, $a_t = 1, 3, 4, 5, 7, 9, \dots$ are all strictly empty (`a_t = 2` is exactly $3x+1 \in (\texttt{0}^*\texttt{11})^{2m+1}$). Gate-0: **`3x-1 {5,7}` = `{(12)_3, (21)_3}`** lives 100% inside `{1,2}_3`, and **`5x+1 {1,3}`** lives 100% inside `{0,1}_3`!
5. **`404`-Cycle Audit, `14`-Sigma Newman Cycle Bias, & Disjoint-Slot $\mathbb{F}_2$-Basis Parity Barrier (`Theorem 4A`, `[P]` + `[C]` + `[H]`):** Across all `404` real primitive `3x ± d` cycles (`5,943` odd nodes), only **`40.89%`** of nodes are Evil (`z = -14.05`), splitting sharply by our Pillar 1 Newman branch into **`44.86%`** ($d \equiv 1 \pmod 3$, $v_2$-branch) vs **`37.96%`** ($d \equiv 2 \pmod 3$, $v_1$-branch, $z_{\mathrm{diff}} = 5.36\sigma$), yielding **`23/404` Pure Odious vs `2/404` Pure Evil cycles** (`11.5x` asymmetry!). Meanwhile, all four `50%`-density parity sets (`Evil`, `Odious`, `RS+`, `RS-`) exhibit empirical step survival $\hat{\lambda} = 0.5000 \pm 0.0004$ (`2M` starts) and are **provably unsealed** by any finite-horizon or `2`-adic automaton via our constructive **Disjoint-Slot $\mathbb{F}_2$-Basis Parity Barrier** (full $\mathbb{F}_2$-rank verified through dimension `31`; explicit `656.84x`-growing all-$a_t=1$ length-16 witnesses in all four sets).

---

## Epistemic Tags

- `[P]` Proved mathematically with complete self-contained derivation.
- `[C]` Verified computationally in exact integer/`fractions.Fraction` arithmetic or strict C11 (`-O2 -Wall -Wextra -Werror -std=c11`).
- `[R: ...]` External mathematical reference.
- `[H]` Heuristic / structural barrier synthesis.

---

## 1. Pillar 1 — Exact Carry-Transducer, Collatz–Newman Phenomenon, & Lag-1 Correlations

### Theorem 1A (Trailing-Zero Invariance & Binary Carry-Count Identity) `[P]` + `[C]`

Let $s_2(n)$ be the binary digit sum, $t(n) = (-1)^{s_2(n)}$ the Thue–Morse sign (`+1` Evil, `-1` Odious), $s_{11}(n)$ the count of overlapping `11` blocks in binary, and $r(n) = (-1)^{s_{11}(n)}$ the Rudin–Shapiro sign. For every odd integer $x \ge 1$ and $2^{a_t} T(x) = 3x + 1$:
1. $s_2(T(x)) = s_2(3x + 1)$ and $s_{11}(T(x)) = s_{11}(3x + 1)$, hence $t(T(x)) = t(3x + 1)$ and $r(T(x)) = r(3x + 1)$.
2. Let $c(x) = \sum_{k \ge 1} \gamma_k$ be the total number of binary carries generated by adding $x + 2x + 1$ (with initial carry $\gamma_0 = 1$ at bit $0$, and bit recurrence $b_k + b_{k-1} + \gamma_k = d_k + 2\gamma_{k+1}$, $\gamma_{k+1} \in \{0, 1\}$). Then $s_2(3x+1) = 2 s_2(x) + 1 - c(x)$ and $s_2(3x+1) = s_2(3x) - a_t + 1$, giving
   $$t(T(x)) = -(-1)^{c(x)} = -(-1)^{a_t}\, t(3x).$$
3. **Gate-0 `3x-1` Contrast:** Since $3x$ is odd, subtracting $1$ clears bit $0$ with zero borrows: $s_2(3x - 1) = s_2(3x) - 1$, hence
   $$t(T_{3,-1}(x)) = -t(3x) \quad \text{identically for every odd } x \ge 1.$$

**Proof `[P]`:** Dividing by $2^{a_t}$ removes trailing `0` bits, leaving both `1`-count and overlapping `11`-count invariant. Summing $b_k + b_{k-1} + \gamma_k = d_k + 2\gamma_{k+1}$ over $k \ge 0$ gives $2 s_2(x) + 1 + c(x) = s_2(3x+1) + 2 c(x)$, so $s_2(3x+1) \equiv 1 + c(x) \pmod 2$. Since $v_2(3x+1) = a_t$, $3x$ ends in `0` followed by $a_t$ ones; adding $1$ turns those $a_t$ ones into a single `1` and $a_t$ zeros, so $s_2(3x+1) = s_2(3x) - a_t + 1$. For $3x-1$, bit $0$ of $3x$ is `1`, so $s_2(3x-1) = s_2(3x) - 1$. $\square$

**Verification `[C]`:** Checked exhaustively on all `10,000` odd $x < 20{,}000$ in `p1_newman_corr.py`: `0` errors.

---

### Theorem 1B (Collatz–Newman Sign-Definiteness & Moser–de Bruijn Zero-Set Theorem) `[P]` + `[C]`

For $c \in \{0, 1, 2\}$ and $M \ge 0$, define $v_c(M) = \sum_{m=0}^{M-1} t(3m + c)$. Splitting $n = 2m + b$ ($b \in \{0, 1\}$) yields the exact minimal 3-state LSB-to-MSB carry-transducer matrices
$$M_0 = \begin{pmatrix} 1 & 0 & 0 \\ -1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix}, \qquad M_1 = \begin{pmatrix} 0 & -1 & 0 \\ 0 & 0 & 1 \\ 0 & 0 & -1 \end{pmatrix}, \qquad M = M_0 + M_1 = \begin{pmatrix} 1 & -1 & 0 \\ -1 & 0 & 1 \\ 0 & 1 & -1 \end{pmatrix},$$
with characteristic polynomial $\det(\lambda I - M) = \lambda(\lambda^2 - 3)$ (eigenvalues $\pm \sqrt{3}, 0$) and $M^2 = 3I - J$, giving Coquet–Newman exponent $\alpha = \log_4 3 \approx 0.792481$ `[R: Newman 1969; Coquet 1983]`.

For odd $x = 2m + 1$, $3(2m+1) + 1 = 2(3m+2)$ and $3(2m+1) - 1 = 2(3m+1)$, hence:
$$S_{\mathrm{CN}}(2M; 3, +1) = \sum_{\substack{1 \le x < 2M \\ x \text{ odd}}} t(T(x)) = v_2(M), \qquad S_{\mathrm{CN}}(2M; 3, -1) = v_1(M), \qquad S_{\mathrm{CN}}(2M; 3, +5) = v_1(M+1) + 1.$$

Then **unconditionally for every integer $M \ge 1$**:
1. **(`3x + 1` Weak Sign-Definiteness & Exact Zero-Set):** $S_{\mathrm{CN}}(2M; 3, +1) = v_2(M) \le 0$ for all $M \ge 1$ (never Evil-dominated!), and
   $$S_{\mathrm{CN}}(2M; 3, +1) = 0 \iff M \in 2 \cdot \mathrm{MdB} = \left\{\sum_{i \in S} 2 \cdot 4^i : S \subset \mathbb{Z}_{\ge 0} \text{ finite nonempty}\right\}$$
   (base-4 digits in $\{0, 2\}$). At powers of $2$: $v_2(2^{2m-1}) = \mathbf{0}$ and $v_2(2^{2m}) = -2 \cdot 3^{m-1}$ ($m \ge 1$).
2. **(`3x - 1` Strict Sign-Definiteness):** $S_{\mathrm{CN}}(2M; 3, -1) = v_1(M) \le -1$ for all $M \ge 1$ (**zero** zeros!), with $v_1(2^k) = -2 \cdot 3^{\lfloor (k-1)/2 \rfloor}$ ($k \ge 1$).
3. **Alternating Dyadic-Band Contrast:** On $[2^{2m}, 2^{2m+1})$, `3x+1` carries deterministic Odious excess $-2 \cdot 3^{m-1}$ while `3x-1` is **identically balanced (`0`)**; on $[2^{2m+1}, 2^{2m+2})$, `3x+1` flips to Evil excess $+2 \cdot 3^{m-1}$ (cancelling back to $0$ at $2^{2m+2}$) while `3x-1` plunges by $-4 \cdot 3^{m-1}$.

**Complete Self-Contained Proof `[P]`:** Let $\delta(N) = \sum_{n=0}^{N-1} t(n)$, which equals $0$ for even $N$ (since $t(2j) + t(2j+1) = 0$) and $t(N-1)$ for odd $N$. From $M^2 = 3I - J$, $v_c(4k) = 3 v_c(k) - \delta(3k)$. Evaluating the three remainder terms $3(4k+j)+2$ ($j=0,1,2$) using $t(4u+2) = -t(u)$, $t(4u+1) = -t(u)$, $t(4u) = t(u)$ and $v_2(k+1) - v_2(k) = t(3k+2)$ yields exact 4-adic recurrences:
- For **even $k$** ($\delta(3k) = 0$, $t(3k) + t(3k+1) = 0$): $v_2(4k) = 3 v_2(k)$, $v_2(4k+1) = 3 v_2(k) - t(3k)$, $v_2(4k+2) = 3 v_2(k)$, $v_2(4k+3) = 2 v_2(k) + v_2(k+1)$.
- For **odd $k$** ($\delta(3k) = t(3k-1) = v_2(k) - v_2(k-1)$, $-t(3k+1) = t(3k+2)$): $v_2(4k) = 2 v_2(k) + v_2(k-1)$, $v_2(4k+1) = 3 v_2(k)$, $v_2(4k+2) = 2 v_2(k) + v_2(k+1)$, $v_2(4k+3) = v_2(k) + 2 v_2(k+1)$.

Base cases $M \in \{0, 1, 2, 3\}$ give $v_2 = (0, -1, 0, -1)$, matching $\{0, 2\}_4$. By strong induction for $k \ge 1$: if $k$ is odd then $v_2(k) \le -1$, making all four $v_2(4k+r) \le -1$. If $k$ is even: $v_2(4k) = v_2(4k+2) = 3 v_2(k) \le 0$ with equality iff $k \in \{0, 2\}_4$ iff $4k, 4k+2 \in \{0, 2\}_4$; $v_2(4k+3) = 2v_2(k) + v_2(k+1) \le -1$ (since $k+1$ is odd); and for $v_2(4k+1) = 3 v_2(k) - t(3k)$, either $v_2(k) \le -1$ (giving $\le -2$) or $v_2(k) = 0$, in which case $k = \sum_{i \in S} 2 \cdot 4^i$ so $3k = \sum_{i \in S} (2^{2i+1} + 2^{2i+2})$ has **pairwise disjoint binary bits**, forcing $s_2(3k) = 2|S|$ even, hence $t(3k) = +1$ and $v_2(4k+1) = -1 < 0$.

For $v_1(M)$, the analogous exact 4-adic recurrences are (even $k$): $3 v_1(k)$, $3 v_1(k) - t(3k)$, $v_1(k) + 2 v_1(k+1)$, $3 v_1(k+1)$; (odd $k$): $3 v_1(k) + t(3k)$, $3 v_1(k)$, $2 v_1(k) + v_1(k+1)$, $v_1(k) + 2 v_1(k+1)$. With base cases $v_1(1..4) = (-1, -2, -3, -2) \le -1$, every branch gives $\le -2 < 0$, proving $v_1(M) \le -1$ for all $M \ge 1$. $\square$

**Gate-0 Calibration & Coquet Extrema (`N <= 2^18`, `131,072` odd inputs) `[C]`:**

| System | Transducer $\chi(\lambda)$ | Top $|\lambda|$ | Pos / Zero / Neg (`N <= 2^18`) | Coquet Ratio $S_{\mathrm{CN}}/N^{\log_4 3}$ on $[2^{12}, 2^{18}]$ |
|---|---|---:|---:|---:|
| **`3x + 1`** | $\lambda(\lambda^2 - 3)$ | $\sqrt{3} = 1.7321$ | `0 / 256 / 130,816` | $[-0.459673,\; 0.000000]$ |
| **`3x - 1`** | $\lambda(\lambda^2 - 3)$ | $\sqrt{3} = 1.7321$ | `0 / 0 / 131,072` | $[-0.796133,\; -0.384900]$ |
| **`3x + 5`** | $\lambda(\lambda^2 - 3)$ | $\sqrt{3} = 1.7321$ | `0 / 0 / 131,072` | $[-0.796026,\; -0.384183]$ |
| **`5x + 1`** | $\lambda(\lambda^4 - 5)$ | $5^{1/4} = 1.4953$ | `120,039 / 1,296 / 9,737` | sign-indefinite ($\alpha = \log_{16} 5 = 0.5805$) |

Verified in `p1_newman_corr.py` & `p1_deep_check.py`: `0` identity errors across all 4-adic recurrences and exact match of all `32` zeros in $M \le 2048$ (and `256 = 2^8` zeros in $M \le 2^{17}$) with $\{0, 2\}_4$.

---

### Theorem 1C (Exact Spectral Vanishing of Lag-1 Correlations & `3x-1` Constant-`2` Collapse) `[P]` + `[C]`

1. **Thue–Morse Lag-1 (`q = 3`):** Summing $t(n) t(3n + c)$ over $n < 2^k$ is governed by $A_{\mathrm{TM}} = M_0 - M_1$, with exact characteristic polynomial $\lambda^3 - 2\lambda^2 + 3\lambda - 2 = (\lambda - 1)(\lambda^2 - \lambda + 2)$ and spectral radius $\rho_{\mathrm{TM}} = \sqrt{2} < 2$. Hence **unconditionally**,
   $$R_{\mathrm{TM}}(1) = \lim_{N \to \infty} \frac{1}{N/2} \sum_{\substack{1 \le x < N \\ x \text{ odd}}} t(x)\, t(T(x)) = \mathbf{0}, \qquad \text{decay rate } O(N^{-1/2}),$$
   both unconditionally and conditional on every fixed valuation $a_t = a \ge 1$ (and for `3x-1`, `3x+5`, `5x+1`; for $q=5$, $\rho_{\mathrm{TM}}(5) \approx 1.521380 < 2$).
2. **Rudin–Shapiro Lag-1 (`q = 3`, exact 12-state transducer):** Tracking states $(c, b_x, b_y) \in \{0, 1, 2\} \times \{0, 1\}^2$ via $f_{c, b_x, b_y}(N) = \sum_{n < N} r(2n + b_x)\, r(2(3n + c) + b_y)$ produces a $12 \times 12$ integer matrix $A_{\mathrm{RS}}$ with exact characteristic polynomial
   $$\det(\lambda I - A_{\mathrm{RS}}) = \lambda^8 (\lambda - 1)(\lambda^3 - \lambda^2 - 2\lambda + 4).$$
   Its largest eigenvalue is $-\rho_3 \approx -1.65896703 < 2$ (next pair $|\lambda| \approx 1.552784$, then $\lambda = 1$). Hence **unconditionally**,
   $$R_{\mathrm{RS}}(1) = \lim_{N \to \infty} \frac{1}{N/2} \sum_{\substack{1 \le x < N \\ x \text{ odd}}} r(x)\, r(T(x)) = \mathbf{0}, \qquad \text{decay rate } O(N^{\log_2(\rho_3/2)}) = O(N^{-0.269715}),$$
   both unconditionally and conditional on every fixed $a_t = a \ge 1$ (since fixing $a_t = a$ restricts $x = 2^{a+1} m + r_a$, factoring $r(x) = r(r_a) r(2m + \mathrm{top}(r_a))$ into a single state of $A_{\mathrm{RS}}$). For $q = 5$ (20 states), $\rho_{\mathrm{RS}}(5) \approx 1.549921 < 2$.
3. **Gate-0 Exact Eigen-Projection Collapse (`3x-1` vs `3x+1`):** The `3x-1` state is $i = 6 = (c=1, b_x=1, b_y=0)$. Exact matrix multiplication proves $u = e_6 A_{\mathrm{RS}}^3 = e_0 + e_4 + e_7 + e_{11}$ satisfies $u A_{\mathrm{RS}} = u$ (exact left eigenvector for $\lambda = 1$, orthogonal to the $-\rho_3$ cubic eigenspace!), with $(e_6 A_{\mathrm{RS}}^2) \cdot v(1) = u \cdot v(1) = \mathbf{2}$. Consequently,
   $$\sum_{\substack{1 \le x < 2^{k+1} \\ x \text{ odd}}} r(x)\, r(3x - 1) = \mathbf{2} \quad \text{identically for ALL } k \ge 2 \quad \bigl(O(N^{-1})\text{ decay}\bigr),$$
   whereas $\sum_{1 \le x < 2^{k+1},\,\text{odd}} r(x)\, r(3x+1)$ grows as $\Theta((-1)^k \rho_3^k)$ (taking values $0, -2, -4, -10, -12, -18, -4, +6, +68, +94, +204$ at $k = 2 \dots 12$).

**Empirical Cross-Check on `2,000,000` Real Syracuse Steps (`x_0 ~ 2^{48}`, `p1_syracuse_emp.c`) `[C]`:**

| System | Lag $r=1$ ($R_{\mathrm{TM}} / R_{\mathrm{RS}}$) | Lag $r=2$ | Lag $r=3$ | Lag $r=4$ | Lag $r=5$ | Cond. $a=1$ ($n \approx 10^6$) |
|---|---|---|---|---|---|---|
| **`3x + 1`** | `-0.00061` ($z=-0.86$) / `+0.00018` ($z=+0.25$) | `z=-0.31 / +0.97` | `z=+0.70 / -0.43` | `z=+0.32 / +0.62` | `z=+1.28 / -0.29` | `z=-1.66 / +0.30` |
| **`3x - 1`** | `+0.00125` ($z=+1.76$) / `-0.00011` ($z=-0.16$) | `z=-1.66 / +2.20` | `z=-0.06 / -1.32` | `z=+0.97 / -0.78` | `z=-0.07 / +0.02` | `z=+0.43 / -0.63` |
| **`5x + 1`** | `-0.00081` ($z=-1.15$) / `-0.00061` ($z=-0.87$) | `z=-0.15 / +0.98` | `z=+0.04 / -0.29` | `z=-0.19 / +0.13` | `z=+1.03 / +0.78` | `z=-0.16 / -0.65` |

Moreover, on $[2^{48}, 2^{49})$, our Theorem 1B exact deterministic Odious excess is $-2 \cdot 3^{23}/2^{47} = -0.001338$ for `3x+1` (observed `E[t(T(x0))] = -0.000810`, within $0.75\sigma$) and identically `0` for `3x-1` (observed `+0.000318`, $z = +0.45$).

---

## 2. Pillar 2 — Unconditional Kills & Exact Phase Transitions in Binary `2`-Automatic Fractals

We uncover a **four-tier hierarchy of distinct kill mechanisms** across binary automatic sets, with Hausdorff dimension climbing all the way toward $1$.

### Theorem 2A (Exact 1-Step Collapse for Moser–de Bruijn & `11`-Free) `[P]` + `[C]`

Let $E$ be either the **Moser–de Bruijn** set ($\sum c_i 4^i$, $c_i \in \{0, 1\}$, $\dim_H = 0.5000$) or the **`11`-free** binary set ($\dim_H = \log_2 \varphi \approx 0.694242$). For **every** odd $x \in E$:
$$T(x) \in E \iff x = \frac{4^r - 1}{3} \quad (r \ge 1), \quad \text{in which case } T(x) = 1.$$
Hence **no nontrivial confined step above $1$ exists anywhere in $\mathbb{N}_+$** (unconditional kill of all nontrivial cycles and divergent orbits).

**Proof `[P]`:** Since $\mathrm{MdB} \subset \text{`11`-free}$, it suffices to prove the `11`-free case. If $x$ is `11`-free, then $x$ and $2x$ have disjoint `1`-bits, so $3x = x + 2x$ generates **zero carries**, replacing every `1` at bit $j$ by `11` at bits $(j, j+1)$. Let $r \ge 1$ be maximal such that $x \equiv (4^r - 1)/3 \pmod{4^r}$. Adding $1$ clears the bottom $2r$ ones of $3x$ and places a carry `1` at bit $2r$, where bit $2r$ and bit $2r+1$ of $3x$ are both `0` (as bit $2r$ and bit $2r-1$ of $x$ are `0`). Thus $a_t = 2r$ and every higher `1`-bit $j > 2r$ of $x$ still appears as `11` in $T(x)$. Hence $T(x)$ is `11`-free iff $x$ has no `1`-bit above $2r-2$, i.e. $x = (4^r - 1)/3$ and $T(x) = 1$. $\square$

**Verification `[C]`:** In `p2_census.c` across all odd $x < 2^{24}$, BOTH `MdB` (`2,047` odd members) and `11`-free (`46,367` odd members) have **literally `11` one-step survivors**—the exact `11` numbers $(4^r-1)/3$ for $r = 2 \dots 12$—with `maxLen = 1`, `a1_stay = 0`. Gate-0: `3x+17 {1, 5}` lives in `MdB` and `11`-free; `3x+145 {1, 37}` also lives in `11`-free.

---

### Theorem 2B (5-Line Mod-16/64 Potential Kill of `111`-Free, $\dim_H = 0.879146$) `[P]` + `[C]`

The `111`-free binary set ($\dim_H = \log_2 \tau_3 \approx 0.879146$, where $\tau_3^3 = \tau_3^2 + \tau_3 + 1$) contains **zero nontrivial cycles and zero divergent orbits** of `3x+1`.

**Proof `[P]`:** On odd `111`-free integers ($x \not\equiv 7, 15 \pmod{16}$), define the 3-valued potential
$$\Phi(x) = \begin{cases} 0 & x \equiv 11 \pmod{16}, \\ 1 & x \equiv 1, 3, 9 \pmod{16}, \\ 2 & x \equiv 5, 13 \pmod{16}. \end{cases}$$
We verify $a_t + \Phi(T(x)) - \Phi(x) \ge \mathbf{2}$ at every `111`-free step $x \to T(x)$:
1. $x \equiv 11 \pmod{16}$ ($\Phi=0, a_t=1$): $T(16k+11) = 24k + 17 \equiv 1, 9 \pmod{16} \implies \Phi(T(x)) = 1$, sum $= 1 + 1 - 0 = 2$.
2. $x \equiv 3 \pmod{16}$ ($\Phi=1, a_t=1$): $T(16k+3) = 24k + 5 \equiv 5, 13 \pmod{16} \implies \Phi(T(x)) = 2$, sum $= 1 + 2 - 1 = 2$.
3. $x \equiv 1 \pmod{16}$ ($\Phi=1, a_t=2$): $T(16k+1) = 12k + 1 \equiv 1 \pmod 4 \implies \Phi(T(x)) \ge 1$, sum $\ge 2 + 1 - 1 = 2$.
4. $x \equiv 9 \pmod{16}$ ($\Phi=1, a_t=2$): $T(16k+9) = 12k + 7$. For $k \equiv 0, 2 \pmod 4$, $T(x) \equiv 7, 15 \pmod{16}$ (ends in `111`, forbidden); for $k \equiv 3 \pmod 4$, $x \equiv 57 = \texttt{111001}_2 \pmod{64}$ (contains `111`, forbidden!). Only $k \equiv 1 \pmod 4$ survives, giving $T(x) \equiv 3 \pmod{16}$ ($\Phi=1$), sum $= 2 + 1 - 1 = 2$.
5. $x \equiv 5 \pmod{16}$ ($\Phi=2, a_t \ge 4$): sum $\ge 4 + 0 - 2 = 2$.
6. $x \equiv 13 \pmod{16}$ ($\Phi=2, a_t = 3$): $T(16k+13) = 6k + 5 \equiv 11 \pmod{16} \iff k \equiv 1 \pmod 4 \iff x \equiv 29 = \texttt{011101}_2 \pmod{64}$ (contains `111`, forbidden!). Hence $\Phi(T(x)) \ge 1$ and sum $\ge 3 + 1 - 2 = 2$.

Telescoping along any `111`-free orbit of length $L$ yields $\sum_{t=0}^{L-1} a_t \ge 2L - 2$. For any cycle of length $K$, $S \ge 2K \implies 4^K \le 2^S = 3^K \prod(1 + 1/(3x_t)) \le 4^K$ with equality iff $x_t \equiv 1$. For any divergent orbit ($x_t \to \infty$), eventually $x_t \ge 3$ so $\log_2 x_L - \log_2 x_{t_0} \le (L-t_0)(\log_2(10/3) - 2) + 2 \to -\infty$, contradiction. $\square$

**Gate-0 Calibration (`p2_binary_fractals.py`, `p4_cycles_audit.c`) `[C]`:**
- `p2_phase_transition.py` independently verifies all `102` edges of the 20-state mod-64 graph (`min slack = 0`).
- Under **`5x+1`**, **ALL THREE** primitive cycles (`{1,3}`, `{13,33,83}`, `{17,43,27}`) live **100% inside `111`-free**!
- Across `404` real `3x±d` cycles, **`17/404`** live 100% inside `111`-free (e.g., `3x+7 {5,11}`, `3x+23 {5,19}`, `3x+25 {17,19,41,37}`).

---

### Theorem 2B' (Exact `2`-Adic Phase Transition at $k = 3 \to 4$) `[P]` + `[C]`

No finite mod-$2^m$ `2`-adic Karp automaton can achieve $\mu^* > 4/3$ on `1111`-free ($\dim_H = 0.946777$), nor $\mu^* > 1$ on `0^k`-free ($k \ge 2$).

**Proof `[P]` + `[C]`:**
1. The exact `2`-adic 3-cycle of `3x+1` with valuation word $w = (1, 1, 2)$ ($\mu = 4/3 < \log_2 3$),
   $$x_0 = -\frac{19}{11}, \qquad x_1 = -\frac{23}{11}, \qquad x_2 = -\frac{29}{11},$$
   has repeating 10-bit `2`-adic period (`0001011101` and cyclic shifts, LSB-first) whose maximum run of `1`s is **3** and maximum run of `0`s is **3** (`p2_phase_transition.py`). Hence the entire cycle lies in the `2`-adic closure of `1111`-free (and `0000`-free), forcing $\mu^*(G_m) \le 4/3$ for every $m \ge 1$.
2. Under two's-complement negation $x \mapsto -x$ in $\mathbb{Z}_2$, `3x+1` conjugates to `3x-1` while flipping `0 <-> 1` above the lowest `1`. Consequently, $-1 = \dots 1111_2$ (self-loop $a_t = 1$) lives in the `2`-adic closure of every `0^k`-free set and of Baum–Sweet (and $(-5, -7)$ with $\mu = 3/2$ lives in `000`-free), forcing $\mu^*_{\mathbb{Z}_2} = 1$ on `3x+1` while `3x-1` kills `00`-free ($\mu^* = 2$) and `000`-free ($\mu^* = 9/5 = 1.800$) in $\mathbb{Z}_2$! $\square$

---

### Theorem 2C (Archimedean MSB Carry-Wall Kills: Baum–Sweet & `00`-Free) `[P]` + `[C]`

Even though $-1 = \dots 1111_2$ blocks all pure `2`-adic suffix kills ($\mu^*_{\mathbb{Z}_2} = 1$), finite binary length on $\mathbb{N}_+$ unconditionally kills **both Baum–Sweet** ($\dim_H = 0.694242$) **and `00`-free** ($\dim_H = 0.694242$) for `3x+1`:

1. **Baum–Sweet (`BS`, zero odd-length zero-runs):** Every odd $x \in \mathrm{BS}$ with $a_t = 1$ ($x \equiv 3 \pmod 4$) exits `BS` in **1 single step**, hence every confined step satisfies $a_t \ge 2$ and $T(x) \le (3x+1)/4 < x$ ($x > 1$).
   - **Proof `[P]`:** Write $x = M \cdot 2^r + (2^r - 1)$ where $r \ge 2$ is the trailing `1`-run length. Either $M = 0$ (all ones) or the zero-run above the trailing $1^r$ has even length $\ge 2$, so $4 \mid M$. In both cases $3M \cdot 2^{r-1} \equiv 0 \pmod{2^{r+1}}$, so bits $0 \dots r$ of $T(x) = 3M \cdot 2^{r-1} + 2^r + (2^{r-1} - 1)$ are exactly `1`, `0`, followed by $r-1 \ge 1$ ones (`101...1`)—an isolated single `0`! Thus $T(x) \notin \mathrm{BS}$. $\square$
   - **Dual `3x-1` Note & `5x+1` Gate-0 `[P]` + `[C]`:** Under `3x-1`, $a_t = 1 \iff x \equiv 1 \pmod 4$, so $x \in \mathrm{BS}$ ($x > 1$) has $x = M \cdot 2^{2m+1} + 1$ ($M$ odd, $m \ge 1$), giving $T_{3,-1}(x) = 3M \cdot 2^{2m} + 1$ with **$2m - 1$ (odd)** zeros above bit $0$, so `BS` also has zero $a_t=1$ self-transitions under `3x-1`! Under `5x+1`, however, **`{1, 3}` is a live cycle 100% inside `BS`** (`196` $a_t=1$ survivors below $2^{21}$), and **`4/404`** `3x±d` cycles (`3x+11 {1,7}`, `3x+55 {7,19}`, `3x+203 {1,103}`, `3x+247 {7,67}`) live inside `BS`.
2. **`00`-Free:** Every non-Mersenne odd $x \in \text{`00`-free}$ with $a_t = 1$ exits `00`-free in **1 step**, and every Mersenne $x = 2^r - 1$ ($r \ge 3$) exits in **2 steps** (while $x = 3 \to 5 \to 1$). Hence zero nontrivial cycles and zero divergent orbits!
   - **Proof `[P]`:** If $x$ is not $2^r - 1$, then above its trailing $r \ge 2$ ones it must have `10` (no `00`), so $x = M \cdot 2^{r+2} + 2^{r+1} + (2^r - 1)$, giving $T(x) = (3M+2) \cdot 2^{r+1} + (2^{r-1} - 1)$, which has **`00` at bits $(r-1, r)$** $\implies T(x) \notin \text{`00`-free}$. If $x = 2^r - 1$ ($r \ge 3$), then $T(x) = 101^{r-1}_2$ has trailing $r-1 \ge 2$ ones preceded by `10`, so $T^2(x)$ has `00` at bits $(r-2, r-1)$ and exits! $\square$
   - **Gate-0 `[C]`:** Under `3x-1`, the real cycle **`{5, 7}`** lives 100% inside `00`-free (`7/404` `3x±d` cycles and `5x+1 {1,3}` live inside `00`-free!).

---

### Theorem 2D (Universal Subword-Exclusion Circle-Covering Theorem — Breaking the `2`-Adic Barrier) `[P]` + `[C]`

**Theorem (`[P]`):** For **every** non-empty finite binary word $w \in \{0, 1\}^k$ (yielding fractal sets $E_w$ of Hausdorff dimension arbitrarily close to $1$), the set $E_w$ of positive integers avoiding $w$ in binary contains **zero divergent orbits** and **at most finitely many cycles** of $T_{3,d}(x) = (3x+d)/2^{a_t}$ (for any fixed odd $d$).

**Proof `[P]`:** Dividing by $2^{a_t}$ leaves the fractional logarithm $\theta_t = \{\log_2 x_t\} \in \mathbb{T} = [0, 1)$ invariant, so for every step $x_t \to x_{t+1}$,
$$\theta_{t+1} \equiv \theta_t + \log_2 3 + \log_2\!\left(1 + \frac{d}{3 x_t}\right) \pmod 1.$$
Let $U_w \subset \mathbb{T}$ be the open union of $\log_2$-arcs $( \log_2(p/2^B), \log_2((p+1)/2^B) )$ over all $(B+1)$-bit prefixes $p \in [2^B, 2^{B+1})$ containing $w$. Any integer $x \ge 2^B$ with $\{\log_2 x\} \in U_w$ must begin with $p$ in binary, hence $x \notin E_w$. Because $\log_2 3 \notin \mathbb{Q}$ is irrational, by Kronecker's theorem on compact $\mathbb{T}$ there exist finite $L = L(w)$ and $\varepsilon > 0$ such that the $\varepsilon$-shrunken preimages $R^{-j}(U_w^{-\varepsilon})$ ($0 \le j \le L$, $R(\theta) = \theta + \log_2 3$) cover all of $\mathbb{T}$. Choosing $X_0 \ge 2^B$ large enough that $L \cdot |\log_2(1 + d/(3X_0))| < \varepsilon$, every orbit segment $(x_0, \dots, x_L)$ with $x_t \ge X_0$ hits $U_w$ at some $j \le L$ and exits $E_w$. Thus no divergent orbit can stay in $E_w$, and every cycle in $E_w$ has $\min x_t < X_0$. $\square$

**Interval-Certified Unconditional `3x+1` Kills (`p2_archimedean_kill.py`, zero Baker/Rhin/Barina) `[C]`:**

Using conservative interval arithmetic (`eps_fp = 1e-11`, $X_0 \ge 2^B$, plus exhaustive check of all odd $x \le X_0$):

| Forbidden $w$ | $\dim_H(E_w)$ | Prefix Bits $B$ | Covering Steps $L$ | Certified Threshold $X_0$ | `<= X_0` Errors | Gate-0 `3x±d` / `5x+1` Live Cycles |
|---|---:|---:|---:|---:|---:|---|
| **`101`** (superset of BS) | `0.8114` | `6` | `4` | `64` | `0` | (`4/404` BS, `5x+1 {1,3}`) |
| **`000`** | `0.879146` | `7` | `11` | `128` | `0` | `30/404` (`3x-1 {5,7}`, `3x+5 {23,37,29}`), `1/3` `5x+1` |
| **`1111`** | `0.946777` | `8` | `16` | `256` | `0` | `54/404` (`3x-1 {5,7}`, `3x+5 {23,37,29}`), **`3/3` `5x+1`** |
| **`0000`** | `0.946777` | `8` | `16` | `256` | `0` | (all have $x_{\min} < X_0(w, d)$) |
| **`11111`** | **`0.975225`** | `9` | `40` | `1,000` | `0` | (nearly 98% Hausdorff dim — unconditionally killed!) |
| **`00000`** | **`0.975225`** | `9` | `40` | `1,000` | `0` | (unconditionally killed!) |

**Massive C11 Orbit Census up to $N = 2^{24} = 16{,}777{,}216$ (`p2_census.c`, `3x+1`) `[C]`:**

| Set $E$ | $\dim_H$ | $|E_{\mathrm{odd}} < 2^{24}|$ | 1-Step Survivors | $a_t=1$ Survivors | Max Confined Length (Witness $x_0$) | Status (`3x+1`) |
|---|---:|---:|---:|---:|---|---|
| **Moser–de Bruijn** | `0.5000` | `2,047` | `11` | `0` | `1` (`x0=5`) | **KILLED `[P]` (Thm 2A)** |
| **`11`-free** | `0.6942` | `46,367` | `11` | `0` | `1` (`x0=5`) | **KILLED `[P]` (Thm 2A)** |
| **Baum–Sweet** | `0.6942` | `75,024` | `375` | `0` | `2` (`x0=33`) | **KILLED `[P]` (Thm 2C)** |
| **`00`-free** | `0.6942` | `121,391` | `155` | `23` (Mersenne) | `2` (`x0=3`) | **KILLED `[P]` (Thm 2C)** |
| **`111`-free** | `0.8791` | `1,166,219` | `232,927` | `86,193` | `5` (`x0=171`) | **KILLED `[P]` (Thm 2B)** |
| **`000`-free** | `0.8791` | `1,655,615` | `355,628` | `171,597` | `4` (`x0=73`) | **KILLED `[P]+[C]` (Thm 2D)** |
| **`1111`-free** | `0.9468` | `3,635,990` | `2,001,404` | `901,972` | `14` (`x0=185`) | **KILLED `[P]+[C]` (Thm 2D)** |

---

## 3. Pillar 3 — Cobham-Orthogonal Base-3 Cantor Sets (`{0,1}_3`, `{0,2}_3`, `{1,2}_3`)

All three digit-restricted base-3 sets have Hausdorff dimension $\log_3 2 \approx 0.630930$ and are Cobham-orthogonal to base 2. Remarkably, **all three are unconditionally killed for `3x+1` with threshold $X_0 = 1$** (strict contraction $T(x) < x$ at every confined step above $1$), while Gate-0 controls live inside them!

### Theorem 3A (Erdős Set `{0, 1}_3`: Exact Mod-3 Parity Kill & Regular-Language Rigidity) `[P]` + `[C]`

1. **Unconditional Kill (Two Independent 2-Line Proofs `[P]`):**
   - *Mod-3 Congruence Proof:* From $2^{a_t} T(x) = 3x + 1 \equiv 1 \pmod 3$, we have $T(x) \equiv 2^{-a_t} \equiv (-1)^{a_t} \pmod 3$. For **every odd $a_t$** ($1, 3, 5, \dots$), the units base-3 digit of $T(x)$ is **`2`**, so $T(x) \notin \{0, 1\}_3$!
   - *Base-3 Division-by-2 Transducer Proof:* Any odd $x \in \{0, 1\}_3$ has an odd number of `1`s, so $y = 3x+1 \in \{0, 1\}_3$ has an even number $\ge 2$ of `1`s. Running the 2-state MSB-to-LSB division-by-2 transducer ($r \in \{0, 1\}$), the first `1` sets $r = 1$, every intervening `0` keeps $r = 1$, and the second `1` outputs digit $(3 \cdot 1 + 1)/2 = \mathbf{2}$, so $(3x+1)/2 \notin \{0, 1\}_3$.
   - Hence every confined step has **even $a_t \ge 2$**, forcing $T(x) \le (3x+1)/4 < x$ ($x > 1$): **zero nontrivial cycles and zero divergent orbits**.
2. **Exact Regular Language of `a_t = 2` & Emptiness of `a_t = 4` (`[P]` + `[C]`):**
   - In the 4-state MSB-to-LSB division-by-4 transducer ($r \in \{0, 1, 2, 3\}$) on $\{0, 1\}_3$: `r=0` maps `0 -> (out=0, r'=0)` and `1 -> (out=0, r'=1)`; `r=1` maps `1 -> (out=1, r'=0)` and `0 -> (out=0, r'=3)`; and from `r=3`, **both** inputs `0, 1` output digit **`2`** (forbidden!). Therefore, an odd $x \in \{0, 1\}_3$ has $a_t = 2$ and $T(x) \in \{0, 1\}_3$ **if and only if**
     $$3x + 1 \in (\texttt{0}^* \texttt{11})^{2m+1} \quad (\text{exact odd number of } \texttt{11}\text{-blocks in base } 3)!$$
   - Each `11`-block maps to `01` under division by $4$, so $T(x)$ has **no adjacent `1`s** and can never execute a second consecutive $a_t = 2$ step above $1$.
   - Exact BFS of the 32-state division-by-16 DFA (`p4_parity_barrier.py`) further proves **`a_t = 4` has ZERO accepting odd-output words of ANY length** in `{0, 1}_3`! Among $a \le 10$, ONLY $a \in \{2, 6, 8, 10\}$ are non-empty.
   - **Verification (`p3_base3_cantor.py`) `[C]`:** Exhaustive scan of all `32,767` odd $x \in \{0, 1\}_3$ ($1 < x < 3^{16} = 43.05\text{M}$): `506` one-step survivors with exact distribution `a=2: 492`, `a=6: 6`, `a=8: 7`, `a=16: 1` (`0` odd $a$, `0` at $a=4$), `493/493` $a=2$ words (including $x=1$) matching $(\texttt{0}^*\texttt{11})^{\mathrm{odd}}$, max confined length **`2`** (`774229 -> 9073 -> 6805`, `a=(8, 2)`).
   - **Gate-0 `[C]`:** Under `3x-1`, $T_{3,-1}(x) \equiv 2(-1)^{a_t} \pmod 3$, which *allows* odd $a_t$ (`6` live $a_t=1$ survivors below $2^{21}$, starting $9 \to 13$). Under `5x+1`, **`{1, 3}` lives 100% inside `{0, 1}_3`**, as do `2/404` `3x±d` cycles (`3x+145 {1,37}`, `3x+229 {37,85,121}`).

### Theorem 3B (Middle-Third Cantor Set `{0, 2}_3`) `[P]`

Since $3 \equiv 1 \pmod 2$, every $x \in \{0, 2\}_3$ satisfies $x \equiv s_3(x) \equiv 0 \pmod 2$ (always even). Thus `{0, 2}_3` contains **zero odd integers** (vacuously zero Syracuse cycles/orbits), and under uncompressed Collatz $n \mapsto n/2$, every $n \in \{0, 2\}_3 \setminus \{0\}$ has at least one digit `2`, whose half is `1`, so it exits `{0, 2}_3` in **1 single step**. $\square$

### Theorem 3C (Zero-Free Base-3 Set `{1, 2}_3`: Exact 2-State Transducer Kill) `[P]` + `[C]`

Because both `1` and `2` are allowed mod 3, the mod-3 congruence does **not** kill `{1, 2}_3`. Nevertheless, **zero $a_t = 1$ steps stay in `{1, 2}_3`**, hence $T(x) \le (3x+1)/4 < x$ ($x > 1$) and `{1, 2}_3` has **zero nontrivial cycles and zero divergent orbits** of `3x+1`.

**Proof `[P]`:** Let $x \in \{1, 2\}_3$ be odd and $y = 3x + 1 \in \{1, 2\}^+ \texttt{1}$. Run the 2-state MSB-to-LSB division-by-2 transducer ($r \in \{0, 1\}$), starting and ending at $r = 0$. A non-leading output `0` occurs iff $(r = 0, \text{in} = 1)$ is taken after the MSB.
- If the MSB of $y$ is `2`, $(0, 2) \to (0, 1)$ leaves $r = 0$; since $y$ ends in `1`, a non-leading `0` is inevitably output.
- If the MSB of $y$ is `1`, $(0, 1) \to (1, 0)$ (leading `0` dropped) enters $r = 1$. Every `2` stays in $r = 1$ (outputting `2`); the first `1` after the MSB takes $(1, 1) \to (0, 2)$ into $r = 0$. If any `1` follows, a non-leading `0` is output. Otherwise that `1` is the final digit of $y$, so $y = (\texttt{1} \texttt{2}^m \texttt{1})_3$ and $y/2 = (\texttt{2}^{m+1})_3$, which is **even**, forcing $a_t \ge 2$! $\square$

**Verification & Sharp Gate-0 Calibration `[C]`:**
- Exhaustive scan of all `32,767` odd $x \in \{1, 2\}_3$ up to `15` trits (`p3_base3_cantor.py`): `131` one-step survivors, **`0`** with $a_t = 1$, max confined length **`5`** (`1933 -> 725 -> 17 -> 13 -> 5 -> 1`).
- **Gate-0 Killer Separation:** Under **`3x - 1`**, the real nontrivial cycle **`{5, 7} = {(12)_3, (21)_3}`** lives **100% inside `{1, 2}_3`** (because `-1` changes the trailing digit of $3x-1$ to `2`, evading the final-digit `1` trap!), alongside **`9/404`** `3x±d` cycles (`3x-1 {5,7}`, `3x+11 {1,7}`, `3x+17 {1,5}`, `3x+35 {17,43,41,79}`, `3x+37 {23,53,49}`, ...).

---

## 4. Pillar 4 — `404`-Cycle Audit, `14`-Sigma Newman Cycle Bias, & Disjoint-Slot $\mathbb{F}_2$-Basis Parity Barrier

### 4.1 Complete Census of All `404` Primitive `3x ± d` Cycles (`5,943` Odd Nodes) + `5x+1` Controls `[C]`

Compiled and audited in `p4_cycles_audit.c` (`|d| <= 299`, $\gcd(d, 6) = 1$, $x_{\min} \le 200{,}000$, $K \ge 2$: exact count **`404` nontrivial primitive cycles**, `8` fixed points, `5,943` odd cycle nodes, plus `3` primitive `5x+1` cycles):

| Target Set | `3x ± d` Pure Cycles (`404`) | `5x+1` (`3`) | Representative Witnesses | `3x+1` Verdict |
|---|---:|---:|---|---|
| **Pure Evil (`t=+1`)** | **`2`** | **`1`** | `3x+101 {23,85,89}`, `3x+229 {23,149,169}`, `5x+1 {17,43,27}` | **UNSEALED (Thm 4A)** |
| **Pure Odious (`t=-1`)** | **`23`** | `0` | `3x+5 {19,31,49}`, `3x-115 {211..439, K=5}`, `3x+11 {1,7}` | **UNSEALED (Thm 4A)** |
| **Pure RS+ (`r=+1`)** | **`11`** | `0` | `3x-1 {5,7}`, `3x+5 {23,37,29}`, `3x+11 {1,7}`, `3x+37 {29,31,65}` | **UNSEALED (Thm 4A)** |
| **Pure RS- (`r=-1`)** | **`3`** | `0` | `3x+37 {19,47,89}`, `3x+119 {11,19}`, `3x+247 {11,35}` | **UNSEALED (Thm 4A)** |
| **Baum–Sweet** | `4` | `1` | `3x+11 {1,7}`, `3x+55 {7,19}`, `3x+203 {1,103}`, `5x+1 {1,3}` | **KILLED `[P]` (Thm 2C)** |
| **Moser–de Bruijn** | `1` | `0` | `3x+17 {1,5}` | **KILLED `[P]` (Thm 2A)** |
| **`11`-free** | `2` | `0` | `3x+17 {1,5}`, `3x+145 {1,37}` | **KILLED `[P]` (Thm 2A)** |
| **`111`-free** | `17` | **`3`** | `3x+7 {5,11}`, `3x+25 {17,19,41,37}`, ALL 3 `5x+1` cycles | **KILLED `[P]` (Thm 2B)** |
| **`1111`-free** | `54` | **`3`** | `3x-1 {5,7}`, `3x+5 {23,37,29}`, ALL 3 `5x+1` cycles | **KILLED `[P]+[C]` (Thm 2D)** |
| **`00`-free** | `7` | `1` | `3x-1 {5,7}`, `3x+7 {5,11}`, `3x+11 {1,7}`, `5x+1 {1,3}` | **KILLED `[P]` (Thm 2C)** |
| **`000`-free** | `30` | `1` | `3x-1 {5,7}`, `3x+5 {23,37,29}`, `5x+1 {1,3}` | **KILLED `[P]+[C]` (Thm 2D)** |
| **Base-3 `{0,1}_3`** | `2` | `1` | `3x+145 {1,37}`, `3x+229 {37,85,121}`, `5x+1 {1,3}` | **KILLED `[P]` (Thm 3A)** |
| **Base-3 `{0,2}_3`** | `0` | `0` | (contains zero odd integers) | **KILLED `[P]` (Thm 3B)** |
| **Base-3 `{1,2}_3`** | `9` | `0` | **`3x-1 {5,7}`**, `3x+11 {1,7}`, `3x+35 {17,43,41,79}` | **KILLED `[P]` (Thm 3C)** |

### 4.2 Discovery: `14`-Sigma Collatz–Newman Odious Bias Inside Real `3x ± d` Cycles `[C]` + `[H]`

Across all `5,943` real odd cycle nodes, Rudin–Shapiro is unbiased (`RS+ = 50.78%`, `3,018/5,943`, $z = +1.20$), whereas **Thue–Morse is massively Odious-biased**: only **`40.89%`** (`2,430/5,943`) of cycle nodes are Evil (**`z = -14.05`**!), producing **`23` Pure Odious vs `2` Pure Evil** cycles (`11.5x` asymmetry).

Partitioning the `404` cycles by $d \bmod 3$ confirms our Pillar 1 Collatz–Newman branch mechanism to the decimal place:
- **$d \equiv 1 \pmod 3$ ($v_2$-branch, zero-touching, same branch as `3x+1`):** Evil fraction = **`44.86%`** (`1,131/2,521`, $z = -5.16$); `1` Pure Evil, `7` Pure Odious.
- **$d \equiv 2 \pmod 3$ ($v_1$-branch, strictly negative, same branch as `3x-1`, `3x+5`):** Evil fraction = **`37.96%`** (`1,299/3,422`, $z = -14.09$); `1` Pure Evil, **`16` Pure Odious** (matching the exact finite-scale Newman Evil fraction `38.13%` of `3x-1` and `3x+5` at $N = 4096$!).
- Exact two-branch difference: $\Delta = 6.90\%$ ($z_{\mathrm{diff}} = 5.36\sigma$). Because every cycle node is an output $T_{3,d}(x_t)$ at modest scale $x \sim 10^2$–$10^4$, the $N^{\log_4 3 - 1} = N^{-0.2075}$ Newman excess directly imprints itself onto real primitive cycles, vanishing only asymptotically as $x_{\min} \to \infty$.

---

### 4.3 Empirical Survival Rates & Theorem 4A (Disjoint-Slot $\mathbb{F}_2$-Basis Parity Barrier) `[P]` + `[C]`

Across `2,000,000` uncorrelated odd starts $x_0 \in [2^{48}, 2^{49})$ (`p1_syracuse_emp.c`), all four `50%`-density parity-automatic sets decay at the exact random rate $\lambda = 1/2$ with zero detectable bias:

| Set | $S(0)$ | $S(1)$ | $S(5)$ | $S(10)$ | $S(14)$ | Step-1 $\hat{p}_1$ ($z$) | Aggregate $\hat{\lambda}$ ($z$, ~2M trials) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Pure Evil (`t=+1`)** | `1,000,189` | `499,386` | `31,321` | `1,023` | `64` | `0.499292` ($-1.42$) | `0.499867` ($-0.38$) |
| **Pure Odious (`t=-1`)** | `999,811` | `500,007` | `31,279` | `1,011` | `72` | `0.500102` ($+0.20$) | `0.500117` ($+0.33$) |
| **Pure RS+ (`r=+1`)** | `1,000,791` | `500,383` | `31,060` | `990` | `62` | `0.499988` ($-0.02$) | `0.499861` ($-0.39$) |
| **Pure RS- (`r=-1`)** | `999,209` | `499,794` | `30,933` | `934` | `66` | `0.500190` ($+0.38$) | `0.499903` ($-0.27$) |

**Theorem 4A (Disjoint-Slot $\mathbb{F}_2$-Basis Parity Barrier) `[P]` + `[C]`:** Let $w = (a_0, \dots, a_{L-1}) \in \mathbb{Z}_{\ge 1}^L$ be **any** finite valuation word (including the purely expanding all-$1$ word $w = 1^L$) with unique odd cylinder representative $r_w \pmod{2^{A+1}}$ ($A = \sum a_t$), and let $\psi \in \{s_2 \bmod 2,\; s_{11} \bmod 2\}$. Suppose $\{v(c) = (\psi(c \cdot 3^j))_{j=0}^L : c \in \mathbb{N}_+\}$ spans $\mathbb{F}_2^{L+1}$ with basis $c_0, \dots, c_L$. Placing $c_u$ into mutually carry-free binary slots $B_u = B_0 + u \cdot W$ (with $B_0 > \max_j \mathrm{bitlen}(T^j(r_w)) + L + 4$ and $W > \max_u \mathrm{bitlen}(c_u \cdot 3^L) + 4$), the integer
$$x_0(\varepsilon) = r_w + \sum_{u=0}^{L} \varepsilon_u c_u \cdot 2^{B_u} \qquad (\varepsilon \in \{0, 1\}^{L+1})$$
follows the exact valuation word $w$ AND shifts the parity vector $(\psi(x_j))_{j=0}^L$ linearly over $\mathbb{F}_2$ by $\sum_{u=0}^L \varepsilon_u v(c_u)$ with **zero inter-slot carries** (and zero cross-slot `11` overlaps). Hence **every** prescribed sign trajectory $(\sigma_0, \dots, \sigma_L) \in \{\pm 1\}^{L+1}$—in particular **100% Pure Evil, Pure Odious, Pure RS+, and Pure RS-**—is realized by an **infinite positive-entropy family** of positive integers (by freely varying the slot positions $B_0 < B_1 < \dots < B_L$)! $\square$

**Constructive Verification (`p4_parity_barrier.py`) `[C]`:**
- Full $\mathbb{F}_2$-rank $(L+1)/(L+1)$ verified for both $s_2 \bmod 2$ and $s_{11} \bmod 2$ at $L = 8, 16, 24, 30$ (dimensions `9, 17, 25, 31`, needing only $c \le 63$!).
- Explicit positive integers constructed and independently verified along the expanding all-$1$ word $w = 1^{16}$ (**`656.84x`** exponential growth, $a_0 = \dots = a_{15} = 1$):
  - **Pure Evil (`t=+1`)**: `556`-bit witness, `17/17` states Evil, `100%` verified;
  - **Pure Odious (`t=-1`)**: `592`-bit witness, `17/17` states Odious, `100%` verified;
  - **Pure RS+ (`r=+1`)**: `48`-bit witness, `17/17` states RS+, `100%` verified;
  - **Pure RS- (`r=-1`)**: `629`-bit witness, `17/17` states RS-, `100%` verified.
- **Consequence:** No finite mod-$2^m$ automaton, no finite-horizon carry transducer, and no local Archimedean leading-bit covering can ever achieve $\mu^* > 1$ or seal Pure Evil, Pure Odious, Pure RS+, or Pure RS-.

---

## 5. Pillar 5 — Honest Barrier & Global Obstruction Synthesis `[H]`

Continent `254` sharply maps the topological and arithmetic frontier separating **killed** from **unsealed** state-value sets under `3x+1`, illuminating a striking duality with **Continent `252`** (where positive-density `53.33%` circle-rotation sets were unconditionally killed):

| Class of State-Value Set $E$ | Density / $\dim_H$ | `2`-Adic Topology | Archimedean ($\mathbb{T}$) Topology | `3x+1` Kill Status | Dominant Mechanism |
|---|---|---|---|---|---|
| **MdB, `11`-free, `111`-free** | density `0`, $\dim_H \le 0.8791$ | Closed, empty interior | Zero measure | **UNCONDITIONALLY KILLED `[P]`** | Pure `2`-adic carry-transducer / mod-64 potential ($\mu^* = 2$) |
| **Baum–Sweet, `00`-free** | density `0`, $\dim_H = 0.6942$ | Contains $-1$ ($\mu^*_{\mathbb{Z}_2}=1$) | Zero measure | **UNCONDITIONALLY KILLED `[P]`** | Finite-bit MSB carry-wall on $\mathbb{N}_+$ |
| **Base-3 `{0,1}`, `{0,2}`, `{1,2}`** | density `0`, $\dim_H = 0.6309$ | Cobham-orthogonal | Zero measure | **UNCONDITIONALLY KILLED `[P]`** | Exact base-3 mod-3 & 2-state division transducer ($X_0=1$) |
| **`000`, `1111`, `0000`, `11111`-free, general $E_w$** | density `0`, $\dim_H \to 1^-$ (`0.9752+`) | Contains rational cycles (`-19/11`, `-5/-7`) | **Forbidden open arc $U_w \subset \mathbb{T}$!** | **UNCONDITIONALLY KILLED `[P]+[C]`** | Archimedean $\log_2 3$ circle-covering (Thm 2D) |
| **C252 Circle-Rotation Sets ($E_9$)** | **density `53.33%` (`> 1/2`)** | **100% `2`-adically dense** | **Union of open arcs in $\mathbb{T}$** | **UNCONDITIONALLY KILLED (C252)** | Exact Bellman–Ford potential on $\mathbb{T}$ ($\mu^* = 8/5$) |
| **Evil, Odious, RS+, RS-** | **density `50.00%`** | **100% `2`-adically dense** | **100% $\mathbb{T}$-dense (empty complement interior)** | **UNSEALED BARRIER `[P]+[H]`** | Global XOR parity; Disjoint-Slot $\mathbb{F}_2$-Basis Barrier (Thm 4A) |

**Core Diagnostic Lesson (`Test 281` Verdict) `[H]`:**
Hausdorff dimension alone is **not** the obstruction—Theorem 2D kills subword-forbidden binary fractals of Hausdorff dimension arbitrarily close to `1` (`0.9752+`), and Continent 252 kills `53.33%`-density circle-rotation sets. What separates unconditionally killable sets from unsealed sets is **topological locality in at least one place ($p = 2$, $p = 3$, or $p = \infty$):**
- Local `2`-adic constraints kill up to `111`-free ($\dim_H = 0.8791$) before colliding with the `-19/11` `2`-adic 3-cycle at `1111`-free.
- Local base-3 constraints kill all three base-3 Cantor sets ($\dim_H = 0.6309$) via exact 2-state division rigidity.
- Local Archimedean leading-bit constraints (open arcs in $\mathbb{T} = \mathbb{R}/\mathbb{Z}$) break straight through the `2`-adic barrier to kill every subword-free fractal $E_w$ ($\dim_H \to 1^-$) and Continent 252's `53.33%` circle-rotation sets.
- Global binary parity sets (`Evil`, `Odious`, `RS+`, `RS-`) have **empty complement interior in every place simultaneously** (`2`-adically dense AND Archimedeanly dense): toggling a single remote bit flips membership without disturbing either local `2`-adic valuations or leading-bit mantissas. Because `R_TM(1) = R_RS(1) = 0` and Theorem 4A realizes every finite valuation word inside all four sets with positive entropy, no carry-transducer, local `2`-adic automaton, or leading-bit rotation engine can seal global binary parity sets. **Global Collatz cycle/divergence exclusion via state-value `2`-automatic parity invariants is HONESTLY KILLED as a global proof route (`Test 281`).**

---

## 6. Reproducible Verification Suite (`replay.sh`)

All `10` self-contained modules compile with zero warnings under `gcc -O2 -Wall -Wextra -Werror -std=c11` and pass under `(ulimit -v 240000 && timeout 12s ...)` in `11s` total (`EXIT 0`):
1. `p1_newman_corr.py` — Exact carry identities (`0` errors on `10,000` odd $x$), Collatz–Newman sums (`N <= 2^{18}`), Coquet extrema, exact `q=3, 5` TM & RS lag-1 matrices and spectra.
2. `p1_deep_check.py` — Exact `{0, 2}_4` zero-set verification, exact 4-adic recurrences (`0` errors), exact conditional RS lag-1 formulas (`a = 1..5`).
3. `p1_syracuse_emp.c` — `2,000,000`-start (`x_0 ~ 2^{48}`, `__uint128_t`) empirical TM/RS lags `1..5`, conditional `a = 1..4`, Gate-0 `3x-1`/`5x+1`, and Pillar 4 survival decay rates.
4. `p2_binary_fractals.py` — Exact `2`-adic Karp minimum cycle mean $\mu^*$ and `Fraction` Bellman–Ford verification across `1^k`-free, `0^k`-free, Baum–Sweet, MdB, and Gate-0 controls.
5. `p2_phase_transition.py` — Exact 20-state mod-64 `111`-free potential verification (`102/102` edges) and exact `-19/11` / `-5, -7` `2`-adic cycle barrier verification.
6. `p2_archimedean_kill.py` — Interval-certified Archimedean circle-covering unconditional kills (`000`, `1111`, `0000`, `11111`, `00000`, `101`-free, $X_0 \ge 2^B$, `0` finite-check errors).
7. `p2_census.c` — `16.78M` (`N < 2^{24}`) C11 orbit census across all `9` binary/ternary fractal sets + `N < 2^{21}` Gate-0 `3x-1` and `5x+1` controls.
8. `p3_base3_cantor.py` — Exhaustive `3^{16}` (`{0,1}_3`) and 15-trit (`{1,2}_3`) base-3 scans + exact base-3 division-by-$2^a$ DFA analysis.
9. `p4_cycles_audit.c` — Complete catalog generation and `14`-set confinement audit of all `404` real primitive `3x ± d` cycles (`5,943` odd nodes) + `3` `5x+1` cycles + `d mod 3` Newman branch split.
10. `p4_parity_barrier.py` — Exact left-eigenvector proof of `RS(3x-1) = 2`, exact 4-adic proof of `v_1(M) <= -1`, full `a=1..10` `{0,1}_3` DFA sweep (`493/493` `a=2` match), and Disjoint-Slot $\mathbb{F}_2$-Basis Parity Barrier construction (ranks up to `31`; `656.84x`-growing length-16 all-$1$ witnesses in all four parity sets).
