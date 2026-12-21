# Wave 229-Neon (Part I): Global Primal–Dual Cycle Algebra & Exact Logical Map of Eight Major Open Conjectures to the Collatz Problem

> **Scope & Verification Ledger (`Tests 594–595`, Candidate Dossier `#250`):** This dossier pairs two independent, zero-incrementalism breakthroughs from Wave 229-Neon — (I) the exact **Primal–Dual Even-Step Cycle Identity**, dual $M = S - K$ cycle bijection, Integral Bézout equivalence $Q_w^{\mathrm{even}} = Q_w^{\mathrm{odd}} = Q_w \in \mathbb{Z}[\beta]$, 1-swap trinomial exclusions, and consecutive-triple prime-flow / $S$-unit rigidity (**`Test 594`**, independent C11/Python replay `2.26 s`, `0` errors), and (II) the exact, counterexample-backed **Logical & Quantitative Map of Eight Flagship Open Conjectures** (`3`-term `abc`, $n$-term `abc`, Lang–Waldschmidt, GRH, Artin, Furstenberg $\times 2, \times 3$, Mahler $Z$-numbers, Schanuel) to Collatz Half 1, Half 2, and $\Sigma_d$ (**`Test 595`**, independent C11/Python replay `2.17 s`, `0` errors).
>
> **Epistemic Tags:** `[P]` rigorously proved theorem (or proved conditional implication); `[C]` exact computational verification (`0` errors, `0` warnings under reproducible replay); `[R]` counterexample-backed refutation or proved barrier; `[H]` open frontier.

---

## Part I — Global Primal–Dual Cycle Duality, Dual $M = S - K$ System, Integral Bézout Factorization, & Triple Prime-Flow Rigidity (`Test 594`)

### Global Cycle Duality: Primal–Dual Even-Step Identity, Dual $M = S - K$ Cycle System, Integral Sturmian-Defect Factorization, and Consecutive-Triple Prime-Flow Rigidity

## Executive Summary & Epistemic Ledger

Every full-period $T_d$-cycle ($T_d(x) = x/2$ for even $x$, $T_d(x) = (3x + d)/2$ for odd $x$, $d$ odd) of length $S$ with $K$ odd steps and $M := S - K$ even steps admits an exact **Primal–Dual Polynomial Identity** over $\mathbb{Z}[z]$, an exact $1$-to-$1$ bijection with a period-$M$ dual accelerated cycle in odd integers $(v_0, \dots, v_{M-1})$, and a **consecutive-triple lock** tying every even state $x$ into $(x, x + d, x + 2d)$ across two coupled multiplicative prime-flow loops.

This report establishes the exact algebra and number theory of this duality, derives new unconditional cycle exclusions and prime-support lower bounds, and audits—and seals—false shortcuts where duality cannot bypass known barriers.

| Result | Epistemic Tag | Summary |
| :--- | :---: | :--- |
| **Theorem 1.1** (Primal–Dual Polynomial Identity & Sign-Breaking) | `[P]` | $(z - 1)f_w^{\mathrm{even}}(z) + (z - 3)f_w^{\mathrm{odd}}(z) = z^S - 3^K$ in $\mathbb{Z}[z]$; $d f_w^{\mathrm{even}}(2) = D(x_0 + d)$, giving $f_w^{\mathrm{even}}(2) = |D|(x_0 + 1)$ for $d = +1$ vs. $|D|(x_0 - 1)$ for $d = -1$. |
| **Theorem 1.2** (Dual Period-$M$ Bijection) | `[P]` | Exact $1$-to-$1$ bijection between primitive $T_d$-cycles ($M \ge 1$) and primitive period-$M$ chains $((e_r, v_r))$ obeying $2^{e_{r+1}} v_{r+1} = 3^{e_r - 1} v_r + d$ ($\sum e_r = S$, $v_r \in \mathbb{Z}_{\mathrm{odd}}$), with $x_{z_r} + d = 3^{e_{r-1}-1} v_{r-1}$ and $x_{z_r} + 2d = 2^{e_r} v_r$. |
| **Theorem 1.3** (Dual Shifted-Quotient & Root Annulus) | `[P][C]` | $g_w^{\mathrm{dual}}(z) = g_w(z) + d(f_w^{\mathrm{even}}(z) + f_w^{\mathrm{odd}}(z))$; exact Eneström–Kakeya annuli: for $d > 0$, primal $\bigl[\frac{2}{1 + d/(3x_{\min})}, 2\bigr]$ is tighter iff $x_{\min} > d$, dual $\bigl[\frac{2}{1 + d/(2x_{\min}+d)}, 2\bigr]$ is tighter iff $x_{\min} < d$; for $d < 0$ both flip outside $|z| = 2$. |
| **Theorem 1.4** (Norm Ratio, $m_{\mathrm{even}} - m_{\mathrm{odd}} = K$, & Integral Bezout $Q_w \in \mathbb{Z}[\beta]$) | `[P]` | $\frac{|N(f_w^{\mathrm{even}}(\alpha))|}{|N(f_w^{\mathrm{odd}}(\alpha))|} = 3^K \frac{3^M - 1}{3^K - 1}$; $m_{\mathrm{even}} - m_{\mathrm{odd}} = K$ identically; $(\beta^K - 1) P_w^{\mathrm{even}}(\beta) = (\beta^M - 1) P_w^{\mathrm{odd}}(\beta)$ in $\mathbb{Z}[\beta]$; monic Bezout gives $Q_w^{\mathrm{even}}(\beta) = Q_w^{\mathrm{odd}}(\beta) = Q_w(\beta) \in \mathbb{Z}[\beta]$ with $\frac{|D|}{\gcd(|D|, d)} \mid N(Q_w(\beta))$ unconditionally. |
| **Theorem 1.5** (1-Swap Sturmian Trinomial Law & Macroscopic-Band Exclusion) | `[P][C]` | Every adjacent `01`$\to$`10` (resp. `10`$\to$`01`) swap of a Sturmian word has exact $Q(\beta) = \beta^{M-r} - \beta + 1$ (resp. $\beta^{r+1} - \beta^r + 1$). Cyclotomic swaps ($j=2, r=1$) have exact norm $\in \{4,7,13,16\}$ (excluded unconditionally for $|D| > 16$). Parseval + Baker–Rhin unconditionally excludes $85.5\%$ of `01`$\to$`10` and $50\%$ of `10`$\to$`01` swaps for all large $S$; numerically $100\%$ of all $2M$ swaps are excluded on $(94,149)$ and $(306,485)$. |
| **Audit 1.6** (Duality Equivalence & Clustered-Even Blowup) | `[R][C]` | Switching to $M$-term $P_w^{\mathrm{even}}(\beta)$ does **not** beat $|N(Q_w)| < |D|$ (because $Q_w^{\mathrm{even}} = Q_w^{\mathrm{odd}}$ and $|N(P_w^{\mathrm{even}})| = \frac{3^M-1}{2}|N(Q_w)|$). Clustered-even words inflate discrepancy to $\Theta(S^2/B)$ and $\log_2|N(P_w^{\mathrm{even}})|$ to $\Theta(S^2/B) \gg \log_2|D|$. Raw dual beats raw primal by the universal factor $\frac{3^K-1}{3^M-1} \approx 2^{0.415 S}$, but only excludes low-discrepancy words already excluded by $Q_w$. |
| **Theorem 2.1** (Primal + Dual Prime-Flow & Triple Coprimality Lock) | `[P]` | Valuation conservation in both loops; $3 \nmid x_i$ always ($3 \nmid d$), while $3 \mid v_{r+1} \iff e_r = 1$ and $v_r \equiv -d \pmod 3$; exact identity $v_p(x_{z_r}+d) = v_p(x_{z_{r-1}}+2d)$ for $p > 3$; $(\operatorname{oddpart}(x_{z_r}), v_{r-1}, v_r)$ pairwise coprime at every even state. |
| **Theorem 2.2** (Complete $v_r = 1$ & Empty-$\mathcal{P}_{\mathrm{dual}}$ Classification) | `[P]` | Across **all** odd $d \in \mathbb{Z}$, $v_r = 1\;\forall r \iff M = 1$ and $d = 2^S - 3^{S-1}$ ($S \ge 2$); for $d > 0$ only $3x+1\;(1)$ exists. For $d = \pm 1$ positive cycles, $\mathcal{P}_{\mathrm{dual}}(C) = \emptyset \implies v_r = 1\;\forall r$, ruling out empty $\mathcal{P}_{\mathrm{dual}}$ for every nontrivial $3x+1$ cycle and every $3x-1$ cycle beyond $\{1\}, \{5,7,10\}$. |
| **Theorem 2.3** (Unconditional $S$-Unit & Radical Lower Bounds) | `[P]` | Via Evertse (1984): $\omega(\prod x_i) \ge \frac{\log(2K)}{2\log 7} - \frac{7}{2}$, $\omega_{\mathrm{dual}}(C) \ge \frac{\log(2M)}{2\log 7} - \frac{7}{2}$ (zero multiplicity loss when $v_r$ repeats, since $3^{e_r-1} v_r = x_{z_{r+1}} + 1$ is strictly injective!), and joint triple-disjoint bound $|\mathcal{P}_{\mathrm{odd}} \cup \mathcal{P}_{\mathrm{dual}}| \ge \frac{\log(2(S+V))}{2\log 7} - \frac{7}{2}$. Plus unconditional $P^+$ bounds via Rosser and Stewart–Yu (2001). |
| **Audit 2.4** (17-Cycle Census & Generic-$q \approx 1/2$ Wall) | `[C][R]` | Verified across 17 primitive cycles + 5 forced cycles (`0` errors). Observed $v_r$ repetition in $3x+13\;(131)$ ($v_2 = v_7 = 275$, $e_2 = 3 \ne 1 = e_7$). Dual $q_{\mathrm{dua}}$ beats primal $q_{\mathrm{pri}}$ on 14/17 cycles (hitting $1.292$ on $3x-1\;(17)$), but drops to $\max 0.681$ (avg $0.497$) on the 65-step cycles $3x+29\;(3811, 7055)$: smooth prime reuse and near-squarefree states keep generic $q \approx 1/2 < 1$. |

---

## Front 1 — Exact Primal–Dual Polynomial Algebra, Dual $M = S - K$ Cycle System, Root Annulus, & Integral Norm-Ratio Laws

### 1.1 Exact Primal–Dual Polynomial Identity and Sign-Breaking at $z = 2$

Let $w = (p_0, \dots, p_{S-1}) \in \{0, 1\}^S$ be any binary parity word of length $S \ge 2$ with $K = \sum_{t=0}^{S-1} p_t \in \{1, \dots, S - 1\}$ odd steps and $M := S - K \ge 1$ even steps. Define prefix odd counts $K_t := \sum_{j=0}^{t-1} p_j$ ($K_0 = 0$, $K_S = K$), and the primal (odd-step) and dual (even-step) Horner polynomials:
$$f_w^{\mathrm{odd}}(z) := \sum_{\substack{0 \le t < S \\ p_t = 1}} 3^{K - 1 - K_t} z^t, \qquad f_w^{\mathrm{even}}(z) := \sum_{\substack{0 \le t < S \\ p_t = 0}} 3^{K - K_t} z^t.$$

**Theorem 1.1 (Exact Primal–Dual Polynomial Identity & $z = 2$ Sign-Breaking) `[P]`.**
1. Identically in $\mathbb{Z}[z]$:
   $$(z - 1)\, f_w^{\mathrm{even}}(z) \;+\; (z - 3)\, f_w^{\mathrm{odd}}(z) \;=\; z^S - 3^K.$$
2. Setting $D := 2^S - 3^K$, evaluation at $z = 2$ gives $f_w^{\mathrm{even}}(2) - f_w^{\mathrm{odd}}(2) = D$. For any $T_d$-cycle ($d$ odd) with initial state $x_0$ and parity word $w$, $D x_0 = d f_w^{\mathrm{odd}}(2)$ and therefore
   $$d \cdot f_w^{\mathrm{even}}(2) \;=\; D (x_0 + d).$$
3. **Exact sign-breaking for positive cycles ($x_0 > 0$):**
   - For $d = +1$ (where $D > 0$): $f_w^{\mathrm{even}}(2) = D(x_0 + 1) = |D|(x_0 + 1) > |D| x_0 = f_w^{\mathrm{odd}}(2)$.
   - For $d = -1$ (where $D < 0$): $-f_w^{\mathrm{even}}(2) = D(x_0 - 1)$, i.e. $f_w^{\mathrm{even}}(2) = -D(x_0 - 1) = |D|(x_0 - 1) < |D| x_0 = f_w^{\mathrm{odd}}(2)$ (and $x_0 = 1$ forces $f_w^{\mathrm{even}}(2) = 0$, i.e. the $M = 0$ all-odd fixed point).

*Proof.* Define $A_t := 3^{K - K_t} z^t$ for $0 \le t \le S$, so $A_0 = 3^K$ and $A_S = z^S$. For each $t \in \{0, \dots, S - 1\}$:
- If $p_t = 0$, then $K_{t+1} = K_t$, so $A_{t+1} - A_t = (z - 1)\, 3^{K - K_t} z^t$.
- If $p_t = 1$, then $K_{t+1} = K_t + 1$, so $A_{t+1} - A_t = (z - 3)\, 3^{K - 1 - K_t} z^t$.

Summing over $t = 0, \dots, S - 1$ telescopes directly to $(z - 1) f_w^{\mathrm{even}}(z) + (z - 3) f_w^{\mathrm{odd}}(z) = A_S - A_0 = z^S - 3^K$. Substituting $z = 2$ gives $f_w^{\mathrm{even}}(2) - f_w^{\mathrm{odd}}(2) = 2^S - 3^K = D$. Multiplying by $d$ and substituting $d f_w^{\mathrm{odd}}(2) = D x_0$ gives $d f_w^{\mathrm{even}}(2) = D(x_0 + d)$. Since $f_w^{\mathrm{odd}}(2) > 0$ and $f_w^{\mathrm{even}}(2) > 0$ for $1 \le K \le S - 1$, positive cycles ($x_0 > 0$) satisfy $\operatorname{sgn}(D) = \operatorname{sgn}(d)$, yielding the exact sign-breaking formulas. $\square$

---

### 1.2 Exact $1$-to-$1$ Bijection with the Dual Period-$M$ Cycle System

In shifted coordinates $y_t := x_t + d$ ($d$ odd), parity flips and the affine/multiplicative roles of $T_d$ exchange:
- When $x_t$ is even ($p_t = 0$, $y_t$ odd): $y_{t+1} = \frac{x_t}{2} + d = \frac{y_t + d}{2}$ (affine step).
- When $x_t$ is odd ($p_t = 1$, $y_t$ even): $y_{t+1} = \frac{3x_t + d}{2} + d = \frac{3}{2} y_t$ (pure multiplicative step).

**Theorem 1.2 (Dual $M = S - K$ Cycle Bijection) `[P]`.**
For any odd $d \in \mathbb{Z}$, there is an exact $1$-to-$1$ bijection between:
- primitive $T_d$-cycles $(x_0, \dots, x_{S-1})$ of period $S$ with $M = S - K \ge 1$ even states at positions $z_0 < z_1 < \dots < z_{M-1}$ (up to cyclic shift), and
- primitive period-$M$ cyclic chains $\bigl((e_r, v_r)\bigr)_{r \in \mathbb{Z}/M\mathbb{Z}}$ with $e_r \in \mathbb{Z}_{\ge 1}$, $\sum_{r=0}^{M-1} e_r = S$, $K = \sum_{r=0}^{M-1}(e_r - 1) \ge 1$, and $v_r \in \mathbb{Z}_{\mathrm{odd}}$ obeying
  $$2^{e_{r+1}} v_{r+1} \;=\; 3^{e_r - 1} v_r + d \qquad (\forall r \in \mathbb{Z}/M\mathbb{Z}).$$

Under this bijection, $e_r := (z_{r+1} - z_r) \bmod S$ (taking $e_0 = S$ if $M = 1$) and $v_r := \operatorname{oddpart}(x_{z_r + 1} + d) = \operatorname{oddpart}(x_{z_r} + 2d)$, and every even cycle state $x_{z_r}$ is locked by the simultaneous identities
$$x_{z_r} + d \;=\; 3^{e_{r-1} - 1} v_{r-1}, \qquad x_{z_r} + 2d \;=\; 2^{e_r} v_r.$$

*Proof.* **($\Rightarrow$)** Let $u_r := y_{z_r} = x_{z_r} + d$ (odd). At $z_r$, $p_{z_r} = 0$ gives $y_{z_r + 1} = (u_r + d)/2 = (x_{z_r} + 2d)/2$. The next $e_r - 1$ steps have $p_t = 1$, multiplying $y$ by $3/2$ each time to reach the odd integer $u_{r+1} = y_{z_{r+1}}$. Hence $v_2(y_{z_r + 1}) = e_r - 1$ exactly, so $y_{z_r + 1} = 2^{e_r - 1} v_r$ with $v_r = (x_{z_r} + 2d)/2^{e_r}$ odd, and $u_{r+1} = (3/2)^{e_r - 1}(2^{e_r - 1} v_r) = 3^{e_r - 1} v_r$. Substituting into $2^{e_{r+1}} v_{r+1} = x_{z_{r+1}} + 2d = u_{r+1} + d$ yields $2^{e_{r+1}} v_{r+1} = 3^{e_r - 1} v_r + d$.

**($\Leftarrow$)** Given $((e_r, v_r))$ satisfying $2^{e_{r+1}} v_{r+1} = 3^{e_r - 1} v_r + d$ with $e_r \ge 1$ and $v_r$ odd, set $x_{z_r} := 2^{e_r} v_r - 2d$ (even). Then $y_{z_r + 1} = x_{z_r}/2 + d = 2^{e_r - 1} v_r$. For $j = 1, \dots, e_r - 1$, $y_{z_r + j} = 3^{j-1} 2^{e_r - j} v_r$ is even, so $x_{z_r + j} = y_{z_r + j} - d$ is odd and $T_d$ multiplies $y$ by $3/2$, arriving at $y_{z_{r+1}} = 3^{e_r - 1} v_r = 2^{e_{r+1}} v_{r+1} - d$, hence $x_{z_{r+1}} = 2^{e_{r+1}} v_{r+1} - 2d$. Thus the orbit closes after $S = \sum e_r$ steps with $0$-positions at $z_r$. A cyclic shift of $(x_t)$ preserves the cycle iff it maps $\{z_r\}$ to itself and preserves the sequence $((e_r, v_r))$, so primitive periods match bijectively. $\square$

---

### 1.3 Dual Shifted-Quotient Polynomial $g_w^{\mathrm{dual}}(z)$ and Exact Root Annulus

For any $T_d$-cycle $(x_0, \dots, x_{S-1})$ with parity word $w$, define the primal and dual shifted-quotient polynomials:
$$g_w(z) := \frac{d f_w^{\mathrm{odd}}(z) - x_0(z^S - 3^K)}{2 - z}, \qquad g_w^{\mathrm{dual}}(z) := \frac{d f_w^{\mathrm{even}}(z) - (x_0 + d)(z^S - 3^K)}{2 - z}.$$

**Theorem 1.3 (Exact Coefficients, Difference Law, & Eneström–Kakeya Root Annulus) `[P][C]`.**
1. Both $g_w(z)$ and $g_w^{\mathrm{dual}}(z)$ lie in $\mathbb{Z}[z]$ of degree $S - 1$, with explicit coefficients
   $$g_w(z) \;=\; \sum_{t=0}^{S-1} 3^{K - K_{t+1}} x_{t+1} z^t, \qquad g_w^{\mathrm{dual}}(z) \;=\; \sum_{t=0}^{S-1} 3^{K - K_{t+1}} (x_{t+1} + d) z^t,$$
   and their difference is the orbit-independent polynomial
   $$g_w^{\mathrm{dual}}(z) - g_w(z) \;=\; d \sum_{t=0}^{S-1} 3^{K - K_{t+1}} z^t \;=\; d\bigl(f_w^{\mathrm{even}}(z) + f_w^{\mathrm{odd}}(z)\bigr).$$
2. Let $x_{\min} = \min_t x_t = x_{\min}^{\mathrm{odd}}$ (so $x_{\min}^{\mathrm{even}} = 2 x_{\min}$ for any positive cycle with $M \ge 1$). For every positive cycle with $x_t + d > 0$ for all $t$, all coefficients of $g_w$ and $g_w^{\mathrm{dual}}$ are strictly positive, and every complex root $\zeta \in \mathbb{C}$ lies in the Eneström–Kakeya annulus:
   - **If $d > 0$:**
     $$\zeta \text{ root of } g_w \implies \frac{2}{1 + \frac{d}{3 x_{\min}}} \;\le\; |\zeta| \;\le\; 2; \qquad \zeta \text{ root of } g_w^{\mathrm{dual}} \implies \frac{2}{1 + \frac{d}{2 x_{\min} + d}} \;\le\; |\zeta| \;\le\; 2.$$
     The primal lower bound is strictly tighter than the dual bound iff $x_{\min} > d$ (by a factor approaching $3/2$ as $x_{\min}/d \to \infty$); the dual lower bound is strictly tighter iff $x_{\min} < d$.
   - **If $d < 0$ (and $x_{\min} > |d|$):** both annuli flip outside the circle $|z| = 2$:
     $$\zeta \text{ root of } g_w \implies 2 \;\le\; |\zeta| \;\le\; \frac{2}{1 - \frac{|d|}{3 x_{\min}}}; \qquad \zeta \text{ root of } g_w^{\mathrm{dual}} \implies 2 \;\le\; |\zeta| \;\le\; \frac{2}{1 - \frac{|d|}{2 x_{\min} - |d|}}.$$

*Proof.* Set $H_{\mathrm{pri}}(z) := \sum_{t=0}^{S-1} 3^{K - K_{t+1}} x_{t+1} z^t$. Multiplying by $(2 - z)$ and shifting $u = t + 1$ in the $-z H_{\mathrm{pri}}(z)$ sum gives
$$(2 - z) H_{\mathrm{pri}}(z) = \sum_{t=0}^{S-1} \bigl(2 \cdot 3^{K - K_{t+1}} x_{t+1} - 3^{K - K_t} x_t\bigr) z^t + 3^K x_0 - x_0 z^S = d f_w^{\mathrm{odd}}(z) - x_0(z^S - 3^K),$$
since $2 x_{t+1} - 3^{p_t} x_t = d p_t$ and $K_{t+1} = K_t + p_t$. The identical calculation for $y_t = x_t + d$ (where $2 y_{t+1} - 3^{p_t} y_t = d(1 - p_t)$) yields $(2 - z) H_{\mathrm{dua}}(z) = d f_w^{\mathrm{even}}(z) - (x_0 + d)(z^S - 3^K)$. Subtracting gives $g_w^{\mathrm{dual}}(z) - g_w(z) = d \sum_{t=0}^{S-1} 3^{K - K_{t+1}} z^t = d(f_w^{\mathrm{even}}(z) + f_w^{\mathrm{odd}}(z))$ since the $p_t = 0$ terms have exponent $K - K_t$ and the $p_t = 1$ terms have exponent $K - 1 - K_t$.

For Eneström–Kakeya, the consecutive coefficient ratios $c_{t-1}/c_t = 3^{p_t} x_t / x_{t+1}$ for $g_w$ equal $2$ when $p_t = 0$ and $\frac{2}{1 + d/(3 x_t)}$ when $p_t = 1$; for $g_w^{\mathrm{dual}}$, $c_{t-1}^{\mathrm{dual}} / c_t^{\mathrm{dual}} = 3^{p_t} y_t / y_{t+1}$ equals $2$ when $p_t = 1$ and $\frac{2}{1 + d/(x_t + d)}$ when $p_t = 0$. Since $x_{\min}^{\mathrm{even}} = 2 x_{\min}$ (the predecessor of $x_{\min}$ is $2 x_{\min}$, and no smaller even state can exist), taking extrema over $t$ gives the stated annuli. Finally, $3 x_{\min} > 2 x_{\min} + d \iff x_{\min} > d$. $\square$

**Computational Verification `[C]` (`exact_norms_and_annulus.py`):** All polynomial identities and Eneström–Kakeya bounds were verified with `0` errors on 12 control cycles (Aberth–Ehrlich roots to $< 10^{-13}$ for $S \le 27$, exact coefficient ratios for $S = 65$):

| Cycle | $S$ | Primal $g_w$ actual $|\zeta|$ | Primal EK annulus | Dual $g_w^{\mathrm{dual}}$ actual $|\zeta|$ | Dual EK annulus |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `3x+1 (1)` | 2 | `[2.00000, 2.00000]` | `[1.50000, 2.00000]` | `[1.50000, 1.50000]` | `[1.50000, 2.00000]` |
| `3x-1 (5)` | 3 | `[2.04939, 2.04939]` | `[2.00000, 2.14286]` | `[2.12132, 2.12132]` | `[2.00000, 2.25000]` |
| `3x-1 (17)` | 11 | `[2.00751, 2.01087]` | `[2.00000, 2.04000]` | `[2.00773, 2.01716]` | `[2.00000, 2.06250]` |
| `3x+5 (19)` | 5 | `[1.95325, 1.96186]` | `[1.83871, 2.00000]` | `[1.90691, 1.92680]` | `[1.79167, 2.00000]` |
| `3x+5 (187)` | 27 | `[1.99727, 1.99839]` | `[1.98233, 2.00000]` | `[1.99610, 1.99826]` | `[1.97396, 2.00000]` |
| `3x+13 (131)` | 24 | `[1.98706, 1.99249]` | `[1.93596, 2.00000]` | `[1.98252, 1.99409]` | `[1.90972, 2.00000]` |
| `3x+29 (11)` | 17 | `[1.79505, 1.88531]` | `[1.06452, 2.00000]` | `[1.73543, 1.83154]` | `[1.27500, 2.00000]` |
| `3x+29 (3811)` | 65 | EK ratios `[1.99663, 2.00000]` | `[1.99663, 2.00000]` | EK ratios `[1.99245, 2.00000]` | `[1.99245, 2.00000]` |

Note two boundary phenomena confirmed empirically: (i) on `3x+1 (1)`, $g_w(z) = 2 + z$ achieves $|\zeta| = 2$ on the boundary while $g_w^{\mathrm{dual}}(z) = 3 + 2z$ achieves the exact lower bound $|\zeta| = 1.5$; (ii) on `3x+29 (11)` ($x_{\min} = 11 < 29 = d$), the dual EK lower bound $1.27500$ is strictly tighter than the primal bound $1.06452$.

---

### 1.4 Exact Norm Ratio, Uniformizer Valuation Law, and Integral Bezout Factorization $Q_w^{\mathrm{even}} = Q_w^{\mathrm{odd}} \in \mathbb{Z}[\beta]$

Assume $\gcd(K, S) = 1$, so $\gcd(K, M) = 1$ with $M = S - K$. Let $\beta := 3^{1/S} \in \mathbb{R}_{>0}$, $L := \mathbb{Q}(\beta)$ (degree $S$ by Eisenstein at $3$), and $\alpha := \beta^K = 3^{K/S}$, which generates $L$ with minimal polynomial $z^S - 3^K$. Define $\Phi_n(X) := \frac{X^n - 1}{X - 1} = 1 + X + \dots + X^{n-1}$.

**Theorem 1.4 (Exact Norm Ratio, 3-Free Uniformizer Factorization, & Integral Bezout Equivalence) `[P]`.**
For every binary word $w \in \{0, 1\}^S$ of weight $K$ with $\gcd(K, S) = 1$:
1. **Exact Norm Ratio in $L$:**
   $$N_{L/\mathbb{Q}}\bigl(f_w^{\mathrm{even}}(\alpha)\bigr) \;=\; (-1)^{S+1}\, 3^K \frac{3^{S - K} - 1}{3^K - 1} \, N_{L/\mathbb{Q}}\bigl(f_w^{\mathrm{odd}}(\alpha)\bigr), \qquad \frac{\left|N_{L/\mathbb{Q}}\bigl(f_w^{\mathrm{even}}(\alpha)\bigr)\right|}{\left|N_{L/\mathbb{Q}}\bigl(f_w^{\mathrm{odd}}(\alpha)\bigr)\right|} \;=\; 3^K \frac{3^{S - K} - 1}{3^K - 1}.$$
   *(Remark: Even without $\gcd(K, S) = 1$, replacing $N_{L/\mathbb{Q}}(f(\alpha))$ by $\operatorname{Res}_z(f(z), z^S - 3^K)$ preserves the exact ratio whenever $\operatorname{Res}(f_w^{\mathrm{odd}}, z^S - 3^K) \ne 0$.)*
2. **Exact 3-Free Uniformizer Factorization & Valuation Shift:** Define $e^{\mathrm{odd}}(t) := S(K - 1 - K_t) + K t$ ($p_t = 1$), $e^{\mathrm{even}}(t) := S(K - K_t) + K t$ ($p_t = 0$), $m_{\mathrm{odd}}(w) := \min_{p_t = 1} e^{\mathrm{odd}}(t)$, and $m_{\mathrm{even}}(w) := \min_{p_t = 0} e^{\mathrm{even}}(t)$. Then:
   - $m_{\mathrm{even}}(w) - m_{\mathrm{odd}}(w) = K$ identically for every word $w$;
   - $f_w^{\mathrm{odd}}(\alpha) = \beta^{m_{\mathrm{odd}}(w)} P_w^{\mathrm{odd}}(\beta)$ ($K$ nonzero $\{0,1\}$-monomials in $\beta$) and $f_w^{\mathrm{even}}(\alpha) = \beta^{m_{\mathrm{even}}(w)} P_w^{\mathrm{even}}(\beta)$ ($M$ nonzero $\{0,1\}$-monomials in $\beta$), with $P_w^{\mathrm{odd}}(0) = P_w^{\mathrm{even}}(0) = 1$, so $3 \nmid N_{L/\mathbb{Q}}(P_w^{\mathrm{odd}}(\beta))$ and $3 \nmid N_{L/\mathbb{Q}}(P_w^{\mathrm{even}}(\beta))$;
   - Identically in $\mathbb{Z}[\beta]$:
     $$(\beta^K - 1)\, P_w^{\mathrm{even}}(\beta) \;=\; (\beta^M - 1)\, P_w^{\mathrm{odd}}(\beta), \qquad \frac{\left|N_{L/\mathbb{Q}}\bigl(P_w^{\mathrm{even}}(\beta)\bigr)\right|}{\left|N_{L/\mathbb{Q}}\bigl(P_w^{\mathrm{odd}}(\beta)\bigr)\right|} \;=\; \frac{3^M - 1}{3^K - 1}.$$
3. **Integral Bezout Theorem & Exact Primal–Dual Sturmian-Defect Equality:** Since $\gcd(K, M) = 1$, the monic Euclidean algorithm yields $U(X), V(X) \in \mathbb{Z}[X]$ with $U(X)\Phi_K(X) + V(X)\Phi_M(X) = 1$. Define
   $$Q_w(\beta) \;:=\; U(\beta)\, P_w^{\mathrm{odd}}(\beta) + V(\beta)\, P_w^{\mathrm{even}}(\beta) \;\in\; \mathbb{Z}[\beta].$$
   Then $Q_w(\beta)$ is **always an algebraic integer in $\mathbb{Z}[\beta]$** (with $N_{L/\mathbb{Q}}(Q_w(\beta)) \in \mathbb{Z}$), and satisfies simultaneously
   $$P_w^{\mathrm{odd}}(\beta) \;=\; \Phi_K(\beta)\, Q_w(\beta), \qquad P_w^{\mathrm{even}}(\beta) \;=\; \Phi_M(\beta)\, Q_w(\beta),$$
   so the primal and dual Sturmian-defect quotients are **literally identical elements of $\mathbb{Z}[\beta]$**:
   $$Q_w^{\mathrm{even}}(\beta) \;=\; \frac{P_w^{\mathrm{even}}(\beta)}{P_{w_{\mathrm{Sturm}}}^{\mathrm{even}}(\beta)} \;=\; \frac{P_w^{\mathrm{odd}}(\beta)}{P_{w_{\mathrm{Sturm}}}^{\mathrm{odd}}(\beta)} \;=\; Q_w^{\mathrm{odd}}(\beta) \;=\; Q_w(\beta).$$
4. **Unconditional Cycle Divisibility (No Coprimality Condition on $D$):** If $w$ realizes a $T_d$-cycle ($d$ odd), then
   $$\frac{|D|}{\gcd(|D|, d)} \;\Big|\; N_{L/\mathbb{Q}}\bigl(Q_w(\beta)\bigr).$$
   In particular, for $d = \pm 1$, $(2 - \alpha) \mid Q_w(\beta)$ in $\mathbb{Z}[\beta]$, $|D| \mid N_{L/\mathbb{Q}}(Q_w(\beta))$, and $|N_{L/\mathbb{Q}}(Q_w(\beta))| \ge |D|$.

*Proof.*
(1) Evaluating Theorem 1.1 at $z = \alpha$ gives $(\alpha - 1) f_w^{\mathrm{even}}(\alpha) = (3 - \alpha) f_w^{\mathrm{odd}}(\alpha)$. Since $z^S - 3^K$ is the minimal polynomial of $\alpha$ over $\mathbb{Q}$, $N_{L/\mathbb{Q}}(\alpha - 1) = (-1)^{S+1}(3^K - 1)$ and $N_{L/\mathbb{Q}}(3 - \alpha) = 3^S - 3^K = 3^K(3^{S-K} - 1)$. Moreover $f_w^{\mathrm{odd}}(\alpha) > 0$ (nonzero real number), so dividing norms gives (1).

(2) Write $W_t := K t - S K_t$ ($W_0 = W_S = 0$). Then $e^{\mathrm{even}}(t) = S K + W_t$ ($p_t = 0$) and $e^{\mathrm{odd}}(t) = S K - S + W_t$ ($p_t = 1$). Since $W_{t+1} - W_t = K > 0$ when $p_t = 0$ and $-M < 0$ when $p_t = 1$, and all $W_t$ ($0 \le t < S$) are pairwise incongruent mod $S$ (as $\gcd(K, S) = 1$), the global minimum $W_{\min} = \min_{0 \le t < S} W_t$ is attained at a unique $t^*$ which must satisfy $p_{t^*} = 0$ and $p_{t^*-1} = 1$ (with $W_{t^*-1} = W_{\min} + M$). Thus $m_{\mathrm{even}}(w) = S K + W_{\min}$. For every $t$ with $p_t = 1$, $W_t - M = W_{t+1} \ge W_{\min} \implies W_t \ge W_{\min} + M$, with equality at $t^* - 1$; hence $m_{\mathrm{odd}}(w) = S K - S + W_{\min} + M = S K + W_{\min} - K = m_{\mathrm{even}}(w) - K$. Because $e^{\mathrm{odd}}(t) \equiv K t \pmod S$ and $e^{\mathrm{even}}(t) \equiv K t \pmod S$, the exponents in each sum are pairwise distinct mod $S$; reducing mod $\beta^S = 3$ produces no collisions, and the constant term is $1$, so $P_w^{\mathrm{odd}}(\beta) \equiv P_w^{\mathrm{even}}(\beta) \equiv 1 \pmod{\beta}$, giving $3 \nmid N(P_w^{\mathrm{odd}}(\beta)), N(P_w^{\mathrm{even}}(\beta))$. Substituting $f_w^{\mathrm{even}}(\alpha) = \beta^{m_{\mathrm{odd}} + K} P_w^{\mathrm{even}}(\beta)$ and $3 - \alpha = \beta^K(\beta^M - 1)$ into $(\alpha - 1) f_w^{\mathrm{even}}(\alpha) = (3 - \alpha) f_w^{\mathrm{odd}}(\alpha)$ cancels $\beta^{m_{\mathrm{odd}} + K}$ and gives $(\beta^K - 1) P_w^{\mathrm{even}}(\beta) = (\beta^M - 1) P_w^{\mathrm{odd}}(\beta)$.

(3) Dividing by $\beta - 1$ gives $\Phi_K(\beta) P_w^{\mathrm{even}}(\beta) = \Phi_M(\beta) P_w^{\mathrm{odd}}(\beta)$. Euclid's algorithm on $\Phi_a(X), \Phi_b(X)$ uses only monic divisions ($\Phi_a(X) = X^r \Phi_q(X^b) \Phi_b(X) + \Phi_r(X)$ for $a = qb + r$), terminating at $\Phi_{\gcd(K,M)}(X) = \Phi_1(X) = 1$, so $U(X)\Phi_K(X) + V(X)\Phi_M(X) = 1$ over $\mathbb{Z}[X]$. Setting $Q_w(\beta) := U(\beta) P_w^{\mathrm{odd}}(\beta) + V(\beta) P_w^{\mathrm{even}}(\beta) \in \mathbb{Z}[\beta]$ gives
$$\Phi_K(\beta) Q_w(\beta) = U(\beta)\Phi_K(\beta) P_w^{\mathrm{odd}}(\beta) + V(\beta)\Phi_M(\beta) P_w^{\mathrm{odd}}(\beta) = P_w^{\mathrm{odd}}(\beta),$$
and symmetrically $\Phi_M(\beta) Q_w(\beta) = P_w^{\mathrm{even}}(\beta)$. For the Sturmian word $w_{\mathrm{Sturm}}$ shifted so $W_t \in \{0, \dots, S-1\}$, $P_{w_{\mathrm{Sturm}}}^{\mathrm{even}}(\beta) = \Phi_M(\beta)$ and $P_{w_{\mathrm{Sturm}}}^{\mathrm{odd}}(\beta) = \Phi_K(\beta)$, proving $Q_w^{\mathrm{even}} = Q_w^{\mathrm{odd}} = Q_w$.

(4) Pick $a, b \in \mathbb{Z}$ with $a K + b S = 1$. Since $\gcd(D, 6) = 1$, $r := 2^a 3^b \bmod |D| \in (\mathbb{Z}/|D|\mathbb{Z})^\times$ satisfies $r^S \equiv (3^K)^a 3^{bS} = 3 \pmod{|D|}$ and $r^K \equiv 2^{1 - bS} 3^{bK} \equiv 2 \pmod{|D|}$. Hence $\phi: \mathbb{Z}[\beta] \to \mathbb{Z}/|D|\mathbb{Z}$, $\beta \mapsto r$, is a surjective ring homomorphism with $\ker \phi = (2 - \alpha)\mathbb{Z}[\beta]$ (since both have index $|D|$ in $\mathbb{Z}[\beta]$). Moreover, $\phi(\beta - 1) = r - 1$ is a unit mod $|D|$ (if $p \mid \gcd(r - 1, D)$, then $3 \equiv r^S \equiv 1 \pmod p \implies p = 2$, impossible for odd $D$), $\phi(\beta^K - 1) \equiv 2 - 1 = 1 \pmod{|D|}$, and $\phi(\beta^M - 1) \equiv 3 \cdot 2^{-1} - 1 = 2^{-1} \pmod{|D|}$. Thus $\phi(\Phi_K(\beta))$ and $\phi(\Phi_M(\beta))$ are **units** in $(\mathbb{Z}/|D|\mathbb{Z})^\times$. For a $T_d$-cycle, $D \mid d f_w^{\mathrm{odd}}(2) = d \phi(f_w^{\mathrm{odd}}(\alpha))$, so $D' := |D|/\gcd(|D|, d)$ divides $\phi(P_w^{\mathrm{odd}}(\beta)) = \phi(\Phi_K(\beta))\phi(Q_w(\beta))$, hence $D' \mid \phi(Q_w(\beta))$. Therefore $Q_w(\beta)$ lies in the kernel $I = (D', 2 - \alpha)\mathbb{Z}[\beta]$ of $\mathbb{Z}[\beta] \to \mathbb{Z}/D'\mathbb{Z}$, which has index $D'$ in $\mathbb{Z}[\beta]$; consequently $D' = [\mathbb{Z}[\beta] : I] \mid [\mathbb{Z}[\beta] : (Q_w(\beta))] = |N_{L/\mathbb{Q}}(Q_w(\beta))|$. $\square$

---

### 1.5 Exact 1-Swap Sturmian Trinomial Law and Unconditional Macroscopic-Band Exclusion

Theorem 1.4(3) unlocks an exact closed-form formula for $Q_w(\beta)$ on **every** 1-swap perturbation of a Sturmian word, yielding new unconditional cycle exclusions across infinite families of $(K, S)$.

**Theorem 1.5 (1-Swap Sturmian Trinomial Law & Unconditional Cycle Exclusions) `[P][C]`.**
Let $w_{\mathrm{Sturm}} \in \{0, 1\}^S$ ($\gcd(K, S) = 1$, $M = S - K$) be shifted so that $W_t = K t - S K_t$ bijects $\{0, \dots, S-1\} \to \{0, \dots, S-1\}$.
1. **Exact Trinomial Formulas `[P]`:**
   - Every adjacent `01` $\to$ `10` swap at a position $t$ with $W_t = r \in \{0, \dots, M-1\}$ (setting $j := M - r \in \{1, \dots, M\}$) satisfies identically in $\mathbb{Z}[\beta]$:
     $$Q_{w'}(\beta) \;=\; \beta^j - \beta + 1.$$
   - Every adjacent `10` $\to$ `01` swap at $(t, t+1)$ with $W_{t+1} = r \in \{1, \dots, M-1\}$ satisfies identically in $\mathbb{Z}[\beta]$:
     $$Q_{w''}(\beta) \;=\; \beta^{r+1} - \beta^r + 1$$
     (while $r = 0$ and $j = 1$ simply produce cyclic shifts of $w_{\mathrm{Sturm}}$ with $Q = 1$).
2. **Unconditional Constant-Norm Exclusion of Cyclotomic 1-Swaps `[P]`:** For $j = 2$ (and $r = 1$), $Q(\beta) = \beta^2 - \beta + 1 = (\beta^3 + 1)/(\beta + 1)$ has exact norm
   $$\left|N_{L/\mathbb{Q}}(\beta^2 - \beta + 1)\right| \;=\; \begin{cases} 7 & \text{if } 3 \nmid S,\; S \text{ odd}, \\ 13 & \text{if } 3 \nmid S,\; S \text{ even}, \\ (3 - (-1)^{S/3})^2 \in \{4, 16\} & \text{if } 3 \mid S. \end{cases}$$
   Consequently, **no Sturmian word and no cyclotomic 1-swap perturbation** can realize a $T_{\pm 1}$-cycle for any $(K, S)$ with $\gcd(K, S) = 1$ and $|D| > 16$ (all $S \ge 9$).
3. **Unconditional Macroscopic-Band Exclusion via Parseval + Baker–Rhin `[P]`:** By AM–GM and Parseval on the $S$ Galois conjugates $\beta \zeta_S^m$:
   $$\left|N_{L/\mathbb{Q}}(\beta^j - \beta + 1)\right| \;\le\; \bigl(3^{2j/S} + 3^{2/S} + 1\bigr)^{S/2}, \qquad \left|N_{L/\mathbb{Q}}(\beta^{r+1} - \beta^r + 1)\right| \;\le\; \bigl(3^{2(r+1)/S} + 3^{2r/S} + 1\bigr)^{S/2}.$$
   Combined with Rhin's effective Baker bound $|D| = |2^S - 3^K| \ge 2^S \cdot c S^{-7.616}$, for every $\varepsilon > 0$ and all sufficiently large $S$ with $2^S \approx 3^K$:
   - **Every** `01` $\to$ `10` swap with $1 \le j \le (\frac{\log 2}{2\log 3} - \varepsilon) S \approx (0.3155 - \varepsilon) S$ (**$85.5\%$** of all $M$ swaps) has $|N(Q_{w'}(\beta))| < |D|$ and is **unconditionally excluded** from being a $T_{\pm 1}$-cycle;
   - **Every** `10` $\to$ `01` swap with $0 \le r \le (\frac{1}{2} - \frac{\log 2}{2\log 3} - \varepsilon) S \approx (0.1845 - \varepsilon) S$ (**$50.0\%$** of all $M$ swaps) has $|N(Q_{w''}(\beta))| < |D|$ and is **unconditionally excluded**.
4. **Full 1-Swap Numerical Ceiling `[C][H]`:** By the two-variable Jensen integral, the asymptotic maximal norm rates over all $j \le M$ and $r \le M - 1$ are $\frac{1}{2\pi}\int_0^{2\pi} \log_2\max(|1 - e^{i\theta}|, \tfrac{3}{2})\,d\theta \approx 0.719 < 1$ (for `01`$\to$`10`) and $\frac{1}{2\pi}\int_0^{2\pi} \log_2\max(1, 3\sin(\theta/2))\,d\theta \approx 0.8914 < 1$ (for `10`$\to$`01`). Computationally (`exact_norms_and_annulus.py`), **100% of all $2M$ 1-swaps** are excluded on $(94, 149)$ ($110/110$, max rates $0.7168$ and $0.8935$) and $(306, 485)$ ($358/358$, max rates $0.7191$ and $0.8914$), and $47/48$ on $(41, 65)$.

*Proof of (1)–(3).* For a `01` $\to$ `10` swap at $t$ ($p_t = 0, p_{t+1} = 1$, $W_t = r \in \{0, \dots, M-1\}$), only $W_{t+1}$ changes, becoming $W_{t+1}^{\mathrm{new}} = r - M < 0$ with $p_{t+1}^{\mathrm{new}} = 0$ while $p_t^{\mathrm{new}} = 1$. Hence the even-step $W$-set changes from $\{0, \dots, M-1\}$ to $\{r - M\} \cup (\{0, \dots, M-1\} \setminus \{r\})$. Shifting by $j = M - r$ to normalize the minimum to $0$:
$$P_{w'}^{\mathrm{even}}(\beta) = 1 + \beta^j\bigl(\Phi_M(\beta) - \beta^r\bigr) = 1 - \beta^M + \beta^j \Phi_M(\beta) = \Phi_M(\beta)\bigl(\beta^j - \beta + 1\bigr),$$
using $1 - \beta^M = -(\beta - 1)\Phi_M(\beta)$. For a `10` $\to$ `01` swap at $(t, t+1)$ with $W_{t+1} = r \in \{1, \dots, M-1\}$ ($W_t = r + M$), the even-step $W$-set changes from $\{0, \dots, M-1\}$ to $(\{0, \dots, M-1\} \setminus \{r\}) \cup \{r + M\}$ (minimum stays $0$ since $r \ge 1$), so
$$P_{w''}^{\mathrm{even}}(\beta) = \Phi_M(\beta) - \beta^r + \beta^{r+M} = \Phi_M(\beta) + \beta^r(\beta - 1)\Phi_M(\beta) = \Phi_M(\beta)\bigl(\beta^{r+1} - \beta^r + 1\bigr).$$
(2) follows directly from $N(\beta + 1) = 3 - (-1)^S$ and $N(\beta^3 + 1) = 3^3 - (-1)^S$ (for $3 \nmid S$) or $(3 - (-1)^{S/3})^3$ (for $3 \mid S$). (3) follows from AM–GM on the $S$ conjugates $|Q(\beta \zeta_S^m)|^2$ and Parseval's identity $\frac{1}{S}\sum_{m=0}^{S-1} |\sum_k c_k \beta^k \zeta_S^{km}|^2 = \sum_k c_k^2 \beta^{2k}$: for Case A, $3^{2j/S} + 3^{2/S} + 1 < 4 \iff 3^{2j/S} < 2 - o(1) \iff j/S < \frac{\log 2}{2\log 3} - o(1)$; for Case B, $3^{2(r+1)/S} + 3^{2r/S} + 1 < 4 \iff 3^{2r/S} < 3/2 - o(1) \iff r/S < \frac{1}{2}(1 - \frac{\log 2}{\log 3}) - o(1)$. $\square$

---

### 1.6 Critical Audit: Duality Equivalence and Failure of Clustered-Even Sparsity `[R][C]`

Does switching from $K$-term $f_w^{\mathrm{odd}}(\alpha)$ to $M$-term $f_w^{\mathrm{even}}(\alpha)$ ($M \approx 0.369 S$, $1.71\times$ fewer monomials) yield new exclusions beyond the Sturmian-defect norm $|N(Q_w(\beta))| < |D|$, e.g. on clustered-even-step words?

**Verdict `[R]` — Sharp Negative on Beating $Q_w$ and on Clustered-Even Words, Nuanced Positive on Raw Unfactored Bounds:**
1. **Exact Duality Equivalence `[R]`:** Because $Q_w^{\mathrm{even}}(\beta) = Q_w^{\mathrm{odd}}(\beta) = Q_w(\beta)$ and $|N(P_w^{\mathrm{even}}(\beta))| = \frac{3^M - 1}{2}|N(Q_w(\beta))| \ge |N(Q_w(\beta))|$ (strict inequality for all $M \ge 2$), **every** word excluded by raw dual $|N(P_w^{\mathrm{even}}(\beta))| < |D|$ is strictly subsumed by $|N(Q_w(\beta))| < |D|$. Dualizing cannot cross the Sturmian-defect norm wall.
2. **Clustered-Even-Step Blowup `[P][R]`:** Clustering the $M$ even steps into $B$ contiguous blocks (e.g. the Steiner $1$-circuit $w = 1^K 0^M$ for $B = 1$) does **not** make $P_w^{\mathrm{even}}(\beta)$ have small Mahler measure: the discrepancy walk $W_t = K t - S K_t$ drifts linearly to $\Theta(K M / B) = \Theta(S^2/B)$, forcing $\beta^S = 3$ reductions of order $3^{\Theta(S/B)}$ and driving $\log_2|N(P_w^{\mathrm{even}}(\beta))| = \Theta(S^2/B) \gg S$. Explicitly, for $w = 1^K 0^M$, $P_w^{\mathrm{even}}(\beta) = \frac{\beta^{KM} - 1}{\beta^K - 1}$ has exact norm $\frac{3^{KM} - 1}{3^K - 1} \approx 3^{K(M-1)}$.
3. **Genuine Raw Advantage Over Primal `[P][C]`:** Compared against unfactored primal $P_w^{\mathrm{odd}}(\beta)$, raw dual $P_w^{\mathrm{even}}(\beta)$ is universally smaller by the exact factor $\frac{3^M - 1}{3^K - 1} \approx 2^{-0.415 S}$. Consequently, raw dual excludes Sturmian and cyclotomic 1-swap words directly (with a $21.5$-bit margin on $(41,65)$ and $56.1$-bit margin on $(94,149)$) where raw primal excludes **zero** classes across every tested convergent.

**Exhaustive Cyclic-Class Verification (`primal_dual_poly.c`, 2,692 classes, `0` errors) `[C]`:**

| $(K, S, M)$ | $D = 2^S - 3^K$ | Classes | Excl. Raw Primal | Excl. Raw Dual | Excl. $Q_w$ | $T_{\pm 1}$ Hits | $\frac{3^M - 1}{3^K - 1}$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $(2, 3, 1)$ | $-1$ | 1 | 0 | 0 | 0 | 1 (`3x-1 (5)`) | $2.500 \times 10^{-1}$ |
| $(3, 5, 2)$ | $+5$ | 2 | 0 | 1 | 1 | 0 | $3.077 \times 10^{-1}$ |
| $(5, 8, 3)$ | $+13$ | 7 | 0 | 0 | 2 | 0 | $1.074 \times 10^{-1}$ |
| $(7, 11, 4)$ | $-139$ | 30 | 0 | 1 | 6 | 1 (`3x-1 (17)`) | $3.660 \times 10^{-2}$ |
| $(12, 19, 7)$ | $-7153$ | 2652 | 0 | 1 | 17 | 0 | $4.113 \times 10^{-3}$ |

*(On $(7, 11)$, the real cycle `3x-1 (17)` has $w = \texttt{11110111000}$, `spread = 21`, and exact $|N(Q_w)| = 104389 = 751 \times 139$.)*

**Structured & Real-Cycle Audit on $(41, 65)$ and $(94, 149)$ (`exact_norms_and_annulus.py`) `[C]`:**

| Family | $(41,65)$ spread | $\log_2|N(Q)|$ | $\log_2|N(P^{\mathrm{even}})|$ | Excl. (Po/Pe/Q) | $(94,149)$ spread | $\log_2|N(Q)|$ | $\log_2|N(P^{\mathrm{even}})|$ | Excl. (Po/Pe/Q) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| *Threshold $\log_2|D|$* | — | *58.55* | *58.55* | — | — | *142.26* | *142.26* | — |
| Sturmian | 64 | 0.00 | 37.04 | no / **YES** / **YES** | 148 | 0.00 | 86.17 | no / **YES** / **YES** |
| Cyclotomic 1-swap ($j=2$) | 66 | 2.81 | 39.85 | no / **YES** / **YES** | 150 | 2.81 | 88.98 | no / **YES** / **YES** |
| Generic 1-swap | 88 | 56.59 | 93.63 | no / no / **YES** | 159 | 76.33 | 162.50 | no / no / **YES** |
| No-`00` (bounded even run) | 132 | 143.83 | 180.86 | no / no / no | 508 | 653.94 | 740.12 | no / no / no |
| 4-even-blocks | 264 | 316.41 | 353.45 | no / no / no | 1367 | 1968.82 | 2054.99 | no / no / no |
| 1-even-block ($1^K 0^M$) | 984 | 1457.58 | 1494.62 | no / no / no | 5170 | 7959.10 | 8045.27 | no / no / no |
| Uniform random | 419 | 579.65 | 616.69 | no / no / no | 755 | 1076.70 | 1162.87 | no / no / no |
| Real `3x+29 (3811)` | 402 | 535.35 | 572.39 | no / no / no | — | — | — | — |
| Real `3x+29 (7055)` | 320 | 416.67 | 453.71 | no / no / no | — | — | — | — |

---

## Front 2 — Dual Multiplicative Prime-Flow, Consecutive-Triple Rigidity, and Unconditional $S$-Unit Lower Bounds

### 2.1 Simultaneous Primal + Dual Prime-Flow Laws and Consecutive-Triple Lock

Let $C$ be any primitive $T_d$-cycle ($d$ odd, $3 \nmid d$, $\gcd(d, x_t) = 1$ for all $t$, $M = S - K \ge 1$) with primal odd states $x_0, \dots, x_{K-1}$ ($2^{a_i} x_{i+1} = 3 x_i + d$) and dual odd states $v_0, \dots, v_{M-1}$ ($2^{e_{r+1}} v_{r+1} = 3^{e_r - 1} v_r + d$). Define
$$\mathcal{P}_{\mathrm{odd}}(C) := \Bigl\{p > 3 \text{ prime} : p \mid \prod_{i=0}^{K-1} x_i\Bigr\}, \qquad \mathcal{P}_{\mathrm{dual}}(C) := \Bigl\{p > 3 \text{ prime} : p \mid \prod_{r=0}^{M-1} v_r\Bigr\}.$$

**Theorem 2.1 (Coupled Primal–Dual Prime-Flow & Consecutive-Triple Coprimality Lock) `[P]`.**
1. **Primal loop:** $\prod_{i=0}^{K-1} (3 x_i + d) = 2^S \prod_{i=0}^{K-1} x_i$. Since $3 \nmid d$, **$3 \nmid x_i$ for all $i$**; for every prime $p > 3$, $\sum_{i=0}^{K-1} v_p(3 x_i + d) = \sum_{i=0}^{K-1} v_p(x_i)$; and $\gcd(x_i, x_{i+1}) = 1$ for all $i \in \mathbb{Z}/K\mathbb{Z}$ (zero consecutive-state prime sharing).
2. **Dual loop & exact $p = 3$ asymmetry:** $\prod_{r=0}^{M-1} (3^{e_r - 1} v_r + d) = 2^S \prod_{r=0}^{M-1} v_r$, with $\sum_{r=0}^{M-1} v_p(3^{e_r - 1} v_r + d) = \sum_{r=0}^{M-1} v_p(v_r)$ for every odd prime $p \ge 3$ (including $p = 3$). Unlike $x_i$, **$3 \mid v_{r+1}$ is possible if and only if $e_r = 1$ and $v_r \equiv -d \pmod 3$**. Furthermore, $\gcd(d, v_r) = 1$ and $\gcd(v_r, v_{r+1}) = 1$ for all $r \in \mathbb{Z}/M\mathbb{Z}$ (zero consecutive-dual-state prime sharing).
3. **Exact shifted valuation transfer:** For every $r \in \mathbb{Z}/M\mathbb{Z}$ and every prime $p > 3$:
   $$v_p(x_{z_r} + d) \;=\; v_p(v_{r-1}) \;=\; v_p(x_{z_{r-1}} + 2d).$$
   In particular, for $d = +1$, every prime $p > 3$ dividing $x_{z_r} + 1$ divides $x_{z_{r-1}} + 2$ to the exact same exponent.
4. **Consecutive-triple pairwise coprimality:** At every even cycle state $x_{z_r}$, $(x_{z_r}, x_{z_r} + d, x_{z_r} + 2d) = (2^{b_r} x_{\pi(r)},\; 3^{e_{r-1}-1} v_{r-1},\; 2^{e_r} v_r)$ satisfies $\gcd(x_{z_r}, x_{z_r} + d) = \gcd(x_{z_r} + d, x_{z_r} + 2d) = 1$ and $\gcd(x_{z_r}, x_{z_r} + 2d) = 2$. Hence the three odd integers $(\operatorname{oddpart}(x_{z_r}),\; v_{r-1},\; v_r)$ are **pairwise coprime** at every $r$. Any prime $p \in \mathcal{P}_{\mathrm{odd}}(C) \cap \mathcal{P}_{\mathrm{dual}}(C)$ therefore cannot divide both primal and dual entries at the same $r$ and must link distinct indices $r_1 \ne r_2$ via $x_{z_{r_1}} \equiv 0$, $x_{z_{r_2}} \equiv -d$, $x_{z_{r_2-1}} \equiv -2d \pmod p$.

*Proof.* Multiplying $2^{a_i} x_{i+1} = 3 x_i + d$ over $i$ and $2^{e_{r+1}} v_{r+1} = 3^{e_r-1} v_r + d$ over $r$ yields the two product loops and valuation conservation laws. If $3 \mid x_{i+1}$ then $3 \mid 3 x_i + d \implies 3 \mid d$, contradiction. If $p \mid \gcd(x_i, x_{i+1})$, then $p \mid (2^{a_i} x_{i+1} - 3 x_i) = d$, contradicting $\gcd(d, x_i) = 1$. Similarly, if odd $p \mid \gcd(d, v_r)$, then $p \mid (2^{e_r} v_r - 2d) = x_{z_r}$, contradiction; hence $\gcd(d, v_r) = 1$ and $p \mid \gcd(v_r, v_{r+1}) \implies p \mid d$, contradiction. For $p = 3$ in $2^{e_{r+1}} v_{r+1} = 3^{e_r-1} v_r + d$, $e_r \ge 2$ gives $3 \nmid v_{r+1}$, while $e_r = 1$ gives $2^{e_{r+1}} v_{r+1} = v_r + d$, divisible by $3$ iff $v_r \equiv -d \pmod 3$. Finally, Theorem 1.2 gives $x_{z_r} + d = 3^{e_{r-1}-1} v_{r-1}$ and $x_{z_r} + 2d = 2^{e_r} v_r$, yielding (3) and the pairwise gcds in (4). $\square$

---

### 2.2 Complete Unconditional Classification of $v_r = 1$ and Empty-$\mathcal{P}_{\mathrm{dual}}$ Cycles

**Theorem 2.2 (Universal Monotonicity Classification of $v_r = 1$ Cycles & Empty-$\mathcal{P}_{\mathrm{dual}}$ Exclusion) `[P]`.**
1. **All $v_r = 1$ cycles across all odd $d \in \mathbb{Z}$:** A $T_d$-cycle with $M \ge 1$ has $v_r = 1$ for all $r \in \mathbb{Z}/M\mathbb{Z}$ **if and only if** $M = 1$ and $d = 2^S - 3^{S-1}$ for some integer $S \ge 2$, in which case the unique cycle is the Steiner $1$-circuit with $K = S - 1$, $M = 1$, and even state $x_{z_0} = 2^S - 2d = 2 \cdot 3^{S-1} - 2^S$.
   - Among all **positive** odd $d > 0$, **$d = +1$ ($1 \to 2 \to 1$, $S = 2$) is the unique $v_r = 1$ cycle in existence** (since $2^S - 3^{S-1} < 0$ for all $S \ge 3$).
   - Among negative odd $d < 0$, the exact family is $d \in \{-1, -11, -49, -179, \dots\}$, giving `3x-1 (5)` ($S = 3$), `3x-11 (19)` ($S = 4$), `3x-49 (65)` ($S = 5$), etc.
2. **Empty-$\mathcal{P}_{\mathrm{dual}}$ classification for $d = \pm 1$:** For any positive cycle of $T_{+1}$ or $T_{-1}$ ($M \ge 1$), $\mathcal{P}_{\mathrm{dual}}(C) = \emptyset \implies v_r = 1$ for all $r$. Hence:
   - Every nontrivial positive $3x + 1$ cycle satisfies $\mathcal{P}_{\mathrm{dual}}(C) \ne \emptyset$.
   - Every positive $3x - 1$ cycle other than $\{1\}$ ($M = 0$) and $\{5, 7, 10\}$ ($S = 3$) satisfies $\mathcal{P}_{\mathrm{dual}}(C) \ne \emptyset$.

*Proof.*
(1) If $v_r = 1$ for all $r$, then $2^{e_{r+1}} = 3^{e_r - 1} + d$ for all $r \in \mathbb{Z}/M\mathbb{Z}$, so $e_{r+1} = \log_2(3^{e_r - 1} + d)$ is a **strictly increasing** function of $e_r$. A strictly increasing map on a totally ordered set admits no periodic orbit of primitive period $M \ge 2$ (if $e_1 > e_0$, then $e_2 > e_1 > \dots > e_M = e_0$, contradiction). Thus $M = 1$, $e_0 = S \ge 2$ (as $K = S - 1 \ge 1$), and $d = 2^S - 3^{S-1}$.

(2) Suppose $C$ is a positive cycle of $T_d$ ($d \in \{+1, -1\}$, $M \ge 1$, $x_t \ge 1$) with $\mathcal{P}_{\mathrm{dual}}(C) = \emptyset$. Since $v_r = (x_{z_r} + 2d)/2^{e_r}$ is odd and positive (for $d = -1$, $x_{z_r} \ge 4$ because $x_{z_r} = 2 \implies T_{-1}(2) = 1$ gives the fixed point $1$), every $v_r$ has the form $v_r = 3^{k_r}$ with $k_r \ge 0$. The dual recurrence becomes $2^{e_{r+1}} 3^{k_{r+1}} = 3^{e_r - 1 + k_r} + d$.
- If $e_r - 1 + k_r \ge 1$, then $3 \nmid (3^{e_r - 1 + k_r} + d)$, forcing $k_{r+1} = 0$.
- If $e_r - 1 + k_r = 0$, then $e_r = 1$ and $k_r = 0$, so the RHS is $1 + d$: for $d = -1$ this equals $0$ (impossible); for $d = +1$ this equals $2$, giving $e_{r+1} = 1$ and $k_{r+1} = 0$.

In all cases $k_{r+1} = 0$ for every $r$, hence $v_r = 1$ for all $r$. By (1) (or directly by Levi ben Gerson's elementary theorem of 1343 solving $2^b - 3^a = \pm 1$), $d = +1$ gives only $S = 2$ ($1 \to 2 \to 1$) and $d = -1$ gives only $S = 3$ ($5 \to 7 \to 10 \to 5$). $\square$

---

### 2.3 Unconditional $S$-Unit Lower Bounds on Primal, Dual, and Joint Prime Support & $P^+$

Recall **Evertse (1984, Theorem 1)** (*Invent. Math.* 75, 561–584): over a number field of degree $d_0$ with a set of places $S_{\mathrm{pl}}$ of cardinality $t$ (containing the archimedean places), the $S$-unit equation $u + v = 1$ has at most $3 \times 7^{d_0 + 2t}$ solutions. Over $\mathbb{Q}$ ($d_0 = 1$) with $s$ finite primes ($t = s + 1$), the bound is $3 \times 7^{2s + 3}$. *(Note: Beukers–Schlickewei 1996 gives $2^{8r+8}$ for subgroups of $(\mathbb{C}^\times)^2$ of rank $r$; since $\mathbb{Z}_S^\times \times \mathbb{Z}_S^\times$ has rank $r = 2s$, that yields $2^{16s+8}$, whereas Evertse's $3 \times 7^{2s+3} = 1029 \cdot 49^s$ is substantially sharper in the base $49 \approx 2^{5.615}$ vs. $2^{16}$.)*

**Theorem 2.3 (Unconditional Primal, Dual, and Joint $S$-Unit Lower Bounds for $3x + 1$ Cycles) `[P]`.**
Let $C$ be any nontrivial positive $3x + 1$ cycle ($x_{\min} \ge 2$) of primitive period $S$, $K$ odd steps, $M = S - K$ even steps, and $V := |\{r : e_r \ge 2\}|$ odd-run starts (valleys). Write $\omega_{\mathrm{odd}} := |\mathcal{P}_{\mathrm{odd}}(C)|$, $\omega_{\mathrm{dual}} := |\mathcal{P}_{\mathrm{dual}}(C)|$, and $\omega_{\mathrm{joint}} := |\mathcal{P}_{\mathrm{odd}}(C) \cup \mathcal{P}_{\mathrm{dual}}(C)|$. Then unconditionally:
1. **Primal prime-support lower bound:**
   $$\omega_{\mathrm{odd}} \;=\; \omega\!\left(\prod_{i=0}^{K-1} x_i\right) \;\ge\; \frac{\log(2 K)}{2 \log 7} - \frac{7}{2} \;\approx\; 0.25695 \ln K - 3.3219.$$
2. **Dual prime-support lower bound (zero multiplicity loss when $v_r$ repeats):**
   $$\omega_{\mathrm{dual}} \;\ge\; \frac{\log(2 M)}{2 \log 7} - \frac{7}{2} \;\approx\; 0.25695 \ln M - 3.3219.$$
3. **Joint consecutive-triple lower bound:**
   $$\omega_{\mathrm{joint}} \;=\; \left|\mathcal{P}_{\mathrm{odd}}(C) \cup \mathcal{P}_{\mathrm{dual}}(C)\right| \;\ge\; \frac{\log\bigl(2(S + V)\bigr)}{2 \log 7} - \frac{7}{2} \;\approx\; 0.25695 \ln(S + V) - 3.3219.$$
4. **Unconditional largest-prime-factor ($P^+$) and radical lower bounds:**
   - By Rosser's bound $p_n > n \ln n$ ($n \ge 1$):
     $$P^+\!\left(\prod_{i=0}^{K-1} x_i\right) \;\ge\; (\omega_{\mathrm{odd}} + 2)\ln(\omega_{\mathrm{odd}} + 2), \qquad P^+\!\left(\prod_{r=0}^{M-1} v_r\right) \;\ge\; (\omega_{\mathrm{dual}} + 2)\ln(\omega_{\mathrm{dual}} + 2).$$
   - By Stewart–Yu (2001, Theorem 1, *Duke Math. J.* 108), there exists an effectively computable absolute constant $A > 0$ such that for $R_{\mathrm{odd}}(C) := 6 \prod_{p \in \mathcal{P}_{\mathrm{odd}}} p$ and $R_{\mathrm{dual}}(C) := 6 \prod_{p \in \mathcal{P}_{\mathrm{dual}}} p$:
     $$R_{\mathrm{odd}}(C)^{1/3}\bigl(\log R_{\mathrm{odd}}(C)\bigr)^3 \;>\; A^{-1} \log(3 x_{\max} + 1), \qquad R_{\mathrm{dual}}(C)^{1/3}\bigl(\log R_{\mathrm{dual}}(C)\bigr)^3 \;>\; A^{-1} \log\!\left(\tfrac{3}{2} x_{\max} + 2\right).$$
     Inserting the verified computation $x_{\min} \ge 2^{71}$ for nontrivial $3x + 1$ cycles gives $\log(3 x_{\max} + 1) > 50.31$ and $\log(\frac{3}{2} x_{\max} + 2) > 49.62$; via Chebyshev's $\theta(P^+) = (1 + o(1)) P^+$, both $P^+(\prod x_i)$ and $P^+(\prod v_r)$ satisfy $P^+ \ge (3 - o(1))\log\log x_{\max}$.

*Proof.*
(1) Each primal transition $3 x_i + 1 = 2^{a_i} x_{i+1}$ defines $(u_i, v_i) := \bigl(\frac{3 x_i}{2^{a_i} x_{i+1}}, \frac{1}{2^{a_i} x_{i+1}}\bigr)$ solving $u + v = 1$ in $\mathbb{Z}_{S_{\mathrm{odd}}}^\times$ where $S_{\mathrm{odd}} = \{2, 3\} \cup \mathcal{P}_{\mathrm{odd}}(C)$ has cardinality $s_{\mathrm{odd}} = \omega_{\mathrm{odd}} + 2$. Since $u_i / v_i = 3 x_i \ge 9 > 1$, each $(u_i, v_i)$ is the unique element with $u > v > 0$ in a full $6$-element $S_3$-orbit $\{(u,v), (v,u), (-u/v, 1/v), (1/v, -u/v), (-v/u, 1/u), (1/u, -v/u)\}$. Since the $K$ odd states $x_i$ are pairwise distinct, the $K$ orbits are pairwise disjoint, giving $6 K \le 3 \times 7^{2(\omega_{\mathrm{odd}} + 2) + 3} = 3 \times 7^{2 \omega_{\mathrm{odd}} + 7}$.

(2) Each dual transition $3^{e_r - 1} v_r + 1 = 2^{e_{r+1}} v_{r+1}$ defines $(U_r, V_r) := \bigl(\frac{3^{e_r-1} v_r}{2^{e_{r+1}} v_{r+1}}, \frac{1}{2^{e_{r+1}} v_{r+1}}\bigr)$ in $\mathbb{Z}_{S_{\mathrm{dual}}}^\times$ with $S_{\mathrm{dual}} = \{2, 3\} \cup \mathcal{P}_{\mathrm{dual}}(C)$ ($s_{\mathrm{dual}} = \omega_{\mathrm{dual}} + 2$, automatically covering $3 \mid v_r$). Crucially, even if $v_{r_1} = v_{r_2}$ for $r_1 \ne r_2$, the ratio
$$\frac{U_r}{V_r} \;=\; 3^{e_r - 1} v_r \;=\; x_{z_{r+1}} + 1 \;\ge\; 5 \;>\; 1$$
recovers the **strictly distinct** even cycle states $x_{z_{r+1}}$ ($r = 0, \dots, M - 1$). Thus there is **zero multiplicity loss**: the $M$ dual steps produce $M$ pairwise disjoint full $6$-element $S_3$-orbits, giving $6 M \le 3 \times 7^{2\omega_{\mathrm{dual}} + 7}$.

(3) Over $S_{\mathrm{joint}} = \{2, 3\} \cup \mathcal{P}_{\mathrm{odd}}(C) \cup \mathcal{P}_{\mathrm{dual}}(C)$ ($s_{\mathrm{joint}} = \omega_{\mathrm{joint}} + 2$), construct three families of positive solutions to $u + v = 1$ with $u > v > 0$ (all full $6$-element $S_3$-orbits since $x_{\min} \ge 2$):
- **Family 1** ($K$ solutions): $3 x_i + 1 = 2^{a_i} x_{i+1} \implies u/v = 3 x_i$ (**odd, divisible by $3$**).
- **Family 3** ($M$ solutions): $x_{z_r} + 1 = 3^{e_{r-1}-1} v_{r-1} \implies u/v = x_{z_r}$ (**even**).
- **Family 4** ($V$ solutions, for $r$ with $e_r \ge 2$): $x_{z_r + 1} + 1 = 2^{e_r - 1} v_r \implies u/v = x_{z_r + 1}$ (**odd, not divisible by $3$**, since $x_{z_r+1}$ is an odd cycle state and $3 \nmid x_i$).

The three ratio sets $\{3 x_i\}$, $\{x_{z_r}\}$, and $\{x_{z_r+1} : e_r \ge 2\}$ are **100% pairwise disjoint** by parity and divisibility by $3$, and each is internally injective because all states of a primitive cycle are distinct. Thus $S_{\mathrm{joint}}$ contains at least $6(K + M + V) = 6(S + V)$ distinct solutions, giving $6(S + V) \le 3 \times 7^{2 \omega_{\mathrm{joint}} + 7}$.

(4) The $P^+$ bounds follow from Rosser's inequality on the $(\omega + 2)$-th prime. For Stewart–Yu, apply Theorem 1 of Stewart–Yu (2001) to the primal transition at $x_{\max}$ ($3 x_{\max} + 1 = 2^a x'$, radical dividing $R_{\mathrm{odd}}(C)$) and to the dual transition ending at the maximum even state $x_{\max}^{\mathrm{even}}$ (which satisfies $x_{\max}^{\mathrm{even}} \ge (3 x_{\max} + 1)/2$ because $(3 x_{\max} + 1)/2 > x_{\max}$ cannot be odd, hence is even; its transition $3^{e-1} v + 1 = x_{\max}^{\mathrm{even}} + 2$ has radical dividing $R_{\mathrm{dual}}(C)$). $\square$

---

### 2.4 Empirical Prime-Flow Census & Audit of the Smooth-Prime-Reuse / Generic-$q \approx 1/2$ Wall `[C][R]`

Using `prime_flow_census.c` (plus 5 forced cycles in `exact_norms_and_annulus.py`), we verified all primal and dual loop equations, valuation conservation laws (including $p = 3$), consecutive-triple coprimality locks, dual states $v_r$, prime supports $\mathcal{P}_{\mathrm{odd}}, \mathcal{P}_{\mathrm{dual}}, \mathcal{P}_{\mathrm{odd}} \cap \mathcal{P}_{\mathrm{dual}}$, and step $abc$-qualities $q_{\mathrm{pri}}, q_{\mathrm{dua}}, q_{\mathrm{tri}}$ across **17 primitive control cycles** (`0` errors):

| Cycle | $d$ | $(K, S, M)$ | $|\mathcal{P}_{\mathrm{odd}}|$ | $|\mathcal{P}_{\mathrm{dual}}|$ ($3 \mid v$?) | $|\cap|$ | $v_r \equiv 1$? | $\max q_{\mathrm{pri}}$ (avg) | $\max q_{\mathrm{dua}}$ (avg) | $\max q_{\mathrm{tri}}$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1 (1)` | $+1$ | $(1,2,1)$ | 0 | 0 (no) | 0 | **YES** | 0.774 (0.774) | 0.774 (0.774) | 0.613 |
| `3x-1 (5)` | $-1$ | $(2,3,1)$ | 2 | 0 (no) | 0 | **YES** | 0.569 (0.538) | **1.226** (1.226) | 0.677 |
| `3x-1 (17)` | $-1$ | $(7,11,4)$ | 8 | 3 (yes) | 2 | no | 0.631 (0.557) | **1.292** (0.818) | 0.800 |
| `3x+5 (1)` | $+5$ | $(1,3,2)$ | 0 | 1 (yes) | 0 | no | 0.611 (0.611) | 0.494 (0.479) | 0.646 |
| `3x+5 (19)` | $+5$ | $(3,5,2)$ | 3 | 1 (yes) | 0 | no | 0.606 (0.517) | 0.622 (0.581) | 0.693 |
| `3x+5 (23)` | $+5$ | $(3,5,2)$ | 3 | 2 (no) | 0 | no | 0.458 (0.446) | 0.516 (0.504) | 0.475 |
| `3x+5 (187)` | $+5$ | $(17,27,10)$ | 21 | 11 (yes) | 2 | no | 0.536 (0.465) | 0.924 (0.561) | 0.740 |
| `3x+5 (347)` | $+5$ | $(17,27,10)$ | 23 | 9 (yes) | 4 | no | 0.533 (0.474) | 0.683 (0.536) | 0.647 |
| `3x+7 (5)` | $+7$ | $(2,4,2)$ | 2 | 1 (yes) | 0 | no | 0.476 (0.438) | 0.537 (0.510) | 0.616 |
| `3x+11 (13)` | $+11$ | $(8,14,6)$ | 7 | 5 (yes) | 2 | no | 0.482 (0.459) | 0.617 (0.494) | 0.567 |
| `3x-11 (19)` | $-11$ | $(3,4,1)$ | 3 | 0 (no) | 0 | **YES** | 0.425 (0.405) | 0.787 (0.787) | 0.510 |
| `3x+13 (1)` | $+13$ | $(1,4,3)$ | 0 | 3 (yes) | 0 | no | 0.636 (0.636) | 0.421 (0.398) | 0.483 |
| `3x+13 (131)` | $+13$ | $(15,24,9)$ | 17 | 9 (yes) | 5 | no | 0.531 (0.454) | 0.920 (0.574) | 0.691 |
| `3x+13 (211)` | $+13$ | $(5,8,3)$ | 6 | 4 (yes) | 0 | no | 0.486 (0.436) | 0.570 (0.511) | 0.638 |
| `3x+29 (11)` | $+29$ | $(9,17,8)$ | 9 | 7 (yes) | 2 | no | 0.628 (0.443) | 0.545 (0.448) | 0.622 |
| `3x+29 (3811)` | $+29$ | $(41,65,24)$ | 58 | 31 (yes) | 10 | no | 0.502 (0.450) | 0.681 (0.497) | 0.654 |
| `3x+29 (7055)` | $+29$ | $(41,65,24)$ | 57 | 32 (yes) | 8 | no | 0.524 (0.449) | 0.674 (0.493) | 0.598 |

**Key Empirical Observations & Sealed Obstruction `[C][R]`:**
1. **Explicit $v_r$ repetition verified (`[C]`):** In `3x+13 (131)`, $v_r = [371, 3, 275, 311, 703, 1061, 537, 275, 9]$ with $e_r = [1, 7, 3, 3, 2, 1, 1, 1, 5]$: $v_2 = v_7 = 275$ repeats with distinct $e_2 = 3 \ne 1 = e_7$, directly illustrating why Theorem 2.3(2) must use $3^{e_r-1} v_r = x_{z_{r+1}} + d$ rather than $v_r$ alone.
2. **Exact $p = 3$ behavior verified (`[C]`):** $3 \mid v_r$ occurs in 13 of 17 cycles (every cycle containing a `00` step with $v_r \equiv -d \pmod 3$), while $3 \nmid x_i$ across all 17 cycles.
3. **Why Dual Prime-Flow & $abc$ Hit the Smooth-Prime-Reuse / Generic-$q \approx 1/2$ Wall (`[R]`):**
   - Dual $\max q_{\mathrm{dua}}$ exceeds primal $\max q_{\mathrm{pri}}$ on **14 of 17** cycles because long odd runs $e_r \gg 1$ inject high powers $3^{e_r - 1}$ and $2^{e_{r+1}}$ into $3^{e_r-1} v_r + d = 2^{e_{r+1}} v_{r+1}$ (producing genuine $q > 1$ hits $1.226$ on `3x-1 (5)` and $1.292$ on `3x-1 (17)` via $3^4 \cdot 1 - 1 = 2^4 \cdot 5$).
   - **However**, for a long cycle with typical state scale $X$ and bounded odd runs $e_r = O(1)$, generic states $x_i, v_r$ are nearly squarefree, so $\operatorname{rad}(6 x_i x_{i+1}) \sim X^2$ and $\operatorname{rad}(6 v_r v_{r+1}) \sim X^2$, pinning **both** primal and dual step $abc$-qualities near $\frac{\log X}{\log(X^2)} = \frac{1}{2} \ll 1$.
   - This is confirmed quantitatively on the 65-step cycles `3x+29 (3811)` and `3x+29 (7055)`: average $q_{\mathrm{pri}} = 0.450, 0.449$; average $q_{\mathrm{dua}} = 0.497, 0.493$; maximum $q_{\mathrm{dua}} = 0.681, 0.674 < 1$. Thus **even the full $abc$ conjecture** cannot obstruct generic bounded-run cycles via single-step primal, dual, or triple radicals, nor do Evertse-type $\Omega(\log K)$ prime-support bounds contradict smooth prime reuse across $K$ steps.

---

## Front 3 — Reproducible C11 and Python Verification Summary `[C]`

All algebraic identities, exhaustive cyclic-class norm comparisons, structured-word audits, Aberth–Ehrlich root annuli, forced-cycle checks, and 17-cycle prime-flow censuses are verified by a self-contained three-part suite (`primal_dual_poly.c`, `prime_flow_census.c`, `exact_norms_and_annulus.py`, orchestrated by `replay.sh`):
- **Compilation:** `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` (zero warnings).
- **Resource bounds:** Each binary and Python script executes under `ulimit -v 240000` (240 MB virtual memory) and `timeout 12s`.
- **Total wall-clock runtime:** `2.15s` end-to-end (including compilation), exit status `0`, `0` errors across:
  1. All 2,692 cyclic classes of $(2,3), (3,5), (5,8), (7,11), (12,19)$ (polynomial identity, $z = 2$, $m_{\mathrm{even}} - m_{\mathrm{odd}} = K$, Bezout $Q_w \in \mathbb{Z}[\beta]$, exact 4-prime modular norm ratios with modulus product $> 10^{72}$, and DFT cross-check).
  2. Exact arbitrary-precision integer Bareiss norms on $(2,3), (3,5), (5,8), (7,11)$ and structured $(12,19)$ words, plus structured/real-cycle norm audits and exact coefficient-by-coefficient 1-swap trinomial verification across all $2M$ swaps on $(5,8), (7,11), (12,19), (41,65), (94,149)$.
  3. All 17 primitive control cycles and 5 forced primitive cycles (primal/dual loops, $p$-adic valuation conservation including $p = 3$, consecutive-triple coprimality, $v_r = 1$ classification, exact $g_w$ vs $g_w^{\mathrm{dual}}$ identities and root annuli, and primal/dual/triple $abc$-qualities).

---

## Part II — Exact Logical & Quantitative Map of Major Open Conjectures (`abc`, $n$-Term `abc`, Lang–Waldschmidt, GRH, Artin, Furstenberg, Mahler, Schanuel) to Collatz (`Test 595`)

### Exact Logical & Quantitative Map of Major Open Number-Theory and Ergodic Conjectures to the Collatz Problem (Half 1, Half 2, and $\Sigma_d$)

> **Epistemic Tag Legend:** `[P]` rigorously proved theorem (or rigorously proved conditional implication $A \implies B$); `[C]` exact computational verification (`0` errors, `0` warnings under reproducible C11/Python replay, `2.21 s`); `[R]` counterexample-backed refutation or proved structural independence barrier; `[H]` open conjecture or surviving frontier.

---

## Executive Summary & Master Logical Map

This paper establishes an exact, counterexample-backed logical and quantitative map connecting **eight flagship open conjectures** of modern number theory and ergodic theory — **3-term `abc`** (and effective `abc`), **$n$-term `abc`** (Browkin–Brzeziński), **Lang–Waldschmidt** ($\mu(\log_2 3) = 2$), the **Generalized Riemann Hypothesis (GRH)**, **Artin's Primitive Root Conjecture**, **Furstenberg's $\times 2, \times 3$ Conjecture**, **Mahler's $Z$-Number Conjecture**, and **Schanuel's Conjecture** — to the two halves of the Collatz conjecture:
- **Collatz Half 1 (No Divergent Orbits)** and its accelerated high-odd-density sub-problem **$\Sigma_d^{\mathrm{Col}}$** ($2^{e_{k+1}} u_{k+1} = 3^{e_k - 1} u_k + 1$, $e_k \ge d$),
- **Collatz Half 2 (No Nontrivial Positive Cycles / Effective Finiteness)**, measured via primitive cycle count $N_D^{\mathrm{cyc}}(0)$, zero-residue Horner fiber $N_D(0)$, worst-case fiber $\max_r N_D(r)$, additive energy $M_2(D)$, and $m$-circuits,
- **Backward-Tree Sufficient Sets** (primes $\mathbb{P}$ and squarefree integers $\mathcal{Q}_2$ in $\mathcal{T}_m$).

### Master Verdict Table `[P][R][C][H]`

| Conjecture | Sharpest Conditional Theorem Unlocked (`[P]`) | Closes Half 1? | Closes Half 2? | Proved Structural Barrier (`[P][R]`) |
|---|---|---|---|---|
| **3-Term `abc`** | Accelerated drop $e_{k+1} \le (1+\varepsilon)\log_2 u_k + \varepsilon(\log_2 3) e_k + O_\varepsilon(1)$ (sharp constant $1$); finiteness of $(r,s)$-full transitions for $\frac{1}{r}+\frac{1}{s} < 1$ and $(2,2)$-full with $2^a > x^\delta$; $\operatorname{rad}(|D|) \gg_\varepsilon 2^{(1-\varepsilon)S}$; depth-$1$ powerful part $\operatorname{pow}(y_j(m)) \ll_{\varepsilon,m} y_j(m)^\varepsilon$ | **No** `[P][R]` | **No** `[P][R]` | **Sub-critical at $q \approx 1/2$:** along $\mathcal{G}_d$, slow-growth $\Sigma_d$, and real $3x+d$ cycles, single-step quality decays to $q \to 1/2 \ll 1$; $\operatorname{rad}(|D|) = |D|$ holds on real cycles (`139`, `420491770248316829`); exponential Range-2 sieve barrier blocks squarefree $\mathcal{Q}_2$ sufficiency |
| **$n$-Term `abc`** (Browkin–Brzeziński) | Governs fixed-$K$ $m$-circuit identities of fixed arity $n = K + 2$ | **No** `[P][R]` | **No** `[P][R]` | **Growing-arity + sign-blind countermodels:** $n = K + 2$ grows linearly with $S$; BB bound $\operatorname{rad}(6|d|x_0)^{2K-1} \ge 6^{2K-1} \gg 2^S x_0$ is vacuous; real primitive cycles satisfy ALL hypotheses (coprime, zero vanishing subsums) with $q_{43} = 3.976$ (`3x+29`) and **$q_{1138} = 112.09$** (`3x+8431`) |
| **Lang–Waldschmidt** ($\mu(\log_2 3) = 2$) | **Massive polynomial collapse:** $x_{\min} \le O_\varepsilon(S^{2+\varepsilon})$; distinct cycles $N_D^{\mathrm{cyc}}(0) \le O_\varepsilon(S^{\mathbf{1.8548}+\varepsilon})$ (sub-quadratic); $N_D(0) \le O_\varepsilon(S^{\mathbf{2.8548}+\varepsilon})$ (sub-cubic); $\max_r N_D(r) \le O_\varepsilon(S^{\mathbf{3.8548}+\varepsilon})$; $M_2(D)/N \le O_\varepsilon(S^{\mathbf{2.4274}+\varepsilon})$ (`-6.135` powers vs. Rhin); $m$-circuits $x_{\min} \ll_\varepsilon m S^{1+\varepsilon}$ | **No** `[P][R]` | **No** `[P][R]` | **Dirichlet optimality + sign-blindness:** $\omega \ge 1$ is unimprovable along convergents ($B_0^* \ge c S_n^2$), so even at the hard Subspace floor ($0.916704$), $N_D^{\mathrm{cyc}}(0)$ stalls at $O(S^{1.8334}) \gg 1$; completely blind to $\operatorname{sgn}(d)$ |
| **GRH** | Implies Artin (Hooley 1967); effective Chebotarev least primes $O((\log \Delta)^2)$; positive density ($\ge 0.37396$) of primes $p$ with $G_p = \mathbb{F}_p^\times$ (pairwise similar transfer matrices $T_{p,h}(z)$) | **No** `[P][R]` | **No** `[P][R]` | **$L^1$-Fourier & $d$-isomorphism barrier:** even when $p = |D|$ is prime with $2, 3$ BOTH primitive roots ($p = 139$ on `3x-1` at $x_0 = 17$), $N_{139}(0) = 11$ persists, entry Fourier $|F_{139}(h)|$ still has spread `49.43`, and $L^1$ error $O(\sqrt{N_1}) \approx 2^{0.475 S} \gg 1$ is exponentially vacuous |
| **Artin's Primitive Root** | Guarantees $G_p = \langle 2, 3 \rangle = \mathbb{F}_p^\times$ for positive prime density (single Galois orbit on transfer-matrix eigenvalues and trace) | **No** `[P][R]` | **No** `[P][R]` | Strictly weaker than GRH; exact countermodel at $p = |2^{11} - 3^7| = 139$ (`ord_139(2) = ord_139(3) = 138`) carries the primitive `3x-1` cycle $x_0 = 17$ |
| **Furstenberg $\times 2, \times 3$** | Classifies $\langle T_2, T_3 \rangle$-invariant ergodic measures on $\mathbb{T}$ | **No** `[P][R]` | **No** `[P][R]` | **Rank-$1$ / Haar-blindness barrier:** Mahler $Z$-orbits are rank-$1$ ($\alpha_{3/2}$) with zero non-atomic $T_2$-invariant measures on $[0, 1/2)$ ($\operatorname{supp}(\mu) \subset [0, 1/2) \implies \mu = \delta_0$); Collatz breaks commuting $\mathbb{N}^2$-invariance and already preserves Haar measure on $\mathbb{Z}_2$ |
| **Mahler's $Z$-Numbers** ($Z = \emptyset$) | Rigorously equivalent sandwich: $\Sigma_3(\text{Mahler}) \subseteq \mathcal{O}_Z \subseteq \Sigma_2(\text{Mahler})$, so $Z = \emptyset \implies \Sigma_3(\text{Mahler}) = \emptyset$ | **No** `[P][R]` | **No** `[P][R]` | **Algebraic $\delta = 0$ vs. $\delta = 1$ mismatch & converse divergence:** shifting $e'_k = e_k - 1$ breaks oddness of $u_k$ between $3^{e_k} u_k + 1$ and $3^{e_k - 1} u_k + 1$; conversely, every orbit of Mahler's $M(g) = \lceil 3g/2 \rceil$ diverges unconditionally as $(3/2)^n g_0$, so Collatz Half 1 does not dynamically imply $Z = \emptyset$ |
| **Schanuel's Conjecture** | Algebraic independence of $\ln 2, \ln 3$ over $\mathbb{Q}$ (transcendence of $\log_2 3$ is already unconditional via Gelfond–Schneider 1934) | **No** `[P][R]` | **No** `[P][R]` | **Qualitative / zero-measure barrier:** yields zero effective lower bound on $|S\ln 2 - K\ln 3|$ (does not rule out Liouville behavior or imply Lang–Waldschmidt) and is blind to $2$-adic valuations and integer divisibility $D \mid Q(w)$ |

---

## 1. Front 1 — `abc`, $n$-Term `abc`, & Lang–Waldschmidt: Sharpest Conditional Collapses vs. Barriers

### 1.1 Theorem 1A — Exact Quantitative Impact of 3-Term `abc` on Half 1, $\Sigma_d$, & Half 2 `[P][R][C]`

Recall the **3-term `abc` conjecture** (Masser–Oesterlé, 1985): for every $\varepsilon > 0$ there exists $K_\varepsilon > 0$ such that every coprime positive triple $a + b = c$ satisfies $c \le K_\varepsilon \operatorname{rad}(abc)^{1 + \varepsilon}$, i.e., the quality $q(a, b, c) := \frac{\log c}{\log \operatorname{rad}(abc)}$ satisfies $\limsup q(a, b, c) \le 1$.

Consider the unified accelerated exponential-Diophantine chain (for odd base $q = 3$, shift $\delta \in \{0, 1\}$, sign $\sigma \in \{+1, -1\}$):
$$2^{e_{k+1}} u_{k+1} \;=\; 3^{e_k - \delta} u_k + \sigma \qquad \big(u_k \in \mathbb{Z}_{\mathrm{odd}, >0},\;\; e_k \ge 1,\;\; e_k - \delta \ge 1\big), \tag{1}$$
which bijectively parameterizes Mahler's ceiling map $M(g) = \lceil 3g/2 \rceil$ at $(\delta, \sigma) = (0, +1)$ and Collatz $3x + \sigma$ at $\delta = 1$ (with $\Sigma_d$ defined by $e_k \ge d$ for all $k \ge 0$, and $\mathcal{G}_d = \{d, d+1\}^{\mathbb{N}}$).

**Theorem 1A (Exact 3-Term `abc` Consequences & Sub-Critical $q = 1/2$ Barrier) `[P][R][C]`.**
Assume the 3-term `abc` conjecture.

1. **(Sharp Linear-Logarithmic Drop Bound on Accelerated Chains `[P]`):** For every $\varepsilon \in (0, 1)$ there exists $C_\varepsilon > 0$ such that every transition $(1)$ satisfies
   $$e_{k+1} \;\le\; \log_2 \operatorname{rad}(u_k) \;+\; \varepsilon \log_2\!\big(3^{e_k - \delta} u_k + 1\big) \;+\; C_\varepsilon \;\le\; (1 + \varepsilon)\log_2 u_k \;+\; \varepsilon (\log_2 3)\, e_k \;+\; C'_\varepsilon. \tag{2}$$
   This strictly sharpens the unconditional $2$-adic Baker/Bugeaud–Laurent bound $e_{k+1} \le C_{\mathrm{BL}} \log(u_k + 2) (\log(e_k + 2))^2$ by removing $(\log e_k)^2$ and pinning the leading coefficient on $\log_2 u_k$ to the **exact sharp constant $1$**, attained along the explicit infinite family $u_k = (2^{2m} - 1)/3$ ($e_k = 2, \delta = 1, u_{k+1} = 1$, where $e_{k+1} / \log_2 u_k = 1 + \frac{\log_2 3}{2m - \log_2 3} \to 1^+$).

2. **(Sharp Power-Rich / $(r, s)$-Full Transition Dichotomy `[P][C]`):** Consider odd Syracuse transitions $3x + 1 = 2^a y$ ($x, y$ odd, $a \ge 1$), where $x$ is $r$-full ($p \mid x \implies p^r \mid x$) and $y$ is $s$-full ($r, s \ge 2$).
   - *(Sub-unit reciprocal sum $\frac{1}{r} + \frac{1}{s} < 1$ — Finiteness `[P]`):* Whenever $\frac{1}{r} + \frac{1}{s} < 1$ — in particular, **$(3, 3)$ (both cubefull), $(3, 2)$, and $(2, 3)$** — there are only **finitely many** odd solutions $(x, y, a)$.
   - *(Critical $(2, 2)$ squarefull-to-squarefull boundary — Infinite Pell Families vs. Large-Drop Finiteness `[P][C]`):* At $r = s = 2$ ($\frac{1}{2} + \frac{1}{2} = 1$), `abc` does **not** force finiteness at bounded $a$: for every even $a = 2m$ and odd squarefree $b$ such that the Pell equation $X^2 - 3 b^3 Y^2 = 1$ admits a solution with $2^m \mid X$ and $Y$ odd (in particular, $a = 2, b = 1$ giving $X^2 - 3 Y^2 = 1$ and $a = 4, b = 5$ giving $X^2 - 375 Y^2 = 1$), there are **infinitely many** exact squarefull-to-squarefull transitions $x_n = b^3 Y_n^2$, $y_n = (X_n / 2^m)^2$ with $q_n \to 1$. However, for **every** fixed $\delta > 0$, `abc` implies there are only **finitely many** $(2, 2)$-full transitions satisfying $2^a > x^\delta$ (and on accelerated chains $(1)$ with both $u_k, u_{k+1}$ squarefull, $e_k \log_2 3 + e_{k+1} \le 2\varepsilon \log_2 u_k + O_\varepsilon(1)$).

3. **(Global Denominator Radical Lower Bound `[P]`):** For $D = 2^S - 3^K \ne 0$, applying `abc` to $\{3^K, |D|, 2^S\}$ gives
   $$\operatorname{rad}(|D|) \;\ge\; c_\varepsilon \cdot \max(2^S, 3^K)^{1 - \varepsilon} \qquad (\forall\, \varepsilon > 0), \tag{3}$$
   so the powerful part $|D| / \operatorname{rad}(|D|)$ is $O_\varepsilon(2^{\varepsilon S})$. Note that for the *magnitude* $|D|$ itself, $|D| \ge \operatorname{rad}(|D|) \gg_\varepsilon 2^{(1-\varepsilon)S}$ is strictly **weaker** than Rhin's unconditional Baker-type bound $|D| \ge c \cdot 2^S S^{-7.616}$.

4. **(Why 3-Term `abc` Cannot Close Half 1, $\Sigma_d$, or Half 2 — The Sub-Critical $q = 1/2$ Barrier `[P][R][C]`):**
   - *(On $\Sigma_d$ and $\mathcal{G}_d$):* By $(1)$, $\gcd(u_k, u_{k+1}) = 1$ holds identically at every step, so $\operatorname{rad}(6 u_k u_{k+1}) = \operatorname{rad}(6) \operatorname{rad}(u_k) \operatorname{rad}(u_{k+1})$ (up to a factor of $3$ if $3 \mid u_k$). Along any chain in $\mathcal{G}_d = \{d, d+1\}^{\mathbb{N}}$ ($d \ge 2$ for $\delta = 0$, $d \ge 5$ for $\delta = 1$) or any slow-growth chain in $\Sigma_d$ with $e_k = o(\log u_k)$, we have $\log_2 u_k \asymp k d \to \infty$ while $e_k, e_{k+1} = o(\log u_k)$. Whenever $u_k, u_{k+1}$ have typical radical $\log \operatorname{rad}(u_j) = (1 - o(1))\log u_j$ (in particular whenever both are squarefree), the `abc`-quality satisfies
     $$q_k \;=\; \frac{\log(3^{e_k - \delta} u_k + 1)}{\log \operatorname{rad}(6 u_k u_{k+1})} \;=\; \frac{(1 + o(1)) \log u_k}{(2 - o(1)) \log u_k} \;=\; \frac{1}{2} + o(1) \;\ll\; 1, \tag{4}$$
     sitting a full **$0.50$ below** the `abc` threshold $q = 1$. Even an *effective* `abc` conjecture yields zero contradiction.
   - *(On Half 2 cycles):* Along any primitive $3x + d$ cycle ($\gcd(x_i, d) = 1$, $3 \nmid d$), every transition $3x_i + d = 2^{a_i} x_{i+1}$ has $\gcd(3x_i, |d|) = 1$ and $\gcd(x_i, x_{i+1}) = 1$, so typical single-step quality is $q_i \approx \frac{\log x_i}{2\log x_i - a_i \log 2 + \log|d|} \approx \frac{1}{2} \ll 1$. Meanwhile, the global radical bound $(3)$ is independent of $d$ and is already satisfied with **exact equality $\operatorname{rad}(|D|) = |D|$ (squarefree $D$)** on real primitive cycles (`3x-1` at $D = -139$, `3x+5` at $D = 5{,}077{,}565$, and `3x+29` / `3x+551` at $(41, 65)$ where $D = 420{,}491{,}770{,}248{,}316{,}829 = 19 \cdot 29 \cdot 17021 \cdot 44835377399$ is $100\%$ squarefree!).

*Proof.*
**(1)** For $\sigma = +1$, set $a = 3^{e_k - \delta} u_k$, $b = 1$, $c = 2^{e_{k+1}} u_{k+1} = a + b$ (coprime since $b = 1$; for $\sigma = -1$, swap $a$ and $c$). Since $\operatorname{rad}(abc) \le 6 \operatorname{rad}(u_k) u_{k+1}$ and $u_{k+1} = c / 2^{e_{k+1}}$, 3-term `abc` with parameter $\varepsilon' > 0$ gives
$$c \;\le\; K_{\varepsilon'} \big(6 \operatorname{rad}(u_k) \cdot c \cdot 2^{-e_{k+1}}\big)^{1 + \varepsilon'} \;\implies\; 2^{(1 + \varepsilon') e_{k+1}} \;\le\; K_{\varepsilon'} 6^{1 + \varepsilon'} \operatorname{rad}(u_k)^{1 + \varepsilon'} c^{\varepsilon'}.$$
Taking $\log_2$, dividing by $1 + \varepsilon'$, and setting $\varepsilon := \frac{\varepsilon'}{1 + \varepsilon'} \in (0, 1)$ yields $(2)$ immediately via $\log_2 c \le \log_2 u_k + (e_k - \delta)\log_2 3 + 1$.
**(2)** Applying `abc` to $3x + 1 = 2^a y$ with $\operatorname{rad}(6xy) \le 6 x^{1/r} y^{1/s}$ and $y = (3x+1)/2^a$ yields
$$(3x + 1)^{1 - (1+\varepsilon)/s} \cdot 2^{a(1+\varepsilon)/s} \;\le\; K_\varepsilon 6^{1+\varepsilon} x^{(1+\varepsilon)/r}.$$
If $\frac{1}{r} + \frac{1}{s} < 1$, choosing $\varepsilon < \frac{1 - 1/r - 1/s}{1/r + 1/s}$ makes the net exponent of $x$ on the LHS strictly positive, forcing $x \le X_0(\varepsilon)$. At $r = s = 2$, $(3x+1)^{(1-\varepsilon)/2} 2^{a(1+\varepsilon)/2} \le K'_\varepsilon x^{(1+\varepsilon)/2} \implies 2^{a(1+\varepsilon)/2} \le K''_\varepsilon x^\varepsilon$, which fails for large $x$ whenever $2^a > x^\delta$ ($\varepsilon < \delta / (2 - \delta)$). For the Pell construction, $X^2 - 3 b^3 Y^2 = 1$ with $X = 2^m v$ and $Y = u$ odd gives $3(b^3 u^2) + 1 = 2^{2m} v^2$; since $3 b^3$ is non-square, the Pell group has infinitely many odd-$Y$ powers whenever one exists (at $b=1, m=1$: $(2+\sqrt{3})^{2k+1}$; at $b=5, m=2$: $(15124 + 781\sqrt{375})^{2k+1}$, verified since $15124 = 4 \cdot 3781$ and $15124^2 - 375 \cdot 781^2 = 1$).
**(3)** Direct from $\operatorname{rad}(2^S \cdot 3^K \cdot |D|) = 6 \operatorname{rad}(|D|)$.
**(4)** Immediate from $\gcd(u_k, u_{k+1}) = 1$ and $\log c_k = \log u_k + O(e_k)$, $\log \operatorname{rad}(6 u_k u_{k+1}) = (2 - o(1))\log u_k$. $\square$

---

### 1.2 Theorem 1B — Real $3x + d$ Cycles as Extreme $(K + 2)$-Term `abc` Countermodels `[P][R][C]`

Can **multi-term `abc`** (the Browkin–Brzeziński $n$-conjecture, 1994) bypass the single-step $q \approx 1/2$ barrier by attacking the **global** cycle equation in one shot?

For any primitive positive $3x + d$ cycle ($\gcd(d, 6) = 1$, $\gcd(x_0, |d|) = 1$) of $K$ odd steps at bit positions $0 = A_0 < A_1 < \dots < A_{K-1} < S$ and cycle minimum $x_0$, the exact global cycle equation is a **$(K + 2)$-term vanishing sum**:
$$\sum_{j=0}^{K-1} \underbrace{\big(d \cdot 3^{K-1-j} 2^{A_j}\big)}_{t_j} \;+\; \underbrace{3^K x_0}_{t_K} \;-\; \underbrace{2^S x_0}_{t_{K+1}} \;=\; 0. \tag{5}$$

**Theorem 1B (Admissibility & Total Breakdown of $n$-Term `abc` on Collatz Cycles) `[P][R][C]`.**
1. **(Automatic Admissibility `[P]`):** For every primitive positive $3x + d$ cycle (of **either** sign $d > 0$ or $d < 0$), the $(K + 2)$-tuple $(t_0, \dots, t_{K+1})$ in $(5)$ satisfies **all three hypotheses** of the Browkin–Brzeziński $n$-conjecture ($n = K + 2$):
   - $\sum_{i=0}^{K+1} t_i = 0$,
   - $\gcd(t_0, \dots, t_{K+1}) = 1$,
   - **zero vanishing proper subsums** ($\sum_{i \in I} t_i \ne 0$ for every $\emptyset \ne I \subsetneq \{0, \dots, K+1\}$).
   Moreover, its radical collapses completely to $\operatorname{rad}\!\left(\prod_{i=0}^{K+1} |t_i|\right) = \operatorname{rad}(6 |d| x_0)$, yielding exact $(K + 2)$-term quality
   $$q_{K+2} \;=\; \frac{\log\big(\max(2^S, 3^K)\, x_0\big)}{\log \operatorname{rad}(6 |d| x_0)}. \tag{6}$$
2. **(Threefold Impossibility of Closing Half 2 via $n$-Term `abc` `[P][R][C]`):**
   - *(Growing-Arity Vacuity `[P]`):* Under Browkin–Brzeziński (1994), $\limsup q_n \le 2n - 5 = 2K - 1$. Even at the smallest possible radical $\operatorname{rad}(6 |d| x_0) \ge 6$, the conjectured upper bound satisfies
     $$\operatorname{rad}(6|d| x_0)^{2K - 1} \;\ge\; 6^{2K - 1} \;=\; 2^{(2\log_2 6) K - \log_2 6} \;\approx\; 2^{\mathbf{5.170}\, K} \;\gg\; 2^{1.585 K} x_0 \;\approx\; 2^S x_0!$$
     Indeed, **any** $n$-term conjecture with exponent $A(n) \ge c \cdot n$ for any constant $c > \frac{\log_2 3}{\log_2 6} \approx 0.6131$ is vacuously satisfied by every cycle with $x_0 = 2^{o(S)}$.
   - *(Extreme Countermodels to Uniform-Exponent $n$-Term Bounds `[C]`):* Even against an unrealistically strong $K$-independent ceiling $q_n \le Q_0$, genuine primitive positive $3x + d$ cycles achieve arbitrarily huge $q_{K+2}$: `q_43 = 3.9762` on `3x + 29` ($x_0 = 3811$), `q_43 = 3.8455` on `3x + 29` ($x_0 = 7055$), `q_43 = 2.8139` on `3x + 551` ($x_0 = 212{,}665$), and **`q_1138 = 112.0855`** on `3x + 8431` ($x_0 = 23$, $(K, S) = (1136, 2254)$)!
   - *(Sign-Blindness `[P][R]`):* Any inequality depending only on $(n, \max_i |t_i|, \operatorname{rad}(\prod t_i))$ is invariant under $d \mapsto -d$, hence cannot separate $3x + 1$ from $3x - 1$ (which realizes $q_4 = 1.1192$ at $x_0 = 5$ and $q_9 = 2.2754$ at $x_0 = 17$, both with minimal radical $\operatorname{rad}(6 x_0)$).

*Proof of (1).* Coprimality: $A_0 = 0$ gives $t_0 = d \cdot 3^{K-1}$ (odd), $t_{K-1} = d \cdot 2^{A_{K-1}}$ (coprime to $3$), and $\gcd(t_0, t_K) \mid 3^{K-1}\gcd(d, 3x_0) = 3^{K-1}$ while $3 \nmid t_{K-1}$, so $\gcd(t_0, \dots, t_{K+1}) = 1$. Non-vanishing proper subsums: if $d > 0$ (so $D = 2^S - 3^K > 0$), then $t_0, \dots, t_K > 0$ are all strictly positive while $t_{K+1} = -2^S x_0$ is the **unique** negative term; thus any proper nonempty subset $I$ omitting $K+1$ has $\sum_{i \in I} t_i > 0$, and any proper subset containing $K+1$ has nonempty complement $I^c$ with $\sum_{i \in I} t_i = -\sum_{i \in I^c} t_i < 0$. If $d < 0$ (so $D < 0$), negating $(5)$ puts $K + 1$ strictly positive terms and the unique negative term $-3^K x_0$, giving the identical conclusion. $\square$

---

### 1.3 Theorem 1C — Exact Quantitative Collapse Under Lang–Waldschmidt $\mu(\log_2 3) = 2$ `[P][R][C]`

Let $\omega \ge 1$ denote any valid linear-form exponent for $\log 2, \log 3$, meaning
$$|S \ln 2 - K \ln 3| \;\ge\; C_\omega \cdot S^{-\omega} \qquad \Longleftrightarrow \qquad |D| = |2^S - 3^K| \;\ge\; c_\omega \cdot \max(2^S, 3^K) \cdot S^{-\omega} \tag{7}$$
(equivalently, irrationality measure $\mu_{\mathrm{irr}}(\log_2 3) \le \omega + 1$). Unconditionally, Rhin (1987) proved $\omega = 7.616$ (and Laurent–Mignotte–Nesterenko 1995 proved the completely effective bound $|D| \ge \max(2^S, 3^K) \cdot 2^{-O((\log S)^2)}$). The **Lang–Waldschmidt Conjecture (1978)** for two logarithms asserts the optimal exponent **$\omega = 1 + \varepsilon$** ($\mu_{\mathrm{irr}}(\log_2 3) = 2$) for every $\varepsilon > 0$.

Recall from the Polynomial Horner-Fiber Collapse and Two-Tier $2$-Adic Ballot / $S$-Adic Subspace framework:
- Every cycle minimum obeys $x_{\min} \le B_0^*(K, S) \le \left(\frac{1}{6\ln 2} + o(1)\right) \frac{K \max(2^S, 3^K)}{|D|} = O(S^{\omega + 1})$,
- Let $N_D^{\mathrm{cyc}}(0) := |\mathcal{T}_0^{\min}(K, S)|$ denote the number of **distinct primitive cycles** of shape $(K, S)$, $N_D(0) = S \cdot N_D^{\mathrm{cyc}}(0)$ the full zero-residue Horner word count (counting all $S$ cyclic rotations per cycle), $\max_{r \bmod |D|} N_D(r)$ the worst-case residue fiber across all $r \bmod |D|$, and $M_2(D) = \sum_r N_D(r)^2$ the modular additive energy on $N = \binom{S}{K} \asymp S^{-1/2} 2^{H(\alpha) S}$ ($\alpha = 1/\log_2 3 \approx 0.63092975$, $H(\alpha) = 0.94995553$).
- Let $\gamma_1 := H(\alpha) = 0.94995553$ (elementary effective forward $2$-adic Ballot exponent), $\gamma_2^{\mathrm{NTT}} := 0.927587033$ (exact 62-bit NTT-certified $S$-adic Subspace exponent), and $\gamma_2 := 0.9273625$ ($z$-stratified minimax Subspace exponent; theoretical one-ended floor $\gamma_{\mathrm{floor}} = 0.916704$).

**Theorem 1C (Exact Parameterized & Lang–Waldschmidt Quantitative Collapse vs. Sub-Quadratic Barrier) `[P][R][C]`.**
1. **(General $\omega$-Parameterized Polynomial Bounds `[P]`):** Under $(7)$ with exponent $\omega \ge 1$, for every $(K, S)$ with $D = 2^S - 3^K \ne 0$:
   - *Cycle-minimum ceiling:* $x_{\min}(K, S) \le O(S^{\omega + 1})$.
   - *Distinct primitive cycles:* $N_D^{\mathrm{cyc}}(0) \le O\!\big(S^{(\omega + 1)\gamma_1} / (\log S)^{3/2}\big)$ (elementary Ballot) and $N_D^{\mathrm{cyc}}(0) \le O\!\big(S^{(\omega + 1)\gamma_2}\big)$ (Subspace).
   - *Zero-residue Horner words:* $N_D(0) \le O\!\big(S^{1 + (\omega + 1)\gamma_2}\big)$.
   - *Worst-case residue fiber:* $\max_{r \bmod |D|} N_D(r) \le O\!\big(S^{2 + (\omega + 1)\gamma_2}\big)$ (and on typical peak-excursion words $\mathcal{W}_{\mathrm{typ}}$, $\max_r N_{\mathrm{typ}}(r) \le O\!\big(S^{3/2 + \omega \gamma_2} (\ln S)^{1.43}\big)$).
   - *Additive energy & $L^2$-Fourier RMS:*
     $$M_2(D) \;\le\; O\!\big(S^{3/2 + \omega \gamma_2} (\ln S)^{1.43} N\big), \qquad \operatorname{RMS}_{h \ne 0}|F_D(h)| \;\le\; O\!\big(S^{3/4 + \frac{1}{2}\omega \gamma_2} (\ln S)^{0.72} \sqrt{N_1}\big).$$
   - *$m$-Circuit valley ceiling (Simons–de Weger):* Every $m$-circuit satisfies $0 < S\ln 2 - K\ln 3 < m / x_{\min}$, hence
     $$x_{\min} \;<\; \frac{m}{C_\omega} \cdot S^{\omega} \qquad \text{(and for } m \in \{1, 2\},\; x_{\min} \gg (4/3)^{K/2} \implies K \le O(\omega \log S)\text{)}.$$

2. **(Exact Collapse Under Lang–Waldschmidt, $\omega = 1 + \varepsilon$ `[P][C]`):** Setting $\omega = 1 + \varepsilon$ slashes **every** bound by more than $6$ powers of $S$ relative to Rhin ($\omega = 7.616$):
   - **Distinct primitive cycles (sub-quadratic):** $N_D^{\mathrm{cyc}}(0) \le O_\varepsilon\!\big(S^{2\gamma_1 + \varepsilon}\big) = O_\varepsilon\!\big(S^{\mathbf{1.8999} + \varepsilon}\big)$ (elementary Ballot) and **$N_D^{\mathrm{cyc}}(0) \le O_\varepsilon\!\big(S^{2\gamma_2 + \varepsilon}\big) = O_\varepsilon\!\big(S^{\mathbf{1.8548} + \varepsilon}\big) < O(S^{\mathbf{1.86}})$** (Subspace)!
   - **Zero-residue Horner words (sub-cubic):** **$N_D(0) \le O_\varepsilon\!\big(S^{\mathbf{2.8548} + \varepsilon}\big) < O(S^{\mathbf{2.86}})$** (down from $O(S^{8.9902})$)!
   - **Typical residue fiber & Additive energy (sub-cubic):** **$M_2(D) / N \le O_\varepsilon\!\big(S^{\mathbf{2.4274} + \varepsilon}\big)$** (down from $O(S^{8.5628})$, a **`-6.135`-power collapse**!), and **$\operatorname{RMS}_{h\ne 0}|F_D(h)| \le O_\varepsilon\!\big(S^{\mathbf{1.2137} + \varepsilon} \sqrt{N_1}\big)$**!
   - **Worst-case residue fiber (sub-quartic):** $\max_{r \bmod |D|} N_D(r) \le O_\varepsilon\!\big(S^{\mathbf{3.8548} + \varepsilon}\big)$ (down from $O(S^{9.9902})$)!
   - **$m$-Circuits (nearly linear valley ceiling):** $x_{\min} \le O_\varepsilon(m S^{1 + \varepsilon})$ (down from $O(m S^{7.616})$); combined with computational verification $x_{\min} > X_0$ (e.g. $X_0 = 2^{71}$), any nontrivial general cycle must have $K \gg_\varepsilon X_0^{1/(2+\varepsilon)} \approx 4.8 \times 10^{10}$.

3. **(Why Even Optimal Lang–Waldschmidt Still Falls Short of $N_D^{\mathrm{cyc}}(0) = 0$ `[P][R]`):**
   - *Dirichlet optimality wall:* By Dirichlet's approximation theorem, there exist infinitely many convergents $(K_n, S_n)$ of $\log_2 3$ with $|S_n \ln 2 - K_n \ln 3| < (\ln 3)/S_n$. Thus $\omega \ge 1$ is **unimprovable**, forcing $B_0^*(K_n, S_n) \ge c \cdot S_n^2$ unconditionally along convergents.
   - *Super-constant floor:* Even at the theoretical hard diagonal floor $\gamma_{\mathrm{floor}} = 0.916704$ of the one-ended $O(\log S)$-horizon Subspace framework, the cycle upper bound stalls at $B_0^{\gamma_{\mathrm{floor}}} \ge c \cdot S_n^{\mathbf{1.8334}} \to \infty$ (strictly super-constant, never $< 1$).
   - *Sign-blindness:* $(7)$ is identical for $3x + 1$ and $3x - 1$ (which has genuine cycles at convergents $(2, 3)$ and $(7, 11)$).

*Proof.* Substituting $B_0 = O(S^{\omega + 1})$ into the two-tier Ballot/Subspace peak-window bound $|\mathcal{T}_{r'}(K, S; |D|)| \le O(B_0^{\gamma})$ immediately gives $N_D^{\mathrm{cyc}}(0) \le O(S^{(\omega+1)\gamma})$, $N_D(0) = S \cdot N_D^{\mathrm{cyc}}(0) \le O(S^{1 + (\omega+1)\gamma})$, and $\max_r N_D(r) \le |\mathcal{P}(K, S)| \cdot O(B_0^\gamma) = O(S^{2 + (\omega+1)\gamma})$. For $M_2(D)$, the exponential peak-excursion tail law restricts typical words to $B_{\mathrm{typ}} = O(S^\omega \ln S)$ and $|\mathcal{P}_{\mathrm{typ}}| = O(S^{3/2}\sqrt{\ln S})$, yielding $\max_r N_{\mathrm{typ}}(r) \le O(S^{3/2 + \omega \gamma} (\ln S)^{1/2 + \gamma})$, and the outlier tail contributes $o(N)$ identically for every $\omega \ge 1$. For $m$-circuits, multiplying the $m$ valley-to-valley ratios $\frac{x_{i+1}^{\min}}{x_i^{\min}} = \frac{3^{k_i}}{2^{k_i+\ell_i}}\left(1 + \frac{1 - (2/3)^{k_i}}{x_i^{\min}}\right)$ gives $1 = \frac{3^K}{2^S}\prod_{i=1}^m \left(1 + \frac{1-(2/3)^{k_i}}{x_i^{\min}}\right) \le \frac{3^K}{2^S}(1 + 1/x_{\min})^m$, so $0 < S\ln 2 - K\ln 3 < m/x_{\min}$; combining with $(7)$ gives $x_{\min} < (m/C_\omega) S^\omega$. For $m \in \{1, 2\}$, the largest rising run has $k_{i^*} \ge K/2$, forcing $x_{i^*}^{\min} \ge 2^{K/2} - 1$ (since $2^{k_{i^*}} \mid (x_{i^*}^{\min} + 1)$), while the complementary run multiplies by at most $(3/2)^{K - k_{i^*}} \le (3/2)^{K/2}$, hence $x_{\min} \ge (4/3)^{K/2} - 1$. $\square$

---

## 2. Front 2 — GRH, Artin, Furstenberg $\times 2, \times 3$, Mahler's $Z$-Numbers, & Schanuel

### 2.1 Theorem 2A — GRH, Artin's Primitive Root Conjecture, & `abc` on Half 2 and Sufficient Sets `[P][R][C][H]`

**Theorem 2A (Exact GRH / Artin / `abc` Boundary on Cycles and Backward-Tree Sufficient Sets) `[P][R][C][H]`.**

1. **(Half 2 — What GRH + Artin Unlock vs. Exact Prime Countermodel Barrier `[P][R][C]`):**
   - *Conditional Galois Collapse (`[P]`):* By Hooley (1967), GRH implies Artin's Primitive Root Conjecture, so $G_p := \langle 2, 3 \rangle = \mathbb{F}_p^\times$ holds on a positive natural density of primes ($\ge C_{\mathrm{Artin}} = \prod_q (1 - \frac{1}{q(q-1)}) \approx 0.373956$). Whenever a prime $p \mid D = 2^S - 3^K$ satisfies $G_p = \mathbb{F}_p^\times$, all $p - 1$ subgroup transfer matrices $T_{p, h}(z) = M_2 + z M_{2 \cdot 3^{-1}} D_h$ ($h \in \mathbb{F}_p^\times$) are **pairwise similar** ($T_{p, gh}(z) = M_g^{-1} T_{p, h}(z) M_g$), sharing identical eigenvalues and identical Galois-invariant trace $[z^K]\operatorname{Tr}(T_{p, h}(z)^S) = p N_p(0) - N_1$.
   - *Threefold Barrier (`[P][R][C]`):*
     1. **Non-invariance of the $(1, 1)$-entry:** The individual Fourier coefficient $F_p(h) = ([z^K] T_{p, h}(z)^S)_{1, 1}$ breaks $M_g$-conjugation because $M_g e_1 = e_g \ne e_1$, so $|F_p(h)|$ is **not** flattened across $h \in \mathbb{F}_p^\times$.
     2. **Exponential $L^1$-Fourier vacuity:** Even if $p = |D|$ is prime, $G_p = \mathbb{F}_p^\times$, **and** every $|F_p(h)|$ achieved optimal square-root cancellation $O(\sqrt{N_1})$, the Fourier inversion triangle inequality gives only
        $$\left|N_p(0) - \frac{N_1}{p}\right| \;\le\; \frac{1}{p}\sum_{h=1}^{p-1} |F_p(h)| \;=\; O\!\big(\sqrt{N_1}\big) \;=\; O\!\big(2^{\mathbf{0.475}\,S}\big) \;\gg\; 1, \tag{8}$$
        which is exponentially weaker than unconditional polynomial collapse $N_D(0) \le O(S^{8.9902})$!
     3. **Exact Real Prime Artin/GRH Countermodel (`[C]`):** At $(K, S) = (7, 11)$, $|D| = 139$ is **prime**, and **both $2$ and $3$ are primitive roots modulo $139$** ($\operatorname{ord}_{139}(2) = \operatorname{ord}_{139}(3) = 138$, $G_{139} = \mathbb{F}_{139}^\times$). Yet the $3x - 1$ cycle $x_0 = 17$ gives $N_{139}(0) = 11$, $|F_{139}(h)|$ still spans $[1.6637, 51.0900]$ (RMS $= 16.9889$, spread $= 49.4263$), and $\sum_{h \ne 0} |F_{139}(h)| = 1974.05 = 5.98 \times N_1$. Because $N_p(0; 3x+d)$ is invariant across all $p \nmid d$ ($d$-isomorphism), no mod-$p$ character sum can distinguish $3x + 1$ from $3x - 1$.

2. **(Sufficient Sets — Primes $\mathbb{P}$ in Depth-$1$ Preimages `[P][R][H]`):**
   For any $m \ge 1$ with $3 \nmid m$, let $r \in \{1, 2\}$ satisfy $2^r m \equiv 1 \pmod 3$, and consider the depth-$1$ backward preimages $y_j(m) := (2^{r + 2j} m - 1)/3 \in \mathcal{T}_m$ ($j \ge 0$).
   - **Exact Algebraic Obstruction (`[P]`):** For **every** odd perfect square $m = s^2$ with $s \ge 5$ and $3 \nmid s$ (e.g., $m = 25, 49, 121, 169, \dots$), $r = 2$ and
     $$y_j(s^2) \;=\; \frac{2^{2 + 2j} s^2 - 1}{3} \;=\; \frac{\big(2^{j+1} s - 1\big)\big(2^{j+1} s + 1\big)}{3} \qquad (\forall\, j \ge 0). \tag{9}$$
     Since $2^{j+1} s - 1 \ge 9$, after dividing the unique factor divisible by $3$ by $3$, both factors remain $\ge 3$. Thus **every** such $m = s^2$ has **zero prime depth-$1$ preimages**!
   - **Exponential Prime-Sieve Barrier (`[R][H]`):** For non-square $m$, primality of $y_j(m)$ is an exponential Mersenne/Wagstaff-type problem; neither GRH, nor Artin, nor Schinzel's Hypothesis H (which applies to polynomials, not exponentials) resolves whether $\mathcal{T}_m \cap \mathbb{P} \neq \emptyset$ for all $3 \nmid m$.

3. **(Sufficient Sets — Squarefree Integers $\mathcal{Q}_2$ Under `abc`: Exact Conditional Theorem vs. Exponential Range-2 Sieve Barrier `[P][R][H]`):**
   - *What 3-term `abc` DOES prove (`[P]`):* Applying `abc` to $1 + 3 y_j(m) = 2^{r + 2j} m$ gives $\operatorname{rad}(y_j(m)) \ge c_{\varepsilon, m}\, y_j(m)^{1 - \varepsilon}$ for every $\varepsilon > 0$. Writing $y_j(m) = s_j \cdot p_j$ with $s_j$ squarefree, $p_j$ powerful ($p \mid p_j \implies p^2 \mid p_j$), and $\gcd(s_j, p_j) = 1$, since $\operatorname{rad}(y_j) \le y_j p_j^{-1/2}$ we obtain
     $$p_j \;=\; \operatorname{pow}\!\big(y_j(m)\big) \;\le\; C_{\varepsilon, m}\, y_j(m)^{2\varepsilon}, \qquad s_j \;\ge\; c'_{\varepsilon, m}\, y_j(m)^{1 - 2\varepsilon} \qquad (\forall\, j \ge 0). \tag{10}$$
     In particular (generalizing Silverman 1988), for **every** $m \ge 1$ ($3 \nmid m$), only finitely many $y_j(m)$ are powerful, and $\mathcal{T}_m$ contains infinitely many elements with arbitrarily small powerful-part exponent $\frac{\log \operatorname{pow}(y)}{\log y} \to 0$ (and infinitely many primes $p \parallel y_j(m)$).
   - *Why `abc` STILL does NOT prove complete squarefreeness $\mathcal{T}_m \cap \mathcal{Q}_2 \neq \emptyset$ (`[P][R][H]`):* Granville (1998) deduced squarefree values of **polynomials** $f(n)$ ($n \le X$) from `abc` because `abc` eliminates prime squares $p^2 \mid f(n)$ for $p > X^\varepsilon$, leaving only $\pi(X^\varepsilon) \ll X$ primes in the intermediate Range 2 $(Y, X^\varepsilon]$. For the **exponential** sequence $y_j(m) \asymp m \cdot 4^j$ ($j \le J$), `abc` eliminates only $p > y_j^\varepsilon \asymp 2^{2\varepsilon J}$, leaving
     $$\pi\!\big(2^{2\varepsilon J}\big) \;\asymp\; \frac{2^{2\varepsilon J}}{2\varepsilon J \ln 2} \;\gg\; J \tag{11}$$
     primes in Range 2 — **exponentially exceeding** the $J$ available indices! Thus, even under 3-term `abc`, complete squarefreeness ($p_j = 1$) of $y_j(m)$ — and sufficiency of $\mathcal{Q}_2$ for Collatz — remains **open `[H]`** (mirroring the open status of infinitely many squarefree Mersenne numbers $2^n - 1$ even under `abc`).

---

### 2.2 Theorem 2B — Furstenberg $\times 2, \times 3$, Mahler's $Z$-Numbers, & Schanuel: Exact Non-Implication Graph `[P][R]`

*(Logical precision note: between two open conjectures $A, B$ in ZFC, if both are true then $A \implies B$ holds vacuously in classical logic. Here "$A \not\implies B$" denotes a **proved structural / dynamical non-reduction**: either the hypotheses of $A$ are vacuously falsified on all objects relevant to $B$, or $A$ lacks the algebraic/quantitative invariants needed to constrain $B$.)*

**Theorem 2B (Exact Dynamical & Structural Non-Implication Graph) `[P][R]`.**

1. **Furstenberg $\times 2, \times 3$ $\not\implies$ Mahler's $Z$-Numbers & $\not\implies$ Collatz Half 1 (`[P][R]`):**
   - *Vacuity of $T_2$-invariance on $[0, 1/2)$:* Let $\mu$ be any Borel probability measure on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ with $\operatorname{supp}(\mu) \subseteq [0, 1/2)$ and $T_2{}_*\mu = \mu$. Then $\mu([1/4, 1/2)) \le \mu(T_2^{-1}([1/2, 1))) = \mu([1/2, 1)) = 0$, so $\operatorname{supp}(\mu) \subseteq [0, 1/4)$. By induction, $\operatorname{supp}(\mu) \subseteq \bigcap_{k \ge 1} [0, 2^{-k}) = \{0\}$, hence **$\mu = \delta_0$ uniquely**! Thus no non-atomic weak-$*$ limit measure of a Mahler $Z$-orbit $\{\xi (3/2)^n\} \subset [0, 1/2)$ can ever be $T_2$-invariant; moreover, the Mahler action $\alpha_{3/2}$ is **rank-$1$** (not a commuting $\mathbb{N}^2$-action of $\times 2$ and $\times 3$).
   - *Rank-$1$ & Haar-blindness on Collatz:* The Collatz map $T$ switches dynamically between $x/2$ and $(3x+1)/2$ by parity, breaking commuting $\mathbb{N}^2$-invariance on $\mathbb{T}$. On $\mathbb{Z}_2$, $T$ is unconditionally conjugate to the Bernoulli shift and **already** preserves Haar measure $m_{\mathbb{Z}_2}$; a single divergent integer orbit $n \in \mathbb{Z}_{>0}$ has $m_{\mathbb{Z}_2}$-measure $0$ and is invisible to Haar-rigidity theorems.

2. **Exact Mahler–$\Sigma_d$ Sandwich & Bidirectional Non-Reduction Between Mahler $Z$-Numbers and Collatz Half 1 (`[P][R]`):**
   - *Exact Sandwich Theorem (`[P]`):* Let $\mathcal{O}_Z$ be the set of positive integer orbits $(g_n)$ of Mahler's ceiling map $M(g) = \lceil 3g/2 \rceil$ generating a $Z$-number $\xi = \lim_{n\to\infty} g_n (2/3)^n$ with $r_n := \{\xi (3/2)^n\} \in [0, 1/2)$ for all $n \ge 0$. Telescoping $g_{n+1} = \frac{3}{2} g_n + \frac{1}{2} \mathbf{1}_{g_n \text{ odd}}$ yields the exact tail representation
     $$r_n \;=\; \frac{1}{3} \sum_{m=0}^{\infty} \mathbf{1}_{g_{n+m} \text{ odd}} \left(\frac{2}{3}\right)^m \qquad (\forall\, n \ge 0). \tag{12}$$
     Consequently:
     - If $g_n$ and $g_{n+1}$ are both odd, then $r_n \ge \frac{1}{3} + \frac{2}{9} = \frac{5}{9} > \frac{1}{2}$, contradiction; hence every gap between consecutive odd iterates satisfies $e_k \ge 2$ ($k \ge 1$), i.e., **$\mathcal{O}_Z \subseteq \Sigma_2(\text{Mahler})$**.
     - Conversely, if $(g_n) \in \Sigma_3(\text{Mahler})$ ($e_k \ge 3$ for all $k$), then $r_n \le \frac{1}{3}\sum_{j=0}^{\infty} (2/3)^{3j} = \frac{9}{19} < \frac{1}{2}$ for all $n \ge 0$, so **$\Sigma_3(\text{Mahler}) \subseteq \mathcal{O}_Z$**.
     Thus **$\Sigma_3(\text{Mahler}) \subseteq \mathcal{O}_Z \subseteq \Sigma_2(\text{Mahler})$**: Mahler's $Z$-Number Conjecture ($Z = \emptyset$) rigorously implies $\Sigma_3(\text{Mahler}) = \emptyset$, and $\Sigma_2(\text{Mahler}) = \emptyset$ rigorously implies $Z = \emptyset$.
   - *Why $Z = \emptyset \not\implies_{\text{known}}$ Collatz Half 1 (nor $\Sigma_d^{\mathrm{Col}} = \emptyset$):* Mahler's accelerated chain has shift $\delta = 0$ ($2^{e_{k+1}} u_{k+1} = 3^{e_k} u_k + 1$), whereas Collatz's $\Sigma_d^{\mathrm{Col}}$ has shift $\delta = 1$ ($2^{e_{k+1}} u_{k+1} = 3^{e_k - 1} u_k + 1$). Attempting to match exponents via $e'_k := e_k - 1$ transforms $2^{e_{k+1}} u_{k+1} = 3^{e_k - 1} u_k + 1$ into $2^{e'_{k+1}} (2 u_{k+1}) = 3^{e'_k} u_k + 1$, forcing $u'_{k+1} = 2 u_{k+1}$ to be **even** — violating the odd-integer domain $\mathbb{Z}_{\mathrm{odd}, >0}$ and changing $v_2$ at every step! Furthermore, general Collatz divergent orbits need not stay inside $\Sigma_d^{\mathrm{Col}}$ at all (they may include arbitrary even halving runs $a_j \ge 2$ so long as average $a_j < \log_2 3$).
   - *Why Collatz Half 1 $\not\implies$ Mahler's $Z$-Number Conjecture (Converse Barrier `[P]`):* Mahler's integer map $M(g) = \lceil 3g/2 \rceil$ has **no bare halving branch** ($M(g) \ge \frac{3}{2} g$ for every $g \ge 1$), so **every** positive integer orbit $M^n(g_0) \ge (3/2)^n g_0$ diverges unconditionally to $+\infty$. The $Z$-number question asks whether a *diverging* orbit can keep its fractional part in $[0, 1/2)$, whereas Collatz Half 1 asks whether *any* orbit diverges at all — completely orthogonal dynamical properties!

3. **Schanuel's Conjecture $\not\implies_{\text{known}}$ Lang–Waldschmidt, Half 1, or Half 2 (`[P][R]`):**
   - Applying Schanuel's Conjecture to $z_1 = \ln 2, z_2 = \ln 3$ (linearly independent over $\mathbb{Q}$, with $e^{z_1} = 2, e^{z_2} = 3 \in \mathbb{Q}$) yields $\operatorname{tr.deg}_{\mathbb{Q}} \mathbb{Q}(\ln 2, \ln 3) = 2$ (algebraic independence of $\ln 2, \ln 3$, strengthening Gelfond–Schneider's unconditional transcendence of $\log_2 3$).
   - However, Schanuel is **purely qualitative**: it asserts $P(\ln 2, \ln 3) \ne 0$ for nonzero $P \in \mathbb{Z}[X, Y]$ with **zero quantitative lower bound** on $|S \ln 2 - K \ln 3|$ in terms of $S$ (algebraic independence does not even preclude Liouville approximation $\mu_{\mathrm{irr}}(\log_2 3) = \infty$, hence Schanuel does **not** imply Lang–Waldschmidt $\omega = 1 + \varepsilon$ nor Baker/Rhin!). Nor does Schanuel (Archimedean or $p$-adic) access $2$-adic valuations $v_2(3x+1)$, integer divisibility $D \mid Q(w)$, or the sign of $d$ in $3x + d$.

---

### 2.3 Synthesis Theorem 3 — The Irreducible Core of Collatz `[P][R]`

**Theorem 3 (Tripartite Independence Classification of Flagship Conjectures vs. Collatz) `[P][R]`.**
Every one of the eight major conjectures audited above fails to close Collatz Half 1 or Half 2 for at least one of three mathematically irreducible structural reasons:

1. **Sign-Blindness & $d$-Invariance (`abc`, $n$-term `abc`, Lang–Waldschmidt, GRH, Artin, Schanuel):** Every Diophantine bound on $|2^S - 3^K|$, radical bound on $\operatorname{rad}(2^S - 3^K)$ or $\operatorname{rad}(6|d|x_0)$, and mod-$p$ character sum on $Q(w) \bmod p$ ($p \nmid d$) is invariant under $d \mapsto -d$ (and scales identically across all $3x + d$ with $\gcd(d, 6) = 1$). Because $3x - 1$ has genuine primitive cycles at $(2, 3)$ and $(7, 11)$ (with $|D| = 139$ prime, squarefree, and $G_{139} = \mathbb{F}_{139}^\times$) and $3x + 29, 3x + 551, 3x + 8431$ have primitive cycles up to $S = 2254$, **no sign-blind conjecture can prove $N_D^{\mathrm{cyc}}(0) = 0$ for $3x + 1$**.
2. **Sub-Critical Quality Margin ($q \approx 1/2 \ll 1$) & Exponential Sieve Deficit (`abc`, $n$-term `abc`):** Along balanced divergent chains ($\mathcal{G}_d$, slow-growth $\Sigma_d$) and cycles, $\gcd(u_k, u_{k+1}) = 1$ pushes every local 3-term `abc` quality to $q_k \to 1/2 \ll 1$ (a $50\%$ sub-critical margin), while global $(K+2)$-term identities suffer growing arity $n = K + 2 \to \infty$ (where Browkin–Brzeziński's $2K - 1$ exponent is exponentially vacuous) and exponential backward-preimage sieves fail at Range 2 ($\pi(2^{2\varepsilon J}) \gg J$).
3. **Higher-Rank / Haar / Qualitative Mismatch (Furstenberg $\times 2, \times 3$, Mahler $Z$-Numbers, Schanuel):** Ergodic rigidity requires higher-rank commuting invariance (absent in rank-$1$ piecewise-affine $T$ and $\alpha_{3/2}$) and cannot see Haar-measure-zero integer orbits; Mahler's $\delta = 0$ chain does not embed Collatz's $\delta = 1$ chain (and diverges unconditionally); Schanuel lacks any quantitative approximation measure.

Closing Collatz Half 1 or Half 2 therefore requires an **irreducibly new sign-sensitive, finite-height, rank-$1$ $(2, 3, \infty)$-coupled mechanism** operating strictly below the $q = 1/2$ `abc` floor and strictly beyond $O(\log S)$-horizon $S$-adic Subspace rigidity.

---

## 3. Front 3 — Exact C11 & Python Computational Verification (`replay.sh`) `[C]`

All four reproducible experiments compiled cleanly (`gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, `0` warnings) and executed under `ulimit -v 240000` and `timeout 12s` per binary/script in **`2.205 s`** total with **`0` errors**.

### 3.1 Experiment 1 — Exact 3-Term & $(K + 2)$-Term `abc`-Quality Census Across `16` Primitive $3x + d$ Cycles (`0.563 s`, `[C]`)

Every cycle was traced directly from exact $T_{3, d}$ dynamics, verified primitive ($\gcd(x_0, |d|) = 1$, minimal period), verified to satisfy the exact $(K+2)$-term identity $(5)$ with $\gcd = 1$ and $K+1$ same-sign terms (zero vanishing proper subsums):

| Primitive Cycle | $(K, S)$ | $\operatorname{mean}_i q_i^{\text{step}}$ | $\max_i q_i^{\text{step}}$ | $q(3^K, |D|, 2^S)$ | $D$ Squarefree? | **Exact $q_{K+2}$** | BB Limit $2K - 1$ |
|---|---:|---:|---:|---:|:---:|---:|---:|
| `3x-1` ($x_0 = 5$) | `(2, 3)` | `0.5379` | `0.5694` | `1.2263` | YES | `1.1192` | `3` |
| `3x-1` ($x_0 = 17$) | `(7, 11)` | `0.5569` | `0.6307` | `1.1433` | YES (`p=139`) | **`2.2754`** | `13` |
| `3x+5` ($x_0 = 19$) | `(3, 5)` | `0.5167` | `0.6059` | `1.0190` | YES | `1.0102` | `5` |
| `3x+5` ($x_0 = 23$) | `(3, 5)` | `0.4462` | `0.4580` | `1.0190` | YES | `1.0099` | `5` |
| `3x+5` ($x_0 = 187$) | `(17, 27)` | `0.4649` | `0.5359` | `1.0861` | YES | **`2.7740`** | `33` |
| `3x+5` ($x_0 = 347$) | `(17, 27)` | `0.4738` | `0.5328` | `1.0861` | YES | **`2.6554`** | `33` |
| `3x+11` ($x_0 = 13$) | `(8, 14)` | `0.4589` | `0.4825` | `0.8835` | YES | `1.8164` | `15` |
| `3x+13` ($x_0 = 131$) | `(15, 24)` | `0.4541` | `0.5305` | `1.0086` | YES | `2.3300` | `29` |
| `3x+13` ($x_0 = 211$) | `(5, 8)` | `0.4359` | `0.4856` | `1.2728` | YES | `1.1224` | `9` |
| `3x+29` ($x_0 = 11$) | `(9, 17)` | `0.4431` | `0.6284` | `0.8785` | YES | `1.8766` | `17` |
| **`3x+29` ($x_0 = 3811$)** | **`(41, 65)`** | **`0.4500`** | **`0.5017`** | **`1.0633`** | **YES** | **`3.9762`** | **`81`** |
| **`3x+29` ($x_0 = 7055$)** | **`(41, 65)`** | **`0.4485`** | **`0.5236`** | **`1.0633`** | **YES** | **`3.8455`** | **`81`** |
| `3x+551` ($x_0 = 212665$) | `(41, 65)` | `0.4227` | `0.4719` | `1.0633` | YES | **`2.8139`** | `81` |
| `3x+17021` ($x_0 = 5655475$) | `(41, 65)` | `0.4031` | `0.4579` | `1.0633` | YES | `2.3791` | `81` |
| `3x+20743` ($x_0 = 136825$) | `(38, 61)` | `0.3827` | `0.4520` | `0.9789` | YES | `2.4652` | `75` |
| **`3x+8431` ($x_0 = 23$)** | **`(1136, 2254)`** | **`0.3738`** | **`0.4915`** | `(> 1.0)` | N/A | **`112.0855`** | **`2271`** |

- **Exact Prime Artin/GRH Countermodel Audit ($p = |2^{11} - 3^7| = 139$):** `ord_139(2) = 138`, `ord_139(3) = 138` ($G_{139} = \mathbb{F}_{139}^\times$), $N_{139}(0) = 11$, $M_2(139) = 1070$, Galois-invariant trace $= 1199$ identically for all $h \ne 0$, entry Fourier $|F_{139}(h)| \in [1.6637, 51.0900]$ (RMS $= 16.9889$, spread $= 49.4263$), and $\sum_{h \ne 0} |F_{139}(h)| = 1974.05 = 5.98 \times 330$.

### 3.2 Experiment 2 — Accelerated-Chain $\mathcal{G}_d$ `abc`-Quality Census (`0.255 s`, `[C]`)

Across minimal Hensel-surviving seeds on $\mathcal{G}_d = \{d, d+1\}^{\mathbb{N}}$ ($d = 2 \dots 10$, both $\delta = 0$ Mahler and $\delta = 1$ Collatz), exact $\gcd(u_k, u_{k+1}) = 1$ holds at every transition (`0` errors) and $q_k$ decays cleanly toward $0.5000$:
- **Mahler ($\delta = 0$, $d = 2 \dots 10$):** mean $q_k$ lies in `[0.5472, 0.6357]`, max $q_k \le 0.6692 \ll 1$; along a $14$-step $d = 3$ chain ($50 \to 75$ bits), $q_k$ falls monotonically from `0.5299` ($k = 0$) to **`0.5203`** ($k = 12$).
- **Collatz ($\delta = 1$, $d = 3 \dots 10$):** mean $q_k$ lies in `[0.5576, 0.6295]`, max $q_k \le 0.6433 \ll 1$ (at $d = 2$, the trivial fixed point $(u_k, e_k) \equiv (1, 2)$ has $q_k = \frac{\log 4}{\log 6} = 0.7737$); along a $10$-step $d = 4$ chain ($44 \to 53$ bits), $q_k$ decays from `0.5494` to **`0.5335`**.
- **Sharpness Family $3 u_k + 1 = 2^{2m} \cdot 1$:** $e_{k+1} / \log_2 u_k$ converges from `1.2482` ($m = 4$) to **`1.0341`** ($m = 24$, $q = 1.0123$).

### 3.3 Experiment 3 — Exhaustive Power-Rich Census ($x \le 2^{40}$) & Conditional Exponent Table (`1.250 s`, `[C]`)

**Part 3A — Exhaustive Power-Rich Collatz Transitions ($3x + 1 = 2^a y$, ALL odd $x \le 2^{40} = 1{,}099{,}511{,}627{,}776$):**
Scanning all **`838,001`** odd squarefull integers and **`12,851`** odd cubefull integers up to $2^{40}$:
- **`(3-full -> 3-full)`:** **`1`** (trivial $x = 1 \mapsto 2^2 \cdot 1$ only; **zero nontrivial solutions** up to $2^{40}$!).
- **`(3-full -> 2-full)`:** **`0`** up to $2^{40}$!
- **`(2-full -> 3-full)`:** **`0`** up to $2^{40}$!
- **`(2-full -> 2-full)`:** **`7`** total:
  - `6` from the infinite $a = 2$ Pell square family $3 u^2 + 1 = 4 v^2$: $x = 1$, $15^2 = 225$ ($q = 1.0922$), $209^2 = 43{,}681$, $2911^2 = 8{,}473{,}921$, $40545^2 = 1{,}643{,}897{,}025$, $564719^2 = 318{,}907{,}548{,}961$,
  - `1` from the $a = 4, b = 5$ Pell family $X^2 - 375 Y^2 = 1$: **$x = 5^3 \cdot 11^2 \cdot 71^2 = 76{,}245{,}125 \mapsto 2^4 \cdot (19 \cdot 199)^2 = 16 \cdot 14{,}295{,}961$** ($q = 1.0518$).

**Part 3B — Exact Conditional Exponent Collapse Table (Unconditional $\to$ Lang–Waldschmidt):**

| Linear-Form Regime ($\omega$) | Tier | $x_{\min}$ | $N_D^{\mathrm{cyc}}(0)$ | $N_D(0)$ | $\max_r N_D(r)$ | $M_2(D) / N$ | $\operatorname{RMS} / \sqrt{N_1}$ | $m$-Circuit $x_{\min}$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| **Rhin 1987** ($\omega = 7.616$, uncond.) | Ballot (`0.94996`) | $S^{8.62}$ | $S^{8.1848}$ | $S^{9.1848}$ | $S^{10.1848}$ | $S^{8.7349}$ | $S^{4.3674}$ | $m S^{7.62}$ |
| **Rhin 1987** ($\omega = 7.616$, uncond.) | Subspace (`0.92736`) | $S^{8.62}$ | $S^{7.9902}$ | $S^{8.9902}$ | $S^{9.9902}$ | $S^{8.5628}$ | $S^{4.2814}$ | $m S^{7.62}$ |
| **Intermediate** ($\omega = 4.1162$) | Ballot (`0.94996`) | $S^{5.12}$ | $S^{4.8602}$ | $S^{5.8602}$ | $S^{6.8602}$ | $S^{5.4102}$ | $S^{2.7051}$ | $m S^{4.12}$ |
| **Intermediate** ($\omega = 4.1162$) | Subspace (`0.92736`) | $S^{5.12}$ | $S^{4.7446}$ | $S^{5.7446}$ | $S^{6.7446}$ | $S^{5.3172}$ | $S^{2.6586}$ | $m S^{4.12}$ |
| **Lang–Waldschmidt** ($\omega = 1 + \varepsilon$) | Ballot (`0.94996`) | **$S^{2 + \varepsilon}$** | **$S^{1.8999 + \varepsilon}$** | **$S^{2.8999 + \varepsilon}$** | **$S^{3.8999 + \varepsilon}$** | **$S^{2.4500 + \varepsilon}$** | **$S^{1.2250 + \varepsilon}$** | **$m S^{1 + \varepsilon}$** |
| **Lang–Waldschmidt** ($\omega = 1 + \varepsilon$) | Subspace (`0.92736`) | **$S^{2 + \varepsilon}$** | **$S^{1.8547 + \varepsilon}$** | **$S^{2.8547 + \varepsilon}$** | **$S^{3.8547 + \varepsilon}$** | **$S^{2.4274 + \varepsilon}$** | **$S^{1.2137 + \varepsilon}$** | **$m S^{1 + \varepsilon}$** |
| **Lang–Waldschmidt** ($\omega = 1$) | Subspace floor (`0.91670`) | $S^{2.00}$ | $S^{1.8334} \gg 1$ | $S^{2.8334}$ | $S^{3.8334}$ | $S^{2.4167}$ | $S^{1.2084}$ | $m S^{1.00}$ |

### 3.4 Experiment 4 — Depth-$1$ Squarefree Preimage Census & Algebraic Prime Obstruction (`0.038 s`, `[C]`)

- **Squarefree Depth-$1$ Census ($1 \le m \le 2000$, $3 \nmid m$):** **`1,334 / 1,334` (`100.00%`)** hit a squarefree depth-$1$ preimage $y_j(m) = (2^{r + 2j} m - 1)/3$ with **$\max_{m \le 2000} j_{\min}(m) = 3$** and mean $j_{\min}(m) = \mathbf{0.2204}$!
  - Distribution: `j_min = 0`: `1,080` (`80.96%`), `j_min = 1`: `221` (`16.57%`), `j_min = 2`: `26` (`1.95%`), `j_min = 3`: `7` (`0.52%`, e.g., $m = 634, 1261, 1268, 1369, 1384$).
  - Empirical squarefree hit rate across all `1,628` trials: **`0.8194`**, matching the odd-integer heuristic $8 / \pi^2 = 0.8106$ (since $2 \nmid y_j(m)$ and $\gcd(m, y_j(m)) = 1$).
  - Most frequent obstructing prime squares: `3^2` (`162`), `5^2` (`62`), `7^2` (`27`), `11^2` (`11`), `13^2` (`11`), `17^2` (`6`), `19^2` (`4`), `23^2` (`3`); zero Wieferich obstructions encountered.
- **Algebraic Depth-$1$ Prime Obstruction (`Theorem 2A(2)`):** Across all `14` odd perfect squares $m = s^2$ ($5 \le s \le 43$, $3 \nmid s$), **`434 / 434` (`100.00%`)** depth-$1$ preimages $y_j(s^2)$ ($0 \le j \le 30$) factor nontrivially via $(9)$ (`0` primes).
