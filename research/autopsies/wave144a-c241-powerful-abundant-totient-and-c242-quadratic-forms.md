# Wave 144A: Pure-Powerful, Coprime-Abundancy Wall & Mod-$p^2$ Squarefree-Survival (`Continent 241`) & Binary/Ternary Quadratic-Form Rigidity and Genus Automata (`Continent 242`)

**Wave:** 144A (Stage-1 Exploration Reports — Candidate Dossier `#87`, Elimination Filter Tests `268–269`, 0 LOC Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md))
**Status:** Independently replay-verified (`pillar1_abundancy.py`, `pillar2_powerful.c`, `pillar2_algebra.py`, `pillar3_theory.py`, `pillar3_empirical.c`, `pillar4_squareful.c`, `p1_p2_atlas.c`, `p3_three_squares_controls.c`, `p4_density_sieve.c`, `verify_exact.py`; `0` warnings, `0` errors, under `ulimit -v 240000` and `timeout 12s`).

---

## Part I — Continent 241 (`Test 268`): Pure-Powerful (`2`-Full), Coprime-Abundancy Wall, Exact Mod-$p^2$ Squarefree-Survival Chains, and Totient/Divisor-Sum Rigidity

# Wave 144A-A (`Continent 241`, `Test 268`): Pure-Powerful (`2`-Full), Pure-Abundant ($\sigma(x_t) > 2 x_t$), & Multiplicative-Function Rigidity Along Collatz Cycles and Orbits

**Date:** 2026-12-18  
**Scope:** Stage-1 exploration of multiplicative-number-theory rigidity along odd Syracuse orbits $T(x) = (3x + 1)/2^{v_2(3x+1)}$ on the cycle-admissible domain $\mathbb{Z}_{(6)}^\times = \{x \in \mathbb{Z}_{>0} : \gcd(x, 6) = 1\}$, with Gate-0 controls (`3x-1`, `3x+5`, `5x+1`) and real primitive cycle census (`3x + d`, odd $1 \le |d| \le 299$, $3 \nmid d$).  
**Orthogonality check:** Distinct from pure $m$-th powers / bounded squarefree-kernel classes (`C229`) and mod-$p$ pairwise coprimality chains (`C238`); builds on $\gcd(x_t, x_{t+1}) = 1$ to establish new results on odd abundancy $I(x) = \sigma(x)/x > 2$, $2$-full ($a^2 b^3$) and $3$-full transitions, exact mod-$p^2$ squarefree-survival chains $P_{p^2}$, exact closed-form lag-$r$ autocorrelation laws for $\varphi(x)/x$ and $\sigma(x)/x$, and finite-prime pure-squareful cycle obstructions.  
**Epistemic legend:** `[P]` unconditionally proved; `[C]` exact/certified computation; `[R: ...]` conditional on named conjecture or classical theorem; `[H]` heuristic or global barrier assessment.

---

## Executive Summary of Headline Results

1. **Unconditional Odd-Unit-2-Valuation Contraction Theorem (`[P]`):** Every odd integer $x > 1$ with $v_2(\sigma(x)) \le 1$ — which simultaneously contains all odd squares ($v_2 = 0$), all odd perfect numbers ($v_2 = 1$), and all odd $(4j+2)$-multiperfect numbers — satisfies $x \equiv 1 \pmod 4$, hence $v_2(3x+1) \ge 2$ and $T(x) \le (3x+1)/4 < x$. Consequently, **zero nontrivial pure-odd-perfect cycles, zero pure-odd-$(4j+2)$-perfect cycles, and zero divergent orbits staying in $\{x > 1 \text{ odd} : v_2(\sigma(x)) \le 1\}$ exist unconditionally**, with zero reliance on the odd-perfect-number conjecture.
2. **Exact Coprime-Abundancy Walls (`[P]` + `[C]`):**
   - **2 consecutive odd abundant integers** ($I(x_0) > 2, I(x_1) > 2, \gcd(x_0, x_1) = 1, \gcd(x_0 x_1, 6) = 1$): requires at least **$r_2 = 140$ distinct primes** ($P_2 = 821$, exact-integer certified), giving the primorial bound $x_0 x_1 \ge 10^{337.6238}$ (**338 digits**), $\max(x_0, x_1) \ge 10^{168.8119}$ (**169 digits**). A 50-digit certified **Lagrangian-duality exact-exponent bound** sharpens this unconditionally to $x_0 x_1 > 10^{370.1356}$ (**371 digits**), $\max(x_0, x_1) > 10^{185.0678}$ (**186 digits**), and $x_0 > 10^{184.9798}$ (**185 digits**).
   - **3 consecutive odd abundant integers** $(x_0, x_1, x_2)$ on `3x+1` with **arbitrary $a_0 \ge 1$**: a two-case minimax theorem splitting on $\gamma = \prod_{p \mid \gcd(x_0, x_2)} \frac{p}{p-1}$ at $\gamma_0 = 1849/1000$ proves unconditionally $\max(x_0, x_1, x_2) > 10^{199.1509}$ (**200 digits**). On any pure-abundant **$\{1, 2\}$-cycle**, $\gcd(x_t, x_{t+2}) \in \{1, 5, 7\}$ forces $\max(x_0, x_1, x_2) > 10^{6889.89}$ (**6,890 digits** at $a_t = 1$, $P = 47{,}881$) and $> 10^{14926.69}$ (**14,927 digits** at $a_t = 2$, $P = 103{,}471$).
   - **2 consecutive odd $k$-multiperfect integers ($k \ge 3$)**: requires $r_{\mathrm{mp}} = 272{,}122$ distinct primes ($P_{\mathrm{mp}} = 3{,}831{,}913$), forcing $\max(x_0, x_1) \ge 10^{831674.58}$ (**831,675 digits**).
3. **Pure-Powerful ($2$-Full) Exhaustive $10^{12}$ Census, Infinite Non-Square Pell Family, & Explicit Belyi-ABC 2-Step Theorem (`[P]` + `[C]` + `[R: abc]`):**
   - **Mod-4 Upward Rigidity (`[P]`):** Any upward ($a = 1$) `3x+1` step from a powerful integer $x_0 = a_0^2 b_0^3$ coprime to $6$ forces $b_0 \equiv 3 \pmod 4$, hence $b_0 \ge 7$ ($p^3 \mid x_0$ for some $p \equiv 3 \pmod 4, p \ge 7$); pure squares can never step upward.
   - **Exhaustive $10^{12}$ Census (`[C]`):** Across all $447{,}398$ odd powerful integers $1 < x_0 \le 10^{12}$ coprime to $3$ on `3x+1`, there are exactly **3** pure-square Pell transitions ($209^2 \to 181^2$, $2911^2 \to 2521^2$, $564719^2 \to 489061^2$), **1** genuinely non-square powerful transition ($76{,}245{,}125 = 5^3 \cdot 11^2 \cdot 71^2 \xrightarrow{a=4} 14{,}295{,}961 = 19^2 \cdot 199^2$), **0** cubefull ($3$-full) transitions, and **0** 2-step powerful chains $x_0 \to x_1 \to x_2$.
   - **Infinite Non-Square Pell Family (`[P]`):** That single hit generates an **infinite** family of genuinely non-square `3x+1` powerful transitions via $(4 + \sqrt{15})^n = X_n + Y_n \sqrt{15}$ for every $n \equiv 5, 25 \pmod{30}$ ($x_0 = 5 Y_n^2$ has odd $v_5(x_0) \ge 3$, $x_1 = (X_n/4)^2$, $3x_0 + 1 = 16 x_1$); next member is at $n = 25$ (44 digits).
   - **Explicit Belyi-ABC 2-Step Finiteness (`[P]` + `[R: abc]`):** For every fixed $a_0 \ge 1$ and **unbounded** $a_1, b_0, b_1, b_2$, the elementary polynomial identity $(P + \beta)^\beta (P - 3)^3 + 27 \beta^\beta = P^2 H_{a_0}(P)$ ($\beta = 2^{a_0}$, $P = 3 \beta x_1$) yields an explicit ABC triple of quality $q \ge \frac{2^{a_0} + 3}{2^{a_0} + 5/2} - o(1) > 1$ ($q \ge 10/9$ at $a_0 = 1$, $14/13$ at $a_0 = 2$), proving under `abc` that only finitely many 2-step powerful chains exist per $a_0$. Single-step $k$-full transitions for $k \ge 3$ satisfy $q \ge k/2 - o(1) \ge 3/2$ unconditionally in $a_0$.
4. **Exact Mod-$p^k$ Markov Ergodicity & Exact Closed-Form Lag-1 Multiplicative Identities (`[P]` + `[C]`):**
   - For all primes $p \ge 5$ and all $k \ge 1$, the commutator $M_2 \circ F \circ M_2^{-1} \circ F^{-1}(z) = z + 1 \pmod{p^k}$ and self-loop $\tau_1(-1) = -1$ prove $P_{p^k}$ is doubly stochastic, irreducible, and aperiodic with uniform stationary distribution $p^{-k}$. Subtle spectral finding: $s_2(P_{p^k}) = 1$ identically (isometry on $\mathbf{1}_{\{0\}} - p^{-k}\mathbf{1}$), whereas $P_{p^k}^2$ strictly contracts ($s_2(P_{25}^2) = 0.64476$, $s_2(P_{49}^2) = 0.69887$).
   - **Exact Lag-1 Identities on $\mathbb{Z}_{(6)}^\times$ (`[P]`):** Zero word-dependence at lag $r = 1$ yields two exact closed forms:
     $$S_{\mathrm{sqf}}(1) \;\equiv\; \mathbb{E}\!\left[\frac{\varphi(x_0)}{x_0}\frac{\varphi(T(x_0))}{T(x_0)}\right] \;=\; \prod_{p \ge 5}\left(1 - \frac{2}{p^2}\right) \;=\; 0.8296305401\ldots,$$
     $$\mathbb{E}\!\left[\frac{\sigma(x_0)}{x_0}\frac{\sigma(T(x_0))}{T(x_0)}\right] \;=\; \prod_{p \ge 5} \frac{p^2 + 1}{p^2 - 1} \;=\; \frac{\zeta_{(6)}(2)^2}{\zeta_{(6)}(4)} \;=\; \frac{6}{5} \;=\; 1.2 \quad\text{(exact rational!)}.$$
   - **Sign-Oscillating Autocorrelation Confirmed on $500{,}000$ Uncorrelated $2^{48}$ Starts (`[C]`):** $\rho_r(\varphi/x)$ oscillates $(-0.2040, +0.2923, -0.1243, +0.1099)$ and $\rho_r(\sigma/x)$ oscillates $(-0.2012, +0.2855, -0.1219, +0.1072)$ for $r = 1, 2, 3, 4$, matching empirical measurements to $< 10^{-3}$ (and $S_{\mathrm{sqf}}(r)$ stays below i.i.d. at $r=1, 2$ before overshooting at $r=4$).
5. **Unconditional Pure-Squareful Small-Prime Cycle & Divergent-Orbit Kills (`[P]` + `[C]`):**
   - **Universal 2-Prime Kill (`[P]`):** For **every** pair of primes $5 \le p < q$, any $\{p, q\}$-squareful orbit strictly alternates $p^2 \mid x_t \to q^2 \mid x_{t+1} \to p^2 \mid x_{t+2}$, forcing $p^2 \mid (3 + 2^{a_t})$ or $q^2 \mid (3 + 2^{a_t}) \implies a_t \ge 5$ on every step, killing all nontrivial cycles and all divergent orbits in 4 lines.
   - **3-Prime & 4-Prime Full-Automaton Kills (`[P]` + `[C]`):** Exact Karp minimum-mean-valuation gives $\mu^*(G_{\{5, 7, 11\}}) = 41/3 = 13.6667 \gg 1.6041$. For $S = \{5, 7, 11, 13\}$ ($M = 25{,}050{,}025$, $|V_S| = 84{,}098$), the entire $a \le 12$ subgraph is a DAG of maximum path length $D = 11$, certifying $\mu^*(G_{\{5, 7, 11, 13\}}^{\mathrm{full}}) > 4.0 \gg 1.6041$ for **unbounded** $a_t \ge 1$ — unconditionally killing all nontrivial $\{5, 7, 11, 13\}$-squareful cycles and divergent orbits.

---

## Pillar 1 — The Unconditional Coprime-Abundancy Wall & Pure-Perfect Contraction

### 1.1 Fundamental Coprime-Abundancy Inequality (`[P]`)

On any nontrivial `3x+1` cycle (or any Syracuse transition $x_1 = T(x_0)$ with $\gcd(x_0, 6) = 1$), both $x_0$ and $x_1$ are coprime to $6$ and satisfy $\gcd(x_0, x_1) = 1$. Writing $I(n) := \sigma(n)/n = \prod_{p^e \parallel n} \frac{p^{e+1}-1}{p^e(p-1)}$, strict monotonicity $I(p^e) < \frac{p}{p-1}$ and multiplicativity of $\sigma$ give:
$$I(x_0) I(x_1) \;=\; I(x_0 x_1) \;<\; \prod_{p \mid x_0 x_1} \frac{p}{p - 1}.$$
Because $p/(p-1)$ is strictly decreasing in $p$, if $\prod_{p \mid N} \frac{p}{p-1} > C$ for an integer $N$ coprime to $6$, and $r = r(C)$ is the minimal integer such that $\prod_{i=1}^r \frac{p_{i+2}}{p_{i+2}-1} > C$ (where $p_3 = 5 < p_4 = 7 < \dots$), then unconditionally $\omega(N) \ge r$ and $N \ge \prod_{i=1}^r p_{i+2}$.

### 1.2 Sharpening via Exact Convex Lagrangian Duality (`[P]` + `[C]`)

The primorial bound allows $e_p = \infty$ for every $p \mid N$. Since $I(p^e) < p/(p-1)$ for finite $e$ and $\ln I(p^e)$ is strictly concave in $e$, for **any** Lagrange multiplier $\lambda > 0$ and any $N$ coprime to $6$ with $I(N) > C$:
$$\ln N \;>\; \lambda \ln C \;+\; \sum_{p \ge 5} \min_{e \ge 0} \bigl(e \ln p - \lambda \ln I(p^e)\bigr).$$
Because $\ln p - \lambda \ln(p/(p-1)) \ge 0$ for all sufficiently large primes $p$, the sum has only finitely many nonzero (negative) terms and yields an unconditional, finite-certificate lower bound strictly tighter than the primorial bound.

### 1.3 Certified Exact Abundancy Table (`[P]` + `[C]`)

All prime cutoffs below (except the $k \ge 3$ multiperfect row, which uses Kahan summation with margin $> 10^5\times$ rounding error) are certified in exact arbitrary-precision integer cross-multiplication via balanced divide-and-conquer products (`pillar1_abundancy.py`).

| Configuration (all $x_t$ odd, $\gcd(x_t, 6) = 1$) | Exact Target | Min Primes $r$ | Prime Cutoff $P_r$ | Certified Product Lower Bound | Certified $\max_t x_t$ Lower Bound | Method |
|---|---|---:|---:|---|---|---|
| Single odd abundant ($I(x) > 2$) | $> 2$ | 7 | 23 | $37{,}182{,}145$ (8 digits) | $5{,}391{,}411{,}025 = 5^2 \cdot 7 \cdot 11 \cdot 13 \cdot 17 \cdot 19 \cdot 23 \cdot 29$ (10 digits, **exact min**) | Exact B&B `[C]` |
| 2 consecutive abundant (primorial) | $> 4$ | 140 | 821 | $x_0 x_1 \ge 10^{337.6238}$ (**338 digits**) | $\max \ge 10^{168.8119}$ (**169 digits**), $x_0 \ge 10^{168.7238}$ | Exact integer `[P]+[C]` |
| 2 consecutive abundant (**Lagrangian**) | $> 4$ | $\ge 140$ | — | $x_0 x_1 > 10^{370.1356}$ (**371 digits**) | $\max > 10^{185.0678}$ (**186 digits**), $x_0 > 10^{184.9798}$ (**185 digits**) | 50-digit Lagrangian `[P]+[C]` |
| 3 consecutive abundant (ANY $a_0 \ge 1$) | minimax $\gamma_0 = \frac{1849}{1000}$ | $r_A=91$, $r_B=226$ | $487$, $1439$ | Case 1: $x_0 > 10^{199.1509}$; Case 2: $x_0 x_1 x_2 > 10^{599.369}$ | $\max(x_0, x_1, x_2) > 10^{199.1509}$ (**200 digits**) | Exact 2-case minimax `[P]+[C]` |
| 3 consecutive abundant on $\{1,2\}$-cycle ($a_t=1$) | $> 32/5 = 6.4$ | 4,933 | 47,881 | $x_0 x_1 x_2 \ge 10^{20669.67}$ (**20,670 digits**) | $\max \ge 10^{6889.89}$ (**6,890 digits**) | Exact integer `[P]+[C]` |
| 3 consecutive abundant on $\{1,2\}$-cycle ($a_t=2$) | $> 48/7 \approx 6.857$ | 9,887 | 103,471 | $x_0 x_1 x_2 \ge 10^{44780.07}$ (**44,781 digits**) | $\max \ge 10^{14926.69}$ (**14,927 digits**) | Exact integer `[P]+[C]` |
| 2 consecutive $k$-multiperfect ($k \ge 3$) | $> 9$ | 272,122 | 3,831,913 | $x_0 x_1 \ge 10^{1663349.17}$ (**1,663,350 digits**) | $\max \ge 10^{831674.58}$ (**831,675 digits**) | Kahan certified `[P]+[C]` |

*Proof of the Unconditional 3-Step Minimax Theorem (`[P]`):* Let $g := \gcd(x_0, x_2)$ and $\gamma := \prod_{p \mid g} \frac{p}{p-1}$. Since $2^{a_0 + a_1} x_2 = 9 x_0 + 3 + 2^{a_0}$, we have $g \mid (3 + 2^{a_0})$ and $\gcd(g, x_1) = 1$. Moreover, every prime $p \in \mathcal{B}_2 := \{p \ge 5 : -3 \notin \langle 2 \rangle \bmod p\} = \{17, 23, 31, 41, 43, 47, 71, 73, 89, \dots\}$ (empirical density $44.7\%$ among the first $1000$ primes $\ge 5$) cannot divide $g$. Split at $\gamma_0 = 1849/1000$:
- **Case 1 ($\gamma > 1849/1000$):** Since $\prod_{p \in \{5,7,11,13,17\}} \frac{p}{p-1} = 1.8465 < 1.849$, $g$ has at least $6$ distinct prime factors $\ge 5$, so $g \ge 5 \cdot 7 \cdot 11 \cdot 13 \cdot 19 \cdot 29 > 10^6$. Hence $2^{a_0} \ge g - 3 > \frac{1}{2} g$, giving $x_0 = \frac{2^{a_0} x_1 - 1}{3} > \frac{1}{6} g x_1$. Since $\gcd(g, x_1) = 1$, $\prod_{p \mid g x_1} \frac{p}{p-1} > 2 \gamma > \frac{1849}{500}$, forcing $r_A = 91$ primes ($P_A = 487$) and $x_0 > \frac{1}{6} \prod_{5 \le p \le 487} p > 10^{199.1509}$ (**200 digits**).
- **Case 2 ($\gamma \le 1849/1000$):** Only primes $p \mid g$ can divide more than one of $(x_0, x_1, x_2)$, so $8 < I(x_0) I(x_1) I(x_2) < \gamma \prod_{p \mid x_0 x_1 x_2} \frac{p}{p-1}$, giving $\prod_{p \mid x_0 x_1 x_2} \frac{p}{p-1} > \frac{8000}{1849}$. This forces $r_B = 226$ distinct primes ($P_B = 1439$) and $\max(x_0, x_1, x_2) \ge (\operatorname{rad}(x_0 x_1 x_2))^{1/3} > 10^{199.7897}$ (**200 digits**). $\square$

### 1.4 Unconditional Pure-Perfect & $v_2(\sigma(x)) \le 1$ Contraction Theorem (`[P]`)

**Theorem 1.1 (`[P]`):** For every odd integer $x > 1$, if $v_2(\sigma(x)) \le 1$ then $x \equiv 1 \pmod 4$, hence $v_2(3x+1) \ge 2$ and $T(x) \le \frac{3x+1}{4} < x$.

*Proof:* For an odd prime power $p^e$, $\sigma(p^e) = \sum_{j=0}^e p^j \equiv e + 1 \pmod 2$.
- If $v_2(\sigma(x)) = 0$, every prime exponent is even, so $x = m^2 \equiv 1 \pmod 8 \equiv 1 \pmod 4$.
- If $v_2(\sigma(x)) = 1$, exactly one prime $q \mid x$ has odd exponent $\alpha = 2m+1$, and $2 \parallel \sigma(q^{2m+1}) = (1 + q)(1 + q^2 + \dots + q^{2m})$. Since $1 + q^2 + \dots + q^{2m} \equiv m + 1 \pmod 2$, this forces $m$ even ($\alpha \equiv 1 \pmod 4$) and $2 \parallel (1+q)$ ($q \equiv 1 \pmod 4$). All remaining prime powers form an odd square $m'^2 \equiv 1 \pmod 4$, so $x = q^\alpha m'^2 \equiv 1 \pmod 4$.
In both cases $3x + 1 \equiv 0 \pmod 4$, so $T(x) \le (3x+1)/4 < x$ for all $x > 1$. $\square$

**Corollaries (`[P]`):**
1. **Zero nontrivial cycles** and **zero divergent orbits** of `3x+1` can remain inside $\{x > 1 \text{ odd} : v_2(\sigma(x)) \le 1\}$. Because every odd $k$-multiperfect number with $k \equiv 2 \pmod 4$ (including all odd perfect numbers, $k = 2$) satisfies $v_2(\sigma(x)) = v_2(k x) = 1$, **zero nontrivial pure-odd-perfect cycles and zero pure-odd-perfect divergent orbits exist unconditionally** (verified computationally with 0 exceptions for all odd $1 < x \le 50{,}000$: 111 squares with $v_2 = 0$ and 3,420 Euler-form integers with $v_2 = 1$).
2. **Single odd-perfect transition rigidity (`[P]` + `[R: Touchard 1953]`):** If $x_0$ and $x_1 = T(x_0)$ are both odd perfect, then $x_1 < x_0$, $3 \nmid x_1$, and by Touchard's theorem ($x \equiv 1 \pmod{12}$ or $9 \pmod{36}$) we must have $x_1 \equiv 1 \pmod{12}$. Then $2^a x_1 = 3 x_0 + 1 \equiv 1 \pmod 3 \implies 2^a \equiv 1 \pmod 3$, forcing **$a$ even** ($a \in \{2, 4, 6, \dots\}$), with $x_0 \equiv 1 \pmod{16}$ if $a = 2$ and $x_0 \equiv 5 \pmod{16}$ if $a \ge 4$. Moreover $\gcd(x_0, x_1) = 1$ gives $I(x_0 x_1) = 4$, so if $3 \nmid x_0$ the exact 186-digit Lagrangian Coprime-Abundancy Wall applies to $(x_0, x_1)$ as well.

---

## Pillar 2 — Pure-Powerful (`2`-Full) Census to $10^{12}$, Infinite Non-Square Pell Family, & Belyi-ABC Rigidity

### 2.1 Mod-4 Upward Rigidity for Powerful Integers (`[P]`)

Every odd powerful ($2$-full) integer has a unique representation $x = a^2 b^3$ with $b$ odd squarefree. Since $a^2 \equiv 1 \pmod 8$ and $b^3 \equiv b \pmod 8$, we have $x \equiv b \pmod 8$.
- **Upward-Step Obstruction (`[P]`):** For `3x+1`, $T(x_0) > x_0 \iff a_0 = 1 \iff x_0 \equiv 3 \pmod 4 \iff b_0 \equiv 3 \pmod 4$. On $\mathbb{Z}_{(6)}^\times$, $3 \nmid b_0$, so the smallest admissible $b_0$ is $b_0 = 7$: **every upward powerful step requires $p^3 \mid x_0$ for at least one prime $p \equiv 3 \pmod 4, p \ge 7$**. Pure squares ($b_0 = 1$) always have $x_0 \equiv 1 \pmod 8 \implies a_0 = 2$ and strictly decrease.
- **Gate-0 `5x+1` Pure-Square Kill (`[P]`):** For $5 y_0^2 + 1 = 2^a y_1^2$ with $y_0, y_1$ odd, $5 y_0^2 + 1 \equiv 6 \pmod 8 \implies a = 1$, forcing $2 y_1^2 \equiv 1 \pmod 5 \implies y_1^2 \equiv 3 \pmod 5$, impossible since $\left(\frac{3}{5}\right) = -1$. Thus `5x+1` has **unconditionally zero** odd pure-square transitions.

### 2.2 Exhaustive $10^{12}$ Census Across `3x+1` and Gate-0 Controls (`[C]`)

All $799{,}137$ odd powerful integers $1 < x_0 \le 10^{12}$ ($447{,}398$ coprime to $3$; $587{,}509$ coprime to $5$) were exhaustively tested in C11 (`pillar2_powerful.c`, $< 0.3\text{s}$).

| Map | Domain ($\gcd = 1$) | Pure-Square 1-Step (`cop` / `div`) | Non-Square 1-Step (`cop` / `div`) | $3$-Full (Cubefull) 1-Step | 2-Step Powerful Chains ($x_0 \to x_1 \to x_2$) |
|---|---:|---:|---:|---:|---:|
| **`3x+1`** | 447,398 | **3** / 2 | **1** / 0 | **0** / 0 | **0** / 0 |
| `3x-1` (Gate-0) | 447,398 | 4 / 2 | 1 / 2 | 0 / 0 | 0 / 0 |
| `3x+5` (Gate-0) | 447,398 | 6 / 3 | 2 / 0 | 0 / 0 | 0 / 0 |
| `5x+1` (Gate-0) | 587,509 | **0** / 0 | 3 / 1 | 0 / 0 | 0 / 0 |

**Complete list of `3x+1` coprime-to-3 powerful transitions ($1 < x_0 \le 10^{12}$):**
1. Pure-square Pell ($b_0 = b_1 = 1, a = 2$): $209^2 = 43{,}681 \to 181^2 = 32{,}761$ ($q = 0.9555$); $2911^2 = 8{,}473{,}921 \to 2521^2 = 6{,}355{,}441$ ($q = 0.9688$); $564719^2 = 318{,}907{,}548{,}961 \to 489061^2 = 239{,}180{,}661{,}721$ ($q = 0.9805$).
2. **Sole genuinely non-square hit ($b_0 = 5, b_1 = 1, a = 4$):**
   $$x_0 = 76{,}245{,}125 = 5^3 \cdot 11^2 \cdot 71^2 \;\xrightarrow{a=4}\; x_1 = 14{,}295{,}961 = 19^2 \cdot 199^2 \qquad (q_{\mathrm{abc}} = 1.0518).$$

**Notable Gate-0 non-square hits:**
- `3x-1`: $151{,}321 = 389^2 \xrightarrow{a=1} 226{,}981 = 61^3$ ($q = 1.0977$, square to prime cube!).
- `3x+5`: $209{,}409{,}841 = 29^2 \cdot 499^2 \xrightarrow{a=3} 78{,}528{,}691 = 19^3 \cdot 107^2$ ($q = 0.9835$); $1{,}303{,}487{,}681 = 43^2 \cdot 89^3 \xrightarrow{a=3} 488{,}807{,}881 = 22109^2$ ($q = 1.0200$).
- `5x+1`: $529 = 23^2 \xrightarrow{a=1} 1{,}323 = 3^3 \cdot 7^2$ ($q = 0.9291$) and $59{,}247{,}941{,}281 = (19\cdot 23\cdot 557)^2 \xrightarrow{a=1} 148{,}119{,}853{,}203 = 3^5 \cdot 7^2 \cdot 3527^2$ ($q = 1.0192$) (same generalized Pell family!); plus $11{,}907 = 3^5 \cdot 7^2 \xrightarrow{a=4} 3{,}721 = 61^2$ ($q = 1.1624$).

### 2.3 Infinite Non-Square Pell Family on `3x+1` (`[P]` + `[C]`)

For fixed $(a, b_0, b_1)$, the powerful transition $2^a b_1^3 a_1^2 - 3 b_0^3 a_0^2 = 1$ has non-square discriminant $3 \cdot 2^a b_0 b_1$ (since $3 \nmid b_0 b_1 \implies v_3 = 1$ is odd). Thus **any single non-square 1-step solution automatically generates an infinite generalized Pell family**.

**Theorem 2.1 (`[P]`):** For $(4 + \sqrt{15})^n = X_n + Y_n \sqrt{15}$, every $n \equiv 5 \text{ or } 25 \pmod{30}$ yields a genuinely non-square odd powerful integer $x_0 = 5 Y_n^2$ coprime to $6$ (with $v_5(x_0) = 1 + 2 v_5(Y_n) \ge 3$ odd) whose Syracuse image is the odd square $x_1 = (X_n/4)^2$ with $3 x_0 + 1 = 16 x_1$.

*Proof:* Direct computation (`pillar2_algebra.py`) verifies $(X_5, Y_5) = (15124, 3905) = (4 \cdot 3781, 5 \cdot 781)$ and $(X_{30}, Y_{30}) \equiv (-1, 0) \pmod 8$, $(1, 0) \pmod 5$, $(1, 0) \pmod 3$. Multiplication by $(X_{30} + Y_{30}\sqrt{15})^k$ preserves $4 \parallel X_n$, $2 \nmid Y_n$, $5 \mid Y_n$, and $3 \nmid Y_n$ for every $n \equiv 5, 25 \pmod{30}$. The first three members are $n = 5$ (8 digits), $n = 25$ (44 digits: $x_0 = 53430026889745751685593956220696126009253125$), and $n = 35$ (62 digits). $\square$

### 2.4 ABC Quality Law for $k$-Full Transitions & Explicit Belyi-ABC 2-Step Theorem (`[P]` + `[R: abc]`)

1. **1-Step $k$-Full Quality Law (`[P]` + `[R: abc]`):** For $1 + 3 x_0 = 2^a x_1$ with $x_0, x_1$ both $k$-full and $\gcd(x_0, 6) = 1$,
   $$\operatorname{rad}(6 x_0 x_1) \;\le\; 6 (x_0 x_1)^{1/k} \;<\; 6 \cdot 3^{-1/k} 2^{-a/k} (2^a x_1)^{2/k} \implies q_{\mathrm{abc}} \;\ge\; \frac{k}{2} - o(1).$$
   - At $k = 2$: $\operatorname{rad}(6 x_0 x_1) \le 6 \sqrt{x_0 x_1} (b_0 b_1)^{-1/2} < \frac{6}{\sqrt{3 \cdot 2^a b_0 b_1}} C$, sitting on the critical boundary $q = 1$ (explaining the infinite Pell families at fixed $(a, b_0, b_1)$!).
   - At $k \ge 3$ (**cubefull and higher**): $q_{\mathrm{abc}} \ge \frac{k}{2} - o(1) \ge \frac{3}{2} > 1$ **uniformly over all $a \ge 1$**, so `abc` implies **only finitely many 1-step $3$-full transitions exist**.
2. **2-Step Powerful Chains ($x_0 \to x_1 \to x_2$):**
   - **Fixed $(a_0, a_1, b_0, b_1, b_2)$ (`[P]`):** Eliminating $x_0, x_2$ yields an integral point on the smooth genus-$1$ elliptic curve $3 \cdot 2^{a_1} (a_0 a_1 a_2)^2 (b_0 b_1 b_2)^3 = x_1(2^{a_0} x_1 - 1)(3 x_1 + 1)$, hence **unconditionally only finitely many solutions** by Siegel's theorem (1929).
   - **Fixed $a_0 \ge 1$, UNBOUNDED $(a_1, b_0, b_1, b_2)$ — Explicit Elementary Belyi-ABC Identity (`[P]` + `[R: abc]`):**
     Set $\beta := 2^{a_0}$, $P := 3 \beta x_1$, $Q := P - 3 = 9 x_0$, and $R := P + \beta = 2^{a_0 + a_1} x_2$. Define $f(P) := (P + \beta)^\beta (P - 3)^3 + 27 \beta^\beta$. Then $f(0) = 0$ and
     $$f'(P) \;=\; (P + \beta)^{\beta - 1} (P - 3)^2 \bigl(\beta(P - 3) + 3(P + \beta)\bigr) \;=\; (\beta + 3) P (P + \beta)^{\beta - 1} (P - 3)^2,$$
     so $f'(0) = 0$ identically! Therefore $f(P) = P^2 H_{a_0}(P)$ for an explicit monic integer polynomial $H_{a_0}$ of degree $\beta + 1$ (e.g., $H_1(P) = P^3 - 5 P^2 - 5 P + 45$, $H_2(P) = P^5 + 7 P^4 - 21 P^3 - 203 P^2 + 112 P + 2016$). Writing $A = 27 \beta^\beta$, $C = R^\beta Q^3$, $B = A + C = P^2 H_{a_0}(P)$ and dividing by $d = \gcd(A, C) \mid 27 \beta^\beta$ (bounded solely by $a_0$):
     - $B/d \asymp_{a_0} x_1^{\beta + 3}$,
     - $\operatorname{rad}(ABC/d^3) \le \operatorname{rad}(6 Q P R) \cdot H_{a_0}(P) \ll_{a_0} x_1^{1/2} \cdot x_1^{1/2} \cdot (2^{-a_1/2} x_1^{1/2}) \cdot x_1^{\beta + 1} \le x_1^{\beta + 5/2}$, **completely independent of $a_1, b_0, b_1, b_2$**!
     - Hence the primitive triple satisfies:
       $$q_{\mathrm{abc}} \;\ge\; \frac{2^{a_0} + 3}{2^{a_0} + 5/2} - o_{a_0}(1) \;>\; 1 \qquad \left(a_0 = 1:\; q \ge \tfrac{10}{9};\; a_0 = 2:\; q \ge \tfrac{14}{13}\right).$$
     - Under `abc`, **only finitely many 2-step powerful chains exist with bounded $a_0 \le A_{\max}$** (in particular, only finitely many 2-step powerful chains with $a_0 \in \{1, 2\}$). *(Honest boundary: in the intermediate regime $a_0 \to \infty$ with $a_0 = o(\log x_1)$, the polynomial degree $2^{a_0} + 3$ grows so this fixed-$a_0$ identity loses its uniform quality gap, while for $2^{a_0} \gg x_0^{2\varepsilon}$ the 1-step bound already forces $q > 1$.)*

---

## Pillar 3 — Mod-$p^2$ Chain $P_{p^2}$, Exact Lag-$r$ Multiplicative Laws, & Real-Cycle Census

### 3.1 Exact Ergodicity & Spectral Dichotomy of $P_{p^k}$ (`[P]` + `[C]`)

**Theorem 3.1 (`[P]`):** For every prime $p \ge 5$ and every integer $k \ge 1$, the Haar-Syracuse Markov matrix $(P_{p^k})_{x, y} = \sum_{a \ge 1 : 2^a y \equiv 3x+1 \pmod{p^k}} 2^{-a}$ on $\mathbb{Z}/p^k\mathbb{Z}$ is doubly stochastic, irreducible, and aperiodic with unique stationary distribution $\pi_{p^k} \equiv p^{-k}$.

*Proof:* Each $\tau_a(x) := 2^{-a}(3x+1) \pmod{p^k}$ is a bijection on $\mathbb{Z}/p^k\mathbb{Z}$, giving row and column sums $\sum_{a \ge 1} 2^{-a} = 1$. Since $\tau_1(-1) = -1$, state $-1$ has a self-loop of weight $\ge 1/2$ (aperiodicity). In the subgroup $G = \langle \tau_1, \tau_2 \rangle \le \operatorname{Aff}(\mathbb{Z}/p^k\mathbb{Z})$, we have $\tau_2 \circ \tau_1^{-1}(z) = 2^{-1} z$, so $M_2(z) = 2z \in G$ and $F(z) = M_2 \circ \tau_1(z) = 3z + 1 \in G$. Their commutator is identically the unit translation:
$$(M_2 \circ F \circ M_2^{-1} \circ F^{-1})(z) \;=\; 2\!\left(3 \cdot 2^{-1} \cdot 3^{-1}(z - 1) + 1\right) \;=\; z + 1 \pmod{p^k},$$
which acts transitively on $\mathbb{Z}/p^k\mathbb{Z}$. $\square$

**1-Step Isometry / 2-Step Contraction Dichotomy (`[P]` + `[C]`):** For $w = \mathbf{1}_{\{0\}} - p^{-k} \mathbf{1} \perp \mathbf{1}$, $(P_{p^k} w)(x) = \mathbf{1}_{3x+1 \equiv 0 \pmod{p^k}} - p^{-k}$ is a pure permutation of $w$, so the second singular value satisfies **$s_2(P_{p^k}) = 1$ identically** for every $p \ge 5, k \ge 1$! True $L^2$ contraction activates at 2 steps (`pillar3_theory.py`):
- $p = 5 \pmod{25}$: $s_2(P_{25}) = 1$, $s_2(P_{25}^2) = 0.64476$; $(P_{25}^r)_{0,0} = (0,\; 7.629\times 10^{-6},\; 1.630\times 10^{-3},\; 6.495\times 10^{-2})$ vs $\pi = 4.000\times 10^{-2}$.
- $p = 7 \pmod{49}$: $s_2(P_{49}) = 1$, $s_2(P_{49}^2) = 0.69887$; $(P_{49}^r)_{0,0} = (0,\; 7.629\times 10^{-6},\; 6.349\times 10^{-2},\; 6.785\times 10^{-3})$ vs $\pi = 2.041\times 10^{-2}$.
- $p = 11 \pmod{121}$: $s_2(P_{121}) = 1$, $s_2(P_{121}^2) = 0.76766$.
- $p = 13 \pmod{169}$: $s_2(P_{169}) = 1$, $s_2(P_{169}^2) = 0.77908$.

### 3.2 Exact Lag-1 Closed-Form Identities on $\mathbb{Z}_{(6)}^\times$ (`[P]`)

Because $v_p(T(x_0)) = v_p(3x_0 + 1)$ for every prime $p \ge 5$ is **100% independent of the $2$-adic valuation $a_0$**, and $p \mid x_0$ and $p \mid T(x_0)$ are mutually exclusive, CRT gives **exact, zero-word-error Euler products** at lag $r = 1$ on $\mathbb{Z}_{(6)}^\times$ (for $\mathbb{Z}_{\mathrm{odd}}$, multiply $S_{\mathrm{sqf}}(1)$ by $8/9$ since $9 \nmid x_0$ has density $8/9$ and $3 \nmid T(x_0)$ always):

1. **Squarefree-Totient Lag-1 Coincidence (`[P]`):**
   $$S_{\mathrm{sqf}}(1) \;=\; \mathbb{E}\!\left[\frac{\varphi(x_0)}{x_0}\frac{\varphi(T(x_0))}{T(x_0)}\right] \;=\; \prod_{p \ge 5}\left(1 - \frac{2}{p^2}\right) \;=\; 0.8296305401\ldots \;<\; \left(\frac{9}{\pi^2}\right)^2 = 0.8315445626\ldots$$
   giving exact $\operatorname{Cov}_1(\varphi/x) = -0.0019140225$ and Pearson correlation $\rho_1(\varphi/x) = -0.204016$.
2. **Exact Rational Lag-1 Abundancy Identity (`[P]`):** Since $(I_p(x_0) - 1)(I_p(T(x_0)) - 1) = 0$, we have $\mathbb{E}[I_p(x_0) I_p(T(x_0))] = 2(1 - p^{-2})^{-1} - 1 = \frac{p^2 + 1}{p^2 - 1}$, and the $\pi^4$ cancels completely:
   $$\mathbb{E}\!\left[\frac{\sigma(x_0)}{x_0}\frac{\sigma(T(x_0))}{T(x_0)}\right] \;=\; \prod_{p \ge 5} \frac{p^2 + 1}{p^2 - 1} \;=\; \frac{\zeta_{(6)}(2)^2}{\zeta_{(6)}(4)} \;=\; \frac{(\pi^2/9)^2}{(5/486)\pi^4} \;=\; \frac{6}{5} \;=\; 1.2 \quad\text{EXACTLY!}$$
   giving exact $\operatorname{Cov}_1(\sigma/x) = \frac{6}{5} - \frac{\pi^4}{81} = -0.0025813708$ and $\rho_1(\sigma/x) = -0.201171$.

### 3.3 Word-Averaged vs. Independent-Prime Theory & $500{,}000$-Start Empirical Validation (`[P]` + `[C]`)

At lag $r \ge 2$, divisibility by distinct primes $p, q \ge 5$ couples through the shared valuation word $\mathbf{a} = (a_0, \dots, a_{r-2})$ via $C_r(\mathbf{a})$ (notably at $r = 2$: $3 + 2^5 = 5 \cdot 7$ couples $5$ and $7$ for $\varphi/x$ at weight $1/32$, and $3 + 2^{17} = 5^2 \cdot 7^2 \cdot 107$ couples $5^2$ and $7^2$ simultaneously for $\mu^2$!). Exact word-averaged predictions vs. naive independent-prime Euler products vs. empirical validation on $500{,}000$ uncorrelated random starts $x_0 \in [2^{47}, 2^{48}) \cap \mathbb{Z}_{(6)}^\times$ (`pillar3_empirical.c`):

| Lag $r$ | $S_{\mathrm{sqf}}$ Exact | $S_{\mathrm{sqf}}$ Indep ($\Delta_{\mathrm{word}}$) | $S_{\mathrm{sqf}}$ Emp ($z$) | $\rho_r(\varphi/x)$ Exact | $\rho_r(\varphi/x)$ Emp | $\rho_r(\sigma/x)$ Exact | $\rho_r(\sigma/x)$ Emp | $\rho_r(\lambda/\varphi)$ Emp |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **1** | `0.829631` | `0.829631` (`0`) | `0.829414` (`-0.41`) | **$-0.20402$** | $-0.20446$ | **$-0.20117$** | $-0.20161$ | $-0.03040$ |
| **2** | `0.829631` | `0.829631` (`+5.9e-9`) | `0.828428` (`-2.26`) | **$+0.29228$** | $+0.29266$ | **$+0.28551$** | $+0.28547$ | $+0.02138$ |
| **3** | `0.831018` | `0.831018` (`+3.6e-7`) | `0.830898` (`-0.23`) | **$-0.12435$** | $-0.12691$ | **$-0.12194$** | $-0.12436$ | $-0.01077$ |
| **4** | `0.832230` | `0.832231` (`-7.4e-7`) | `0.832246` (`+0.03`) | **$+0.10988$** | $+0.11071$ | **$+0.10717$** | $+0.10736$ | $+0.00930$ |

*Key structural findings:*
- **Decoupling of $\mu^2$ vs. $\varphi/x$ at lag 2:** At $r = 1$, $S_{\mathrm{sqf}}(1) \equiv \mathbb{E}[\varphi_0 \varphi_1] = 0.829631$. At $r = 2$, $\varphi/x$ and $\sigma/x$ flip sharply to **$\rho_2 \approx +0.29$** (driven by $3 + 2^1 = 5$ at weight $1/2$ and $3 + 2^2 = 7$ at weight $1/4$), whereas $S_{\mathrm{sqf}}(2) = 0.829631$ stays depressed below i.i.d. ($0.831545$) because the first prime square dividing $3 + 2^{a_0}$ does not arrive until $a_0 = 17$ ($3 + 2^{17} = 5^2 \cdot 7^2 \cdot 107$)! At $r = 4$, $S_{\mathrm{sqf}}(4) = 0.832230$ overshoots the i.i.d. baseline due to $(P_{25}^4)_{0,0} = 0.06495 > 0.04$.
- **Word-coupling error is tiny but real:** For $\varphi/x$ at $r = 2$, $\Delta_{\mathrm{word}} = -3.137 \times 10^{-6}$; for $S_{\mathrm{sqf}}$ at $r = 2$, $\Delta_{\mathrm{word}} = +5.855 \times 10^{-9}$.
- **Carmichael ratio $\lambda(x)/\varphi(x)$:** At $x \sim 2^{48}$, $\mathbb{E}[\lambda/\varphi] = 0.2121$ ($\operatorname{Var} = 0.0888$), exhibiting the same alternating-sign lag-$r$ oscillation ($-0.030, +0.021, -0.011, +0.009$) with $\sim 10\times$ smaller amplitude than $\varphi/x$.

### 3.4 Real Primitive Cycle Census (`3x + d`, $|d| \le 299$) & Canonical Glides (`[C]`)

Searching all odd $1 \le |d| \le 299$ with $3 \nmid d$ up to $x \le 100{,}000$ (`pillar3_empirical.c`) found **$404$ primitive nontrivial positive cycles** (across $124$ values of $d$, max length $89$, $5{,}943$ total vertices):
- **Squarefree vertices:** $5{,}480 / 5{,}943 = \mathbf{92.21\%}$ (close to Haar $9/\pi^2 = 91.19\%$, slightly elevated because small cycle vertices avoid large prime squares).
- **Pure-squarefree cycles ($\mu^2(x_t) = 1\ \forall t$):** **$168 / 404 = 41.58\%$** — real cycles readily exist purely inside the squarefree integers!
- **Pure-squareful cycles ($\mu(x_t) = 0\ \forall t$):** **$0 / 404 = 0.00\%$**.
- **Pure-deficient cycles ($\sigma(x_t) < 2 x_t\ \forall t$):** **$404 / 404 = 100.00\%$** (zero abundant vertices anywhere).
- **Vertex means:** $\overline{\varphi/x} = 0.92399$, $\overline{\sigma/x} = 1.08263$, $\overline{\lambda/\varphi} = 0.67950$ (elevated over $2^{48}$ baseline because small integers have fewer prime factors $\omega(x)$).

**Canonical `3x+1` glides** (odd Syracuse steps excluding $x = 1$) sit squarely on the Haar baselines ($91.2\%$ squarefree, $\overline{\varphi/x} \approx 0.91$, $\overline{\sigma/x} \approx 1.10$, max $\sigma/x \le 1.53$, max consecutive squareful run $\le 2$):

| Start $x_0$ | Odd Steps | Squarefree % | Mean $\varphi/x$ | Mean $\sigma/x$ | Max $\sigma/x$ | Mean $\lambda/\varphi$ | Max Squareful Run |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 27 | 41 | 87.80% | 0.90976 | 1.10314 | 1.48148 | 0.77846 | 1 |
| 703 | 62 | 91.94% | 0.91294 | 1.09805 | 1.52063 | 0.59471 | 1 |
| 9,663 | 66 | 90.91% | 0.90618 | 1.10194 | 1.44636 | 0.55094 | 1 |
| 77,031 | 129 | 92.25% | 0.90950 | 1.10006 | 1.51127 | 0.51611 | 2 |
| 837,799 | 195 | 88.21% | 0.90809 | 1.10094 | 1.44443 | 0.46027 | 2 |
| 8,400,511 | 256 | 91.02% | 0.91393 | 1.09475 | 1.52642 | 0.43837 | 1 |

---

## Pillar 4 — Pure-Squareful Small-Prime Obstructions & Honest Global Barrier

### 4.1 Universal 2-Prime Squareful Kill (`[P]`)

Call an orbit or cycle **$S$-squareful** if every vertex $x_t$ is divisible by $p^2$ for some prime $p \in S \subset \mathcal{P}_{\ge 5}$.

**Theorem 4.1 (`[P]`):** For **every** pair of distinct primes $S = \{p, q\}$ ($5 \le p < q$), there exist **unconditionally zero nontrivial $S$-squareful `3x+1` cycles and zero $S$-squareful divergent orbits**.

*Proof:* Suppose $x_0, x_1, \dots$ is an $S$-squareful orbit. If $p^2 q^2 \mid x_t$, then $\gcd(x_t, x_{t+1}) = 1$ forces $p \nmid x_{t+1}$ and $q \nmid x_{t+1}$, impossible. Hence consecutive vertices must strictly alternate: $p^2 \mid x_t \to q^2 \mid x_{t+1} \to p^2 \mid x_{t+2}$. Since $2^{a_t + a_{t+1}} x_{t+2} = 9 x_t + 3 + 2^{a_t}$, we must have $p^2 \mid (3 + 2^{a_t})$ (or $q^2 \mid (3 + 2^{a_t})$ on odd steps). Therefore $3 + 2^{a_t} \ge \min(p^2, q^2) \ge 25 \implies a_t \ge 5$ on **every single step**, forcing $x_{t+1} \le (3x_t + 1)/32 < x_t/10$ strictly to decrease. $\square$

### 4.2 Karp Minimum-Mean-Valuation & DAG-Certificate Kills for 3- and 4-Prime Sets (`[P]` + `[C]`)

On any nontrivial `3x+1` cycle with $x_t \ge x_{\min} \ge 25$, $\prod_{t=0}^{L-1} \frac{2^{a_t}}{3} = \prod_{t=0}^{L-1}(1 + \frac{1}{3 x_t}) \le (76/75)^L$ forces the exact cycle valuation ceiling:
$$\bar{a} \;=\; \frac{1}{L}\sum_{t=0}^{L-1} a_t \;\le\; \log_2 3 + \log_2\!\left(\frac{76}{75}\right) \;=\; 1.604071\ldots$$
Define the finite weighted directed graph $G_S$ on $V_S = \{r \in \mathbb{Z}/M_S\mathbb{Z} : \exists p \in S, p^2 \mid r \text{ and } \exists q \in S, q^2 \mid (3r+1)\}$ ($M_S = \prod_{p \in S} p^2$) with edge weight $w(r \to r') = \min\{a \ge 1 : 2^a r' \equiv 3r + 1 \pmod{M_S}\}$. If the minimum mean cycle weight satisfies $\mu^*(G_S) > 1.604071$, then **unconditionally zero nontrivial $S$-squareful cycles exist** (for arbitrary $L$ and arbitrary unbounded $a_t \ge 1$). Results from `pillar4_squareful.c`:

| Prime Set $S$ | $M_S$ | $|V_S|$ | $\{1,2\}$-Cycles? | Exact / Certified $\mu^*(G_S^{\mathrm{full}})$ (ALL $a \ge 1$) | Verdict (`[P]` + `[C]`) |
|---|---:|---:|---|---|---|
| $\{5\}$ | 25 | 0 | NO | No edges | **KILLED** (0 transitions) |
| $\{5, 7\}$ | 1,225 | 2 | NO | **$17/1 = 17.000$** (exact Karp) | **KILLED** (cycles & divergent) |
| $\{5, 11\}$ | 3,025 | 2 | NO | **$25/1 = 25.000$** (exact Karp) | **KILLED** (cycles & divergent) |
| $\{5, 13\}$ | 4,225 | 2 | NO | **$63/2 = 31.500$** (exact Karp) | **KILLED** (cycles & divergent) |
| $\{5, 17\}$ | 7,225 | 2 | NO | **DAG** (acyclic; $-3 \notin \langle 2 \rangle \bmod 17$) | **KILLED** (0 modular cycles) |
| $\{5, 7, 11\}$ | 148,225 | 384 | NO | **$41/3 = 13.6667$** (exact Karp) | **KILLED** (cycles & divergent) |
| **$\{5, 7, 11, 13\}$** | **25,050,025** | **84,098** | **NO** | **$> 4.000$** (exact DAG certificate; $\ge 2.000$ elementary; $\approx 10.41$ on $a \le 20$) | **KILLED** (all cycles & divergent orbits!) |

*Exact Unbounded-$a$ Proof for $S = \{5, 7, 11, 13\}$ (`[P]` + `[C]`):* In $G_{\{5, 7, 11, 13\}}$, Kahn's topological sort certifies that the entire subgraph of edges with $1 \le a \le 12$ ($25{,}776$ edges) is a **DAG** of maximum path length $D = 11$ edges. Therefore every cycle (and every infinite walk) in the **full unbounded-$a$ graph** must take a heavy edge ($a \ge 13$) at least once every $12$ steps. Exact DP over the DAG with shifted edge weights $w(e) - 4.0$ yields minimum DAG path weight $-8.0$, whereas every heavy edge contributes $\ge 13 - 4 = +9.0$, giving net segment weight $\ge +1.0 > 0$. Thus every $L$-step walk satisfies $\sum_{t=0}^{L-1} a_t \ge 4 L - 8$, certifying $\mu^*(G_{\{5, 7, 11, 13\}}^{\mathrm{full}}) > 4.0 \gg 1.6041$ and $x_L \le 256 (0.19)^L x_0 \to 0$ — unconditionally killing **all** nontrivial $\{5, 7, 11, 13\}$-squareful cycles and divergent orbits.

### 4.3 Honest Global Barrier (`[H]`)

Despite the unconditional kills and astronomical walls achieved for structured multiplicative subfamilies, **multiplicative functions ($\mu^2, \varphi/x, \sigma/x, \lambda/\varphi$, powerful/abundant status) cannot by themselves obstruct Haar-typical Collatz cycles**:
1. A Haar-typical integer in $\mathbb{Z}_{(6)}^\times$ is $91.19\%$ squarefree, $99.9999999+\%$ deficient (since the smallest odd abundant coprime to $6$ is $5.39 \times 10^9$ and asymptotic density of odd abundant integers coprime to $6$ is $< 10^{-5}$), and sits tightly concentrated at $\varphi(x)/x \approx 0.912$ ($\sigma \approx 0.097$) and $\sigma(x)/x \approx 1.097$ ($\sigma \approx 0.113$).
2. Real primitive `3x + d` cycles confirm this directly: **$41.58\%$ are pure-squarefree** and **$100\%$ are pure-deficient**, with vertex means ($\overline{\varphi/x} = 0.924$, $\overline{\sigma/x} = 1.083$) indistinguishable from Haar-typical integers.
3. For pure-squareful cycles with an **unrestricted** prime set $S = \mathcal{P}_{\ge 5}$, each vertex can draw a fresh prime square $p_t^2 \mid x_t$ without modular return constraints; thus the finite-prime automaton obstruction breaks down once $|S| \to \infty$ (and cannot even kill a cycle that is merely squarefree!).

---

## Verdict: What Survived vs. What Was Killed

### What Was Killed (Rigorous Obstructions & Refuted Naive Expectations)
- **KILLED (`[P]`):** All nontrivial cycles and divergent orbits in $\{x > 1 \text{ odd} : v_2(\sigma(x)) \le 1\}$, including all pure-odd-perfect and pure-odd-$(4j+2)$-perfect cycles/orbits (1-line contraction $x \equiv 1 \pmod 4 \implies T(x) < x$).
- **KILLED (`[P]` + `[C]`):** All nontrivial $S$-squareful cycles and divergent orbits for **every** 2-prime set $S = \{p, q\}$ ($5 \le p < q$), for $S = \{5, 7, 11\}$ ($\mu^* = 41/3$), and for $S = \{5, 7, 11, 13\}$ ($\mu^* > 4.0$ via exact DAG certificate over unbounded $a_t \ge 1$).
- **KILLED (`[P]`):** All odd pure-square transitions on `5x+1` (mod-5 quadratic non-residue obstruction) and all upward ($a = 1$) pure-square transitions on `3x+1`.
- **KILLED (`[P]` + `[C]`):** Any pure-abundant `3x+1` cycle below $10^{185}$ (2-step Lagrangian wall) or $10^{199}$ (3-step minimax wall), any pure-abundant $\{1,2\}$-cycle below $10^{6889}$, and any pure-$k$-multiperfect ($k \ge 3$) cycle below $10^{831674}$.
- **KILLED (`[P]` + `[R: abc]`):** Infinitely many 1-step $3$-full (cubefull) transitions, and infinitely many 2-step powerful chains per fixed $a_0 \ge 1$ (explicit elementary Belyi-ABC polynomial identity, with 0 found up to $10^{12}$ across all four maps).
- **KILLED (Naive Hypothesis Refuted, `[P]` + `[C]`):** The naive hope that `3x+1` has **zero** genuinely non-square 1-step powerful transitions is **FALSE** — $x_0 = 5^3 \cdot 11^2 \cdot 71^2 \xrightarrow{a=4} 19^2 \cdot 199^2$ initiates an infinite generalized Pell family ($n \equiv 5, 25 \pmod{30}$ in $(4+\sqrt{15})^n$). Likewise, the naive expectation that $P_{p^2}$ contracts $L^2$ in a single step is **FALSE** ($s_2(P_{p^k}) = 1$ identically; contraction activates at $P_{p^k}^2$).

### What Survived (Open / Promising Follow-Ups)
- **Exact Multiplicative Autocorrelation Structure (`[P]` + `[C]`):** Exact lag-1 identities $S_{\mathrm{sqf}}(1) \equiv \mathbb{E}[\varphi_0 \varphi_1] = \prod_{p \ge 5}(1 - 2/p^2)$ and $\mathbb{E}[\sigma_0 \sigma_1] = 6/5$, plus the sharp $\rho_2 \approx +0.29$ rebound and $\mu^2$-vs-$\varphi/x$ lag-2 decoupling, provide exact analytic benchmarks for Haar-Syracuse pseudorandomness.
- **Unbounded-$a_0$ 2-Step Powerful Chains (`[H]`):** Our elementary Belyi-ABC identity kills bounded-$a_0$ chains, while the 1-step ABC bound kills $2^{a_0} \gg x_0^{2\varepsilon}$; closing the slow-growth window $a_0 \to \infty$ with $a_0 = o(\log x_1)$ (or testing whether any 3-step powerful chain exists uniformly under `abc`) remains open.
- **General Haar-Typical Cycles (`[H]`):** Completely untouched by pure-abundant, pure-powerful, or finite-$S$-squareful obstructions.

---

## Reproducibility & Verification Manifest

All results are reproduced cleanly from scratch by `replay.sh` (exit code `0`, zero compiler warnings under `-O2 -Wall -Wextra -Werror -std=c11`, every step strictly within `ulimit -v 240000` and `timeout 12s`, total wall time `11.4s`):
- `pillar1_abundancy.py`: Exact integer divide-and-conquer certification of $r_1, r_2$, 3-step minimax, $\{1,2\}$-cycle cutoffs, 50-digit Lagrangian bound, exact smallest odd abundant coprime to $6$, $k \ge 3$ multiperfect cutoff, and $v_2(\sigma(x)) \le 1$ sweep to $50{,}000$.
- `pillar2_powerful.c`: Exhaustive $10^{12}$ powerful / cubefull / 2-step census across `3x+1`, `3x-1`, `3x+5`, `5x+1`.
- `pillar2_algebra.py`: Exact arithmetic proof of the period-30 infinite non-square Pell family and symbolic verification of the Belyi-ABC polynomial identities for $a_0 = 1, 2, 3, 4$.
- `pillar3_theory.py`: Exact commutator, doubly-stochastic, $s_2(P_{p^2}) = 1$, $s_2(P_{p^2}^2) < 1$, and exact lag-1..4 word-averaged vs. independent-prime calculations.
- `pillar3_empirical.c`: 4-thread deterministic Montgomery Miller-Rabin / Pollard-Rho empirical validation on $500{,}000$ uncorrelated $2^{48}$ starts, plus real primitive cycle census (`3x + d`, $|d| \le 299$) and canonical `3x+1` glide table.
- `pillar4_squareful.c`: Exact Karp minimum-mean-valuation automaton for $S = \{5\}, \{5,7\}, \{5,11\}, \{5,13\}, \{5,17\}, \{5,7,11\}$ and exact unbounded-$a$ DAG certificate for $S = \{5,7,11,13\}$.


---

## Part II — Continent 242 (`Test 269`): Binary & Ternary Quadratic-Form Representation Rigidity, Genus-Theory Automata Across $|D| \le 200$, Hilbert-Reciprocity Dichotomy, and $\{u^2 + 2v^2\}$ Collapse

# Quadratic-Form Representation Rigidity Along Collatz Trajectories
**Genus-Theory Automata, Hilbert-Symbol & Mod-$p^2$ Lifting, Complete Classification of Fundamental Discriminants $|D| \le 200$, and Legendre Sum-of-Three-Squares Sign-Asymmetry**

*Epistemic tags: `[P]` = proved mathematically from first principles or exact finite-state integer certificate; `[C]` = verified by exact C11/Python computation; `[R: ...]` = external literature reference; `[H]` = heuristic / scaling model.*

---

## Executive Summary & Headline Theorems

We investigate global algebraic-number-theoretic obstructions to odd Collatz trajectories $T(x) = (3x + 1)/2^{a(x)}$ ($a(x) = v_2(3x + 1)$) lying inside the value sets of binary and ternary quadratic forms. Unlike single-prime quadratic-residue cosets mod $p$, quadratic-form representation imposes simultaneous **global** constraints: $2$-adic genus conditions mod $4$ or $8$, odd-prime Hilbert symbols $(x, D)_p = +1$ at ramified primes (including mod-$p^2$ constraints when $p \parallel x$), and inert-prime even-valuation laws $(D/q) = -1 \implies v_q(x) \in 2\mathbb{Z}_{\ge 0}$ (or $q \nmid x$ for primitive representations).

Seven unconditional theorems and classifications emerge, all completely elementary (**zero Baker theory, zero Rhin bounds, zero Barina verification needed**):

1. **Theorem 1A (Elementary Genus Kills for $u^2 + v^2$ and $u^2 + 3v^2$ `[P]`):** Every odd integer represented by $u^2 + n v^2$ with $n \equiv 0, 1 \pmod 4$ (or any form with $x \equiv 1 \pmod 4$) forces $a(x) = 2$ identically; every odd integer coprime to $3$ represented by a principal-genus form with $3 \mid D$ (including $u^2 + 3v^2$ and $u^2 + uv + v^2$) forces $x_t \equiv 1 \pmod 3 \implies 2 \mid a(x_t) \implies a(x_t) \ge 2$ identically. Hence **zero nontrivial positive cycles and zero divergent orbits** of $3x+1$ exist inside any such form.
2. **Theorem 1B (Deterministic $\{12, 2\}$ Collapse & Mod-$200$ Kill of ALL $u^2 + 2v^2$ `[P]` + `[C]`):**
   - Odd values of $u^2 + 2v^2$ ($D = -8$) satisfy $x \equiv 1, 3 \pmod 8$, forcing every orbit to be a deterministic $\{12, 2\}$-word (no $a \ge 3$, no `11`, bare conditioned entropy $\beta(\{12, 2\}) = 1.42260797$).
   - **Primitive representations ($\gcd(u, v) = 1$):** Forbidding just the single inert prime $p = 5$ ($5 \nmid x$) collapses the $8$-state mod-$40$ automaton to **one single SCC** $\{(1, 1)\}$ ($\mu^* = 2$, max transient length $= 3$), locking every trajectory into $a_t = 2$ forever after $\le 3$ steps.
   - **General representations (allowing arbitrary square factors $5^{2k} \mid x$):** Forbidding $5 \parallel x \pmod{25}$ yields a $42$-state mod-$200$ automaton whose unique non-constant SCC has $5$ states and exact Karp minimum cycle mean **$\mu^* = 7/4 = 1.75 > \log_2 3 \approx 1.5849625$**. The exact integer inequality $2^7 \cdot 3^4 = 10368 > 10000 = 10^4$ proves $2^{7/4} > 10/3 \implies x_{\min} < 3$, establishing **zero nontrivial positive cycles, zero negative cycles, and zero divergent orbits** inside ALL odd values of $u^2 + 2v^2$ (and in fact across the entire infinite family $u^2 + n v^2$ with $n \equiv 2, 18 \pmod{40}$).
3. **Theorem 2A (Universal $2$-Adic Classification of Even Fundamental Discriminants `[P]` + `[C]`):** Across all six possible $2$-adic genus classes of even fundamental discriminants $D = 4m$ (principal and non-principal alike), **five of the six** are unconditionally killed by mod-$8$ arithmetic alone:
   - $\{1\} \pmod 4 \implies \{+1\}$ only; $\{3\} \pmod 4 \implies \{-1\}$ only;
   - $\{1, 7\} \pmod 8$ ($D \equiv 8 \pmod{32}, \epsilon_2 = +1$, including **$u^2 - 2v^2$**) $\implies$ **only $\{+1\}$ and $\{-1\}$ in all of $\mathbb{Z}$** (the **$\{1, 7\} \pmod 8$ Trap Theorem**: once $x_t \equiv 7 \pmod 8$, $3 \pmod 8$ is forbidden, trapping $x_t \equiv 7 \pmod 8$ and $a_t = 1$ forever, forcing $2^m \mid (x_t + 1)$ for all $m \implies x_t = -1$);
   - $\{3, 5\} \pmod 8 \implies 3 \xrightarrow{1} 5 \xrightarrow{\ge 3} \{3, 5\}$, giving $\mu^* = 2$ and $(9x + 5)/16 < x$ for all $x \ge 1$;
   - $\{5, 7\} \pmod 8 \implies$ traps to $\{-1\}$ or $a_t \ge 3$ forever.
   Consequently, **$57/57$ ($100.0\%$) of all even-discriminant non-principal genera** with $|D| \le 200$ are unconditionally killed, and only $\{1, 3\} \pmod 8$ ($D \equiv 24 \pmod{32}, \epsilon_2 = +1$) can survive $2$-adic filtering.
4. **Theorem 2B (Hilbert-Reciprocity $-1 \in G_D$ Dichotomy & Complete $|D| \le 200$ Atlas `[P]` + `[C]`):** By Hilbert reciprocity $\prod_{p \mid 2D} (-1, D)_p = (-1, D)_\infty = \operatorname{sgn}(D)$, **$-1 \notin G_D$ for every negative fundamental discriminant $D < 0$**, whereas for $D > 0$, $-1 \in G_D \iff$ no prime $p \equiv 3 \pmod 4$ divides $D$ ($D$ is a sum of two squares). Across all $122$ fundamental discriminants $|D| \le 200$ ($62$ negative, $60$ positive), exact Karp + $2$-adic trap kills eliminate **$41/62$ ($66.1\%$)** negative and **$32/60$ ($53.3\%$)** positive principal genera at the unrestricted mod-$|D|$ level ($42/62$ and $30/60$ strict). Remarkably, among the $35$ positive discriminants that are not odd sums of two squares, **$32/35$ ($91.4\%$)** are killed.
5. **Theorem 2C (Ramified Mod-$p^2$ & Single Inert-Prime Kills of Heegner Discriminants `[P]` + `[C]`):**
   - For $D = -7$ ($u^2 + uv + 2v^2$), naive allowance of $0 \pmod 7$ permits the $-7 \leftrightarrow -5$ loop ($\mu^* = 3/2$), but the exact ramified Hilbert symbol $(x, -7)_7 = +1$ forbids $7 \parallel x$ with $x/7 \in \mathrm{QNR}_7$ (forbidding $-7 \equiv 42 \pmod{49}$), lifting the mod-$49$ automaton to **$\mu^* = 5/3 > \log_2 3$** ($2^5 \cdot 7^3 = 10976 > 10648 = 22^3 \implies x_{\min} \le 5$, unconditionally killed).
   - Thus **all five smallest imaginary discriminants (and first five Heegner numbers) $D = -3, -4, -7, -8, -11$** are unconditionally killed for ALL representations (primitive or non-primitive), each by a distinct algebraic-number-theoretic mechanism!
   - Adding a single inert prime $q = 5$ (primitive representations) further kills **$D = -23$** ($\mu^* = 7/4$), **$D = -127$** ($\mu^* = 17/10$), and Euler's **$D = -163$** ($u^2 + uv + 41v^2$, the largest Heegner number, **$\mu^* = 18/11 > \log_2 3$**, $2^{18} \cdot 11^{11} > 34^{11} \implies x_{\min} \le 9$).
   - **Sharp negative-discriminant counterexample to "$-1 \notin G_D \implies \mu^* > 1$":** $D = -19$ (and multiples $-95 = -5 \cdot 19$, $-152 = -8 \cdot 19$) achieves $\mu^*(G_D) = 1$ despite $-1 \notin \mathrm{QR}_{19}$, because $\operatorname{ord}_{19}(3/2) = 3$ produces the pure-$a=1$ $3$-cycle $7 \to 11 \to 17 \to 7 \pmod{19}$ completely inside $\mathrm{QR}_{19}$.
6. **Theorem 3 (Legendre Sum-of-Three-Squares Exact Bijection & Sign-Asymmetry `[P]` + `[C]`):** An odd $2$-adic $3x+1$ trajectory avoids $7 \pmod 8$ ($\mathcal{S}_3 = \{u^2 + v^2 + w^2\}$) **if and only if** its exponent sequence contains zero `11` subwords. This gives exact closed-form conditioned topological entropy **$\beta(\mathcal{S}_3, 3x+1) = 1.4838127204$** (a $62.2\%$ reduction in bits/step from unrestricted Collatz $\beta = 2.8395137305$), verified to $0.000\times 10^0$ against exact mod-$2^k$ transfer matrices for $k = 3, \dots, 10$. By contrast, under $3x - 1$, $+1 \equiv 1 \pmod 8$ sits inside $\mathcal{S}_3$, raising $\beta(\mathcal{S}_3, 3x-1) = 2.1645043128$ ($1.96\times$ more bits/step) and dropping $\mu^*$ from $3/2$ to $1$.
7. **Honest Global Barrier `[P]` + `[C]` + `[H]`:** Every fixed binary quadratic form has Landau–Ramanujan density $\sim c_Q X / \sqrt{\log X} \to 0$ `[R: Landau 1908]`, so binary-form exclusions cannot cover positive-density slices of $\mathbb{Z}$; meanwhile Legendre's $\mathcal{S}_3$ has positive density $75\%$ of odd integers and honestly survives ($\mu^* = 3/2 < \log_2 3$, $\beta = 1.4838 > 1$) via the $-5 \leftrightarrow -7 \equiv 3, 1 \pmod 8$ obstruction and $5 \pmod 8 \to 3 \pmod 8$ re-entries, exhibiting an exact proved Haar lag-$1$ persistence ratio of $10/9 = 1.1111\times$ ($P(T(x) \in \mathcal{S}_3 \mid x \in \mathcal{S}_3) = 5/6 = 83.33\%$).

---

## Pillar 1 — Elementary Genus Kills & The $\{12, 2\}$ Collapse of $u^2 + 2v^2$

### 1.1 Proof Framework: Cycle-Mean Bound Without External Theory `[P]`

Let $G = (V, E)$ be a finite directed automaton with integer edge weights $a(e) \ge 1$ that soundly over-approximates all odd $3x+1$ trajectories staying inside a subset $S \subset 2\mathbb{Z} + 1$. Let $\mu^*(G)$ be the exact minimum cycle mean of $G$ (computed by Karp's algorithm).

**Lemma 1.1 (`[P]`):** Suppose $\mu^*(G) > \log_2 3$. Set $M^* := \lfloor (2^{\mu^*(G)} - 3)^{-1} \rfloor$.
1. Every positive odd $3x+1$ cycle contained in $S$ satisfies $x_{\min} \le M^*$.
2. No divergent orbit ($x_t \to +\infty$) of $3x+1$ can remain in $S$ for all $t \ge t_0$.
3. No negative odd $3x+1$ cycle in $\mathbb{Z}_{<0}$ can remain in $S$.

*Proof.* (1) Along a positive cycle of length $L$ with minimum element $x_{\min}$,
$$1 = \prod_{t=0}^{L-1} \frac{3x_t + 1}{2^{a_t} x_t} = \prod_{t=0}^{L-1} \frac{3 + 1/x_t}{2^{a_t}} \le \frac{(3 + 1/x_{\min})^L}{2^{\sum a_t}}.$$
Since every closed walk decomposes into elementary cycles of mean $\ge \mu^*$, $\frac{1}{L}\sum a_t \ge \mu^*$, so $3 + 1/x_{\min} \ge 2^{\mu^*} \implies x_{\min} \le (2^{\mu^*} - 3)^{-1}$.
(2) If $x_t \to +\infty$, choose $t_0$ such that $x_t \ge M^* + 2$ for all $t \ge t_0$. Decomposing any finite segment $[t_0, t]$ in $G$ into elementary cycles plus an acyclic remainder path of length $< |V|$, each elementary cycle of length $\ell$ multiplies $x$ by at most $((3 + 1/(M^*+2))/2^{\mu^*})^\ell < 1$, bounding $\sup_{t \ge t_0} x_t < \infty$, contradiction.
(3) For a negative cycle ($x_t < 0$), $|x_{t+1}|/|x_t| = (3 - 1/|x_t|)/2^{a_t} < 3/2^{a_t}$, forcing $\frac{1}{L}\sum a_t < \log_2 3 < \mu^*$, impossible. $\square$

### 1.2 Theorem 1A: One-Line Kills for $u^2 + v^2$ and $u^2 + 3v^2$ `[P]`

- **Sums of Two Squares & $1 \pmod 4$ Forms:** For any binary form $u^2 + n v^2$ with $n \equiv 0, 1 \pmod 4$ (and every principal-genus form of fundamental discriminant $D \equiv 12 \pmod{16}$), every odd represented value satisfies $x \equiv 1 \pmod 4$. Hence $3x + 1 \equiv 4 \pmod 8$, forcing $a(x) = 2$ identically and $T(x) = (3x+1)/4 < x$ for all $x > 1$. Moreover $x_t - 1 = (3/4)^t (x_0 - 1) \in \mathbb{Z}$ for all $t \ge 1$ forces $4^t \mid (x_0 - 1)$ for all $t$, so $x_0 = 1$ is the **unique** infinite forward orbit in all of $\mathbb{Z}$.
- **Loeschian Numbers ($u^2 + 3v^2$, $u^2 + uv + v^2$) & $3 \mid D$ Forms:** For any principal-genus form of discriminant $D$ with $3 \mid D$, every represented value satisfies $x \equiv 0 \text{ or } 1 \pmod 3$. Along any $3x+1$ trajectory, $2^{a_t} x_{t+1} = 3x_t + 1 \equiv 1 \pmod 3$, so $3 \nmid x_t$ automatically for all $t \ge 1$. Hence $x_t \equiv 1 \pmod 3$ for all $t \ge 1$, which forces $2^{a_t} \equiv 1 \pmod 3 \iff 2 \mid a_t \implies a_t \ge 2$ at every step ($\mu^* = 2$), eliminating all nontrivial positive cycles and all divergent orbits.

### 1.3 Theorem 1B: Deterministic $\{12, 2\}$ & Exact Mod-$40$ / Mod-$200$ Collapse of $u^2 + 2v^2$ `[P]` + `[C]`

Every odd integer $x = u^2 + 2v^2$ satisfies:
1. $u$ odd $\implies u^2 \equiv 1 \pmod 8$, $2v^2 \equiv 0, 2 \pmod 8 \implies x \equiv 1 \text{ or } 3 \pmod 8$;
2. For every inert prime $p \equiv 5, 7 \pmod 8$ (so $\left(\frac{-2}{p}\right) = -1$), $p \mid x \implies p^2 \mid x$ (and for **primitive** representations $\gcd(u, v) = 1$, $p \nmid x$).

**Step 1 (Deterministic $\{12, 2\}$ Grammar `[P]`):**
- $x_t \equiv 1 \pmod 8 \implies 3x_t + 1 \equiv 4 \pmod 8 \implies a_t = 2$ always; $x_{t+1} = (3(8k+1)+1)/4 = 6k + 1$ can lie in $\{1, 3\} \pmod 8$.
- $x_t \equiv 3 \pmod 8 \implies 3x_t + 1 \equiv 10 \equiv 2 \pmod 4 \implies a_t = 1$ always; $x_{t+1} = (3(8k+3)+1)/2 = 12k + 5 \equiv 1 \text{ or } 5 \pmod 8$. Since $5 \pmod 8$ is forbidden, **$x_{t+1} \equiv 1 \pmod 8$ ($a_{t+1} = 2$) is forced**.

Thus every orbit inside $\{u^2 + 2v^2\}$ has exponent word in $\{12, 2\}^*$, whose bare conditioned topological entropy at slope $\log_2 3$ is $\beta(\{12, 2\}) = \inf_{z > 0} \frac{z^2 + \sqrt{z^4 + 4z^3}}{2 z^{\log_2 3}} = 1.42260797$ (attained at $z^* = 0.11893213$) `[C]`.

**Step 2 (Exact 5-Line Kill of Primitive $u^2 + 2v^2$ via Mod $40 = 8 \times 5$ `[P]`):**
Assume $x_t \equiv 1, 3 \pmod 8$ and $5 \nmid x_t$ for all $t \ge 0$. Under $f_1(r) \equiv (3r+1)\cdot 3 \equiv 4r+3 \pmod 5$ and $f_2(r) \equiv (3r+1)\cdot 4 \equiv 2r+4 \pmod 5$:
- $r = 3 \pmod 5$ is immediately killed ($f_1(3) = f_2(3) \equiv 0 \pmod 5$).
- $r = 2 \pmod 5$ cannot take $a = 2$ ($f_2(2) \equiv 3 \pmod 5$, dead in $1$ step), so $(1, 2)$ is dead; $(3, 2) \xrightarrow{1} (1, 1)$.
- From $r = 1 \pmod 5$: $(3, 1) \xrightarrow{1} (1, 2)$ (dead in $2$ steps!), so $(1, 1) \xrightarrow{2} (1, 1)$ is the **sole** surviving infinite branch from $r = 1 \pmod 5$.
- From $r = 4 \pmod 5$: $(3, 4) \xrightarrow{1} (1, 4) \xrightarrow{2} (3, 2) \xrightarrow{1} (1, 1)$ (maximum transient length $= 3$).

Hence **after at most $3$ steps**, every forward trajectory in $\{x \equiv 1, 3 \pmod 8 : 5 \nmid x\}$ is locked into $x_t \equiv 1 \pmod{40}$ with $a_t = 2$ forever, leaving $\{+1\}$ as the unique integer cycle and killing all divergent orbits `[P]`.

**Step 3 (Exact Unconditional Kill of ALL General $u^2 + 2v^2$ via Mod $200 = 8 \times 25$ `[P]` + `[C]`):**
Forbidding only $x \equiv 5, 10, 15, 20 \pmod{25}$ (allowing $25 \mid x$!) produces a $42$-state automaton (`p1_p2_atlas.c`, cross-verified in `verify_exact.py`). It has exactly **three** non-trivial SCCs:
1. $\{(1, 1)\}$ (size $1$, cycle `(2)`, mean $= 2$);
2. $\{(1, 6), (1, 11), (1, 16), (1, 21)\}$ (size $4$, cycle `(2, 2, 2, 2)`, mean $= 2$);
3. $\{(1, 0), (1, 19), (1, 2), (1, 8), (3, 8)\}$ (size $5$, $6$ edges):
   - $(1, 0) \xrightarrow{2} (1, 19) \xrightarrow{2} (1, 2) \xrightarrow{2} (1, 8) \xrightarrow{2} (1, 0)$ (mean $= 2$);
   - $(1, 0) \xrightarrow{2} (1, 19) \xrightarrow{2} (1, 2) \xrightarrow{2} (3, 8) \xrightarrow{1} (1, 0)$ (mean $= \mathbf{7/4}$).
   *(Note: $(3, 0) \xrightarrow{1} (1, 13) \xrightarrow{2} (1, 10)$, which hits forbidden $5 \parallel 10 \pmod{25}$ and dies in $2$ steps!)*

Therefore $\mu^* = \mathbf{7/4 = 1.75 > \log_2 3}$. The exact integer certificate
$$2^7 \cdot 3^4 = 10368 > 10000 = 10^4 \iff 2^{7/4} > \frac{10}{3} \iff \frac{1}{2^{7/4} - 3} < 3$$
proves by Lemma 1.1 that $x_{\min} < 3 \implies x_{\min} = 1$, eliminating **all nontrivial positive cycles, all negative cycles, and all divergent orbits** of $3x+1$ inside $\{u^2 + 2v^2\}$ (and in every form $u^2 + n v^2$ with $n \equiv 2, 18 \pmod{40}$, where $x \equiv 1, 3 \pmod 8$ and $\left(\frac{-n}{5}\right) = -1$) `[P]`.

### 1.4 Why $p = 5$ Is Uniquely Magic Among Inert Primes for $\{12, 2\}$ `[P]` + `[C]`

Testing all inert primes $p \equiv 5, 7 \pmod 8$ up to $p = 47$ on the $\{12, 2\}$ automaton (`p1_p2_atlas.c`, `verify_exact.py`) reveals a striking contrast:

| Inert $p$ | Prim ($\bmod p$) $\mu^*$ | Prim SCCs / max | Gen ($\bmod p^2$) $\mu^*$ | Gen SCCs / max | Prim $\beta_{\{12,2\}}$ | Gen $\beta_{\{12,2\}}$ |
|---:|---:|---:|---:|---:|---:|---:|
| **5** | **$2/1$ (KILLED)** | $1 / 1$ | **$7/4$ (KILLED)** | $3 / 5$ | **$0$ (collapsed)** | **$0$ (collapsed)** |
| 7 | $3/2$ | $2 / 7$ | $3/2$ | $4 / 56$ | $1.37103156$ | $1.37299955$ |
| 13 | $3/2$ | $1 / 18$ | $3/2$ | $1 / 242$ | $1.20373022$ | $1.24457015$ |
| 23 | $3/2$ | $1 / 39$ | $3/2$ | $1 / 903$ | $1.37607397$ | — |
| 29 | $3/2$ | $2 / 49$ | $3/2$ | $8 / 1435$ | — | — |
| 31 | $3/2$ | $1 / 54$ | $3/2$ | $1 / 1682$ | — | — |
| 37 | $3/2$ | $1 / 66$ | $3/2$ | $1 / 2450$ | — | — |
| 47 | $3/2$ | $1 / 86$ | $3/2$ | $1 / 4050$ | — | — |

Pairs without $p = 5$ still drop $\beta$ substantially yet stay above Rhin's $3^{1/14.3} = 1.07985420$: $\beta(\text{prim }\{7, 13\}) = 1.17873928$, $\beta(\text{prim }\{13, 23\}) = 1.17586590$, $\beta(\text{prim }\{7, 23\}) = 1.32668187$ `[C]`.

*Structural explanation `[P]`:* The composed `(1, 2)` map $f_{12}(x) = (9x + 5)/8$ has fixed point $x = -5$, which is killed modulo $5$ and modulo $7$ (since $f_1(-5) = -7 \equiv 0 \pmod 7$), but for $p \ge 13$, neither $-5$ nor $-7$ vanishes mod $p$, so the `(1, 2)` fixed loop survives immediately; even for $p = 7$, $f_{12}$ has a non-fixed $3$-cycle $3 \xrightarrow{1} 5 \xrightarrow{2} 4 \xrightarrow{1} 3 \xrightarrow{2} 6 \xrightarrow{1} 6 \xrightarrow{2} 3 \pmod 7$ avoiding $0 \pmod 7$. Modulo $5$, however, $f_{12}(x) \equiv 3x \pmod 5$ acts transitively on $(\mathbb{Z}/5\mathbb{Z})^\times$, forcing every non-zero orbit through $3 \pmod 5 \xrightarrow{1} 0 \pmod 5$!

---

## Pillar 2 — Complete Classification of All Fundamental Discriminants $|D| \le 200$

### 2.1 Universal $2$-Adic Genus Classification Theorem (`4 | D`) `[P]`

For any even fundamental discriminant $D = 4m$ ($m$ squarefree, $m \equiv 2, 3 \pmod 4$) and either $2$-adic genus sign $\epsilon_2 \in \{+1, -1\}$, every odd integer $x$ represented by a form in that genus satisfies one of exactly six congruence classes mod $4$ or $8$:

| $D \bmod 32$ | $\epsilon_2$ | Allowed odd $x \bmod 8$ | Exact $3x+1$ dynamics | Verdict (`[P]`) |
|---|---|---|---|---|
| $12, 28$ ($m \equiv 3 \pmod 4$) | $+1$ | $\{1, 5\}$ ($1 \pmod 4$) | $a_t = 2$ forever $\implies 4^t \mid (x_0 - 1)$ | **KILLED** ($\{+1\}$ only in $\mathbb{Z}$) |
| $12, 28$ ($m \equiv 3 \pmod 4$) | $-1$ | $\{3, 7\}$ ($3 \pmod 4$) | $a_t = 1$ forever $\implies 2^t \mid (x_0 + 1)$ | **KILLED** ($\{-1\}$ only in $\mathbb{Z}$) |
| $8$ ($m_0 \equiv 1 \pmod 4$) | $+1$ | $\{1, 7\}$ | $7 \xrightarrow{1} 7$ traps to $\{-1\}$; $1 \xrightarrow{2} 1$ traps to $\{+1\}$ | **KILLED** ($\{\pm 1\}$ only in $\mathbb{Z}$) |
| $8$ ($m_0 \equiv 1 \pmod 4$) | $-1$ | $\{3, 5\}$ | $3 \xrightarrow{1} 5 \xrightarrow{\ge 3} \{3, 5\}$, $\mu^* = 2$, $\frac{9x+5}{16} < x$ | **KILLED** ($0$ pos. cycles / div. orbits) |
| $24$ ($m_0 \equiv 3 \pmod 4$) | $-1$ | $\{5, 7\}$ | $7 \xrightarrow{1} 7$ traps to $\{-1\}$; $5 \xrightarrow{\ge 3} 5$ shrinks | **KILLED** ($0$ pos. cycles / div. orbits) |
| $24$ ($m_0 \equiv 3 \pmod 4$) | $+1$ | $\{1, 3\}$ | Deterministic $\{12, 2\}$; killed if $D \equiv 0 \pmod 3$ or $D \equiv 0, 2, 3 \pmod 5$ | **Sole $2$-adic survivor** |

*Proof of the $\{1, 7\} \pmod 8$ Trap:* If $x_{t_0} = 8k + 7$, then $a(x_{t_0}) = 1$ and $x_{t_0+1} = 12k + 11 \equiv 3 \text{ or } 7 \pmod 8$. Since $3 \pmod 8$ is forbidden, $x_t \equiv 7 \pmod 8$ and $a_t = 1$ for all $t \ge t_0$, forcing $x_{t_0+m} + 1 = (3/2)^m (x_{t_0}+1) \in \mathbb{Z} \implies 2^m \mid (x_{t_0}+1)$ for all $m \ge 1 \implies x_{t_0} = -1$. No pre-image $x \equiv 1 \pmod 8$ maps to $-1$ ($(3x+1)/4 = -1 \implies 3x = -5$, impossible). If $x_t \equiv 1 \pmod 8$ for all $t$, then $a_t = 2$ forever $\implies x_0 = +1$. $\square$

In particular, **$D = 8$ ($u^2 - 2v^2$) has zero nontrivial positive cycles and zero divergent orbits of $3x+1$**, despite $-1 \in G_8$! Across all $|D| \le 200$, **$57/57$ ($100.0\%$) of even-discriminant non-principal genera** are unconditionally killed (`p1_p2_atlas.c`) `[C]`.

### 2.2 Hilbert-Reciprocity $-1 \in G_D$ Dichotomy `[P]`

**Theorem 2B (`[P]`):** Let $D$ be a fundamental discriminant and $G_D \le (\mathbb{Z}/|D|\mathbb{Z})^\times$ its principal genus subgroup (defined by $(x, D)_p = +1$ for all $p \mid 2D$). Then:
1. If $D < 0$, then **$-1 \notin G_D$ ALWAYS** (in fact $-1$ lies in no positive-definite genus of $D$).
2. If $D > 0$, then **$-1 \in G_D \iff$ no prime $p \equiv 3 \pmod 4$ divides $D$** (equivalently, $D$ is a sum of two squares).

*Proof.* By Hilbert reciprocity, $\prod_{p \mid 2D} (-1, D)_p = (-1, D)_\infty = \operatorname{sgn}(D)$. For $D < 0$, the product is $-1$, so at least one place $p \mid 2D$ has $(-1, D)_p = -1$, proving $-1 \notin G_D$. For $D > 0$, $(-1, D)_p = \left(\frac{-1}{p}\right) = (-1)^{(p-1)/2}$ for odd $p \mid D$, and for $2 \mid D$: $D = 4m$ with $m \equiv 3 \pmod 4$ always has an odd prime $p \equiv 3 \pmod 4$ dividing $m$ (and $(-1, D)_2 = -1$), while $D = 8m_0$ has $(-1, D)_2 = +1 \iff m_0 \equiv 1 \pmod 4$, which holds automatically whenever every odd $p \mid m_0$ satisfies $p \equiv 1 \pmod 4$. $\square$

Verified with $0$ mismatches across all $122/122$ fundamental discriminants $|D| \le 200$ (`p1_p2_atlas.c` + `verify_exact.py`) `[C]`.

### 2.3 Complete Atlas Results Across All $122$ Fundamental Discriminants $|D| \le 200$ `[C]`

We evaluate two models for every principal genus: **strict** $G_D$ ($\gcd(x, D) = 1$, forbidding $0 \pmod p$ for all $p \mid D$) and **full** $\overline{G}_D$ (sound relaxation allowing $0 \pmod p$ for all ramified odd primes $p \ge 5$ dividing $D$, while always enforcing $3 \nmid x_t$ for $t \ge 1$). Every Karp minimum cycle mean was computed independently in exact C11 (`__int128` comparisons) and exact Python `Fraction` arithmetic with **$0/122$ mismatches**.

| Metric ($|D| \le 200$) | Negative $D < 0$ ($62$ total) | Positive $D > 0$ ($60$ total) | Combined ($122$ total) |
|---|---:|---:|---:|
| $-1 \in G_D$ (Hilbert Reciprocity) | $0 / 62$ ($0.0\%$) | $29 / 60$ ($48.3\%$) | $29 / 122$ ($23.8\%$) |
| Killed: Strict genus $G_D$ ($\mu^* > \log_2 3$) | $42 / 62$ ($67.7\%$) | $30 / 60$ ($50.0\%$) | $72 / 122$ ($59.0\%$) |
| Killed: Full genus $\overline{G}_D$ (ramified $0$ ok) | $40 / 62$ ($64.5\%$) | $28 / 60$ ($46.7\%$) | $68 / 122$ ($55.7\%$) |
| Killed: Full genus + $2$-adic $\{1,7\}$ Trap | **$41 / 62$ ($66.1\%$)** | **$32 / 60$ ($53.3\%$)** | **$73 / 122$ ($59.8\%$)** |
| + Ramified mod-$49$ ($D = -7$) & inert mod-$25$ ($D = -8$) | **$43 / 62$ ($69.4\%$)** | $32 / 60$ ($53.3\%$) | **$75 / 122$ ($61.5\%$)** |
| + Single primitive inert prime $q = 5$ ($-23, -127, -163$) | **$46 / 62$ ($74.2\%$)** | $32 / 60$ ($53.3\%$) | **$78 / 122$ ($63.9\%$)** |
| Non-principal genera killed (full + trap) | — | — | **$74 / 98$ ($75.5\%$)** |
| Even-discriminant ($4 \mid D$) non-principal killed | — | — | **$57 / 57$ ($100.0\%$)** |

**Breakdown by mechanism (full genus $\overline{G}_D$ + $2$-adic Trap):**
- **Negative $D < 0$ ($62$):**
  - `T1_mod4` ($x \equiv 1 \pmod 4$, $\mu^* = 2$): $9$ ($-4, -20, -52, -68, -84, -116, -132, -148, -164$).
  - `T2_mod3` ($3 \mid D$, $\mu^* = 2$): $13$ ($-3, -15, -24, -39, -51, -87, -111, -120, -123, -159, -168, -183, -195$).
  - `T3_higher_genus` (no $4 \mid D$ mod-$4$ kill, no $3 \mid D$, yet $\mu^*(\overline{G}_D) > \log_2 3$!): **$18$**, including pure odd-prime kills **$D = -11$ ($\mu^* = 2$)**, **$D = -31$ ($\mu^* = 5/3$)**, **$D = -47$ ($\mu^* = 2$)**, **$D = -151$ ($\mu^* = 5/3$)**, **$D = -179$ ($\mu^* = 8/5$, $x_{\min} \le 31$)**, **$D = -199$ ($\mu^* = 15/8$)**, plus composites $-35, -40, -55, -56, -88, -91, -104, -115, -143, -155, -184, -187$ (all $\mu^* = 2$).
  - `T_trap2` ($\{1, 7\} \pmod 8$ Trap overriding mod-$19$ ghost): $1$ ($D = -152 = -8 \cdot 19$).
  - `T_ram49` (exact ramified mod-$49$ Hilbert symbol): $1$ ($D = -7$, $\mu^* = 5/3$, $2^5 \cdot 7^3 = 10976 > 10648 = 22^3 \implies x_{\min} \le 5$).
  - `T_inert25` (exact inert mod-$25$ Hilbert symbol): $1$ ($D = -8$, $\mu^* = 7/4$, $x_{\min} < 3$).
  - `T_inert_prim5` (primitive + inert $q = 5$): $3$ ($D = -23$ [$\mu^* = 7/4$], $D = -127$ [$\mu^* = 17/10$, $x_{\min} \le 3$], $D = -163$ [$\mu^* = 18/11$, $2^{18}\cdot 11^{11} > 34^{11} \implies x_{\min} \le 9$]).
  - **Remaining $16$ negative survivors:** $-19, -43, -59, -67, -71, -79, -83, -95, -103, -107, -119, -131, -136, -139, -167, -191$ (note $-119$ is killed for strict $\gcd(x, 119) = 1$).
- **Positive $D > 0$ ($60$):**
  - `T1_mod4`: $11$ ($12, 28, 44, 60, 76, 92, 124, 140, 156, 172, 188$).
  - `T2_mod3`: $13$ ($21, 24, 33, 57, 69, 93, 105, 120, 129, 141, 165, 168, 177$).
  - `T3_higher_genus`: $4$ ($77, 88, 152$ [$\mu^* = 2$], and **$133 = 7 \cdot 19$ [$\mu^* = 7/4$]**).
  - `T_trap2` ($\{1, 7\} \pmod 8$ Trap killing even $-1 \in G_D$!): $4$ ($8, 40, 104, 136$).
  - `T3b_strict_only` (killed if $7 \nmid x$; survives mod $49$ because $(-D/7)$ allows $-7 \equiv 42 \pmod{49}$): $2$ ($56, 161$).
  - `T4_det_12_2`: $1$ ($184 = 8 \cdot 23$, $\mu^* = 3/2$).
  - `T5_odd_neg1` (odd $D \equiv 1 \pmod 4$, sum of two squares, $-1 \in G_D$, $\mu^* = 1$): $25$ ($5, 13, 17, 29, 37, 41, 53, 61, 65, 73, 85, 89, 97, 101, 109, 113, 137, 145, 149, 157, 173, 181, 185, 193, 197$).
  - **Key structural discovery:** Not a single positive discriminant with $-1 \notin G_D$ escapes via $\mu^* \le 3/2$ without $7 \mid D$ or $8 \mid D$; **$32/35$ ($91.4\%$)** of positive discriminants outside `T5_odd_neg1` are unconditionally killed!

### 2.4 Why $D = -19$ Breaks "$-1 \notin G_D \implies \mu^* > 1$" and Why Five Mechanisms Kill the First Five Heegner Numbers `[P]`

- **The $p = 19$ Ghost Cycle:** Under $a = 1$, $f_1(x) = (3x+1)/2$ conjugates via $y = x + 1$ to $y \mapsto \frac{3}{2} y$. Modulo $19$, $3/2 \equiv 11$ has multiplicative order $3$, yielding the pure-$a=1$ $3$-cycle $7 \to 11 \to 17 \to 7 \pmod{19}$. All three residues $\{7, 11, 17\}$ lie in $\mathrm{QR}_{19}$, giving $\mu^*(G_{-19}) = 1$ despite $-1 \equiv 18 \notin \mathrm{QR}_{19}$. This single prime generates all three negative $\mu^* = 1$ cases in $|D| \le 200$: $D = -19$, $-95 = -5 \cdot 19$ (paired with $-1 \equiv 4 \in \mathrm{QR}_5$), and $-152 = -8 \cdot 19$ (which is nonetheless killed in $\mathbb{Z}$ by the $\{1, 7\} \pmod 8$ Trap!).
- **The Nine Heegner Numbers ($h(D) = 1$):**
  - **Killed unconditionally (all representations, $5/9$):** $-3$ (mod $3$, $\mu^* = 2$), $-4$ (mod $4$, $\mu^* = 2$), $-7$ (ramified mod $49$, $\mu^* = 5/3$), $-8$ (mod $8$ + inert mod $25$, $\mu^* = 7/4$), $-11$ (mod $11$ genus, $\mu^* = 2$).
  - **Killed for primitive representations ($+1 \implies 6/9$):** $-163$ ($u^2 + uv + 41v^2$, mod $163$ + inert $q = 5$, $\mu^* = 18/11$).
  - **Honest survivors ($3/9$):** $-19$ ($\mu^* = 1$), $-43$ ($\mu^* = 3/2$), $-67$ ($\mu^* = 4/3$).

---

## Pillar 3 — Legendre's Sum-of-Three-Squares $\mathcal{S}_3$ & Exact Sign-Asymmetry

### 3.1 Exact `11`-Free Bijection & Closed-Form Conditioned Entropy `[P]` + `[C]`

An odd integer $x > 0$ is a sum of three squares iff $x \not\equiv 7 \pmod 8$ (`[R: Legendre 1798]`). Let $\mathcal{S}_3 = \{x \text{ odd} : x \equiv 1, 3, 5 \pmod 8\}$.

**Theorem 3A (`[P]`):** Under the $2$-adic bijection between $\mathbb{Z}_2^{\text{odd}}$ and infinite $3x+1$ exponent words $(a_t)_{t \ge 0} \in \mathbb{Z}_{\ge 1}^\mathbb{N}$,
$$x_t \equiv 7 \pmod 8 \iff (a_t, a_{t+1}) = (1, 1).$$
Consequently, an infinite $2$-adic $3x+1$ trajectory stays in $\mathcal{S}_3$ **if and only if** its exponent word contains **zero occurrences of `11`** ($\Sigma_{\text{no-}11}$).

*Proof.* $x_t \equiv 1 \pmod 8 \iff a_t = 2$; $x_t \equiv 5 \pmod 8 \iff a_t \ge 3$; $x_t \equiv 3 \pmod 8 \iff a_t = 1$ and $x_{t+1} = (3x_t+1)/2 \equiv 1, 5 \pmod 8 \iff a_t = 1, a_{t+1} \ge 2$; $x_t \equiv 7 \pmod 8 \iff a_t = 1$ and $x_{t+1} \equiv 3, 7 \pmod 8 \iff a_t = a_{t+1} = 1$. $\square$

With $S_2(z) = \sum_{a \ge 2} z^a = z^2 / (1 - z)$, the exact transfer matrix of $\Sigma_{\text{no-}11}$ is $\begin{pmatrix} S_2(z) & z \\ S_2(z) & 0 \end{pmatrix}$ with Perron eigenvalue
$$\rho(z) = \frac{z^2 + z^{3/2}\sqrt{4 - 3z}}{2(1 - z)}, \qquad \beta(\mathcal{S}_3, 3x+1) = \inf_{0 < z < 1} \frac{\rho(z)}{z^{\log_2 3}} = \mathbf{1.4838127204}$$
at $z^* = 0.0489270165$. Exact numerical verification on the mod-$2^k$ state-space transfer matrix (`p3_three_squares_controls.c`) confirms **zero discrepancy ($0.000 \times 10^0$) across all $k = 3, 4, \dots, 10$ ($3$ to $384$ states)** `[C]`.

### 3.2 Exact Sign-Asymmetry: `3x + 1` vs `3x - 1` on $\mathcal{S}_3$ `[P]` + `[C]`

| Dynamical System | $\mu^*(\mathcal{S}_3)$ | $a=1$ fixed point in $\mathcal{S}_3$? | `(1, 2)` loop in $\mathcal{S}_3$? | Saddle $z^*$ | Conditioned $\beta$ | Bits / step ($\log_2 \beta$) |
|---|---:|---|---|---:|---:|---:|
| Unrestricted $3x+1$ | $1$ | Yes ($-1$) | Yes ($-5 \leftrightarrow -7$) | $0.36907026$ | $2.8395137305$ | $1.5056$ |
| **$3x+1$ on $\mathcal{S}_3$** | **$3/2$** | **No** ($-1 \equiv 7 \pmod 8$) | **Yes** ($-5 \leftrightarrow -7 \equiv 3, 1$) | $0.04892702$ | **$1.4838127204$** | **$0.5693$** |
| **$3x-1$ on $\mathcal{S}_3$** | **$1$** | **Yes** ($+1 \equiv 1 \pmod 8$) | **No** ($+5 \leftrightarrow +7$ hits $7$) | $0.40656285$ | **$2.1645043128$** | **$1.1140$** |
| $\{12, 2\}$ ($u^2 + 2v^2$ mod $8$) | $3/2$ | No | Yes ($-5 \leftrightarrow -7$) | $0.11893213$ | $1.4226079674$ | $0.5085$ |

Forbidding $7 \pmod 8$ cuts the entropy of $3x+1$ by **$62.2\%$** in bits/step, whereas on $3x-1$ the exact same Legendre set $\mathcal{S}_3$ retains **$1.96\times$ as many bits/step** ($1.1140$ vs $0.5693$) because $+1 \equiv 1 \pmod 8 \in \mathcal{S}_3$ permits arbitrary `111...` runs while $-1 \equiv 7 \pmod 8 \notin \mathcal{S}_3$ bans `11` completely.

### 3.3 Canonical `3x + 1` Glides & Global Streak Statistics `[C]`

Across all odd $x_0 \le 200{,}000$ ($4{,}041{,}077$ odd steps), $7 \pmod 8$ occurs at **$26.0377\%$** (close to Haar $25.00\%$), with maximum consecutive $\mathcal{S}_3$-streak $= 41$ ($x_0 = 62{,}079$), maximum pure $u^2+v^2$ prefix $= 11$ ($x_0 = 165{,}685$), $u^2+2v^2 = 9$ ($x_0 = 92{,}033$), $u^2+3v^2 = 7$ ($x_0 = 70{,}401$). Remarkably, record-high canonical glides are strongly **enriched** in $7 \pmod 8$ ($34\%\text{--}41\%$) because long upward climbs require `11...` runs, which occur exclusively at $7 \pmod 8$:

| Start $x_0$ | Odd steps | Hits $7 \pmod 8$ | Rate | Max $\mathcal{S}_3$ streak | Max $u^2+v^2$ | Max $u^2+2v^2$ | Max $u^2+3v^2$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $27$ | $41$ | $14$ | $34.15\%$ | $6$ | $5$ | $2$ | $4$ |
| $703$ | $62$ | $22$ | $35.48\%$ | $15$ | $3$ | $3$ | $2$ |
| $9{,}663$ | $66$ | $27$ | $40.91\%$ | $13$ | $5$ | $4$ | $4$ |
| $77{,}031$ | $129$ | $48$ | $37.21\%$ | $8$ | $7$ | $3$ | $3$ |
| $837{,}799$ | $195$ | $71$ | $36.41\%$ | $11$ | $5$ | $4$ | $4$ |
| $8{,}400{,}511$ | $256$ | $98$ | $38.28\%$ | $16$ | $5$ | $4$ | $4$ |
| $63{,}728{,}127$ | $357$ | $127$ | $35.57\%$ | $22$ | $4$ | $3$ | $2$ |

### 3.4 Gate-0 Controls: Real Cycles in `3x - 1`, `3x + 5`, `5x + 1`, and `3x ± d` Census `[C]`

Scanning all odd $d \in [1, 99]$ with $3 \nmid d$ for both $3x + d$ and $3x - d$ (starts $\le 15{,}000$, and $\le 50{,}000$ for $3x-1$, $3x+5$, $5x+1$) finds **$307$ distinct positive odd cycles** of $3x \pm d$ (**$115$ primitive** $\gcd(x, d) = 1$, **$109$ nontrivial primitive** with length $> 1$), confirming that our $3x+1$ kills genuinely rely on the exact arithmetic of $3x+1$ rather than trivial tautologies:

- **`3x - 1`:** Fixed point $1$ lies in all four forms; nontrivial cycles $5 \leftrightarrow 7$ (hits $7 \pmod 8$) and $17 \to 25 \to 37 \to 55 \to 41 \to 61 \to 91$ (five of seven elements are $1 \pmod 4$, broken by $55 \equiv 7, 91 \equiv 3 \pmod 8$) avoid all four forms.
- **`3x + 5`:** Because $3x + 5 \equiv 2 \pmod 3$ flips parity of $a(x)$ on $1 \pmod 3$ from even to **odd**, the Loeschian kill breaks and **`19 -> 31 -> 49 -> 19`** ($19 = 4^2+3\cdot 1^2, 31 = 2^2+3\cdot 3^2, 49 = 7^2$) is a genuine nontrivial cycle wholly inside $\{u^2 + 3v^2\}$! Similarly `3x + 59` exhibits the $6$-cycle `181 -> 301 -> 481 -> 751 -> 289 -> 463 -> 181` wholly inside $\{u^2 + 3v^2\}$ (`5` nontrivial primitive `3x ± d` cycles in total lie inside $\{u^2 + 3v^2\}$).
- **`3x + 17` & `3x + 97`:** Even though $d \equiv 1 \pmod 4$ still forces $a \ge 2$ on $1 \pmod 4$, Lemma 1.1 only bounds $x_{\min} \le d / (2^{\mu^*} - 3) = d$, permitting genuine nontrivial cycles wholly inside $\{u^2 + v^2\}$: **`1 -> 5`** for $3x+17$, and **`13 -> 17 -> 37 -> 13`** ($a = 3, 2, 4$) for $3x+97$!
- **`5x + 1`:** Exhibits TWO genuine nontrivial cycles wholly inside $\{u^2 + 2v^2\}$: **`1 -> 3 -> 1`** ($1, 3 \in u^2+2v^2$ and $u^2+3v^2$) and **`17 -> 43 -> 27 -> 17`** ($17 = 3^2+2\cdot 2^2, 43 = 5^2+2\cdot 3^2, 27 = 3^2+2\cdot 3^2$), plus `13 -> 33 -> 83 -> 13` wholly inside $\mathcal{S}_3$.
- **Full `3x ± d` nontrivial primitive census ($109$ cycles):** $2$ in $u^2+v^2$, $0$ in $u^2+2v^2$, $5$ in $u^2+3v^2$, and $12$ in $\mathcal{S}_3$.

---

## Pillar 4 — Representation Density, Lag-1 Correlations & Honest Global Barrier

### 4.1 Exact Landau–Ramanujan Scaling & One-Step Lag-1 Dynamics `[C]` + `[P]`

By exact sieve up to $N = 2 \times 10^6$ (`p4_density_sieve.c`), the density of binary quadratic-form values among odd coprime-to-$6$ integers decays as $c_Q / \sqrt{\log X}$ (`[R: Landau 1908]`), with empirical constants $c_Q \approx 1.0274$ ($u^2+v^2$), $0.8728$ ($u^2+2v^2$), $0.9645$ ($u^2+3v^2$) at $X = 2\times 10^6$, while $\mathcal{S}_3$ holds constant at exact $75.00\%$.

Evaluating exact one-step transitions $x \mapsto T(x)$ over all $N = 333{,}332$ odd coprime-to-$6$ integers $x \in [5, 10^6]$ (all $T(x) \le 1.5\times 10^6$) exposes three exact algebraic dynamical correlations:

| Form $Q$ | $P(x \in Q)$ | $P(T(x) \in Q)$ | $P(T(x) \in Q \mid x \in Q)$ | Lag-1 Ratio | Exact Analytic Mechanism (`[P]`) |
|---|---:|---:|---:|---:|---|
| $u^2 + v^2$ (all) | $27.65\%$ | $28.02\%$ | $27.82\%$ | $0.9927\times$ | $1 \pmod 4 \implies a=2$, next $x$ uniform mod $4$ |
| $u^2 + v^2$ (prim) | $26.36\%$ | $26.70\%$ | $26.17\%$ | $0.9802\times$ | Weak inert-prime repulsion ($p \equiv 3 \pmod 4$) |
| $u^2 + 2v^2$ (all) | $23.48\%$ | $23.79\%$ | $21.85\%$ | **$0.9184\times$** | Inert repulsion ($p \equiv 5, 7 \pmod 8$, esp. $3 \to 0 \pmod 5$) |
| $u^2 + 2v^2$ (prim) | $21.48\%$ | $21.74\%$ | $19.29\%$ | **$0.8871\times$** | $\prod_{p \equiv 5,7 (8)} (1 - (p-1)^{-2}) \approx 0.896$ |
| $u^2 + 3v^2$ (all) | $25.96\%$ | **$17.85\%$** | $16.92\%$ | $0.9481\times$ | **Mod-$3$ drop:** $P(T(x) \equiv 1 (3)) = \sum_{j\ge 1} 2^{-2j} = 1/3$ vs $1/2$ ($\times 2/3$!) |
| $u^2 + 3v^2$ (prim) | $24.18\%$ | $16.60\%$ | $15.23\%$ | $0.9175\times$ | Mod-$3$ $2/3$ drop + inert repulsion ($p \equiv 2 \pmod 3$) |
| **$\mathcal{S}_3$ (3 squares)** | **$75.00\%$** | **$75.00\%$** | **$83.33\%$** | **$1.1111\times$** | **Exact Haar persistence:** $\frac{1}{3}(\frac{3}{4} + 1 + \frac{3}{4}) = \frac{5}{6}$, ratio $\frac{5/6}{3/4} = \frac{10}{9}$! |

*(Control check on $200{,}000$ genuine $3x+1$ orbit steps: $\mathcal{S}_3$ reproduces the exact persistence ratio $1.1050\times$ [$82.50\%$ vs $74.66\%$], while binary forms show elevated raw rates [$u^2+v^2$: $38.1\%$] purely due to small-integer tail concentration near $1, 5, 13, 17, 25$, where $1/\sqrt{\log x}$ is large.)*

### 4.2 Honest Global Barrier `[P]` + `[H]`

Why does quadratic-form representation rigidity NOT solve the full $3x+1$ conjecture?
1. **Zero-density ceiling for binary forms:** Every fixed binary quadratic form of discriminant $D$ represents only $O(X / \sqrt{\log X})$ integers up to $X$. Even taking the union of all $78$ killed fundamental discriminants in $|D| \le 200$ covers $o(X)$ integers, and typical Collatz orbits mix across discriminants at every step (longest pure binary-form prefix up to $x_0 = 2\times 10^5$ is only $7\text{--}11$ steps).
2. **Positive-density survival of ternary forms ($\mathcal{S}_3$):** The moment we move to a positive-density quadratic form — Legendre's $u^2 + v^2 + w^2$ ($75\%$ of odd integers) — the $2$-adic obstruction $-5 \leftrightarrow -7 \equiv 3, 1 \pmod 8$ sits inside $\mathcal{S}_3$, capping $\mu^*(\mathcal{S}_3) = 3/2 < \log_2 3$ and leaving a rich `11`-free subshift with $\beta(\mathcal{S}_3) = 1.4838 > 1$ (and positive lag-$1$ persistence $10/9$). Killing cycles inside $\mathcal{S}_3$ alone would still require bridging a gap from $\beta = 1.4838$ down past Rhin's $1.0799$.

---

## Brutally Honest Verdict: What Survived vs. What Was Killed

| Claim / Hypothesis Tested | Verdict | Evidence & Scope |
|---|---|---|
| Elementary $1$-line genus kills for $u^2+v^2$ and $u^2+3v^2$ | **SURVIVED (`[P]`)** | Proved unconditionally for all $D \equiv 12 \pmod{16}$ and all $3 \mid D$ principal genera. |
| Deterministic $\{12, 2\}$ + inert-prime collapse of $u^2 + 2v^2$ | **EXCEEDED EXPECTATIONS (`[P]`)** | Needed **zero** Baker/Rhin/Barina and only **one** inert prime ($p = 5$): mod $40$ locks primitive orbits to $a = 2$ in $\le 3$ steps; mod $200$ kills **all** general $u^2+2v^2$ unconditionally via $\mu^* = 7/4$ ($10368 > 10000$). |
| Inert primes $p \neq 5$ collapsing $\{12, 2\}$ below Rhin $1.0799$ | **KILLED (`[C]`)** | Every inert prime $p \in \{7, 13, 23, 29, 31, 37, 47\}$ leaves $\mu^* = 3/2$; pairs $\{7, 13\}, \{13, 23\}$ drop $\beta$ only to $1.176\text{--}1.179 > 1.0799$. Only $p = 5$ collapses $\{12, 2\}$. |
| Universal $2$-adic kill of even fundamental discriminants ($4 \mid D$) | **NEW DISCOVERY (`[P]` + `[C]`)** | $5/6$ of all $2$-adic genus classes (including $\{1, 7\} \pmod 8$, killing $D = 8$, $u^2 - 2v^2$) and **$57/57$ ($100\%$)** of even non-principal genera in $|D| \le 200$ are killed by mod-$8$ arithmetic alone. |
| Hilbert-reciprocity $-1 \notin G_D$ for all $D < 0$ | **SURVIVED (`[P]` + `[C]`)** | Proved in $2$ lines; verified $122/122$. Kills $66.1\%$ of $D < 0$ at full genus + trap ($74.2\%$ with mod-$49$/$q=5$), including **first $5$ Heegner numbers** unconditionally plus Euler's **$D = -163$** (primitive). |
| "$-1 \notin G_D \implies \mu^*(G_D) > 1$" | **KILLED (`[P]` + `[C]`)** | Refuted by $D = -19$ (and $-95, -152$): $7 \to 11 \to 17 \to 7 \pmod{19}$ is a pure-$a=1$ cycle completely inside $\mathrm{QR}_{19}$ even though $-1 \notin \mathrm{QR}_{19}$. |
| Legendre $\mathcal{S}_3$ (`7 mod 8`-free) entropy collapse below $1$ | **KILLED (`[P]` + `[C]`)** | Exact bijection to `11`-free subshift gives $\beta(\mathcal{S}_3, 3x+1) = 1.4838127204 > 1$ and $\mu^* = 3/2$; however, proved a sharp $62.2\%$ entropy-bit drop vs unrestricted Collatz and $1.96\times$ sign-asymmetry vs $3x-1$. |

---

## Reproducibility & Verification Artifacts

All computations are reproduced cleanly under `ulimit -v 240000` and `timeout 12s` via `replay.sh` (exit code `0`, zero compiler warnings under `gcc -O2 -Wall -Wextra -Werror -std=c11`):
- `p1_p2_atlas.c`: Exact Tarjan SCC + `__int128` Karp solver for Pillar 1B, all $122$ fundamental discriminants $|D| \le 200$, all $98$ non-principal genera, ramified mod-$49$ lifts, and inert-prime lifts.
- `p3_three_squares_controls.c`: Exact mod-$2^k$ transfer matrices ($k = 3 \dots 10$), canonical glides & global streak scan ($x_0 \le 200{,}000$), and complete $3x \pm d$ ($|d| < 100$) + $5x+1$ Gate-0 cycle census.
- `p4_density_sieve.c`: Exact representation sieve ($N = 2\times 10^6$), Landau–Ramanujan scaling, and exact lag-$1$ transition statistics.
- `verify_exact.py`: Independent exact Python `Fraction` cross-verification of all $122$ rows of `atlas_p2.tsv` ($0$ mismatches), exact integer certificates, and non-$5$ inert-prime $\beta_{\{12,2\}}$ table.
