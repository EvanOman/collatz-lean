# Wave 158A — Continent 297 (Test 324) & Continent 298 (Test 325): Zaremba / Van der Corput Monna / QMC Discrepancy & Monster Moonshine $j$-Invariant / Ramanujan Mock Theta / Serre Lacunary Eta-Powers

> **Wave Status:** Stage-1 Fast-Kill, Exact Proofs & Independent Zero-Float Replay Verification (`0` LOC Lean per `docs/METHODOLOGY.md`; Candidate Dossier `#115` queued for Stage-2 cross-model refereeing).
> - **Part I — Continent 297 (`Elimination Filter Test 324`):** Exact Zaremba bounded-partial-quotient CF laws (`0/1,000,000` errors), refutation of single-step $x_t$ bound for $Z_{\mathrm{std}}$ rescued by universal sharp output bound $x_{t+1} \le 3B+2$ unconditionally killing all divergent `3x+1` orbits for all $B < \infty$ & all cycles with $Z_{\mathrm{std}} \le 5\text{M}$ zero-Barina / $2^{70}-1$ Barina (vs `229/404` $50$-Zaremba real cycles), exact rational Van der Corput / Monna $\phi_2$ Haar lag-1 correlations (`+7/27`, `+7/27`, `-32/189`, `-127/975`) + `11\times` $\phi_3$ stationary jump, & super-random QMC discrepancy on `{\log_2 x_t}` at Ostrowski convergent $q_8=665$ (`37.4\times` below MC, `84.5\times` below base-10 Benford; `15/15` high-$x_{\min}$ long real cycles beat MC by `3.09\times` mean, `6.04\times` on `3x+29, K=41`). Independently replay-verified (`EXIT 0`, `4.39 s`).
> - **Part II — Continent 298 (`Elimination Filter Test 325`):** Monster Moonshine $j$-invariant coefficients $c(x_t)$ (`N=100,000`, `0` errors across 6 moduli: Lehner divisibility, Atkin–O'Brien $c(13k)\equiv -\tau(k)\pmod{13}$, Kolberg $c(n)\equiv 20\sigma_3(n)\pmod{64}$ refuting naive $v_2=1,2$ claims, & unconditional kills for $2\nmid c$, $4\nmid c$ on `3x+1` and $27\nmid c$ on `3x-1`), Ramanujan 3rd-order mock theta functions (refuting lacunary parity of $\alpha,\phi$, certifying lacunary parity of $\psi$ & $2\mid\omega(2k+1)$ universally, & proving unconditional 3-map kill of $4\nmid\omega(x_t)$ on `3x+1, 3x-1, 3x+5`), Serre–Macdonald's 9 lacunary Dedekind eta-powers (`0` CM errors, proving **4-map $\eta^8$ kill** & `3x+1` $\eta^3$ kill), & complete `404`-cycle + `3` `5x+1` atlas (`0` unknown overflows across all `34` rows). Independently replay-verified (`EXIT 0`, `8.24 s`).

---

## PART I — Continent 297 (Elimination Filter Test 324)

# Wave 158A-A — Continent 297 (Elimination Filter Test 324)

**Domain:** Quasi-Monte Carlo Discrepancy ($D_N^*$), Van der Corput / Radical-Inverse Monna Dynamics ($\phi_2, \phi_3, \phi_5$), Zaremba Bounded-Partial-Quotient Rigidity ($B$-Zaremba Step Kills), and Erdős–Turán / Zinterhof Diaphony of Collatz Orbits.

**Epistemic Legend:** `[P]` rigorously proved theorem; `[C]` exact computational certification (`0` errors); `[R]` explicit refutation / sharp counterexample; `[H]` honest epistemic barrier.

**Reproducible Replay Suite:** `replay.sh` compiles (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`) and executes `p1_zaremba_rigidity.c`, `p2_vandercorput_monna.c`, `p3_qmc_discrepancy.py`, and `p4_404_cycles_qmc.c` under `(ulimit -v 240000 && timeout 12s ...)`, completing all 4 stages in **4.39 s** with exit code **`0`**.

---

## Executive Summary of Headline Results

1. **Exact Closed-Form Step Continued Fractions & All-$B$ Unconditional $B$-Zaremba Kill (`[P]`+`[C]`+`[R]`):**
   - Derived exact canonical simple continued fractions $[c_0; c_1, \dots, c_m]$ of $p_t / q_t = \max(x_t, x_{t+1})/\min(x_t, x_{t+1})$ for **all** $a_t \ge 1$ on `3x+1`, `3x-1`, `3x+5`, and `5x+1`, certified with **`0` mismatches across `1,000,000` odd steps** (`250,000` per map, $x < 500{,}000$; `p1_zaremba_rigidity.c`).
   - **Sharp Refutation `[R]` (Standard vs. Full Zaremba):** Under standard Zaremba $Z_{\mathrm{std}} = \max_{i \ge 1} c_i$ (excluding $c_0 = \lfloor p_t/q_t \rfloor$), a single $B$-Zaremba downward step does **not** bound $x_t$: for every $k \ge 2$, $x_t = (2^{2k}-1)/3 \to 1$ has $Z_{\mathrm{std}} = 0$ (while $Z_{\mathrm{full}} = x_t$), and $x_t = (5 \cdot 2^{2k+1}-1)/3 \to 5$ has $Z_{\mathrm{std}} = 2$.
   - **Universal Output Bound & Unconditional Divergent Kill `[P]`:** Despite unbounded $x_t$, **every** `3x+1` step with $Z_{\mathrm{std}}(x_t) \le B$ unconditionally forces $x_{t+1} \le 3B + 2$ (sharp: $3B+2$ attained for odd $B \ge 3$; $3B+1$ for even $B \ge 4$). Hence for **every finite $B \ge 0$**, **zero divergent `3x+1` orbits** can remain $B$-Zaremba (even eventually). Under $Z_{\mathrm{full}} \le B$, a single step bounds **both** $x_{t+1} \le 3B+2$ and $x_t \le 3B^2 + 4B + 1$.
   - **Cycle Kills `[P]`+`[C]`:** At the minimum element $x_{\min} > 1$ of any nontrivial `3x+1` cycle, $a_t = 1$ is forced, giving $Z_{\mathrm{std}}(C) \ge (x_{\min}-1)/2$. Self-contained zero-Barina convergence verification of all odd $x \le 10{,}000{,}001$ kills all nontrivial cycles with $Z_{\mathrm{std}}(C) \le 5{,}000{,}000$; Barina (2025, $x_{\min} > 2^{71}$) extends this to $Z_{\mathrm{std}}(C) \le 2^{70} - 1 \approx 1.18 \times 10^{21}$. By contrast, **Gate-0** hits abound: `5x+1` has a $Z_{\mathrm{std}} = 0$ cycle ($1 \to 3 \to 1$), and `3x-1` ($5 \to 7 \to 5$) and `3x+5` ($19 \to 31 \to 49 \to 19$) both admit $Z_{\mathrm{std}} = Z_{\mathrm{full}} = 2$ cycles.

2. **Exact Monna Step Identities & Exact Rational $\phi_2$ Haar Lag-1 Correlations (`[P]`+`[C]`):**
   - Proved and certified (`500,000` odd steps, error $\le 4.4 \times 10^{-16}$; `p2_vandercorput_monna.c`) the exact base-$q_0$ Monna contractions $\phi_3(3x+1) = \frac{1}{3} + \frac{1}{3}\phi_3(x)$, $\phi_3(3x-1) = 1 + \frac{1}{3}\phi_3(x) - 4 \cdot 3^{-(v_3(x)+2)}$, $\phi_5(5x+1) = \frac{1}{5} + \frac{1}{5}\phi_5(x)$, and the exact base-$2$ expansion $\phi_2(x_{t+1}) = 2^{a_t}\phi_2(q_0 x_t + d)$ (`0.000e+00` error across all 4 maps).
   - **Exact Rational Lag-1 $\phi_2$ Haar Correlations `[P]`+`[C]`** (solved via finite-state $2$-adic carry Markov chains, verified over `500,000` independent 60-bit odd seeds per map):
     - `3x+1`: $+\frac{7}{27} = +0.259259$ (empirical: $+0.2582$)
     - `3x-1`: $+\frac{7}{27} = +0.259259$ (empirical: $+0.2562 / +0.2603$)
     - `3x+5`: $-\frac{32}{189} = -0.169312$ (empirical: $-0.1693$) — **exact sign flip!**
     - `5x+1`: $-\frac{127}{975} = -0.130256$ (empirical: $-0.1311 / -0.1296$)
   - **Base-3 Stationary Correlation Jump `[P]`+`[C]`:** On `3x+1`, the $3$-adic exclusion of $0 \bmod 3$ maps $\phi_3(x_{t+1})$ into $[1/3, 2/3)$ with probability $1/3$ and $[2/3, 1)$ with probability $2/3$ ($\mathbb{E}[\phi_3] = 13/18$), causing $\operatorname{Corr}(\phi_3(x_t), \phi_3(x_{t+1}))$ to jump **11×** from $+0.0235$ ($t = 0 \to 1$, empirical $+0.0254$) to $+0.2686$ (stationary $t \ge 1$, empirical $+0.2710$).
   - **Base-3 Cylinder Trichotomy `[P]`+`[R]`:** On `3x+1`, $\phi_3 \in [0, 1/3)$ is killed in 1 step; $\phi_3 \in [1/3, 2/3)$ forces $a_t$ even ($\ge 2$, monotone contraction, unconditionally killed); $\phi_3 \in [2/3, 1)$ forces $a_t$ odd and is **not** killed by monotonicity (confirmed by 8 positive/negative real `3x+d` cycles confined to a single $\phi_3$ third).

3. **Super-Random Base-2 QMC Scaling, Exact Ostrowski Dips & Sharp Base-2 vs. Base-10 Dichotomy (`[P]`+`[C]`):**
   - Proved the **Collatz Kronecker QMC Lock `[P]`:** because $2^{a_t}$ drops out identically modulo $1$ under $\log_2$, $\{\log_2 x_t\}$ tracks $\{u_0 + t \log_2 q_0\}$ to within $\Delta_N = \sum_{j=0}^{N-1} \log_2(1 + d/(q_0 x_j))$, yielding $|D_N(\{\log_2 x_t\}) - D_N(\text{Kron})| \le \Delta_N$.
   - On high-altitude `3x+1` ($x_0 \sim 2^{450}$, $x_{\min} \sim 2^{231}$, $\Delta_{665} = 1.46 \times 10^{-70}$; `p3_qmc_discrepancy.py`), at the Ostrowski convergent $N = q_8 = 665$ of $\log_2 3$, $D_{665}^*(\{\log_2 x_t\}) = 0.000867$ ($N D_N^* = 0.577$) — **`37.4×` lower than Monte Carlo** (`0.03244`) and **`84.5×` lower than base-10 Benford** $\{\log_{10} x_t\}$ (`0.07331`), with Zinterhof diaphony **`50.1×` lower** (`0.00273` vs `0.13681`). Erdős–Turán Weyl sums satisfy $W_{665}(1) < 10^{-6}$ while spiking resonantly to $W_{665}(665) = 0.9971$.
   - On escaping `5x+1` ($x_0 \sim 2^{60}$, $N = 1000$), exact Ostrowski dips occur at the true continued-fraction denominators $q_n = [1, 3, 28, 59, 146, 643]$ of $\log_2 5$ (refuting semiconvergent approximations), reaching **`24.4×` lower** discrepancy than Monte Carlo at $N = q_5 = 643$ ($N D_N^* = 0.996$).
   - **Sharp Base-2 vs. Base-10 Dichotomy `[C]`:** Base-10 $\{\log_{10} x_t\}$ receives a stochastic shift $-a_t \log_{10} 2 \pmod 1$ at every step, destroying the Kronecker lock and forcing Monte Carlo $O(N^{-1/2})$ scaling.

4. **Complete `404`-Cycle (`3x+d`) + `3` `5x+1`-Cycle Zaremba, Monna & QMC Atlas (`[C]`):**
   - Recovered all **`404`** primitive nontrivial positive `3x+d` cycles (`|d| <= 299`, odd, $3 \nmid d$, `5,943` elements, $\max K = 89$, $\max x = 2{,}277{,}097$) + **`3`** primitive `5x+1` cycles (`p4_404_cycles_qmc.c`).
   - **`401/404` (`99.3%`)** of real `3x+d` cycles are $1000$-Zaremba; **`229/404` (`56.7%`)** are $50$-Zaremba; **`9/404` (`2.2%`)** have $Z_{\mathrm{std}} \le 2$; **`4/404`** have $Z_{\mathrm{std}} = 0$.
   - **Exact Cycle Drift Identity `[P]`:** For every positive `3x+d` cycle ($d > 0$), $\Delta_C = \sum_{t=0}^{K-1} \log_2(1 + d/(3x_t)) = S - K\log_2 3$. Consequently, **15/15 (`100%`)** high-$x_{\min}$ long cycles ($K \ge 20, x_{\min} \ge 1000$) beat matched Monte Carlo, with mean **`3.09×`** $D_K^*$ suppression (`3.08×` diaphony suppression). The #1 QMC cycle in the entire corpus is `3x + 29` ($x_{\min} = 7{,}055$, $K = 41 = q_5$, $\Delta_C = 65 - 41\log_2 3 = 0.01654$), achieving $D_{41}^*(\{\log_2 x_t\}) = 0.02170$ (**`6.04×` below Monte Carlo**, **`3.83×` below base-10**).

---

## Part 1: Exact Zaremba Bounded-Partial-Quotient Laws & Unconditional All-$B$ Kill

### 1.1 Exact Closed-Form Step Continued Fractions (`[P]`+`[C]`)

For any odd accelerated step $q_0 x_t + d = 2^{a_t} x_{t+1}$, let $p_t = \max(x_t, x_{t+1})$, $q_t = \min(x_t, x_{t+1})$, and write its canonical simple continued fraction $p_t / q_t = [c_0; c_1, \dots, c_m]$ ($c_m \ge 2$ for $m \ge 1$; $m = 0$ if $q_t \mid p_t$). Define both:
$$Z_{\mathrm{std}}(x_t) := \max_{1 \le i \le m} c_i \;\; (= 0 \text{ if } m = 0), \qquad Z_{\mathrm{full}}(x_t) := \max_{0 \le i \le m} c_i.$$

**Theorem 1.1 (`[P]`, Exact Step CF Law on `3x+1`).** For every odd $x_t \ge 1$ with $3x_t + 1 = 2^{a_t} x_{t+1}$:
1. **Upward step ($a_t = 1$, $x_t \equiv 3 \pmod 4$):**
   $$\frac{x_{t+1}}{x_t} = \frac{3x_t + 1}{2x_t} = \begin{cases} [1; 1, 2] & (x_t = 3), \\ \left[1; 1, 1, \dfrac{x_t - 1}{2}\right] & (x_t \ge 7). \end{cases}$$
   *Proof:* $\frac{3x+1}{2x} = 1 + \frac{x+1}{2x}$, $\frac{2x}{x+1} = 1 + \frac{x-1}{x+1}$, $\frac{x+1}{x-1} = 1 + \frac{2}{x-1}$, and since $x \equiv 3 \pmod 4$ with $x \ge 7$, $\frac{x-1}{2} \ge 3$ is an integer. $\square$
2. **Even downward step ($a_t = 2k \ge 2$, $Q = (2^{a_t}-1)/3$, $x_{t+1} \equiv 1 \pmod 6$):**
   $$\frac{x_t}{x_{t+1}} = \begin{cases} [Q] & (x_{t+1} = 1), \\ \left[Q; 3, \dfrac{x_{t+1} - 1}{3}\right] & (x_{t+1} \ge 7). \end{cases}$$
   *Proof:* $2^{a_t} = 3Q + 1$ and $x_{t+1} = 3r + 1$ ($r$ even) imply $x_t = Q x_{t+1} + r$, so $\frac{x_t}{x_{t+1}} = Q + \frac{r}{3r+1} = [Q; 3, r]$ whenever $r \ge 2$, and $[Q]$ when $r = 0$. $\square$
3. **Odd downward step ($a_t = 2k+1 \ge 3$, $Q = (2^{a_t}-2)/3$, $x_{t+1} \equiv 5 \pmod 6$):**
   $$\frac{x_t}{x_{t+1}} = \begin{cases} [Q; 1, 1, 2] & (x_{t+1} = 5), \\ \left[Q; 1, 1, 1, \dfrac{x_{t+1} - 2}{3}\right] & (x_{t+1} \ge 11). \end{cases}$$
   *Proof:* $2^{a_t} = 3Q + 2$ and $x_{t+1} = 3s + 2$ ($s \ge 1$ odd) imply $x_t = Q x_{t+1} + (2s+1)$, and $\frac{3s+2}{2s+1} = 1 + \frac{s+1}{2s+1}$, $\frac{2s+1}{s+1} = 1 + \frac{s}{s+1}$, $\frac{s+1}{s} = 1 + \frac{1}{s}$, giving $[Q; 1, 1, 1, s]$ for $s \ge 3$ and $[Q; 1, 1, 2]$ for $s = 1$. $\square$

Analogous closed forms hold for `3x-1` (upward $[1; 2, (x-1)/2]$; even $a \ge 2$: $[Q; 2, 1, (y-2)/3]$ for $y \ge 11$; odd $a \ge 3$: $[Q; 1, 2, (y-1)/3]$ for $y \ge 7$), `5x+1` (upward $a=1$: $[2; 1, 1, (x-1)/2]$; upward $a=2$: $[1; 3, 1, (x-3)/4]$ for $x \ge 15$; downward $a \ge 3$ periodic mod 4 in $a$ with final quotient $\lfloor y/5 \rfloor$), and `3x+5` (exact residue-mod-5 tails on $\lfloor (x-5)/10 \rfloor$ and $\lfloor (y-5)/15 \rfloor$ or $\lfloor (y-10)/15 \rfloor$).

**Computational Certification (`[C]`, `p1_zaremba_rigidity.c`):**
- `3x+1`: `250,000` odd steps ($x < 500{,}000$) — **`0` CF mismatches**, **`0` violations of $x_{t+1} \le 3 Z_{\mathrm{std}} + 2$**.
- `3x-1`: `250,000` odd steps — **`0` CF mismatches**.
- `3x+5`: `250,000` odd steps — **`0` CF mismatches**.
- `5x+1`: `250,000` odd steps — **`0` CF mismatches**.

### 1.2 Sharp Refutation (`[R]`) & Unconditional All-$B$ Global Kill (`[P]`+`[C]`)

**Refutation 1.2 (`[R]`, Single-Step $Z_{\mathrm{std}}$ Does NOT Bound $x_t$).** On downward steps ($a_t \ge 2$), $Z_{\mathrm{std}}(x_t)$ depends *only* on $x_{t+1}$, never on $a_t$ or $x_t$. Hence $\sup\{x_t : Z_{\mathrm{std}}(x_t) \le B\} = \infty$ for every $B \ge 0$:
- $x_t = (2^{2k}-1)/3 \in \{5, 21, 85, 341, 1365, 5461, 21845, \dots\} \to 1$ has **$Z_{\mathrm{std}}(x_t) = 0$** while $Z_{\mathrm{full}}(x_t) = x_t$.
- $x_t = (5 \cdot 2^{2k+1}-1)/3 \in \{13, 53, 213, 853, 3413, 13653, \dots\} \to 5$ has **$Z_{\mathrm{std}}(x_t) = 2$** while $Z_{\mathrm{full}}(x_t) = (2^{2k+1}-2)/3 \to \infty$.

**Theorem 1.3 (`[P]`, Universal Output Bound & Unconditional All-$B$ $B$-Zaremba Kill).**
1. **Universal single-step output bound:** Every `3x+1` step with $Z_{\mathrm{std}}(x_t) \le B$ satisfies:
   $$x_{t+1} \le \begin{cases} 1 & (B \in \{0, 1\}), \\ 5 & (B = 2), \\ 3B + 2 & (B \ge 3 \text{ odd}), \\ 3B + 1 & (B \ge 4 \text{ even}). \end{cases}$$
   *Proof:* Check all three cases of Theorem 1.1: if $a_t = 1$, $Z_{\mathrm{std}} \le B \implies x_t \le \max(3, 2B+1) \implies x_{t+1} = (3x_t+1)/2 \le \max(5, 3B+2)$; if $a_t \ge 2$ even, $x_{t+1} = 1$ or $(x_{t+1}-1)/3 \le B \implies x_{t+1} \le 3B+1$; if $a_t \ge 3$ odd, $x_{t+1} = 5$ or $(x_{t+1}-2)/3 \le B \implies x_{t+1} \le 3B+2$. Parity of $x_{t+1}$ sharpens even $B \ge 4$ to $3B+1$. $\square$
2. **Single-step $Z_{\mathrm{full}}$ bound:** If $Z_{\mathrm{full}}(x_t) \le B$, then $Q \le B$ forces $2^{a_t} \le 3B+2$ and $x_{t+1} \le 3B+2$, hence **both** $x_{t+1} \le 3B+2$ and $x_t = (2^{a_t}x_{t+1}-1)/3 \le 3B^2 + 4B + 1$.
3. **Unconditional divergent-orbit kill (all finite $B \ge 0$):** Any `3x+1` orbit staying $B$-Zaremba under $Z_{\mathrm{std}}$ (or $Z_{\mathrm{full}}$) for all $t \ge t_0$ satisfies $x_t \le 3B+2$ for every $t \ge t_0 + 1$. Therefore **zero divergent `3x+1` orbits** can stay $B$-Zaremba for any finite $B$.
4. **Sharp cycle lower bound:** At the minimum element $x_{\min} > 1$ of any nontrivial `3x+1` cycle $C$, the step leaving $x_{\min}$ must satisfy $x_{t+1} \ge x_{\min} > 1$, forcing $a_t = 1$. By Theorem 1.1(1), $Z_{\mathrm{std}}(C) \ge Z_{\mathrm{std}}(x_{\min}) = (x_{\min} - 1)/2$ (for $x_{\min} \ge 7$; $2$ for $x_{\min}=3$).
   - **Elementary zero-Barina kill (`[C]`):** Direct strong-induction verification in `p1_zaremba_rigidity.c` certifies that every odd $x \le 10{,}000{,}001$ descends strictly below $x$ (converges to $1$), proving **zero nontrivial `3x+1` cycles with $Z_{\mathrm{std}}(C) \le 5{,}000{,}000$** without external theorems.
   - **Barina 2025 kill (`[P]`):** Using $x_{\min} > 2^{71}$, **zero nontrivial `3x+1` cycles exist with $Z_{\mathrm{std}}(C) \le 2^{70} - 1 = 1{,}180{,}591{,}620{,}717{,}411{,}303{,}423$**.

| $B$ | Exact $\max x_{t+1}$ ($Z_{\mathrm{std}} \le B$) | Bound $3B+2$ | Exact $\max x_t$ ($Z_{\mathrm{full}} \le B$) | Smallest non-$B$ $x>1$ ($Z_{\mathrm{std}}$) | Smallest non-$B$ $x>1$ ($Z_{\mathrm{full}}$) | Full-orbit count ($x_0 < 10^4$, $Z_{\mathrm{std}}$ / $Z_{\mathrm{full}}$) |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 2 | 0 | 3 | 3 | 6 / 0 |
| 1 | 1 | 5 | 1 | 3 | 3 | 6 / 0 |
| 2 | 5 | 8 | 13 | 7 | 5 | 12 / 0 |
| 3 | 11 | 11 | 29 | 11 | 5 | 12 / 0 |
| 5 | 17 | 17 | 69 | 15 | 15 | 34 / 11 |
| 10 | 31 | 32 | 309 | 23 | 21 | 49 / 21 |
| 20 | 61 | 62 | 629 | 43 | 21 | 76 / 36 |
| 50 | 151 | 152 | 6,357 | 103 | 85 | 119 / 84 |
| 100 | 301 | 302 | 25,685 | 203 | 203 | 194 / 177 |

*(For $B \ge 3$, the smallest non-$B$-Zaremba odd integer under $Z_{\mathrm{std}}$ is exactly $2B+3$ for even $B$ and $2B+5$ for odd $B$ — the smallest $x \equiv 3 \pmod 4$ with $(x-1)/2 > B$.)*

### 1.3 Gate-0 Comparison (`[C]`)

Unlike `3x+1` (zero nontrivial cycles up to $B = 2^{70}-1$), Gate-0 control maps exhibit tiny-$Z$ cycles immediately:
- `5x+1`: $1 \to 3 \to 1$ ($K=2$) has **$Z_{\mathrm{std}} = 0, Z_{\mathrm{full}} = 3$**; $17 \to 43 \to 27 \to 17$ has $Z_{\mathrm{std}} = Z_{\mathrm{full}} = 8$; $13 \to 33 \to 83 \to 13$ has $Z_{\mathrm{std}} = Z_{\mathrm{full}} = 16$.
- `3x-1`: $5 \to 7 \to 5$ ($K=2$) has **$Z_{\mathrm{std}} = Z_{\mathrm{full}} = 2$**; $17 \to \dots \to 91 \to 17$ ($K=7$) has $Z_{\mathrm{std}} = Z_{\mathrm{full}} = 30$.
- `3x+5`: $19 \to 31 \to 49 \to 19$ ($K=3$) has **$Z_{\mathrm{std}} = Z_{\mathrm{full}} = 2$**; $23 \to 37 \to 29 \to 23$ ($K=3$) has $Z_{\mathrm{std}} = Z_{\mathrm{full}} = 5$.

---

## Part 2: Van der Corput / Radical-Inverse Monna Dynamics & 2D Halton Discrepancy

### 2.1 Exact Monna Step Identities (`[P]`+`[C]`)

For $x = \sum_{j \ge 0} d_j b^j$ ($0 \le d_j < b$), define $\phi_b(x) = \sum_{j \ge 0} d_j b^{-j-1} \in [0, 1)$.

**Theorem 2.1 (`[P]`, Exact Monna Contraction & Expansion Laws).** For every positive odd integer $x_t$:
1. **Carry-free base-$3$ / base-$5$ contractions:** $\phi_3(3x_t + 1) = \frac{1}{3} + \frac{1}{3}\phi_3(x_t)$ and $\phi_5(5x_t + 1) = \frac{1}{5} + \frac{1}{5}\phi_5(x_t)$.
2. **Borrow-adjusted base-$3$ law on `3x-1`:** Writing $3x_t - 1 = 3(x_t - 1) + 2$ and tracking base-$3$ borrow across $v_3(x_t)$ trailing zeros,
   $$\phi_3(3x_t - 1) = 1 + \frac{1}{3}\phi_3(x_t) - \frac{4}{3^{v_3(x_t) + 2}}.$$
3. **Exact base-$2$ expansion:** Since the $a_t$ lowest binary digits of $q_0 x_t + d = 2^{a_t} x_{t+1}$ are $0$, $\phi_2(q_0 x_t + d) = 2^{-a_t}\phi_2(x_{t+1}) \in [2^{-a_t-1}, 2^{-a_t})$, hence
   $$\phi_2(x_{t+1}) = 2^{a_t}\phi_2(q_0 x_t + d) = \{2^{a_t}\phi_2(q_0 x_t + d)\}.$$

**Certification (`[C]`, `p2_vandercorput_monna.c`, `500,000` odd steps, $x < 10^6$):**
- $\max|\phi_3(3x+1) - (\frac{1}{3} + \frac{1}{3}\phi_3(x))| = 3.33 \times 10^{-16}$ (exact IEEE-754 ULP).
- $\max|\phi_3(3x-1) - (1 + \frac{1}{3}\phi_3(x) - 4 \cdot 3^{-(v_3+2)})| = 4.44 \times 10^{-16}$.
- $\max|\phi_5(5x+1) - (\frac{1}{5} + \frac{1}{5}\phi_5(x))| = 2.22 \times 10^{-16}$.
- $\max|\phi_2(x_{t+1}) - 2^{a_t}\phi_2(q_0 x_t + d)| = 0.000 \times 10^{0}$ across all 4 maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`).

### 2.2 Exact $\phi_2$ / $\phi_3$ Interval-Trap & Zero-Float Kills (`[P]`+`[R]`)

Because $\phi_b$-intervals are $b$-adic cylinders (not Archimedean Benford intervals):
- **Base-2 cylinders on `3x+1` (`[P]`):**
  - $\phi_2(x_t) \in [1/2, 3/4) \iff x_t \equiv 1 \pmod 4 \iff a_t \ge 2$: strictly contracting ($x_{t+1} < x_t$ for $x_t > 1$); unconditionally killed.
  - $\phi_2(x_t) \in [3/4, 1) \iff x_t \equiv 3 \pmod 4 \iff a_t = 1$: staying for $k$ consecutive steps forces $x_0 \equiv -1 \pmod{2^{k+1}}$, impossible for all $k \ge 1$ in $\mathbb{N}_+$; unconditionally killed.
- **Base-3 cylinders on `3x+1` (`[P]`+`[R]`):**
  - $\phi_3(x_t) \in [0, 1/3) \iff x_t \equiv 0 \pmod 3$: **1-step zero-float kill!** Every image $x_{t+1} \equiv (-1)^{a_t} \not\equiv 0 \pmod 3$ lands strictly in $[1/3, 1)$.
  - $\phi_3(x_t) \in [1/3, 2/3) \iff x_t \equiv 1 \pmod 3$: staying for $t \ge 1$ forces $a_t$ even ($\ge 2$) for all $t \ge 0$, hence strict contraction; **unconditionally killed** (including all finer cylinders $[k/9, (k+1)/9)$ with $k \in \{3, 4, 5\}$).
  - $\phi_3(x_t) \in [2/3, 1) \iff x_t \equiv 2 \pmod 3$: forces $a_t \in \{1, 3, 5, \dots\}$ odd. **NOT killed by monotonicity (`[R]`):** $a_t = 1$ grows while $a_t = 3$ shrinks, and Gate-0 confirms `8` real `3x+d` cycles stay entirely inside $[2/3, 1)$ (plus `21` inside $[1/3, 2/3)$ for $d \equiv 2 \pmod 3$ where $1 \bmod 3$ is the odd-$a_t$ third).

### 2.3 Exact Analytical Rational Lag-1 $\phi_2$ Haar Correlations (`[P]`+`[C]`)

**Theorem 2.2 (`[P]`, Exact $2$-Adic Carry-Chain Formula for $\operatorname{Corr}_{\mathrm{Haar}}(\phi_2(x_t), \phi_2(x_{t+1}))$).**
On $(\mathbb{Z}_2^\times, \mu_{\mathrm{Haar}})$, the accelerated map $T(x) = (q_0 x + d)/2^{v_2(q_0 x + d)}$ is exactly measure-preserving, with $\phi_2(x) \sim \mathrm{Uniform}[1/2, 1)$ ($\operatorname{Var} = 1/48$). Conditioned on $a_t = a$ (probability $2^{-a}$), $x_t = x_0(a) + 2^{a+1} u$ and $x_{t+1} = (1 + 2 c_a) + 2 q_0 u$ with $u \sim \mu_{\mathrm{Haar}}(\mathbb{Z}_2)$. Because $\mathbb{E}[\phi_2(x_{t+1}) \mid a] = 3/4$ is independent of $a$, the between-group covariance vanishes identically, leaving:
$$\operatorname{Cov}_{\mathrm{Haar}}(\phi_2(x_t), \phi_2(x_{t+1})) = \frac{1}{4}\sum_{a=1}^{\infty} 4^{-a} f_{q_0}(c_a), \qquad f_{q_0}(c) := \operatorname{Cov}_{u \in \mathbb{Z}_2}(\phi_2(u), \phi_2(c + q_0 u)).$$
Splitting $u = 2v + b$ ($b \in \{0, 1\}$), cross terms vanish identically and $f_{q_0}(c)$ satisfies the exact finite-state carry recurrence:
$$f_{q_0}(c) = \frac{(-1)^c}{16} + \frac{1}{8}\Big(f_{q_0}(\lfloor c/2 \rfloor) + f_{q_0}(\lfloor (c + q_0)/2 \rfloor)\Big).$$
- **For $q_0 = 3$:** Closing on $c \in \{0, 1, 2\}$ gives $f_3(0) = f_3(2) = \frac{7}{108}$, $f_3(1) = -\frac{5}{108}$, and $f_3(3) = -\frac{59}{756}$.
  - On `3x+1` and `3x-1`, $c_a \in \{0, 2\}$ for **all** $a \ge 1$, so $\operatorname{Cov} = \frac{1}{4} \cdot \frac{1}{3} \cdot \frac{7}{108} = \frac{7}{1296}$, hence:
    $$\operatorname{Corr}_{\mathrm{Haar}}^{3x\pm 1}(\phi_2(x_t), \phi_2(x_{t+1})) = \frac{7/1296}{1/48} = +\frac{7}{27} \approx +0.259259.$$
  - On `3x+5`, $a = 1$ yields $y_0(1) = (3\cdot 3 + 5)/2 = 7 \implies c_1 = 3$ ($f_3(3) = -59/756 < 0$), while $c_a \in \{0, 2\}$ for all $a \ge 2$, flipping the sign to:
    $$\operatorname{Corr}_{\mathrm{Haar}}^{3x+5}(\phi_2(x_t), \phi_2(x_{t+1})) = -\frac{32}{189} \approx -0.169312.$$
- **For $q_0 = 5$:** Closing on $c \in \{0, 1, 2, 3, 4\}$ with $f_5(c) = f_5(4-c)$ gives $f_5(0)=f_5(4)=\frac{61}{780}$, $f_5(1)=f_5(3)=-\frac{47}{780}$, $f_5(2)=\frac{37}{780}$. On `5x+1`, $c_a \in \{1, 3\}$ for odd $a$ and $c_a \in \{0, 4\}$ for even $a$, yielding:
  $$\operatorname{Corr}_{\mathrm{Haar}}^{5x+1}(\phi_2(x_t), \phi_2(x_{t+1})) = -\frac{127}{975} \approx -0.130256.$$

For base $3$ on `3x+1`, $a_t$ is $3$-adically independent of $x_t$ (since $\gcd(2, 3) = 1$), giving stationary distribution $(0, 1/3, 2/3)$ on $x_t \bmod 3$ ($\mathbb{E}[\phi_3] = 13/18$, $\operatorname{Var} = 11/324$). Solving the exact base-$3$ carry-chain fixed point for $a = 1, \dots, 11$ yields $\operatorname{Corr}_{0 \to 1}(\phi_3) = +0.023465$ and stationary $\operatorname{Corr}_{t \ge 1}(\phi_3) = +0.268559$.

**500,000-Seed Independent 60-Bit Census (`[C]`, `p2_vandercorput_monna.c`):**

| Map | Exact $\phi_2$ Corr | Base | $\overline{\phi_b(x_1)}$ | Emp. $\operatorname{Corr}(0\to 1)$ | Emp. $\operatorname{Corr}(5\to 6)$ | $D_{10^4}^*(\text{raw})$ | $D_{10^4}^*(\text{rescaled})$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `+0.259259` | 2 | 0.7501 | `+0.2582` | `+0.2581` | 0.5000 | 0.0074 |
| `3x+1` | | 3 | 0.7221 | `+0.0254` | `+0.2710` | 0.3373 | 0.3373 |
| `3x+1` | | 5 | 0.4994 | `-0.1877` | `-0.1867` | 0.0067 | 0.0067 |
| `3x+1` | | 6 | 0.6943 | `+0.0500` | `+0.0791` | 0.4956 | 0.4956 |
| `3x+1` | | 10 | 0.5500 | `+0.1065` | `+0.1046` | 0.1045 | 0.1045 |
| `3x-1` | `+0.259259` | 2 | 0.7499 | `+0.2562` | `+0.2603` | 0.5000 | 0.0063 |
| `3x-1` | | 3 | 0.6110 | `+0.2509` | `+0.2720` | 0.3334 | 0.3334 |
| `3x+5` | `-0.169312` | 2 | 0.7499 | `-0.1693` | `-0.1695` | 0.5001 | 0.0100 |
| `3x+5` | | 3 | 0.6111 | `-0.2232` | `+0.0295` | 0.3334 | 0.3334 |
| `3x+5` | | 10 | 0.5501 | `-0.3953` | `-0.3951` | 0.1032 | 0.1032 |
| `5x+1` | `-0.130256` | 2 | 0.7501 | `-0.1311` | `-0.1296` | 0.5001 | 0.0086 |
| `5x+1` | | 3 | 0.5009 | `-0.1690` | `-0.1703` | 0.0051 | 0.0051 |
| `5x+1` | | 5 | 0.7003 | `+0.0503` | `+0.1058` | 0.4052 | 0.4052 |

*(Every analytical prediction — $\phi_2$ across all 4 maps, $\phi_3$ mean $13/18 = 0.7222$ on `3x+1` and $11/18 = 0.6111$ on `3x-1`/`3x+5`, $\phi_5$ mean $7/10 = 0.7000$ on `5x+1`, and the 11× stationary $\phi_3$ correlation jump — matches the 500,000-seed simulation to $O(N^{-1/2}) \approx 0.0014$.)*

### 2.4 2D Halton Star Discrepancy & 2D Zinterhof Diaphony (`[C]`, $N = 200$)

Comparing $N = 200$ points across true 2D Halton, 20-trial random i.i.d. $[0, 1)^2$, and 10 generic 110-bit `3x+1` orbits (`p2_vandercorput_monna.c`, normalized 2D diaphony $F_N^{(2)} \in [0, 1]$):

| Sequence ($N = 200$) | Exact $D_{200}^{*(2)}$ | Normalized $F_{200}^{(2)}$ | Ratio vs. Halton ($D^*$) | Ratio vs. Random ($D^*$) |
|---|---:|---:|---:|---:|
| True 2D Halton $(\phi_2(n), \phi_3(n))$ | `0.024128` | `0.028259` | `1.00×` | `0.28×` |
| Random i.i.d. $[0, 1)^2$ (20-trial mean) | `0.085979` | `0.069386` | `3.56×` | `1.00×` |
| `3x+1` $(\phi_2(x_t), \phi_3(x_t))$ raw (10-orb mean) | `0.504932` | `0.288991` | `20.93×` | `5.87×` |
| `3x+1` $(2\phi_2 - 1, \frac{3}{2}(\phi_3 - \frac{1}{3}))$ rescaled | `0.216959` | `0.111600` | `8.99×` | `2.52×` |
| `3x+1` $(\phi_2(x_t), \phi_2(x_{t+1}))$ raw | `0.503670` | `0.389979` | `20.88×` | `5.86×` |
| `3x+1` $(2\phi_2(x_t)-1, 2\phi_2(x_{t+1})-1)$ rescaled | `0.132923` | `0.134787` | `5.51×` | `1.55×` |

**Diagnosis:** Unlike $\{\log_2 x_t\}$ (which is super-random QMC), the 2D Monna coordinates $(\phi_2, \phi_3)$ are **anti-Halton** (`20.9×` worse than Halton raw, and still `9.0×` worse even after rescaling to $[1/2, 1) \times [1/3, 1)$, because the $(1/3, 2/3)$ stationary imbalance on $\mathbb{Z}_3^\times$ enforces an asymptotic $D^* \ge 1/6$ floor). Even rescaled $(\phi_2(x_t), \phi_2(x_{t+1}))$ suffers a `1.55×` discrepancy penalty and `1.94×` diaphony penalty relative to i.i.d. noise due to the exact $+7/27$ $2$-adic carry coupling.

---

## Part 3: Super-Random QMC Discrepancy, Ostrowski Three-Distance Dips & Base-2 vs. Base-10 Dichotomy

### 3.1 Exact Collatz Kronecker QMC Theorem (`[P]`)

**Theorem 3.1 (`[P]`, Collatz Base-2 Kronecker Perturbation Bound).**
Along any orbit $q_0 x_t + d = 2^{a_t} x_{t+1}$ ($d > 0$), define $u_t = \{\log_2 x_t\}$, $v_t = \{u_0 + t \log_2 q_0\}$, and cumulative positive phase drift $\Delta_N := \sum_{j=0}^{N-1} \log_2\!\left(1 + \frac{d}{q_0 x_j}\right) \le \frac{d N}{q_0 x_{\min} \ln 2}$. Because $\log_2(2^{a_t}) = a_t \in \mathbb{Z}$ vanishes identically modulo $1$, we have $u_t = \{v_t + \Delta_t\}$ with $0 \le \Delta_t \le \Delta_N$. For any circular arc $I = [a, b) \subset \mathbb{T}$, $u_t \in I \implies v_t \in [a - \Delta_N, b)$ and $v_t \in [a, b - \Delta_N) \implies u_t \in I$, giving the sharp unanchored bound $|D_N(u) - D_N(v)| \le \Delta_N$ and star-discrepancy bound:
$$D_N^*(u) \le D_N(v_{\mathrm{Kron}}) + \Delta_N \le 2 D_N^*(v_{\mathrm{Kron}}) + \Delta_N.$$
Whenever $\Delta_N \ll 1/N$, $\{\log_2 x_t\}$ inherits the **exact Ostrowski Three-Distance Theorem** of $\alpha = \log_2 q_0$: $D_N^* = O(\log N / N)$ globally, with sharp dips $N \cdot D_N^* \approx 1$ at convergent denominators $N = q_n$ and midpoint peaks $N \cdot D_N^* \asymp a_{n+1}$.

**Exact Continued Fraction Convergents (`[C]`, `p3_qmc_discrepancy.py`):**
- $\log_2 3 = [1; 1, 1, 2, 2, 3, 1, 5, 2, 23, \dots] \implies q_n = [1, 1, 2, 5, 12, 41, 53, 306, 665]$.
- $\log_2 5 = [2; 3, 9, 2, 2, 4, \dots] \implies q_n = [1, 3, 28, 59, 146, 643]$. *(Note `[R]`: $10, 13, 23, 36, \dots$ are not convergents of $\log_2 5$, whose second partial quotient is $a_2 = 9$, giving $q_2 = 28$.)*

### 3.2 High-Altitude `3x+1`, Escaping `5x+1` & Base-2 vs. Base-10 Dichotomy (`[C]`)

We also verified the $O(N \log N)$ exact Zinterhof diaphony formula $F_N = \left(\frac{2\pi^2}{N^2}\sum_{j,k} B_2(\{u_j - u_k\})\right)^{1/2}$ against naive $O(N^2)$ summation ($|F_{\text{fast}} - F_{\text{naive}}| = 1.39 \times 10^{-16}$).

**High-Altitude `3x+1` Orbit ($x_0 \sim 2^{450}$, $x_{\min} \sim 2^{231}$, $\Delta_{665} = 1.46 \times 10^{-70}$, $\max|u_2 - \text{Kron}| = 3.13 \times 10^{-13}$):**

| $N$ | Role | $D_N^*(\log_2)$ | $N \cdot D_N^*(\log_2)$ | $D_N^*(\log_{10})$ | $D_N^*(\text{MC})$ | MC / $\log_2$ | $\log_{10} / \log_2$ | $F_N(\log_2)$ | $F_N(\log_{10})$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 12 | $q_4$ | `0.081758` | `0.981` | `0.335510` | `0.227251` | `2.78×` | `4.1×` | `0.15523` | `0.63973` |
| 41 | $q_5$ | `0.023435` | `0.961` | `0.127079` | `0.124912` | `5.33×` | `5.4×` | `0.05344` | `0.20462` |
| 53 | $q_6$ | `0.011761` | `0.623` | `0.088883` | `0.107167` | `9.11×` | `7.6×` | `0.03466` | `0.12502` |
| 180 | mid | `0.012630` | `2.273` | `0.087849` | `0.063891` | `5.06×` | `7.0×` | `0.02417` | `0.15109` |
| 306 | $q_7$ | `0.003379` | `1.034` | `0.074957` | `0.050005` | `14.80×` | `22.2×` | `0.00650` | `0.13408` |
| 485 | mid | `0.005903` | `2.863` | `0.097610` | `0.038667` | `6.55×` | `16.5×` | `0.00933` | `0.18357` |
| **665** | **$q_8$** | **`0.000867`** | **`0.577`** | **`0.073306`** | **`0.032443`** | **`37.41×`** | **`84.5×`** | **`0.00273`** | **`0.13681`** |

- **Erdős–Turán Weyl Sums at $N = 665$ (`q_8`):** $W_{665}(h)$ for $\{\log_2 x_t\}$ collapses to `0.000000` ($h=1$), `0.000001` ($h=2$), `0.000006` ($h=5$), `0.000058` ($h=12$), `0.000235` ($h=41$), `0.001666` ($h=53$), then fires a resonant spike **$W_{665}(665) = 0.997117$** (since $665 \log_2 3 = 1054.000063$). In stark contrast, $\{\log_{10} x_t\}$ exhibits flat $O(N^{-1/2}) \approx 0.03$–$0.09$ Monte Carlo noise across every harmonic ($W_{665}(665) = 0.0578$). The $H=200$ Erdős–Turán bound is `0.03014` ($\log_2$) vs `0.33961` ($\log_{10}$).
- **Escaping `5x+1` Orbit ($x_0 \sim 2^{60}$, $N = 1000$, $\Delta_{1000} = 8.82 \times 10^{-18}$):** Exact Ostrowski sawtooth at $q_n = [3, 28, 59, 146, 643]$ with $N \cdot D_N^* = [0.638, 0.987, 0.906, 1.075, 0.996]$ vs midpoints $3.19$–$4.93$. At $N = q_5 = 643$, $D_{643}^*(\log_2) = 0.001548$ — **`24.37×` lower than Monte Carlo** (`0.03774`) and **`19.3×` lower than base-10** (`0.02991`).
- **Base-2 vs. Base-10 Mechanism:** Dividing by $2^{a_t}$ shifts $\log_2 x_t$ by an integer $-a_t \equiv 0 \pmod 1$ (zero stochastic injection), whereas it shifts $\log_{10} x_t$ by $-a_t \log_{10} 2 \pmod 1$, injecting $O(1)$ geometric-random phase noise every step and erasing QMC completely.

### 3.3 Kronecker-to-Noise Crossover on Low-Altitude `3x+1` Orbits (`[C]`, $N = 53 = q_6$)

| Seed Scale (long-lived $\ge 53$ odd steps) | $n_{\text{orb}}$ | Median $\Delta_{53}$ | Med $D_{53}^*(\log_2)$ | Med $D_{53}^*(\text{Kron})$ | Med $D_{53}^*(\log_{10})$ | Ratio $\log_2 / \text{Kron}$ |
|---|---:|---:|---:|---:|---:|---:|
| $10^{12}$ | 60 | `7.33e-07` | `0.017037` | `0.017036` | `0.117950` | `1.00×` |
| $10^7$–$10^8$ | 60 | `4.10e-03` | `0.015580` | `0.011380` | `0.123907` | `1.37×` |
| $10^5$–$10^6$ | 60 | `7.70e-02` | `0.032714` | `0.016070` | `0.112752` | `2.04×` |
| $10^3$–$10^4$ | 60 | `1.07e-01` | `0.034669` | `0.015510` | `0.105330` | `2.24×` |
| `final-53` (last 53 odd steps before 1) | 200 | `1.52e-01` | `0.034394` | `0.014880` | `0.097577` | `2.31×` |

The crossover occurs smoothly at $\Delta_N \sim 1/N$ ($\sim 10^{-2}$ for $N=53$, i.e. $x_{\min} \sim 10^4$–$10^7$). Even on the **final 53 steps before reaching 1**, $\{\log_2 x_t\}$ retains a **`2.84×` advantage over base-10** and **`3.60×` advantage over Monte Carlo** (`0.1237`) because the $+1/(3x_t)$ drift is concentrated almost solely in the last few tiny iterates.

---

## Part 4: Complete `404`-Cycle (`3x+d`) + `3` `5x+1`-Cycle Zaremba, Monna & QMC Atlas

### 4.1 Corpus Recovery & Zaremba Census (`[C]`, `p4_404_cycles_qmc.c`)

Exact recovery verified: **`404`** primitive nontrivial positive `3x+d` cycles ($|d| \le 299$, odd, $3 \nmid d$, **`5,943` elements**, $\max K = 89$, $\max x = 2{,}277{,}097$) + **`3`** primitive `5x+1` cycles.

| Threshold $B$ | `3x+d` cycles with $Z_{\mathrm{std}} \le B$ | `3x+d` cycles with $Z_{\mathrm{full}} \le B$ | `3x+1` nontrivial cycles (`[P]`+`[C]`) |
|---:|---:|---:|---:|
| 0 | `4 / 404` (`1.0%`) | `0 / 404` (`0.0%`) | `0` |
| 2 | `9 / 404` (`2.2%`) | `4 / 404` (`1.0%`) | `0` |
| 3 | `13 / 404` (`3.2%`) | `6 / 404` (`1.5%`) | `0` |
| 5 | `20 / 404` (`5.0%`) | `13 / 404` (`3.2%`) | `0` |
| 10 | `35 / 404` (`8.7%`) | `28 / 404` (`6.9%`) | `0` |
| 50 | `229 / 404` (`56.7%`) | `211 / 404` (`52.2%`) | `0` |
| 100 | `306 / 404` (`75.7%`) | `288 / 404` (`71.3%`) | `0` |
| 1,000 | `401 / 404` (`99.3%`) | `401 / 404` (`99.3%`) | `0` |

- **Minimum-$Z_{\mathrm{std}}$ cycles ($Z_{\mathrm{std}} = 0$):** `d = +11` ($1 \to 7 \to 1$, $Z_{\mathrm{full}}=7$), `d = +17` ($1 \to 5 \to 1$, $Z_{\mathrm{full}}=5$), `d = +145` ($1 \to 37 \to 1$, $Z_{\mathrm{full}}=37$), `d = +203` ($1 \to 103 \to 1$, $Z_{\mathrm{full}}=103$).
- **Minimum-$Z_{\mathrm{full}}$ cycles ($Z_{\mathrm{full}} = 2$):** `d = -1` ($x_{\min}=5, K=2$), `d = +5` ($x_{\min}=19, K=3$), `d = +55` ($x_{\min}=7, K=2$), `d = +119` ($x_{\min}=11, K=2$).
- **Maximum-$Z$ cycle:** `d = +29`, $x_{\min} = 3{,}811$, $K = 41$, $x_{\max} = 2{,}277{,}097$, **$Z_{\mathrm{std}} = Z_{\mathrm{full}} = 26{,}172$**.

### 4.2 Cycle QMC Discrepancy, Exact Drift Identity & Monna Atlas (`[P]`+`[C]`)

**Proposition 4.1 (`[P]`, Exact Cycle Phase-Drift Identity).** For any positive `3x+d` cycle ($d > 0$) of length $K$ and total $2$-adic halvings $S = \sum_{t=0}^{K-1} a_t$, multiplying $(3x_t+d)/(3x_t) = 2^{a_t} x_{t+1}/(3x_t)$ around the cycle gives $\Delta_C = \sum_{t=0}^{K-1} \log_2(1 + d/(3x_t)) = S - K\log_2 3$. (For $d < 0$, $\sum |\log_2(1 + d/(3x_t))| = K\log_2 3 - S$.)

**Corpus QMC Performance (`p4_404_cycles_qmc.c`):**
- **All 404 cycles:** `317/404` (`78.5%`) beat matched Monte Carlo; mean $D_K^*(\text{MC})/D_K^*(\log_2) = 1.69\times$, mean $D_K^*(\log_{10})/D_K^*(\log_2) = 1.70\times$.
- **Long cycles ($K \ge 20$, $n = 86$):** `75/86` (`87.2%`) beat MC; mean `1.71×` below MC.
- **High-$x_{\min}$ long cycles ($K \ge 20, x_{\min} \ge 1000$, $n = 15$):** **`15/15` (`100.0%`) beat MC**, with mean **`3.09×`** $D_K^*$ suppression, **`3.08×`** diaphony suppression, and **`2.65×`** suppression vs. base-10!
- **Lowest-$D_K^*$ & Highest QMC-Suppression Cycle:** `3x + 29`, $x_{\min} = 7{,}055$, $K = 41 = q_5$ ($\Delta_C = 65 - 41\log_2 3 = 0.01654$):
  - $D_{41}^*(\log_2) = 0.02170$ vs $D_{41}^*(\text{MC}) = 0.13097$ (**`6.04×` suppression!**) and $D_{41}^*(\log_{10}) = 0.08314$ (**`3.83×` below base-10!**); $F_{41}(\log_2) = 0.04669$.
  - Its sibling cycle `3x + 29` ($x_{\min} = 3{,}811$, $K = 41$) achieves `4.10×` suppression ($D_{41}^* = 0.03196$, $F_{41} = 0.04813$).
  - Other top locked cycles: `3x + 125` ($K = 74, x_{\min} = 899$, $D_{74}^* = 0.03040$, `3.29×` MC) and `3x - 181` ($K = 43, x_{\min} = 5{,}677$, $D_{43}^* = 0.03996$, `3.20×` MC).
- **Highest-Diaphony Cycle:** `3x + 23`, $x_{\min} = 5, K = 2$ ($5 \to 19 \to 5$, both $\{\log_2 5\} = 0.322$ and $\{\log_2 19\} = 0.248$ clustered tightly), giving $F_2(\log_2) = 1.61665$ and $D_2^*(\log_2) = 0.67807$.
- **Cycle Monna Atlas:** Across all 404 cycles, mean $\overline{\phi_2} = 0.74881$ (vs Haar $0.75000$), mean $\overline{\phi_3} = 0.64146$, mean $D_K^*(2\phi_2 - 1) = 0.25105$, mean $D_K^*(\phi_3) = 0.42912$. Exactly `21` cycles lie entirely in $[1/3, 2/3)$ and `8` lie entirely in $[2/3, 1)$.

---

## Honest Epistemic Barrier (`[H]`)

Continent 297 (`Test 324`) seals cleanly with strong unconditional theorems, exact rational invariants, and dramatic QMC/Zaremba contrasts — **yet none of these tools bypasses the global Collatz cycle or divergence barrier:**

1. **Zaremba Rigidity Is Strictly Local to Altitude ($x_t \sim Z$):** The exact closed-form laws prove $Z_{\mathrm{std}}(x_t) = \Theta(x_t)$ on upward steps and $\Theta(x_{t+1})$ on downward steps. Thus a $B$-Zaremba constraint is **algebraically equivalent to an upper bound $O(B)$ on the orbit altitude** — it unconditionally kills divergence for every *fixed* finite $B$ and kills cycles up to the Barina verification ceiling $B \le 2^{70}-1$, but provides **zero** mechanism to forbid an orbit or cycle whose partial quotients grow linearly with $x_t$ above $2^{71}$.
2. **Monna Radical-Inverse Dynamics Recovers Only Local $p$-Adic Cylinders:** The exact Monna step identities and exact rational lag-1 correlations ($+7/27, -32/189, -127/975$) are governed purely by finite-state $2$-adic / $3$-adic carry chains. The Monna interval traps ($\phi_2 \in [1/2, 3/4)$ or $[3/4, 1)$, $\phi_3 \in [0, 1/3)$ or $[1/3, 2/3)$) reduce to elementary residue classes mod $4$ and mod $3$; they fail on the odd-$a_t$ third $\phi_3 \in [2/3, 1)$, and 2D Halton discrepancy is dominated by local stationary measure biases rather than global orbit closure.
3. **Base-2 QMC Super-Equidistribution Is Satisfied Automatically by Hypothetical Counterexamples:** Theorem 3.1 and Proposition 4.1 show that *any* hypothetical high-altitude `3x+1` cycle ($x_{\min} > 2^{71}$) or divergent orbit automatically has $\Delta_N \ll 2^{-70}$ and therefore obeys the exact Kronecker rotation $\{u_0 + t \log_2 3\}$ with optimal $O(\log N / N)$ QMC discrepancy and sharp Ostrowski convergent dips (just as real high-$x_{\min}$ `3x+29` cycles already do!). Because QMC equidistribution of $\{\log_2 x_t\}$ is a **consequence** of large $x_{\min}$ rather than an obstruction to it, discrepancy, diaphony, and Weyl sums cannot rule out either high-altitude cycles or divergent trajectories.


---

## PART II — Continent 298 (Elimination Filter Test 325)

# Wave 158A-B — Continent 298 (Elimination Filter Test 325)

**Domain:** Monster Moonshine Modular $j$-Invariant Coefficients $c(x_t)$ (Lehner–Kolberg $2,3,5,7,11,13$-Adic Congruences), Ramanujan's 3rd-Order Mock Theta Functions $f(q), \omega(q), \phi(q), \psi(q), \chi(q)$, and Serre–Macdonald's 9 Lacunary Dedekind Eta-Powers $\eta(\tau)^r$ ($r \in \{1,2,3,4,6,8,10,14,26\}$) Along Collatz Orbits

**Epistemic Legend:**
- `[P]` — Proved rigorously from first principles in this report (complete self-contained proof).
- `[C]` — Exact finite certification by deterministic integer/modular arithmetic (`0` errors).
- `[R]` — Published external theorem cited with exact reference (and independently certified `[C]` up to $N = 100{,}000$).
- `[H]` — Honest epistemic barrier sealing the continent.

**Reproducibility:** All four C11 stages (`p1_j_invariant_moonshine.c`, `p2_mock_theta.c`, `p3_serre_lacunary_eta.c`, `p4_404_cycles_moonshine.c`) compile cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and execute via `replay.sh` under `(ulimit -v 240000 && timeout 12s ...)` in **8.24 s** total (exit code `0`).

---

## Executive Summary of Headline Results

| # | Result | Status | Scope / Verification |
|---|---|---|---|
| **T1** | $2 \mid c(n)$ for all $n \not\equiv 7 \pmod 8$ and $4 \mid c(n)$ for all $n \not\equiv 3 \pmod 4$ $\implies$ **Unconditional zero-cycle & zero-divergence kills for both $2 \nmid c(x_t)$ and $4 \nmid c(x_t)$ on $3x+1$**; on $3x+5$, $2 \nmid c(x_t) \implies 8 \mid c(x_{t+1})$ (max chain $= 1$). | `[P]` + `[C]` | Proved via binomial $q$-series; `0` errors on $n \le 100{,}000$ |
| **T2** | $27 \mid c(3k+1)$ for all $k \ge 0$ $\implies$ $27 \nmid c(x_t)$ (hence $3 \nmid c(x_t)$, $9 \nmid c(x_t)$) forces $x_t \equiv 2 \pmod 3$ $\implies$ **Unconditional zero-cycle & zero-divergence kill on $3x-1$** (and forces $a_t$ odd everywhere on $3x+1$). | `[P]` + `[C]` | 6-line elementary proof; `0` errors on $33{,}334$ terms |
| **T3** | $5 \mid c(n)$ for all $n \equiv 0, 2, 3 \pmod 5$ $\implies$ $5 \nmid c(x_t)$ forces $x_t \equiv 1, 4 \pmod 5$ (forcing $a_t$ even everywhere on $5x+1$). Also $c(13k) \equiv -\tau(k) \pmod{13}$. | `[P]` + `[R]` + `[C]` | Elementary proof for mod 5; `0` errors ($k \le 7{,}692$ for mod 13) |
| **T4** | **Refutations on $v_2(c(x))$:** Both "$v_2(c(x))=1 \iff x=3m^2$" (and "$4 \mid c(x_t)$ for $3 \nmid x_t$") and "$v_2(c(x))=2 \iff x=m^2$" are **FALSE** on odd $x$ with $3 \nmid x$ (min counterexamples: $x=7$ has $v_2=0$, $x=11$ has $v_2=1$, $x=23$ has $v_2=2$). The **true** Kolberg law is $c(n) \equiv 20\,\sigma_3(n) \pmod{64}$ for $n \equiv 1 \pmod 4$, giving $v_2(c(n))=2 \iff n=m^2$ **restricted to $n \equiv 1 \pmod 8$**. | `[C]` + `[R]` | `4,206` ($v_2=0$), `4,902` ($v_2=1$), `2,404` ($v_2=2$ non-square) counterexamples; `0` errors for true Kolberg mod-64 law |
| **T5** | **Ramanujan 3rd-order mock theta parity & mod-4 laws:** (i) $\alpha(n) \equiv p(n) \pmod 4$, $\phi(n) \equiv \alpha(n) \pmod 2$ (**refuting** lacunary parity for $\alpha, \phi$: odd density $= 0.50106$), $\chi(n) \equiv \alpha(n) \pmod 3$; (ii) $2 \mid \omega(2k+1)$ for **all** odd $n$ ($\omega(n)$ odd $\iff n = 6k^2+4k$); (iii) $\omega(2k+1) \equiv 2 \pmod 4 \iff 3(2k+1)+2 = p^{4a+1} s^2$ ($p \equiv 5,7 \pmod 8$) $\implies$ **$4 \nmid \omega(x_t)$ unconditionally kills all nontrivial cycles and all divergent orbits on $3x+1$, $3x-1$, AND $3x+5$** (only $\{1\}$ survives); (iv) **$\psi(n)$ is lacunary mod 2:** $\psi(n)$ odd $\iff 24n-1 = p^{4a+1} s^2$ (`0` errors on $n \le 100{,}000$, density $0.25301 \to 0$). | `[P]` + `[R]` + `[C]` | Watson proofs + Waldherr/APSY `[R]`; `0` errors across $N = 100{,}000$ |
| **T6** | **Serre–Macdonald $\eta(\tau)^8$ ($\mathbb{Q}(\sqrt{-3})$ CM) 4-Map Kill:** $a_8(x_t) \neq 0 \implies v_2(3x_t+1)$ is EVEN! Hence $a_8(x_t) \neq 0$ everywhere **unconditionally kills all nontrivial cycles and all divergent orbits on $3x+1$, $3x-1$, and $3x+5$**, and **on $5x+1$ forces $a_8(x_{t+1}) = 0$ in a single step (max chain $= 1$, zero consecutive pairs!)**. Also $a_3(x_t) \neq 0$ unconditionally kills all nontrivial cycles and divergence on $3x+1$. | `[P]` + `[R]` + `[C]` | Direct CM norm proof; `0` CM errors across all 9 Serre powers ($N = 100{,}000$) |
| **T7** | **Complete `404 + 3`-Cycle Gate-0 Atlas (`0` unresolved overflow cycles across all 34 locks):** Exact hits across all `404` primitive nontrivial $3x+d$ cycles (`|d| \le 299`, `5,943` elements, `max K = 89`, `max x = 2,277,097`) and all `3` primitive $5x+1$ cycles (`{1,3}`, `{13,33,83}`, `{17,43,27}`). | `[C]` | `p4_404_cycles_moonshine.c`, `+ 0 ov_unk` on all 34 rows |

---

## Part 1: Monster Moonshine $j$-Invariant Coefficients $c(x_t)$ (`p1_j_invariant_moonshine.c`)

### 1.1 Exact Fast Computation & Verification
Write $j(\tau) - 744 = q^{-1} + \sum_{n=1}^{\infty} c(n)\,q^n$ where $q\,j(\tau) = E_4(q)^3 / P_1(q)^{24}$, $E_4(q) = 1 + 240\sum_{n\ge 1}\sigma_3(n)q^n$, and $P_1(q) = \prod_{k\ge 1}(1-q^k) = \sum_{m\in\mathbb{Z}}(-1)^m q^{m(3m-1)/2}$.

Using exact two-prime NTT ($P_1 = 998244353$, $P_2 = 1004535809$, $P_1 P_2 > 10^{18} \gg M^2 N$) with Garner CRT in standard `uint64_t` and Newton power-series inversion of $P_1(q)^{24}$, `p1_j_invariant_moonshine.c` computes $c(n) \bmod M$ up to $N = 100{,}000$ across all six moduli $M \in \{2^{16}, 3^8, 5^4, 7^3, 11^2, 13\cdot 17\cdot 19\cdot 23 = 96577\}$ in `2.50 s`.

- **Exact reference verification (`[C]`):** $c(0)=744$, $c(1)=196884$, $c(2)=21493760$, $c(3)=864299970$, $c(4)=20245856256$, $c(5)=333202640600$ match all 6 moduli with **`0` errors**, and an independent sparse pentagonal-division solver agrees identically on $1 \le n \le 200$ across all 6 moduli (**`0` errors**).
- **Lehner (1949) divisibility certification (`[R]` + `[C]` up to $N = 100{,}000$):**
  - $2^{11} \mid c(2n)$: **`0` errors** ($50{,}000$ tested).
  - $3^{5} \mid c(3n)$: **`0` errors** ($33{,}333$ tested).
  - $5^{2} \mid c(5n)$: **`0` errors** ($20{,}000$ tested).
  - $7 \mid c(7n)$: **`0` errors** ($14{,}285$ tested).
  - $11 \mid c(11n)$: **`0` errors** ($9{,}090$ tested).

### 1.2 Rigorous `[P]` Theorems on $2$-Adic, $3$-Adic, and Mod-$5$ Congruences & Collatz Kills

**Theorem 1.1 (`[P]` — $2$-Adic Moonshine Congruences & Unconditional $3x+1$ Kills).**
1. For every $n \ge 1$ with $n \not\equiv 7 \pmod 8$, $2 \mid c(n)$. Equivalently, $2 \nmid c(n) \implies n \equiv 7 \pmod 8$.
2. For every $n \ge 1$ with $n \not\equiv 3 \pmod 4$, $4 \mid c(n)$. Equivalently, $4 \nmid c(n) \implies n \equiv 3 \pmod 4$.
3. **Unconditional Collatz kills on $3x+1$:** No cycle (trivial or nontrivial) and no divergent orbit of the accelerated $3x+1$ map $T(x) = (3x+1)/2^{v_2(3x+1)}$ can satisfy $4 \nmid c(x_t)$ (or a fortiori $2 \nmid c(x_t)$) for all $t \ge 0$. Any consecutive run in $4 \nmid c(x_t)$ starting at $x_0$ has length at most $v_2(x_0+1) - 1$; in $2 \nmid c(x_t)$, at most $v_2(x_0+1) - 2$.
4. **One-step kill on $3x+5$:** On $T_{3,5}(x) = (3x+5)/2^{a_t}$, $2 \nmid c(x_t) \implies 8 \mid c(x_{t+1})$ (assuming Kolberg's $8 \mid c(8k+5)$ `[R]`/`[C]`; unconditionally $4 \mid c(x_{t+1})$ `[P]`), so **no two consecutive iterates** can satisfy $2 \nmid c(x_t)$ (max chain length $= 1$).

*Proof.* Since $16 \mid 240$, $E_4(q)^3 = (1 + 240\sum \sigma_3(n)q^n)^3 \equiv 1 \pmod{16}$.
- Modulo $2$: $(1-X)^{24} \equiv (1-X^8)^3 \pmod 2$, so $P_1(q)^{24} \equiv P_1(q^8)^3 \pmod 2$ is a power series in $q^8$. Hence $q\,j(q) = E_4^3/P_1^{24} \equiv 1/P_1(q^8)^3 \pmod 2$ has nonzero coefficients only at $q^{8m}$. Since $[q^{n+1}](q\,j(q)) = c(n)$, $2 \nmid c(n)$ forces $8 \mid (n+1)$, i.e., $n \equiv 7 \pmod 8$.
- Modulo $4$: By direct binomial expansion, $(1-X)^8 = 1 - 8X + 28X^2 - 56X^3 + 70X^4 - 56X^5 + 28X^6 - 8X^7 + X^8 \equiv 1 + 2X^4 + X^8 \pmod 4$, a polynomial in $X^4$. Cubing gives $(1-X)^{24} \equiv (1 + 2X^4 + X^8)^3 \pmod 4$, so $P_1(q)^{24} \bmod 4$ and therefore $q\,j(q) = E_4^3/P_1^{24} \bmod 4$ are power series in $q^4$. Thus $4 \nmid c(n)$ forces $4 \mid (n+1)$, i.e., $n \equiv 3 \pmod 4$.
- For $3x+1$: if $x_t \equiv 3 \pmod 4$, then $3x_t+1 \equiv 2 \pmod 4$, so $a_t = 1$ and $x_{t+1}+1 = \frac{3}{2}(x_t+1)$, reducing $v_2(x_t+1)$ by $1$ at every step. After $v_2(x_0+1)-1$ steps, $v_2(x_k+1) = 1$, i.e., $x_k \equiv 1 \pmod 4$, forcing $4 \mid c(x_k)$. For $2 \nmid c(x_t)$, $x_t \equiv 7 \pmod 8$ has $v_2(x_t+1) \ge 3$ and exits $7 \pmod 8$ once $v_2$ drops to $2$ ($3 \pmod 8$) in $v_2(x_0+1)-2$ steps.
- For $3x+5$: $2 \nmid c(x_t) \implies x_t \equiv 7 \pmod 8 \implies 3x_t+5 \equiv 26 \equiv 2 \pmod 8 \implies a_t = 1 \implies x_{t+1} = (3x_t+5)/2 \equiv 5 \pmod 8 \implies 4 \mid c(x_{t+1})$ (`[P]`) and $8 \mid c(x_{t+1})$ (`[R: Kolberg 1961]`/`[C]`). $\blacksquare$

**Theorem 1.2 (`[P]` — Elementary Proof of Kolberg's $27 \mid c(3k+1)$ & Unconditional $3x-1$ Kill).**
1. For every integer $k \ge 0$, $27 \mid c(3k+1)$. Together with Lehner's $3^5 \mid c(3k)$ (`[R]`/`[C]`), any $n \ge 1$ with $27 \nmid c(n)$ (and a fortiori $3 \nmid c(n)$ or $9 \nmid c(n)$) satisfies $n \equiv 2 \pmod 3$.
2. **Unconditional kill on $3x-1$:** No cycle and no divergent orbit of $T_{3,-1}(x) = (3x-1)/2^{a_t}$ can satisfy $27 \nmid c(x_t)$ (nor $9 \nmid c(x_t)$ nor $3 \nmid c(x_t)$) for all $t \ge 0$.
3. **Parity-locking on $3x+1$:** Any $3x+1$ orbit satisfying $27 \nmid c(x_t)$ everywhere must have $x_t \equiv 2 \pmod 3$ and hence **$a_t$ ODD** for every $t \ge 0$.

*Proof.* Write $q\,j(q) = \frac{E_4(q)^3 P_1(q)^3}{P_1(q)^{27}}$.
- In $(1-X)^{27}$, $v_3\!\left(\binom{27}{m}\right) = 3 - v_3(m)$, so $27 \mid \binom{27}{m}$ whenever $3 \nmid m$. Thus $P_1(q)^{27} \bmod 27$ is a power series in $q^3$, and so is its reciprocal $1/P_1(q)^{27} \bmod 27$.
- By Jacobi's identity, $P_1(q)^3 = \sum_{m\ge 0}(-1)^m (2m+1)\,q^{m(m+1)/2}$. Since $m(m+1)/2 \bmod 3 \in \{0, 1\}$, we have $[q^{3b+2}]P_1(q)^3 = 0$ identically; moreover, $m(m+1)/2 \equiv 1 \pmod 3 \iff m \equiv 1 \pmod 3 \implies 3 \mid (2m+1)$, so $3 \mid [q^{3b+1}]P_1(q)^3$.
- Since $240 = 3 \cdot 80$, $E_4(q)^3 = (1 + 240 S)^3 \equiv 1 + 720 S \equiv 1 + 18\sum_{n\ge 1}\sigma_3(n)q^n \pmod{27}$. In particular, $9 \mid [q^m]E_4(q)^3$ for all $m \ge 1$. For $m \equiv 2 \pmod 3$, pairing complementary divisors $d$ and $m/d$ gives one $\equiv 1$ and one $\equiv 2 \pmod 3$, so $d^3 + (m/d)^3 \equiv 1 + (-1) \equiv 0 \pmod 3$, hence $3 \mid \sigma_3(3a+2)$ and therefore $27 \mid [q^{3a+2}]E_4(q)^3$.
- Expanding $[q^{3r+2}](E_4^3 P_1^3) \bmod 27$: the $(3a+2, 3b)$ product is $\equiv 0 \pmod{27}$; the $(3a+1, 3b+1)$ product is divisible by $9 \cdot 3 = 27$; the $(3a, 3b+2)$ product vanishes identically. Dividing by the $q^3$-series $P_1(q)^{27}$ preserves vanishing at $q^{3r+2} \pmod{27}$. Since $c(3k+1) = [q^{3k+2}](q\,j(q))$, we get $27 \mid c(3k+1)$.
- For $3x-1$: $x_t \equiv 2 \pmod 3 \implies 3x_t - 1 \equiv 2 \pmod 3 \implies x_{t+1} = (3x_t-1)/2^{a_t} \equiv 2(-1)^{a_t} \pmod 3$. Staying in $x_{t+1} \equiv 2 \pmod 3$ forces $a_t$ EVEN, hence $a_t \ge 2$ everywhere, giving $x_{t+1} \le (3x_t-1)/4 < x_t$ strictly decreasing (and for $x_t=1$, $1 \equiv 1 \pmod 3$ violates $27 \nmid c(1)$). Thus no cycle and no divergent orbit exists. For $3x+1$, $3x_t+1 \equiv 1 \pmod 3 \implies x_{t+1} \equiv (-1)^{a_t} \pmod 3$, so $x_{t+1} \equiv 2 \pmod 3$ forces $a_t$ odd. $\blacksquare$

**Theorem 1.3 (`[P]` — Mod-$5$ Moonshine Congruences).**
For all $k \ge 0$, $5 \mid c(5k+2)$ and $5 \mid c(5k+3)$ (and $5 \mid c(5k)$ for $k \ge 1$). Equivalently, $5 \nmid c(n) \implies n \equiv 1 \text{ or } 4 \pmod 5$ (quadratic residues mod $5$). On $5x+1$, staying in $5 \nmid c(x_t)$ forces $a_t$ EVEN everywhere.

*Proof.* Modulo $5$, $E_4(q) \equiv 1 \pmod 5$ and $P_1(q)^{25} \equiv P_1(q^5)^5 \pmod 5$, so $q\,j(q) \equiv P_1(q)/P_1(q^5)^5 \pmod 5$. Since pentagonal exponents $m(3m-1)/2 \bmod 5 \in \{0, 1, 2\}$ never hit $3$ or $4 \pmod 5$, $[q^{5k+3}](q\,j(q)) = c(5k+2) \equiv 0 \pmod 5$ and $[q^{5k+4}](q\,j(q)) = c(5k+3) \equiv 0 \pmod 5$. (And $25 \mid c(5k)$ by Lehner 1949 `[R]`.) On $5x+1$, $x_{t+1} \equiv 2^{-a_t} \pmod 5 \in \{1, 4\} \iff a_t$ is even. $\blacksquare$

### 1.3 Exact Refutations & Kolberg $2$-Adic / $3$-Adic / Mod-$13$ Certifications (`N = 100,000`)

**Explicit Refutations (`[C]`):**
1. **Refuted:** "$v_2(c(x)) = 1 \iff x = 3m^2$" and "$4 \mid c(x_t)$ for all odd $x_t$ with $3 \nmid x_t$." Among the $33{,}333$ odd integers $x \le 100{,}000$ with $3 \nmid x$, there are **`4,206` counterexamples with $v_2(c(x)) = 0$** (smallest: $x = 7$, $c(7)$ odd) and **`4,902` counterexamples with $v_2(c(x)) = 1$** (smallest: $x = 11$, $v_2(c(11)) = 1$).
2. **Refuted:** "$v_2(c(x)) = 2 \iff x = m^2$ on odd $x$ with $3 \nmid x$." There are **`2,404` non-square counterexamples** with $3 \nmid x$ and $v_2(c(x)) = 2$ (smallest: $x = 23$, $v_2(c(23)) = 2$; all occur at $x \equiv 3 \text{ or } 7 \pmod 8$).

**True Kolberg (1961) & Atkin–O'Brien (1967) Certifications (`[R]` + `[C]`, `0` errors up to $N = 100{,}000$):**
- $2 \nmid c(n) \implies n \equiv 7 \pmod 8$: **`0` errors**.
- $4 \nmid c(n) \implies n \equiv 3 \pmod 4$: **`0` errors**.
- $n \equiv 1 \pmod 4 \implies c(n) \equiv 20\,\sigma_3(n) \pmod{64}$: **`0` errors** across all $25{,}000$ odd $n \equiv 1 \pmod 4 \le 100{,}000$ (mod $128$ has `79` deviations, all at odd squares!).
- $n \equiv 1 \pmod 8$: $v_2(c(n)) = 2 \iff n = m^2$ (odd square): **`0` errors** (`158` squares $\le 100{,}000$).
- $n \equiv 5 \pmod 8$: $v_2(c(n)) \ge 3$ ALWAYS (**`0` errors**), and $v_2(c(n)) = 3 \iff \sigma_0(n) \equiv 2 \pmod 4$: **`0` errors** (`3,296` hits).
- $27 \mid c(3k+1)$: **`0` errors** (`33,334` tested).
- $5 \mid c(n)$ for $n \equiv 0, 2, 3 \pmod 5$: **`0` errors**.
- **Atkin–O'Brien mod-$13$ identity:** $c(13k) \equiv -\tau(k) \pmod{13}$ for all $1 \le k \le 7{,}692$: **`0` errors** (note: $c(n) \not\equiv -\tau(n) \pmod{13}$ directly; the exact identity is under $U_{13}$ at $n = 13k$!).

**Exact $v_2(c(n))$ Distribution on Odd $n \le 100{,}000$ (`12,500` per residue class mod $8$):**

| $n \bmod 8$ | $v_2 = 0$ | $v_2 = 1$ | $v_2 = 2$ | $v_2 = 3$ | $v_2 = 4$ | $v_2 = 5$ | $v_2 = 6$ | $v_2 = 7$ | $v_2 = 8$ | $v_2 \ge 9$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $1 \pmod 8$ | 0 | 0 | **158** | 3114 | 2130 | 379 | 2072 | 701 | 1831 | 2115 |
| $3 \pmod 8$ | 0 | 3321 | 2549 | 3393 | 1317 | 830 | 367 | 372 | 186 | 165 |
| $5 \pmod 8$ | 0 | 0 | 0 | **3296** | 2116 | 354 | 12 | 3107 | 1631 | 1984 |
| $7 \pmod 8$ | **6301** | 3162 | 1533 | 780 | 378 | 173 | 85 | 45 | 22 | 21 |

**Exact $v_3(c(n))$ Distribution on $n \le 100{,}000$:**

| $n \bmod 3$ | $v_3 = 0$ | $v_3 = 1$ | $v_3 = 2$ | $v_3 = 3$ | $v_3 = 4$ | $v_3 = 5$ | $v_3 = 6$ | $v_3 = 7$ | $v_3 \ge 8$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $0 \pmod 3$ | 0 | 0 | 0 | 0 | 0 | 4379 | 7350 | 7282 | 14322 |
| $1 \pmod 3$ | 0 | 0 | 0 | 12465 | 512 | 12186 | 5164 | 2080 | 927 |
| $2 \pmod 3$ | 22231 | 7384 | 2467 | 858 | 251 | 96 | 33 | 6 | 7 |

**Vanishing Density $p \mid c(n)$ on Odd $n \le 100{,}000$ ($3 \nmid n$, count $= 33{,}333$):**
`p=2: 0.87382`, `p=3: 0.66817`, `p=5: 0.67753`, `p=7: 0.38925`, `p=11: 0.18132`, `p=13: 0.09825`, `p=17: 0.05658`, `p=19: 0.05202`, `p=23: 0.04365` (for $p \ge 17$, matching $1/p$ closely: $1/17=0.0588, 1/19=0.0526, 1/23=0.0435$).

**Lag-1 Correlations $r$ & Max Non-Divisibility Chains Across 4 Maps (`N \le 100,000`):**

| Observable | $r(3x+1)$ | $r(3x-1)$ | $r(3x+5)$ | $r(5x+1)$ | Max chain ($3x+1 / 3x-1 / 3x+5 / 5x+1$) |
|---|---:|---:|---:|---:|---|
| $v_2(c(x))$ | $+0.03967$ | $+0.00088$ | $-0.09623$ | $-0.00690$ | — |
| $v_3(c(x))$ | $-0.00539$ | $-0.01087$ | $+0.02025$ | $+0.00769$ | — |
| $\mathbf{1}[2 \mid c(x)]$ | $+0.12787$ | $+0.01136$ | **$-0.12900$** | $-0.00731$ | $2 \nmid c$: `6 / 4 / 1 / 4` (`x0=4351/25599/7/15359`) |
| $\mathbf{1}[3 \mid c(x)]$ | $-0.00031$ | $+0.00362$ | $+0.00374$ | $+0.08822$ | $3 \nmid c$: `10 / 6 / fix(5) / 6`; $27 \nmid c$: `16 / 8 / fix(5) / 8` |
| $\mathbf{1}[5 \mid c(x)]$ | $+0.12272$ | $+0.12151$ | **$+0.24170$** | $+0.00148$ | $5 \nmid c$: `fix(1) / fix(1) / fix(1) / 6` (`x0=30719`) |
| $\mathbf{1}[7 \mid c(x)]$ | $+0.07929$ | **$-0.17390$** | $-0.10465$ | $+0.11556$ | $7 \nmid c$: `fix(1) / fix(1) / fix(1) / cyc(1)` |
| $\mathbf{1}[11 \mid c(x)]$ | $-0.05130$ | $-0.02296$ | $-0.03915$ | $-0.04590$ | $11 \nmid c$: `fix(1) / fix(1) / fix(1) / cyc(1)` |
| $\mathbf{1}[13 \mid c(x)]$ | $-0.00885$ | $-0.00472$ | $-0.01020$ | $-0.00147$ | $4 \nmid c$: `8 / 8 / 5 / 10`; $8 \nmid c$: `fix(1) / fix(1) / fix(1) / cyc(1)` |

Notice the crisp arithmetic explanation for every nonzero lag-1 correlation: $1[2 \mid c]$ is $+0.128$ on $3x+1$ ($15 \bmod 16 \to 7 \bmod 8$) vs $-0.129$ on $3x+5$ ($7 \bmod 8 \to 5 \bmod 8$ forces $8 \mid c$); $1[5 \mid c]$ is $+0.242$ on $3x+5$ (where $5 \mid x$ is preserved); $1[7 \mid c]$ reflects quadratic-residue transfer mod $7$ under $x \mapsto (3x+d)/2^a$.

---

## Part 2: Ramanujan's 3rd-Order Mock Theta Functions (`p2_mock_theta.c`)

### 2.1 Verified Sparse Watson–Appell–Lerch Identities
All five classical 3rd-order mock theta functions are computed up to $N = 100{,}000$ modulo $M_{\text{out}} = 5040 = 16 \cdot 9 \cdot 5 \cdot 7$ (working mod $4 M_{\text{out}} = 20160$) via:
$$f(q)\,P_1(q) = 1 + 4\sum_{n=1}^{\infty}\frac{(-1)^n q^{n(3n+1)/2}}{1+q^n}, \qquad \omega(q)\,P_2(q) = \sum_{n=0}^{\infty}(-1)^n q^{3n^2+3n}\frac{1+q^{2n+1}}{1-q^{2n+1}},$$
$$2\phi(-q) - f(q) = f(q) + 4\psi(-q) = \frac{\theta_4(q)^2}{P_1(q)}, \qquad 4\chi(q) - f(q) = \frac{3\,\theta_4(q^3)^2}{P_1(q)}.$$
- **Exact direct $q$-series cross-check (`[C]`):** Direct definitions ($f(q)=\sum q^{n^2}/(-q;q)_n^2$, $\omega(q)=\sum q^{2n^2+2n}/(q;q^2)_{n+1}^2$, $\phi(q)=\sum q^{n^2}/(-q^2;q^2)_n$, $\psi(q)=\sum_{n\ge 1} q^{n^2}/(q;q^2)_n$, $\chi(q)=\sum q^{n^2}/\prod_{k=1}^n(1-q^k+q^{2k})$) match the Watson–Appell–Lerch solver in exact `int64_t` for all $0 \le n \le 150$ with **`0` errors**, and exact `int64_t` values match the mod-$5040$ table for $0 \le n \le 230$ with **`0` errors** (`0.29 s` total).

### 2.2 Exact Parity, Mod-$4$, and Lacunarity Theorems (`[P]` + `[R]` + `[C]`)

**Theorem 2.1 (`[P]` — Watson Congruence Hierarchy & Refutation of Lacunary $\alpha(n) \bmod 2$).**
For every $n \ge 0$:
1. $\alpha(n) \equiv p(n) \pmod 4$ (where $f(q) = \sum \alpha(n)q^n$ and $p(n)$ is the partition function).
2. $\phi(n) \equiv \alpha(n) \equiv p(n) \pmod 2$.
3. $\chi(n) \equiv \alpha(n) \pmod 3$.
4. $2 \mid \omega(2k+1)$ for **every** odd index $2k+1 \ge 1$.

*Proof.* (1) $f(q)P_1(q) = 1 + 4(\dots) \equiv 1 \pmod 4 \implies f(q) \equiv 1/P_1(q) = \sum p(n)q^n \pmod 4$. (2) Since $\theta_4(q)^2 = (1 + 2\sum_{a\ge 1}(-1)^a q^{a^2})^2 \equiv 1 \pmod 4$, $2\phi(-q) = f(q) + \theta_4(q)^2/P_1(q) \equiv 2/P_1(q) \pmod 4$, so dividing by $2$ yields $\phi(n) \equiv p(n) \equiv \alpha(n) \pmod 2$. (3) $4\chi(q) - f(q) = 3\,\theta_4(q^3)^2/P_1(q) \equiv 0 \pmod 3 \implies \chi(n) \equiv \alpha(n) \pmod 3$. (4) In $\omega(q)P_2(q) = \sum_{n\ge 0}(-1)^n q^{3n^2+3n}\big(1 + 2\sum_{r\ge 1}q^{r(2n+1)}\big)$, both $P_2(q)$ and $q^{3n^2+3n}$ contain only even powers of $q$, so every odd-power coefficient of $\omega(q)P_2(q)$ is divisible by $2$; dividing by $P_2(q)$ (an even-power series with constant term $1$) forces $2 \mid \omega(2k+1)$ for all $k \ge 0$. $\blacksquare$

- **Refutation (`[P]` + `[C]`):** Neither $\alpha(n) \bmod 2$ nor $\phi(n) \bmod 2$ nor $\chi(n) \bmod 2$ is lacunary: $\alpha(n) \equiv \phi(n) \equiv p(n) \pmod 2$ has odd density **`0.50106`** on odd $n \le 100{,}000$, and $\chi(n) \bmod 2$ has odd density **`0.49826`**.

**Theorem 2.2 (`[P]` from `[R: Waldherr 2011; Andrews–Passary–Sellers–Yee 2017]` + `[C]` — Triple-Map Unconditional Kill for $4 \nmid \omega(x_t)$).**
1. (`[R]` + `[C]`, `0` errors on $n \le 100{,}000$): $\omega(n)$ is odd $\iff n = 6k^2 + 4k$ ($k \in \mathbb{Z}$, count `258/100,001`, zero odd indices).
2. (`[R]` + `[C]`, `0` errors on all $50{,}000$ odd $n \le 100{,}000$): For odd $n \ge 1$,
   $$\omega(n) \equiv 2 \pmod 4 \iff 3n + 2 = p^{4a+1} s^2 \quad (p \text{ prime, } p \equiv 5 \text{ or } 7 \pmod 8,\; a \ge 0,\; s \text{ odd})$$
   $$\iff (n \equiv 1 \text{ or } 7 \pmod 8) \;\wedge\; \sigma_0(3n+2) \equiv 2 \pmod 4.$$
   In particular, **$4 \mid \omega(n)$ for all $n \equiv 3, 5 \pmod 8$** (`0` errors on $25{,}000$ tested).
3. (`[P]` — Triple-Map Unconditional Kill): On **$3x+1$**, **$3x-1$**, AND **$3x+5$**, the **only** infinite orbit (cyclic or divergent) satisfying $4 \nmid \omega(x_t)$ everywhere is the trivial fixed point $\{1\}$ ($\omega(1) = 2$).

*Proof of (3).* By (2), $4 \nmid \omega(x_t)$ forces $x_t \in \{1, 7\} \pmod 8$.
- **On $3x+1$:** Any $x_t \equiv 7 \pmod 8$ has $a_t = 1$ and $v_2(x_{t+1}+1) = v_2(x_t+1)-1$, so in $v_2(x_t+1)-2$ steps it hits $3 \pmod 8 \notin \{1, 7\} \pmod 8$. Thus every $x_t$ must satisfy $x_t \equiv 1 \pmod 8 \implies a_t = 2 \implies x_{t+1} = (3x_t+1)/4 < x_t$ for all $x_t > 1$, forcing termination at $\{1\}$.
- **On $3x-1$:** Any $x_t > 1$ with $x_t \equiv 1 \pmod 8$ has $a_t = 1$ and $v_2(x_{t+1}-1) = v_2(x_t-1)-1$, so in $v_2(x_t-1)-3$ steps it hits $9 \pmod{16} \to 13 \equiv 5 \pmod 8 \notin \{1, 7\} \pmod 8$. Thus every $x_t > 1$ must satisfy $x_t \equiv 7 \pmod 8 \implies a_t = 2 \implies x_{t+1} = (3x_t-1)/4 < x_t$ strictly decreasing, forcing termination at $\{1\}$.
- **On $3x+5$:** Any $x_t \equiv 7 \pmod 8$ maps in one step to $(3x_t+5)/2 \equiv 5 \pmod 8 \notin \{1, 7\} \pmod 8$. Thus every $x_t \equiv 1 \pmod 8 \implies a_t \ge 3 \implies x_{t+1} \le (3x_t+5)/8 < x_t$ for all $x_t > 1$, forcing termination at $\{1\}$. $\blacksquare$

**Theorem 2.3 (`[R]` + `[C]` — Exact Lacunary Parity Law for Ramanujan's $\psi(q)$).**
Across all $1 \le n \le 100{,}000$, with **`0` errors**:
$$\psi(n) \equiv 1 \pmod 2 \iff 24n - 1 = p^{4a+1} s^2 \quad (p \text{ prime } \equiv 23 \pmod{24},\; a \ge 0,\; s \text{ odd}) \iff \sigma_0(24n-1) \equiv 2 \pmod 4.$$
Hence $\psi(n) \bmod 2$ is **lacunary** of asymptotic density $\sim \frac{\pi^2}{3\ln(24N)} \to 0$ (measured odd density: `0.358` at $N=2{,}000$, decaying to `0.25301` at $N=100{,}000$). Because $24n-1 \equiv 23 \pmod{24}$ imposes no modular obstruction on $n$, $\psi(n)$ odd does **not** kill cycles by congruence (and indeed hits `10/404` $3x+d$ cycles plus `{1, 3}` on $5x+1$).

### 2.3 Exact Signs, Dragonette–Andrews–Bringmann–Ono Asymptotics, & Dynamics
- **Exact signed values (`n = 1..230`, exact `int64_t`):**
  - $\alpha(n)$ has strict sign $(-1)^{n-1}$ with **`0` exceptions** (so $\alpha(x_t) > 0$ on all odd iterates).
  - $\omega(n) > 0$ and $\psi(n) > 0$ with **`0` exceptions**.
  - $\phi(n)$ has `4` zeros in $[1, 230]$ (last at $n = 26$; odd signs in $[1, 230]$: `58` positive, `57` negative). $\chi(n)$ has `21` zeros in $[1, 230]$ (last at $n = 80$).
- **Dragonette–Andrews–Bringmann–Ono asymptotic step ratio (`31 \le x, T(x) \le 230`, $45$ $3x+1$ edges):** Comparing $\ln|\alpha(T(x))| - \ln|\alpha(x)|$ against $\pi(\sqrt{T(x)/6} - \sqrt{x/6}) - \frac{1}{2}\ln(T(x)/x)$ gives **`mean |err| = 0.00872`**, **`max |err| = 0.07107`**.
- **Divisibility densities on odd $n \le 100{,}000$ (`50,000` odds):**

| Function | $2 \mid \cdot$ | $4 \mid \cdot$ | $3 \mid \cdot$ | $5 \mid \cdot$ | $7 \mid \cdot$ | Max chain (excl. $x=1$): $3x+1 / 3x-1 / 3x+5 / 5x+1$ |
|---|---:|---:|---:|---:|---:|---|
| $\alpha(n)$ ($f$) | 0.49894 | 0.24794 | 0.33258 | 0.21518 | 0.15142 | $2 \nmid \alpha$: `14 / cyc(5) / fix(5) / cyc(1)` |
| $\omega(n)$ | **1.00000** | **0.84824** | 0.33558 | 0.28780 | 0.24190 | $4 \nmid \omega$: `5 / 5 / 6 / 5` (zero nontrivial cycles!) |
| $\phi(n)$ | 0.49894 | 0.24994 | 0.33332 | 0.20452 | 0.14334 | (identical mod 2 to $\alpha$) |
| $\psi(n)$ | **0.74644** | 0.52124 | 0.32858 | 0.20712 | 0.14234 | $2 \nmid \psi$: `7 / 8 / 10 / cyc(1)` |
| $\chi(n)$ | 0.50174 | 0.25320 | 0.33258 | 0.19920 | 0.14412 | $2 \nmid \chi$: `15 / 14 / 12 / cyc(13)` |

- **Lag-1 correlations:** Across all 4 maps and all mock-theta divisibility indicators (`1[2|α], 1[3|α], 1[5|α], 1[7|α], 1[4|ω], 1[3|ω], 1[5|ω], 1[2|ψ], 1[2|χ]`), every lag-1 correlation is near zero ($|r| \le 0.047$; max $|r| = 0.04674$ for $1[5 \mid \omega]$ on $3x+5$, and $|r| \le 0.022$ on $3x+1$).

---

## Part 3: Serre–Macdonald's 9 Lacunary Dedekind Eta-Powers (`p3_serre_lacunary_eta.c`)

By **Serre's Theorem (1985)** `[R]`, $\eta(\tau)^r = q^{r/24}\sum_{n=0}^{\infty} a_r(n)\,q^n$ is lacunary (density $0$ of $a_r(n) \neq 0$) **if and only if** $r \in \{1, 2, 3, 4, 6, 8, 10, 14, 26\}$. Using dual large primes $Q_1 = 10^9+7$ and $Q_2 = 10^9+9$ (`Q1 != Q2 = 0` across all `1,300,013` entries!) plus exact mod-$210$ (`2·3·5·7`), `p3_serre_lacunary_eta.c` certifies all 9 Serre powers and 4 non-lacunary controls $r \in \{5, 7, 12, 16\}$ up to $N = 100{,}000$ in `2.58 s`.

### 3.1 Exact CM Norm Classification & Unconditional Collatz Kills

| $r$ | Shifted integer $M_r(n)$ | Exact CM / Quadratic Obstruction (`0` errors on $n \le 100{,}000$) | Collatz Consequence |
|---:|---|---|---|
| **1** | $24n+1$ | $24n+1 = \square$ (Euler pentagonal; weight $1/2$) | No modular obstruction; hits `{5,7}` on $3x-1$ |
| **2** | $12n+1$ | CM by $\mathbb{Q}(i) \cap \mathbb{Q}(\sqrt{-3})$: every $p \not\equiv 1 \pmod{12}$ has even $v_p(12n+1)$ | No mod-$8$/mod-$3$ kill; hits `{1,3}` on $5x+1$ |
| **3** | $8n+1$ | $8n+1 = \square$ (Jacobi triangular; weight $3/2$); $n \equiv 0,1 \pmod 3$ | **`[P]` Unconditional kill on $3x+1$** (only $\{1\}$) |
| **4** | $6n+1$ | CM by $\mathbb{Q}(\sqrt{-3})$: every $p \equiv 2 \pmod 3$ has even $v_p(6n+1)$ | No mod-$2$/$3$ kill; hits `{5,7}` ($3x-1$) & all 3 $5x+1$ cycles |
| **6** | $4n+1$ | CM by $\mathbb{Q}(i)$: every $p \equiv 3 \pmod 4$ has even $v_p(4n+1)$ (incl. $p=3$!) | Forbids $n \equiv 2, 5 \pmod 9$; hits `{1,3}` on $5x+1$ |
| **8** | $3n+1$ | CM by $\mathbb{Q}(\sqrt{-3})$: every $p \equiv 2 \pmod 3$ has even $v_p(3n+1)$ (**incl. $p=2$!**) | **`[P]` Unconditional 4-map kill!** (see Theorem 3.1) |
| **10** | $12n+5$ | CM by $\mathbb{Q}(i)$: every $p \equiv 3 \pmod 4$ has even $v_p(12n+5)$ | Hits `{5,7}` ($3x-1$), `{11,...}` ($3x+5$), `{1,3}` ($5x+1$) |
| **14** | $12n+7$ | CM by $\mathbb{Q}(\sqrt{-3})$: every $p \equiv 2 \pmod 3$ has even $v_p(12n+7)$ | Hits `{5,7}` ($3x-1$) & 2 $5x+1$ cycles |
| **26** | $12n+13$ | Sum of $\mathbb{Q}(i) \oplus \mathbb{Q}(\sqrt{-3})$ CM forms: either all odd-exp $p \equiv 1 \pmod 4$ or all $\equiv 1 \pmod 3$ (never $p \equiv 11 \pmod{12}$!) | Hits `{5,7}` ($3x-1$), `{23,...}` ($3x+5$), 2 $5x+1$ cycles |

**Theorem 3.1 (`[P]` from `[R: Serre 1985]` — The $\eta(\tau)^8$ 4-Map Kill & $\eta(\tau)^3$ $3x+1$ Kill).**
1. **$\eta(\tau)^3$ on $3x+1$:** $a_3(x_t) \neq 0 \iff 8x_t+1 = \square \implies x_t \equiv 0 \text{ or } 1 \pmod 3$. For $t \ge 1$ on $3x+1$, $3 \nmid x_t$, so $x_t \equiv 1 \pmod 3$ everywhere, forcing $a_t$ EVEN ($\ge 2$) everywhere and hence $x_{t+1} \le (3x_t+1)/4 < x_t$ for all $x_t > 1$. Only the trivial fixed point $\{1\}$ ($a_3(1) = -3$) survives.
2. **$\eta(\tau)^8$ across $3x+1$, $3x-1$, $3x+5$, and $5x+1$:** Because $\eta(\tau)^8$ is a weight-$4$ CM cusp form for $\mathbb{Q}(\sqrt{-3})$ and $2$ is inert in $\mathbb{Q}(\sqrt{-3})$, $a_8(x) \neq 0 \implies v_2(3x+1)$ is **EVEN** (in particular, for odd $x$, $x \equiv 1 \pmod 4$).
   - **On $3x+1$:** $a_t = v_2(3x_t+1)$ is EVEN ($\ge 2$) everywhere $\implies x_{t+1} \le (3x_t+1)/4 < x_t$ for all $x_t > 1$. **Unconditional zero-nontrivial-cycle & zero-divergence kill** (only $\{1\}$, $a_8(1)=-8$, survives).
   - **On $3x-1$:** $x_t \equiv 1 \pmod 4 \implies a_t = 1 \implies x_{t+1}-1 = \frac{3}{2}(x_t-1)$, reducing $v_2(x_t-1)$ by $1$ per step until $x_k \equiv 5 \pmod 8 \to 7 \equiv 3 \pmod 4$ (where $a_8 = 0$). **Unconditional zero-nontrivial-cycle & zero-divergence kill** (only $\{1\}$ survives).
   - **On $3x+5$:** $x_t \equiv 1 \pmod 4 \implies 3x_t+5 \equiv 0 \pmod 4 \implies a_t \ge 2 \implies x_{t+1} \le (3x_t+5)/4 < x_t$ for all $x_t > 5$. **Unconditional zero-nontrivial-cycle & zero-divergence kill** (only fixed points $\{1\}$ and $\{5\}$, with $a_8(5)=64$, survive).
   - **On $5x+1$ (One-Step Annihilation!):** $a_8(x_t) \neq 0 \implies x_t \equiv 1 \pmod 4 \implies 5x_t+1 \equiv 2 \pmod 4 \implies a_t = 1 \implies x_{t+1} = (5x_t+1)/2$, hence
     $$3x_{t+1} + 1 = \frac{5(3x_t+1)}{2} \implies v_2(3x_{t+1}+1) = v_2(3x_t+1) - 1 \equiv 1 \pmod 2 \implies a_8(x_{t+1}) = 0!$$
     Therefore **no two consecutive $5x+1$ iterates can both have $a_8(x_t) \neq 0$ (max chain length $= 1$, identically!)**. $\blacksquare$

**Theorem 3.2 (`[P]` — Frobenius Mod-$2$ and Mod-$3$ Vanishing on Collatz Iterates).**
For every **even** $r$, $P_1(q)^r \equiv P_1(q^2)^{r/2} \pmod 2$, so **$2 \mid a_r(x_t)$ for every odd iterate $x_t$**. For every $r$ with $3 \mid r$ (including $r = 3, 6, 12$), $P_1(q)^r \equiv P_1(q^3)^{r/3} \pmod 3$, so **$3 \mid a_r(x_t)$ for every Collatz iterate $x_t$ ($t \ge 1$, $3 \nmid x_t$)**.

### 3.2 Complete Lacunarity, Mod-$p$ Contrast, & Collatz Census (`N = 100,000`)

| $r$ | Type | $\text{nz}(\text{all})$ | $\text{nz}(\text{odd},3\nmid)$ | `CM_err` | $2 \mid a_r$ | $3 \mid a_r$ | $5 \mid a_r$ | $7 \mid a_r$ | $r(3x+1)$ | $r(5x+1)$ | Max chain (excl. fixed pts): $3x+1 / 3x-1 / 3x+5 / 5x+1$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | LACUNARY | 0.00517 | 0.00516 | 0 | 0.9948 | 0.9948 | 0.9948 | 0.9948 | $+0.0091$ | $+0.0063$ | `2 / cyc(5) / 3 / 2` |
| 2 | LACUNARY | 0.34788 | 0.34779 | 0 | **1.0000** | 0.6556 | 0.6522 | 0.6522 | $-0.0109$ | $+0.0042$ | `8 / 11 / 11 / cyc(1)` |
| 3 | LACUNARY | 0.00447 | 0.00225 | 0 | 0.9977 | **1.0000** | 0.9982 | 0.9981 | $+0.0085$ | $+0.0082$ | `1 / 1 / 2 / cyc(1)` |
| 4 | LACUNARY | 0.52929 | 0.52918 | 0 | **1.0000** | 0.4899 | 0.6086 | 0.5821 | $+0.0376$ | $+0.0218$ | `24 / cyc(5) / cyc(23) / cyc(1)` |
| 6 | LACUNARY | 0.43545 | 0.36666 | 0 | **1.0000** | **1.0000** | 0.8605 | 0.7555 | $+0.0379$ | $+0.0130$ | `10 / 9 / 13 / cyc(1)` |
| **8** | **LACUNARY** | **0.37065** | **0.19731** | **0** | **1.0000** | 0.8105 | 0.9330 | 0.9210 | $-0.0078$ | **$-0.1743$** | **`6 / 7 / 8 / 1`** |
| 10 | LACUNARY | 0.54920 | 0.54892 | 0 | **1.0000** | 0.6254 | 0.9239 | 0.7978 | $+0.0394$ | $+0.0197$ | `18 / cyc(5) / cyc(11) / cyc(1)` |
| 14 | LACUNARY | 0.51553 | 0.51574 | 0 | **1.0000** | 0.6414 | 0.5949 | 0.9443 | $+0.0304$ | $+0.0182$ | `17 / cyc(5) / 17 / cyc(1)` |
| 26 | LACUNARY | 0.71740 | 0.71716 | 0 | **1.0000** | 0.6388 | 0.8181 | 0.6572 | $+0.0158$ | $-0.0174$ | `34 / cyc(5) / cyc(23) / cyc(1)` |
| 5 | CONTROL | 0.99919 | 0.99907 | — | 0.7461 | 0.4171 | 0.9977 | 0.1453 | $-0.0010$ | $-0.0007$ | `93 / cyc(5) / cyc(3) / cyc(1)` |
| 7 | CONTROL | 0.99999 | 1.00000 | — | 0.7457 | 0.4213 | 0.2791 | 0.9980 | $+0.0000$ | $-0.0000$ | `93 / cyc(5) / cyc(3) / cyc(1)` |
| 12 | CONTROL | 1.00000 | 1.00000 | — | **1.0000** | **1.0000** | 0.2875 | 0.1850 | $+0.0000$ | $+0.0000$ | `93 / cyc(5) / cyc(3) / cyc(1)` |
| 16 | CONTROL | 1.00000 | 1.00000 | — | **1.0000** | 0.3867 | 0.7778 | 0.2317 | $+0.0000$ | $+0.0000$ | `93 / cyc(5) / cyc(3) / cyc(1)` |

The Serre lacunarity chasm is stark: all 4 controls sit at $99.92\%\text{–}100.00\%$ nonzero support, while all 9 Serre powers sit at $0.45\%\text{–}71.74\%$ with `0` CM exceptions, and $r=8$ exhibits the huge $r(5x+1) = -0.17433$ anti-correlation with certified max chain $= 1$.

---

## Part 4: Complete `404`-Cycle ($3x+d$) + `3`-Cycle ($5x+1$) Gate-0 Atlas (`p4_404_cycles_moonshine.c`)

**Corpus Verified Exactly (`[C]`):** `404` primitive nontrivial ($K \ge 2$) positive $3x+d$ cycles ($|d| \le 299$, odd, $3 \nmid d$, `5,943` total elements, `max K = 89`, `max x = 2,277,097`; `387/404` lie completely inside $x \le 100{,}000$, and all `17` overflow cycles have `min x \le 16,099` so their in-table elements eliminate every candidate across all 34 locks, yielding **`+ 0 ov_unk` (100% exact full `404 + 3` certification!)** on every single row!) plus the `3` primitive $5x+1$ cycles (`{1,3}`, `{13,33,83}`, `{17,43,27}`).

### 4.1 Complete Gate-0 Hit Table (`0` Unresolved Overflow Cycles Everywhere)

| Family & Lock | $3x+d$ Hits (`404`) | $5x+1$ Hits (`3`) | Representative Gate-0 Witnesses |
|---|---:|---:|---|
| **Moonshine:** $2 \nmid c(x)$ | **0 / 404** | **0 / 3** | *(none in entire corpus)* |
| **Moonshine:** $4 \nmid c(x)$ | **4 / 404** | **0 / 3** | `(3x+23: 7, K=2)`, `(3x+55: 7, K=2)`, `(3x+119: 11, K=2)`, `(3x+247: 7, K=2)` |
| **Moonshine:** $8 \nmid c(x)$ | **9 / 404** | **1 / 3** | `(3x+5: 19, K=3)`, `(3x+11: 1, K=2)`, `(5x+1: 1, K=2)`, … |
| **Moonshine:** $16 \nmid c(x)$ | **71 / 404** | **2 / 3** | `(3x-217: 881, K=6)`, `(3x-139: 3511, K=7)`, … |
| **Moonshine:** $3 \nmid c(x)$ | **1 / 404** | **0 / 3** | `(3x+247: 5, K=2)` *(unique witness!)* |
| **Moonshine:** $27 \nmid c(x)$ | **7 / 404** | **0 / 3** | `(3x-17: 65, K=4)`, `(3x+7: 5, K=2)`, `(3x+73: 5, K=4)`, … |
| **Moonshine:** $5 \nmid c(x)$ | **2 / 404** | **0 / 3** | `(3x-139: 2059, K=7)`, `(3x+269: 211, K=5)` |
| **Moonshine:** $5 \mid c(x)$ | **36 / 404** | **2 / 3** | `(3x-139: 2795, K=7)`, `(3x-139: 3187, K=7)`, … |
| **Moonshine:** $7 \mid c(x)$ / $11 \mid c(x)$ | **0 / 404** each | **0 / 3** each | *(none in entire corpus)* |
| **Mock Theta:** $2 \nmid \omega(x)$ | **0 / 404** | **0 / 3** | *(impossible for any odd $x$ `[P]`)* |
| **Mock Theta:** $4 \nmid \omega(x)$ | **3 / 404** | **0 / 3** | `(3x+11: 1, K=2)`, `(3x+43: 1, K=3)`, `(3x+203: 1, K=2)` |
| **Mock Theta:** $4 \mid \omega(x)$ | **44 / 404** | **0 / 3** | `(3x-217: 905, K=6)`, `(3x-139: 1931, K=14)`, … |
| **Mock Theta:** $2 \nmid \psi(x)$ | **10 / 404** | **1 / 3** | `(3x+11: 1, K=2)`, `(3x+13: 283, K=5)`, `(5x+1: 1, K=2)`, … |
| **Mock Theta:** $2 \nmid \alpha(x)$ ($\equiv \phi(x)$) | **17 / 404** | **2 / 3** | `(3x-1: 5, K=2)`, `(3x+5: 23, K=3)`, `(5x+1: 1, K=2)`, … |
| **Mock Theta:** $2 \nmid \chi(x)$ | **6 / 404** | **1 / 3** | `(3x+11: 1, K=2)`, `(3x+37: 29, K=3)`, `(5x+1: 13, K=3)`, … |
| **Serre Eta:** $a_1(x) \neq 0$ / $= 0$ | **3** / **255** | **0** / **2** | `!=0`: `(3x-1: 5, K=2)`, `(3x+11: 1, K=2)`, `(3x+17: 1, K=2)` |
| **Serre Eta:** $a_2(x) \neq 0$ / $= 0$ | **12** / **8** | **2** / **0** | `!=0`: `(3x-11: 19, K=3)`, `(3x+17: 1, K=2)`, … |
| **Serre Eta:** $a_3(x) \neq 0$ / $= 0$ | **0** / **319** | **1** / **2** | `!=0`: **ONLY `(5x+1: 1, K=2)`** (`0/404` $3x+d$ cycles!) |
| **Serre Eta:** $a_4(x) \neq 0$ / $= 0$ | **36** / **5** | **3** / **0** | `!=0`: hits all 3 $5x+1$ cycles + `(3x-1: 5, K=2)`, `(3x-1: 17, K=7)` |
| **Serre Eta:** $a_6(x) \neq 0$ / $= 0$ | **8** / **13** | **1** / **0** | `!=0`: `(3x+11: 1, K=2)`, `(3x+23: 7, K=2)`, … |
| **Serre Eta:** $a_8(x) \neq 0$ / $= 0$ | **3** / **28** | **0** / **0** | `!=0`: `(3x+17: 1, K=2)`, `(3x+145: 1, K=2)`, `(3x+229: 37, K=3)` |
| **Serre Eta:** $a_{10}(x) \neq 0$ / $= 0$ | **41** / **1** | **1** / **0** | `=0`: unique witness `(3x+269: 259, K=5)` |
| **Serre Eta:** $a_{14}(x) \neq 0$ / $= 0$ | **25** / **4** | **2** / **0** | `!=0`: `(3x-1: 5, K=2)`, `(3x+7: 5, K=2)`, … |
| **Serre Eta:** $a_{26}(x) \neq 0$ / $= 0$ | **77** / **0** | **2** / **0** | `=0`: **0 / 404** and **0 / 3**! |

Note why the `3` Gate-0 hits for $a_8(x) \neq 0$ (`3x+17`, `3x+145`, `3x+229`) all have $d \equiv 1 \pmod 4$: staying in $x \equiv 1 \pmod 4$ forces $a_t \ge 2$, which contracts whenever $x > d$ (killing $d = 1$ unconditionally) but allows cycles below $d$ for $d \in \{17, 145, 229\}$. Similarly, all `4` hits for $4 \nmid c(x)$ (`3x+23`, `3x+55`, `3x+119`, `3x+247`) have $d \equiv 7 \pmod 8$, allowing $a_t \ge 2$ contraction inside $x \equiv 3 \pmod 4$.

---

## Honest Epistemic Barrier (`[H]` — Sealing Continent 298 / Test 325)

Every unconditional Collatz kill proved in Continent 298 — $2 \nmid c(x_t)$ and $4 \nmid c(x_t)$ (`3x+1`), $27 \nmid c(x_t)$ (`3x-1`), $4 \nmid \omega(x_t)$ (`3x+1`, `3x-1`, `3x+5`), $a_3(x_t) \neq 0$ (`3x+1`), and $a_8(x_t) \neq 0$ (`3x+1`, `3x-1`, `3x+5`, plus max-chain $= 1$ on `5x+1`) — operates **strictly by factoring through a finite modular or $2$-adic valuation obstruction** ($x_t \equiv 7 \pmod 8$, $x_t \equiv 3 \pmod 4$, $x_t \equiv 2 \pmod 3$, $x_t \in \{1,7\} \pmod 8$, $x_t \equiv 1 \pmod 3$, or $v_2(3x_t+1) \equiv 0 \pmod 2$).

Conversely:
1. **No global Collatz constraint emerges from Moonshine, mock theta, or Serre eta coefficients:** On generic $3x+1$ trajectories, $c(x_t)$ is divisible by $2, 3, 5, 7, 11$ with dense asymptotic frequencies ($87.4\%, 66.8\%, 67.8\%, 38.9\%, 18.1\%$ on odd $3 \nmid x$), $\omega(x_t)$ is divisible by $4$ on $84.8\%$ of odd iterates, and all 9 Serre eta-powers vanish on $28.3\%\text{–}99.8\%$ of odd iterates (with $100\%$ of the complementary sets — e.g., $4 \mid c(x_t)$, $4 \mid \omega(x_t)$, $a_r(x_t) = 0$ — wide open to arbitrary $2$-adic step words and well-populated by nontrivial $3x+d$ cycles!).
2. **Modular/mock-modular/CM Fourier coefficients fail to couple multiplicatively across the affine step $x \mapsto (3x+1)/2^a$:** Beyond the deterministic residue-class transfers mod $2, 3, 4, 5, 7, 8$, all remaining lag-1 correlations collapse to noise ($|r| < 0.05$ for every mock theta indicator and every higher-prime Moonshine indicator $p \ge 13$).
3. **Verdict (`[H]`):** Continent 298 (`Test 325`) is cleanly sealed as a **rich source of exact local/structural orbit-restriction kills** (notably the $\eta^8$ 4-map kill, the $\omega \bmod 4$ triple-map kill, and the elementary binomial proofs of the Moonshine $4 \nmid c$, $27 \nmid c$, and $5 \nmid c$ laws) with **zero viable path to global Collatz cycle elimination or non-divergence**.
