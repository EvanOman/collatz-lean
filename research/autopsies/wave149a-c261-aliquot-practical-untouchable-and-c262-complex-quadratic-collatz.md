# Wave 149A — Continent 261 (Aliquot-Sum, Practical-Output, Untouchable-Output & Collatz–Aliquot Commutation Dynamics, Test 288) & Continent 262 (Complex-Quadratic Collatz Dynamics in Euclidean Rings $\mathbb{Z}[\sqrt{-2}], \mathbb{Z}[i], \mathbb{Z}[\omega], \mathbb{Z}[\omega_7]$ & The Complex-Twin Barrier, Test 289)

> **Wave:** 149A (Continents `261–262`, Elimination Filter Tests `288–289`, **Candidate Dossier `#97`**)  
> **Methodology:** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) (Stage-1 exact-arithmetic C11 & Python fast-kill + proof construction, `0` LOC Lean)  
> **Status:** Both sub-tracks independently replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero warnings, zero errors) and hygiene-clean.

---

## Part I — Continent 261 (Test 288): Aliquot-Sum $s(n) = \sigma(n) - n$, Practical-Output ($3x_t+1$ Practical), Untouchable-Output, & Collatz–Aliquot Commutation ($s \circ T = T \circ s$) Dynamics

# Wave 149A-A (`Continent 261`, `Test 288`): Aliquot-Sum, Practical-Output, Untouchable-Output, & Collatz–Aliquot Commutation Dynamics

**Wave:** 149A-A (Stage-1 Exact Proof Construction, Exhaustive C11/Python Verification, & Gate-0 Calibration; `0` LOC Lean per `docs/METHODOLOGY.md`)  
**Status:** Independently replay-verified (`p1_theory_and_automaton.py`, `p1_practical.c`, `p2_coincidence_commutator.c`, `p3_untouchables.c`, `p4_aliquot_and_404cycles.c`, `verify_exact.py`, `replay.sh`; `gcc -O2 -Wall -Wextra -Werror -std=c11`, `0` warnings, `0` errors; full 6-stage replay completes in `4.53 s` under `ulimit -v 240000` and `timeout 12s` per binary/script).  
**Prior-Art Orthogonality:** Distinct from `Continent 241` (which proved the Coprime-Abundancy Wall $> 10^{185}$ for consecutive odd abundant integers, the $v_2(\sigma(x)) \le 1$ contraction theorem, and $\mathbb{E}[I(x_0) I(x_1)] = 6/5$ on $\mathbb{Z}_{(6)}^\times$) and `Continent 255` (which proved the exact `222` square-chain cap via $(4m_2 - 3m_0)(4m_2 + 3m_0) = 7$). This continent investigates five new aliquot-theoretic territories along Syracuse orbits $T(x) = (3x + 1)/2^{v_2(3x+1)}$: Stewart practical and $C$-almost-practical outputs $3x_t + 1$, exact coincidence $s(x) = T(x)$, Collatz–Aliquot commutation $s(T(x)) = T(s(x))$, exact even untouchability $3x_t + 1 \notin \operatorname{Im}(s)$ and preimage multiplicity $r_s(3x_t + 1)$, and aliquot stopping time $L_{\mathrm{aliq}}(x_t)$ across all `404` real primitive `3x ± d` cycles (`5,943` nodes) and `5x + 1`.  
**Epistemic Legend:** `[P]` unconditionally proved; `[C]` exact/certified computation; `[R: ...]` conditional on a named conjecture or external theorem; `[H]` heuristic scaling or global barrier assessment.

---

## Executive Summary of Headline Results

| # | Result / Theorem | Epistemic Tag | Gate-0 Calibration (`3x-1`, `3x+5`, `5x+1`, `404` Cycles) |
|---|---|---|---|
| **1** | **Theorem 261.1 (Exact Practical-Output Valuation Law & $C \le 2$ Sharp Phase-Transition Kill):** For every odd $x \ge 1$, $3x + 1 = 2^a y$ ($3 \nmid y$) is **never practical when $a = 1$** ($P^-(y) \ge 5 > \sigma(2) + 1 = 4$), and at $a = 2$ is practical only if $y = 1$ or $P^-(y) \in \{5, 7\}$. Extending to the Stewart defect $\Delta_{\mathrm{prac}}(n) := \max_{j \ge 2}(p_j - \sigma(\prod_{i<j} p_i^{e_i}) - 1)_+$, every orbit with $\Delta_{\mathrm{prac}}(3x_t + 1) \le 2$ satisfies $a_t = 1 \implies 5 \mid x_{t+1}$, which unconditionally forbids `11`, `121`, and `1221`, forces Karp minimum mean valuation $\mu^* = 7/4$ (mod `5`) and $\mu^* = 7/3$ (mod `35`), contracts every $a = 1$ return block by $\le 512/625$, and **unconditionally kills all nontrivial cycles and all divergent orbits for all $C \le 2$**. Exact phase transition at $C = 3$: $\mu^*(C) = 3/2 < \log_2 3$ for $C \in \{3, 4, 5, 6\}$ (`max_a1_run = 3`). | `[P]` + `[C]` | **`5x+1` $\{1, 3\}$** is **100% pure practical ($C = 0$)** (`6, 16`, $a_0 = 1$ allowed via $3 \mid (5x+1)$); **`2 / 404`** `3x ± d` cycles are **100% pure practical ($C = 0$)** inside $x_t < d$ (`3x+17` $\{1, 5\}$, `3x+247` $\{11, 35\}$); **`0`** $a_t = 1$ cycles survive $C \le 2$, then **`4`** appear immediately at **$C = 3$** (`3x-1` $\{5, 7\}$, `3x+11` $\{1, 7\}$, `3x+23` $\{7, 11\}$, `3x+119` $\{11, 19\}$). |
| **2** | **Theorem 261.2 (Exact $s(x) = T(x)$ Prime Uniqueness, Semiprime Factorization, & Certified $a = 1$ Abundancy Walls):** On `3x + 1`, $x = 5$ is the **unique prime** satisfying $s(x) = T(x)$, and every semiprime $x = pq$ solution satisfies $(3p - 2^a)(3q - 2^a) = 2^{2a} + 3 \cdot 2^a - 3$ (yielding exact solutions $93, 4213, 7061, 3656021$ for $a \le 20$). At $a = 1$, $s(x) = T(x)$ forces $I(x) > 5/2$, yielding certified lower bounds $x \ge 2{,}297{,}295$ (exact B&B min for all odd $x$) and **$x > 10^{26.9364}$ (27 digits, 60-digit Lagrangian)** on $\mathbb{Z}_{(6)}^\times$. Exhaustive census ($x < 10^6$): exactly **`5`** solutions (`5, 93, 4213, 7061, 13405`), **`0`** at $a \in \{1, 2\}$. | `[P]` + `[C]` | **`3x-1`** prime solutions are the **Wagstaff primes** $(2^q + 1)/3$ (`3, 11, 43, 683, 2731, 43691, 174763` below $10^6$; `9` total solutions); **`5x+1`** has unique prime solution $x = 3$ (`1` total below $10^6$, $a = 1$ wall $> 10^{21.6153}$); **`24 / 5,943`** nodes across the `404` cycles hit $s(x) = T_d(x)$. |
| **3** | **Theorem 261.3 (Collatz–Aliquot Commutator $s(T(x)) = T(s(x))$ & Odd Aliquot Parity Lock):** On odd non-square $x > 1$, a prime $p$ commutes iff $T(p)$ is **prime** (never $T(p) = 1$, since $s(1) = 0 \neq 1 = T(1)$); `9,589 / 41,537` (`23.09%`) odd primes $< 500{,}000$ commute (`0` violations). Composite witnesses below $500{,}000$: **`34`** (`22` Type-I with $s(T) = T(s) = 1$, predicted scaling $\asymp \sqrt{N}/(\log N)^2$; `12` Type-II with value $> 1$, scaling $\asymp \log N$). Meanwhile $2 \mid s(x) \iff x = m^2$, locking $a = 2$ and capping consecutive even-$s(x_t)$ chains on `3x + 1` at length **$\le 2$** (`0` length-3 chains via `C255`'s `222` kill; `0` cycles/divergent orbits). | `[P]` + `[C]` + `[H]` | **`5x+1`** has **`0 / 41,537`** prime commuters (`[P]`: $T_5(1) = 3$ is unreachable by odd $s(n)$!) and only `4` composite witnesses; **`3x-1`** has `9,497` prime + `21` composite commuters and allows **upward** even-$s$ chains (`81 -> 121`); `404` cycles host `121` prime + `22` composite commuters. |
| **4** | **Theorem 261.4 (100%-Exact Even Aliquot-Image Completeness, Mod-6 Untouchability Asymmetry, & Haar Independence):** For every even $n \le N$, all aliquot preimages $s(m) = n$ satisfy $m \le 2(N-1)$ (even $m$), $m = p^2$ ($p \le N-1$), or $m = k^2$ (odd composite $k \le (N-1)^{2/3}$), yielding a **100% exact** sieve up to $N = 300{,}000$ (`OEIS A005114` verified). The channels $s(2q) = 3x + 1$ ($q = 3x - 2$) and $s(4q) = 3x + 1$ ($q = x - 2$) touch `40.63%` of all `3x + 1` outputs (`0` violations). Untouchable rates ($n \le 300{,}000$): `0 mod 6` **`37.80%`**, `3x-1` (`2 mod 6`) **`24.57%`**, `3x+1` (`4 mod 6`) **`24.65%`** (`26.59%` on $\mathbb{Z}_{(6)}^\times$, since $x \equiv 5 \bmod 6$ is locked out of $s(4q)$), `5x+1` **`34.29%`**. Unconditional $\operatorname{corr}(r_s(3x_t+1), r_s(2x_{t+1})) = +0.5610$ is purely an $a = 1$ identity artifact; conditioned on $a \ge 2$ it collapses to **`-0.0168`**, and lag-1 untouchability correlation is **`+0.0029`** (Haar i.i.d.). | `[P]` + `[C]` | **`3x+247` $\{7, 67\}$** (`outputs = 268, 448`) is an **exact 100% pure untouchable cycle** (`1 / 404`); `3x+1` admits length-`6` untouchable chains (containing consecutive $a = 1$ upward bursts), `3x-1` and `5x+1` admit length-`8` chains. |
| **5** | **Aliquot Stopping-Time Dynamics (`L_aliq`), Exact `5x+1` Lag-1 Rational `18/13`, & `404`-Cycle Audit:** Across all `50,000` odd $x < 100{,}000$, `98.566%` (`49,283`) terminate at `0` (`mean = 5.4986`, `median = 4`, `max = 76` at $x = 79{,}755$), `1.214%` (`607`) enter cycles (first: $25 \to 6$), and `0.220%` (`110`) exceed $10^7$ (first: $1521 = 39^2 \to 858 \to \dots$). Along `3x + 1` on $\mathbb{Z}_{(6)}^\times$, $\operatorname{corr}(\log(s/x))$ oscillates `(-0.0790, +0.0984)` at lags `1, 2` while $\operatorname{corr}(L_{\mathrm{aliq}})$ decays to `(-0.0128, +0.0228)`. On `5x + 1` ($\mathbb{Z}_{(10)}^\times$), we prove $\mathbb{E}[I(x_0)I(x_1)] = 18/13 = 1.384615$ (empirical `1.384598`, complementing `C241`'s $6/5$). | `[P]` + `[C]` + `[H]` | Across all **`5,943` nodes** of the `404` real primitive cycles (`5,822` terminating, `118` cycle-hitting, `3` $> 10^7$), **`mean L_aliq = 3.2437`** vs size-matched $\mathbb{Z}_{(6)}^\times$ baseline **`3.3263`** (`-2.5%`, no global obstruction). |

---

## 1. Pillar 1 — Practical-Output Valuation Law & Sharp $C \le 2$ Phase-Transition Kill (`[P]` + `[C]`)

### 1.1 Exact Practical-Output Theorem (`[P]`)

Recall Stewart's (1954) exact characterization: a positive integer $n = \prod_{i=1}^r p_i^{e_i}$ ($p_1 < p_2 < \dots < p_r$, $e_i \ge 1$) is **practical** (every $1 \le m \le \sigma(n)$ is a sum of distinct divisors of $n$) if and only if $n = 1$, or $p_1 = 2$ and
$$p_j \;\le\; \sigma\!\left(\prod_{i=1}^{j-1} p_i^{e_i}\right) + 1 \qquad \text{for every } 2 \le j \le r.$$
Define the **Stewart practical defect** of any even integer $n \ge 2$ by
$$\Delta_{\mathrm{prac}}(n) \;:=\; \max_{2 \le j \le r} \left(p_j - \sigma\!\left(\prod_{i=1}^{j-1} p_i^{e_i}\right) - 1\right)_+ \;\ge\; 0,$$
with $\Delta_{\mathrm{prac}}(2^a) = 0$. Thus $n$ is practical iff $\Delta_{\mathrm{prac}}(n) = 0$, and $n$ is **$C$-almost-practical** iff $\Delta_{\mathrm{prac}}(n) \le C$.

**Theorem 261.1A (Universal $3x + d$ Practical-Output Valuation Law `[P]`):** Let $d$ be an odd integer with $3 \nmid d$, and let $x \ge 1$ be odd with $3x + d > 2$. Write $3x + d = 2^a y$ with $a = v_2(3x + d) \ge 1$, $y$ odd, and $3 \nmid y$. Then:
1. If $a = 1$, then $y > 1$ and $P^-(y) \ge 5 > 4 = \sigma(2) + 1$, so **$3x + d$ is never practical**; in fact $\Delta_{\mathrm{prac}}(3x + d) \ge P^-(y) - 4 \ge 1$.
2. If $a = 2$, then $\sigma(4) + 1 = 8$, so $3x + d$ is practical **only if** $y = 1$ or $P^-(y) \in \{5, 7\}$.
3. More generally, whenever $3x + d$ is practical with $y > 1$, $P^-(y) \le 2^{a+1} - 1$, forcing $a \ge \lceil \log_2(P^-(y) + 1)\rceil - 1 \ge 2$. Conversely, $3x + d$ is **automatically practical** whenever $2^{2a+1} > 3x + d$ (since then every prime factor of $y$ is $\le y < 2^{a+1}$).

*Proof:* Since $3 \nmid (3x + d)$ and $y$ is odd, every prime factor of $y$ is $\ge 5$. At $j = 2$, Stewart's threshold is $\sigma(2^a) + 1 = (2^{a+1} - 1) + 1 = 2^{a+1}$. For $a = 1$, $3x + d > 2$ forces $y > 1$, hence $p_2 = P^-(y) \ge 5 > 4$, giving $\Delta_{\mathrm{prac}}(3x + d) \ge P^-(y) - 4 \ge 1$. For $a = 2$, $p_2 \le 8$ with $p_2 \ge 5$ prime forces $p_2 \in \{5, 7\}$. If $2^{2a+1} > 3x + d = 2^a y$, then $y < 2^{a+1}$, so $p_j \le y < 2^{a+1} \le \sigma(\prod_{i<j} p_i^{e_i}) + 1$ for every $j \ge 2$. $\square$

**Corollary 261.1B (3-Line Unconditional Pure-Practical Kill on `3x + 1` and `3x - 1` `[P]`):**
1. On `3x + 1`, $3x + 1 \ge 4 > 2$ for every odd $x \ge 1$. If $3x_t + 1$ is practical at every step, then $a_t \ge 2$ everywhere, so $T(x_t) \le (3x_t + 1)/4 < x_t$ for all odd $x_t > 1$. Hence **zero nontrivial `3x + 1` cycles and zero divergent `3x + 1` orbits** have $3x_t + 1$ practical at every step.
2. On `3x - 1`, $3x - 1 > 2$ for every odd $x > 1$, so $a_t \ge 2 \implies T_{3,-1}(x_t) \le (3x_t - 1)/4 < x_t$; hence `3x - 1` also has **zero nontrivial positive pure-practical-output cycles**.
3. **Exact Gate-0 Failure Modes:**
   - **Multiplier $5$ (`5x + 1`):** $3 \mid (5x + 1)$ holds whenever $x \equiv 1 \pmod 3$, permitting $p_2 = 3 \le 4 = \sigma(2) + 1$ at $a = 1$. Thus `5x + 1` admits $a = 1$ practical outputs and hosts the **100% pure practical cycle $\{1, 3\}$** ($5\cdot 1 + 1 = 6$, $5\cdot 3 + 1 = 16$).
   - **Offset $d > 1$ (`3x + d`):** Although $a_t \ge 2$ is still forced everywhere, $(3x + d)/4 > x \iff x < d$. Hence nontrivial pure-practical-output cycles of `3x + d` ($d > 1$) CAN exist, and must lie strictly inside $1 \le x_t < d$ (realized in Pillar 4 by **`3x + 17` $\{1, 5\}$** and **`3x + 247` $\{11, 35\}$**!).

### 1.2 Sharp Almost-Practical Phase Transition at $C = 2 \to C = 3$ (`[P]` + `[C]`)

Does the unconditional kill collapse immediately if we relax practical ($\Delta_{\mathrm{prac}} = 0$) to $C$-almost-practical ($\Delta_{\mathrm{prac}} \le C$)? Remarkably, it **survives unconditionally through $C = 2$**, and breaks at the exact integer threshold $C = 3$:

**Theorem 261.1C (Unconditional $\Delta_{\mathrm{prac}}(3x_t + 1) \le 2$ Kill `[P]`):** On `3x + 1`, **zero nontrivial cycles and zero divergent orbits** satisfy $\Delta_{\mathrm{prac}}(3x_t + 1) \le 2$ at every step $t \ge 0$.

*Proof:* Suppose $(x_t)_{t \ge 0}$ is a `3x + 1` orbit with $x_t > 1$ and $\Delta_{\mathrm{prac}}(3x_t + 1) \le 2$ for all $t \ge 0$. If $a_t \ge 2$ for all sufficiently large $t$, then $x_t$ strictly decreases to $1$, contradiction. Thus $a_t = 1$ occurs infinitely often, at times $t_0 < t_1 < t_2 < \dots$. Note that $x_t = 3$ can occur at most at $t = 0$ (where $3 \to 5 \to 1$), so $x_t \ge 5$ and $3 \nmid x_t$ for all $t \ge 1$.
Whenever $a_t = 1$, $3x_t + 1 = 2 x_{t+1}$ with $x_{t+1} \ge 5$ and $3 \nmid x_{t+1}$, so $\Delta_{\mathrm{prac}}(2 x_{t+1}) \le 2$ forces $P^-(x_{t+1}) \le \sigma(2) + 1 + 2 = 6$, hence **$5 \mid x_{t+1}$**.
Now track $x_{t+j} \pmod 5$ starting from $x_{t+1} \equiv 0 \pmod 5$ along any block $(a_t, a_{t+1}, \dots, a_{t+L-1})$ between consecutive $a = 1$ steps ($a_t = a_{t+L} = 1$, $a_{t+1}, \dots, a_{t+L-1} \ge 2$):
- **`L = 1` (`11`):** $2 x_{t+2} = 3 x_{t+1} + 1 \equiv 1 \pmod 5 \implies x_{t+2} \equiv 3 \not\equiv 0 \pmod 5$, forbidding $a_{t+1} = 1$.
- **`L = 2, a_{t+1} = 2` (`121`):** $4 x_{t+2} \equiv 1 \pmod 5 \implies x_{t+2} \equiv 4 \pmod 5$, so $2 x_{t+3} = 3 x_{t+2} + 1 \equiv 3 \not\equiv 0 \pmod 5$, forbidding $a_{t+2} = 1$.
- **`L = 3, (a_{t+1}, a_{t+2}) = (2, 2)` (`1221`):** $4 x_{t+3} \equiv 3(4)+1 \equiv 3 \pmod 5 \implies x_{t+3} \equiv 2 \pmod 5$, so $2 x_{t+4} = 3(2)+1 \equiv 2 \not\equiv 0 \pmod 5$, forbidding $a_{t+3} = 1$.

Check the exact contraction of $x = x_{t_j} \ge 5$ over every remaining return block of length $L$:
- If $L = 2$ ($a_{t_j+1} \ge 3$): $x_{t_{j+1}} \le \frac{3((3x+1)/2) + 1}{8} = \frac{9x + 5}{16} < x$ for all $x \ge 1$.
- If $L = 3$ ($a_{t_j+1} + a_{t_j+2} \ge 5$): maximized at $(1, 2, 3)$, giving $x_{t_{j+1}} \le \frac{27x + 23}{64} < x$ for all $x \ge 1$.
- If $L \ge 4$ ($a_{t_j+1}, \dots, a_{t_j+L-1} \ge 2$): each step multiplies by at most $\frac{3}{2^{a_i}}(1 + \frac{1}{3 x_i}) \le \frac{3}{2^{a_i}} \cdot \frac{16}{15} = \frac{16}{5 \cdot 2^{a_i}}$, and $\sum_{i=0}^{L-1} a_{t_j+i} \ge 2L - 1$, so
  $$x_{t_{j+1}} \;\le\; \frac{(16/5)^L}{2^{2L - 1}}\, x_{t_j} \;=\; 2 \left(\frac{4}{5}\right)^L x_{t_j} \;\le\; \frac{512}{625}\, x_{t_j} \;<\; x_{t_j}.$$
Thus $(x_{t_j})_{j \ge 1}$ is strictly decreasing in $\mathbb{Z}_{>0}$, impossible on any nontrivial cycle or divergent orbit. $\square$

**Exact Finite-State Karp Minimum-Mean-Valuation Automaton (`p1_theory_and_automaton.py`, `[P]` + `[C]`):**
Because $2^a \pmod M$ is periodic of period $\operatorname{ord}_M(2)$, restricting to $a \le \operatorname{ord}_M(2) + 3$ gives the **exact** minimum mean valuation $\mu^*(C)$ over **unbounded** $a_t \ge 1$ on $\mathbb{Z}/M\mathbb{Z}$ (log-threshold $\log_2 3 = 1.584963$):

| Defect Class $C$ | Active Modular Constraints ($a = 1$, $a = 2$) | Modulus $M$ | $\operatorname{ord}_M(2)$ | Exact Karp $\mu^*(C)$ | Max $a = 1$ Run | Verdict |
|---|---|---:|---:|---|---:|---|
| $C = 0$ (practical) | $a = 1$ forbidden; $a = 2 \implies P^-(y) \in \{5, 7\}$ | `35` | `12` | **`17/7 = 2.428571`** | `0` | **KILLED ($\gg \log_2 3$)** |
| $C \in \{1, 2\}$ ($a_1$ only) | $a = 1 \implies 5 \mid y$; $a \ge 2$ free | `5` | `4` | **`7/4 = 1.750000`** | `1` | **KILLED ($> \log_2 3$)** |
| $C \in \{1, 2\}$ ($a_1, a_2$) | $a = 1 \implies 5 \mid y$; $a = 2 \implies P^-(y) \in \{5, 7\}$ | `35` | `12` | **`7/3 = 2.333333`** | `1` | **KILLED ($\gg \log_2 3$)** |
| **$C \in \{3, 4, 5, 6\}$** | $a = 1 \implies P^-(y) \in \{5, 7\}$ (lower: $a \ge 2$ free, $M=35$; upper: $C=3$, $M=385$) | `35` / `385` | `12` / `60` | **`3/2 = 1.500000`** | **`3`** | **SURVIVES ($< \log_2 3$)** |
| $C \in \{7, 8\}$ | $a = 1 \implies P^-(y) \in \{5, 7, 11\}$; $a \ge 2$ free | `385` | `60` | `19/13 = 1.461538` | `5` | SURVIVES ($< \log_2 3$) |

By sandwich monotonicity (`M = 35` lower bound $=$ `M = 385` upper bound), $\mu^*(C) = 3/2$ **identically** for every $C \in \{3, 4, 5, 6\}$.

### 1.3 Exhaustive Practical-Output Census & Longest Chains (`p1_practical.c`, `[C]`)

Verified across all `250,000` odd $x < 500{,}000$ (with OEIS `A005153` first-20 self-test `OK`):
- **Invariant violations:** `3x + 1` practical at $a = 1$: **`0`**; `3x + 1` practical at $a = 2$ with $y > 1, P^-(y) > 7$: **`0`**; `3x - 1` practical at $x > 1, a = 1$: **`0`**.
- **Residue-class density (`n <= 1,500,000` even, `250,000` per class):**
  - Generic $n \equiv 0 \pmod 6$: `91,176 / 250,000` (**`36.4704%`**).
  - **`3x + 1`** ($n \equiv 4 \pmod 6$): `25,306 / 250,000` (**`10.1224%`**; $\mathbb{Z}_{(6)}^\times$: `16,872 / 166,667 = 10.1232%`) — a **`3.60x` suppression** relative to $0 \pmod 6$ because $3 \nmid (3x+1)$ kills $p_2 = 3$.
  - **`3x - 1`** ($n \equiv 2 \pmod 6$): `25,287 / 250,000` (**`10.1148%`**; $\mathbb{Z}_{(6)}^\times$: `10.1070%`).
  - **`5x + 1`** (all odd $x < 500{,}000$): `35,781 / 250,000` (**`14.3124%`** — `+41.4%` higher than `3x+1`), of which **`7,992` (`22.34%` of all practical `5x+1` outputs!)** occur at **`a = 1`**.
- **Valuation stratification of `3x + 1` practical rate:** $a = 1$: **`0.000%`** (`0/125,000`); $a = 2$: `10.166%` (`6,354/62,500`); $a = 3$: `20.746%`; $a = 4$: `27.987%`; $a = 5$: `41.155%`; $a = 6$: `55.618%`; $a = 7$: `62.366%`; $a = 8$: `65.711%`; $a = 9$: `73.770%`; $a \ge 10$: **`100.000%`** (certifying our automatic-practicality bound $2^{2a+1} > 3x + 1$, which triggers at $a \ge 10$ for all $x < 500{,}000$).
- **Longest consecutive $\Delta_{\mathrm{prac}}(3x_t + 1) \le C$ chains ($1 < x_0 < 500{,}000$, halting at $x_t = 1$):**
  - **$C = 0$:** max length **`5`** at $x_0 = 16{,}069$: `16069 -(a=4)-> 3013 -(a=4)-> 565 -(a=5)-> 53 -(a=5)-> 5 -(a=4)-> 1` (`max_peak/x_0 = 1.0000`, strictly descending).
  - **$C = 1, 2$:** max length **`6`** at $x_0 = 171{,}405$: `171405 -(a=3,g=1)-> 64277 -(a=6,g=0)-> 3013 -> 565 -> 53 -> 5 -> 1`; global `max_peak/x_0 = 1.6667` (from $3 \to 5 \to 1$, confirming `max_a1_run = 1`).
  - **$C = 3, 6$:** max length **`8`** at $x_0 = 230{,}833$: `230833 -> 173125 -> 32461 -> 12173 -> 4565 -> 107 -(a=1,g=3)-> 161 -(a=2,g=3)-> 121 -> 91`; global `max_peak/x_0 = 3.3750` at $x_0 = 243{,}503$, realizing the exact `(3/2)^3 = 27/8 = 3.375` burst of our theoretical `max_a1_run = 3`!
- **Canonical `3x + 1` glides (`verify_exact.py`, `[C]`):** Practical output rates stay tightly near bulk `10.12%` (`x0=27`: `5/41 = 12.2%`, max run `2`; `703`: `7/62 = 11.3%`, max run `2`; `9663`: `7/66 = 10.6%`, max run `2`; `77031`: `18/129 = 14.0%`, max run `3`).

---

## 2. Pillar 2 — Coincidence $s(x) = T(x)$, Commutator $s(T(x)) = T(s(x))$, & Odd Aliquot Parity (`[P]` + `[C]` + `[H]`)

### 2.1 Coincidence Equation $s(x) = T(x)$: Prime Uniqueness, Semiprime Factorization, & Abundancy Walls (`[P]` + `[C]`)

For odd $x \ge 1$ with $a = v_2(3x + 1)$, the coincidence $s(x) = T(x)$ is equivalent to the exact abundancy identity
$$I(x) \;:=\; \frac{\sigma(x)}{x} \;=\; 1 + \frac{3}{2^a} + \frac{1}{2^a x}.$$
In particular, $s(x) = T(x)$ is odd, so $x$ is **non-square**.

**Theorem 261.2A (Exact Prime Solutions & Semiprime Diophantine Factorization `[P]`):**
1. **Prime Uniqueness on `3x + 1` (`[P]`):** For odd prime $p$, $s(p) = 1$, so $s(p) = T(p) \iff 3p + 1 = 2^a \iff a = 2k$ and $p = (4^k - 1)/3 = (2^k - 1)(2^k + 1)/3$. For $k \ge 3$, both $2^k - 1 \ge 7$ and $2^k + 1 \ge 9$, so dividing the multiple of $3$ by $3$ still leaves two factors $\ge 3$ (composite). Hence **`x = 5` ($a = 4$) is the unique prime solution to $s(x) = T(x)$ on `3x + 1`**.
2. **Gate-0 Prime Contrast (`[P]`):**
   - On **`3x - 1`**: $s(p) = T_{3,-1}(p) \iff 3p - 1 = 2^a \iff p = (2^a + 1)/3$, which is the sequence of **Wagstaff primes** (`OEIS A000979`: $p = 3, 11, 43, 683, 2731, 43691, 174763, \dots$ for $a = 3, 5, 7, 11, 13, 17, 19, \dots$).
   - On **`5x + 1`**: $s(p) = T_{5,+1}(p) \iff 5p + 1 = 2^a \iff a = 4k$ and $p = (16^k - 1)/5 = (2^{2k} - 1)(2^{2k} + 1)/5$, which is composite for all $k \ge 2$ (both factors remain $\ge 3$ after dividing by $5$). Hence **`x = 3` ($a = 4$) is the unique prime solution on `5x + 1`**.
3. **Exact Semiprime Identity (`[P]`):** For any odd semiprime $x = pq$ ($p < q$), $s(pq) = p + q + 1$, so $s(pq) = (3pq + 1)/2^a$ rearranges identically to
   $$(3p - 2^a)(3q - 2^a) \;=\; 2^{2a} + 3 \cdot 2^a - 3.$$
   Because $3p - 2^a \equiv -2^a \pmod 3$, each admissible divisor factorization $d_1 d_2 = M_a := 2^{2a} + 3\cdot 2^a - 3$ with $d_i \equiv -2^a \pmod 3$ yields primes $p = (d_1 + 2^a)/3$ and $q = (d_2 + 2^a)/3$. Testing all $1 \le a \le 20$ (`verify_exact.py`, `[C]`) yields exactly `4` semiprime solutions: **`93 = 3 \cdot 31`** ($a=3, s=T=35$), **`4,213 = 11 \cdot 383`** ($a=5, s=T=395$), **`7,061 = 23 \cdot 307`** ($a=6, s=T=331$), and **`3,656,021 = 353 \cdot 10357`** ($a=10, s=T=10{,}711$, beyond $10^6$!).

**Certified Abundancy Walls for $a = 1, 2$ (`p1_theory_and_automaton.py` + `verify_exact.py`, `[P]` + `[C]`):**
Using convex Lagrangian duality $\ln x > \lambda \ln C + \sum_{p \ge p_{\min}} \min_{e \ge 0}(e \ln p - \lambda \ln I(p^e))$ (60-digit certified decimal arithmetic, following `C241`) and exact branch-and-bound:

| Equation & Domain | Required $I(x)$ | Min Primes $r$ ($P_r$) | Primorial Bound | 60-Digit Lagrangian Bound | Exact B&B Minimum $x$ |
|---|---|---:|---|---|---|
| `3x+1`, $a = 1$, all odd $x$ | $> 5/2$ | `5` (`13`) | $15{,}015$ (5 digits) | $> 10^{6.1200}$ (7 digits, $\lambda=49.57$) | **`2,297,295`** $= 3^3\cdot 5\cdot 7\cdot 11\cdot 13\cdot 17$ (`I=2.5274`) |
| `3x+1`, $a = 1$, $\gcd(x, 6) = 1$ | $> 5/2$ | `16` (`61`) | $\ge 10^{22.2911}$ (23 digits) | **$> 10^{26.9364}$ (27 digits, $\lambda=304.78$)** | — |
| `3x+1`, $a = 2$, $\gcd(x, 6) = 1$ | $> 7/4$ | `5` (`17`) | $85{,}085$ (5 digits) | $> 10^{5.4716}$ (6 digits, $\lambda=49.57$) | **`425,425`** $= 5^2\cdot 7\cdot 11\cdot 13\cdot 17$ (`I=1.7628`) |
| `5x+1`, $a = 1$, all odd $x$ | $> 7/2$ | `13` (`43`) | $\ge 10^{15.8157}$ (16 digits) | **$> 10^{21.6153}$ (22 digits, $\lambda=212.40$)** | — |

**Exhaustive $s(x) = T(x)$ Census for All Odd $x < 1{,}000{,}000$ (`p2_coincidence_commutator.c`, `[C]`):**
- **`3x + 1`:** Exactly **`5`** solutions (`4` coprime to $3$); **`0`** at $a = 1$, **`0`** at $a = 2$:
  - $a = 3$: `93` ($3 \cdot 31$, $s=T=35$) and `13,405` ($5 \cdot 7 \cdot 383$, $s=T=5{,}027$, smallest coprime-to-6 at $a = 3$).
  - $a = 4$: `5` (unique prime, $s=T=1$).
  - $a = 5$: `4,213` ($11 \cdot 383$, $s=T=395$).
  - $a = 6$: `7,061` ($23 \cdot 307$, $s=T=331$).
- **`3x - 1` (Gate-0):** Exactly **`9`** solutions (`8` coprime to $3$; **`0`** at $a = 1, 2$): the `7` Wagstaff primes `3` ($a=3$), `11` ($a=5$), `43` ($a=7$), `683` ($a=11$), `2731` ($a=13$), `43691` ($a=17$), `174763` ($a=19$), plus `2` composites: `35` ($a=3$, $s=T=13$) and `11,819` ($a=7$, $s=T=277$).
- **`5x + 1` (Gate-0):** Exactly **`1`** solution: `3` ($a=4$, unique prime, $s=T=1$).

### 2.2 Collatz–Aliquot Commutator $s(T(x)) = T(s(x))$ (`[P]` + `[C]` + `[H]`)

Because $T$ acts on odd positive integers, $T(s(x))$ is defined on the odd Syracuse domain iff $s(x)$ is odd and positive, which by Section 2.3 holds iff $x > 1$ is **odd and non-square**.

**Theorem 261.2B (Exact Prime Commutation Criterion `[P]`):**
1. For `3x + 1` and `3x - 1`, $T(1) = 1$. Since $s(p) = 1$ for any odd prime $p$, $s(T(p)) = T(s(p)) \iff s(T(p)) = 1 \iff$ **$T(p)$ is prime**. (Note: $T(p) = 1$ fails because $s(1) = 0 \neq 1 = T(1)$; e.g., $p = 5$ has $s(T(5)) = 0 \neq 1 = T(s(5))$.)
2. For **`5x + 1`**, $T_5(s(p)) = T_5(1) = 3$. No odd integer $n \ge 1$ satisfies $s(n) = 3$ (since $s(1) = 0$, $s(\text{prime}) = 1$, and any odd composite $n \ge 9$ has a divisor $d \ge 3$ with $1 < d < n$, forcing $s(n) \ge 1 + d \ge 4$). Hence **unconditionally zero odd primes commute with `5x + 1`**.

**Exhaustive Commutator Census for All Odd Non-Square $x < 500{,}000$ (`p2_coincidence_commutator.c`, `[C]`):**

| Map | Prime Commuters (`/ 41,537` odd primes) | Prime Theorem Violations | Composite Commuters (Total / Coprime) | Type-I (`val = 1`) | Type-II (`val > 1`) | Smallest Type-I & Type-II Composite Witnesses |
|---|---:|---:|---:|---:|---:|---|
| **`3x + 1`** | `9,589` (`23.0854%`) | **`0`** | **`34`** (`31` cop-3) | **`22`** | **`12`** | Type-I: `91, 395, 1139, 1739, 7291`; Type-II: `215(37), 535(85), 783(313), 913(143), 8257(575)` |
| **`3x - 1`** | `9,497` (`22.8640%`) | **`0`** | **`21`** (`18` cop-3) | **`14`** | **`7`** | Type-I: `21, 185, 501, 2041, 2125`; Type-II: `2743(337), 14299(391), 33973(521)` |
| **`5x + 1`** | **`0`** (`0.0000%`) | **`0`** | **`4`** (`3` cop-5) | **`1`** | **`3`** | Type-I: `141` ($s=51, T_5(51)=1, T_5(141)=353$ prime); Type-II: `1963(413), 10379(513), 45525(18667)` |

**Cumulative Composite Witness Scaling Law (`[C]` + `[H]`):**

| Cutoff $N$ | `3x+1` Total (`T-I` / `T-II`) | `3x-1` Total (`T-I` / `T-II`) | `5x+1` Total (`T-I` / `T-II`) |
|---:|---|---|---|
| `1,000` | `6` (`2` / `4`) | `3` (`3` / `0`) | `1` (`1` / `0`) |
| `5,000` | `8` (`4` / `4`) | `7` (`6` / `1`) | `2` (`1` / `1`) |
| `10,000` | `10` (`5` / `5`) | `9` (`8` / `1`) | `2` (`1` / `1`) |
| `50,000` | `16` (`11` / `5`) | `12` (`8` / `4`) | `4` (`1` / `3`) |
| `100,000` | `22` (`14` / `8`) | `13` (`9` / `4`) | `4` (`1` / `3`) |
| `250,000` | `28` (`18` / `10`) | `19` (`12` / `7`) | `4` (`1` / `3`) |
| `500,000` | **`34` (`22` / `12`)** | **`21` (`14` / `7`)** | **`4` (`1` / `3`)** |

*Heuristic Scaling (`[H]`):* Type-I witnesses ($T(x)$ prime and $s(x) = m_k := (4^k - 1)/3$ for $k \ge 3$, since $m_2 = 5$ is untouchable) draw semiprimes $x = pq \le N$ with $p + q = m_k - 1$; summing over $m_k \le 2\sqrt{N}$ (and partial ranges up to $N/3$) predicts $\#\mathrm{Type\text{-}I}(N) \asymp \sqrt{N}/(\log N)^2$ (predicting a $\sim 3.5\times$ jump from $10^4$ to $5 \cdot 10^5$, closely matching the observed $5 \to 22 = 4.4\times$), whereas Type-II coincidences between quasi-independent $s(T(x))$ and $T(s(x))$ of scale $\asymp x$ occur with probability $\asymp 1/x$, giving $\#\mathrm{Type\text{-}II}(N) \asymp \log N$ (matching $4 \to 5 \to 8 \to 12$ across $10^3 \to 10^4 \to 10^5 \to 5\cdot 10^5$). On `5x + 1`, $T_5(m) = 1 \iff m = (16^k - 1)/5$ is $4\times$ geometrically sparser, explaining why only `1` Type-I witness (`141`) appears below $500{,}000$.

### 2.3 Exact Odd Aliquot Parity Law & Length-2 Cap (`[P]` + `[C]`)

**Theorem 261.2C (`[P]`):** For every odd integer $x \ge 1$, $2 \mid s(x) \iff 2 \nmid \sigma(x) \iff x = m^2$ is an odd square. Consequently, for every odd $x > 1$ with even $s(x)$:
1. $x \equiv 1 \pmod 8 \implies 3x + 1 \equiv 4 \pmod 8 \implies a = v_2(3x + 1) = 2$ and $T(x) = (3x + 1)/4 < x$ (special case of `C241`'s $v_2(\sigma(x)) \le 1$ contraction).
2. By `C255`'s exact `222` factorization $(4m_2 - 3m_0)(4m_2 + 3m_0) = 7$, **no odd $x_0 > 1$ has even $s(x_t)$ for 3 consecutive `3x + 1` steps** (`max_len <= 2` nodes unconditionally, killing all pure even-$s$ cycles and divergent orbits).

*Computational audit (`p2_coincidence_commutator.c`, odd $1 < x < 500{,}000$, `[C]`):* `0` parity-law violations; `3x + 1` has `max_even_s_nodes = 2` (`2` length-2 transitions: `225 -> 169` and `43681 -> 32761`, `0` length-3); `3x - 1` permits **upward** even-$s$ transitions (`81 = 9^2 -> 121 = 11^2`, $a = 1$, `max_even_s_nodes = 2`, `0` length-3); `5x + 1` has `max_even_s_nodes = 1` (`0` length-2, confirming `C241`'s $\left(\frac{3}{5}\right) = -1$ kill).

---

## 3. Pillar 3 — Exact Even Untouchable Outputs & Aliquot Preimage Multiplicity (`[P]` + `[C]`)

### 3.1 Prime-Touchability Channels & Exact Even Completeness Theorem (`[P]`)

**Theorem 261.3A (Prime-Touchability Channels & Mod-6 Selectivity `[P]`):**
1. For any odd prime $q$, $s(2q) = q + 3$ and $s(4q) = 3q + 7$; more generally, for every even exponent $2k \ge 2$, $s(2^{2k} q) = (2^{2k} - 1) q + (2^{2k+1} - 1) \equiv 4 \pmod 6$.
2. For `3x + 1`: if **$3x - 2$ is an odd prime** $q$, then $s(2q) = 3x + 1$; if **$x - 2$ is an odd prime** $q$, then $s(4q) = 3x + 1$. Either suffices to make $3x + 1$ touchable.
3. **Mod-6 Lock-Out Contrast:**
   - $n \equiv 0 \pmod 6$ is **100% locked out** of both $s(2q)$ ($q \ge 5$) and all $s(2^{2k} q)$!
   - $n \equiv 2 \pmod 6$ (`3x - 1`) receives $s(2q)$ ($q \equiv 5 \bmod 6$) and $s(p^2) = p + 1$ ($p \equiv 1 \bmod 6$), but is **100% locked out** of all $s(2^{2k} q)$.
   - $n \equiv 4 \pmod 6$ (`3x + 1`) receives $s(2q)$ ($q \equiv 1 \bmod 6$) and all $s(2^{2k} q)$, but is **locked out** of $s(p^2) = p + 1$ ($p > 3$); furthermore, within $\mathbb{Z}_{(6)}^\times$, the half-class $x \equiv 5 \pmod 6$ has $3 \mid (x - 2)$ and is locked out of $s(4q)$.
   - `5x + 1` satisfies $5x + 1 \equiv 6 \pmod{10}$, locking it out of $s(p^2) = p + 1$ ($p > 5$) while hitting $0 \pmod 6$ one-third of the time.

**Theorem 261.3B (Exact Completeness Bound for Even Aliquot Targets `[P]`):** Let $n \le N$ be an **even** positive integer and suppose $s(m) = n$ for some integer $m \ge 1$. Then exactly one of the following holds:
1. $m$ is even ($m \ge 4$): since $1$ and $m/2$ are distinct proper divisors of $m$, $s(m) \ge m/2 + 1$, forcing **$m \le 2(N - 1)$**.
2. $m$ is odd: by Theorem 261.2C, $m = k^2$ is an odd square:
   - if $k = p$ is an odd prime, $s(p^2) = p + 1 \le N$, forcing **$p \le N - 1$**;
   - if $k$ is odd composite, $P^-(k) \le \sqrt{k}$, so $k^2 / P^-(k) \ge k^{3/2}$ is a proper divisor of $k^2$, forcing $s(k^2) \ge 1 + k^{3/2}$ and hence **$k \le (N - 1)^{2/3}$**.

*(Contrast with odd targets: For odd targets $n$, semiprimes $m = pq$ with $p + q + 1 = n$ reach $m \le n^2/4$ and require quadratic search; by contrast, Theorem 261.3B proves that for **even** targets $n \le N$, scanning even $m \le 2N - 2$, odd primes $p \le N - 1$, and odd composite $k \le (N - 1)^{2/3}$ computes $r_s(n) := \#\{m \ge 1 : s(m) = n\}$ with **100% mathematical exactness and zero missing high-$m$ preimages**! Note also that Erdős (1973) and Pollack–Pomerance (2016) establish positive asymptotic density $\approx 0.17$ of all untouchables—equivalently $\approx 0.34$ of even integers—approached slowly from below as $N \to \infty$.)*

### 3.2 Exact Untouchable Census, Stratification by $a_t$, & Lag-1 Correlations (`p3_untouchables.c`, `[C]`)

Verified up to $N = 300{,}000$ (self-test: exact match to all first `25` even terms of `OEIS A005114`: `2, 52, 88, 96, ..., 322, 324`; prime-touchability lemma violations: **`0`**):
- **Prime-touchability coverage (`3 <= x <= 99,999`):** $s(2q)$ touches `25.94%` (`12,970/49,999`); $s(4q)$ touches `19.18%` (`9,591/49,999`); their union immediately touches **`40.63%`** (`20,313/49,999`).

| Even Residue / Map Family | Untouchable Rate ($n \le 50{,}000$) | Mean $r_s$ ($n \le 50{,}000$) | Untouchable Rate ($n \le 300{,}000$) | Mean $r_s$ ($n \le 300{,}000$) | Max $r_s$ ($n \le 300{,}000$) |
|---|---:|---:|---:|---:|---:|
| All even $n$ | `26.8160%` (`6,704/25,000`) | `1.3272` | `29.0093%` (`43,514/150,000`) | `1.2985` | `16` |
| $n \equiv 0 \pmod 6$ | `35.0894%` (`2,924/8,333`) | `1.0026` | **`37.8020%`** (`18,901/50,000`) | `0.9696` | `11` |
| **`3x - 1`** ($n \equiv 2 \pmod 6$) | `21.9102%` (`1,826/8,334`) | `1.4666` | **`24.5720%`** (`12,286/50,000`) | `1.4286` | `16` |
| **`3x + 1`** ($n \equiv 4 \pmod 6$) | `23.4489%` (`1,954/8,333`) | `1.5122` | **`24.6540%`** (`12,327/50,000`) | **`1.4975`** | `14` |
| **`3x + 1`** ($\gcd(x, 6) = 1$) | `25.7786%` (`1,432/5,555`) | `1.4144` | **`26.5923%`** (`8,864/33,333`) | `1.4160` | — |
| **`5x + 1`** (all odd $x$) | `31.6400%` (`1,582/5,000`) | `1.1832` | **`34.2867%`** (`10,286/30,000`) | `1.1267` | — |

- **Inverse Duality with Pillar 1 across $a = v_2(3x + 1)$ (`3x + 1 <= 300,000`):** Unlike practical outputs (`0%` at $a = 1 \to 100\%$ at $a \ge 10$), untouchable outputs are **minimized at $a = 1$** (`22.108%`, `mean r_s = 1.6954`) and rise with $a$ (`a = 2`: `24.952%`, `mean r_s = 1.3936`; `a = 3`: `29.856%`; `a = 7..8`: `~32.2%`, `mean r_s ~ 1.13`), because $2 \pmod 4$ captures half of both $s(2q)$ and $s(4q)$. Thus **no $a = 1$ valuation lock exists for untouchability**.
- **Longest consecutive untouchable-output chains (`outputs <= 300,000`):**
  - **`3x + 1`**: length **`6`** (`10` chains of length 6, e.g., `4105 -> 3079 -(a=1)-> 4619 -(a=1)-> 6929 -> 5197 -> 1949 -> 731`, containing consecutive upward $a = 1$ steps; counts for lengths `1..6`: `9440, 2109, 561, 159, 48, 10`, matching independent $\approx 0.266$ geometric decay).
  - **`3x - 1`**: length **`8`** at `x_0 = 58,949` (`58949 -> 88423 -> 66317 -> 99475 -> 37303 -> 27977 -> 41965 -> 62947 -> 23605`).
  - **`5x + 1`**: length **`8`** at `x_0 = 7,521` (`7521 -> 18803 -> 1469 -> 3673 -> 9183 -> 11479 -> 14349 -> 35873 -> 89683`, net growth `11.9x`).
- **Lag-1 Multiplicity & Untouchability Correlations ($\gcd(x, 6) = 1$, `n = 19,999` pairs with outputs $\le 300{,}000$):**
  - $\operatorname{corr}(r_s(3x_t + 1), r_s(2 x_{t+1}))$ [all $a \ge 1$] $= \mathbf{+0.56096}$ (`log1p`: `+0.52051`) — **purely an $a = 1$ identity artifact**, since $3x_t + 1 = 2 x_{t+1}$ identically on the 50% of steps with $a_t = 1$!
  - $\operatorname{corr}(r_s(3x_t + 1), r_s(2 x_{t+1}))$ [**strict $a \ge 2$**, `n = 9,999`] $= \mathbf{-0.01675}$ (collapses to noise!).
  - $\operatorname{corr}(r_s(3x_t + 1), r_s(3 x_{t+1} + 1)) = \mathbf{-0.02000}$ (`log1p`: `-0.01534`).
  - $\operatorname{corr}(\mathbf{1}_{\mathrm{unt}}(3x_t + 1), \mathbf{1}_{\mathrm{unt}}(3 x_{t+1} + 1)) = \mathbf{+0.00287}$ ($z = +0.41$, statistically indistinguishable from zero).

---

## 4. Pillar 4 — Aliquot Stopping-Time Dynamics & Complete `404`-Cycle Audit (`[P]` + `[C]`)

### 4.1 Aliquot Stopping Time $L_{\mathrm{aliq}}(x)$ Census & Orbit Autocorrelations (`p4_aliquot_and_404cycles.c`, `[C]`)

Define $L_{\mathrm{aliq}}(x)$ as the exact number of iterations $n \mapsto s(n)$ required to reach $0$ (so $L_{\mathrm{aliq}}(1) = 1$, $L_{\mathrm{aliq}}(p) = 2$ via $p \to 1 \to 0$). Auditing all `50,000` odd integers $x < 100{,}000$ with exact cycle detection and limit $10^7$:
- **Terminating:** `49,283 / 50,000` (**`98.5660%`**), with `mean = 5.4986`, `median = 4`, `p90 = 10`, `p99 = 17`, and **`max = 76`** at $x = 79{,}755 = 3 \cdot 5 \cdot 13 \cdot 409$ (verified in `verify_exact.py`, peak iterate `4,365,364`).
- **Cycle-hitting:** `607 / 50,000` (**`1.2140%`**), led by $25 = 5^2 \to 6 \to 6$ (`95, 119, 143, 417, 445, ...` all collapse onto the perfect number `6` via odd squares or odd composite preimages).
- **Exceeding $10^7$:** `110 / 50,000` (**`0.2200%`**), smallest witness **`x = 1,521 = 3^2 \cdot 13^2`** ($1521 \to 858 \to 1158 \to 1170 \to 2106 \to 2976 \to 5088 \to \dots$, entering the classic open/huge even aliquot sequence from `858`, followed by `3025, 4107, 7225, 8015, ...`).

**Lag-1 and Lag-2 Aliquot Correlations on Cycle-Admissible Domains (`5 <= x < 100,000`, `[P]` + `[C]`):**

| Map (Domain) | $\operatorname{corr}(L_t, L_{t+1})$ | $\operatorname{corr}(L_t, L_{t+2})$ | $\operatorname{corr}(\log\frac{s_t}{x_t}, \log\frac{s_{t+1}}{x_{t+1}})$ | $\operatorname{corr}(\log\frac{s_t}{x_t}, \log\frac{s_{t+2}}{x_{t+2}})$ | $\mathbb{E}[I(x_0)I(x_1)]$ Empirical vs Exact | $\operatorname{corr}(I_0, I_1)$ |
|---|---:|---:|---:|---:|---|---:|
| **`3x + 1`** ($\mathbb{Z}_{(6)}^\times$) | `-0.01281` | `+0.02284` | **`-0.07895`** | **`+0.09842`** | `1.199987` vs **`6/5 = 1.200000`** (`C241`) | `-0.20091` |
| **`3x - 1`** ($\mathbb{Z}_{(6)}^\times$) | `-0.00730` | `+0.02771` | **`-0.08695`** | **`+0.10322`** | `1.200071` vs **`6/5 = 1.200000`** (`C241`) | `-0.20141` |
| **`5x + 1`** ($\mathbb{Z}_{(10)}^\times$) | **`-0.07981`** | `-0.00418` | **`-0.19457`** | `+0.02812` | **`1.384598`** vs **`18/13 = 1.384615`** (`[P]`) | **`-0.43032`** |

*Exact `5x + 1` Identity (`[P]`):* Removing $p = 5$ and restoring $p = 3$ in `C241`'s coprime Euler product $\prod_{p \nmid 2m} \frac{p^2+1}{p^2-1}$ gives for `5x + 1` on $\mathbb{Z}_{(10)}^\times$:
$$\mathbb{E}\!\left[I(x_0) I(x_1)\right] \;=\; \frac{6}{5} \cdot \frac{3^2 + 1}{3^2 - 1} \cdot \frac{5^2 - 1}{5^2 + 1} \;=\; \frac{6}{5} \cdot \frac{5}{4} \cdot \frac{12}{13} \;=\; \frac{18}{13} \;=\; 1.384615\ldots$$
Because $3 \mid x_0$ and $3 \mid x_1$ are mutually exclusive on `5x + 1` and $p = 3$ dominates $\sigma(x)/x$, `5x + 1` exhibits a $2.1\times$ stronger lag-1 negative correlation in $I(x)$, $\log(s/x)$, and $L_{\mathrm{aliq}}(x)$ than `3x ± 1`. On `3x ± 1`, iterating $n \mapsto s(n)$ rapidly scrambles small-prime memory, attenuating the lag-1 coprime-repulsion signal from `-0.201` in $I(x)$ to `-0.079` in $\log(s/x)$ and `-0.013` in $L_{\mathrm{aliq}}(x)$.

### 4.2 Complete `404`-Cycle Audit (`5,943` Odd Nodes) & `5x + 1` Controls (`p4_aliquot_and_404cycles.c`, `[C]`)

Enumerating all primitive nontrivial cycles of `3x ± d` ($|d| \le 299$, $\gcd(|d|, 6) = 1$, $x_{\min} \le 200{,}000$, $K \ge 2$, $\gcd(\text{cycle}, |d|) = 1$) reproduces the exact canonical catalog of **`404` cycles (`5,943` odd nodes, $\max x = 2{,}277{,}097$)**, alongside the **`3`** primitive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`):

1. **Pure Practical (`C = 0`) & Sharp $C \le 2 \to C = 3$ Phase Boundary:**
   - **`5x + 1` $\{1, 3\}$ (`K = 2`):** **100% pure practical ($C = 0$)** (`outputs = [6, 16]`, $\Delta_{\mathrm{prac}} = [0, 0]$).
   - **`2 / 404` real `3x ± d` cycles are 100% pure practical ($C = 0$):**
     - **`3x + 17` $\{1, 5\}$** (`outputs = [20, 32]`, $a = (2, 5)$, $\Delta_{\mathrm{prac}} = [0, 0]$),
     - **`3x + 247` $\{11, 35\}$** (`outputs = [280, 352]`, $a = (3, 5)$, $\Delta_{\mathrm{prac}} = [0, 0]$).
     Both satisfy $x_t < d$ everywhere, confirming Corollary 261.1B(3)!
   - **$C \le 1$ and $C \le 2$:** Still **`2 / 404`** (exact same two cycles; **zero** $a_t = 1$ cycles survive $C \le 2$).
   - **$C \le 3$:** Jumps immediately to **`6 / 404`**, adding `4` cycles with $\Delta_{\mathrm{prac}} = [3, 0]$ right on our Theorem 261.1C phase transition: **`3x - 1` $\{5, 7\}$**, **`3x + 11` $\{1, 7\}$**, **`3x + 23` $\{7, 11\}$**, and **`3x + 119` $\{11, 19\}$**.
   - **Node-level practical rate:** `780 / 5,943` (`13.1247%`, slightly elevated over bulk `10.12%` because cycle nodes are small and small $4 \bmod 6$ integers have higher practical density).
2. **Pure Untouchable Cycles:**
   - **`1 / 404` exact pure untouchable cycle (`0` uncertain cycles $> 300\text{k}$):** **`3x + 247` $\{7, 67\}$** (`outputs = [268, 448]`, $a = (2, 6)$, independently certified $r_s(268) = r_s(448) = 0$ in `verify_exact.py`!). Remarkably, `3x + 247` simultaneously hosts both a pure practical cycle (`{11, 35}`) and a pure untouchable cycle (`{7, 67}`).
   - **Node-level untouchable rate:** Across `5,884 / 5,943` exact-resolved cycle outputs (`107` outputs $> 300\text{k}$, `48` proved touchable by prime witnesses), `1,168 / 5,884` (`19.8504%`) are untouchable (reflecting the smaller typical scale of cycle outputs relative to $300\text{k}$).
3. **Coincidence & Commutator Hits on Real Cycles:**
   - **`s(x_t) = T_d(x_t)`:** **`24 / 5,943`** cycle nodes (including composite hits `3x+103`: $35 \to 13$, `3x+107`: $55 \to 17$, `3x+109`: $65 \to 19$, `3x+119`: $115 \to 29$, `3x+121`: $125 \to 31$, `3x+245`: $377 \to 43$, `3x+269`: $865 \to 179$), plus `5x + 1` $\{1, 3\}$ at $x = 3$ ($s(3) = 1 = T_5(3)$).
   - **`s(T_d(x_t)) = T_d(s(x_t))`:** **`121` prime + `22` composite = `143 / 5,943`** nodes (including `2` Type-II composite hits: `3x + 127` at $x = 629 \implies \text{val} = 73$, and `3x + 151` at $x = 365 \implies \text{val} = 97$).
4. **Aliquot Stopping Time $L_{\mathrm{aliq}}(x_t)$ on Real Cycles vs Matched Baseline:**
   - Across all `5,943` cycle nodes: `5,822` terminate, `118` hit aliquot cycles, `3` exceed $10^7$.
   - **`mean L_aliq(cycle nodes) = 3.2437`** vs $\lfloor \log_2 x \rfloor$-bin size-matched $\mathbb{Z}_{(6)}^\times$ baseline **`3.3263`** (difference `-0.0826`, i.e., `-2.5%`). Real primitive Collatz-type cycles show **no global aliquot-stopping-time anomaly** once $3 \nmid x$ and scale are matched.

---

## 5. Pillar 5 — Honest Barrier & Global Obstruction Synthesis (`[P]` + `[C]` + `[H]`)

Continent 261 cleanly bifurcates the aliquot/practical/untouchable landscape into two sharply separated regimes:

1. **Where Unconditional Rigidity Succeeds (Proved Thin-Set Kills `[P]`):**
   - **Stewart Practical & $C \le 2$ Almost-Practical Outputs (`Theorem 261.1A–C`):** The coprimality $3 \nmid (3x+1)$ blocks $p_2 = 3$, sealing $a_t = 1$ completely for $C = 0$ and locking $a_t = 1$ onto $5 \mid x_{t+1}$ for $C \in \{1, 2\}$, where mod-5 return-word rigidity (`11`, `121`, `1221` forbidden) forces $\mu^* \ge 7/4 > \log_2 3$ and explicit contraction $\le 512/625$ per return block. Both multiplier `3` and offset `d = +1` are genuinely load-bearing, cleanly separated by `5x+1 {1,3}`, `3x+17 {1,5}`, `3x+247 {11,35}`, and `3x-1 {5,7}`.
   - **Even Aliquot Sums (`Theorem 261.2C`):** Parity locks $2 \mid s(x) \iff x = m^2$, which locks $a_t = 2$ and caps consecutive chains at length $\le 2$ (`C255`).
   - **Upward Coincidence $s(x) = T(x)$ at $a = 1$ (`Theorem 261.2A`):** Forces $I(x) > 5/2$, erecting a 27-digit Lagrangian abundancy wall on $\mathbb{Z}_{(6)}^\times$.
2. **Where the Global Haar Coprime-Mixing Wall Blocks Any Global Proof (`[C]` + `[H]`):**
   - **Zero-Density / Small-Defect Scope:** Practical outputs occupy only `10.12%` of $3x + 1$ steps (and `0%` of $a = 1$ steps), and even the $C = 2$ extension collapses immediately at $C = 3$ (`mu* = 3/2 < log_2 3`, realized by `3x - 1 {5, 7}` and `3x + 1` length-3 upward bursts). Generic orbits (and canonical glides `27, 703, 9663, 77031`) spend `~90%` of steps outside practical outputs with unbounded $\Delta_{\mathrm{prac}}(3x_t + 1) \asymp P^-(x_{t+1})$.
   - **Untouchable Outputs Are Unsealed:** Untouchability has positive density (`26.59%` on $\mathbb{Z}_{(6)}^\times$), is *favored* rather than forbidden at $a = 1$ (`22.1%` vs `32%` at large $a$), exhibits zero lag-1 memory (`r = +0.0029`), admits arbitrarily long `a = 1` upward chains, and hosts real primitive cycles (`3x + 247 {7, 67}`).
   - **Aliquot Stopping Time & Commutator Mixing:** Iterating $n \mapsto s(n)$ washes out the lag-1 coprime-repulsion correlation (`-0.201` in $I(x) \to -0.013$ in $L_{\mathrm{aliq}}(x)$), leaving `404` real cycles statistically indistinguishable from size-matched $\mathbb{Z}_{(6)}^\times$ integers (`3.244` vs `3.326`). Neither $L_{\mathrm{aliq}}(x_t)$, $r_s(3x_t + 1)$, nor $s \circ T - T \circ s$ provides a global Lyapunov function or cycle obstruction on bulk Collatz orbits.

**Elimination Filter Verdict (`Test 288`):** **CLOSED / FAST-KILLED as a global Collatz proof engine** (`0` LOC Lean needed); retains **4 clean unconditional structural theorems** (`261.1A–C`, `261.2A–C`, `261.3A–B`, and exact `5x+1` $\mathbb{E}[I_0 I_1] = 18/13$) and sharp Gate-0 calibrations across all `404` primitive `3x ± d` cycles and `5x + 1`.

---

## Part II — Continent 262 (Test 289): Complex-Quadratic Collatz Dynamics in Euclidean Rings of Integers ($\mathbb{Z}[\sqrt{-2}], \mathbb{Z}[i], \mathbb{Z}[\omega], \mathbb{Z}[\omega_7]$) — Exact $3/4$-Drift Complex Twin, Four-Ring Cycle Atlases, & The Complex-Twin Barrier

# Wave 149A-B — Continent 262 (Test 289)
## Complex-Quadratic Collatz Dynamics in Euclidean Rings of Integers: The Exact `3/4`-Drift Complex Twin, Complete Cycle Atlases, Critical Zero-Drift Kleinian Diffusion, and the Complex-Twin Barrier

**Epistemic Tags:** `[P]` Proved mathematically · `[C]` Certified exact computation (`__int128` C11 / arbitrary-precision Python, zero overflow, zero errors) · `[R]` Refuted / Eliminated · `[H]` Heuristic / Conjectural.

---

## Executive Summary

We open virgin algebraic-dynamical territory by mapping $\pi$-Syracuse Collatz dynamics across the four norm-Euclidean imaginary quadratic rings of integers with class number $h = 1$: $\mathcal{O}_{-8} = \mathbb{Z}[\sqrt{-2}]$, $\mathcal{O}_{-4} = \mathbb{Z}[i]$, $\mathcal{O}_{-3} = \mathbb{Z}[\omega]$, and $\mathcal{O}_{-7} = \mathbb{Z}[\omega_7]$.

Our central findings establish **Test 289 (The Complex-Twin Barrier)**:

1. **The Exact $3/4$-Drift Complex Twin (`[P]`+`[C]`):** In $\mathbb{Z}[\sqrt{-2}]$ (norm-Euclidean UFD, unit group $\{\pm 1\}$ identical to $\mathbb{Z}$, binary residue field $\mathcal{O}_{-8}/(\sqrt{-2}) \cong \mathbb{F}_2$), the map
   $$T_{\sqrt{-2}}(z) := \frac{(1+\sqrt{-2})z + 1}{(\sqrt{-2})^{a_t}}, \qquad a_t := v_{\sqrt{-2}}((1+\sqrt{-2})z + 1) \ge 1$$
   is **100% identical to real $3x+1$** in its $\pi$-adic Haar valuation law ($P(a_t = k) = 2^{-k}$, $\mathbb{E}[a_t] = 2$), its topological/measure-theoretic parity conjugacy to the Bernoulli shift on $\{0,1\}^\mathbb{N}$, and its exact counting-height Lyapunov drift $\mathbb{E}[\log(N(T(z))/N(z))] = \log(3/4) = -0.287682\dots$. Yet an exhaustive `__int128` scan of all `240,400` $\pi$-odd lattice points in $|a| \le 400, |b| \le 300$ certifies `0` escapes and **exact convergence to 3 cycles** — including a **genuine primitive nontrivial 8-cycle** ($z_0 = 7 - 4\sqrt{-2} = -(1-\sqrt{-2})^4$, $K=8, S=13$, $N \in [81, 531]$, basin `11.2009%`) and a fixed point $-1$ whose basin (`33.3332%`) is **proved** to be the exact $1/3$ invariant residue class $z \equiv -1 \pmod{1-\sqrt{-2}}$.
2. **The Orientation Split (`[P]`+`[C]`):** Because $\overline{\sqrt{-2}} = -\sqrt{-2}$, complex conjugation does **not** conjugate $T_{1+\sqrt{-2}, \sqrt{-2}}$ to $T_{1-\sqrt{-2}, \sqrt{-2}}$. The counter-oriented twin $T_{1-\sqrt{-2}}(z) = ((1-\sqrt{-2})z+1)/(\sqrt{-2})^{a_t}$ has identical norm drift $\log(3/4)$ yet **no invariant ideal class mod $(1+\sqrt{-2})$** and collapses all `240,400` starting points (`100.0000%` basin, `0` escapes) to a **single unique 2-cycle** $1 \leftrightarrow -1-\sqrt{-2}$ ($K=2, S=3$).
3. **Complete Four-Ring Atlas & Unit-Offset Dichotomy (`[P]`+`[C]`):**
   - In $\mathbb{Z}[i]$, **no subcritical $(1+i)$-Syracuse map exists** (`[P]`, since $3$ is inert so every odd non-unit has $N(\alpha) \ge 5 > 4$). The supercritical $N=5$ map $((1+2i)z+1)/(1+i)^a$ escapes for `98.824%` of `180,600` starts with empirical drift matching $+\log(5/4)$, alongside 3 cycles including a nontrivial 17-cycle ($z_0 = 4-3i$, $K=17, S=40$).
   - For every $q = N(\pi) > 2$ ring, we **prove** (`[P]`) that a fixed offset $+1$ gives $\mathbb{E}[a_t] = q/(q-1)^2$ and is supercritical (`>99.5%` escapes in all 3 control runs), whereas because $\mathcal{O}^\times$ surjects onto $\mathbb{F}_q^\times$ in $(\mathbb{Z}[i], 2+i)$, $(\mathbb{Z}[\omega], 1-\omega)$, and $(\mathbb{Z}[\omega], 2)$, the canonical **unit-offset Syracuse map** $T(z) = (\alpha z + r(z))/\pi^{a_t}$ ($r(z) \in \mathcal{O}^\times$) restores $a_t \ge 1$, exact Haar preservation, $\mathbb{E}[a_t] = q/(q-1)$, and `0` escapes across all `800,360` tested points.
   - In Eisenstein $(1-\omega)$-Syracuse, because $\arg(1-\omega) = -\pi/6 \in \pi\mathbb{Q}$, $(1-\omega)^{24} = 3^{12} \in \mathbb{Z}_{>0}$ triggers the **Pythagorean comma** $D(19, 24) = 3^{12} - 2^{19} = 7153$, spawning **12 distinct 19-cycles** plus **2 anti-periodic 28-cycles** from $D^+(14, 18) = -3^9 + 2^{14} = -3299$.
4. **Critical Zero-Drift Kleinian Diffusion & Diophantine Phase Resonances (`[P]`+`[C]`):** In $\mathbb{Z}[\omega_7]$ ($2 = \omega_7 \bar\omega_7$ splits; $\widehat{\mathcal{O}}_{(\omega_7)} \cong \mathbb{Z}_2$ as rings!), the split-2 map $T_{\omega_7}^{(1)}$ (drift $-\log 2$) collapses `100.0000%` of `180,300` starts to one 2-cycle $-1 \leftrightarrow 1$. Its square $T_{\omega_7}^{(2)}(z) = (\bar\omega_7^2 z + 1)/\omega_7^{a_t}$ has **exact zero norm drift** (`0.000000`) and exhibits exact 1D unbiased diffusion ($\text{Var}[\Delta \log N] = 0.9582$ vs $2(\ln 2)^2 = 0.9609$, Gambler's Ruin $O(1/B)$ barrier scaling) punctuated by **16 nontrivial $S = 2K$ cycles whose lengths $K \in \{26, 113, 213, 226, 652, 752, 1504\}$ are exact continued-fraction convergents (and doubles/semiconvergents) of $\frac{2\arctan(\sqrt{7})}{\pi}$**!
5. **Super-Diffusive 4-Fold Phase Cancellation (`[P]`+`[C]`):** While $\arg(z_t) \bmod 2\pi$ equidistributes uniformly on $S^1$ for $T_{\sqrt{-2}}$, $T_{1-\sqrt{-2}}$, and $T_{\omega_7}^{(2)}$ (KS $p \in \{0.69, 0.45, 0.78\}$), we prove and observe that for $T_{\sqrt{-2}}$ and $T_{1-\sqrt{-2}}$ the 4th circular resultant decays as $R_4 = O(1/N)$ (`0.00006` vs noise floor `0.00722`) — a $120\times$ super-cancellation because $\arg(\sqrt{-2}) = \pi/2$ eliminates the random valuation $a_t$ from $4\arg(z_t) \bmod 2\pi$, leaving a deterministic irrational Weyl rotation by $\pm 4\arctan(\sqrt{2})$.

---

## Pillar 1 — The Exact `3/4`-Drift Complex Twin $T_{\sqrt{-2}}$ on $\mathbb{Z}[\sqrt{-2}]$

### 1.1 Ring Structure, Exact Haar Valuation Law, and Norm Drift (`[P]`)

Let $\mathcal{O}_{-8} = \mathbb{Z}[\sqrt{-2}]$ with norm $N(a + b\sqrt{-2}) = a^2 + 2b^2$. For any $x, y \in \mathcal{O}_{-8}$ ($y \ne 0$), rounding the coordinates of $x/y \in \mathbb{Q}(\sqrt{-2})$ to the nearest integers yields $q \in \mathcal{O}_{-8}$ with $N(x/y - q) \le \frac{1}{4} + 2 \cdot \frac{1}{4} = \frac{3}{4} < 1$; hence $\mathcal{O}_{-8}$ is a norm-Euclidean UFD ($h(-8) = 1$) with unit group $\mathcal{O}_{-8}^\times = \{\pm 1\}$ (since $a^2 + 2b^2 = 1 \iff a = \pm 1, b = 0$).

Set $\pi := \sqrt{-2}$ ($N(\pi) = 2$, ramified since $(2) = (\pi)^2$) and $\alpha := 1 + \sqrt{-2}$ ($N(\alpha) = 3$). Both are prime elements with $\gcd(\alpha, \pi) = 1$. Since $a + b\sqrt{-2} \equiv a \pmod{\pi}$, we have $\mathcal{O}_{-8}/(\pi) \cong \mathbb{F}_2$, $\pi \mid (a+b\sqrt{-2}) \iff 2 \mid a$, and exact division by $\pi$ is $(a + b\sqrt{-2})/\sqrt{-2} = b - \frac{a}{2}\sqrt{-2}$. For any $\pi$-odd $z = a + b\sqrt{-2}$ ($a$ odd), $\alpha z + 1 = (a - 2b + 1) + (a+b)\sqrt{-2}$ has even real part and is nonzero (since $N(\alpha) = 3 \nmid 1$), so $a_t = v_\pi(\alpha z + 1) \ge 1$ is well-defined everywhere on $\pi$-odd elements.

**Theorem 1.1 (Exact Haar Preservation and `3/4` Norm Drift) `[P]`:**
Let $\widehat{\mathcal{O}}_\pi = \mathbb{Z}_2[\sqrt{-2}]$ be the $\pi$-adic completion with normalized additive Haar measure $\mu$ ($\mu(\pi^k \widehat{\mathcal{O}}_\pi) = 2^{-k}$), and let $\nu := 2\mu|_{\widehat{\mathcal{O}}_\pi^\times}$ be the normalized probability Haar measure on the $\pi$-odd units $\widehat{\mathcal{O}}_\pi^\times = 1 + \pi \widehat{\mathcal{O}}_\pi$. Then:
1. For every $k \ge 1$, $\nu(\{z \in \widehat{\mathcal{O}}_\pi^\times : v_\pi(\alpha z + 1) = k\}) = 2^{-k}$, giving $\mathbb{E}_\nu[a_t] = 2$ and $\operatorname{Var}_\nu(a_t) = 2$.
2. $T_{\sqrt{-2}}$ preserves $\nu$, and the valuation process $(a_0, a_1, \dots)$ is i.i.d. $\operatorname{Geom}(1/2)$.
3. As $N(z) \to \infty$, $\frac{N(T_{\sqrt{-2}}(z))}{N(z)} = \frac{3}{2^{a_t}}(1 + O(N(z)^{-1/2}))$, yielding exact counting-height Lyapunov drift
   $$\mathbb{E}_\nu\left[\log \frac{3}{2^{a_t}}\right] = \log 3 - 2 \log 2 = \log\left(\frac{3}{4}\right) \approx -0.2876820725,$$
   identical to real $3x+1$ (note $|z| = N(z)^{1/2}$ has modulus drift $\frac{1}{2}\log(3/4)$, while the counting height $H(z) = N(z)$ satisfies $\#\{z : H(z) \le X\} = \Theta(X)$ matching $\mathbb{Z}_{>0}$).

*Proof.* Since $\alpha \in \widehat{\mathcal{O}}_\pi^\times$ has $|\alpha|_\pi = 1$, $\phi(z) = \alpha z + 1$ is a $\mu$-preserving homeomorphism $\widehat{\mathcal{O}}_\pi^\times \xrightarrow{\sim} \pi \widehat{\mathcal{O}}_\pi$. The shell $U_k = \{z \in \widehat{\mathcal{O}}_\pi^\times : v_\pi(\phi(z)) = k\}$ satisfies $\phi(U_k) = \pi^k \widehat{\mathcal{O}}_\pi^\times$, so $\nu(U_k) = 2\mu(\pi^k \widehat{\mathcal{O}}_\pi^\times) = 2(2^{-k} - 2^{-k-1}) = 2^{-k}$. On each $U_k$, $T_{\sqrt{-2}}(z) = \pi^{-k}\phi(z)$ maps $U_k$ bijectively onto $\widehat{\mathcal{O}}_\pi^\times$ with uniform Jacobian $|\pi|_\pi^{-k} = 2^k$. Hence for any Borel $E \subseteq \widehat{\mathcal{O}}_\pi^\times$, $\nu(T_{\sqrt{-2}}^{-1}(E)) = \sum_{k \ge 1} 2^{-k}\nu(E) = \nu(E)$. Iterating over cylinder sets $U_{k_0} \cap T^{-1}(U_{k_1}) \cap \dots$ yields exact product measure $\prod 2^{-k_j}$. $\blacksquare$

### 1.2 Exact Symmetries, Orientation Split, and Invariant Ideal Theorem (`[P]`)

**Proposition 1.2 (Sign Conjugacy vs. Conjugate Orientation Split) `[P]`:**
1. The involution $z \mapsto -z$ exactly conjugates $T_{\alpha, +d}$ to $T_{\alpha, -d}$: $T_{\alpha, -d}(-z) = -T_{\alpha, +d}(z)$.
2. Complex conjugation $z \mapsto \bar z$ satisfies $\overline{\pi} = -\pi$, hence $\overline{T_{\alpha, \pi, +1}(z)} = T_{\bar\alpha, -\pi, +1}(\bar z) = (-1)^{a_t} T_{\bar\alpha, \pi, +1}(\bar z)$. Therefore, holding $\pi = +\sqrt{-2}$ fixed, the co-oriented map $T_{1+\sqrt{-2}}$ and counter-oriented map $T_{1-\sqrt{-2}}$ are **non-conjugate dynamical systems**.

**Theorem 1.3 (Invariant Ideal Class of $T_{\sqrt{-2}}$ vs. Mixing of $T_{1-\sqrt{-2}}$) `[P]`:**
1. Modulo the conjugate prime $\bar\alpha = 1 - \sqrt{-2}$ (norm $3$), $\sqrt{-2} \equiv 1$ and $1+\sqrt{-2} \equiv -1$, so for every $\pi$-odd $z \in \mathcal{O}_{-8}$:
   $$T_{1+\sqrt{-2}}(z) = \frac{(1+\sqrt{-2})z + 1}{(\sqrt{-2})^{a_t}} \equiv \frac{-z + 1}{1^{a_t}} = 1 - z \pmod{1 - \sqrt{-2}}.$$
   Hence the residue class $z \equiv -1 \pmod{1-\sqrt{-2}}$ (exact density $1/3$) is **forward-invariant**, while $\{0, 1\} \pmod{1-\sqrt{-2}}$ (exact density $2/3$) strictly alternates $0 \leftrightarrow 1$ at every step. Consequently, every cycle in the $2/3$ sector must have **even length $K$**.
2. By contrast, for $T_{1-\sqrt{-2}}$ modulo $\alpha = 1 + \sqrt{-2}$, $\sqrt{-2} \equiv -1$ and $1-\sqrt{-2} \equiv -1$, so $T_{1-\sqrt{-2}}(z) \equiv (-1)^{a_t}(1 - z) \pmod{1+\sqrt{-2}}$. Because $a_t$ takes both parities, **no proper subset of $\mathbb{F}_3$ is forward-invariant**.

### 1.3 Exhaustive Cycle Atlas on $|a| \le 400, |b| \le 300$ (`[C]`)

Every $\pi$-odd $z = a + b\sqrt{-2}$ in $|a| \le 400, |b| \le 300$ (`240,400` starts; $N(z) \le 340{,}000$) was traced exactly using `__int128` arithmetic with zero overflows and zero escapes across all seven maps:

| Map ($\pi = \sqrt{-2}$) | Starts | Escapes | Zero-hits | Cycles | Empirical $\hat{\mathbb{E}}[v_\pi]$ | Empirical $\hat{\mathbb{E}}[\Delta \log N]$ ($N_0 \ge 10^4$) | Max Steps | Peak Norm |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $T_{1+\sqrt{-2}}$, $d=+1$ | 240,400 | 0 | 0 | **3** | 1.998507 | $-0.286579$ | 145 | $5.966 \times 10^9$ |
| $T_{1+\sqrt{-2}}$, $d=-1$ | 240,400 | 0 | 0 | **3** | 1.998507 | $-0.286579$ | 134 | $5.966 \times 10^9$ |
| $T_{1-\sqrt{-2}}$, $d=+1$ | 240,400 | 0 | 0 | **1** | 1.998507 | $-0.286579$ | 149 | $8.494 \times 10^9$ |
| $T_{1+\sqrt{-2}}$, $d=+3$ | 240,400 | 0 | 1 | **4** | 1.998228 | $-0.286410$ | 110 | $1.004 \times 10^9$ |
| $T_{1+\sqrt{-2}}$, $d=-3$ | 240,400 | 0 | 1 | **4** | 1.998228 | $-0.286410$ | 109 | $1.004 \times 10^9$ |
| $T_{1+\sqrt{-2}}$, $d=+(1-\sqrt{-2})$ | 240,400 | 0 | 0 | **4** | 2.001002 | $-0.288459$ | 133 | $1.335 \times 10^{10}$ |
| $T_{1+\sqrt{-2}}$, $d=-(1-\sqrt{-2})$ | 240,400 | 0 | 0 | **4** | 2.001002 | $-0.288459$ | 127 | $1.335 \times 10^{10}$ |

*Valuation law check (`[C]`):* For $T_{1+\sqrt{-2}}$ ($d=+1$), empirical 1-step probabilities for $k = 1, \dots, 8$ are `0.50083, 0.24958, 0.12479, 0.06240, 0.03120, 0.01560, 0.00770, 0.00395`, matching $2^{-k}$ to 4 decimal places.

**Complete Cycle Table for Primary Maps (`[C]`):**

| Map | Cycle # | $K$ | $S$ | $S/K$ | $z_{\min}$ | $N_{\min}$ | $N_{\max}$ | Basin Count | Basin % | Valuation Word $w$ |
|---|---:|---:|---:|---:|---|---:|---:|---:|---:|---|
| $T_{1+\sqrt{-2}}, d=+1$ | #1 | 2 | 5 | 2.5000 | $1$ | 1 | 3 | 133,340 | 55.4659% | `[1, 4]` |
| $T_{1+\sqrt{-2}}, d=+1$ | #2 | 1 | 1 | 1.0000 | $-1$ | 1 | 1 | 80,133 | **33.3332%** | `[1]` |
| $T_{1+\sqrt{-2}}, d=+1$ | **#3** | **8** | **13** | **1.6250** | $7 - 4\sqrt{-2}$ | **81** | **531** | **26,927** | **11.2009%** | `[1,1,1,1,4,1,1,3]` |
| $T_{1-\sqrt{-2}}, d=+1$ | #1 | 2 | 3 | 1.5000 | $1$ | 1 | 3 | **240,400** | **100.0000%** | `[1, 2]` |

- **Exact Sign Symmetry (`[C]`):** $d = -1$ reproduces the exact negated cycles ($-1$, $+1$, $-7+4\sqrt{-2}$) with identical basin counts (`133,340`, `80,133`, `26,927`) and identical peak norm (`5,965,546,539` from $-239+268\sqrt{-2}$ vs $239-268\sqrt{-2}$).
- **Exact Ideal Scaling for $d = \pm 3$ and $d = \pm(1-\sqrt{-2})$ (`[P]`+`[C]`):** For $d = 1-\sqrt{-2}$, the ideal $(1-\sqrt{-2})$ (density $1/3$) is invariant and scales the 3 cycles of $d=+1$ by $1-\sqrt{-2}$ (`18.4879% + 11.1111% + 3.7346% = 33.3336%`), while the remaining $2/3$ (`160,266`, `66.6664%`) collapse to the unit 2-cycle $-1 \leftrightarrow +1$ (`word=[3,2]`). For $d = 3 = (1+\sqrt{-2})(1-\sqrt{-2})$, every $z \in (1-\sqrt{-2})$ maps in one step into $(3)$ (except the unique zero-hit $z = -1+\sqrt{-2}$ where $(1+\sqrt{-2})z + 3 = 0$), recovering the 3 cycles of $d=+1$ scaled by $3$ (`33.3332%` minus 1 point), while the remaining $2/3$ (`160,266`, `66.6664%`) enter $(1+\sqrt{-2})$ and collapse to $-1-\sqrt{-2} \leftrightarrow 1+\sqrt{-2}$ (`word=[3,2]`).
- **Explicit Orbit of the Nontrivial 8-Cycle of $T_{\sqrt{-2}}$ (`[C]`):**
  $$7-4\sqrt{-2}\ (81) \xrightarrow{1} 3-8\sqrt{-2}\ (137) \xrightarrow{1} -5-10\sqrt{-2}\ (225) \xrightarrow{1} -15-8\sqrt{-2}\ (353) \xrightarrow{1} -23-\sqrt{-2}\ (531)$$
  $$\xrightarrow{4} -5-6\sqrt{-2}\ (97) \xrightarrow{1} -11-4\sqrt{-2}\ (153) \xrightarrow{1} -15+\sqrt{-2}\ (227) \xrightarrow{3} 7-4\sqrt{-2}\ (81).$$
  Note $z_0 = 7 - 4\sqrt{-2} = -(1-\sqrt{-2})^4$; the orbit strictly alternates $0, 1, 0, 1, 0, 1, 0, 1 \pmod{1-\sqrt{-2}}$ in accordance with Theorem 1.3, is a 2-circuit (`[1,1,1,1,4, 1,1,3]`), and spends 6 of its 8 nodes in the negative half-plane $\operatorname{Re}(z) < 0$.

---

## Pillar 2 — Complete Atlas Across the Other Three Euclidean Imaginary Quadratic Rings

### 2.1 Non-Existence of Subcritical $(1+i)$-Syracuse in $\mathbb{Z}[i]$ and the $q > 2$ Unit-Offset Theorem (`[P]`)

**Theorem 2.1 (Gaussian Subcriticality Obstruction) `[P]`:**
No subcritical $(1+i)$-Syracuse map $T(z) = (\alpha z + 1)/(1+i)^{a_t}$ with non-unit $\alpha \in \mathbb{Z}[i]$ ($\gcd(\alpha, 1+i) = 1$) exists.

*Proof.* Since $N(1+i) = 2$, $\mathbb{Z}[i]/(1+i) \cong \mathbb{F}_2$, so $\mathbb{E}[a_t] = 2$ and the norm contraction factor per step is $2^2 = 4$. Subcriticality requires an odd norm $1 < N(\alpha) < 4$, i.e. $N(\alpha) = 3$. Because $a^2 + b^2 \in \{0, 1, 2\} \pmod{4}$ never represents $3$, $3$ is inert in $\mathbb{Z}[i]$. The minimal odd non-unit norm is $N(1+2i) = 5$, forcing drift $\ge \log(5/4) = +0.223144 > 0$. $\blacksquare$

**Theorem 2.2 (Fixed-$+1$ Supercriticality vs. Canonical Unit-Offset Subcriticality for $q > 2$) `[P]`:**
Let $\pi \in \mathcal{O}$ be prime with residue field size $q = N(\pi) > 2$ and $\gcd(\alpha, \pi) = 1$.
1. **Fixed offset $+1$:** For $z$ uniform in $\widehat{\mathcal{O}}_\pi^\times$, $v_\pi(\alpha z + 1) = 0$ with probability $\frac{q-2}{q-1}$ and $v_\pi(\alpha z + 1) = k \ge 1$ with probability $q^{-k}$, giving $\mathbb{E}[a_t] = \frac{q}{(q-1)^2}$. For all three non-binary maps below, $N(\alpha) > q^{q/(q-1)^2}$, making fixed $+1$ strictly supercritical.
2. **Canonical unit-offset Syracuse:** Whenever $\mathcal{O}^\times$ surjects onto $(\mathcal{O}/(\pi))^\times \cong \mathbb{F}_q^\times$ — which holds for $(\mathbb{Z}[i], 2+i)$ ($q=5, \mathcal{R}^\times = \{\pm 1, \pm i\}$), $(\mathbb{Z}[\omega], 1-\omega)$ ($q=3, \mathcal{R}^\times = \{\pm 1\}$), and $(\mathbb{Z}[\omega], 2)$ ($q=4, \mathcal{R}^\times = \{1, \omega, \omega^2\}$) — there is a unique unit $r(z) \in \mathcal{R}^\times$ with $\pi \mid (\alpha z + r(z))$. The resulting map $T(z) = (\alpha z + r(z))/\pi^{a_t}$ satisfies $a_t \ge 1$ everywhere, preserves Haar measure $\nu$ on $\widehat{\mathcal{O}}_\pi^\times$, and yields $P(a_t = k) = (q-1)q^{-k}$, $\mathbb{E}[a_t] = \frac{q}{q-1}$, and exact norm drift $\log(N(\alpha) / q^{q/(q-1)})$. (For $q = 2$, $|\mathbb{F}_2^\times| = 1$, so fixed $+1$ and unit-offset coincide.) $\blacksquare$

### 2.2 Exhaustive Four-Ring Comparison Atlas (`[C]`)

All primary maps were scanned exhaustively over all $\pi$-coprime lattice points in $|a|, |b| \le 300$ (fixed-$+1$ controls over $|a|, |b| \le 100$) with `__int128` overflow threshold $N > 10^{30}$:

| ID | Ring & Map | $N(\alpha), N(\pi)$ | Theory $\mathbb{E}[v_\pi]$ | Empirical $\hat{\mathbb{E}}[v_\pi]$ | Theory Drift | Empirical Drift | Starts | Cycles | Overflow $>10^{30}$ |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| **2A** | $\mathbb{Z}[i]$: $((1+2i)z+1)/(1+i)^a$ | 5, 2 | 2.0000 | 1.9991 | $+0.2231$ | $+0.2238$* | 180,600 | **3** | **98.824%** |
| **2B** | $\mathbb{Z}[i]$: $((1+i)z+r)/(2+i)^a$ | 2, 5 | 1.2500 | 1.2499 | $-1.3187$ | $-1.3188$ | 288,960 | **4** | **0.000%** |
| 2B-ctrl | $\mathbb{Z}[i]$: fixed $+1$, $\pi=2+i$ | 2, 5 | 0.3125 | 0.3124 | $+0.1902$ | $+0.1897$ | 32,320 | 2 | **99.892%** |
| **3A** | $\mathbb{Z}[\omega]$: $(2z \pm 1)/(1-\omega)^a$ | 4, 3 | 1.5000 | 1.5004 | $-0.2616$ | $-0.2620$ | 240,800 | **16** | **0.000%** |
| 3A-ctrl | $\mathbb{Z}[\omega]$: fixed $+1$, $\pi=1-\omega$ | 4, 3 | 0.7500 | 0.7503 | $+0.5623$ | $+0.5625$ | 26,934 | 2 | **99.877%** |
| **3B** | $\mathbb{Z}[\omega]$: $((1-\omega)z+r)/2^a$ | 3, 4 | 1.3333 | 1.3333 | $-0.7498$ | $-0.7498$ | 270,600 | **3** | **0.000%** |
| 3B-ctrl | $\mathbb{Z}[\omega]$: fixed $+1$, $\pi=2$ | 3, 4 | 0.4444 | 0.4443 | $+0.4825$ | $+0.4819$ | 30,200 | 2 | **99.513%** |
| **4A** | $\mathbb{Z}[\omega_7]$: $(\bar\omega_7 z + 1)/\omega_7^a$ | 2, 2 | 2.0000 | 2.0000 | $-0.6931$ | $-0.6932$ | 180,300 | **1** | **0.000%** |
| **4B** | $\mathbb{Z}[\omega_7]$: $(\bar\omega_7^2 z + 1)/\omega_7^a$ | 4, 2 | 2.0000 | 2.0000 | **0.0000** | **$-0.00003$** | 180,300 | **17** | **21.637%**† |

*\*Map 2A multi-step escaping Lyapunov drift over `7,193,255` steps is `+0.233605` (slightly above `+0.223144` due to stopping-time selection on fast boundary crossings). †Map 4B also had `2` (`0.001%`) starts hitting the 5,000-step cap without overflowing or cycling.*

### 2.3 Structural Highlights of Each Ring Atlas (`[C]`+`[P]`)

1. **Gaussian $\mathbb{Z}[i]$:**
   - **2A (Supercritical):** Only `1.176%` converge to cycles: fixed points $z = -1$ ($K=1, S=2$, `0.796%`) and $z = i$ ($K=1, S=1$, `0.065%`), plus a **nontrivial 17-cycle** ($z_0 = 4 - 3i$, $N \in [25, 1285]$, $K=17, S=40 = \lceil 17\log_2 5\rceil$, `word=[1,1,1,1,4,3,2,1,3,6,2,1,3,2,3,3,3]`, basin `0.3151%`).
   - **2B (Subcritical norm-5 unit-offset):** `100%` converge to the 4 unit fixed points $\{1, -1, i, -i\}$ (`K=1, S=1`), with exact `25.0000%` (`72,240`) basin each by exact 4-fold symmetry $T(iz) = iT(z)$.
2. **Eisenstein $\mathbb{Z}[\omega]$:**
   - **3A ($(1-\omega)$-Syracuse, drift $-0.2616$):** `100%` converge to **16 cycles**:
     - Two unit fixed points $\pm \omega$ (`K=1, S=1`, `32.8696%` each; combined `65.74%`),
     - **Two self-negating anti-periodic 28-cycles** ($K=28, S=36$, $T^{14}(z_0) = -z_0$): $z_{\min} = -9-7\omega$ ($N \in [67, 637]$, `19.3397%`) and $z_{\min} = -5+4\omega$ ($N \in [61, 1057]$, `9.6570%`), driven by the exact anti-periodic denominator $(1-\omega)^{18} + 2^{14} = -3^9 + 2^{14} = -3299$,
     - **Six $\pm$-conjugate pairs (= 12 cycles) of length $K=19, S=24$** (`min_nodes` $\pm(15+29\omega), \pm(-9+53\omega), \pm(27+80\omega), \pm(89+83\omega), \pm(117+227\omega), \pm(27+161\omega)$, combined basin `5.26%`), all generated by the **Pythagorean comma** $(1-\omega)^{24} - 2^{19} = 3^{12} - 2^{19} = 7153$! This happens because $1-\omega$ and $\overline{1-\omega} = -\omega^2(1-\omega)$ are associates, forcing $\arg(1-\omega) = -\pi/6 \in \pi\mathbb{Q}$ and $(1-\omega)^{12} = 3^6 \in \mathbb{Z}_{>0}$.
   - **3B ($2$-Syracuse, drift $-0.7498$):** `100%` converge to the 3 unit fixed points $\{-1, -\omega, 1+\omega\}$ (`K=1, S=1`, basins `34.25% / 32.98% / 32.77%`, matching $C_3$ symmetry $T(\omega z) = \omega T(z)$ up to square-box anisotropy).
3. **Kleinian $\mathbb{Z}[\omega_7]$ ($\omega_7 = \frac{1+\sqrt{-7}}{2}$, $\omega_7\bar\omega_7 = 2$):**
   - **4A (Split-2 strongly subcritical, drift $-\log 2$):** `100.0000%` (`180,300/180,300`) collapse to the **unique 2-cycle** $-1 \xrightarrow{1} 1 \xrightarrow{2} -1$ ($K=2, S=3, N_{\min} = N_{\max} = 1$).
   - **4B (Exact zero-drift critical, drift `0.000000`):** `78.362%` converge to **17 finite cycles** — the fixed point $z=-1$ (`K=1, S=3`, basin `44.6234%`) plus **16 nontrivial critical cycles ALL satisfying $S = 2K$** (`S/K = 2.0000` identically!):

| Cycle # (Map 4B) | $K$ | $S$ | $z_{\min}$ | $N_{\min}$ | $N_{\max}$ | Basin % | CF Origin in $2\arctan(\sqrt{7})/\pi$ |
|---|---:|---:|---|---:|---:|---:|---|
| #1 | 1 | 3 | $-1$ | 1 | 1 | 44.6234% | Trivial fixed point |
| #2 | **26** | 52 | $5$ | 25 | $4.76 \times 10^4$ | 16.0516% | $2 \times q_4$ ($10/13$) |
| #3 | **113** | 226 | $1 + 12\omega_7$ | 301 | $6.64 \times 10^5$ | 12.9578% | Convergent $q_6 = 113$ ($87/113$) |
| #4 | **226** | 452 | $21$ | 441 | $9.40 \times 10^{11}$ | 1.8358% | $2 \times q_6$ ($174/226$) |
| #5 | **213** | 426 | $-11 - 24\omega_7$ | 1,537 | $5.03 \times 10^7$ | 1.7593% | Convergent $q_7 = 213$ ($164/213$) |
| #6 | **652** | 1,304 | $21 + 8\omega_7$ | 737 | $2.09 \times 10^{14}$ | 0.8841% | Semiconvergent $q_8 + q_6 = 539+113$ |
| #7, #9–#17 (10 cycles) | **752** | 1,504 | $N_{\min} \in [1.66, 13.3] \times 10^5$ | $1.66 \times 10^5$ | up to $7.57 \times 10^{23}$ | 0.19% total | Convergent $q_9 = 752$ ($579/752$) |
| #8 | **1,504** | 3,008 | $-395 + 192\omega_7$ | 153,913 | $5.69 \times 10^{24}$ | 0.0660% | $2 \times q_9$ ($1158/1504$) |

**Why $K \in \{26, 113, 213, 226, 652, 752, 1504\}$ (`[P]`):** Along $S = 2K$, $|\omega_7^{2K}| = |\bar\omega_7^{2K}| = 2^K$ are **identically equal in modulus**, so $D(K, 2K) = \omega_7^{2K} - \bar\omega_7^{2K} = 2i \cdot 2^K \sin(2K\theta_7)$ ($\theta_7 = \arctan(\sqrt{7})$). The denominator cancels purely by 1D phase alignment whenever $2K\theta_7/\pi$ hits a continued-fraction convergent of $\frac{2\theta_7}{\pi} = 0.7699465438\dots$, whose exact convergents are $10/13, 77/100, 87/113, 164/213, 415/539, 579/752$! At $K = 752$, $|\sin(2 \cdot 752 \cdot \theta_7)| = 6.25 \times 10^{-4}$ (a $1600\times$ linear cancellation), and the cycle's peak norm $N_{\max} \sim 10^{24}$ matches the Brownian-bridge excursion $2^{O(\sqrt{2K})}$ of a 752-step unbiased walk!

---

## Pillar 3 — Complex Cycle-Denominator Spectrum $N(\pi^S - \alpha^K)$ vs. Real $|2^S - 3^K|$

### 3.1 Exact Algebraic Verification of All Cycles (`[P]`+`[C]`)

Every $K$-cycle of $T_{\alpha, \pi, d}$ with valuation word $w = (a_0, \dots, a_{K-1})$, partial sums $S_j = \sum_{i=0}^{j-1} a_i$, and $S = S_K$ satisfies the exact ring equation
$$D_{\mathbb{C}}(K, S) \cdot z_0 = B_{\mathbb{C}}(w), \qquad D_{\mathbb{C}}(K, S) := \pi^S - \alpha^K, \qquad B_{\mathbb{C}}(w) := d \sum_{j=0}^{K-1} \alpha^{K-1-j} \pi^{S_j}.$$
Exact arbitrary-precision verification in $\mathbb{Z}[\sqrt{-2}]$ confirmed **$D_{\mathbb{C}}(K, S) \cdot z_0 = B_{\mathbb{C}}(w)$ across all 23 cycles of all 7 Pillar-1 maps with `0` errors** (`[C]`):
- $T_{1+\sqrt{-2}}, d=+1$:
  - $K=1, S=1, z_0=-1$: $D = -1$, $N(D) = 1$, $B = 1$.
  - $K=2, S=5, z_0=1$: $D = 1 + 2\sqrt{-2}$, $N(D) = 9$, $B = 1 + 2\sqrt{-2}$.
  - $K=8, S=13, z_0 = 7 - 4\sqrt{-2}$: $D = -17 + 8\sqrt{-2}$, $N(D) = 417 = 3 \times 139$, $N(B) = 33{,}777 = 81 \times 417$, **$N(D)/3^8 = 0.06356$** (vs. real $|2^{13} - 3^8|/3^8 = 0.24859$ — a **$3.91\times$ stronger cancellation**!).
- $T_{1-\sqrt{-2}}, d=+1$:
  - $K=2, S=3, z_0=1$: $D = (\sqrt{-2})^3 - (1-\sqrt{-2})^2 = (-2\sqrt{-2}) - (-1-2\sqrt{-2}) = +1$, $N(D) = 1$, $B = 1$.

### 3.2 Exact Phase-Cancellation Formula & Critical-Corridor Comparison (`[P]`+`[C]`)

**Theorem 3.1 (Complex Phase-Cancellation Law) `[P]`:**
In $\mathbb{Z}[\sqrt{-2}]$ with $\pi = \sqrt{-2} = \sqrt{2} e^{i\pi/2}$ and $\alpha = 1 + \sqrt{-2} = \sqrt{3} e^{i\theta_0}$ ($\theta_0 = \arctan(\sqrt{2}) = 0.955316618\dots$):
$$N(\pi^S - \alpha^K) = |\pi^S - \alpha^K|^2 = 2^S + 3^K - 2 \cdot 2^{S/2} 3^{K/2} \cos\left(S \frac{\pi}{2} - K \theta_0\right).$$
Writing $2^S / 3^K = 1 + \delta$ and $\phi = S\frac{\pi}{2} - K\theta_0 \pmod{2\pi}$, as $(\delta, \phi) \to (0, 0)$:
$$\frac{N(D_{\mathbb{C}}(K, S))}{3^K} = (\sqrt{1+\delta} - 1)^2 + 2\sqrt{1+\delta}(1 - \cos\phi) = \frac{\delta^2}{4} + \phi^2 + O(|\delta|^3 + |\delta|\phi^2 + \phi^4).$$

**Key Consequence (`[P]`):** While real $|2^S - 3^K|/3^K = |\delta|$ requires only 1D modulus matching (Dirichlet threshold $\delta \lesssim K^{-1}$), complex $N(D_{\mathbb{C}})/3^K$ requires **simultaneous 2D modulus and phase matching** ($\max(|\delta|, |\phi|) \lesssim K^{-1/2}$ by Dirichlet), yet because the algebraic norm squares the modulus, the resulting Dirichlet norm-ratio threshold $(K^{-1/2})^2 = K^{-1}$ matches real $3x+1$ asymptotically while beating real $3x+1$ on small-$K$ 2D hits (such as $K=8, S=13$, where $\delta = 0.2486$ and $\phi = +0.2115\text{ rad}$ give $\delta^2/4 + \phi^2 \approx 0.0602 \ll 0.2486$).

**Critical Corridor Computation ($1 \le K \le 500$, $S = \lceil K\log_2 3\rceil$) `[C]`:**
- Phase-Cancellation Formula verified to max relative error `1.770e-12` across all $500$ points.
- **Typical behavior:** Median $N(D_{\mathbb{C}})/3^K = 2.209010$ vs. median real $|2^S - 3^K|/3^K = 0.416384$ (median ratio $5.8128\times$ larger in $\mathbb{C}$ because random phase averages $\cos\phi$ to $0$).
- **2D alignment wins:** Complex beats real ($N(D_{\mathbb{C}}) < |2^S - 3^K|$) on **89 / 500 = 17.8%** of corridor indices.
- **Record 2D complex hits vs. phase-killed real convergents:**

| $(K, S)$ | $N(D_{\mathbb{C}})/3^K$ | Real $|2^S - 3^K|/3^K$ | Phase Error $\phi$ (rad) | Regime |
|---|---:|---:|---:|---|
| $(393, 623)$ | **$1.882 \times 10^{-3}$** | $7.903 \times 10^{-2}$ | $-0.01911$ | #1 complex hit ($42\times$ smaller than real) |
| $(217, 344)$ | $2.242 \times 10^{-3}$ | $4.474 \times 10^{-2}$ | $+0.04141$ | #2 complex hit ($20\times$ smaller than real) |
| $(41, 65)$ | $1.047 \times 10^{-2}$ | $1.153 \times 10^{-2}$ | $+0.10193$ | Simultaneous real + complex hit |
| $(306, 485)$ | $2.317$ | **$1.023 \times 10^{-3}$** | $-1.72956$ | #1 real convergent **killed** ($2265\times$ larger in $\mathbb{C}$) |
| $(253, 401)$ | $1.590$ | $3.115 \times 10^{-3}$ | $-1.36327$ | #2 real convergent killed by phase mismatch |

*Small-$(K,S)$ scan ($1 \le K \le 25, 1 \le S \le 50$):* $\alpha = 1+\sqrt{-2}$ has 44 pairs with $N(D) \le 500$ (smallest: $(1,1)$ with $N=1$, $(2,1)$ with $N=3$, $(2,2)$ and $(2,5)$ with $N=9$, and corridor hit $(8,13)$ with $N=417$); $\bar\alpha = 1-\sqrt{-2}$ has 41 pairs (smallest: $(2,3)$ with $N=1$ — its unique global attractor!).

---

## Pillar 4 — Complex Phase Equidistribution, Zero-Drift Diffusion, and $\pi$-Adic Conjugacy

### 4.1 Uniform Phase Equidistribution & Super-Diffusive 4-Fold Weyl Cancellation (`[P]`+`[C]`)

Using exact arbitrary-precision trajectories (starting at $N(z_0) \sim 10^{240}$ for $\mathbb{Z}[\sqrt{-2}]$ and $N(z_0) \sim 10^{52}$ for critical $\mathbb{Z}[\omega_7]$), we measured circular resultants $R_m = \left|\frac{1}{N}\sum_{t=0}^{N-1} e^{i m \arg(z_t)}\right|$ ($m=1,\dots,6$) and two-sided Kolmogorov–Smirnov tests against $\operatorname{Uniform}[-\pi, \pi)$:

| System | Steps $N$ | $\hat{\mathbb{E}}[v_\pi]$ | $R_1$ | $R_2$ | $R_3$ | **$R_4$** | $R_5$ | $R_6$ | $1/\sqrt{N}$ | KS $D$ | KS $p$-value |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $T_{1+\sqrt{-2}}$ | 19,188 | 1.9902 | .00838 | .00939 | .00845 | **`.00006`** | .00427 | .00776 | .00722 | .00513 | **0.6929** |
| $T_{1-\sqrt{-2}}$ | 19,155 | 1.9915 | .00299 | .01193 | .00461 | **`.00008`** | .00516 | .00373 | .00723 | .00621 | **0.4493** |
| $T_{\omega_7}^{(2)}$ | 30,000 | 2.0058 | .00308 | .00799 | .00517 | `.00875` | .00046 | .00209 | .00577 | .00380 | **0.7797** |

All three maps are statistically indistinguishable from exact uniform equidistribution on $S^1$ ($p \in [0.45, 0.78]$). Moreover, the $120\times$ anomaly at $R_4$ for $\mathbb{Z}[\sqrt{-2}]$ is an exact theorem:

**Theorem 4.1 (Deterministic 4-Fold Weyl Rotation and $O(1/N)$ Super-Cancellation) `[P]`:**
In $\mathbb{Z}[\sqrt{-2}]$, $\arctan(\sqrt{2})/\pi \notin \mathbb{Q}$ (if $k\arctan(\sqrt{2}) \in \pi\mathbb{Z}$ for $k \ge 1$, then $(1+\sqrt{-2})^k \in \mathbb{R}$, so $(1+\sqrt{-2})^k = (1-\sqrt{-2})^k$, contradicting unique factorization since $1\pm\sqrt{-2}$ are non-associate primes). Because $\arg(\sqrt{-2}) = \pi/2$, each step of $T_{1\pm\sqrt{-2}}$ shifts $4\arg(z_t) \bmod 2\pi$ by $\pm 4\arctan(\sqrt{2}) - 2\pi a_t + O(|z_t|^{-1}) \equiv \pm 4\arctan(\sqrt{2}) + O(|z_t|^{-1}) \pmod{2\pi}$, **completely eliminating the random valuation $a_t$**. Along any high-norm trajectory segment of length $N$ with $\sum |z_t|^{-1} = O(1)$, the geometric Weyl sum yields $R_4 = O(1/N)$ (`1/19188 = 0.000052`, observed `0.00006` and `0.00008`) instead of random-walk $O(1/\sqrt{N})$. By contrast, in $\mathbb{Z}[\omega_7]$, $\arctan(\sqrt{7})/\pi \notin \mathbb{Q}$ (same UFD proof on $\omega_7, \bar\omega_7$), so $a_t$ never cancels for any $m \ge 1$ and $R_4 = 0.00875$ stays at the $O(1/\sqrt{N})$ noise floor. $\blacksquare$

### 4.2 Exact Zero-Drift Diffusive Dynamics of Critical Kleinian $T_{\omega_7}^{(2)}$ (`[C]`)

Across 30 independent 1,000-step trajectories (`30,000` steps) starting at $N(z_0) \sim 10^{52}$:
- Empirical step drift $\hat{\mathbb{E}}[\Delta \log N] = -0.003997$ (theory `0.000000`; $0.7\sigma$ from zero),
- Empirical step variance $\widehat{\operatorname{Var}}[\Delta \log N] = 0.958248$ vs. exact theory $2(\ln 2)^2 = 0.960906$ (`0.28%` error),
- Diffusive variance ratio $\operatorname{Var}(\log N(z_t) - \log N(z_0))/t$: `1.092` ($t=100$), `0.635` ($t=300$), `0.694` ($t=600$), `0.923` ($t=1000$) — confirming diffusive $\sim \sigma^2 t$ spreading with zero ballistic drift.
- **Gambler's Ruin Barrier Scaling** (`357` box starts with mean $\log_2 N_0 = 16.32$, lower capture $N \le 2^{10}$, upper barrier $2^B$ within 8,000 steps):
  - $B = 40$: `19.9%` crossed (Gambler's Ruin $\frac{16.32-10}{40-10} = 21.1\%$),
  - $B = 60$: `12.0%` crossed (GR `12.6%`),
  - $B = 80$: `7.8%` crossed (GR `9.0%`),
  - $B = 100$: `4.8%` crossed (GR `7.0%`, slightly truncated by the 8,000-step diffusive horizon $t \sim B^2/2$).

### 4.3 Universal $\pi$-Adic Parity Conjugacy vs. Local Ring Non-Isomorphism (`[P]`+`[C]`)

**Theorem 4.2 (Universal $\pi$-Adic Parity Conjugacy and Local Ring Classification) `[P]`:**
1. For **any** ring of integers $\mathcal{O}$, prime $\pi \in \mathcal{O}$ with $N(\pi) = 2$ ($\mathcal{O}/(\pi) \cong \mathbb{F}_2$), and $\pi$-odd $\alpha \in \mathcal{O}$, define the accelerated map $C(z) = z/\pi$ ($\pi \mid z$) and $(\alpha z + 1)/\pi$ ($\pi \nmid z$) on $\widehat{\mathcal{O}}_\pi$. By induction on $n$, $C^n(z_0 + \pi^n u) \equiv C^n(z_0) + \alpha^k u \equiv C^n(z_0) + u \pmod{\pi}$, so the parity-vector map $Q_n: \mathcal{O}/(\pi^n) \to \{0,1\}^n$ is a bijection for every $n \ge 1$. In the inverse limit, $Q: \widehat{\mathcal{O}}_\pi \xrightarrow{\sim} \{0,1\}^\mathbb{N}$ is an **exact homeomorphism and Haar-measure-preserving isomorphism** conjugating $C$ to the one-sided Bernoulli shift $\sigma$.
2. **Local ring classification:**
   - $\widehat{\mathcal{O}}_{(\omega_7)} \cong \mathbb{Z}_2$ **as topological rings** (unramified, $e = 1$), because $x^2 - x + 2 \equiv x(x-1) \pmod 2$ lifts by Hensel's lemma to a unique root $r_0 \in 2\mathbb{Z}_2$ with $v_2(r_0) = 1$, embedding $\mathbb{Z}[\omega_7] \hookrightarrow \mathbb{Z}_2$ via $\omega_7 \mapsto r_0$.
   - $\mathbb{Z}_2[\sqrt{-2}]$ and $\mathbb{Z}_2[i]$ are **ramified** ($e = 2$) and **pairwise non-isomorphic** to $\mathbb{Z}_2$ and to each other (since $-1, -2 \notin (\mathbb{Q}_2^\times)^2$ and $-1 / (-2) = 1/2 \notin (\mathbb{Q}_2^\times)^2$, so $\mathbb{Q}_2(\sqrt{-1}) \not\cong \mathbb{Q}_2(\sqrt{-2})$).
   - Nevertheless, all five binary systems ($\mathbb{Z}$, $\mathbb{Z}[\sqrt{-2}]$, $\mathbb{Z}[i]$, and both $\mathbb{Z}[\omega_7]$ maps) are **mutually topologically and measure-theoretically conjugate** on their $\pi$-adic completions! $\blacksquare$

**Exact Computational Verification (`[C]`):**
- Depth-$12$ bijection $Q_{12}: \mathcal{O}/(\pi^{12}) \xrightarrow{\sim} \{0,1\}^{12}$ verified with **`4096 / 4096` unique vectors (`0` collisions)** across all five binary maps: $\mathbb{Z}$, $\mathbb{Z}[\sqrt{-2}]$, $\mathbb{Z}[i]$, $T_{\omega_7}^{(1)}$, and $T_{\omega_7}^{(2)}$.
- Hensel root computed to 64 bits: $r_0 \equiv \texttt{0xf325a24e31b39fa6} \pmod{2^{64}}$ with $(r_0^2 - r_0 + 2) \bmod 2^{64} = 0$ and $v_2(r_0) = 1$. Commutativity of $T_{\omega_7}^{(1)}$ with $\iota(a + b\omega_7) = a + br_0$ verified modulo $2^{50}$ across 100 random states with **`0` errors**.

---

## Pillar 5 — Synthesis: The Complex-Twin Barrier (Test 289)

### 5.1 Side-by-Side Structural Ledger

| Property | Real $3x+1$ on $\mathbb{Z}_{>0}$ | $T_{1+\sqrt{-2}}$ on $\mathbb{Z}[\sqrt{-2}]$ | $T_{1-\sqrt{-2}}$ on $\mathbb{Z}[\sqrt{-2}]$ | $T_{\omega_7}^{(1)}$ on $\mathbb{Z}[\omega_7]$ | $T_{\omega_7}^{(2)}$ on $\mathbb{Z}[\omega_7]$ |
|---|---|---|---|---|---|
| Ring arithmetic | Euclidean UFD, $h=1$ | Euclidean UFD, $h=1$ | Euclidean UFD, $h=1$ | Euclidean UFD, $h=1$ | Euclidean UFD, $h=1$ |
| Units $\mathcal{O}^\times$ | $\{\pm 1\}$ | $\{\pm 1\}$ | $\{\pm 1\}$ | $\{\pm 1\}$ | $\{\pm 1\}$ |
| Residue field $\mathcal{O}/(\pi)$ | $\mathbb{F}_2$ ($q=2$) | $\mathbb{F}_2$ ($q=2$) | $\mathbb{F}_2$ ($q=2$) | $\mathbb{F}_2$ ($q=2$) | $\mathbb{F}_2$ ($q=2$) |
| Fixed offset $d=+1$ forces $a_t \ge 1$ | Yes | Yes | Yes | Yes | Yes |
| Haar valuation law $P(a_t=k)=2^{-k}$ | Yes ($\mathbb{E}=2$) | Yes ($\mathbb{E}=2$) | Yes ($\mathbb{E}=2$) | Yes ($\mathbb{E}=2$) | Yes ($\mathbb{E}=2$) |
| $\pi$-adic parity conjugacy to $\sigma$ | Exact homeo & Haar | Exact homeo & Haar | Exact homeo & Haar | Exact homeo & Haar | Exact homeo & Haar |
| $\pi$-adic ring $\widehat{\mathcal{O}}_\pi$ | $\mathbb{Z}_2$ ($e=1$) | $\mathbb{Z}_2[\sqrt{-2}]$ ($e=2$) | $\mathbb{Z}_2[\sqrt{-2}]$ ($e=2$) | $\mathbb{Z}_2$ (**ring-isom!**) | $\mathbb{Z}_2$ (**ring-isom!**) |
| Counting-height drift $\mathbb{E}[\Delta\log H]$ | $\log(3/4)$ | **$\log(3/4)$** | **$\log(3/4)$** | $-\log 2$ | **$0.0000$** |
| Algebraic cycle denominator | $2^S - 3^K$ | $\pi^S - \alpha^K$ | $\pi^S - \bar\alpha^K$ | $\omega_7^S - \bar\omega_7^K$ | $\omega_7^S - \bar\omega_7^{2K}$ |
| Invariant positive cone $\mathbb{Z}_{>0}$ | **YES (1D order)** | **NO (full $\mathbb{C}$)** | **NO (full $\mathbb{C}$)** | **NO (full $\mathbb{C}$)** | **NO (full $\mathbb{C}$)** |
| Observed cycles in box | $1$ on $\mathbb{Z}_{>0}$ ($5$ on $\mathbb{Z}$) | **$3$ (incl. nontrivial 8-cycle)** | **$1$ (`100%` basin)** | **$1$ (`100%` basin)** | **$17+$ (CF resonances)** |

### 5.2 Test 289 Elimination Verdict (`[P]`+`[C]`+`[R]`+`[H]`)

**Test 289 (The Complex-Twin Barrier) `[R]`:** Any proof strategy for `Collatz.NoNontrivialCycles` that uses **only**:
1. Euclidean UFD / PID structure with unit group $\{\pm 1\}$ and binary residue field $\mathbb{F}_2$,
2. Fixed unit offset $d = +1$ and exact $\pi$-adic Haar preservation / Bernoulli shift conjugacy on $\widehat{\mathcal{O}}_\pi$,
3. Subcritical counting-height Lyapunov drift $\log(3/4)$ and uniform angular/phase mixing,
4. The algebraic cycle identity $D(K, S) z_0 = B(w)$ and asymptotic Baker-type lower bounds on $N(D)/3^K$,

is **rigorously eliminated** by $T_{1+\sqrt{-2}}$ on $\mathbb{Z}[\sqrt{-2}]$. It satisfies (1)–(4) identically yet admits **three cycles** — including the primitive nontrivial $K=8, S=13$ cycle $z_0 = 7 - 4\sqrt{-2}$ (`11.20%` basin) and the fixed point $-1$ (`33.33%` invariant ideal basin).

**What Truly Separates Real $3x+1$ on $\mathbb{Z}_{>0}$ (`[P]`+`[H]`):**
1. **Absence of a Complex Phase / Sign-Flipping Cone (`[P]`):** Real $3x+1$ on $\mathbb{Z}_{>0}$ preserves the 1D Archimedean positive cone $\mathbb{R}_{>0}$, enforcing strictly positive summands $B(w) = \sum 3^{K-1-j} 2^{S_j} > 0$, strictly positive $D = 2^S - 3^K > 0$, and blocking the negative-sign cycles ($-1, -5, -17$). In $\mathbb{Z}[\sqrt{-2}]$, multiplication by $\alpha/\pi^a$ rotates through $S^1$ with dense phase; no proper angular sector is forward-invariant, so complex phase cancellation in both $D_{\mathbb{C}}(8,13) = -17+8\sqrt{-2}$ and $B_{\mathbb{C}}(w)$ opens a 2-circuit cycle mirroring real $-17$ (`3n-1`).
2. **Archimedean Orientation Rigidity (`[C]`+`[H]`):** Even with identical $\log(3/4)$ drift and no invariant positive cone, flipping $\alpha \mapsto \bar\alpha$ inside $\mathbb{Z}[\sqrt{-2}]$ collapses the cycle count from 3 ($T_{1+\sqrt{-2}}$) to 1 ($T_{1-\sqrt{-2}}$, `100%` basin across `240,400` starts). Thus any successful global proof of `NoNontrivialCycles` for real $3x+1$ must explicitly exploit **both** the exact 1D Archimedean sign/order positivity of $\mathbb{Z}_{>0}$ **and** fine arithmetic structure of the global numerator-denominator divisibility $D \mid B(w)$ beyond local $\pi$-adic conjugacy and height drift.

---

## Reproducibility & Verification Status

All C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11`) and pure-stdlib Python scripts execute end-to-end via the self-contained replay script `replay.sh` in **1.80 seconds total**, with every binary and script strictly passing `ulimit -v 240000` and `timeout 12s`, exiting `0` with `0` compiler warnings, `0` cycle-equation errors across all 23 verified cycles, `0` conjugacy collisions across all 5 binary rings (`4096/4096`), and `0` Hensel commutativity errors modulo $2^{50}$.
