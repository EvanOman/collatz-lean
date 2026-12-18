# Wave 150B — Continent 267 (Pisano Periods $\pi(x_t)$, Fibonacci Rank $\alpha(x_t)$ & Base-2/3/Fibonacci Pseudoprimes, Test 294) & Continent 268 (Bernoulli Numbers $B_{2k}$, Irregular Primes, Wolstenholme-Prime Kummer Automata & von Staudt–Clausen Poles $D_{x_t\pm 1}$, Test 295)

> **Wave:** 150B (Continents `267–268`, Elimination Filter Tests `294–295`, **Candidate Dossier `#100` — Centennial Candidate Dossier**)  
> **Methodology:** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) (Stage-1 exact-arithmetic C11 & Python fast-kill + proof construction, `0` LOC Lean)  
> **Status:** Both sub-tracks independently replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero warnings, zero errors) and hygiene-clean.

---

## Part I — Continent 267 (Test 294): Pisano Periods $\pi(x_t)$, Fibonacci Rank of Apparition $\alpha(x_t)$, $\omega_F \in \{1,2,4\}$ Rigidity, & Base-$2$/Base-$3$/Fibonacci Pseudoprimes

# Wave 150B-A — Continent 267 (`Test 294`): Pisano Periods $\pi(x_t)$, Fibonacci Rank of Apparition $\alpha(x_t)$, $\omega_F(x_t) \in \{1, 2, 4\}$ Rigidity, Rank-Bounded Exclusion $F_{48}$, & Pseudoprime Transitions Along Collatz Orbits

> **Scope:** Stage-1 fast-kill, exact proof, and certified computational census of Fibonacci-modular invariants ($\alpha(x_t)$, $\pi(x_t)$, $\omega_F(x_t) = \pi(x_t)/\alpha(x_t)$, Wall–Sun–Sun divisibility), rank-bounded finite exclusion ($F_{48}$), Fibonacci-to-Collatz blowup, and base-2 / base-3 / Fibonacci pseudoprimes (`PSP(2)`, `SPSP(2)`, `PSP(3)`, `SPSP(3)`, `FibPSP`) on the accelerated odd Collatz map $T(x) = (3x+1)/2^{a(x)}$ ($a(x) = v_2(3x+1)$), calibrated against Gate-0 controls (`3x-1`, `3x+5`, `5x+1`, and the complete catalog of **404** nontrivial primitive positive $3x \pm d$ cycles with odd $1 \le |d| \le 299$, $3 \nmid d$, totaling **5,943** nodes).  
> **Epistemic Tags:** `[P]` = self-contained mathematical proof; `[C]` = exact reproducible computation (0 floating-point shortcuts in arithmetic predicates); `[R]` = classical literature result; `[H]` = heuristic / barrier assessment.  
> **Lean Code:** `0` LOC (Stage-1 fast-kill & exact computation per methodology).  
> **Replay Verification:** Self-contained C11 (`-O2 -Wall -Wextra -Werror -std=c11`) + Python 3 suite (`p1_pisano_census.c`, `p2_pseudoprimes.c`, `p3_fm_and_blowup.py`, `p4_404_cycles_audit.c`, orchestrated by `replay.sh`) exits `0` in `4.06s` total wall time under strict `(ulimit -v 240000 && timeout 12s ...)` per binary/script.

---

## Executive Summary

1. **Pillar 1 — Exact $\omega_F(x) \in \{1, 2, 4\}$ Classification, Unconditional Odd-Rank Kill, Mod-20 Automaton, & Prime-to-Prime $v_2$-Coupling Laws (`[P][C][R]`):**
   - **Theorem 1 (Exact Composite $\omega_F$ Classification, `[P]`):** For every odd integer $x = \prod p_i^{e_i} \ge 3$, $\omega_F(x) := \pi(x)/\alpha(x) \in \{1, 2, 4\}$ is completely determined by the $2$-adic valuations $v_2(\alpha(p))$ of its prime divisors:
     - $\omega_F(x) = 4 \iff 2 \nmid \alpha(x) \iff \forall p \mid x,\ v_2(\alpha(p)) = 0$;
     - $\omega_F(x) = 1 \iff \forall p \mid x,\ v_2(\alpha(p)) = 1$;
     - $\omega_F(x) = 2$ otherwise (either $4 \mid \alpha(x)$, or $\alpha(x) \equiv 2 \pmod 4$ with mixed prime parities).
     Verified with **`0` errors** across all `99,999` odd $x \in [3, 200000)$ (`0` Wall–Sun–Sun primes `< 600,005`). By Lagarias–Chebotarev density `[R]`, primes partition `1/3 : 1/3 : 1/3` across $\omega_F \in \{1, 2, 4\}$ (`33.23% : 33.31% : 33.47%` for $p < 200,000$), while odd integers collapse by Landau–Selberg to `9.204% : 79.294% : 11.502%` below $200,000$ (asymptotically `0% : 100% : 0%`).
   - **Theorem 2 (2-Line Unconditional Odd-Rank Kill, `[P]`):** Every odd $x > 1$ with $\omega_F(x) = 4$ ($2 \nmid \alpha(x)$) divides $F_{2k+1} = F_k^2 + F_{k+1}^2$, forcing every prime $p \mid x$ to satisfy $p \equiv 1 \pmod 4$ and hence $x \equiv 1 \pmod 4 \implies a(x) \ge 2 \implies T(x) \le (3x+1)/4 < x$. This **unconditionally kills ALL nontrivial `3x+1` cycles and ALL divergent `3x+1` orbits** with $2 \nmid \alpha(x_t)$ (strictly decreasing at every step; longest chain `< 200,000` is `6` nodes from `132,301`). On $3x + d$ ($d \equiv 1 \pmod 4$), the same proof forces every pure $\omega_F = 4$ cycle to lie strictly below $d$ ($x_t < d$), **sharply confirmed by Gate-0**: exactly `4/404` real primitive cycles (`d = +97, +101, +229, +281`) are pure $\omega_F = 4$, and all four satisfy $\max(x_t) < d$!
   - **Theorem 3 ($\omega_F = 1$ Split-Prime Lock & Mod-20 Automaton, `[P]`):** Every prime with $v_2(\alpha(p)) = 1$ divides $L_k$ ($k$ odd) and hence satisfies $5F_k^2 \equiv 4 \pmod p \implies (\frac{5}{p}) = +1$ ($p \equiv \pm 1 \pmod 5$). Consequently, any `3x+1` transition inside $\omega_F = 1$ obeys a rigid mod-20 automaton: **$11 \pmod{20}$ has out-degree `0`**, $x \equiv 1 \pmod 5 \implies 2 \mid a(x)$, $x \equiv 4 \pmod 5 \implies 2 \nmid a(x)$, and $x \equiv 9 \pmod{20} \implies a(x) \ge 3$ (`0` violations across all `1,569` staying transitions `< 200,000`). However, `{1, 9, 19} \pmod{20}` retains upward cycles in the mod-20 quotient (longest `3x+1` chain `< 200,000`: `7` nodes from `89,599`), and Gate-0 falsifies universal $\omega_F = 1$ exclusion at `3x+119 {11, 19}`.
   - **Theorem 4 (Exact Inert-Prime Identity & Prime-to-Prime Forensics, Crosswalk with C260, `[P][C]`):** For every inert prime $p \equiv \pm 2 \pmod 5$, Frobenius norm $\phi^{p+1} = -1$ in $\mathbb{F}_{p^2}^\times$ forces **$v_2(\pi(p)) = v_2(p+1) + 1$ identically**. Coupled with `a = 2` identities, this explains `100%` of the prime-to-prime $v_2$ anomalies:
     - `3x+1`, $p \equiv 1 \pmod 8$: `split -> split` ($4(q-1) = 3(p-1)$) yields **$r = +0.7273$ (`+13.78\sigma`)** on $v_2(\pi)$ and **$+0.5570$ (`+10.55\sigma`)** on $v_2(\alpha)$; **`split -> inert` flips sign to `-0.4462` (`-8.45\sigma`)** via exact quadratic-field switching between $p-1$ and $q+1$!
     - `3x-1`, $p \equiv 7 \pmod 8$, `inert -> inert` ($4(q+1) = 3(p+1)$): yields **$r = +1.0000$ (`+19.44\sigma`, `378/378` exact $v_2(\pi(q)) = v_2(\pi(p)) - 2$)**!
     - Uncoupled $p \equiv 5 \pmod 8$ (`a \ge 3`) on `3x+1` collapses to pure noise (`|z| \le 1.33`).

2. **Pillar 2 — Exhaustive Pseudoprime Census to $10^7$ (`[P][C]`):**
   - Exact odd composite counts `< 10^7` verified against OEIS: `PSP(2) = 750`, `SPSP(2) = 162`, `PSP(3) = 749`, `SPSP(3) = 207`, `FibPSP = 511` ($\gcd(x, 10) = 1$), `Carmichael = 105`; triple intersection `SPSP(2) ∩ SPSP(3) ∩ FibPSP = 0`.
   - **Theorem 5 (`[P]`):** No semiprime $3p$ is ever `SPSP(2)` (explaining **`0/162`** multiples of `3` in `SPSP(2)` `< 10^7` vs `65/750` in `PSP(2)`). The `1 mod 4` bias decreases monotonically from Carmichael (`96.19%`) $\to$ `PSP(2)` (`86.00%`) $\to$ `SPSP(2)` (`74.69%`) $\to$ `PSP(3)` (`69.83%`) $\to$ `SPSP(3)` (`61.35%`) $\to$ `FibPSP` (`54.40%`), where stratifying `FibPSP` by $(\frac{5}{x})$ unmasks a **mirror-symmetric polarization**: `70.53%` $1 \bmod 4$ on split vs `72.40%` $3 \bmod 4$ on inert!
   - **Transitions & Glide Records (`[C]`):** Under `3x+1`, **ZERO chains of length $\ge 2$ steps** exist in any of the 5 classes `< 10^7`, and **`0` edges** exist in `SPSP(2)` or `SPSP(3)`. All `6/6` single-step `3x+1` edges (`4369->3277`, `2649361->1987021` [simultaneously `PSP(2)` & `PSP(3)`!], `121->91`, `118441->88831`, `4250681->3188011`) occur strictly at **`a = 2`** ($4(y-1) = 3(x-1)$ sharing the entire smooth odd core of $x-1$); conversely, `3x-1` exhibits `3` `a = 1` `FibPSP` edges and `1` `SPSP(2)` edge (`1397419 -> 2047`, $a = 11$, with exact $x-1 = 683(y-1)$). Remarkably, the famous `x0 = 27` orbit hits **`121 [SPSP3] -> 91 [PSP3]`** at odd-steps `7 -> 8` and **`377 [FibPSP]`** at step `20`; `703` starts on `SPSP(3)`; `77031` hits `3827 [FibPSP]` & `7381 [PSP3]`; `63728127` hits `88573 [SPSP3]`.

3. **Pillar 3 — Exact $F_{48}$ Finite Exclusion, Entry-Point Floor, & Fibonacci-to-Collatz Blowup (`[P][C]`):**
   - Exact enumeration of $F_{48} = \{x \text{ odd} \ge 1 : \alpha(x) \le 48\}$ yields **`|F_{48}| = 279`** (`278` nontrivial odd $x > 1$, $\max(F_{48}) = F_{47} = 2,971,215,073$), certifying **ZERO nontrivial `3x+1` cycles** inside $F_{48}$ (`40` nontrivial edges, exact longest acyclic chain `8` nodes: `33 -> 25 -> 19 -> 29 -> 11 -> 17 -> 13 -> 5`, ranks `[20, 25, 18, 14, 10, 9, 7, 5]`). Gate-0 controls immediately produce cycles inside $F_{48}$: `3x-1 {5, 7}` ($F_8$), `3x+5 {23, 37, 29}` ($F_{24}$), `5x+1 {1, 3}` ($F_4$) and `{17, 43, 27}` ($F_{44}$).
   - **Theorem 6 (Exact Fibonacci-Entry-Point Floor, `[P]`):** For all integers $x \ge 2$, $\alpha(x) \ge \lceil \log_\varphi(\sqrt 5 (x - \frac{1}{2})) \rceil$, with equality **iff $x = F_m$** (`0` errors on $F_{48}$); the naive floor $\lceil \log_\varphi(\sqrt 5 \, x) \rceil$ strictly overshoots by `+1` at every odd-index $F_{2k+1}$!
   - **Fibonacci-to-Collatz Blowup (`[C]`):** Across all `38` odd $F_m$ ($4 \le m \le 59$), one `3x+1` step explodes minimal logarithmic rank $\alpha(F_m) = m$ to generic exponential rank $\alpha(T(F_m)) \approx T(F_m)^{0.93}$ (median $\log\alpha/\log T = 0.9264$), peaking at $\alpha(T(F_{58})) / 58 = 1.529 \times 10^{10}$ (where $T(F_{58}) = 886,930,094,819$ is prime with full rank $T-1$).

4. **Pillar 4 — Complete `404`-Cycle Audit (`5,943` Nodes + `3` `5x+1` Cycles, `[C]`):**
   - Exact counts across `404` real primitive `3x \pm d` cycles: Pure $\omega_F = 1$: **`1`** (`d=+119 {11, 19}`); Pure $\omega_F = 2$: **`4`** (`d=-31, -139, +247, +269`); Pure $\omega_F = 4$: **`4`** (`d=+97, +101, +229, +281`, all $\max < d$); Pure $F_{48}$: **`25`** (`6.19%`); Pure split: **`9`** (incl. `3x+5 {19, 31, 49}`); Pure inert: **`4`** (and both nontrivial `5x+1` 3-cycles are pure inert).
   - Exact pseudoprime hits across `5,943` nodes: `PSP(2)=38`, `SPSP(2)=4`, `PSP(3)=71`, `SPSP(3)=31`, `FibPSP=35`, `Carmichael=9`.
   - Apparent node-level $\omega_F$ and $\alpha(x)/x$ deviations vs `gcd(m, 6)=1` (`omega_F=1: 20.38%` vs `19.25%`) are **100% unmasked** by cycle primitivity $\gcd(m, 6|d|) = 1$ (`20.375%` vs `20.565%`, `E[alpha/x] = 0.49689` vs `0.49646`).

5. **Pillar 5 — Honest Verdict (`[H]`):** Pisano periods $\pi(x_t)$, Fibonacci ranks $\alpha(x_t)$, and pseudoprime predicates yield crisp unconditional structural kills (`\omega_F = 4`, $F_{48}$, `11 \pmod{20}` on `\omega_F = 1`) and exact algebraic prime-to-prime $v_2$-laws, but hit the **Coprime Haar-Mixing Wall** on bulk cycles and divergent orbits: $\omega_F = 2$ has asymptotic density `1` and survives freely across `3x \pm d` controls, `3x+1` admits genuine mod-20 survival inside $\omega_F = 1$, and coprime consecutive moduli $\gcd(x_t, x_{t+1}) = 1$ decouple $\alpha(x_t)$ and $\alpha(x_{t+1})$ once small-prime coprimality and `a = 1, 2` prime $v_2$-shifts are accounted for.

---

## Pillar 1 — Exact $\omega_F(x) \in \{1, 2, 4\}$ Classification, Odd-Rank Kill, Mod-20 Automaton, & Pisano Census

### 1.1 Exact Composite $\omega_F(x)$ Theorem (`[P][R]`)

Let $F_0 = 0, F_1 = 1, F_{n+1} = F_n + F_{n-1}$, and $L_n = F_{n-1} + F_{n+1}$ be the Fibonacci and Lucas sequences. For every odd integer $x \ge 3$, let $\alpha(x) := \min\{k \ge 1 : x \mid F_k\}$ be the Fibonacci rank of apparition, $\pi(x) := \min\{k \ge 1 : F_k \equiv 0,\ F_{k+1} \equiv 1 \pmod x\}$ the Pisano period, and $\omega_F(x) := \pi(x)/\alpha(x)$.

**Theorem 1 (Exact Composite $\omega_F$ Classification, `[P]` / `[R: Wall 1960; Vinson 1963]`):**  
*Let $x = \prod_{i=1}^r p_i^{e_i} \ge 3$ be any odd integer, and set $v_i := v_2(\alpha(p_i))$ and $v_{\max} := v_2(\alpha(x)) = \max_i v_i$. Then $\omega_F(x) \in \{1, 2, 4\}$, and:*
1. *$\omega_F(x) = 4 \iff v_{\max} = 0 \iff 2 \nmid \alpha(x) \iff \forall i,\ v_2(\alpha(p_i)) = 0$.*
2. *$\omega_F(x) = 1 \iff \forall i,\ v_2(\alpha(p_i)) = 1$ (in particular $\alpha(x) \equiv 2 \pmod 4$ with no prime divisor of odd rank).*
3. *$\omega_F(x) = 2 \iff$ either $v_{\max} \ge 2$ ($4 \mid \alpha(x)$), or $v_{\max} = 1$ with mixed prime parities ($\exists i, j$ with $v_i = 1$ and $v_j = 0$).*

*Proof.* By standard divisibility `[R: Wall 1960]`, $x \mid F_n \iff \alpha(x) \mid n$, so $\alpha(x) = \operatorname{lcm}_i \alpha(p_i^{e_i})$ and $\pi(x) = \operatorname{lcm}_i \pi(p_i^{e_i})$. Since every $p_i$ is odd and $\alpha(p_i^{e_i}) = p_i^{\max(0, e_i - s_{p_i})} \alpha(p_i)$ (`s_p = v_p(F_{\alpha(p)})`), $v_2(\alpha(p_i^{e_i})) = v_2(\alpha(p_i)) = v_i$. Write $M = \bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$; then $M^{\alpha(p_i^{e_i})} \equiv g_i I \pmod{p_i^{e_i}}$ with $g_i := F_{\alpha(p_i^{e_i})+1} \bmod p_i^{e_i}$, and Cassini's identity gives $g_i^2 \equiv (-1)^{\alpha(p_i^{e_i})} \pmod{p_i^{e_i}}$:
- If $v_i = 0$ ($\alpha(p_i^{e_i})$ odd), then $g_i^2 \equiv -1 \pmod{p_i^{e_i}}$, so $\operatorname{ord}_{p_i^{e_i}}(g_i) = 4$.
- If $v_i \ge 1$, write $\alpha(p_i^{e_i}) = 2k$. Then $p_i^{e_i} \mid F_{2k} = F_k L_k$. If $p_i \mid F_k$, then $\alpha(p_i) \mid k$, contradicting $v_2(k) = v_i - 1 < v_i$. Thus $p_i \nmid F_k$, forcing $p_i^{e_i} \mid L_k$. Since $F_{2k} \equiv 0 \pmod{p_i^{e_i}}$, we have $F_{2k-1} \equiv F_{2k+1} \equiv g_i$, so
  $$2 g_i \equiv F_{2k+1} + F_{2k-1} = L_{2k} = L_k^2 - 2(-1)^k \equiv -2(-1)^k \pmod{p_i^{e_i}}.$$
  Dividing by the unit $2 \bmod p_i^{e_i}$ gives **$g_i \equiv (-1)^{k+1} \pmod{p_i^{e_i}}$**: hence $\operatorname{ord}_{p_i^{e_i}}(g_i) = 1$ when $v_i = 1$ ($k$ odd) and $\operatorname{ord}_{p_i^{e_i}}(g_i) = 2$ when $v_i \ge 2$ ($k$ even).

Now let $r_i := \alpha(x)/\alpha(p_i^{e_i})$, so $v_2(r_i) = v_{\max} - v_i$, and $M^{\alpha(x)} \equiv g I \pmod x$ with $g \equiv g_i^{r_i} \pmod{p_i^{e_i}}$. By CRT, $\omega_F(x) = \operatorname{ord}_x(g) = \operatorname{lcm}_i \operatorname{ord}_{p_i^{e_i}}(g_i^{r_i})$:
- If $v_{\max} = 0$: every $v_i = 0$ and $r_i$ is odd, so every local order is $4 \implies \omega_F(x) = 4$.
- If $v_{\max} = 1$: primes with $v_i = 1$ give $g_i^{r_i} \equiv 1$ (order $1$), while primes with $v_i = 0$ have $v_2(r_i) = 1$ ($r_i \equiv 2 \pmod 4$) and thus $g_i^{r_i} \equiv -1$ (order $2$). Hence $\omega_F(x) = 1$ iff no prime has $v_i = 0$, and $\omega_F(x) = 2$ otherwise (e.g., $x = 55 = 5 \cdot 11$ has $\alpha(55) = 10$, $\pi(55) = 20$, $\omega_F(55) = 2$).
- If $v_{\max} \ge 2$: any prime attaining $v_j = v_{\max}$ has $r_j$ odd and $g_j \equiv -1$, yielding local order $2$; any prime with $v_i = 0$ has $4 \mid r_i \implies g_i^{r_i} \equiv 1$; any prime with $v_i \ge 1$ has local order dividing $2$. Hence $\omega_F(x) = 2$ identically. $\square$

### 1.2 Exact Mod-20 Prime Law & 2-Line Unconditional Odd-Rank Kill (`[P]`)

**Theorem 2 (Mod-20 Prime Partition & Unconditional Odd-Rank Kill, `[P]`):**
1. *For every odd prime $p$:*
   - *$v_2(\alpha(p)) = 0$ ($\omega_F(p) = 4$) $\implies p \equiv 1 \pmod 4$ (including $p = 5$);*
   - *$v_2(\alpha(p)) = 1$ ($\omega_F(p) = 1$) $\implies (\frac{5}{p}) = +1$ ($p \equiv \pm 1 \pmod 5$);*
   - *Consequently, $p \equiv 11, 19 \pmod{20} \implies \omega_F(p) = 1$; $p \equiv 3, 7 \pmod{20} \implies \omega_F(p) = 2$; $p \equiv 13, 17 \pmod{20} \implies \omega_F(p) = 4$; only $p \equiv 1, 9 \pmod{20}$ are mixed (Chebotarev density `1/3 : 1/3 : 1/3` `[R: Lagarias 1985]`).*
2. ***(2-Line Unconditional Odd-Rank Kill):*** *Every odd $x > 1$ with $2 \nmid \alpha(x)$ (equivalently $\omega_F(x) = 4$) satisfies $x \equiv 1 \pmod 4$, hence $3x + 1 \equiv 0 \pmod 4 \implies a(x) \ge 2 \implies T(x) \le (3x+1)/4 < x$. Therefore, **NO nontrivial `3x+1` cycle and NO divergent `3x+1` orbit can remain in $\{x : 2 \nmid \alpha(x)\}$** (every pure $\omega_F = 4$ orbit strictly decreases at every step).*
3. ***(General $3x+d$ Sharpness):*** *For any $3x + d$ with $d > 0$ and $d \equiv 1 \pmod 4$, $\omega_F(x) = 4 \implies T_{3x+d}(x) \le (3x+d)/4 < x$ whenever $x > d$. Thus any pure $\omega_F = 4$ cycle of $3x + d$ must be trapped strictly inside $x_t < d$ (impossible for $d = 1$, realized on `4/404` cycles for $d \in \{97, 101, 229, 281\}$ in Pillar 4).*

*Proof.*
- If $\alpha(p) = 2k + 1$, then $p \mid F_{2k+1} = F_k^2 + F_{k+1}^2$ with $\gcd(F_k, F_{k+1}) = 1$, so $-1$ is a square mod $p$, forcing $p \equiv 1 \pmod 4$.
- If $\alpha(p) = 2k$ with $k$ odd, then $p \mid L_k$ and $p \nmid F_k$ (from Theorem 1's proof). Reducing $L_k^2 - 5 F_k^2 = 4(-1)^k = -4$ modulo $p$ gives $5 F_k^2 \equiv 4 \pmod p$, so $(\frac{5}{p}) = +1$.
- For $p \equiv 11, 19 \pmod{20}$, $\alpha(p) \mid (p-1)$ gives $v_2(\alpha(p)) \le 1$, and $p \equiv 3 \pmod 4$ forbids $v_2 = 0$, forcing $v_2 = 1$. For $p \equiv 3, 7 \pmod{20}$, both $v_2 = 0$ and $v_2 = 1$ are forbidden, forcing $v_2 \ge 2$. For $p \equiv 13, 17 \pmod{20}$, $\alpha(p) \mid (p+1)$ gives $v_2(\alpha(p)) \le 1$ and $(\frac{5}{p}) = -1$ forbids $v_2 = 1$, forcing $v_2 = 0$.
- Finally, if $\omega_F(x) = 4$, every prime $p \mid x$ has $p \equiv 1 \pmod 4$, so $x \equiv 1 \pmod 4$; for $d \equiv 1 \pmod 4$, $3x + d \equiv 0 \pmod 4 \implies a \ge 2 \implies (3x+d)/2^a \le (3x+d)/4 < x$ for all $x > d$. $\square$

### 1.3 Exact $\omega_F = 1$ Mod-20 Automaton (`[P][C]`)

**Theorem 3 ($\omega_F = 1$ Transition Automaton on `3x+1`, `[P]`):**  
*If $x \ge 3$ and $T(x) = (3x+1)/2^{a(x)}$ BOTH satisfy $\omega_F = 1$, then $x, T(x) \in \{1, 9, 11, 19\} \pmod{20}$ (since every prime divisor is $\equiv \pm 1 \pmod 5$), and:*
1. *$x \not\equiv 11 \pmod{20}$ (`11 mod 20` has out-degree `0` because $a(x) = 1 \implies T(x) \equiv 2 \pmod 5$);*
2. *$x \equiv 1 \pmod 5 \implies 2 \mid a(x)$ ($a(x) \equiv 2 \pmod 4 \to 1 \pmod 5$, $a(x) \equiv 0 \pmod 4 \to 4 \pmod 5$);*
3. *$x \equiv 4 \pmod 5 \implies 2 \nmid a(x)$ ($a(x) \equiv 1 \pmod 4 \to 4 \pmod 5$, $a(x) \equiv 3 \pmod 4 \to 1 \pmod 5$);*
4. *In particular, $x \equiv 9 \pmod{20} \implies a(x) \ge 3$ (both $a \ge 2$ and $2 \nmid a$).*

*Proof.* Immediate from $2^{-1} \equiv 3 \pmod 5$: $3(1)+1 \equiv 4 \pmod 5$ maps under $3^a \bmod 5$ to $\{4, 2, 1, 3\}$ for $a \equiv 0, 1, 2, 3 \pmod 4$, landing in $\{1, 4\} \bmod 5$ iff $2 \mid a$; similarly $3(4)+1 \equiv 3 \pmod 5$ maps to $\{3, 4, 2, 1\}$, landing in $\{1, 4\} \bmod 5$ iff $2 \nmid a$. Since $x \equiv 11 \pmod{20}$ has $x \equiv 3 \pmod 4 \implies a = 1$ (odd) yet $x \equiv 1 \pmod 5$ requires even $a$, it exits $\omega_F = 1$ in one step. $\square$

**Non-Exclusion of $\omega_F = 1$ and $\omega_F = 2$ (`[P][C]`):** Unlike $\omega_F = 4$, the surviving mod-20 states $\{1, 9, 19\} \pmod{20}$ of $\omega_F = 1$ allow arbitrary upward runs $19 \xrightarrow{a=1} 19$ and balanced cycles in the mod-20 quotient (e.g., $19^k \xrightarrow{1} 9 \xrightarrow{5} 19$). Thus congruence locks alone do **not** kill $\omega_F = 1$, and Gate-0 produces a genuine primitive pure $\omega_F = 1$ cycle at `3x+119 {11, 19}` (where $119 \equiv 3 \pmod 4$ breaks the $a=1$ lock on $11 \pmod{20}$). Meanwhile $\omega_F = 2$ has asymptotic density `1` and survives freely (`4` pure cycles in `|d| <= 299`).

### 1.4 Exact Census & Correlation Forensics ($x < 200,000$, `[C]`)

From `p1_pisano_census.c` (`0` theorem errors, `0` direct matrix-Fibonacci errors, `0` odd-rank kill errors, `0` $\omega_F=1$ automaton errors across all `99,999` odd $x \in [3, 200000)$; `0` Wall–Sun–Sun primes `< 600,005`; `0` mod-20 prime law errors across `17,983` odd primes `< 200,000`):

| Class | Odd Primes `< 200k` (`N=17,983`) | All Odd `x in [3, 200k)` (`N=99,999`) | `1 mod 4` Share | `3x+1` Retention | Longest `3x+1` Chain (`x0 < 200k`) | Longest `3x-1` Chain | Longest `5x+1` Chain |
|---|---:|---:|---:|---:|---|---|---|
| $\omega_F = 1$ | `5,975` (`33.23%`) | `9,204` (`9.204%`) | `38.01%` | `17.05%` (`1,569/9,203`) | `7` nodes (`x0=89,599`, all `19 mod 20`) | `8` (`138,239`) | `4` (`8,591`) |
| $\omega_F = 2$ | `5,990` (`33.31%`) | `79,293` (`79.294%`) | `44.14%` | `68.30%` (`54,158/79,289`) | `31` nodes (`x0=162,171`) | `23` (`120,547`) | `57` (`181,445`) |
| $\omega_F = 4$ | `6,018` (`33.47%`) | `11,502` (`11.502%`) | **`100.00%`** | `17.35%` (`1,995/11,499`) | `6` nodes (`x0=132,301`, strictly $\downarrow$) | `5` (`577`, $\uparrow$) | `2` (`5 -> 13`) |

Mod-20 prime counts `< 200,000`: `p == 1 mod 20` splits `741 : 750 : 742` (`1/3 : 1/3 : 1/3`); `p == 9 mod 20` splits `731 : 737 : 758` (`1/3 : 1/3 : 1/3`); all other coprime classes are `100%` pure (`3, 7`: `4,503` in $\omega_F=2$; `11, 19`: `4,503` in $\omega_F=1$; `13, 17`: `4,517` in $\omega_F=4$; `p=5`: $\omega_F=4$). On `3x+1`, the `1,569` staying $\omega_F = 1$ transitions distribute across $x \bmod 20$ as `r=1: 385`, `r=9: 256`, **`r=11: 0`**, `r=19: 928`.

**Bulk Orbit Lag-1 & Lag-2 Correlations (`x in [3, 200000)`, `[C]`):**

| Feature | `3x+1` Raw (`N1=99,991`) lag-1 / lag-2 $z$ | `3x+1` Sieved $\le 13$ (`N1=19,780`) lag-1 / lag-2 $z$ | `3x-1` Raw (`N1=99,990`) lag-1 / lag-2 $z$ | `5x+1` Raw (`N1=99,995`) lag-1 / lag-2 $z$ |
|---|---:|---:|---:|---:|
| $\alpha/\pi$ | `+7.73` / `+10.32` | `-0.50` / `+3.87` | `+7.90` / `+9.04` | `+12.12` / `-1.86` |
| $\alpha/x$ | `-3.28` / `-2.39` | `-1.35` / `-0.13` | `+2.41` / `+11.45` | `-3.26` / `+8.89` |
| $\pi/x$ | `+1.05` / `+2.63` | `+1.11` / `-0.62` | `-2.33` / `+11.99` | `-8.76` / `+5.28` |
| $v_2(\alpha)$ | `-6.37` / `+12.16` | `-0.37` / `+3.03` | `-6.67` / `+1.79` | `-13.33` / `+12.64` |
| $v_2(\pi)$ | `-7.08` / `+12.13` | `-2.32` / `+4.66` | `-5.08` / `+4.68` | `-12.68` / `+11.92` |
| $\omega_F$ | `+2.70` / `+6.78` | `+3.34` / `+1.81` | `-0.26` / `+1.31` | `+7.46` / `-5.55` |

Just as in Continent 260, bulk lag-1 correlations in $\alpha/\pi$, $\alpha/x$, and $v_2(\alpha)$ are driven primarily by small-prime coprimality ($\gcd(x_t, x_{t+1}) = 1$, collapsing `|z|` from `6.37–7.73` down to `0.37–1.35` upon sieving $3 \cdots 13$), while sieving exposes genuine prime-to-prime $v_2$ coupling!

### 1.5 Prime-to-Prime Forensics & Exact Inert-Prime Identity (Crosswalk with C260, `[P][C]`)

**Theorem 4 (Exact Inert-Prime $v_2(\pi)$ Identity & Quadratic-Field Switch Laws, `[P]`):**
1. *For EVERY inert prime $p \equiv \pm 2 \pmod 5$, let $\phi \in \mathbb{F}_{p^2}^\times$ be a root of $X^2 - X - 1$. Frobenius sends $\phi \mapsto \bar\phi = -\phi^{-1}$, so $\phi^{p+1} = \phi\bar\phi = -1 \neq 1$. Therefore $\pi(p) = \operatorname{ord}_{\mathbb{F}_{p^2}^\times}(\phi)$ divides $2(p+1)$ but not $p+1$, forcing the **exact zero-variance identity**:*
   $$v_2(\pi(p)) = v_2(p+1) + 1 \qquad (\forall\ \text{inert prime } p \equiv \pm 2 \pmod 5).$$
2. *On `3x+1`, prime-to-prime transitions $p \to q = T(p)$ with $p \equiv 1 \pmod 8$ ($a = 2$, $4(q-1) = 3(p-1)$, $v_2(q-1) = v_2(p-1) - 2$) split into:*
   - **`split -> split`** ($p \equiv 1 \pmod 5 \implies q \equiv 1 \pmod 5$): both $v_2(\pi(p)) \le v_2(p-1)$ and $v_2(\pi(q)) \le v_2(p-1) - 2$ share the deterministic cap shift `-2`, driving strong **positive** correlation.
   - **`split -> inert`** ($p \equiv 4 \pmod 5 \implies q \equiv 2 \pmod 5$): when $v_2(p-1) \ge 4$ (large $v_2(\alpha(p))$), $q \equiv 1 \pmod 4 \implies q \equiv 17 \pmod{20} \implies v_2(\alpha(q)) = 0, v_2(\pi(q)) = 2$; when $v_2(p-1) = 3$ (small $v_2(\alpha(p))$), $q \equiv 3 \pmod 4 \implies v_2(\alpha(q)) = v_2(q+1) \ge 2, v_2(\pi(q)) \ge 3$ — an exact **negative** correlation switch!
3. *On `3x-1`, prime-to-prime transitions with $p \equiv 7 \pmod 8$ and $p \equiv 3 \pmod 5$ (`a = 2`, $q = (3p-1)/4 \equiv 2 \pmod 5$, `inert -> inert`) obey $4(q+1) = 3(p+1) \implies v_2(q+1) = v_2(p+1) - 2$, hence by Part 1:*
   $$v_2(\pi(q)) = v_2(\pi(p)) - 2 \qquad \textbf{IDENTICALLY (`100%` exact, } r = +1.0000\textbf{)}!$$

**Certification (`p1_pisano_census.c`, all prime-to-prime pairs $p < 200,000$, `[C]`):**

| Map | Stratum $(p \bmod 8,\ (\frac{5}{p}) \to (\frac{5}{q}))$ | $N$ | $v_2(\alpha)$ $r$ ($z$) | Mean $v_2(\alpha)$ | $v_2(\pi)$ $r$ ($z$) | Mean $v_2(\pi)$ | Mechanism |
|---|---|---:|---:|---:|---:|---:|---|
| `3x+1` | All prime $\to$ prime | `4,509` | `-0.0712` (`-4.78`) | — | `-0.1189` (`-7.99`) | — | Mix of `a=1,2` switches |
| **`3x+1`** | **`p=1 mod 8`, `split -> split`** | `359` | **`+0.5570` (`+10.55`)** | `2.28 -> 1.17` | **`+0.7273` (`+13.78`)** | `3.30 -> 1.68` | $4(q-1) = 3(p-1)$ cap shift (`46.2%` exact $-2$ on $v_2(\pi)$) |
| **`3x+1`** | **`p=1 mod 8`, `split -> inert`** | `359` | **`-0.4462` (`-8.45`)** | `2.06 -> 1.57` | **`-0.3605` (`-6.83`)** | `3.07 -> 3.06` | Exact $(p-1)\leftrightarrow(q+1)$ sign-flip switch |
| `3x+1` | `p=5 mod 8`, `split -> split` | `451` | `-0.0480` (`-1.02`) | `0.51 -> 1.20` | `+0.0625` (`+1.33`) | `1.49 -> 1.72` | Uncoupled $a \ge 3$: pure noise |
| `3x+1` | `p=5 mod 8`, `split -> inert` | `436` | `+0.0228` (`+0.48`) | `0.49 -> 1.64` | `-0.0268` (`-0.56`) | `1.51 -> 3.11` | Uncoupled $a \ge 3$: pure noise |
| **`3x-1`** | **`p=1 mod 8`, `split -> split`** | `344` | **`+0.7064` (`+13.10`)** | `2.15 -> 1.29` | **`+0.6980` (`+12.95`)** | `3.14 -> 2.33` | $2(q-1) = 3(p-1)$ (`a=1` shift) |
| **`3x-1`** | **`p=7 mod 8`, `inert -> inert`** | `378` | **`+0.9806` (`+19.06`)** | `3.95 -> 1.44` | **`+1.0000` (`+19.44`)** | `4.95 -> 2.95` | **Theorem 4.3: `378/378` exact $v_2(\pi(q))=v_2(\pi(p))-2$!** |
| **`5x+1`** | **`p=1 mod 8`, `split -> inert`** | `331` | **`-0.3955` (`-7.20`)** | `2.14 -> 3.06` | **`-0.4067` (`-7.40`)** | `3.13 -> 4.06` | $a=1$ mod-16 $(p-1)\leftrightarrow(q+1)$ switch |
| **`5x+1`** | **`p=7 mod 8`, `inert -> split`** | `366` | `-0.1185` (`-2.27`) | `3.97 -> 1.16` | **`-0.4231` (`-8.09`)** | `4.97 -> 1.66` | $4(q+1) = 5(p+1)$ inert-to-split switch |

*(Note: All strata with $p \equiv 3, 7 \pmod 8$ split or $p \equiv 1, 5 \pmod 8$ inert have zero source variance in $v_2(\alpha(p))$ and $v_2(\pi(p))$ by Theorems 2 and 4.1, e.g., `3x+1` `p=7 mod 8, split -> split` locks `v2(a): 1.00 -> 1.00` identically across all `350` pairs!)*

---

## Pillar 2 — Exhaustive Pseudoprime Census Under Collatz ($x \le 10^7$)

### 2.1 Exact OEIS-Verified Counts & Mod-4 Polarization (`[P][C]`)

From `p2_pseudoprimes.c` (exhaustive odd composite scan over $[9, 10^7)$, `< 2.2s`):

| Pseudoprime Family (OEIS) | `< 10^4` | `< 10^5` | `< 10^6` | **`< 10^7`** | `1 mod 4` Share | `3 mod 4` Share | `3 | x` Count | First 6 Members |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| **`Carmichael`** (A055553) | `7` | `16` | `43` | **`105`** | **`96.19%`** | `3.81%` | `3` | `561, 1105, 1729, 2465, 2821, 6601` |
| **`PSP(2)`** (A001567, odd) | `22` | `78` | `245` | **`750`** | **`86.00%`** | `14.00%` | `65` | `341, 561, 645, 1105, 1387, 1729` |
| **`SPSP(2)`** (A001262) | `5` | `16` | `46` | **`162`** | **`74.69%`** | `25.31%` | **`0`** | `2047, 3277, 4033, 4681, 8321, 15841` |
| **`PSP(3)`** (A005935, odd) | `22` | `76` | `243` | **`749`** | **`69.83%`** | `30.17%` | `0` | `91, 121, 671, 703, 949, 1105` |
| **`SPSP(3)`** (A020229, odd) | `6` | `23` | `73` | **`207`** | **`61.35%`** | `38.65%` | `0` | `121, 703, 1891, 3281, 8401, 8911` |
| **`FibPSP`** (A081264, $\gcd(x,10)=1$) | `9` | `50` | `155` | **`511`** | **`54.40%`** | `45.60%` | `12` | `323, 377, 1891, 3827, 4181, 5777` |

- **Intersections `< 10^7` (`[C]`):** `PSP(2) ∩ PSP(3) = 187`, `SPSP(2) ∩ SPSP(3) = 7`, `PSP(2) ∩ FibPSP = 50`, `SPSP(2) ∩ FibPSP = 9`, **`SPSP(2) ∩ SPSP(3) ∩ FibPSP = 0`**.
- **Mirror-Symmetric `FibPSP` Polarization (`[C]`):** Stratifying the `511` `FibPSP` `< 10^7` by $(\frac{5}{x})$ reveals why its bulk `1 mod 4` bias (`54.40%`) looks weak compared to Carmichael (`96.19%` here; `97.61%` to $10^{10}$ in C248):
  - **Split `FibPSP`** ($x \equiv \pm 1 \pmod 5$, $N = 319$, index $x - 1$): **`70.53%`** $1 \bmod 4$ (`225` vs `94`);
  - **Inert `FibPSP`** ($x \equiv \pm 2 \pmod 5$, $N = 192$, index $x + 1$): **`72.40%`** $3 \bmod 4$ (`139` vs `53`)!
  Because $x \mid F_{x - (\frac{5}{x})}$ favors $4 \mid (x-1)$ on split $x$ and $4 \mid (x+1)$ on inert $x$, the two halves cancel nearly symmetrically!

**Theorem 5 (Semiprime `3p` Exclusion for `SPSP(2)`, `[P]`):**  
*No semiprime $x = 3p$ ($p$ odd prime) is a base-2 strong pseudoprime (`SPSP(2)`). More generally, if $3 \mid x$ and $x \in \mathrm{SPSP}(2)$, then $2^d \equiv -1 \pmod x$ (where $d$ is the odd part of $x - 1$), forcing $v_2(\operatorname{ord}_p(2)) = 1$ (hence $p \equiv 1, 3 \pmod 8$) for every prime $p \mid x$.*

*Proof.* Since $d$ is odd, $2^d \equiv -1 \pmod 3$ and $2^{2^r d} \equiv +1 \pmod 3$ for every $r \ge 1$. Thus neither $2^d \equiv 1 \pmod x$ nor $2^{2^r d} \equiv -1 \pmod x$ ($r \ge 1$) can hold when $3 \mid x$, leaving only $2^d \equiv -1 \pmod x$. For every prime $p \mid x$, this forces $\operatorname{ord}_p(2) = 2m$ with $m$ odd and $m \mid d \mid (x-1)$. If $x = 3p$ ($p > 3$), then $m \mid (p-1)$ and $m \mid (3p-1)$, so $m \mid \gcd(p-1, 3p-1) \mid 2$, forcing $m = 1 \implies p \mid (2^2 - 1) = 3$, contradiction (and $x = 9$ has $d = 1$, $2^1 \not\equiv -1 \pmod 9$). $\square$

*(This immediately explains why `SPSP(2)` has **`0 / 162`** multiples of `3` below $10^7$, vs `65 / 750` for `PSP(2)`!)*

### 2.2 All Exact Intra-Class Transitions ($x < 10^7$, Unbounded Output $T(x)$ Checked Exactly, `[C]`)

Across all `5` pseudoprime classes and all `4` maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`), **ZERO chains of length $\ge 2$ steps ($\ge 3$ nodes)** exist anywhere below $10^7$! Complete catalog of every single intra-class edge ($x < 10^7$, exact 128-bit verification of $T(x)$):

| Map | Class | Edge $x \to y = T(x)$ | $a$ | Prime Factorizations | $\gcd(x-1, y-1)$ |
|---|---|---|---:|---|---:|
| `3x+1` | `PSP(2)` | `4,369 -> 3,277` | `2` | `17·257 -> 29·113` (`3277 ∈ SPSP(2)`) | `1,092` |
| `3x+1` | **`PSP(2) & PSP(3)`** | **`2,649,361 -> 1,987,021`** | `2` | **`11·13·97·191 -> 997·1993`** | `662,340` |
| `3x+1` | `PSP(3)` | **`121 -> 91`** | `2` | **`11² -> 7·13`** (`121 ∈ SPSP(3)`) | `30` |
| `3x+1` | `FibPSP` | `118,441 -> 88,831` | `2` | `83·1427 -> 211·421` | `29,610` |
| `3x+1` | `FibPSP` | `4,250,681 -> 3,188,011` | `2` | `67·63443 -> 919·3469` | `1,062,670` |
| `3x+1` | `SPSP(2)`, `SPSP(3)` | *(none: `0` edges)* | — | — | — |
| `3x-1` | **`SPSP(2)` & `PSP(2)`** | **`1,397,419 -> 2,047`** | `11` | **`67·20857 -> 23·89`** (`x-1 = 683(y-1)`!) | `2,046` |
| `3x-1` | `PSP(2)` | `1,830,985 -> 2,746,477` | `1` | `5·13·17·1657 -> 829·3313` | `915,492` |
| `3x-1` | `FibPSP` | `34,561 -> 51,841` | `1` | `17·19·107 -> 47·1103` | `17,280` |
| `3x-1` | `FibPSP` | `302,101 -> 453,151` | `1` | `317·953 -> 151·3001` | `151,050` |
| `3x-1` | `FibPSP` | `3,289,301 -> 4,933,951` | `1` | `1481·2221 -> 11·101·4441` | `1,644,650` |
| `3x+5` | `PSP(2)` | `348,161 -> 130,561` | `3` | `11·31·1021 -> 137·953` | `43,520` |
| `3x+5` | `PSP(2)` | `1,896,961 -> 711,361` | `3` | `11·331·521 -> 7·151·673` | `237,120` |
| `5x+1` | `PSP(3)` | `4,961 -> 12,403` | `1` | `11²·41 -> 79·157` | `2` |

**Algebraic Concentration Mechanism (`[P][C]`):** `100%` (`6/6` counting multiplicity) of `3x+1` intra-class pseudoprime transitions occur at **`a = 2`** because $4(y-1) = 3(x-1)$ preserves the entire smooth odd core $k = (x-1)/4 = (y-1)/3$ (notice `1987021 = 997·1993` and `88831 = 211·421` are both $p(2p-1)$ Chernick-type semiprimes!). Symmetrically, `3/3` `FibPSP` edges on `3x-1` occur at **`a = 1`** ($2(y-1) = 3(x-1)$), and the unique `SPSP(2)` edge (`3x-1: 1397419 -> 2047`, $a = 11$) satisfies $3(x-1) = 2049(y-1) \implies x-1 = 683(y-1)$ because $y = 2^{11}-1$!

### 2.3 Famous Collatz Glide Records: Full Pseudoprime Orbit Audit (`[C]`)

Every odd step along the complete trajectories to `1` (exact 128-bit arithmetic, zero peak truncation):

| Start $x_0$ | Odd Steps | Peak Odd Value | Pseudoprime Hits Along Orbit (`odd-step: x [classes]`) |
|---|---:|---:|---|
| **`27`** | `41` | `3,077` | **`3` hits:** step `7: 121 [PSP3, SPSP3]`, step `8: 91 [PSP3]` *(executes the `121->91` `PSP(3)` edge!)*, step `20: 377 [FibPSP]` |
| **`703`** | `62` | `83,501` | **`1` hit:** step `0: 703 [PSP3, SPSP3]` |
| **`9,663`** | `66` | `9,038,141` | **`0` hits** |
| **`77,031`** | `129` | `7,311,005` | **`2` hits:** step `102: 3,827 [FibPSP]`, step `119: 7,381 [PSP3]` |
| **`63,728,127`** | `357` | `322,205,345,153` | **`1` hit:** step `312: 88,573 [PSP3, SPSP3]` |

---

## Pillar 3 — Exact Rank-Bounded Finite Exclusion $F_{48}$, Entry-Point Floor, & Fibonacci-to-Collatz Blowup

### 3.1 Exact $F_{48}$ Enumeration & Zero-Cycle Certification (`[C]`)

Define $F_M := \{x \text{ odd} \ge 1 : \alpha(x) \le M\} = \bigcup_{m=1}^M \{d \text{ odd} : d \mid F_m\}$. Exact prime factorization of $F_1, \dots, F_{48}$ (`F_48 = 4,807,526,976`, `p3_fm_and_blowup.py`) yields:

| $M$ | `4` | `8` | `12` | `16` | `20` | `24` | `30` | `36` | `40` | `44` | **`48`** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $|F_M|$ | `2` | `6` | `11` | `20` | `37` | `49` | `83` | `129` | `188` | `229` | **`279`** |
| $\max(F_M)$ | `3` | `21` | `89` | `987` | `6,765` | `28,657` | `514,229` | `9,227,465` | `102,334,155` | `701,408,733` | **`2,971,215,073`** ($= F_{47}$) |

**Induced Functional Subgraph Certification on $F_{48}$ (`278` nontrivial odd elements, `[C]`):**
- **`3x+1`:** `45` total edges (`40` nontrivial $x, y > 1$), **ZERO nontrivial cycles** (unique cycle is `{1}`). Exact longest nontrivial chain inside $F_{48} \setminus \{1\}$ has **`8` nodes (`7` steps)**:
  $$33 \to 25 \to 19 \to 29 \to 11 \to 17 \to 13 \to 5 \quad (\to 1 \text{ gives } 9 \text{ nodes}),$$
  with Fibonacci ranks `[20, 25, 18, 14, 10, 9, 7, 5]` (strictly decreasing after step 1!).
- **Gate-0 Controls inside $F_{48}$:**
  - `3x-1` (`42` nontrivial edges): **`{5, 7}`** ($K=2$, $\max\alpha = 8$, ranks `[5, 8]`)!
  - `3x+5` (`40` nontrivial edges): **`{5}`** ($\alpha = 5$) and **`{23, 37, 29}`** ($K=3$, $\max\alpha = 24$, ranks `[24, 19, 14]`)! *(Note: `3x+5` also has `{19, 31, 49}` with $\alpha(49) = 56 > 48$.)*
  - `5x+1` (`29` nontrivial edges): **`{1, 3}`** ($K=2$, $\max\alpha = 4$, ranks `[1, 4]`) and **`{17, 43, 27}`** ($K=3$, $\max\alpha = 44$, ranks `[9, 44, 36]`)!

### 3.2 Exact Fibonacci-Entry-Point Floor (`[P][C]`)

**Theorem 6 (Sharp Fibonacci-Entry-Point Floor, `[P]`):**  
*For every integer $x \ge 2$,*
$$\alpha(x) \ge \left\lceil \log_\varphi\!\left(\sqrt 5 \left(x - \tfrac{1}{2}\right)\right) \right\rceil, \qquad \varphi = \frac{1+\sqrt 5}{2},$$
*with **equality if and only if $x = F_m$** ($m \ge 3$). Conversely, the naive floor $\lceil \log_\varphi(\sqrt 5 \, x) \rceil$ is FALSE at every odd-index Fibonacci number $x = F_{2k+1}$ ($k \ge 1$), overshooting $\alpha(F_{2k+1}) = 2k+1$ by $+1$.*

*Proof.* By Binet's formula, $\sqrt 5 \, F_n = \varphi^n - (-\varphi)^{-n}$. For odd $n = 2k+1 \ge 3$, $\sqrt 5 \, F_n = \varphi^n + \varphi^{-n} > \varphi^n$, so $\log_\varphi(\sqrt 5 \, F_n) > n$ and naive $\lceil \log_\varphi(\sqrt 5 \, F_n) \rceil = n + 1 > \alpha(F_n)$. With the $-\frac{1}{2}$ shift: for every $n \ge 3$, $|(-\varphi)^{-n}| \le \varphi^{-3} < 0.24 < \frac{\sqrt 5}{2} \approx 1.118$ and $\varphi^n - \varphi^{n-1} = \varphi^{n-2} \ge \varphi > \frac{\sqrt 5}{2} + \varphi^{-3}$, hence
$$\varphi^{n-1} < \sqrt 5\!\left(F_n - \tfrac{1}{2}\right) < \varphi^n < \sqrt 5\!\left(F_n + \tfrac{1}{2}\right).$$
Since $x \mid F_{\alpha(x)}$ implies $x \le F_{\alpha(x)}$, we get $\sqrt 5(x - \frac{1}{2}) \le \sqrt 5(F_{\alpha(x)} - \frac{1}{2}) < \varphi^{\alpha(x)}$, proving the lower bound. If $x \neq F_{\alpha(x)}$, then $x \mid F_{\alpha(x)}$ forces $x \le F_{\alpha(x)}/2 < F_{\alpha(x)-1}$ (for $\alpha(x) \ge 5$; directly checked for $\alpha \le 4$), so $\sqrt 5(x - \frac{1}{2}) < \varphi^{\alpha(x)-1}$ and the inequality is strict. $\square$

*(Verified with **`0` violations, `0` non-Fibonacci equalities, and `0` Fibonacci misses** across all `278` nontrivial $x \in F_{48}$; crosswalk with C240 Zeckendorf minimal-length words $x = F_m$.)*

### 3.3 Exponential Fibonacci-to-Collatz Blowup (`m <= 60`, `[C]`)

Selected rows from the complete `38`-element table of odd $F_m$ ($4 \le m \le 59$, $3 \nmid m$, `p3_fm_and_blowup.py`):

| $m$ | $F_m$ | $a$ | $T(F_m)$ | $\alpha(T(F_m))$ | $\omega_F$ | Blowup $\alpha(T)/m$ | $\log\alpha / \log T$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `4` | `3` | `1` | `5` | `5` | `4` | `1.25` | `1.0000` |
| `10` | `55` | `1` | `83` | `84` | `2` | `8.40` | `1.0027` |
| `19` | `4,181` | `8` | `49` | `56` | `2` | `2.95` | `1.0343` |
| `28` | `317,811` | `1` | `476,717` | `59,770` | `2` | `2,134.64` | `0.8412` |
| `38` | `39,088,169` | `2` | `29,316,127` | `29,316,128` | `2` | `7.71 \times 10^5` | `1.0000` |
| `44` | `701,408,733` | `3` | `263,028,275` | `131,738,400` | `2` | `2.99 \times 10^6` | `0.9643` |
| `52` | `32,951,280,099` | `1` | `49,426,920,149` | `4,021,316,940` | `2` | `7.73 \times 10^7` | `0.8981` |
| `56` | `225,851,433,717` | `5` | `21,173,571,911` (prime) | `21,173,571,910` | `1` | `3.78 \times 10^8` | `1.0000` |
| **`58`** | **`591,286,729,879`** | `1` | **`886,930,094,819`** (prime) | **`886,930,094,818`** | `1` | **`1.53 \times 10^{10}`** | **`1.0000`** |
| `59` | `956,722,026,041` | `2` | `717,541,519,531` (prime) | `717,541,519,530` | `1` | `1.22 \times 10^{10}` | `1.0000` |

A single Collatz step instantly annihilates minimal logarithmic rank ($\alpha(F_m) = m$) and blasts it into generic exponential rank ($\operatorname{median}\log\alpha/\log T = 0.9264$ on `3x+1`, `0.8811` on `3x-1`, `0.8771` on `5x+1`), confirming that $F_M$ is dynamically repelling with exponential escape speed.

---

## Pillar 4 — Complete `404`-Cycle Audit (`5,943` Nodes + `3` `5x+1` Cycles, `[C]`)

From `p4_404_cycles_audit.c` (exact recovery of all **404** nontrivial primitive positive $3x \pm d$ cycles for odd $1 \le |d| \le 299$, $3 \nmid d$, totaling **5,943** nodes, max node `2,277,097`):

### 4.1 Pure Confinement Census Across `404` Cycles & `5x+1`

| Confinement Class | `404` Cycles | Share | Exact Primitive Cycle Witnesses |
|---|---:|---:|---|
| **Pure $\omega_F = 1$** | **`1`** | `0.25%` | `d=+119`: `{11, 19}` ($\max\alpha = 18$; simultaneously pure split) |
| **Pure $\omega_F = 2$** | **`4`** | `0.99%` | `d=-31`: `{95, 127, 175, 247, 355, 517}`; `d=-139 (K=7)`; `d=+247`: `{7, 67}`; `d=+269 (K=5)` |
| **Pure $\omega_F = 4$** ($2 \nmid \alpha$) | **`4`** | `0.99%` | `d=+97`: `{13, 17, 37}`; `d=+101`: `{37, 53, 65}`; `d=+229`: `{53, 97, 65}`; `d=+281`: `{25, 89, 137, 173}` (**all `4/4` have $d \equiv 1 \pmod 4$ and $\max(x_t) < d$**, confirming Theorem 2.3!) |
| **Pure $F_{48}$** | **`25`** | `6.19%` | `d=-1 {5, 7}` ($F_8$), `d=+5 {23, 37, 29}` ($F_{24}$), `d=+7 {5, 11}` ($F_{10}$), `d=+19 {5, 17, 35, 31, 7}` ($F_{40}$), `d=+47 (K=7)` ($F_{44}$), … |
| **Pure split** $(\frac{5}{x})=+1$ | **`9`** | `2.23%` | `d=+5 {19, 31, 49}`, `d=+101 {19, 79, 169}`, `d=-115 (K=5)`, `d=+119 {11, 19}`, `d=-139 (K=7)`, … |
| **Pure inert** $(\frac{5}{x})=-1$ | **`4`** | `0.99%` | `d=+35 {13, 37, 73, 127}`, `d=+97 {13, 17, 37}`, `d=+143 (K=7)`, `d=+247 {7, 67}` |

**`5x+1` Cycles Audit (`3` cycles):**
- `{1, 3}`: $\alpha = (1, 4)$, $\omega_F = (1, 2)$, pure $F_4$.
- `{13, 33, 83}`: $\alpha = (7, 20, 84)$, $\omega_F = (4, 2, 2)$, **pure inert** $(\frac{5}{x}) = -1$.
- `{17, 43, 27}`: $\alpha = (9, 44, 36)$, $\omega_F = (4, 2, 2)$, **pure inert** $(\frac{5}{x}) = -1$ and **pure $F_{44} \subset F_{48}$**.

### 4.2 Exact Pseudoprime Hits & Primitivity-Matched Node Baselines (`[C]`)

- **Pseudoprime node hits across `5,943` nodes:** `PSP(2) = 38`, `SPSP(2) = 4` (`4033` on `d=-139` & `d=+233`; `4681` on `d=+233` & `d=+269`), `PSP(3) = 71` (incl. `3x-1` $K=7$ hitting `91`), `SPSP(3) = 31` (incl. `703` on `d=+107, +151, +197, -217`, and `1891 ∈ SPSP(3) ∩ FibPSP` on `d=+133`), `FibPSP = 35` (`323, 377, 1891, 3827, 5777, 6601, 15251, 23407, 30889`), `Carmichael = 9` (`1105, 1729, 2465, 2821, 6601, 10585`). Notably, `d=+233` ($233 \mid 2^{13}-3^8$) spawns a family of distinct $K=8$ cycles whose nodes hit `4033 [SPSP2]`, `4681 [SPSP2]`, `7957 [PSP2]`, `3367 [PSP3]`, and `2465 [Carmichael]` across five separate cycles.
- **Node-level $\omega_F$ & $\alpha(x)/x$ vs Baselines (`N = 5,914` nontrivial nodes, `20x` size-matched resampling):**

| Metric | `404` Cycles | Size-Matched `gcd(m, 6)=1` | **Primitivity-Matched `gcd(m, 6|d|)=1`** |
|---|---:|---:|---:|
| $\omega_F = 1$ | `20.375%` | `19.253%` (`+1.12%` gap) | **`20.565%`** (`-0.19%`, unmasked!) |
| $\omega_F = 2$ | `54.549%` | `56.133%` (`-1.58%` gap) | **`54.380%`** (`+0.17%`, unmasked!) |
| $\omega_F = 4$ | `25.076%` | `24.614%` (`+0.46%` gap) | **`25.055%`** (`+0.02%`, unmasked!) |
| $\mathbb{E}[\alpha(x)/x]$ | `0.49689` | `0.49112` | **`0.49646`** (matches to `0.0004`!) |
| $\mathbb{E}[\pi(x)/x]$ | `1.06585` | `1.05891` | **`1.06025`** |

Just as in Continent 263, `100%` of the apparent excess in $\omega_F \in \{1, 4\}$ and $\alpha(x)/x$ on the `404` cycles is explained by cycle primitivity $\gcd(x_t, 6|d|) = 1$.

---

## Pillar 5 — Honest Barrier & Global Synthesis (`[P][C][H]`)

| Mechanism / Target | Status | Scope & Exact Reason |
|---|---|---|
| Pure odd-rank $\omega_F(x_t) = 4$ ($2 \nmid \alpha(x_t)$) | **UNCONDITIONALLY KILLED (`[P]`)** | Theorem 2: forces $x_t \equiv 1 \pmod 4 \implies a_t \ge 2 \implies T(x_t) < x_t$; zero cycles & zero divergent orbits on `3x+1` (sharply verified by `4/404` `3x+d` cycles with $\max(x_t) < d$). |
| Rank-bounded $F_{48}$ ($\alpha(x_t) \le 48$) | **EXACTLY EXCLUDED (`[C]`)** | `278` nontrivial odd elements up to $2.97 \times 10^9$; zero nontrivial `3x+1` cycles (Gate-0 controls hit cycles in $F_4, F_8, F_{24}, F_{44}$). |
| $\omega_F = 1$ at $11 \pmod{20}$ / parity-locked $a_t$ | **LOCAL AUTOMATON LOCK (`[P]`)** | Theorem 3 kills $11 \pmod{20}$ and locks $a_t \bmod 2$ to $x_t \bmod 5$, but `{1, 9, 19} \pmod{20}` remains open to cycles/orbits (Gate-0 `d=+119 {11, 19}`). |
| Prime-to-prime $v_2(\alpha), v_2(\pi)$ shifts | **EXACT ALGEBRAIC LAWS (`[P][C]`)** | Theorem 4 explains `+13.78\sigma`, `-8.45\sigma`, and `3x-1` `+19.44\sigma` (`r=+1.0000`), but holds only on prime-to-prime $a \in \{1, 2\}$ edges, vanishing on bulk composites. |
| Pure pseudoprime confinement (`PSP`, `SPSP`, `FibPSP`) | **SPARSE / NO SHORT CHAINS (`[C][H]`)** | Zero length-`2` chains `< 10^7` (extreme rarity + `a=2` smoothness lock), but no finite-modulus obstruction prevents isolated cycle hits (`404` cycles hit all 6 classes). |
| Bulk cycles & divergent orbits via $\pi(x_t), \alpha(x_t), \omega_F \in \{1, 2\}$ | **BLOCKED BY HAAR COPRIME-MIXING WALL (`[H]`)** | $\omega_F = 2$ has asymptotic density `1` and survives freely; consecutive moduli are coprime ($\gcd(x_t, x_{t+1}) = 1$), decoupling $(\mathbb{Z}/x_t\mathbb{Z})^\times$ and $\mathbb{F}_{p^2}^\times$ periods beyond small-prime coprimality and `a=1,2` $2$-adic shifts; primitivity-matched cycle nodes are indistinguishable from generic integers. |

**Bottom Line (`Test 294`):** Fibonacci-modular invariants cleanly separate exact global kills (`\omega_F = 4`, $F_{48}$) and sharp quadratic-field prime-to-prime laws (`\phi^{p+1}=-1`) from the universal coprime Haar-mixing wall governing bulk $\pi(x_t)$, $\alpha(x_t)$, and $\omega_F \in \{1, 2\}$ dynamics. No Lean formalization is warranted (fast-kill complete, `0` LOC Lean).

---

## Part II — Continent 268 (Test 295): Bernoulli Numbers $B_{2k}$, Irregular Primes, Kummer Index $i(p)$, Wolstenholme-Prime Kummer Automata, & von Staudt–Clausen Denominator Poles $D_{x_t\pm 1}$

# Wave 150B-B — Continent 268 (Test 295): Bernoulli Numbers `B_{2k}`, Irregular Primes, Kummer Index `i(p)`, & von Staudt–Clausen Denominator Poles `D_{x_t ± 1}` Along Collatz Orbits

**Date:** 2026-12-18  
**Target:** `Collatz.Conjecture` (`Collatz/Statement.lean`, frozen SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`)  
**Scope:** Cyclotomic and Bernoulli-number arithmetic along odd Syracuse orbits `T(x) = (3x + 1)/2^{a(x)}` (`a(x) = v_2(3x + 1)`): (1) universal unconditional von Staudt–Clausen denominator-pole exclusion theorems for `D_{x_t - 1}` (`\forall p \ge 5`), the `D_{x_t + 1}` pole dichotomy (`p \equiv 1 \bmod 4` unconditional kill vs `p \equiv 3 \bmod 4` exact arithmetic-progression language `\mathcal{A}_p = \{1 + k d_p\}` with exact `R_{\max}(p)` block-contraction kill), and minimal/smooth denominator confinement (`D_{x \pm 1} = 6` and `D_{x \pm 1} \mid 30, 42, 210`); (2) exact `62`-bit Montgomery NTT irregular-prime census across all `1,228` odd primes `3 \le p < 10,000` (independently cross-checked against exact rational `B_{2k}` and Voronoi congruences with `0` mismatches), Siegel Poisson(`1/2`) fit, and prime-to-prime irregularity transitions; (3) exact Kummer-congruence residue automata `\beta_p(x_t - 1) := B_{x_t - 1}/(x_t - 1) \bmod p` across `p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 37\}` plus an unconditional Wolstenholme-prime characterization of singleton irregular-zero kills `\beta_p(x_t - 1) \equiv 0 \pmod p` certified across all `497` irregular primes `< 10,000`; (4) dynamic odd-divisor-inheritance correlations of `\log D_{x_t \pm 1}` over `x < 200,000` and a complete `404`-cycle (`5,943` nodes, `27` pure-prime cycles) + `5x + 1` Gate-0 audit; and (5) honest global barrier synthesis.  
**Lean LOC modified:** `0` (Stage-1 exact proof & C11/Python verification per `docs/METHODOLOGY.md`).

---

## Executive Verdict Table

| Pillar | Core Question | Verdict & Key Findings | Epistemic Tag |
|---|---|---|---|
| **Pillar 1** (`p1_vsc_poles_and_smooth.c`) | Can a nontrivial `3x+1` cycle or divergent orbit stay on a von Staudt–Clausen pole `p \mid D_{x_t \pm 1}`, minimal `D_{x_t \pm 1} = 6`, or smooth `D_{x_t \pm 1} \mid M`? | **Unconditional All-Prime `D_{x-1}` Kill + Exact `D_{x+1}` Mod-4 Dichotomy + Smooth Kills + Referee Correction:** Proves unconditionally (`X_0 = 1`, zero Baker/Rhin/Barina) that **ZERO nontrivial `3x+1` cycles and ZERO divergent orbits** satisfy `p \mid D_{x_t - 1}` for ANY prime `p \ge 5` (Thm 1.1), or `p \mid D_{x_t + 1}` for ANY prime `p \equiv 1 \pmod 4` (Thm 1.2a). For `p \equiv 3 \pmod 4`, `p \mid D_{x_t + 1}` stays iff `a_t \in \mathcal{A}_p = \{1 + k d_p\}` (`d_p = \operatorname{ord}_{(p-1)/2}(2)`), giving exact `\beta(\mathcal{A}_p)` (`2.207 \to 1.064`) and unconditional contraction for all `1`-run lengths `\le \lfloor d_p/\log_2(3/2)\rfloor - 1` (Thm 1.2b). **Referee catch:** `D_{x_t - 1} = 6` (`3 \nmid x_t`) does *not* exit in 1 step (counterexample `95 \to 143 \to 215` and 5-node `82175 \to \dots \to 416015`), but exits unconditionally in `\le v_2(x_0+1)-1` steps via `5 \nmid D_{x-1} \implies a_t = 1`. Also proves unconditional kills for `D_{x+1} = 6`, `D_{x+1} \mid 30` (via `7 \nmid D_{x+1} \implies 7 \mid D_{x-1}`), and `D_{x \pm 1} \mid 42` (Thms 1.3–1.4). Gate-0 `3x-1` swaps `D_{x-1} \leftrightarrow D_{x+1}`; `3x+5` breaks `7 \mid D_{x-1}` via `{19, 31, 49}`. | **`[P]` / `[C]`** |
| **Pillar 2** (`p2_irregular_primes.c`) | Does Kummer irregularity `i(p)` carry dynamical memory across prime-to-prime Collatz transitions `p \to q = T(p)` or canonical glides? | **Exact `1,228`-Prime Census (`p < 10,000`) & Zero-Memory Mixing:** Exact `62`-bit Montgomery NTT Newton power-series inversion (1.23s; `0` mismatches against exact rational `B_{2k}` for `p \le 103` and independent Voronoi congruences for `p < 1000`) finds `497 / 1228 = 40.4723%` irregular primes (`\max i(p) = 3`, `16` primes with `i = 3`, `0` with `i \ge 4`), matching Siegel's Poisson(`1/2`) law (`39.3469%`, `\chi^2 = 3.3894`, `df = 4`). Prime-to-prime transitions show **ZERO lag-1 memory** on all four maps (`3x+1`: `386` edges, `r = +0.0239`, `z = +0.470`; indicator `r = +0.0061`, `z = +0.120`; record pure-irregular chain `727 \to 1091 \to 1637 \to 307 \to 461`, len `5`; pure-regular len `6`: `19 \to 29 \to 11 \to 17 \to 13 \to 5`). Canonical glides hit `39 / 113 = 34.51%` irregular (`z = -1.052`). | **`[C]` / `[R]`** |
| **Pillar 3** (`p3_kummer_automata.py`) | Which constant Kummer fibers `\beta_p(x_t - 1) \equiv c \pmod p` and irregular-zero fibers `\beta_p(x_t - 1) \equiv 0 \pmod p` are unconditionally killed? | **`61 / 68` (`89.7%`) Finite Fibers Killed + Unconditional Wolstenholme-Prime Obstruction Theorem:** Verifies Kummer periodicity across `300` exact `(p, 2m)` pairs (`2m \le 60`, `14` Adams `p \mid 2m` cases, `0` errors). Across `p \in \{5,7,11,13,17,19,23,29,31,37\}`, **`100%` of finite fibers are killed for `p \in \{5, 13, 17, 29\}`**, and `61 / 68` overall; the only `7` survivors are the `5` universal `p \equiv 3 \bmod 4` pole fibers `c_-(p)` plus `2` accidental collisions (`p=11, c=1`; `p=37, c=5`). **Theorem 3.2 (`[P]`):** Every singleton irregular-zero fiber (`i(p) = 1`) is **UNCONDITIONALLY KILLED** on `3x+1` unless `p \equiv 3 \pmod 4` is a **Wolstenholme prime** (`p \mid \operatorname{num}(B_{p-3})`, first examples `16,843` and `2,124,679`)! Audited across **ALL `497` irregular primes `< 10,000`**: **`497 / 497` (`100.00%`) KILLED** (`394` acyclic, `103` pure `a \ge 2`; `p = 37` kills in `1` step via `x \equiv 33 \bmod 36 \implies 3 \mid x`). | **`[P]` / `[C]`** |
| **Pillar 4** (`p4_correlations_and_404_audit.c`) | Do `\log D_{x_t \pm 1}` correlate along Collatz steps, and how do all `404` real primitive `3x \pm d` cycles behave? | **Massive Odd-Divisor Inheritance (`r_1 = +0.696 / +0.536`) + Complete `404`-Cycle Non-Vacuity & Small-Prime Bias Resolution:** Over `99,991` odd `x < 200,000` on `3x+1`, `\log D_{x+1}` has `r_1 = +0.69565` (`a=1`: `+0.83787`, `a=2`: `-0.04727`) and `\log D_{x-1}` has `r_1 = +0.53572` (`a=2`: `+0.79833`, `a=1`: `-0.02268`). `3x-1` performs an **exact swap** (`+0.69340` on `D_{x-1}`, `+0.53659` on `D_{x+1}`); `3x+5` creates a **`+0.69340` CROSS-correlation** `(D_{x_0+1}, D_{x_1-1})` via `(3x+5)/2 - 1 = \frac{3}{2}(x+1)`; `5x+1` spikes ONLY on `D_{x+1}` at `a=2` (`+0.85545`) via `(5x+1)/4 + 1 = \frac{5}{4}(x+1)`. Across `404` cycles (`5,943` nodes), EVERY Pillar 1 kill is non-vacuously populated when `d \neq +1` (`6` pure `5 \mid D_{x-1}`, `18` pure `7 \mid D_{x-1}`, `5` pure `5 \mid D_{x+1}`, `2` pure `D_{x+1}=6`, `4` pure `D_{x+1} \mid 30`). Among `27` pure-prime cycles: `12` pure regular, `15` mixed, `0` pure irregular. Weighted prime-node rate `< 10,000` (`34.68%`, `z = -4.96`) is a pure `p < 37` small-prime threshold artifact: restricting to `37 \le p < 10,000` snaps to `37.85%` (`z = -1.52`), and unique primes give `41.54%` (`z = +1.14`). | **`[P]` / `[C]`** |
| **Pillar 5** | Can Bernoulli denominators or Kummer irregularity obstruct generic Collatz orbits? | **Clean Structural Wall:** Every Pillar 1 & 3 kill operates through fixed congruence classes mod `(p-1)` (zero-density or rigid periodic constraints). Generic orbits rapidly escape fixed poles (`p \mid D_{x \pm 1}` fails as soon as `a_t` breaks the mod-`(p-1)` lock), `p \equiv 3 \bmod 4` poles and smooth `D_{x-1} \mid 30, 210` retain the `2`-adic pinned mode `u^* = -1`, and Kummer irregularity `i(p)` obeys memoryless Siegel–Haar mixing along prime transitions. | **`[P]` / `[C]` / `[H]`** |

---

## 1. Pillar 1 — Universal von Staudt–Clausen Denominator-Pole Theorems (`[P]` + `[C]`)

By the **von Staudt–Clausen Theorem (1840)** (`[R]`), for every integer `n \ge 1`, the Bernoulli number `B_{2n}` has reduced denominator
$$D_{2n} := \operatorname{denom}(B_{2n}) = \prod_{\substack{p\text{ prime} \\ (p-1) \mid 2n}} p,$$
which is always squarefree and divisible by `2 \cdot 3 = 6` (`B_0 = 1` has `D_0 = 1`). Consequently, for every odd integer `x \ge 3` and every prime `p \ge 5`:
$$p \mid D_{x - 1} \iff x \equiv 1 \pmod{p - 1}, \qquad p \mid D_{x + 1} \iff x \equiv -1 \pmod{p - 1}.$$

### 1.1 Exact All-Prime `D_{x_t - 1}` Pole Kill (`[P]`)

**Theorem 1.1 (Universal `D_{x_t - 1}` Pole Exclusion `[P]`):**
*For **every** prime `p \ge 5`, there exist **zero nontrivial `3x + 1` cycles** (even over all odd integers `\mathbb{Z} \setminus \{1\}`) and **zero divergent orbits** satisfying `p \mid D_{x_t - 1}` for all `t \ge 0`. The threshold is `X_0 = 1` with zero Baker, Rhin, or Barina input.*

**Proof.** Let `(x_t)_{t \ge 0}` be an odd Syracuse trajectory with `x_t \neq 1` and `x_t \equiv 1 \pmod{p - 1}` for all `t \ge 0`.
1. **Case `p \equiv 1 \pmod 4`:** Then `4 \mid (p - 1)`, so `x_t \equiv 1 \pmod 4`, giving `3x_t + 1 \equiv 4 \equiv 0 \pmod 4`, hence `a_t = v_2(3x_t + 1) \ge 2`. For every odd `x_t > 1`, `T(x_t) \le (3x_t + 1)/4 < x_t` (and for `x_t \le -3`, `|T(x_t)| = (3|x_t| - 1)/2^{a_t} \le (3|x_t| - 1)/4 < |x_t|`). Thus `|x_t|` is strictly decreasing, precluding both nontrivial cycles and divergent orbits.
2. **Case `p \equiv 3 \pmod 4`, `p \ge 7`:** Write `p - 1 = 2m` with `m = (p - 1)/2 \ge 3` odd. Modulo `m`, `x_t \equiv 1 \pmod m` implies `2^{a_t} x_{t+1} = 3x_t + 1 \equiv 4 \pmod m`. Staying inside `x_{t+1} \equiv 1 \pmod m` requires
   $$2^{a_t} \equiv 4 \pmod m \iff 2^{a_t - 2} \equiv 1 \pmod m \quad (\text{since } \gcd(2, m) = 1).$$
   If `a_t = 1`, then `x_{t+1} \equiv 2 \pmod m`; because `m \ge 3`, `2 \not\equiv 1 \pmod m`, forcing an **immediate 1-step exit**. Hence every stay step forces `a_t \ge 2` (in fact `a_t \equiv 2 \pmod{\operatorname{ord}_m(2)}`), so `|T(x_t)| < |x_t|` strictly for all `x_t \neq 1`. `∎`

*Sharpness & Computational Check (`[C]`):* For `p \in \{2, 3\}`, `(p - 1) \mid 2`, so `6 \mid D_{x - 1}` holds for every odd `x \ge 3`; thus `p \ge 5` is sharp. Exhaustive census over all odd `3 \le x < 200,000` (`p1_vsc_poles_and_smooth.c`) confirms **`0` increasing stay steps** (`inc_stay_steps = 0`) for every prime `p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 37\}` on `3x + 1` (longest stay chain: `13` steps at `p = 5`, `x_0 = 164,081`, strictly descending).

### 1.2 Exact `D_{x_t + 1}` Pole Dichotomy (`[P]` + `[C]`)

**Theorem 1.2 (Exact `D_{x_t + 1}` Pole Dichotomy `[P]`):**
*Let `p \ge 5` be prime and consider the pole condition `p \mid D_{x_t + 1}` (`x_t \equiv -1 \pmod{p - 1}`) on `3x + 1`:*
1. **Unconditional Kill for `p \equiv 1 \pmod 4` (`[P]`):** *Write `p - 1 = 2^e m` with `e = v_2(p - 1) \ge 2` and `m` odd. Then `x_t \equiv -1 \pmod{2^e}` forces `x_t \equiv 3 \pmod 4`, hence `a_t = 1` uniquely, and `x_{t+1} + 1 = \frac{3}{2}(x_t + 1)` strictly decreases `v_2(x_t + 1)` by `1` at every step. Every positive odd `x_0` exits in at most `v_2(x_0 + 1) - e + 1` steps. Thus **zero positive cycles** (even `{1}`) and **zero positive divergent orbits** stay in `p \mid D_{x_t + 1}` (on `\mathbb{Z}`, only the negative fixed point `{-1}` survives).*
2. **Exact Arithmetic-Progression Automaton & Bounded-`1`-Run Kill for `p \equiv 3 \pmod 4` (`[P]`):** *Write `p - 1 = 2m` with `m = (p - 1)/2 \ge 3` odd and `d_p := \operatorname{ord}_m(2) \ge 2`. Then `x_t \equiv -1 \pmod{2m}` stays under `a_t` if and only if*
   $$2^{a_t} (-1) \equiv -2 \pmod m \iff a_t \in \mathcal{A}_p := \{1 + k d_p : k \in \mathbb{Z}_{\ge 0}\}.$$
   *Its Karp minimum cycle mean is `\mu^* = 1` (realized by `-1 \in \mathbb{Z}_{<0}`), its Haar stay probability is `\mathbb{P}(a_t \in \mathcal{A}_p) = \frac{2^{d_p - 1}}{2^{d_p} - 1}`, its conditional mean exponent is `\mathbb{E}[a_t \mid a_t \in \mathcal{A}_p] = 1 + \frac{d_p}{2^{d_p} - 1}` (which is `5/3 > \log_2 3` at `p = 7`, then strictly `< \log_2 3` for all `d_p \ge 4`), and its exact balance entropy is*
   $$\beta(\mathcal{A}_p) = \inf_{z \in (0, 1)} \frac{z^{1 - \log_2 3}}{1 - z^{d_p}}.$$
   *Moreover, on `\mathbb{Z}_{>0}`, if all `a_t = 1` runs inside `p \mid D_{x_t + 1}` have length `r \le R_{\max}(p) := \lfloor d_p / \log_2(3/2) \rfloor - 1`, then every return block `(1^r, 1 + k d_p)` satisfies `2^{r + 1 + d_p} > 3^{r + 1}`, strictly contracting `x_{r+1} < x_0` for all `x_0 > C(p, R_{\max}) := \max_{0 \le r \le R_{\max}} \frac{3^{r+1} - 2^{r+1}}{2^{r+1+d_p} - 3^{r+1}}`, which unconditionally eliminates all divergent orbits and reduces cycles to a finite check (at `p = 7`, `R_{\max} = 2`, `C(7, 2) = 19/5`, killing all nontrivial cycles & divergent orbits with `1`-runs `\le 2`).*

**Exact `p \equiv 3 \pmod 4` Pole Parameters (`p1_vsc_poles_and_smooth.c`, `[C]`):**

| `p` | `m = (p-1)/2` | `d_p = \operatorname{ord}_m(2)` | `\mathbb{P}(\text{stay})` | `\mathbb{E}[a \mid \text{stay}]` | Cond. drift `\log_2 3 - \mathbb{E}[a]` | `\beta(\mathcal{A}_p)` | `R_{\max}(p)` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `7` | `3` | `2` | `0.666667` | `1.666667` | `-0.081704` | `2.207283` | `2` |
| `11` | `5` | `4` | `0.533333` | `1.266667` | `+0.318296` | `1.561913` | `5` |
| `19` | `9` | `6` | `0.507937` | `1.095238` | `+0.489724` | `1.392749` | `9` |
| `23` | `11` | `10` | `0.500489` | `1.009775` | `+0.575187` | `1.254425` | `16` |
| `31` | `15` | `4` | `0.533333` | `1.266667` | `+0.318296` | `1.561913` | `5` |
| `47` | `23` | `11` | `0.500244` | `1.005374` | `+0.579589` | `1.234825` | `17` |
| `59` | `29` | `28` | `0.500000` | `1.000000` | `+0.584962` | `1.107322` | `46` |
| `107` | `53` | `52` | `0.500000` | `1.000000` | `+0.584963` | `1.063745` | `87` |

*(Note: `d_p = 3` never occurs for prime `p`, as `m \mid 7 \implies p = 15` is composite; already at `p = 11, 31`, `\beta(\mathcal{A}_p) = 1.5619 < \sqrt{3}`, and at `p = 107`, `\beta(\mathcal{A}_{107}) = 1.0637 < 1.0799`.)*

### 1.3 Minimal & Smooth Denominator Confinement (`D_{x \pm 1} = 6` and `D_{x \pm 1} \mid 30, 42, 210`, `[P]` + `[C]`)

**Theorem 1.3 (Minimal Denominator Kills & Referee Correction `[P]`):**
1. **`D_{x_t - 1} = 6` (Unconditional Kill; Multi-Step Exit Correction):** *Any odd `x_t \ge 3` with `D_{x_t - 1} = 6` (in fact any odd `x_t` with `5 \nmid D_{x_t - 1}`) satisfies `4 \nmid (x_t - 1) \implies x_t \equiv 3 \pmod 4 \implies a_t = 1`, which strictly decreases `v_2(x_t + 1)` by `1` per step. Hence **zero positive `3x+1` cycles and zero divergent orbits** can satisfy `5 \nmid D_{x_t - 1}` (a fortiori `D_{x_t - 1} = 6`), exiting unconditionally in at most `v_2(x_0 + 1) - 1` steps (at which point `x_r \equiv 1 \pmod 4 \iff 5 \mid D_{x_r - 1}`).*
   - **Referee Correction (`[P]` + `[C]`):** Contrary to the naive expectation that `D_{x_t - 1} = 6` (`3 \nmid x_t`) always exits in `1` step with `5 \mid D_{x_{t+1}-1}`, whenever `x_t \equiv 7 \pmod 8` we have `T(x_t) = (3x_t + 1)/2 \equiv 3 \pmod 4`, which *avoids* `5 \mid D_{x_{t+1}-1}` (and `3 \nmid x_t` gives `T(x_t) \equiv 2 \pmod 3`, avoiding `7 \mid D_{x_{t+1}-1}` too!). Explicit minimal counterexample with `3 \nmid x_t`:
     $$95 \xrightarrow{a=1} 143 \xrightarrow{a=1} 215 \quad (D_{94} = D_{142} = D_{214} = 6,\; v_2(x_t+1) = 5, 4, 3),$$
     followed by `323` (`47 \mid D_{322}`) and `485` (`5 \mid D_{484}`). Up to `x_0 < 200,000`, the longest `D_{x-1} = 6` chain has **6 nodes** (`54783 \to 82175 \to 123263 \to 184895 \to 277343 \to 416015`, with `5` consecutive `3 \nmid x_t` nodes starting at `82175`). By contrast, on Gate-0 **`3x + 5`**, `x \equiv 3 \pmod 4 \implies T_{3x+5}(x) \equiv 1 \pmod 3 \implies 7 \mid D_{T(x)-1}` ALWAYS, giving an exact 1-step exit (`max_chain = 1`)!
2. **`D_{x_t + 1} = 6` (Unconditional Strict-Descent Kill):** *Any odd `x_t \ge 3` with `5 \nmid D_{x_t + 1}` (a fortiori `D_{x_t + 1} = 6`) satisfies `x_t \equiv 1 \pmod 4 \implies a_t \ge 2 \implies T(x_t) < x_t`. Hence **zero nontrivial cycles and zero divergent orbits** stay in `5 \nmid D_{x_t + 1}` (only `{1}` survives, with `D_2 = 6`).*

**Theorem 1.4 (Smooth-Denominator Confinement Classification `[P]` + `[C]`):**
- **`D_{x_t + 1} \mid 30` (and any `M` with `7 \nmid M`):** For `t \ge 1`, `3 \nmid x_t` and `7 \nmid D_{x_t + 1} \implies x_t \not\equiv 5 \pmod 6 \implies x_t \equiv 1 \pmod 6 \iff 7 \mid D_{x_t - 1}`. By Theorem 1.1, **zero nontrivial `3x+1` cycles and zero divergent orbits** exist (`max_chain = 6` up to `200,000`, strictly descending `24321 \to 18241 \to 13681 \to 10261 \to 481 \to 361`).
- **`D_{x_t - 1} \mid 42` and `D_{x_t + 1} \mid 42` (any `M` with `5 \nmid M`):** Both are **unconditionally killed** by Theorem 1.3 (`5 \nmid D_{x-1} \implies a_t = 1` only; `5 \nmid D_{x+1} \implies a_t \ge 2` only).
- **`D_{x_t - 1} \mid 30` and `D_{x_t \pm 1} \mid 210`:** Both allow `5 \mid M` (so `a_t = 1` and `a_t \ge 2` mix!) and retain the `2`-adic pinned mode `u^* = -1` under any finite subset of forbidden primes `p \nmid M` (`-1 \not\equiv 1 \pmod{p-1}` for all `p \ge 5`). Up to `200,000` on `3x + 1`, `D_{x-1} \mid 30` reaches oscillating `max_chain = 8` (`975 \to 1463 \to 2195 \to 3293 \to 1235 \to 1853 \to 695 \to 1043`, all odd `a_t \in \{1, 3\}` forced by `7 \nmid D_{x-1}`) and `D_{x-1} \mid 210` reaches `max_chain = 9`.

### 1.4 Gate-0 Control Calibration for Pillar 1 (`[P]` + `[C]`)

| Map | `p \mid D_{x-1}` (`p \ge 5`) | `p \mid D_{x+1}` (`p \ge 5`) | Smooth `D_{x \pm 1}` Census (`x < 200,000`) |
|---|---|---|---|
| **`3x + 1`** | **ALL `p \ge 5` KILLED** (`0` inc. stay steps) | `p \equiv 1 \bmod 4` KILLED; `p \equiv 3 \bmod 4` `\mathcal{A}_p` survives | `D_{x-1}=6, \mid 42` & `D_{x+1}=6, \mid 30, \mid 42` **KILLED** |
| **`3x - 1`** | **EXACT SWAP:** `p \equiv 1 \bmod 4` killed; `p \equiv 3 \bmod 4` survives | **ALL `p \ge 5` KILLED** (`0` inc. stay steps) | Real cycle `{5, 7}` sits in BOTH `D_{x-1} \mid 210` & `D_{x+1} \mid 210` |
| **`3x + 5`** | **`p = 7` BROKEN!** Real cycle `{19, 31, 49}` is 100% pure `7 \mid D_{x-1}` (`50,040` inc. stay steps) | `p = 5` grows (`49,994` inc.); `5 \to 5` fixed point in `7 \mid D_{x+1}` | `D_{x-1} = 6` has exact 1-step exit (`max_chain = 1`); `{5}` in `D_{x-1} \mid 30, D_{x+1} \mid 42` |
| **`5x + 1`** | **`p = 5` BROKEN!** `x \equiv 1 \bmod 4 \implies a = 1` (`49,996` inc. stay steps) | **`p = 5` BROKEN!** `a = 2` grows (`(5x+1)/4 > x`, `24,986` inc. stay steps) | No `a = 2` descent kill; `{13, 33}` starts in `D_{x+1} = 6` |

---

## 2. Pillar 2 — Exact Irregular Prime Census (`p < 10,000`) & Prime-Transition Dynamics (`[C]` + `[R]`)

### 2.1 Exact `62`-Bit Montgomery NTT Census & Independent Cross-Verification (`[C]`)

Using the even hyperbolic-cotangent power-series identity over `\mathbb{F}_p[[u]]` (`N = (p - 1)/2`),
$$\left(\sum_{k=0}^{N-1} \frac{4^k B_{2k}}{(2k)!} u^k\right)\left(\sum_{k=0}^{N-1} \frac{1}{(2k+1)!} u^k\right) \equiv \sum_{k=0}^{N-1} \frac{1}{(2k)!} u^k \pmod{u^N},$$
we invert the denominator series via exact middle-product Newton doubling using a single `62`-bit Montgomery NTT prime `Q = 29 \cdot 2^{57} + 1 = 4,179,340,454,199,820,289` (`g = 3`; max convolution term `< 5000 \cdot 10^8 = 5 \times 10^{11} \ll Q`, guaranteeing zero overflow and zero rounding). Across all **`1,228` odd primes `3 \le p < 10,000`**, `p2_irregular_primes.c` computes every exact `B_{2k} \bmod p` (`2 \le 2k \le p - 3`) and Kummer index `i(p) = \#\{2 \le 2k \le p - 3 : p \mid \operatorname{num}(B_{2k})\}` in `1.23s`.

**Independent Zero-Mismatch Certification (`p3_kummer_automata.py`, `[C]`):**
1. **Exact rational `B_{2k}` (`3 \le p \le 103`, `26` odd primes):** `0` mismatches.
2. **Independent Voronoi congruence `(c^{2k} - 1) B_{2k}/(2k) \equiv c^{2k-1} \sum_{a=1}^{p-1} a^{2k-1}\lfloor ca/p\rfloor \pmod p`** across all `76` primes `5 \le p < 400` and all `58` reported irregular pairs in `400 \le p < 1000`: **`0` mismatches**.
3. **Classic benchmark check:** Matches all `28` irregular primes `< 500` and exact indices `i(157) = 2, i(353) = 2, i(491) = 3, i(617) = 3` (`0` mismatches).

### 2.2 Siegel's Poisson(`1/2`) Law Across All `1,228` Odd Primes `< 10,000` (`[C]` + `[R]`)

Total irregular primes `< 10,000`: **`497 / 1,228 = 40.4723%`** (vs Siegel's `1 - e^{-1/2} = 39.3469%`). Maximum Kummer index `< 10,000` is `i = 3`, attained by `16` primes (`491, 617, 647, 1151, 1217, 1811, 1847, 2939, 3833, 4003, 4657, 4951, 6763, 7687, 8831, 9011`).

| Kummer index `r` | Observed count (`p < 10,000`) | Empirical `%` | Siegel `e^{-1/2} (1/2)^r / r!` | Expected count |
|---:|---:|---:|---:|---:|
| `0` (regular) | `731` | `59.5277%` | `60.6531%` | `744.82` |
| `1` | `379` | `30.8632%` | `30.3265%` | `372.41` |
| `2` | `102` | `8.3062%` | `7.5816%` | `93.10` |
| `3` | `16` | `1.3029%` | `1.2636%` | `15.52` |
| `\ge 4` | `0` | `0.0000%` | `0.1752%` | `2.15` |

Pearson goodness-of-fit (`5` bins `0, 1, 2, 3, \ge 4`; `df = 4`): **`\chi^2 = 3.3894`** (`p \approx 0.495`, textbook agreement with Siegel's heuristic `[R]`).

### 2.3 Prime-to-Prime Irregularity Transitions `p \to q = T(p)` & Canonical Glides (`[C]`)

| Map (`3 \le p, q < 10,000`) | Edges `n` | `(RR, RI, IR, II)` | `i(p)` lag-1 `r` (`z`) | `\mathbf{1}_{i \ge 1}` lag-1 `r` (`z`) | Max pure-irregular chain | Max pure-regular chain |
|---|---:|---|---:|---:|---|---|
| **`3x + 1`** | `386` | `(151, 87, 93, 55)` | `+0.02393` (`+0.470`) | `+0.00613` (`+0.120`) | **Len 5:** `727 \to 1091 \to 1637 \to 307 \to 461` | **Len 6:** `19 \to 29 \to 11 \to 17 \to 13 \to 5` |
| **`3x - 1`** | `363` | `(139, 79, 85, 60)` | `+0.01656` (`+0.315`) | `+0.05180` (`+0.987`) | **Len 4:** `3881 \to 5821 \to 8731 \to 1637` | **Len 6:** `9419 \to 883 \to 331 \to 31 \to 23 \to 17` |
| **`3x + 5`** | `499` | `(192, 111, 121, 75)` | `+0.01531` (`+0.342`) | `+0.01648` (`+0.368`) | **Len 4:** `613 \to 461 \to 347 \to 523` | **Len 12:** `6197 \to \dots \to 31` |
| **`5x + 1`** | `201` | `(65, 58, 49, 29)` | `-0.04915` (`-0.697`) | `-0.09811` (`-1.391`) | **Len 2:** `59 \to 37` | **Len 4:** `227 \to 71 \to 89 \to 223` |

Every transition `z`-score satisfies `|z| < 1.4`: Kummer irregularity exhibits **zero lag-1 dynamical correlation** across prime-to-prime Syracuse jumps (`P(I \mid R) = 0.3655` vs `P(I \mid I) = 0.3716` on `3x + 1`). Across `6` canonical `3x + 1` glides (`27, 703, 9663, 77031, 837799, 63728127`), prime nodes `< 10,000` hit irregular primes at **`39 / 113 = 34.51%`** (`z = -1.052` vs Siegel `39.35%`; individually `9/24 = 37.5%` on `27` and `5/17 = 29.4%` on `703`).

---

## 3. Pillar 3 — Exact Kummer-Congruence Automata `\beta_p(x_t - 1) \equiv c \pmod p` (`[P]` + `[C]`)

By **Kummer's Congruence (1851)** together with **Adams's Theorem (1878)** (`[R]`), for every prime `p \ge 5` and even `2m \ge 2` with `(p - 1) \nmid 2m`, the quotient `\frac{B_{2m}}{2m}` is `p`-integral (even when `p \mid 2m`) and depends only on `2m \bmod (p - 1)`:
$$\beta_p(2m) := \frac{B_{2m}}{2m} \bmod p = \beta_p\bigl(2m \bmod (p - 1)\bigr) \in \mathbb{F}_p,$$
while `(p - 1) \mid 2m` is the von Staudt–Clausen pole `\beta_p(2m) = \infty` (already killed for all `p \ge 5` by Theorem 1.1). `p3_kummer_automata.py` verifies this exact periodicity across all `300` exact `(p, 2m)` pairs (`2 \le 2m \le 60`, `p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 37\}`, including all `14` Adams `p \mid 2m` cases) with **`0` errors**.

### 3.1 Exact Finite-State Automaton Classification of All `68` Attained Fibers (`[P]` + `[C]`)

For each prime `p` and attained residue `c \in \mathbb{F}_p`, the Kummer fiber `F_{p, c} = \{x \text{ odd} : \beta_p(x - 1) \equiv c \pmod p\}` is an exact union of odd residue classes modulo `p - 1 = 2^e m_{\text{odd}}` (with `x \equiv 0 \pmod 3` excluded for `t \ge 1` when `3 \mid (p - 1)`). Constructing the exact `2`-adic/odd-modulus transition graph and running exact Tarjan SCC + Karp minimum cycle mean `\mu_{\min}` classifies every fiber cleanly:

| `p` | Attained fibers | Acyclic kill | Pure `a \ge 2` kill | Pure `a = 1` kill | Surviving | Surviving fibers (`c`: `|F|`, `\mu_{\min}`) |
|---:|---:|---:|---:|---:|---:|---|
| `5` | `1` | `0` | `0` | `1` | **`0`** | **NONE (100% KILLED)** |
| `7` | `2` | `1` | `0` | `0` | `1` | `c = 6` (`x \equiv 5 \bmod 6`, i.e. `7 \mid D_{x+1}`, `\mu = 1.0`) |
| `11` | `3` | `0` | `1` | `0` | `2` | `c = 6` (`11 \mid D_{x+1}`, `\mu = 1.0`), `c = 1` (`x \in \{3, 5\} \bmod 10`, `\mu = 1.0`) |
| `13` | `5` | `3` | `1` | `1` | **`0`** | **NONE (100% KILLED)** |
| `17` | `6` | `3` | `2` | `1` | **`0`** | **NONE (100% KILLED)** |
| `19` | `6` | `2` | `3` | `0` | `1` | `c = 14` (`19 \mid D_{x+1}`, `\mu = 1.0`) |
| `23` | `9` | `2` | `6` | `0` | `1` | `c = 18` (`23 \mid D_{x+1}`, `\mu = 1.0`) |
| `29` | `11` | `8` | `2` | `1` | **`0`** | **NONE (100% KILLED)** |
| `31` | `11` | `9` | `1` | `0` | `1` | `c = 16` (`31 \mid D_{x+1}`, `\mu = 1.0`) |
| `37` | `14` | `8` | `4` | `1` | `1` | `c = 5` (`x \in \{29, 31\} \bmod 36`, `\mu = 1.500`) |
| **Total** | **`68`** | **`36`** | **`20`** | **`5`** | **`7`** | **`61 / 68` (`89.7%`) UNCONDITIONALLY KILLED** |

**Structural Mechanism (`[P]`):**
- For **every `p \in \{5, 13, 17, 29\}`**, **`100%`** of attained constant Kummer fibers `\beta_p(x_t - 1) \equiv c \pmod p` are unconditionally killed for all nontrivial `3x+1` cycles and divergent orbits!
- Among the only `7` surviving fibers across all `10` primes, `5` are literally the Theorem 1.2 universal `p \equiv 3 \pmod 4` pole classes `c_-(p) = \beta_p(p - 3) \equiv -B_{p-3}/3 \pmod p` (`x \equiv -1 \pmod{p-1}`), and the remaining `2` are accidental two-residue Kummer collisions (`\beta_{11}(2) \equiv \beta_{11}(4) \equiv 1 \pmod{11}` giving `x \in \{3, 5\} \bmod 10`, and `\beta_{37}(28) \equiv \beta_{37}(30) \equiv 5 \pmod{37}` creating the `(1, 2)` oscillation `31 \leftrightarrow 29 \bmod 36` with `\mu_{\min} = 1.500`).
- **Gate-0 Separation (`p3_kummer_automata.py`, `[C]`):** Across the same `68` fibers: `3x - 1` kills `67 / 68` (only collision `p = 31, c = 8` survives, because the `5` `D_{x+1}` pole classes flip to strict descent!); `3x + 5` kills `63 / 68` (`5` survive, shifted to `x \equiv -5 \bmod (p-1)` on `p = 23, 31` plus collisions); `5x + 1` kills only `54 / 68` (`14` survive, including `p = 5, c = 3` because `a = 2` grows on `5x + 1`).

### 3.2 Irregular-Zero Fiber Theorem & Exact Wolstenholme-Prime Obstruction (`[P]` + `[C]`)

**Theorem 3.2 (Unconditional Irregular-Zero Kill for All Non-Wolstenholme `i(p) = 1` Primes `[P]`):**
*Let `p \ge 5` be any irregular prime with Kummer index `i(p) = 1` and unique irregular index `2k \in \{2, 4, \dots, p - 3\}`. Then **zero nontrivial `3x + 1` cycles and zero divergent orbits** can satisfy `\beta_p(x_t - 1) \equiv 0 \pmod p` for all `t \ge 0`, **unless `p \equiv 3 \pmod 4` AND `2k = p - 3`** (i.e., `p` is a **Wolstenholme prime** with `p \equiv 3 \pmod 4`, satisfying `p \mid \operatorname{num}(B_{p-3})`, whose only known examples below `10^9` are `16,843` and `2,124,679` `[R]`).*

**Proof.** Since `i(p) = 1`, `\beta_p(x_t - 1) \equiv 0 \pmod p \iff x_t \equiv 2k + 1 \pmod{p - 1}`.
- If `p \equiv 1 \pmod 4`, then `4 \mid (p - 1)` fixes `x_t \bmod 4`: either `x_t \equiv 1 \pmod 4` (`a_t \ge 2 \implies T(x_t) < x_t`) or `x_t \equiv 3 \pmod 4` (`a_t = 1 \implies v_2(x_t + 1)` strictly decreases by `1` per step, exiting on `\mathbb{Z}_{>0}`).
- If `p \equiv 3 \pmod 4`, write `p - 1 = 2m` (`m` odd). A stay transition with `a_t = 1` requires `2(2k + 1) \equiv 3(2k + 1) + 1 \pmod m \iff m \mid (2k + 2)`. Because `4 \le 2k + 2 \le 2m` is even, this holds iff `2k + 2 = 2m = p - 1 \iff 2k = p - 3`. For every non-Wolstenholme prime (`2k \neq p - 3`), `a_t = 1` exits in `1` step, forcing `a_t \ge 2 \implies T(x_t) < x_t`. `∎`

**Exhaustive Certification Over All `497` Irregular Primes `< 10,000` (`p3_kummer_automata.py`, `[C]`):**
- Even including all `102` primes with `i(p) = 2` and all `16` primes with `i(p) = 3`, **`497 / 497` (`100.00%`)** of irregular-zero fibers `\beta_p(x_t - 1) \equiv 0 \pmod p` for `p < 10,000` are **unconditionally killed** on `3x + 1`: **`394`** acyclic (finite-step exit) and **`103`** pure `a \ge 2` strict descent (**`0` survivors**!).
- In particular, at the smallest irregular prime **`p = 37`**, `\beta_{37}(x_t - 1) \equiv 0 \iff x_t \equiv 33 \pmod{36} \implies 3 \mid x_t`, giving an **immediate 1-step exit** (since `3 \nmid T(x)` for all `x`).

---

## 4. Pillar 4 — Dynamic `\log D_{x_t \pm 1}` Correlations (`x < 200,000`) & Complete `404`-Cycle Audit (`[P]` + `[C]`)

### 4.1 Odd-Divisor Inheritance & Exact Map-Dependent Correlation Signatures (`[P]` + `[C]`)

For a general map `T_{m, d}(x) = (mx + d)/2^a`, the shifted value `x_{t+1} + s_2` (`s_1, s_2 \in \{-1, +1\}`) inherits all odd divisors of `x_t + s_1` whenever `m(x_t + s_1) = 2^a (x_{t+1} + s_2)`, i.e.,
$$d + s_2 \cdot 2^a = m \cdot s_1.$$
This exact algebraic identity predicts every single correlation peak observed across all odd `3 \le x < 200,000` (`p4_correlations_and_404_audit.c`):

| Map | Observable | Overall `r_1` | Overall `r_2` | Cond. `a = 1` | Cond. `a = 2` | Cond. `a \ge 3` | Algebraic Inheritance Law (`[P]`) |
|---|---|---:|---:|---:|---:|---:|---|
| **`3x + 1`** | `\log D_{x-1}` | **`+0.53572`** | `+0.15204` | `-0.02268` | **`+0.79833`** | `-0.05377` | `a = 2 \implies x_{t+1} - 1 = \frac{3}{4}(x_t - 1)` |
| **`3x + 1`** | `\log D_{x+1}` | **`+0.69565`** | `+0.45649` | **`+0.83787`** | `-0.04727` | `-0.03539` | `a = 1 \implies x_{t+1} + 1 = \frac{3}{2}(x_t + 1)` |
| **`3x - 1`** | `\log D_{x-1}` | **`+0.69340`** | `+0.46053` | **`+0.83788`** | `-0.03942` | `-0.06411` | **Exact swap:** `a = 1 \implies x_{t+1} - 1 = \frac{3}{2}(x_t - 1)` |
| **`3x - 1`** | `\log D_{x+1}` | **`+0.53659`** | `+0.15976` | `-0.05483` | **`+0.79829`** | `-0.04191` | **Exact swap:** `a = 2 \implies x_{t+1} + 1 = \frac{3}{4}(x_t + 1)` |
| **`3x + 5`** | `\log D_{x-1}` | `+0.04364` | `-0.00080` | `-0.06339` | `-0.01572` | **`+0.52563`** | `a = 3 \implies x_{t+1} - 1 = \frac{3}{8}(x_t - 1)` |
| **`3x + 5`** | Cross `(D_{x_0+1}, D_{x_1-1})` | **`+0.69340`** | — | — | — | — | **Cross-inheritance:** `a = 1 \implies x_{t+1} - 1 = \frac{3}{2}(x_t + 1)` |
| **`5x + 1`** | `\log D_{x-1}` | `-0.17865` | `+0.13482` | `-0.21520` | `-0.19490` | `-0.15000` | No solution to `1 - 2^a = -5` (zero self-inheritance!) |
| **`5x + 1`** | `\log D_{x+1}` | **`+0.49423`** | `+0.09754` | `-0.09859` | **`+0.85545`** | `-0.02934` | `a = 2 \implies x_{t+1} + 1 = \frac{5}{4}(x_t + 1)` |

*(On `3x + 1`, cross-correlations are mildly negative: `\operatorname{corr}(\log D_{x_0 - 1}, \log D_{x_1 + 1}) = -0.18257`, `\operatorname{corr}(\log D_{x_0 + 1}, \log D_{x_1 - 1}) = -0.14783`, reflecting the mutual exclusion of `4 \mid (x-1)` and `4 \mid (x+1)`.)*

### 4.2 Complete `404`-Cycle Audit (`5,943` Nodes, `27` Pure-Prime Cycles) & `5x + 1` Controls (`[C]`)

Scanning all **`404` primitive positive cycles** of `3x \pm d` (`|d| \le 299`, `\gcd(d, 6) = 1`, `x_{\min} \le 200,000`, `K \ge 2`; total `5,943` elements, `27` pure-prime cycles) yields **direct Gate-0 non-vacuity witnesses** for every Pillar 1 kill whenever `d \neq +1`:

| Confinement Class | `3x + 1` Status | Real `3x \pm d` Cycles (`404` catalog) | Concrete Real Cycle Witness |
|---|---|---|---|
| Pure `5 \mid D_{x-1}` | **KILLED** (Thm 1.1) | **`6 / 404`** | `d = +97`, `K = 3`: `{17, 37, 13}` (pure-prime!) |
| Pure `5 \mid D_{x+1}` | **KILLED** (Thm 1.2a) | **`5 / 404`** | `d = +23`, `K = 2`: `{7, 11}` (pure-prime!) |
| Pure `7 \mid D_{x-1}` | **KILLED** (Thm 1.1) | **`18 / 404`** | `d = +5`, `K = 3`: `{19, 31, 49}`; `d = -139`, `K = 7` |
| Pure `7 \mid D_{x+1}` | Survives (`\mathcal{A}_7`) | **`8 / 404`** | `d = -17`, `K = 4`: `{65, 89, 125, 179}` |
| Pure `11 \mid D_{x-1}` | **KILLED** (Thm 1.1) | **`1 / 404`** | `d = +269`, `K = 5`: `{211, 451, ...}` |
| Pure `11 \mid D_{x+1}` | Survives (`\mathcal{A}_{11}`) | **`2 / 404`** | `d = -139`, `K = 7`: `{2059, 3019, ...}` (also `7 \mid D_{x-1}`!) |
| Pure `13 \mid D_{x-1}` | **KILLED** (Thm 1.1) | **`1 / 404`** | `d = +229`, `K = 3`: `{37, 85, ...}` |
| Pure `13 \mid D_{x+1}` | **KILLED** (Thm 1.2a) | **`1 / 404`** | `d = +247`, `K = 2`: `{11, 35}` |
| Pure `D_{x+1} = 6` | **KILLED** (Thm 1.3) | **`2 / 404`** | `d = +145`, `K = 2`: `{1, 37}` (`D_2 = D_{38} = 6`) |
| Pure `D_{x+1} \mid 30` | **KILLED** (Thm 1.4) | **`4 / 404`** | `d = +11`, `K = 2`: `{1, 7}` (`D_2 = 6, D_8 = 30`) |
| Pure `D_{x-1} \mid 42` | **KILLED** (Thm 1.4) | **`1 / 404`** | `d = +11`, `K = 2`: `{1, 7}` (`D_0 = 1, D_6 = 42`) |
| Pure `D_{x+1} \mid 42` | **KILLED** (Thm 1.4) | **`3 / 404`** | `d = +17`, `K = 2`: `{1, 5}` (`D_2 = 6, D_6 = 42`) |
| Pure `D_{x-1} \mid 210` / `D_{x+1} \mid 210` | Unkilled (`u^* = -1`) | **`3 / 404`** / **`7 / 404`** | `d = -1`, `K = 2`: `{5, 7}` (in BOTH!) |
| Pure `\beta_{37}(x-1) \equiv 0` | **KILLED** (1-step, `3 \mid x`) | **`0 / 404`** | None (`3 \nmid x_t` holds for all `\gcd(d, 3) = 1`) |

**Irregularity Audit of the `27` Pure-Prime Cycles & Aggregate Prime Nodes (`[C]`):**
- All `27` pure-prime cycles consist entirely of primes `< 10,000` (largest prime `3,863` in `d = +295`, `K = 6`, which contains `1151` with `i(1151) = 3`):
  - **`12 / 27` (`44.4%`)** are **100% pure regular** (`i(p) = 0`), dominated by small-prime cycles (`{5, 7}`, `{5, 11}`, `{7, 11}`, `{5, 19}`, `{19, 23, 29}`, up to `d = +25` `K = 8` `{7, 23, 47, 83, 137, 109, 11, 29}` and `d = +175` `K = 4` `{73, 197, 383, 331}`),
  - **`15 / 27` (`55.6%`)** are **mixed** (including `3x + 5` `{23, 37, 29}`, `d = +95` `{17, 73, 157[i=2], 283[i=1], 59[i=1]}`, and `d = +221` `{59, 199, 409, 181, 191, 397, 353[i=2], 5}`),
  - **`0 / 27`** are **100% pure irregular** (expected `\approx 0.6` given the small `K \ge 2` lengths and heavy concentration on `p < 37`).
- **Resolution of the Aggregate Weighted Deficit (`[C]`):** Across all `5,943` cycle nodes (`252` prime nodes `\ge 10,000`):
  - Weighted prime nodes (`3 \le p < 10,000`): **`935 / 2,696 = 34.6810%`** (`z = -4.959` vs Siegel `39.3469%`).
  - **Root cause:** The `9` odd primes `3 \le p \le 31` are 100% regular (`i(p) = 0`) and account for `226` weighted hits! Conditioning on **`37 \le p < 10,000`** immediately restores Siegel's law: **`935 / 2,470 = 37.8543%`** (`z = -1.519`).
  - **Unique primes** in the `404` cycles (`3 \le p < 10,000`): **`270 / 650 = 41.5385%`** (`z = +1.144`); unique primes `37 \le p < 10,000`: **`270 / 641 = 42.1217%`** (`z = +1.438`).
- **Additional Gate-0 Controls (`[C]`):** `3x - 1` `{17, 25, 37, 55, 41, 61, 91}` hits `1/4` irregular primes (`37`); `3x + 5` `{187..1993}` (`K = 17`) hits `6/11` irregular primes including `1847` (`i = 3`) and `587` (`i = 2`); the three `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`) contain only regular primes (`3, 13, 17, 43, 83`) and mix `1, 3 \pmod 4`.

---

## 5. Pillar 5 — Honest Barrier & Global Synthesis (`[P]` + `[C]` + `[H]`)

Continent 268 yields a remarkably clean, self-contained suite of **unconditional elementary theorems** (`[P]`):
1. Every von Staudt–Clausen pole `p \mid D_{x_t - 1}` (`\forall p \ge 5`), every `p \equiv 1 \pmod 4` pole `p \mid D_{x_t + 1}`, every minimal/smooth denominator avoiding `5` or `7` on `D_{x+1}` (`D_{x-1} = 6`, `D_{x+1} = 6`, `D_{x+1} \mid 30`, `D_{x \pm 1} \mid 42`), `61 / 68` finite Kummer residue fibers across `p \le 37`, and **every non-Wolstenholme singleton irregular-zero fiber `\beta_p(x_t - 1) \equiv 0 \pmod p`** (certified `497 / 497` below `10,000`) are **unconditionally eliminated** for nontrivial `3x + 1` cycles and divergent orbits, with `X_0 = 1` and zero Baker/Rhin/Barina input.
2. Every single kill is **Gate-0 calibrated**: `3x - 1` cleanly swaps `D_{x-1} \leftrightarrow D_{x+1}`, `3x + 5` breaks `7 \mid D_{x-1}` via `{19, 31, 49}` and induces a `+0.6934` cross-correlation `(D_{x_0+1}, D_{x_1-1})`, `5x + 1` breaks `p = 5` and shifts inheritance solely to `a = 2` on `D_{x+1}` (`+0.8555`), and the `404`-cycle catalog supplies real cycle witnesses for every excluded class when `d \neq +1`.

**Honest Global Barrier (`[P]` + `[H]`):**
- **Congruence-Lock Localization:** Every Pillar 1 and Pillar 3 obstruction works because von Staudt–Clausen divisibility `p \mid D_{x \pm 1}` and Kummer periodicity `\beta_p(x - 1) \equiv c \pmod p` depend *purely* on `x \bmod (p - 1)`. Consequently, they unconditionally rule out *confined* orbits locked inside fixed residue sets modulo `p - 1`, but impose **zero global obstruction** on generic Collatz orbits that freely visit all coprime residue classes modulo `p - 1`.
- **`p \equiv 3 \pmod 4` & `u^* = -1` Pinned-Mode Survival:** Even for confined poles `p \mid D_{x_t + 1}` with `p \equiv 3 \pmod 4` (and smooth `D_{x_t - 1} \mid 30, 210`), the `2`-adic fixed point `u^* = -1` keeps `\mathcal{A}_p = \{1 + k d_p\}` alive with positive balance entropy `\beta(\mathcal{A}_p) > 1` for every finite set of primes — mirroring the exact `u^* = -1` pinned-mode barrier of Continent 228.
- **Siegel–Haar Mixing Wall on Irregular Primes:** Although `D_{x_t \pm 1}` has huge short-range lag-1 correlation (`+0.696 / +0.536`) from elementary odd-divisor inheritance at `a_t \in \{1, 2\}`, Kummer irregularity `i(p)` is completely decorrelated across Syracuse prime transitions (`|z| < 0.5` on `3x + 1`) and follows Siegel's Poisson(`1/2`) law on both glides and `404` real cycles once the `p < 37` threshold is accounted for. Therefore, Bernoulli-number arithmetic (`D_{x \pm 1}`, `\beta_p`, `i(p)`) delivers sharp **structured-orbit exclusions** and **exact short-range correlation laws**, not a global proof engine for `Collatz.Conjecture`.

---

## Verification & Reproducibility Summary

All computations were executed in C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`) and exact-arithmetic Python via `replay.sh`, passing every stage under `(ulimit -v 240000 && timeout 12s ...)` in **`3.18s` total wall time** (`0` warnings, `0` errors, `0` Lean files modified):
- **Stage 1 (`p1_vsc_poles_and_smooth.c`):** Pole confinement & smooth-denominator census across `3x+1`, `3x-1`, `3x+5`, `5x+1` (`x < 200,000`), `D_{x-1} = 6` counterexample check, and exact `p \equiv 3 \pmod 4` invariants (`d_p, \beta(\mathcal{A}_p), R_{\max}(p)`).
- **Stage 2 (`p2_irregular_primes.c`):** Exact `62`-bit Montgomery NTT Newton inversion across all `1,228` odd primes `< 10,000` (`1.23s`), Siegel `\chi^2 = 3.3894`, prime-to-prime transitions, and `6` canonical glides.
- **Stage 3 (`p3_kummer_automata.py`):** Independent exact rational (`p \le 103`) & Voronoi (`p < 1000`) cross-verification (`0` mismatches), `300`-pair Kummer periodicity check (`0` errors), exact Tarjan/Karp automata on all `68` fibers across `10` primes and all `497` irregular-zero fibers `< 10,000`, plus Gate-0 controls (`0.66s`).
- **Stage 4 (`p4_correlations_and_404_audit.c`):** Exact `\log D_{x \pm 1}` lag-1/lag-2 & conditional `a_t`-bin correlations across `4` maps (`x < 200,000`), plus full `404`-cycle (`5,943` nodes, `27` pure-prime) & `5x + 1` audit (`0.47s`).
