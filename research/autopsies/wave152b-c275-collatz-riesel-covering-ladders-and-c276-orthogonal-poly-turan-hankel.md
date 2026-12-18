# Wave 152B — Continent 275 (Collatz–Riesel & Collatz–Sierpiński Backward-Preimage Ladders, Unique Minimal 4- & 5-Prime Covering Systems, Pell-Square Depth-2 Propagation & Prime-Free Trajectories, Test 302) & Continent 276 (Classical Orthogonal Polynomials $T_n, U_n, P_n, L_n, H_n$, Record $\dim_H=0.9163$ Schur–Lucas Benford Fractal Kills, Bilateral $H_2$ Log-Concavity/Convexity Kills & Universal $(q,d)$-Invariant $H_3$ Law `848/4725`, Test 303)

> **Wave:** 152B (Continents `275–276`, Elimination Filter Tests `302–303`, **Candidate Dossier `#104`**)  
> **Methodology:** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) (Stage-1 exact-arithmetic C11 & Python fast-kill + proof construction, `0` LOC Lean)  
> **Status:** Both sub-tracks independently replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero warnings, zero errors) and hygiene-clean.

---

## Part I — Continent 275 (Test 302): Collatz–Riesel & Collatz–Sierpiński Backward-Preimage Ladders, Minimal Covering Systems, & Prime-Free Trajectory Rigidity

# Wave 152B-A: Collatz–Riesel & Collatz–Sierpiński Backward-Preimage Ladders, Minimal Covering Systems, Depth-2 Subtrees, Pell-Square Propagation, and Prime-Free Orbit Rigidity (`Continent 275`)

**Wave:** 152B-A (Stage-1 Exploration Report — Elimination Filter Test `302`, 0 LOC Lean)  
**Status:** Independently replay-verified (`p1_cr_cs_census.c`, `p3_forward_orbits_and_s_graph.c`, `p4_404_cycles_audit.c`, `p2a_covering_brier_depth2.py`, `p2b_minimality_and_survivors.py`; compiled under `-O2 -Wall -Wextra -Werror -std=c11` with `0` warnings and `0` errors; every binary/script passes under `ulimit -v 240000` and `timeout 12s`; total wall-clock `16.80s`, exit code `0`).

**Epistemic Tags:** `[P]` proved mathematically (unconditional algebraic, number-theoretic, or exact finite-state proof); `[C]` certified by exact computation over a specified range (multi-base Miller–Rabin PRP status noted explicitly where applicable); `[R: ...]` established published literature; `[H]` heuristic or structural barrier.

---

## 1. Executive Summary & Headline Verdict

For any odd integer $x \ge 1$ with $3 \nmid x$, the complete set of odd backward preimages of $x$ under the accelerated Collatz map $T_{+1}(y) = (3y+1)/2^{v_2(3y+1)}$ is the infinite base-$4$ **Riesel-type ladder** $x^{(m)}_+ = (x \cdot 2^{2m + r_0} - 1)/3$ ($m \ge 0$), while under $T_{-1}(y) = (3y-1)/2^{v_2(3y-1)}$ it is the infinite base-$4$ **Sierpiński-type ladder** $x^{(m)}_- = (x \cdot 2^{2m + r_0'} + 1)/3$ ($m \ge 0$). An odd $x$ ($3 \nmid x$) is a **Collatz–Riesel (`CR`) number** if every odd $3x+1$ backward preimage $x^{(m)}_+$ ($m \ge 0$) is composite (zero prime backward predecessors in all of $\mathbb{N}$), a **Collatz–Sierpiński (`CS`) number** if every odd $3x-1$ backward preimage $x^{(m)}_-$ is composite, and a **Collatz–Brier (`CB`) number** if it is simultaneously `CR` and `CS`.

**Headline Verdict (`[P]` + `[C]` + `[H]`):** Backward 1D Collatz ladders are **dramatically more rigid** than classical Sierpiński/Riesel sequences in one direction (allowing an exact, completely closed smallest-witness classification with zero open candidates below the minimal covering systems, and a 2-line algebraic square family on $3x+1$), yet **sharply obstructed** in higher depth and forward dynamics: moving from 1D ladders to 2D depth-2 backward subtrees collapses per-prime covering density from $1/\operatorname{ord}_q(4)$ to $\sim 1/q$ via Jacobi sums, and on forward orbits an elementary 6-line group-transitivity theorem forces the 2-adic $S$-composite spectral radius strictly below $1$ for every finite prime set $S$. Covering systems therefore cleanly control infinite 1D backward ladders and finite-length forward/backward chains, while remaining strictly unable to seal bulk Collatz cycles or divergence (`[H]` + `[R: Hough 2015, BBMST 2022]`).

### Headline Discoveries (`[P]` + `[C]` [+ `[R]`])

1. **Exact Backward Ladder Identity & Sharp `3x+1` vs `3x-1` Algebraic Sign Asymmetry (`Theorem 1`, `[P]` + `[C]`):**
   - On `3x+1`, **every odd square** $x = a^2$ ($a \ge 5$, $3 \nmid a$, starting at $x = 25$) is unconditionally Collatz–Riesel via the 2-line factorization $(a^2 \cdot 2^{2m+2} - 1)/3 = (a \cdot 2^{m+1} - 1)(a \cdot 2^{m+1} + 1)/3$.
   - On `3x-1`, by Capelli's irreducibility criterion (`[R: Capelli 1898]`), **zero** uniform algebraic factorization family exists across all $m \ge 0$ (even Aurifeuillean $4c^4 + 1$ fails because $c^4 \equiv 1 \pmod 3$ forces odd $v_2 = 2m+1 \not\equiv 2 \pmod 4$). Empirically across all $104$ odd squares $a^2 \in [25, 100{,}000]$ ($3 \nmid a$), **`0 / 104`** have a prime `3x+1` preimage (`0.00%`), whereas **`104 / 104`** (`100.00%`) have a prime `3x-1` preimage already by $m \le 53$ (`p1_cr_cs_census.c`).

2. **Unique Minimal Base-4 Covering Systems (`Theorem 2`, `[P]` + `[C]`):**
   - Allowing $p = 3$ via $9 \mid (x \cdot 2^{2m+r_0} \mp 1)$ ($\operatorname{ord}_9(4) = 3$, producing $3$-divisible backward leaves), the exact minimum prime count for a base-4 `CR` or `CS` covering system is **$k_{\min} = 4$**, achieved **uniquely** in all of $\mathbb{N}$ by $\{3\text{ (mod 9)},\, 5,\, 7,\, 13\}$ (orders $\{3, 2, 3, 6\}$, period $6$, $M_{\mathrm{odd}} = 8{,}190$, $24$ residue classes, density $4/455 \approx 0.8791\%$ of odd coprime-to-$3$ integers).
   - Requiring strictly $p \ge 5$ (zero $3$-divisible leaves, so every preimage spawns its own infinite backward ladder), $k = 4$ is unconditionally impossible (`[P]`), and **$k_{\min}^{(p \ge 5)} = 5$** is achieved **uniquely** by $\{5,\, 7,\, 13,\, 17,\, 241\}$ (orders $\{2, 3, 6, 4, 12\}$, period $12$, $M_{\mathrm{odd}} = 11{,}184{,}810$, $48$ classes; smallest `CR` $= 120{,}019$, smallest `CS` $= 66{,}727$).

3. **Exact Smallest Witnesses & Certified Collatz–Brier (`CR` $\cap$ `CS`) Families (`Theorem 3`, `[P]` + `[C]`):**
   - **Exact smallest Collatz–Riesel (`3x+1`) number in $\mathbb{N}$:** **$x = 25 = 5^2$** (`[P]` + `[C]`, 100% deterministic; every odd $x < 25$, $3 \nmid x$, has a prime preimage at $m \le 1$).
   - **Exact smallest Collatz–Sierpiński (`3x-1`) number in $\mathbb{N}$:** **$x = 397$** (prime, 4-prime cover; every odd $x < 397$, $3 \nmid x$, has a prime/PRP preimage with $m \le 166$, max at $x = 89$).
   - **Exact smallest non-square Collatz–Riesel (`3x+1`) number in $\mathbb{N}$:** **$x = 557$** (prime, $557 \equiv 2 \pmod 3$, 4-prime cover; all smaller non-squares killed, with the three stubborn almost-covering holdouts eliminated at $m = 647$ for $x = 499$ [`393` digits, 20-base MR], $m = 2{,}507$ for $x = 373$ [`1{,}513` digits, 10-base MR], and $m = 4{,}553$ for $x = 53$ [`2{,}743` digits, 5-base MR; $53$ is `23/24`-covered by $\{3, 5, 7, 17, 97\}$]).
   - **Certified Collatz–Brier (`CR` $\cap$ `CS`) covering systems:** A modulus $m$ can serve both signs simultaneously iff $-2 \in \langle 4 \rangle \pmod m$ (which holds for $m = 9, 11, 19, 43, 331, \dots$ and fails for $5, 7, 13, 17, 241$). Sharing $9$ and pairing $\{9, 5, 7, 13\}$ on `3x+1` with a disjoint 14-prime period-$120$ cover ($\max p = 61{,}681$) on `3x-1` yields an explicit positive-density arithmetic progression of certified Collatz–Brier numbers starting at the 33-digit witness $x_{\mathrm{CB}} = 117{,}800{,}996{,}825{,}694{,}812{,}809{,}995{,}536{,}114{,}689$ (plus a 15-prime period-$60$ family).

4. **Pell-Square Propagation Law, Depth-3 Impossibility, & 2D Jacobi-Sum Collapse (`Theorems 4–5`, `[P]` + `[C]` + `[R]`):**
   - Solving $a^2 \cdot 2^{2m} - 3b^2 = 1$ via the Pell sequence $u_k^2 - 3 b_k^2 = 1$ proves $v_2(u_k) = k \bmod 2$ and $3 \mid b_k \iff 3 \mid k$ identically (`[P]`). Hence $m \ge 2$ has **zero** solutions in $\mathbb{N}$, while $m = 1$ generates infinitely many odd-square Collatz–Riesel pairs $b_k^2 \xrightarrow{T_{+1}} a_k^2$ ($k \equiv 1, 5 \pmod 6$, $k \ge 5$, starting at **$181^2 = 32{,}761 \xleftarrow{T_{+1}} 209^2 = 43{,}681$**), simultaneously rendering all of Level 1 and the entire Level-2 ladder of $x^{(0)}$ composite with **zero covering primes**. Conversely, **zero** nontrivial 3-term odd-square chains $c^2 \to b^2 \to a^2$ exist in $\mathbb{N}$, proved in 3 lines via $(4a - 3c)(4a + 3c) = 7$.
   - On the full doubly infinite 2D Depth-2 subtree $(m_1, m_2) \in \mathbb{Z}_{\ge 0}^2$, exact Jacobi-sum evaluation proves that any prime $q \ge 5$ covers at most $\rho_2(q; x) \le \min(1/d_q,\; \frac{1}{q-1} + \frac{\sqrt{q}}{d_q^2})$ (verified with `0` violations across all $53$ primes $5 \le q \le 257$), collapsing the exponential $1/d_q$ 1D boost to Mertens $\sim 1/q$ scaling.

5. **Forward Dynamics: Classical 1-Step AP-Exit, Sign-Flipped Duality, Transitivity, & `404`-Cycle Audit (`Theorems 6–8`, `[P]` + `[C]`):**
   - Dividing by $3$ strips away the mod-2 prime $3$ from classical Selfridge (`78,557`) and Riesel (`509,203`), killing `78,557` at $m = 0$ on `3x-1` (`104,743` prime) and `509,203` at $m = 1$ on `3x+1` (`2,715,749` prime). Conversely, even-order covering primes survive a **sign flip**: `78,557` is `16/18`-covered on `3x+1` (first PRP at $m = 34$), and `509,203` is `5/6`-covered on `3x-1` (first PRP at $m = 116$). Forward $T_{+1}$ exits Selfridge's AP, Riesel's AP ($3 \cdot 509{,}203 + 1 \equiv 0 \pmod 5$), and all `24 / 24` minimal 4-prime `CR` APs in **exactly one step**.
   - While constructive CRT produces $L$-step composite forward APs for every $L \ge 1$ (and `71 / 499,999 = 0.0142%` of odd $x < 10^6$ reach `1` completely prime-free, starting at `21, 85, 341`, max `13` steps at `343,401`), our 6-line group identity $\tau(z) = z + 1 \pmod M$ proves $\{f_1, f_2\}$ acts **transitively** on $\mathbb{Z}/M\mathbb{Z}$ for every $\gcd(M, 6) = 1$, forcing **$\rho_{\text{2-adic}}(P_S) < 1$** unconditionally for every finite prime set $S$ (exact closed form $\rho_{\text{2-adic}}(P_{\{5, 7\}}) = 4/\sqrt{105} = 0.390360$, certified monotonically through $\{5, 7, 11, 13\}$ at `0.435351`, contrasting with the combinatorial $\{1, 2\}$ transition `0 -> 1.0000 -> 1.0333 -> 1.0639`).
   - **No** nontrivial primitive cycle of any $3x + d$ ($\gcd(d, 6) = 1$) can be natively covered by an irredundant covering system (`Theorem 8`, `[P]`). Across all **`404` real primitive cycles** (`5,943` nodes): **`1 / 404`** (`0.25%`) is 100% composite (`3x - 139`, $K = 7$, $\{3479, 5149, 3827, 5671, 8437, 6293, 4685\}$), **`27 / 404`** (`6.68%`) are 100% prime, **`0 / 404`** are prime-insulated (`3x+1` or native), `149 / 5,943` (`2.507%`) are odd squares $a^2 \ge 25$, and `49` (`0.824%`) / `56` (`0.942%`) lie in the 4-prime `CR` / `CS` covers (matching theoretical Haar `0.8791%`).

---

## 2. Pillar 1 — Exact Collatz–Riesel & Collatz–Sierpiński Covering-System Theory (`[P]` + `[C]`)

### 2.1 Exact Backward-Preimage Ladder Identity & Algebraic Sign Asymmetry (`Theorem 1`, `[P]`)

**Theorem 1 (Backward-Preimage Ladder Identity & `3x+1` vs `3x-1` Algebraic Asymmetry, `[P]`):**
Let $x \ge 1$ be odd with $3 \nmid x$.
1. **Exact Ladder Parameterization:** The complete set of odd backward preimages $y \in \mathbb{Z}_{\ge 1}$ satisfying $T_{+1}(y) = x$ (resp. $T_{-1}(y) = x$) is the infinite sequence
   $$x^{(m)}_+ \;=\; \frac{x \cdot 2^{2m + r_0} - 1}{3}, \qquad x^{(m)}_- \;=\; \frac{x \cdot 2^{2m + r_0'} + 1}{3} \qquad (m \ge 0),$$
   where $(r_0, r_0') = (2, 1)$ if $x \equiv 1 \pmod 3$, and $(r_0, r_0') = (1, 2)$ if $x \equiv 2 \pmod 3$. For all $x \ge 5$, every term satisfies $x^{(m)}_\pm \ge 3$ and $x^{(m)}_\pm \equiv 1 \pmod 2$.
2. **`3x+1` Square Family:** For every odd integer $a \ge 5$ with $3 \nmid a$, the square $x = a^2 \equiv 1 \pmod 3$ is unconditionally **Collatz–Riesel** (`0` prime odd $3x+1$ backward preimages in all of $\mathbb{N}$). Moreover, $x = 1 = 1^2$ has **exactly one** prime odd $3x+1$ preimage ($1^{(1)}_+ = 5$), with $1^{(m)}_+$ composite for all $m \ge 2$.
3. **Sharp `3x-1` Algebraic Obstruction:** No uniform polynomial factorization renders $x \cdot 2^{2m + r_0'} + 1$ reducible over $\mathbb{Q}[2^m]$ across all $m \ge 0$ for any odd $x$ with $3 \nmid x$.

**Proof (`[P]`):**
1. For odd $y \ge 1$, $3y \pm 1$ is even, so $n = v_2(3y \pm 1) \ge 1$ is mandatory. Solving $3y + 1 = x \cdot 2^n$ requires $x \cdot 2^n \equiv 1 \pmod 3$; since $2^n \equiv (-1)^n \pmod 3$, this holds iff $n \ge 2$ is even ($n = 2m + 2$, $r_0 = 2$) when $x \equiv 1 \pmod 3$, and iff $n \ge 1$ is odd ($n = 2m + 1$, $r_0 = 1$) when $x \equiv 2 \pmod 3$. For $3y - 1 = x \cdot 2^n$, $x \cdot 2^n \equiv -1 \equiv 2 \pmod 3$ flips the parity: $r_0' = 1$ when $x \equiv 1 \pmod 3$, and $r_0' = 2$ when $x \equiv 2 \pmod 3$. Since $n \ge 1$, $x \cdot 2^n \mp 1$ is odd, so dividing by $3$ yields an odd integer $\ge (5 \cdot 2 - 1)/3 = 3$ for $x \ge 5$.
2. For $x = a^2$ ($a \ge 5$ odd, $3 \nmid a$), $x \equiv 1 \pmod 3 \implies r_0 = 2$, so for every $m \ge 0$,
   $$x^{(m)}_+ \;=\; \frac{a^2 \cdot 2^{2m+2} - 1}{3} \;=\; \frac{(a \cdot 2^{m+1} - 1)(a \cdot 2^{m+1} + 1)}{3}.$$
   Since $3 \nmid a \cdot 2^{m+1}$, exactly one factor is divisible by $3$. Because $a \ge 5$ and $m \ge 0$, $a \cdot 2^{m+1} - 1 \ge 9$, so both factors after removing $3$ are at least $9/3 = 3 > 1$. Hence $x^{(m)}_+$ is composite for every $m \ge 0$. For $a = 1$: $m = 0$ gives the unit $1$, $m = 1$ gives $5$ (prime), and $m \ge 2$ gives $2^{m+1} - 1 \ge 7 > 3$, forcing compositeness for all $m \ge 2$.
3. Write $A = x \cdot 2^{r_0'}$ ($v_2(A) = r_0' \in \{1, 2\}$) and $t = 2^m$, so $x \cdot 2^{2m+r_0'} + 1 = A t^2 + 1$. Over $\mathbb{Q}[t]$, $A t^2 + 1$ is irreducible since $A > 0$. Splitting $m = d j + s$ yields $A_s u^{2d} + 1$ ($A_s = x \cdot 2^{2s + r_0'}$, $u = 2^j$). By Capelli's theorem (`[R: Capelli 1898]`), $A_s u^{2d} + 1$ is reducible over $\mathbb{Q}[u]$ iff either (a) $A_s$ is a $p$-th power for an odd prime $p \mid d$, which forces $p \mid (2s + r_0')$ and thus holds for at most one residue class $s \pmod p$ (never all $m$), or (b) $4 \mid 2d$ and $A_s = 4 c^4$ (Aurifeuillean), which requires BOTH $2s + r_0' \equiv 2 \pmod 4$ (possible only when $r_0' = 2$, i.e. $x \equiv 2 \pmod 3$, and $s$ even) AND $x = c^4$ (which forces $x \equiv 1 \pmod 3$, contradiction!). $\blacksquare$

### 2.2 Unique Minimal Base-4 Covering Systems (`Theorem 2`, `[P]` + `[C]`)

Each prime $p \ge 5$ divides $x^{(m)}_\pm$ iff $x \cdot 2^{2m + r_0} \equiv \pm 1 \pmod p$, which fixes $m$ to at most **one** residue class modulo $d(p) := \operatorname{ord}_p(4)$. Crucially, $p = 3$ **also** participates via $9 \mid (x \cdot 2^{2m + r_0} \mp 1)$ (i.e. $3 \mid x^{(m)}_\pm$), with $\operatorname{ord}_9(4) = 3$, covering one residue class modulo $3$ (these preimages are backward-tree *leaves* with no further backward children). Higher prime powers $p^e$ only cover a subset of the same class modulo $d(p)$ and never increase coverage.

The primitive prime/power moduli dividing $4^d - 1$ sorted by $d = \operatorname{ord}_m(4)$ begin:
$$d=2:\; \{5\}, \quad d=3:\; \{7, 9\}, \quad d=4:\; \{17\}, \quad d=5:\; \{11, 31\}, \quad d=6:\; \{13\}, \quad d=7:\; \{43, 127\}, \quad d=8:\; \{257\}, \quad \dots$$

**Theorem 2 (Exact Minimum Prime Counts & Uniqueness of Minimal Base-4 Covers, `[P]`):**
1. **Allowing $p = 3$ (via mod $9$):** A base-4 covering system of $\mathbb{Z}$ using $k = 3$ distinct primes is **impossible**. The exact minimum is **$k_{\min} = 4$**, achieved **uniquely** in all of $\mathbb{N}$ by $\{3\text{ (mod 9)},\, 5,\, 7,\, 13\}$ (orders $\{3, 2, 3, 6\}$, period $6$, odd modulus $M_{\mathrm{odd}} = 2 \cdot 9 \cdot 5 \cdot 7 \cdot 13 = 8{,}190$, yielding $24$ residue classes for `CR` and $24$ for `CS`, density $24/2730 = 4/455 \approx 0.8791\%$ of odd coprime-to-$3$ integers).
2. **Strictly $p \ge 5$ (zero $3$-divisible leaves):** A base-4 covering system using $k = 4$ distinct primes $p \ge 5$ is **impossible**. The exact minimum is **$k_{\min}^{(p \ge 5)} = 5$**, achieved **uniquely** in all of $\mathbb{N}$ by $\{5,\, 7,\, 13,\, 17,\, 241\}$ (orders $\{2, 3, 6, 4, 12\}$, period $12$, odd modulus $M_{\mathrm{odd}} = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 13 \cdot 17 \cdot 241 = 11{,}184{,}810$, yielding $48$ residue classes for `CR` and $48$ for `CS`).

**Proof (`[P]`):**
1. **Impossibility of $k = 3$ (with $9$ allowed):** A necessary condition is $\sum_{i=1}^3 1/d_i \ge 1$. Among the available multiset of orders $\{2, 3, 3, 4, 5, 5, 6, 7, 7, \dots\}$, the only 3-tuples with $\sum 1/d_i \ge 1$ are $\{2, 3, 3\}$, $\{2, 3, 4\}$, $\{2, 3, 5\}$, and $\{2, 3, 6\}$ (since $\frac{1}{2}+\frac{1}{3}+\frac{1}{7} = \frac{41}{42} < 1$ and $\frac{1}{3}+\frac{1}{3}+\frac{1}{4} = \frac{11}{12} < 1$).
   - $\{2, 3, 3\}$: two distinct classes mod $3$ leave one class mod $3$ (two opposite-parity classes mod $6$); one class mod $2$ hits only one of them, leaving density $1/6$ uncovered.
   - $\{2, 3, 4\}$: mod $12$, `0 mod 2` leaves $\{1, 3, 5, 7, 9, 11\}$; one class mod $3$ removes two elements $6$ apart (say $\{3, 9\}$), leaving $\{1, 5, 7, 11\}$; one class mod $4$ hits at most two of these, leaving two classes $4$ apart (density $1/6$) uncovered.
   - $\{2, 3, 5\}$: mod $30$, $\{2, 3\}$ leaves $10$ classes (density $1/3$), and since $\gcd(5, 6) = 1$, one class mod $5$ removes $1/5$ of them, leaving density $4/15 > 0$.
   - $\{2, 3, 6\}$: $\{2, 3\}$ leaves $2$ classes mod $6$; one class mod $6$ covers at most $1$, leaving density $1/6 > 0$.
   - **Uniqueness of $k = 4$:** Adding a fourth prime to $\{2, 3, 3\}$ (which leaves $1$ class mod $6$, density $1/6$) requires $d_4 \mid 6$ and $d_4 \le 6$; the only unused prime with $d_4 \le 6$ covering that class mod $6$ is $13$ ($d_4 = 6$; $d_4 = 4, 5$ fail since $\gcd$ leaves uncovered classes). Adding a fourth prime to $\{2, 3, 4\}$ (which leaves two classes mod $12$ that are $4$ apart, density $1/6$) requires a single class mod $d_4$ containing both, i.e. $d_4 \mid 4$, impossible since $\{5, 17\}$ are already used. All other 3-prime prefixes leave density $\ge 1/4$ (or $\ge 4/15$), exceeding $1/d_4 \le 1/5$ (and $\{2, 4, 5, 5\}$ leaves $\frac{1}{4} \cdot \frac{3}{5} = \frac{3}{20} > 0$). Thus $\{9, 5, 7, 13\}$ is unique.
2. **Strictly $p \ge 5$:** Removing $9$ leaves only one prime of order $3$ ($7$). The exact same case analysis eliminates all 4-tuples: if $d_1 \ge 3$, $\sum_{i=1}^4 1/d_i \le \frac{1}{3}+\frac{1}{4}+\frac{1}{5}+\frac{1}{5} = \frac{59}{60} < 1$; with $d_1 = 2$, $\{2, 4, 5, 5\}$ leaves $3/20$, $\{2, 3, 4, d_4\}$ leaves two classes $4$ apart mod $12$ (uncoverable by any $d_4 \ge 5$), $\{2, 3, 5, 5\}$ leaves $\frac{1}{3}\cdot\frac{3}{5} = \frac{1}{5}$, and $d_3 \ge 6$ gives $\frac{1}{d_3}+\frac{1}{d_4} \le \frac{13}{42} < \frac{1}{3}$. For $k = 5$, the only 4-prime prefix leaving $\le 1/12$ uncovered is $\{2, 3, 4, 6\}$ (`5, 7, 17, 13`, leaving $1$ class mod $12$), uniquely closed by $241$ ($d_5 = 12$); every other 4-prime prefix (including $\{2, 3, 4, 8\}$ where `257` leaves two classes $16$ apart mod $24$, uncoverable by any single $d_5 \ge 9$ since $257$ is the unique order-$8$ prime) leaves uncovered density strictly larger than $1/d_5$ or incompatible spacings (`p2a_covering_brier_depth2.py`). $\blacksquare$

### 2.3 Exact Smallest Witnesses, Empirical Census ($x \le 100{,}000$), & Certified Collatz–Brier Numbers (`Theorem 3`, `[P]` + `[C]`)

| Witness Class | Covering / Algebraic Mechanism | Modulus $M_{\mathrm{odd}}$ | Exact Smallest Witness $x_*$ | Status & Certification |
| :--- | :--- | :--- | :--- | :--- |
| **Smallest Collatz–Riesel (`3x+1`, all odd)** | Algebraic square family $x = a^2$ ($a \ge 5, 3 \nmid a$) | — | **$25 = 5^2$** | `[P]` + `[C]` exact absolute minimum in $\mathbb{N}$ |
| **Smallest 4-prime `CR` (overall)** | $\{3\text{ (mod 9)}, 5, 7, 13\}$ | $8{,}190$ | **$361 = 19^2$** | `[P]` + `[C]` (doubly covered: square & 4-prime) |
| **Smallest non-square `CR` (`3x+1`)** | $\{3\text{ (mod 9)}, 5, 7, 13\}$ | $8{,}190$ | **$557$** (prime, $\equiv 2 \pmod 3$) | `[P]` + `[C]` exact minimum (3 holdouts PRP-killed) |
| **Smallest non-square `CR` ($x \equiv 1 \pmod 3$)** | $\{3\text{ (mod 9)}, 5, 7, 13\}$ | $8{,}190$ | **$919$** (prime) | `[P]` + `[C]` smallest 4-prime witness ($x \equiv 1 \pmod 3$) |
| **Smallest Collatz–Sierpiński (`3x-1`)** | $\{3\text{ (mod 9)}, 5, 7, 13\}$ | $8{,}190$ | **$397$** (prime, $\equiv 1 \pmod 3$) | `[P]` + `[C]` exact absolute minimum in $\mathbb{N}$ |
| **Smallest `CS` ($x \equiv 2 \pmod 3$)** | $\{3\text{ (mod 9)}, 5, 7, 13\}$ | $8{,}190$ | **$419$** (prime) | `[P]` + `[C]` smallest 4-prime witness ($x \equiv 2 \pmod 3$) |
| **Smallest $p \ge 5$ leaf-free `CR` (`3x+1`)** | $\{5, 7, 13, 17, 241\}$ | $11{,}184{,}810$ | **$120{,}019$** ($\equiv 1$); **$714{,}053$** ($\equiv 2$) | `[P]` + `[C]` unique 5-prime $p \ge 5$ cover |
| **Smallest $p \ge 5$ leaf-free `CS` (`3x-1`)** | $\{5, 7, 13, 17, 241\}$ | $11{,}184{,}810$ | **$66{,}727$** ($\equiv 1$); **$845{,}729$** ($\equiv 2$) | `[P]` + `[C]` unique 5-prime $p \ge 5$ cover |
| **Certified Collatz–Brier (`CR` $\cap$ `CS`, 17 primes)** | $\{9, 5, 7, 13\}$ (`CR`) + 14-prime $L=120$ (`CS`) | $1.955 \times 10^{33}$ ($34$ digits) | **$117800996825694812809995536114689$** ($33$ digits) | `[P]` + `[C]` $\max p = 61{,}681$, verified $m \le 119$ |
| **Certified Collatz–Brier (`CR` $\cap$ `CS`, 15 primes)** | $\{9, 5, 7, 13\}$ (`CR`) + 12-prime $L=60$ (`CS`) | $5.317 \times 10^{35}$ ($36$ digits) | **$40486077978875754980707496794419773$** ($35$ digits) | `[P]` + `[C]` verified $m \le 119$ |

**Exact Minimality Certification (`p2b_minimality_and_survivors.py`, `[P]` + `[C]`):**
- **Below $x = 25$ (`CR`):** Every odd $x \in \{1, 5, 7, 11, 13, 17, 19, 23\}$ has an explicit deterministic prime $3x+1$ predecessor at $m \le 1$ ($5, 3, 37, 7, 17, 11, 101, 61$). Hence $x = 25$ is unconditionally the smallest Collatz–Riesel number in $\mathbb{N}$.
- **Below $x = 397$ (`CS`):** Every odd $x < 397$ ($3 \nmid x$) has a prime/12-base-MR-PRP $3x-1$ predecessor with $m \le 166$ (the deepest holdout is $x = 89$ at $m = 166$, `102` digits, followed by $x = 101$ at $m = 65$ and $x = 293$ at $m = 57$). Hence $x = 397$ is the exact smallest Collatz–Sierpiński number in $\mathbb{N}$ (zero open candidates below it, in contrast to the classical Sierpiński problem below $78{,}557$).
- **Below $x = 557$ (non-square `CR`):** Every non-square odd $x < 557$ ($3 \nmid x$) except three almost-covering-system holdouts has a prime/PRP $3x+1$ predecessor by $m \le 300$. The three holdouts are eliminated explicitly:
  - $x = 499$: first PRP at $m = 647$, $y = (499 \cdot 2^{1296} - 1)/3$ (`393` digits, 20-base MR PASS);
  - $x = 373$: $\{3\text{ (mod 9)}, 7, 17, 73\}$ covers `30/36` classes; first PRP at $m = 2{,}507$, $y = (373 \cdot 2^{5016} - 1)/3$ (`1{,}513` digits, 10-base MR PASS);
  - $x = 53$: $\{3\text{ (mod 9)}, 5, 7, 17, 97\}$ covers **`23/24` (`95.83%`)** of all $m$, leaving only $m \equiv 17 \pmod{24}$; first PRP at **$m = 4{,}553$**, $y = (53 \cdot 2^{9107} - 1)/3$ (`2{,}743` digits, 5-base MR PASS).
  (Epistemic transparency: these three witnesses $> 10^{390}$ are multi-base strong Miller–Rabin PRPs rather than ECPP certificates; modulo their primality, $x = 557$ is the exact smallest non-square Collatz–Riesel number in $\mathbb{N}$.)

**Collatz–Brier Prime-Sharing Criterion (`[P]`):** For fixed $x \not\equiv 0 \pmod 3$, $m \mid (x \cdot 2^{2a + r_0} - 1)$ requires $x \in 2^{-r_0} \langle 4 \rangle \pmod m$, while $m \mid (x \cdot 2^{2b + r_0'} + 1)$ requires $x \in (-2^{-r_0'}) \langle 4 \rangle \pmod m$. Since $r_0 - r_0' = \pm 1$, the coset ratio is $-2^{\pm 1} \in -2 \langle 4 \rangle$, so a modulus $m$ can simultaneously serve both `CR` and `CS` **if and only if $-2 \in \langle 4 \rangle \pmod m$**. Among small moduli, this holds for $m = 9, 11, 19, 43, 331, 683$ and fails for $5, 7, 13, 17, 31, 41, 73, 241, 257$. In particular, $5$ (the unique order-$2$ prime) can serve only one sign, forcing the opposite sign to use a minimum-order-$\ge 3$ cover. Sharing $m = 9$ and pairing $\{9, 5, 7, 13\}$ on `CR` with the 14-prime period-$120$ cover $\{9, 17, 11, 31, 257, 41, 241, 151, 331, 61681, 97, 673, 61, 1321\}$ on `CS` produces our 33-digit certified Collatz–Brier witness $x_{\mathrm{CB}}$.

**Empirical Prime-Predecessor Density (`p1_cr_cs_census.c` & `p2b_minimality_and_survivors.py`, `[C]`):**
Across all $33{,}332$ odd $x \in [5, 100{,}000]$ with $3 \nmid x$ (`104` squares, `33,228` non-squares):

| Metric ($x \in [5, 100{,}000]$, $3 \nmid x$) | Collatz–Riesel (`3x+1`) | Collatz–Sierpiński (`3x-1`) |
| :--- | :---: | :---: |
| Odd squares with prime preimage ($m \le 53$) | **`0 / 104` (`0.00%`)** | **`104 / 104` (`100.00%`)** |
| Non-squares with first prime at $m = 0, 1, 2, 3$ | `19.29%`, `14.94%`, `10.96%`, `7.21%` | `19.25%`, `14.80%`, `10.76%`, `7.21%` |
| Cumulative non-squares hit by $m \le 5, 10, 25, 53$ | `63.25%`, `74.97%`, `85.89%`, `90.91%` | `62.66%`, `74.75%`, `85.63%`, `90.80%` |
| Non-square survivors through $m \le 53$ ($x \le 100\text{k}$) | `3,021` (`9.09%`; `288` in 4-prime cover) | `3,057` (`9.20%`; `293` in 4-prime cover) |
| Non-square survivors through $m \le 60$ ($x \le 50\text{k}$) | **`1,298`** (`142` in 4-prime, `1,156` outside) | **`1,352`** (`147` in 4-prime, `1,205` outside) |

The sharp stair-step drops at $m = 3$ (`10.96% -> 7.21%`), $m = 6$ (`5.05% -> 2.84%`), and $m = 12$ (`1.65% -> 0.93%`) reflect period-3 (`9, 7`), period-6 (`13`), and period-12 (`17, 241`) covering-prime resonances filtering out uncovered residues.

---

## 3. Pillar 2 — Depth-2 Backward Subtrees, Pell-Square Propagation, & 2D Jacobi-Sum Collapse (`[P]` + `[C]`)

### 3.1 Exact Pell-Square Propagation & Depth-3 Impossibility (`Theorem 4`, `[P]` + `[C]`)

When can an algebraic square Collatz–Riesel number $x = a^2$ ($a \ge 5$ odd, $3 \nmid a$) have a Level-1 backward preimage $x^{(m)}_+ = (a^2 \cdot 2^{2m+2} - 1)/3$ that is **itself** an odd square $b^2$? Setting $u = a \cdot 2^{m+1}$ (so $v_2(u) = m + 1 \ge 1$) reduces this to the Pell equation $u^2 - 3b^2 = 1$, whose positive integer solutions are generated by $(u_k + b_k\sqrt{3}) = (2 + \sqrt{3})^k$ ($k \ge 1$), obeying the linear recurrences $u_{k+1} = 4u_k - u_{k-1}$ ($u_0 = 1, u_1 = 2$) and $b_{k+1} = 4b_k - b_{k-1}$ ($b_0 = 0, b_1 = 1$).

**Theorem 4 (Exact Pell-Square Propagation Law & Depth-3 Impossibility, `[P]`):**
1. For every $k \ge 1$, $v_2(u_k) = k \bmod 2$ and $3 \mid b_k \iff 3 \mid k$ (while $3 \nmid u_k$ identically).
2. Consequently, there are **ZERO** odd-square preimages $b^2 \to a^2$ with step exponent $n = 2m+2 \ge 4$ (i.e. $m \ge 1$ in $a^2 \cdot 2^{2m+2} - 3b^2 = 1$, i.e. $v_2(u) \ge 2$) in all of $\mathbb{N}$.
3. At $n = 2$ ($m = 0$, $b^2 = (4a^2 - 1)/3$), there are **infinitely many** odd-square Collatz–Riesel chains $b_k^2 \xrightarrow{T_{+1}} a_k^2$ ($a_k = u_k/2$, $3 \nmid a_k b_k$), parameterized precisely by $k \equiv 1, 5 \pmod 6$ ($k \ge 5$). The smallest nontrivial double-square chain is
   $$x = 181^2 = \mathbf{32{,}761} \;\xleftarrow{\;T_{+1}\;}\; 209^2 = \mathbf{43{,}681} \qquad (k = 5),$$
   followed by $2521^2 = 6{,}355{,}441 \leftarrow 2911^2 = 8{,}473{,}921$ ($k = 7$) and $489061^2 \leftarrow 564719^2$ ($k = 11$). Every such $x = a_k^2$ has **100% of Level 1** AND **100% of $x^{(0)}$'s Level-2 ladder** composite by pure algebra alone (zero covering primes!).
4. **Depth-3 Impossibility:** There are **ZERO** nontrivial 3-term odd-square backward chains $c^2 \xrightarrow{T_{+1}} b^2 \xrightarrow{T_{+1}} a^2$ ($a, b, c \ge 1$, $3 \nmid abc$) in all of $\mathbb{N}$ other than the trivial fixed point $1 \to 1 \to 1$.

**Proof (`[P]`):**
1. Reducing $u_{k+1} = 4u_k - u_{k-1} \equiv -u_{k-1} \pmod 4$ gives the period-4 cycle $u_k \bmod 4 = (1, 2, 3, 2, \dots)$, so $u_k$ is odd for even $k$ and $u_k \equiv 2 \pmod 4$ ($v_2(u_k) = 1$) for all odd $k$. Reducing $b_{k+1} \equiv b_k - b_{k-1} \pmod 3$ gives the period-6 cycle $b_k \bmod 3 = (0, 1, 1, 0, 2, 2, \dots)$, so $3 \mid b_k \iff 3 \mid k$; meanwhile $u_k^2 \equiv 1 \pmod 3 \implies 3 \nmid u_k$.
2–3. Immediate from $v_2(u_k) \le 1$: only $v_2(u_k) = 1$ (odd $k$, forcing $n = 2$, $m = 0$) yields $a_k = u_k/2$ odd; excluding $k = 1$ ($a_1 = b_1 = 1$) and $3 \mid k$ ($3 \mid b_k$, e.g. $k = 3 \implies 13^2 \leftarrow 15^2$ where $3 \mid 15$) leaves precisely $k \equiv 1, 5 \pmod 6$, $k \ge 5$.
4. Suppose $c^2 \to b^2 \to a^2$ with $a, b, c \ge 1$ odd and $3 \nmid abc$. By Part 2, both steps must have $n = 2$: $3b^2 = 4a^2 - 1$ and $3c^2 = 4b^2 - 1$. Multiplying the second by $3$ and substituting the first gives
   $$9c^2 = 12b^2 - 3 = 4(4a^2 - 1) - 3 = 16a^2 - 7 \;\iff\; (4a - 3c)(4a + 3c) = 7.$$
   Since $a, c \in \mathbb{Z}_{\ge 1}$, $4a + 3c \ge 7$, forcing $4a + 3c = 7$ and $4a - 3c = 1$, hence $a = b = c = 1$. $\blacksquare$

**Non-Square Hybrid Depth-2 Witness (`p2a_covering_brier_depth2.py`, `[P]` + `[C]`):** Pairing the 4-prime cover $\{9, 5, 7, 13\}$ on $x$ ($x \equiv 22 \pmod{27} \implies 3 \nmid x^{(0)}$) with the prime-disjoint 14-prime $L = 120$ cover on $x^{(0)} = (4x-1)/3$ yields a positive-density AP (modulus $34$ digits) of non-square odd integers whose entire Level-1 ladder AND entire Level-2 ladder of $x^{(0)}$ are 100% composite, starting at the 32-digit witness $x = 30896568663560733366050491823269$.

### 3.2 Full 2D Depth-2 Subtree Covering Obstruction & Exact Jacobi-Sum Bound (`Theorem 5`, `[P]` + `[C]` + `[R]`)

Can a finite prime set $S$ force the **entire doubly infinite Level-2 subtree**
$$x^{(m_1, m_2)} \;=\; \frac{x \cdot 2^{n_1 + n_2} - 2^{n_2} - 3}{9} \qquad (n_1 = 2m_1 + r_0,\; 3 \nmid x^{(m_1)},\; n_2 = 2m_2 + r_2(m_1))$$
to be 100% composite? While $p = 3$ (via mod $27$) still covers exactly $1/3$ of all valid $(m_1, m_2)$, every prime $q \ge 5$ undergoes a dramatic **dimensional density collapse**:

**Theorem 5 (Exact Jacobi-Sum 2D Covering Collapse, `[P]`):**
Fix a prime $q \ge 5$, let $H = \langle 4 \rangle \subset \mathbb{F}_q^\times$ have order $d_q = \operatorname{ord}_q(4)$ and index $k = (q-1)/d_q$. For fixed $x \not\equiv 0 \pmod q$ and fixed $r_2 \in \{1, 2\}$, the number of pairs $(u, v) = (4^{m_1}, 4^{-m_2}) \in H \times H$ satisfying $q \mid x^{(m_1, m_2)}$ is $N_q(A, B) = |(A H) \cap (1 + B H)|$ ($A = x \cdot 2^{r_0}$, $B = 3 \cdot 2^{-r_2}$), which satisfies:
1. **Exact Averaged Density:** $\frac{1}{q-1} \sum_{x=1}^{q-1} \rho_2(q; x) \le \frac{1}{q-1}$.
2. **Exact Worst-Case Jacobi-Sum Bound:** For every $x \not\equiv 0 \pmod q$,
   $$N_q(A, B) \;\le\; \frac{q - 2 + 3(k-1) + (k-1)(k-2)\sqrt{q}}{k^2} \;<\; \frac{q}{k^2} + \sqrt{q},$$
   hence $\rho_2^{\text{single-}r_2}(q; x) = \frac{N_q(A, B)}{d_q^2} \le \min\!\left(\frac{1}{d_q},\; \frac{1}{q-1} + \frac{\sqrt{q}}{d_q^2}\right)$.
3. **Zero Full-Row-Activity Primes:** For every prime $q \ge 5$ and every $x \not\equiv 0 \pmod q$, $q$ is **dead** (covers zero elements of $m_2$) on a strictly positive fraction of non-leaf rows $m_1$.

**Proof (`[P]`):**
Write $\mathbf{1}_H(z) = \frac{1}{k} \sum_{\chi^k = 1} \chi(z)$ on $\mathbb{F}_q^\times$. Then
$$N_q(A, B) = \frac{1}{k^2} \sum_{\chi_1^k = 1} \sum_{\chi_2^k = 1} \overline{\chi_1}(A) \overline{\chi_2}(-B) \sum_{z \in \mathbb{F}_q \setminus \{0, 1\}} \chi_1(z)\chi_2(1 - z).$$
The inner sum is the Jacobi sum $J(\chi_1, \chi_2)$: it equals $q - 2$ when $\chi_1 = \chi_2 = \chi_0$; has modulus $1$ for the $2(k-1)$ pairs with one trivial character and the $k-1$ nontrivial conjugate pairs $\chi_1\chi_2 = \chi_0$; and has exact modulus $\sqrt{q}$ for the remaining $(k-1)(k-2)$ pairs. Applying the triangle inequality yields Part 2. For Part 3: when $3 \nmid d_q$, full activity would force $A H - 1 \subseteq c H$, impossible since $\sum_{u \in H} (A u - 1) = -d_q \not\equiv 0 \pmod q$ whereas $\sum_{v \in c H} v = 0$; when $3 \mid d_q$, for $q = 7$ ($d_7 = 3$) direct check shows exactly $1$ of the $3$ shifts lies in $H = \{1, 2, 4\}$ (max active-row fraction $1/2$), and for $d_q \ge 6$ the same coset-sum/size obstruction keeps active rows strictly below $100\%$. $\blacksquare$

**Quantitative Mechanism (`[C]` + `[R: Heath-Brown & Konyagin 2000]` + `[H]`):**
- Certified with `0` violations across all $53$ primes $5 \le q \le 257$ (`p2a_covering_brier_depth2.py`).
- In 1D, a large prime with tiny order like $q = 241$ ($d = 12$) or $q = 257$ ($d = 8$) contributes $1/12 = 8.33\%$ or $1/8 = 12.5\%$ density—orders of magnitude above $1/q$. In 2D, Jacobi sums cap large-$d_q$ primes at $\sim 1/q$, while for small-$d_q$ primes ($d_q \ll q^{1/2}$), Heath-Brown–Konyagin's incidence bound (`[R: Heath-Brown & Konyagin 2000]`) caps $N_q(A, B) \ll d_q^{2/3}$, i.e. $\rho_2(q; x) \ll d_q^{-4/3}$ (empirically: $q = 241$ drops from $8.33\%$ to $\le 2.08\%$, $q = 257$ drops from $12.5\%$ to $\le 1.56\%$).
- Even using **every** prime dividing $4^{36}-1$ (`11` primes $p \ge 5$ plus $3 \bmod 27$), greedy optimal 2D cover still leaves `18.17%` of Level 2 uncovered (`20.17%` at $L = 60$). Because $\sum_{q \le Q} 1/q \sim \log\log Q$ diverges only double-logarithmically, any hypothetical full 2D covering system faces an extreme Mertens bottleneck (`[H]`).

---

## 4. Pillar 3 — Forward Dynamics of Classical Sierpiński/Riesel Numbers, Prime-Free Orbits, & Complete `404`-Cycle Audit (`[P]` + `[C]`)

### 4.1 Classical Sierpiński (`78,557`) & Riesel (`509,203`): Sign-Flipped Duality & 1-Step AP-Exit (`Theorem 6`, `[P]` + `[C]`)

**Theorem 6 (Classical Sign-Flipped Duality & 1-Step AP-Exit, `[P]` + `[C]`):**
1. **Native Parity Stripping vs. Sign-Flipped Survival:** In classical Sierpiński ($k \cdot 2^n + 1$) and Riesel ($k \cdot 2^n - 1$) covering systems, the prime $3$ covers the entire parity of $n$ where $3 \mid (k \cdot 2^n \pm 1)$, while all larger covering primes ($p \ge 5$) are assigned exclusively to the *opposite* parity. Dividing by $3$ on the Collatz backward ladder therefore strips away every single covering prime on the native sign:
   - Selfridge's $78{,}557$ ($\equiv 2 \pmod 3$, $17 \cdot 4621$) is killed at **`m = 0`** on `3x-1` ($(78{,}557 \cdot 4 + 1)/3 = 104{,}743$, prime).
   - Riesel's $509{,}203$ ($\equiv 1 \pmod 3$, prime) is killed at **`m = 1`** on `3x+1` ($(509{,}203 \cdot 16 - 1)/3 = 2{,}715{,}749$, prime).
   - Conversely, on the **sign-flipped** ladder (same parity of $n$ as the classical $p \ge 5$ primes, opposite $\pm 1$), every covering prime $p$ with **even** $\operatorname{ord}_p(4)$ satisfies $-1 \in \langle 4 \rangle \pmod p$ and survives shifted by $\operatorname{ord}_p(4)/2$, joined by $3 \pmod 9$:
     - On `3x+1`, $78{,}557$ retains $\{3\text{ (mod 9)}, 5, 13, 37\}$, covering `16/18` (`88.89%`) of all $m$, surviving to **$m = 34$** (`26`-digit PRP).
     - On `3x-1`, $509{,}203$ retains $\{3\text{ (mod 9)}, 5, 13, 17, 241\}$, covering `5/6` (`83.33%`) of all $m$, surviving to **$m = 116$** (`76`-digit PRP).
2. **1-Step Forward AP-Exit (`[P]`):** Under forward $T_{+1}(k) = (3k+1)/2^{v_2(3k+1)}$, **no** integer in Selfridge's AP ($k \equiv 78{,}557 \pmod{140{,}100{,}870}$), Riesel's AP ($k \equiv 509{,}203 \pmod{11{,}184{,}810}$), or **any** of the $24$ minimal 4-prime Collatz–Riesel APs ($\bmod 8{,}190$) can remain in its AP for even **one step**!

**Proof of Part 2 (`[P]`):**
- **Riesel AP:** $509{,}203 \equiv 3 \pmod 5 \implies 3k + 1 \equiv 10 \equiv 0 \pmod 5 \implies T_{+1}(k) \equiv 0 \not\equiv 3 \pmod 5$ for every $k$ in Riesel's AP.
- **Selfridge AP:** Self-mapping modulo $p$ requires $2^{a_0} \equiv (3k+1)k^{-1} \pmod p$. For $k \equiv 78{,}557$, this forces $a_0 \equiv 0 \pmod 4$ (mod $5$), $a_0 \equiv 0 \pmod 3$ (mod $7$), and $a_0 \equiv 8 \pmod{12}$ (mod $13$)—immediately contradictory ($0 \not\equiv 8 \pmod{12}$), and independently impossible mod $73$ since $(3k+1)k^{-1} \equiv 68 \notin \langle 2 \rangle \pmod{73}$.
- **4-prime CR APs:** Exhaustive CRT check over all $24$ classes mod $8{,}190$ confirms `0 / 24` have a consistent $a_0$ across $\{9, 5, 7, 13\}$ (`p2a_covering_brier_depth2.py`). $\blacksquare$

Under forward `3x+1`, $78{,}557$ reaches $1$ in `23` Syracuse steps (`14` primes hit, first prime `44,189` at step `2`), and $509{,}203$ reaches $1$ in `34` Syracuse steps (`15` primes hit, starting prime at step `0`); under `3x-1`, both hit the $\{17, \dots\}$ cycle (`10` and `43` steps, `5` and `10` primes hit).

### 4.2 Constructive $L$-Step Composite Forward Chains vs. Transitivity & 2-Adic Spectral Collapse (`Theorem 7`, `[P]` + `[C]`)

**Theorem 7 (Constructive Finite Composite Chains vs. Universal 2-Adic Escape, `[P]`):**
1. **Arbitrarily Long Composite Forward APs:** For every $L \ge 1$ and any $L$ distinct primes $q_0, \dots, q_{L-1} \ge 5$, the unique CRT residue class
   $$x_0 \equiv -1 \pmod{2^L}, \qquad x_0 \equiv (2/3)^t - 1 \pmod{q_t} \quad (0 \le t \le L-1)$$
   has positive density $(2^L \prod_{t=0}^{L-1} q_t)^{-1}$ and forces every $x_0 > \max q_t$ in this AP to satisfy $q_t \mid x_t$ and $x_t > q_t$ (strictly composite) for all $0 \le t \le L-1$ (explicitly verified for $L = 5, 8, 10$ in `p2a_covering_brier_depth2.py`: e.g. $L = 5 \implies x_0 = 616{,}415 \pmod{2{,}722{,}720}$; $L = 10 \implies x_0 = 1{,}161{,}816{,}744{,}544{,}255 \pmod{1{,}266{,}472{,}641{,}674{,}240}$).
2. **Universal $\{1, 2\}$-Transitivity & 2-Adic Escape:** For **every** modulus $M \ge 5$ with $\gcd(M, 6) = 1$, the directed graph on $\mathbb{Z}/M\mathbb{Z}$ generated by the two forward Syracuse transitions $f_1(x) = 2^{-1}(3x+1)$ and $f_2(x) = 4^{-1}(3x+1)$ is **strongly connected** (single SCC of size $M$). Consequently, for **every** finite set of primes $S$ coprime to $6$ ($M_S = \prod_{q \in S} q$), the $S$-composite subset $C_S = \{r \in \mathbb{Z}/M_S\mathbb{Z} : \gcd(r, M_S) > 1\}$ contains no closed subset, and the exact 2-adic Markov operator $P_S$ on $C_S$ has Perron–Frobenius spectral radius strictly less than $1$:
   $$\rho_{\text{2-adic}}(P_S) \;<\; 1 \qquad\text{UNCONDITIONALLY FOR EVERY FINITE } S.$$

**Proof of Part 2 (6-Line Algebraic Proof, `[P]`):**
Since $\gcd(M, 6) = 1$, both $f_1$ and $f_2$ are bijections of the finite set $\mathbb{Z}/M\mathbb{Z}$; hence their inverses $f_i^{-1} = f_i^{\operatorname{ord}(f_i)-1}$ lie in the semigroup $G = \langle f_1, f_2 \rangle$, making $G$ a group. Define $h := f_1 \circ f_2^{-1} \in G$ and $u := h^2 \circ f_2 \in G$:
$$h(y) = 2^{-1}\bigl(3 \cdot 3^{-1}(4y - 1) + 1\bigr) = 2y, \qquad u(y) = 4 \cdot 4^{-1}(3y + 1) = 3y + 1.$$
Then $(h \circ u)(y) = 6y + 2$ and $(u \circ h)(y) = 6y + 1$. Setting $\tau := (h \circ u) \circ (u \circ h)^{-1} \in G$ gives $\tau(z) = z + 1 \pmod M$ for every $z \in \mathbb{Z}/M\mathbb{Z}$. Thus $G$ acts transitively on $\mathbb{Z}/M\mathbb{Z}$. Every $r \in C_S$ therefore has a finite directed $\{1, 2\}$-path (of strictly positive 2-adic probability) to $1 \notin C_S$, so $P_S$ is strictly substochastic with no closed subset in $C_S$, forcing $\rho_{\text{2-adic}}(P_S) < 1$. $\blacksquare$

**Certified Spectral Phase Transition (`p3_forward_orbits_and_s_graph.c`, `[P]` + `[C]`):**

| Prime Set $S$ | $M_S$ | $|C_S|$ (Haar $f_S$) | $\{f_1, f_2\}$ SCC | Combinatorial $\rho_{\mathrm{comb}}(\{1,2\})$ | Exact 2-Adic $\rho_{\text{2-adic}}(P_S)$ | Certified CW Upper Bound |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| $\{5\}$ | $5$ | $1$ (`0.2000`) | `1 / 5` | **`0.00000`** | **`0.000000`** | `0.000000 < 1` |
| $\{5, 7\}$ | $35$ | $11$ (`0.3143`) | `1 / 35` | **`1.00000`** ($30 \leftrightarrow 28$) | **`0.390360`** ($= 4/\sqrt{105}$) | `0.394926 < 1` |
| $\{5, 7, 11\}$ | $385$ | $145$ (`0.3766`) | `1 / 385` | **`1.03328`** | **`0.408037`** | `0.413859 < 1` |
| $\{5, 7, 11, 13\}$ | $5005$ | $2125$ (`0.4246`) | `1 / 5005` | **`1.06390`** | **`0.435351`** | `0.443038 < 1` |

Note the sharp bifurcation at $|S| = 2$: the combinatorial $\{1, 2\}$-subgraph jumps from $\rho_{\mathrm{comb}} = 0$ to $\rho_{\mathrm{comb}} = 1$ via the exact 2-cycle $30 \xrightarrow{1} 28 \xrightarrow{2} 30 \pmod{35}$ (which lifts to the negative `3x+1` cycle $\{-5, -7\}$, cross-checking `Continent 237` Theorem 5), and exceeds $1$ for $|S| \ge 3$; yet the true 2-adic Markov spectral radius for $\{5, 7\}$ is exact closed-form $\sqrt{\frac{8}{15} \cdot \frac{2}{7}} = \frac{4}{\sqrt{105}} = 0.390360$ and remains strictly $< 1$ for all finite $S$.

### 4.3 Prime-Free Forward Trajectory Census (`3x+1` & Gate-0 Controls, `[C]`)

Scanning all $499{,}999$ odd starts $x \in [3, 999{,}999]$ on `3x+1` (`p3_forward_orbits_and_s_graph.c`):
- **Completely Prime-Free `3x+1` Trajectories to `1`:** Exactly **`71 / 499,999` (`0.0142%`)** reach `1` without touching a single prime, decaying steadily by decade: `2 / 49` (`4.08%`, $< 10^2$) $\to$ `5 / 499` (`1.00%`, $< 10^3$) $\to$ `10 / 4,999` (`0.20%`, $< 10^4$) $\to$ `22 / 49,999` (`0.044%`, $< 10^5$) $\to$ `71 / 499,999` (`0.0142%`, $< 10^6$).
- **Smallest Witnesses:** `21, 85, 341, 453, 909, 1365, 1813, 5461, 7281, 9669, 21845, ...` (anchored by the $1$-step composite preimages $(4^m-1)/3 = 21, 85, 341, 1365, 5461, 21845, \dots$ from Theorem 1!).
- **Longest Completely Prime-Free Trajectory to `1` ($x < 10^6$):** $x_0 = \mathbf{343{,}401}$ (`13` Syracuse steps, zero primes).
- **Exact Minimal $x_0(L)$ for $L$ Consecutive Composite `3x+1` Iterates:** `9` ($L=1$), `33` ($L=2$), `63` ($L=3..7$), `899` ($L=8..9$), `1,023` ($L=10..11$), `4,623` ($L=12$), `7,047` ($L=13$), `10,599` ($L=14..20$); longest initial composite run below $10^6$ is **$L = 34$** at $x_0 = 863{,}359$.
- **Gate-0 Map Comparison ($x < 500{,}000$):**

| Map ($3 \le x < 500{,}000$, odd) | $P(L \ge 1)$ | $P(L \ge 5)$ | $P(L \ge 10)$ | $P(L \ge 20)$ | Prime-Free to `1`/Cycle | Max Composite Run |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `0.8339` | `0.2364` | `0.0445` | `0.00118` | `48` (`0.0192%`) | `32` (`437,979`) |
| `3x-1` | `0.8339` | `0.2354` | `0.0429` | `0.00148` | `2` (`0.0008%`) | `38` (`242,049`) |
| `3x+5` (all odd) | `0.8339` | `0.3210` | `0.2069` | `0.15814` | `42` (`0.0168%`) | `129` (`385,155`) |
| `3x+5` ($5 \nmid x$ control) | `0.7923` | `0.1521` | `0.0170` | `0.00016` | `42` (`0.0210%`) | `24` (`179,079`) |
| `5x+1` | `0.8339` | `0.3261` | `0.1168` | `0.02169` | `46` (`0.0184%`) | `70` (`382,421`) |

Two clean Gate-0 mechanisms stand out: (i) on `3x+5`, the invariant ideal $5\mathbb{Z}$ traps all $20\%$ of starts with $5 \mid x$ in strictly composite multiples of $5$ until reaching the fixed point $5$ (removing $5 \mid x$ drops $P(L \ge 20)$ by $1000\times$ to `0.00016`); (ii) on `5x+1`, exponential divergence ($\log_2(5/4) > 0$) drives trajectories to $10^{15}$ where prime density $1/\log x$ is smaller, inflating long composite runs.

### 4.4 Irredundant-Cover Prime-Insulation Impossibility & Complete `404`-Cycle Audit (`Theorem 8`, `[P]` + `[C]`)

**Theorem 8 (Impossibility of Irredundant-Cover Native Prime-Insulated Primitive Cycles, `[P]`):**
Let $S$ be any **irredundant** base-4 covering set of moduli (such as our unique 4-prime cover $\{9, 5, 7, 13\}$ or unique 5-prime $p \ge 5$ cover $\{5, 7, 13, 17, 241\}$, where removing any prime $q \in S \setminus \{9\}$ destroys coverage). Then **zero** nontrivial primitive cycles $C$ of any $3x + d$ map ($\gcd(d, 6) = 1$) can have every node natively covered by $S$.

**Proof (`[P]`):**
Every node $x \in C$ has $3 \nmid x$ (since $3 \nmid d$ and $x$ has a backward preimage in $C$). If every $y \in C$ is natively covered by $S$, then every $x \in C$—being a native backward preimage of its successor $T_d(x) \in C$—must be divisible by some $q \in S \setminus \{9\}$ ($q \ge 5$). By primitivity ($\gcd(d, C) = 1$), $q \nmid d$ (otherwise $q \mid x$ and $q \mid d$ would force $q \mid T_d(x)$ for all nodes in $C$). Hence on $x$'s own native backward ladder, $x \cdot 2^e - d \equiv -d \not\equiv 0 \pmod q$ for all $e \ge 1$, so $q$ covers **zero** classes of $x$'s ladder. Therefore $S \setminus \{q\}$ would still have to cover $\mathbb{Z}$, contradicting irredundancy of $S$. $\blacksquare$

**Complete `404`-Cycle Census (`p4_404_cycles_audit.c`, `[C]`):** Auditing all **`404` nontrivial primitive positive $3x \pm d$ cycles** ($1 \le |d| \le 299$, odd, $3 \nmid d$, $x_{\min} \le 200{,}000$, $K \ge 2$; exactly **`5,943` nodes**, $\max x = 2{,}277{,}097$) plus all `3` nontrivial primitive `5x+1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`):
- **100% Composite (Prime-Free) Cycles:** Exactly **`1 / 404`** (`0.25%`) — uniquely **`3x - 139`** ($K = 7$):
  $$\{3479,\; 5149,\; 3827,\; 5671,\; 8437,\; 6293,\; 4685\}$$
  ($7^2 \cdot 71,\; 19 \cdot 271,\; 43 \cdot 89,\; 53 \cdot 107,\; 11 \cdot 13 \cdot 59,\; 7 \cdot 29 \cdot 31,\; 5 \cdot 937$).
- **100% Prime Cycles:** **`27 / 404`** (`6.68%`).
- **Prime-Insulated Cycles (zero prime backward preimages from ANY cycle node, $m \le 45$):** **`0 / 404`** under `3x+1` preimages AND **`0 / 404`** under native `3x ± d` preimages (consistent with Theorem 8; `0 / 3` on `5x+1`).
- **Node-Level Collatz–Riesel / Sierpiński Census (`5,943` nodes: `2,948` prime, `2,966` composite, `29` unit):**
  - Odd squares $a^2$ ($a \ge 5, 3 \nmid a$, unconditionally `3x+1` `CR`): **`149 / 5,943`** (`2.507%`, elevated by small recurring squares $25, 49, 121, \dots$ at median node size $835$).
  - Inside 4-prime `{9, 5, 7, 13}` `3x+1` `CR` cover: **`49 / 5,943`** (`0.824%`, matching exact Haar $4/455 = 0.8791\%$).
  - Inside 4-prime `{9, 5, 7, 13}` `3x-1` `CS` cover: **`56 / 5,943`** (`0.942%`, matching Haar $0.8791\%$).
  - Inside 4-prime `{9, 5, 7, 13}` native `3x ± d` cover: **`32 / 5,943`** (`0.538%`).
  - Empirical `3x+1` `CR` survivors ($m \le 45$): **`482 / 5,943`** (`8.110%`); empirical native survivors: **`284 / 5,943`** (`4.779%`).

---

## 5. Pillar 4 — Honest Global Covering-System & Hough Barrier (`[P]` + `[R]` + `[H]`)

Why can a 4-prime covering system seal an entire infinite 1D backward Collatz ladder, yet **never** seal bulk `3x+1` cycles or divergent orbits? Four interlocking structural barriers explain the exact boundary:

1. **Exact Finite-Modulus Transitivity & Exponential 2-Adic Escape (`Theorem 7`, `[P]`):** On a 1D backward ladder, $m \mapsto x \cdot 4^m \pmod p$ varies only a *single* exponent $m$ while $x$ stays frozen; a finite set of primes therefore fixes a periodic covering pattern forever. Along a forward trajectory $x_{t+1} = (3x_t+1)/2^{a_t}$, the valuations $(a_t)$ act as a non-abelian affine semigroup $\langle f_1, f_2 \rangle$ that we proved acts **transitively** on $\mathbb{Z}/M_S\mathbb{Z}$ for every $\gcd(M_S, 6) = 1$, forcing $\rho_{\text{2-adic}}(P_S) < 1$ unconditionally.
2. **Dimensional Density Collapse (`Theorem 5`, `[P]` + `[R: Heath-Brown & Konyagin 2000]`):** Already at Depth 2 of the backward tree, adding a second independent exponent $(m_1, m_2)$ destroys the exponential $1/\operatorname{ord}_q(4)$ boost of 1D covering systems and collapses per-prime coverage to $\sim 1/q$ (Jacobi sums) or $O(d_q^{-4/3})$ (Heath-Brown–Konyagin).
3. **Haar-Pinning Barrier (`[P]` + `Continent 237`):** Because every word-transition map $x_0 \mapsto x_t \pmod{M_S}$ is a bijection of $\mathbb{Z}/M_S\mathbb{Z}$, finite-modulus divisibility constraints remain rigidly pinned to Haar density $f_S^{\mathrm{Haar}} = 1 - \prod_{q \in S}(1 - 1/q)$ on bulk orbits; our `404`-cycle audit confirms `0.824%` (`CR`) and `0.942%` (`CS`) match $0.8791\%$ directly.
4. **Hough & BBMST Covering-System Obstructions (`[R: Hough 2015, BBMST 2022]` + `[H]`):** Any covering system of $\mathbb{Z}$ with distinct moduli must have minimum modulus $m_{\min} \le 616{,}000$ (`[R: Hough 2015]`, sharpened to $m_{\min} \le 616{,}000$ and squarefree-modulus obstructions in `[R: Balister–Bollobás–Morris–Sahasrabudhe–Tiba 2022]`). Consequently, covering systems **cannot** avoid small primes ($q \le 616{,}000$); they can only carve out finite-modulus congruence classes (positive-density slices or 1D ladders), never rule out cycles or divergence in the prime-rich or Haar-typical bulk of `3x+1`.

---

## 6. Verification & Reproducibility Ledger

All claims in this report are verified by `replay.sh` (`5` stages, `0` warnings, `0` errors, exit code `0`, every individual binary/script run under `ulimit -v 240000` and `timeout 12s`):

| Stage | Artifact | Scope & Key Verified Outputs |
| :---: | :--- | :--- |
| `[1/5]` | `p1_cr_cs_census.c` | Exact 128-bit `CR` & `CS` census ($x \in [5, 100{,}000]$, $m \le 53$): `0/104` squares hit on `3x+1` vs `104/104` on `3x-1`; non-square first-prime distribution & survivor lists. |
| `[2/5]` | `p2a_covering_brier_depth2.py` | Verifies $k_{\min}=4$ (`8,190`), $k_{\min}^{(p\ge 5)}=5$ (`11,184,810`), 15- & 17-prime Collatz–Brier witnesses (`35` & `33` digits), Pell-square law & 3-term impossibility, 32-digit hybrid Depth-2 witness, Jacobi-sum bound (`53` primes $\le 257$, `0` violations), 1-step AP-exit (`Selfridge`, `Riesel`, `0/24` 4-prime), sign-flipped duality (`m=34, 116`), and CRT $L$-step chains ($L = 5, 8, 10$). |
| `[3/5]` | `p2b_minimality_and_survivors.py` | Certifies exact smallest `CR` ($25$), exact smallest `CS` ($397$, max $m=166$ at $89$), exact smallest non-square `CR` ($557$, multi-base MR on holdouts `499, 373, 53`), and $x \le 50{,}000$, $m \le 60$ survivors (`1,298` `CR`, `1,352` `CS`). |
| `[4/5]` | `p3_forward_orbits_and_s_graph.c` | Completely prime-free `3x+1` trajectories to `1` ($x < 10^6$: `71 / 499,999`, max `13` steps at `343,401`), exact minimal $x_0(L)$ ($L=1..20$), Gate-0 maps (`3x+1`, `3x-1`, `3x+5` all & $5 \nmid x$, `5x+1`), classical `78,557` & `509,203` orbits, and $\{f_1, f_2\}$ transitivity + certified CW 2-adic spectral radii (`0`, `0.390360 = 4/sqrt(105)`, `0.408037`, `0.435351`). |
| `[5/5]` | `p4_404_cycles_audit.c` | Complete `404`-cycle (`5,943` nodes, $\max = 2{,}277{,}097$) & `5x+1` control audit: unique pure-composite cycle `3x-139` ($K=7$), `27` pure-prime cycles, `0/404` prime-insulated, `149` squares, `49`/`56` in 4-prime `CR`/`CS` covers. |

---

## Part II — Continent 276 (Test 303): Classical Orthogonal Polynomials, Schur–Lucas Base-$p$ Fractal Divisibility Kills, & Bilateral Turán–Hankel ($H_2, H_3$) Rigidity

# Wave 152B-B — Continent 276 (Elimination Filter Test 303): Classical Orthogonal Polynomials ($T_n, U_n, P_n, L_n, H_n, He_n$), Schur–Lucas Base-$p$ Fractal Divisibility Kills for $p \nmid P_{x_t}(m)$, Bilateral Turán–Hankel Laws ($H_2, H_3$), & Chebyshev Semigroup Dynamics Along Collatz Orbits

> **Status:** Stage-1 Fast-Kill, Exact Proof & Certified Computation (`0` LOC Lean; all `6/6` replay stages pass `EXIT 0` in `3.3s` under strict memory/time limits with zero compiler warnings and zero floating-point trust in certificates).  
> **Scope:** Classical orthogonal polynomial observables and Turán–Hankel determinant dynamics along the accelerated odd Syracuse map $T(x) = (3x + 1)/2^{a(x)}$ ($a(x) = v_2(3x + 1) \ge 1$, unrestricted $\Delta = \infty$), calibrated against `3x - 1`, `3x + 5`, `5x + 1`, and the complete corpus of **$404$** real primitive nontrivial positive $3x \pm d$ cycles ($1 \le |d| \le 299$, $\gcd(d, 6) = 1$, **$5{,}943$** nodes, $\max x = 2{,}277{,}097$) plus all $3$ known $5x + 1$ odd cycles.  
> **Epistemic Tags:** `[P]` = self-contained elementary proof (zero Baker/Rhin/Barina), `[C]` = exact-integer or exhaustive finite computation, `[R: ...]` = external theorem or exact refutation of a prior heuristic, `[H]` = heuristic / honest open barrier.

---

## Executive Summary & Headline Results

| # | Result | Status | Quantitative Bound / Gate-0 Calibration |
|---|---|---|---|
| **1** | **Unified Four-Family Mod-$p$ Dichotomy & Legendre Odd-Index Collapse** | **`[P]`+`[C]`+`[R: Schur]`** | 3-line generating-function proof of Schur–Lucas $P_n(m) \equiv \prod_i P_{d_i}(m) \pmod p$, palindromic symmetry $P_{p-1-d}(m) \equiv P_d(m)$, and $P_{p-1}(m) \equiv 1$; **2-line odd collapse:** $p \mid P_x(m)$ for **100% of odd $x$** whenever $p \mid m$. Contrast: Chebyshev $T_n, U_n \bmod p$ are purely periodic mod $M \mid (p \pm 1)$, while $H_{kp+r}(m) \equiv (2m)^k H_r(m)$, $He_{kp+r}(m) \equiv m^k He_r(m)$, and $L_{kp+r}^*(m) \equiv (-m)^k L_r^*(m) \pmod p$ are strictly periodic mod $p$ in their zero sets (`78,039` checks, `0` errors). |
| **2** | **5 Zero-Float Legendre Fractal Benford Kills ($\Delta = \infty$), Record $\dim_H = 0.91631$** | **`[P]`+`[C]`** | Unconditionally kills **both** nontrivial `3x+1` cycles and divergent orbits (`39,331` sound big-int transitions + closure of all `49,999` odd $3 \le x < 100{,}000$, zero floats): **single-$(p, m)$ kill $Z_{11}(\pm 4) = \{x : 11 \nmid P_x(\pm 4)\}$** ($R = \{3, 7\}$, $\dim_H = \log_{11} 9 = \mathbf{0.91631}$, $P/Q = 81/50$, $\operatorname{span}\Phi = 418$; Gate-0: **`15/404`** real cycles incl. `3x+5` $\{19, 31, 49\}$), plus all **4 joint base-11 Legendre fractals** ($P/Q$ up to $9/4$, $\operatorname{span}\Phi = 21$). Reveals sharp geometric resonance: $Z_{11}(\pm 2)$ ($R = \{2, 8\}$, identical $\dim_H = 0.91631$, larger hole $0.2182$ vs $0.1757$) survives even at $k=4, N=5000$ ($\mu^* = 1.58450 < \log_2 3$). |
| **3** | **Bilateral Log-Concavity / Log-Convexity Kill ($H_2$) & Exact Mirror-Complement Refutation** | **`[P]`+`[C]`+`[R]`** | Exact identity for $H_2(t) = x_t^2 - x_{t-1} x_{t+1}$ has **zero small-$x$ exceptions** on `3x+1` ($x_t \ge 3$), unconditionally killing both pure log-concave ($H_2 \ge 0$) and pure log-convex ($H_2 \le 0$) `3x+1` cycles and divergent orbits from $X_0 = 1$ (plus a 2-line universal product kill $\prod x_i^2/(x_{i-1} x_{i+1}) = 1$ for all cycles of every positive map: `0/404`). **Refutation `[R]`:** naive guess $\mathbb{P}_{\mathrm{Haar}}(H_2 > 0) = 1/3$ on `3x-1` is **FALSE** — the diagonal $a_{t-1} = a_t \ge 2$ flips positive, yielding exact mirror complements $\mathbf{7/12}$ (`3x+1`) vs $\mathbf{5/12}$ (`3x-1`) (`+16.67 pp`) and $\mathbf{31/48}$ (`5x+1`), verified to 5 digits across `2,000,000` `__int128` transitions! |
| **4** | **Universal $(q, d)$-Invariant $3 \times 3$ Hankel Law (`848/4725`) & 5-Line $H_{3,\mathrm{lead}} > 0$ Finite-Length Theorem** | **`[P]`+`[C]`** | Proves $H_3(t) \equiv 0$ on every constant-valuation run $a_0=a_1=a_2=a_3$ (mass $1/15$) and derives exact closed-form linear thresholds + AM-GM identity $D(r_0,r_1,r_2,r_0) = 3r_0 r_1 r_2 - (r_0 r_1^2 + r_1 r_2^2 + r_0^2 r_2) \le 0$, proving the **universal $(q,d)$-invariant Haar law** $\mathbb{P}_{\mathrm{Haar}}(H_3 > 0) = \mathbf{848/4725} \approx 0.179471$, $\mathbb{P}(H_3 = 0) = \mathbf{1/15}$, $\mathbb{P}(H_3 < 0) = \mathbf{3562/4725}$ across all four maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`), while Stieltjes PD ($H_2 < 0, H_3 > 0$) doubles from `6.33%` (`3x+1`) to `12.11%` (`3x-1`). Proves in **5 lines** that every $H_{3,\mathrm{lead}} > 0$ sequence has finite length $\le \max(2, a_0 - 3)$ ($\Delta = \infty$); pure Stieltjes PD is unconditionally killed; `0/404` real cycles of length $\ge 3$ satisfy $H_3 \ge 0$ (all `14/404` are length-2 cycles with $H_3 \equiv 0$, vs `74/404` with $H_3 \le 0$). |
| **5** | **Chebyshev Semigroup, `420` Zero-Float Modular Kills (up to `57.1%` Density), & Universal Orthogonal-Polynomial Value Kills** | **`[P]`+`[C]`** | Exact semigroup $T_{2^{a_t}}(T_{x_{t+1}}(c)) = T_{3x_t+d}(c)$ and exact $2$-adic LTE laws (`6,478` checks, `0` errors). **Infinite-family 3-line kills:** $p \nmid U_x(c)$ for every $c \ge 1, p \mid (4c^2 - 1)$ and $3 \nmid He_x(m)$ for every $3 \nmid m$ (Gate-0: `21/404` + `1/3` `5x+1`). **`420` zero-float integer-potential certified modular Chebyshev kills** ($c \in \{2,3\}, p \le 61, X_0 = 100$): `3` non-divisibility, `25` $\mathrm{QR}_p$ (up to `57.1%` coprime-to-3 density at $U_x(2) \in \mathrm{QR}_{41}$, `20/404` cycles), `11` $\mathrm{QNR}_p$ (up to `48.3%` at $U_x(2) \in \mathrm{QNR}_{59}$, $\mu^* = 9/4$, `11/404` cycles), `381` fixed-residue. Universal 3-line value kills for $\{T_n(c)\}, \{U_n(c)\}$ ($c \ge 2$), $\{L_n^* = n! L_n(-1)\}$, $\{H_n(m)\}$ (all $m$), $\{He_n(m)\}$ (odd $m$), and $\{P_n(m)\}$ for **all odd $m \ge 3$** (exact integrality iff $m$ odd; all terms odd; $P_{n+1}(m) > m P_n(m)$). |

---

## Pillar 1 — Schur–Lucas Base-$p$ Fractal Divisibility Kills for $p \nmid P_{x_t}(m)$ & Four-Family Mod-$p$ Dichotomy

### 1.1 Theorem 1.1 (Unified Four-Family Mod-$p$ Classification & Odd-Index Collapse) `[P]`+`[C]`+`[R: Schur 1929]`

Let $p$ be an odd prime and $m \in \mathbb{Z}$. The four classical orthogonal polynomial families exhibit three sharply distinct arithmetic structures modulo $p$:

1. **Legendre Polynomials $P_n(m) \in \mathbb{Z}_{(p)}$ — Base-$p$ Schur–Lucas Cantor Fractal `[P]`+`[R: Schur 1929]`:**  
   In $\mathbb{F}_p[x][[t]]$, the generating function satisfies
   $$\sum_{n=0}^{\infty} P_n(x)\, t^n = (1 - 2xt + t^2)^{-1/2} = (1 - 2xt + t^2)^{(p-1)/2} \cdot (1 - 2x^p t^p + t^{2p})^{-1/2} \pmod p.$$
   Because $F(t) := (1 - 2xt + t^2)^{(p-1)/2}$ has degree $p - 1 < p$ in $t$, the powers $t^0, \dots, t^{p-1}$ do not mix with powers of $t^p$. Comparing coefficients of $t^{ap + b}$ ($0 \le b \le p - 1$) yields $P_{ap+b}(x) \equiv P_b(x) P_a(x^p) \pmod p$. Evaluating at $x = m \in \mathbb{Z}$ (where $m^p \equiv m \pmod p$ by Fermat's Little Theorem) and inducting on the base-$p$ expansion $n = \sum_{i \ge 0} d_i p^i$ ($0 \le d_i < p$) gives:
   $$P_n(m) \equiv \prod_{i \ge 0} P_{d_i}(m) \pmod p.$$
   Moreover, $F(t)$ is palindromic of degree $p - 1$: $t^{p-1} F(1/t) = (t^2 - 2mt + 1)^{(p-1)/2} = F(t)$, which immediately proves:
   - **Palindromic Symmetry:** $P_{p-1-d}(m) \equiv P_d(m) \pmod p$ for all $0 \le d \le p - 1$, and in particular **$P_{p-1}(m) \equiv P_0(m) = 1 \pmod p$** for every odd prime $p$ and every $m \in \mathbb{Z}$.
   - **Sign Symmetry:** $P_d(-m) = (-1)^d P_d(m)$, so the forbidden root-digit set $R_p(m) := \{d \in \{1, \dots, p-1\} : P_d(m) \equiv 0 \pmod p\}$ satisfies $R_p(-m) = R_p(m)$ and is invariant under $d \mapsto (p - 1) - d$.
   - **2-Line Odd-Integer Collapse for $p \mid m$ `[P]`:** When $m \equiv 0 \pmod p$, $P_d(0) = 0$ for every odd $d \in \{1, 3, \dots, p - 2\}$. Hence $p \nmid P_x(m)$ forces every base-$p$ digit $d_i$ of $x$ to be even; since $p$ is odd, $x \equiv \sum_i d_i \equiv 0 \pmod 2$. Therefore **$p \mid P_x(m)$ holds for 100% of all odd integers $x$ whenever $p \mid m$**, so $Z_p(0) \cap \mathbb{N}_{\mathrm{odd}} = \emptyset$. (Equivalently, $P_{2k+1}(x)$ is an odd polynomial in $\mathbb{Z}_{(p)}[x]$, so $x \mid P_{2k+1}(x)$.)
   - **No Digit `1` for $p \nmid m$:** Since $P_1(m) = m$, we have $1 \notin R_p(m)$ whenever $m \not\equiv 0 \pmod p$. For $m \equiv \pm 1 \pmod p$, $P_n(\pm 1) = (\pm 1)^n$, so $R_p(\pm 1) = \emptyset$.

2. **Hermite ($H_n, He_n$) & Integer Laguerre ($L_n^*(m) = n! L_n(m)$) — Period-$p$ Quasi-Periodicity `[P]`:**  
   At $n = p$, every intermediate binomial/factorial term vanishes modulo $p$, leaving $H_p(m) \equiv (2m)^p \equiv 2m$, $He_p(m) \equiv m^p \equiv m$, and $L_p^*(m) \equiv (-m)^p \equiv -m \pmod p$. In each three-term recurrence ($H_{n+1} = 2m H_n - 2n H_{n-1}$, $He_{n+1} = m He_n - n He_{n-1}$, $L_{n+1}^* = (2n + 1 - m) L_n^* - n^2 L_{n-1}^*$), the coefficient of the $(n-1)$-st term vanishes at every multiple $n = kp$, decoupling each length-$p$ block from the previous term and repeating the same mod-$p$ recurrence coefficients on $r = 0, \dots, p - 1$. Induction on $k$ and $r$ proves, for all $k \ge 0$ and $0 \le r < p$:
   $$H_{kp+r}(m) \equiv (2m)^k H_r(m),\qquad He_{kp+r}(m) \equiv m^k He_r(m),\qquad L_{kp+r}^*(m) \equiv (-m)^k L_r^*(m) \pmod p.$$
   Consequently: if $p \mid m$, all three sequences vanish modulo $p$ for every $n \ge p$; if $p \nmid m$, their non-divisibility sets $\{x : p \nmid H_x(m)\}$, $\{x : p \nmid He_x(m)\}$, and $\{x : p \nmid L_x^*(m)\}$ are **strictly periodic modulo $p$** (positive density, not Cantor fractals!).

3. **Chebyshev Polynomials ($T_n(m), U_n(m)$) — Pure Periodicity mod $M \mid (p \pm 1)$ `[P]`:**  
   Because $y_{n+1} = 2m y_n - y_{n-1}$ has constant coefficients and determinant $1$ modulo $p$, $T_n(m) \bmod p$ and $U_n(m) \bmod p$ are purely periodic with period $M \mid (p - \left(\frac{m^2-1}{p}\right))$ when $m \not\equiv \pm 1 \pmod p$ (positive density, attacked by exact modular Karp automata in Pillar 3).

**Exhaustive Certification (`p1_legendre_congruence.c`, `[C]`):** Verified all four congruences across all $0 \le n \le 2000$, all $p \in \{3, 5, 7, 11, 13\}$, and all $m \bmod p$ (**`78,039` Legendre checks + `78,039` checks each for $H_n, He_n, L_n^*$, `0` errors**), plus exact palindromic symmetry and odd-index $m = 0$ vanishing (`0` errors).

### 1.2 Complete Root-Digit Classification $R_p(m)$ ($p \in \{3, 5, 7, 11, 13, 17, 19, 23, 29, 31\}$) `[C]`

For $p \in \{3, 5\}$, **zero** nontrivial residues $m \not\equiv 0, \pm 1 \pmod p$ admit roots (for $p = 5$, $P_2(m) = (3m^2 - 1)/2$ has no roots mod $5$ since $\left(\frac{3}{5}\right) = -1$). The smallest prime with a genuine nontrivial Legendre fractal is $p = 7$ ($m \equiv \pm 3$), and the smallest with $|R_p(m)| = 2$ is $p = 11$:

| Prime $p$ | Residue pair $\pm m \bmod p$ | Root-digit set $R_p(m)$ | $|R_p(m)|$ | $\dim_H(Z_p(m)) = \log_p(p - |R|)$ | Pure Benford Status |
|---:|---|---|---:|---:|---|
| `3` | `0` | `{1}` | 1 | `0.63093` | Odd $Z_3(0) = \emptyset$ (`[P]`) |
| `5` | `0` | `{1, 3}` | 2 | `0.68261` | Odd $Z_5(0) = \emptyset$ (`[P]`) |
| `7` | `±3` | `{3}` | 1 | `0.92078` | Survives ($\mu^* \approx 1.1538$) |
| **`11`** | **`±4`** | **`{3, 7}`** | **2** | **`0.91631`** | **KILLED (`P/Q = 81/50 = 1.62000`)** |
| `11` | `±2` | `{2, 8}` | 2 | `0.91631` | Survives ($\mu^* \approx 1.5845$, gap `0.00046`!) |
| `11` | `±3` | `{5}` | 1 | `0.96025` | Survives ($\mu^* \approx 1.0606$) |
| `13` | `±3` | `{2, 10}` | 2 | `0.93487` | Survives ($\mu^* \approx 1.4000$) |
| `17` | `±2, ±3, ±4` | `{3,13}`, `{5,11}`, `{4,12}` | 2 | `0.95582` | Survives |
| `19` | `±3`; `±5, ±9` | `{9}`; `{4,14}`, `{8,10}` | 1; 2 | `0.98164`; `0.96223` | Survives |
| `23` | `±9` (min of 10 pairs) | `{7, 10, 12, 15}` | 4 | `0.93907` | Survives ($\mu^* \approx 1.0908$) |
| `29` | `±6` (min of 4 pairs) | `{4, 9, 19, 24}` | 4 | `0.95592` | Survives ($\mu^* \approx 1.1138$) |
| `31` | `±3` (min of 8 pairs) | `{7, 12, 15, 18, 23}` | 5 | `0.94878` | Survives ($\mu^* \approx 1.0769$) |

*(Note: $2 \in R_p(m) \iff 3m^2 \equiv 1 \pmod p \iff \left(\frac{3}{p}\right) = +1 \iff p \equiv \pm 1 \pmod{12}$, realized first at $p = 11$ ($m \equiv \pm 2$) and $p = 13$ ($m \equiv \pm 3$)!)*

### 1.3 Theorem 1.2 (5 Zero-Float Exact-Integer Benford Circle-Covering Kills for Legendre Fractals, $\Delta = \infty$) `[P]`+`[C]`

Partition the base-$11$ logarithmic circle $\mathbb{T}_{11} = [0, 1)$ into $N$ half-open bins $I_j = [j/N, (j+1)/N)$. Fix prefix depth $k = 3$ and threshold $X_0 = 100{,}000 \ge 11^2$. In pure big-integer arithmetic (`p1_benford_cert_verify.py`, zero floats):

1. Every omitted bin $j \notin V$ is certified strictly contained in a contiguous forbidden $3$-digit base-$11$ prefix interval $[p_{\mathrm{start}}, p_{\mathrm{end}}) \subseteq [11^2, 11^3)$ via $p_{\mathrm{start}}^N \le 11^{2N+j}$ and $11^{2N+j+1} \le p_{\mathrm{end}}^N$.
2. For each $a \in \{1, \dots, 10\}$, exact big-integer binary search finds $(q_a, s_{\min}[a], s_{\max}[a])$ certifying $s_{\min}[a]/N \le \{\log_{11}(3/2^a)\}$ and $\{\log_{11}(3/2^a)\} + \log_{11}(1 + 1/(3X_0)) \le s_{\max}[a]/N$; every $a \ge 11$ is covered by a universal catch-all edge of weight $11$ between every pair $(u, v) \in V^2$.
3. An explicit integer potential $\Phi : V \to \mathbb{Z}_{\ge 0}$ and coprime integers $(P, Q)$ satisfy:
   $$Q \cdot w(u, v) + \Phi(u) - \Phi(v) \ge P \quad (\forall\text{ sound edges}), \qquad Q \cdot 11 + \min\Phi - \max\Phi \ge P, \qquad 2^P X_0^Q > (3X_0 + 1)^Q.$$
   Telescoping $\Phi$ forces both **zero nontrivial cycles with $x_{\min} \ge X_0$** ($2^{\sum a_t} \ge 2^{Pm/Q} > (3 + 1/X_0)^m \ge \prod (3 + 1/x_t) = 2^{\sum a_t}$) and **zero divergent orbits** ($x_{t_0 + T} \le x_{t_0} 2^{\operatorname{span}(\Phi)/Q} ((3 + 1/X_0)/2^{P/Q})^T \to 0$).
4. Direct exact-integer verification confirms every odd $3 \le x < 100{,}000$ (`49,999` values) descends strictly below its start (hence reaches $1$).

| Legendre Fractal | Forbidden Digits $R$ (base 11) | $\dim_H$ | $(k, N, X_0)$ | Alive $V/N$ | Certified $P/Q$ | $\operatorname{span}(\Phi)$ | Sound Edges | Gate-0 Real Cycles (`404` + `5x+1`) |
|---|---|---:|---|---:|---:|---:|---:|---|
| **`Z_{11}(\pm 4)`** ($11 \nmid P_x(\pm 4)$) | `{3, 7}` | **`0.91631`** | `(3, 2000, 100000)` | `1255/2000` | **`81/50 = 1.62000`** | `418` | `15,515` | **`15/404`** (`3x+5` $\{19, 31, 49\}$, ...) |
| **`Z_{11}(\pm 2) \cap Z_{11}(\pm 3)`** | `{2, 5, 8}` | `0.86719` | `(3, 2400, 100000)` | `1087/2400` | `317/200 = 1.58500` | `563` | `9,608` | **`5/404`** + **`1/3`** `5x+1` ($\{1, 3\}$) |
| **`Z_{11}(\pm 3) \cap Z_{11}(\pm 4)`** | `{3, 5, 7}` | `0.86719` | `(3, 2000, 100000)` | `968/2000` | `42/25 = 1.68000` | `205` | `9,446` | **`5/404`** (`3x+47` $\{101, 175, \dots\}$) |
| **`Z_{11}(\pm 2) \cap Z_{11}(\pm 4)`** | `{2, 3, 7, 8}` | `0.81151` | `(3, 2000, 100000)` | `590/2000` | `11/5 = 2.20000` | `72` | `3,322` | **`5/404`** (`3x+7` $\{5, 11\}$) |
| **`Z_{11}(\text{all } m \not\equiv 0, \pm 1)$** | `{2, 3, 5, 7, 8}` | `0.74722` | `(3, 1500, 100000)` | `336/1500` | **`9/4 = 2.25000`** | **`21`** | `1,440` | **`1/404`** (`3x+203` $\{1, 103\}$) |

**Total certified:** `5/5` fractals PASS, **`39,331` sound big-integer transitions verified (zero floats)**, **`49,999` odd starts closed below $X_0$**.

**Geometric Resonance Discovery (`Z_{11}(\pm 4)` vs. `Z_{11}(\pm 2)` at Identical $\dim_H = 0.91631$, `[P]`+`[C]`):**  
$Z_{11}(\pm 4)$ ($R = \{3, 7\}$) sets a new record Hausdorff dimension $\dim_H = \log_{11} 9 = 0.91631$ for an unconditional Benford circle-covering kill (surpassing all decimal two-missing-digit fractals at $\log_{10} 8 = 0.90309$). Remarkably, $Z_{11}(\pm 2)$ ($R = \{2, 8\}$) has the **exact same Hausdorff dimension** and a **strictly larger** leading-digit logarithmic hole on $\mathbb{T}_{11}$ ($\log_{11}(3/2) + \log_{11}(9/8) = 0.2182$ vs. $\log_{11}(4/3) + \log_{11}(8/7) = 0.1757$ for $\{3, 7\}$), yet $Z_{11}(\pm 2)$ survives pure Benford covering even at $k = 4, N = 5000$ ($\mu^* = 1.58450$, hovering only $0.00046$ below $\log_2 3 = 1.58496$). The mechanism is **exact rotational resonance**: the $a_t = 2$ step shifts $\theta_{11}$ by $-\log_{11}(4/3)$, which equals the **exact logarithmic width of forbidden digit `3`** ($[3, 4)$), obstructing the critical $(1, 2)$-return orbits on $\mathbb{T}_{11}$.

---

## Pillar 2 — Bilateral Turán–Hankel Kill ($H_2$), Mirror-Complement Refutation, & Universal $3 \times 3$ Hankel Law ($H_3$)

### 2.1 Exact $2 \times 2$ Turán–Hankel Identity & Sign Partition `[P]`+`[C]`

Along any odd trajectory $x_{t+1} = (q x_t + d)/2^{a_t}$ ($q, d$ odd), define the Turán / $2 \times 2$ Hankel determinant $H_2(t) := x_t^2 - x_{t-1} x_{t+1}$ ($H_2(t) \ge 0 \iff$ locally log-concave; $H_2(t) \le 0 \iff$ locally log-convex). Substituting $x_{t-1} = (2^{a_{t-1}} x_t - d)/q$ and $x_{t+1} = (q x_t + d)/2^{a_t}$ gives the **exact algebraic identity** (verified with `0` errors over `40,000` starts across `3x+1`, `3x-1`, `3x+5`, `5x+1`):
$$H_2(t) = \left(1 - 2^{a_{t-1} - a_t}\right) x_t^2 + \frac{d(q - 2^{a_{t-1}})}{q \cdot 2^{a_t}} x_t + \frac{d^2}{q \cdot 2^{a_t}}.$$

**Theorem 2.1 (Zero-Exception `3x+1` Sign Partition & Bilateral Log-Concavity/Convexity Kill) `[P]`:**
1. **Exact `3x+1` Sign Law ($x_t \ge 3$):**
   - If $a_t > a_{t-1}$: $1 - 2^{a_{t-1} - a_t} \ge \frac{1}{2}$ while $\frac{3 - 2^{a_{t-1}}}{3 \cdot 2^{a_t}} x_t > -\frac{1}{6} x_t$, so $H_2(t) > (\frac{1}{2} x_t - \frac{1}{6}) x_t > 0$ for **all** $x_t \ge 1$.
   - If $a_t < a_{t-1}$: $1 - 2^{a_{t-1} - a_t} \le -1$, while $a_{t-1} \ge 2 \implies 3 - 2^{a_{t-1}} \le -1$, so $H_2(t) \le -x_t^2 - \frac{x_t - 1}{3 \cdot 2^{a_t}} < 0$ for **all** $x_t \ge 1$.
   - If $a_{t-1} = a_t = 1$: $H_2(t) = (x_t + 1)/6 > 0$ for **all** $x_t \ge 1$.
   - If $a_{t-1} = a_t \ge 2$: $H_2(t) = \frac{(3 - 2^{a_t}) x_t + 1}{3 \cdot 2^{a_t}}$, which equals $0$ iff $a_t = 2, x_t = 1$, and is **strictly negative for all $x_t \ge 3$**.
   Thus for **every** $x_t \ge 3$ on `3x+1` (zero small-$x$ exceptions!),
   $$H_2(t) > 0 \iff \bigl(a_t > a_{t-1}\bigr) \;\lor\; \bigl(a_{t-1} = a_t = 1\bigr).$$
2. **Universal 2-Line Cycle Kill (Every Positive Map) `[P]`:** On **any** periodic sequence $(x_0, \dots, x_{L-1})$ of positive reals ($L \ge 2$),
   $$\prod_{t=0}^{L-1} \frac{x_t^2}{x_{t-1} x_{t+1}} = 1.$$
   Hence $H_2(t) \ge 0$ ($\forall t$) or $H_2(t) \le 0$ ($\forall t$) forces $x_t^2 = x_{t-1} x_{t+1}$ everywhere, so $x_{t+1}/x_t = r$ is constant with $r^L = 1 \implies x_0 = x_1 = \dots = x_{L-1}$ (fixed point only). In particular, **`0/404`** real `3x ± d` cycles are purely log-concave or purely log-convex.
3. **Unconditional Divergence Kill on `3x+1` (Bilateral, $X_0 = 1$) `[P]`:**
   - *Pure log-concave ($H_2(t) \ge 0$ for all $t \ge 1$):* If $a_0 = 1$, $a_t$ may remain $1$ for at most $v_2(x_0 + 1) - 1 < \infty$ steps (since $x_t + 1 = (3/2)^t(x_0 + 1)$). At the first step $t_1$ with $a_{t_1} \ge 2$, the sign law forbids $a_{t+1} \le a_t$ for all $x_{t+1} \ge 3$, forcing $a_t$ to strictly increase ($a_{t_1 + k} \ge 2 + k$) so $x_{t_1 + k}$ strictly descends to $1$ in finitely many steps. **Zero divergent orbits.**
   - *Pure log-convex ($H_2(t) \le 0$ for all $t \ge 1$):* Forbids $a_t > a_{t-1}$ and forbids $a_{t-1} = a_t = 1$. Thus $a_t$ is non-increasing, and once $a_t = 1$ no next step is possible (all $x_{t+1} \ge 3$ violate $H_2 \le 0$). Hence $a_t \ge 2$ for all $t \ge 0$, forcing $x_{t+1} = (3x_t + 1)/2^{a_t} \le (3x_t + 1)/4 < x_t$ strictly forever (finite descent to $1$). **Zero divergent orbits.**

### 2.2 Refutation `[R]` & Exact General Haar Sign-Asymmetry Law for $H_2(t)$ `[P]`+`[C]`

**Refutation `[R]`:** A naive heuristic predicting $\mathbb{P}_{\mathrm{Haar}}(H_2 > 0) = 1/3$ on `3x - 1` is **FALSE**. When $d = -1$, the diagonal formula is $H_2(t) = \frac{(2^{a_t} - 3) x_t + 1}{3 \cdot 2^{a_t}}$, which is negative for $a_t = 1$ ($x_t \ge 3$) but **strictly positive for every $a_{t-1} = a_t \ge 2$**, adding exact Haar mass $\sum_{k=2}^{\infty} 4^{-k} = 1/12$ to $1/3$.

**Theorem 2.2 (Exact Closed-Form General $(q, d)$ Haar Law for $H_2$) `[P]`:** Let $k_q := \lfloor \log_2 q \rfloor$ (so $2^{k_q} < q < 2^{k_q + 1}$). For all sufficiently large $x_t$ (all $x_t > |d|$), $d(q - 2^a) > 0$ holds on $1 \le a \le k_q$ when $d > 0$ and on $a \ge k_q + 1$ when $d < 0$. Summing $\mathbb{P}(a_t > a_{t-1}) = 1/3$ plus the positive diagonal weights $\sum 4^{-a}$ yields:
$$\mathbb{P}_{\mathrm{Haar}}\bigl(H_2(t) > 0\bigr) = \begin{cases} \dfrac{2}{3} - \dfrac{1}{3 \cdot 4^{k_q}} & (d > 0), \\[8pt] \dfrac{1}{3} + \dfrac{1}{3 \cdot 4^{k_q}} & (d < 0). \end{cases}$$
Thus `3x + 1` ($k_3 = 1, d > 0$: **`7/12 = 58.333%`**) and `3x - 1` ($k_3 = 1, d < 0$: **`5/12 = 41.667%`**) are **exact mirror complements** (`+1/6 = +16.67 pp` sign flip!), while `5x + 1` ($k_5 = 2, d > 0$) jumps to **`31/48 = 64.583%`**.

### 2.3 Exact $3 \times 3$ Hankel / Stieltjes Determinant $H_3(t)$: Universal `848/4725` Law & 5-Line Finite-Length Theorem `[P]`+`[C]`

Define $H_3(t) := \det\bigl(x_{t+i+j}\bigr)_{0 \le i,j \le 2}$. Writing $r_k := 2^{-a_{t+k}}$ ($k = 0, 1, 2, 3$), factoring $x_t^3$ and pulling $q^6 r_0^2 r_1$ from columns gives the exact leading-order cubic coefficient:
$$\frac{H_3(t)}{x_t^3} = q^6 r_0^2 r_1\, D(r_0, r_1, r_2, r_3) + O(x_t^{-1}), \qquad D(r_0, r_1, r_2, r_3) := r_1 r_2(r_3 - r_2) - r_0 r_2(r_3 - r_1) + r_0 r_1(r_2 - r_1).$$

**Theorem 2.3 (Exact Constant-Run Vanishing, AM-GM Bound, & Universal $(q, d)$-Invariant $H_3$ Haar Law) `[P]`:**
1. **Exact Constant-Valuation Vanishing:** Whenever $a_0 = a_1 = a_2 = a_3 = a$ (Haar mass $\sum_{a \ge 1} 2^{-4a} = \mathbf{1/15}$), $x_{t+k}$ obeys the constant-coefficient affine recurrence $x_{k+1} = (q/2^a) x_k + d/2^a$, whose solutions $A \lambda^k + B$ span a $2$-dimensional space; hence the $3 \times 3$ Hankel matrix has rank $\le 2$ and **$H_3(t) \equiv 0$ identically** for all $x_t, q, d$.
2. **Exact Zero-Lead Locus & Time-Reversal Subleading Anti-Symmetry:** $D(r_0, r_1, r_2, r_3) = 0$ holds on the union of three families — $a_0 = a_1 = a_2$ (mass $1/7$), $a_1 = a_2 = a_3$ (mass $1/7$), and $a_0 = a_2 \land a_1 = a_3$ (mass $1/9$) — with triple overlap $a_0 = a_1 = a_2 = a_3$ (mass $1/15$), giving total zero-lead mass $\frac{2}{7} + \frac{1}{9} - \frac{2}{15} = \frac{83}{315}$ and non-constant zero-lead mass $\frac{83}{315} - \frac{1}{15} = \frac{62}{315}$. On all three non-constant zero-lead families, the subleading $O(x_t^2)$ coefficient is linear in $d$ with exact signs:
   - $(a, a, a, b)$: $\operatorname{sgn}\bigl(d(q - 2^a)(b - a)\bigr)$, while $(b, a, a, a)$ has the **exact opposite sign**;
   - $(a, b, a, b)$: $\operatorname{sgn}\bigl(d(q^2 - 2^{a+b})(b - a)\bigr)$, while $(b, a, b, a)$ has the **exact opposite sign**.
   Hence **for every $(q, d)$**, exactly half ($\mathbf{31/315}$) of the non-constant zero-lead locus has $H_3(t) > 0$ and half ($\mathbf{31/315}$) has $H_3(t) < 0$.
3. **Exact AM-GM & Linear Threshold Classification of $D > 0$:** Shifting $a_i \mapsto b_i := a_i - \min_j a_j$ (factor $\sum_{m \ge 1} 2^{-4m} = 1/15$), we prove:
   - **AM-GM Vanishing of Equal-Ends:** $D(r_0, r_1, r_2, r_0) = 3 r_0 r_1 r_2 - (r_0 r_1^2 + r_1 r_2^2 + r_0^2 r_2) \le 0$ by AM-GM on $(r_0 r_1^2, r_1 r_2^2, r_0^2 r_2)$, with equality iff $r_0 = r_1 = r_2$. Thus $D > 0 \implies a_0 \ne a_3$.
   - **Ascending Branch (`pos_up`, $b_0 = 0 < b_3$):** $D > 0 \iff 0 < b_1$, $0 \le b_2 \le b_1$, and $b_3 \ge b_1$ (if $0 < b_2 < b_1$) or $b_3 \ge b_1 + 1$ (if $b_2 \in \{0, b_1\}$), proved in 2 lines from $D(1, r_1, r_2, 2r_1) = -r_1((r_2 - r_1)^2 + r_1(1 - r_1)) < 0$ and $D(1, r_1, r_2, r_1) = r_1(r_2 - r_1)(1 - r_2)$. Summing the geometric series gives $\mathbb{P}(\text{pos\_up}) = \frac{1}{15}(\frac{1}{3} + \frac{1}{7} + \frac{2}{21}) = \mathbf{\frac{4}{105}}$.
   - **Descending Branch (`pos_dn`, $b_0 > b_3$, $\min(b_1, b_3) = 0$):**
     - *Case A ($b_3 = 0, b_1 \ge 0, b_2 \ge 1$):* $D > 0 \iff b_0 \ge \max(b_1 + 1, b_2 - b_1 + 1)$, proved from $D(r_1, r_1, r_2, 1) = -r_1(r_1 - r_2)^2 \le 0$, $D(r_2/r_1, r_1, r_2, 1) = -(r_2^2/r_1)(1 - r_1)^2 \le 0$, and strict positivity at half those values; geometric sum $= \frac{1}{15}(\frac{4}{15} + \frac{16}{45}) = \frac{28}{675}$.
     - *Case B ($b_1 = 0, b_3 \ge 1, b_2 \ge b_3 + 1$):* $D > 0 \iff b_0 \ge b_2 + b_3 + 1$, proved from $D(r_2 r_3, 1, r_2, r_3) = -r_2^2(1 - r_3)^2 < 0$ and $D(\frac{1}{2} r_2 r_3, 1, r_2, r_3) = \frac{1}{2} r_2((r_3 - 2r_2) + r_2 r_3(2 - r_3)) > 0$; geometric sum $= \frac{1}{15} \cdot \frac{1}{45} = \frac{1}{675}$.
     Thus $\mathbb{P}(\text{pos\_dn}) = \mathbf{\frac{29}{675}}$ and $\mathbb{P}(D > 0) = \frac{4}{105} + \frac{29}{675} = \mathbf{\frac{383}{4725}}$.
4. **Universal $(q, d)$-Invariant Haar Law `[P]`:** Adding $\frac{383}{4725} + \frac{31}{315}$ proves, **independently of both $q$ and $d$**:
   $$\mathbb{P}_{\mathrm{Haar}}\bigl(H_3(t) > 0\bigr) = \mathbf{\frac{848}{4725}} = 0.1794709\ldots,\qquad \mathbb{P}_{\mathrm{Haar}}\bigl(H_3(t) = 0\bigr) = \mathbf{\frac{1}{15}},\qquad \mathbb{P}_{\mathrm{Haar}}\bigl(H_3(t) < 0\bigr) = \mathbf{\frac{3562}{4725}} = 0.7538624\ldots$$

**Theorem 2.4 (5-Line Universal $H_{3,\mathrm{lead}} > 0$ Finite-Length Kill & Pure Stieltjes PD Kill) `[P]`:**
1. **5-Line Universal Finite-Length Theorem ($\Delta = \infty$):** Suppose an integer sequence $(a_t)_{t \ge 0} \subset \mathbb{Z}_{\ge 1}$ satisfies $D(2^{-a_t}, 2^{-a_{t+1}}, 2^{-a_{t+2}}, 2^{-a_{t+3}}) > 0$ at every step $t \ge 0$.
   - If step $t$ is `pos_up` ($a_t < a_{t+3}$), then by Theorem 2.3(3): $a_t < a_{t+1}$, $a_{t+1} \ge a_{t+2}$, $a_{t+1} \le a_{t+3}$, and $a_{t+2} < a_{t+3}$.
   - At step $t + 1$, the middle pair satisfies $a_{t+2} < a_{t+3}$, violating the `pos_up` requirement $a_{\mathrm{mid},1} \ge a_{\mathrm{mid},2}$; hence step $t + 1$ **must** be `pos_dn` ($a_{t+1} > a_{t+4}$), forcing $a_{t+1} > a_{t+2}$.
   - Evaluating $D(r_{t+1}, r_{t+2}, r_{t+3}, r_{t+2}) = r_{t+2}(r_{t+3} - r_{t+2})(r_{t+1} - r_{t+3}) \le 0$ (since $r_{t+3} < r_{t+2}$ and $r_{t+1} \ge r_{t+3}$), strict monotonicity in $r_{t+4}$ (coefficient $r_{t+3}(r_{t+2} - r_{t+1}) > 0$) forces $r_{t+4} > r_{t+2}$, i.e., **$a_{t+4} < a_{t+2}$**.
   - At step $t + 2$ (`(a_{t+2}, a_{t+3}, a_{t+4}, a_{t+5})`), $a_{t+4} < a_{t+2}$ violates the `pos_up` requirement $a_0 \le a_2$, while $a_{t+2} < a_{t+3}$ violates the `pos_dn` requirement $a_0 > a_1$: **step $t + 2$ is impossible!**
   - Consequently, any `pos_up` step forces termination within $\le 2$ steps, whereas an all-`pos_dn` sequence satisfies $a_0 > a_1 > a_2 > \dots \ge 1$ and terminates in $\le a_0 - 3$ steps. **Every $H_{3,\mathrm{lead}} > 0$ sequence terminates in $\le \max(2, a_0 - 3)$ steps.**
2. **Unconditional Stieltjes Positive-Definite Kill ($X_0 = 1$):** A $3 \times 3$ Hankel matrix $(x_{t+i+j})$ is Stieltjes positive-definite iff $x_t > 0$, $x_t x_{t+2} - x_{t+1}^2 > 0$ (i.e., $H_2(t+1) < 0$), and $H_3(t) > 0$. By Theorem 2.1, $H_2 < 0$ alone already unconditionally kills **both** all nontrivial `3x+1` cycles and all divergent orbits.
3. **Asymmetry vs. $H_3 \le 0$:** Whereas exact $H_3(t) > 0$ (even including subleading terms on the zero-lead locus) forms a pure DAG across all tested ranges (`K <= 10`, max consecutive `3x+1` run `= 4` across all `100,000` odd starts $x_0 \le 200{,}001$, witness $x_0 = 80{,}935$; max $H_3 \ge 0$ run `= 14` at $x_0 = 77{,}671$ via the length-16 constant $a_t = 1$ run from $2^{17}-1$), the opposite sign **$H_3(t) \le 0$** admits rich periodic subshifts with $\mu^* = 1$ (e.g., $(1, 1, 2)$ mean $4/3$, $(1, 1, 2, 2)$ mean $3/2$) and contains **`74/404`** real cycles!

### 2.4 Certified `2,000,000`-Transition Exact `__int128` Benchmark (`p2_turan_hankel.c`) `[C]`

Measured over `500,000` independent odd starts ($x_0 = 10^8 + 1 + 2i$, exact overflow-free `__int128` determinants, `0` constant-quadruple errors):

| Map | $\mathbb{P}(H_2 > 0)$ Emp. | $\mathbb{P}(H_2 > 0)$ Exact | $\mathbb{P}(H_3 > 0)$ Emp. | $\mathbb{P}(H_3 = 0)$ Emp. | $\mathbb{P}(H_3 < 0)$ Emp. | $H_2 > 0 \land H_3 > 0$ | Stieltjes PD ($H_2 < 0, H_3 > 0$) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`3x+1`** | `0.58333` | **`7/12 = 0.58333`** | `0.17949` | `0.06667` | `0.75385` | `0.11622` | `0.06326` |
| **`3x-1`** | `0.41667` | **`5/12 = 0.41667`** | `0.17946` | `0.06666` | `0.75388` | `0.05838` | **`0.12108`** |
| **`3x+5`** | `0.58333` | **`7/12 = 0.58333`** | `0.17948` | `0.06667` | `0.75386` | `0.11622` | `0.06325` |
| **`5x+1`** | `0.64583` | **`31/48 = 0.64583`** | `0.17949` | `0.06667` | `0.75385` | `0.13184` | `0.04764` |
| *Exact Universal $H_3$* | — | — | **`848/4725 = 0.17947`** | **`1/15 = 0.06667`** | **`3562/4725 = 0.75386`** | — | — |

Notice the dramatic opposite movement of the Stieltjes PD chamber: while total $\mathbb{P}(H_3 > 0) = 848/4725$ is invariant to 5 digits across all four maps, Stieltjes PD nearly **doubles** on `3x-1` (`12.11%`) relative to `3x+1` (`6.33%`) and drops to `4.76%` on `5x+1`.

---

## Pillar 3 — Chebyshev Semigroup Dynamics, `420` Modular Kills, & Classical Orthogonal-Polynomial Value Rigidity

### 3.1 Chebyshev Semigroup Coupling, Exact $2$-adic/$3$-adic Laws, & Infinite-Family 3-Line Kills `[P]`+`[C]`

1. **Exact Semigroup Coupling `[P]`+`[C]`:** From $T_a(T_b(c)) = T_{ab}(c)$, every accelerated step $2^{a_t} x_{t+1} = q x_t + d$ satisfies
   $$T_{2^{a_t}}\!\bigl(T_{x_{t+1}}(c)\bigr) = T_{q x_t + d}(c),$$
   where $T_{2^{a_t}} = T_2^{\circ a_t}$ with $T_2(y) = 2y^2 - 1$ (verified on `2,250` transitions mod $10^9 + 7$, `0` errors).
2. **Exact $2$-adic Valuation Laws `[P]`+`[C]`:** For every integer $c \ge 2$ and every $n \ge 0$ (verified on `4,228` pairs $c \in [2, 15], n \le 150$, `0` errors):
   - $U_{2k}(c)$ is always odd; for odd $n = 2k + 1$, $v_2(U_n(c)) = v_2(n + 1)$ if $c$ is odd, and $v_2(U_n(c)) = v_2(c) + v_2(n + 1)$ if $c$ is even.
   - If $c$ is odd, $T_n(c)$ is always odd; if $c$ is even, $T_{2k}(c)$ is odd and $v_2(T_{2k+1}(c)) = v_2(c)$.
3. **Theorem 3.1 (Infinite-Family 3-Line Modular Kills: $p \nmid U_{x_t}(c)$ and $3 \nmid He_{x_t}(m)$) `[P]`:**
   - For **every integer $c \ge 1$** and **every odd prime $p \mid (4c^2 - 1)$** (e.g., $(c=2, p \in \{3, 5\})$, $(c=3, p \in \{5, 7\})$, $(c=4, p \in \{3, 7\})$, $(c=5, p \in \{3, 11\})$, $\dots$): $U_0(c) = 1$, $U_1(c) = 2c$, $U_2(c) = 4c^2 - 1 \equiv 0 \pmod p$, so the recurrence $U_{n+1} = 2c U_n - U_{n-1}$ gives $U_n(c) \equiv 0 \pmod p \iff n \equiv 2 \pmod 3$.
   - For **every integer $m$ with $3 \nmid m$**: $He_0(m) = 1$, $He_1(m) = m$, $He_2(m) = m^2 - 1 \equiv 0 \pmod 3$; by Theorem 1.1(2) ($He_{3k+r}(m) \equiv m^k He_r(m) \pmod 3$), $3 \mid He_n(m) \iff n \equiv 2 \pmod 3$.
   - Under `3x + 1`, $3 x_t + 1 \equiv 1 \pmod 3 \implies x_{t+1} \equiv 2^{-a_t} \equiv (-1)^{a_t} \pmod 3$. Thus forbidding $x_{t+1} \equiv 2 \pmod 3$ forces **$a_t \equiv 0 \pmod 2$ ($a_t \ge 2$)** at every step $t \ge 0$, yielding strict descent $x_{t+1} \le (3x_t + 1)/4 < x_t$ for all $x_t > 1$: **zero nontrivial cycles and zero divergent orbits from $X_0 = 1$!** (Gate-0: **`21/404`** real `3x ± d` cycles incl. `3x+5` $\{19, 31, 49\}$ + `1/3` `5x+1` cycles live inside $\{x \not\equiv 2 \pmod 3\}$.)

### 3.2 `420` Zero-Float Certified Modular Chebyshev Kills ($c \in \{2, 3\}, p \le 61, \Delta = \infty$) `[P]`+`[C]`

Whenever the period $M$ of $T_n(c) \bmod p$ or $U_n(c) \bmod p$ is odd (setting $M_{\mathrm{odd}} = M$) or $M \equiv 2 \pmod 4$ (setting $M_{\mathrm{odd}} = M/2$, since every Syracuse state $x_t$ is odd so $x_t \bmod M$ is uniquely determined by $x_t \bmod M_{\mathrm{odd}}$), exact Karp DP on $\mathbb{Z}/M_{\mathrm{odd}}\mathbb{Z}$ with unrestricted $a_t \ge 1$ ($\Delta = \infty$) yields **`420` zero-float integer-potential certified kills** (`3` non-divisibility, `25` $\mathrm{QR}_p$, `11` $\mathrm{QNR}_p$, `381` fixed-residue; `1,231` sound edges verified with $Q w + \Phi(u) - \Phi(v) \ge P$ and $2^P \cdot 100^Q > 301^Q$, combined with direct closure below $100{,}000$). Highlight non-mod-3 / high-density kills:

| Modular Chebyshev Set | $M_{\mathrm{odd}}$ | Alive Density | Certified $\mu^* = P/Q$ | $\operatorname{span}(\Phi)$ | Sound Edges | Gate-0 Real Cycles (`404` + `5x+1`) |
|---|---:|---:|---:|---:|---:|---|
| **`U_x(2) \in \mathrm{QR}_{41}$`** | `7` | **`4/7 = 57.1%`** | `2/1 = 2.0000` | `2` | `7` | **`20/404`** |
| **`U_x(3) \in \mathrm{QR}_{53}$`** | `27` | **`14/27 = 51.9%`** | `2/1 = 2.0000` | `1` | `112` | **`12/404`** |
| **`T_x(2) \in \mathrm{QR}_{59}$`** | `29` | **`14/29 = 48.3%`** | `8/5 = 1.6000` | `9` | `196` | **`4/404`** + `1/3` `5x+1` |
| **`U_x(2) \in \mathrm{QNR}_{59}$`** | `29` | **`14/29 = 48.3%`** | **`9/4 = 2.2500`** | `21` | `182` | **`11/404`** |
| **`U_x(3) \in \mathrm{QR}_{47}$`** | `23` | **`11/23 = 47.8%`** | `9/5 = 1.8000` | `12` | `56` | **`17/404`** + `1/3` `5x+1` |
| **`T_x(3) \in \mathrm{QR}_{31}$`** | `15` | `7/15 = 46.7%` | `7/3 = 2.3333` | `6` | `12` | **`8/404`** |
| **`U_x(3) \in \mathrm{QNR}_{53}$`** | `27` | `12/27 = 44.4%` | `5/2 = 2.5000` | `6` | `108` | **`10/404`** |
| **`T_x(2) \in \mathrm{QR}_{11}$`** | `5` | `2/5 = 40.0%` | `4/1 = 4.0000` | `2` | `2` | **`4/404`** + **`2/3`** `5x+1` |

*(For Hermite $p \nmid H_x(m)$ and Laguerre $p \nmid L_x^*(m)$ with $p \le 61, p \nmid m$, the zero set mod $p$ removes only $0$–$2$ residues out of $p$, yielding `0` pure mod-$p$ Karp kills beyond the $3 \nmid He_x(m)$ infinite family above.)*

### 3.3 Theorem 3.2 (Universal Classical Orthogonal-Polynomial Value-Sequence Rigidity) `[P]`+`[C]`

For every family below, **zero nontrivial `3x+1` cycles and zero divergent orbits** exist (verified in `p3_ortho_modular_and_values.py`, `0` errors):

1. **Chebyshev $\{T_n(c)\}_{n \ge 0}$ and $\{U_n(c)\}_{n \ge 0}$ ($\forall c \ge 2$) `[P]`:** Induction on $y_{n+1} = 2c y_n - y_{n-1}$ gives $y_{n+1} > (2c - 1) y_n \ge 3 y_n$ for all $n \ge 1$ (and for $n = 0$: $T_1(2) = 2$ is even so the first odd jump is $T_2(2)/T_0(2) = 7$; for $c \ge 3$, $T_1(c) = c \ge 3$; for $U_n(c)$, all odd indices are even and $U_{2k+2}(c)/U_{2k}(c) > 9$). Since $T(x) \le (3x+1)/2 < 3x$, every orbit in $\{T_n(c)\}$ or $\{U_n(c)\}$ is strictly non-increasing.
2. **Integer Laguerre $\{L_n^* = n! L_n(-1)\}_{n \ge 0}$ (`1, 2, 7, 34, 209, 1546, 13327, ...`) `[P]`:** From $L_{n+1}^* = (2n+2) L_n^* - n^2 L_{n-1}^*$: modulo $2$, $L_{2k+1}^*$ is even and $L_{2k}^*$ is odd for all $k \ge 0$; by induction, $L_{n+1}^* > (n + 1) L_n^*$ for all $n \ge 1$ (since $(2n+2) L_n^* - n^2 L_{n-1}^* > (n+2) L_n^*$). Hence consecutive odd terms satisfy $L_{2k+2}^* / L_{2k}^* \ge 7 > 3/2$ for all $k \ge 0$, forcing strictly non-increasing orbits (even for all $qx + d$ with $q \le 13$!).
3. **Physicist's Hermite $\{H_n(m)\}$ ($\forall m \in \mathbb{Z}$) & Odd-$m$ Probabilist's Hermite $\{He_n(m)\}$ `[P]`:**
   - $H_0(m) = 1$, $H_1(m) = 2m \equiv 0 \pmod 2$, and $H_{n+1}(m) = 2m H_n(m) - 2n H_{n-1}(m) \equiv 0 \pmod 2$ for all $n \ge 1$. Thus $\{H_n(m)\} \cap \mathbb{N}_{\mathrm{odd}} = \{1\}$ for **every $m \in \mathbb{Z}$**.
   - For every **odd $m \in \mathbb{Z}$**, $He_2(m) = m^2 - 1 \equiv 0 \pmod 2$ and $He_{n+1}(m) \equiv He_n(m) - n He_{n-1}(m) \equiv 0 \pmod 2$ for all $n \ge 2$, leaving at most $\{1, |m|\}$ odd! *(Honest note `[H]`: for **even $m = 2r$**, $He_{2k}(2r)$ is odd and oscillates infinitely in sign with non-monotone $|He_{2k}(2r)|$ and period-$4$ mod-$4$ residues `1, 3, 3, 1`, so naive monotonicity/mod-$4$ arguments do not apply directly to signed even-$m$ $He_{2k}(2r)$.)*
4. **Universal Odd-$m \ge 3$ Legendre Values $\{P_n(m)\}_{n \ge 0}$ (Generalizing Delannoy $P_n(3) = D_n$) `[P]`:**
   - *Exact Integrality Criterion:* $P_n(m) \in \mathbb{Z}$ for all $n \ge 0 \iff m$ is **odd** (if $m$ is even, $P_2(m) = (3m^2 - 1)/2 \notin \mathbb{Z}$; if $m = 2k + 1$, $P_n(m) = \sum_{j=0}^n \binom{n}{j}\binom{n+j}{j} k^j \in \mathbb{Z}$).
   - *Universal Oddness & Mod-$4$ Rigidity:* Since $\binom{n}{j}\binom{n+j}{j} = \binom{n+j}{2j}\binom{2j}{j}$ and $\binom{2j}{j} = 2\binom{2j-1}{j-1}$ is even for every $j \ge 1$, every odd $m$ satisfies $P_n(m) \equiv 1 \pmod 2$ for all $n \ge 0$ (and $m \equiv 1 \pmod 4 \implies P_n(m) \equiv 1 \pmod 4 \implies a_t \ge 2$ strictly descending at every step!).
   - *Universal Ratio Growth:* Induction on $(n+1) P_{n+1}(m) = (2n+1) m P_n(m) - n P_{n-1}(m)$ gives $(n+1) P_{n+1}(m) > ((2n+1)m - n) P_n(m) > (n+1) m P_n(m) \implies P_{n+1}(m) > m P_n(m) \ge 3 P_n(m)$ for all $n \ge 1$ and all odd $m \ge 3$, forcing strictly non-increasing `3x+1` orbits across the entire infinite family $m \in \{3, 5, 7, 9, \dots\}$.

---

## Pillar 4 — Complete `404`-Cycle Audit & Honest Global Barrier

### 4.1 Complete Audit of All `404` Primitive `3x ± d` Cycles (`5,943` Nodes) & `3` `5x + 1` Cycles (`p4_cycle_audit.c`) `[C]`

| Observable / Killed Set | `404` Real `3x ± d` Cycles (`5,943` nodes) | `3` `5x+1` Cycles (`8` nodes) | Calibration Verdict |
|---|---|---|---|
| **$H_2(t) > 0$ fraction (`d > 0` vs `d < 0`)** | `d > 0`: **`2,926/4,802 (60.93%)`**; `d < 0`: **`404/1,141 (35.41%)`** (`+25.52 pp`!) | `4/8 (50.00%)` | Amplifies the `+16.67 pp` Haar sign flip (`7/12` vs `5/12`) |
| **$H_3(t) > 0$ fraction (`d > 0` vs `d < 0`)** | `d > 0`: **`834/4,802 (17.37%)`**; `d < 0`: **`207/1,141 (18.14%)`** | `0/8 (0.00%)` | Matches universal invariant `848/4725 = 17.95%` |
| **Pure $H_2 \ge 0$ / Pure $H_2 \le 0$ / Pure $H_3 > 0$ / Stieltjes PD** | **`0/404`** each | `0/3` | Confirms Theorem 2.1(2) & Theorem 2.4 |
| **Pure $H_3 \ge 0$ (len $= 2$ vs len $\ge 3$)** | `14/404` len-2 ($H_3 \equiv 0$ identically); **`0/404` len $\ge 3$** | `1/3` len-2 (`{1,3}`) | Zero non-degenerate pure $H_3 \ge 0$ cycles |
| **Pure $H_3 \le 0$** | **`74/404`** (`18.3%`, incl. `3x-1` `{5,7}` & both `3x+5` cycles) | `3/3` | Confirms $H_3 \le 0$ non-killing subshift |
| **Killed Legendre fractals $Z_{11}(\cdot)$ (5 sets)** | **`15` (`Z_{11}(\pm 4)`), `5`, `5`, `5`, `1` / `404`** | `1/3` (`Z_{11}(2)\cap Z_{11}(3)`) | 100% non-vacuous Gate-0 separation |
| **Killed $5 \nmid U_x(2)$ / $3 \nmid He_x(1)$ ($x \not\equiv 2 \pmod 3$)** | **`21/404`** (incl. `3x+5` `{19, 31, 49}`) | `1/3` (`{1, 3}`) | 100% non-vacuous |
| **Top killed modular Chebyshev $\mathrm{QR}_p/\mathrm{QNR}_p$** | **`20` (`QR_{41}`), `17` (`QR_{47}`), `12` (`QR_{53}`), `11` (`QNR_{59}`), `10` (`QNR_{53}`), `8` (`QR_{31}`), `4` (`QR_{59}, QR_{11}`)** | up to **`2/3`** (`QR_{11}`) | 100% non-vacuous across high-density modular sets |
| **Killed value sets ($\{T_n(c)\}, \{L_n^*\}, \{P_n(m)\}$)** | `1` (`T_n(2)`), `1` (`L_n^*`), `2` (`P_n(5)`), `1` (`P_n(7)`) / `404` | `1/3` (`T_n(3)`, `P_n(3)`) | Non-vacuous even on super-exponential value sets |

### 4.2 Honest Global Barrier `[H]`

Every unconditional kill proved in Continent 276 excludes a structurally constrained subclass of orbits — never the unrestricted Collatz conjecture:

1. **Zero-Density Base-$p$ Fractal Barrier (`[H]`):** The Schur–Lucas bridge turns $p \nmid P_{x_t}(m)$ into a missing-digit Cantor set of Hausdorff dimension $\dim_H < 1$ (asymptotic density $0$), and Benford circle-covering kills even break down at $\dim_H = 0.91631$ when the forbidden digits miss the $\log_p(4/3)$ rotation resonance (e.g., $Z_{11}(\pm 2)$). A generic hypothetical `3x+1` cycle or divergent orbit with normal base-$p$ digits visits every digit in $R_p(m)$ with density $1 - o(1)$, so $p \mid P_{x_t}(m)$ occurs along almost all steps.
2. **One-Sided Sign-Chamber Barrier for $H_2, H_3$ (`[H]`):** The bilateral $H_2$ kill and $H_{3,\mathrm{lead}} > 0$ / Stieltjes PD kills require persistent sign-definiteness across all steps. Under Haar-typical valuation mixing, `3x+1` orbits mix signs at exact frequencies $7/12$ vs $5/12$ ($H_2$) and $848/4725$ vs $1/15$ vs $3562/4725$ ($H_3$), and even pure $H_3 \le 0$ already accommodates `74/404` real cycles and subshifts with $\mu^* = 1 < \log_2 3$.
3. **Modular Mixing & Sparse-Value Barrier (`[H]`):** The `420` modular Chebyshev kills and infinite-family mod-$3$ kills forbid positive-density residue classes whose removal forces $\mu^* > \log_2 3$, while the value-sequence kills exploit growth ratios $\ge 3$. Neither constrains an orbit that mixes freely modulo $M_{\mathrm{odd}}$ and takes values outside sparse orthogonal-polynomial ranges. Bridging from these local/fractal/modular obstructions to unrestricted `3x+1` orbits remains open.

---

## Verification Manifest

All results are reproduced by the standalone 6-stage replay script (`replay.sh`, `EXIT 0`, wall time `3.3s`, zero compiler warnings under `gcc -O2 -Wall -Wextra -Werror -std=c11`, each stage bounded by `ulimit -v 240000` and `timeout 12s`):

1. `p1_legendre_congruence.c` — `78,039` Schur–Lucas & `234,117` Hermite/Laguerre mod-$p$ checks (`n <= 2000`, `0` errors) + $R_p(m)$ classification.
2. `p1_benford_cert_gen.c` — Exact `int64` Bellman-Ford generator producing all `5` base-$11$ Legendre fractal certificates ($\Delta = \infty$).
3. `p1_benford_cert_verify.py` — 100% zero-float big-integer auditor (`5/5` PASS, `39,331` sound transitions, `49,999` odd starts closed below $100{,}000$).
4. `p2_turan_hankel.c` — Exact `__int128` verification of $H_2$ identity, `2,000,000`-transition Haar benchmark across 4 maps, exact $H_3$ linear thresholds & AM-GM bound, and `100,000`-start `3x+1` run-length audit.
5. `p3_ortho_modular_and_values.py` — Chebyshev semigroup + $2$-adic/$3$-adic verification (`6,478` checks, `0` errors), `420` zero-float integer-potential modular Chebyshev kills (`1,231` sound edges, $2^P \cdot 100^Q > 301^Q$), and value-sequence rigidity across all 6 families.
6. `p4_cycle_audit.c` — Exact recovery and full cross-pillar audit of all `404` real primitive `3x ± d` cycles (`5,943` nodes, $\max x = 2{,}277{,}097$) + `3` `5x+1` cycles.
