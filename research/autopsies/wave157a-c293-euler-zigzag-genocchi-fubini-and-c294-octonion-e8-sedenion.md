# Wave 157A — Continent 293 (Test 320) & Continent 294 (Test 321): Euler Zigzag / Genocchi / Springer / Subfactorials / Fubini Automata & Non-Associative Integral Octonion ($E_8$ Cayley Integers) / Sedenion Collatz Dynamics

> **Wave Status:** Stage-1 Fast-Kill, Exact Proofs & Independent Zero-Float Replay Verification (`0` LOC Lean per `docs/METHODOLOGY.md`; Candidate Dossier `#113` queued for Stage-2 cross-model refereeing).
> - **Part I — Continent 293 (`Elimination Filter Test 320`):** Euler zigzag (tangent) $E_{x_t}$, Genocchi $G_{x_t+1}$, Springer $S_{x_t}$, subfactorials $!x_t$, & Fubini (ordered Bell) $a(x_t)$ — exact $2$-adic Tangent–Genocchi & Subfactorial duality, exact Fubini mod-$64$ law (refuting mod-$4..32$ locks), Springer mod-$5$ constant law, **`96` nontrivial zero-float `3x+1` kills** (`17` DAGs, `5` bilateral `QR+QNR` kills; `3 \nmid G_{x+1}` at `66.7%` density, `a(x) \in \mathrm{QNR}_{37}` at `61.1%`, `!x \in \mathrm{QR}_{37}` at `51.4%`), **Causal Irregular-Prime Phase Transition at `p=37`** ($B_{32}\equiv 0 \pmod{37}$ causally creates the bilateral `G_{x+1} mod 37` kill), & `100%` cycle-node partition across all `404` real cycles. Independently replay-verified (`EXIT 0`, `3.99 s`).
> - **Part II — Continent 294 (`Elimination Filter Test 321`):** Non-associative integral octonion (Coxeter–Dickson $E_8$ Cayley integers $\mathbb{O}_{\mathbb{Z}}$) Collatz dynamics — refuting Kirmse's 1924 lattice bug (`74.67%` failure), certifying Coxeter's $E_8$ order (`13,824,000` unit triples, `90.2125%` non-zero associators), **$O_8^+(2)$ Triality Norm-2 Lattice Theorem** (`135` right & `135` left lattices, `0` two-sided ideals, refuting `2160/240=9`), Hurwitz 4-algebra contraction ladder, **Isoclinic $SO(8)$ + Niven's Theorem Dichotomy** (`1,120` dim-2 finite-order slopes refuting global norm-(2,2) contraction vs. `1,024` infinite-order transverse slopes converging `10,620/10,620` to genuine 8D non-associative octonion cycles), parenthesization & left/right chirality bifurcation (doubling contraction `-0.0452 -> -0.0887`), Moufang `1`-vs-`16` congruence-collapse obstruction, $G_2(\mathbb{Z})$ equivariance, & **Sedenion ($\mathbb{S}$, dim 16) zero-divisor collapse** (exact Gram spectrum `{0^4, 2^8, 4^4}` across `42/42` pairs, 1-step kernel annihilation & 4D cokernel breakdown). Independently replay-verified (`EXIT 0`, `5.69 s`).

---

## PART I — Continent 293 (Elimination Filter Test 320)

# Wave 157A-A — Continent 293 (Elimination Filter Test 320)

**Domain:** Euler Zigzag (André Up-Down Tangent) Numbers $E_x$, Unsigned Genocchi Numbers $G_{x+1}$, Springer Numbers $S_x$, Subfactorials (Derangements) $!x$, and Ordered Bell (Fubini) Numbers $a(x)$ along accelerated odd Collatz orbits $T_{m,d}(x) = (mx+d)/2^{a(x)}$, $a(x) = v_2(mx+d) \ge 1$.

**Epistemic Legend:** `[P]` rigorously proved theorem; `[C]` exact integer / zero-float certified computation; `[R]` explicit refutation / negative result; `[H]` honest epistemic barrier.

---

## Executive Summary & Headline Results

1. **Exact $2$-Adic & Algebraic Coupling Architecture (`[P]`, certified `0` errors to $x \le 2001$ in `p1_2adic_and_mod2k.py`):**
   - **Tangent $2$-Adic Law (`[P]`):** For every odd $x = 2m - 1 \ge 1$,
     $$v_2(E_x) = 2m - 2 - v_2(m) = x - v_2(x+1), \qquad (x+1)E_x = 2^x G_{x+1}, \qquad v_2(G_{x+1}) = 0.$$
   - **Exact Step-Sign Law on `3x+1` (`[P]`):** Along $T_{3,1}$, $\Delta v_2(E_{x_t}) > 0 \iff x_t \equiv 3 \pmod 4$, $\Delta v_2(E_{x_t}) < 0 \iff x_t \equiv 1 \pmod 4 \land x_t > 1$, and $\Delta v_2(E_{x_t}) = 0 \iff x_t = 1$. Hence NO positive `3x+1` orbit can keep $v_2(E_{x_t})$ strictly monotone (up or down), locked to $x_t - 1$ (except $\{1\}$), or locked to $\le x_t - 2$.
   - **Subfactorial $2$-Adic Duality (`[P]`):** For every odd $x \ge 3$, $v_2(!x) = v_2(x-1)$ (and $!1 = 0$), giving exact trailing-1 / trailing-0-above-LSB duality $\min(x - v_2(E_x),\, v_2(!x)) = 1$ for all odd $x \ge 1$, plus $!x \equiv x - 1 \pmod 8$ and exact minimal period $2^k$ for $!n \bmod 2^k$ ($k \ge 2$).
   - **Fubini Mod-$64$ Exact Formula & Mod-$4/8/16/32$ Collapse (`[P]` + `[R]`):** For every odd $x \ge 5$,
     $$a(x) \equiv 29 + 16(x-1) \pmod{64}.$$
     Consequently, $a(x) \equiv 29 \pmod{32}$ is **constant** for all odd $x \ge 5$ (`[R]`: every mod-$4, 8, 16, 32$ Fubini residue lock is degenerate!). The first nontrivial $2$-adic Fubini split appears at **mod $64$** ($29$ vs. $61$, reproducing $x \equiv 1$ vs. $3 \pmod 4$).
   - **Genocchi–Springer $2$-Adic Coupling (`[C]`/`[P]`):** $G_{x+1} + S_x \equiv 4 \pmod 8$ for all odd $x \ge 5$; $G_{x+1} \equiv S_{x+2} \pmod{32}$ for all odd $x \ge 5$ (`0` errors on $5 \le x \le 1999$), breaking mod $64$ cleanly on exactly half of odd integers: $G_{x+1} \equiv S_{x+2} + 32\cdot\mathbf{1}_{x\equiv 1,3 \pmod 8} \pmod{64}$ (`[R]`).
   - **Non-Periodic Odd-Part Refutation (`[R]`):** $\mathrm{odd\_part}(E_x) = G_{x+1}/\mathrm{odd\_part}(x+1)$ depends on the unbounded trailing-1 depth $v_2(x+1)$, so $\mathrm{odd\_part}(E_x) \bmod 4$ is NOT finite-state mod $2^k$.
   - **Mod-$5$ Springer Constant Law (`[P]`):** $S_x \equiv 1 \pmod 5$ for EVERY odd $x \ge 1$.

2. **Exact Odd-Prime Periodicity & Zero-Float Karp Kill Census (`[P]` + `[C]`, `p2_modp_periods.py`, `p2_modp_karp_kills.c`):**
   - Across all $20$ odd primes $3 \le p \le 73$ and all $5$ families $\times$ $4$ predicates (`p|f`, `p∤f`, `QR`, `QNR`), exact zero-float SPFA-Karp with Hub-Vertex fanout and independently verified integer potentials $\Phi$ certifies **`96` nontrivial unconditional `3x+1` kills** (`17` DAGs, `5` bilateral `QR+QNR` kills), alongside `99` on `3x-1`, `110` on `3x+5`, and `47` on `5x+1`. Every `3x+1` kill has exact finite-exception verification confirming `0` nontrivial positive cycles below $B = \lfloor 1/(2^{\text{num}/\text{den}} - 3) \rfloor \le 31$.
   - **Headline High-Density `3x+1` Kills:**
     - **$3 \nmid G_{x+1}$ (`[P]`, density `2/3 = 0.667`, $\mu^* = 2/1$, $\Phi \equiv 0$):** Since $3 \mid G_{x+1} \iff x \equiv 2 \pmod 3$, staying in $3 \nmid G_{x+1}$ forces $2 \mid a_t$ ($a_t \ge 2$) at every step; only $\{1\}$ survives.
     - **$a(x) \in \mathrm{QNR}_{37}$ (`[C]`, density `11/18 = 0.611`, $\mu^* = 3/1$, $\Phi$-span `2`):** Over $61\%$ of odd integers are killed with $\mu^* = 3/1$!
     - **$!x \in \mathrm{QR}_{37}$ (`[C]`, density `19/37 = 0.514`, $\mu^* = 5/3$, $\Phi$-span `7`)** and **$S_x \in \mathrm{QNR}_{13}$ (`[C]`, density `0.500`, `DAG`)**.
     - **Five Bilateral `QR+QNR` Kills on `3x+1`:** `G_{x+1}` mod `3`, `13`, `17`, and **`37` (irregular prime!)**, plus `S_x` mod `13`.
     - **Universal Subfactorial Divisibility Kill (`[C]`):** `p | !x` is killed on ALL `20/20` primes $3 \le p \le 73$ with exact $\mu^* = 2/1$ (witnessed by the fixed point $x=1$ since $!1 = 0$), whereas on `3x-1` it yields `0/20` kills (since $x=1$ has $a=1$). Conversely, `p | G_{x+1}` yields `0/20` Karp kills on `3x+1` (blocked by the $2$-adic fixed point $x = -1$) and `20/20` kills on `3x-1`.
     - **Cross-Family Coincidence Kill (`[P]`+`[C]`):** $G_{x+1} \equiv E_x \pmod p \iff p \mid E_x \lor 2^x - x \equiv 1 \pmod p$; killed at $\mu^* = 2/1$ for ALL `11/11` primes $3 \le p \le 37$.

3. **Irregular Prime Causal Phase Transition (`[C]`, `p3_deep_structure.c`):**
   - For all four irregular primes $p \in \{37, 59, 67, 101\}$, $\mathrm{ord}_p(4) = (p-1)/2$ (zero Fermat-$2$ zeros!), so the **sole** zero class of $E_x \bmod p$ comes from the Kummer-irregular pair $(p, 2k)$: $x \equiv 31 \pmod{36}$, $43 \pmod{58}$, $57 \pmod{66}$, $67 \pmod{100}$.
   - Counterfactual ablation at $p = 37$ proves that the irregular zero $E_{31} \equiv 0 \pmod{37}$ **causally creates** the bilateral `QR+QNR` kill on `G_{x+1} mod 37` ($\mu^*_{\mathrm{QR}} = 5/3$, $\mu^*_{\mathrm{QNR}} = 9/5$): replacing $E_{31}$ by a `QR` collapses BOTH `QR` ($\mu^* = 11/8$) and `QNR` ($\mu^* = 5/4$) to survival!

4. **Non-Vacuous `404`-Cycle + `3` `5x+1`-Cycle Gate-0 Atlas (`[C]`, `p4_404_cycles_atlas.c`):**
   - Exact recovery of all **`404`** primitive nontrivial ($K \ge 2$) positive `3x+d` cycles ($|d| \le 299$, odd, $3 \nmid d$; **`5,943`** odd nodes, $\max K = 89$ at $d = 253$, $\max x = 2{,}277{,}097$) plus all **`3`** primitive `5x+1` cycles.
   - Real `3x+d` cycles populate BOTH sides of all five bilateral `QR+QNR` kills, hit `3 ∤ G_{x+1}` (`21/404`), `a(x) ∈ QNR_37` (`7/404`), `!x ∈ QR_37` (`18/404`), `31 | E_x` (`2/404`, e.g., $d=-139, K=7$), and `S_x ∈ {9,11} (mod 16)` (`8/404`), proving strict Gate-0 non-vacuity.

---

## Part 1: Exact $2$-Adic Valuations, Mod-$2^k$ Automata, & Zero-Float Kills

### 1.1 Exact $2$-Adic Valuation & Step-Change Theorems

**Theorem 1.1 (Tangent $2$-Adic Law & Genocchi Bridge, `[P]`):**
For every odd integer $x = 2m - 1 \ge 1$:
$$v_2(E_x) = 2m - 2 - v_2(m) = x - v_2(x+1), \qquad (x+1)E_x = 2^x G_{x+1}, \qquad v_2(G_{x+1}) = 0.$$

*Proof.* By the classical Bernoulli–tangent and Genocchi identities,
$$E_{2m-1} = \frac{2^{2m}(2^{2m}-1)}{2m}|B_{2m}|, \qquad G_{2m} = 2(2^{2m}-1)|B_{2m}|.$$
Dividing gives $2m E_{2m-1} = 2^{2m-1} G_{2m}$, i.e., $(x+1) E_x = 2^x G_{x+1}$. By von Staudt–Clausen, $B_{2m} + \sum_{(p-1)\mid 2m} 1/p \in \mathbb{Z}$; since $2 - 1 = 1 \mid 2m$ always, $v_2(|B_{2m}|) = -1$ for every $m \ge 1$. Since $2^{2m}-1$ is odd and $v_2(2m) = 1 + v_2(m) = v_2(x+1)$, we obtain $v_2(E_{2m-1}) = 2m - (1 + v_2(m)) - 1 = 2m - 2 - v_2(m) = x - v_2(x+1)$, and hence $v_2(G_{x+1}) = v_2(x+1) + (x - v_2(x+1)) - x = 0$. $\square$

*Certification (`[C]`):* `p1_2adic_and_mod2k.py` computes exact bigints $E_0, \dots, E_{2001}$ via the Seidel boustrophedon triangle and verifies `0` errors across all $1{,}001$ odd $x \le 2001$.

**Theorem 1.2 (Exact Step-Change $\Delta v_2(E_{x_t})$ & Monotonicity Elimination on `3x+1`, `[P]`):**
Let $x_{t+1} = (3x_t+1)/2^{a_t}$ with $a_t = v_2(3x_t+1)$ and $\Delta_t = v_2(E_{x_{t+1}}) - v_2(E_{x_t})$. Then for all odd $x_t \ge 1$:
1. If $x_t \equiv 3 \pmod 4$, then $a_t = 1$, $v_2(x_{t+1}+1) = v_2(x_t+1) - 1$, and $\Delta_t = \frac{x_t+1}{2} + 1 > 0$.
2. If $x_t \equiv 1 \pmod 4$, then $a_t \ge 2$, $v_2(x_t+1) = 1 \le v_2(x_{t+1}+1)$, and $\Delta_t \le x_{t+1} - x_t \le -\frac{x_t - 1}{4} \le 0$, with $\Delta_t = 0 \iff x_t = 1$.

Consequently, along `3x+1`:
- **Lock $v_2(E_{x_t}) = x_t - 1$** ($\iff x_t \equiv 1 \pmod 4$) forces $a_t \ge 2$ and strict descent $x_{t+1} \le (3x_t+1)/4 < x_t$ for $x_t > 1$; the **unique** surviving positive orbit is the fixed point $\{1\}$.
- **Lock $v_2(E_{x_t}) \le x_t - 2$** ($\iff x_t \equiv 3 \pmod 4$) forces $v_2(x_{t+1}+1) = v_2(x_t+1) - 1$, exhausting in $v_2(x_0+1)-1$ steps; **zero** positive orbits survive (only $-1 \in \mathbb{Z}_2$).
- **Strictly monotone $v_2(E_{x_t})$** is impossible for any infinite positive orbit (strict increase forces $x_t \equiv 3 \pmod 4$ forever; strict decrease violates $v_2 \ge 0$).
- **Bounded $v_2(E_{x_t}) \le B$** forces $x_t - \log_2(x_t+1) \le B$, hence bounded $x_t$ (eventually periodic). $\square$

*Contrast on `3x-1`, `3x+5`, `5x+1` (`[C]` on $1 \le x \le 10{,}001$):* On `3x-1`, the sign flips ($x \equiv 1 \pmod 4 \implies \Delta_t \ge 0$, with $\Delta_t = 0$ at $x \in \{1, 5\}$ since $5 \to 7$ cancels $+2$ via $v_2(6)=1 \to v_2(8)=3$; $x \equiv 3 \pmod 4 \implies \Delta_t \le 0$, with $\Delta_t = 0$ at $x=7 \to 5$). On `3x+5`, $x \equiv 3 \pmod 4 \implies \Delta_t > 0$ and $x \equiv 1 \pmod 4 \implies \Delta_t \le 0$ ($\Delta_t = 0$ at fixed points $x \in \{1, 5\}$). On `5x+1`, $x \equiv 1 \pmod 4 \implies \Delta_t > 0$ always, while $x \equiv 3 \pmod 4$ splits 50/50 ($x \equiv 3 \pmod 8 \implies \Delta_t > 0$; $x \equiv 7 \pmod 8 \implies \Delta_t < 0$).

**Theorem 1.3 (Subfactorial $2$-Adic Law, Periodicity, & Duality, `[P]`):**
1. For all $n \ge 0$, $!n \equiv n + 1 \pmod 2$. Hence for every odd $x \ge 3$, $!(x-1) + !(x-2)$ is odd, so $!x = (x-1)(!(x-1)+!(x-2))$ yields $v_2(!x) = v_2(x-1)$ (and $!1 = 0 \implies v_2(!1) = \infty = v_2(0)$).
2. Since $\min(v_2(x-1), v_2(x+1)) = 1$ for every odd $x$, we obtain the exact duality $\min(x - v_2(E_x),\, v_2(!x)) = 1$.
3. Modulo $2^k$ ($k \ge 1$), $!(2^k) = 2^k !(2^k-1) + (-1)^{2^k} \equiv 1 = !0 \pmod{2^k}$; induction on $!n = n !(n-1) + (-1)^n$ gives $!(n + 2^k) \equiv !n \pmod{2^k}$ for all $n \ge 0$. Modulo $8$, checking $!(x-1)+!(x-2) \equiv 3, 1 \pmod 4$ for $x \equiv 1, 3 \pmod 4$ gives $!x \equiv x - 1 \pmod 8$ for all odd $x \ge 1$. $\square$

**Theorem 1.4 (Exact Mod-$64$ Fubini Law & Mod-$32$ Collapse, `[P]` + `[R]`):**
For every odd integer $x \ge 5$,
$$a(x) \equiv 29 + 16(x-1) \pmod{64}.$$

*Proof.* Write $a(n) = \sum_{k=1}^n k! S(n,k) = \sum_{k=1}^n \sum_{j=0}^k (-1)^{k-j} \binom{k}{j} j^n$. For $k \ge 8$, $v_2(k!) = k - s_2(k) \ge 7$, so $k! \equiv 0 \pmod{64}$. Truncating at $k \le 7$, $a(n) \equiv \sum_{j=1}^7 c_j j^n \pmod{64}$ where $c_j = \sum_{k=j}^7 (-1)^{k-j}\binom{k}{j}$. Direct evaluation gives $c_1 = 4$, $c_2 = -12$, $c_3 = 22$, $c_4 = -20$, $c_5 = 16$, $c_6 = -6$, $c_7 = 1$. For odd $x = 2r + 1 \ge 5$, $4^x, 6^x \equiv 0 \pmod{64}$ and $c_2 \cdot 2^x = -12 \cdot 2^x \equiv 0 \pmod{64}$. For odd $j$: $4 \cdot 1^x = 4$, $16 \cdot 5^x \equiv 16 \pmod{64}$, $22 \cdot 3^{2r+1} \equiv 2 + 16r \pmod{64}$, and $7^{2r+1} = 7(1-16)^r \equiv 7 + 16r \pmod{64}$. Summing modulo $64$ gives $a(2r+1) \equiv 29 + 32r \equiv 29 + 16(x-1) \pmod{64}$. $\square$

### 1.2 Certified Mod-$2^k$ Periodicity Table (`[C]`, $x \le 2001$)

| Family | Mod $4$ ($x_0, P_x$) | Mod $8$ ($x_0, P_x$) | Mod $16$ ($x_0, P_x$) | Mod $32$ ($x_0, P_x$) | Mod $64$ ($x_0, P_x$) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| $G_{x+1}$ | $x \ge 3, P=4$ (`[1,3]`) | $x \ge 3, P=4$ (`[1,3]`) | $x \ge 5, P=8$ (`[3,1,11,9]`) | $x \ge 5, P=16$ (bij. $x\bmod 16$) | $x \ge 7, P=32$ (bij. $x\bmod 32$) |
| $S_x$ | $x \ge 1, P=4$ (`[1,3]`) | $x \ge 1, P=4$ (`[1,3]`) | $x \ge 1, P=8$ (`[1,11,9,3]`) | $x \ge 1, P=16$ (bij. $x\bmod 16$) | $x \ge 1, P=32$ (bij. $x\bmod 32$) |
| $a(x)$ | $x \ge 1, P=2$ (`[1]`) | $x \ge 3, P=2$ (`[5]`) | $x \ge 3, P=2$ (`[13]`) | $x \ge 5, P=2$ (`[29]`) | $x \ge 5, P=4$ (`[29,61]`) |
| $!x$ | $x \ge 1, P=4$ (`[0,2]`) | $x \ge 1, P=8$ (`[0,2,4,6]`) | $x \ge 1, P=16$ (bij. even) | $x \ge 1, P=32$ (bij. even) | $x \ge 1, P=64$ (bij. even) |
| $\mathrm{odd\_part}(E_x)$ | **non-periodic** `[R]` | **non-periodic** `[R]` | **non-periodic** `[R]` | **non-periodic** `[R]` | **non-periodic** `[R]` |

*Refutation `[R]` on $v_2(E_x) \ge x - 2$ ($x \not\equiv 7 \pmod 8$, density $3/4$):* The cycle $3 \pmod 8 \xrightarrow{a=1} 1 \pmod 8 \xrightarrow{a=2} 3 \pmod 8$ gives $\mu^* = 3/2 < \log_2 3$, so density-$3/4$ $2$-adic locks survive on `3x+1`.

### 1.3 Exhaustive Mod-$8$ Subset & Mod-$16/32$ Zero-Float Karp Census (`[C]`, `p1_mod2k_karp.c`, $M = 10$)

| Odd Subset mod $8$ | Combinatorial Realizations | `3x+1` $\mu^*$ | `3x-1` $\mu^*$ | `3x+5` $\mu^*$ | `5x+1` $\mu^*$ |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `{1}` | $S_x \equiv 1 \pmod{16}$, $!x \equiv 0 \pmod 8$ | **`2/1` KILL** | `1/1` surv* | **`3/1` KILL** | **DAG (KILL)** |
| `{3}` | $S_x \equiv 11 \pmod{16}$, $!x \equiv 2 \pmod 8$ | **DAG (KILL)** | **`3/1` KILL** | `1/1` surv* | **`3/1` KILL** |
| `{5}` | $S_x \equiv 9 \pmod{16}$, $!x \equiv 4 \pmod 8$ | **`3/1` KILL** | **DAG (KILL)** | **`2/1` KILL** | `1/1` surv* |
| `{7}` | $S_x \equiv 3 \pmod{16}$, $!x \equiv 6 \pmod 8$ | `1/1` surv* | **`2/1` KILL** | **DAG (KILL)** | `2/1` surv* |
| `{1,5}` ($1 \bmod 4$) | $G_{x+1} \equiv 3 \pmod 8$, $S_x \equiv 1 \pmod 8$, $a(x) \equiv 29 \pmod{64}$, $v_2(!x) \ge 2$ | **`2/1` KILL** | `1/1` surv* | **`2/1` KILL** | `1/1` surv* |
| `{3,7}` ($3 \bmod 4$) | $G_{x+1} \equiv 1 \pmod 8$, $S_x \equiv 3 \pmod 8$, $a(x) \equiv 61 \pmod{64}$, $v_2(!x) = 1$ | `1/1` surv* | **`2/1` KILL** | `1/1` surv* | `2/1` surv* |
| **`{3,5}`** | **$S_x \in \{9,11\} \pmod{16}$ (bit $3 = 1$), $!x \in \{2,4\} \pmod 8$, $G_{x+1} \in \{3,9\} \pmod{16}$** | **`2/1` KILL** | **`2/1` KILL** | `1/1` surv | `1/1` surv |
| `{1,7}` | $S_x \in \{1,3\} \pmod{16}$ (bit $3 = 0$), $!x \in \{0,6\} \pmod 8$ | `1/1` surv | `1/1` surv | **`2/1` KILL** | `3/2` surv |
| All 3-element subsets | Density $3/4$ complements (`{1,3,5}` $\to$ `3/2`, others `1/1`) | surv | surv | surv | surv |

*\*`surv*` denotes survival in the $2$-adic automaton $\mathbb{Z}_2$ solely due to a negative/rational fixed point ($x = -1$ for `3x+1`, $x = +1$ for `3x-1`, $x = -5$ for `3x+5`, $x \in \{-1/3, -1\}$ for `5x+1`), which is **unconditionally killed in $\mathbb{Z}_{>0}$** by exact valuation descent ($v_2(x+1)$, $v_2(x-1)$, $v_2(x+5)$, or $v_2(3x+1)$). Thus BOTH `{1,5}` and `{3,7}` (bilateral mod-$4$ lock across $G_{x+1}, S_x, a(x) \bmod 64, v_2(E_x), v_2(!x)$) and ALL $8/8$ mod-$16$ and $16/16$ mod-$32$ singletons are killed in $\mathbb{Z}_{>0}$, while `0/8` and `0/16` single-class complements are killed.*

---

## Part 2: Odd-Prime Mod-$p$ Periodicity & Exhaustive Zero-Float Karp Kill Census

### 2.1 Exact Mod-$p$ Periodicity & Zero-Locus Laws (`[P]`, certified `0` errors for all $25$ odd primes $3 \le p \le 101$ in `p2_modp_periods.py`)

**Theorem 2.1 (Exact Mod-$p$ Modular Architecture of All Five Families, `[P]`):**
For every odd prime $p \ge 3$ and every odd integer $x \ge 1$ (**zero transient** across all five families):
1. **Euler Zigzag $E_x \bmod p$:** By Kummer's congruence (for $(p-1) \nmid (x+1)$) and von Staudt–Clausen plus Fermat quotient $q_2(p) = (2^{p-1}-1)/p$ (for $(p-1) \mid (x+1)$, where $E_{k(p-1)-1} \equiv (-1)^{k(p-1)/2 - 1} q_2(p) \pmod p$),
   $$E_{x+(p-1)} \equiv \begin{cases} +E_x \pmod p & p \equiv 1 \pmod 4, \\ -E_x \pmod p & p \equiv 3 \pmod 4. \end{cases}$$
   For non-Wieferich $p$ ($p \nmid q_2(p)$, all $p \le 101$), $p \mid E_x$ has period $p-1$ and occurs iff either (i) **Fermat-$2$ zero**: $2\cdot\mathrm{ord}_p(4) \mid (x+1)$ with $(p-1) \nmid (x+1)$ (count $\frac{(p-1)/2}{\mathrm{ord}_p(4)} - 1$, nonzero at $p \in \{17, 31, 41, 43, 73, 89, 97\}$), or (ii) **Kummer-irregular zero**: $(p, 2k)$ is an irregular Bernoulli pair ($p \mid B_{2k}$) and $x \equiv 2k - 1 \pmod{p-1}$ ($p \in \{37, 59, 67, 101\}$).
2. **Genocchi $G_{x+1} \bmod p$:** By Theorem 1.1, $G_{x+1} \equiv 2^{-x}(x+1) E_x \pmod p$, with period dividing $p(p-1)$ ($p \equiv 1 \pmod 4$) or $2p(p-1)$ ($p \equiv 3 \pmod 4$), and exact zero-locus
   $$p \mid G_{x+1} \iff p \mid (x+1) \quad \lor \quad p \mid E_x.$$
3. **Springer $S_x \bmod p$:** Using $S_{2k+1} = (-1)^{k+1} 4^{2k+1} E_{2k+1}(1/4)$: at $p = 5$, $1/4 \equiv -1 \pmod 5$ forces $S_x \equiv 1 \pmod 5$ **identically for all odd $x \ge 1$** (`P_S = 2`). For $p \ne 5$, $S_x \bmod p$ has exact period $p-1$ ($p \equiv 1 \pmod 4$) or $2(p-1)$ ($p \equiv 3 \pmod 4$, antiperiodic), with Springer-irregular zeros at $p \in \{11, 13, 19, 31, 37, 59, 71, 79, 89\}$.
4. **Subfactorials $!x \bmod p$:** By $!p = p !(p-1) - 1 \equiv -!0 \pmod p$ and induction, $!(n+p) \equiv -!n \pmod p$ and $!(n+2p) \equiv !n \pmod p$ for all $n \ge 0$. Since $!1 = 0$, $x \equiv 1 \pmod p$ is ALWAYS a zero.
5. **Fubini $a(x) \bmod p$:** Gross's formula $a(n) \equiv \sum_{r=1}^{p-1} r^n 2^{-r} \pmod p$ ($n \ge 1$) proves period dividing $p-1$, with $a(x) \equiv 1 \pmod 3$ identically for all odd $x \ge 1$, and odd-index zeros at $p \in \{13, 23, 41, 59, 61, 83, 101\}$. $\square$

### 2.2 Exhaustive Zero-Float Karp Kill Census (`[C]`, `3 <= p <= 73`, `p2_modp_karp_kills.c`)

For each periodic predicate of period $L = 2^e R$ ($R$ odd), we construct the exact CRT-coupled automaton on $(\mathbb{Z}/2^M\mathbb{Z})_{\text{odd}} \times \mathbb{Z}/R\mathbb{Z}$ ($M \ge e$) using exact Hub-Vertex fanout (`(w=M, steps=1)` into orbit hub, `(w=0, steps=0)` out to allowed states), solve for exact rational $\mu^* = \text{num}/\text{den}$ via negative-cycle-canceling SPFA, verify the exact integer potential $\text{den}\cdot w - \text{num}\cdot\text{steps} + \Phi(u) - \Phi(v) \ge 0$ on every edge, and certify $2^{\text{num}} > m^{\text{den}}$ in exact multi-limb integer arithmetic.

#### Summary Kill Counts Across All 20 Odd Primes $3 \le p \le 73$ (DAG count in parentheses)

| Map | Family | `p \| f` | `p ∤ f` | `QR` | `QNR` | Bilateral `QR+QNR` | Total Kills |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`3x+1`** | $E_x$ | `8 (5)` | `0 (0)` | `7 (0)` | `3 (2)` | `0` | `18` |
| **`3x+1`** | $G_{x+1}$ | `0 (0)` | **`1 (0)`** | `5 (0)` | `5 (1)` | **`4`** (`3,13,17,37`) | `11` |
| **`3x+1`** | $S_x$ | `5 (3)` | `0 (0)` | `11 (0)` | `4 (1)` | **`1`** (`13`) | `20` |
| **`3x+1`** | $!x$ | **`20 (0)`** | `0 (0)` | `6 (0)` | `4 (1)` | `0` | `30` |
| **`3x+1`** | $a(x)$ | `5 (3)` | `0 (0)` | `4 (0)` | `8 (1)` | `0` | `17` |
| **`3x+1` Total** | **All 5** | **`38 (11)`** | **`1 (0)`** | **`33 (0)`** | **`24 (6)`** | **`5`** | **`96`** |
| `3x-1` Total | All 5 | `40 (9)` | `1 (0)` (`3∤!x`) | `9 (0)` | `49 (4)` | `3` (`!x`: 3 primes) | `99` |
| `3x+5` Total | All 5 | `55 (15)` | `1 (0)` (`3∤!x`) | `29 (0)` | `25 (2)` | `1` (`!x`) | `110` |
| `5x+1` Total | All 5 | `32 (14)` | `0 (0)` | `4 (1)` | `11 (4)` | `0` | `47` |

*Exact Finite-Exception Check (`[C]`):* Across all `96` nontrivial `3x+1` kills, the minimum certified $\mu^*$ is `8/5` ($2^8 = 256 > 243 = 3^5$), yielding finite-exception bound $B = \lfloor 1/(2^{8/5}-3) \rfloor = 31$. Exhaustive exact check of all odd $1 \le x \le 31$ confirms **`0` nontrivial positive cycles** (only $\{1\}$ when $1 \in S$).

#### Headline High-Density & Bilateral `3x+1` Zero-Float Kills (`[C]`)

| Family | $p$ | Predicate | Density | Automaton $(M, R)$ | Exact $\mu^*$ | $\Phi$-Span | Notes |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :--- |
| $G_{x+1}$ | `3` | **`3 ∤ G`** | **`0.667` (`2/3`)** | `(7, 3)` | **`2/1`** | `0` | `[P]` Forces $2 \mid a_t$; only $\{1\}$ |
| $a(x)$ | `37` | **`QNR`** | **`0.611` (`11/18`)** | `(7, 9)` | **`3/1`** | `2` | Highest non-mod-3 density kill |
| $!x$ | `37` | **`QR`** | **`0.514` (`19/37`)** | `(6, 37)` | **`5/3`** | `7` | $2^5 = 32 > 27 = 3^3$ |
| $S_x$ | `13` | **`QNR`** | **`0.500`** | `(7, 3)` | **`DAG (+∞)`** | `0` | **Bilateral** with `QR` (`2/1`, `0.333`) |
| $S_x$ | `53` | `QR` | `0.500` | `(7, 13)` | `2/1` | `4` | Exact $\Phi$ certified |
| $E_x$ | `71` | `QR` | `0.500` | `(6, 35)` | `8/5` | `14` | $2^8 = 256 > 243 = 3^5$, $B=31$ |
| $S_x$ | `43` | `QR` | `0.500` | `(7, 21)` | `8/5` | `6` | $B=31$ |
| $!x$ | `59` | `QR` | `0.492` | `(6, 59)` | `7/4` | `16` | $2^7 = 128 > 81 = 3^4$ |
| $G_{x+1}$ | `13` | `QR` / `QNR` | `0.462` / `0.462` | `(6, 39)` | `2/1` / `3/1` | `1` / `4` | **Bilateral `QR+QNR` kill** |
| $G_{x+1}$ | `17` | `QR` / `QNR` | `0.412` / `0.412` | `(7, 17)` | `2/1` / `2/1` | `2` / `2` | **Bilateral `QR+QNR` kill** |
| $G_{x+1}$ | **`37`** | **`QR` / `QNR`** | **`0.459` / `0.459`** | `(5, 333)` | **`5/3` / `9/5`** | `4` / `18` | **Bilateral kill — causally induced by irregular $B_{32}$!** |
| $G_{x+1}$ | `3` | `QR` / `QNR` | `0.333` / `0.333` | `(7, 3)` | `2/1` / `DAG` | `0` / `0` | **Bilateral `QR+QNR` kill** |

---

## Part 3: Irregular Prime Signal, Cross-Family Identities, & 60-Bit Haar Mixing

### 3.1 Irregular Prime Counterfactual Ablation (`p = 37, 59, 67` vs. Regular Neighbors, `p3_deep_structure.c`)

At all three irregular primes $p \in \{37, 59, 67\}$, $\mathrm{ord}_p(4) = (p-1)/2$, so $E_x \bmod p$ has **zero** Fermat-$2$ zeros and **exactly one** zero class mod $(p-1)$ injected solely by the irregular Bernoulli pair $(p, 2k)$:
- **`p = 37` (`37 | B_32`, $E_{31} \equiv 0 \pmod{37}$):** Creates a nonempty `37 | E_x` **DAG kill** (vs. `EMPTY` at regular neighbors $53, 61, 71$). More strikingly, counterfactual ablation on **`G_{x+1} mod 37`** ($M=5, R=333$) demonstrates a **causal phase transition**:
  - **Actual ($E_{31} \equiv 0$):** `QR` (`0.459`) $= 5/3$ **KILL**, `QNR` (`0.459`) $= 9/5$ **KILL** $\implies$ **Bilateral KILL**.
  - **Ablation-A ($E_{31} \mapsto \mathrm{QR} = 1$):** `QR` (`0.486`) $= 11/8$ **surv**, `QNR` (`0.486`) $= 5/4$ **surv** $\implies$ **Bilateral kill DESTROYED!**
  - **Ablation-B ($E_{31} \mapsto \mathrm{QNR} = 2$):** `QR` $= 5/3$ **KILL**, `QNR` $= 9/5$ **KILL** $\implies$ Bilateral preserved.
  Thus the Kummer-irregular zero carves out critical low-mean cycle vertices in BOTH `QR` and `QNR` simultaneously.
- **`p = 59` (`59 | B_44`, $E_{43} \equiv 0 \pmod{59}$):** Creates a nonempty `59 | E_x` kill! Since $x \equiv 43 \pmod{58} \iff x \equiv 14 \pmod{29}$ and $3(14)+1 = 43 \equiv 14 \pmod{29}$, returning to $14 \pmod{29}$ requires $2^a \equiv 1 \pmod{29} \iff 28 \mid a$, proving exact $\mu^*(59 \mid E_x) = 28/1$ (`M=7` yields conservative bound `7/1`, `M=8` yields `8/1`). At $M=4$, `G_{x+1} mod 59` survives (`QR=4/3`, `QNR=5/4`).
- **`p = 67` (`67 | B_58`, $E_{57} \equiv 0 \pmod{67}$):** Creates a nonempty `67 | E_x` **DAG kill**; `G_{x+1} mod 67` survives (`1/1`) at $M=4$.

### 3.2 Cross-Family Coincidence Theorem (`[P]` + `[C]`)

**Theorem 3.1 (Genocchi–Tangent Coincidence Locus, `[P]`):**
For any odd prime $p$ and odd $x \ge 1$, from $(x+1)E_x \equiv 2^x G_{x+1} \pmod p$,
$$G_{x+1} \equiv E_x \pmod p \iff p \mid E_x \quad \lor \quad 2^x - x \equiv 1 \pmod p.$$
Certified `0` errors across all $11$ primes $3 \le p \le 37$ in `p3_deep_structure.c`; ALL **`11/11`** coincidence loci are unconditionally **Karp-killed on `3x+1` with exact $\mu^* = 2/1$** (densities `0.3333` at $p=3$ down to `0.0345` at $p=29$, `0.1765` at $p=17$, `0.1613` at $p=31$, `0.0811` at $p=37$; $\{1\}$ is the unique positive fixed point since $G_2 = E_1 = 1$).

### 3.3 Independent 60-Bit Odd-Seed Mixing vs. Exact Haar Kernels (`[C]`, $N = 100{,}000$ per map)

Drawing $N = 100{,}000$ independent uniform random $60$-bit odd integers $x \in [2^{59}, 2^{60})$ (zero trajectory coalescence!) across `3x+1`, `3x-1`, `3x+5`, `5x+1`, every empirical 1-step transition matrix agrees with its exact analytical Haar Markov kernel to Monte Carlo precision ($\le 0.0096 \approx 3/\sqrt{N}$):

| Map | Mean $a_t$ (Haar `2.0`) | $\max|\text{emp}-\text{Haar}|$: $G_8/a_{64}$ | $\mathrm{odd\_part}(E)_4$ | $S_{16}$ | $v_2(x+1)$ | $!x \bmod 5$ | $!x \bmod 7$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `1.99894` | `0.0031` | `0.0007` | `0.0035` | `0.0020` | `0.0048` | `0.0073` |
| `3x-1` | `2.00067` | `0.0044` | `0.0031` | `0.0043` | `0.0046` | `0.0085` | `0.0064` |
| `3x+5` | `1.99596` | `0.0017` | `0.0002` | `0.0057` | `0.0052` | `0.0096` | `0.0036` |
| `5x+1` | `1.99829` | `0.0007` | `0.0020` | `0.0053` | `0.0059` | `0.0076` | `0.0042` |

Exact structural zeros of the `3x+1` Haar kernel are reproduced to `0.000`: on $S_x \bmod 16$, $S=3 \to \{3, 11\}$ (`0.497/0.503` vs `0.500`) and $S=11 \to \{1, 9\}$ (`0.503/0.497` vs `0.500`); on $x - v_2(E_x) = v_2(x+1)$, $v=2 \to 1$ (`1.000`) and $v=3 \to 2$ (`1.000`) deterministically, while $v=1$ resets to exact geometric Haar `(0.500, 0.252, 0.124, 0.124)`.

---

## Part 4: Complete `404`-Cycle (`3x+d`) + `3` `5x+1`-Cycle Gate-0 Atlas & Honest Barrier

### 4.1 Exact Benchmark Recovery & Mod-$3$ Partition Law (`[P]` + `[C]`, `p4_404_cycles_atlas.c`)

Exhaustive search over all odd $d$ with $|d| \le 299$ and $3 \nmid d$ ($x_{\min} \le 200{,}000$, $K \ge 2$, $\gcd(x, d) = 1$) recovers **exact counts**: **`404` primitive nontrivial `3x+d` cycles**, **`5,943` odd elements**, **$\max K = 89$** ($d = 253$, $x_{\min} = 13$), **$\max x = 2{,}277{,}097$**, plus the **`3`** primitive `5x+1` cycles ($\{1,3\}$, $\{13,33,83\}$, $\{17,43,27\}$).

**Theorem 4.1 (Cycle-Node Mod-$3$ Partition, `[P]`):** On ANY cycle of `3x+d` with $3 \nmid d$, no element is divisible by $3$, so $x_t \bmod 3 \in \{1, 2\}$ always. Hence $3 \mid !x_t$ ($x_t \equiv 1 \pmod 3$: **`3,212/5,943` = `54.0%`**) and $3 \mid G_{x_t+1}$ ($x_t \equiv 2 \pmod 3$: **`2,731/5,943` = `46.0%`**) form an **exact disjoint partition** of all `5,943` cycle nodes (`3,212 + 2,731 = 5,943`). $\square$

### 4.2 Gate-0 Separation Atlas Across `404` `3x+d` + `3` `5x+1` Cycles (`[C]`)

| `3x+1` Killed Predicate | `3x+1` $\mu^*$ | `3x+d` Hits (`404`) | `5x+1` Hits (`3`) | Canonical Gate-0 Witness Cycle |
| :--- | :---: | :---: | :---: | :--- |
| $v_2(E_x)=x-1$ / $S_x \equiv 1\,(8)$ / $v_2(!x)\ge 2$ | `2/1` | `8 / 404` | `0 / 3` | $d=+17$ ($K=2:\{1,5\}$), $d=+97$ ($K=3:\{17,37,13\}$) |
| $v_2(E_x)\le x-2$ / $S_x \equiv 3\,(8)$ / $v_2(!x)=1$ | $\mathbb{Z}_{>0}$ desc. | `5 / 404` | `0 / 3` | $d=+23$ ($K=2:\{7,11\}$), $d=+55$ ($K=2:\{7,19\}$) |
| $G_{x+1} \equiv 3\,(8)$ / $a(x) \equiv 29\,(64)$ | `2/1` | `6 / 404` | `0 / 3` | $d=+97$ ($K=3:\{17,37,13\}$), $d=+101$ ($K=3:\{37,53,65\}$) |
| $S_x \in \{9,11\}\,(16)$ / $!x \in \{2,4\}\,(8)$ (`3x±1` kill) | `2/1` | `8 / 404` | `0 / 3` | $d=+7$ ($K=2:\{5,11\}$), $d=+73$ ($K=4:\{5,11,53,29\}$) |
| $3 \nmid G_{x+1}$ (also $3 \mid !x$, $G_{x+1}\equiv E_x\,(3)$) | `2/1` | **`21 / 404`** | `1 / 3` | $d=-139$ ($K=7:\{2059,3019,4459,6619,9859,14719,22009\}$) |
| $a(x) \in \mathrm{QNR}_{37}$ (dens `0.611`) | `3/1` | **`7 / 404`** | `0 / 3` | $d=+7$ ($K=2:\{5,11\}$) |
| $!x \in \mathrm{QR}_{37}$ (dens `0.514`) | `5/3` | **`18 / 404`** | `0 / 3` | $d=-217$ ($K=6:\{809,1105,1549,2215,1607,1151\}$) |
| $G_{x+1} \bmod 13$: `QR` / `QNR` (bilateral) | `2/1` / `3/1` | `12` / `2` | `1` / `0` | `QR`: $d=-1$ ($\{5,7\}$); `QNR`: $d=-139$ ($K=7$) |
| $S_x \bmod 13$: `QR` / `QNR` (bilateral) | `2/1` / `DAG` | `8` / `2` | `0` / `0` | `QR`: $d=+17$ ($\{1,5\}$); `QNR`: $d=+55$ ($\{7,19\}$) |
| $G_{x+1} \bmod 17$: `QR` / `QNR` (bilateral) | `2/1` / `2/1` | `8` / `2` | `2` / `0` | `QR`: $d=+37$ ($\{29,31,65\}$); `QNR`: $d=+13$ ($K=5$) |
| $G_{x+1} \bmod 37$: `QR` / `QNR` (bilateral **IRR**) | `5/3` / `9/5` | **`9` / `9`** | `1` / `0` | `QR`: $d=+7$ ($\{5,11\}$); `QNR`: $d=+55$ ($\{7,19\}$) |
| $31 \mid E_x$ | `DAG` | **`2 / 404`** | `0 / 3` | $d=-139$ ($K=7$: all $7$ nodes $\equiv 19 \pmod{30}$!) |
| $5 \mid !x$ | `2/1` | `1 / 404` | `0 / 3` | $d=+269$ ($K=5:\{211,451,811,1351,2161\}$) |
| $S_x \in \mathrm{QR}_{43}$ / $E_x \in \mathrm{QR}_{71}$ (`8/5`) | `8/5` | `15` / `6` | `1` / `1` | $d=-1$ ($\{5,7\}$) / $d=-217$ ($K=6$) |
| $\mathrm{odd\_part}(E_x) \equiv 1$ vs $3 \pmod 4$ (non-per.) | — | `13` / `2` | `1` / `1` | $d=-1$ ($\{5,7\}$), $d=-139$ ($K=7$) / $d=+229, +269$ |

---

### 4.3 Honest Epistemic Barrier (`[H]`)

Continent 293 (`Test 320`) is **sealed** with rigorous `[P]` theorems, `96` zero-float mod-$p$ kills (plus `11` cross-family kills and full $2$-adic classification), and non-vacuous Gate-0 separation across all `404` + `3` real cycles. Why does this family of classical combinatorial-analytic observables NOT breach the global Collatz cycle or divergence barrier?

1. **Finite-Modulus Reduction (`[H]`):** Modulo every odd prime $p$ and every power $2^k$, all five observables ($E_x, G_{x+1}, S_x, !x, a(x)$) factor cleanly through finite periodic residue classes of $x \bmod L$ ($L \mid 2p(p-1)$ or $2^k$). Every Karp potential kill is therefore a **local congruence-confinement obstruction** (ruling out orbits that stay inside a proper periodic residue subset $S \subsetneq \mathbb{Z}/2^M R\mathbb{Z}$), NOT a global constraint on unrestricted orbits.
2. **Exact Haar Mixing of Unrestricted Orbits (`[H]`):** As confirmed to $O(N^{-1/2})$ on $100{,}000$ independent $60$-bit seeds (Part 3.3), generic Collatz trajectories mix rapidly across all residue classes mod $2^M R$ with mean valuation $\mathbb{E}[a_t] = 2$, never staying trapped in any proper modular lock (including irregular-prime zeros or bilateral `QR/QNR` strata). Even the one genuinely non-periodic $2$-adic observable uncovered here, $\mathrm{odd\_part}(E_x) \bmod 4$, exhibits unbiased `0.500/0.500` transitions (`max_err = 0.0007`) and is realized purely by `15/404` real `3x+d` cycles.
3. **Global Archimidean vs. $p$-Adic Gap (`[H]`):** Even where a predicate kills $66.7\%$ ($3 \nmid G_{x+1}$) or $61.1\%$ ($a(x) \in \mathrm{QNR}_{37}$) of odd integers, any putative large `3x+1` cycle or divergent orbit visits the remaining $33.3\%$–$38.9\%$ freely. Closing global Collatz requires ruling out mixed-stratum orbits whose long-run average valuation sits strictly below $\log_2 3 \approx 1.585$ despite local Haar mixing — a barrier untouched by periodic combinatorial congruences.

---

## Reproducibility & Verification Manifest

All scripts compile cleanly under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and pass `(ulimit -v 240000 && timeout 12s ...)` via `replay.sh` (`real 3.99s`, exit code `0`):
- `p1_2adic_and_mod2k.py`: Exact bigint verification ($x \le 2001$) of $v_2(E_x)$, $v_2(!x)$, $(x+1)E_x = 2^x G_{x+1}$, $a(x) \bmod 64$, $G_{x+1} \equiv S_{x+2} \pmod{32}$, and $\Delta v_2(E_{x_t})$ sign laws.
- `p1_mod2k_karp.c`: Exact zero-float Karp verifier for all $14$ nontrivial mod-$8$ subsets and all mod-$16/32$ singletons & complements across `3x+1`, `3x-1`, `3x+5`, `5x+1`.
- `p2_modp_periods.py`: Exact mod-$p$ periodicity & zero-locus certification across all $25$ odd primes $3 \le p \le 101$ and Gross Fubini cross-check.
- `p2_modp_karp_kills.c`: Exhaustive zero-float CRT+Hub-Vertex Karp & potential verifier across $20$ odd primes $3 \le p \le 73 \times 5$ families $\times 4$ predicates $\times 4$ maps.
- `p3_deep_structure.c`: Irregular-prime counterfactual ablation ($p = 37, 59, 67$), cross-family coincidence $G_{x+1} \equiv E_x \pmod p$, and $N=100{,}000$ independent $60$-bit seed Haar mixing matrices.
- `p4_404_cycles_atlas.c`: Exact `404`-cycle (`5,943`-node, $\max K = 89$) + `3` `5x+1`-cycle Gate-0 atlas and exact finite-exception certification.
- `replay.sh`: End-to-end build and bounded replay harness (exit `0`).


---

## PART II — Continent 294 (Elimination Filter Test 321)

# Wave 157A-B — Continent 294 (Elimination Filter Test 321)
## Non-Associative Integral Octonion ($E_8$ Cayley Integers $\mathbb{O}_{\mathbb{Z}}$) Collatz Dynamics, the Hurwitz Four-Division-Algebra Ladder ($\mathbb{R}, \mathbb{C}, \mathbb{H}, \mathbb{O}$), Parenthesization/Associator Bifurcation, & Sedenion ($\mathbb{S}$) Zero-Divisor Collapse

**Epistemic Legend:** `[P]` rigorously proved mathematical theorem; `[C]` exact integer computational certification (zero floating point in algebraic arithmetic; compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and replayed under `ulimit -v 240000 && timeout 12s` via `replay.sh`); `[R]` explicit refutation of a naive conjecture; `[H]` honest epistemic barrier.

---

## Executive Summary & Headline Results

Continent 294 (`Test 321`) completes the Collatz dynamical census across the entire **Hurwitz–Cayley–Dickson tower** ($\mathbb{R}, \mathbb{C}, \mathbb{H}, \mathbb{O}, \mathbb{S}$), using an exact doubled-coordinate (`int64_t[8]`) construction of the **Coxeter–Dickson Cayley integers** $\mathbb{O}_{\mathbb{Z}} \cong E_8$ (`oct_common.h`, `p1_octonion_e8_algebra.c`–`p4_sedenion_collapse.c`). Six headline structural results emerge:

1. **`[R]`+`[P]`+`[C]` Refutation of Naive Norm-2 Ideal Counting (`135 + 135`, Not `9`) & $O_8^+(2)$ Triality Theorem:**
   In $\mathbb{Z}$, $\mathbb{Z}[i]$, and Hurwitz quaternions $\mathbb{H}_{\mathbb{Z}}$, there is a **unique** two-sided prime ideal of norm $2$ (indices $2, 2, 4$). In $\mathbb{O}_{\mathbb{Z}}$, the naive associative estimate $2160/240 = 9$ is **FALSE (`[R]`)**: across all `2,160` norm-$2$ elements, there are **exactly `135` distinct right lattices** $\pi\mathbb{O}_{\mathbb{Z}}$ and **exactly `135` distinct left lattices** $\mathbb{O}_{\mathbb{Z}}\pi$ (each of index `16` and class size `16`), with **`0 / 135` overlap** (proving unconditionally that **no two-sided norm-$2$ ideal exists**). These `270 = 135 + 135` lattices are literally the two disjoint half-spinor families ($S^+$ and $S^-$) of maximal totally singular $4$-spaces in the hyperbolic orthogonal space $(\mathbb{O}_{\mathbb{Z}}/2\mathbb{O}_{\mathbb{Z}}, N \bmod 2) \cong O_8^+(2)$. Moreover, $\pi\mathbb{O}_{\mathbb{Z}}$ is **not even a right ideal** (`12/64` basis-pair failures), and `224/240` right-associate units $u$ **rotate the lattice** to $(\pi u)\mathbb{O}_{\mathbb{Z}} \neq \pi\mathbb{O}_{\mathbb{Z}}$.
2. **`[P]`+`[C]` Hurwitz Four-Division-Algebra Contraction Ladder:**
   Across $\mathbb{R}, \mathbb{C}, \mathbb{H}, \mathbb{O}$, the norm-$2$ index $I_d = 2^{\max(1, d/2)} \in \{2, 2, 4, 16\}$ forces $\mathbb{E}[v_\pi] = \frac{I_d}{I_d - 1} \in \{2, 2, \frac{4}{3}, \frac{16}{15}\}$ and critical slope threshold $N(\alpha)_{\text{crit}} = 2^{I_d/(I_d-1)} \in \{4.0000, 4.0000, 2.5198, \mathbf{2.0946}\}$. Consequently, $N(\alpha)=3, N(\pi)=2$ flips from **contracting** in $\mathbb{R}, \mathbb{C}$ ($\lambda = -0.2877$) to **supercritical escaping** in $\mathbb{H}$ ($+0.1744$) and $\mathbb{O}$ ($+0.3593$, empirically `+0.3594`/`+0.3619`). Only in $\mathbb{O}_{\mathbb{Z}}$ do multiple distinct norm-$2$ lattices allow a **non-trivial norm-$(2,2)$ Collatz map** sitting razor-thin beneath $2.0946$ with theoretical drift $\lambda = -\frac{1}{15}\log 2 = \mathbf{-0.04621}$.
3. **`[P]`+`[R]`+`[C]` Isoclinic $SO(8)$ Rotation + Niven's Theorem Dichotomy (Refuting Universal Norm-$(2,2)$ Contraction):**
   For every norm-$2$ pair $(\alpha, \pi)$, linearized left-alternativity proves the exact identity $M + M^T = \langle \alpha, \pi\rangle I_8$ for $M = L_{\pi^{-1}} L_\alpha \in SO(8)$ (`0/2,160` violations), forcing $M$ to be an **isoclinic rotation** with $2\cos\theta = \langle \alpha, \pi\rangle \in \frac{1}{2}\mathbb{Z}$. Combined with **Niven's Theorem** and $O_8^+(2)$ geometry, the `2,160` norm-$2$ slopes split cleanly into three regimes:
   - **`16` stabilizer slopes** ($\dim(W_\alpha \cap W_\pi) = 4$, $2\cos\theta \in \{-2, 0, 2\}$, order `1, 2, 4`): pure isometries, zero contraction.
   - **`1,120` dim-$2$ slopes** ($\dim(W_\alpha \cap W_\pi) = 2$, $2\cos\theta \in \{-1, 0, 1\}$, finite order `3, 4, 6`): **`[R]` REFUTES global contraction** — `500/500` large $E_8$ orbits ($N \sim 10^6$) lock immediately into **exact period-$3/6$, $4$, or $6$ cycles at arbitrarily large norm** (`0` converge to small cycles!).
   - **`1,024` transverse slopes** ($\dim(W_\alpha \cap W_\pi) = 0$, $2\cos\theta \in \{-\frac{3}{2}, -\frac{1}{2}, +\frac{1}{2}, +\frac{3}{2}\}$, **infinite order by Niven's Theorem**): genuine ergodic contraction (`10,620/10,620` exact $E_8$ starts converge, `0` escapes, empirical $\mathbb{E}[v_\pi] = 1.0652$ vs. $16/15 = 1.0667$, $\hat{\lambda} = -0.0452$ vs. $-0.0462$), producing **genuine 8D non-associative octonion cycles** spanning full $\mathbb{R}^8$ (including a period-`302` cycle with `559/560` non-zero associator triples!).
4. **`[P]`+`[C]` Parenthesization & Chirality Bifurcation (`T_pre` vs `T_post`, and `T_L` vs `T_R`):**
   - For $\alpha = \pi u$ with any lattice-rotating unit $u \notin U_{\text{stab}}$ (`224/240` units), pre-parenthesized $T_{\text{pre}}(x) = (\pi^{-1}\alpha)x = u x$ is a shift-free finite-order isometry (`500/500` constant norm, period `3`), whereas post-parenthesized $T_{\text{post}}(x) = \pi^{-1}(\alpha x - u_r)$ fails to cancel $\pi$ (`500/500` non-zero associators $[\pi^{-1}, \alpha, x]$), requiring shifts on `397/500` starts and changing norms.
   - Flipping left-division $T_L(x) = \pi^{-1}(\alpha x - u_r^L)$ to right-division $T_R(x) = (\alpha x - u_r^R)\pi^{-1}$ on the **exact same transverse $(\alpha, \pi)$** crosses $O_8^+(2)$ half-spinor families ($S^+ \cap S^-$ has odd dimension $\dim = 1$, never $0$!), **nearly doubling the contraction rate** (`E[v_pi]` jumps from `1.0652` to `1.1281` $\approx 1 + 2/15$, drift doubles from `-0.0452` to `-0.0887`, and the cycle spectrum bifurcates completely into periods `6, 12, 24, 28, 76, 924`!).
5. **`[P]`+`[C]` Moufang All-or-Nothing Congruence Collapse:**
   For even-trace $\pi = 1 + e_1$, the left Moufang identity yields $\bar{\pi}(\alpha(\pi y)) \equiv \text{tr}(\alpha\pi)\cdot (\pi y) \pmod{2\mathbb{O}_{\mathbb{Z}}}$, forcing an **exact binary dichotomy** (`0/9,120` mismatches across $N=1,2,3$): $\alpha(\pi\mathbb{O}_{\mathbb{Z}})$ either preserves $\pi\mathbb{O}_{\mathbb{Z}}$ (`smear = 1`, when $\text{tr}(\alpha\pi)$ is even) or smears uniformly across **all `16/16` cosets** (`smear = 16`, when $\text{tr}(\alpha\pi)$ is odd), destroying deterministic $\bmod\,\pi^k$ lifting (`16/16` smear at level 2) while central $\bmod\,2^k\mathbb{O}_{\mathbb{Z}}$ remains deterministic (`0/8` violations). For odd-trace $\pi_{\text{odd}} = \frac{1}{2}(1,\dots,1)$, a triple-smear spectrum `{1, 4, 16}` appears with only `2/240` units ($\pm 1$) normalizing $\pi_{\text{odd}}\mathbb{O}_{\mathbb{Z}}$.
6. **`[P]`+`[C]` Sedenion ($\mathbb{S}$, Dim 16) Zero-Divisor Collatz Collapse:**
   Every one of the `42/42` basis zero-divisors $\alpha = e_i + e_{8+j}$ ($1 \le i \neq j \le 7$) satisfies the exact integer Gram identity $G(G-2I)(G-4I) = 0$ with $\text{tr}(G) = 32, \text{tr}(G^2) = 96$ (`G = L_\alpha^T L_\alpha`), proving the exact spectrum **`{0^4, 2^8, 4^4}`** (`rank = 12`, `dim ker = 4`). Consequently, Sedenion Collatz dynamics simultaneously suffers **1-step catastrophic norm annihilation** ($N \sim 5.85 \times 10^{10} \mapsto O(1)$ on the 4D kernel), **2× norm super-amplification** ($N(\alpha x) = 4 N(x) = 2 N(\alpha) N(x)$ on the 4D stretch eigenspace), and **algebraic ill-definedness of division** (`dim coker = 4`, `8/16` standard basis vectors unsolvable, and a 4D affine family of solutions whenever solvable).

---

## Part 1: Exact $E_8$ Integral Octonion Arithmetic, Norm-2 Lattice Triality, & the Hurwitz Four-Algebra Ladder (`p1_octonion_e8_algebra.c`)

### 1.1 Exact Integer Representation & Refutation of Kirmse's 1924 Lattice (`[R]`+`[C]`)

We use the cyclic Fano multiplication table on $e_0 = 1$ and $e_1, \dots, e_7$ defined by the seven cyclic triples $(e_{(n+1)\bmod 7 + 1}, e_{(n+2)\bmod 7 + 1}, e_{(n+4)\bmod 7 + 1})$ for $n \in \mathbb{Z}/7\mathbb{Z}$. Every element $x \in \mathbb{O}_{\mathbb{Z}}$ is stored as an exact integer vector $X = 2x \in \mathbb{Z}^8$, so that $N(x) = \frac{1}{4}\sum_{i=0}^7 X_i^2 \in \mathbb{Z}_{\ge 0}$ and $2(xy) = \frac{1}{2}(2x)(2y)$ require zero floating-point operations.

- **Kirmse's 1924 mistake (`[R]`+`[C]`):** Taking the extended Hamming code $H_8$ supported directly on the seven Fano quaternionic tetrads $\{0, a, b, c\}$ and their complements yields `240` units, but fails multiplicative closure on **`43,008 / 57,600` (`74.67%`)** unit pairs.
- **Coxeter's Swap(0,1) maximal order $\mathbb{O}_{\mathbb{Z}}$ (`[P]`+`[C]`):** Swapping coordinate bits `0` and `1` in $H_8$ gives the self-dual `[8,4,4]` code $H_8^{(0,1)} \subset \mathbb{F}_2^8$, defining the exact Construction-A lattice $2\mathbb{O}_{\mathbb{Z}} = \{X \in \mathbb{Z}^8 : (X \bmod 2) \in H_8^{(0,1)}\}$ of covolume $16$ (isometric to $E_8$ rescaled to minimal norm $1$). Exhaustive exact integer checks certify:
  - **Closure & norm multiplicativity:** `0 / 57,600` unit×unit violations, `0` norm errors, `0 / 518,400` unit×norm-2 violations.
  - **Exact $E_4(\tau) = 1 + 240\sum \sigma_3(n) q^n$ shell census:** $N=1$: `240`, $N=2$: `2,160`, $N=3$: `6,720`, $N=4$: `17,520` (`0` errors).
  - **Exhaustive $240^3 = 13,824,000$ unit-triple certification:**
    - Left Moufang $x(y(xz)) = ((xy)x)z$: **`0`** errors.
    - Right Moufang $((zx)y)x = z(x(yx))$: **`0`** errors.
    - Middle Moufang $(xy)(zx) = x((yz)x)$: **`0`** errors.
    - Artin 2-generator alternativity: **`0`** errors.
    - **Exact non-zero associator density:** **`12,470,976 / 13,824,000 = 7,217 / 8,000 = 90.212500%`** of all unit triples satisfy $[x, y, z] \neq 0$.

### 1.2 Theorem (`[P]`+`[R]`+`[C]`): The $O_8^+(2)$ Triality Norm-2 Lattice Theorem

> **Theorem 1.1 (`[P]`+`[C]`).** *Let $\pi \in \mathbb{O}_{\mathbb{Z}}$ have $N(\pi) = 2$. By left-alternativity, $\pi(\bar{\pi} y) = (\pi\bar{\pi})y = 2y$, so $2\mathbb{O}_{\mathbb{Z}} \subset \pi\mathbb{O}_{\mathbb{Z}} \subset \mathbb{O}_{\mathbb{Z}}$ and $x \in \pi\mathbb{O}_{\mathbb{Z}} \iff \bar{\pi} x \in 2\mathbb{O}_{\mathbb{Z}}$. The quotient $V = \mathbb{O}_{\mathbb{Z}}/2\mathbb{O}_{\mathbb{Z}} \cong \mathbb{F}_2^8$ equipped with the quadratic form $Q(x) = N(x) \bmod 2$ is the hyperbolic orthogonal space $O_8^+(2)$ (Arf invariant $0$). Then:*
> 1. *Every right lattice $W_\pi^R = \pi\mathbb{O}_{\mathbb{Z}}/2\mathbb{O}_{\mathbb{Z}}$ and every left lattice $W_\pi^L = \mathbb{O}_{\mathbb{Z}}\pi/2\mathbb{O}_{\mathbb{Z}}$ is a maximal totally singular $4$-dimensional subspace of $(V, Q)$ (index $[\mathbb{O}_{\mathbb{Z}} : \pi\mathbb{O}_{\mathbb{Z}}] = 2^4 = 16$).*
> 2. *Across all `2,160` norm-$2$ elements, there are **exactly `135` distinct right lattices** (forming one half-spinor family $S^+$ of $O_8^+(2)$) and **exactly `135` distinct left lattices** (forming the opposite half-spinor family $S^-$), with **zero overlap (`0 / 135`)**. Each lattice is generated by exactly $2160/135 = 16$ norm-$2$ elements.*
> 3. *The `135` right lattices partition cleanly into **`63` even-trace self-conjugate lattices** ($\bar{\pi}\mathbb{O}_{\mathbb{Z}} = \pi\mathbb{O}_{\mathbb{Z}}$) and **`72` odd-trace lattices** (`36` conjugate pairs $\{\pi\mathbb{O}_{\mathbb{Z}}, \bar{\pi}\mathbb{O}_{\mathbb{Z}}\}$), with `0` mixed classes.*
> 4. *No norm-$2$ element generates a right, left, or two-sided ideal: for $\pi = 1 + e_1$, $(\pi b_1) b_2 \notin \pi\mathbb{O}_{\mathbb{Z}}$ fails on `12/64` basis pairs, $b_2(\pi b_1) \notin \pi\mathbb{O}_{\mathbb{Z}}$ fails on `16/64` pairs, and only `16/240` units $u$ stabilize $(\pi u)\mathbb{O}_{\mathbb{Z}} = \pi\mathbb{O}_{\mathbb{Z}}$ while **`224/240` units rotate $\pi\mathbb{O}_{\mathbb{Z}}$ to a distinct lattice**.*

*Proof sketch (`[P]`):* Since $N(\pi y) = 2 N(y) \equiv 0 \pmod 2$, $Q$ vanishes identically on $W_\pi^R$ and $W_\pi^L$; since $\det(L_\pi) = N(\pi)^4 = 16$, both have dimension $4$ in $\mathbb{F}_2^8$. By classical orthogonal geometry, $O_8^+(2)$ contains exactly $2\prod_{k=0}^3 (2^k + 1) = 270$ maximal totally singular $4$-spaces, split into two families $S^+, S^-$ of size `135` characterized by the parity of intersection dimensions: two $4$-spaces lie in the same family iff their intersection has **even** dimension ($\in \{0, 2, 4\}$) and in opposite families iff it has **odd** dimension ($\in \{1, 3\}$). Direct certification in `p1_octonion_e8_algebra.c` verifies all `135` right lattices meet $W_\pi^R$ in dimensions `{4: 1, 2: 70, 0: 64}` (matching $1 + \binom{4}{2}\dots$ in $O_8^+(2)$: $1 + 70 + 64 = 135$), while all `135` right lattices meet $W_\pi^L$ in odd dimensions `{1, 3}` (`0/135` overlap). $\square$

### 1.3 Theorem (`[P]`+`[C]`): The Hurwitz Four-Division-Algebra Contraction Ladder

| Division Algebra | Maximal Order | Units | Norm-2 Elements | Distinct Norm-2 Right Lattices | Index $I_d$ | Exact $\mathbb{E}[v_\pi] = \frac{I_d}{I_d - 1}$ | Threshold $N_{\text{crit}} = 2^{\mathbb{E}[v_\pi]}$ | Drift at $N(\alpha)=3$ | Drift at $N(\alpha)=2$ (transverse) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $\mathbb{R}$ ($d=1$) | $\mathbb{Z}$ | `2` | `2` | `1` (two-sided) | `2` | `2.000000` ($2$) | `4.0000` | **`-0.2877`** (contracting) | `-0.6931` (trivial) |
| $\mathbb{C}$ ($d=2$) | $\mathbb{Z}[i]$ | `4` | `4` | `1` (two-sided) | `2` | `2.000000` ($2$) | `4.0000` | **`-0.2877`** (contracting) | `-0.6931` (trivial) |
| $\mathbb{H}$ ($d=4$) | $\mathbb{H}_{\mathbb{Z}}$ | `24` | `24` | `1` (two-sided) | `4` | `1.333333` ($4/3$) | `2.5198` | **`+0.1744`** (escaping!) | `-0.2310` (degenerate) |
| $\mathbb{O}$ ($d=8$) | $\mathbb{O}_{\mathbb{Z}}$ | `240` | `2,160` | **`135`** ($0$ two-sided!) | `16` | `1.066667` ($16/15$) | **`2.0946`** | **`+0.3593`** (escaping!) | **`-0.0462`** (razor-thin!) |

In $\mathbb{H}_{\mathbb{Z}}$ (independently certified in `p1_octonion_e8_algebra.c`), all `24` norm-$2$ elements generate the **unique** two-sided ideal $(1+i)\mathbb{H}_{\mathbb{Z}}$ of index `4` (with `8` units in each of the `3` nonzero cosets), so any norm-$2$ slope $\alpha$ is associate to $\pi$ and cancels trivially ($\pi^{-1}\alpha \in \mathbb{H}_{\mathbb{Z}}^\times$). Only in $\mathbb{O}_{\mathbb{Z}}$ do `135` distinct right lattices exist, making a non-degenerate norm-$(2,2)$ Collatz map possible right beneath the critical wall $N_{\text{crit}} = 2^{16/15} \approx 2.0946$.

### 1.4 Theorem (`[P]`+`[C]`): Isoclinic $SO(8)$ Rotation & Niven's Theorem Classification of All `2,160` Norm-2 Slopes

> **Theorem 1.2 (`[P]`+`[C]`).** *For any norm-$2$ pair $(\alpha, \pi)$ in $\mathbb{O}_{\mathbb{Z}}$, the linear operator $M = L_{\pi^{-1}} L_\alpha : \mathbb{R}^8 \to \mathbb{R}^8$ ($x \mapsto \pi^{-1}(\alpha x)$) is an orthogonal **isoclinic rotation** in $SO(8)$ satisfying*
> $$M + M^T = \langle \alpha, \pi \rangle I_8, \qquad 2\cos\theta = \langle \alpha, \pi \rangle = \frac{1}{2}\text{tr}(\bar{\pi}\alpha) \in \frac{1}{2}\mathbb{Z}.$$
> *Proof (`[P]`):* Polarize left-alternativity $\bar{u}(ux) = N(u)x$ at $u = \alpha + \pi$: $\bar{\alpha}(\pi x) + \bar{\pi}(\alpha x) = (N(\alpha+\pi) - N(\alpha) - N(\pi))x = 2\langle \alpha, \pi\rangle x$. Since $L_\alpha^T = L_{\bar{\alpha}}$ and $L_{\pi^{-1}} = \frac{1}{2} L_{\bar{\pi}}$, we have $(M + M^T)(x) = \frac{1}{2}(\bar{\pi}(\alpha x) + \bar{\alpha}(\pi x)) = \langle \alpha, \pi\rangle x$. Thus every eigenvalue of $M$ satisfies $\lambda + \lambda^{-1} = \langle \alpha, \pi\rangle$, so all four eigenangles equal $\pm \theta$ with $2\cos\theta = \langle \alpha, \pi\rangle$. By **Niven's Theorem**, a rational value of $2\cos\theta$ corresponds to a rational angle $\theta/\pi \in \mathbb{Q}$ (finite order of $M$) **if and only if** $2\cos\theta \in \{-2, -1, 0, 1, 2\}$. $\square$

Across all `2,160` norm-$2$ slopes relative to $\pi = 1 + e_1$, `p1_octonion_e8_algebra.c` certifies `0 / 2,160` errors in $M + M^T = \langle\alpha,\pi\rangle I_8$ and an exact three-way correspondence:
- **`dim(W_\alpha \cap W_\pi) = 4` (`16` stabilizer slopes):** $2\cos\theta \in \{-2: 1,\; 0: 14,\; +2: 1\}$ $\implies$ finite order $\in \{1, 2, 4\}$.
- **`dim(W_\alpha \cap W_\pi) = 2` (`1,120` finite-order slopes):** $2\cos\theta \in \{-1: 280,\; 0: 560,\; +1: 280\}$ $\implies$ **exact finite order $\in \{3, 4, 6\}$**.
- **`dim(W_\alpha \cap W_\pi) = 0` (`1,024` transverse slopes):** $2\cos\theta \in \{-\frac{3}{2}: 64,\; -\frac{1}{2}: 448,\; +\frac{1}{2}: 448,\; +\frac{3}{2}: 64\}$ $\implies$ **half-integer $2\cos\theta \implies$ irrational eigenangle $\theta/\pi \notin \mathbb{Q}$ and INFINITE ORDER by Niven's Theorem!**

---

## Part 2: Non-Associative Octonion Collatz Dynamics, Artin Collapse, & Parenthesization Bifurcation (`p2_octonion_collatz.c`)

### 2.1 Artin's 2-Generator Collapse Theorem (`[P]`+`[C]`)

> **Theorem 2.1 (`[P]`+`[C]`).** *Any octonion Collatz map generated by a single non-real slope $\alpha$ with scalar shifts and scalar division (e.g. $x \mapsto x/2$ if $2\mid x$ else $\alpha x + 1$) traps every orbit $\{x_t\}$ inside the associative $4$D quaternion subalgebra $\mathbb{R}\langle \alpha, x_0\rangle \cong \mathbb{H}$, with zero associators along the entire trajectory.*

*Proof:* By Artin's Theorem, the subalgebra generated by $\{\alpha, x_0\}$ in any alternative algebra is associative and has dimension $\le 4$ in $\mathbb{O}$; since $1 \in \mathbb{R}\langle\alpha, x_0\rangle$ and scalar multiplication/division preserves this subalgebra, induction gives $x_t \in \mathbb{R}\langle\alpha, x_0\rangle$ for all $t \ge 0$. Certified in `p2_octonion_collatz.c` across `2,400` starts (`48,000` steps): **`0` non-zero associators**, **`0` orbits with $\dim > 4$**. $\square$

### 2.2 Euclidean Coset Structure & True 8D 3-Generator Maps (`[P]`+`[C]`)

Because the $E_8$ covering radius is $1/\sqrt{2} < 1$, $\mathbb{O}_{\mathbb{Z}}$ is left- and right-Euclidean. For $\pi = 1 + e_1$, `p2_octonion_collatz.c` certifies that all `16` cosets of $\mathbb{O}_{\mathbb{Z}}/\pi\mathbb{O}_{\mathbb{Z}}$ are covered by norm-$\le 1$ elements: coset `0` contains `0` units (unique norm-$0$ rep $u_0 = 0$), and each of the `15` nonzero cosets contains **exactly `16` norm-$1$ units** ($15 \times 16 = 240$). Fixing minimal-norm representatives $u_r$ ($u_0 = 0$, $N(u_r) = 1$ for $r \neq 0$), we define the left-divided map $T_L(x) = \pi^{-1} x$ if $\pi \mid_L x$, else $\pi^{-1}(\alpha x - u_{\text{coset}(\alpha x)})$, and its right-divided counterpart $T_R(x) = x\pi^{-1}$ if $\pi \mid_R x$, else $(\alpha x - u_{\text{coset}_R(\alpha x)}^R)\pi^{-1}$.

### 2.3 Refutation of Universal Norm-$(2,2)$ Contraction & The Infinite-Norm Periodic Trap (`[P]`+`[R]`+`[C]`)

> **Theorem 2.2 (`[P]`+`[R]` — Parity Obstruction & Finite-Order Periodic Trapping).**
> 1. *For $\pi = 1 + e_1$, $\bar{\pi}^2 = -2 e_1$, so $\pi^2 \mid_L (\alpha x - u_r) \iff 2 \mid (\alpha x - u_r)$. When $N(\alpha) = 2$ and $u_r \neq 0$ (a unit), $N(\alpha x) = 2N(x)$ is even while $N(u_r) = 1$ is odd, so $\alpha x \not\equiv u_r \pmod{2\mathbb{O}_{\mathbb{Z}}}$ **unconditionally**: extra $\pi$-divisibility ($v_\pi \ge 2$) is IMPOSSIBLE whenever $u_r \neq 0$, and occurs ONLY when $u_r = 0$ and $2 \mid \alpha x$.*
> 2. *For any of the `1,120` dim-$2$ slopes, $M = L_{\pi^{-1}} L_\alpha$ has finite order $k \in \{3, 4, 6\}$ with no eigenvalue $1$ ($\sum_{j=0}^{k-1} M^j = 0$ for $k=3$; $I+M^2 = 0$ for $k=4$; $I+M^3 = 0$ for $k=6$). Whenever an orbit enters a shift pattern of period $p$ with $\sum_{j=0}^{\text{lcm}(p,k)-1} M^{\text{lcm}-1-j} (-\pi^{-1} u_{r_j}) = 0$, $T_L^{\text{lcm}(p,k)}(x) = x$ holds identically at **arbitrarily large norm**, shattering $\mathbb{O}_{\mathbb{Z}}$ into infinitely many unbounded-norm cycles (`[R]`).*

### 2.4 Parenthesization & Chirality Bifurcation (`[P]`+`[C]`)

1. **Pre- vs. Post-Parenthesization ($\alpha = \pi u$, $u \notin U_{\text{stab}}$):** On `500` large $E_8$ starts ($N \sim 10^6$), $T_{\text{pre}}(x) = (\pi^{-1}\alpha)x = ux$ preserves $N(x)$ identically (`500/500`, period `3`, `0` shifts), whereas $T_{\text{post}}(x) = \pi^{-1}(\alpha x - u_r)$ fails to cancel $\pi$ (`500/500` non-zero associators $[\pi^{-1}, \alpha, x]$), requiring non-zero shifts and changing norm on `397/500` starts.
2. **Left- vs. Right-Division ($T_L$ vs. $T_R$) on the exact same transverse $(\alpha, \pi)$:** By $O_8^+(2)$ triality, every transverse slope $\alpha$ ($\dim(W_\alpha^R \cap W_\pi^R) = 0$) intersects the opposite-chirality left lattice $W_\pi^L \in S^-$ in **dimension `1`** (`1,024 / 1,024` transverse slopes have `(dim_R, dim_L) = (0, 1)`), doubling the $u_r = 0$ frequency from `1/16` to `2/16 = 1/8` and making $M_R = R_{\pi^{-1}} L_\alpha$ **non-isoclinic** (splitting $\mathbb{R}^8$ into a 2D plane with $2\cos\theta_1 = -3/2$ and a 6D subspace with $2\cos\theta_2 = -1/2$). Consequently, **$T_R$ contracts nearly twice as fast as $T_L$** (`E[v_pi] = 1.1281` vs. `1.0652`; drift `-0.0887` vs. `-0.0452`) and produces a completely disjoint cycle spectrum.

### 2.5 Full Exact $E_8$ Dynamical Census (`10,620` Exact Starts: Shells $N=1,2,3$ + `1,000` $N=4$ + `500` Large $N \sim 10^6$)

| Octonion Map | Starts | Small Cyc ($N \le 100$) | Mid/Big Cyc ($N > 100$) | Escapes | Emp. $\mathbb{E}[v_\pi]$ | Emp. Drift $\hat{\lambda}$ | Theory $\lambda$ | Mean $\frac{\|[\pi^{-1},\alpha,x]\|}{\|x\|}$ | Non-Zero Assoc. Steps |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `N=(1,2)` unit $e_2$ `[T_L]` | `10,620` | `10,620` | `0` | `0` | `1.0635` | `-0.7368` | `-0.7394` | `0.673` | `67,910 / 72,383` |
| `N=(2,2)` dim-2 ord-3 `[T_L]` | `500` (big) | `0` | **`500`** | `0` | `1.0012` | `-0.0008` | `0` (trapped) | `0.806` | `1,570 / 1,570` |
| `N=(2,2)` dim-2 ord-3 `[T_R]` | `500` (big) | `0` | **`500`** | `0` | `1.0011` | `-0.0008` | `0` (trapped) | `0.806` | `6,098 / 6,098` |
| `N=(2,2)` dim-2 ord-4 `[T_L]` | `500` (big) | `0` | **`500`** | `0` | `1.0007` | `-0.0005` | `0` (trapped) | `0.950` | `2,169 / 2,169` |
| `N=(2,2)` dim-2 ord-6 `[T_L]` | `500` (big) | `0` | **`500`** | `0` | `1.0012` | `-0.0008` | `0` (trapped) | `0.806` | `3,074 / 3,074` |
| `N=(2,2)` trans $2\cos=-\frac{3}{2}$ `[T_L]` | `10,620` | `10,615` | `5` ($N \in [153,763]$) | `0` | **`1.0652`** | **`-0.0452`** | `-0.0462` | `0.622` | `2,166,268 / 2,166,520` |
| `N=(2,2)` trans $2\cos=-\frac{3}{2}$ `[T_R]` | `10,620` | `10,616` | `4` ($N \in [154,271]$) | `0` | **`1.1281`** | **`-0.0887`** | `-0.0924` | `0.611` | `381,760 / 381,876` |
| `N=(2,2)` trans $2\cos=+\frac{1}{2}$ `[T_L]` | `10,620` | `10,619` | `1` ($N = 180$) | `0` | **`1.0615`** | **`-0.0426`** | `-0.0462` | `0.620` | `1,744,723 / 1,748,430` |
| `N=(3,2)` prime smear=1 `[T_L]` | `2,900` | `110` | `0` | `2,748` | **`1.0664`** | **`+0.3594`** | `+0.3593` | `0.503` | `230,646 / 233,161` |
| `N=(3,2)` prime smear=16 `[T_L]` | `2,900` | `14` | `0` | `2,870` | **`1.0628`** | **`+0.3619`** | `+0.3593` | `0.604` | `238,574 / 238,734` |

**Genuine 8D Non-Associative Octonion Cycles (`[C]`):** On all three transverse norm-$(2,2)$ maps, **100% (`10,620/10,620`)** of starts (including all `500` large $N \sim 10^6$ starts) contract into finite cycles with zero escapes (`0` unresolved). Dominant cycles span the **entire 8-dimensional octonion space** (`R8_span_dim = 8`) with massive non-zero cycle associators:
- `trans 2cos=-3/2 [T_L]` (`55` small cycles): period-`15` (`norm=[1..2]`, `dim=8`, `442` non-zero associator triples, `5,046` hits), period-`302` (`norm=[1..11]`, `dim=8`, `559/560` non-zero triples, `1,802` hits), period-`5` (`norm=[3..3]`, `dim=5`, `2,098` hits). The `5` mid-norm cycles (`min_norm` $\in [153, 763]$, all period `13`, `dim=8`) are exact finite-radius Diophantine resonances of $13\arccos(-3/4)/(2\pi) = 5.00465$ (residual angle $1.67^\circ \implies$ balance radius $R^2 \lesssim 1,150$).
- `trans 2cos=-3/2 [T_R]` (`128+` small cycles): completely distinct spectrum dominated by periods `6, 12, 24, 28`, plus a genuine 8D **period-`924` cycle** at `min_norm = 171`.
- `trans 2cos=+1/2 [T_L]` (`123` small cycles): period-`156` (`norm=[1..58]`, `dim=8`, `557/560` non-zero triples, `1,962` hits), period-`14` (`1,954` hits), period-`49` (`dim=8`, `559/560` non-zero triples).

---

## Part 3: Mod-$\pi$ Coset Automaton, Moufang Congruence-Collapse Obstruction, & $G_2(\mathbb{Z})$ Symmetry (`p3_coset_and_g2.c`)

### 3.1 Theorem (`[P]`+`[C]`): The Moufang Congruence-Collapse Obstruction

> **Theorem 3.1 (`[P]`+`[C]`).** *For any norm-$2$ element $\pi \in \mathbb{O}_{\mathbb{Z}}$ and any $\alpha, y \in \mathbb{O}_{\mathbb{Z}}$, combining $\bar{\pi} = \text{tr}(\pi) - \pi$, the left Moufang identity $\pi(\alpha(\pi y)) = (\pi\alpha\pi)y$, and the Artin-quadratic identity $\pi\alpha\pi = \text{tr}(\alpha\pi)\pi - 2\bar{\alpha}$ yields the exact identity*
> $$\bar{\pi}(\alpha(\pi y)) = \text{tr}(\pi)\,\alpha(\pi y) - \text{tr}(\alpha\pi)\,(\pi y) + 2\bar{\alpha} y.$$
> *Hence modulo $2\mathbb{O}_{\mathbb{Z}}$:*
> 1. *For **even-trace $\pi$** ($\text{tr}(\pi) \equiv 0 \pmod 2$, `63` right lattices): $\bar{\pi}(\alpha(\pi y)) \equiv \text{tr}(\alpha\pi)\cdot (\pi y) \pmod{2\mathbb{O}_{\mathbb{Z}}}$, forcing an **all-or-nothing binary dichotomy**:*
>    - *$\text{tr}(\alpha\pi)$ even $\implies \alpha(\pi\mathbb{O}_{\mathbb{Z}}) \subseteq \pi\mathbb{O}_{\mathbb{Z}}$ (`smear = 1`, exact congruence preservation).*
>    - *$\text{tr}(\alpha\pi)$ odd $\implies \alpha(\pi\mathbb{O}_{\mathbb{Z}})$ smears bijectively onto **all `16/16` cosets** of $\mathbb{O}_{\mathbb{Z}}/\pi\mathbb{O}_{\mathbb{Z}}$ (`smear = 16`, total congruence destruction).*
> 2. *For **odd-trace $\pi$** ($\text{tr}(\pi) \equiv 1 \pmod 2$, `72` right lattices): $\bar{\pi}(\alpha(\pi y)) \equiv (\alpha - \text{tr}(\alpha\pi))(\pi y) \pmod{2\mathbb{O}_{\mathbb{Z}}}$, producing a triple-smear spectrum `{1, 4, 16}` in which only `2/240` units ($\pm 1$) preserve $\pi\mathbb{O}_{\mathbb{Z}}$.*

**Exact Certifications (`p3_coset_and_g2.c`):**
- Even-trace $\pi = 1 + e_1$ across **`9,120`** elements (`0 / 9,120` Moufang-parity mismatches):
  - $N=1$ (`240`): `112` smear-1, `128` smear-16, `0` other.
  - $N=2$ (`2,160`): `1,136` smear-1, `1,024` smear-16, `0` other.
  - $N=3$ (`6,720`): `3,136` smear-1, `3,584` smear-16, `0` other.
- Odd-trace $\pi_{\text{odd}} = \frac{1}{2}(1,1,1,1,1,1,1,1)$: $N=1$ gives `{1: 2, 4: 70, 16: 168}`; $N=2$ gives `{1: 32, 4: 1680, 16: 448}`.
- **Direct residue-class lifting comparison (`mod 2^k` vs. `mod pi^k`):** Central $4\mathbb{O}_{\mathbb{Z}}$ lifts deterministically with `0/8` violations even for transverse $\alpha$. By contrast, perturbing $x \mapsto x + 2\pi y \in \pi^3\mathbb{O}_{\mathbb{Z}}$ shifts $T_L(x) \bmod 2\mathbb{O}_{\mathbb{Z}}$ by $\bar{\pi}(\alpha(\pi y)) \bmod 2\mathbb{O}_{\mathbb{Z}}$, which is deterministic (`1/16`) for dim-$2$ slopes but smears across **all `16/16` elements of $W_\pi$** for transverse slopes — proving that non-associativity annihilates $\pi$-adic Syracuse cylinder lifting precisely on the ergodically contracting transverse regime!

### 3.2 $G_2(\mathbb{Z})$ Equivariance & Sharp Unconditional Norm-Ball Bound (`[P]`+`[C]`)

- **$G_2(\mathbb{Z})$ Monomial Symmetry (`[C]`):** Enumerating signed coordinate permutations preserving both Fano multiplication and $H_8^{(0,1)}$ while fixing $e_1$ (and hence $\pi = 1 + e_1$) certifies a subgroup of order **`96`** inside $G_2(\mathbb{Z}) = \text{Aut}(\mathbb{O}_{\mathbb{Z}})$. An explicit order-$3$ automorphism $\phi$ is certified to `0/9,600` multiplication errors and `0/2,400` Collatz equivariance errors $\phi(T_{\alpha,\pi}(x)) = T_{\phi(\alpha),\pi}(\phi(x))$.
- **Sharp Finite-Ball Contraction Theorem for $N(\alpha)=1, N(\pi)=2$ (`[P]`+`[C]`):** Since $\sqrt{N(T_L(x))} \le \frac{\sqrt{N(x)} + 1}{\sqrt{2}}$, we have strict contraction $N(T_L(x)) < N(x)$ whenever $\sqrt{N(x)} > 1 + \sqrt{2} \iff N(x) > 3 + 2\sqrt{2} \approx 5.8284$, i.e. **$N(x) \ge 6$**. Thus every orbit enters the finite ball $N(x) \le 5$ in $O(\log N(x_0))$ steps. Certified sharp in `p3_coset_and_g2.c`: shell $N=5$ has `111/20,000` non-decreasing elements, while shells $N=6$ and $N=7$ have **`0/20,000`** violations each.

---

## Part 4: Sedenion ($\mathbb{S}$, Dim 16) Zero-Divisor Collapse & Complete Cayley–Dickson Tower (`p4_sedenion_collapse.c`)

### 4.1 Theorem (`[P]`+`[C]`): Sedenion Exact `{0^4, 2^8, 4^4}` Gram Spectrum & Collatz Collapse

Using exact integer Cayley–Dickson doubling $(a,b)(c,d) = (ac - \bar{d}b, da + b\bar{c})$ on $\mathbb{S}_{\mathbb{Z}} = \mathbb{Z}^{16}$, `p4_sedenion_collapse.c` certifies:

1. **Failure of Alternativity & Norm Multiplicativity (`[C]`):** For $\alpha = e_1 + e_{10}$ ($N=2$) and $z = -e_6 + e_{11}$ ($N=2$), $\alpha z = 0$ ($N=0 \neq 4$), while $N(\alpha(\alpha z)) = 0 \neq 8 = N(\alpha^2 z)$.
2. **Exact `{0^4, 2^8, 4^4}` Spectrum across All `42/42` Basis Zero-Divisors (`[P]`+`[C]`):** For every basis pair $\alpha = e_i + e_{8+j}$ ($1 \le i \neq j \le 7$), the integer Gram matrix $G_\alpha = L_\alpha^T L_\alpha \in \mathbb{Z}^{16\times 16}$ satisfies the exact integer matrix polynomial $G_\alpha(G_\alpha - 2I)(G_\alpha - 4I) = 0$ with $\text{tr}(G_\alpha) = 32$ and $\text{tr}(G_\alpha^2) = 96$ (`42/42` verified). Solving $m_0 + m_2 + m_4 = 16$, $2m_2 + 4m_4 = 32$, $4m_2 + 16m_4 = 96$ proves the unique exact spectrum **`{0^4, 2^8, 4^4}`** (`rank(L_alpha) = 12`, `dim ker(L_alpha) = 4`).
3. **Triple Dynamical Breakdown (`[C]`):**
   - **1-Step Catastrophic Norm Annihilation:** Across `100/100` massive states $x \in \ker(L_\alpha)$ up to $N(x) = 58,520,666,938$, $\alpha x = 0$ identically, collapsing $T_{\text{sed}}(x)$ to $N = O(1)$ in **1 step**.
   - **2× Super-Amplification & Dispersion:** Across `100/100` states in the 4D eigenspace $E_4(G_\alpha)$, $N(\alpha x) = 4N(x) = 2N(\alpha)N(x)$ (breaking Hurwitz norm multiplicativity upward by $2\times$); generic random states in $\mathbb{Z}^{16}$ disperse over $N(\alpha x)/(N(\alpha)N(x)) \in [0.4958, 1.5895]$.
   - **Ill-Defined Division:** For zero-divisor $\pi = e_1 + e_{10}$, $\dim\text{coker}(L_\pi) = 4$ leaves `8/16` standard basis targets **unsolvable**, while every solvable target $z = \pi y_0$ admits a **4D affine family** $y_0 + \ker(L_\pi)$ of solutions (`4/4` independent kernel shifts verified).

### 4.2 Complete Summary Table Across All Five Cayley–Dickson Algebras

| Algebra (Dim) | Comm. | Assoc. | Alt. | Normed Div. | Norm-2 Index $I_d$ | Norm-2 Right Lattices | $N(\alpha)=3, N(\pi)=2$ Regime | Signature Collatz Pathology / Phenomenon |
| :--- | :---: | :---: | :---: | :---: | ---: | ---: | :--- | :--- |
| $\mathbb{R}$ (`1`, $\mathbb{Z}$) | Yes | Yes | Yes | Yes | `2` | `1` (2-sided) | **Contracting (`-0.2877`)** | Classic `3x+1`; unique index-2 critical-strip delicacy |
| $\mathbb{C}$ (`2`, $\mathbb{Z}[i]$) | Yes | Yes | Yes | Yes | `2` | `1` (2-sided) | **Contracting (`-0.2877`)** | Exact 2-adic cylinder lifting; deterministic mod-$\pi^k$ |
| $\mathbb{H}$ (`4`, $\mathbb{H}_{\mathbb{Z}}$) | **No** | Yes | Yes | Yes | `4` | `1` (2-sided) | **Escaping (`+0.1744`)** | Unique 2-sided norm-2 ideal; non-commutative left/right split |
| $\mathbb{O}$ (`8`, $\mathbb{O}_{\mathbb{Z}}$) | **No** | **No** | Yes | Yes | `16` | **`135`** ($0$ 2-sided) | **Escaping (`+0.3593`)** | $O_8^+(2)$ triality; Niven finite-order traps vs. 8D transverse contraction (`-0.0462`); Moufang `1`/`16` smear; $T_L$/$T_R$ chirality bifurcation |
| $\mathbb{S}$ (`16`, $\mathbb{S}_{\mathbb{Z}}$) | **No** | **No** | **No** | **No** | N/A (ZD) | Singular (`rank 12`) | **Ill-defined** | `{0^4, 2^8, 4^4}` Gram collapse: 1-step kernel annihilation, 2× super-amplification, non-unique/unsolvable division |

---

## Honest Epistemic Barrier (`[H]`)

1. **What Continent 294 (`Test 321`) proves and seals:** The Hurwitz–Cayley–Dickson ladder rigorously explains why rational-integer `3x+1` sits in a uniquely delicate algebraic niche: $\mathbb{Z}$ and $\mathbb{Z}[i]$ are the **only** maximal orders in normed division algebras where a norm-$2$ prime has index $2$ (putting $N(\alpha)=3$ below $N_{\text{crit}} = 4$). By $\mathbb{H}_{\mathbb{Z}}$ ($I_4 = 4$) and $\mathbb{O}_{\mathbb{Z}}$ ($I_8 = 16$), the $N(\alpha)=3$ map is already supercritical; the sole surviving contracting non-unit regime in $\mathbb{O}_{\mathbb{Z}}$ is the `1,024`-slope transverse norm-$(2,2)$ family ($\lambda = -\frac{1}{15}\log 2$), and beyond dimension `8`, Sedenion zero divisors destroy normed division algebra Collatz dynamics outright.
2. **What remains unproved (honest barrier):**
   - For the `1,024` transverse norm-$(2,2)$ octonion maps ($\lambda \approx -0.0462$), our `10,620`-start census certifies `100%` convergence with zero escapes, and Theorem 1.2 rules out exact finite-order $SO(8)$ linear traps via Niven's Theorem; however, **proving unconditional global convergence** (ruling out sparse infinite-norm escaping trajectories or infinitely many ever-higher Diophantine-resonance cycles from rational approximations to $\arccos(\pm 1/4)/(2\pi)$ and $\arccos(\pm 3/4)/(2\pi)$) remains an **open problem** of the same fundamental difficulty as rational Collatz—made even harder in $\mathbb{O}_{\mathbb{Z}}$ because Theorem 3.1 proves that **non-associativity destroys $\bmod\,\pi^k$ cylinder lifting** (`smear = 16/16`) precisely on the contracting transverse slopes!
   - Nothing in the octonion or sedenion algebraic obstructions resolves the classical rational `3x+1` conjecture in $\mathbb{Z}$; Continent 294 cleanly maps and seals the outer boundary of the normed division algebra tower.

---

## Reproducibility & Verification Manifest

All four C11 verification stages (`oct_common.h`, `p1_octonion_e8_algebra.c`, `p2_octonion_collatz.c`, `p3_coset_and_g2.c`, `p4_sedenion_collapse.c`) compile cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (zero warnings) and execute under `(ulimit -v 240000 && timeout 12s ...)` via `replay.sh`:
- `p1_octonion_e8_algebra`: `0.133s`, exit `0`
- `p2_octonion_collatz`: `2.865s`, exit `0`
- `p3_coset_and_g2`: `0.086s`, exit `0`
- `p4_sedenion_collapse`: `0.003s`, exit `0`
- Full `replay.sh` (compilation + all 4 stages): `5.694s`, exit `0`.
