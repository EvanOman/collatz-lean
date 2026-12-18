# Wave 159B — Continent 303 (Test 330) & Continent 304 (Test 331): Jacobi Theta / Sum-of-$k$-Squares / Eisenstein $E_4, E_6$ / Gauss–Hurwitz Class Numbers & Algebraic Coding Theory / Golay $[23,12,7]$ / Reed–Muller $RM(r,5)$

> **Wave Status:** Stage-1 Fast-Kill, Exact Proofs & Independent Zero-Float Replay Verification (`0` LOC Lean per `docs/METHODOLOGY.md`; Candidate Dossier `#118` queued for Stage-2 cross-model refereeing).
> - **Part I — Continent 303 (`Elimination Filter Test 330`):** Unconditional 4-map kills for $w_2 \le 2$ ($r_2 > 0$) and $w_2 = 4$ ($r_3 = 0$) across all 4 maps (catching & proving exact exhaustion refutations `R1–R4` on `3x+5` and `5x+1`), plus $w_2 \neq 3$ killed on `3x+1` (leaving $w_2=3$ as the unique surviving pure Lagrange stratum vs `33/404` real cycles); global $2$-adic collapse $v_2(\sigma_1)=v_2(\sigma_3)=v_2(\sigma_5)$ equating $\{32\nmid r_4\}=\{16\nmid r_6\}=\{64\nmid r_8\}=\{4\nmid \sigma_5\}$; new exact `max chain = 1` 4-map gem $3\nmid r_6(x)$ & 4-map kill $5\nmid r_6(x)$; complete $2$-adic $r_3$ classification ($v_2(r_3)=2$ impossible) & exact Jacobsthal-sum unmasking of $\mathcal{L}_3(x)$ at $p=7$; & complete odd Heegner-7 cycles (`4/404`, identical to pure odd-$h(-x)$) plus beyond-299 pure $w_2=4$ witness `3x+3275 {7, 103}`. Independently replay-verified (`EXIT 0`, `5.9 s`).
> - **Part II — Continent 304 (`Elimination Filter Test 331`):** Universal sliding-window cyclic & linear-code divergence kill + **Universal Simplex $S_m$ ($m\ge 3$) Non-Overlapping Block-Confinement Total Positive Kill** (ZERO positive integers survive for any $m\ge 3$, sharp at $m=2$ witnessing `3x-1 {5,7}`); exhaustive `10,424`-codeword exact rational-seed census across 6 cyclic codes + Extended Self-Dual Golay $\mathcal{G}_{24}$ (`0` nontrivial `3x+1` cycles; smallest $|d|$ cycles inside $\mathcal{G}_{23}$: `3y+41,137` and inside $\mathcal{G}_{24}$: `3y+481`); exact `3x+1`/`3x-1` dyadic half-cut MacWilliams reflection duality $A_k^\perp(3x-1)=-A_k^\perp(3x+1)$ (`k\ge 2`); exact cyclic syndrome-shift & 1-Lipschitz law (`0/2M` errors); exact Reed–Muller $RM(r,5)$ hierarchy climb & `3x-1` degree-lag law (Syracuse `3x+1` saturates simultaneous max `NL=12` & Berlekamp–Welch covering radius `d_2=6`); & forensic refutation of spurious $\mathcal{G}_{24}$ repulsion across `404` cycles (`\chi^2 = 14.49 -> 7.43`). Independently replay-verified (`EXIT 0`, `2.75 s`).

---

## PART I — Continent 303 (Elimination Filter Test 330)

# Wave 159B-A — Continent 303 (Elimination Filter Test 330)

**Domain:** Jacobi Theta Functions $\theta_3(q)^k$, Sum-of-$k$-Squares Representation Functions $r_k(x_t)$ ($k \in \{2, 3, 4, 6, 8, 24\}$), Lagrange Decomposition Strata $w_2(x_t) \in \{1, 2, 3, 4\}$, Eisenstein Series $E_4, E_6$, and Gauss–Hurwitz–Kronecker Class Numbers $H(4x_t), H(x_t)$ Along Accelerated Collatz Orbits

**Epistemic Tags:** `[P]` proved rigorously from first principles; `[C]` exact integer / zero-float computational certification (`0` errors); `[R]` classical literature theorem; `[H]` honest epistemic barrier.

---

## Executive Summary & Headline Findings

Continent 303 audits the completely untouched arithmetic geometry of sums of $k$ squares, Jacobi theta series $\theta_3(q)^k$, Eisenstein series $E_4(q), E_6(q)$, Ramanujan's $\Delta(q)$ / $\tau(x)$, and Hurwitz–Kronecker class numbers $H(D)$ along the four accelerated odd Collatz-type maps
$$T_{c,d}(x) = \frac{cx + d}{2^{a(x)}}, \qquad a(x) = v_2(cx + d), \qquad (c,d) \in \{(3,1), (3,-1), (3,5), (5,1)\},$$
calibrated against Gate-0 controls and the complete catalog of **404** nontrivial ($K \ge 2$) primitive positive $3x \pm d$ cycles (`1 <= |d| <= 299`, odd, $3 \nmid d$, $x_{\min} \le 200{,}000$, totaling **5,943** nodes, $\max K = 89$, $\max x = 2{,}277{,}097$) plus the **3** positive $5x + 1$ cycles.

### Headline Proved Results (`[P]` + `[C]`)
1. **Unconditional 4-Map Kills of Lagrange Strata $w_2 \le 2$ (`r_2 > 0`) and $w_2 = 4$ (`r_3 = 0`) (Theorem 1.1 & 1.2):** Both pure strata unconditionally kill all nontrivial cycles and all divergent orbits across **all four maps** (`3x+1`, `3x-1`, `3x+5`, `5x+1`), verified with `0` exceptions across all `500,000` odd $x < 1{,}000{,}000$.
2. **Active Refutations of Naive Chain/Step Bounds (Refutations R1–R3):**
   - **R1 (`3x+5` on $w_2 \le 2$):** The naive claim "$a_t \ge 3$ on `3x+5` for $x \equiv 1 \pmod 4$" is **REFUTED** (`52,460` counterexamples $< 10^6$ with $x \equiv 5 \pmod 8$, where $a_t = 2$ exactly); furthermore $x = 5$ ($w_2(5) = 2$) is an imprimitive fixed point $T_{3,5}(5) = 5$. The true `[P]` law is $a_t \ge 2$ and strict decrease for all $x > 5$, still unconditionally killing all nontrivial ($K \ge 2$) cycles and divergent orbits.
   - **R2 (`5x+1` `max chain = 1` on $w_2 \le 2$):** **REFUTED** by $5 \to 13$ (`w_2 = 2, 2`; max chain $= 5$ from $x_0 = 8{,}405$; `52,460` integers $< 10^6$ with $w_2 \le 2$ stay in $1 \pmod 4$). Replaced by the exact `[P]` $2$-adic exhaustion identity $v_2(3x_{t+1} + 1) = v_2(3x_t + 1) - 1$, forcing exit in at most $v_2(3x_0 + 1) - 1$ steps.
   - **R3 (`5x+1` `max chain = 1` on $w_2 = 4$):** **REFUTED** by $31 \to 39$ (`w_2 = 4, 4`; max chain $= 9$ from $x_0 = 524{,}287$; `31,250` integers $< 10^6$ stay in $7 \pmod 8$). Replaced by the exact `[P]` $2$-adic exhaustion identity $v_2(x_{t+1} + 1) = v_2(x_t + 1) - 2$, forcing exit in exactly $\lfloor(v_2(x_0 + 1) - 1)/2\rfloor$ steps.
3. **Uniqueness & Exact Separation of $w_2 = 3$ (Theorem 1.3):** On `3x+1`, the entire complement $w_2(x_t) \neq 3$ ($\subseteq \{1, 5, 7\} \pmod 8$) is **unconditionally killed** (`7 mod 8` is a one-way $2$-adic sink exiting exclusively to $3 \pmod 8$; excluding it yields exact Karp cycle mean $\mu^* = \log_2 3 - 2 = -0.415037 < 0$). Hence **`w_2 = 3` (pure exact 3-square integers) is the UNIQUE surviving pure Lagrange stratum on `3x+1`**. In stark Gate-0 separation, `w_2 != 3` **survives** as real nontrivial cycles on `3x-1` (`{5, 7}`, $w_2 = \{2, 4\}$), `3x+5` (`{23, 37, 29}`, $w_2 = \{4, 2, 2\}$), and `33 / 404` (`8.17%`) of the `3x ± d` catalog, and has positive Karp cycle mean $\mu^* = +1.321928$ on `5x+1`.
4. **Exact Jacobi / Eisenstein Valuation Collapses & Zero-Float Divisibility Kills (Theorems 2.1–2.4):**
   - Cross-certified $\theta_3(q)^4, \theta_3(q)^6, \theta_3(q)^8$ (`x <= 2,000`), $E_4^3 - E_6^2 = 1728\Delta$ (`n <= 500`), and $691 r_{24}(x) = 16\sigma_{11}(x) + 33152\tau(x)$ (`odd x <= 500`) in exact `__int128` arithmetic with **`0` errors**.
   - **Global $2$-adic collapse (`[P]`):** For every odd $x \ge 1$ and every odd $k \ge 1$, $v_2(\sigma_k(x)) = v_2(\sigma_1(x))$ identically (`0` exceptions $< 10^6$). Consequently, the four $2$-adic non-divisibility sets are **100% identical**:
     $$\{32 \nmid r_4(x)\} = \{16 \nmid r_6(x)\} = \{64 \nmid r_8(x)\} = \{4 \nmid \sigma_5(x)\} \subset \{32 \nmid r_6(x)\} \subset \{r_2(x) > 0\} \subset \{x \equiv 1 \pmod 4\},$$
     yielding unconditional 4-map kills across all four maps.
   - **Four-Map Exact `max chain = 1` Kill for $3 \nmid r_6(x_t)$ (`[P]`):** $3 \nmid r_6(x)$ forces **both** $x \equiv 3 \pmod 4$ and $3 \mid x$ (`0` exceptions $< 10^6$), giving **exact `max chain = 1`** across all four maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`) and `0 / 404` + `0 / 3` cycles.
   - **Two-Congruence Kill for $5 \nmid r_6(x_t)$ (`[P]`):** $5 \nmid r_6(x)$ forces **both** $x \equiv 1 \pmod 4$ and $x \in \{0, 1, 4\} \pmod 5$ (`0` exceptions $< 10^6$), unconditionally killing all four maps and forcing **exact `max chain = 1` on `5x+1`** (since $(5x+1)/2 \equiv 3 \pmod 5$ is a quadratic nonresidue mod 5).
   - **3-Adic Kill for $3 \nmid r_4(x_t)$ (`= 3 \nmid r_8 = 3 \nmid \sigma_5`, `[P]`):** On $3 \nmid x_t$ ($t \ge 1$), forces $x_t \equiv 1 \pmod 3$, which forces $a_t$ even ($\ge 2$) and unconditionally kills `3x+1`, while surviving on `5x+1` (`{1, 3}`) and `8 / 404` `3x ± d` cycles.
5. **Gauss–Hurwitz Three-Square & Class-Number Classification (Theorems 3.1–3.2):**
   - Cross-certified $r_3(x) = 12 H(4x)$ ($x \equiv 1,5 \pmod 8$), $r_3(x) = 24 H(x)$ ($x \equiv 3 \pmod 8$), and $r_3(x) = 0$ ($x \equiv 7 \pmod 8$) against reduced binary quadratic form enumeration (`x <= 20,000`, `0` errors).
   - Complete $2$-adic classification of $r_3(x)$ (`odd x <= 200,000`, `0` errors): $v_2(r_3(x)) = 1 \iff x = m^2$; **$v_2(r_3(x)) = 2$ is impossible (`0` occurrences)**; $v_2(r_3(x)) = 3 \iff x = p^{4a+1} m^2$ with prime $p \equiv 3, 5 \pmod 8$, $p \nmid m$.
   - **Refutation R4:** Unlike pure odd-$h(-x)$ ($x \equiv 3 \pmod 4$, unconditionally killed on `3x+1`, `3x-1`, `3x+5`), the condition $16 \nmid r_3(x)$ does **not** force $x \equiv 3 \pmod 4$ (it admits $x = m^2$ and $p^{4a+1} m^2$ with $p \equiv 5 \pmod 8$), surviving in `9 / 404` `3x ± d` cycles and `5x+1` `{1, 3}`.
6. **100% Forensic Unmasking of All Divisor & $L(1, \chi)$ Lag-1 Correlations (`[P]` + `[C]`):**
   - Every apparent correlation in $\log(r_4/x)$ (`-0.201` on `3x±1`, `+0.542` on `3x+5`), $\log(r_8/x^3)$ (`-0.241` on `3x±1`, `+0.886` on `3x+5`, `-0.490` on `5x+1`), and $\mathcal{L}_3(x) = r_3(x)/(\pi\sqrt{x})$ (`-0.230` raw on `3x+1`, `-0.187` on `5x+1`) is forensically unmasked as **pure finite-prime Euler-factor arithmetic ($p \in \{2, 3, 5, 7\}$)** — including the exact Jacobsthal character-sum law $\sum_{x \pmod 7} \bigl(\frac{-x}{7}\bigr)\bigl(\frac{-(cx+d)}{7}\bigr) = -\bigl(\frac{c}{7}\bigr) = +1$ at $p = 7$. After dividing out $p \in \{2, 3, 5, 7\}$, residual $\mathcal{L}_3$ lag-1 correlation collapses to noise (`+0.0079` on `3x+1`, `+0.0026` on `3x+5`).
7. **Complete `404`-Cycle + `3` `5x+1`-Cycle Atlas & Odd Heegner Cycles (`[C]`):**
   - Exactly **`4 / 404`** real `3x ± d` cycles live 100% inside the 7 odd Heegner numbers $\{3, 7, 11, 19, 43, 67, 163\}$: `3x+23 {7, 11}`, `3x+55 {7, 19}`, `3x+119 {11, 19}`, and `3x+247 {7, 67}` (identical to all `4 / 404` pure odd-$h(-x)$ cycles!). Adding `1` (`h(-4)=1`) adds `3x+11 {1, 7}` and `5x+1 {1, 3}`.
   - Although `0 / 404` cycles with $|d| \le 299$ are pure $w_2 = 4$, we construct and certify the explicit primitive positive witness **`3x + 3275`: `{7, 103}`** (`w_2 = 4, 4`, $r_3 = 0, 0$), proving non-vacuous Gate-0 separation for Theorem 1.2 as well.

---

## Part 1: Fermat Two-Square, Gauss–Legendre Three-Square, and Lagrange $w_2(x_t)$ Strata (`p1_lagrange_squares.c`)

For odd $x \ge 1$, let $w_2(x) := \min\{k \ge 1 : r_k(x) > 0\} \in \{1, 2, 3, 4\}$. By Fermat's two-square theorem and Legendre's three-square theorem (`[R]`):
- $w_2(x) = 1 \iff x = m^2$ (forces $x \equiv 1 \pmod 8$);
- $w_2(x) = 2 \iff x \neq \square$ and $2 \mid v_p(x)$ for every prime $p \equiv 3 \pmod 4$ (forces $x \equiv 1 \pmod 4$);
- $w_2(x) = 4 \iff r_3(x) = 0 \iff x \equiv 7 \pmod 8$;
- $w_2(x) = 3$ otherwise.

Cross-certification against direct brute-force sums of squares (`p1_lagrange_squares.c`): **`0` errors** for $w_2 \le 2$ across all `500,000` odd $x < 1{,}000{,}000$, and **`0` errors** for $w_2 \le 3$ across all `25,000` odd $x < 50{,}000$.

### Exact Strata Census vs. Landau–Ramanujan Asymptotic (`[C]`)
Among odd $x < 1{,}000{,}000$ ($N_{\text{odd}} = 500{,}000$):
| Stratum | Exact Count | Empirical Density | Asymptotic Law |
| :--- | ---: | ---: | :--- |
| $w_2 = 1$ | `500` | `0.1000%` | $1/\sqrt{N} \to 0$ |
| $w_2 = 2$ | `104,462` | `20.8924%` | $K_{\text{LR}}/\sqrt{\ln N} \to 0$ |
| $w_2 \le 2$ (`r_2 > 0`) | `104,962` | `20.9924%` | $K_{\text{LR}}/\sqrt{\ln 10^6} = 20.5607\%$ (`ratio = 1.0210`) |
| $w_2 = 3$ | `270,038` | `54.0076%` | $75\% - K_{\text{LR}}/\sqrt{\ln N} \to 75.0000\%$ |
| $w_2 = 4$ (`r_3 = 0`) | `125,000` | `25.0000%` | Exact `25.0000%` ($x \equiv 7 \pmod 8$) |

Here $K_{\text{LR}} \approx 0.76422365$ is the Landau–Ramanujan constant; since $r_2(2^j u) > 0 \iff r_2(u) > 0$, odd integers carry the exact same $K_{\text{LR}}/\sqrt{\ln N}$ leading density as all integers, leaving $w_2 = 3$ at density $3/4 - K_{\text{LR}}/\sqrt{\ln N} \to 75\%$.

### Theorem 1.1 (Unconditional 4-Map Kill of $w_2 \le 2$, with Refutations R1 & R2) `[P]`+`[C]`
Every odd $x$ with $w_2(x) \le 2$ satisfies $x \equiv 1 \pmod 4$. Consequently, no nontrivial ($K \ge 2$) cycle and no divergent orbit can remain in $w_2(x_t) \le 2$ on any of the four maps:
1. **`3x+1`:** $3x+1 \equiv 0 \pmod 4 \implies a_t \ge 2 \implies T_{3,1}(x) \le (3x+1)/4 < x$ strictly for all $x > 1$ (`0` exceptions among `104,961` odd $x > 1$ with $w_2 \le 2$).
2. **`3x-1`:** $3x-1 \equiv 2 \pmod 4 \implies a_t = 1$ and $x_{t+1} - 1 = \frac{3}{2}(x_t - 1) \implies v_2(x_{t+1} - 1) = v_2(x_t - 1) - 1$ (`0` exceptions). Every $x_0 > 1$ exhausts $1 \pmod 4$ in exactly $v_2(x_0 - 1) - 1$ steps.
3. **`3x+5` (Refutation R1):** $3x+5 \equiv 0 \pmod 4 \implies a_t \ge 2$ (`0` exceptions), **refuting** the claim $a_t \ge 3$ (`52,460` counterexamples $< 10^6$ with $x \equiv 5 \pmod 8$ have $a_t = 2$, and $x = 5$, $w_2(5) = 2$, is an imprimitive fixed point $T_{3,5}(5) = 5$). For all $x > 5$, $T_{3,5}(x) \le (3x+5)/4 < x$ strictly (`0` exceptions), so all nontrivial cycles and divergent orbits are still unconditionally killed.
4. **`5x+1` (Refutation R2):** $5x+1 \equiv 2 \pmod 4 \implies a_t = 1$ (`0` exceptions), **refuting** `max chain = 1` (witness: $5 \to 13$, both $w_2 = 2$; `52,460` integers $< 10^6$ with $w_2 \le 2$ have $x \equiv 5 \pmod 8$ and remain in $1 \pmod 4$). Instead, the exact identity
   $$3x_{t+1} + 1 = 3\frac{5x_t + 1}{2} + 1 = \frac{5(3x_t + 1)}{2} \implies v_2(3x_{t+1} + 1) = v_2(3x_t + 1) - 1$$
   (`0` exceptions) forces every positive odd $x_0 \equiv 1 \pmod 4$ to exit $1 \pmod 4$ in exactly $v_2(3x_0 + 1) - 1$ steps, unconditionally killing all cycles (even fixed points) and all divergent orbits.

### Theorem 1.2 (Unconditional 4-Map Kill of $w_2 = 4$, with Refutation R3) `[P]`+`[C]`
Every odd $x$ with $w_2(x) = 4$ satisfies $x \equiv 7 \pmod 8$ (`0` exceptions among `125,000` integers $< 10^6$), unconditionally killing all cycles and all divergent orbits across all four maps:
1. **`3x+1`:** $a_t = 1$ and $v_2(x_{t+1} + 1) = v_2(x_t + 1) - 1$, exhausting $7 \pmod 8$ in exactly $v_2(x_0 + 1) - 2$ steps (`0` exceptions).
2. **`3x-1`:** $3x-1 \equiv 4 \pmod 8 \implies a_t = 2 \implies T_{3,-1}(x) = (3x-1)/4 < x$ strictly (`0` exceptions).
3. **`3x+5`:** $3x+5 \equiv 2 \pmod 8 \implies a_t = 1$ and $(3(8k+7)+5)/2 = 12k+13 \equiv 1 \pmod 4 \implies$ **exact `max chain = 1`** (`0` exceptions).
4. **`5x+1` (Refutation R3):** $5x+1 \equiv 4 \pmod 8 \implies a_t = 2$ (`0` exceptions), **refuting** `max chain = 1` (witness: $31 \to 39$, both $\equiv 7 \pmod 8$; `31,250` integers $< 10^6$ stay in $7 \pmod 8$). Instead,
   $$x_{t+1} + 1 = \frac{5x_t + 1}{4} + 1 = \frac{5(x_t + 1)}{4} \implies v_2(x_{t+1} + 1) = v_2(x_t + 1) - 2$$
   (`0` exceptions), exhausting $7 \pmod 8$ in exactly $\lfloor(v_2(x_0 + 1) - 1)/2\rfloor$ steps!

### Theorem 1.3 (Unconditional Kill of $w_2 \neq 3$ on `3x+1` & Gate-0 Separation) `[P]`+`[C]`
**Proof:** Any orbit with $w_2(x_t) \neq 3$ for all $t \ge 0$ lies in $\{1, 5, 7\} \pmod 8$. On `3x+1`, if $x_{t_0} \equiv 7 \pmod 8$, then $T_{3,1}(x_{t_0}) \equiv 3 \pmod 8$ (forbidden) if $x_{t_0} \equiv 7 \pmod{16}$, or $\equiv 7 \pmod 8$ with $v_2(x+1)$ strictly decreasing if $x_{t_0} \equiv 15 \pmod{16}$. Since $x_{t_0} > 0$, staying in $7 \pmod 8$ forever is impossible, so the orbit can **never visit $7 \pmod 8$ at all**; it must stay in $\{1, 5\} \pmod 8 = 1 \pmod 4$, where $T_{3,1}$ strictly decreases to $1$. $\square$

Exact Karp maximum cycle mean $\mu^*$ of $\log_2(c) - a(x)$ on the mod-64 transition digraph restricted to $\{1, 5, 7\} \pmod 8$, alongside exact longest consecutive chains (`odd x_0 < 1,000,000`, excluding fixed points):
| Map | `w_2 <= 2` max chain ($x_0$) | `w_2 = 4` max chain ($x_0$) | `w_2 != 3` max chain ($x_0$) | `w_2 = 3` max chain ($x_0$) | Karp $\mu^*$ on $\{1,5,7\}\bmod 8$ (excl. trapped $7$-sink) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `11` (`165685`) | `17` (`524287`) | `18` (`699049`) | `16` (`501153`) | **`-0.415037`** (`7 -> {1,5}` edge: **NO**) |
| `3x-1` | `8` (`32257`) | `9` (`524287`) | **`INF` (`{5, 7}`)** | `15` (`983473`) | **`+0.584963`** (`7 -> {1,5}` edge: YES) |
| `3x+5` | `11` (`828425`) | **`1` (`7`)** | **`INF` (`{23, 37, 29}`)** | `18` (`466021`) | **`+0.084963`** (`7 -> {1,5}` edge: YES) |
| `5x+1` | `5` (`8405`) | `9` (`524287`) | `14` (`641023`) | `19` (`634197`) | **`+1.321928`** (`7 -> {1,5}` edge: YES) |

### Exact $4 \times 4$ Transition Matrices $P(w_2(x_{t+1}) \mid w_2(x_t))$ & Proved Structural Zeros (`[P]`+`[C]`)
Measured across all `500,000` odd $x < 1{,}000{,}000$ (zero truncation):
- **`3x+1`:** `w2=4 -> w2<=2` is **identically `0.00000`** ($7 \pmod 8 \to \{3, 7\} \pmod 8$, split `0.50000 / 0.50000` into `w2=3, 4`). Meanwhile `P(w2=2 | w2=3) = 0.40911` (`1.96×` ambient) because $x \equiv 3 \pmod 8 \implies y \equiv 1 \pmod 4$, and `P(w2=2 | w2=2) = 0.27704` (`1.33×` ambient) because $3 \nmid y$ removes the $p=3$ obstruction to $r_2 > 0$, multiplying $r_2 > 0$ density by exactly $4/3$.
- **`3x-1`:** `P(w2=4 | w2=1) = 0.00000` (`[P]`: $x = m^2 \equiv 1 \pmod 8 \implies (3x-1)/2 \equiv 1 \pmod 4$) AND **`P(w2=1 | w2=4) = 0.00000` (`[P]`)**: $3x - 1 = 4m^2 \implies m^2 \equiv 2 \pmod 3$, impossible!
- **`3x+5`:** `P(w2=4 | w2=4) = 0.00000` (`max chain = 1`), and `P(w2=2 | w2=4) = 0.54179` (`2.59×` ambient = $2 \times 4/3$, combining $y \equiv 1 \pmod 4$ and $3 \nmid y$).
- **`5x+1`:** `P(w2<=2 | w2=1) = 0.00000` (`[P]`: $m^2 \equiv 1 \pmod 8 \implies (5x+1)/2 \equiv 3 \pmod 4$) AND **`P(w2=1 | w2=2) = 0.00000` (`[P]`)**: $5x + 1 = 2m^2 \implies m^2 \equiv 3 \pmod 5$, impossible!

---

## Part 2: Exact Jacobi $r_4, r_6, r_8, r_{24}$ & Eisenstein $E_4, E_6$ Valuation Laws (`p2_jacobi_eisenstein_divisors.c`)

### Stage A: Exact Direct $\theta_3(q)^k$, $E_4$, $E_6$, $\Delta(q)$ Cross-Certification (`[C]`)
Using direct polynomial convolutions in exact `int64_t` (`N <= 2,000`) and `__int128` (`N <= 500`), every modular identity was certified with **`0` errors**:
- $\theta_3(q)^4$: $r_4(x) = 8 \sigma_1(x)$ (`odd x <= 2,000`: **`0` errors**);
- $\theta_3(q)^6$: $r_6(x) = (16 \chi_{-4}(x) - 4) \sum_{d \mid x} \chi_{-4}(d) d^2 = \begin{cases} 12\,\sigma_{2,\chi_{-4}}(x) & x \equiv 1 \pmod 4, \\ -20\,\sigma_{2,\chi_{-4}}(x) & x \equiv 3 \pmod 4 \end{cases}$ (`odd x <= 2,000`: **`0` errors**);
- $\theta_3(q)^8$ & $E_4$: $r_8(x) = 16 \sigma_3(x) = \frac{1}{15}[q^x] E_4(q)$ (`odd x <= 2,000`: **`0` errors**);
- Eisenstein discriminant identity $E_4(q)^3 - E_6(q)^2 = 1728 \Delta(q)$ (`all n <= 500`: **`0` errors**), simultaneously certifying $[q^x]E_6(q) = -504 \sigma_5(x)$ and Ramanujan's $\tau(x)$;
- $\theta_3(q)^{24}$: $691 \, r_{24}(x) = 16 \sigma_{11}(x) + 33152 \tau(x)$ (`odd x <= 500`: **`0` errors**).

### Theorem 2.1 (Global $2$-Adic Collapse & 4-Map Kills) `[P]`+`[C]`
For any odd integer $k \ge 1$ and any odd prime $p$, $1 + p^k = (1 + p)(1 - p + p^2 - \dots + p^{k-1})$ has an odd second factor, so $v_2(1 + p^k) = v_2(1 + p)$. By Lifting The Exponent, for every odd $x \ge 1$:
$$v_2(\sigma_1(x)) = v_2(\sigma_3(x)) = v_2(\sigma_5(x)) = \sum_{\substack{p^e \parallel x \\ e \text{ odd}}} \bigl(v_2(p + 1) + v_2(e + 1) - 1\bigr).$$
Similarly, for $r_6(x)$, any prime $p \equiv 3 \pmod 4$ with odd exponent contributes $v_2(p^2 - 1) \ge 3 \implies 32 \mid r_6(x)$, while $p \equiv 1 \pmod 4$ contributes $v_2(e + 1)$. Hence (`0` exceptions across all `500,000` odd $x < 1{,}000{,}000$):
1. **4-Way Square Law:** $\{16 \nmid r_4\} = \{8 \nmid r_6\} = \{32 \nmid r_8\} = \{2 \nmid \sigma_5\} = \{x = m^2\}$.
2. **4-Way $2$-Adic Law:** $\{32 \nmid r_4\} = \{16 \nmid r_6\} = \{64 \nmid r_8\} = \{4 \nmid \sigma_5\} = \{m^2 \text{ or } p^{4a+1}m^2 : p \equiv 1 \pmod 4\} \subset \{32 \nmid r_6\} \subset \{r_2(x) > 0\} \subset \{x \equiv 1 \pmod 4\}$.
3. **Corollary:** Every one of $32 \nmid r_4(x_t)$, $16 \nmid r_6(x_t)$, $32 \nmid r_6(x_t)$, $64 \nmid r_8(x_t)$, and $4 \nmid \sigma_5(x_t)$ **unconditionally kills all nontrivial cycles and all divergent orbits across all four maps** (via Theorem 1.1).

### Theorem 2.2 ($3$-Adic & $5$-Adic Jacobi $r_6$ Kills — Exact `max chain = 1` Gems) `[P]`+`[C]`
1. **Universal 4-Map `max chain = 1` Kill for $3 \nmid r_6(x_t)$:**
   - If $x \equiv 1 \pmod 4$, then $r_6(x) = 12 \sigma_{2,\chi_{-4}}(x) \equiv 0 \pmod 3$.
   - If $x \equiv 3 \pmod 4$, then any prime $p \equiv 3 \pmod 4$ with $p \neq 3$ satisfies $\chi_{-4}(p) p^2 \equiv -1 \pmod 3$, so an odd exponent forces $3 \mid \sigma_{2,\chi_{-4}}(p^e)$. Since $x \equiv 3 \pmod 4$ requires an odd total multiplicity of primes $\equiv 3 \pmod 4$, avoiding $3 \mid r_6(x)$ **forces $v_3(x)$ odd (hence $3 \mid x$)**!
   - Because $3 \mid x_t \implies 3 \nmid T_{c,d}(x_t)$ on **all four maps** (`3x+1`, `3x-1`, `3x+5`, `5x+1`), **$3 \nmid r_6(x_t)$ has exact `max chain = 1` across all four maps** (`0` exceptions `< 10^6`).
2. **4-Map Kill & `5x+1` Exact `max chain = 1` Kill for $5 \nmid r_6(x_t)$:**
   - If $x \equiv 3 \pmod 4$, $r_6(x) = -20 \sigma_{2,\chi_{-4}}(x) \equiv 0 \pmod 5$, forcing **$x \equiv 1 \pmod 4$** (unconditional 4-map kill via Theorem 1.1).
   - Moreover, for every prime $p \neq 5$, $\chi_{-4}(p) p^2 \equiv \chi_{-4}(p)\bigl(\frac{p}{5}\bigr) = \bigl(\frac{-5}{p}\bigr) \pmod 5$. Avoiding $5 \mid \sigma_{2,\chi_{-4}}(x)$ forces every odd-exponent prime $p \neq 5$ to satisfy $\bigl(\frac{-5}{p}\bigr) = +1$; multiplying over $p \mid x$ with $\chi_{-4}(x) = +1$ gives $\bigl(\frac{x}{5}\bigr) = +1$ when $5 \nmid x$, i.e. **$x \in \{0, 1, 4\} \pmod 5$** (`0` exceptions `< 10^6`).
   - On `5x+1`, $x_t \equiv 1 \pmod 4 \implies a_t = 1 \implies x_{t+1} = (5x_t+1)/2 \equiv 3 \pmod 5 \notin \{0, 1, 4\} \pmod 5$, so **`5 \nmid r_6(x_t)` has exact `max chain = 1` on `5x+1`**!

### Theorem 2.3 (Odd-Prime Divisibility Laws for $r_4, r_8, E_6$) `[P]`+`[C]`
- **3-Adic Kill on `3x+1`:** $\{3 \nmid r_4\} = \{3 \nmid r_8\} = \{3 \nmid \sigma_5\}$ (`0` exceptions). For $3 \nmid x_t$ ($t \ge 1$ on $3x \pm d$), every $p \equiv 2 \pmod 3$ has even exponent, forcing $x_t \equiv 1 \pmod 3$. On `3x+1`, $x_{t+1} \equiv (-1)^{a_t} \pmod 3$ forces $a_t$ even ($\ge 2$), strictly decreasing to $1$ (**unconditional kill on `3x+1`**). On `3x-1` and `3x+5`, it forces $a_t$ odd (does not kill modularly); on `5x+1`, it survives in `{1, 3}`.
- **Exact Prime Equivalences & QR Restrictions (`0` exceptions `< 10^6`):** Because $\gcd(3, p-1) = 1$ for $p \in \{5, 11\}$, $\{5 \nmid r_4\} = \{5 \nmid r_8\}$ and $\{11 \nmid r_4\} = \{11 \nmid r_8\}$ identically. Conversely, $7 \nmid r_8(x)$ (with $7 \nmid x$) forces $x \in \{1, 2, 4\} \pmod 7$ (collapsing density from `71.56%` to `19.88%`), and $11 \nmid \sigma_5(x)$ (with $11 \nmid x$) forces $\bigl(\frac{x}{11}\bigr) = +1$.

### Non-Divisibility Densities & Exact Longest Chains (`odd x_0 < 1,000,000`) `[C]`
| Predicate | Density | `3x+1` max ($x_0$) | `3x-1` max ($x_0$) | `3x+5` max ($x_0$) | `5x+1` max ($x_0$) |
| :--- | ---: | :---: | :---: | :---: | :---: |
| `32!\|r4 (=64!\|r8=16!\|r6=4!\|s5)` | `10.524%` | `8` (`58309`) | `7` (`124673`) | `9` (`150869`) | `5` (`467477`) |
| `32!\|r6` | `18.892%` | `10` (`15533`) | `7` (`32257`) | `9` (`150869`) | `5` (`8405`) |
| `3!\|r4 (=3!\|r8=3!\|s5)` | `25.576%` | `7` (`946177`) | `11` (`844579`) | `15` (`569353`) | **`INF` (`1`)** |
| **`3!\|r6`** | `6.909%` | **`1` (`3`)** | **`1` (`3`)** | **`1` (`3`)** | **`1` (`3`)** |
| **`5!\|r6`** | `14.741%` | `7` (`291345`) | `9` (`128001`) | `6` (`102405`) | **`1` (`1`)** |
| `5!\|r4 (=5!\|r8)` | `62.609%` | `36` (`898815`) | `INF` (`5`) | `27` (`466065`) | `INF` (`1`) |
| `7!\|r4` | `71.562%` | `33` (`506331`) | `INF` (`5`) | `INF` (`11`) | `INF` (`1`) |
| `7!\|r8` | `19.876%` | `10` (`33651`) | `12` (`269567`) | `INF` (`23`) | `11` (`157007`) |
| `11!\|r4 (=11!\|r8)` | `85.339%` | `65` (`457515`) | `INF` (`5`) | `INF` (`3`) | `INF` (`1`) |
| `13!\|r4` | `82.690%` | `92` (`736287`) | `INF` (`5`) | `INF` (`3`) | `INF` (`1`) |
| `7!\|r6` / `11!\|r6` / `13!\|r6` | `74.3% / 81.9% / 63.7%` | `34 / 52 / 31` | `INF / INF / 33` | `INF / INF / INF` | `INF / INF / INF` |
| `13!\|r8` | `62.879%` | `27` (`557697`) | `INF` (`5`) | `INF` (`3`) | `INF` (`1`) |

### Forensic Unmasking of $\log(r_4/x)$, $\log(r_8/x^3)$, $v_2(r_4)$, $v_3(r_4)$ Lag-1 Correlations (`[C]`+`[P]`)
Zero-truncation Pearson correlations across `odd x < 1,000,000` (all odd `N = 500,000` / coprime-to-3 `N = 333,333`):
| Map | $\log(r_4/x)$ (all / $3 \nmid x$) | $\log(r_8/x^3)$ (all / $3 \nmid x$) | $v_2(r_4)$ (all / $3 \nmid x$) | $v_3(r_4)$ (all / $3 \nmid x$) | Forensic Small-Prime Mechanism |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `3x+1` | `-0.1090 / -0.2008` | `-0.0459 / -0.2414` | `-0.0211 / -0.0189` | `-0.0106 / -0.0085` | $5 \mid x \implies 5 \nmid y \Rightarrow \operatorname{Corr}(\mathbf{1}_{5\mid x},\mathbf{1}_{5\mid y}) = -1/4 = -0.250$ |
| `3x-1` | `-0.1090 / -0.2009` | `-0.0459 / -0.2414` | `-0.0267 / -0.0288` | `-0.0216 / -0.0200` | Identical $p=5$ mutual exclusion (`-0.2414` vs `-0.250`) |
| `3x+5` | `+0.2942 / +0.5420` | `+0.1685 / +0.8864` | `-0.0173 / -0.0183` | `+0.0422 / +0.0435` | $5 \mid x \iff 5 \mid y$ (`+1.000` conservation of dominant $p=5$ mode!) |
| `5x+1` | `-0.3951 / -0.0295` | `-0.4904 / -0.0029` | `-0.0585 / -0.0279` | `-0.0112 / -0.0067` | $3 \mid x \implies 3 \nmid y$ (`-1/2 = -0.500` on all odd; collapses to `-0.0029` on $3 \nmid x$!) |

---

## Part 3: Gauss's Three-Square Theorem & Hurwitz–Kronecker Class Numbers (`p3_hurwitz_class_numbers.c`)

### Stage 3A & 3B: Exact Gauss–Hurwitz Certification & Complete $2$-Adic Law (`[P]`+`[C]`+`[R]`)
Computing exact $r_3(x)$ for all `100,000` odd $x \le 200{,}000$ via exact $r_2$ convolution and cross-checking against reduced positive-definite binary quadratic form enumeration (`odd x <= 20,000`):
- $r_3(x) = 12 H(4x)$ on $x \equiv 1, 5 \pmod 8$: **`0` errors**;
- $r_3(x) = 24 H(x)$ on $x \equiv 3 \pmod 8$ (including $x = 3$: $24 \cdot (1/3) = 8$) and $v_2(r_3(x)) = 3 + v_2(H(x))$: **`0` errors**;
- $r_3(x) = 0$ and $H(4x) = 2 H(x)$ on $x \equiv 7 \pmod 8$: **`0` errors**;
- Gauss genus theory (`squarefree x <= 20,000`): $2 \nmid h(-x) \iff x$ prime ($x \equiv 3 \pmod 4$): **`0` errors**; $2^{\omega(x)} \mid h(-4x)$ ($x \equiv 1 \pmod 4, x > 1$): **`0` errors**; Dirichlet/Rédei prime split $4 \mid h(-4p)$ ($p \equiv 1 \pmod 8$) and $2 \parallel h(-4p)$ ($p \equiv 5 \pmod 8$): **`0` errors**.

**Theorem 3.1 (Complete $2$-Adic Classification of $r_3(x)$) `[P]`+`[C]`:**
Writing odd $x = d m^2$ ($d$ squarefree) and using $r_3(dm^2) = r_3(d)\prod_{p^a \parallel m}\bigl(p^a + (1 - (\frac{-d}{p}))\frac{p^a-1}{p-1}\bigr)$ together with Gauss genus theory yields (`odd x <= 200,000`, **`0` errors**):
- $v_2(r_3(x)) = 1 \iff x = m^2$ (`224` hits $\le 200{,}000$);
- **$v_2(r_3(x)) = 2$ is IMPOSSIBLE (`0` hits)**;
- $v_2(r_3(x)) = 3 \iff x = p^{4a+1} m^2$ with prime $p \equiv 3, 5 \pmod 8$, $p \nmid m$ (`12,300` hits $\le 200{,}000$).

### Stage 3C: Odd Class-Number Kills & Refutation R4 (`[P]`+`[C]`)
- **Pure odd-$h(-x_t)$** (squarefree $x_t \equiv 3 \pmod 4$ with $2 \nmid h(-x_t)$, i.e. primes $p \equiv 3 \pmod 4$) and **pure odd-$H(x_t)$** ($x_t \equiv 3 \pmod 4$, $2 \nmid (3H(x_t))$) both force $x_t \equiv 3 \pmod 4$, which **unconditionally kills all cycles and divergent orbits on `3x+1`** (exhausting in $v_2(x_0+1)-1$ steps), **`3x-1`** ($a_t \ge 2$, strictly decreasing), and **`3x+5`** (exhausting in $v_2(x_0+5)-1$ steps via $x_{t+1}+5 = \frac{3}{2}(x_t+5)$)!
- **Refutation R4:** The condition $16 \nmid r_3(x_t)$ ($v_2(r_3) \le 3$) does **not** force $x_t \equiv 3 \pmod 4$ (it admits $x = m^2 \equiv 1 \pmod 8$ and $p^{4a+1}m^2$ with $p \equiv 5 \pmod 8$), is **not** modularly killed on `3x+1`, and survives in the real `5x+1` cycle `{1, 3}` (and `9 / 404` `3x ± d` cycles).

| Predicate (`x <= 200,000`) | Density | `3x+1` max ($x_0$) | `3x-1` max ($x_0$) | `3x+5` max ($x_0$) | `5x+1` max ($x_0$) |
| :--- | ---: | :---: | :---: | :---: | :---: |
| `odd h(-x)` [prime $p \equiv 3 \pmod 4$] | `9.006%` | `7` (`89599`) | `9` (`113963`) | `5` (`251`) | `5` (`37967`) |
| `odd H(x)` [$p^{4a+1}m^2$, $p \equiv 3 \pmod 4$] | `12.251%` | `7` (`89599`) | `9` (`113963`) | `5` (`251`) | `6` (`27827`) |
| `16!\|r3(x)` [$v_2(r_3) \le 3$] | `12.524%` | `9` (`13789`) | `6` (`21661`) | `7` (`57349`) | **`INF` (`1`)** |

### Stage 3D: Singular-Series Distribution & Forensic Euler-Factor Unmasking of $\mathcal{L}_3(x)$ (`[P]`+`[C]`)
For $\mathcal{L}_3(x) := r_3(x)/(\pi\sqrt{x})$ on $x \not\equiv 7 \pmod 8$ (`N = 75,000`, zero truncation), empirical means match the exact $2$-adic singular series to 5 digits:
- $x \equiv 1 \pmod 8$: `2.999912` (exact `3`), $\sigma = 1.2416$;
- $x \equiv 3 \pmod 8$: `2.000013` (exact `2`), $\sigma = 0.8261$;
- $x \equiv 5 \pmod 8$: `3.000063` (exact `3`), $\sigma = 1.2418$;
- Overall ($x \not\equiv 7 \pmod 8$): `2.666663` (exact `8/3`).

Successively dividing out the finite-prime Euler factors $f_2(x) \in \{2, 3\}$ ($p=2$), $f_p(x) = (1 - (\frac{-x}{p})/p)^{-1}$ for $p \in \{3, 5, 7\}$ completely unmasks all lag-1 $\mathcal{L}_3$ correlations across all four maps:

| Map | $N_{\text{pairs}}$ | Raw $\mathcal{L}_3$ | Mod-8 ($p=2$) | Mod-24 ($p=2,3$) | Mod-120 ($p=2,3,5$) | Mod-840 ($p=2,3,5,7$) |
| :--- | ---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `62,500` | **`-0.229596`** | **`-0.002096`** | `+0.019319` | `+0.058166` | **`+0.007881`** |
| `3x-1` | `56,253` | `-0.130164` | `-0.006993` | `-0.026835` | `+0.068259` | `+0.023436` |
| `3x+5` | `50,003` | `+0.128109` | `-0.044514` | `+0.032143` | `+0.054431` | **`+0.002583`** |
| `5x+1` | `56,252` | **`-0.186628`** | `-0.133439` | **`+0.020941`** | `+0.030768` | `-0.022823` |

**Exact Mechanism (`[P]`):**
1. **`p = 2` (Mod-8):** On `3x+1`, every $x_t \equiv 3 \pmod 8$ (mean `2`) transitions exclusively to $1, 5 \pmod 8$ (mean `3`), generating the entire `-0.2296` (`-57σ`) raw anticorrelation; dividing by $f_2$ immediately collapses `3x+1` to `-0.0021`.
2. **`p = 3` (Mod-24):** On `5x+1`, $x_t \equiv 1, 5 \pmod 8$ forces $a_t = 1$, cycling $x \bmod 3$ as $2 \to 1 \to 0 \to 2$ ($f_3: 1.50 \to 0.75 \to 1.00 \to 1.50$), producing `-0.220` inside fixed $(1,5 \to 1,5)$ and `-0.133` overall; dividing by $f_3$ collapses `5x+1` to `+0.0209`.
3. **`p = 7` Jacobsthal Character-Sum Law (Mod-120 $\to$ Mod-840):** Because $\bigl(\frac{2}{7}\bigr) = +1$, the Legendre symbol $\bigl(\frac{-T_{c,d}(x)}{7}\bigr) = \bigl(\frac{-(cx+d)}{7}\bigr)$ is **independent of $a_t$**, yielding the exact Jacobsthal sum
   $$\sum_{x \pmod 7} \left(\frac{-x}{7}\right)\left(\frac{-(cx+d)}{7}\right) = -\left(\frac{c}{7}\right) = +1 \qquad \text{for BOTH } c = 3 \text{ and } c = 5!$$
   This positive $p = 7$ correlation explains the uniform positive bump at Mod-120 (`+0.058, +0.068, +0.054, +0.031`) and its collapse to white noise upon dividing out $f_7$ at Mod-840!

---

## Part 4: Complete `404`-Cycle (`3x ± d`) + `3` `5x+1`-Cycle Atlas (`p4_404_cycles_squares_theta.c`)

Exact corpus recovery verified with `0` discrepancies: **`404` cycles**, **`5,943` nodes**, `max K = 89`, `max x = 2,277,097`, plus all `3` positive `5x+1` cycles (`{1,3}`, `{13,33,83}`, `{17,43,27}`). Every node invariant is computed with exact integer arithmetic (`0` overflows).

### Pure-Cycle Census Across `404` (`3x ± d`) + `3` (`5x+1`) Cycles (`[C]`)
| Pure-Cycle Property | `404` (`3x ± d`) | `5x+1` | Witnesses / Gate-0 Diagnosis |
| :--- | :---: | :---: | :--- |
| Pure $w_2 \le 2$ (`r_2 > 0`) | **`8 / 404` (`1.98%`)** | `0/3` | `3x+17 {1,5}`, `3x+97 {13,17,37}`, `3x+101 {37,53,65}`, `3x+145 {1,37}`, `3x+229` (×2), `3x+281` (×2) — all $d \equiv 1 \pmod 4, d > 1$ |
| Pure $w_2 = 3$ (exact 3-sq) | `2 / 404` (`0.50%`) | `0/3` | `3x+119 {11, 19}`, `3x+247 {11, 35}` |
| Pure $w_2 = 4$ (`r_3 = 0`) | `0 / 404` (`0.00%`) | `0/3` | Beyond-299 primitive witness certified: **`3x+3275 {7, 103}`** (`PASS`)! |
| Pure $w_2 \neq 3$ (`{1,5,7} mod 8`) | **`33 / 404` (`8.17%`)** | `0/3` | `3x-1 {5,7}`, `3x+5 {23,37,29}`, `3x+11 {1,7}`, `3x+13 {319,...}` (non-vacuous separation from Theorem 1.3!) |
| Pure $32 \nmid r_4$ (`=64!\|r8=16!\|r6=4!\|s5`) | **`4 / 404` (`0.99%`)** | `0/3` | `3x+17 {1,5}`, `3x+97 {13,17,37}`, `3x+145 {1,37}`, `3x+281 {25,89,137,173}` |
| Pure $32 \nmid r_6$ | `8 / 404` (`1.98%`) | `0/3` | Same `8` cycles as pure $w_2 \le 2$ |
| Pure $3 \nmid r_4$ (`=3!\|r8=3!\|s5`) | **`8 / 404` (`1.98%`)** | **`1/3`** | `3x+11 {1,7}`, `3x+35 {13,37,73,127}`, `3x+55 {7,19}`, `3x+59` ($K=6$), `3x-115` ($K=5$), `3x+145`, `3x+203`, `3x+247`; `5x+1 {1,3}` |
| Pure $3 \nmid r_6$ | `0 / 404` (`0.00%`) | `0/3` | Vacuously `0` for all $3x+d$ ($3 \nmid d$) & $5x+1$ since $3 \mid x$ forced (`[P]`) |
| Pure $5 \nmid r_6$ | **`1 / 404` (`0.25%`)** | `0/3` | Unique witness: `3x+17 {1, 5}` |
| Pure $5 \nmid r_4$ (`=5!\|r8`) / $7 \nmid r_4$ / $7 \nmid r_8$ | `66 / 60 / 13` | `2/2/0` | `3x-1 {5,7}`, `3x+5 {23,37,29}` (for `7!\|r8`) |
| Pure odd $h(-x)$ / odd $H(x)$ | **`4 / 404` (`0.99%`)** | `0/3` | Identical to the 4 odd Heegner-7 cycles below! |
| Pure $16 \nmid r_3(x)$ (`v_2 \le 3`) | `9 / 404` (`2.23%`) | **`1/3`** | `3x+7 {5, 11}`, ..., and `5x+1 {1, 3}` |
| **Pure Odd Heegner-7 `{3,7,11,19,43,67,163}`** | **`4 / 404` (`0.99%`)** | `0/3` | **`3x+23 {7,11}`**, **`3x+55 {7,19}`**, **`3x+119 {11,19}`**, **`3x+247 {7,67}`** |
| **Pure Odd Heegner-8 `{1,3,7,11,19,43,67,163}`** | **`5 / 404` (`1.24%`)** | **`1/3`** | Above 4 + **`3x+11 {1,7}`** + **`5x+1 {1,3}`** |

### Extreme Cycles & Size-Matched Baseline Audit (`5,943` Nodes) (`[C]`)
- **Min / Max mean $\mathcal{L}_3(x)$ (all $r_3 > 0$):**
  - Min = `1.582888` ($\widetilde{\mathcal{L}}_3 = 0.527629$): `3x+145 {1, 37}` (both $\equiv 1 \pmod 3$, minimizing $f_3 = 0.75$);
  - Max = `4.194854` ($\widetilde{\mathcal{L}}_3 = 1.586286$): `3x+295 {761, 1289, 2081, 3269, 5051, 1931}` (all 6 nodes $\equiv 2 \pmod 3$, maximizing $f_3 = 1.50$).
- **Min / Max mean $r_4/(8x) = \sigma_1/x$ & $r_8/(16x^3) = \sigma_3/x^3$:**
  - Min = `1.000597` / `1.000000`: `3x+295 {937, 1553, 2477, 3863, 2971, 1151}` (pure large-prime 6-cycle);
  - Max = `1.231169` / `1.005845`: `3x+247 {11, 35}`.
- **Node-Level Calibration vs. `(6)` & `(6|d|)` Baselines:** Every metric (`w_2`, `32!|r4`, `16!|r3`, $\sigma_1/x$, $\sigma_3/x^3$) matches the `(6|d|)` primitivity baseline to within `~1%`, except `3!|r4` (`37.78%` vs `32.46%`) and `mean L3_norm` (`0.9718` vs `1.0417`). Forensic mod-3 audit unmasks both simultaneously: the `5,943` cycle nodes carry **`54.047%` $x \equiv 1 \pmod 3$ vs `45.953%` $x \equiv 2 \pmod 3$** (an arithmetic bias from $a_t = 1$ outnumbering even $a_t$ on positive $d$ cycles); normalizing by $f_3$ collapses `mean L3/(f2*f3)` to `0.88762` (Cycles) vs `0.89573` `(6)` vs `0.90250` `(6|d|)`.

---

## Honest Epistemic Barrier (`[H]`) — Sealing Continent 303 (Test 330)

Every unconditional kill proved in Continent 303 — $w_2 \le 2$, $w_2 = 4$, $w_2 \neq 3$, $32 \nmid r_4 = 16 \nmid r_6 = 64 \nmid r_8 = 4 \nmid \sigma_5$, $32 \nmid r_6$, $3 \nmid r_6$, $5 \nmid r_6$, $3 \nmid r_4 = 3 \nmid r_8 = 3 \nmid \sigma_5$, and odd $h(-x)$ — reduces **100% to finite-modulus residue confinement** in $\mathbb{Z}/2^m\mathbb{Z}$, $\mathbb{Z}/3\mathbb{Z}$, or $\mathbb{Z}/5\mathbb{Z}$ (`1 mod 4`, `7 mod 8`, `{1,5,7} mod 8`, `3|x`, `1 mod 3`, `{0,1,4} mod 5`). Conversely:
1. The unique surviving Lagrange stratum $w_2 = 3$ has asymptotic density $75\%$ and spans $\{1, 3, 5\} \pmod 8$, offering **zero** modular contraction barrier on `3x+1`.
2. Higher-level Jacobi/Eisenstein/Hurwitz observables ($\log(r_4/x)$, $\log(r_8/x^3)$, $\mathcal{L}_3(x) \propto L(1, \chi_{-4x})$) exhibit **zero global dynamical memory** along Collatz orbits: every apparent lag-1 correlation and cycle-node anomaly is completely accounted for by exact local Euler factors at $p \in \{2, 3, 5, 7\}$ and $\gcd(x, 6|d|) = 1$ primitivity.
3. No modular-form coefficient ($E_4, E_6, \Delta$, $\theta_3^k$) or class number ($H(4x), H(x)$) imposes an archimedean or global obstruction to hypothetical large `3x+1` cycles or divergent orbits once $x_t$ is free to mix across $\{1, 3, 5\} \pmod 8$ and $\{1, 2\} \pmod 3$.

Continent 303 (`Test 330`) is therefore **sealed** with clean `[P]` theorems, exact `[C]` certifications, four explicit refutations (`R1–R4`), and a complete `404+3`-cycle atlas.

---

## Replay Verification Manifest

All four C11 programs compile cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and pass end-to-end under `(ulimit -v 240000 && timeout 12s ...)` via `replay.sh` (`exit 0`, total wall time `~5.9s`):
- `p1_lagrange_squares.c` — Lagrange $w_2$ cross-certification, 4-map kills, refutations `R1–R3`, $4 \times 4$ transition matrices, Karp $\mu^*$ (`~2.0s`, exit `0`).
- `p2_jacobi_eisenstein_divisors.c` — Direct $\theta_3^k, E_4, E_6, \Delta, r_{24}$ cross-certification, $2$-adic / $3$-adic / $5$-adic valuation laws, 16-predicate chain census, lag-1 correlations (`~2.4s`, exit `0`).
- `p3_hurwitz_class_numbers.c` — Exact $r_3$ vs. reduced-form $H(D)$ cross-certification, Gauss genus $2$-adic classification, odd-$h(-x)$ / $16 \nmid r_3$ chains, $\mathcal{L}_3$ Euler-factor unmasking (`~0.5s`, exit `0`).
- `p4_404_cycles_squares_theta.c` — Exact `404` (`5,943`-node) + `3` `5x+1`-cycle atlas, all odd Heegner cycles, `3x+3275 {7, 103}` witness, extreme cycles, `(6)` / `(6|d|)` baselines (`~0.5s`, exit `0`).
- `replay.sh` — Full compile-and-run replay harness (`exit 0`).


---

## PART II — Continent 304 (Elimination Filter Test 331)

# Wave 159B-B — Continent 304 (Elimination Filter Test 331): Algebraic Coding Theory of Collatz Parity Vectors & Cycles

**Domain:** Algebraic coding theory over $\mathbb{F}_2$ applied to Terras parity bitstreams $\mathbf{v}(x_0) = (v_0, v_1, \dots) \in \mathbb{F}_2^\infty$ and Syracuse step-sign functions — sliding-window cyclic-code kills, non-overlapping block-confinement kills (Simplex $S_m$, $RM(1,m)$, sub-weight Golay), exact exhaustive rational-seed censuses across Hamming, Simplex, BCH, Perfect Golay $\mathcal{G}_{23}$, and Extended Self-Dual Golay $\mathcal{G}_{24}$, exact MacWilliams & Delsarte duals, covering-radius & algebraic syndrome-shift coupling, Reed–Muller $RM(r, 5)$ filtration climb, and a complete `404 + 3` cycle coding-theory atlas.

**Verification Suite:** `p1_cyclic_golay_kills.c`, `p2_weight_enum_macwilliams.c`, `p3_reed_muller_syndrome.c`, `p4_404_cycles_coding.c`, orchestrated by `replay.sh` (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, every stage under `ulimit -v 240000` and `timeout 12s`; full compile + run passes in `2,808 ms`, exit code `0`, `0` errors).

---

## Executive Summary of Headline Results

| Tag | Result |
|---|---|
| **`[P]`** | **Universal Sliding-Window Linear/Cyclic-Code Divergence Kill:** Any Terras orbit eventually sliding-window confined to ANY proper binary cyclic code $\mathcal{C} \subsetneq \mathbb{F}_2^n$ ($\dim k < n$) satisfies $\tilde{h}(E)\mathbf{v} = 0$, forcing strict periodicity of period dividing $n$ (at most $2^k$ infinite bitstreams) and unconditionally killing all divergent and preperiodic orbits. Generalization: ANY proper linear code $\mathcal{C} \subsetneq \mathbb{F}_2^n$ (even non-cyclic) forces strict periodicity of period $\le 2^{n-1}-1$, killing all divergent orbits. |
| **`[P]`** | **Simplex $S_m$ ($m \ge 3$) Universal Non-Overlapping Block-Confinement Kill:** Every nonzero codeword of $S_m = [2^m-1, m, 2^{m-1}]$ satisfies $w/n = \frac{2^{m-1}}{2^m-1} \le \frac{4}{7} < \log_{10/3} 2 < \log_3 2$ (exact integer check: $10^4 = 10{,}000 < 10{,}368 = 3^4 \cdot 2^7$, i.e. $625 < 648$). This unconditionally kills ALL divergent `3x+1` orbits AND all nontrivial positive cycles ($x_{\min} < 3 \implies x_{\min} = 1$). Because $n = 2^m - 1$ is odd, even the trivial cycle $\{1,2\}$ fails weight parity on alternating blocks, leaving **ZERO positive integers $x_0 \ge 1$** block-confined to $S_m$ for all $m \ge 3$. Contrast $m=2$: $S_2 = [3,2,2]$ has $2/3 > \log_3 2$ and witnesses `3x-1 {5,7}`. Similarly, $RM(1,m)\setminus\{1^{2^m}\}$ ($w/n \le 1/2$) and sub-weight Golay $\mathcal{G}_{23}^{\le 12}, \mathcal{G}_{24}^{\le 12}$ unconditionally kill all divergent orbits and nontrivial `3x+1` cycles. |
| **`[C]`** | **Exhaustive All-`10,424`-Codeword Exact Rational-Seed Census:** Across 6 classical cyclic codes (`6,328` codewords: Hamming $[7,4,3]$, Simplex $[7,3,4]$, BCH $[15,5,7]$, BCH $[15,7,5]$, Hamming $[15,11,3]$, Perfect Golay $\mathcal{G}_{23} = [23,12,7]$) plus Extended Self-Dual Golay $\mathcal{G}_{24} = [24,12,8]$ (`4,096` codewords), zero-float `__int128` arithmetic certifies **ZERO nontrivial positive integer `3x+1` cycles**. Smallest $|d|$ real cycles inside Golay: **`3y + 41,137`** ($y_{\min}=8{,}575$, $w=12/23$) in $\mathcal{G}_{23}$, and **`3y + 481`** ($y_0 = 890$, $w=12/24$) in $\mathcal{G}_{24}$. Meanwhile `3x-1 {5,7}` (`110^5`) lives inside BOTH `BCH [15,7,5]` and `Hamming [15,11,3]`, and `3x+5 {19,31,49}, {23,37,29}` live inside `Hamming [15,11,3]`. |
| **`[P]+[C]`** | **Exact `3x+1` / `3x-1` Dyadic Half-Cut MacWilliams Reflection Duality:** At $M = 2^{n-1}$ (odd integers in $[1, 2^{n-1})$), $x \mapsto 2^{n-1}-x$ proves $\mathcal{T}_n^{3x-1}(2^{n-1}) = \mathcal{T}_n^{3x+1}(2^{n-1}) \oplus e_{n-1}$, forcing exact MacWilliams reflection $A_k^\perp(3x-1) = -A_k^\perp(3x+1)$ for all $k \ge 2$, $A_1^\perp(3x+1) + A_1^\perp(3x-1) = -2$, and IDENTICAL Delsarte distance duals $B_k^\perp(3x+1) = B_k^\perp(3x-1)$ for all $k = 0..n$. |
| **`[P]+[C]`** | **Exact Cyclic-Code Syndrome-Shift Coupling, Parity-Lock & 1-Lipschitz Walk:** Advancing 1 Terras step shifts cyclic-code syndromes by $S_{t+1} \equiv x^{-1} S_t + (v_t \oplus v_{t+n}) x^{-1} \pmod{g(x)}$, locking $d_{t+1} = d_t$ whenever $v_t = v_{t+n}$ and forcing $|d_{t+1}-d_t| \le 1$ identically (`0` errors across `2,000,000` Terras steps). On `500,000` 60-bit seeds across all 4 maps (`3x+1, 3x-1, 3x+5, 5x+1`), Golay $\mathcal{G}_{23}$ distance distributions match binomial sphere-packing ($\chi^2 \in [0.53, 5.24]$) and lag-1 distance correlation matches exact Haar Markov theory `0.589617` (`0.5889–0.5904`). |
| **`[P]+[C]`** | **Terras vs. Syracuse Reed–Muller $RM(r,5)$ Filtration Contrast:** Terras parity bits obey the exact filtration theorem $v_t(u) = u_t \oplus g_t(u_0,\dots,u_{t-1}) \in RM(\max(1,t), 5)$ for $t = 0..4$ (`0` errors), climbing `deg = 1, 1, 2, 3, 4, 5` for `3x+1, 3x+5, 5x+1`, while **`3x-1` lags by a full degree** (`1, 1, 1, 2, 3, 4`) due to exact quadratic-carry cancellation $v_2^{3x-1}(u) = u_0 \oplus u_1 \oplus u_2$. In sharp contrast, Syracuse step-sign $s_t(u)$ shatters $RM(r,5)$ in ONE step (`deg = 1 -> 5` at $t=1$) and `3x+1` hits the exact Berlekamp–Welch covering radius **`d_2 = 6` (`mult = 32`)** and max nonlinearity **`NL = 12`**. |
| **`[C]+[R]`** | **Complete `404 + 3` Cycle Golay Atlas & Refutation of Global Golay Repulsion:** Exact periodic $S \mid n$ hits match Part 1 with `0` discrepancies (`2/404` Hamming $[7,4,3]$, `1/404` Simplex $[7,3,4]$, `7/404` Ext. Hamming $[8,4,4]$, `1/404` BCH $[15,7,5]$ = `3x-1 {5,7}`, `0/404` for $\mathcal{G}_{23}$ and $\mathcal{G}_{24}$). Exactly `1/404` cycle (`3x+77`, $x_{\min}=1, K=16, S=38$) hits length-23 $\mathcal{G}_{23}$ codewords at two consecutive parity-locked shifts $s=11, 12$; `0/404` hit length-24 $\mathcal{G}_{24}$ at any of `10,999` shifts. An apparent $\chi^2 = 14.49$ excess at $d(\mathcal{G}_{24})=4$ on `404` roots is cleanly refuted as an even-repeat parity artifact from the `24/404` cycles with $S \mid 12$ (excluding them drops $\chi^2$ to `7.43`, $p = 0.115$). |

---

## Part 1: Unconditional Sliding-Window Cyclic-Code Kills, Block-Confinement Kills & Exhaustive Golay Census (`p1_cyclic_golay_kills.c`)

### 1.1 Universal Sliding-Window Cyclic-Code & General Linear-Code Kill (`[P]`)

**Theorem 1.1 (Sliding-Window Cyclic-Code Periodicity & Divergence Kill `[P]`):**
Let $\mathcal{C} \subsetneq \mathbb{F}_2^n$ be any proper binary cyclic linear code of dimension $k < n$, with generator polynomial $g(x) \mid (x^n - 1)$ ($\deg g = n - k \ge 1$) and check polynomial $h(x) = (x^n - 1)/g(x) = \sum_{j=0}^k h_j x^j$ ($\deg h = k$, $h_0 = h_k = 1$). Let $\tilde{h}(x) = x^k h(x^{-1})$ and $\tilde{g}(x) = x^{n-k} g(x^{-1})$.
Suppose an infinite Terras parity bitstream $\mathbf{v}(x_0) = (v_0, v_1, \dots)$ (for any map $T(x) = (ax+d)/2$ odd, $x/2$ even with odd $a, d$) satisfies sliding-window membership $(v_t, v_{t+1}, \dots, v_{t+n-1}) \in \mathcal{C}$ for all $t \ge T_0$. Then:
1. For every $t \ge T_0$, the window polynomial $w^{(t)}(x) = \sum_{j=0}^{n-1} v_{t+j} x^j$ satisfies $w^{(t)}(x) h(x) \equiv 0 \pmod{x^n - 1}$. Since $\deg w^{(t)} + \deg h \le n - 1 + k < n + k$, the coefficient of $x^k$ has no wrap-around modulo $x^n - 1$:
   $$0 = [x^k]\big(w^{(t)}(x) h(x)\big) = \sum_{j=0}^k h_j v_{t+k-j} = \sum_{i=0}^k h_{k-i} v_{t+i} = \big(\tilde{h}(E)\mathbf{v}\big)_t \quad (\forall t \ge T_0).$$
2. Since $\tilde{g}(x)\tilde{h}(x) = x^n(x^{-n}-1) = x^n - 1$ over $\mathbb{F}_2$, applying $\tilde{g}(E)$ gives $(E^n - I)\mathbf{v}_t = 0$, i.e. **$v_{t+n} = v_t$ for all $t \ge T_0$** (strict periodicity with period dividing $n$, at most $2^k$ possible infinite tails, namely the periodic repetitions of the $2^k$ codewords of $\mathcal{C}$).
3. By $2$-adic injectivity of the Terras parity map $\Phi: \mathbb{Z}_2 \xrightarrow{\sim} \mathbb{F}_2^\infty$, $v_t(x_{T_0+n}) = v_{t+n}(x_{T_0}) = v_t(x_{T_0})$ for all $t \ge 0$ forces **$x_{T_0 + n} = x_{T_0}$ identically** in $\mathbb{Z}_2$ (and hence in $\mathbb{Q}$ and $\mathbb{Z}$). Thus $x_{T_0} = C_c / (2^n - a^{w(c)})$ for one of the $2^k$ codewords $c \in \mathcal{C}$.
4. **Unconditional Divergence Kill:** **ZERO** divergent orbits (and zero strictly preperiodic orbits if $T_0 = 0$) of `3x+1` (or any odd-$a, d$ Terras map with $2^n \ne a^w$) can remain sliding-window confined inside any proper binary cyclic code $\mathcal{C} \subsetneq \mathbb{F}_2^n$.

**Remark 1.2 (General Non-Cyclic Linear Code Extension `[P]`):**
Even if $\mathcal{C} \subsetneq \mathbb{F}_2^n$ is **non-cyclic**, pick any nonzero dual vector $p \in \mathcal{C}^\perp \setminus \{0\}$ with support bounds $a = \min\{j : p_j = 1\}$ and $b = \max\{j : p_j = 1\}$ ($L = b - a < n$). Sliding-window confinement for $t \ge T_0$ gives the nonsingular LFSR $\sum_{j=0}^L p_{a+j} v_{t+a+j} = 0$ ($p_a = p_b = 1$), whose companion matrix over $\mathbb{F}_2^L$ is invertible. Thus $(v_t)_{t \ge T_0 + a}$ is strictly periodic of period dividing $\operatorname{ord}(P) \le 2^L - 1 \le 2^{n-1} - 1$, forcing $x_{T_0+a}$ to be strictly periodic and unconditionally killing all divergent orbits. Cyclic codes sharpen the period bound from $\le 2^{n-1} - 1$ down to exact divisors of $n$.

**Computational Verification (`[C]`):** Across all 6 cyclic codes (`6,328` codewords), `p1_cyclic_golay_kills.c` verifies $g(x)h(x) = x^n + 1$ with remainder `0`, confirms $\tilde{h}(E)\mathbf{v} = 0$ at all $n$ shifts of every codeword (`0` errors), and verifies the converse (every $k$-bit seed evolved by $\tilde{h}(E)\mathbf{v} = 0$ generates an exact periodic codeword of $\mathcal{C}$, `0` errors).

### 1.2 Non-Overlapping Block-Confinement Kill for Simplex $S_m$ ($m \ge 3$), $RM(1,m)\setminus\{1\}$, and Sub-Weight Golay (`[P]`+`[C]`)

**Theorem 1.3 (Sub-Threshold Block-Confinement Kill `[P]`):**
Let $\mathcal{C} \subseteq \mathbb{F}_2^n$ be ANY binary code (not necessarily linear or cyclic) with maximum codeword weight $W_{\max} = \max_{c \in \mathcal{C}} w(c)$. Suppose a positive `3x+1` orbit is non-overlapping block-confined to $\mathcal{C}$: $B_j = (v_{jn}, \dots, v_{(j+1)n-1}) \in \mathcal{C}$ for all $j \ge 0$.
1. **Contraction & Divergence Kill:** If $W_{\max}/n < \log_3 2 \approx 0.630930$ (i.e. $3^{W_{\max}} < 2^n$), then every block satisfies $x_{(j+1)n} \le \rho x_{jn} + C_{\max}(\mathcal{C})/2^n$ with $\rho = 3^{W_{\max}}/2^n < 1$, forcing $\limsup_{j \to \infty} x_{jn} \le M_0 = C_{\max}(\mathcal{C})/(2^n - 3^{W_{\max}})$. Hence **ZERO divergent `3x+1` orbits** exist.
2. **Nontrivial Cycle Kill:** Any positive `3x+1` cycle of length $L$ and odd-step count $W$ with minimum element $x_{\min}$ satisfies
   $$1 = \prod_{t=0}^{L-1} \frac{x_{t+1}}{x_t} \le \left(\frac{3 + 1/x_{\min}}{2}\right)^W \left(\frac{1}{2}\right)^{L-W} \implies \left(3 + \frac{1}{x_{\min}}\right)^W \ge 2^L.$$
   If $W_{\max}/n < \log_{10/3} 2 \approx 0.575717$ (equivalently $(10/3)^{W_{\max}} < 2^n$), then $x_{\min} \ge 3$ is impossible, forcing $x_{\min} = 1$, i.e. **ZERO nontrivial positive `3x+1` cycles** survive.

**Corollary 1.4 (Simplex $S_m$ Universal Total Positive Kill `[P]`):**
For every $m \ge 3$, the dual Hamming Simplex code $S_m = [2^m-1, m, 2^{m-1}]$ has nonzero weight $2^{m-1}$ exclusively, so
$$\frac{W_{\max}(S_m)}{n} = \frac{2^{m-1}}{2^m - 1} \le \frac{4}{7} \approx 0.571429 < \log_{10/3} 2 \approx 0.575717,$$
certified by the exact integer inequality $(10/3)^4 < 2^7 \iff 10^4 = 10{,}000 < 10{,}368 = 3^4 \cdot 2^7$ (equivalently $625 < 648$, margin $368$). Hence **all divergent orbits and all nontrivial `3x+1` cycles are killed for every $m \ge 3$ simultaneously** (independently of $m$!). Furthermore, once an orbit enters the unique remaining positive cycle $\{1, 2\}$, its alternating parity stream $(10)^\infty$ produces consecutive block weights $2^{m-1}$ and $2^{m-1}-1$ (because $n = 2^m - 1$ is odd), and $2^{m-1} - 1 \notin \{0, 2^{m-1}\}$. Therefore **ZERO positive integers $x_0 \ge 1$** have their `3x+1` Terras bitstream non-overlapping block-confined to $S_m$ for any $m \ge 3$.
- *Sharpness at $m = 2$:* $S_2 = [3, 2, 2]$ has $w/n = 2/3 > \log_3 2$ ($3^2 = 9 > 8 = 2^3$); block `110` realizes $C = 5, D = -1, x_0 = -5$, witnessing the real `3x-1` cycle $\{5, 7\}$.
- *Explicit $S_3 = [7,3,4]$ contraction constant (`[C]`):* $\max_{c \in S_3} C_c = 412$, giving $M_0 = 412/47 = 8.7660$.
- *Related sub-weight codes (`[P]`):* $RM(1, m) \setminus \{1^{2^m}\}$ ($w/n \le 1/2 < \log_{10/3} 2$), $\mathcal{G}_{23}^{\le 12}$ ($w/n \le 12/23 = 0.5217$), $\mathcal{G}_{24}^{\le 12}$ ($w/n \le 12/24 = 1/2$), and $\mathrm{BCH}[15,5,7]\setminus\{1^{15}\}$ ($w/n \le 8/15 = 0.5333$) all unconditionally kill all divergent orbits and nontrivial `3x+1` cycles under non-overlapping block confinement. Unlike $S_m$, $RM(1,m)\setminus\{1^{2^m}\}$ preserves the trivial cycle $\{1, 2\}$ via linear functions $x_0$ and $1 \oplus x_0$.

### 1.3 Exact Exhaustive Rational-Seed Census Across 6 Cyclic Codes + $\mathcal{G}_{24}$ (`[C]`)

For every codeword $c \in \mathcal{C}$, `p1_cyclic_golay_kills.c` computes exact $C_c$, $D_c = 2^n - 3^{w(c)}$, reduced rational seed $x_0(c) = C_c / D_c = p/q$ ($q > 0$), and directly simulates the exact $3y + d$ Terras cycle ($d = \operatorname{sgn}(p)\cdot q$, $y_0 = |p|$) for $n$ steps (`0` orbit-verification errors across all `10,424` codewords).

| Code | $g(x)$ (hex) | Size | $d_{\min}$ | Verified Weight Enumerator | Nontriv `3x+1` | Int `3x-1` ($q=1$) | Smallest $+d>1$ cycle | Smallest $-d<-1$ cycle |
|---|---|---:|---:|---|---:|---:|---|---|
| **Hamming $[7,4,3]$** | `0x0b` | `16` | `3` | $A_0{=}1, A_3{=}7, A_4{=}7, A_7{=}1$ | **`0`** | `{-1}` only | `3y+47` ($y_{\min}{=}89$, `4/7`) | none |
| **Simplex $[7,3,4]$** | `0x1d` | `8` | `4` | $A_0{=}1, A_4{=}7$ ($\perp$ Ham7: `0` errs) | **`0`** | none | `3y+47` ($y_{\min}{=}89$, `4/7`) | none |
| **Simplex $[7,3,4]$ (recip)** | `0x17` | `8` | `4` | $A_0{=}1, A_4{=}7$ | **`0`** | none | `3y+47` ($y_{\min}{=}73$, `4/7`) | none |
| **BCH $[15,5,7]$** | `0x537` | `32` | `7` | $A_0{=}1, A_7{=}15, A_8{=}15, A_{15}{=}1$ | **`0`** | `{-1}` only | `3y+26207` ($y_{\min}{=}15925$, `8/15`) | none |
| **BCH $[15,7,5]$** | `0x1d1` | `128` | `5` | $A_0{=}1, A_5{=}18, A_6{=}30, A_7{=}15, A_8{=}15, A_9{=}30, A_{10}{=}18, A_{15}{=}1$ | **`0`** | `{-1}` + **`{5,7}`** | `3y+5` ($y_{\min}{=}1$, per `3`) | `3y-26281` ($y_{\min}{=}63209$, `10/15`) |
| **Hamming $[15,11,3]$** | `0x13` | `2,048` | `3` | $A_0{=}1, A_3{=}35, \dots, A_{12}{=}35, A_{15}{=}1$ | **`0`** | `{-1}` + **`{5,7}`** | `3y+5` (`{1}`, `{19,31,49}`, `{23,37,29}`) | `3y-49` ($y_{\min}{=}65$, `12/15`, per `5`) |
| **Golay $\mathcal{G}_{23} [23,12,7]$** | `0xae3` | `4,096` | `7` | $A_0{=}1, A_7{=}253, A_8{=}506, A_{11}{=}1288, A_{12}{=}1288, A_{15}{=}506, A_{16}{=}253, A_{23}{=}1$ | **`0`** | `{-1}` only | **`3y+41137`** ($y_{\min}{=}8575$, `12/23`) | **`3y-4951159`** ($y_{\min}{=}10168991$, `16/23`) |
| **Ext. Golay $\mathcal{G}_{24} [24,12,8]$** | ext | `4,096` | `8` | $A_0{=}1, A_8{=}759, A_{12}{=}2576, A_{16}{=}759, A_{24}{=}1$ | **`0`** | `{-1}` only | **`3y+481`** ($y_0{=}890$, `12/24`) | **`3y-181169`** ($y_0{=}379153$, `16/24`) |

- **Extended Golay $\mathcal{G}_{24}$ Self-Duality Certification (`[C]`):** $G G^T \equiv 0 \pmod 2$ (`0` errors on all `144` entries) and exact `__int128` MacWilliams self-duality $A_k^\perp = A_k$ for all $k = 0..24$ (`0` errors). Neither $(10)^{12}$ nor $(01)^{12}$ lies in $\mathcal{G}_{24}$, so even the trivial `3x+1` cycle $\{1,2\}$ is absent from $\mathcal{G}_{24}$.
- **Notable Real Cycles Inside Classical Cyclic Codes (`[C]`):**
  - `3x-1 {5, 7}` (`110^5`, $w=10/15$, minimal period `3`) is an exact codeword of both `BCH [15,7,5]` and `Hamming [15,11,3]` (since $m_5(x) = x^2+x+1 \nmid g_{\mathrm{BCH}[15,7,5]}$).
  - `3x+5 {19, 31, 49}` (`11100^3`) and `3x+5 {23, 37, 29}` (`11010^3`, both minimal period `5`) are exact codewords of `Hamming [15,11,3]`.
  - Inside **Perfect Golay $\mathcal{G}_{23}$**, the smallest $|d|$ cycle is **`3y + 41,137`** ($y_{\min} = 8{,}575$, $w = 12/23$, `cw = 11110101010111100001000`), where $2^{23} - 3^{12} = 7{,}857{,}167 = 191 \times 41{,}137$ cancels the factor `191`.
  - Inside **Extended Golay $\mathcal{G}_{24}$**, the smallest $|d|$ cycle is **`3y + 481`** ($y_0 = 890$, $w = 12/24$, `cw = 010011000110101111010001`), where $2^{24} - 3^{12} = 16{,}245{,}775 = 33{,}775 \times 481$ cancels a massive gcd `33,775`.

---

## Part 2: Exact MacWilliams & Delsarte Duals, Covering Radius & Syndrome-Shift Coupling (`p2_weight_enum_macwilliams.c`)

### 2.1 Exact MacWilliams Dual $A_k^\perp$, Delsarte Dual $B_k^\perp$, and `3x+1`/`3x-1` Half-Cut Reflection Duality (`[P]`+`[C]`)

For $n \in \{8, 12, 16\}$, we compute the exact Hamming weight enumerator $A_w$ of $\mathcal{T}_n(M) = \{v^{(n)}(x) : 1 \le x \le M \text{ odd}\}$, its exact MacWilliams weight dual $A_k^\perp = \frac{1}{|\mathcal{C}|}\sum_w A_w K_k(w; n)$, and its exact Delsarte distance dual $B_k^\perp = \frac{1}{|\mathcal{C}|^2}\sum_{\mathrm{wt}(y)=k} \widehat{\mathbf{1}_{\mathcal{C}}}(y)^2 \ge 0$ via exact integer Walsh–Hadamard transform (`0` cross-check errors against Krawtchouk sums across all `60` table entries!).

- **Full $2$-adic baselines (`[P]`+`[C]`, `0` errors across all 4 maps):**
  - On all $x \in [0, 2^n)$, $x \mapsto v^{(n)}(x)$ is a bijection onto $\mathbb{F}_2^n$, giving $A_k^\perp = B_k^\perp = 0$ for all $k \ge 1$ ($d^\perp = n + 1$, full Delsarte strength $n$).
  - On all odd $x \in [1, 2^n)$, $\mathcal{T}_n(2^n) = \{1\} \times \mathbb{F}_2^{n-1}$ is an affine hyperplane, giving exact generating functions $W^\perp(z) = 1 - z$ (**$A_1^\perp = -1$**, a single affine sign-violation, and $A_k^\perp = 0$ for $k \ge 2$) and $B^\perp(z) = 1 + z$ ($B_1^\perp = +1$, $B_k^\perp = 0$ for $k \ge 2$).

**Theorem 2.1 (Exact `3x+1` / `3x-1` Dyadic Half-Cut Reflection Duality `[P]`):**
For every $n \ge 2$, the involution $x \mapsto x' = 2^{n-1} - x$ on odd integers in $[1, 2^{n-1})$ satisfies $x_t' = 3^{w_t} 2^{n-1-t} - x_t$ for $0 \le t \le n-1$. Hence $v_t^{3x-1}(2^{n-1}-x) = v_t^{3x+1}(x)$ for all $0 \le t \le n-2$, while at $t = n-1$, $x_{n-1}' = 3^{w_{n-1}} - x_{n-1} \equiv 1 + x_{n-1} \pmod 2$ flips the final bit identically:
$$\mathcal{T}_n^{3x-1}(2^{n-1}) = \mathcal{T}_n^{3x+1}(2^{n-1}) \oplus e_{n-1}.$$
Because $\mathcal{T}_n^{3x+1}(2^{n-1}) \sqcup \mathcal{T}_n^{3x-1}(2^{n-1}) = \{1\} \times \mathbb{F}_2^{n-1}$ and translation by $e_{n-1}$ is an isometry of $\mathbb{F}_2^n$:
1. $A_1^\perp(\mathcal{T}_n^{3x+1}(2^{n-1})) + A_1^\perp(\mathcal{T}_n^{3x-1}(2^{n-1})) = -2$,
2. **$A_k^\perp(\mathcal{T}_n^{3x-1}(2^{n-1})) = -A_k^\perp(\mathcal{T}_n^{3x+1}(2^{n-1}))$ for ALL $2 \le k \le n$**, and
3. **$B_k^\perp(\mathcal{T}_n^{3x-1}(2^{n-1})) = B_k^\perp(\mathcal{T}_n^{3x+1}(2^{n-1}))$ for ALL $0 \le k \le n$**.

Exact certification at $n = 12, M = 2^{11} = 2048$ (`|C| = 1024`, exact numerators $N_k = 1024 A_k^\perp$):
- `3x+1`: `1024, -1000, +4, +152, -452, +880, -600, +176, -8, -136, +20, -72, +12`
- `3x-1`: `1024, -1048, -4, -152, +452, -880, +600, -176, +8, +136, -20, +72, -12`

| $n$ | Cut $M$ | Map | $|\mathcal{C}|$ | Mean wt | `#neg` ($A_k^\perp<0$) | $A_1^\perp$ | $A_2^\perp$ | $\max_{k\ge 2}|A_k^\perp|$ | $B_2^\perp$ | $d_{B\ge 2}^\perp$ |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `8` | `odd[1, 2^7]` | `3x+1` / `3x-1` | `64` | `4.375` / `4.625` | `5` / `3` | `-0.750` / `-1.250` | `-0.375` / `+0.375` | `0.500` / `0.500` | **`0.09375`** (tie) | `2` |
| `12` | `odd[1, 2^11]` | `3x+1` / `3x-1` | `1,024` | `6.488` / `6.512` | `6` / `7` | `-0.977` / `-1.023` | `+0.004` / `-0.004` | `0.859` / `0.859` | **`0.00453`** (tie) | `2` |
| `12` | `odd[1, 2^11]` | `3x+5` / `5x+1` | `1,024` | `6.506` / `6.480` | `7` / `7` | `-1.012` / `-0.961` | `-0.105` / `+0.094` | `0.754` / `1.219` | `0.00639` / `0.00613` | `2` |
| `16` | `odd[1, 2^14]` | `3x+1` / `5x+1` | `8,192` | `8.494` / `8.494` | `7` / `7` | `-0.988` / `-0.988` | `+0.013` / `+0.010` | `1.144` / `0.647` | `0.00331` / `0.00122` | `2` |
| `16` | `odd[1, 2^15]` | `3x+1` / `3x-1` | `16,384` | `8.497` / `8.503` | `9` / `8` | `-0.994` / `-1.006` | `+0.017` / `-0.017` | `0.564` / `0.564` | **`0.00053`** (tie) | `2` |
| `16` | `odd[1, 3*2^14]` | `3x+1` / `3x-1` | `24,576` | `8.497` / `8.502` | `9` / `10` | `-0.995` / `-1.004` | `+0.003` / `-0.004` | `0.457` / `0.381` | `0.00028` / `0.00037` | `2` |

Archimedean truncation immediately destroys dual distance from $d^\perp = n+1$ down to $d_{B\ge 2}^\perp = 2$ with `6–10` negative MacWilliams sign-violations at $n = 16$, while $B_2^\perp$ decays geometrically with $|\mathcal{C}|$ (`0.094 -> 0.0045 -> 0.00053` across $n = 8, 12, 16$ at half-cut) as the Archimedean boundary shrinks relative to the $2$-adic cube.

### 2.2 Exact Syndrome-Shift Coupling & Covering-Radius Census on `500,000` 60-Bit Seeds (`[P]`+`[C]`)

**Theorem 2.2 (Exact Cyclic-Code Syndrome-Shift Coupling, Parity-Lock & 1-Lipschitz Law `[P]`):**
For any binary cyclic code $\mathcal{C} = \langle g(x) \rangle \subseteq \mathbb{F}_2^n$ with polynomial syndrome $S_t(x) = V_t(x) \bmod g(x)$ ($V_t(x) = \sum_{j=0}^{n-1} v_{t+j} x^j$), advancing by 1 Terras step satisfies $x V_{t+1}(x) = V_t(x) + v_t + v_{t+n} x^n$ over $\mathbb{F}_2[x]$. Since $x^n \equiv 1 \pmod{g(x)}$ and $g(0) = 1$:
1. **Exact Linear-Affine Syndrome Shift:** $S_{t+1}(x) \equiv x^{-1} S_t(x) + (v_t \oplus v_{t+n}) x^{-1} \pmod{g(x)}$.
2. **Exact Parity-Lock Conservation:** Whenever $v_t = v_{t+n}$, $S_{t+1} = x^{-1} S_t$ is a cyclic shift of $S_t$, so **$d(V_{t+1}, \mathcal{C}) = d(V_t, \mathcal{C})$ identically**.
3. **Exact 1-Lipschitz Walk:** Whenever $v_t \ne v_{t+n}$, $V_{t+1}$ is a cyclic shift of $V_t \oplus e_0$, forcing **$|d(V_{t+1}, \mathcal{C}) - d(V_t, \mathcal{C})| \le 1$**.
4. **Exact Haar Markov Theory:** For perfect cyclic codes under i.i.d. Bernoulli($1/2$) bitstreams ($2$-adic Haar measure), the coset-distance chain $r_t \in \{0,\dots,R\}$ is reversible with exact stationary distribution $\pi_r = \binom{n}{r}/2^{n-k}$, lag-1 syndrome collision probability $P(S_{t+1}=S_t) = 2^{-(n-k)}$ (when $g(1)=1$), and exact lag-1 distance correlation:
   - Hamming $[7,4,3]$: $\operatorname{Corr}_{\mathrm{Haar}}(d_t, d_{t+1}) = \frac{3}{7} = 0.428571$, $P_{\mathrm{coll}} = 1/8 = 0.125$.
   - Perfect Golay $\mathcal{G}_{23} [23,12,7]$: $\operatorname{Corr}_{\mathrm{Haar}}(d_t, d_{t+1}) = 0.589617$, $P_{\mathrm{coll}} = 1/2048 = 0.000488$.

**Exact Verification (`[C]`):** Across `2,000,000` Terras steps (`4` maps $\times$ `500,000` independent 60-bit seeds), `p2_weight_enum_macwilliams.c` certifies **`0` syndrome-shift errors**, **`0` parity-lock violations**, and **`0` 1-Lipschitz violations**, with exact sphere-packing coset counts (`Ham7: [1,7]`, `Ham8: [1,8,7]`, `Gol23: [1,23,253,1771]`, `Gol24: [1,24,276,2024,1771]`).

| Map (`500k` 60-bit seeds) | Ham7 $\chi^2$ (df=1) | Ham8 $\chi^2$ (df=2) | Gol23 $\chi^2$ (df=3) | Gol24 $\chi^2$ (df=4) | Gol23 Terras Corr (Th: `0.58962`) | Gol23 $P_{\mathrm{coll}}$ (Th: `0.000488`) | Gol23 Syr. Lag-1 Corr |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`3x+1`** | `1.444` | `1.536` | `2.104` | `0.231` | **`0.59037`** | `0.000476` | `0.41933` |
| **`3x-1`** | `6.004` | `0.630` | `5.242` | `5.581` | **`0.58926`** | `0.000468` | `0.41779` |
| **`3x+5`** | `0.002` | `4.158` | `2.467` | `4.508` | **`0.59028`** | `0.000488` | `0.41707` |
| **`5x+1`** | `1.908` | `1.038` | `0.529` | `4.895` | **`0.58885`** | `0.000516` | `0.41808` |

Every single map matches exact binomial sphere packing and exact Haar syndrome-shift Markov theory with zero statistically significant deviation (`3x+1` $\mathcal{G}_{23}$ counts `[246, 5691, 61519, 432544]` vs theory `[244.1, 5615.2, 61767.6, 432373.0]`).

---

## Part 3: Exact Reed–Muller $RM(r, 5)$ Hierarchy Climb & Exhaustive Quadratic Distance (`p3_reed_muller_syndrome.c`)

We verify $RM(2, 5)$ (`65,536` codewords, $d_{\min} = 8$, exact weight enumerator $A_0=1, A_8=620, A_{12}=13888, A_{16}=36518, A_{20}=13888, A_{24}=620, A_{32}=1$, `0` Möbius involution errors, `0` degree $> 2$ errors) and verify the Berlekamp–Welch covering radius $R(RM(2,5)) = 6$ via explicit witness $x_0 x_1 x_2 \oplus x_0 x_3 x_4$ (`d_2 = 6, mult = 32`).

### 3.1 Exact Terras Reed–Muller Filtration Theorem & `3x-1` Degree-Lag Phenomenon (`[P]`+`[C]`)

**Theorem 3.1 (Terras $RM(t, m)$ Filtration Law `[P]`):**
For ANY odd-$a, d$ Terras map and any $0 \le t < m$, the depth-$t$ parity bit $v_t(u) = T_{\mathrm{Ter}}^t(u) \bmod 2$ on $u \in \mathbb{F}_2^m$ satisfies $v_t(u \oplus 2^t) = v_t(u) \oplus 1$ and is independent of $u_{t+1}, \dots, u_{m-1}$. Therefore:
$$v_t(u_0, \dots, u_{m-1}) = u_t \oplus g_t(u_0, \dots, u_{t-1}) \implies \mathrm{wt}(v_t) = 2^{m-1} \text{ (balanced)}, \quad \deg(v_t) \le \max(1, t), \quad v_t \in RM(\max(1,t), m).$$
In particular, $v_1(u)$ is ALWAYS linear ($\deg = 1$) and $v_2(u)$ is ALWAYS at most quadratic ($\deg \le 2$). Verified with **`0` errors** across all 4 maps for $t = 0..4$.

**Exact `3x-1` Degree-Lag Identity (`[P]`+`[C]`):** For `3x-1`, the quadratic carry $u_0 u_1$ cancels identically at $t = 2$, yielding $v_2^{3x-1}(u) = u_0 \oplus u_1 \oplus u_2 \in RM(1, 5)$ (purely linear!). Consequently `3x-1` lags by an entire Reed–Muller degree at every step $t = 2, 3, 4, 5$ (`deg = 1, 1, 1, 2, 3, 4`), whereas `3x+1, 3x+5, 5x+1` climb `deg = 1, 1, 2, 3, 4, 5`. Even more surprisingly, on odd inputs $x = 2u+1$, ALL FOUR maps remain **purely linear** ($\deg = 1, \mathrm{NL} = 0, d_2 = 0$) through $t = 3$ (e.g., for `3x+1`, $v_3(2u+1) = u_2$ identically!).

### 3.2 Complete Terras vs. Syracuse vs. Random-Balanced $RM(r, 5)$ Climb Table (`[C]`)

| Family & Map | `t=0` `(deg, NL, d2)` | `t=1` `(deg, NL, d2)` | `t=2` `(deg, NL, d2)` | `t=3` `(deg, NL, d2)` | `t=4` `(deg, NL, d2)` | `t=5` `(deg, NL, d2)` |
|---|---|---|---|---|---|---|
| **Terras $v_t(u)$ `3x+1`** | `(1, 0, 0)` | `(1, 0, 0)` | `(2, 8, 0)` | `(3, 4, 4)` | `(4, 10, 2)` | `(5, 9, 5)` |
| **Terras $v_t(u)$ `3x-1`** | `(1, 0, 0)` | `(1, 0, 0)` | **`(1, 0, 0)`** | `(2, 8, 0)` | `(3, 8, 4)` | **`(4, 10, 6)`** |
| **Terras $v_t(u)$ `3x+5`** | `(1, 0, 0)` | `(1, 0, 0)` | `(2, 8, 0)` | `(3, 4, 4)` | `(4, 10, 2)` | `(5, 11, 5)` |
| **Terras $v_t(u)$ `5x+1`** | `(1, 0, 0)` | `(1, 0, 0)` | `(2, 8, 0)` | `(3, 4, 4)` | `(4, 10, 2)` | `(5, 11, 5)` |
| **Odd Terras $v_t(2u+1)$ ALL4** | — | `(1, 0, 0)` | `(1, 0, 0)` | **`(1, 0, 0)`** | `(2, 8, 0)` | `(3, 8, 4)` |
| **Syracuse $s_t(u)$ `3x+1` `{1..63}`** | `(1, 0, 0)` | **`(5, 7, 3)`** | `(5, 11, 5)` | `(5, 9, 5)` | `(5, 7, 5)` | **`(4, 6, 6)`** |
| **Syracuse $s_t(u)$ `3x-1` `{1..63}`** | `(1, 0, 0)` | `(5, 7, 3)` | `(5, 9, 5)` | `(4, 8, 4)` | `(5, 9, 5)` | `(5, 9, 5)` |
| **Syracuse $s_t(u)$ `3x+5` `{1..63}`** | `(1, 0, 0)` | `(5, 7, 3)` | `(5, 11, 3)` | `(5, 9, 5)` | **`(4, 10, 6)`** | `(4, 8, 4)` |
| **Syracuse $s_t(u)$ `5x+1` `{1..63}`** | `(1, 0, 0)` | `(4, 8, 4)` | `(5, 9, 5)` | **`(4, 10, 6)`** | **`(4, 10, 6)`** | `(4, 8, 4)` |
| **Syracuse `3x+1` generic offset** | `(1, 0, 0)` | `(5, 7, 3)` | `(5, 11, 5)` | `(4, 10, 4)` | **`(4, 12, 4)`** | `(5, 9, 5)` |

- **Key Non-Monotonicity Finding (`[C]`):** For Terras `3x+1, 3x+5, 5x+1`, $d_2(v_t)$ drops from `4` at $t=3$ down to **`2`** (`mult = 1`) at $t=4$ even as algebraic degree rises `3 -> 4`, because $v_4$ equals a semi-bent quadratic plus a single weight-2 quartic monomial $u_0 u_1 u_2 u_3$.
- **Covering Radius Saturation (`[C]`):** `3x+1` is NOT trapped below the $RM(2,5)$ covering radius: on `{1..63}` it hits exact **`d_2 = 6` (`mult = 32`)** at $t = 5$, and on a generic high-bit offset (`0x123456789c0 + {1..63}`, avoiding `{1}`-collapse) it hits max nonlinearity **`NL = 12`** at $t = 4$, **`d_2 = 6`** at $t = 6$, and **simultaneous `NL = 12, d_2 = 6`** at $t = 8$!
- **Random Balanced Baseline (`200` balanced 5-var functions, `wt = 16`):** `mean deg = 3.970` (`194/200` at `deg = 4`, `6/200` at `deg = 3`; odd degree 5 is impossible for even weight), `mean NL = 9.330` (`[6:10, 8:53, 10:131, 12:6]`), `mean d_2 = 4.920` (`[2:4, 4:100, 6:96]`, `48%` at `d_2 = 6`). By $t = 2..5$, Syracuse $s_t(u)$ is indistinguishable in $RM(2,5)$ quadratic complexity from random Boolean functions!

---

## Part 4: Complete `404`-Cycle (`3x+d`) + `3` `5x+1`-Cycle Coding-Theory & Golay Atlas (`p4_404_cycles_coding.c`)

Exact benchmark recovered and Terras-closure verified (`0` errors): **`404`** nontrivial primitive positive `3x+d` cycles (odd $1 \le |d| \le 299$, $3 \nmid d$, $x_{\min} \le 200{,}000$; `5,943` odd elements, $\sum S = 10{,}999$ Terras steps, $\max K = 89$, $\max S = 162$, $\max x = 2{,}277{,}097$) plus **`3`** positive `5x+1` cycles (`{1,3}` $S=5$; `{13,33,83}` $S=7$; `{17,43,27}` $S=7$; $\sum S = 19$).

### 4.1 Exact Codeword Hits ($d = 0$) Across All 6 Classical Codes (`[C]`)

| Code | `3x+d` Exact Periodic ($S \mid n$) | `3x+d` Root ($s=0$) | `3x+d` Any Shift | Shift Hits / `10,999` | `5x+1` (`per / root / any`) | Exact Periodic Witnesses |
|---|---:|---:|---:|---:|---|---|
| **Hamming $[7,4,3]$** | **`2/404`** | `42/404` | `305/404` | `1,423` (`12.94%`) | `0 / 0 / 1` | `3x+47` ($x_{\min}{=}89, S{=}7$), `3x+101` ($x_{\min}{=}23, S{=}7$) |
| **Simplex $[7,3,4]$** | **`1/404`** | `20/404` | `214/404` | `761` (`6.92%`) | `0 / 0 / 0` | `3x+47` ($x_{\min}{=}89, K{=}4, S{=}7$, `1110010`) |
| **Ext. Hamming $[8,4,4]$** | **`7/404`** | `15/404` | `240/404` | `683` (`6.21%`) | `0 / 0 / 0` | `3x+25` ($17$), `3x+35` ($17$), 5 cycles of `3x+175` ($S{=}8$) |
| **BCH $[15,7,5]$** | **`1/404`** | `1/404` | `13/404` | `27` (`0.25%`) | `0 / 0 / 0` | **`3x-1 {5, 7}`** ($K{=}2, S{=}3$, `110^5`, `3/3` shifts!) |
| **Perfect Golay $\mathcal{G}_{23}$** | **`0/404`** | `0/404` | **`1/404`** | `2` (`0.018%`) | `0 / 0 / 0` | Periodic: NONE. Slice: **`3x+77`** ($x_{\min}{=}1, K{=}16, S{=}38$, $s{=}11,12$) |
| **Ext. Golay $\mathcal{G}_{24}$** | **`0/404`** | `0/404` | **`0/404`** | `0` (`0.000%`) | `0 / 0 / 0` | NONE (periodic or slice!) |

- **Exact Part 1 $\leftrightarrow$ Part 4 Cross-Consistency (`0` discrepancies):** Every single periodic $S \mid n$ hit in the `404`-cycle atlas (`|d| <= 299`) matches the exact rational-seed census of Part 1 (`3x+47` & `3x+101` in Hamming $[7,4,3]$; `3x+47` in Simplex $[7,3,4]$; `3x-1 {5,7}` in BCH $[15,7,5]$; `0` in $\mathcal{G}_{23}$ and $\mathcal{G}_{24}$ since their smallest $|d|$ cycles are `41,137` and `481`).
- **Parity-Lock Witness in Real Cycle `3x+77` (`[C]`):** The ONLY length-23 Perfect Golay codeword hit across all `404 + 3` cycles occurs on `3x+77` ($x_{\min}=1, K=16, S=38$) at **two consecutive shifts** $s=11$ (`01101011011101000110000`, $w=11$) and $s=12$ (`11010110111010001100000`, $w=11$), directly instantiating Theorem 2.2's Parity-Lock Law ($v_{11} = v_{34} = 0$).
- **Real $S = 23$ & $S = 24$ Cycles (`[C]`):** The `3` cycles with exact period $S = 23$ (`3x+31` $x_{\min}=13$, `3x+79` $x_{\min}=233$, `3x+79` $x_{\min}=265$) sit at exact cyclic-invariant Golay distances `d(G23) = 3, 3, 2`. Among the `8` cycles with exact period $S = 24$, the closest to $\mathcal{G}_{24}$ is `3x+169` ($x_{\min}=11, K=9, S=24$), reaching **`d(G24) = 1`** (1 bit flip from an Extended Golay codeword!).
- **Canonical Cycle Spotlight:** `3x-1 {5,7}` is an exact `BCH [15,7,5]` codeword (`d(G23)=3, d(G24)=4`); `3x-1 {17..91}` ($S=11$) sits at `d(H7)=1, d(H8)=1, min d(G23)=3, min d(G24)=3`; `5x+1 {13,33,83}` ($S=7$) hits `d(G23)=2, d(G24)=2`.

### 4.2 Golay Distance Distributions & Refutation of Spurious $\mathcal{G}_{24}$ Repulsion (`[C]`+`[R]`)

| Code & Sample | Observed Counts | Sphere-Packing Expected | Raw $\chi^2$ | Diagnosis |
|---|---|---|---:|---|
| **$\mathcal{G}_{23}$ `404` roots (`s=0`)** | `[0, 1, 45, 358]` | `[0.20, 4.54, 49.91, 349.36]` | `3.651` (df=3) | Fully consistent with sphere packing ($p = 0.30$). |
| **$\mathcal{G}_{23}$ `10,999` shifts** | `[2, 97, 1298, 9602]` | `[5.37, 123.52, 1358.76, 9511.34]` | `11.392` (df=3) | Shift autocorrelation $\rho \approx 0.59$ inflates $\chi^2$ by $\approx (1+\rho)/(1-\rho) \approx 3.9\times$ ($\chi^2_{\mathrm{eff}} \approx 2.9$, null!). |
| **$\mathcal{G}_{24}$ `404` roots (`s=0`)** | `[0, 0, 25, 169, 210]` | `[0.10, 2.37, 27.22, 199.63, 174.68]` | `14.490` (df=4) | **REFUTED `[R]` as Golay repulsion:** `24/404` cycles have $S \mid 12$, repeating evenly in length 24 and forcing even weight $\implies d(\mathcal{G}_{24}) \in \{0,2,4\}$ (`23` at $d=4$, `1` at $d=2$). |
| **$\mathcal{G}_{24}$ `380` roots ($S \nmid 12$)** | `[0, 0, 24, 169, 187]` | `[0.09, 2.23, 25.61, 187.77, 164.30]` | **`7.433`** (df=4) | Completely consistent with uniform sphere packing ($p = 0.115$). |

---

## Honest Epistemic Barrier (`[H]`) — Sealing Continent 304 (Test 331)

Algebraic coding theory yields **sharp, unconditional, zero-float kills** on *structured parity-vector subfamilies* — every proper binary linear/cyclic code under sliding-window confinement (Theorem 1.1), every sub-threshold block-confined code including all Simplex codes $S_m$ ($m \ge 3$), $RM(1,m)\setminus\{1\}$, and sub-weight Golay codes (Theorem 1.3 & Corollary 1.4), and every explicit codeword of $\mathcal{G}_{23}$ and $\mathcal{G}_{24}$ (Part 1). It also uncovers exact algebraic structure: the `3x+1`/`3x-1` half-cut MacWilliams reflection duality (Theorem 2.1), the cyclic syndrome-shift 1-Lipschitz Markov law (Theorem 2.2), and the exact Terras $RM(t, m)$ filtration and `3x-1` degree-lag law (Theorem 3.1).

**However, this continent does NOT close the general Collatz conjecture (`3x+1` cycles or divergence), for three structural reasons certified by our own experiments (`[H]`):**
1. **Exponentially Thin Code Measure (Covering-Radius Indistinguishability):** Any linear code $\mathcal{C} \subsetneq \mathbb{F}_2^n$ of rate $R < 1$ has Haar measure $2^{-(1-R)n} \to 0$, and on `500,000` 60-bit seeds (Part 2B) as well as all `404` real cycles after accounting for $S \mid 12$ parity repeats (Part 4.2), Collatz parity windows follow the exact binomial sphere-packing distribution and exact Haar syndrome-shift Markov chain with zero bias toward or away from Golay, Hamming, or BCH codewords. Killing trajectories confined to thin algebraic codes leaves measure-$1$ generic parity streams untouched.
2. **Syracuse Rapid $RM(r, 5)$ Collapse to Randomness:** While unaccelerated Terras bits climb the Reed–Muller hierarchy slowly ($v_t \in RM(t,5)$), compressed Syracuse step-sign bits $s_t(u)$ jump to degree `5` in a single step and saturate the full Berlekamp–Welch quadratic covering radius `d_2 = 6` and maximum nonlinearity `NL = 12`, behaving indistinguishably from random Boolean functions beyond depth $t \ge 2$. No low-degree polynomial or quadratic approximation obstruction exists globally.
3. **2-Adic / Archimedean Decoupling:** Exact MacWilliams/Delsarte duals vanish identically on the full $2$-adic cylinder (dual distance $n+1$), and Archimedean truncation perturbations $B_2^\perp$ decay geometrically (`0.094 -> 0.0045 -> 0.00053`) as window length $n$ grows. Thus finite-window coding invariants cannot distinguish positive-integer `3x+1` orbits from $2$-adic Haar measure or from nearby `3x+d` systems that genuinely possess cycles.

**Verdict on Continent 304 (Test 331):** **SEALED.** Unconditional sliding-window linear/cyclic kills, universal Simplex $S_m$ ($m \ge 3$) block-confinement kills, exact `10,424`-codeword Golay/BCH/Hamming rational-seed censuses, exact `3x+1`/`3x-1` MacWilliams duality, exact syndrome-shift coupling, and exact $RM(2,5)$ saturation are rigorously established and 100% machine-verified; global Collatz resolution requires non-coding Archimedean global constraints beyond finite-window $\mathbb{F}_2$-linear/quadratic structure.
