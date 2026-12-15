# Wave 120A Autopsy — Formal Languages, Base-6 Automata, & Collatz Word Polynomials (Continents 147–148, Tests 174–175)

> **Epistemic status:** Stage-1 verified research manuscript (`[P][C][R]`, **Candidate Dossier #40** queued for independent Stage-2 cross-model refereeing). Zero Lean code (`0` LOC). All `10` numerical panels, `16` shard certificates, the frozen target hash, and the complete manuscript passed replay cleanly in `6.7s` under `ulimit -v 240000` and `timeout 12s`. **`Collatz.Conjecture` remains open.**

## Executive Summary

Wave 120A investigated two disjoint formal/algebraic fronts:
1. **Continent 147 (`Test 174`) — Formal-language, base-$6$ cellular automaton / transducer, and $b$-automaticity state complexity** of the Collatz map $T$, first-descent stopping time $\sigma$, and parity map $\Phi$ across bases $b \in \{2, 3, 6\}$ (plus base $10$ for $5x+1$).
2. **Continent 148 (`Test 175`) — Complex zero distribution, Mahler measure, dual $3$-adic/$2$-adic Newton polygons, factorization census, and polynomial resultants** of the dual Collatz word polynomials $R_w(z) = \sum_{j=1}^K 3^{K-j} z^{i_j}$ and $P_w(t) = \sum_{j=1}^K 2^{i_j} t^{K-j}$.

Both proposed direct exclusion interfaces stop at **Gate 0**:
- **Gate-0 kill I (C147):** Exponential state complexity $2^{\Theta(N)}$ for $\sigma \bmod m$ is already forced by *finite* descents alone, providing zero branching leverage from a single non-descending orbit.
- **Gate-0 kill II (C148):** Although $\gcd(|D|, Q)$ divides both resultants $\mathcal{R} = \operatorname{Res}_z(z^S - 3^K, R_w)$ and $\mathcal{P} = \operatorname{Res}_t(2^S - t^K, P_w)$, both resultants can produce simultaneous nonzero false positives (`100000110111`) AND can simultaneously vanish ($\mathcal{R} = \mathcal{P} = 0$) on primitive bounded-discrepancy critical-line words with arbitrarily high rational cycle minima and exponentially large reduced denominators!

---

## Continent 147 — Formal Languages, Base-$6$ Automata, & $b$-Automaticity (`Test 174`)

### Principal Theorems (`[P][C][R]`)

1. **No Raw Bounded-Radius Base-$2q$ CA, Exact One-Sided Dynamics, & Minimal Streaming Transducers (§147.1, `[P][C]`):**
   - **No raw local rule:** For $b = 2q$ ($q \in \{3, 5\}$), $2b^r$ and $2b^r + 1$ agree in every fixed neighborhood of digit $r$ while their output digits at $r$ are $1$ and $q$, **disproving** any single-step bounded-radius cellular automaton on raw base-$2q$ digits.
   - **Exact one-sided dynamics $F_b$:** Nearest-neighbor parity-token + carry algorithm (`carry \le q`; unbounded carry chains for $d = 5$); $F_b$ is continuous, surjective (zero Garden-of-Eden blocks), fails finite-difference pre-injectivity, and has **exact topological entropy $h_{\mathrm{top}}(F_b) = \log 2$** across all four maps $(3,1), (3,-1), (3,5), (5,1)$.
   - **Minimal delayed Mealy counts:** Strict synchronous and MSB-first subsequential transducers are impossible in bases $2, 6$; optimal delay-$k$ LSB-first state count is $\sum_{i=0}^{k-1} l^i C_i + l^k(3^{k+1}-1)/2 = \Theta((3l)^k)$ ($l = b/2$: exact values through $k = 10$ reach `89,089` in base $2$ and `5,235,790,741` in base $6$), whereas canonical **ternary MSB subsequential transducers** achieve the much smaller **$\Theta(2^k)$** (`3, 6, 10, 20, \ldots, 1062` for $k = 1..10$)!
2. **Minimal DFA State Complexity & Unconditional Non-Context-Freeness (§147.2, `[P][C][R: CobhamTheorem.lean]`):**
   - Exact ternary LSB state law $D = (q+s)2^{\max(0, h-4)}$ and $2^{\Theta(k)}$ lower bounds for $S_k, U_k, A_k$ in both digit orders across bases $2, 3, 6$ (complete exact census for $k = 1..14$, plus exact $W_k$ and inverse-level $I_k$ counts).
   - **Unconditional non-context-freeness:** Both the unary first-descent graph $\Gamma_\sigma^{(b)}$ (every $b \ge 2$, via irrational density $1/\log_2 3$ of infinite-fiber weights $\{1\} \cup \{\lceil m\log_2 3\rceil\}$ vs. Parikh/ultimate periodicity) and the equal-length parity graph $\Gamma_\Phi$ (via $2^{h-2} \mid a$ pumping on $10^h 1^a$) are **non-context-free** (hence non-regular), with zero Collatz assumption.
3. **Unconditional Non-$b$-Automaticity, Non-$b$-Regularity, & Two-Sided Exponential Prefix Automaticity (§147.3, `[P][C]`):**
   - For **every** base $b \ge 2$ and modulus $m \ge 2$, even with all non-descending inputs left completely free, the minimal DFAO size $A_b(\sigma \bmod m; N)$ on canonical numerals $< b^N$ satisfies **$A_b = 2^{\Theta(N)}$** in BOTH reading directions:
     - Explicit positive lower exponents (upgraded via pairwise separation to $\frac{(\beta - v)\beta}{2\beta - v} N$ for $b$ with odd part $> 1$, and $H(\rho)N/2$ for binary LSB), matching a non-trivial upper bound $\log_2 A \le \frac{\beta}{2 - H(\rho)} N + O(\log N)$ ($\le N H(\rho)$ for binary LSB).
     - **Corollary:** $\sigma \bmod m$ is **neither $b$-automatic nor $b$-regular** for any $b \ge 2, m \ge 2$.
     - **Exact minimal prefix-DFAO census (`[C]`):** Certified through $N = 14$ across all three bases for $m = 2$: $A_2(14) = 342$, $A_3(14) = 40,878$, and $A_6(14) = 61,391,750$ (`16` exact mod-$16$ shards).

---

## Continent 148 — Dual Collatz Word Polynomials $R_w(z)$ & $P_w(t)$ (`Test 175`)

### Principal Theorems (`[P][C]`)

1. **Complex Root Equidistribution, Mahler Measure, & Annular Concentration (§148.1, `[P][C]`):**
   - Exact unscaled Mahler measures $\log M(R_w) = (K-1)\log 3$ and $\log M(P_w) = i_K \log 2$, zero-free sector $|\arg z| \ge \pi/n$, and quantitative concentration + Fejér angular discrepancy $D \le 16/B + 8(B-1)L/(\pi n)$.
   - Whenever $K/S \to p \in (0, 1)$ with sublinear parity discrepancy $V = o(S)$, rescaled roots converge weakly to uniform measure on $|z| = 3^p$ (for $R_w$) and $|t| = 2^{1/p}$ (for $P_w$), with angular error $O(\sqrt{\log S/S})$ for mechanical/Christoffel words and $O_{\mathbb{P}}(S^{-1/4})$ for Haar/fixed-weight words (placing $z = 2$ and $t = 3$ right on the critical circles at $p = \rho = 1/\log_2 3$).
2. **Unified Dual $3$-Adic/$2$-Adic Newton Polygons & Tie-Corrected Random Face Count (§148.2, `[P][C]`):**
   - One shared convex chain $(d, e) = (i_b - i_a, b - a)$ of $\{(j, i_j)\}$ yields simultaneously $d$ roots of $R_w$ with $v_3 = e/d$ and $e$ roots of $P_w$ with $v_2 = d/e$ (forbidding cyclotomic factors; $i_2 = 1$ forces first face ratio $1$ on every nontrivial $3x\pm 1$ cycle minimum).
   - **Simultaneous $\mathbb{Q}_3$- & $\mathbb{Q}_2$-irreducibility** for the infinite critical-line coprime family $S = d+1, K = e+1, i_j = \lceil (j-1)d/e \rceil$ (Dumas/Newton polygon criterion).
   - **Exact random face expectation with tie correction:** Exact bivariate generating function for $\mathbb{E} F$ (verified exhaustively through $S = 14$) and sharp asymptotic $\mathbb{E} F = H_{K-1} - \Delta(p) + o(1)$ with strictly positive tie correction $\Delta(p) = \sum_u (\lambda_u - 1 + e^{-\lambda_u})$.
3. **Complete Factorization Census ($S \le 16$) & Exact Resultant Obstructions (§148.3, `[P][C]`):**
   - Deterministic Berlekamp + integer-division factorization of all primitive words through $S = 16$ (`65,280` words at $S = 16$: `61,213` irreducible $R$-cores, `58,778` irreducible $P$, `58,494` simultaneously irreducible; exact $\Omega$-distributions and outward extreme-annulus bounds).
   - Exact algebraic norm factorization of $\mathcal{R} = \operatorname{Res}_z(z^S - 3^K, R_w)$ and $\mathcal{P} = \operatorname{Res}_t(2^S - t^K, P_w)$ (both nonzero whenever $\gcd(S, K) = 1$; $S^{-2}\log_q|\operatorname{Res}| \to p$ for $V = o(S)$).
   - **False positives & high-minimum joint-zero theorem:** Simultaneous nonzero false positive at `100000110111` ($D = 3367 \mid \mathcal{R}, \mathcal{P}$ yet $\gcd(D, Q) = 37$); AND for every floor $B$, the $4$-block mechanical construction $A_0 B_0 B_0 A_0$ produces primitive bounded-discrepancy words on the **exact critical line** $S = \lceil K\log_2 3 \rceil$ ($D > 0$, rational cycle minimum $> B$, reduced denominator $> (4/3)^s$) with **$\mathcal{R} = \mathcal{P} = 0$ yet $D \nmid Q$** (certified through $s = 257$, $770$-bit denominator).

---

## Controls & Meta-Barrier Audit

All five executable controls (`3x-1`, `3x+5`, `5x+1`, carry-free $\mathbb{F}_2[z]$ masks $13, 31, 35$, and sparse $O(\log X)$ escaping ray from $7$ + two-edit cycle $5, 11$) were verified, confirming `F0–F12-GGT`, `F-REC`, and `F-LOC`. Open `[H]` items: sharp prefix-automaticity exponents and optimal random angular root discrepancy rates.
