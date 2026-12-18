# Wave 156B — Continent 291 (Test 318) & Continent 292 (Test 319): Schubert 2-Bridge (Rational) Knots of Collatz Steps & Mahler Binary Partitions / Franel & Central Trinomial Lucas Base-$p$ Benford Fractals (New Record $\dim_H = 0.93147$)

> **Wave Status:** Stage-1 Fast-Kill, Exact Proofs & Independent Zero-Float Replay Verification (`0` LOC Lean per `docs/METHODOLOGY.md`; Candidate Dossier `#112` queued for Stage-2 cross-model refereeing).
> - **Part I — Continent 291 (`Elimination Filter Test 318`):** Schubert 2-bridge (rational) knots $K(\max(x_t,x_{t+1})/\min(x_t,x_{t+1}))$ — exact Schubert collapse, complete finite amphichiral classification (`3` on `3x+1`, `0` on `3x-1`, `1` on `5x+1`), complete even-CF Seifert genus & Murasugi signature laws + Chiral Mirror Double-Flip Paradox (`100%` of nontrivial `3x-1` steps locked to $\sigma \le -2$), closed-form Alexander–Conway & Kauffman–Jones polynomials (`C287` bridge), unconditional Pure $\operatorname{Arf}=1$ kill ($\mu^* = 5/3$) vs. Pure $\operatorname{Arf}=0$ Padovan collapse ($\dim_H = \log_2 \rho = 0.405685$), `4/5` signature half-space kills, & complete `404`-cycle (`5,943` knots) + `3` `5x+1` atlas. Independently replay-verified (`EXIT 0`, `4.22 s`).
> - **Part II — Continent 292 (`Elimination Filter Test 319`):** Mahler's binary partition function $b(x_t)$ (2-line $4 \mid b$ kill, complete mod-$8$ Thue–Morse theorem proving $8 \nmid b(n)$ universally, exact lag-1 correlations incl. `-1/2` deterministic anti-persistence on `3x-1`, & Newman $3 \nmid y$ Odious excess), Franel $F_n^{(r)}$ & Central Trinomial $T_n$ Lucas base-$p$ fractals (**14 zero-float exact-integer Benford kills**, **NEW ALL-TIME RECORD $\dim_H = \log_{17}(14) = 0.93147$** on $Z_{17}^{(\mathrm{tri})} \cap Z_{17}^{(13)}$, hitting `52/404` real cycles), value-sequence kills & odd-part $\{O_n^{(3)}\}$ non-monotonicity refutation, & exact Lucas-supercongruence factorization (`p=3` deterministic `2 (mod 3)` lock & `p=5` zero-float $Z_5^{(3)}$ kill). Independently replay-verified (`EXIT 0`, `4.29 s`).

---

## PART I — Continent 291 (Elimination Filter Test 318)

# Wave 156B-A — Continent 291 (Elimination Filter Test 318): Schubert 2-Bridge (Rational) Knots $K(\max(x_t, x_{t+1}) / \min(x_t, x_{t+1}))$ of Collatz Steps — Exact Schubert Collapse, Complete Even-CF Genus & Signature Laws, Closed-Form Alexander–Conway & Kauffman–Jones Polynomials, Asymmetric Arf-Invariant & Signature Half-Space Kills, & Complete `404`-Cycle Knot Atlas

**Epistemic Tags:** `[P]` = proved mathematically; `[C]` = exact zero-float certified computation; `[R: ...]` = external theorem; `[H]` = heuristic / honest global barrier.
**Prior-Art Orthogonality:** Completely virgin 2-bridge / rational-tangle / Murasugi-signature / Alexander–Conway / Kauffman–Jones / Arf-invariant territory (`0` prior entries; completely distinct from Continent 257's closed 3-strand cycle braids $\widehat{\beta}(G_C) \in B_3$).
**Verification Status:** Independently replay-verified across a 5-stage suite (`p1_schubert_classification.c`, `p2_genus_sig_exact.c`, `p2_alexander_jones_exact.py`, `p3_arf_and_signature_kills.py`, `p4_404_cycles_knot_atlas.c`, `replay.sh`). All 3 C11 binaries compile under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` with `0` warnings and `0` errors; every binary and Python script runs cleanly under `(ulimit -v 240000 && timeout 12s ...)`; full `replay.sh` completes in `4.22 s` wall (`1.31 s` user CPU, `exit 0`).

---

## Executive Summary & Headline Ledger

For any primitive affine Syracuse step $q_0 x_t + d = 2^{a_t} x_{t+1}$ ($\gcd(q_0, 2d) = 1$, $\gcd(x_t, d) = 1$), both $x_t$ and $x_{t+1}$ are odd and coprime ($\gcd(x_t, x_{t+1}) = 1$). Setting $p_t := \max(x_t, x_{t+1})$ and $q_t := \min(x_t, x_{t+1})$ assigns to every step $x_t \to x_{t+1}$ a unique 1-component **Schubert 2-bridge (rational) knot** $K_t := K(p_t / q_t)$ of determinant $\det(K_t) = p_t$.

| # | Headline Result | Tag | Summary & Certified Evidence |
| :--- | :--- | :--- | :--- |
| **1** | **Exact Schubert Reduction & Hyperbolicity / Torus Classification** | `[P]`+`[C]`+`[R]` | Proves $K_t \cong \overline{K(x_{t+1}/3)}$ ($a_t=1$) and $K_t \cong K(x_t / 2^{a_t})$ ($a_t \ge 2$) on `3x+1`, exact mirror reductions on `3x-1`, and exact analogues on `3x+5, 5x+1` (`0/950,000` errors). On `3x+1`, $K_t$ is a **torus knot iff $x_{t+1} = 1$** ($x_t = (4^m-1)/3 \implies T(2, x_t)$; `0` upward torus knots); every step with $x_{t+1} > 1$ (`99.996%` $< 500\text{k}$) is a **genuine hyperbolic 2-bridge knot**. |
| **2** | **Complete Global Amphichiral Classification ($\mathbb{N}_{\mathrm{odd}}$)** | `[P]`+`[C]` | Proves **`3x+1` has EXACTLY THREE amphichiral step knots in ALL of $\mathbb{N}_{\mathrm{odd}}$**: `3 -> 5` ($4_1$), `13 -> 5` ($6_3$), and `17 -> 13` ($8_3$); **`3x-1` has ZERO**; **`5x+1` has EXACTLY ONE**: `5 -> 13` ($6_3$). All $a \ge 4$ on `3x+1`, all $x \ge 3$ on `3x-1`, and all $a \ge 3$ on `5x+1` are killed in one line by $\sigma(K_t) \neq 0$! |
| **3** | **Complete Exact Even-CF, Seifert Genus & Murasugi Signature Laws** | `[P]`+`[C]`+`[R]` | Solves the exact negative even continued fraction $[2b_1, \dots, 2b_{2g}]^-$ for **EVERY** step $a_t \ge 1$ on `3x+1`, `3x-1`, and `5x+1` (`0/300,000` errors + `0/4,167` Sturm vs. Shinohara floor-sum errors). On `3x+1`: $a=1$ grows linearly ($g = (x_t+1)/4$, $\sigma = +(x_t-3)/2 > 0$ for $x \ge 7$); every downward $a \ge 2$ collapses to **constants of $a$ alone** ($g \approx 2^a/6$, $\sigma = 0$ on $a \in \{2,3\}$, $\sigma \approx -2^a/3 < 0$ on $a \ge 4$; exact `50% / 37.5% / 12.5%` $+/0/-$ split). |
| **4** | **Chiral Mirror Double-Flip Paradox (`3x+1` vs. `3x-1`)** | `[P]`+`[C]` | **Surprising Refutation of Naive Mirror Intuition:** Although `3x-1` reverses Schubert signs relative to `3x+1` ($K(x_{t+1}/3)$ and $\overline{K(x_t/2^a)}$), on downward steps $a \ge 2$ the residue $r_a^- \equiv -r_a^+ \pmod{2^{a+1}}$ **also** flips sign, causing a **double sign flip** that leaves **100% of ALL nontrivial `3x-1` steps ($x_t \ge 3$) strictly negative-signature** ($\sigma(K_t) \le -2$; `0/99,999` exceptions)! |
| **5** | **Closed-Form Alexander–Conway & Kauffman–Jones Polynomials** | `[P]`+`[C]` | Proves exact closed-form $\Delta_{K_t}(t)$ (`3x+1` $a = 1, 2, 3, 4$; `3x-1` $a = 1$) and exact closed-form Jones polynomials $V_{K_t}(t)$ (`3x+1` $a = 1, 2$; `3x-1` $a = 1$) with `0` errors across all `136` 2-bridge knots ($p \le 25$) and all tested parametric families, plus the exact cross-continent bridge $c(K_t) = \operatorname{span}(V_{K_t}) = H_?(q_t/p_t) + 1$ (`C287`). |
| **6** | **Asymmetric Arf-Invariant Dichotomy & Signature / Genus Kills** | `[P]`+`[C]`+`[R]` | **(a) Pure $\operatorname{Arf}(K_t) = 1$ on `3x+1`:** **UNCONDITIONALLY KILLED** by a 4-state mod-16 zero-float Karp potential $\Phi=(0,2,4,4)$ on $\{7,3,13,5\}$, $\mu^* = 5/3 > \log_2 3$ ($2^5 = 32 > 27$, $\Delta = \infty$), forcing $x_{\min} \le 5 \implies$ **0 cycles (not even $\{1\}$) and 0 divergent orbits** (flips to Pure $\operatorname{Arf}=0$ kill on $|d| \equiv \pm 3 \pmod 8$ like `3x+5`). **(b) Pure $\operatorname{Arf}(K_t) = 0$ on `3x+1`:** **Refutes** naive bilateral Karp ($\mu^* = 3/2$ is obstructed at every $M \ge 4$ by the negative cycle $\{-5, -7\}$), yet eliminates $15 \pmod{16}$ (finite $v_2(x+1)$ trap) and collapses all surviving orbits to **$(1,1)$-free $\{1,2\}$-orbits** with exact **Padovan** surviving-state counts $P(M) = P(M-2)+P(M-3)$ (`3,4,5,7,9,12,16,21,28,37,49`) and 2-adic Hausdorff dimension $\log_2 \rho = 0.405685$ ($\rho^3 = \rho + 1$). **(c) Signature Half-Spaces:** On `3x+1`, **4 of 5** sign-locked classes ($\sigma \le 0, \sigma = 0, \sigma < 0, \sigma > 0$) are unconditionally killed (`0` nontrivial cycles, `0` divergent orbits); only $\sigma \ge 0 \iff a_t \in \{1,2,3\}$ survives. **(d) Bounded Genus / Upper-Bounded Signature:** $g(K_t) \le G$ or $\sigma(K_t) \le S_0$ unconditionally kills all divergent orbits and forces $x_{\min} \le 4G-1$ / $2S_0+3$ (zero-Barina $G \le 250\text{k}$; Barina $G \le 2^{69}$). |
| **7** | **Complete `404`-Cycle (`5,943` Knots) + `3` `5x+1`-Cycle Atlas & Barrier** | `[C]`+`[P]`+`[H]` | Recovers exact `404` `3x±d` cycles (`5,943` knots, $\max K = 89$, $\max x = 2{,}277{,}097$) + `3` `5x+1` cycles (`8` knots). Gate-0 hits: **`22/404` + `2/3`** Pure $\operatorname{Arf}=1$, **`19/404`** Pure $\operatorname{Arf}=0$, **`72/404` + `1/3`** Pure $\sigma \le 0$ (`32` Pure $\sigma < 0$ incl. **both** `3x-1` cycles `{5,7}` = pure $5_2$ and `{17..91}`), **`2/404`** Pure $\sigma = 0$, **`2/404` + `1/3`** Pure $\sigma > 0$. `99.02%` hyperbolic (`375/404` pure hyperbolic). Max $(c, g, \sigma) = (26{,}186,\; 13{,}088,\; +26{,}172)$ on `3x+29` (`1,518,055 -> 2,277,097`). Isolates the honest local-coordinate barrier (`[H]`). |

---

## Conventions & Independent Cross-Verification Basis (`[R]` + `[C]`)

To eliminate all sign ambiguities in 2-bridge knot theory, every theorem and program adheres to one unified textbook convention (Schubert 1956, Murasugi 1965, Shinohara 1976, Kauffman 1987, Burde–Zieschang, KnotInfo):

1. **Schubert 2-Bridge Knot $K(p/q)$:** For odd $p \ge 1$ and $\gcd(p, q) = 1$, $K(p/q)$ is the numerator closure $N(T(p/r))$ ($r = q \bmod p \in (0, p)$) of the alternating Conway rational tangle with positive continued fraction $p/r = [a_1, a_2, \dots, a_n]$, where the right-handed trefoil is $K(3/1) = T(2, 3) = 3_1$ (writhe $+3$, $\sigma(3_1) = -2$, $V_{3_1}(t) = t + t^3 - t^4$).
2. **Schubert's Classification Theorem (`[R: Schubert 1956]`):** For odd $p > 0$ and $\gcd(p, q) = \gcd(p, q') = 1$:
   - Oriented isotopy: $K(p/q) \cong K(p/q') \iff q' \equiv q^{\pm 1} \pmod p$.
   - Mirror image: $K(p/q) \cong \overline{K(p/q')} \iff q' \equiv -q^{\pm 1} \pmod p$.
   - Amphichirality: $K(p/q) \cong \overline{K(p/q)} \iff q^2 \equiv -1 \pmod p$.
3. **Unique Negative Even Continued Fraction & Exact Seifert Plumbing (`[P]` + `[R: Burde–Zieschang]`):** Since $p$ is odd, $q \bmod p$ has a **unique even representative** $q_{\mathrm{ev}} \in (-p, p)$ ($q_{\mathrm{ev}} = r$ if $r$ is even, $r - p$ if $r$ is odd). Rounding iteratively to the nearest even integer yields the unique finite negative even continued fraction of even length $2g$:
   $$\frac{p}{q_{\mathrm{ev}}} = [2b_1, 2b_2, \dots, 2b_{2g}]^- := 2b_1 - \cfrac{1}{2b_2 - \cfrac{1}{\ddots - \cfrac{1}{2b_{2g}}}}, \qquad b_i \in \mathbb{Z} \setminus \{0\}.$$
   The corresponding genus-$g$ minimal Seifert surface is a linear plumbing of $2g$ twisted bands with tridiagonal Seifert matrix $V$ ($V_{i,i} = b_i$, $V_{i,i+1} = 1$, $V_{i+1,i} = 0$). Because $|b_i| \ge 1$, the leading principal minors $M_k$ of $S = V + V^T$ satisfy $M_0 = 1, M_1 = 2b_1, M_k = 2b_k M_{k-1} - M_{k-2}$, which by induction obey strict monotonicity $1 = |M_0| < |M_1| < \dots < |M_{2g}| = p$ and $\operatorname{sgn}(M_k M_{k-1}) = \operatorname{sgn}(b_k)$. By Jacobi's theorem (Sylvester's law of inertia), the **exact Seifert genus and Murasugi signature** are:
   $$g(K(p/q)) = \frac{2g}{2} = g, \qquad \sigma(K(p/q)) = \sum_{k=1}^{2g} \operatorname{sgn}(b_k) = -\varepsilon \sum_{k=1}^{p-1} (-1)^{\lfloor k q_{\mathrm{odd}} / p \rfloor},$$
   where $q_{\mathrm{odd}} \in (0, p)$ is the unique odd integer with $q_{\mathrm{odd}} \equiv \varepsilon q \pmod p$ ($\varepsilon \in \{+1, -1\}$) (`[R: Shinohara 1976]`).
4. **Independent Verification (`p2_alexander_jones_exact.py`, `p2_genus_sig_exact.c`, `[C]`):**
   - Across **all `136` 2-bridge knots with $p \le 25$**: `0` Schubert isotopy errors ($V(K(p/q)) = V(K(p/q^{-1}))$), `0` mirror errors ($V(K(p/(p-q))) = V(K(p/q))(t^{-1})$), `0` Kauffman–Murasugi–Thistlethwaite span errors ($\operatorname{span}(V) = c(K) = \sum a_i$), `0` determinant errors ($|V(-1)| = p$), `0` Arf errors ($V(i) = (-1)^{\operatorname{Arf}(K)}$ with $\operatorname{Arf} = 0 \iff p \equiv \pm 1 \pmod 8$), and `0` signature discrepancies against the Rolfsen / KnotInfo table (`3_1` through `8_14`).
   - Across **`4,167` Collatz steps ($p_t \le 5{,}000$ on `3x+1` and `3x-1`)**: exact `O(log p)` run-length accelerated even-CF agrees with naive step-by-step even-CF AND the exact Shinohara floor sum with **`0` errors**.

---

## 1. Pillar 1 — Exact Schubert Isotopy Reduction, Torus/Amphichiral Classifications, & the Chiral Mirror Paradox

### Theorem 1.1 (Exact Collatz–Schubert Step Knot Reductions) `[P]` + `[C]`

Let $q_0 x_t + d = 2^{a_t} x_{t+1}$ be any primitive odd affine Syracuse step ($\gcd(q_0, 2d) = 1$, $\gcd(x_t, d) = 1$) with $p_t = \max(x_t, x_{t+1}) > 1$ and $q_t = \min(x_t, x_{t+1})$. Then $\gcd(p_t, q_t) = 1$, and:
1. **Upward steps ($x_{t+1} > x_t$, so $p_t = x_{t+1}, q_t = x_t$):** $q_0 q_t \equiv -d \pmod{p_t} \implies q_t^{-1} \equiv -q_0 d^{-1} \pmod{p_t}$, so $K_t \cong K(x_{t+1} / (-q_0 d^{-1}))$.
2. **Downward steps ($x_t > x_{t+1}$, so $p_t = x_t, q_t = x_{t+1}$):** $2^{a_t} q_t \equiv d \pmod{p_t} \implies q_t^{-1} \equiv 2^{a_t} d^{-1} \pmod{p_t}$, so $K_t \cong K(x_t / (2^{a_t} d^{-1}))$.

Specializing to the four benchmark maps yields exact canonical reductions:

| Map | Upward Branch ($x_{t+1} > x_t$) | Downward Branch ($x_t > x_{t+1}$) | Verified `< 500,000` (`p1`, `[C]`) |
| :--- | :--- | :--- | :--- |
| **`3x+1`** | $a_t = 1$: $K_t \cong \overline{K(x_{t+1} / 3)}$ | $a_t \ge 2$: $K_t \cong K(x_t / 2^{a_t})$ | `250,000` steps, **`0` errors** |
| **`3x-1`** | $a_t = 1$: $K_t \cong K(x_{t+1} / 3)$ | $a_t \ge 2$: $K_t \cong \overline{K(x_t / 2^{a_t})}$ | `250,000` steps, **`0` errors** |
| **`3x+5`** | $a_t = 1$: $K_t \cong K(x_{t+1} / (-3 \cdot 5^{-1}))$ | $a_t \ge 2$: $K_t \cong K(x_t / (2^{a_t} \cdot 5^{-1}))$ | `200,000` primitive steps, **`0` errors** |
| **`5x+1`** | $a_t \in \{1, 2\}$: $K_t \cong \overline{K(x_{t+1} / 5)}$ | $a_t \ge 3$: $K_t \cong K(x_t / 2^{a_t})$ | `250,000` steps, **`0` errors** |

*Proof:* Any common prime divisor of $x_t$ and $x_{t+1}$ divides $d = 2^{a_t} x_{t+1} - q_0 x_t$, contradicting $\gcd(x_t, d) = 1$; thus $\gcd(p_t, q_t) = 1$. Reducing $q_0 x_t + d = 2^{a_t} x_{t+1}$ modulo $x_{t+1}$ (upward) or modulo $x_t$ (downward) yields $q_t^{-1} \bmod p_t$, and Schubert's theorem (`[R: Schubert 1956]`) gives $K(p_t/q_t) \cong K(p_t/q_t^{-1})$ with $\overline{K(p/r)} = K(p/(-r))$. $\square$

### Theorem 1.2 (Exact Unknot, Torus, and Hyperbolic Classification) `[P]` + `[C]` + `[R: Menasco 1984]`

Every prime alternating 2-bridge knot $K(p/q)$ ($p > 1$ odd) is either a **torus knot** $T(2, \pm p)$ (iff $q \equiv \pm 1 \pmod p$, equivalently $q_t \in \{1, p_t - 1\}$) or a **genuine hyperbolic knot** (`[R: Menasco 1984]`). On **`3x+1`**:
1. **Unknot ($K_t = 0_1 \iff p_t = 1$):** ONLY $x_t = 1 \to 1$ ($a_t = 2$).
2. **Torus Knot ($K_t = T(2, \pm p_t)$):** Holds **IF AND ONLY IF $x_{t+1} = 1$** ($x_t = (4^m - 1)/3$ for $m \ge 2$, $a_t = 2m$, giving the right-handed torus knot $K_t = T(2, (4^m-1)/3)$). In particular, there are **ZERO upward torus knots** in all of $\mathbb{N}_{\mathrm{odd}}$.
3. **Hyperbolicity:** Every other step $x_t \to x_{t+1}$ ($x_{t+1} > 1$) yields a **hyperbolic 2-bridge knot**.

*Proof (3 lines):* Since $0 < q_t < p_t$ and both $p_t, q_t$ are odd, $p_t - 1$ is **even**, so $q_t = p_t - 1$ is **impossible**! Hence $K_t$ is a torus knot iff $q_t = 1$. Upward ($q_t = x_t = 1$) gives $3(1)+1 = 4 \implies x_{t+1} = 1$, which is the unknot $0_1$, not a torus knot (and directly $3 \equiv \pm 1 \pmod{x_{t+1}} \implies x_{t+1} \mid 2, 4$, impossible for odd $x_{t+1} > 1$). Downward ($q_t = x_{t+1} = 1$) forces $3x_t + 1 = 2^{a_t} \iff a_t = 2m \ge 4$ and $x_t = (4^m - 1)/3$, yielding $K(x_t / 1) = T(2, x_t)$. $\square$

*(Notice the same parity argument $q_t = p_t - 1$ even $\implies q_t = 1$ applies to ALL four maps! Thus on `3x-1`, torus iff $x_{t+1} = 1$, $x_t = (2^{2m+1}+1)/3$ ($a = 2m+1 \ge 3$); on `3x+5`, torus iff $x_{t+1} = 1$, $x_t = (2^{2m+1}-5)/3$ ($a = 2m+1 \ge 5$); and on `5x+1`, torus iff $x_t = 1 \to 3$ ($a = 1$, unique upward torus knot **$3_1$**) OR $x_{t+1} = 1$, $x_t = (16^m - 1)/5$ ($a = 4m \ge 4$)!)*

### Theorem 1.3 (Complete Global Amphichiral Classification in ALL of $\mathbb{N}_{\mathrm{odd}}$) `[P]` + `[C]`

A 2-bridge knot $K(p/q)$ is amphichiral ($K \cong \overline{K}$) iff $q^2 \equiv -1 \pmod p$, which forces $\sigma(K) = 0$. Combining this with Theorem 2.1 (exact signature formulas for all $a_t \ge 1$) yields an **exact finite classification across all of $\mathbb{N}_{\mathrm{odd}}$**:
1. **On `3x+1`, there are EXACTLY THREE amphichiral step knots in ALL of $\mathbb{N}_{\mathrm{odd}}$:**
   - **`3 -> 5`** ($a = 1$): $K(5/3) = \mathbf{4_1}$ (figure-eight knot, $c = 4, g = 1$) — unique upward amphichiral knot ($3^2 + 1 = 10 \implies x_{t+1} = 5$).
   - **`13 -> 5`** ($a = 3$): $K(13/5) = \mathbf{6_3}$ ($c = 6, g = 2$) — unique $a = 3$ solution ($4^3 + 1 = 65 = 5 \cdot 13$, only $13 \equiv 13 \pmod{16}$).
   - **`17 -> 13`** ($a = 2$): $K(17/4) = \mathbf{8_3}$ ($c = 8, g = 1$) — unique $a = 2$ solution ($4^2 + 1 = 17$, only $17 \equiv 1 \pmod 8$).
   - All $a_t \ge 4$ have **$\sigma(K_t) \le -4 < 0$** (Theorem 2.1), eliminating every $a_t \ge 4$ in one line!
2. **On `3x-1`, there are ZERO amphichiral step knots in ALL of $\mathbb{N}_{\mathrm{odd}}$:**
   - By Theorem 2.1, every nontrivial `3x-1` step ($x_t \ge 3$) satisfies **$\sigma(K_t) \le -2 < 0$**, leaving zero candidates!
3. **On `5x+1`, there is EXACTLY ONE amphichiral step knot in ALL of $\mathbb{N}_{\mathrm{odd}}$:**
   - **`5 -> 13`** ($a = 1$): $K(13/5) = \mathbf{6_3}$ (unique upward solution $5^2 + 1 = 26 \implies x_{t+1} = 13$; at $a = 2$, $\sigma = 0$ only at $7 \to 9$, $K(9/7) = 6_1$, non-amphichiral since $7^2 + 1 = 50 \not\equiv 0 \pmod 9$; all downward $a \ge 3$ satisfy $\sigma(K_t) \neq 0$ by Theorem 2.1!).

#### Certified Classification Summary for Primitive Odd $x_t < 500{,}000$ (`p1_schubert_classification.c`, `[C]`)

| Map | Primitive Odd Steps | Unknot ($0_1$) | Torus Up | Torus Down | Hyperbolic (`%`) | Amphichiral Up | Amphichiral Down | Schubert Errs |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`3x+1`** | `250,000` | `1` (`1->1`) | `0` | `9` (`5..349,525 -> 1`) | `249,990` (`99.9960%`) | **`1`** (`3->5`, $4_1$) | **`2`** (`13->5`, `17->13`) | `0` |
| **`3x-1`** | `250,000` | `1` (`1->1`) | `0` | `9` (`3..174,763 -> 1`) | `249,990` (`99.9960%`) | **`0`** | **`0`** | `0` |
| **`3x+5`** | `200,000` | `1` (`1->1`) | `0` | `8` (`9..174,761 -> 1`) | `199,991` (`99.9955%`) | **`0`** | **`1`** (`281->53`, $a=4$) | `0` |
| **`5x+1`** | `250,000` | `0` | **`1`** (`1->3`, $3_1$) | `5` (`3..209,715 -> 1`) | `249,994` (`99.9976%`) | **`1`** (`5->13`, $6_3$) | **`0`** | `0` |

### Theorem 1.4 (The Chiral Mirror Double-Flip Paradox on `3x+1` vs. `3x-1`) `[P]` + `[C]`

At any fixed modulus $p$, the algebraic Schubert reductions of `3x+1` ($\overline{K(p/3)}$ and $K(p/2^a)$) and `3x-1` ($K(p/3)$ and $\overline{K(p/2^a)}$) are exact mirror images, reversing $\sigma \mapsto -\sigma$ and $V(t) \mapsto V(t^{-1})$. **However**, on positive odd integers $\mathbb{N}_{\mathrm{odd}}$, the upward branch $a = 1$ flips chirality ($\sigma > 0$ on `3x+1` for $x \ge 7$ vs. $\sigma < 0$ on `3x-1` for $x \ge 5$), whereas every downward branch $a \ge 2$ undergoes a **double sign flip**:
1. The Schubert denominator negates: $+2^a \mapsto -2^a$.
2. The residue class $r_a^+ \pmod{2^{a+1}}$ satisfying $3 r_a^+ + 1 \equiv 2^a \pmod{2^{a+1}}$ **also** negates to $r_a^- = 2^{a+1} - r_a^+$ satisfying $3 r_a^- - 1 \equiv 2^a \pmod{2^{a+1}}$, so
   $$\frac{2^{a+1} k + r_a^-}{-2^a} = -(2k + 2) + \frac{r_a^+}{2^a}$$
   preserves the sign of the fractional remainder $r_a^+ / 2^a$ while flipping only the leading integer term from $+2k$ to $-(2k+2)$!

Consequently, **`3x+1` is signature-bipolar** ($\sigma > 0$ on $a = 1$, $\sigma = 0$ on $a \in \{2, 3\}$, $\sigma < 0$ on $a \ge 4$), whereas **`3x-1` is 100% strictly negative-signature** ($\sigma(K_t) \le -2$ on every nontrivial step $x_t \ge 3$)!

---

## 2. Pillar 2 — Complete Exact Even-CF, Seifert Genus, Murasugi Signature, Alexander–Conway, & Kauffman–Jones Laws

### Theorem 2.1 (Complete Exact Even-CF, Seifert Genus, & Murasugi Signature for ALL $a_t \ge 1$) `[P]` + `[C]`

Define the exact auxiliary lengths $L_{2j} := \frac{4^j - 4}{3}$ ($j \ge 1$) and $M_{2j+1} := \frac{2^{2j+1} - 2}{3}$ ($j \ge 1$). For every nontrivial odd step $x_t \to x_{t+1}$ ($p_t > 1$), the unique negative even continued fraction $[2b_1, \dots, 2b_{2g}]^-$ of $p_t / q_{\mathrm{ev}}$, the exact Seifert genus $g(K_t)$, and the exact Murasugi signature $\sigma(K_t)$ are given in closed form by:

| Map & Regime | Parameterization | Exact $\mathbf{b} = (b_1, \dots, b_{2g})$ | Exact Genus $g(K_t)$ | Exact Signature $\sigma(K_t)$ |
| :--- | :--- | :--- | :--- | :--- |
| **`3x+1`, `a = 1`** | $x_t = 4m+3 \to 6m+5$ ($m \ge 0$) | $(1^{2m+1}, -1)$ | $m + 1 = \dfrac{x_t + 1}{4}$ | $+2m = +\dfrac{x_t - 3}{2} \ge 0$ |
| **`3x+1`, even `a = 2j >= 2`** | $x_t = 2^{2j+1} k + \frac{4^j-1}{3}$ ($k = 0$: $x_{t+1}=1$) | $((-1)^{L_{2j}})$ | $\dfrac{2^a - 4}{6}$ | $-\dfrac{2^a - 4}{3} \le 0$ |
| **`3x+1`, even `a = 2j >= 2`** | $x_t = 2^{2j+1} k + \frac{4^j-1}{3}$ ($k \ge 1$) | $(k, -2, (-1)^{L_{2j}})$ | $\dfrac{2^a + 2}{6}$ | $-\dfrac{2^a - 4}{3} \le 0$ |
| **`3x+1`, odd `a = 2j+1 >= 3`** | $x_t = 2^{2j+2} k + \frac{5\cdot 2^{2j+1}-1}{3}$ ($k \ge 0$) | $(k+1, 1, (-1)^{M_a})$ | $\dfrac{2^a + 4}{6}$ | $-\dfrac{2^a - 8}{3} \le 0$ |
| **`3x-1`, `a = 1`** | $x_t = 4m+1 \to 6m+1$ ($m \ge 1$) | $((-1)^{2m-1}, -2)$ | $m = \dfrac{x_t - 1}{4}$ | $-2m = -\dfrac{x_t - 1}{2} \le -2$ |
| **`3x-1`, even `a = 2j >= 2`** | $x_t = 2^{2j+1} k + \frac{5\cdot 4^j + 1}{3}$ ($k \ge 0$) | $(-(k+1), -2, (-1)^{L_{2j}})$ | $\dfrac{2^a + 2}{6}$ | $-\dfrac{2^a + 2}{3} \le -2$ |
| **`3x-1`, odd `a = 2j+1 >= 3`** | $x_t = 2^{2j+2} k + \frac{2^a+1}{3}$ ($k = 0$: $x_{t+1}=1$) | $((-1)^{M_a})$ | $\dfrac{2^a - 2}{6}$ | $-\dfrac{2^a - 2}{3} \le -2$ |
| **`3x-1`, odd `a = 2j+1 >= 3`** | $x_t = 2^{2j+2} k + \frac{2^a+1}{3}$ ($k \ge 1$) | $(-k, 1, (-1)^{M_a})$ | $\dfrac{2^a + 4}{6}$ | $-\dfrac{2^a - 2}{3} \le -2$ |

*Proof (6 lines total):* Use the two elementary induction identities for negative continued fractions:
$$[2^n, -2]^- = \frac{3n + 2}{3n - 1} \quad (n \ge 1), \qquad [(-2)^L]^- = -\frac{L + 1}{L} \quad (L \ge 1).$$
- **`3x+1`, `a = 1`:** Setting $n = 2m + 1$ gives $[2^{2m+1}, -2]^- = \frac{6m+5}{6m+2}$, which is $p_t / (p_t - 3) = \overline{K(x_{t+1}/3)}$, yielding $g = m+1$ and $\sigma = (2m+1)(+1) + (-1) = +2m$.
- **`3x+1`, even `a = 2j >= 2`:** Write $r_{2j} = (4^j-1)/3 = L_{2j} + 1$. For $k = 0$, $[(-2)^{L_{2j}}]^- = -r_{2j}/(r_{2j}-1)$ represents $K(r_{2j}/1)$. For $k \ge 1$, $[-4, (-2)^{L_{2j}}]^- = -4 + \frac{L_{2j}}{L_{2j}+1} = -\frac{3L_{2j}+4}{L_{2j}+1} = -\frac{2^{2j}}{r_{2j}}$, so $[2k, -4, (-2)^{L_{2j}}]^- = 2k + \frac{r_{2j}}{2^{2j}} = \frac{x_t}{2^{2j}}$; hence $g = 1 + L_{2j}/2 = (2^a+2)/6$ and $\sigma = (+1) + (-1) - L_{2j} = -(2^a-4)/3$.
- **`3x+1`, odd `a = 2j+1 >= 3`:** Note $M_a + 1 = (2^a + 1)/3$. Then $[2, (-2)^{M_a}]^- = 2 + \frac{M_a}{M_a+1} = \frac{3M_a+2}{M_a+1} = \frac{3 \cdot 2^a}{2^a + 1}$, so $[2k+2, 2, (-2)^{M_a}]^- = 2k + 2 - \frac{2^a+1}{3 \cdot 2^a} = 2k + \frac{5\cdot 2^a - 1}{3 \cdot 2^a} = \frac{x_t}{2^a}$; hence $g = 1 + M_a/2 = (2^a+4)/6$ and $\sigma = (+1) + (+1) - M_a = -(2^a - 8)/3$.
- **`3x-1`:** For $a = 1$, $[(-2)^{2m-1}, -4]^- = -\frac{6m+1}{6m-2} = \frac{6m+1}{3 - (6m+1)}$ gives $K((6m+1)/3)$ with $g = m$ and $\sigma = -2m$. For $a = 2j$ even, $[-(2k+2), -4, (-2)^{L_{2j}}]^- = -(2k+2) + \frac{r_{2j}}{2^{2j}} = \frac{x_t}{-2^{2j}}$ gives $g = (2^a+2)/6$ and $\sigma = (-1)+(-1)-L_{2j} = -(2^a+2)/3$. For $a = 2j+1$ odd, $k = 0$ gives $[(-2)^{M_a}]^- = -r_a^-/(r_a^- - 1)$ and $k \ge 1$ gives $[-2k, 2, (-2)^{M_a}]^- = -2k - \frac{2^a+1}{3 \cdot 2^a} = \frac{x_t}{-2^a}$ with $g = (2^a+4)/6$ and $\sigma = (-1)+(+1)-M_a = -(2^a - 2)/3$. $\square$

**Exact `5x+1` Companion Law (`[P]` + `[C]`):** On `5x+1`, upward `a = 1` ($x_t = 4m+1 \to 10m+3$) has $\mathbf{b} = (-1, -1, 1^{2m})$ ($g = m+1, \sigma = 2m - 2$); upward `a = 2` ($x_t = 8m+7 \to 10m+9$) has $\mathbf{b} = (-2, 1^{2m+1})$ ($g = m+1, \sigma = 2m$); and downward $a \ge 3$ depends strictly on $a \bmod 4$:
- $a \equiv 0 \pmod 4$: $g = \frac{2^a-6}{10} + \mathbf{1}_{x_{t+1}>1}$, $\sigma = -\frac{2^a-6}{5} \le -2$;
- $a \equiv 1 \pmod 4$: $g = \frac{2^a-2}{10} + \mathbf{1}_{x_{t+1}>3}$, $\sigma = -\frac{2^a-2}{5} \le -6$;
- $a \equiv 2 \pmod 4$: $g = \frac{2^a+6}{10}$, $\sigma = -\frac{2^a-14}{5} \le -10$;
- $a \equiv 3 \pmod 4$: $g = \frac{2^a+12}{10}$, $\sigma = -\frac{2^a-18}{5}$ (`+2` at $a=3$, $\le -22$ for $a \ge 7$).
In particular, $\sigma(K_t) \neq 0$ for **every** downward step $a \ge 3$ on `5x+1` (`p2_genus_sig_exact.c`: `0 / 300,000` errors across `3x+1`, `3x-1`, `5x+1` for $x_t < 200{,}000$).

**Signature Sign Densities (`p2_genus_sig_exact.c`, $x_t < 200{,}000$, `[C]`):**
- **`3x+1` (`100,000` odd steps):** $\sigma > 0$: `49,999` (**`50.00%`**, all $a = 1, x \ge 7$); $\sigma = 0$: `37,501` (**`37.50%`**, all $a \in \{2, 3\}$ plus $x \in \{1, 3\}$); $\sigma < 0$: `12,500` (**`12.50%`**, all $a \ge 4$).
- **`3x-1` (`100,000` odd steps):** $\sigma \le -2$: `99,999` (**`100.00%`** of nontrivial steps); $\sigma = 0$: `1` ($x = 1$ only); $\sigma > 0$: **`0` (`0.00%`)**.
- **`3x+5` (`80,000` primitive odd steps):** $\sigma > 0$: `47,495` (**`59.37%`**); $\sigma = 0$: `16,253` (**`20.32%`**); $\sigma < 0$: `16,252` (**`20.32%`**).

### Theorem 2.2 (Exact Closed-Form Alexander–Conway & Kauffman–Jones Polynomials + `C287` Bridge) `[P]` + `[C]`

From the tridiagonal Seifert recurrence $D_0 = 1, D_1 = b_1 z, D_k = b_k z D_{k-1} + D_{k-2}$ ($z = t^{1/2} - t^{-1/2}$) and the $2 \times 2$ upper-triangular rational-tangle Kauffman bracket transfer matrices ($H_+$, $V_+$ with eigenvalues $-A^3, A^{-1}$):

1. **Exact Closed-Form Alexander Polynomials $\Delta_{K_t}(t)$ (normalized $\Delta(1) = +1$, `[P]` + `[C]`):**
   - **`3x+1`, `a = 1`** ($x_t = 4m+3$, $m \ge 0$):
     $$\Delta_{K_t}(t) = -(t^{m+1} + t^{-(m+1)}) + 3 \sum_{j=-m}^{m} (-1)^{m-j} t^j.$$
   - **`3x+1`, `a = 2`** ($x_t = 8k+1$, $k \ge 1$, twist knot $K((8k+1)/4)$):
     $$\Delta_{K_t}(t) = -2k t + (4k + 1) - 2k t^{-1}.$$
   - **`3x+1`, `a = 3`** ($x_t = 16k+13$, $k \ge 0$):
     $$\Delta_{K_t}(t) = (k+1)(t^2 + t^{-2}) - (4k+3)(t + t^{-1}) + (6k+5).$$
   - **`3x+1`, `a = 4`** ($x_t = 32k+5$, $k \ge 1$):
     $$\Delta_{K_t}(t) = -2k(t^3 + t^{-3}) + (5k+1)(t^2 + t^{-2}) - (6k+1)(t + t^{-1}) + (6k+1).$$
   - **`3x-1`, `a = 1`** ($x_t = 4m+1$, $m \ge 1$):
     $$\Delta_{K_t}(t) = 2(t^m + t^{-m}) + 3 \sum_{j=-(m-1)}^{m-1} (-1)^{m-j} t^j.$$

2. **Exact Closed-Form Kauffman–Jones Polynomials $V_{K_t}(t)$ (`[P]` + `[C]`):**
   - **`3x+1`, `a = 1`** ($m = 0 \implies V_{4_1}(t) = t^{-2} - t^{-1} + 1 - t + t^2$; for all $m \ge 1$, $\operatorname{span}(V) = c(K_t) = 2m + 4 = (x_t + 5)/2$):
     $$V_{K_t}(t) = t^{-3m-2} - 2t^{-3m-1} + 2t^{-3m} + \sum_{j=0}^{m-2}\!\bigl(-3 t^{-3m+1+2j} + 3 t^{-3m+2+2j}\bigr) - 2t^{-m-1} + 2t^{-m} - t^{-m+1} + t^{-m+2}.$$
   - **`3x+1`, `a = 2`** ($x_t = 8k+1$, $k \ge 3$, $\operatorname{span}(V) = c(K_t) = 2k + 4$; $k=1 \implies \overline{6_1}$, $k=2 \implies 8_3$):
     $$V_{K_t}(t) = t^{-2k} - t^{-2k+1} + 2t^{-2k+2} - 3t^{-2k+3} + 3t^{-2k+4} + \sum_{e=-2k+5}^{-1} (-1)^e 4\,t^e + 4 - 3t + 2t^2 - t^3 + t^4.$$
   - **`3x-1`, `a = 1`** ($m = 1 \implies 5_2$, $m = 2 \implies 7_3$; for all $m \ge 3$, $\operatorname{span}(V) = c(K_t) = 2m + 3$):
     $$V_{K_t}(t) = t^m - t^{m+1} + 2t^{m+2} - 2t^{m+3} + \sum_{e=m+4}^{3m} (-1)^{e-m} 3\,t^e - 2t^{3m+1} + t^{3m+2} - t^{3m+3}.$$
   - *(Certified with `0` errors by `p2_alexander_jones_exact.py` across $m \le 25$ / $k \le 25$ for Alexander and $m \le 20$ / $k \le 15$ for Jones!)*

3. **Exact Cross-Continent Identity (`C287` $\leftrightarrow$ `C291`, `[P]`):** Since the minimal crossing number of an alternating 2-bridge knot $K(p_t/q_t)$ equals the sum of positive continued-fraction partial quotients $\sum c_i$ of $p_t/q_t$, while Continent 287's Minkowski dyadic bit-depth is $H_?(q_t / p_t) = \sum c_i - 1$:
   $$\operatorname{span}\bigl(V_{K_t}(t)\bigr) = c(K_t) = H_?\!\left(\frac{q_t}{p_t}\right) + 1$$
   identically for every nontrivial step knot! In stark contrast, Seifert genus $g(K_t)$ and Murasugi signature $\sigma(K_t)$ decouple completely from $c(K_t)$ on downward steps (e.g. on `3x+1` $a = 2$, $c(K_t) = 2k + 4 \to \infty$ linearly while $g(K_t) \equiv 1$ and $\sigma(K_t) \equiv 0$ remain constant!).

---

## 3. Pillar 3 — Asymmetric Arf-Invariant Dichotomy, Signature Half-Space Kills, & Bounded-Genus / Signature Kills

By Robertello–Murasugi (`[R: Robertello 1965]`), every 2-bridge knot $K(p/q)$ ($p$ odd) has $\operatorname{Arf}(K) = 0 \iff p \equiv \pm 1 \pmod 8$ and $\operatorname{Arf}(K) = 1 \iff p \equiv \pm 3 \pmod 8$. Because $p_t = \max(x_t, x_{t+1})$ equals $x_{t+1}$ when $a_t = 1$ and $x_t$ when $a_t \ge 2$, $\operatorname{Arf}(K_t)$ is an **edge invariant** determined completely by $x_t \bmod 16$ on `3x+1`:

| $x_t \bmod 16$ | `1` | `3` | `5` | `7` | `9` | `11` | `13` | `15` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **$a_t$** | `2` | `1` | $\ge 4$ | `1` | `2` | `1` | `3` | `1` |
| **$p_t \bmod 8$** | `1` | `5` | `5` | `3` | `1` | `1` | `5` | `7` |
| **$\operatorname{Arf}(K_t)$** | **`0`** | **`1`** | **`1`** | **`1`** | **`0`** | **`0`** | **`1`** | **`0`** |

### Theorem 3.1 (Unconditional Zero-Float Kill of Pure $\operatorname{Arf}(K_t) = 1$ on `3x+1`) `[P]` + `[C]`

**No cycle (not even the trivial cycle $\{1\}$) and no divergent orbit of `3x+1` in $\mathbb{N}_{\mathrm{odd}}$ satisfies $\operatorname{Arf}(K_t) = 1$ at every step.**

*Proof (zero-float, $\Delta = \infty$, zero Baker/Rhin/Barina):* The active mod-16 states with $\operatorname{Arf}(K_t) = 1$ are $\{3, 5, 7, 13\} \pmod{16}$. Define the integer Karp potential
$$\Phi(7) = 0, \qquad \Phi(3) = 2, \qquad \Phi(13) = 4, \qquad \Phi(5) = 4.$$
Check $3 a_t + \Phi(x_{t+1} \bmod 16) - \Phi(x_t \bmod 16) \ge 5$ on every allowed transition:
- $7 \to 3$ ($a = 1$, forced since $(3\cdot 7+1)/2 = 11 \equiv 3 \pmod 8$ and $11 \pmod{16}$ has $\operatorname{Arf} = 0$): $3(1) + 2 - 0 = 5$.
- $3 \to \{5, 13\}$ ($a = 1$, since $(3\cdot 3+1)/2 = 5 \equiv 5 \pmod 8$): $3(1) + 4 - 2 = 5$.
- $13 \to \{3, 5, 7, 13\}$ ($a = 3$): $3(3) + \Phi(\text{next}) - 4 \ge 9 + 0 - 4 = 5$ (tight at $13 \to 7$).
- $5 \to \{3, 5, 7, 13\}$ ($a \ge 4$): $3(4) + \Phi(\text{next}) - 4 \ge 12 + 0 - 4 = 8 > 5$.

Hence $\mu^* = \frac{5}{3} > \log_2 3$ ($2^5 = 32 > 27 = 3^3$). For any infinite pure-$\operatorname{Arf}=1$ orbit, telescoping $3 a_t + \Phi(x_{t+1}) - \Phi(x_t) \ge 5$ over $K$ steps gives $3 S_K \ge 5K - 4$, so $2^{3S_K} \ge 2^{5K-4}$ forces $\liminf x_t \le 5$ (killing all divergent orbits). For any cycle of length $K$, $3 S \ge 5K \implies 32^K \le 2^{3S} = \prod_{t=0}^{K-1}(3 + 1/x_t)^3 \le (3 + 1/x_{\min})^{3K}$. Since $(3 + 1/6)^3 = 6{,}859/216 < 6{,}912/216 = 32$, we must have $x_{\min} \le 5$. Exhaustive check: $1 \to 1$ has $\operatorname{Arf} = 0$; $3 \to 5 \to 1$ hits $1$ ($\operatorname{Arf} = 0$). Thus **ZERO** cycles and **ZERO** divergent orbits exist. $\square$

**Mod-8 Sign-Flip Generalization on `3x + d` (`p3_arf_and_signature_kills.py`, `[P]` + `[C]`):** For general odd $d$ ($\gcd(d, 6) = 1$), scaling by $|d| \bmod 8$ preserves $\operatorname{Arf}$ when $|d| \equiv \pm 1 \pmod 8$ (so `3x-1` also kills Pure $\operatorname{Arf} = 1$ with $\mu^* = 5/3$, while $d > 0$ weakens the threshold to $x_{\min} \le 5d$) and **flips $\operatorname{Arf} = 0 \leftrightarrow 1$ when $|d| \equiv \pm 3 \pmod 8$** (so on **`3x+5`**, **Pure $\operatorname{Arf} = 0$ is killed with $\mu^* = 5/3$** while Pure $\operatorname{Arf} = 1$ survives!).

### Theorem 3.2 (Refutation of Bilateral Pure-$\operatorname{Arf} = 0$ Karp & Exact Padovan / Plastic-Constant Collapse) `[P]` + `[C]`

Testing the bilateral counterpart **Pure $\operatorname{Arf}(K_t) = 0$** on `3x+1` yields a sharp refutation paired with an exact structural collapse:
1. **Refutation of Local Karp Kill (`[P]` + `[C]`):** At every modulus $2^M$ ($M \ge 4$), the exact negative-integer `3x+1` cycle `{-5, -7}` (i.e. `3x-1 {5, 7}`) satisfies $\max(|-5|, |-7|) = 7 \equiv -1 \pmod 8 \implies \operatorname{Arf} = 0$ at both steps with exact mean valuation $(1 + 2)/2 = 3/2 < \log_2 3$. Consequently, **every** mod-$2^M$ Karp automaton for Pure $\operatorname{Arf} = 0$ has $\mu^* \le 3/2 < \log_2 3$, obstructing any purely 2-adic mean-weight kill!
2. **Elimination of the $15 \pmod{16}$ Trap (`[P]`):** Among the four active mod-16 states $\{1, 9, 11, 15\}$, state $15 \pmod{16}$ ($a = 1$) maps to $\{7, 15\} \pmod{16}$; since $7 \pmod{16}$ has $\operatorname{Arf} = 1$ (forbidden), any pure-$\operatorname{Arf}=0$ orbit entering $15 \pmod{16}$ must stay $\equiv 15 \pmod{16}$ forever, impossible in $\mathbb{N}_+$ because $v_2(x_t + 1) \ge 4$ drops by $1$ per $a = 1$ step until hitting $7 \pmod{16}$!
3. **Exact Reduction to $(1, 1)$-Free $\{1, 2\}$-Orbits & Padovan / Plastic-Constant Law (`[P]` + `[C]`):** Eliminating $15 \pmod{16}$ leaves ONLY $x_t \in \{1, 9, 11\} \pmod{16}$. Here $1, 9 \pmod{16}$ force **$a_t = 2$** deterministically, while $11 \pmod{16}$ forces **$a_t = 1$** followed immediately by $\{1, 9\} \pmod{16}$ ($a_{t+1} = 2$). Therefore:
   - Every infinite pure-$\operatorname{Arf}=0$ orbit or cycle in $\mathbb{N}_{\mathrm{odd}}$ is a **pure $\{1, 2\}$-orbit with NO consecutive `1`s** (and automatically satisfies $\sigma(K_t) \ge 0$ at every step!).
   - Valid parity words are freely generated by bit-consumption blocks $A = (2)$ (2 bits) and $B = (1, 2)$ (3 bits), so the exact count $P(M)$ of strongly recurrent residues mod $2^M$ satisfies the **Padovan recurrence** $P(M) = P(M-2) + P(M-3)$ (`p3`: `3, 4, 5, 7, 9, 12, 16, 21, 28, 37, 49` for $M = 4..14$, `0` errors!).
   - The 2-adic invariant set of pure-$\operatorname{Arf}=0$ orbits has **zero Haar measure** (density $\sim C \cdot (\rho/2)^M = C \cdot (0.66236)^M \to 0$) and exact **2-adic Hausdorff dimension $\dim_H = \log_2 \rho = 0.405685\ldots$**, where $\rho = 1.324717957\ldots$ ($\rho^3 = \rho + 1$) is the **Plastic Constant**!

### Theorem 3.3 (Complete 5-Class Signature Half-Space Classification on `3x+1` vs. `3x-1`) `[P]` + `[C]`

| Sign-Locked Class | `3x+1` Verdict (`[P]`) | `3x+1` Mechanism | `3x-1` Verdict (`[P]`) | Gate-0 Real Cycles (`404` + `3`) |
| :--- | :--- | :--- | :--- | :--- |
| **Pure $\sigma(K_t) \le 0$** | **UNCONDITIONALLY KILLED** (`{1}` only) | Forbids all $a=1$ for $x \ge 7$ (strict descent) | **100% of nontrivial steps** (`2/2` `3x-1` cycles!) | **`72 / 404` (`17.82%`)** + `1 / 3` (`5x+1 {1,3}`) |
| **Pure $\sigma(K_t) < 0$** | **UNCONDITIONALLY KILLED** (`0` cycles, even `{1}`) | Forces $a_t \ge 4$ everywhere | **100% of nontrivial steps** (`{5,7}` & `{17..91}`!) | **`32 / 404` (`7.92%`)** + `1 / 3` (`5x+1 {1,3}`) |
| **Pure $\sigma(K_t) = 0$** | **UNCONDITIONALLY KILLED** (`{1}` only) | Forces $a_t \in \{2, 3\}$ for $x \ge 7$ | **UNCONDITIONALLY KILLED** (`{1}` only) | **`2 / 404`** (`3x+97 {13..37}`, `3x+101 {31..97}`) |
| **Pure $\sigma(K_t) > 0$** | **UNCONDITIONALLY KILLED** (`0` cycles) | Forces $a_t = 1$ everywhere (finite $v_2(x+1)$ trap) | **UNCONDITIONALLY KILLED** (`0` cycles) | **`2 / 404`** (`3x+13`, `3x+23`) + `1 / 3` (`5x+1 {17,43,27}`) |
| **Pure $\sigma(K_t) \ge 0$** | **SURVIVES** ($\iff a_t \in \{1, 2, 3\}$) | Forbids only $a_t \ge 4$ ($12.5\%$ of steps) | **UNCONDITIONALLY KILLED** (`{1}` only) | **`12 / 404`** (`3x+5 {19,31,49}`, `{23,37,29}`) + `1 / 3` |

### Theorem 3.4 (Unconditional Bounded-Genus & Upper-Bounded-Signature Kills on `3x+1`) `[P]` + `[C]` + `[R: Barina 2025]`

1. **Bounded Seifert Genus ($g(K_t) \le G$, any $G \ge 1$):** By Theorem 2.1, $a_t = 1 \implies g(K_t) = (x_t + 1)/4 > G$ for every $x_t > 4G - 1$. Thus every step with $x_t > 4G - 1$ has $a_t \ge 2 \implies x_{t+1} \le (3x_t + 1)/4 < x_t$ (strict descent). Hence **ALL divergent orbits are unconditionally killed for every $G \ge 1$**, and every nontrivial cycle satisfies **$x_{\min} \le 4G - 1$** and **$x_{\max} \le 6G - 1$**.
2. **Upper-Bounded Signature ($\sigma(K_t) \le S_0$, any $S_0 \ge 0$, with NO lower bound required):** By Theorem 2.1, $a_t = 1 \implies \sigma(K_t) = (x_t - 3)/2 > S_0$ for every $x_t > 2S_0 + 3$. Thus **ALL divergent orbits are unconditionally killed for every $S_0 \ge 0$**, and every nontrivial cycle satisfies **$x_{\min} \le 2S_0 + 3$** and **$x_{\max} \le 3S_0 + 5$** (specializing at $S_0 = 0$ to the Pure $\sigma \le 0$ kill $x_{\min} \le 3$).
3. **Certified Thresholds:** Elementary zero-Barina descent (`p2_genus_sig_exact.c`, `499,999/499,999` odd $3 \le x_0 \le 999{,}999$ drop strictly below $x_0$) kills **all nontrivial cycles with $g(K_t) \le 250{,}000$ or $\sigma(K_t) \le 499{,}998$**; invoking `[R: Barina 2025]` ($x < 2^{71}$) extends this to **$g(K_t) \le 2^{69}$** and **$\sigma(K_t) \le 2^{70}$**.

---

## 4. Pillar 4 — Complete `404`-Cycle (`5,943` Knots) + `3` `5x+1`-Cycle (`8` Knots) 2-Bridge Knot Atlas & Honest Global Barrier

### 4.1 Complete Benchmark Census (`p4_404_cycles_knot_atlas.c`, `[C]`)

Exhaustive enumeration of all primitive nontrivial positive cycles of $3x + d$ ($|d| \le 299$, $\gcd(|d|, 6) = 1$, $x_{\min} \le 200{,}000$, $K \ge 2$, $\gcd(x_t, |d|) = 1$) recovers the exact canonical benchmark: **`404` cycles, `5,943` step knots, $\max K = 89$, $\max x = 2{,}277{,}097$** (plus **`3` primitive `5x+1` cycles, `8` step knots**).

- **Edge-Level Topology (`/5,943` step knots):**
  - **Hyperbolic:** `5,885` (`99.02%`); **Torus:** `58` (`0.98%`, exclusively edges touching $x = 1$); **Amphichiral:** `25` (`0.42%`).
  - **Arf Invariant:** $\operatorname{Arf} = 0$: `2,930` (`49.30%`); $\operatorname{Arf} = 1$: `3,013` (`50.70%`).
  - **Murasugi Signature:** $\sigma > 0$: `2,076` (`34.93%`); $\sigma = 0$: `792` (`13.33%`); $\sigma < 0$: `3,075` (`51.74%`).
  - **Low-Crossing Knots:** $c \le 8$: `42` (`0.71%`); $c \le 10$: `119` (`2.00%`). Exact Rolfsen census ($c \le 8$): `5_1: 3`, `5_2: 5`, `6_2: 3`, `6_3: 2`, `7_1: 3`, `7_2: 5`, `7_5: 2`, `7_6: 4`, `8_3: 2`, `8_4: 2`, `8_6: 2`, `8_7: 1`, `8_8: 1`, `8_9: 1`, `8_12: 1`, `8_13: 1`, `8_14: 4` (**zero `3_1` or `4_1`** occur in any of the `404` `3x±d` cycles; `3_1` occurs exclusively on `5x+1 {1, 3}`!).
- **Cycle-Level Topology (`/404` cycles):**
  - **Pure Hyperbolic:** `375 / 404` (`92.82%`); **Contains Torus:** `29 / 404` (precisely cycles with $x_{\min} = 1$); **Contains Amphichiral:** `24 / 404`.
  - **Pure $\operatorname{Arf} = 0$:** `19 / 404` (`4` with $|d| \equiv \pm 1 \pmod 8$ incl. `3x-1 {5, 7}` & `3x+47 {101..175}`; `15` with $|d| \equiv \pm 3 \pmod 8$ incl. `3x+5 {19, 31, 49}`, `3x+11 {1, 7}`, `3x+101 {31..97}`).
  - **Pure $\operatorname{Arf} = 1$:** `22 / 404` (`18` small-$x_{\min}$ cycles with $|d| \equiv \pm 1 \pmod 8$ slipping below the $5|d|$ wall, e.g. `3x+7 {5, 11}`, `3x+17 {1, 5}`, `3x+73 {5, 11, 53, 29}`; `4` unobstructed cycles with $|d| \equiv \pm 3 \pmod 8$ incl. `3x+5 {23, 37, 29}`, `3x+13 {319..557}`, and `3x-139 {3767..6805}`) + **`2 / 3` `5x+1` cycles** (`{1, 3}` and `{17, 43, 27}`)!
- **Global Extremes Across All `5,943` Step Knots (`[C]`):**
  - **Min Crossing Number:** `c = 5` (tied on `3x-1 {5, 7}` $= 5_2$ and `3x+17 {1, 5}` $= 5_1$; `c = 3` on `5x+1 {1, 3}` $= 3_1$).
  - **Max Crossing Number, Max Genus, & Max Signature:** ALL attained on the exact same `3x+29` edge **`1,518,055 -> 2,277,097`** ($a = 1$): **`c = 26,186`** ($= H_? + 1$ of `C287`!), **`g = 13,088`**, **`\sigma = +26,172`**!
  - **Min Signature:** **`\sigma = -4,556`** (`g = 2,287`) on **`3x-131` `1,195,775 -> 1,793,597`**.

### 4.2 Signature Canonical Cycle Knot Atlas (`[C]`)

| Cycle | Edges $x_t \to x_{t+1}$ | Canonical $K(p/q)$ | $c$ | $g$ | $\sigma$ | $\operatorname{Arf}$ | Rolfsen / Notable Structure |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | :--- |
| **`3x-1 {5, 7}`** ($K=2$) | `5->7`, `7->5` | $K(7/2)$ (both!) | `5, 5` | `1, 1` | **`-2, -2`** | **`0, 0`** | **Pure $5_2$**, Pure $\operatorname{Arf}=0$, Pure $\sigma < 0$ |
| **`3x-1 {17..91}`** ($K=7$) | `17->25->37->55->41->61->91->17` | $K(25/3)\dots K(91/16)$ | `11..33` | `1..15` | **`-8..-30..-6`** | mixed | **Pure $\sigma < 0$** (all 7 steps $\le -2$), Pure hyperbolic |
| **`3x+5 {19, 31, 49}`** ($K=3$) | `19->31`, `31->49`, `49->19` | $K(31/12)$, $K(49/18)$, $K(49/18)$ | `8, 9, 9` | `2, 3, 3` | **`+2, 0, 0`** | **`0, 0, 0`** | `8_14` + **twin isotopic edges** ($31\cdot 19 \equiv 1 \pmod{49}$!), Pure $\operatorname{Arf}=0$, Pure $\sigma \ge 0$ |
| **`3x+5 {23, 37, 29}`** ($K=3$) | `23->37`, `37->29`, `29->23` | $K(37/8)$, $K(37/8)$, $K(29/5)$ | `9, 9, 10` | `2, 2, 3` | **`0, 0, +4`** | **`1, 1, 1`** | **Twin isotopic edges** ($23\cdot 29 \equiv 1 \pmod{37}$!), Pure $\operatorname{Arf}=1$, Pure $\sigma \ge 0$ |
| **`3x+17 {1, 5}`** ($K=2$) | `1->5`, `5->1` | $K(5/1)$ (both!) | `5, 5` | `2, 2` | **`-4, -4`** | **`1, 1`** | **Pure $5_1 = T(2, 5)$** (torus), Pure $\operatorname{Arf}=1$, Pure $\sigma < 0$ |
| **`3x+7 {5, 11}`** ($K=2$) | `5->11`, `11->5` | $K(11/2)$ (both!) | `7, 7` | `1, 1` | **`-2, -2`** | **`1, 1`** | **Pure $7_2$**, Pure $\operatorname{Arf}=1$, Pure $\sigma < 0$ |
| **`3x+11 {1, 7}`** ($K=2$) | `1->7`, `7->1` | $K(7/1)$ (both!) | `7, 7` | `3, 3` | **`-6, -6`** | **`0, 0`** | **Pure $7_1 = T(2, 7)$** (torus), Pure $\operatorname{Arf}=0$, Pure $\sigma < 0$ |
| **`5x+1 {1, 3}`** ($K=2$) | `1->3`, `3->1` | $K(3/1)$ (both!) | `3, 3` | `1, 1` | **`-2, -2`** | **`1, 1`** | **Pure $3_1 = T(2, 3)$** (trefoil!), Pure $\operatorname{Arf}=1$, Pure $\sigma < 0$ |
| **`5x+1 {13, 33, 83}`** ($K=3$) | `13->33`, `33->83`, `83->13` | $K(33/5)$, $K(83/5)$, $K(83/13)$ | `10, 20, 12` | `4, 9, 4` | `+4, +14, -6` | `0, 1, 1` | Pure hyperbolic, bipolar signature |
| **`5x+1 {17, 43, 27}`** ($K=3$) | `17->43`, `43->27`, `27->17` | $K(43/5)$, $K(43/8)$, $K(27/8)$ | `12, 10, 8` | `5, 2, 2` | **`+6, +2, +2`** | **`1, 1, 1`** | Contains **`8_11`**, Pure $\operatorname{Arf}=1$, **Pure $\sigma > 0$** |

### 4.3 Honest Global Barrier (`[H]`)

Every step 2-bridge knot invariant — crossing number $c(K_t) = H_?(q_t/p_t) + 1$, Seifert genus $g(K_t)$, Murasugi signature $\sigma(K_t)$, Alexander polynomial $\Delta_{K_t}(t)$, Jones polynomial $V_{K_t}(t)$, and Arf invariant $\operatorname{Arf}(K_t)$ — is a **pure local function of the single transition $(x_t, x_{t+1})$**:
- On `3x+1`, `Arf(K_t)` depends only on $x_t \bmod 16$, so Pure $\operatorname{Arf} = 1$ dies via a mod-16 Karp potential while Pure $\operatorname{Arf} = 0$ hits the exact negative-cycle obstruction $\{-5, -7\}$ ($\mu^* = 3/2 < \log_2 3$), collapsing to $(1,1)$-free $\{1, 2\}$-orbits without eliminating bulk $\{1, 2\}$-cycles unconditionally.
- On `3x+1`, $\operatorname{sgn}(\sigma(K_t))$ is simply a valuation partition ($a_t = 1$ vs. $a_t \in \{2, 3\}$ vs. $a_t \ge 4$), so the surviving half-space $\sigma(K_t) \ge 0$ is equivalent to $a_t \in \{1, 2, 3\}$, which imposes no global obstruction against large-$K$ general cycles or divergent orbits (and bulk `3x+1` orbits naturally mix $a = 1$ and $a \ge 4$, visiting both $\sigma > 0$ and $\sigma < 0$ and both $\operatorname{Arf} = 0$ and $\operatorname{Arf} = 1$).
- Bounded genus $g(K_t) \le G$ and upper-bounded signature $\sigma(K_t) \le S_0$ eliminate all divergent orbits and bound $x_{\min}$ linearly, mirroring `C287`'s bounded-$H_?$ barrier, because on $a = 1$ both $g$ and $\sigma$ grow linearly with $x_t$.

Continent 291 (`Test 318`) is therefore **cleanly sealed** with complete exact classification theorems, sharp unconditional kills, exact refutations, and a full `404`-cycle knot atlas.

---

## Reproducible Verification Ledger (`[C]`)

All five standalone verification programs and the unified replay driver (`replay.sh`) execute cleanly under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings, `0` errors) and `(ulimit -v 240000 && timeout 12s ...)` per binary/script:

- **`p1_schubert_classification.c`**: Exact Schubert reductions & unknot/torus/amphichiral/hyperbolic census across `950,000` primitive odd steps ($x_t < 500{,}000$) on `3x+1`, `3x-1`, `3x+5`, `5x+1` (`0` errors).
- **`p2_genus_sig_exact.c`**: `O(log p)` run-length even-CF cross-checked against naive even-CF and Shinohara floor sum (`4,167` steps, `0` errors); closed-form genus & signature verification across `380,000` steps (`0` errors); crossing-number check (`0` errors); elementary zero-Barina descent check across `499,999` odd $x_0 \in [3, 999{,}999]$ (`499,999/499,999` pass).
- **`p2_alexander_jones_exact.py`**: Exact Rolfsen / KnotInfo convention audit across all `136` 2-bridge knots ($p \le 25$, `0` errors) and closed-form Alexander–Conway & Kauffman–Jones polynomial certifications (`0` errors).
- **`p3_arf_and_signature_kills.py`**: Exact zero-float mod-16 Karp potential $\Phi = (0, 2, 4, 4)$ for Pure $\operatorname{Arf} = 1$ ($\mu^* = 5/3$), exact Padovan surviving-state sequence $P(M)$ ($M = 4..14$) and negative-cycle obstruction for Pure $\operatorname{Arf} = 0$, and Gate-0 comparison across all 4 maps (`0` errors).
- **`p4_404_cycles_knot_atlas.c`**: Full `404`-cycle (`5,943` step knots) + `3` `5x+1`-cycle (`8` step knots) 2-bridge knot atlas, Rolfsen census, Gate-0 kill counts, and canonical cycle breakdowns (`0` errors).
- **`replay.sh`**: End-to-end build + 5-stage execution completes in **`4.22 s`** wall (`1.31 s` user CPU, **`exit 0`**).


---

## PART II — Continent 292 (Elimination Filter Test 319)

# Wave 156B-B — Continent 292 (Elimination Filter Test 319): Mahler's Binary Partition Function $b(x_t)$ (Churchhouse–Rødseth $2$-Adic & Mod-$8$ Thue–Morse Rigidity), Franel Numbers $F_n^{(r)}$ & Central Trinomial Numbers $T_n$ (New Record $\dim_H = 0.93147$ Zero-Float Benford Fractal Kills & Lucas-Supercongruence Factorization) Along Collatz Orbits

> **Status:** Stage-1 Fast-Kill, Exact Proof & Certified Computation (`0` LOC Lean; all `6/6` replay stages pass `EXIT 0` in `4.29s` under strict memory/time limits with zero compiler warnings and zero floating-point trust in Benford certificates).  
> **Scope:** Mahler's binary partition function $b(x_t)$, Franel numbers $F_n^{(r)} = \sum_{k=0}^n \binom{n}{k}^r$, and Central Trinomial numbers $T_n = [z^n](1 + z + z^2)^n$ along the accelerated odd Syracuse map $T(x) = (3x + 1)/2^{a(x)}$ ($a(x) = v_2(3x + 1) \ge 1$, unrestricted $\Delta = \infty$), calibrated against `3x - 1`, `3x + 5`, `5x + 1`, and the complete corpus of **$404$** real primitive nontrivial positive $3x \pm d$ cycles ($1 \le |d| \le 299$, $\gcd(|d|, 6) = 1$, **$5{,}943$** nodes, $\max x = 2{,}277{,}097$) plus all $3$ known $5x + 1$ odd cycles (`8` nodes).  
> **Epistemic Tags:** `[P]` = self-contained elementary proof (zero Baker/Rhin/Barina), `[C]` = exact-integer or exhaustive finite computation, `[R: ...]` = established literature theorem or exact refutation of a naive heuristic, `[H]` = heuristic / honest open barrier.

---

## Executive Summary & Headline Results

| # | Result | Status | Quantitative Bound / Gate-0 Calibration |
|---|---|---|---|
| **1** | **Churchhouse $4 \mid b(x_t)$ 2-Line Kill, Complete Mod-$8$ Thue–Morse Law ($8 \nmid b(n)$), & Exact Lag-1 Correlation Sign Flip** | **`[P]`+`[C]`+`[R: Churchhouse 1969, Rødseth 1970, Newman 1969]`** | Proves $8 \nmid b(n)$ for **all $n \ge 0$** and exact 6-line Thue–Morse mod-$8$ classification on odd $x \ge 3$ (`0 / 999,999` errors `< 2M`): $b(x) \equiv 4 \pmod 8 \iff 4 \mid b(x) \iff v_2(x-1)$ even (`1/3` odd density, **unconditionally killed in 2 lines** since $x \equiv 1 \pmod 4 \implies a_t \ge 2 \implies T(x) < x$; Gate-0: `2/404` real cycles `3x+97`, `3x+101`), while $v_2(b(x)) = 1$ splits evenly into $b(x) \equiv 2 \pmod 8$ (Evil) and $b(x) \equiv 6 \pmod 8$ (Odious). Proves exact lag-1 correlations for $\mathbf{1}_{4 \mid b(x_t)}$ matching `1,000,000` transitions to 4 digits: **`+1/4`** (`3x+1`), **`-1/2`** (`3x-1`, **deterministic anti-persistence**: $4 \mid b(x_t) \implies 4 \nmid b(x_{t+1})$ for all $x_t \ge 3$, `0` transitions!), **`-1/8`** (`3x+5`), **`+1/4`** (`5x+1`). Unmasks `+10.3 pp` Odious excess in $b(T(x)) \bmod 8$ (`42.42%` vs `23.73%` across `5,943` real cycle nodes!) as Newman's $3 \nmid y$ phenomenon. Certifies Rødseth's $v_2(b(2^{m+2}t)-b(2^m t)) = \lfloor (3m+4)/2 \rfloor$ (`192/192`, `0` errors), zero-bias mod-$3, 5, 7$ Haar mixing (`|z| \le 2.15`), and corrects Mahler's step asymptotic to $\ln b(x_{t+1}) - \ln b(x_t) \sim \ln(3/2^{a_t}) \log_2 x_t$ (de Bruijn refinement matches `94–95%` at $x \approx 10^4$). |
| **2** | **Franel & Central Trinomial Lucas Fractals, Even-$r$ Tail-Block Theorem, & $2$-Adic Divisibility Laws** | **`[P]`+`[C]`+`[R: Lucas, Franel 1894]`** | Proves 2-line Lucas products $F_n^{(r)} \equiv \prod F_{d_i}^{(r)}$ and $T_n \equiv \prod T_{d_i} \pmod p$ (via $(1-2t-3t^2)^{-1/2}$, avoiding the $(1+z+z^2)^n$ carry pitfall; **`98,049` checks, `0` errors** for $n \le 2{,}000$, $p \le 19$). Proves in 2 lines that **$4 \mid F_x^{(r)}$ identically for all odd $x \ge 3, r \ge 1$**, and $F_n^{(2s)} \equiv 2^{s_2(n)} \pmod{2^{\min(2s, 2+v_2(2s))}}$ (exact $v_2(F_n^{(4)}) = s_2(n)$ proved for $s_2 \le 3$, certified `[C]` with `0` errors through $n \le 511$ & $n = 2^{12}-1$). Proves the **Even-$r$ Tail-Block Theorem** in 3 lines: $d \ge p - 1 - \lfloor (p-2)/r \rfloor \implies p \mid F_d^{(r)}$ (`90/90`, `0` errors), exact root rules $2 \in R_p^{(r)} \iff p \mid (2^{r-1}+1)$, $3 \in R_p^{(r)} \iff p \mid (3^r+1)$, and CM vanishing $F_{(p-1)/2}^{(3)} \equiv 0 \pmod p \iff p \equiv 5, 7 \pmod 8$ (`24/24` primes $< 100$, `0` errors). |
| **3** | **14 Zero-Float Benford Fractal Kills ($\Delta = \infty$) — NEW ALL-TIME RECORD $\dim_H = \log_{17}(14) = \mathbf{0.93147}$!** | **`[P]`+`[C]`** | Certifies **`14/14`** Franel & Central Trinomial Benford kills in 100% pure big-integer Python (zero floats, **`112,036` sound edges**, **`49,999` odd starts closed** $< 100{,}000$), unconditionally killing **both** nontrivial `3x+1` cycles and divergent orbits: `8` single-parameter fractals up to **$Z_{17}^{(5)}$** ($R=\{2,4,7,9,11\}$, $\dim_H = 0.87706$, $P/Q = 19/10$) plus `6` same-prime pairs headlined by **$Z_{17}^{(\mathrm{tri})} \cap Z_{17}^{(13)}$** ($17 \nmid T_x$ and $17 \nmid F_x^{(13)}$, $R = \{2, 5, 11\}$, **$\dim_H = \log_{17}(14) = \mathbf{0.9314722\ldots}$**, $P/Q = 17/10 = 1.700$, $\operatorname{span}\Phi = 72$), **surpassing the prior all-time record `0.91631` by `+0.01516`** because $R = \{2, 5, 11\}$ chops every surviving base-$17$ arc to ratio $\le 2$ (`2.00, 1.67, 1.83, 1.42`). Gate-0: **`52/404` (`12.87%`)** real cycles hit by the union (`13/404` + `2/3` `5x+1` inside the record fractal!). |
| **4** | **Value-Sequence Kills, Odd-Part $\{O_n^{(3)}\}$ Non-Monotonicity Refutation, & Exact Lucas-Supercongruence Factorization** | **`[P]`+`[C]`+`[R: Kazandzidis]`** | Proves 1-line unconditional kills for pure Central Trinomial $\{T_n\}$ ($T_{n+1} > \frac{5}{3} T_n$, Gate-0: `2/404` + `1/3` `5x+1`) and every fixed-denominator Half/Quarter-Franel $\{F_n^{(r)} / 2^c\}$ ($F_{n+1}^{(r)} > 2 F_n^{(r)}$). **Refutes `[R]`** naive monotonicity for full odd-part $\{O_n^{(3)} = F_n^{(3)}/2^{v_2}\}$: $v_2(F_n^{(3)})$ jumps cause wild drops ($O_7^{(3)} = 205 < 949 = O_6^{(3)}$; `32.1×` plunge `0.0311` at $n = 254 \to 255$), and the **`3x-1` cycle `{5, 7}`** sits inside $\{O_n^{(3)}\}$ (`3/404` hits; `0` nontrivial `3x+1` steps $n \le 500$). Verifies Apéry–Franel recurrence (`n \le 2200`, `0` errors), $F_{pm}^{(3)} \equiv F_m^{(3)} \pmod{p^3}$ for $p \in \{3, 5, 7, 11, 13\}$ (**including $p = 3$ via LTE!**), and $T_{pm} \equiv T_m \pmod{p^2}$ for $p \ge 5$ (fails mod $9$ at $p = 3$). **Discovers & verifies (`0` errors) Exact Lucas-Supercongruence Factorization:** $\frac{F_{pm}^{(3)} - F_m^{(3)}}{p^3} \equiv F_{\lfloor m/p \rfloor}^{(3)} c_p(m \bmod p) \pmod p$ (and analogously for $T_{pm}$ mod $p^3$), proving `p = 3` locks deterministically to **`2`** on **100% of $t \ge 1$ Collatz states** and unconditionally killing the mod-$5^4$ Franel supercongruence avoidance set $5^4 \nmid (F_{5x_t}^{(3)} - F_{x_t}^{(3)})$ via our zero-float $Z_5^{(3)}$ Benford certificate (Gate-0: `3/404` + `2/3` `5x+1`). |

---

## Pillar 1 — Mahler's Binary Partition Function $b(x_t)$ & Churchhouse–Rødseth $2$-Adic / Mod-$p$ Rigidity

Let $b(n)$ denote the number of partitions of $n \ge 0$ into powers of $2$, with generating function $\sum_{n \ge 0} b(n) q^n = \prod_{k=0}^\infty (1 - q^{2^k})^{-1}$ and exact recurrence $b(0) = b(1) = 1$, $b(2m+1) = b(2m) = b(2m-2) + b(m)$ ($m \ge 1$). Write $c(m) := b(2m) = b(2m+1)$ for $m \ge 0$, so $c(m) = c(m-1) + b(m) = \sum_{j=0}^m b(j)$.

### 1.1 Theorem 1.1 (Churchhouse $4 \mid b(x_t)$ 2-Line Kill & Complete Mod-$8$ Thue–Morse Law) `[P]`+`[C]`+`[R: Churchhouse 1969]`

1. **Universal Evenness & Mod-$4$ Characterization (`[P]`):**  
   Since $c(1) = b(2) = b(3) = 2$ is even and $c(m) - c(m-1) = b(m)$, induction shows $2 \mid b(n)$ for all $n \ge 2$ (`b(1) = 1` is the unique odd value). For every odd $m = 2r + 1$ ($r \ge 0$), pairing $b(2k) = b(2k+1) = c(k)$ gives
   $$c(2r+1) = b(0) + b(1) + \sum_{k=1}^{r} \bigl(b(2k) + b(2k+1)\bigr) = 2 + 2\sum_{k=1}^{r} c(k) \equiv 2 \pmod 4.$$
   For even $m = 2r$ ($r \ge 1$), $c(2r) = c(2r-1) + b(2r) = c(2r-1) + c(r) \equiv 2 + c(r) \pmod 4$. Inducting on $e = v_2(m)$ yields $c(2^e u) \equiv 2(e + 1) \pmod 4$ for every odd $u \ge 1$. Since every odd integer $x = 2m + 1 \ge 3$ has $v_2(x - 1) = v_2(2m) = 1 + v_2(m)$:
   $$4 \mid b(x) \iff v_2(m) \text{ is odd} \iff v_2(x - 1) \text{ is even } (\ge 2) \qquad \left(\text{odd density } \sum_{j \ge 1} 2^{-2j} = \mathbf{\frac{1}{3}}\right).$$

2. **2-Line Unconditional Collatz Kill of $4 \mid b(x_t)$ (`[P]`):**  
   Every odd integer $x_t \ge 3$ with $4 \mid b(x_t)$ satisfies $v_2(x_t - 1) \ge 2$, hence $x_t \equiv 1 \pmod 4$. Therefore $3 x_t + 1 \equiv 4 \pmod 8$, forcing $a(x_t) \ge 2$ and
   $$T(x_t) = \frac{3 x_t + 1}{2^{a(x_t)}} \le \frac{3 x_t + 1}{4} < x_t.$$
   Every trajectory remaining inside $\{x \ge 3 : 4 \mid b(x)\}$ is strictly decreasing; **zero nontrivial `3x+1` cycles and zero divergent orbits** can satisfy $4 \mid b(x_t)$ everywhere (`X_0 = 1`, $\Delta = \infty$).

3. **Complete Mod-$8$ Thue–Morse Law & Universal $8 \nmid b(n)$ (`[P]`):**  
   Let $S(r) := \#\{1 \le k \le r : v_2(k) \text{ is even}\}$. Splitting $[1, 2q]$ into $q$ odd integers (all having even $v_2 = 0$) and $q$ even integers $2j$ ($v_2(2j)$ even $\iff v_2(j)$ odd) gives $S(2q) = q + (q - S(q)) = 2q - S(q) \equiv S(q) \pmod 2$, while $S(2q+1) = S(2q) + 1 \equiv S(q) + 1 \pmod 2$. By binary induction, **$S(r) \equiv s_2(r) \pmod 2$** (the binary popcount / Thue–Morse parity) for every $r \ge 0$.  
   Since $2 c(k) \equiv 4 \cdot \mathbf{1}_{v_2(k)\text{ even}} \pmod 8$, every odd $m = 2r+1$ satisfies $c(2r+1) = 2 + 2\sum_{k=1}^r c(k) \equiv 2 + 4 s_2(r) \equiv 6 + 4 s_2(m) \pmod 8$. Now induct on $e = v_2(m)$ for $m = 2r = 2^e u$ ($u$ odd, $e \ge 1$), using the bit-borrow identity $s_2(r - 1) = s_2(r) + (e - 1) - 1 \equiv s_2(r) + e \pmod 2$:
   - *Odd $e$ ($e - 1$ even):* $c(2r-1) \equiv 2 + 4 s_2(r-1) \equiv 6 + 4 s_2(r) \pmod 8$, and by IH $c(r) \equiv 6 + 4 s_2(r) \pmod 8$, so $c(2r) = c(2r-1) + c(r) \equiv 12 + 8 s_2(r) \equiv \mathbf{4} \pmod 8$.
   - *Even $e \ge 2$ ($e - 1$ odd):* $c(2r-1) \equiv 2 + 4 s_2(r) \pmod 8$, and by IH $c(r) \equiv 4 \pmod 8$, so $c(2r) \equiv 6 + 4 s_2(r) = \mathbf{6 + 4 s_2(m)} \pmod 8$.

   Since $s_2(2m+1) = s_2(m) + 1$, every odd integer $x \ge 3$ obeys:
   $$b(x) \bmod 8 = \begin{cases} 4 & \text{if } v_2(x - 1) \text{ is even } (\text{density } 1/3), \\ 2 & \text{if } v_2(x - 1) \text{ is odd and } 2 \mid s_2(x) \text{ (Evil, density } 1/3), \\ 6 & \text{if } v_2(x - 1) \text{ is odd and } 2 \nmid s_2(x) \text{ (Odious, density } 1/3). \end{cases}$$
   In particular, **$8 \nmid b(n)$ for EVERY $n \ge 0$** (`v_2(b(n)) \in \{0, 1, 2\}` universally; the sets $8 \mid b(x_t)$ and $16 \mid b(x_t)$ are identically empty on all of $\mathbb{N}$!).

**Exhaustive Certification (`p1_binary_partition.c`, `[C]`):** Verified across all $n \le 2{,}000{,}000$ (`999,999` odd $x \in [3, 2\cdot 10^6]$): `0` evenness errors, `0` multiples of `8`, `0` Churchhouse mod-$4$ errors, `0` mod-$8$ Thue–Morse errors, with **exact** equidistribution $b \equiv 2$: `333,333`, $b \equiv 4$: `333,333`, $b \equiv 6$: `333,333` (`1/3` each to the last integer). Also verified Rødseth's exact difference law (`[R: Rødseth 1970]`):
$$v_2\bigl(b(2^{m+2} t) - b(2^m t)\bigr) = \left\lfloor \frac{3m + 4}{2} \right\rfloor = \begin{cases} 3k & (m = 2k - 1), \\ 3k + 2 & (m = 2k) \end{cases} \qquad (\forall\text{ odd } t \ge 1,\; m \ge 1)$$
across `192` pairs ($1 \le m \le 12$, odd $t \le 31$) with **`0` errors**.

### 1.2 Theorem 1.2 (Exact Lag-1 `4 | b(x_t)` Correlation Sign Flip & Newman $3 \nmid y$ Odious Excess) `[P]`+`[C]`+`[R: Newman 1969]`

Writing an odd $2$-adic integer $x_t = 1 + 2^e u$ ($e = v_2(x_t - 1) \ge 1$, $u \in \mathbb{Z}_2^\times$ uniform Haar), the condition $4 \mid b(x_t)$ selects even $e \ge 2$ (`e = 2` with conditional Haar weight $3/4$; even $e \ge 4$ with conditional weight $1/4$):

1. **`3x + 1` (`+1/4` persistence):** $3x_t + 1 = 4 + 3 \cdot 2^e u$. At $e = 2$, $3x_t + 1 = 4(1 + 3u)$ strips all factors of $2$ from uniform even $1 + 3u \in 2\mathbb{Z}_2$, leaving $x_{t+1}$ uniform on $\mathbb{Z}_2^\times$ (conditional $4 \mid b$ probability $1/3$). At every even $e \ge 4$, $3x_t + 1 = 4(1 + 3 \cdot 2^{e-2} u)$ forces $a_t = 2$ and **$v_2(x_{t+1} - 1) = e - 2 \ge 2$ (EVEN with probability $1$!)**. Thus $\mathbb{P}(4 \mid b(x_{t+1}) \mid 4 \mid b(x_t)) = \frac{3}{4}\cdot\frac{1}{3} + \frac{1}{4}\cdot 1 = \mathbf{\frac{1}{2}}$, giving exact Pearson correlation $\rho_1 = \frac{1/6 - 1/9}{2/9} = \mathbf{+\frac{1}{4}}$.
2. **`3x - 1` (`-1/2` DETERMINISTIC anti-persistence):** For **every** even $e \ge 2$, $3x_t - 1 = 2 + 3 \cdot 2^e u = 2(1 + 3 \cdot 2^{e-1} u)$ has $1 + 3 \cdot 2^{e-1} u$ **odd**, forcing $a_t = 1$ and **$v_2(x_{t+1} - 1) = e - 1$ (ODD deterministically!)**. Hence **$4 \mid b(x_t) \implies 4 \nmid b(T_{-1}(x_t))$ for EVERY odd $x_t \ge 3$**, giving $\mathbb{P}(4 \mid b(x_{t+1}) \mid 4 \mid b(x_t)) = \mathbf{0}$ and $\rho_1 = \mathbf{-\frac{1}{2}}$ (a **`75` percentage-point sign flip** relative to `3x+1`!).
3. **`3x + 5` (`-1/8` anti-persistence):** $3x_t + 5 = 8 + 3 \cdot 2^e u$. At $e = 2$, $x_{t+1} - 1 = 1 + 3u$ is uniform in $2\mathbb{Z}_2$ (prob $1/3$). At every even $e \ge 4$, $a_t = 3$ and $v_2(x_{t+1} - 1) = e - 3$ is ODD (prob $0$). Thus $\mathbb{P} = \frac{3}{4}\cdot\frac{1}{3} = \mathbf{\frac{1}{4}}$ and $\rho_1 = \mathbf{-\frac{1}{8}}$.
4. **`5x + 1` (`+1/4` persistence):** $5x_t + 1 = 2(3 + 5 \cdot 2^{e-1} u)$. At $e = 2$, $x_{t+1} - 1 = 2(1 + 5u)$ has $v_2(x_{t+1}-1) = 1 + v_2(1 + 5u)$, which is even with probability $2/3$ (since $v_2(1+5u)$ is odd with probability $2/3$). At even $e \ge 4$, $v_2(x_{t+1}-1) = 1$ (odd, prob $0$). Thus $\mathbb{P} = \frac{3}{4}\cdot\frac{2}{3} = \mathbf{\frac{1}{2}}$ and $\rho_1 = \mathbf{+\frac{1}{4}}$.

**Certified `1,000,000`-Transition Benchmark (`p1_binary_partition.c`, odd $x \in [3, 500{,}001]$, `[C]`):**

| Map | $N$ | $\mathbb{P}(4 \mid b(y) \mid 4 \mid b(x))$ Emp. | Exact | $r_1(\mathbf{1}_{4 \mid b})$ Emp. | Exact | $r_1(3 \mid b)$ ($z$) | $r_1(5 \mid b)$ ($z$) | $r_1(7 \mid b)$ ($z$) | $\mathbb{P}(b(y) \equiv 6 \mid b(y) \in \{2, 6\})$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`3x+1`** | `249,991` | `0.500144` | **`1/2`** | **`+0.250116`** | **`+0.250`** | `-0.00029` (`-0.14`) | `+0.00025` (`+0.12`) | `+0.00018` (`+0.09`) | **`0.5514`** (`+10.28 pp` Odious) |
| **`3x-1`** | `249,991` | **`0.000000`** | **`0`** | **`-0.500078`** | **`-0.500`** | `-0.00317` (`-1.58`) | `-0.00011` (`-0.05`) | `+0.00053` (`+0.26`) | **`0.5373`** (`+7.46 pp` Odious) |
| **`3x+5`** | `249,992` | `0.250033` | **`1/4`** | **`-0.125039`** | **`-0.125`** | `-0.00111` (`-0.56`) | `+0.00201` (`+1.01`) | `+0.00085` (`+0.42`) | **`0.5373`** (`+7.46 pp` Odious) |
| **`5x+1`** | `249,995` | `0.499994` | **`1/2`** | **`+0.250012`** | **`+0.250`** | `-0.00431` (`-2.15`) | `+0.00283` (`+1.42`) | `+0.00175` (`+0.88`) | **`0.4971`** (flat `50/50`) |

- **Mod-$3, 5, 7$ Verdict (`[C]`):** Across all `12` map$\times$prime pairs, $b(x_t) \bmod 3, 5, 7$ exhibits pure zero-bias Haar mixing (`|z| \le 2.15`), with odd-$x$ frequencies matching $1/p$ (`33.52%`, `20.19%`, `14.33%` on $x \le 10^6$).
- **Newman $3 \nmid y$ Forensic Discovery (`[P]`+`[C]`+`[R: Newman 1969]`):** On `3x+1`, `3x-1`, and `3x+5`, `b(T(x)) ≡ 6 (mod 8)` (Odious) beats `b(T(x)) ≡ 2 (mod 8)` (Evil) by `+7.5` to `+10.3 pp`, whereas `5x+1` is flat (`49.71%`). The exact mechanism is **Newman's phenomenon**: multiples of $3$ have an exact $\Theta(N^{\log_4 3})$ excess of Evil numbers (`58.22%` Evil vs `41.78%` Odious on odd $y \le 500{,}001$ with $3 \mid y, v_2(b)=1$), so the forced $3 \nmid T(x)$ output of all $3x \pm d$ maps inherits the exact complementary Odious excess (`54.11%` Odious vs `45.89%` Evil on $3 \nmid y$ control, matching `53.73–55.14%`!).

### 1.3 Mahler–de Bruijn Asymptotic Step Law & Exact Constant Correction `[P]`+`[C]`+`[R: Mahler 1940, de Bruijn 1948]`

By Mahler (1940), $\ln b(n) \sim \frac{(\ln n)^2}{2 \ln 2} = \frac{\ln 2}{2} (\log_2 n)^2$, refined by de Bruijn (1948) to $\ln b(n) = \frac{1}{2 \ln 2} \bigl(\ln(n/\ln n)\bigr)^2 + O(\log n)$. Differentiating along a step $x_{t+1} = (3 x_t + 1)/2^{a_t} \sim c_t x_t$ ($c_t := 3/2^{a_t}$) **multiplies** (does not divide) by $\ln 2$:
$$\ln b(x_{t+1}) - \ln b(x_t) \sim \ln\!\left(\frac{3}{2^{a_t}}\right) \log_2 x_t \qquad \left(\text{equivalently } \log_2 b(x_{t+1}) - \log_2 b(x_t) \sim \log_2\!\left(\frac{3}{2^{a_t}}\right) \log_2 x_t\right),$$
refuting a naive formula with $\frac{\log_2(3/2^{a_t})}{\ln 2} \log_2 x_t$ (which overshoots by $(\ln 2)^{-2} \approx 2.08\times$, giving `+11.56` vs exact `+4.09` at $x = 13{,}331, a = 1$). Including de Bruijn's $-\log_2 \ln x_t + \frac{1}{2}\log_2 c_t$ shift matches exact $\ln b(x_{t+1}) - \ln b(x_t)$ (`p3_values_and_supercong.py`, $x \le 20{,}000$) to **`93–95%`** already at $x \approx 10^4$ (e.g., $x = 12{,}005, a = 4$: exact `-14.5018`, de Bruijn `-15.2537`, ratio `0.9507`; $x = 13{,}331, a = 1$: exact `+4.0945`, de Bruijn `+4.3577`, ratio `0.9396`).

---

## Pillar 2 — Franel Numbers $F_n^{(r)}$ & Central Trinomial Numbers $T_n$: Lucas Fractals, Even-$r$ Tail-Block Law, & Record $\dim_H = 0.93147$ Zero-Float Benford Kills

### 2.1 Theorem 2.1 (Lucas Products, $2$-Adic Divisibility, & Even-$r$ Tail-Block Law) `[P]`+`[C]`+`[R: Lucas, Franel 1894]`

Let $F_n^{(r)} := \sum_{k=0}^n \binom{n}{k}^r$ ($r \ge 1$) and $T_n := [z^n](1 + z + z^2)^n = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k}\binom{2k}{k}$.

1. **2-Line Lucas Products (`[P]`):**  
   - *Franel:* Writing $n = \sum_i d_i p^i$ and $k = \sum_i c_i p^i$ ($0 \le c_i, d_i < p$), Lucas's Theorem $\binom{n}{k} \equiv \prod_i \binom{d_i}{c_i} \pmod p$ immediately gives
     $$F_n^{(r)} \equiv \sum_{0 \le c_i \le d_i} \prod_{i \ge 0} \binom{d_i}{c_i}^r = \prod_{i \ge 0} \left(\sum_{c_i=0}^{d_i} \binom{d_i}{c_i}^r\right) = \prod_{i \ge 0} F_{d_i}^{(r)} \pmod p \qquad (\forall r \ge 1,\; \forall\text{ prime } p).$$
   - *Central Trinomial:* In $\mathbb{F}_p[[t]]$ for any odd prime $p$, the generating function $\sum_{n \ge 0} T_n t^n = (1 - 2t - 3t^2)^{-1/2}$ satisfies
     $$(1 - 2t - 3t^2)^{-1/2} = (1 - 2t - 3t^2)^{(p-1)/2} \cdot (1 - 2t^p - 3t^{2p})^{-1/2} \pmod p.$$
     Because $(1 - 2t - 3t^2)^{(p-1)/2}$ has degree $p - 1 < p$, coefficients of $t^{a p + b}$ ($0 \le b < p$) never mix across carries (avoiding the carry pitfall of expanding $(1 + z + z^2)^n$ directly!), giving $T_{a p + b} \equiv T_b T_a \pmod p$ and hence **$T_n \equiv \prod_{i \ge 0} T_{d_i} \pmod p$**. For $p = 2$, every $k \ge 1$ term has $\binom{2k}{k} = 2\binom{2k-1}{k-1}$ even, so **$T_n \equiv 1 \pmod 2$ for every $n \ge 0$**.

2. **Exact $2$-Adic Divisibility Laws for $F_x^{(r)}$ (`[P]`+`[C]`):**  
   - **Universal $4 \mid F_x^{(r)}$ for Odd $x \ge 3$ (`[P]`):** By $k \leftrightarrow x - k$ symmetry, $F_x^{(r)} = 2 \sum_{k=0}^{(x-1)/2} \binom{x}{k}^r$. Since $\binom{x}{k}^r \equiv \binom{x}{k} \pmod 2$ for every $r \ge 1$ and the row contains exactly $2^{s_2(x)}$ odd binomial coefficients, the half-sum contains $2^{s_2(x)-1}$ odd terms, which is even iff $s_2(x) \ge 2$ (i.e., **every odd $x \ge 3$**). Thus **$4 \mid F_x^{(r)}$ identically for all odd $x \ge 3$ and all $r \ge 1$** ($v_2(F_1^{(r)}) = 1$ uniquely).
   - **Even-$r$ Mod-$2^{\min(2s, 2 + v_2(2s))}$ Law (`[P]`+`[C]`):** For every even $r = 2s \ge 2$, every odd $\binom{n}{k}$ satisfies $\binom{n}{k}^{2s} \equiv 1 \pmod{2^{2+v_2(2s)}}$ while every even $\binom{n}{k}$ satisfies $2^{2s} \mid \binom{n}{k}^{2s}$; summing gives **$F_n^{(2s)} \equiv 2^{s_2(n)} \pmod{2^{\min(2s, 2 + v_2(2s))}}$** (`[P]`). In particular, for $r = 4$ and $r = 8$, $F_n^{(r)} \equiv 2^{s_2(n)} \pmod{16}$ (`0` errors on $n \le 511$), proving $v_2(F_n^{(4)}) = s_2(n)$ for $s_2(n) \le 3$ and $16 \mid F_n^{(4)} \iff s_2(n) \ge 4$. Exhaustive exact computation (`p3_values_and_supercong.py`) further certifies **`v_2(F_n^{(4)}) = s_2(n)` with `0` errors for all $0 \le n \le 511$** (`[C]`).

3. **Even-$r$ Tail-Block Theorem & Exact Low-Digit Root Rules (`[P]`+`[C]`):**  
   Write $d = p - 1 - m$ ($0 \le m < p$). Modulo $p$, $\binom{p-1-m}{k} \equiv (-1)^k \binom{m+k}{m} = (-1)^k \frac{(k+1)\cdots(k+m)}{m!}$ vanishes for $p - m \le k \le p - 1$. For **even $r = 2s \ge 2$**, $(-1)^{rk} = +1$, so
   $$F_{p-1-m}^{(2s)} \equiv \frac{1}{(m!)^{2s}} \sum_{k \in \mathbb{F}_p} \bigl((k+1)\cdots(k+m)\bigr)^{2s} \pmod p.$$
   The summand polynomial has degree $2s m$. By Fermat's power-sum vanishing lemma ($\sum_{k \in \mathbb{F}_p} k^j \equiv 0 \pmod p$ for all $0 \le j < p - 1$), **every $m \le \lfloor (p - 2) / (2s) \rfloor$ forces $F_{p-1-m}^{(2s)} \equiv 0 \pmod p$ identically**! That is, for every odd prime $p$ and even $r \ge 2$, the entire contiguous top digit block $\{p - 1 - \lfloor (p-2)/r \rfloor, \dots, p - 1\}$ lies inside $R_p^{(r)}$.  
   Furthermore, $F_1^{(r)} = 2$ and $T_1 = 1$ prove **`1 \notin R_p^{(r)}`** and **`1 \notin R_p^{(\mathrm{tri})}`** for every odd prime $p$ (so none of these fractals triggers the universal $D_1^{(p)}$ divergence kill), while $F_2^{(r)} = 2(2^{r-1} + 1)$ and $F_3^{(r)} = 2(3^r + 1)$ give exact low-digit rules:
   $$2 \in R_p^{(r)} \iff p \mid (2^{r-1} + 1), \qquad 3 \in R_p^{(r)} \iff p \mid (3^r + 1).$$
   Finally, for $r = 3$, the central digit $(p - 1)/2$ obeys the exact $\mathbb{Q}(\sqrt{-2})$ inert-prime law $F_{(p-1)/2}^{(3)} \equiv 0 \pmod p \iff p \equiv 5, 7 \pmod 8$ (`24/24` odd primes $p < 100$, `0` errors, `[C]`).

**Exhaustive Certification (`p2_franel_trinomial_atlas.c`, `[C]`):** Verified **`84,042`** Franel Lucas checks ($r = 3..8$, $p \in \{3, 5, 7, 11, 13, 17, 19\}$, $n \le 2{,}000$) and **`14,007`** Central Trinomial Lucas checks against exact DP (**`98,049` checks, `0` errors**), `0` errors on $4 \mid F_x^{(r)}$ and $F_n^{(4,8)} \equiv 2^{s_2(n)} \pmod{16}$ ($n \le 511$), and **`90/90`** Even-$r$ Tail-Block checks ($p \le 31$, `0` errors).

### 2.2 Complete Root-Digit Atlas $R_p^{(r)}$ & $R_p^{(\mathrm{tri})}$ ($p \le 31$, Nonempty Sets) `[C]`

| Prime $p$ | Central Trinomial $T_n$ | $F_n^{(3)}$ | $F_n^{(4)}$ | $F_n^{(5)}$ | $F_n^{(6)}$ | $F_n^{(7)}$ | $F_n^{(8)}$ |
|---:|---|---|---|---|---|---|---|
| `3` | `{2}` (`0.6309`) | $\emptyset$ | `{2}` (`0.6309`) | $\emptyset$ | `{2}` (`0.6309`) | $\emptyset$ | `{2}` (`0.6309`) |
| `5` | $\emptyset$ | **`{2}`** (`0.8614`) | `{4}` (`0.8614`) | $\emptyset$ | **`{3,4}`** (`0.6826`) | **`{2}`** (`0.8614`) | `{4}` (`0.8614`) |
| `7` | `{3}` (`0.9208`) | `{3}` (`0.9208`) | **`{5,6}`** (`0.8271`) | $\emptyset$ | `{6}` (`0.9208`) | $\emptyset$ | **`{4,5,6}`** (`0.7124`) |
| `11` | $\emptyset$ | $\emptyset$ | **`{5,8..10}`** (`0.8115`) | $\emptyset$ | **`{2,9,10}`** (`0.8672`) | $\emptyset$ | `{9,10}` (`0.9163`) |
| `13` | $\emptyset$ | `{6}` (`0.9688`) | `{10..12}` (`0.8977`) | `{9}` (`0.9688`) | `{7,11,12}` (`0.8977`) | `{2}` (`0.9688`) | `{11,12}` (`0.9349`) |
| `17` | `{5,11}` (`0.9558`) | $\emptyset$ | `{13..16}` (`0.9053`) | **`{2,4,7,9,11}`** (`0.8771`) | `{11,14..16}` (`0.9053`) | `{15}` (`0.9786`) | `{3,15,16}` (`0.9315`) |
| `19` | `{4,14}` (`0.9622`) | $\emptyset$ | `{14..18}` (`0.8963`) | $\emptyset$ | `{5,10,16..18}` (`0.8963`) | $\emptyset$ | `{16..18}` (`0.9416`) |
| `23` | $\emptyset$ | `{11}` (`0.9858`) | `{5,17..22}` (`0.8843`) | `{16}` (`0.9858`) | `{11,19..22}` (`0.9218`) | `{17}` (`0.9858`) | `{18,20..22}` (`0.9391`) |
| `29` | $\emptyset$ | `{12,14,16}` (`0.9676`) | `{22..28}` (`0.9180`) | $\emptyset$ | `{22,24..28}` (`0.9312`) | `{22}` (`0.9896`) | `{25..28}` (`0.9559`) |
| `31` | $\emptyset$ | `{15}` (`0.9905`) | `{9,21,23..30}` (`0.8866`) | `{15}` (`0.9905`) | `{11,26..30}` (`0.9374`) | $\emptyset$ | `{22,27..30}` (`0.9488`) |

*(Note: By Fermat's Little Theorem, $F_d^{(r+p-1)} \equiv F_d^{(r)} \pmod p$. At $p = 17$, $r = 13$ satisfies $2^{12} + 1 = 4097 = 17 \cdot 241$, yielding $R_{17}^{(13)} = \{2\}$.)*

### 2.3 Theorem 2.2 (14 Zero-Float Exact-Integer Benford Circle-Covering Kills, $\Delta = \infty$, New Record $\dim_H = \mathbf{0.93147}$) `[P]`+`[C]`

Partition $\mathbb{T}_p = [0, 1)$ into $N$ half-open bins $I_j = [j/N, (j+1)/N)$ with threshold $X_0 = 100{,}000 \ge p^{k-1}$. Our pure big-integer auditor (`p2_benford_cert_verify.py`, importing zero `math` / zero `float` calls) independently certifies for every fractal below:
1. Every omitted dead bin run $[j_0, j_1)$ lies strictly inside a merged contiguous forbidden $k$-digit base-$p$ prefix interval $[p_{\mathrm{start}}, p_{\mathrm{end}}) \subseteq [p^{k-1}, p^k)$ via exact big-integer inequalities $p_{\mathrm{start}}^N \le p^{(k-1)N + j_0}$ and $p^{(k-1)N + j_1} \le p_{\mathrm{end}}^N$.
2. Exact big-integer binary search finds $(q_a, s_{\min}[a], s_{\max}[a])$ for every $a \in \{1, \dots, 11\}$ enclosing $\{\log_p(3/2^a)\}$ and $\{\log_p(3/2^a)\} + \log_p(1 + 1/(3X_0))$, with a universal catch-all edge of weight $12$ covering all $a \ge 12$.
3. Explicit integer potentials $\Phi : V \to \mathbb{Z}_{\ge 0}$ and $(P, Q)$ satisfy $Q \cdot a + \Phi(u) - \Phi(v) \ge P$ on every sound edge, $12 Q + \min\Phi - \max\Phi \ge P$, and **$2^P X_0^Q > (3X_0 + 1)^Q$**, unconditionally ruling out both nontrivial cycles with $x_{\min} \ge X_0$ and all divergent orbits.
4. Direct exact-integer iteration closes all `49,999` odd $3 \le x < 100{,}000$ (every one descends strictly below its start).

| # | Fractal Set | Base $p$ | Forbidden Digits $R$ | $\dim_H$ | $(k, N)$ | Alive $V/N$ | Certified $P/Q$ | $\operatorname{span}\Phi$ | Sound Edges | Gate-0 Real Cycles (`404` + `5x+1`) |
|---:|---|---:|---|---:|---|---:|---:|---:|---:|---|
| 1 | $Z_3^{(\mathrm{tri})} = Z_3^{(4,6,8)}$ | `3` | `{2}` | `0.63093` | `(5, 600)` | `97/600` | `4/1 = 4.000` | `7` | `295` | `2/404` + `1/3` `5x+1` |
| 2 | **$Z_5^{(3)} = Z_5^{(7)}$** | `5` | `{2}` | `0.86135` | `(5, 1600)` | `672/1600` | `13/7 = 1.857` | `52` | `6,124` | **`10/404`** (`3x+5 {19,31,49}`) + `1/3` `5x+1` |
| 3 | $Z_5^{(6)}$ | `5` | `{3, 4}` | `0.68261` | `(5, 600)` | `107/600` | `4/1 = 4.000` | `6` | `369` | `8/404` (`3x-1 {5,7}`) |
| 4 | $Z_7^{(4)}$ | `7` | `{5, 6}` | `0.82709` | `(4, 1200)` | `489/1200` | `7/3 = 2.333` | `28` | `4,736` | `8/404` + `1/3` `5x+1` |
| 5 | $Z_7^{(8)}$ | `7` | `{4, 5, 6}` | `0.71241` | `(3, 800)` | `225/800` | `5/2 = 2.500` | `10` | `1,538` | `3/404` + `1/3` `5x+1` |
| 6 | $Z_{11}^{(4)}$ | `11` | `{5, 8, 9, 10}` | `0.81151` | `(3, 1200)` | `490/1200` | `7/3 = 2.333` | `28` | `4,502` | `12/404` + `2/3` `5x+1` |
| 7 | $Z_{11}^{(6)}$ | `11` | `{2, 9, 10}` | `0.86719` | `(3, 2000)` | `921/2000` | `17/10 = 1.700` | `56` | `9,337` | `17/404` + `1/3` `5x+1` |
| 8 | **$Z_{17}^{(5)}$** *(top single)* | `17` | `{2, 4, 7, 9, 11}` | **`0.87706`** | `(3, 2400)` | `1109/2400` | `19/10 = 1.900` | `98` | `10,689` | `4/404` + `1/3` `5x+1` |
| 9 | $Z_7^{(3)} \cap Z_7^{(6)}$ | `7` | `{3, 6}` | `0.82709` | `(4, 1600)` | `632/1600` | `7/3 = 2.333` | `24` | `6,008` | `17/404` |
| 10 | $Z_{13}^{(3)} \cap Z_{13}^{(4)}$ | `13` | `{6, 10, 11, 12}` | `0.85663` | `(3, 2000)` | `980/2000` | `42/25 = 1.680` | `144` | `11,014` | `10/404` + `2/3` `5x+1` |
| 11 | $Z_{13}^{(7)} \cap Z_{13}^{(8)}$ | `13` | `{2, 11, 12}` | **`0.89771`** | `(4, 3000)` | `1537/3000` | `42/25 = 1.680` | `144` | `17,712` | `13/404` + `1/3` `5x+1` |
| 12 | $Z_{17}^{(4)} \cap Z_{17}^{(8)}$ | `17` | `{3, 13..16}` | `0.87706` | `(3, 2400)` | `1190/2400` | `33/20 = 1.650` | `133` | `12,588` | **`19/404`** + `1/3` `5x+1` |
| 13 | $Z_{17}^{(\mathrm{tri})} \cap Z_{17}^{(4)}$ | `17` | `{5, 11, 13..16}` | `0.84635` | `(3, 2400)` | `1090/2400` | `19/10 = 1.900` | `79` | `10,419` | `10/404` + `2/3` `5x+1` |
| **14** | **$Z_{17}^{(\mathrm{tri})} \cap Z_{17}^{(13)}$** | **`17`** | **`{2, 5, 11}`** | **`0.93147`** | **`(3, 2000)`** | **`1259/2000`** | **`17/10 = 1.700`** | **`72`** | **`16,705`** | **`13/404` + `2/3` `5x+1`** |

**Total Certified:** **`14/14` PASS**, **`112,036` sound big-integer transitions verified (zero floats)**, **`49,999` odd starts closed below $100{,}000$**.

**Geometric Mechanism of the New All-Time Record $\dim_H = \log_{17}(14) = 0.93147$ (`[P]`+`[C]`):**  
Why does $Z_{17}^{(\mathrm{tri})} \cap Z_{17}^{(13)}$ ($R = \{2, 5, 11\}$) shatter the prior Benford record (`0.91631`) with a huge `P/Q = 1.700` margin and `span(Phi) = 72`, whereas even-$r$ Franel fractals like $Z_{29}^{(4)}$ ($R = \{22..28\}$, $\dim_H = 0.91796$) and $Z_{41}^{(4)}$ ($R = \{3, 31..40\}$, $\dim_H = 0.91588$) survive? Any contiguous surviving leading-digit interval $[A, B)$ with ratio $B/A \ge 2$ traps a closed `{1, 2}`-orbit (`a=1` maps $[A, \frac{4}{3}A) \to [\frac{3}{2}A, 2A)$; `a=2` maps $[\frac{4}{3}A, 2A) \to [A, \frac{3}{2}A)$) approximating $\mu^* \to \log_2 3$ from below without ever wrapping around $p$. For pure tail-block fractals like $Z_{29}^{(4)}$, $[1, 22)$ has ratio $22 \gg 2$! In contrast, $R = \{2, 5, 11\}$ in base $17$ slices $\mathbb{T}_{17}$ into four surviving leading-digit arcs — $[1, 2)$ (`ratio 2.00`), $[3, 5)$ (`ratio 1.67`), $[6, 11)$ (`ratio 1.83`), and $[12, 17)$ (`ratio 1.42`) — **every single arc has ratio $\le 2$**, eliminating every unwrapping `{1, 2}` pocket!

---

## Pillar 3 — Value-Sequence Rigidity, $\{O_n^{(3)}\}$ Refutation, & Exact Lucas-Supercongruence Factorization

### 3.1 Theorem 3.1 (Pure Central Trinomial & Half/Quarter-Franel Kills vs. Odd-Part $\{O_n^{(3)}\}$ Refutation) `[P]`+`[C]`+`[R]`

1. **1-Line Unconditional Kill of Pure Central Trinomial $\{T_n\}$ (`[P]`):**  
   Every $T_n$ is odd (`1, 1, 3, 7, 19, 51, 141, 393, ...`), and for every $n \ge 2$ the recurrence $(n+1) T_{n+1} = (2n+1) T_n + 3n T_{n-1}$ gives
   $$T_{n+1} > \frac{2n+1}{n+1} T_n \ge \frac{5}{3} T_n \ge \frac{3 T_n + 1}{2} \ge T(T_n)$$
   (since $T_n \ge 3$ for $n \ge 2$; empirically $\min_{n \ge 2} T_{n+1}/T_n = 7/3$). Hence every `3x+1` transition inside $\{T_n\}$ is strictly non-increasing, proving **zero nontrivial `3x+1` cycles and zero divergent orbits** (`X_0 = 1`).
2. **1-Line Unconditional Kill of Fixed-Denominator Half/Quarter-Franel $\{F_n^{(r)} / 2^c\}$ (`[P]`):**  
   For every $r \ge 2$ and every $n \ge 1$, $\binom{n+1}{k}^r = (\binom{n}{k} + \binom{n}{k-1})^r \ge \binom{n}{k}^r + \binom{n}{k-1}^r$ (strict at $k = 1$), so **$F_{n+1}^{(r)} > 2 F_n^{(r)}$** (empirically $\min F_{n+1}^{(3)}/F_n^{(3)} = 5$, $\min F_{n+1}^{(4)}/F_n^{(4)} = 9$). Dividing by any fixed power $2^c$ ($c = 0, 1, 2, \dots$) preserves ratio $> 2 > (3x+1)/(2x)$ for all $x \ge 3$: **zero nontrivial `3x+1` cycles and zero divergent orbits** in $\{F_n^{(r)} / 2^c\}$ for every $r \ge 2, c \ge 0$.
3. **Sharp Refutation `[R]` of Monotonicity for Full Odd-Part $\{O_n^{(3)} = F_n^{(3)} / 2^{v_2(F_n^{(3)})}\}$ (`[C]`+`[H]`):**  
   Stripping the full $2$-adic part destroys monotonicity for $r = 3$: because $v_2(F_n^{(3)})$ surges abruptly at high-popcount integers ($v_2(F_7^{(3)}) = 9$ vs $v_2(F_6^{(3)}) = 4$; $v_2(F_{255}^{(3)}) = 22$ vs $v_2(F_{254}^{(3)}) = 14$), $\{O_n^{(3)}\} = \{1, 1, 5, 7, 173, 563, 949, \mathbf{205}, 369581, \dots\}$ drops by `4.6×` at $n = 6 \to 7$ and plunges by **`32.1×` (`ratio = 0.031128`) at $n = 254 \to 255$**! Remarkably, the famous **`3x - 1` cycle `{5, 7}`** sits inside $\{O_n^{(3)}\}$ as $(O_2^{(3)}, O_3^{(3)})$, whereas on `3x + 1` we certify **zero nontrivial transitions** among $\{O_n^{(3)} : n \le 500\}$ (only $5 \to 1$). Proving globally that $\{O_n^{(3)}\}$ admits no `3x+1` cycles/divergence requires an unconditional sublinear upper bound $v_2(F_n^{(3)}) < (3 - \log_2 3) n$ (empirically $v_2(F_n^{(3)}) \le 3 \log_2(n+1)$ for all $n \le 500$, open `[H]`). By contrast, $\{O_n^{(4)}\}$ is strictly increasing with $\min_{1 \le n < 80} O_{n+1}^{(4)}/O_n^{(4)} = 41/9 = 4.556$ (`[C]`), and unconditionally killed modulo the certified identity $v_2(F_n^{(4)}) = s_2(n)$.

### 3.2 Theorem 3.2 (Apéry–Franel & Central Trinomial Supercongruences + Exact Lucas-Supercongruence Factorization) `[P]`+`[C]`+`[R: Kazandzidis]`

1. **Apéry–Franel Recurrence & $p^3$ vs. $p^2$ Supercongruences (`[P]`+`[C]`):**  
   Verified $(n+1)^2 F_{n+1}^{(3)} = (7n^2 + 7n + 2) F_n^{(3)} + 8n^2 F_{n-1}^{(3)}$ with `0` errors through $n = 2{,}200$. Verified $F_{pm}^{(3)} \equiv F_m^{(3)} \pmod{p^3}$ with **`0` errors** for all $p \in \{3, 5, 7, 11, 13\}$ ($p m \le 2{,}200$). Notably, even though Kazandzidis's $\binom{pm}{pk} \equiv \binom{m}{k} \pmod{p^3}$ fails at $p = 3$, cubing restores it in **2 lines (`[P]`)**: for $3 \nmid k$, $3 \mid \binom{3m}{k} \implies 27 \mid \binom{3m}{k}^3$; for $k = 3j$, $\binom{3m}{3j} \equiv \binom{m}{j} \pmod 9 \implies \binom{3m}{3j}^3 \equiv \binom{m}{j}^3 \pmod{27}$ by Lifting The Exponent (LTE). Conversely, Central Trinomial $T_{pm} \equiv T_m \pmod{p^2}$ holds with `0` errors for $p \in \{5, 7, 11, 13\}$ (failing mod $p^3$) and **fails mod $9$ at $p = 3$** (`67/733` nonzero residues).

2. **Exact Lucas-Supercongruence Factorization (`[C]`+`[P]`):**  
   Far from Haar-random mixing, the leading supercongruence quotients obey an **exact base-$p$ Lucas factorization** (`0` errors across every tested prime $p \le 13$, $p m \le 2{,}200$): writing $m = p q + d$ ($0 \le d < p$),
   $$\frac{F_{p m}^{(3)} - F_m^{(3)}}{p^3} \equiv F_q^{(3)} \cdot c_p^{(F)}(d) \pmod p \quad (p \in \{3, 5, 7, 11, 13\}), \qquad \frac{T_{p m} - T_m}{p^2} \equiv T_q \cdot c_p^{(T)}(d) \pmod p \quad (p \in \{5, 7, 11, 13\}),$$
   where $c_p^{(F)}(d) := \frac{F_{pd}^{(3)} - F_d^{(3)}}{p^3} \bmod p$ and $c_p^{(T)}(d) := \frac{T_{pd} - T_d}{p^2} \bmod p$ (with $c_p(0) = 0$ identically).

| Family & Prime | Range $m \le M$ | Mod-$p^k$ Errs | Lucas-Factor Errs | Base Vector $c_p(0..p-1)$ | `3x+1` Match Rate (vs $1/p$) |
|---|---:|---:|---:|---|---:|
| **`F3`, `p = 3`** (`k=3`) | `733` | `0` | **`0`** | `[0, 2, 1]` | **`66.45%`** (`200/301` vs `33.3%`!) |
| **`F3`, `p = 5`** (`k=3`) | `440` | `0` | **`0`** | `[0, 3, 2, 1, 0]` | **`46.63%`** (`83/178` vs `20.0%`!) |
| `F3`, `p = 7` (`k=3`) | `314` | `0` | **`0`** | `[0, 5, 4, 0, 4, 5, 1]` | `24.41%` (`31/127` vs `14.3%`) |
| `F3`, `p = 11` (`k=3`) | `200` | `0` | **`0`** | `[0, 2, 1, 3, 4, 3, 4, 6, 6, 8, 8]` | `7.59%` (`6/79` vs `9.1%`) |
| `F3`, `p = 13` (`k=3`) | `169` | `0` | **`0`** | `[0, 9, 12, 4, 3, 4, 10, 8, 5, 9, 1, 4, 8]` | `1.49%` (`1/67` vs `7.7%`) |
| `Tri`, `p = 5` (`k=2`) | `440` | `0` | **`0`** | `[0, 2, 3, 4, 4]` | `13.48%` (`24/178` vs `20.0%`) |
| `Tri`, `p = 7` (`k=2`) | `314` | `0` | **`0`** | `[0, 1, 4, 6, 0, 6, 2]` | `21.26%` (`27/127` vs `14.3%`) |
| `Tri`, `p = 11` (`k=2`) | `200` | `0` | **`0`** | `[0, 3, 1, 4, 6, 6, 8, 3, 7, 7, 1]` | `10.13%` (`8/79` vs `9.1%`) |
| `Tri`, `p = 13` (`k=2`) | `169` | `0` | **`0`** | `[0, 12, 9, 12, 5, 6, 10, 7, 3, 7, 11, 3, 9]` | `5.97%` (`4/67` vs `7.7%`) |

3. **Two Striking Collatz Corollaries:**  
   - **Deterministic Mod-$81$ Lock at $p = 3$ (`[P]`+`[C]`):** Since $F_0^{(3)} = 1, F_1^{(3)} = 2, F_2^{(3)} \equiv 1 \pmod 3$, Lucas's Theorem gives $F_q^{(3)} \equiv (-1)^q \pmod 3$, so $(-1)^q c_3^{(F)}(d)$ equals **`2`** for every odd $3 \nmid m$, **`1`** for every even $3 \nmid m$, and **`0`** for every $3 \mid m$. Because $3 \nmid x_t$ for all $t \ge 1$ under `3x+1`, **100% of Collatz states $t \ge 1$ lock identically to $\frac{F_{3x_t}^{(3)} - F_{x_t}^{(3)}}{27} \equiv 2 \pmod 3$** (i.e., $F_{3x_t}^{(3)} \equiv F_{x_t}^{(3)} + 54 \pmod{81}$)!
   - **Unconditional Benford Kill of Mod-$5^4$ Supercongruence Avoidance (`[P]`+`[C]`):** At $p = 5$, $c_5^{(F)} = [0, 3, 2, 1, 0]$, so $5^4 \nmid (F_{5x_t}^{(3)} - F_{x_t}^{(3)})$ forces $x_t \bmod 5 \in \{1, 2, 3\}$ and $\lfloor x_t / 5 \rfloor \in Z_5^{(3)}$ (no base-$5$ digit `2` anywhere above the units digit!). For every $x_t \ge X_0 = 100{,}000 > 5^6$, the top $k = 5$ base-$5$ digits of $x_t$ lie strictly inside $\lfloor x_t / 5 \rfloor$ and forbid digit `2`; hence **our exact zero-float $Z_5^{(3)}$ Benford certificate (`P/Q = 13/7`) immediately kills all nontrivial `3x+1` cycles and all divergent orbits avoiding $F_{5x_t}^{(3)} \equiv F_{x_t}^{(3)} \pmod{625}$**!

---

## Pillar 4 — Complete `404`-Cycle (`5,943` Nodes) + `3` `5x+1` Cycles Audit & Honest Barrier

### 4.1 Complete Gate-0 Calibration Audit (`p4_cycle_audit.c`, `[C]`)

| Observable / Killed Set | `404` Real `3x ± d` Cycles (`5,943` nodes) | `3` `5x+1` Cycles (`8` nodes) | Representative Gate-0 Witnesses / Notes |
|---|---|---|---|
| **Binary Partition Node Mod-$8$** | `b=4`: `1,983 (33.37%)`; **`b=6` (Odious): `2,521 (42.42%)`** vs **`b=2` (Evil): `1,410 (23.73%)`** | — | Amplifies Newman $3 \nmid y$ Odious bias (`+18.69 pp`!) |
| **Pure $4 \mid b(x_t)$ (Killed on `3x+1`)** | **`2/404`** | `0/3` | `3x+97` (min `13`), `3x+101` (min `37`) |
| **Pure $v_2(b)=1$ / $b \equiv 6$ / $b \equiv 2$** | `18/404` / `7/404` / `0/404` | `0/3` each | Newman asymmetry yields `7` pure Odious vs `0` pure Evil cycles |
| **Pure $3 \mid b$ / $3 \nmid b$ / $5 \mid b$ / $7 \mid b$** | `1` / `45` / `0` / `1` / `404` | — | Node rates `30.00%`, `20.76%`, `14.84%` match Haar $1/p$ |
| **Record Benford Kill $Z_{17}^{(\mathrm{tri})} \cap Z_{17}^{(13)}$ ($\dim_H = 0.93147$)** | **`13/404`** | **`2/3`** | `3x+11` (min `1`), `3x+37` (min `29`), `3x+43`, `3x+55` |
| **Top Single Franel Kill $Z_{17}^{(5)}$ ($\dim_H = 0.87706$)** | **`4/404`** | `1/3` | `3x+17`, `3x+37` (min `29`), `3x+119`, `3x+203` |
| **Union of All `14` Killed Franel / Trinomial Fractals** | **`52/404` (`12.87%`)** | **`2/3`** | Every single one of `14` killed fractals is non-vacuous (`2` to `19` hits each!) |
| **Killed Mod-$5^4$ Supercongruence Avoidance ($5^4 \nmid F_{5x}^{(3)} - F_x^{(3)}$)** | **`3/404`** | **`2/3`** | Non-vacuous supercongruence kill |
| **Pure Central Trinomial $\{T_n\}$ (Killed)** | **`2/404`** | **`1/3`** | `3x+11 {1, 7}`, `3x+55 {7, 19}`, `5x+1 {1, 3}` |
| **Pure Odd-Part $\{O_n^{(3)}\}$ (Non-Monotone)** | **`3/404`** | `0/3` | **`3x-1 {5, 7}`**, `3x+11 {1, 7}`, `3x+17 {1, 5}` |
| **Pure Half/Quarter-Franel $\{F_n^{(3)}/2, F_n^{(3)}/4\}$** | **`1/404`** | `0/3` | `3x+17 {1, 5}` (`O_n^{(4)}`: `0/404`) |

### 4.2 Honest Global Barrier `[H]`

Every unconditional kill proved in Continent 292 rules out a structured subclass of Collatz orbits — never the unrestricted conjecture:

1. **Positive-Density $2$-Adic Complement Barrier (`[H]`):** Churchhouse's $4 \mid b(x_t)$ kills an odd-density-$1/3$ set in two lines, but its complement $v_2(b(x_t)) = 1$ has density $2/3$, contains all $x \equiv 3 \pmod 4$, and mixes freely with $4 \mid b(x_t)$ at exact Haar correlation $+1/4$ on `3x+1` (while $b(x_t) \bmod 3, 5, 7$ mixes with zero bias).
2. **Zero-Density Cantor Fractal & Ratio-$2$ Arc Barrier (`[H]`):** Even our new all-time record Benford kill $Z_{17}^{(\mathrm{tri})} \cap Z_{17}^{(13)}$ at $\dim_H = \log_{17}(14) = 0.93147$ has asymptotic density $0$ in $\mathbb{N}$. Moreover, pure even-$r$ tail-block fractals ($Z_p^{(4)}$ for $p \ge 13$) and any missing-digit set preserving a leading-digit arc of ratio $\ge 2$ defeat Benford circle covering outright via unwrapping `{1, 2}` orbits. A generic hypothetical `3x+1` cycle or divergent orbit with normal base-$p$ digits visits every forbidden root digit with density $1 - o(1)$, forcing $p \mid F_{x_t}^{(r)}$ and $p \mid T_{x_t}$ almost everywhere.
3. **Sparse Value-Sequence & Open $v_2(F_n^{(3)})$ Barrier (`[H]`):** Pure value kills for $\{T_n\}$ and $\{F_n^{(r)} / 2^c\}$ exploit exponential gaps $> 2$, which never constrain typical orbits. Meanwhile, full odd-part $\{O_n^{(3)}\}$ exhibits severe non-monotone drops (`32.1×` at $n = 254 \to 255$) and requires an unproved global upper bound on $v_2(F_n^{(3)})$, while the mod-$p^3$ / mod-$p^2$ supercongruence quotients either lock trivially (`p = 3`) or reduce to the same zero-density Lucas Cantor sets (`p >= 5`).

---

## Verification Manifest

All results are reproduced by the standalone 6-stage replay script (`replay.sh`, **`EXIT 0`**, total wall-clock **`4.29s`**, `0` compiler warnings and `0` errors under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, every individual binary and Python script bounded by `ulimit -v 240000` and `timeout 12s`):

1. `p1_binary_partition.c` — Exact $b(n) \bmod 2^{32}, 3, 5, 7$ (`n \le 2{,}000{,}000`), `0` errors on Churchhouse mod-$4$, complete mod-$8$ Thue–Morse (`999,999` odd ints), Rødseth differences (`192` checks), `1,000,000`-transition lag-1 coupling across 4 maps, and Newman $3 \nmid y$ forensic control.
2. `p2_franel_trinomial_atlas.c` — `84,042` Franel + `14,007` Central Trinomial exact DP Lucas checks (`n \le 2{,}000`, `0` errors), $2$-adic checks ($n \le 511$, `0` errors), complete root-digit atlas ($p \le 31$), and `90/90` Even-$r$ Tail-Block checks.
3. `p2_benford_cert_gen.c` — Exact `int64` Bellman–Ford generator producing all `14` Benford circle-covering certificates ($\Delta = \infty$, $X_0 = 100{,}000$).
4. `p2_benford_cert_verify.py` — 100% zero-float pure big-integer auditor (`14/14` PASS, `112,036` sound transitions verified, `49,999` odd starts closed below $100{,}000$).
5. `p3_values_and_supercong.py` — Mahler–de Bruijn asymptotic verification, $\{T_n\}$ / $\{O_n^{(3,4)}\}$ value audit & $\{O_n^{(3)}\}$ non-monotonicity refutation, $v_2(F_n^{(4)}) = s_2(n)$ ($n \le 511$), $F_{(p-1)/2}^{(3)} \equiv 0 \pmod p \iff p \equiv 5, 7 \pmod 8$ (`24/24` primes), Apéry–Franel recurrence (`n \le 2{,}200`), and exact $p^3 / p^2$ Lucas-supercongruence factorization (`0` errors across `p = 3, 5, 7, 11, 13`).
6. `p4_cycle_audit.c` — Exact recovery and full cross-pillar audit of all `404` real primitive `3x ± d` cycles (`5,943` nodes, $\max x = 2{,}277{,}097$) + `3` `5x+1` cycles (`8` nodes).
