# Wave 145B: Stern's Diatomic Sequence (`fusc`) & Calkin–Wilf Dynamics (`Continent 247`) & Prime Constellations and Carmichael/Korselt Rigidity (`Continent 248`)

**Wave:** 145B (Stage-1 Exploration Reports — Candidate Dossier `#90`, Elimination Filter Tests `274–275`, 0 LOC Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md))
**Status:** Independently replay-verified (`p1_extremal_and_bellman.c`, `p2_bounded_fusc_and_runs.c`, `p3_lyapunov_and_orbits.c`, `periodic_opt.py`, `verify_py.py`, `p1_constellation_automata.c`, `p2_carmichael_and_gate0.c`, `p3_exact_verify_and_farey.py`; `0` warnings, `0` errors, under `ulimit -v 240000` and `timeout 12s`).

---

## Part I — Continent 247 (`Test 274`): Stern's Diatomic Sequence (`fusc`), Calkin–Wilf Rational Dynamics, Bounded-`fusc` Exclusion, and $\mathrm{SL}_2(\mathbb{Z})$ Lyapunov Drift

# Wave 145B-A (`Continent 247`, `Test 274`): Stern's Diatomic Sequence (`fusc`) & Calkin–Wilf Rational Dynamics Along Collatz Cycles and Orbits

**Date:** 2026-12-18  
**Epistemic Tags:** `[P]` = proved theorem (elementary or computer-certified with rigorous outward rounding), `[C]` = exact finite computation / empirical measurement, `[R: ...]` = cited external theorem, `[H]` = heuristic / barrier assessment.  
**Verification Suite:** `p1_extremal_and_bellman.c`, `p2_bounded_fusc_and_runs.c`, `p3_lyapunov_and_orbits.c`, `periodic_opt.py`, `verify_py.py`, orchestrated by `replay.sh` (`gcc -O2 -Wall -Wextra -Werror -std=c11`, every stage verified under `ulimit -v 240000` and `timeout 12s`, total wall time `6.60 s`, exit `0`).

---

## Executive Summary

We investigate the Collatz Syracuse map $T(x) = (3x + 1)/2^{v_2(3x+1)}$ (and general $T_{m, d}(x) = (mx + d)/2^{v_2(mx+d)}$) through the orthogonal $\mathrm{SL}_2(\mathbb{Z}_{\ge 0})$ lens of **Stern's diatomic sequence** (`fusc`) $s : \mathbb{Z}_{\ge 0} \to \mathbb{Z}_{\ge 0}$ and the **Calkin–Wilf bijection** $q_{\mathrm{CW}}(n) = s(n)/s(n+1) : \mathbb{N}_+ \xrightarrow{\sim} \mathbb{Q}_{>0}$. Because $s(2n) = s(n)$ identically, `fusc` is **strictly invariant under Collatz halving**: $s(T(x)) = s(3x + 1)$ for every odd $x \ge 1$, and the Collatz Conjecture is literally equivalent to $\forall x \ge 1,\; \exists t \ge 0,\; s(T^t(x)) = 1$.

Our investigation yields **five sharp theorems**, **one critical premise correction**, and **one clean global barrier**:

1. **Exact Calkin–Wilf Finiteness & Correction of the Bounded-`fusc` Slice (`[P]` + `[C]`):**  
   Contrary to naive intuition (where one might guess $s(2^k + 1) = 2$), in reality $s(2^k + 1) = k + 1$ and $s(2^k - 1) = k$. For **every** odd $x \ge 1$ of bit-length $\ell(x) = \lfloor \log_2 x \rfloor + 1$, the exact Euler continuant $s(x) = K(r_0, \dots, r_{2m})$ satisfies the sharp two-sided envelope
   $$\ell(x) \le s(x) \le F_{\ell(x) + 1} \qquad\text{(`Theorem 2.1 [P]`)}.$$
   By the Calkin–Wilf bijection, the odd level set $O_M := \{x \text{ odd} : s(x) = M\}$ is **exact finite** of cardinality $|O_M| = \varphi(M)$, with $|O_{\le M}| = \Phi(M) = \sum_{m=1}^M \varphi(m) \sim \frac{3}{\pi^2} M^2$ and $\max O_{\le M} = 2^M - 1$. Consequently:
   - Bounded-`fusc` exclusion requires **zero** $S$-unit machinery: for every $M \ge 1$ and every odd $d$, **zero divergent orbits** and **only finitely many cycles** can stay inside $s(x_t) \le M$, with every element bounded by $2^M - 1$.
   - Streaming the Calkin–Wilf Euclidean decoder directly into the carry transducer of $3x + 1$, we build the **exact induced functional graph** $T|_{O_{\le 2000}}$ on all $\Phi(2000) = 1{,}216{,}588$ odd integers with $s(x) \le 2000$ (reaching $2^{2000} - 1 \approx 1.15 \times 10^{602}$, **580 orders of magnitude** above Barina's $2^{71}$ threshold) in `0.52 s`: **`3x + 1` has ZERO nontrivial cycles inside $s(x_t) \le 2000$** (only $\{1\}$; longest non-cyclic path inside $O_{\le 2000}$ is `109` steps).
   - **Gate-0 Controls (`[C]`):** Under the exact same functional-graph engine on $O_{\le 250}$, `5x + 1` exhibits $\{1, 3\}$ inside $s \le 2$ (plus both 3-cycles in $s \le 13, 19$), `3x - 1` exhibits the **exact iso-`fusc` 2-cycle** $\{5, 7\}$ ($s(5) = s(7) = 3$) inside $s \le 3$ (plus the 7-cycle in $s \le 19$), and `3x + 5` exhibits all 6 cycles including both 17-cycles inside $s \le 167, 209$.

2. **Exact Extremal Ratio Envelope $\sup / \inf \frac{s(3x+1)}{s(x)}$ & 5.1× Collapse-vs-Expansion Asymmetry (`[P]` + `[C]`):**  
   The ratio $s(T(x))/s(x) = s(3x+1)/s(x)$ is **unbounded above** and decays **exponentially below**, with a **5.1× exponent asymmetry**:
   - **Exact Lower Envelope (`[P]`):** $\liminf_{x \text{ odd}} \frac{\log_2(s(3x+1)/s(x))}{\log_2 x} = -\log_2 \varphi = -0.6942419136\dots$, attained by Jacobsthal numbers $x_m = (4^m - 1)/3$ ($s(x_m) = F_{2m} \to s(T(x_m)) = 1$).
   - **Sharp Upper Envelope (`[P]`):**
     $$\alpha_{\max}(3x + d) := \limsup_{x \text{ odd}} \frac{\log_2(s(3x+d)/s(x))}{\log_2 x} \in \left[\frac{1}{8}\log_2\frac{19 + 6\sqrt{10}}{9 + 4\sqrt{5}},\; 0.140948\right] = [0.13518449,\; 0.14094767].$$
     The lower bound is attained explicitly by the period-8 binary block $\overline{11110000}$ (verified as the unique periodic maximizer over all periods $P \le 16$). The upper bound is proved via a finite monotone-interval Bellman potential on the 3-state carry transducer $\{0,1,2\} \times [0,1]^2$ ($N = 256$, conservative outward rounding), yielding the explicit everywhere-valid inequality $s(3x + 1) \le 66.24 \cdot x^{0.140948} s(x)$ for all odd $x \ge 1$. For Gate-0 `5x + 1`, the corresponding bracket is $[0.16219256,\; 0.17859263]$ (period-10 $\overline{1111100000}$), strictly disjoint above `3x + d`.

3. **Three-Line Elementary Polynomial Bound in $s(x)$ Itself (`[P]` + `[C]`):**  
   Even though $x \in O_M$ can be as large as $2^M - 1$, $s(3x + 1)$ **cannot** grow exponentially in $s(x)$. Using the exact $4 \times 4$ 2-regular matrix representation of $(s(3n), s(3n+1), s(3n+2), s(3n+3))^T$, we prove in three lines that for **every** odd $x \ge 1$ with run-lengths $[r_0, \dots, r_{2m}]$,
   $$s(3x + 1) \le \prod_{i=0}^{2m} (2 r_i + 1) \le 3 \cdot s(x)^{2 \log_2 3} \approx 3 \cdot s(x)^{3.169925} \qquad\text{(`Theorem 1.3 [P]`)}.$$
   The sharp exponent $\beta_{\max}(3x+1) := \limsup_{x \text{ odd}} \frac{\log s(3x+1)}{\log s(x)}$ is lower-bounded by a **distinct** period-11 family $\overline{11111000000}$: $\beta_{\max}(3x+1) \ge \frac{\log(41+\sqrt{1680})}{\log(16+\sqrt{255})} = 1.27182638\dots$, matching our exact census of $U(m) := \max_{s(x)=m} s(3x+1)$ for $m \le 500$ ($U(500) = 2709$, $\log U(500)/\log 500 = 1.27190$).

4. **The Infinite Polylogarithmic-`fusc` Counterpart — Bounded Calkin–Wilf CF-Length $R(x_t) \le r$ (`[P]` + `[R: Evertse 1984]`):**  
   The true infinite sparse slice where `fusc` grows polylogarithmically ($s(x) = O((\log x)^r)$) is bounded binary run count $R(x) = 2m + 1 \le r$ (= exact continued-fraction length of $q_{\mathrm{CW}}(x)$).
   - **Elementary $R(x_t) \le 3$ Exclusion (`[P]`):** We classify all 5 infinite 1-step survivor families inside $R(x) \le 3$ ($2^k-1$, $3\cdot 2^k-1$, $5\cdot 2^k-1$, $2^{k+1}+1$, $2^{k+2}-3$) and prove **every odd $x > 33$ with $R(x) \le 3$ exits $R \le 3$ within $\le 3$ Syracuse steps** (cross-checked on all `34,280` odd $R \le 3$ integers up to 60 bits: `0` exceptions). Thus `3x + 1` has **zero nontrivial cycles and zero divergent orbits** in $R(x_t) \le 3$, whereas Gate-0 controls populate $R = 1$ (`5x+1` $\{1, 3\}$, `3x+11` $\{1, 7\}$) and $R \le 3$ (`3x-1` $\{5, 7\}$, `3x+5` $\{19, 31, 49\}$; `22/404` real primitive cycles).
   - **General Fixed-$r$ Exclusion (`[P]` + `[R: Evertse 1984]`):** Via a high-bit gap-separation argument reducing $2^{S_L} x_L - 3^L x_0 = C_L$ to a $(2r + 3)$-term $S$-unit equation over $S = \{2, 3\}$ with every vanishing subsum controlled, for every fixed $r \ge 1$ and odd $d \neq 0$, $T_{3, d}$ has **zero divergent orbits** and **only finitely many integer cycles** staying in $R(x_t) \le r$.

5. **Exact Calkin–Wilf Acceleration Bridge & Zero-Bias Furstenberg–Lyapunov Drift (`[P]` + `[C]`):**  
   - **Exact Calkin–Wilf Acceleration Law (`[P]`):** For every odd $x \ge 1$, $\lfloor q_{\mathrm{CW}}(x) \rfloor = \lfloor s(x)/s(x+1) \rfloor = v_2(x + 1)$ (verified on all `6,000,000` ensemble states with `0` failures). Hence $q_{\mathrm{CW}}(x) \in [1, 2) \iff a(x) \ge 2$ (contracting step), $q_{\mathrm{CW}}(x) \ge 2 \iff a(x) = 1$ (expanding step), and $\lfloor q_{\mathrm{CW}}(x) \rfloor - 1$ equals the exact run-length of consecutive expanding $a = 1$ steps!
   - **Furstenberg $\mathrm{SL}_2(\mathbb{Z})$ Lyapunov Exponent (`[P]` + `[C]`):** A one-line analytic sandwich gives $\frac{1}{2} \le \lambda_{\mathrm{Stern}}^{(2)} \le \log_2(3/2) = 0.584963$; a $2 \times 10^7$-step Birkhoff average yields $\lambda_{\mathrm{Stern}}^{(2)} = 0.571626 \pm 0.000051$ (base-$e$: $\lambda_{\mathrm{Stern}}^{(e)} = 0.396221 \pm 0.000035$).
   - **Benford Diagnostic & Exact Zero Drift Bias (`[C]`):** On `100,000` starts at $2^{48}$ (`3,000,000` states), naive linear-uniform $[2^{47}, 2^{48})$ exhibits a strong damped period-2 oscillation in $\mathbb{E}[\Delta \log_2 s - \lambda_{\mathrm{Stern}}^{(2)} \Delta \log_2 x]$ (`+0.0416, -0.0606, +0.0712`) caused by the leading-bit Benford phase shift $\log_2 3 \equiv 0.585 \pmod 1$. Under Benford-stationary initialization $2^{\mathrm{Unif}[47, 48)}$, the wave vanishes completely and Syracuse orbits track the exact Furstenberg–Lyapunov drift $\mathbb{E}[\Delta \log_2 s] = -0.237024$ vs. $\lambda_{\mathrm{Stern}}^{(2)} \mathbb{E}[\Delta \log_2 x] = -0.237039$ (**residual $+0.000015 \pm 0.001029$, $z = +0.01$**).

6. **Honest Global Barrier (`[P]` + `[C]` + `[H]`):**  
   Generic Collatz trajectories grow `fusc` exponentially at the full Furstenberg rate $s(x) \asymp x^{0.5716}$ (all `6` canonical glides have mean $\log_2 s / \log_2 x \in [0.5718, 0.5903]$, peaking at $s = 13{,}514{,}373$ on `63728127`, and the `404` real primitive cycles have mean `0.5895`). Because $s(T(x))/s(x)$ can spike as $x^{0.1352}$ in a single step, $s(x_t)$ cannot act as a pointwise Lyapunov function, and both $O_{\le M}$ (finite) and $\{R(x) \le r\}$ (polylogarithmic density $O((\log X)^r)$) have zero density in the Haar-typical bulk where $R(x) \approx \frac{1}{2} \log_2 x$.

---

## 1. Exact $\mathrm{SL}_2(\mathbb{Z})$ Continuant Algebra & Fundamental Identities

Define Stern's diatomic sequence (`fusc`) $s : \mathbb{Z}_{\ge 0} \to \mathbb{Z}_{\ge 0}$ by $s(0) = 0$, $s(1) = 1$, $s(2n) = s(n)$, $s(2n+1) = s(n) + s(n+1)$, and the column vector $v(n) := \binom{s(n)}{s(n+1)}$ with $v(0) = \binom{0}{1}$. Set
$$L := \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}, \qquad R := \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z}_{\ge 0}).$$

**Proposition 1.1 (Exact $\mathrm{SL}_2(\mathbb{Z})$ Matrix, Continuant & Acceleration Identities `[P]`):**
1. **MSB-to-LSB Recursion:** For all $n \ge 0$, $v(2n) = L v(n)$ and $v(2n+1) = R v(n)$. If odd $x \ge 1$ has binary run-lengths $[r_0, r_1, \dots, r_{2m}]$ ($r_i \ge 1$, with $r_0$ trailing `1`s at the LSB and $r_{2m}$ leading `1`s at the MSB), then
   $$v(x) = R^{r_0} L^{r_1} R^{r_2} \cdots L^{r_{2m-1}} R^{r_{2m}} \begin{pmatrix} 0 \\ 1 \end{pmatrix} = \begin{pmatrix} K(r_0, r_1, \dots, r_{2m}) \\ K(r_1, \dots, r_{2m}) \end{pmatrix},$$
   where $K(\cdot)$ is the Euler continuant ($K() = 1$, $K(r_0) = r_0$, $K(r_0, \dots, r_k) = r_k K(r_0, \dots, r_{k-1}) + K(r_0, \dots, r_{k-2})$). In particular, $s(x)$ is invariant under bit reversal of odd $x$.
2. **LSB-to-MSB (Transpose / Dijkstra) Recursion:** Writing $w_0 = \binom{1}{0}$ and reading the binary digits $b_0, b_1, \dots, b_{\ell-1}$ of $n$ from LSB to MSB via $w_{j+1} = L^T w_j = R w_j$ if $b_j = 0$ and $w_{j+1} = R^T w_j = L w_j$ if $b_j = 1$, we have $s(n) = (0, 1)\, w_\ell$ (the second coordinate of $w_\ell$).
3. **Exact Halving Invariance:** For every odd $x \ge 1$, $s(T(x)) = s\bigl((3x+1)/2^{v_2(3x+1)}\bigr) = s(3x+1)$.
4. **Exact Calkin–Wilf Acceleration Law:** For every odd $x \ge 1$, the Calkin–Wilf rational $q_{\mathrm{CW}}(x) := s(x)/s(x+1)$ has exact odd-length simple continued fraction $[r_0; r_1, \dots, r_{2m}]$, so
   $$\left\lfloor q_{\mathrm{CW}}(x) \right\rfloor = r_0(x) = v_2(x + 1).$$
   Consequently:
   - $q_{\mathrm{CW}}(x) \in [1, 2) \iff x \equiv 1 \pmod 4 \iff a(x) \ge 2$ (strictly contracting Syracuse step $T(x) < x$ for $x > 1$);
   - $q_{\mathrm{CW}}(x) \ge 2 \iff x \equiv 3 \pmod 4 \iff a(x) = 1$ (expanding Syracuse step $T(x) > x$);
   - $\lfloor q_{\mathrm{CW}}(x) \rfloor - 1 = v_2(x + 1) - 1$ equals the exact number of consecutive ascending $a = 1$ Syracuse steps starting from $x$;
   - $q_{\mathrm{CW}}(x) \in \mathbb{Z}_{>0} \iff x = 2^k - 1$ (pure Mersenne ascending tower).

*Verification (`[C]`):* Every identity in Proposition 1.1 is verified with `0` failures across all integers $n < 2^{20}$ in `p1_extremal_and_bellman.c`, independently on all odd $x < 50{,}000$ in `verify_py.py`, and $\lfloor q_{\mathrm{CW}}(x) \rfloor = v_2(x+1)$ is verified across all `6,000,000` ensemble states in `p3_lyapunov_and_orbits.c`.

---

## 2. Pillar 1 — Exact Extremal Ratio Envelope of $s(3x+1)/s(x)$ and Polynomial $s(x)$-Bound

### 2.1 Exact Lower and Upper Exponents in $x$ (`[P]` + `[C]`)

Define the extremal scaling exponents for any odd multiplier $m \ge 3$ and odd $d \neq 0$:
$$\alpha_{\min}(mx+d) := \liminf_{x \to \infty,\; x \text{ odd}} \frac{\log_2(s(mx+d)/s(x))}{\log_2 x}, \qquad \alpha_{\max}(mx+d) := \limsup_{x \to \infty,\; x \text{ odd}} \frac{\log_2(s(mx+d)/s(x))}{\log_2 x}.$$

**Theorem 1.1 (Exact Jacobsthal Lower Envelope `[P]`):**  
For $3x + 1$,
$$\alpha_{\min}(3x + 1) = -\log_2 \varphi = -0.6942419136\dots$$
*Proof:* For every odd $x \ge 1$ of bit-length $\ell$, $s(x) \le F_{\ell+1} \asymp \varphi^\ell$ and $s(3x+1) \ge 1$, giving $\alpha_{\min}(3x+1) \ge -\log_2 \varphi$. Equality is attained along the Jacobsthal numbers $x_m = (4^m - 1)/3 = (10)_2^{m-1}1_2$, where $s(x_m) = F_{2m}$ and $3x_m + 1 = 4^m \implies s(3x_m + 1) = 1$, so $\log_2(s(3x_m+1)/s(x_m))/\log_2 x_m \to -\log_2 \varphi$. (Verified at $m = 60$, 119 bits: `-0.69373001` vs `-0.69424191`.) $\square$

**Theorem 1.2 (Sharp Upper Envelope Bracket for $3x + d$ and Gate-0 $5x + 1$ `[P]`):**  
For every odd $d \neq 0$,
$$0.1351844870\dots = \frac{1}{8}\log_2\left(\frac{19 + 6\sqrt{10}}{9 + 4\sqrt{5}}\right) \;\le\; \alpha_{\max}(3x + d) \;\le\; 0.14094767.$$
Moreover, for every odd $x \ge 1$, the explicit everywhere-valid inequality holds:
$$\frac{s(3x + 1)}{s(x)} \;\le\; 66.24 \cdot x^{0.140948}.$$
For Gate-0 `5x + 1`, the corresponding rigorously proved bracket is strictly higher and disjoint:
$$0.1621925554\dots = \frac{1}{10}\log_2\left(\frac{83 + \sqrt{6885}}{27 + \sqrt{725}}\right) \;\le\; \alpha_{\max}(5x + 1) \;\le\; 0.17859263.$$

*Proof Sketch:*
1. **Explicit Periodic Lower Bounds (`[P]`):** For any periodic binary block $B_{a, b} = 1^a 0^b$ ($a \ge 3, b \ge 3$) of period $P = a + b$, the period transfer matrix of $x$ is $M_x(a, b) = L^b R^a$ with $\operatorname{tr}(M_x) = ab + 2$. Under multiplication by $3$, carrying `2x + x` converts $1^a 0^b$ identically into the 6-run block $1\,0\,1^{a-2}\,0\,1\,0^{b-2}$ with transfer matrix $M_{3x}(a, b) = R L R^{a-2} L R L^{b-2}$ and exact trace $\operatorname{tr}(M_{3x}) = 4ab - 4a - 4b + 6$. Maximizing $\frac{1}{a+b}\log_2(\lambda_{3x}/\lambda_x)$ over $a, b \ge 1$ uniquely selects $a = b = 4$ ($B_{4,4} = \texttt{11110000}$, $P = 8$): $\operatorname{tr}_x = 18 \implies \lambda_x = 9 + 4\sqrt{5} = \varphi^6$, $\operatorname{tr}_{3x} = 38 \implies \lambda_{3x} = 19 + 6\sqrt{10}$, giving $\alpha_* = \frac{1}{8}\log_2\frac{19+6\sqrt{10}}{9+4\sqrt{5}} = 0.1351844870\dots$. Exhaustive search over all periodic binary strings of period $P \le 16$ (`periodic_opt.py`) confirms `11110000` (and its square at $P = 16$) is the unique global periodic maximizer for $3x$, and `1111100000` ($P = 10$, $\operatorname{tr}_x = 27$, $\operatorname{tr}_{5x} = 83$) is the unique global periodic maximizer over $P \le 14$ for $5x$. Evaluating the finite odd realization $x_k = (\texttt{11110000})^k \texttt{1111}_2$ at $k = 50$ (404 bits) yields $\log_2(s(3x_{50}+1)/s(x_{50}))/\log_2 x_{50} = 0.13585175$.
2. **Rigorous Monotone-Interval Bellman Upper Bound (`[P]`):** Reading bits LSB-to-MSB via Proposition 1.1(2), the normalized coordinates $u = a/(a+b) \in [0, 1]$ (for $x$) and $\tilde{u} = \tilde{a}/(\tilde{a}+\tilde{b}) \in [0, 1]$ (for $3x+1$) evolve deterministically on the compact space $\{0, 1, 2\} \times [0, 1]^2$ under carry $c' = \lfloor(3b+c)/2\rfloor$, $b_{\text{out}} = (3b+c) \bmod 2$, $u' = f_b(u)$, $\tilde{u}' = f_{b_{\text{out}}}(\tilde{u})$, with exact $\ell_1$-norm step gain
   $$\Delta(c, u, \tilde{u}; b) = \log_2\frac{g_{b_{\text{out}}}(\tilde{u})}{g_b(u)}, \qquad f_0(u) = \frac{1}{2-u},\; f_1(u) = \frac{u}{1+u},\; g_0(u) = 2-u,\; g_1(u) = 1+u.$$
   Because $f_0, f_1, g_0, g_1$ are all strictly monotone on $[0, 1]$, partitioning $[0, 1]^2$ into $N \times N$ uniform intervals $I_i \times I_j$ yields exact conservative outer enclosures of both the image cells and step weights (widened outward by $10^{-11}$ against IEEE-754 rounding). Any bounded potential $\Phi(c, i, j)$ certifies $\alpha_{\max} \le \max_{c, i, j, b, (i', j') \in \mathrm{img}} \bigl(w_{\max}(c, i, j; b) + \Phi(c', i', j') - \Phi(c, i, j)\bigr)$, and combining $s(x) \ge \frac{1}{2}\|w_L\|_1$ (at the MSB bit `1`) with the 2-bit final carry flush $s(3x+1) \le 4\|\tilde{w}_L\|_1$ yields $s(3x+1)/s(x) \le 2^{3 + \operatorname{span}(\Phi) + \alpha_{\text{upper}}} x^{\alpha_{\text{upper}}}$. Damped relative value iteration (`p1_extremal_and_bellman.c`) converges to tight certificates:

| Map | Grid $N$ | Proved $\alpha_{\text{upper}}$ | `min_slack` | $\operatorname{span}(\Phi)$ | Explicit Universal Constant $C$ |
|---|---:|---:|---:|---:|---:|
| `3x + d` | `64` | `0.1699250015` | `0.1699250014` | `3.4199` | `96.32` |
| `3x + d` | `128` | `0.1454404705` | `0.1454404705` | `2.9281` | `67.35` |
| **`3x + d`** | **`256`** | **`0.1409476634`** | **`0.1409476633`** | **`2.9086`** | **`66.24`** |
| `5x + 1` | `128` | `0.1785926241` | `0.1785926241` | `3.0502` | — |

Exhaustive dyadic scans over all $8{,}388{,}608$ odd integers $x < 2^{24}$ (`p1_extremal_and_bellman.c`) confirm the power-law growth of the record holders directly:

| Dyadic $k$ | $\max s(3x+1)/s(x)$ | $x_{\max}(3x+1)$ | $\frac{\log_2 \max}{\log_2 x}$ | $\max s(3x-1)/s(x)$ | $\max s(5x+1)/s(x)$ | $\min s(3x+1)/s(x)$ | $x_{\min}(3x+1)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `2` | `1.666667` | `7` | `0.26251` | `1.000000` | `1.666667` | `3.333e-01` | `5` |
| `6` | `1.933333` | `119` | `0.13794` | `2.384615` | `3.571429` | `4.762e-02` | `85` |
| `14` | `4.476341` | `29123` | `0.14581` | `5.051502` | `10.206667` | `1.013e-03` | `21845` |
| `18` | `7.348531` | `493447` | `0.15215` | `6.644876` | `15.423208` | `1.478e-04` | `349525` |
| `21` | `9.166021` | `3940103` | `0.14588` | `9.476982` | `23.196771` | `1.047e-04` | `3495253` |
| `22` | `9.818141` | `8134407` | `0.14356` | `10.690026` | `25.920986` | `2.157e-05` | `5592405` |
| **`23`** | **`10.741451`** | **`14803395`** | **`0.14380`** | **`11.527669`** | **`28.886833`** | **`3.999e-05`** | **`13981013`** |

Notice the `5.1×` asymmetry between $-\alpha_{\min} = 0.69424$ and $\alpha_{\max} \in [0.13518, 0.14095]$: multiplying a Jacobsthal alternating string `101010...` by `3` triggers a global carry collapse into a power of `2` ($F_{2m} \to 1$), whereas in the expanding direction `3x = 2x + x` has bounded local carry depth and can at best split each `1^4 0^4` block into `11010010` ($\operatorname{tr}: 18 \to 38$). $\square$

### 2.2 Three-Line Elementary Polynomial Bound in $s(x)$ Itself (`[P]` + `[C]`)

Because $x \in O_M$ can be as large as $2^M - 1$, Theorem 1.2 alone would allow $s(3x+1)$ to grow exponentially in $s(x)$. In fact, $s(3x+1)$ is **polynomially bounded** in $s(x)$ uniformly over all odd $x \ge 1$.

**Theorem 1.3 (Exact $4 \times 4$ 2-Regular Representation & Polynomial $s(x)$-Bound `[P]`):**  
Let $w(n) := (s(3n), s(3n+1), s(3n+2), s(3n+3))^T$. Then $w(0) = (0, 1, 1, 2)^T$ and for every $k \ge 0$, $w(2k) = A_0 w(k)$ and $w(2k+1) = A_1 w(k)$, where
$$A_0 = \begin{pmatrix} 1 & 0 & 0 & 0 \\ 1 & 1 & 0 & 0 \\ 0 & 1 & 0 & 0 \\ 0 & 1 & 1 & 0 \end{pmatrix}, \qquad A_1 = \begin{pmatrix} 0 & 1 & 1 & 0 \\ 0 & 0 & 1 & 0 \\ 0 & 0 & 1 & 1 \\ 0 & 0 & 0 & 1 \end{pmatrix}.$$
Consequently, for **every** odd $x \ge 1$ with binary run-lengths $[r_0, r_1, \dots, r_{2m}]$,
$$s(3x + 1) \;\le\; \prod_{i=0}^{2m} (2 r_i + 1) \;\le\; 3 \cdot s(x)^{2 \log_2 3} \approx 3 \cdot s(x)^{3.169925}.$$
Furthermore, the sharp exponent $\beta_{\max}(3x+1) := \limsup_{x \text{ odd}} \frac{\log s(3x+1)}{\log s(x)}$ satisfies
$$\beta_{\max}(3x + 1) \;\ge\; \frac{\log(41 + \sqrt{1680})}{\log(16 + \sqrt{255})} = 1.27182638\dots,$$
attained by the period-11 binary family $\overline{11111000000}$ ($a=5, b=6$, verified as the unique periodic $\beta$-maximizer over $P \le 14$, distinct from the $\alpha$-maximizer $\overline{11110000}$).

*Complete Proof (`[P]`):*
1. Direct substitution of $s(2n) = s(n)$ and $s(2n+1) = s(n) + s(n+1)$ gives $w(2k) = A_0 w(k)$ and $w(2k+1) = A_1 w(k)$. For every $a \ge 2$, direct matrix powering yields $A_0^a w = (w_0,\; a w_0 + w_1,\; (a-1)w_0 + w_1,\; (2a-3)w_0 + 2w_1)^T$ and symmetrically $A_1^b w = ((2b-3)w_3 + 2w_2,\; (b-1)w_3 + w_2,\; b w_3 + w_2,\; w_3)^T$.
2. Induct across the binary runs of $x$ from MSB to LSB: after a `1`-run, maintain the invariant $(w_3 \le p,\; w_2 \le p,\; w_1 \le p,\; w_0 \le 2p)$; after a `0`-run, maintain the dual invariant $(w_0 \le q,\; w_1 \le q,\; w_2 \le q,\; w_3 \le 2q)$. After the leading `1`-run $r_{2m} \ge 1$ on $w(0) = (0, 1, 1, 2)^T$, $w = (2, 1, 3, 2)^T$ ($r_{2m}=1$) or $(4r_{2m}-4, 2r_{2m}-1, 2r_{2m}+1, 2)^T$ ($r_{2m} \ge 2$), satisfying the `1`-run invariant with $p_0 = 2 r_{2m} + 1$. Applying $A_0^a$ ($a \ge 1$) to $(w_3, w_2, w_1 \le p,\; w_0 \le 2p)$ gives $w_0' \le 2p$, $w_1' \le (2a+1)p$, $w_2' \le (2a-1)p$, $w_3' \le (4a-4)p \le 2(2a+1)p$ (and for $a=1$: $w_1' \le 3p, w_2' \le p, w_3' \le 2p$), establishing the `0`-run invariant with $q' = (2a+1)p$. By symmetry, $A_1^b$ multiplies the bound by $(2b+1)$. Hence $s(3x+1) = w_1 \le \prod_{i=0}^{2m} (2 r_i + 1)$.
3. Iterating the two-step continuant inequality $K(r_0, \dots, r_k) \ge (r_k r_{k-1} + 1) K(r_0, \dots, r_{k-2})$ gives $s(x) \ge r_0 \prod_{j=1}^m (r_{2j} r_{2j-1} + 1)$. For all integers $a, b \ge 1$, $(2a+1)(2b+1) \le (ab + 1)^{2 \log_2 3}$ (equality at $a = b = 1$; for $a = 1, b \ge 2$: $(b+1)^3 \ge 3(2b+1)$; for $a, b \ge 2$: $a^3 \ge 2a+1$), and $2r_0 + 1 \le 3 r_0^{2\log_2 3}$. Multiplying yields $s(3x+1) \le 3 \cdot s(x)^{2 \log_2 3}$. $\square$

*Exact $U(m) := \max_{s(x)=m} s(3x+1)$ and $L(m) := \min_{s(x)=m} s(3x+1)$ Census (`p2_bounded_fusc_and_runs.c` `[C]`):*  
Verified with `0` violations of $s(3x+1) \le 3 \cdot s(x)^{2 \log_2 3}$ across all `8,388,608` odd $x < 2^{24}$. Selected exact level-set extrema across all $\Phi(500) = 76{,}116$ odd integers with $s(x) \le 500$:

| $m$ | $|O_m| = \varphi(m)$ | $L(m) = \min_{s=m} s(3x+1)$ | $U(m) = \max_{s=m} s(3x+1)$ | $U(m)/m$ | $\log U(m)/\log m$ |
|---:|---:|---:|---:|---:|---:|
| `1` | `1` | `1` | `1` | `1.000` | `0.00000` |
| `2` | `1` | `3` | `3` | `1.500` | `1.58496` |
| `3` | `2` | `1` | `5` | `1.667` | `1.46497` |
| `5` | `4` | `3` | `9` | `1.800` | `1.36521` |
| `10` | `4` | `11` | `19` | `1.900` | `1.27875` |
| `50` | `20` | `7` | `133` | `2.660` | `1.25008` |
| `100` | `40` | `27` | `341` | `3.410` | `1.26638` |
| `200` | `80` | `67` | `937` | `4.685` | `1.29148` |
| `300` | `80` | `59` | `1589` | `5.297` | `1.29228` |
| `500` | `200` | `9` | `2709` | `5.418` | `1.27190` |

(Note: for $1 \le m \le 12$, $U(m) = 2m - 1$ attained at $x = 2^m - 1$; by $m = 20$, $U(20) = 43 > 39$, marking the exact phase transition where multi-run block-splitting overtakes the single-run Mersenne family! Over $10 \le m \le 500$, $\log U(m)/\log m$ peaks at `1.314404` at $m = 83$, settling toward the period-11 asymptote `1.271826`.)

---

## 3. Pillar 2 — Complete Bounded-`fusc` ($s(x_t) \le M$) and Bounded-Run-Count ($R(x_t) \le r$) Exclusions

### 3.1 Exact Calkin–Wilf Finiteness & Elementary Bounded-`fusc` Exclusion (`[P]` + `[C]`)

**Theorem 2.1 (Exact Odd-`fusc` Census, Bit-Length Floor & Finiteness `[P]`):**  
For every odd $x \ge 1$ of bit-length $\ell(x) = \lfloor \log_2 x \rfloor + 1$:
1. $\ell(x) \le s(x) \le F_{\ell(x) + 1}$. Equality $s(x) = \ell(x)$ holds if and only if $x = 2^{\ell} - 1$ ($\ell \ge 1$) or $x = 2^{\ell - 1} + 1$ ($\ell \ge 3$).
2. The level set $O_M := \{x \text{ odd} : s(x) = M\}$ is in exact bijection with $\{1 \le q \le M : \gcd(q, M) = 1\}$ via $x \mapsto s(x + 1)$. Hence
   $$|O_M| = \varphi(M), \qquad |O_{\le M}| = \Phi(M) := \sum_{m=1}^M \varphi(m) = \frac{3}{\pi^2} M^2 + O(M \log M), \qquad \max O_{\le M} = 2^M - 1.$$
3. **Unconditional Bounded-`fusc` Exclusion (`[P]`):** For **every** fixed $M \ge 1$ and **every** odd $d \neq 0$, $T_{3, d}$ has **zero divergent orbits** and **only finitely many integer cycles** contained in $s(x_t) \le M$, with every cycle state bounded by $2^M - 1$. In particular, combining with Barina's verification $x \le 2^{71}$ (`[R: Barina 2025]`), every nontrivial cycle of `3x + 1` must satisfy $\min_t s(x_t) \ge 72$ (no $S$-unit theorem required!).

*Proof:* For any positive integers $r_0, \dots, r_k \ge 1$, induction on $k$ proves $K(r_0, \dots, r_k) \ge \sum_{i=0}^k r_i$: base $K(r_0) = r_0$, $K(r_0, r_1) = r_0 r_1 + 1 \ge r_0 + r_1$; inductive step $K_k = K_{k-1} + (r_k - 1)K_{k-1} + K_{k-2} \ge \sum_{i=0}^{k-1} r_i + (r_k - 1) + 1 = \sum_{i=0}^k r_i$. Since $\ell(x) = \sum_{i=0}^{2m} r_i$, $\ell(x) \le s(x) \implies x \le 2^{s(x)} - 1$. For the bijection, $q_{\mathrm{CW}} : \mathbb{N}_+ \xrightarrow{\sim} \mathbb{Q}_{>0}$ maps odd $x$ bijectively onto $\mathbb{Q}_{\ge 1}$ (as $q_{\mathrm{CW}}(2k+1) = 1 + q_{\mathrm{CW}}(k) \ge 1$ and $q_{\mathrm{CW}}(2k) < 1$ for $k \ge 1$), so odd $x$ with $s(x) = M$ correspond bijectively to reduced fractions $M/q \ge 1$. $\square$

**Exact Small-$M$ Classification (`[P]`):**
- $O_1 = \{1\}$; $O_2 = \{3\}$; $O_3 = \{5, 7\}$; $O_4 = \{9, 15\}$; $O_5 = \{11, 13, 17, 31\}$; $O_6 = \{33, 63\}$.
- Inside $O_{\le 2} = \{1, 3\}$: `3x + 1` maps $3 \to 5 \notin O_{\le 2}$ (only $\{1\}$), whereas Gate-0 `5x + 1` closes the 2-cycle $\{1, 3\}$.
- Inside $O_{\le 3} = \{1, 3, 5, 7\}$: `3x + 1` maps $3 \to 5 \to 1$ and $7 \to 11 \notin O_{\le 3}$ (only $\{1\}$), whereas Gate-0 `3x - 1` closes the **exact iso-`fusc` 2-cycle** $\{5, 7\}$ ($s(5) = s(7) = 3$).

### 3.2 Exact Functional-Graph Exclusion up to $M = 2000$ ($x \le 2^{2000} - 1 \approx 1.15 \times 10^{602}$) (`[P]` + `[C]`)

Because the Euclidean algorithm on $(m, q)$ streams the bits of $x \in O_{\le M}$ directly from LSB to MSB, we feed that bit stream directly into the carry transducer of $mx + d$ (`p2_bounded_fusc_and_runs.c`), divide out trailing zeros on the fly, and evaluate $(s(T(x)), s(T(x)+1))$ in exact `__uint128_t` scalar arithmetic (self-tested against direct `uint64_t` arithmetic on all `278` elements of $O_{\le 30}$ across all 4 maps with `0` discrepancies, and independently cross-verified in Python on $O_{\le 35}$).

**Theorem 2.2 (Exact Functional-Graph Certification up to $s(x_t) \le 2000$ `[P]` + `[C]`):**  
The exact induced functional subgraph $T|_{O_{\le 2000}}$ on all $\Phi(2000) = 1{,}216{,}588$ odd integers with $s(x) \le 2000$ (spanning integers up to $2^{2000} - 1 \approx 1.15 \times 10^{602}$) has **zero nontrivial cycles** of `3x + 1`:

| Map | Cap $M$ | $|O_{\le M}| = \Phi(M)$ | $\max O_{\le M}$ | 1-Step Survivors | Longest Non-Cyclic Path in $O_{\le M}$ | Exact Cycles Found Inside $O_{\le M}$ |
|---|---:|---:|---:|---:|---:|---|
| **`3x + 1`** | **`2000`** | **`1,216,588`** | **$2^{2000} - 1$** | **`406,380` (`33.40%`)** | **`109` steps (`s=289, q=201`)** | **`{1}` ONLY (ZERO nontrivial cycles!)** |
| `3x - 1` | `250` | `19,024` | $2^{250} - 1$ | `8,124` (`42.70%`) | `31` steps | `{1}`, **`{5, 7}` (`s=3`)**, 7-cycle `{17..91}` (`s in [5, 19]`) |
| `5x + 1` | `250` | `19,024` | $2^{250} - 1$ | `5,373` (`28.24%`) | `32` steps | **`{1, 3}` (`s in [1, 2]`)**, `{17, 43, 27}` (`[5, 13]`), `{13, 33, 83}` (`[5, 19]`) |
| `3x + 5` | `250` | `19,024` | $2^{250} - 1$ | `8,635` (`45.39%`) | `38` steps | `{1}`, `{5}`, `{19, 31, 49}` (`[5, 9]`), `{23, 29, 37}` (`[7, 11]`), two 17-cycles (`[25, 209]`, `[33, 167]`) |

### 3.3 The Infinite Polylogarithmic-`fusc` Slice: Bounded Calkin–Wilf CF-Length $R(x_t) \le r$ (`[P]` + `[R: Evertse 1984]`)

Let $R(x) := 2m + 1$ denote the number of binary runs of odd $x \ge 1$ (= exact length of the odd continued fraction of $q_{\mathrm{CW}}(x)$). Unlike $O_{\le M}$, the set $\{x \text{ odd} : R(x) \le r\}$ is **infinite** for every $r \ge 1$, corresponding to polylogarithmic `fusc` $s(x) = O((\log x)^r)$.

**Theorem 2.3 (Complete Elementary $R(x_t) \le 3$ Exclusion `[P]`):**  
Under `3x + 1`, **zero nontrivial cycles** and **zero divergent orbits** stay inside $R(x_t) \le 3$. Specifically, **every odd integer $x > 33$ with $R(x) \le 3$ exits $R \le 3$ within at most $3$ Syracuse steps**, while all odd $x \le 33$ with $R(x) \le 3$ either reach $1$ inside $R \le 3$ (the component $33 \to 25 \to 19 \to 29 \to 11 \to 17 \to 13 \to 5 \to 1$, plus $9 \to 7 \to 11$, $3 \to 5$) or exit ($15, 31$).

*Proof:* Every odd $x$ with $R(x) \le 3$ is either $(k) = 2^k - 1$ ($R=1$) or $(r_2, r_1, r_0) = (2^{r_2} - 1) 2^{r_1 + r_0} + (2^{r_0} - 1)$ ($R=3$, MSB-first). Computing $T(x)$ explicitly by cases on $(r_2, r_1, r_0)$ shows that for $x > 33$, **exactly five** infinite parametric families satisfy $R(T(x)) \le 3$:
1. $(k) = 2^k - 1$ ($k \ge 6$): $\xrightarrow{a=1} (1, 1, k-1) \xrightarrow{a=1} (1, 3, k-2) \xrightarrow{a=1} (1, 1, 0, 1, 0, 1^{k-3})$ ($R = 5$, exits at Step 3);
2. $(1, 1, k) = 3 \cdot 2^k - 1$ ($k \ge 4$): $\xrightarrow{a=1} (1, 3, k-1) \xrightarrow{a=1}$ $R = 5$ (exits at Step 2);
3. $(1, 2, k) = 5 \cdot 2^k - 1$ ($k \ge 3$): $\xrightarrow{a=1} (3, 1, k-1) \xrightarrow{a=1}$ $R = 5$ (exits at Step 2);
4. $(1, k, 1) = 2^{k+1} + 1$ ($k \ge 5$): $\xrightarrow{a=2} (2, k-2, 1) \xrightarrow{a=2} (1, 0, 0, 1, 0^{k-5}, 1)$ ($R = 5$, exits at Step 2);
5. $(k, 1, 1) = 2^{k+2} - 3$ ($k \ge 4$): $\xrightarrow{a=3} (1, 1, k-1)$, reducing to Family 2 (exits at Step 3; for $k = 4$: $61 \to 23 \to 35 \to 53$, $R(53) = 5$).

Every other $(r_2, r_1, r_0)$ with $x > 33$ has $R(T(x)) \ge 5$ at Step 1 (as verified exhaustively over all `34,280` odd $R(x) \le 3$ integers up to 60 bits in `verify_py.py` and all odd $x < 2^{24}$ in `p2_bounded_fusc_and_runs.c`: `0` survivors past Step 3 for $x > 33$). **Gate-0 Contrast:** `5x + 1` has $\{1, 3\}$ and `3x + 11` has $\{1, 7\}$ inside **$R = 1$**; `3x - 1` has $\{5, 7\}$ and `3x + 5` has $\{19, 31, 49\}$ inside **$R \le 3$** (overall `22 / 404` real primitive cycles of `3x ± d` sit inside $R \le 3$). $\square$

**Theorem 2.4 (General Fixed-$r$ Bounded-Run-Count Exclusion `[P]` + `[R: Evertse 1984]`):**  
For **every** fixed $r \ge 1$ and **every** odd $d \neq 0$, the map $T_{3, d}$ has **zero divergent orbits** and **only finitely many integer cycles** contained in $\{x \text{ odd} : R(x) \le r\}$.

*Proof:* Every odd $x$ with $R(x) \le r$ has non-adjacent signed-binary (NAF) weight $w_2^{\pm}(x) \le W := r + 1$: $x = \sum_{i=1}^k \sigma_i 2^{e_i}$ with $k \le W$, $\sigma_i \in \{\pm 1\}$, and $e_1 > e_2 > \dots > e_k = 0$.
1. **Uniform Evertse Bound on $L$ (`[R: Evertse 1984]`):** Consider the $(2W + 1)$-term $S$-unit equation over $S = \{2, 3\}$:
   $$3^L \sum_{i=1}^{p} \sigma_i 2^{a_i} - \sum_{j=1}^{q} \tau_j 2^{b_j} = \varepsilon \in \{-1, 0, +1\}, \qquad 1 \le p, q \le W,$$
   with distinct $a_1 > \dots > a_p = 0$ and distinct $b_1 > \dots > b_q \ge 0$. Any minimal vanishing subsum containing a $3^L$-term cannot consist solely of $3^L$-terms (since the $a_i$ are distinct NAF exponents, so their sum is nonzero) and cannot be a 2-term cancellation $3^L 2^{a_i} = \pm 2^{b_j}$ or $\pm 1$ (since $L \ge 1$ and $\gcd(3, 2) = 1$). Hence every minimal vanishing subsum containing a $3^L$-term is a non-degenerate $S$-unit equation of length $\in [3, 2W+1]$ over $S = \{2, 3\}$ whose projective tuple includes a term with $3$-adic valuation $L$. By Evertse's 1984 finiteness theorem for non-degenerate $S$-unit equations, there exists a uniform constant $L_* = L_*(W)$ such that **no** such equation admits a solution for any $L > L_*$.
2. **High-Bit Gap Separation:** Fix $L := L_*(W) + 1$, set $g_0 := \lceil L \log_2 3 \rceil + 10$, and set $X_0 := 16 |d| L \cdot 3^L \cdot 2^{W g_0 + 1}$. Suppose an $L$-step trajectory $(x_0, \dots, x_L)$ stays in $R(x_t) \le r$ with $\min_{0 \le j < L} x_j > X_0$. Since $x_0 > X_0 > 2^{W g_0 + 1}$, walking down from $e_1$ finds a first index $p \le k$ with $e_p - e_{p+1} > g_0$ (with $e_{k+1} := -\infty$). Write $x_0 = A \cdot 2^{e_p} + B$, where $w_2^{\pm}(A) \le W$, $1 \le A < 2^{W g_0 + 1}$, $x_0 < 2^{e_p + W g_0 + 1}$, and $|B| < 2^{e_p - g_0 + 1}$. From $2^{S_L} x_L = 3^L x_0 + C_L$ and $2^{S_L} x_L / (3^L x_0) = \prod_{j=0}^{L-1} (1 + d/(3x_j))$, the assumption $\min_{j<L} x_j > X_0$ forces $|C_L| \le \frac{2|d|L}{X_0} 3^L x_0 < \frac{1}{8} 2^{e_p}$, while $3^L |B| < \frac{1}{16} 2^{e_p}$. Thus $|3^L B + C_L| < \frac{1}{4} 2^{e_p}$, so the bits of $2^{S_L} x_L$ at positions $\ge e_p$ equal $Y_{\text{high}} = 3^L A + \varepsilon$ with $\varepsilon \in \{-1, 0, +1\}$ and $w_2^{\pm}(Y_{\text{high}}) \le W$ — contradicting $L > L_*(W)$!
3. Therefore, **no** trajectory in $R \le r$ can stay above $X_0$ for $L$ consecutive steps (ruling out all divergent orbits), and every cycle in $R \le r$ must have $\min_t x_t \le X_0$ (leaving at most $(X_0 + 1)/2$ possible cycles). $\square$

---

## 4. Pillar 3 — $\mathrm{SL}_2(\mathbb{Z})$ Furstenberg–Lyapunov Drift, Benford Phase & Real-Orbit Anatomy

### 4.1 Exact Furstenberg $\mathrm{SL}_2(\mathbb{Z})$ Lyapunov Exponent $\lambda_{\mathrm{Stern}}$ (`[P]` + `[C]`)

For uniform random $k$-bit odd integers, $v(x)$ is an i.i.d. product of $k$ matrices uniform in $\{L, R\}$. On the invariant projective measure $\mu_{\mathrm{inv}}$ of $u \mapsto f_0(u) = 1/(2-u)$ (w.p. $1/2$) and $u \mapsto f_1(u) = u/(1+u)$ (w.p. $1/2$) on $[0, 1]$,
$$\lambda_{\mathrm{Stern}}^{(2)} = \frac{1}{2} \int_0^1 \log_2\bigl((1 + u)(2 - u)\bigr)\, d\mu_{\mathrm{inv}}(u).$$
**One-Line Analytic Sandwich (`[P]`):** Since $(1+u)(2-u) = 2 + u(1-u) \in [2, 9/4]$ identically on $[0, 1]$,
$$\frac{1}{2} \;\le\; \lambda_{\mathrm{Stern}}^{(2)} \;\le\; \frac{1}{2}\log_2\left(\frac{9}{4}\right) = \log_2\left(\frac{3}{2}\right) = 0.5849625\dots$$
(equivalently, $0.346574 \le \lambda_{\mathrm{Stern}}^{(e)} \le 0.405465$ in natural log). Exact full dyadic averages (`p3_lyapunov_and_orbits.c`) converge cleanly from above via the $O(1/k)$ boundary term (`k=12`: `0.583171`, `k=16`: `0.580143`, `k=20`: `0.578372`, `k=22`: `0.577737`), and a `20,000,000`-step Birkhoff ergodic average (`200` blocks of `100,000`) pins
$$\lambda_{\mathrm{Stern}}^{(2)} = 0.571626 \pm 0.000051 \qquad (\lambda_{\mathrm{Stern}}^{(e)} = 0.396221 \pm 0.000035),$$
giving the Haar-predicted per-step `fusc` drift $\lambda_{\mathrm{Stern}}^{(2)} \cdot \log_2(3/4) = \mathbf{-0.237246}$ bits/step.

### 4.2 $2^{48}$ Ensembles (`3,000,000` States Each): Benford Phase Wave vs. Exact Zero Residual Bias (`[C]`)

We ran `100,000` uncorrelated odd starts for `30` Syracuse steps (`3,000,000` states) under both (a) linear-uniform $x_0 \in [2^{47}, 2^{48})$ and (b) Benford-stationary $x_0 \sim 2^{\mathrm{Unif}[47, 48)}$:

| Step $t$ | Linear-Uniform $\mathbb{E}[\Delta\log_2 s - \lambda\Delta\log_2 x]$ | Benford-Stationary $\mathbb{E}[\Delta\log_2 s - \lambda\Delta\log_2 x]$ | Benford $\mathbb{E}[\log_2 s / \log_2 x]$ | Benford $\mathbb{E}[\log_2 q_{\mathrm{CW}}]$ | Benford $\mathbb{E}[R / \ell]$ |
|---:|---:|---:|---:|---:|---:|
| `0` | **`+0.04157`** | `-0.00308` | `0.574897` | `1.146556` | `0.511803` |
| `1` | **`-0.06056`** | `-0.00687` | `0.574838` | `1.143331` | `0.511894` |
| `2` | **`+0.07121`** | `+0.00475` | `0.574765` | `1.142873` | `0.511763` |
| `5` | `+0.01658` | `-0.00128` | `0.574981` | `1.139767` | `0.512459` |
| `10` | `-0.00866` | `-0.00232` | `0.575216` | `1.143804` | `0.513005` |
| `20` | `-0.02609` | `-0.00315` | `0.575597` | `1.142989` | `0.514594` |
| `29` | `+0.02728` | `+0.00405` | `0.576141` | `1.141273` | `0.516489` |
| **3M Agg.** | **`+0.001641 ± 0.001030` ($z=+1.59$)** | **`+0.000015 ± 0.001029` ($z=+0.01$)** | — | — | — |

**Key Diagnostic:** Linear-uniform initialization on $[2^{47}, 2^{48})$ creates a sharp damped period-2 leading-bit wave (`+0.042, -0.061, +0.071`) because multiplying by $3$ rotates $\{\log_2 x\}$ by $\log_2 3 \equiv 0.585 \pmod 1 \approx 1/2$, alternating the MSB pair between `10...` and `11...`. Under Benford-stationary initialization, the artifact disappears completely: $\mathbb{E}[\Delta \log_2 x] = -0.414675$, $\mathbb{E}[\Delta \log_2 s] = -0.237024$ vs. $\lambda_{\mathrm{Stern}}^{(2)} \mathbb{E}[\Delta \log_2 x] = -0.237039$ (**zero bias to 4 decimal places, $z = +0.01$**), $\mathbb{P}(q_{\mathrm{CW}}(x_t) \ge 2) = 0.50016$ (Haar `0.50000`), and the single-step ratio $s(T)/s$ spans `[2.83e-5, 61.19]`. (The tiny `+0.0012` rise in $\mathbb{E}[\log_2 s/\log_2 x]$ from $t = 0$ to $t = 29$ matches the $O(1/\log_2 x)$ finite-size offset as $x_t$ shrinks from $2^{47.5}$ to $2^{35.5}$.)

### 4.3 Canonical `3x + 1` Glides & All `404` Real Primitive Cycles (`[C]`)

| Canonical `3x + 1` Glide | Odd Steps $K$ | $\max x_t$ | $\max s(x_t)$ | Mean $\frac{\log_2 s}{\log_2 x}$ | Mean $\Delta \log_2 s$ | $\max \frac{s(T)}{s}$ | $\min \frac{s(T)}{s}$ | $\max v_2(x+1)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `27` | `41` | `3,077` | `123` | `0.586787` | `-0.073171` | `2.8605` | `0.17073` | `6` |
| `703` | `62` | `83,501` | `1,207` | `0.590333` | `-0.081361` | `3.8831` | `0.13609` | `6` |
| `9663` | `66` | `9,038,141` | `19,859` | `0.571764` | `-0.112005` | `4.4617` | `0.04389` | `8` |
| `77031` | `129` | `7,311,005` | `12,427` | `0.579658` | `-0.078895` | `4.6567` | `0.05994` | `9` |
| `837799` | `195` | `991,661,525` | `273,385` | `0.574979` | `-0.062713` | `6.7675` | `0.01826` | `8` |
| **`63728127`** | **`357`** | **`322,205,345,153`** | **`13,514,373`** | **`0.573388`** | **`-0.037294`** | **`11.9890`** | **`0.00554`** | **`10`** |

**Census of All `404` Real Primitive Nontrivial Cycles of `3x ± d` (`|d| <= 299`, $\gcd(d, 6) = 1$, `5,943` elements `[C]`):**
- $\max_{x \in C} s(x)$ spans `[3, 5629]`, with global minimum `3` attained by Gate-0 `3x - 1` $\{5, 7\}$; `14 / 404` have $\max s \le 10$ and `119 / 404` have $\max s \le 50$.
- $\max_{x \in C} R(x)$ spans `[1, 15]`, with global minimum `1` attained by `3x + 11` $\{1, 7\}$ (all-Mersenne!); `22 / 404` sit inside $R \le 3$ and `75 / 404` inside $R \le 5$.
- Element-weighted mean $\log_2 s / \log_2 x = 0.589534$ (matching finite-size Haar for $10$-to-$15$-bit integers), mean $\log_2 q_{\mathrm{CW}} = 1.137440$, and single-step $s(T)/s \in [0.015873, 23.000000]$.

---

## 5. Pillar 4 — Honest Global Barrier (`[P]` + `[C]` + `[H]`)

Although Stern's `fusc` and the Calkin–Wilf tree yield clean exact exclusions, sharp extremal laws, and an exact zero-bias Furstenberg drift, **they face a decisive global barrier against proving general Collatz convergence or ruling out general cycles**:

1. **No Pointwise Lyapunov Descent (`[P]`):** By Theorem 1.2, single Syracuse steps can inflate $s(x)$ by $\Omega(x^{0.13518})$ (and `63.8×` even inside a typical $2^{48}$ random sample!). Thus $s(x_t)$ cannot serve as a monotone or quasi-monotone descent function; its negative drift $\mathbb{E}[\Delta \log_2 s] = -0.2372$ is strictly an *average* consequence of the underlying Haar drift $\mathbb{E}[\Delta \log_2 x] = \log_2(3/4)$ combined with Furstenberg's $\lambda_{\mathrm{Stern}}^{(2)}$.
2. **Zero-Density Structural Slices (`[P]` + `[H]`):**
   - Bounded `fusc` $O_{\le M}$ is **finite** ($\Phi(M) \sim \frac{3}{\pi^2} M^2$), covering $0$ asymptotic density of $\mathbb{N}_{\text{odd}}$. Even at $M = 2000$ ($x \le 2^{2000} - 1$), $O_{\le 2000}$ covers only `1.22M` integers out of $2^{1999}$ — sparse ultra-low-run numbers far from Haar-typical trajectories where $s(x) \asymp x^{0.5716}$ (e.g., at $x \sim 2^{71}$, typical $s(x) \approx 2^{40.6} \approx 1.6 \times 10^{12}$, utterly unreachable by direct $O_{\le M}$ enumeration).
   - Bounded Calkin–Wilf CF-length $\{R(x) \le r\}$ has polylogarithmic counting function $O((\log X)^r)$ versus the $R(x) \approx \frac{1}{2} \log_2 x$ bulk of generic orbits and cycles, and Theorem 2.4's Evertse threshold $L_*(r+1)$ is both ineffective and breaks down once $r$ grows with $\log x$.

---

## 6. Brutally Honest Verdict: What Survived vs. What Was Killed

### What Survived (`[P]` + `[C]`)
- **Calkin–Wilf Finiteness & $M = 2000$ Functional-Graph Exclusion (`[P]` + `[C]`):** Proved $|O_M| = \varphi(M)$, $\ell(x) \le s(x) \le F_{\ell(x)+1}$, and certified **ZERO nontrivial `3x + 1` cycles inside $s(x_t) \le 2000$** (reaching $x \le 2^{2000} - 1 \approx 1.15 \times 10^{602}$, 580 orders of magnitude above $2^{71}$), while cleanly separating Gate-0 `5x+1` ($M=2$), `3x-1` iso-`fusc` $\{5, 7\}$ ($M=3$), and `3x+5` ($M=9, 11, 167, 209$).
- **Sharp Extremal Ratio Envelope & 5.1× Asymmetry (`[P]`):** Proved $\alpha_{\min}(3x+1) = -\log_2 \varphi = -0.694242$, $\alpha_{\max}(3x+d) \in [0.13518449, 0.14094767]$ (explicit period-8 $\overline{11110000}$ + rigorous $N = 256$ monotone-interval Bellman certificate with $s(3x+1) \le 66.24 \cdot x^{0.140948} s(x)$), and strictly higher disjoint `5x+1` bracket $[0.16219256, 0.17859263]$.
- **Three-Line Elementary Polynomial $s(x)$-Bound (`[P]`):** Exact $4 \times 4$ 2-regular matrix recurrence proving $s(3x+1) \le \prod (2r_i + 1) \le 3 \cdot s(x)^{2\log_2 3}$ for all odd $x \ge 1$, plus distinct period-11 lower bound $\beta_{\max}(3x+1) \ge 1.27182638$ ($\overline{11111000000}$).
- **Bounded Calkin–Wilf CF-Length $R(x_t) \le r$ Exclusions (`[P]` + `[R: Evertse 1984]`):** Complete elementary 5-family exclusion for $R(x_t) \le 3$ (every $x > 33$ exits in $\le 3$ steps; contrasting with `5x+1`, `3x+11`, `3x-1`, `3x+5`), plus rigorous general fixed-$r$ exclusion via gap separation + Evertse's 1984 $S$-unit theorem.
- **Exact Calkin–Wilf Acceleration Law & Zero-Bias Furstenberg–Lyapunov Drift (`[P]` + `[C]`):** Proved $\lfloor q_{\mathrm{CW}}(x) \rfloor = v_2(x+1)$ and $1/2 \le \lambda_{\mathrm{Stern}}^{(2)} \le \log_2(3/2)$; diagnosed the linear-uniform Benford period-2 phase wave and verified exact zero residual drift bias (`+0.000015 ± 0.001029`, $z = +0.01$) across `3,000,000` Benford-stationary Syracuse states.

### What Was Killed (`[P]` + `[C]` + `[H]`)
- **Initial Premise "$s(2^k + 1) = 2$" & "Infinite Bounded-`fusc` $S$-Unit Slices" (`[P]`):** **KILLED** on first-principles inspection ($s(2^k+1) = k + 1$, $s(x) \ge \lfloor \log_2 x \rfloor + 1$ for all odd $x$). Ironically, killing this false premise **strengthened** Pillar 2 enormously (bounded $s(x_t) \le M$ is finite and needs zero $S$-unit machinery!) while revealing $R(x_t) \le r$ as the true infinite $S$-unit slice.
- **Bounded Ratio $s(3x+1)/s(x) \le C_*$ / Pointwise `fusc` Lyapunov Function (`[P]`):** **KILLED** by the period-8 family $\overline{11110000}$ ($\Omega(x^{0.13518})$ single-step spikes).
- **Syracuse `fusc` Drift Bias (`[C]`):** **KILLED** once Benford leading-bit phase is properly controlled (`z = +0.01` across `3,000,000` states; any naive `±0.06` step-1 bias is purely the $\log_2 3 \equiv 0.585 \pmod 1$ linear-uniform initialization artifact).
- **Global Attack on Generic Collatz Cycles via `fusc` or Bounded CF-Length (`[H]`):** **KILLED** by the exponential Furstenberg bulk ($s(x) \asymp x^{0.5716}$, $R(x) \approx \frac{1}{2}\log_2 x$).


---

## Part II — Continent 248 (`Test 275`): Prime Constellations (Sophie Germain, Twin, Triplet, Cunningham, Safe) & Carmichael/Korselt Rigidity

# Classical Prime Constellations, Special Exponential-Prime Families, and Carmichael Numbers Under the $3x + 1$ Map: Elementary Annihilation, Zero-Rhin Finite-Alphabet Collapse Beyond $\Delta_0 = 15.41$, Unrestricted Sub-Rhin Spectral Bounds, and Korselt Modular Rigidity

**Stage-1 Exploration Report (Elementary Modular Rigidity, Exact Finite-Automaton & Karp-Mean Proofs, Certified Neumann-Resolvent Transfer Operators, 1050-Digit Farey Cascades, Exhaustive Korselt Census, and Gate-0 Controls)**

**Verification Artifact:** `replay.sh` (compiles `p1_constellation_automata.c` and `p2_carmichael_and_gate0.c` under `-O2 -Wall -Wextra -Werror -std=c11`, and executes both binaries plus independent exact-arithmetic verification & 1050-digit continued-fraction cascade `p3_exact_verify_and_farey.py` under `ulimit -v 240000` and `timeout 12s`; total wall-clock runtime `5.03s`, exit code `0`, zero warnings, zero errors).

**Epistemic Tags:** `[P]` proved rigorously from first principles (algebraically or via exact finite-state / Karp / Neumann-Resolvent Collatz–Wielandt verification cross-checked by independent exact-rational code); `[C]` verified by exact computation over a finite range; `[R: ...]` established published literature; `[H]` heuristic or conjectural interpretation.

---

## 1. Executive Summary & Headline Verdict

Whereas single-forbidden-residue pure-prime sieving ($x \not\equiv 0 \pmod q$) stalls at unrestricted spectral entropy $\beta_{\mathrm{rough}}(\mathbb{Z}_{\ge 1}; 23) = 1.4444$, Zero-Rhin DAG collapse $\Delta_0 = 2.41$, and Sub-Rhin bounded-strip exclusion $\Delta_0 = 2.60$, classical **prime constellations**, **exponential-prime families**, and **Carmichael (Korselt) pseudoprimes** impose simultaneous **mod-3 / mod-4 congruence locks** together with **two or more forbidden residues per prime $q \ge 5$**. This triggers a qualitative phase transition across all four pillars of our investigation:

### Headline Breakthroughs (`[P]` + `[C]` [+ `[R]`])

1. **Pillar 1 — Complete 1-Line / 3-Line Elementary Annihilation of 15 Classical Prime, Constellation, & Exponential Families (`Theorem 1` `[P]` + `[C]`):**
   With **zero Baker, zero Rhin, zero Barina, and zero Hercher**, **ZERO nontrivial positive $3x+1$ cycles AND ZERO divergent orbits** exist inside each of:
   - **Safe primes** ($q = 2p+1$, $p,q$ prime): every $q > 7$ satisfies $q \equiv 11 \pmod{12} \implies a(q) = 1$ forever; $5 \to 1$, $7 \to 11 \to 17$ (not safe).
   - **Upper twin primes** ($q = p+2$, $p,q$ prime): every $q > 5$ satisfies $q \equiv 1 \pmod 3 \implies 2 \mid a(q) \implies a(q) \ge 2$ forever; $5 \to 1$.
   - **Lower cousin primes** ($p$ prime with $p+4$ prime) & **Prime triplets Type B** ($(p, p+4, p+6)$ all prime): every $p > 3$ satisfies $p \equiv 1 \pmod 3 \implies a(p) \ge 2$ forever; $3 \to 5$ ($9$ composite).
   - **Prime quadruplets** ($(p, p+2, p+6, p+8)$ all prime): every $p > 5$ forces $p \equiv 2 \pmod 3$ ($a$ odd) AND $p \equiv 1 \pmod 5 \implies T(p) \in \{2, 3\} \pmod 5$, proving **ZERO edges** exist in the entire directed $3x+1$ graph on prime quadruplets ($5 \to 1$)!
   - **Cunningham chains of the second kind** ($(p, 2p-1)$ both prime — *both* lower and upper members!): every $p > 3$ satisfies $p \equiv 1 \pmod 3$ and $2p-1 \equiv 1 \pmod 3$; $3 \to 5$ ($2\cdot 5 - 1 = 9$ composite).
   - **Mersenne numbers** ($M_n = 2^n - 1$, $n \ge 2$, zero edges: $T(2^n-1) = 3\cdot 2^{n-1}-1 \neq 2^m - 1$), **Fermat numbers** ($F_n = 2^{2^n}+1$), **Proth numbers** ($k 2^n + 1$, $k$ odd $< 2^n$), **Generalized Fermat numbers** ($b^{2^n}+1$, even $b \ge 2$), **Cullen numbers** ($n 2^n + 1$), and **Woodall numbers** ($n 2^n - 1$).
   - **Pythagorean primes** ($p \equiv 1 \pmod 4$), **inert Gaussian rational primes** ($p \equiv 3 \pmod 4$), **splitting Eisenstein primes** ($p \equiv 1 \pmod 3$), and **all Generalized Chernick Carmichael numbers** $U_k(m) = (6m+1)(12m+1)\prod_{i=1}^{k-2}(9\cdot 2^i m + 1) \equiv 1 \pmod 3$.
   - **All $\{1, 2\}$-cycles** of Sophie Germain primes, Lower Twin primes, and Upper Cousin primes collapse via $p \equiv 5 \pmod 6$ ($a_t$ odd) to pure $a_t = 1$ in 2 lines.

2. **Pillar 2A — Zero-Rhin, Zero-Baker, Zero-Barina Annihilation Beyond $\Delta_0 = 5.41, 7.41, 11.41, 15.41$ (`Theorems 2–3` `[P]` + `[C]`):**
   For Sophie Germain (`SG`), Prime Triplets Type A (`TripletA`: $(p, p+2, p+6)$), Upper Cousin (`UCousin`: $(p-4, p)$), and Cunningham-3 (`Cunn3`: $(p, 2p+1, 4p+3)$), mod-3 + mod-5 locks force **$a_t \equiv 1 \pmod 4$** for all $p > 7$! Because any step with $a_t \ge a_{\mathrm{next}}$ forces a single-step symbolic drop $a_{\mathrm{next}} - \log_2 3$, exact finite-alphabet SCC / Karp minimum-cycle-mean collapse kills **ALL nontrivial cycles AND ALL divergent orbits** with **ZERO Baker, ZERO Rhin, and ZERO external verification**:
   - **Hand-verifiable 6-line Mod-$105$ Theorem (`Theorem 2` `[P]`):**
     - **Sophie Germain & Cunningham-3 (`A = {1, 5}`, $\Delta(w) < 9 - \log_2 3 = \mathbf{7.415037}$):** ONLY `4` active states mod $105$ (`Q = 7`), **ZERO mixed SCCs**! Unconditional **$\le 12$-step corridor escape** for *every* arbitrary or divergent Sophie Germain trajectory inside any $168\times$ multiplicative band $[B, 2^{7.40} B]$!
     - **Lower Twin Primes (`A = {1, 3}`, $\Delta(w) < 5 - \log_2 3 = \mathbf{3.415037}$):** ONLY `6` active states mod $105$ (`Q = 7`), **ZERO mixed SCCs**!
   - **Extended Zero-Rhin Finite-Alphabet Annihilation (`Theorem 3` `[P]` + `[C]`):**
     - **Lower Twin Primes (`A = {1, 3, 5}`, $\Delta(w) < 7 - \log_2 3 = \mathbf{5.415037}$ — smashing all of Regime I $\Delta_0 = 4.00$!):** At $Q = 17$ (`13,440` states), ONLY 2 isolated simple cycles survive with exact Karp means **$17/5 = 3.4000$** and **$37/9 = 4.1111 \gg \log_2 3 = 1.584963$** (`[P]`, forcing $x_{\min} \le 0.265 < 1$)!
     - **Upper Cousin Primes (`A = {1, 5}`, $\Delta(w) < \mathbf{7.415037}$):** At $Q = 13$ (`704` states), **ZERO mixed SCCs**!
     - **Prime Triplets Type A (`A = {1, 5, 9}`, $\Delta(w) < 13 - \log_2 3 = \mathbf{11.415037}$ — $2{,}730\times$ band!):** Already at **$Q = 11$ (`mod 1155`, ONLY `28` active states!)**, **ZERO mixed SCCs**!
     - **Sophie Germain Primes (`A = {1, 5, 9}`, $\Delta(w) < \mathbf{11.415037}$):** At $Q = 17$ (`4,480` states), exact Karp $\mu_{\min} = \mathbf{59/11 = 5.363636 \gg \log_2 3}$; at $Q = 19$ (`71,680` states), **ZERO mixed SCCs**!
     - **Cunningham-3 Chains (`A = {1, 5, 9, 13}`, $\Delta(w) < 17 - \log_2 3 = \mathbf{15.415037}$ — $43{,}690\times$ band!):** At $Q = 19$ (`36,855` states), exact Karp $\mu_{\min} = \mathbf{5.000000 \gg \log_2 3}$; at $Q = 23$ (`700,245` states), **ZERO mixed SCCs**!

3. **Pillar 2B — First Certified Unrestricted ($\Delta = \infty$, All $a_t \ge 1$) Sub-Rhin Spectral Bounds, First-Order Localization Phase Transition, Universal Finite-Strip Annihilation, & Zero Cycles Through $\Delta_0 = 42.0 / 50.0 / 105.0$ (`Theorems 4–5` `[P]` + `[C]` + `[R]`):**
   Using a linear-memory cycle-ordered **Neumann-Resolvent Collatz–Wielandt certifier** ($v \leftarrow \mathbf{1} + \lambda^{-1} M_Q(z) v \ge \mathbf{1}$, cross-checked to `< 1e-6` against explicit dense matrices at $Q = 11$), we prove **strictly Sub-Rhin unrestricted ($\Delta = \infty$, ALL $a_t \ge 1$) spectral upper bounds** below Rhin's effective threshold $3^{1/14.3} = 1.07985420$:
   - **Sophie Germain (`Q = 19`, `71,680` states, $z = 0.905$):** $\overline{\beta}_{\mathrm{SG}}(\mathbb{Z}_{\ge 1}; 19) = \mathbf{1.071676} < 1.0798542$ (`C_CW = 2.131e6`).
   - **Prime Triplets Type A (`Q = 17` & `Q = 19`):** $\overline{\beta}_{\mathrm{TripletA}}(\mathbb{Z}_{\ge 1}; 17) = \mathbf{1.077905} < 1.0798542$ (`2,646` states!) and $\overline{\beta}_{\mathrm{TripletA}}(\mathbb{Z}_{\ge 1}; 19) = \mathbf{1.067286}$ (`39,690` states, `C_CW = 1.478e6`).
   - **Cunningham-3 (`Q = 17` & `Q = 19`):** $\overline{\beta}_{\mathrm{Cunn3}}(\mathbb{Z}_{\ge 1}; 17) = \mathbf{1.058423}$ and $\overline{\beta}_{\mathrm{Cunn3}}(\mathbb{Z}_{\ge 1}; 19) = \mathbf{1.050358}$ (`36,855` states, `C_CW = 1.751e5`).
   - **Universal Finite-Strip & Massive Zero-Cycle Exclusion (`Theorem 5` `[P]` + `[C]` + `[R: Rhin 1987, Barina 2021, Hercher 2023]`):** Because $N_{\le \Delta_0}(r; Q) \le z^{-\Delta_0} C_{\mathrm{CW}} \overline{\beta}_{\mathrm{CW}}^r$ holds for **every finite $\Delta_0 > 0$ simultaneously**, there are **at most finitely many** nontrivial Sophie Germain, Prime-Triplet-A, and Cunningham-3 cycles at **EVERY finite strip width $\Delta_0 < \infty$**. Our 1050-digit continued-fraction Farey cascade proves **ZERO nontrivial cycles**:
     - **Sophie Germain:** through **$\Delta(w) \le 42.0$** (`4.4 \times 10^{12}\times` ratio band! Both Barina $2^{68}$ & Hercher $1.14 \times 10^{11}$), **$\Delta(w) \le 50.0$** (`1.1 \times 10^{15}\times` band, Hercher), AND for **unbounded global excursion $\Delta(w) = \infty$** with just `1%` bottom-corridor dwell ($s \le 2$) in $[0, 15.0]$ or `10%` ($s \le 5$) in $[0, 25.0]$!
     - **Prime Triplets Type A:** through **$\Delta(w) \le 43.0$** (Barina + Hercher) and **$\Delta(w) \le 55.0$** (Hercher)!
     - **Cunningham-3:** through **$\Delta(w) \le 105.0$** (`4.06 \times 10^{31}\times` ratio band!! Barina + Hercher), **$\Delta(w) \le 112.0$** (Hercher), AND for **unbounded $\Delta(w) = \infty$** with `1%` dwell in $[0, 40.0]$ or `10%` dwell in $[0, 80.0]$!
   - **Honest Unconstrained $\Delta(w) = \infty$ Countermodel Audit (`[P]` + `[C]`):** Explicitly constructing a Balanced Sturmian rational-cycle countermodel at $d = \operatorname{ord}_{M_{19}}(2) = 360$ ($K = 1.27 \times 10^{34}$, $m = 2.06 \times 10^{31} \gg 92$, $\log_2 x_{\min} \approx 97.88 \gg 71$, $\Delta(w) \approx 358.4$) confirms that bare $\overline{\beta}_{\mathrm{CW}} < 1.0799$ at **completely unconstrained** $\Delta(w) = \infty$ (with *neither* a strip bound *nor* a corridor-dwell hypothesis) does **not** deterministically exclude cycles without integer divisibility $(2^S - 3^K) \mid C(w)$.

4. **Pillar 3 — Exact Korselt Upward-Step Rigidity & Exhaustive Carmichael Census to $10^{10}$ / Global $11 \pmod{12}$ Minimum to $1.1 \times 10^{13}$ (`Theorem 6` `[P]` + `[C]`):**
   - **Theorem 6 (`[P]`):** Every Carmichael number $x_0$ with an upward step ($a(x_0) = 1$) satisfies $x_0 \equiv 3 \pmod 4$, forcing **every prime factor $p \mid x_0$ to satisfy $p \equiv 3 \pmod 4$** and $\omega(x_0) \ge 3$ **odd**. Its image $x_1 = (3x_0 + 1)/2$ satisfies $x_1 \equiv 2 \pmod 3$, so if $x_1$ is Carmichael then **every prime factor $p \mid x_1$ satisfies $p \equiv 2 \pmod 3$** and $\omega(x_1) \ge 3$ is **odd**. Consequently, on any 2-step upward chain $x_0 \xrightarrow{1} x_1 \xrightarrow{1} x_2$ of Carmichael numbers, **every prime factor $p \mid x_1$ satisfies $p \equiv 11 \pmod{12}$**!
   - **Exhaustive Census (`p2_carmichael_and_gate0.c`, `[C]`):** Across all **`1,547` Carmichael numbers $\le 10^{10}$** (exact match to OEIS A055553 at $10^6, 10^7, 10^8, 10^9, 10^{10}$: `43, 105, 255, 646, 1547`), there are **`0` violations** of Theorem 6, **`97.608%` (`1,510/1,547`)** satisfy $x \equiv 1 \pmod 4$ ($a(x) \ge 2$ downward!), **`0` Carmichael $\to$ Carmichael transitions** occur under any of `3x+1`, `3x-1`, `3x+5`, `5x+1`, and **`0` Carmichael numbers $\equiv 11 \pmod{12}$** exist below $10^{10}$.
   - **Exact Global Minima (`[P]` + `[C]`):** Smallest Carmichael $\equiv 2 \pmod 3$ is **$2{,}465 = 5 \times 17 \times 29$**; smallest $\equiv 3 \pmod 4$ is **$8{,}911 = 7 \times 19 \times 67$**; and by exhaustive Pinch search over **all odd $\omega \ge 3$** up to $1.1 \times 10^{13}$, the **exact global smallest Carmichael number $\equiv 11 \pmod{12}$** is **$10{,}546{,}629{,}279{,}551 = 5{,}531 \times 10{,}271 \times 185{,}651$**.

---

## 2. Pillar 1: Elementary Universal Annihilation of 15 Classical Families (`[P]` + `[C]`)

Let $T(x) = (3x + 1)/2^{a(x)}$ on $\mathbb{Z}_{\mathrm{odd}}^+$ with $a(x) = v_2(3x + 1) \ge 1$. A **nontrivial positive cycle** has $K \ge 2$ (equivalently $x_{\min} \ge 3$); a **divergent orbit** satisfies $\limsup_{t \to \infty} x_t = \infty$ (hence $x_t \ge 3$ for all $t$). Two universal 1-line engines govern all of Pillar 1 (`[P]`):
- **Engine A ($a_t \ge 2$ forever):** If $x_t \equiv 1 \pmod 4$ for all $t \ge t_0$, then $4 \mid (3x_t+1) \implies a_t \ge 2$. Similarly, if $x_t \equiv 1 \pmod 3$ for all $t \ge t_0$, then $2^{a_t} x_{t+1} = 3x_t + 1 \equiv 1 \pmod 3 \implies 2^{a_t} \equiv 1 \pmod 3 \implies 2 \mid a_t \implies a_t \ge 2$. Whenever $a_t \ge 2$ and $x_t > 1$, $x_{t+1} = (3x_t+1)/2^{a_t} \le (3x_t+1)/4 < x_t$, forcing strict descent to $1$ — killing all nontrivial cycles and all divergent orbits.
- **Engine B ($a_t = 1$ forever):** If $x_t \equiv 3 \pmod 4$ for all $t \ge t_0$, then $3x_t + 1 \equiv 2 \pmod 4 \implies a_t = 1$ forever. Iterating $x_{t+1} + 1 = \frac{3}{2}(x_t + 1)$ yields $2^m \mid (x_{t_0} + 1)$ for every $m \ge 1$, impossible in $\mathbb{Z}^+$ — killing all nontrivial cycles and all divergent orbits.

**Theorem 1 (Universal Elementary Annihilation Table `[P]` + `[C]`):** *Zero nontrivial positive $3x+1$ cycles and zero divergent orbits lie entirely inside any of the following 15 classical sets (verified with all small exceptions audited in `p3_exact_verify_and_farey.py`):*

| # | Classical Family | Congruence / Structural Lock | Engine | Small Exceptions Audited (`[C]`) | Verdict (`[P]`) |
|---:|---|---|---|---|---|
| 1 | **Safe primes** ($q = 2p+1$, $p,q$ prime) | $q > 7 \implies p \equiv 5 \pmod 6 \implies q \equiv 11 \pmod{12} \implies q \equiv 3 \pmod 4$ | B ($a=1$) | $5 \to 1$; $7 \to 11 \to 17$ ($(17-1)/2=8$ comp.) | **0 cycles, 0 div.** |
| 2 | **Upper twin primes** ($q = p+2$, $p,q$ prime) | $q > 5 \implies p \equiv 2 \pmod 3 \implies q \equiv 1 \pmod 3$ | A ($2 \mid a$) | $5 \to 1$ | **0 cycles, 0 div.** |
| 3 | **Lower cousin primes** ($p, p+4$ prime) | $p > 3 \implies p \equiv 1 \pmod 3$ | A ($2 \mid a$) | $3 \to 5$ ($5+4=9$ comp.) | **0 cycles, 0 div.** |
| 4 | **Prime triplets Type B** ($(p, p+4, p+6)$) | Subset of lower cousin primes ($p > 3 \implies p \equiv 1 \pmod 3$) | A ($2 \mid a$) | None ($p \ge 7$) | **0 cycles, 0 div.** |
| 5 | **Prime quadruplets** ($(p, p+2, p+6, p+8)$) | $p > 5 \implies p \equiv 2 \pmod 3$ ($a$ odd) & $p \equiv 1 \pmod 5 \implies T(p) \in \{2,3\} \pmod 5$ | **Zero edges!** | $5 \to 1$ | **0 edges in $\mathbb{Z}^+$!** |
| 6 | **Cunningham 2nd kind** ($p$ or $2p-1$, both prime) | $p > 3 \implies p \equiv 1 \pmod 3$ AND $2p-1 \equiv 1 \pmod 3$ | A ($2 \mid a$) | $3 \to 5$ ($2\cdot 5 - 1 = 9$ comp.) | **0 cycles, 0 div.** |
| 7 | **Mersenne numbers** ($M_n = 2^n - 1$, $n \ge 2$) | $M_n \equiv 3 \pmod 4$ AND $T(2^n-1) = 3\cdot 2^{n-1}-1 \neq 2^m - 1$ | B + **Zero edges!** | $M_1 = 1$ (trivial) | **0 edges ($n \ge 2$)!** |
| 8 | **Fermat & Gen. Fermat** ($b^{2^n} + 1$, $2 \mid b, n \ge 1$) | $b^{2^n} + 1 \equiv 1 \pmod 4$ for all $n \ge 1$ | A ($a \ge 2$) | $F_0 = 3 \to 5 \to 1$ ($1$ not Fermat) | **0 cycles, 0 div.** |
| 9 | **Proth numbers** ($k 2^n + 1$, $k$ odd $< 2^n$) | $n \ge 2 \implies k 2^n + 1 \equiv 1 \pmod 4$ | A ($a \ge 2$) | $n=1$: $3 \to 5 \to 1$ ($1$ not Proth) | **0 cycles, 0 div.** |
| 10 | **Cullen numbers** ($C_n = n 2^n + 1$, $n \ge 1$) | $n \ge 2 \implies 4 \mid 2^n \implies C_n \equiv 1 \pmod 4$ | A ($a \ge 2$) | $C_1 = 3 \to 5 \to 1$ ($5$ not Cullen) | **0 cycles, 0 div.** |
| 11 | **Woodall numbers** ($W_n = n 2^n - 1$, $n \ge 2$) | $n \ge 2 \implies W_n \equiv 3 \pmod 4$ | B ($a=1$) | $W_1 = 1$ (trivial) | **0 cycles, 0 div.** |
| 12 | **Pythagorean primes** ($p \equiv 1 \pmod 4$) & odd $x^2+y^2$ | $x \equiv 1 \pmod 4$ always | A ($a \ge 2$) | None ($x > 1$) | **0 cycles, 0 div.** |
| 13 | **Inert Gaussian rational primes** ($p \equiv 3 \pmod 4$) | $p \equiv 3 \pmod 4$ always | B ($a=1$) | None | **0 cycles, 0 div.** |
| 14 | **Splitting Eisenstein primes** ($p \equiv 1 \pmod 3$) & coprime $x^2+xy+y^2$ | $x \equiv 1 \pmod 3$ always | A ($2 \mid a$) | None ($x > 1$) | **0 cycles, 0 div.** |
| 15 | **Chernick & Gen. Chernick Carmichael** $U_k(m)$ | All prime factors $\equiv 1 \pmod 3 \implies U_k(m) \equiv 1 \pmod 3$ | A ($2 \mid a$) | None ($k \ge 3, m \ge 1$) | **0 cycles, 0 div.** |

**Corollary 1A (`{1, 2}`-Cycle Collapse for Sophie Germain, Lower Twin, & Upper Cousin Primes `[P]`):** *Every Sophie Germain prime $p > 3$, every lower twin prime $p > 3$, and every upper cousin prime $q > 7$ satisfies $x \equiv 5 \pmod 6 \implies x \equiv 2 \pmod 3$. Since $2^{a_t} \cdot 2 \equiv 3 \cdot 2 + 1 \equiv 1 \pmod 3 \implies 2^{a_t} \equiv 2 \pmod 3$, **$a_t$ is strictly ODD** ($a_t \in \{1, 3, 5, \dots\}$). Auditing $p = 3 \to 5 \to 1$ and upper cousin $7 \to 11 \to 17 \to 13$ ($13 - 4 = 9$ composite), every $\{1, 2\}$-cycle or $\{1, 2\}$-orbit collapses to pure $a_t = 1$ and is annihilated by Engine B.* $\square$

---

## 3. Pillar 2: Zero-Rhin Collapse Beyond $\Delta_0 = 15.41$ & Unrestricted ($\Delta = \infty$) Sub-Rhin Spectral Exclusion (`[P]` + `[C]` + `[R]`)

### 3.1 The Mod-5 / Mod-3 Parity-Doubling Miracle (`[P]`)

For the four surviving prime-constellation families whose elements satisfy $p \equiv 5 \pmod 6$ ($a_t$ odd):
1. **Sophie Germain (`SG`, $(p, 2p+1)$) & Cunningham-3 (`Cunn3`, $(p, 2p+1, 4p+3)$):** For $p > 5$, $p \not\equiv 0, 2 \pmod 5$ (since $5 \mid p$ or $5 \mid 2p+1$) and $3p+1 \not\equiv 0 \pmod 5$ ($p \not\equiv 3$). If $p \equiv 1 \pmod 5$, then $3p+1 \equiv 4 \pmod 5$ maps under every odd $a$ to $\{2, 3\} \pmod 5$ (both dead!). Hence on every cycle or infinite orbit, **$p_t \equiv 4 \pmod 5$ ALWAYS**, which forces $3(4)+1 \equiv 3 \xrightarrow{2^{-a}} 4 \pmod 5 \iff$ **$a_t \equiv 1 \pmod 4$ ALWAYS**!
2. **Prime Triplets Type A (`TripletA`, $(p, p+2, p+6)$) & Upper Cousin (`UCousin`, $(p-4, p)$):** For $p > 7$, $p \not\equiv 0, 4 \pmod 5$ (killing $-1 \equiv 4 \pmod 5$!) and $p \not\equiv 3 \pmod 5$ ($3p+1 \equiv 0 \pmod 5$). On the remaining two states $\{1, 2\} \pmod 5$, $1 \xrightarrow{1} 2$ and $2 \xrightarrow{1} 1$ (while $a \equiv 3 \pmod 4$ maps $1 \to 3, 2 \to 4$, both dead!). Hence $p_t$ **strictly alternates $1 \leftrightarrow 2 \pmod 5$** (forcing $K$ even on cycles!) AND **$a_t \equiv 1 \pmod 4$ ALWAYS**!
3. **Lower Twin Primes (`LTwin`, $(p, p+2)$):** For $p > 5$, $p \in \{1, 2, 4\} \pmod 5$ ($p \not\equiv 0, 3 \pmod 5$), with $a_t \equiv 1 \pmod 2$.

### 3.2 Theorems 2 & 3: Zero-Rhin, Zero-Baker, Zero-Barina Annihilation Beyond $\Delta_0 = 15.41$ (`[P]` + `[C]`)

Any step with exponent $a_t$ changes symbolic height $h_t$ by $\log_2 3 - a_t$; hence **every cycle with $\Delta(w) < a_{\mathrm{next}} - \log_2 3$ can ONLY use exponents $a_t < a_{\mathrm{next}}$**! Crucially, in a finite-alphabet modular automaton $\mathcal{G}_S(A)$:
- If **zero mixed SCCs** exist (every SCC uses exclusively $a = 1$ or exclusively $a \ge 2$), then **every** infinite orbit eventually locks into either pure $a = 1$ (Engine B kill) or pure $a \ge 2$ (Engine A kill) — killing **ALL nontrivial cycles AND ALL divergent orbits** with zero analytic input!
- Even if isolated mixed SCCs survive, if every mixed SCC has **exact Karp minimum cycle mean $\mu_{\min} > \log_2 3 + \delta$** ($\delta > 0$), then every nontrivial cycle satisfies $\log_2 3 + \delta \le S/K \le \log_2 3 + \frac{1}{3 x_{\min}\ln 2} \implies x_{\min} \le \frac{1}{3\delta\ln 2}$ (which is $< 1$ whenever $\mu_{\min} > 2.066$!), and every infinite orbit with $x_t \ge 3$ drifts downward by at least $(\mu_{\min} - \log_2(10/3))$ per step — again killing **ALL nontrivial cycles AND ALL divergent orbits**!

**Theorem 2 (Hand-Verifiable 6-Line Mod-$105$ Annihilation of Sophie Germain Through $\Delta < 7.415037$ & Lower Twins Through $\Delta < 3.415037$ `[P]`):**
*Zero computer, zero Baker, zero Rhin, zero Barina:*
1. **Sophie Germain (`SG`, $\Delta(w) < 9 - \log_2 3 = 7.415037$):** For $p_t > 7$, $p_t \equiv 4 \pmod 5$, $a_t \equiv 1 \pmod 4$, so $\Delta(w) < 7.415037$ forces $a_t \in \{1, 5\}$. Modulo $7$, $p_t \notin \{0, 2, 3\} \pmod 7$ leaves $\{1, 4, 5, 6\} \pmod 7$, whose **complete** $a \in \{1, 5\}$ transition graph is:
   $$6 \xrightarrow{1} 6 \; (6 \xrightarrow{5} 3\text{ dead}), \qquad 1 \xrightarrow{5} 1 \; (1 \xrightarrow{1} 2\text{ dead}), \qquad 4 \xrightarrow{5} 5 \xrightarrow{5} 4 \; (4 \xrightarrow{1} 3\text{ dead}), \qquad 5 \xrightarrow{1} 1.$$
   Because $\{6\}$ is an isolated pure-$a=1$ loop and $\{1, 4, 5\}$ admits **at most one** $a=1$ edge (the one-way bridge $5 \xrightarrow{1} 1$), **ZERO nontrivial Sophie Germain cycles and ZERO divergent orbits exist with $a_t \in \{1, 5\}$** (in particular, none with $\Delta(w) < 7.415037$)!
   - **Corridor-Escape Corollary (`[P]`):** Every arbitrary or divergent Sophie Germain trajectory segment $(p_0, \dots, p_L)$ staying inside any multiplicative corridor $\max p_t \le 2^{7.40} \min p_t$ ($168.9\times$) has $a_t \in \{1, 5\}$, so either $p_t \equiv 6 \pmod 7$ ($a_t = 1$ always, escaping in $\le \lfloor 7.40 / (\log_2 3 - 1)\rfloor = \mathbf{12}$ odd steps!) or $p_t \in \{1, 4, 5\} \pmod 7$ (at most one $a=1$ step, escaping downward in $\le 3$ steps). Thus **$L \le 12$ unconditionally**!
2. **Lower Twin Primes (`LTwin`, $\Delta(w) < 5 - \log_2 3 = 3.415037$):** For $p_t > 7$, $a_t \in \{1, 3\}$ on $\{1, 2, 4\} \pmod 5 \times \{1, 3, 4, 6\} \pmod 7$ prunes to `6` active vertices with **ZERO mixed SCCs**, killing all nontrivial cycles and divergent orbits in 6 lines! $\square$

**Theorem 3 (Extended Zero-Rhin Finite-Alphabet Collapse Through $\Delta_0 = 15.415$ `[P]` + `[C]`):**
*Verified by `p1_constellation_automata.c` and independently cross-audited in exact `Fraction` arithmetic by `p3_exact_verify_and_farey.py` (with all small primes $p \le 23$ directly traced to $1$):*

| Constellation | Alphabet $A$ | Forced Strip $\Delta(w) <$ | Prime Bound $Q$ | Pruned $|V|$ | Mixed SCCs & Exact Karp $\mu_{\min}$ | Verdict (Zero Baker / Rhin / Barina) |
|---|---|---:|---:|---:|---|---|
| **Lower Twin** $(p, p+2)$ | $\{1, 3\}$ | **$3.415037$** | $7$ (`mod 105`) | $6$ | **0 mixed SCCs** | **0 cycles, 0 divergent** |
| **Lower Twin** $(p, p+2)$ | $\{1, 3, 5\}$ | **$5.415037$** | $17$ | $13{,}440$ | 2 cycles: $\mu_{\min} = \mathbf{17/5 = 3.4000}$ & $37/9$ | **0 cycles, 0 divergent (smashes Regime I!)** |
| **Upper Cousin** $(p-4, p)$ | $\{1, 5\}$ | **$7.415037$** | $13$ | $704$ | **0 mixed SCCs** | **0 cycles, 0 divergent** |
| **Sophie Germain** $(p, 2p+1)$ | $\{1, 5\}$ | **$7.415037$** | $7$ (`mod 105`) | $4$ | **0 mixed SCCs** ($\le 12$-step escape) | **0 cycles, 0 divergent** |
| **Sophie Germain** $(p, 2p+1)$ | $\{1, 5, 9\}$ | **$11.415037$** | $17$ / $19$ | $4{,}480$ / $71{,}680$ | $Q=17$: $\mu_{\min} = \mathbf{59/11 = 5.3636}$; **$Q=19$: 0 mixed** | **0 cycles, 0 divergent ($2{,}730\times$ band!)** |
| **Prime Triplet A** $(p, p+2, p+6)$ | $\{1, 5, 9\}$ | **$11.415037$** | **$11$ (`mod 1155`)** | **$28$** | **0 mixed SCCs** | **0 cycles, 0 divergent (28-state proof!)** |
| **Cunningham-3** $(p, 2p+1, 4p+3)$ | $\{1, 5, 9, 13\}$ | **$15.415037$** | $19$ / $23$ | $36{,}855$ / $700{,}245$ | $Q=19$: $\mu_{\min} = \mathbf{5.0000}$; **$Q=23$: 0 mixed** | **0 cycles, 0 divergent ($43{,}690\times$ band!)** |

---

### 3.3 Theorems 4 & 5: Unrestricted ($\Delta = \infty$) Neumann-Resolvent Sub-Rhin Bounds, Phase-Transition Law, & Zero Cycles Through $\Delta_0 = 42.0 / 50.0 / 105.0$ (`[P]` + `[C]` + `[R]`)

Drop ALL exponent and strip restrictions ($a_t \in \mathbb{Z}_{\ge 1}$ unrestricted!). On the active residue set $V_{\mathrm{act}} \subset (\mathbb{Z}/M_Q\mathbb{Z})^\times$, define the unrestricted transfer operator $(M_Q(z) v)(u) = \sum_{a \equiv 1 \pmod{\text{step}}} z^a v((3u+1)2^{-a} \bmod M_Q)\mathbf{1}_{\text{act}}$ ($\text{step} = 4$ for `SG`, `TripletA`, `UCousin`, `Cunn3`; $\text{step} = 2$ for `LTwin`).

**Neumann-Resolvent Collatz–Wielandt Certificate (`[P]`):** For any target $\lambda > \rho(M_Q(z))$, iterating $v^{(t+1)} = \mathbf{1} + \lambda^{-1} M_Q(z) v^{(t)}$ from $v^{(0)} = \mathbf{1}$ produces a strictly positive vector $v \ge \mathbf{1}$ on $V_{\mathrm{act}}$. Setting $\rho_{\mathrm{CW}} := \max_{u \in V_{\mathrm{act}}} (M_Q(z) v)(u)/v(u)$ and $C_{\mathrm{CW}} := \sum_{u \in V_{\mathrm{act}}} v(u) / \min_{w \in V_{\mathrm{act}}} v(w)$ yields by Collatz–Wielandt, for **every finite $\Delta_0 > 0$ and every $r \ge 1$ simultaneously**:
$$N_{\le \Delta_0}(r; Q) \;\le\; z^{-\Delta_0} \cdot z^{-r \log_2 3} \mathbf{1}^T M_Q(z)^r \mathbf{1} \;\le\; z^{-\Delta_0} \cdot C_{\mathrm{CW}} \cdot \bigl(\overline{\beta}_{\mathrm{CW}}(Q)\bigr)^r, \qquad \overline{\beta}_{\mathrm{CW}}(Q) := z^{-\log_2 3} \rho_{\mathrm{CW}}.$$

**Theorem 4 (Certified Unrestricted $\Delta = \infty$ Sub-Rhin Spectral Bounds & First-Order Localization Crossover `[P]` + `[C]`):**
*Computed in linear cycle-ordered memory by `p1_constellation_automata.c` and cross-checked to `< 1e-6` against explicit dense matrices in `p3_exact_verify_and_farey.py` (`SG Q=11`: `1.128820 == 1.128820`, `TripletA Q=11`: `1.140416 == 1.140416`):*

| Constellation | $Q$ | $|V_{\mathrm{act}}|$ | $L = \operatorname{ord}(2^{\text{step}})$ | $z$ | Certified $\overline{\beta}_{\mathrm{CW}}(\mathbb{Z}_{\ge 1}; Q)$ | $C_{\mathrm{CW}}$ | $\max v / \min v$ | Rhin Status ($3^{1/14.3} = 1.079854$) |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| **SG** | $7$ | $4$ | $3$ | $0.750$ | $1.230223$ | $5.01 \times 10^1$ | $4.12 \times 10^1$ | — |
| **SG** | $11$ | $32$ | $15$ | $0.850$ | $1.128820$ | $1.41 \times 10^2$ | $5.45 \times 10^1$ | `< RHIN_ASYM` (`1.1360`) |
| **SG** | $13$ | $320$ | $15$ | $0.855$ | $1.125306$ | $3.67 \times 10^3$ | $4.28 \times 10^2$ | `< RHIN_ASYM` |
| **SG** | $17$ | $4{,}480$ | $30$ | $0.890$ | $1.080003$ (`true ~1.0778`) | $1.33 \times 10^5$ | $6.19 \times 10^3$ | Boundary of `RHIN_EFF` |
| **SG** | **$19$** | **$71{,}680$** | **$90$** | **$0.905$** | **$1.071676$** | **$2.13 \times 10^6$** | **$6.78 \times 10^3$** | **STRICTLY `< RHIN_EFF`!** |
| **TripletA** | **$17$** | **$2{,}646$** | **$30$** | **$0.895$** | **$1.077905$** | **$1.37 \times 10^5$** | **$1.72 \times 10^3$** | **STRICTLY `< RHIN_EFF`!** |
| **TripletA** | **$19$** | **$39{,}690$** | **$90$** | **$0.910$** | **$1.067286$** | **$1.48 \times 10^6$** | **$1.95 \times 10^3$** | **STRICTLY `< RHIN_EFF`!** |
| **Cunn3** | **$17$** | **$2{,}457$** | **$30$** | **$0.920$** | **$1.058423$** | **$1.23 \times 10^4$** | **$1.27 \times 10^3$** | **STRICTLY `< RHIN_EFF`!** |
| **Cunn3** | **$19$** | **$36{,}855$** | **$90$** | **$0.935$** | **$1.050358$** | **$1.75 \times 10^5$** | **$2.21 \times 10^3$** | **STRICTLY `< RHIN_EFF`!** |
| **UCousin** | $17$ | $4{,}928$ | $30$ | $0.855$ | $1.116543$ | $9.96 \times 10^4$ | $1.09 \times 10^3$ | `< RHIN_ASYM` |
| **UCousin** | $19$ | $78{,}848$ | $90$ | $0.870$ | $1.098414$ | $1.75 \times 10^6$ | $2.06 \times 10^3$ | `< RHIN_ASYM` |
| **LTwin** | $17$ | $13{,}440$ | $60$ | $0.820$ | $1.161255$ | $6.59 \times 10^5$ | $2.77 \times 10^3$ | — |
| **LTwin** | $19$ | $215{,}040$ | $180$ | $0.835$ | $1.140611$ (`mean 1.1350`) | $6.70 \times 10^6$ | $2.68 \times 10^3$ | Near `RHIN_ASYM` |

**Analytic Mechanism — First-Order Localization Phase Transition (`[P]` + `[C]`):** For `SG` ($a_t \equiv 1 \pmod 4$), the saddle-point curve $\beta(z)$ exhibits a sharp first-order crossover at $z_c(Q) \approx \bigl(1 - \prod_{7 \le q \le Q} \frac{q-3}{q-1}\bigr)^{1/4}$: for $z < z_c(Q)$ the Perron mode localizes on the $-1$ self-loop with $\beta(z) \approx z^{1 - \log_2 3}$, while for $z > z_c(Q)$ it delocalizes into the Mertens bulk $\frac{z}{1-z^4}\prod_{7 \le q \le Q} \frac{q-3}{q-1}$. As $Q$ increases, $\prod \frac{q-3}{q-1} \to 0$, pushing $z_c(Q) \to 1^-$ and driving $\beta_{\mathrm{SG}}(Q) \approx z_c(Q)^{-0.585}$ straight below Rhin's $1.0798542$ already at $Q = 17$–$19$ (`1.0717` at $Q=19$, and `~1.053` mean at $Q=23$)!

**Theorem 5 (Universal Finite-Strip Finiteness, Zero Cycles Through $\Delta_0 = 42.0 / 50.0 / 105.0$, & Unbounded-Excursion Dwell Exclusions `[P]` + `[C]` + `[R: Rhin 1987, Barina 2021, Hercher 2023]`):**
1. **Universal Finite-Strip Annihilation (`[P]` + `[R: Rhin 1987]`):** Because $\overline{\beta}_{\mathrm{CW}}(\mathbb{Z}_{\ge 1}; 19) < 3^{1/14.3}$ with **zero strip assumption**, for **EVERY finite strip width $\Delta_0 < \infty$**, there exist **at most finitely many** nontrivial positive Sophie Germain, Prime-Triplet-A, and Cunningham-3 cycles of $3x+1$ with $\Delta(w) \le \Delta_0$.
2. **Exact 1050-Digit Adaptive Farey Cascade Zero-Cycle Table (`p3_exact_verify_and_farey.py`):** Coupling Theorem 4 with the Partition-Function Corridor Collision Master Law (`2 \cdot 3^r < 2^{\Delta_0} U(w)`), Rhin (1987) effective ($\theta = 13.3$), Barina (2021) ($x_{\min} \ge 2^{68}$), and Hercher (2023) ($K \ge 1.14 \times 10^{11}$; with $2\times$ factor on $C_{\mathrm{CW}}$ for `TripletA`'s bipartite mod-5 pair $\{1, 2\}$):

| Family ($Q=19$) | Strip / Corridor $\Delta_0$ | Global $\Delta(w)$ | Dwell $(\rho, s)$ | Stage-0 $K_0$ | Stages | Final $K$ Ceiling (`< 1.14e11`) | Final $\log_2 x_{\min}$ (`< 68`) | Verdict (`[P]+[C]+[R]`) |
|---|---:|---|---|---:|---:|---:|---:|---|
| **SG** (`1.07168`) | $20.0$ | $\le 20.0$ | $(1.00, 1)$ | $10^{80.3}$ | $4$ | $5.00 \times 10^8$ | $60.13$ | **ZERO CYCLES** (Barina+Hercher) |
| **SG** (`1.07168`) | **$42.0$** | **$\le 42.0$** | $(1.00, 1)$ | $10^{94.2}$ | $4$ | **$1.68 \times 10^{10}$** | **$67.63$** | **ZERO CYCLES ($4.4\times 10^{12}\times$ band!)** |
| **SG** (`1.07168`) | **$50.0$** | **$\le 50.0$** | $(1.00, 1)$ | $10^{99.3}$ | $4$ | **$7.44 \times 10^{10}$** | $75.64$ | **ZERO CYCLES (Hercher)** |
| **SG** (`1.07168`) | **$15.0$** | **$\infty$ (Arbitrary!)** | **$(0.01, 2)$** | $10^{97.4}$ | $4$ | **$3.49 \times 10^{10}$** | **$67.63$** | **ZERO CYCLES (`1%` dwell in $32{,}768\times$!)** |
| **SG** (`1.07168`) | **$25.0$** | **$\infty$ (Arbitrary!)** | **$(0.10, 5)$** | $10^{93.6}$ | $4$ | **$1.43 \times 10^{10}$** | **$67.63$** | **ZERO CYCLES (`10%` dwell in $3.3\times 10^7\times$!)** |
| **SG** (`1.07168`) | **$30.0$** | **$\infty$ (Arbitrary!)** | **$(0.50, 10)$** | $10^{89.7}$ | $5$ | **$4.41 \times 10^9$** | **$60.13$** | **ZERO CYCLES (`50%` dwell in $10^9\times$!)** |
| **TripletA** (`1.06729`) | **$43.0$** | **$\le 43.0$** | $(1.00, 1)$ | $10^{61.4}$ | $4$ | **$1.63 \times 10^{10}$** | **$67.63$** | **ZERO CYCLES** (Barina+Hercher) |
| **TripletA** (`1.06729`) | **$55.0$** | **$\le 55.0$** | $(1.00, 1)$ | $10^{66.0}$ | $3$ | **$1.10 \times 10^{11}$** | $75.64$ | **ZERO CYCLES (Hercher)** |
| **TripletA** (`1.06729`) | **$20.0$** | **$\infty$ (Arbitrary!)** | **$(0.01, 2)$** | $10^{65.6}$ | $3$ | **$9.71 \times 10^{10}$** | $75.64$ | **ZERO CYCLES (Hercher, `1%` dwell!)** |
| **Cunn3** (`1.05036`) | **$105.0$** | **$\le 105.0$** | $(1.00, 1)$ | $10^{27.7}$ | $4$ | **$4.31 \times 10^{10}$** | **$67.63$** | **ZERO CYCLES ($4.1\times 10^{31}\times$ band!)** |
| **Cunn3** (`1.05036`) | **$112.0$** | **$\le 112.0$** | $(1.00, 1)$ | $10^{28.5}$ | $3$ | **$1.07 \times 10^{11}$** | $75.64$ | **ZERO CYCLES (Hercher)** |
| **Cunn3** (`1.05036`) | **$40.0$** | **$\infty$ (Arbitrary!)** | **$(0.01, 2)$** | $10^{25.6}$ | $3$ | **$7.28 \times 10^9$** | **$67.63$** | **ZERO CYCLES (`1%` dwell in $10^{12}\times$!)** |
| **Cunn3** (`1.05036`) | **$80.0$** | **$\infty$ (Arbitrary!)** | **$(0.10, 5)$** | $10^{27.5}$ | $3$ | **$3.66 \times 10^{10}$** | **$67.63$** | **ZERO CYCLES (`10%` dwell in $10^{24}\times$!)** |

### 3.4 Honest Epistemic Boundary: Balanced Sturmian Countermodel at Completely Unconstrained $\Delta(w) = \infty$ (`[P]` + `[C]`)

Does $\overline{\beta}_{\mathrm{CW}}(\mathbb{Z}_{\ge 1}; 19) < 1.0798542$ alone deterministically kill ALL Sophie Germain / Prime-Triplet-A / Cunningham-3 cycles when **neither** a finite strip $\Delta_0$ **nor** a bottom-corridor dwell $(\rho, s)$ is assumed? **NO (`[P]` + `[C]`).** For $M_{19} = 3\cdot 5\cdot 7\cdot 11\cdot 13\cdot 17\cdot 19$, $\operatorname{ord}_{M_{19}}(2) = 360$. In `p3_exact_verify_and_farey.py`, we explicitly construct a **Balanced Sturmian rational-cycle countermodel** with $a_t \in \{1, 361\}$, $K = 1.2698 \times 10^{34}$, $m_{\mathrm{spikes}} = 2.0632 \times 10^{31} \gg 92$ (Hercher), $\Delta(w) \approx 358.4$, maximum $a=1$ run $616$, and $\log_2 x_{\min} \approx 97.88$ ($\gg 71$ Barina and $\ll 1620.0$ Rhin):
- Setting $x_t \equiv -1 \pmod{M_{19}}$ satisfies EVERY mod-$M_{19}$ constraint of `SG`, `Cunn3`, and `LTwin`;
- Setting $x_0 \equiv 1 \pmod 5$, $x_0 \equiv -1 \pmod{M_{19}/5}$ with even $K$ alternates $1 \leftrightarrow 2 \pmod 5$ and satisfies EVERY mod-$M_{19}$ constraint of `TripletA` and `UCousin`!
Thus unconstrained $\Delta = \infty$ deterministic elimination still requires the global integrality obstruction $(2^S - 3^K) \mid C(w)$ beyond finite-modulus transfer operators.

---

## 4. Pillar 3: Carmichael Numbers — Exact Korselt Upward-Step Rigidity & Exhaustive Census (`[P]` + `[C]`)

**Theorem 6 (Exact Korselt Upward-Step Rigidity `[P]`):**
*Let $x_0$ be any Carmichael number (odd composite, squarefree, $\omega(x_0) \ge 3$, $(p-1) \mid (x_0 - 1)$ for every prime $p \mid x_0$ `[R: Korselt 1899]`), and let $x_1 = T(x_0) = (3x_0 + 1)/2^{a(x_0)}$.*
1. **Upward-Step Prime Lock ($a(x_0) = 1$):** *If $a(x_0) = 1$, then $x_0 \equiv 3 \pmod 4$. Consequently, **every** prime factor $p \mid x_0$ MUST satisfy $p \equiv 3 \pmod 4$, and $\omega(x_0) \ge 3$ MUST be odd.*
2. **Upward-Image Prime Lock ($x_1$ Carmichael):** *If $a(x_0) = 1$ and $x_1 = (3x_0+1)/2$ is also Carmichael, then $2 x_1 = 3x_0 + 1 \equiv 1 \pmod 3 \implies x_1 \equiv 2 \pmod 3$. Consequently, **every** prime factor $p \mid x_1$ MUST satisfy $p \equiv 2 \pmod 3$, and $\omega(x_1) \ge 3$ MUST be odd.*
3. **2-Step Upward & Cycle-Corner Lock:** *On any 2-step upward Carmichael chain $x_0 \xrightarrow{1} x_1 \xrightarrow{1} x_2$ (or any upward step from $x_1 \equiv 2 \pmod 3$ inside a Carmichael cycle), **every** prime factor $p \mid x_1$ MUST satisfy $p \equiv 11 \pmod{12}$ and $\omega(x_1) \ge 3$ is odd. Furthermore, **zero** 3-prime Carmichael numbers satisfy $n \equiv 3 \pmod{12}$.*

*Proof:*
- (1) If any prime $p \mid x_0$ satisfied $p \equiv 1 \pmod 4$, then $4 \mid (p-1) \mid (x_0 - 1) \implies x_0 \equiv 1 \pmod 4$, contradicting $a(x_0) = 1 \iff x_0 \equiv 3 \pmod 4$. Thus all $p_i \equiv 3 \pmod 4$, so $3 \equiv x_0 = \prod p_i \equiv (-1)^{\omega(x_0)} \pmod 4 \implies \omega(x_0)$ is odd.
- (2) Since $x_1 \equiv 2 \pmod 3$, $3 \nmid x_1$; if any $p \mid x_1$ satisfied $p \equiv 1 \pmod 3$, then $3 \mid (p-1) \mid (x_1 - 1) \implies x_1 \equiv 1 \pmod 3$, contradiction. Thus all $p_i \equiv 2 \pmod 3$, so $2 \equiv x_1 \equiv (-1)^{\omega(x_1)} \pmod 3 \implies \omega(x_1)$ is odd.
- (3) Combining (1) and (2) at $x_1$ yields $p \equiv 3 \pmod 4$ and $p \equiv 2 \pmod 3 \iff p \equiv 11 \pmod{12}$. For $n = 3 q r \equiv 3 \pmod{12}$, $r - 1 = (3q - 1)/D$ with $D \in \{1, 2\}$: $D=1 \implies r = 3q$ composite; $D=2 \implies 2r = 3q+1$ and $(q-1) \mid (3r-1) = (9q+1)/2 \implies (q-1) \mid 10 \implies q = 11, r = 17$, giving $561 \equiv 9 \pmod{12} \neq 3$. $\square$

### Exhaustive Pinch Korselt Census $\le 10^{10}$ & Exact Global $11 \pmod{12}$ Minimum (`p2_carmichael_and_gate0.c`, `[C]`)

- **OEIS A055553 Exact Match (`[C]`):** $\le 10^6$: `43`; $\le 10^7$: `105`; $\le 10^8$: `255`; $\le 10^9$: `646`; $\le 10^{10}$: **`1,547`** Carmichael numbers (`0` violations of Theorem 6).
- **Extreme Modular Skew Toward Downward Steps (`[C]`):**
  - Modulo $4$: `1 mod 4`: **`1,510` (`97.608%`, $a \ge 2$ downward!)** vs `3 mod 4`: **`37` (`2.392%`, $a = 1$ upward)**.
  - Modulo $3$: `0 mod 3`: `20`; `1 mod 3`: **`1,510` (`97.608%`)**; `2 mod 3`: **`17` (`1.099%`)**.
  - Modulo $12$: `1`: `1,473`; `3`: **`0`**; `5`: `17`; `7`: `37`; `9`: `20`; `11`: **`0`**.
  - Exponent $a(n) = v_2(3n+1)$ distribution: $a=1$: `37`; $a=2$: `1,264`; $a=3$: `116`; $a=4$: `63`; $a=5$: `28`; $a \ge 6$: `39`.
- **Zero Carmichael $\to$ Carmichael Transitions $\le 10^{10}$ (`[C]`):** Testing all `1,547` Carmichael numbers $\le 10^{10}$ under `3x+1`, `3x-1`, `3x+5`, and `5x+1` finds **`0 / 0 / 0 / 0` transitions** to another Carmichael number!
- **Exact Global Smallest Examples (independently audited in `p3_exact_verify_and_farey.py`, `[P]` + `[C]`):**
  - Smallest $n \equiv 2 \pmod 3$: **$2{,}465 = 5 \times 17 \times 29$** ($n \equiv 5 \pmod{12}$).
  - Smallest $n \equiv 3 \pmod 4$: **$8{,}911 = 7 \times 19 \times 67$** ($n \equiv 7 \pmod{12}$).
  - **Exact global smallest $n \equiv 11 \pmod{12}$** (exhaustively searched across **all odd $\omega \ge 3$** using Theorem 6 up to $1.1 \times 10^{13}$):
    $$\mathbf{10{,}546{,}629{,}279{,}551} \;=\; 5{,}531 \times 10{,}271 \times 185{,}651 \qquad (\omega = 3, \text{ unique below } 1.1 \times 10^{13}).$$

---

## 5. Pillar 4: Gate-0 Non-Vacuity Controls (`3x-1`, `3x+5`, `5x+1`, `404` Real Cycles) & Honest Global Barrier (`[C]` + `[H]`)

### 5.1 Gate-0 Non-Vacuity Across All `404` Real Primitive `3x ± d` Cycles (`p2_carmichael_and_gate0.c`, `[C]`)

Why do our Pillar 1–2 kills NOT vacuously eliminate all Collatz-type dynamics? Scanning all **`404` primitive positive cycles** of $3x \pm d$ ($|d| \le 299$, $\gcd(d, 6) = 1$, $x_{\min} \le 200{,}000$, $K \ge 2$) plus `5x + 1` yields **rich real pure-constellation cycles** whenever $d \neq +1$ breaks the $+1$ mod-3/mod-4/mod-5 locks:

| Map | Cycle ($K$) | Exact Pure Constellation Membership (`[C]`) | Why $3x+1$ Kills It |
|---|---|---|---|
| **$3x - 1$** | **`{5, 7}`** ($K=2$) | **Pure Safe Prime** & **Pure Upper Twin** (`5` SG+Fermat+Twin; `7` Safe+Mersenne+Twin!) | Mod-12 / Mod-3 locks invert for $d = -1$ |
| **$3x + 73$** | **`{5, 11, 53, 29}`** ($K=4$) | **Pure Sophie Germain (`4`-cycle!)** (`2p+1 = 11, 23, 107, 59` all prime!) | $d = +73 \equiv 3 \pmod 5$ breaks SG mod-5 lock |
| **$3x + 7$** | **`{5, 11}`** ($K=2$) | **Pure SG**, **Pure Safe**, **Pure Lower Twin**, & **Pure Prime Triplet A**! | $d = +7 \equiv 2 \pmod 5$ breaks mod-5 & mod-12 |
| **$3x + 23$** | **`{7, 11}`** ($K=2$) | **Pure Safe Prime** & **Pure Upper Cousin** (`(3,7)`, `(7,11)`) | $d = +23 \equiv 2 \pmod 3$ breaks mod-3/mod-4 |
| **$3x + 247$** | **`{7, 67}`** ($K=2$) | **Pure Lower Cousin** & **Pure Prime Triplet B** (`(7,11,13)`, `(67,71,73)`) | $x_{\min} = 7 < 247$ bypasses $a \ge 2$ descent |
| **$3x + 5$** | **`{23, 37, 29}`** ($K=3$) | **Pure Prime** (`23` SG+Safe, `29` SG+LTwin, `37` prime) | $d = +5$ breaks mod-3 parity |
| **$5x + 1$** | **`{13, 33, 83}`**, **`{17, 43, 27}`** | Contains SG+Safe (`83`), Fermat+LTwin+UCousin (`17`), UTwin+LCousin (`43`) | Non-$3x+1$ multiplier |

Across all `404` primitive $3x \pm d$ cycles: **`27` pure prime**, **`3` pure Sophie Germain**, **`3` pure Safe**, **`1` pure Lower Twin**, **`3` pure Upper Twin**, **`6` pure Twin (either side)**, **`2` pure Lower Cousin**, **`1` pure Upper Cousin**, **`1` pure Triplet A**, **`1` pure Triplet B**, `0` pure Proth, and `0` pure Carmichael.

### 5.2 Honest Global Barrier (`[H]`)

Prime constellations and Carmichael numbers occupy **zero-density thin subsets** of $\mathbb{Z}_{\mathrm{odd}}^+$ ($O(X / (\log X)^k)$ for prime $k$-tuples, $X^{1 - (1+o(1))\log\log\log X / \log\log X}$ for Carmichael numbers `[R: Pomerance 1981]`). In contrast, Haar-typical $3x+1$ trajectories visit generic composites at virtually every odd step (density $1 - O(1/\log X)$). Consequently, while the constellation / Korselt continent yields dramatic unconditional Zero-Rhin ($\Delta < 15.415$) and Sub-Rhin ($\Delta \le 42.0$–$105.0$) annihilations far beyond pure primes, it **cannot** obstruct generic composite cycles or the global Collatz conjecture.

---

## 6. Brutally Honest Verdict: What Survived vs. What Was Killed

### What Survived (Unconditional, Publication-Grade `[P]` + `[C]` [+ `[R]`])
1. **Complete 1-Line / 3-Line Elementary Annihilation of 15 Classical Families (`Theorem 1` `[P]`):** Zero nontrivial cycles and zero divergent orbits in Safe primes, Upper Twin primes, Lower Cousin primes, Prime Triplets Type B, Prime Quadruplets (**zero edges in $\mathbb{Z}^+$!**), Cunningham 2nd kind (both members), Mersenne (**zero edges for $n \ge 2$!**), Fermat, Proth, Cullen, Woodall, Pythagorean, inert Gaussian, splitting Eisenstein, and all Generalized Chernick Carmichael numbers $U_k(m)$.
2. **Zero-Rhin Finite-Alphabet Annihilation Beyond $\Delta_0 = 15.41$ (`Theorems 2–3` `[P]` + `[C]`):** Purely elementary, zero-Baker, zero-Rhin, zero-Barina exclusion of ALL nontrivial cycles AND ALL divergent orbits for:
   - Lower Twin primes through $\Delta < 3.415$ (6 lines mod 105!) and **$\Delta < 5.415$** ($Q=17$, Karp $\mu_{\min} = 17/5 = 3.4000$, smashing all of Regime I!);
   - Upper Cousin primes through **$\Delta < 7.415$** ($Q=13$, zero mixed SCCs);
   - Sophie Germain primes through **$\Delta < 7.415$** (6 lines mod 105 + unconditional $\le 12$-step corridor escape for all divergent orbits!) and **$\Delta < 11.415$** ($Q=17$ Karp $59/11$, $Q=19$ zero mixed SCCs!);
   - Prime Triplets Type A through **$\Delta < 11.415$** ($Q=11$, `28` states, zero mixed SCCs!);
   - Cunningham-3 chains through **$\Delta < 15.415$** ($Q=19$ Karp $5.0000$, $Q=23$ zero mixed SCCs!).
3. **First Certified Unrestricted ($\Delta = \infty$) Sub-Rhin Spectral Bounds & Universal Finite-Strip Annihilation (`Theorems 4–5` `[P]` + `[C]` + `[R]`):** Neumann-Resolvent CW proves $\overline{\beta}_{\mathrm{SG}}(\mathbb{Z}_{\ge 1}; 19) = \mathbf{1.071676}$, $\overline{\beta}_{\mathrm{TripletA}}(\mathbb{Z}_{\ge 1}; 19) = \mathbf{1.067286}$ (`1.077905` already at $Q=17$!), and $\overline{\beta}_{\mathrm{Cunn3}}(\mathbb{Z}_{\ge 1}; 19) = \mathbf{1.050358}$ — all strictly below $3^{1/14.3} = 1.0798542$ — proving **finiteness at EVERY finite $\Delta_0 < \infty$**, **ZERO cycles through $\Delta_0 = 42.0 / 50.0$ (`SG`), $43.0 / 55.0$ (`TripletA`), and $105.0 / 112.0$ (`Cunn3`)**, plus **ZERO unbounded-excursion ($\Delta = \infty$) cycles** with even `1%` bottom-corridor dwell in $[0, 15.0]$ (`SG`) or $[0, 40.0]$ (`Cunn3`).
4. **Exact Korselt Upward-Step Rigidity & Global $11 \pmod{12}$ Carmichael Minimum (`Theorem 6` `[P]` + `[C]`):** Proved all-$3 \pmod 4$, all-$2 \pmod 3$, and all-$11 \pmod{12}$ prime-factor locks; verified `1,547` Carmichael numbers $\le 10^{10}$ (`0` transitions, `97.61%` downward); certified exact global smallest $11 \pmod{12}$ Carmichael number **$10{,}546{,}629{,}279{,}551 = 5{,}531 \times 10{,}271 \times 185{,}651$**.

### What Was Killed (`[P]` + `[C]`)
1. **Unconstrained $\Delta(w) = \infty$ Deterministic Cycle Exclusion From Bare $\overline{\beta}_{\mathrm{CW}} < 1.0799$ — KILLED (`Section 3.4` `[P]` + `[C]`):** Explicitly constructed a Balanced Sturmian rational-cycle countermodel at $d = \operatorname{ord}_{M_{19}}(2) = 360$ ($K = 1.27 \times 10^{34}$, $\log_2 x_{\min} \approx 97.88 \gg 71$, $\Delta \approx 358.4$) surviving every mod-$M_{19}$ constraint of all five constellations. Without a finite strip $\Delta_0$ or bottom-corridor dwell $(\rho, s)$, bare $\overline{\beta} < 1.0799$ does not bypass $(2^S - 3^K) \mid C(w)$.
2. **Global $\Delta = \infty$ Zero-Rhin Karp Collapse for `TripletA` / `UCousin` via Killing $-1 \equiv 4 \pmod 5$ — KILLED (`[P]` + `[C]`):** Although $-1 \equiv 4 \pmod 5$ is forbidden for `TripletA` and `UCousin`, the bipartite 2-cycle $1 \leftrightarrow 2 \pmod 5$ preserves $a_t = 1$ runs of arbitrary length ($x_0 \equiv 2^m - 1 \pmod{2^m}, x_0 \equiv 1 \pmod 5$), pinning unrestricted $\mu_{\min}(\mathcal{G}_Q) = 1.0$ for all finite $Q$.
3. **Naïve Post-Hoc Uniform Floor on Perron Vectors for CW Certification — KILLED (`[C]`):** Adding $\epsilon \mathbf{1}$ post-hoc to a localized Perron vector $v_{\mathrm{PF}}$ pollutes $\max (Mv)/v$ at small vertices (`1.069 -> 1.096`); replaced cleanly by the exact Neumann-Resolvent iteration $v \leftarrow \mathbf{1} + \lambda^{-1} M v \ge \mathbf{1}$.
4. **Global Composite Collatz Leverage — HONESTLY ABSENT (`Section 5.2` `[H]`):** Constellations and Carmichael numbers have zero asymptotic density in $\mathbb{Z}_{\mathrm{odd}}^+$.
