# Wave 120B Autopsy — Random-Environment Collatz & Proof Complexity of Cycle Exclusion (Continents 145–146, Tests 172–173)

> **Epistemic status:** Stage-1 verified research manuscript (`[P][C][R]`, **Candidate Dossier #39** queued for independent Stage-2 cross-model refereeing). Zero Lean code (`0` LOC). All `10/10` exact-arithmetic outputs, `12` numerical tables, `5` controls, and the manuscript regenerated cleanly in `5.77s` under `ulimit -v 240000` and `timeout 12s`. **`Collatz.Conjecture` remains open.**

## Executive Summary

Wave 120B opened and resolved two orthogonal domains:
1. **Continent 145 (`Test 172`) — Random-environment Collatz dynamics:** i.i.d. random-sign Collatz ($3x \pm 1$ with $\Pr(+1) = p \in (0, 1)$) and i.i.d. random-multiplier Collatz ($3x+1$ w.p. $1-p$, $5x+1$ w.p. $p$).
2. **Continent 146 (`Test 173`) — Communication complexity, Boolean/real degree, Walsh spectra, and Sherali–Adams / Sum-of-Squares (SOS) proof complexity** of the Collatz cycle congruence $Q(w) \equiv 0 \pmod{M}$ ($M \mid |2^S - 3^K|$).

Both proposed direct proof implications fail at **Gate 0**:
- **Gate-0 kill I (C145):** Uniform fixed-horizon power contraction fails for **every** interior sign bias $p \in (0, 1)$, and the unique stationary law $(\delta_1 + p\delta_2)/(1+p)$ has no outbound leak from $\{1, 2\}$, so its $p \uparrow 1$ / $p \downarrow 0$ limits cannot exclude remote deterministic cycles or escaping orbits (witnessed directly at $p \downarrow 0$ by $3x-1$'s cycles through $5$ and $17$).
- **Gate-0 kill II (C146):** Full-modulus communication rank can collapse to `2` or `0` while proper divisors have exponential rank $\ge 2^r - 1$, and compact Boolean flow encodings of impossible signatures admit linear-degree $\Omega(S)$ SA/SOS pseudo-solutions unless an arithmetic minimum-start inequality is imposed.

---

## Continent 145 — Random-Environment Collatz (`Test 172`)

### Principal Theorems (`[P][C][R]`)

1. **Shared-Prefix Adversarial Optimum & Impossibility of Fixed-Horizon Power Drift (Theorem A & Corollaries A1–A2, `[P][C]`):**
   - For random-sign Collatz ($r = \max(p, 1-p)$, $a = (3/2)^\theta$, $b = 2^{-\theta}$), ONE single $2$-adic residue $x \equiv s \pmod{2^t}$ ($s = -1$ for $p \ge 1/2$, $s = 1$ for $p < 1/2$) attains the exact worst-case adversarial-bit optimum $\lim_{L\to\infty}\sup_{x \ge L} \mathbb{E}_x(X_t/x)^\theta = U_t$ simultaneously across all sign histories!
   - **Corollary A1:** Contraction requires $a r + a b(1-r) < 1$, whose derivative at $\theta = 0$ is $\log 3 - (2-r)\log 2 > 0$ (since $2-r \le 3/2$ and $9 > 8$). Hence **NO interior sign bias $p \in (0, 1)$ admits uniform fixed-horizon power contraction** (nor any $V(x) = x^{\theta + o(1)}$).
   - **Corollary A2:** Any sequence of nonanticipating stopping clocks $\tau$ achieving $\mathbb{E}_{x_m}(X_\tau/x_m)^\theta \le \rho < 1$ on $x_m = 2^m + s$ MUST cross the shared prefix with positive probability $\liminf_{m\to\infty}\Pr_{x_m}(\tau > m) \ge 1 - \rho^{1/(1+\theta)}$; on the infinite signed-representative process, NO a.s.-finite clock contracts $A_\tau^\theta$.
2. **Exact Communicating-Class Collapse & Stationary Distribution (Theorem B, `[P][C][R: Doumas–Papanicolaou]`):**
   - For every $p \in (0, 1)$ on $\mathbb{N}_{>0}$, $\{1, 2\}$ is the **unique recurrent class** (closed, aperiodic, positive recurrent), with exact unique stationary probability
     $$\pi_p = \frac{\delta_1 + p\delta_2}{1 + p}$$
     (**zero stationary tail above $2$**!).
   - Every other positive integer is transient; every non-power of $2$ reaches $5$, collapsing deterministic $3x-1$'s cycles $\{5, 7, 10\}$ and $\{17, \ldots\}$ into **one single transient class** leaking via $5 \to 8$ (exact cyclic-word parametrization of all classes + capped forward/reverse class census to `262,144`).
   - Quantitative escape growth condition: on any escaping path, $\sum_j (y_j - 1)^{-c} < \infty$ a.s. ($c = -\log_{4/3}\min(p, 1-p)$), forcing $\limsup \log y_j / \log j \ge 1/c$; exponential hitting-time moments from $5$ diverge at rates $\lambda \ge -\frac{2}{3}\log(1-p)$. All-start a.s. absorption remains `[H]`.
3. **Random-Multiplier Quenched vs. Annealed Phase Diagram (Theorem C, `[P][C]`):**
   - For $3x+1$ (w.p. $1-p$) and $5x+1$ (w.p. $p$), every fixed environment $\omega$ yields a surjective $2$-adic isometry $H_{\sigma\omega}(T_{\omega_0} x) = \sigma H_\omega(x)$ preserving Haar, with exact critical threshold
     $$p_c = \frac{\log(4/3)}{\log(5/3)} = 0.563170794626324658154448752842\ldots \quad (\text{30-digit interval certified}).$$
   - **Three strictly ordered log-moment curves** ($L_{\mathrm{odd}}(q) < L_{\mathrm{cal}}(q) < L(q)$ for $0 < p < 1, q \ne 0$) separating odd-indexed reading, calendar-quenched reading, and annealed averaging — all sharing the same slope $\gamma(p)$ and the **exact intermittency window $0 < p < p_c$** where quenched slopes contract exponentially ($\gamma < 0$) while both quenched and annealed $L^1$ means grow exponentially!
   - Exact annealed supremum tail $(5z/2)^{-q_*} \le \Pr(W \ge z) \le z^{-q_*}$ with unique critical exponent $q_*(p) \in (0, 1)$ solving $1 + (1-p)3^{q_*} + p 5^{q_*} = 2^{q_*+1}$ (`24`-bit intervals at $p = 1/10, 1/4, 1/2$), exact odd-adic slope exponents $-(1-p)/2$ at $3$ and $-p/2$ at $5$, and exact 16-step first-passage & cap-32 cofactor tables.

---

## Continent 146 — Communication & Proof Complexity of Cycle Exclusion (`Test 173`)

### Principal Theorems (`[P][C][R]`)

1. **Exact Active-Label Communication Formulas & Exponential Divisor Separation (Theorems E & F, `[P][C]`):**
   - Splitting $w = (u, v)$ across $A + B = S$ bits yields $Q(u, v) = 3^{|v|} Q(u) + 2^A Q(v)$, reducing $M \mid Q(u, v)$ to equality of active labels $L(u), R(v) \pmod M$. In terms of the number $t$ of common active labels and unmatched-side indicators $a, b \in \{0, 1\}$: rank over every field $= 1$-fooling size $= 1$-cover size $= t$; exact deterministic both-output bits $= \lceil \log_2(2t + ab) \rceil$; exact zero-cover size $= \min\{j : \binom{j}{\lfloor j/2 \rfloor} \ge t\}$; exact discrepancy $= \frac{\lfloor t^2/4 \rfloor}{2t(t-1)}$ ($t \ge 2$).
   - **Theorem F (Refutation of universal full-modulus communication lower bound):** At $S = 4r, K = A = 2r, i = r$, the full modulus $|D|$ has rank **`2`** while the proper divisor $M = 4^r - 3^r$ has rank **$\ge 2^r - 1$**; at $S = 6r, K = 2r$, the full block has rank **`0`**! Exhaustively certified across all splits and all positive divisors of $|2^S - 3^K|$ for $1 \le K \le S \le 18$.
2. **Uniform Linear Boolean/Real Degree, Ballot Interpolation, & PC/NS Degrees (Lemma D & Theorem D, `[P][C]`):**
   - **Two-bases Lemma D & Theorem D:** For EVERY $M > 1$ coprime to $6$, the indicator $f_{S,M}$ has degree **$\ge \lceil \lfloor S/2 \rfloor / 3 \rceil$** on the full cube and **intrinsic degree $\ge \lceil (\min(K, S-K)-1)/4 \rceil$** on **every nonempty weight-$K$ slice** over BOTH $\mathbb{F}_2$ and $\mathbb{R}$, independent of $M$!
   - Exact integral ballot-monomial slice interpolation over every characteristic, exponential Walsh $L^1$ norm $\ge 2^{t/4}/M$ with $O(\log M \log\log M)$ pinning, explicit field separation ($\deg_{\mathbb{F}_2} = 3 < 4 = \deg_{\mathbb{R}}$ at $M = 5, K = S-4$), and exact PC/NS refutation degrees for presentation $G$ through $S = 18$ (including the two exact `PC2 = NS2 - 1` separation instances $(5, 3)$ and $(13, 3)$, plus lossless `walsh.txt` spectra and `primitive.txt` checks).
3. **Linear-Degree Sherali–Adams & Sum-of-Squares Obstruction (Theorem H, Lemma H1, & Corollary H2, `[P][C][R: Simons–de Weger]`):**
   - **Lemma H1 & Corollary H2:** Any odd-$n = 2d+1$ strict-majority-sign affine form $g = c + \sum b_i z_i = 0$ on $\{-1, 1\}^n$ is SA-feasible through level $d+1$ (infeasible at $d+2$), SOS-feasible through degree $2d$ (infeasible at $2d+2$, proved via the alternating functional $T_g$ and the invertible middle inclusion block $U_d^* U_d - U_{d-1} U_{d-1}^* = I$), and has exact $\mathbb{Q}$-PC degree $d+2$ and NS degree $n+1$.
   - **Theorem H:** Using Diophantine approximations $|2\log_2 3 - p/N| < 1/N^2$, embeds Lemma H1 directly into actual coprime **impossible** Collatz cycle signatures $(10/3)^K < 2^S < 4^K$ ($S = 18N + 2, K = 10N + 1$), proving **tight $\Theta(S)$ Sherali–Adams level and Sum-of-Squares degree** ($\Omega(S)$ lower bound matching the $S + b_x + 1$ upper bound!) on the compact Boolean prefix-flow encoding of $Q = Dx$ (even with $x \ge 3$ odd fixed!), verified explicitly on small witnesses (`S = 7, 16`) and large embeddings through `N = 665, S = 11,972`.
   - **Rotation-cut contrast:** Adding a minimum-start inequality ($2^S \le (3 + 1/x)^K$) immediately kills the hard family, separating unrotated compact flow encodings from minimum-seeded / bounded-run Simons–de Weger refutations.

---

## Controls & Meta-Barrier Audit

All five executable controls (`3x-1`, `3x+5`, `5x+1`, carry-free $\mathbb{F}_2[z]$ masks $13, 31, 35$, and sparse $O(\log X)$ escaping rays from $27, 1009$) were replayed and verified, confirming `F0–F12-GGT`, `F-REC`, and `F-LOC`. Open `[H]` items: all-start a.s. absorption and exact moment thresholds $r_*(5, p)$ for random-sign Collatz, and representation-independent proof-complexity hardness of general cycle exclusion.
