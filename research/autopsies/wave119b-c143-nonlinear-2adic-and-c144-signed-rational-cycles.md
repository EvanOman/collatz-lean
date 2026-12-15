# Wave 119B Autopsy — Nonlinear $2$-Adic Isometric Shifts & Signed Rational Collatz Cycles (Continents 143–144, Tests 168–169)

> **Epistemic status:** Stage-1 verified research manuscript (`[P][C][R]`, **Candidate Dossier #37** queued for independent Stage-2 cross-model refereeing). Zero Lean code (`0` LOC). All exact-arithmetic C11/Python replay checks ran in `6.28s` total (`< 48 MB` peak RSS, `ulimit -v 240000`, `timeout 12s`), matching `9/9` output SHA-256 hashes and every manuscript table. **`Collatz.Conjecture` remains open.**

## Executive Summary

Wave 119B simultaneously investigated two orthogonal directions:
1. **Continent 143 (`Test 168`) — Anashin–Khrennikov nonlinear $2$-adic isometric deformations** $T_g(2y) = y$, $T_g(2y+1) = 3y + 2 + 2g(y)$, testing which $2$-adic shift-preserving, Haar-preserving, negative-drift, coalescing nonlinear maps still exhibit multiple positive cycles or escape.
2. **Continent 144 (`Test 169`) — Global $3x \pm d$ cycle-count divisor convolution & exponential $+d$ vs. $-d$ rational-cycle separation** across odd offsets $d = 3^e d_0$ and reduced admissible denominators $q$.

Both proposed direct proof implications stop at **Gate 0**:
- **Gate-0 kill I (C143):** Almost-sure Haar coalescence at every integral shift, exact full $2$-shift conjugacy, exact classical stopping law, and negative spatial drift $\frac{1}{2}\log_2(3/4)$ **all coexist** with multiple disjoint positive integer cycles (witnessed explicitly by both valuation perturbations $V\pm$).
- **Gate-0 kill II (C144):** An exponential power gap between *cumulative* positive and negative rational cycle totals across denominators supplies no upper bound $< S$ on exceptional words at any single large gap modulus $D = 2^S - 3^K$ (where full cancellation $D \mid Q(w)$ is needed) and says nothing about divergent orbits.

---

## Continent 143 — Nonlinear $2$-Adic Isometric Shifts (`Test 168`)

### Principal Theorems (`[P][C][R]`)

1. **Exact Isometric Full-Shift Criterion (Theorem 143.1, `[P]`):** For $T(2y+i) = f_i(y)$ on $\mathbb{Z}_2$, isometric conjugacy to the one-sided full binary shift $\iff$ $\Phi_T$ is an isometric conjugacy carrying Haar to fair Bernoulli$(1/2)$ $\iff$ both branches are isometries onto $\mathbb{Z}_2$ (compatible and permuting every $\mathbb{Z}/2^r$) $\iff$ output bit $j$ has triangular form $y_j \oplus h_j(y_0, \ldots, y_{j-1})$ $\iff$ Mahler coefficients satisfy $a_0 \in \mathbb{Z}_2$, $a_1 \in 1 + 2\mathbb{Z}_2$, and $2^{1 + \lfloor \log_2 k \rfloor} \mid a_k$ ($k \ge 2$). **Corollary:** $T_g(2y) = y$, $T_g(2y+1) = 3y + 2 + 2g(y)$ is isometrically conjugate to the full $2$-shift **if and only if $g : \mathbb{Z}_2 \to \mathbb{Z}_2$ is $1$-Lipschitz (compatible)**.
2. **Three-Odd-Return Polynomial Escape (Theorem 143.2, `[P][R: Schlickewei p-adic Subspace Theorem]`):** For $g(y) = c y(y-1)$ or $g(y) = c y^d$ ($c \ge 1, d \ge 2$), there exist $\gamma > 0$ and $N$ such that $F^3(n) \ge n^{1+\gamma}$ for all odd $n > N$ (in degree $d \ge 3$, already $F(n) \ge n^{d-1-o(1)}$). Hence bounded positive starts are dyadic multiples of finitely many odd cores ($O_{c,d}(\log X)$ through $X$), all other orbits satisfy $\log_2 T^t(n) \gg t$ and $\log_2\log_2 F^j(n) \ge \frac{j}{3}\log_2(1+\gamma) - O_n(1)$, and on all but $o(X)$ starts through $X$, $\log_2\log_2 T^t(n) \ge \alpha t$ across $0 \le t \le D_0 \log_2 X$ ($0 < \alpha < 1/(2D_0)$).
   - **Refutation of naive one-return threshold (`[P][C]`):** At $g = y(y-1)$ ($c = 1$), $3 \to 5 \to 12 \to 6 \to 3$ is a $4$-cycle and $13 \to 5$, giving $54$ nontrivial bounded starts through $10^6$; moreover infinitely many odd $n$ satisfy $F(n) < n$ along truncations of the $2$-adic root of $n^2 - n + 4$. Effective $c = 7, 9$ have only powers of $2$ bounded.
3. **Bitwise T-Function Phases & Spatial Drift Paradox (Theorem 143.3, `[P][C]`):** For compatible masks $A(y) = y \mathbin{\&} (2y)$ and $R(y) = y - A(y)$:
   - Both $A+$ and $R+$ admit **exact simple-symmetric-walk heights** $h_A(n) = \lceil \log_2(n/3) \rceil$ and $h_R(n) = \lfloor \log_2 n \rfloor$ satisfying $h(T^t n) - h(n) = 2K_t - t$ and $|\log_2(T^t n / n) - (2K_t - t)| < 1$ (all cycles balanced; zero limiting mean rate; density-1 descent below initial height) — **despite opposite-sign one-step spatial drifts**: $\mathcal{D}(A, +) \in [-0.037054, -0.036975]$ (negative) vs. $\mathcal{D}(R, +) \in [0.012095, 0.012170]$ (positive)!
   - Both $A-$ and $R-$ terminate globally in $O((1+\log_2 n)^2)$ steps (to $\{1 \leftrightarrow 2, 7\}$ for $A-$; to $\{1 \leftrightarrow 2, 3\}$ for $R-$; exact $\mathcal{D}(A, -) = -1/2$).
4. **Uniform Sublinearity Rigidity (`[P]`):** Any compatible integer-valued $g$ with $|g(n)| = o(n)$ is periodic of period $2^k$ (hence bounded).
5. **Almost-Sure Synchronous Coalescence vs. Multiple Positive Cycles (Theorem 143.4, `[P][C]`):** For **both** valuation perturbations $V\pm$ ($g(y) = \pm 2^{v_2(y)}$, $V(0) = 0$):
   - Every fixed-horizon spatial ratio satisfies $\max_{0 \le j \le t} |T^j(n)/n - 3^{K_j}/2^j| \to 0$ in probability, recovering the exact classical stopping-time law and negative spatial drift $\frac{1}{2}\log_2(3/4)$ (even bounded periodic truncations $V(y)\mathbf{1}_{v_2(y)<r}$ for $r \ge 2$ preserve multiple cycles).
   - Exposing pending alternating-suffix offsets yields a delayed-baseline Markov chain with return tail $\Pr(T_* > n) \ll n^{-1/4}$, fractional-moment tightness $E W_{T_*}^{1/10} \le \lambda^{1/10} W_0^{1/10} + O(1)$, and a reverse-BFS finite certificate (`564/564` seeds absorbed in $\le 11$ ($V+$) and $\le 12$ ($V-$) steps, `0` misses), proving **$\Pr_{x \sim \mathrm{Haar}}(\exists t \ge 0 : T^t(x) = T^t(x+h),\; K_t(x) = K_t(x+h)) = 1$ for EVERY $h \in \mathbb{Z}$** (hence $p_{\mathrm{cong}}(1) = 1$).
   - **YET** $V+$ has at least **$5$ disjoint positive cycles** (minima $1, 3, 9, 15, 33$) and $V-$ has at least **$4$ disjoint positive cycles** (minima $1, 3, 39, 771$)!

### Exact $10^6$-Start Census Across Nine Nonlinear Maps (`[C]`)

| Map | Cycles Reached | Largest / Notable Basins | Crossings |
|---|---:|---|---:|
| $V+$ | 5 | $1(2, 20), 3(6, 158514), 9(11, 464921), 15(7, 352360), 33(9, 24185)$ | 0 |
| $V-$ | 4 | $1(2, 310270), 3(1, 382019), 39(3, 167859), 771(38, 139852)$ | 0 |
| $A+$ | 9 | $1641(60, 524441), 7(8, 296779), \ldots, 14476311(18, 1)$ | 150 at $2^{4096}$ |
| $A-$ | 2 | $1(2, 892752), 7(1, 107248)$ | 0 |
| $P$ ($y(y-1)$) | 2 | $1(2, 20), 3(4, 54)$ | 999,926 at $2^{60}$ |
| $R+$ | 19 | $395(66, 746708)$; also period-$378$ cycle with $32$-digit min | 0 |
| $R-$ | 2 | $1(2, 394095), 3(1, 605905)$ | 0 |
| $J+$ | 6 | $15(25, 899880)$ | 0 |
| $J-$ | 10 | $7(4, 711280)$ | 0 |

---

## Continent 144 — Signed $3x \pm d$ Cycle Convolution & Rational Asymmetry (`Test 169`)

### Principal Theorems (`[P][C][R]`)

1. **Exact Divisor Convolution & Möbius Inversion (Theorem 144.1, `[P]`):** For $d = 3^e d_0$ with $\gcd(d_0, 6) = 1$,
   $$N_{\le L}^\epsilon(3^e d_0) = \sum_{q \mid d_0} C_{\le L}^\epsilon(q), \qquad C_{\le L}^\epsilon(d_0) = \sum_{q \mid d_0} \mu(d_0/q) N_{\le L}^\epsilon(q),$$
   holding unconditionally without cutoff in $\mathbb{N}_0 \cup \{\infty\}$ (forward) and whenever finite (inverse). Prime witnesses alone do **not** automatically imply $2^{\omega(a)}$ without realizing all divisors (witness at period $\le 6$: $C_{\le 6}^+(1) = C_{\le 6}^+(7) = C_{\le 6}^+(11) = 1$, yet $N_{\le 6}^+(77) = 3$).
2. **Elementary Negative-Chamber Sieve (Theorem 144.2, `[P]` — zero Diophantine input):** For $K/S$ in a compact subinterval of $(0, 1)$ and $G = 3^K - 2^S > 0$, exact period-$(S, K)$ contributions to $C^-(G)$ equal $\frac{\binom{S}{K}}{S}\bigl(\frac{\varphi(G)}{G} + O_A(S^{-A})\bigr)$ for every $A > 0$. Consequently, already through period $\lfloor \log_2 X \rfloor$,
   $$\liminf_{X \to \infty} \frac{\log \max_{q \le X} C^-(q)}{\log X} \ge \eta, \qquad \log\log B^-(X) \ge (\log 2 - o(1))\frac{\log\log X}{\log\log\log X},$$
   where $\rho = 1/\log_2 3$ and $\eta = H_2(\rho) = 0.9499555271883306\ldots$ (`[C]`, $\delta_0 = 1 - \eta = 0.0500444728116693\ldots$).
3. **Sharp Exponential $+d$ vs. $-d$ Rational-Cycle Separation (Theorem 144.3, `[P][R: Baker–Feldman / Lagarias]`):** For every fixed $\beta \ge 1$ and $L = \lfloor \beta \log_2 X \rfloor$, with $e_+ = 1$ and $e_- = \eta$:
   $$\sum_{q \le X} C_{\le L}^\epsilon(q) = X^{e_\epsilon + o(1)}, \qquad \max_{q \le X} C_{\le L}^\epsilon(q) = X^{e_\epsilon + o(1)}, \qquad \frac{\sum_{q \le X} C_{\le L}^+(q)}{\sum_{q \le X} C_{\le L}^-(q)} = X^{\delta_0 + o(1)},$$
   and $\limsup_{q \to \infty} \frac{\log C_{\le \beta \log_2 q}^\epsilon(q)}{\log q} = e_\epsilon$ ($\beta > 1$; also $\beta = 1$ for $-$, whereas $C_{\le \log_2 q}^+(q) \equiv 0$). The key negative upper bound reads the parity prefix of length $t$ from the cycle minimum $x$ at scale $2^t > c_5 q(1+L)^{C+1}$, where $K_t > \rho t$ forces $C_{\le L}^-(q) \ll q^\eta (1+L)^{(C+1)\eta} \log(q(2+L))$. At fixed period $S$, the slice ratio is $\Theta(\sqrt{S}\, 2^{\delta_0 S})$.
4. **Harmonic Convergence vs. Super-Polylogarithmic Divergence & Offset Averages (Theorems 144.4–144.5, `[P][R]`):**
   - **Denominator-local harmonic series:** $W_-^{\mathrm{loc}}(\infty) = \sum_{q \ge 1} C_{\le \beta \log_2 q}^-(q)/q < \infty$ with tail $X^{-\delta_0 + o(1)}$ ($\beta \ge 1$), whereas $\log\log W_+^{\mathrm{loc}}(X) \ge (\log 2 - o(1))\frac{\log\log X}{\log\log\log X}$ (growing faster than every fixed power of $\log X$, yet $X^{o(1)}$) for $\beta > 1$ (and global $W_+(X)$ even at $\beta = 1$).
   - **Cumulative odd-offset totals:** Both $A_+(X) = \sum_{d \le X \text{ odd}} N_{\le L}^+(d)$ and $A_-(X)$ have exponent **$1$** ($A_\pm(X) = X^{1+o(1)}$, $A_\epsilon(X) \asymp X W_\epsilon(X)$), with $A_-(X) = \frac{X}{2} \mathcal{H}_-(L) + O(X^{\eta + o(1)})$.

### Exact Signed Censuses (`[C]`)

- **Direct signed denominator scan** (`337` admissible $q \le 1009$, `30,732,207` starts/sign through $x \le 10^5$, `0` undecided): $\widehat{C}^+$ finds **`1,230`** cycles across all **`337`** denominators (max `52` at $q = 499$) vs. $\widehat{C}^-$ finding **`355`** cycles across **`48`** denominators (max `136` at $q = 311$, driven by the near-critical slice $3^{12} - 2^{19} = 7153 = 23 \cdot 311$). Plus leads `307–18–12` on $\widehat{C}$ and `297–148–60` on $\widehat{N}$ (`3,831` vs `2,569`).
- **Complete primitive-word census through $S \le 24$** (no height cutoff, verified against Möbius binomial identities): **`1,320,954`** plus vs. **`144,065`** minus primitive cycles (`1,180,035` vs. `122,532` uncancelled; `506` plus and `300` minus with $q \le 1009$, matching the direct census on every $(S, K, \epsilon)$ slice).

---

## Controls & Meta-Barrier Audit

All five executable controls (`3x-1`, `3x+5`, `5x+1`, carry-free $\mathbb{F}_2[z]$ masks $13, 31, 35$, and sparse $O(\log X)$ escaping rays from $27, 1009$) were replayed and verified, confirming `F0–F12-GGT`, `F-REC`, and `F-LOC`. Open `[H]` items: all-time ordinary-step double-exponential bound for quadratic maps, complete bounded-core enumeration for $g = y(y-1)$, eventual fate of the $150$ $A+$ crossings past $2^{4096}$, divergence of $V\pm$, and unrestricted convergence of $\sum_{q \ge 1} C^-(q)/q$.
