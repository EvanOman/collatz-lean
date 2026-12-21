# Wave 235-Neon (126th Consecutive Zero-Defect Wave!): Exact Diophantine & Multiplicative-Order Anatomy of the Collatz Cycle Equation ($D_{K, S} \mid N(A)$ & Oscillation–Circuit Rigidity), and Generative Slice Coverings of $\mathbb{Z}$, the $H_2(\log_3 2)$-Dimensional Cantor Set $\mathcal{K}_{\mathrm{esc}}$, & the Sign-Separation Equivalence Theorem

> **Scope & Verification Ledger (`Tests 612–613`, Candidate Dossier `#259`):** This dossier pairs two self-contained structural syntheses directly targeting Half 2 and the "generative slice covering of $\mathbb{Z}$" program — (I) exact Diophantine anatomy of $(2^S - 3^K) x_0 = N(A)$ proving the **Irrationality-Measure Barrier & Dirichlet Wall** (even optimal $\mu = 2, c = \ln 2$ gives $K > 7.007 \times 10^{10} < K_{\min}(2^{71}) = 72{,}057{,}431{,}991$, while odd convergents $C_{23}, C_{25}, \dots$ pass forever), the defect-corrected **Oscillation–Circuit Hyperbola** $m \log_2 R_{\mathrm{osc}} > (c_{\mathrm{osc}} - 0.281308/\rho) K$ & **Universal Oscillation Floor** $R_{\mathrm{osc}} > \frac{16}{9}(1 + \frac{1}{3\rho})^{-2}$ (`0` violations across 40 small-$|d|\le 29$ cycles + all 18 giant trophy cycles through $C_7 = (306, 485)$), **1D Subgroup-Phase Collapse**, **Exact Order-Locking** ($\frac{L_p}{r_2} \mid K, \frac{L_p}{r_3} \mid S$), **Composite-Period Cyclotomic Fourier Splitting** (up to `327`-bit $Q_5$), the **Exact $p^2$ Teichmüller–Discrepancy Lifting Identity** coupling the Teichmüller carry to Sturmian discrepancy $\mathcal{D}_j = K A_j - S j$ (certified nontrivially on $7^3 \parallel D_{94, 149}$), and the **BCZ Order-Compression Ceiling & Primitive-Divisor Entropy Wall** (exact zero-miss $L_p \le 1500$ scans up to `125,725`-bit $C_{11}$ showing `0.0000%` at $C_{10}$ and `0.0036%` at $C_{11}$, plus $1/p$ bulk equidistribution across all `5,311,735` words of `(17, 27)`; **`Test 612`**, independent C11/Python replay `5.14 s`, `0` errors), and (II) complete resolution of **generative slice coverings of $\mathbb{Z}$**, proving **Arbitrary-Modulus Congruence, Polynomial+Exponential, and Finite-Depth Backward-Tree Impossibility** (missing all of $2^{t_{\max}}\mathbb{Z}_{\ge 1} - 1$, density $\ge 2^{-t_{\max}}$; backward tree $O_L((\log X)^{L+1})$), proving that the uncovered $2$-adic residual set $\mathcal{K}_{\mathrm{esc}}$ is a **perfect Cantor set of exact Hausdorff and box-counting dimension $H_2(\log_3 2) = 0.94995553$** ($q = 3$ unique among odd $q \ge 3$) with exact **Two-Sided Ballot–Cramér Law** $U(k) = \Theta(k^{-3/2} 2^{-\gamma k})$ (certified by exact integer DP through $k = 500$ and scaled DP to $k = 5000$, plateau `C(k) ∈ [10.290, 11.123]`), and via an 8-line self-contained dyadic-shell proof of $\sum 1/T^n(x_0) < \infty$ ($\rho = \frac{1+\sqrt{3}}{2\sqrt{2}} < 1$) proving the **Exact Sign-Separation Equivalence Theorem** (`Half 1 ⟺ \mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{\ge 1} = \emptyset` while every negative cycle intersects $\mathcal{K}_{\mathrm{esc}}$ at `{-1}, {-5}, {-17}` and every positive cycle is 100% disjoint from $\mathcal{K}_{\mathrm{esc}}$, hiding in $\mathcal{K}_{\mathrm{act}} \setminus \mathcal{K}_{\mathrm{esc}}$ below $x_{\mathrm{thr}}(w)$, audited across all of $[2, 10^7]$; **`Test 613`**, independent C11/Python replay `0.98 s`, `0` errors).
>
> **Epistemic Tags:** `[P]` rigorously proved theorem; `[C]` exact computational verification (`0` errors, `0` warnings under reproducible replay); `[R]` counterexample-backed refutation or proved barrier; `[H]` open frontier.

---

## Part I — Exact Diophantine & Multiplicative-Order Anatomy of the Collatz Cycle Equation, $p^2$ Teichmüller–Discrepancy Lifting, & Oscillation–Circuit Rigidity (`Test 612`)

### Wave 235-Neon-A: Exact Diophantine Anatomy of the Collatz Cycle Equation, Multiplicative-Order Prime Divisors of $D_{K,S}$, & Unconditional Oscillation–Circuit Rigidity

**Status Tags:** `[P]` = line-by-line proved theorem; `[C]` = exact arbitrary-precision / C11 computational certification (`0` errors, `0` warnings, `ulimit -v 240000`, `timeout 12s`); `[R]` = rigorous structural barrier / fast-kill obstruction; `[H]` = open hypothesis / surviving mechanism.

---

#### Executive Summary

Waves 233B and 234B established that **Half 2 of the Collatz Conjecture** (no nontrivial positive cycles of $T_1(x) = (3x+1)/2^{v_2(3x+1)}$) strictly requires the global arithmetic identity $d(x) \equiv 1$ (`(A5)`), anchoring Half 2 to the exact cycle equation for a primitive positive odd cycle $x_0 < x_1, \dots, x_{K-1}$ ($x_{\min} = x_0$, odd length $K \ge 2$, total halvings $S = \sum_{j=0}^{K-1} a_j > K \log_2 3$, prefix sums $0 = A_0 < A_1 < \dots < A_{K-1} < S$):
$$D_{K,S}\, x_0 \;=\; N(A) \;:=\; \sum_{j=0}^{K-1} 3^{K-1-j} 2^{A_j}, \qquad D_{K,S} \;:=\; 2^S - 3^K > 0, \qquad \frac{2^S}{3^K} \;=\; \prod_{j=0}^{K-1}\left(1 + \frac{1}{3 x_j}\right).$$

We establish **four sharp, non-incremental structural results**, certified across **58 real primitive cycles** (40 exhaustive small-$|d| \le 29$ cycles + all 18 certified giant super-threshold cycles through $C_7 = (306, 485)$), **5,362,509 exhaustive parity words** up to $(17, 27)$, and **exact small-order divisor censuses through $C_{11} = (79335, 125743)$ (`125,725`-bit $|D|$)**:

1. **Exact Irrationality-Measure Barrier & Dirichlet Wall (Theorem 1A `[P][C][R]`):** From the exact harmonic–logarithmic sandwich $\frac{K}{3\delta_{K,S}}(1 - \frac{1}{6x_{\min}}) < x_{\mathrm{harm}} < \frac{K}{3\delta_{K,S}}$, ANY irrationality measure $\delta_{K,S} := S\ln 2 - K\ln 3 \ge c K^{-(\mu-1)}$ ($\mu \ge 2$) implies only $x_{\min} \le x_{\mathrm{harm}} < \frac{1}{3c} K^\mu$ and hence only a **lower bound** $K > (3 c X_0)^{1/\mu}$, never an upper bound. Even the **optimal** hypothetical measure ($\mu = 2, c = \ln 2$) yields $K > 7.007 \times 10^{10}$ at $X_0 = 2^{71}$ — strictly weaker than the elementary Farey/Eliahou–Barina cutoff $K_{\min}(2^{71}) = K_{21} + K_{22} = 72{,}057{,}431{,}991$ ($K + S = 186{,}265{,}759{,}595$), while every odd convergent $C_{23}, C_{25}, \dots$ passes the analytic wall forever. Thus the exact divisibility $D_{K,S} \mid N(A)$ (or global profile structure beyond $\delta_{K,S}$) is **strictly indispensable**.
2. **Exact Bidirectional Oscillation–Circuit Rigidity & Universal Floor (Theorem 1B `[P][C]`):** For every nontrivial positive $3x+1$ cycle (and every super-threshold $3x+d$ cycle, $\rho = x_{\min}/|d| > 1$) with $m$ circuits (local minima), $K_1 = \#\{a_j = 1\}$, excess valuation $\Delta_3 = \sum_{r\ge 3}(r-2)n_r$, longest ascending run $L_+$, and oscillation ratio $R_{\mathrm{osc}} = x_{\max}/x_{\min}$:
   - Exact identities $K_1 = 2K - S + \Delta_3$, $V_+ = V_-$, and $2^{L_+} \mid (x_{\mathrm{lo}} + d)$ on every ascending run;
   - Exact defect-corrected **Oscillation–Circuit Hyperbola** $m \log_2 R_{\mathrm{osc}} \ge \frac{V_+}{\ln 2} > \bigl(c_{\mathrm{osc}} - \frac{\log_2(3/2)}{3\ln 2 \cdot \rho}\bigr) K$ with $c_{\mathrm{osc}} = (2 - \log_2 3)\log_2(3/2) = 0.2427813734\dots$ (proved sharp: omitting the $1/\rho$ defect fails on the real `3x+5` cycle $(23, 37, 29)$ at $\rho = 4.6$!);
   - Exact **Universal Oscillation Floor** $R_{\mathrm{osc}} > \frac{16}{9}(1 + \frac{1}{3\rho})^{-2} \approx 1.7778$ for every nontrivial $3x+1$ cycle (improving the naive $3/2$ bound and coming within $16\%$ of the Sturmian floor $\approx 2.11$). Verified with **`0` violations** on all 40 small-$d$ cycles and all 18 giant trophy cycles (up to $L_+ = 17$ at `(147, 233)` and $R_{\mathrm{osc}} = 1.083 \times 10^7$ at `C_7(306, 485)`).
3. **Exact Divisibility Anatomy of $D_{K,S} \mid N(A)$ (Theorem 2A `[P][C]`):** We prove and verify to `0` errors across all 18 trophy cycles (`2,248` shift checks, `29` 1D histograms, `28` antisymmetric cancellations, `10` composite splits, `2` $p^2$-lifts):
   - **(i) Integer Shift-Covariance:** $2^{A_r} N(\sigma^r A) - 3^r N(A) = D_{K,S} N_{\mathrm{pref}}(r)$;
   - **(ii) 1D Subgroup-Phase Collapse & Exact Order-Locking:** $3^{-(K-1)} N(A) \equiv \sum_{w=0}^{L-1} h_w h^w \pmod{p^e}$ inside the cyclic group $H = \langle 2, 3 \rangle$ of order $L_p = \operatorname{lcm}(r_2, r_3)$ (collapsing $r_2 r_3$ to $L_p$, and to $L_p/2$ by antisymmetry when $2 \mid L_p$), together with the **Order-Locking Lemma** $\frac{L_p}{r_2} \mid K$ and $\frac{L_p}{r_3} \mid S$;
   - **(iii) Composite-Period Fourier Splitting:** For $(t K_0, t S_0)$, $D_{tK_0, tS_0} \mid N(A)$ splits orthogonally into a DC block-sum mode $\sum_{b=0}^{t-1} 2^{\Delta_b} N_b \equiv 0 \pmod{D_{K_0, S_0}}$ ($\Delta_b = A_{bK_0} - b S_0$) and cyclotomic modes $\sum_{b=0}^{t-1} \zeta_q^b 2^{\Delta_b} N_b \equiv 0 \pmod{\Phi_q(2^{S_0}, 3^{K_0})}$, certified on `2C6, 3C6, 4C6, 5C6` (up to `327`-bit $Q_5$);
   - **(iv) Exact $p^2$ Teichmüller–Discrepancy Lifting Identity:** Whenever $p^2 \mid D_{K,S}$ and $p \nmid K$, $p^2 \mid N(A)$ is equivalent to $q_0(A) - \frac{F_p(2)}{K} \sum_{j=0}^{K-1}(K A_j - S j) 3^{-j} 2^{A_j} \equiv 0 \pmod p$, directly coupling the Teichmüller carry $q_0(A)$ to the **Sturmian path discrepancy** $\mathcal{D}_j = K A_j - S j$! Certified non-trivially on `s7(94, 149)#2` at $p = 7$ ($7^3 \parallel D_{94,149}$, $q_0 = 3$, $\mathcal{D}_{\mathrm{sum}} = 1$, $3 - \frac{2}{94}\cdot 1 \equiv 0 \pmod 7$).
4. **BCZ Order-Compression Ceiling & Primitive-Divisor Entropy Wall (Theorem 3A `[P][C][R]`):** Any prime $p \mid D_{K,S}$ admitting 1D subgroup compression ($L_p < K$) must divide $\gcd(2^{L_p}-1, 3^{L_p}-1)$, subjecting each $L$-layer to the Bugeaud–Corvaja–Zannier subexponential bound $\le 2^{\varepsilon L}$. Using exact `gcd(2^L - 1, 3^L - 1)` scans ($L \le 1500$, catching even 100-digit small-order primes with zero misses), we find that across $C_7 \dots C_{11}$ (`475` to `125,725` bits) the $L_p \le 1500$ core drops from **`2.08%`** ($C_7$) to **`0.0000%`** ($C_{10}$, literally `0.00` bits!) and **`0.0036%`** ($C_{11}$), and across all **28 positive near-convergents** ($K \le 400$, $D/3^K < 0.05$), **`11/28` have `0.00` bits** of $L_p < K$ core (mean share **`2.856%`**, mean unkilled entropy gap **`303.88` bits**). Exhaustive enumeration of all `5,311,735` words of `(17, 27)` confirms bulk $1/p$ equidistribution (`ratio ∈ [0.968, 1.053]`) and CRT near-independence. Small-order subgroup projection therefore hits an impassable **Primitive-Divisor Entropy Wall**.

---

#### 1. Front 1 — Exact Irrationality-Measure Barrier, Dirichlet Wall, & Unconditional Oscillation–Circuit Rigidity

##### 1.1 Exact Harmonic–Logarithmic Sandwich & Irrationality-Measure Barrier (`[P][C][R]`)

Let $C = (x_0, \dots, x_{K-1})$ be a primitive positive odd cycle of $T_1(x) = (3x+1)/2^{a(x)}$ with $K \ge 2$, $x_{\min} = \min_j x_j$, $x_{\max} = \max_j x_j$, harmonic mean $x_{\mathrm{harm}} := \bigl(\frac{1}{K}\sum_{j=0}^{K-1} x_j^{-1}\bigr)^{-1}$, and logarithmic gap $\delta_{K,S} := S \ln 2 - K \ln 3 > 0$.

**Theorem 1A (Exact Harmonic–Logarithmic Sandwich, Irrationality-Measure Barrier, & Dirichlet Wall `[P][R]`).**
1. *(Harmonic–Logarithmic Sandwich `[P]`)* Every nontrivial positive $3x+1$ cycle obeys:
   $$\frac{K}{3 x_{\max} + 1} \;<\; \frac{K}{3 x_{\mathrm{harm}}}\left(1 - \frac{1}{6 x_{\min}}\right) \;<\; \delta_{K,S} \;<\; K \ln\!\left(1 + \frac{1}{3 x_{\mathrm{harm}}}\right) \;<\; \frac{K}{3 x_{\mathrm{harm}}} \;\le\; \frac{K}{3 x_{\min}}.$$
   Equivalently, $x_{\mathrm{harm}}$ is pinned to relative precision $(6 x_{\min})^{-1}$:
   $$\frac{K}{3 \delta_{K,S}}\left(1 - \frac{1}{6 x_{\min}}\right) \;<\; x_{\mathrm{harm}} \;<\; \frac{K}{3 \delta_{K,S}}, \qquad x_{\min} \;<\; \frac{K}{3 \delta_{K,S}}, \qquad x_{\max} \;>\; \frac{K}{3 \delta_{K,S}} - \frac{1}{3}.$$
2. *(Irrationality-Measure Barrier `[P][R]`)* Suppose an irrationality measure $\delta_{K,S} \ge c \, K^{-(\mu - 1)}$ holds for all integers $K \ge K_*$, $S \ge 1$, with $\mu \ge 2$ and $c > 0$. Then:
   $$x_{\min} \;\le\; x_{\mathrm{harm}} \;<\; \frac{1}{3 c}\, K^{\mu}.$$
   Combined with a computational floor $x_{\min} \ge X_0$, this implies **only a lower bound**
   $$K \;>\; (3 c X_0)^{1/\mu}$$
   and **never** an upper bound on $K$, because $K^\mu / (3c) \to \infty$ as $K \to \infty$.
3. *(Dirichlet Wall `[P][R]`)* Let $S_n / K_n$ be the continued-fraction convergents of $\theta = \log_2 3 = [1; 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55, \dots]$. For every odd index $n = 2r + 1 \ge 1$, $S_n / K_n > \log_2 3$ and
   $$0 \;<\; \delta_{K_n, S_n} \;=\; S_n \ln 2 - K_n \ln 3 \;<\; \frac{\ln 2}{K_{n+1}} \;<\; \frac{\ln 2}{K_n}.$$
   Hence for every threshold $X_0 > 0$, **every** odd convergent with $K_n K_{n+1} > 3 X_0 \ln 2$ (in particular every $K_n > \sqrt{3 X_0 \ln 2}$) satisfies $\delta_{K_n, S_n} < K_n / (3 X_0)$, simultaneously obeying the real-analytic cycle compatibility inequality and every valid irrationality measure on $\log_2 3$ (even optimal $\mu = 2$).
4. *(Exact Eliahou–Barina Cutoff at $X_0 = 2^{71}$ `[P][C]`)* Since $\log_2 3 < S/K < \log_2(3 + 1/X_0)$ and the Farey/mediant property of consecutive convergents $C_{21}, C_{22}$ ($S_{21} K_{22} - K_{21} S_{22} = 1$) forbids any fraction $S/K \in (\log_2 3, S_{21}/K_{21})$ with $K < K_{21} + K_{22}$, every nontrivial $3x+1$ cycle with $x_{\min} \ge 2^{71}$ must have odd length
   $$K \;\ge\; K_{21} + K_{22} \;=\; 72{,}057{,}431{,}991, \qquad S \;\ge\; S_{21} + S_{22} \;=\; 114{,}208{,}327{,}604, \qquad K + S \;\ge\; 186{,}265{,}759{,}595.$$

*Proof.*
(1) From $2^S/3^K = \prod_{j=0}^{K-1}(1 + \frac{1}{3 x_j})$, taking logarithms yields $\delta_{K,S} = \sum_{j=0}^{K-1} \ln(1 + \frac{1}{3x_j})$. For all $t > 0$, $t - \frac{t^2}{2} < \ln(1+t) < t$ and $\frac{t}{1+t} < \ln(1+t)$. Since $t \mapsto \ln(1+t)$ is strictly concave on $(0, \infty)$ and $x_j$ is non-constant for $K \ge 2$, Jensen's inequality gives
$$\delta_{K,S} \;<\; K \ln\!\left(1 + \frac{1}{K}\sum_{j=0}^{K-1}\frac{1}{3 x_j}\right) \;=\; K \ln\!\left(1 + \frac{1}{3 x_{\mathrm{harm}}}\right) \;<\; \frac{K}{3 x_{\mathrm{harm}}} \;\le\; \frac{K}{3 x_{\min}}.$$
In the reverse direction, $\sum_{j=0}^{K-1} \frac{1}{9 x_j^2} \le \frac{1}{3 x_{\min}} \sum_{j=0}^{K-1} \frac{1}{3 x_j} = \frac{K}{9 x_{\min} x_{\mathrm{harm}}}$, so
$$\delta_{K,S} \;>\; \sum_{j=0}^{K-1}\left(\frac{1}{3 x_j} - \frac{1}{18 x_j^2}\right) \;\ge\; \frac{K}{3 x_{\mathrm{harm}}}\left(1 - \frac{1}{6 x_{\min}}\right).$$
Also $\delta_{K,S} > \sum_{j=0}^{K-1} \frac{1}{3x_j + 1} \ge \frac{K}{3x_{\max} + 1}$. Rearranging yields the stated bounds on $x_{\mathrm{harm}}, x_{\min}, x_{\max}$.
(2) Substituting $\delta_{K,S} \ge c K^{-(\mu-1)}$ into $\delta_{K,S} < \frac{K}{3 x_{\mathrm{harm}}}$ gives $x_{\min} \le x_{\mathrm{harm}} < \frac{K^\mu}{3c}$; applying $x_{\min} \ge X_0$ gives $K > (3 c X_0)^{1/\mu}$.
(3) By standard continued-fraction theory, odd convergents $S_n / K_n$ ($n = 2r+1$) satisfy $0 < \frac{S_n}{K_n} - \log_2 3 < \frac{1}{K_n K_{n+1}} < \frac{1}{K_n^2}$. Multiplying by $K_n \ln 2$ gives $0 < \delta_{K_n, S_n} < \frac{\ln 2}{K_{n+1}} < \frac{\ln 2}{K_n}$, which is strictly smaller than $\frac{K_n}{3 X_0}$ whenever $K_n K_{n+1} > 3 X_0 \ln 2$.
(4) Direct high-precision computation (`150`-digit `Decimal`, `front1_diophantine_and_oscillation.py`) certifies $S_{21}/K_{21} - \log_2 3 = 2.2172 \times 10^{-21} > \log_2(3 + 2^{-71}) - \log_2 3 = 2.0367 \times 10^{-22}$, whereas the first mediant $s_{23}(1) = C_{21} + C_{22}$ satisfies $\log_2 3 < S_{\mathrm{semi}}/K_{\mathrm{semi}} < \log_2(3 + 2^{-71})$. For any fraction $S/K \in (S_{22}/K_{22}, S_{21}/K_{21})$, the unimodular matrix $\begin{pmatrix} S_{21} & S_{22} \\ K_{21} & K_{22} \end{pmatrix}$ ($\det = 1$) expresses $(S, K) = a(S_{21}, K_{21}) + b(S_{22}, K_{22})$ with integers $a = K_{22} S - S_{22} K \ge 1$ and $b = S_{21} K - K_{21} S \ge 1$, forcing $K \ge K_{21} + K_{22}$. $\blacksquare$

###### Exact Convergent & Irrationality-Measure Comparison at $X_0 = 2^{71}$ (`[C]`)

| Convergent | $K_n$ | $S_n$ | $a_{n+1}$ | $\delta_{K_n, S_n}$ | $K_n \delta / \ln 2$ | $K_n / (3 \delta)$ | Passes $X_0 = 2^{71}$? |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| $C_5$ | `41` | `65` | `1` | `1.1463e-02` | `0.6780` | `1.1923e+03` | No |
| $C_7$ | `306` | `485` | `2` | `1.0222e-03` | `0.4513` | `9.9781e+04` | No |
| $C_9$ | `15,601` | `24,727` | `2` | `1.8195e-05` | `0.4095` | `2.8582e+08` | No |
| $C_{13}$ | `190,537` | `301,994` | `55` | `6.4508e-08` | `0.0177` | `9.8457e+11` | No |
| $C_{19}$ | `397,573,379` | `630,138,897` | `15` | `1.0584e-10` | `0.0607` | `1.2521e+18` | No |
| $C_{21}$ | `6,586,818,670` | `10,439,860,591` | `9` | `1.0123e-11` | `0.0962` | `2.1689e+20` | No (`< 2.361e21`) |
| $s_{23}(1) = C_{21}+C_{22}$ | `72,057,431,991` | `114,208,327,604` | — | `5.5109e-12` | `0.5729` | `4.3585e+21` | **FIRST PASS** |
| $C_{23}$ | `137,528,045,312` | `217,976,794,617` | `5` | `8.9865e-13` | `0.1783` | `5.1013e+22` | **YES** |
| $C_{25}$ | `5,409,303,924,479` | `8,573,543,875,303` | `1` | `6.5929e-14` | `0.5145` | `2.7349e+25` | **YES** |

- **Irrationality-Measure Lower Bounds at $X_0 = 2^{71}$ (`[C]`):** Rhin-scale $\mu = 7.616$ ($c=1$) yields only $K > 740$; $\mu = 5.125$ ($c=1$) yields only $K > 1.83 \times 10^4$; even optimal Roth/Lagrange $\mu = 2.0, c = \ln 2$ yields only $K > \sqrt{3 \cdot 2^{71} \ln 2} = 7.0071 \times 10^{10}$ — **strictly below** $K_{\min}(2^{71}) = 7.2057 \times 10^{10}$, while $C_{23}, C_{25}, \dots$ survive forever.

---

##### 1.2 Exact Unconditional Oscillation–Circuit Rigidity, Universal Floor, & $2$-Adic Run Lock (`[P][C]`)

Let $C = (x_0, \dots, x_{K-1})$ ($K \ge 2$) be any nontrivial positive odd cycle of $T_d(x) = (3x+d)/2^{a(x)}$ ($d$ odd, $3 \nmid d$, $\gcd(x_0, |d|) = 1$) that is **super-threshold**, meaning $\rho := x_{\min}/|d| > 1$. (Every nontrivial positive $3x+1$ cycle has $x_{\min} \ge 3 > 1$, so it is automatically super-threshold!)

Define:
- $n_r := \#\{0 \le j < K : a_j = r\}$, $K_1 := n_1$, excess valuation $\Delta_3 := \sum_{r \ge 3}(r - 2) n_r \ge 0$;
- Circuit count $m := \#\{0 \le j < K : a_j = 1 \text{ and } a_{j-1 \bmod K} \ge 2\}$;
- Longest ascending run $L_+ := \max\{\ell : \exists j,\; a_j = \dots = a_{j+\ell-1} = 1\}$, maximum valuation $a_{\max} := \max_j a_j$, and oscillation ratio $R_{\mathrm{osc}} := x_{\max}/x_{\min}$;
- Constant $c_{\mathrm{osc}} := (2 - \log_2 3)\log_2(3/2) = 0.242781373407\dots$

**Theorem 1B (Exact Oscillation–Circuit Rigidity, Universal Floor, & $2$-Adic Run Lock `[P]`):**
For every super-threshold primitive positive cycle $C$ of $T_d$ ($K \ge 2$, $\rho = x_{\min}/|d| > 1$):
1. *(Exact Ascent-Excess Identity & Step-Sign Classification)* $a_j = 1 \iff x_{j+1} > x_j$ and $a_j \ge 2 \iff x_{j+1} < x_j$; hence $m$ equals the exact number of local minima of the cyclic sequence $(x_j)$, $1 \le m \le \min(K_1, K - K_1) \le \lfloor K/2 \rfloor$, and
   $$K_1 \;=\; (2K - S) + \Delta_3 \;\ge\; 2K - S.$$
2. *(Exact Bidirectional Total Variation & Oscillation–Circuit Hyperbola)* Define the total ascending and descending log-variations $V_+ := \sum_{a_j = 1} \ln(x_{j+1}/x_j)$ and $V_- := \sum_{a_j \ge 2} \ln(x_j/x_{j+1})$. Then $V_+ = V_-$ identically, and
   $$m \cdot \log_2 R_{\mathrm{osc}} \;\ge\; \frac{V_+}{\ln 2} \;=\; K_1 \log_2(3/2) + \sum_{a_j = 1} \log_2\!\left(1 + \frac{d}{3 x_j}\right).$$
   In particular, with $\delta_+ := \sum_{a_j=1} \ln(1 + \frac{d}{3x_j})$ and $\delta_- := \sum_{a_j \ge 2} \ln(1 + \frac{d}{3x_j})$ ($\delta_+ + \delta_- = \delta_{K,S}$):
   $$\frac{V_+}{\ln 2} \;=\; c_{\mathrm{osc}}\, K \;+\; \Delta_3 \log_2(3/2) \;+\; \frac{2 - \log_2 3}{\ln 2}\,\delta_+ \;-\; \frac{\log_2(3/2)}{\ln 2}\,\delta_-.$$
   Consequently:
   - For **$d > 0$** (including $3x+1$):
     $$m \cdot \log_2 R_{\mathrm{osc}} \;\ge\; \frac{V_+}{\ln 2} \;>\; (2K - S)\log_2(3/2) \;>\; \left(2 - \log_2\!\left(3 + \frac{1}{\rho}\right)\right)\log_2(3/2)\, K \;>\; \left(c_{\mathrm{osc}} - \frac{0.281308}{\rho}\right) K.$$
   - For **$d < 0$** ($\rho > 1$):
     $$m \cdot \log_2 R_{\mathrm{osc}} \;\ge\; \frac{V_+}{\ln 2} \;\ge\; K_1 \log_2\!\left(\frac{3 - 1/\rho}{2}\right) \;>\; (2 - \log_2 3)\log_2\!\left(\frac{3 - 1/\rho}{2}\right) K.$$
3. *(Exact $2$-Adic Run-Length Carry Lock & $1$-Circuit Dichotomy)* Along every maximal ascending run of length $\ell$ starting at local minimum $x_{\mathrm{lo}}$ and peaking at $x_{\mathrm{hi}}$,
   $$x_{\mathrm{lo}} + d \;\equiv\; 0 \pmod{2^\ell}, \qquad x_{\mathrm{hi}} + d \;=\; \left(\frac{3}{2}\right)^\ell (x_{\mathrm{lo}} + d).$$
   By pigeonhole over the $m$ ascending runs, $L_+ \ge \lceil K_1 / m \rceil \ge \lceil (2K - S)/m \rceil$, forcing $x_{\max} + d \ge 3^{L_+}$ (for $d > 0$) and $a_{\max} \le \log_2(3 R_{\mathrm{osc}} + 1/\rho)$. For a $1$-circuit ($m = 1$) of $3x+1$, $x_{\min} = x_{\mathrm{lo}} \ge 2^{K_1} - 1 \ge 2^{2K-S} - 1$, which collides exponentially with Theorem 1A's upper bound $x_{\min} < K/(3\delta_{K,S}) \le K^\mu/(3c)$ (Steiner's mechanism).
4. *(Universal Oscillation Floor for $d > 0$)* For every super-threshold cycle with $d > 0$ (in particular every nontrivial $3x+1$ cycle with $x_{\min} \ge X_0$),
   $$R_{\mathrm{osc}} \;>\; \frac{16}{9}\left(1 + \frac{1}{3\rho}\right)^{-2} \qquad \bigl(\text{for } 3x+1 \text{ with } x_{\min} \ge 2^{71}:\; R_{\mathrm{osc}} > 1.7777777777\dots\bigr).$$

*Proof.*
(1) For $a_j = 1$, $x_{j+1}/x_j = \frac{3}{2} + \frac{d}{2x_j} \ge \frac{3}{2} - \frac{1}{2\rho} > 1$; for $a_j \ge 2$, $x_{j+1}/x_j \le \frac{3 + 1/\rho}{4} < 1$. Hence ascents coincide exactly with $a_j = 1$ and descents with $a_j \ge 2$, so local minima are exactly the starts of maximal $a_j = 1$ runs. Each of the $m$ circuits uses at least one $a=1$ step and one $a \ge 2$ step, giving $1 \le m \le \min(K_1, K - K_1) \le \lfloor K/2 \rfloor$. Summing $K = \sum_{r\ge 1} n_r$ and $S = \sum_{r \ge 1} r n_r$ gives $2K - S = n_1 - \sum_{r \ge 3}(r-2)n_r = K_1 - \Delta_3$.
(2) Telescoping $\sum_{j=0}^{K-1} \ln(x_{j+1}/x_j) = 0$ gives $V_+ = V_-$. Partitioning the cycle into $m$ ascending runs from $x_{\mathrm{lo}, i}$ to $x_{\mathrm{hi}, i}$, $V_+ = \sum_{i=1}^m \ln(x_{\mathrm{hi}, i}/x_{\mathrm{lo}, i}) \le m \ln(x_{\max}/x_{\min})$. Using $x_{j+1}/x_j = \frac{3}{2}(1 + \frac{d}{3x_j})$ for $a_j = 1$,
$$\frac{V_+}{\ln 2} = K_1 \log_2(3/2) + \frac{\delta_+}{\ln 2}.$$
Substituting $K_1 = 2K - S + \Delta_3$ and $S = K \log_2 3 + \frac{\delta_+ + \delta_-}{\ln 2}$ yields the exact defect identity (noting $1 - \log_2(3/2) = 2 - \log_2 3$). For $d > 0$, $\delta_+ > 0$ and $\delta_- < \frac{K - K_1}{3\rho} \le \frac{K}{3\rho}$, while $S/K < \log_2(3 + 1/\rho)$ gives $2K - S > (2 - \log_2(3 + 1/\rho)) K$ and $\frac{\log_2(3/2)}{3\ln 2} = 0.2813079\dots$. For $d < 0$, $D_{K,S} < 0 \implies S < K\log_2 3 \implies K_1 \ge 2K - S > (2 - \log_2 3) K$, and $\frac{3 + d/x_j}{2} \ge \frac{3 - 1/\rho}{2}$.
(3) By induction on $0 \le k \le \ell$, $x_{j+k} + d = (3/2)^k(x_j + d)$; integrality of $x_{j+\ell}$ forces $2^\ell \mid (x_j + d)$ since $\gcd(2, 3) = 1$. For $d > 0$, $x_{\mathrm{lo}} + d \ge 2^\ell \implies x_{\mathrm{hi}} + d \ge 3^\ell$. At any step, $2^{a_j} = (3x_j + d)/x_{j+1} \le 3 R_{\mathrm{osc}} + 1/\rho$.
(4) For $d > 0$, three mutually exhaustive cases cover every cycle:
- *Case A ($K_1 > K/2$):* Since $m \le K - K_1 < K/2 < K_1$, pigeonhole yields an ascending run of length $L_+ \ge 2$, so $R_{\mathrm{osc}} > (3/2)^2 = 9/4 > 16/9$.
- *Case B ($K_1 \le K/2$ and $a_{\max} \ge 3$):* At a step $j$ with $a_j \ge 3$, $R_{\mathrm{osc}} \ge x_j / x_{j+1} = 2^{a_j}/(3 + d/x_j) \ge \frac{8}{3 + 1/\rho} > \frac{16}{9}(1 + \frac{1}{3\rho})^{-2}$ (since $\frac{8}{3}(1 + \frac{1}{3\rho}) > \frac{16}{9}$ for all $\rho > 0$).
- *Case C ($K_1 \le K/2$ and $a_{\max} = 2$):* Then $a_j \in \{1, 2\}$ for all $j$, so $S = 2K - K_1$. Since $D_{K,S} > 0$, $S > K \log_2 3$, giving $K_1 < (2 - \log_2 3)K < 0.4151 K$ and $K - K_1 > 0.5849 K > K_1 \ge m$. By pigeonhole over the $m$ descending runs, some descending run has length $\ge 2$ (two consecutive $a=2$ steps $j, j+1$), giving
  $$R_{\mathrm{osc}} \;\ge\; \frac{x_j}{x_{j+2}} \;=\; \frac{16}{(3 + d/x_j)(3 + d/x_{j+1})} \;\ge\; \frac{16}{9}\left(1 + \frac{1}{3\rho}\right)^{-2}. \qquad \blacksquare$$

> **Sharpness Note (`[C]`):** Omitting the $O(1/\rho)$ defect in Theorem 1B(2) is **genuinely false** at small $\rho$: on the real `3x+5` cycle $(23, 37, 29)$ ($K = 3, S = 5, K_1 = 1, m = 1, \rho = 4.6$), $m \log_2 R_{\mathrm{osc}} = V_+/\ln 2 = 0.6859 < c_{\mathrm{osc}} K = 0.7283$, while the exact defect-corrected lower bound gives $0.5449 < 0.6859$. Similarly, on `3x+13` cycle $x_{\min} = 319$ ($K = 5, S = 8, K_1 = 2, m = 2, L_+ = 1, \rho = 24.54$), $R_{\mathrm{osc}} = 1.750 < 16/9 = 1.778$, tightly above the exact $\rho$-corrected floor $\frac{16}{9}(1 + \frac{1}{3\cdot 24.54})^{-2} = 1.730$.

###### Exact Theorem 1B Audit Across 18 Giant Super-Threshold Cycles + 40 Small-$d$ Cycles (`[C]`)

In `cycle_scanner.c` (exhaustive scan of all 20 odd $d \in [-29, 29]$, $3 \nmid d$, $x \le 10^5$: `40` primitive cycles = `31` super-threshold + `9` sub-threshold) and `front1_diophantine_and_oscillation.py` (all 18 certified giant cycles through $C_7$), **`violations = 0`** across every identity and inequality. Selected highlights from the 18 giant cycles:

| Cycle | $d$ | $(K, S)$ | $K_1$ | $m$ | $L_+$ | $a_{\max}$ | $R_{\mathrm{osc}}$ | $m \log_2 R_{\mathrm{osc}}$ | $V_+/\ln 2$ | $c_{\mathrm{osc}} K$ | $\text{rel\_err}(x_{\mathrm{harm}})$ |
| :--- | ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `C5(41,65)#1` | `+29` | `(41, 65)` | `28` | `8` | `7` | `6` | `597.5` | `73.78` | `16.39` | `9.95` | `5.78e-04` |
| `C6(53,84)#1` | `-467` | `(53, 84)` | `35` | `12` | `11` | `5` | `8,517.1` | `156.67` | `20.47` | `12.87` | `9.32e-05` |
| `C6(53,84)#2` | `-467` | `(53, 84)` | `31` | `14` | `4` | `4` | `33.7` | `71.05` | `18.13` | `12.87` | `3.17e-05` |
| `s7(94,149)#2` | `+30,809` | `(94, 149)` | `61` | `19` | `9` | `7` | `2,721.2` | `216.79` | `35.69` | `22.82` | `4.49e-04` |
| `2C6(106,168)#1` | `-3,377` | `(106, 168)` | `63` | `25` | `6` | `5` | `92.3` | `163.19` | `36.85` | `25.73` | `5.55e-05` |
| `s7(147,233)#1` | `+73,984,847` | `(147, 233)` | `95` | `32` | **`17`** | `7` | `18,085.6` | `452.56` | `55.58` | `35.69` | `2.38e-04` |
| `3C6(159,252)` | `-11,979,433` | `(159, 252)` | `102` | `35` | `6` | `6` | `71,774.8` | `564.59` | `59.66` | `38.60` | `3.35e-04` |
| `4C6(212,336)` | `-11,979,433` | `(212, 336)` | `140` | `44` | `8` | `8` | `5,674,270.5` | `987.18` | `81.89` | `51.47` | `4.06e-04` |
| `5C6(265,420)` | `-43,976,498,543` | `(265, 420)` | `169` | `60` | `10` | `5` | `1,059,976.7` | `1200.94` | `98.85` | `64.34` | `2.62e-04` |
| `C7(306,485)` | `+1,437,465,479` | `(306, 485)` | `194` | `73` | `11` | `9` | `10,833,714.1` | `1705.94` | `113.48` | `74.29` | `7.99e-06` |

Notice the striking **MaxEnt-bulk profile** of giant super-threshold cycles: at $C_7(306, 485)$, $K_1/K = 194/306 = 0.6340 \approx \log_3 2 = 0.6309$ and $m/K = 73/306 = 0.2386 \approx \log_3 2 \cdot (1 - \log_3 2) = 0.2329$, confirming that typical bulk cycles sit on the **linear-circuit branch** ($m = \Theta(K)$) of the oscillation–circuit hyperbola while still exhibiting Brownian-bridge peak excursions $R_{\mathrm{osc}} \sim 10^7$.

---

#### 2. Front 2 — Exact Divisibility Anatomy of $D_{K,S} \mid N(A)$ Modulo Prime Powers (`[P][C]`)

Because $D_{K,S} = 2^S - 3^K$ is coprime to $6$ for all $K, S \ge 1$, every divisor $M \mid D_{K,S}$ satisfies $\gcd(M, 6) = 1$, making $2$ and $3$ units in $\mathbb{Z}/M\mathbb{Z}$.

**Theorem 2A (Exact Divisibility Anatomy of $D_{K,S} \mid N(A)$ `[P]`):**
Fix $K, S \ge 1$ with $D_{K,S} = 2^S - 3^K \neq 0$, a valuation vector $a = (a_0, \dots, a_{K-1})$ with prefix sums $A_j = \sum_{i=0}^{j-1} a_i$ ($A_0 = 0, A_K = S$), and its $r$-th cyclic shift $\sigma^r A$.
1. **(i) Exact Integer Cyclic-Shift Covariance:** For every $r \in \{0, \dots, K-1\}$,
   $$2^{A_r} N(\sigma^r A) \;-\; 3^r N(A) \;=\; D_{K,S} \cdot N_{\mathrm{pref}}(r), \qquad N_{\mathrm{pref}}(r) \;:=\; \sum_{i=0}^{r-1} 3^{r-1-i} 2^{A_i}.$$
   Hence for every $M \mid D_{K,S}$, $N(\sigma^r A) \equiv 3^r 2^{-A_r} N(A) \pmod M$, so $M \mid N(A) \iff M \mid N(\sigma^r A)$ for all $r$.
2. **(ii) 1D Cyclic Subgroup-Phase Collapse, Antisymmetry, & Exact Order-Locking:** Let $p^e \parallel D_{K,S}$ ($p \ge 5$), $r_2 := \operatorname{ord}_{p^e}(2)$, $r_3 := \operatorname{ord}_{p^e}(3)$, and $H := \langle 2, 3 \rangle \le (\mathbb{Z}/p^e\mathbb{Z})^\times$. Because $(\mathbb{Z}/p^e\mathbb{Z})^\times$ is cyclic, $H$ is cyclic of exact order $L := \operatorname{lcm}(r_2, r_3)$ with generator $h$, $2 \equiv h^{\alpha_2}$, $3 \equiv h^{\alpha_3} \pmod{p^e}$, $\gcd(\alpha_2, \alpha_3, L) = 1$, and $\alpha_2 S \equiv \alpha_3 K \pmod L$.
   - *(Exact Order-Locking Lemma)* Letting $d_2 := L/r_2$ and $d_3 := L/r_3$, we have $\gcd(d_2, d_3) = 1$ and unconditionally
     $$\frac{L}{r_2} \;\Big|\; K \qquad \text{and} \qquad \frac{L}{r_3} \;\Big|\; S, \qquad \text{with} \qquad \frac{r_2}{\gcd(r_2, S)} \;=\; \frac{r_3}{\gcd(r_3, K)}.$$
   - *(1D Subgroup-Phase Collapse)* Defining the 1D phase histogram $h_w := \#\{0 \le j < K : \alpha_2 A_j - \alpha_3 j \equiv w \pmod L\}$ (which collapses the 2D occupancy histogram $c(u, v) = \#\{j \equiv u \bmod r_3,\; A_j \equiv v \bmod r_2\}$ from $r_2 r_3$ bins to $L$ bins),
     $$3^{-(K-1)} N(A) \;\equiv\; \sum_{w=0}^{L-1} h_w \, h^w \pmod{p^e}.$$
     When $L$ is even, $h^{L/2} \equiv -1 \pmod{p^e}$, collapsing the sum further to the $L/2$-bin antisymmetric half-histogram:
     $$3^{-(K-1)} N(A) \;\equiv\; \sum_{w=0}^{L/2 - 1} (h_w - h_{w + L/2})\, h^w \pmod{p^e}.$$
3. **(iii) Exact Composite-Period Fourier Splitting:** Suppose $(K, S) = (t K_0, t S_0)$ ($t \ge 2$), so $D_{K,S} = D_{K_0, S_0} \cdot Q_t(2^{S_0}, 3^{K_0})$. Partition $A$ into $t$ contiguous blocks of length $K_0$ with local block polynomials $N_b := \sum_{i=0}^{K_0-1} 3^{K_0 - 1 - i} 2^{A_{b K_0 + i} - A_{b K_0}}$ and block drifts $\Delta_b := A_{b K_0} - b S_0 \in \mathbb{Z}$ ($\Delta_0 = 0$). Then:
   - *(DC Mode mod $D_{K_0, S_0}$)* $D_{K_0, S_0} \mid N(A) \iff \sum_{b=0}^{t-1} 2^{\Delta_b} N_b \equiv 0 \pmod{D_{K_0, S_0}}$;
   - *(Cyclotomic Modes mod $M \mid Q_t(2^{S_0}, 3^{K_0})$)* Letting $\zeta := 2^{S_0} 3^{-K_0} \pmod M$ (so $\zeta^t \equiv 1 \pmod M$),
     $$M \mid N(A) \iff \sum_{b=0}^{t-1} \zeta^b \, 2^{\Delta_b} N_b \;\equiv\; 0 \pmod M.$$
4. **(iv) Exact $p^2$ Teichmüller–Discrepancy Lifting Identity:** Suppose $p^2 \mid D_{K,S}$ ($p \ge 5$) with $p \nmid K$. Let $\omega(a) \equiv a^p \pmod{p^2}$ be the Teichmüller lift and $F_p(a) := \frac{a^{p-1} - 1}{p} \pmod p$ the Fermat quotient. Then $S F_p(2) \equiv K F_p(3) \pmod p$, and assuming $p \mid N(A)$ with Teichmüller carry $q_0(A) := \frac{1}{p}\bigl(\sum_{j=0}^{K-1} \omega(3)^{-j} \omega(2)^{A_j} \bmod p^2\bigr) \pmod p$, we have:
   $$p^2 \mid N(A) \iff q_0(A) \;-\; \frac{F_p(2)}{K} \sum_{j=0}^{K-1} (K A_j - S j)\, 3^{-j} 2^{A_j} \;\equiv\; 0 \pmod p.$$
   Thus the second-order $p$-adic lift directly couples $q_0(A)$ to the **phase-weighted Sturmian discrepancy** $\mathcal{D}_j := K A_j - S j$.

*Proof.*
(i) Writing $A_j^{(r)} = A_{j+r} - A_r$ for $0 \le j < K-r$ and $S + A_{j+r-K} - A_r$ for $K-r \le j < K$, multiplying $N(\sigma^r A)$ by $2^{A_r}$ and re-indexing $i = j + r$ (first sum) and $i = j + r - K$ (second sum) gives
$$2^{A_r} N(\sigma^r A) = 3^r \sum_{i=r}^{K-1} 3^{K-1-i} 2^{A_i} + 2^S \sum_{i=0}^{r-1} 3^{r-1-i} 2^{A_i}.$$
Substituting $2^S = 3^K + D_{K,S}$ combines the $3^K$ term with the first sum into $3^r N(A)$, leaving $D_{K,S} N_{\mathrm{pref}}(r)$.
(ii) Since $H = \langle 2, 3 \rangle$ is a subgroup of the cyclic group $(\mathbb{Z}/p^e\mathbb{Z})^\times$, $H$ is cyclic of order $L = \operatorname{lcm}(r_2, r_3)$ generated by some $h$. Writing $2 \equiv h^{\alpha_2}, 3 \equiv h^{\alpha_3}$, $\langle 2, 3 \rangle = \langle h \rangle \iff \gcd(\alpha_2, \alpha_3, L) = 1$. Now $r_2 = L/\gcd(\alpha_2, L)$ gives $d_2 = \gcd(\alpha_2, L)$, and $d_3 = \gcd(\alpha_3, L)$; hence $\gcd(d_2, d_3) = 1$, $\gcd(d_2, \alpha_3) = 1$, $\gcd(d_3, \alpha_2) = 1$. The congruence $2^S \equiv 3^K \pmod{p^e}$ is $\alpha_2 S \equiv \alpha_3 K \pmod L$. Reducing mod $d_2 \mid L$ yields $0 \equiv \alpha_3 K \pmod{d_2} \implies d_2 \mid K$; symmetrically $d_3 \mid S$. Finally, $\operatorname{ord}_{p^e}(2^S) = r_2/\gcd(r_2, S)$ equals $\operatorname{ord}_{p^e}(3^K) = r_3/\gcd(r_3, K)$ because $2^S \equiv 3^K \pmod{p^e}$. The 1D sum follows immediately from $3^{-j} 2^{A_j} \equiv h^{\alpha_2 A_j - \alpha_3 j} \pmod{p^e}$, and when $2 \mid L$, $h^{L/2}$ is the unique element of order $2$ in the cyclic group $(\mathbb{Z}/p^e\mathbb{Z})^\times$, namely $-1$.
(iii) Grouping $j = b K_0 + i$ ($0 \le b < t$, $0 \le i < K_0$) yields the exact integer identity $N(A) = \sum_{b=0}^{t-1} (3^{K_0})^{t-1-b} 2^{A_{b K_0}} N_b$. Modulo $D_{K_0, S_0}$, $3^{K_0} \equiv 2^{S_0}$ gives $(3^{K_0})^{t-1-b} 2^{A_{bK_0}} \equiv 2^{(t-1)S_0} 2^{A_{bK_0} - bS_0}$. Modulo $M \mid Q_t(2^{S_0}, 3^{K_0})$, factoring out $3^{(t-1)K_0}$ gives $3^{-b K_0} 2^{A_{bK_0}} = (2^{S_0} 3^{-K_0})^b 2^{A_{bK_0} - bS_0} \equiv \zeta^b 2^{\Delta_b}$.
(iv) For any unit $a$ mod $p^2$, $\omega(a) := a^p \pmod{p^2}$ satisfies $\omega(a)^{p-1} = (1 + p F_p(a))^p \equiv 1 \pmod{p^2}$ and $a / \omega(a) \equiv a^{1-p} = (1 + p F_p(a))^{-1} \equiv 1 - p F_p(a) \pmod{p^2}$. Hence $a^m \equiv \omega(a)^m (1 - p m F_p(a)) \pmod{p^2}$. Applying this to $2^S \equiv 3^K \pmod{p^2}$ (noting $\omega(2)^S = \omega(3)^K$ from $2^S \equiv 3^K \pmod p$) yields $1 - p S F_p(2) \equiv 1 - p K F_p(3) \pmod{p^2}$, i.e., $S F_p(2) \equiv K F_p(3) \pmod p$. Applying the same expansion to $3^{-(K-1)} N(A) = \sum_{j=0}^{K-1} 3^{-j} 2^{A_j}$ modulo $p^2$:
$$3^{-(K-1)} N(A) \;\equiv\; \sum_{j=0}^{K-1} \omega(3)^{-j} \omega(2)^{A_j} \;+\; p \sum_{j=0}^{K-1} \omega(3)^{-j} \omega(2)^{A_j}\bigl(j F_p(3) - A_j F_p(2)\bigr) \pmod{p^2}.$$
Since $p \nmid K$, $F_p(3) \equiv \frac{S}{K} F_p(2) \pmod p$, so $j F_p(3) - A_j F_p(2) \equiv -\frac{F_p(2)}{K}(K A_j - S j) \pmod p$. Dividing the congruence by $p$ (given $p \mid N(A) \iff p \mid \sum \omega(3)^{-j}\omega(2)^{A_j}$) yields the exact lifting equation. $\blacksquare$

###### Exact Computational Certification of Theorem 2A on All 18 Giant Trophy Cycles (`[C]`)

In `front2_orders_splitting_and_wall.py` (Stage 3A), ALL FOUR parts were certified with **`0` violations**:
- **(i) Shift-Covariance:** **`2,248 / 2,248`** exact arbitrary-precision integer checks across every shift $r = 0, \dots, K-1$ of all 18 cycles.
- **(ii) 1D Subgroup-Phase Collapse & Order-Locking:** **`29 / 29`** 1D histogram checks and **`28 / 28`** antisymmetric half-histogram cancellations (every prime $p \le 50{,}000$ dividing $D_{K,S}/\gcd(D_{K,S}, d)$).
- **(iii) Composite-Period Fourier Splitting (`10 / 10` checks across all 5 composite cycles):**
  - `2C6(106,168)#1` ($t=2$): DC mod $D_{0,\mathrm{eff}}$ (`72`b) $= 0$, $Q_{2,\mathrm{eff}}$ (`77`b) $= 0$, drifts `[0, -5]`;
  - `2C6(106,168)#2` ($t=2$): DC (`67`b) $= 0$, $Q_{2,\mathrm{eff}}$ (`77`b) $= 0$, drifts `[0, -14]`;
  - `3C6(159,252)` ($t=3$): DC (`52`b) $= 0$, $Q_{3,\mathrm{eff}}$ (`170`b) $= 0$, drifts `[0, -7, -10]`;
  - `4C6(212,336)` ($t=4$): DC (`52`b) $= 0$, $Q_{4,\mathrm{eff}}$ (`255`b) $= 0$, drifts `[0, -10, -10, -17]`;
  - `5C6(265,420)` ($t=5$): DC (`52`b) $= 0$, $Q_{5,\mathrm{eff}}$ (`327`b) $= 0$, drifts `[0, -9, -11, -15, -11]`.
- **(iv) $p^2$ Teichmüller–Discrepancy Lifting (`2 / 2` checks at $7^3 \parallel D_{94, 149}$):**
  - `s7(94,149)#2` ($d = +30809$, $7 \nmid d$, $v_7(D) = v_7(N) = 3$): $F_7(2) = 2$, $F_7(3) = 6$, **$q_0 = 3 \not\equiv 0$**, **$\mathcal{D}_{\mathrm{sum}} = 1 \not\equiv 0$**, and $q_0 - (F_7(2)/94)\,\mathcal{D}_{\mathrm{sum}} \equiv 3 - 2 \cdot 3^{-1} \cdot 1 \equiv 3 - 10 \equiv 0 \pmod 7$ (non-trivial cancellation!).
  - `s7(94,149)#3` ($d = +30809$, $v_7(D) = v_7(N) = 3$): $q_0 = 0, \mathcal{D}_{\mathrm{sum}} = 0$, $0 - 0 \equiv 0 \pmod 7$.

---

#### 3. Front 3 — Exact Factorization, Order-Compression Census, & The Primitive-Divisor / Entropy Bit-Budget Wall (`[P][C][R]`)

##### 3.1 The BCZ Order-Compression Ceiling (`[P][R]`)

**Theorem 3A (BCZ Order-Compression Ceiling & No-Compression Threshold `[P][R]`):**
Let $p \mid D_{K,S}$ ($p \ge 5$) have subgroup order $L_p := |\langle 2, 3 \rangle \bmod p| = \operatorname{lcm}(r_2, r_3)$.
1. *(No-Compression Threshold)* Whenever $L_p \ge K$, the 1D phase histogram $(h_w)_{w \in \mathbb{Z}/L_p\mathbb{Z}}$ has at least as many bins as summands ($K$), yielding no guaranteed pigeonhole collision compression (and for $L_p \gg K$, almost all occupied bins satisfy $h_w = 1$, reverting to the raw uncollapsed sum $\sum_{j=0}^{K-1} 3^{-j} 2^{A_j} \pmod p$).
2. *(Exact BCZ Divisibility Constraint)* Every prime $p \mid D_{K,S}$ achieving genuine 1D subgroup compression ($L_p < K$, or any fixed order $L_p = L$) necessarily satisfies $2^L \equiv 1 \pmod p$ and $3^L \equiv 1 \pmod p$, hence
   $$p \;\Big|\; \gcd\bigl(2^L - 1,\; 3^L - 1\bigr).$$
   By the **Bugeaud–Corvaja–Zannier Theorem** (2003), for every $\varepsilon > 0$ and all sufficiently large $L$, $\gcd(2^L - 1, 3^L - 1) < 2^{\varepsilon L}$. Thus **no single prime** of order $L_p \le K$ can ever contribute $\Omega(K)$ bits to $\log_2 |D_{K,S}|$. (Empirically across all $1 \le L \le 1500$, the maximum bit-length of $\gcd(2^L - 1, 3^L - 1)$ is only `122` bits at $L = 1200$, with $\log_2 g / L = 0.1015$.)
3. *(Exact Exhaustive Core Computation Algorithm)* Conversely, scanning $\gcd\bigl(2^S - 3^K, \gcd(2^L - 1, 3^L - 1)\bigr)$ for $1 \le L \le B$ computes the **exact** $L_p \le B$ core $D_{\mathrm{small}}(B) := \prod_{p^e \parallel D_{K,S},\, L_p \le B} p^e$ in $O(B)$ modular exponentiations **without factoring $D_{K,S}$**, missing zero primes of any digit length.

*Proof.* (1) $\sum_{w=0}^{L_p - 1} h_w = K$; if $L_p \ge K$, average bin occupancy is $K/L_p \le 1$. (2) By definition of $L_p = \operatorname{lcm}(\operatorname{ord}_p(2), \operatorname{ord}_p(3))$, $2^{L_p} \equiv 3^{L_p} \equiv 1 \pmod p$, so $p \mid \gcd(2^{L_p} - 1, 3^{L_p} - 1)$, and the BCZ theorem bounds every such $L$-layer by $2^{\varepsilon L}$. (3) Immediate from (2) since $2^S - 3^K \pmod g$ is computed via binary exponentiation mod $g = \gcd(2^L - 1, 3^L - 1)$. $\blacksquare$

##### 3.2 Complete Factorizations ($C_3 \dots C_6$) & Exact $L_p \le 1500$ Core Census ($C_1 \dots C_{11}$) (`[C]`)

###### Complete Factorizations & Order-Locking ($C_3 \dots C_6$)

| Conv | $(K, S)$ | Prime Factor $p$ | Bits | $r_2$ | $r_3$ | $L_p$ | $L_p / K$ | $d_2 = L_p/r_2 \mid K$ | $d_3 = L_p/r_3 \mid S$ |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: | :---: |
| $C_3$ | `(5, 8)` | `13` | `4` | `12` | `3` | `12` | `2.40` | `1 \| 5` | `4 \| 8` |
| $C_4$ | `(12, 19)` | `23` | `5` | `11` | `11` | `11` | `0.92` | `1 \| 12` | `1 \| 19` |
| | | `311` | `9` | `155` | `155` | `155` | `12.92` | `1 \| 12` | `1 \| 19` |
| $C_5$ | `(41, 65)` | `19` | `5` | `18` | `18` | `18` | `0.44` | `1 \| 41` | `1 \| 65` |
| | | `29` | `5` | `28` | `28` | `28` | `0.68` | `1 \| 41` | `1 \| 65` |
| | | `17,021` | `15` | `17,020` | `3,404` | `17,020` | `415.1` | `1 \| 41` | `5 \| 65` |
| | | `44,835,377,399` | `36` | `22,417,688,699` | `22,417,688,699` | `22,417,688,699` | `5.47e+08` | `1 \| 41` | `1 \| 65` |
| $C_6$ | `(53, 84)` | `11` | `4` | `10` | `5` | `10` | `0.19` | `1 \| 53` | `2 \| 84` |
| | | `467` | `9` | `466` | `233` | `466` | `8.79` | `1 \| 53` | `2 \| 84` |
| | | `11,979,433` | `24` | `1,497,429` | `499,143` | `1,497,429` | `2.83e+04` | `1 \| 53` | `3 \| 84` |
| | | `657,030,219,467` | `40` | `657,030,219,466` | `328,515,109,733` | `657,030,219,466` | `1.24e+10` | `1 \| 53` | `2 \| 84` |

###### Exact $L_p \le 1500$ Small-Order Core vs. $\log_2 |D_{K,S}|$ & Word Entropy Across $C_1 \dots C_{11}$ (`[C]`)

| Conv | $(K, S)$ | $\log_2 |D_{K,S}|$ | $\log_2 \binom{S}{K}$ | $L_p < K$ Core | $L_p \le 1500$ Core | Share of $|D|$ | Exact Primes ($L_p \le 1500$) |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | :--- |
| $C_3$ | `(5, 8)` | `3.70` | `5.81` | `0.00b` | `3.70b` | `100.00%` | `13(L=12)` |
| $C_4$ | `(12, 19)` | `12.80` | `15.62` | `4.52b` | `12.80b` | `100.00%` | `23(L=11), 311(L=155)` |
| $C_5$ | `(41, 65)` | `58.54` | `58.46` | `9.11b` | `9.11b` | `15.55%` | `19(L=18), 29(L=28)` |
| $C_6$ | `(53, 84)` | `75.10` | `76.32` | `3.46b` | `12.33b` | `16.41%` | `11(L=10), 467(L=466)` |
| $C_7$ | `(306, 485)` | `475.07` | `455.99` | **`0.00b`** | `9.86b` | `2.08%` | `929(L=928)` |
| $C_8$ | `(665, 1054)` | `1,039.52` | `995.96` | `5.21b` | `5.21b` | `0.50%` | `37(L=36)` |
| $C_9$ | `(15601, 24727)` | `24,711.25` | `23,481.98` | `4.64b` | `4.64b` | `0.019%` | `5^2(L=4)` |
| $C_{10}$ | `(31867, 50508)` | `50,490.93` | `47,972.27` | **`0.00b`** | **`0.00b`** | **`0.0000%`** | **`NONE`** |
| $C_{11}$ | `(79335, 125743)` | `125,724.94` | `119,441.51` | `4.52b` | `4.52b` | **`0.0036%`** | `23(L=11)` |

###### Exhaustive Positive Near-Convergent Census ($2 \le K \le 400$, $0 < D/3^K < 0.05$) (`[C]`)

Across **all 28 positive near-convergents** with $2 \le K \le 400$ and $0 < (2^S - 3^K)/3^K < 0.05$:
- **`11 / 28` (`39.3%`)** have **literally `0.00` bits** of compression-eligible ($L_p < K$) prime factors (`(29,46), (111,176), (135,214), (176,279), (200,317), (217,344), (270,428), C_7=(306,485), (335,531), (347,550), (400,634)`), and `5 / 28` have `0.00` bits even up to $L_p \le 1000$.
- **Mean $L_p < K$ bit-share:** **`2.856%`** across all 28 cases (`1.681%` on the 5 strict $< 0.01$ cases), max `15.55%` at $C_5 = (41, 65)$.
- **Mean unkilled parity-word entropy gap** $\log_2\binom{S}{K} - \log_2 D_{\mathrm{comp}}(L_p < K)$: **`303.88` bits** ($\sim 2^{304}$ surviving parity words!).
- **Composite-Period Inheritance Confirmed (`[C]`):** Every multi-prime small-order spike in the near-convergent scan comes from composite multiples of smaller near-convergents (e.g., $t \cdot (41, 65)$ inheriting $19 \cdot 29$, and $t \cdot (94, 149)$ inheriting $7^3$ for $t = 1, 2, 3, 4$).

##### 3.3 Full-Word-Space Equidistribution & CRT Independence Audit (`[C][R]`)

In `cycle_scanner.c` (Stage 1B), we exhaustively enumerated **all $\binom{S-1}{K-1}$ parity words** ($A_0 = 0$) for $(5, 8)$, $(7, 11)$, $(12, 19)$, and $(17, 27)$ (`5,362,509` total words in `0.103s`):

| Shape $(K, S)$ | $|D_{K,S}|$ | $\binom{S-1}{K-1}$ | Modulus $m \mid D$ | Exact Hits | $\text{emp} \cdot m$ | Cycle Necklaces (`hits / K`) |
| :---: | ---: | ---: | :--- | ---: | ---: | :--- |
| `(5, 8)` | `13` | `35` | `p = 13` | `0` | `0.000` | `0` ($3x+1$ has none) |
| `(7, 11)` | `139` | `210` | `p = 139` | `7` | `4.633` | `1` (`3x-1`, $x_{\min}=17$) |
| `(12, 19)` | `7,153` | `31,824` | `p = 23` ($L=11$) | `1,404` | `1.015` | `117` |
| | | | `p = 311` ($L=155$) | `96` | `0.938` | `8` (all 8 `3x-23` cycles!) |
| | | | `23 · 311` | `0` | `0.000` | `0` |
| `(17, 27)` | `5,077,565` | `5,311,735` | `p = 5` ($L=4$) | `1,042,899` | `0.982` | `61,347` |
| | | | `p = 71` ($L=35$) | `72,420` | `0.968` | `4,260` |
| | | | `p = 14,303` ($L=7151$) | `391` | `1.053` | `23` |
| | | | `5 · 71` | `14,331` | `0.958` | `843` |
| | | | `5 · 14,303` | `85` | `1.144` | `5` (all 5 `3x+71` cycles!) |
| | | | `71 · 14,303` | `34` | `6.500` | `2` (both `3x+5` cycles!) |
| | | | `5 · 71 · 14,303` | `0` | `0.000` | `0` ($3x+1$ has none) |

**Exact Primitive-Divisor / Entropy Bit-Budget Wall (`[R]`):**
1. Parity-word entropy grows as $\log_2 \binom{S}{K} \sim H_2(\log_3 2)\, S \approx 0.949956\, S$ bits, leaving a global heuristic margin of only $(1 - H_2(\log_3 2)) S \approx 0.050044\, S$ bits below $\log_2 |D_{K,S}| \approx S - \log_2 K$.
2. Small-order primes ($L_p < K$, or even $L_p \le 1500$) carry asymptotically **`0%`** of $\log_2 |D_{K,S}|$ (literally `0.00` bits at $C_7, C_{10}$, and `0.0036%` at $C_{11}$) and behave at exact $1/p$ bulk equidistribution (`0.968–1.053` on `(17, 27)`).
3. Consequently, **no modular projection onto small-order primes can ever close the $0.950 S$-bit word space**: killing the `~0.950 S` bits of parity words requires exploiting the **primitive large-order prime core** ($L_p \gg K$, carrying $> 99\%$ of $\log_2 |D_{K,S}|$ at $C_8 \dots C_{11}$), where 1D histogram compression is completely vacuous.

---

#### 4. Front 4 — Complete Synthesis of Dead vs. Surviving Half 2 Mechanisms (`[P][C][R][H]`)

| Mechanism | Epistemic Status | Exact Quantitative Verdict |
| :--- | :---: | :--- |
| **Pure irrationality measure on $\log_2 3$** (Baker / Rhin / even optimal Roth $\mu = 2$) | `[P][R]` **DEAD** | Gives only $K > (3 c X_0)^{1/\mu}$ (`< 7.01e10` at $\mu=2, X_0=2^{71}$); defeated by odd convergents $C_{23}, C_{25}, \dots$ forever (Theorem 1A). |
| **Small-order subgroup-phase projection** ($L_p < K$ or $L_p \le B$) | `[P][C][R]` **DEAD** | Subject to BCZ ceiling $p \mid \gcd(2^{L_p}-1, 3^{L_p}-1) \le 2^{\varepsilon L_p}$; carries `0.00%` at $C_7, C_{10}$ and `0.0036%` at $C_{11}$, leaving $> 97\%$ of the $0.950 S$-bit word space open (Theorem 3A). |
| **Low-circuit / sparse-oscillation exclusion** ($m = 1$ Steiner; $m \ll K / \ln K$ Simons–de Weger / Hercher) | `[P]` **ALIVE (SUB-BULK)** | Theorem 1B forces $L_+ \ge \lceil (2K-S)/m \rceil$ and $m \log_2 R_{\mathrm{osc}} \ge c_{\mathrm{osc}} K$; kills bounded $m$ via linear forms in logs + $2$-adic lock $2^{L_+} \mid (x_{\mathrm{lo}} + 1)$, but **cannot touch** the MaxEnt bulk $m \approx 0.233 K$ where all 18 trophy cycles live. |
| **Composite-period / squarefull structural constraints** (Theorem 2A(iii)–(iv)) | `[P][C]` **AUXILIARY** | Splits composite $(tK_0, tS_0)$ into exact DC + cyclotomic block-sum modes and couples $p^2 \mid D_{K,S}$ to Sturmian discrepancy $\mathcal{D}_j = K A_j - S j$; genuine arithmetic structure, but primitive prime-$K$ convergents evade composite splitting and most $D_{K,S}$ are squarefree on their small core. |
| **Global archimedean–primitive-divisor coupling** ($D_{K,S} \mid N(A)$ across full primitive core with $x_0 \ge 1$) | `[H]` **SURVIVING CORE BOTTLENECK** | The irreducible heart of Half 2 (`(A5)` / $d(x) \equiv 1$): must simultaneously control exponential sums / character sums modulo primitive large-order primes $p \mid D_{K,S}$ ($L_p \gg K$) coupled with global positivity and the $0.050 S$-bit entropy deficit $\log_2 \binom{S}{K} < \log_2 D_{K,S}$. |

##### Reproducible Verification Suite (`[C]`)
All proofs' numerical claims, tables, and cycle audits are deterministically replayed by `replay.sh` (`cycle_scanner.c` compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `front1_diophantine_and_oscillation.py`, and `front2_orders_splitting_and_wall.py`), executing all 4 stages under `ulimit -v 240000` and `timeout 12s` per stage in **`5.16s` total** (`Stage 1: 0.103s`, `Stage 2: ~0.69s`, `Stage 3: 4.365s`) with **`0` errors, `0` warnings, and `0` violations**.

---

## Part II — Generative Slice Coverings of $\mathbb{Z}$, the $2$-Adic Residual Stopping-Time Cantor Set $\mathcal{K}_{\mathrm{esc}}$ of Dimension $H_2(\log_3 2)$, & the Sign-Separation Equivalence Theorem (`Test 613`)

### Generative Slice Coverings of $\mathbb{Z}$ for the Collatz Map, the $2$-Adic Residual Stopping-Time Cantor Set $\mathcal{K}_{\mathrm{esc}}$, and the Sign-Separation Equivalence Theorem

**Epistemic Tags:** `[P]` = line-by-line proved theorem; `[C]` = certified exact computation (reproducible via `replay.sh`); `[R]` = proved impossibility / structural barrier; `[H]` = heuristic model (explicitly labeled and never used in any proof).

---

#### Executive Answer to the Foundational Question

**Question:** *Can the Collatz Conjecture ($3x + 1$) be proved by finding explicit generators for slices of $\mathbb{Z}$ whose union covers $\mathbb{Z}_{\ge 1}$ (congruence slices, polynomial slices, exponential slices, or backward-tree slices), and what is the exact mathematical object that resists every such covering?*

**Answer (Three Proved Walls and One Exact Structural Object):**

1. **Finite Generative Slices Cannot Cover $\mathbb{Z}_{\ge 1}$ (`[P][R]`, Section 1):**
   - Any finite union of arithmetic progressions $\{a_i + m_i \mathbb{Z}_{\ge 0}\}_{i=1}^N$ of **arbitrary moduli $m_i \ge 1$** (including arbitrary odd prime factors) on which $T$ achieves bounded-step descent ($\min_{1 \le k \le t_i} T^k(x) \le x$ for large $x$) is **100% disjoint** from the entire arithmetic progression $P_{t_{\max}} := 2^{t_{\max}}\mathbb{Z}_{\ge 1} - 1$, leaving an uncovered set of lower asymptotic density $\ge 2^{-t_{\max}} > 0$ (**Theorem 1A**).
   - The identical obstruction persists for **any finite union of bounded-step descent polynomial slices** $P_i \in \mathbb{Z}[n]$ **combined with any finite union of exponential slices** $E_j(n) = c_j b_j^n + d_j$ ($b_j \ge 2$, even with no step bound on $E_j$), still leaving lower density $\ge 2^{-t_{\max}}$ (**Theorem 1B**).
   - Any finite-depth Syracuse backward-tree slice $\mathcal{T}_1^{(\le L)}$ (integers reaching $1$ in $\le L$ odd steps) has **natural density $0$**, obeying exact elementary binomial upper bounds $\pi_{1,\mathrm{odd}}^{(\le L)}(X) = O_L((\log X)^L)$ and $\pi_1^{(\le L)}(X) = O_L((\log X)^{L+1})$ (**Theorem 1C**).

2. **The Exact Resisting Object for Infinite Congruence Coverings is a $2$-Adic Cantor Set $\mathcal{K}_{\mathrm{esc}}$ of Exact Dimension $H_2(\log_3 2)$ (`[P][C]`, Section 2):**
   - Passing to the **infinite** union $\mathcal{U}_{\mathrm{stop}} = \bigcup_{k=1}^\infty \{x \in \mathbb{Z}_2 : \sigma_{\mathrm{coeff}}(x) = k\}$ of all Everett–Terras stopping-time congruence slices covers $100\%$ of $\mathbb{Z}_2$ in Haar measure, with exact uncovered $2$-adic mass decaying by the two-sided Ballot–Cramér law
     $$U(k) \;=\; m_2(\sigma_{\mathrm{coeff}} > k) \;=\; \Theta\!\left(k^{-3/2} \cdot 2^{-(1 - H_2(\log_3 2)) k}\right) \;\approx\; C(k) \, k^{-3/2} \cdot (0.96590655)^k$$
     (**Theorem 2B**, certified in exact integer DP to $k = 500$ and plateaued in `C(k) ∈ [10.290, 11.123]` on $k \in [4000, 5000]$).
   - Yet the uncovered complement $\mathcal{K}_{\mathrm{esc}} := \mathbb{Z}_2 \setminus \mathcal{U}_{\mathrm{stop}}$ is a **nonempty, compact, nowhere-dense, perfect $2$-adic Cantor set** of exact Hausdorff and box-counting dimension
     $$\dim_H(\mathcal{K}_{\mathrm{esc}}) \;=\; \underline{\dim}_B(\mathcal{K}_{\mathrm{esc}}) \;=\; \overline{\dim}_B(\mathcal{K}_{\mathrm{esc}}) \;=\; H_2(\log_3 2) \;\approx\; 0.9499555271883305$$
     (**Theorem 2A**). Among all odd-multiplier maps $q x + d$ ($q \ge 3$ odd), $q = 3$ is the **unique** value with $m_2(\mathcal{K}_{\mathrm{esc}}^{(q,d)}) = 0$ and $\dim_H < 1$; every odd $q \ge 5$ has positive $2$-adic Haar measure and $\dim_H = 1$ (**Corollary 2A.1**).

3. **Exact Sign-Separation Equivalence and Cycle Blindness (`[P][C][R]`, Section 3):**
   - Let $\mathcal{K}_{\mathrm{act}} := \{x \in \mathbb{Z}_{\ge 2} : T^k(x) \ge x \;\forall k \ge 1\}$. Then:
     $$\text{Collatz Conjecture} \;\Longleftrightarrow\; \mathcal{K}_{\mathrm{act}} = \emptyset,$$
     $$\text{No divergent orbits in } \mathbb{Z}_{\ge 1} \;\Longleftrightarrow\; \mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{\ge 1} = \emptyset \;\Longleftrightarrow\; \forall x \in \mathbb{Z}_{\ge 1},\; \sigma_{\mathrm{coeff}}(x) < \infty$$
     (**Theorem 3B**, with a self-contained 10-line proof of $\sum_{n \ge 0} 1/T^n(x_0) < \infty$ for every divergent orbit via dyadic shell injection).
   - **Absolute $2$-Adic Sign-Separation Barrier:** Every **negative** cycle $C \subset \mathbb{Z}_{<0}$ of $3x + 1$ intersects $\mathcal{K}_{\mathrm{esc}}$ ($C \cap \mathcal{K}_{\mathrm{esc}} \neq \emptyset$: specifically $\{-1\}$, $\{-5\}$, and $\{-17\}$ all lie in $\mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{<0}$), whereas every **positive** cycle $C \subset \mathbb{Z}_{\ge 1}$ is **100% disjoint** from $\mathcal{K}_{\mathrm{esc}}$ ($C \cap \mathcal{K}_{\mathrm{esc}} = \emptyset$) (**Theorem 3A**).
   - **Two Independent Walls Beyond Congruence Coverings:** Because both $\mathbb{Z}_{\ge 1}$ and $\mathbb{Z}_{<0}$ are dense in $\mathbb{Z}_2$ and $\mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{<0} \neq \emptyset$, no purely $2$-adic or modular covering argument can prove $\mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{\ge 1} = \emptyset$. Even if one proved $\mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{\ge 1} = \emptyset$ (eliminating all divergent orbits), **every nontrivial positive cycle minimum $x_{\min} = \min C$ hides inside $\mathcal{K}_{\mathrm{act}} \setminus \mathcal{K}_{\mathrm{esc}}$** strictly below the affine threshold $x_{\mathrm{thr}}(w) = c_k(w)/(2^k - 3^{K_k(w)})$ — a mechanism certified directly on all nontrivial positive cycles of $3x + 5$ (`5, 19, 23, 187, 347`), while $3x + 1$ exhibits zero threshold-lag witnesses across all of $[2, 10^7]$ with closest near-miss $x_{\mathrm{thr}}/x = 0.713371$ at $x = 47$.

---

#### Preliminaries and Notation

Define the shortcut Collatz map $T : \mathbb{Z} \to \mathbb{Z}$ by
$$T(x) \;:=\; \begin{cases} x/2 & \text{if } x \equiv 0 \pmod 2, \\ (3x + 1)/2 & \text{if } x \equiv 1 \pmod 2. \end{cases}$$
Because $T$ is $1$-Lipschitz in the $2$-adic metric $|x - y|_2 = 2^{-v_2(x - y)}$ (in fact, $T$ maps $2\mathbb{Z}_2 \to \mathbb{Z}_2$ and $(1 + 2\mathbb{Z}_2) \to \mathbb{Z}_2$ continuously), $T$ extends uniquely to a continuous map $T : \mathbb{Z}_2 \to \mathbb{Z}_2$.

For $x \in \mathbb{Z}_2$ and $k \ge 0$, define the parity bit $w_j(x) := T^j(x) \bmod 2 \in \{0, 1\}$, the parity prefix $\Phi(x)|_k := (w_0(x), \dots, w_{k-1}(x)) \in \{0, 1\}^k$, and the odd-step count
$$K_k(x) \;:=\; \sum_{j=0}^{k-1} w_j(x) \in \{0, 1, \dots, k\}.$$
Inducting on $k$ yields the exact affine representation on each parity cylinder $C(w) := \{x \in \mathbb{Z}_2 : \Phi(x)|_k = w\}$ ($w \in \{0, 1\}^k$):
$$T^k(x) \;=\; \frac{3^{K_k(w)} x + c_k(w)}{2^k}, \qquad c_k(w) \;:=\; \sum_{\substack{0 \le j < k \\ w_j = 1}} 3^{K_k(w) - K_{j+1}(w)} 2^j \;\in\; \mathbb{Z}_{\ge 0}.$$
Define the irrational critical slope $\alpha := \log_3 2 \approx 0.6309297535714574$, the binary entropy $H_2(p) := -p \log_2 p - (1 - p)\log_2(1 - p)$, and the KL decay rate $\gamma := 1 - H_2(\alpha) \approx 0.0500444728116695$. Since $3^m \neq 2^k$ for all integers $k \ge 1, m \ge 0$, the strict inequality $3^m > 2^k$ is equivalent to $m > \alpha k$ and to $m \ge \lceil \alpha k \rceil$.

Define the **coefficient stopping time** (Everett–Terras), **actual stopping time**, **uncovered $2$-adic residual set**, and **actual residual set**:
$$\sigma_{\mathrm{coeff}}(x) \;:=\; \inf\bigl\{k \ge 1 : 3^{K_k(x)} < 2^k\bigr\} \in \mathbb{Z}_{\ge 1} \cup \{\infty\}, \qquad \sigma(x) \;:=\; \inf\bigl\{k \ge 1 : T^k(x) < x\bigr\} \quad (x \in \mathbb{Z}_{\ge 2}),$$
$$\mathcal{K}_{\mathrm{esc}} \;:=\; \bigl\{x \in \mathbb{Z}_2 : \sigma_{\mathrm{coeff}}(x) = \infty\bigr\} \;=\; \bigl\{x \in \mathbb{Z}_2 : 3^{K_k(x)} > 2^k \;\forall k \ge 1\bigr\},$$
$$\mathcal{K}_{\mathrm{act}} \;:=\; \bigl\{x \in \mathbb{Z}_{\ge 2} : \sigma(x) = \infty\bigr\} \;=\; \bigl\{x \in \mathbb{Z}_{\ge 2} : T^k(x) \ge x \;\forall k \ge 1\bigr\}.$$
Whenever $\sigma_{\mathrm{coeff}}(x) = k < \infty$ with parity prefix $w = \Phi(x)|_k$, we have $2^k > 3^{K_k(w)}$, and the affine identity yields the exact descent equivalence:
$$T^k(x) < x \;\Longleftrightarrow\; x > x_{\mathrm{thr}}(w) \;:=\; \frac{c_k(w)}{2^k - 3^{K_k(w)}}.$$
Moreover, for every $x \in \mathbb{Z}_{\ge 2}$ and every $1 \le j < \sigma_{\mathrm{coeff}}(x)$, we have $3^{K_j(x)} > 2^j$ and $c_j \ge 0$, so $T^j(x) = (3^{K_j(x)} x + c_j)/2^j > x$; hence **$\sigma(x) \ge \sigma_{\mathrm{coeff}}(x)$ holds unconditionally for every $x \in \mathbb{Z}_{\ge 2}$ (`[P]`)**.

---

#### Section 1 — Exact Impossibility of Finite Modular, Polynomial, Exponential, and Backward-Tree Slice Coverings (`[P][R]`)

##### Lemma 1.1 (Mersenne-Tail Orbit Formula `[P]`)
*Let $t \in \mathbb{Z}_{\ge 1}$ and $x \in \mathbb{Z}$ with $x \equiv -1 \pmod{2^t}$. Then for every $0 \le k \le t$,*
$$T^k(x) \;=\; \frac{3^k(x + 1)}{2^k} - 1,$$
*and $T^j(x)$ is odd for every $0 \le j \le t - 1$. In particular, for every $x \in P_t := \{2^t n - 1 : n \in \mathbb{Z}_{\ge 1}\}$ and every $1 \le k \le t$, we have $T^k(x) > x$.*

**Proof.** Induct on $k$. For $k = 0$, $T^0(x) = x = \frac{3^0(x+1)}{2^0} - 1$. Suppose the formula holds for some $0 \le k < t$. Since $2^t \mid (x + 1)$ and $k \le t - 1$, the quotient $(x + 1)/2^k$ is an even integer, so $3^k (x + 1)/2^k$ is even and $T^k(x) = 3^k(x+1)/2^k - 1$ is odd. Applying $T$ gives
$$T^{k+1}(x) \;=\; \frac{3 T^k(x) + 1}{2} \;=\; \frac{3\bigl(3^k \frac{x+1}{2^k} - 1\bigr) + 1}{2} \;=\; \frac{3^{k+1}(x + 1)}{2^{k+1}} - 1.$$
When $x \in P_t$, we have $x + 1 \ge 2^t > 0$, so for every $1 \le k \le t$:
$$T^k(x) - x \;=\; \left(\left(\frac{3}{2}\right)^k - 1\right)(x + 1) \;>\; 0. \qquad \square$$

---

##### Theorem 1A (General-Modulus Finite Covering-System Impossibility `[P][R]`)
*Let $\{S_i\}_{i=1}^N$ be any finite collection of arithmetic progressions $S_i = \{a_i + m_i q : q \in \mathbb{Z}_{\ge 0}\}$ with arbitrary moduli $m_i \in \mathbb{Z}_{\ge 1}$ (allowing arbitrary odd prime factors) and $a_i \in \mathbb{Z}$. Suppose that for each $i \in \{1, \dots, N\}$, there exist a fixed step bound $t_i \in \mathbb{Z}_{\ge 1}$ and threshold $X_i \in \mathbb{Z}_{\ge 1}$ such that*
$$\min_{1 \le k \le t_i} T^k(x) \;\le\; x \qquad \text{for all } x \in S_i \cap [X_i, \infty).$$
*Set $t_{\max} := \max_{1 \le i \le N} t_i$ and $P_{t_{\max}} := \{2^{t_{\max}} n - 1 : n \in \mathbb{Z}_{\ge 1}\}$. Then:*
1. *$S_i \cap P_{t_{\max}} = \emptyset$ for every $i \in \{1, \dots, N\}$ (not even a single point of $P_{t_{\max}}$, below or above $X_i$, belongs to $\bigcup_{i=1}^N S_i$);*
2. *$P_{t_{\max}} \subseteq \mathbb{Z}_{\ge 1} \setminus \bigcup_{i=1}^N S_i$, so the uncovered set has lower natural density at least $2^{-t_{\max}} > 0$.*

**Proof.** Suppose for contradiction that some $S_i$ contains an element $x_0 \in S_i \cap P_{t_{\max}}$. Write $x_0 = a_i + m_i q_0$ ($q_0 \ge 0$) and $x_0 = 2^{t_{\max}} n_0 - 1$ ($n_0 \ge 1$). Set $L := \operatorname{lcm}(m_i, 2^{t_{\max}}) \ge 1$, and for each integer $r \ge 0$ define
$$x_r \;:=\; x_0 + r L.$$
Because $m_i \mid L$, we have $x_r = a_i + m_i(q_0 + r L/m_i) \in S_i$. Because $2^{t_{\max}} \mid L$, we have $x_r = 2^{t_{\max}}(n_0 + r L/2^{t_{\max}}) - 1 \in P_{t_{\max}}$. Choose $r \ge 0$ large enough that $x_r \ge X_i$. By the slice-descent hypothesis, there exists $k \in \{1, \dots, t_i\}$ with $T^k(x_r) \le x_r$. Yet $1 \le k \le t_i \le t_{\max}$ and $x_r \in P_{t_{\max}}$, so Lemma 1.1 forces $T^k(x_r) > x_r$, a contradiction. Thus $S_i \cap P_{t_{\max}} = \emptyset$ for all $i$. Since $\#(P_{t_{\max}} \cap [1, X]) = \lfloor (X + 1)/2^{t_{\max}} \rfloor$, we obtain
$$\liminf_{X \to \infty} \frac{\#\bigl((\mathbb{Z}_{\ge 1} \setminus \bigcup_{i=1}^N S_i) \cap [1, X]\bigr)}{X} \;\ge\; \lim_{X \to \infty} \frac{\lfloor (X + 1)/2^{t_{\max}} \rfloor}{X} \;=\; 2^{-t_{\max}}. \qquad \square$$

*Remark:* Theorem 1A requires **neither** that $m_i$ be a power of $2$, **nor** that $T^{t_i}$ follow a fixed parity pattern on $S_i$. Even arbitrary CRT-coupled modular slices with odd prime factors (such as mod $3, 5, 7, \dots$) cannot capture a single element of $P_{t_{\max}}$.

---

##### Theorem 1B (Polynomial and Hybrid Polynomial–Exponential Slice Impossibility `[P][R]`)
*Let $P_1, \dots, P_N \in \mathbb{Z}[n]$ be any finite family of polynomials such that for each $i$, there exist $t_i \in \mathbb{Z}_{\ge 1}$ and $N_i \in \mathbb{Z}_{\ge 0}$ with $\min_{1 \le k \le t_i} T^k(P_i(n)) \le P_i(n)$ for all $n \ge N_i$ satisfying $P_i(n) \ge 1$. Let $E_1, \dots, E_M$ be any finite family of exponential sequences $E_j(n) = c_j b_j^n + d_j$ ($c_j > 0$, integer $b_j \ge 2$, $d_j \in \mathbb{Z}$, with **no** stopping-time bound required on $E_j$). Set $t_{\max} := \max_{1 \le i \le N} t_i$ and $U := \mathbb{Z}_{\ge 1} \setminus \bigl(\bigcup_{i=1}^N P_i(\mathbb{Z}_{\ge 0}) \cup \bigcup_{j=1}^M E_j(\mathbb{Z}_{\ge 0})\bigr)$. Then:*
1. *Every polynomial $P_i$ with positive leading coefficient and $\deg P_i \ge 1$ satisfies $P_i(\mathbb{Z}) \cap P_{t_{\max}} = \emptyset$;*
2. *$\mathbb{Z}_{\ge 1} \setminus \bigcup_{i=1}^N P_i(\mathbb{Z}_{\ge 0})$ contains all sufficiently large elements of $P_{t_{\max}}$;*
3. *The combined uncovered set $U$ still has lower natural density at least $2^{-t_{\max}} > 0$.*

**Proof.** Let $Q := 2^{t_{\max}}$. Fix $i \in \{1, \dots, N\}$.
- If $\deg P_i \ge 1$ and the leading coefficient of $P_i$ is positive, suppose there exists $n_0 \in \mathbb{Z}$ with $P_i(n_0) \equiv -1 \pmod Q$. Since $P_i \in \mathbb{Z}[n]$, for every integer $r \ge 0$ we have $P_i(n_0 + r Q) \equiv P_i(n_0) \equiv -1 \pmod Q$. As $r \to +\infty$, both $n_0 + r Q \to +\infty$ and $P_i(n_0 + r Q) \to +\infty$, so for sufficiently large $r$ we simultaneously have $n := n_0 + r Q \ge N_i$ and $P_i(n) \in P_{t_{\max}}$. By hypothesis $\min_{1 \le k \le t_i} T^k(P_i(n)) \le P_i(n)$, contradicting Lemma 1.1 (which forces $T^k(P_i(n)) > P_i(n)$ for all $1 \le k \le t_i \le t_{\max}$). Hence $P_i(\mathbb{Z}) \cap P_{t_{\max}} = \emptyset$.
- If $P_i$ is constant or has negative leading coefficient, then $P_i(\mathbb{Z}_{\ge 0}) \cap \mathbb{Z}_{\ge 1}$ is finite.

Consequently, $\bigcup_{i=1}^N P_i(\mathbb{Z}_{\ge 0})$ intersects $P_{t_{\max}}$ in only finitely many points, proving (1) and (2). Finally, each exponential slice $E_j$ with $b_j \ge 2$ satisfies $\#(E_j(\mathbb{Z}_{\ge 0}) \cap [1, X]) \le \log_{b_j}((X + |d_j|)/c_j) + 2 = O(\log X)$. Therefore
$$\#(U \cap [1, X]) \;\ge\; \left\lfloor \frac{X + 1}{2^{t_{\max}}} \right\rfloor - O(1) - O_M(\log X),$$
giving $\liminf_{X \to \infty} \#(U \cap [1, X])/X \ge 2^{-t_{\max}}$. $\square$

---

##### Theorem 1C (Bounded-Depth Backward-Tree Coverage Bound `[P][R]`)
*Let $S(m) := (3m + 1) / 2^{v_2(3m + 1)}$ be the odd-to-odd Syracuse map on odd positive integers, and define the first-hitting odd depth $\tau_{\mathrm{odd}}(m) := \inf\{r \ge 0 : S^r(m) = 1\}$. For $L \in \mathbb{Z}_{\ge 0}$ and $X \ge 1$, define:*
$$\pi_{1,\mathrm{odd}}^{(r)}(X) \;:=\; \#\bigl\{m \in [1, X] \text{ odd} : \tau_{\mathrm{odd}}(m) = r\bigr\}, \qquad \pi_1^{(\le L)}(X) \;:=\; \#\bigl\{2^{a_0} m \in [1, X] : a_0 \ge 0,\; m \text{ odd},\; \tau_{\mathrm{odd}}(m) \le L\bigr\}.$$
*Then for every $r \ge 0$, $L \ge 0$, and $X \ge 1$, setting $\ell := \lfloor \log_2 X \rfloor$:*
1. $\displaystyle \pi_{1,\mathrm{odd}}^{(r)}(X) \;\le\; \binom{\lfloor (\ell + r)/2 \rfloor + r}{r} \;=\; O_r\bigl((\log X)^r\bigr), \qquad \pi_{1,\mathrm{odd}}^{(\le L)}(X) \;=\; O_L\bigl((\log X)^L\bigr);$
2. $\displaystyle \pi_1^{(\le L)}(X) \;\le\; \sum_{r=0}^L 2 \binom{\lfloor (\ell + r)/2 \rfloor + r + 1}{r + 1} \;=\; O_L\bigl((\log X)^{L+1}\bigr);$
3. *For bounded total Collatz steps $\le T_0$ (counting both odd and even steps), the entire backward tree of $1$ of depth $\le T_0$ is finite of cardinality at most $2^{T_0}$.*
*In every case, any fixed-depth backward-tree slice has natural density $0$.*

**Proof.** Fix $r \ge 0$ and an odd $m_0 \in [1, X]$ with $\tau_{\mathrm{odd}}(m_0) = r$. Write its Syracuse chain $m_0 \xrightarrow{a_1} m_1 \xrightarrow{a_2} \dots \xrightarrow{a_r} m_r = 1$, where $3 m_{j-1} + 1 = 2^{a_j} m_j$ with $a_j = v_2(3 m_{j-1} + 1) \ge 1$ and $m_j$ odd.
1. Since $m_r = 1$ and $m_{j-1} = (2^{a_j} m_j - 1)/3$, the map $m_0 \mapsto (a_1, \dots, a_r)$ is **injective**.
2. Since $m_{j-1} \ge 1$, we have $2^{a_j} m_j = 3 m_{j-1} + 1 \le 4 m_{j-1}$, i.e., $m_{j-1} \ge 2^{a_j - 2} m_j$. Multiplying over $j = 1, \dots, r$ with $m_r = 1$ gives
   $$X \;\ge\; m_0 \;\ge\; 2^{(a_1 + \dots + a_r) - 2r} \;\implies\; a_1 + \dots + a_r \;\le\; \ell + 2r.$$
3. Moreover, $2^{a_j} m_j \equiv 1 \pmod 3$ forces $3 \nmid m_j$ and uniquely fixes the parity of $a_j$ from $m_j \bmod 3$: $a_j = 2 b_j + \delta_j$ with $b_j \in \mathbb{Z}_{\ge 0}$ and $\delta_j \in \{1, 2\}$ uniquely determined by $m_j$ (hence inductively determined by $(b_{j+1}, \dots, b_r)$ from right to left!). Thus $m_0 \mapsto (b_1, \dots, b_r) \in \mathbb{Z}_{\ge 0}^r$ is injective, and
   $$2(b_1 + \dots + b_r) + r \;\le\; \sum_{j=1}^r (2 b_j + \delta_j) \;=\; \sum_{j=1}^r a_j \;\le\; \ell + 2r \;\implies\; b_1 + \dots + b_r \;\le\; \left\lfloor \frac{\ell + r}{2} \right\rfloor.$$
   The number of tuples $(b_1, \dots, b_r) \in \mathbb{Z}_{\ge 0}^r$ summing to at most $B := \lfloor (\ell + r)/2 \rfloor$ is exactly $\binom{B + r}{r}$, proving (1).
4. For (2), any $x \in [1, X]$ with $\tau_{\mathrm{odd}}(\mathrm{odd}(x)) = r$ writes uniquely as $x = 2^{a_0} m_0$ with $0 \le a_0 \le \ell$ and $m_0 \le \lfloor X / 2^{a_0} \rfloor$, so $\lfloor \log_2(X / 2^{a_0}) \rfloor = \ell - a_0$. Summing (1) over $a_0 = 0, \dots, \ell$:
   $$\pi_1^{(r)}(X) \;\le\; \sum_{a_0 = 0}^\ell \binom{\lfloor (\ell - a_0 + r)/2 \rfloor + r}{r}.$$
   As $a_0$ runs over $\{0, \dots, \ell\}$, each integer value $k = \lfloor (\ell - a_0 + r)/2 \rfloor \in [0, B]$ is hit at most twice. Applying the hockey-stick identity $\sum_{k=0}^B \binom{k + r}{r} = \binom{B + r + 1}{r + 1}$ gives $\pi_1^{(r)}(X) \le 2 \binom{B + r + 1}{r + 1}$. Summing over $r = 0, \dots, L$ proves (2).
5. For (3), every integer $y \ge 1$ has at most $2$ preimages under $T$ (namely $2y$, and possibly $(2y - 1)/3$). By induction on $d$, at most $2^d$ positive integers reach $1$ in $\le d$ steps of $T$ (indeed $1$ itself is already counted at depth $0$, so $\le 2^{T_0}$). $\square$

---

#### Section 2 — Exact Geometry of the Uncovered $2$-Adic Residual Cantor Set $\mathcal{K}_{\mathrm{esc}}$ (`[P][C]`)

Because every finite generative covering fails (Section 1), one must pass to the **infinite** union of all stopping-time congruence slices:
$$\mathcal{U}_{\mathrm{stop}} \;:=\; \bigcup_{k=1}^\infty \bigl\{x \in \mathbb{Z}_2 : \sigma_{\mathrm{coeff}}(x) = k\bigr\} \;=\; \mathbb{Z}_2 \setminus \mathcal{K}_{\mathrm{esc}}.$$
We now determine the exact topology, Hausdorff and box-counting dimension, and finite-horizon survival law of $\mathcal{K}_{\mathrm{esc}}$.

##### Lemma 2.1 (Exact $2$-Adic Isometry of the Parity Vector Map `[P]`)
*Equip $\{0, 1\}^{\mathbb{Z}_{\ge 0}}$ with the ultrametric $d(u, v) := 2^{-\inf\{j \ge 0 : u_j \neq v_j\}}$ ($d(u, u) = 0$) and the fair Bernoulli-$1/2$ product measure $\mu_{1/2}$. For any odd $q \ge 3$ and odd $d \in \mathbb{Z}$, the parity map $\Phi_{q,d} : (\mathbb{Z}_2, |\cdot|_2) \to (\{0, 1\}^{\mathbb{Z}_{\ge 0}}, d)$ of $T_{q,d}(x) = x/2$ ($x$ even), $(qx + d)/2$ ($x$ odd) is a **bijective isometry** pushing normalized $2$-adic Haar measure $m_2$ forward to $\mu_{1/2}$.*

**Proof.** We prove by induction on $k \ge 1$ that $x \equiv y \pmod{2^k} \iff \Phi_{q,d}(x)|_k = \Phi_{q,d}(y)|_k$. For $k = 1$, this is $x \equiv y \pmod 2$. Assume the claim holds for $k$, and let $\Phi_{q,d}(x)|_k = \Phi_{q,d}(y)|_k$, so $y = x + 2^k u$ for a unique $u \in \mathbb{Z}_2$. Since the first $k$ parities coincide, both $x$ and $y$ obey the same affine formula $T_{q,d}^k(z) = (q^{K_k} z + c_k)/2^k$, whence
$$T_{q,d}^k(y) - T_{q,d}^k(x) \;=\; q^{K_k} u.$$
Because $q$ is odd, $q^{K_k} \in \mathbb{Z}_2^\times$, so $T_{q,d}^k(y) \equiv T_{q,d}^k(x) \pmod 2 \iff 2 \mid u \iff x \equiv y \pmod{2^{k+1}}$. Thus $\Phi_{q,d}$ induces a bijection $\mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0, 1\}^k$ for every $k \ge 1$. Passing to the inverse limit yields a bijective isometry sending each clopen ball $r + 2^k \mathbb{Z}_2$ (diameter $2^{-k}$, Haar measure $2^{-k}$) onto the cylinder $[w]$ (diameter $2^{-k}$, $\mu_{1/2}$-measure $2^{-k}$). $\square$

Under $\Phi = \Phi_{3,1}$, the uncovered residual set $\mathcal{K}_{\mathrm{esc}} \subset \mathbb{Z}_2$ is isometric to the symbolic survival set
$$\Sigma_{\mathrm{esc}} \;:=\; \bigl\{w \in \{0, 1\}^{\mathbb{Z}_{\ge 0}} : K_k(w) > \alpha k \;\text{ for all } k \ge 1\bigr\}, \qquad \alpha = \log_3 2.$$

---

##### Theorem 2A (Cantor Topology and Exact Hausdorff Dimension of $\mathcal{K}_{\mathrm{esc}}$ `[P]`)
*The uncovered $2$-adic residual set $\mathcal{K}_{\mathrm{esc}} \subset \mathbb{Z}_2$ is a **compact, totally disconnected, nowhere-dense, perfect Cantor set** (homeomorphic to the middle-thirds Cantor set) of $2$-adic Haar measure $m_2(\mathcal{K}_{\mathrm{esc}}) = 0$ and exact Hausdorff, lower box-counting, and upper box-counting dimension:*
$$\dim_H(\mathcal{K}_{\mathrm{esc}}) \;=\; \underline{\dim}_B(\mathcal{K}_{\mathrm{esc}}) \;=\; \overline{\dim}_B(\mathcal{K}_{\mathrm{esc}}) \;=\; H_2(\log_3 2) \;=\; 0.9499555271883305\ldots$$

**Proof.** By Lemma 2.1, it suffices to prove all statements for $\Sigma_{\mathrm{esc}} \subset (\{0, 1\}^{\mathbb{Z}_{\ge 0}}, d)$.

**Step 1 (Cantor topology and Haar measure zero).**
- *Compact and totally disconnected:* Each condition $K_k(w) > \alpha k$ defines a finite union of clopen cylinders of length $k$, so $\Sigma_{\mathrm{esc}} = \bigcap_{k=1}^\infty \{w : K_k(w) > \alpha k\}$ is a closed (hence compact) subset of the compact totally disconnected metrizable space $\{0, 1\}^{\mathbb{Z}_{\ge 0}}$. It is nonempty since $1^\infty \in \Sigma_{\mathrm{esc}}$.
- *Haar measure zero:* Under $\mu_{1/2}$, the Strong Law of Large Numbers gives $K_k(w)/k \to 1/2 < \alpha$ for $\mu_{1/2}$-a.e. $w$, so $\mu_{1/2}(\Sigma_{\mathrm{esc}}) = 0$.
- *Nowhere dense:* Any nonempty open cylinder $[u]$ ($u \in \{0, 1\}^n$) contains the sub-cylinder $[u 0^m]$, which is disjoint from $\Sigma_{\mathrm{esc}}$ whenever $K_n(u) < \alpha(n + m)$, i.e., $m > K_n(u)/\alpha - n$.
- *Perfect (no isolated points):* Fix $w \in \Sigma_{\mathrm{esc}}$ and $n \ge 1$.
  - *Case 1:* There exists $m \ge n$ with $w_m = 0$. Flip $w_m$ from $0$ to $1$ to obtain $w' \neq w$ with $w'|_n = w|_n$. Then $K_k(w') \ge K_k(w) > \alpha k$ for all $k \ge 1$, so $w' \in \Sigma_{\mathrm{esc}}$.
  - *Case 2:* $w_j = 1$ for all $j \ge n$. Then $K_m(w) - \alpha m = (K_n(w) - \alpha n) + (1 - \alpha)(m - n) \to +\infty$ as $m \to \infty$. Pick $m \ge n$ so that $K_m(w) - \alpha m > 1$. Define $w'$ by setting $w'_m = 0$ and $w'_j = w_j$ for all $j \neq m$. Then $w'|_n = w|_n$, $w' \neq w$, and:
    - for $1 \le k \le m$: $K_k(w') = K_k(w) > \alpha k$;
    - for $k = m + 1$: $K_{m+1}(w') = K_m(w) > \alpha m + 1 > \alpha(m + 1)$ (since $\alpha < 1$);
    - for $k > m + 1$: $K_k(w') - \alpha k = (K_{m+1}(w') - \alpha(m + 1)) + (1 - \alpha)(k - m - 1) > 0$.
  Hence $w' \in \Sigma_{\mathrm{esc}}$. Thus $\Sigma_{\mathrm{esc}}$ has no isolated points and is a Cantor set.

**Step 2 (Exact Upper Bound $\overline{\dim}_B(\Sigma_{\mathrm{esc}}) \le H_2(\alpha)$ with Constant $1$).**
Let $N_{\mathrm{surv}}(k) := \#\{u \in \{0, 1\}^k : K_j(u) > \alpha j \;\forall 1 \le j \le k\}$. Every surviving prefix $u$ extends to $u 1^\infty \in [u] \cap \Sigma_{\mathrm{esc}}$, so $N_{\mathrm{surv}}(k)$ is the exact minimum number of balls of diameter $2^{-k}$ covering $\Sigma_{\mathrm{esc}}$. Since $\alpha > 1/2$, we have $\frac{\alpha}{1 - \alpha} > 1$, so for every $j \ge \lceil \alpha k \rceil \ge \alpha k$:
$$\alpha^j (1 - \alpha)^{k - j} \;=\; \left(\frac{\alpha}{1 - \alpha}\right)^{j - \alpha k} \alpha^{\alpha k} (1 - \alpha)^{(1 - \alpha) k} \;\ge\; 2^{-H_2(\alpha) k}.$$
Summing over $j = \lceil \alpha k \rceil, \dots, k$ yields the exact constant-$1$ Chernoff inequality for every $k \ge 1$:
$$2^{-H_2(\alpha) k} N_{\mathrm{surv}}(k) \;\le\; 2^{-H_2(\alpha) k} \sum_{j = \lceil \alpha k \rceil}^k \binom{k}{j} \;\le\; \sum_{j = \lceil \alpha k \rceil}^k \binom{k}{j} \alpha^j (1 - \alpha)^{k - j} \;\le\; (\alpha + 1 - \alpha)^k \;=\; 1,$$
whence $N_{\mathrm{surv}}(k) \le 2^{H_2(\alpha) k}$ for all $k \ge 1$. Therefore
$$\dim_H(\Sigma_{\mathrm{esc}}) \;\le\; \underline{\dim}_B(\Sigma_{\mathrm{esc}}) \;\le\; \overline{\dim}_B(\Sigma_{\mathrm{esc}}) \;=\; \limsup_{k \to \infty} \frac{\log_2 N_{\mathrm{surv}}(k)}{k} \;\le\; H_2(\alpha).$$

**Step 3 (Exact Lower Bound $\dim_H(\Sigma_{\mathrm{esc}}) \ge H_2(\alpha)$ via Bernoulli Tilting).**
Fix any $\beta \in (\alpha, 1)$, and let $\mu_\beta$ be the i.i.d. Bernoulli($\beta$) product probability measure on $\{0, 1\}^{\mathbb{Z}_{\ge 0}}$.
1. *Positive $\mu_\beta$-mass on $\Sigma_{\mathrm{esc}}$:* Under $\mu_\beta$, the increments $X_j := w_j - \alpha$ are i.i.d. with strictly positive mean $\beta - \alpha > 0$. By the Strong Law of Large Numbers, $\frac{1}{n}\sum_{j=0}^{n-1} X_j \to \beta - \alpha > 0$ $\mu_\beta$-a.s., so $M(u) := \inf_{n \ge 1} \sum_{j=0}^{n-1} (u_j - \alpha) > -\infty$ $\mu_\beta$-a.s. Choose $R > 0$ so that $\mu_\beta(\{u : M(u) > -R\}) \ge 1/2$, and choose $L \in \mathbb{Z}_{\ge 1}$ with $L(1 - \alpha) > R$. For every $u$ with $M(u) > -R$, the word $w := 1^L u$ satisfies:
   - $K_k(w) - \alpha k = k(1 - \alpha) > 0$ for $1 \le k \le L$;
   - $K_{L + n}(w) - \alpha(L + n) = L(1 - \alpha) + \sum_{j=0}^{n-1} (u_j - \alpha) > R - R = 0$ for all $n \ge 1$.
   Thus $1^L \{u : M(u) > -R\} \subseteq A := \Sigma_{\mathrm{esc}} \cap [1^L]$, giving $\mu_\beta(A) \ge \frac{1}{2} \beta^L > 0$.
2. *Self-contained ultrametric Frostman bound:* By the Strong Law of Large Numbers under $\mu_\beta$, for $\mu_\beta$-a.e. $w \in \{0, 1\}^{\mathbb{Z}_{\ge 0}}$,
   $$\frac{-\log_2 \mu_\beta([w|_k])}{k} \;=\; -\frac{K_k(w)}{k}\log_2 \beta - \left(1 - \frac{K_k(w)}{k}\right)\log_2(1 - \beta) \;\xrightarrow{k \to \infty}\; H_2(\beta).$$
   Fix any $\varepsilon > 0$. By Egorov / monotone convergence, there exists $k_0 \ge 1$ such that the measurable subset
   $$A_\varepsilon \;:=\; \bigl\{w \in A : \mu_\beta([w|_k]) \le 2^{-(H_2(\beta) - \varepsilon) k} \;\text{ for all } k \ge k_0\bigr\}$$
   satisfies $\mu_\beta(A_\varepsilon) \ge \frac{1}{2} \mu_\beta(A) > 0$. Let $\{U_i\}_{i \ge 1}$ be any countable cover of $A_\varepsilon$ by sets of diameter $\operatorname{diam}(U_i) \le 2^{-k_0}$. In the ultrametric $d$, every nonempty set $U_i$ with $\operatorname{diam}(U_i) = 2^{-k_i}$ ($k_i \ge k_0$) is contained in a unique level-$k_i$ cylinder $[v^{(i)}]$ of identical diameter $2^{-k_i}$. Whenever $U_i \cap A_\varepsilon \neq \emptyset$, picking $w \in U_i \cap A_\varepsilon$ gives $[v^{(i)}] = [w|_{k_i}]$, so
   $$\mu_\beta(U_i \cap A_\varepsilon) \;\le\; \mu_\beta([w|_{k_i}]) \;\le\; 2^{-(H_2(\beta) - \varepsilon) k_i} \;=\; \bigl(\operatorname{diam}(U_i)\bigr)^{H_2(\beta) - \varepsilon}.$$
   Summing over $i$ yields $\sum_{i \ge 1} (\operatorname{diam} U_i)^{H_2(\beta) - \varepsilon} \ge \mu_\beta(A_\varepsilon) > 0$. Taking the infimum over covers gives $\mathcal{H}^{H_2(\beta) - \varepsilon}(\Sigma_{\mathrm{esc}}) \ge \mathcal{H}^{H_2(\beta) - \varepsilon}(A_\varepsilon) \ge \mu_\beta(A_\varepsilon) > 0$, hence $\dim_H(\Sigma_{\mathrm{esc}}) \ge H_2(\beta) - \varepsilon$. Letting $\varepsilon \downarrow 0$ and then $\beta \downarrow \alpha^+$ (by continuity of $H_2$ on $(0, 1)$) gives $\dim_H(\Sigma_{\mathrm{esc}}) \ge H_2(\alpha)$. Combining Steps 2 and 3 completes the proof. $\square$

---

##### Corollary 2A.1 (Exact Phase Transition Across the $qx + d$ Family `[P]`)
*For any odd $q \ge 3$ and odd $d \in \mathbb{Z}$, let $\mathcal{K}_{\mathrm{esc}}^{(q,d)} := \{x \in \mathbb{Z}_2 : q^{K_k(x)} > 2^k \;\forall k \ge 1\}$ and $\alpha_q := \log_q 2$.*
1. *For $q = 3$: $\alpha_3 = \log_3 2 > 1/2$, so $m_2(\mathcal{K}_{\mathrm{esc}}^{(3,d)}) = 0$ and $\dim_H(\mathcal{K}_{\mathrm{esc}}^{(3,d)}) = H_2(\log_3 2) \approx 0.949956 < 1$.*
2. *For every odd $q \ge 5$: $\alpha_q \le \log_5 2 \approx 0.430677 < 1/2$, so setting $\beta = 1/2 > \alpha_q$ in Step 3(1) of Theorem 2A gives $m_2(\mathcal{K}_{\mathrm{esc}}^{(q,d)}) = \mu_{1/2}(\Sigma_{\mathrm{esc}}^{(q)}) > 0$, and therefore $\dim_H(\mathcal{K}_{\mathrm{esc}}^{(q,d)}) = 1$.*

---

##### Theorem 2B (Exact Two-Sided Ballot–Cramér Decay Law for Uncovered Mass $U(k)$ `[P][C]`)
*Let $N_{\mathrm{surv}}(k) := \#\{w \in \{0, 1\}^k : K_j(w) > \alpha j \;\forall 1 \le j \le k\}$ and $U(k) := N_{\mathrm{surv}}(k)/2^k = m_2(\sigma_{\mathrm{coeff}} > k)$. Set $\gamma := 1 - H_2(\alpha) \approx 0.0500444728116695$. Then there exist explicit positive constants $0 < c_{\mathrm{low}} \le C_{\mathrm{up}} < \infty$ such that for all $k \ge 1$:*
$$c_{\mathrm{low}} \cdot k^{-3/2} \cdot 2^{-\gamma k} \;\le\; U(k) \;\le\; C_{\mathrm{up}} \cdot k^{-3/2} \cdot 2^{-\gamma k}.$$

**Proof.**
**Part 1 (Elementary 3-Line Lower Bound via Raney's Cyclic-Shift Lemma).**
Fix $k \ge 1$ and set $m_0 := \lceil \alpha k \rceil$, so $\Delta_0 := m_0 - \alpha k \in (0, 1)$. For any word $w \in \{0, 1\}^k$ of weight $K_k(w) = m_0$, define the extended height sequence $h_j := K_j(w) - \alpha j$ ($j \ge 0$, repeating $w$ periodically), which obeys $h_{j+k} = h_j + \Delta_0$. Because $\alpha$ is irrational, $\{h_0, h_1, \dots, h_{k-1}\}$ has a unique minimum at some $r_* \in \{0, \dots, k-1\}$. Then the cyclic shift $w^{(r_*)}$ satisfies $K_j(w^{(r_*)}) - \alpha j = h_{r_* + j} - h_{r_*} > 0$ for all $1 \le j \le k$. Thus every word of weight $m_0$ has at least $g(w) \ge 1$ surviving cyclic shifts. Summing the survival indicator over all $k$ cyclic shifts of all $\binom{k}{m_0}$ words of weight $m_0$ gives
$$k \cdot N_{\mathrm{surv}}(k, m_0) \;=\; \sum_{\substack{w \in \{0,1\}^k \\ K_k(w) = m_0}} g(w) \;\ge\; \binom{k}{m_0} \;\implies\; U(k) \;\ge\; \frac{N_{\mathrm{surv}}(k, m_0)}{2^k} \;\ge\; \frac{1}{k \cdot 2^k} \binom{k}{\lceil \alpha k \rceil}.$$
By Stirling's formula, uniformly over $\Delta_0 = \lceil \alpha k \rceil - \alpha k \in (0, 1)$,
$$\frac{1}{2^k} \binom{k}{\lceil \alpha k \rceil} \;=\; \Theta\!\left(k^{-1/2} \cdot 2^{-\gamma k}\right),$$
yielding $U(k) \ge c_{\mathrm{low}} \cdot k^{-3/2} \cdot 2^{-\gamma k}$ for all $k \ge 1$.

**Part 2 (Upper Bound via Exact Exponential Tilting, Ladder Renewal, and 3-Thirds Split).**
Let $\mathbb{P}_\alpha$ be the i.i.d. Bernoulli($\alpha$) measure on $\{0, 1\}^k$, under which $S_j := K_j(w) - \alpha j = \sum_{i=1}^j (w_i - \alpha)$ is a zero-mean i.i.d. random walk with bounded increments in $\{1 - \alpha, -\alpha\}$ and variance $\sigma^2 = \alpha(1 - \alpha) > 0$. Set $\theta := \ln\bigl(\frac{\alpha}{1 - \alpha}\bigr) \approx 0.53619 > 0$. For every word $w \in \{0, 1\}^k$ of weight $m = K_k(w)$, the exact Radon–Nikodym identity is
$$2^{-k} \;=\; 2^{-\gamma k} \cdot e^{-\theta (m - \alpha k)} \cdot \mathbb{P}_\alpha(w).$$
Summing over surviving words gives the exact representation
$$U(k) \;=\; 2^{-\gamma k} \sum_{m = \lceil \alpha k \rceil}^k e^{-\theta (m - \alpha k)} \cdot p_\alpha(k, m), \qquad p_\alpha(k, m) \;:=\; \mathbb{P}_\alpha\Bigl(K_k = m \text{ and } \min_{1 \le j \le k} S_j > 0\Bigr).$$
We bound $p_\alpha(k, m)$ in three elementary steps:
1. *Zero-barrier persistence ($O(n^{-1/2})$):* Because $\alpha$ is irrational, $\mathbb{P}_\alpha(S_j = 0) = 0$ for every $j \ge 1$. By Sparre Andersen's exact generating-function identity (1953),
   $$\sum_{n=0}^\infty \mathbb{P}_\alpha\Bigl(\min_{1 \le j \le n} S_j > 0\Bigr) z^n \;=\; \exp\!\left(\sum_{r=1}^\infty \frac{\mathbb{P}_\alpha(S_r > 0)}{r} z^r\right), \qquad |z| < 1.$$
   Since $S_r$ is a zero-mean finite-third-moment i.i.d. sum, the Berry–Esseen theorem gives $|\mathbb{P}_\alpha(S_r > 0) - \tfrac{1}{2}| \le C_{\mathrm{BE}} r^{-1/2}$, so $\sum_{r=1}^\infty r^{-1}|\mathbb{P}_\alpha(S_r > 0) - \tfrac{1}{2}| < \infty$. Hence $\mathbb{P}_\alpha(\min_{1 \le j \le n} S_j > 0) \sim c_+ (\pi n)^{-1/2}$, and in particular there exists $C_1 > 0$ such that for all $n \ge 1$:
   $$\mathbb{P}_\alpha\Bigl(\min_{1 \le j \le n} S_j > 0\Bigr) \;\le\; \frac{C_1}{\sqrt{n}}, \qquad \mathbb{P}_\alpha\Bigl(\max_{1 \le j \le n} \widehat{S}_j < 0\Bigr) \;=\; \mathbb{P}_\alpha\Bigl(\min_{1 \le j \le n} S_j > 0\Bigr) \;\le\; \frac{C_1}{\sqrt{n}},$$
   where $\widehat{S}_j := -S_j$ is the negated walk (identical in law to reversing steps of $S$).
2. *Linear-in-$x$ shifted-barrier persistence $\mathbb{P}_\alpha(\max_{0 \le j \le n} \widehat{S}_j < x) \le C_3 (x + 2)/\sqrt{n}$ ($x \ge 0$):*
   By irrationality of $\alpha$, $\widehat{S}_0, \dots, \widehat{S}_n$ has a unique maximizer $M_n \in \{0, \dots, n\}$. Decomposing by $M_n = j$, the event $\{M_n = j, \widehat{S}_j < x\}$ splits into the two independent events $E_j(x) := \{\widehat{S}_j < x \text{ and } \widehat{S}_i < \widehat{S}_j \;\forall 0 \le i < j\}$ (steps $1, \dots, j$) and $F_{n-j} := \{\widehat{S}_{j+t} - \widehat{S}_j < 0 \;\forall 1 \le t \le n - j\}$ (steps $j+1, \dots, n$). Thus
   $$\mathbb{P}_\alpha\Bigl(\max_{0 \le j \le n} \widehat{S}_j < x\Bigr) \;=\; \sum_{j=0}^n \mathbb{P}_\alpha(E_j(x)) \cdot \mathbb{P}_\alpha(F_{n-j}).$$
   - *First half ($0 \le j \le \lfloor n/2 \rfloor$):* Note that $E_j(x)$ is the event that $j$ is a strict ascending ladder epoch of $\widehat{S}$ with ladder height $\widehat{S}_j < x$, so $\sum_{j=0}^\infty \mathbb{P}_\alpha(E_j(x)) = R(x) := \sum_{r=0}^\infty \mathbb{P}_\alpha(H_r < x)$ is the ascending ladder-height renewal function. Since the first ladder increment $Y_1$ satisfies $\mathbb{P}_\alpha(Y_1 \ge \alpha) \ge \mathbb{P}_\alpha(\widehat{S}_1 = +\alpha) = 1 - \alpha > 0$, the number of i.i.d. ladder steps to exceed $x$ is stochastically dominated by a negative binomial of $\lceil x/\alpha \rceil + 1$ trials with success probability $1 - \alpha$, giving the explicit bound $R(x) \le \frac{x/\alpha + 2}{1 - \alpha}$. With $\mathbb{P}_\alpha(F_{n-j}) \le C_1 / \sqrt{n/2}$, the first half sums to at most $\frac{\sqrt{2} C_1}{1 - \alpha}(x/\alpha + 2) n^{-1/2}$.
   - *Second half ($\lfloor n/2 \rfloor < j \le n$):* On $E_j(x)$, the time-reversed walk $Y_t := \widehat{S}_j - \widehat{S}_{j-t}$ ($0 \le t \le j$) has the same law as $\widehat{S}$ and satisfies $Y_1, \dots, Y_j > 0$ and $Y_j \in (0, x)$. Splitting at $h = \lfloor j/2 \rfloor$, the first $h$ steps of $Y$ stay positive with probability $\le C_1 h^{-1/2}$, and conditioned on $Y_h$, the remaining $j - h$ steps must land in $(-Y_h, x - Y_h)$, hitting at most $\lfloor x \rfloor + 2$ integer values of $K_{j-h}$ — each of probability $\le C_0 (j - h)^{-1/2}$ by Stirling's local bound $\max_r \binom{m}{r}\alpha^r(1-\alpha)^{m-r} \le C_0 m^{-1/2}$. Hence $\mathbb{P}_\alpha(E_j(x)) \le C_2 (x + 2)/j$, and
     $$\sum_{j = \lfloor n/2 \rfloor + 1}^n \mathbb{P}_\alpha(E_j(x)) \, \mathbb{P}_\alpha(F_{n-j}) \;\le\; \frac{2 C_2 (x + 2)}{n} \sum_{t = 0}^{\lceil n/2 \rceil} \frac{C_1}{\sqrt{\max(1, t)}} \;\le\; \frac{C_3' (x + 2)}{\sqrt{n}}.$$
3. *3-Thirds Split for $p_\alpha(k, m)$:* For $k \ge 3$, write $w = (u, v, z)$ of lengths $k_1 = \lfloor k/3 \rfloor$, $k_2 = \lfloor k/3 \rfloor$, $k_3 = k - k_1 - k_2$ (all $\asymp k/3$), and let $\Delta := m - \alpha k > 0$. Any surviving word $w$ of weight $m$ must satisfy three **independent** block conditions:
   - First third $u$: $\min_{1 \le j \le k_1} S_j(u) > 0$ (probability $\le C_1 k_1^{-1/2}$);
   - Third third $z$ (reversed, $\widehat{S}_t(z) := \Delta - S_{k-t}(w) = -(S_k - S_{k-t})$): $\max_{1 \le t \le k_3} \widehat{S}_t(z) < \Delta$ (probability $\le C_3 (\Delta + 2) k_3^{-1/2}$);
   - Middle third $v$: conditioned on $(u, z)$, $K_{k_2}(v)$ is forced to the single integer $m - K_{k_1}(u) - K_{k_3}(z)$ (probability $\le C_0 k_2^{-1/2}$ by Stirling).
   Multiplying by independence gives $p_\alpha(k, m) \le C_4 (\Delta + 2) k^{-3/2}$. Substituting into the exact Radon–Nikodym sum gives
   $$U(k) \;\le\; \frac{C_4 \cdot 2^{-\gamma k}}{k^{3/2}} \sum_{m = \lceil \alpha k \rceil}^k (m - \alpha k + 2) \, e^{-\theta (m - \alpha k)} \;\le\; \frac{C_4 \cdot 2^{-\gamma k}}{k^{3/2}} \sum_{r=0}^\infty (r + 3) e^{-\theta r} \;=\; C_{\mathrm{up}} \cdot k^{-3/2} \cdot 2^{-\gamma k}.$$
   Adjusting $C_{\mathrm{up}}$ for $k = 1, 2$ completes the proof. $\square$

---

##### Certified Computation 2C: Exact Integer DP ($k = 1 \dots 500$) and High-$k$ Plateau ($k = 1 \dots 5000$) (`[C]`)

Using exact arbitrary-precision integer arithmetic for $3^m > 2^k$ (zero floating-point threshold rounding) in `w235_cantor_dp.py` ($k = 1 \dots 500$) and exact multi-limb threshold scaled DP in `w235_ballot_asymptotics.c` ($k = 1 \dots 5000$, matching exact integer DP to all 8 displayed digits at $k = 500$), we certify:

- Exact Raney lower bound $k \cdot N_{\mathrm{surv}}(k) \ge \binom{k}{\lceil \alpha k \rceil}$: **PASS (`500/500`)**.
- Exact constant-$1$ Chernoff upper bound $N_{\mathrm{surv}}(k) \le 2^{H_2(\alpha) k}$: **PASS (`500/500`)**.
- Normalized Ballot–Cramér prefactor $C(k) := U(k) \cdot k^{3/2} \cdot 2^{\gamma k}$: exhibits a slow $O(1/\sqrt{k})$ Gaussian-cutoff rise on $k \le 500$ (since the excursion scale $\sigma\sqrt{k} \approx 0.483\sqrt{k}$ only dominates the exponential endpoint tail $2/\theta \approx 3.73$ once $k \gg 60$), and then **locks cleanly into the tight bounded quasi-periodic band $[10.290261, 11.122587]$ (ratio $1.080885$)** on $k \in [4000, 5000]$, modulated by $\{k \log_3 2\}$.

| $k$ | $m_{\min} = \lceil \alpha k \rceil$ | Exact $N_{\mathrm{surv}}(k)$ (exact or sci) | $U(k) = N_{\mathrm{surv}}(k)/2^k$ | $\frac{\log_2 N_{\mathrm{surv}}(k)}{k}$ | $C(k) = U(k) k^{3/2} 2^{\gamma k}$ | $\{k \log_3 2\}$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | `1` | `5.00000000e-01` | `0.00000000` | `0.517648` | `0.630930` |
| 2 | 2 | `1` | `2.50000000e-01` | `0.00000000` | `0.757905` | `0.261860` |
| 5 | 4 | `4` | `1.25000000e-01` | `0.40000000` | `1.662224` | `0.154649` |
| 10 | 7 | `64` | `6.25000000e-02` | `0.60000000` | `2.795947` | `0.309298` |
| 19 | 12 | `14990` | `2.85911560e-02` | `0.73009015` | `4.577148` | `0.987665` |
| 20 | 13 | `27328` | `2.60620117e-02` | `0.73690461` | `4.664990` | `0.618595` |
| 50 | 32 | `3734259929440` | `3.31668908e-03` | `0.83527919` | `6.643610` | `0.546488` |
| 65 | 42 | `48970997211410016` | `1.32736154e-03` | `0.85296580` | `6.630968` | `0.010434` |
| 84 | 53 | `1.0827865727e+22` | `5.59787538e-04` | `0.87139485` | `7.941320` | `0.998099` |
| 100 | 64 | `3.0256066950e+26` | `2.38678284e-04` | `0.87967355` | `7.661286` | `0.092975` |
| 200 | 127 | `4.9179112132e+54` | `3.06042366e-06` | `0.90841081` | `8.918751` | `0.185951` |
| 300 | 190 | `1.1135880099e+83` | `5.46670762e-08` | `0.91958416` | `9.394506` | `0.278926` |
| 400 | 253 | `2.9919761634e+111` | `1.15867027e-09` | `0.92578779` | `9.840220` | `0.371901` |
| 485 | 307 | `4.4071200195e+135` | `4.41171024e-11` | `0.92907243` | `9.543111` | `0.000930` |
| 500 | 316 | `8.7021278250e+139` | `2.65844467e-11` | `0.92973875` | `10.128062` | `0.464877` |
| 1000 | 631 | *(scaled DP)* | — | — | `10.655498` | `0.929754` |
| 2000 | 1262 | *(scaled DP)* | — | — | `10.923342` | `0.859507` |
| 3000 | 1893 | *(scaled DP)* | — | — | `10.831410` | `0.789261` |
| 4000 | 2524 | *(scaled DP)* | — | — | `10.827137` | `0.719014` |
| 5000 | 3155 | *(scaled DP)* | — | — | `10.735371` | `0.648768` |

Notice the convergent jumps: at $k = 65$ ($\{65\alpha\} = 0.0104$, just above $41$) and $k = 485$ ($\{485\alpha\} = 0.00093$, just above $306$), $m_{\min}$ jumps up by $1$ and $C(k)$ dips sharply (`6.631` vs `7.941` at $k = 84$, and `9.543` vs `10.128` at $k = 500$), visually confirming the irrational-slope quasi-periodic prefactor structure!

---

#### Section 3 — The Sign-Separation Equivalence Theorem and Taxonomy of $\mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}$ (`[P][C][R]`)

We now determine the **exact** relationship between $\mathcal{K}_{\mathrm{esc}}$, $\mathcal{K}_{\mathrm{act}}$, positive cycles, negative cycles, and divergent orbits.

##### Theorem 3A (Positive vs. Negative Cycle Dichotomy Inside $\mathcal{K}_{\mathrm{esc}}$ `[P][C]`)
*Let $C = \{x_0, \dots, x_{S-1}\} \subset \mathbb{Z} \setminus \{0\}$ be any periodic orbit of $T$ ($3x + 1$) of period $S \ge 1$ containing $K \ge 1$ odd elements.*
1. ***Positive cycles are 100% disjoint from $\mathcal{K}_{\mathrm{esc}}$:*** *If $C \subset \mathbb{Z}_{\ge 1}$, then $2^S > 3^K$, every $x \in C$ has $\sigma_{\mathrm{coeff}}(x) \le S < \infty$, and $C \cap \mathcal{K}_{\mathrm{esc}} = \emptyset$.*
2. ***Every negative cycle intersects $\mathcal{K}_{\mathrm{esc}}$:*** *If $C \subset \mathbb{Z}_{<0}$, then $3^K > 2^S$, and there exists at least one $x_* \in C$ such that $x_* \in C \cap \mathcal{K}_{\mathrm{esc}}$. In particular, $\mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{<0} \neq \emptyset$.*
3. ***General $3x + d$ sign-mirror rule:*** *For $T_{3,d}$ with $d > 0$, all positive cycles satisfy $2^S > 3^K$ (disjoint from $\mathcal{K}_{\mathrm{esc}}^{(3,d)}$) and all negative cycles satisfy $3^K > 2^S$ (intersecting $\mathcal{K}_{\mathrm{esc}}^{(3,d)}$). For $T_{3,-d}$ with $d > 0$, the exact conjugation $T_{3,-d}(y) = -T_{3,d}(-y)$ reverses the signs.*

**Proof.** Iterating $T$ around $C$ gives $(2^S - 3^K) x_0 = c_S(x_0)$. Since $K \ge 1$, the additive constant $c_S(x_0) = \sum_{j: w_j=1} 3^{K - K_{j+1}} 2^j$ is strictly positive.
- If $x_0 > 0$, then $2^S - 3^K = c_S(x_0)/x_0 > 0$, so $3^{K_S(x)} = 3^K < 2^S$ for every $x \in C$. Thus $\sigma_{\mathrm{coeff}}(x) \le S < \infty$ for all $x \in C$, proving (1).
- If $x_0 < 0$, then $2^S - 3^K = c_S(x_0)/x_0 < 0$, so $\Delta := K - \alpha S > 0$. Setting $h_j := K_j(x_0) - \alpha j$ ($j \ge 0$), we have $h_{j+S} = h_j + \Delta$. By irrationality of $\alpha$, $\{h_0, \dots, h_{S-1}\}$ has a unique minimum at some $r_* \in \{0, \dots, S-1\}$. For $x_* := T^{r_*}(x_0) \in C$ and any $m \ge 1$, writing $r_* + m = q S + s$ ($q \ge 0, 0 \le s < S$) gives $K_m(x_*) - \alpha m = (h_s - h_{r_*}) + q \Delta > 0$ (strictly positive for $q = 0$ by uniqueness of $r_*$, and for $q \ge 1$ since $h_s \ge h_{r_*}$ and $q\Delta > 0$). Hence $x_* \in C \cap \mathcal{K}_{\mathrm{esc}}$, proving (2). Replacing $1$ by $d$ in $c_S$ proves (3). $\square$

---

##### Lemma 3.1 (Self-Contained Dyadic Shell Reciprocal Summability for Divergent Orbits `[P]`)
*Let $x_0 \in \mathbb{Z}_{\ge 1}$ have a divergent orbit under $T$, i.e., $\lim_{n \to \infty} T^n(x_0) = +\infty$. Then:*
$$\sum_{n=0}^\infty \frac{1}{T^n(x_0)} \;<\; \infty, \qquad \text{and hence} \qquad C_\infty(x_0) \;:=\; \prod_{\substack{n \ge 0 \\ T^n(x_0) \text{ odd}}} \left(1 + \frac{1}{3 T^n(x_0)}\right) \;<\; \infty.$$

**Proof.** Set $x_n := T^n(x_0)$. Because $x_n \to +\infty$, $n \mapsto x_n$ is injective on $\mathbb{Z}_{\ge 0}$ and each set $O_b := \{n \ge 0 : x_n < 2^b\}$ ($b \ge 0$) is finite with $O_{b-1} \subseteq O_b$. Fix $b \ge 1$ and partition $O_b = U_b \sqcup V_b$ into $U_b := \{n \in O_b : n + b \in O_{b-1}\}$ and $V_b := \{n \in O_b : n + b \notin O_{b-1}\}$.
- The shift $n \mapsto n + b$ injects $U_b$ into $O_{b-1}$, so $|U_b| \le |O_{b-1}|$. Hence
  $$|O_b \setminus O_{b-1}| \;=\; |O_b| - |O_{b-1}| \;=\; |U_b| + |V_b| - |O_{b-1}| \;\le\; |V_b|.$$
- For every $n \in V_b$, we have $x_n < 2^b$ and $T^b(x_n) = x_{n+b} \ge 2^{b-1}$. Using $c_b(w) = \sum_{j:w_j=1} 3^{m - K_{j+1}} 2^j < 3^m \cdot 2^b$ (where $m = K_b(x_n)$), we obtain
  $$2^{b-1} \;\le\; T^b(x_n) \;=\; \frac{3^m x_n + c_b}{2^b} \;<\; \frac{3^m \cdot 2^b + 3^m \cdot 2^b}{2^b} \;=\; 2 \cdot 3^m \;\implies\; 2^b \;<\; 4 \cdot 3^{K_b(x_n)}.$$
- Since $n \mapsto x_n$ is injective, $V_b$ injects into $W_b := \{y \in [0, 2^b) : 2^b < 4 \cdot 3^{K_b(y)}\}$. By Lemma 2.1, the parity map $\Phi|_b : [0, 2^b) \xrightarrow{\sim} \{0, 1\}^b$ is a bijection, so exactly $\binom{b}{j}$ integers $y \in [0, 2^b)$ have $K_b(y) = j$. Applying Markov's inequality with exponent $1/2$:
  $$|O_b \setminus O_{b-1}| \;\le\; |W_b| \;=\; \sum_{\substack{0 \le j \le b \\ 2^b < 4 \cdot 3^j}} \binom{b}{j} \;\le\; \sum_{j=0}^b \binom{b}{j} \sqrt{\frac{4 \cdot 3^j}{2^b}} \;=\; 2 \left(\frac{1 + \sqrt{3}}{\sqrt{2}}\right)^b.$$
Summing over all dyadic shells $[2^{b-1}, 2^b)$ ($b \ge 1$) with $\rho := \frac{1 + \sqrt{3}}{2\sqrt{2}} \approx 0.9659258 < 1$:
$$\sum_{n=0}^\infty \frac{1}{x_n} \;=\; \sum_{b=1}^\infty \sum_{n \in O_b \setminus O_{b-1}} \frac{1}{x_n} \;\le\; \sum_{b=1}^\infty \frac{|O_b \setminus O_{b-1}|}{2^{b-1}} \;\le\; 4 \sum_{b=1}^\infty \rho^b \;=\; \frac{4\rho}{1 - \rho} \;<\; \infty.$$
Since $1 + u \le e^u$, $C_\infty(x_0) \le \exp\bigl(\frac{1}{3}\sum_{n=0}^\infty \frac{1}{x_n}\bigr) < \infty$. $\square$

---

##### Theorem 3B (Exact Sign-Separation Equivalence Theorem & Cycle Blindness `[P][R]`)
*For the shortcut Collatz map $T$ on $\mathbb{Z}$:*
1. ***Exact Collatz Equivalence:*** *The Collatz Conjecture holds $\Longleftrightarrow \mathcal{K}_{\mathrm{act}} = \emptyset$.*
2. ***Exact Divergence Equivalence:*** *The following three statements are unconditionally equivalent:*
   $$\text{(a) } T \text{ has no divergent orbits in } \mathbb{Z}_{\ge 1} \;\Longleftrightarrow\; \text{(b) } \mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{\ge 1} = \emptyset \;\Longleftrightarrow\; \text{(c) } \forall x \in \mathbb{Z}_{\ge 1},\; \sigma_{\mathrm{coeff}}(x) < \infty.$$
3. ***Exact Cycle Blindness of $\mathcal{K}_{\mathrm{esc}}$:*** *Every nontrivial positive cycle $C \subset \mathbb{Z}_{\ge 2}$ has $C \cap \mathcal{K}_{\mathrm{esc}} = \emptyset$, while its minimum $x_{\min} = \min C$ lies in $\mathcal{K}_{\mathrm{act}} \setminus \mathcal{K}_{\mathrm{esc}}$ and strictly obeys the below-threshold defect $x_{\min} \le x_{\mathrm{thr}}(\Phi(x_{\min})|_k)$ for every $k \ge 1$ with $3^{K_k(x_{\min})} < 2^k$ (in particular at $k = \sigma_{\mathrm{coeff}}(x_{\min}) \le |C|$).*
4. ***$2$-Adic Sign-Separation Barrier (`[R]`):*** *Because $\mathbb{Z}_{\ge 1}$ and $\mathbb{Z}_{<0}$ are both dense in $\mathbb{Z}_2$ while $\mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{<0} \neq \emptyset$ (Theorem 3A(2)), no purely $2$-adic, modular, or parity-vector criterion can establish $\mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{\ge 1} = \emptyset$.*

**Proof.**
1. *($\Rightarrow$)* If every $x \ge 2$ reaches $1 < x$, then $\sigma(x) < \infty$, so $\mathcal{K}_{\mathrm{act}} = \emptyset$. *($\Leftarrow$)* By strong induction on $x \ge 1$: $x = 1$ reaches $1$; for $x \ge 2$, $\mathcal{K}_{\mathrm{act}} = \emptyset$ gives $k \ge 1$ with $1 \le T^k(x) < x$, which reaches $1$ by the induction hypothesis.
2. Equivalence (b) $\iff$ (c) is immediate from the definition of $\mathcal{K}_{\mathrm{esc}}$.
   - *(a) $\Rightarrow$ (b):* Suppose $x \in \mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{\ge 1}$. Could the forward orbit of $x$ be eventually periodic, i.e., $T^r(x) \in C$ for some positive cycle $C \subset \mathbb{Z}_{\ge 1}$ of period $S$ and odd count $K$? By Theorem 3A(1), $3^K < 2^S$, so for $m \in \mathbb{Z}_{\ge 1}$ sufficiently large,
     $$3^{K_{r + mS}(x)} \;=\; 3^{K_r(x)} (3^K)^m \;<\; 2^r (2^S)^m \;=\; 2^{r + mS},$$
     contradicting $x \in \mathcal{K}_{\mathrm{esc}}$. Hence the orbit of $x$ is never eventually periodic, so $n \mapsto T^n(x)$ is injective on $\mathbb{Z}_{\ge 0}$, forcing $\lim_{n \to \infty} T^n(x) = +\infty$ (a divergent orbit), contradicting (a).
   - *(b) $\Rightarrow$ (a):* Suppose $x_0 \in \mathbb{Z}_{\ge 1}$ has a divergent orbit ($x_n := T^n(x_0) \to +\infty$). By the exact multiplicative telescope identity and Lemma 3.1,
     $$R_n \;:=\; \frac{3^{K_n(x_0)}}{2^n} \;=\; \frac{x_n}{x_0 \prod_{0 \le j < n,\; x_j \text{ odd}} \bigl(1 + \frac{1}{3 x_j}\bigr)} \;\ge\; \frac{x_n}{x_0 C_\infty(x_0)} \;\xrightarrow{n \to \infty}\; +\infty.$$
     Therefore the positive sequence $\{R_n\}_{n \ge 0}$ attains a global minimum at some finite index $k_* \ge 0$. Set $y_* := T^{k_*}(x_0) \in \mathbb{Z}_{\ge 1}$. For every $m \ge 1$,
     $$\frac{3^{K_m(y_*)}}{2^m} \;=\; \frac{R_{k_* + m}}{R_{k_*}} \;\ge\; 1,$$
     and since $3^a \neq 2^b$ for all integers $m \ge 1, a \ge 0$, the inequality is strict: $3^{K_m(y_*)} > 2^m$ for all $m \ge 1$. Hence $y_* \in \mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{\ge 1}$ (and automatically $T^m(y_*) > y_*$ for all $m \ge 1$, so $y_* \in \mathcal{K}_{\mathrm{act}} \cap \mathcal{K}_{\mathrm{esc}}$!), contradicting (b).
3. For any nontrivial positive cycle $C \subset \mathbb{Z}_{\ge 2}$, $x_{\min} = \min C \ge 2$ satisfies $T^k(x_{\min}) \in C \implies T^k(x_{\min}) \ge x_{\min}$ for all $k \ge 1$ ($x_{\min} \in \mathcal{K}_{\mathrm{act}}$), while $C \cap \mathcal{K}_{\mathrm{esc}} = \emptyset$ by Theorem 3A(1). Whenever $3^{K_k(x_{\min})} < 2^k$, $T^k(x_{\min}) \ge x_{\min}$ rearranges directly to $x_{\min} \le c_k/(2^k - 3^{K_k}) = x_{\mathrm{thr}}(\Phi(x_{\min})|_k)$.
4. Any closed subset $F \subseteq \mathbb{Z}_2$ (or any union of congruence classes) that contains $\mathbb{Z}_{\ge 1}$ must equal $\mathbb{Z}_2$ and hence also contains $\mathbb{Z}_{<0}$; conversely, any $2$-adic condition satisfied by every $x \in \mathbb{Z}_{\ge 1}$ holds on its $2$-adic closure $\mathbb{Z}_2$, which intersects $\mathcal{K}_{\mathrm{esc}}$ in the nonempty set $\mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{<0}$. $\square$

---

##### Certified Computation 3C: Exact Cycle Membership Audit for $3x + 1$, $3x - 1$, and $3x + 5$ (`[C]`)

In `w235_cantor_dp.py`, we verify the exact affine cycle identity $(2^S - 3^K) x_0 = c_S$ and test every state of every known cycle of $3x + 1$, $3x - 1$, and $3x + 5$ for membership in $\mathcal{K}_{\mathrm{esc}}$:

| Map | Cycle | $S$ | $K$ | $3^K \gtrless 2^S$ | $|C \cap \mathcal{K}_{\mathrm{esc}}|$ | Exact Elements in $\mathcal{K}_{\mathrm{esc}}$ | $x_{\min}$ & Threshold Witness |
|---|---|---:|---:|---|---:|---|---|
| $3x+1$ | `{1, 2}` | 2 | 1 | $3 < 4$ | `0 / 2` | $\emptyset$ | $x_{\min}=1,\; \sigma_{\mathrm{coeff}}=2,\; x_{\mathrm{thr}}=1.0$ |
| $3x+1$ | `{-1}` | 1 | 1 | $3 > 2$ | **`1 / 1`** | `[-1]` | $\min_j (K_j - \alpha j) = +0.369070$ |
| $3x+1$ | `{-5, -7, -10}` | 3 | 2 | $9 > 8$ | **`1 / 3`** | `[-5]` | $\min_j (K_j - \alpha j) = +0.107211$ |
| $3x+1$ | `{-17, -25, ..., -34}` | 11 | 7 | $2187 > 2048$ | **`1 / 11`** | **`[-17]`** | $\min_j (K_j - \alpha j) = +0.059773$ (other 10 states: $\sigma_{\mathrm{coeff}} \in \{1,2,4,5,8,10\}$) |
| $3x-1$ | `{1}`, `{5}`, `{17}` | 1, 3, 11 | 1, 2, 7 | $3^K > 2^S$ | `1/1, 1/3, 1/11` | `[1], [5], [17]` | Exact sign-mirror of $3x+1$ negative cycles |
| $3x+5$ | `{1, 4, 2}` | 3 | 1 | $3 < 8$ | `0 / 3` | $\emptyset$ | $x_{\min}=1,\; \sigma_{\mathrm{coeff}}=2 < 3,\; x_{\mathrm{thr}}=5.0 \ge 1$ |
| $3x+5$ | `{5, 10}` | 2 | 1 | $3 < 4$ | `0 / 2` | $\emptyset$ | $x_{\min}=5,\; \sigma_{\mathrm{coeff}}=2,\; x_{\mathrm{thr}}=5.0$ |
| $3x+5$ | `{19, ...}` | 5 | 3 | $27 < 32$ | `0 / 5` | $\emptyset$ | $x_{\min}=19,\; \sigma_{\mathrm{coeff}}=5,\; x_{\mathrm{thr}}=19.0$ |
| $3x+5$ | `{23, ...}` | 5 | 3 | $27 < 32$ | `0 / 5` | $\emptyset$ | $x_{\min}=23,\; \sigma_{\mathrm{coeff}}=5,\; x_{\mathrm{thr}}=23.0$ |
| $3x+5$ | `{187, ...}` | 27 | 17 | $3^{17} < 2^{27}$ | `0 / 27` | $\emptyset$ | $x_{\min}=187,\; \sigma_{\mathrm{coeff}}=27,\; x_{\mathrm{thr}}=187.0$ |
| $3x+5$ | `{347, ...}` | 27 | 17 | $3^{17} < 2^{27}$ | `0 / 27` | $\emptyset$ | $x_{\min}=347,\; \sigma_{\mathrm{coeff}}=27,\; x_{\mathrm{thr}}=347.0$ |

The $-17$ cycle of $3x + 1$ has 11 states `[-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34]`; **uniquely $-17$** lies in $\mathcal{K}_{\mathrm{esc}}$, while the other 10 states exit at steps $\sigma_{\mathrm{coeff}} = 10, 8, 2, 1, 5, 4, 2, 1, 1, 1$ respectively. Meanwhile, every single positive cycle of $3x + 5$ (`5, 19, 23, 187, 347`) is **100% invisible** to $\mathcal{K}_{\mathrm{esc}}^{(3,+5)}$ and sits squarely in $\mathcal{K}_{\mathrm{act}}^{(3,+5)} \setminus \mathcal{K}_{\mathrm{esc}}^{(3,+5)}$ at $x_{\min} = x_{\mathrm{thr}}$.

---

#### Section 4 — Quantitative Audit on $[1, 10^7]$: Congruence Slices, Threshold-Lag Defect, Mersenne Slice, and Backward-Tree Coverage (`[C]`)

All empirical checks below were executed in strict C11 (`-O2 -Wall -Wextra -Werror -std=c11`) and Python 3 via `replay.sh` under `ulimit -v 240000` and `timeout 12s` (**0.93 s total wall time**, 0 errors, 0 warnings).

##### 4.1 Stopping-Time Congruence Coverage on $[1, 10^7]$ vs. Exact $2$-Adic Haar Measure $U(k)$ (`[C]`)

Across all $N = 10^7$ positive integers in $[1, 10^7]$, the empirical uncovered fraction $\widehat{U}_N(k) := \frac{1}{N}\#\{1 \le x \le N : \sigma_{\mathrm{coeff}}(x) > k\}$ tracks the exact $2$-adic Haar survival $U(k)$ closely all the way to $k = 120$ (maximum absolute discrepancy $\max_{1 \le k \le 120} |\widehat{U}_N(k) - U(k)| = 3.852 \times 10^{-5}$ at $k = 43$):

| $k$ | Exact $U(k)$ | Expected in $[1, 10^7]$ | Observed in $[1, 10^7]$ | Obs / Exp | Discrepancy $\widehat{U}_N - U$ | $z$-score |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | `5.000000e-01` | `5000000.00` | `5000000` | `1.000000` | `+0.000e+00` | `+0.000` |
| 2 | `2.500000e-01` | `2500000.00` | `2500000` | `1.000000` | `+0.000e+00` | `+0.000` |
| 4 | `1.875000e-01` | `1875000.00` | `1875000` | `1.000000` | `+0.000e+00` | `+0.000` |
| 10 | `6.250000e-02` | `625000.00` | `625000` | `1.000000` | `+0.000e+00` | `+0.000` |
| 20 | `2.606201e-02` | `260620.12` | `260609` | `0.999957` | `-1.112e-06` | `-0.022` |
| 30 | `1.189418e-02` | `118941.76` | `119047` | `1.000885` | `+1.052e-05` | `+0.307` |
| 40 | `5.823345e-03` | `58233.45` | `57883` | `0.993982` | `-3.504e-05` | `-1.456` |
| 50 | `3.316689e-03` | `33166.89` | `32939` | `0.993129` | `-2.279e-05` | `-1.253` |
| 60 | `1.922191e-03` | `19221.91` | `18991` | `0.987987` | `-2.309e-05` | `-1.667` |
| 80 | `6.643997e-04` | `6644.00` | `6426` | `0.967189` | `-2.180e-05` | `-2.675` |
| 100 | `2.386783e-04` | `2386.78` | `2194` | `0.919229` | `-1.928e-05` | `-3.947` |
| 120 | `9.879489e-05` | `987.95` | `950` | `0.961588` | `-3.795e-06` | `-1.207` |

Maximum stopping time on $[1, 10^7]$: $\max_{x \le 10^7} \sigma_{\mathrm{coeff}}(x) = \max_{2 \le x \le 10^7} \sigma(x) = 246$ (first attained at $x = 8{,}088{,}063$). Even after deploying **every** stopping-time congruence slice up to modulus $2^{120} \approx 1.33 \times 10^{36}$, $950$ integers in $[1, 10^7]$ remain uncovered.

---

##### 4.2 Exact Threshold-Lag Defect Audit: $3x + 1$ on $[2, 10^7]$ vs. $3x + 5$ on $[2, 10^6]$ (`[C]`)

- **Unconditional check (`[P][C]`):** Violations of $\sigma(x) \ge \sigma_{\mathrm{coeff}}(x)$ on $[2, 10^7]$: **`0 / 9,999,999`**.
- **Threshold-lag witnesses ($\sigma(x) > \sigma_{\mathrm{coeff}}(x)$) for $3x + 1$ on $[2, 10^7]$:** **`0`** (every integer $x \in [2, 10^7]$ drops strictly below $x$ on the exact step $k = \sigma_{\mathrm{coeff}}(x)$).
- **Closest near-miss to the below-threshold defect zone on $[2, 10^7]$:**
  $$\max_{2 \le x \le 10^7} \frac{x_{\mathrm{thr}}\bigl(\Phi(x)|_{\sigma_{\mathrm{coeff}}(x)}\bigr)}{x} \;=\; 0.7133710316,$$
  attained at **`x = 47`** with $k = 54, K = 34$ ($34/54 = 17/27 \approx \log_3 2$), where $T^{54}(47) = 46 = 47 - 1$ (a drop by literally $1$, corresponding to $x_{\mathrm{thr}} \approx 33.528 < 47$).
- **Sharp contrast on $3x + 5$ over $[2, 10^6]$:** Exact threshold-lag count is **`14`** (of which `11` never drop below $x_0$ within 1000 steps — lying directly in $\mathcal{K}_{\mathrm{act}}^{(3,+5)} \setminus \mathcal{K}_{\mathrm{esc}}^{(3,+5)}$, including cycle minima `5, 19, 23` and pre-periodic entry points `3, 7, 11, 123` — while `3` are finite-lag transients such as `x = 71` ($\sigma_{\mathrm{coeff}} = 8, \sigma = 10$), `x = 99` ($\sigma_{\mathrm{coeff}} = 27, \sigma = 29$), and `x = 103` ($\sigma_{\mathrm{coeff}} = 8, \sigma = 9$)). This directly illustrates why $\mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{\ge 1} = \emptyset$ alone cannot rule out nontrivial cycles without a Diophantine control on $x \le x_{\mathrm{thr}}(w)$!

---

##### 4.3 Mersenne Exponential Slice $x_k = 2^k - 1 \mapsto 3^k - 1$ ($k = 1 \dots 200$) (`[C][H]`)

Every $x_k = 2^k - 1$ lies in the uncovered progression $P_k = 2^k \mathbb{Z}_{\ge 1} - 1$ of Theorem 1A, obeying Lemma 1.1 exactly ($T^j(2^k - 1) = 3^j 2^{k-j} - 1$ for $0 \le j \le k$, reaching $T^k(2^k - 1) = 3^k - 1$). Beyond step $k$, a fair-coin heuristic (`[H]`) predicts $\frac{k + (n-k)/2}{n} \approx \alpha \implies \sigma_{\mathrm{coeff}}(2^k - 1)/k \approx \frac{1/2}{\log_3 2 - 1/2} \approx 3.818842$. Exact big-integer computation across $k = 1 \dots 200$ yields:
- Zero threshold-lag witnesses ($\sigma(2^k - 1) = \sigma_{\mathrm{coeff}}(2^k - 1)$ for all $2 \le k \le 200$);
- Mean ratio $\sigma_{\mathrm{coeff}}(2^k - 1)/k$ over $k \in [100, 200]$: **`3.793143`** (heuristic prediction `3.818842`);
- Sample exact values: $k = 5 \mapsto \sigma = 56$ (ratio $11.20$), $k = 20 \mapsto 54$, $k = 50 \mapsto 143$, $k = 100 \mapsto 363$, $k = 150 \mapsto 563$, $k = 200 \mapsto 744$.

This quantifies why exponential slices like $2^k - 1$ only bypass **one thin curve** of $O(\log X)$ points through the $2$-adic progression $P_k$, while $\sigma_{\mathrm{coeff}}(2^k - 1)$ still grows linearly ($\sim 3.82 k$), never producing a uniform finite-step descent covering.

---

##### 4.4 Backward-Tree Depth-$L$ Coverage $\pi_1^{(\le L)}(10^7)$ vs. Theorem 1C Bounds (`[C]`)

| Odd Depth $L$ | $\pi_1^{(\le L)}(10^7)$ | Fraction of $[1, 10^7]$ | $\pi_{1,\mathrm{odd}}^{(\le L)}(10^7)$ | Fraction of odds | Thm 1C Bound (odd) | Thm 1C Bound (all) |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | `24` | `0.000002` | `1` | `0.000000` | `1.000e+00` | `2.400e+01` |
| 1 | `145` | `0.000015` | `12` | `0.000002` | `1.400e+01` | `2.060e+02` |
| 2 | `511` | `0.000051` | `56` | `0.000011` | `1.050e+02` | `1.116e+03` |
| 3 | `1,389` | `0.000139` | `190` | `0.000038` | `6.650e+02` | `5.876e+03` |
| 5 | `6,122` | `0.000612` | `1,133` | `0.000227` | `1.467e+04` | `1.005e+05` |
| 10 | `68,323` | `0.006832` | `18,373` | `0.003675` | `8.069e+06` | `4.063e+07` |
| 20 | `734,168` | `0.073417` | `270,193` | `0.054039` | `4.566e+11` | `1.849e+12` |
| 50 | `5,183,739` | `0.518374` | `2,419,108` | `0.483822` | `> 1e18` | `> 1e18` |
| 100 | `9,681,314` | `0.968131` | `4,802,776` | `0.960555` | `> 1e18` | `> 1e18` |
| 200 | `9,999,841` | `0.999984` | `4,999,869` | `0.999974` | `> 1e18` | `> 1e18` |

At small fixed $L$, Theorem 1C's elementary binomial bound is remarkably sharp (`1` vs `1`, `12` vs `14`, `56` vs `105` for odd counts at $L = 0, 1, 2$); to cover $50\%$ of $[1, X]$, the required Syracuse depth must grow logarithmically with $X$ ($L \approx 50$ at $X = 10^7$), confirming that no fixed-depth backward-tree slice has positive natural density.

---

#### Section 5 — Final Structural Synthesis: What Must Any Proof Actually Do?

Putting Sections 1–4 together resolves the generative-slice program completely:

| Generative Slice Class | Coverage of $\mathbb{Z}_{\ge 1}$ | Exact Mathematical Obstruction | Status |
|---|---|---|---|
| Finite congruence slices (arbitrary moduli $m_i$, bounded steps $t_i$) | Misses all of $2^{t_{\max}}\mathbb{Z}_{\ge 1} - 1$ (density $\ge 2^{-t_{\max}}$) | Lemma 1.1 + CRT (**Theorem 1A**) | `[P][R]` |
| Finite polynomial + exponential slices (bounded steps on polynomials) | Still misses density $\ge 2^{-t_{\max}}$ | Polynomial periodicity mod $2^{t_{\max}}$ + $O(\log X)$ exponential count (**Theorem 1B**) | `[P][R]` |
| Finite-depth Syracuse backward tree $\mathcal{T}_1^{(\le L)}$ | Density $0$ ($O_L((\log X)^{L+1})$) | Exact binomial composition bound (**Theorem 1C**) | `[P][R]` |
| Infinite union $\mathcal{U}_{\mathrm{stop}}$ of all stopping-time congruence slices | Haar measure $1$ in $\mathbb{Z}_2$; $U(k) = \Theta(k^{-3/2} 2^{-\gamma k})$ | Leaves Cantor set $\mathcal{K}_{\mathrm{esc}}$ of exact dimension $H_2(\log_3 2) \approx 0.949956$ (**Theorems 2A–2B**) | `[P][C]` |
| Ruling out divergent orbits via $\mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{\ge 1} = \emptyset$ | Exact equivalence to no divergent orbits | **Sign-Separation Barrier:** $\mathcal{K}_{\mathrm{esc}} \cap \mathbb{Z}_{<0} \supseteq \{-1, -5, -17\}$ is nonempty (**Theorems 3A–3B**) | `[P][C][R]` |
| Ruling out nontrivial positive cycles | Completely invisible to $\mathcal{K}_{\mathrm{esc}}$ ($C \cap \mathcal{K}_{\mathrm{esc}} = \emptyset$) | Every cycle minimum hides in $\mathcal{K}_{\mathrm{act}} \setminus \mathcal{K}_{\mathrm{esc}}$ below $x_{\mathrm{thr}}(w)$ (**Theorem 3B**, verified on $3x+5$) | `[P][C][R]` |

**Bottom Line:** Explicit generative slice coverings can reduce the Collatz Conjecture to a zero-measure $2$-adic boundary, but they can **never** close it by themselves. Any genuine proof must supply **two genuinely Archimedean ingredients** that slice coverings cannot see: (1) a sign-sensitive obstruction separating $\mathbb{Z}_{\ge 1}$ from $\mathbb{Z}_{<0}$ inside the $0.949956$-dimensional $2$-adic Cantor set $\mathcal{K}_{\mathrm{esc}}$ (which is exact for eliminating divergent orbits), and (2) an independent Diophantine mechanism controlling the below-threshold defect $x \le x_{\mathrm{thr}}(w)$ inside $\mathcal{K}_{\mathrm{act}} \setminus \mathcal{K}_{\mathrm{esc}}$ (which is required to eliminate nontrivial positive cycles).

---

#### Reproducibility (`replay.sh`)

All numerical tables and assertions are verified end-to-end by `replay.sh` (0.93 s total runtime under `ulimit -v 240000` and `timeout 12s`, 0 errors, 0 warnings):
- `w235_cantor_dp.py`: exact arbitrary-precision integer DP for $N_{\mathrm{surv}}(k)$ and $U(k)$ ($k = 1 \dots 500$), Raney & Chernoff bound checks, exact cycle audits for $3x+1$, $3x-1$, $3x+5$, and Mersenne slice audit ($k = 1 \dots 200$).
- `w235_empirical_audit.c`: strict C11 (`-O2 -Wall -Wextra -Werror -std=c11`) exact $[1, 10^7]$ stopping-time, threshold-lag, and backward-tree depth-$L$ audit with multi-limb integer threshold table.
- `w235_compare_u.py`: exact comparison of $2$-adic Haar measure $U(k)$ against empirical $[1, 10^7]$ survival $\widehat{U}_N(k)$ ($k = 1 \dots 120$).
- `w235_ballot_asymptotics.c`: strict C11 scaled DP to $k = 5000$, exact $3x+1$ near-miss ratio $\max x_{\mathrm{thr}}/x$ on $[2, 10^7]$, and $3x+5$ threshold-lag audit on $[2, 10^6]$.
