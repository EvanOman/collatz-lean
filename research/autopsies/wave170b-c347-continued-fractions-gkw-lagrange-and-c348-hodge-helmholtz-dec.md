# Wave 170B: Continents 347–348 (Tests 374–375, Candidate Dossier #140)

**Scope:** Two orthogonal fast-kill continents (`0 LOC` Lean per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)), independently replay-verified in exact-arithmetic & residual-certified C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`):

- **Continent 347 (`Test 374`):** *Continued Fractions, the Gauss–Kuzmin–Wirsing Transfer Operator, Exact Khinchin–Lévy Scaling, BHK Dedekind Sums, & Lagrange/Markov Approximation Spectra* (`5.04 s` replay, `0` errors).
- **Continent 348 (`Test 375`):** *Combinatorial Hodge–Helmholtz Decomposition & Discrete Exterior Calculus (HodgeRank)* — Exact Orthogonal Gradient/Curl/Harmonic Flows & Simplicial `1`-Laplacians (`6.90 s` replay, worst-case Hodge cert err `4.25\times 10^{-15}`).

## Cross-Continent Executive Synthesis & Gate-0 Verdict

| Continent | Test | Core Headline Theorems (`[P]` / `[C]`) | Key Refutations (`[R]`) | Gate-0 Filter? |
|---|---|---|---|---|
| **C347** (Continued Fractions / GKW / Dedekind / Lagrange) | `374` | **Cycle-Sum Parity-Sign Selection & Altitude Forcing** (`339/339` obey `d>0\iff` odd-index convergents, `8/8` above altitude threshold are exact convergents); **`a_9=23` Immunity vs `a_2=9` Hall-Ray Theorem** (`a_9=23` in `\log_2 3` amplifies forbidden lower convergent `1054/665<\log_2 3` [`L=23.88`], whereas `a_2=9` in `\log_2 5` amplifies upper `7/3>\log_2 5` [`L=9.74`], producing the only `2` Hall-ray cycles in the atlas: `5x+1, x_{\min}=13,17`); `18`-digit GKW Wirsing `\lambda_2=-0.30366300289873266` (`err 3.0\times 10^{-18}`); **Double-Sided Diophantine U-Curve** on `T^m(x)/x`; **Exact `2`-Adic Valuation-Lock CF Defect** `-\frac{8(\ln 2)^2}{\pi^2}=-0.38945` (`9,879` BHK Dedekind pairs `0` errs) | Refutes `3x+1` vulnerability at `a_9=23`; refutes GKW/Khinchin–Lévy/Dedekind separation across orbits & `Q_k`; unmasks raw `BS_L_red` (`z=-17.30`), `L_maxmin` (`-16.06`), `Zaremba5` (`+2.32`), & Dedekind scaling (`+5.81`) as integrality/denominator-size tautologies (`L_mm_Porter_res z=+0.05`, `GK_KL_log2x z=+0.26` on `x_{\min}\ge |d|`) | **NO (`0`)** — every scale-invariant & denominator-free CF/GKW/Khinchin–Lévy observable is null on `x_{\min}\ge |d|` |
| **C348** (Combinatorial Hodge–Helmholtz & DEC `1`-Laplacians) | `375` | **Eulerian Solenoidal & Effective-Resistance Dipole Law** (`f_{\mathrm{grad}}(Y_{\mathrm{mult}})=f_{\mathrm{grad}}(Y_{\mathrm{drift}})\equiv 0`, `\|Y_{\mathrm{grad}}(Y_{\mathrm{ind}})\|_2^2=R_{\mathrm{eff}}(x_*,y_*)\mathbf{1}_{p\nmid d}`, `4` universal affine triangles on `K_p`); **Universal Binary de Bruijn Conjugacy & Contractible Cone Theorem** (`G_k^{(q,d)}\cong B(2,k)` & `P_k^{(q,d)}` **identically isomorphic across all `5` maps including `5x+1`**, `Cl(P_k)` contractible `\beta_1\equiv 0`, stationary current `100%` pure curl); **Exact Acyclicity–Gradient Equivalence** on `\mathcal{T}_N`; **Band Harmonicity `(0, 0.1, 0.9)` & Interval-Nerve Vanishing / Octave-Connectivity Theorem** (`\beta_1(K_{\mathrm{oct}})\equiv 0`; `\beta_0(K_{\mathrm{oct}})\equiv 1` whenever `d<0` or `x_{\min}\ge d>0`) | Refutes HodgeRank Lyapunov separation (`Y_{\log}` is `100%` gradient even with cycles; `X=10^9` collapses all `5` maps to `f_{\mathrm{grad}}=1.000000`); refutes `2`-step vorticity (`|z|\le 0.68` on `Y_{\mathrm{sym}}`) & `339`-cycle Hodge signatures (`|z_W|\le 1.68`, `|\rho(s_v^*,\log_2 x)|=0.8948 vs 0.8948`, `z=+0.01`; `12/12` `\beta_0>1` outlier bridges dipped to `x'_{\min}<d`) | **NO (`0`)** — `d`-isomorphism on `K_p`, `5`-map Terras conjugacy on `G_k`/`P_k`/`P_k^\circ`, and complete asymptotic cycle null |

---

# Continued Fractions, the Gauss–Kuzmin–Wirsing Transfer Operator, Khinchin–Lévy Scaling, and the Lagrange–Markov Spectrum on Collatz Ratios, Cycles, and Böhm–Sontag Sums

## Executive Summary and Gate-0 Verdict

We investigate continued-fraction (CF) geometry, the Gauss–Kuzmin–Wirsing (GKW) transfer operator $G$, exact Khinchin–Lévy and Heilbronn–Porter scaling, Barkan–Hickerson–Knuth (BHK) Dedekind sums, and the Lagrange–Markov Diophantine approximation spectrum across affine Syracuse maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `3x-5`), their mod-$2^k$ parity-vector bijections $Q_k^{(q,d)}$, multi-step orbit ratios $T^m(x)/x$, and the canonical 339-cycle primitive positive real-cycle atlas (`3x+d` for odd $|d| \le 255$, $\gcd(C, 6|d|) = 1$, plus `3` `5x+1` cycles) compared against `5x` matched $(K, S)$ rational bridges. All rational CF expansions, continuants, Böhm–Sontag identities, and Dedekind sums are computed in exact integer arithmetic (`int64_t`, `__int128`, and 512-bit `U512`); the GKW spectrum is certified in 80-bit `long double` to $< 10^{-16}$.

**Gate-0 Verdict — FAILED (Exact Structural & Asymptotic Null) `[P]/[C]/[R]`:** Continued-fraction complexity, GKW transfer-operator projections, Khinchin–Lévy constants, Zaremba bounds, Dedekind sums, and Lagrange–Markov qualities do **not** separate `3x+1` from cycling maps beyond trivial drift sign ($\log_2(q/4)$) and finite-range cycle containment, nor do they separate asymptotic real cycles ($x_{\min} \ge |d|$) from matched $(K, S)$ rational bridges once integrality tautologies ($|2^S - q^K| \mid d B(\mathbf{v})$) and denominator-size scaling are controlled. Instead, we establish exact number-theoretic laws governing every observed deviation: (i) strict **Parity-Sign Selection** forcing $d > 0$ cycles onto odd-index upper convergents and ruling out the $a_9 = 23$ super-convergent $1054/665 < \log_2 3$ for `3x+1`; (ii) **Benford–Gauss–Kuzmin Equivalence** on binary significands $x_t/2^{\lfloor \log_2 x_t \rfloor} - 1$; (iii) a **Double-Sided Diophantine U-Curve** on $T^m(x)/x$ transitioning at $m^* \approx (\log_2 x)/4$; and (iv) an exact **2-Adic Valuation-Lock CF Defect** $-\frac{8(\ln 2)^2}{\pi^2} = -0.38945$ on $Q_k^{(q,d)}(x)/x$ that vanishes completely on odd inputs.

*Epistemic tags:* `[P]` proved mathematically; `[C]` computationally certified with deterministic self-checks (`0` errors); `[R]` hypothesis refuted; `[H]` heuristic remark.

---

## 1. Exact Continued Fractions of $\log_2 q$ and the Lagrange–Markov Cycle Spectrum (Pillar 1)

### 1.1 Pure-Integer Certified Continued Fractions and Convergent Parity Selection

For odd $q \in \{3, 5\}$, the rational inequality $P/Q < \log_2 q \iff 2^P < q^Q$ allows exact pure-integer certification of the continued fraction $\log_2 q = [a_0; a_1, a_2, \dots]$ via multi-limb binary exponentiation (`0` floating-point trust) and exact `__int128` unimodular determinant checks $p_n q_{n-1} - q_n p_{n-1} = (-1)^{n-1}$ `[C]`. We certify the first `10` convergents of $\log_2 3 = [1; 1, 1, 2, 2, 3, 1, 5, 2, 23, \dots]$ through $p_9/q_9 = 24727/15601$ and the first `9` convergents of $\log_2 5 = [2; 3, 9, 2, 2, 4, 6, 2, 1, \dots]$ through $p_8/q_8 = 29384/12655$.

**Theorem 1.1 (Cycle-Sum Diophantine Identity, Parity-Sign Selection, & Altitude Forcing) `[P]`.** *Let $C = (x_0, \dots, x_{K-1})$ be any positive rational or integer cycle of $T^{(q,d)}(x) = (qx+d)/2^{v_2(qx+d)}$ with valuation sum $S = \sum_{i=0}^{K-1} v_i$, Lagrange quality $L_C = \bigl(K|S - K\log_2 q|\bigr)^{-1}$, and lowest-terms ratio $S'/K' = S/K$ ($g = \gcd(S, K)$, $L_C^{\mathrm{red}} = g^2 L_C$). Then:*
1. *(Exact Cycle-Sum Identity)* $S - K\log_2 q = \frac{1}{\ln 2}\sum_{i=0}^{K-1}\ln\!\left(1 + \frac{d}{q x_i}\right)$.
2. *(Parity-Sign Selection)* *Every $d > 0$ cycle has $S/K > \log_2 q$ (upper approximation; if convergent, index $n$ MUST be odd), and every $d < 0$ cycle has $S/K < \log_2 q$ (lower approximation; if convergent, index $n$ MUST be even).*
3. *(Large-Altitude Convergent Forcing)* *If $x_{\min} > \frac{2|d|K^2}{q\ln 2} + \mathbf{1}_{d<0}\frac{|d|}{q}$, then $L_C > 2$, and by Legendre's theorem $S'/K'$ MUST be an exact convergent $p_n/q_n$ of $\log_2 q$ with $n \equiv \mathbf{1}_{d>0} \pmod 2$.*

*Proof.* Multiplying $2^{v_i} x_{i+1} = q x_i + d$ over $i = 0, \dots, K-1$ cancels $\prod x_i$ and yields $2^S = q^K \prod_{i=0}^{K-1}(1 + d/(qx_i))$; taking $\log_2$ gives (1). Since $x_i > 0$ and $q x_i + d > 0$, every term $\ln(1 + d/(qx_i))$ has the sign of $d$, proving (2) because convergents alternate strictly ($p_{2m}/q_{2m} < \log_2 q < p_{2m+1}/q_{2m+1}$). For (3), $\ln(1+u) < u$ for $u > 0$ and $-\ln(1-u) < u/(1-u)$ for $u \in (0,1)$ give $K|S - K\log_2 q| < \frac{|d|K^2}{(q x_{\min} - \mathbf{1}_{d<0}|d|)\ln 2} < \frac{1}{2}$, so $L_C^{\mathrm{red}} \ge L_C > 2$; Legendre's theorem forces $S'/K'$ to be a convergent. $\square$

**Corollary 1.2 (Why `3x+1` Misses $a_9 = 23$ While `5x+1` Hits $a_2 = 9$ Inside Hall's Ray) `[P]`.** *In $\log_2 3$, the anomalously large partial quotient $a_9 = 23$ follows the **even-index (lower)** convergent $p_8/q_8 = 1054/665 < \log_2 3$ ($L = 23.8769$, deep in Hall's ray $[F, \infty)$, $F = 4.52782957\dots$). By Theorem 1.1(2), $1054/665$ is algebraically forbidden for every $d > 0$ map (including `3x+1`); its flanking upper convergents $485/306$ ($L = 2.2159 < \sqrt{5}$) and $24727/15601$ ($L = 2.4419$) lie outside Hall's ray and require harmonic mean altitudes $\bar{x} \approx 9.98 \times 10^4$ and $2.86 \times 10^8$ respectively (already ruled out by direct verification of $x_{\min} > 2^{68}$). By contrast, in $\log_2 5 = [2; 3, 9, \dots]$, the large quotient $a_2 = 9$ follows the **odd-index (upper)** convergent $p_1/q_1 = 7/3 > \log_2 5$ ($L = 9.7421 > F$) with tiny Böhm–Sontag denominator $2^7 - 5^3 = 3$, directly enabling the two famous nontrivial `5x+1` cycles ($x_{\min} = 13, 17$).* $\square$

| $n$ | $a_n$ | $p_n/q_n$ ($\log_2 3$) | Side | $p_n - q_n \log_2 3$ | $L(p_n/q_n)$ | `3x+1` req. $\bar{x}$ | Atlas $d>0$ / $d<0$ |
|---|---|---|---|---|---|---|---|
| 0 | 1 | `1/1` | LOWER | `-5.8496e-01` | `1.7095` | Forbidden ($d<0$) | `0` / `1` |
| 1 | 1 | `2/1` | UPPER | `+4.1504e-01` | `2.4094` | `1.16e+00` | `38` / `0` |
| 2 | 1 | `3/2` | LOWER | `-1.6993e-01` | `2.9425` | Forbidden ($d<0$) | `0` / `18` |
| 3 | 2 | `8/5` | UPPER | `+7.5188e-02` | `2.6600` | `3.20e+01` | `11` / `0` |
| 4 | 2 | `19/12` | LOWER | `-1.9550e-02` | `4.2626` | Forbidden ($d<0$) | `0` / `13` |
| 5 | 3 | `65/41` | UPPER | `+1.6537e-02` | `1.4748` | `1.19e+03` | `2` / `0` |
| 6 | 1 | `84/53` | LOWER | `-3.0125e-03` | `6.2631` | Forbidden ($d<0$) | `0` / `0` |
| 7 | 5 | `485/306` | UPPER | `+1.4748e-03` | `2.2159` | `9.98e+04` | `0` / `0` |
| 8 | 2 | `1054/665` | LOWER | `-6.2980e-05` | `23.8769` | Forbidden ($d<0$) | `0` / `0` |
| 9 | 23 | `24727/15601` | UPPER | `+2.6249e-05` | `2.4419` | `2.86e+08` | `0` / `0` |

### 1.2 Complete 339-Cycle Lagrange–Markov Audit

Across all `339` canonical primitive positive real cycles (`336` for `3x+d` with $|d| \le 255$, `3` for `5x+1`, $\max K = 89$, $\max S = 162$) `[C]`:
- **Identity & Parity Verification:** Max cycle-sum identity error `9.541e-18` (`0` violations); Parity-Sign Selection `339/339` (`0` violations); Legendre's theorem ($L_C^{\mathrm{red}} > 2 \implies$ exact convergent) `0` violations; Altitude-Forcing threshold satisfied by `8/8` cycles (`100%` exact convergents).
- **Rational Classification of $S'/K'$:** `85/339` (`25.1%`) exact convergents, `58/339` (`17.1%`) semiconvergents, `196/339` (`57.8%`) neither. Stratified over $K \ge 2$: for $x_{\min} < |d|$ (`N=165`), mean $L_C = 0.0496$ and `0` cycles have $L_C > 2$; for $x_{\min} \ge |d|$ (`N=166`), mean $L_C = 1.0008$ (`20.2x` higher) and `18` cycles have $L_C > 2$.
- **Lagrange–Markov Spectrum Counts (unreduced $L_C$):** `19` exceed Legendre ($2$) and Hurwitz ($\sqrt{5} \approx 2.2361$); `11` exceed Markov #2 ($\sqrt{8} \approx 2.8284$); `10` exceed Markov #3 ($\sqrt{221}/5 \approx 2.9732$); and **only `2` cycles** enter Hall's ray ($L_C > F \approx 4.52783$): the two `5x+1` cycles at $S/K = 7/3$ ($x_{\min} = 13, 17$, $L_C = 9.7421$, $\widehat{L}_C = 9.69$, while the third `5x+1` cycle $x_{\min} = 1$ sits at the semiconvergent $5/2$ with $L_C = 1.4039$).
- **Record `3x+d` Cycles:** Ranks `#3–#10` are **eight** distinct primitive cycles of `3x-23` at the even convergent $19/12$ ($x_{\min} \in [2263, 4819]$, $L_C = 4.2626$, $\widehat{L}_C = 4.265$–$4.266$), enabled because $3^{12} - 2^{19} = 7153 = 23 \times 311$ cancels $|d| = 23$ from the Böhm–Sontag denominator. Rank `#11` is `3x-1` at $3/2$ ($x_{\min} = 5$, $L_C = 2.9425$); ranks `#12–#15` are `3x+13` cycles at $8/5$ ($x_{\min} \in [211, 287]$, $L_C = 2.6600$, where $2^8 - 3^5 = 13 = d$ cancels the denominator completely). The two atlas cycles at the `n=5` upper convergent $65/41$ ($L_C = 1.4748$) similarly exploit the small odd divisors $19, 29 \mid (2^{65} - 3^{41})$.

| Atlas Rank | Map | $S/K$ | $x_{\min}$ | Exact $L_C$ | Cycle-Sum $\widehat{L}_C$ | Convergent & Spectrum Band |
|---|---|---|---|---|---|---|
| `#1, #2` | `5x+1` | `7/3` | `13, 17` | `9.7421` | `9.6856, 9.6985` | `CONV n=1` ($\log_2 5$), **Hall's ray** ($> 4.5278$) |
| `#3–#10` | `3x-23` | `19/12` | `2263–4819` | `4.2626` | `4.2651–4.2663` | `CONV n=4` ($\log_2 3$), above Markov #3 (`2.9732`) |
| `#11` | `3x-1` | `3/2` | `5` | `2.9425` | `3.0325` | `CONV n=2` ($\log_2 3$), above Markov #2 ($\sqrt{8}$) |
| `#12–#15` | `3x+13` | `8/5` | `211–287` | `2.6600` | `2.6418–2.6448` | `CONV n=3` ($\log_2 3$), above Hurwitz ($\sqrt{5}$) |
| *(ctrl)* | `5x+1` | `5/2` | `1` | `1.4039` | `1.2997` | `SEMICONV` ($\log_2 5$), below Legendre (`2.0`) |

---

## 2. Gauss–Kuzmin–Wirsing Transfer Operator $G$ and Orbit Dynamics (Pillar 2)

### 2.1 Certified 18-Digit GKW Spectrum

We discretize $(Gf)(x) = \sum_{k=1}^{\infty} \frac{1}{(x+k)^2} f\!\left(\frac{1}{x+k}\right)$ in the unweighted Legendre basis $P_m(2x-1)$ on $[0, 1]$ using $N = 28$ Gauss–Legendre collocation nodes and a 12-order automatic-differentiation Euler–Maclaurin tail ($K_0 = 64$, $R = 6$ Bernoulli terms, exploiting $\int_{K_0}^\infty (x+t)^{-2} P_m(\frac{2}{x+t}-1)\,dt = \frac{1}{2}\int_{-1}^{2/(x+K_0)-1} P_m(s)\,ds$). Shifted Rayleigh-quotient inverse iteration in 80-bit `long double` certifies the leading five eigenvalues `[C]`:

| $k$ | Certified $\lambda_k(G)$ | Residual $\|Mv - \lambda v\|_\infty$ | Reference Error |
|---|---|---|---|
| 1 | `+1.00000000000000000` | `2.71e-19` | `1.63e-19` |
| 2 | `-0.30366300289873266` (Wirsing) | `7.91e-18` | `2.95e-18` |
| 3 | `+0.10088450929310407` | `6.78e-21` | `5.24e-17` |
| 4 | `-0.03549615902165985` | `1.52e-20` | — |
| 5 | `+0.01284379036244021` | `9.74e-21` | — |

The invariant right eigenfunction matches $\rho_{\mathrm{GK}}(x) = \frac{1}{(1+x)\ln 2}$ pointwise on `101` grid points to max error `2.288e-17`, with exact biorthogonality $\langle \psi_1, v_{2,L} \rangle = 6.21 \times 10^{-21}$ and $\int_0^1 \psi_2(x)\,dx = 6.05 \times 10^{-18}$ `[C]`. Because exact left eigenfunctions of $G$ are distributions on holomorphic functions (unbounded in $L^\infty[0,1]$), we form the bounded degree-10 Koopman dual functional $\phi_2^*(u) = \sum_{r=0}^9 (2r+1) w_{2,r}^{(10)} P_r(2u-1)$ (normalized so $\langle \mathrm{Unif}, \phi_2^* \rangle = +1$, with $\lambda_2^{(10)} = -0.3036630642$ and $\langle \rho_{\mathrm{GK}}, \phi_2^* \rangle = -1.09 \times 10^{-8}$) for low-variance empirical projections $W_2(f) = \mathbb{E}_f[\phi_2^*(U)]$.

### 2.2 Benford–Gauss–Kuzmin Equivalence and 5-Map Orbit Gauss-Map Dynamics

**Theorem 2.1 (Benford–GK Equivalence & 1-Step Atomic Degeneracy) `[P]`.**
1. *For any odd $(q, d)$ and odd $x > |d|$, the 1-step scaled ratio $2^v T(x)/x = q + d/x$ has deterministic CF bounded by $\mathrm{CF}(x/|d|)$: specifically $L(q + 1/x) = 1$ ($[q; x]$) for $d = 1$ and $L(q - 1/x) = 2$ ($[q-1; 1, x-1]$) for $d = -1$. Consequently $\{T(x)/x\} = \{q/2^v + d/(2^v x)\}$ concentrates singularly on the discrete dyadic atoms $\{q/2^v\}$ ($v \ge 1$) and is maximally non-Gauss–Kuzmin.*
2. *Conversely, if $\{\log_2 x_t\} \sim \mathrm{Unif}[0, 1)$ (Benford's law), then the binary significand fractional part $u_{\mathrm{sig}}(x_t) = x_t / 2^{\lfloor \log_2 x_t \rfloor} - 1 = 2^{\{\log_2 x_t\}} - 1 \in [0, 1)$ has exact probability density $\frac{1}{(1+u)\ln 2} = \rho_{\mathrm{GK}}(u)$ (`W_2 = 0`), while Gauss-map iterates $T_G^r(\{\log_2 x_t\})$ decay along $\phi_2^*$ at the exact Wirsing rate $W_2(r) = \lambda_2^r = (-0.303663\dots)^r$.* $\square$

Evaluated across `4,096` 56-bit Haar odd seeds $\times$ `32` odd steps (`131,072` states/map, exact `unsigned __int128`) `[C]`:

| Map | $\{T(x)/x\}$ TV / KL / $W_2$ | $u_{\mathrm{sig}}$ TV / KL / $W_2$ | $\{\log_2 x\}$ TV / KL / $P(a_1=1)$ | $W_2(T_G^r(\{\log_2 x\}))$ for $r=0,1,2,3$ (ratio $r_1/r_0$) |
|---|---|---|---|---|
| `3x+1` | `0.738` / `1.633` / `-2.027` | `0.0029` / `0.00003` / `+0.033` | `0.088` / `0.021` / `0.5018` | `+1.019, -0.328, +0.113, -0.048` (`-0.322`) |
| `3x-1` | `0.737` / `1.626` / `-2.033` | `0.0029` / `0.00003` / `+0.033` | `0.088` / `0.021` / `0.5018` | `+1.019, -0.328, +0.113, -0.049` (`-0.322`) |
| `3x+5` | `0.738` / `1.628` / `-1.971` | `0.0029` / `0.00003` / `+0.033` | `0.088` / `0.021` / `0.5018` | `+1.019, -0.328, +0.114, -0.050` (`-0.322`) |
| `5x+1` | `0.738` / `1.622` / `-8.262` | `0.0035` / `0.00004` / `+0.026` | `0.088` / `0.021` / `0.5024` | `+1.023, -0.304, +0.099, -0.010` (`-0.297`) |
| `3x-5` | `0.738` / `1.638` / `-2.038` | `0.0029` / `0.00003` / `+0.033` | `0.088` / `0.021` / `0.5018` | `+1.019, -0.328, +0.113, -0.050` (`-0.321`) |

All four `3x+d` maps are statistically indistinguishable to 3–4 digits (`u_sig` KL $= 3\times 10^{-5}$, matching the finite-sample floor; $P(a_1=1)$ on $\{\log_2 x\}$ hits $1/2$ as expected for $\mathrm{Unif}[0,1]$, vs $\log_2(4/3) = 0.41504$ for GK); `5x+1` differs on $\{T(x)/x\}$ $W_2$ solely because its dyadic atoms sit at $\{5/2^v\}$ rather than $\{3/2^v\}$. Exact 1-step checks confirm $L(q+d/x) \equiv 1$ (`3x+1`, `5x+1`), $L \equiv 2$ (`3x-1`), $L \in [1,4]$ (`3x+5`), and $L \in [2,5]$ (`3x-5`) across all `4,096` seeds (`0` violations) `[C]`.

### 2.3 Multi-Step Orbit Ratios $T^m(x)/x$: The Double-Sided Diophantine U-Curve

**Theorem 2.2 (Double-Sided Diophantine U-Curve for $T^m(x)/x$) `[P]`.** *Write $T^m(x)/x = q^m/2^{S_m} + B_m(x)/(2^{S_m} x)$ where $S_m \approx 2m$ and $B_m(x) = d \sum_{j=0}^{m-1} q^{m-1-j} 2^{A_j}$ scales as $|d|\, 2^{S_m - v_{m-1}}$ ($q=3$) or $|d|\, 5^{m-1}$ ($q=5$). Then the exact CF of $T^m(x)/x$ exhibits two regimes:*
1. *(Small-$m$ Affine Perturbation Spike, $m < m^*$)* *Whenever $2^{S_m} B_m(x) \ll x$, Legendre perturbation forces $\mathrm{CF}(T^m(x)/x)$ to open with $\mathrm{CF}(q^m/2^{S_m})$ followed by a giant partial quotient $a_{\mathrm{spike}} \approx \frac{x}{2^{S_m} |B_m(x)|} \sim \frac{x}{|d|}\, 2^{-\alpha_q m}$ with $\alpha_3 = 4$ bits/step and $\alpha_5 = 2 + \log_2 5 \approx 4.322$ bits/step, suppressing CF length and inflating Khinchin/Lévy/Dedekind values until the critical mixing horizon $m^* \approx (\log_2 x)/\alpha_q$ ($\approx 14$ for 56-bit seeds).*
2. *(Large-$m$ Contracting-Drift Rebound, $m > m^*$)* *For contracting maps ($q = 3$, drift $\log_2(3/4) = -0.41504$), once $m > m^*$ the affine spike vanishes, but $T^m(x)/x \approx 2^{-0.41504 m} \ll 1$ creates a new deterministic leading partial quotient $a_1 = \lfloor x/T^m(x) \rfloor \approx 2^{+0.41504 m}$ (`315` at $m=20$, `997` at $m=24$). For expanding `5x+1` ($\log_2(5/4) > 0$), growth enters the integer part $a_0$, so $T^m(x)/x$ hits Khinchin–Lévy universality directly. Orienting the ratio as $\max(T^m(x), x)/\min(T^m(x), x)$ places $2^{0.41504 m}$ into $a_0$ and restores exact Khinchin ($K_0 = 2.68545$) and Lévy ($\Lambda_0 = \frac{\pi^2}{12\ln 2} = 1.18657$) universality across **all five maps**.* $\square$

Exact `U512` measurements across `4,096` 56-bit Haar seeds (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `3x-5`) `[C]`:

| Horizon $m$ | `3x+1` $L$ / Khin / Lévy / $\mathrm{med}(\max a)$ | `3x-1` Khin / $\mathrm{med}(\max a)$ | `3x+5` Khin / $\mathrm{med}(\max a)$ | `5x+1` $L$ / Khin / Lévy / $\mathrm{med}(\max a)$ |
|---|---|---|---|---|
| `1` | `3.35` / `81233` / `11.94` / `1.74e16` | `390533` / `1.86e16` | `1802` / `3.48e15` | `3.36` / `78427` / `11.91` / `1.86e16` |
| `4` | `11.46` / `23.28` / `3.64` / `1.78e12` | `24.22` / `1.84e12` | `16.38` / `3.38e11` | `12.56` / `17.38` / `3.24` / `8.89e11` |
| `8` | `18.59` / `6.66` / `2.16` / `1.87e07` | `6.94` / `1.84e07` | `5.76` / `3.48e06` | `23.44` / `4.24` / `1.69` / `3.58e06` |
| `12` | `27.58` / `3.32` / `1.42` / `1.38e03` | `3.31` / `1.32e03` | `3.18` / `6.11e02` | `31.47` / `2.79` / `1.25` / `9.70e01` |
| `16` (min) | `29.43` / `3.04` / `1.36` / `1.81e02` | `3.06` / `1.99e02` | `3.08` / `1.79e02` | `33.05` / `2.61` / `1.17` / `6.10e01` |
| `20` | `29.06` / `3.09` / `1.36` / `3.15e02` | `3.00` / `3.15e02` | `3.09` / `3.15e02` | `33.84` / `2.53` / `1.15` / `4.70e01` |
| `24` | `28.69` / `3.13` / `1.40` / `9.96e02` | `3.21` / `9.96e02` | `3.16` / `9.96e02` | `33.60` / `2.57` / `1.16` / `4.80e01` |
| `16` (orient) | `28.50` / `2.671` / `1.212` / $|s|=16.3$ | `2.678` / $|s|=19.9$ | `2.684` / $|s|=55.6$ | `32.86` / `2.592` / `1.167` / $|s|=17.8$ |
| `24` (orient) | `27.71` / `2.538` / `1.162` / $|s|=14.2$ | `2.576` / $|s|=14.7$ | `2.547` / $|s|=16.6$ | `33.52` / `2.542` / `1.146` / $|s|=20.2$ |

Notice the exact `5.00x` ratio in $\mathrm{med}(\max a)$ between $|d|=1$ (`1.74e16`) and $|d|=5$ (`3.48e15`) at $m=1$, the exact rebound to $2^{20 \times 0.41504} = 315.3$ and $2^{24 \times 0.41504} = 996.6$ across all four `3x+d` maps, and the exact restoration of $L / (\frac{12\ln 2}{\pi^2}\ln q_{\mathrm{red}}) \in [1.002, 1.051]$ and Khinchin/Lévy universality under drift orientation (`3x-5` matches identically: oriented $m=16$ Khin `2.662`, Lévy `1.214`) `[C]`.

---

## 3. Exact Continuants, Dedekind Sums, and Mod-$2^k$ Collatz Bijections (Pillar 3)

### 3.1 Exact Barkan–Hickerson–Knuth Dedekind Sum Certification

For reduced $0 < p < q$ with $q/p = [b_1; b_2, \dots, b_n]$ and continuant $K_{n-1} = K(b_1, \dots, b_{n-1})$ ($p K_{n-1} \equiv (-1)^{n-1} \pmod q$), Dedekind reciprocity telescopes to the exact integer identity `[P]`:
$$12 q\, s(p, q) = q \sum_{j=1}^n (-1)^{j-1} b_j - 3q (n \bmod 2) + p + (-1)^{n-1} K_{n-1}.$$
We certify this formula against the brute-force sawtooth sum $3\sum_{r=1}^{q-1}(2r-q)(2(pr \bmod q)-q)$ on all `9,879` coprime pairs $1 \le p < q \le 180$ (`0` integer errors) and verify exact Dedekind reciprocity on `1,000` random 40-bit coprime pairs (`0` integer errors) `[C]`.

### 3.2 Mod-$2^k$ Parity-Vector Bijection $Q_k^{(q,d)}$ and the 2-Adic Valuation-Lock Defect

Let $Q_k^{(q,d)}(x) = \sum_{j=0}^{k-1} (T_{\mathrm{acc}}^j(x) \bmod 2)\,2^j$ on $\mathbb{Z}/2^k\mathbb{Z}$, where $T_{\mathrm{acc}}(n) = n/2$ ($n$ even) or $(qn+d)/2$ ($n$ odd).

**Theorem 3.1 ($d$-Scaling Conjugacy & Marginal Bijection Invariance) `[P]`.** *For every odd $q, d$ and $k \ge 1$:*
1. *$T_{\mathrm{acc}}^{(q,d)}(dx) = d\,T_{\mathrm{acc}}^{(q,1)}(x)$ in $\mathbb{Z}_2$ preserves parity at every step, yielding exact conjugacy $Q_k^{(q,d)}(dx \bmod 2^k) = Q_k^{(q,1)}(x)$.*
2. *Because $Q_k^{(q,d)}$ is a bijection on $\mathbb{Z}/2^k\mathbb{Z}$, the multiset $\{Q_k^{(q,d)}(x)/2^k\}$ is identical to $\{x/2^k\}$ across all odd $(q, d)$, obeying the Heilbronn–Porter law $\mathbb{E}[L(x/2^k)] = \frac{12\ln 2}{\pi^2}\ln(2^k) + (C_P - 1) + o(1)$ with $C_P - 1 = 0.467078\dots$.* $\square$

**Theorem 3.2 (Exact 2-Adic Valuation-Lock CF Defect on $Q_k^{(q,d)}(x)/x$) `[P]`.** *For every odd $(q, d)$, $k \ge 1$, and $x \in \{1, \dots, 2^k-1\}$, the first $v_2(x)$ parity bits of $Q_k^{(q,d)}(x)$ are `0` followed by `1`; hence $v_2(Q_k^{(q,d)}(x)) = v_2(x)$ identically. Consequently, $Q_k^{(q,d)}(x)/x$ cancels $\mathbb{E}[v_2(x)] = 1$ bit of `2` on average vs $\mathbb{E}[\min(v_2(x), v_2(\pi(x)))] = \frac{1}{3}$ bits for a Haar random permutation $\pi$, producing an exact universal mean CF-length shift:*
$$\Delta L_{\text{2-adic}} = -\frac{2}{3}\ln 2 \cdot \frac{12\ln 2}{\pi^2} = -\frac{8(\ln 2)^2}{\pi^2} = -0.389451\dots$$
*Restricted to odd $x$ (where $v_2(x) = v_2(Q_k(x)) = 0$), the defect vanishes completely.* $\square$

Computational verification across $k = 6..14$ (`45/45` bijections exact, `130,816` conjugacy checks and all $v_2$-lock assertions with `0` errors) `[C]`. First, on odd $x/2^k$ (bit-for-bit identical to odd $Q_k^{(q,d)}(x)/2^k$ across all five maps):

| $k$ | $N_{\mathrm{odd}}$ | $\overline{L}(x/2^k)$ | $\overline{L} - \frac{12\ln 2}{\pi^2}\ln(2^k)$ (vs $C_P{-}1 = 0.4671$) | Khinchin | Lévy | Zaremba $\le 5$ | $\overline{|s(x, 2^k)|}$ |
|---|---|---|---|---|---|---|---|
| `6` | `32` | `4.000` | `+0.4950` | `2.380` | `1.265` | `0.5000` | `0.812` |
| `8` | `128` | `5.000` | `+0.3267` | `2.556` | `1.288` | `0.2266` | `1.421` |
| `10` | `512` | `6.344` | `+0.5021` | `2.479` | `1.225` | `0.1641` | `2.153` |
| `12` | `2048` | `7.441` | `+0.4315` | `2.544` | `1.242` | `0.1025` | `3.043` |
| `14` | `8192` | `8.642` | `+0.4634` | `2.548` | `1.215` | `0.0685` | `4.157` |

Second, on the nontrivial pair ratio $Q_{14}^{(q,d)}(x)/x$ ($N = 16{,}384$):

| Map | All $x$ ($N-1$): $\overline{L}$ / Khin / Lévy / $\overline{\sum a}$ / Zar$\le 5$ / $\overline{|s|}$ | Odd $x$ ($N/2$): $\overline{L}$ / Khin / Lévy / Zar$\le 5$ / $\overline{|s|}$ |
|---|---|---|
| `3x+1` | `6.849` / `2.573` / `1.247` / `55.77` / `0.118` / `3.245` | `7.426` / `2.569` / `1.237` / `0.0925` / `3.681` |
| `3x-1` | `6.889` / `2.536` / `1.224` / `50.48` / `0.126` / `2.814` | `7.456` / `2.549` / `1.225` / `0.0937` / `3.244` |
| `3x+5` | `6.885` / `2.548` / `1.231` / `50.19` / `0.124` / `2.789` | `7.428` / `2.569` / `1.233` / `0.0922` / `3.213` |
| `5x+1` | `6.887` / `2.545` / `1.230` / `50.84` / `0.127` / `2.836` | `7.469` / `2.550` / `1.227` / `0.0981` / `3.339` |
| `3x-5` | `6.864` / `2.553` / `1.240` / `53.87` / `0.130` / `3.100` | `7.464` / `2.550` / `1.232` / `0.1018` / `3.491` |
| `Haar` | `7.255` / `2.551` / `1.228` / `55.20` / `0.109` / `3.101` | `7.430` / `2.566` / `1.228` / `0.0936` / `3.292` |

All-input shifts $\overline{L}_{\mathrm{map}} - \overline{L}_{\mathrm{Haar}} \in [-0.406, -0.366]$ match $-\frac{8(\ln 2)^2}{\pi^2} = -0.3895$, while odd-only restriction collapses the shift to `0.004` (`7.426` vs `7.430`) with zero separation of `3x+1` from cycling maps `[C]`.

---

## 4. Real-Cycle CF, Khinchin–Lévy, Dedekind, and GK Atlas vs `5x` Bridges (Pillar 4)

For all `339` canonical real cycles (`331` with $K \ge 2$) and `5x` matched $(K, S)$ primitive rational bridges (`1,655` bridges), we compute exact `U512` Böhm–Sontag numerators $N_i = B(\sigma^i \mathbf{v})$ and denominator $D = |2^S - q^K|$, certifying exact integer closure $x_i D = |d| N_i$ across all `339` real cycles (`0` errors) `[C]`.

**Theorem 4.1 (Integrality Tautologies vs Denominator-Size Scaling on Böhm–Sontag Rationals) `[P]`.** *On a real integer cycle, $D \mid |d| N_i$ forces:*
1. *(Böhm–Sontag CF Collapse)* *In reduced form, $N_{\min}/D = x_{\min}/|d|$ has denominator $\le |d| \le 255$, collapsing $L(B(\mathbf{v})/D)$ to $O(\log |d|)$ vs $\frac{12(\ln 2)^2}{\pi^2} S$ on generic bridges.*
2. *(Ratio Denominator Cancellation & Extreme-Value Scaling)* *Likewise, $N_{\max}/N_{\min} = x_{\max}/x_{\min}$ cancels $D/|d|$, shrinking reduced denominator from $N_{\min} \sim 2^S$ to $x_{\min}$. Consequently, unnormalized $L(N_{\max}/N_{\min})$, Zaremba rate $P(\max a_j \le 5) \sim p^L$, and $\ln(\max a_j)/\ln q_{\mathrm{red}} \sim \frac{\ln L}{L}$ remain mechanically inflated on real cycles solely due to smaller $q_{\mathrm{red}}$, whereas the Lévy–Doeblin Fréchet invariant $\ln(\max a_j) - \ln L$, Porter residual $L - (\frac{12\ln 2}{\pi^2}\ln q_{\mathrm{red}} + C_P - 1)$, Khinchin log-mean, Lévy exponent, real-ratio CF prefix, and Gauss–Kuzmin KL divergences are scale-invariant.*
3. *(Step Dedekind Spike)* *Because $x_{i+1}/x_i = q/2^{v_i} + d/(2^{v_i}x_i)$ shares the same archimedean spike $a_{\mathrm{spike}} \sim x_i/|d|$ on both real cycles and bridges while real cycles terminate immediately after the spike ($L_{\mathrm{step}} \ll L_{\mathrm{step}}^{\mathrm{bridge}}$), dividing or subtracting $\ln q_{\mathrm{red}}$ or $\ln L_{\mathrm{step}}$ from $\ln(1 + |s(N_i, N_{i+1})|)$ reflects only post-spike $D$-remainder truncation.* $\square$

Exact stratified Welch & paired $z$-scores (`K >= 2`: Full `331`, Small-integer $x_{\min} < |d|$ `165`, Asymptotic $x_{\min} \ge |d|$ `166`, $d>0$ `238`, $d<0$ `93`) `[C]`:

| Observable (Type) | Full ($N=331$) Real / Br5x ($z_W$ / $z_P$) | $x_{\min} < |d|$ ($N=165$) $z_W$ / $z_P$ | **$x_{\min} \ge |d|$ ($N=166$) Real / Br5x ($z_W$ / $z_P$)** | $d > 0$ / $d < 0$ ($z_W$) |
|---|---|---|---|---|
| `BS_L_red` (taut.) | `3.81` / `14.95` (`-28.4` / `-13.1`) | `-24.3` / `-11.1` | `3.97` / `10.38` (`-17.30` / `-8.48`) | `-26.5` / `-12.6` |
| `L_maxmin` (taut.) | `4.38` / `15.41` (`-27.4` / `-12.9`) | `-24.0` / `-11.0` | `6.17` / `12.47` (`-16.06` / `-8.28`) | `-25.7` / `-11.7` |
| `L_mm_HP_norm` | `1.090` / `1.079` (`+0.37` / `+0.39`) | `-0.46` / `-0.47` | **`1.149` / `1.104` (`+1.62` / `+1.85`)** | `+0.14` / `+0.77` |
| `L_mm_Porter_res` | `+0.149` / `+0.110` (`+0.38` / `+0.40`) | `+0.52` / `+0.56` | **`+0.283` / `+0.275` (`+0.05` / `+0.06`)** | `+0.82` / `-0.51` |
| `Khin_log_mm` | `0.851` / `0.986` (`-4.24` / `-4.57`) | `-5.01` / `-5.58` | **`0.939` / `0.953` (`-0.37` / `-0.39`)** | `-4.81` / `+0.28` |
| `Levy_mm` | `0.995` / `1.159` (`-5.45` / `-5.83`) | `-6.19` / `-6.83` | **`1.113` / `1.133` (`-0.65` / `-0.68`)** | `-6.01` / `+0.16` |
| `Zaremba5_mm` (size) | `0.332` / `0.128` (`+7.52` / `+7.83`) | `+8.21` / `+8.24` | `0.187` / `0.112` (`+2.32` / `+2.53`) | `+7.90` / `+1.34` |
| `log_maxa/ln_q` (size) | `0.422` / `0.288` (`+10.1` / `+10.0`) | `+7.35` / `+7.31` | `0.390` / `0.292` (`+7.81` / `+7.85`) | `+8.95` / `+5.18` |
| `ev_ln_maxa-lnL` (Fréchet) | `0.583` / `0.775` (`-3.16` / `-3.27`) | `-4.53` / `-4.86` | **`0.686` / `0.722` (`-0.38` / `-0.39`)** | `-4.21` / `+0.23` |
| `step_mean\|s\|` | `3.63` / `16.26` (`-4.77` / `-4.11`) | `-4.63` / `-3.62` | `6.22` / `10.54` (`-1.58` / `-2.32`) | `-4.31` / `-2.70` |
| `step_ln\|s\|/lnq` (spike) | `0.112` / `0.083` (`+10.3` / `+11.3`) | `+10.5` / `+10.0` | `0.115` / `0.087` (`+5.81` / `+6.73`) | `+9.46` / `+4.73` |
| `arch_Khin_mm` (real CF) | `0.713` / `0.885` (`-5.87` / `-6.27`) | `-6.83` / `-7.33` | **`0.823` / `0.867` (`-1.19` / `-1.30`)** | `-6.41` / `-0.50` |
| `arch_log_maxa` (real CF) | `1.789` / `2.359` (`-8.61` / `-8.79`) | `-12.9` / `-12.6` | **`2.277` / `2.384` (`-1.18` / `-1.24`)** | `-10.8` / `-0.36` |
| `GK_KL_log2x` (real) | `0.196` / `0.199` (`-0.14` / `-0.29`) | `-0.32` / `-0.60` | **`0.115` / `0.111` (`+0.26` / `+0.56`)** | `-0.13` / `-0.06` |
| `GK_KL_sigm1` (real) | `0.169` / `0.187` (`-1.09` / `-2.29`) | `-1.15` / `-2.44` | **`0.085` / `0.089` (`-0.29` / `-0.48`)** | `-0.97` / `-0.53` |

Every single apparent full-atlas CF anomaly (`Khin_log_mm` $z = -4.24$, `Levy_mm` $z = -5.45$, `arch_Khin_mm` $z = -5.87$, `arch_log_maxa` $z = -8.61$) originates **100% from the small-integer regime $x_{\min} < |d|$** and collapses to $|z| \le 1.3$ in the asymptotic regime $x_{\min} \ge |d|$; replacing the biased $\ln(\max a)/\ln q$ ($z = +7.81$) by the scale-invariant Fréchet statistic $\ln(\max a) - \ln L$ collapses the signal directly to $z = -0.38$ (`d < 0` gives identical nulls: `Porter_res` `-0.51`, `Khin` `+0.28`, `Levy` `+0.16`, `Fréchet` `+0.23`, `GK_KL_log2x` `-0.06`) `[C]`.

---

## 5. Consolidated Refutations and Verification Audit

- **Refuted `[R]` — GKW / Khinchin–Lévy / Dedekind Separation Across the 5-Map Gauntlet:** Neither GKW projections, Khinchin/Lévy scaling on multi-step ratios $T^m(x)/x$, nor mod-$2^k$ parity-bijection CF/Dedekind invariants distinguish `3x+1` from cycling maps (`3x-1`, `3x+5`, `5x+1`, `3x-5`); all observed inter-map differences reduce to $|d|$-scaling of the affine spike ($x/|d|$), drift sign $\log_2(q/4)$, or $q$-dependent dyadic atom positions $\{q/2^v\}$.
- **Refuted `[R]` — Non-Tautological CF Signature of Böhm–Sontag Integrality:** Once the exact divisibility collapse ($q_{\mathrm{red}} \le |d|$ for $B(\mathbf{v})/D$ and $q_{\mathrm{red}} \le x_{\min}$ for $N_{\max}/N_{\min}$) and its $\ln L / L$ extreme-value scaling are removed, asymptotic real cycles ($x_{\min} \ge |d|$) carry **zero** residual continued-fraction, Khinchin–Lévy, Fréchet, or Gauss–Kuzmin anomaly relative to matched $(K, S)$ rational bridges (max $|z_W| = 1.62$ across all 8 scale-invariant and denominator-free observables).
- **Refuted `[R]` — `3x+1` Vulnerability at the $a_9 = 23$ Partial Quotient:** The $a_9 = 23$ resonance amplifies the *lower* convergent $1054/665 < \log_2 3$, which is algebraically inaccessible to every $d > 0$ Syracuse map by Theorem 1.1(2).
- **Deterministic Replay Audit `[C]`:** Four standalone C11 programs compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings) execute end-to-end under `ulimit -v 240000` and `timeout 12s` in `4.96 s` total (`0` assertion failures across all integer CF proofs, 18-digit GKW spectral checks, `9,879` BHK Dedekind checks, `130,816` mod-$2^k$ conjugacy checks, and `339` exact `U512` Böhm–Sontag cycle verifications).

---

# Combinatorial Hodge–Helmholtz Decomposition & Simplicial 1-Laplacians of Collatz Flows

## Executive Summary & Gate-0 Verdict

**Gate-0 Verdict: NEGATIVE (ELIMINATED as an arithmetic cycle-obstruction invariant).** `[R]`

We carry out an exact, residual-certified combinatorial Hodge–Helmholtz (Jiang–Lim–Yao–Ye HodgeRank) and Discrete Exterior Calculus (DEC) simplicial 1-Laplacian study of Collatz and generalized affine Syracuse dynamics $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ across the 5-map control gauntlet (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `3x-5`) and the complete canonical atlas of `339` primitive positive real cycles (`336` for $3x+d$ with odd $|d| \le 255$, $\gcd(C, 6|d|)=1$, plus `3` for $5x+1$) matched `5x` against `1,695` exact $(K,S)$ rational bridges. `[C]`

Every Hodge–Helmholtz decomposition $Y = Y_{\mathrm{grad}} + Y_{\mathrm{curl}} + Y_{\mathrm{harm}}$ is certified to machine precision: chain-complex exactness $\|d_1 d_0\|_\infty = 0$, mutual orthogonality, harmonicity ($\|d_0^\top W_1 Y_{\mathrm{harm}}\|_2 / \|Y\|_{W_1}$, $\|d_1 Y_{\mathrm{harm}}\|_2 / \|Y\|_{W_1}$), and Pythagorean energy conservation all hold to worst-case residual `4.25e-15` (threshold `< 1e-12`), while every Betti number $\beta_1$ is exact dual-prime certified modulo $10^9+7$ and $10^9+9$ and cross-checked against Householder–QL spectral ranks. `[C]`

Across all four pillars, **no combinatorial Hodge potential, curl/harmonic energy fraction, 1-Laplacian spectral gap, DEC heat-kernel survival rate, or 2-step vorticity separates $3x+1$ from cycling affine maps outside finite windows already containing an explicit cycle, nor separates real integer cycles from matched $(K,S)$ rational bridges in the high-orbit regime $x_{\min} \ge |d|$.** `[R]` Each apparent signal is completely explained by an exact proved structural law: finite-field $d$-isomorphism, universal 2-adic Terras conjugacy to $B(2,k)$ and contractible Markov cones, exact tautological acyclicity equivalence on finite forests, or the elementary upward step-ratio bound $T(x)/x < 2$. `[P]`

---

## 1. Combinatorial Hodge–Helmholtz & DEC Linear Algebra Framework

Let $K = (V, E, T)$ be a finite simplicial 2-complex with $|V|=n_0$, $|E|=n_1$ oriented edges $e=(u,v)$ ($u<v$), and $|T|=n_2$ oriented triangles $t=(u,v,w)$ ($u<v<w$). Define the discrete gradient $d_0 : C^0(K) \to C^1(K)$ and discrete curl $d_1 : C^1(K) \to C^2(K)$ by
$$(d_0 s)(u,v) = s(v) - s(u), \qquad (d_1 Y)(u,v,w) = Y(u,v) + Y(v,w) - Y(u,w),$$
which satisfy $d_1 d_0 \equiv 0$. Equipping $C^k(K)$ with positive diagonal DEC Hodge stars $\star_0 = I$, $\star_1 = W_1 = \mathrm{diag}(w_e)$, $\star_2 = I$ induces the inner product $\langle X, Y \rangle_{W_1} = X^\top W_1 Y$ and adjoints $d_0^* = d_0^\top W_1$, $d_1^* = W_1^{-1} d_1^\top$.

**Theorem 0.1 (Weighted Hodge–Helmholtz & Orthogonal Spectral Splitting).** `[P]`
1. Every 1-cochain $Y \in C^1(K)$ decomposes uniquely and $W_1$-orthogonally into gradient, curl, and harmonic parts:
   $$Y = Y_{\mathrm{grad}} + Y_{\mathrm{curl}} + Y_{\mathrm{harm}} \in \mathrm{im}(d_0) \oplus \mathrm{im}(W_1^{-1} d_1^\top) \oplus \ker(\Delta_{1,W}),$$
   with $\|Y\|_{W_1}^2 = \|Y_{\mathrm{grad}}\|_{W_1}^2 + \|Y_{\mathrm{curl}}\|_{W_1}^2 + \|Y_{\mathrm{harm}}\|_{W_1}^2$ and energy fractions $f_a = \|Y_a\|_{W_1}^2 / \|Y\|_{W_1}^2$ summing to $1$.
2. The HodgeRank least-squares potential $s^*$ solves $(d_0^\top W_1 d_0) s^* = d_0^\top W_1 Y$ (zero-mean on each connected component), while $Y_{\mathrm{curl}} = W_1^{-1} d_1^\top \tilde{\psi}$ minimizes $\|W_1^{-1/2} d_1^\top \tilde{\psi} - W_1^{1/2}(Y - Y_{\mathrm{grad}})\|_2$, invariant under any positive rescaling of $\star_2$ and handling arbitrary 2-cycle rank deficiency $\ker(d_1^\top) \neq 0$ via matrix-free CGLS.
3. Writing $A_0 = W_1^{1/2} d_0$ and $A_1 = d_1 W_1^{-1/2}$, exactness gives $A_1 A_0 = 0$, so the down- and up-Laplacians $L_{1,W}^{\mathrm{down}} = A_0 A_0^\top$ and $L_{1,W}^{\mathrm{up}} = A_1^\top A_1$ commute on orthogonal subspaces. Consequently, the symmetrized 1-Laplacian $\tilde{\Delta}_{1,W} = A_0 A_0^\top + A_1^\top A_1$ has exact positive spectrum
   $$\mathrm{spec}^+(\tilde{\Delta}_{1,W}) = \mathrm{spec}^+(d_0^\top W_1 d_0) \cup \mathrm{spec}^+(d_1 W_1^{-1} d_1^\top), \qquad \beta_1(K) = \dim\ker(\tilde{\Delta}_{1,W}) = n_1 - (n_0 - \beta_0) - \mathrm{rank}_{\mathbb{Q}}(d_1),$$
   and its heat-kernel energy splits exactly as $\|e^{-t\Delta_{1,W}} Y\|_{W_1}^2 = \|e^{-t A_0 A_0^\top} Z_g\|_2^2 + \|e^{-t A_1^\top A_1} Z_c\|_2^2 + \|Y_{\mathrm{harm}}\|_{W_1}^2 \to \|Y_{\mathrm{harm}}\|_{W_1}^2$ as $t \to \infty$.

---

## 2. Pillar 1 — Collatz Schreier Clique Complexes $\mathrm{Cl}(\mathcal{G}_p(q, d))$

For odd primes $p \nmid 2q$, define the compressed Collatz Schreier multigraph $\vec{\mathcal{G}}_p(q,d)$ on $V = \mathbb{Z}/p\mathbb{Z}$ via the two bijective affine generators $a(x) = 2^{-1} x \pmod p$ and $b(x) = 2^{-1}(qx+d) \pmod p$. Forming the simple undirected graph $\mathcal{G}_p(q,d)$ (removing self-loops and merging parallel/opposite arcs) and its clique 2-complex $K_p(q,d) = \mathrm{Cl}(\mathcal{G}_p(q,d))$, we evaluate three canonical flows: multiplicity-exact net flow $Y_{\mathrm{dir}}^{\mathrm{mult}}(u,v) = \#(u\to v)-\#(v\to u)$, simple-graph indicator flow $Y_{\mathrm{dir}}^{\mathrm{ind}}(u,v) = \mathbf{1}_{u\to v}-\mathbf{1}_{v\to u}$, and additive valuation-drift flow $Y_{\mathrm{drift}}$ assigning $-1$ to $a$ and $\log_2 q - 1$ to $b$.

**Theorem 1.1 (Exact Schreier Simplicial $d$-Isomorphism).** `[P]`
For every prime $p \nmid 2qd$, the scaling map $\phi_d(x) = dx \pmod p$ is an exact digraph and clique-complex isomorphism $K_p(q,1) \xrightarrow{\sim} K_p(q,d)$ satisfying $\phi_d \circ a_1 = a_d \circ \phi_d$ and $\phi_d \circ b_1 = b_d \circ \phi_d$. Thus $|E|, |T|, \beta_0, \beta_1, \mathrm{spec}(\Delta_1)$, and all Hodge decompositions of $Y_{\mathrm{dir}}^{\mathrm{mult}}, Y_{\mathrm{dir}}^{\mathrm{ind}}, Y_{\mathrm{drift}}$ are **identically invariant** across `3x+1`, `3x-1`, `3x+5`, `3x-5` for all $p \in \{7,11,13,17,23,29,31,41,47\}$ (verified to `< 1e-12`). `[C]`

**Theorem 1.2 (Eulerian Solenoidal Law & Parallel-Edge Effective-Resistance Dipole Theorem).** `[P]`
1. Because $a, b$ are bijections on $\mathbb{Z}/p\mathbb{Z}$, every vertex has $\mathrm{indeg} = \mathrm{outdeg} = 2$ (one incoming and one outgoing arc of each generator type). Self-loops cancel identically in vertex divergence, so $d_0^\top Y_{\mathrm{dir}}^{\mathrm{mult}} \equiv 0$ and $d_0^\top Y_{\mathrm{drift}} \equiv 0$, forcing $f_{\mathrm{grad}}(Y_{\mathrm{dir}}^{\mathrm{mult}}) = f_{\mathrm{grad}}(Y_{\mathrm{drift}}) \equiv 0$ (100% divergence-free solenoidal flows; certified `< 1e-24`). `[P][C]`
2. Capping multiplicity $2 \to 1$ in $Y_{\mathrm{dir}}^{\mathrm{ind}}$ alters ONLY the unique parallel-edge solution $a(x_*) = b(x_*) = y_*$, namely $x_* \equiv -(q-1)^{-1} d$, $y_* \equiv 2^{-1} x_* \pmod p$, which is a non-loop edge iff $p \nmid d$. Hence $Y_{\mathrm{dir}}^{\mathrm{ind}} - Y_{\mathrm{dir}}^{\mathrm{mult}} = -\mathbf{1}_{e_*} \mathbf{1}_{p \nmid d}$, giving a pure single-edge dipole divergence $d_0^\top Y_{\mathrm{dir}}^{\mathrm{ind}} = (\delta_{x_*} - \delta_{y_*})\mathbf{1}_{p \nmid d}$ and the exact effective-resistance identity
   $$\|Y_{\mathrm{grad}}^{\mathrm{ind}}\|_2^2 = (d_0^\top Y_{\mathrm{dir}}^{\mathrm{ind}})^\top L_0^+ (d_0^\top Y_{\mathrm{dir}}^{\mathrm{ind}}) = R_{\mathrm{eff}}(x_*, y_*) \cdot \mathbf{1}_{p \nmid d}, \qquad f_{\mathrm{grad}}^{\mathrm{ind}}(p) = \frac{R_{\mathrm{eff}}(x_*, y_*)}{\|Y_{\mathrm{dir}}^{\mathrm{ind}}\|_2^2} \sim \frac{0.61}{2p} = \Theta(p^{-1}).$$
   Verified to `< 1e-12` on all 9 primes and all Abelian/resonance controls (`5.07e-16` max Hodge residual). `[C]`

**Proof sketch of Theorems 1.1–1.3.** `[P]`
- *Isomorphism:* $\phi_d(x)=dx$ commutes with $2^{-1}$ and maps $b_1(x)=2^{-1}(qx+1)$ to $2^{-1}(qdx+d)=b_d(dx)$, establishing $K_p(q,1)\cong K_p(q,d)$ for all $p\nmid d$.
- *Solenoidality & Effective Resistance:* Every vertex emits and receives one $a$-arc and one $b$-arc; self-loops cancel identically in vertex divergence, so $d_0^\top Y_{\mathrm{dir}}^{\mathrm{mult}} \equiv 0$ and $d_0^\top Y_{\mathrm{drift}} \equiv 0$. Capping multiplicity on the unique parallel arc $e_*=(x_*\to y_*)$ subtracts $\mathbf{1}_{e_*}$, producing divergence $\delta_{x_*}-\delta_{y_*}$, whose $L_0^+$-norm squared equals the effective resistance $R_{\mathrm{eff}}(x_*,y_*)$.
- *Triangles & Abelian Dichotomy:* Every non-degenerate length-3 relation in $\{a^{\pm 1},b^{\pm 1}\}$ is an affine equation $\alpha x+\beta d = x$ with $\alpha\neq 1$ generically; discounting $a^3$ ($x=0$) and $b^3$ ($x=-d$) leaves exactly the 4 triangles listed above. When $p\mid d$, $a,b$ act by commuting scalar multiplications on $\mathbb{F}_p^\times$, so a triangle exists iff a monomial identity $2^i q^j \equiv 1 \pmod p$ holds simultaneously at all $x\in\mathbb{F}_p^\times$. $\square$

**Theorem 1.3 (Four Universal Affine Triangles, Generic Betti Law, & Abelian $p \mid d$ Dichotomy).** `[P]`
1. *Generic Non-Abelian Regime* ($p \nmid 2qd$, $p \ge 17, p \neq 19$ for $q=3$; $p \ge 29$ for $q=5$): Removing 2 self-loops ($0$ and $-d/(q-2)$), 1 parallel edge ($e_*$), and 1 opposite 2-cycle ($a(b(x))=x$, i.e. $d \leftrightarrow 2d$ for $q=3$) yields $|E| = 2p-4$. Up to inversion and cyclic shift, exactly **4 non-degenerate length-3 affine relations** ($a^2b(x)=x$, $ab^2(x)=x$, $a^2(x)=b(x)$, $b^2(x)=a(x)$) have unique non-degenerate fixed triangles, giving $|T| = 4$, $\mathrm{rank}(d_1) = 4$, and exact Betti number $\beta_1(K_p) = (2p-4) - (p-1) - 4 = p - 7$, with $f_{\mathrm{curl}} = \Theta(p^{-1})$ and $f_{\mathrm{harm}} = 1 - \Theta(p^{-1})$. `[P][C]`
2. *Abelian $p \mid d$ Degeneration & Multiplicative Resonances:* When $p \mid d$, $x=0$ is isolated ($\beta_0 = 1 + [\mathbb{F}_p^\times : \langle 2^{-1}, q/2\rangle] \ge 2$, e.g. $\beta_0 = 3$ at $p=23, 47$ where both $2$ and $3$ are quadratic residues), $x_* = y_* = 0$ kills the dipole ($f_{\mathrm{grad}}^{\mathrm{ind}} \equiv 0$), and commuting generators produce **zero triangles** ($|T| = 0, \beta_1 = p - 2 + \beta_0, f_{\mathrm{harm}} \equiv 1.0000$) except at finite multiplicative resonance primes where $2^i q^j \equiv 1 \pmod p$ ($|i|+|j| \le 3$, e.g. $p \in \{5, 7, 19\}$ for $q=3$; $p \in \{7, 13\}$ for $q=5$), which inject $|T| = \Theta(p)$ triangles and collapse $f_{\mathrm{harm}}$ (`0.0000` at $p=5, 7$; `0.5000` at $p=19$). `[P][C]`

| $p$ | Map | $\|E\|$ | $\|T\|$ | $\beta_0$ | $\beta_1$ | $\lambda_{\min}^+(L_1^{\mathrm{dn}})$ | $\lambda_{\min}^+(L_1^{\mathrm{up}})$ | $f_{\mathrm{grad}}^{\mathrm{ind}}$ | $f_{\mathrm{curl}}^{\mathrm{ind}}$ | $f_{\mathrm{harm}}^{\mathrm{ind}}$ | $f_{\mathrm{harm}}^{\mathrm{mult}}$ | $f_{\mathrm{harm}}^{\mathrm{drift}}$ | $R_{\mathrm{eff}}(e_*)$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | `3x+1` ($\cong 3x\pm 1, 3x\pm 5$) | 10 | 3 | 1 | 1 | 0.8143 | 2.0000 | 0.05907 | 0.70833 | 0.23259 | 0.27431 | 0.13987 | 0.53165 |
| 7 | `5x+1` ($b^2=\mathrm{id}$) | 8 | 2 | 1 | 0 | 0.3403 | 3.0000 | 0.13333 | 0.86667 | 0.00000 | 0.00000 | 0.00000 | 0.66667 |
| 11 | `3x+1` / `5x+1` | 18 / 18 | 3 / 3 | 1 / 1 | 5 / 5 | 1.0215 / 1.0215 | 2.00 / 2.00 | 0.03540 / 0.03188 | 0.3750 / 0.1961 | 0.5896 / 0.7720 | 0.6813 / 0.7146 | 0.6788 / 0.7006 | 0.6018 / 0.5420 |
| 13 | `3x+1` / `5x+1` | 22 / 22 | 3 / 6 | 1 / 1 | 7 / 4 | 0.8192 / 0.6777 | 2.00 / 1.38 | 0.02677 / 0.02705 | 0.2302 / 0.5960 | 0.7431 / 0.3770 | 0.6788 / 0.3813 | 0.7640 / 0.2776 | 0.5622 / 0.5681 |
| 17 | `3x+1` / `5x+1` | 30 / 30 | 4 / 2 | 1 / 1 | 10 / 12 | 0.7730 / 0.9041 | 3.00 / 3.00 | 0.02070 / 0.02142 | 0.2299 / 0.1035 | 0.7494 / 0.8751 | 0.7917 / 0.9063 | 0.7917 / 0.8330 | 0.6004 / 0.6213 |
| 23 | `3x+1` / `5x+1` | 42 / 42 | 4 / 3 | 1 / 1 | 16 / 17 | 0.8313 / 0.8824 | 2.00 / 2.00 | 0.01518 / 0.01439 | 0.1911 / 0.1463 | 0.7938 / 0.8393 | 0.8220 / 0.8636 | 0.8427 / 0.8897 | 0.6223 / 0.5901 |
| 29 | `3x+1` / `5x+1` | 54 / 54 | 4 / 4 | 1 / 1 | 22 / 22 | 0.7923 / 0.6288 | 3.00 / 1.59 | 0.01149 / 0.01115 | 0.1258 / 0.1779 | 0.8627 / 0.8110 | 0.8810 / 0.8316 | 0.8810 / 0.8756 | 0.6087 / 0.5909 |
| 31 | `3x+1` / `5x+1` | 58 / 58 | 4 / 4 | 1 / 1 | 24 / 24 | 0.6572 / 0.7748 | 2.00 / 3.00 | 0.01071 / 0.01048 | 0.1111 / 0.1170 | 0.8782 / 0.8726 | 0.8944 / 0.8889 | 0.8863 / 0.8889 | 0.6104 / 0.5974 |
| 41 | `3x+1` / `5x+1` | 78 / 78 | 4 / 4 | 1 / 1 | 34 / 34 | 0.7309 / 0.6711 | 3.00 / 2.00 | 0.00804 / 0.00784 | 0.0866 / 0.0823 | 0.9054 / 0.9099 | 0.9167 / 0.9208 | 0.9167 / 0.9058 | 0.6190 / 0.6034 |
| 47 | `3x+1` / `5x+1` | 90 / 90 | 4 / 4 | 1 / 1 | 40 / 40 | 0.7303 / 0.6392 | 3.00 / 2.00 | 0.00683 / 0.00655 | 0.0749 / 0.0880 | 0.9183 / 0.9054 | 0.9275 / 0.9149 | 0.9275 / 0.9338 | 0.6076 / 0.5827 |
| 5 | `3x+1` / `3x+5` ($p\mid d$) | 5 / 6 | 0 / 4 | 1 / 2 | 1 / 0 | 0.8299 / 4.0000 | 0 / 4.00 | 0.25000 / 0.00000 | 0.0000 / 1.0000 | 0.7500 / 0.0000 | 1.0000 / 0.0000 | 1.0000 / 0.0000 | 0.5000 / 0 |
| 19 | `3x+1` ($b^3=\mathrm{id}$) / `3x+19` | 34 / 36 | 8 / 6 | 1 / 2 | 8 / 13 | 0.6946 / 1.0000 | 2.00 / 3.00 | 0.01692 / 0.00000 | 0.5859 / 0.5000 | 0.3972 / 0.5000 | 0.4150 / 0.5000 | 0.5933 / 0.7451 | 0.5753 / 0 |
| 7 | `3x+7` (Abelian $a^3=\mathrm{id}$) | 12 | 8 | 2 | 0 | 4.0000 | 2.0000 | 0.00000 | 1.00000 | 0.00000 | 0.00000 | 0.00000 | 0.00000 |
| 11–47 | `3x+p` (Abelian generic) | $2p-2$ | 0 | 2 or 3 | $p-2+\beta_0$ | 0.80–3.00 | 0.0000 | 0.00000 | 0.00000 | 1.00000 | 1.00000 | 1.00000 | 0.00000 |

---

## 3. Pillar 2 — Mod-$2^k$ Complexes ($Q_k, G_k$) & Truncated Collatz Complexes $\mathcal{T}_N$

**Theorem 2.1 (Universal Binary de Bruijn Conjugacy of $G_k^{(q,d)}$).** `[P]`
Let $G_k^{(q,d)}$ be the mod-$2^k$ compressed Collatz 2-to-2 branching lift digraph on $\mathbb{Z}/2^k\mathbb{Z}$ ($x \to y_0, y_0+2^{k-1}$ where $y_0 \equiv C_{q,d}(x) \pmod{2^{k-1}}$). For EVERY odd $q, d$ and every $k \ge 4$, the Terras parity bijection $\Phi_k^{(q,d)}(x) = \sum_{j=0}^{k-1} (C_{q,d}^j(x)\bmod 2)2^j$ conjugates $G_k^{(q,d)}$ to the **universal binary de Bruijn graph $B(2,k)$** and maps $v_2(qx+d)$ to $1$ plus the run length of zeros following the initial $1$. Consequently, **all 5 maps—including `5x+1`—have identically equal simplicial complexes, spectra, and Hodge decompositions**: $|E| = 2^{k+1}-3$, $|T| = 4$ (4 disjoint triangles, $\lambda_{\min}^+(L_1^{\mathrm{up}}) = 3.0000$), $\beta_1 = 2^k - 6$, exact solenoidal unit flow ($f_{\mathrm{grad}}(Y_{\mathrm{unit}}) \equiv 0$, $f_{\mathrm{harm}} = 0.7619 \to 0.9869$ for $k=4\to 8$), and identical valuation-flow split ($f_{\mathrm{grad}}(Y_{v_2}) = 0.6321 \to 0.6614$, $f_{\mathrm{harm}} = 0.2811 \to 0.3343$; certified to `< 1e-12`). `[P][C]`

**Theorem 2.2 (Terras Parity Permutation $Q_k^{(q,d)} + Q_k^2$ Non-Conjugacy).** `[P]`
Because $\Phi_k^{(q,d)}$ preserves bit 0, its restriction $Q_k^{(q,d)} = \Phi_k^{(q,d)}|_{\mathcal{O}_k}$ is an exact permutation of the $2^{k-1}$ odd residues $\mathcal{O}_k$. Scaling gives $\Phi_k^{(q,d)}(dx) = \Phi_k^{(q,1)}(x)$, so $Q_k^{(q,d)} = Q_k^{(q,1)} \circ M_{d^{-1}}$ is right-multiplied (not conjugated) by $M_{d^{-1}}$. Thus its cycle lengths depend on $d \bmod 2^k$, and augmenting with 2-step chords $Q_k^2$ yields $\beta_1 = \#\{\text{cycles of length } \ge 5\}$ (exact for all $k \in \{4..8\}$ and all 5 maps, as no length-5 or length-6 cycle occurs). This reflects pure mod-$2^k$ permutation combinatorics, not archimedean cycles: at $k=8$, `3x+1` itself has $\beta_1 = 3$ (`maxL=16`), $f_{\mathrm{harm}}(Y_{\mathrm{unit}})=0.6750$ (nearly matching `3x-1` at `0.6923`), and higher $f_{\mathrm{harm}}(Y_{v_2})=0.1301$ than cycling `3x-1` (`0.0694`) and `3x+5` (`0.0478`). `[R][C]`

**Theorem 2.3 (Exact Acyclicity–Gradient Equivalence & Gate-0 Window Collapse on $\mathcal{T}_N$).** `[P]`
Let $\mathcal{T}_N$ be the Syracuse functional digraph on odd integers in $[1,N]$ ($N \in \{63,127,255,511\}$) augmented by 2-step chords $(x, T^2(x))$ and triangles $(x, T(x), T^2(x))$, with additive 2-step flows on chords not coinciding with 1-step arcs.
1. **Log-Coboundary Blindness:** $Y_{\log}(u\to v) = \log_2(v/u) = d_0(\log_2 x)$ is an exact coboundary on EVERY graph, forcing $f_{\mathrm{grad}}(Y_{\log}) \equiv 1.00000, f_{\mathrm{curl}}=f_{\mathrm{harm}}\equiv 0$ even when cycles exist. `[P][R]`
2. **Exact Cycle Detection & 2-Cycle Tail Criterion:** For $Y_{\mathrm{unit}}$ ($+1$ on 1-step, $+2$ on 2-step) and $Y_{\mathrm{val}}$ ($v_2(qx+d)-\log_2 q$ on 1-step, sum on 2-step), $\beta_1(\mathcal{T}_N) = c_{\ge 4}$ (exact count of directed cycles of length $\ge 4$ in $[1,N]$). Any cycle of length $\ge 4$ forces $f_{\mathrm{harm}} > 0$ (with exact valuation circulation $\oint_C Y_{\mathrm{val}} = S - K\log_2 q \neq 0$). Any 3-cycle OR any 2-cycle entered by an incoming tail $x\to u\leftrightarrow v$ (giving triangle curl $1+0-2=-1 \neq 0$) forces $f_{\mathrm{curl}} > 0$. An *isolated* 2-cycle without an incoming tail inside $[1,N]$ remains invisible (`f_grad = 1.00000`), witnessed by `3x-5` at $N=63$ ($25\leftrightarrow 35$, first tail $95\to 35$ entering at $N=127$). `[P][C]`
3. **Gate-0 Collapse on Cycle-Free Boxes ($X=10^9$) & Mod-$2^4$ Shortcuts:** On the literal box $[10^9, 10^9+512)$, all 5 maps have **0 internal Syracuse edges** ($|T(x)-x| \sim 5\times 10^8$). On the 7-step forward orbit forest rooted at 32 odd seeds in $[10^9+1, 10^9+63]$ ($n_0 \in [216,256]$, $|T| \in [175,192]$), **all 5 maps collapse identically to $\beta_1=0, f_{\mathrm{grad}}=1.000000, f_{\mathrm{curl}}=f_{\mathrm{harm}}=0$** on both $Y_{\mathrm{unit}}$ and $Y_{\mathrm{val}}$. Adding mod-$2^4$ congruence chords $(x, x+16)$ to $\mathcal{T}_{127}$ injects artificial loops into `3x+1` ($\beta_1=36$, $f_{\mathrm{harm}}(Y_{\mathrm{unit}})=0.2722$, $f_{\mathrm{harm}}(Y_{\mathrm{val}})=0.0519$) straddling `3x-1` (`0.2641`, `0.0745`) and `3x-5` (`0.2982`, `0.0422`). `[R][C]`

**Proof sketch of Theorems 2.1–2.3.** `[P]`
- *Universal de Bruijn Conjugacy:* Since $C_{q,d}$ is a 2-adic isometry on the parity encoding, $\Phi_k^{(q,d)}(C_{q,d}(x)) \equiv \lfloor \Phi_k^{(q,d)}(x)/2 \rfloor \pmod{2^{k-1}}$ for every odd $(q,d)$, conjugating $G_k^{(q,d)}$ to $B(2,k)$. Deleting 2 self-loops (`0...0`, `1...1`) and 1 opposite 2-cycle (`0101... <-> 1010...`) from $2^{k+1}$ directed arcs leaves $|E|=2^{k+1}-3$, 4 disjoint triangles ($\lambda_{\min}^+(L_1^{\mathrm{up}})=3$), and $\beta_1 = 2^k-6$.
- *Acyclicity–Gradient Equivalence:* On a forest $\mathcal{T}_N$, adding each 2-step chord $(x,T^2(x))$ simultaneously adds one edge and one filling triangle $(x,T(x),T^2(x))$, preserving homotopy type ($\beta_1=0$), while $s(x)=-\mathrm{depth}(x)$ satisfies $d_0 s = Y_{\mathrm{unit}}$. On any cycle $C$ of length $K$, $\oint_C Y_{\mathrm{val}} = \sum_{i=0}^{K-1}(v_i-\log_2 q) = S - K\log_2 q = \sum_{i=0}^{K-1}\log_2(1+\frac{d}{qx_i}) \neq 0$, obstructing exactness for all $K\ge 3$ (and for any 2-cycle entered by a tail $x\to u\leftrightarrow v$, where triangle curl is $1+0-2=-1$). $\square$

| Complex ($k$ or $N$) | Map | $n_0$ | $\|E\|$ | $\|T\|$ | $\beta_1$ | $f_{\mathrm{grad}}(Y_{\mathrm{unit}})$ | $f_{\mathrm{curl}}(Y_{\mathrm{unit}})$ | $f_{\mathrm{harm}}(Y_{\mathrm{unit}})$ | $f_{\mathrm{grad}}(Y_{\mathrm{val}}/Y_{v_2})$ | $f_{\mathrm{harm}}(Y_{\mathrm{val}}/Y_{v_2})$ | Structural / Cycle Note |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| $G_k^{(q,d)}$ ($k=4,6,8$) | **All 5 maps** | 16/64/256 | 29/125/509 | 4/4/4 | 10/58/250 | 0.0000 | .238/.054/.013 | .762/.946/.987 | .632/.652/.661 | .281/.330/.334 | Exact $B(2,k)$ conjugacy |
| $Q_8 + Q_8^2$ | `3x+1` / `3x-1` / `3x+5` | 128 | 161/232/224 | 80/128/116 | 3 / 8 / 9 | 0.0000 | .325/.308/.224 | .675/.692/.777 | .289/.241/.064 | .130/.069/.048 | `5x+1`: $\beta_1=4, f_h=.831/.135$ |
| $\mathcal{T}_{63}$ | `3x+1` / `3x-5` | 32 | 45 / 41 | 20 / 17 | 0 / 0 | 1.0000 / 1.0000 | 0 / 0 | 0 / 0 | 1.0000 / 1.0000 | 0 / 0 | `3x-5`: isolated $25\leftrightarrow 35$ |
| $\mathcal{T}_{63}$ | `3x-1` / `3x+5` / `5x+1` | 32 | 44/36/30 | 19/14/11 | 0 / 0 / 0 | .988/.910/.931 | .012/.090/.069 | 0 / 0 / 0 | .999/.9996/.991 | 0 / 0 / 0 | Tailed 2-cycles & 3-cycles |
| $\mathcal{T}_{127}$ | `3x-1` / `3x-5` | 64 | 96 / 91 | 44 / 40 | 1 / 0 | .8291 / .9982 | .0096 / .0018 | .1613 / 0 | .9994 / .9996 | .00002 / 0 | 7-cycle vs tail $95\to 35$ |
| $\mathcal{T}_{511}$ | `3x+1` / `3x-1` / `3x-5` | 256 | 402/402/396 | 190/190/185 | 0 / 1 / 1 | 1.00/.955/.960 | 0/.0037/.0016 | 0/.0416/.0385 | 1.00/.9998/.9999 | 0 / 0+ / 0+ | `3x+5`/`5x+1`: $c_3=2, \beta_1=0$ |
| $\mathcal{T}_{127}$+mod-$2^4$ | `3x+1` / `3x-1` / `3x-5` | 64 | 151/149/143 | 55/53/47 | 36/35/34 | .648/.534/.684 | .080/.202/.018 | .272/.264/.298 | .901/.922/.942 | .052/.075/.042 | `3x+1` straddles controls |
| Forest ($X=10^9$) | **All 5 maps** | 216–256 | 372–416 | 175–192 | **0** | **1.00000** | **0.00000** | **0.00000** | **1.00000** | **0.00000** | 100% Gate-0 collapse |

*(Max Pillar 2 Hodge certification error = `2.04e-15`; $f_{\mathrm{grad}}(Y_{\log}) = 1.00000$ on every row.)* `[C]`

---

## 4. Pillar 3 — Weighted DEC Hodge Star, 1-Laplacian Diffusion, & 2-Step Vorticity

**Theorem 3.1 (Universal Contractible Cone & Stationary Current Solenoidal Theorem on $P_k^{(q,d)}$).** `[P]`
Let $P_k^{(q,d)}$ be the mod-$2^k$ Syracuse Markov chain on $\mathcal{O}_k$ ($n_0 = 2^{k-1}$), where $x$ transitions with probability $2^{-v}$ to the $2^v$ odd lifts of $(qx+d)/2^v \pmod{2^{k-v}}$ (uniform $2^{-(k-1)}$ when $2^k \mid qx+d$). Equip $\mathrm{Cl}(P_k^{(q,d)})$ with DEC Hodge star $\star_1 = \mathrm{diag}(w_e)$, $w_e = \frac{1}{2}(p_{uv}+p_{vu})$.
1. **Universal 5-Map Terras Conjugacy:** Under $\Phi_k^{(q,d)}|_{\mathcal{O}_k}$, $P_k^{(q,d)}$ is conjugated to deleting the leading $1$ and $v-1$ consecutive zeros from an odd parity vector and padding $v$ uniform bits on the right—completely independent of both $q$ and $d$. Hence **all 5 maps (`3x+1, 3x-1, 3x+5, 5x+1, 3x-5`) have identically isomorphic complexes, weighted spectra, Hodge decompositions, and heat kernels** for all $k \in \{4..8\}$ (certified `< 1e-12`). `[P][C]`
2. **Contractible Cone Collapse ($\beta_1 \equiv 0$) & Stationary Current:** The two vertices satisfying $v_2(qx+d) \ge k-1$ connect to EVERY vertex in $\mathcal{O}_k$. Any clique complex containing a universal apex vertex is a **contractible cone**, forcing $\beta_1 \equiv 0$, $Y_{\mathrm{harm}} \equiv 0$, and exact exponential decay $\|e^{-t\Delta_{1,W}} Y\|_{W_1}^2 \to 0$ as $t\to\infty$. Because $P_k$ is doubly stochastic ($\sum_u p_{uv} = \sum_v p_{uv} = 1$), the probability-current cochain $Y_{\mathrm{prob}}(u,v) = (p_{uv}-p_{vu})/w_e$ satisfies $d_0^\top W_1 Y_{\mathrm{prob}} \equiv 0$, making it **100% pure curl** ($f_{\mathrm{grad}}=0, f_{\mathrm{curl}}=1, f_{\mathrm{harm}}=0$). `[P][C]`
3. **Apex-Punctured Complex $P_k^\circ$:** Removing the 2 universal cone vertices unlocks rich homology ($\beta_1 = 3, 20, 75$ and $f_{\mathrm{harm}}(Y_{\mathrm{prob}}) = 0.0862, 0.3791, 0.5999$ at $k=5,6,7$), while **preserving exact 5-map invariance** across all 5 maps. `[P][C]`

**Theorem 3.2 (2-Step Syracuse Triangle Vorticity on 4,096 56-bit Haar Orbits).** `[P]`
Evolving 4,096 deterministic 56-bit odd Haar seeds ($x_0 \in [2^{55}, 2^{56})$) for $L=32$ Syracuse steps in overflow-free `__uint128_t` ($126,976$ 2-step triangles $(x_i, x_{i+1}, x_{i+2})$ per map; strip complex $n_0=33, n_1=63, n_2=31, \beta_1=0$):
1. **Mixed 2-Adic/Archimedean Cochain** ($v_2-\log_2 q$ on 1-step edges, $-\log_2(T^2(x)/x)$ on 2-step chords): exact cancellation gives $\omega_{\mathrm{mix}}(x) = \log_2(1+\frac{d}{qx}) + \log_2(1+\frac{d}{qT(x)}) = O(|d|/2^{55})$, verified $\max |\omega_{\mathrm{mix}}(x_0)| \in [2.71\times 10^{-14}, 3.25\times 10^{-13}]$. `[P][C]`
2. **Symmetric Midpoint Valuation Cochain** $Y_{\mathrm{sym}}(u,v) = \frac{1}{2}(\tilde{v}_u + \tilde{v}_v)$ ($\tilde{v}_u = v_2(qu+d)-\log_2 q$): $\omega_{\mathrm{sym}}(x) = \tilde{v}(T(x))$ has mean $2-\log_2 q$ and $\mathrm{sd}=\sqrt{2}$, while $f_{\mathrm{curl}}/f_{\mathrm{grad}} \approx 0.716$ shows **zero separation across all 5 maps** ($|z_{\mathrm{Welch}}| \le 0.68$). `[P][C]`
3. **Nonlinear Valuation–Log Displacement Cochain** $Y_{\mathrm{nl}}(u\to v) = v_2(qu+d)\log_2(v/u)$: $\omega_{\mathrm{nl}}(x) = (v_1-v_0)\log_2(x_2/x_1) \approx -(v_1-v_0)(v_1-\log_2 q)$ has **universal $(q,d)$-independent mean $\mathbb{E}[\omega_{\mathrm{nl}}] = -\mathrm{Var}(v_1) = -2$** (observed $-1.969$ to $-2.052$). On $f_{\mathrm{curl}}/f_{\mathrm{grad}}$, all four $q=3$ maps are indistinguishable (`0.1021–0.1045`, $|z| \le 2.03$), while `5x+1` shifts to `0.1182` ($z=+13.89$) strictly from $\log_2 5 \neq \log_2 3$. `[P][R][C]`

**Proof sketch of Theorems 3.1–3.2.** `[P]`
- *Contractible Cone & Pure Curl:* Any vertex $u\in\mathcal{O}_k$ with $v_2(qu+d) \ge k-1$ satisfies $p(u\to v) > 0$ for all $v\in\mathcal{O}_k$, so $\mathrm{Cl}(P_k^{(q,d)})$ is a cone with apex $u$ and hence contractible ($\tilde{H}_m=0$ for all $m\ge 0$, $\beta_1=0$, $Y_{\mathrm{harm}}=0$). Double stochasticity gives $(d_0^\top W_1 Y_{\mathrm{prob}})(x) = \sum_v (p_{vx}-p_{xv}) = 1-1 = 0$, forcing $Y_{\mathrm{prob}} \in \mathrm{im}(W_1^{-1} d_1^\top)$ (100% pure curl).
- *Universal Vorticity Constant:* On 56-bit Haar orbits, $v_0, v_1$ are asymptotically i.i.d. $\mathrm{Geom}(1/2)$ (mean $2$, variance $2$) and $\log_2(x_2/x_1) = \log_2 q - v_1 + O(|d|/x_1)$, whence $\mathbb{E}[\omega_{\mathrm{nl}}] = \mathbb{E}[(v_1-v_0)(\log_2 q - v_1)] = -(\mathbb{E}[v_1^2]-\mathbb{E}[v_0]\mathbb{E}[v_1]) = -\mathrm{Var}(v_1) = -2$ independently of $(q,d)$. $\square$

| $P_k^{(q,d)}$ (All 5 Maps Identical) | $n_0$ | $\|E\|$ | $\|T\|$ | $\beta_1$ | $f_{\mathrm{curl}}(Y_{\mathrm{prob}})$ | $f_{\mathrm{grad}}(Y_{v_2})$ | $f_{\mathrm{curl}}(Y_{v_2})$ | $\lambda_{\min}^+(L_1^{\mathrm{dn}})$ | $\lambda_{\min}^+(L_1^{\mathrm{up}})$ | $E(0.5)$ | $E(2.0)$ | $E(\infty)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $k=4$ | 8 | 22 | 28 | 0 | 1.0000 | 0.7847 | 0.2153 | 0.466 | 14.656 | 0.2540 | 0.0197 | 0.0000 |
| $k=5$ ($P_5^\circ$: $\beta_1=3, f_h=.086$) | 16 | 65 | 106 | 0 | 1.0000 | 0.6815 | 0.3185 | 0.354 | 8.218 | 0.2227 | 0.0220 | 0.0000 |
| $k=6$ ($P_6^\circ$: $\beta_1=20, f_h=.379$) | 32 | 171 | 321 | 0 | 1.0000 | 0.5882 | 0.4118 | 0.279 | 8.181 | 0.1998 | 0.0246 | 0.0000 |
| $k=7$ ($P_7^\circ$: $\beta_1=75, f_h=.600$) | 64 | 420 | 852 | 0 | 1.0000 | 0.5063 | 0.4937 | 0.225 | 8.116 | 0.1833 | 0.0293 | 0.0000 |
| $k=8$ | 128 | 988 | 2127 | 0 | 1.0000 | 0.4402 | 0.5598 | — | — | — | — | 0.0000 |

| 56-bit Haar Orbits (`4,096` $\times$ `32` steps) | $\max\|\omega_{\mathrm{mix}}(x_0)\|$ | $\mathbb{E}[\omega_{\mathrm{sym}}]$ | $\mathbb{E}[\omega_{\mathrm{nl}}]$ | $f_{\mathrm{curl}}/f_{\mathrm{grad}}$ ($Y_{\mathrm{sym}}$) | $z_{\mathrm{sym}}$ vs `3x+1` | $f_{\mathrm{curl}}/f_{\mathrm{grad}}$ ($Y_{\mathrm{nl}}$) | $z_{\mathrm{nl}}$ vs `3x+1` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `2.71e-14` | +0.4112 | -1.9691 | 0.7156 $\pm$ 0.2752 | +0.00 | 0.1021 $\pm$ 0.0517 | +0.00 |
| `3x-1` | `6.63e-14` | +0.4171 | -2.0117 | 0.7149 $\pm$ 0.2665 | -0.12 | 0.1032 $\pm$ 0.0518 | +0.90 |
| `3x+5` | `1.38e-13` | +0.4118 | -1.9806 | 0.7198 $\pm$ 0.2830 | +0.68 | 0.1024 $\pm$ 0.0509 | +0.19 |
| `5x+1` | `1.61e-13` | -0.3235 | -2.0046 | 0.7161 $\pm$ 0.3238 | +0.08 | 0.1182 $\pm$ 0.0530 | +13.89 |
| `3x-5` | `3.25e-13` | +0.4257 | -2.0515 | 0.7134 $\pm$ 0.2723 | -0.35 | 0.1045 $\pm$ 0.0525 | +2.03 |

*(Max Pillar 3 Hodge certification error = `4.25e-15`; exact Parseval match `< 1e-11` on all spectral heat kernels.)* `[C]`

---

## 5. Pillar 4 — Complete Real-Cycle Hodge & Simplicial 1-Laplacian Atlas

We enumerate all `339` canonical primitive positive real cycles (`336` for $3x+d$, odd $|d| \le 255$, $\gcd(C,6|d|)=1$, $\max K=89, \max S=162$; plus `3` for $5x+1$: $\{1,3\}, \{13,33,83\}, \{17,43,27\}$) and pair each with `5` uniform primitive compositions of $S$ into $K$ positive parts (`1,695` exact rational bridges computed via extended-precision Steiner log-sum-exp, cross-checked against exact integer $\log_2 x_i$ to `< 1e-11` on all `339` cycles). Excluding `23` degenerate $K<3$ cycles leaves `316` real cycles (`314` for $3x+d$, `2` for $5x+1$) vs `1,580` bridges (`1.91e-15` max Hodge residual). `[C]`

**Theorem 4.1 (Möbius/Cylindrical Band Hodge Spectrum & Exact Fourier–Hodge Law on $K_{\mathrm{2step}}(C)$).** `[P]`
Let $K_{\mathrm{2step}}(C)$ be the $K$-triangle band ($C_K$ plus 2-step chords $(i,i+2)$ and triangles $(i,i+1,i+2)$ for $K \ge 5$; note that the full clique complex $\mathrm{Cl}(C_K \cup C_K^2)$ caps $K=5$ into $K_5$ and $K=6$ into the octahedron $S^2$ with $\beta_1=0$, coinciding with $K_{\mathrm{2step}}$ for all $K \ge 7$).
1. For all $K \ge 5$, $\beta_1(K_{\mathrm{2step}}) = 1$ with unique harmonic generator $h(i\to i+1)=1, h(i\to i+2)=2$ ($\|h\|_2^2 = 5K$). Hence the unit cyclic flow $Y_{\mathrm{unit}} \equiv 1$ obeys the exact universal energy split $(f_{\mathrm{grad}}, f_{\mathrm{curl}}, f_{\mathrm{harm}}) = (0, 1/10, 9/10)$ for every cycle and bridge with $K \ge 5$. `[P][C]`
2. For the zero-mean valuation-excess flow $Y_v(i\to i+1) = \tilde{v}_i = v_i - S/K$ ($0$ on 2-step chords), $\langle Y_v, h\rangle = 0$ forces $f_{\mathrm{harm}}(Y_v) \equiv 0$, while DFT diagonalization gives the exact closed-form gradient fraction (certified to `< 1e-11` across all cycles and bridges):
   $$f_{\mathrm{grad}}(Y_v) = \frac{\sum_{m=1}^{K-1} |\widehat{\tilde{v}}_m|^2 / \big(1 + 4\cos^2(\pi m/K)\big)}{\sum_{m=1}^{K-1} |\widehat{\tilde{v}}_m|^2}, \qquad f_{\mathrm{curl}}(Y_v) = 1 - f_{\mathrm{grad}}(Y_v).$$

**Theorem 4.2 (Interval-Nerve Vanishing & Octave-Connectivity Theorem on $K_{\mathrm{oct}}(C)$).** `[P]`
Let $K_{\mathrm{oct}}(C) = \mathrm{Cl}(G_{\mathrm{oct}}(C))$ where $(i,j) \in E \iff |\log_2(x_i/x_j)| \le 1$, and $K_{\mathrm{oct}}^+(C) = \mathrm{Cl}(G_{\mathrm{oct}}(C) \cup C_K)$ with signed cyclic step-distance flow $Y_{\mathrm{step}}(i\to j) = (j-i)_{\mathrm{cyc}} \in (-K/2, K/2]$.
1. **Interval-Nerve Vanishing:** $G_{\mathrm{oct}}(C)$ is a unit interval graph (nerve of $[\log_2 x_i - \frac{1}{2}, \log_2 x_i + \frac{1}{2}] \subset \mathbb{R}$), hence chordal and homotopy equivalent to a disjoint union of intervals: **$\beta_1(K_{\mathrm{oct}}(C)) \equiv 0$ unconditionally** (certified on all cycles and bridges), with $\beta_0(K_{\mathrm{oct}}(C)) = 1 + \#\{\text{octave gaps } > 1\}$.
2. **Octave-Connectivity Theorem:** For ANY positive $3x+d$ cycle or rational bridge with $d < 0$, or with $d > 0$ and $x_{\min} \ge d$, every upward step obeys $T(x) \le (3x+d)/2 < 2x$ (strict even at $x=d$ since $4d/2$ is even). Because no upward step can jump across a factor of $2$, an octave gap is mathematically impossible: **$\beta_0(K_{\mathrm{oct}}(C)) \equiv 1$ identically**. `[P]`
3. **Cycle-Augmented Homology:** In $K_{\mathrm{oct}}^+(C)$, nonzero $\beta_1 > 0$ arises solely when large downward drops ($v_i \ge 3$) bridge across chords (`188/316` real, `893/1580` bridges; max $|E|=1469, |T|=13609$). `[C]`

**Proof sketch of Theorems 4.1–4.2.** `[P]`
- *Band Harmonicity & DFT Formula:* On $K_{\mathrm{2step}}(C)$ ($K\ge 5$), $\chi = K-2K+K = 0$ with $\beta_0=1, \beta_2=0$ (nonempty boundary), so $\beta_1=1$. Cyclic symmetry gives a unique harmonic generator $h$ with $(c_1, c_2)$ on 1-step and 2-step edges; $d_0^\top h=0$ is automatic and $d_1 h = 2c_1-c_2 = 0$ forces $c_2=2c_1$, $\|h\|_2^2=5K$, and $f_{\mathrm{harm}}(Y_{\mathrm{unit}}) = (3K)^2/(2K\cdot 5K) = 9/10$. On Fourier mode $m\neq 0$ ($\theta_m=2\pi m/K$), $|(d_0 s)_1|^2 = 4\sin^2(\theta_m/2)$ and $|(d_0 s)_2|^2 = 16\sin^2(\theta_m/2)\cos^2(\theta_m/2)$, yielding gradient weight $1/(1+4\cos^2(\theta_m/2))$.
- *Interval Nerve & Octave Connectivity:* Applying the Nerve Theorem to $[t_i-\frac{1}{2}, t_i+\frac{1}{2}]\subset\mathbb{R}$ proves $\beta_1(K_{\mathrm{oct}})\equiv 0$. If an octave gap separated $A=\{x_i \le x_{(r)}\}$ from $B=\{x_i \ge x_{(r+1)}\}$ with $\min B > 2\max A$, cycle closure would require an upward transition $a\in A \mapsto T(a)\in B$ with $T(a)/a > 2$, contradicting $T(a) \le (3a+d)/2 < 2a$ whenever $d<0$ or $a\ge x_{\min}\ge d>0$. $\square$

| Stratum ($K\ge 3$, real / bridges) | $f_{\mathrm{grad}}(K_{\mathrm{2step}})$ (W / P $z$) | $\|\rho(s_v^*, \log_2 x)\|$ (W / P $z$) | $\beta_0(K_{\mathrm{oct}})$ (W / P $z$) | $\beta_1(K_{\mathrm{oct}}^+)$ (W / P $z$) | $f_{\mathrm{grad}}(K_{\mathrm{oct}}^+)$ (W / P $z$) | $f_{\mathrm{harm}}(K_{\mathrm{oct}}^+)$ (W / P $z$) | $\lambda_{\min}^+(L_0(K_{\mathrm{oct}}^+))$ (W / P $z$) |
|---|---:|---:|---:|---:|---:|---:|---:|
| All `3x+d` (`314` / `1570`) | .5177 vs .5227 (-0.49 / -0.84) | .8739 vs .8755 (-0.36 / -0.69) | 1.510 vs 1.467 (+0.90 / +1.32) | 1.162 vs 1.187 (-0.25 / -0.51) | .269 vs .242 (+1.96 / +2.34) | .114 vs .093 (+1.42 / +1.71) | 1.720 vs 1.807 (-1.10 / -1.42) |
| `d > 0` (`222` / `1110`) | .5303 vs .5334 (-0.23 / -0.45) | .8654 vs .8693 (-0.67 / -1.46) | 1.721 vs 1.660 (+1.00 / +1.32) | 1.464 vs 1.489 (-0.19 / -0.40) | .271 vs .241 (+1.78 / +2.14) | .137 vs .102 (+1.76 / +2.19) | 1.464 vs 1.588 (-1.67 / -2.31) |
| `d < 0` (`92` / `460`) | .4875 vs .4971 (-0.71 / -0.81) | .8946 vs .8907 (+0.83 / +0.88) | 1.000 vs 1.000 (0.00 / 0.00) | 0.435 vs 0.457 (-0.29 / -0.36) | .266 vs .244 (+0.84 / +0.99) | .059 vs .069 (-0.54 / -0.52) | 2.337 vs 2.338 (-0.01 / -0.01) |
| `x_min < |d|` (`152` / `760`) | .5358 vs .5479 (-0.71 / -1.57) | .8517 vs .8550 (-0.43 / -0.98) | 2.053 vs 1.947 (+1.47 / +1.59) | 1.796 vs 1.883 (-0.51 / -1.08) | .260 vs .238 (+1.07 / +1.33) | .141 vs .111 (+1.20 / +1.61) | 1.290 vs 1.413 (-1.66 / -2.88) |
| `x_min >= |d|` (`162` / `810`) | .5008 vs .4991 (+0.15 / +0.19) | **.8948 vs .8948 (+0.01 / +0.02)** | 1.000 vs 1.016 (-3.38* / -2.45) | 0.568 vs 0.533 (+0.50 / +0.66) | .278 vs .245 (+1.68 / +1.94) | .089 vs .075 (+0.78 / +0.79) | 2.123 vs 2.178 (-0.42 / -0.48) |
| `x_min >= |d|, d>0` (`70` / `350`) | .5183 vs .5018 (+0.87 / +1.23) | .8951 vs .9002 (-0.82 / -1.20) | 1.000 vs 1.037 (-3.41* / -2.50) | 0.743 vs 0.634 (+0.87 / +1.18) | .294 vs .245 (+1.58 / +1.79) | .127 vs .083 (+1.44 / +1.50) | 1.842 vs 1.967 (-0.78 / -0.87) |
| `x_min >= |d|, d<0` (`92` / `460`) | .4875 vs .4971 (-0.71 / -0.81) | .8946 vs .8907 (+0.83 / +0.88) | 1.000 vs 1.000 (0.00 / 0.00) | 0.435 vs 0.457 (-0.29 / -0.36) | .266 vs .244 (+0.84 / +0.99) | .059 vs .069 (-0.54 / -0.52) | 2.337 vs 2.338 (-0.01 / -0.01) |
| `5x+1` (`2` / `10`) | 1.000 vs 1.000 (0.00 / 0.00) | 1.000 vs 1.000 (+0.14 / +0.21) | 2.000 vs 1.800 (+0.19 / +0.20) | 0.000 vs 0.000 (0.00 / 0.00) | 0.000 vs 0.000 (0.00 / 0.00) | 0.000 vs 0.000 (0.00 / 0.00) | 3.000 vs 3.000 (0.00 / 0.00) |

*\*Exact Artifact Resolution `[P][C]`:* The sole $|z|>3$ entry across the entire 8-stratum atlas ($\beta_0(K_{\mathrm{oct}})$ at $z_{\mathrm{Welch}}=-3.41$ in $x_{\min}\ge |d|, d>0$) is **100% accounted for by Theorem 4.2**: `21/350` unconditioned $(K,S)$ rational bridges dipped below $x'_{\min} < d$, and **all `12/12` (`100.0%`)** of the bridges with $\beta_0 > 1$ belonged to that dipped subset. Conditioning bridges on $x'_{\min} \ge d$ restores $\beta_0 \equiv 1.0000$ identically ($z=0.00$). Every genuine HodgeRank and 1-Laplacian metric in the asymptotic stratum $x_{\min} \ge |d|$ is statistically null—most sharply the HodgeRank potential correlation $|\rho(s_v^*, \log_2 x)|$, matching `0.8948` vs `0.8948` ($z_{\mathrm{Welch}}=+0.01, z_{\mathrm{Paired}}=+0.02$). `[R][C]`

---

## 6. Consolidated Refutations, Certification Summary, & Gate-0 Closure

| Pillar | Scope & Verification | Max Hodge Error | Exact Theorems `[P]` | Gate-0 Outcome `[R]` |
|---|---|---:|---|---|
| 1 | 9 primes $\times$ 5 maps + Abelian $p\mid d$ + $p=5,19$ | `5.07e-16` | Thms 1.1–1.3 ($d$-iso, $R_{\mathrm{eff}}$ dipole, $|T|=4, \beta_1=p-7$) | Exact $d$-invariance across $3x\pm 1, 3x\pm 5$ |
| 2 | $Q_k, G_k$ ($k=4..8$), $\mathcal{T}_N$ ($N\le 511$), $X=10^9$ | `2.04e-15` | Thms 2.1–2.3 ($G_k \cong B(2,k)$, acyclicity equiv.) | 100% Gate-0 collapse at $X=10^9$; $Y_{\log}$ blind |
| 3 | DEC $P_k, P_k^\circ$ ($k=4..8$), `4,096` 56-bit Haar orbits | `4.25e-15` | Thms 3.1–3.2 (contractible cone, $\mathbb{E}[\omega_{\mathrm{nl}}]=-2$) | Universal 5-map invariance on $P_k$; $|z|\le 2.03$ |
| 4 | `339` real cycles vs `1,695` matched $(K,S)$ bridges | `1.91e-15` | Thms 4.1–4.2 (Fourier–Hodge, nerve, $\beta_0\equiv 1$) | Null on all 6 metrics in $x_{\min}\ge |d|$ ($|z|\le 1.68$) |

### Refuted Hypotheses `[R]`
1. **HodgeRank Global Lyapunov Separation (`[R]`):** On finite truncated complexes $\mathcal{T}_N$, $f_{\mathrm{harm}} > 0$ (or $f_{\mathrm{curl}} > 0$) detects cycles *if and only if* they already close inside $[1,N]$ (excluding isolated 2-cycles); on cycle-free large boxes ($X=10^9$), all 5 maps collapse identically to $f_{\mathrm{grad}}=1.000000, f_{\mathrm{harm}}=0$, while $Y_{\log}$ is 100% gradient even when cycles exist.
2. **Modular & 2-Adic Simplicial 1-Laplacian Obstructions (`[R]`):** Schreier clique complexes $K_p(q,d)$ ($p\nmid 2qd$) are exactly $d$-isomorphic across $3x\pm 1, 3x\pm 5$; both $G_k^{(q,d)} \cong B(2,k)$ and the DEC Syracuse Markov complex $P_k^{(q,d)}$ (and punctured $P_k^\circ$) are universally isomorphic across **all 5 maps including `5x+1`** via the Terras bijection, with $\mathrm{Cl}(P_k)$ a contractible cone ($\beta_1 \equiv 0$, $E(t) \to 0$).
3. **2-Step Vorticity & Real-Cycle Hodge/Spectral Signatures (`[R]`):** 56-bit Haar orbits exhibit vanishing mixed archimedean curl $O(|d|/2^{55})$, universal nonlinear vorticity $\mathbb{E}[\omega_{\mathrm{nl}}]=-2$, and no $q=3$ curl-to-gradient separation. On the full `339`-cycle real atlas vs `1,695` matched $(K,S)$ bridges, all HodgeRank and simplicial 1-Laplacian invariants are statistically null in the high-orbit $x_{\min}\ge |d|$ regime, closing Combinatorial Hodge–Helmholtz and DEC 1-Laplacian theory cleanly at **Gate-0 NEGATIVE**. `[R]`

### Computational Verification Ledger `[C]`
- **Compiler & Guardrails:** Four standalone C11 programs sharing one exact Hodge–Helmholtz linear-algebra header (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `0` warnings, `0` Lean lines), each executed deterministically under `ulimit -v 240000` (240 MB virtual RAM) and `timeout 12s`.
- **Runtime & Assertions:** End-to-end build + replay completes in `6.96 s` (`EXIT 0`): Pillar 1 (`10 ms`), Pillar 2 (`103 ms`), Pillar 3 (`1,778 ms`), Pillar 4 (`2,425 ms`). Every Hodge decomposition across all four pillars passed exact chain-complex exactness (`||d_1 d_0|| = 0`), orthogonality, harmonicity, Pythagorean energy conservation (`max residual 4.25e-15`), and dual-prime exact Betti certification (`0` assertion failures). `[C]`
