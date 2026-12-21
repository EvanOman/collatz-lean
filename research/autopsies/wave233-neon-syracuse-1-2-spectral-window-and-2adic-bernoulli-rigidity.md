# Wave 233-Neon: The $(1, 2)$ Contractive Spectral Window & Full Essential-Spectrum Disk of $\mathcal{L}_{q, d, s}$, and Universal $2$-Adic Bernoulli Synchronization, Four-Tier Mod-$2^M$ Classification, & the 5-Axiom Rigidity Matrix for `3x + 1`

> **Scope & Verification Ledger (`Tests 608–609`, Candidate Dossier `#257`):** This dossier pairs two foundational structural breakthroughs — (I) the exact spectral theory of the weighted Syracuse transfer operator $(\mathcal{L}_{q, d, s} f)(x) = \sum_{U_{q, d}(y) = x} (x/y)^s f(y)$, proving the **Exact Entropy-Margin Identity** $\lambda_q(s_*(q)) = q^{-(1 - H_2(\log_q 2))}$ and **$q = 3$ uniqueness** in $(1, \infty)$ (contractive window $(1, 2)$, minimum $\lambda_3(s_*) = 3^{-0.05004447} = 0.94650458$ at $s_* = 1.43803266$), **exact $m$-step rank-1 collapse** $(\mathcal{M}_{q, d, s}^{(m)})^m = \lambda_q(s)^m \sigma_m^{(q, d, s)} \mathbf{1}^T$ ($\lambda_2 \equiv 0$, verified through $m = 8$, $3^8 = 6{,}561$), **exact $\ell^2(\mathbb{O}, x^{-s})$ Collatz spectral equivalence** ($\dim\ker(\mathcal{L}_{3,1,s} - I) = \dim\ker(\mathcal{L}_{3,1,s}^\dagger - I) = 1$ for all $s \in (1, 2)$), and the **Full Essential Spectrum Disk Theorem** ($\overline{\mathbb{D}}(0, (q/2)^\theta) \subseteq \sigma_{\mathrm{ess}}(\mathcal{L}_{q, d, s}; \ell^p(\mathbb{O}, x^{-\alpha}))$ for every $1 \le p \le \infty$; complete $\ell^1$ spectrum $\sigma = \sigma_{\mathrm{ess}} = \overline{\mathbb{D}}(0, (q/2)^{s-\alpha})$; on $\ell^2(x^{-s_*})$, $\rho_{\mathrm{ess}} \ge (3/2)^{s_*/2} \approx 1.3385 > 1$; **`Test 608`**, independent C11 replay `0.971 s`, `0` errors), and (II) the **Universal $2$-Adic Bernoulli Synchronization Theorem** ($m_2$-preservation $\iff \pi_{\vec{d}}$ bijective $\iff \Phi_{\vec{d}}$ is a measure-theoretic isomorphism to the full $(1/2, 1/2)$ Bernoulli shift, forcing automatic ergodicity/strong-mixing/exactness and ZERO clopen or positive-measure splits at every $M \ge 1$), the **Four-Tier Topological & Metric Classification** (discovering **`1,280` strictly non-isometric bi-Lipschitz homeomorphisms** at $M = 4$ out of all $40{,}320$ bijections, witness $H_{16}$ with exact lag `2`), **sharp (A2)-vs.-(A3) phase separation** via $U_8$ (**Exact Fibonacci Survival Law** $d(B_K) = F_{K+4}/2^{K+2}$ proving natural-density-$1$ divergence) and **$W_{16}$** (100% irreducible zero-trap chaotic divergence with exact $p_{\mathrm{odd}} = 25/32$, $\Lambda = +0.238252\text{ bits/step}$, `98.071%` divergence), and the **Master 5-Axiom Rigidity Separation Matrix** proving Half 2 requires all five axioms (A1)–(A5) while Half 1 hits an unbroken phase wall at **(A1)+(A2)+(A3$_{\text{meas}}$)** (`0` divergent orbits across all `40,346` exhaustively audited mod-$2^M$ bijections for $M \le 4$; **`Test 609`**, independent C11/Python replay `1.49 s`, `0` errors).
>
> **Epistemic Tags:** `[P]` rigorously proved theorem; `[C]` exact computational verification (`0` errors, `0` warnings under reproducible replay); `[R]` counterexample-backed refutation or proved barrier; `[H]` open frontier.

---

## Part I — The $(1, 2)$ Contractive Spectral Window of $\mathcal{L}_{q, d, s}$, Exact $3$-Adic Collapse, & Full Essential-Spectrum Disk Barrier (`Test 608`)

### The $(1, 2)$ Contractive Spectral Window of the Weighted Syracuse Transfer Operator $\mathcal{L}_{q, d, s}$: Exact $3$-Adic Spectrum, Operator Phase Diagram, Cycle/Divergence Eigenspaces, and Essential-Spectrum Barrier Audit

> **Epistemic Status Legend:** `[P]` = self-contained proved theorem; `[C]` = exact verified numerical computation (C11, `-O2 -Wall -Wextra -Werror -std=c11`, verified under strict 240 MB RAM and 12s timeout caps); `[R]` = rigorous barrier or counterexample; `[H]` = open frontier problem.

---

#### Executive Summary

For an odd multiplier $q \ge 3$ and odd offset $d > -q$ with $\gcd(d, q) = 1$, define the Syracuse map $U_{q, d}(y) := (qy + d)/2^{v_2(qy+d)}$ on the positive odd integers $\mathbb{O} := 2\mathbb{Z}_{\ge 0} + 1$, and for $s \in \mathbb{R}$ define the **weighted Syracuse transfer operator**
$$(\mathcal{L}_{q, d, s} f)(x) \;:=\; \sum_{U_{q, d}(y) = x} \left(\frac{x}{y}\right)^s f(y) \qquad (x \in \mathbb{O}).$$
This report establishes four coupled structural results and a complete barrier audit:

1. **Exact $q$-Multiplier Phase Transition, $q = 3$ Uniqueness, and Exact $3$-Adic Spectrum (`[P][C]`):**
   - For every odd $q \ge 3$ with $\gcd(d, q) = 1$ and every $s > 0$, the asymptotic $1$-step symbol $c_{q, d}(r; s) := \lim_{k \to \infty} (\mathcal{L}_{q, d, s} 1)(r + kq)$ vanishes off the coset $d\langle 2 \rangle \subseteq (\mathbb{Z}/q\mathbb{Z})^\times$ yet has exact residue-class average $\lambda_q(s) := \frac{q^{s-1}}{2^s - 1}$ (even when $2$ is not a primitive root mod $q$, e.g., $q = 7$).
   - The multiplier $q = 3$ is the **unique** odd integer $q \ge 3$ whose contractive window $\{s > 0 : \lambda_q(s) < 1\}$ intersects the summable regime $(1, \infty)$: explicitly, $(1, 2)$ for $q = 3$, with exact unique global minimum at
     $$s_*(3) \;=\; \log_2\!\left(\frac{\ln 3}{\ln(3/2)}\right) \;\approx\; 1.4380326592822024, \qquad \lambda_3(s_*) \;=\; 3^{-(1 - H_2(\log_3 2))} \;\approx\; 0.9465045768325843,$$
     where $1 - H_2(\log_3 2) \approx 0.0500444728116695$ is the exact Collatz binary-entropy margin. More generally, $\lambda_q(s_*(q)) = q^{-(1 - H_2(\log_q 2))}$ holds identically for every $q > 2$.
   - The canonical lift-averaged $q$-adic transfer matrix $\mathcal{M}_{q, d, s}^{(m)}$ on $\mathbb{Z}/q^m\mathbb{Z}$ has exact Perron–Frobenius eigenvalue $\Lambda_m(s) = \lambda_q(s)$ for **every** $m \ge 1$ and $s > 0$, and satisfies the **exact $m$-step finite-rank absorption law**
     $$\bigl(\mathcal{M}_{q, d, s}^{(m)}\bigr)^m \;=\; \lambda_q(s)^m \, \sigma_m^{(q, d, s)} \mathbf{1}^T.$$
     Consequently, **every non-Perron eigenvalue of $\mathcal{M}_{q, d, s}^{(m)}$ is identically $0$** ($\lambda_2 \equiv 0$, Jordan blocks of order $\le m$), while the unique positive Perron eigenvectors $\{\sigma_m^{(q, d, s)}\}_{m \ge 1}$ form an exact projective system defining the $s$-tilted $q$-adic Ruelle/Gibbs probability eigenmeasure $\sigma_\infty^{(q, d, s)}$ (the law of $d \sum_{k=0}^\infty q^k 2^{-(A_1+\dots+A_{k+1})}$ with $A_j \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1 - 2^{-s})$, generalizing Tao's $3$-adic Syracuse measure at $s = 1$).
2. **Exact $\ell^p(\mathbb{O}, x^{-\alpha})$ Norm Formula, Spectral Radii, and Bulk-vs.-Spike Phase Transition (`[P][C][R]`):**
   - Via the exact isometry $M_{-\alpha/p} : \ell^p(\mathbb{O}, x^{-\alpha}) \xrightarrow{\sim} \ell^p(\mathbb{O})$, $\mathcal{L}_{q, d, s}$ on $\ell^p(\mathbb{O}, x^{-\alpha})$ is isometrically conjugate to $\mathcal{L}_{q, d, \theta}$ on unweighted $\ell^p(\mathbb{O})$ with effective exponent $\theta := s - \alpha/p$ (and $\theta := s - \beta$ on $\ell^\infty(\mathbb{O}, x^{-\beta})$).
   - Because preimage fibers $U_{q, d}^{-n}(x)$ partition $\mathbb{O}$, the exact $n$-step operator norm holds in closed form for every $n \ge 1$:
     $$\|\mathcal{L}_{q, d, s}^n\|_{\ell^1(x^{-\alpha})} = \sup_{y \in \mathbb{O}} \left(\frac{U_{q, d}^n(y)}{y}\right)^\theta, \qquad \|\mathcal{L}_{q, d, s}^n\|_{\ell^p(x^{-\alpha})} = \sup_{x \in \mathbb{O}} \Bigl(\bigl(\mathcal{L}_{q, d, \theta p'}^n 1\bigr)(x)\Bigr)^{1/p'} \quad (1 < p \le \infty).$$
   - In particular, the unweighted pushforward $P_{q, d} = \mathcal{L}_{q, d, 0}$ is **unbounded** on $\ell^p(\mathbb{O}, x^{-s})$ for every $s > 0$ and $1 \le p \le \infty$, whereas $\mathcal{L}_{q, d, s}$ is bounded on $\ell^1(\mathbb{O}, x^{-\alpha})$ iff $\alpha \le s$, and on $\ell^p(\mathbb{O}, x^{-\alpha})$ ($1 < p \le \infty$) iff $\alpha < p s$.
   - The $n$-step bulk supremum $M_n(\theta) := \max_{r \bmod 3^n} F_n(r; \theta)$ satisfies the exact duality $F_n(r; \theta) = 3^n \lambda_3(\theta)^n \sigma_n^{(3, 1, \theta)}(r)$, yielding the proved lower bound $\rho_\infty(\theta) \ge \max\{(3/2)^\theta, \lambda_3(\theta)\}$ with an exact crossover at $\theta_c = \log_2(3/2) \approx 0.5849625$. For $s \in (1, 2)$, the bulk average decays as $\lambda_3(s)^n \to 0$ while the supremum at $r \equiv -1 \pmod{3^n}$ explodes as $(3/2)^{ns} \to \infty$.
3. **Exact Cycle/Divergence Eigenspace Equivalence & Finite-Truncation Audit (`[P][C]`):**
   - Whenever $\theta = s - \alpha \ge 0$ on $\ell^1(\mathbb{O}, x^{-\alpha})$, or $p s - \alpha > p - 1$ on $\ell^p(\mathbb{O}, x^{-\alpha})$ (in particular on $\ell^2(\mathbb{O}, x^{-s})$ for every $s > 1$), $\ker(\mathcal{L}_{q, d, s} - I)$ is spanned **exactly** by the cycle eigenfunctions $f_C(x) = x^s \mathbf{1}_{x \in C}$, so $\dim \ker(\mathcal{L}_{q, d, s} - I) = \#\{\text{cycles of } U_{q, d}\}$.
   - On $\ell^2(\mathbb{O}, x^{-s})$ for every $s > 1$, the Hilbert-space adjoint is the unweighted Koopman composition operator $(\mathcal{L}_{q, d, s}^\dagger g)(y) = g(U_{q, d}(y))$, whose fixed space $\ker(\mathcal{L}_{q, d, s}^\dagger - I) = \overline{\operatorname{span}}\{\mathbf{1}_{\mathcal{B}}\}$ counts **all** weakly connected components (cycles plus divergent components). Thus, throughout the entire window $s \in (1, 2)$, the Collatz Conjecture is equivalent to $\dim \ker(\mathcal{L}_{3, 1, s} - I) = \dim \ker(\mathcal{L}_{3, 1, s}^\dagger - I) = 1$.
   - Conversely, whenever $\theta < 0$, $\ker(\mathcal{L}_{3, 1, s} - I) \cap \ell^p(\mathbb{O}, x^{-\alpha})$ is infinite-dimensional due to signed transient backward-ray differences, while on the positive cone $\{f \ge 0\}$ in $\ell^1(\mathbb{O}, x^{-(s+\beta)})$ ($\beta > 1$) non-cyclic eigenfunctions exist iff divergent orbits exist.
   - On any finite truncation $V_N = \{1, 3, \dots, 2N-1\}$, every cycle of length $L$ contributes the exact $L$-th roots of unity (one $\lambda = 1$ per cycle) and the non-cyclic complement is strictly nilpotent, with resolvent norms growing rapidly with $N$ due to finite climbing chains.
4. **Brutal Essential-Spectrum & Bulk-Isomorphism Barrier Audit (`[P][R][H]`):**
   - Using pairwise disjoint climbing chains and periodic $2$-adic valuation lifts with tent envelopes, we prove the **Full Essential Spectrum Disk Theorem**: for **every** $1 \le p \le \infty$ and every $(s, \alpha)$ where $\mathcal{L}_{q, d, s}$ is bounded ($\theta > 0$), the **entire closed disk** $\overline{\mathbb{D}}(0, (q/2)^\theta)$ lies in the essential spectrum $\sigma_{\mathrm{ess}}(\mathcal{L}_{q, d, s}; \ell^p(\mathbb{O}, x^{-\alpha}))$ (and at $\theta = 0$, the entire unit circle lies in $\sigma_{\mathrm{ess}}$). On $\ell^1(\mathbb{O}, x^{-\alpha})$ ($\alpha \le s$), this determines the **complete spectrum** $\sigma = \sigma_{\mathrm{ess}} = \overline{\mathbb{D}}(0, (q/2)^{s-\alpha})$.
   - Thus **no** weighted $\ell^p(\mathbb{O}, x^{-\alpha})$ space admits $\rho_{\mathrm{ess}}(\mathcal{L}_{3, 1, s}) < 1$. Moreover, $\mathcal{M}_{3, d, s}^{(m)}$ is conjugate for all $3 \nmid d$ via $r \mapsto dr \bmod 3^m$, so the $(1, 2)$ contractive well holds identically for $3x - 1$ (3 cycles) and $3x + 5$ (6 cycles). A genuine spectral-gap proof requires an anisotropic / non-local Banach space that simultaneously suppresses $2$-adic climbing Weyl sequences and breaks the $d = +1 \leftrightarrow d = -1$ bulk isomorphism (`[H]`).

---

#### 1. Front 1: Exact $q$-Multiplier Phase Transition, $q = 3$ Uniqueness, and Exact $3$-Adic Bulk Operator $\mathcal{M}_{3, d, s}^{(m)}$

##### 1.1 Theorem 1A — Exact $1$-Step Symbol, Universal Bulk Average, and $q = 3$ Uniqueness (`[P]`)

**Theorem 1A (`[P]`).** *Let $q \ge 3$ be an odd integer and let $d > -q$ be an odd integer with $\gcd(d, q) = 1$. Let $r_q := \operatorname{ord}_q(2)$ be the multiplicative order of $2$ in $(\mathbb{Z}/q\mathbb{Z})^\times$, and let $H_q := \langle 2 \rangle \le (\mathbb{Z}/q\mathbb{Z})^\times$. Then for every $s > 0$:*

1. *(Exact $1$-step asymptotic symbol.)* For every $r \in \mathbb{Z}/q\mathbb{Z}$, the limit
   $$c_{q, d}(r; s) \;:=\; \lim_{\substack{x \to \infty \\ x \in \mathbb{O},\, x \equiv r \pmod q}} (\mathcal{L}_{q, d, s} 1)(x)$$
   exists and satisfies $(\mathcal{L}_{q, d, s} 1)(x) = c_{q, d}(x \bmod q; s) + \frac{s d}{q} c_{q, d}(x \bmod q; s+1) x^{-1} + O_{q, d, s}(x^{-2})$, with exact closed form
   $$c_{q, d}(r; s) \;=\; \begin{cases} \dfrac{q^s \, 2^{-a_0(r) s}}{1 - 2^{-r_q s}} & \text{if } r \in d H_q \text{ (where } a_0(r) \in \{1, \dots, r_q\} \text{ is unique with } 2^{a_0(r)} r \equiv d \pmod q\text{)}, \\[10pt] 0 & \text{if } r \notin d H_q \text{ (in particular whenever } \gcd(r, q) > 1\text{)}. \end{cases}$$
2. *(Universal residue-class average.)* Independent of $d$ and independent of the subgroup index $[(\mathbb{Z}/q\mathbb{Z})^\times : H_q]$,
   $$\frac{1}{q} \sum_{r \in \mathbb{Z}/q\mathbb{Z}} c_{q, d}(r; s) \;=\; \frac{q^{s-1}}{2^s - 1} \;=:\; \lambda_q(s).$$
3. *(Exact entropy-margin minimum.)* On $(0, \infty)$, $\ln \lambda_q(s)$ is strictly convex with $\lambda_q(1) = 1$, $\lambda_q'(1) = \ln(q/4)$, and unique global minimizer
   $$s_*(q) \;=\; \log_2\!\left(\frac{\ln q}{\ln(q/2)}\right), \qquad \lambda_q(s_*(q)) \;=\; q^{-\bigl(1 - H_2(\log_q 2)\bigr)},$$
   where $H_2(\alpha) := -\alpha \log_2 \alpha - (1 - \alpha) \log_2(1 - \alpha)$ is binary entropy in bits.
4. *(Uniqueness of $q = 3$ in the summable regime $s > 1$.)* Among all odd integers $q \ge 3$, **$q = 3$ is the unique multiplier** for which $\{s > 0 : \lambda_q(s) < 1\}$ intersects $(1, \infty)$. Specifically:
   - For $q = 3$: $\{s > 0 : \lambda_3(s) < 1\} = (1, 2) \subset (1, \infty)$, with $s_*(3) \approx 1.4380326592822024$ and $\lambda_3(s_*(3)) = 3^{-(1 - H_2(\log_3 2))} \approx 0.9465045768325843$.
   - For every odd $q \ge 5$: $\lambda_q'(1) = \ln(q/4) > 0$, so $\lambda_q(s) > 1$ for all $s > 1$, and $\{s > 0 : \lambda_q(s) < 1\} = (s_-(q), 1) \subset (0, 1)$.

*Proof.*
**(1)** For $x \in \mathbb{O}$ with $2x > d$, $U_{q, d}(y) = x$ holds iff $y = (2^a x - d)/q$ for some integer $a \ge 1$ with $2^a x \equiv d \pmod q$ (note $2^a x - d$ is automatically odd). Hence
$$(\mathcal{L}_{q, d, s} 1)(x) = \sum_{\substack{a \ge 1 \\ 2^a x \equiv d \pmod q}} \left(\frac{q}{2^a}\right)^s \left(1 - \frac{d}{2^a x}\right)^{-s}.$$
Expanding $(1 - d/(2^a x))^{-s} = 1 + s d \cdot 2^{-a} x^{-1} + O_{s, d}(2^{-2a} x^{-2})$ uniformly for $a \ge 1$ and $x > |d|$ gives the asymptotic expansion with $c_{q, d}(r; s) = \sum_{a \ge 1 : 2^a r \equiv d (q)} (q/2^a)^s$. Since $\gcd(2, q) = \gcd(d, q) = 1$, $2^a r \equiv d \pmod q$ has a solution $a \ge 1$ iff $r \in d H_q$; when $r \in d H_q$, the solutions form the arithmetic progression $a = a_0(r) + k r_q$ ($k \ge 0$), summing to $q^s 2^{-a_0(r) s} / (1 - 2^{-r_q s})$.

**(2)** Exchanging the finite sum over $r \in \mathbb{Z}/q\mathbb{Z}$ and the absolutely convergent sum over $a \ge 1$:
$$\frac{1}{q} \sum_{r \in \mathbb{Z}/q\mathbb{Z}} c_{q, d}(r; s) = \frac{1}{q} \sum_{a = 1}^\infty \left(\frac{q}{2^a}\right)^s \#\bigl\{r \in \mathbb{Z}/q\mathbb{Z} : 2^a r \equiv d \pmod q\bigr\} = \frac{1}{q} \sum_{a = 1}^\infty \left(\frac{q}{2^a}\right)^s = \frac{q^{s-1}}{2^s - 1},$$
because $2^a$ is invertible mod $q$, so each $a \ge 1$ determines a unique residue $r \equiv 2^{-a} d \pmod q$. Equivalently, $r \mapsto a_0(r)$ is a bijection $d H_q \to \{1, \dots, r_q\}$, and $\sum_{a_0=1}^{r_q} 2^{-a_0 s}/(1 - 2^{-r_q s}) = (2^s - 1)^{-1}$.

**(3)** Set $g_q(s) := \ln \lambda_q(s) = (s - 1) \ln q - \ln(2^s - 1)$. Then
$$g_q'(s) = \ln q - \frac{2^s \ln 2}{2^s - 1}, \qquad g_q''(s) = \frac{2^s (\ln 2)^2}{(2^s - 1)^2} > 0 \quad (\forall s > 0).$$
Hence $g_q$ is strictly convex on $(0, \infty)$ with $\lim_{s \to 0^+} g_q(s) = \lim_{s \to \infty} g_q(s) = +\infty$, $g_q(1) = 0$, and $g_q'(1) = \ln q - 2 \ln 2 = \ln(q/4)$. Setting $g_q'(s_*) = 0$ yields $1 - 2^{-s_*} = \frac{\ln 2}{\ln q} =: \alpha = \log_q 2$, so $2^{-s_*} = 1 - \alpha$ and $s_*(q) = -\log_2(1 - \alpha) = \log_2(\ln q / \ln(q/2))$. Substituting $2^{s_*} - 1 = \alpha / (1 - \alpha)$ and $s_* \ln q = -\frac{\ln(1 - \alpha)}{\alpha}$:
$$\ln \lambda_q(s_*) = -\frac{\ln(1 - \alpha)}{\alpha} - \ln q - \ln \alpha + \ln(1 - \alpha) = -\ln q - \ln \alpha - \frac{1 - \alpha}{\alpha} \ln(1 - \alpha).$$
Multiplying by $\alpha / \ln 2 = 1 / \ln q$ gives
$$\log_q \lambda_q(s_*) = \frac{\alpha \ln \lambda_q(s_*)}{\ln 2} = -1 - \alpha \log_2 \alpha - (1 - \alpha) \log_2(1 - \alpha) = -\bigl(1 - H_2(\alpha)\bigr),$$
so $\lambda_q(s_*(q)) = q^{-(1 - H_2(\log_q 2))}$ identically.

**(4)** For $q = 3$, $\lambda_3(1) = \lambda_3(2) = 1$ and $g_3$ is strictly convex, so $\{s > 0 : \lambda_3(s) < 1\} = (1, 2)$. For every odd $q \ge 5$, $g_q'(1) = \ln(q/4) > 0$ and $g_q'' > 0$, so $g_q$ is strictly increasing on $[1, \infty)$, implying $\lambda_q(s) > 1$ for all $s > 1$ while $s_*(q) < 1$. $\square$

**Exact verification (`[C]`, `front1_bulk_and_3adic.c`):** Table 1 confirms Theorem 1A across $q \in \{3, 5, \dots, 19\}$ to $\le 4.4 \times 10^{-16}$. In particular, for $q = 7, d = 1$ ($r_7 = 3$, index $2$), $c_{7,1}(r; s_*(3))$ vanishes on $\{0, 3, 5, 6\}$ and equals $0.868973422873, 2.354493301160, 6.379526184904$ on $r = 1, 2, 4$, whose 7-class average equals $\lambda_7(s_*(3)) = 1.371856129848$ within $2.22 \times 10^{-16}$.

| $q$ | $r_q$ | $[(\mathbb{Z}/q\mathbb{Z})^\times : H_q]$ | $\lambda_q'(1) = \ln(q/4)$ | $s_*(q)$ | $\lambda_q(s_*(q))$ | $1 - H_2(\log_q 2)$ | Window $\{\lambda_q < 1\}$ | Intersects $(1, \infty)$? |
|---:|---:|---:|---:|---:|---:|---:|:---:|:---:|
| **3** | 2 | 1 | $-0.287682$ | **1.43803266** | **0.94650458** | **0.05004447** | **$(1.000, 2.000)$** | **YES** |
| 5 | 4 | 1 | $+0.223144$ | 0.81267959 | 0.97785956 | 0.01391120 | $(0.651, 1.000)$ | NO |
| 7 | 3 | 2 | $+0.559616$ | 0.63533162 | 0.88892049 | 0.06051024 | $(0.374, 1.000)$ | NO |
| 9 | 6 | 1 | $+0.810930$ | 0.54680353 | 0.80165108 | 0.10061867 | $(0.258, 1.000)$ | NO |
| 11 | 10 | 1 | $+1.011601$ | 0.49221008 | 0.72782345 | 0.13248985 | $(0.196, 1.000)$ | NO |
| 13 | 12 | 1 | $+1.178655$ | 0.45450237 | 0.66647065 | 0.15819383 | $(0.157, 1.000)$ | NO |
| 15 | 4 | 2 | $+1.321756$ | 0.42654408 | 0.61516582 | 0.17941448 | $(0.131, 1.000)$ | NO |
| 17 | 8 | 2 | $+1.446919$ | 0.40478384 | 0.57176644 | 0.19731119 | $(0.112, 1.000)$ | NO |
| 19 | 18 | 1 | $+1.558145$ | 0.38723971 | 0.53460979 | 0.21267826 | $(0.098, 1.000)$ | NO |

**Remark (Exact Cramér–MGF Identity `[P]`):** Rewriting $\lambda_q(s)$ in terms of the geometric random variable $A \sim \mathrm{Geom}(1/2)$ ($\mathbb{P}(A = a) = 2^{-a}$, $a \ge 1$) yields
$$\lambda_q(s) \;=\; \sum_{a=1}^\infty 2^{-a} \left(\frac{q}{2^a}\right)^{s-1} \;=\; \mathbb{E}_{A \sim \mathrm{Geom}(1/2)}\!\left[\left(\frac{q}{2^A}\right)^{s-1}\right].$$
Thus $\lambda_q(s)$ is literally the moment generating function $\psi_q(t) = \mathbb{E}[(q/2^A)^t]$ evaluated at $t = s - 1$, explaining why $\lambda_q'(1) = \mathbb{E}[\ln(q/2^A)] = \ln(q/4)$ and why $-\log_q \lambda_q(s_*(q)) = 1 - H_2(\log_q 2)$ is the exact Cramér large-deviation rate function at zero drift.

---

##### 1.2 Theorem 1B — Exact All-Level Perron Eigenvalue, Exact $m$-Step Nilpotent Collapse, and $s$-Tilted $q$-Adic Ruelle Eigenmeasure (`[P][C]`)

For a $q^m$-periodic function $f(x) = v(x \bmod q^m)$, averaging $(\mathcal{L}_{q, d, s} f)(x)$ over the $q$ lifts of $r \pmod{q^m}$ to $\mathbb{Z}/q^{m+1}\mathbb{Z}$ as $x \to \infty$ produces the canonical $q^m \times q^m$ **$q$-adic bulk transfer matrix** $\mathcal{M}_{q, d, s}^{(m)}$:
$$\bigl(\mathcal{M}_{q, d, s}^{(m)}\bigr)_{r, u} \;:=\; \frac{1}{q} \sum_{\substack{a \ge 1 \\ 2^a r \equiv q u + d \pmod{q^m}}} \left(\frac{q}{2^a}\right)^s \qquad (r, u \in \mathbb{Z}/q^m\mathbb{Z}).$$

**Theorem 1B (`[P]`).** *For every odd $q \ge 3$, odd $d$ with $\gcd(d, q) = 1$, every $m \ge 1$, and every $s > 0$:*

1. *(Exact column sums and Perron eigenvalue.)* Every column of $\mathcal{M}_{q, d, s}^{(m)}$ sums identically to $\lambda_q(s)$, i.e., $\mathbf{1}^T \mathcal{M}_{q, d, s}^{(m)} = \lambda_q(s) \mathbf{1}^T$. Consequently, the exact Perron–Frobenius eigenvalue (spectral radius) of $\mathcal{M}_{q, d, s}^{(m)}$ is $\Lambda_m(s) = \lambda_q(s)$ for all $m \ge 1$.
2. *(Exact $m$-step rank-1 absorption and vanishing non-Perron spectrum.)* There is a unique probability vector $\sigma_m^{(q, d, s)}$ on $\mathbb{Z}/q^m\mathbb{Z}$ (supported on units $U_m = (\mathbb{Z}/q^m\mathbb{Z})^\times$, strictly positive on all of $U_m$ when $q = 3$) such that $\mathcal{M}_{q, d, s}^{(m)} \sigma_m^{(q, d, s)} = \lambda_q(s) \sigma_m^{(q, d, s)}$, and
   $$\bigl(\mathcal{M}_{q, d, s}^{(m)}\bigr)^m \;=\; \lambda_q(s)^m \, \sigma_m^{(q, d, s)} \mathbf{1}^T.$$
   Equivalently, setting $N_m := \mathcal{M}_{q, d, s}^{(m)} - \lambda_q(s) \sigma_m^{(q, d, s)} \mathbf{1}^T$, we have $N_m^m = 0$ identically. Hence
   $$\operatorname{Spec}\!\bigl(\mathcal{M}_{q, d, s}^{(m)}\bigr) \;=\; \bigl\{\lambda_q(s)\bigr\} \cup \{0\} \qquad \text{(simple eigenvalue } \lambda_q(s)\text{, all } q^m - 1 \text{ other eigenvalues identically } 0\text{!)}.$$
3. *(Exact projective system & $s$-tilted $q$-adic Gibbs eigenmeasure.)* Under the canonical projection $\pi_m : \mathbb{Z}/q^m\mathbb{Z} \to \mathbb{Z}/q^{m-1}\mathbb{Z}$, $\pi_{m*} \sigma_m^{(q, d, s)} = \sigma_{m-1}^{(q, d, s)}$ identically. The inverse limit defines a unique probability measure $\sigma_\infty^{(q, d, s)}$ on $\mathbb{Z}_q^\times$ — the law of the convergent $q$-adic random series
   $$X_\infty^{(q, d, s)} \;=\; d \sum_{k=0}^\infty q^k \, 2^{-(A_1 + \dots + A_{k+1})} \in \mathbb{Z}_q^\times, \qquad A_j \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1 - 2^{-s}),\quad \mathbb{P}(A_j = a) = (2^s - 1) 2^{-as}.$$
4. *(Exact $d$-conjugacy.)* For any $d$ with $\gcd(d, q) = 1$, the permutation $(\Pi_d v)(r) := v(d^{-1} r \bmod q^m)$ satisfies $\mathcal{M}_{q, d, s}^{(m)} = \Pi_d \mathcal{M}_{q, 1, s}^{(m)} \Pi_d^{-1}$ and $\sigma_m^{(q, d, s)}(dr) = \sigma_m^{(q, 1, s)}(r)$.

*Proof.*
**(1)** For fixed $u \in \mathbb{Z}/q^m\mathbb{Z}$ and each $a \ge 1$, invertibility of $2^a$ mod $q^m$ gives a unique $r \equiv 2^{-a}(qu + d) \pmod{q^m}$. Summing over $r \in \mathbb{Z}/q^m\mathbb{Z}$ yields $\sum_r (\mathcal{M}_{q, d, s}^{(m)})_{r, u} = \frac{1}{q} \sum_{a=1}^\infty (q/2^a)^s = \lambda_q(s)$. Since $\mathcal{M}_{q, d, s}^{(m)} \ge 0$, Collatz–Wielandt gives $\rho(\mathcal{M}_{q, d, s}^{(m)}) = \lambda_q(s)$.

**(2)–(3)** Let $Q_m := \lambda_q(s)^{-1} \mathcal{M}_{q, d, s}^{(m)}$. Then $Q_m$ is the transition matrix (column-stochastic) of the Markov chain $X_{n+1} \equiv 2^{-A_{n+1}} (q X_n + d) \pmod{q^m}$ with $A_j \stackrel{\text{i.i.d.}}{\sim} \mathrm{Geom}(1 - 2^{-s})$. Unrolling $m$ steps gives
$$X_m \;\equiv\; 2^{-(A_1+\dots+A_m)} q^m X_0 + d \sum_{k=0}^{m-1} q^k 2^{-(A_{m-k} + \dots + A_m)} \;\equiv\; d \sum_{k=0}^{m-1} q^k 2^{-(A_{m-k} + \dots + A_m)} \pmod{q^m},$$
which is **completely independent of the initial state $X_0$**. Hence all columns of $Q_m^m$ are identical and equal to the law $\sigma_m^{(q, d, s)}$ of $X_m \bmod q^m$, proving $Q_m^m = \sigma_m^{(q, d, s)} \mathbf{1}^T$. Since $Q_m \sigma_m = \sigma_m$ and $\mathbf{1}^T Q_m = \mathbf{1}^T$, the deflated matrix $N_m = \lambda_q(s)(Q_m - \sigma_m \mathbf{1}^T)$ satisfies $N_m^m = \lambda_q(s)^m (Q_m^m - \sigma_m \mathbf{1}^T) = 0$. Therefore every eigenvalue $\mu$ of $N_m$ satisfies $\mu^m = 0 \implies \mu = 0$, so $\operatorname{Spec}(\mathcal{M}_{q, d, s}^{(m)}) = \{\lambda_q(s), 0\}$. Projective consistency and the representation of $X_\infty^{(q, d, s)}$ follow immediately from reducing the formula for $X_m$ modulo $q^{m-1}$. When $q = 3$, $2$ is a primitive root mod $3^m$, so every entry of the $U_m \times U_m$ block $A_m(s)$ is strictly positive. **(4)** Follows directly from $2^a(dr) \equiv q(du) + d \pmod{q^m} \iff 2^a r \equiv qu + 1 \pmod{q^m}$. $\square$

**Remark (Non-Normal Singular Gap vs. Nilpotent Eigenvalues `[P][C]`):** Although every non-Perron eigenvalue of $\mathcal{M}_{3, 1, s}^{(m)}$ vanishes ($\lambda_2 \equiv 0$), the matrix is strongly non-normal; its $1$-step stationary $L^2(\sigma_m)$ contraction factor $s_2(Q_m) := \|D_m^{-1/2}(Q_m - \sigma_m \mathbf{1}^T) D_m^{1/2}\|_2$ and Dobrushin ergodicity coefficient $\tau_1(Q_m)$ remain strictly positive for $m \ge 2$ and approach $1$ as $m \to \infty$ (Table 2). Meanwhile, the relative $3$-adic density $h_m^{(s)}(r) := 3^m \sigma_m^{(3, 1, s)}(r)$ concentrates at $r \equiv -1 \pmod{3^m}$ with exact growth rate $h_m^{(s)}(-1) \asymp (3(1 - 2^{-s}))^m$ (for $s > \log_2(3/2)$): $1.5^m$ at $s = 1$, $(3 \log_3 2)^m \approx 1.8928^m$ at $s = s_*$, and $2.25^m$ at $s = 2$.

**Exact verification (`[C]`, `front1_bulk_and_3adic.c`):**
- Across all $m = 1, \dots, 8$ ($3^8 = 6,561$) and $s \in \{0.5, 1.0, s_*, 1.5, 2.0, 2.5, 3.0\}$, $\max_s |\Lambda_m(s) - \lambda_3(s)| \le 6.00 \times 10^{-15}$ and $\max_s \|Q_m^m e_1 - Q_m^m e_2\|_\infty \le 1.67 \times 10^{-16}$.
- At $m = 6$ ($3^6 = 729$), $s = s_*$: $\max_r |\sigma_6^{(3,1,s_*)}(r) - \sigma_6^{(3,-1,s_*)}(-r)| = 2.78 \times 10^{-17}$ and $\max_r |\sigma_6^{(3,1,s_*)}(r) - \sigma_6^{(3,5,s_*)}(5r)| = 2.78 \times 10^{-17}$.

| $s$ | $\lambda_3(s)$ | $m$ | $\|U_m\|$ | $\|N_m^m\|_{\max}$ | $L^2(\sigma_m)$ $1$-step $s_2(Q_m)$ | Dobrushin $\tau_1(Q_m)$ | $\min h_m^{(s)}$ | $\max h_m^{(s)}$ ($r=-1$) |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| $1.0$ | $1.00000000$ | 2 | 6 | $0.0 \times 10^0$ | $0.674200$ | $0.714286$ | $0.2857$ | $3.1429$ |
| $1.0$ | $1.00000000$ | 4 | 54 | $2.3 \times 10^{-17}$ | $0.993386$ | $1.000000$ | $0.1449$ | $7.2685$ |
| $1.0$ | $1.00000000$ | 5 | 162 | $4.1 \times 10^{-17}$ | $0.999445$ | $1.000000$ | $0.1080$ | $10.9778$ |
| $s_*$ | $0.94650458$ | 2 | 6 | $2.8 \times 10^{-17}$ | $0.784227$ | $0.849908$ | $0.1056$ | $4.1866$ |
| $s_*$ | $0.94650458$ | 4 | 54 | $4.5 \times 10^{-17}$ | $0.997993$ | $1.000000$ | $0.0279$ | $15.0359$ |
| $s_*$ | $0.94650458$ | 5 | 162 | $7.2 \times 10^{-17}$ | $0.998531$ | $1.000000$ | $0.0145$ | $28.4704$ |
| $2.0$ | $1.00000000$ | 2 | 6 | $1.4 \times 10^{-17}$ | $0.863911$ | $0.934066$ | $0.0264$ | $5.4066$ |
| $2.0$ | $1.00000000$ | 4 | 54 | $1.2 \times 10^{-16}$ | $0.999491$ | $1.000000$ | $0.0027$ | $27.3742$ |
| $2.0$ | $1.00000000$ | 5 | 162 | $2.1 \times 10^{-16}$ | $0.999315$ | $1.000000$ | $0.0008$ | $61.5925$ |

---

#### 2. Front 2: Exact Operator Theory of $\mathcal{L}_{q, d, s}$ on Weighted $\ell^p(\mathbb{O}, x^{-\alpha})$ Spaces

Define the weighted sequence spaces $\ell^p(\mathbb{O}, x^{-\alpha})$ with norms $\|f\|_{\ell^p(x^{-\alpha})} := (\sum_{x \in \mathbb{O}} |f(x)|^p x^{-\alpha})^{1/p}$ for $1 \le p < \infty$, and $\|f\|_{\ell^\infty(x^{-\beta})} := \sup_{x \in \mathbb{O}} |f(x)| x^{-\beta}$ for $p = \infty$.

##### 2.1 Theorem 2A — Master Isometric Reduction, Exact $n$-Step Norms, and Boundedness Phase Diagram (`[P]`)

**Theorem 2A (`[P]`).** *Let $q \ge 3$ be odd, $d > -q$ odd with $\gcd(d, q) = 1$, and $s \in \mathbb{R}$.*

1. *(Exact isometric reduction.)* For $1 \le p < \infty$, the diagonal map $(M_{-\alpha/p} f)(x) := x^{-\alpha/p} f(x)$ is an isometric isomorphism $\ell^p(\mathbb{O}, x^{-\alpha}) \xrightarrow{\sim} \ell^p(\mathbb{O})$ intertwining $\mathcal{L}_{q, d, s}$ with $\mathcal{L}_{q, d, \theta}$ on unweighted $\ell^p(\mathbb{O})$, where $\theta := s - \alpha/p$. Likewise, on $\ell^\infty(\mathbb{O}, x^{-\beta})$, $\mathcal{L}_{q, d, s}$ is isometrically conjugate to $\mathcal{L}_{q, d, \theta}$ on $\ell^\infty(\mathbb{O})$ with $\theta := s - \beta$.
2. *(Exact $n$-step operator norm on every $\ell^p$.)* For every integer $n \ge 1$ and $p' := p/(p-1)$:
   $$\|\mathcal{L}_{q, d, s}^n\|_{\ell^1(x^{-\alpha})} \;=\; \sup_{y \in \mathbb{O}} \left(\frac{U_{q, d}^n(y)}{y}\right)^\theta, \qquad \|\mathcal{L}_{q, d, s}^n\|_{\ell^p(x^{-\alpha})} \;=\; \sup_{x \in \mathbb{O}} \Bigl(\bigl(\mathcal{L}_{q, d,\, \theta p'}^n 1\bigr)(x)\Bigr)^{1/p'} \quad (1 < p \le \infty).$$
3. *(Exact boundedness phase diagram.)*
   - On $\ell^1(\mathbb{O}, x^{-\alpha})$: $\mathcal{L}_{q, d, s}$ is bounded **iff** $\theta = s - \alpha \ge 0$ (i.e., $\alpha \le s$). In particular, the unweighted pushforward $P_{q, d} = \mathcal{L}_{q, d, 0}$ is **unbounded** on $\ell^1(\mathbb{O}, x^{-s})$ for every $s > 0$ (`[R]`), whereas $\mathcal{L}_{q, d, s}$ on $\ell^1(\mathbb{O}, x^{-s})$ has $\theta = 0$ and exact norm $1$.
   - On $\ell^p(\mathbb{O}, x^{-\alpha})$ ($1 < p < \infty$): $\mathcal{L}_{q, d, s}$ is bounded **iff** $\theta = s - \alpha/p > 0$ (i.e., $\alpha < p s$). In particular, on the symmetric Hilbert space $\ell^2(\mathbb{O}, x^{-s})$ ($\alpha = s, \theta = s/2, \theta p' = s$), $\mathcal{L}_{q, d, s}$ is bounded **iff** $s > 0$, with exact norm $\sup_{x \in \mathbb{O}} \sqrt{(\mathcal{L}_{q, d, s} 1)(x)}$ (unitarily equivalent to $(T_{q, d, s} g)(x) = \sum_{U_{q,d}(y)=x} (x/y)^{s/2} g(y)$ on $\ell^2(\mathbb{O})$).
   - On $\ell^\infty(\mathbb{O}, x^{-\beta})$: $\mathcal{L}_{q, d, s}$ is bounded **iff** $\theta = s - \beta > 0$ (i.e., $\beta < s$).
4. *(Exact $\ell^1$ spectral radius.)* For every $\theta = s - \alpha \ge 0$,
   $$r\bigl(\mathcal{L}_{q, d, s};\, \ell^1(\mathbb{O}, x^{-\alpha})\bigr) \;=\; \left(\frac{q}{2}\right)^{s - \alpha}.$$

*Proof.*
**(1)** $(M_{-\alpha/p} \mathcal{L}_{q, d, s} M_{\alpha/p} g)(x) = x^{-\alpha/p} \sum_{U(y)=x} (x/y)^s y^{\alpha/p} g(y) = \sum_{U(y)=x} (x/y)^{s - \alpha/p} g(y) = (\mathcal{L}_{q, d, \theta} g)(x)$.

**(2)** For $p = 1$, each column $y \in \mathbb{O}$ of $\mathcal{L}_{q, d, \theta}^n$ has a single nonzero entry at $x = U_{q, d}^n(y)$ with value $(U_{q, d}^n(y)/y)^\theta$, giving the $\ell^1$ norm. For $p = \infty$, the $\ell^\infty$ norm is the supremum of absolute row sums $\sup_x (\mathcal{L}_{q, d, \theta}^n 1)(x)$. For $1 < p < \infty$, the $n$-step preimage fibers $U_{q, d}^{-n}(x)$ form a **pairwise disjoint partition** of $\mathbb{O}$. Applying Hölder's inequality on each fiber:
$$\|\mathcal{L}_{q, d, \theta}^n g\|_{\ell^p}^p = \sum_{x \in \mathbb{O}} \left|\sum_{y \in U^{-n}(x)} \left(\frac{x}{y}\right)^\theta g(y)\right|^p \le \sum_{x \in \mathbb{O}} \left(\sum_{y \in U^{-n}(x)} \left(\frac{x}{y}\right)^{\theta p'}\right)^{p/p'} \sum_{y \in U^{-n}(x)} |g(y)|^p \le \sup_{x \in \mathbb{O}} \bigl(\mathcal{L}_{q, d, \theta p'}^n 1(x)\bigr)^{p - 1} \|g\|_{\ell^p}^p.$$
Sharpness follows by testing $g$ supported on finite subsets of a single fiber $U^{-n}(x)$ with $g(y) = (x/y)^{\theta(p'-1)}$.

**(3)** For $p = 1$, along $y_k = (2^{k r_q + a_0} - d)/q \to \infty$ we have $U_{q, d}(y_k) = 1$, so $U_{q, d}(y_k)/y_k \to 0^+$; hence $\sup_y (U(y)/y)^\theta < \infty$ iff $\theta \ge 0$ (since $U_{q, d}(y)/y \le (q + |d|)/2 < \infty$). For $1 < p \le \infty$, the fiber sum $\sum_{a \equiv a_0 (r_q)} (q/2^a)^{\theta p'}$ converges iff $\theta p' > 0 \iff \theta > 0$, and when $\theta > 0$ Theorem 1A gives uniform boundedness across $x \in \mathbb{O}$.

**(4)** *Lower bound:* Let $u_n \in \{1, 3, \dots, 2^{n+1}-1\}$ solve $(q-2) u_n \equiv -d \pmod{2^{n+1}}$ (automatic oddness since $q-2, d$ are odd). Setting $y_n(m) := 2^{n+1} m + u_n$, induction shows $v_2(q y_k + d) = 1$ for $0 \le k < n$, so $U_{q, d}^n(y_n(m))/y_n(m) \to (q/2)^n$ as $m \to \infty$. Hence $\|\mathcal{L}_{q, d, \theta}^n\|_{\ell^1} \ge (q/2)^{n\theta}$ and $r \ge (q/2)^\theta$. *Upper bound:* Fix $\varepsilon > 0$ and choose $M$ so $\frac{q}{2} + \frac{|d|}{2M} \le \frac{q}{2} + \varepsilon$. For any orbit $y_0 \to y_1 \to \dots \to y_n$, any closed sub-loop $y_i = y_j$ has telescoping product $\prod_{k=i}^{j-1} (y_{k+1}/y_k) = 1$. Excising all loops leaves a simple path visiting $\{1, \dots, M\}$ at most $M$ times (each with step ratio $\le B_{q, d} := \sup_y U(y)/y$), while every other step has ratio $\le \frac{q}{2} + \varepsilon$. Thus $y_n/y_0 \le B_{q, d}^M (\frac{q}{2} + \varepsilon)^n$, giving $\limsup_n \|\mathcal{L}_{q, d, \theta}^n\|_{\ell^1}^{1/n} \le (\frac{q}{2} + \varepsilon)^\theta$. Letting $\varepsilon \to 0^+$ yields $r = (q/2)^\theta$. $\square$

---

##### 2.2 Theorem 2B — Exact Duality Between $F_n(r; \theta)$ and $\sigma_n^{(3, 1, \theta)}$, and the $\theta_c = \log_2(3/2)$ Phase Transition (`[P][C][H]`)

Let $F_n(r; \theta) := \lim_{k \to \infty} (\mathcal{L}_{3, 1, \theta}^n 1)(r + k \cdot 3^n)$ for $r \in \mathbb{Z}/3^n\mathbb{Z}$, and define the submultiplicative bulk supremum $M_n(\theta) := \max_{r \bmod 3^n} F_n(r; \theta)$ and bulk $\ell^\infty$ spectral radius $\rho_\infty(\theta) := \lim_{n \to \infty} M_n(\theta)^{1/n}$.

**Theorem 2B (`[P]`).** *For every odd $q \ge 3$, odd $d$ with $\gcd(d, q) = 1$, every $\theta > 0$, every $n \ge 1$, and every $r \in \mathbb{Z}/q^n\mathbb{Z}$:*
1. *(Exact bulk-eigenmeasure duality.)*
   $$F_n(r; \theta) \;=\; q^n \lambda_q(\theta)^n \, \sigma_n^{(q, d, \theta)}(r) \;=\; \lambda_q(\theta)^n \, h_n^{(q, d, \theta)}(r), \qquad \frac{1}{q^n} \sum_{r \in \mathbb{Z}/q^n\mathbb{Z}} F_n(r; \theta) \;=\; \lambda_q(\theta)^n.$$
2. *(Two-mode lower bound and critical crossover.)* For $q = 3$,
   $$\rho_\infty(\theta) \;\ge\; \max\!\left\{\left(\frac{3}{2}\right)^\theta,\; \lambda_3(\theta)\right\} \qquad (\forall \theta > 0),$$
   with exact mode crossing at $\theta_c := \log_2(3/2) \approx 0.5849625007$. Consequently, on $\ell^2(\mathbb{O}, x^{-s})$ ($\theta p' = s$), $r(\mathcal{L}_{3, 1, s}; \ell^2(x^{-s})) \ge \sqrt{\rho_\infty(s)} \ge \max\{(3/2)^{s/2}, \sqrt{\lambda_3(s)}\} > 1$ for every $s > 0$.

*Proof.*
**(1)** By Theorem 1B(3), $\sigma_n^{(q, d, \theta)}(r) = (2^\theta - 1)^n \sum_{X_n(a_1, \dots, a_n) \equiv r (q^n)} 2^{-(a_1 + \dots + a_n)\theta}$. Multiplying by $q^n \lambda_q(\theta)^n = q^{n\theta}/(2^\theta - 1)^n$ cancels $(2^\theta - 1)^n$ and recovers the exact sum $\sum (q^n / 2^{a_1 + \dots + a_n})^\theta = F_n(r; \theta)$. Averaging over $r \bmod q^n$ gives $\lambda_q(\theta)^n$. **(2)** Both $\max_r \sigma_n(r) \ge 3^{-n}$ (pigeonhole) and $\sigma_n(-d) \ge \mathbb{P}_\theta(A_1 = \dots = A_n = 1) = (1 - 2^{-\theta})^n$ give $M_n(\theta) \ge \lambda_3(\theta)^n$ and $M_n(\theta) \ge 3^n \lambda_3(\theta)^n (1 - 2^{-\theta})^n = (3/2)^{n\theta}$. Solving $(3/2)^\theta = \lambda_3(\theta)$ gives $3(1 - 2^{-\theta}) = 1 \iff \theta = \log_2(3/2)$. $\square$

**Exact verification (`[C]`, `front2_norms_and_rho_inf.c`) & Phase-Transition Conjecture (`[H]`):** Table 3 juxtaposes the exact $1$-step norms (top) and the $n = 10$ bulk-average vs. bulk-supremum dichotomy (bottom). At $s = s_*$, $\operatorname{avg}(F_{10}) = \lambda_3(s_*)^{10} = 0.5771$ decays exponentially while $F_{10}(-1) = 399.24$ explodes as $1.17285 \times (3/2)^{10 s_*}$. At the critical crossover $\theta_c = \log_2(3/2)$, $M_n(\theta_c) / \lambda_3(\theta_c)^n$ grows linearly ($\approx 0.370\, n$ for $n = 6 \dots 11$), and for $\theta < \theta_c$ the maximizer detaches from $r = -1$ to $r \equiv -1/4 \pmod{3^n}$ with $M_n(\theta)/\lambda_3(\theta)^n$ converging to a finite constant ($\approx 2.22$ at $\theta = 0.35$). This supports the sharp conjecture `[H]` that $\rho_\infty(\theta) = \max\{(3/2)^\theta, \lambda_3(\theta)\}$ identically for all $\theta > 0$.

| $s$ | $\|\mathcal{L}_{3,1,s}\|_{\ell^1(\mathbb{O})}$ | $\|\mathcal{L}_{3,1,s}\|_{\ell^\infty(\mathbb{O})}$ | $\|\mathcal{L}_{3,-1,s}\|_{\ell^\infty(\mathbb{O})}$ | $\|\mathcal{L}_{3,1,s}\|_{\ell^2(x^{-s})}$ | $\lambda_3(s)$ |
|:---|---:|---:|---:|---:|---:|
| $0.5$ | $1.29099445$ | $2.52463873$ | $2.44948974$ | $1.58891118$ | $1.39384685$ |
| $1.0$ | $1.66666667$ | $2.17691079$ | $2.00000000$ | $1.47543580$ | $1.00000000$ |
| $s_*$ | $2.08461447$ | $2.37648599$ | $2.07404531$ | $1.54158555$ | $0.94650458$ |
| $1.5$ | $2.15165741$ | $2.42327134$ | $2.09956264$ | $1.55668601$ | $0.94729004$ |
| $2.0$ | $2.77777778$ | $2.93519442$ | $2.40000000$ | $1.71324091$ | $1.00000000$ |

| $\theta$ | $(3/2)^\theta$ | $\lambda_3(\theta)$ | $\operatorname{avg}(F_{10})$ ($|\text{rel err}|$) | $M_{10}(\theta)$ | $M_{10}(\theta)^{1/10}$ | $\arg\max_r F_{10}(r)$ | Dominant Mode |
|:---|---:|---:|---:|---:|---:|:---:|:---|
| $0.350000$ | $1.152476$ | $1.783335$ | $3.2533 \times 10^2$ ($8.7 \times 10^{-15}$) | $7.2069 \times 10^2$ | $1.930967$ | $14762 \equiv -1/4$ | Bulk $\lambda_3(\theta)$ |
| $\log_2(3/2)$ | $1.267672$ | $1.267672$ | $1.0717 \times 10^1$ ($5.8 \times 10^{-15}$) | $5.7167 \times 10^1$ | $1.498700$ | $51668$ (detached) | Critical ($M_n \sim 0.37 n \lambda_3^n$) |
| $s_*/2$ | $1.338482$ | $1.136748$ | $3.6028 \times 10^0$ ($1.9 \times 10^{-15}$) | $4.5110 \times 10^1$ | $1.463618$ | $59048 \equiv -1$ | Spike $(3/2)^\theta$ |
| $1.000000$ | $1.500000$ | $1.000000$ | $1.0000 \times 10^0$ ($9.4 \times 10^{-15}$) | $8.4177 \times 10^1$ | $1.557827$ | $59048 \equiv -1$ | Spike $(3/2)^\theta$ |
| $s_*$ | $1.791534$ | $0.946505$ | $5.7707 \times 10^{-1}$ ($1.9 \times 10^{-16}$) | $3.9924 \times 10^2$ | $1.820219$ | $59048 \equiv -1$ | Spike $(3/2)^\theta$ |
| $2.000000$ | $2.250000$ | $1.000000$ | $1.0000 \times 10^0$ ($1.6 \times 10^{-15}$) | $3.5517 \times 10^3$ | $2.264875$ | $59048 \equiv -1$ | Spike $(3/2)^\theta$ |

---

#### 3. Front 3: Exact Cycle & Divergence Eigenspaces and Finite-Truncation Spectral Audit

##### 3.1 Theorem 3A — Complete Classification of $\lambda = 1$ Eigenspaces (`[P]`)

**Theorem 3A (`[P]`).** *Let $q \ge 3$ be odd, $d > -q$ odd with $\gcd(d, q) = 1$, and $s \in \mathbb{R}$. For each cycle $C$ of $U_{q, d}$, define $f_C(x) := x^s \mathbf{1}_{x \in C}$.*

1. *(Exact cycle count in the summable regime.)* If either $p = 1$ with $\alpha \le s$ (i.e. $\theta \ge 0$), or $1 < p < \infty$ with $p s - \alpha > p - 1$ (in particular, $\ell^2(\mathbb{O}, x^{-s})$ for every $s > 1$), then
   $$\ker(\mathcal{L}_{q, d, s} - I) \cap \ell^p(\mathbb{O}, x^{-\alpha}) \;=\; \operatorname{span}_{\mathbb{C}}\bigl\{f_C : C \text{ is a cycle of } U_{q, d}\bigr\},$$
   so $\dim \ker(\mathcal{L}_{q, d, s} - I) = \#\{\text{cycles of } U_{q, d}\}$ exactly.
2. *(Exact Hilbert-space adjoint & full Collatz equivalence on $\ell^2(\mathbb{O}, x^{-s})$ for $s > 1$.)* On $\ell^2(\mathbb{O}, x^{-s})$ with $s > 1$, the Hilbert-space adjoint of $\mathcal{L}_{q, d, s}$ is the bounded unweighted Koopman composition operator $(\mathcal{L}_{q, d, s}^\dagger g)(y) = g(U_{q, d}(y))$, and
   $$\ker(\mathcal{L}_{q, d, s}^\dagger - I) \;=\; \overline{\operatorname{span}}\bigl\{\mathbf{1}_{\mathcal{B}} : \mathcal{B} \text{ is a weakly connected component of } (\mathbb{O}, U_{q, d})\bigr\},$$
   with dimension equal to $\#\{\text{cycles}\} + \#\{\text{divergent components}\}$. In particular, for every $s \in (1, 2)$, the Collatz Conjecture for $U_{3, 1}$ is equivalent to
   $$\dim \ker(\mathcal{L}_{3, 1, s} - I) \;=\; \dim \ker(\mathcal{L}_{3, 1, s}^\dagger - I) \;=\; 1 \qquad \text{on } \ell^2(\mathbb{O}, x^{-s}).$$
3. *(Signed transient collapse for $\theta < 0$ `[R]`.)* Whenever $1 \le p < \infty$ and $\theta = s - \alpha/p < 0$ (i.e. $\alpha > p s$), $\ker(\mathcal{L}_{3, 1, s} - I) \cap \ell^p(\mathbb{O}, x^{-\alpha})$ is **infinite-dimensional** even if Collatz holds, containing signed transient eigenfunctions supported on disjoint pairs of exponentially growing backward rays merging at $1$.
4. *(Positive-cone Collatz equivalence for $\beta = \alpha - s > 1$.)* Let $\ker_+(\mathcal{L}_{q, d, s} - I) := \{f \in \ell^1(\mathbb{O}, x^{-(s+\beta)}) : f \ge 0,\; \mathcal{L}_{q, d, s} f = f\}$ for any fixed $\beta > 1$. Every $f \in \ker_+$ vanishes identically on $\bigcup_C (\mathcal{B}_C \setminus C)$, and $\ker_+$ contains a non-cyclic element **iff** $U_{q, d}$ admits a divergent orbit.

*Proof.*
**(1)** Setting $\mu(x) := x^{-s} f(x)$, the equation $\mathcal{L}_{q, d, s} f = f$ is equivalent pointwise to $P_{q, d} \mu = \mu$, i.e. $\mu(x) = \sum_{U(y)=x} \mu(y)$. Under either hypothesis ($p = 1, \alpha \le s$, or $1 < p < \infty, p\theta > p - 1$ via Hölder's inequality since $\sum_{x \in \mathbb{O}} x^{-p\theta/(p-1)} < \infty$), we have $\mu \in \ell^1(\mathbb{O})$. Let $T := \mathbb{O} \setminus \bigcup C$ be the set of non-periodic points. Since $U^{-1}(T) \subseteq T$, iterating $P_{q, d} \mu = \mu$ on $T$ gives $\mu(x) = \sum_{y \in U^{-n}(x)} \mu(y)$ for all $x \in T$ and $n \ge 0$. Because $x \in T$ is non-periodic, the backward sets $\{U^{-n}(x)\}_{n \ge 0}$ are pairwise disjoint, so for every $N \ge 1$,
$$N |\mu(x)| \;\le\; \sum_{n=0}^{N-1} \sum_{y \in U^{-n}(x)} |\mu(y)| \;\le\; \|\mu\|_{\ell^1(\mathbb{O})} \;<\; \infty.$$
Dividing by $N \to \infty$ forces $\mu(x) = 0$ for all $x \in T$. On each cycle $C$, $\mu(x_{j+1}) = \mu(x_j)$ forces $\mu$ to be constant on $C$, so $f = \sum_C c_C f_C$.

**(2)** For $f, g \in \ell^2(\mathbb{O}, x^{-s})$, $\langle \mathcal{L}_{q, d, s} f, g \rangle_{x^{-s}} = \sum_x \sum_{U(y)=x} (x/y)^s f(y) \overline{g(x)} x^{-s} = \sum_y f(y) \overline{g(U(y))} y^{-s} = \langle f, g \circ U \rangle_{x^{-s}}$. Hence $g \in \ker(\mathcal{L}^\dagger - I) \iff g(U(y)) = g(y)$ for all $y \in \mathbb{O}$, i.e., $g$ is constant on every weakly connected component $\mathcal{B}$. Since $s > 1$, $\sum_{x \in \mathcal{B}} x^{-s} \le \sum_{x \in \mathbb{O}} x^{-s} < \infty$, so $\mathbf{1}_{\mathcal{B}} \in \ell^2(\mathbb{O}, x^{-s})$ for every component $\mathcal{B}$, and the indicators $\{\mathbf{1}_{\mathcal{B}}\}$ form an orthogonal basis of $\ker(\mathcal{L}^\dagger - I)$.

**(3)** For $3x + 1$, start at $y_0 = 5$ and $z_0 = 85$ (both mapping to $1$ with disjoint backward trees). Inductively, for any odd $w$ with $3 \nmid w$, at least one of $a \in \{2, 4\}$ (if $w \equiv 1 \bmod 3$) or $a \in \{3, 5\}$ (if $w \equiv 2 \bmod 3$) yields $w' = (2^a w - 1)/3$ with $3 \nmid w'$ and $w' \ge \frac{19}{15} w$. This generates disjoint exponentially growing backward rays $\{y_k\}_{k \ge 0}, \{z_k\}_{k \ge 0}$ with $y_k, z_k \ge 5 (19/15)^k$. Setting $\mu := \mathbf{1}_{\{y_k\}} - \mathbf{1}_{\{z_k\}}$ gives $P_{3, 1} \mu = \mu$ everywhere (with $+1 - 1 = 0$ cancellation at $x = 1$), and $f(x) = x^s \mu(x)$ satisfies $\|f\|_{\ell^p(x^{-\alpha})}^p = \sum_k (y_k^{-p|\theta|} + z_k^{-p|\theta|}) < \infty$ for every $\theta < 0$. Varying the branch choices produces infinitely many linearly independent eigenfunctions.

**(4)** If $\mu \ge 0$ satisfies $P_{q, d} \mu = \mu$, summing over any cycle $C$ yields $\sum_{x \in C} \mu(x) = \sum_{x \in C} \mu(x) + \sum_{y \notin C, U(y) \in C} \mu(y)$, forcing $\mu = 0$ on all non-cyclic preimages of $C$, and by induction on all of $\mathcal{B}_C \setminus C$. Conversely, if $R = \{x_0 \to x_1 \to \dots\}$ is a divergent orbit, then $x_1 \in d H_q$ has an exponentially growing backward ray $x_1 \leftarrow y_1 \leftarrow y_2 \leftarrow \dots$, which is automatically disjoint from $\{x_1, x_2, \dots\}$ (else $x_1$ would be periodic). On the bi-infinite injective orbit $\widetilde{R} = \{\dots, y_2, y_1, x_1, x_2, \dots\}$, $f_{\widetilde{R}}(x) = x^s \mathbf{1}_{x \in \widetilde{R}}$ satisfies $\mathcal{L}_{q, d, s} f_{\widetilde{R}} = f_{\widetilde{R}}$, $f_{\widetilde{R}} \ge 0$, and $\|f_{\widetilde{R}}\|_{\ell^1(x^{-(s+\beta)})} = \sum_{x \in \widetilde{R}} x^{-\beta} \le \sum_{x \in \mathbb{O}} x^{-\beta} < \infty$ unconditionally for every $\beta > 1$. $\square$

---

##### 3.2 Exact Finite-Truncation Spectral Census & Resolvent Audit (`[P][C]`)

**Proposition 3B (`[P]`).** *On any finite truncation $V_N := \{1, 3, \dots, 2N-1\}$, every column of the truncated matrix $\mathcal{L}_{q, d, s}^{(N)}$ has at most one nonzero entry. Consequently, each cycle $C \subseteq V_N$ of length $L$ contributes the exact $L$-th roots of unity $\{e^{2\pi i k/L}\}_{k=0}^{L-1}$ (because $\prod_{j=0}^{L-1} (x_{j+1}/x_j)^s = 1$), with exact multiplicity $1$ at $\lambda = 1$ per cycle; all other eigenvalues are identically $0$, and the restriction $\mathcal{L}_W := \mathcal{L}_{q, d, s}^{(N)}|_{W_N}$ to the non-cyclic complement $W_N := V_N \setminus \bigcup C$ is strictly nilpotent with exact resolvent $(I - \mathcal{L}_W)^{-1}_{x, y} = (x/y)^s$ whenever $x$ lies on the $W_N$-forward orbit of $y$ (and $0$ otherwise).*

**Exact verification (`[C]`, `front3_truncation_spectrum.c`):** Table 4 records the exact cycle counts, unit-circle eigenvalues, nilpotency depths, and resolvent norms $\|(I - \mathcal{L}_W)^{-1}\|$ on $W_N$ at $s = s_*$ for $N \in \{100, 500, 1000, 2000\}$. Every known cycle up to $X \le 3999$ is recovered (`3x+1`: 1 cycle $[1]$; `3x-1`: 3 cycles $[1], [5,7], [17,\dots,91]$; `3x+5`: 6 cycles of lengths $1, 1, 3, 3, 17, 17$; `5x+1`: 3 cycles of lengths $2, 3, 3$), with cycle eigenfunction residual $\le 2.1 \times 10^{-16}$. Notice that on $W_N$, the resolvent norms grow superlinearly with $N$ on `3x+1` (driven by the excursion of $y = 27$ peaking at $3077$ inside $V_{2000}$) and even faster on `5x+1` (driven by the unbounded-looking orbit of $y = 7$), reflecting the lack of a uniform resolvent bound as $N \to \infty$ (explained rigorously by Front 4). Our explicit signed transient eigenfunction $\mu = \mathbf{1}_{\{y_k\}} - \mathbf{1}_{\{z_k\}}$ for $3x + 1$ (`front3_truncation_spectrum.c`) also passes exact integer backward-step verification (`k < 18`: `PASS`) with finite partial $\ell^1(x^{-\beta})$ norms across $\beta \in \{0.1, 0.25, 0.5, 1.0, 2.0\}$.

| Map | $N$ ($X \le 2N-1$) | $\#\{\lambda = 1\}$ (cycles) | Unit-circle eigs | $W_N$ depth | $\|(I-\mathcal{L}_W)^{-1}\|_{\ell^1(\mathbb{O})}$ (argmax $y$) | $\|(I-\mathcal{L}_W)^{-1}\|_{\ell^\infty(\mathbb{O})}$ (argmax $x$) | $\|(I-\mathcal{L}_W)^{-1}\|_{\ell^2(x^{-s_*})}$ |
|:---|---:|---:|---:|---:|---:|---:|---:|
| `3x + 1` | 100 (199) | **1** | 1 | 15 | $74.478$ ($y=27$) | $67.717$ ($x=155$) | $18.846$ |
| `3x + 1` | 500 (999) | **1** | 1 | 33 | $700.607$ ($y=27$) | $949.045$ ($x=719$) | $74.338$ |
| `3x + 1` | 1000 (1999) | **1** | 1 | 42 | $1261.917$ ($y=27$) | $3323.027$ ($x=1619$) | $104.868$ |
| `3x + 1` | 2000 (3999) | **1** | 1 | 61 | $3940.878$ ($y=27$) | $9124.628$ ($x=3077$) | $195.615$ |
| `3x - 1` | 100 (199) | **3** | 10 | 9 | $21.416$ ($y=33$) | $26.189$ ($x=163$) | $7.131$ |
| `3x - 1` | 2000 (3999) | **3** | 10 | 34 | $160.363$ ($y=153$) | $406.674$ ($x=2917$) | $30.292$ |
| `3x + 5` | 100 (199) | **4** | 8 | 12 | $60.905$ ($y=27$) | $39.016$ ($x=181$) | $11.869$ |
| `3x + 5` | 2000 (3999) | **6** | 42 | 36 | $700.607$ ($y=135$) | $923.485$ ($x=3595$) | $73.291$ |
| `5x + 1` | 100 (199) | **3** | 8 | 10 | $154.007$ ($y=7$) | $305.556$ ($x=183$) | $20.648$ |
| `5x + 1` | 2000 (3999) | **3** | 8 | 24 | $10842.311$ ($y=7$) | $22536.600$ ($x=3583$) | $176.206$ |

---

#### 4. Front 4: Brutal Barrier Audit — Why the $(1, 2)$ Contractive Well Does Not Immediately Prove Collatz

##### 4.1 Theorem 4A — Full Essential Spectrum Disk Theorem (`[P][R]`)

Why does the bulk contraction $\lambda_3(s) < 1$ on $(1, 2)$ fail to produce a spectral gap around $\lambda = 1$ on any weighted $\ell^p(\mathbb{O}, x^{-\alpha})$ space? Because $\mathcal{L}_{q, d, s}$ is **non-compact** and admits explicit pairwise-disjoint singular Weyl sequences generated by $2$-adic periodic valuation orbits.

**Theorem 4A (`[P][R]`).** *Let $q \ge 3$ be odd, $d > -q$ odd with $\gcd(d, q) = 1$, $1 \le p \le \infty$, and let $(s, \alpha)$ lie in the boundedness regime of Theorem 2A ($\theta := s - \alpha/p > 0$ for $1 < p < \infty$, $\theta := s - \beta > 0$ for $p = \infty$, or $\theta := s - \alpha \ge 0$ for $p = 1$). Then:*

1. *(Full closed disk in the essential spectrum for $\theta > 0$.)* Every $\lambda \in \mathbb{C}$ with $|\lambda| \le (q/2)^\theta$ belongs to the essential spectrum $\sigma_{\mathrm{ess}}(\mathcal{L}_{q, d, s}; \ell^p(\mathbb{O}, x^{-\alpha}))$ (in every standard sense: upper semi-Fredholm $\sigma_{e1}$, Wolf/Fredholm $\sigma_{e2}$, Weyl $\sigma_w$, Browder $\sigma_b$):
   $$\overline{\mathbb{D}}\!\left(0,\, (q/2)^\theta\right) \;\subseteq\; \sigma_{\mathrm{ess}}\!\bigl(\mathcal{L}_{q, d, s};\, \ell^p(\mathbb{O}, x^{-\alpha})\bigr), \qquad \rho_{\mathrm{ess}}\!\bigl(\mathcal{L}_{q, d, s};\, \ell^p(\mathbb{O}, x^{-\alpha})\bigr) \;\ge\; \left(\frac{q}{2}\right)^\theta \;>\; 1.$$
2. *(Complete $\ell^1$ spectrum.)* On $\ell^1(\mathbb{O}, x^{-\alpha})$ with $\theta = s - \alpha > 0$, combining with Theorem 2A(4) determines the **entire** spectrum:
   $$\sigma\!\bigl(\mathcal{L}_{q, d, s};\, \ell^1(\mathbb{O}, x^{-\alpha})\bigr) \;=\; \sigma_{\mathrm{ess}}\!\bigl(\mathcal{L}_{q, d, s};\, \ell^1(\mathbb{O}, x^{-\alpha})\bigr) \;=\; \overline{\mathbb{D}}\!\left(0,\, (q/2)^{s - \alpha}\right).$$
3. *(Unit-circle wall at $\theta = 0$.)* At $\theta = 0$ (i.e. $P_{q, d}$ on $\ell^1(\mathbb{O})$, equivalently $\mathcal{L}_{q, d, s}$ on $\ell^1(\mathbb{O}, x^{-s})$), the entire unit circle $\{|\lambda| = 1\}$ lies in $\sigma_{\mathrm{ess}}$, so $\rho_{\mathrm{ess}} = r = 1$.

*In particular, **no** weighted sequence space $\ell^p(\mathbb{O}, x^{-\alpha})$ ($1 \le p \le \infty$) on which $\mathcal{L}_{3, 1, s}$ is bounded ever has $\rho_{\mathrm{ess}} < 1$. At the optimal Hilbert-space point $s = s_*$ on $\ell^2(\mathbb{O}, x^{-s_*})$, the essential spectral radius is at least $(3/2)^{s_*/2} \approx 1.33848186 > 1$, strictly engulfing the unit circle and every cycle eigenvalue $\lambda = 1$.*

*Proof.*
By Theorem 2A(1), we work on unweighted $\ell^p(\mathbb{O})$ with $\mathcal{L}_{q, d, \theta}$. Fix any finite word $w = (a_1, \dots, a_L) \in \mathbb{Z}_{\ge 1}^L$ with sum $A := \sum_{i=1}^L a_i \ge L$, and any $\lambda \in \mathbb{C}$ with $|\lambda| = (q / 2^{A/L})^\theta$. The $L$-step affine map $T_w(y) = (q^L y + c_L)/2^A$ (where $c_L = d \sum_{j=0}^{L-1} q^{L-1-j} 2^{a_1 + \dots + a_j}$ is odd) has a unique $2$-adic fixed point $y_* = c_L / (2^A - q^L) \in \mathbb{Z}_2^\times$; every intermediate cyclic shift $y_{*, i}$ is likewise an odd $2$-adic unit.

For any integer $R \ge 1$ (setting $K := R L$, $B := R A + 1$), let $u_R \in \{1, 3, \dots, 2^B - 1\}$ satisfy $u_R \equiv y_* \pmod{2^B}$. For any $m \ge 1$, set $y_{m, 0} := 2^B m + u_R$. By induction on $0 \le k < K$, $y_{m, k} \equiv y_{*, k \bmod L} \pmod{2^{B - (a_1 + \dots + a_k)}}$ forces $v_2(q y_{m, k} + d) = a_{(k \bmod L) + 1}$ and $y_{m, k+1} = U_{q, d}(y_{m, k})$ exactly, with $y_{m, k} / y_{m, 0} = (q^k / 2^{a_1 + \dots + a_k}) (1 + O_{w, R}(1/m))$. Define the tent envelope $w_k := \min(k, K - k) / \lfloor K/2 \rfloor$ ($0 \le k \le K$, so $w_0 = w_K = 0$ and $|w_k - w_{k-1}| \le 2/K$), and define $g_{m, R}$ supported on $C_{m, R} := \{y_{m, 0}, \dots, y_{m, K}\}$ by
$$g_{m, R}(y_{m, k}) \;:=\; w_k \, \lambda^{-k} \left(\frac{y_{m, k}}{y_{m, 0}}\right)^\theta.$$
Because $w_0 = w_K = 0$, both boundary defects vanish identically: $(\mathcal{L}_{q, d, \theta} g_{m, R} - \lambda g_{m, R})$ vanishes at $y_{m, 0}$ and at $U_{q, d}(y_{m, K})$, while at every interior vertex $y_{m, k}$ ($1 \le k \le K$) the unique preimage in $C_{m, R}$ is $y_{m, k-1}$, giving
$$\bigl((\mathcal{L}_{q, d, \theta} - \lambda I) g_{m, R}\bigr)(y_{m, k}) \;=\; \lambda \, (w_{k-1} - w_k) \, \lambda^{-k} \left(\frac{y_{m, k}}{y_{m, 0}}\right)^\theta.$$
Since $|(y_{m, k}/y_{m, 0})^\theta \lambda^{-k}|$ is bounded above and below by positive constants depending only on $(w, \theta)$ (independent of $R$ for large $m$),
$$\frac{\|(\mathcal{L}_{q, d, \theta} - \lambda I) g_{m, R}\|_{\ell^p}}{\|g_{m, R}\|_{\ell^p}} \;\le\; \frac{C_{p, w, \theta} \, |\lambda|}{K} \;\xrightarrow{R \to \infty}\; 0.$$
Choosing $R_j = j$ and a rapidly growing sequence $m_j$ makes the supports $C_{m_j, j}$ pairwise disjoint, so the normalized vectors $\psi_j := g_{m_j, j} / \|g_{m_j, j}\|_{\ell^p}$ satisfy $\|\psi_j - \psi_{j'}\|_{\ell^p} \ge 1$ for all $j \neq j'$ (no convergent subsequence; weakly null for $1 < p < \infty$) while $\|(\mathcal{L}_{q, d, \theta} - \lambda I) \psi_j\|_{\ell^p} \to 0$. Thus $\lambda \in \sigma_{\mathrm{ess}}(\mathcal{L}_{q, d, \theta}; \ell^p(\mathbb{O}))$. For $\theta > 0$, the radii $\{(q/2^{A/L})^\theta : A/L \in \mathbb{Q}_{\ge 1}\}$ are dense in $(0, (q/2)^\theta]$; closedness of $\sigma_{\mathrm{ess}}$ yields $\overline{\mathbb{D}}(0, (q/2)^\theta) \subseteq \sigma_{\mathrm{ess}}$. For $\theta = 0$, the same argument with $w = (1)$ gives $\{|\lambda| = 1\} \subseteq \sigma_{\mathrm{ess}}$. $\square$

**Exact verification (`[C]`, `front4_weyl_sequences.c`):** Table 5 confirms exact $O(1/N)$ residual decay on $\ell^1, \ell^2, \ell^\infty$ for the climbing family $y_{m, 0} = 2^{N+1} m - d$ (verified in exact 128-bit arithmetic for $N \le 40$) and exact 128-bit periodic-word lifts probing the interior of the essential spectrum disk on $\ell^2(\mathbb{O}, x^{-s_*})$.

| Family / Space | Word $(a_i)$ | $|\lambda|$ | Length $K$ | Exact $v_2$ check | $\ell^1$ residual | $\ell^2$ residual | $\ell^\infty$ residual |
|:---|:---|---:|---:|:---:|---:|---:|---:|
| `3x+1`, $\ell^2(x^{-s_*})$ ($\theta = s_*/2$) | $(1)$ | $1.33848186$ | 40 | PASS | $1.338 \times 10^{-1}$ | $1.158 \times 10^{-1}$ | $6.692 \times 10^{-2}$ |
| `3x+1`, $\ell^2(x^{-s_*})$ ($\theta = s_*/2$) | $(1)$ | $1.33848186$ | 160 | exact | $3.346 \times 10^{-2}$ | $2.898 \times 10^{-2}$ | $1.673 \times 10^{-2}$ |
| `3x+1`, $\ell^\infty(\mathbb{O})$ ($\theta = s_*$) | $(1)$ | $1.79153370$ | 160 | exact | $4.479 \times 10^{-2}$ | $3.879 \times 10^{-2}$ | $2.239 \times 10^{-2}$ |
| `3x+1`, $\ell^1(x^{-s_*})$ ($\theta = 0$) | $(1)$ | $1.00000000$ | 160 | exact | $2.500 \times 10^{-2}$ | $2.165 \times 10^{-2}$ | $1.250 \times 10^{-2}$ |
| `3x-1`, $\ell^2(x^{-s_*})$ ($\theta = s_*/2$) | $(1)$ | $1.33848186$ | 160 | exact | $3.346 \times 10^{-2}$ | $2.898 \times 10^{-2}$ | $1.673 \times 10^{-2}$ |
| `3x+1`, $\ell^2(x^{-s_*})$ (interior lift) | $(1, 2)$ | $1.04325326$ | 36 | PASS | $1.159 \times 10^{-1}$ | $1.004 \times 10^{-1}$ | $6.137 \times 10^{-2}$ |
| `3x+1`, $\ell^2(x^{-s_*})$ (interior lift) | $(2)$ | $0.81314315$ | 28 | PASS | $1.162 \times 10^{-1}$ | $1.005 \times 10^{-1}$ | $5.808 \times 10^{-2}$ |
| `3x+1`, $\ell^2(x^{-s_*})$ (interior lift) | $(3)$ | $0.49399383$ | 18 | PASS | $1.098 \times 10^{-1}$ | $9.478 \times 10^{-2}$ | $5.489 \times 10^{-2}$ |

---

##### 4.2 Two-Wall Obstruction Summary & Four-Pillar Unification (`[P][R][H]`)

Two independent, rigorous obstructions separate the $(1, 2)$ contractive well $\lambda_3(s) < 1$ from a spectral-gap proof of Collatz:

1. **Obstruction I — Non-Compactness & the $2$-Adic Climbing Essential-Spectrum Wall (`[P][R]`):**
   Every weighted sequence space $\ell^p(\mathbb{O}, x^{-\alpha})$ is *local* (diagonal in $x$), so it cannot penalize thin $2$-adic congruence tubes $\{2^{N+1} m - d\}$ of density $2^{-N}$ on which orbits climb at $(3/2)^N$. Consequently, $\rho_{\mathrm{ess}}(\mathcal{L}_{3, 1, s}; \ell^p(x^{-\alpha})) \ge (3/2)^\theta \ge 1$ always, burying $\lambda = 1$ strictly inside the essential spectrum and destroying quasi-compactness.
2. **Obstruction II — Exact $3x + 1 \leftrightarrow 3x - 1 \leftrightarrow 3x + 5$ Bulk Isomorphism (`[P][R]`):**
   By Theorem 1B(4), the entire $3$-adic bulk transfer hierarchy $\{\mathcal{M}_{3, d, s}^{(m)}\}_{m \ge 1}$ — including the exact contractive well $\lambda_3(s) < 1$ on $(1, 2)$ and the exact minimum $\lambda_3(s_*) = 0.94650458$ — is **isomorphically identical** for $3x + 1$ ($1$ cycle), $3x - 1$ ($3$ cycles), and $3x + 5$ ($6$ cycles). Any argument relying solely on the $3$-adic bulk spectrum or $\lambda_3(s) < 1$ is structurally blind to the extra $\lambda = 1$ cycle eigenvalues of $3x - 1$ and $3x + 5$, which arise from archimedean sign and small-$x$ Diophantine cancellations in $(1 - d/(2^a x))^{-s}$.

**Four-Pillar Unification (`[P]`):** Despite these barriers, the master bulk eigenvalue $\lambda_3(s) = \frac{3^{s-1}}{2^s - 1} = \mathbb{E}_{A \sim \mathrm{Geom}(1/2)}[(3/2^A)^{s-1}]$ provides a single exact analytic backbone uniting four distinct strands of Syracuse analysis:
- **$s = 1$ (left endpoint, $\lambda_3(1) = 1$):** Harmonic transfer operator and Tao's $3$-adic Syracuse measure $\sigma_\infty^{(3, 1, 1)}$;
- **$s = s_* = \log_2(\ln 3 / \ln(3/2)) \approx 1.438033$ (unique minimum, $\lambda_3(s_*) = 3^{-(1 - H_2(\log_3 2))}$):** Exact Cramér large-deviation rate and Collatz binary-entropy margin $1 - H_2(\log_3 2) \approx 0.05004447$;
- **$s = 2$ (right endpoint, $\lambda_3(2) = 1$):** Exact $L^2$ multifractal integrability phase transition of $\sigma_\infty^{(3, 1, 1)}$ and critical weighted-current threshold $b = 2$;
- **$\theta_c = \log_2(3/2) \approx 0.584963$ (internal crossover, $(3/2)^{\theta_c} = \lambda_3(\theta_c)$):** Exact transition between bulk-dominated ($L^\infty$-bounded) and $(-1)$-spike-dominated $3$-adic Ruelle densities.

**Exact Surviving Spectral Frontier (`[H]`):** To convert the $(1, 2)$ contractive well $\lambda_3(s) < 1$ into an actual quasi-compactness / Lasota–Yorke theorem ($\rho_{\mathrm{ess}} < 1$), one must replace diagonal weighted $\ell^p(\mathbb{O}, x^{-\alpha})$ spaces by an **anisotropic / non-local Banach space $\mathcal{B}$** (analogous to Gouëzel–Liverani and Baladi–Tsujii spaces for hyperbolic dynamics) that simultaneously:
1. **Measures $2$-adic smoothness / regularity** (penalizing indicators of thin $2$-adic congruence classes $2^{N+1} \mathbb{Z} - d$ by a factor $\gamma^{-N}$ with $\gamma > (3/2)^\theta$, thereby collapsing the Weyl-sequence essential spectrum below $1$), **and**
2. **Retains archimedean finite-$x$ Diophantine sensitivity** to $d = +1$ vs. $d = -1, +5$ (preserving the finite-rank archimedean perturbation $(\mathcal{L}_{3, d, s} - \mathcal{L}_{3, d, s}^{\mathrm{bulk}})$ that separates $1$ cycle on $3x + 1$ from $3$ cycles on $3x - 1$ and $6$ cycles on $3x + 5$).

---

#### 5. Reproducibility Manifest (`[C]`)

All computations are self-contained in four C11 programs compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and orchestrated by `replay.sh` under `ulimit -v 240000` (240 MB) and `timeout 12s`:
- `front1_bulk_and_3adic.c` (`0.139s`): $q$-table ($q = 3 \dots 19$), $q = 7$ residue symbol, exact all-level $\mathcal{M}_{3, 1, s}^{(m)}$ Perron eigenvalue & $m$-step collapse ($m = 1 \dots 8$), exact nilpotency $\|N_m^m\|_{\max} \le 2.1 \times 10^{-16}$ ($m = 1 \dots 5$), $L^2(\sigma_m)$ singular gap, Dobrushin $\tau_1$, and $3x+1 \leftrightarrow 3x-1 \leftrightarrow 3x+5$ isomorphism ($m = 6$).
- `front2_norms_and_rho_inf.c` (`0.085s`): Exact 1-step operator norms on $\ell^1, \ell^2(x^{-s}), \ell^\infty$ and exact $n = 1 \dots 10$ bulk average vs. supremum phase transition across $\theta \in \{0.35, \log_2(3/2), s_*/2, 1.0, s_*, 2.0\}$.
- `front3_truncation_spectrum.c` (`0.042s`): Exact cycle enumeration, unit-circle spectrum, $W_N$ nilpotency depth, and $\ell^1 / \ell^\infty / \ell^2(x^{-s_*})$ resolvent norms for `3x+1`, `3x-1`, `3x+5`, `5x+1` ($N = 100 \dots 2000$), plus exact verification of the signed transient eigenfunction for $\theta < 0$.
- `front4_weyl_sequences.c` (`0.004s`): Exact tent-envelope Weyl sequence residual decay ($N = 10 \dots 160$) on $\ell^1, \ell^2, \ell^\infty$ and exact 128-bit periodic $2$-adic lifts probing the interior of $\overline{\mathbb{D}}(0, (3/2)^\theta)$.
- **Total end-to-end replay time (including compilation):** `0.980s` (`0` errors, `0` warnings).

---

## Part II — Universal $2$-Adic Bernoulli Synchronization, Four-Tier Mod-$2^M$ Classification, $U_8$/$W_{16}$ Phase Separation, & the 5-Axiom Rigidity Matrix (`Test 609`)

### Complete Classification of $2$-Adically Bernoulli Mod-$2^M$ Collatz Perturbations, Exact 1-Step vs. All-Step Phase Separation, and the 5-Axiom Rigidity Matrix for `3x + 1`

> **Epistemic Tags:** `[P]` Proved theorem (complete self-contained proof); `[C]` Exact verified computation (reproducible C11/Python suite); `[R]` Certified countermodel or structural barrier; `[H]` Open frontier / conjecture.

---

#### Executive Summary

Classical `3x + 1` (in shortcut form, $T(x) = x/2$ for even $x$ and $T(x) = (3x + 1)/2$ for odd $x$) simultaneously obeys five celebrated structural axioms:
- **(A1)** **$2$-Adic Lipschitz Continuity:** $T$ is locally affine with mod-$2^M$ periodic odd offset $d(x \bmod 2^M)$.
- **(A2)** **Exact 1-Step $\mathrm{Geom}(1/2)$ Valuation Law:** On $\mathbb{Z}_2^\times$, $\Pr(v_2(3x + d(x)) = a) = 2^{-a}$ for all $a \ge 1$ (mean valuation $2 > \log_2 3$, strictly subcritical 1-step drift).
- **(A3)** **Exact All-Step Lagarias–Bernstein Shift Conjugacy:** The parity-vector map $\Phi_T : \mathbb{Z}_2 \to \{0,1\}^{\mathbb{N}}$ conjugates $T$ to the full one-sided $(1/2, 1/2)$ Bernoulli shift $\sigma$ (equivalently, Syracuse valuations are i.i.d. $\mathrm{Geom}(1/2)^{\otimes \infty}$).
- **(A4)** **$3$-Adic Tao Equidistribution & Almost-Boundedness:** The $3$-adic Syracuse measure exhibits Fourier decay / absolute continuity ($\sigma_\infty^{(3)} \ll m_3$) and almost all orbits attain almost bounded values.
- **(A5)** **Global Constant Unit Offset ($d(x) \equiv 1$):** Zero modular variation **(A5a)** and unit normalization $d_0 = 1$ **(A5b)**.

This investigation resolves the exact algebraic, measure-theoretic, topological, and dynamical landscape of ALL mod-$2^M$ periodic Collatz perturbations $T_{\vec{d}}$, and establishes the complete **5-Axiom Rigidity Separation Matrix** separating Half 1 (**No Divergence**) and Half 2 (**No Nontrivial Cycles**):

1. **Universal $2$-Adic Bernoulli Synchronization Theorem (`Theorem 1A` `[P]`):** For ANY modulus $M \ge 1$ and odd tuple $\vec{d} = (d_r)_{r \in (\mathbb{Z}/2^M\mathbb{Z})^\times}$, $T_{\vec{d}}$ preserves $2$-adic Haar measure $m_2$ **if and only if** the finite map $\pi_{\vec{d}}(r) = \frac{3r + d_r}{2} \bmod 2^{M-1}$ is a **bijection** $(\mathbb{Z}/2^M\mathbb{Z})^\times \xrightarrow{\sim} \mathbb{Z}/2^{M-1}\mathbb{Z}$. Surprisingly, **every** $m_2$-preserving $T_{\vec{d}}$ is **automatically measure-theoretically isomorphic** to the full one-sided $(1/2, 1/2)$ Bernoulli shift (via the synchronization block $0^{M-1}$), hence **automatically ergodic, strong-mixing, and exact**, with **zero invariant clopen splits** at any $M \ge 1$.
2. **Complete Four-Tier Topological Refinement & First Non-Isometric Homeomorphisms at $M = 4$ (`Theorem 1C` `[P][C]`):** While all $(2^{M-1})!$ bijections $\pi_{\vec{d}}$ are measure-theoretically Bernoulli (`Tier 2`), $\Phi_{\vec{d}} : \mathbb{Z}_2 \to \{0,1\}^{\mathbb{N}}$ is an everywhere bijective **topological homeomorphism** (`Tier 3`) **if and only if** the finite pair-graph on $\binom{\mathbb{Z}/2^{M-1}\mathbb{Z}}{2}$ generated by $f_0(s) = 2s \bmod 2^{M-1}$ and $f_1(s) = \pi_{\vec{d}}^{-1}(s) \bmod 2^{M-1}$ is **acyclic (a DAG)** — in which case $\Phi_{\vec{d}}$ is automatically **$2$-adically bi-Lipschitz** (asymptotic cylinder lag $\le \max(0, L - M + 2)$ for all $k \ge L + 1$, and unconditional global inverse Lipschitz constant $\le 2^{\max(0, L - 1)}$). Exact enumeration yields:
   - $M = 2$: `2` of `2` are exact isometries (`Tier 4`).
   - $M = 3$: `8` isometries, **`0`** non-isometric homeomorphisms, `16` non-injective a.e. Bernoulli maps (each having 2 distinct periodic $2$-adic points in $\Phi_{\vec{d}}^{-1}(1^\infty)$: `8` with two fixed points in $\mathbb{Z}$, `8` with an odd $2$-cycle in $\mathbb{Z}[1/5] \subset \mathbb{Z}_2^\times$).
   - $M = 4$: Out of all $8! = 40{,}320$ bijections, **`128`** are isometries ($L = 2$), **`1,280`** form a **brand-new intermediate class of strictly non-isometric bi-Lipschitz homeomorphisms** (`512` at $L=3$, `256` at $L=4$, `512` at $L=5$, exemplified by $H_{16}$ with $\vec{d} = [1, 7, 3, 1, 1, 9, 1, 1]$, exact lag `2`, bi-Lipschitz constant `4`, positive cycles `[(1,2), (107,8)]`), and **`38,912`** are a.e. Bernoulli only.
3. **Sharp Phase Separation Between 1-Step (A2) and All-Step (A3) (`Theorems 3A–3B` `[P][C][R]`):**
   - For the 24 non-bijective (A1)+(A2) mod-8 maps, the exact rational stationary odd-step density quantizes into **four regimes**: $p_{\mathrm{odd}} \in \{3/7, 4/9, 4/7, 1\}$ (`4, 8, 8, 4` maps).
   - For **$U_8$** ($\vec{d} = [1, 5, 1, 1] \bmod 8$), we prove the **Exact Fibonacci Survival Law** $d(B_K) = F_{K+4} / 2^{K+2}$ for all $K \ge 1$ with exact spectral radius $\rho = (1 + \sqrt{5})/4$, proving rigorously that **natural density $1$ (`100%`) of $\mathbb{N}$ diverges to $+\infty$** (`99.9155%` on $[1, 10^7]$).
   - At $M = 4$, we construct **$W_{16}$** ($\pi = (1, 2, 1, 2, 3, 1, 4, 0)$, $\vec{d} = [15, 11, 3, 15, 11, 1, 1, 3] \bmod 16$): an **(A1)+(A2)** map whose 16-state Markov chain is **100% irreducible and aperiodic on all 16 residue classes (zero absorbing traps!)**, yet has exact rational stationary odd-step density $p_{\mathrm{odd}} = 25/32 > \log_3 2$ and positive Lyapunov exponent $\Lambda = \frac{25}{32}\log_2 3 - 1 = +0.238252\text{ bits/step}$, exhibiting **chaotic non-monotonic exponential divergence (`98.071%` on $[1, 10^5]$)**.
   - By contrast, exhaustive dynamics audits across ALL `24` $m_2$-preserving mod-8 maps on $[1, 200{,}000]$ and ALL `40,320` $m_2$-preserving mod-16 maps on $[1, 500]$ (`20,160,000` orbits) find **ZERO divergent orbits** (max stopping time `246`).
4. **Master 5-Axiom Rigidity Separation (`Section 5` `[P][C][R][H]`):**
   - **Half 2 (No Nontrivial Cycles)** is broken even when **(A1) + (A2) + (A3$_{\text{iso}}$) + (A4)** ALL hold — and even with **stronger $3$-adic equidistribution than `3x + 1`** (`Mod4(1, 9)`, which keeps `1 -> 2 -> 1`, achieves `KL = 0.397` vs. `1.061` at $m = 10$ and `max|hat| = 0.0379` vs. `0.0961` at $m = 6$, yet has the nontrivial 5-cycle `19 -> 33 -> 50 -> 25 -> 38 -> 19`), or with constant offset $d \equiv 5$ (`3x + 5`, 6 positive cycles). Thus **Half 2 requires the full global unit-offset axiom (A5)**.
   - **Half 1 (No Divergence)** fails immediately whenever **(A1)** is broken — even on just `14` integers $\le 10^6$ (`0.0014%`, $O(\log X)$ sparse escalator $E_*$ causing `93.771%` divergence!) — OR whenever **(A3$_{\text{meas}}$)** is broken ($U_8$, $W_{16}$). Yet **no countermodel is known** once **(A1) + (A2) + (A3$_{\text{meas}}$)** hold together for fixed multiplier $3$: the true surviving frontier for Half 1 is whether **$2$-adic Haar-preserving mod-$2^M$ Bernoulli conjugacy alone already forbids divergence in $\mathbb{N}$**.

---

#### 1. Exact Algebraic & Topological Classification of Mod-$2^M$ Maps

Fix $M \ge 1$ and an odd tuple $\vec{d} = (d_r)_{r \in (\mathbb{Z}/2^M\mathbb{Z})^\times}$ with $d_r \in \mathbb{Z}_{\mathrm{odd}}$. Define the shortcut map $T_{\vec{d}} : \mathbb{Z}_2 \to \mathbb{Z}_2$ by
$$T_{\vec{d}}(x) := \begin{cases} x / 2 & x \equiv 0 \pmod 2, \\ \dfrac{3x + d_{x \bmod 2^M}}{2} & x \equiv 1 \pmod 2. \end{cases}$$
Since $3r + d_r$ is even for every odd $r$, we define the **finite reduction map**
$$\pi_{\vec{d}} : (\mathbb{Z}/2^M\mathbb{Z})^\times \longrightarrow \mathbb{Z}/2^{M-1}\mathbb{Z}, \qquad \pi_{\vec{d}}(r) := \frac{3r + d_r}{2} \bmod 2^{M-1}.$$
Note that both domain and codomain have exact cardinality $2^{M-1}$. For every $x \in \mathbb{Z}_2$, define the infinite parity-vector map
$$\Phi_{\vec{d}} : \mathbb{Z}_2 \longrightarrow \{0,1\}^{\mathbb{N}}, \qquad \Phi_{\vec{d}}(x) := \big(T_{\vec{d}}^j(x) \bmod 2\big)_{j=0}^{\infty},$$
where $\{0,1\}^{\mathbb{N}}$ is endowed with the $2$-adic ultrametric $|w - w'|_2 = 2^{-\min\{j : w_j \ne w'_j\}}$, the $(1/2, 1/2)$ product Bernoulli measure $\mu_{1/2}$, and the one-sided left shift $\sigma$.

##### Theorem 1A (Universal $2$-Adic Bernoulli Synchronization Theorem) `[P]`

For every $M \ge 1$ and every odd tuple $\vec{d}$, the following four conditions are equivalent:
1. $T_{\vec{d}}$ preserves $2$-adic Haar measure $m_2$: $m_2(T_{\vec{d}}^{-1}(A)) = m_2(A)$ for all Borel $A \subseteq \mathbb{Z}_2$.
2. $\pi_{\vec{d}} : (\mathbb{Z}/2^M\mathbb{Z})^\times \to \mathbb{Z}/2^{M-1}\mathbb{Z}$ is a **bijection**.
3. $T_{\vec{d}}$ is everywhere exact $2$-to-$1$ on $\mathbb{Z}_2$ (every $y \in \mathbb{Z}_2$ has one even preimage and one odd preimage).
4. $\Phi_{\vec{d}} : (\mathbb{Z}_2, m_2, T_{\vec{d}}) \to (\{0,1\}^{\mathbb{N}}, \mu_{1/2}, \sigma)$ is a **measure-theoretic isomorphism** (a.e. bijection with measurable inverse) conjugating $T_{\vec{d}}$ to the one-sided $(1/2, 1/2)$ Bernoulli shift.

In particular, **every** $m_2$-preserving mod-$2^M$ map $T_{\vec{d}}$ is automatically **ergodic, strong-mixing, exact (Rohlin)**, admits **no nontrivial invariant Borel (or clopen) decomposition** $\mathbb{Z}_2 = A \sqcup B$ of positive measure, and induces **exact i.i.d. $\mathrm{Geom}(1/2)^{\otimes \infty}$ Syracuse valuations** on $(\mathbb{Z}_2^\times, 2 m_2|_{\mathbb{Z}_2^\times})$.

**Proof.**
*$(1) \Leftrightarrow (2) \Leftrightarrow (3)$:* On $2\mathbb{Z}_2$, $T_{\vec{d}}(x) = x/2$ maps $2\mathbb{Z}_2$ bijectively onto $\mathbb{Z}_2$ with constant $2$-adic Jacobian $|1/2|_2 = 2$. On each clopen odd coset $r + 2^M\mathbb{Z}_2$, since $3 \in \mathbb{Z}_2^\times$,
$$T_{\vec{d}}(r + 2^M\mathbb{Z}_2) = \frac{3r + d_r}{2} + 3 \cdot 2^{M-1}\mathbb{Z}_2 = \pi_{\vec{d}}(r) + 2^{M-1}\mathbb{Z}_2,$$
bijectively with constant Jacobian $|3/2|_2 = 2$. Thus for any $y \in \mathbb{Z}_2$, the preimages of $y$ consist of the unique even point $2y$ together with exactly one odd point $(2y - d_r)/3 \in r + 2^M\mathbb{Z}_2$ for each $r \in \pi_{\vec{d}}^{-1}(y \bmod 2^{M-1})$. The pushforward Radon–Nikodym derivative is therefore
$$\frac{d((T_{\vec{d}})_* m_2)}{dm_2}(y) = \frac{1}{2}\Big(1 + \#\pi_{\vec{d}}^{-1}(y \bmod 2^{M-1})\Big),$$
which is locally constant on cosets of $2^{M-1}\mathbb{Z}_2$ and equals $1$ identically if and only if $\#\pi_{\vec{d}}^{-1}(s) = 1$ for all $s \in \mathbb{Z}/2^{M-1}\mathbb{Z}$, i.e., $\pi_{\vec{d}}$ is a bijection (and equivalently $T_{\vec{d}}$ is exact $2$-to-$1$).

*$(2) \Rightarrow (4)$:* Suppose $\pi_{\vec{d}}$ is a bijection. Then $T_{\vec{d}}$ admits two globally defined clopen piecewise-affine right inverses:
$$S_0(y) := 2y : \mathbb{Z}_2 \xrightarrow{\;\sim\;} 2\mathbb{Z}_2, \qquad S_1(y) := \frac{2y - d_{\pi_{\vec{d}}^{-1}(y \bmod 2^{M-1})}}{3} : \mathbb{Z}_2 \xrightarrow{\;\sim\;} \mathbb{Z}_2^\times,$$
satisfying $T_{\vec{d}} \circ S_\epsilon = \mathrm{id}_{\mathbb{Z}_2}$, $S_0(\mathbb{Z}_2) \sqcup S_1(\mathbb{Z}_2) = \mathbb{Z}_2$, and $m_2(S_\epsilon(A)) = \frac{1}{2} m_2(A)$ for every Borel $A \subseteq \mathbb{Z}_2$ (as $|S_\epsilon'|_2 = 1/2$ everywhere). For any finite binary word $w = (b_0, \dots, b_{k-1}) \in \{0,1\}^k$, the cylinder set
$$C(w) := \{x \in \mathbb{Z}_2 : (T_{\vec{d}}^j(x) \bmod 2)_{j=0}^{k-1} = w\} = S_{b_0} \circ S_{b_1} \circ \dots \circ S_{b_{k-1}}(\mathbb{Z}_2)$$
has exact Haar measure $m_2(C(w)) = 2^{-k}$. Hence $(\Phi_{\vec{d}})_* m_2 = \mu_{1/2}$, and clearly $\Phi_{\vec{d}} \circ T_{\vec{d}} = \sigma \circ \Phi_{\vec{d}}$.

Now establish **Single-Coset Preservation:** if $L \ge M - 1$ and $B = a + 2^L\mathbb{Z}_2$ is any single coset of $2^L\mathbb{Z}_2$, then $S_0(B) = 2a + 2^{L+1}\mathbb{Z}_2$ is a single coset of $2^{L+1}\mathbb{Z}_2$; and since $L \ge M - 1$, every $y \in B$ shares the same residue $s = a \bmod 2^{M-1}$, hence uses a single offset $d_r$ ($r = \pi_{\vec{d}}^{-1}(s)$), giving $S_1(B) = \frac{2a - d_r}{3} + 2^{L+1}\mathbb{Z}_2$, again a single coset of $2^{L+1}\mathbb{Z}_2$.

Define the **synchronizing word set** $\Omega_{\mathrm{sync}} \subset \{0,1\}^{\mathbb{N}}$ of sequences containing the run $0^{M-1}$ at infinitely many starting indices $j_1 < j_2 < \dots$. By the second Borel–Cantelli lemma on disjoint length-$(M-1)$ blocks, $\mu_{1/2}(\Omega_{\mathrm{sync}}) = 1$. For any $w \in \Omega_{\mathrm{sync}}$ and any $m \ge 1$,
$$S_{b_{j_m}} \circ \dots \circ S_{b_{j_m + M - 2}}(\mathbb{Z}_2) = S_0^{M-1}(\mathbb{Z}_2) = 2^{M-1}\mathbb{Z}_2$$
is a single coset of $2^{M-1}\mathbb{Z}_2$. Applying Single-Coset Preservation $j_m$ times inductively shows that $C(b_0, \dots, b_{j_m + M - 2})$ is a single $2$-adic ball of diameter $2^{-(j_m + M - 1)}$. Since $j_m \to \infty$, Cantor's intersection theorem gives $\#\Phi_{\vec{d}}^{-1}(w) = 1$ for every $w \in \Omega_{\mathrm{sync}}$. Letting $X_{\mathrm{sync}} := \Phi_{\vec{d}}^{-1}(\Omega_{\mathrm{sync}})$, we have $m_2(X_{\mathrm{sync}}) = 1$ and $\Phi_{\vec{d}}|_{X_{\mathrm{sync}}} : X_{\mathrm{sync}} \xrightarrow{\sim} \Omega_{\mathrm{sync}}$ is a Borel bijection (hence a measure-theoretic isomorphism with measurable inverse). Ergodicity, strong mixing, exactness, absence of positive-measure invariant splits, and exact i.i.d. $\mathrm{Geom}(1/2)^{\otimes \infty}$ Syracuse valuations (first-return times to $b_0 = 1$) follow immediately from those of $(\{0,1\}^{\mathbb{N}}, \mu_{1/2}, \sigma)$.

*$(4) \Rightarrow (1)$:* Since $\sigma$ preserves $\mu_{1/2}$ and $\Phi_{\vec{d}}$ is a measure-theoretic isomorphism conjugating $T_{\vec{d}}$ to $\sigma$, $T_{\vec{d}}$ preserves $m_2 = (\Phi_{\vec{d}}^{-1})_* \mu_{1/2}$. $\blacksquare$

---

##### Theorem 1B (Exact 1-Step $\mathrm{Geom}(1/2)$ Valuation-Layer Criterion) `[P]`

A mod-$2^M$ map $T_{\vec{d}}$ satisfies **(A2)** (exact 1-step valuation law $\Pr_{x \sim m_2|_{\mathbb{Z}_2^\times}}(v_2(3x + d(x)) = a) = 2^{-a}$ for all $a \ge 1$) **if and only if** the valuation-layer counts of $\pi_{\vec{d}}$ match Haar measure:
$$\#\big\{r \in (\mathbb{Z}/2^M\mathbb{Z})^\times : \pi_{\vec{d}}(r) \equiv 0 \pmod{2^{M-1}}\big\} = 1,$$
$$\#\big\{r \in (\mathbb{Z}/2^M\mathbb{Z})^\times : v_2(\pi_{\vec{d}}(r)) = k\big\} = 2^{M-2-k} \qquad \text{for all } 0 \le k \le M - 2.$$

**Proof.** On each odd coset $r + 2^M\mathbb{Z}_2$ (which has normalized $\mathbb{Z}_2^\times$-measure $2^{-(M-1)}$), $v_2(3x + d_r) = 1 + v_2(T_{\vec{d}}(x))$ where $T_{\vec{d}}(x)$ is uniformly distributed on $\pi_{\vec{d}}(r) + 2^{M-1}\mathbb{Z}_2$. If $\pi_{\vec{d}}(r) \not\equiv 0 \pmod{2^{M-1}}$, then $v_2(T_{\vec{d}}(x)) = v_2(\pi_{\vec{d}}(r)) \in \{0, \dots, M-2\}$ is constant on the coset; if $\pi_{\vec{d}}(r) \equiv 0 \pmod{2^{M-1}}$, then $v_2(T_{\vec{d}}(x)) = (M-1) + v_2(z)$ puts mass $2^{-(M-1)} \cdot 2^{-(a - M + 1)} = 2^{-a}$ on each $a \ge M$ (and $0$ on $a \le M-1$). Equating total probabilities for each $a \ge 1$ yields the stated multiplicity counts uniquely. $\blacksquare$

**Consequence (`[P]`):**
- At $M = 2$: **(A2) $\iff$ $\pi_{\vec{d}}$ bijective $\iff$ $d_1 \equiv d_3 \pmod 4$**. Every 1-step $\mathrm{Geom}(1/2)$ mod-4 map is automatically an exact $2$-adic isometry!
- At $M = 3$: Out of $4^4 = 256$ mod-8 maps (with $d_r \in \{1, 3, 5, 7\}$), exactly **$48$** satisfy **(A2)**: **`24`** bijections (which are $m_2$-preserving and Bernoulli) and **`24`** non-bijections (where the two odd outputs of $\pi_{\vec{d}}$ collide on `{1, 1}` or `{3, 3}`, missing the other odd residue mod 4).

---

##### Theorem 1C (Complete Four-Tier Topological & Metric Classification) `[P][C]`

Let $T_{\vec{d}}$ be an $m_2$-preserving mod-$2^M$ map ($\pi_{\vec{d}}$ bijective). Define two maps on the finite state space $\mathbb{Z}/2^{M-1}\mathbb{Z}$:
$$f_0(s) := 2s \bmod 2^{M-1}, \qquad f_1(s) := \pi_{\vec{d}}^{-1}(s) \bmod 2^{M-1},$$
and let $G_{\vec{d}}$ be the finite directed **pair-graph** with vertex set $V = \binom{\mathbb{Z}/2^{M-1}\mathbb{Z}}{2}$ and directed edges $\{a, b\} \xrightarrow{\epsilon} \{f_\epsilon(a), f_\epsilon(b)\}$ whenever $f_\epsilon(a) \ne f_\epsilon(b)$ ($\epsilon \in \{0, 1\}$).

1. **(Everywhere Surjectivity `[P]`):** $\Phi_{\vec{d}} : \mathbb{Z}_2 \to \{0,1\}^{\mathbb{N}}$ is always continuous and surjective (since $\mathbb{Z}_2$ is compact and $\Omega_{\mathrm{sync}}$ is dense in $\{0,1\}^{\mathbb{N}}$).
2. **(Tier 3 — Bi-Lipschitz Homeomorphism Criterion `[P]`):** The following are equivalent:
   - (i) $\Phi_{\vec{d}} : \mathbb{Z}_2 \to \{0,1\}^{\mathbb{N}}$ is a **homeomorphism** (everywhere bijective, exact Lagarias–Bernstein conjugacy on all of $\mathbb{Z}_2$).
   - (ii) The finite pair-graph $G_{\vec{d}}$ is **acyclic (a DAG)**.
   - (iii) $\Phi_{\vec{d}}$ is a **$2$-adic bi-Lipschitz homeomorphism**.
   Specifically, if $G_{\vec{d}}$ is a DAG with maximum directed path length $L \ge 0$, then every cylinder $C(b_0, \dots, b_{k-1})$ of length $k \ge L + 1$ has $2$-adic diameter $\le 2^{-(k - \max(0, L - M + 2))}$ (while for $1 \le k \le L$, $b_0$ fixes parity so $\operatorname{diam}_2 \le 2^{-1}$), making $\Phi_{\vec{d}}^{-1}$ globally $2^{\max(0, L - 1)}$-Lipschitz with asymptotic lag $\le \max(0, L - M + 2)$. Conversely, if $G_{\vec{d}}$ contains a directed cycle $\{s_0, t_0\} \xrightarrow{b_0} \dots \xrightarrow{b_{p-1}} \{s_0, t_0\}$, then the strict $2$-adic contraction $(S_{b_{p-1}} \circ \dots \circ S_{b_0})^2$ has two distinct Banach fixed points $x_1 \in s_0 + 2^{M-1}\mathbb{Z}_2$ and $x_2 \in t_0 + 2^{M-1}\mathbb{Z}_2$ sharing the identical periodic parity vector $(b_{p-1}, \dots, b_0)^\infty$, proving $\Phi_{\vec{d}}$ is not injective.
3. **(Tier 4 — Exact $2$-Adic Isometry Criterion `[P]`):** $\Phi_{\vec{d}} : \mathbb{Z}_2 \to \{0,1\}^{\mathbb{N}}$ is an exact $2$-adic isometry ($|\Phi_{\vec{d}}(x) - \Phi_{\vec{d}}(y)|_2 = |x - y|_2$ for all $x, y \in \mathbb{Z}_2$) **if and only if**
   $$d_r \equiv d_{r'} \pmod{2^{v_2(r - r') + 1}} \qquad \forall\, r, r' \in (\mathbb{Z}/2^M\mathbb{Z})^\times$$
   (equivalently, $\pi_{\vec{d}}$ is an automorphism of the rooted binary tree of depth $M - 1$). The exact number of Tier-4 isometry classes mod $2^M$ is
   $$\#\mathrm{Iso}(M) = 2^{2^{M-1} - 1} \qquad (1, \; 2, \; 8, \; 128, \; 32768, \dots).$$

**Proof of (2) & (3).**
*(2, DAG $\Rightarrow$ bi-Lipschitz):* Let $G_{\vec{d}}$ be a DAG of maximum path length $L$. For any word $(b_0, \dots, b_{k-1})$ with $k \ge L + 1$, applying $f_{b_{k-L-1}} \circ \dots \circ f_{b_{k-1}}$ to $\mathbb{Z}/2^{M-1}\mathbb{Z}$ cannot keep any distinct pair $\{a, b\}$ separated for $L + 1$ edges, so it collapses $\mathbb{Z}/2^{M-1}\mathbb{Z}$ to a single residue $s \in \mathbb{Z}/2^{M-1}\mathbb{Z}$. Hence $S_{b_{k-L-1}} \circ \dots \circ S_{b_{k-1}}(\mathbb{Z}_2) \subseteq s + 2^{M-1}\mathbb{Z}_2$. Applying Single-Coset Preservation $k - L - 1$ times yields
$$C(b_0, \dots, b_{k-1}) \subseteq S_{b_0} \circ \dots \circ S_{b_{k-L-2}}(s + 2^{M-1}\mathbb{Z}_2),$$
a single coset of $2^{(k - L - 1) + (M - 1)}\mathbb{Z}_2 = 2^{k - (L - M + 2)}\mathbb{Z}_2$. Hence $\operatorname{diam}_2 C(b_0, \dots, b_{k-1}) \le 2^{-(k - \max(0, L - M + 2))}$ for every $k \ge L + 1$ (and $\operatorname{diam}_2 C(b_0, \dots, b_{k-1}) \le 2^{-1}$ for $1 \le k \le L$ since $b_0$ fixes parity), forcing injectivity and global $2^{\max(0, L - 1)}$-Lipschitzness of $\Phi_{\vec{d}}^{-1}$ (with asymptotic lag $\le \max(0, L - M + 2)$). (Forward Lipschitzness of $\Phi_{\vec{d}}$ holds with constant $\le 2^{M-2}$ because $x \equiv y \pmod{2^{k + M - 2}}$ implies $T_{\vec{d}}^j(x) \equiv T_{\vec{d}}^j(y) \pmod 2$ for $0 \le j < k$.)

*(2, cycle $\Rightarrow$ non-injective):* Given a cycle $\{s_0, t_0\} \xrightarrow{b_0} \dots \xrightarrow{b_{p-1}} \{s_0, t_0\}$ in $G_{\vec{d}}$, the map $F := (S_{b_{p-1}} \circ \dots \circ S_{b_0})^2$ is an affine $2^{-2p}$-contraction mapping the compact clopen ball $B_1 = s_0 + 2^{M-1}\mathbb{Z}_2$ into itself and $B_2 = t_0 + 2^{M-1}\mathbb{Z}_2$ into itself. Since $s_0 \ne t_0 \pmod{2^{M-1}}$, $B_1 \cap B_2 = \emptyset$; Banach's fixed-point theorem gives $x_1 \in B_1$, $x_2 \in B_2$ with $x_1 \ne x_2$ and $\Phi_{\vec{d}}(x_1) = \Phi_{\vec{d}}(x_2) = (b_{p-1}, \dots, b_0)^\infty$.

*(3, Isometry):* $\Phi_{\vec{d}}$ is an isometry iff $v_2(T_{\vec{d}}(x) - T_{\vec{d}}(y)) = v_2(x - y) - 1$ for all distinct $x, y$ of the same parity. For even $x, y$ this is automatic. For odd $x \equiv r, y \equiv r' \pmod{2^M}$ with $k = v_2(r - r') \ge 1$, $T_{\vec{d}}(x) - T_{\vec{d}}(y) = \frac{3(x - y) + (d_r - d_{r'})}{2}$ has valuation $k - 1$ iff $v_2(3(x - y) + (d_r - d_{r'})) = k$, which holds for all $x, y$ iff $v_2(d_r - d_{r'}) \ge k + 1$. Equivalently $v_2(\pi_{\vec{d}}(r) - \pi_{\vec{d}}(r')) = v_2(r - r') - 1$, i.e., $\pi_{\vec{d}}$ is a rooted binary tree automorphism of depth $M - 1$, of which there are $2^{1 + 2 + \dots + 2^{M-2}} = 2^{2^{M-1} - 1}$. $\blacksquare$

##### Exact Classification Census (`M = 1, 2, 3, 4`) `[C]`

Verified exhaustively by `w233_classify.c` and `w233_exact_algebra.py`:

| Modulus $2^M$ | Total Maps $(2^{M-1})^{2^{M-1}}$ | Tier 1: Exact 1-Step (A2) | Tier 2: $m_2$-Preserving $\iff$ (A3$_{\text{meas}}$) | Tier 3: Bi-Lipschitz Homeo (A3$_{\text{top}}$) | Tier 4: Exact Isometry (A3$_{\text{iso}}$) | Tier 3 \ Tier 4 (Non-Iso Homeo!) | Tier 2 \ Tier 3 (AE-Only) |
|---|---:|---:|---:|---:|---:|---:|---:|
| $M = 1$ ($\bmod 2$) | $1$ | $1$ | $1$ | $1$ | $1$ | $0$ | $0$ |
| $M = 2$ ($\bmod 4$) | $4$ | $2$ | $2$ | $2$ | $2$ | $0$ | $0$ |
| $M = 3$ ($\bmod 8$) | $256$ | $48$ | $24$ | $8$ | $8$ | **$0$** | $16$ |
| $M = 4$ ($\bmod 16$) | $16{,}777{,}216$ | $86{,}016$ | $40{,}320$ | **$1{,}408$** | $128$ | **$1{,}280$** | $38{,}912$ |

**Fine DAG-Depth Spectrum at $M = 4$ (`1,408 = 11 × 128` homeomorphisms) `[C]`:**
- $L = 2$ (lag $0$, exact isometry): **`128`** maps.
- $L = 3$ (lag $\le 1$, bi-Lipschitz $\le 2$): **`512`** maps.
- $L = 4$ (lag $\le 2$, bi-Lipschitz $\le 4$): **`256`** maps.
- $L = 5$ (lag $\le 3$, bi-Lipschitz $\le 8$): **`512`** maps.

**Certified Non-Isometric Homeomorphism Witness $H_{16}$ (`Tier 3 \ Tier 4`) `[C]`:**
$$\pi_{H_{16}} = (2, 0, 1, 3, 6, 5, 4, 7), \qquad \vec{d}_{H_{16}} = [1, 7, 3, 1, 1, 9, 1, 1] \pmod{16}.$$
- Five of its 8 odd offsets equal $1$ (preserving `1 -> 2 -> 1`), yet $\pi(3) = 0$ and $\pi(11) = 5$ have opposite parities mod $2$, so $T_{H_{16}}$ is **not** $2$-Lipschitz and $\Phi_{H_{16}}$ is **not** an isometry.
- Direct exhaustive verification across all $2^k$ parity cylinders ($k = 1 \dots 10$) confirms exact worst-case valuation $\min v_2 = (1, 1, 1, 2, 3, 4, 5, 6, 7, 8)$, i.e., **exact uniform lag $2$** (bi-Lipschitz constant $4$).
- On $[1, 10^6]$, $H_{16}$ has **`0` divergent orbits** (max steps `208`) and **two positive cycles**: `(1, 2)` and the nontrivial 8-cycle `107 -> 165 -> 249 -> 374 -> 187 -> 285 -> 428 -> 214 -> 107` ($3^5 = 243 < 2^8 = 256$).

**Double-Preimage Anatomy of All 16 Tier-2 Non-Injective Mod-8 Maps `[P][C]`:**
Every one of the 16 non-isometric $m_2$-preserving mod-8 maps has a self-loop $\{1, 3\} \xrightarrow{1} \{1, 3\}$ in $G_{\vec{d}}$ and therefore **two distinct points** in $\Phi_{\vec{d}}^{-1}(1^\infty)$:
- Exactly **8 maps** have **two distinct integer fixed points** $x_1 \ne x_2 \in \mathbb{Z}$ (e.g., `#06`, $\vec{d} = [7, 7, 5, 1]$: both $x_1 = -1$ and $x_2 = -7$ satisfy $T(x) = x$, sharing parity vector $1^\infty$).
- Exactly **8 maps** have **an odd $2$-cycle** $\{x_1, x_2\} \subset \mathbb{Z}[1/5] \subset \mathbb{Z}_2^\times$ (e.g., `#01`, $\vec{d} = [5, 1, 7, 7]$: $x_1 = -19/5 \equiv 1 \pmod 8$ and $x_2 = -17/5 \equiv 3 \pmod 8$ swap under $T$, both having parity vector $1^\infty$).

---

#### 2. Exhaustive Positive-Integer Dynamics of $m_2$-Preserving Maps (`M = 2, 3, 4`)

##### Key $M = 2$ (Mod-4) Tier-4 Isometries on $[1, 10^6]$ `[C]`

| Map $(d_1, d_3)$ | $N$ | Diverged | Max Steps | # Cycles | Complete Positive Cycles `(min, len)` |
|---|---:|---:|---:|---:|---|
| `3x + 1` $(1, 1)$ | $10^6$ | `0` | `174` | `1` | `(1, 2)` |
| `Mod4 (1, 5)` | $10^6$ | `0` | `190` | `1` | `(1, 2)` *(twin of `3x+1` up to $10^6$!)* |
| `Mod4 (5, 1)` | $10^6$ | `0` | `210` | `4` | `(1, 3), (5, 2), (7, 5), (47, 8)` |
| **`Mod4 (1, 9)`** | $10^6$ | `0` | `200` | `2` | **`(1, 2), (19, 5)`** *(`19->33->50->25->38->19`)* |
| `Mod4 (9, 1)` | $10^6$ | `0` | `183` | `4` | `(3, 4), (9, 2), (27, 5), (75, 8)` |
| `3x + 5` $(5, 5)$ | $10^6$ | `0` | `181` | `6` | `(1, 3), (5, 2), (19, 5), (23, 5), (187, 27), (347, 27)` |
| `Mod4 (1, 13)` | $2 \times 10^5$ | `0` | `207` | `1` | `(1, 2)` |
| `Mod4 (1, -3)` | $2 \times 10^5$ | `0` | `235` | `3` | `(1, 2), (3, 1), (7, 3)` |
| `3x - 1` $(-1, -1)$ | $2 \times 10^5$ | `0` | `132` | `3` | `(1, 1), (5, 3), (17, 11)` |

##### Complete Audit of All `24` $m_2$-Preserving $M = 3$ Maps (`[1, 200,000]`) & All `40,320` $M = 4$ Maps (`[1, 500]`) `[C]`

- **$M = 3$ (all 24 bijections, $N = 200{,}000$, $4.8 \times 10^6$ orbits):** **`0` divergent orbits across all 24 maps** (max stopping time `233`). Notable witnesses preserving $d_1 = 1$:
  - `#14` (`[1,1,1,1]`, Tier-4 `3x+1`): `[(1, 2)]`.
  - `#16` (`[1,5,1,5]`, Tier-4 `Mod4(1,5)`): `[(1, 2)]`.
  - `#15` (`[1,1,7,3]`, Tier-2 AE-only): `[(1, 2), (3, 14)]`.
  - `#17` (`[1,5,3,3]`, Tier-2 AE-only): `[(1, 2), (3, 4)]`.
  - `#12` (`[1,7,3,1]`, Tier-2 AE-only): `[(1, 2), (5, 7), (31, 8), (61, 35), (127, 27)]`.
  - `#06` (`[7,7,5,1]`, Tier-2 AE-only): `[(5, 2), (2489, 65)]`.
- **$M = 4$ (ALL $8! = 40{,}320$ bijections, $N = 500$, $20{,}160{,}000$ orbits):**
  - Maps with ANY divergence (`> 3000` steps or 64-bit overflow): **`0 / 40,320`**.
  - Global maximum stopping steps across all 20.16 million orbits: **`246`**.
  - Maximum cycle length observed: **`174`**; maximum cycle minimum: **`3,495`**.
  - Maps with $d_1 = 1$ and only the trivial cycle `(1, 2)` on $[1, 500]$: **`112`**.

**Structural Takeaway (`[H]`):** Once $m_2$-preservation ($\pi_{\vec{d}}$ bijective $\iff$ all-step Bernoulli conjugacy) is imposed on $T_{\vec{d}}$, **not a single divergent orbit appears across all `40,346` exhaustively audited mod-$2^M$ maps ($M \le 4$)** — in stark contrast to the immediate explosion of density-$1$ divergence the moment $\pi_{\vec{d}}$ ceases to be bijective.

---

#### 3. Sharp Phase Separation Between 1-Step (A2) and All-Step (A3): $U_8$ and $W_{16}$

For any mod-$2^M$ map $T_{\vec{d}}$ (not necessarily $m_2$-preserving), the forward action on cosets $u + 2^M\mathbb{Z}_2$ induces an **exact $2^M$-state Markov chain** $P_{\vec{d}}$ on $\mathbb{Z}/2^M\mathbb{Z}$:
- For even $u$: $u \mapsto u/2$ or $u/2 + 2^{M-1}$, each with probability $1/2$.
- For odd $u$: $u \mapsto \pi_{\vec{d}}(u)$ or $\pi_{\vec{d}}(u) + 2^{M-1}$, each with probability $1/2$.

On any irreducible recurrent class $\mathcal{C} \subseteq \mathbb{Z}/2^M\mathbb{Z}$ with unique stationary distribution $\nu$, the asymptotic odd-step density is $p_{\mathrm{odd}}(\mathcal{C}) = \sum_{u \in \mathcal{C},\, u \text{ odd}} \nu(u)$, yielding the **exact Lyapunov exponent**
$$\Lambda(\mathcal{C}) = p_{\mathrm{odd}}(\mathcal{C}) \log_2 3 - 1 \quad \text{bits/step},$$
which is supercritical ($\Lambda > 0$) if and only if $p_{\mathrm{odd}} > \log_3 2 \approx 0.630930$.

##### Theorem 3A (Quantized Spectrum of All 24 Non-Bijective (A2) Mod-8 Maps & Exact Fibonacci Survival Law for $U_8$) `[P][C][R]`

1. **Exact 4-Regime Quantized Spectrum (`[P][C]`):** Across all 24 non-bijective mod-8 maps satisfying **(A1) + (A2)** (exact 1-step $\mathrm{Geom}(1/2)$ valuation law), each 8-state Markov chain has a unique closed recurrent class $\mathcal{C}$, and $(|\mathcal{C}|, p_{\mathrm{odd}})$ takes **exact rational values** in four regimes:

| Regime | Count (of 24) | $|\mathcal{C}|$ | Exact $p_{\mathrm{odd}}$ | Exact Drift $\Lambda$ (bits/step) | Behavior on $\mathbb{N}$ |
|---|---:|---:|---:|---:|---|
| Super-Contracting | $4$ | $8$ | $3/7$ (`0.428571`) | $-0.320730$ | Faster contraction than `3x+1` |
| Fast-Contracting | $8$ | $8$ | $4/9$ (`0.444444`) | $-0.295572$ | Faster contraction than `3x+1` |
| Slow-Contracting | $8$ | $8$ | $4/7$ (`0.571429`) | $-0.094307$ | Slower contraction (all orbits converge) |
| **Absorbing Divergent** | **$4$** (incl. $U_8$) | **$2$** | **$1$** (`1.000000`) | **$+0.584963$** | **Natural density $1$ (`100%`) diverges!** |

2. **Exact Fibonacci Survival & Natural-Density-1 Divergence Theorem for $U_8$ (`[P][C][R]`):** Consider
   $$U_8(x) = \begin{cases} x/2 & x \equiv 0 \pmod 2, \\ (3x + 5)/2 & x \equiv 3 \pmod 8, \\ (3x + 1)/2 & x \equiv 1, 5, 7 \pmod 8. \end{cases}$$
   Then:
   - $U_8$ satisfies **(A1)** ($2$-adic Lipschitz) and **(A2)** (exact 1-step $\mathrm{Geom}(1/2)$ valuation law on $\mathbb{Z}_2^\times$, mean valuation $2$, since $\pi_{U_8}(1, 3, 5, 7) = (2, 3, 0, 3)$ has layer counts $(2, 1, 1)$).
   - **Monotonic Trap:** For every $x \equiv 3 \pmod 4$: if $x = 8k + 3$, $U_8(x) = 12k + 7 \equiv 3 \pmod 4$; if $x = 8k + 7$, $U_8(x) = 12k + 11 \equiv 3 \pmod 4$. In both cases $U_8(x) > x$, so **every $x \equiv 3 \pmod 4$ diverges strictly monotonically as $\Theta((3/2)^n)$**.
   - **Exact Fibonacci Survival Law:** Let $B_K := \{x \in \mathbb{N} : U_8^j(x) \not\equiv 3 \pmod 4 \text{ for } 0 \le j \le K\}$. Then $B_K$ is periodic mod $2^{K+2}$ with **exact natural density**
     $$d(B_K) = \frac{F_{K+4}}{2^{K+2}} \qquad \forall\, K \ge 1,$$
     where $F_1 = F_2 = 1, F_{n+2} = F_{n+1} + F_n$. Consequently, the exact survival decay rate is $\rho = (1 + \sqrt{5})/4 = \varphi/2 \approx 0.809017 < 1$, and
     $$\overline{d}\big(\mathbb{N} \setminus \mathrm{Div}(U_8)\big) \le \inf_{K \ge 1} d(B_K) = \lim_{K \to \infty} \frac{F_{K+4}}{2^{K+2}} = 0.$$
     Hence **natural density $1$ (`100%`) of all positive integers diverge to $+\infty$ under $U_8$**!

**Proof of the Fibonacci Law.** On the six non-absorbing states $\{0, 1, 2, 4, 5, 6\} \pmod 8$, state $6$ maps deterministically to $\{3, 7\}$ in one step (absorbed), while the remaining states lump into exact Markov classes $U = \{0, 5\}$ (transitioning equally to $0 \in U$ and $4 \in V$), $V = \{1, 4\}$ (transitioning equally to $2 \in W$ and $6 \in Z$), and $W = \{2\}$ (transitioning equally to $1 \in V$ and $5 \in U$). Writing $u_K, v_K, w_K, z_K$ for the probabilities of occupying $U, V, W, Z=\{6\}$ after $K$ transitions of the transient submatrix $P_{\mathrm{trans}}$ starting from uniform mass $1/8$ on $\{0, 1, 2, 4, 5, 6\}$ (i.e., $(u_0, v_0, w_0, z_0) = (\frac{2}{8}, \frac{2}{8}, \frac{1}{8}, \frac{1}{8})$), we have for all $K \ge 0$:
$$u_{K+1} = v_{K+1} = \frac{u_K + w_K}{2}, \qquad w_{K+1} = z_{K+1} = \frac{v_K}{2}.$$
At $K = 1$, $(u_1, v_1, w_1, z_1) = (\frac{3}{16}, \frac{3}{16}, \frac{2}{16}, \frac{2}{16}) = \frac{1}{2^4}(F_4, F_4, F_3, F_3)$. By induction on $K \ge 1$,
$$u_K = v_K = \frac{F_{K+3}}{2^{K+3}}, \qquad w_K = z_K = \frac{F_{K+2}}{2^{K+3}},$$
since $\frac{u_K + w_K}{2} = \frac{F_{K+3} + F_{K+2}}{2^{K+4}} = \frac{F_{K+4}}{2^{K+4}}$ and $\frac{v_K}{2} = \frac{F_{K+3}}{2^{K+4}}$. Summing all four classes yields $d(B_K) = u_K + v_K + w_K + z_K = \frac{2(F_{K+3} + F_{K+2})}{2^{K+3}} = \frac{F_{K+4}}{2^{K+2}}$ for every $K \ge 1$, with exact Perron–Frobenius spectral radius $\rho(P_{\mathrm{trans}}) = \frac{1 + \sqrt{5}}{4}$. $\blacksquare$

**Exact Census of $U_8$ up to $N = 10^7$ (`w233_countermodels.c`) `[C]`:**

| $N$ | Converging $\le N$ | Conv. % | **Diverging %** | Converging Odd | $\frac{\log(\text{Conv Odd})}{\log(N/2)}$ |
|---:|---:|---:|---:|---:|---:|
| $10^3$ | $91$ | $9.1000\%$ | **$90.9000\%$** | $27 / 500$ | $0.5303$ |
| $10^4$ | $283$ | $2.8300\%$ | **$97.1700\%$** | $81 / 5{,}000$ | $0.5160$ |
| $10^5$ | $871$ | $0.8710\%$ | **$99.1290\%$** | $252 / 50{,}000$ | $0.5110$ |
| $10^6$ | $2{,}684$ | $0.2684\%$ | **$99.7316\%$** | $775 / 500{,}000$ | $0.5070$ |
| $10^7$ | $8{,}452$ | $0.0845\%$ | **$99.9155\%$** | $2{,}460 / 5{,}000{,}000$ | $0.5062$ |

---

##### Theorem 3B (Irreducible Zero-Trap Chaotic Divergence Under (A1)+(A2): Map $W_{16}$) `[P][C][R]`

One might wonder whether (A1)+(A2) divergence can occur ONLY via a trivial monotonic absorbing trap like $3 \pmod 4$ in $U_8$. At $M = 4$ ($\bmod 16$), we refute this with an explicit **irreducible, aperiodic, zero-trap chaotic countermodel** $W_{16}$:
$$\pi_{W_{16}}(1, 3, 5, 7, 9, 11, 13, 15) = (1, 2, 1, 2, 3, 1, 4, 0), \qquad \vec{d}_{W_{16}} = [15, 11, 3, 15, 11, 1, 1, 3] \pmod{16}.$$
- **(A1) + (A2) Exact (`[P]`):** Valuation-layer counts of $\pi_{W_{16}}$ are $(4, 2, 1, 1)$ (four odd, two $\equiv 2 \pmod 4$, one $\equiv 4 \pmod 8$, one $\equiv 0 \pmod 8$), matching Theorem 1B identically — exact 1-step $\mathrm{Geom}(1/2)$ valuation law with mean valuation $2 > \log_2 3$.
- **Zero Absorbing Traps (`[P][C]`):** The 16-state transition matrix $P_{W_{16}}$ on $\mathbb{Z}/16\mathbb{Z}$ is **100% irreducible and aperiodic** (every state reaches all 16 residue classes mod 16).
- **Exact Rational Supercritical Drift (`[P][C]`):** Solving $(P_{W_{16}}^T - I)\nu = 0$ in exact rational arithmetic gives the unique stationary measure (identical on $u$ and $u + 8$):
  $$\nu(0..7) = \nu(8..15) = \left(\frac{1}{192}, \frac{11}{48}, \frac{7}{96}, \frac{23}{192}, \frac{1}{48}, \frac{7}{192}, \frac{1}{96}, \frac{1}{192}\right),$$
  yielding **exact odd-step density**
  $$p_{\mathrm{odd}}(W_{16}) = 2 \left(\frac{11}{48} + \frac{23}{192} + \frac{7}{192} + \frac{1}{192}\right) = \frac{25}{32} = 0.78125 > \log_3 2 \approx 0.630930,$$
  and **positive Lyapunov exponent** $\Lambda(W_{16}) = \frac{25}{32}\log_2 3 - 1 = \mathbf{+0.238252\text{ bits/step}}$.
- **Empirical Verification on $[1, 100{,}000]$ (`w233_countermodels.c`) `[C]`:**
  - Orbit of $1$ (25 steps, manifestly non-monotonic): $1 \to 9 \to 19 \to 34 \to 17 \to 33 \to 57 \to 91 \to 137 \to 211 \to 322 \to 161 \to \dots \to 2914 \to 1457 \to \dots \to 16737$.
  - **`98,071 / 100,000` (`98.071%`)** diverge exponentially past $10^{15}$, with empirical $p_{\mathrm{odd}} = 0.77456$ and empirical drift $+0.22810\text{ bits/step}$ closely matching exact theory ($25/32$, $+0.23825$).
  - Only `1.929%` fall into the two finite cycles `(209, len=8)` and `(171, len=54)`.

---

#### 4. Exact $3$-Adic Syracuse Equidistribution Across Tiers (Axiom A4)

For any $M = 2$ Tier-4 isometry $(d_1, d_3)$ with $d_1 \equiv d_3 \pmod 4$, the offset $d(x_j)$ at Syracuse step $j$ is a deterministic function of $a_{j+1} = v_2(3x_j + d(x_j))$ alone: if $d_1 \equiv 1 \pmod 4$, then $a_{j+1} = 1 \iff x_j \equiv 3 \pmod 4$ (offset $d_3$) and $a_{j+1} \ge 2 \iff x_j \equiv 1 \pmod 4$ (offset $d_1$), and reversed if $d_1 \equiv 3 \pmod 4$. Because $(a_1, a_2, \dots) \sim \mathrm{Geom}(1/2)^{\otimes \infty}$ are exact i.i.d. by Theorem 1A, the stationary $3$-adic Syracuse distribution $\mu_m^{\vec{d}}$ on $\mathbb{Z}/3^m\mathbb{Z}$ satisfies the exact recursion
$$X_0 = 0, \qquad X_{t+1} \equiv 2^{-a_{t+1}}\big(3 X_t + d(a_{t+1})\big) \pmod{3^m},$$
with normalized density $h_m(r) = 3^m \Pr(X_m \equiv r \pmod{3^m})$. For genuine $M = 3$ Tier-2 maps, tracking the exact coupled Markov state $(x_t \bmod 8, X_t \bmod 3^m)$ yields the exact marginal $\mu_m^{\vec{d}}$.

##### Universal $L^2$ Criticality & Strong $3$-Adic Mixing Across Perturbed Maps `[P][C]`

For every $m_2$-preserving map with exact $\mathrm{Geom}(1/2)$ valuations, the diagonal valuation-square sum satisfies $3 \sum_{a \ge 1} 2^{-2a} = 3 \cdot \frac{1}{3} = 1$, placing $L^2(\mathbb{Z}_3)$ at **exact criticality** ($\|h_m\|_2^2$ grows strictly linearly in $m$, so shell energy $E_m = \sum_{3 \nmid \xi} |\widehat{\mu}_m(\xi)|^2 \to c_{\vec{d}} > 0$ and $\mathrm{RMS}_m(|\widehat{\mu}_m|) \asymp 3^{-m/2}$), while for every $q \in (1, 2)$, $3^{q-1} \sum_{a \ge 1} 2^{-qa} = \frac{3^{q-1}}{2^q - 1} < 1$. Exact computation (`w233_3adic.c`, $m = 1 \dots 10$, exact Fourier shells $m = 1 \dots 6$) confirms uniform Tao-style $3$-adic mixing across all four tiers:

| Map (Tier) | $P(3 \mid X)$ | $\max_{3 \nmid \xi} |\widehat{\mu}_6(\xi)|$ ($m=6$) | $\|h_{10} - h_9\|_1$ | $\|h_{10}\|_{3/2}$ | $\|h_{10}\|_2^2$ (slope/step) | $\mathrm{KL}(h_{10} \| m_3)$ | Positive Cycles |
|---|---:|---:|---:|---:|---:|---:|---|
| `3x + 1` (Tier-4) | `0.0000` | `0.096106` | `0.17825` | `1.6023` | `5.866` (`+0.467`) | `1.0615` | `[(1,2)]` |
| `3x + 5` (Tier-4) | `0.0000` | `0.096106` | `0.17825` | `1.6023` | `5.866` (`+0.467`) | `1.0615` | **6 cycles** |
| `Mod4 (1, 5)` (Tier-4) | `0.0000` | **`0.083631`** | `0.18967` | `1.8837` | `9.321` (`+0.755`) | `1.5056` | `[(1,2)]` |
| `Mod4 (5, 1)` (Tier-4) | `0.0000` | **`0.079248`** | `0.17786` | `1.6613` | `6.468` (`+0.457`) | `1.1698` | **4 cycles** |
| **`Mod4 (1, 9)` (Tier-4)** | **`0.5000`** | **`0.037948`** | **`0.14155`** | **`1.2439`** | **`2.591` (`+0.159`)** | **`0.3972`** | **`[(1,2), (19,5)]`** |
| `Mod8 #15` (Tier-2, $m=9$) | `0.2500` | — | `0.14035` | `1.1463` | `1.779` (`+0.085`) | `0.2599` | `[(1,2), (3,14)]` |
| `Mod8 #6` (Tier-2, $m=9$) | `0.0000` | — | `0.20446` | `1.7101` | `6.313` (`+0.534`) | `1.3324` | `[(5,2), (2489,65)]` |

**Sharp Barrier Result (`[R]`):** `Mod4 (1, 9)` satisfies **(A1) + (A2) + (A3$_{\text{iso}}$)**, preserves `1 -> 2 -> 1`, achieves **$2.5\times$ smaller Fourier shell maximum** (`0.0379` vs. `0.0961` at $m=6$) and **$2.7\times$ smaller KL divergence to $m_3$** (`0.397` vs. `1.061` at $m=10$) than classical `3x + 1` (with full support across $\mathbb{Z}_3$), and **STILL admits the nontrivial 5-cycle `(19, 5)`**! Meanwhile, `3x + 5` has the **exact identical $3$-adic Syracuse measure** to `3x + 1` (up to scaling by $5 \in \mathbb{Z}_3^\times$) and admits **6 positive cycles**. Therefore, **$2$-adic isometric shift conjugacy + $3$-adic Tao mixing cannot rule out nontrivial cycles**.

---

#### 5. Sparse-Defect (A1)-Breaking Escalator & Master 5-Axiom Rigidity Separation Matrix

##### Countermodel $E_*$: Breaking ONLY (A1) on $O(\log X)$ Integers `[P][C][R]`

Define the deterministic escalator sequence $e_0 = 5$ and
$$e_{k+1} := \begin{cases} (3 e_k + 1)/2 & e_k \equiv 3 \pmod 4, \\ (3 e_k + 7)/2 & e_k \equiv 1 \pmod 4. \end{cases}$$
Every $e_k$ is odd and $e_{k+1} > \frac{3}{2} e_k$, so the defect set $D := \{e_k : e_k \equiv 1 \pmod 4\}$ has cardinality $\#(D \cap [1, X]) \le \log_{3/2}(X) = O(\log X)$ (natural density $0$). Setting $d_*(x) = 7$ for $x \in D$ and $d_*(x) = 1$ for all $x \notin D$:
- Below $10^6$, $D$ consists of **just `14` integers** (`5, 17, 29, 161, 245, 557, 1889, 2837, 6389, 14381, 48545, 72821, 163853, 553013` — density `0.0014%`).
- Every integer whose classical `3x + 1` orbit visits $5$ (or any $e_k$) before reaching $1$ is captured onto $e_0 \to e_1 \to \dots \to \infty$ and diverges monotonically as $\Theta((3/2)^n)$.
- On $[1, 10^6]$, **`937,711 / 1,000,000` (`93.771%`) diverge to $+\infty$** (`w233_countermodels.c`).
- Replacing $D$ with the **single-point defect** $|D| = 1$, $d_*(5) = 5$ creates the nontrivial $2$-cycle `5 -> 10 -> 5` capturing the exact same **`93.771%`** of $[1, 10^6]$.

##### Master 5-Axiom Rigidity Separation Matrix for `3x + 1` `[P][C][R][H]`

| Axiom Configuration (Fixed Multiplier $3$, except row 6) | **(A1)** $2$-Adic Lip. | **(A2)** 1-Step Geom | **(A3)** Shift Conj. | **(A4)** $3$-Adic / Tao | **(A5)** $d \equiv 1$ | **Half 1: No Divergence** | **Half 2: No Nontrivial Cycles** | Certified Witness |
|---|:---:|:---:|:---:|:---:|:---:|---|---|---|
| **Break (A1) only** (on $O(\log X)$ / $1$ pt) | **NO** | asymp. YES | asymp. YES | asymp. YES | asymp. YES | **BROKEN (`93.77%` div)** `[R][C]` | **BROKEN (`93.77%` cap)** `[R][C]` | $E_*$ (`14` pts $\le 10^6$); $d_*(5)=5$ |
| **Break (A2)** (hence (A3)) | YES | **NO** | **NO** | **NO** | NO | **BROKEN (`100%` div)** `[R][P]` | **BROKEN** `[R]` | `Mod4 (3, 1)` ($3x+3, 3x+1$) |
| **Keep (A1)+(A2), break (A3)** — Trap | YES | **YES** | **NO** | **NO** | NO | **BROKEN (density `1` div)** `[R][P]` | Trivial only (`1->2->1`) | **$U_8$** (`d=[1,5,1,1]`, $d(B_K)=F_{K+4}/2^{K+2}$) |
| **Keep (A1)+(A2), break (A3)** — Zero-Trap | YES | **YES** | **NO** | **NO** | NO | **BROKEN (`98.07%` chaotic)** `[R][P][C]` | **BROKEN (`(209,8),(171,54)`)** `[R][C]` | **$W_{16}$** (irreducible, $p_{\mathrm{odd}}=25/32$) |
| **Keep (A1)+(A2)+(A3$_{\text{meas}}$), break (A3$_{\text{top}}$)** | YES | YES | **AE-only** | YES `[C]` | NO | **OPEN `[H]`** (`0` div / $38{,}928$ maps) | **BROKEN (`(3, 14)`)** `[R][C]` | `Mod8 #15` (`d=[1,1,7,3]`), `#06` |
| **Keep (A1)+(A2)+(A3$_{\text{top}}$), break (A3$_{\text{iso}}$)** | YES | YES | **Bi-Lip Homeo** | YES `[C]` | NO | **OPEN `[H]`** (`0` div / $1{,}280$ maps) | **BROKEN (`(107, 8)`)** `[R][C]` | **$H_{16}$** (`d=[1,7,3,1,1,9,1,1]`, lag `2`) |
| **Keep (A1)+(A2)+(A3$_{\text{iso}}$), break (A4) via mult. $5$** | YES | YES | **Isometry** | **NO** ($\Lambda>0$) | YES ($d\equiv 1$) | **BROKEN (supercritical)** `[R]` | **BROKEN (`13->33->...`)** `[R]` | `5x + 1` ($\Lambda = \frac{1}{2}\log_2 5 - 1 > 0$) |
| **Keep (A1)+(A2)+(A3$_{\text{iso}}$)+(A4), break (A5a)** | YES | YES | **Isometry** | **YES (stronger!)** | **NO** ($d_1=1$) | **OPEN `[H]`** (`0` div to $10^6$) | **BROKEN (`(19, 5)`)** `[R][C]` | **`Mod4 (1, 9)`** (`KL=0.397`, `max|hat|=0.038`) |
| **Keep (A1)+(A2)+(A3$_{\text{iso}}$)+(A4)+(A5a), break (A5b)** | YES | YES | **Isometry** | **YES (identical!)** | **NO** ($d\equiv 5$) | **OPEN `[H]`** (`0` div to $10^6$) | **BROKEN (`6` cycles)** `[R][C]` | **`3x + 5`** (`(1,3),(5,2),(19,5),(23,5),(187,27),(347,27)`) |
| **All Five Axioms (A1)–(A5)** | YES | YES | **Isometry** | YES | YES ($d\equiv 1$) | **OPEN `[H]`** | **OPEN `[H]`** | Classical **`3x + 1`** |

---

#### 6. Minimal Surviving Rigidity Boundary & Open Frontier `[H]`

The 5-Axiom Separation Matrix isolates a sharp structural split between the two halves of the Collatz Conjecture:

1. **Half 2 (No Nontrivial Cycles) is maximally rigid:** Every single axiom **(A1)–(A5)** is strictly indispensable. Even preserving **(A1) + (A2) + (A3$_{\text{iso}}$) + (A4)** AND the trivial cycle `1 -> 2 -> 1` (`Mod4(1, 9)`), OR preserving a global constant offset (`3x + 5`, `3x - 1`), immediately produces nontrivial positive cycles. Any proof of Half 2 must therefore use the **exact arithmetic identity $d(x) \equiv 1$ globally** (e.g., Baker-type linear forms in logarithms / transcendence of $\log 3 / \log 2$ applied to the exact cycle equation $(2^S - 3^K) n = \sum_{j=0}^{K-1} 3^{K-1-j} 2^{A_j}$).
2. **Half 1 (No Divergence) exhibits a clean phase wall at $m_2$-preservation (`(A1) + (A2) + (A3_meas)`):**
   - Below the wall — breaking **(A1)** on just $O(\log X)$ points ($E_*$) or breaking $m_2$-preservation while retaining exact 1-step $\mathrm{Geom}(1/2)$ ($U_8$, $W_{16}$) — natural-density-$1$ divergence arises immediately (both monotonically and chaotically without absorbing traps).
   - **At and above the wall** — enforcing $\pi_{\vec{d}}$ bijective (`Tier 2` and higher) — Theorem 1A forces automatic ergodicity, strong mixing, exactness, and i.i.d. $\mathrm{Geom}(1/2)^{\otimes \infty}$ valuations, and **all `40,346` exhaustively tested mod-$2^M$ maps ($M \le 4$, over $2.5 \times 10^7$ orbits) exhibit `0` divergent orbits**.
   - **Open Frontier `[H]`:** Does **(A1) + (A2) + (A3$_{\text{meas}}$)** (i.e., fixed multiplier $3$ and bijective $\pi_{\vec{d}}$ at any $M \ge 1$) **already imply Half 1 (No Divergence in $\mathbb{N}$)** — or does some high-modulus ($M \ge 5$) $m_2$-preserving map admit a sporadic positive integer trapped inside its non-synchronizing measure-$0$ subshift $\Sigma_{\text{no }0^{M-1}}$?

---

#### 7. Reproducible Verification Suite `[C]`

All computations in this report are reproduced by `replay.sh` using strict C11 (`gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`) and Python 3 standard-library exact rational arithmetic (`fractions.Fraction`), with every component constrained by `ulimit -v 240000` (240 MB) and `timeout 12s`:

| Component | Scope Verified | Wall Time | Status |
|---|---|---:|---|
| `w233_exact_algebra.py` | All 24 non-bijective (A2) mod-8 rational stationary distributions; $U_8$ Fibonacci law ($K = 1 \dots 25$); $W_{16}$ irreducibility & $p_{\mathrm{odd}} = 25/32$; all 16 Tier-2 mod-8 double preimages; $H_{16}$ exact lag `2` across $2^{10}$ cylinders | `79 ms` | PASS |
| `w233_classify.c` | `13` Mod-4 isometries ($N \le 10^6$); all `24` $m_2$-preserving Mod-8 maps ($N = 200{,}000$); exhaustive topological classification & dynamics of all `40,320` $m_2$-preserving Mod-16 maps (`20.16M` orbits); $H_{16}$ deep audit ($N = 10^6$) | `615 ms` | PASS |
| `w233_countermodels.c` | $U_8$ census to $N = 10^7$ (`99.9155%` div); $W_{16}$ census to $N = 10^5$ (`98.071%` chaotic div); $E_*$ sparse escalator to $N = 10^6$ (`14` defects, `93.771%` div) & 1-point defect `d_*(5)=5` | `708 ms` | PASS |
| `w233_3adic.c` | Exact $3$-adic Syracuse densities ($m = 1 \dots 10$), Fourier shell maxima ($m = 1 \dots 6$), and coupled Mod-8 $3$-adic measures ($m = 1 \dots 9$) across 7 maps | `92 ms` | PASS |
| **Total Suite** | **0 errors, 0 warnings, `< 240 MB` RAM** | **`~1.49 s`** | **ALL PASS** |
