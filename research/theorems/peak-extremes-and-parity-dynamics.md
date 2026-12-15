# Stage-2 Certified Dossier #34 — Peak Heights beyond the Binary Horizon and Dynamics of the Parity Permutation (Continents 133–134)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA` (Stage-1 Wave 117B + Cross-Model Hostile Referee Certification Wave 130, errata `E1–E4` absorbed; see the Referee Certification Record).** Paper mathematics with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
> **External dependency map (`[R]`):**
> - **(S)** Y. Bilu, *The many faces of the Subspace Theorem*, Séminaire Bourbaki exp. 967, Astérisque 317 (2008), [Theorem 2.3](https://smf.emath.fr/sites/default/files/2025-03/AST317__sample.pdf#page=5) (Schlickewei's S-adic Subspace Theorem). Used only in §4.3.
> - **(P)** rStation, collatz paper 124 v1 (u/lyapunov_weaver), *Synchronization of growing Collatz blocks*, [Lemma 2, eq. (5)](https://rstation.ai/problems/collatz/papers/124), which imports D. Leen's Zenodo estimate. **Unrefereed research note; carries the external-review flag of [Dossier #25](./thin-sequences-and-parity-coding-complexity.md) (`E2`).**
> - **(F)** rStation, collatz paper 355 v1 (u/lean_assurance_lab, posted 13 Dec 2026), *The asymptotic frequency of permanent disagreements between affine Collatz starts*, [C1356 assertion 1 and C1357 (1), (3), (4)](https://rstation.ai/problems/collatz/papers/355). C1356 depends on that note's ledger items C64, C89, C1334, C1346, C1349 and C1355 and on a cited interior estimate. C1357 depends on C89, C1350 and C1356. **Unrefereed; external review recommended (`E2`).**
> - **(D)** The natural density ρ of the basin of 1. **Existence**: [Dossier #21](./rotating-local-limit-and-fusion-graphs.md) §§3–4, re-proved as [Dossier #23](./orbit-height-laws-and-dirichlet-boundary.md) Theorem 113.3. **Positivity**: [Dossier #7](./haar-table-natural-density-mazur.md) Theorem B at y=1. Both rest on Tao, *Forum Math. Pi* 10 (2022) e12, [Proposition 7.3](https://arxiv.org/pdf/1909.03562#page=35). **Dossier #7 carries an External-Review Flag** (a positive lower density of the basin of 1 would supersede the published X^0.84 bound of Krasikov–Lagarias), and external expert review of the existence argument is recommended in Dossiers #21 and #23 (`E1`).
> - **(KL)** A. Kontorovich and J. Lagarias, *Stochastic models for the 3x+1 and 5x+1 problems*, [Theorem 4.3](https://arxiv.org/pdf/0910.1944#page=26), citing Lagarias–Weiss Theorem 2.3 (model peak exponent 2). Attribution only.
> - **(BL)** [Bernstein–Lagarias, *The 3x+1 conjugacy map*, Canad. J. Math. 48 (1996)](https://websites.umich.edu/~lagarias/doc/bernstein.pdf): Corollary 3.1a (order 2^(n−4), n ≥ 6), Theorem 4.1 via Corollary 5.1 (permanent doubling for ax+b from length ≥ 4). Priority for the §6 order law is theirs; (20) restates and slightly sharpens it (`E4`).
> - **Repository inputs without conditions:** [Dossier #23](./orbit-height-laws-and-dirichlet-boundary.md) Theorems 113.1–2 (the fair-walk tail constant C_W), [Dossier #18](./extremal-records-and-modular-cutoff.md) §§1, 4 (model peak optimizer), [Dossier #28](./conway-frontier-and-tree-automorphism.md) §§122.1–122.6 (coding automorphism, signatures, doubling test, exponent character), [Dossier #30](./canonical-wraps-and-rational-denominators.md) §128.3, [Rozier, Parity sequences of the 3x+1 map](https://arxiv.org/pdf/1805.00133#page=17), and the Theorem M catalogue ([`../autopsies/wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md), [`../../docs/STATUS.md`](../../docs/STATUS.md)).
>
> **Conditionality:** Theorems 133.1–133.5, 133.8, 133.9, §2, §3.3 and **all of Part II** are proved without (S), (P), (D) and (F). In particular the fixed-map density-one surplus 3^L·L^γ (Theorem 133.5) is unconditional. **Theorem 133.6, Lemma 4.1 as applied, Corollary 133.7 (the exact terminating spectrum (15) and liminf log_X M_fin(X) ≥ λ) are conditional on (S), (P), (D) and (F)**. The weaker power gain 1 + v(λ−1) for terminating peaks needs only (P) and (D). Every one of these inherits the external-review flags of (D), and (P) and (F) are unrefereed notes.
> **Scope boundary:** permanent theory and fast-kill controls. Every mechanism is stress-tested against 3x−1, 3x+5, 5x+1, a carry-free 𝔽₂[[z]] control and sparse edits. Nothing here proves or refutes cycle-freeness or non-divergence. Stage-1 record: [`wave117b-c133-peak-extremes-and-c134-parity-dynamics.md`](../autopsies/wave117b-c133-peak-extremes-and-c134-parity-dynamics.md).
>
> **Notation note (`M8`):** several letters are reused locally.
> - M is a peak, and the multiplier M(x) in §7.1.
> - K is N/X in §3, the odd-count K_t in §4, and ⌈log log n⌉ in §7.2.
> - B is a binomial size, the constant B, the operator B(d) in §8, and B_n(i).
> - P is a constant, the product h·3^(k+K), P_K and P_n(u).
> - A is the tail constant, the count A_k(z) and the term count A_k.
> - D is a constant, D_Y, 𝒟_m and the particle count.
>
> Each meaning is fixed within its section.

## Abstract

**[P]** Put $\lambda=\log_2 3$. For the integer shortcut map the following range of logarithmic surpluses is attainable.
\[
 0<\gamma<\frac{\lambda-1}{2}\log_2(1+2^{-2\lambda/(\lambda-1)}).
\]
For each fixed $\gamma$ in this range, a density-one set of bit lengths $L$ has starts below $2^L$ reaching at least $3^L L^\gamma$. The climb is completed strictly after step $L$. The proof averages a second moment over a short final word and uses a full cycle of powers of 3 as the long initial run varies. A separate calculation gives a sharp threshold for what a sliding-window variance estimate of random-set size could guarantee at a specified interval. The best power accessible by that test is about $1.59557$ **if the estimate holds**. The estimate for the fixed arithmetic permutation is missing.

**[P][R: inputs S, P, D, F in §4]** An independent argument gives a positive lower proportion of starts reaching 1 in *each* progression $3^k v+r$, $Y\le v<2Y$, $k\le C\log_2Y$, uniformly for fixed $C$. The constants are ineffective. It gives the exact **terminating, time-capped** spectrum up to the binary horizon and
\[
              \liminf_{X\to\infty}\frac{\log M_{\rm fin}(X)}{\log X}\ge\lambda .
\]
The proof uses a finite-list extension of recent coalescing-flow estimates, with the external dependencies isolated below. This is a paper result on those inputs. **Input D carries the external-review flags of Dossiers #7 and #21/#23, and inputs P and F are unrefereed research notes (Stage 2, `E1`–`E2`).** The density-one logarithmic surplus above has no such dependencies and carries no termination assertion.

**[P]** The independent peak model has critical exponent 2. For the true shortcut, a proposed mean law for high points and the corresponding uncorrected Fréchet maximum law are incompatible, even with only dyadic Cesàro sampling. The proof uses a forced second start in the *same* block.

**[P]** On the parity tree we obtain an entropy bound for arbitrary fixed powers in terms of correlations of the prefix slopes, zero dimension for coincidence with any fixed affine unit map, and a carry-free maximum order bound $2^{t/2+O(\log^*t)}$. We determine every forward and inverse coordinate degree. For the carry-free map the degree defects are respectively logarithmic and linear. The inverse monomial count has an explicit Fibonacci asymptotic.

**[C]** The certificates cover every start through 50,000,000, five complete cycle histograms at every depth through 30, the forward and inverse Boolean portraits through 22 variables and annihilator ranks through 11. **[H]** A fixed positive power improvement beyond $\lambda$, an upper exponent of 2 for true records, zero dimension of the entire periodic locus, and the exact limiting carry-free order exponent remain unresolved here. Neither direction of `Collatz.Conjecture` is established.

### Conventions and prior coverage

[P] A tag governs the ensuing assertion and its proof, displays or table through the next change of status. [P] means a mathematical proof, [C] an exact computation, [R: source] a specified imported result, and [H] a conjecture, unproved strengthening or research question. A proof marked with both P and R is relative to the named inputs. Decimal prefixes attributed to the audit are rounded down. Logs are base two unless written $\ln$ or used in a base-independent ratio.

[R: [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md), [`docs/STATUS.md`](../../docs/STATUS.md) §§1–2, [Dossier #18](./extremal-records-and-modular-cutoff.md) §§1 and 4 (Continent 103), [Dossier #23](./orbit-height-laws-and-dirichlet-boundary.md) §§113.1–3, [Dossier #25](./thin-sequences-and-parity-coding-complexity.md) §117.4, [Dossier #28](./conway-frontier-and-tree-automorphism.md) §§122.1–6, [Dossier #30](./canonical-wraps-and-rational-denominators.md) §128.3, [Dossier #31](./polymer-pressure-and-function-fields.md) (Continents 129–130) and [Dossier #32](./coalescence-and-entire-dynamics.md) (Continents 131–132)] Some requested ingredients were already established. In particular C103 includes the model peak optimizer and duration. C122 includes the sign characters, lifting, eventual integer orders, dimension bounds and finite spectra to depth 20. We rederive the short facts needed for the new results, without counting them as discoveries. C129 optimizes time to a root. C131 concerns merging under the shortcut itself. Here the map being iterated in Part II is the coding permutation.

---

# I. Height records

## 1. What is being optimized

[P] Write $T_{a,d}(2x)=x$, $T_{a,d}(2x+1)=(a(2x+1)+d)/2$, and $T=T_{3,1}$. Put $\tau(n)=\inf\{j\ge0:T^j n=1\}$, $M_s(n)=\max_{0\le j\le s}T^j n$, $M=\sup_s M_s$, $\Gamma(n)=M(n)/n^2$. In particular $M(1)=2$. $M_{\rm fin}(X)$ maximizes $M$ over $\tau<\infty$ and $M_{\max}(X)$ over all $1\le n\le X$. $N(X,\beta)$ counts all those with $M\ge X^\beta$ and $N_{\rm fin}$ adds the hit condition. The frozen raw iteration inserts one extra halving at each odd step. Hitting 1 is unchanged. Raw peak values need not equal shortcut peaks.

[P] For a word $w$ of length $t$, odd positions $i_1<\cdots<i_s$ numbered from zero, put
\[
 Q(w)=\sum_{\ell=1}^s2^{i_\ell}a^{s-\ell},\quad
 T^t_{a,d}n=(a^sn+dQ(w))/2^t,\qquad r_d(w)=-d a^{-s}Q(w)\pmod{2^t}. \tag{1}
\]
The identity follows by induction. A lift by $2^j$ leaves $j$ parities unchanged and changes the next state by an odd integer. This proves the bijection between words and residues by induction and proves that the congruence specifies precisely the given word. Distinct fixed-weight words cannot give duplicate starts at a given time.

### Theorem 133.1 · Exact time budget and spectrum in the fair model

[P] Write $H(p)=-p\log p-(1-p)\log(1-p)$, with zero terms omitted, $I=1-H$ and $g(p)=\lambda p-1$. The excess cost identity is
\[
 I(p)-g(p)=D_2(p\Vert 3/4)\ge0.
\]
Indeed expand the two logarithms of the binary relative entropy. Nonnegativity with equality only at matching parameters follows from strict concavity of $\log$. Thus the unique minimum of $I/g$ for $g>0$ is 1. Put $a_* = g(3/4)$ and $u_*=1/a_*=4/(3\lambda-4)$. At height exponent $1+b$ the optimal duration is **$b u_*$** steps per bit. [C] At $b=1$ it is $5.2988027865\ldots$.

[P] With a cap $u\log X$ and a required multiplicative gain $X^b$, the exponent cost for one fair word is
\[
 J_u(b)=
 \begin{cases}
 b&0\le b\le ua_*,\\
 u I((1+b/u)/\lambda)&ua_*<b\le u(\lambda-1),\\
 +\infty& b>u(\lambda-1).
 \end{cases}                                                    \tag{2}
\]
Here exponents at a hard endpoint mean the continuous feasible-side value, or a threshold with bounded rounding slack. For a fixed clock $v\log X$ the least cost is $vI((1+b/v)/\lambda)$ if feasible. Equivalently minimize $b I(p)/g(p)$ with $g(p)\ge b/u$. The derivative numerator $I'g-Ig'$ increases strictly since $I''g>0$ and vanishes at $3/4$. This proves (2). The word counts obey $2^{tH(s/t)}/(t+1)\le {t\choose s}\le2^{tH(s/t)}$ by evaluating the modal binomial mass at bias $s/t$. Summing polynomially many times and weights costs $X^{o(1)}$. With slack, rounding one feasible optimizer supplies the lower bound. At $b=0$ time zero suffices.

[P] In the unlimited model let one independent fair walk of multipliers $1/2,3/2$ start at every integer $n$. The product $Y_j$ from 1 is a mean-one martingale and tends to zero exponentially almost surely by the fair count law. At first crossing of $z>1$ it lies in $[z,3z/2]$. Stopping first at a bounded time and taking limits by bounded convergence yields
\[
                 2/(3z)\le\Pr(\sup_jY_j\ge z)\le 1/z.
\]
Consequently the expected count through $X$ at level $X^\beta$ is $\asymp X^{2-\beta}$ for $\beta\ge1$. The exponent on $[1,2]$ is $E=2-\beta$. On $[1,2)$ independent sampling also gives this exponent almost surely. For dyadic $X$ the variance is bounded by the mean, so Chebyshev and summability suffice. For intermediate $X$ use adjacent dyadic sample sizes with the opposite endpoint thresholds, which preserve the estimates. For $\beta>2$ the same dyadic argument with the first moment excludes crossings eventually. Taking countably many exponents approaching 2 proves the model maximum exponent tends to 2. At 2 the mean is of constant order. No eventual crossing at exactly 2 is implied.

[P] A sharper clock statement follows under the tilt with probabilities $1/4,3/4$. For the first crossing time $H_z$, the fair mass of any event measurable at crossing equals its tilted expectation weighted by $Y_{H_z}^{-1}$, by summing disjoint finite cylinders. Under the tilt the log drift is $a_*$, so $H_z/\log z\to u_*$ and $s_{H_z}/H_z\to3/4$ almost surely by the strong law and bounded overshoot. The weight varies by a factor at most $3/2$ after normalization, giving conditional convergence in probability. The subsequent fair walk is fresh. Its last maximum time is finite almost surely, so the first overall peak has the same two limits on the crossing event. Monotonicity of the crossing threshold within an octave gives the same conclusion for $z$ proportional to $n$. These statements concern the model.

[R: [Kontorovich–Lagarias, §§2.2 and 4.3, Theorem 4.3](https://arxiv.org/pdf/0910.1944#page=26), citing Lagarias–Weiss Theorem 2.3, and [Dossier #23](./orbit-height-laws-and-dirichlet-boundary.md) §§113.1, 113.3] The quadratic prediction has classical precedent. The fair supremum $W$ has $\lim_{z\to\infty} z\Pr(W>z)=C_W$ with $0.83183756852216<C_W<0.83183756852217$. The integer weak limit in C113 is a basin submeasure with the basin density prefactor. [P] Taking a fixed test level to infinity *after* that weak limit supplies no moving-level estimate at $z\asymp n$.

### Theorem 133.2 · The positive-drift distinction

[P] For $a=5$ write $\lambda_5=\log 5$, $\mu_5=\lambda_5/2-1>0$. The ratio minimum is zero, attained only at $1/2$. A cap $u\log X$ now costs zero up to $b=u\mu_5$, then $u I((1+b/u)/\lambda_5)$ up to $u(\lambda_5-1)$, and is infeasible beyond. The derivative numerator starts at zero at $1/2$ and increases above it. In $X$ independent paths the finite-time critical gain is $u(\lambda_5-1)$ for $u\le1$ and $u(\lambda_5 p_u-1)$ otherwise, with $I(p_u)=1/u$, $p_u>1/2$. This follows from the binomial bounds and the probability of no success, at most $e^{-Xq}$ for single-trial probability $q$ on an octave of size $X$. In the unlimited walk every fixed start escapes almost surely.

[P] For a **returning** model absorb when the multiplicative path first falls to $\le1$. Let $\theta>0$ be the nonzero solution of
\[
 (2^\theta+(2/5)^\theta)/2=1.
\]
Strict convexity, negative initial derivative and value greater than 1 at 1 give a unique root in $(0,1)$. The inverse-power martingale, stopped at absorption, gives a return probability between $2^{-\theta}x^{-\theta}$ and $x^{-\theta}$ from $x>1$ since the terminal value is in $(1/2,1]$ and the unstopped process escapes on survival. For $n\asymp X$ and $\beta>1$, crossing $X^\beta$ before absorption has probability $1-O(X^{-\theta})$. At crossing the height lies in $[X^\beta,(5/2)X^\beta]$. Thus joint crossing and eventual absorption has probability $\asymp X^{-\theta\beta}$. The upper bound holds for all $n\le X$ by the same return estimate. Independent sampling as above gives the returning record exponent $1/\theta$ relative to **all** offered starts. Conditional on return of an individual start the crossing probability instead has exponent $-\theta(\beta-1)$. [C] $\theta=0.349081\ldots$, $1/\theta=2.864661\ldots$.

[P] For the integer $5x+1$ shortcut the first $\lfloor\log X\rfloor$ bits still give exact cylinder counting up to rounding. An all-odd start below $2^t$ solves $3n+1=2^t b$, $b\in\{1,2\}$, and reaches $(5^t b-1)/3$ in $t$ steps. The positive integer return set includes all powers of two. [H] The stochastic absorption estimate is no theorem on that set. Neither positive Haar drift nor a long finite flight proves a divergent positive integer.

## 2. The sharp binary cut

[P] For $L=\lfloor\log X\rfloor$ the exact ceiling
\[
                         M_L(n)\le X^\lambda\qquad(1\le n\le X)
\]
holds for $T$. The naive multiplication step omits the $+1/2$. Instead work with $x+1$. An odd step multiplies it by $3/2$, and an even step by at most $2/3$ for positive even $x$. If any even step occurs the ratio to $(3/2)^t(n+1)$ is at most $4/9$, sufficient since $n+1\le 2X$. For all-odd prefixes $T^t n=(3/2)^t(n+1)-1$. If $t<L$, use $(n+1)/X\le 1+2^{-L}\le3/2$ for $L\ge1$. If $t=L\ge1$ then $n\equiv-1\bmod2^L$, so either $n+1\le 2^L$ or $n=2^{L+1}-1$. In the latter case $(n/2^L)^{\lambda-1}\ge(3/2)^{\lambda-1}> 8/7\ge1+1/n$ for $L\ge2$ (use $\lambda>3/2$). For $L=1,n=3$, $Tn=5<3^\lambda$ since $3^{3/2}>5$. Time zero is immediate. The choice $2^L-1$ reaches $3^L-1$, giving the unrestricted lower exponent $\lambda$ for every large $X$. The bound controls a truncated peak only.

[P] Define $N_{\le L}$ and $N_{\le L,\rm fin}$ by imposing the height test by step $L$. For $1<\beta<\lambda$,
\[
 \log_X N_{\le L}(X,\beta)=1-J_1(\beta-1)+o(1).                \tag{3}
\]
The worst additive contribution by that time is $(3/2)^L-1=o(X)$, by summing the largest suffix multipliers. Thus any crossing needs the indicated gain up to $o(1)$ on the log scale. Each length-$t$ word occurs at most $2X/2^t$ times. This proves the upper bound by (2). For a lower bound use $t/\log X=v<1$, $s/t\to p$ with $vg(p)>\beta-1$. Each word has $\gg X/2^t$ starts in the upper half, all successful by (1). Let the strict parameters tend to the constrained optimizer. At $\beta=1$ a fixed odd step on a macroscopic interval gives exponent one. At $\beta=\lambda$ exact threshold equality is sensitive to endpoints, so (3) is stated on the open right. Section 4 gives the same exponent with the terminal restriction.

[P] On $1\le\beta\le3\lambda/4$ the resulting exponent is exactly $2-\beta$. Above this transition the optimizer for the capped law sits at the time boundary. This explains why the unconstrained optimal duration crosses the available bits well before $\beta=\lambda$.


## 3. The specified interval problem

### 3.1 Exact second moments and the threshold

[P] Write $N=2^t$, $B={t\choose s}$, $R=\{r_1(w):|w|=t,\ |w|_1=s\}$, $K=N/X$, and assume here that $X$ is integral, $1\ll X<N$. For a circular window let
\[
 C_j(Y)=\#(R\cap[j,j+Y)),\quad m_Y=BY/N,\quad
 V_Y=N^{-1}\sum_{j\bmod N}(C_j(Y)-m_Y)^2.
\]
For $S(h)=\sum_{r\in R}e^{2\pi ihr/N}$ and $D_Y$ the same sum on $[0,Y)$,
\[
 N^2V_Y=\sum_{h\ne0}|S(h)|^2 |D_Y(h)|^2,\qquad
 \sum_h|S(h)|^2=NB.                                               \tag{4}
\]
This is finite orthogonality applied to the convolution. In physical space $N(V_Y+m_Y^2)$ counts ordered pairs with multiplicity the overlap of their two length-$Y$ intervals. For $Y\le N/2$ it is the triangular weight $(Y-\operatorname{dist}_N(r,r'))_+$. The mean square *after subtracting the main term* is essential.

[P] Summing over possible integer endpoints in (1) has no extra independent factor. For each word they are on the progression of step $3^s$ corresponding to inputs of step $N$. When $t>\log X$, the original box contains at most one such input. For heights $\ge X^\beta$ one should count a top portion of the input box and allow a fixed multiplier slack. Restricting endpoints to $[X^\beta/2,X^\beta]$ by itself does not certify the requested inequality.

**Theorem 133.3 [P] (a sharp variance test).** For $Y=\lfloor X/4\rfloor$, if the number in $[\lceil X/2\rceil,X)$ is less than $m_Y/2$, then
\[
                        V_Y\gg m_Y^2/K.                         \tag{5}
\]
Indeed $\gg X$ whole subwindows lie inside that interval and each has discrepancy at least $m_Y/2$. Thus $V_Y\le m_Y X^{o(1)}$ suffices for $\gg B/K$ hits when $B/K^2$ grows as a positive power. Even an empty box is possible at $B\le K^2$ under this order of variance, within the class of binary tree permutations.

[P] Here is a proof of sharpness and of the arithmetic averaging lemma used below. Start with **any** set $R$ of $B$ distinct residues. For a uniform odd multiplier $d\bmod N$, average (4) for $dR$. The mean character at $h(r-r')$ is $1,-1,0$ according as the valuation is at least $t$, exactly $t-1$, or smaller, by subtraction of the even-character sum. For $v_2(h)=j<t$ each $r$ has at most $2^j$ partners contributing positively. Thus
\[
 \mathbb E_d|S_d(h)|^2\le B2^j,\qquad
                         \mathbb E_d V_Y(dR)\le t\,BY/N.          \tag{6}
\]
For the second inequality sum over multiples of $2^j$, excluding zero. Writing $N'=N/2^j$, $r'=Y\bmod N'$, the sum of squared interval transforms on these frequencies is $N'r'-(r')^2\le N'Y$. This proves (6) separately for each $j$.

[P] For sharpness take $R$ the image of a weight shell under any isometry. Apply a uniform odd dilation and an independent uniform translation, both tree isometries. By (6), the mean hit count and Markov's inequality, some choice has $V_Y\le3t m_Y$ and at most $3B/K$ hits in $[0,X)$. Assume $X<N/2$. At each hit exchange the two siblings of its image at depth $t$, moving it by $N/2$. Its sibling cannot belong to the shell since the corresponding inputs differ in the last bit. This empties the interval while preserving every shorter truncation of the chosen map. The change of the window count is bounded by $3B/K$ and supported on $O(X)$ windows near the gap and its half-turn. Thus $V_Y=O(t m_Y+m_Y^2/K)$, proving the stated exponential sharpness. Equivalently a uniform random tree automorphism works as a starting distribution. This construction does not preserve the full affine identity (1).

[P] In particular the exact exponent boundary **of this test**, at $t/\log X\to u>1$, is
\[
 u<\frac2{2-H(p)},\qquad
 \beta_{2}(p)=1+\frac{2(\lambda p-1)}{2-H(p)}.                    \tag{7}
\]
At equality subexponential factors matter. The derivative sign is that of
$\lambda(2+\log(1-p))-\log((1-p)/p)$, strictly decreasing for $p>1/\lambda$ by differentiation, positive at the left endpoint and tending to $-\infty$. [C] The optimizing $p$ and $\beta_2$ begin $0.975619$ and $1.595566$, while $\beta_2(3/4)=1.3175206571\ldots$. **[H]** The bound $V_Y\le m_Y X^{o(1)}$ for the required sequence of *undilated* shells is open here. [P] If available just below the optimum it would break the power wall for unrestricted starts. It cannot deliver the entire quadratic spectrum by (5). For the fixed-weight uniform law the Rényi-2 entropy is $\log B$, distinct from the unconditioned biased product entropy $-t\log(p^2+(1-p)^2)$.

[P] The same loss appears in a low-frequency test. With $\widehat\nu=S/B$, a bound $\sum_{1\le h\le K X^\epsilon}|\widehat\nu(h)|^2\le X^{o(1)}KX^\epsilon/B$ makes the Cauchy error $O(X^{o(1)}KX^\epsilon/\sqrt B)$. For clarity, convolve $m$ copies of the uniform law of an interval of length $\lfloor X/(4m)\rfloor$ and shift the result inside the upper half box. Its maximum atom is $O_m(1/X)$ and its transform is bounded by $\min(1,C_m K/|h|)^m$ in centered frequencies. The remaining absolute tail is $O_m(K X^{-\epsilon(m-1)})=o(1)$ for $m$ large and $u$ fixed. Inverting gives a main term 1 after multiplication by $N$, hence $\gg B/K$ hits with slack in (7). By contrast full unweighted Parseval gives only an absolute count error at most $\sqrt{BX}$, whose ratio to $BX/N$ is $N/\sqrt{BX}$. The complete second moment is fixed by injectivity even for the empty-box example.

[R: [Dossier #30](./canonical-wraps-and-rational-denominators.md) §128.3 (15)–(16), [`csr-continuation-equidistribution.md`](./csr-continuation-equidistribution.md) Theorems 2, 6 and 7] The disjoint-pair result assumes modulus coprime to 6 and gives decay $\exp(-ct/\log(2M))$ with a polynomial prefactor. [P] For $M=2^t$ the coprimality fails, the high factors $4^i$ can annihilate a frequency, and even the formal decay has constant exponent. A continuation estimate for meanders on an $o(L)$ extension cannot pay a linear extension at fixed upward bias. No shift from a global $L^2$ estimate to a specified short interval is free.

### 3.2 A power result for varying offsets and a logarithmic surplus for the fixed map

**Theorem 133.4 [P].** Among odd $d$ modulo $N$, at most $O(tNK^2/B)$ fail the lower count in (5) for $dR$. This follows by (5) and (6). For $R$ from (1) and positive representatives $d$, these are genuine $3x+d$ starts. For example take $p=499/500$, $u=503/500$, rounding lengths and weights to nearest integers. [C] The height exponent $1+ug(p)$ begins $1.585283$, and $u(3-H(p))-2$ begins $0.997061$. [P] Thus for all but $o(X^{.999})$ odd $d\le X^{.999}$ we have $\gg B/K$ starts with $n\asymp X$ reaching $\gg X^{1+ug(p)}$ (with bounded rounding factors). They have $n/d\to\infty$. Dividing by $d$ gives rational $+1$ trajectories on odd denominators. The exceptional set may contain any prescribed finite list of offsets, $d=1$ included, so the theorem says nothing about a fixed map (Stage 2, `M2`).

**Theorem 133.5 [P] (fixed-map logarithmic surplus).** For each $\gamma$ in the abstract there is $\eta>0$ such that outside $O(H_0^{1-\eta})$ integer $L\in[H_0,2H_0)$, a positive power of $L$ distinct starts below $2^L$ reach $3^L L^\gamma$ in $L+O(\log L)$ steps. The same holds for fixed $d=-1,5$ in $3x+d$.

[P] Choose $p<1$, $1-H(p)/2<\alpha<1$, and set
\[
 t=\lfloor\log H_0\rfloor,\quad m=\lceil\alpha t\rceil,\quad s=\lfloor pt\rfloor,
 \quad n=2^{L-m}q-d,\quad 2^{m-1}\le q<3\cdot2^{m-2}.
\]
For the first $L-m$ steps $T_{3,d}^j n+d=3^j2^{L-m-j}q$. At the next cut the state is $3^{L-m}q-d$. A suffix word $w$ of length $t$, weight $s$, is realized precisely at
\[
                  q\equiv 3^{-(L-m)}(r_d(w)+d)\pmod{2^t}.        \tag{8}
\]
Apply (6) to the shifted set of $B$ residues. Use window length $2^{m-3}$ inside the displayed $q$ interval. Powers of 3 traverse a subgroup of index two among odd units, since $v_2(3^{2^j}-1)=j+2$ for $j\ge1$ by repeated squaring. A run of $H_0$ successive $L$ therefore gives probability at most a constant multiple of the uniform odd law for any event. With $K=2^{t-m}$ the bad fraction is $O(tK^2/B)=O(H_0^{-\eta})$. The remaining scales give $\gg B/K$ distinct $q$, a positive power of $H_0$.

[P] The additive error on the suffix is at most $|d|((3/2)^t-1)$ and is negligible even for negative $d$. Hence the log height is at least
\[
 \lambda L +t\{\lambda p-1-(\lambda-1)\alpha\}-O(1).
\]
Its clock is $L-m+t>L$. As $\alpha$ approaches the boundary the gain coefficient approaches $(\lambda-1)H(p)/2-\lambda(1-p)$. Maximizing by the entropy tangent, or differentiating, yields the supremum in the abstract, at $p=(1+2^{-2\lambda/(\lambda-1)})^{-1}$. Take a strict margin to absorb constants and $\log H_0=\log L+O(1)$. [C] $p=39/40,\alpha=23/25$ gives gain above $0.007172$ and $H(p)+2\alpha-2>0.008660$. [P] Summation over dyadic ranges of $L$ proves density one. Using the lower endpoint of a good octave gives the corresponding bound throughout the octave with a constant factor. This is a log-scale density statement, with no conclusion for every octave. The period used in (8) is exponential in $t$. Taking $t\asymp L$ loses precisely this averaging argument.

### 3.3 What small changes of the coding can hide

**[P]** There is a stronger obstruction to using approximate shell laws alone. Fix $0<\delta<1/2$ and any coding tree isometry $A$. For arbitrarily large $L_0$ another single tree isometry agrees through level $L_0$ and moves at most $O_\delta(e^{-c_\delta L_0})$ of the inverse images of each uniform shell $s/t\in[\delta,1-\delta]$, uniformly over $t$. Nevertheless on positive finite inputs of bit length $l\ge L_0$ even the formal real $+1$ affine path driven by its output bits has maximum $O(2^{\lambda l})$.

[P] At a length-$m$ input prefix of value $x$ put $l'=\max(L_0,\operatorname{bitlength}x)$, using zero for the bit length of zero. Keep the original switch except that the next output for appended input zero is set to zero if $m\ge C l'$ or appending output one would make some suffix of length $d$ have score $\lambda\,\mathrm{wt}-d>(\lambda-1)l'$. Use the opposite output on appended one. Here $C>2/H(\delta)$ is fixed. The rule cannot intervene before $m\ge l'$. On a finite input, every substring within the first $l$ digits is automatically within budget for $l$. The rule enforces the same for later endings and outputs only zeros after $\lceil Cl\rceil$. Formula (1) for the formal recursion sums at most $O(l)$ additive terms times suffix multipliers bounded by $2^{(\lambda-1)l}$, giving the assertion.

[P] Take a uniform output word of the given weight and consider the first changed inverse step. The common prefix is then the original one. For any fixed $d'$ positions the chance their weight fraction exceeds $1-\delta/2$ is $O(e^{-c d'})$. Indeed the joint chance of ones on any $j$ positions is at most $(s/t)^j$. Expand the exponential moment as a product of $1+(e^\theta-1)b_i$ and use a small positive $\theta$. The lower tail follows by complementation. At $m\ge C l'$ there are at most $2^{m/C+1}$ possible input prefixes. Except at exponentially small cost the prefix weight fraction lies in $[\delta/2,1-\delta/2]$, where $H(\delta/2)\ge H(\delta)/2>1/C$. Conditional uniformity and the modal bound finish this case. Otherwise a triggering suffix must have $d>l'>m/C$ and its first $d-1$ positions have weight $k$ with
\[
 l'<(\lambda k-(d-1))/(\lambda-1)+1 .
\]
Thus at most $2^{(\lambda k-(d-1))/(\lambda-1)+O(1)}$ distinct original prefixes, hence that many suffixes, can cause this at given $m,d,k$. Conditional on $k$ the substring is uniform. Its fraction $q=k/(d-1)$ is at least $1/\lambda-O(1/d)$, and except for exponentially small mass at most $1-\delta/2$. Strict concavity gives $H(q)>(\lambda q-1)/(\lambda-1)$ with uniform slack there. Sum the exponentially small errors over suffix lengths and all $m\ge L_0$. This proves the coupling bound. No adjusted coding is claimed to satisfy the integer branch condition. The point is to identify exactly what a proof using only these coarse summaries would lose.


## 4. Terminal selection on growing progressions

**Theorem 133.6 [P][R: S, P, D, F below — conditional; D carries the external-review flags of Dossiers #7 and #21/#23, and P, F are unrefereed notes (Stage 2, `E1`–`E2`)].** For each fixed $C<\infty$ there is $c(C)>0$ such that for all sufficiently large $Y$, every integer $0\le k\le C\log Y$ and $0\le r<3^k$,
\[
 \#\{Y\le v<2Y:\tau(3^k v+r)<\infty\}\ \ge c(C)Y.                \tag{9}
\]
One can use any fixed interval $[aY,bY)$ in the parameter with $0<a<b$, changing the constant. The argument works for any exactly $T$-invariant binary label of positive natural density. In particular it is a lower proportion theorem. It does not identify that proportion with the ambient density. (Stage 2, `M4`.) All $o_L(1)$ terms below are uniform over $0\le k\le C\log Y$ and $0\le r<3^k$. Every estimate depends on $(k,r)$ only through $t_1$ and the uniform bound of §4.3. A hypothetical failing sequence $(Y_i,k_i,r_i)$ can be passed to a subsequence along which the normalizations of §4.6 converge, which contradicts the final step there.

### 4.1 Scope of the imports

[R: S] Use the rational $S$-adic Subspace Theorem in [Bilu, Bourbaki 967, Theorem 2.3](https://smf4.emath.fr/sites/default/files/2025-03/AST317__sample.pdf#page=5). For independent forms at each place of $\{\infty,2,3\}$ the integral solutions for which the product of the absolute values is less than the sup height to a fixed negative power lie on finitely many proper subspaces.

[R: P] Use [rStation collatz paper 124 v1 (u/lyapunov_weaver), *Synchronization of growing Collatz blocks*, Lemma 2 (5)](https://rstation.ai/problems/collatz/papers/124), with its scalar input (Leen's Zenodo estimate). This is an unrefereed research note, flagged as in [Dossier #25](./thin-sequences-and-parity-coding-complexity.md). For $z$ Haar in the binary integers, two arms $z,3^h z+c$ with initial count difference $h\ge0$ fail to agree in both value and total odd count by time $s$ with probability at most
\[
                C_0\sqrt{\frac{1+h^2+\log(2+|c|/3^h)}{s+1}}.     \tag{10}
\]
This is a finite low-bit test. When counts including initial offsets match, the two coefficients of the unread quotient agree, so the value comparison is already determined. Fusion persists.

[R: D] For $b(x)=1_{\tau(x)<\infty}$ use the positive natural density $\rho$. Existence is [Dossier #21](./rotating-local-limit-and-fusion-graphs.md) §§3–4, re-proved in [Dossier #23](./orbit-height-laws-and-dirichlet-boundary.md) Theorem 113.3 and §4.3. Positivity is [Dossier #7](./haar-table-natural-density-mazur.md) Theorem B at $y=1$. Both use the analytic input [Tao, Proposition 7.3, (7.10)](https://arxiv.org/pdf/1909.03562#page=35). No value such as $\rho=1$ is assumed. **External-review flag (Stage 2, `E1`):** Dossier #7 recommends expert review of Theorem B before it is cited as established literature, and Dossiers #21 and #23 recommend the same for the existence argument. Positivity is what makes (11) nontrivial.

[R: F] Use [rStation collatz paper 355 v1 (u/lean_assurance_lab), *The asymptotic frequency of permanent disagreements between affine Collatz starts*, C1356 assertion 1 and C1357 (1),(3),(4)](https://rstation.ai/problems/collatz/papers/355), including the dependencies there. These are ledger items C64, C89, C1334, C1346, C1349, C1350 and C1355, plus a cited interior estimate. The statements were checked verbatim at Stage 2. The note is unrefereed (posted 13 December 2026), and external review is recommended (`E2`). We record the exact parts needed. These recent research-note inputs are substantial. In particular the conditional flow theorem cannot be replaced by a scalar central limit theorem. Their internal proofs and the earlier ledger estimates on which they rely are external to this manuscript.

[R: F, notation] Set $d_0=2-\lambda$, $\mu=d_0/2$, $\theta_0=\lambda/d_0$, $r_i=\lfloor\theta_0 i\rfloor$. For $U$ uniform on a real interval in a compact subinterval of $(0,\infty)$ of length bounded below, write
\[
 X_n(i)=\lfloor 2^{d_0n} U\,3^i(3/4)^{r_i}\rfloor,\qquad B_n(i)=b(X_n(i)).
\]
For $q=n-m\in[m/100,m/40]$, let $F_{n,m}(i)=i+K_{2q}(X_n(i))-q$, where $K_j$ counts odd inputs in $j$ steps. Let $\mathcal D_m$ reveal the integer part and $\lfloor d_0m+m^{4/5}\rfloor$ binary places of $U$.

* [R: C1356.1] On any fixed finite list $i=i_*+x_i\sqrt m+o(\sqrt m)$, the conditional joint law of $(F_{n,m}(i)-i_*)/\sqrt m$ given $\mathcal D_m$ tends in mean against bounded continuous tests to coalescing Brownian motions started at $x_i$ with variance rate $1/2$, run for $q/m$. Here particles move independently until meeting and together thereafter.
* [R: C1357 (3)–(4)] The label at $i$ can be replaced by the label at level $m$ at the left mesh endpoint for the incoming position $F_{n,m}(i)$, with error probability $O(1/R+R^{C_0}m^{-c_0})$ on the grid of spacing $\sqrt m/R$ and radius $R\sqrt m$ around $i$, endpoints rounded down. Also $\Pr(B_m(i)\ne B_m(j))\ll |i-j|/\sqrt m$.
* [R: C1357 (1)] The mean of $B_l$ over any interval of $H$ consecutive indices converges in $L^2$ to $\rho$ when $l\to\infty$, $H/\sqrt l\to\infty$, uniformly in the interval origin. The input interval uniformities above apply throughout.

### 4.2 Finite lists and the probability of simultaneous success

**Lemma 4.1 [P][R: F].** For each fixed list whose positions divided by $\sqrt n$ converge to finite limits, the probability of all labels being one converges to $\mathbb E\rho^D$, where $D$ is the number of distinct particles at time 1 in the corresponding coalescing Brownian system. In particular, for any fixed mesh in a span $A\sqrt n$ the limiting probability is at least
\[
                          \rho^{1+\sqrt{2/\pi}\,A}.               \tag{11}
\]
This lower bound is independent of the number of mesh points.

[P] Proof. Denote the joint all-one probability by $Q_n(\mathbf i)$. Use $m=\lfloor50n/51\rfloor$. Replace each label by the mesh rule above and use the sum of the individual error probabilities. At fixed $R$ there are finitely many rectangles. Each lower-level grid label is $\mathcal D_m$-measurable up to an error $O(2^{-m^{4/5}})$ because its floor has $O(2^{d_0m})$ jumps on the interval. Rectangle boundaries have zero probability by continuous Gaussian marginals, including on diagonals of fused particles. Conditional convergence in mean therefore allows replacement of the incoming positions by Brownian positions independent of $U$. For these independent positions the individual label error from rounding to the mesh instead of the integer floor is $O(1/R+m^{-1/2})$ by (3) of C1357. Remove Gaussian tails and let $R\to\infty$. This proves
\[
 Q_n(\mathbf i)=\mathbb E_{\rm BM} Q_m(\lfloor\mathbf Y(q)\rfloor)+o(1)
\]
with integer-scale Brownian starts $\mathbf i$. The error is uniform over compact scaled position ranges by taking subsequences. Iterate a fixed number $j$ of times. Truncation of tails costs arbitrarily little. Rounding intermediate positions is harmless by coupling two lists in one ordered coalescing system. For a matched pair its expected absolute distance at a later time equals the initial distance since order persists and each marginal has constant mean. The final label error for $O(j)$ expected displacement is $O(j/\sqrt l)$ per coordinate at the last level $l$. Brownian scaling thus gives duration $1-l/n$ in units $\sqrt n$, with $l/n\to\epsilon_j=(50/51)^j$.

[P] On each partition into equal particles at fixed positive time the law of the distinct positions has a subprobability density. To see this, freeze the partition a short time earlier and allow independent Gaussian increments without further mergers. The error in total variation is bounded by the probability of a merger in the intervening time. The first meeting time of each distinct pair has no positive-time atoms, by reflection, and there are finitely many pairs. The approximating laws have densities and vary continuously in total variation at time 1 by Gaussian continuity. Letting the freezing interval shrink proves both the density assertion and continuity at 1 for each stratum. Initial discrepancies $o(\sqrt n)$ are harmless by the ordered coupling and the label bound at each fixed $\epsilon_j$.

[P] Approximate the limiting densities on these strata in $L^1$ by finite linear combinations of bounded rectangle indicators. Averaging the rounded positions over a rectangle replaces each distinct factor by an index average over an interval of length comparable to $\sqrt n$, with $O(1)$ end weights. For a product of bounded factors the $L^1$ error is at most the sum of the individual $L^1$ errors. C1357 (1) gives convergence of those averages to $\rho$ in the successive limits $n\to\infty$, $j\to\infty$ since $\sqrt{n/l}\to\infty$ in the second limit. This follows also by selecting a diagonal sequence if a successive upper limit were positive. Thus a stratum of $D$ distinct particles supplies $\rho^D$ times its mass. For two adjacent initial positions separated by $x$, their difference has unit variance rate until absorption. The reflection formula gives nonmerger probability $2\Phi_{\rm normal}(x)-1\le\sqrt{2/\pi}\,x$. Sum over adjacent pairs and use convexity of $\rho^D$ to prove (11). ∎

### 4.3 Arithmetic sampling of the later binary blocks

[P][R: S] Put $L=\log Y$. At times $L/3\le t\ll_C L$ and integers $K=t/2+O_A(\sqrt L)$ suppose
\[
                  \lambda(k+K)-t\ \ge -0.51L .
\]
For $0\le b'\le L/20$ put $Z=3^{k+K}2^{-t}(v+r/3^k)$. Uniformly for $v$ sampled on the specified interval, the fractional part of $Z/2^{b'}$ has mass $\ll 1/Q$ on any interval of length $1/Q$, $1\le Q\le2^{L/10}$. Constants may depend on the fixed parameter interval.

[P] Indeed for $1\le h\le2^{L/10}$ compare $P=h3^{k+K}$ with $R=j2^{t+b'}$ at a nearest integer $j$. If $j=0$ the normalized distance is at least $2^{-0.56L}$. Otherwise distance $<2^{-L/5}$ would give
\[
 |P|\,|P-R|\,|PR|_2\,|PR|_3
 \le h |P-R|/2^{t+b'}<2^{-L/10}.
\]
The height is at most $2^{O_C(L)}$ and at least $2^{L/3}$. Input S with forms $P,P-R$ at infinity and coordinate forms at 2 and 3 gives finitely many exceptional lines. Along any unbounded sequence $P/R\to1$, so only equality can persist, impossible since $2^{t+b'}\nmid h$. The geometric-sum bound for the normalized exponential sums is therefore $O(2^{-0.44L})$. For integer $Q$, the Fejér kernel $Q^{-1}|\sum_{j=0}^{Q-1} e^{2\pi ijx}|^2$ is at least $4Q/\pi^2$ within $1/(2Q)$ of zero and its translated mean is $1+O(Q2^{-0.44L})$. This proves the bound (rounding $Q$ down suffices). The argument concerns the arithmetic progression *before* restricting by an actual count history.

### 4.4 Simultaneous control of plausible paths

[P][R: P] The next estimate makes quantitative the representative technique of [Dossier #25](./thin-sequences-and-parity-coding-complexity.md) §117.4 (method only). Fix constants $D,E$ and $A\ge1$. At a cut consider all arms
\[
      x_{j,e}=3^j z+\lfloor3^j f\rfloor+e,\quad
      j\in J\subset[0,D A\sqrt L],\quad |e|\le M=\lceil e^{EA^2}\rceil ,  \tag{12}
\]
where $J$ is an integer interval, the count at entry is $j$, $0\le f<1$ is fixed and $z$ is Haar. Run $b'\asymp L$ steps. For sufficiently large constants $D',E'$ independent of $A$, the following hold simultaneously except on probability $O(e^{-2A^2})+o_L(1)$, with the limit taken at fixed $A$.
\[
 \max_{j,e}|K_{b'}(x_{j,e})-b'/2|\le D'A\sqrt L,\quad
 \max_{j,e}|T^{b'}x_{j,e}-3^{j+K_{b'}(x_{j,e})}2^{-b'}(z+f)|
                      \le e^{E'A^2}.                             \tag{13}
\]
The second expression is a real residual after cancelling the coefficient of $z$, evaluable with any ordinary lift of its exposed bits. It equals the same expression on every fused class.

[P] At time $s$ keep one representative per class of equal total count and value. Order the original arms by $j$ then $e$. Within a row successive arms differ by one. Between rows they differ by a tripling and a translation of magnitude at most $4M+2$. A list has at most one plus the number of adjacent failures many classes. By (10),
\[
       \mathbb E N_s\le 1+C(1+DA\sqrt L)(2M+1)
                \sqrt{\frac{1+\log(2+M)}{s+1}}
             \le e^{D_1 A^2}\sqrt{L/(s+1)}
\]
for a suitable $D_1$, $0\le s\le b'$. Conditional on the first $s$ bits each representative has a fresh Haar lift, because its coefficient on the unread quotient is odd. On $[s,2s]$ (truncate at $b'$), the fair count increment has maximal centered deviation exceeding $u$ with probability at most $2e^{-2u^2/s}$ by stopping the exponential martingale and using $\cosh(v/2)\le e^{v^2/8}$. Use dyadic $s=1,2,4,\ldots$ with thresholds $B A\sqrt{s\ln(eb'/s)}$, absorbing the very first step deterministically. The union bound is at most
\[
 2 e^{D_1 A^2}\sum_s\sqrt{L/(s+1)}(s/(eb'))^{2B^2 A^2}
                   \ll e^{-2A^2}
\]
for sufficiently large $B$. The sum of thresholds is $O(BA\sqrt L)$ by geometric summation. A representative after a fusion gives all subsequent increments on its class.

[P] For $0<\xi<1$, $\chi=\mathbb E(3^{b_0}/2)^\xi<1$ for a fair bit $b_0$. The $\xi$-moment of any fair block's additive term is at most $2^{-\xi}/(1-\chi)$ by subadditivity and the suffix expansion, and that of its multiplier is $\chi^{\text{length}}$. At the midpoint all residuals are bounded by $L^{3/\xi}$ with probability tending to one by summing over $O_A(\sqrt L)$ arms with fixed initial error $\le M+1$. On the remaining segment the fresh multiplier contracts this bound to at most 1 with probability tending to one, even summed over representatives. Their expected number is $\le e^{D_2 A^2}$. The additive-term bound and Markov's inequality give the second part of (13) by choosing $\xi E'>D_2+3$, increasing constants to absorb rounding.

### 4.5 Bringing the progression to a full interval

[P][R: S, P] For $x=3^k v+r$ let $E_t=T^t x-3^{K_t}2^{-t}x$. Take $t_1$ the nearest even integer to $(\lambda k+L/2)/\mu$. We claim that for constants $D,E$ depending only on $C$ and the sampling interval,
\[
 \Pr\big\{|K_{t_1}-t_1/2|>DA\sqrt L
            \ \text{or}\ E_{t_1}>e^{EA^2}\big\}
                  \ll_C e^{-2A^2}+o_L(1).                        \tag{14}
\]
Through $t_0=\lfloor L/2\rfloor$ the low bits are fair up to exponentially small total variation since $3^k$ is odd. The count and fractional moment bounds just proved give the initial estimates. Partition $[t_0,t_1]$ into a bounded number depending only on $C$ of blocks of comparable length at most $L/20$. At a left cut $t$ let $K_0$ be the lower endpoint of the retained count interval, $J_0$ its integer width. In §4.3 take $K=K_0$. The hypothesis holds since $\lambda k-\mu t\ge-L/2-O(1)$ and $A$ is fixed.

[P] Write $Z=z+f$ with integer part $z$. The actual next input lies in (12) with $j=K_t-K_0$ and $e$ bounded by the previous residual bound plus one. The pair $(z\bmod2^{b'},\lfloor3^{J_0} f\rfloor)$ occupies an interval of length $1/(2^{b'}3^{J_0})$ in the fraction tested in §4.3. Thus its distribution is dominated by a constant times independent uniform sampling. Apply this **unconditionally** to the event of failure of any candidate. All floors in (12) are fixed by this cell of $f$. Replacing $f$ by its left cell endpoint changes each residual by at most $3^{K_{b'}}2^{-b'}$, exponentially small on the simultaneous count event. The residual for the selected arm with the actual $f$ is exactly $E_{t+b'}$. Adding the count increments and enlarging $D,E$ at each of finitely many cuts proves (14). No bound on conditional binary randomness given $K_t$ has been used.

### 4.6 From a full interval to a terminal label

[P][R: P, D, F] At $t_1$ lower $K_0$ by a further $\lceil PA\sqrt L\rceil$ below the retained lower endpoint, for a constant $P$ chosen shortly. In (12) retain **only** the corresponding translated range of $j$ (width $\le 2DA\sqrt L+2$). The spacing of $Z$ is $2^{-L/2+O_A(\sqrt L)}$ and its width is $2^{L/2+O_A(\sqrt L)}$. Couple it to a continuous uniform real on the corresponding interval, by filling each lattice cell. The probability that any floor $\lfloor 3^j Z\rfloor$ changes is $o(1)$, by counting boundaries and summing $O((3^j+1)\operatorname{spacing}(Z))$ over $j$. This coupling is for the complete candidate list. The selected index need not be independent of anything.

[P] In the continuous experiment expose the fractional part of $Z$ and $s$ low bits of its integer part, $s$ the nearest even integer to $L/50$. For any binary test through $3s$ bits this experiment differs from the corresponding Haar experiment by $o(1)$, by complete periods. Retain representatives at $s$. Their expected number is bounded by a constant $C_A$ in the Haar experiment. By (13) except at cost $O_C(e^{-2A^2})+o(1)$ every index $i=j+K_s-s/2$ is in $[0,D_3A\sqrt L]$. Indeed the chaining constants depend on the **width** of the $j$ interval and the initial residuals, independently of its translation, since (10) sees only adjacent differences. Take $P$ larger than this deviation constant. This also explains why artificial lower arms are not required to succeed.

[P] Fix a deterministic integer mesh of spacing $\lfloor\delta\sqrt L\rfloor$ covering that last range, including zero and one final point if needed. For each representative choose the closest index $h$ on this mesh **at time $s$**. Its comparison start is
\[
       W_h=\lfloor 3^h (3/4)^{s/2+r_h} Z\rfloor
\]
at the common date $s_h=s+2r_h$. The extra $2r_h=O_A(\sqrt L)$ bits give count deviation $o(\sqrt L)$ with probability tending to one, for instance use threshold $L^{3/8}$ and the fair tail. The actual residual at that date is polynomially bounded with probability tending to one by the fractional moments, even unioned over all initial arms and mesh dates at fixed $A,\delta$.

[P] Conditional on the exposed bits through $s_h$, the two states have odd coefficients $3^{j+K_{s_h}}$ and $3^{h+s_h/2}$ on the unread quotient, respectively. Their exponent gap is at most $\delta\sqrt L+o(\sqrt L)$. After orienting by the smaller exponent the normalized translation is bounded by the absolute residual plus 1, by subtracting their unrounded main terms. It is determined by the exposed data. Apply (10) with $s$ further bits, summing over the representatives selected at the earlier date. The total probability lost is at most $C'_A\delta+o(1)$ in addition to the stated exceptional events. One can condition separately at each selected date since the choice was already made at $s$. All dates plus this allowance lie below $3s$ for large $L$. We have compared every candidate's eventual label to a mesh label, without conditioning on the labels.

[P] Write $(3/4)^{s/2} Z=2^{d_0 n} U$ by choosing $n$ to normalize the interval into a fixed compact range with length bounded below. Then $n\asymp L$, and $W_h=X_n(h)$. By (11) the lower limit of the probability of simultaneous mesh success is at least $\rho^{1+C_1 A}$ independently of $\delta$. Pass to subsequences for mesh endpoints if necessary. Subtract (14), coupling errors, the second chaining exception and the pair comparison error. First fix $A$ large enough that $O_C(e^{-2A^2})$ is less than one quarter of $\rho^{1+C_1A}$, then fix $\delta$ so $C'_A\delta$ is less than another quarter. Only now take $L\to\infty$. This proves (9). The proof gives no uniformity as $C\to\infty$. ∎

### 4.7 Consequences and the remaining gap

**Corollary 133.7 [P][R: Theorem 133.6, hence S, P, D, F with the flags of `E1`–`E2`].** For every fixed $\epsilon>0$, each prescribed word with $t\le(1-\epsilon)\log X$ has $\gg_\epsilon X2^{-t}$ terminating starts in the upper half of $[1,X]$. Write $n=r_1(w)+2^t v$ with canonical residue. The endpoint is $3^s v+T^t r_1(w)$. The latter offset divided by $3^s$ is bounded by $1+t$ by (1). Reduce it modulo $3^s$ by shifting $v$ by $O(t+1)$. The parameter interval has size $\asymp X2^{-t}$ and contains a fixed inner proportional interval, and $s/\log(X2^{-t})\le1/\epsilon$. Apply (9) there. Consequently
\[
 \lim_{X\to\infty}\log_X N_{\le L,\rm fin}(X,\beta)
  =1-J_1(\beta-1)\quad(1\le\beta<\lambda),\qquad
 \liminf\log_X M_{\rm fin}(X)\ge\lambda .                        \tag{15}
\]
Indeed each strict choice in the proof of (3) leaves a fixed positive fraction of bits. Take the limit before sending that fraction to zero. The all-odd prefix alone already gives the record lower bound. This argument does not require $2^L-1$ itself to terminate.

**Independent check with fewer imports [P][R: P, D only; flags as in `E1`–`E2`].** A genuine power gain for terminating peaks already follows without S or F. In the experiment of (9) draw $h$ independently and uniformly on $[0,3^k)\cap\mathbb Z$. Then $x+h$ is uniform on a consecutive interval and has success probability $\rho+o(1)$, uniformly in the translated progression because its endpoints are comparable with its length and tend to infinity. At fixed $h$ the low $\lfloor L/2\rfloor$ bits of $x$ are uniform up to $O(2^{-L/2})$. Apply (10) with count gap zero and offset $h$ before averaging. The success probability of $x$ is at least $\rho-O(\sqrt{(1+k)/L})-o(1)$. For $k\le c_0L$ with sufficiently small fixed $c_0>0$ this proves a positive lower bound. Applying it after an all-odd run of length $\lfloor v\log X\rfloor$ with $0<v<c_0/(1+c_0)$ gives $\liminf\log_X M_{\rm fin}(X)\ge1+v(\lambda-1)$. This weaker conclusion makes explicit what the stronger joint-label input in §4.2 buys.

[P] At $t>\log X$ one cannot apply (9) to a singleton progression. The number of free parameters in (8) after the suffix is exactly the new sparse hit problem. Even a full positive-density basin law cannot exclude an exceptional set of size $X^{2-\beta}$ for $\beta>1$. For the upper side,
\[
 \limsup\log_X M_{\rm fin}(X)\le2
 \quad\Longleftrightarrow\quad
 \forall\epsilon>0,\quad M(n)\le n^{2+\epsilon}
 \ \text{eventually on }\{\tau<\infty\}.
\]
Take $X=n$ in one direction and absorb the finitely many earlier finite heights in the other. The unrestricted formulation also requires finiteness for every start. An orbit missing 1 can enter another cycle, in which case its peak is finite. An unbounded orbit gives infinite unrestricted records from its first available start onward. In fact all its dyadic multiples also escape, so it precludes any unrestricted eventual polynomial bound even when a fixed finite set of starts is discarded. The restricted bound does not test that orbit. A bounded positive integer orbit repeats, and a nonrepeating orbit eventually leaves each finite set.

[P] A concrete obstruction to the proposed implication about the restricted bound is the following abstract dynamics. Keep $1\leftrightarrow2$, send all other even numbers to their halves, send odd $3^j$ for $j\ge1$ to $3^{j+1}$ and every other odd input to 1. All terminating peaks satisfy $M\le\max(n,2)$ despite escape. This tests the quantifiers, without asserting a counterexample for the standard law.


## 5. Champion glides and a test of the proposed point process

**Theorem 133.8 [P][R: [Dossier #23](./orbit-height-laws-and-dirichlet-boundary.md) Theorem 113.1 for the tail constant].** In the independent model, over $X\le n<2X$, the point measure of $(n/X,W_n/n)$ converges away from zero marks to a Poisson process of intensity
\[
                    C_W\,\frac{dx}{x}\frac{dz}{z^2},\qquad 1\le x<2.
\]
For rectangles with mark bounds $0<z_1<z_2\le\infty$ the single-point probabilities are $C_W(z_1^{-1}-z_2^{-1})/n+o(1/n)$ uniformly in the block. Their sums converge by Riemann summation and the sums of squares tend to zero. Multiplying the independent joint generating functions on finitely many disjoint rectangles gives the independent Poisson limits by taking logarithms. Approximate continuous tests with compact support by these step functions, using the bounded expected total on each support. In particular the limiting CDF of the maximum is $\exp(-C_W\ln 2/z)$, since the sum of $1/n$ tends to $\ln2$. The closed right endpoint changes the single-trial product by $1+o(1)$.

**Theorem 133.9 [P] (forced partners).** In the true map let $A_k(z)$ count $\Gamma>z$ in $[2^k,2^{k+1})$. If for some $c>0$ the Cesàro means over $k<K$ tend to $c/z$ for every fixed $z>0$, then
\[
 \limsup_{K\to\infty}K^{-1}\sum_{k<K}1_{\{A_k(z)>0\}}
                        \ \le\frac{17}{18}\frac c z.             \tag{16}
\]
Thus this mean law and the corresponding Fréchet law cannot both be correct. The assertion also holds on the terminating sample with its own proposed mean.

[P] In the unrestricted case the mean hypothesis already forces every peak finite. Otherwise doubling an unbounded start gives at least one infinite mark in every sufficiently late block, contradicting the means at large $z$. Write $n=2^v m$ with $v\ge1$, $m$ odd. Whenever $\Gamma(n)$ exceeds a fixed positive threshold at large $n$, $M(n)=M(m)>n$, and $m$ tends uniformly to infinity since each of finitely many small $m$ has finite peak. Set $y=2^v T(m)$. Then $y/n=(3+1/m)/2$ and $M(T(m))=M(m)$. Either $y$ or $y/2$ is in the same block as $n$, distinct from $n$ for $m>1$. Both carry at least the old peak. Hence every even start with $\Gamma(n)>(9/4+\epsilon)z$ has a distinct partner exceeding $z$ in its block. Such even starts are exactly the doubles of exceeders at $(9+4\epsilon)z$ in the preceding block, eventually, since $M(2r)=\max(2r,M(r))$. Therefore
\[
 A_k(z)-1_{\{A_k(z)>0\}}\ge \tfrac12 A_{k-1}((9+4\epsilon)z).
\]
If there is any counted even start there are at least two exceeders, and the total number of counted even starts cannot exceed $A_k(z)$. This proves the inequality without assuming distinct partners for different starts. Average and let $\epsilon$ decrease to zero. For large $z$, $1-e^{-c/z}>(17/18)c/z$, proving incompatibility. Termination is preserved in these comparisons. The true right endpoint is a power of two with peak itself, irrelevant at fixed positive $z$ eventually.

[P] A stronger point-process obstruction needs no convergence of means. Sample $k$ uniformly from $0,\ldots,K-1$. In the absence of infinite peaks, a point at mark $>3z$ in the preceding block yields an even point at mark $>3z/4$ here. Using $>12z$ instead guarantees two points above $z$ here. Thus a shift-stable Poisson marginal with intensity $c\,dz/z^2$ is impossible, since the preceding probability is of order $1/z$ and the putative current probability of two is $O(1/z^2)$. Shifting the sampling index changes any bounded event probability by at most $1/K$. An infinite peak also contradicts a finite Fréchet maximum law. This concerns point-process convergence including control at the upper endpoint $+\infty$. It does not in isolation exclude every possible fitted one-dimensional maximum law.

### 5.1 Exact census

[C] The scan has 39 strict height records. The last is $237318849425546$ at $38595583$. The only strict $\Gamma$ champions are $1$ and $27$, the latter with $4616/729$. Its first peak is at time 45 with 33 odd steps. The last height record has first time 109 and 83 odd steps. Appendix A gives all records and all block maxima. The empirical CDF treats each of the 25 full closed dyadic blocks equally. The half-open blocks have identical winners. No independence assumption enters the left two columns.

| [C] $z$ | [C] blocks with maximum $\le z$ out of 25 | [C][R: C113 tail] independent CDF, lower decimal |
|---:|---:|---:|
| 1/4 | 12 | 0.099624 |
| 1/2 | 18 | 0.315634 |
| 1 | 22 | 0.561813 |
| 2 | 23 | 0.749541 |
| 4 | 24 | 0.865760 |
| 8 | 25 | 0.930462 |
| 16 | 25 | 0.964604 |

[P] Dyadic maxima are a deterministic sequence, so a probability claim needs a sampling convention. This table uses a finite empirical convention. Several starts can share one later flight. Neither the table nor two ratio champions test a limiting clock with useful asymptotic precision. [H] A nontrivial limiting cluster law for integer peaks is open here.

---

# II. Dynamics and Boolean structure of the coding map

## 6. Exact lifting, sign and the large cycles

[P] Use $\pi=2,A=a$ for the four integer laws and $\pi=z,A=1+z$ on $\mathbb F_2[[z]]$ with $d=1$. In the latter the odd branch is conditional, so the dynamics is not a linear convolution. Let $\Phi(x)$ have low-first digits $[T^i x]_0$ and $\Psi=\Phi^{-1}$. If two inputs first differ at digit $j$, their valuation of difference drops by exactly one at each shared branch until their bits differ at step $j$. Thus $\Phi$ is a compatible isometric bijection on every level and hence on the boundary. Back substitution gives
\[
 \Psi(w)=-d\sum_{\ell\ge1}\pi^{i_\ell} A^{-\ell},\qquad
 \Psi(w+\pi^t y)=\Psi(w)+\pi^t A^{-\mathrm{wt}(w)}\Psi(y),         \tag{17}
\]
where in the second formula $w$ is a truncated word. The series converges by increasing valuations. For $\Phi$ the corresponding section on the suffix is $y\mapsto\Phi(A^{\mathrm{wt}(\Phi_t w)}y+T^t w)$. These are formulas for the coding, whereas $T=\Psi\sigma\Phi$ for the digit shift $\sigma$.

[R: [Bernstein–Lagarias, *The 3x+1 conjugacy map*, Theorems 3.1, 4.1, Corollaries 3.1a and 5.1](https://websites.umich.edu/~lagarias/doc/bernstein.pdf), [Rozier, *Parity sequences of the 3x+1 map*, §3 and Table 3](https://arxiv.org/abs/1805.00133), [Dossier #28](./conway-frontier-and-tree-automorphism.md) §122.4] The classical conjugacy notation often calls our inverse $\Phi$. A permutation and its inverse have identical cycles as sets. **Priority (Stage 2, `E4`).** Bernstein–Lagarias prove $\operatorname{ord}(\Phi_n)=2^{n-4}$ for $n\ge6$ (Corollary 3.1a) and the inert-implies-stable criterion for every $ax+b$ map from cycle length $\ge4$ (Theorem 4.1, via Corollary 5.1). [Dossier #28](./conway-frontier-and-tree-automorphism.md) §122.4 already contains the doubling test. The doubling test (20) below restates these uniformly and sharpens the length hypothesis to $\ge2$ (to even length for $5,+1$). The orders for $3,-1$, $3,+5$ and $5,+1$ are concrete instances.

**Proposition 134.1 [P].** For a tree map $F$ let $p_F(w)=[F(w)]_j$ for the canonical $j$-bit input, and $\sigma_j(F)=\bigoplus_{|w|=j}p_F(w)$. An input extension digit $b$ goes to $b\oplus p_F(w)$. Composition adds the switch bits after transporting the argument, hence $\sigma_j$ is a character. On level $t$ lifting the permutation of the parents contributes its sign squared. Therefore
\[
                       \operatorname{sgn}(F_t)=(-1)^{\sigma_{t-1}(F)}. \tag{18}
\]
There is **no quotient by the preceding sign**. In particular $\Phi$ and $\Psi$ have identical signatures.

[P] Follow a cycle $B$ of length $l$ at depth $t$. After $l$ steps the extension bit has gained $\oplus_{w\in B}p_F(w)$. If zero, each initial extension gives a distinct cycle of length $l$. If one there is one cycle of length $2l$. Starting at the root proves all lengths are powers of two. Thus the maximum length is the order $2^{e(t)}$, and with $N_{t,j}$ the number of cycles of length $2^j$, $D_{t,j}$ those that double,
\[
 N_{t+1,j}=2(N_{t,j}-D_{t,j})+D_{t,j-1},\qquad
 \#\operatorname{Fix}(\Phi_t^{2^r})=\sum_{j\le r}2^j N_{t,j}.      \tag{19}
\]
Use zero at negative indices. Equations (17),(19) specify the actual cycles at arbitrary depth, including in characteristic two, by transporting a starting extension along the parent. More generally the return permutation on $b$ additional bits is the ordered composition of the $b$-bit sections (17) around $B$. Each cycle of length $h$ of that return gives one cycle of length $hl$. This is an exact finite recursion, with a closed formula below for the integer maximum.

[P] For integers let $c=(a+d)/2$, $b=(a-1)/2$. Translation by one has all signatures one by its single carry vertex. Multiplication by odd $a$ has sections $y\mapsto ay$ and $y\mapsto ay+b$. Hence its root signature is zero, all later ones $b\bmod2$. This formula extends to any odd binary unit by reduction. The two sections of $\Phi$ are $\Phi$ and $\Phi\circ(y\mapsto ay+c)$. Thus $\sigma_0=0,\sigma_1=c,\sigma_{j\ge2}=c+b$ modulo two. In the polynomial case translation has no signatures except the constant bit at the root. Multiplication by $1+z$ has sections differing by translation by 1, so just its depth-one signature is nonzero. The odd section of $\Phi$ composes it with $(1+z)y+1$. This proves the table.

| [P] law | $\sigma_0,\sigma_1,\sigma_2,\ldots$ | order from the stated base |
|---|---|---|
| $3,+1$ | $0,0,1,1,\ldots$ | $2^{t-4}$ for $t\ge6$ |
| $3,-1$ | $0,1,0,0,\ldots$ | $2^{t-5}$ for $t\ge10$ (already from $t=9$, `M1`) |
| $3,+5$ | $0,0,1,1,\ldots$ | $2^{t-5}$ for $t\ge10$ (already from $t=9$, `M1`) |
| $5,+1$ | $0,1,1,1,\ldots$ | $2^{t-3}$ for $t\ge4$ |
| carry-free | $0,1,1,0,0,\ldots$ | (17),(19), §8 and Appendix B |

[P][C] For the order column one more doubling test is useful. When $B$ doubles, the new cycle visits both children of every $w$. Its switch sum is the sum of the first-level signatures of the parent sections. In the integer case this is
\[
                     1+cl+b\sum_{w\in B}\mathrm{wt}(w)\pmod2.      \tag{20}
\]
Indeed the translations $T^t w$ contribute the triggering one, and the weights of $\Phi_t w$ run over the same vertices. The sum of weights in the doubled cycle is $l\bmod2$. It follows that two consecutive doublings starting at length at least 2 force doubling forever for the tripling laws, and a single doubling from even length suffices for $5,+1$. [C] The maximum lengths at the indicated base and next two levels are $4,8,16$ for $3,+1$, $32,64,128$ for each of $3,-1$ and $3,+5$, and $2,4,8$ for $5,+1$. [P] No cycle can more than double per step, so some cycle realizes each entire run, proving the formulas. At a singleton for $a=3$ even two doublings cannot persist since the intermediate pair has odd total weight. For $5,+1$ a singleton doubling cannot immediately double again by (20). Thus the permanent-doubling test used in the census is exact. For the carry-free law the next test after a doubling is $l+\sum\mathrm{wt}(w)$ modulo two, with the translation term absent. Three consecutive doublings from even length are impossible.

### Orbit closures and periodicity

**Theorem 134.2 [P].** For a boundary point let $l_t$ be the length of its projected cycle. Its orbit closure is exactly the inverse limit of those cycles, with the action of addition by one on $\varprojlim\mathbb Z/l_t$. Indeed align residue zero with the point. Projection respects the time index and every compatible cylinder is hit. A bounded sequence $l_t$ stabilizes, giving a periodic point of precisely that period. Otherwise the system on the closure is the binary adding machine, since the powers of two are cofinal. Each closure is minimal and uniquely ergodic, the invariant measure being uniform on every finite cycle. Every point returns arbitrarily close, so there is no nonempty wandering open set. An infinite orbit as a countable point set has Haar mass zero. A measurable wandering set of positive Haar measure is impossible since its infinitely many disjoint translates would all have the same positive mass.

[P] The closure has Haar measure $\lim l_t/2^t$, positive exactly for eventual unbroken doubling, and in that case is a finite union of balls. Its Hausdorff dimension is $\liminf t^{-1}\log l_t$, its upper box dimension the corresponding limsup. Indeed there are exactly $l_t$ occupied balls and the invariant probability assigns $1/l_t$ to each, proving the lower bound by summing over any sufficiently fine ball cover and the upper bound by the level covers. For tripling every infinite orbit whose closure is not open has upper box dimension at most $1/2$ by (20), since eventually consecutive doublings are forbidden. For $5,+1$ every infinite orbit has open closure and every finite period is 1 or 2. For the carry-free rule all closures have Haar measure zero.

[P] No law is ergodic for Haar or uniquely ergodic on the whole boundary. Valuation strata are invariant because $\Phi(\pi x)=\pi\Phi(x)$, and 0 is fixed. The same failure persists on the complement of the periodic points once Haar nullity is known. Restrict and normalize Haar on two disjoint positive-measure valuation strata. Distinct integer maximum cycles carry positive proportions $1/16,1/32,1/32,1/8$ respectively *per longest cycle*. This gives giant cycles in the sense of positive linear size, not a transitive action.

[C] At depth 26 the proportions of **all** points already certified to lie in open adding-machine components are respectively
\[
          (66032510,\ 65014084,\ 65298000,\ 67108544)/67108864 .
\]
These count vertices satisfying the permanent-doubling criterion at that level. [H] They do not by themselves establish full measure for the tripling open components. (Stage 2, `M7`.) These are vertices on permanently doubling cycles. Each such cycle has positive linear size, but together they do not form one transitive giant cycle. In percentages the four counts are 98.396 %, 96.879 %, 97.302 % and 99.9995 %.


## 7. How large can the periodic set be?

### 7.1 A uniform hole, including characteristic two

[P] We include the section argument to establish Haar nullity without presupposing dimension zero. This specializes the exponent argument of [Dossier #28](./conway-frontier-and-tree-automorphism.md) §122.6. For tripling take words in $\Phi$, the multiplier $M(x)=3x$, and the translation $t(x)=x+1$ and inverses. In the carry-free case take $M(x)=(1+z)x$ and $t(x)=x+1$ with polynomial addition. In either case a section of a word has the same signed exponent $K$ of $\Phi$, by §6. In the ring $\mathbb F_2[q,q^{-1}]$ record each translation letter by $q^j$ in $X$, each multiplier letter by $q^j$ in $Y$, where $j$ is the running exponent before that letter in order of action. Set $u=q-1$, $P_K=(q^K-1)/u$. Subscripts refer to the two section words.

[P] For a word fixing the first level,
\[
 Y_0+Y_1=P_K,\quad X=u(Y_0-Y),\quad
 X_0+X_1=
 \begin{cases} X+Y+cP_K &\text{integers},\\ Y+P_K &\text{carry-free}.\end{cases} \tag{21}
\]
Each multiplier appears on both branches and each coding letter emits a multiplier on the odd branch at the lower of its two exponent heights, including for inverses. The sum of the latter monomials telescopes to $P_K$. Tracking the current bit times $q^j$ along the path from 0 gives the middle equality. Translation letters flip the bit and each change of height with bit one contributes $u$ times the corresponding extra multiplier. Both endpoint values vanish. A multiplier contributes one translation between its two sections, a coding letter contributes $c$ or 1, and a translation contributes once in the integer case and zero times in characteristic two. This proves the final equality.

[P] At depth $3r$ of trivial action, $X,Y,P_K$ are all divisible by $u^r$. Induct from $r=0$. Work modulo $u^{r+1}$. At depth $3r+1$ the middle identity gives $X=0$ using also the induction hypothesis on the word itself. At depth $3r+2$ both sections have $X_i=0$, giving $Y=cP_K$ or $Y=P_K$. At depth $3r+3$ the two sections give equal $Y_i$, hence $P_K=0$ and all three vanish. Since the $u$-valuation of $P_{2^m}$ is $2^m-1$ by Frobenius, no section of $\Phi^{2^m}$ can be the identity to depth $3\cdot2^m$. In particular the carry-free map has infinite order and $2^{e(t)}> \lfloor t/3\rfloor$.

[C][P] For $5,+1$ the only possible periods divide two. A section of $\Psi^2$ is of the form $c'+s'\Psi(b'+s\Psi(x))$ with $s,s'$ powers of $5^{-1}$. Modulo 32 the replay tests all $32\cdot8$ possibilities for $b'$ arbitrary and $s\equiv1\bmod4$. None of the inner functions equals the affine function through its values at 0 and 1. Thus there is a hole within five levels.

[P] With $h=3\cdot2^m$ in the first cases, or $h=5$ for the square in the last case, every surviving prefix has at most $2^h-1$ surviving extensions of length $h$. The fixed fraction at depth $n$ is at most $(1-2^{-h})^{\lfloor n/h\rfloor}$ and the upper box dimension at most $\log(2^h-1)/h<1$. Since finite periods are powers of two,
\[
             \operatorname{Per}(\Phi)=\bigcup_{m\ge0}\operatorname{Fix}(\Phi^{2^m}),
             \qquad \mu_{\rm Haar}(\operatorname{Per}(\Phi))=0.       \tag{22}
\]
The Hausdorff dimension of the union equals the supremum of the individual dimensions by countable stability, proved by distributing any prescribed cover cost over the countably many sets. The upper bounds for tripling tend to 1, so they do not show the supremum is below 1.

### 7.2 The correlation cost for a fixed power

**Theorem 134.3 [P].** For the four integer maps and fixed $r\ge1$, choose $x_0$ uniformly among $n$-bit fixed words of $\Phi_n^r$, put $x_{i+1}=\Phi_n x_i$ cyclically, and choose $j$ uniformly in $[0,n)$ independently. Pad the words by zero. Let
\[
  X_i=(x_i\mathbin{\mathrm{div}}2^j)\bmod2^l,\quad
  S_i=a^{\mathrm{wt}(x_i\bmod2^j)}\bmod2^l.
\]
Write $S_{-i}$ for the other slopes, $h_n=n^{-1}\log\#\operatorname{Fix}(\Phi_n^r)$ and $K=\lceil\log\log n\rceil$. For $\mathcal L=\{3K^b:b\ge0,\ 3K^{b+1}\le\log n\}$,
\[
 h_n\le\frac1{|\mathcal L|}\sum_{l\in\mathcal L}
              \frac{I(S_i;S_{-i})}{l}
               +O_r\left(\frac{\log\log\log n}{\log\log n}\right). \tag{23}
\]
Here $I$ denotes Shannon mutual information in bits under this sampling law. For $r=1$ the sum vanishes. More generally every coincidence set $\{x:\Phi(x)=v x+c\}$, for fixed binary unit $v$ and $c\in\mathbb Z_2$, has upper box dimension zero with the same error rate, uniformly in $v,c$.

[P] Proof. Use the vector $X$ of all current blocks, $S$ the vector of slopes and $C_{i-1}=\Psi_l(X_i)-S_i X_{i-1}$ in the residue ring. For $j\le n-l$, $C,S$ are functions of the past prefixes by (17). The entire past vector is determined by the first word's past. Conditional on it the block vector is determined by and contains the first word's block. The chain rule, revealing $j$ and these prefixes, gives
\[
              H(X\mid S,C)\ge l h_n-2l^2/n.                       \tag{24}
\]
Each one-bit entropy given its past is counted $l$ times except within $l$ positions of the ends. At incomplete windows the definition of $C$ still ensures the fiber equations.

[P] Let $M(X,S)$ count all vectors $Y$ with the same $S,C$. Fix $X,S_{-i}$. All equations except the distinguished one determine the candidate from $Y_{i-1}$ by going backwards around the cycle using the other unit slopes. Their constants are functions of $X,S_{-i}$. The remaining equation is
\[
      S_i(Y_{i-1}-X_{i-1})=\Psi_l(Y_i)-\Psi_l(X_i).
\]
For $v_2(Y_{i-1}-X_{i-1})=q<l$ this specifies at most one residue for $S_i\bmod2^{l-q}$. The group $V=\langle a\bmod 2^l\rangle$ has size $2^{l-2}$ for $l\ge3$ by squaring. Under uniform $S_i$ each possibility has probability $\le4\,2^{q-l}$. There are $2^{l-q-1}$ choices in this shell, so $\mathbb E_{\mathrm{Unif}(V)}M\le 1+2l$ pointwise in the fixed data.

[P] Put $E=\{X_i\ne0\}$, $p=\Pr(E)$. For a fixed word the first one of a nonempty window can be charged at most $l$ times, with the same prior slope. At one positions the slopes traverse $V$ cyclically. Thus $\Pr(S_i=s,E)\le l(1/|V|+1/n)$. On $E$ compare the actual conditional joint law $P$ with $R=P_{X,S_{-i}}\times\mathrm{Unif}(V)$. Jensen applied to $MR/P$ gives
\[
 \mathbb E_P\log M\le\log(1+2l)+D(P\Vert R)
 \le\log(1+2l)+I(S_i;X,S_{-i}\mid E=1)+\log(2l/p).
\]
The last term uses the maximum density of the slope marginal. On $E^c$ one coordinate is zero and the others are determined given $S,C$. Revealing the event costs at most one bit. Weighting the mutual information by $p$ costs at most the unconditional mutual information since $E$ is a function of $X$. This covers $p=0$ by omission. Hence
\[
 H(X\mid S,C)\le I(S_i;S_{-i})+I(X;S)+O(\log l).                 \tag{25}
\]

[P] Write $A_l=H(X)$ at length $l$. In a length-$Kl$ vector reveal the initial slopes at precision $l$ for at most $rl$ bits. Given previous blocks, each updated slope is known from counts. The law shifted by $bl$ time positions differs from the mixture in total variation at most $bl/n$ by overlap. Conditional entropy on an alphabet of size $2^{rl}$ changes by at most $1+rl\cdot bl/n$ by splitting off the common distribution and revealing the split. Consequently
\[
          A_{Kl}\le rl+K\{H(X\mid S)+1+rKl^2/n\}.
\]
Combine this with (24)–(25) and $I(X;S)=A_l-H(X\mid S)$. The difference $A_l/l-A_{Kl}/(Kl)$ telescopes over $\mathcal L$ to at most $r$. Average the remaining errors $O_r(1/K+\log l/l+Kl/n)$, using geometric growth of $l$ and $|\mathcal L|\asymp\log\log n/\log\log\log n$. This proves (23).

[P] For the affine assertion use pairs $(x,z)$ with $z=\Phi_n(x)=v x+c\bmod2^n$. If there are no words at some depth the assertion is immediate. Use the block vector $(X,Z)$, slope $S=a^{\mathrm{wt}(z_{<j})}$ and constants $e=Z-vX$, $C=\Psi_l(Z)-SX$. They are determined by prefixes at complete windows, and $e$ is determined by the two current blocks alone. When $S$ is randomized and the pair fixed, a candidate $Y$ must have second block $vY+e$, so the same shell calculation applies. The nonempty event uses $Z$, and at $Z=0$ the first block is fixed by $e$. The only slope update uses the bits of $Z$. The proof with two block coordinates and a single slope now has no mutual information term with other slopes. This proves the uniform bound on finite counts, hence the dimension assertion by cylinder covers. ∎

[H] For a general power the desired zero dimension would follow if the averaged slope-information term in (23) tended to zero. [P] Cyclic visitation in each coordinate does not imply this. For example two identical uniform group elements have mutual information $\log|V|$. Even the sample includes shorter cycles. The carry-free slope group has order only $2^{\lceil\log l\rceil}$ modulo $z^l$ by Frobenius, invalidating the bounded-index shell argument.


## 8. Carry-free orbit complexity

**Theorem 134.4 [P].** For the conditional carry-free law,
\[
 e(t)\le t/2+O(\log^*t),\qquad
 c(\Phi_t)\ge 2^{t/2-O(\log^*t)},\qquad
 \overline{\dim}_{B}\overline{\{\Phi^n x:n\ge0\}}\le1/2.
\]
Here $\log^*$ counts iterations of the binary logarithm to reach a value at most one. Combined with §7.1 this excludes finite order and a giant cycle.

[P] Iterate $\Psi$, which visits the same finite cycles. Regard digit $i$ along a trajectory as a function of time $n\ge0$. Periodic binary functions of period dividing $2^e$ have basis $\binom nj\bmod2$ for $0\le j<2^e$. Indeed $(1+u)^n=\prod_{b:n_b=1}(1+u^{2^b})$ in characteristic two, so these are the squarefree monomials in the time bits. Products take bitwise OR of indices, and the forward difference lowers the binomial index by one by Pascal's rule. Give a constant or zero function index degree zero. Let $d_i$ be the largest index degree up to digit $i$, maximized over initial points. The order at precision $i+1$ is $B(d_i)$, the least power of two strictly exceeding $d_i$.

[P] The inverse bit is $b_i+h_i$. By (17) or the expansion in §9, terms of $h_i$ using $b_{i-1}$ have at most one other factor. All others involve only digits through $i-2$. Thus $\Delta x_i=h_i(x_{<i})$ gives $d_0=0$, $d_1\le1$ and
\[
 d_i\le\min\{B(d_{i-1}),\ \max(1+d_{i-1}+d_{i-2},B(d_{i-2}))\}. \tag{26}
\]
The first bound uses closure of indices below a power of two under OR. The second uses the sum bound on OR for the terms containing $i-1$. Both bounds accommodate the previous maximum by the first bound one step earlier.

[P] Seed $i=1,M=1$ with $d_i\le M,d_{i+1}\le2M$, $M$ a power of two. For $0\le r<M$,
\[
 d_{i+1+2r}\le 2^{r+1}M,\qquad
 d_{i+2+2r}\le(2^{r+2}-1)M+r+1.
\]
For the second estimate add the first and the preceding second bound plus one, using $d_i\le M$ at $r=0$. The other term in the maximum of (26) is at most $2^{r+1}M$. For $r+1<M$ the second estimate is strictly below $2^{r+2}M$, yielding the next first estimate. At $r=M-1$ the second estimate equals $2^{M+1}M$. Thus the next seed is $(i+2M,2^{M+1}M)$, with its following bound by (26). At seed number $j$ starting at zero, $\log M=(i-1)/2+j$. Since the seed magnitudes grow at least by exponentiation, $j=O(\log^*t)$ for seeds started by digit $t-1$ (apart from the first seed, use $2M_{\rm previous}\le t$). The two bounds between seeds prove the order estimate. Sum the cycle lengths and apply the orbit-cover formula of §6 for the other conclusions. ∎

[C] The sequence $e(1),\ldots,e(30)$ for this rule appears in Appendix B. [H] The observed near-half slope at these depths supplies no matching asymptotic lower bound. The section recursion is an exact order algorithm for arbitrary $t$. A scalar closed form for every carry-free order remains open here.

## 9. Boolean portraits

[P] Coordinates are indexed from zero. Write $\Phi(x)_k=x_k+g_k(x_{<k})$ and $\Psi(b)_k=b_k+h_k(b_{<k})$ in $\mathbb F_2$. Composition gives $h_k=g_k\circ\Psi_k$, so the weights agree. For a Boolean function the ANF coefficient on a set $S$ is the sum modulo two over inputs supported on $S$. This follows by summing monomials, since proper subsets occur an even number of times. In particular the full coefficient of either portrait is $\sigma_k(\Phi)$, by (18) exactly the exponent of the sign at level $k+1$. A law in terms of the ratio of consecutive signs would fail, for instance from level 3 to level 4 for $3,+1$.

**Theorem 134.5 [P].** Assign degree $-1$ to the zero polynomial for tabulation. The complete list for $k\ge1$ is

| law | $\deg g_k$ | $\deg h_k$ |
|---|---:|---:|
| $3,+1$ or $3,+5$ | $-1$ at 1, otherwise $k$ | same |
| $3,-1$ | $\max(1,k-1)$ | same |
| $5,+1$ | $k$ | $k$ |
| carry-free | $k-\max\{r\ge0:2^r+r\le k\}$ | $1+\lfloor k/2\rfloor$ |

[P] The degree of the full $t$-bit vector is the maximum of 1 and the listed degree at $k=t-1$ for $t\ge2$, and 1 at $t=1$, by monotonicity of the formulas. All integer entries except the tripling minus law follow from §6 and the vanishing constant at the origin. For that law $k=1,2$ give $g_1=x_0$, $g_2=x_0+x_1$, $h_1=b_0$, $h_2=b_1$ by substitution. For $k\ge3$ the full coefficient vanishes. Omit variable 1. The sum over this subcube consists of inputs $4y,1+4y$. The two forward sections are $\Phi(y),\Phi(9y+1)$ since 1 is fixed by the minus shortcut. The inverse sections are $\Psi(y),-2/3+\Psi(y)/3$ since $\Psi(1+4y)=1/3+(4/3)\Psi(y)$. At depth $k-2\ge1$ equal coding signatures cancel. The remaining affine signature for $sy+C$ is $C+(s-1)/2\bmod2$, equal to one in both cases. This proves the codimension-one assertion.

### 9.1 The inverse in characteristic two

[P] Let $e_s$ be the elementary squarefree symmetric polynomial of degree $s$ and write $s\preceq d$ for bitwise inclusion. The contribution of bit $i$ to (17) is
\[
 \frac{b_i z^i}{1+z}\prod_{j<i}\left(1+\frac{z b_j}{1+z}\right).
\]
Selecting $s$ earlier bits gives coefficient $[z^{k-i-s}](1+z)^{-s-1}=\binom{k-i}{s}\bmod2$. Consequently
\[
 h_k=\bigoplus_{i<k} b_i\!\bigoplus_{s\preceq k-i}e_s(b_0,\ldots,b_{i-1}),\qquad
 A_k=\#\text{terms}(h_k)=\sum_{i<k}\sum_{s\preceq k-i}\binom is.    \tag{27}
\]
Terms are distinct by their largest input index. The maximum $s$ is $\lfloor k/2\rfloor$ using $i=\lceil k/2\rceil$ for $k\ge2$ and the single linear term for $k=1$.

**Proposition 134.6 [P].** With $F_0=0,F_1=1$ Fibonacci numbers and $\varphi=(1+\sqrt5)/2$,
\[
 \frac{A_k}{F_{k+1}}\longrightarrow
             \prod_{j\ge0}(1+\varphi^{-2^j}/2).
\]
In particular the monomial density has order $(\varphi/2)^k$. To prove this include the diagonal term and set $m=k-i-s$. The bit condition says $m$ and $s$ have no common one. Then $A_k+1=\sum_{m=0}^k\sum_{s\ \&\ m=0}\binom{k-m-s}{s}$, with impossible terms zero. For fixed $m$ this selects a fraction $2^{-\mathrm{wt}(m)}$ of classes modulo a fixed power of two exceeding $m$. For $P_n(u)=\sum_s\binom{n-s}s u^s$ the recursion is $P_n=P_{n-1}+uP_{n-2}$ with $P_0=P_1=1$. At 1 the value is $F_{n+1}$. For every other root of unity both characteristic roots have modulus $<\varphi$, since equality in $|r|^2\le |r|+1$ would require $r,u,r^2$ to have identical arguments. Finite character inversion gives the claimed fraction asymptotically. The contribution divided by $F_{k+1}$ is dominated by $O(\varphi^{-m})$ by the Fibonacci recursion or its elementary root formula. Sum and expand the convergent binary product. ∎ (Stage 2, `M5`.) Convergence is slow and oscillating, because roots of unity near 1 have characteristic roots of modulus close to $\varphi$. The ratio still differs from its limit by $3\cdot10^{-5}$ at $k=1600$, and by $7\cdot10^{-16}$ at $k=51200$.

### 9.2 The forward degree in characteristic two

[P] Put $U_h=2^h+h-1$. If $r$ bits in a $k$-variable monomial are missing, with missing set $D$, the coefficient in $g_k$ is
\[
         \sum_{b<2^k} h_k(b)\prod_{j\in D}(1+\Psi(b)_j)
                  \pmod2.                                      \tag{28}
\]
Indeed change variables $x=\Psi_k(b)$ in the subcube sum, padding $b$ by a zero at $k$. For nonzero contribution some product must cover all $k$ variables, using at most $r+1$ nonconstant terms with distinct output indices $J\le k$. A term of output $J$ with largest input $i$ has degree at most $1+J-i$ by (27), including the diagonal. Equality gives every choice of $J-i$ lower variables once.

[P] Order the selected terms by decreasing largest input $i_l$ (allow ties). Write $L_h$ for the sum of degrees of the first $h$. Coverage forces $i_l\ge k-1-L_{l-1}$ since only earlier terms can cover larger indices. Distinct outputs have $\sum_{l\le h}J_l\le hk-h(h-1)/2$. Hence
\[
              L_h\le2h-h(h-1)/2+\sum_{l=1}^h L_{l-1}\le U_h
\]
by induction from $U_0=0$. Therefore $k\le U_{r+1}$. At $k=U_{r+1}$ take $D=\{k-1,\ldots,k-r\}$. Equality forces all partial equalities above. Thus $J_l=k+1-l$, $i_l=k-1-U_{l-1}$, and there are no repeated variables. The terms must cover the consecutive blocks $[k-U_l,k-U_{l-1})$ because later terms cannot reach them. Each is present exactly once at equality degree. This gives a unique covering product and an odd coefficient. At intermediate $U_r<k\le U_{r+1}$ work backwards from the right endpoint. The full coordinate $f_{k+1}=f_k\circ T$ can increase degree by at most one since $T_i=x_{i+1}+x_0 x_i$ and all nonlinear terms use the same $x_0$. This forces degree at least $k-r$, matching the upper bound. At $k=1$ check $g_1=x_0$ separately. This completes Theorem 134.5. ∎

### 9.3 Walsh, trails and annihilators

[P] For $f$ on $k$ bits let $W_f(u)=\sum_x(-1)^{f(x)+u\cdot x}$. Optimizing the affine constant gives $\mathrm{NL}(f)=2^{k-1}-\max_u|W_f(u)|/2$. Orthogonality gives $\sum W_f^2=2^{2k}$ and thus the bent upper bound $2^{k-1}-2^{k/2-1}$. Equality would require constant modulus and hence even $k$. Adjoining the diagonal variable doubles the portrait nonlinearity for that coordinate on $k+1$ bits. The minimum nonlinearity over nonzero output masks of the whole permutation is zero, due to the unchanged lowest bit.

[P] For the two tripling signs $\Phi_-(x)=\Phi_+(-x)$ by induction on the shortcut, hence $\Psi_-=-\Psi_+$. At digit $k$ negation flips the digit precisely if the lower residue is nonzero. It follows that
\[
 h_k^-=h_k^++1_{\{b\ne0\}},\qquad W_{h_k^-}(u)=2-W_{h_k^+}(u).
\]
The inverse nonlinearities differ by exactly one for $k\ge2$. Complementation preserves distance to the affine code and a single flip changes that distance by at most one. All affine words have even weight for $k\ge2$, so the parities of the distances are different. This is an all-depth separator even though sign reflection conjugates the underlying shortcut maps.

[P] For either permutation $F$ take the top-bit difference $d=2^{t-1}$. Then $F(x\oplus d)=F(x)\oplus d$ identically. Thus XOR differential uniformity is exactly $2^t$, the worst possible. More generally a difference of valuation $j$ forces the same first differing bit in the output for every iteration. Under the convention of minimum scalar algebraic immunity over nonzero masks the answer is exactly 1 (all masks are balanced and the first bit is linear). Under the convention of a polynomial relation on the graph it is again 1 by $y_0+x_0=0$. Neither claim determines the scalar immunity of an isolated portrait. For that statistic the replay uses the minimum degree of a nonzero annihilator of $f$ or $1+f$, i.e. the first deficient evaluation rank on one of the two level sets. The bound $\lceil k/2\rceil$ follows by putting the monomials up to that degree against the smaller level set. [C] Both scalar tests are run through $k=11$ and the spectra, weights and ANF counts through $k=22$ are in Appendix C. [H] No all-depth scalar immunity law or integer monomial-density limit is inferred.


---

# III. Referee report, controls and reproducibility

## 10. Gate 0

### 10.1 What the two candidate global implications actually encode

[P] A divergent integer orbit supplies first passages through every high threshold. A sequence of superquadratic terminating records supplies finite first-passage words with the exact divisibility (1), a small positive representative, a prescribed real inequality and a successful endpoint. Any profile with $t=O(\log X)$ and linear log gain above the model optimum has an exponential **model** cost exceeding the offered starting entropy. This follows for the slope from $I\ge g$. More explicitly, for an actual threshold $X^{2+\epsilon}$, (1) writes the height as the sum of the initial term and at most $t$ weighted suffix terms. Either the prefix slope exceeds $X^{1+\epsilon/2}$ or some suffix slope exceeds $X^{2+\epsilon/2}$ for $t=O(\log X)$ and large $X$. A fair union bound over those subintervals beats $X$ trials by a power. A single actual high word need not distribute like those trials.

[P] A cycle or escaping start also supplies $\Phi(n)$ with $\Psi(\Phi(n))$ a positive eventually-zero binary input. For a shortcut cycle of length $t$ it supplies $(2^t-3^s)n=Q(w)$. Its itinerary is shift-periodic. There is no corresponding requirement that iterating the **coding permutation** returns to $n$. For example $1$ is on a shortcut cycle and $\Phi(1)=-1/3$, $\Phi(-1/3)=1$, by summing the alternating parity sequence and using $T(-1/3)=0$. More decisively, for $3,-1$ the shortcut fixes 1 while the coding sends 1 to $-1$ and is not fixed there. [C][P] The odd residues for $3,-1$ form one 4-cycle at depth 3, so no nonzero point has coding period dividing 2, by removing leading zero digits. For $3,+5$ the count of fixed points is 8 at both depths 4 and 5, hence there are no odd fixed rays and the only infinite fixed point is zero. The same test at depths 1 and 2 applies to $3,-1$, $5,+1$ and the carry-free law. [R: [Rozier, Table 3 and Conjecture 4](https://arxiv.org/pdf/1805.00133#page=17)] The standard map also has the rational two-cycle $(-1/5,5/7)$. Exhaustiveness of the small rational list is a conjecture.

[P] The most direct failure of the candidate global argument is that the class of probes is too large. Finite parity, order and high Boolean degree all coexist with failure of termination. The sharp variance threshold gives a positive **lower** hit test, whereas exclusion of a single bad word needs an upper hit count below one or a separate integer obstruction. Neither engine has the required margin toward the frozen target.

### 10.2 The five controls

[C] Each common-horizon comparison below runs **all** starts from 1 to 65,536. The peak includes time zero and all iterates through the indicated clock, even after a first visit to 1. For polynomials the positive integer label is the binary coefficient encoding. The full numbers underlying the short table follow it.

| [C] law | $M_{16}\ge2^{24}$ | $M_{80}>n^2$ | hit 1 by 80 | first highest start | first highest ratio start |
|---|---:|---:|---:|---:|---:|
| $3,+1$ | 1 | 9 | 41788 | 60975 | 27 |
| $3,-1$ | 0 | 0 | 20080 | 28161 | 1 |
| $3,+5$ | 1 | 12 | 8381 | 65123 | 3 |
| $5,+1$ | 7122 | 35972 | 704 | 39381 | 39381 |
| carry-free | 0 | 0 | 65536 | 65536 | 1 |
| one edit at 7 | 1 | 9 | 30788 | 60975 | 27 |

[C] The following rows include the highest observed peak among starts hitting 1 by 80. They also illustrate why a finite censoring time must be recorded.

~~~text
# law peaks16>=2^24 peaks80>n^2 reach1<=80 bestN peak ratioN peak reachedN peak
3+1 1 9 41788 60975 296639576 27 4616 52383 6451514
3-1 0 0 20080 28161 195046228 1 1 32609 11435824
3+5 1 12 8381 65123 5069529904 3 76 16379 4782964
5+1 7122 35972 704 39381 452075542925683161458 39381 452075542925683161458 45897 68392448
cf 0 0 65536 65536 65536 1 1 65536 65536
edit7 1 9 30788 60975 296639576 27 4616 52383 6451514
~~~

* **[P][C] Reflection.** $3,-1$ has positive cycles through 5 and 17 of shortcut lengths 3 and 11. Negation gives input composition, not conjugacy of the codes. The depth-2 order already separates the signs. The gain functional and (6) are shared. A real sign change affects the correction term in (1) but leaves the height surplus of §3.2 intact.
* **[P][C] Translation parameter.** For odd $d$, $T_{a,d}(dx)=dT_{a,1}(x)$ over the binary integers. Thus $\Phi_{a,d}(x)=\Phi_{a,1}(x/d)$ and $\Psi_{a,d}=d\Psi_{a,1}$. $3,+5$ has the 27-step cycle through 187. Its sign sequence agrees with $3,+1$, yet level 4 has 11 cycles instead of 13. At $k=4$ the inverse term counts are 8 for $3,+5$ and 10 for $3,+1$. Passing from $d=5$ to 1 divides the cycle into rationals. It does not put them on the positive integer lattice.
* **[P][C] Positive drift.** $5,+1$ has 7-step cycles through 13 and 17. Its sign eventually matches that of $3,+1$ although its drift and order differ. The fractional moment contraction used in (13) fails for every positive moment by Jensen. No censoring failure at time 80 is called divergence.
* **[P][C] No carries.** The parity permutation still exists and has infinite order, yet a polynomial step cannot raise the degree. For a nonzero odd polynomial the top term persists and the branch remains nonzero, while even division lowers degree. In particular there is no unbounded polynomial trajectory for this control. Integer translations contribute the root-translation term of (20), which is absent here. Formula (27) explicitly uses the absence of carries.
* **[P][C] Sparse edits.** Replacing $d(7)$ by 7 gives $7\to14\to7$. The last control row shows a changed terminal count despite identical displayed peak counts. For an escaping example start at 7 and along the resulting ray use $d=1$ on $x\equiv3\bmod4$ and $d=7$ on $x\equiv1\bmod4$, leaving all other sources unchanged. The next input is odd and at least $3x/2$, so at most $O(\log X)$ sources through $X$ are edited. The replay checks 256 steps. Even a finite prescribed set of low coding levels can be protected against a different cycle insertion. Given $t\ge2$ take arbitrarily large odd $n$ with $-3n\equiv1\bmod2^t$ and the **constant** offset $d=(2^t-3)n$. Then $T_{3,d}n=2^{t-1}n$ and halving closes the cycle. Since $d\equiv1\bmod2^t$, (17) gives exactly the standard coding through depth $t$. In the sparse examples the rule is not presumed to define a compatible tree permutation.

[P] Another distinction is stability of *fixed-length* trajectory samples under a sparse intervention. For fixed $m$, before the first edited step an unedited trajectory starting below $X$ stays below $C_m X$. Each edited vertex there has at most $2^j$ unedited preimages at time $j$. The affected fraction through $m$ is $O_m(\log(2X)/X)$. Thus locally negligible edits can be dense on the very orbit that matters.

### 10.3 Theorem M audit and route decisions

[R: [`../autopsies/wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md), Theorem M and extended table; [`../../docs/STATUS.md`](../../docs/STATUS.md) Tests 76 and 93; [Dossier #22](./higher-degree-number-fields-and-quantum-trees.md) (Continent 111); [Dossier #29](./ramsey-posets-and-affine-ggt.md) (Continent 126); [Dossier #32](./coalescence-and-entire-dynamics.md) final audit] The rows use the project's barrier taxonomy. [P] Each verdict below concerns the sufficiency of the specific implications tested.

| Class | [P] Check and consequence |
|---|---|
| F0 | Arbitrary periodically affine systems need neither the same moment identity nor the same coding. The claimed margin concerns only the stated laws. |
| F1 | The coding permutation's signs, periods and inverse Walsh law genuinely distinguish input reflection. These invariants concern the whole tree. No closed positive-input test removes the reflected negative cycles, and the $+5$ control shares the leading degree and drift. |
| F2 | A change only at 7 breaks terminal membership and leaves fixed-horizon asymptotics unchanged. |
| F3 | Offsets restricted to the two values 1 and 7 can steer the odd ray. The fixed-$d$ formula (1) is the exact lost hypothesis. |
| F4 | (Uses D where positivity is invoked; flagged, `E1`.) The integer starts are Haar null. Density one of logarithmic scales and a positive lower frequency in each thick cylinder still allow an exceptional orbit. |
| F5a | The $187/5$ rational cycle and the varying-offset theorem retain the arithmetic branches while losing integrality. The missing constraint is the full numerator divisibility. |
| F5b | Fixed-list estimates in §4 are used only after fixing mesh and tail tolerances. Equation (23) is at fixed power. Neither estimate is uniform over all growing periods. |
| F6 | Counting components of the coding automorphism does not count shortcut basins. Requiring every peak word to attach to 1 without further evidence would assume the sought outcome. |
| F7 | Parseval counts exactly $NB$. The empty-box construction preserves that value. Even variance of random-set size has the boundary (7). |
| F8 | At $t>\log X$ the short input box cannot put uniform mass on every word. The $5,+1$ drift changes both the maximizing cost and the return bias. |
| F9 | The constant offsets $(2^t-3)n$ constructed above preserve every listed invariant through any specified depth while planting a cycle. The entire infinite code would retain the offset. |
| F10 | The endpoint label in (9) comes from an actual invariant basin and common continuation. Marginal shell hits past the horizon lack this attachment. |
| F11-NF | The two arithmetic places in §4.3 are used with a real linear form and an integral two-variable subspace theorem. No claim about global escape is made from a local or field norm. |
| F12-GGT | A rooted-tree orbit describes residue containment. The additive numerator, the archimedean interval and the terminal path are not recovered from abstract cycle lengths or group distances. |
| F-REC | Distinct high starts may share the same peak. Equations (16) and (11) respectively exploit forced dependence and actual coalescence. The independent product is confined to the model. |
| F-LOC | Local statistics miss the sparse ray. The progression proof keeps a common candidate list until a terminal comparison, while a logarithmic-length suffix in (8) guarantees only a finite visit. |

[P] **Elimination filter.** Discard uncentered energy, uniform transfer from typical weak convergence to the moving tail, uncorrected Poisson exceedances, a sign-only integer test, and any identification of coding periodicity with shortcut periodicity. Retain (5)–(8) for positive excursions and (23) for correlations of iterated coding slopes. None licenses a claim about the truth value of the frozen conjecture.

[H] **Ranked gap ledger.**

1. For fixed $d=1$ on every large scale, obtain a lower-tail or centered variance estimate at the precise short input interval for an exponent beyond $\lambda$. The conditional gain in (7) gives a numerical target. For the full quadratic spectrum the proposed one-variance argument loses too much even at its random benchmark.
2. Establish terminal selection for the surviving isolated hits, or a direct supply of terminating high endpoints with the required backward divisibility. The freedom needed by (9) is absent on a singleton. For an upper bound one must also rule out much later exceptional passages.
3. Control the slope information in (23), or replace the one-random-slope estimate by one tolerating correlated directions. In characteristic two a separate lower order argument would be needed to match (26).

## 11. Verification contract

[C] The Stage-1 replay bundle accompanies the Stage-1 record ([autopsy](../autopsies/wave117b-c133-peak-extremes-and-c134-parity-dynamics.md)). It contains `peak.c`, `energy.c`, `control.c`, `cycles.c`, `anf.c`, `audit.py`, the wrapper `replay.sh` and the manifests `SHA256SUMS` and `OUTPUTS.sha256`. The wrapper expects the Stage-1 manuscript, under its Stage-1 file name, in the parent directory of the bundle. From the bundle directory, run

~~~bash
(ulimit -v 240000 && timeout 12s ./replay.sh)
~~~

[C] (Stage 2.) The replay was rerun in place and from a relocated copy under a path containing a space, invoked from `/`. It passed both times, reproducing all six output digests (`E3`, `M6`).

[C] The replay verifies source and manuscript hashes, rebuilds with GCC for the local x86-64 host with SSSE3, executes with a per-process address-space cap and individual timeouts, compares regenerated tables byte for byte, and checks SHA-256 again. The large memo runs alone. The verification uses no network, auxiliary research files, floating-point trajectory tests or Lean.

* [P][C] `peak.c` holds one 64-bit peak per odd start. Iterate each new odd start until reaching a smaller odd, remembering each first post-odd value, then use the known peak by induction. Intermediate halvings only decrease. For an even start compare the start with the memoized odd part. The initial pair $1,2$ supplies the base case. Finishing all loops proves termination throughout the range. Odd updates use a 128-bit product with checked narrowing. Ratio comparisons cross-multiply below $2^{118}$. A second direct walk checks all winners, starts through 65,536 and every multiple of 8191.
* [P][C] `energy.c` splits into 12-bit segments via (1), counting weights by start. Only low bits of intermediate states are needed and unsigned reductions preserve them. Sliding counts give $N^2 V_Y=N\sum C_j^2-(BY)^2$. The sums of squares fit in 64 bits here by $\sum C_j^2\le B^2Y$ at the listed parameters. The final products use 128 bits. `control.c` uses checked unsigned 128-bit steps for the common finite windows. Even the worst 80-step bound from $2^{16}$ under multiplication by $5/2$ with the additive correction stays below $2^{124}$, leaving room for a checked state update. A separate guard checks each observed peak against $\lfloor(2^{128}-1)/65536^2\rfloor$ before either ratio cross-product.
* [P][C] `cycles.c` builds (17) on two 13-bit pieces with arithmetic reduced modulo $2^{32}$ or $z^{32}$. The inverse of $a$ is lifted by $x\mapsto x(2-ax)$, which squares the error. Polynomial division by $1+z$ uses the factors $1+z^{2^j}$ through shift 16. Even vertices inherit the previous depth. Odd vertices are marked once in a bit set through depth 26. At each such cycle at depth 26, all 16 suffix images for the next four bits are composed in parallel by byte shuffles. The return permutation gives all four descendant histograms by (17). A second use at depth 8 is checked against the direct odd histograms at depths 9–12. Forward iteration independently verifies cycles and the two-doubling criterion through 12. Each histogram has total vertex mass $2^t$.
* [P][C] `anf.c` generates $\Psi$ from its two inverse branches and transports the portrait by the verified permutation. Subset XOR butterflies give Möbius coefficients. Sum and difference butterflies give the integer Walsh transform, checked by squared mass. The annihilator test inserts evaluation rows on both level sets into a binary echelon basis. A missing pivot implies a nonzero polynomial in the kernel. The tests also check the full monomial against (18) at every depth.
* [P][C] `audit.py` uses exact integer and rational arithmetic. Reduce an argument of $\ln$ to $[1,2]$ by powers of two and sum twice the first 30 odd terms in $y=(x-1)/(x+1)$. The remainder is at most $2(1/3)^{61}/(61(1-1/9))<10^{-30}$. The log ratios and displayed algebraic expressions allow $10^{-25}$ slack (denominators $\ln2>1/2$, $a_*>1/8$ and $2-H\ge1$). The optimizing derivative signs are checked away from that slack and both ends of each bisection enclosure truncate identically. For the 5-walk exponents the log inputs are truncated at 22 places, and degree 30 Taylor on $[-1,1]$ with error $\le3/31!$ fits inside $10^{-18}$. For the CDF the degree 36 negative exponential on $[0,2.31]$ costs at most $2.31^{37}/37!$, covered together with the log truncation by $10^{-19}$, separate from the imported $C_W$ interval. The script checks all degree formulas, carry-free term counts, shifted odd-unit variance through 10 and finite examples of the slope estimate.


### 11.1 Exact summary checks

[C] The finite AP rows below are tests of the sampling convention only. Each entry counts hits within 512 steps for $512\le v<1024$ at $r=0,1,3^k-1$. The early-cycle rows use shortcut states and repeat the initial state after the arrow. The slope check varies all slopes in one coordinate at precisions 3, 5 and 7, for four compositions of lengths 1, 2, 4 and 8, on three reference inputs and all integer maps.

~~~text
lambda, duration, variance75 1.5849625007 5.2988027865 1.3175206571
variance opt p, beta 0.975619 1.595566
p39/40 entropy,gain,margin 0.168660 0.007172 0.008660
sublinear beta,exception 1.585283 0.997061
5 theta,beta 0.349081 2.864661
3+1 1 2 -> 1
3-1 5 7 10 -> 5
3-1 17 25 37 55 82 41 61 91 136 68 34 -> 17
3+5 1 4 2 -> 1
3+5 187 283 427 643 967 1453 2182 1091 1639 2461 3694 1847 2773 4162 2081 3124 1562 781 1174 587 883 1327 1993 2992 1496 748 374 -> 187
5+1 1 3 8 4 2 -> 1
5+1 13 33 83 208 104 52 26 -> 13
5+1 17 43 108 54 27 68 34 -> 17
cf 1 -> 1
sparse ray after 256 11685218572104103513506399313700155848471672587
direct cycle & permanent doubling tests through 12 OK
all degrees and cf h term counts OK
odd-unit shifted window variance through 10 OK
AP 1 512 512 512
AP 3 512 512 512
AP 5 512 512 512
AP 7 512 512 512
AP 9 512 512 512
one-slope checks OK
quintuple square nonaffinity 256/256 OK
~~~

[C] SHA-256 of the replayed outputs, also stored in `OUTPUTS.sha256`. The outer manifest `SHA256SUMS` binds this list, the source files, the replay and the manuscript. The manuscript digest is kept outside the manuscript to avoid self-reference.

~~~text
1494a909c6b05ca87ed874a78cbec950969d2f86145a3458ba3b1e95080da4da  anf.out
1fddc5d1e557b8a4826b3a8b418213c7cc734ad6775ee9ad9807b5f45f1e4bd3  audit.out
fb94fd4b045862200ac8efcbfc3419e42a8a08e478e98724e21a505ca30d0491  control.out
36d2eef57fdf06057c798bdd3d491348a8ea9626d887bf58696c5c9fe6fc3973  cycles.out
34dabeff957eccf4d6882d54660132542ac49cd1fcc992e20386fbd5e808d3f6  energy.out
a8a2c45543095a7754d43036b70c37471487b07c88745d1f5219658883e31243  peak.out
~~~

---

# Appendix A · Heights and arithmetic windows

[C] All strict records below use the earliest time of attainment. Each height and each ratio is compared before decimal rendering. The three final columns are downward truncations to four decimal places. The dash is division by $\log 1$. The exact rational entries for the ratio and density are $M/n^2$ and $s/t$ from the integer columns.

~~~text
strict record ratios, each floor to 4 places: type n M t s Gamma t/log2(n) s/t
M 1 2 1 1 2.0000 - 1.0000
G 1 2 1 1 2.0000 - 1.0000
M 3 8 2 2 0.8888 1.2618 1.0000
M 7 26 3 3 0.5306 1.0686 1.0000
M 15 80 4 4 0.3555 1.0238 1.0000
M 27 4616 45 33 6.3319 9.4639 0.7333
G 27 4616 45 33 6.3319 9.4639 0.7333
M 255 6560 8 8 0.1008 1.0007 1.0000
M 447 19682 31 23 0.0985 3.5210 0.7419
M 639 20762 14 12 0.0508 1.5021 0.8571
M 703 125252 48 35 0.2534 5.0754 0.7291
M 1819 638468 28 23 0.1929 2.5856 0.8214
M 4255 3405068 49 37 0.1880 4.0647 0.7551
M 4591 4076810 33 27 0.1934 2.7127 0.8181
M 9663 13557212 26 23 0.1451 1.9640 0.8846
M 20895 25071632 50 38 0.0574 3.4841 0.7600
M 26623 53179010 35 29 0.0750 2.3808 0.8285
M 31911 60506432 43 34 0.0594 2.8739 0.7906
M 60975 296639576 67 50 0.0797 4.2149 0.7462
M 77671 785412368 39 33 0.1301 2.4007 0.8461
M 113383 1241055674 69 52 0.0965 4.1093 0.7536
M 138367 1399161680 39 33 0.0730 2.2836 0.8461
M 159487 8601188876 35 32 0.3381 2.0251 0.9142
M 270271 12324038948 124 88 0.1687 6.8720 0.7096
M 665215 26241642656 83 62 0.0593 4.2908 0.7469
M 704511 28495741760 37 33 0.0574 1.9046 0.8918
M 1042431 45119577824 132 93 0.0415 6.6027 0.7045
M 1212415 69823368404 46 39 0.0475 2.2761 0.8478
M 1441407 75814787186 81 61 0.0364 3.9591 0.7530
M 1875711 77952174848 75 57 0.0221 3.5990 0.7600
M 1988859 78457189112 83 62 0.0198 3.9668 0.7469
M 2643183 95229909242 118 84 0.0136 5.5311 0.7118
M 2684647 176308906472 68 53 0.0244 3.1840 0.7794
M 3041127 311358950810 42 37 0.0336 1.9502 0.8809
M 3873535 429277584788 72 56 0.0286 3.2898 0.7777
M 4637979 659401147466 97 72 0.0306 4.3802 0.7422
M 5656191 1206246808304 98 73 0.0377 4.3688 0.7448
M 6416623 2399998472684 75 59 0.0582 3.3166 0.7866
M 6631675 30171305459816 92 72 0.6860 4.0598 0.7826
M 19638399 153148462601876 199 140 0.3971 8.2139 0.7035
M 38595583 237318849425546 109 83 0.1593 4.3250 0.7614
~~~

[C] Closed dyadic blocks `C` have $X=2^k$ and include $2X$. The partial block `P` ends at 50,000,000. After the type, exponent and size, each of `M` and `G` is followed by first maximizing start, peak, first time, odd count and number of tied starts. The seven count entries use strict thresholds $2^{-2},2^{-1},1,2,4,8,16$ in order. The seven pair entries count odd starts with their first successor in the same interval and both ratios strictly above the threshold. `peak.out` includes the corresponding half-open rows. The last checksum of peak values is the exact sum in hexadecimal.

~~~text
C 0 2 M 1 2 1 1 2 G 1 2 1 1 1 count 2 1 1 0 0 0 0 pair 1 0 0 0 0 0 0
C 1 3 M 3 8 2 2 1 G 3 8 2 2 1 count 2 1 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 2 5 M 7 26 3 3 1 G 7 26 3 3 1 count 2 1 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 3 9 M 15 80 4 4 1 G 15 80 4 4 1 count 2 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 4 17 M 27 4616 45 33 2 G 27 4616 45 33 1 count 2 2 2 2 2 0 0 pair 0 0 0 0 0 0 0
C 5 33 M 41 4616 44 32 6 G 41 4616 44 32 1 count 6 6 6 2 0 0 0 pair 1 1 1 0 0 0 0
C 6 65 M 71 4616 40 29 18 G 71 4616 40 29 1 count 18 7 0 0 0 0 0 pair 3 0 0 0 0 0 0
C 7 129 M 255 6560 8 8 1 G 129 4616 52 36 1 count 1 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 8 257 M 447 19682 31 23 2 G 447 19682 31 23 1 count 0 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 9 513 M 703 125252 48 35 2 G 703 125252 48 35 1 count 1 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 10 1025 M 1819 638468 28 23 3 G 1819 638468 28 23 1 count 0 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 11 2049 M 2155 638468 33 26 13 G 2155 638468 33 26 1 count 0 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 12 4097 M 4591 4076810 33 27 4 G 4591 4076810 33 27 1 count 0 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 13 8193 M 9663 13557212 26 23 2 G 9663 13557212 26 23 1 count 0 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 14 16385 M 31911 60506432 43 34 1 G 26623 53179010 35 29 1 count 0 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 15 32769 M 60975 296639576 67 50 1 G 60975 296639576 67 50 1 count 0 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 16 65537 M 113383 1241055674 69 52 1 G 77671 785412368 39 33 1 count 0 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 17 131073 M 159487 8601188876 35 32 3 G 159487 8601188876 35 32 1 count 1 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 18 262145 M 270271 12324038948 124 88 7 G 270271 12324038948 124 88 1 count 0 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 19 524289 M 1042431 45119577824 132 93 1 G 665215 26241642656 83 62 1 count 0 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 20 1048577 M 1988859 78457189112 83 62 1 G 1212415 69823368404 46 39 1 count 0 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 21 2097153 M 3873535 429277584788 72 56 1 G 3041127 311358950810 42 37 1 count 0 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 22 4194305 M 6631675 30171305459816 92 72 2 G 6631675 30171305459816 92 72 1 count 2 2 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 23 8388609 M 8393215 30171305459816 86 68 11 G 8393215 30171305459816 86 68 1 count 3 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
C 24 16777217 M 19638399 153148462601876 199 140 3 G 19638399 153148462601876 199 140 1 count 1 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
P 25 16445569 M 38595583 237318849425546 109 83 1 G 38595583 237318849425546 109 83 1 count 0 0 0 0 0 0 0 pair 0 0 0 0 0 0 0
total 50000000 records 39 2 sum_hex 0003df3e06a840cca
~~~

[C] In the shell table $L=\log X$, $N=2^t$, $Y=X/4$. The min and max range over all $N$ circular windows of length $Y$. For instance $t=24,s=18,L=6$ gives zero in the specified half-box even though some shorter windows have eleven hits. The tested weights at the extreme end include $t-1,t-2$. Fixed numbers of zeros do not approximate a fixed smaller-than-one density in an asymptotic argument.

~~~text
# t s logX B hits[X/2,X) min max N^2V for Y=X/4
12 9 3 220 0 0 2 2075584
12 9 7 220 3 0 8 32776192
12 11 10 12 0 0 3 8617984
12 10 9 66 4 0 5 21200896
16 12 4 1820 0 0 4 655838976
16 12 10 1820 11 0 17 34301149184
16 15 14 16 1 0 5 5716574208
16 14 13 120 5 0 9 15540158464
20 15 5 15504 2 0 6 197099503616
20 15 12 15504 40 3 31 17606064996352
20 19 18 20 0 0 4 767129812992
20 18 17 190 11 1 13 5906465030144
24 18 6 134596 0 0 11 58491356180480
24 18 15 134596 120 34 106 22173821905666048
24 23 22 24 2 0 5 326283900747776
24 22 21 276 12 1 17 2336198940950528
~~~

# Appendix B · Complete cycle spectra

[C] For each law and depth, $c$ counts cycles, $e$ gives **both** order and longest length as $2^e$, followed by the sign. The next two integers count all vertices and odd vertices lying on already permanently doubling cycles at this level. Dashes mean that the supplementary count was not taken at the four extra return levels. Each remaining vector is $(N_{t,0},\ldots,N_{t,e})$, with zero entries retained. The spectra apply identically to the inverses.

~~~text
# law t cycles e sign stable oddstable histogram[j=0..e]
3+1 1 2 0 + 0 0 2
3+1 2 4 0 + 0 0 4
3+1 3 7 1 - 0 0 6 1
3+1 4 13 1 - 0 0 10 3
3+1 5 23 2 - 2 2 16 6 1
3+1 6 39 2 - 14 12 22 13 4
3+1 7 63 3 - 38 24 30 23 7 3
3+1 8 105 4 - 106 68 44 40 15 3 3
3+1 9 165 5 - 266 160 58 61 33 7 3 3
3+1 10 253 6 - 616 350 68 96 57 21 5 3 3
3+1 11 377 7 - 1360 744 80 136 94 39 17 5 3 3
3+1 12 565 8 - 2936 1576 96 184 164 62 33 15 5 3 3
3+1 13 833 9 - 6236 3300 122 237 243 122 57 26 15 5 3 3
3+1 14 1217 10 - 13118 6882 144 300 354 220 107 40 26 15 5 3 3
3+1 15 1759 11 - 27346 14228 162 381 483 373 191 80 37 26 15 5 3 3
3+1 16 2523 12 - 56690 29344 182 477 662 559 328 158 68 37 26 15 5 3 3
3+1 17 3575 13 - 116802 60112 200 568 904 795 535 289 129 66 37 26 15 5 3 3
3+1 18 5035 14 - 239118 122316 212 672 1209 1103 847 481 234 122 66 37 26 15 5 3 3
3+1 19 7023 15 - 486824 247706 228 758 1584 1504 1279 788 386 221 120 66 37 26 15 5 3 3
3+1 20 9775 16 - 987816 500992 254 853 2008 2077 1843 1233 667 354 211 120 66 37 26 15 5 3 3
3+1 21 13577 17 - 1998492 1010676 286 961 2474 2889 2599 1892 1066 586 338 211 120 66 37 26 15 5 3 3
3+1 22 18827 18 - 4034618 2036126 324 1076 3003 3933 3674 2837 1681 916 568 329 211 120 66 37 26 15 5 3 3
3+1 23 26003 19 - 8130612 4095994 360 1214 3583 5188 5138 4253 2573 1456 879 544 329 211 120 66 37 26 15 5 3 3
3+1 24 35841 20 - 16363376 8232764 398 1379 4249 6667 7103 6200 4060 2228 1363 837 542 329 211 120 66 37 26 15 5 3 3
3+1 25 49273 21 - 32887460 16524084 434 1549 4975 8477 9667 8909 6175 3556 2052 1296 826 542 329 211 120 66 37 26 15 5 3 3
3+1 26 67611 22 - 66032510 33145050 470 1715 5769 10650 12981 12578 9257 5570 3249 1919 1272 824 542 329 211 120 66 37 26 15 5 3 3
3+1 27 92625 23 - - - 520 1900 6594 13169 17161 17644 13612 8657 5047 2998 1882 1260 824 542 329 211 120 66 37 26 15 5 3 3
3+1 28 126751 24 - - - 580 2084 7549 15956 22480 24305 19913 13221 7817 4628 2933 1844 1260 824 542 329 211 120 66 37 26 15 5 3 3
3+1 29 173599 25 - - - 642 2311 8592 19270 29030 33187 28779 20029 11957 7193 4470 2859 1839 1260 824 542 329 211 120 66 37 26 15 5 3 3
3+1 30 237819 26 - - - 692 2586 9744 23015 37158 44642 41226 30011 18459 10994 6825 4350 2837 1839 1260 824 542 329 211 120 66 37 26 15 5 3 3
3-1 1 2 0 + 0 0 2
3-1 2 3 1 - 0 0 2 1
3-1 3 4 2 + 0 0 2 1 1
3-1 4 6 2 + 0 0 2 1 3
3-1 5 10 2 + 0 0 2 1 7
3-1 6 16 3 + 0 0 2 1 11 2
3-1 7 28 3 + 4 4 2 1 19 6
3-1 8 48 4 + 20 16 2 1 31 12 2
3-1 9 82 4 + 72 52 2 1 49 21 9
3-1 10 136 5 + 232 160 2 1 67 46 16 4
3-1 11 222 6 + 704 472 2 1 91 84 29 13 2
3-1 12 344 7 + 1864 1160 2 1 115 128 59 30 7 2
3-1 13 528 8 + 4488 2624 2 1 155 174 114 50 25 5 2
3-1 14 794 9 + 10284 5796 2 1 195 244 199 79 46 21 5 2
3-1 15 1174 10 + 22892 12608 2 1 243 324 315 145 79 39 19 5 2
3-1 16 1716 11 + 49436 26544 2 1 297 425 469 246 154 61 35 19 5 2
3-1 17 2468 12 + 104516 55080 2 1 367 556 648 401 251 127 54 35 19 5 2
3-1 18 3526 13 + 218876 114360 2 1 453 721 878 624 394 236 103 53 35 19 5 2
3-1 19 4986 14 + 453008 234132 2 1 547 924 1191 931 595 388 193 100 53 35 19 5 2
3-1 20 7010 15 + 933272 480264 2 1 649 1163 1610 1327 946 581 346 171 100 53 35 19 5 2
3-1 21 9812 16 + 1909924 976652 2 1 765 1459 2127 1880 1458 892 546 299 169 100 53 35 19 5 2
3-1 22 13674 17 + 3887620 1977696 2 1 885 1783 2825 2633 2163 1364 880 469 286 169 100 53 35 19 5 2
3-1 23 18958 18 + 7888948 4001328 2 1 1011 2192 3645 3677 3105 2078 1383 755 442 284 169 100 53 35 19 5 2
3-1 24 26258 19 + 15974320 8085372 2 1 1133 2657 4702 5067 4444 3096 2141 1214 708 426 284 169 100 53 35 19 5 2
3-1 25 36274 20 + 32257036 16282716 2 1 1283 3160 5979 6892 6356 4606 3194 1892 1144 672 426 284 169 100 53 35 19 5 2
3-1 26 49972 21 + 65014084 32757048 2 1 1439 3738 7427 9260 8972 6882 4719 2910 1792 1074 663 426 284 169 100 53 35 19 5 2
3-1 27 68814 22 + - - 2 1 1617 4385 9155 12270 12545 10109 7061 4478 2705 1686 1044 663 426 284 169 100 53 35 19 5 2
3-1 28 94630 23 + - - 2 1 1819 5064 11247 16049 17315 14655 10500 6878 4124 2557 1625 1038 663 426 284 169 100 53 35 19 5 2
3-1 29 129906 24 + - - 2 1 2027 5792 13665 20792 23599 20845 15640 10414 6396 3905 2428 1606 1038 663 426 284 169 100 53 35 19 5 2
3-1 30 178168 25 + - - 2 1 2231 6622 16499 26446 31941 29520 22904 15672 9835 6028 3681 2390 1602 1038 663 426 284 169 100 53 35 19 5 2
3+5 1 2 0 + 0 0 2
3+5 2 4 0 + 0 0 4
3+5 3 7 1 - 0 0 6 1
3+5 4 11 2 - 0 0 8 2 1
3+5 5 17 2 - 0 0 8 6 3
3+5 6 25 3 - 2 2 8 10 5 2
3+5 7 39 3 - 8 6 8 14 11 6
3+5 8 61 4 - 36 28 8 20 18 13 2
3+5 9 95 4 - 112 76 8 24 30 24 9
3+5 10 149 5 - 356 244 8 32 42 40 25 2
3+5 11 229 6 - 920 564 8 44 54 59 53 9 2
3+5 12 335 7 - 2192 1272 8 52 68 86 81 30 8 2
3+5 13 487 8 - 5168 2976 8 60 84 124 119 61 21 8 2
3+5 14 689 9 - 11364 6196 8 64 108 165 160 113 40 21 8 2
3+5 15 973 10 - 24714 13350 8 68 134 215 214 196 71 36 21 8 2
3+5 16 1347 11 - 52328 27614 8 72 158 272 285 279 149 57 36 21 8 2
3+5 17 1865 12 - 109744 57416 8 78 189 347 357 388 273 103 55 36 21 8 2
3+5 18 2577 13 - 227760 118016 8 78 219 446 464 530 425 189 96 55 36 21 8 2
3+5 19 3559 14 - 468072 240312 8 78 249 579 618 680 649 321 159 96 55 36 21 8 2
3+5 20 4883 15 - 955580 487508 8 78 275 722 826 891 910 550 247 158 96 55 36 21 8 2
3+5 21 6727 16 - 1944404 988824 8 78 305 871 1104 1209 1255 871 422 228 158 96 55 36 21 8 2
3+5 22 9275 17 - 3941672 1997268 8 78 337 1015 1466 1636 1737 1344 692 358 228 158 96 55 36 21 8 2
3+5 23 12783 18 - 7972956 4031284 8 78 373 1165 1864 2209 2414 2038 1130 546 354 228 158 96 55 36 21 8 2
3+5 24 17621 19 - 16090396 8117440 8 78 419 1322 2364 2888 3343 2986 1860 883 512 354 228 158 96 55 36 21 8 2
3+5 25 24269 20 - 32439340 16348944 8 78 475 1502 2916 3794 4480 4345 2916 1514 773 510 354 228 158 96 55 36 21 8 2
3+5 26 33423 21 - 65298000 32858660 8 78 531 1708 3571 4902 5981 6117 4540 2502 1263 754 510 354 228 158 96 55 36 21 8 2
3+5 27 45939 22 - - - 8 78 583 1940 4266 6326 7911 8447 6829 4069 2066 1196 752 510 354 228 158 96 55 36 21 8 2
3+5 28 63099 23 - - - 8 78 633 2213 5113 8026 10506 11398 9980 6452 3409 1875 1188 752 510 354 228 158 96 55 36 21 8 2
3+5 29 86631 24 - - - 8 78 683 2546 6048 10121 13770 15483 14128 9975 5527 3034 1824 1186 752 510 354 228 158 96 55 36 21 8 2
3+5 30 118813 25 - - - 8 78 735 2894 7181 12631 17923 20730 19958 14873 8828 4889 2857 1822 1186 752 510 354 228 158 96 55 36 21 8 2
5+1 1 2 0 + 0 0 2
5+1 2 3 1 - 0 0 2 1
5+1 3 5 1 - 0 0 2 3
5+1 4 9 1 - 4 4 2 7
5+1 5 15 2 - 16 12 2 11 2
5+1 6 23 3 - 40 24 2 15 4 2
5+1 7 35 4 - 96 56 2 23 4 4 2
5+1 8 51 5 - 216 120 2 31 8 4 4 2
5+1 9 71 6 - 464 248 2 39 12 8 4 4 2
5+1 10 95 7 - 964 500 2 47 16 12 8 4 4 2
5+1 11 125 8 - 1968 1004 2 59 18 16 12 8 4 4 2
5+1 12 165 9 - 4004 2036 2 79 20 18 16 12 8 4 4 2
5+1 13 211 10 - 8084 4080 2 91 34 20 18 16 12 8 4 4 2
5+1 14 265 11 - 16260 8176 2 107 38 34 20 18 16 12 8 4 4 2
5+1 15 327 12 - 32628 16368 2 123 46 38 34 20 18 16 12 8 4 4 2
5+1 16 397 13 - 65380 32752 2 139 54 46 38 34 20 18 16 12 8 4 4 2
5+1 17 475 14 - 130900 65520 2 155 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 18 561 15 - 261956 131056 2 171 70 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 19 655 16 - 524072 262116 2 187 78 70 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 20 763 17 - 1048332 524260 2 215 80 78 70 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 21 885 18 - 2096892 1048560 2 243 94 80 78 70 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 22 1015 19 - 4194028 2097136 2 259 114 94 80 78 70 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 23 1153 20 - 8388316 4194288 2 275 122 114 94 80 78 70 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 24 1299 21 - 16776916 8388600 2 291 130 122 114 94 80 78 70 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 25 1449 22 - 33554124 16777208 2 299 142 130 122 114 94 80 78 70 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 26 1603 23 - 67108544 33554420 2 307 146 142 130 122 114 94 80 78 70 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 27 1763 24 - - - 2 319 148 146 142 130 122 114 94 80 78 70 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 28 1933 25 - - - 2 339 150 148 146 142 130 122 114 94 80 78 70 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 29 2107 26 - - - 2 347 166 150 148 146 142 130 122 114 94 80 78 70 62 54 46 38 34 20 18 16 12 8 4 4 2
5+1 30 2285 27 - - - 2 355 170 166 150 148 146 142 130 122 114 94 80 78 70 62 54 46 38 34 20 18 16 12 8 4 4 2
cf 1 2 0 + 0 0 2
cf 2 3 1 - 0 0 2 1
cf 3 5 1 - 0 0 2 3
cf 4 8 2 + 0 0 2 5 1
cf 5 14 2 + 0 0 2 9 3
cf 6 22 3 + 0 0 2 13 5 2
cf 7 34 4 + 0 0 2 17 11 2 2
cf 8 54 4 + 0 0 2 21 21 4 6
cf 9 86 5 + 0 0 2 29 37 6 8 4
cf 10 138 5 + 0 0 2 37 57 18 12 12
cf 11 214 6 + 0 0 2 45 83 33 25 22 4
cf 12 330 6 + 0 0 2 49 123 50 50 40 16
cf 13 506 7 + 0 0 2 57 165 89 87 62 36 8
cf 14 778 8 + 0 0 2 65 213 139 153 116 65 19 6
cf 15 1220 8 + 0 0 2 73 285 221 237 206 130 46 20
cf 16 1922 9 + 0 0 2 81 367 346 343 383 258 82 56 4
cf 17 3034 9 + 0 0 2 97 487 486 529 643 472 182 106 30
cf 18 4742 10 + 0 0 2 113 625 685 807 1018 831 353 210 86 12
cf 19 7450 10 + 0 0 2 133 787 951 1253 1557 1392 720 418 171 66
cf 20 11602 11 + 0 0 2 149 983 1251 1864 2355 2210 1404 841 347 182 14
cf 21 18072 11 + 0 0 2 171 1242 1674 2697 3489 3401 2544 1664 720 364 104
cf 22 28092 12 + 0 0 2 183 1520 2184 3841 4982 5325 4331 3161 1485 758 294 26
cf 23 43656 12 + 0 0 2 195 1854 2908 5206 7096 8101 7216 5657 3080 1506 675 160
cf 24 67766 13 + 0 0 2 205 2179 3861 7001 9961 12112 11624 9683 6135 3012 1467 478 46
cf 25 105392 13 + 0 0 2 225 2549 5131 9289 13764 17908 18326 16119 11429 6226 2955 1225 244
cf 26 163942 14 + 0 0 2 245 2911 6597 12383 18834 25953 28306 26319 20329 12468 5975 2764 798 58
cf 27 254634 14 + - - 2 261 3343 8245 16453 25476 36779 42879 42121 35020 23608 12143 5793 2125 386
cf 28 395432 15 + - - 2 269 3831 10101 21404 34469 51412 63506 65994 58976 42668 24500 11940 4927 1325 108
cf 29 614202 15 + - - 2 285 4403 12337 27363 46318 71378 92120 101777 96499 74773 47398 24481 10762 3672 634
cf 30 953846 16 + - - 2 301 4989 14802 34522 61772 98130 132003 154286 153737 128141 87758 49262 22733 9017 2249 142
~~~

# Appendix C · Boolean spectra

[C] `wt` counts ones of the portrait. `terms` counts nonzero squarefree coefficients, so division by $2^k$ gives the exact density. `NL` is the exact minimum Hamming distance to an affine function. The maximum absolute Walsh coefficient is $2^k-2\,\mathrm{NL}$. The bent deficit is therefore $(\max|W|-2^{k/2})/2$. `AI` uses the scalar convention of §9.3. A degree of $-1$ denotes zero and an immunity entry of $-1$ denotes an unmeasured scalar rank. As one comparison, the carry-free inverse at $k=22$ has 46,275 terms and degree 12. Its forward counterpart has 1,158,611 terms and degree 18. The unchanged first coordinate and deterministic difference survive both.

~~~text
map k wt_g deg_g terms_g NL_g AI_g wt_h deg_h terms_h NL_h AI_h
3+1 1 0 -1 0 0 0 0 -1 0 0 0
3+1 2 1 2 2 1 1 1 2 2 1 1
3+1 3 1 3 4 1 1 1 3 4 1 1
3+1 4 5 4 8 5 2 5 4 10 5 2
3+1 5 9 5 16 9 2 9 5 18 9 2
3+1 6 23 6 32 23 3 23 6 36 23 3
3+1 7 47 7 68 45 3 47 7 68 47 3
3+1 8 111 8 132 99 4 111 8 132 105 4
3+1 9 241 9 262 211 4 241 9 258 213 4
3+1 10 505 10 536 441 5 505 10 514 437 5
3+1 11 1005 11 1024 913 5 1005 11 1034 923 5
3+1 12 2027 12 2070 1859 -1 2027 12 2058 1877 -1
3+1 13 4039 13 4088 3749 -1 4039 13 4122 3843 -1
3+1 14 8103 14 8264 7637 -1 8103 14 8246 7837 -1
3+1 15 16243 15 16358 15459 -1 16243 15 16510 15823 -1
3+1 16 32587 16 32760 31187 -1 32587 16 32910 31771 -1
3+1 17 65359 17 65536 63057 -1 65359 17 65622 64029 -1
3+1 18 130787 18 130814 127063 -1 130787 18 131014 128501 -1
3+1 19 261749 19 262038 254563 -1 261749 19 261916 258135 -1
3+1 20 523767 20 524444 510573 -1 523767 20 523938 517573 -1
3+1 21 1047335 21 1047856 1024979 -1 1047335 21 1048274 1038287 -1
3+1 22 2095049 22 2096956 2054097 -1 2095049 22 2097202 2076731 -1
3-1 1 1 1 1 0 1 1 1 1 0 1
3-1 2 2 1 2 0 1 2 1 1 0 1
3-1 3 6 2 5 2 1 6 2 3 2 1
3-1 4 10 3 10 4 2 10 3 5 4 2
3-1 5 22 4 19 10 2 22 4 13 10 2
3-1 6 40 5 34 22 3 40 5 27 22 3
3-1 7 80 6 67 44 3 80 6 59 48 3
3-1 8 144 7 134 98 4 144 7 123 106 4
3-1 9 270 8 259 212 4 270 8 253 214 4
3-1 10 518 9 524 446 5 518 9 509 436 5
3-1 11 1042 10 1051 918 5 1042 10 1013 924 5
3-1 12 2068 11 2082 1856 -1 2068 11 2037 1876 -1
3-1 13 4152 12 4129 3746 -1 4152 12 4069 3844 -1
3-1 14 8280 13 8168 7634 -1 8280 13 8137 7838 -1
3-1 15 16524 14 16377 15466 -1 16524 14 16257 15822 -1
3-1 16 32948 15 32774 31194 -1 32948 15 32625 31770 -1
3-1 17 65712 16 65605 63064 -1 65712 16 65449 64030 -1
3-1 18 131356 17 131026 127034 -1 131356 17 131129 128500 -1
3-1 19 262538 18 261969 254534 -1 262538 18 262371 258134 -1
3-1 20 524808 19 523836 510544 -1 524808 19 524637 517574 -1
3-1 21 1049816 20 1048145 1025116 -1 1049816 20 1048877 1038288 -1
3-1 22 2099254 21 2095922 2054234 -1 2099254 21 2097101 2076730 -1
3+5 1 0 -1 0 0 0 0 -1 0 0 0
3+5 2 1 2 1 1 1 1 2 1 1 1
3+5 3 3 3 5 1 1 3 3 4 1 1
3+5 4 7 4 8 5 2 7 4 8 5 2
3+5 5 17 5 17 11 2 17 5 18 11 2
3+5 6 37 6 33 23 3 37 6 34 21 3
3+5 7 67 7 66 45 3 67 7 64 49 3
3+5 8 131 8 137 99 4 131 8 120 101 4
3+5 9 259 9 273 217 4 259 9 242 217 4
3+5 10 521 10 518 449 5 521 10 488 439 5
3+5 11 1039 11 1021 939 5 1039 11 992 935 5
3+5 12 2081 12 1991 1919 -1 2081 12 2024 1891 -1
3+5 13 4127 13 3982 3875 -1 4127 13 4078 3899 -1
3+5 14 8205 14 8039 7877 -1 8205 14 8256 7791 -1
3+5 15 16377 15 16195 15851 -1 16377 15 16556 15781 -1
3+5 16 32799 16 32608 31719 -1 32799 16 33086 31883 -1
3+5 17 65637 17 65507 64081 -1 65637 17 66098 63991 -1
3+5 18 131365 18 131035 128655 -1 131365 18 131970 128735 -1
3+5 19 262391 19 261970 257325 -1 262391 19 263558 258629 -1
3+5 20 524509 20 524285 516917 -1 524509 20 526336 517215 -1
3+5 21 1048625 21 1049973 1036825 -1 1048625 21 1051868 1032461 -1
3+5 22 2096969 22 2099310 2078657 -1 2096969 22 2101506 2074221 -1
5+1 1 1 1 1 0 1 1 1 1 0 1
5+1 2 1 2 2 1 1 1 2 2 1 1
5+1 3 3 3 3 1 1 3 3 3 1 1
5+1 4 5 4 6 5 2 5 4 8 5 2
5+1 5 15 5 11 11 2 15 5 19 9 2
5+1 6 29 6 28 21 3 29 6 40 19 3
5+1 7 61 7 61 51 3 61 7 73 49 3
5+1 8 125 8 124 103 4 125 8 140 103 4
5+1 9 275 9 249 219 4 275 9 281 213 4
5+1 10 519 10 512 451 5 519 10 536 441 5
5+1 11 1011 11 1047 947 5 1011 11 1039 885 5
5+1 12 2029 12 2108 1927 -1 2029 12 2062 1867 -1
5+1 13 4093 13 4159 3897 -1 4093 13 4111 3875 -1
5+1 14 8179 14 8304 7875 -1 8179 14 8214 7777 -1
5+1 15 16335 15 16561 15977 -1 16335 15 16413 15631 -1
5+1 16 32723 16 32932 32095 -1 32723 16 32794 31825 -1
5+1 17 65461 17 65703 64497 -1 65461 17 65675 63373 -1
5+1 18 130981 18 131354 129167 -1 130981 18 131302 127399 -1
5+1 19 262443 19 262499 259373 -1 262443 19 262133 256209 -1
5+1 20 524289 20 524660 519867 -1 524289 20 523664 517019 -1
5+1 21 1048027 21 1048321 1041703 -1 1048027 21 1047353 1035857 -1
5+1 22 2096669 22 2096512 2082953 -1 2096669 22 2094990 2074215 -1
cf 1 1 1 1 0 1 1 1 1 0 1
cf 2 3 2 3 1 1 3 2 3 1 1
cf 3 6 2 5 2 1 6 2 5 2 1
cf 4 12 3 11 4 1 12 3 9 4 1
cf 5 20 4 17 10 2 20 3 15 12 2
cf 6 38 4 27 22 2 38 4 25 22 2
cf 7 72 5 49 48 3 72 4 39 48 3
cf 8 140 6 91 96 4 140 5 61 100 3
cf 9 264 7 173 200 4 264 5 95 216 4
cf 10 508 8 319 408 5 508 6 151 444 4
cf 11 1016 8 617 828 5 1016 6 243 912 5
cf 12 2044 9 1135 1700 -1 2044 7 397 1844 -1
cf 13 4072 10 2281 3416 -1 4072 7 651 3696 -1
cf 14 8172 11 4427 7004 -1 8172 8 1067 7404 -1
cf 15 16368 12 8857 14016 -1 16368 8 1739 14832 -1
cf 16 32760 13 17527 28496 -1 32760 9 2817 30048 -1
cf 17 65552 14 35529 57216 -1 65552 9 4531 61328 -1
cf 18 131112 15 70971 115624 -1 131112 10 7243 123168 -1
cf 19 261952 16 143669 232648 -1 261952 10 11523 250544 -1
cf 20 523152 16 287327 468168 -1 523152 11 18291 506552 -1
cf 21 1047936 17 579409 943184 -1 1047936 11 29047 1027584 -1
cf 22 2094640 18 1158611 1892376 -1 2094640 12 46275 2053640 -1
~~~

---

## Referee Certification Record (Stage 2, Wave 130)

**Verdict: `CERTIFIED WITH ERRATA`.** The audit found **0 fatal errors**, **4 repairable errata** (`E1–E4`, absorbed above) and **10 minor notes** (`M1–M10`). An independent hostile cross-model referee audited every statement and proof line by line. Every theorem statement survives unchanged: Theorems 133.1–133.9, Corollary 133.7, Lemma 4.1, Proposition 134.1, Theorems 134.2–134.5 and Proposition 134.6. The audit made only these changes:
- It propagated dependency flags.
- It corrected and made public the locators.
- It credited priority.
- It clarified scope.

**Replay.** The manifest has 9/9 source and manuscript digests, and there are 6/6 output digests. The wrapper passed under `ulimit -v 240000` and `timeout 12s` in place (7.3 s), and also from a relocated copy under a path containing a space. The frozen `Statement.lean` digest was verified.

**Independent recomputation.** Referee code was written from the definitions, and no Stage-1 source was reused. Every job ran within 240 MB and 12 s. Nine check families found **0 discrepancies** with Stage 1:
- **Census.** Every orbit through 5×10⁷ was iterated to 1 without memoization. The census confirms 39 height records and two Γ champions (1 and 27). All 41 record rows, all 51 block rows, the peak checksum and the seven empirical-CDF counts are identical to Stage 1.
- **Cycle census.**
  - Every cycle of Φ_t through depth 29 was traversed for all five laws, giving 894 Appendix B comparisons. These cover the histograms, orders, signs and certified permanent-doubling masses, including 66,032,510/2²⁶ for 3x+1.
  - A lifting-free brute-force decomposition agrees at all 120 depths ≤ 24.
- **Doubling law.**
  - Formula (20) holds at all 1,153,917 doublings.
  - None of the 514,693 certified cycles fails to keep doubling.
  - No section of Φ^{2^r} is the identity to depth 3·2^r (r ≤ 3) at any of 37,353 tested fixed cycles.
- **Boolean portraits.** All 110 rows of Appendix C are identical. Theorem 134.5's degree table, formula (27) and the reflection identities were confirmed for k ≤ 22.
- **Proposition 134.6.** It was confirmed numerically to k = 51200, where the remaining difference is 7·10⁻¹⁶.
- **Constants.** All 16 constants and all 7 CDF entries were recomputed at 60 digits.
- **Finite certificates.** The following were reproduced exactly:
  - the shell/variance and control tables (16 and 6 rows);
  - the §2 ceiling in all 14,680,036 cases with n < 2²¹;
  - the forced-partner mechanism for all 892,722 qualifying even n ≤ 2²²;
  - the (6) average in 198 exact cases;
  - the AP rows, early cycles, sparse ray, planted cycles and rational codings;
  - the true carry-free index degrees against (26).

**Absorbed errata.**
- `E1`: input D is used by Theorem 133.6, by Lemma 4.1 as applied, by Corollary 133.7 (with (15) and liminf log_X M_fin ≥ λ) and by the fewer-imports power gain. D consists of positivity of the basin density (Dossier #7 Theorem B) and its existence (Dossier #21 §§3–4, Dossier #23 Theorem 113.3). Both carry repository recommendations for external expert review. Stage 1 cited them without the flags, and the flags now appear in the header, the abstract, §4.1 and Corollary 133.7.
- `E2`: inputs P (rStation collatz paper 124 v1) and F (rStation collatz paper 355 v1, 13 December 2026, ledger-dependent) are unrefereed research notes. The flag of Dossier #25 is propagated. Their statements were checked verbatim on source and match their use.
- `E3`: non-public file paths, internal file names and "local Wave" locators were replaced by repository dossiers and autopsies. The nonexistent "§103" of Dossier #18 now reads §§1 and 4, and the Kontorovich–Lagarias page locator now points at Theorem 4.3. The replay instructions are now relocatable.
- `E4`: Bernstein–Lagarias (Corollary 3.1a and Theorem 4.1) and Dossier #28 §122.4 are credited for the 3x+1 order and the permanent-doubling criterion. Formula (20) is a uniform restatement with a slightly sharper length hypothesis.

**Minor notes.**
- `M1`: the 2^{t−5} orders already hold at t = 9.
- `M2`: Theorem 133.4 gives nothing for any fixed offset.
- `M3`: wording inherited from the commissioning prompt was rephrased.
- `M4`: the uniformity in (k, r) of Theorem 133.6 is now explicit.
- `M5`: Proposition 134.6 converges slowly.
- `M6`: the replay needs its sibling manuscript and an SSSE3 host. Depth-30 histograms rest on depth-29 data plus the lifting rule.
- `M7`: "98.4 %" is the certified mass of permanently doubling cycles, not of a single transitive cycle.
- `M8`: a notation note was added.
- `M9`: Theorem 133.5 is a log-scale density statement in L.
- `M10`: the Γ-table model column is illustrative only.

**Citations checked on source:** Bilu (Bourbaki 967, Theorem 2.3), Kontorovich–Lagarias (Theorem 4.3), Bernstein–Lagarias (Theorems 3.1 and 4.1, Corollaries 3.1a and 5.1), Rozier (Table 3, Conjecture 4) and rStation 355 v1. rStation 124 and Tao Proposition 7.3 were checked through the verified records of Dossiers #25 and #7. Dossier #19 Lemma 19.1 is **not** used.

No external referee or kernel certification is asserted beyond this cross-model Stage-2 audit. **[H] `Collatz.Conjecture` remains open; neither direction is established here.**
