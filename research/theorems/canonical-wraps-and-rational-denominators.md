# Stage-2 Certified Dossier #30 — Canonical Wrap-Collatz Graphs and Exact Odd Rational Denominators (Continents 127–128)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA` (Stage-1 Wave 115A + Cross-Model Hostile Referee Certification Wave 126, errata `E1–E3` absorbed).** Paper mathematics with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
> **External dependency map (`[R]`):**
> - **(R1)** Theorem 113.3 eq. (5), the §4 edit budget, §4.2 and §4.4 eq. (9) of [`orbit-height-laws-and-dirichlet-boundary.md`](./orbit-height-laws-and-dirichlet-boundary.md). The existence of the basin density \(p\) used there rests on [`rotating-local-limit-and-fusion-graphs.md`](./rotating-local-limit-and-fusion-graphs.md) §§4.1–4.2 and on T. Tao, *Forum Math. Pi* **10** (2022) e12, [arXiv:1909.03562](https://arxiv.org/pdf/1909.03562#page=35), §7.1, Proposition 7.3. **That repository result carries an external-review recommendation.**
> - **(R2)** The digit lemma, §4.1 of the same dossier.
> - **(R3)** Dossier #7, Theorems A and B of [`haar-table-natural-density-mazur.md`](./haar-table-natural-density-mazur.md). **Theorem B (strictly positive lower density of predecessor sets) carries an External-Review Flag:** it is a repository result, not established in the published literature.
> - **(Lag)** J. C. Lagarias, *The set of rational cycles for the 3x+1 problem*, Acta Arith. **56** (1990), 33–53. This is used only for context (§128.2) and for the two-logarithm separation behind the period-truncated upper law (24).
>
> **Conditionality (erratum `E2`):** Lemma 127.6, the tightness of components, Theorem 127.7, formula (12) and Theorem 127.8 hold **conditionally on (R1)–(R3)**. In particular, the statement that \(b_N\to1\) along a relative-density-one set of odd moduli is equivalent to `Collatz.Conjecture` is an equivalence conditional on these flagged inputs. All of Continent 128 (except the upper law (24), which uses (Lag)) and Theorems 127.2–127.5 are unconditional.
> **Scope boundary:** Permanent theory and fast-kill controls. Every structural mechanism here is stress-tested against \(3x-1\), \(3x+5\), \(5x+1\) and a carry-free control. Nothing here proves or refutes cycle-freeness or non-divergence. Stage-1 record: [`wave115a-c127-canonical-wraps-and-c128-rational-denominators.md`](../autopsies/wave115a-c127-canonical-wraps-and-c128-rational-denominators.md).

**Tags.** [P] denotes a paper argument, [C] an exact finite calculation, [R] a checked source or imported result, and [H] a hypothesis or question left unresolved here. A tag governs its paragraph, displayed mathematics, table or proof until the next tag. [P][R] specifies dependence on stated inputs.

[C] The frozen target is [`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. [P] Its odd step is \(3n+1\). Contracting that step with the forced halving preserves hitting 1 on positive integers. All lengths in this paper count the contracted steps. [H] The frozen conjecture remains open.

---

## Main results and scope

* [P] A fixed number of steps of the canonical graph converges, under uniform sampling, to an independent fair choice of two real branches. For 3 the stationary probability is \(\delta_0\). For 5 there is a unique absolutely continuous stationary probability in addition to the absorbing atom. Its density is unbounded and has dense jumps. There is a spectral gap in a weighted space. In both cases the deterministic fraction of vertices lying on cycles tends to zero.
* [P] For \(3x+1\), exact wrap cycles exist for every prescribed period \(S\ge3\) as the modulus varies, including infinitely many prime moduli at period six. [C] Of 1,000 odd moduli through 2,001, exactly 684 have only the two standard cycles. Exactly 447 send every positive start to 1.
* [P][R] The first-wrap law has a universal early part and an explicit possible late part carried by records of escaping components. We give a total variation formula for the wrap count and terminal cycle. An escaping orbit would force **macroscopic wrap basins on a set of odd moduli of positive lower density**. A competing ordinary cycle costs positive mass at every sufficiently large modulus. Thus, **conditionally on the flagged inputs (R1)–(R3)**, even convergence of the 1-basin fraction to one along a relative-density-one set of odd moduli would imply Collatz.
* [P] In the rational system, precisely \(v_3(q)\) odd steps remove the entire ternary part of the reduced denominator. For positive \(D=2^S-3^K\), with \(K/S\) bounded away from zero and one, a fixed-weight sieve gives
\[
 \Pr(\gcd(Q(w),D)=1)=\frac{\varphi(D)}{D}+O_A(S^{-A})\qquad(A>0).
\]
The resulting lower exponent for multiplicity at **specified** denominators is 1. A version with prescribed cancellation gives many different denominators at one period. [H] Unrestricted finiteness, a matching upper exponent and existence for every prime are separate questions.
* [C] Among all 337 admissible \(q\le1009\), the search found 1,230 positive primitive cycles, including 594 for prime \(q\). The files separate minimum, period, odd count, maximum, cancellation size and finite basin mass.

[R] Scope was checked against [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) and [`docs/STATUS.md`](../../docs/STATUS.md) §§1–2. For comparison see Wave 109B, [`wave109b-c103-records-and-c104-modular-mixing.md`](../autopsies/wave109b-c103-records-and-c104-modular-mixing.md) §2, Theorems F–H, and Wave 112A, [`wave112a-c113-orbit-heights-and-c114-cycle-zetas.md`](../autopsies/wave112a-c113-orbit-heights-and-c114-cycle-zetas.md), certified as [`orbit-height-laws-and-dirichlet-boundary.md`](./orbit-height-laws-and-dirichlet-boundary.md), Theorems 113.1, 113.3 and 114.2. We use the height theorem with its basin factor. The modular operator there resamples a branch on a residue ring. The pressure in 114.2 sums by **period**. Neither is the object counted here. We do not use the graph coloring or semidirect product tracks of Wave 115B ([`ramsey-posets-and-affine-ggt.md`](./ramsey-posets-and-affine-ggt.md)).

## Gate 0 · What would have to be ruled out?

[P] A bad integer orbit is either eventually periodic off the usual cycle or injective. For the first type the probes are a persistent rival basin in the canonical graphs and a primitive rational necklace with \(D\mid Q\). For the second type the probes are thresholds at which a common escaping tail wraps back into its own predecessor set. The quantitative separation needed on the graph side is \(o(1)\) mean missing fraction versus a fixed positive deficit. On the arithmetic side one must exclude even **one** extra necklace at \(q=1\). A small relative error among exponentially many words does not pay for one exception.

[H] No independent impossibility theorem for either probe is supplied. The five controls below already reject using only drift, asymptotic word frequencies or denominator stratification for this purpose. The positive results concern the two systems themselves. Detailed control and dependency audits close the paper.

# I · Continent 127

## 127.1 · The graph and its incoming edges

[P] Take \(N\ge3\) and \((a,d)=(3,1),(3,-1),(3,5),(5,1)\). Put \(T(x)=x/2\) for even \(x\), \(T(x)=(ax+d)/2\) otherwise. At each step on \(0\le x<N\) put \(j(x)=\lfloor T(x)/N\rfloor\) and \(T_N(x)=T(x)-Nj(x)\). A wrap means \(j>0\), counted once even if \(j=2\). Even inputs never wrap. The exact odd cutoff for no wrap is \(\lfloor(2N-1-d)/a\rfloor\). The endpoint depends on \(d\). For example an odd input with \(3x+1=2N\) goes to zero.

**[P] Proposition 127.1.** Put \(l=(a+d)/2,\ m=\lfloor N/2\rfloor,\ h=l+a(m-1)\). For every \(y\)
\[
 b(y)=[2y<N]+\sum_{j=0}^2[l\le y+jN\le h]\,[y+jN\equiv l\pmod a].                 \tag{1}
\]
The degree histogram is exactly the following short floor sum. Partition \([0,N)\) at \(\lceil N/2\rceil\) and at all interior \(l-jN,h+1-jN\). On a resulting integer interval \([L,R)\), evaluate (1) with the interval tests at \(L\) and the congruences at \(r=0,\ldots,a-1\), obtaining \(b_{L,r}\). For degree \(i\) add
\[
 \sum_{r:b_{L,r}=i}\left(\left\lfloor\frac{R-1-r}{a}\right\rfloor-
 \left\lfloor\frac{L-1-r}{a}\right\rfloor\right).
\]
Indeed odd images before reduction are \(l,l+a,\ldots,h<3N\). Each successful term gives \(x=(2(y+jN)-d)/a\), automatically odd. The even preimage is \(2y\).

[P] For \(a=3,d=1,N=2m+1\), the odd contribution is
\[
 [y\equiv2\pmod3]+[y\le m-2]\,[y\equiv2-N\pmod3].
\]
The first term is valid throughout since \(h=3m-1\ge N-1\). In the lower half \(0\le y\le m\) add 1 for the even edge. In the upper half only the first term remains. If \(3\mid N\) the two congruences coincide. If \(3\nmid N\) they are disjoint. For \(a=5,d=1\) use \(l=3,h=5m-2\), hence the three odd tests use residues \(3,3-N,3-2N\bmod5\), cut off at \(h,h-N,h-2N\) respectively. If \(a\nmid N\) there is at most one odd preimage for these prime multipliers (for \(a=3,d=5\) the three residues also differ). For \(a\mid N\) the tests add on one residue. This arithmetic survives in the graph even though it disappears from the next weak limit.

## 127.2 · Transfer from the deterministic graph

**[P] Theorem 127.2.** Let \(x\) be uniform on the vertices, or sampled by Riemann sums with a fixed nonnegative Riemann-integrable density of positive integral. For any fixed horizon, the scaled path, parity bits and wrap indices converge jointly in law to
\[
 U_{i+1}=\{\beta_{i+1}U_i\},\qquad
 \Pr(\beta=1/2)=\Pr(\beta=a/2)=1/2,                                      \tag{2}
\]
with independent multipliers independent of the initial coordinate. Braces mean fractional part in the half-open interval. The observable operator is \(Pf(u)=(f(u/2)+f(\{au/2\}))/2\). Its Lebesgue adjoint is
\[
 Lf(v)=[v<1/2]f(2v)+a^{-1}\sum_{0\le j<a/2-v,\ j\in\mathbb Z}
 f(2(v+j)/a).                                                          \tag{3}
\]

[P] **Proof.** Fix a decorated prefix of bits \(b_i\) and indices \(j_i\). On that prefix the exact scaled recursion differs from (2) by \(d b_i/(2N)\) per step with the same reductions. The admissible starting interval has endpoints within \(O_t(1/N)\) of the real ones, allowing empty and degenerate cells. On its interior the prescribed parity pattern cuts out exactly one residue modulo \(2^t\). After \(i\) steps a change of \(2^i\) in the input changes the unreduced affine expression for that phase by \(a^{\sum_{h<i}b_h}\), an odd number. Induction therefore selects one lift at every bit. This reasoning uses a fixed decorated cell, since crossing a wrap boundary would invalidate the lifting argument. Summing Riemann sums over finitely many cells proves the claim, including joint tests at continuity sets. Equation (3) follows by substitution. \(\square\)

[P] There is no deterministic branch recoverable from the macroscopic point alone. At a generic \(u\), neighboring even and odd approximants have different limits already at time one. The deterministic realization of (2) keeps a one-sided bit sequence and shifts it at each step. In particular no assertion here exchanges the time and modulus limits.

## 127.3 · Random invariant probabilities, density and spectrum

[P] Write \(A_n=\prod_{i=1}^n\beta_i,\ A_0=1\). The almost sure derivative exponent for an absolutely continuous start is \(\chi_a=\tfrac12\log(a/4)\), by the law of large numbers, since hitting a discontinuity has probability zero. For 3, \(0\le U_n\le U_0A_n\to0\) almost surely for any initial law. Testing stationary probabilities on bounded continuous functions proves uniqueness of \(\delta_0\), also if the endpoint 1 is allowed initially.

**[P] Theorem 127.3 (the quintuple map).** For 5 let \(e_t=1_{[0,t)}\), \(t_0=1,\ t_{n+1}=\{\beta_{n+1}t_n\}\). Set
\[
 H=\sum_{n\ge0}\mathbb E[A_n^{-1}e_{t_n}],\qquad
 a_n=\mathbb E[t_n/A_n],\qquad Z=\sum_{n\ge0}a_n .
\]
Then \(h=H/Z\) is the unique stationary probability density. All its nonnegative power moments are
\[
 \int_0^1 x^j h(x)\,dx=
 \frac{\sum_{n\ge0}\mathbb E[t_n^{j+1}/A_n]}{(j+1)Z}.                    \tag{4}
\]
Each series before normalization has tail after \(n=m\) at most \(\rho^{m+1}/(1-\rho)\), where
\(\rho=\rho(s)=\tfrac12(2^s+(2/5)^s)<1\) for \(0<s<s_*\), and \(s_*\in(0,1)\) is its nonzero root at level 1. Strict convexity, \(\rho'(0)<0,\rho(1)=6/5\) give the root. At zero
\[
 h(x)\asymp x^{-(1-s_*)}.
\]
In particular the density has no bounded-variation representative. It is a locally summable series of downward steps with dense jumps.

[P] **Proof.** For a tail function,
\[
 Le_t=r(t)e_1+Ke_t,\quad
 r(t)=\mathbb E[\lfloor\beta t\rfloor/\beta],\quad
 Ke_t=\mathbb E[e_{\{\beta t\}}/\beta].
\]
Extend linearly by integration against tail measures. Then \(K^ne_1=\mathbb E[A_n^{-1}e_{t_n}]\) and \(a_n\le\mathbb E\min(1,A_n^{-1})\le\rho^n\). The rank-one term on \(K^ne_1\) has coefficient \(a_n-a_{n+1}\) by conservation of the integral. Telescoping proves invariance, and integration gives (4). Each \(t_n\) has odd numerator over \(2^n\). Thus \(K^ne_1(x)=(6/5)^n\) for \(0<x<2^{-n}\). Every \(2^{-m}(5/2)^k<1\) obtained by first halving then expanding contributes a positive jump. These points are dense by irrationality of \(\log_2(5/2)\) and density of irrational rotations. On compact subsets away from zero the tail measure is finite, so jumps cannot cancel.

[P] For the precise singularity put \(\kappa=1-s_*\), \(F(u)=e^{-\kappa u}h(e^{-u})\). For \(u>\log 2\), (3) reads
\[
 F(u)=\mathbb E F(u+Y)+e^{-\kappa u}g(u),
\quad
 g(u)=\tfrac15\sum_{j=1,2}h(2(e^{-u}+j)/5).
\]
Here \(Y=-\log2,\log(5/2)\) with probabilities \(2^{-\kappa},(5/2)^\kappa/5\). They sum to one, the mean is \(-\rho'(s_*)<0\) and \(g\) is bounded by monotonicity. Stop the walk \(V_n=u+\sum Y_i\) when \(V_n\le\log2\). Its exit lies in \((0,\log2]\) with \(F\) bounded above and below by positive constants. The residual on survival tends to zero since \(h(x)\le C_s x^{-(1-s)}\) by the weighted estimate below and \(\mathbb E e^{(s_*-s)Y}=\rho(s)<1\). Finally \(\mathbb E e^{-\kappa Y}=6/5\), so the expected sum of \(e^{-\kappa V_i}\) before exit truncated at any \(n\) is at most 5 by telescoping the stopped increments. Iteration gives both bounds. The exact \(L^p\) condition for \(1\le p<\infty\) is \(p\kappa<1\).


[P] **Spectral and uniqueness proof.** Use the Banach space \(f=\int_{(0,1]} e_t\,d\nu(t)\) with norm \(\int t^{1-s}\,d|\nu|(t)\). Measures are locally finite off zero. Right-continuous tails determine them uniquely, and multiplication by the weight identifies a complete measure space. This norm dominates \(L^1\) and bounds \(|f(x)|x^{1-s}\). Since \(\{\beta t\}\le\beta t\), \(\|K\|\le\rho(s)\), proving the weighted estimate for \(H\). The coefficient functional \(r(f)=\int r(t)d\nu(t)\) is bounded. For \(|\lambda|>\rho\), invert \(\lambda-K\) by its geometric series. The only obstruction to solving \((\lambda-L)f=g\) is a scalar zero
\[
 1=B(1/\lambda),\qquad B(z)=\sum_{n\ge1}(a_{n-1}-a_n)z^n
 =1-(1-z)\sum_{n\ge0}a_nz^n .
\]
The coefficients are nonnegative and sum to 1, the first is \(2/5\), and \(B'(1)=Z>0\). Thus the only obstruction for \(|\lambda|\ge1\) is a simple pole at 1 with invariant vector \(h\). Since \(1-B\) is analytic on \(|z|<1/\rho\), it has only finitely many zeros on each closed annulus \(1\le|z|\le1+\eta\) (compactness of the annulus, not of the operator: \(K\) is not compact, as \(\|K^n\|=\rho^n\)). This gives a gap. Equivalently the generating resolvent on the zero-integral subspace is analytic on a larger disk, so the Taylor coefficients decay exponentially by Cauchy's bound. Step functions are dense in \(L^1\), where \(L\) is contractive. Approximation gives \(L^nf\to h\int f\) in \(L^1\) for every \(L^1\) input. This proves uniqueness among densities. \(\square\)

[P][C] For \(s=1/4\), \(\rho<993/1000\) by the fourth powers of \(119/100,796/1000\). An explicit conservative spectral bound on the zero-integral space is \((1+10^{-14})^{-1}\). This is a certificate of a gap, not an estimate of its size. Indeed for \(1\le r=|z|\le1+10^{-14}\), if \(B(z)=1\), then
\[
 (2/5)(1-\cos\arg z)\le B(r)-1
 \le (r-1)/(1-\rho r)<2\cdot10^{-12}.
\]
Thus \(|z-1|<4\cdot10^{-6}\), and \(|\sum a_n(z^n-1)|\le |z-1|\rho/(1-\rho r)^2<1\), excluding any zero of \(\sum a_nz^n\) there. The exact radius is the maximum of \(\rho\) and the moduli of the roots above \(\rho\) in the \(\lambda\)-plane other than 1, taking the supremum if necessary. For the lower bound \(\rho\), use \(t^{s-1}e_t-t^se_1\) at fixed \(n\) as \(t\downarrow0\). The first summand experiences no wrap to time \(n\). Since \(r(t)=0\) for \(t<2/5\), \(L^n=K^n\) on it, and its positive tail measure has norm \(\rho^n\) after evolution. The second term tends to zero.

[P] On ordinary BV take weight 1, an equivalent norm by the endpoint value and total variation. The radius is \(6/5\). The lower bound follows from \(K^ne_1\) with no zero endpoint and positivity in tail measures. For the upper bound expand
\(L^n=K^n+\sum_{j<n}K^{n-1-j}(L-K)L^j\).
For \(e_t\) the coefficient \(r(e_t)\) is \(\lfloor5t/2\rfloor/5\), hence on general tails it is the sum of the **left limits** at \(2/5,4/5\), divided by five. To control these evaluations use positivity of \(L\). The decreasing function \(L^je_1\) has integral 1, hence its left limits at those two points are at most \(5/2,5/4\). Every unit-norm BV tail is dominated pointwise in absolute value by \(e_1\). Consequently \(|r(L^jf)|\le3/4\) on that ball, giving the stated upper radius. On unweighted \(L^1\) there is no gap. For each \(n\), take two disjoint tiny intervals entirely below \((2/5)^n\), the larger one's left endpoint more than \(5^n\) times the smaller one's right endpoint. The two propagated uniform densities have disjoint supports through \(n\), so their difference loses no norm.

[P] Any stationary atom must be at 0. A stationary atom has almost sure return from that point, since events specifying a last visit at time \(n\) are disjoint with equal probabilities. An irrational cannot return by a rational affine word of slope different from 1. On rationals with even reduced denominator the 2-part doubles at every step, and from any positive rational a finite initial string of halvings enters that regime without return. The absorbing atom and the ACIM give all stationary laws whose singular part is atomic. [H] We do not claim a classification of singular continuous stationary laws for 5.

### 127.3a · A certified moment independent of simulation

**[P][C]** The first moment in (4) is in \((143/1000,147/1000)\). Here are details making `moment.c` a verifiable certificate. Write \(\psi(x)=b\log x+G'(x)\) where \(G\) is piecewise affine on the grid \(i/M,\ M=40000,\ G(0)=G(1)=0\). The singularity estimate gives integrability. Stationarity gives the same mean for \(x\) and \(x+P\psi-\psi\). Since \(h\) is a positive mixture of uniform densities on \([0,t)\), it suffices to enclose the latter function's average \(R(t)\) on each such interval. With \(u=5t/2,\ v=\{u\},\ J(x)=x\log x,\ J(0)=0\), direct substitution gives
\[
 tR(t)=t^2/2+b\left(\chi_5 t-\frac{J(u)-J(v)}5\right)
        +G(t/2)+G(v)/5-G(t).                                          \tag{5}
\]
The log correction integrates over full strips using \(\int_0^1\log x\,dx=-1\).

[C] The deterministic integer iteration in `moment.c` selects \(b=1297231130578/10^{12}\) and \(G(i/M)=p[i]/10^{12}\) from its final array. Only the resulting test is used, so no convergence of the search iteration is needed. With \(S_0=10^{12}\), the minimum and maximum of the integer residuals on \(t=j/(5M),1\le j\le5M\), are \(143993969420,146102884955\) in units \(S_0^{-1}\). The helper `avg` gives exactly \(50S_0\) times the three \(G\) terms, using tenths of cells.

[P] To audit rounding, scale a log argument into \([1,3]\) by at most 18 doublings. The stored \(\log2\) differs by less than \(2/S_0\), also checkable by summing \(2\sum_{i=1,3,\ldots,59}3^{-i}/i\) with tail below \(3^{-59}\). For \(w=(x-1)/(x+1)\le1/2\) use the same odd series in \(w\), with tail below \(4(1/2)^{61}\). The fixed-point \(w\) errs by \(1/S_0\) or less. Squaring then multiplying at each stage makes each odd power accurate to \(6/S_0\) by induction (the previous error is multiplied by at most \(1/4\)). The 30 rounded summands and the shifts cost below \(600/S_0\) in total. For \(t<2/5\) the code uses the constant log drift directly. For larger \(t\) division by \(t\) costs at most \(5/2\). With \(0<b<4\), these bounds and the remaining integer divisions give error below \(10^{-7}\) in \(R\). All products use signed 128-bit intermediates where needed, with array and centering bounds asserted in the search.

[P] All linear pieces align on this finer grid. For \(0<t<2/5\) the chord error in the numerator of (5) divided by \(t\) is at most \(\Delta/2\), \(\Delta=1/(5M)\), including the first cell from zero. Above \(2/5\) each of \(J(u),J(v)\) incurs at most \(5\Delta/2\) chord error. Indeed the convex chord gap over an interval of length \(l\) is maximal at left endpoint zero since \(J''\) decreases, and there it is \(l/e\). At an integer cut use \(J(1)=J(0)\). Thus the full divided error is below \(12\Delta\). The interpolated numerator divided by \(t\) gives a convex combination of the endpoint ratios, omitting the zero endpoint. This proves the enclosure.

### 127.3b · A consequence for deterministic recurrence

**[P] Corollary 127.4.** For all four maps the number of cyclic vertices is \(o(N)\). Consequently the component count and the longest cycle are also \(o(N)\).

[P] **Proof.** Lift each vertex to its coordinate and infinite future parity sequence. The full uniform measures tend to Lebesgue times fair product measure by Theorem 127.2. Along any weakly convergent subsequence of the submeasures on cyclic vertices, the limit is dominated by that product and invariant under the skew map (2) with the bit shift. Indeed the finite arrow permutes those vertices, and the limiting discontinuity set has measure zero by domination. For 3 the marginal after \(n\) steps is dominated by the full law approaching \(\delta_0\), impossible for a positive absolutely continuous invariant marginal. For 5 any integrable initial density on the product converges in its coordinate marginal to its mass times \(h\). First approximate by densities depending on finitely many bits and the coordinate. After dropping those bits the coordinate has a density and the future is independent. Apply Theorem 127.3 and then \(L^1\) approximation. An invariant marginal of positive mass would therefore be unbounded, contrary to domination by Lebesgue. \(\square\)

[P] For 3 almost every start in the counting sense also visits \([0,\epsilon N]\) for each \(\epsilon>0\), by taking fixed time large before sending \(N\) to infinity. A diagonal choice gives some \(\epsilon_N\downarrow0\). This does not assert that all starts do so.


## 127.4 · Solving finite periods exactly

**[P] Theorem 127.5.** List necklaces of decorated letters \((b_i,j_i)\) with \(b_i\in\{0,1\}, j_i\in\{0,1,2\}, j_i=0\) on zeros. For a word of length \(S\) with \(K>0\) ones, let \(m_i=a^{b_i}, c_i=d b_i-2Nj_i\) and put
\[
 D_a=2^S-a^K,\quad
 A_0=\sum_{i=0}^{S-1}2^i c_i\prod_{\ell>i}m_\ell,\quad x_i=A_i/D_a,      \tag{6}
\]
where \(A_i\) uses rotation starting at \(i\). Keep primitive words only. Require \(D_a\mid A_0\) and \(0\le x_i<N\) at every phase. This gives all positive cycles exactly once. The all-zero cycle is separate.

[P] **Proof.** Composition gives (6). Since \(2A_{i+1}=m_i A_i+c_iD_a\) and \(D_a\) is odd, integrality at one phase propagates. The recurrence forces the specified parity, and the range forces the quotient. A shorter period of the states gives a shorter decorated word. Conversely a repeated word would force repetition by uniqueness of the affine fixed point. Each word gives one linear congruence in \(N\) (possibly impossible or unrestricted) intersected with linear inequalities. One solves \(vN\equiv u\bmod |D_a|\) by dividing through by \(\gcd(v,|D_a|)\) if it divides \(u\). Thus there is an exact arithmetic classification for every fixed period. To recognize a wrap-free cycle inventory at a given \(N\) take the complement of the accepted positive-wrap cases through \(S=N\). To recognize just the two usual cycles also exclude unwrapped rivals. No bounded period cutoff independent of \(N\) has been used. \(\square\)

[P] For \(3x+1\), every positive wrap cycle crosses \(2N/3\) strictly, since the equality \(3x+1=2N\) leads to zero and \(3x=2N\) is impossible on odds. Put \(z=x+1\). Odd steps are \(z'=3z/2-jN\), even steps \(z'=(z+1)/2\). An even vertex on a rival cycle has \(x\ge6\) since 2 and 4 feed 1. Thus its ratio is at most \(4/7\). At a wrap \(z'\le N/2\) so the unwrapped ratio loses a factor \(1+N/z'\ge3\). With \(R\) wrap edges,
\[
 3^R\le(3/2)^K(4/7)^{S-K}.                                            \tag{7}
\]

[P] A single-wrap all-odd cycle of period \(S\) exists precisely when \(S\ge3\) and \(D'_S=3^S-2^S\) divides \(N\). Starting just after the wrap,
\[
 z_j=3^j2^{S-j}N/D'_S,\qquad 0\le j<S .
\]
Closure and coprimality with 2 force divisibility. The coordinates are even, strictly increasing and at most \(N\) since \(2^S<3^{S-1}\) for \(S\ge3\). For \(S=1,2\) the last one exceeds \(N\). These cycles at fixed \(S\) have minimum proportional to \(N\), disproving universal entrance to a sublinear region even with zero allowed.

[P] For \(S\le5\), (7) permits only this case. The analysis below holds for every modulus \(N\ge5\), of either parity. For \(S=6\), two wraps require all odds. Consecutive wraps are impossible. A gap of two from a postwrap value at most \(N/2\) leaves at most \(N/8\), from which even four further steps cannot wrap. Two gaps of three repeat the same three-step fixed point. With one wrap at most one even step is possible. The all-odd divisor is 665. With \(h\) odd steps before the sole even step, measured from the postwrap start, \(0\le h\le4\) and
\[
 179z_0=64N-3^{5-h}2^h .
\]
The residues of \(N\bmod179\) in order are \(1,120,80,113,135\). For \(h=3,4\), \(27z_0/8>N\) already at the least representative and thereafter. In the other cases the complete list is

| [P] \(h\) | \(N\) | \(z_0\) | parameter |
|---|---|---|---|
| 0 | \(179t+1\) | \(64t-1\) | \(t\ge1\) |
| 1 | \(179t+120\) | \(64t+42\) | \(t\ge0\) |
| 2 | \(179t+80\) | \(64t+28\) | \(t\ge0\) |

[P] Substitution gives \(z_h\le N\) odd, \(2^{6-h}\mid z_h+1\), and final prewrap coordinate \(2(N+z_0)/3\le N\). The two increasing runs verify every intermediate bound. The unique wrap ensures primitivity. In particular the complete period-three, four and five tests are divisibility by 19, 65 and 211 respectively. By the Chinese remainder theorem the upper relative density among odd moduli with only the standard cycles is at most
\((18/19)(64/65)(210/211)(176/179)\).
For genuine absorption of all positive starts add the factor \(2/3\), since an odd edge goes to zero exactly when \(N\equiv2\bmod3\) (its source is \((2N-1)/3\)). Conversely in the absence of such an edge and extra cycles all positive starts hit 1. Infinitely many primes are \(1\bmod179\). Take an integer \(A>1\) divisible by 179 and all primes so far listed. Each prime divisor of \(1+A+\cdots+A^{178}\) is new and has order 179 for \(A\), since a divisor with \(A=1\) modulo it could only be 179. This proves infinitude by iteration.

[C] Examples are \(7,11,17\) at 19, \(15,23,35,53\) at 65, and \(63,95,143,215,323,126\) at the prime 359. At \(N=1261\) the cycle \(223,335,503,755,1133,439,659,989\) uses two wraps. For 5 even period one can occur. [P] An odd fixed point solves \(3x=2jN-1\), so \(j=1\) and \(N\equiv2\bmod3\) suffice and are necessary for a positive fixed point.

## 127.5 · First crossing and repeated crossings

[P] For a real initial \(u\) let \(K_a(u,dv)\) denote the possibly defective distribution at the first wrap. For each bit word of length \(t\ge1\) put \(B=\max_{0\le i<t}A_i\). Give weight \(2^{-t}\) to \(v=A_tu-j\) when
\[
 j\ge1,\quad j\le A_tu<j+1,\quad 0\le u<1/B .
\]
These are disjoint first-passage events on path space. For uniform start the unnormalized landing density is
\[
 g_a(v)=\sum_{t,w}\frac{2^{-t}}{A_t}
 \sum_{j=1}^{\lfloor a/2\rfloor}
 [0\le v<1]\,[v+j<A_t/B].                                             \tag{8}
\]
Integrating over \(u\) proves the formula. Successive landing laws are \(du\,K_a^r\) by the independence of the remaining bits. Their masses are \(\Pr(R\ge r)\), where \(R\) counts wrap times. This kernel retains the current position, so successive spacings need not be independent.

[P] For 3 let \(W=\sup_t A_t,\ c=\mathbb E(1/W)\). Then \(\Pr(R=0)=c\) for uniform start. The support in (8) lies below \(1/2\), and
\[
 \mathbb E_u R=u,\quad
 (2/3)u\le K_3 1(u)\le u,\quad
 \Pr(R\ge m)\le(1-c)2^{1-m},\quad
 \mathbb E[U_{\tau}\mid R>0]=(c-1/2)/(1-c),                              \tag{9}
\]
where \(\tau\) is first wrap time. Indeed conditional expected next position is current position minus the next wrap probability. Telescope, using almost sure convergence to zero and bounded convergence. After first wrap the expected additional count equals the landing position. Average over the initial uniform law and iterate the bound by \(1/2\). For a uniformly sampled **source of a wrapping edge**, the continuum landing is instead uniform on \([0,1/2)\) for 3. For 5 that source law gives density \((1+[v<1/2])/(3/2)\) by the two strips. A first visit from a random start is sampled by (8).

[P][C] The strict ascending ladder time \(\sigma=\inf\{t:A_t>1\}\) gives \(c=(1-f)/(1-g)\) for \(f=\Pr(\sigma<\infty),\ g=\mathbb E[A_\sigma^{-1};\sigma<\infty]\), by restarting at the record. Enumerate surviving paths by the number \(k\) of ones, adding the first-crossing multiplicity divided by \(2^t\) and \(3^k\) respectively. Reweight each prefix by \(A_t\), making ones have probability \(3/4\). The uncounted tail of either series at \(t=L\) is at most the tilted probability \(A_L\le1\), at most \(((1+\sqrt3)/(2\sqrt2))^L<(967/1000)^L\) by the negative half moment. The integer recurrence at \(L=1200\) gives
\[
 0.59298260011018<c<0.59298260011019 .
\]

[P] For 5, \(A_t\to\infty\) almost surely. Except for countably many initial positions admitting an exact zero, a last wrap would contradict subsequent unbounded growth. Thus \(R=\infty\) almost surely for uniform start. For **each fixed** \(m\) the proportion of deterministic starts with at least \(m\) wraps tends to 1, by applying Theorem 127.2 up to a fixed time then increasing it. This proves convergence of every fixed list of wrap times and positions to the successive kernel laws by tightness. In particular the no-wrap fraction tends to zero even if one allows never hitting 1. Infinite recurrence in the limiting process does not prove an infinite number of wraps on most finite graphs.

[P] For each finite \(N\) the full conditional first-landing distribution is the count in `landings.csv` divided by `wrap1` when positive. Equivalently, set \(F(x)=T_N(x)\) on wrapping sources, \(F(x)=F(T_Nx)\) elsewhere, with a cemetery value on cycles with no wrap. This first-hit convention gives the unique solution. When the start is drawn only from those that wrap **before first hitting 1**, stop at 1 as well. The two rules agree for \(3x+1\), and for every listed map once its ordinary cycle through 1 fits below \(N\).


## 127.6 · The deterministic tripling law, including the late mass

[R] The following are the precise imported statements. They are paper inputs, with no claim of independent formal verification. We give their hypotheses to make the deductions auditable. **Everything in §127.6 is conditional on inputs 1–3.** The positivity in input 3 and the existence of the basin density in input 1 are repository results carrying external-review flags (see the dependency map at the head of this dossier).

1. [R] (R1) Wave 112A, certified as [`orbit-height-laws-and-dirichlet-boundary.md`](./orbit-height-laws-and-dirichlet-boundary.md): Theorem 113.3 (5), the edit budget of §4 (changes at \(O(\log(2X))\) odd sources up to \(X\) to arbitrary positive outputs, halvings unchanged), §4.2 and §4.4 (9). For \(3x+d,\ d=1,-1,5\), including a fixed \(O(\log(2X))\) set of edited odd sources up to \(X\) with positive outputs and unchanged halvings, a fixed periodic basin \(B\) has density \(p_B\). On that basin any fixed initial shortcut word has its fair frequency times \(p_B\), independently of the scaled start. The joint peak limit is \(p_B\mathcal L(U,W)\), with \(U\) uniform independent of \(W\). The mass of starts in \(B\) below \(X\) with some \(T^t n>n\) at \(t>l\), divided by \(X\), tends to zero in the order \(\lim_{l\to\infty}\limsup_{X\to\infty}\).
2. [R] (R2) We also use its §4.1 digit lemma. For independent reversed gaps \(\Pr(G_i=g)=2^{-g}, g\ge1\), write \(s_j=\sum_{i\le j}G_i,\ F_m=d\sum_{j\le m}3^{j-1}2^{-s_j}\) with modular inverses. For a fixed number of prescribed final gaps, the joint law of \((s_m,F_m\bmod3^m)\) changes by \(O_A(m^{-A})\) in \(\ell^1\) upon refreshing its highest ternary digit. The cited analytic input is [Tao, §7.1, equations (7.7)–(7.10), Proposition 7.3](https://arxiv.org/pdf/1909.03562#page=35). The checked phase uses \(3^{2j-2}2^{1-s_{2j}}\) and the count tests pair sum 3. Conditioning on pair sums retains the total clock. The digit lemma includes the additional prefix-injectivity and Parseval argument of Wave 112A. Tao's proposition alone is not the peak theorem.
3. [R] (R3) Dossier 7, [`haar-table-natural-density-mazur.md`](./haar-table-natural-density-mazur.md) §1, Theorems A and B. Theorem B carries an External-Review Flag. On the unedited maps, for every \(f(n)\to\infty\) almost every start by natural density visits a value at most \(f(n)\). Every fixed positive odd 3-unit target has positive lower density of predecessors. Indeed refine to period 4. The two odd slots differ by 3 after one step and permute the two output classes, every reset offset is a 3-unit and all three maps preserve positivity.

**[P][R] Lemma 127.6 (progressions at a wrap).** For a fixed basin in input 1, the fixed-word assertion and clipping assertion extend to each fixed residue class modulo \(3^j\) with the same relative frequencies. In particular, starts counted in an interval of \(y/N\) along any one such class have the corresponding uniform real law and independent fair finite words on \(B\), multiplied by \(p_B\). The late-visit error remains negligible.

[P][R] **Proof.** It is important here that sorting by \(j\) ternary digits at the **start** does not falsely randomize shared records. First count odd starts up to \(X\) with a specified class \(r\bmod3^j\), normalized by \(3^j/X\). Run a fixed \(m\) odd returns and reverse the gaps. We can restrict the total \(s\le3m\), losing \(O(e^{-c_0m})\) after \(X\to\infty\), by the elementary exponential moment of geometric gaps and the parity bijection on progressions of odd modulus. Edits affect \(o(X)\) starts for each fixed \(m\) on this truncation by bounded inverse multiplicity before the first edit. In the unedited affine calculation the endpoint is
\[
 y=3^m2^{-s}x+F_m,\qquad
 y\equiv F_m+3^m2^{-s}r\pmod{3^{m+j}},\qquad y\text{ odd}.
\]
For fixed gaps the odd inputs are one class modulo \(2^{s+1}\). Intersecting with the ternary restriction gives exactly the displayed output progression, of stride \(2\cdot3^{m+j}\). Translating the endpoint interval to \(0<y\le Y=3^m2^{-s}X\) costs \(O_m(1)\) terms. The normalized count is therefore the expectation under the gaps of
\[
 \frac{3^{m+j}}{Y}
 \sum_{\substack{0<y\le Y,\ y\ {\rm odd}\\y\equiv F_m+3^m2^{-s}r\bmod3^{m+j}}}1_B(y).
\]
The expression is bounded by 2 for all large \(X\) at fixed \(m,j\). Restriction to a fixed list of first forward gaps just restricts the final reversed gaps, retaining its probability factor.

[P][R] To refresh the top \(j\) digits of \(F_m\bmod3^{m+j}\), append \(j\) prescribed dummy gaps. They add a known function of \(s_m\) to \(F_m\) and a constant to \(s_m\). Apply input 2 at precision \(m+j\) and translate back, which preserves uniformity over the top digit. Repeat on the lower precision using one fewer dummy gap. The resulting error tends to zero as \(m\to\infty\). The shift \(3^m2^{-s}r\) is now immaterial, and averaging the lifts removes the restriction exactly. Initial halvings change \(r\) by an invertible factor. Truncating their length and any unfinished gap at large constants converts this argument to every fixed bit prefix. Subtraction gives intervals. For the late error simply multiply the unrestricted estimate by \(3^j\). Finite horizon comparison followed by the late bound gives clipping, since the threshold \(UW=1\) has zero mass. \(\square\)

[P][R] In particular for \(B_1\) the ordinary \(3x+1\) basin of 1, write \(p=p_{B_1}\). Among \(1\le x<N\), the number reaching 1 with no preceding wrap is exactly \(\#\{x\in B_1:M(x)<N\}\), \(M(x)=\sup_i T^ix\). The cycle through 1 fits for every \(N\ge3\). The limiting fraction is **\(pc\)**. No density-one assumption was used.

### The complete component formula

[P][R] Partition the positive integers into ordinary components, where two starts are equivalent if their forward paths meet. A bounded component is the basin of a finite cycle \(C\). An unbounded component \(E\) consists of injective orbits meeting a chosen ray. Fix one representative of each \(E\). For sufficiently large \(N\) let \(H_E(N)\) be the first value on that ray at least \(N\), and \(z_E(N)=H_E(N)-N\). This is an actual one-wrap landing since the preceding value is less than \(N\) and \(a=3\). Each fixed representative works eventually. Use arbitrary placeholder labels for components too large for a particular \(N\), with total weight tending to zero as shown below.

[P][R] **Tightness of components.** The upper density of starts never hitting \([1,L]\) tends to zero as \(L\to\infty\). Otherwise choose increasing cutoffs \(X_i\) witnessing an excess for \(L=i\) and set \(f(n)=i\) on \(X_{i-1}<n\le X_i\), contradicting input 3. For each escape ray choose an odd 3-unit \(y\) on it beyond the mergers of all elements of \(E\cap[1,L]\), possible by following odd steps and stripping twos. Its predecessor set \(B_y\) is a fixed periodic basin after changing just the outgoing arrow of \(y\) to itself. This single edit lies within the budget of input 1. Input 1 gives its density and input 3 gives positivity. These sets exhaust \(E\) with upper-density error tending to zero. The same approximation uses finitely many components, those represented below \(L\), with one sufficiently far target on each escaping representative. It follows that all component densities \(p_C,p_E\) exist and sum to 1. Write \(P_b=\sum_Cp_C,\ P_e=1-P_b\).

**[P][R] Theorem 127.7 (joint terminal law; conditional on inputs 1–3).** Let \(R_N(x)\) be the total number of wraps, possibly infinite, and \(D_N(x)\) the terminal directed cycle, labeled by its actual list up to rotation. Write \(w_k=\Pr(R=k)\) in the uniform tripling model. The law over positive starts differs in total variation by \(o(1)\) from
\[
 \sum_{k\ge0} w_k\left(
   \sum_C p_C\,\delta_{(k,C)}
   +\sum_E p_E\,\delta_{(k+1+R_N(z_E(N)),\,D_N(z_E(N)))}
 \right).                                                            \tag{10}
\]
Here \(\infty+1=\infty\). For any bounded continuous test of the scaled **first** landing the unnormalized measure on starts that ever wrap is, up to weak error \(o(1)\),
\[
 g_3(v)\,dv+c\sum_Ep_E\,\delta_{z_E(N)/N}.                              \tag{11}
\]
In particular its mass tends to \(1-cP_b\). Divide by this positive number for the conditional law. This is a moving-measure formula, not an assertion that all escape terms have limits.

[P][R] **Proof.** Approximate the components by finitely many disjoint fixed targets as above, one ordinary cycle or one stopping target \(y\) per selected component. For each \(k\) and fixed \(h\), count paths whose \(k\)-th wrap occurs by \(h\), and which thereafter reach a selected target without another wrap before arrival. For \(k=0\) start the test at time zero. On each decorated prefix ending at the specified wrap the possible initial integers are a single class modulo \(2^t\) in an interval. The landing values therefore run along an interval in one class modulo \(3^K\) by (6) applied without closure. The limiting density in this real interval is exactly the affine pushforward from Theorem 127.2. A zero landing contributes negligibly at fixed \(h\). Lemma 127.6 applies at the landing, using the edited map for a stopping target. The criterion is that the stopped path's peak be below \(N\). Its conditional multiplier from real coordinate \(v\) is \(p_{\rm target}\Pr(vW<1)\), interpreted under integration. Thus after \(N\to\infty\) then \(h\to\infty\) these counts give \(p_{\rm target}w_k\), by the first-passage kernel.

[P][R] For fixed \(h\) and large \(N\) these events for different \(k\) are disjoint. From a reached fixed target there can be no wrap within the next \(h\) steps, since its ordinary prefix is fixed. Two different selected targets are in disjoint ordinary components. For a cycle target the actual future stays there after entry into the cycle. For an escape target the first subsequent wrap has landing \(z_E(N)\) exactly, because the representatives share a tail and their finite prefixes are below \(N\) eventually. Thereafter use the actual deterministic trajectory. First retaining finitely many \(k\)'s and targets, then increasing \(h\), captures arbitrarily close to total mass 1 by (9) and tightness. This proves (10) even for labels varying with \(N\). For the first landing count the early wraps by (8), with total mass \(1-c\), and apply the \(k=0\) argument for the late ones. Boundedness of tests controls the uncaptured mass. This proves (11). \(\square\)

[P][R] For \(3x+1\) let \(b_N\) denote the fraction of positive starts reaching 1. Formula (10) gives
\[
 b_N=p+\sum_Ep_E[\,D_N(z_E(N))=\{1,2\}\,]+o(1),\qquad
 p\le\liminf b_N\le\limsup b_N\le1-\sum_{C\ne\{1,2\}}p_C .             \tag{12}
\]
If all ordinary orbits are bounded the full wrap count converges in total variation to \((w_k)\) and \(b_N\to p\), even with multiple ordinary cycles. Without that assumption the first-landing density \(g_3/(1-c)\) alone need not account for all starts. On the original ordinary basin \(B_1\), early first crossings have the law \(p g_3(v)\,dv\) as a submeasure of all starts by the fixed-prefix assertion. Late first crossings within \(B_1\) are negligible by input 1.

### An obstruction on a positive fraction of moduli

**[P][R] Theorem 127.8 (conditional on inputs 1–3).** If one ordinary tripling orbit escapes, then for some \(\epsilon>0\), a set of moduli of positive lower density **within each parity** has at least an \(\epsilon\)-fraction of positive starts going to a single wrap cycle. For \(3x+1\) this proves that \(b_N\to1\) along a relative-density-one set of odd moduli, along all odd moduli, or along all integers, would each imply the frozen conjecture. Conversely Collatz gives all three limits. That direction uses Theorem 127.7, hence inputs 1–2, but not the positivity in input 3.

[P][R] **Proof.** Start an escaping tail at a fixed odd 3-unit \(y\). Write \(R_i\) for its successive strict record values starting at \(y\). The set of values on this injective path has density zero. Indeed for fixed \(t\) all but a fraction tending to \(\Pr(UA_t>\delta)\) of integers through \(X\) map after \(t\) ordinary steps to \([1,\delta X]\), by the unwrapped fixed-word argument. On the path the \(t\)-step map is injective. Its upper density is at most \(\delta+\Pr(UA_t>\delta)\). Let \(t\) increase, then \(\delta\) decrease. In particular there are \(o(X)\) records up to \(X\).

[P][R] For each interval \(R_{i-1}<N\le R_i\) of length \(l_i\), the first wrap from \(y\) lands at \(z=R_i-N\), running bijectively over \([0,l_i)\). For all sufficiently large records \(l_i<R_{i-1}\) by the bound \(R_i\le(3R_{i-1}+5)/2\). In either parity at least \(\gg_y l_i\) of the positive \(z<l_i\) reach \(y\) while remaining below \(l_i\) when \(l_i\) is large. Indeed apply input 1 to \(B_y\) with the single edit, clipping at \(l_i\) and fixing the first bit. The mass per parity divided by \(l_i\) tends to \(p_y\) times the positive conditional clipping coefficient times \(1/2\). Positivity follows from \(W<\infty\) almost surely. Thus both parities of \(N\) occur with a fixed positive proportion. For each such modulus, \(y\) returns to itself through a wrap. Every start reaching \(y\) below \(N\) belongs to its basin, of fraction at least \(p_y c+o(1)>0\).

[P][R] The complete intervals ending at or below \(X\) cover length at least \((2X-5)/3-O_y(1)\), since the next record exceeds \(X\). Intervals of bounded length cost \(o(X)\) in total. Hence the stated lower densities hold. A rival ordinary cycle has positive density by input 3 and excludes convergence by (12). Conversely if Collatz holds, \(p=1\) and (12) applies. \(\square\)

[H] The graph analysis provides no bound tending to zero for the mean missing fraction independently of Collatz. The record-interval proof is an integer counting argument. It does not put primes in the selected subsets. Density limits along primes and the limiting frequency of graphs with exactly the standard cycles remain unresolved here.


## 127.7 · Exact graph census

[C] The ranges are all odd \(3\le N\le2001\) and the greatest primes at most 10,000, 50,000, 100,000, 250,000, 500,000, 750,000 and 1,000,000. `graphs.csv` has one row per graph, `cycles.csv` one row per cycle including every vertex in forward order and the full basin, and `landings.csv` one row per nonempty first-landing bucket. There are 4,028 graphs. All fractions use positive starts divided by \(N-1\). The zero basin in the files includes zero. The column `hit1` counts actual visits to 1 including time zero, even when 1 is transient. A cycle's listed basin includes the cycle.

[C] The small range has 1,001,000 positive starts per map pooled over moduli. Columns count components summed over moduli, wrap cycles summed, moduli with no wrap cycle, largest period observed, hits of 1, at least one wrap, at least two wraps and infinitely many wraps.

| [C] map | components | wrap cycles | none | largest | hit 1 | ≥1 | ≥2 | infinite |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| \(3x+1\) | 2347 | 347 | 684 | 57 | 896380 | 571552 | 216383 | 102363 |
| \(3x-1\) | 4051 | 122 | 883 | 14 | 372649 | 360886 | 48641 | 1927 |
| \(3x+5\) | 5086 | 156 | 856 | 27 | 137651 | 387237 | 64171 | 4124 |
| \(5x+1\) | 5498 | 1657 | 160 | 102 | 362808 | 906730 | 786232 | 335677 |

[C] Here the two standard cycles are \(\{0\}\) and \(\{1,2\}\). For \(3x+1\) there are 285 moduli with one extra cycle and 31 with two. All extras wrap. Among the 684 with none, 237 lose positive starts to zero. The smallest 1-basin fraction is \(526/931\) at \(N=1863\). Of 302 odd primes in this range, 233 have just the two standard cycles and 112 send all positive starts to 1.

[C] Large-prime comparison. For 3 the entries are hits of 1 and at least one wrap. All seven have just the usual two cycles. For 5 the entries are component count, longest period, wrap cycle count, hits of 1, at least one wrap and infinitely many. The other maps and all second crossings are in `summary.txt` and `graphs.csv`.

| [C] \(N\) | 3 hit | 3 wrap | 5 comp. | longest | wrap cycles | 5 hit | 5 wrap | 5 infinite |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|9973|9972|3863|8|81|4|1311|9689|7119|
|49999|49998|20222|10|64|6|3506|49176|44806|
|99991|99990|41033|7|91|3|56874|98683|39198|
|249989|249987|101216|8|237|4|144042|247801|53449|
|499979|499977|202202|8|348|4|40201|496423|175919|
|749993|749991|301695|14|241|10|87446|743859|163947|
|999983|999981|404266|8|758|4|120754|992763|742692|

[P] In the benchmark of independent uniform outgoing edges, the expected number of cycles of length \(l\) is \((N)_l/(lN^l)\), by listing oriented cycles and dividing by rotations. Summation gives \(\tfrac12\log N+O(1)\) components. Indeed up to \(\sqrt N\) the product differs from one by at most \(l(l-1)/(2N)\), and afterwards is bounded by \(\exp(-l(l-1)/(2N))\). The expected total cyclic population is \(\Theta(\sqrt N)\). So is the expected longest length, since the number in \([\sqrt N,2\sqrt N]\) has mean bounded below by a positive constant by the product formula, and second moment at most its mean plus its squared mean by disjointness of distinct compatible cycles. Cauchy–Schwarz gives a positive chance of one. These are different benchmarks for the **number** of cycles and their **lengths**.

[C] At 999983 the longest quintuple cycle has minimum 21, length 758, basin 532990, 57 wrap edges and scaled mean \(132251921/757987114>0.17\). The component through 1 has 120754 vertices and its cycle has period five. At 99991 the longest period is only 91 and 56874 positive starts hit 1. [P][C] The first mean lies outside the ACIM enclosure. The ACIM gives a long-time law for the continuum process, with mean wrap **quotient** \(\int x h(x)\,dx/2\) by taking expectations in (2) at stationarity. It assigns zero mass to specific lattice vertices. It makes no prediction by itself for absorption in a particular finite component. [H] A square-root period law, a logarithmic component law, selection of the ACIM by long cycles and a limiting 1-basin fraction for 5 are not established.

# II · Continent 128

## 128.1 · The exact forward strata

**[P] Theorem 128.1.** For a reduced positive fraction \(p/q\) with \(q=3^e q_0\) odd, \((q_0,6)=1\), the factor \(q_0\) is invariant. After \(j\) odd steps the denominator is \(3^{\max(e-j,0)}q_0\).

[P] **Proof.** A halving of an even numerator preserves coprimality. On an odd step the numerator before reduction against the odd denominator is \((3p+q)/2\). Its gcd with \(q\) is exactly \((3p,q)=(3,q)\). Even if \(e=1\) and \(3\mid p+q_0\), only the one available factor cancels. The reduced numerator may then be divisible by 3. Until the \(e\)-th odd step let \(p_0=p\), \(a_i=v_2(p_i)\) and
\[
 p_{i+1}=\frac{p_i/2^{a_i}+3^{e-i-1}q_0}{2},\qquad 0\le i<e .
\]
The exact entrance time is \(\sum_{i<e}(a_i+1)\). All \(p_i\) are positive integers. An a priori bound is \(\sum_{i<e}(1+\lfloor\log_2 b_i\rfloor)\) where \(b_0=p,\ b_{i+1}=\lfloor(b_i+3^{e-i-1}q_0)/2\rfloor\), by induction. For \(e=0\) both sums are empty. Every positive numerator eventually becomes odd under successive halvings. Thus no cycle has a 3-divisible reduced denominator. \(\square\)

[P] The exact stratum is \(\{m/q_0:m>0,(m,q_0)=1\}\). The intersection \(\mathbb Z[1/2]\cap q_0^{-1}\mathbb Z\) is just \(\mathbb Z\) for odd \(q_0\). On the exact stratum multiplication by \(q_0\) conjugates the rational map to the shortcut \(3m+q_0\) on the indicated coprime numerators. On the whole lattice of denominator dividing \(q_0\) the same scaling permits noncoprime numerators. For comparison, the 3-collapse of Theorem 128.1 gives \(1/3\mapsto1\), whereas the 3-free point \(1/5\mapsto4/5\) keeps its denominator.

## 128.2 · Marked words, necklaces and existence

[R] [Lagarias, *The set of rational cycles for the 3x+1 problem*, Acta Arith. 56 (1990), 33–53](https://eudml.org/doc/206298), Theorem 2.1, §3.1, Theorems 3.1–3.3 and §4.2. (At Stage 2 the content attributed here was confirmed against the EuDML record and the author's annotated bibliography, [arXiv:math/0309224](https://arxiv.org/abs/math/0309224). The equation-level locators were not reopened.) The paper treats signed rational cycles. Its existence and finiteness conjectures in §3.1 concern primitive cycles of the integer extension. We restrict to positive cycles throughout. Theorem 3.3 already gives near-linear multiplicity on an infinite subsequence via divisors of \(4^k-3^k\). Theorems 3.1–3.2 identify the obstruction of long periods and large cancellations. Below we count at specified exact denominators and distinguish marked words from orbits.

[P] For \(w=(b_0,\ldots,b_{S-1})\) with \(K\ge1\) ones at \(i_1<\cdots<i_K\) put
\[
 Q(w)=\sum_{j=1}^K2^{i_j}3^{K-j},\qquad D=2^S-3^K .
\]
Composition and the rotation identity in (6) with \(d=1,j_i=0\) give the unique rational periodic point \(Q/D\) with that marked word. Indeed \(D\) is odd, and by reducing the rotated equations modulo 2 the successive numerator parities are exactly the given bits. Positivity is equivalent to \(D>0\). Distinct marked words of a fixed length give distinct points by determinism. Primitive words modulo rotation correspond to least-period cycles. The exact denominator criterion is
\[
 q=D/\gcd(D,Q)\quad\Longleftrightarrow\quad
 q\mid D,\quad D/q\mid Q,\quad (Q/(D/q),q)=1 .                          \tag{13}
\]
With \(D>0\), any repeated word has reduced denominator at most the smaller positive raw gap of its primitive root. Thus \((D,Q)=1\) implies primitivity. Here \(C^+(q)\) counts cycles once, without marking, with exact denominator \(q\), allowing \(+\infty\).

[P] The word \(1^K0^{S-K}\) gives \(Q=3^K-2^K\). For \(K=1\) this proves existence at every \(2^S-3,\ S\ge2\). For \(K=2\) the two-circuit word with ones at 0 and 2 has \(Q=7\), primitive for \(S\ge5\). At \(S\equiv0,2\bmod3\), 7 does not divide \(2^S-9\), so the full gap occurs. At \(S\equiv1\bmod3\) the exact denominator is \((2^S-9)/7\). For instance \(S=7\) gives 17 from \(D=119\), missing the other prime 7. The larger prime 17 also divides 119 when the adjacent-ones word gives \(Q=5\) and exact denominator 119. Being a divisor is insufficient.

[P] Every admissible integer \(m\) divides some positive gap by taking both exponents multiples of \(\varphi(m)\) with \(S\) sufficiently large. For each prime divisor \(p\ge5\) of any such gap there exists a word realizing a denominator divisible by the **full** \(p\)-part of the gap. Swap an adjacent \(10\) to \(01\) in a word of the given weight. The numerator difference is a 2,3-unit of the form \(2^i3^j\), so at least one numerator is nonzero modulo \(p\). This conclusion is prime by prime. It does not suppress the other factors. [H] Existence at every exact prime is left open. One bounded positive orbit of the integer \(3x+q\) rule with coprime start would suffice for that \(q\), since coprimality is invariant. No all-start boundedness hypothesis is needed for this implication.

[P] A useful exact range check is
\[
 3^K-2^K\le Q(w)\le2^{S-K}(3^K-2^K).
\]
It follows by moving the ordered ones to their extremes. A marked point below 1 is possible precisely when \(2\cdot3^K<2^S+2^K\). At \(D=5,S=5,K=3\), every marked point exceeds 1, despite the prime gap. The condition \(Q<D\) concerns the marked point only. No claim of containment of its whole orbit follows.


## 128.3 · A sieve at fixed weight

**[P] Theorem 128.2 (prescribed cancellation).** Fix \(0<\epsilon<1/2\) and a weight \(K\) with \(\epsilon S\le K\le(1-\epsilon)S\), and choose \(w\) uniformly among length \(S\) words with exactly \(K\) ones. More generally than required take any positive \(D\le e^{c_1 S}\) coprime to 6. For \(m\mid D,\ \log m\le S^{1/2-\delta}\) with fixed \(0<\delta<1/2\),
\[
 \Pr((Q,D)=m)=\frac1m\left(\frac{\varphi(D/m)}{D/m}
                   +O_{A,\epsilon,\delta,c_1}(S^{-A})\right)            \tag{14}
\]
for each fixed \(A>0\). The constants do not depend on the factorization. The same estimate holds with \(Q\) replaced by \(uQ+v\) for \((u,D)=1\). We prove the estimate in three steps.

### Step 1 · Modular mixing within one weight

[P] For every \(M\ge2\) coprime to 6 and every residue \(r\),
\[
 \left|\Pr(Q\equiv r\bmod M)-1/M\right|
 \le C(S+1)\exp(-c S/\log(2M)).                                        \tag{15}
\]
Here \(c,C>0\) depend only on \(\epsilon\). Start with independent bits of bias \(p=K/S\). Reveal disjoint pairs at positions \(2i,2i+1\) **from right to left**, leaving a final singleton at the high end visible if needed. Reveal the weight \(h_i\in\{0,1,2\}\) of each pair. Conditional on weights the mixed pairs have independent fair orientations. Their respective numerator differences are
\[
 c_i=4^i3^{H_i},\qquad H_i=\sum_{\ell>2i+1} b_\ell .
\]
These coefficients are known before revealing the current pair weight. The difference is exact because contributions of all earlier pairs depend only on the number of ones to their right. For frequency \(0<\xi<M\) set \(r_i\) to the centered integer representative of \(\xi c_i\bmod M\). None vanish and
\[
 4r_{i-1}\equiv 3^{h_i}r_i\pmod M .
\]
If both representatives have absolute value \(<M/14\), congruence is integer equality by \(4+9<14\). A run of \(l\) small representatives forces the rightmost one divisible by \(4^{l-1}\), since every \(3^{h_i}\) is odd. Thus every block of \(2+\lceil\log_4 M\rceil\) pairs has a large representative.

[P] At such an opportunity the mixed orientation costs a Fourier factor at most \(\cos(\pi/14)<1\) in modulus. Before the weight is drawn the chance of a mixed pair is \(2p(1-p)\). To see that adaptivity is harmless, in each block use only its first opportunity when scanning from the right. Its conditional expected attenuation is at most \(1-2p(1-p)(1-\cos(\pi/14))<1\), uniformly in the past, by splitting according to the position of the first opportunity. The other factors have modulus at most one. Iterated conditioning over blocks gives the exponential bound. Inserting the indicator of total weight \(K\) before averaging orientations does not change this upper bound, since the indicator depends only on weights. Dividing by the probability of the modal binomial value \(K\), at least \(1/(S+1)\), handles conditioning. Fourier inversion, with the \(1/M\) normalization, proves (15).

### Step 2 · A bound for very large moduli

[P] For the same weight range and \(M\) coprime to 6, uniformly in \(r\),
\[
 \Pr(Q\equiv r\bmod M)\le C(S+1)e^{-c'\min(S,\log M)} .                 \tag{16}
\]
Use the first \(l=\min(S,\lfloor\log_3 M\rfloor)\) bits under the independent law. With the suffix fixed, \(Q=3^{K_{\rm suffix}}Q_{\rm prefix}+2^l Q_{\rm suffix}\). The prefix numerator is in \([0,3^l)\), since replacing zeros by ones never decreases it and the all-ones value is \(3^l-2^l\). At a fixed prefix weight distinct words have distinct numerators. For example the least one position is the binary valuation of the numerator, and after subtracting its known term one recovers the rest by induction. Under the total-weight restriction there is at most one allowable prefix per suffix, since the prefix weight is fixed and \(3\) is a unit. Its independent mass is at most \((1-\epsilon)^l\). Divide by the modal probability as before. This also proves (16) for affine unit transforms.

### Step 3 · Keeping exactly the desired gcd

[P] Require \(m\mid Q\) and exclude \(mp\mid Q\) for every prime \(p\mid D/m\), including those already dividing \(m\). First restrict to \(p\le S^B\), with \(B>A+4\). Bonferroni inequalities compare the probability with the two neighboring truncated inclusion-exclusion sums at orders \(\lfloor(\log S)^2\rfloor\) and one more. Products \(d\) of the selected primes have \(\log d=O_B((\log S)^3)\), and there are at most \(\exp(O_{B,c_1}((\log S)^3))\) terms, since there are \(O_{c_1}(S)\) prime divisors. Each main term is \(1/(md)\) by (15), with error negligible even after multiplying by \(m\) and the number of terms. Indeed \(S/\log(2md)\gg S^{1/2+\delta}\) eventually. The modulus 1 incurs zero error. The truncated main terms differ from the product by at most \(m^{-1}(\sum_{p\le S^B}1/p)^l/l!\) at the first omitted order \(l\), using the independent Bernoulli model for this numerical product. The harmonic bound \(O_B(\log S)\) suffices for a superpolynomial saving.

[P] For \(S^B<p\le\exp(S^{1/2-\delta/2})\), apply (15) to \(mp\). The errors remain negligible after summation and multiplication by \(m\). The sum of main terms is \(O(S^{1-B}/m)\). Above this range use (16) on \(p\) alone. Its saving \(\exp(-c'S^{1/2-\delta/2})\) dominates \(m\) and every fixed polynomial. Finally the omitted factors of the numerical Euler product change it by \(O(S^{1-B})\). This proves (14). For later use, the product is \(\gg_{c_1}1/(S+1)\) since the \(j\)-th distinct prime is at least \(j+1\), so these absolute errors also give relative estimates. \(\square\)

[P] For the actual gap, words with gcd exactly \(m=1\) now give
\[
 C^+(D)\ \ge\ \frac{\binom SK}{S}
  \left(\frac{\varphi(D)}D+O_A(S^{-A})\right).                          \tag{17}
\]
Precisely, the right side counts the least-period \(S\), weight \(K\) cycles at this exact denominator. Rotation preserves the gcd by (13). For a general \(m\) in (14) one may subtract at most \(\sum_{l\le S/2}2^l\) repeated words before dividing by \(S\). In the central slices used below this is exponentially negligible.

### 128.3a · How many marked numerators are below the gap?

**[P] Theorem 128.3.** Suppose \(K/S\to\alpha\in(0,\log_3 2)\). Let \(b_j'\) be independent Bernoulli bits of bias \(\alpha\), and define
\[
 Y_\alpha=\sum_{j\ge1}2^{-j}b'_j3^{b'_1+\cdots+b'_{j-1}},
 \qquad \pi_\alpha=\Pr(Y_\alpha<1).
\]
Then \(0<\pi_\alpha<1\) and the number of marked words with \(0<Q<D\) and \((Q,D)=1\) is
\[
 (\pi_\alpha+o(1))\frac{\varphi(D)}D\binom SK .                         \tag{18}
\]
The formula counts marked points. Dividing by \(S\) gives a lower bound on cycles with at least one such point. In fact a fraction \(1-o(1)\) of the coprime necklaces in that slice have such a point.

[P] **Proof.** In reverse order the finite sum for \(Q/2^S\) is just the first \(S\) terms in this display, sampled without replacement. For sufficiently small fixed \(t\in(0,1)\), \((1+(K/S)(3^t-1))/2^t\le r<1\) eventually, by the slope restriction. For the count \(Z_j\) of ones in the last \(j\) bits,
\[
 \mathbb E 3^{tZ_j}\le(1+(K/S)(3^t-1))^j .
\]
Expand the product and use \((K)_i/(S)_i\le(K/S)^i\) on any specified set of bits. Thus the expected \(t\)-power of the tail after \(l\) terms is \(O(r^l)\) by subadditivity. The same estimate applies to the independent series, proving finiteness.

[P] Conditional on any suffix of length up to \(\gamma S\) for sufficiently small fixed \(\gamma>0\), the remaining weight ratio stays in a fixed compact subinterval of \((0,1)\). The suffix adds a fixed constant and multiplies the prefix numerator by a power of 3. Equation (14) thus makes the probability of coprimality uniformly \((1+o(1))\varphi(D)/D\) given such a suffix. For terms beyond \(\gamma S\) even dividing the exponential tail bound by the unconditional coprimality probability costs only a polynomial factor. Hence the same weak limit holds under coprimality. Fixed suffixes converge to independent biased bits and \(D/2^S\to1\).

[P] The limiting law has no atoms. A largest atom at a positive \(x\) would require an equally large atom at \(2x\) by the zero branch of the distributional recursion \(Y=(b+3^bY')/2\). Iteration contradicts finite mass. Zero requires all zeros. Initial zeros give positive chance of a small sum, and initial ones give positive chance of a sum above one. This proves (18). For the last assertion, average the marked indicator over rotations. The mean tends to \(\pi_\alpha\), and its second moment tends to \(\pi_\alpha^2\). Indeed two uniform rotations have disjoint last \(l\) bits except with probability \(O(l/S)\). For fixed disjoint blocks the joint independence from the coprimality event follows as follows. Condition on the bits in both blocks and everything outside the longest remaining linear interval. That interval has length at least \((S-2l)/3\). Its weight is in the interior except with exponentially small unconditional probability by the same sampling bounds for ones and zeros. Given the exterior and total weight, the numerator is an affine unit transform of its numerator. Apply (14) on the interval, then remove the \(l\)-term truncations by the individual tail estimates and absence of atoms. Thus the variance tends to zero. All coprime words have least period \(S\), so the marked and necklace sampling of this rotational average agree. \(\square\)

[P] The entropy in (17)–(18) is \(H_2(\alpha)=-\alpha\log_2\alpha-(1-\alpha)\log_2(1-\alpha)\), since the binomial probability at its mode lies between \(1/(S+1)\) and 1. For these fixed slopes \(\log_2 D=S+o(1)\). The boundary value \(H_2(\log_3 2)\) is below the maximum 1 at \(\alpha=1/2\). Formula (18) is not uniform in a shrinking critical window. Its range test can fail there as §128.2 shows.

## 128.4 · Multiplicity, cumulative counts and support

**[P] Theorem 128.4.** For prime \(k\to\infty\) put \(D_k=4^k-3^k\). Then
\[
 C^+(D_k)\ge(1-o(1))\frac{\binom{2k}k}{2k}
 \gg\frac{D_k}{(\log D_k)^{3/2}}.                                      \tag{19}
\]
For every sufficiently large \(X\),
\[
 \max_{q\le X}C^+(q)\gg\frac{X}{(\log X)^{3/2}},\qquad
 \sum_{q\le X}C^+(q)\gg\frac{X}{\log X},                               \tag{20}
\]
where sums and maxima use admissible denominators. The first bound in (20) holds for \(\gg\sqrt{\log X}\) different \(q\) at once. The unrestricted limsup exponent is at least 1, interpreting infinite counts in the extended sense.

[P] **Proof.** A prime \(p\mid D_k\) has order exactly \(k\) for \(4/3\bmod p\), since order one would divide \(4-3\). Hence \(p\equiv1\pmod k\), so \(p\ge2k+1\), and there are \(O(k/\log k)\) such primes. Their reciprocal sum is \(O(1/\log k)\). Use (17) and the central binomial estimate.

[P] For all \(X\) take \(S=\lfloor\log_2 X\rfloor\) and \(K\) in the central interval \(|K-S/2|\le\sqrt S\) of size \(L\). For \(5\le p\le S^2\) prime, the congruence \(3^K\equiv2^S\pmod p\) occupies at most \(1+L/\operatorname{ord}_p(3)\) places. The order is at least \(\log_3(p+1)\). The series \(\sum_p1/(p\log p)\) converges, since primes in \((n,2n]\) divide \(\binom{2n}n\le4^n\), giving \(O(n/\log n)\) per dyadic block. Thus the **average** reciprocal sum over primes dividing \(D\) is \(O(1)+O(\log\log S/L)\). The primes above \(S^2\) contribute at most \(O(S)\cdot S^{-2}=O(1/S)\) to each gap. At least half the weights therefore have \(\varphi(D)/D\gg1\) by \(-\log(1-1/p)\le2/p\). Their gaps are distinct and \(\sim2^S\). Each \(\binom SK\gg2^S/\sqrt S\), since the central coefficient has that lower bound by the binomial variance bound and unimodality, and moving by \(\sqrt S\) loses only a constant by the product of consecutive ratios. This proves (20). \(\square\)

[P] A sharper exact baseline is available for periods at most \(L=\lfloor\log_2 X\rfloor\). Let \(C_{\le L}^+(q)\) impose this cutoff. Möbius inversion on repetitions gives
\[
 \sum_{q\le X}C_{\le L}^+(q)
 =\sum_{S=1}^L\frac1S\sum_{\substack{K\ge1\\3^K<2^S}}
   \sum_{j\mid(S,K)}\mu(j)\binom{S/j}{K/j}
 \ \sim\ \frac{2^{L+1}}L.                                             \tag{21}
\]
Indeed every such denominator fits, positivity is unchanged by repetition, and the omitted high-weight tail is \(O(2^{H_2(\log_3 2)S}\cdot(S+1))\) by the binomial bound. Repeated words and zero contribute \(O(2^{S/2}+1)\). Summing the leading terms backwards gives the geometric factor 2. The dyadic floor matters.

### Many denominators from a single central slice

**[P] Theorem 128.5.** Let \(B(X)=\#\{q\le X:C^+(q)>0\}\). Then
\[
 \log\log B(X)\ \ge\ (\log2-o(1))\frac{\log\log X}{\log\log\log X}.       \tag{22}
\]
In fact the construction realizes all its denominators with multiplicity at least \(q^{1-o(1)}\).

[P] **Proof.** Let \(k\) be the product of the first \(n\) odd primes, \(4^k\le X\), choosing \(n\) maximal. Then \(\log k\sim n\log n\) and \(n\sim\log\log X/\log\log\log X\). For completeness the \(i\)-th prime is \(O(i\log(2i))\) from \(4^m/(2m+1)\le\binom{2m}m\le(2m)^{\pi(2m)}\), since each prime contributes at most \(2m\) by the factorial valuation formula. The trivial lower bound \(i+1\) and summation give the asymptotics, including for the next product.

[P] Fix \(0<\alpha<1/2\). For each \(d\mid k\) formed from exactly \(\lfloor\alpha n\rfloor\) primes, \(d\le k^{\alpha+o(1)}\), and \(4^d-3^d\) has a prime \(r_d\) at which \(4/3\) has order exactly \(d\) for all large \(n\). Here is a direct proof. For \(D_j=4^j-3^j\) set \(V_d=\prod_{j\mid d}D_j^{\mu(d/j)}\). For a prime \(r\mid D_d\) with order \(e\), expanding a power by the binomial theorem gives \(v_r(D_{el})=v_r(D_e)+v_r(l)\). Indeed an exponent prime to \(r\) preserves the valuation and an exponent \(r\) increases it by one since \(r\) is odd and \(r\nmid6\). Möbius summation gives valuation \(v_r(D_d)\) if \(e=d\), 1 if \(d/e\) is a positive power of \(r\), and zero otherwise. Thus \(V_d\) is integral and at most \(d\) absent an order-\(d\) prime. But
\[
 \log V_d\ge\varphi(d)\log4-\sum_{j\ge1}|\log(1-(3/4)^j)|
 \ge \varphi(d)\log4-12 .
\]
The last sum is bounded by \(4\sum(3/4)^j\). Here \(\varphi(d)\ge2^{\lfloor\alpha n\rfloor}\) outruns \(\log d\). This proves the assertion.

[P] The \(L=\binom n{\lfloor\alpha n\rfloor}\) primes \(r_d\) are distinct and all divide \(D_k\). For every subset take \(m\) the product of its primes. Then \(\log m\le L k^{\alpha+o(1)}\log4=k^{\alpha+o(1)}\). Take \(S=2k,\ K=k\) and \(0<\delta<1/2-\alpha\) in (14). Each of the \(2^L\) distinct denominators \(D_k/m\) occurs on at least \(2^{S-o(S)}\) primitive words by (14) after removing repetitions. Division by \(S\) does not change that exponent. Consequently \(\log\log B(X)\ge n H_2(\alpha)\log2-o(n)\). Taking the liminf for each fixed \(\alpha\), then letting \(\alpha\uparrow1/2\), proves (22). \(\square\)


## 128.5 · What can be bounded above

**[P] Finite criteria.** For \(L\ge2\) define
\[
 m_{S,K}=\frac{K}{3\log(2^S/3^K)},\qquad
 M_L=\max_{\substack{S\le L,\ 1\le K\\3^K<2^S}}m_{S,K}.
\]
If \(y\) is the least real point on a cycle, multiplying its step ratios gives
\[
 0<\log(2^S/3^K)=\sum_{\text{odd }x}\log(1+1/(3x))\le K/(3y).
\]
Thus \(C^+_{\le L}(q)\le\lfloor q M_L\rfloor\). Different cycles cannot share a minimum numerator. The bound is effective using rational arithmetic alone by replacing \(m_{S,K}\) by \(K2^S/(3D)\) via \(\log t\ge1-1/t\). More precisely a bound for \(\sum_{q\le X}C^+_{\le L}(q)\) is
\[
 \sum_{\substack{S\le L,\ K\ge1\\3^K<2^S}}
 \min\!\left(\frac{\binom SK}{S},
 \sum_{\substack{q\mid D\\q\le X}}\lfloor q\,m_{S,K}\rfloor\right).     \tag{23}
\]
The support without any period cutoff is at most the number of integers \(1,5\bmod6\) through \(X\), namely \(X/3+O(1)\).

[R] [Lagarias, §3.2, equation (3.3) and the logarithmic separation immediately preceding it](https://eudml.org/doc/206298) gives \(|S\log2-K\log3|\gg S^{-C}\) for \(1\le K\le S,\ S\ge2\), with some absolute constant \(C\). The two powers are distinct. This is the only non-elementary arithmetic input to the next upper estimate. It is a standard Baker-type separation of two logarithms. Its equation-level locator was not reopened at Stage 2.

[P][R] It follows that \(M_L=O(L^{C+1})\). For every fixed \(\beta\ge1\),
\[
 \sum_{q\le X} C^+_{\le\beta\log_2 X}(q)= X^{1+o(1)},\qquad
 \max_{q\le X} C^+_{\le\beta\log_2 X}(q)= X^{1+o(1)}.                   \tag{24}
\]
The lower bounds are (20) with the same cutoff. For the upper bound there are \(O(L^2)\) raw gaps. Each has \(2^{o(L)}\) divisors, since \(j+1\le p^{\epsilon j}\) for \(p\ge2^{1/\epsilon}\), and for the finitely many smaller primes the factor costs \(O_{p,\epsilon}(1)p^{\epsilon j}\). Multiply over prime powers and then let \(\epsilon\downarrow0\). Apply (23). This is consistent with Theorem 114.2 of [`orbit-height-laws-and-dirichlet-boundary.md`](./orbit-height-laws-and-dirichlet-boundary.md), which does not sum over unrestricted periods.

[P][R] In particular \(\limsup_{q\to\infty}\log C^+_{\le\beta\log_2 q}(q)/\log q=1\) for fixed \(\beta>1\), using (19) since \(\log_2 D_k=2k+o(1)\). At \(\beta=1\) the cutoff in this **individual** formulation can exclude the very slice used in (19), unlike (24). We use \(\log0=-\infty\).

[H] For the untruncated \(C^+(q)\), we prove \(\theta_{\rm cyc}\ge1\) and \(\limsup C^+(q)=\infty\). We do not prove \(\theta_{\rm cyc}=1\), an unrestricted finite upper bound for the cumulative count or maximum, or finiteness for each \(q\). Even a bound for a cumulative sum at a single \(X\ge1\) would imply finiteness at \(q=1\). An upper estimate on the tail in period is essential.

[P] A direct obstruction to a uniform logarithmic existence argument is that among \(q\le X\) only \(X^{o(1)}\) can occur with period at most \(\beta\log_2 X\) by the divisor count. Yet (14) shows every fixed admissible \(m\) divides infinitely many realized exact denominators. Take \(k\) large through multiples of \(\varphi(m)\) so \(m\mid4^k-3^k\), and use the **coprime** slice at that full gap. Divisibility coverage can therefore coexist with very sparse exact coverage at short periods.

## 128.6 · Census by exact denominator

[C] `rational.csv` includes all detected cycles for every \(1\le q\le1009,\ (q,6)=1\). For each such \(q\) all positive coprime numerators through 100,000 were followed until a proved periodic destination. This includes every cycle of minimum numerator at most 100,000, and may find larger ones. The column `hits` counts only starts through **10,000**, with denominator `starts` for the exact finite fraction. The columns `min` and `peak` are integer numerators. Divide by \(q\) for rational coordinates. `cancel_bits` is the binary length of \(D/q\), including length one for 1.

| [C] family | denominators | detected cycles | hit through 10,000 | minimum ≤100,000 | total starts through 10,000 | one detected |
|---|---:|---:|---:|---:|---:|---:|
| admissible through 1009 |337|1230|1216|1227|3073326|89|
| primes 5 through 1009 |167|594|593|594|1656426|51|
| admissible through 501 |167|628|617|628|1523532|46|

[C] Exactly one cycle was detected at each of these primes. Every other prime in the stated range has at least two proved distinct cycles.

~~~text
7 19 31 41 43 53 67 89 107 109 113 139 157 179 197 211 227
271 277 293 367 397 401 449 461 463 521 541 563 569 619 631 641
653 683 691 701 709 739 751 761 809 821 853 857 877 941 947 953 971 977
~~~

[C] The complete singleton lists for both composite-inclusive ranges are in `summary.txt` under `one`. The prime multiplicity histogram is

| [C] detected |1|2|3|4|5|6|7|8|9|10|11|12|13|18|19|23|52|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| primes |51|39|30|15|7|4|9|2|1|2|1|1|1|1|1|1|1|

[C] At \(q=563\) the minimum 19 has period 426 with 215 odd steps and peak 58486. The cancellation multiplier has 417 bits. All 9983 eligible short starts reach it. At \(q=499\) the 52 cycles include minimum 10849, length 16 and weight 10, with zero short hits. At \(q=551\) three detections even have minima above 100,000. Among 594 prime-denominator detections, 92, 304, 517 and 593 have periods at most 10, 30, 100 and 300 respectively. Exactly 450 have minimum below \(q\), and 81 have no cancellation. The minimum test determines whether **some rotation** has \(Q<D\).

[C] Independent word slices in `words.csv` use every \(2\le S\le24\), tabulating only positive-gap nonzero weights. The last column below counts cycles contributed by this slice alone. The two middle restrictions on \(Q\) are marked-word counts.

| [C] \(S,K\) | \(D\) | all | coprime | \(Q<D\) | both | full-gap cycles |
|---|---:|---:|---:|---:|---:|---:|
| 8,4 |175|70|40|16|9|5|
| 14,7 |14197|3432|3430|906|906|245|
| 16,10 |6487|8008|7296|0|0|456|
| 22,11 |4017157|705432|674674|191371|183032|30667|
| 24,11 |16600069|2496144|2496144|1049315|1049315|104006|
| 24,12 |16245775|2704156|1649136|735932|448638|68714|
| 24,15 |2428309|1307504|1206984|0|0|50291|

[P] At \((8,4)\) the strict range test alone accepts noncoprime words. At \((16,10)\) the range test discards every word even though coprimality often succeeds. The sharp cutoff in §128.2 predicts the empty column. [H] A single detected cycle, even with all sampled starts in its basin, does not imply \(C^+(q)=1\). No infinite-start basin density is inferred from this sample.

# III · Referee audit and reproducibility

## Gate 0 · Five controls

[P][C] The executable checks in `check.py` use the actual integer shortcuts, polynomial arithmetic by bitwise exclusive-or, and a sparse growing itinerary. Each row tests what would be lost in an attempted global implication. No known divergent positive integer orbit of the unmodified quintuple map is assumed.

| control | [P][C] wrap and drift test | [P][C] arithmetic test and failed inference |
|---|---|---|
| \(3x-1\) | Same real tripling limit and first-crossing shape. Cycles at 5 and 17 persist for large \(N\). | The valuation gcd is unchanged with the minus sign. The word numerator changes sign, so the positive chamber reverses. Local gcd or drift cannot distinguish uniqueness. |
| \(3x+5\) | Same finite-time limit. Distinct cycles through 1, 5, 19, 23, 187 and 347 were replayed. | Scaling a rational orbit by 5 gives this offset. For instance the cycle of minimum 187 has exact original denominator 5. The extra factor changes the test for integrality from \(D\mid Q\) to \(D\mid5Q\). |
| \(5x+1\) | Log drift changes sign. Every fixed number of wraps becomes typical. Unwrapped cycles at 1, 13 and 17 survive. | The denominator prime removed is now 5 and the symbolic calculation uses \(5^K\). Positive average drift does not exclude periodic exceptions. |
| Carry-free \(\mathbb F_2[z]\) | Constant-term parity gives local bits but there is no ordered positive interval with these real strips. | Divide by \(z\) on even input, use \(((1+z)f+b)/z\) on odd. Bitmask \(b=13\) gives \(1,7,2\), \(31\) gives \(1,14,7,11\), \(35\) gives three nontrivial cycles as well as a fixed point. Coprimality and symbolic closure alone do not supply integer order or carries. |
| Sparse bounded offsets | From seed 27 or 1009, choose 1 at \(x=3\bmod4\), 7 at \(x=1\bmod4\) along the ray, leaving other arrows alone. The output remains odd and exceeds \(3x/2\), so only \(O(\log X)\) sources change through \(X\). Each seed was checked for 512 steps. | Finite-horizon empirical laws survive by counting preimages of the first edit. A state-dependent choice destroys the single \(Q\) identity with constant offset. A real drift estimate misses this actual escaping path. |

[P] Sparse edits can be tested at fixed horizon on a canonical graph as well. Before the first edit the inverse degree is bounded by (1), so the number of affected starts is \(O_t(\log N)\). Neither Theorem 127.7 nor the tightness input 3 was asserted for arbitrary sparse edits. The stopped-target argument edits a single vertex only to measure first arrival.

## Theorem M audit

[R] We use the names from [`wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2, amendments in [`docs/STATUS.md`](../../docs/STATUS.md) Tests 59, 64, 76, 93, 133 and 138, Dossier 12 [`multiplicative-threshold-and-local-limits.md`](./multiplicative-threshold-and-local-limits.md) Theorem 91.1, and Wave 111B Test 139 for local limits. The principle concerns derivations uniform over a comparison class. A witness against uniqueness alone need not refute finiteness or absence of escape.

| class | [P] scope and exact failure of a global shortcut |
|---|---|
| F0 | General periodically affine maps include the cycling controls. We use specified integer coefficients, ordered representatives and actual branch choices. |
| F1 | One congruence prime or a profinite closed condition cannot encode the required positive integer obstruction. Even prescribed prime parts of a denominator are realizable. |
| F2 | Fixed-time frequencies survive sparse changes. A late record representing a positive component can still be decisive. |
| F3 | Bounded odd offsets admit the explicit escaping ray. The fixed-offset words and the unedited descent input cannot be substituted by a uniform offset bound. |
| F4 | Neither \(o(N)\) cyclic vertices nor the peak shape determines basin mass. Theorem 127.8 uses positive predecessor density and interval counting to turn a single bad orbit into a positive deficit. The opposite estimate is missing. |
| F5a | Rational word closure is universal. Integer exclusion needs \(D\mid Q\), at the opposite end of the sieve from \((D,Q)=1\). |
| F5b | Fixed periods give finite congruence lists. The estimates on least points grow with the period. No fixed-rank estimate was extended uniformly to all lengths. |
| F6 | Component counts can merely rephrase uniqueness. The record proof supplies a quantitative conditional deficit, with no independent impossibility estimate. |
| F7 | Fourier attenuation in (15) is for moduli small relative to the word length. Equation (16) on large moduli only bounds probabilities. Its error cannot exclude one full cancellation. |
| F8 | Injective counting in Theorem 127.8 uses one sparse path and ordinary negative drift. We do not transport a uniform distribution injectively through the expanding quintuple process. |
| F9 | Lifting a parity cell keeps the exact offset and quotient. Matching the residue data of two offset tables by itself would not match their cycles. |
| F10 | A terminal cycle requires the actual attachment after the late landing in (10). Marginal inverse counts cannot replace that datum. |
| F-REC | The clocks and residues of one word remain coupled. Pair switches are independent only conditional on pair weights. Euler products in (14) follow from inclusion-exclusion, not independent residue assumptions. |
| F-LOC | The skew limit controls finite prefixes. A separate tightness argument and late-visit theorem are required for (10). Sparse rays survive all fixed tests. |
| F11-NF | Local norm and valuation data do not provide a single ordered positive numerator, an integer interval of thresholds or a real maximum in general number fields. The norm analogy alone supplies neither exclusion. |

## Elimination filter and open gaps

| proposal | status | reason |
|---|---|---|
| Negative drift forces universal small states or no wraps | [P] rejected | Period-three family \(19\mid N\) stays macroscopic. |
| Quintuple ACIM is smooth or BV | [P] rejected | Integrable power singularity and dense jumps. |
| The continuum landing law automatically counts all integer first wraps | [P][R] incomplete | Formula (11) has late mass \(cP_e\). |
| Every denominator divisible by a prescribed prime is that prime | [P] rejected | \(D=119,\ Q=5\). |
| Range \(Q<D\) is an exact gcd test | [P][C] rejected | Both directions fail for composite gaps. |
| Fixed-period abundance controls the integer coefficient | [P] rejected | The coprime count has no resolution at the single exceptional fiber. |
| Prove vanishing mean missing 1-basin fraction for odd moduli | [H] gap 1 | Would rule out rival cycles and large returning escape basins via Theorem 127.8 (conditional on inputs 1–3). |
| Bound the unrestricted period tail by denominator | [H] gap 2 | Needed to upgrade (24) or to establish unrestricted finiteness. |
| Force exact cancellation at an arbitrary prime, or exclude it at denominator 1 beyond the usual necklace | [H] gap 3 | Neither divisibility of the gap nor partial cancellation resolves these opposite requirements. |

[P] At \(q=1\) all valuations at primes at least 5 vanish. Within the 3-free strata this singles out the integer stratum. The usual \(1,2\) cycle shows \(C^+(1)\ge1\). Equality would settle only the integer cycle part. Excluding unbounded orbits would still be necessary.


## Replay and checksums

[C] The Stage-1 verification bundle contains `replay.sh`, `sources.sha256`, `outputs.sha256`, the C sources `graph.c`, `rational.c`, `moment.c` and `words.c`, the Python scripts `check.py`, `summary.py` and `tablecheck.py`, and the regenerated data `graphs.csv`, `cycles.csv`, `landings.csv`, `starts.csv`, `rational.csv`, `words.csv`, `checks.txt`, `moment.txt` and `summary.txt`. From the bundle directory run

~~~bash
(ulimit -v 240000 && timeout 12s ./replay.sh)
~~~

[C] Each compiler, executable and interpreter in the script is also wrapped individually under the same caps. The script uses only integer C, Python integers and exact fractions, standard shell utilities and SHA-256. It rebuilds the four executables, regenerates the data and checks them against `outputs.sha256`. Its fixed source manifest `sources.sha256` covers this manuscript, the frozen target, the scripts and the output manifest. The hashes concern the reproducible integer outputs. Compiler binaries may vary across builds. The SHA-256 of `outputs.sha256` is `4b3888db6ad53112bfd7cf9b86a92f21f32178c51777b314ca0c8ced298d5d14`.

[C] **Relocatable replay (erratum `E3` absorbed).** The shipped script changes into a fixed absolute directory and is itself listed in `sources.sha256`. The manifest names the frozen target by an absolute path and the manuscript by a parent-relative path. To replay elsewhere:
1. Check `replay.sh` against its recorded digest **before** editing.
2. Point the script at its own directory (`cd "$(dirname "$0")"`).
3. Make the frozen target and the manuscript available at the paths named in `sources.sha256` (or verify their digests separately).
4. Run the edited copy with the self-digest line omitted from the source check.

The Stage-2 referee ran exactly this procedure. The relocated replay regenerated all 10 outputs byte-identically in 6.8 s, and the in-place replay took 9.1 s.

[P][C] **Verification design.**

* `graph.c` constructs all edges and checks (1) against actual inverse counts at every vertex. A walk on unassigned vertices reaches a prior label or repeats on its own stack. A repeated suffix is exactly one cycle. Propagating labels backwards gives basin sizes. On a wrapping cycle a first backward pass finds a landing to initialize the seam, and the second assigns the next landing at each phase. On a tail the first wrapping edge overrides the inherited landing. Wrap counts use an infinite sentinel on the entire basin of a wrapping cycle. Each graph satisfies the two degree-sum identities and the basin partition.
* `rational.c` uses simultaneous one-step and two-step iteration until a known destination or a meeting. A meeting is on a cycle since both iterates are of the same start. Walking around it identifies the minimum. Memoized labels are attached only along proven paths. Unsigned 64-bit multiplication is guarded before use and the iteration guard aborts on exhaustion. No unresolved start is counted. `summary.py` independently iterates each reported minimum with arbitrary-precision integers through first return and checks \(Dm=qQ\), reduced denominator, period, parity count and the sum of basin sizes against the coprime population.
* `words.c` recursively appends a zero or a one, replacing \(Q\) by \(3Q+2^S\) in the latter case. The largest intermediate is bounded by \(3^{24}\). `summary.py` checks the binomial totals, sharp range criterion, divisibility by the rotation count and prime-gap consistency. `check.py` reconstructs the marked periodic fractions independently through period 13.
* `check.py` recomputes short finite graphs by walking directly from every start for \(3\le N<128\), tests the all-odd family and the period-six congruences, compares small tripling landing histograms, and runs all five controls. It checks 146803 exact rational steps for reduced inputs with \(q_0<48,\ 0\le e\le6,\ 1\le p\le100\), using at least 20 steps per start. It also verifies the ladder enclosure and numerical inequalities used for the weighted radius. `moment.c` verifies (5) as described above.

[C] Primary data hashes are `4b9cc5609b20575001077a9f0ec06562314305275b48a8a3e90b3eec75cfd317` for `graphs.csv`, `11d414253f15935fdcb88d0e1c4fa27a870a3ec36052f99cf14938b222f77812` for `cycles.csv` and `6413c98090f9774e54509388f9e40f273f47f8091440f17b86bb6dd74a7fd66a` for `rational.csv`. The script `tablecheck.py` verifies the aggregate tables, the prime singleton list and the selected word counts against the regenerated data. The first-landing table is sparse, with unlisted buckets of count zero. The data certify finite claims only.

---

## Referee Certification Record

**Verdict: `CERTIFIED WITH ERRATA`.** 0 Fatal, 3 Errata (`E1–E3`, all absorbed above), 10 Minor notes (`M1–M10`, reflected above).

**Integrity.** The frozen statement hash `9932b904…c74f` was verified and the repository was untouched. `sources.sha256` passed 11/11. The digest of `outputs.sha256` matches the value stated above. The capped in-place replay exits 0 (9.1 s), with 10/10 outputs and the census tables confirmed. A relocated replay regenerated all 10 outputs byte-identically (6.8 s).

**Independent recomputation.** The referee wrote fresh code from the definitions, with no Stage-1 code reused, and ran every job under `(ulimit -v 240000 && timeout 12s …)`: 13 check families, more than 15 million elementary assertions, 0 failures. Highlights:
- **Wrap graphs.** All 4,028 graphs were recomputed by an independent cycle-and-tail traversal. Every census field matches, including 684/1000 standard-only and 447/1000 all-to-1 odd moduli, the 285/31 extra-cycle split, all 49 large-prime entries, and the 758-cycle at \(N=999983\). Proposition 127.1 holds at all 14,647,628 vertices.
- **Short wrap cycles.** Brute force over every \(N\in[5,30000]\), of both parities, confirms the \(S\le6\) classification (\(19,65,211\mid N\); \(665\mid N\) or \(N\equiv1,120,80\bmod179\)): 2,728 cycles, 0 mismatches. A period-6 cycle exists at the first 30 primes \(\equiv1\bmod179\).
- **Constants.** A lattice-path DP with an exact martingale tail (\(<7.1\cdot10^{-18}\)) gives \(c=\mathbb E[1/W]\in[0.5929826001101895,0.5929826001101897]\). A geometric-grid iteration of the \(5x+1\) transfer operator, a method independent of the coboundary certificate, gives the ACIM mean \(\approx0.14482\) at four resolutions, inside \((143/1000,147/1000)\). The numerical inequalities of the spectral bound were checked in exact rationals.
- **Rational census.** All 337 admissible \(q\le1009\) were recomputed, and all 1,230 cycles were re-verified exactly against the marked-word identity \(D\,m=q\,Q\). This reproduces 594 prime cycles, 51 prime singletons, the full histogram, max 52 at 499, and period 426 at 563. Exhaustive enumeration of all 33,554,428 words with \(S\le24\) reproduces the word-slice table and **exactly** the 506 census cycles of period at most 24.
- **Sieve.** Full \(\gcd(Q,D)\) histograms on 10 exact slices (31,384,596 words) agree with (14) to within 0.013 in the bracket for all divisors \(m\le40\) at \(S\ge22\). The \(C^+(4^k-3^k)\) slice counts agree closely with the prediction (e.g. 396973 vs 396969 at \(k=13\)).
- **Theory.** Every proof was re-derived line by line, including the Fourier pair-switch attenuation, the Bonferroni sieve, the cyclotomic valuation for Theorem 128.5, the renewal singularity and resolvent identity of Theorem 127.3, the \(S=6\) case analysis, and the record-interval argument of Theorem 127.8.

**Absorbed errata.**
- `E1`: input 1 now cites the published height-law dossier (Theorem 113.3 (5), the §4 edit budget, §4.2, §4.4 (9)). These sections were verified to match the imported statements.
- `E2`: the external-review dependence of Lemma 127.6, Theorems 127.7–127.8 and (12) on Dossier #7 Theorem B and on the basin-density existence theorem is now explicit. Theorem 127.8's equivalence with `Collatz.Conjecture` is stated as conditional.
- `E3`: relocatable replay procedure.

**Minor notes reflected.** `M1`: the gap argument uses compactness of an annulus, not of \(K\). `M2`: fixed weight in Theorem 128.2. `M3`: §128.1 example. `M4`: Lagarias locators flagged as not reopened at Stage 2. `M5`: the \(O(\log\log S/L)\) average and the large-prime phrase. `M6`: \(L=K\) on small tails. `M7`: the \(S\le6\) classification holds for all \(N\ge5\). `M8`: the certificate is not an estimate of the gap. `M9`: the standard cycles are \(\{0\},\{1,2\}\). `M10`: \(p\ge2k+1\).
