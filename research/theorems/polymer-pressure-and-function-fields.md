# Stage-2 Certified Dossier #31 — Arithmetic Polymer Pressure on the Inverse Tree and Automatic Escape over Finite Fields (Continents 129–130)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA` (Stage-1 Wave 116B + Cross-Model Hostile Referee Certification Wave 127, errata `E1–E5` absorbed).** Paper mathematics with an exact computational replay. No Lean work. `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **OPEN**.
> **External dependency map (`[R]`):**
> - **(D19)** Dossier #19, [`extremal-trees-sumsets-and-quadratic-countermodels.md`](./extremal-trees-sumsets-and-quadratic-countermodels.md): §3.3 (homogeneous blocks from every unit root, resting on Theorem 19.2 and the stationary information Lemma 19.1), the upper half of Theorem 19.A, eq. (1), and the Rényi computation of §4, eq. (8). **Dossier #19 carries an External-Review & Non-Looping Note (Wave 117 re-audit): external expert review of Lemma 19.1 is recommended before the stopping-time corollary is cited as established literature.** The non-looping requirement of that note is met here, because §3.3 is applied only inside an uncut unit subtree (§1).
> - **(D21)** Dossier #21, [`rotating-local-limit-and-fusion-graphs.md`](./rotating-local-limit-and-fusion-graphs.md), §10, Corollary (conditional on D19). This is the prior derivation of the record coefficient \(1/g=28.8887\ldots\) per bit.
> - **(D22)** Dossier #22, [`higher-degree-number-fields-and-quantum-trees.md`](./higher-degree-number-fields-and-quantum-trees.md), §5.1 (the critical binary map, including the \(1^K0^K\) cycle family) and Theorem P.
> - **(FW)** fourier_wren, *Polynomial Collatz maps with negative drift: Mason–Stothers bounds the cycles, and Frobenius gives divergent orbits*, [rStation collatz paper 80](https://rstation.ai/problems/collatz/papers/80), v3, Theorems A, B and Proposition C. The Matthews–Leigh example appears in the proof of Proposition C(a). Used for priority and as an independent check only.
> - **(LW)** L. Weaver, *Critical barriers and memory costs in Collatz inverse dynamics*, [rStation collatz paper 150 v1](https://rstation.ai/problems/collatz/papers/150/v1), abstract. Comparison only.
> - **(CKMR)** G. Christol, T. Kamae, M. Mendès France and G. Rauzy, *Suites algébriques, automates et substitutions*, Bull. Soc. Math. France **108** (1980), 401–419, as stated in B. Adamczewski and R. Yassawi, [*A note on Christol's theorem*](https://adamczewski.perso.math.cnrs.fr/Note_On_Christol.pdf), Theorem 1.1, p. 1. A direct finite-state proof is also given (§12).
>
> **Conditionality (erratum `E1`):** every **lower** bound of Part I that uses the exact-count estimate (3) holds **conditionally on (D19) §3.3**. This covers Theorem 129.1, Corollary 129.2, the lower bound \(B\le F^-\) in (5), the lower halves of the equalities \(F=A\) on \(\beta\le\beta_0\) and \(F(1)=0\), the lower window spectrum, the lower bound in Theorem 129.4a, the lower bounds of Corollaries 129.5 and 129.5a, and the Haar-almost-every statement of §2.1. The following do **not** use (D19) §3.3: the upper bounds (5)–(6), Lemma 129.3, Theorem 129.4, the upper half of Theorem 129.4a, Theorem 129.6, the independent-tree statements of §2.1, and all of Part II.
> **Priority (erratum `E2`):** the coefficient \(1/g=28.888743964887\ldots\) per bit (\(41.6776\ldots\) per natural log) for the largest stopping time is already the conditional corollary of (D21) §10. New here are the exact-count spectrum (3) at **every** prescribed odd count, polynomial multiplicity in **every** large octave, the identity \(\limsup R(X)/\log X=1/\gamma\), and the separation of \(R\) from the failure-charging \(M_\tau\) of [Dossier #18](./extremal-records-and-modular-cutoff.md).
> **Scope boundary:** permanent theory and fast-kill controls. Every integer mechanism here is stress-tested against \(3x-1\), \(3x+5\) (roots 1, 5 and 187) and \(5x+1\), and every function-field mechanism against carry-free and steered controls. Nothing here proves or refutes cycle-freeness or non-divergence. Stage-1 record: [`wave116b-c129-polymer-pressure-and-c130-function-fields.md`](../autopsies/wave116b-c129-polymer-pressure-and-c130-function-fields.md).

**Tags.** [P] means a mathematical deduction on paper, [C] a finite calculation with the certificates below, [R: source] an imported input or attribution, and [H] a conjectural prediction or a question left open. A tag covers its paragraph, theorem and proof, display, list or table until another tag. Dependencies named in a theorem apply to its consequences throughout. Nothing here has been formalized.

[H] **The integer conjecture remains open.** [C] The frozen file [`Collatz/Statement.lean`](../../Collatz/Statement.lean) has SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`. [P] On odd positive integers we include the forced first halving after the raw odd step. This preserves reaching 1. All clock constants below count these shortcut steps.

## Executive findings

* [P][C][R: D19 §3.3, conditional; see the dependency map] **For every fixed positive coefficient below \(28.888743964887\) steps per bit, every sufficiently large octave has terminating starts exceeding that coefficient.** In fact at each fixed strictly subcritical odd density one has exponentially many starts at every large depth with the prescribed rounded odd count. The coefficient itself was first derived in (D21) §10, under the same (D19) condition (erratum `E2`). The exact-count and octave statements refine it. It supplies one side of the extremal law. The other side would have to exclude single exceptional integer paths.
* [P] The annealed eigenvalue comes from averaging lifts. Its logarithm does **not** freeze. [C] The tangency at \(1.40367991\ldots\) gives a different, constrained curve. [P][R: D19] On the positive ternary tree the actual pressure equals the analytic curve through \(\beta=\log_3(3/2)\), and also at \(1\) (lower halves conditional on (D19) §3.3). [P] A block estimate isolates what would be necessary for a departure at **any** temperature. Theorem 129.4a gives an exact comparison law for a continuous penalty on dense groups of odd steps. Its full penalty gives the predicted curve on the integer tree. Removing paths with a positive aggregate excess also gives exactly the predicted spectrum in specified iterated limits. [H] Removing that restriction for the integer root is open.
* [P] The deterministic participation sum cannot converge on an open cold interval to the often suggested curve \(1-\beta_c/\beta\). Its nonzero subsequential curves have a discrete low-temperature expansion. This obstruction does not settle condensation or the two-atom overlap prediction. [C] There are exact record minima through depth 404, full counts through 62, exact rationals at 42 and certified Gibbs and genealogy data through 56.
* [P] **Over every finite field a single table reading two coefficients preserves Haar, has negative drift and upward branches, has exponentially many primitive polynomial cycles along a subsequence of periods, and has an escaping polynomial with algebraic, nonrational digit series.** In characteristic two the two nonzero special branches have degrees 2 and 1. The escape is explicit. Its clock doubles in successive blocks. For odd characteristic the scaling factor is the characteristic.
* [P] Polynomial \(abc\) bounds the minimum cycle degree at every bounded Frobenius level. It cannot give finiteness across levels. Degree-one multipliers give rational digit series for every rational input regular at the origin. Even with the critical multiplier \(1+t+t^2\), a suitable single offset gives automatic polynomial escape. [H] The unit-offset problem for that multiplier, and escape for the precise binary table \(7,3\) with offset 1, are not decided here.

### Scope and separation from earlier work

[R: [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) §§1–3 and [`docs/STATUS.md`](../../docs/STATUS.md) §§1–2] The tests through 153 and the exclusions on incremental objectives govern this investigation. [R: Wave 115A, *Canonical wraps and exact rational denominators*, abstract] The two active topics there are separate from the present questions.

[R: D19 (1), §3.3 and §4, and [`wave110a-c105-extremal-trees-and-c106-quadratic.md`](../autopsies/wave110a-c105-extremal-trees-and-c106-quadratic.md) §1.1] We use its uniform lower construction as a paper theorem, stated explicitly in §2. It carries the external-review recommendation recorded in the dependency map. The extension of its high-moment proof needed here is given in §3. [R: Wave 112B, [`wave112b-c115-genealogy-and-c116-noncommutative.md`](../autopsies/wave112b-c115-genealogy-and-c116-noncommutative.md), certified as [Dossier #24](./harmonic-measure-and-hurwitz-quaternions.md)] The density flow there is a measure on rays. Here the endpoint Gibbs laws change with depth. [R: [Dossier #18](./extremal-records-and-modular-cutoff.md) §§0–3, including target A1 (“reaching the model constant 28.888…”)] The older stopping-time benchmarks of 5.652 and 9.935 steps per bit and the definition charging infinity for failure will be distinguished below.

[R: fourier_wren, [Polynomial Collatz maps with negative drift](https://rstation.ai/problems/collatz/papers/80), v3, Theorems A, B and Proposition C] There is already a binary Mason bound, a divergent Haar Syracuse example, and a substitution construction. Proposition C(a) also describes coexistence with infinitely many cycles. [R: D22 §5.1, “The critical binary map”, and Theorem P] Earlier critical binary work includes the \(7,1\) cycle families. The results developed here concern arbitrary fields, the **one-division** Haar condition, two-coefficient tables with explicit simultaneous phenomena, and exact automatic itineraries. We make no priority claim for the general idea of a function-field counterexample.

# I · Continent 129

## 1. Arithmetic tree and its three distinct transfers

[P] Write \(q=3,5\), \(d\) an odd \(q\)-unit, \(T(x)=x/2\) on evens and \((qx+d)/2\) on odds. Use root \(a\), usually 1. Its first-hit spheres \(A_k\) have the inverse operations
\[
 E(x)=2x,\qquad O(x)=(2x-d)/q
\]
with \(O\) retained only at integral children, the prescribed sign required, and every return to the root removed. Work with positive paths for \((q,d,a)=(3,1,1),(3,-1,1),(3,5,1),(3,5,5),(3,5,187),(5,1,1)\), or their reflections \((q,-d,-a)\). Heights use absolute value. The proofs for negative roots thus include the signed control at \(-1\). No first-hit path repeats a vertex. Every endpoint determines its path. Multiples of \(q\) have only doubling descendants.

[P] More explicitly, let \(\tau_a(v)=\inf\{k\ge0:T^k v=a\}\), with infinity allowed. On the chosen half-line set \(A_k=\{v:\tau_a(v)=k\}\), using \(\tau=\tau_1\) for the main map. For \(\beta\in\mathbb R\) use
\[
 h_v=\log_2|v|,\qquad Z_k(\beta)=\sum_{v\in A_k}2^{-\beta h_v},\qquad
 \mu_{k,\beta}(v)=2^{-\beta h_v}/Z_k(\beta).
\]
Here \(v\) denotes an endpoint and \(w_v\) its word read from the root. The pressure means the normalized binary logarithm in the large-depth limit when it exists.

[P] Each of these trees has an entire uncut unit subtree. Follow sufficiently many doublings to pass the maximum of the finite forward cycle of \(a\). A return to \(a\) would put that vertex on its forward cycle. For \(d=5\), a negative odd child of a positive parent would require \(2x-5=-3\) or \(-1\), of which only \(x=1\) yields an integer. This state is on the root-1 cycle or in a disjoint component. Thus the subtree can indeed be taken positive. The cycles are checked in §14. At offset 5 the cycles at 1 and 5 are respectively \(1,4,2\) and \(5,10\). For the main tree one may start at 4.

[P] Put \(L=\log_2 q\), \(s=s(w)\) the number of odd steps, and use binary logarithms throughout Part I. For every cut path
\[
 \log|v|=\log|a|+k-Ls-\sum_{\text{odd sources }y}
                  \log(1+d/(qy))=k-Ls+O_{q,d,a}(\log(k+2)).       \tag{1}
\]
The factors are positive. For large \(|y|\) the summands are \(O_d(1/|y|)\), and the distinct sources give the harmonic bound. For \(d=1,a=1\) the correction is nonpositive. Changing to linearized weights \(2^{-\beta k}q^{\beta s}\) therefore costs a polynomial factor for fixed real \(\beta\), including on any nonempty subfamily. This step fails on a recurrent word with multiplicities.

[P] On the compact unit group the exact operator for linearized weights is
\[
 {\cal L}_\beta f(x)=2^{-\beta}\big(f(2x)+q^\beta
             {\bf1}_{O(x)\in\mathbb Z_q^\times} f(O(x))\big).
\]
Division by \(d\) intertwines all unit offsets. Knowing \(x\bmod q^r\) does not determine \(O(x)\bmod q^r\). Adding \(q^r\) changes the quotient by \(2q^{r-1}\). At \(q=3,d=1\), parents \(2,5,8\) have children \(1,3,5\). There is no such exact two-state recursion. For an averaged matrix \(M_{\beta,r}\) on units mod \(q^r\), lift each input uniformly through its \(q\) possible next digits before applying the formula. The even part is a permutation. Each odd output \(y\) has exactly one input lift solving \(2x=qy+d\bmod q^{r+1}\). Thus the column sums are
\[
 \Lambda_q(\beta)=2^{-\beta}(1+q^{\beta-1}),\qquad A(\beta)=\log\Lambda_q(\beta).
\]
The constant left eigenvector and the induced column norm prove the spectral radius assertion. The analogous Haar integral identity follows by the same cylinders. This also gives the first moment of a branching model with resampling. Resampling destroys the common hidden digits of different descendants.

[P] The operator on continuous functions in the supremum norm has instead exponential norm rate \(2^{-\beta}\max(1+q^{\beta-1},q^\beta)\) [R: D19 Theorem 19.A, upper extremum \(U^*\)]. Indeed positivity gives the norm on 1. The all-odd fixed point \(-d/(q-2)\) explains the second term. Neither norm is a fixed positive first-hit theorem.

[P] In particular \(Z_k/\Lambda^k\) at the integer root has no automatic Biggins martingale interpretation. On a one-point probability space a martingale must be constant, already contradicted by \(Z_0=1,\ Z_1=2^{-\beta}\). [R: [Dossier #5](./backward-tree-harmonic-martingale.md) §1, Theorem Φ] The observables there include \(L^k w\) with terminal trit \(w(x)=x\bmod3\), and the accelerated densities \(D_n\) conditional on ternary digits. [P] They differ from \(Z_k(1)\) by weights, the cut, the geometric approximation or the time parameter. The exact identity \(\Lambda_q(1)=1\) alone holds for both signs and both drifts.

## 2. A record theorem and bounds at every temperature

[P] Set
\[
 H(p)=-p\log p-(1-p)\log(1-p),\quad h(p)=H(p)-Lp,\quad
 \alpha(p)=1-Lp.
\]
Use continuous endpoint values. Let \(p_*\) be the unique positive root of \(h=0\), \(g=\alpha(p_*)\), \(\beta_0=\log_q(q/(q-1))\), and \(\beta_*=\log_q(qp_* /(1-p_*))\). Strict concavity and \(H(1/L)<1\) give \(0<p_*<1/L\), so \(g>0\). Write
\[
 B(\beta)=\max_{0\le p\le p_*}(h(p)-\beta\alpha(p))
 =\begin{cases} A(\beta)&\beta\le\beta_*,\\ -\beta g&\beta\ge\beta_*.\end{cases}       \tag{2}
\]
The unconstrained optimizer is \(p_\beta=q^{\beta-1}/(1+q^{\beta-1})\), and \(A'=-1+Lp_\beta\). Hence \(A-\beta A'=h(p_\beta)\). The positive tangency solves \(\beta\Lambda'/\Lambda=\ln\Lambda\) with natural log on the right. The parameter for 3 agrees with the value quoted in [Dossier #5](./backward-tree-harmonic-martingale.md). The analytic function \(A\) itself has positive second derivative at every finite temperature.

[R: D19 §3.3, covering and padding conclusion, resting on Theorem 19.2 and Lemma 19.1; external-review recommendation per the dependency map] **Precisely the construction used below.** For each \(0<p<p_*\) and \(\epsilon>0\) there are integers \(\ell,b\) with \(|b/\ell-p|<\epsilon\) such that every unit root has at least \(2^{\ell(h(p)-\epsilon)}\) paths staying in the units with exactly \(b\) marks in \(\ell\) steps. The length and count are common to all roots. This is the non-elementary paper input behind the record claim. Merely knowing an upper extremum or Haar-typical rate would not suffice.

**Theorem 129.1 [P][R: D19 §3.3] (exact-count lower spectrum, conditional on (D19)).** For each \(0<p<p_*\) and **every** integer sequence \(s_k/k\to p\),
\[
 \liminf_k k^{-1}\log\#\{v\in A_k:s(v)=s_k,\ q\nmid v\}\ \ge h(p).
                                                               \tag{3}
\]
[P] Spend a fixed initial prefix entering the uncut unit subtree. Choose the block above with frequency \(p'>p\) as close as desired by applying the input just to the right of \(p\). Repeat it \(\lfloor s_k/b\rfloor\) times, adjusting for any initial marks. The remaining fewer than \(b\) marks can each be achieved within \(q(q-1)\) steps. Indeed choose a gap \(j\) with \(2^j x/d\equiv 1+q\bmod q^2\). The powers of 2 exhaust the units mod 9 and mod 25, since the orders mod 3 and 5 are 2 and 4 and \(q^2\nmid2^{q-1}-1\). Finish by doubling. The linear time left by \(p'>p\) covers the bounded expense. Forward uniqueness keeps all paths distinct. The rate loss is at most the block tolerance and the factor \(p/p'\), proving (3).

**Corollary 129.2 [P][R: D19 §3.3] (slow families; the upper speed bound and every consequence of it are conditional on (D19)).** Let \(m_k=\min A_k\) in the main tree and \(R(X)=\max\{\tau(x):x\le X,\tau(x)<\infty\}\). Then
\[
 0\le\gamma=\liminf\frac{\log m_k}k
 \le\limsup\frac{\log m_k}k\le g,\qquad
 \limsup_X\frac{R(X)}{\log X}=\frac1\gamma,\qquad
 \liminf_X\frac{R(X)}{\log X}\ge\frac1g.                       \tag{4}
\]
[P] Use \(1/0=+\infty\). Equation (3) and (1) bound the upper speed by \(\alpha(p)\) for all \(p<p_*\). The spheres are disjoint, so \(m_k\to\infty\). The record is \(\max\{k:m_k\le X\}\), without a monotonicity assumption on the minima. Evaluate at \(X=m_k\) for one inequality, and use the eventual bound \(\log m_k\ge(\gamma-\epsilon)k\) for the other when \(\gamma>0\). The liminf follows by using \(k=\lfloor\log X/(g+\epsilon)\rfloor\).

[P] More precisely, for fixed \(0<p<p_*\) and \(c<1/\alpha(p)\), every sufficiently large octave \((X/2,X]\) contains at least \(X^{h(p)/\alpha(p)-o(1)}\) terminating starts of clock at least \(c\log X\). Use \(k=\lfloor\log X/\alpha(p)\rfloor,\ s_k=\lceil pk\rceil\). In the main tree all (3) endpoints satisfy \(v\le 2^k/3^{s_k}\le X\). Double each into the octave. Distinct starts at equal depth cannot differ by a factor \(2^j\) for \(j>0\), since that increases the first-hit clock by \(j\). This even gives polynomial multiplicity for every \(c<1/g\) by choosing \(p\) sufficiently close to the endpoint.

[P] In Dossier 18's convention \(M_\tau\) becomes infinite forever if any start fails. The lower bound remains true. The reciprocal **identity** is for \(R\), or for \(M_\tau\) assuming universal success. One cannot infer that identity for \(M_\tau\) just by looking at its successful subset. The same distinction applies to the controls.

[P] Write \(F_k=k^{-1}\log Z_k\) and \(F^-,F^+\) for its lower and upper limits. For all listed trees (with \(m_k\) interpreted by magnitude)
\[
 B(\beta)\le F^-\le F^+,\qquad
 F^+\le\min\left\{
 -\beta+\log\max(1+q^{\beta-1},q^\beta),
 \ \sup_{0\le p\le(1-\gamma)/L}
 [\min(\alpha(p),J(p))-\beta\alpha(p)]\right\},                \tag{5}
\]
where \(J(p)=h(p)\) up to \(p=1/q\), and \(J(p)=(1-p)\log(q/(q-1))\) thereafter.

[P][R: D19 §3.3] The lower estimate follows from (3), (1), closure and the doubling ray, and so is conditional on (D19). [R: D19 (1), upper half] Unit word sums weighted by \(z^s\) have uniform upper rate \(\log\max(1+z/q,z)\). [P] The last odd exit to nonunits adds at most \(z\) times the sum of earlier unit levels, preserving that bound. Apply \(z=q^\beta\). Optimizing the coefficient estimate with \(z\le q/(q-1)\) gives \(J\). Distinct integers of log-height \(\alpha k+o(k)\) number at most \(2^{\alpha k+o(k)}\). There are at most \(k+1\) mark counts, proving (5) by subsequences. For \(\beta>1\) integral comparison from \(m_k\) gives also
\[
 -\beta\gamma\le F^+(\beta)\le-(\beta-1)\gamma,\qquad
 -\beta\bar\gamma\le F^-(\beta)\le-(\beta-1)\bar\gamma,
 \quad\bar\gamma=\limsup\log m_k/k.                               \tag{6}
\]
In fact \(\sum_{n\ge m}n^{-\beta}\le m^{-\beta}+m^{1-\beta}/(\beta-1)\). Thus the two zero-temperature slopes recover exactly the two extremal speeds. Existence of \(F\) along an unbounded sequence of temperatures forces a speed limit. At 1 the harmonic sum to \(O(2^k)\) is \(O(k+1)\).

[P][R: D19 §3.3 for the lower halves] **Unrestricted equalities.** For both primes, \(F=A\) for all \(\beta\le\beta_0\), including the entire negative axis. For 3 also \(F(1)=0\) by (2) and the harmonic bound. For \(\beta_0<\beta<1\) the straight line from \((\beta_0,A(\beta_0))\) to \((1,0)\) is another upper bound by Hölder. For 3 and \(\beta>2\) one has \(A(\beta)>0\ge F^+(\beta)\) by (6), so \(F=A\) fails there. For \(1<\beta<\beta_*\) exact equality is unproved here. For 5, \(A(\beta)>0\ge F^+(\beta)\) for every \(\beta>1\), so \(F=A\) fails on the whole range \(\beta>1\) (erratum `E3`: the Stage-1 text read “\(A>0\) is impossible”). The normalized sum \(Z_k/\Lambda^k\) has lower and upper log rates \(F^\pm-A\). Rate zero alone implies no convergence to a positive constant.

[P] Define the window spectrum \(f^\pm(\alpha)\) by taking limsup or liminf of \(k^{-1}\log\#\{|\log|v|/k-\alpha|<\epsilon\}\), **then** \(\epsilon\downarrow0\), with \(\log0=-\infty\). For \(\alpha=\alpha(p),\ p\in[0,p_*]\),
\[
 h(p)\le f^-(\alpha)\le f^+(\alpha)\le\min(\alpha,J(p)).
\]
This is equality throughout \(0\le p\le1/q\) and also at \(p=1/2\) for 3. Outside \([\gamma,1]\) the upper value is \(-\infty\). Its support fills that interval. Indeed from any subsequence realizing \(\gamma\) append doublings in ratio \((\alpha-\gamma)/(1-\alpha)\) to the original depths, with the endpoint 1 by pure doubling. An ordinary window limit throughout the extra interval is not implied. Compactness gives \(F^+(\beta)=\sup_\alpha(f^+(\alpha)-\beta\alpha)\) by following maximizing count classes, with the reverse bound from any window. Inverting this formula generally recovers only a concave envelope. The transform of (2) on \([g,1]\) is exactly \(h((1-\alpha)/L)\) by the optimizers above.

### 2.1. Which random comparison actually freezes?

[P] In the independent tree start with one particle. Every particle has its even child and, independently, one odd child with probability \(1/q\). Assign linear height \(k-Ls\), even when a finite path has negative height. The mean of the partition function is \(\Lambda_q^k\) by conditional expectation. Normalization by that mean is now a genuine nonnegative martingale in the revealed tree. The **almost sure** pressure is \(B\), and the almost sure window spectrum is \(h\) on the stated support. Here is an elementary proof which does not require a martingale limit theorem.

[P] At count \(s\) the mean number is \(\binom ks q^{-s}\le2^{kh(s/k)}\). The inequality follows from a single term in the binomial expansion of 1. Markov's inequality with a factor \(2^{\delta k}\) and summation over \(s,k\) give the eventual upper bounds for every positive rational \(\delta\) simultaneously. In particular sectors uniformly beyond \(p_*\) are eventually empty. For a rational frequency \(0<p<p_*\) choose a large multiple \(b\) of its denominator. Every \(b\) steps retain just children with \(bp\) new marks. Offspring numbers are independent with finite variance \(V\) and mean \(m=\binom b{bp}q^{-bp}\), of rate approaching \(h(p)>0\). Indeed the indicated binomial probability at its mode is at least \(1/(b+1)\), by adjacent term ratios. For \(1<r<m\), given \(N\) particles the probability of failing to reach \(rN\) in one generation is at most \(V/(N(m-r)^2)\) by variance. There is positive probability of reaching any fixed large size since at least two children have positive probability. Starting sufficiently large the sum of these failure bounds along \(N r^j\) is below one. Hence sustained growth at rate \(r\) has positive probability. Along the all-even ray there are infinitely many independent opportunities to start such a trial at an odd sibling, each with the same positive success probability including the sibling's birth. Almost surely one succeeds. Pad with even steps at intermediate depths. Take the countable collection of frequencies, lengths and rational \(r\) approaching the means. Density and continuity give the lower bounds in all windows and all temperatures simultaneously, including the limiting endpoints. Thus the almost sure minimum speed is \(g\). This argument permits dependence inside each individual family of \(b\)-step descendants but requires independent reproduction at different particles.

[P][R: D19 §3.3] For Haar-almost every unit root in the deterministic profinite model the same conclusion holds in linearized heights. A given unit path of weight \(s\) occupies root mass \(q^{-s}\), since reversing each odd edge into the root scales Haar mass by \(1/q\) and each even edge by 1. The preceding first-moment upper proof applies, and the uniform construction replaces independent trials. A singleton such as the integer root may be excluded from that full-measure event. For the integers, (6) gives a useful converse test. If \(\gamma=0\) then \(F^+=0\) for all \(\beta>1\), and if \(\bar\gamma=0\) the same holds for the actual limit. A negative upper pressure at even one such temperature would in turn imply a logarithmic record bound for successful starts.

## 3. A concentration lemma for whole gap blocks

[P] A gap is \(g_i\ge1\) inverse steps ending in one odd child, preceded by doublings. Let a letter be a list of \(M\) positive gaps, with arbitrary law \(\nu\) having an exponential moment for their sum. Draw letters independently. For \(S_i=\sum_{j\le i}g_j\), put
\[
 X=\sum_{i\ge1}q^{i-1}2^{-S_i}\quad\text{in }\mathbb Z_q,\qquad Q=q^M.
\]
The dependence within a letter matters. In particular we will truncate a product weight **after** grouping gaps.

**Lemma 129.3 [P].** If \(\max_w\nu(w)\le Q^{-1}\), then
\[
 \sup_x\Pr(X=x\bmod Q^n)=Q^{-n}2^{o(n)}.                         \tag{7}
\]
[R: D19 §4, eq. (8), with the split of (9) in [Dossier #15](./late-landings-and-3adic-renyi-spectrum.md)] The proof there uses one geometric gap per letter. The following proof gives the extension, in particular the alphabet-tail estimates and the nonprime-base step.

[P] Write \(P_n=-\log\sum_x\mu_n(x)^a\) for the law mod \(Q^n\), \(a>1\). A conditional upper digit block given a lower block is a mixture of affine unit images of the fresh law. Indeed condition first on the entire prefix of letters, and split the sum for \(X\). The same observation holds after any affine unit change. Convexity gives \(P_{n+m}\ge P_n+P_m\), so \(P_n/n\to P=\sup P_n/n\le(a-1)\log Q\) by division with remainder. We prove equality.

[P] For a reference law \(R\), deterministic output \(Y\), and alternative law \(D\), the score
\[
 a\,{\rm KL}(D\Vert R)+(a-1)H_D(Y)
\]
is at least \(-\log\sum R_Y^a\). Subtract the bound to obtain the divergence of the output law from the normalized \(a\)-th powers plus \(a\) times conditional divergence on fibers. Equality uses likelihood proportional to \(R_Y(Y)^{a-1}\). These chain rules follow by expanding the log ratios, with zero terms omitted.

[P] Suppose \(P<(a-1)\log Q\). Split at \(n\) letters and take \(m=Cn\) more, \(C\) a fixed large integer. Denote the prefix by \(W\), its total time by \(S\), its partial sum in \(X\) by \(A_0\), \(R=A_0\bmod Q^n\) in standard representatives, \(U=(A_0-R)/Q^n\bmod Q^m\). The fresh tail contributes \(V=2^{-S}X'\bmod Q^m\), of reference law \(v_S\). The upper output is \(Z=U+V\bmod Q^m\). Use the equality law for \((R,Z)\) on \((W,V)\). Entropies below refer to this tilt. By the chain rule
\[
 P_{n+m}=
 \underbrace{a{\rm KL}(W\Vert\nu^n)+(a-1)H(R)}_{D_1}+
 \underbrace{a\,\mathbb E{\rm KL}(V|W\Vert v_S)+(a-1)H(V|W)}_{D_2}
 +(a-1)I(Z;W|R).
\]
The braces are at least \(P_n,P_m\). Both excesses and the last information are \(o(n)\). Replacing \(W\) in the second brace by \(E=(R,S)\) reduces the score by exactly \(I(V;W|E)\) while preserving its lower bound. Thus \(I(V;W|E)=o(n)\). Applying the score with identity output to the first brace gives
\[
 (a-1)H(W|R)\ge -n\log\sum\nu^a-D_1\ge n(a-1)\log Q-D_1\gg n .
\]

[P] Under the tilt the likelihood of any prefix is at most \(2^{P_{n+m}-P_m}\). To see this, sum the output power \(a-1\) against \(v_S\) after translation, drop the lower-cell mass factor at most one, and use Hölder. The conditional reference upper distribution is a mixture of translates and unit images, so its \(a\)-power sum is at most \(2^{-P_m}\), as is that of \(v_S\). The likelihood is thus at most \(2^{((a-1)\log Q+1)n}\) eventually for each fixed \(C\). An exponential moment gives \(\mathbb E[S{\bf1}_{S>Kn}]=o(1)\) for \(K\) sufficiently large independent of \(C\), by multiplying the reference tail estimate by this bound. Also \(H(S)=O(\log n)\), for example by comparison to a geometric law with mean \(O(n)\).

[P] At fixed \(S\) the numerator \(2^SA_0\) determines the word. Its last summand is \(q^{Mn-1}\), and after subtraction the valuation at 2 is the last gap, since the previous numerator is odd. Iterate and recover the first gap from \(S\). On \(S\le Kn\) the numerator is less than \(2^{Kn}Q^n\) for \(q\ge3\), so \(R,U,S\) determine it when \(Q^C>2^K\). On the tail, at most \(S\) bits specify the composition. Thus \(H(U|E,V)\gg n\).

[P] We supply the entropy gain argument because a lower bound on this last entropy by itself does not force mixing. Number digits from the least significant. For any fixed window length \(J\), the chain rule for \(H(U|E,V)\) gives an offset modulo \(J\) with a positive fraction of its disjoint full windows having first digit entropy bounded below on average given \(E,U_{<},V\). The omitted end digits cost at most \(2J\log Q\). Coarsen to \({\cal D}=(E,U_{<},V_{<})\). Since entropies are bounded by \(\log Q\) per digit, a fixed positive fraction of the combined windows and conditional environments have first \(U\)-digit entropy at least some \(\eta>0\), with both constants independent of \(J\) as \(n\to\infty\).

[P] Split \(D_2\) into window scores by the chain rule given \(W,V_<\), including partial end pieces. Coarsening the full windows to \({\cal D}\) loses in sum at most \(I(V;W|E)=o(n)\), since \(U_<\) is known given \(W\), and dropping it in the coarser entropy only increases the difference. Each full score, even at a specified coarser environment, is at least \(P_J\) by the conditional mixture property of the reference and the score inequality. The total mean excess is at most \(m(P-P_J/J)+o(n)+O(J)\). With \(\delta=\log Q-P/(a-1)>0\), environments where the conditional \(V\)-window entropy exceeds \(J(\log Q-\delta/2)\) have excess at least \((a-1)J\delta/2\). Take \(J\) large so their fraction costs less than half the useful fraction and \(J\delta/2>\log Q\).

[P] For this fixed \(J\), the sum of \(I(U_{\rm win};V_{\rm win}|{\cal D})\) is \(o(n)\) by the same coarsening bound. Off a vanishing fraction (or outside an arbitrarily small fixed neighborhood of independence) the conditional laws are close to products, by compactness of the finite simplex and the equality case of zero divergence. At independence, entropy of the sum is strictly larger than that of the second summand on the useful, deficient environments. Equality in concavity would make the second law invariant under a difference of first-summand support points with different first digits. Such a difference generates a subgroup of size at least \(Q^{J-1}\) even for \(Q=q^M\), contradicting the entropy deficit. Compactness gives a uniform positive gain there and nearby.

[P] The incoming carry is known under \({\cal D}\). The actual gain \(H(Z_{\rm win}|{\cal D})-H(V_{\rm win}|U_{\rm win},{\cal D})\) is nonnegative without independence, since fixing \(U_{\rm win}\) translates the window. Summing gives at most \(H(Z|R)-H(V|W)=I(Z;W|R)\) by the chain rule, as the conditioning determines earlier sum digits and \(W\) determines all first-summand digits. This contradicts the positive gain on a fixed fraction. Hence \(P=(a-1)\log Q\). Bounding the largest atom by the \(a\)-norm and then taking \(a\to\infty\) proves (7), the other direction being pigeonhole. \(\square\)

[P] *Stage-2 note (`M8`).* The referee re-derived the score inequality, its equality law, the three-term chain rule for \(P_{n+m}\), the bound \((a-1)H(W\mid R)\ge n(a-1)\log Q-D_1\), the 2-adic decoding of the prefix numerator, and the subgroup bound \(Q^{J-1}\) for \(Q=q^M\). The window entropy-increment step is compressed but sound. Like Lemma 19.1 it is an asymptotic rigidity statement that finite computation cannot test. External expert review is recommended alongside that of Lemma 19.1. [C] An exact stress test on adversarial letter laws with maximal atom \(1/Q\) (gaps \(\{1,3,5\}\) or \(\{2,4,6\}\) at \(q=3\); nine letters of equal total and equal residue modulo 9 at \(M=2\); gaps \(\{4,8,\ldots,20\}\) at \(q=5\)) gives \(Q^n\max_x\Pr(X\equiv x)\) constant at \(3,3,9,5\) for every tested \(n\le9\), as (7) predicts.

## 4. Where an exceptional pressure must come from

[P] Split the completed gaps of a path from the root into successive groups of \(M\), dropping an incomplete final group. Let \(T_j\) be their lengths. Define
\[
 D_M(w)=\sum_j (M-p_*T_j)_+,\qquad
 E_{M,\beta}(w)=\sum_j\big[\beta L M-T_j\log(1+q^{\beta-1})\big]_+ .   \tag{8}
\]
A final run of doublings is outside these groups. Both defects are observable on a single path.

**Theorem 129.4 [P] (truncated weights).** For fixed \(M,\beta\), uniformly over the listed cut trees,
\[
 \sum_{A_k}|v|^{-\beta}2^{-E_{M,\beta}(w_v)}
 \le 2^{kA(\beta)+o(k)}.                                           \tag{9}
\]
For \(\beta>0\), \(E_{M,\beta}\le\beta L D_M\), equality at \(\beta_*\). It vanishes for \(\beta\le\beta_0\).

[P] Set \(z=q^\beta,\ c=1+z/q,\ p=z/(q+z)\). The probability of a gap block under independent geometric gaps of parameter \(p\) is \(q^{-M}z^M c^{-T}\). Cap each atom at \(q^{-M}\), removing exactly the factor \(2^{-[M\log z-T\log c]_+}\). Place any missing mass on finitely many atoms with spare capacity. This is possible since infinitely many atoms tend to zero. The resulting law still has an exponential moment. For \(n\) complete blocks, integrality forces \(X\equiv a/d\bmod Q^n\) by successively undoing odd returns. Disjoint prefixes and (7) bound their total capped probabilities by \(Q^{-n}2^{o(n)}\). Multiply by \(Q^n c^k\), since total time is at most \(k\) and \(c>1\). The residual fewer than \(M\) marks have at most \((k+1)^M\) placements and weight at most \(\max(1,z)^M\). Sum over \(n\le k\), absorbing finitely many small \(n\) and (1). This proves (9). From the variational formula at \(p_*\), \(\log c\ge\beta Lp_*\), with equality at tangency. For \(\beta\le\beta_0\) use \(T_j\ge M\) and \(z\le c\).

### 4.1. Sharp interpolation without deleting any paths

**Theorem 129.4a [P][R: D19 §3.3 for the lower bound \(B\)].** There is a sharp version with **every** path retained. Give each path the modified linear height
\[
 H_\sigma=k-Ls+\sigma L D_M,\qquad 0\le\sigma\le1,
\]
and form its partition sum with inverse temperature \(\beta\). Let \(U_\sigma\) be the limiting log rate of the supremum over \(q\)-adic unit roots with unit paths, first \(k\to\infty\) then \(M\to\infty\), allowing either limsup or liminf at each stage. Then
\[
 U_\sigma(\beta)=\max\{B(\beta),-\beta[1-L+\sigma L(1-p_*)]\}.       \tag{10a}
\]
For the listed integer trees the rates lie between \(B\) and this maximum, also when replacing \(k-Ls\) by actual log height. In particular at \(\sigma=1\) both bounds **coincide at every real temperature**. For \(\beta\ge\beta_*\), any smaller \(\sigma\) fails to give that conclusion uniformly over unit roots. This sharpness assertion concerns the linearized profinite problem. The requested unmodified polymer has \(\sigma=0\).

[P] The lower bound \(B\) uses the repeated blocks with \(D_M=0\) explained in the corollary below, and the second lower bound for the supremum uses the all-odd fixed point. For \(0\le\beta\le\beta_*\), the ratio of each positive summand of \(E_{M,\beta}\) to the corresponding summand of \(D_M\) is at most
\[
 a_\beta=(\beta L-\log c)_+/(1-p_*).
\]
Indeed \((\beta L-x\log c)/(1-p_* x)\) is nonincreasing where \(1\le x<1/p_*\), since \(\log c\ge p_*\beta L\). The proof of (9) is uniform for linear heights on the profinite tree too. Since \(D_M\le(1-p_*)k\), it gives upper rate
\(A+(a_\beta-\sigma\beta L)_+(1-p_*)\), precisely (10a). For \(\beta\ge\beta_*\) first use the bound at \(\beta_*,\sigma=1\). The deterministic inequality \(s-D_M\le p_* k+M\) gives \(H_1\ge gk-LM\). Thus the upper rate at full charge is \(-\beta g\). Refunding \(1-\sigma\) of the charge adds at most \((1-\sigma)\beta L(1-p_*)\), as required.

[P] For negative \(\beta\), \(0<z<1\). In the proof of (9) instead use the block weights
\[
 Q^{-1} z^{M-\sigma(M-p_*T)_+}c^{-T}.
\]
Each is at most \(Q^{-1}\). Their sum is at most \(1+O(Mc^{-M})\). Indeed only \(M\le T<M/p_*\) increases the geometric weights. For each such \(T\), the number of compositions is \(\binom{T-1}{M-1}\le2^{T H(M/T)}\le q^M\), using \(h\le0\) beyond \(p_*\). Each new weight there is at most \(Q^{-1}c^{-M}\). Normalize down if necessary and fill any deficit as before. There are at most \(k/M\) complete blocks. The extra rate is bounded by \(M^{-1}\log(1+O(Mc^{-M}))\to0\). The all-odd linear height in (10a) is at most \(gk+O(M)\) for \(\sigma\le1\), so its term is dominated by the pure doubling ray for negative temperatures in this sign convention. This proves (10a). \(\square\)

[P] The excess over the annealed curve consequently has a precise price in the larger class of roots. A fixed-root improvement has to use information beyond that uniform class. In particular at \(\sigma=1\) the ordinary secant-slope argument in the same iterated limits gives entropy rate \(h(p_\beta)\) below tangency and zero at and above it, since (2) is differentiable also at the join. This last entropy assertion is for a fixed integer tree with the modified height.

**Corollary 129.5 [P][R: D19 §3.3 for the lower bounds] (full diagram with an explicit restriction).** Retain \(D_M\le\epsilon k\). For the restricted partition sums take either upper or lower limit in \(k\), then either upper or lower limit in \(M\), then \(\epsilon\downarrow0\). The result for **every real** \(\beta\) is \(B(\beta)\). With a fixed height window imposed on counts, take the window radius to zero last. The resulting spectrum is \(h((1-\alpha)/L)\) on \([g,1]\) and \(-\infty\) elsewhere.

[P] For \(\beta\le\beta_*\) use (9), at cost at most \(\beta_+ L\epsilon k\). For larger \(\beta\), every retained path has \(s\le p_*k+\epsilon k+M\), hence height at least \(gk-L\epsilon k-o(k)\). Compare with the critical sum. Taking an arbitrary pressure bound on a window gives the upper spectrum by minimizing \(B(\beta)+\beta\alpha\). For the lower bound repeat a **fixed** homogeneous block from §2 with frequency strictly below \(p_*\), then pad by doublings. On any interval the odd count is at most that frequency times the length plus \(2\ell+O(1)\), allowing for the fixed entrance. Thus for every sufficiently large \(M\) every complete \(M\)-gap group has frequency below \(p_*\). These paths have \(D_M=0\). Approximating each interior density and then the endpoints proves the claims, including the order of limits. The lower argument even allows the exact cut \(D_M=0\).

[P] In particular, if \(F_k(\beta)\ge B(\beta)+\eta\) along a subsequence at \(\beta>0\), then for **each fixed** \(M\) the Gibbs probability of \(D_M\le \eta k/(2\beta L)\) is at most \(2^{-\eta k/2+o(k)}\). Below tangency one can use the sharper \(E_{M,\beta}\) itself. For \(\beta_0<\beta<1\) at 3, charged groups have \(M/T_j>\log c/(\beta L)>1/L\), using \(A(\beta)>0\). They contract in the real linearized inverse dynamics. This is a necessary arithmetic signature. No estimate with \(M\) tending arbitrarily fast with \(k\) has been used.

[P] A check on sharpness is the uncut \(q\)-adic point \(-d/(q-2)\). The all-odd word alone needs the full correction \(\log(z/c)\) per step when \(z>c\). For any prescribed finite residue precision even a positive integer can shadow that point through an arbitrarily specified finite number of odd steps by choosing its higher digits appropriately. This is a varying-root obstruction only. [H] A bound on the total weighted contribution of charged groups on the **fixed cut integer tree** is missing. The local transfer cannot silently supply it.

**Corollary 129.5a [P][R: D19 §3.3 for the lower bound \(B\)] (one critical upper bound controls the entire cold branch).** On the original integer tree suppose only
\[
 \limsup_k k^{-1}\log Z_k(\beta_*)\le-\beta_*g .
\]
Then \(\log m_k/k\to g\), the successful record ratio has ordinary limit \(1/g\), and \(F(\beta)=-\beta g\) for every \(\beta\ge\beta_*\). At \(\beta>\beta_*\) the probability of a height at least \(k(g+\epsilon)\) is at most \(2^{-k(\beta-\beta_*)\epsilon+o(k)}\), and the entropy rate is zero.

[P] A minimum vertex gives the reverse speed inequality to (4). The same inverse-record argument now gives the ordinary limit. Since \(\sum a_i^t\le(\sum a_i)^t\) for \(t\ge1\), apply \(t=\beta/\beta_*\) to the critical weights and use (2)–(3) for the lower bound. On the indicated tail extract \(2^{-k(\beta-\beta_*)(g+\epsilon)}\) from its sum and divide by \(Z_k(\beta)\). This proves the tail assertion. Heights divided by depth are uniformly bounded by (1), so their expectation tends to \(g\), proving the entropy assertion by the next identity. [H] The hypothesis is open. Neither a speed estimate alone nor the linear pressure conclusion supplies a positive limiting participation sum.

## 5. Localization, genealogies and the proposed logarithmic correction

[P] For two independent draws let \(D\) be common prefix length and \(q_{12}=D/k\). If \(S_u\) is total unnormalized descendant weight at depth \(k\) below a prefix \(u\), then
\[
 \Pr(D\ge r)=\sum_{|u|=r}(S_u/Z_k)^2,\quad
 Y_2=\Pr(D=k)=Z_k(2\beta)/Z_k(\beta)^2,\quad
 H(\mu)/k=F_k-\beta F_k'.
\]
The identities follow by partitioning pairs and differentiating the finite sum. The effective number is \(1/Y_2\). The prefix metric is ultrametric for **all** temperatures since agreement through \(r\) is transitive. This alone says nothing about concentration on overlaps 0 and 1.

[P] On \(\beta<\beta_0\), entropy per step tends to \(h(p_\beta)\). Convexity bounds the derivatives by secant slopes, which converge and then squeeze to \(A'\). For \(2\beta\le\beta_0\) the exact log rate of \(Y_2\) is \(A(2\beta)-2A(\beta)\). For 3 at every \(0\le\beta<1\) it decays at least exponentially, since \(Y_2\le\max\mu\le1/Z_k\) and \(B>0\). Even a little beyond 1, positive \(\gamma\) would imply exponential decay whenever \(B+\beta\gamma>0\), by the same argument with \(m_k^{-\beta}\).

[P] For \(\beta\le\beta_0\), \(q_{12}\to0\) in probability with exponential tails at each positive fraction. In linearized weights scaled to \(z^s\), the denominator has rate \(\log c\). Every depth-\(r\) prefix has weight at most \(\max(1,z^{r/L})\,2^{O(\log k)}\) by (1) applied at \(r\). Uniformly its suffix partition is at most \(c^{k-r}2^{o(k)}\) by the uniform upper estimate, including forced doublings. For \(z\le1\), \(c>1\), and for \(1<z\le q/(q-1)\), \(z^{1/L}<z\le c\). The largest normalized cone bounds the sum of squares. Equation (1) costs only \(2^{o(k)}\). At any temperature where \(F\) exists differentiably on a neighborhood, the same secant proof evaluates the entropy. In particular, a linear frozen branch through the origin would have zero entropy **rate**, which allows a growing subexponential number of significant atoms.

**Theorem 129.6 [P] (a deterministic participation obstruction).** On no open interval of \(\beta>b>0\) can the pointwise limit of \(Y_2(k,\beta)\) equal \(1-b/\beta\), even along a common subsequence of depths. This holds on arbitrary finite energy landscapes.

[P] Fix \(\beta_1\) interior to the interval, leaving an interval to its right. Put \(r_i=m_k/|v_i|\) in decreasing order, padding by zeros, and \(G_k(t)=\sum_i r_i^t\). For a general energy landscape use the exponential of the negative energy gap instead. Since \(Y_2\le1/G_k(\beta_1)\), a positive limiting value gives \(G_k(\beta_1)\le C\) eventually. Thus \(r_i\le(C/i)^{1/\beta_1}\). Extract coordinatewise limits \(r_i^\infty\) by diagonal compactness. The sums converge locally uniformly in \(\Re t>\beta_1\) by the summable majorant there, with zero bases contributing zero. The limit \(G\) is analytic there and positive on the real axis. Hence \(G(2t)/G(t)^2=1-b/t\) on the entire real half-line \(t>\beta_1\) by uniqueness for real analytic functions. There are finitely many, say \(m\ge1\), limiting ratios equal to one, and the others are at most some \(\rho<1\). Their sum of \(t\)-powers is at most \(C\rho^{t-\beta_1}\). The ratio therefore tends exponentially to \(1/m\). For \(m\ge2\) this contradicts \(1-b/t\to1\). For \(m=1\) the limits agree, but \(1-G(2t)/G(t)^2=O(\rho^{t})\) decays exponentially while \(b/t\) does not (Stage-2 clarification `M1`). \(\square\)

[H] This does not exclude a disorder average, depth average, nonconstant subsequential behavior, condensation, or a limiting two-atom law for **scaled** overlap. Close relatives may contribute to its atom at 1 without being the same endpoint. The proposed log shift \(\log m_k=\gamma k+c\log k+O(1)\) is also open. In particular the minimizing vertices need not form a ray. [C] At depths 4,5,6,7,8 the minima are \(5,3,6,12,24\), while at 9 the minimum is 17 with parent 26. [P] Independent-branch heuristics cannot be used as a lower bound on arithmetic minima. [R: LW, abstract, curved prefix barrier \(\mathbb E C_n\ge n/\theta_*+(3/(2t_*))\log(n+1)-O(1)\)] A logarithmic lower correction in an averaged ternary **inverse clock** is a related result with a different root quantifier and clock. [H] We use \(3/(2\beta_*)\) as a model coefficient in bits only.

## 6. Certificates for the tree

[C] All files are in the Stage-1 verification bundle described in §16. A decimal in the next tables has absolute error at most one unit of its final place unless explicitly bracketed. `certify.py` encloses the analytic parameters by 60 bisections using only integers and rationals.

| \(q\) | \(p_*\) | \(g\) | \(1/g\) | \(\beta_*\) | \(\beta_0\) |
|---|---:|---:|---:|---:|---:|
|3|0.60908976792381|0.03461555826779|28.888743964887|1.4036799109675|0.3690702464285|
|5|0.42334594956328|0.01702114585224|58.750451272820|0.8079746811710|0.1386468838532|

[C] The actual intervals have the printed lower endpoints and upper endpoints one last unit larger. The log routine extracts the exact binary exponent, then uses 40 terms of \(2\operatorname{atanh}((y-1)/(y+1))\) on \(1\le y\le2\) at scale \(10^{32}\). The scaled omitted tail is below one since the argument is at most \(1/3\). Flooring the argument and each of two multiplications per power gives errors at most 4 scaled units per power by contraction (the previous error is multiplied by at most \(1/9\), the two argument errors cost at most \(2/3\) and two floors at most 2). The sum costs below 500 including the final divisions. Divide lower by upper and conversely for \(\ln y/\ln 2\).

[C] `walk.c` counts **all** paths by odd count. At depths \(36,40,42,48,52,56,60,62\) the sizes are respectively \(21122,66763,118631,666725,2107346,6660211,21050985,37423702\). The depth-62 minimum is 242. Unsigned 64-bit arithmetic suffices since \(v\le2^k\). The log has every row starting at 0. `fast.c` instead visits starts in increasing order below 60,000,000. At the first drop below the start it reuses the already proved time, saturating all answers beyond 650 at 651. If there is no such drop by 650 the sentinel is correct. Each intermediate odd multiplication is range-checked in unsigned 128-bit arithmetic. First occupancy proves minimality, even in a slot after an empty one. Each result is replayed to its first 1. `records.c` does a separate direct first-hit scan through 300. Its 301 rows agree exactly, and every depth through 62 also agrees with the inverse traversal.

[C] With \(c_k=(\log m_k-gk)/\log k\), using the **model** slope \(g\), `stats.log` gives the following. Every occupied slot is a certified minimum, since all starts below \(6\cdot10^7\) are scanned. The first empty slot is 405, there are 40 further occupied slots between 406 and 466, and 466 is the largest clock below \(6\cdot10^7\) (Stage-2 clarification `M2`).

| \(k\) | \(m_k\) | odd steps | \(\log m_k/k\) | \(c_k\) |
|---:|---:|---:|---:|---:|
|40|283|20|0.203616|1.270223|
|60|182|33|0.125130|0.919411|
|80|342|45|0.105223|0.893494|
|100|2023|56|0.109823|1.131982|
|160|15623|92|0.087071|1.146268|
|200|60169|116|0.079384|1.171349|
|280|886953|164|0.070566|1.238257|
|300|1812391|176|0.069298|1.264434|
|320|1252662|189|0.063302|1.103060|
|400|18749945|237|0.060401|1.193236|
|404|33333234|239|0.061858|1.271137|
|466|36791535|278|0.053933|1.015550|

[C] `leaves42` gives the entire exponential polynomial for all real temperatures. Each start was checked for uniqueness and first hit. `product.c` adds \(1/v^j\) by a balanced product tree using GMP. `z42.j` gives the **exact** numerator and denominator as two hexadecimal lines, without reduction. Independent modular recurrences modulo 1000000007 and 1000000009 check both integers, and exact cross multiplication checks the Gibbs enclosures. With \([a,a+10^{-20})\) indicated by \(a\), the results are

| \(j\) | \(a\) for \(Z_{42}(j)\) | numerator bits | denominator bits |
|---:|---:|---:|---:|
|1|0.10018345947507586282|3145676|3145680|
|2|0.00002625371346057558|6291344|6291359|
|3|0.00000003143232501098|9437013|9437038|
|4|0.00000000006043802765|12582684|12582718|

[C] At \(k=42,\beta=1\) the uncapped linearized numerator over \(2^{42}\) is 380557634065. `extra.py` replaces each \(3^M\) by \(\min(3^M,2^{T_j})\) for complete groups. The numerators at \(M=1,2,4,8,16\) are \(35779564609,151418313367,296520042211,360403429606,380557634065\). There are 155 charged group occurrences at 8 and none at 16. The zero at large \(M\) on a short tree is no uniform estimate.

[C] `polymer.c` and `certify.py` give the following sample. The two interior columns are overlap **survivals**, with indices \(\lfloor k/2\rfloor,\lfloor3k/4\rfloor\). The log supplies all 17 quarter-step temperatures and every common-prefix threshold at all six depths \(20,32,42,48,52,56\).

| \(k\) | \(\beta\) | \(F_k\) | \(H/k\) | half | three quarters | \(Y_2\) |
|---:|---:|---:|---:|---:|---:|---:|
|20|2|−0.503544|0.128933|0.9195823|0.5643186|0.3580192|
|32|2|−0.404834|0.142611|0.3552610|0.1779747|0.0845025|
|42|2|−0.362312|0.129585|0.2409828|0.1720089|0.0876857|
|48|2|−0.316709|0.089817|0.4591528|0.4367076|0.1994701|
|52|2|−0.276324|0.046451|0.8283393|0.8216527|0.4896157|
|56|0|0.404770|0.404770|0.0007738|0.0000136|0.0000002|
|56|0.5|0.132609|0.363291|0.0033593|0.0001589|0.0000040|
|56|1|−0.055285|0.232193|0.0840730|0.0431489|0.0091621|
|56|1.25|−0.116410|0.140664|0.3485376|0.2674395|0.0902143|
|56|1.5|−0.161166|0.076627|0.6716260|0.5951560|0.2686756|
|56|2|−0.231464|0.029357|0.9341664|0.9054310|0.5798406|
|56|3|−0.356190|0.009178|0.9953650|0.9925262|0.8574754|
|56|4|−0.476969|0.003516|0.9995132|0.9992164|0.9519545|

[P][C] **Interval audit.** Set \(D=2^{62},Q_0=2^{90}\). The program forms \(a=\lfloor D/\sqrt v\rfloor,\ b=\lfloor\sqrt{Da}\rfloor\) by descending integer Newton steps from an upper bound. The integer iteration stays above or at the integer square root and strictly decreases until there. In \(D\)-units the error in \(b\) is at most \(1+v^{1/4}\) by the difference of squares. For quarter indices \(j=0,1,2,3\) the weights are \(Q_0\) times \(1,b/D,a/D,ab/D^2\) rounded down. Further indices divide the weight four places back by \(v\) with flooring. At \(r=\lfloor j/4\rfloor\) the missing weight per leaf is at most
\[
 2+{\bf1}_{4\nmid j}\,2^{28}(3+v^{1/4})v^{-r}.
\]
Here iterated floors of division by the integer \(v\) equal one floor of division by its power. For \(r>0\) maximize the displayed term at the minimum leaf, otherwise at \(2^k\), rounding the fourth root up to a binary power. Let \(E\) be the resulting total bound and \(a_0\) the sum of stored weights.

[P][C] Binary log extraction normalizes to \([1,2)\) at scale \(D\) and floors after each squaring and normalization. Each step loses less than \(2/D\) in bits of log, with the loss discounted by \(2^{-i}\) in the original log. After 24 bits the total deficit is below \(2\cdot2^{-24}\). The height moment floors each summand, costing at most the leaf count in addition to this log error and \(kE\). At each depth the sum of squared stored cone weights \(C\) is accumulated exactly by three base-\(2^{40}\) limbs with five uncarried product coefficients. Each leaf moment product is below \(2^{120}\), each shifted sum below \(2^{120}\), total weight below \(2^{114}\), and each product coefficient sum below \(2^{106}\) since there are fewer than \(2^{24}\) leaves. Survival lies between \(C/(a_0+E)^2\) and \((C+2a_0E+E^2)/a_0^2\) by expanding the squares. The script checks monotonicity, root mass, collision against the double-temperature sum where available, and enclosure widths before rounding midpoints. No fluctuation in these tables proves a limit.

# II · Continent 130

## 7. What a degree table determines

[P] Here \(q=p^r\) is any finite field size, \(p\) prime. For a monic irreducible divisor \(P\) of degree \(e\), write \(Q=q^e\) for the residue field size. Use the completion at \(P\), equal to \(\mathbb F_q[[t]]\) when \(P=t\). A table on classes \(c\bmod P^b,\ b\ge1\), prescribes
\[
 T(f)=(m_cf+d_c)/P,\qquad P\mid m_cc+d_c,
\]
with nonzero polynomial multipliers. Use additive Haar probability. Two notions of drift should be separated. The nominal increment is \(\deg m_c-e\), **exact** whenever \(\deg f+\deg m_c>\deg d_c\), with \(\deg0=-\infty\). Its Haar mean is
\[
 \Delta=Q^{-b}\sum_c(\deg m_c-e).                               \tag{10}
\]
This is a stationary mean if the table preserves Haar, and a one-step average otherwise. A typical Haar series does not have finite polynomial degree.

**Theorem 130.1 [P] (balance).** Put \(s_c=v_P(m_c),\, y_c=(m_cc+d_c)/P\). Haar is preserved exactly when for every output \(y\)
\[
 \sum_{c:\ y\equiv y_c\bmod P^{b-1+s_c}} Q^{s_c-1}=1 .           \tag{11}
\]
Test only modulo the maximum precision appearing. Indeed a uniform point \(c+P^b u\) maps to \(y_c+P^{b-1}m_c u\), uniform on that ball. Divide input by output mass to get (11). A zero multiplier, if allowed, gives an atom and fails. For unit multipliers each output slot must occur \(Q\) times. If a fixed divisor has several distinct prime factors, use the product of its local completions. For input boxes of precision \(b_i\) at primes of divisor multiplicity \(a_i\) take \(b_i\ge a_i\). Replace the output precisions by \(b_i-a_i+s_{ci}\) and weights by \(\prod Q_i^{s_{ci}-a_i}\), where \(Q_i\) is that residue size. This follows by the same box computation and independent coordinates. The degree cost is the degree of the entire divisor.

[P] With one class per residue, even branch \(f/P\), and a common unit multiplier of degree \(d\) on every nonzero class, Haar holds automatically. The digit itinerary is an isometric full shift. If two inputs agree to positive precision, they use the same branch and lose exactly one digit of agreement. Conversely a specified branch has inverse \((Py-d_c)/m_c\) sending the whole completion onto that residue, so nested inverse cylinders realize every itinerary. The drift is \((1-1/Q)d-e\). For a nonunit common multiplier the even branch alone contributes \(1/Q\) everywhere and the others each contribute either zero or at least 1 where supported. Thus Haar fails, even though clean division may still hold.

[P] At \(P=t\), the constant-multiplier regimes are \(d\in\{0,1\}\) strictly negative with no high-degree increases (`M3`), \(q=d=2\) critical, and all \(d\ge2\) remaining cases positive. For irreducible \(P\), negative with increasing nonzero branch would require \(e<d<e+e/(Q-1)\), impossible since \(Q-1\ge e\). Equality with \(d>e\) requires \(q=2,e=1,d=2\), since \(2^e-1>e\) for \(e>1\). Changing to an irreducible quadratic or cubic alone cannot provide the suggested negative-drift analogue. For mixed unit tables (10) is the classification by degree, and at \(P=t\) two coefficients are minimal in the binary case with the even branch fixed. For \(q>2\) allowing distinct nonzero multipliers of degree zero already permits a single degree-2 slot at precision one. These are degree and measure classifications. The examples below preclude a general orbit classification by degrees alone.

## 8. Degree one, periodic words and rational inputs

**Theorem 130.2 [P].** Take \(P=t,\ m=at+b,\ a\ne0\), \(d_0=0\) on the zero branch with multiplier 1, and arbitrary legal \(d_c\) elsewhere. Every rational input regular at 0 is eventually periodic, with rational digit series. For polynomials let \(D=\max(0,\max_c\deg d_c)\). The ball of degrees at most \(D\) is forward invariant. All cycles are exactly its finite graph cycles plus the following disjoint lists at \(n>D\).

1. [P] If \(b\ne0\), put \(U=aI+bS\) on polynomials of degree at most \(n\), where \(Sf=(f-f(0))/t\), and \(b_c=(d_c+bc)/t\). On a nonzero digit the update is \(Uf+b_c\). List necklaces of nonzero digits of primitive length \(j\le(q-1)q^n\). Solve
\[
 (I-U^j)f=\sum_{i<j}U^{j-1-i}b_{c_i},
\quad \left(U^i f+\sum_{l<i}U^{i-1-l}b_{c_l}\right)(0)=c_i
\]
for degree exactly \(n\). Each consistent necklace gives exactly one cycle. Uniqueness comes from injectivity of the coding (§7), since \(I-U^j\) is singular when \(a^j=1\) (`M9`). Equivalently require polynomial division in (12) below. The leading coefficient forces \(a^j=1\).
2. [P] If \(b=0\), the constant digit updates by \(c\mapsto ac+(d_c/t)(0)\) for \(c\ne0\). Retain the nonzero cycles of this finite digit graph. On the remaining coefficients a full turn of length \(j\) acts by \(v\mapsto a^j v+B\) where \(B\) is the nonconstant part of the displayed affine sum. If \(a^j\ne1\), translate by the unique fixed point, so the return periods are 1 there and \({\rm ord}(a^j)\) elsewhere. If \(a^j=1\), they are 1 for \(B=0\), otherwise \(p\). Multiply by \(j\) and retain degree \(n\). The digit sequence may then have shorter period than the state.

[P] To prove exhaustiveness, degree never increases above the ball, and a zero digit there strictly drops it. At high degree the nonzero branches preserve it, so there are no mixed high cycles. The bound in item 1 counts polynomials of degree \(n\), and the coding is injective by §7. Item 2 is scalar affine iteration. For \(f=F/G,\ t\nmid G\) keep \(G\) fixed. A zero digit divides the numerator by \(t\), and a nonzero step sends it to \((mF+d_cG)/t\). Its degree never exceeds \(\max(\deg F,\deg G+D)\) using the initial numerator on the right. Finiteness proves the assertion. A preperiod \(i\) and period \(j\) give a polynomial plus \(z^i\) times the period polynomial divided by \(1-z^j\).

[P] For canonical offsets \(d_c=-bc,\ b\ne0\) there is also a closed classification. Until a zero occurs, the digits are
\[
 a^i\sum_{\ell=0}^n\binom i\ell (b/a)^\ell f_\ell.
\]
The sum is periodic mod \(p^h\) for \(p^h>n\) by \((1+X)^{p^h}=1+X^{p^h}\). If the test over that finite period has a zero, degree drops. Otherwise the cycle length is \({\rm ord}(a)\) times the least \(p^h>n\). Indeed the leading term requires the scalar order, and for \(j=p^h u,\ p\nmid u\), the first nonconstant term in \((I+(b/a)S)^j\) is a nonzero multiple of \(S^{p^h}\), acting nontrivially exactly when \(p^h\le n\). In the binary field a never-zero digit must always be 1. Injectivity gives just the nonzero constant cycle. In every larger field there are arbitrarily high cycles. Choose a nonzero, nonconstant function of digit \(h\) of \(i\) in base \(p\), with only nonzero values. The functions \(\binom i\ell,\ 0\le\ell<p^{h+1}\), form a basis on that period by triangularity, so it can be the displayed sum. Its period forces \(n\ge p^h\). Hence even canonical negative drift with bounded individual orbits need not mean finitely many cycles.

## 9. What Mason–Stothers really bounds

[P] For a prescribed cyclic sequence of table rows of length \(S\) write
\[
 M=\prod_{i<S}m_i,\quad C=\sum_{i<S}P^i d_i\prod_{j>i}m_j,\qquad
 (P^S-M)f=C.                                                    \tag{12}
\]
This follows by composition. Assume henceforth \(P\) irreducible and all \(m_i\) units at \(P\). Then \(P^S-M\) is a unit there. The unique rational candidate lies in the completion. For tables with memory verify every prescribed row, and require \(P^S-M\mid C\) for a polynomial. These tests are sufficient by iterating the identity and necessary by construction. For a one-digit table every word is legal by §7. For two-digit tables the same holds when for each current digit the mapping from second digits to output slots is a permutation. In the two-digit case, adjacent prescribed digits select a unique row and inverse iteration of the corresponding affine maps contracts by one digit each, with the specified next digit ensuring the full two-digit row. This supplies existence and uniqueness for infinite words as well. A primitive digit word then gives exact state period. Without the permutation property, mere balance (11) is insufficient for that conclusion.

**Theorem 130.3 [P] (Frobenius layers).** Let \(d_{\max}=\max(0,\max\deg d_i)\) over the table. Consider a polynomial cycle of minimum degree \(n>d_{\max}\). Rotate to a minimum and let \(r_M=\deg\operatorname{rad}M\). Define \(J\) as the largest power of \(p\) dividing \(S\) and every irreducible multiplicity in \(M\). Then
\[
 \deg M=eS,\qquad
 n\le eS-\deg(P^S-M)+\max_{i:d_i\ne0}(\deg d_i-\deg m_i)
 \le J(e+r_M-1)+\max_{i:d_i\ne0}(\deg d_i-\deg m_i).              \tag{13}
\]
Thus there are finitely many primitive cycles in any bounded range of \(J\), even for a table with memory. If \(J\le J_0\), take \(B\) the maximum of \(d_{\max}\) and the rightmost bound with \(J_0\) and the radical of the product of all table multipliers, maximizing also the offset term over the table. At most \(q^{B+1}\) cycles meet this bound since minima are distinct across cycles. If every offset vanishes, the only cycle is 0 by (12).

[P] At these degrees the increment is exact, hence the total balances and \(\sum_{j<i}\deg m_j\ge ei\). Each summand of \(C\) has degree at most \(eS-\deg m_i+\deg d_i\), giving the first inequality. For the other, divide the exponents in \(P^S,M\) by \(J\), taking roots of constants in the finite field. Write \(A-B=D\) for the resulting coprime triple. They are not all \(p\)-th powers by maximality. The Wronskian \(A'B-AB'\) is nonzero, since otherwise coprimality forces both derivatives to vanish and the field is perfect. Using each pair of the triple to write it up to sign shows it is divisible by \(ABD/\operatorname{rad}(ABD)\). Its degree is at most the sum of the two smaller degrees minus one. Subtraction gives the polynomial \(abc\) bound \(\max\deg\le\deg\operatorname{rad}(ABD)-1\). Consequently \(eS/J\le e+r_M+\deg D-1\). Raise back to power \(J\) to finish. \(\square\)

[P] This separates powers of the **denominator triple**, not powers of the start, nor repetitions of the word. For a specified nonzero polynomial start, the exact additional test for being a \(p^a\)-th power is divisibility of every nonzero exponent by \(p^a\), by perfection. In (12) one can equivalently test all irreducible valuation differences of \(C\) and \(P^S-M\). A common Frobenius factor of the denominator triple need not divide those multiplicities in \(C\). This distinction is essential in the next construction.

[P] On any polynomial trajectory, either a state repeats and the tail cycles, or the degree tends to infinity, since only finitely many polynomials lie below any fixed degree. For a finite table of unit multipliers, a periodic **row** tail forces a periodic state tail even in the completion. Two coincident row futures would otherwise have a nonzero difference with valuation decreasing by one forever. In the coding cases this rules out ultimately periodic **digit** escapes. It does not rule out automaticity.

## 10. One negative-drift example over each field with both pathologies

**Theorem 130.4 [P].** For every finite field, both phenomena below occur in the **same map**, with the standard zero branch and all multipliers units at \(t\).

* There are exponentially many primitive polynomial cycles along an unbounded sequence of periods.
* An explicit polynomial escapes, with a nonperiodic algebraic digit series.

[P] Write \(f\equiv a+bt\bmod t^2\). Use \(T(f)=(f-a)/t\) except for the two rows \((a,b)=(1,0),(1,1)\), called A and B. The pairs below give multiplier and offset **before** dividing by \(t\).

| Characteristic | A | B | \(\Delta\) |
|---|---|---|---|
| \(2\) | \((1+t^2,1+t+t^2)\) | \((1+t,1)\) | \(-1+3/q^2\) |
| odd \(p\) | \((1+t^p,t-1-t^p)\) | \((t^p-1,1+t)\) | \(-1+2p/q^2\) |

[P] For current digit 1 these rows swap next digits 0 and 1 relative to plain shifting. In characteristic two substitution into A gives the output 1 and into B gives \(t\equiv0\bmod t\) (`M4`). In odd characteristic A sends 1 to 1, and B sends \(1+t\) to \(t^{p-1}(1+t)\). Other slots stay fixed. Hence (11) and the adjacent-digit coding apply, and the displayed averages are strictly negative. In fact the digit process under Haar is independent and uniform. A prescribed string of \(j\) digits determines exactly one residue mod \(t^j\) by the successive inverse contractions, and conversely agreement mod \(t^j\) ensures agreement of those digits. Its probability is \(q^{-j}\). Thus even full independent coding coexists with the exceptional orbits.

### 10.1 Binary characteristic

[P] Use little-endian coefficient masks over the prime field, so that 369 means \(1+t^4+t^5+t^6+t^8\). Put
\[
 u=1+t,\qquad V=11110010,\quad V'=11100110,\qquad
 B=1+t^4+t^5+t^6+t^8.
\]
Here \(B\) denotes a polynomial, distinguished from the table row by context. Both words have five ones in two runs and end in zero. With the next digit 1 there are three A and two B rows, so both products equal \(u^8\). For \(V\) the assigned rows are A,A,A,B,zero,zero,B,zero. The additive numerator in (12) is
\[
 (1+t+t^2)(u^6+t u^4+t^2u^2)+t^3u+t^6=B .
\]
Since \(t^8+u^8=1\), the fixed polynomial is \(B\). More generally any concatenation of \(n=2^e\) words \(V,V'\) has denominator \(t^{8n}+u^{8n}=1\). All are polynomial cycles.

[P] For \(n\ge2\), exactly \(2^n-2^{n/2}\) binary block strings have primitive period \(n\), since every proper period dividing \(n\) divides \(n/2\). Each contains \(V\). The starts of runs of four ones are exactly the starts of the \(V\) blocks, including across cyclic joins. Any period must therefore be divisible by 8. Thus there are at least \((2^n-2^{n/2})/n\) distinct primitive cycles of period \(8n\), counting at most \(n\) aligned rotations per cycle. Here \(J=8n\) in (13).

[P] For the escape let \(N=2^j\), \(H=1+B\) and \(f_N=1+t^{4N}H\). The initial mask is **5889**. We claim
\[
 f_N\ \xrightarrow{\ 1^{4N}\ }\ B+t^{8N}H
       \xrightarrow{\ V^N\ }\ f_{2N}.                            \tag{14}
\]
Row A fixes 1. Subtracting this fixed point, \(4N\) repetitions multiply by \(u^{8N}/t^{4N}\). Since \(u^{8N}=1+t^{8N}\), this gives the middle value. The difference from 1 initially has valuation \(4N+4\), which verifies every two-digit row in that run. At the middle value the difference from \(B\) has valuation \(8N+4\), so all \(8N\) further rows agree with the cyclic word. The linear difference multiplier over them is \(u^{8N}/t^{8N}\), giving \(B+(1+t^{8N})H=f_{2N}\). The unbounded checkpoint degrees \(4N+8\) rule out repetition, hence prove degree escape at every sufficiently late time in the sense of tending to infinity.

### 10.2 Odd characteristic

[P] A one followed by at least one zero uses B, and a zero divides by \(t\). For \(K=p^j\) ones at cyclic spacings at least two with sum \(pK\), the product is \((t^p-1)^K=t^{pK}-1\). The denominator in (12) is 1. For \(j\ge1\), choose one gap \(p\), then \((K-1)/2\) pairs independently equal to \((p-1,p+1)\) or \((p+1,p-1)\). The unique gap \(p\) forces primitive period \(pK\) and canonically distinguishes the start. This gives at least \(2^{(K-1)/2}\) distinct cycles. Here \(J=pK\), since \(t^p-1=(t-1)^p\).

[P] Let \(N=p^j,\ f_N=1+t^{N+1},\ B=1+t,\ V=10^{p-1}\). Then
\[
 f_N\ \xrightarrow{\ 1^N\ }\ B+t^{pN+1}
       \xrightarrow{\ V^N\ }\ f_{pN}.                             \tag{15}
\]
Indeed A fixes 1 and multiplies the difference over the run by \((1+t^{pN})/t^N\). The word \(V\) fixes \(B\) by the explicit B update above. Its \(N\) repeats multiply the difference by \((t^{pN}-1)/t^{pN}\), giving \(B+t(t^{pN}-1)=f_{pN}\). The starting difference valuations \(N+1,pN+1\) respectively give the spare digit required at each last step. Again checkpoint degrees tend to infinity. The computations use only prime-field coefficients and hence work in all extensions. \(\square\)

[P] This is a sharp failure of any blanket inference from Haar, negative drift, a uniform digit process and polynomial \(abc\) to finite cycles or bounded polynomial orbits. The \(+1,0,-1\) binary degree pattern agrees with the proposed minimal example. The multipliers and offsets are part of the mathematics. In particular replacing \(1+t^2\) by \(1+t+t^2\) changes the block product.

## 11. Critical examples and a sharp offset test

[P] In this section \(q=2\), \(T(f)=f/t\) on zero and \((mf+d)/t\) on one, \(m(0)=d(0)=1\), \(\deg m=2\). The drift is zero. Write \(z=t^N,\ N=2^j\), and \(a,b\) for the fixed points of the repeated one and a chosen word \(V\) starting with one. In coordinates \(f=a+(a+b)y\) their iterates act as multiplication about 0 and 1 respectively. The required word is guaranteed by agreement to at least its length in the \(t\)-adic metric.

**Theorem 130.5 [P] (critical automatic escape and the offset divisor).** For \(m=1+t+t^2\), the infinite digit itinerary
\[
 \prod_{j\ge0}1^{2^j}(110)^{2^j}
\]
in chronological concatenation has a polynomial input **if and only if**
\[
 d_0=(1+t^2)(1+t+t^3)=1+t+t^2+t^5\quad\text{divides }d.
\]
Every such input escapes.

[P] First take \(d=d_0\) (mask 39). Then \(a=1+t+t^3\), \(b=(1+t)^3\), and \(a+b=t^2\). Indeed \(a=d_0/(m+t)\), and \(b=d_0(m+t)/(m^2+t^3)\), by (12). Start at \(f_N=a+t^2(z+z^2)\). In coordinate \(y=z+z^2\), the first \(N\) ones multiply by \(m(z)/z\), giving \(1+z^3\). Now \(N\) copies of \(110\) multiply the deviation from 1 by \(m(z)^2/z^3\), giving \(1+m(z)^2=z^2+z^4\), as desired. The corresponding starting differences have valuations \(N+2,3N+2\), proving both words. The first input is \(1+t+t^4\) (mask 19), and the checkpoint degrees grow without bound. For other \(d\), scaling by \(d/d_0\) intertwines both branches in the completion, preserves digits and gives the unique possible input. Its denominator cancels exactly as claimed. Indeed \(1+t+t^4\) is a unit at \(1+t\), and modulo the irreducible cubic \(1+t+t^3\) its remainder is \(1+t^2\). The cubic is irreducible since it has no binary root. \(\square\)

[P] In particular this specific construction fails at \(d=1\). [H] The 982 distinguishable finite kernel samples in §13 for start 71 at \(d=1\) do not prove either divergence or transcendence. [P] The construction also gives a direct example with both critical escape and infinitely many cycles. For \(m=1+t+t^2,d=1\), word \(1^K0^K,\ K=2^j\ge2\), has denominator \((1+t)^K\) and numerator \((m^K+t^K)/(m+t)=(1+t)^{2K-2}\), hence is polynomial and primitive. Multiply all states by \(d_0\) to transport those cycles. [R: D22 §5.1] This last family is an earlier result used here for coexistence.

[R: FW, proof of Proposition C(a), there attributed to Matthews, Example 9.1, written \(U(f)=((1+x^2)f+1)/x\). The source's “\(d\)” is the divisor \(x\), while here \(d=1\) is the offset (`M6`)] The critical \(m=1+t^2,d=1\) escape from \(1+t+t^3\) is a useful second check. [P] Its complete itinerary is \(\prod_{j\ge0}1^{3\cdot2^j}(10)^{2^j}\). Here \(a=1/(1+t+t^2)\), \(b=1\), \(y=z^3\). The first block multiplies \(y\) by \(m(z)^3/z^3\), yielding \(m(z)^3\). The word \(10\) repeated \(N\) times takes this to
\[
 1+(m(z)/z^2)(1+m(z)^3)=z^6.
\]
The two initial differences from the respective fixed points have valuation at least \(3N,2N\), since \(1+m(z)^3\) is divisible by \(z^2\). The initial rational expression \(a+(a+1)t^3=1+t+t^3\) is polynomial, hence so are all iterates, and checkpoint degrees \(3N\) grow. This proves the itinerary independently.

## 12. Explicit annihilators and exact kernel sizes

[P] All escaping itineraries just proved have the form \(1^{uN}V^N\) concatenated over \(N=p^j\). Here \(u\) is a positive integer, \(V\) a binary string of length \(v\) containing a zero, and \(l=u+v\). Write \(V(z)=\sum_{i<v}V_i z^i\) in chronological order. Relative to the all-ones stream the discrepancy occupies the second part of each block. With \(b_j=l(p^j-1)/(p-1)\) and \(G\) the digit series,
\[
 \begin{split}
 G(z)&=\frac1{1-z}
 +\left(\frac{V(z)}{1-z^v}-\frac1{1-z}\right) R(z),\\
 R(z)&=\sum_{j\ge0}\big(z^{b_j+up^j}-z^{b_j+lp^j}\big),\qquad
 R=z^u-z^l+z^lR^p.                                                \tag{16}
 \end{split}
\]
Indeed the discrepancy on each interval is its periodic template times \(1-z^{vp^j}\), shifted to the start of that part. The last identity uses \(b_{j+1}=l+p b_j\). This is an explicit inhomogeneous Frobenius equation. For a homogeneous operator write \(D=z^u-z^l\), \(F(Y)=Y^p\). Then \((F-D^{p-1})(1-z^lF)R=0\) with operator composition in the indicated order. The stream contains arbitrarily long one-runs and infinitely many zeros, so cannot be eventually periodic. A rational series over a finite field has a constant-coefficient recurrence after finitely many terms and thus eventually repeats. Conversely an eventually periodic series is rational by geometric summation. Hence both \(G\) and \(R\) are irrational and algebraic. Their full Hankel rank is infinite, since finite rank would make a finite collection of successive columns dependent and give a recurrence.

[R: G. Christol, T. Kamae, M. Mendès France and G. Rauzy, *Suites algébriques, automates et substitutions*, Bull. Soc. Math. France 108 (1980), 401–419, theorem as stated in B. Adamczewski and R. Yassawi, [A note on Christol's theorem](https://adamczewski.perso.math.cnrs.fr/Note_On_Christol.pdf), Theorem 1.1, p. 1 (`M7`)] Algebraicity over \(\mathbb F_q(z)\) is equivalent to \(q\)-automaticity. [P] There is also a direct finite-state proof here. Represent a state by \((A+B R)/(1-z^v)\) with prime-field polynomials. Substituting (16) changes the two numerators to \(A+BD,\ z^l B\) against \(1,R^p\). Multiply both by \((1-z^v)^{p-1}=\sum_{i=0}^{p-1}z^{iv}\). The denominator is now \(1-z^{pv}\). To select coefficients at indices \(pn+j\) simply select the same section of each polynomial numerator, returning to the old form. If the old degrees are at most \(d\), the new degrees are at most \((d+l+(p-1)v)/p\), so iteration has a finite degree bound. An \(r\)-fold section gives base \(q=p^r\). Distinct reduced pairs really are distinct sequences since \(R\) is irrational. This proves exactness of breadth-first enumeration starting from
\[
 (A,B)=(1+z+\cdots+z^{v-1},\ V(z)-(1+z+\cdots+z^{v-1})).
\]

[P] A residual obstruction **does** transfer. For a nonrepeating orbit in these isometrically coded maps the number \(P(h)\) of distinct length-\(h\) digit factors is at least the number of dates with degree \(<h\), since those states differ mod \(t^h\). For an automatic stream \(P(h)=O(h)\). Indeed take \(q^{a-1}<h\le q^a\). An aligned block of size \(q^a\) is determined by the vector of values of the finite kernel at its block index, and a factor needs at most two such blocks and an offset. Thus degree \(o(n)\) along the whole orbit excludes automatic escape. To see the contradiction, for each fixed \(K\) eventually the first \(Kh\) states all have degree \(<h\). This argument leaves room for the examples above.

[R: [`wave77-omega1-cert-and-c39-kill.md`](../autopsies/wave77-omega1-cert-and-c39-kill.md), Continent 39 item 2, and [Dossier #9](./divergent-orbit-atoms-complexity-hankel.md), Theorem 9.4] The first comparison is the elementary integer spacing argument. The second uses an arithmetic superlinear complexity theorem for escaping integer branch words with bounded odd offsets and gives the parity conclusion for finite Haar tables. [R: [Dossier #16](./mixed-haar-prime-support-and-multiplicative-weights.md), Theorem 99.4, certified at proof-sketch level] There is also a mixed-slope version. [P] Equations (14)–(16) refute the analogous automaticity exclusion in the present polynomial class. In particular, a long visible pattern generated by Frobenius need not encode a repetition of the state.

## 13. Field certificates and controls on the scope of the proof

[C] `fields.py` enumerates every three-digit input to test the two output coefficients. In field 4 the element encoded by 2 satisfies \(X^2=X+1\). The odd-field runs use prime fields, while the proof covers their extensions. Starts are consecutive little-endian base-\(q\) codes from zero. The finite census stops at degree above 60 or 300 newly visited states per start, sharing only certified tails. No cut is counted as escape. Primitive cycles are counted once, including zero.

| \(q\) | inputs for balance | sum of increments over \(q^2\) slots | census starts | unresolved | period × number |
|---:|---:|---:|---:|---:|---|
|2|8|−1|32|0|1 × 2, 8 × 1|
|3|27|−3|243|20|1 × 2, 3 × 3, 6 × 3, 9 × 1, 12 × 1, 54 × 1, 81 × 1|
|4|64|−13|512|0|1 × 2, 4 × 2, 8 × 1|
|5|125|−15|512|9|1 × 2, 5 × 19, 30 × 3, 90 × 1|
|7|343|−35|512|11|1 × 2, 7 × 10|

[C] The separate escaping starts were replayed through blocks ending at degrees \(72,82,72,26,50\) respectively. Independent cyclic inversions modulo \(t^{2S}\), followed by **exact polynomial forward checks**, give first-return periods 8,16,32 with multiplicities 2,2,12 among all 16 four-block binary strings, both at 2 and 4. The odd-field gap tests return at \(9,25,49\) respectively. These are words before quotienting by cyclic rotations.

[C] `binary.py` searches all masks \(0,\ldots,4095\) for each table. A row \(m_A,m_B;d_A,d_B\) uses A at \(1\bmod t^2\), B at \(1+t\bmod t^2\), and plain division on zero. Masks \(3,5,7\) mean \(1+t,1+t^2,1+t+t^2\). A cut means degree above 160 or 4096 newly visited states. The separate 16384-step probes do not use the census cut. `extra.py` checks (13) directly including the Wronskian bound on degree loss, factoring the product into \(1+t\) and \(1+t+t^2\). The small column includes every cycle with minimum degree at most the largest offset degree. The high column sums the remaining counts over Frobenius levels.

| table | small | high | unresolved starts | probe mask | degree at 16384 | peak |
|---|---:|---:|---:|---:|---:|---:|
|7,7 added 1,1|2|175|260|71|3304|3305|
|5,5 added 1,1|2|192|1064|11|12289|12289|
|7,7 added 39,39|7|68|535|19|8198|8198|
|7,3 added 1,1|2|12|0|71|5|6|
|5,3 added 7,1|2|24|424|5889|8203|8203|

[C] In the first row the high counts by \(J=4,8,16,32,64,128\) are \(1,5,109,35,17,8\). In the final row they are \(5,15,4\) at \(J=8,16,32\). The proposed \(7,3\) control has the same drift as the final row and passes Haar. Its cycles in this census have periods \(1,3,6,12,24\) with multiplicities \(1,1,1,8,3\). Thus the census itself sees behavior that depends on more than the degree table.

[C] `kernels.py` uses (16) for the exact kernel sizes, cross-checks 8192 coefficients each, and computes ranks of the leading Hankel matrices \((a_{i+j})_{0\le i,j<n}\) by prime-field elimination. Extension of scalars does not change rank, by the minor criterion.

| itinerary | base | kernel size | ranks at \(n=16,32,64,128\) |
|---|---:|---:|---|
| (14) |2|11|16,31,61,128|
| (14) |4|8|16,31,61,128|
| (15) |3|5|15,32,64,126|
| (15) |5|5|16,32,64,128|
| (15) |7|5|16,22,63,120|
| critical 7 added 39 |2|12|16,31,64,128|
| critical 5 added 1 |2|12|16,31,64,127|

[C] For the critical 7 added 1 probe from 71 the first 16 symbols of the \(2^{10}\) sections in the computed prefix give 982 distinct strings. Hence any kernel for that input contains at least 982 elements. This is a lower bound only. `two.py` and `pairs.py` are auxiliary two-block identity searches. In particular the latter finds the exponent tuple \((4,4,0;8,5,2)\) and coordinate polynomial \(z^4\) used in (14). `boot.c` checks an exploratory self-squaring ansatz with bounded height and time. Its negative output is not used as a theorem.

# III · Adversarial checks, dependencies and disposition

## 14. The five controls

[C] `controls.py` checks each fixed six-step word on both unit groups by lifting every terminal digit, and the complete column counts of \(M_{\beta,r}\) separately by branch through \(r=4\). It counts first hits with the return edge cut and checks uniqueness at depths 12, 24 and 36. It also gives scaled sums for \(\beta=1,2,4\) there. If the printed sum is \(a\) and level size \(n\), the enclosure is \([a,a+n]/2^{90}\).

| \(q,d,a\) | size at 36 | minimum magnitude | control role |
|---|---:|---:|---|
|3,1,1|21122|159|reference|
|3,−1,1|18285|545|sign|
|3,1,−1|18285|545|reflected sign|
|3,5,1|10942|462|shift|
|3,5,5|21122|795|exact scaled copy|
|3,5,187|39227|1189|second basin|
|5,1,1|504|1400|positive forward log drift|

[P][C] **Sign.** Reflection preserves every magnitude and mark when the offset is reversed. Positive \(3x-1\) has shortcut cycles starting at 5 and 17 of periods 3 and 11. Thus a pressure bound uniform in the sign cannot prove uniqueness of a positive cycle. The cut at 1 matters even on this control.

[P][C] **Constant lift.** Under \(3x+5\) the period from 187 is 27. The complete positive cut tree at 5 is the tree at 1 for \(3x+1\) multiplied by 5, since both inverse operations commute with scaling and divisibility by 3 is unchanged. Consequently for **all depths and temperatures** its pressure differs by \(-\beta\log5/k\), its minimum is multiplied by 5 and its Gibbs entropy, \(Y_2\), overlaps, and every path defect in (8) are identical. Yet it misses every nonmultiple of 5. Even an exact freezing theorem with complete genealogy of this component cannot detect universal coverage by itself.

[P][C] **Drift.** \(5x+1\) has periods 7 at 13 and 17, and 5 at 1 by \(1,3,8,4,2\). The sign of the nominal forward log drift is the sign of \(L/2-1\). The value \(\Lambda(1)=1\) ignores that sign. The inverse frequency argument still yields a positive slow-family exponent on the chosen component. No assertion of a particular divergent integer orbit is needed for this control.

[P][C] **Carry-free.** With multiplier \(1+t\) and offsets of masks 13,31,35, the respective cycles from 1 are \((1,7,2),(1,14,7,11),(1,16,8,4,2)\). The binary examples of §10 strengthen this control in the presence of increasing branches. In the proof of Lemma 129.3 the cyclic additive group was essential. In a positive-characteristic additive group one nonzero element generates at most \(p\) points. The window entropy contradiction does not transfer verbatim.

[P][C] **Steered offset.** Use \(d(x)=7\) at odd \(1\bmod4\) and 1 at odd \(3\bmod4\), with ordinary halving. In both cases \(3x+d(x)\equiv2\bmod4\), so each odd input stays odd and grows strictly faster than multiplication by \(3/2\). The script checks the first 5000 odd inputs, and the congruence proves it for all. The root identity \(X\equiv a/d\bmod Q^n\) in (9) uses a single constant offset. This control breaks exactly that line. We do not claim it preserves the entire Haar table.

## 15. Gate 0 and the elimination filter

[P] **Integer interface.** A failed positive orbit either cycles off the usual component or is injective, so supplies a missing positive integer and in fact a missing doubling ray. A proposed size argument would need to distinguish the loss of even one such ray. The scaled copy above preserves the entire normalized Gibbs data yet loses four residue classes out of five. The pressure margin for that comparison is **zero**. The result on slow successful starts is independent of a proof of coverage.

[P] **Polynomial interface.** An unbounded family of high cycles must force \(J\to\infty\) by (13). At periods \(S\) in §10 the denominator has degree zero and \(J=S\). Thus the lost degree is the entire \(S\), precisely where a sublinear bound would be needed. For injective polynomial paths the desired obstruction “automatic implies periodic” fails by the explicit Frobenius equations. Both engines are killed as universal arguments.

[R: [`wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md) §2, [`wave99a-theorem-m-inversion-and-f10.md`](../autopsies/wave99a-theorem-m-inversion-and-f10.md), D19 §11 (F11-NF) and [Dossier #29](./ramsey-posets-and-affine-ggt.md), Theorem 13 (F12-GGT)] The following table uses the program's barrier names. [P] No row certifies a bypass for the frozen target.

| Filter | Verdict in this wave |
|---|---|
| F0 | No inference for arbitrary piecewise affine rules. Both arguments use their explicit branch alphabets. |
| F1 | Unit conjugacy and sign reflection leave the main profinite estimate intact on cycling controls. |
| F2 | A finite precision matrix resamples a missing digit. Even deep finite statistics cannot substitute for the limit at a specified integer. |
| F3 | The odd steering rule invalidates the constant-offset expansion and forces escape. |
| F4 | Haar averaging and exact digit independence coexist with exceptional polynomial trajectories. The estimates (3) and (9) are genuinely pointwise, but concern ancestors of successful vertices. |
| F5a | Equation (12) always has its rational solution. Only division and branch consistency make it a polynomial cycle. |
| F5b | The fixed-\(J\) result loses uniformity exactly in explicit primitive families. A fixed block size in (9) is also not a uniform estimate in growing \(M\). |
| F6 | Testing whether the union of first-hit spheres covers every integer is the original question. No coverage argument is hidden in (4). |
| F7 | The entropy increment proves concentration bounds, without a Fourier detector for a single missing integer. |
| F8 | The sign of drift changes at 5 while the harmonic eigenvalue stays 1. Negative mean and actual degree increases coexist with algebraic escape. |
| F9 | A finite lift can preserve all low slots. In the new tables even the exact digit law fails to determine polynomial boundedness. |
| F10 | Full genealogy of a scaled component still misses how other components attach or fail to attach. The argument has no global incoming-edge pairing test. |
| F11-NF | No local norm or ideal-factorization inference excludes the known number-field controls. The proof of (13) uses a derivative and perfection in positive characteristic. |
| F12-GGT | Valuations of the denominator alone lose numerator cancellation. The explicit offset test in §11 needs the numerator and does not furnish a group-geometric integer selector. |

### Ranked remaining gaps

1. [H] **Integer pressure.** Prove an upper bound of \(2^{kB(\beta)+o(k)}\) on the unmodified contribution of paths with \(D_M>\epsilon k\), in a regime permitting \(\epsilon\downarrow0\). For the cold endpoint, even exclusion of one path with \(s>(p_*+\epsilon)k\) for every large \(k\) is unresolved. Uniform estimates over arbitrary profinite roots fail that test. The comparison theorem quantifies the estimate still required.
2. [H] **Fine statistics.** A bound on exponential rates would leave the point process of near-minimal vertices and their ancestry open. The finite tables and Theorem 129.6 neither prove nor refute a random or averaged one-step replica-symmetry-breaking law. The logarithmic shift on the actual integer tree is unproved.
3. [H] **Specific polynomial orbits and the integer bridge.** The \(7,1\) critical polynomial input 71 and global dynamics of the \(7,3\) unit-offset table remain separate problems. The degree classification and the simultaneous counterexamples are not a decision algorithm for arbitrary tables. No mechanism here forces the absence of positive integer cycles or divergence.

[P] The exact distinction visible in the constructions is \((1+t^a)^{p^j}=1+t^{ap^j}\), which keeps the branch perturbation invisible to low digits for a whole scaled block. Over the integers \(v_2(3^{2^j}-1)=j+2\) for \(j\ge1\), by factoring the next square and noting that \(3^{2^j}+1\) has valuation one. This is only logarithmic precision in the run length. The carry-free return construction therefore loses its scaling margin. What does transfer is the elementary spacing test and the necessity of distinguishing exact lifts. Neither supplies the missing global exclusion.

## 16. Replay and independent checks

[C] The Stage-1 verification bundle contains the C sources `walk.c`, `polymer.c`, `fast.c`, `records.c`, `boot.c` and `product.c` (GMP), the Python scripts `certify.py`, `fields.py`, `binary.py`, `kernels.py`, `controls.py`, `extra.py`, `two.py`, `pairs.py` and `verify.py`, the command list `replay.txt`, the manifests `sources.sha256` and `outputs.sha256`, and the data `leaves42`, `p20`, `p32`, `p42`, `p48`, `p52`, `p56`, `z42.1`–`z42.4` and the logs. Each command runs under `ulimit -v 240000` with an 11-second timeout, including compilation, and the budget applies to each command separately. `timings.txt` records command, elapsed seconds, maximum RSS in KiB and status. All jobs exit zero. The longest took 6.56 seconds. The two scans, forward/backward replay, independent rational and interval sums, double-temperature check, symbol replays, state-section checks and cycle inequalities completed with zero discrepancies.

[C] **Relocatable replay (erratum `E5` absorbed).** As shipped, `replay.txt` sets a host-specific GMP prefix `B`, **regenerates** `sources.sha256` instead of checking it, and `verify.py` reads the manuscript from a fixed absolute scratch path. Neither manifest covers the manuscript or the frozen target. To replay elsewhere:
1. Copy the sources, `replay.txt`, `outputs.sha256` and `sources.sha256` into an empty directory. Run `sha256sum -c sources.sha256` **before** anything else and keep a copy of the shipped manifest.
2. Set `B` in `replay.txt` to the local GMP prefix, and point the manuscript path in `verify.py` at the local copy of the Stage-1 manuscript. These two edits change the recorded digests of `replay.txt` and `verify.py`, so check them against the shipped manifest from step 1.
3. Run the commands of `replay.txt` (each under `ulimit -v 240000` and `timeout`). The script's `cmp outputs.new outputs.sha256` is the byte-identity test.

The Stage-2 referee ran exactly this procedure. The relocated replay regenerated every output byte-identically (`cmp` passed under `set -e`), `verify.py` printed both `OK` lines, and the longest job took 6.52 s.

[P] Referee notes. The first-hit versus full-preimage distinction changes the clock statement. The \(q\)-adic transfer uses division with one extra digit and the positive integer estimate uses distinct real vertices. The square-root enclosure propagates the inner truncation through the outer root. In the polynomial examples the extra digit needed for branch selection is verified before each block. A repeated itinerary and a primitive polynomial start are different conditions when multipliers are not units. The restricted and unrestricted phase statements have intentionally different quantifiers.

[C] Complete data hashes are in `outputs.sha256` and source hashes in `sources.sha256`. Selected SHA-256 digests follow. Timing metadata are excluded from deterministic hashes. The SHA-256 of `outputs.sha256` is `315e9bc707a31a51abdcf4e38294faa9b5f4047cb01ad136d311790ee50018d7` and that of `sources.sha256` is `8df5987464878fb8db373e9f47e7bfb765b633a3b68747bf73978ca8c5ca7b0a`.



```text
fd01b7510607687603f26d5ac112604db1d30f1f7360fee2767f745178b6ab1d  binary.log
050539484d37d98872a21fb97cdbc53c034f4c7aebc5942a2b091b6ac8abbf08  controls.log
bb7ef2caf41a1ee7e1cfe19cad2edf191191b0c143902f3b7696a528f6c8489f  extra.log
18e633820f4ad9e95ee773d56c8aa5553c5f484d1c8263ab4d79dd3a35b7c0d7  fast.log
442b9e2501cf2ed40c36f1999f4f703be59f50e3b3d3f20aab7697924c2c54e5  fields.log
62709a48c52f1a6d1ec37d40095943b7e3014ed6ea638e66e1220ad2477f4f1a  kernels.log
518b6cc518002311433decfabdbec2989f28e81f4af0a6e15292b323a88f0bc4  records.log
433ed1cfe067292f7df66ccc79321f85def0a3f008f835061bf1c107753e88a8  stats.log
2c8397c1f4b475fe8fd8a67583ca16924ea8abb14458d0bc0a2adf25f45b04c5  walk.log
fff0cacbf4393e432ccdd7afcff3512fd3728728bbd707ac8a1f8741953d8350  p56
600e4bddaad99a32549afc8c1b7272929904a6704f228f4bd444e397a2a713b6  z42.1
a1ebf72066871c8b6f97db1f49e93248ee0e9f0f7122b7657f0a70b8132d4726  z42.2
4294116fda6c0a03791cc41b705f7cca8d1211d576eda2d1944ebcf4a01e25fb  z42.3
eb017574eb5ed6256396546508075eb67c4a052681fe3868d92d132d1c2ad84e  z42.4
```

---

## Referee Certification Record

**Verdict: `CERTIFIED WITH ERRATA`.** 0 Fatal, 5 Errata (`E1–E5`, all absorbed above), 9 Minor notes (`M1–M9`, reflected above). Every theorem statement survives. The errata make one inherited conditional dependency explicit (`E1`), correct priority (`E2`), fix one misworded sentence (`E3`), and repair citation hygiene (`E4`) and replay relocatability (`E5`).

**Integrity.** The frozen statement hash `9932b904…c74f` was verified, and the repository was left untouched. `sources.sha256` passed 16/16 and `outputs.sha256` 25/25. The digests of both manifests match the values printed in §16. A relocated replay in a fresh directory exits 0 and regenerates all outputs byte-identically. Its longest job took 6.52 s.

**Independent recomputation.** The referee wrote fresh C and Python from the definitions, with no Stage-1 code reused, and ran every job under `(ulimit -v 240000 && timeout 12s …)`. There were 16 check families and more than \(6\cdot10^7\) elementary assertions, with 0 mathematical discrepancies:
- **Records.** Exact first-hit clocks for all \(6\cdot10^7\) starts. All 445 certified minima are identical to Stage-1, including \(m_{404}=33{,}333{,}234\) (239 odd steps), \(m_{466}=36{,}791{,}535\), the first hole at 405, and the depth 4–9 minima \(5,3,6,12,24,17\).
- **Inverse trees.** An independent DFS gives \(|A_{62}|=37{,}423{,}702\) (minimum 242), all listed level sizes, and an identical depth-42 leaf set of 118,631. All seven control rows match (sizes and minimum magnitudes at depth 36). The \(3x+5\) tree at 5 is exactly 5 times the \(3x+1\) tree at 1 through depth 24.
- **Exact sums.** A GMP recursion gives \(Z_{42}(j)\), \(j=1..4\). Numerators and denominators are **integer-identical** to Stage-1, and the 20-digit floors and bit lengths match.
- **Constants.** At 70 digits, \(p_*,g,1/g=28.8887439648876\ldots,\beta_*,\beta_0\) were recomputed for \(q=3,5\), with the tangency, \(p_{\beta_0}=1/q\), \(h(1/2)=\alpha(1/2)\) and a Legendre-grid check of (2).
- **Polymer tables.** All 510 entries (\(F_k\), \(H/k\), two overlap survivals, \(Y_2\)) over 6 depths and 17 temperatures agree to every printed digit. The capped linearized numerators for \(M=1,2,4,8,16\) and the 155 charged groups at \(M=8\) agree exactly.
- **Controls.** 5,066 assertions cover the cycles of \(3x-1\), \(3x+5\) (187, period 27) and \(5x+1\), the steered offset, and the averaged-lift column-sum identity for \(q=3,5\), five offsets and \(r\le4\).
- **Theorem 130.4.** Over \(\mathbb F_2,\mathbb F_3,\mathbb F_4,\mathbb F_5,\mathbb F_7\) the referee checked exact digit independence, balance (11), increment sums \(-1,-3,-13,-15,-35\), escape checkpoints (14) through \(N=64\) and (15) through \(N=27,25,49\), and cycle families with denominator exactly 1. These give first-return periods \(8,16,32,64\) with multiplicities \(2,2,12,240\), 30 primitive cycles at period 64, and \(2^{(K-1)/2}\) cycles at period \(pK\) for \(K=3,9,5,7\).
- **Censuses.** The field census reproduces every row (unresolved \(0,20,0,9,11\), with identical period lists). The binary-table census, ported to C, reproduces every row: small/high/unresolved, \(J\)-level splits, the \(7,3\) period list, and probe degrees \(3304,12289,8198,5,8203\) with peaks. Inequality (13) holds on all 479 high cycles (471 binary-table + 8 field-census). It is **tight** on every high cycle of the tables \(5,5\), \(7,3\) and \(5,3\).
- **Theorem 130.5.** The itinerary and checkpoints were verified from 19 through \(N=512\). For all 256 odd offsets \(d<512\), the input realizing the itinerary is a polynomial exactly for the 8 multiples of \(d_0=39\). The Matthews–Leigh itinerary was checked through \(N=512\), and the \(1^K0^K\) cycles and their \(d_0\)-transports for \(K\le32\).
- **Automaticity.** Kernel sizes \(11,8,5,5,5,12,12\) are stable at three prefix lengths of a \(2^{21}\)-term stream. All 28 Hankel ranks match. Equation (16) holds through \(z^{4000}\). The 982 distinct \(2^{10}\)-sections were confirmed.
- **General theorems.** Formula (11) agreed with the direct pushforward on 400/400 random tables, unit and nonunit. For Theorem 130.2, a brute-force check covered ball invariance, the absence of mixed high cycles, canonical cycle lengths \(\mathrm{ord}(a)p^h\) (high cycles at degrees 2 and 6 for \(q=3\)), and eventual periodicity of rational inputs.
- **Citations.** D19 §3.3 and its Wave 117 note, D21 §10, D18 target A1, D22 §5.1, D5, D9, D16, D24, D29, rStation papers 80 v3 and 150 v1, and Adamczewski–Yassawi Theorem 1.1 were all checked on source.

**Absorbed errata.**
- `E1`: the conditional dependency of all Part I lower bounds on (D19) §3.3 / Lemma 19.1, which carries an external-review recommendation, is now explicit.
- `E2`: priority for \(1/g\) is credited to (D21) §10, and the new content is identified.
- `E3`: “\(A>0\) is impossible” is corrected to “\(F=A\) fails, since \(A>0\ge F^+\)”.
- `E4`: non-public scratch paths and internal labels in citations are replaced by repository-relative links to the certified dossiers.
- `E5`: relocatable replay procedure.

**Minor notes reflected.**
- `M1`: the \(m=1\) case of Theorem 129.6 contradicts \(1-b/t\) through the decay rate, not the limit.
- `M2`: all occupied slots up to 466 are certified.
- `M3`: degree-0 multipliers.
- `M4`: “B gives \(t\equiv0\)”.
- `M6`: Matthews–Leigh locator and notation.
- `M7`: authors of the Christol note.
- `M8`: Lemma 129.3 is recommended for external review alongside Lemma 19.1.
- `M9`: uniqueness in Theorem 130.2 comes from coding injectivity.
- `M5` (report only): `docs/STATUS.md` and the Stage-1 autopsy call \(F=A\) on \(\beta\le\beta_0\) “unconditional”; it is conditional on (D19) per `E1`.
