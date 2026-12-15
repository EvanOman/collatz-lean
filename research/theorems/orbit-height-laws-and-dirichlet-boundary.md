# Stage-2 Certified Permanent-Theory Dossier #23 — Heights of Shortcut Orbits, a Natural Boundary for Rational-Cycle Zetas, and Reduced-Denominator Pressure

> **Epistemic status:** **STAGE-2 CERTIFIED WITH ERRATA ABSORBED.** An independent hostile cross-model referee audited every statement line by line. The complete Stage-1 replay passed on a copied bundle under `ulimit -v 240000` and `timeout 12s` per job (about 33 s), reproducing all 8 result digests and the table-against-text check. Independently written referee code recomputed every table and enclosure it covered (§15) with 0 mismatches. That covers all 13 fourteen-digit enclosures by different formulas, the 10⁷-start census of five rules with all 36 histograms, and all 96 Dirichlet polynomials. The referee found 0 fatal errors. Errata E1–E6 (repairable) and M1–M10 (minor) are absorbed and listed in §14. These are paper proofs; there is no Lean. `Collatz.Conjecture` remains **open**, and no computation here verifies an infinite asymptotic.
>
> **Markers:** [P] paper proof given here; [C] bounded exact computation; [R] attributed input; [H] open question or unproved inference. A tag governs the block that follows it, including its formulas, proof steps and attached tables, until replaced. A combined tag means the proof uses the indicated inputs. Decimal endpoints are rationals. Stage-2 additions are marked "(Stage 2)".
>
> **Dependency map ([R]):**
> - **(Tao)** T. Tao, *Almost all orbits of the Collatz map attain almost bounded values*, Forum Math. Pi **10** (2022), e12; [arXiv:1909.03562](https://arxiv.org/pdf/1909.03562#page=35) (v7, §7.1, PDF pp. 34–35): (7.7)–(7.10), Lemma 7.2 ("Cancellation for white points") and Proposition 7.3 ("Renewal process encounters many white points"). It is used **only** through the marked digit-removal lemma of §4.1. That lemma is the marked form already used in Dossier #7 §2 and Dossier #21 §3.1.
> - **(D7)** Dossier #7, Theorem B ([`haar-table-natural-density-mazur.md`](haar-table-natural-density-mazur.md)). Every 3-unit target of `3n ± 1` and `3n + 5` has a predecessor set of positive lower natural density. This is the **sole source of `p > 0`** for unedited rules (§4.3 reproduces its constant-offset proof). Every assertion below about conditional laws, positive-mass atoms, divergence of full moments, rotating mantissas of positive mass, or the positive mass of the edited basins in §5 is conditional on it. Dossier #7 carries an external-review flag: this positivity is a repository result and is **not** established in the published literature, which proves only power lower bounds.
> - **(D21)** Dossier #21 ([`rotating-local-limit-and-fusion-graphs.md`](rotating-local-limit-and-fusion-graphs.md)): §§3–4 (marked scalar renewal, existence of the basin density `p`), §1 (first descent, comparison only), (13a) (the clipped component `p·E W^{-1}`), and §12 (the `F-REC`/`F-LOC` classes). The existence of `p` is re-proved in §4.2. Like (D7) it rests on (Tao) plus an asymptotic argument that no finite computation can test, so external expert review of §§4.1–4.2 is recommended before citing it as literature.
> - **(Mat)** E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers II*, Izv. Math. **64** (2000), 1217–1269. It is used in the form of Theorem 2.1 (eq. (2.2)) of A. Alahmadi, A. Altassan, F. Luca and H. Shoaib, *k-generalized Fibonacci numbers which are concatenations of two repdigits*, Glasnik Matematički **56(76)** (2021), 29–46 ([p. 31](https://hrcak.srce.hr/file/377107#page=3)). The use is **only** the polynomial separation of `K log a` from `n log 2` in §9.1 and hence the upper bounds of Theorem 114.2 and §9.3.
> - **(M)** Meta-barrier catalogue:
>   - Theorem M and `F0–F8`: [`../autopsies/wave60-meta-barrier-and-continents24-25.md`](../autopsies/wave60-meta-barrier-and-continents24-25.md);
>   - `F9`: [`../autopsies/wave82-thmh-cert-and-c46-w8-kill.md`](../autopsies/wave82-thmh-cert-and-c46-w8-kill.md);
>   - `F10`: [`../autopsies/wave99a-theorem-m-inversion-and-f10.md`](../autopsies/wave99a-theorem-m-inversion-and-f10.md);
>   - `F11-NF`: Dossier #19 §11 ([`extremal-trees-sumsets-and-quadratic-countermodels.md`](extremal-trees-sumsets-and-quadratic-countermodels.md));
>   - `F-REC`, `F-LOC`: Dossier #21 §12.
> - **Background only:** [`../../docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) and [`../../docs/STATUS.md`](../../docs/STATUS.md) (Test 140); the frozen statement `Collatz.Conjecture` in [`../../Collatz/Statement.lean`](../../Collatz/Statement.lean). The Stage-1 report is [`../autopsies/wave112a-c113-orbit-heights-and-c114-cycle-zetas.md`](../autopsies/wave112a-c113-orbit-heights-and-c114-cycle-zetas.md).
> - Everything else is proved inline.
>
> **Scope boundary:**
> - Part I is a distributional theory of the **successful** submeasure of a fixed periodic basin. Its mass `p` is the essential missing scalar, and nothing here shows `p = 1`. The laws hold equally for `3n − 1`, `3n + 5` and for sparse edits carrying escaping orbits, so they cannot by themselves decide convergence (§§11–12).
> - Part II concerns zeta functions and pressures of **rational** periodic points. These are unchanged by dilation, which converts rational cycles into integral ones (§11). None of them can by itself exclude an additional integer cycle.
>
> **Notation (M1).** Symbols are local to their part. In Part I, \(\lambda=\log_2 3\), \(c=1/\lambda\), \(\eta=H_2(c)\), \(\delta=2-\lambda\); \(F\) is the ladder measure in §§1–3 and \(F_j\) the affine offset in §4. In Part II, \(A,B,P\) are tilted branch weights, \(L_n,U_n\) lower and upper binomial sums, \(E=2^\eta\), \(R_*=E^{-1}\); in §9, \(b\) is a reduced denominator and \(\Delta=|2^n-a^K|\). The symbol \(p\) is the basin density in Part I and a prime in §9.1 only.

---

## 0. Abstract and main theorems

**[H] `Collatz.Conjecture` remains OPEN.** [P] The frozen proposition asks whether every positive integer reaches 1 under the ordinary map. Throughout this paper \(T=T_{a,d}\) is the *shortcut*, with \(T(x)=x/2\) on even inputs and \(T(x)=(ax+d)/2\) on odd inputs. For \(a=3,d=1\) shortcutting preserves the event of reaching 1, because the omitted output is even. It can change the maximum, the number of steps and the number of records. All orbit statistics below refer to the shortcut. A peak includes time zero and uses the whole forward path, including any eventual cycle.

[P] Tags scope over their paragraphs, proofs, equations and tables until changed. [P] denotes a proof here, [C] an exact finite calculation, [R] an identified input, and [H] a question left open here. A combined [P][R] denotes a proved implication with the stated imported theorem. Natural logarithms are written \(\log\), binary ones \(\log_2\).

* **[P][C] 113.1–2.** The height of the fair multiplier walk has a pure point law and tail \(C_W/u\) asymptotically, with \(0.83183756852216<C_W<0.83183756852217\). Its no-ascent mass is \(0.28631539653000\ldots\). The occupation time above the origin has the law of the final record time, with an exponential tail times a power. The number of records is exactly geometric. Section 3 gives rational certificates.
* **[P][R] 113.3.** On any fixed periodic basin of the three tripling rules considered here, the scaled location, height, first peak time, occupation and record count have a joint limit. The height law survives conditioning. The proof uses a marked Fourier estimate from (Tao). Existence of \(p\) is re-proved here (as in (D21)); its positivity for unedited rules is (D7). It also handles logarithmically sparse edits retaining the designated cycle. Strict peaks have rotating, nonuniform mantissas under natural counting. Logarithmic counting removes the rotation. All positive moments of order at least one diverge in the empirical limit on a positive-mass basin. A single explicit trimming rule suffices for every smaller order and for log heights.
* **[H]** Full subcritical empirical moment convergence and full empirical log-height convergence on the unedited basin remain unproved here. Section 5 isolates the exceptional contribution exactly.
* **[P] 114.1.** For each real tilt and either sign of a nonzero **odd** offset, the positive rational zeta function has a natural boundary for *meromorphic* continuation on the entropy circle. Inside that circle it has exactly one simple pole on the bulk side and none otherwise. The critical point has an additional square-root law on the positive radius. Section 8 gives exact spectra with explicit choices of scalar field and function space.
* **[P][R] 114.2.** For all \(s\ge0\), the reduced-denominator pressures for \(3x+1,3x+5,3x-1\), respectively, are
\[
 (1-s)_+,\qquad (1-s)_+,\qquad (\eta-s)_+,\qquad
 \eta=H_2(\log_3 2).
\]
[P][R] The proof counts possible least points and uses a prefix restriction for the minus sign. Its external input is a polynomial separation of powers from Matveev. [P][R] The quintuple control has bounds \((H_2(\log_5 2)-s)_+\le\Phi\le H_2(\log_5 2)(1-s)_+\). [H] For the unrestricted control the interior gap is specified below. [P][R] Section 9.3 proves the lower curve exactly on cycles of binary log-span at most \(n^{3/4}\).
* **[C]** The orbit census is exhaustive through \(10^7\) for each of five rules. The denominator census gives the complete finite Dirichlet polynomials through period 24 on four rules, including the coefficients in Appendix A.

[P] The two phenomena meet at an irrational slope. In the first problem large deviations pay an entropy deficit. In the second the complementary binomial tail, however small relative to the dominant term, retains every harmonic of the irrational cutoff. The final audit explains why neither calculation detects an additional integral cycle one at a time.

# Part I · Continent 113

## 1. The height law and its tail

[P] Put \(\lambda=\log_2 3,\ c=1/\lambda,\ H_2(v)=-v\log_2 v-(1-v)\log_2(1-v)\) and \(\eta=H_2(c)\). Use independent fair bits \(B_j\), \(S_j=\sum_{i=1}^j B_i\),
\[
 X_j=S_j\log3-j\log2,\qquad Y_j=e^{X_j},\qquad W=\sup_{j\ge0}Y_j.
\]
There are no ties, since \(3^k=2^j\) with nonnegative exponents forces \(k=j=0\). For \(m(t)=(1+3^t)/2^{t+1}\), strict convexity, \(m(0)=m(1)=1\) and \(m'(0)<0\) give the unique positive Lundberg exponent **1**. The process \(Y_j\) is a positive martingale. Since \(m(1/2)<1\), the probabilities \(X_j>-\epsilon j\) are summable for small \(\epsilon>0\) by exponential Markov. Thus the peak is attained at a unique finite \(J\) almost surely. For 5 the **log** drift is positive since \(\sqrt5>2\), and the opposite exponential bound gives \(X_j\to+\infty\). An arithmetic mean multiplier above one by itself would not imply this.

[P] Let \(\tau=\inf\{j\ge1:X_j>0\}\), with \(H=X_\tau\) on success, \(h_+=\log(3/2)\), and
\[
 F(dt,dh)=\Pr(\tau\in dt,H\in dh,\tau<\infty),\quad
 f=\int dF,\quad \alpha=1-f.
\]
Here and below the time coordinate is discrete. Under \(\Pr_*\) give the one bit probability \(3/4\) and the zero bit probability \(1/4\). On words of length \(j\) this multiplies mass by \(Y_j\). Under this law \(\Pr_*(X_j\le0)\le m(1/2)^j\), so \(\tau\) is finite and its marked law is \(e^hF(dt,dh)\). In particular \(0<H\le h_+\), \(f=\mathbb E_* e^{-H}<1\), and \(\alpha>0\).

**[P] Theorem 113.1.** With \(R\) the number of strict new highs after time zero,
\[
 \Pr(R=r,(J,\log W)\in E)=\alpha F^{*r}(E),\qquad r=0,1,\ldots,                 \tag{1}
\]
where the zeroth power is unit mass at the origin. In particular
\[
 \Pr(W=1)=\alpha,\quad \Pr(R=r)=\alpha f^r,\quad
 \mathbb E W^q=\frac{\alpha}{1-\int e^{qh}dF}\quad(q<1),
\quad \mathbb E\log W=\frac{\int h\,dF}{\alpha}.
\]
All \(q\ge1\) give infinite moments. Moreover,
\[
 \lim_{u\to\infty}u\Pr(W>u)=
 C_W=\frac{\displaystyle\int_0^{h_+}e^{-v}\Pr_*(H>v)\,dv}
 {\displaystyle\int_0^{h_+}\Pr_*(H>v)\,dv}
 =\frac{\alpha}{\mathbb E_* H}\ \in(2/3,1).                              \tag{2}
\]

**[P] Proof.** After a finite first crossing the remaining bits are fresh, by partitioning by its time and word. Iteration gives (1), the transform by geometric summation, and the first log moment by summing the expected ladder contributions. The transform series diverges precisely when \(\int e^{qh}dF\ge1\), since at one this integral equals one.

[P] Here is a renewal argument used twice in this paper. For iid real increments with discrete law \(\nu\), positive mean \(\mu\), exponential tails, and support generating a dense additive subgroup of \(\mathbb R\), the renewal measure \(U=\sum_{j\ge0}\nu^{*j}\) has uniformly bounded mass on unit intervals, and \(U(t+dy)\) tends locally weakly to \(dy/\mu\) as \(t\to\infty\). Indeed, condition on first entrance into an interval of length one. From there the probability of a return after \(j\) steps is at most \(e^\epsilon(\int e^{-\epsilon x}\,d\nu)^j\), summable for small positive \(\epsilon\). Take any subsequential local weak limit \(V\) of translates. Such subsequences exist by a diagonal selection on compact intervals using the unit bound (equivalently select the monotone cumulative functions at rational continuity brackets). The identity \(U=\delta_0+U*\nu\) gives \(V=V*\nu\), truncating the tails by the same unit bound.

[P] In our applications \(\nu\) is discrete. For two distinct atoms \(a,b\), the total variation distance between \(\nu^{*n}\) and its translate by \(a-b\) tends to zero. Condition on the positions taking either value and the other summands. The number in the pair tends to infinity in probability, and the conditional binomial law differs from its unit shift in \(\ell^1\) by twice its largest mass, tending to zero by the factorial formula. For any continuous compact test function \(\phi\), the bounded continuous \(V*\phi=(V*\phi)*\nu^{*n}\) is therefore invariant under all atom differences. Its one-step equation gives invariance under an atom as well. Density makes it constant, so \(V\) is translation invariant and equals \(\kappa\,dy\) (first use intervals of rational length). To normalize, take a continuous function \(g\) equal to 0 below \(-1\) and 1 above 1, linear in between. For a step \(Z\) the kernel \(k(x)=g(x)-\mathbb E g(x-Z)\) has exponential tails and integral \(\mathbb EZ\), by integration of translates. Telescoping gives \(U*k(t)=g(t)\) since the partial sums tend to \(+\infty\) by exponential Markov. Hence \(1=\kappa\mu\). This also proves convergence against compact piecewise Riemann-integrable tests and tests Riemann-integrable on compacts with summable unit suprema, by step-function bracketing and the unit bound.

[P] Apply this proof to the tilted ladder heights. Their support includes \(h_+\) and \(\log(9/8)\) (words 1 and 011), whose ratio is irrational by unique factorization. Integer combinations are dense by the pigeonhole principle. For \(t\ge0\), tilting at the first strict crossing of \(t\), summing over its finite words, gives
\[
 e^t\Pr(W>e^t)=\mathbb E_*e^{-O_t}
 =\int_{[0,t]} k_0(t-y)U(dy),\qquad
 k_0(x)=\mathbb E_*[e^{-(H-x)}1_{H>x}],\quad x\ge0,
\]
where \(O_t\) is the overshoot and \(U\) is now the tilted height renewal measure. Indeed crossing occurs on exactly one ladder step. The kernel vanishes past \(h_+\) and is Riemann-integrable as a smooth factor times a monotone tail. The limit is \(\int k_0/\mathbb E_*H\). Integrating inside the expectation gives \(\mathbb E_*(1-e^{-H})=\alpha\), proving (2), with strict bounds by the integral ratio. The same calculation for any bounded continuous overshoot test gives the limiting tilted excess density \(\Pr_*(H>v)/\mathbb E_*H\). This use of nonlattice renewal concerns the generated group, even though a single binary increment lies in a translate of a lattice. \(\square\)

[P] In particular \(\mathbb E(W\wedge K)\sim C_W\log K\). For \(q>1\), \(\mathbb E[(W\wedge K)^q]\sim qC_W K^{q-1}/(q-1)\). Both follow by integrating \(qt^{q-1}\Pr(W>t)\). Also the conditional excess \(W/u\mid W>u\) tends to the Pareto law of index one, by taking tail ratios.

## 2. Time, occupation and records

**[P] Theorem 113.2.** Let \(A_{j,k}\) count fair words ending with \(k\) ones in total and having all nonempty partial sums \(X_i>0\). Set \(A_{0,0}=1\), missing entries zero. Then
\[
 A_{j,k}=1_{3^k>2^j}(A_{j-1,k}+A_{j-1,k-1}),\quad
 \Pr(J=j,W=3^k/2^j)=\alpha\,2^{-j}A_{j,k}.                              \tag{3}
\]
Writing \(N=\#\{i\ge1:X_i>0\}\) and \(\rho=2^{\eta-1}\),
\[
 N\stackrel{\rm law}=J,\qquad
 \Pr(J=j)\asymp j^{-3/2}\rho^j,\qquad
 \Pr(J>j)\asymp j^{-3/2}\rho^j,\qquad
 \mathbb EN=\mathbb EJ=\sum_{j\ge1}\Pr(X_j>0)<\infty .
\]
This is equality of marginal distributions. For example the prefix 011 first becomes positive at date 3, and with positive probability stays below that peak and below the original level after one further halving (require no subsequent climb above the new level). Then \(J=3,N=1\).

**[P] Proof.** The recursion tests the last step. A strict record at \(j\) is positivity of all reversed prefix sums through \(j\). Its independent future stays below with probability \(\alpha\), proving (3). At a fixed horizon \(l\), separate the increments by the sign of the partial sum at their **endpoint**. List the positive group in reverse order, then the negative group in original order. In the original positive subsequence every nonempty initial sum is positive. Indeed each completed positive run, or part up to a positive endpoint, goes from a nonpositive to a positive value. The negative subsequence has the reverse sign property. The rearranged word thus has its unique maximum at the size of the first group. Recover the last increment of the original word from the first end of the list when the remaining sum is positive and from the last end when negative. Iteration proves injectivity, hence bijectivity on finite words. This proves the finite-time identity, which passes to the limit since both statistics stabilize almost surely.

[P] For completeness put \(a_j=2^{-j}\sum_k A_{j,k}\), \(b_j=\Pr(X_j>0)\). The formal identity
\[
 \sum_{j\ge0}a_j z^j=\exp\sum_{j\ge1}\frac{b_j}{j}z^j                       \tag{4}
\]
follows by marking endpoints with the formal monomial \([x]\), multiplied by adding real exponents. The generating series of all paths is \((1-z\mathbb E[X_1]_{\rm formal})^{-1}\), where the expectation means the sum of the two mass-weighted monomials. Splitting at the unique maximum and reversing its prefix factors this series into all-positive and all-negative path series. In their formal logarithms each nonconstant term still has the corresponding strict endpoint sign. Projecting the logarithm of the unrestricted series to positive endpoints and then setting monomials to one gives (4).

[P] The first allowed binomial term at \(k=\lfloor cj\rfloor+1\) is comparable to \(j^{-1/2}\rho^j\) by the factorial estimate, and later ratios are bounded by \((1-c)/c<1\). Thus \(b_j/j\asymp j^{-3/2}\rho^j\). With the exponential removed, the sequence \(d_j=j^{-3/2}\) for \(j\ge1\), \(d_0=0\), satisfies \(d*d\le C d\) by splitting at half. Expanding the exponential in (4) and using its factorial divisors gives the upper bound, the linear term the lower. A geometric tail sum and the first omitted term give the tail bounds. The mean follows from counting visits. In particular the occupation and peak-time probability generating function is \(\exp\sum_{j\ge1}b_j(z^j-1)/j\). This derivation uses the first-descent scale of Dossier #21 §1 only for comparison. \(\square\)

## 3. Exact real constants

[P] Let \(D_{j,k}\) be the analogous counts staying strictly negative, initialized at \((0,0)\), with the opposite inequality in (3). The multiplicity of a first ascent at \(j,k\) is \(L_{j,k}=1_{3^k>2^j}D_{j-1,k-1}\). There is at most one such \(k\) at each date, since a new crossing adds one one-bit. With \(\ell=k\log3-j\log2\), sum the following over these crossings up to date 1200,
\[
 L_{j,k}\big(2^{-j},\ 3^{-k},\ 2^{-j}\ell,\ 3^k4^{-j}\ell\big).
\]
The limits are \(f,g=\int e^{-h}dF,h_1=\int h\,dF,h_*=\int he^h dF\). For the first three the omitted mass is bounded by \(r^{1201}/(1-r)\) with \(r=967/1000>m(1/2)\), since \(h_+<1\). For the last it is bounded by \(\Pr_*(\tau>1200)\le r^{1200}\). The same first bound works for the omitted occupation mean. The count of words with total strictly above the line at \(j\) is twice the previous count plus the old boundary binomial coefficient, less the new boundary coefficient if the floor advanced. This is Pascal's recursion.

[C] **Outward enclosures.** Divide both integer endpoints by \(10^{14}\). The enclosure certificate also records the remainders rounded up at scale \(10^{48}\). [P][R] The clipped component coefficient of Dossier #21 (13a) is \(p\) times the row \(\mathbb E W^{-1}\).

[C] (Stage 2) The referee recomputed all thirteen enclosed constants (including \(c,\beta_c,\eta,R_*\) of §7) by the independent identities \(\alpha=\exp(-\sum_n b_n/n)\), \(1-g=\exp(-\sum_n n^{-1}\mathbb E[e^{-X_n};X_n>0])\), \(\mathbb E\log W=\sum_n n^{-1}\mathbb E X_n^+\), \(\mathbb E_*H=\mathbb E_*X_1\exp(\sum_n n^{-1}\Pr_*(X_n\le0))\) and \(\mathbb EN=\sum_n b_n\) (Sparre Andersen, Baxter–Spitzer, Wald), with 70-digit arithmetic and rigorous tail \(<3\cdot10^{-18}\). Every value lies strictly inside its interval, at distance at least \(4\cdot10^{-16}\) from both endpoints.

| Quantity | Lower numerator | Upper numerator |
|---|---:|---:|
| \(\alpha\) | 28631539653000 | 28631539653001 |
| \(g\) | 51716054319840 | 51716054319841 |
| \(h_1\) | 23556137919007 | 23556137919008 |
| \(h_*\) | 34419627985625 | 34419627985626 |
| \(C_W\) | 83183756852216 | 83183756852217 |
| \(\mathbb E W^{-1}\) | 59298260011018 | 59298260011019 |
| \(\mathbb E\log W\) | 82273388733180 | 82273388733181 |
| \(\mathbb ER\) | 249265185218642 | 249265185218643 |
| \(\mathbb EN=\mathbb EJ\) | 726068940656461 | 726068940656462 |

[C] The first sixteen numerators for \(\Pr(J=j)/\alpha\), over \(2^j\), are
`1 1 2 3 4 8 13 19 38 64 128 226 367 734 1295 2114`. Direct enumeration checks the entire occupation versus peak-time histogram at each of these horizons. The first ascent numerators at dates \(1,3,6,9,11,14\) are \(1,1,2,7,30,113\), respectively, and zero at the other dates through 16.

[P] The enclosure certificate uses outward integer divisions at scale \(10^{48}\), taking all endpoint products or quotients. For \(1\le a/b\le3\) use \(v=(a-b)/(a+b)\), \(2\sum_{i=1,3,\dots,169}v^i/i\) and remainder between zero and \(4v^{171}\), by the geometric series integrated to \(v\le1/2\). For the exponential of an argument of magnitude below one it uses degree 75 and error \(3/76!<10^{-48}\). These are enclosure operations throughout.

## 4. A transfer theorem for the last visit above the start

[P] Let \(a=3,\ d=1,-1,5\). Allow changes at \(O(\log(2X))\) odd sources up to \(X\) to arbitrary positive integer outputs. Keep halving unchanged. Fix a finite positive cycle with odd representative \(r_0\), and let \(B\) be its basin. Define \(M(n)=\sup_{t\ge0}T^t n\), \(J_n\) its first attainment on a bounded orbit, \(N_n=\#\{t\ge1:T^tn>n\}\) and \(R_n\) the number of strict new records after time zero. For \(n\) below the cycle maximum the occupation can be infinite, including \(n=1\) for the ordinary plus shortcut. This affects only finitely many members of a fixed basin.

**[P][R] Theorem 113.3.** The density \(p=\lim_X |B\cap[1,X]|/X\) exists. On the unedited rules it is positive. For arbitrary fixed edits satisfying the budget, the assertion about conditional probabilities requires \(p>0\). For bounded continuous tests, as finite measures,
\[
 \frac1X\sum_{\substack{n\le X\\n\in B}}
 \delta_{(n/X,M(n)/n,J_n,N_n,R_n)}
 \ \Longrightarrow\ p\,\mathcal L(U,W,J,N,R),                            \tag{5}
\]
where \(U\) is independent uniform on \((0,1)\). The integer statistics may be tested by arbitrary bounded functions jointly with continuous tests of the real coordinates, using an isolated cemetery value for infinity. Also \(M(n)=n\) has mass \(p\alpha\). In particular the clipped mass with \(M(n)\le X\) is \(p\mathbb E(1/W)\) by conditioning on \(W\). The theorem concerns a fixed basin or a finite disjoint union by addition.

### 4.1. Input and digit removal

[R] The analytic input is (Tao), [§7.1, PDF pp. 34–35](https://arxiv.org/pdf/1909.03562#page=35): (7.7)–(7.10), with the exponent \(-l+1\) in (7.8), Lemma 7.2, and Proposition 7.3, titled “Renewal process encounters many white points” (M2). For independent gaps \(\Pr(G_i=l)=2^{-l},\,l\ge1\), put \(s_j=\sum_{i\le j}G_i\). For sufficiently small fixed \(\epsilon>0\), \(3\nmid\xi\), the expectation of \(\exp(-\epsilon^3 L)\) is \(O_A(m^{-A})\) for every \(A\), where \(L\) counts \(j\le\lfloor m/2\rfloor\) with
\[
 G_{2j-1}+G_{2j}=3,\qquad
 \left\|\xi 3^{2j-2}2^{1-s_{2j}}/3^m\right\|_{\mathbb R/\mathbb Z}>\epsilon .
\]
Dyadic fractions inside residues or characters always use modular inverses. This input does not assert anything directly about the integer peak.

[P] We give the transfer details because first-exit control alone would allow an early peak followed by a late second excursion. The starting point is the marked method of Dossier #21 §§3–4 and Dossier #7 §2. Define
\[
 F_j=d\sum_{i=1}^j3^{i-1}2^{-s_i}.
\]
Conditional on consecutive pair sums and any last singleton, a pair summing to 3 has two equiprobable orders. Their phase difference for a primitive character of \(F_m\bmod3^m\) is the displayed phase with \(\xi d\) in place of \(\xi\), up to sign. The modulus of the averaged factor is at most \(e^{-\epsilon^3}\) at each counted pair by the cosine bound. Thus primitive Fourier coefficients, even marked by any bounded function of \(s_m\) of modulus at most one, are \(O_A(m^{-A})\).

[P] More generally let \(l\) be fixed and replace the last \(l\) gaps by prescribed positive values. Then the joint law of \((s_m,F_m\bmod3^m)\) changes in \(\ell^1\) by \(O_{A,l}(m^{-A})\) when the most significant ternary digit is replaced by an independent uniform digit. Constants may depend on the prescribed values. To prove this, stop the initial random segment at the first \(j\) with \(s_j\ge\lambda m-C\log_2 m\). Except with probability \(O_A(m^{-A-2})\), \(j\le0.85m\), overshoot is at most \(C_1\log_2 m\) and \(|F_j|\le m^{C_2}\) in the real absolute value. The gap generating function \(e^t/(2-e^t)\) near zero gives the first bound by exponential Markov and the geometric tail gives the second. For the third, choose \(0<\gamma<1\) so \(\mathbb E(3/2^G)^\gamma<1\) by \(\lambda<2\). Subadditivity bounds the expected \(\gamma\)-power of the entire absolute sum by a convergent geometric series. Choose \(C>C_1+C_2+3\).

[P] In a group of retained prefixes with fixed \(j,s_j=s\), the integers \(2^sF_j\) have magnitude below \(3^m/2\) and are distinct. Divide by \(d\). For \(j>1\) subtract the last term \(3^{j-1}\). The remainder has valuation \(G_j\) because its term \(3^{j-2}2^{G_j}\) has uniquely smallest binary exponent. Divide by \(2^{G_j}\) to recover the corresponding shorter integer, and iterate. The fixed total then determines \(G_1\). Thus prefix mass \(\pi\) at one residue modulo \(3^m\) is at most \(2^{-s}\le m^C3^{-m}\). For each remaining total up to \(4m\), convolve with the suffix law scaled by \(3^j2^{-s}\). Its primitive coefficients are \(O_D(m^{-D})\) by the pair argument at depth \(m-j\). To see the bound with fixed final gaps, condition the ordinary length-\((m-j)\) experiment on those gaps, lose at most \(l+1\) usable pairs and divide by the fixed event probability. The total is still a permitted mark. Larger totals have exponentially small probability. Randomizing the top digit deletes exactly the primitive frequencies. The \(\ell^1\) discrepancy per group is at most
\[
 O_D(m^{-D})(3^m\sum_x\pi(x)^2)^{1/2}
 \le O_D(m^{C/2-D})
\]
by finite Parseval and Cauchy–Schwarz. Sum over polynomially many groups. This proves the assertion including the fixed-gap variant, which avoids any separate progression theorem.

### 4.2. A scalar renewal calculation

[P] Let \(V(h)=2^{-h}\sum_{x\le2^h,\ x\ {\rm odd}}v(x)\), first with \(v=1_B\), and set \(K V(h)=\sum_{g\ge1}2^{-g}V(h+\lambda-g)\). For any integer \(1\le b\le h/10\) (we fix \(b=\lfloor h/20\rfloor\) for \(V(h)\) itself; E4) run \(b\) odd returns, in reverse order of gaps when evaluating the endpoint. Up to an error exponentially small in large \(h\),
\[
 V(h)=\sum_{s\le 3b,\ u\bmod3^b}\Pr(s_b=s,F_b=u\bmod3^b)
 \frac{3^b}{Y_s}\sum_{\substack{0<y\le Y_s,\ y\ {\rm odd}\\y\equiv u\bmod3^b}}v(y),
 \qquad Y_s=2^{h+\lambda b-s}.                                         \tag{6}
\]
Indeed each return from an odd \(x\) goes to \((3x+d)/2^g\) with odd output. At fixed total \(s\) the resulting \(y=3^b2^{-s}x+F_b\) is odd in the indicated residue, and conversely successive inverse divisions by 3 recover an odd input with precisely these gaps. The exact endpoint interval is translated by \(F_b=O_d((3/2)^b)\), changing \(O_d(1)\) lattice points per word of stride \(2\cdot3^b\). There are at most \(2^{3b}\) words. The factor \(2^{-s}3^b/Y_s\) is \(2^{-h}\). Before the first edit the states are \(O_d(2^{h+3b})\), so the number of exceptional starts up to that time is \(O_d((1+h)^2 2^{3b})\) by at most two preimages per step. Finally, for each fixed shortcut word of length \(t\) exactly one residue modulo \(2^t\) realizes it. Lifting by \(2^t\) changes the endpoint by an odd multiplier, giving the induction. Conditional on the initial odd bit the following \(3b\) bits are therefore fair up to \(O(2^{3b-h})\) total variation, so the discarded totals cost exponentially little by the gap generating function. Basin membership propagates along the actual path.

[P] Each normalized inner sum in (6) is bounded by 2. Replace the top digit by uniform noise. Averaging over the three lifts replaces \(3^b\) by \(3^{b-1}\). The remaining residue is \(F_{b-1}\bmod3^{b-1}\), independent of the last reversed (first forward) gap. This is precisely the expansion of \(KV(h)\) to \(b-1\) returns, which is legitimate because (6) holds for every \(b\le h'/10\) at height \(h'=h+\lambda-g\ge h-b/2\), and \(b-1\le h'/10\) (E4). For the comparison discard the peeled gap \(>b/2\) at exponential cost, leaving a total cutoff at least \(5b/2\) for the other gaps and the same endpoint bound. Thus
\[
 V(h)-KV(h)=O_A((1+h)^{-A})\qquad(h\ge0).
\]
Writing \(A(h)=2^{-h}\sum_{x\le2^h}v(x)=\sum_{i\ge0}2^{-i}V(h-i)\) by initial halvings gives the same estimate for \(Q=A-KA\). Both residuals vanish for \(h<1-\lambda\) and are Riemann-integrable on compact intervals. Iterating the equation gives \(A(h)=U*Q(h)\) with steps \(G-\lambda\). The remainder tends to zero by positive drift and boundedness, since \(A=0\) below zero. These steps generate a dense group, so §1 gives \(p=\int Q/(2-\lambda)\). Also \(V(h)=A(h)-A(h-1)/2\to p/2\).

[P] Imposing any fixed initial list of \(l\) forward gaps on odd inputs fixes the last \(l\) reversed gaps. Apply (6) with this restriction and randomize the top \(l\) digits successively by §4.1, retaining the total. After each removal the shorter law has one fewer prescribed gap, and deleted gaps simply add their total to the clock. The result for prescribed total \(s_0\) is \(2^{-s_0}V(h+l\lambda-s_0)+o(1)\). Initial halvings contribute their usual powers of \(1/2\). This proves fair fixed-prefix probabilities multiplied by \(p\), since any fixed bit pattern is obtained by restricting the initial halving length and a finite number of gaps, truncating long gaps at arbitrarily small cost by the unrestricted parity law. Subtraction of intervals also gives independence from scaled location.

### 4.3. Positivity for unedited targets

[R] The applicable project result is (D7), Theorem B, §4.2, which carries an external-review flag (E1). Its criterion uses “a positive odd ancestor” of the reset valuation, here zero. An odd cycle representative is a 3-unit since the preceding odd return has unit offset modulo 3. We include the constant-offset proof to expose the dependence on §4.1.

[P] Write \(W_j'=3^j2^{-s_j}\) and \(D_j(y)=3^j\Pr(F_j\equiv y\bmod3^j)\), with \(D_0=1\). With normalized residue averages denoted by brackets, \(\langle D_j\rangle=1\) and \(\langle|D_j-D_{j-1}|\rangle\ll_A j^{-A}\) by digit removal. The reverse operator
\[
 LG(y)=\sum_{g\ge1}3\,2^{-g}1_{3\mid2^gy-d}\,G((2^gy-d)/3)
\]
sends \(D_j\) to \(D_{j+1}\), raises the precision by one digit and preserves means by change of variable. In particular a fixed reverse word of length \(j\) contributes \(W_j'G(x)\) on its integral class, with \(x=(y-F_j)/W_j'\), and mean \(2^{-s_j}\langle G\rangle\).

[P] Call a reverse word good if \(|s_i-2i|\le i^{2/3}\) for \(j_0\le i\le j\). Its probability is at least \(3/4\) uniformly in \(j\) for large fixed \(j_0\). Indeed the centered log generating function is \(O(t^2)\) near zero and \(t=\pm c_0 i^{-1/3}\) with small \(c_0\) gives summable \(2e^{-c_1 i^{1/3}}\) tails. Then every prefix has \(|F_i|\le C\) for a fixed \(C\) by summing \(3^{i-1}2^{-2i+i^{2/3}}\) beyond \(j_0\). For fixed terminal \(y\), nonnegative \(G\) of precision \(q\le j/5\), good integral words satisfy
\[
 \sum W_j'G(x)\ll_C (1+j)^{2/3}\langle G\rangle.                        \tag{7}
\]
For each total their integral sources are distinct by the valuation argument and lie in an interval of length \(2C/W_j'\). Summing by periods proves (7) since \(3^q W_j'\le2^{(1.2\lambda-2)j+j^{2/3}}\) is bounded.

[P] Define \(m_j=\lfloor j/20\rfloor\) and \(Z_j(y)\) by the left side of (7) with \(G=D_{m_j}\). Its mean is at least \(3/4\). Uniformly in \(y\), \(|Z_{j+1}-Z_j|\ll_A j^{-A}\). Indeed before rejecting new bad words one replaces \(D_{m_j}\) by \(D_{1+m_{j+1}}\), covered by (7) and digit removal. For rejections cut at \(i=\lfloor0.9j\rfloor\). A good prefix there requires the remaining total to deviate from its mean by at least \((j+1)^{2/3}-i^{2/3}\) to fail at the last date. Dropping intermediate tests leaves a nonnegative reverse sum of precision \(j+1-i+m_{j+1}\le i/5\) for large \(j\), mean exponentially small in \(j^{1/3}\) by the same exponential estimate. Use (7) again. Hence there is a residue \(c_0'\bmod 3^q\) and \(j_1\) with \(Z_j(y)\ge1/2\) there for every \(j\ge j_1\), by choosing the summable error tail below \(1/4\) and taking a point at least the mean at \(j_1\).

[P] For any positive odd 3-unit target \(u\), select an odd \(y=(2^g u-d)/3>2C+10+|d|\) in this class. Indeed \(3c_0'+d\) is a unit and 2 generates the units modulo \(3^{q+1}\), since \(v_3(4^{3^i}-1)=i+1\) by cubing and 2 has order two modulo 3. The exponent \(g\) can be arbitrarily large. Avoid the at most one cyclic odd predecessor of \(u\). Every integral good reverse path from \(y\) stays positive.

[P] For large \(X\) put \(H'=\log_2(X/y),\ j=\lfloor0.95 H'/(2-\lambda)\rfloor,\ l=\lceil j/10\rceil,\ m=m_j\). Extend the good \(j\)-words up to \(l\) more steps, stopping at first \(i>j\) with \(s_i-\lambda i\ge H'\). Before extension all are short of the threshold for large \(X\), and even at the end added translations are \(O(W_j'(3/2)^l)=o(1)\). Retain \(D_{m+l-(i-j)}\) at a stopped leaf. Replacing \(D_m\) at depth \(j\) by \(D_{m+l}\) costs \(o(1)\) by (7). Unfold \(L\) until stopping. Noncrossing costs \(o(1)\) by (7) at \(j\) with the restricted suffix sum, whose mean is exponentially small since \(1.1\cdot0.95>1\). Thus stopped mass is at least \(1/3\).

[P] Reduce the final gap by twos as long as it stays positive and crossing persists. Integrality is preserved by \(4\equiv1\bmod3\), and positivity follows from the translation bound, still valid after shortening. If \(s\) reductions give source \(z\), the original source was \(\Psi_s(z)=4^s z+d(4^s-1)/3\). The reduced overshoot is at most two (if the gap is 1 or 2, the preceding total was below threshold). Hence \(0<z\le C'X\), and original weight \(W_i'\le4^{-s}y/X\). For fixed \(s,z\) there is at most one original path since \(y\) is nonperiodic. Each leaf density is at most \(3^b+\sum_{t=b+1}^{m+l}|D_t-D_{t-1}|\) at its original source, for fixed \(b\). Multiplication by \(4^s\) permutes residues and \(3^{m+l}=o(X)\). Consequently, summing the error terms over every \(z\le C'X\) and \(s\ge0\) costs \(O_y(\sum_{t>b}\langle|D_t-D_{t-1}|\rangle)\), below \(1/6\) for large fixed \(b\). The remaining mass is at most \((4/3)3^b y X^{-1}\#\{z\le C'X:z\leadsto y\}\). This gives positive lower density, proving positivity in (5).

### 4.4. Late visits, including returns after an early excursion

[P] For a level \(D\) larger than the cycle maximum put \(e_D(y)=1_B(y)1_{M(y)>D}\) and let \(A_D\) be the corresponding normalized sum on all starts. Uniformly for \(0\le h\le L=\log_2 D\) we claim
\[
 A_D(h)\le o_{D\to\infty}(1)+C2^{\gamma(h-L)}.                            \tag{8}
\]
Choose \(0<\gamma<1\) with \(\mathbb E2^{\gamma(\lambda-G)}<1\). In (6) the label propagates unless an exit has already occurred. Through \(3b\) unedited shortcuts additions are \(O_d((3/2)^{3b})\), below \(D/2\) for large \(h\). An early excursion requires a multiplier \(>2^{L-h-1}\). Summing \(\gamma\)-moments of fair prefixes costs \(O(2^{\gamma(h-L)})\) since \(m(\gamma)<1\). Conditioning on initial oddness costs at most two, and the parity and first-edit errors are as in (6). The same bound holds in the peeled expression, with starting exponent at most \(h+1\). For \(h\le L-1\) one can sum over initial halvings as before since none can cross the level. Near \(L\) boundedness suffices. Thus \(Q_D=A_D-KA_D\) satisfies
\[
 |Q_D(h)|\le r_D(h)+C2^{\gamma(h-L)},\qquad
 \sum_{j\in\mathbb Z}\sup_{[j,j+1]}r_D\to0 .
\]
Indeed take the positive part after subtracting the exponential, zero above \(L\) by choosing \(C\) large, and zero below \(1-\lambda\). The remaining unit suprema are dominated by \(O((1+j)^{-3})\) for \(j\ge0\). On fixed compacts the residual eventually vanishes because each successful path there has finite peak. Iterate against \(U\) as in §4.2. The unit bound controls the first term and \(\sum_{i\ge0}(\mathbb E2^{\gamma(\lambda-G)})^i\) controls the second. This proves (8).

[P] Fix \(0<\varepsilon<1\), restrict to \(n\ge\varepsilon X\), and take \(D=\varepsilon X\). Discard more than \(I\) initial halvings, costing at most \(2^{-I}\). From the odd part take \(b\) odd returns, with \(b\) fixed as \(X\to\infty\). Except at limiting cost \(O(e^{-c_2 b})\) their total \(s\) lies in \([(2-\delta/2)b,(2+\delta/2)b]\), \(\delta=2-\lambda\). The endpoint test \(e_D(y)\) bounds a visit above \(n\) **after** this prefix, irrespective of earlier exits. Sum that test by the right side of (6) with \(h=\log_2 X-i\) for each halving count \(i\le I\). Here only the endpoint is tested so no propagation estimate is needed. Successively randomize high digits down to \(J_0\le b\), retaining the total. The error is \(O_A(\sum_{j>J_0}j^{-A})\) since convolution with deleted gap totals contracts \(\ell^1\), and the total cutoff may be applied last. Each remaining normalized sum is at most
\[
 3^{J_0}A_D(h+\lambda b-s)
 \le3^{J_0}\big(o_X(1)+C\varepsilon^{-\gamma}2^{-\gamma\delta b/2}\big)
\]
for large fixed \(b\), by dropping the residue and oddness conditions. Take \(X\to\infty\), then \(b\to\infty\), then \(J_0,I\to\infty\) and \(\varepsilon\downarrow0\). This proves
\[
 \lim_{k\to\infty}\limsup_{X\to\infty}
 \frac1X\#\{n\le X:n\in B,\ \exists t>k,\ T^tn>n\}=0.                    \tag{9}
\]

[P] For fixed \(k\), off a zero-density set of edited prefixes, \(T^i n/n=3^{S_i}/2^i+O_{k,d}(1/n)\) for \(i\le k\). All comparisons are stable for large \(n\) because the finite list of multipliers has no ties on each word. Apply §4.2, then (9) and the corresponding walk estimate \(\sum_{j>k}m(1/2)^j\). With no late visit above the start all four statistics have stabilized, including the test of equality at 1. This proves (5). \(\square\)

## 5. Which moments transfer, and how the mantissas rotate

**[P][R] Moment boundary.** Write \(Z_n=M(n)/n\) and \(\langle F\rangle_X=X^{-1}\sum_{n\le X,n\in B} F(n)\). For fixed \(K\ge1\), all real \(q\) satisfy
\[
 \lim_X\langle (Z_n\wedge K)^q\rangle_X=p\,\mathbb E[(W\wedge K)^q].
\]
The same holds for the log. Full moments for \(q\le0\) follow by boundedness. If \(p>0\), full averages for \(q\ge1\) tend to infinity by taking \(K\to\infty\) after the lower limit. For \(0<q<1\) and for log the target value is a lower bound on the lower limit. Weak convergence gives convergence of conditional quantiles at continuity points of the limiting inverse distribution. In fact every positive height \(3^k/2^j>1\) with \(0\le k\le j\) is an atom by (3), by putting all ones first in the positive-prefix word. These heights are dense above 1 by irrational rotation, taking \(j=\lfloor k\lambda\rfloor-m\) for fixed \(m\ge0\). Thus the inverse distribution is continuous on \((0,1)\), since any two distinct heights have positive intervening mass. At an atom \(w>1\) of the ratio, a strict threshold count can also be identified. A fixed word realizing it has correction of sign \(d\), since it contains a one. Thus the limit for \(Z_n>w\) is \(p\Pr(W\ge w)\) for positive \(d\) and \(p\Pr(W>w)\) for negative \(d\), by the same finite-word argument and (9). This convention differs at 1, where time zero has no correction.

[P][R] **One explicit trim.** Put \(k_X=\lfloor(\log_2 X)/10\rfloor\). Remove starts \(n<\sqrt X\), those meeting an edit before \(k_X\), and those with some \(t>k_X\) above \(n\). The removed set within \(B\) has size \(o(X)\) by the first-edit count and (9). On the remainder, \(Z_n\) differs from the prefix maximum of multipliers by \(O_d((3/2)^{k_X}/\sqrt X)=o(1)\). Every \(k_X\)-word occurs among all unedited starts at most \(X2^{-k_X}+1\) times. Thus for any \(0<q<q'<1\) the trimmed \(q'\)-averages are uniformly bounded by a constant times \(1+\mathbb E W^{q'}\). The contribution above height \(K\) to the trimmed \(q\)-moment is \(O(K^{q-q'})\), and log is dominated there by any positive power times a vanishing factor. Hence these trimmed averages converge to \(p\mathbb E W^q\) and \(p\mathbb E\log W\).

[P][H] **Exact gap.** The full limits hold if and only if the removed contributions for the corresponding test are \(o(1)\) after division by \(X\). Equivalently the upper limiting tail integrals of that nonnegative test must vanish as the cutoff tends to infinity, by subtracting bounded truncations. Convergence at \(q>0\) would force \(Z_n^q=o(n)\) on \(B\) by differencing successive partial sums. Thus a single \(M(n)\ge X^{10}\) with \(n\le X\) contributes at least \(X^{9q-1}\), decisive on a subsequence for \(q>1/9\). A log limit would force \(\log Z_n=o(n)\), a different constraint. A polynomial ceiling alone does not control the number of moderately large terms by weak convergence alone. For example adding a vanishing fraction \(X^{-q}\) of values \(X\) to samples changes the \(q\)-moment by order one for \(0<q<1\). A fraction \(1/\log X\) at \(X\) does the same for logs. These are measure examples, not claimed Collatz orbits. Averages over **all** starts would also have to account for misses, with an unbounded orbit giving an infinite log peak.

[P][R] **A sufficient condition for log moments.** Suppose on the selected basin
\[
 \log(2M(n))\le C(1+\log n)^b
\]
for some fixed \(C,b>0\). Then the untrimmed log average does converge to \(p\mathbb E\log W\). In fact the error \(o(1)\) in (8) becomes \(O_A((1+L)^{-A})\) for every \(A\). For large \(L\), \(Q_D(h)\) vanishes up to \(h=c_b L^{1/b}-2\) with small enough \(c_b>0\), since all arguments of \(K\) are at most \(h+1\). Beyond that cutoff sum the residual bound \(O_J((1+h)^{-J})\) with arbitrarily large \(J\). Now split \(n\le X\) into \(Y/2<n\le Y\), \(Y=X2^{-i}\ge1\). For \(t\ge2\), \(\log Z_n>t\) requires \(M(n)>D=e^tY/2\). Applying (8) at \(h=\log_2 Y\), multiplying by \(Y/X\) and summing gives
\[
 X^{-1}\#\{n\le X:n\in B,\ \log Z_n>t\}
 \ll_A (1+t)^{-A}+e^{-\gamma t}.
\]
This is integrable for \(A>1\), proving the assertion by tail integration. The same argument works for every fixed positive power of \(\log Z_n\). [H] This growth hypothesis is not established for the unedited map here.

[P][R] **A sharp warning inside the transfer class.** At odd \(n_j=2^j+1,\ j\ge2\), replace only the outgoing shortcut by \(2^{n_j^2}\). This uses logarithmically many edits with unrestricted output, outside the bounded-offset control. Every changed path reaching such an input then halves to 1. The new basin contains the old one and has positive mass. It still satisfies (5). Yet at \(X=n_j\) one term alone contributes at least \((n_j^2\log2-\log n_j)/n_j\) to the log average, unbounded, and the power moments fail for every \(q>0\) as well. This example isolates the defect for the larger theorem class. It says nothing adverse about the truth of the full limits for the unedited rule.


**[P][R] Mantissas.** For \(3x+1\) every strict global peak comes from an odd \(x\) and is even, since another odd step would increase it. Hence \(x\equiv1\bmod4\) and \(M\equiv2\bmod6\). For \(3x-1\) an odd peak above the start would exceed 1 and increase, and for \(3x+5\) every odd value increases. Their strict peaks are \(4\bmod6\) by reduction modulo 3 and evenness. Sparse edited arrows need not obey this rule.

[P][R] Conditional on \(B\) and a strict peak, \(p>0\), let \(\nu=\mathcal L(\{\log_2 W\}\mid W>1)\). Along \(\{\log_2 X\}\to\xi\) on the circle, (5) gives the rotation by \(\xi\) of
\[
 \nu * \big((\log 2)2^t\,dt\big),\qquad 0\le t<1 .                       \tag{10}
\]
Indeed \(\{\log_2 U\}\) has that density by summing over negative binary decades. Its \(m\)-th coefficient with negative Fourier sign is \(\log 2/(\log2-2\pi i m)\), never zero. The purely atomic measure \(\nu\) cannot have all nonconstant coefficients zero, by trigonometric approximation. Hence (10) is nonuniform and distinct subsequential laws exist since every phase is attained in the limit by \(\lfloor 2^{j+\xi}\rfloor\). The obstruction is present already for the independent continuous location and the walk. Under weights \(1/n\) normalized on these strict successful starts the law is uniform. Indeed for each harmonic, the natural partial sum divided by \(X\) is a constant times \(e^{-2\pi i m\log_2 X}+o(1)\) by (10) and compactness. Partial summation averages this against \(dX/X\), killing all \(m\ne0\) after division by \(\log X\). The zeroth mass is \(p(1-\alpha)>0\).

[C] (Stage 2) Numerically \(|\hat\nu(1)|=0.1151\), \(|\hat\nu(2)|=0.2300\), \(|\hat\nu(3)|=0.1676\) (atoms through peak time 900, captured mass \(1-5\cdot10^{-15}\)). For \(X=10^7\) the predicted rotated bin law is at \(\ell^1\) distance 0.0052 from the \(3x+1\) census row of §6, against 0.0170 for Benford.

## 6. Orbit census

[P] Besides the constant rules, for each \(u=27,1009\) define \(y_0=u\) and \(y_{i+1}=(3y_i+d_i)/2\), with \(d_i=7\) for \(y_i\equiv1\bmod4\), and 1 otherwise. This is always odd and greater than \(3y_i/2\). Put these offsets on the ray and 1 elsewhere. There are \(O(\log X)\) edited sources up to \(X\). The cycle \(1,2\) remains. A ray hit certifies escape for all time. Every such start has infinite supremum, occupation and record count, and no peak mantissa. A start avoiding the ray follows its original trajectory.

[C] Each row below groups starts through \(10^7\) by the designated odd representative of their terminal cycle. It is the least odd point of its cycle, except that the period-27 cycle of \(3x+5\) with least odd point 347 is labelled 667 (M3). `ray` denotes an escaping group, for which the trailing statistics are inapplicable. The columns after the label are total, number of infinite occupations, sum of **finite** occupations, sum of record counts, sum of first peak times, and count of peaks at time zero.

```text
rule       rep      total   Ninf      sumN      sumR      sumJ      J0
+1           1   10000000      1  71675131  24801328  70680127 2871602
-1           1    3273791      0  23397553   8072616  22674440  946253
-1           5    3244985      3  24334417   8249584  24966829  919838
-1          17    3481224     41  25019777   8638893  24639984 1001744
+5           1    1403521      2  10200287   3492353  10124094  402865
+5           5    2000000      1  14173460   4937225  13932160  574810
+5          19    4976195     38  36637833  12514442  37293410 1415855
+5          23     924691      5   6777928   2319439   7056369  265901
+5         187     326513    170   2280980    800412   2152270   94621
+5         667     369080    208   2605407    897552   2531952  107237
edit27       1    3695142      1  26361067   9153314  25767560 1066013
edit27     ray    6304858
edit1009     1    9868503      1  70746688  24474424  69794348 2834053
edit1009   ray     131497
```

[C] Strict finite-peak exceedances \(M>2^i n\) for \(i=0,\ldots,9\), aggregated over bounded starts. Add the corresponding ray count to every entry to count infinite suprema as exceedances.

```text
+1        7128398 4261214 2023878 1035488 525742 257890 128053 64055 31220 15569
-1        7132165 4271517 2041319 1048686 539689 267765 133945 66483 32613 15763
+5        7138711 4282481 2046137 1048798 537128 262183 127766 61661 30323 15690
edit27    2629129 1569891  745067  383944 196885  98286  49608 25223 12163  5885
edit1009  7034450 4204779 1997067 1021621 518485 254284 126409 63284 30853 15394
```

[C] Finite strict peaks by significand \(M/2^{\lfloor\log_2 M\rfloor}\) in half-open bins \([1+i/8,1+(i+1)/8)\), \(i=0,\ldots,7\). In mantissa coordinates the endpoints are \(\log_2(1+i/8)\). Uniform mantissas would **not** give equal bin sizes.

```text
+1        1172018 1092863  998410 895252 830679 787282 706661 645233
-1        1157838 1091988 1019731 893237 831100 795597 692998 649676
+5        1176839 1085073 1006387 900072 820697 787774 725831 636038
edit27     434821  407485  367221 323643 314676 295428 251786 234069
edit1009  1155791 1078221  985965 884859 819912 776016 697812 635874
```

[P][C] The implementation follows until a representative or ray is reached, then includes a complete turn from any representative. If the cycle maximum exceeds the start the occupation is infinite, otherwise no cycle terms contribute. A full turn suffices for the peak and records, even if part of that cycle was already seen. Assertions bound the pre-multiplication value, the bit alignment for significands, and the total number of steps by 4096. The stored ray ends before overflow, and an odd query beyond its coverage would abort. No time cap was used to infer either termination or escape. Separate arbitrary-precision iteration to the first repeated state checks every summary and histogram on starts through 4096 per rule.

# Part II · Continent 114

## 7. The boundary caused by positivity

[P] Take positive odd \(a>1\) and nonzero odd \(d\). In the arithmetic arguments below \(a=3,5\). For a word \(w=(w_0,\ldots,w_{n-1})\) put \(K=\sum w_i\) and
\[
 C_a(w)=\sum_{w_i=1}2^i a^{\sum_{j>i}w_j},\qquad
 T^n x=(a^Kx+d C_a(w))/2^n .
\]
The inverse branches \(2x,(2x-d)/a\) are contractions with disjoint images exhausting \(\mathbb Z_2\). Composing in word order gives one fixed point \(x=d C_a(w)/(2^n-a^K)\) with that itinerary, either by direct substitution in the composed inverse or by successive residues. Thus the \(2^n\) points of \(\mathrm{Fix}_n\) are **marked points**, not \(2^n\) distinct cycles. The zero word yields zero. For every other word all rotations have the same real sign, positive exactly when \(d(2^n-a^K)>0\).

[P] Use \(a=3\) unless specified, and write
\[
 A=2^\beta,\quad B=(2/3)^\beta,\quad P=A+B,\quad p_\beta=B/P,\quad
 E=2^\eta,\quad R_*=E^{-1},\quad \beta_c=\log_3(\lambda-1).
\]
The full fixed-point sum is \(P^n\) by the binomial theorem, and its zeta is \(1/(1-Pz)\). (E3) For a marked point \(x\in\mathrm{Fix}_n\) with itinerary of \(K\) ones give the weight \(A^{n-K}B^K=|(T^n)'|^{-\beta}\), the real derivative of the affine branch composition, \((1/2)^{n-K}(a/2)^K\), raised to \(-\beta\). Define
\[
 Z_n^+(d;\beta)=\sum_{x\in\mathrm{Fix}_n,\ x>0}A^{n-K(x)}B^{K(x)} .
\]
It depends on \(d\) only through its sign, by the positivity criterion above. Include the zero word temporarily in the lower sum and write
\[
 L_n=\sum_{k<cn}\binom nk A^{n-k}B^k,\qquad U_n=P^n-L_n.
\]
The positive sums are \(L_n-A^n\) for any \(d>0\), \(U_n\) for \(d<0\). In particular the zero-word correction multiplies the lower zeta by \(1-Az\). Put \(t=\log((1-c)B/(cA))=(\beta_c-\beta)\log3\) and \(\sigma^2=c(1-c)\). Then \(p_\beta=c\) exactly at \(t=0\). The value of \(P\) is minimized there with \(P=E\), since \((\log P)'=\log 2-p_\beta\log3\) and \(A^{1-c}B^c=1\).

[C] The certified intervals from the enclosure certificate are
\[
\begin{split}
 .63092975357145&<c<.63092975357146,\\
 -.48807713209388&<\beta_c<-.48807713209387,\\
 .94995552718833&<\eta<.94995552718834,\\
 .51764841881051&<R_*<.51764841881052 .
\end{split}
\]

**[P] Theorem 114.1.** For \(\zeta_d^+=\exp(\sum_{n\ge1}Z_n^+(d;\beta)z^n/n)\) the complete Taylor radius and meromorphic continuation within the entropy circle are as follows.

| Sign | Tilt | Radius | In \(\lvert z\rvert<R_*\) |
|---|---|---|---|
| \(d>0\) | \(\beta>\beta_c\) | \(P^{-1}\) | simple pole at \(P^{-1}\) |
| \(d>0\) | \(\beta\le\beta_c\) | \(R_*\) | holomorphic |
| \(d<0\) | \(\beta<\beta_c\) | \(P^{-1}\) | simple pole at \(P^{-1}\) |
| \(d<0\) | \(\beta\ge\beta_c\) | \(R_*\) | holomorphic |

[P] In each row the entire circle \(|z|=R_*\) forbids meromorphic continuation through **any** arc. The only possible zero inside is the simple zero \(1/A\) for \(d>0\) when \(A>E\). At criticality the real radial behavior is a finite strictly positive multiple of \((1-Ez)^{-1/2}\) asymptotically. On the strict small-tail side the zeta has finite positive limit at \(R_*\) despite the natural boundary.

### 7.1. Off-critical expansion

[P] When \(t>0\) set \(Q_n=L_n\). When \(t<0\) set \(Q_n=U_n\). Uniformly in the phase \(x=\{nc\}\in(0,1)\), for fixed nonzero \(t\),
\[
 E^{-n} Q_n=\frac{1}{\sqrt{2\pi n}\,\sigma}F_t(x)+O_t(n^{-3/2}),\qquad
 F_t(x)=
 \begin{cases}
 e^{-tx}/(1-e^{-t})& t>0,\\
 e^{t(1-x)}/(1-e^t)&t<0.
 \end{cases}                                                        \tag{11}
\]
Indeed writing \(k=cn+y\), the summand is \(E^n\Pr_c(\mathrm{Bin}(n,c)=k)e^{ty}\), exactly, since \(A^{1-c}B^c=1\). For \(|y|\le C_t\log n\) the central mass is \((\sqrt{2\pi n}\sigma)^{-1}(1+O((1+y^2)/n))\) by expansion of factorials. Outside this window the decaying factor \(e^{ty}\) makes the sum \(O_t(n^{-2})\) with large enough \(C_t\). On the lower side \(y=-x-j\), on the upper \(y=1-x+j\), \(j\ge0\), yielding (11) by geometric summation with the squared error weight. Direct integration gives, for all \(m\in\mathbb Z\),
\[
 \widehat F_t(m)=\int_0^1 F_t(x)e^{-2\pi i m x}dx=\frac{1}{t+2\pi i m}.   \tag{12}
\]

[P] Write \(V(z)=\sum Q_n z^n/n\). Hence, for the small side, the zeta is \(\exp V\) and for the bulk side \((1-Pz)^{-1}\exp(-V)\), in either case including the extra factor \(1-Az\) for \(d>0\). These expressions initially hold at zero and are meromorphic on the stated disk. The series \(V\) converges absolutely even on its boundary. The factor \(1-Az\) cannot cancel the pole since \(B>0\). When the lower side is small \(A<E\), since then \(\beta<\beta_c<0\). This also checks the real boundary value on the small side.

### 7.2. The critical correction

[P] At \(t=0\) the normalized lower sum is an exact binomial probability and
\[
 E^{-n}L_n=\tfrac12+
 \frac{1/2-\{nc\}+(1-2c)/6}{\sigma\sqrt{2\pi n}}+O(n^{-1}).             \tag{13}
\]
For clarity the factorial estimate used here is \(n!=\sqrt{2\pi n}(n/e)^n(1+O(1/n))\). One elementary derivation sets \(u_n=\log(n!)-(n+1/2)\log n+n\). Expanding \(\log(1+1/n)\) gives \(u_{n+1}-u_n=O(n^{-2})\), hence \(u_n=u_\infty+O(1/n)\). For \(I_j=\int_0^{\pi/2}\sin^j x\,dx\), integration by parts gives \(I_j=(j-1)I_{j-2}/j\) and monotonicity squeezes \(I_{2n+1}/I_{2n}\to1\). Substituting \(I_0=\pi/2,I_1=1\) yields \(\binom{2n}n\sim4^n/\sqrt{\pi n}\), hence \(e^{u_\infty}=\sqrt{2\pi}\).

[P] Put \(v=(k-nc)/(\sigma\sqrt n)\), \(h=1/(\sigma\sqrt n)\), \(\phi(v)=e^{-v^2/2}/\sqrt{2\pi}\). Uniformly for \(|v|\le n^{1/16}\) the mass is
\[
 h\phi(v)\left[1+\frac{1-2c}{6\sigma\sqrt n}(v^3-3v)
                  +O((1+|v|^6)/n)\right].
\]
Indeed in the log mass the exponent is \(-nD(c+\sigma v/\sqrt n\Vert c)\), where \(D(u\Vert c)=u\log(u/c)+(1-u)\log((1-u)/(1-c))\). Its second and third derivatives at \(c\) are \(1/\sigma^2,(2c-1)/\sigma^4\). The prefactor \((u(1-u))^{-1/2}\) contributes the linear term and Taylor remainders are bounded on a fixed neighborhood. Outside the window the binomial tail is exponentially small in \(n^{1/8}\) by the centered generating function, as is the Gaussian sum. For the leading term, midpoint integration on cells of width \(h\) ends at \((1/2-\{nc\})h\). Its total error is \(O(h^2)\), by Taylor's formula with integrable absolute second derivative. Integrating the correction up to zero costs \(O(1/n)\) in total error, and \(\int_{-\infty}^0(v^3-3v)\phi(v)\,dv=\phi(0)\). This proves (13). The upper sum has the opposite correction. The critical zeta therefore has the factor \((1-Ez)^{-1/2}\) in the disk, times an exponential continuous up to the circle and the stated zero-word factor. In particular that factor is nonzero at the positive boundary.

### 7.3. From irrational phases to a meromorphic obstruction

[P] It is essential to prove that exponentiation cannot erase the obstruction. For a Riemann-integrable periodic \(F\) as above, and any integer \(m\),
\[
 \lim_{r\uparrow1}\sqrt{1-r}\sum_{n\ge1}
 \frac{r^n}{\sqrt n}\,F(\{nc\})e^{-2\pi i mnc}
 =\sqrt\pi\,\widehat F(m).                                             \tag{14}
\]
Indeed \(c\) is irrational by unique factorization. Geometric summation for exponentials gives the rotation average for trigonometric polynomials. Continuous periodic functions follow by convolution with the nonnegative kernels \(N^{-1}|\sum_{j<N}e^{2\pi i jx}|^2\), of integral one and tending uniformly to zero away from zero. Interval bracketing and step approximation then suffice for Riemann-integrable functions. The centered partial sums are \(o(n)\), so partial summation against decreasing \(r^n/\sqrt n\) gives an error \(o((1-r)^{-1/2})\) by first bounding late sums by \(\epsilon n\). The scalar constant follows from the integral of \(x^{-1/2}e^{-x}\) by Riemann sums at mesh \(-\log r\), bounding the ends by monotonicity. Its value is \(\sqrt\pi\) by squaring the Gaussian integral in polar coordinates.

[P] Test \(z(\zeta_d^+)'/\zeta_d^+\) along \(z=rE^{-1}e^{-2\pi i mc}\) for \(m\ne0\). The explicit rational terms have bounded limit there, even when \(A=E\), and the critical leading half term contributes only a rational logarithmic derivative. By (11)–(14), multiplication by \(\sqrt{1-r}\) gives a finite **nonzero** limit, equal up to sign to \(1/(\sqrt2\,\sigma(t+2\pi i m))\), with \(t=0\) allowed. Indeed the nonzero coefficients of \(1/2-x\) are \(1/(2\pi i m)\), and the \(O(n^{-1})\) error sums to \(O(1+|\log(1-r)|)\). A nonzero meromorphic function has logarithmic derivative either regular or with a simple pole at a point, by factoring out its integral order. Neither behavior permits this radial limit. The forbidden points are dense, proving the claimed boundary and completing the radius proof. \(\square\)

[P] For example at \(\beta=0,d>0\) there is a simple pole at \(1/2\), then the natural boundary at \(R_*\). For \(a=5\) the same proof with \(3\) replaced by \(5\) throughout uses \(c_5=\log_5 2<1/2\) and \(\beta_{c,5}=\log_5(\log_2 5-1)\). In particular the plus rule is on the small side at zero tilt. The proof works for odd \(a>1\) since no power is a positive power of two. When the lower sum is small \(A<E\) also follows directly from \(A\le A(\beta_c)=E(1-c)\), covering \(a=5\).

## 8. What the transfer operator actually sees

**[P] Complex Hölder spaces.** Fix \(\gamma>0\) and use the norm \(\|f\|_\infty+[f]_\gamma\), where the seminorm is the supremum of \(|f(x)-f(y)|/|x-y|_2^\gamma\). For
\[
 \mathcal L f(x)=A f(2x)+B f((2x-d)/a),\qquad A=2^\beta,\ B=(2/a)^\beta,
 \quad P=A+B
\]
the spectrum is \(\{P\}\cup\{|z|\le P2^{-\gamma}\}\). The leading eigenvalue is simple. The spectral radius is \(P\) and the essential radius (modulo compact operators) is **exactly** \(P2^{-\gamma}\).

[P] Proof. The itinerary map to infinite binary strings is an isometry for distance \(2^{-j}\) at first differing bit \(j\) indexed from zero, by the lifting argument. It sends \(T\) to the shift and the branches to prefixing. For \(L=\mathcal L/P\),
\[
 \|Lf\|_\infty\le\|f\|_\infty,\qquad [Lf]_\gamma\le2^{-\gamma}[f]_\gamma .
\]
Averaging against independent bits of probabilities \(A/P,B/P\) defines an invariant functional \(\pi\) (equivalently use consistent averages on cylinders, which approximate continuous functions uniformly). On \(\ker\pi\) the supremum is bounded by the seminorm by subtracting the average. Thus \(L^n\) differs from the rank-one mean projection in norm by at most \(2\cdot2^{-n\gamma}\). A geometric resolvent series gives the upper inclusion and the compact-quotient bound.

[P] For the reverse inclusion write \(Sf=f\circ T\), so \(LS=I\), \(\|S^j\|\le2^{j\gamma}\). The kernel of \(L\) contains arbitrary Hölder tail functions times a nonzero mean-zero function of the first bit. For every \(|z|<2^{-\gamma}\) and such a \(g\), \(f=\sum_{j\ge0}z^jS^jg\) converges, \(Lf=zf\), and \(g=(I-zS)f\). This gives infinite multiplicity. Invertibility modulo compacts would then give a compact operator equal to the identity on an infinite-dimensional unit ball, impossible by successive unit vectors at distance at least \(1/2\) from the preceding finite span. Closure gives the essential radius and the whole spectrum. The same lower construction works on the closure of locally constant functions with this norm.

[P] Every word contributes its cylinder weight at its unique fixed point. On functions constant on cylinders of length \(l\), \(L^l\) is the mean projection, hence the ordinary matrix trace of \(\mathcal L^n\) there is \(P^n\) for every \(n\ge1\). The reciprocal determinant on each such space is the full zeta \(1/(1-Pz)\). This identity uses finite invariant subspaces, without assigning a nuclear trace on the full Hölder space. Positivity of the real periodic point is a test on the **total** count over the period. The natural boundary of §7 does not arise from an extra Hölder eigenvalue.

### 8.1. A precise Mahler comparison

[P] A scalar convention is essential. The usual functions \(\binom{x}{j}\) on \(\mathbb Z_2\) take 2-adic values, and \(x\mapsto x\) on nonnegative integers is already unbounded for the ordinary absolute value. There is no continuous complex interpolation of this polynomial agreeing there. Also arbitrary real \(2^\beta,(2/a)^\beta\) come with no specified 2-adic realization. We therefore state the Mahler result for **specified** 2-adic weights \(u,v\), for instance the same rational numbers when \(\beta\) is integral. This fixes the meaning of \(M_r\), for which the question does not prescribe a norm.

[P] Over the complete 2-adic scalar field \(\mathbb C_2\), set
\[
 M_r=\left\{\sum_{j\ge0}c_j\binom{x}{j}: |c_j|_2 r^j\to0\right\},
 \quad\|f\|_r=\sup_j |c_j|_2 r^j,\quad 1\le r<\infty.
\]
Use \(\mathcal L_{u,v}\) with weights \(u,v\) in the same two branches. For \(r>1\) it is a norm limit of finite-rank operators with spectrum and radius
\[
 \{0\}\cup\{\lambda_j=u\,2^j+v(2/a)^j:j\ge0\},\qquad
 \max_{j\ge0}|\lambda_j|_2.                                           \tag{15}
\]
Its essential radius modulo the closed ideal of norm limits of finite-rank operators is zero. At \(r=1\) the spectral and essential radii both equal \(w=\max(|u|_2,|v|_2)\).

[P] Proof. Each binomial polynomial has norm at most one pointwise by integrality on the dense nonnegative integers and continuity. Successive differences at zero recover \(c_j\), giving uniqueness and the supremum norm equality at \(r=1\) by the ultrametric triangle inequality. In fact \(M_1\) contains every continuous function. A function periodic modulo \(2^l\) has \((S_1-I)^{2^l}\) of operator norm at most \(1/2\) on that finite space, where \(S_1\) is translation by one. For \(l\ge1\) this follows by the even interior binomial coefficients and coincident end shifts, and for \(l=0\) the difference vanishes. Hence its successive differences tend to zero. Finite binomial inversion gives the desired expansion on nonnegative integers and then by continuity everywhere. Uniform approximation by such functions and completeness of the coefficient space prove the assertion.

[P] For an affine branch \(x\mapsto b+hx\) with \(b\in\mathbb Z_2,\ |h|_2=1/2\), the matrix entry at row \(i\), column \(j\) is
\[
 [T^j]\,(1+T)^b((1+T)^h-1)^i .
\]
This follows by finite differences, using the binomial identity first for integral nonnegative exponents then by continuity coefficientwise. It vanishes for \(i>j\), has diagonal \(h^j\) and absolute value at most \(2^{-\max(0,2i-j)}\), since at least \(2i-j\) factors must use their linear term when this number is positive. After weighting, \(r^{i-j}2^{-\max(0,2i-j)}\) tends to zero uniformly in \(i\le j\) as \(j\to\infty\) for \(r>1\), splitting at \(i=3j/4\). Truncation to finitely many input columns proves the norm assertion. Each diagonal entry is an eigenvalue on a finite invariant polynomial space. For any other nonzero scalar the complementary tail block has smaller norm than its magnitude for sufficiently large truncation. Invert there by geometric series and on the finite block by triangular elimination. Zero belongs to the spectrum by the vanishing normalized columns. This proves (15), including the radius by the same block power bound (finite triangular powers have \(n\)-th root upper limit at most the largest diagonal modulus by expanding with at most the dimension many off-diagonal steps).

[P] For \(r=1\), \(\|\mathcal L_{u,v}\|\le w\). When \(w>0\) divide by a weight of largest modulus. The normalized operator has a norm-one right inverse supported on the corresponding first-bit cylinder, and an infinite-dimensional kernel by prescribing the other branch. As in the Hölder argument every scalar of modulus below one is an infinite-multiplicity eigenvalue. Such an eigenspace prevents inversion modulo norm limits of finite-rank maps, since any finite-rank map has a nonzero kernel vector in it. The value group contains \(2^{\mathbb Q}\) by taking roots, giving both radii. The zero operator case is immediate.

[P] The finite polynomial determinants tend for \(r>1\) to \(\prod_{j\ge0}(1-z\lambda_j)\) since \(\lambda_j\to0\) 2-adically. Only the constant factor \(1-z(u+v)\) is the inverse full word zeta. For example \(u=v=1\) gives the extra diagonal entry \(2+2/a\ne0\). Integer-wise equality of symbolic weights does not equate all these determinants. For either scalar convention multiplication of the state by an odd unit intertwines the corresponding offset maps, preserving parity. For the analytic Mahler norm substitution by an odd unit and its inverse are bounded by the same coefficient formula with integral entries and \(i\le j\).

## 9. Pressure of the reduced denominator

[P] For positive fixed points of the specified rule define
\[
 D_n(s)=\sum_{T^nx=x,\ x>0} b(x)^{-s},\quad
 b(x)=\frac{\Delta}{\gcd(\Delta,|d|C_a(w))},\quad \Delta=|2^n-a^K|,
 \qquad \Phi(s)=\limsup_n\frac{\log_2 D_n(s)}n .
\]
Use \(\log 0=-\infty\). The factor \(d\) is indispensable here. The denominator is prime to \(2a\) for \(a=3,5\), constant around the cycle by the recurrence (a rational with odd denominator has parity equal to the numerator parity). In particular if \(\mathcal O\) ranges over primitive positive cycles of length \(l\), then
\[
 \zeta_{\mathrm{den}}(z,s)=\exp\sum_{n\ge1}D_n(s)z^n/n
   =\prod_{\mathcal O}(1-z^{l(\mathcal O)})^{-b(\mathcal O)^{-s}}.         \tag{16}
\]
This follows by grouping marked points and expanding each logarithm. Repetition does **not** raise the same denominator weight to the repetition number. The expression is understood as a germ at zero. For fixed \(n\), \(D_n(+\infty)\) counts positive integral fixed points, each primitive cycle contributing its length if that length divides \(n\). Coefficientwise convergence of the exponential follows from finite polynomial dependence at each degree. The convergence of the series and exponentials is also uniform on compact subsets of \(|z|<1/2\) for \(s\ge0\) as \(s\to\infty\), by domination by \(2^n\).

**[P][R] Theorem 114.2.** The pressures for \(s\ge0\) are
\[
 \boxed{\Phi_{3,1}(s)=\Phi_{3,5}(s)=(1-s)_+,\qquad
        \Phi_{3,-1}(s)=(\eta-s)_+.}                                    \tag{17}
\]
[P][R] With \(\eta_5=H_2(\log_5 2)\),
\[
 (\eta_5-s)_+\le\Phi_{5,1}(s)\le\eta_5(1-s)_+.                          \tag{18}
\]
The radius of both the defining logarithm and the Taylor series of (16) is \(2^{-\Phi(s)}\). Indeed the logarithm has that radius by the root test. Exponentiation is analytic on the disk, and the coefficients of the exponential dominate those of the logarithm by nonnegativity. Equivalently the open half-plane of absolute convergence on writing \(z=2^{-w}\) is \(\Re w>\Phi(s)\), with no claim here about every point of its boundary.

### 9.1. Counting at one denominator

[R] We use Matveev's real logarithms estimate as stated in Alahmadi, Altassan, Luca and Shoaib, [Theorem 2.1, p. 31](https://hrcak.srce.hr/file/377107#page=3). Checked against (2.2), “positive real algebraic numbers” and the lower bound with factor \(1+\log B\). For two positive rationals \(\gamma_1=a,\gamma_2=2\), degree one, nonzero exponents \(K,-n\), \(1\le K\le n\), take \(B=n,\ A_1=\log a,\ A_2=\log2\), satisfying all height and \(0.16\) requirements. The product is not one by oddness. The estimate gives
\[
 |a^K2^{-n}-1|>\exp[-1.4\cdot30^5\,2^{4.5}(1+\log n)\log a\log2].
\]
[P][R] In particular \(|K\log a-n\log2|\gg_a (1+n)^{-C_a'}\) for a constant \(C_a'\), by the mean value theorem when the log is small.

[P] The number of possible denominators at a fixed \(n\) is \(2^{o(n)}\). For each \(K\) they divide an integer below \(2^{O(n)}\). Given \(\epsilon>0\) and a prime factor power \(p^j\), \(j+1\le2^j\le p^{\epsilon j}\) for \(p\ge2^{1/\epsilon}\). For the finitely many smaller primes use \(j+1\le C_{p,\epsilon}p^{\epsilon j}\). Multiplication and summing over \(K\) proves the claim. Losing a polynomial in \(n\) below never affects the pressure.

[P][R] For fixed \(b\), take a least real point \(y=m/b\) on each cycle represented. If \(y\ge2|d|\), multiplying the step ratios around the period gives
\[
 |n\log2-K\log a|
 \le\sum_{\text{odd inputs }x}|\log(1+d/(ax))|
 \le 2n|d|/(a y).
\]
Thus \(y\le P_0(n)\) for a fixed polynomial by the separation bound, also when \(y<2|d|\). There are at most \(bP_0(n)\) choices of \(m\), each giving at most \(n\) marked points. This count never introduces a second factor \(b\) for choices of the denominator, because the denominator must divide one of the specified integers.

[P][R] For either positive-offset tripling rule \(b\le\Delta<2^n\). Summing \(nP_0(n)b^{1-s}\) gives the first upper bound in (17). For \(a=5,d=1\) the total number of words is \(2^{\eta_5 n+o(n)}\) by the binomial estimate at the lower cutoff \(c_5<1/2\). The upper bound per denominator is now \(2^{o(n)}\min(b,2^{\eta_5 n})\). Maximizing after multiplication by \(b^{-s}\) gives (18) above. These upper bounds use the preceding [R] estimate. An elementary replacement for the least-point estimate in these bounds is given just below for cases where the raw gap has a fixed exponential scale.

[P][R] **Minus sign improvement.** It would be wrong to impose \(b\le2^n\) for \(3x-1\), or to assign entropy 1 to its positive words. For example \(n=5,K=4\) gives denominator \(49>32\) on the five rotations with one zero. The total count has exponent \(\eta\). At the minimum the iterates satisfy
\[
 y\le T^i y\le 3^{S_i}2^{-i}y\qquad(1\le i\le n),
\]
and equality with the right-hand multiplier 1 is impossible. Choose \(l=\lceil\log_2(2bP_0(n))\rceil\), enlarging \(P_0\) to be at least one. If \(l\le n\), the first \(l\) bits determine \(y\bmod 2^l\) and hence \(m\bmod2^l\) at fixed \(b\). They determine \(m\) itself in its permitted range, and have more than \(cl\) ones. There are at most \(2^{\eta l}\) such words, by weighting by \(c^k(1-c)^{l-k}\ge 2^{-\eta l}\) for \(k\ge cl\). If \(l>n\), use the total count directly. Thus the marked count at each \(b\) is at most
\[
 2^{o(n)}\min\{b^\eta,2^{\eta n}\}.
\]
Maximizing after the weight \(b^{-s}\) proves the second upper bound of (17). The sign in the prefix inequality is critical.

### 9.2. Lower bounds, critical gaps and the zero-temperature projection

[P] For the two positive tripling rules the central \(K=\lfloor n/2\rfloor\) binomial slice already contributes \(2^{(1-s)n-o(n)}\). For the minus rule use \(K=\lceil cn\rceil\), for which the count is \(2^{\eta n-o(n)}\) and \(\Delta<3\cdot2^n\). For the quintuple plus rule take \(K=\lfloor c_5 n\rfloor\) with count \(2^{\eta_5 n-o(n)}\) and \(\Delta<2^n\). The lower bound zero for pressure in all cases follows along multiples of an actual integral period. The cycles through 1 for the four rules \(3x+1,3x+5,3x-1,5x+1\) have lengths \(2,3,1,5\), respectively, as direct iteration gives. These prove the matching assertions. \(\square\)

[P][R] Along the diagonal an exceptionally close pair of powers cannot change the exponential order of \(\Delta\), since \(\Delta\ge2^{n-o(n)}\) by §9.1. Away from it, whenever \(|K\log a-n\log2|\ge\kappa>0\), the least-point argument alone gives \(y\le 2|d|+2n|d|/(a\kappa)\) without [R]. For the two positive tripling rules even the entire nearest lower slice has upper exponent \(\eta-s\) if one counts with the **raw** weight \(\Delta^{-s}\). With reduction its upper bound from the minimum and slice size is \(\eta(1-s)_+\), strictly below \(1-s\) for \(s<1\). There is no extra pressure branch above the bulk. For the minus rule the nearest upper slice supplies the lower linear branch. The raw linear branch drops below zero once \(s>\eta\). A small reduced denominator is a joint gcd condition and need not be explained by raw closeness.

[P][R] There is a quantitative typical-denominator consequence. For either sign at 3 and fixed \(\epsilon>0\), among positive words the proportion with \(b\le2^{(1-\epsilon)n}\) is at most \(2^{-\epsilon n+o(n)}\) on the plus side and \(2^{-\eta\epsilon n+o(n)}\) on the minus side, by the single-denominator bounds. Above \(2^{(1+\epsilon)n}\) there are none for the plus sign. For the minus sign this requires \(K>(1+\epsilon)cn\), an exponentially smaller tail by strict decrease of \(H_2\) past \(1/2\), or an empty one. Thus \(\log_2 b/n\to1\) in probability in both ensembles.

[P] The exact relation between \(+1\) and \(+5\) is the state dilation \(x\mapsto5x\). Write \(N_n(b)\) for the positive \(3x+1\) count at denominator \(b\). Then
\[
 D_{n,3,5}(s)-D_{n,3,1}(s)
 =(5^s-1)\sum_{5\mid b}N_n(b)b^{-s}.
\]
Every multiple of 5 is affected at finite \(s>0\). At \(s=+\infty\) only \(N_n(5)\) remains in the difference. At \(n=6\), for instance, six words of denominator 55 move to 11 as well as three of denominator 5 moving to 1. The equality of the two pressures already follows from a factor between 1 and \(5^s\), uniformly in \(n\) for each fixed \(s\).

[P][R] The integer projection itself has pressure zero and radius one, by the polynomial count at \(b=1\) and the known integer cycles. A finite collection of additional primitive integer cycles of lengths \(l_j\) would multiply the projected zeta by \(\prod_j(1-z^{l_j})^{-1}\), without changing that pressure. Likewise a finite additional collection makes no difference to any positive pressure in (17). There is no interchange of limits here that would determine the coefficient at \(b=1\).

[H] For \(5x+1,\ 0<s<1\), (18) leaves an interval. A bound \(2^{o(n)}b^{\eta_5}\) for the number at each denominator would suffice to match the lower curve. The minus proof cannot be transplanted. At a positive-offset minimum the additive term has the reverse sign, and even a lower restriction of \(c_5 l\) ones would accept the central binomial slice. No exact interior curve for this auxiliary rule is asserted.

### 9.3. Locating the remaining quintuple gap

[P][R] **An exact restricted pressure.** For \(5x+1\), restrict the sum to cycles with maximum divided by minimum at most \(2^{n^{3/4}}\). The pressure of this sum is exactly \((\eta_5-s)_+\). More generally the upper bound holds with any log-span cutoff \(o(n)\). Thus a strict improvement over the lower curve in (18) would require cycles of exponentially large relative span along a subsequence.

[P][R] To prove the upper bound, use the minimum numerator code of §9.1 with the same \(l\). If the binary log-span is at most \(h\), positivity of the additive contribution gives
\[
 5^{S_i}2^{-i} y\le T^i y\le 2^h y,\qquad S_i\le c_5(i+h).
\]
For \(l\le n\) count prefixes at \(i=l\) by assigning each word with \(k\) ones mass \(c_5^k(1-c_5)^{l-k}\). Each allowed word has mass at least \(2^{-\eta_5 l-B_5 h}\), where \(B_5=c_5\log_2((1-c_5)/c_5)>0\). For \(l>n\) use the total count. Thus for \(h\ge0\) the upper bound at fixed denominator is
\[
 2^{o(n)}\min(2^{\eta_5 n},\, b^{\eta_5}2^{B_5 h}).
\]
Taking \(h=o(n)\) and optimizing proves the upper assertion. More quantitatively the pressure with \(h=\epsilon n\) is at most \((\eta_5-s)_++B_5\epsilon\), which gives the exponential-span necessity.

[P] For the matching lower bound set \(k=\lfloor c_5 n\rfloor\) and generate independent bits with probability \(c_5\). The exact-total event \(S_n=k\) has probability \(\gg n^{-1/2}\) by the factorial estimate. With probability \(1-O(n^2 e^{-c' \sqrt n})\), every cyclic interval of length \(1\le i\le n\) has count within \(c_5 n^{3/4}\) of \(c_5 i\). Indeed the centered bit generating function is at most \(\exp(Ct^2)\) near zero by Taylor expansion. Apply the exponential bound at \(t=\pm c''n^{-1/4}\) for a sufficiently small constant, then sum over intervals. Words of exact total have equal mass \(2^{-\eta_5 n+O(1)}\), so the intersection contains \(2^{\eta_5 n-o(n)}\) words. On each, follow the orbit from a maximum to a minimum within one turn. The multiplier of this interval is at least \(2^{-n^{3/4}}\), and its additive part is nonnegative. The span test therefore holds. Since \(b<2^n\) this proves the linear lower bound. The fixed integer cycle through 1 supplies zero pressure along its multiples. This argument identifies a feature that a missing contribution would have to exploit, without assuming rare spans are harmless under denominator weighting.

## 10. Finite denominator tables

[C] Each triple is \(D_n(0)\), number of distinct reduced denominators, and \(D_n(+\infty)\), in the order \(3x+1,\ 3x-1,\ 3x+5,\ 5x+1\). Appendix A gives **every coefficient** for arbitrary real \(s\), so no grid or interpolation of \(s\) is used.

```text
 n       3,+1              3,-1              3,+5              5,+1
 1          0   0  0          1   1  1          0   0  0          0   0  0
 2          2   1  2          1   1  1          2   1  2          0   0  0
 3          3   1  0          4   1  4          3   1  3          3   1  0
 4         10   3  2          5   2  1         10   3  2          4   1  0
 5         25   3  0          6   2  1         25   3 10         15   3  5
 6         41   6  2         22   3  4         41   4  5         21   4  0
 7         98   5  0         29   3  1         98   5  0         63   4 14
 8        218   9  2         37   4  1        218   8  2         92   6  0
 9        381   7  0        130   5  4        381   6  3        129   7  0
10        847  14  2        176   6  1        847  10 12        385  13  5
11       1485  11  0        562   5 12       1485   9  0        561   6  0
12       3301  23  2        794  13  4       3301  19  5       1585  15  0
13       7098  14  0       1093   5  1       7098  12  0       2379  11  0
14      12910  25  2       3473  14  1      12910  23  2       6475  22 14
15      27823  23  0       4944   9  4      27823  21 13       9948  22  5
16      58650  38  2       6885  17  1      58650  32  2      14892  26  0
17     109293  24  0      21778  19  1     109293  21  0      41225  20  0
18     230963  49  2      31180  25  4     230963  36  5      63003  42  0
19     430103  25  0      94184  14  1     430103  21  0     169765  21  0
20     910595  71  2     137980  33  1     910595  51 12     263949  66  5
21    1898711  46  0     198440  16  4    1898711  44  3     695859  35 14
22    3593933  70  2     600370  39 12    3593933  55  2    1097789  48  0
23    7507637  36  0     880970  25  1    7507637  31  0    1698159  32  0
24   15505589 135  2    1271626  69  4   15505589 110  5    4540385  96  0
```

[P][C] For each \(a,n\), the denominator program traverses the binary tree once, updating \(C\) at an appended one by \(C\gets aC+2^j\) at depth \(j\). A zero leaves it unchanged. For \(a=3\) the output includes both signs and the dilation by 5. The number of visited leaves for each multiplier over all lengths is \(2^{25}-2\). Since \(C\le(a^j-2^j)/(a-2)\) by induction, \(a\le5,\ j\le24\), the unsigned 64-bit arithmetic of the recurrence, powers and gcd is exact. The hash index uses intentional unsigned wraparound and tests equality of the full stored key. Each run completed, and the counted totals match the binomial cutoff for every row. The independent check iterates starting residues \(x\bmod2^n\) through length 14, computing the numerator as \(2^n T^n(x)-a^K x\). It verifies all resulting denominator frequencies. For every length through 24, subtracting contributions from proper divisors at each denominator leaves nonnegative multiples of \(n\) as required for primitive cycles.

[C] A separate check of the rational itineraries runs 32,766 words per rule through length 14. It verifies distinct binary residues, the full ordered itinerary and return, positivity along the rotations, and tilted sums at \(\beta=-1,0,1\) by integer scaling. Positive counts in the displayed rule order are 26,419, 6,333, 26,419 and 11,712. For the minus rule, the 517 words whose minimum is at rotation zero give 6,505 individual prefix inequalities. (Stage 2) The referee checked the prefix inequality from the minimum of every one of the 6,333 positive minus words (M4). For every positive quintuple word through length 14 the code checks the multiplier bound from each minimum along every prefix and the segment bound from a maximum to a minimum in §9.3. Another check verifies the triangular diagonal in 76 Mahler columns by finite differences, with both branch weights one. These checks test the identities used in the arguments. The asymptotic claims use the proofs.

# Part III · Controls, audit and open problems

## 11. Five controls

[P] The proposed proof mechanism would need to turn a statistical height law or an analytic continuation statement into a strict contradiction for each extra cycle or escaping path. A primitive integral cycle of length \(l\) contributes \(l\) marked points at multiples of \(l\) to the integer projection. Escape of one start produces an infinite peak. Any successful exclusion by counting would need a bound sensitive to those individual contributions. The following tests isolate the loss.

| Control | [P] What passes and where the implication fails |
|---|---|
| \(3x-1\) | The entire fair walk, the conditional law on periodic basins, and the full-shift transfer spectrum survive. Positivity interchanges upper and lower tails. The entropy circle survives. The minus prefix restriction even reduces pressure, yet the orbits through 5 and 17 are cycles of periods 3 and 11. |
| \(3x+5\) | Dilation preserves the full tilted positive zeta at every real tilt and the entire pressure curve in (17). It converts certain denominator-five cycles to integral ones. Direct examples include 19 and 23, and 187 has period 27. This is the decisive identical-positive-zeta test. |
| \(5x+1\) | The fair log drift reverses and there is no finite walk maximum. The stopping threshold \(\log_2 5>2\) invalidates the long random suffix in §4.1. The symbolic zeta argument still works with its own circle. The cycles through 13 and 17 both have period 7. No assertion of integer escape follows from positive random drift. |
| Carry-free \(\mathbb F_2[t]\) | Use division by \(t\) for zero constant bit and \(((1+t)x+d)/t\) otherwise. Both inverse branches contract on \(\mathbb F_2[[t]]\) with disjoint constant-bit images, giving the same full binary word count. Real positivity, real log height and ordering at a least point are unavailable. With coefficient bits read as binary integers, \(d=13,31,35\) have cycles \((1,7,2),(1,14,7,11),(13,26)\), respectively. |
| Bounded offsets | The two rays of §6 use \(d(x)\in\{1,7\}\), which are \(1\bmod6\) and within the required bound. They preserve the finite-prefix law, the successful transfer as a subprobability and all unedited paths avoiding the ray. They admit certain escape. Even constant 7 gives \(5\to11\to20\to10\to5\). A general edited rule need not have continuous 2-adic branches. No global analytic zeta for that rule is presumed. |

[C] The control script verifies the listed integer and carry-free cycles (the two period-5 cycles are also checked by the closed representative loop of the census program). Each carry-free odd update is an exclusive-or of \(x,2x,d\) followed by a binary right shift. The ray script checks 512 steps of each ray, including all terms below \(10^7\). The smaller seed has 32 ray states and 17 edits up to this cutoff, the larger 23 and 11. Section 6 proves their infinite continuation.

## 12. Theorem M and the elimination filter

[R] Class labels follow (M): Theorem M in the Wave 60 autopsy §2, the F7–F10 amendments in [`docs/STATUS.md`](../../docs/STATUS.md) (Tests 59, 64, 76 and 93), Dossier #21 §12 for F-REC and F-LOC, and Dossier #19 §11 for F11-NF. The relevant older scope includes the unweighted sign-blind zeta of Test 75, the Mahler inverse-code problem of Test 128, worst-case records of Test 130, ternary inverse-tree pressure of Test 132, and the clipped component of Test 137.

[P] The soundness principle used here is that a derivation from premises shared with a countermodel and valid there would also establish the conclusion in that countermodel. It applies to the proposed inference, not to every possible argument using some of the same objects.

| Class | [P] Audit of this wave |
|---|---|
| F0 | The real estimates use the actual multipliers. A general piecewise-affine implication already fails on the minus cycles. |
| F1 | The full itinerary and Hölder operator pass through a 2-adic isometry. Real sign is extra information, still unchanged by positive dilation. |
| F2 | Both rays pass the sparse-edit transfer. The proof gives no strict separation of the successful conditional shapes. |
| F3 | The local drift calculation and odd-offset form admit bounded steering along an exceptional orbit. The uniform fixed-offset formula for \(C_a\) is lost under steering. |
| F4 | Equation (5) keeps the mass \(p\). On the unedited \(+1\) map, proving \(p=1\) would suffice by §4.3, given (D7). If a start misses 1, follow it through an odd step and strip twos to a missing odd 3-unit. Its positive-density predecessor set misses 1 since the cycle of 1 cannot lead to it. This contradicts full density. No height-shape argument supplies that mass. |
| F5a | Every word is realized rationally. The sign and multiplier select an entire half-space of words. Exact integrality requires the full gcd with the offset included. |
| F5b | The analytic proof handles all words without a fixed circuit bound. Even uniform asymptotics have an error scale larger than an isolated integer cycle. No fixed-rank extrapolation is used. |
| F6 | The integer limit in (16) is exact but extracting the desired coefficients for all lengths already asks for the missing integer-cycle exclusion. |
| F7 | Fourier cancellation in §4 uses prefix injectivity, Parseval and averaging. In §7 nonzero Fourier coefficients detect the cutoff, with no pointwise estimate on one divisibility class. |
| F8 | The entropy budget enabling a random suffix of linear length is specific to tripling. The quintuple control violates it. The transfer does not treat unrelated orbit arms as independent. |
| F9 | Fixed low bits of an offset do not pin down its lift. For instance \(d(5)=65\equiv1\bmod64\) at the source 5 gives \(5\to40\to20\to10\to5\). The new arrow changes high bits while the conditional shape argument ignores a single edit. This particular lift illustrates F9 separately from the bounded-offset control. |
| F10 | Histograms discard the destinations of missed branches. The rays retain every successful path avoiding them. No equality of the unnormalized basin masses or of the complete inverse trees is inferred. |
| F-REC | The time, multiplier and occupation come from a single word. Repetitions have the same denominator. Formula (16) records this dependence explicitly rather than multiplying independent filters. |
| F-LOC | Fixed horizons alone see neither a late second excursion nor an infinite tail of missed orbits. Equation (9) handles the former only on the successful submeasure. |
| F11-NF | A norm-\((2,3)\) analogy supplies neither a real order on all elements nor the single positive numerator \(m\le bP_0(n)\) counted in §9. Equality of local norms does not imply these ordered-scalar arguments. Even in the ordered rational setting the offset-5 example defeats exclusion. |

### Elimination filter and open gap ledger

| Route | Disposition | Decisive test |
|---|---|---|
| Even first input gives no ascent | [P] Rejected | The word 011 is positive at date 3. In integers \(14\to7\to11\to17\to26\). |
| First-exit control alone counts all excursions | [P] Rejected | An early exit can be followed by another. The endpoint-label version of (9) handles every late visit on a fixed basin. |
| Conditional peak or record laws force convergence | [P][R] Rejected | Same laws on minus and shifted basins. Total mass is separate. |
| Weak convergence proves all subcritical moments | [P] Rejected as an inference | Vanishing fractions can carry unbounded weight. Section 5 gives a single valid trim and an exact remainder test. |
| Peak congruence forces Benford or forbids it under any sampling | [P][R] Rejected | Natural and logarithmic counting give different laws on the very same peaks. |
| Sharp sign cutoff prevents even an interior pole continuation | [P] Rejected | On the bulk side the complementary log series converges out to the entropy circle. |
| Exponentiating the cutoff removes its dense singularities | [P] Rejected | Radial fractional divergence of the logarithmic derivative for all nonzero harmonics, including the critical sawtooth. |
| Rational zeta or denominator pressure excludes integral cycles | [P][R] Rejected | Dilation by 5 preserves both quantities. The integer coefficient changes already at period 3. |
| An exponentially tiny raw gap creates another tripling pressure phase | [P][R] Rejected | The logarithm bound and the single-denominator counts give (17). |

[H] **Outstanding questions, in order of relevance to the integer problem.**

1. The missing information is \(p\) for the actual \(+1\) basin and a pointwise way to exclude extra integer cycles or escape. Even a complete integer-cycle count alone would leave the escape question.
2. For the actual successful paths, do the exceptional contributions of §5 vanish for log heights or any fixed \(0<q<1\)? No counterexample on that map is claimed. The trimming theorem applies without a global peak ceiling.
3. For the auxiliary \(5x+1\) control, determine the pressure on \(0<s<1\) within (18). Section 9.3 reduces any excess over the lower curve to exponentially large relative spans.

[P] The results retained as permanent theory are the joint successful-path law with the last-visit argument, the critical and noncritical natural-boundary theorem, and the exact tripling denominator pressures. None has a pointwise margin against a single additional positive integer cycle. No claim of priority over the entire literature or of formal kernel verification is made.

## 13. Bounded exact replay

[C] The Stage-1 bundle consists of the following programs:
- a C census program, run as 20 half-million-start blocks per rule;
- a C denominator program, run as one job per multiplier and length;
- a small reference census;
- Python scripts for merging, the integer enclosure certificate, the control and word checks, the ray checks, and a document check comparing every printed table and enclosure with the outputs.

One shell driver runs each compiler invocation, compiled program and Python script as a separate job under `ulimit -v 240000` and `timeout 12s`. It then checks eight SHA-256 digests (census rows, histograms, denominators, summary, coefficients, enclosures, checks, rays). No build of the proof library is involved. The replay expects Linux, a GCC-compatible C11 compiler with 128-bit integers, and Python 3.10 or newer without external packages (E5).

* [C] The census output starts each row with offset, ray seed (zero for constant rules) and cycle representative (zero for a ray, `all` for an aggregate). Then come the six statistics in §6, ten strict threshold counts, and eight significand counts. Ray rows use zeros as inapplicable placeholders after the total.
* [C] The histogram file has offset, seed, representative, statistic (0 occupation, 1 records, 2 first peak time), value and multiplicity. Occupation 4096 denotes infinity. The finite paths include a complete terminal cycle in the step budget, so no finite occupation reaches this sentinel.
* [C] The denominator file lists multiplier, offset, length, reduced denominator and multiplicity. Appendix A is its lossless row grouping.

## 14. Errata absorbed (Stage-2 referee)

- **E1** (repairable) The dependence of every positivity conclusion on (D7) is now explicit in the dependency map, the abstract and §4.3. That covers \(p>0\), positive-mass atoms and conditional laws, divergence of full moments, the rotating mantissas, the edited basin of §5, and F4. Dossier #7's external-review flag is propagated. Stage 1 cited (D7) without the flag.
- **E2** (repairable) The existence of the basin density \(p\) (§4.2) is identified as a repository result shared with (D21), not published literature, and external review is recommended. (Tao) is cited with its journal version and the exact Lemma 7.2 and Proposition 7.3 used.
- **E3** (repairable) §7 never defined \(Z_n^+(d;\beta)\); the weight was implicit in \(L_n,U_n\). The definition \(\sum_{x>0}A^{n-K}B^K=\sum_{x>0}|(T^n)'|^{-\beta}\) is added. It depends only on the sign of the odd offset.
- **E4** (repairable) §4.2 peeled one return from the \(b\)-step expansion (6) at height \(h'=h+\lambda-g\). It then used the \((b-1)\)-step expansion there, although \(b-1>h'/20\) can occur under the stated convention \(b=\lfloor h/20\rfloor\). The proof of (6) only needs \(3b\le 3h/10\) to keep \(2^{3b-h}\) and the edge errors negligible. (6) is now stated for every \(b\le h/10\), which covers the peeled expansion. The conclusion is unchanged.
- **E5** (repairable) The Stage-1 drivers changed into, and wrote into, a fixed absolute directory, so a copied bundle executes in the original location. The referee replay rewrote the paths on a copy. Drivers must resolve paths relative to themselves. §13 is rewritten without paths.
- **E6** (repairable) Theorem 114.1 and §7 require a nonzero **odd** offset, since \((ax+d)/2\) must be a 2-adic integer on odd inputs. The abstract now says so. Stage-1 summaries quoting "all \(d\ne0\)" overstated the scope.
- **M1** (minor) A local-scope notation note is added.
- **M2** (minor) §4.1 called "Renewal process encounters many white points" a heading. It is the title of Proposition 7.3 of (Tao).
- **M3** (minor) §6: the census representative rule is stated (least odd point, except 667 for the cycle of 347).
- **M4** (minor) §10: the count 6,505 is explained as inequality instances over 517 words, not words.
- **M5** (minor) (Mat) is cited to Matveev's original paper as well as to the secondary statement used.
- **M6** (minor) Internal wave labels, file names and absolute paths are replaced by repository-relative links and descriptions. The author/wave line is removed.
- **M7** (minor) §3 records the Stage-2 independent enclosure check; §5 records the Fourier coefficients of \(\nu\) and the census comparison.
- **M8** (minor) The F4 row of §12 now states its dependence on (D7).
- **M9** (minor) §§14–15 are added.
- **M10** (minor) §8.1: the coefficient-extraction bracket `[T^j](1+T)` rendered as a Markdown link; a thin space is inserted.

## 15. Stage-2 verification record

**Replay.** The full Stage-1 driver passed on a path-rewritten copy of the bundle. It took 33 s, with every job capped at 12 s and 240000 KiB. All 8 digests reproduced and the document check passed.

**Independent referee code** (written without reference to the Stage-1 sources). There are about 85 bounded jobs (20 census shards, 48 denominator jobs and about 17 checks), each at most 12 s and 240000 KiB, with 0 failures.
- **Constants.** All 13 enclosures (\(\alpha,g,h_1,h_*,C_W,\mathbb EW^{-1},\mathbb E\log W,\mathbb ER,\mathbb EN,c,\beta_c,\eta,R_*\)) were recomputed by the Spitzer–Baxter–Wald identities of §3 (Stage 2). The first-ascent enumeration was not used. Every value lies inside its interval.
- **Pareto tail.** An exact-lattice dynamic program to horizon 6000 gives \(e^t\Pr(W>e^t)\in[0.8276,0.8558]\) for \(t=2,4,\ldots,50\) and within \(\pm0.5\%\) of \(C_W\) for \(t\ge10\). The oscillation is consistent with slow nonlattice renewal convergence.
- **Theorem 113.2.** The rearrangement of §2 is a bijection with the maximum at the size of the positive group, for all 32,766 words of length at most 14. It also places the maximum correctly for 20,000 random real walks. Identity (4) holds exactly to order 24. The 16 peak-time numerators and the 6 first-ascent numerators are reproduced.
- **Census.** An independent C census was run with its own Brent cycle discovery and sorted-ray lookup. It reproduces all 12 basin rows, 36 histograms and 2 ray totals of §6 (50/50), and the threshold and significand rows. Every strict finite peak obeys the mod-6 law. The threshold fractions match the limit law \(\Pr(W>2^i)\) to within ratios 0.959–0.999.
- **Denominators.** Direct closed-form enumeration reproduces all 96 polynomials of Appendix A and all 24 rows of §10. Further checks: binomial cutoff counts; Möbius primitive-cycle divisibility for every denominator; exact rational orbit and itinerary checks of 32,712 words through length 12; the \(\times5\) dilation identity for all 24 lengths.
- **Asymptotics.** \(n^{3/2}\)·residual of (11) stays below 12 for \(t=\pm0.7\) on \(10^3\le n\le4\cdot10^5\). \(n\)·residual of (13) stays below \(3\cdot10^{-4}\) on \(10^3\le n\le2\cdot10^6\). The radial quantity of §7.3 approaches \(1/(\sqrt2\sigma(t+2\pi i m))\) for \(m=1,2\), \(t=0,0.7\), with relative error decreasing as \(\sqrt{1-r}\) (0.3% at \(1-r=10^{-5}\), \(t=0\)). This includes the critical sawtooth.
- **Spectra.** 216 Mahler columns of both branches for \(a=3,5\) and \(d=1,-1,5\) are upper triangular with diagonal \(h^j\) and \(|m_{ij}|_2\le2^{-\max(0,2i-j)}\). The cylinder traces equal \(P^n\) for four tilts and \(n\le8\).
- **Pressure inputs and controls.** The least-point inequality of §9.1 and the minus-rule prefix restriction hold on all 70,883 positive words of the four rules through length 14. All control cycles, the F9 lift, the carry-free cycles and the ray counts (32/17 and 23/11) are confirmed.
- **Citations.** (Tao) v7 pp. 34–35 and (Mat) in Glasnik Mat. 56(76), p. 31 were read and match their quoted forms.
- **Not independently re-run.** Nothing in the census or denominator tables. The asymptotic theorems rest on the proofs; no computation verifies them.

## Appendix A · Complete Dirichlet polynomials through period 24

[C] Each line begins with \(a,d,n\). Each pair `b:m` means the term \(m b^{-s}\). Sum every term on that line. A dash means the zero polynomial. The four lines per date are independent of any choice of numerical \(s\).

```text
3 1 1 -
3 -1 1 1:1
3 5 1 -
5 1 1 -
3 1 2 1:2
3 -1 2 1:1
3 5 2 1:2
5 1 2 -
3 1 3 5:3
3 -1 3 1:4
3 5 3 1:3
5 1 3 3:3
3 1 4 1:2 7:4 13:4
3 -1 4 1:1 11:4
3 5 4 1:2 7:4 13:4
5 1 4 11:4
3 1 5 5:10 23:10 29:5
3 -1 5 1:1 49:5
3 5 5 1:10 23:10 29:5
5 1 5 1:5 7:5 27:5
3 1 6 1:2 5:3 11:6 37:18 55:6 61:6
3 -1 6 1:4 17:12 179:6
3 5 6 1:5 11:12 37:18 61:6
5 1 6 3:3 13:6 39:6 59:6
3 1 7 17:7 47:35 101:35 119:14 125:7
3 -1 7 1:1 115:21 601:7
3 5 7 17:7 25:7 47:35 101:35 119:14
5 1 7 1:14 3:21 103:21 123:7
3 1 8 1:2 7:4 13:60 25:8 35:16 175:40 229:56 247:24 253:8
3 -1 8 1:1 11:4 473:24 1931:8
3 5 8 1:2 5:8 7:20 13:60 35:40 229:56 247:24 253:8
5 1 8 11:4 33:8 77:8 131:56 231:8 251:8
3 1 9 5:3 97:9 269:126 431:126 485:72 503:36 509:9
3 -1 9 1:4 31:9 217:72 1675:36 6049:9
3 5 9 1:3 97:81 269:126 431:126 503:36 509:9
5 1 9 3:3 9:9 43:9 129:18 387:45 487:36 507:9
3 1 10 1:2 5:10 23:10 29:5 59:60 71:20 145:10 203:10 295:140 781:230 943:200 997:120 1015:20 1021:10
3 -1 10 1:1 49:5 791:10 1163:120 5537:30 18659:10
3 5 10 1:12 23:10 29:15 59:200 71:20 203:30 781:230 943:200 997:120 1021:10
5 1 10 1:5 7:5 19:10 21:20 27:5 57:50 111:10 133:40 333:10 399:80 899:120 999:20 1019:10
3 1 11 19:11 43:11 95:22 281:55 361:55 1319:462 1805:374 1967:275 2021:154 2039:55 2045:11
3 -1 11 1:12 139:319 4513:165 17635:55 57001:11
3 5 11 19:33 43:11 281:55 361:429 409:11 1319:462 1967:275 2021:154 2039:55
5 1 11 289:22 641:55 1423:330 1923:110 2023:33 2043:11
3 1 12 1:2 5:3 7:4 11:6 13:4 37:18 55:18 61:6 73:12 83:24 91:24 259:48 313:24 365:36 481:108 803:108 1909:768 3367:720 3853:792 4015:312 4069:192 4087:60 4093:12
3 -1 12 1:4 11:4 17:12 29:12 85:12 145:12 179:6 493:108 1417:24 2465:336 15587:192 54953:60 173051:12
3 5 12 1:5 7:4 11:24 13:4 37:18 61:6 73:48 83:24 91:24 259:48 313:24 481:108 803:420 1909:768 3367:720 3853:792 4069:192 4087:60 4093:12
5 1 12 3:3 11:4 13:6 39:6 59:6 89:12 267:24 361:24 971:792 1157:132 1357:24 3471:312 3971:192 4071:36 4091:12
3 1 13 233:195 355:26 439:78 1169:26 1201:273 1631:1092 1633:39 6005:1443 7463:1638 7949:1287 8111:715 8165:221 8183:52 8189:13
3 -1 13 1:1 11491:715 50857:286 168955:78 523249:13
3 5 13 71:26 233:195 439:78 1169:26 1201:1716 1631:1092 1633:260 7463:1638 7949:1287 8111:715 8183:52 8189:13
5 1 13 23:13 329:26 563:143 1081:182 1689:312 2689:91 5067:832 7567:494 8067:195 8167:78 8187:13
3 1 14 1:2 11:14 17:7 47:35 101:63 119:14 125:7 137:14 209:42 505:70 517:126 893:224 959:56 1487:28 2329:154 3131:630 3275:28 9823:2562 14197:3430 15655:2240 16141:2002 16303:756 16357:336 16375:56 16381:14
3 -1 14 1:1 115:21 371:14 601:7 805:14 1219:42 1855:42 3299:2002 6095:84 8533:210 42665:574 160763:364 515057:84 1577939:14
3 5 14 1:2 11:14 17:7 25:7 47:35 101:133 119:14 137:14 209:42 517:126 655:28 893:224 959:56 1487:28 2329:154 3131:2870 3275:56 9823:2562 14197:3430 16141:2002 16303:756 16357:336 16381:14
5 1 14 1:14 3:21 11:14 23:70 33:98 69:154 103:21 123:7 253:896 309:14 759:1736 779:14 927:28 1751:98 2337:14 5253:182 5453:28 13259:2002 15759:658 16259:364 16359:28 16379:14
3 1 15 5:13 23:10 29:5 73:15 161:30 199:30 359:150 577:105 1129:15 1301:120 1393:240 2617:840 4577:675 6505:390 13085:4155 26207:6270 30581:6330 32039:4020 32525:2490 32687:1365 32741:435 32759:105 32765:15
3 -1 15 1:4 49:5 641:90 26281:2910 71239:60 144379:1365 498673:390 1561555:105 4750201:15
3 5 15 1:13 23:10 29:5 73:15 161:30 199:30 359:150 577:105 1129:15 1301:510 1393:240 2617:4995 4577:675 6505:2490 6553:15 26207:6270 30581:6330 32039:4020 32687:1365 32741:435 32759:105
5 1 15 1:5 3:3 7:5 27:5 79:30 217:60 241:15 403:15 553:150 723:45 837:15 2449:1080 2511:15 3627:30 9881:1035 10881:75 17143:3675 29643:1905 32143:1365 32643:300 32743:105 32763:15
3 1 16 1:2 7:4 13:60 25:24 35:16 143:32 175:56 229:72 247:24 253:8 283:16 337:80 443:48 499:656 601:16 1007:32 1235:16 1685:336 2359:480 3445:96 4873:880 5035:112 5759:992 5957:16 6487:7296 8425:1408 9361:32 11795:1920 13091:368 45853:11440 58975:8544 63349:9488 64807:7920 65293:4368 65455:1168 65509:544 65527:64 65533:16
3 -1 16 1:1 11:4 473:24 1931:8 2167:16 8471:16 10835:32 42355:160 66469:32 93181:416 111611:4368 117599:16 465905:1152 673919:16 1528787:512 4717433:96 14283371:16
3 5 16 1:2 5:24 7:20 13:60 35:56 143:32 229:72 247:40 253:8 283:16 337:416 443:48 499:656 601:16 689:96 1007:144 1685:1408 2359:2400 4873:880 5759:992 5957:16 6487:7296 9361:32 11795:8544 13091:1536 45853:11440 63349:9488 64807:7920 65293:4368 65509:544 65527:64 65533:16
5 1 16 11:4 33:8 77:8 127:16 131:72 231:24 251:8 281:16 381:32 393:48 449:32 843:16 1967:48 3091:112 5901:96 7279:16 9273:304 16637:2544 21637:400 21837:32 49911:5296 62411:4336 64911:784 65411:560 65511:64 65531:16
3 1 17 29:17 89:17 167:34 173:17 667:170 745:170 865:34 1399:289 3841:765 4843:1088 10289:2822 18713:425 25777:3553 26209:102 72023:16626 111389:22236 124511:24004 128885:15674 130343:12376 130829:6188 130991:1955 131045:578 131063:136 131069:17
3 -1 17 1:1 19:17 95:17 97:34 475:136 485:136 1843:374 2425:510 5639:85 8977:34 9215:1564 31133:34 46075:9588 273641:34 400369:6103 1463251:2312 4651897:646 14217835:136 42915649:17
3 5 17 29:17 89:17 149:170 167:34 173:51 667:170 1399:289 3841:765 4843:1088 10289:2822 18713:425 25777:19227 26209:680 72023:16626 111389:22236 124511:24004 130343:12376 130829:6188 130991:1955 131063:136 131069:17
5 1 17 111:68 159:85 333:85 477:119 999:238 1431:272 1961:697 5883:1241 6791:748 17649:4131 18721:51 42649:2142 43649:204 52947:12512 115447:11628 127947:4046 130447:2380 130947:476 131047:85 131067:17
3 1 18 1:2 5:3 11:6 37:18 47:18 55:6 61:6 97:27 151:18 193:18 269:162 385:18 431:180 485:72 503:36 509:9 539:36 593:36 679:18 755:108 1067:72 1345:162 1357:72 2695:108 3395:198 4439:126 4753:342 5335:270 5531:630 6553:1332 7469:450 7727:2916 11387:324 23765:1044 37345:1566 40619:9234 52283:3060 52427:36 84997:28908 203095:34074 242461:47268 255583:43542 259957:31176 261415:11268 261901:8028 262063:3024 262117:810 262135:108 262141:18
3 -1 18 1:4 17:12 31:9 119:18 179:6 217:72 527:36 1241:54 1675:36 2263:144 3689:198 6049:9 8687:450 15841:810 21839:144 38471:2376 67475:36 180833:162 269297:14382 904165:630 1332179:8424 4520825:2196 14086763:810 42784577:144 128878019:18
3 5 18 1:5 11:12 37:18 47:18 61:6 77:18 97:99 151:126 193:18 269:324 431:180 503:36 509:9 539:144 593:36 679:216 1067:342 1357:72 4439:126 4753:1386 5531:630 6553:1332 7469:2016 7727:2916 11387:324 40619:43308 52283:14328 52427:144 84997:28908 242461:47268 255583:43542 259957:31176 261901:8028 262063:3024 262117:810 262141:18
5 1 18 3:3 9:9 13:6 39:6 43:9 59:6 91:18 129:18 273:18 301:18 387:81 441:18 487:36 507:9 559:36 637:54 819:36 903:90 1677:90 1911:108 2107:198 2709:198 3913:450 5031:324 5733:414 6321:234 11739:540 16729:2916 18963:540 20163:18 27391:1296 35217:1836 82173:2898 87173:972 87373:72 184019:28908 246519:9018 259019:8568 261519:2052 262019:810 262119:54 262139:18
3 1 19 215:38 643:38 815:19 2347:399 3215:57 4639:19 11735:1501 16889:1121 27367:5301 27479:2679 73961:10792 74897:57 100921:17100 104809:2071 347141:75582 465239:87077 504605:73340 517727:64790 522101:47709 523559:26011 524045:9443 524207:3857 524261:969 524279:114 524285:19
3 -1 19 1:1 23:152 311:2223 7153:48013 8497:19 214007:4788 476711:190 608383:1672 1070035:22344 4258681:9956 13824619:3667 42522433:969 128615875:171 386896201:19
3 5 19 43:38 163:19 643:95 2347:1900 4639:19 16889:1121 27367:5301 27479:2679 73961:10792 74897:57 100921:90440 104809:11514 104857:19 347141:75582 465239:87077 517727:64790 522101:47709 523559:26011 524207:3857 524261:969 524279:114
5 1 19 73:19 223:19 733:19 1831:1045 2199:19 2281:95 6597:76 10687:133 57907:1292 74809:798 133663:74518 148721:16758 173721:2660 174721:285 446163:33630 508663:27018 521163:7562 523663:2945 524163:684 524263:171 524283:19
3 1 20 1:2 5:10 7:4 13:4 23:10 29:5 41:20 59:60 71:20 145:10 181:40 203:10 221:20 295:180 299:20 391:60 497:100 533:20 697:80 781:310 943:260 997:120 1015:20 1021:10 1051:60 1105:40 1267:220 1495:140 1753:500 1955:180 1991:320 2665:220 3485:380 4715:380 5083:520 5467:760 7231:60 7331:100 8765:1680 9061:940 12259:1320 12851:2160 13937:1720 16031:1620 25415:2080 29957:180 36155:120 45305:3800 61295:5140 67033:13020 80155:6600 80641:1040 89957:14180 95303:1280 103427:26140 141361:23680 149785:680 208403:21420 209699:840 517135:97400 871429:154940 989527:141240 1028893:167960 1042015:80700 1046389:77520 1047847:38580 1048333:13080 1048495:2920 1048549:1140 1048567:180 1048573:20
3 -1 20 1:1 11:4 49:5 791:10 1163:120 3211:20 5537:30 15119:80 18659:10 22097:160 29267:20 53095:20 74333:40 171421:40 196547:1900 227017:20 287261:2800 371665:20 545747:77520 857105:60 1024345:80 1135085:80 1199947:140 1209121:1380 3734393:33680 5999735:420 8399629:940 9853199:40 13300331:14120 41998145:2920 128091587:1100 386371913:180 1161212891:20
3 5 20 1:12 7:4 13:4 23:10 29:15 41:20 59:240 71:20 181:40 203:30 221:60 299:160 391:240 497:100 533:240 697:460 781:310 943:640 997:120 1021:10 1051:60 1267:220 1753:2180 1991:320 5083:2600 5467:760 7231:180 7331:100 9061:4740 12259:6460 12851:2160 13937:1720 16031:8220 29957:860 67033:13020 80641:1040 89957:14180 95303:1280 103427:123540 141361:23680 208403:102120 209699:3760 871429:154940 989527:141240 1028893:167960 1046389:77520 1047847:38580 1048333:13080 1048549:1140 1048567:180 1048573:20
5 1 20 1:5 7:5 11:4 17:20 19:10 21:20 27:5 57:50 97:40 111:10 119:20 133:80 271:20 291:40 323:60 333:10 357:20 399:100 679:100 899:160 941:20 969:180 999:20 1019:10 1149:20 1649:440 1843:460 2037:280 2261:200 2697:60 3147:20 3581:220 4947:800 5529:880 6783:580 9441:60 10351:140 11107:440 11543:1840 11873:320 12901:1840 28323:80 31331:6620 33321:880 33821:20 34629:3780 35619:1040 38703:3420 38813:220 49931:20 93993:13220 95041:1360 116439:320 149793:40 219317:30560 344317:11800 349317:980 349517:60 657951:60300 970451:77280 1032951:24040 1045451:13980 1047951:3120 1048451:1120 1048551:60 1048571:20
3 1 21 5:3 17:7 47:35 101:35 103:21 119:14 125:7 307:63 329:42 553:21 1343:21 1561:21 3791:42 4759:840 6767:1029 9401:168 17617:462 20297:2100 20569:2814 22075:21 26537:588 28727:210 31007:4305 33313:5439 83885:42 91177:210 110375:42 123319:2562 223673:41160 299489:7476 384001:67914 418993:22239 419425:147 502829:203490 1565711:246414 1920005:284802 2038103:352716 2077469:285684 2090591:201369 2094965:94038 2096423:42882 2096909:20349 2097071:5565 2097125:1071 2097143:210 2097149:21
3 -1 21 1:4 115:21 601:7 106537:399 245207:105 532685:1869 560953:315 2450351:9303 2685817:116277 12251755:42672 40949569:19929 55046191:168 127043011:5985 385323337:1155 1160164315:210 3484687249:21
3 5 21 1:3 17:7 25:7 47:35 101:35 103:21 119:14 307:63 329:42 553:21 1343:21 1561:21 3791:42 4415:21 4759:840 6767:1029 9401:168 16777:42 17617:462 20297:2100 20569:2814 22075:42 26537:588 28727:210 31007:4305 33313:5439 83885:147 91177:210 123319:2562 223673:41160 299489:7476 384001:352716 418993:116277 419425:1071 502829:203490 1565711:246414 2038103:352716 2077469:285684 2090591:201369 2096423:42882 2096909:20349 2097071:5565 2097143:210 2097149:21
5 1 21 1:14 3:24 9:21 39:126 103:21 117:189 123:7 721:42 1231:2625 1609:21 2887:63 3693:5691 9479:672 11079:14259 16003:29631 20209:294 28437:1050 48009:59451 51147:42 53693:399 144027:181902 161079:1197 233003:126 297361:10374 673009:38136 698009:6531 699009:252 1706527:203490 2019027:76419 2081527:43470 2094027:12222 2096527:5964 2097027:903 2097127:210 2097147:21
3 1 22 1:2 19:11 43:11 95:22 145:22 281:77 361:143 395:110 551:22 673:44 1175:22 1319:594 1501:220 1805:484 1967:341 2021:154 2039:55 2045:11 2075:44 2129:66 2291:176 2755:264 2777:440 3569:66 3901:44 6229:176 7505:902 9731:110 10105:110 10469:1606 11455:1342 14903:880 15947:154 17845:308 19505:352 28519:4136 34501:4114 34663:88 43529:6402 50525:726 52345:5742 89225:1298 97525:1254 113353:748 119837:22 142595:16258 167743:2816 174659:30756 217645:24596 246719:418 379511:41140 381293:550 598249:45562 599185:44 827051:120186 838715:11814 838859:44 2599981:497420 3662863:645612 4017157:674674 4135255:464002 4174621:452166 4187743:272844 4192117:170324 4193575:55594 4194061:25322 4194223:6204 4194277:1540 4194295:110 4194301:22
3 -1 22 1:12 77:66 121:22 139:407 385:88 605:286 695:198 847:528 973:418 1529:748 4235:1606 4513:165 4865:1694 7645:2992 8609:44 10703:5016 16819:8382 17635:55 53515:17512 57001:11 64679:1188 84095:32582 117733:51524 121189:22 588665:195690 2472427:44 10154603:169356 12362135:176 19628257:22 38852417:74404 76645237:1826 105278833:154 124945859:26312 204858241:22 383226185:5214 497512871:44 1158067163:1364 3482590097:154 10456158899:22
3 5 22 1:2 19:33 29:22 43:11 79:110 235:22 281:77 361:627 409:11 415:44 551:286 673:44 1319:594 1501:1122 1967:341 2021:264 2039:55 2129:66 2291:1518 2777:440 3569:374 3901:396 6229:176 9731:110 10105:726 10469:7348 14903:880 15947:154 17845:1298 19505:1254 28519:20394 34501:4114 34663:88 43529:30998 113353:748 119837:66 167743:14630 174659:30756 246719:418 379511:41140 381293:550 598249:45562 827051:584188 838715:55594 838859:154 2599981:497420 3662863:645612 4017157:674674 4174621:452166 4187743:272844 4192117:170324 4194061:25322 4194223:6204 4194277:1540 4194301:22
5 1 22 251:66 289:22 641:55 891:44 1423:462 1923:132 2023:33 2043:11 2173:44 2673:66 4269:198 6519:44 8929:2112 11747:66 12807:682 14511:44 15653:1188 26281:506 33973:484 35241:44 38421:2090 46959:2266 78843:704 82229:176 101919:1166 115263:6424 140877:7084 199699:440 216641:8448 246687:132 345789:19294 381289:154 422631:21934 466031:44 599097:1122 1267893:64680 1392893:23430 1397893:1738 1398093:66 2241179:495242 3803679:193358 4116179:162096 4178679:48048 4191179:26334 4193679:3498 4194179:1386 4194279:110 4194299:22
3 1 23 31:23 79:46 557:69 601:46 1327:161 2785:230 3005:276 5921:1012 13925:1127 15025:1265 41137:6348 45641:10419 118057:7406 169991:23276 253457:43079 334757:31924 364627:10120 1189937:140415 1198361:1610 1358857:222387 1673785:126983 1677673:6279 3605639:806725 6794285:921679 7857167:1301455 8211461:1352078 8329559:980375 8368925:655270 8382047:482908 8386421:235037 8387879:100947 8388365:27370 8388527:7245 8388581:1771 8388599:253 8388605:23
3 -1 23 1:1 431:23 13829:1426 55631:345 57023:23 175559:23 389417:2300 844169:46 969391:46 1271069:1196 1311529:138 2984503:276 4951159:34799 5960299:488865 6355345:4278 16479647:1311 22295993:1725 24150311:17020 34658113:207713 120751555:78453 379031881:30061 1153872859:8855 3478395793:1771 10451964595:253 31372671001:23
3 5 23 31:23 79:46 557:299 601:322 1327:161 2785:1127 3005:1265 5921:1012 41137:6348 45641:10419 118057:7406 169991:23276 253457:43079 334757:158907 364627:10120 1189937:140415 1198361:1610 1358857:1144066 1673785:655270 1677673:33649 1677721:23 3605639:806725 7857167:1301455 8211461:1352078 8329559:980375 8382047:482908 8386421:235037 8387879:100947 8388527:7245 8388581:1771 8388599:253
5 1 23 41:23 123:23 16157:69 18511:115 26123:115 48471:184 52321:6624 55533:138 65027:23 65929:1173 78369:253 94247:207 106177:69 156963:13156 195081:69 364721:23 923387:27186 1142569:84249 1198369:92 2145161:264822 2770161:54786 2795161:11086 2796161:483 6435483:532542 7997983:406065 8310483:163185 8372983:99774 8385483:21689 8387983:8579 8388483:1196 8388583:138 8388603:23
3 1 24 1:2 5:3 7:4 11:6 13:84 25:8 35:16 37:18 55:18 61:6 65:24 73:12 83:48 91:24 169:24 175:64 193:24 229:56 247:24 253:8 259:96 313:24 325:48 365:36 433:24 455:24 481:180 803:108 827:96 925:144 965:120 1295:120 1351:120 1403:216 1669:168 1729:24 1909:936 2191:24 2275:192 2369:336 2405:264 2509:384 2977:120 3367:936 3853:1104 4015:384 4069:216 4087:60 4093:12 4177:192 4339:360 4825:840 5063:696 5629:456 5947:96 6283:1200 6475:816 6755:696 7141:1080 7657:48 8549:1296 9097:1344 9703:72 12025:1440 12545:1464 16835:1560 17563:2640 18359:2688 20885:864 28483:216 33775:3648 35705:4896 38701:2640 41629:336 45947:2040 49987:7344 50081:48 53599:336 53939:1296 55007:24 62725:7536 67921:360 73177:5376 77311:552 84175:8880 87815:8976 92833:14112 99157:7872 116449:17280 117323:24 126139:936 144509:22080 178525:22896 184357:1440 186793:100440 196627:29952 229735:8496 249935:28152 250405:144 275035:120 304921:13440 439075:46296 464165:56184 521489:81552 541177:3792 649831:83184 729443:144 882973:5232 1249675:136128 1289041:91824 1290499:8064 1290553:144 1380263:226752 1524605:52344 1525199:144 2320825:275088 2396641:16608 2428309:1206984 3249155:338352 3354131:134808 3355427:2208 11994247:1805664 15182893:2265096 16245775:1649136 16600069:2496144 16718167:1959792 16757533:1199112 16770655:522720 16775029:344808 16776487:96192 16776973:42504 16777135:8016 16777189:1560 16777207:264 16777213:24
3 -1 24 1:4 11:4 17:12 29:12 85:12 145:12 179:6 473:24 493:108 1417:24 1931:8 2465:432 5029:48 10657:264 15587:192 22343:48 44161:24 53285:1272 54953:60 60277:24 78313:24 79079:24 94721:48 111943:24 173051:12 181169:5448 261569:120 309053:8832 309127:96 360899:168 370273:216 426517:120 485771:144 663047:144 670241:192 783601:312 905845:18360 1038517:48 1050121:3192 1231373:240 1545265:32640 2260591:48 2390701:7368 2591911:816 3400397:648 4073003:1320 4691687:1056 4813549:1392 5253901:138672 8619611:2064 9506869:24 11302955:72 13580723:24 16133581:648 20057845:48 26269505:529392 28511021:7992 33694843:9144 47534345:48 52949039:15360 112362947:335448 370643273:92664 694001437:2568 803351999:72 1145484251:41784 3470007185:7752 10443575987:1920 31364282393:264 94126401611:24
3 5 24 1:5 5:8 7:20 11:24 13:108 35:64 37:18 61:6 65:48 73:48 83:48 91:48 169:24 185:144 193:144 229:56 247:24 253:8 259:216 313:24 433:24 455:192 481:444 803:492 827:96 965:840 1295:816 1351:816 1403:216 1669:168 1729:24 1909:936 2191:24 2369:336 2405:1440 2509:1848 2977:120 3367:2496 3853:1104 4069:216 4087:60 4093:12 4177:1056 4339:360 5063:696 5629:456 5947:96 6283:1200 6755:3648 7141:5976 7657:48 8549:1296 9097:1344 9703:72 12545:7536 16835:8880 17563:11616 18359:2688 28483:216 35705:22896 38701:2640 41629:336 45947:10536 49987:35496 50081:192 53599:336 53939:1296 55007:144 67921:360 73177:5376 77311:552 87815:46296 92833:70296 99157:7872 116449:17280 117323:24 126139:936 144509:22080 184357:1440 186793:100440 196627:29952 249935:136128 304921:65784 464165:275088 521489:81552 541177:3792 649831:421536 729443:144 882973:5232 1289041:91824 1290499:8064 1290553:144 1380263:226752 1525199:144 2396641:16608 2428309:1206984 3249155:1649136 3354131:657528 3355427:10224 11994247:1805664 15182893:2265096 16600069:2496144 16718167:1959792 16757533:1199112 16775029:344808 16776487:96192 16776973:42504 16777189:1560 16777207:264 16777213:24
5 1 24 3:3 11:4 13:6 33:8 39:6 59:6 77:8 87:72 89:12 131:80 231:8 249:48 251:8 267:48 361:24 737:24 971:960 1157:228 1357:24 1407:24 2407:600 2527:24 2913:480 3471:312 3819:24 3971:240 4071:36 4091:12 4389:48 4721:336 5159:72 6633:48 7221:1176 8911:24 11457:96 11913:48 12363:24 13167:48 14003:24 14163:672 15477:120 18703:24 21873:24 22743:120 24187:360 26733:144 27797:192 28159:7272 35739:144 42009:192 46431:168 61373:2688 72561:480 80199:240 80593:23280 83391:288 84477:15408 94783:96 98021:648 113161:9720 126027:912 169309:984 184119:5088 217683:1464 241779:43680 243139:168 250173:936 266057:2616 284349:72 294063:1056 420169:16968 430169:288 507927:1848 729417:240 798171:4296 882189:3384 1260507:38568 1290507:432 1523781:6336 1862399:9672 2337197:622080 2394513:13944 5462197:225480 5587197:20808 5592197:3024 5592397:120 7011591:1246200 14824091:1297704 16386591:445056 16699091:346104 16761591:62448 16774091:42504 16776591:6168 16777091:2016 16777191:144 16777211:24
```
