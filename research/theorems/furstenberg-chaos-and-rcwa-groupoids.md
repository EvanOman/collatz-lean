# Stage-2 Certified Dossier #54 — Random Affine Laws, Graph Rigidity and Reversible Arithmetic: Kesten–Goldie Perpetuities, Fourier and Dimension Theory of the Joint Affine Law, Rigidity and Exact Spectra of Collatz Graphs; the Reversible Collatz Group, Open-Path Persistence and Matui Groupoid Homology (Continents 175–176)

> **Epistemic Status:** **`STAGE-2 CERTIFIED WITH ERRATA`** (Stage-1 Wave 127A; cross-model hostile referee certification Wave 150; `0` fatal errors, errata `E1–E7` and minor notes `M1–M10` absorbed; see the Referee Certification Record). These are paper proofs with an exact computational replay. No Lean work (0 lines). `Collatz.Conjecture` ([`Collatz/Statement.lean`](../../Collatz/Statement.lean), frozen SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f`) remains **open**. Nothing here proves or disproves it, and no numerical floor (including $2^{71}$) improves. Both proposed global contradiction engines are **eliminated at Gate 0** (**Tests 202 and 203**, `E6`). Stage-1 autopsy: [`../autopsies/wave127a-c175-furstenberg-chaos-and-c176-rcwa-groupoids.md`](../autopsies/wave127a-c175-furstenberg-chaos-and-c176-rcwa-groupoids.md).
>
> **Prior-art crosswalk (`E1`, `E2`). Read this before citing any C175 analytic result as new.**
> - **[Stage-2 Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md) (C136)** studies the *same* fair and biased affine law (its \(Y_p\), with \(Y=(B+3^BY')/2\), is the \(q=3,\ d=1\) case of \(X\) below). It already certifies:
>   - the Kesten–Goldie tail, including \(C=1/\log(27/16)\) at fairness and the κ equation (Thm 7.1);
>   - full support with no atoms (§7);
>   - the real dimension \(\min(1,H/L)\) and the singular endpoint \(p_1=p_R\) ((8.1));
>   - the real \(L^u\) obstruction and the \(L^2\) cutoff \((3-\sqrt3)/4\) ((8.2));
>   - the uniform logarithmic Fourier decay, in a **stronger** form covering both drift intervals (Thm 9.1);
>   - the fair density in every \(L^u\) with the log-weighted \(\int|\phi|^2\) (Thm 9.2);
>   - the exponential loss factor (§9.3);
>   - the **joint \(\mathbb R\times\mathbb Q_3\) dimension for every bias** (Thm 12.1).
>
>   In this dossier these items are **independent re-proofs**, tagged `[re-proof of D33]`. The same Kesten–Goldie renewal scheme for fair tripling also appears in [Dossier #26](./noisy-collatz-and-skew-product.md).
> - **[Dossier #35](./syracuse-operator-and-bijective-collatz.md) (C138, Test 165)** certifies the reversible map \(f_3\), the bilateral coding, the drifts, the rational cycle equation, the Möbius count of exact-period cycles, the classification of invariant probabilities, and a census through period 600.
>   - The map is Collatz's 1932 permutation; see J. C. Lagarias, *The 3x+1 problem: an overview* (2010).
>   - Its four known cycles and the open orbit of 8 are discussed by J. Simons ([arXiv:2205.10582](https://arxiv.org/abs/2205.10582)).
> - **Wave 50 / Test 39** ([autopsy](../autopsies/wave50-wild-moonshots-and-rewriting.md)) identifies the pure binary shortcut groupoid with the full 2-shift (Cuntz \(\mathcal O_2\), vanishing K-theory, independent of \(d\)). This is the first row of the §176.4 table.
> - **[Dossier #51](./holomorphic-dynamics-and-boolean-coding.md) §170.6** analyzes the loops, cycle codes and small-prime exceptions of \(S_p\), which underlie the six defects of §175.5. **[Dossier #52](./extremal-graphs-and-optimal-stopping-hjb.md)** uses the affine Følner box behind the multiplicity bound of §175.6.
> - **New relative to the repository:**
>   - for C175: the \(q=5\) moving exponent, the certified fractional moments, the \(SL_2\) kick-drift lift, the continuity obstruction, ternary purity and ergodicity, the joint support, the finite-word \(G_\delta\) criterion, and all of §175.5–175.6;
>   - for C176: the open-path persistence law and \(\pi_q\), the carry-free period formula, the extended census and its quintic analogue, all of §176.3, and the joint-groupoid homology and full-group rows of §176.4.
>
> **External dependency map (`[R]`):**
> - **Load-bearing:**
>   - B. Kittle and C. Kogler, *Dimension of contracting on average self-similar measures*, [arXiv:2501.17795](https://arxiv.org/abs/2501.17795), Thm 1.2 (dimension value), with exact dimensionality from D.-J. Feng, *Dimension of invariant measures for affine iterated function systems*, Duke Math. J. 172 (2023) (`E3`). These enter the dimension values of §175.4 only.
>   - The simplicity of Thompson's \(V\) (G. Higman 1974). It is also re-proved inline.
> - **Comparisons only:**
>   - The Kesten–Goldie theorem (H. Kesten, Acta Math. 131 (1973); C. M. Goldie, Ann. Appl. Probab. 1 (1991), Thm 2.3; P. Kevei, [arXiv:1512.07262](https://arxiv.org/abs/1512.07262)). The proof below is self-contained.
>   - Matui, [arXiv:1210.5800](https://arxiv.org/abs/1210.5800) §6.7.1 and Thm 4.16, and [arXiv:0909.1624](https://arxiv.org/abs/0909.1624) Thm 4.14. The homology is re-derived inline.
>   - Atas–Bogomolny–Giraud–Roux, [arXiv:1212.5611](https://arxiv.org/abs/1212.5611), Table I.
>   - The ternary fair-density statement imported from [Dossier #15](./late-landings-and-3adic-renyi-spectrum.md) Thms 15.8 and 15.11 (with T. Tao, [arXiv:1909.03562](https://arxiv.org/abs/1909.03562), Prop. 1.14 as its fine-scale mixing input) is not used in any new proof.
> - **Repository context only (not proof inputs):** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) and [`docs/STATUS.md`](../../docs/STATUS.md), Theorem M (Wave 60 §2), and Tests 59, 64, 76, 93, 116–117, 133, 153 and 188–199, cited for the Theorem M row labels. The rows of Tests 116–117, 133 and 194 carry conditional sub-results or external-review recommendations. **None is used in any proof below.** [Dossier #23](./orbit-height-laws-and-dirichlet-boundary.md) Thm 113.1 (unconditional) supplies the comparison constant \(C_W\).
>
> **Notation crosswalk (`M8`).** \(p_R\) here is \(p_1\) of Dossier #33. \(p_3\) here is the critical \(p_c\) of Dossiers #6 and #15. \(p_0=\log_q 2\) is the contraction boundary.

**Continents 175 and 176 · Two Gate 0 eliminations (Tests 202 and 203)**

[P] **Verdict.** Both proposed global contradiction engines fail. The frozen conjecture remains open. In particular no argument here proves the exclusion of nontrivial cycles, their finiteness or the exclusion of divergence. The two entries are Tests 202 and 203 of [`docs/STATUS.md`](../../docs/STATUS.md) (`E6`: Tests 200 and 201 belong to Continents 173–174).

[P] means a mathematical argument in this report, conditional on any named inputs. [C] marks an exact reproducible finite calculation. [R: source] marks an imported result or benchmark. [H] marks an open question, conjecture or missing implication. There is no claim of kernel verification.

**Reading guide.** [P][C]
- **The fair affine sum** has tail coefficient \(1/\log(27/16)\), finite positive moments below order one, and at fairness a real density in every finite \(L^u\), despite a continuity obstruction. The tail and the density re-prove [Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md).
- **The same-bit real and ternary projections** have an explicit joint dimension, also a re-proof of Dossier #33 Thm 12.1.
- **Spectra.** We isolate 14,904 adjacency levels counting multiplicity.
- **The reversible group** contains Thompson's \(V\), has simple derived group and has only abelian finite images.
- **Homology.** At multiplier three the binary joint groupoid acquires \(C_2\) in *both* positive degrees one and two.
- **The reversible census** finds four ternary cycles and proves large height and period requirements on any further one meeting the sample.

Exact numerical tables, including definitions of their units, are collected at the end.

## Gate 0 · Probe specifications before the permanent results

[P] The frozen target takes \(3x+1\) at odd positive integers and halves even ones. Contract each odd step with the following halving. The skipped even output exceeds one, so reachability of one is unchanged. Use the shortcut \(T_{q,d}\), halving on evens and \((qx+d)/2\) on odds. Use \(3+,3-,3d5,5+\) for \((3,1),(3,-1),(3,5),(5,1)\). On polynomial labels in binary, CF1 divides evens by \(t\) and sends odds to \(((1+t)x+1)/t\). The shifted controls replace 1 by another polynomial with odd label. A bad positive orbit either enters an extra cycle or leaves every finite set, since a repeated value forces a cycle.

[P] **Graph conventions.** On \([1,N]\), \(D_N^+\) is the successor path with doubling chords. Add in-box shortcut edges to the path to get \(G_N^+\) (the even edges already give the doubling chords). Use simple undirected edges. On the prime field, \(S_p\) uses the permutations \(A(x)=x/2,B(x)=(qx+d)/2\), \(p\nmid 2qd\). Keep one edge per source and generator in the undirected multigraph, then erase loops and merge parallels for the simple adjacency spectrum. The prime \(p\) in this notation is distinct from the probability used below. Scaling by \(d^{-1}\) reduces the modular family to offset one.

### Engine 175 · From one anomalous component to stationary or spectral mass

[P] A bad orbit encodes a sequence of nested parity cylinders and a marked path in increasing integer boxes. A period also gives a closed walk in each modular multigraph by using the correct label at every step. Try to force either an atom of mass at least \(c>0\) against cylinder mass at most \(\max(p,1-p)^n\), or \(\epsilon N\) excess levels in some window against a spectral count error \(o(N)\). A more rigid variant tries to produce a nonidentity automorphism or repeated eigenvalue from a cycle. These would be domain-independent contradictions with respectively exponential, linear or exact discrete separation.

[H] Gap 175.1 is the transfer of one marked orbit to positive stationary mass. Gap 175.2 is amplification to a linear spectral discrepancy, or construction of the exact symmetry. Gap 175.3 is a uniform arithmetic test for the ordered positive lift, exploiting constant \(+1\) and integer carries. [P] The first two fail as general implications. Even a full infinite deterministic itinerary has zero Bernoulli mass. A permutation-label closed walk need not commute with either generator. The reflected control has identical entire modular spectra and the same normalized affine law up to reflection. The fusion control has extra cycles despite eventual asymmetry and the verified simple spectra. A negative real exponent can coexist with a genuine affine periodic point.

### Engine 176 · Index and group obstruction

[P] A periodic itinerary yields isotropy in the shift groupoid. An escaping orbit gives an infinite sequence of arrows with marked initial point. Try to create one new independent homology class per disjoint recurrent refinement or crossed scale, giving rank \(\ge j\) after \(j\) refinements against bounded rank, or a nonabelian finite permutation quotient tracking the itinerary against a group with only abelian finite images.

[H] Gap 176.1 is the passage from point arrows to independent compact-open cycles. Gap 176.2 is a faithful intertwiner from shortcut orbits to reversible finite actions. Gap 176.3 is retention of the positive integral section under passage to germs. [P] Periodic shift points already give isotropy of infinite order when all positive homology is zero. The joint groupoid itself is independent of odd \(d\) at fixed multiplier. The reversible permutation is a separate system and has no indicated congruence actions. Adding all odometer arrows also puts every integer in a single orbit. Thus neither rank amplification nor a forced finite quotient follows.

### Exact control gauntlet [P][C]

|Control|Effect on the first engine|Effect on the second|
|---|---|---|
|\(3+\)|Root period two becomes one undirected edge. The all-one formal lift is \(-1\).|Even this periodic root gives nontrivial isotropy with vanishing pure homology.|
|\(3-\)|Periods 3 and 11 at 5 and 17. Negation conjugates the two branch pairs. The martingale and all slope gaps coincide.|The same pure type and exactly the same joint arrows admit extra positive periods.|
|\(3d5\)|Period 27 at 187. Multiplication by 5 conjugates away from the bad modular prime and scales the real sum. Absolute tail amplitude changes.|The same two groupoids up to pure conjugacy and joint equality. No offset marker in the reversible group.|
|\(5+\)|Periods 7 at 13 and 17. The real fair drift reverses. Finite-level simplicity and eventual fusion rigidity persist.|The joint torsion changes to order four at 2. Pure shift homology stays zero.|
|CF1 and shifts|CF1 reaches 1. Polynomial offsets 13, 31 and 35 have periods 3, 4 and 2. The real slopes have no literal ordered-field counterpart.|Pure parity shift persists by contraction in the \(t\)-adic metric. Standard integer odometer identities do not transfer automatically.|
|Two changed arrows|A new high period two preserves all limiting normalized spectral counts at continuity sets and all fixed-window laws.|No continuous binary extension of the edited rule. Off the exceptional starts the original almost-everywhere data persist.|
|Sparse bounded escape|An escaping all-odd ray persists under a change on only \(O(1+\log X)\) labels through \(X\).|Neither an invariant probability carried by the escape nor a clopen cycle is forced.|

[P] For CF1 the odd move is the Gray map \(I+R\) with \(R\) the right shift. On bit length \(k\), odd outputs at times \(0,\ldots,k-1\) would force all positive-index bits zero by the triangular binomial system. Degree must therefore drop off label 1. For any odd offset each parity word has exactly one residue modulo the corresponding binary power, by inverting its branches (also over the polynomial ring). The gate transcript checks all twelve-bit words, with columns multiplier (zero for polynomials), offset, code count, period and orbit.

[P][C] For the swap put \(h=(4^{52}-1)/3,\ z=(4h-1)/3\). Both are odd, \(z>h>2^{71}\), and their original images are \(2^{103},2h\) respectively. Exchange them, giving \(h\leftrightarrow2h\). The construction repeats at exponents \(j\equiv1\bmod3\) by reducing \(4^j\bmod9\). Separately, start at \(h\) and select the unique offset in \(\{1,7\}\) giving an odd next point, leaving offset 1 elsewhere. Every selected step grows by more than \(3/2\). There are only logarithmically many possible edits and the offsets satisfy the bounded \(1\bmod6\) requirement. The replay prints the swap labels and the number of sevens and endpoint after 512 steps.

[P] For horizon \(r\), follow the original path to the first changed site. There are at most \(2^i\) preimages after \(i\) steps and all encountered heights are \(O_r(X)\), giving \(O_r(1+\log X)\) affected starts. Changed edges give rank \(O(1+\log N)\) by summing rank-two updates, hence the same bound for any spectral half-line count by the min-max principle. This does **not** imply preservation of individual gaps, graph symmetry or exact germ groupoids. The unedited inputs are dense in every binary cylinder by the counting estimate, so any continuous extension would be the original one. The edits directly defeat only the claimed density or almost-everywhere transfers. The exact reflected and shifted controls defeat the unedited invariant arguments. Neither engine survives the kill switch. No further global margin is asserted.

[R: Methodology and Status Tests 188–199] We use the earlier ternary Fourier analysis, affine group and Lifshitz edge, and distinguish the peak observable from the sum. Test 165 ([Dossier #35](./syracuse-operator-and-bijective-collatz.md)) also already treats part of the reversible question. The affine law itself is the object of [Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md) (C136). See the prior-art crosswalk above for which results are re-proofs.

## 175.1 · The affine law and the three places

[P] Let \(b_j\) be independent bits of parameter \(p\). Write
\[
 M_b=\begin{pmatrix}q^b/2&bd/2\\0&1\end{pmatrix},\quad
 A=q^b/2,\quad B=bd/2,\qquad
 X=\sum_{n\ge0}B_n\prod_{j<n} A_j.
\]
Here the earlier maps are outermost. Iterating with fresh maps on the left has the same finite-time law from zero by reversal, with no assertion of sample convergence in that order. The constant direction at infinity remains fixed in projective space. Uniqueness statements concern affine probability measures.

[P] For \(q=3,5,\ d=1,\ 0<p\le1\), the real sum is finite almost surely **exactly** for \(p<\log_q 2\). The strong law gives log growth rate \(p\log q-\log2\) of the product. At negative rate the terms are absolutely summable, and at positive rate the infinitely many nonzero terms grow. At zero rate the centered log walk reaches arbitrarily high levels almost surely. Indeed on exit from \((-K,L)\) the upper exit has probability at least \(K/(K+L+c)\) for increment bound \(c\), by bounded stopping and then passage to the limit (a long run ensures a geometric exit bound). Let \(K\to\infty\). Arbitrarily high upcrossings require a one just after a product within one increment of the crossed level. Hence even the terms do not tend to zero. At **\(p=0\)** the sum is zero and does converge. When finite, splitting at the first letter gives \(X\overset d=AX'+B\), \(X'\) independent with the same law. Coupling two initial laws with common bits shrinks their differences to zero, proving uniqueness. When the sum diverges there cannot be a stationary law on the positive ray, by monotone lower comparison starting from zero. For nonzero \(d\) simply multiply the sum by \(d\).

[P] For \(0<p<\log_q2\) the real support at \(d=1\) is the full closed positive ray. Both maps preserve the support forward. From any support point \(x\), apply \(b\) odd branches then \(a\) halvings. The result is
\[
 2^{-a}\left[(q/2)^b(x+1/(q-2))-1/(q-2)\right].
\]
The irrationality of \(\log_2(q/2)\) makes these points dense by rotation, with zero in the closure. Any atom of largest mass would have both inverse images of the same mass by stationarity. The finite set of such atoms would be permuted by halving and thus consist only of zero, impossible under the other branch. This argument works in the other characteristic-zero places as well (2 has infinite multiplicative order).

[P] In \(\mathbb Q_q\) the sum converges for every \(p>0\), since each success gains one valuation and the other branch is isometric. Its law is stationary and unique by the same contraction argument. For \(q=5\) at **place three**, both maps are isometries. Haar on the ring is stationary. At \(d=1,\ 0<p<1\) it is unique on the ring because the permutations modulo every power of 3 generate a transitive group. Indeed their commutator is a translation by a unit and the finite semigroup contains the inverses. The invariant finite probability is uniform by the maximum principle. This differs from the contractive ternary case.

[P] In \(\mathbb Q_2\) it is the **inverse** branches \(2x,(2x-d)/q\), for odd \(d\), that have ratio \(1/2\) and tile the ring. They give a unique stationary law there, with full support for \(0<p<1\). Every depth-\(n\) cylinder is a single radius-\(2^{-n}\) ball with mass \(p^k(1-p)^{n-k}\), \(k\) its number of ones. By the strong law the exact local dimension is \(H(p)/\log2\) for binary entropy in nats. In particular the law is Haar exactly at fairness, continuous singular otherwise in the open interval, and a point mass at the deterministic endpoints. The same coding applied to the shortcut makes these measures invariant and mixing. A forward random choice independent of the input is a different process. At any dyadic point of the ring the wrong branch leaves it with probability at least \(\min(p,1-p)\), and thereafter the norm doubles. Thus no forward stationary affine probability exists for interior bias there.

[P] **Cocycle balance.** In order \(\mathbb R,2,3\), for \(q=3\) the signed log scale means are
\[
 p\log 3-\log2,\qquad\log2,\qquad-p\log3 .
\]
Their sum is zero even before averaging by the rational product formula. The two triangular growth exponents in each place are the signed mean and zero, in decreasing order. Indeed the off-diagonal is a sum of bounded terms times prefix products. Its upper exponential rate is bounded by the maximum of zero and the mean by the strong law, also for suffixes by subtracting two partial sums with uniformly \(o(n)\) errors through time \(n\). Diagonal entries attain this maximum and the determinant gives the other rate. Thus the gaps are the absolute means. Coupling the real and ternary forward sums by the same bits is legitimate. A contracting dyadic inverse limit can share the symbols, but one cannot silently call it a stationary coupling under the three *forward* maps.

### Critical exponent and an explicit implicit-renewal proof

[P] At \(q=3,d=1,p=1/2\), \(m(s)=\mathbb E A^s=(1+3^s)2^{-1-s}\) is strictly convex, \(m(0)=m(1)=1\), and \(m'(0)<0\). The unique positive critical exponent is one. For \(0<s<1\) subadditivity gives \(\mathbb E X^s\le 2^{-1-s}/(1-m(s))\).

[P] The exact Goldie formula in this case is
\[
 \boxed{\lim_{t\to\infty} t\,\Pr(X>t)
 =\frac{\mathbb E[(AX+B)_+-(AX)_+]}{\mathbb E[A\log A]}
 =\frac{1}{3\log3-4\log2}=\frac1{\log(27/16)}.}
\]
Here the right-side \(X\) is independent of the **pair** \((A,B)\). The expectation in the numerator is of a difference, equal to \(1/4\) even though the first moment is infinite. The result is finite and strictly positive. It also implies divergence of every moment of order at least one. [R: Kesten (1973); Goldie (1991), Thm 2.3; compare [Kevei's account of the Kesten–Grincevičius–Goldie theorem](https://arxiv.org/abs/1512.07262).] `[re-proof of D33]` This constant and the general κ equation are already certified in [Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md), Thm 7.1, and the renewal scheme also appears in [Dossier #26](./noisy-collatz-and-skew-product.md). We give the argument to avoid any lattice-convention ambiguity for a two-point law.

[P] Put \(F(x)=e^x\Pr(X>e^x)\), \(g(x)=e^x\Pr(AX\le e^x<AX+B)\). Under the tilted probability multiplying by \(A\), let \(Y=\log A\) have law \(\eta\) and mean \(\mu=m'(1)>0\). Then \(F=g+\eta*F\). The remainder after \(n\) terms is \(e^x\Pr(A_1\cdots A_n X>e^x)\) in the original law, tending to zero. Thus \(F=U*g\), \(U=\sum_{n\ge0}\eta^{*n}\), and \(\int g=\mathbb E B\) by integrating along the random interval.

[P] Here is a direct renewal lemma. \(U\) has uniformly bounded mass on unit intervals by stopping at first entrance and counting later visits using \(\sum_{n\ge0}\Pr_*(Y_1+\cdots+Y_n\le1)<\infty\), an exponential Markov bound since \(\mathbb E_* e^{-\theta Y}<1\) for small \(\theta>0\). Translates \(U(x+\cdot)\) along \(x\to\infty\) therefore have vaguely converging subsequences, by compactness on bounded intervals and diagonal extraction. Any limit \(V\) satisfies \(V=\eta*V\). Iterating \(n\) times shows invariance under translation by \(\log 3\). Indeed \(\eta^{*n}\) and its translate by that step differ in total variation by the largest binomial mass, tending to zero by Stirling, and convolutions against a fixed compact test of \(V\) are uniformly bounded. The original equation now gives period \(\log 2\) as well. The two periods generate a dense group, so \(V\) is constant times Lebesgue measure. To identify the constant integrate \(U-\eta*U=\delta_0\) on \((-\infty,x]\) for \(x>0\), finite by the same exponential bound. This gives \(1=\mathbb E_* U((x-Y,x])\) with signed interval convention. As the limiting measure has no atoms, passage to the subsequence gives constant \(1/\mu\). This proves convergence without subselection.

[P] Average \(F(x+v)\) over \(0\le v\le h\) for any \(h>0\). The corresponding average of \(g\) is continuous with summable suprema on unit intervals, by bounding each by the integral on that interval extended by \(h\), divided by \(h\). The lemma and uniform interval bound imply limit \(\int g/\mu\) for this average, also for the backward average. Monotonicity of \(e^{-x}F(x)\) squeezes \(F(x)\) between the forward average times \(e^{-h}\) and backward average times \(e^h\). Send \(h\downarrow0\).

[R: [Dossier #23](./orbit-height-laws-and-dirichlet-boundary.md), Theorem 113.1] The peak of the fair multiplier walk, \(W=\sup_{n\ge0}\prod_{j<n}A_j\), instead has \(0.83183756852216<C_W<0.83183756852217\). [P] The different observables even admit a useful pathwise comparison. The identity \(B=(A-1/2)/2\) gives \(X=\frac14\sum_{n\ge0}\prod_{j<n} A_j-\frac12\), by shifting the convergent sum. Thus the fair perpetuity measures accumulated exposure across the path. [C] Its coefficient exceeds twice the quoted peak coefficient (`M5`). For a like-for-like comparison, the accumulated exposure \(\sum_n\prod_{j<n}A_j=4X+2\) has tail coefficient \(4C_{\rm KG}\approx7.64\).

### The tail for any contracting nondegenerate bias

[P] The same proof gives a full moving exponent. For either \(q\) and \(d=1,\ 0<p<\log_q2\), there is a unique positive \(\kappa\) with
\[
 p=\frac{2^\kappa-1}{q^\kappa-1},\qquad
 \lim_{t\to\infty}t^\kappa\Pr(X>t)=
 \frac{\mathbb E[(AX+B)^\kappa-(AX)^\kappa]}
 {\kappa\,\mathbb E[A^\kappa\log A]}\in(0,\infty).
\]
Indeed \(m(s)=(1-p+pq^s)2^{-s}\) starts decreasing, is strictly convex and tends to infinity. Below its positive root use subadditivity through order one and Minkowski above one (sum the geometric series of norms with ratio \(m(s)^{1/s}\)). This gives the required moments. The numerator is positive and finite by subadditivity when \(\kappa\le1\), and otherwise by the mean-value bound \(\kappa B(AX+B)^{\kappa-1}\). Replace \(e^x\) as a prefactor by \(e^{\kappa x}\), tilt by \(A^\kappa\), use period \(\log q\) instead of \(\log3\), and integrate \(g\) with \(t^{\kappa-1}dt\), giving the divisor \(\kappa\). The positive tilted drift is \(m'(\kappa)\), and the final squeeze uses \(e^{\pm\kappa h}\). In particular \(\kappa=1\) exactly at \(p=1/(q-1)\), which is one quarter for quintupling. At \(q=3\) the κ equation is Dossier #33 Thm 7.1. The quintic case is new here.

## 175.2 · A certified fractional-moment calculation

[P][C] For the fair ternary law the following are closed rational enclosures, including the entire infinite horizon.

|Order|Lower|Upper|
|---|---:|---:|
|\(1/4\)|1.3532336165904|1.3532336165905|
|\(1/2\)|2.2691611542498|2.2691611542500|
|\(3/4\)|5.5851295380720|5.5851295380722|

[P] **Cancelling the growing part.** Set \(L(t)=\mathbb E e^{-tX}\), using \(L\) locally. The fixed point gives
\[
 L(t)=(L(t/2)+e^{-t/2}L(3t/2))/2,\qquad
 (1-m(s))\mathbb E X^s=\tfrac12\mathbb E[(3X/2+1/2)^s-(3X/2)^s].
\]
For \(0<s<1\), \(x^s\) is proportional to \(\int_0^\infty(1-e^{-tx})t^{-s}\,dt/t\) by scaling, with finite positive proportionality constant. Subtract at the integrand level and normalize by the integral at \(x=1/2\). With \(t=e^v\), \(w(v)=t^{-s}(1-e^{-t/2})\),
\[
 \mathbb E X^s=\frac{\int_{\mathbb R}w(v)L(3t/2)\,dv}
 {(2\cdot2^s-1-3^s)\int_{\mathbb R} w(v)\,dv}.
\]
Both integrands are nonnegative. No density estimate or numerical gamma function is needed.

[P] **Analytic summation error.** For either integrand take the sum over \(v=kh,\ h=\log(2)/3\), as an approximation to its integral divided by \(h\). On \(|\Im v|\le\pi/2\) absolute values are bounded by \(t^{-s}\min(t/2,2)\), now using \(t=e^{\Re v}\). This bound integrates to less than 12 at the three orders. Analyticity in the open strip follows by Laplace integration. Periodize in steps of \(h\), compute the Fourier coefficients by integration on the line and shift contours to the two strip boundaries by taking limits. The \(l\)-th coefficient has modulus at most \((12/h)e^{-\pi^2 |l|/h}\). The periodization converges uniformly on a period and the Fourier series converges absolutely, so evaluating at zero gives an error at most \(24/(h(e^{\pi^2/h}-1))\). Here \(\pi>3.14\), \(\pi^2/h>42\), \(e^{42}>10^{18}\). Truncate to \(-816\le k<816\). The two omitted geometric tails together are at most \(60\cdot2^{-68}\) using \(s,1-s\ge1/4\) and \(1-2^{-1/12}>1/20\). Thus the combined error is below \(2\cdot10^{-16}\) per sum.

[P] **Resolving the infinite recurrence.** Column \(j\) uses \(t=(3^j/2^{\ell_j})2^{k/3}\), \(\ell_j=\lfloor\log_2 3^j\rfloor\). Halving subtracts 3 from the index. Multiplication by \(3/2\) goes to column \(j+1\) and adds \(3(\ell_{j+1}-\ell_j-1)\) to the index. In particular column 1 at the same index is exactly the multiplier needed for column 0. At column \(J=1600\) stop with value 1. The exact transform is thereby replaced by that of the sum before the next fresh tail. For original \(t=2^{k/3}\), after the initial \(3/2\) in the numerator one needs \(J-1\) further successes. Since \(1-e^{-u}\le u^s\), the pointwise error at that argument is bounded by
\[
 30(3t/2)^s \left(\frac{3^s}{2\cdot2^s-1}\right)^{J-1}.
\]
Indeed each geometrically timed success contributes the displayed moment factor by summing the preceding halvings. The script checks \(2\cdot2^s-1-3^s>1/30\) and the factor \(<97/100\). After multiplying by \(w\) and summing this costs at most \(60\cdot1632(97/100)^{1599}<10^{-15}\). This avoids magnifying an absolute error by a huge bare \(t^{-s}\) at the lower boundary.

[P] **Integer errors.** The law program uses floors and certifies radicals by raising neighboring integers to their powers. The table for \(L\) has unit \(2^{-110}\). Below its window return 1, with error at most \(30\sqrt{2^{-271}}\) by the half moment, also for the truncated sum. For \(k\ge27\) set the odd coefficient to zero, with error at most \(e^{-256}<2^{-360}\), so no upper lookup is required. For \(k<-300\) in those columns use coefficient one, with error \(<2^{-99}\).

[P] For the remaining coefficients compute \(e^{-t/2}\) in each index class modulo 3 starting at \(k=-3a+r,\ r=0,1,2\), with \(a=100\) in the recurrence and \(a=272\) for the weights. Use scale \(2^{2a+32}\), seed \(1-t/2\) rounded using a 320-bit lower radical, then square and floor. The seed error is at most \(2^{2-2a}\), since \(t/2<2^{1-a}\), with the radical error below \(2^{-a-320}\) and one unit of rounding. Each square amplifies by at most two and adds one unit. Before final truncation the error at \(t\) is therefore below \(8t\,2^{-a}\), since the starting \(t\ge2^{-a}\). The recurrence coefficients consequently have error below \(2^{-87}\) including final rounding. The within-column recursion multiplies the preceding index error by \(1/2\) and the next-column error by at most \(1/2\). Geometric summation gives added error at most \(2^{-85}\) per column including both floor operations and lower clipping. Thus the total uniform table error for the stopped transform is below \(2^{-74}\). The weights use 410-bit coefficients and 300-bit relative precision on \(2^{-ks/3}\). For \(k<27\) the coefficient error in the weight is at most \(8t^{1-s}2^{-272}+2^{204-410}\), and otherwise at most \(2^{-360}\). Together with the radical error this sums to less than \(10^{-40}\).

[C] The computed weight sum is between 8 and 20. Combining these absolute bounds and dividing by the denominator, the ratio before the radical prefactor differs from its computed rational by less than \(10^{-15}\) (use numerator at most denominator). The transcript's weight rows give \(4s\) and both unnormalized sums, denominator first, floored in units \(10^{-18}\). The computation uses their full integers. The remaining prefactor is bracketed using fourth roots scaled by \(2^{100}\). Logarithms for the tail coefficient and Poisson benchmark use \(2\sum_{j=1,3,\dots,139} y^j/j\), \(y=(x-1)/(x+1)\), adding at most \(3y^{141}\) for \(1\le x\le3\).

## 175.3 · A nontriangular area-preserving transfer

[P] We choose a specific lift. Use the actual branch value as a kick followed by drift,
\[
 y'=y+A_bx+B_b,\qquad x'=x+y'.
\]
Its determinant is one. In coordinates \((x_n,x_{n-1})\) with \(y_n=x_n-x_{n-1}\), the forced recurrence is \(x_{n+1}=(2+A_b)x_n-x_{n-1}+B_b\), with derivative
\[
 D_b=\begin{pmatrix}2+A_b&-1\\1&0\end{pmatrix}\in SL_2(\mathbb R).
\]
It uses the same symbols as the affine sum. This lift need not project its evolving first coordinate to a shortcut orbit. Both matrices are hyperbolic. Powers of either are unbounded. Any finite invariant projective set must consist of eigenlines of each since all other lines have infinite hyperbolic orbit. There is no common eigenline, since the two characteristic equations for the ratio have distinct linear coefficients and constant one. The finite-support law has a finite log norm moment. For every interior bias the top exponent is positive by Furstenberg's criterion [R: H. Furstenberg, *Noncommuting random products*, Trans. AMS 108 (1963); P. Bougerol and J. Lacroix, *Products of Random Matrices with Applications to Schrödinger Operators* (1985)] (`E4`). The criterion is not even needed here: the constructive argument below gives growth at least \(\log2\) directly. The gap is twice that exponent.

[P] A constructive proof gives rational intervals as well. The ratio \(z=x_{n-1}/x_n\) for the derivative evolves by \(z\mapsto(2+A_b-z)^{-1}\), mapping \([0,1/2]\) into itself with Lipschitz constant at most \(1/4\). With the stationary past the logarithmic growth is the mean of \(\log(2+A_b-z)\), at least \(\log2\). To see this directly approximate the past by a fixed number of bits. The averages converge by the strong law on disjoint blocks in each residue class and the uniform error tends to zero by contraction. Starting at either endpoint changes only a summable log error. The two endpoint vectors span, so their common exponent is the operator exponent.

[C] Average both endpoint bounds over every 14-bit past and the current fair bit. At \(q=3\) the result is \([0.936248276086,0.936248276090]\), at \(q=5\) it is \([1.091825936417,1.091825936418]\). For a growth factor \(a/b\) remove \(\log2\) and use the odd series through 49 with \(y=(a-2b)/(a+2b)\in[0,5/13]\). At scale \(2^{88}\), the initial error in \(y\) is at most one unit and for its square at most three units. Each odd-power update adds at most four units to the prior error and division by the index adds at most one. The total error is bounded by \(20000\cdot2^{-88}+3(5/13)^{51}<10^{-18}\). The transfer sees the multiplier through its derivative, so positivity is unchanged on the tripling controls.

## 175.4 · Regularity of the two forward projections

### Exact dimensions and the two singular endpoints

[P] Fix \(q=3,d=1\). Write \(H=-p\log p-(1-p)\log(1-p)\), \(p_0=\log_3 2\), \(L=\log 2-p\log 3\). Let \(p_R,p_3\) be the roots in \((0,p_0)\) of \(H=L\) and \(H=p\log3\), respectively. The first difference increases strictly up to \(p_0<3/4\), changing sign between zero and one half. The function \(H/p\) decreases strictly, and \(H(p_0)<\log 2\). Thus
\[
 0<p_R<1/2<p_3<p_0.
\]
For the real and ternary laws the following are almost sure local dimensions, hence also Hausdorff dimensions of the measures.
\[
 \boxed{D_R=\min(1,H/L)\quad(0<p<p_0),\qquad
 D_3=\min(1,H/(p\log3))\quad(0<p<1).}
\]
[R: Kittle–Kogler, Theorem 1.2, [Dimension of contracting on average self-similar measures](https://arxiv.org/abs/2501.17795), for the dimension value; exact dimensionality from Feng (2023), as noted on p. 2 there (`E3`)] `[re-proof of D33]` The real formula with the same verification is [Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md) (8.1), and \(p_R\) is its \(p_1\). [P] Indeed the finite two-map law on the line is irreducible in dimension one, has distinct fixed points 0 and \(-1\), and has average log scale \(-L<0\). A length-\(n\) word with \(k\) ones at positions \(i_j\) numbered from 1, first letter outermost, gives
\[
 x\longmapsto 2^{-n}(3^k x+C_w),\qquad C_w=\sum_{j=1}^k 3^{j-1}2^{n-i_j}.
\]
For fixed \(k\) the lowest binary valuation yields \(n-i_k\), then subtract its term and repeat. Thus equal-length words give distinct maps, since the slope also specifies \(k\). Random-walk entropy is exactly \(H\). Among lengths at most \(n\), unequal translations differ by at least \(2^{-n}\). Unequal slopes are positive dyadic numbers at most \((3/2)^n\), spaced at least \(2^{-n}\), so their logarithms are spaced at least \(3^{-n}\). This verifies the all-length separation hypothesis, including interleaved expanding steps. The real formula follows.

[R: [Dossier #15](./late-landings-and-3adic-renyi-spectrum.md), Theorems 15.6 and 15.10] [P] With independent gaps \(G_i\) of law \(w_e=p(1-p)^{e-1}\) and \(S_j=\sum_{i\le j}G_i\), the ternary coordinate is exactly \(\sum_{j\ge1}3^{j-1}2^{-S_j}\). This is the law in those theorems, with gap entropy \(H/p\). In detail, if \(f_n\) denotes the discrete mass function modulo \(3^n\), their power-sum rate at \(u>1\) is
\[
 -\lim n^{-1}\log\sum f_n^u=\min\{(u-1)\log3,-\log\textstyle\sum w_e^u\}.
\]
Markov applied to \(f_n(X)^{u-1}\) with \(u\downarrow1\) chosen fixed sufficiently close to 1 gives exponential lower-deviation bounds on \(-\log f_n(X)/n\) below \(D_3\log3\). The opposite bound follows almost surely from \(f_n(X)\ge\prod_{i\le n}w_{G_i}\) and summability of the mass of cells smaller than \(3^{-n}e^{-\epsilon n}\). This explains the dimension input and why it alone does not decide existence of densities.

[P] Ternary support is precisely the units. The first gap produces a unit and the operation of halving sends support into itself. The powers of 2 run through all units modulo \(3^n\) since \(v_3(4^{3^j}-1)=j+1\) by cubing and induction. Both laws are of pure type relative to their additive Haar measures. Each branch preserves null sets in both directions, so each nonzero part in the Lebesgue decomposition would normalize to a stationary law. Uniqueness applies. Moreover a density, if present, is positive almost everywhere on the respective support. In the ternary case its positivity set is forward invariant modulo null sets under halving, hence invariant by preservation of Haar on the units. Ergodicity follows by averaging on each transitive finite quotient. In the real case take a bounded positive-measure subset \(E\) of the positivity set. Its images under \(0^a1^b\) lie in that set modulo null sets. For every \(t>0\) choose \(a,b\to\infty\) with \(2^{-a}(3/2)^b\to t\) by irrational rotation. The image indicators converge in \(L^1\) to that of \(t(E+1)\) by continuity of translation and dilation (approximate by finite interval unions). Integrating over \(t>0\) and using Fubini proves the assertion on the positive ray.

[P] At the two threshold parameters the respective laws are **singular of dimension one**. For a word let \(P_w\) be its probability and \(J_w\) its Haar Jacobian, respectively \(3^k2^{-n}\) and \(3^{-k}\). At the corresponding root \(\log(P_w/J_w)\) is a centered nonconstant bounded-increment iid walk. It crosses every positive level \(B\) almost surely. For instance stop on exit from \((-M,B)\), which has finite mean time by runs of like signs, and use mean zero and bounded overshoot to send \(M\to\infty\). For the prefix-free first crossings, the union of the word images of any bounded set of Haar measure \(V\) has volume at most \(Ve^{-B}\), yet carries at least the original probability of that set by independence of the fresh tail. Let \(B\to\infty\), then exhaust space. This also works when the drift is positive. Thus \(p\le p_R\) gives a singular real law and \(p\ge p_3\) gives a singular ternary law.

[P] **Joint support versus volume.** With the same bits in both coordinates and \(0<p<p_0\), the joint support is \([0,\infty)\times\mathbb Z_3^\times\). In fact take any support point \((x,z)\). Under \(0^a1^b\) its image is
\[
 \left(2^{-a}((3/2)^b(x+1)-1),\quad
       2^{-a}((3/2)^b(z+1)-1)\right).
\]
For \(b\ge n\), any prescribed unit modulo \(3^n\) in the second coordinate can be selected by fixing \(a\) modulo \(2\cdot 3^{n-1}\). With that restriction one can still approximate any positive first coordinate by irrational rotation, with both exponents arbitrarily large. Close the set to include zero. Yet for \(p\ne1/2\) the law is singular for product Haar by the preceding stopping argument, now with Jacobian \(2^{-n}\) and positive mean log likelihood ratio \(\log 2-H\) per bit. In the fair case this last argument has identically zero walk and gives no conclusion. The distinct fair joint singularity result in [Geometry, integer fibres, and dyadic equidistribution of the joint Collatz affine law](https://rstation.ai/problems/collatz/papers/19) is external [R] and unnecessary below.

### A uniform real Fourier estimate and a fair density theorem

[P] For **every** \(0<p<p_0\), writing \(\phi(t)=\mathbb E e^{2\pi i tX}\) for the real transform, we have
\[
 |\phi(t)|\ll_{A,p}(1+\log(1+|t|))^{-A}\qquad(A>0).
\]
At \(p=1/2\) there is a real density \(f\) satisfying
\[
 f\in\bigcap_{1\le u<\infty}L^u(\mathbb R),\qquad
 \int_{\mathbb R}(1+\log(1+|t|))^A |\phi(t)|^2\,dt<\infty\quad(A>0).
\]
`[re-proof of D33]` Both statements are already certified in [Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md), Theorems 9.1 and 9.2. Theorem 9.1 there is stronger, since it covers both drift intervals. The proof below is an independent re-proof. It adapts the reset and clustering method of C161-III ([Dossier #47](./info-geometry-and-tree-groups.md), Theorem 161-III, with its errata on adaptive pairing and ineffective constants) to a real frequency using a deterministic bit clock. The second statement uses an additional integer orthogonality argument. Neither statement assumes any fact about the convergence of integer orbits.

[P] **The phase process.** By symmetry take \(t>0\) large. Let \(K_j\) count successes in the first \(j\) bits and put
\[
 x_j=t3^{K_j}2^{-j-2},\quad D_j=\operatorname{round}(x_j),\quad
 R=\log_2(t/4),\quad \delta=1-p\log_2 3\in(0,1).
\]
Use any fixed tie rule. Call a position large if \(|x_j-D_j|\ge\epsilon=1/12\), and defective if large or \(D_j\) is odd. At a nondefective step with next bit \(b\), \(D_{j+1}=3^bD_j/2\), since the scaled error is at most \(3\epsilon/2<1/2\). At a small odd step the next position is large by the same estimate about a half integer.

Scan positions up to a deterministic horizon. At a small position expose the next bit and advance by one. At a large position take the next two bits as a pair, expose their unordered contents and advance by two (allow the last pair to extend past the horizon). This greedy disjoint pairing is unchanged by swaps of the paired bits because every later tested phase depends only on the intervening counts. Condition on this record and on all bits beyond the scan. In a mixed pair, swapping 01 with 10 changes the total phase in turns by exactly \(x_j\), since the respective translations are \(1/4,1/2\) and their slopes agree. Every start phase is fixed under this conditioning. Averaging the independent orientations bounds \(|\phi(t)|\) by \(\mathbb E\rho^{M}\) with \(\rho=\cos(\pi\epsilon)<1\) and \(M\) the number of mixed pairs at these selected starts. Large starts are selected before testing the next pair. The event of at least \(m\) such starts but fewer than \(p(1-p)m\) successes has probability \(O_p(e^{-c_pm})\), by extending a terminated list with independent dummy trials and using the binomial bound on the first \(m\) trials.

[P] **One block.** Fix \(1<\gamma<1/\delta\), and fix an integer \(b_0\ge1\). If the initial log phase is \(r+O(1)\), then the probability of at most \(b_0\) defects in the next \(\lfloor\gamma r\rfloor\) positions is \(O(r^{-c})\) for some \(c>0\). The estimate is uniform also when the initial log phase differs from \(r\) by at most \(\eta r\), for a sufficiently small fixed \(\eta>0\). To see this, outside probability \(O(r^{-10})\), every interval of length \(l\) in the block has
\[
 \left|(\Delta K)\log_2 3 - (1-\delta)l\right|\le\eta l+C_\eta\log r .
\]
This follows by exponential Markov in both signs and a union bound over intervals. Choose \(\eta\) small enough that \(1-\eta-(\delta+\eta)\gamma>0\), \(1+2\eta<\gamma\) and \(\eta<\delta\). All phases are then exponentially large and all rounded values positive with binary logarithm at most \((1+2\eta)r\).

A nondefective run starting at \(D\) has length at most \(v_2(D)\). With at most \(b_0\) defects there must be a run of length \(\gg_{b_0}r\) starting during the first \((\gamma-1-2\eta)r/3\) positions, and it ends with linearly many positions left. Consider each of the at most \(b_0+1\) possible starts (the initial position or immediately after a defect). They are stopping times. Work conditionally at a start, renumber it zero and count fresh successes by \(K_i\). Write its rounded value \(D=2^v u\) with \(u\) odd and phase \(D+e\). If the run has the stated length, its terminal error is exponentially small since the initial error was multiplied by \(3^{K_i}2^{-i}\). The first defect after it is therefore a small odd step, and the run length is **exactly** \(v\gg r\), determined already at its start.

A subsequent run starts at \(i\) with \(0<i-v=O(r^\alpha)\) and length at least \(r^\beta\) for some \(1/6\le\alpha<\beta\le1/3\) in a fixed finite list. Indeed partition \([1/6,1/3)\) into \(b_0+2\) equal bands. Some band \([\alpha,\beta)\) has no subsequent run length in \([r^\alpha,r^\beta)\), and a subsequent linear run exists. Use the first subsequent run reaching the upper edge. Now \(2^{\lfloor r^\beta\rfloor}\mid D_i\) and
\[
 z=3^{K_i}u-2^{i-v}D_i\quad\text{is odd},\qquad
 0<|z|\le 2^{C r^\alpha}.
\]
Indeed \(|z|\le 2^{i-v}/2+|e|3^{K_i}2^{-v}\), with the second term exponentially small by the interval bound. For any two feasible counts \(k<k'\) differing by at most \(c_0r^\beta\), \(c_0\log_2 3<1/2\), we have \(z'\equiv 3^{k'-k}z\bmod 2^{\lfloor r^\beta\rfloor}\). Size forces equality and hence \(k'-k=O(r^\alpha)\).

Consequently within each interval of length \(c_0r^\beta\) the feasible counts cluster in width \(O(r^\alpha)\). Since \(|K_i-K_v|\le i-v\), only \(O((1+\sqrt r\log r/r^\beta)r^\alpha)\) values of \(K_v\) are compatible within its \(\sqrt r\log r\) window about \(pv\). Given the start, \(K_v\) is binomial, with maximum atom \(O_p(r^{-1/2})\) by Stirling and outside-window probability \(O(r^{-10})\). This bounds the probability by a negative power even after summing over starts and bands. The conditioning was solely at the start, never on the occurrence of the long run. This proves the block claim.

[P] **Iteration.** Put \(a=1-\delta\gamma\), \(r_j=a^jR\). At deterministic times \(n_j=\lceil(R-r_j)/\delta\rceil\) start blocks of length \(\lfloor\gamma r_j\rfloor\) while \(r_j\ge R^{3/4}\). These blocks are disjoint. There are \(\asymp\log R\) of them, and all start radii agree with \(r_j\) within \(\eta r_j\) except with probability \(O(e^{-c\sqrt R})\) by binomial concentration. If at most \(B\log R\) positions are large through the end plus one, there are at most \(2B\log R+1\) defects. At least half the blocks have at most a fixed \(b_0=b_0(B,p,\gamma)\) defects. For any specified half, successive conditioning bounds the probability that their radii are good and defect counts small by \((C R^{-3c/4})^{\Omega(\log R)}\). Summing over \(2^{O(\log R)}\) selections still beats every power of \(R^{-1}\). Otherwise the greedy scan selects at least \(B\log R/2\) pairs since each pair can skip just one position. Taking \(B\) sufficiently large in terms of \(A,p\), the success bound and the factor \(\rho^M\) prove the asserted decay. This selection avoids inferring cancellation from one of two deterministic pairings chosen only after observing the entire path.

[P] **Integer orthogonality at fairness.** At \(t=2^n u\), \(1\le u\le2\),
\[
 \phi(t)=2^{-n}\sum_{k=0}^n\phi(3^k u)\sum_{|w|=n,\,\#1=k}e^{2\pi i u C_w}.
\]
Square by Cauchy–Schwarz over \(k\), bound the tail transform by its supremum in each group and integrate over one full period. Distinctness at fixed \(k\) gives
\[
 \int_{2^n}^{2^{n+1}}|\phi(t)|^2\,dt
 \le(n+1)2^{-n}\sum_k {n\choose k}\sup_{1\le u\le2}|\phi(3^k u)|^2
 \ll_A n^{-A},
\]
by exponential binomial tails for \(k<n/4\) and the Fourier bound elsewhere. Plancherel gives the density and every asserted log weight.

For any interval of length \(r\), condition on the common tail independent of the prefix. For each \(k\), at most \(1+2^n r\) of the distinct integers can work. Thus the probability is at most \((n+1)(r+2^{-n})\). In particular the moving average \(f_n\) over intervals of length \(2^{-n}\) is bounded by \(2(n+1)\). Moreover \(\|f-f_n\|_2^2=O_A(n^{-A})\) by the log weights above frequency \(2^{n/2}\) and the \(O(2^{-n/2})\) multiplier difference below it. Hence Lebesgue measure of \(\{f>4(n+1)\}\) decays faster than any power of \(n^{-1}\). Layer cake together with \(\int f=1\) gives all finite powers.

[P] **An obstruction even in the absolutely continuous range.** The real distribution function satisfies \(F(x)=(1-p)F(2x)\) on \([0,1/2]\), so \(F(x)\asymp x^\sigma\) as \(x\downarrow0\), with \(\sigma=-\log_2(1-p)<2\). More precisely the factor relative to this power is continuous positive and log-periodic there. No density can be bounded if \(p<1/2\). Even on the open ray a continuous density is impossible for \(p\le1/2\), and a \(C^1\) density impossible throughout. Indeed
\[
 F(x)-(1-p)F(2x)=pF((2x-1)/3)
\]
extends by zero on the left of \(1/2\). A continuous density near both \(1/2\) and 1 makes this difference \(o(x-1/2)\) from the right, and a continuously differentiable one makes it \(o((x-1/2)^2)\). These contradict the respective lower bounds.

[R: [Dossier #15](./late-landings-and-3adic-renyi-spectrum.md), Theorems 15.8 and 15.11, whose fair absolute-continuity proof uses the fine-scale mixing estimate of [Tao, Proposition 1.14](https://arxiv.org/abs/1909.03562) as input (`M7`)] In the ternary projection at fairness the density belongs to every \(L^u\), \(1\le u<2\), and fails at 2. Generally a necessary condition for \(L^u\), \(u>1\), is \(3^{u-1}p^u/(1-(1-p)^u)<1\). Indeed expansion into the gap branches and dropping cross terms gives \(\int f^u\ge 3^{u-1}(\sum_e w_e^u)\int f^u\) for a putative density. Equality would require disjoint positive-density sets for all branches, impossible by positivity on the units and overlap of the images for gaps 1 and 3 (their images modulo 9 are respectively \(\{2,8\}\) and \(\{2,5\}\), each lifted without further restriction). For \(p>1/3\) unboundedness follows directly from the all-one prefix, whose image cylinder has Haar mass \(3^{-n}\) and probability at least \(p^n\).

[R: Dossier #15, Part II; D. Leen, [*Tilted 3-adic Syracuse laws: absolute continuity, dimension and the limits of L²*](https://doi.org/10.5281/zenodo.23268832), v1 (2026), abstract; secondary account in [§4.3 here](https://rstation.ai/problems/collatz/papers/154)] The primary source proves a ternary density **at \(p=1/4\) and for every \(p\in[1/2,0.550024]\)** (`E5`; the secondary account's "up through 0.550024" overstates it). This is a literature boundary, not a numerical certificate of this replay. The fair comparison above does not rely on the extension.

[H] The dimension formulas and singular endpoints are exact. Dossier #33 §9.3 records the same quantitative limit for the bias. These arguments do not decide absolute continuity at every full-dimensional parameter. In particular the fair real orthogonality bound at bias would pick up an exponential factor \([2(p^2+(1-p)^2)]^n\), which the logarithmic decay estimate cannot pay. The corresponding ternary uncertainty includes the strip \(0.550024<p<p_3\) flagged in Dossier 15. No assertion of a complete density phase diagram is made.

### Joint local dimension for every contracting bias

[P] [R: the two one-coordinate dimensions above] In the maximum metric on \(\mathbb R\times\mathbb Q_3\), let \(m=\min(L,p\log3)\), \(M=\max(L,p\log3)\). The slower shrinking coordinate has dimension \(d=\min(1,H/m)\) (either one at a tie). For the same-bit joining,
\[
 \boxed{D_{R,3}=\frac{H+(M-m)d}{M}
       =\min(1,H/m)+\frac{(H-m)_+}{M}.}
\]
In particular, although both factors may have full dimension, their joining has dimension strictly less than two whenever \(p\ne1/2\), since \(m+M=\log 2\). `[re-proof of D33]` This formula, for every bias, is [Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md) Theorem 12.1 (its \((h+(f-c_0)d)/f\)). The proof below is an independent re-proof by the same typical-prefix scheme (`E1`).

[P] **Proof.** Write \(Y\) for the random pair and \(Y^{(n)}\) for the independent fresh tail after \(n\) bits. The strong law gives word mass \(\exp(-Hn+o(n))\) and contraction factors \(\exp(-mn+o(n)),\exp(-Mn+o(n))\) almost surely. Fix \(\epsilon>0\) much smaller than \(m,d\), also smaller than \((M-m)/10\) unless the rates tie. Require these three errors to be at most \(\epsilon n\). Choose a bounded set of tail pairs of positive probability on which the marginal mass about the slow coordinate at radius \(s\) lies between \(s^{d+\epsilon}\) and \(s^{d-\epsilon}\) for all sufficiently small \(s\), with a common cutoff. Such a set exists by exact dimensionality. Call a time good if the three bounds hold and its tail belongs to this set. By the pointwise ergodic theorem for the iid shift, almost surely good times have positive asymptotic frequency. Thus successive good times have ratio tending to one.

At a good time, the ball around \(Y\) of radius \(e^{-(M-3\epsilon)n}\) contains images under the actual word of fresh tails whose slow coordinate is within \(s=e^{-(M-m+2\epsilon)n}\) of the sampled one and whose fast coordinate is within \(e^{\epsilon n}\). The fast restriction could lose more than the desired exponentially small mass if applied indiscriminately. Instead, in choosing the good set above take a fixed bounded box of positive mass and require the same lower mass bound for the slow projection of the law **restricted to this box**. This is possible since that submeasure has positive Radon–Nikodym derivative relative to the slow marginal at submeasure-almost every point, and ball ratios tend to this derivative by differentiation on the line or the ternary cylinder martingale. Use the original marginal for the upper bound. On the box the fast restriction is automatic for large \(n\). Independence now gives mass at least
\[
 e^{-(H+\epsilon)n}e^{-(M-m+2\epsilon)(d+\epsilon)n}.
\]

For the converse put \(r=e^{-(M+3\epsilon)n}\) and restrict the code law to the good event at time \(n\), obtaining a submeasure \(\lambda_n\) of the joint law \(\lambda\). Any ball of radius \(2r\) has
\[
 \lambda_n(B)\le C(n+1)e^{-(H-\epsilon)n}
                 e^{-(M-m+\epsilon)(d-\epsilon)n}.
\]
Indeed, fix the count \(k\). The ternary constraint fixes \(C_w\bmod 3^k\) because all ternary tails belong to the ring and \(2r<3^{-k}\) for admissible words. The real coordinate, since its tail is bounded, confines \(C_w\) to an interval of length \(O(3^k+2^n r)=O(3^k)\). Hence only a bounded number of words per count contribute by the earlier decoding argument. For each contributing word choose any good tail hitting the ball. All other contributing tails for the word lie within slow distance \(4r e^{(m+\epsilon)n}\le e^{-(M-m+\epsilon)n}\) of that one. The marginal upper bound and the word probability prove the estimate.

To pass from this restricted bound to full mass at sampled good times, partition the real line into half-open intervals of length \(r\) and the ring into radius-\(r\) balls. For a product cell \(Q\), let \(Q^+\) also include its two adjacent real neighbors at the same ternary address. Balls of radius \(r\) about points of \(Q\) lie inside \(Q^+\). Summing over cells with \(\lambda(Q^+)>e^{\epsilon n}\lambda_n(Q)\) bounds their total good-event probability by \(3e^{-\epsilon n}\). By summability the full ball mass at almost every sampled good time is eventually bounded by \(e^{\epsilon n}\) times the preceding uniform estimate. Interpolate both bounds by monotonicity between successive good times. Let \(\epsilon\downarrow0\) through a countable sequence to obtain the claimed local dimension. This argument covers equal rates without a separation assumption on the two projected laws.


### A finite-word criterion for the residual density question

[P] The following exact test works on both spaces at every nondegenerate contracting bias. It gives a description of the exceptional parameter sets, without claiming a decision after a finite number of tests. Let \(X_n\) be the first \(n\) affine terms and form the probability density \(u_n\) by spreading each value according to normalized Haar on its translate of \([0,1/n]\) in the real case, or \(3^{\lfloor\sqrt n\rfloor}\mathbb Z_3\) in the ternary case. Define
\[
 b_n(p)=\int\min(u_n,1)\,dm .
\]
This uses only finite words. At rational bias it is rational, by sorting rational interval endpoints or grouping by ternary residue. At arbitrary bias it is a continuous piecewise polynomial function of \(p\). Then \(b_n\) converges everywhere in the stated domain. Singularity is exactly \(\lim b_n=0\), so the singular parameter set is a countable intersection of open sets there. Indeed it equals \(\bigcap_{j\ge1}\bigcup_{n\ge j}\{p:b_n(p)<1/j\}\).

[P] For the real case the error in \(L^1\) from replacing the compactly smoothed full law by the smoothed prefix law is at most
\(2 n^s m(s)^n\mathbb E X^s\) for any \(0<s<\min(1,\kappa)\), by translation of the averaging interval and independence of the fresh tail. Here \(m(s)\) denotes the slope moment. For the ternary case it is bounded by twice the probability of fewer than \(\lfloor\sqrt n\rfloor\) ones, tending to zero. If the law has a density the approximate identities converge in \(L^1\), by approximation by continuous compactly supported functions, and \(b_n\) tends to its strictly positive overlap with 1. If the law is singular, take a compact null set of mass above \(1-\epsilon\). Its shrinking neighborhoods have volume tending to zero, and the remaining mass contributes at most \(\epsilon\). Purity proves the dichotomy.

[P] `[re-proof of D33]` There is also a real integrability restriction in every density case ([Dossier #33](./pdiv-matthews-watts-and-adelic-joining.md) (8.2)). For \(u>1\) a finite \(L^u\) norm forces
\[
  2^{u-1}(1-p)^u+(2/3)^{u-1}p^u<1 .
\]
This follows by expanding the density equation and retaining the two individual powers after integrating. The inequality is strict since both branch densities are positive almost everywhere on their common ray. For example \(L^2\) requires \(p>(3-\sqrt3)/4\) throughout the contracting regime. These necessary conditions and the finite-word test leave the explicit biased absolute-continuity question above open.

[C] The law transcript brackets \(p_R,p_3\) by the rows marked threshold, and \(\log_q 2\) by the rows marked critical. For each endpoint in the entropy signs, reduce the arguments of the logarithms to \([1,2]\) by powers of two and use the same odd series with rigorous remainders. The roots lie between adjacent multiples of \(10^{-15}\).

## 175.5 · Automorphisms

### All-prime rigidity of the modular graphs [P][C]

Use vertex automorphisms. Scale the vertex by \(d^{-1}\) so the generators are \(A(x)=x/2\), \(B(x)=(qx+1)/2\), with \(q=3,5\) and \(p\nmid 2qd\). For each source retain both arrows. The undirected multigraph forgets arrow direction, keeping loops and multiplicities. Labels, when retained, distinguish the two generators. The simple shadow deletes loops and merges parallel edges.

**Theorem.** [P][C] All the vertex groups are trivial except in this table. Each entry of order two is cyclic. The order-six entry is the full symmetric group. The last column forgets generator labels but retains directions and multiplicities.

|\((q,p)\)|Simple|Multigraph|Labeled multigraph|Directed|
|---|---:|---:|---:|---:|
|\((3,5)\)|2|1|1|1|
|\((3,23)\)|2|2|1|1|
|\((5,3)\)|6|2|2|1|
|\((5,7)\)|2|2|2|1|

[C] In row order the involutions are \((1\ 4)\), \((1\ 2)(3\ 20)(4\ 8)(5\ 10)(6\ 19)(12\ 15)(16\ 18)\), \((1\ 2)\) for the multigraph at 3, and \((5\ 6)\). For general \(d\) multiply every entry in the permutations by \(d\). In particular the prime 23 exception survives multiplicities. [P] If both labels and directions are retained, there is also a direct proof. A commuting permutation fixes the unique fixed point of \(A\), and the generator commutator is a nonzero translation, transitive on the field.

[P] If parallel edges are themselves objects one can permute, take the semidirect product by the vertex group of the product of symmetric groups on each parallel bundle, separating labels or orientations where retained. Indeed indexing each bundle gives a section by preserving indices. This convention does not separately permute the two ends of a loop. With neither labels nor orientations the kernel is generally \(C_2^2\), from the two pairs below. At \((5,3)\) it is \(S_3\), and at \((3,5),(5,7)\) it is \(S_3\times C_2^{(p-3)/2}\). In the first case \(A\) is a reflection and \(B\) a 3-cycle. In the latter two cases \(B\) is a reflection, one of its transpositions sharing one \(A\)-edge. These exhaust coincidences because a transposition within one permutation requires multiplier \(-1\), and overlaps between permutations solve \(Ax=Bx\) or \(Ax=B^{-1}x\). In the directed unlabeled case the unique double arrow contributes \(C_2\).

#### Proof by propagation of a fixed interval

[P] We will force the full closed radius-one balls around a progression of centers, pointwise. All distances are in the simple graph. Write \(B_k(v)\) for a closed ball. Reachability in at most \(k\) letters of \(A,A^{-1},B,B^{-1}\) computes it exactly, even through collapses of edges. Thus the image of a ball computed formally in rational affine forms under specialization and good reduction is exactly the new ball. One inclusion follows by projecting words and the other by reading a word for every path. Equality of distances before and after projection is unnecessary.

**The six defects.** [P][C] (The loops and small-prime exceptions of \(S_p\) are analysed in [Dossier #51](./holomorphic-dynamics-and-boolean-coding.md) §170.6.) First take \(p>300\), setting aside the extra primes listed in the certificate. The vertices of degree 2 are \(0,-1/(q-2)\), from the loops. The degree-3 vertices in the indicated order form two adjacent pairs
\[
 (-1/(q-1),-1/(2(q-1))),\qquad(-2/(q-4),-1/(q-4)).
\]
These are the two overlaps just solved, with all six vertices distinct. All other vertices have degree 4. Their reduced exceptional configuration is verified by rational balls. For the rows of degree 2 and columns of degree 3, the distance arrays, with a star for distances beyond 2 and 4 respectively, are
\[
 q=3:\ \begin{pmatrix} *&*&*&2\\1&2&*&*\end{pmatrix},
 \qquad q=5:\ \begin{pmatrix}4&*&*&4\\ *&*&*&*\end{pmatrix}.
\]
Among the four columns the only edges pair columns 1 and 2, and 3 and 4. This pins every defect when \(q=3\). Even at 5, the two loops and the set of two double edges are recognizable, so every simple automorphism preserves the weighted adjacency \(M=A+A^{-1}+B+B^{-1}\) in permutation-matrix notation. From 0 the length-six weighted walk counts to columns 4 and 1 are 20 and 21 over the rationals and remain distinct after the exclusions. Thus those columns, and then their partners, are fixed.

[C] For the arrays, exclude prime divisors of every nonzero cross-difference between a ball point and a defect. For the count difference, each rational walk endpoint equal to neither or just one target can gain incidences on reduction. Add its multiplicity with the appropriate sign at every prime dividing a nonzero cross-difference to that target. Exclude primes where the corrected difference vanishes. This tests every possible new equality, including collisions between several rational points at once.

**Two finite implications.** [P][C] Let \(H=4q\). The certificate proves both of the following statements.

1. Fixing the defects pointwise forces the balls \(B_1(i/H)\) pointwise for \(-6\le i\le 5\).
2. For **every** \(t\in\mathbb F_p\), fixing \(B_1(t-j/H)\) pointwise for \(1\le j\le12\) forces \(B_1(t)\) pointwise.

[P] Apply the second statement first at \(6/H\), then at \(7/H\), and so on. The centers alone cover the whole field. The uniform quantifier in the second statement is essential. Proving it only for a generic affine parameter would leave gaps in the progression.

**How the implications are proved.** [P][C] The checker represents an affine expression by \((a,b,c)\) for \((at+b)/c\). For each implication it finds a short list of additional vertices to fix and verifies that list independently. At each step \(v\) is known fixed and \(x\) is a proposed new fixed neighbor. An alternative neighbor already fixed cannot be the image of a distinct \(x\), by injectivity. Each other alternative \(y\) is distinguished by a known fixed \(w\) which lies in just one of the balls of some common radius \(k\le3\) about \(x,y\), initially computed formally. The check accounts for every alternative and verifies inclusion of all required final targets. If \(x\) specializes to \(v\), to a fixed point, or to the alternative being considered, that coincidence is harmless.

[P] A formal witness could fail if the opposite ball gains \(w\). Equating each of its entries to \(w\) gives \(At=B\) with integer coefficients, not both zero. The checker verifies that no prime above 300 divides both. A constant nonzero discrepancy cannot vanish there. Otherwise any failure must be at the reduction of the specific fraction \(h/d'=B/A\) in lowest terms. If \(p\mid d'\) the equation has no solution. Check each such rational parameter separately for the pair in question. This also handles several simultaneous failures, without a generic-position assumption. In the first implication all comparisons are rational from the outset.

[P] For a rational comparison take the current fixed set \(K\) at that parameter. After handling coincidences, seek witnesses in \(K\) belonging to just one ball of radius \(k\le5\). For each such witness \(a/b\), an exceptional prime must divide
\[
 \prod_{u/v\ \text{in the opposite ball}}(av-bu).
\]
All factors are nonzero. Take the gcd over witnesses at the first successful radius and, if needed and available, the next radius. Strip all primes at most 300. The remaining prime divisors are completely enumerated by factoring the gcd against individual factors of one defining product. For each possible prime, specialize the **whole** comparison. Either there is a harmless coincidence, the weighted walks from the two vertices to a fixed vertex differ at some length at most 7, or the diagonal entries of \(M^{12}\) differ. The last test uses squared norms of the length-six rows by symmetry. Each test is invariant under every simple automorphism once the defect configuration has been established. No probability of successful separation is used.

[C] The remaining primes, including all admissible ones through 300, are handled directly. Starting with vertex degrees, refine each color by the multiset of neighbor colors. On stabilization enumerate color-preserving bijections, rejecting a partial bijection exactly when it fails an adjacency or nonadjacency test. Every automorphism passes all the prunings. Test each survivor against the directed and undirected multiplicities and the two separate generator multisets. In the modular rigidity transcript, counts after each multiplier give seed and propagation list lengths, pair comparisons, specialized rational cases of the second implication, residual prime comparisons, and direct prime count followed by extra primes. Exception rows give \(q,p\) and the four orders above. Indented rows give the three multiplicity-preservation flags in table order followed by the images of \(0,\ldots,p-1\) for every nonidentity simple automorphism.

### Rigidity of all path augmentations [P][C]

The order of the vertex automorphism group of the **simple undirected** fusion graph is one except at these sizes. The bound 11 for simultaneous asymmetry is best possible.

|Graph|Order 2|Order 4 (Klein)|Order 6 (symmetric on three letters)|
|---|---|---|---|
|Dyadic|2, 3, 4, 5, 6|–|–|
|3+|2, 3, 4, 5, 7, 8|–|–|
|3−|2, 3, 4, 5, 6, 7|–|–|
|3d5|2, 3, 5, 8, 10|4|–|
|5+|2, 5|4|3|
|CF1|2, 3, 4, 5, 6, 7|–|–|

**Anchoring the integer families.** [P][C] Every edge in increasing order is an application of \(P(x)=x+1\), \(D(x)=2x\), or \(B(x)=(qx+d)/2\) on odd inputs, omitting the last map in the dyadic case. A sorted triangle solves \(J(I(x))=K(x)\) for three such maps. No identity occurs. Matching slopes would require a translation factor and then the intercepts disagree. For the three maps with numerators \((ux+v,rx+s,wx+t)\) over 2, respectively in order \(I,J,K\), solve
\[
(ur-2w)x=2t-2s-rv .
\]
Retaining positive integral, admissible, strictly increasing triples gives maximum vertex at most 16 in all cases. Thus for \(N\ge32\) the triangle vertices form a fixed invariant set, with the same closed one-neighborhood as at 32. This last bound follows by checking the two possible increasing chords at those vertices. On its induced graph color the set separately from its complement, then refine by (old color, multiset of neighbor colors) until stable. Each of 1 through 5 has singleton color [C]. Every automorphism preserves these colors by induction.

**Propagation.** [P] Suppose the first \(x-1\) vertices are fixed, \(6\le x\le N\). An even \(x\) is the unique remaining common neighbor of \(x-1,x/2\). The only alternative at the latter would be \(B(x/2)>x\), strictly below both \(2(x-1)\) and \(B(x-1)\). For odd \(x\) the only alternative at \(x-1\) is \(2x-2\). If present, \(x+1\) is also present, giving a common neighbor outside the prefix of \(x\) and the fixed \((x+1)/2\). But the following two lists of possible neighbors outside the prefix are disjoint.
\[
\begin{array}{ll}
(x+1)/2:& x+1,\ (qx+q+2d)/4,\\
2x-2:&2x-3,\ 2x-1,\ 4x-4,\ (4x-4-d)/q .
\end{array}
\]
Delete the branch terms for the dyadic case and delete values below \(x\). Both entries on top are below \(2x-3\) for \(x\ge7\). The last lower entry is below \(x\) for \(q=5\). For tripling, equality with it requires \(x=7+d\) or \(7x=25+10d\), neither an odd integer at least 7 for the offsets used. This proves induction, including the right endpoint.

**CF1.** [P][C] Put \(g(x)=x\mathbin{\rm xor}\lfloor x/2\rfloor\). In every shell \([H,2H)\), \(H\ge32\) dyadic, displacements of \(g,g^2\) are at least 6 and 2 respectively. Indeed \(g^2(x)=x\mathbin{\rm xor}\lfloor x/4\rfloor\). Truncation to the leading six bits commutes with each map, and the two minima on those bits are 6 and 2. Thus no triangle lies in such a shell. A single Gray edge cannot close two path steps. Two Gray edges must compose by injectivity, and cannot close one path step. Three would give a directed 3-cycle, impossible since the Gray map has power-of-two order on bounded words by repeated squaring. Between shells only adjacent shells meet, via a matching of doubling edges and the single boundary path edge. Hence a crossing triangle at boundary \(H\) uses \(H-1,H\) and either \(H/2\) or \(2H-2\). Only the former works for \(H\ge32\), since the latter would require a chord between two even labels in one shell.

[P][C] Counting the remaining triangles through 31 shows the vertices on at least three triangles are precisely 4 and 7 for \(N\ge112\). The later crossing triangles put each new power of two on at most two triangles. Their addition does not change the marked pair. Its closed radius-four ball stabilizes by 112, since at each of four expansions the doubled maximum is at most 112 and within-shell moves are bounded by twice the source. Refinement as above separates all 51 vertices of this ball, including 1 through 31.

[P] Given the fixed lower shells through \(H-1\), each even \(2m\) present in the next shell is the only neighbor of \(m\) outside the fixed prefix, except that \(H-1\) can also meet the already identified \(H\). Process \(m=H/2\) first. For \(H<x<2H-1\) odd with \(x+1\le N\), its neighbors among fixed shell evens contain the pair \(x-1,x+1\), the only consecutive pair because a possible extra Gray neighbor is at distance at least 6. The unpaired odd endpoint, if present, is unique. For the full shell that endpoint is \(2H-1\), with neighbors \(H,2H-2\) among its evens. No label in a higher shell has two such neighbors, since the boundary path lands on an odd lower label and the only other crossing edges are doubling edges. In a truncated shell there are no higher labels. This determines all odd labels too, completing induction.

**Finite certificate.** [C] In the fusion transcript each header gives family, stabilization size, marked set, radius, ball size, ball maximum, number of final colors and forced prefix length. The remaining rows list size and every nonidentity permutation in disjoint cycles. For every smaller size the checker refines the entire graph starting unmarked, then tests all permutations within final classes against all neighbor sets. This is exhaustive because refinement never separates automorphic vertices.

## 175.6 · Multiplicity, level isolation and spacing

### An all-prime multiplicity bound

[P] For fixed \(q=3,5\), any single eigenvalue of the simple or permutation-weighted adjacency has multiplicity \(O_q(p/\log p)\), uniformly in the eigenvalue and unit offset. This does not assert simplicity at all large primes.

**Proof.** (The affine Følner box is the one of [Dossier #52](./extremal-graphs-and-optimal-stopping-hjb.md).) Normalize the offset. In the rational affine group write \(g=(t,a)\) for \(x\mapsto ax+t\). Use a finite set \(F\) of maps with slopes \(2^i q^j,\ 1\le i,j\le l\) and translations \(0,\ldots,R^2-1\), \(R=(2q)^l\). Let \(I\) omit the two outer rows and columns in the exponent box and translations within \(R\) of either end. Then \(|I|/|F|=1-O(1/l)\). Right multiplication by any of the four letters sends \(I\) into \(F\), because the translation increments are \(0,a/2,-a/q\), integers of modulus at most \(R\).

For \(p>R^2\) all maps remain distinct after reduction. At all but \(\le\binom{|F|}2\) base points \(x\), the labels \(g^{-1}x,\ g\in F\), are distinct, since each equality of different affine maps costs at most one point. The four neighbors at an interior label are precisely the four right translates, and distinct from one another and that label. On this patch the \(|I|\) eigenvector equations are independent even allowing arbitrary real eigenvalue. Order affine maps lexicographically by slope and then translation. Left multiplication preserves this order because slopes are positive. Each equation has the same maximal letter in its support (include identity if its coefficient is nonzero), translated on the left by its row label \(g\). Those leading positions are distinct. Thus the restrictions of the eigenspace have dimension at most \(|F|-|I|\).

Let \(P\) be the orthogonal projection onto the eigenspace. The sum of its diagonal on the patch is at most the dimension of the restrictions since the compression is a positive contraction with that rank bound. Sum over \(x\), allowing the trivial bound \(|F|\) at each bad point, even counting repetitions. Each map is a permutation so
\[
 \operatorname{rank}P/p\le1-|I|/|F|+\binom{|F|}2/p.
\]
Take \(l=\lfloor\log p/(8\log(2q))\rfloor\) for sufficiently large \(p\). The error term is \(O(l^4p^{-1/2})\). This proves the claim and identifies explicitly where the affine geometry controls multiplicities.

### Exact squarefreeness tests

[C] For each multiplier there are 53 admissible primes through 257, including 3 at multiplier five. On the simple shadows **every spectrum is simple except \(q=5,p=3\)**, which is \(K_3\) with characteristic polynomial \((X-2)(X+1)^2\). Each of the five fusion families at each of 64, 128 and 256 has simple spectrum. The prime 23 automorphism at tripling is thus consistent with distinct eigenvalues. [P] Indeed on a real symmetric matrix with simple spectrum every commuting permutation acts by signs on the real eigenlines, so its group need only be elementary abelian of exponent two. [H] Eventual simplicity remains undecided.

[P][C] Each of the coarse and refined spectral files uses three lines per matrix. The header is family, multiplier (zero for CF1), offset, order \(n\), recurrence length, degree of the modular gcd. The next line is the characteristic polynomial in descending order reduced from \(\mathbb Z[X]\) modulo the prime 65521, verified prime by trial division. At the triangle the program records the shorter minimal polynomial and gcd flag \(-1\) instead. The third line gives the ordered integer centers for the eigenvalue intervals described below.

[P] To certify the polynomial, form \(s_i=w^\top A^iw,\ 0\le i<2n\) by sparse multiplication in the field with a deterministic vector. A Berlekamp–Massey update searches for a monic recurrence. Its general correctness need not be assumed. In every full-length case the search exhibits a scalar residual sequence \(w^\top A^i P(A)w\) with its first \(n-1\) entries zero and next entry nonzero, checked directly upon reaching length \(n\). This is impossible if the original sequence satisfies a recurrence of smaller order, since a polynomial filter preserves such a recurrence. The final candidate of degree \(n\) has its first \(n\) residuals zero by direct check, hence all zero by Cayley–Hamilton applied to that residual sequence. Subtracting the monic characteristic polynomial therefore gives zero by minimality. Euclidean division against the derivative returns gcd degree zero. A repeated root in characteristic zero would force zero discriminant and so could not give this reduction. This covers the complete requested interval through 199 with room to spare.

### Certified Householder and inertia errors

[P][C] Let \(Q=2^{58}\), \(u=1/Q\). For every coarse center \(c_i\) the corresponding eigenvalue belongs to
\[
                 [(c_i-2^{19})/Q,(c_i+2^{19})/Q].
\]
Intervals for different levels are disjoint by direct integer tests. The triangle's repeated level is known exactly. (`M4`: this forward error analysis is not load-bearing. The certified intervals are the exact-polynomial isolations below, which the Stage-2 referee re-verified independently.) The method uses fixed-point integers, with a signed 128-bit intermediate type in the C11 implementation. All errors below are deterministic.

[P] **Tridiagonalization.** Initially \(\|A\|_2\le5\) by degree. Work by induction assuming norm \(<6\). On a trailing column \(x\ne0\) let \(b\) be the norm rounded down to a multiple of \(u\) with sign opposite the first component. The exact reflector in \(v=x-be_1\) maps \(x\) within \(2u\) of \(be_1\), since the residual norm is \(|\|x\|^2-b^2|/\|v\|\) and \(\|v\|\ge\|x\|\). For zero columns do nothing. Scale \(v\) by powers of two until its leading absolute value is at least one. Its norm then lies in \([1,12)\), since the unscaled norm is below 12, and prior to any final doubling the rounded norm of \(x\) is within one unit of its true norm and the leading entry dominates. More explicitly the ratio of the original norm of \(v\) to \(|v_1|\) is at most \(1+\|x\|/|b|\le3\). Normalize with the floored norm and truncate each component. The resulting vector \(z\) differs from the unit direction by at most \(18u\) in Euclidean norm, using \(\sqrt{257}<17\). Consequently \(I-2zz^\top\) differs in norm from the exact reflector by at most \(73u\), so conjugating the trailing block \(D\) costs at most \(880u\).

The actual update forms \(w=Dz,\ c=z^\top w,\ w'=2(w-cz)\) and subtracts \(zw'^\top+w'z^\top\). Truncating the matrix-vector product costs at most \(17u\). The scalar error is at most \(19u\), and the total \(w'\) error including the truncated scalar-times-vector product is at most \(110u\). The outer terms thus cost at most \(221u\) plus at most \(257u\) in final entrywise truncation by Frobenius norm. The column replacement adds at most \(2u\). Hence \(1400u\) per step suffices. Induction with at most 256 steps keeps the norm below 6. These same bounds justify integer ranges. Scaled scalars fit signed 64 bits (magnitude below \(32Q\)), products and norm squares fit signed 128 bits (below \(2^{11}Q^2\)), and dot-product partial sums satisfy the same bound by Cauchy–Schwarz. Modular products are below \(2^{32}\) with sums in 64 bits where needed.

[P] **Inertia.** At shift \(t\) in integer units, use pivots \(x_1=d_1-t,\ x_i=d_i-t-\operatorname{trunc}(b_{i-1}^2/x_{i-1})\). Replace any zero by 1. These are exact nonzero elimination pivots for a tridiagonal matrix perturbed on the diagonal by at most two integer units, since each remainder can be put on that row. The largest quotient fits the intermediate type even at divisor one. Completing squares gives its strict below-shift count by the number of negative pivots. Thus each comparison locates every ordered level to the correct side up to \(2u\) by the variational bound on eigenvalues. Perturbations need not be the same across queries. In bisection the count is clamped to the current rank range, which simply routes each active index by its own comparison. Starting at \(\pm6\) and ending at width at most \(4096u\), the total center error is bounded by \((256\cdot1400+2+2048)u<2^{19}u\).

### Recovering the integer polynomials and refining to radius \(2^{-72}\)

[P][C] The replay additionally computes **all integer coefficients**, recorded by graph type, multiplier, offset and order followed by the coefficients in descending powers. Each nonexceptional graph uses \(\lfloor(2n+1)/15\rfloor+1\) distinct successful primes in \((2^{15},65521]\), using the same full-length witness test as above. Pairwise invertibility is checked as part of Chinese remaindering. The coefficient of degree \(n-j\) is the signed sum of principal minors of order \(j\) by determinant expansion. Each has absolute value at most \(5^{j/2}\) by the row-norm bound. Consequently each coefficient has modulus at most \((1+\sqrt5)^n<4^n\). The verified modulus exceeds \(2\cdot4^n\), proving uniqueness of the centered reconstruction. For the triangle the polynomial is entered directly from the analytic factorization.

[P][C] A second isolation proof is independent of the forward error estimates of tridiagonalization. At each coarse center \(c\), take \((c\pm4096)/2^{58}\). Evaluate the reconstructed polynomial by Horner with each multiplication rounded down to units \(2^{-1024}\). As \(|x|<6\), the accumulated error in these units is bounded by \(1+6+\dots+6^{257}<2^{700}\). The recorded integer computation tests strict sign margins greater than \(2^{700}\) in those units. Each pair has opposite signs and the intervals are disjoint, so degree counts every root exactly once. Use a secant step from the two computed endpoint values, rounded down to a center \(y/2^{86}\). The proof needs no accuracy assumption on the secant step. It tests strict containment and the same opposite signs at
\[
              \boxed{(y-2^{14})/2^{86},\quad (y+2^{14})/2^{86}} .
\]
The third line of each refined record stores those \(y\)'s, with the exact triangle values substituted in that record. All statistics use these tighter intervals.

### Bulk, edge and small spacings

[P][C] For increasing levels let \(g_i=\lambda_{i+1}-\lambda_i\), \(r_i=\min(g_i,g_{i+1})/\max(g_i,g_{i+1})\). The spacing rows omit the exceptional triangle, for which the only ratio is zero. Use the two endpoints of each gap (center difference plus or minus \(2^{15}\) in integer units), bounding the minimum below and maximum above, then reversing for the upper ratio, capped at 1. Round each ratio outward at scale \(10^{10}\) and then its mean. Each row gives graph identifier, number of ratios, lower and upper scaled mean, number of gaps, then counts of \(s=g/\bar g\) strictly below \(1/20,1/10,1/5,1/2\), respectively. Here \(\bar g\) is the span divided by gap count in that segment. Cross multiplication checks that every cutoff is unambiguous. This is a global rescaling within each segment, without local density unfolding.

[C] Pooling weights each observation equally, never forming differences across samples. Modular pools use all primes from 53 to 257. The bulk removes \(\lfloor n/10\rfloor\) levels at either end. The edge pool combines the two removed segments measured separately. The ternary fusion pool combines the three requested sizes for offset one.

|Pool|Mean ratio, outward|Gaps below one tenth of mean|
|---|---|---:|
|Tripling, all|[0.5159209823, 0.5159209825]|60 / 5970|
|Tripling, bulk|[0.5198261001, 0.5198261003]|36 / 4808|
|Tripling, edges|[0.4959612780, 0.4959612782]|29 / 1082|
|Quintupling, all|[0.5151873819, 0.5151873821]|73 / 5970|
|Quintupling, bulk|[0.5179086587, 0.5179086589]|48 / 4808|
|Quintupling, edges|[0.5026958028, 0.5026958030]|27 / 1082|
|Ternary fusion|[0.5022271894, 0.5022271896]|5 / 445|

[P] Independent exponential gaps give ratio CDF \(2r/(1+r)\) on \([0,1]\) by integrating one exponential against the other, hence mean \(2\log2-1\). Their unit-mean spacing CDF at \(1/10\) exceeds \(9/100\) by \(e^{1/10}>1+1/10\). [R: [Atas et al., Table I](https://arxiv.org/abs/1212.5611)] The conventional numerical GOE comparison is \(0.5307\), distinct from the three-level surmise. [C] Every pooled ratio above is strictly closer to that decimal than to the Poisson value, and the fraction of small bulk gaps is below \(1/90\) for both multipliers. The edge pools are excluded: their fractions are 29/1082 and 27/1082 (`M3`). The latter comparison concerns the empirical normalization actually used. It is not a probability test assuming that neighboring gaps are independent. The smaller edge ratios and greater relative frequency of small gaps there are finite observations.

[R: C168 ([Dossier #49](./permuton-braids-and-free-prob-connes.md)), Theorem 168.4] For the affine limiting adjacency measure at the upper edge, \(E(\epsilon)=\exp(-\Theta_q(\epsilon^{-1/2}))\), with reflection at the lower edge. [P] For fixed moments the modular limit sees rational group identities since every other bounded word fixes at most one field point for all sufficiently large primes. Simplification affects only a bounded number of edges. Thus the edge estimate controls macroscopic counts at continuity points in the limit. Deleting both edge strips changes the full mean ratio by \(O(E(\epsilon))\) in the large-prime limit since each removed index touches at most three ratios and ratios lie in \([0,1]\). It supplies no individual bulk spacing estimate. Even weak convergence to exactly that same measure permits doubling each quantile into a nearly coincident pair, making typical ratios arbitrarily small (perturb into distinct ordered centers first). [H] The data support short-gap suppression in these finite samples. A GOE limit, a limiting repulsion exponent and the behavior at a moving Lifshitz scale are not proved.

## 176.1 · Reversible prime exchange and counts of orbit segments

[R: Wave 118A, C138, Test 165, Theorems 138.1–3 ([Dossier #35](./syracuse-operator-and-bijective-collatz.md)); Collatz's 1932 permutation, see Lagarias (2010); J. Simons, [arXiv:2205.10582](https://arxiv.org/abs/2205.10582)] This part has substantial precedent. The canonical map, both divergence formulas for the drift, the bilateral coding, the rational cycle equation, the Möbius count of exact-period cycles, the classification of invariant probabilities and a census through period 600 already occur there (`E2`). We recall them with proofs to distinguish the additional results here, in particular the asymptotic number of open paths through an interval, its persistence constant, and the polynomial period formula.

### Directions of continuity and the two positive drifts

[P] Take \(q=3,5\), \(2^b=2(q-1)\), and pairs
\[
 (m_0,r_0)=(2,0),\qquad (m_i,r_i)=(2^b,2i-1)\quad(1\le i<q).
\]
Set \(f_q(m_i k+r_i)=qk+i\). At 3 these are precisely the requested formulas, including the signs of both odd offsets. At 5 this is our choice of analogue, keeping the entire even class and splitting the odd class evenly into four leaves. Merely replacing 3 with 5 in the original numerators fails integrality. Each source and each destination partition is exhaustive and disjoint. The inverse sends \(qk+i\) to \(m_i k+r_i\), hence at 3 the three outputs are \(2k,4k+1,4k+3\). Both maps preserve nonnegativity, fix 0 and commute with negation (pair \(i\) with \(q-i\) on odd inputs). This proves bijectivity on the integers and on the positive integers.

[P] On \(\mathbb Z_2\), each forward leaf maps bijectively onto the whole space since \(q\) is a unit. On \(\mathbb Z_q\), each inverse leaf does the same since \(m_i\) is a unit. Neither map extends continuously to the other single place, since the competing affine formulas would agree there by density of each progression. On \(\mathbb Z_2\times\mathbb Z_q\) the forward formula reads the binary coordinate to choose its leaf and applies the same affine function to both coordinates. Its inverse reads the other coordinate. Write the code \((i_j)_{j\in\mathbb Z}\) using the leaf at time \(j\). A length-\(k\) future fixes one binary cylinder of modulus \(\prod m_{i_j}\) by composing the inverse branches. A length-\(k\) past independently fixes a \(q\)-adic cylinder of modulus \(q^k\) by composing forward branches. Nesting gives a homeomorphism to the bilateral full shift. The one-sided codings give the individual full shifts, using branch symbols, since the single parity bit does not itself distinguish odd leaves.

[P] Forward binary Haar and backward \(q\)-adic Haar give iid symbols with respective laws \(\alpha_i=1/m_i\) and \(\beta_i=1/q\). They are mixing, by independence of separated cylinders and approximation by finite cylinders. On the product all invariant probabilities correspond to stationary symbol processes, and ergodicity is exactly shift ergodicity. In particular the only invariant law with the specified Haar marginal at either place is its bilateral Bernoulli extension, since one stationary half determines all finite intervals. Product Haar instead has the independent halves with different laws. Translating its index split gives weak convergence toward the corresponding Bernoulli law in each time direction. For \(s_i=\log(q/m_i)=\log(\alpha_i/\beta_i)\),
\[
 \mu_+=\sum\alpha_i s_i=D(\alpha\Vert\beta),\qquad
 \mu_-=-\sum\beta_i s_i=D(\beta\Vert\alpha).
\]
Both are strictly positive by strict concavity of log. At 3 they are \(\tfrac12\log(9/8),\tfrac13\log(32/27)\), at 5 they are \(\log(5/4),\tfrac15\log(2^{13}/5^5)\). For fixed \(k\), the mean of \(\log(f_q^{\pm k}(n)/n)\) over \([1,N]\) is \(k\mu_\pm+O_k(\log(2N)/N)\). Indeed each word occurs on a single progression, where the log ratio differs from the log slope by \(O_k(1/n)\). The experiments use different sampling laws. Under one stationary law the two signed expectations cancel.

[P] On the integers every orbit is a cycle or a doubly infinite simple chain. On the latter, absolute values go to infinity in both directions because bounded intervals are finite. Every invariant probability is a mixture of uniform cycle measures, as mass is constant along an orbit. Ergodic probabilities are exactly the individual cycle measures. The permutation has infinite order since \(f_q^k(2^k)=q^k\). This alone gives no infinite orbit.

[P] For a based word of length \(k>0\) put \(M_0=1,A_0=0\) and recursively
\[
 M_{j+1}=m_iM_j,\qquad A_{j+1}=qA_j+(m_i i-qr_i)M_j,\quad i=i_j .
\]
Then \(f_q^k(x)=(q^kx+A_k)/M_k\) on its cylinder. The unique periodic rational is \(A_k/(M_k-q^k)\). The denominator is a unit at both places and nonzero. Both coordinates of the periodic code have to equal this rational by the affine equation, which proves all required congruences. Thus each of \(q^k\) words gives a different fixed rational of the iterate. Primitive words modulo rotation give all exact-period cycles, numbering \(k^{-1}\sum_{d\mid k}\mu_{\rm Mob}(d)q^{k/d}\) by divisor inversion. Divisibility and positive sign select precisely the positive integral ones. For 3 and \(K\) even steps, \(M_k=2^{2k-K}\) and the three additive coefficients are \(0,1,-1\).

### A component law for the reversible graph

[P] Let \(S_0=0\), \(S_{j+1}-S_j=s_{i_j}\) on all bilateral indices under product Haar. In each direction \(S_{\pm j}/j\to\mu_\pm\) almost surely by the strong law. All levels are different by unique factorization. Thus almost every code has exactly one global minimum. The set \(W\) whose minimum occurs at the origin is a wandering fundamental domain, since shift translates the minimizer and subtracts a constant from the levels. Product Haar is nonsingular (a shift changes just one symbol law, with positive weights), completely dissipative and singular to every invariant probability, which must annihilate the disjoint translates of \(W\). In particular
\[
 \pi_q=\Pr(W)=p_+p_->0,\qquad p_\pm=\Pr(S_{\pm j}>0\text{ for all }j\ge1).
\]
Positivity also follows because a countable union of translates of a null set is null. This measures the density of an explicit cross section for the nonsingular system.

[P] Keep directed integer arrows with both endpoints in \([1,H]\), retaining loops. Let \(P_q(N,H)\) count **open path components** meeting \([1,N]\), including isolated vertices and excluding cycles. If
\[
 H/N\to\infty,\qquad H\le N^{1+\delta},\qquad
 0<\delta<\min(\mu_+,\mu_-)/\log q,
 \qquad\text{then}\qquad P_q(N,H)\sim\pi_q N .
\]
For the complementary regime \(H/N\to R\in[1,\infty)\) with \(H\ge N\), let \(B_\pm\) be the supremum of \(S_{\pm j}\) from zero up to the first negative value in that direction, infinite if the walk never descends below zero. The exact limiting ratio is
\[
 \lim P_q(N,H)/N=\mathbb E\big[(1-R\exp(-\min(B_+,B_-)))_+\big].
\]

[P] **Proof.** A path meeting the sample contributes once, at its least vertex. A sample label qualifies precisely when both iterates leave the box before reaching another value at most the starting value in their respective directions. For any fixed number of steps the two words and \(n/N\) tend jointly to the independent halves and a uniform \(U\in[0,1]\), by Chinese remaindering the two progression constraints and counting in subintervals. The normalized iterates then tend to \(Ue^{S_j}\) by affinity on words. Ties with the start are impossible in this limiting test and ties with the threshold have measure zero. For finite \(R\), either a negative level or a crossing occurs almost surely in finite time on both sides. Truncating the test at a fixed horizon and then increasing it therefore gives precisely the expectation shown, by conditioning on the walks and integrating over \(U\).

[P] For growing \(H/N\), a fixed horizon gives an upper bound tending to \(\pi_q\), since early exits eventually cannot occur. For the reverse bound choose \(c<1/\log q\), \(v<\min(\mu_+,\mu_-)\) with \(cv>\delta\), and put \(T=\lfloor c\log N\rfloor\). In either direction separately the probability of any length-\(T\) word event on the sample differs from the iid value by at most \(q^T/N=o(1)\), by progression rounding. No simultaneous approximation of two long words is needed. For \(J\le j\le T\), require \(S_{\pm j}\ge vj\). In each half the failure probability tends uniformly to zero as \(J\to\infty\) after taking the upper limit in \(N\), by the strong law. Impose strict survival in the first \(J\) steps jointly, and \(n\ge\epsilon N\). Each step is \(x\mapsto ax+d\) with uniformly bounded \(|d|\). Dividing the iterates by their cumulative slopes gives \(n+\sum_{i=1}^j d_i e^{-S_{\pm i}}=n+O_J(1)\) on these events. The first \(J\) positive levels have a uniform positive gap from zero for fixed \(J\). Thus all tested iterates exceed \(n\) and both ends cross \(H\) by time \(T\). Sending \(J\) to infinity and \(\epsilon\) to zero proves the result. This law counts separated segments at a specified height. It does not prevent separate paths from joining later.

[P][C] **Sharp survival brackets.** For forward survival through \(k\), let \(a\) be its probability under \(\alpha\) and \(m\) its probability under \(\beta\). Then \(a-m\le p_+\le a\). Indeed every minimal first-failure word after time \(k\) has strictly smaller \(\alpha\) mass than \(\beta\) mass, and these disjoint cylinders lie inside the survival event through \(k\). Swap the laws and reverse the sign for the other half. Both widths are bounded by \((\sum_i\sqrt{\alpha_i\beta_i})^k\) by summing geometric means. For \(t\) symbols with \(e\) even leaves the forward slope is \(q^t/2^{bt-(b-1)e}\). Its log is negative exactly for
\[
 e\le h_t=\left\lfloor\frac{bt-\operatorname{bitlength}(q^t)}{b-1}\right\rfloor.
\]
The persistence program updates Pascal rows for binary words with unacceptable prefixes deleted, indexing by even count for forward survival and odd count for backward survival. The respective lower cutoffs are \(h_t+1,t-h_t\). Weighting by \(2^{-k}\) or by \((q-1)^{k-e}/q^k\) gives both probabilities in each bracket. The persistence rows use denominator \(10^{12}\). The product intervals enclose \(0.049779559077\) to \(0.049779559078\) at 3 and \(0.154515387098\) to \(0.154515387099\) at 5.

## 176.2 · Carry-free reversible analogue and exact period splitting

[P] Three equal target residues cannot occur at a single polynomial modulus over \(\mathbb F_2\), since its index is a power of two. Use instead the same prefix tree at both primes \(t\) and \(u=t+1\), choosing the degree-preserving exchange
\[
 tY\mapsto uY,\qquad t^2Y+1\mapsto u^2Y+1,\qquad
 t^2Y+t+1\mapsto u^2Y+t.
\]
These are disjoint covers on both sides, giving a permutation fixing zero. Each degree shell is invariant, whence all polynomials are periodic. This is a bijective analogue distinct from the CF1 shortcut control.

[P] For shell degree \(j\ge1\), put \(M\) equal to the least power of two at least \(j\). Write \(x=t y+a\), \(a\in\{0,1\}\), and \(G=I+L\) on \(y\) with \(L\) deleting its low bit. Then \(G^M=I+L^M\), so each \(y\) has period \(M\), since \(\deg y=j-1\) and no smaller power of two suffices. Along one such base cycle put \(b_i=(G^iy)_0\). Consider a lift advancing \(i\) by one per step, permuting states \(0,1,2\) by
\[
 0\mapsto b_i,\qquad 1\mapsto2,\qquad 2\mapsto(1+b_i)\bmod 2
\]
where only the last output uses binary addition. The polynomial map is the first return to states 0 and 1. Indeed an even step advances by one with new bit \(b_i\), while an odd step advances by two with bit \(1+b_{i+1}\), as direct substitution shows. Thus cycles correspond to cycles of the three-state permutation after one turn, deleting visits to state 2 when counting length. In particular every period is at most \(2M\).

[P] For \(M\ge2\) the permutation sign is \((-1)^{M-\sum b_i}\). Over the binary field, \(\sum_{i<M}G^i=L^{M-1}\) by the polynomial geometric sum. Thus at \(j<M\) each base cycle gives one or three polynomial cycles. At \(j=M\) it gives exactly two, and for every \(1\le r\le M/2\) the exact number of cycles of **each** length \(M-r,M+r\) on that shell is
\[
 \boxed{\frac{2^{r-1}}{M-r}\binom{M-r}{r}} .
\]
Indeed \(y\mapsto (b_i)_{i<M}\) on words of length \(M\) is triangular with unit diagonal by binomial expansion, and the shell corresponds exactly to odd-weight words. The monodromy is a transposition, with one fixed state giving a closed state sequence of length \(M\). Such sequences are circular tilings by single 0s and dimers 12. With \(r\) dimers there are \(M\binom{M-r}{r}/(M-r)\) tilings on labelled sites, by marking the first site of one tile. All symbol bits are forced except the \(r\) at state 1, with \(2^{r-1}\) assignments of odd total weight. For \(r=0\) the forced word is all zeros and excluded. Divide by \(M\) to forget the base origin. Removing visits to 2 gives length \(M-r\), leaving \(M+r\) points in the other cycle. The replay verifies the histogram through degree 19 including every power-of-two case from 2 through 16.

### Exact orbit census and reading the certificates

[C] At \(N=10^6\) the ternary map has precisely the displayed cycles starting at \(1,2,4,44\) (20 labels) among cycles meeting the interval with **either** maximum at most \(2^{63}-1\) **or** period at most 800. For the specified quintic analogue the minima are \(1,2,6,26\) (10 labels), with the analogous bounds \(2^{62}-1\) or 200. This includes **all cycles wholly inside the sample**. Every remaining start exits the respective height in both time directions. The path counts are 49,957 and 154,484. The polynomial sample meets 31,803 cycles, all resolved without any time cutoff. Of these 24,999 lie entirely in the sample.

[P][C] The C program compresses every excursion from a sample label until the next sample visit or the first exit above \(H=2^{\rm power}-1\). Injectivity precludes a repeated external point before either event and gives indegree at most one on the compressed graph. From each point with no compressed predecessor it follows the inverse to the first exterior label \(z>H\) and follows the path forward through the last exit to \(y>H\). If there are \(\ell\) steps from \(z\) to \(y\) via this path then any closing period is at least \(\ell\), and a period at most \(T\) requires \(f^i(y)=z\) for some \(0\le i\le T-\ell\). All such equalities are excluded directly. Remaining components are cycles, replayed with compressed lengths and maxima. Through either height, including the first exit, forward and inverse arithmetic fits unsigned 64 bits since the largest branch factors are \(3/2,4/3\) at 3 and \(5/2,8/5\) at 5 with bounded offsets. Further forward tests use guarded base-\(2^{32}\) limbs with one zero padding limb, right shifts by at most three, multiplication by at most five and single-limb carries.

[C] In the census output \(q\) follows each integer row label. Cycle rows give power, in-sample vertices, period and peak. Closure rows give period cap, number of paths requiring extra checks and number of comparisons. Paths rows give power, paths, single-sample paths, sample vertices, all in-box path vertices, then minimum and maximum \(\ell\) and maximum sample occupancy, each paired with one witnessing component's least label. Returns rows give power, number of nontrivial returning excursions, greatest such peak, longest return time and a witnessing start, cycle count, sampled cyclic labels, cycles extending outside the sample and labels in wholly sampled cycles. Field rows give total cycles through degree 19, cycles hitting the sample, sample size, total labels on those cycles, wholly sampled cycles and their size. Shell rows give degree, cycles, longest period and the exact period histogram.

[C] (`M2`) The census height lies far outside the window \(H\le N^{1+\delta}\) of the persistence theorem, so the path counts are finite data, not an instance of it. The Stage-2 referee measured \(P_3(N,H)/N=0.049950,\ 0.049957,\ 0.049741\) and \(P_5(N,H)/N=0.154090,\ 0.154484,\ 0.154565\) at \(N=10^5,10^6,4\cdot10^6\). The ratios saturate in \(H\) by \(2^{40}\) and fluctuate on both sides of \(\pi_q\).

[H] Any further integer cycle hitting the sample must exceed **both** stated cutoffs for its map. Existence of such cycles and the classification of infinite integer orbits, including that through 8 for the ternary map, remain unresolved by these arguments.

## 176.3 · The permutation group, its normal subgroups and explicit ping-pong

[P] Put \(G=\langle f,\tau\rangle\) on all integers, \(f=f_{\rm Col}\), \(\tau(n)=n+1\). Products act rightmost first. A binary prefix \(w\) is read **low bit first**. Write \(w x=[w]+2^{|w|}x\) with \(x\in\mathbb Z\), and use \(w\) also for its whole residue class. Thus \(10\) means \(1\bmod4\). Write \(s(u,v)\) for an exchange of disjoint prefixes preserving tails and fixing the complement. Write \(t_w\) for the shift \(w x\mapsto w(x+1)\) supported on \(w\). All uses of words as sets below refer to integer congruence classes, so no extension of \(f^{-1}\) to the dyadic integers is needed.

### A short free pair

[P] Define the following words in the original generators.
\[
 g=f^{-1}\tau f,\quad t_1=g^3\tau^{-2},\quad t_0=\tau^2t_1^{-1},
 \quad r=\tau t_1^{-1},\quad c=t_0^{-1}g.
\]
In fact \(g\) sends \(0x\to10x\to11x\to0(x+1)\). Hence the two \(t\)'s act as named, \(r=s(0,1)\), and \(c\) cycles \((0,10,11)\) with unchanged tails. In particular
\[
 t_{11}=c^{-1}t_0 c,\qquad p=c^{-1}(t_1 t_{11}^{-1})c=s(0,10).
\]
The middle factor in parentheses exchanges \(10,11\). Put \(a=rp,\ A=a^2,\ B=\tau^2 A\tau^{-2}\). The three rules of \(a\) are \(0\to00,\ 10\to1,\ 11\to01\). Consequently \(A\) maps the complement of \(10\) into \(00\), and \(A^{-1}\) maps the complement of \(00\) into \(10\). Conjugating by \(\tau^2\) gives the corresponding two statements for \(B,B^{-1}\) with \(11,01\). The four targets partition the integers. For any nonempty reduced word start in a target distinct both from the forbidden set of the rightmost letter and from the target of the leftmost letter. Reduction allows every inclusion in succession and the output leaves the starting set. This proves \(\langle A,B\rangle\cong F_2\). The ball of radius \(204n\) in the original generators has at least \(4\cdot3^{n-1}\) elements for \(n\ge1\). A left invariant probability mean on \(G\) would push forward by evaluation at zero to an invariant mean on the integers. The first inclusion forces the masses of \(10,00\) to sum to at least one, and the second pair forces the same on the complementary two classes. This proves non-amenability directly.

[C] The certificate `group.txt` treats every progression \(64k+b\) symbolically, verifying divisibility of its step at each branch. The four rows give unreduced generator length, forbidden and target residues in ordinary decimal notation modulo four, and number of whole progressions checked. It also verifies the table of \(p\) and the two restrictions of \(y\) below.

### All dyadic tables lie inside

[P] A finite complete prefix code partitions the integers into binary classes. Let \(D\) consist of bijective tables between such codes with entries \(u x\mapsto v(x+j)\), \(j\in\mathbb Z\) possibly different by entry. Refining a source into two children gives two target children, ordered according to \(j\bmod2\), again with integer tail shifts. Common refinements and inverses thus stay in this class. The zero-shift tables form Thompson's \(V\), faithfully represented since prefixes are distinguished by integer tails. We prove \(V\le D\le G\).

[P] For any nonempty \(w\) one can send \(0x\) to \(w x\) by a word in \(c,r\). The length-one case uses the identity or \(r\). For \(w=i b z\), first obtain \(0z\), then apply \(c\) or \(c^2\) to obtain \(1 b z\), then toggle the first bit if needed. Conjugation gives every \(t_w\), and \(s(w0,w1)=t_w t_{w1}^{-1}\) including the empty \(w\) with \(t_\varnothing=\tau\). These sibling exchanges act transitively at each depth within either first-bit class, independently there.

[P] The additional word \(y=f^{-1}p f\) sends \(101x\) to \(011x\) and fixes \(010x\). Indeed \(f(8x+5)=6x+4\) goes under \(p\) to \(12x+9\), whereas \(f(8x+2)=12x+3\) is fixed by \(p\). Conjugate \(s(011,010)\) by the involution \(y\) to obtain \(s(101,010)\). We now have all depth-three swaps across the first-bit classes by sibling exchanges. They generate the entire symmetric group there since the complete bipartite graph is connected. This includes every shallower level permutation by splitting. Given all level-\(n\) swaps for \(n\ge3\), conjugate a swap of two nonsibling level-\(n\) classes starting with 0 by \(p\). This gives a nonsibling level-\((n+1)\) swap. Permuting its parents and toggling last bits gives all such swaps, proving induction.

[P] For \(n\ge2\), conjugating a level-\(n\) swap between \(0u\) and \(11v\) by \(p\) gives a swap of lengths \(n+1,n\). Parent permutations and sibling flips give all disjoint pairs of those lengths. For \(n=1\) use \(p\) itself. For a larger length gap choose a third prefix disjoint from both with length one greater than the shorter length, possible by counting cells at that level. Swapping through this intermediary reduces the gap. Thus every disjoint prefix exchange belongs to \(G\).

[P] To see these generate \(V\), represent a code by its full binary tree. To match two trees with equal leaf counts but unequal internal sets, take a deepest internal vertex of the first absent from the second, and a leaf of the first internal in the second. They are incomparable. Their exchange collapses the two leaf children of the former and splits the latter, reducing the internal-set difference. Repeat and permute the resulting leaves as required. Finally shifts on the target leaves implement any table of \(D\).

### Exact structure and quotients

[P] There is a strict inclusion \(f^{-1} D f\subsetneq D\). Indeed \(f\) maps \(w_i x\mapsto3x+i\) with \((w_0,w_1,w_2)=(0,10,11)\). To use a table entry of source depth \(a\), target depth \(b\), solve \(3x+i\equiv [u]\pmod{2^a}\) by \(x=2^a k+r\). The source tail is \(3k+h\), so the image is \(3\cdot2^b k+e\). Its residue modulo three is fixed and applying \(f^{-1}\) gives \(w_{e\bmod3}(2^b k+\lfloor e/3\rfloor)\), a dyadic table entry after absorbing low bits. Bijectivity ensures a partition. Strictness follows because \(f\tau f^{-1}\) has slope \(1/2\) on \(0\bmod 6\) and slope 2 on \(1\bmod3\) (on the remaining multiples of three it also has slope \(1/2\)). Each dyadic progression meets the latter class and the multiples of three infinitely often. So \(f\tau f^{-1}\) is affine on no dyadic class, whereas every element of \(D\) is affine on each leaf of a finite dyadic partition. (`M9`: both slopes are powers of two, so the obstruction is non-affineness, not the slope values.) Hence \(\tau\in D\setminus f^{-1}Df\).

[P] Every word therefore reduces to \(f^k d f^{-l}\), \(d\in D,\ k,l\ge0\), by moving positive letters left and negative ones right. On every arithmetic piece its slope has 3-adic valuation \(k-l\), independent of the representation by common refinement. Call this homomorphism \(h\). If a reduced expression as above is the identity, \(k=l\) and then \(d=1\). This proves the ascending HNN presentation with base \(D\) and relations \(f^{-1}d f=\phi(d)\), \(\phi(d)=f^{-1}d f\) as explicitly computed above, since these relations alone give the reduction.

[P] A second homomorphism is the integer flow
\[
 J(g)=\sum_{n\in\mathbb Z}\left(\mathbf1_{g(n)\ge0}-\mathbf1_{n\ge0}\right).
\]
Only finitely many terms survive by the positive piecewise slopes, and reindexing the difference proves additivity. We have \((h,J)(f)=(1,0)\), \((h,J)(\tau)=(0,1)\). Since these generate, **\(G_{\rm ab}=\mathbb Z^2\)**. On \(D\), \(J\) is the sum of the table shifts since prefixing preserves the sign cut. In particular \(J(V)=0\).

[P] In fact \(K=\ker(J|_D)\) is infinite simple. First \(V\) is perfect. In its abelianization a fixed-level swap splits into two conjugate swaps at the next level, so is zero since swaps square to one. Any swap with nonempty complement is conjugate to a depth-two swap by matching the two cones and refining their nonempty complements to equal counts. This proves perfectness, also for the copy \(V_U\) inside any cylinder \(U\). If a nontrivial normal subgroup of \(K\) contains \(g\ne1\), choose a sufficiently small cylinder \(U\) with \(gU\cap U=\varnothing\) by the finite table. With \([u,v]=uvu^{-1}v^{-1}\), disjoint supports give \([[s,g],t]=[s,t]\) for \(s,t\in V_U\). Hence the subgroup contains \(V_U\), then every swap with nonempty complement by conjugation in \(V\), then \(V\) by splitting the root swap. It contains \(t_u t_v^{-1}\) on any disjoint pair with a third disjoint cylinder \(w\), by
\[
 [t_u t_w^{-1},s(u,v)]=t_u t_v^{-1}.
\]
If the pair fills the space, refine first. Indeed any zero-flow table can be refined to at least three leaves and then decomposed into a zero-shift table followed by differences of shifts on its target leaves. This proves simplicity.

[P] The commutator subgroup is exactly \(G'=\bigcup_{k\ge0} f^k K f^{-k}\) by the normal form and the two characters. These subgroups are nested by the inclusion and flow invariance. The union is simple since a nontrivial normal subgroup meets every sufficiently large stage nontrivially. Every nontrivial normal subgroup of \(G\) contains \(G'\). Otherwise its intersection with \(G'\) is trivial and it centralizes \(V\), impossible for any permutation moving a point since a sibling exchange can move that point while fixing its image. Thus **every finite image factors through the two integer characters**.

[P] No nonidentity element has finite support. A moved point lies in a whole arithmetic progression with an affine rule different from the identity, fixing at most one point there. In the profinite topology there are many clopen supports, for instance \([s(00,01),s(01,10)]\) cycles three cylinders. On discrete integers this support is infinite.

[P][C] The proposed reduction modulo \(m>1\) never exists. Both \(4m,5m\) reduce to zero, but \(f(4m)=6m\) while \(f(5m)\) differs from zero modulo \(m\) by the half-modulus for even \(m\), and has quadruple congruent to \(\pm1\) for odd \(m\). The certificate lists all primes from 5 through 101. There is no induced transitivity or primitivity question on those residues, and the finite-image theorem also rules out abstract surjections onto their alternating or symmetric groups. On the integers themselves the action is highly transitive and hence primitive. Translate two ordered tuples of distinct integers simultaneously into the nonnegative range, then use a sufficiently deep level permutation to match the tuples with all tails zero and translate back.

## 176.4 · Homology, the odometer index and an extension of order four

**[P] Conventions and results.** Take integer coefficients. Write \(C_j=\mathbb Z/j\mathbb Z\), \(L_j=\mathbb Z[1/j]\) and \(B=\mathbb Z[1/(2q)]\), with \(q=3,5\) and \(d\) odd. A joint groupoid here consists of germs of the local branches, the odometer and their partial inverses, closed under composition and restriction. It keeps local maps distinct when they agree at just one point. Full groups act by homeomorphisms given locally by these germs. The original binary pure groupoid is the Deaconu–Renault groupoid retaining the difference of iterate counts.

|System|\(H_0\)|\(H_1\)|\(H_2\)|Abelianization of the topological full group|
|---|---|---|---|---|
|Pure binary shortcut|0|0|0|0|
|Binary odometer|\(L_2\)|\(\mathbb Z\)|0|\(\mathbb Z\)|
|Binary joint|0|\(C_{q-1}\)|\(C_{q-1}\)|\(C_{q-1}\)|
|Joint branches on \(\mathbb Z_q\)|\(C_{q-1}\)|\(C_{q-1}\)|0|\(C_{2(q-1)}\)|
|Joint branches on \(\mathbb Z_3\), \(q=5\)|\(L_3\)|\(L_3^2\)|\(L_3\)|\(L_3^2\oplus C_2\)|

[P] Higher homology vanishes in every row. In particular adjoining the odometer leaves binary \(H_0\) zero but **creates equal torsion in degrees one and two**. At the prime of the odd multiplier the torsion moves down one degree. None of these groups varies with the offset among the allowed odd integers.

### Which arrows exist

[P] On \(\mathbb Z_2\) the inverse branches \(2x,(2x-d)/q\) contract onto disjoint cylinders partitioning the space. The intersection of a nested itinerary is one point, giving a homeomorphism conjugating the shortcut to the full one-sided shift. In these coordinates an arrow \((x,i-j,y)\) satisfies \(\sigma^i x=\sigma^j y\) and acts by prefix replacement near \(y\). Equal lags between the same endpoints define the same germ by lengthening the two prefixes. Different lags cannot give the same germ since they rescale cylinder measures differently. This identifies the pure groupoid with the binary Cuntz groupoid and its full group with Thompson's \(V\), the finite tables of binary prefix replacements. Compactness gives finite tables and subdivision gives prefix partitions. [R: Standard identification and shift formulas in Matui, [§6, especially Example 6.7.1 on Higman–Thompson groups](https://arxiv.org/abs/1210.5800), and [Theorem 4.14 on homology](https://arxiv.org/abs/0909.1624). The pure binary identification with \(\mathcal O_2\) and its independence of \(d\) were already recorded at Wave 50 / Test 39 (`E2`).] Direct proofs for the groups used here follow.

[P] On the binary side we can now forget itinerary coordinates. Doubling and its partial inverse are available, and
\[
 T(2x+1)-(q+d)/2=qx.
\]
Thus multiplication by the unit \(q\) and by its inverse is global. On odd-adic spaces there is **no continuous parity rule** interpolating the shortcut on integers. Even and odd integers are both dense and the two proposed formulas disagree. For these spaces use both affine maps \(x/2,(qx+d)/2\) as separate branches and add translation by 1. Then multiplication by 2 is invertible and \(2((qx+d)/2)-d=qx\). When \(q\) is the place, the inverse of this last multiplication has domain \(q\mathbb Z_q\). A pure ternary *digit shift*, if used instead, is the ternary Cuntz groupoid, with \((H_0,H_1,H_2)=(C_2,0,0)\) by the same shift calculation. It is a different choice of arrows.

[P] At \(\ell=2,q\), writing \(u\) for the other prime, the exact joint groupoid is
\[
 \left(\mathbb Q_\ell\rtimes \Gamma\right)|_{\mathbb Z_\ell},
 \qquad \Gamma=B\rtimes\langle 2,q\rangle,\qquad
 (t,a)x=ax+t,\quad \langle 2,q\rangle\cong\mathbb Z^2 .
\]
Indeed translations by \(L_u\) are available by conjugating integer translations by powers of the unit. For a germ \(x\mapsto \ell^s u^b x+t\) between integral points, \(s\ge0\) implies \(t\in B\cap\mathbb Z_\ell=L_u\). For \(s<0\), translate after multiplying by \(u^b\), using \(\ell^{-s}t\in L_u\), then divide on the permitted domain. Distinct affine maps disagree on every open set. The reduction meets every orbit by positive powers of \(\ell\). For \(\ell=3,q=5\) both multipliers are units and the joint groupoid is simply the global action on \(\mathbb Z_3\) of this same \(\Gamma\).

### Chain calculation

[P] To explain all degree shifts, use compactly supported locally constant integer chains on composable tuples with the alternating face boundary, summing over preimages. We give the two elementary reductions used in the calculation.

* A full clopen reduction preserves homology in the cases here. Choose arrows \(a_x:x\to r(x)\) into the reduction locally on bisections and take identities there. Such a choice exists by a disjoint clopen refinement of a countable bisection cover. The retraction sends \(g:x\to y\) to \(a_y g a_x^{-1}\). The induced pushforward is inverse to inclusion on homology. On a chain of vertices \(x_0\to\cdots\to x_n\), insert \(a_{x_i}\) between the unchanged prefix and the retracted suffix and sum these pushforwards with signs \((-1)^i\). In the boundary the internal faces cancel in pairs by \(a_y g=r(g)a_x\), leaving retraction minus identity. These maps are local homeomorphisms on tuples, so pushforward is defined even for noncompact spaces.
* For an integer grading lift each tuple to all integer heights, incrementing by the grading along each arrow. Call the lifted groupoid \(E\) and let \(D\) translate the heights by one. On chains \(1-D\) is injective, with cokernel the original chains by summing over initial heights. A finite sequence summing to zero is a first difference of a finite sequence, also for locally constant coefficients. The long exact sequence therefore gives
\[
 0\longrightarrow \operatorname{coker}(1-D_*\mid H_i(E))
 \longrightarrow H_i
 \longrightarrow \ker(1-D_*\mid H_{i-1}(E))
 \longrightarrow0.
\]
Here \(H_{-1}=0\). When adjoining a global dilation \(a\) to a transformation groupoid normalized by it, grade by its exponent. The height-zero slice is full, reducing \(E\) to the original groupoid before adjoining \(a\), by moving back with \(a^{-k}\) at height \(k\). The deck action becomes dilation by \(a^{-1}\) with conjugation on the labels. We may use \(a\) instead since the kernel and image of the difference are unchanged. The sequence is natural under the remaining commuting dilations. The left map comes from inclusion of the original groupoid.

[P] For the shift on \(r\) symbols use height increment equal to minus the lag, so \((y,l)\to(x,k)\) exactly when \(\sigma^{N-l} y=\sigma^{N-k} x\) for some \(N\ge k,l\). The relations obtained by fixing \(N\) are open, nested and exhaust the lift, so their chain complexes exhaust by compact support. Each reduces to the unit space at height \(N\). Its homology is concentrated in degree zero, the locally constant functions on that slice. Going to \(N+1\) sums over shift preimages. A cylinder function eventually becomes constant, and constants are multiplied by \(r\). Thus \(H_0(E)=L_r\) with deck map \(1/r\), taking a constant 1 at height \(N\) to the next slice. This proves \(H_0=C_{r-1}\) downstairs and all higher groups vanish.

[P] For the affine calculation start with translations by \(B\) on \(\mathbb Q_\ell\) at \(\ell=2,q\). Compute chains first with coefficients constant on cosets of \(\ell^k\mathbb Z_\ell\), then take the increasing union for \(k\ge0\). This works because every compactly supported chain has finite label support and a common such resolution. At level \(k\) the discrete coset action is transitive, so reduction to the zero coset gives the homology of \(\ell^k L_u\). This group is an increasing union of infinite cyclic groups, with \(H_0=\mathbb Z\), \(H_1=\ell^k L_u\) and no higher homology. Indeed for a cyclic generator \(t\) the augmentation ideal is freely generated by \(t-1\), and every bar chain in the union occurs at some stage.

[P] Refinement multiplies degree zero by \(\ell\). In degree one a loop labeled \(b\in\ell^k L_u\) lifts to arrows on the \(\ell\) children. If child representatives \(r_i\) are permuted by \(\pi\), summing the retracted labels \(b+r_i-r_{\pi(i)}\) gives \(\ell b\). Thus the degree-one coordinate is \(b/\ell^k\), while the degree-zero coordinate of a single coset is \(\ell^{-k}\). Dilation by \(\ell\) sends a loop to label \(\ell b\) one level deeper. The unit preserves depth and multiplies the label by \(u\). This gives the complete initial data, with entries in parentheses the actions of \((2,q)\).

|Translation space|\(H_0\) and actions|\(H_1\) and actions|
|---|---|---|
|\(\mathbb Q_2\)|\(L_2\ (1/2,1)\)|\(L_q\ (1,q)\)|
|\(\mathbb Q_q\)|\(L_q\ (1,1/q)\)|\(L_2\ (2,1)\)|
|\(\mathbb Z_3,\ q=5\)|\(L_3\ (1,1)\)|\(B\ (2,5)\)|

[P] The last row uses stabilizers \(3^k B\) in the same child calculation. For the odometer alone use \(2^k\mathbb Z\) in place of \(2^k L_q\), proving its row of the first table.

[P] Adjoin 2 first. On \(\mathbb Q_2\) the difference \(1-1/2\) is invertible on \(L_2\), leaving homology \((0,L_q,L_q)\) in degrees zero through two, with \(q\) acting by \(q\) on both copies. Adjoining \(q\) gives the asserted two cokernels and zero kernels. On \(\mathbb Q_q\), \(1-2\) kills the translation contribution in the sense of having zero kernel and cokernel. The remaining groups are \((L_q,L_q,0)\), with \(q\) acting by \(1/q\), again giving the two stated cokernels. On \(\mathbb Z_3\) for \(q=5\) the intermediate groups are \((L_3,L_3,0)\) with trivial action of 5. The only extension is an extension of \(L_3\) by \(L_3\) in degree one. Multiplication by 3 on its middle term is bijective by exactness, so any lift of 1 uniquely extends by division to a splitting.

[P] In degree one a full bisection gives a cycle, the **index**. Composition gives addition by taking the boundary of the associated pair of arrows. The binary odometer generator represents 1 on the translation slice, hence the odometer inclusion on \(H_1\) is exactly \(\mathbb Z\to C_{q-1}\), reduction modulo \(q-1\). Its \(H_0\) map is zero. At place \(q\) multiplication by 2 represents a generator of \(H_1\) since its height-one lift has boundary the difference of unit balls in adjacent slices, giving the class of the unit ball up to sign. Translation by 1 has zero index there. The pure binary subgroupoid maps trivially on homology. Its full group lies in the kernel of the joint index and omits the odometer. The full groups of the odometer and pure shift are both proper in the joint one, since the odometer group preserves Haar measure while the pure group can swap cylinders of unequal measures. Even the isotropy distinguishes the joint system. At zero it has rank two from the two independent dilations, whereas pure shift isotropy embeds in \(\mathbb Z\) and odometer isotropy is trivial.

### Full groups and the signed refinement relation

[P] For \(\ell=2,q\) the joint full group consists exactly of finite tables on complete prefix codes of the form
\[
 c+\ell^r z\longmapsto e+\ell^s(u^b z+t),\qquad
 t\in L_u,\quad b\in\mathbb Z.
\]
Use canonical residues \(c,e\) at the indicated depths and read least significant digits first. This follows by subdividing affine domains into balls, taking their images as target balls and normalizing the constant term. Conversely all such entries are available germs. Thus the group is generated by the prefix group \(V_\ell\) and the state maps \(z\mapsto u^b z+t\) localized to individual cylinders, acting identically elsewhere. The digit prefix copy here need not be identified with the itinerary prefix copy in the pure shortcut construction.

[P] Here are elementary group details. Prefix groups are generated by swaps of incomparable cylinders. For two complete trees with the same number of leaves, their sets of internal nodes have equal size. If different, choose a deepest internal node in the source alone and a shallowest one in the target alone. The former has only leaf children, the latter is a source leaf, and they are incomparable by prefix closure. Swapping their cylinders moves one subdivision to its required position. Continue, then permute leaves. All swaps having nonempty complement are conjugate by prefix maps, since complementary leaf counts agree modulo \(\ell-1\) and can be matched by subdivision. A swap splits into \(\ell\) swaps, so the common class \(c_*\) has \(2c_*=0\) and \((\ell-1)c_*=0\). This covers a binary swap with empty complement by splitting it too. For odd \(\ell\) the parity of the leaf permutation in tree order survives subdivision, so the pure abelianization is exactly \(C_2\) there and is zero at 2.

[P] The prefix groups and the joint groups at \(\ell=2,q\) all have simple commutator subgroup. For completeness let \(D\) be the commutator subgroup and take a nonidentity \(s\) in a normal subgroup \(N\) of \(D\). Choose a cylinder disjoint from its image under \(s\), with three disjoint smaller cylinders \(A,E,F\) inside. For arbitrary group elements \(g,h\) supported in \(A\), adjoining inverse copies in \(E,F\) respectively gives \(g',h'\) in \(D\), by commuting with prefix swaps. With \([x,y]=xyx^{-1}y^{-1}\), the element \([[g',s],h']\in N\) equals \([g,h]\) by disjoint supports. Any proper clopen set can be sent inside \(A\) by a prefix map in \(D\). Map its finitely many leaves to disjoint subcylinders of \(A\), match complementary counts by subdivision, and adjust parity in the complement if needed. So \(N\) contains every commutator supported in this manner on a common proper clopen set. For each positive measure bound, elements supported in clopen sets below that bound generate the group. Split swaps and refine localized states, decomposing each refined table into a leaf permutation and states on the smaller leaves. Use supports of measure below \(1/3\). Every generator pair and every conjugate pair then has a common proper clopen support, since the property of being proper survives conjugation. Their commutators normally generate \(D\), proving the assertion and in particular simplicity of \(V\). [R: Compare the more general [purely infinite simplicity theorem, Matui Theorem 4.16](https://arxiv.org/abs/1210.5800).]

[P] In the joint abelianization all proper cylinder copies of a state agree by prefix conjugacy. Call the classes for translation by 1 and multiplication by \(u\) respectively \(a,b_*\). Conjugation gives \((u-1)a=0\) and the class of translation by \(t\in L_u\) is \(t a\) interpreted modulo \(u-1\). Global states can be subdivided first. At 2 the swap class vanishes. Refining multiplication by \(q\) gives two copies and one translation by \((q-1)/2\), hence
\[
 b_*=2 b_*+\tfrac{q-1}{2}a.
\]
Thus the abelianization is at most \(C_{q-1}\), and the index of the global odometer attains this order. Explicitly the index of a table, normalized to send that odometer to 1, is
\[
 \sum_i\left(t_i-\tfrac{q-1}{2} b_i\right)\pmod{q-1}.
\]
Indeed a cylinder translation by 1 gives the generator since the odometer subdivides into a swap and a single carry. This proves surjectivity and identifies the kernel with the simple commutator subgroup.

[P] At \(\ell=q\) we have \(u=2\) and \(a=0\). Multiplication by 2 permutes the first digits oddly for both primes (one transposition for 3 and a four-cycle for 5). Thus
\[
 (q-1)b_*+c_*=0,\qquad 2c_*=0 .
\]
The bound is sharp. A table with permutation parity \(\epsilon\) has invariant
\[
 \sum_i b_i+(q-1)\epsilon\pmod{2(q-1)}.
\]
Expanding a leaf replaces its exponent by \(q\) copies. Its internal permutation has parity \(b_i\bmod2\), since translations mod \(q\) are even and multiplication by 2 is odd. Crossings of whole leaves retain parity as \(q\) is odd. This proves invariance, and matching intermediate trees shows addition under composition. The global multiplier 2 maps to 1. Consequently the index quotient is \(C_{2(q-1)}\to C_{q-1}\), up to the choice of generator, with the order-two kernel represented by a swap. In particular the ternary case gives a nonsplit \(C_4\), even though the binary joint full abelianization for the same multiplier is \(C_2\).

[P] For the binary odometer, elements with translation constant on each depth-\(k\) ball have group \(\mathbb Z^{2^k}\rtimes S_{2^k}\) in normalized tail coordinates. Its abelianization for \(k\ge1\) records the sum of carries and permutation parity. Refinement takes \((a,c)\) to \((a,a\bmod2)\), since a block permutation becomes even and an odd carry swaps two children. The union has abelianization \(\mathbb Z\). For \(\mathbb Z_3,q=5\) the analogous group is \(\Gamma^{3^k}\rtimes S_{3^k}\). The translation subgroup of \(\Gamma\) dies in its abelianization by conjugation by 2. The two summed exponents and parity transform as \((a,b,c)\mapsto(3a,3b,c+a+b\bmod2)\), since 2 and 5 both swap two digits modulo 3. Thus \((3^{-k}a,3^{-k}b,c+k(a+b)\bmod2)\) identifies the limit with the stated group. In both calculations abelianizing identifies the coordinate copies by permutation, leaving precisely the sum and sign.

### Modular levels and the choice of isotropy

[P] No odd modulus \(m>1\) is a continuous odometer quotient of \(\mathbb Z_2\). A finite clopen coding factors through some depth \(k\), so equivariance forces \(m\mid2^k\). Conversely \(T(0)\) and \(T(2^k)\) disagree modulo \(2^k\) for \(k\ge1\). A simultaneous same-depth deterministic quotient would therefore be spurious. At a binary level, if arrows mean existence of local lifts between cells with labels forgotten, the odometer alone already gives the pair groupoid.

[P] For the two-branch modular shadow on \(X=\mathbb Z/m\), \((m,2q)=1\), put \(K=\langle 2,q\rangle\le X^\times\). Include translation by 1. These three precise conventions have different answers.

|Arrows|Isotropy at 0|\(H_0\)|\(H_1\)|\(H_2\)|
|---|---|---|---|---|
|Keep labels in \(\Gamma\)|\(mB\rtimes\mathbb Z^2\)|\(\mathbb Z\)|\(\mathbb Z^2\)|\(\mathbb Z\)|
|Keep induced affine permutations|\(K\)|\(\mathbb Z\)|\(K\)|\(\bigwedge^2 K\)|
|Take discrete germs|trivial|\(\mathbb Z\)|0|0|

[P] All are transitive and reduce to the isotropy of the object 0. In the first stabilizer, adjoining 2 to translations kills their degree-one row by \(1-2\), giving the homology of the first slope by projection. Adjoining \(q\) preserves this projection isomorphism by the exact sequence, yielding the homology of \(\mathbb Z^2\). In the second stabilizer write \(K=C_a\oplus C_b\) by integer diagonalization of the relations on its two generators, allowing a trivial factor. The cyclic free resolutions alternate generator minus one and the norm sum, exact since their kernels are each other's images. Tensor the two resolutions over \(\mathbb Z\), which resolves the product by split exactness of the augmented complexes as abelian groups. On trivial coefficients the differentials alternate zero and the orders. In degree two only the mixed term survives, modulo \(a,b\), giving \(C_{\gcd(a,b)}\). This is the exterior square via the commuting bar cycle \([x|y]-[y|x]\) for the two factor generators. It generates since evaluation by the product of their two coordinate characters on successive entries gives 1 modulo \(\gcd(a,b)\) and kills boundaries. The bar boundary also makes this cycle alternating and bilinear in homology. Thus the label quotients induce the slope quotient \(\mathbb Z^2\to K\), its exterior square in degree two, then the zero maps in positive degrees. The groups of full bisections are \(J^m\rtimes S_m\) for the displayed isotropy \(J\), by choosing one arrow from zero to each object. Their induced homeomorphism groups are all \(S_m\). These are conclusions about the modular affine correspondence, with no descent claim for the separate residue-class-wise bijection.

## M · Theorem M and adversarial review

[R: Theorem M, Wave 60 §2, with Status amendments including Tests 59, 64, 76, 93, 116, 117, 133 and 153] [P] The test is implication by implication. The controls defeat a uniform proof from the specified data. They impose no ban on future arguments that use additional arithmetic information.

|Class|175 · Stationary and spectral obstruction|176 · Group and homology obstruction|
|---|---|---|
|F0 · Periodic linear families|Even the fixed minus rule realizes a cycle at negative fair drift. No undecidability inference about one rule is needed.|An invertible residue table and a noninvertible shortcut have different orbit relations. A theorem on arbitrary tables would have to distinguish them.|
|F1 · Closed local conditions|Every finite all-one prefix occurs on positive starts approaching the formal fixed point \(-1\) in the dyadic topology.|Shift cylinders retain all such words. Isotropy in the completion does not imply integral positivity.|
|F2 · Stability under edits|Half-line spectral counts have sublinear rank error on both edits. An individual spacing need not be stable.|The sparse controls preserve fixed-horizon frequencies. Exact continuous germs can fail to exist for the edits, so we use constant-offset controls for those claims.|
|F3 · Bounded offsets|Uniform contraction on integer lifts is disproved by the all-odd escape using offsets 1 and 7.|Adding odometer arrows already supplies any integral change of output. The joint relation does not specify the local selector.|
|F4 · Exceptional mass|A summable measure estimate or smooth density allows a specified singleton. A density-zero set can contain the entire trajectory.|A single orbit need not carry a finite invariant law. Even two positive drifts and the wandering section for product Haar leave integer cycles possible.|
|F5a · Rational closure|Odd then two halvings gives \((3x+1)/8\) with fixed point \(1/5\). Scaling by 5 clears the denominator without changing the slope.|Every reversible word gives a rational periodic solution in the two completions. Divisibility of its numerator remains an independent condition.|
|F5b · Circuit rank|The multiplicity estimate is uniform in eigenvalue. It gives no uniform estimate over numbers of arithmetic circuits.|Counting primitive words at every period omits the required numerator cancellation. Period and height caps are explicit.|
|F6 · Circularity|Equating orbitwise frequencies with the stationary prediction on every positive lift would demand the missing exceptional-set theorem.|Declaring every marked orbit reachable by the shortcut from the joint relation would smuggle in a selector theorem. Translation alone connects the integers.|
|F7 · Spectral or sieve detection|A squarefree adjacency polynomial and a Fourier decay bound give no error below the mass of a single zero congruence of a cycle numerator.|Index and torsion count classes of chains. They have no proved cancellation estimate at that single congruence.|
|F8 · Information capacity|The exact joint dimension accounts for the shared bits. Full dimension of both projections does not give two independent uniform data streams.|The two-sided Haar coding uses distinct past and future laws. Product information is justified for independent cylinders, never for two long words picked on the same integer without a counting bound.|
|F9 · Hidden lifts|The tripling shortcut with offset 65, started at 5, agrees with offset 1 modulo 64 yet gives \(5\to40\to20\to10\to5\) (`M1`). Modular branch data lose the lift.|The pair \(4m,5m\) shows even reduction of the reversible generator fails. Same-depth dyadic shortcuts also fail to descend.|
|F10 · Switchable data|The high swap keeps the image multiset but creates recurrence. No assertion of isospectrality is needed.|A list of available arrows or their counts cannot reconstruct which one was taken. A switched attachment need not be continuous.|
|F11-NF · Norm analogues|The product formula cancels scale means exactly. CF1 has complete parity coding without integer carries.|The polynomial exchange has only periodic points in its polynomial section. Prime coding alone cannot supply ordered growth.|
|F12-GGT · Affine geometry|Følner patches bound multiplicity for the whole offset family. Geometry does not choose a positive integral fixed point.|The nonamenable reversible group acts on a different system. The amenable joint affine groupoid has the same arrows for all odd offsets at fixed multiplier.|
|F-REC · Repeated records|The sum, peak and coupled local norms use the same record. Products of their tail probabilities are unjustified.|A path visiting the sample many times contributes one component. The proof of the component law uses joint fixed windows and separate longer bounds.|
|F-LOC · Fixed radii|Sparse changes affect vanishing proportions of fixed-radius neighborhoods in bounded degree. All-prime rigidity uses a growing induction and still passes the minus control.|A prefix exchange is clopen. A singleton orbit need contain no prefix at all. Increasing the fixed resolution leaves this gap.|

[P][C] **Referee checks.** Zero bias is a genuine exception to the stated real convergence interval. At the critical bias a strong law alone would be insufficient, so the crossing argument is essential. Real renewal uses the additive group generated by the log multipliers and does not assume a continuous increment law. The sign reversal between forward and inverse slopes is accompanied by a change of sampling law. The four ping-pong targets are residue classes and are checked on whole progressions. The triangular Schreier exception at three, small-prime collisions, the prime 23 symmetry, the finite fusion exceptions and the lack of simultaneous same-level descent are explicit. Changing the definition of the ternary or finite-level groupoid changes the answer.

|Disposition|Conclusions|
|---|---|
|[P][C] Eliminated|The proposed amplification of a marked integer path to stationary mass, a symmetry, or spectral density, and the proposed amplification to groupoid classes or reversible finite quotients.|
|[P][C] Retained|The renewal and moment arguments, regularity and dimension results with the cited inputs, the lift computation, graph rigidity, multiplicity bound, exact level certificates, reversible orbit-segment law and census, group structure and homology.|
|[H] Open here|Unedited Collatz convergence, a complete biased density classification, eventual spectral simplicity and local limiting statistics, and the unrestricted eventual fate of the open integer paths. No positive bridge to the frozen target survived.|

## Replay and integrity

[C] The Stage-1 verification bundle consists of the following.
- Two C11 programs: the spectral reduction and the reversible census.
- Standard-library Python scripts for Gate 0, the affine law, persistence, the group certificate, fusion and modular rigidity, exact polynomial reconstruction, spacing statistics and report assembly.
- A SHA-256 manifest of 37 entries: 13 code files, 12 source sections, 11 transcripts and the assembled report.

**Replay protocol (`E7`, path-free).** Run each job from the bundle directory under `(ulimit -v 240000 && timeout 12s …)`. The replay must do four things:
1. Check SHA-256 `9932b9045fe841a619121dd55fcf3717e41c9d61d5b51773f3a4bc09f031c74f` of [`Collatz/Statement.lean`](../../Collatz/Statement.lean), located relative to the repository root.
2. Verify the manifest.
3. Compile both C11 programs with GCC and `-O3 -Wall -Wextra -pedantic`. The spectral program needs the compiler's signed 128-bit integer type.
4. Regenerate every transcript, requiring byte identity.

The replay script must resolve all paths relative to its own location. The Stage-1 script hard-coded its scratch directory, so a relocated copy silently re-verified the original. Stage-2 repaired this by resolving the bundle directory from the script path, and confirmed that every tamper of a transcript, a script or the report is then detected. The Stage-1 replay completed in 6.4 s wall time.

The following blocks are exact program output. The large spectral tables are supplied as `coarse.txt` (matrix reduction), `polynomial.txt` (integer characteristic polynomials) and `spec.txt` (refined isolations). Their regenerated SHA-256 digests appear below. The spacing summary uses those regenerated levels. In the law transcript, except for the two-sum diagnostic rows, the second field is the decimal exponent of the denominator of both integers following it. A transcript confirms only its finite claims. The deductive arguments and imported theorems have not been formalized in Lean.

### coarse.txt [C]

`1f4ea182a678e61bd48fab7832a277dc79d3e0f88f0aa60392f03cf64424584f  coarse.txt`

### polynomial.txt [C]

`26d83af0fe9e0fbd654cbdbb47ea388d6f319a6c15711dbcc001a80ed5ff1821  polynomial.txt`

### spec.txt [C]

`ec7daabe50c8e0725f925d28d82fb565b1f4a9fba3d55b5b025bb0840a00c7b7  spec.txt`

### Gate 0 [C]

```text
3 1 4096 2 1 2
3 -1 4096 3 5 7 10
3 -1 4096 11 17 25 37 55 82 41 61 91 136 68 34
3 5 4096 27 187 283 427 643 967 1453 2182 1091 1639 2461 3694 1847 2773 4162 2081 3124 1562 781 1174 587 883 1327 1993 2992 1496 748 374
5 1 4096 7 13 33 83 208 104 52 26
5 1 4096 7 17 43 108 54 27 68 34
0 1 4096 1 1
0 13 4096 3 1 7 2
0 31 4096 4 1 14 7 11
0 35 4096 2 13 26
swap 6760803201217223474649083762005 9014404268289631299532111682673 13521606402434446949298167524010
ray512 253 9743678167750909225759386342966301480533574741452027658069399242689719627781579238044230280008121237049825472914244636301
```

### Affine law and Lyapunov exponents [C]

```text
KG 40 19111391257031995164882913370865125190139 19111391257031995164882913370865125190140
Poisson 20 38629436111989061883 38629436111989061884
weights 1 17839475502952801976 1504953805456603034
moment1/4 13 13532336165904 13532336165905
weights 2 10848900543486609201 2372582893265716935
moment2/4 13 22691611542498 22691611542500
weights 3 12440651047873595301 5842004019997088321
moment3/4 13 55851295380720 55851295380722
lambda3 12 936248276086 936248276090
lambda5 12 1091825936417 1091825936418
thresholdR 15 189289624915231 189289624915232
threshold3 15 609089767923818 609089767923819
critical3 15 630929753571457 630929753571458
critical5 15 430676558073393 430676558073394
```

### Modular rigidity [C]

```text
q seed-steps advance-steps comparisons rational-cases finite-pair-checks direct-primes extra-primes
3 48 10 59 377 605 60
exception 3 5 2 1 1 1
  0 0 0 0 4 2 3 1
exception 3 23 2 2 1 1
  1 0 0 0 2 1 20 8 10 19 7 4 9 5 11 15 13 14 12 18 17 16 6 3 21 22
5 47 9 60 459 2206 76 307 311 331 347 349 389 421 443 461 499 547 593 617 1031 1039 1151
exception 5 3 6 2 2 1
  1 1 0 0 2 1
  0 0 0 1 0 2
  0 0 0 1 2 0
  0 0 0 2 0 1
  0 0 0 2 1 0
exception 5 7 2 2 2 1
  1 1 0 0 1 2 3 4 6 5
```

### Fusion rigidity [C]

```text
D 32 [2, 3, 4] 1 7 8 7 5
2 (1,2)
3 (1,3)
4 (3,4)
5 (1,5)(2,4)
6 (3,4)(5,6)
3+ 32 [2, 3, 4, 5, 6, 8] 1 12 16 12 5
2 (1,2)
3 (1,3)
4 (3,4)
5 (3,4)
7 (1,7)(2,6)(4,5)
8 (3,4)(6,8)
3- 32 [2, 3, 4, 5, 6, 7, 10] 1 14 20 14 5
2 (1,2)
3 (1,3)
4 (3,4)
5 (1,5)(2,4)
6 (3,4)(5,6)
7 (3,4)(5,6)
3d5 32 [1, 2, 3, 4, 6, 7, 8, 9, 13, 14, 16] 1 21 32 20 5
2 (1,2)
3 (1,3)
4 (2,4) (1,3) (1,3)(2,4)
5 (1,3)
8 (5,8)(6,7)
10 (5,8)(6,7)(9,10)
5+ 32 [1, 2, 3, 4, 8] 1 10 16 9 5
2 (1,2)
3 (2,3) (1,2) (1,2,3) (1,3,2) (1,3)
4 (2,3) (1,4) (1,4)(2,3)
5 (2,3)
CF1 112 [4, 7] 4 51 112 51 31
2 (1,2)
3 (1,3)
4 (3,4)
5 (1,5)(2,4)
6 (3,4)(5,6)
7 (5,7)
```

### Level statistics [C]

```text
graph ratios rLo rHi gaps s05 s10 s20 s50
S3/1.5 3 6328908218 6328908220 4 0 0 0 0
S3/1.7 5 6930673390 6930673392 6 0 0 0 0
S3/1.11 9 5311647134 5311647136 10 0 0 0 2
S3/1.13 11 4677532955 4677532957 12 0 0 0 3
S3/1.17 15 5435864083 5435864085 16 0 0 0 4
S3/1.19 17 5190496375 5190496377 18 0 0 0 4
S3/1.23 21 4965709850 4965709852 22 0 0 0 8
S3/1.29 27 5175776758 5175776760 28 0 1 2 6
S3/1.31 29 4539172536 4539172538 30 0 1 3 7
S3/1.37 35 5623608881 5623608883 36 0 0 1 6
S3/1.41 39 6168066970 6168066972 40 0 1 1 7
S3/1.43 41 5213213588 5213213590 42 0 1 2 6
S3/1.47 45 5160177858 5160177860 46 0 0 0 11
S3/1.53 51 5530849234 5530849236 52 0 0 1 8
S3/1.59 57 4842726509 4842726511 58 0 0 1 16
S3/1.61 59 5264497612 5264497614 60 0 0 3 15
S3/1.67 65 4933710701 4933710703 66 0 2 4 15
S3/1.71 69 4667655287 4667655289 70 0 0 5 20
S3/1.73 71 5415780956 5415780958 72 0 0 0 16
S3/1.79 77 5658989929 5658989931 78 0 1 3 14
S3/1.83 81 5233091280 5233091282 82 0 0 2 21
S3/1.89 87 5056794051 5056794053 88 0 2 5 20
S3/1.97 95 4598015347 4598015349 96 0 1 6 24
S3/1.101 99 5500649474 5500649476 100 0 0 2 22
S3/1.103 101 5444262675 5444262677 102 0 1 1 20
S3/1.107 105 4824499551 4824499553 106 0 2 6 25
S3/1.109 107 5289207423 5289207425 108 0 0 2 26
S3/1.113 111 5570379319 5570379321 112 0 0 4 19
S3/1.127 125 4720994919 4720994921 126 1 3 9 34
S3/1.131 129 5488217306 5488217308 130 0 0 3 26
S3/1.137 135 5366037591 5366037593 136 0 1 9 29
S3/1.139 137 5171507499 5171507501 138 0 4 7 31
S3/1.149 147 5360142406 5360142408 148 0 1 6 30
S3/1.151 149 4907918365 4907918367 150 0 4 10 32
S3/1.157 155 5268306268 5268306270 156 0 0 6 30
S3/1.163 161 5490841474 5490841476 162 0 0 2 32
S3/1.167 165 4957743012 4957743014 166 2 3 8 39
S3/1.173 171 5260902644 5260902646 172 0 1 6 35
S3/1.179 177 4794982732 4794982734 178 2 4 11 48
S3/1.181 179 5335821485 5335821487 180 0 2 7 40
S3/1.191 189 4844216594 4844216596 190 0 0 10 47
S3/1.193 191 5451286790 5451286792 192 0 0 4 44
S3/1.197 195 5006379230 5006379232 196 2 4 11 45
S3/1.199 197 5112961467 5112961469 198 0 0 8 39
S3/1.211 209 5208586989 5208586991 210 1 4 9 55
S3/1.223 221 5428359540 5428359542 222 0 3 9 47
S3/1.227 225 4861381868 4861381870 226 2 5 15 61
S3/1.229 227 5178394210 5178394212 228 0 1 7 55
S3/1.233 231 5149706316 5149706318 232 1 3 18 46
S3/1.239 237 4873849028 4873849030 238 1 1 15 59
S3/1.241 239 5033081007 5033081009 240 0 2 12 63
S3/1.251 249 5560099398 5560099400 250 0 1 6 46
S3/1.257 255 4997218852 4997218854 256 1 4 8 62
S5/1.7 5 6597230926 6597230927 6 0 0 0 0
S5/1.11 9 5311647134 5311647136 10 0 0 0 2
S5/1.13 11 5137835562 5137835564 12 0 0 1 4
S5/1.17 15 4368661906 4368661907 16 0 0 2 6
S5/1.19 17 5619141707 5619141709 18 0 0 1 2
S5/1.23 21 6541017218 6541017219 22 0 0 0 3
S5/1.29 27 4484139332 4484139334 28 0 1 3 8
S5/1.31 29 5756271309 5756271311 30 0 0 0 4
S5/1.37 35 4960550718 4960550720 36 0 1 2 9
S5/1.41 39 6355461329 6355461331 40 0 0 0 7
S5/1.43 41 4755254010 4755254012 42 0 0 3 10
S5/1.47 45 5617315238 5617315240 46 0 0 1 11
S5/1.53 51 5738684243 5738684245 52 0 0 1 7
S5/1.59 57 4563409463 4563409465 58 0 3 4 16
S5/1.61 59 5464665769 5464665771 60 0 1 3 11
S5/1.67 65 5153945369 5153945371 66 1 2 4 13
S5/1.71 69 5763842631 5763842633 70 0 0 0 11
S5/1.73 71 4596557539 4596557541 72 0 2 6 17
S5/1.79 77 4970425779 4970425781 78 0 0 1 17
S5/1.83 81 5336748087 5336748089 82 0 1 2 16
S5/1.89 87 4762458080 4762458082 88 0 1 8 27
S5/1.97 95 4859851681 4859851683 96 2 3 5 20
S5/1.101 99 4861040517 4861040519 100 0 0 7 24
S5/1.103 101 4881257962 4881257964 102 0 0 3 21
S5/1.107 105 5419978541 5419978543 106 0 1 3 21
S5/1.109 107 4868053334 4868053336 108 0 5 7 30
S5/1.113 111 5570423999 5570424001 112 1 1 2 22
S5/1.127 125 5707791515 5707791517 126 0 3 6 24
S5/1.131 129 4863436700 4863436702 130 0 3 9 35
S5/1.137 135 5538379784 5538379786 136 0 2 3 26
S5/1.139 137 5248015217 5248015219 138 0 3 6 31
S5/1.149 147 5143901328 5143901330 148 0 1 6 30
S5/1.151 149 4983358716 4983358718 150 0 1 5 36
S5/1.157 155 4945098140 4945098142 156 1 2 9 38
S5/1.163 161 5380013839 5380013841 162 0 1 8 32
S5/1.167 165 5167956150 5167956152 166 0 1 5 35
S5/1.173 171 5256599445 5256599447 172 1 4 6 38
S5/1.179 177 5472739604 5472739606 178 0 0 4 29
S5/1.181 179 5353412458 5353412460 180 2 3 13 45
S5/1.191 189 4793489164 4793489166 190 1 1 11 55
S5/1.193 191 5467023265 5467023267 192 0 2 7 43
S5/1.197 195 4917483760 4917483762 196 1 3 10 43
S5/1.199 197 4724591772 4724591774 198 0 1 10 50
S5/1.211 209 5122239447 5122239449 210 0 2 7 47
S5/1.223 221 5548319021 5548319023 222 2 3 7 38
S5/1.227 225 5182139069 5182139071 226 0 4 8 54
S5/1.229 227 5235188522 5235188524 228 1 4 9 50
S5/1.233 231 5075372223 5075372225 232 1 4 9 49
S5/1.239 237 4639511883 4639511885 238 1 3 13 66
S5/1.241 239 5226582795 5226582797 240 0 0 12 57
S5/1.251 249 5180530019 5180530021 250 0 0 10 58
S5/1.257 255 5189746295 5189746297 256 2 2 8 56
G3/1.64 62 5195519286 5195519288 63 0 0 3 18
G3/-1.64 62 6033279912 6033279914 63 0 0 0 14
G3/5.64 62 5509759698 5509759699 63 0 0 5 10
G5/1.64 62 4986747674 4986747676 63 0 1 2 19
G0/1.64 62 5279255096 5279255098 63 1 1 2 17
G3/1.128 126 4738716260 4738716262 127 0 1 10 34
G3/-1.128 126 5023033780 5023033782 127 1 1 4 34
G3/5.128 126 4909311419 4909311421 127 1 2 3 40
G5/1.128 126 4822383028 4822383030 127 0 1 8 38
G0/1.128 126 5200184878 5200184880 127 0 2 11 31
G3/1.256 254 5120644616 5120644618 255 1 4 13 66
G3/-1.256 254 4942469636 4942469638 255 1 4 15 75
G3/5.256 254 5527919854 5527919856 255 0 1 8 62
G5/1.256 254 5393078564 5393078566 255 1 2 14 69
G0/1.256 254 5320298481 5320298483 255 1 2 12 63
total 121 14904
G3+ 442 5022271894 5022271896 445 1 5 26 118
S3-all 5930 5159209823 5159209825 5970 13 60 261 1356
S3-bulk 4768 5198261001 5198261003 4808 7 36 169 945
S3-edge 1002 4959612780 4959612782 1082 7 29 92 411
S5-all 5930 5151873819 5151873821 5970 17 73 257 1338
S5-bulk 4768 5179086587 5179086589 4808 13 48 164 915
S5-edge 1002 5026958028 5026958030 1082 6 27 80 397
```

### Persistence bounds [C]

```text
3 1950 forward 210136239317 210136239318
3 1950 backward 236891833788 236891833789
3 1950 product 49779559077 49779559078
5 650 forward 308892774004 308892774005
5 650 backward 500223378798 500223378799
5 650 product 154515387098 154515387099
```

### Reversible census [C]

```text
cycle 3 63 : 1 | 1 1
cycle 3 63 : 2 3 | 2 3
cycle 3 63 : 4 6 9 7 5 | 5 9
cycle 3 63 : 44 66 99 74 111 83 62 93 70 105 79 59 | 12 111
closure 3 800 5467 349162
paths 3 63 49957 8340 999980 50453775 472 529250 1973 100786 385 2272
returns 3 63 116710 297892057047 440 693264 4 20 0 20
cycle 5 62 : 1 | 1 1
cycle 5 62 : 2 5 3 | 3 5
cycle 5 62 : 6 15 9 | 3 15
cycle 5 62 : 26 65 41 | 3 65
closure 5 200 5169 64115
paths 5 62 154484 46345 999990 42888980 136 668056 622 362 176 4
returns 5 62 145516 665432878575 136 982194 4 10 0 10
field 31803 31803 1000000 1048575 24999 786919
shell 0 1 1 1=1
shell 1 1 2 2=1
shell 2 2 3 1=1 3=1
shell 3 1 8 8=1
shell 4 4 6 2=1 3=1 5=1 6=1
shell 5 4 16 5=2 6=1 16=1
shell 6 8 16 4=1 5=3 6=1 7=1 16=2
shell 7 10 16 5=2 6=1 16=7
shell 8 32 12 4=2 5=8 6=5 7=1 9=1 10=5 11=8 12=2
shell 9 28 32 9=2 10=5 11=8 12=3 32=10
shell 10 56 32 8=2 9=3 10=11 11=11 12=8 14=1 32=20
shell 11 118 32 9=10 10=29 11=24 12=14 13=4 32=37
shell 12 224 32 8=4 9=16 10=50 11=39 12=27 13=5 14=3 32=80
shell 13 460 32 9=48 10=88 11=106 12=49 13=12 14=3 32=154
shell 14 920 32 8=8 9=80 10=196 11=196 12=92 13=37 14=2 15=1 32=308
shell 15 1570 32 9=96 10=280 11=280 12=130 13=30 14=3 32=751
shell 16 4096 24 8=16 9=256 10=672 11=672 12=330 13=88 14=13 15=1 17=1 18=13 19=88 20=330 21=672 22=672 23=256 24=16
shell 17 3424 64 17=2 18=37 19=200 20=379 21=480 22=528 23=320 24=70 25=32 26=16 64=1360
shell 18 6848 64 16=16 17=3 18=47 19=395 20=812 21=1016 22=921 23=600 24=212 25=80 26=24 28=2 64=2720
shell 19 13996 64 17=10 18=165 19=800 20=1648 21=2244 22=1912 23=1224 24=519 25=152 26=32 64=5290
```

### Permutation group [C]

```text
ping word length source-excluded target tested
A 200 1 0 48
a 200 0 1 48
B 204 3 2 48
b 204 2 3 48
m:f(5m) mod m, with f(4m)=0 mod m
5:4 7:5 11:8 13:10 17:13 19:14 23:17 29:22 31:23 37:28 41:31 43:32 47:35 53:40 59:44 61:46 67:50 71:53 73:55 79:59 83:62 89:67 97:73 101:76
```

## Referee Certification Record

**Wave 150 · cross-model hostile Stage-2 referee · verdict `CERTIFIED WITH ERRATA` · 0 fatal · 7 errata · 10 minor notes.**

- **Integrity.**
  - The frozen statement digest was recomputed and all 37 manifest digests verified.
  - The Stage-1 replay passed under `(ulimit -v 240000 && timeout 12s …)` in 6.4 s.
  - Relocation and tamper tests found one relocation defect: hard-coded paths gave a false PASS on a tampered relocated copy. It is repaired in the replay description (`E7`). With relative paths, every tamper was detected: a transcript edit with a re-hashed manifest (caught by regeneration), a script edit, and a one-character report edit.
- **Independent recomputation.** 88 clean-room jobs, all under the same limits and all exiting 0. They were written from the definitions, with no Stage-1 code reused and different algorithms where possible. Totals: 245,531 exact assertions, plus 2,299 modular characteristic-polynomial residue vectors and 14,904 exact sign isolations. **0 failures.**
  - **Constants.** \(C_{\rm KG}\), \(2\log2-1\), \(\log_q2\), \(p_R\) and \(p_3\) at 60 digits, all inside the transcript brackets.
  - **Moments.** A different Laplace–Mellin formula, propagating \(1-L\) with monotone truncation brackets in quad precision at lattice steps \(\log2/K\), \(K=3,4,5\), gives \(E X^{1/4}=1.353233616590452744\), \(E X^{1/2}=2.269161154249908429\) and \(E X^{3/4}=5.585129538072093140\). All lie inside the 13-digit enclosures.
  - **Lift exponents.** Exhaustive depth-18 pasts give \(0.9362482760877\) and \(1.0918259364177\).
  - **Rigidity of \(S_p\).**
    - An exhaustive search-tree engine covers all admissible \(p\le300\) in four conventions and finds exactly the four exceptional graphs with the stated orders and permutations.
    - Colour refinement shows triviality at **every admissible prime \(\le20{,}500\)** for \(q=3,5\) (2,311 each), and at other offsets.
    - The parallel-bundle kernels are \(C_2^2\), \(S_3\), \(S_3\times C_2\) and \(S_3\times C_2^2\).
    - Above 20,500 the all-prime statement rests on the audited Stage-1 propagation certificate.
  - **Rigidity of \(G_N^+\).** The exceptions for \(N\le130\) are identical to the table in all six families. Triviality holds for every \(11\le N\le1500\) and 59 sizes up to 60,000.
  - **Spectra.**
    - Dense Hessenberg charpolys mod 19 primes near \(2^{31}\) prove all 121 integer polynomials. 120 are squarefree, plus \(K_3\).
    - Exact Horner sign changes prove all 14,904 radius-\(2^{-72}\) isolations.
    - Every row of the spacing table is reproduced.
  - **Persistence.** A quad-precision survival DP gives \(\pi_3\in[0.04977955907731709,0.04977955907731712]\) and \(\pi_5=0.15451538709887580\).
  - **Census.** All 4 + 4 cycles and every path-statistics field with its witnesses are reproduced. A finite-size probe at \(N\) up to \(4\cdot10^6\) was added.
  - **Carry-free exchange.** All 20 shell histograms, the field row and the closed period formula at \(M=2,4,8,16\).
  - **\(G_{\rm Col}\).** All named words, the ping-pong inclusions, the word lengths 200 and 204, \(y\), the mod-\(m\) table and no descent for \(m<5000\), the characters \(h\) and \(J\), and \(f^{-1}Df\subseteq D\) on random tables.
  - **Full groups.** The \(C_{2(q-1)}\) invariant and the \(C_{q-1}\) index are verified as refinement-invariant homomorphisms, with the multiplier of exact order \(2(q-1)\), so \(C_4\) at \(q=3\) is nonsplit.
  - **Homology.** The graded long exact sequences were re-derived by hand for every row and checked against Matui's AH sequence.
  - **Referee-side incident.** A first moment program lost precision near \(L\approx1\). Its instability under \(K\) exposed the bug, and it was superseded.
- **Absorbed errata.**
  - `E1` Dossier #33 (C136) prior art; the duplicated C175 items are tagged `[re-proof of D33]`.
  - `E2` Credits to Dossiers #26, #35, #47, #49, #51 and #52, Wave 50 / Test 39, Collatz–Lagarias and Simons.
  - `E3` Feng (2023) exact dimensionality.
  - `E4` The Furstenberg citation corrected; it is not load-bearing.
  - `E5` Leen's density range corrected to the primary statement.
  - `E6` Tests 202–203, not 200–201.
  - `E7` A path-free, relocatable replay.
- **Absorbed minor notes.**
  - `M1` The F9 control is the tripling map with offset 65.
  - `M2` The census lies outside the persistence window; referee finite-size data added.
  - `M3` The \(1/90\) bound is bulk-only.
  - `M4` The Householder bound is not load-bearing.
  - `M5` The \(C_W\) source is Thm 113.1, and the like-for-like coefficient is \(4C_{\rm KG}\).
  - `M6` Kesten and Goldie are the primary sources.
  - `M7` The role of Tao Prop. 1.14.
  - `M8` A notation crosswalk.
  - `M9` The strictness argument clarified.
  - `M10` (autopsy and STATUS wording) is referred to the maintainers' reconciliation pass.
- **Residual trust.**
  - Paper proofs were read by the referee, with no kernel check.
  - The all-prime rigidity above 20,500 depends on the Stage-1 generic certificate, whose logic was audited but not re-implemented.
  - The Fourier-decay block argument was read for structure and is in any case a re-proof of Dossier #33 Thm 9.1.
  - The load-bearing external theorems are those in the dependency map.
